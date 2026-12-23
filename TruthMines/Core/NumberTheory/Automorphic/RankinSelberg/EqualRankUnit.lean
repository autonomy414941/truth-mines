/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.MirabolicRealization
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.LocallyConstant.Algebra
public import Mathlib.Topology.Algebra.Group.Quotient

/-!
# The equal-rank local Rankin–Selberg unit test

We formalize the unit integral in the proof of Jacquet–Piatetski-Shapiro–Shalika,
*Rankin–Selberg Convolutions*, §2.7(ii), p. 393. A single choice of two
Whittaker vectors and a Schwartz–Bruhat function realizes the unit integral
for every complex exponent on the actual finite-place unipotent quotient.
The normalized integral orbit uses Mathlib Haar measure. Its identification
with the restriction of any full Weil quotient measure is proved separately.
-/

@[expose] public section

set_option autoImplicit false

open Matrix NumberField Topology MeasureTheory
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith

namespace TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

open Whittaker

private theorem openMap_lastMatrixRow {F : Type*} [Field F] [TopologicalSpace F]
    [T2Space F] [IsTopologicalRing F] [ContinuousInv₀ F] {n : ℕ} :
    IsOpenMap (lastMatrixRow (F := F) (n := n)) := by
  intro U hU
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, lastMatrixRow g j ≠ 0 := by
    by_contra! h
    exact lastMatrixRow_ne_zero g (funext h)
  let x₀ : {x : Fin (n + 1) → F // x j ≠ 0} := ⟨lastMatrixRow g, hj⟩
  let a := g * (lastRowSection j x₀)⁻¹
  have ha : a ∈ mirabolicSubgroup (n + 1) F :=
    (lastMatrixRow_eq_iff_mul_inv g (lastRowSection j x₀)).1
      (lastMatrixRow_lastRowSection j x₀).symm
  let L : {x : Fin (n + 1) → F // x j ≠ 0} → GeneralLinearGroup (Fin (n + 1)) F :=
    fun x => a * lastRowSection j x
  have hL : Continuous L := continuous_const.mul (continuous_lastRowSection j)
  have hL₀ : L x₀ = g := by simp [L, a, mul_assoc]
  have hx : IsOpen {x : Fin (n + 1) → F | x j ≠ 0} :=
    isOpen_ne_fun (continuous_apply j) continuous_const
  let B : Set (Fin (n + 1) → F) := Subtype.val '' (L ⁻¹' U)
  have hB : IsOpen B := hx.isOpenEmbedding_subtypeVal.isOpenMap _ (hU.preimage hL)
  have hx₀ : x₀ ∈ L ⁻¹' U := by
    change L x₀ ∈ U
    rwa [hL₀]
  refine Filter.mem_of_superset (hB.mem_nhds ⟨x₀, hx₀, rfl⟩) ?_
  rintro _ ⟨x, hxs, rfl⟩
  exact ⟨L x, hxs, (lastMatrixRow_mirabolic_mul ha _).trans (lastMatrixRow_lastRowSection j x)⟩

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K) {n : ℕ}

local notation "Fv" => Place.Completion (Place.fin v)
local notation "G[" v "," n "]" => (FinitePlaceGL (n + 1) v)

private noncomputable abbrev lastLevi (v : FinPlace K) (n : ℕ) :
    Gn n (Place.fin v).Completion →* G[v,n] :=
  (mirabolicSubgroup (n + 1) (Place.fin v).Completion).subtype.comp
    (mirabolicLevi n (Place.fin v).Completion)

local notation "iL[" v "," n "]" => (lastLevi v n)

private theorem integral_det_norm_one {m : ℕ} {g : FinitePlaceGL m v}
    (hg : g ∈ finitePlaceIntegralSubgroup m v) : ‖g.val.det‖ = 1 := by
  let O := (Place.fin v).subring
  have hle {a : FinitePlaceGL m v} (ha : a ∈ finitePlaceIntegralSubgroup m v) :
      ‖a.val.det‖ ≤ 1 := by
    obtain ⟨b, rfl⟩ := ha
    change ‖Matrix.det (O.subtype.mapMatrix b.val)‖ ≤ 1
    rw [← RingHom.map_det]
    exact (Place.mem_subring_fin v _).1 b.val.det.prop
  have hinv := hle ((finitePlaceIntegralSubgroup m v).inv_mem hg)
  have hprod : ‖g.val.det‖ * ‖g⁻¹.val.det‖ = 1 := by
    rw [← norm_mul, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.det_one, norm_one]
  exact le_antisymm (hle hg) (by
    calc
      1 = ‖g.val.det‖ * ‖g⁻¹.val.det‖ := hprod.symm
      _ ≤ ‖g.val.det‖ * 1 := mul_le_mul_of_nonneg_left hinv (norm_nonneg _)
      _ = ‖g.val.det‖ := mul_one _)

private theorem levi_det (A : Gn n Fv) : (iL[v,n] A).val.det = A.val.det := by
  change (Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks A.val (0 : Matrix (Fin n) (Fin 1) Fv) 0 1)).det = _
  rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

private theorem integral_levi {A : Gn n Fv} (hA : A ∈ finitePlaceIntegralSubgroup n v) :
    iL[v,n] A ∈ finitePlaceIntegralSubgroup (n + 1) v := by
  let O := (Place.fin v).subring
  obtain ⟨a, rfl⟩ := hA
  let B : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) O :=
    Matrix.fromBlocks a.val 0 0 1
  let C : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) O :=
    Matrix.fromBlocks a⁻¹.val 0 0 1
  have hBC : B * C = 1 := by
    dsimp only [B, C]
    rw [Matrix.fromBlocks_multiply, ← Units.val_mul, mul_inv_cancel]
    simp
  have hCB : C * B = 1 := by
    dsimp only [B, C]
    rw [Matrix.fromBlocks_multiply, ← Units.val_mul, inv_mul_cancel]
    simp
  let J : GeneralLinearGroup (Fin (n + 1)) O :=
    Units.map (Matrix.reindexRingEquiv O finSumFinEquiv).toMonoidHom
      (⟨B, C, hBC, hCB⟩ : GeneralLinearGroup _ O)
  refine ⟨J, ?_⟩
  apply Units.ext
  change (O.subtype.mapMatrix ((Matrix.reindex finSumFinEquiv finSumFinEquiv) B)) =
    (mirabolicBlock (GeneralLinearGroup.map O.subtype a) 0).val
  apply Matrix.ext
  intro i j
  revert j
  refine Fin.lastCases ?_ (fun i' => ?_) i
  · intro j
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · rw [mirabolicBlock_entry₂₂]
      simp [B, RingHom.mapMatrix_apply]
    · rw [mirabolicBlock_entry₂₁]
      simp [B, RingHom.mapMatrix_apply]
  · intro j
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · rw [mirabolicBlock_entry₁₂]
      simp [B, RingHom.mapMatrix_apply]
    · rw [mirabolicBlock_entry₁₁]
      change O.subtype (B (finSumFinEquiv.symm i'.castSucc) (finSumFinEquiv.symm j'.castSucc)) =
        O.subtype (a.val i' j')
      simp [B]

private theorem unipotent_det (u : Gn.N (n + 1) Fv) : u.val.val.det = 1 := by
  have htri : u.val.val.IsUpperTriangular := by
    intro i j h
    change j < i at h
    have he := (Gn.mem_N u.val).1 u.prop (show j ≤ i from h.le)
    change u.val.val i j = _ at he
    exact he.trans (Matrix.one_apply_ne h.ne')
  rw [Matrix.det_of_isUpperTriangular htri]
  have hdiag (i : Fin (n + 1)) : u.val.val i i = 1 :=
    ((Gn.mem_N u.val).1 u.prop le_rfl).trans (Matrix.one_apply_eq i)
  simp [hdiag]

section TestVectors

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

private theorem exists_levi_unit_pair
    (ρ : Representation ℂ G[v,n] V) (hρ : IsSmooth ρ) (l : V →ₗ[ℂ] ℂ) (hl : l ≠ 0)
    (τ : Representation ℂ G[v,n] W) (hτ : IsSmooth τ) (m : W →ₗ[ℂ] ℂ) (hm : m ≠ 0)
    (hcovl : ∀ (u : Gn.N (n + 1) Fv) w,
      l (ρ u.val w) = (upperUnipotentWhittakerCharacter v (n + 1) u).val * l w)
    (hcovm : ∀ (u : Gn.N (n + 1) Fv) z,
      m (τ u.val z) = ((upperUnipotentWhittakerCharacter v (n + 1) u)⁻¹).val * m z) :
    ∃ (w : V) (z : W) (M : Subgroup (Gn n Fv)),
      M ≤ finitePlaceIntegralSubgroup n v ∧ IsOpen (M : Set (Gn n Fv)) ∧
      IsCompact (M : Set (Gn n Fv)) ∧
      ∀ A : Gn n Fv, l (ρ (iL[v,n] A) w) * m (τ (iL[v,n] A) z) =
        {a : Gn n Fv | ∃ u : Gn.N n Fv, ∃ b ∈ M, a = u.val * b}.indicator
          (fun _ => (1 : ℂ)) A := by
  classical
  obtain ⟨z₀, hz₀⟩ := DFunLike.ne_iff.mp hm
  have hz₀' : m z₀ ≠ 0 := hz₀
  let z : W := (m z₀)⁻¹ • z₀
  have hz : m z = 1 := by
    change m ((m z₀)⁻¹ • z₀) = 1
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hz₀']
  let M : Subgroup (Gn n Fv) :=
    finitePlaceIntegralSubgroup n v ⊓ (τ.stabilizer z).comap iL[v,n]
  have hMle : M ≤ finitePlaceIntegralSubgroup n v := inf_le_left
  have hMv : IsOpen ((τ.stabilizer z).comap iL[v,n] : Set (Gn n Fv)) :=
    (hτ z).preimage (continuous_subtype_val.comp continuous_mirabolicLevi)
  have hMo : IsOpen (M : Set (Gn n Fv)) :=
    (finitePlaceIntegralSubgroup_isOpen n v).inter hMv
  have hMc : IsCompact (M : Set (Gn n Fv)) :=
    (finitePlaceIntegralSubgroup_isCompact n v).of_isClosed_subset
      (M.isClosed_of_isOpen hMo) hMle
  let P : Gn n Fv → ℂ := fun A => m (τ (iL[v,n] A) z)
  have hPr (A B : Gn n Fv) (hB : B ∈ M) : P (A * B) = P A := by
    have hB' : τ (iL[v,n] B) z = z := hB.2
    simp only [P, map_mul, Module.End.mul_apply, hB']
  have hPu (u : Gn.N n Fv) (A : Gn n Fv) :
      P (u.val * A) =
        ((upperUnipotentWhittakerCharacter v n u)⁻¹).val * P A := by
    have hc : upperUnipotentWhittakerCharacter v (n + 1) (mirabolicLeviUnipotent n Fv u) =
        upperUnipotentWhittakerCharacter v n u :=
      Units.ext (upperUnipotentWhittakerCharacter_levi v u)
    change m (τ (iL[v,n] (u.val * A)) z) = _
    rw [map_mul iL[v,n], map_mul τ, Module.End.mul_apply]
    change m (τ (mirabolicLeviUnipotent n Fv u).val (τ (iL[v,n] A) z)) = _
    rw [hcovm, hc]
  have hP1 : P 1 = 1 := by simp [P, hz]
  let S : Set (Gn n Fv) := {A | ∃ u : Gn.N n Fv, ∃ b ∈ M, A = u.val * b}
  let f : Gn n Fv → ℂ := fun A => if A ∈ S then (P A)⁻¹ else 0
  have hS_r (A B : Gn n Fv) (hB : B ∈ M) : A * B ∈ S ↔ A ∈ S := by
    constructor
    · rintro ⟨u, b, hb, he⟩
      refine ⟨u, b * B⁻¹, M.mul_mem hb (M.inv_mem hB), ?_⟩
      rw [← mul_assoc, ← he, mul_inv_cancel_right]
    · rintro ⟨u, b, hb, rfl⟩
      exact ⟨u, b * B, M.mul_mem hb hB, mul_assoc _ _ _⟩
  have hS_u (u : Gn.N n Fv) (A : Gn n Fv) : u.val * A ∈ S ↔ A ∈ S := by
    constructor
    · rintro ⟨u', b, hb, he⟩
      refine ⟨u⁻¹ * u', b, hb, ?_⟩
      change A = (u.val⁻¹ * u'.val) * b
      rw [mul_assoc, ← he, inv_mul_cancel_left]
    · rintro ⟨u', b, hb, rfl⟩
      exact ⟨u * u', b, hb, (mul_assoc _ _ _).symm⟩
  have hf_r (A B : Gn n Fv) (hB : B ∈ M) : f (A * B) = f A := by
    by_cases hA : A ∈ S
    · simp only [f, ite_eq_left hA, ite_eq_left ((hS_r A B hB).2 hA), hPr A B hB]
    · simp only [f, ite_eq_right hA, ite_eq_right (fun h => hA ((hS_r A B hB).1 h))]
  have hf_loc : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_isOpen_fiber_apply).2
    intro A
    apply isOpen_iff_mem_nhds.2
    intro B hB
    have hN : {C | B⁻¹ * C ∈ M} ∈ 𝓝 B :=
      (hMo.preimage (continuous_const.mul continuous_id)).mem_nhds (by simp)
    refine Filter.mem_of_superset hN fun C hC => ?_
    change f C = f A
    change f B = f A at hB
    have he := hf_r B (B⁻¹ * C) hC
    rw [mul_inv_cancel_left] at he
    exact he.trans hB
  have hf_cov (u : Gn.N n Fv) (A : Gn n Fv) :
      f (u.val * A) = (upperUnipotentWhittakerCharacter v n u).val * f A := by
    by_cases hA : A ∈ S
    · simp only [f, ite_eq_left hA, ite_eq_left ((hS_u u A).2 hA), hPu, mul_inv,
        Units.val_inv_eq_inv_val, inv_inv]
    · simp only [f, ite_eq_right hA, ite_eq_right (fun h => hA ((hS_u u A).1 h)), mul_zero]
  have hf_cov_supp (A : Gn n Fv) (hA : f A ≠ 0) : A ∈ S := by
    by_contra hn
    exact hA (ite_eq_right hn)
  have hf : IsMirabolicCompactTest v f := ⟨hf_loc, hf_cov, M, hMc, hf_cov_supp⟩
  obtain ⟨w, hw⟩ := exists_compact_whittaker_test v ρ hρ l hl hcovl f hf
  refine ⟨w, z, M, hMle, hMo, hMc, fun A => ?_⟩
  change l (ρ (mirabolicLevi n Fv A).val w) * P A = _
  rw [hw A]
  change f A * P A = S.indicator (fun _ => (1 : ℂ)) A
  by_cases hA : A ∈ S
  · have hPnz : P A ≠ 0 := by
      obtain ⟨u, b, hb, rfl⟩ := hA
      rw [hPu]
      have hb1 : P b = 1 := by simpa using (hPr 1 b hb).trans hP1
      rw [hb1, mul_one]
      exact Units.ne_zero _
    rw [Set.indicator_of_mem hA, show f A = (P A)⁻¹ from ite_eq_left hA, inv_mul_cancel₀ hPnz]
  · rw [Set.indicator_of_notMem hA, show f A = 0 from ite_eq_right hA, zero_mul]

end TestVectors

/-- Use the Mathlib coset space for the real left quotient, via inversion. -/
abbrev FinitePlaceLeftUnipotentCosets (v : FinPlace K) (n : ℕ) :=
  G[v,n] ⧸ Gn.N (n + 1) (Place.fin v).Completion

/-- The left quotient projection, expressed by inversion in Mathlib cosets. -/
noncomputable def finitePlaceLeftUnipotentProjection (v : FinPlace K) {n : ℕ}
    (g : G[v,n]) : FinitePlaceLeftUnipotentCosets v n := QuotientGroup.mk g⁻¹

private theorem finitePlaceLeftUnipotentProjection_eq {g h : G[v,n]} :
    finitePlaceLeftUnipotentProjection v g = finitePlaceLeftUnipotentProjection v h ↔ g * h⁻¹ ∈ Gn.N (n + 1) Fv := by
  rw [finitePlaceLeftUnipotentProjection, finitePlaceLeftUnipotentProjection, QuotientGroup.eq, inv_inv]

private theorem continuous_finitePlaceLeftUnipotentProjection :
    Continuous (finitePlaceLeftUnipotentProjection (n := n) v) :=
  QuotientGroup.continuous_mk.comp continuous_inv

private theorem openMap_finitePlaceLeftUnipotentProjection :
    IsOpenMap (finitePlaceLeftUnipotentProjection (n := n) v) := by
  exact QuotientGroup.isOpenMap_coe.comp (isOpenMap_inv _)

private theorem measurable_finitePlaceLeftUnipotentProjection :
    Measurable (finitePlaceLeftUnipotentProjection (n := n) v) := by
  let _ : SecondCountableTopology G[v,n] := generalLinearGroup_secondCountable (F := Fv) (n + 1)
  exact QuotientGroup.measurable_coe.comp measurable_inv

private theorem finitePlaceLeftUnipotentProjection_out (q : FinitePlaceLeftUnipotentCosets v n) :
    finitePlaceLeftUnipotentProjection v q.out⁻¹ = q := by
  rw [finitePlaceLeftUnipotentProjection, inv_inv, QuotientGroup.out_eq']

private theorem finitePlaceLeftUnipotentProjection_unipotent_mul (u : Gn.N (n + 1) Fv) (g : G[v,n]) :
    finitePlaceLeftUnipotentProjection v (u.val * g) = finitePlaceLeftUnipotentProjection v g := by
  apply (finitePlaceLeftUnipotentProjection_eq v).2
  change (u.val * g) * g⁻¹ ∈ Gn.N (n + 1) Fv
  rw [mul_inv_cancel_right]
  exact u.prop

open MeasureTheory.Measure
open scoped ENNReal

/-- On the actual open orbit of the integral subgroup, normalized quotient
Haar is exactly the pushforward of the restriction of group Haar. The
assumption on the quotient measure is Weil's integration formula on
measurable indicators and the unipotent normalization is vol(N ∩ K)=1.
This neither constructs nor assumes a particular global quotient model. -/
theorem restrict_weilMeasure_eq_map_integralSubgroup
    (μG : Measure G[v,n]) (μN : Measure (Gn.N (n + 1) Fv)) [IsMulRightInvariant μN]
    (μ : Measure (FinitePlaceLeftUnipotentCosets v n))
    (hN : μN {u : Gn.N (n + 1) Fv | u.val ∈ finitePlaceIntegralSubgroup (n + 1) v} = 1)
    (hWeil : ∀ E : Set G[v,n], MeasurableSet E →
      (∫⁻ q, (∫⁻ u : Gn.N (n + 1) Fv,
        E.indicator (fun _ => (1 : ℝ≥0∞)) (u.val * q.out⁻¹) ∂μN) ∂μ) = μG E) :
    μ.restrict (finitePlaceLeftUnipotentProjection v '' (finitePlaceIntegralSubgroup (n + 1) v : Set G[v,n])) =
      (μG.restrict (finitePlaceIntegralSubgroup (n + 1) v : Set G[v,n])).map
        (finitePlaceLeftUnipotentProjection v) := by
  let L := finitePlaceIntegralSubgroup (n + 1) v
  let π := finitePlaceLeftUnipotentProjection (n := n) v
  let KQ := π '' (L : Set G[v,n])
  let LN : Set (Gn.N (n + 1) Fv) := {u | u.val ∈ L}
  have hLm : MeasurableSet (L : Set G[v,n]) := (finitePlaceIntegralSubgroup_isOpen _ v).measurableSet
  have hLNm : MeasurableSet LN := measurable_subtype_coe hLm
  have hKQo : IsOpen KQ := openMap_finitePlaceLeftUnipotentProjection v _ (finitePlaceIntegralSubgroup_isOpen _ v)
  have hKQm : MeasurableSet KQ := measurableSet_quotient.2
    (hKQo.preimage QuotientGroup.continuous_mk).measurableSet
  have hπ : Measurable π := measurable_finitePlaceLeftUnipotentProjection v
  ext E hEm
  change (μ.restrict KQ) E = ((μG.restrict (L : Set G[v,n])).map π) E
  rw [Measure.restrict_apply hEm, Measure.map_apply hπ hEm, Measure.restrict_apply (hπ hEm)]
  let B : Set G[v,n] := π ⁻¹' E ∩ (L : Set G[v,n])
  have hBm : MeasurableSet B := (hπ hEm).inter hLm
  have hv (q : FinitePlaceLeftUnipotentCosets v n) :
      (∫⁻ u : Gn.N (n + 1) Fv, B.indicator (fun _ => (1 : ℝ≥0∞))
        (u.val * q.out⁻¹) ∂μN) = (E ∩ KQ).indicator (fun _ => (1 : ℝ≥0∞)) q := by
    have hqπ (u : Gn.N (n + 1) Fv) : π (u.val * q.out⁻¹) = q :=
      (finitePlaceLeftUnipotentProjection_unipotent_mul v u _).trans (finitePlaceLeftUnipotentProjection_out v q)
    by_cases hq : q ∈ E ∩ KQ
    · obtain ⟨hqe, k, hk, hkq⟩ := hq
      let a : Gn.N (n + 1) Fv :=
        ⟨q.out⁻¹ * k⁻¹, (finitePlaceLeftUnipotentProjection_eq v).1 ((finitePlaceLeftUnipotentProjection_out v q).trans hkq.symm)⟩
      have ha : q.out⁻¹ = a.val * k := by
        change q.out⁻¹ = (q.out⁻¹ * k⁻¹) * k
        rw [inv_mul_cancel_right]
      have he (u : Gn.N (n + 1) Fv) : u.val * q.out⁻¹ ∈ B ↔ u * a ∈ LN := by
        have hleft : u.val * q.out⁻¹ ∈ π ⁻¹' E := by
          change π (u.val * q.out⁻¹) ∈ E
          rwa [hqπ]
        change (u.val * q.out⁻¹ ∈ π ⁻¹' E ∧ u.val * q.out⁻¹ ∈ L) ↔ (u.val * a.val) ∈ L
        rw [and_iff_right hleft, ha, ← mul_assoc]
        constructor
        · intro hg
          have h := L.mul_mem hg (L.inv_mem hk)
          rwa [mul_inv_cancel_right] at h
        · exact fun h => L.mul_mem h hk
      have hf (u : Gn.N (n + 1) Fv) :
          B.indicator (fun _ => (1 : ℝ≥0∞)) (u.val * q.out⁻¹) =
            LN.indicator (fun _ => (1 : ℝ≥0∞)) (u * a) := by
        by_cases hg : u * a ∈ LN
        · rw [Set.indicator_of_mem ((he u).2 hg), Set.indicator_of_mem hg]
        · rw [Set.indicator_of_notMem (fun hh => hg ((he u).1 hh)), Set.indicator_of_notMem hg]
      calc
        _ = ∫⁻ u : Gn.N (n + 1) Fv, LN.indicator (fun _ => (1 : ℝ≥0∞)) (u * a) ∂μN :=
          lintegral_congr hf
        _ = ∫⁻ u : Gn.N (n + 1) Fv, LN.indicator (fun _ => (1 : ℝ≥0∞)) u ∂μN :=
          (measurePreserving_mul_right μN a).lintegral_comp (measurable_const.indicator hLNm)
        _ = 1 := by rw [lintegral_indicator_const hLNm, one_mul]; exact hN
        _ = _ := (Set.indicator_of_mem (show q ∈ E ∩ KQ from ⟨hqe, k, hk, hkq⟩) (fun _ => (1 : ℝ≥0∞))).symm
    · have hf (u : Gn.N (n + 1) Fv) : u.val * q.out⁻¹ ∉ B := by
        rintro ⟨hu, huL⟩
        have he : q ∈ E := (hqπ u) ▸ hu
        have hK : q ∈ KQ := ⟨u.val * q.out⁻¹, huL, hqπ u⟩
        exact hq ⟨he, hK⟩
      simp only [Set.indicator_of_notMem hq, Set.indicator_of_notMem (hf _), lintegral_zero]
  change μ (E ∩ KQ) = μG B
  rw [← hWeil B hBm]
  simp_rw [hv]
  rw [lintegral_indicator_const (hEm.inter hKQm), one_mul]

/-- The existing finite-place integral subgroup as a Haar normalization compact. -/
noncomputable def finitePlaceIntegralPositiveCompact (v : FinPlace K) (n : ℕ) :
    TopologicalSpace.PositiveCompacts G[v,n] :=
  ⟨⟨(finitePlaceIntegralSubgroup (n + 1) v : Set G[v,n]), finitePlaceIntegralSubgroup_isCompact (n + 1) v⟩, by
    change (interior (finitePlaceIntegralSubgroup (n + 1) v : Set G[v,n])).Nonempty
    rw [(finitePlaceIntegralSubgroup_isOpen (n + 1) v).interior_eq]
    exact ⟨1, (finitePlaceIntegralSubgroup (n + 1) v).one_mem⟩⟩

/-- The normalized Haar measure of the actual integral orbit in the left
unipotent quotient. This measure has total mass one and is supported on
the single compact open orbit, not a global quotient Haar construction. -/
noncomputable def finitePlaceHyperspecialOrbitMeasure (v : FinPlace K) (n : ℕ) :
    Measure (FinitePlaceLeftUnipotentCosets v n) :=
  ((haarMeasure (finitePlaceIntegralPositiveCompact v n)).restrict
    (finitePlaceIntegralSubgroup (n + 1) v : Set G[v,n])).map (finitePlaceLeftUnipotentProjection v)

theorem finitePlaceHyperspecialOrbitMeasure_univ :
    finitePlaceHyperspecialOrbitMeasure v n Set.univ = 1 := by
  rw [finitePlaceHyperspecialOrbitMeasure,
    Measure.map_apply (measurable_finitePlaceLeftUnipotentProjection v) MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply_univ]
  exact haarMeasure_self (K₀ := finitePlaceIntegralPositiveCompact v n)

private theorem mass_map_restrict_integralSubgroup (μG : Measure G[v,n]) [IsHaarMeasure μG]
    {S : Set (FinitePlaceLeftUnipotentCosets v n)} (hS : IsOpen S) (hS1 : finitePlaceLeftUnipotentProjection v (1 : G[v,n]) ∈ S) :
    ((μG.restrict (finitePlaceIntegralSubgroup (n + 1) v : Set G[v,n])).map (finitePlaceLeftUnipotentProjection v)) S
        ≠ 0 ∧
      ((μG.restrict (finitePlaceIntegralSubgroup (n + 1) v : Set G[v,n])).map (finitePlaceLeftUnipotentProjection v)) S
        ≠ ⊤ := by
  have hSm : MeasurableSet S := measurableSet_quotient.2
    (hS.preimage QuotientGroup.continuous_mk).measurableSet
  have hπm := measurable_finitePlaceLeftUnipotentProjection (n := n) v
  have hK := finitePlaceIntegralSubgroup_isOpen (n + 1) v
  rw [Measure.map_apply hπm hSm, Measure.restrict_apply (hπm hSm)]
  exact ⟨((hS.preimage (continuous_finitePlaceLeftUnipotentProjection v)).inter hK).measure_ne_zero μG
    ⟨1, hS1, (finitePlaceIntegralSubgroup (n + 1) v).one_mem⟩,
    (lt_of_le_of_lt (measure_mono Set.inter_subset_right)
      (finitePlaceIntegralSubgroup_isCompact (n + 1) v).measure_lt_top).ne⟩

section GroupKernel

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- A single compact-open actual quotient test for the equal-rank JPSS
integrand, with no unramifiedness requirement on either representation. -/
private theorem exists_equalRank_unit_integrand
    (ρ : Representation ℂ G[v,n] V) (hρ : IsSmooth ρ) (l : V →ₗ[ℂ] ℂ) (hl : l ≠ 0)
    (τ : Representation ℂ G[v,n] W) (hτ : IsSmooth τ) (m : W →ₗ[ℂ] ℂ) (hm : m ≠ 0)
    (hcovl : ∀ (u : Gn.N (n + 1) Fv) w,
      l (ρ u.val w) = (upperUnipotentWhittakerCharacter v (n + 1) u).val * l w)
    (hcovm : ∀ (u : Gn.N (n + 1) Fv) z,
      m (τ u.val z) = ((upperUnipotentWhittakerCharacter v (n + 1) u)⁻¹).val * m z) :
    ∃ (w : V) (z : W) (D : Set (Fin (n + 1) → Fv)) (S : Set (FinitePlaceLeftUnipotentCosets v n)),
      IsCompact D ∧ IsClopen D ∧ IsCompact S ∧ IsOpen S ∧ finitePlaceLeftUnipotentProjection v (1 : G[v,n]) ∈ S ∧
      S ⊆ finitePlaceLeftUnipotentProjection v '' (finitePlaceIntegralSubgroup (n + 1) v : Set G[v,n]) ∧
      ∀ (g : G[v,n]) (s : ℂ),
        l (ρ g w) * m (τ g z) * D.indicator (fun _ => (1 : ℂ)) (lastMatrixRow g) *
          (‖g.val.det‖ : ℂ) ^ s = S.indicator (fun _ => (1 : ℂ)) (finitePlaceLeftUnipotentProjection v g) := by
  obtain ⟨w, z, M, hMle, hMo, hMc, hM⟩ := exists_levi_unit_pair v ρ hρ l hl τ hτ m hm hcovl hcovm
  let H := finitePlaceIntegralSubgroup (n + 1) v ⊓ (ρ.stabilizer w ⊓ τ.stabilizer z)
  have hHo : IsOpen (H : Set G[v,n]) :=
    (finitePlaceIntegralSubgroup_isOpen (n + 1) v).inter ((hρ w).inter (hτ z))
  have hHc : IsCompact (H : Set G[v,n]) :=
    (finitePlaceIntegralSubgroup_isCompact (n + 1) v).of_isClosed_subset
      (H.isClosed_of_isOpen hHo) inf_le_left
  let D := lastMatrixRow '' (H : Set G[v,n])
  have hDo : IsOpen D := openMap_lastMatrixRow _ hHo
  have hDc : IsCompact D := hHc.image continuous_lastMatrixRow
  let T : G[v,n] → ℂ := fun g => l (ρ g w) * m (τ g z)
  have hMT (A : Gn n Fv) : T (iL[v,n] A) =
      {a : Gn n Fv | ∃ u : Gn.N n Fv, ∃ b ∈ M, a = u.val * b}.indicator
        (fun _ => (1 : ℂ)) A := hM A
  have hTr (g k : G[v,n]) (hk : k ∈ H) : T (g * k) = T g := by
    have hw : ρ k w = w := hk.2.1
    have hz : τ k z = z := hk.2.2
    simp only [T, map_mul, Module.End.mul_apply, hw, hz]
  have hTu (u : Gn.N (n + 1) Fv) (g : G[v,n]) : T (u.val * g) = T g := by
    simp only [T, map_mul, Module.End.mul_apply, hcovl, hcovm]
    rw [mul_mul_mul_comm, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  let C : Set G[v,n] :=
    (fun p : Gn n Fv × G[v,n] => iL[v,n] p.1 * p.2) ''
      ((M : Set (Gn n Fv)) ×ˢ (H : Set G[v,n]))
  let S : Set (FinitePlaceLeftUnipotentCosets v n) := finitePlaceLeftUnipotentProjection v '' C
  have hCc : IsCompact C := (hMc.prod hHc).image
    ((continuous_subtype_val.comp continuous_mirabolicLevi |>.comp continuous_fst).mul continuous_snd)
  have hCo : IsOpen C := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨⟨A, k⟩, ⟨hA, hk⟩, rfl⟩
    have hU : IsOpen {x : G[v,n] | (iL[v,n] A)⁻¹ * x ∈ H} :=
      hHo.preimage (continuous_const.mul continuous_id)
    refine Filter.mem_of_superset (hU.mem_nhds ?_) ?_
    · change (iL[v,n] A)⁻¹ * (iL[v,n] A * k) ∈ H
      simpa using hk
    · intro g hg
      refine ⟨(A, (iL[v,n] A)⁻¹ * g), ⟨hA, hg⟩, ?_⟩
      change iL[v,n] A * ((iL[v,n] A)⁻¹ * g) = g
      exact mul_inv_cancel_left _ _
  have hS1 : finitePlaceLeftUnipotentProjection v (1 : G[v,n]) ∈ S := by
    refine ⟨1, ⟨(1, 1), ⟨M.one_mem, H.one_mem⟩, ?_⟩, rfl⟩
    change iL[v,n] 1 * 1 = 1
    simp
  have hSc : IsCompact S := hCc.image (continuous_finitePlaceLeftUnipotentProjection v)
  have hSo : IsOpen S := openMap_finitePlaceLeftUnipotentProjection v _ hCo
  have hS (g : G[v,n]) : finitePlaceLeftUnipotentProjection v g ∈ S ↔
      ∃ (u : Gn.N (n + 1) Fv), ∃ A ∈ M, ∃ k ∈ H, g = u.val * (iL[v,n] A * k) := by
    constructor
    · rintro ⟨_, ⟨⟨A, k⟩, ⟨hA, hk⟩, rfl⟩, he⟩
      let u : Gn.N (n + 1) Fv :=
        ⟨g * (iL[v,n] A * k)⁻¹, (finitePlaceLeftUnipotentProjection_eq v).1 he.symm⟩
      exact ⟨u, A, hA, k, hk, (inv_mul_cancel_right _ _).symm⟩
    · rintro ⟨u, A, hA, k, hk, rfl⟩
      refine ⟨_, ⟨(A, k), ⟨hA, hk⟩, rfl⟩, ?_⟩
      apply (finitePlaceLeftUnipotentProjection_eq v).2
      have he : (iL[v,n] A * k) * (u.val * (iL[v,n] A * k))⁻¹ = u.val⁻¹ := by
        rw [_root_.mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
      rw [he]
      exact (Gn.N (n + 1) Fv).inv_mem u.prop
  have hSK : S ⊆ finitePlaceLeftUnipotentProjection v '' (finitePlaceIntegralSubgroup (n + 1) v : Set G[v,n]) := by
    rintro _ ⟨_, ⟨⟨A, k⟩, ⟨hA, hk⟩, rfl⟩, rfl⟩
    exact ⟨iL[v,n] A * k, (finitePlaceIntegralSubgroup (n + 1) v).mul_mem
      (integral_levi v (hMle hA)) hk.1, rfl⟩
  refine ⟨w, z, D, S, hDc, ⟨hDc.isClosed, hDo⟩, hSc, hSo, hS1, hSK, ?_⟩
  intro g s
  change T g * D.indicator (fun _ => (1 : ℂ)) (lastMatrixRow g) *
    (‖g.val.det‖ : ℂ) ^ s = _
  by_cases hgS : finitePlaceLeftUnipotentProjection v g ∈ S
  · obtain ⟨u, A, hA, k, hk, rfl⟩ := (hS g).1 hgS
    have hu := N_le_mirabolicSubgroup (n + 1) Fv u.prop
    have hrow : lastMatrixRow (u.val * (iL[v,n] A * k)) ∈ D :=
      ⟨k, hk, (lastMatrixRow_mirabolic_mul hu _).trans
        (lastMatrixRow_mirabolic_mul (mirabolicLevi n Fv A).prop k) |>.symm⟩
    have hd : ‖(u.val * (iL[v,n] A * k)).val.det‖ = 1 := by
      rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul,
        unipotent_det v u, one_mul, levi_det v A, norm_mul,
        integral_det_norm_one v (hMle hA), integral_det_norm_one v hk.1, mul_one]
    have hAM : A ∈ {a : Gn n Fv | ∃ u : Gn.N n Fv, ∃ b ∈ M, a = u.val * b} :=
      ⟨1, A, hA, by simp⟩
    rw [hTu, hTr _ _ hk, hMT, Set.indicator_of_mem hAM,
      Set.indicator_of_mem hrow, hd, Complex.ofReal_one, Complex.one_cpow, mul_one,
      mul_one, Set.indicator_of_mem hgS]
  · rw [Set.indicator_of_notMem hgS]
    by_cases hgD : lastMatrixRow g ∈ D
    · obtain ⟨k, hk, hrow⟩ := hgD
      let p : mirabolicSubgroup (n + 1) Fv :=
        ⟨g * k⁻¹, (lastMatrixRow_eq_iff_mul_inv g k).1 hrow.symm⟩
      obtain ⟨b, hb⟩ := mirabolic_eq_column_mul_levi p
      let u := mirabolicColumnUnipotent n Fv (Multiplicative.ofAdd b)
      let A := mirabolicTopLeft p
      have he₀ : g * k⁻¹ = u.val * iL[v,n] A :=
        congrArg Subtype.val hb
      have he : g = u.val * (iL[v,n] A * k) := by
        simpa only [mul_assoc, inv_mul_cancel, mul_one] using congrArg (· * k) he₀
      have hnA : ¬ ∃ a : Gn.N n Fv, ∃ c ∈ M, A = a.val * c := by
        rintro ⟨a, c, hc, ha⟩
        let a' := mirabolicLeviUnipotent n Fv a
        apply hgS
        refine (hS g).2 ⟨u * a', c, hc, k, hk, ?_⟩
        rw [he, ha, map_mul]
        change u.val * ((a'.val * iL[v,n] c) * k) = (u.val * a'.val) * (iL[v,n] c * k)
        simp only [mul_assoc]
      have hnAM : A ∉ {a : Gn n Fv | ∃ u : Gn.N n Fv, ∃ b ∈ M, a = u.val * b} := hnA
      have hTg : T g = 0 := by
        rw [he, hTu, hTr _ _ hk, hMT, Set.indicator_of_notMem hnAM]
      rw [hTg, zero_mul, zero_mul]
    · rw [Set.indicator_of_notMem hgD, mul_zero, zero_mul]

/-- The unit test in the equal-rank case of JPSS, §2.7 (proof of (ii)).
A single triple works for every complex parameter, and the integral is
absolutely convergent. This statement allows any quotient Radon measure
that gives positive mass to nonempty open sets, so its normalization can
be specialized to the common Weil quotient measure. The coefficient
functions are evaluations of the supplied genuine smooth representations. -/
private theorem exists_equalRank_JPSS_unit_of_mass
    (ρ : Representation ℂ G[v,n] V) (hρ : IsSmooth ρ) (l : V →ₗ[ℂ] ℂ) (hl : l ≠ 0)
    (τ : Representation ℂ G[v,n] W) (hτ : IsSmooth τ) (m : W →ₗ[ℂ] ℂ) (hm : m ≠ 0)
    (hcovl : ∀ (u : Gn.N (n + 1) Fv) w,
      l (ρ u.val w) = (upperUnipotentWhittakerCharacter v (n + 1) u).val * l w)
    (hcovm : ∀ (u : Gn.N (n + 1) Fv) z,
      m (τ u.val z) = ((upperUnipotentWhittakerCharacter v (n + 1) u)⁻¹).val * m z)
    (μ : Measure (FinitePlaceLeftUnipotentCosets v n))
    (hμ : ∀ S : Set (FinitePlaceLeftUnipotentCosets v n), IsOpen S →
      finitePlaceLeftUnipotentProjection v (1 : G[v,n]) ∈ S →
      S ⊆ finitePlaceLeftUnipotentProjection v '' (finitePlaceIntegralSubgroup (n + 1) v : Set G[v,n]) → μ S ≠ 0 ∧ μ S ≠ ⊤) :
    ∃ (w : V) (z : W) (Φ : (Fin (n + 1) → Fv) → ℂ) (f : FinitePlaceLeftUnipotentCosets v n → ℂ),
      IsLocallyConstant Φ ∧ HasCompactSupport Φ ∧
      Function.support f ⊆ finitePlaceLeftUnipotentProjection v '' (finitePlaceIntegralSubgroup (n + 1) v : Set G[v,n]) ∧
      (∀ (g : G[v,n]) (s : ℂ), f (finitePlaceLeftUnipotentProjection v g) =
        l (ρ g w) * m (τ g z) * Φ (lastMatrixRow g) * (‖g.val.det‖ : ℂ) ^ s) ∧
      Integrable f μ ∧ (∫ x, f x ∂μ) = 1 := by
  obtain ⟨w, z, D, S, hDc, hD, _, hSo, hS1, hSK, h⟩ :=
    exists_equalRank_unit_integrand v ρ hρ l hl τ hτ m hm hcovl hcovm
  have hSm : MeasurableSet S := by
    apply measurableSet_quotient.2
    exact (hSo.preimage QuotientGroup.continuous_mk).measurableSet
  obtain ⟨hμSne, hμSfin⟩ := hμ S hSo hS1 hSK
  have hμSpos : 0 < μ.real S := ENNReal.toReal_pos hμSne hμSfin
  let c : ℂ := (μ.real S : ℂ)⁻¹
  let Φ : LocallyConstant (Fin (n + 1) → Fv) ℂ := (LocallyConstant.const _ c).indicator hD
  let f : FinitePlaceLeftUnipotentCosets v n → ℂ := S.indicator (fun _ => c)
  have hφsupp : Function.support (Φ : (Fin (n + 1) → Fv) → ℂ) ⊆ D := by
    intro x hx
    by_contra hn
    exact hx (Set.indicator_of_notMem hn (fun _ => c))
  have hφcompact : HasCompactSupport (Φ : (Fin (n + 1) → Fv) → ℂ) :=
    hDc.of_isClosed_subset isClosed_closure (closure_minimal hφsupp hD.isClosed)
  refine ⟨w, z, Φ, f, Φ.isLocallyConstant, hφcompact, ?_, ?_, ?_, ?_⟩
  · intro x hx
    apply hSK
    by_contra hn
    exact hx (Set.indicator_of_notMem hn _)
  · intro g s
    have hφ (x : Fin (n + 1) → Fv) :
        Φ x = c * D.indicator (fun _ => (1 : ℂ)) x := by
      change D.indicator (fun _ => c) x = _
      by_cases hx : x ∈ D
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, mul_one]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
    rw [hφ]
    calc
      f (finitePlaceLeftUnipotentProjection v g) =
          c * S.indicator (fun _ => (1 : ℂ)) (finitePlaceLeftUnipotentProjection v g) := by
        change S.indicator (fun _ => c) _ = _
        by_cases hx : finitePlaceLeftUnipotentProjection v g ∈ S
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, mul_one]
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
      _ = _ := by rw [← h g s]; ring
  · exact (integrableOn_const (C := c) hμSfin).integrable_indicator hSm
  · have hn : (μ.real S : ℂ) ≠ 0 := by exact_mod_cast hμSpos.ne'
    show (∫ x, S.indicator (fun _ => c) x ∂μ) = _
    rw [integral_indicator_const c hSm]
    exact mul_inv_cancel₀ hn

/-- Equal-rank JPSS's local unit test (proof of §2.7(ii), p. 393). The
same vectors and Schwartz function give the unit integral at every s;
the integral is absolutely convergent. The normalization here is the
actual normalized Haar measure on the integral orbit. -/
theorem exists_equalRank_JPSS_unit
    (ρ : Representation ℂ G[v,n] V) (hρ : IsSmooth ρ) (l : V →ₗ[ℂ] ℂ) (hl : l ≠ 0)
    (τ : Representation ℂ G[v,n] W) (hτ : IsSmooth τ) (m : W →ₗ[ℂ] ℂ) (hm : m ≠ 0)
    (hcovl : ∀ (u : Gn.N (n + 1) Fv) w,
      l (ρ u.val w) = (upperUnipotentWhittakerCharacter v (n + 1) u).val * l w)
    (hcovm : ∀ (u : Gn.N (n + 1) Fv) z,
      m (τ u.val z) = ((upperUnipotentWhittakerCharacter v (n + 1) u)⁻¹).val * m z) :
    ∃ (w : V) (z : W) (Φ : (Fin (n + 1) → Fv) → ℂ) (f : FinitePlaceLeftUnipotentCosets v n → ℂ),
      IsLocallyConstant Φ ∧ HasCompactSupport Φ ∧
      Function.support f ⊆ finitePlaceLeftUnipotentProjection v '' (finitePlaceIntegralSubgroup (n + 1) v : Set G[v,n]) ∧
      (∀ (g : G[v,n]) (s : ℂ), f (finitePlaceLeftUnipotentProjection v g) =
        l (ρ g w) * m (τ g z) * Φ (lastMatrixRow g) * (‖g.val.det‖ : ℂ) ^ s) ∧
      Integrable f (finitePlaceHyperspecialOrbitMeasure v n) ∧
      (∫ x, f x ∂finitePlaceHyperspecialOrbitMeasure v n) = 1 := by
  apply exists_equalRank_JPSS_unit_of_mass v ρ hρ l hl τ hτ m hm hcovl hcovm
  intro S hSo hS1 _
  exact mass_map_restrict_integralSubgroup (n := n) v
    (haarMeasure (finitePlaceIntegralPositiveCompact v n)) hSo hS1

/-- The same unit test for a full quotient Haar measure satisfying the
defining Weil formula with vol(N ∩ K)=1. No construction of the full
quotient measure is needed, since the chosen test is supported on the
integral orbit. -/
theorem exists_equalRank_JPSS_unit_of_weil
    (ρ : Representation ℂ G[v,n] V) (hρ : IsSmooth ρ) (l : V →ₗ[ℂ] ℂ) (hl : l ≠ 0)
    (τ : Representation ℂ G[v,n] W) (hτ : IsSmooth τ) (m : W →ₗ[ℂ] ℂ) (hm : m ≠ 0)
    (hcovl : ∀ (u : Gn.N (n + 1) Fv) w,
      l (ρ u.val w) = (upperUnipotentWhittakerCharacter v (n + 1) u).val * l w)
    (hcovm : ∀ (u : Gn.N (n + 1) Fv) z,
      m (τ u.val z) = ((upperUnipotentWhittakerCharacter v (n + 1) u)⁻¹).val * m z)
    (μG : Measure G[v,n]) [IsHaarMeasure μG]
    (μN : Measure (Gn.N (n + 1) Fv)) [IsMulRightInvariant μN]
    (μ : Measure (FinitePlaceLeftUnipotentCosets v n))
    (hN : μN {u : Gn.N (n + 1) Fv | u.val ∈ finitePlaceIntegralSubgroup (n + 1) v} = 1)
    (hWeil : ∀ E : Set G[v,n], MeasurableSet E →
      (∫⁻ q, (∫⁻ u : Gn.N (n + 1) Fv,
        E.indicator (fun _ => (1 : ℝ≥0∞)) (u.val * q.out⁻¹) ∂μN) ∂μ) = μG E) :
    ∃ (w : V) (z : W) (Φ : (Fin (n + 1) → Fv) → ℂ) (f : FinitePlaceLeftUnipotentCosets v n → ℂ),
      IsLocallyConstant Φ ∧ HasCompactSupport Φ ∧
      Function.support f ⊆ finitePlaceLeftUnipotentProjection v '' (finitePlaceIntegralSubgroup (n + 1) v : Set G[v,n]) ∧
      (∀ (g : G[v,n]) (s : ℂ), f (finitePlaceLeftUnipotentProjection v g) =
        l (ρ g w) * m (τ g z) * Φ (lastMatrixRow g) * (‖g.val.det‖ : ℂ) ^ s) ∧
      Integrable f μ ∧ (∫ x, f x ∂μ) = 1 := by
  apply exists_equalRank_JPSS_unit_of_mass v ρ hρ l hl τ hτ m hm hcovl hcovm μ
  intro S hSo hS1 hSub
  have hSm : MeasurableSet S := measurableSet_quotient.2
    (hSo.preimage QuotientGroup.continuous_mk).measurableSet
  have he : μ S = ((μG.restrict (finitePlaceIntegralSubgroup (n + 1) v : Set G[v,n])).map
      (finitePlaceLeftUnipotentProjection v)) S := by
    rw [← restrict_weilMeasure_eq_map_integralSubgroup v μG μN μ hN hWeil,
      Measure.restrict_apply hSm, Set.inter_eq_left.mpr hSub]
  rw [he]
  exact mass_map_restrict_integralSubgroup v μG hSo hS1

end GroupKernel

end TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
