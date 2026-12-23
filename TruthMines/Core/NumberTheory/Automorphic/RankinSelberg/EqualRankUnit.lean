/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.MirabolicStandardTest
public import TruthMines.Core.NumberTheory.Automorphic.LocalIntegralDeterminant
public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.WeilQuotient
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
The adopted full Weil quotient measure is used directly.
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
      M ≤ finitePlaceIntegralSubgroup n v ∧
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

  obtain ⟨f, hfloc, hfcov, hfsupp, hfM⟩ :=
    exists_normalized_covariant_coset_function (Gn.N n Fv).subtype
      (upperUnipotentWhittakerCharacter v n) M hMo
      (fun u hu => upperUnipotentWhittakerCharacter_integral v u (hMle hu))
  have hf : IsMirabolicCompactTest v f := ⟨hfloc, hfcov, M, hMc, hfsupp⟩
  obtain ⟨w, hw⟩ := exists_compact_whittaker_test v ρ hρ l hl hcovl f hf
  refine ⟨w, z, M, hMle, fun A => ?_⟩
  change l (ρ (mirabolicLevi n Fv A).val w) * P A = _
  rw [hw A]
  let S : Set (Gn n Fv) := {a | ∃ u : Gn.N n Fv, ∃ b ∈ M, a = u.val * b}
  change f A * P A = S.indicator (fun _ => (1 : ℂ)) A
  by_cases hA : A ∈ S
  · rw [Set.indicator_of_mem hA]
    obtain ⟨u, b, hb, rfl⟩ := hA
    have hfa := hfcov u b
    change f (u.val * b) = (upperUnipotentWhittakerCharacter v n u).val * f b at hfa
    have hb1 : P b = 1 := by simpa using (hPr 1 b hb).trans hP1
    rw [hfa, hfM b hb, mul_one, hPu, hb1, mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  · have hz : f A = 0 := by
      by_contra hn
      exact hA (hfsupp A hn)
    rw [Set.indicator_of_notMem hA, hz, zero_mul]

end TestVectors

open MeasureTheory.Measure
open TruthMines.Core.MeasureTheory.InverseCoset
open scoped ENNReal

private theorem mass_map_restrict_integralSubgroup (μG : Measure G[v,n]) [IsHaarMeasure μG]
    {S : Set (LeftUnipotentQuotient (n + 1) v)} (hS : IsOpen S) (hS1 : leftUnipotentProjection v (1 : G[v,n]) ∈ S) :
    ((μG.restrict (finitePlaceIntegralSubgroup (n + 1) v : Set G[v,n])).map (leftUnipotentProjection v)) S
        ≠ 0 ∧
      ((μG.restrict (finitePlaceIntegralSubgroup (n + 1) v : Set G[v,n])).map (leftUnipotentProjection v)) S
        ≠ ⊤ := by
  have hSm : MeasurableSet S := measurableSet_quotient.2
    (hS.preimage QuotientGroup.continuous_mk).measurableSet
  have hπm := measurable_inverseCoset (Gn.N (n+1) Fv)
  have hK := finitePlaceIntegralSubgroup_isOpen (n + 1) v
  rw [Measure.map_apply hπm hSm, Measure.restrict_apply (hπm hSm)]
  exact ⟨((hS.preimage (continuous_inverseCoset (Gn.N (n+1) Fv))).inter hK).measure_ne_zero μG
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
    ∃ (w : V) (z : W) (D : Set (Fin (n + 1) → Fv)) (S : Set (LeftUnipotentQuotient (n + 1) v)),
      IsCompact D ∧ IsClopen D ∧ IsOpen S ∧ leftUnipotentProjection v (1 : G[v,n]) ∈ S ∧
      S ⊆ leftUnipotentProjection v '' (finitePlaceIntegralSubgroup (n + 1) v : Set G[v,n]) ∧
      ∀ (g : G[v,n]) (s : ℂ),
        l (ρ g w) * m (τ g z) * D.indicator (fun _ => (1 : ℂ)) (lastMatrixRow g) *
          (finitePlaceDetModule v g : ℂ) ^ s = S.indicator (fun _ => (1 : ℂ)) (leftUnipotentProjection v g) := by
  obtain ⟨w, z, M, hMle, hM⟩ := exists_levi_unit_pair v ρ hρ l hl τ hτ m hm hcovl hcovm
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
  let S : Set (LeftUnipotentQuotient (n + 1) v) := leftUnipotentProjection v '' C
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
  have hS1 : leftUnipotentProjection v (1 : G[v,n]) ∈ S := by
    refine ⟨1, ⟨(1, 1), ⟨M.one_mem, H.one_mem⟩, ?_⟩, rfl⟩
    change iL[v,n] 1 * 1 = 1
    simp
  have hSo : IsOpen S := isOpenMap_inverseCoset (Gn.N (n+1) Fv) _ hCo
  have hS (g : G[v,n]) : leftUnipotentProjection v g ∈ S ↔
      ∃ (u : Gn.N (n + 1) Fv), ∃ A ∈ M, ∃ k ∈ H, g = u.val * (iL[v,n] A * k) := by
    constructor
    · rintro ⟨_, ⟨⟨A, k⟩, ⟨hA, hk⟩, rfl⟩, he⟩
      obtain ⟨u, hu⟩ := (inverseCoset_eq_iff (Gn.N (n+1) Fv) _ _).1 he
      exact ⟨u, A, hA, k, hk, hu⟩
    · rintro ⟨u, A, hA, k, hk, rfl⟩
      refine ⟨_, ⟨(A, k), ⟨hA, hk⟩, rfl⟩, ?_⟩
      exact (inverseCoset_subgroup_mul (Gn.N (n+1) Fv) u _).symm
  have hSK : S ⊆ leftUnipotentProjection v '' (finitePlaceIntegralSubgroup (n + 1) v : Set G[v,n]) := by
    rintro _ ⟨_, ⟨⟨A, k⟩, ⟨hA, hk⟩, rfl⟩, rfl⟩
    exact ⟨iL[v,n] A * k, (finitePlaceIntegralSubgroup (n + 1) v).mul_mem
      (integral_levi v (hMle hA)) hk.1, rfl⟩
  refine ⟨w, z, D, S, hDc, ⟨hDc.isClosed, hDo⟩, hSo, hS1, hSK, ?_⟩
  intro g s
  change T g * D.indicator (fun _ => (1 : ℂ)) (lastMatrixRow g) *
    (finitePlaceDetModule v g : ℂ) ^ s = _
  by_cases hgS : leftUnipotentProjection v g ∈ S
  · obtain ⟨u, A, hA, k, hk, rfl⟩ := (hS g).1 hgS
    have hu := N_le_mirabolicSubgroup (n + 1) Fv u.prop
    have hrow : lastMatrixRow (u.val * (iL[v,n] A * k)) ∈ D :=
      ⟨k, hk, (lastMatrixRow_mirabolic_mul hu _).trans
        (lastMatrixRow_mirabolic_mul (mirabolicLevi n Fv A).prop k) |>.symm⟩
    have hdu : u.val.val.det = 1 :=
      (show (Pattern.full (n + 1)).Fits u.val.val from u.prop).det
    have hd : ‖(u.val * (iL[v,n] A * k)).val.det‖ = 1 := by
      rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul,
        hdu, one_mul, levi_det v A, norm_mul,
        finitePlaceIntegralSubgroup_norm_det v (hMle hA), finitePlaceIntegralSubgroup_norm_det v hk.1, mul_one]
    have hModule : finitePlaceDetModule v (u.val * (iL[v,n] A * k)) = 1 := by
      rw [finitePlaceDetModule_eq_norm_pow_deg, hd, one_pow]
    have hAM : A ∈ {a : Gn n Fv | ∃ u : Gn.N n Fv, ∃ b ∈ M, a = u.val * b} :=
      ⟨1, A, hA, by simp⟩
    rw [hTu, hTr _ _ hk, hMT, Set.indicator_of_mem hAM,
      Set.indicator_of_mem hrow, hModule, Complex.ofReal_one, Complex.one_cpow, mul_one,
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
absolutely convergent. The measure only needs strictly positive finite
mass on the open subsets of the integral orbit containing the identity
class. The coefficient
functions are evaluations of the supplied genuine smooth representations. -/
private theorem exists_equalRank_JPSS_unit_of_mass
    (ρ : Representation ℂ G[v,n] V) (hρ : IsSmooth ρ) (l : V →ₗ[ℂ] ℂ) (hl : l ≠ 0)
    (τ : Representation ℂ G[v,n] W) (hτ : IsSmooth τ) (m : W →ₗ[ℂ] ℂ) (hm : m ≠ 0)
    (hcovl : ∀ (u : Gn.N (n + 1) Fv) w,
      l (ρ u.val w) = (upperUnipotentWhittakerCharacter v (n + 1) u).val * l w)
    (hcovm : ∀ (u : Gn.N (n + 1) Fv) z,
      m (τ u.val z) = ((upperUnipotentWhittakerCharacter v (n + 1) u)⁻¹).val * m z)
    (μ : Measure (LeftUnipotentQuotient (n + 1) v))
    (hμ : ∀ S : Set (LeftUnipotentQuotient (n + 1) v), IsOpen S →
      leftUnipotentProjection v (1 : G[v,n]) ∈ S →
      S ⊆ leftUnipotentProjection v '' (finitePlaceIntegralSubgroup (n + 1) v : Set G[v,n]) → μ S ≠ 0 ∧ μ S ≠ ⊤) :
    ∃ (w : V) (z : W) (Φ : (Fin (n + 1) → Fv) → ℂ) (f : LeftUnipotentQuotient (n + 1) v → ℂ),
      IsLocallyConstant Φ ∧ HasCompactSupport Φ ∧
      Function.support f ⊆ leftUnipotentProjection v '' (finitePlaceIntegralSubgroup (n + 1) v : Set G[v,n]) ∧
      (∀ (g : G[v,n]) (s : ℂ), f (leftUnipotentProjection v g) =
        l (ρ g w) * m (τ g z) * Φ (lastMatrixRow g) * (finitePlaceDetModule v g : ℂ) ^ s) ∧
      Integrable f μ ∧ (∫ x, f x ∂μ) = 1 := by
  obtain ⟨w, z, D, S, hDc, hD, hSo, hS1, hSK, h⟩ :=
    exists_equalRank_unit_integrand v ρ hρ l hl τ hτ m hm hcovl hcovm
  have hSm : MeasurableSet S := by
    apply measurableSet_quotient.2
    exact (hSo.preimage QuotientGroup.continuous_mk).measurableSet
  obtain ⟨hμSne, hμSfin⟩ := hμ S hSo hS1 hSK
  have hμSpos : 0 < μ.real S := ENNReal.toReal_pos hμSne hμSfin
  let c : ℂ := (μ.real S : ℂ)⁻¹
  let Φ : LocallyConstant (Fin (n + 1) → Fv) ℂ := (LocallyConstant.const _ c).indicator hD
  let f : LeftUnipotentQuotient (n + 1) v → ℂ := S.indicator (fun _ => c)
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
      f (leftUnipotentProjection v g) =
          c * S.indicator (fun _ => (1 : ℂ)) (leftUnipotentProjection v g) := by
        change S.indicator (fun _ => c) _ = _
        by_cases hx : leftUnipotentProjection v g ∈ S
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
the integral is absolutely convergent. The measure is the adopted full normalized quotient Haar measure. -/
theorem exists_equalRank_JPSS_unit
    (ρ : Representation ℂ G[v,n] V) (hρ : IsSmooth ρ) (l : V →ₗ[ℂ] ℂ) (hl : l ≠ 0)
    (τ : Representation ℂ G[v,n] W) (hτ : IsSmooth τ) (m : W →ₗ[ℂ] ℂ) (hm : m ≠ 0)
    (hcovl : ∀ (u : Gn.N (n + 1) Fv) w,
      l (ρ u.val w) = (upperUnipotentWhittakerCharacter v (n + 1) u).val * l w)
    (hcovm : ∀ (u : Gn.N (n + 1) Fv) z,
      m (τ u.val z) = ((upperUnipotentWhittakerCharacter v (n + 1) u)⁻¹).val * m z) :
    ∃ (w : V) (z : W) (Φ : (Fin (n + 1) → Fv) → ℂ) (f : LeftUnipotentQuotient (n + 1) v → ℂ),
      IsLocallyConstant Φ ∧ HasCompactSupport Φ ∧
      Function.support f ⊆ leftUnipotentProjection v '' (finitePlaceIntegralSubgroup (n + 1) v : Set G[v,n]) ∧
      (∀ (g : G[v,n]) (s : ℂ), f (leftUnipotentProjection v g) =
        l (ρ g w) * m (τ g z) * Φ (lastMatrixRow g) * (finitePlaceDetModule v g : ℂ) ^ s) ∧
      Integrable f (leftUnipotentQuotientMeasure (n+1) v) ∧
      (∫ x, f x ∂leftUnipotentQuotientMeasure (n+1) v) = 1 := by
  apply exists_equalRank_JPSS_unit_of_mass v ρ hρ l hl τ hτ m hm hcovl hcovm
  intro S hSo hS1 hSub
  have hSm : MeasurableSet S := hSo.measurableSet
  have he : leftUnipotentQuotientMeasure (n+1) v S =
      (((finitePlaceSphericalHaar (n+1) v).restrict
        (finitePlaceIntegralSubgroup (n+1) v : Set G[v,n])).map (leftUnipotentProjection v)) S := by
    rw [← leftUnipotentQuotientMeasure_restrict_integralGroup v,
      Measure.restrict_apply hSm, Set.inter_eq_left.mpr hSub]
  rw [he]
  exact mass_map_restrict_integralSubgroup v (finitePlaceSphericalHaar (n+1) v) hSo hS1

end GroupKernel

end TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
