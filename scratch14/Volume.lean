import Mathlib.Analysis.Convex.Measure
import TruthMines.Core.NumberTheory.EllipticArithmetic.MordellWeil.Invariants
import TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic.ProductGauge
import TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer.Finite
import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.HasseWeilLSeries
import Mathlib.Analysis.Meromorphic.TrailingCoefficient
import Mathlib.Algebra.Module.ZLattice.Covolume

set_option autoImplicit false
noncomputable section
open TruthMines.Core.NumberTheory.EllipticArithmetic
open Adelic Selmer
open Filter MeasureTheory
open scoped Classical Topology Pointwise

namespace BlochVolume

variable (F : IntermediateField ℚ ℂ) [NumberField F]
variable (W : WeierstrassCurve F) [W.IsElliptic]

def torsionSize : ℕ := Nat.card (AddCommGroup.torsion W.toAffine.Point)
def globalMass : ℝ :=
  Nat.card (pointSha F W) * (adelicTamagawaMeasure W Set.univ).toReal

def agrees (L : ℂ → ℂ) : Prop :=
  Meromorphic L ∧ AnalyticAt ℂ L 1 ∧
  ∀ s, 3 / 2 < s.re → L s = W.LSeries s

def leading (L : ℂ → ℂ) : Prop :=
  meromorphicOrderAt L 1 = (Module.finrank ℤ W.toAffine.Point : ℕ) ∧
  meromorphicTrailingCoeffAt L 1 =
    ((globalMass F W * mordellWeilRegulator W / (torsionSize F W : ℝ)^2 : ℝ) : ℂ)

def directions {r : ℕ} (P : Fin r → W.toAffine.Point) (x : W.toAffine.Point) : Fin r → ℝ :=
  fun i ↦ numberFieldNeronTatePairing W x (P i)

def boxCount {r : ℕ} (P : Fin r → W.toAffine.Point) (X : ℝ) : ℕ :=
  Nat.card {x : W.toAffine.Point // directions F W P x ∈ X • Set.Icc (0 : Fin r → ℝ) 1}

def heat (t : ℝ) : ℝ :=
  ∑' x : W.toAffine.Point, Real.exp (- Real.pi * t * numberFieldNeronTatePairing W x x)

def boxMassLaw {r : ℕ} (P : Fin r → W.toAffine.Point) (L : ℂ → ℂ) : Prop :=
  Tendsto (fun X : ℕ ↦ L (1 + ((X : ℂ)⁻¹)) * boxCount F W P X * torsionSize F W)
    atTop (𝓝 (globalMass F W : ℂ))

def heatMassLaw (L : ℂ → ℂ) : Prop :=
  Tendsto (fun t : ℝ ↦ L (1 + t) * (heat F W t : ℂ)^2)
    (𝓝[>] 0) (𝓝 (globalMass F W : ℂ))

variable {r : ℕ} (P : Fin r → W.toAffine.Point)
variable (hi : LinearIndependent ℤ P) (hg : pointLattice W P = ⊤)

include hi hg in
theorem heightLattice :
    ∃ b : Module.Basis (Fin r) ℝ (Fin r → ℝ),
      (∀ i, b i = directions F W P (P i)) ∧
      ∃ e : W.toAffine.Point ≃
        (Submodule.span ℤ (Set.range b)) × AddCommGroup.torsion W.toAffine.Point,
        ∀ x, (e x).1.val = directions F W P x := by
  let H := numberFieldBsdHeightMatrix W P
  have hdet : H.det ≠ 0 := (numberFieldBsdHeightMatrix_posDef W hi).det_pos.ne'
  let b := basisOfLinearIndependentOfCardEqFinrank' (fun i ↦ H i)
    (Matrix.linearIndependent_rows_of_det_ne_zero hdet) (by simp)
  have hb : ∀ i, b i = directions F W P (P i) := by
    intro i
    rw [show ⇑b = fun i ↦ H i from coe_basisOfLinearIndependentOfCardEqFinrank' ..]
    rfl
  refine ⟨b,hb,?_⟩
  have hspan : Submodule.span ℤ (Set.range (modTorsion W ∘ P)) = ⊤ :=
    Submodule.toAddSubgroup_injective ((pointLattice_eq_span W P).symm.trans hg)
  let A := Module.Basis.mk ((linearIndependent_modTorsion_iff W P).mpr hi) hspan.ge
  have hA : ⇑A = modTorsion W ∘ P := Module.Basis.coe_mk ..
  let L := Submodule.span ℤ (Set.range b)
  let g : PointsModTorsion W ≃ₗ[ℤ] L := A.equiv (b.restrictScalars ℤ) (Equiv.refl _)
  let d : W.toAffine.Point →+ (Fin r → ℝ) :=
    { toFun := directions F W P
      map_zero' := funext (fun i ↦ numberFieldNeronTatePairing_zero_left W (P i))
      map_add' := fun x y ↦ funext (fun i ↦ numberFieldNeronTatePairing_add_left W x y (P i)) }
  let f := QuotientAddGroup.lift (AddCommGroup.torsion W.toAffine.Point) d (by
    intro x hx
    exact funext (fun i ↦ numberFieldNeronTatePairing_eq_zero_of_torsion W hx (P i)))
  have hg' : L.subtype ∘ₗ g.toLinearMap = f.toIntLinearMap := by
    apply A.ext
    intro i
    change (g (A i)).val = f (A i)
    rw [show g (A i) = (b.restrictScalars ℤ) i from Module.Basis.equiv_apply ..,
        Module.Basis.restrictScalars_apply, hb, hA]
    rfl
  choose s hs using (show Function.Surjective (modTorsion W) from QuotientAddGroup.mk'_surjective _)
  have hm : ∀ x, x - s (modTorsion W x) ∈ AddCommGroup.torsion W.toAffine.Point := by
    intro x
    rw [← QuotientAddGroup.eq_zero_iff]
    change modTorsion W _ = 0
    rw [map_sub,hs,sub_self]
  let e : W.toAffine.Point ≃ L × AddCommGroup.torsion W.toAffine.Point :=
    { toFun := fun x ↦ (g (modTorsion W x), ⟨x - s (modTorsion W x),hm x⟩)
      invFun := fun a ↦ a.2 + s (g.symm a.1)
      left_inv := fun x ↦ by simp
      right_inv := fun a ↦ by
        have h0 : modTorsion W a.2 = 0 := (QuotientAddGroup.eq_zero_iff _).mpr a.2.2
        simp [map_add,h0,hs] }
  exact ⟨e,fun x ↦ DFunLike.congr_fun hg' (modTorsion W x)⟩

theorem countProduct {A T V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : Submodule ℤ V) (e : A ≃ L × T)
    (d : A → V) (he : ∀ x, (e x).1.val = d x) (S : Set V) (c : ℝ) (hc : c ≠ 0) :
    Nat.card {x : A // d x ∈ c • S} =
      Nat.card ↥(S ∩ (c⁻¹ • (L : Set V))) * Nat.card T := by
  let u : {y : L // (y : V) ∈ c • S} ≃ ↥(S ∩ (c⁻¹ • (L : Set V))) :=
    { toFun := fun y ↦ ⟨c⁻¹ • (y.val : V),
        (Set.mem_smul_set_iff_inv_smul_mem₀ hc _ _).mp y.property,
        Set.smul_mem_smul_set y.val.property⟩
      invFun := fun y ↦ ⟨⟨c • y.val,
        (Set.mem_inv_smul_set_iff₀ hc (L : Set V) _).mp y.property.2⟩,
        Set.smul_mem_smul_set y.property.1⟩
      left_inv := fun y ↦ Subtype.ext (Subtype.ext (smul_inv_smul₀ hc _))
      right_inv := fun y ↦ Subtype.ext (inv_smul_smul₀ hc _) }
  rw [← Nat.card_prod]
  apply Nat.card_congr
  let e₁ := e.subtypeEquiv (p := fun x ↦ d x ∈ c • S)
    (q := fun y ↦ (y.1 : V) ∈ c • S) (fun x ↦ by rw [he])
  let e₂ : {y : L × T // (y.1 : V) ∈ c • S} ≃ {y : L // (y : V) ∈ c • S} × T :=
    { toFun := fun y ↦ (⟨y.val.1,y.2⟩,y.val.2)
      invFun := fun y ↦ ⟨(y.1,y.2),y.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact e₁.trans (e₂.trans (u.prodCongr (Equiv.refl T)))

include hi hg in
theorem latticeLimit :
    Tendsto (fun n : ℕ ↦ (boxCount F W P n : ℝ) / (n : ℝ)^r) atTop
      (𝓝 (torsionSize F W / mordellWeilRegulator W)) := by
  obtain ⟨b,hb,e,he⟩ := heightLattice F W P hi hg
  let L := Submodule.span ℤ (Set.range b)
  let S := Set.Icc (0 : Fin r → ℝ) 1
  have hc : ZLattice.covolume L volume = mordellWeilRegulator W := by
    rw [ZLattice.covolume_eq_det L (b.restrictScalars ℤ)]
    have H : Matrix.of (Subtype.val ∘ ⇑(b.restrictScalars ℤ)) = numberFieldBsdHeightMatrix W P := by
      ext i j
      rw [Matrix.of_apply,Function.comp_apply,Module.Basis.restrictScalars_apply,hb]
      rfl
    rw [H]
    change |numberFieldBsdRegulator W P| = _
    rw [numberFieldBsdRegulator_eq_mordellWeilRegulator W P hi hg,
      abs_of_pos (mordellWeilRegulator_pos W)]
  have hV : volume.real S = 1 := by simp [S,Measure.real,Real.volume_Icc_pi]
  have h := (ZLattice.covolume.tendsto_card_div_pow L (b.restrictScalars ℤ)
    (s := S) isCompact_Icc.isBounded measurableSet_Icc
      ((convex_Icc (𝕜 := ℝ) ..).addHaar_frontier volume)).mul_const (torsionSize F W : ℝ)
  rw [hV,hc,Fintype.card_fin,one_div,inv_mul_eq_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  dsimp only [boxCount,torsionSize]
  rw [countProduct L e _ he S _ hn', Nat.cast_mul,div_mul_eq_mul_div]

theorem centralSampling {L : ℂ → ℂ} {m : ℕ} (hL : AnalyticAt ℂ L 1)
    (hr : meromorphicOrderAt L 1 = (m : WithTop ℤ)) :
    Tendsto (fun n : ℕ ↦ L (1 + (n : ℂ)⁻¹) * (n : ℂ)^m) atTop
      (𝓝 (meromorphicTrailingCoeffAt L 1)) := by
  have ht : Tendsto (fun n : ℕ ↦ 1 + (n : ℂ)⁻¹) atTop (𝓝[≠] 1) := by
    rw [tendsto_nhdsWithin_iff]
    have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    refine ⟨by simpa using h0.ofReal.const_add (1 : ℂ),?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [hn.ne']
  have h := hL.meromorphicAt.tendsto_nhds_meromorphicTrailingCoeffAt.comp ht
  rw [hr,show ((m : WithTop ℤ)).untop₀ = (m : ℤ) from rfl] at h
  simpa [Function.comp_def,zpow_neg,mul_comm] using h

include hi hg in
theorem boxNormalisation {L : ℂ → ℂ} (hL : agrees F W L)
    (hr : meromorphicOrderAt L 1 = (Module.finrank ℤ W.toAffine.Point : ℕ)) :
    boxMassLaw F W P L ↔ leading F W L := by
  have hspan : Submodule.span ℤ (Set.range (modTorsion W ∘ P)) = ⊤ :=
    Submodule.toAddSubgroup_injective ((pointLattice_eq_span W P).symm.trans hg)
  have hdim : Module.finrank ℤ W.toAffine.Point = r := by
    rw [← finrank_pointsModTorsion, Module.finrank_eq_card_basis
      (Module.Basis.mk ((linearIndependent_modTorsion_iff W P).mpr hi) hspan.ge), Fintype.card_fin]
  let C := meromorphicTrailingCoeffAt L (1 : ℂ)
  let R := (mordellWeilRegulator W : ℂ)
  let T := (torsionSize F W : ℂ)
  have hR : R ≠ 0 := Complex.ofReal_ne_zero.mpr (mordellWeilRegulator_pos W).ne'
  have hT : T ≠ 0 := by
    have : Finite (AddCommGroup.torsion W.toAffine.Point) := WeierstrassCurve.Affine.finite_torsion
    exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hh : Tendsto (fun n : ℕ ↦ L (1 + (n : ℂ)⁻¹) * boxCount F W P n * T) atTop
      (𝓝 (C * (T/R) * T)) := by
    have hs := centralSampling (m := r) hL.2.1 (by rw [← hdim];exact hr)
    have hB := (latticeLimit F W P hi hg).ofReal
    simp only [Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_pow] at hB
    refine ((hs.mul hB).mul_const T).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  simp only [leading,hr,true_and,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_natCast]
  constructor
  · intro h
    have eh := tendsto_nhds_unique hh h
    change C = _ * R / T^2
    rw [← eh]
    field_simp
  · intro h
    have eh : C * (T/R) * T = (globalMass F W : ℂ) := by
      change C = _ * R / T^2 at h
      rw [h]
      field_simp
    rwa [eh] at hh

end BlochVolume
