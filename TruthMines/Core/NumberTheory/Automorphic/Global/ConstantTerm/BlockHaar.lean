/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.ParabolicBlocks
public import TruthMines.Core.NumberTheory.Automorphic.Global.ConstantTerm

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Set MeasureTheory MeasureTheory.Measure NumberField
open scoped Classical BigOperators ENNReal
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.LinearAlgebra.GeneralLinear
namespace TruthMines.Core.NumberTheory.Automorphic.PatternUnipotent

variable {n : ℕ} {R : Type*} [CommRing R] (b : Fin n→ℕ) (hb : Monotone b)
variable [TopologicalSpace R] [IsTopologicalRing R]

theorem continuous_internalPart :
    Continuous (internalPart (R:=R) b) := by
  let e := homeomorphCoordsRing (internalPattern b) R
  change Continuous (e.symm ∘ fun u : (Pattern.full n).grp R =>
    fun ij : Index (internalPattern b) => u.val ij.val.1 ij.val.2)
  apply e.symm.continuous.comp
  apply continuous_pi
  intro ij
  have h : Continuous (fun u : (Pattern.full n).grp R =>
      (u.val.val : Matrix (Fin n) (Fin n) R)) := Units.continuous_val.comp continuous_subtype_val
  exact (continuous_apply ij.val.2).comp ((continuous_apply ij.val.1).comp h)

omit [IsTopologicalRing R] in
theorem continuous_internalInclusion :
    Continuous (internalInclusion (R:=R) b) :=
  continuous_subtype_val.subtype_mk _

omit [IsTopologicalRing R] in
theorem continuous_radicalInclusion :
    Continuous (radicalInclusion (R:=R) b hb) :=
  continuous_subtype_val.subtype_mk _

/-- The actual multiplication factorization is a homeomorphism. -/
def blockRadicalHomeomorph :
    (Pattern.ofLT b).grp R × (internalPattern b).grp R ≃ₜ (Pattern.full n).grp R where
  toEquiv := blockRadicalEquiv b hb
  continuous_toFun := ((continuous_radicalInclusion b hb).comp continuous_fst).mul
    ((continuous_internalInclusion b).comp continuous_snd)
  continuous_invFun := by
    have hw := continuous_internalPart (R:=R) b
    have hv : Continuous (fun u : (Pattern.full n).grp R =>
        u*(internalInclusion b (internalProjection b hb u))⁻¹) :=
      continuous_id.mul ((continuous_internalInclusion b).comp hw).inv
    exact ((continuous_subtype_val.comp hv).subtype_mk _).prodMk hw

variable {K : Type*} [Field K] [NumberField K]

/-- Index sets for the standard radical and its diagonal block complement. -/
def blockRootEquiv : Index (Pattern.full n) ≃
    Index (Pattern.ofLT b) ⊕ Index (internalPattern b) where
  toFun ij := if h : b ij.val.1 < b ij.val.2 then Sum.inl ⟨ij.val,h⟩
    else Sum.inr ⟨ij.val,⟨ij.property,le_antisymm (hb (show ij.val.1 < ij.val.2 from ij.property).le)
      (le_of_not_gt h)⟩⟩
  invFun ij := match ij with
    | .inl a => ⟨a.val,lt_of_not_ge fun h => a.property.not_ge (hb h)⟩
    | .inr a => ⟨a.val,a.property.1⟩
  left_inv ij := by
    by_cases h : b ij.val.1 < b ij.val.2 <;> simp [h]
  right_inv ij := by
    cases ij with
    | inl a =>
      have ha : b a.val.1 < b a.val.2 := a.property
      simp [ha]
    | inr a => simp [a.property.2]

def splitBlockCoords : ((Index (Pattern.full n)) → Adele K) ≃ᵐ
    (((Index (Pattern.ofLT b)) → Adele K) × ((Index (internalPattern b)) → Adele K)) :=
  (MeasurableEquiv.piCongrLeft (fun _ => Adele K) (blockRootEquiv b hb)).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ => Adele K))

theorem splitBlockCoords_preserving :
    MeasurePreserving (splitBlockCoords (K:=K) b hb)
      (Measure.pi fun _ : Index (Pattern.full n) => Adele.dx K)
      ((Measure.pi fun _ : Index (Pattern.ofLT b) => Adele.dx K).prod
        (Measure.pi fun _ : Index (internalPattern b) => Adele.dx K)) := by
  exact (measurePreserving_sumPiEquivProdPi (fun _ => Adele.dx K)).comp
    (measurePreserving_piCongrLeft (fun _ => Adele.dx K) (blockRootEquiv b hb))

theorem splitBlockCoords_fst_apply (x : Index (Pattern.full n)→Adele K)
    (ij : Index (Pattern.ofLT b)) :
    (splitBlockCoords b hb x).1 ij = x ⟨ij.val,lt_of_not_ge (fun h=>ij.property.not_ge (hb h))⟩ := by
  simp [splitBlockCoords, MeasurableEquiv.coe_sumPiEquivProdPi, MeasurableEquiv.coe_piCongrLeft,
    Equiv.sumPiEquivProdPi, Equiv.piCongrLeft, Equiv.piCongrLeft', blockRootEquiv]

theorem splitBlockCoords_snd_apply (x : Index (Pattern.full n)→Adele K)
    (ij : Index (internalPattern b)) :
    (splitBlockCoords b hb x).2 ij = x ⟨ij.val,ij.property.1⟩ := by
  simp [splitBlockCoords, MeasurableEquiv.coe_sumPiEquivProdPi, MeasurableEquiv.coe_piCongrLeft,
    Equiv.sumPiEquivProdPi, Equiv.piCongrLeft, Equiv.piCongrLeft', blockRootEquiv]

/-- Product coordinates of radical times Levi change full coordinates by a
unit triangular shear, with strictly shorter roots in the correction terms. -/
theorem blockRadicalHomeomorph_preserving :
    MeasurePreserving (blockRadicalHomeomorph (R:=Adele K) b hb)
      ((adelicHaar (Pattern.ofLT b) K).prod (adelicHaar (internalPattern b) K))
      (adelicHaar (Pattern.full n) K) := by
  let P := Index (Pattern.full n)
  let split := splitBlockCoords (K:=K) b hb
  let eV := homeomorphCoords (Pattern.ofLT b) K
  let eW := homeomorphCoords (internalPattern b) K
  let eN := homeomorphCoords (Pattern.full n) K
  let δ (ij : P) (x : P→Adele K) : Adele K :=
    ∑ k ∈ ((Pattern.full n).between ij.val.1 ij.val.2).attach,
      let hik := ((Pattern.full n).mem_between ij.val.1 ij.val.2 k.val).1 k.property
      if b ij.val.1 < b k.val ∧ b k.val=b ij.val.2
      then x ⟨(ij.val.1,k.val),hik.1⟩ * x ⟨(k.val,ij.val.2),hik.2⟩ else 0
  have hδ_meas (ij : P) : Measurable (δ ij) := by
    apply Finset.measurable_sum
    intro k _
    by_cases h : b ij.val.1 < b k.val ∧ b k.val=b ij.val.2
    · simp only [ite_eq_left h]
      exact (continuous_apply _).measurable.mul (continuous_apply _).measurable
    · simp only [ite_eq_right h]
      exact measurable_const
  let weight (ij : P) : ℕ := n-(ij.val.2.val-ij.val.1.val)
  have hδ_strict (ij : P) (x y : P→Adele K)
      (hxy : ∀ j : P, weight ij < weight j → x j = y j) : δ ij x = δ ij y := by
    apply Finset.sum_congr rfl
    intro k _
    have hik := ((Pattern.full n).mem_between ij.val.1 ij.val.2 k.val).1 k.property
    have h₁ : ij.val.1.val < k.val.val := hik.1
    have h₂ : k.val.val < ij.val.2.val := hik.2
    have h₃ : ij.val.2.val < n := ij.val.2.isLt
    dsimp only
    rw [hxy ⟨(ij.val.1,k.val),hik.1⟩ (by dsimp [weight];omega),
      hxy ⟨(k.val,ij.val.2),hik.2⟩ (by dsimp [weight];omega)]
  have hmp := measurePreserving_triangular_shear (Adele.dx K) weight δ hδ_meas hδ_strict
  let chart := split.trans (eV.symm.toMeasurableEquiv.prodCongr eW.symm.toMeasurableEquiv)
  have hchart : MeasurePreserving chart (Measure.pi fun _ : P=>Adele.dx K)
      ((adelicHaar (Pattern.ofLT b) K).prod (adelicHaar (internalPattern b) K)) :=
    ((measurePreserving_homeomorphCoords_symm (Pattern.ofLT b) K).prod
      (measurePreserving_homeomorphCoords_symm (internalPattern b) K)).comp
      (splitBlockCoords_preserving b hb)
  have he : (blockRadicalHomeomorph (R:=Adele K) b hb) ∘ chart =
      eN.symm ∘ (fun x : P→Adele K => fun ij=>x ij+δ ij x) := by
    funext x
    apply eN.injective
    funext ⟨⟨i,j⟩,hij⟩
    let V := eV.symm (split x).1
    let W := eW.symm (split x).2
    change ((radicalInclusion b hb V).val.val*(internalInclusion b W).val.val) i j =
      (eN (eN.symm _)) ⟨(i,j),hij⟩
    rw [eN.apply_symm_apply,
      (radicalInclusion b hb V).property.mul_apply_of_lt (internalInclusion b W).property hij]
    have hV (i j : Fin n) (hij : i<j) :
        V.val i j = if b i<b j then x ⟨(i,j),hij⟩ else 0 := by
      by_cases h : b i<b j
      · rw [ite_eq_left h]
        change (eV.symm (split x).1).val i j = _
        have hval := congrFun (eV.apply_symm_apply (split x).1) ⟨(i,j),h⟩
        change (eV.symm (split x).1).val i j = (split x).1 ⟨(i,j),h⟩ at hval
        rw [hval]
        exact splitBlockCoords_fst_apply b hb _ _
      · rw [ite_eq_right h,V.property h,Matrix.one_apply_ne hij.ne]
    have hW (i j : Fin n) (hij : i<j) :
        W.val i j = if b i=b j then x ⟨(i,j),hij⟩ else 0 := by
      by_cases h : b i=b j
      · rw [ite_eq_left h]
        have hval := congrFun (eW.apply_symm_apply (split x).2) ⟨(i,j),⟨hij,h⟩⟩
        change (eW.symm (split x).2).val i j = (split x).2 ⟨(i,j),⟨hij,h⟩⟩ at hval
        rw [show W=eW.symm (split x).2 from rfl,hval]
        exact splitBlockCoords_snd_apply b hb _ _
      · rw [ite_eq_right h,W.property (fun h' => h h'.2),Matrix.one_apply_ne hij.ne]
    change V.val.val i j+W.val.val i j+∑ k∈(Pattern.full n).between i j,
      V.val.val i k*W.val.val k j = _
    rw [hV i j hij,hW i j hij]
    have hsum : (if b i<b j then x ⟨(i,j),hij⟩ else 0)+
        (if b i=b j then x ⟨(i,j),hij⟩ else 0) = x ⟨(i,j),hij⟩ := by
      have hh := hb (show i≤j from hij.le)
      rcases hh.lt_or_eq with h|h
      · simp [h,h.ne]
      · simp [h]
    rw [hsum]
    congr 1
    rw [←Finset.sum_attach ((Pattern.full n).between i j)]
    apply Finset.sum_congr rfl
    intro k _
    have hk := ((Pattern.full n).mem_between i j k.val).1 k.property
    rw [hV i k.val hk.1,hW k.val j hk.2]
    by_cases h₁ : b i<b k.val <;> by_cases h₂ : b k.val=b j <;> simp [h₁,h₂]
  have hfull := (measurePreserving_homeomorphCoords_symm (Pattern.full n) K).comp hmp
  have hmp' := hfull.comp hchart.symm
  convert hmp' using 1
  funext vw
  have hh := congrFun he (chart.symm vw)
  simpa only [Function.comp_apply,MeasurableEquiv.apply_symm_apply] using hh

end TruthMines.Core.NumberTheory.Automorphic.PatternUnipotent
end
end
