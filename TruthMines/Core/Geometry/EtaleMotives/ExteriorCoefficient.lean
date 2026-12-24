/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.ExteriorPresentation
public import TruthMines.Core.Geometry.EtaleMotives.GradedExteriorCycle

/-! # Coefficients of exterior products over a field
Only one pair of ambient points contributes at a specified product point:
the images under the two projections. The local multiplicity need not be one.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Order
open scoped Classical
namespace TruthMines.Core.Geometry.EtaleMotives
universe u
variable {K : Type u} [Field K] {X Y : Scheme.{u}}

/-- A nonzero coefficient in an integral exterior product lies above the
actual generic point of each of its two closed factors. -/
theorem integralExteriorCycle_factors_of_ne_zero (f : X ⟶ Spec (.of K)) (g : Y ⟶ Spec (.of K))
    [AlgebraicGeometry.IsNoetherian (pullback f g)] (A : IntegralSubscheme X) (B : IntegralSubscheme Y)
    (z : (pullback f g : Scheme.{u})) (hz : integralExteriorCycle f g A B z ≠ 0) :
    pullback.fst f g z = A.inclusion (genericPoint A.carrier) ∧
      pullback.snd f g z = B.inclusion (genericPoint B.carrier) := by
  let I := subschemeProductInclusion f g A B
  obtain ⟨t,rfl⟩ : z ∈ Set.range I := Classical.byContradiction (fun hn ↦ hz
    (integralExteriorCycle_outside f g A B z hn))
  have ht : t ∈ genericPoints _ := by
    by_contra hn
    exact hz ((integralExteriorCycle_coefficient f g A B t).trans (ite_eq_right hn))
  have h0 := coheight_eq_zero_of_component_generic ht
  let l := pullback.fst (A.inclusion ≫ f) (B.inclusion ≫ g)
  let r := pullback.snd (A.inclusion ≫ f) (B.inclusion ≫ g)
  have hL : l t = genericPoint A.carrier := by
    simpa [genericPoints_eq_singleton] using (mem_genericPoints_iff_coheight_zero (l t)).mpr
      (le_antisymm ((image_coheight_le_of_flat l t).trans h0.le) bot_le)
  have hR : r t = genericPoint B.carrier := by
    simpa [genericPoints_eq_singleton] using (mem_genericPoints_iff_coheight_zero (r t)).mpr
      (le_antisymm ((image_coheight_le_of_flat r t).trans h0.le) bot_le)
  constructor
  · have h : I ≫ pullback.fst f g = l ≫ A.inclusion := pullback.lift_fst ..
    exact (congrArg (fun a ↦ (a : pullback (A.inclusion ≫ f) (B.inclusion ≫ g) ⟶ X) t) h).trans
      (congrArg A.inclusion hL)
  · have h : I ≫ pullback.snd f g = r ≫ B.inclusion := pullback.lift_snd ..
    exact (congrArg (fun a ↦ (a : pullback (A.inclusion ≫ f) (B.inclusion ≫ g) ⟶ Y) t) h).trans
      (congrArg B.inclusion hR)

/-- An evaluation on the linear extension of point cycles sees exactly one
basis coefficient if all other point evaluations vanish. -/
theorem evaluate_single_support {T : Scheme.{u}} [CompactSpace T] {G H : Type*}
    [AddCommGroup G] [AddCommGroup H] (e : G →+ H) (a : AlgebraicCycle T ℤ) (v : T → G)
    (t : T) (zero : ∀ s, s ≠ t → e (v s) = 0) :
    e (extendPointCycles v a) = a t • e (v t) := by
  classical
  simp only [extendPointCycles, AddMonoidHom.comp_apply, Finsupp.liftAddHom_apply,
    Finsupp.sum,map_sum,zmultiplesHom_apply,map_zsmul]
  apply Finset.sum_eq_single t
  · intro s _ h
    simp [zero s h]
  · intro h
    have ht : ((cycleFiniteEquiv T) a) t = 0 := Finsupp.notMem_support_iff.mp h
    change ((cycleFiniteEquiv T) a) t • e (v t) = 0
    rw [ht,zero_smul]

/-- Pointwise formula on arbitrary integer cycles. The geometric fibre
multiplicity multiplying the two coefficients is the full integral cycle
on the canonical pair of closed point presentations. -/
theorem exteriorCycle_apply (f : X ⟶ Spec (.of K)) (g : Y ⟶ Spec (.of K))
    [CompactSpace X] [CompactSpace Y] [AlgebraicGeometry.IsNoetherian (pullback f g)]
    (a : AlgebraicCycle X ℤ) (b : AlgebraicCycle Y ℤ) (z : (pullback f g : Scheme.{u})) :
    exteriorCycle f g a b z =
      a (pullback.fst f g z) * b (pullback.snd f g z) *
        integralExteriorCycle f g (pointClosure X (pullback.fst f g z)) (pointClosure Y (pullback.snd f g z)) z := by
  let x := pullback.fst f g z
  let y := pullback.snd f g z
  let P := fun s t ↦ integralExteriorCycle f g (pointClosure X s) (pointClosure Y t)
  let E : AlgebraicCycle (pullback f g) ℤ →+ ℤ :=
    { toFun := fun c ↦ c z, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hP {s t} (h : P s t z ≠ 0) : x = s ∧ y = t := by
    simpa only [pointClosure_generic] using integralExteriorCycle_factors_of_ne_zero f g _ _ z h
  have hinner (s : X) : E (extendPointCycles (P s) b) = b y • E (P s y) := by
    apply evaluate_single_support
    intro t h
    exact Classical.byContradiction (fun hn ↦ h (hP hn).2.symm)
  let E' := E.comp (AddMonoidHom.eval b)
  have houter := evaluate_single_support E' a (fun s ↦ extendPointCycles (P s)) x (by
    intro s h
    change E (extendPointCycles (P s) b) = 0
    rw [hinner,show E (P s y) = 0 from Classical.byContradiction (fun hn ↦ h (hP hn).1.symm),smul_zero])
  change E' (extendPointCycles (fun s ↦ extendPointCycles (P s)) a) = a x * b y * E (P x y)
  rw [houter]
  change a x • E (extendPointCycles (P x) b) = _
  rw [hinner]
  simp [mul_assoc]

end TruthMines.Core.Geometry.EtaleMotives
