/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.HorizontalTameDivisor
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowCodimension

/-! # The signed cycle identity on the support of a principal intersection -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] [_root_.AlgebraicGeometry.IsNoetherian X]
  (s : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType s]
attribute [local instance] topOpenNonempty

/-- The unit in the function field represented by a nonzero regular function. -/
def regularFunctionUnit (t : Γ(X,⊤)) (ht : t ≠ 0) : X.functionFieldˣ :=
  Units.mk0 (X.germToFunctionField ⊤ t) ((map_ne_zero_iff _ (X.germToFunctionField_injective ⊤)).mpr ht)

def verticalPoints (t : Γ(X,⊤)) (ht : t ≠ 0) : Finset X :=
  (finite_codimensionOne_outside (X.basicOpen t) (by
    refine ⟨⟨genericPoint X,(X.mem_basicOpen t _ trivial).mpr (isUnit_iff_ne_zero.mpr ?_)⟩⟩
    exact (regularFunctionUnit t ht).ne_zero)).toFinset

@[simp] theorem mem_verticalPoints (t : Γ(X,⊤)) (ht : t ≠ 0) (x : X) :
    x ∈ verticalPoints t ht ↔ x ∉ X.basicOpen t ∧ coheight x = 1 := Set.Finite.mem_toFinset _

def horizontalCycle (t : Γ(X,⊤)) (f : X.functionFieldˣ) : AlgebraicCycle X ℤ :=
  ∑ x ∈ (finite_support_order f.val).toFinset, X.ord f.val x • scalarBranchCycle t x

def verticalCycle (t : Γ(X,⊤)) (ht : t ≠ 0) (f : X.functionFieldˣ) : AlgebraicCycle X ℤ :=
  ∑ x ∈ verticalPoints t ht, verticalCurveCycle s t (regularFunctionUnit t ht) f x

private def coeff (x : X) : AlgebraicCycle X ℤ →+ ℤ :=
  ⟨⟨fun c ↦ c x,rfl⟩,fun _ _ ↦ rfl⟩

theorem horizontalCycle_at (t : Γ(X,⊤)) (f : X.functionFieldˣ) (z : X) :
    horizontalCycle t f z = ∑ᶠ x : X, X.ord f.val x * scalarBranchCycle t x z := by
  let T := (finite_support_order f.val).toFinset
  have hsub : Function.support (fun x : X ↦ X.ord f.val x * scalarBranchCycle t x z) ⊆ T := by
    intro x hx
    apply (Set.Finite.mem_toFinset (finite_support_order f.val)).mpr
    exact fun h ↦ hx (mul_eq_zero_of_left h _)
  rw [finsum_eq_sum_of_support_subset _ hsub]
  change coeff z (∑ x ∈ T, X.ord f.val x • scalarBranchCycle t x) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [map_zsmul]
  rfl

theorem verticalCycle_at (t : Γ(X,⊤)) (ht : t ≠ 0) (f : X.functionFieldˣ) (z : X) :
    verticalCycle s t ht f z = ∑ᶠ x : X, verticalCurveCycle s t (regularFunctionUnit t ht) f x z := by
  let T := verticalPoints t ht
  have hsub : Function.support (fun x ↦ verticalCurveCycle s t (regularFunctionUnit t ht) f x z) ⊆ T := by
    intro x hx
    by_contra hn
    have hh : ¬(coheight x = 1 ∧ x ∉ X.basicOpen t) := fun h ↦ hn ((mem_verticalPoints t ht x).mpr h.symm)
    exact hx (by simp [verticalCurveCycle,hh])
  rw [finsum_eq_sum_of_support_subset _ hsub]
  change coeff z (∑ x ∈ T, verticalCurveCycle s t (regularFunctionUnit t ht) f x) = _
  exact map_sum _ _ _

theorem horizontalCycle_mem (δ : CycleDimensionFunction X) (t : Γ(X,⊤)) (f : X.functionFieldˣ) :
    horizontalCycle t f ∈ degreeCycles δ (δ.dim (genericPoint X)-2) := by
  apply AddSubgroup.sum_mem
  intro x hx
  apply AddSubgroup.zsmul_mem
  apply IntegralSubscheme.divisor_mem
  have h := dimension_order_support δ f.val ((Set.Finite.mem_toFinset (finite_support_order f.val)).mp hx)
  rw [pointClosure_generic]; omega

theorem verticalCycle_mem (δ : CycleDimensionFunction X) (t : Γ(X,⊤)) (ht : t ≠ 0) (f : X.functionFieldˣ) :
    verticalCycle s t ht f ∈ degreeCycles δ (δ.dim (genericPoint X)-2) := by
  apply AddSubgroup.sum_mem
  intro x hx
  obtain ⟨hn,hh⟩ := (mem_verticalPoints t ht x).mp hx
  unfold verticalCurveCycle
  rw [dif_pos ⟨hh,hn⟩]
  apply IntegralSubscheme.divisor_mem
  have h := δ.step (codimensionOne_covBy_generic hh)
  rw [pointClosure_generic]; omega

/-- Before quotienting by rational equivalence, the horizontal intersection is the
negative of the sum of genuine principal cycles on the vertical prime components. -/
theorem horizontalCycle_eq_neg_vertical (t : Γ(X,⊤)) (ht : t ≠ 0) (f : X.functionFieldˣ) :
    horizontalCycle t f = -verticalCycle s t ht f := by
  let δ := CycleDimensionFunction.ofField s
  let d := genericFieldDimension s
  have hdim : PureFieldDimension s d := by
    intro η
    have e : η.val = genericPoint X := by simpa [genericPoints_eq_singleton] using η.prop
    change δ.dim η.val = (d:ℤ)
    rw [e]; rfl
  ext z
  change horizontalCycle t f z = -(verticalCycle s t ht f z)
  by_cases hz : coheight z = 2
  · let R := X.presheaf.stalk z
    let r := X.presheaf.germ ⊤ z trivial t
    have he : algebraMap R X.functionField r = (regularFunctionUnit t ht).val :=
      X.algebraMap_germ_eq_germToFunctionField (U := ⊤) (x := z) trivial t
    have hr : r ≠ 0 := fun h ↦ (regularFunctionUnit t ht).ne_zero (he ▸ (h ▸ map_zero _))
    have hu : Units.mk0 (algebraMap R X.functionField r)
        ((map_ne_zero_iff _ (IsFractionRing.injective R X.functionField)).mpr hr) = regularFunctionUnit t ht := Units.ext he
    rw [horizontalCycle_at,verticalCycle_at,scalarBranchCycle_sum_at t f z hz, verticalCurveCycle_sum_at s t _ f z hz]
    have hb := stalk_principal_balance s z hz r hr f
    dsimp only at hb
    rw [hu] at hb
    exact hb
  · have hv (c : AlgebraicCycle X ℤ) (hc : c ∈ degreeCycles δ (δ.dim (genericPoint X)-2)) : c z = 0 := by
      by_contra hn
      exact hz ((mem_degreeCycles_iff_codimension s hdim 2 c).mp hc z hn)
    rw [hv _ (horizontalCycle_mem δ t f), hv _ (verticalCycle_mem s δ t ht f),neg_zero]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
