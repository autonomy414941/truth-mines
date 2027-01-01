/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PrincipalCutCommutator
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.CartierAssociatedCycle

/-! # Tame-divisor arithmetic and the vanishing of the cut by a product -/
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] [_root_.AlgebraicGeometry.IsNoetherian X]
attribute [local instance] topOpenNonempty
variable (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]

private theorem divisor_mul_units (W : IntegralSubscheme X) (v w : W.carrier.functionFieldˣ) :
    W.divisor ((v*w : W.carrier.functionFieldˣ) : W.carrier.functionField) = W.divisor v.val + W.divisor w.val := by
  unfold IntegralSubscheme.divisor
  rw [←map_add]
  apply congrArg
  ext z
  exact W.carrier.ord_mul v.ne_zero w.ne_zero

private theorem divisor_one' (W : IntegralSubscheme X) : W.divisor 1 = 0 := by
  unfold IntegralSubscheme.divisor
  have e : principalCycle (1 : W.carrier.functionField) = 0 := by
    ext z
    have h := W.carrier.ord_mul (x:=z) (f:=1) (g:=1) one_ne_zero one_ne_zero
    simp only [mul_one] at h
    change W.carrier.ord 1 z = 0; omega
  rw [e,map_zero]

theorem verticalCurveCycle_mul_left (t : Γ(X,⊤)) (a b c : X.functionFieldˣ) (x : X) :
    verticalCurveCycle s t (a*b) c x = verticalCurveCycle s t a c x + verticalCurveCycle s t b c x := by
  unfold verticalCurveCycle
  split_ifs
  · dsimp only
    rw [primeCurveTameFunction_mul_left]
    apply divisor_mul_units
  · simp

theorem verticalCurveCycle_skew (t : Γ(X,⊤)) (a b : X.functionFieldˣ) (x : X) :
    verticalCurveCycle s t a b x + verticalCurveCycle s t b a x = 0 := by
  unfold verticalCurveCycle
  split_ifs
  · rw [←divisor_mul_units,primeCurveTameFunction_skew]
    apply divisor_one'
  · simp

theorem verticalCurveCycle_self (t : Γ(X,⊤)) (a : X.functionFieldˣ) (x : X) :
    verticalCurveCycle s t a a x = 0 := by
  have h := verticalCurveCycle_skew s t a a x
  ext z
  have g := congrArg (fun (v : AlgebraicCycle X ℤ) ↦ v z) h
  change verticalCurveCycle s t a a x z + verticalCurveCycle s t a a x z = 0 at g
  change verticalCurveCycle s t a a x z = 0
  omega

theorem ord_regular_of_mem_basicOpen (b : Γ(X,⊤)) (hb : b ≠ 0)
    (x : X) (hx : x ∈ X.basicOpen b) : X.ord (regularFunctionUnit b hb).val x = 0 := by
  obtain hunit := (X.mem_basicOpen b x trivial).mp hx
  let R := X.presheaf.stalk x
  let v : Rˣ := hunit.unit
  have e : Units.map (algebraMap R X.functionField).toMonoidHom v = regularFunctionUnit b hb := by
    apply Units.ext
    change algebraMap R X.functionField _ = X.germToFunctionField ⊤ b
    rw [show (v : R) = X.presheaf.germ ⊤ x trivial b from hunit.unit_spec]
    exact X.algebraMap_germ_eq_germToFunctionField (U:=⊤) (x:=x) trivial b
  have q := stalkRationalUnits_le_orderKer X x (show regularFunctionUnit b hb ∈ stalkRationalUnits X x from ⟨v,e⟩)
  exact congrArg Multiplicative.toAdd q

omit [IsIntegral X] in
theorem pointClosure_appTop_zero (b : Γ(X,⊤)) (x : X) (hx : x ∉ X.basicOpen b) :
    (pointClosure X x).inclusion.appTop b = 0 := by
  let W := pointClosure X x
  by_contra h
  have hu := (regularFunctionUnit (W.inclusion.appTop b) h).ne_zero
  have η : genericPoint W.carrier ∈ W.carrier.basicOpen (W.inclusion.appTop b) :=
    (W.carrier.mem_basicOpen (W.inclusion.appTop b) (genericPoint W.carrier) trivial).mpr (isUnit_iff_ne_zero.mpr hu)
  rw [←Scheme.preimage_basicOpen_top] at η
  have : W.inclusion (genericPoint W.carrier) ∈ X.basicOpen b := η
  exact hx ((pointClosure_generic x) ▸ this)

theorem horizontalCycle_product_zero (a b : Γ(X,⊤)) (hb : b ≠ 0) :
    horizontalCycle (a*b) (regularFunctionUnit b hb) = 0 := by
  classical
  unfold horizontalCycle
  apply Finset.sum_eq_zero
  intro x hx
  have hn := (finite_support_order (regularFunctionUnit b hb).val).mem_toFinset.mp hx
  have hmem : x ∉ X.basicOpen b := fun h ↦ hn (ord_regular_of_mem_basicOpen b hb x h)
  have hb0 := pointClosure_appTop_zero b x hmem
  have he : scalarBranchCycle (a*b) x = 0 := by
    simp only [scalarBranchCycle,map_mul,hb0,mul_zero,map_zero]
    unfold IntegralSubscheme.divisor
    have hz : principalCycle (0 : (pointClosure X x).carrier.functionField) = 0 := by ext z; simp
    rw [hz,map_zero]
  rw [he,zsmul_zero]
end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
