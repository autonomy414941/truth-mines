/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PrincipalCommonBranch

/-! # The explicit tame rational equivalence on common divisor components
The difference of the two cuts is the divisor of one actual rational unit
on each common prime divisor. The formula works on singular integral schemes. -/
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] [_root_.AlgebraicGeometry.IsNoetherian X]
variable (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
attribute [local instance] topOpenNonempty

private theorem verticalPoints_mul (a b : Γ(X,⊤)) (ha : a ≠ 0) (hb : b ≠ 0) :
    verticalPoints (a*b) (mul_ne_zero ha hb) = verticalPoints a ha ∪ verticalPoints b hb := by
  classical
  ext x
  simp only [mem_verticalPoints,Finset.mem_union,Scheme.basicOpen_mul]
  change (¬(x ∈ X.basicOpen a ∧ x ∈ X.basicOpen b)) ∧ coheight x = 1 ↔ _
  tauto

private theorem verticalCycle_as_sum (t : Γ(X,⊤)) (ht : t ≠ 0) (b : X.functionFieldˣ) :
    verticalCycle s t ht b =
    ∑ x ∈ verticalPoints t ht, verticalCurveCycle s 0 (regularFunctionUnit t ht) b x := by
  classical
  unfold verticalCycle
  apply Finset.sum_congr rfl
  intro x hx
  obtain ⟨ht',hx'⟩ := (mem_verticalPoints t ht x).mp hx
  have ht₁ : coheight x = 1 ∧ x ∉ X.basicOpen t := ⟨hx',ht'⟩
  have ht₀ : coheight x = 1 ∧ x ∉ X.basicOpen (0 : Γ(X,⊤)) := ⟨hx',by rw [Scheme.basicOpen_zero]; exact Set.notMem_empty x⟩
  simp only [verticalCurveCycle,dif_pos ht₁,dif_pos ht₀]

variable (a b : Γ(X,⊤)) (ha : a ≠ 0) (hb : b ≠ 0)
local notation "A" => verticalPoints a ha
local notation "B" => verticalPoints b hb
local notation "u" => regularFunctionUnit a ha
local notation "v" => regularFunctionUnit b hb

theorem productTameDivisor_sum_zero :
    (∑ x ∈ (A) ∪ (B), verticalCurveCycle s 0 (u) (v) x) = 0 := by
  classical
  have Q := horizontalCycle_eq_neg_vertical s (a*b) (mul_ne_zero ha hb) (v)
  rw [horizontalCycle_product_zero a b hb,verticalCycle_as_sum,verticalPoints_mul a b ha hb] at Q
  have ee : regularFunctionUnit (a*b) (mul_ne_zero ha hb) = (u)*(v) := Units.ext (map_mul _ _ _)
  simpa only [ee,verticalCurveCycle_mul_left,verticalCurveCycle_self,add_zero,neg_eq_zero] using Q.symm

/-- Explicit common-branch representative for the nonproper-intersection error. -/
def commonTameDivisor : AlgebraicCycle X ℤ :=
  ∑ x ∈ (A) ∩ (B), verticalCurveCycle s 0 (u) (v) x

/-- At the level of actual integer cycles, not only after passing to Chow. -/
theorem principalCut_tame_commutator :
    horizontalCycle a (v) - horizontalCycle b (u) = -commonTameDivisor s a b ha hb := by
  classical
  let F (x : X) := verticalCurveCycle s 0 (u) (v) x
  have H := horizontalCycle_eq_neg_vertical s a ha (v)
  have G := horizontalCycle_eq_neg_vertical s b hb (u)
  rw [verticalCycle_as_sum] at H G
  have flip (x : X) : verticalCurveCycle s 0 (v) (u) x = -F x :=
    eq_neg_of_add_eq_zero_left (verticalCurveCycle_skew s 0 (v) (u) x)
  simp only [flip,Finset.sum_neg_distrib,neg_neg] at G
  calc
    _ = -((∑ x ∈ (A), F x) + ∑ x ∈ (B), F x) := by rw [H,G]; change -(∑ x ∈ (A), F x) - _ = _; abel
    _ = -((∑ x ∈ (A) ∪ (B), F x) + ∑ x ∈ (A) ∩ (B), F x) := by rw [Finset.sum_union_inter]
    _ = _ := by
      have h : (∑ x ∈ (A) ∪ (B), F x) = 0 := productTameDivisor_sum_zero s a b ha hb
      rw [h,zero_add]
      rfl
end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
