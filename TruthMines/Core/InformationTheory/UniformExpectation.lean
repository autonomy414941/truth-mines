module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Finite uniform expectations

The finite real average is Mathlib's `Finset.expect` on the full finite type.
The established information-theory API uses this native operation. The historical
`UniformAverage` namespace is retained for existing binary-channel clients;
new callers can import and use Mathlib's finite-expectation API directly.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.InformationTheory.UniformAverage

open Finset

variable {α β : Type} [Fintype α] [Fintype β]

/-- Existing notation for the native uniform expectation on a finite type. -/
scoped notation "avg" => (Finset.expect Finset.univ : (_ → ℝ) → ℝ)

/-- Real `{0, 1}` indicator of a proposition `p`. -/
def ind (p : Prop) : ℝ := by classical exact if p then 1 else 0

@[simp] theorem ind_true {p : Prop} (h : p) : ind p = 1 := by simp [ind, h]

@[simp] theorem ind_false {p : Prop} (h : ¬p) : ind p = 0 := by simp [ind, h]

theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split <;> norm_num

theorem ind_le_one (p : Prop) : ind p ≤ 1 := by unfold ind; split <;> norm_num

theorem avg_mono {f g : α → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  Finset.expect_le_expect fun i _ ↦ h i

theorem avg_nonneg {f : α → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ avg f :=
  Finset.expect_nonneg fun i _ ↦ h i

theorem avg_add (f g : α → ℝ) :
    avg (fun i ↦ f i + g i) = avg f + avg g :=
  Finset.expect_add_distrib _ f g

theorem avg_sub (f g : α → ℝ) :
    avg (fun i ↦ f i - g i) = avg f - avg g :=
  Finset.expect_sub_distrib _ f g

theorem avg_const_mul (c : ℝ) (f : α → ℝ) :
    avg (fun i ↦ c * f i) = c * avg f :=
  (Finset.mul_expect _ f c).symm

theorem avg_prod (f : α × β → ℝ) :
    avg f = avg (fun x ↦ avg (fun y ↦ f (x, y))) :=
  Finset.expect_product _ _ f

theorem avg_comm (f : α → β → ℝ) :
    avg (fun x ↦ avg (f x)) = avg (fun y ↦ avg (fun x ↦ f x y)) :=
  Finset.expect_comm _ _ f

theorem avg_equiv (e : α ≃ β) (f : α → ℝ) (g : β → ℝ) (h : ∀ i, f i = g (e i)) :
    avg f = avg g :=
  Fintype.expect_equiv e f g h

theorem avg_pi (f : α → ℝ) (n : ℕ) :
    avg (fun w : Fin n → α ↦ ∏ i, f (w i)) = avg f ^ n := by
  classical
  simpa only [Fintype.piFinset_univ] using (Finset.expect_pow Finset.univ f n).symm

theorem avg_const [Nonempty α] (x : ℝ) : avg (fun _ : α ↦ x) = x :=
  Fintype.expect_const x

theorem exists_le_avg [Nonempty α] (f : α → ℝ) : ∃ a, f a ≤ avg f := by
  obtain ⟨a, _, ha⟩ := Finset.exists_le_of_expect_le
    (f := f) Finset.univ_nonempty le_rfl
  exact ⟨a, ha⟩

end TruthMines.Core.InformationTheory.UniformAverage
