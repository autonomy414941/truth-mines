module

public import TruthMines.Results.RecoveringLower.Alteration

/-!
# Counting ordered witnesses by independent columns
-/

@[expose] public section

noncomputable section

namespace TruthMines.RecoveringLower

open Finset Real
open scoped Classical BigOperators

abbrev Bits (k : ℕ) := Fin k → Bool
abbrev Word (k t : ℕ) := Bits k × Bits t

variable {k t r : ℕ}

def witnesses (P : (Fin r → Word k t) → Prop) : Finset (Fin r → Word k t) :=
  univ.filter (fun a ↦ (univ.image a).card = r ∧ P a)

def edges (P : (Fin r → Word k t) → Prop) : Finset (Finset (Word k t)) :=
  (witnesses P).image (fun a ↦ univ.image a)

theorem mem_edges {P : (Fin r → Word k t) → Prop} {a : Fin r → Word k t}
    (hc : (univ.image a).card = r) (ha : P a) : univ.image a ∈ edges P :=
  mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,hc,ha⟩,rfl⟩

theorem edges_nonempty {P : (Fin r → Word k t) → Prop} (hr : 0 < r)
    {e : Finset (Word k t)} (he : e ∈ edges P) : e.Nonempty := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp he
  rw [← card_pos,(mem_filter.mp ha).2.1]
  exact hr

def tensor (F G : Bits r → ℝ) (a : Fin r → Word k t) : ℝ :=
  (∏ i : Fin k, F (fun h ↦ (a h).1 i)) * ∏ j : Fin t, G (fun h ↦ (a h).2 j)

private def transpose (k t r : ℕ) :
    (Fin r → Word k t) ≃ ((Fin k → Bits r) × (Fin t → Bits r)) where
  toFun a := (fun i h ↦ (a h).1 i, fun j h ↦ (a h).2 j)
  invFun z h := (fun i ↦ z.1 i h, fun j ↦ z.2 j h)
  left_inv _ := rfl
  right_inv _ := rfl

theorem tensor_sum (F G : Bits r → ℝ) :
    (∑ a : Fin r → Word k t, tensor F G a) = (∑ z, F z)^k * (∑ z, G z)^t := by
  rw [Fintype.sum_equiv (transpose k t r) (tensor F G) (fun z ↦
    (∏ i, F (z.1 i)) * ∏ j, G (z.2 j)) (fun _ ↦ rfl),Fintype.sum_prod_type]
  simp only [← mul_sum,← sum_mul]
  rw [← Fintype.prod_sum (fun _ : Fin k ↦ F),← Fintype.prod_sum (fun _ : Fin t ↦ G)]
  simp

/-- Each ordered witness contributes at least exp B. Passing to
unordered edges can only decrease the charge. -/
theorem tensor_bound (P : (Fin r → Word k t) → Prop) {F G : Bits r → ℝ}
    (hf : ∀ z, 0 ≤ F z) (hg : ∀ z, 0 ≤ G z) {B : ℝ}
    (hw : ∀ a, P a → exp B ≤ tensor F G a)
    {p : ℝ} (hp : 0 ≤ p) :
    charge p (edges P) ≤ (∑ z, F z)^k * (∑ z, G z)^t * p^r / exp B := by
  have he : charge p (edges P) ≤ ((witnesses P).card : ℝ) * p^r := by
    have hu : charge p (edges P) = ((edges P).card : ℝ) * p^r := by
      rw [charge,← nsmul_eq_mul,← sum_const]
      apply sum_congr rfl
      intro e he
      obtain ⟨a,ha,rfl⟩ := mem_image.mp he
      rw [(mem_filter.mp ha).2.1]
    rw [hu]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_image_le) (by positivity)
  have hc : ((witnesses P).card : ℝ) * exp B ≤ (∑ z, F z)^k * (∑ z, G z)^t := by
    rw [← nsmul_eq_mul,← sum_const,← tensor_sum]
    refine le_trans (sum_le_sum (s := witnesses P) fun a ha ↦ hw a (mem_filter.mp ha).2.2) ?_
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro a _ _
    exact mul_nonneg (prod_nonneg fun _ _ ↦ hf _) (prod_nonneg fun _ _ ↦ hg _)
  apply he.trans
  rw [le_div_iff₀ (exp_pos _),mul_right_comm _ (p^r)]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

theorem sum_succ (f : Bits (r+1) → ℝ) :
    ∑ a, f a = (∑ a : Bits r, f (Fin.cons true a)) + ∑ a : Bits r, f (Fin.cons false a) := by
  rw [← (Fin.consEquiv (fun _ : Fin (r+1) ↦ Bool)).sum_comp f,Fintype.sum_prod_type,
    Fintype.sum_bool]
  rfl

end TruthMines.RecoveringLower
