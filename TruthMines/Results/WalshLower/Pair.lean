module

public import TruthMines.Results.WalshLower.Seed

/-!
# Independent copies on a disjoint union
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.WalshLower

open Finset Real
open scoped Classical BigOperators

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Cub (ι : Type) := (ι → Bool) → ℝ

def L (x : ι ⊕ ι → Bool) : ι → Bool := fun i => x (.inl i)
def R (x : ι ⊕ ι → Bool) : ι → Bool := fun i => x (.inr i)

theorem split_expect (f : Cub ι) (g : Cub ι) :
    (𝔼 x, f (L x) * g (R x)) = (𝔼 x, f x) * 𝔼 y, g y := by
  let e := Equiv.sumArrowEquivProdArrow ι ι Bool
  rw [Fintype.expect_equiv e (fun x => f (L x) * g (R x)) (fun x => f x.1 * g x.2) (fun _ => rfl)]
  rw [← univ_product_univ, expect_product]
  simp only [← mul_expect, ← expect_mul]

theorem split_coeff (f g : Cub ι) (a : ι ⊕ ι → Bool) :
    coeff (fun x => f (L x) * g (R x)) a = coeff f (L a) * coeff g (R a) := by
  unfold coeff
  rw [← split_expect]
  apply expect_congr rfl
  intro x _
  rw [show chi a x = chi (L a) (L x) * chi (R a) (R x) from Fintype.prod_sum_type _]
  ring

theorem unit_coeff (a : ι → Bool) :
    coeff (fun _ => 1) a = if a = (fun _ => false) then 1 else 0 := by
  rw [← orthogonal]
  have h (x : ι → Bool) : chi (fun _ => false) x = 1 := by simp [chi, bit]
  simp only [coeff, h, one_mul, mul_one]

/-- At each frequency at most one copy can contribute. -/
theorem copy_coeff (f : Cub ι) (a : ι ⊕ ι → Bool) :
    coeff (fun x => f (L x)) a =
      coeff f (L a) * (if R a = (fun _ => false) then 1 else 0) ∧
    coeff (fun x => f (R x)) a =
      (if L a = (fun _ => false) then 1 else 0) * coeff f (R a) := by
  exact ⟨by simpa only [unit_coeff, mul_one] using split_coeff f (fun _ => 1) a,
    by simpa only [unit_coeff, one_mul] using split_coeff (fun _ => 1) f a⟩

omit [DecidableEq ι] in
theorem split_wt (a : ι ⊕ ι → Bool) : wt a = wt (L a) + wt (R a) :=
  Fintype.sum_sum_type _

omit [DecidableEq ι] in
theorem empty_wt : wt (fun _ : ι => false) = 0 := by simp [wt]

variable {f : Cub ι} {d : ℕ} {A B : ℝ}

theorem only_one (h : Seed f d A B) (a : ι ⊕ ι → Bool) :
    |coeff (fun x => f (L x)) a| + |coeff (fun x => f (R x)) a| ≤ A := by
  have ha := (abs_nonneg _).trans (h.flat (L a))
  rw [(copy_coeff f a).1, (copy_coeff f a).2]
  split_ifs with hr hl <;> simp [*, h.centered, h.flat]

theorem copies_degree (h : Seed f d A B) (a : ι ⊕ ι → Bool) (hw : d < wt a) :
    coeff (fun x => f (L x)) a = 0 ∧ coeff (fun x => f (R x)) a = 0 := by
  rw [split_wt] at hw
  rw [(copy_coeff f a).1, (copy_coeff f a).2]
  constructor
  · split
    · rename_i he
      rw [he, empty_wt, add_zero] at hw
      rw [h.degree _ hw, zero_mul]
    · rw [mul_zero]
  · split
    · rename_i he
      rw [he, empty_wt, zero_add] at hw
      rw [h.degree _ hw, mul_zero]
    · rw [zero_mul]

end TruthMines.Results.WalshLower
