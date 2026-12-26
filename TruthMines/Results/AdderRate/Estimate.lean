module

public import TruthMines.Results.AdderRate.Condition

/-!
# A logarithmic estimate in terms of the first moments
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AdderRate

open Finset Function Real
open scoped Classical

open IntegerAdder Data TruthMines.Core.InformationTheory.ExponentialPacking

variable {I A B : Type} [Fintype I] (X : A → I → Letter 0) (Y : B → I → Letter 0)
  (b : I → ℝ) {f : Path} {x : ℝ}

def velocity (f : Path) (x : ℝ) (z : A × B) : ℝ :=
  centers X Y z / f.lengthScale.val x + f.w.deriv.val x * fields X Y b z

private def charge (f : Path) (x : ℝ) (m : I → Mark) (z : A × B) : ℝ :=
  (f.tax.val x - f.w.val x)*fields X Y b z - f.slope.val x*centers X Y z +
    (f.slope.val x-f.nu.val x)*markCount m

private theorem average (h : Bounds f x) (hl : 0 < f.lengthScale.val x) (z : A × B) :
    ∑ m, joint X Y b (f.beta x) (f.w.val x) m z * charge X Y b f x m z =
      -(f.D.val x*f.lengthScale.val x) *
        (tilted X Y b (f.t x) (f.w.val x) z * velocity X Y b f x z) := by
  let j (m : I → Mark) := joint X Y b (f.beta x) (f.w.val x) m z
  have he (m : I → Mark) : j m * charge X Y b f x m z =
      j m * ((f.tax.val x - f.w.val x)*fields X Y b z - f.slope.val x*centers X Y z) +
      (f.slope.val x-f.nu.val x) * (j m * markCount m) := by unfold charge; ring
  rw [sum_congr rfl fun m _ ↦ he m, sum_add_distrib, ← sum_mul, ← mul_sum]
  unfold j
  rw [joint_total X Y b h, joint_count X Y b h, Path.val_tax, Path.val_D, velocity]
  field_simp
  ring

private theorem allowance_sum (h : Bounds f x) :
    ∑ m : I → Mark, ∏ i, budget (f.B.val x) (f.C.val x) (f.tax.val x) (f.nu.val x)
      (f.beta x) (b i) (m i) ≤ exp (Fintype.card I*f.cost x) := by
  rw [← Fintype.prod_sum (fun i ↦ budget (f.B.val x) (f.C.val x) (f.tax.val x)
    (f.nu.val x) (f.beta x) (b i)), exp_nat_mul, ← card_univ, ← prod_const]
  exact prod_le_prod₀ (fun _ _ ↦ sum_nonneg fun _ _ ↦ budget_nonneg _ _ _ _ h.beta_nonneg ..)
    (fun i _ ↦ budget_bound h (b i))

variable [Fintype A] [Fintype B]

def partitionSum (t w : ℝ) := ∑ z, tilted X Y b t w z

private theorem mass (h : Bounds f x) :
    ∑ v : (I → Mark) × (A × B), joint X Y b (f.beta x) (f.w.val x) v.1 v.2 =
      partitionSum X Y b (f.t x) (f.w.val x) := by
  rw [Fintype.sum_prod_type, sum_comm]
  exact sum_congr rfl fun z _ ↦ joint_total X Y b h _ z

variable [Nonempty A] [Nonempty B]

theorem partition_pos (t w : ℝ) : 0 < partitionSum X Y b t w :=
  sum_pos (fun _ _ ↦ exp_pos _) univ_nonempty

theorem estimate (hd : Decodes X Y) (h : Bounds f x) (hl : 0 < f.lengthScale.val x)
    (line : Line (f.B.val x) (f.slope.val x) (f.C.val x) (f.tax.val x)) :
    -(f.D.val x*f.lengthScale.val x) *
        (∑ z, tilted X Y b (f.t x) (f.w.val x) z * velocity X Y b f x z) ≤
      partitionSum X Y b (f.t x) (f.w.val x) *
        (Fintype.card I*f.cost x - log (partitionSum X Y b (f.t x) (f.w.val x))) := by
  choose F ha hc using conditional X Y b hd line h.beta_nonneg (f.w.val x) (f.nu.val x)
  let ρ (v : (I → Mark) × (A × B)) := joint X Y b (f.beta x) (f.w.val x) v.1 v.2
  have he := weighted_log ρ (fun v ↦ F v.1 v.2) (fun _ ↦ joint_nonneg _ _ _ h.beta_nonneg ..)
    (by unfold ρ; rw [mass _ _ _ h]; exact partition_pos ..)
    (exp_pos (Fintype.card I*f.cost x)) (by
      rw [Fintype.sum_prod_type]
      exact (sum_le_sum (fun i _ ↦ hc i)).trans (allowance_sum b h))
  unfold ρ at he
  rw [mass _ _ _ h, log_exp, Fintype.sum_prod_type] at he
  refine le_trans ?_ ((sum_le_sum (s := univ) (fun m _ ↦ ha m)).trans he)
  rw [sum_comm, mul_sum]
  exact le_of_eq (sum_congr rfl fun z _ ↦ (average X Y b h hl z).symm)

end TruthMines.Results.AdderRate
