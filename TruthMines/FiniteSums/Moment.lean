module

public import TruthMines.FiniteSums.Fair

/-!
# Positive-order power sums and entropy of a finite law
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiniteSums

open Finset Function Real
open scoped Classical

namespace Law

variable {A B C G : Type} [AddCommGroup G]

variable (q : Law A)

def M (a : ℝ) : ℝ := ∑ x ∈ q.s, q.p x ^ a

def H : ℝ := q.E fun x ↦ -log (q.p x)

def R (a : ℝ) : ℝ := if a = 1 then q.H else log (q.M a) / (1 - a)

theorem M_pos (a : ℝ) : 0 < q.M a :=
  sum_pos (fun _ hx ↦ rpow_pos_of_pos (q.pos hx) _) q.nonempty

@[simp] theorem M_one : q.M 1 = 1 := by simp [M, q.total]

theorem M_eq (a : ℝ) : q.M a = q.E fun x ↦ q.p x ^ (a - 1) := by
  apply sum_congr rfl
  intro x hx
  dsimp only
  rw [rpow_sub_one (q.pos hx).ne', mul_div_cancel₀ _ (q.pos hx).ne']

theorem M_anti {a b : ℝ} (h : a ≤ b) : q.M b ≤ q.M a :=
  sum_le_sum fun x hx ↦ rpow_le_rpow_of_exponent_ge (q.pos hx) (q.le_one x) h

theorem M_sum {a : ℝ} (ha : 0 < a) (s : Finset B) (f : B → A)
    (hf : Injective f) : (∑ i ∈ s, q.p (f i) ^ a) ≤ q.M a := by
  rw [← sum_image (f := fun x ↦ q.p x ^ a) hf.injOn]
  have he : (∑ x ∈ s.image f, q.p x ^ a) =
      ∑ x ∈ (s.image f ∩ q.s), q.p x ^ a := by
    refine (sum_subset inter_subset_left ?_).symm
    intro x hx he
    rw [q.outside (fun h ↦ he (mem_inter.mpr ⟨hx,h⟩)), zero_rpow ha.ne']
  rw [he]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ ↦
    rpow_nonneg (q.nn _) _

theorem p_log (x : A) : 0 ≤ -log (q.p x) :=
  neg_nonneg.mpr (log_nonpos (q.nn x) (q.le_one x))

theorem log_mean {g : A → ℝ} (hg : ∀ x ∈ q.s, 0 < g x) :
    q.E (fun x ↦ log (g x)) ≤ log (q.E g) := by
  have ht : 0 < q.E g := sum_pos (fun _ hx ↦ mul_pos (q.pos hx) (hg _ hx)) q.nonempty
  have h := q.mono (g := fun x ↦ log (g x) - log (q.E g))
    (h := fun x ↦ (q.E g)⁻¹ * g x - 1) (fun x hx ↦ by
      rw [← log_div (hg x hx).ne' ht.ne', inv_mul_eq_div]
      exact log_le_sub_one_of_pos (div_pos (hg x hx) ht))
  rw [sub, sub, const, const, mul, inv_mul_cancel₀ ht.ne'] at h
  linarith

theorem H_le (a : ℝ) : (1-a) * q.H ≤ log (q.M a) := by
  rw [M_eq]
  refine le_trans ?_ (q.log_mean (fun _ hx ↦ rpow_pos_of_pos (q.pos hx) _))
  rw [H, ← mul]
  exact le_of_eq (q.congr fun x hx ↦ by rw [log_rpow (q.pos hx)]; ring)

theorem atom_le_H {t : A} (hm : ∀ x, q.p x ≤ q.p t) :
    -log (q.p t) ≤ q.H := by
  rw [H, ← q.const (-log (q.p t))]
  exact q.mono fun x hx ↦ neg_le_neg (log_le_log (q.pos hx) (hm x))

end Law

end TruthMines.FiniteSums
