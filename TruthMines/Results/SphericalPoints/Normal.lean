module

public import TruthMines.Results.SphericalPoints.Equation

/-!
# Real normalization

One coordinate attains the maximum in the height. Set its absolute
weighted power equal to one, and its transverse derivative equal to
zero. Already the Jacobian identities control the other two slopes.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace SphericalPoints

structure Normal (s : Signature) where
  e : Equation
  F : Slot → ℝ[X]
  eqs : Identities s e.real F
  j : Slot
  small : ∀ i, term s e (fun l => eval 0 (F l)) i ≤ 1
  top : term s e (fun l => eval 0 (F l)) j = 1
  flat : eval 0 (derivative (F j)) = 0

namespace Normal

variable {s : Signature} (t : Normal s)

def x (i : Slot) := eval 0 (t.F i)
def y (i : Slot) := eval 0 (derivative (t.F i)) / (s.n i : ℝ)

lemma val_le (i : Slot) : |t.x i| ≤ 1 := by
  apply le_of_pow_le_pow_left₀ (s.ppos i).ne' zero_le_one
  rw [one_pow]
  exact (le_mul_of_one_le_left (by positivity) (t.e.lower i)).trans (t.small i)

lemma val_lower : 1 ≤ t.e.W * |t.x t.j| := by
  have he : |t.e.real t.j| * |t.x t.j|^s.p t.j = 1 := t.top
  conv_lhs => rw [← he]
  exact mul_le_mul (t.e.upper _) (pow_le_of_le_one (abs_nonneg _) (t.val_le _)
    (s.ppos _).ne') (by positivity) t.e.pos.le

lemma val_ne : t.x t.j ≠ 0 := by
  intro h
  have := t.val_lower
  norm_num [h] at this

lemma tangent : Tangent s t.e.real t.x t.y := t.eqs.initial_tangent

lemma slope_le (i : Slot) : |t.y i| ≤ t.e.W^2 := by
  have hy : t.y t.j = 0 := by simp [y, t.flat]
  have hg (k : Slot) : |cross t.x t.y k| ≤ t.e.W := by
    rw [t.tangent, Gradient, abs_mul, abs_pow]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (t.val_le _))).trans
      (t.e.upper k)
  have he : |t.x t.j| * |t.y i| ≤ t.e.W := by
    rcases Slot.casesOf t.j i with rfl|rfl|rfl
    · simpa [hy] using t.e.pos.le
    · have h := hg t.j.prev
      simpa only [cross, Slot.prev_next, Slot.prev_prev, hy, mul_zero, sub_zero, abs_mul] using h
    · have h := hg t.j.next
      simpa only [cross, Slot.next_next, Slot.next_prev, hy, mul_zero, zero_sub, abs_neg,
        abs_mul] using h
  calc
    _ ≤ t.e.W * |t.x t.j| * |t.y i| := le_mul_of_one_le_left (abs_nonneg _) t.val_lower
    _ ≤ _ := by rw [mul_assoc, sq]; exact mul_le_mul_of_nonneg_left he t.e.pos.le

def scale (s : Signature) := budget (fun t : Normal s => t.e)

lemma slope_mem (s : Signature) (i : Slot) :
    (fun t : Normal s => eval 0 (derivative (t.F i))) ∈ (scale s).growth := by
  have h : (fun t : Normal s => t.y i) ∈ (scale s).growth := ⟨2,fun t => t.slope_le i⟩
  have hn : (fun _ : Normal s => (s.n i : ℝ)) ∈ (scale s).growth :=
    (scale s).bounded |(s.n i : ℝ)| (fun _ => le_rfl)
  convert (scale s).growth.mul_mem hn h using 1
  funext t
  rw [Pi.mul_apply, y, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (s.npos i).ne')]

lemma spans (s : Signature) : Spans (scale s).growth fun i (t : Normal s) => t.x i := by
  intro z hz
  let c (i : Slot) (t : Normal s) : ℝ := if i = t.j then (t.x i ^ 2)⁻¹ else 0
  have hc (i : Slot) : c i ∈ (scale s).growth := by
    refine ⟨2,fun t => ?_⟩
    change |c i t| ≤ t.e.W^2
    unfold c
    split
    · rename_i h
      rw [h, abs_inv, abs_pow, ← inv_pow]
      exact pow_le_pow_left₀ (by positivity) ((inv_le_iff_one_le_mul₀ (abs_pos.mpr t.val_ne)).mpr
        t.val_lower) 2
    · rw [abs_zero]
      exact sq_nonneg _
  have hh := (scale s).growth.sum_mem (t := Finset.univ)
    (fun i _ => (scale s).growth.mul_mem (hc i) (hz i))
  convert hh using 1
  funext t
  simp only [Finset.sum_apply, Pi.mul_apply, Pi.pow_apply, c, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ t.val_ne), one_mul]

end Normal

end SphericalPoints
