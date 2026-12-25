module

public import TruthMines.Results.SevenQuadratics.Fejer
public import TruthMines.Results.SevenQuadratics.Differences

/-! Frequency bins of width X⁻¹ and a square-summable envelope over the bins. -/

@[expose] public section

open Finset ZMod
open scoped Classical ComplexConjugate
noncomputable section

namespace TruthMines.Results.SevenQuadratics

variable {X M : ℕ} [NeZero X] [NeZero M]

def bin (k : Sample M X) (v : ℤ) : ZMod X :=
  ((k * (v : Sample M X)).val / (M*X) : ℕ)

def center (M X : ℕ) (z : ZMod X) : ℤ := (M:ℤ)*X*z.val

def remainder (k : Sample M X) (v : ℤ) : ℤ :=
  ((k * (v : Sample M X)).val % (M*X) : ℕ)

lemma bin_spec (k : Sample M X) (v : ℤ) :
    ((k * (v : Sample M X)).val : ℤ) = center M X (bin k v) + remainder k v ∧
    |remainder k v| ≤ (M:ℤ)*X := by
  let a := (k * (v : Sample M X)).val
  have hm := Nat.mul_pos (NeZero.pos M) (NeZero.pos X)
  have he : (bin k v).val = a/(M*X) := by
    rw [bin,ZMod.val_natCast,Nat.mod_eq_of_lt]
    rw [Nat.div_lt_iff_lt_mul hm,mul_comm X]
    exact (k * (v : Sample M X)).val_lt
  constructor
  · rw [center,he,remainder]
    exact_mod_cast (Nat.div_add_mod a (M*X)).symm
  · rw [remainder,abs_of_nonneg (by positivity)]
    exact_mod_cast (Nat.mod_lt a hm).le

lemma bin_near (k : Sample M X) (v : ℤ) : Near k v (center M X (bin k v)) 1 := by
  obtain ⟨he,hb⟩ := bin_spec k v
  refine ⟨_, by simpa only [Nat.cast_one,one_mul] using hb, ?_⟩
  rw [← he,Int.cast_natCast,natCast_zmod_val]

lemma bin_phase (k : Sample M X) (v x : ℤ) :
    wave k (v*x) = wave (bin k v) x * wave (remainder k v : Sample M X) x := by
  have he := (bin_spec k v).1
  unfold center at he
  rw [← Nat.cast_mul M X] at he
  have h := wave_bin (X := X) (m := M*X) _ _ _ x he
  rw [natCast_zmod_val,natCast_zmod_val] at h
  rw [← h,wave_apply,wave_apply,Int.cast_mul,mul_assoc k]

lemma interval_parseval {s : Finset ℤ} (hs : s ⊆ interval X) (f : ℤ → ℂ) :
    ∑ r : ZMod X, ‖∑ x ∈ s, f x * wave r x‖^2 = (X:ℝ) * ∑ x ∈ s, ‖f x‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, expand_sq, Complex.ofReal_mul, Complex.ofReal_natCast]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [sum_comm]
  have he (y : ℤ) (hy : y ∈ s) : ∑ r : ZMod X, f x * wave r x * conj (f y * wave r y) =
      if y=x then (X : ℂ) * (f x * conj (f x)) else 0 := by
    calc
      _ = f x * conj (f y) * ∑ r : ZMod X, stdAddChar (r*((x:ZMod X) - (y:ZMod X))) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro r _
        rw [map_mul (starRingEnd ℂ), mul_sub, char_sub,wave_apply,wave_apply]
        ring
      _ = _ := by
        simp only [ortho,sub_eq_zero]
        by_cases e : y = x
        · subst y; simp [mul_comm]
        · have hh : (x:ZMod X) ≠ y := fun h ↦ e (residue_inj (hs hx) (hs hy) h).symm
          simp [e,hh]
  rw [sum_congr rfl he,ofReal_norm_sq]
  simp [hx]

def partialNorm (s : Finset ℤ) (f : ℤ → ℂ) (z : ZMod X) : ℝ :=
  ‖∑ x ∈ s, f x * wave z x‖

def tailSet (s : Finset ℤ) (a : ℕ) := s.filter fun x ↦ (a:ℤ)+1 ≤ x

def envelope (s : Finset ℤ) (f : ℤ → ℂ) (z : ZMod X) : ℝ :=
  (partialNorm s f z + 16/(X:ℝ) *
    ∑ a ∈ range X, partialNorm (tailSet s a) f z) / X

lemma envelope_nonneg (s : Finset ℤ) (f : ℤ → ℂ) (z : ZMod X) : 0 ≤ envelope s f z := by
  unfold envelope partialNorm
  positivity

lemma partial_bound {s : Finset ℤ} (hs : s ⊆ interval X) {f : ℤ → ℂ}
    (hf : ∀ x ∈ s, ‖f x‖ ≤ 1) :
    ∑ z : ZMod X, partialNorm s f z ^ 2 ≤ (X:ℝ)^2 := by
  unfold partialNorm
  rw [interval_parseval hs,sq (X:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ _x ∈ s, (1:ℝ)^2 := sum_le_sum fun x hx ↦ pow_le_pow_left₀ (norm_nonneg _) (hf x hx) _
    _ ≤ _ := by
      rw [one_pow,sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast (card_le_card hs).trans_eq (card_interval _)

lemma envelope_sq {s : Finset ℤ} (hs : s ⊆ interval X) {f : ℤ → ℂ}
    (hf : ∀ x ∈ s, ‖f x‖ ≤ 1) :
    ∑ z : ZMod X, envelope s f z ^ 2 ≤ 514 := by
  have hx := qpos X
  have ht (a : ℕ) : ∑ z : ZMod X, partialNorm (tailSet s a) f z ^ 2 ≤ (X:ℝ)^2 :=
    partial_bound (Subset.trans (filter_subset _ _) hs) (fun x hx ↦ hf x (mem_filter.mp hx).1)
  have he : ∑ z : ZMod X, (∑ a ∈ range X, partialNorm (tailSet s a) f z)^2 ≤ (X:ℝ)^4 := by
    calc
      _ ≤ ∑ z : ZMod X, (X:ℝ) * ∑ a ∈ range X, partialNorm (tailSet s a) f z ^ 2 := by
        refine sum_le_sum fun z _ ↦ ?_
        simpa only [card_range] using real_cs (range X) (fun a ↦ partialNorm (tailSet s a) f z)
      _ ≤ (X:ℝ) * ∑ _a ∈ range X, (X:ℝ)^2 := by
        rw [← mul_sum,sum_comm]
        exact mul_le_mul_of_nonneg_left (sum_le_sum fun a _ ↦ ht a) hx.le
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; ring
  simp only [envelope,div_pow, ← sum_div]
  rw [div_le_iff₀ (pow_pos hx _)]
  calc
    _ ≤ ∑ z : ZMod X, (2 * partialNorm s f z ^ 2 +
        (2 * (16/(X:ℝ))^2) * (∑ a ∈ range X, partialNorm (tailSet s a) f z)^2) := by
      apply sum_le_sum
      intro z _
      nlinarith [sq_nonneg (partialNorm s f z - (16/(X:ℝ)) *
        ∑ a ∈ range X, partialNorm (tailSet s a) f z)]
    _ ≤ 2*(X:ℝ)^2 + (2*(16/(X:ℝ))^2) * (X:ℝ)^4 := by
      rw [sum_add_distrib,← mul_sum,← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left (partial_bound hs hf) (by norm_num))
        (mul_le_mul_of_nonneg_left he (by positivity))
    _ = _ := by field_simp; ring

end TruthMines.Results.SevenQuadratics
