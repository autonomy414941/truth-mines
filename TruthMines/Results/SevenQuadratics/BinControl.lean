module

public import TruthMines.Results.SevenQuadratics.Bins

/-! The envelope dominates all the correlations in a bin simultaneously. -/

@[expose] public section

open Finset
open scoped Classical ComplexConjugate
noncomputable section

namespace TruthMines.Results.SevenQuadratics

variable {X M : ℕ} [NeZero X] [NeZero M]

lemma bin_expand (k : Sample M X) (v : ℤ) {s : Finset ℤ}
    (hs : s ⊆ interval X) (f : ℤ → ℂ) :
    ∑ x ∈ s, f x * wave k (v*x) =
      (∑ x ∈ s, f x * wave (bin k v) x) +
      ∑ a ∈ range X, ((wave (remainder k v : Sample M X) (a+1) -
        wave (remainder k v : Sample M X) a) *
          ∑ x ∈ tailSet s a, f x * wave (bin k v) x) := by
  let ψ := wave (remainder k v : Sample M X)
  simp only [tailSet,sum_filter,mul_sum]
  rw [sum_comm (s := range X), ← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  have he : ψ x = 1 + ∑ a ∈ range X, if (a:ℤ)+1 ≤ x then ψ (a+1) - ψ a else 0 := by
    rw [telescope ψ (hs hx),AddChar.map_zero_eq_one]
    ring
  rw [bin_phase,he,← mul_assoc, mul_add,mul_one]
  conv_lhs => rhs; rw [mul_comm,sum_mul]
  simp only [ψ,ite_mul,zero_mul,mul_ite,mul_zero]

lemma bin_control (k : Sample M X) (v : ℤ) {s : Finset ℤ}
    (hs : s ⊆ interval X) (f : ℤ → ℂ) :
    ‖∑ x ∈ s, f x * wave k (v*x)‖ / X ≤ envelope s f (bin k v) := by
  let ψ := wave (remainder k v : Sample M X)
  have he : ‖ψ 1-1‖ ≤ 16 / (X:ℝ) := by
    have hm := qpos M
    have hx := qpos X
    have hr : |(remainder k v:ℝ)| ≤ (M:ℝ)*X := by exact_mod_cast (bin_spec k v).2
    refine (wave_change _ _).trans ?_
    rw [Int.cast_one,abs_one,mul_one]
    calc
      _ ≤ 16 * ((M:ℝ)*X) / (Period M X:ℝ) := by gcongr
      _ = _ := by unfold Period; push_cast; field_simp
  rw [bin_expand k v hs f,envelope]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro a _
  have hid : ψ (a+1) - ψ a = ψ a * (ψ 1-1) := by
    rw [AddChar.map_add_eq_mul,mul_sub,mul_one]
  rw [hid,norm_mul,norm_mul,wave_norm,one_mul]
  exact mul_le_mul_of_nonneg_right he (norm_nonneg _)

def shifted (f : ℤ → ℂ) (u x : ℤ) := f (x+u) * conj (f x)

def corrBin (f : ℤ → ℂ) (u : ℤ) (z : ZMod X) :=
  envelope (slice (interval X) u) (shifted f u) z

def corrVal (k : Sample M X) (f : ℤ → ℂ) (u v : ℤ) :=
  ‖corr (wave k) (interval X) f u v‖ / X

variable {f : ℤ → ℂ}

lemma slice_spec {R : Type} [CommRing R] {s : Finset R} {x u : R} :
    x ∈ slice s u ↔ x ∈ s ∧ x+u ∈ s :=
  mem_filter

lemma slice_sub {R : Type} [CommRing R] (s : Finset R) (u : R) : slice s u ⊆ s :=
  fun _ hx ↦ (slice_spec.mp hx).1

omit [NeZero X] in
lemma shifted_bound (hf : ∀ x ∈ interval X, ‖f x‖ ≤ 1) (u : ℤ) :
    ∀ x ∈ slice (interval X) u, ‖shifted f u x‖ ≤ 1 := by
  intro x hx
  obtain ⟨hx,hxu⟩ := slice_spec.mp hx
  rw [shifted,norm_mul,Complex.norm_conj]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hf _ hxu)).trans (hf _ hx)

lemma corrVal_le (k : Sample M X) (hf : ∀ x ∈ interval X, ‖f x‖ ≤ 1) (u v : ℤ) :
    corrVal k f u v ≤ 1 := by
  rw [corrVal,div_le_one (qpos _),corr]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _x ∈ slice (interval X) u, (1:ℝ) := by
      refine sum_le_sum fun x hx ↦ ?_
      rw [norm_mul,wave_norm,mul_one]
      exact shifted_bound hf u x hx
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast (card_le_card (slice_sub _ _)).trans_eq (card_interval X)

lemma corrVal_bound (k : Sample M X) (f : ℤ → ℂ) (u v : ℤ) :
    corrVal k f u v ≤ corrBin f u (bin k v) :=
  bin_control k v (s := slice (interval X) u) (slice_sub _ _) (shifted f u)

lemma corrBin_sq (hf : ∀ x ∈ interval X, ‖f x‖ ≤ 1) (u : ℤ) :
    ∑ z : ZMod X, corrBin f u z ^ 2 ≤ 514 :=
  envelope_sq (slice_sub _ _) (shifted_bound hf u)

end TruthMines.Results.SevenQuadratics
