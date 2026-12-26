module

public import TruthMines.Results.SparseMahler.FirstMode

/-!
# Near orthogonality of short powers

Two different powers of a small point have a small inner product when
viewed along all the conjugates. The mean is taken after projection to
the unit circle. We first estimate it for each possible difference using
the distinct conjugates of the corresponding power.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.SparseMahler

open Polynomial Finset Core.NumberTheory.MahlerMeasure.LogKernel SparseLehmer Real
open scoped Classical ComplexConjugate

variable {s : Finset O} {φ : O →+* ℂ} {m : ℝ} {d i j : ℕ}

private lemma power_mode_small (hs : Orbit s) (hφ : Function.Injective φ)
    (hm : 1 ≤ m) (hh : 0 < logMass s φ)
    (hsmall : heightFactor m * (d * logMass s φ) ≤ #s)
    {n : ℕ} (hn : 0 < n) (hnd : n ≤ d) :
    m * ‖∑ x ∈ s, phase (φ x) ^ n‖ ≤ 8 * #s := by
  obtain ⟨t,q,ht,hq,hcard,hM,hphase⟩ := power_image hs φ n
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have ht1 : 0 < logMass t φ := by
    have hu : 0 < (n : ℝ) * logMass s φ := by positivity
    rw [hM] at hu
    exact pos_of_mul_pos_right hu hq'.le
  have ht2 : heightFactor m * logMass t φ ≤ #t := by
    apply le_of_mul_le_mul_left _ hq'
    calc
      _ = heightFactor m * (n * logMass s φ) := by rw [mul_left_comm, hM]
      _ ≤ heightFactor m * (d * logMass s φ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hnd) hh.le)
          (by unfold heightFactor; positivity)
      _ ≤ _ := hsmall.trans_eq (by exact_mod_cast hcard)
  rw [hphase, norm_mul, Complex.norm_natCast, hcard, Nat.cast_mul, mul_left_comm, mul_left_comm 8]
  exact mul_le_mul_of_nonneg_left (first_mode_small ht hφ hm ht1 ht2) hq'.le

def inner (s : Finset O) (φ : O →+* ℂ) (i j : ℕ) :=
  ∑ x ∈ s, phase (φ x) ^ i * conj (phase (φ x) ^ j)

lemma inner_self (hs : Orbit s) (φ : O →+* ℂ) (i : ℕ) : inner s φ i i = #s := by
  have he (x : O) (hx : x ∈ s) :
      phase (φ x) ^ i * conj (phase (φ x) ^ i) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,
      phase_norm ((hs.unit x hx).map φ).ne_zero,one_pow,one_pow,Complex.ofReal_one]
  rw [inner,sum_congr rfl he]
  simp

private lemma inner_flip (s : Finset O) (φ : O →+* ℂ) (i j : ℕ) :
    ‖inner s φ i j‖ = ‖inner s φ j i‖ := by
  rw [← Complex.norm_conj (inner s φ i j)]
  simp only [inner,map_sum,map_mul,starRingEnd_self_apply,mul_comm]

private lemma inner_lt (hs : Orbit s) (hφ : Function.Injective φ)
    (hm : 1 ≤ m) (hh : 0 < logMass s φ)
    (hsmall : heightFactor m * (d * logMass s φ) ≤ #s)
    (hij : j < i) (hi : i ≤ d) : m * ‖inner s φ i j‖ ≤ 8 * #s := by
  have he (x : O) (hx : x ∈ s) :
      phase (φ x) ^ i * conj (phase (φ x) ^ j) = phase (φ x) ^ (i-j) := by
    have hd : phase (φ x)^i = phase (φ x)^(i-j) * phase (φ x)^j := by
      rw [← pow_add, Nat.sub_add_cancel hij.le]
    rw [hd,mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,
      phase_norm ((hs.unit x hx).map φ).ne_zero,one_pow,one_pow,Complex.ofReal_one,mul_one]
  rw [inner,sum_congr rfl he]
  exact power_mode_small hs hφ hm hh hsmall (Nat.sub_pos_of_lt hij)
    ((Nat.sub_le _ _).trans hi)

theorem inner_small (hs : Orbit s) (hφ : Function.Injective φ)
    (hm : 1 ≤ m) (hh : 0 < logMass s φ)
    (hsmall : heightFactor m * (d * logMass s φ) ≤ #s)
    (hij : i ≠ j) (hi : i ≤ d) (hj : j ≤ d) :
    m * ‖inner s φ i j‖ ≤ 8 * #s := by
  rcases hij.lt_or_gt with h | h
  · rw [inner_flip]
    exact inner_lt hs hφ hm hh hsmall h hj
  · exact inner_lt hs hφ hm hh hsmall h hi


/-- The normalized evaluation column paired with the j-th angular column. -/
def pairing (s : Finset O) (φ : O →+* ℂ) (d i j : ℕ) :=
  ∑ x ∈ s, ((φ x)^i / ((size (φ x)^d : ℝ) : ℂ)) * conj (phase (φ x)^j)

private lemma pairing_error (hs : Orbit s) (φ : O →+* ℂ) (hi : i ≤ d) (j : ℕ) :
    ‖inner s φ i j - pairing s φ d i j‖ ≤ d * logMass s φ := by
  have he (x : O) (hx : x ∈ s) :
      ‖phase (φ x) ^ i * conj (phase (φ x) ^ j) -
       ((φ x)^i / ((size (φ x)^d : ℝ) : ℂ)) * conj (phase (φ x)^j)‖ ≤
        d * cost (φ x) - i * log ‖φ x‖ := by
    have hn := ((hs.unit x hx).map φ).ne_zero
    rw [← sub_mul,norm_mul,Complex.norm_conj,norm_pow,phase_norm hn,one_pow,mul_one,
      ← phase_pow]
    have hb : ‖(φ x)^i‖ ≤ size (φ x)^d := by
      rw [norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_le_size _) i).trans
        (pow_le_pow_right₀ (size_one _) hi)
    have h := radial_loss (pow_ne_zero i hn) hb
    rw [log_pow,norm_pow,log_pow] at h
    exact h
  have h := (norm_sum_le _ _).trans (sum_le_sum he)
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum] at h
  exact h.trans (sub_le_self _ (mul_nonneg (by positivity) (orbit_log_prod hs φ)))

theorem pairing_delta (hs : Orbit s) (hφ : Function.Injective φ)
    (hm : 1 ≤ m) (hh : 0 < logMass s φ)
    (hsmall : heightFactor m * (d * logMass s φ) ≤ #s)
    (hi : i ≤ d) (hj : j ≤ d) :
    m * ‖(if i = j then (#s : ℂ) else 0) - pairing s φ d i j‖ ≤ 9 * #s := by
  have hm0 : 0 ≤ m := by linarith
  have h1 : m * ‖inner s φ i j - pairing s φ d i j‖ ≤ #s := by
    refine le_trans (mul_le_mul_of_nonneg_left (pairing_error hs φ hi j) hm0) ?_
    have hb := (le_self_pow₀ hm (by decide : 2 ≠ 0)).trans (square_le_factor hm)
    exact (mul_le_mul_of_nonneg_right hb (by positivity)).trans hsmall
  split_ifs with h
  · subst j
    rw [← inner_self hs φ i]
    linarith [(show 0 ≤ (#s : ℝ) by positivity)]
  · rw [zero_sub,norm_neg]
    have he := norm_sub_norm_le (pairing s φ d i j) (inner s φ i j)
    rw [norm_sub_rev] at he
    linarith [inner_small hs hφ hm hh hsmall h hi hj, mul_le_mul_of_nonneg_left he hm0]

end TruthMines.Results.SparseMahler
