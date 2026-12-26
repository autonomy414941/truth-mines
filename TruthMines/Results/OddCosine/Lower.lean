module

public import TruthMines.Results.OddCosine.Moment

/-!
# Bit-flip lower bound and repeated-entry absorption for weighted suffix moments
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.OddCosine

open Finset Real
open scoped Classical

open TruthMines.Core.InformationTheory.SubsetSum

variable {A : Type} {a b : ℕ}

theorem flip_value (s : ℕ) (m : Word b) (g : A → Word b) (u : Tuple s A) :
    value s (Core.InformationTheory.SubsetSum.flip m g) u = value s g u := by
  unfold value
  apply prod_congr rfl
  intro k _
  cases hm : m k
  · simp [row, Core.InformationTheory.SubsetSum.flip, hm]
  · have hsum (d : Bool) : row (Core.InformationTheory.SubsetSum.flip m g) u d k + row g u d k = s := by
      unfold row
      rw [← sum_add_distrib]
      refine (sum_congr rfl (g := fun _ ↦ 1) ?_).trans (by simp)
      intro j _
      simp only [Core.InformationTheory.SubsetSum.flip, hm, ↓reduceIte]
      cases g (u (d, j)) k <;> decide
    have htrue := hsum true
    have hfalse := hsum false
    have hle1 := row_le g u true k
    have hle2 := row_le g u false k
    unfold K
    split_ifs <;> first | rfl | omega

variable [Fintype A]

theorem flip_Q (s : ℕ) (m : Word b) (f : A → Word a) (g : A → Word b) :
    Q s f (flip m g) = Q s f g := by
  unfold Q
  simp_rw [flip_value]

theorem flip_signal (s : ℕ) (f : A → Word a) (g : A → Word b) (p : Probe s a b) :
    ∑ m : Word b, signal s f (Core.InformationTheory.SubsetSum.flip m g) p =
      amp f p.1 * ∏ k : Fin b, (rotor s (p.2 k) + 1) := by
  unfold signal wave amp spinChar Core.InformationTheory.SubsetSum.flip
  rw [sum_comm]
  rw [sum_mul]
  apply sum_congr rfl
  intro x _
  rw [← mul_sum]
  congr 1
  rw [← Fintype.prod_sum (fun (k : Fin b) (d : Bool) ↦
    rotor s (p.2 k) ^ (if d then !(g x k) else g x k).toNat)]
  apply prod_congr rfl
  intro k _
  rw [Fintype.sum_bool]
  cases g x k <;> simp [add_comm]

theorem lower_card {s : ℕ} (hs : 1 ≤ s) (f : A → Word a) (g : A → Word b) :
    gammaCos s ^ b * (Fintype.card A : ℝ) ^ (2 * s) ≤ base s ^ a * Q s f g := by
  let N : ℝ := Fintype.card (Word b)
  have hN : N = (2 : ℝ) ^ b := by simp [N, Word]
  have hNpos : 0 < N := by rw [hN]; positivity
  have hj := sum_le_sum (s := (univ : Finset (Probe s a b))) (fun p _ ↦
    mul_le_mul_of_nonneg_left
      (moment_jensen (fun m : Word b ↦ signal s f (flip m g) p) (2 * s))
      (probeWeight_nonneg hs p))
  simp_rw [mul_left_comm (probeWeight s _), ← mul_sum] at hj
  have hlhs :
      (∑ p : Probe s a b, probeWeight s p * ‖∑ m : Word b, signal s f (flip m g) p‖ ^ (2 * s)) =
        (volume s a * energy s f) * ((4 : ℝ) ^ s * gammaCos s) ^ b := by
    simp_rw [flip_signal, norm_mul, norm_prod, mul_pow, ← prod_pow]
    rw [Fintype.sum_prod_type]
    have hsplit (t1 : Points s a) (t2 : Fin b → Mode s) :
        probeWeight s (t1, t2) * (‖amp f t1‖ ^ (2 * s) *
          ∏ k : Fin b, ‖rotor s (t2 k) + 1‖ ^ (2 * s)) =
        ‖amp f t1‖ ^ (2 * s) *
          ∏ k : Fin b, (prob s (t2 k) * ‖rotor s (t2 k) + 1‖ ^ (2 * s)) := by
      rw [probeWeight, ← mul_assoc, mul_comm (∏ k, prob s (t2 k)), mul_assoc, ← prod_mul_distrib]
    simp_rw [hsplit, ← mul_sum, ← sum_mul, ← fourier]
    congr 1
    rw [← Fintype.prod_sum (fun (_ : Fin b) (m : Mode s) ↦
      prob s m * ‖rotor s m + 1‖ ^ (2 * s))]
    simp [unit_moment hs, mul_pow]
  have hrhs :
      (∑ p : Probe s a b, probeWeight s p * ∑ m : Word b, ‖signal s f (Core.InformationTheory.SubsetSum.flip m g) p‖ ^ (2 * s)) =
        N * (volume s a * Q s f g) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    simp_rw [← moment_Q, flip_Q]
    rw [sum_const, card_univ, nsmul_eq_mul]
  rw [hlhs, hrhs] at hj
  have hj' := le_of_mul_le_mul_left
    (hj.trans_eq (by ring : N ^ (2 * s) * (N * (volume s a * Q s f g)) =
      N * (N ^ (2 * s) * (volume s a * Q s f g)))) hNpos
  have h4 : ((4 : ℝ) ^ s) ^ b = N ^ (2 * s) := by
    rw [hN, ← pow_mul, ← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    congr 1
    ring
  rw [mul_pow, h4] at hj'
  have hN2s : 0 < N ^ (2 * s) := pow_pos hNpos (2 * s)
  have hvol : 0 < volume s a := volume_pos s a
  have hQ : gammaCos s ^ b * energy s f ≤ Q s f g := by
    apply le_of_mul_le_mul_left _ hvol
    apply le_of_mul_le_mul_left _ hN2s
    linarith
  have hlow := lower s f
  have hgam : 0 ≤ gammaCos s ^ b :=
    pow_nonneg (div_pos (LCos_pos hs) (base_pos s)).le b
  calc
    gammaCos s ^ b * (Fintype.card A : ℝ) ^ (2 * s)
      ≤ gammaCos s ^ b * (base s ^ a * energy s f) := mul_le_mul_of_nonneg_left hlow hgam
    _ = base s ^ a * (gammaCos s ^ b * energy s f) := by ring
    _ ≤ base s ^ a * Q s f g := mul_le_mul_of_nonneg_left hQ (pow_nonneg (base_pos s).le a)

theorem one_pair {s : ℕ} (hs : 1 ≤ s) (f : A → Word a) (g : A → Word b)
    (i j : Slots s) (x : A) :
    volume s a * ∑ u ∈ hits s f, same i j x u * value s g u ≤
      ∑ p : Probe s a b, probeWeight s p * ‖signal s f g p‖ ^ (2 * s - 2) := by
  by_cases h : i = j
  · have hh : 0 ≤ ∑ p : Probe s a b, probeWeight s p * ‖signal s f g p‖ ^ (2 * s - 2) :=
      sum_nonneg (fun p _ ↦ mul_nonneg (probeWeight_nonneg hs p) (by positivity))
    simpa [same, h] using hh
  let w (y : A) : ℝ := if y = x then 1 else 0
  have he (u : Tuple s A) : same i j x u = w (u i) * w (u j) := by
    unfold same w
    split_ifs <;> norm_num <;> tauto
  have hn (p : Probe s a b) (k : Slots s) :
      ∑ y : A, (w y : ℂ) * phase k.1 (wave s f g p y) = phase k.1 (wave s f g p x) := by
    rw [sum_eq_single x]
    · simp [w]
    · intro y _ hne
      simp [w, hne]
    · simp
  rw [formula s f g (same i j x)]
  apply sum_le_sum
  intro p _
  apply mul_le_mul_of_nonneg_left _ (probeWeight_nonneg hs p)
  simp_rw [he, packet, factor_pair h (wave s f g p), hn]
  refine (Complex.re_le_norm _).trans_eq ?_
  simp only [norm_mul, norm_phase, norm_wave, remaining_norm h, one_mul]
  rfl

theorem repeated_Q {s : ℕ} (hs : 1 ≤ s) (f : A → Word a) (g : A → Word b)
    {d : ℝ} (hd : 0 ≤ d) :
    d * ∑ u ∈ bad s f, value s g u ≤
      Q s f g + (d * ((2 * s : ℕ) : ℝ) ^ 2 * Fintype.card A) ^ s := by
  let k : ℝ := d * ((2 * s : ℕ) : ℝ) ^ 2 * Fintype.card A
  have hk : 0 ≤ k := by unfold k; positivity
  apply le_of_mul_le_mul_left _ (volume_pos s a)
  rw [mul_left_comm]
  have hw := weighted_bad s f (value s g) (value_nonneg hs g)
    (volume_pos s a).le (one_pair hs f g)
  refine (mul_le_mul_of_nonneg_left hw hd).trans ?_
  have hi := sum_le_sum (s := (univ : Finset (Probe s a b))) (fun p _ ↦
    mul_le_mul_of_nonneg_left
      (absorb_power (x := ‖signal s f g p‖) hs hk)
      (probeWeight_nonneg hs p))
  simp_rw [mul_left_comm (probeWeight s _) k, mul_add] at hi
  rw [← mul_sum, sum_add_distrib, ← moment_Q, ← sum_mul, probeWeight_sum] at hi
  dsimp [k] at hi
  linarith

end TruthMines.Results.OddCosine
