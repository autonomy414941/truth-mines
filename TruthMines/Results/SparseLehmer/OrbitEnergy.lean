module

public import TruthMines.Results.SparseLehmer.Twists
public import TruthMines.Results.SparseLehmer.Energy

/-!
# Energy entries for the powers of an orbit

Combine the finite-place product inequalities with chordal comparison. The
prime entry gains a whole `log p` per conjugate. For the diagonal entry we
use all nontrivial twists at once.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.SparseLehmer

open Core.NumberTheory.MahlerMeasure.LogKernel Real Polynomial Finset

def logMass (s : Finset O) (φ : O →+* ℂ) : ℝ := ∑ x ∈ s, cost (φ x)

def layer (φ : O →+* ℂ) (t : ℝ) (a : ℕ) (x : O) := point t (φ x) ^ a

variable {s : Finset O} {φ : O →+* ℂ} {a b n : ℕ} {t : ℝ}

private lemma big_conjugate (hH : 0 < logMass s φ) : ∃ x ∈ s, 1 < ‖φ x‖ := by
  by_contra! h
  have he : logMass s φ = 0 := by
    refine sum_eq_zero fun x hx ↦ ?_
    rw [cost, size, max_eq_left (h _ hx), log_one]
  exact hH.ne' he

lemma layer_inside (ht : 0 < t) (ha : 0 < a) (φ : O →+* ℂ) (x : O) :
    ‖layer φ t a x‖ < 1 := by
  rw [layer, point_pow]
  exact point_inside (by positivity) _

/-- Pair the prime or ordinary product estimate with two distinct layers. -/
theorem layers_cross (hs : Orbit s) (hφ : Function.Injective φ) (hH : 0 < logMass s φ)
    (ht : 0 < t) (hab : a ≠ b) (hn : 0 < n)
    (hd : ∀ x ∈ s, (n : O) ∣ ∏ y ∈ s, (x ^ a - y ^ b)) :
    energy s (layer φ t a) (layer φ t b) ≤
      #s * ((a + b : ℝ) * (logMass s φ + #s * t / 2) - log n) := by
  have hne := different_powers hs φ hφ (big_conjugate hH) hab
  have hlow := double_log_lower hs φ (fun x y ↦ x ^ a - y ^ b)
    (by intros; rw [map_sub, map_pow, map_pow]) hne hn hd
  have hu (x : O) (hx : x ∈ s) (y : O) (hy : y ∈ s) :
      kernel (layer φ t a x) (layer φ t b y) ≤
        (a : ℝ) * cost (φ x) + (b : ℝ) * cost (φ y) + (a * t + b * t) / 2 -
          log ‖φ (x ^ a - y ^ b)‖ := by
    have hxy := hne x hx y hy
    rw [map_sub, map_pow, map_pow, sub_ne_zero] at hxy
    rw [layer, layer, point_pow, point_pow, map_sub, map_pow, map_pow,
      ← cost_pow, ← cost_pow]
    exact kernel_chord (by positivity) (by positivity) hxy
  have h := sum_le_sum (s := s) fun x hx ↦ sum_le_sum (s := s) (hu x hx)
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at h
  unfold energy logMass
  linarith

private lemma base_diagonal (hs : Orbit s) (φ : O →+* ℂ) (ht : 0 < t) :
    energy s (point t ∘ φ) (point t ∘ φ) ≤
      circleEnergy s (phase ∘ φ) t + 4 * #s * logMass s φ := by
  have hne (x : O) (hx : x ∈ s) : φ x ≠ 0 := ((hs.unit x hx).map φ).ne_zero
  have h := sum_le_sum (s := s) fun x hx ↦ sum_le_sum (s := s) fun y hy ↦
    kernel_phase ht (hne x hx) (hne y hy)
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at h
  have hlog := mul_nonneg (Nat.cast_nonneg (α := ℝ) #s) (orbit_log_prod hs φ)
  simp only [energy, circleEnergy, logMass, Function.comp_apply]
  linarith

/-- A powered diagonal has only one copy of the smoothed angular energy. -/
theorem layers_diagonal (hs : Orbit s) (hφ : Function.Injective φ) (ht : 0 < t)
    (ha : 0 < a) (hinj : Set.InjOn (fun x : O ↦ x ^ a) ↑s) :
    energy s (layer φ t a) (layer φ t a) ≤ circleEnergy s (phase ∘ φ) t +
      #s * ((2 * a + 2 : ℝ) * logMass s φ + (a - 1 : ℝ) * (#s * t)) := by
  have hne := divided_nonzero hs φ hφ ha hinj
  have hlow := double_log_lower hs φ (divided a) (fun σ x y ↦ map_divided (act σ) a x y) hne
    (n := 1) zero_lt_one (fun _ _ ↦ by simp)
  have hu (x : O) (hx : x ∈ s) (y : O) (hy : y ∈ s) :
      kernel (layer φ t a x) (layer φ t a y) ≤
        kernel (point t (φ x)) (point t (φ y)) +
        ((a : ℝ) - 1) * (cost (φ x) + cost (φ y) + t) - log ‖φ (divided a x y)‖ := by
    rw [map_divided]
    have hd := hne x hx y hy
    rw [map_divided] at hd
    exact kernel_power ht ha ((hs.unit _ hy).map φ).ne_zero hd
  have h := sum_le_sum (s := s) fun x hx ↦ sum_le_sum (s := s) (hu x hx)
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at h
  simp only [Nat.cast_one, log_one, mul_zero] at hlow
  have hb := base_diagonal hs φ ht
  simp only [energy, logMass, Function.comp_apply] at hb ⊢
  linarith

end TruthMines.Results.SparseLehmer
