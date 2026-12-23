module

public import TruthMines.PlaquetteInfrared.Bilinear

/-!
# Log convexity of open-chain partition functions

The comparison will evaluate the two adjacent-moment ratios on the same
vector, an iterate for the smaller operator. No spectral resolution,
trace-class estimate or quantitative eigenvector lower bound is used.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace TruthMines.PlaquetteInfrared

open MeasureTheory Filter Topology

namespace Moment

variable {E : Type} [AddCommGroup E] [Module ℝ E]
  (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (T : Module.End ℝ E)

def m (f : E) (n : ℕ) : ℝ := B f ((T ^ n) f)

def ratio (f : E) (n : ℕ) : ℝ := m B T f (n+1) / m B T f n

variable {B T}

/-- Only symmetry with respect to the pairing and positivity of the
zeroth and first moments are needed. -/
structure Positive (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (T : Module.End ℝ E) : Prop where
  sym : ∀ f g, B (T f) g = B f (T g)
  zero : ∀ f, 0 ≤ B f f
  one : ∀ f, 0 ≤ B f (T f)

namespace Positive

variable (h : Positive B T)

theorem shift (f : E) (n : ℕ) : (T ^ n) (T f) = (T ^ (n+1)) f := by
  rw [pow_succ, Module.End.mul_apply]

theorem succ (f : E) (n : ℕ) : T ((T ^ n) f) = (T ^ (n+1)) f := by
  rw [pow_succ', Module.End.mul_apply]

include h

theorem shift_two (f : E) (n : ℕ) : m B T (T f) n = m B T f (n+2) := by
  unfold m
  rw [h.sym, shift, succ]

theorem nonneg (f : E) (n : ℕ) : 0 ≤ m B T f n := by
  induction n using Nat.twoStepInduction generalizing f with
  | zero => simpa [m] using h.zero f
  | one => simpa [m] using h.one f
  | more n ih _ => rw [← h.shift_two]; exact ih _

theorem even (f : E) (k n : ℕ) : m B T ((T ^ k) f) n = m B T f (n + 2*k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [← succ, h.shift_two, ih, Nat.mul_succ, ← add_assoc, add_right_comm n 2]

/-- Log convexity by testing the positive n-th form on Tf minus a times f. -/
theorem quadratic (f : E) (n : ℕ) (a : ℝ) :
    0 ≤ m B T f (n+2) - 2*a*m B T f (n+1) + a^2*m B T f n := by
  have p := h.nonneg (T f - a • f) n
  unfold m at p ⊢
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    h.sym, shift, succ] at p
  linarith

theorem monotone {f : E} (hp : ∀ n, 0 < m B T f n) : Monotone (ratio B T f) := by
  refine monotone_nat_of_le_succ fun n => ?_
  unfold ratio
  rw [div_le_div_iff₀ (hp n) (hp (n+1))]
  have p := h.quadratic f n (m B T f (n+1) / m B T f n)
  have hp' := hp n
  field_simp at p
  linarith

theorem lower {f : E} (hp : ∀ n, 0 < m B T f n) (n : ℕ) :
    ratio B T f 0 ^ n * B f f ≤ m B T f n := by
  induction n with
  | zero => simp [m]
  | succ n ih =>
    have p : ratio B T f 0 * m B T f n ≤ m B T f (n+1) :=
      (le_div_iff₀ (hp n)).mp (h.monotone hp (Nat.zero_le n))
    rw [pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (div_pos (hp 1) (hp 0)).le).trans p

theorem upper {f : E} (hp : ∀ n, 0 < m B T f n) (n j : ℕ) (hn : n ≤ j) :
    m B T f n ≤ ratio B T f j ^ n * B f f := by
  induction n with
  | zero => simp [m]
  | succ n ih =>
    have p : m B T f (n+1) ≤ ratio B T f j * m B T f n :=
      (div_le_iff₀ (hp n)).mp (h.monotone hp (Nat.le_of_succ_le hn))
    rw [pow_succ', mul_assoc]
    exact p.trans (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hn)) (div_pos (hp _) (hp _)).le)

end Positive

/-- A comparison of growth, with the entire loss at the endpoints. -/
theorem compare {S : Module.End ℝ E} (hs : Positive B S) (ht : Positive B T)
    {w : E} (hp : ∀ n, 0 < m B S w n) (n : ℕ)
    (v : E) (hv : v = (S ^ n) w)
    (hq : ∀ j, 0 < m B T v j) (ho : B v (S v) ≤ B v (T v))
    {D : ℝ} (hd : m B T v n * B w w ≤ D * m B T w n * B v v) :
    m B S w n ≤ D * m B T w n := by
  have hvp : 0 < B v v := by simpa [m] using hq 0
  have hr : ratio B S w (2*n) ≤ ratio B T v 0 := by
    have he : ratio B S w (2*n) = ratio B S v 0 := by
      rw [hv, ratio, ratio, hs.even, hs.even]
      simp only [zero_add, add_comm]
    rw [he]
    simpa only [ratio, m, zero_add, pow_zero, pow_one, Module.End.one_apply] using
      div_le_div_of_nonneg_right ho hvp.le
  apply le_of_mul_le_mul_right _ hvp
  have hu := hs.upper hp n (2*n) (by omega)
  calc
    _ ≤ (ratio B T v 0 ^ n * B w w) * B v v := by
      apply mul_le_mul_of_nonneg_right _ hvp.le
      exact hu.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (div_pos (hp _) (hp _)).le hr n) (hs.zero w))
    _ = (ratio B T v 0 ^ n * B v v) * B w w := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (ht.lower hq n) (hs.zero w)).trans hd

end Moment

end TruthMines.PlaquetteInfrared
