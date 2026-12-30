module

public import TruthMines.Results.JacobianF11.Filtration
public import Mathlib.NumberTheory.FrobeniusNumber


/-!
# Universal control of the auxiliary bracket

The subtractions used in the reduction have smaller bracket than the initial
power in *every* direction where both components obey the common degree bound.
We work directly with these inequalities to avoid assuming that the auxiliary
polynomial has the same leading form after a change of slope.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianF11

open TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY

noncomputable section

variable {K : Type*} [Field K]

/-- Numerical relationship in the F11 row. -/
structure Indices (m n : ℕ) : Prop where
  lower : 2 ≤ m
  rel : n + 1 = 3 * m

variable {m n : ℕ} {P Q U : LaurentPolyY K}

def gap (m n : ℕ) : ℕ := m * n - m - n

theorem Indices.five (h : Indices m n) : 5 ≤ n := by
  obtain ⟨_, _⟩ := h
  omega

theorem Indices.gap_eq (h : Indices m n) : gap m n + m + n = m * n := by
  have hl := h.lower
  have hu := h.five
  have : m + n ≤ m * n := by nlinarith
  unfold gap
  omega

theorem Indices.gap_add (h : Indices m n) : gap m n + m = n * (m - 1) := by
  rw [Nat.mul_sub, mul_one, mul_comm n m, ← h.gap_eq]
  omega

/-- Control of the bracket at every simultaneous upper bound for the components. -/
def Principal (m n : ℕ) (P Q U : LaurentPolyY K) : Prop :=
  ∀ (r s d j : ℤ), 0 < d →
    Bound r s (m * d) P → Bound r s (n * d) Q → Bound r s j (laurentBracket P Q) →
      Bound r s (((gap m n : ℤ) + m) * d + j) (laurentBracket P U) ∧
      face r s (((gap m n : ℤ) + m) * d + j) (laurentBracket P U) =
        Polynomial.C (m : K) * (face r s (n * d) Q) ^ (m - 1) *
        face r s j (laurentBracket P Q)

theorem principal_start (h : Indices m n) (P Q : LaurentPolyY K) :
    Principal m n P Q (Q ^ m) := by
  intro r s d j _ _ hq hb
  have eq : ((gap m n : ℤ) + m) * d = ((m - 1 : ℕ) : ℤ) * (n * d) := by
    rw [← Nat.cast_add, h.gap_add, Nat.cast_mul]
    ring
  rw [eq, laurentBracket_pow_right]
  have hw := (hq.pow (m - 1)).scale (m : K)
  refine ⟨hw.mul hb, ?_⟩
  rw [hw.face_mul hb, (hq.pow _).face_scale, hq.face_pow]

theorem Principal.cancel (h : Indices m n) (hu : Principal m n P Q U)
    (a : K) {i k : ℕ} (hlt : k = 0 ∨ i * m + k * n < m * n) :
    Principal m n P Q (U - C a * (P ^ i * Q ^ k)) := by
  intro r s d j hd hp hq hb
  obtain ⟨h₁, h₂⟩ := hu r s d j hd hp hq hb
  have hsmall : Bound r s (((gap m n : ℤ) + m) * d + j - 1)
      (laurentBracket P (C a * (P ^ i * Q ^ k))) := by
    rw [laurentBracket_C_mul_right, laurentBracket_mul_right,
      laurentBracket_pow_right P P, laurentBracket_self, mul_zero, mul_zero, add_zero]
    apply Bound.scale
    rw [laurentBracket_pow_right]
    by_cases hk : k = 0
    · rw [hk, Nat.cast_zero, C_zero, zero_mul, zero_mul, mul_zero]
      exact bound_zero _ _ _
    have hs : i * m + (k - 1) * n < gap m n + m := by
      have e : (k - 1) * n + n = k * n := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
      have := h.gap_eq
      omega
    have he : ((i : ℤ) * m + ((k - 1 : ℕ) : ℤ) * n) < (gap m n : ℤ) + m := by
      exact_mod_cast hs
    apply ((hp.pow i).mul (((hq.pow (k - 1)).scale (k : K)).mul hb)).weaken
    have hx := mul_lt_mul_of_pos_right he hd
    linarith
  rw [laurentBracket_sub_right]
  refine ⟨h₁.sub (hsmall.weaken (by omega)), ?_⟩
  rw [face_sub, hsmall.face_zero (by omega), sub_zero, h₂]

theorem Indices.coprime (h : Indices m n) : Nat.Coprime m n := by
  have ha : m.gcd n ∣ 3 * m := dvd_mul_of_dvd_right (Nat.gcd_dvd_left m n) _
  rw [← h.rel] at ha
  have hb : m.gcd n ∣ 1 := (Nat.dvd_add_iff_right (Nat.gcd_dvd_right m n)).mpr ha
  exact Nat.eq_one_of_dvd_one hb

theorem Indices.represent (h : Indices m n) {k : ℕ} (hk : gap m n < k) (ht : k ≤ m * n) :
    ∃ i j : ℕ, i * m + j * n = k ∧ (j = 0 ∨ i * m + j * n < m * n) := by
  rcases ht.eq_or_lt with rfl | hlt
  · exact ⟨n, 0, by simp [mul_comm], Or.inl rfl⟩
  have hmem := (frobeniusNumber_iff.mp
    (frobeniusNumber_pair h.coprime h.lower (by have := h.five; omega))).2 k hk
  rw [AddSubmonoid.mem_closure_pair] at hmem
  obtain ⟨i, j, heq⟩ := hmem
  simp only [smul_eq_mul] at heq
  exact ⟨i, j, heq, Or.inr (heq.trans_lt hlt)⟩

end
end TruthMines.JacobianF11
