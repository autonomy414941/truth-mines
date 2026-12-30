module

public import TruthMines.Results.JacobianF11.Principal
public import TruthMines.Results.JacobianF11.Commutation


/-!
# Constructing an auxiliary element of weight at most 7D + 5

Here D = mn - m - n. The Laurent variable has nonzero weight. The trailing
degree of the common face is coprime to seven, so every commuting remainder
above the cutoff admits a subtraction by one product of the generators.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianF11

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY

noncomputable section

variable {K : Type*} [Field K]

variable [CharZero K] {m n : ℕ} {r s : ℤ} {P Q : LaurentPolyY K}
    {f : Polynomial K} {a b : K}

/-- The data common to both charts. -/
structure Seed (m n : ℕ) (r s : ℤ) (P Q : LaurentPolyY K) (f : Polynomial K)
    (a b : K) : Prop where
  idx : Indices m n
  hr : r ≠ 0
  ha : a ≠ 0
  hb : b ≠ 0
  hf : f ≠ 0
  prim : Nat.Coprime 7 f.natTrailingDegree
  bp : Bound r s (m * 7) P
  bq : Bound r s (n * 7) Q
  bj : Bound r s (5 - (r + s)) (laurentBracket P Q)
  fp : face r s (m * 7) P = Polynomial.C a * f ^ m
  fq : face r s (n * 7) Q = Polynomial.C b * f ^ n

omit [CharZero K] in
theorem Seed.canceller (h : Seed m n r s P Q f a b)
    {i j : ℕ} {k : ℕ} (hd : i * m + j * n = k) (c : K) :
    ∃ t : K, Bound r s (↑(7 * k : ℕ)) (C t * (P ^ i * Q ^ j)) ∧
      face r s (↑(7 * k : ℕ)) (C t * (P ^ i * Q ^ j)) = Polynomial.C c * f ^ k := by
  have he : (↑(7 * k : ℕ) : ℤ) = (i : ℤ) * (m * 7) + (j : ℤ) * (n * 7) := by
    rw [← hd]
    push_cast
    ring
  rw [he]
  let t := c / (a ^ i * b ^ j)
  have hk := (h.bp.pow i).mul (h.bq.pow j)
  refine ⟨t, hk.scale t, ?_⟩
  rw [hk.face_scale, (h.bp.pow i).face_mul (h.bq.pow j),
    h.bp.face_pow, h.bq.face_pow, h.fp, h.fq, mul_pow, mul_pow]
  have hcoef : t * (a ^ i * b ^ j) = c :=
    div_mul_cancel₀ c (mul_ne_zero (pow_ne_zero _ h.ha) (pow_ne_zero _ h.hb))
  calc
    _ = Polynomial.C (t * (a ^ i * b ^ j)) * (f ^ m) ^ i * (f ^ n) ^ j := by
      rw [map_mul, map_mul, map_pow, map_pow]
      ring
    _ = _ := by
      rw [hcoef, mul_assoc, ← pow_mul, ← pow_mul, ← pow_add, mul_comm m i,
        mul_comm n j, hd]

theorem Seed.step (h : Seed m n r s P Q f a b)
    {k : ℕ} (ht : 7 * gap m n + 5 < k) (hk : k ≤ 7 * (m * n))
    {U : LaurentPolyY K} (hu : Bound r s k U) (hU : Principal m n P Q U) :
    ∃ V : LaurentPolyY K, Bound r s ((k : ℤ) - 1) V ∧ Principal m n P Q V := by
  by_cases hz : face r s k U = 0
  · exact ⟨U, hu.drop h.hr hz, hU⟩
  have hb := (hU r s 7 _ (by decide) h.bp h.bq h.bj).1
  have hw := h.bp.face_bracket hu
  rw [hb.face_zero (by omega), mul_zero, eq_comm, sub_eq_zero, h.fp] at hw
  have hlink : Linked 7 (k : ℤ) f (face r s k U) :=
    Linked.unpower (m := m) hw h.ha h.hf (by have := h.idx.lower; omega)
  have heq := (Linked.degrees (a := 7) hlink h.hf hz).2
  have hdvd : 7 ∣ k := h.prim.dvd_of_dvd_mul_right (Dvd.intro _ heq)
  obtain ⟨l, rfl⟩ := hdvd
  have hl : Linked 1 l f (face r s (↑(7 * l : ℕ)) U) := by
    have hk' : Linked (7 * 1) (7 * (l : ℤ)) f (face r s (↑(7 * l : ℕ)) U) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_one] using hlink
    exact hk'.cancel (by decide)
  obtain ⟨c, -, hc⟩ := hl.integral h.hf hz
  obtain ⟨i, j, hij, hh⟩ := h.idx.represent (k := l) (by omega) (by omega)
  obtain ⟨t, hb', he⟩ := h.canceller hij c
  refine ⟨_, (hu.sub hb').drop h.hr ?_, hU.cancel h.idx t hh⟩
  rw [face_sub, he, hc, sub_self]

theorem Seed.auxiliary (h : Seed m n r s P Q f a b) :
    ∃ U : LaurentPolyY K, Bound r s (7 * (gap m n : ℤ) + 5) U ∧ Principal m n P Q U := by
  suffices aux : ∀ k : ℕ, k ≤ 7 * (m * n) → ∀ V : LaurentPolyY K,
      Bound r s k V → Principal m n P Q V →
      ∃ U : LaurentPolyY K, Bound r s (7 * (gap m n : ℤ) + 5) U ∧ Principal m n P Q U by
    apply aux _ le_rfl (Q ^ m) _ (principal_start h.idx P Q)
    convert h.bq.pow m using 1
    push_cast
    ring
  intro k
  induction k with
  | zero =>
    intro _ V hv hV
    exact ⟨V, hv.weaken (by omega), hV⟩
  | succ k ih =>
    intro hk V hv hV
    by_cases ht : 7 * gap m n + 5 < k + 1
    · obtain ⟨W, hw, hW⟩ := h.step ht hk hv hV
      exact ih (by omega) W (hw.weaken (by omega)) hW
    exact ⟨V, hv.weaken (by omega), hV⟩

end
end TruthMines.JacobianF11
