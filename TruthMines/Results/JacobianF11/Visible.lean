module

public import TruthMines.Results.JacobianF11.ChangeOfWeight
public import TruthMines.Results.JacobianF11.Rigidity
public import TruthMines.Results.JacobianF11.Corner


/-!
# The common basic polynomial at an exposed corner
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianF11

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY

noncomputable section

variable {K : Type*} [Field K]

variable {r s r₀ s₀ d I : ℤ} {J m n : ℕ} {P Q : LaurentPolyY K}

/-- The vertex is present, and both components respect its supporting line.
Only the first component needs an exact degree. -/
structure Visible (r s d : ℤ) (J m n : ℕ) (P Q : LaurentPolyY K) : Prop where
  bp : Bound r s (m * d) P
  bq : Bound r s (n * d) Q
  hp : face r s (m * d) P ≠ 0
  hq : face r s (n * d) Q ≠ 0
  dp : (face r s (m * d) P).natDegree = m * J

theorem visible (hr : r ≠ 0) (h : d = r * I + s * J)
    (hp : Bound r s (m * d) P) (hq : Bound r s (n * d) Q)
    (p : Tip (m * I) (m * J) P) (q : Tip (n * I) (n * J) Q)
    (hs : ∀ i k, (i,k) ∈ P.coeff.support → r * i + s * k = m * d → k ≤ m * J) :
    Visible r s d J m n P Q := by
  have hw (l : ℕ) : r * (l * I) + s * (↑(l * J : ℕ) : ℤ) = l * d := by
    rw [h]
    push_cast; ring
  exact ⟨hp, hq, p.face_ne hr (hw m), q.face_ne hr (hw n), p.degree hr (hw m) hs⟩

theorem visible_right (hr : 0 < r) (h : d = r * I + s * J) (ht : r₀ * s < s₀ * r)
    (hb : Bound r₀ s₀ (m * (r₀ * I + s₀ * J)) P)
    (hp : Bound r s (m * d) P) (hq : Bound r s (n * d) Q)
    (p : Tip (m * I) (m * J) P) (q : Tip (n * I) (n * J) Q) :
    Visible r s d J m n P Q := by
  apply visible hr.ne' h hp hq p q
  intro i k hi hk
  have h₁ : r₀ * i + s₀ * k ≤ m * (r₀ * I + s₀ * J) := hb _ hi
  rw [h] at hk
  apply Int.ofNat_le.mp
  push_cast
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ht)
  linarith [mul_le_mul_of_nonneg_left h₁ hr.le, congrArg (fun z => r₀ * z) hk]

variable [CharZero K]

theorem Visible.basic (v : Visible r s d J m n P Q) (idx : Indices m n) (hd : 0 < d)
    {j : ℤ} (hb : Bound r s j (laurentBracket P Q))
    (hgap : j + r + s < ((m : ℤ) + n) * d) :
    ∃ (B : Polynomial K) (c : K), B.natDegree = J ∧ B ≠ 0 ∧ c ≠ 0 ∧
      face r s (m * d) P = Polynomial.C c * B ^ m ∧
      face r s (n * d) Q = Polynomial.C (c ^ 3) * B ^ n := by
  obtain ⟨B, c, hc, hB, fp, fq⟩ :=
    idx.common hd.ne' v.hp v.hq (v.bp.commutes v.bq hb (by linarith))
  have hh := v.dp
  rw [fp, Polynomial.natDegree_C_mul hc, Polynomial.natDegree_pow] at hh
  exact ⟨B, c, Nat.eq_of_mul_eq_mul_left (by have := idx.lower; omega) hh, hB, hc, fp, fq⟩

omit [CharZero K] in
theorem single_of_basic {B : Polynomial K} {a b t : K}
    (ha : a ≠ 0) (hb : b ≠ 0)
    (fp : face r s (m * d) P = Polynomial.C a * B ^ m)
    (fq : face r s (n * d) Q = Polynomial.C (a ^ 3) * B ^ n)
    (he : B = Polynomial.C b * (Polynomial.X - Polynomial.C t) ^ J) :
    Single r s d J m n P Q := by
  refine ⟨t, a * b ^ m, a ^ 3 * b ^ n, mul_ne_zero ha (pow_ne_zero _ hb),
    mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb), ?_, ?_⟩
  · rw [fp, he, mul_pow, ← pow_mul, mul_comm J m, map_mul, map_pow, mul_assoc]
  rw [fq, he, mul_pow, ← pow_mul, mul_comm J n, map_mul, map_pow, map_pow, mul_assoc]

theorem Visible.linear (v : Visible r s d 1 m n P Q) (idx : Indices m n) (hd : 0 < d)
    {j : ℤ} (hb : Bound r s j (laurentBracket P Q))
    (hgap : j + r + s < ((m : ℤ) + n) * d) : Single r s d 1 m n P Q := by
  obtain ⟨B, c, he, -, hc, fp, fq⟩ := v.basic idx hd hb hgap
  obtain ⟨b, t, hb', hh⟩ := linear_shape he
  exact single_of_basic hc hb' fp fq (J := 1) (by rw [pow_one]; exact hh)

end
end TruthMines.JacobianF11
