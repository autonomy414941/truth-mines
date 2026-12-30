module

public import TruthMines.Results.JacobianF11.Strip


/-!
# Clearing the opposite edge

We pass successively from (2,1) to (1,0), (1,-1), (1,-2), (1,-3).
The last support bound is exactly polynomiality for the second inversion.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianF11

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY

noncomputable section

variable {K : Type*} [Field K]

variable [CharZero K] {m n : ℕ} {P Q : LaurentPolyY K} {r s k r₀ s₀ : ℤ}

theorem Strip.single (h : Strip m n P Q) (hr : 0 < r) (hs : 2 * s < r)
    (hl : -3 * r < s)
    (bp : Bound r s (m * (r * 3 + s * 1)) P)
    (bq : Bound r s (n * (r * 3 + s * 1)) Q) :
    Single r s (r * 3 + s * 1) 1 m n P Q := by
  have v : Visible r s (r * 3 + s * 1) 1 m n P Q := by
    apply visible_right hr (I := 3) (by push_cast; ring) (r₀ := 2) (s₀ := 1)
      (by omega) _ bp bq
    · simpa using h.p.tip
    · simpa using h.q.tip
    apply h.p.bound.weaken
    push_cast; exact le_of_eq (by ring)
  have hj : Bound r s r (laurentBracket P Q) := by
    intro p hp
    have h₁ := h.bj p hp
    unfold weight at h₁ ⊢
    linarith [mul_le_mul_of_nonneg_left h₁ hr.le,
      mul_le_mul_of_nonneg_right hs.le (Int.natCast_nonneg p.2)]
  have hd : 0 < r * 3 + s * 1 := by omega
  have hm : 1 ≤ (m : ℤ) + n := by have := h.idx.lower; omega
  exact v.linear h.idx hd hj (by linarith [mul_le_mul_of_nonneg_right hm hd.le])

theorem Strip.advance_to (h : Strip m n P Q)
    (p : Corner r₀ s₀ (↑(m*3 : ℕ)) m P) (q : Corner r₀ s₀ (↑(n*3 : ℕ)) n Q)
    (hr : 0 < r₀) (hs : 2 * s₀ ≤ r₀) (hk : 0 ≤ k) (hk' : k ≤ 3)
    (hl : (-k)*r₀ < s₀) (hu : s₀ ≤ (-k+1)*r₀) :
    Bound 1 (-k) (m * (1 * 3 + (-k) * 1)) P ∧
    Bound 1 (-k) (n * (1 * 3 + (-k) * 1)) Q := by
  have e := advance (r₁ := 1) (s₁ := -k) (I := 3) (J := 1) (P := P) (Q := Q)
    (m := m) (n := n) (r₀ := r₀) (s₀ := s₀) (by simpa using p) (by simpa using q)
    (by have := h.idx.lower; omega) (by
      intro u v hx hy r s er es hp hq
      have hr' : 0 < r := by rw [er]; exact add_pos (mul_pos hx hr) (by omega)
      have hs' : 2 * s < r := by
        rw [er, es]
        linarith [mul_le_mul_of_nonneg_left hs hx.le, mul_nonneg hy.le hk]
      have hl' : (-k)*r < s := by
        rw [er, es]
        linarith [mul_lt_mul_of_pos_left hl hx]
      have hu' : s < (-k+1)*r := by
        rw [er, es]
        linarith [mul_le_mul_of_nonneg_left hu hx.le]
      have hh : -3*r < s := by linarith [mul_le_mul_of_nonneg_right hk' hr'.le]
      refine ⟨hr'.ne', no_integer_between hr' hl' hu', ?_⟩
      simpa only [Nat.cast_ofNat, Nat.cast_one] using
        h.single hr' hs' hh (by simpa using hp) (by simpa using hq))
  simpa only [Nat.cast_ofNat, Nat.cast_one] using e

theorem Strip.cut (h : Strip m n P Q)
    (p : Corner r₀ s₀ (↑(m*3 : ℕ)) m P) (q : Corner r₀ s₀ (↑(n*3 : ℕ)) n Q)
    (hr : 0 < r₀) (hs : 2 * s₀ ≤ r₀) (hk : 0 ≤ k) (hk' : k ≤ 2)
    (hl : (-k)*r₀ < s₀) (hu : s₀ ≤ (-k+1)*r₀) :
    ∃ t : K, Strip m n (shearAut k t P) (shearAut k t Q) ∧
      Corner 1 (-k) (↑(m*3 : ℕ)) m (shearAut k t P) ∧
      Corner 1 (-k) (↑(n*3 : ℕ)) n (shearAut k t Q) := by
  obtain ⟨bp, bq⟩ := h.advance_to p q hr hs hk (by omega) hl hu
  have v : Single 1 (-k) (1 * 3 + (-k) * (↑(1 : ℕ) : ℤ)) 1 m n P Q := by
    simpa only [Nat.cast_one] using
      h.single (r := 1) (s := -k) (by decide) (by omega) (by omega) bp bq
  obtain ⟨t, cp, cq⟩ := v.cut (k := k) (I := 3) (by decide) (by ring)
    (by simpa using bp) (by simpa using bq)
  exact ⟨t, h.shear hk hk' t, by simpa using cp, by simpa using cq⟩

/-- The three lower translations with coefficients in the base field. -/
def shifted (u v w : K) (P : LaurentPolyY K) :=
  shearAut 2 w (shearAut 1 v (shearAut 0 u P))

theorem Strip.clear (h : Strip m n P Q) :
    ∃ u v w : K, Strip m n (shifted u v w P) (shifted u v w Q) ∧
      Bound 1 (-3) 0 (shifted u v w P) ∧ Bound 1 (-3) 0 (shifted u v w Q) := by
  obtain ⟨u, h₀, p₀, q₀⟩ := h.cut (k := 0) h.p h.q
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨v, h₁, p₁, q₁⟩ := h₀.cut (k := 1) p₀ q₀
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨w, h₂, p₂, q₂⟩ := h₁.cut (k := 2) p₁ q₁
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hh := h₂.advance_to (k := 3) p₂ q₂
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨u,v,w,h₂,by norm_num [shifted] at hh ⊢; exact hh⟩

end
end TruthMines.JacobianF11
