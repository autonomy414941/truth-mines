module

public import TruthMines.Results.JacobianDegreeColumn.Positive


/-!
# The outgoing edge at a pure axis vertex
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDegreeColumn

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11

noncomputable section

variable {K : Type*} [Field K]

variable {r s d : ℤ} {m n : ℕ} {P Q : LaurentPolyY K} {B : Polynomial K}
variable {b g : ℕ}

/-- A point lower than the tip has positive first exponent, and becomes
a term of positive second degree after interchanging variables. -/
private theorem axis_term (hr : 0 < r) (hs : 0 < s)
    (h : Below r s (m*(s*b)) (m*b) P) :
    r ≤ m*(s*b) ∧ 0 < (face s r (m*(s*b)) (flip P)).natDegree := by
  obtain ⟨⟨i,j⟩,hp,hl,hw⟩ := h
  change j < m*b at hl
  change r*i+s*j = m*(s*b) at hw
  have hi : 0 < i := by
    by_contra! hz
    have hh := mul_lt_mul_of_pos_left (Int.ofNat_lt.mpr hl) hs
    rw [Nat.cast_mul] at hh
    linarith [mul_nonpos_of_nonneg_of_nonpos hr.le hz]
  constructor
  · have ht := mul_le_mul_of_nonneg_left (show 1 ≤ i by omega) hr.le
    linarith [mul_nonneg hs.le (show 0 ≤ (j : ℤ) by omega)]
  lift i to ℕ using hi.le
  have hc : (face s r (m*(s*b)) (flip P)).coeff i ≠ 0 := by
    rw [coeff_face hs.ne' ((add_comm _ _).trans hw),coeff_flip]
    exact Finsupp.mem_support_iff.mp hp
  exact lt_of_lt_of_le (by omega) (Polynomial.le_natDegree_of_ne_zero hc)

theorem Edge.axis_gap (h : Edge r s (s*b) b m n P Q) (hb : 0 < b) (hs : 0 < s) :
    r+s < ((m : ℤ)+n)*(s*b) := by
  have hm := h.pair.idx.lower
  have hn := h.pair.idx.second
  have hs' : s ≤ s*b := by
    have ht := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ b by omega) hs.le
    simpa using ht
  rcases h.low with hh|hh
  · have hr := (axis_term h.hr hs hh).1
    linarith [mul_le_mul_of_nonneg_right (show (2 : ℤ) ≤ n by omega) (hs.le.trans hs')]
  have hr := (axis_term h.hr hs hh).1
  linarith [mul_le_mul_of_nonneg_right (show (2 : ℤ) ≤ m by omega) (hs.le.trans hs')]

variable [CharZero K] [IsAlgClosed K]

/-- At numerator one swap the two coordinates, obtaining basic weight b.
The nonempty part below the old tip rules out a constant basic form. -/
theorem Axis.swap_step {r₀ s₀ : ℤ} (h : Axis g r₀ s₀ b m n P Q)
    (f : Edge r 1 (1*b) b m n P Q) :
    ∃ k : ℕ, ∃ U V : LaurentPolyY K, r*k = b ∧ Axis g 1 r k m n U V := by
  have hb : 0 < (b : ℤ) := by exact_mod_cast h.height
  have hgap := f.axis_gap h.height (by decide)
  have bp := f.v.bp.flip_bound
  have bq := f.v.bq.flip_bound
  have hp : Tip (↑(m*b : ℕ) : ℤ) 0 (flip P) := by
    rw [Tip,coeff_flip]
    simpa only [Tip,mul_zero,Nat.cast_zero] using h.vertex.p.tip
  have hq : Tip (↑(n*b : ℕ) : ℤ) 0 (flip Q) := by
    rw [Tip,coeff_flip]
    simpa only [Tip,mul_zero,Nat.cast_zero] using h.vertex.q.tip
  rw [one_mul] at bp bq
  have hg : 1+r < ((m : ℤ)+n)*b := by linarith
  obtain ⟨B,w⟩ := h.poly.flip_pair.pair.chart (by decide : (0 : ℤ) < 1)
    (Int.gcd_one_left r) (by have := f.hr; omega) hb bp bq
    (hp.face_ne (by decide) (by simp)) (hq.face_ne (by decide) (by simp)) hg
  apply h.poly.flip_pair.positive_axis w h.avoid f.hr (by exact_mod_cast h.small)
  intro he
  exfalso
  rcases f.low with hl|hl
  · have hd := (axis_term f.hr (by decide) hl).2
    rw [one_mul,w.fp.degree,he,mul_zero] at hd
    exact lt_irrefl _ hd
  have hd := (axis_term f.hr (by decide) hl).2
  rw [one_mul,w.fq.degree,he,mul_zero] at hd
  exact lt_irrefl _ hd

end
end TruthMines.JacobianDegreeColumn
