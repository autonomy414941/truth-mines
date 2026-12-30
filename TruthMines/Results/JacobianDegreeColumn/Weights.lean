module

public import TruthMines.Results.JacobianDegreeColumn.Spacing
public import TruthMines.Results.JacobianDegreeColumn.Vertex


/-!
# Weights imposed by the constant bracket
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDegreeColumn

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11

noncomputable section

variable {K : Type*} [Field K]

variable {r s d : ℤ} {m n : ℕ} {P Q : LaurentPolyY K} {B : Polynomial K}
variable {j b : ℕ}

/-- At the limiting weight one of the two faces meets the horizontal axis. -/
theorem Edge.limit (h : Edge r s d b m n P Q) :
    r+s ≤ ((m : ℤ)+n)*d ∧
    (((m : ℤ)+n)*d = r+s → r ∣ (m : ℤ)*d ∨ r ∣ (n : ℤ)*d) := by
  obtain ⟨p,hp,q,hq,hx,hy⟩ := h.pair.origin
  have hp' := h.v.bp p hp
  have hq' := h.v.bq q hq
  have hw : weight r s p + weight r s q = r+s := by
    unfold weight
    rw [add_add_add_comm, ← mul_add, ← mul_add, hx, ← Nat.cast_add, hy]
    simp
  refine ⟨by linarith, ?_⟩
  intro hterm
  rcases show p.2 = 0 ∨ q.2 = 0 by omega with hz|hz
  · have he : weight r s p = (m : ℤ)*d := by linarith
    rw [weight,hz,Nat.cast_zero,mul_zero,add_zero] at he
    exact .inl ⟨_,he.symm⟩
  have he : weight r s q = (n : ℤ)*d := by linarith
  rw [weight,hz,Nat.cast_zero,mul_zero,add_zero] at he
  exact .inr ⟨_,he.symm⟩

theorem Edge.positive (h : Edge r s d b m n P Q)
    (hj : 0 < j) (hb : 0 < b) (hd : d+r*j = (r+s)*b) :
    0 < d ∧ 0 < r+s := by
  have hw := h.limit.1
  have hj' : 0 < r*(j : ℤ) := mul_pos h.hr (by omega)
  have hm : 1 < ((m : ℤ)+n)*b := by
    have hx : (1 : ℤ) < m+n := by have := h.pair.idx.lower; omega
    have hmul := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ b by omega)
      (show (0 : ℤ) ≤ m+n by omega)
    rw [mul_one] at hmul
    exact hx.trans_le hmul
  have hd' : 0 < d := by
    by_contra! hz
    linarith [mul_le_mul_of_nonneg_right hw (show (0 : ℤ) ≤ b by omega),
      mul_le_mul_of_nonpos_right hm.le hz]
  refine ⟨hd', ?_⟩
  by_contra! hz
  linarith [mul_nonpos_of_nonpos_of_nonneg hz (show (0 : ℤ) ≤ b by omega)]

theorem Below.low (h : Below r s (m*d) (m*b) P)
    (hr : 0 < r) (fp : Power r s d m P B) (hb : B ≠ 0) :
    B.rootMultiplicity 0 < b := by
  obtain ⟨p,hp,hl,hw⟩ := h
  have hc : (face r s (m*d) P).coeff p.2 ≠ 0 := by
    rw [coeff_face hr.ne' (show r*p.1+s*p.2 = m*d from hw)]
    exact Finsupp.mem_support_iff.mp hp
  have lt := lt_of_le_of_lt (Polynomial.natTrailingDegree_le_of_ne_zero hc) hl
  rw [fp.low hb] at lt
  exact Nat.lt_of_mul_lt_mul_left lt

/-- Both components expose the same height, and at least one has a term lower down. -/
theorem Edge.chart [CharZero K] (h : Edge r s d b m n P Q)
    (hd : 0 < d) (he : 0 < r+s) (hgap : r+s < ((m : ℤ)+n)*d) :
    ∃ B, Chart r s d m n P Q B ∧ B.natDegree = b ∧ B.rootMultiplicity 0 < b := by
  obtain ⟨B,w⟩ := h.pair.chart h.hr h.hg he hd h.v.bp h.v.bq h.v.hp h.v.hq hgap
  have hm : 0 < m := by have := h.pair.idx.lower; omega
  refine ⟨B,w,Nat.eq_of_mul_eq_mul_left hm (w.fp.degree.symm.trans h.v.dp),?_⟩
  rcases h.low with hl|hl
  · exact hl.low h.hr w.fp w.hb
  exact hl.low h.hr w.fq w.hb

end
end TruthMines.JacobianDegreeColumn
