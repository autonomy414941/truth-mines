module

public import TruthMines.Results.JacobianDoubleGap.Strict

/-!
# The next strict face and the decreasing recursion parameter
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDoubleGap

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive

noncomputable section

variable {K : Type*} [Field K]

variable {m b k n : ℕ} {r s u v d D i w j : ℤ}
variable {P Q H V F G R T Y Z : LaurentPolyY K}
variable {B I J : Polynomial K} {z : K} {x y : RatY K}

variable [CharZero K] [IsAlgClosed K]

theorem Entry.strict (h : Entry m b u v D i P Q)
    (w : Edge r s d b m (2*m+1) P Q) (he : r*i+s*b = d) (hd : 0 < d)
    (hj : r+s < ((m:ℤ)+(↑(2*m+1 : ℕ):ℤ))*d) :
    ∃ B, Strict m b r s d P Q B ∧ B.rootMultiplicity 0 < b := by
  have hm : 0 < m := by have := h.hm; omega
  have aux : ∃ B, Power r s d m P B ∧ Power r s d (2*m+1) Q B ∧ B ≠ 0 ∧
      (0 < r+s → Chart r s d m (2*m+1) P Q B) := by
    by_cases hx : 0 < r+s
    · obtain ⟨B,t,-⟩ := w.chart hd hx hj
      exact ⟨B,t.fp,t.fq,t.hb,fun _ => t⟩
    obtain ⟨a,_,ha⟩ := w.pair.unit
    have hw : Bound r s 0 (laurentBracket P Q) := ha.symm ▸ bound_C _ _ _
    obtain ⟨B,hb,hp,hq⟩ := w.pair.idx.common hd.ne' w.v.hp w.v.hq
      (w.v.bp.commutes w.v.bq hw (by linarith))
    exact ⟨B,hp,hq,hb,fun h => (hx h).elim⟩
  obtain ⟨B,fp,fq,hb,hw⟩ := aux
  have e : B.natDegree = b := Nat.eq_of_mul_eq_mul_left hm (fp.degree.symm.trans w.v.dp)
  have hl : B.rootMultiplicity 0 < b := by
    rcases w.low with t|t
    · exact t.low w.hr fp hb
    exact t.low w.hr fq hb
  obtain ⟨z,hz,hr⟩ := other_root hb (hl.trans_eq e.symm)
  have ht : 0 < B.rootMultiplicity z := (Polynomial.rootMultiplicity_pos hb).mpr hr
  have hx : r ≤ b := by
    have hc := face_cost w.hr w.hg fp hm hb hz
    rw [e] at hc
    linarith [mul_le_mul_of_nonneg_left (show 1 ≤ (B.rootMultiplicity z:ℤ) by omega) w.hr.le]
  refine ⟨B,⟨w.pair,h.hm,w.hr,w.hg,hd,w.v.bp,?_,fp,fq,hb,e,h.pos,hx,?_,?_,hw⟩,hl⟩
  · rw [show 2*((m:ℤ)*d)+d=↑(2*m+1:ℕ)*d by push_cast;ring]
    exact w.v.bq
  · linarith only [he,mul_le_mul_of_nonneg_left h.budget w.hr.le]
  intro l hl hh
  apply h.cop l hl
  apply le_of_mul_le_mul_left _ w.hr
  linarith

omit [IsAlgClosed K] in
theorem Entry.smaller (h : Entry m b u v D i P Q)
    (g : Strict m b r s d P Q B) (hs : u*s < v*r) (he : r*i+s*b=d)
    (hl : B.rootMultiplicity 0 < b) (hz : B.rootMultiplicity z = k) :
    Prod.Lex (· < ·) (· < ·) (k,d.toNat) (b,D.toNat) := by
  have hk : k ≤ b := by rw [← hz,← g.deg]; exact mult_le g.hb z
  rcases hk.eq_or_lt with hx|hx
  · rw [hx] at hz ⊢
    have hn : z ≠ 0 := by rintro rfl;omega
    have hc := g.cost hn
    rw [hz] at hc
    have hr : r ≤ 1 := le_of_mul_le_mul_right (by rw [one_mul];exact hc)
      (show (0:ℤ) < b by exact_mod_cast h.pos)
    have hw : u*d < r*D := by
      apply sub_pos.mp
      rw [h.angle he]
      exact mul_pos (sub_pos.mpr (by rwa [mul_comm r])) (by exact_mod_cast h.pos)
    have hh := mul_le_mul_of_nonneg_right (show 1 ≤ u by have := h.hu;omega) g.hd.le
    rw [show r=1 by have := g.hr;omega] at hw
    exact .right _ (by have := g.hd;omega)
  exact .left _ _ hx

end
end TruthMines.JacobianDoubleGap
