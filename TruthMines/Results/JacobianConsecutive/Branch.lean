module

public import TruthMines.Results.JacobianConsecutive.Stage


/-!
# Incoming vertices and the next positive face
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianConsecutive

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn

noncomputable section

variable {K : Type*} [Field K]

/-- Data after a choice of root and before finding the next slope. -/
structure Branch (m b : ℕ) (u v D I : ℤ) (P Q : LaurentPolyY K) : Prop where
  turn : Vertex u v I b m (m+1) P Q
  ht : u*I+v*b = D
  pos : 0 < b
  hd : 0 < D
  budget : (b:ℤ)-I ≤ m-1
  cop : ∀ l : ℕ, 0 < l → (2:ℤ)*l ≤ b-I → m.Coprime l
  unit_tip : b=1 → u+v-D ≤ m-2

variable {m b k : ℕ} {r s u v d D I : ℤ} {P Q H : LaurentPolyY K}
variable {B : Polynomial K} {z : K} {a : ℕ → K}

theorem Branch.hu (h : Branch m b u v D I P Q) : 0 < u := h.turn.hr

theorem Branch.hm (h : Branch m b u v D I P Q) : 2 ≤ m := h.turn.pair.idx.lower

theorem Branch.hp (h : Branch m b u v D I P Q) : Bound u v (m*D) P := by
  simpa only [scaled,h.ht] using h.turn.p.bound

theorem Branch.hq (h : Branch m b u v D I P Q) : Bound u v ((m+1)*D) Q := by
  have hq := h.turn.q.bound
  rw [scaled,h.ht,Nat.cast_succ] at hq
  exact hq

theorem Branch.angle (h : Branch m b u v D I P Q)
    (he : r*I+s*b = d) :
    r*D-u*d = (r*v-u*s)*b := by
  rw [← h.ht,← he]
  ring

theorem Branch.reduced (h : Branch m b u v D I P Q)
    (hs : u*s < v*r) (he : r*I+s*b = d) : u*d < r*D := by
  have hxy : 0 < r*v-u*s := sub_pos.mpr (by rwa [mul_comm r])
  exact sub_pos.mp (by rw [h.angle he]; exact mul_pos hxy (by exact_mod_cast h.pos))

theorem Branch.one (h : Branch m b u v D I P Q) (hb : b=1) :
    (1:ℤ)-I ≤ m-2 := by
  have hw := h.ht
  rw [hb,Nat.cast_one,mul_one] at hw
  by_cases hi : I < 1
  · have hh := mul_le_mul_of_nonneg_right (show 1 ≤ u by have := h.hu; omega)
      (show 0 ≤ 1-I by omega)
    linarith [h.unit_tip hb]
  have := h.hm
  omega

variable [CharZero K] [IsAlgClosed K]

theorem Branch.strict (h : Branch m b u v D I P Q)
    (w : Edge r s d b m (m+1) P Q) (he : r*I+s*b = d) (hd : 0 < d)
    (hj : r+s < ((m:ℤ)+(↑(m+1 : ℕ):ℤ))*d) :
    ∃ B, Stage m b r s d P Q B ∧ B.rootMultiplicity 0 < b := by
  have hm : 0 < m := by have := h.hm; omega
  have aux : ∃ B, Power r s d m P B ∧ Power r s d (m+1) Q B ∧ B ≠ 0 ∧
      (0 < r+s → Chart r s d m (m+1) P Q B) := by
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
  refine ⟨B,⟨w.pair,w.hr,w.hg,hd,w.v.bp,by simpa only [Nat.cast_succ] using w.v.bq,
    fp,fq,hb,e,h.pos,hx,?_,?_,?_,hw⟩,hl⟩
  · linarith [mul_le_mul_of_nonneg_left h.budget w.hr.le]
  · intro l hl hh
    apply h.cop l hl
    apply le_of_mul_le_mul_left _ w.hr
    linarith
  intro ht
  have h₁ := h.one ht
  rw [ht,Nat.cast_one] at he hx
  rw [show r=1 by have := w.hr; omega] at he ⊢
  linarith

end
end TruthMines.JacobianConsecutive
