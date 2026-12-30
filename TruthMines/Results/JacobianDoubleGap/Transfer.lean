module

public import TruthMines.Results.JacobianDoubleGap.FirstError
public import TruthMines.Results.JacobianDoubleGap.Cuts

/-!
# Transport from the local polynomial to both fixed polynomial parts
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDoubleGap

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive

noncomputable section

variable {K : Type*} [Field K]

variable {m : ℕ} {r s u v d D L a b k w o : ℤ}
variable {P Q F G Z H S R A B E : LaurentPolyY K} {I J : Polynomial K}
variable {t z i j l n e f : ℤ} {T Y U V : LaurentPolyY K} {x y : RatY K}

variable [CharZero K]

theorem AtPole.match_second (h : AtPole m r s u v d D L i a b l I J P Q T F x)
    (g : LocalJet m r s u v d D L a l (m*d+d) I J P Q T F Z)
    (hw : Witness u v (2*thirdLimit u v b) l (F-H*T)) :
    Bound r s (-(m*d)) (H-Z) ∧ Bound u v (thirdLimit u v b) (F-H*T) := by
  have he : F-H*T=(F-Z*T)+(Z-H)*T := by ring
  have hh : Above r s u v (-(m*d)+a) (thirdLimit u v b) (F-Z*T) := by
    intro p hp hh
    exact (h.second_error g _ hp (by omega)).trans h.delta_limit
  obtain ⟨hb,ho⟩ := compare_local h.hr h.hu h.hs (h.cuts_second h.pt) h.pt he hh hw
  rw [← neg_sub] at hb
  exact ⟨by simpa using limit_neg hb,ho⟩

theorem AtPole.match_first (h : AtPole m r s u v d D L i a b l I J P Q T F x)
    (g : LocalJet m r s u v d D L a l (m*d+d) I J P Q T F Z)
    (ht : Pivot r s u v (m*d-s) (m*D-v) (m-1) (pderivY P))
    (hv : Witness u v (2*(m*D-v)) (m-1) (defect P Q V))
    (hh : Bound r s (-(m*d)) (H-Z)) :
    Bound u v (m*D-v) (defect P Q V) ∧ Bound r s 0 (lower I P V H) := by
  let Y := P*Z-subAt Z I
  have he : defect P Q V=defect P Q Y+(Y-V)*pderivY P := by unfold defect;ring
  have ha : Above r s u v (0+(m*d-s)) (m*D-v) (defect P Q Y) := by
    intro p hp hh
    exact (h.first_error g _ hp (by omega)).trans (by have := h.room;have := h.pos;omega)
  obtain ⟨hb,ho⟩ := compare_local h.hr h.hu h.hs (h.cuts_first ht) ht he ha hv
  refine ⟨ho,?_⟩
  rw [lower,subAt_val _ h.hi.le]
  apply work_transfer h.hp g.hz h.hd.le _ hh
  rw [work,← subAt_val _ h.hi.le,show V-P*Z+subAt Z I = -(Y-V) by dsimp [Y];ring]
  exact limit_neg hb

theorem AtPole.match_faces (h : AtPole m r s u v d D L i a b l I J P Q T F x)
    (g : LocalJet m r s u v d D L a l (m*d+d) I J P Q T F Z)
    (hh : Bound r s (-(m*d)) (H-Z)) :
    Bound r s d H ∧ (∃ c, c≠0 ∧ face r s d H=Polynomial.C c*Polynomial.X) ∧
      (∃ t, t≠0 ∧ face r s (m*d) (diff I P H)=Polynomial.C t) := by
  have hlt : -(m*d)<d := by
    have := mul_nonneg (Int.natCast_nonneg m) h.hd.le
    have := h.hd
    omega
  have hb : Bound r s d H := by simpa using g.hz.add (hh.weaken hlt.le)
  have he : face r s d H=face r s d Z :=
    face_add_of_lower (by rw [add_sub_cancel] : H=Z+(H-Z)) hh hlt
  refine ⟨hb,by rw [he];exact g.fz,?_⟩
  obtain ⟨t,ht,ft⟩ := g.fa
  refine ⟨t,ht,?_⟩
  rw [diff,face_sub,subAt_val _ h.degree.le,val_top hb h.hd,he]
  rw [diff,face_sub,subAt_val _ h.degree.le,val_top g.hz h.hd] at ft
  exact ft

end
end TruthMines.JacobianDoubleGap
