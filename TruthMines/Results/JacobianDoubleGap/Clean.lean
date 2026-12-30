module

public import TruthMines.Results.JacobianDoubleGap.Flux
public import TruthMines.Results.JacobianConsecutive.Peak

/-!
# Cleaning a layer by the transverse bracket
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDoubleGap

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive

noncomputable section

variable {K : Type*} [Field K]

variable {m : ℕ} {r s u v d D L a b k w o : ℤ}
variable {P Q F G Z H S R A B E : LaurentPolyY K} {I J : Polynomial K}

/-- No term of this layer lies beyond the incoming cutoff. -/
def Inside (r s u v w o : ℤ) (F : LaurentPolyY K) : Prop :=
  ∀ p ∈ F.coeff.support, weight r s p = w → weight u v p ≤ o

theorem clean_flux [CharZero K] (h : Terminal m r s u v d D L)
    (hh : Bound r s d H) {b : K} (hb : b≠0)
    (fh : face r s d H = Polynomial.C b * Polynomial.X)
    (ha : m*d-d < a) (he : Bound r s a E) (hc : Cap r s a (m-2) E)
    (hg : Bound r s (a+d-(r+s)-1) G)
    (ht : Bound u v 0 (G+laurentBracket E H)) :
    Inside r s u v a (3*L) E := by
  rintro ⟨i,j⟩ hi hw
  have hj : (j:ℤ) ≤ m-2 := hc _ hi hw
  have hlt : d*j < a := by
    linarith [h.hd,mul_le_mul_of_nonneg_left hj h.hd.le]
  have hf := he.face_bracket hh
  rw [fh,Polynomial.derivative_C_mul,Polynomial.derivative_X,mul_one] at hf
  have hn : (face r s (a+d-(r+s)) (G+laurentBracket E H)).coeff j ≠ 0 := by
    rw [face_add,hg.face_zero (by omega),zero_add]
    intro hz
    have hx := congrArg (fun B : Polynomial K => B.coeff j) hf
    have hx' : Polynomial.C (a:K) * face r s a E * Polynomial.C b -
        Polynomial.C (d:K) * (face r s a E).derivative * (Polynomial.C b * Polynomial.X) =
        Polynomial.C b * (Polynomial.C (a:K) * face r s a E -
          Polynomial.C (d:K) * ((face r s a E).derivative * Polynomial.X)) := by ring
    rw [Polynomial.coeff_C_mul,hz,mul_zero,hx',Polynomial.coeff_C_mul,Polynomial.coeff_sub,
      Polynomial.coeff_C_mul,Polynomial.coeff_C_mul,coeff_top_dy,coeff_face h.hr.ne' hw,
      ← mul_assoc (d:K),← sub_mul] at hx
    have hl : (a:K)-(d:K)*j ≠ 0 := by exact_mod_cast (sub_pos.mpr hlt).ne'
    exact mul_ne_zero hb (mul_ne_zero hl (Finsupp.mem_support_iff.mp hi)) hx.symm
  obtain ⟨l,hl,hw'⟩ := point_of_face_coeff hn
  have hl' : u*l+v*j ≤ 0 := ht _ hl
  change r*i+s*j=a at hw
  have heq : r*(u*l+v*j) = r*(u*i+v*j-3*L) := by
    linear_combination u*hw' - u*hw - u*h.sum + 3*h.scale
  have := mul_left_cancel₀ h.hr.ne' heq
  change u*i+v*j ≤ _
  omega

theorem Control.clean [CharZero K] (h : Control m r s u v d D L P H S B E)
    (ha : m*d-d < a) (he : Bound r s a E) (hc : Cap r s a (m-2) E) :
    Inside r s u v a (3*L) E := by
  obtain ⟨b,hb,fh⟩ := h.fh
  have hs := h.less ha.le he (fun _ => hc)
  refine clean_flux h.toTerminal h.hh hb fh ha he hc ?_ h.flux
  exact (times_bound (h.hp.bracket hs) 3).weaken (by omega)

theorem Inside.pull (h : Terminal m r s u v d D L)
    (hf : Inside r s u v (w+a) (3*L) F)
    {c : K} (hc : c ≠ 0)
    (he : face r s (w+a) F = Polynomial.C c * face r s a R)
    (hx : r*(3*L-o)=u*w) : Inside r s u v a o R := by
  rintro ⟨i,j⟩ hi hw
  have hn : (face r s (w+a) F).coeff j ≠ 0 := by
    rw [he,Polynomial.coeff_C_mul,coeff_face h.hr.ne' hw]
    exact mul_ne_zero hc (Finsupp.mem_support_iff.mp hi)
  obtain ⟨l,hl,hw'⟩ := point_of_face_coeff hn
  have hl' : u*l+v*j ≤ 3*L := hf _ hl hw'
  change r*i+s*j=a at hw
  have heq : r*(u*l+v*j) = r*(u*i+v*j+(3*L-o)) := by
    linear_combination u*hw' - u*hw - hx
  have := mul_left_cancel₀ h.hr.ne' heq
  change u*i+v*j ≤ _
  omega

theorem cap_transfer (hr : r≠0)
    (hf : Cap r s w k F) {c : K}
    (he : face r s a R = Polynomial.C c * face r s w F) :
    Cap r s a k R := by
  rintro ⟨i,j⟩ hi hw
  have hn : (face r s w F).coeff j ≠ 0 := by
    intro hz
    exact Finsupp.mem_support_iff.mp hi
      (by rw [← coeff_face hr hw,he,Polynomial.coeff_C_mul,hz,mul_zero])
  obtain ⟨l,hl,hw'⟩ := point_of_face_coeff hn
  exact hf (l,j) hl hw'


theorem split_at (h : Bound r s w F) (ha : Above r s u v a o F) :
    ∃ G R, F=G+R ∧ Bound r s w G ∧ Bound u v o G ∧ Bound r s a R := by
  simpa only [sub_sub_cancel] using split_limits (k:=w-a) (o:=o) (u:=u) (v:=v) h
    (by rw [sub_sub_cancel];exact ha)

theorem split_bad (h : Bound r s w F) (ho : Bound u v b F)
    (hb : o ≤ b) (hn : ¬ Above r s u v k o F) :
    ∃ a G R, k < a ∧ a ≤ w ∧ F=G+R ∧ Bound r s w G ∧ Bound u v o G ∧
      Bound r s a R ∧ Bound u v b R ∧ ¬ Inside r s u v a o R := by
  unfold Above at hn
  push Not at hn
  obtain ⟨p,hp,hk,hp'⟩ := hn
  obtain ⟨q,hq,hq',he⟩ := high_peak (u:=r) (v:=s) (show ¬Bound u v o F from
    fun hx => hp'.not_ge (hx p hp))
  have ha : Above r s u v (weight r s q) o F := by
    intro z hz h'
    by_contra! h''
    exact h'.not_ge (he _ hz h'').1
  obtain ⟨G,R,eq,hg,hg',hr⟩ := split_at h ha
  refine ⟨_,G,R,hk.trans_le (he _ hp hp').1,h q hq,eq,hg,hg',hr,?_,?_⟩
  · rw [show R=F-G by rw [eq];ring]
    exact ho.sub (hg'.weaken hb)
  have hqr : q ∈ R.coeff.support := by
    have hz := coeff_absent hg' (show o < u*q.1+v*q.2 from hq')
    change G.coeff q = 0 at hz
    rw [Finsupp.mem_support_iff,eq,coeff_add,hz,zero_add] at hq
    exact Finsupp.mem_support_iff.mpr hq
  exact fun bad => hq'.not_ge (bad _ hqr rfl)

theorem lead_three {t : K}
    (hg : Bound r s w G) (fg : face r s w G = Polynomial.C t)
    (hf : Bound r s a F) (hr : Bound r s (w+a-1) R)
    (he : E=3*(G*F)+R) :
    Bound r s (w+a) E ∧
      face r s (w+a) E = Polynomial.C (3*t) * face r s a F := by
  rw [he]
  constructor
  · exact (times_bound (hg.mul hf) 3).add (hr.weaken (by omega))
  rw [face_add,hr.face_zero (by omega),add_zero,num_eq,(hg.mul hf).face_scale,
    hg.face_mul hf,fg,map_mul,mul_assoc]

theorem Control.rule [CharZero K] (h : Control m r s u v d D L P H S B E)
    {t : K} (ht : t ≠ 0) (hg : Bound r s w G) (fg : face r s w G = Polynomial.C t)
    (hf : Bound r s a F) (hc : Cap r s a (m-2) F)
    (hr : Bound r s (w+a-1) R) (he : E=3*(G*F)+R)
    (ha : m*d-d < w+a) (hx : r*(3*L-o)=u*w) :
    Inside r s u v a o F := by
  obtain ⟨hb,fb⟩ := lead_three hg fg hf hr he
  exact Inside.pull h.toTerminal (h.clean ha hb (cap_transfer h.hr.ne' hc fb))
    (mul_ne_zero (by norm_num) ht) fb hx

end
end TruthMines.JacobianDoubleGap
