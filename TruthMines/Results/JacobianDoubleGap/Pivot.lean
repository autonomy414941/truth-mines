module

public import TruthMines.Results.JacobianDoubleGap.Clean

/-!
# A common supporting point and cancellation in truncated products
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

/-- A polynomial attaining both bounds at the same exponent pair.
The transverse exponent of this pair is recorded explicitly. -/
structure Pivot (r s u v w o j : ℤ) (F : LaurentPolyY K) : Prop where
  lim : Bound r s w F
  prev : Bound u v o F
  hit : ∃ p ∈ F.coeff.support, weight r s p=w ∧ weight u v p=o ∧ (p.2:ℤ)=j

theorem Pivot.eq (h : Pivot r s u v w o j F) :
    r*o-u*w=(r*v-u*s)*j := by
  obtain ⟨p,_,rfl,rfl,rfl⟩ := h.hit
  exact weights r s u v p

theorem Pivot.sharp (h : Pivot r s u v w o j F) (hr : r≠0) : Sharp r s w F := by
  obtain ⟨⟨i,l⟩,hi,hw,_,_⟩ := h.hit
  refine ⟨h.lim,?_⟩
  have hn : (face r s w F).coeff l ≠ 0 := by
    rw [coeff_face hr hw];exact Finsupp.mem_support_iff.mp hi
  intro hh
  simp [hh] at hn

theorem Pivot.back (h : Pivot r s u v w o j F) (hu : u≠0) : Sharp u v o F := by
  obtain ⟨p,hp,hw,ho,hj⟩ := h.hit
  exact (show Pivot u v r s o w j F from ⟨h.prev,h.lim,_,hp,ho,hw,hj⟩).sharp hu

theorem Pivot.cap (h : Pivot r s u v w o j F)
    (hr : 0<r) (hs : u*s<r*v) : Cap r s w j F :=
  cap_of_limits hr hs h.prev h.eq.le

theorem pivot_one (r s u v : ℤ) : Pivot r s u v 0 0 0 (1:LaurentPolyY K) := by
  refine ⟨bound_one _ _,bound_one _ _,(0,0),?_,by simp [weight],by simp [weight],by simp⟩
  rw [← C_one,C_eq_monom,Finsupp.mem_support_iff,coeff_monom]
  simp

theorem Pivot.mul (h : Pivot r s u v w o j F) (g : Pivot r s u v a b l G)
    (hr : 0<r) (hs : u*s<r*v) :
    Pivot r s u v (w+a) (o+b) (j+l) (F*G) := by
  obtain ⟨p,hp,hwp,hop,hjp⟩ := h.hit
  obtain ⟨q,hq,hwq,hoq,hjq⟩ := g.hit
  refine ⟨h.lim.mul g.lim,h.prev.mul g.prev,p+q,?_,by rw [weight_add,hwp,hwq],
    by rw [weight_add,hop,hoq],by rw [Prod.snd_add,Nat.cast_add,hjp,hjq]⟩
  exact peak_mul hs hr (hwq.symm ▸ g.lim) (hoq.symm ▸ g.prev) hq hp
    (by omega : w-1<weight r s p) fun i hi _ =>
      ⟨(h.prev i hi).trans_eq hop.symm,fun _ => (h.lim i hi).trans_eq hwp.symm⟩

theorem Pivot.pow (h : Pivot r s u v w o j F) (hr : 0<r) (hs : u*s<r*v)
    (n : ℕ) : Pivot r s u v (n*w) (n*o) (n*j) (F^n) := by
  induction n with
  | zero => simpa using pivot_one (K:=K) r s u v
  | succ n ih =>
    simp only [Nat.cast_succ,add_mul,one_mul,pow_succ]
    exact ih.mul h hr hs

theorem Pivot.of_degree (hr : 0<r) (hf : Bound r s w F) (ho : Bound u v o F)
    (hn : face r s w F ≠ 0) (hd : ((face r s w F).natDegree:ℤ)=j)
    (he : r*o-u*w=(r*v-u*s)*j) : Pivot r s u v w o j F := by
  obtain ⟨i,hi,hw⟩ := top_point hn
  refine ⟨hf,ho,_,hi,hw,?_,hd⟩
  have hx := weights r s u v (i,(face r s w F).natDegree)
  rw [show weight r s (i,(face r s w F).natDegree)=w from hw,hd,← he] at hx
  exact mul_left_cancel₀ hr.ne' (sub_left_inj.mp hx)

/-- Cancel the common point even on the exceptional layer. Among the terms
at or above a proposed counterexample, the largest incoming weight survives. -/
theorem Pivot.cancel (h : Pivot r s u v a b l G) (hr : 0<r) (hs : u*s<r*v)
    (hf : Bound r s w F)
    (hb : Band r s u v (w+a) (o+b) k (j+l) (F*G)) : Band r s u v w o k j F := by
  refine ⟨hf,?_⟩
  intro p hp hw
  by_cases ho : weight u v p ≤ o
  · exact .inl ho
  obtain ⟨q,hq,hq',hh⟩ := high_peak (u:=u) (v:=v)
    (show ¬Bound r s (weight r s p-1) F from fun x => by have := x _ hp;omega)
  have hq₁ := (hh _ hp (by omega)).1
  obtain ⟨z,hz,hwz,hoz,hjz⟩ := h.hit
  have hm := peak_mul hs hr (hwz.symm ▸ h.lim) (hoz.symm ▸ h.prev) hz hq hq' hh
  have ha := hb.cut _ hm (by rw [weight_add,hwz];omega)
  rw [weight_add,weight_add,hwz,hoz,Prod.snd_add,Nat.cast_add,hjz] at ha
  have he : weight r s p = weight r s q := by omega
  have hx := weights r s u v p
  rw [he] at hx
  have hy := weights r s u v q
  have hl : (p.2:ℤ) ≤ q.2 := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hs)
    linarith only [hx,hy,mul_le_mul_of_nonneg_left hq₁ hr.le]
  right
  constructor <;> omega

end
end TruthMines.JacobianDoubleGap
