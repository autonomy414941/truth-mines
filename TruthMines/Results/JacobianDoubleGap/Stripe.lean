module

public import TruthMines.Results.JacobianDoubleGap.Layer
public import TruthMines.Results.JacobianDoubleGap.Denominator

/-!
# Truncated estimates after removing a denominator with a common vertex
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

/-- Normalized layer bounds of a rational function. The indices w, o and j
are the weights and transverse exponent after removing the denominator. -/
def Stripe (r s u v k e w o j : ℤ) (x : RatY K) : Prop :=
  ∃ (T F : LaurentPolyY K) (a b l : ℤ), Pivot r s u v a b l T ∧
    inc T * x = inc F ∧ Layer r s u v k e (w+a) (o+b) (j+l) F

theorem stripe_inc (h : Layer r s u v k e w o j F) :
    Stripe r s u v k e w o j (inc F) :=
  ⟨1,F,0,0,0,pivot_one _ _ _ _,by rw [map_one,one_mul],by simpa only [add_zero] using h⟩

theorem Stripe.add (h : Stripe r s u v k e w o j x) (g : Stripe r s u v k e w o j y)
    (hr : 0<r) (hs : u*s<r*v) : Stripe r s u v k e w o j (x+y) := by
  obtain ⟨T,F,a,b,l,ht,hf,hb⟩ := h
  obtain ⟨U,G,c,p,i,hu,hg,hc⟩ := g
  refine ⟨T*U,F*U+G*T,_,_,_,ht.mul hu hr hs,?_,?_⟩
  · rw [map_mul,map_add,map_mul,map_mul,← hf,← hg];ring
  apply Layer.add
  · exact (hb.mul (hu.layer hr hs)).recast (by omega) (by omega) (by omega)
  exact (hc.mul (ht.layer hr hs)).recast (by omega) (by omega) (by omega)

theorem Stripe.neg (h : Stripe r s u v k e w o j x) :
    Stripe r s u v k e w o j (-x) := by
  obtain ⟨T,F,a,b,l,ht,hf,hb⟩ := h
  exact ⟨T,-F,_,_,_,ht,by rw [mul_neg,hf,map_neg],hb.neg⟩

theorem Stripe.twice (h : Stripe r s u v k e w o j x) (hr : 0<r) (hs : u*s<r*v) :
    Stripe r s u v k e w o j (2*x) := by rw [two_mul];exact h.add h hr hs

theorem Stripe.mul (h : Stripe r s u v k e w o j x) (g : Stripe r s u v k e a b l y)
    (hr : 0<r) (hs : u*s<r*v) : Stripe r s u v k e (w+a) (o+b) (j+l) (x*y) := by
  obtain ⟨T,F,c,p,i,ht,hf,hb⟩ := h
  obtain ⟨U,G,C',q,f,hu,hg,hc⟩ := g
  refine ⟨T*U,F*G,_,_,_,ht.mul hu hr hs,?_,?_⟩
  · rw [map_mul,map_mul,← hf,← hg];ring
  exact (hb.mul hc).recast (by omega) (by omega) (by omega)

theorem Stripe.recast (h : Stripe r s u v k e w o j x)
    (hw : w=a) (ho : o=b) (hj : j=l) : Stripe r s u v k e a b l x :=
  hw ▸ ho ▸ hj ▸ h

theorem Dual.stripe (h : Dual T r s u v d D i x)
    (g : Pivot r s u v w o j T) (hr : 0<r) (hu : 0<u) (hs : u*s<r*v)
    (he : r*D-u*d=r*v-u*s) : Stripe r s u v k e (i*d) (i*D) i x := by
  obtain ⟨n,F,hf⟩ := h.clear
  have ht := g.pow hr hs n
  have hw := (h.lim.clear hr.ne' (ht.sharp hr.ne') hf).weaken
    (le_of_eq (add_comm _ _))
  have ho := (h.prev.clear hu.ne' (ht.back hu.ne') hf).weaken
    (le_of_eq (add_comm _ _))
  refine ⟨_,_,_,_,_,ht,hf,full_band hw ho,cap_of_limits hr hs ho ?_⟩
  exact le_of_eq (by linear_combination ht.eq + i*he)

theorem stripe_low (ht : Pivot r s u v a b l T) (hr : 0<r) (hs : u*s<r*v)
    (hx : Clears T x) (hl : Small r s t x) (hw : t<w-k) (hk : 0≤k) :
    Stripe r s u v k e w o j x := by
  obtain ⟨n,F,hf⟩ := hx
  have hn := ht.pow hr hs n
  have hb := hl.clear hr.ne' (hn.sharp hr.ne') hf
  refine ⟨_,_,_,_,_,hn,hf,⟨hb.weaken (by omega),?_⟩,?_⟩
  · intro p hp hh
    have := hb _ hp
    omega
  intro p hp hh
  have := hb _ hp
  omega

theorem Stripe.compare (h : Stripe r s u v k e w o j (inc F-y))
    (hr : 0<r) (hu : 0<u) (hs : u*s<r*v)
    (hf : Bound r s w F) (hy : Small u v o y) :
    Band r s u v w o k (j+e) F := by
  obtain ⟨T,G,a,b,l,ht,hg,hl⟩ := h
  have he : inc T*y=inc (F*T-G) := by
    rw [map_sub,map_mul,← hg];ring
  have hb : Bound r s (w+a) (F*T-G) := (hf.mul ht.lim).sub hl.band.bound
  have hb' : Bound u v (o+b) (F*T-G) :=
    (hy.clear hu.ne' (ht.back hu.ne') he).weaken (by omega)
  apply ht.cancel hr hs hf
  rw [show F*T=G+(F*T-G) by ring]
  exact (hl.band.weaken le_rfl (by omega)).add (full_band hb hb')

theorem Stripe.eliminate (h : Stripe r s u v k e w o j (inc F-y))
    (hr : 0<r) (hu : 0<u) (hs : u*s<r*v)
    (hw : 0<w-k) (ho : o≤0) (hj : j+e<0)
    (hf : Bound r s w F) (hy : Small u v 0 y) :
    Bound r s (w-k-1) F := by
  have h' : Stripe r s u v k e w 0 j (inc F-y) := by
    obtain ⟨T,G,a,b,l,ht,hg,hl⟩ := h
    exact ⟨_,_,_,_,_,ht,hg,hl.band.weaken (by omega) le_rfl,hl.cap⟩
  have hi := h'.compare hr hu hs hf hy
  intro p hp
  by_contra! hn
  have hq : weight u v p ≤ 0 := (hi.cut _ hp (by omega)).resolve_right (by omega)
  have hx := weights r s u v p
  have ht' := mul_pos hu (by omega : 0<weight r s p)
  have ht'' := mul_nonpos_of_nonneg_of_nonpos hr.le hq
  have hh := mul_nonneg (sub_pos.mpr hs).le (Int.natCast_nonneg p.2)
  omega

end
end TruthMines.JacobianDoubleGap
