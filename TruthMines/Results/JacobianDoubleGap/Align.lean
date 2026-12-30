module

public import TruthMines.Results.JacobianDoubleGap.Stripe
public import TruthMines.Results.JacobianDoubleGap.Expansion

/-!
# Matching the common vertex before making any local corrections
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

theorem Pivot.perturb (h : Pivot r s u v w o j F)
    (hg : Bound r s w G) (ho : Bound u v o G) (hc : Cap r s w (j-1) G) :
    Pivot r s u v w o j (F+G) := by
  obtain ⟨p,hp,hw,hu,hj⟩ := h.hit
  have hn : p ∉ G.coeff.support := fun hi => by have := hc p hi hw;omega
  refine ⟨h.lim.add hg,h.prev.add ho,p,?_,hw,hu,hj⟩
  rwa [Finsupp.mem_support_iff,coeff_add,Finsupp.notMem_support_iff.mp hn,add_zero,
    ← Finsupp.mem_support_iff]

theorem Pivot.remove (h : Pivot r s u v w o j F) (hr : 0<r) (hs : u*s<r*v)
    (hg : Bound u v o G) : ∃ c, Cap r s w (j-1) (G-C c*F) := by
  obtain ⟨⟨i,n⟩,hp,hw,hu,hj⟩ := h.hit
  let c := G.coeff (i,n)/F.coeff (i,n)
  have hx := cap_of_limits hr hs (hg.sub (h.prev.scale c)) h.eq.le
  refine ⟨c,?_⟩
  rintro ⟨l,y⟩ hi he
  have ht : (y:ℤ) ≤ j := hx _ hi he
  change (y:ℤ) ≤ _
  change (n:ℤ) = j at hj
  by_contra! hn
  have hy : y=n := by omega
  subst y
  have hl : l=i := mul_left_cancel₀ hr.ne' (add_right_cancel
    (show r*l+s*n=r*i+s*n from he.trans hw.symm))
  subst l
  apply Finsupp.mem_support_iff.mp hi
  rw [coeff_sub,coeff_C_mul,div_mul_cancel₀ _ (Finsupp.mem_support_iff.mp hp),sub_self]

theorem Terminal.initial_band [CharZero K] (h : Terminal m r s u v d D L)
    (ht : Pivot r s u v a b l T)
    (hx : Dual T r s u v d D 1 x)
    (hz : Bound r s d Z) (hz' : Bound u v D Z)
    (he : inc T*(x-inc Z)=inc F) (hc : Cap r s (d+a) l F)
    (hp : Bound r s (m*d) P)
    (hi : I.derivative.natDegree=m)
    (ha : Small u v (-D) (residual I (inc P) x)) :
    Band r s u v (m*d) (m*D-1) 0 (m-1) (diff I P Z) := by
  let v₀ := twin T r s u v h.hd h.hD
  have h₀ := dual_var T hz hz'
  obtain ⟨R,hr,er⟩ := v₀.linear h₀ hx I.derivative
  rw [hi] at hr
  have hv : Dual T r s u v d D (m-1)
      (ev (inc Z) I.derivative.derivative + (x-inc Z)*R) := by
    refine v₀.add (v₀.grow (v₀.d_eval h₀ I.derivative) (by rw [hi])) ?_
    exact v₀.grow (v₀.mul (v₀.sub hx h₀) hr) (by omega)
  have hh : Small r s d (x-inc Z) := by simpa using (hx.lim.sub h₀.lim)
  have hd : Stripe r s u v 0 0 d (D-1) 0 (x-inc Z) := by
    refine ⟨_,_,_,_,_,ht,he,?_⟩
    rw [zero_add]
    refine ⟨⟨(hh.clear h.hr.ne' (ht.sharp h.hr.ne') he).weaken (by omega),?_⟩,hc⟩
    intro p h₁ h₂
    have h₃ := hh.clear h.hr.ne' (ht.sharp h.hr.ne') he _ h₁
    exact .inr ⟨by omega,by rw [add_zero];exact hc p h₁ (by omega)⟩
  have hm := hd.mul (hv.stripe ht h.hr h.hu h.hs h.slope) h.hr h.hs
  have hb : Stripe r s u v 0 0 (m*d) (m*D-1) (m-1)
      (inc (diff I P Z)-residual I (inc P) x) := by
    rw [inc_diff,residual,residual,er,show inc P-ev (inc Z) I.derivative-
      (inc P-(ev (inc Z) I.derivative+ev (inc Z) I.derivative.derivative*(x-inc Z)+
        (x-inc Z)^2*R)) =
      (x-inc Z)*(ev (inc Z) I.derivative.derivative + (x-inc Z)*R) by ring]
    exact hm.recast (by ring) (by ring) (by omega)
  have h₁ : 0<(m:ℤ)*D := mul_pos (by have := h.hm;omega) h.hD
  simpa only [add_zero] using hb.compare h.hr h.hu h.hs
    (hp.sub (subAt_bound hz h.hd.le hi.le)) (ha.weaken (by have := h.hD;omega))

end
end TruthMines.JacobianDoubleGap
