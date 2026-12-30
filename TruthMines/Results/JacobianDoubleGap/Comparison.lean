module

public import TruthMines.Results.JacobianDoubleGap.Cancel

/-!
# Cubic cancellation on the first interval of layers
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

theorem Terminal.cubic_band (h : Terminal m r s u v d D L)
    {A Y C' R : RatY K}
    (ha : Stripe r s u v k (m-2) (m*d) L 0 A)
    (hy : Stripe r s u v k (m-2) d (L-(m*D-D)) (1-m) Y)
    (hc : Stripe r s u v k (m-2) ((m-1)*d) ((m-1)*D) (m-1) C')
    (hr : Stripe r s u v k (m-2) ((2*m-2)*d) ((2*m-2)*D) (2*m-2) R) :
    Stripe r s u v k (m-2) (2*(m*d)+d) (3*L-(m*D-D)) (1-m)
      (2*(A^2*Y) + -(2*(A*C'*Y^2)) + Y^3*R) := by
  have h₂ := hy.mul hy h.hr h.hs
  have ha₂ := (ha.mul ha h.hr h.hs).mul hy h.hr h.hs
  have hca := (ha.mul hc h.hr h.hs).mul h₂ h.hr h.hs
  have h₃ := (h₂.mul hy h.hr h.hs).mul hr h.hr h.hs
  rw [pow_succ Y 2,pow_two,pow_two]
  apply Stripe.add _ _ h.hr h.hs
  · apply Stripe.add _ _ h.hr h.hs
    · exact (ha₂.twice h.hr h.hs).recast (by ring) (by ring) (by ring)
    exact (hca.twice h.hr h.hs).neg.recast (by ring) (by ring) (by ring)
  exact h₃.recast (by ring) (by ring) (by ring)

variable [CharZero K]

theorem AtPole.correction_low (h : AtPole m r s u v d D L i a b l I J P Q T F x)
    (hz : Bound r s d Z) (hz' : Bound u v D Z)
    (hk : 0<k) (hk' : k<m*d+d) :
    Stripe r s u v k (m-2) (2*(m*d)+d) (3*L-(m*D-D)) (1-m)
      (2*(ev (inc Z) (extra I J)*(x-inc Z)) + ev (inc Z) (extra I J).derivative*(x-inc Z)^2) := by
  let v₀ := twin T r s u v h.hd h.hD
  have h₀ := dual_var T hz hz'
  have hy : v₀.ok 1 (x-inc Z) := v₀.sub h.hx h₀
  have hg : (↑(extra I J).natDegree:ℤ) ≤ m-2 := by have := h.hg;have := h.hm;omega
  have hl : Dual T r s u v d D (m-1)
      (2*(ev (inc Z) (extra I J)*(x-inc Z)) + ev (inc Z) (extra I J).derivative*(x-inc Z)^2) := by
    apply v₀.add
    · exact v₀.grow (v₀.times (v₀.mul (v₀.eval h₀ _) hy) 2) (by omega)
    exact v₀.grow (v₀.mul (v₀.d_eval h₀ _) (v₀.pow hy 2)) (by omega)
  exact stripe_low h.pt h.hr h.hs hl.clear hl.lim (by linarith [h.hd]) hk.le

theorem AtPole.comparison (h : AtPole m r s u v d D L i a b l I J P Q T F x) {c : K}
    (hz : Bound r s d Z) (hz' : Bound u v D Z)
    (hc : c≠0) (fz : face r s d Z=Polynomial.C c * Polynomial.X)
    (hn : Cap r s (d+a) l (F-Z*T))
    (ha : Band r s u v (m*d) L k (m-2) (diff I P Z))
    (hk : 0<k) (hk' : k<m*d+d) :
    Stripe r s u v k (m-2) (2*(m*d)+d) (3*L-(m*D-D)) (1-m)
      (inc (2*upper I J P Q Z)-2*highForm I J (inc P) (inc Q) x) := by
  let v₀ := twin T r s u v h.hd h.hD
  have h₀ := dual_var T hz hz'
  have hp : Dual T r s u v d D m (inc P) :=
    ⟨clears_inc _ _,small_inc h.hp,small_inc h.hp'⟩
  obtain ⟨R,hR,eR⟩ := v₀.expand_two hp h₀ h.hx h.hi.le h.hj (inc Q)
  change Dual T r s u v d D (2*m-2) R at hR
  have ht : Dual T r s u v d D (m-1) (ev (inc Z) I.derivative.derivative) :=
    v₀.grow (v₀.d_eval h₀ I.derivative) (by rw [h.degree])
  have hj : Stripe r s u v k (m-2) (m*d) L 0 (residual I (inc P) (inc Z)) := by
    rw [← inc_diff]
    apply stripe_inc
    apply layer_of_band h.hr h.hs hk
    · rw [h.scale,sub_self,mul_zero]
    rw [zero_add];exact ha
  have hh := h.cubic_band hj (h.delta hz hz' hc fz hn ha hk)
    (ht.stripe h.pt h.hr h.hu h.hs h.slope) (hR.stripe h.pt h.hr h.hu h.hs h.slope)
  have hw := hh.add (h.correction_low hz hz' hk hk') h.hr h.hs
  rw [map_mul,map_ofNat,inc_upper,← mul_sub,eR]
  convert hw using 1
  ring

end
end TruthMines.JacobianDoubleGap
