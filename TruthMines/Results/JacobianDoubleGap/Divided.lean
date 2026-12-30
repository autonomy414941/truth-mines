module

public import TruthMines.Results.JacobianDoubleGap.Initial

/-!
# A divided difference attaining both bounds simultaneously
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

theorem Dual.present (h : Dual T r s u v d D i x)
    (g : Pivot r s u v w o j T) (hr : 0<r) (hu : 0<u) (hs : u*s<r*v)
    (he : r*D-u*d=r*v-u*s) :
    ∃ (U V : LaurentPolyY K) (a b l : ℤ), Pivot r s u v a b l U ∧ inc U*x=inc V ∧
      Bound r s (i*d+a) V ∧ Bound u v (i*D+b) V ∧ Cap r s (i*d+a) (i+l) V := by
  obtain ⟨n,F,hf⟩ := h.clear
  have ht := g.pow hr hs n
  have hw := (h.lim.clear hr.ne' (ht.sharp hr.ne') hf).weaken (le_of_eq (add_comm _ _))
  have ho := (h.prev.clear hu.ne' (ht.back hu.ne') hf).weaken (le_of_eq (add_comm _ _))
  refine ⟨_,_,_,_,_,ht,hf,hw,ho,cap_of_limits hr hs ho ?_⟩
  exact le_of_eq (by linear_combination ht.eq + i*he)

theorem AtPole.diff_lim (h : AtPole m r s u v d D L i a b l I J P Q T F x) (hz : Bound r s d Z) :
    Bound r s (d+a) (F-Z*T) := by
  exact ((h.hx.lim.clear h.hr.ne' (h.pt.sharp h.hr.ne') h.defx).weaken
    (by omega)).sub (hz.mul h.pt.lim)

theorem AtPole.diff_prev (h : AtPole m r s u v d D L i a b l I J P Q T F x) (hz : Bound u v D Z) :
    Bound u v (D+b) (F-Z*T) := by
  exact ((h.hx.prev.clear h.hu.ne' (h.pt.back h.hu.ne') h.defx).weaken
    (by omega)).sub (hz.mul h.pt.prev)

variable [CharZero K]

theorem AtPole.pivot_grad (h : AtPole m r s u v d D L i a b l I J P Q T F x) {c : K}
    (hz : Bound r s d Z) (hz' : Bound u v D Z)
    (hc : c≠0) (fz : face r s d Z=Polynomial.C c * Polynomial.X) :
    Pivot r s u v ((m-1)*d) ((m-1)*D) (m-1) (subAt Z I.derivative.derivative) := by
  have hm := h.hm
  have hj : I.derivative.derivative.natDegree=m-1 := by
    rw [Polynomial.natDegree_derivative,h.degree]
  have hn : I.derivative.derivative ≠ 0 := by rw [Polynomial.derivative_ne_zero,h.degree];omega
  obtain ⟨h₁,h₂⟩ := subAt_degree hz h.hd hc fz hn
  rw [hj,Nat.cast_sub (by omega),Nat.cast_one] at h₁ h₂
  apply Pivot.of_degree h.hr _ _ h₂ (by rw [h₁];omega)
    (by linear_combination ((m:ℤ)-1)*h.slope)
  · simpa only [Nat.cast_sub (by omega : 1≤m),Nat.cast_one] using subAt_bound hz h.hd.le hj.le
  simpa only [Nat.cast_sub (by omega : 1≤m),Nat.cast_one] using subAt_bound hz' h.hD.le hj.le

/-- Lift the divided difference of the first derivative. The perturbation
has strictly smaller transverse exponent on its top layer. -/
theorem AtPole.factor (h : AtPole m r s u v d D L i a b l I J P Q T F x) {c : K}
    (hz : Bound r s d Z) (hz' : Bound u v D Z)
    (hc : c≠0) (fz : face r s d Z=Polynomial.C c * Polynomial.X)
    (hn : Cap r s (d+a) l (F-Z*T)) :
    ∃ (Y G : LaurentPolyY K) (w o j : ℤ), Pivot r s u v w o j Y ∧
      Pivot r s u v ((m-1)*d+w) ((m-1)*D+o) (m-1+j) G ∧
      inc (T*Y)*(inc (diff I P Z)-residual I (inc P) x)=inc ((F-Z*T)*G) := by
  let v₀ := twin T r s u v h.hd h.hD
  obtain ⟨R,hR,eR⟩ := v₀.linear (dual_var T hz hz') h.hx I.derivative
  rw [h.degree] at hR
  change Dual T r s u v d D (m-2) R at hR
  obtain ⟨U,V,w,o,j,hu,hv,hw,ho,hv'⟩ :=
    hR.present h.pt h.hr h.hu h.hs h.slope
  have ht := h.pt.mul hu h.hr h.hs
  have hb := (h.pivot_grad hz hz' hc fz).mul ht h.hr h.hs
  refine ⟨T*U,subAt Z I.derivative.derivative*(T*U)+(F-Z*T)*V,_,_,_,ht,
    hb.perturb ?_ ?_ ?_,?_⟩
  · exact ((h.diff_lim hz).mul hw).weaken (by linarith)
  · exact ((h.diff_prev hz').mul ho).weaken (by linarith)
  · have ht' := cap_product (h.diff_lim hz) hw hn hv'
    rw [show d+a+(((m:ℤ)-2)*d+w)=(m-1)*d+(a+w) by ring,
      show l+((m:ℤ)-2+j)=m-1+(l+j)-1 by ring] at ht'
    exact ht'
  simp only [inc_diff,residual,eR,map_mul,map_add,map_sub,inc_subAt,← hv,← h.defx]
  ring

end
end TruthMines.JacobianDoubleGap
