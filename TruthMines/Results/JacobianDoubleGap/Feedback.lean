module

public import TruthMines.Results.JacobianDoubleGap.Expansion

/-!
# The first approximation forces a much smaller second error
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDoubleGap

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive

noncomputable section

variable {K : Type*} [Field K]

variable [CharZero K] {z w p q u : RatY K} {m : ℕ} {I J : Polynomial K} {r s d : ℤ}

/-- The fixed polynomials apply simultaneously to the two slope quotients.
Here w and u stand for the second and first quotients, respectively. -/
structure Matches (m : ℕ) (r s d : ℤ) (I J : Polynomial K) (p q u w : RatY K) : Prop where
  hr : r ≠ 0
  hm : 2 ≤ m
  hd : 0 < d
  hi : I.natDegree = m+1
  hj : J.natDegree ≤ 2*m+1
  hg : (extra I J).natDegree ≤ m-2
  hp : Small r s (m*d) p
  hw : OrderAt r s d w
  ha : Small r s (-d) (residual I p w)
  lo : Small r s 0 (lowForm I p u w)
  hiFit : Small r s 0 (highForm I J p q w)

theorem Matches.critical (h : Matches m r s d I J p q u w)
    (hz : Small r s 0 (w-z)) :
    OrderAt r s (((m:ℤ)-1)*d) (ev z I.derivative.derivative) := by
  have ho : OrderAt r s d z := by simpa using h.hw.sub_low hz h.hd
  have hj : I.derivative.derivative.natDegree = m-1 := by
    rw [Polynomial.natDegree_derivative,Polynomial.natDegree_derivative,h.hi,Nat.add_sub_cancel]
  have hn : I.derivative.derivative ≠ 0 := by
    rw [Polynomial.derivative_ne_zero,Polynomial.natDegree_derivative,h.hi]
    have := h.hm
    omega
  have he := ho.eval h.hr h.hd hn
  rwa [hj,Nat.cast_sub (by have := h.hm;omega),Nat.cast_one] at he

/-- The old and new linearizations differ by a multiple of the square
of the argument difference. -/
theorem Matches.linearize (h : Matches m r s d I J p q u w)
    (hz : Small r s 0 (w-z)) :
    ∃ R, Small r s (((m:ℤ)-2)*d) R ∧
    residual I p z = residual I p w + ev z I.derivative.derivative*(w-z) + (w-z)^2*R := by
  let v : Scale K := singleScale r s h.hd.le
  have ho : OrderAt r s d z := by simpa using h.hw.sub_low hz h.hd
  have hx : v.ok 1 z := (ho.lim.weaken (by rw [one_mul] : d ≤ (1:ℤ)*d))
  have hy : v.ok 1 w := (h.hw.lim.weaken (by rw [one_mul] : d ≤ (1:ℤ)*d))
  obtain ⟨R,hr,he⟩ := v.linear hx hy I.derivative
  rw [Polynomial.natDegree_derivative,h.hi,Nat.add_sub_cancel] at hr
  refine ⟨R,hr,?_⟩
  unfold residual
  linear_combination he

theorem Matches.improve (h : Matches m r s d I J p q u w)
    (hz : Small r s 0 (w-z)) (hl : Small r s 0 (lowForm I p u z)) :
    Small r s (-((((m:ℤ)-1)*d+1)/2)) (w-z) := by
  by_contra hn
  obtain ⟨j,hj,hu⟩ := high_of_excess h.hr hn
  have hj' : j ≤ 0 := by
    by_contra! hh
    exact hu.high (hz.weaken (by omega))
  have ht : 0 < ((m:ℤ)-1)*d+2*j := by omega
  let v : Scale K := singleScale r s h.hd.le
  have ho : OrderAt r s d z := by simpa using h.hw.sub_low hz h.hd
  have hx : v.ok 1 z := (ho.lim.weaken (by rw [one_mul] : d ≤ (1:ℤ)*d))
  have hy : v.ok 1 w := (h.hw.lim.weaken (by rw [one_mul] : d ≤ (1:ℤ)*d))
  obtain ⟨R,hr,er⟩ := v.quadratic hx hy I
  change Small r s (((I.natDegree:ℤ)-3)*d) R at hr
  rw [h.hi,Nat.cast_succ,show (m:ℤ)+1-3=(m:ℤ)-2 by ring] at hr
  obtain ⟨S,hs,es⟩ := h.linearize hz
  have et : ev z I.derivative.derivative*(w-z)^2 =
      2*(lowForm I p u z-lowForm I p u w)-2*(residual I p w*(w-z)) +
      (w-z)^3*(R-2*S) := by
    unfold residual at es
    unfold lowForm residual
    linear_combination er - 2*(w-z)*es
  apply ((h.critical hz).mul (hu.pow h.hr 2) h.hr).high
  rw [et]
  have hd := h.hd
  apply Small.add
  · apply Small.sub
    · exact ((hl.sub h.lo).times 2).weaken (by norm_num;omega)
    exact ((h.ha.mul hu.lim).times 2).weaken (by norm_num;omega)
  exact ((hu.lim.pow 3).mul (hr.sub (hs.times 2))).weaken (by norm_num;linarith)

theorem Matches.residual_bound (h : Matches m r s d I J p q u w)
    (hz : Small r s 0 (w-z)) (hl : Small r s 0 (lowForm I p u z)) :
    Small r s (-d) (residual I p z - ev z I.derivative.derivative*(w-z)) ∧
    Small r s ((((m:ℤ)-1)*d)/2) (residual I p z) := by
  have he := h.improve hz hl
  have hm := mul_pos (show 0 < (m:ℤ)-1 by have := h.hm;omega) h.hd
  have hd := h.hd
  obtain ⟨R,hr,er⟩ := h.linearize hz
  have hw : Small r s (-d) (residual I p z - ev z I.derivative.derivative*(w-z)) := by
    rw [er,add_right_comm,add_sub_cancel_right]
    refine h.ha.add (((he.pow 2).mul hr).weaken ?_)
    rw [show ((m:ℤ)-2)*d = ((m:ℤ)-1)*d-d by ring]
    norm_num
    omega
  refine ⟨hw,?_⟩
  have hv := (h.critical hz).lim.mul he
  exact (by simpa only [sub_add_cancel] using
    (hw.weaken (by omega : -d≤((m:ℤ)-1)*d/2)).add (hv.weaken (by omega)))

end
end TruthMines.JacobianDoubleGap
