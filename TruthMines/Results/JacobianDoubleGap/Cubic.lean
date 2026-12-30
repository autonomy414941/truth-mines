module

public import TruthMines.Results.JacobianDoubleGap.Feedback

/-!
# The cubic cancellation at the incoming face
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDoubleGap

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive

noncomputable section

variable {K : Type*} [Field K]

variable [CharZero K] {z w p q u : RatY K} {m : ℕ} {I J : Polynomial K} {r s d : ℤ}

omit [CharZero K] in
private theorem identity {A B C G H J V T D R : RatY K}
    (he : 6*(V-T) = 6*(A^2+G)*D + 3*(-2*A*B+H)*D^2 +
      (2*B^2-2*A*C+J)*D^3+D^4*R) :
    2*(3*B*V - (A^3+3*A*G)) =
      B*(6*T+3*(H*D^2)+(J-2*(A*C))*D^3+D^4*R) -
      2*(A-B*D)^3 - 6*(G*(A-B*D)) := by
  linear_combination B*he

omit [CharZero K] in
private theorem cubic_errors {A C H J V D R : RatY K} {M : ℤ}
    (hv : Small r s 0 V) (ha : Small r s (M/2) A)
    (hc : Small r s M C) (hh : Small r s M H) (hj : Small r s M J)
    (hd : Small r s (-((M+1)/2)) D) (hr : Small r s (2*M) R) (hm : 0≤M) :
    Small r s 0 (6*V+3*(H*D^2)+(J-2*(A*C))*D^3+D^4*R) := by
  apply Small.add
  · apply Small.add
    · exact (hv.times 6).add (((hh.mul (hd.pow 2)).times 3).weaken (by norm_num;omega))
    exact (((hj.weaken (show M ≤ M/2+M by omega)).sub ((ha.mul hc).times 2)).mul
      (hd.pow 3)).weaken (by norm_num;omega)
  exact ((hd.pow 4).mul hr).weaken (by norm_num;omega)

theorem Matches.combine (h : Matches m r s d I J p q u w)
    (hz : Small r s 0 (w-z)) (hl : Small r s 0 (lowForm I p u z)) :
    Small r s (((m:ℤ)-1)*d)
      (3*ev z I.derivative.derivative*highForm I J p q z - cubic I J p z) := by
  let M := ((m:ℤ)-1)*d
  have hm : 0 ≤ M := mul_nonneg (by have := h.hm;omega) h.hd.le
  let v : Scale K := singleScale r s h.hd.le
  have ho : OrderAt r s d z := by simpa using h.hw.sub_low hz h.hd
  have hx : v.ok 1 z := (ho.lim.weaken (by rw [one_mul] : d ≤ (1:ℤ)*d))
  have hy : v.ok 1 w := (h.hw.lim.weaken (by rw [one_mul] : d ≤ (1:ℤ)*d))
  obtain ⟨R,hr,he⟩ := v.expand_three (p:=p) (m:=m) h.hp hx hy h.hi.le h.hj q
  have hw : Small r s (2*M) R := by
    change Small r s ((2*(m:ℤ)-3)*d) R at hr
    exact hr.weaken (by dsimp [M];linarith [h.hd])
  have hc : Small r s M (ev z I.derivative.derivative.derivative) :=
    v.grow (v.ddd_eval hx I) (show (I.natDegree:ℤ)-3 ≤ (m:ℤ)-1 by rw [h.hi];omega)
  have hg' : (↑(extra I J).natDegree:ℤ) ≤ (m:ℤ)-1 := by have := h.hg;have := h.hm;omega
  have g : Small r s M (ev z (extra I J)) := v.grow (v.eval hx _) hg'
  have g' : Small r s M (ev z (extra I J).derivative) :=
    v.grow (v.d_eval hx _) (show (↑(extra I J).natDegree:ℤ)-1≤ (m:ℤ)-1 by omega)
  have g'' : Small r s M (ev z (extra I J).derivative.derivative) :=
    v.grow (v.dd_eval hx _) (show (↑(extra I J).natDegree:ℤ)-2≤ (m:ℤ)-1 by omega)
  obtain ⟨hb,ha⟩ := h.residual_bound hz hl
  have ht := cubic_errors h.hiFit ha hc g' g'' (h.improve hz hl) hw hm
  apply Small.unscale h.hr 2
  rw [cubic,identity he]
  apply Small.sub
  · apply Small.sub
    · exact ((h.critical hz).lim.mul ht).weaken (by omega)
    exact ((hb.pow 3).times 2).weaken (by norm_num;have := h.hd;unfold M at hm;omega)
  exact ((g.mul hb).times 6).weaken (by have := h.hd;unfold M;omega)

end
end TruthMines.JacobianDoubleGap
