module

public import TruthMines.Results.JacobianDoubleGap.Input
public import TruthMines.Results.JacobianDegreeSparsity.Main

/-!
# Total degrees just above a ratio of two

The rational-gap and terminal-divisor theorems reduce the problem to reduced
degrees `m, 2*m+1`.  For this case `Strict.simultaneous` constructs a pair of
fits to the first two successive quotients by the transverse derivative.
The fits use the same two univariate polynomials on every branch.

The local part uses `AtPole.local_jet` and `Entry.stop` to compare the two
rational quotients with their polynomial parts.  For the second bound,
`Matches.combine` estimates a cubic combination and `Control.result` uses
the Jacobian identity to control the possible cancellation in this estimate.

`Strict.both_powers` transports the bounds through the tree to all powers
on each fiber.  In `Strict.obstruction` the first commutation gives the
bound used for the second pass, and the second commutation is impossible.
-/

set_option autoImplicit false

@[expose] public section

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianDoubleGap

open MvPolynomial JacobianConjecture JacobianDegreeSparsity

variable {K : Type*} [Field K] [CharZero K] {P Q : MvPolynomial (Fin 2) K}

private theorem on_line {a t : ℕ} (ht : 0<t) (hgap : 2*t^2<a)
    (hp : P.totalDegree=a) (hq : Q.totalDegree=2*a+t) (h : IsPlanarKellerPair P Q) :
    ∃ m : ℕ, a=t*m ∧ 2*t<m := by
  let g := a.gcd (2*a+t)
  let m := a/g
  let n := (2*a+t)/g
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ (by omega : 0<a)
  have ha : a=g*m := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a (2*a+t))).symm
  have hb : 2*a+t=g*n := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a (2*a+t))).symm
  have hh : 2*m<n := lt_of_mul_lt_mul_left (by rw [mul_left_comm];omega :
    g*(2*m)<g*n) hg.le
  let k := n-2*m
  have hk : 0<k := by unfold k;omega
  have hd : t=g*k := by unfold k;rw [Nat.mul_sub,mul_left_comm g 2];omega
  have hw : g*(2*k^2)<m := by
    apply lt_of_mul_lt_mul_left _ hg.le
    rw [← ha,show g*(g*(2*k^2))=2*(g*k)^2 by ring,← hd]
    exact hgap
  have hm : 2*g<m := by
    apply lt_of_le_of_lt _ hw
    rw [mul_comm 2 g]
    exact Nat.mul_le_mul_left _ (by nlinarith)
  have hk' : k=1 := by
    by_contra hn
    obtain ⟨j,b,hb',hbj,hj,hdiv⟩ := terminal_divisor hg (by omega : 2≤m)
      (by omega : 2≤n) (Nat.coprime_div_gcd_div_gcd hg) (hp.trans ha) (hq.trans hb) h
    have hl := rational_gap (p:=2) (q:=1) (k:=k) (by decide) (by decide) hk
      (by unfold k;omega) (fun h₁ => hn (Nat.eq_one_of_dvd_one h₁))
      hb' hbj hj hdiv (by omega)
    have hk₂ : 2≤k := by omega
    have hu : g*(k+max 2 1)≤g*(2*k^2) :=
      Nat.mul_le_mul_left _ (by rw [max_eq_left (by decide)];nlinarith)
    omega
  rw [hk',mul_one] at hd
  exact ⟨m,by rw [hd];exact ha,by rw [hd];exact hm⟩

/-- If the second degree is just above twice the first, the remainder
divides the first degree and the quotient has a small prime factor. -/
theorem small_remainder {a t : ℕ} (ht : 0 < t) (hgap : 2*t^2 < a)
    (hp : P.totalDegree = a) (hq : Q.totalDegree = 2*a+t)
    (h : IsPlanarKellerPair P Q) :
    t ∣ a ∧ ∃ p : ℕ, p.Prime ∧ p ∣ a/t ∧ 3*p ≤ t := by
  obtain ⟨m,hm,hlt⟩ := on_line ht hgap hp hq h
  refine ⟨⟨m,hm⟩,?_⟩
  have he : a/t=m := by rw [hm,Nat.mul_div_cancel_left _ ht]
  rw [he]
  let f := algebraMap K (AlgebraicClosure K)
  have deg (F : MvPolynomial (Fin 2) K) : (map f F).totalDegree=F.totalDegree := by
    rw [totalDegree,totalDegree,support_map_of_injective F f.injective]
  apply over_closed ht hlt ((deg P).trans (hp.trans hm))
    ((deg Q).trans (hq.trans (by rw [hm];ring)))
  obtain ⟨c,hj⟩ := h
  refine ⟨Units.mk0 (f c) ((map_ne_zero_iff f f.injective).mpr c.ne_zero),?_⟩
  change jacobianBracket _ _ = C (f c)
  have hw := congrArg (map f) hj
  simpa only [jacobianBracket,pderiv_map,map_sub,map_mul,map_C] using hw

end TruthMines.JacobianDoubleGap
