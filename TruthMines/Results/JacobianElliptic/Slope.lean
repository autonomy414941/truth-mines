module

public import TruthMines.Results.JacobianElliptic.Terminal
public import TruthMines.Results.JacobianElliptic.Residue

/-!
# Exact change in the two orders, and the leading order of the translated abscissa
-/

set_option autoImplicit false

@[expose] public section

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianElliptic

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive
open JacobianDoubleGap (Sharp sharp_exact sharp_one)
open JacobianIntermediate

noncomputable section

variable {K : Type*} [Field K]

variable {P Q F G E H Z T : MvPolynomial (Fin 2) K}
variable {r s d j w i l u v : ℤ} {z c : K} {A B : Polynomial K}
variable {f : MvPolynomial (Fin 2) K →+* LaurentPolyY K}
variable {m n g : ℕ} {a b x y t : Plane K}

variable [CharZero K]

theorem terminal_derivative (h : IsPlanarKellerPair P Q) (L : Pole P Q) (hx : x≠0)
    (hn : 0<(liftWeight L.weight).val x) :
    (liftWeight L.weight).val (diff P x)=(liftWeight L.weight).val x-L.wt Q ∧
      terminalDegree h L (diff P x)=terminalDegree h L x := by
  let W := liftWeight L.weight
  have hr := terminal_refines h L
  obtain ⟨F,G,hf,hg,_,he⟩ := fraction hx
  have hw : W.val x=L.wt F-L.wt G := L.weight.rat_eq hf hg he
  change 0<W.val x at hn
  obtain ⟨ht,h₁,h₂⟩ := terminal_tangent h L hf hg (by omega)
  have ht' := tangent_eq P F hg he
  have ht₀ := inc_ne ht
  rw [ht',sq] at ht₀
  have hd := right_ne_zero_of_mul ht₀
  have hG := inc_ne hg
  have hG' := mul_ne_zero hG hG
  constructor
  · have e := congrArg W.val ht'
    rw [lift_inc _ ht,sq,W.mul hG' hd,W.mul hG hG,lift_inc _ hg] at e
    change L.wt (tangent P F G)=L.wt G+L.wt G+W.val (diff P x) at e
    change W.val (diff P x)=W.val x-L.wt Q
    omega
  have e := congrArg (terminalDegree h L) ht'
  rw [terminal_degree_inc h L ht,sq,hr.mul hG' hd,hr.mul hG hG,
    terminal_degree_inc h L hg,h₂,Nat.cast_add] at e
  rw [show terminalDegree h L x=terminalDegree h L (inc F)-terminalDegree h L (inc G) by
    rw [he,hr.div_value (inc_ne hf) hG],
    terminal_degree_inc h L hf,terminal_degree_inc h L hg]
  omega

theorem pole_values (h : IsPlanarKellerPair P Q) (L : Pole P Q)
    (f : Model P a b x y (inc T)) (hp : 0<(liftWeight L.weight).val x) :
    AtInfinity (liftWeight L.weight) x y (-L.wt Q-L.wt T) ∧
      terminalDegree h L x= -2*(L.lens.initial T).natDegree := by
  have ht := (map_ne_zero_iff _ inc_inj).mp f.tn
  let W := liftWeight L.weight
  have hr := terminal_refines h L
  have hw : OnFiber P W := pole_fiber L
  obtain ⟨h₁,h₂⟩ := terminal_derivative h L f.xn hp
  rw [f.dx,W.mul f.tn f.yn,lift_inc _ ht] at h₁
  rw [f.dx,hr.mul f.tn f.yn,terminal_degree_inc h L ht] at h₂
  have hx := f.infinity hw hp
  have hy := hr.cubic f.toFlow (fun hn => .inl (by rw [hw f.left hn];omega))
    (fun hn => .inl (by rw [hw f.right hn];omega))
  refine ⟨?_,by omega⟩
  suffices e : -L.wt Q-L.wt T=W.val y-W.val x by rw [e];exact hx
  change L.wt T+W.val y=W.val x-L.wt Q at h₁
  omega

end
end TruthMines.JacobianElliptic
