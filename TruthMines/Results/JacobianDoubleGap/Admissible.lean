module

public import TruthMines.Results.JacobianDoubleGap.Orders
public import TruthMines.Results.JacobianDoubleGap.Turns

/-!
# Expressions whose positive leading terms commute on every strict face
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDoubleGap

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive

noncomputable section

variable {K : Type*} [Field K]

variable {m b k n : ℕ} {r s u v d D i w j : ℤ}
variable {P Q H V F G R T Y Z : LaurentPolyY K}
variable {B I J : Polynomial K} {z : K} {x y : RatY K}

/-- The two approximations and an exactly commuting polynomial will
use the same propagation argument. -/
inductive Admissible (m : ℕ) (P Q : LaurentPolyY K) : RatY K → Prop where
  | low {I : Polynomial K} (hi : I.natDegree≤m+1) :
      Admissible m P Q (lowForm I (inc P) (first P Q) (second P Q))
  | high {I J : Polynomial K} (hi : I.natDegree≤m+1) (hj : J.natDegree≤2*m+1) :
      Admissible m P Q (highForm I J (inc P) (inc Q) (second P Q))
  | flat {Y : LaurentPolyY K} (hy : laurentBracket P Y=0) :
      Admissible m P Q (inc Y)

theorem clear_slopes (hp : pderivY P≠0) (Q : LaurentPolyY K) :
    Clears (pderivY P) (first P Q) ∧ Clears (pderivY P) (second P Q) :=
  ⟨⟨1,pderivY Q,by rw [pow_one,first_clear hp]⟩,⟨3,cross P Q,by rw [map_pow,second_clear hp]⟩⟩

theorem Admissible.clear (h : Admissible m P Q x) (hp : pderivY P≠0) :
    Clears (pderivY P) x := by
  obtain ⟨hu,hw⟩ := clear_slopes hp Q
  let v := clearScale (pderivY P)
  have h₂ : Clears (pderivY P) 2 := v.num 2
  cases h with
  | low hi => exact (hu.sub ((clears_inc _ P).mul hw)).add (hw.eval _)
  | high hi hj =>
    have hh : Clears (pderivY P) (inc P^2) := by rw [pow_two];exact (clears_inc _ P).mul (clears_inc _ P)
    exact (((h₂.mul (clears_inc _ Q)).sub (hh.mul hw)).add
      ((h₂.mul (clears_inc _ P)).mul (hw.eval _))).sub (hw.eval _)
  | flat hy => exact clears_inc _ _

theorem flat_turn (t : Turn r s u v z) (hy : laurentBracket P Y=0) :
    laurentBracket (t.f P) (t.f Y)=0 := by
  rw [laurentBracket_comp_ringHom _ t.constants,hy,map_zero,zero_mul]

theorem Admissible.turn (h : Admissible m P Q x) (hr : 0<r)
    (t : Turn r s u v z) (hp : pderivY P≠0) :
    Admissible m (t.f P) (t.f Q) (liftAt hr t x) := by
  cases h with
  | low hi =>
    simp only [lowForm,map_add,map_sub,map_mul,lift_ev,lift_inc,lift_first hr t hp,lift_second hr t hp]
    exact .low hi
  | high hi hj =>
    simp only [highForm,map_add,map_sub,map_mul,map_pow,map_ofNat,lift_ev,lift_inc,lift_second hr t hp]
    exact .high hi hj
  | flat hy => rw [lift_inc];exact .flat (flat_turn t hy)

variable [CharZero K]

theorem Admissible.bracket (h : Admissible m P Q x) (g : Strict m b r s d P Q B) :
    Small r s 0 (ham P x) := by
  let v₀ := singleScale (K:=K) r s g.hd.le
  let W := second P Q
  have hw : v₀.ok 1 W := g.weights_slope.1.lim.weaken (by rw [one_mul])
  have hA {I : Polynomial K} (hi : I.natDegree≤m+1) :
      Small r s (m*d) (residual I (inc P) W) :=
    (small_inc g.hp).sub (show v₀.ok m (ev W I.derivative) from
      v₀.grow (v₀.d_eval hw _) (by omega))
  cases h with
  | low hi =>
    rw [low_ham]
    exact (g.hfirst.sub (((hA hi).mul g.hsecond).weaken (by omega))).weaken
      (by have := g.md;omega)
  | @high I J hi hj =>
    have hv : v₀.ok (2*m) (ev W (extra I J)) := by
      rw [extra,map_sub,map_pow]
      exact v₀.sub (v₀.grow (v₀.d_eval hw _) (by omega))
        (v₀.grow (v₀.pow (v₀.d_eval hw _) 2) (by omega))
    have hv' : Small r s (2*(m*d)) (ev W (extra I J)) := by rw [← mul_assoc];exact hv
    obtain ⟨c,_,hc⟩ := g.pair.unit
    rw [high_ham,hc]
    have h₂ : Small r s (2*(m*d)) (residual I (inc P) W^2) :=
      ((hA hi).pow 2).weaken (by norm_num)
    exact ((small_inc (bound_C r s c)).times 2).sub
      (((h₂.add hv').mul g.hsecond).weaken (by omega))
  | flat hy => rw [ham_inc,hy,map_zero];exact small_zero _ _ _

end
end TruthMines.JacobianDoubleGap
