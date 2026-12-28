module

public import TruthMines.Results.JacobianElliptic.Place
public import TruthMines.Results.JacobianElliptic.Center

/-!
# Every affine denominator of a centered X lies over finitely many P-values
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianElliptic

open JacobianConjecture JacobianIntermediate

noncomputable section

variable {K : Type*} [Field K]

variable {P Q F G E H : MvPolynomial (Fin 2) K}
variable {a b x y t u v : Plane K}

theorem vertical_of_primes (hf : F≠0) (h : ∀ E, Prime E → E∣F → Vertical P E) :
    Vertical P F := by
  induction F using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hf rfl).elim
  | unit u hu => exact vertical_unit P hu
  | mul a i ha hi ih =>
    exact (h i hi.prime (dvd_mul_right _ _)).mul
      (ih ha fun E he hd => h E he (dvd_mul_of_dvd_right hd _))

theorem denominator_positive (he : Prime E) (hf : F≠0) (hg : G≠0)
    (hr : IsRelPrime F G) (hx : x=inc F/inc G) (hd : E ∣ G) :
    0<(liftWeight (along he)).val x := by
  rw [hx,value_div _ (inc_ne hf) (inc_ne hg),lift_inc _ hf,lift_inc _ hg,
    (along_zero he hf).mpr (fun hd' => he.not_isUnit (hr hd' hd))]
  exact sub_pos.mpr (along_negative he hg hd)

theorem away (he : Prime E) (hv : ¬Vertical P E) :
    OnFiber P (liftWeight (along he)) := fun h hn => along_base he hv h hn

theorem Model.denominator [CharZero K] (f : Model P a b x y t)
    (L : Pole P Q) (hp : 0<(liftWeight L.weight).val x)
    (hf : F≠0) (hg : G≠0) (hr : IsRelPrime F G) (hx : x=inc F/inc G) :
    Vertical P G := by
  apply vertical_of_primes hg
  intro E he hd
  by_contra hv
  have hq : Q≠0 := L.lens.q_ne
  have h : 0<(liftWeight L.weight).val (inc Q) :=
    L.positive.trans_eq (lift_inc L.weight hq).symm
  have h' := f.transfer (pole_fiber L) (away he hv) hp (denominator_positive he hf hg hr hx hd)
    (inc_ne hq) h
  rw [lift_inc _ hq] at h'
  exact h'.not_ge (along_nonpos he _)

end
end TruthMines.JacobianElliptic
