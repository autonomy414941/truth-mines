module

public import TruthMines.Results.JacobianElliptic.Horizontal
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# A third independent element would exceed the transcendence degree of the plane
-/

set_option autoImplicit false

@[expose] public section

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianElliptic

open JacobianConjecture JacobianIntermediate

noncomputable section

variable {K : Type*} [Field K]

variable {P Q F G E H : MvPolynomial (Fin 2) K}
variable {a b x y t u v : Plane K}

open Polynomial

private theorem inject_at_prime {R : Type*} [CommRing R] [Algebra K R]
    (f : R →ₐ[K] MvPolynomial (Fin 2) K) (he : E≠0)
    (h : ∀ u, E ∣ f u → u=0) : Function.Injective (aevalTower f E) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro A
  induction A using Polynomial.recOnHorner with
  | M0 => exact fun _ => rfl
  | MC p a hp ha _ =>
    intro eq
    have e := divX_mul_X_add p
    rw [hp,map_zero,add_zero] at e
    apply (ha (h a ?_)).elim
    rw [← e,map_add,map_mul,aevalTower_C,aevalTower_X] at eq
    rw [eq_neg_of_add_eq_zero_right eq]
    exact dvd_neg.mpr (dvd_mul_left _ _)
  | MX p _ ih =>
    intro eq
    rw [map_mul,aevalTower_X] at eq
    rw [ih ((mul_eq_zero.mp eq).resolve_right he),zero_mul]

private def polys (K : Type*) [Field K] :
    MvPolynomial (Fin 3) K ≃ₐ[K] Polynomial (Polynomial (Polynomial K)) :=
  (MvPolynomial.finSuccEquiv K 2).trans (mapAlgEquiv
    ((MvPolynomial.finSuccEquiv K 1).trans (mapAlgEquiv
      ((MvPolynomial.finSuccEquiv K 0).trans (mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv K (Fin 0)))))))

theorem transversality [CharZero K] (h : IsPlanarKellerPair P Q) (he : Prime E)
    (hv : ¬Vertical P E) : ¬E ∣ jacobianBracket P E := by
  intro hs
  let f : Polynomial (Polynomial (Polynomial K)) →ₐ[K] MvPolynomial (Fin 2) K :=
    aevalTower (aevalTower (aeval P : Polynomial K →ₐ[K] _) Q) E
  have hi : Function.Injective f := inject_at_prime (aevalTower (aeval P : Polynomial K →ₐ[K] _) Q) he.ne_zero (stable_relation h he hs hv)
  have ht := trdeg_le_of_injective (f.comp (polys K).toAlgHom) (hi.comp (polys K).injective)
  rw [MvPolynomial.trdeg_of_isDomain,MvPolynomial.trdeg_of_isDomain] at ht
  norm_num at ht

end
end TruthMines.JacobianElliptic
