module

public import TruthMines.Results.JacobianIntermediate.Vertical
public import TruthMines.Results.JacobianElliptic.Estimate
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-!
# Negative order along a prime divisor in the affine plane
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianElliptic

open JacobianConjecture JacobianIntermediate

noncomputable section

variable {K : Type*} [Field K]

variable {P Q F G E H : MvPolynomial (Fin 2) K}
variable {a b x y t u v : Plane K}

/-- The sign convention here is the degree convention, so a zero has negative weight. -/
def along (he : Prime E) : WeightFn (MvPolynomial (Fin 2) K) where
  val F := -(multiplicity E F : ℤ)
  mul ha hb := by
    rw [multiplicity_mul he (.of_not_isUnit he.not_isUnit (mul_ne_zero ha hb)),Nat.cast_add]
    omega
  add := by
    intro F G _ _ hn
    have h := FiniteMultiplicity.of_not_isUnit he.not_isUnit hn
    have hd : min (multiplicity E F) (multiplicity E G) ≤ multiplicity E (F+G) :=
      h.pow_dvd_iff_le_multiplicity.mp (dvd_add
        ((pow_dvd_pow E (min_le_left _ _)).trans (pow_multiplicity_dvd E F))
        ((pow_dvd_pow E (min_le_right _ _)).trans (pow_multiplicity_dvd E G)))
    omega

variable (he : Prime E)

theorem along_zero (hf : F≠0) : (along he).val F=0 ↔ ¬ E ∣ F := by
  change -(multiplicity E F:ℤ)=0 ↔ _
  rw [← multiplicity_eq_zero (.of_not_isUnit he.not_isUnit hf)]
  omega

theorem along_nonpos (F : MvPolynomial (Fin 2) K) : (along he).val F≤0 :=
  neg_nonpos.mpr (Int.natCast_nonneg _)

theorem along_self : (along he).val E= -1 := by
  change -(multiplicity E E:ℤ)= -1
  rw [multiplicity_self (.of_not_isUnit he.not_isUnit he.ne_zero),Nat.cast_one]

theorem along_const (z : K) (hz : z≠0) : (along he).val (MvPolynomial.C z)=0 := by
  have hu := (isUnit_iff_ne_zero.mpr hz).map (MvPolynomial.C : K →+* MvPolynomial (Fin 2) K)
  exact (along_zero he hu.ne_zero).mpr fun hd => he.not_dvd_one (hd.trans hu.dvd)

theorem along_base (hv : ¬Vertical P E) (hu : u∈ground P) (hn : u≠0) :
    (liftWeight (along he)).val u=0 := by
  have aux (A : Polynomial K) (ha : A≠0) :
      (along he).val (Polynomial.aeval P A)=0 := by
    have hd : ¬ E ∣ Polynomial.aeval P A := fun h => hv ⟨A,ha,h⟩
    exact (along_zero he (F:=Polynomial.aeval P A)
      (fun h => hd (by rw [h];exact dvd_zero E))).mpr hd
  obtain ⟨A,B,ha,hb,h⟩ := base_fraction hn hu
  have hd := div_ne_zero_iff.mp (h ▸ hn : inc (Polynomial.aeval P A)/inc (Polynomial.aeval P B)≠0)
  change (along he).rat _=_
  rw [(along he).rat_eq ((map_ne_zero_iff _ inc_inj).mp hd.1)
    ((map_ne_zero_iff _ inc_inj).mp hd.2) h,aux A ha,aux B hb,sub_zero]

theorem along_negative (hf : F≠0) (hd : E ∣ F) : (along he).val F<0 :=
  (along_nonpos he F).lt_of_ne (fun h => (along_zero he hf).mp h hd)

end
end TruthMines.JacobianElliptic
