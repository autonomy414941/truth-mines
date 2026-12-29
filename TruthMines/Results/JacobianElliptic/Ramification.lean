module

public import TruthMines.Results.JacobianElliptic.Scaling
public import TruthMines.Results.JacobianElliptic.Stable

/-!
# Divisibility on the base from one component of a Keller fiber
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
variable {A B U V : Polynomial K} {c : K}

open Polynomial

theorem at_root (he : Prime E) (hg : P-MvPolynomial.C c=E*G)
    (hd : E ∣ aeval P A) : X-C c ∣ A := by
  have h : X-C c ∣ A-C (A.eval c) := X_sub_C_dvd_sub_C_eval
  have h' := map_dvd (aeval P) h
  rw [map_sub,map_sub,aeval_X,aeval_C,aeval_C,MvPolynomial.algebraMap_eq,hg] at h'
  have ha : E ∣ MvPolynomial.C (A.eval c) := by
    simpa only [sub_sub_cancel] using dvd_sub hd ((dvd_mul_right E G).trans h')
  apply dvd_iff_isRoot.mpr
  by_contra hn
  exact he.not_dvd_one (ha.trans ((isUnit_iff_ne_zero.mpr
    (show A.eval c≠0 from hn)).map MvPolynomial.C).dvd)

theorem lift_multiplicity [CharZero K] [IsAlgClosed K]
    (h : IsPlanarKellerPair P Q) (he : Prime E) (hg : P-MvPolynomial.C c=E*G)
    (n : ℕ) (hh : AtMost (liftWeight (along he)) (-(n:ℤ)) (baseAt P A)) :
    (X-C c)^n ∣ A := by
  induction n generalizing A with
  | zero => rw [pow_zero];exact one_dvd _
  | succ n ih =>
    by_cases hn : A=0
    · rw [hn];exact dvd_zero _
    obtain ⟨L⟩ := has_lens h
    have hw := hh (baseAt_ne L hn)
    change (liftWeight (along he)).val (inc (aeval P A))≤_ at hw
    rw [lift_inc _ (L.base_ne hn)] at hw
    have hd : E ∣ aeval P A := by
      by_contra e
      rw [(along_zero he (L.base_ne hn)).mpr e] at hw
      omega
    obtain ⟨B,hb⟩ := at_root he hg hd
    rw [hb,pow_succ',mul_dvd_mul_iff_left (X_sub_C_ne_zero _)]
    apply ih
    intro hB
    have h₁ := (map_ne_zero_iff inc inc_inj).mp (show inc (aeval P B)≠0 from hB)
    have hG := right_ne_zero_of_mul (show E*G≠0 by rw [← hg];exact fiber_ne h _)
    rw [hb,map_mul,map_sub,aeval_X,aeval_C,MvPolynomial.algebraMap_eq,hg,
      (along he).mul (mul_ne_zero he.ne_zero hG) h₁,(along he).mul he.ne_zero hG,
      along_self,(along_zero he hG).mpr (simple_factor h he hg)] at hw
    change (liftWeight (along he)).val (inc (aeval P B))≤_
    rw [lift_inc _ h₁]
    omega

end
end TruthMines.JacobianElliptic
