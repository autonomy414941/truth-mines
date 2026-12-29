module

public import TruthMines.Results.JacobianElliptic.Minimal
public import TruthMines.Results.JacobianElliptic.Ramification
public import TruthMines.Results.JacobianElliptic.Dependence

/-!
# Polynomiality and verticality of the differential multiplier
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

variable [CharZero K] [IsAlgClosed K]

theorem Flow.order_le (f : Flow P (baseAt P A) (baseAt P B) x y t)
    (h : IsPlanarKellerPair P Q) (hm : MinimalPair A B)
    (hd : 4*(baseAt P A)^3+27*(baseAt P B)^2≠0) (he : Prime E) :
    (liftWeight (along he)).val t≤0 := by
  let W := liftWeight (along he)
  by_cases hv : Vertical P E
  · obtain ⟨c,G,hg⟩ := hv.component he.irreducible
    obtain ⟨ha,hb⟩ := f.coefficients (invariant_bound he (invariant h he hv))
    by_contra! hp
    exact hm c (lift_multiplicity h he hg 4 (ha.weaken (by omega)))
      (lift_multiplicity h he hg 6 (hb.weaken (by omega)))
  have ha := baseAt_mem P A
  have hb := baseAt_mem P B
  rcases le_or_gt (W.val x) 0 with hx|hx
  · exact smooth_order f he hv ha hb hd hx
  have hh : W.val (diff P x)=W.val x+1 := (order_increase he (transversality h he hv) f.xn hx).2
  rw [f.dx,W.mul f.tn f.yn] at hh
  have hy : 2*W.val y=3*W.val x := (cubic_pole (away he hv) ha hb f.cubic f.xn hx).2
  change W.val t≤0
  omega

theorem Flow.polynomial (f : Flow P (baseAt P A) (baseAt P B) x y t)
    (h : IsPlanarKellerPair P Q) (hm : MinimalPair A B)
    (hd : 4*(baseAt P A)^3+27*(baseAt P B)^2≠0) :
    ∃ T, T≠0 ∧ t=inc T := by
  obtain ⟨F,G,hf,hg,hr,he⟩ := fraction f.tn
  have hu : IsUnit G := by
    by_contra hn
    obtain ⟨E,hE,hd'⟩ := WfDvdMonoid.exists_irreducible_factor hn hg
    exact (denominator_positive hE.prime hf hg hr he hd').not_ge (f.order_le h hm hd hE.prime)
  obtain ⟨U,hU⟩ := (show G ∣ F from hu.dvd)
  have he' : t=inc U := by
    rw [he,hU,map_mul]
    exact (div_eq_iff (inc_ne hg)).mpr (mul_comm _ _)
  exact ⟨U,(map_ne_zero_iff _ inc_inj).mp (he' ▸ f.tn),he'⟩

omit [IsAlgClosed K] in
theorem Model.vertical (f : Model P (baseAt P A) (baseAt P B) x y (inc F))
    (h : IsPlanarKellerPair P Q) : Vertical P F := by
  have hf := (map_ne_zero_iff _ inc_inj).mp f.tn
  apply vertical_of_primes hf
  intro E he hd
  by_contra hv
  have hw := f.unit_order he hv (transversality h he hv)
  rw [lift_inc _ hf] at hw
  exact (along_zero he hf).mp hw hd

end
end TruthMines.JacobianElliptic
