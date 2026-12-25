/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.SimultaneousMeromorphicFrame
public import TruthMines.Core.Geometry.EtaleMotives.CartierAssociatedCycle
public import Mathlib.AlgebraicGeometry.FunctionField

/-! # Moving a Cartier divisor away from a finite set of prime divisors
On an affine integral Noetherian scheme, one global rational function
simultaneously trivializes the prescribed Cartier germs. Nonunit loci,
and not merely nonzero Weil orders, are avoided. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme Order
open scoped Classical
namespace TruthMines.Core.Geometry.EtaleMotives
universe u
variable (R : CommRingCat.{u}) [IsDomain R] [IsNoetherianRing R]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem spec_stalk_to_fraction (p : PrimeSpectrum R) (a : R) :
    algebraMap ((Spec R).presheaf.stalk p) (Spec R).functionField (StructureSheaf.toStalk R p a) =
      algebraMap R (Spec R).functionField a := by
  let X := Spec R
  have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X,trivial⟩⟩
  exact X.algebraMap_germ_eq_germToFunctionField (U := ⊤) (x := p) trivial ((Scheme.ΓSpecIso R).inv a)

theorem spec_localFractionUnit_mem_stalk (p : PrimeSpectrum R) (q : (Spec R).functionFieldˣ)
    (hq : isLocalFractionUnit p q.val) : q ∈ stalkRationalUnits (Spec R) p := by
  obtain ⟨a,b,_,_,he,hp⟩ := avoid_primes_fraction q.val q.ne_zero {p} (Set.finite_singleton p) (by simpa)
  let X := Spec R
  let A := X.presheaf.stalk (p : X)
  let : Algebra R A := (StructureSheaf.toStalk R p).hom.toAlgebra
  have : IsLocalization.AtPrime A p.asIdeal := StructureSheaf.IsLocalization.to_stalk (R := R) p
  have ha := (IsLocalization.AtPrime.isUnit_to_map_iff A p.asIdeal a).mpr (hp p (by simp)).1
  have hb := (IsLocalization.AtPrime.isUnit_to_map_iff A p.asIdeal b).mpr (hp p (by simp)).2
  refine ⟨ha.unit/hb.unit,?_⟩
  change Units.map (algebraMap A X.functionField).toMonoidHom (ha.unit/hb.unit) = q
  rw [map_div]
  apply Units.ext
  rw [Units.val_div_eq_div_val]
  change (algebraMap A X.functionField) ha.unit.val / (algebraMap A X.functionField) hb.unit.val = q.val
  rw [ha.unit_spec,hb.unit_spec]
  exact ((congrArg₂ (· / ·) (spec_stalk_to_fraction R p a) (spec_stalk_to_fraction R p b)).trans he)

/-- Every Cartier divisor on an actual affine Noetherian integral scheme
has a linearly equivalent Cartier representative whose germs, not merely
orders of vanishing, are zero on an arbitrary finite set of divisors. -/
theorem affineCartier_moveAway (P : Finset (PrimeSpectrum R)) (hP : ∀ p ∈ P, p.asIdeal.height = 1)
    (D : cartierDivisors (Spec R)) :
    ∃ q : (Spec R).functionFieldˣ, ∀ p ∈ P,
      (D / principalCartier (Spec R) q).val (p : Spec R) = 1 := by
  classical
  obtain ⟨g,hg⟩ : ∃ g : P → (Spec R).functionFieldˣ,
      ∀ p : P, D.val (p.val : Spec R) = principalCartierGerm (Spec R) (p.val : Spec R) (g p) := by
    have hh (p : P) : ∃ g, D.val (p.val : Spec R) = principalCartierGerm _ _ g := by
      obtain ⟨U,hu,q,hq⟩ := D.prop (p.val : Spec R)
      exact ⟨q,hq _ hu⟩
    choose g hg using hh
    exact ⟨g,hg⟩
  obtain ⟨q,hq⟩ := exists_common_meromorphic_frame (R := R) P hP g
  refine ⟨q,fun p hp ↦ ?_⟩
  let i : P := ⟨p,hp⟩
  have hm := spec_localFractionUnit_mem_stalk R p (q/g i)
    (by simpa only [div_eq_mul_inv,Units.val_mul,Units.val_inv_eq_inv_val] using hq i)
  have hqg : principalCartierGerm (Spec R) p (q/g i) = 1 := (QuotientGroup.eq_one_iff _).mpr hm
  rw [map_div,div_eq_one] at hqg
  change D.val (p : Spec R) / principalCartierGerm (Spec R) p q = 1
  exact div_eq_one.mpr ((hg i).trans hqg.symm)

end TruthMines.Core.Geometry.EtaleMotives
