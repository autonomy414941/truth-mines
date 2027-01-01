/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProperPrincipalIntersection
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PrincipalZeroMultiplicity
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LocalOrderTransport
public import Mathlib.RingTheory.Localization.Algebra
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization

/-! # Reading surface intersection branches as residue orders
The two multiplicities in a proper principal intersection are the
order in the original height-one localization and the order of the
restricted function on the integral prime divisor. No branch normalization
or discrete valuation is substituted for either order. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing Module Order
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {R : Type u} [CommRing R]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem map_primeCompl_of_surj {S : Type*} [CommRing S] (f : R →+* S)
    (hf : Function.Surjective f) (q : PrimeSpectrum S) :
    Submonoid.map f (q.asIdeal.comap f).primeCompl = q.asIdeal.primeCompl := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact hx
  · intro hy
    obtain ⟨x,rfl⟩ := hf y
    exact ⟨x,hy,rfl⟩

/-- At any point of a principal closed subscheme the length of its
local ring equals the length of the principal quotient in the ambient
local ring. Both sides may be infinite away from a generic component. -/
theorem principalQuotient_localRingMultiplicity (a : R) (q : PrimeSpectrum (modEqn a)) :
    localRingMultiplicity q =
      Ring.ord (Localization.AtPrime ((q.asIdeal).comap (Ideal.Quotient.mk (Ideal.span {a}))))
        (algebraMap R _ a) := by
  let I : Ideal R := Ideal.span {a}
  let g := Ideal.Quotient.mk I
  let p := q.asIdeal.comap g
  have : p.IsPrime := q.isPrime.comap g
  let A := Localization.AtPrime p
  let B := Localization.AtPrime q.asIdeal
  have hcmp : Submonoid.map g p.primeCompl = q.asIdeal.primeCompl :=
    map_primeCompl_of_surj g Ideal.Quotient.mk_surjective q
  have : IsLocalization (p.primeCompl.map g) B := hcmp.symm ▸ inferInstanceAs (IsLocalization.AtPrime B q.asIdeal)
  let l : A →+* B := IsLocalization.map B g (hcmp.symm ▸ p.primeCompl.le_comap_map)
  have hsurj : Function.Surjective l := IsLocalization.map_surjective_of_surjective p.primeCompl A B Ideal.Quotient.mk_surjective
  have hker : RingHom.ker l = Ideal.span {algebraMap R A a} := by
    rw [show RingHom.ker l = (RingHom.ker g).map (algebraMap R A) from IsLocalization.ker_map B g hcmp]
    change (RingHom.ker (Ideal.Quotient.mk I)).map (algebraMap R A) = _
    rw [Ideal.mk_ker]
    simp [I,Ideal.map_span]
  let e := RingHom.quotientKerEquivOfSurjective (f := l) hsurj
  change length B B = length A (A ⧸ Ideal.span {algebraMap R A a})
  rw [← hker]
  exact (length_of_ringEquiv e).symm.trans
    (Module.length_eq_of_surjective (S := A) (R := A ⧸ RingHom.ker l) (M := A ⧸ RingHom.ker l)
      Ideal.Quotient.mk_surjective).symm

/-- The branch cut after taking the first quotient is precisely the order
on the original prime divisor, not an order on a second copy of the curve. -/
theorem principalQuotient_branchOrd (a b : R) (q : PrimeSpectrum (modEqn a)) :
    Ring.ord ((modEqn a) ⧸ q.asIdeal)
      (Ideal.Quotient.mk q.asIdeal (Ideal.Quotient.mk (Ideal.span {a}) b)) =
      Ring.ord (R ⧸ q.asIdeal.comap (Ideal.Quotient.mk (Ideal.span {a})))
        (Ideal.Quotient.mk _ b) := by
  let g := Ideal.Quotient.mk (Ideal.span {a})
  let r := (Ideal.Quotient.mk q.asIdeal).comp g
  have hr : Function.Surjective r := Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
  have hk : RingHom.ker r = q.asIdeal.comap g := by ext x; exact Ideal.Quotient.eq_zero_iff_mem
  let e := (Ideal.quotEquivOfEq hk.symm).trans (RingHom.quotientKerEquivOfSurjective (f := r) hr)
  exact order_ringEquiv e (Ideal.Quotient.mk _ b)

section Divisors
variable [IsDomain R] [IsNoetherianRing R]
local instance {A : Type*} [CommRing A] [IsNoetherianRing A] : Fintype (minimalPrimes A) :=
  (minimalPrimes.finite_of_isNoetherianRing A).fintype

def equationBranch (a : R) (j : minimalPrimes (modEqn a)) : PrimeSpectrum R :=
  ⟨j.val.comap (Ideal.Quotient.mk (Ideal.span {a})),j.prop.isPrime.comap _⟩

theorem equationBranch_injective (a : R) : Function.Injective (equationBranch a) := by
  intro i j he
  exact Subtype.ext (Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective
    (congrArg PrimeSpectrum.asIdeal he))

theorem branch_range_iff {a : R} (ha : a ≠ 0) (p : PrimeSpectrum R) :
    p ∈ Set.range (equationBranch a) ↔ p.asIdeal.height = 1 ∧ a ∈ p.asIdeal := by
  let I : Ideal R := Ideal.span {a}
  have hmin : p ∈ Set.range (equationBranch a) ↔ p.asIdeal ∈ I.minimalPrimes := by
    rw [I.minimalPrimes_eq_comap]
    constructor
    · rintro ⟨j,rfl⟩; exact ⟨j.val,j.prop,rfl⟩
    · rintro ⟨j,hj,hp⟩; exact ⟨⟨j,hj⟩,PrimeSpectrum.ext hp⟩
  rw [hmin]
  have hone := Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_iff_ne_zero.mpr ha)
  constructor
  · intro hj
    have hle : I ≤ p.asIdeal := hj.le
    exact ⟨(Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes I _ hj).antisymm
      (hone.trans (Ideal.height_mono hle)),hle (Ideal.subset_span (by simp))⟩
  · rintro ⟨hh,hp⟩
    apply Ideal.mem_minimalPrimes_of_height_le (p.asIdeal.span_singleton_le_iff_mem.mpr hp)
    exact hh.le.trans hone

/-- The irreducible components of a nonzero principal divisor are exactly the
height-one primes containing its equation, with the original ambient primes. -/
def principalComponentEquiv (a : R) (ha : a ≠ 0) :
    minimalPrimes (modEqn a) ≃ {p : PrimeSpectrum R // p.asIdeal.height = 1 ∧ a ∈ p.asIdeal} :=
  Equiv.ofBijective
    (fun q ↦ ⟨equationBranch a q,(branch_range_iff ha _).mp ⟨q,rfl⟩⟩) <| by
      constructor
      · intro q r e; exact equationBranch_injective a (congrArg Subtype.val e)
      · intro p
        obtain ⟨q,hq⟩ := (branch_range_iff ha p.val).mpr p.property
        exact ⟨q,Subtype.ext hq⟩

@[simp] theorem principalComponentEquiv_asIdeal (a : R) (ha : a ≠ 0) (q : minimalPrimes (modEqn a)) :
    ((principalComponentEquiv a ha q).val).asIdeal = q.val.comap (Ideal.Quotient.mk (Ideal.span {a})) := rfl

/-- The unnormalized iterated coefficient along one prime of the surface:
order of the first equation at the height-one prime times the order of the
second equation on that actual integral prime divisor. -/
def principalBranchTerm (p : PrimeSpectrum R) (a b : R) : ℤ :=
  ((Ring.ord (Localization.AtPrime p.asIdeal) (algebraMap R _ a)).toNat : ℤ) *
    ((Ring.ord (R ⧸ p.asIdeal) (Ideal.Quotient.mk _ b)).toNat : ℤ)

theorem principalIntersectionBranches_eq_primeSum {a : R} (ha : a ≠ 0) (b : R)
    (S : Finset (PrimeSpectrum R)) (hs : ∀ p ∈ S, p.asIdeal.height = 1)
    (hS : ∀ p : PrimeSpectrum R, p.asIdeal.height = 1 → a ∈ p.asIdeal → p ∈ S) :
    principalIntersectionBranches a b = ∑ p ∈ S, principalBranchTerm p a b := by
  classical
  let v := equationBranch a
  let T := Finset.univ.image v
  have hT (p : PrimeSpectrum R) : p ∈ T ↔ p.asIdeal.height = 1 ∧ a ∈ p.asIdeal := by
    simpa only [T,Finset.mem_image,Finset.mem_univ,true_and,Set.mem_range,v] using branch_range_iff ha p
  calc
    _ = ∑ j : minimalPrimes (modEqn a), principalBranchTerm (v j) a b := by
      unfold principalIntersectionBranches
      apply Finset.sum_congr rfl
      intro j _
      rw [principalQuotient_localRingMultiplicity a ⟨j.val,j.prop.isPrime⟩,
        principalQuotient_branchOrd a b ⟨j.val,j.prop.isPrime⟩]
      rfl
    _ = ∑ p ∈ T, principalBranchTerm p a b := (Finset.sum_image (g := v) (f := fun p ↦ principalBranchTerm p a b) (fun _ _ _ _ h ↦ equationBranch_injective a h)).symm
    _ = _ := by
      apply Finset.sum_subset (fun p hp ↦ hS p ((hT p).mp hp).1 ((hT p).mp hp).2)
      intro p hp hn
      have hv : a ∉ p.asIdeal := fun ha' ↦ hn ((hT p).mpr ⟨hs p hp,ha'⟩)
      have hu := (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime p.asIdeal) p.asIdeal a).mpr hv
      simp only [principalBranchTerm,Ring.ord,length_quotient_unit_zero _ hu,ENat.toNat_zero,
        Nat.cast_zero,zero_mul]

end Divisors
end TruthMines.Core.AlgebraicGeometry.EtaleMotives
