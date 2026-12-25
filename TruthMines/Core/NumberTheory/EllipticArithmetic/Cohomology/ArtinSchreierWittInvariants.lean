/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ArtinSchreierWittRepresentation
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ArtinSchreierWittFrobenius

/-!
# Native Galois invariants and the Artin–Schreier–Witt maps

The native Krull Galois invariants of truncated Witt vectors are the
truncated Witt vectors of the base field; Frobenius minus identity and
the inclusion of cyclic constants are equivariant.
-/

@[expose] public noncomputable section

open CategoryTheory
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

open TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Marginal

set_option backward.isDefEq.respectTransparency false

variable (p : ℕ) [Fact p.Prime]
variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsGalois K L]

local notation "AG" => (L ≃ₐ[K] L)
local notation "W" => TruncatedWittVector p
local notation "V" n => truncatedWittGaloisRep (K := K) (L := L) p n

/-- Fixed vectors are exactly Witt vectors over the base field, with
their true Witt addition. -/
def truncatedWittBaseInvariantsEquiv (n : ℕ) : W n K ≃ₗ[ℤ] (V n).ρ.invariants := by
  let j := WittPacking.map (q := p) (e := n) (algebraMap K L)
  let f : W n K →+ (V n).ρ.invariants :=
    { toFun := fun x => ⟨j x,fun g => by
        change WittPacking.map (q := p) (e := n) g.toRingHom (j x) = j x
        ext i
        simp only [j,WittPacking.coeff_map]
        change g (algebraMap K L (x.coeff i)) = algebraMap K L (x.coeff i)
        exact g.commutes _⟩
      map_zero' := by apply Subtype.ext; exact map_zero j
      map_add' := fun x y => by apply Subtype.ext; exact map_add j x y }
  apply (AddEquiv.ofBijective f ?_).toIntLinearEquiv
  constructor
  · intro a b h
    exact truncatedWittMap_injective (p := p) n (algebraMap K L)
      (algebraMap K L).injective (congrArg Subtype.val h)
  · intro x
    have hx (i : Fin n) : ∀ g : AG,
        g (TruncatedWittVector.coeff (p := p) i (x.val : W n L)) = TruncatedWittVector.coeff (p := p) i (x.val : W n L) := by
      intro g
      have hh := congrArg (fun y : W n L => y.coeff i) (x.prop g)
      change (WittPacking.map (q := p) (e := n) g.toRingHom x.val).coeff i = (x.val : W n L).coeff i at hh
      rw [WittPacking.coeff_map] at hh
      exact hh
    choose a ha using fun i =>
      (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (K := L) (TruncatedWittVector.coeff (p := p) i (x.val : W n L))).2 (hx i)
    refine ⟨TruncatedWittVector.mk p a,Subtype.ext ?_⟩
    apply TruncatedWittVector.ext
    intro i
    change (WittPacking.map (q := p) (e := n) (algebraMap K L) (TruncatedWittVector.mk p a)).coeff i = (x.val : W n L).coeff i
    rw [WittPacking.coeff_map,TruncatedWittVector.coeff_mk]
    exact ha i

variable [CharP L p]

local notation "F" n => Rep.trivial ℤ AG (ZMod (p^n))

/-- The inclusion of the native cyclic constant module into the Witt
Galois representation. -/
def truncatedWittPrimeHom (n : ℕ) : (F n) ⟶ (V n) :=
  Rep.ofHom {
    toLinearMap := (truncatedWittPrimeInclusion (R := L) p n).toAddMonoidHom.toIntLinearMap
    isIntertwining' := fun g => by
      apply LinearMap.ext
      intro a
      change truncatedWittPrimeInclusion p n a =
        WittPacking.map (q := p) (e := n) g.toRingHom (truncatedWittPrimeInclusion p n a)
      let f : ZMod (p^n) →+* W n L := truncatedWittPrimeInclusion p n
      have he : f = (WittPacking.map (q := p) (e := n) g.toRingHom).comp f := RingHom.ext_zmod _ _
      exact congrArg (fun u : ZMod (p^n) →+* W n L => u a) he }

/-- The canonical equivariant Artin–Schreier–Witt difference. -/
def truncatedWittDifferenceHom (n : ℕ) : (V n) ⟶ (V n) :=
  Rep.ofHom {
    toLinearMap := truncatedWittDifference (R := L) p n
    isIntertwining' := fun g => by
      apply LinearMap.ext
      intro a
      exact truncatedWittDifference_map p n g.toRingHom a }

theorem truncatedWittPrimeRep_orbit (n : ℕ) (a : F n) :
    IsLocallyConstant (fun g : AG => (F n).ρ g a) := IsLocallyConstant.const a

variable [CharP K p]

theorem truncatedWittDifference_invariants (n : ℕ) (a : W n K) :
    (Rep.invariantsFunctor ℤ AG).map (truncatedWittDifferenceHom (K := K) (L := L) p n)
      (truncatedWittBaseInvariantsEquiv (K := K) (L := L) p n a) =
      truncatedWittBaseInvariantsEquiv (K := K) (L := L) p n (truncatedWittDifference p n a) := by
  apply Subtype.ext
  change truncatedWittDifference p n (WittPacking.map (q := p) (e := n) (algebraMap K L) a) =
    WittPacking.map (q := p) (e := n) (algebraMap K L) (truncatedWittDifference p n a)
  exact truncatedWittDifference_map p n (algebraMap K L) a

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
