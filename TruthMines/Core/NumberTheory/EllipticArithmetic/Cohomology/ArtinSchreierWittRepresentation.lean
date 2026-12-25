/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ArtinSchreierWittTruncation
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.NativeContinuousLongExact
public import TruthMines.Core.NumberTheory.Arith.Galois

/-!
# The discrete Galois module of truncated Witt vectors

The true truncated Witt-vector filtration is equivariant for the native
Krull Galois action, with locally constant orbits.
-/

@[expose] public noncomputable section

open CategoryTheory Filter
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

open TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Marginal

set_option backward.isDefEq.respectTransparency false

variable (p : ℕ) [Fact p.Prime]
variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsGalois K L]

local notation "AG" => (L ≃ₐ[K] L)
local notation "W" => TruncatedWittVector p

/-- The actual coordinatewise Galois action on length-n Witt vectors. -/
def truncatedWittGaloisAction (n : ℕ) : Representation ℤ AG (W n L) where
  toFun g := (WittPacking.map (q := p) (e := n) g.toRingHom).toAddMonoidHom.toIntLinearMap
  map_one' := by
    ext x i
    change (WittPacking.map (q := p) (e := n) (1 : AG).toRingHom x).coeff i = x.coeff i
    rw [WittPacking.coeff_map]
    rfl
  map_mul' g h := by
    ext x i
    change (WittPacking.map (q := p) (e := n) (g*h).toRingHom x).coeff i =
      (WittPacking.map (q := p) (e := n) g.toRingHom
        (WittPacking.map (q := p) (e := n) h.toRingHom x)).coeff i
    rw [WittPacking.coeff_map,WittPacking.coeff_map,WittPacking.coeff_map]
    rfl

abbrev truncatedWittGaloisRep (n : ℕ) : Rep.{0,0,0} ℤ AG :=
  Rep.of (truncatedWittGaloisAction (K := K) (L := L) p n)

local notation "B" => Rep.ofAlgebraAut K L
local notation "V" n => truncatedWittGaloisRep (K := K) (L := L) p n

theorem truncatedWittGaloisRep_orbit (n : ℕ) (a : V n) :
    IsLocallyConstant (fun g : AG => (V n).ρ g a) := by
  change W n L at a
  change IsLocallyConstant (fun g : AG => WittPacking.map (q := p) (e := n) g.toRingHom a)
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro g
  have h : ∀ᶠ h : AG in nhds g, ∀ i : Fin n, h (a.coeff i) = g (a.coeff i) := by
    apply Filter.eventually_all.2
    intro i
    exact eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic (a.coeff i)) g
  filter_upwards [h] with h hh
  ext i
  rw [WittPacking.coeff_map,WittPacking.coeff_map]
  change h (a.coeff i) = g (a.coeff i)
  exact hh i

/-- Equivariant Verschiebung on the actual additive Witt modules. -/
def truncatedWittVerschiebungHom (n : ℕ) : (V n) ⟶ (V (n+1)) :=
  Rep.ofHom {
    toLinearMap := (truncatedVerschiebung (p := p) (R := L) n).toIntLinearMap
    isIntertwining' := fun g => by
      apply LinearMap.ext
      intro a
      exact (truncatedWittMap_verschiebung n g.toRingHom a).symm }

/-- The equivariant first coordinate map onto the additive field. -/
def truncatedWittFirstCoeffHom (n : ℕ) : (V (n+1)) ⟶ B :=
  Rep.ofHom {
    toLinearMap := (truncatedFirstCoeff (p := p) (R := L) n).toAddMonoidHom.toIntLinearMap
    isIntertwining' := fun g => by
      apply LinearMap.ext
      intro a
      exact truncatedWittMap_firstCoeff n g.toRingHom a }

/-- The actual length filtration, with Verschiebung and first coordinate. -/
def truncatedWittFiltration (n : ℕ) : ShortComplex (Rep ℤ AG) :=
  ShortComplex.mk (truncatedWittVerschiebungHom (K := K) (L := L) p n)
    (truncatedWittFirstCoeffHom (K := K) (L := L) p n) (by
      apply Rep.hom_ext
      apply DFunLike.ext
      intro a
      change truncatedFirstCoeff n (truncatedVerschiebung (p := p) (R := L) n a) = 0
      rfl)

theorem truncatedWittFiltration_shortExact (n : ℕ) :
    (truncatedWittFiltration (K := K) (L := L) p n).ShortExact := by
  let S := truncatedWittFiltration (K := K) (L := L) p n
  refine ShortComplex.ShortExact.mk'
    ((forget₂ (Rep ℤ AG) (ModuleCat ℤ)).reflects_exact_of_faithful S ?_) ?_ ?_
  · apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
    exact truncatedVerschiebung_exact (p := p) (R := L) n
  · exact (Rep.mono_iff_injective _).2 (truncatedVerschiebung_injective (p := p) (R := L) n)
  · exact (Rep.epi_iff_surjective _).2 (truncatedFirstCoeff_surjective (p := p) (R := L) n)

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
