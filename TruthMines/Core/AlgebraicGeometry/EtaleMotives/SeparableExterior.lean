/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FundamentalExterior
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Finite separable products over a separably closed field
In contrast to a purely inseparable self-product, splitting a finite
separable field extension gives exactly its degree many points, each
with multiplicity one in the exterior cycle. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module IsLocalRing TopologicalSpace
open scoped TensorProduct Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable (k Ω L : Type u) [Field k] [Field Ω] [Field L] [Algebra k Ω] [Algebra k L]
    [IsSepClosed Ω] [FiniteDimensional k L] [Algebra.IsSeparable k L]

/-- The point count is the degree of the finite extension. -/
theorem separable_splitProduct_card :
    Nat.card (pullback (Spec.map (CommRingCat.ofHom (algebraMap k Ω))) (Spec.map (CommRingCat.ofHom (algebraMap k L))) : Scheme.{u}) =
      finrank k L := by
  let B := Ω ⊗[k] L
  let : Algebra.FormallyEtale k L := Algebra.FormallyEtale.of_isSeparable k L
  let : Algebra.FormallyEtale Ω B := inferInstanceAs (Algebra.FormallyEtale Ω (Ω ⊗[k] L))
  let : IsArtinianRing B := isArtinian_of_tower Ω inferInstance
  let := Fintype.ofFinite (PrimeSpectrum B)
  let e := Algebra.FormallyEtale.equivPiOfIsSepClosed Ω B
  have h := e.toLinearEquiv.finrank_eq
  rw [Module.finrank_pi] at h
  rw [Nat.card_congr (pullbackSpecIso k Ω L).hom.homeomorph.toEquiv]
  change Nat.card (PrimeSpectrum B) = finrank k L
  rw [Nat.card_eq_fintype_card,← h,Module.finrank_baseChange]

omit [IsSepClosed Ω] in
/-- Every component carries multiplicity one in the true exterior
cycle; the preceding point-count theorem does not discard any component. -/
theorem separable_splitProduct_exterior
    [_root_.AlgebraicGeometry.IsNoetherian (pullback (Spec.map (CommRingCat.ofHom (algebraMap k Ω))) (Spec.map (CommRingCat.ofHom (algebraMap k L))))]
    (z : (pullback (Spec.map (CommRingCat.ofHom (algebraMap k Ω))) (Spec.map (CommRingCat.ofHom (algebraMap k L))) : Scheme.{u})) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap k Ω))
    let g := Spec.map (CommRingCat.ofHom (algebraMap k L))
    exteriorCycle f g (fundamentalCycle (Spec (.of Ω))) (fundamentalCycle (Spec (.of L))) z = 1 := by
  let B := Ω ⊗[k] L
  let e := pullbackSpecIso k Ω L
  let p : PrimeSpectrum B := e.hom z
  let : Algebra.FormallyEtale k L := Algebra.FormallyEtale.of_isSeparable k L
  let : Algebra.FormallyEtale Ω B := inferInstanceAs (Algebra.FormallyEtale Ω (Ω ⊗[k] L))
  let : IsArtinianRing B := isArtinian_of_tower Ω inferInstance
  let : IsReduced B := Algebra.FormallyUnramified.isReduced_of_field Ω B
  let T := Localization.AtPrime p.asIdeal
  have hT : IsField T := IsArtinianRing.isField_of_isReduced_of_isLocalRing T
  have hloc : length T T = 1 := by
    let _ := hT.toField
    exact Module.length_eq_one T T
  have h₁ := length_of_ringEquiv (asIso (e.hom.stalkMap z)).commRingCatIsoToRingEquiv
  have h₂ := length_of_ringEquiv (Spec.stalkIso (CommRingCat.of B) p).commRingCatIsoToRingEquiv
  have h := h₁.symm.trans (h₂.trans hloc)
  have hg := generic_of_stalk_length_finite z (h ▸ ENat.one_ne_top)
  dsimp only
  rw [exteriorCycle_fundamental_pair,fundamentalCycle_apply,ite_eq_left hg]
  simp [genericMultiplicity,h]

/-- In particular the real product of two complex points is two points,
not one geometrically irreducible copy. -/
theorem real_complex_selfProduct_two_points :
    Nat.card (pullback (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))) (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))) : Scheme.{0}) = 2 :=
  (separable_splitProduct_card ℝ ℂ ℂ).trans Complex.finrank_real_complex

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
