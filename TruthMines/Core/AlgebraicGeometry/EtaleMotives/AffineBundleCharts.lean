/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.AffineChowGeneration
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FlatChowCoverDescent

/-! # Relative affine-space charts on arbitrary scheme morphisms

A chart means that the square with the actual relative affine scheme is
Cartesian. No linear transition functions, section, or chosen coordinates
on the whole bundle are required.
-/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {T Y Z : Scheme.{u}} (n : Type u) (j : T ⟶ Y)

/-- A genuine local trivialization of a scheme over an open subset of the base. -/
def HasAffineSpaceChart (U : Y.Opens) : Prop :=
  ∃ l : 𝔸(n; U.toScheme) ⟶ T, IsPullback l (𝔸(n; U.toScheme) ↘ U.toScheme) j U.ι

/-- Affine-space charts are preserved by every change of base; the change
of base need not be flat or reduced. -/
theorem HasAffineSpaceChart.baseChange (i : Z ⟶ Y) (U : Y.Opens) (h : HasAffineSpaceChart n j U) :
    HasAffineSpaceChart n (pullback.snd j i) (i ⁻¹ᵁ U) := by
  obtain ⟨l,hl⟩ := h
  let W := i ⁻¹ᵁ U
  let g := i ∣_ U
  let a := AffineSpace.map n g ≫ l
  let q := 𝔸(n; W.toScheme) ↘ W.toScheme
  have H : IsPullback a q j (W.ι ≫ i) := by
    rw [← morphismRestrict_ι i U]
    exact (AffineSpace.isPullback_map (n := n) g).paste_horiz hl
  have he : a ≫ j = (q ≫ W.ι) ≫ i := H.w.trans (Category.assoc ..).symm
  let L := pullback.lift a (q ≫ W.ι) he
  refine ⟨L,?_⟩
  apply IsPullback.of_right (h₁₂ := pullback.fst j i) _ (pullback.lift_snd ..) (IsPullback.of_hasPullback j i)
  rw [show L ≫ pullback.fst j i = a from pullback.lift_fst ..]
  exact H

/-- On a chart, the Cartesian restriction is actually isomorphic to affine
space over the restricted base, and its Chow groups are generated accordingly. -/
theorem HasAffineSpaceChart.generated {k : Type u} [Field k] [Finite n] (U : Y.Opens)
    (h : HasAffineSpaceChart n j U) (f : U.toScheme ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    [_root_.AlgebraicGeometry.IsNoetherian U.toScheme] [LocallyOfFiniteType j] [QuasiCompact j]
    [_root_.AlgebraicGeometry.IsNoetherian (pullback j U.ι : Scheme.{u})] :
    ChowGenerated (pullback.snd j U.ι) f (Nat.card n) := by
  obtain ⟨l,H⟩ := h
  haveI := noetherian_affineSpace n U.toScheme
  let e := H.isoPullback.symm
  have he : e.hom ≫ (𝔸(n; U.toScheme) ↘ U.toScheme) = pullback.snd j U.ι := H.isoPullback_inv_snd
  exact ChowGenerated.congr (a := e.hom ≫ (𝔸(n; U.toScheme) ↘ U.toScheme)) f he rfl
    (ChowGenerated.iso_comp e (𝔸(n; U.toScheme) ↘ U.toScheme) f (chowGenerated_affineSpace n f))

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
