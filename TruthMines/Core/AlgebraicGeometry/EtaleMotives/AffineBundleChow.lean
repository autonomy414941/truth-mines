/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FlatPullComposition
public import Mathlib.AlgebraicGeometry.AffineSpace

/-! # Pullback by the genuine affine-space bundle

The fibres are identified over their actual point fields with the spectrum
of the polynomial algebra in r independent variables. Thus the Chow map's
degree is proved, not supplied as a dimension hypothesis.
-/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Algebra Cardinal
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {k : Type u} [Field k] (n : Type u) [Finite n] (X : Scheme.{u})

set_option backward.isDefEq.respectTransparency.types false in
/-- The scheme fibre of the affine-space bundle is the actual polynomial
spectrum over the point residue field. -/
def affineBundleFiberIso (x : X) :
    Spec (.of (MvPolynomial n (X.residueField x))) ≅ (𝔸(n; X) ↘ X).fiber x :=
  (AffineSpace.SpecIso n (X.residueField x)).symm ≪≫
    (AffineSpace.isPullback_map (n := n) (X.fromSpecResidueField x)).isoPullback

set_option backward.isDefEq.respectTransparency.types false in
theorem affineBundleFiberIso_over (x : X) :
    (affineBundleFiberIso n X x).hom ≫ (𝔸(n; X) ↘ X).fiberToSpecResidueField x =
      Spec.map (CommRingCat.ofHom (MvPolynomial.C : X.residueField x →+* MvPolynomial n (X.residueField x))) := by
  let s := AffineSpace.isPullback_map (n := n) (X.fromSpecResidueField x)
  change ((AffineSpace.SpecIso n (X.residueField x)).inv ≫ s.isoPullback.hom) ≫ pullback.snd _ _ = _
  rw [Category.assoc,s.isoPullback_hom_snd,AffineSpace.SpecIso_inv_over]

set_option backward.isDefEq.respectTransparency.types false in
/-- The canonical residue-field dimension function computes pure relative
dimension exactly on every fibre of affine space, over any base scheme. -/
theorem affineBundle_pureDimension : FibersOfPureDimension (𝔸(n; X) ↘ X) (Nat.card n) := by
  intro x z
  let K := X.residueField x
  let R := MvPolynomial n K
  let e := affineBundleFiberIso n X x
  let w := e.inv z.val
  let b := (𝔸(n; X) ↘ X).fiberToSpecResidueField x
  have hw : w ∈ genericPoints (Spec (.of R)) :=
    (mem_genericPoints_iff_coheight_zero w).mpr ((coheight_zero_image_iff e.inv z.val).mpr
      (coheight_eq_zero_of_component_generic z.prop))
  have hgen : w = genericPoint (Spec (.of R)) := by simpa [genericPoints_eq_singleton] using hw
  have hz : e.hom w = z.val := congrArg (fun b : (𝔸(n; X) ↘ X).fiber x ⟶ _ ↦ b z.val) e.inv_hom_id
  have he : pointTranscendenceDegree b z.val = trdeg K R := by
    calc
      _ = pointTranscendenceDegree (e.hom ≫ b) w := hz ▸ pointTranscendenceDegree_open e.hom b w
      _ = pointTranscendenceDegree (Spec.map (CommRingCat.ofHom (algebraMap K R))) w :=
        congrArg (fun g ↦ pointTranscendenceDegree g w) (affineBundleFiberIso_over n X x)
      _ = trdeg K R := hgen ▸ affine_generic_trdeg R
  have hr : (trdeg K R).toNat = Nat.card n := by
    rw [show trdeg K R = _ from MvPolynomial.trdeg_of_isDomain (ι := n) (S := K),Cardinal.toNat_lift]
    rfl
  exact (congrArg (fun c : Cardinal ↦ (c.toNat : ℤ)) he).trans (congrArg (Nat.cast : ℕ → ℤ) hr)

variable {X} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f]

/-- The flat pullback by the Mathlib affine-space bundle on the very same
integer Chow groups as localization and exterior product. -/
def chowAffinePull (p : ℤ) :
    letI := noetherianOverField f
    letI := noetherianOverField ((𝔸(n; X) ↘ X) ≫ f)
    ChowGroup (.ofField f) p →+ ChowGroup (.ofField ((𝔸(n; X) ↘ X) ≫ f)) (p+Nat.card n) :=
  letI := noetherianOverField f
  letI := noetherianOverField ((𝔸(n; X) ↘ X) ≫ f)
  chowFlatPull (𝔸(n; X) ↘ X) f (affineBundle_pureDimension n X) p

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
