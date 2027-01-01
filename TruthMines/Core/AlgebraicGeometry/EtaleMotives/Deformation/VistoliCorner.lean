/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PuncturedDoubleCut
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.ProperSpecialization

/-! # The scheme-theoretic corner of the Vistoli double deformation
For closed centres A and B in one ambient scheme Z, the origin in the product
of their deformations over Z is the actual fibre product of their normal
cones. This uses the universal property of vanishing of both equations, not a
flat base change for associated graded rings. -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
open SingularTame
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {Z : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian Z]
variable (A B : Z.IdealSheafData)
local notation "pA" => globalToOriginal A
local notation "pB" => globalToOriginal B
local notation "iA" => globalConeInclusion A
local notation "iB" => globalConeInclusion B
/-- The two independent deformations over the same original ambient scheme. -/
abbrev vistoliFamily := pullback (pA) (pB)
/-- The claimed corner uses the product of the *actual* normal cones over Z. -/
abbrev vistoliCorner := pullback ((iA) ≫ (pA)) ((iB) ≫ (pB))
local notation "D" => vistoliFamily A B
local notation "C" => vistoliCorner A B
local notation "fA" => pullback.fst (pA) (pB)
local notation "fB" => pullback.snd (pA) (pB)
local notation "cA" => pullback.fst ((iA) ≫ (pA)) ((iB) ≫ (pB))
local notation "cB" => pullback.snd ((iA) ≫ (pA)) ((iB) ≫ (pB))
local notation "tA" => (fA).appTop (timeSection A)
local notation "tB" => (fB).appTop (timeSection B)
local notation "H" => jointZeroIdeal (tA) (tB)
local notation "j₀" => (H).subschemeι

private theorem noetherian_left {L R T : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian L]
    (f : L ⟶ T) (g : R ⟶ T) [LocallyOfFiniteType g] [QuasiCompact g] : _root_.AlgebraicGeometry.IsNoetherian (pullback f g) := by
  let p := pullback.fst f g
  have := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace (pullback f g : Scheme.{u}) := (quasiCompact_iff_compactSpace p).mp inferInstance
  exact {}

instance vistoliFamily_noetherian : _root_.AlgebraicGeometry.IsNoetherian (D) := noetherian_left (pA) (pB)
instance vistoliCorner_noetherian : _root_.AlgebraicGeometry.IsNoetherian (C) := noetherian_left _ _
local instance : _root_.AlgebraicGeometry.IsNoetherian (H).subscheme := noetherian_of_immersion (j₀)

def vistoliCornerInclusion : C ⟶ D := pullback.lift ((cA) ≫ (iA)) ((cB) ≫ (iB))
  (by simpa only [Category.assoc] using (pullback.condition (f := (iA) ≫ (pA)) (g := (iB) ≫ (pB))))

@[reassoc (attr := simp)] theorem vistoliCornerInclusion_fst :
    vistoliCornerInclusion A B ≫ (fA) = (cA) ≫ (iA) := pullback.lift_fst ..
@[reassoc (attr := simp)] theorem vistoliCornerInclusion_snd :
    vistoliCornerInclusion A B ≫ (fB) = (cB) ≫ (iB) := pullback.lift_snd ..

theorem cone_kernel_test {T : Scheme.{u}} (f : T ⟶ globalDeformation A) [QuasiCompact f] :
    (iA).ker ≤ f.ker ↔ f.appTop (timeSection A) = 0 := by
  rw [←coneTimeIdeal A]
  exact scalarZero_kernel_test _ _

theorem vistoliCorner_kills : (j₀).ker ≤ (vistoliCornerInclusion A B).ker := by
  apply (joint_test (tA) (tB) _).mpr
  have vanish (L : Z.IdealSheafData) : (globalConeInclusion L).appTop (timeSection L) = 0 :=
    (cone_kernel_test L _).mp le_rfl
  constructor
  · change (vistoliCornerInclusion A B ≫ (fA)).appTop (timeSection A) = 0
    rw [vistoliCornerInclusion_fst,Scheme.Hom.comp_appTop]
    change (cA).appTop ((iA).appTop _) = 0
    rw [vanish,map_zero]
  · change (vistoliCornerInclusion A B ≫ (fB)).appTop (timeSection B) = 0
    rw [vistoliCornerInclusion_snd,Scheme.Hom.comp_appTop]
    change (cB).appTop ((iB).appTop _) = 0
    rw [vanish,map_zero]

def vistoliZeroToConeLeft : (H).subscheme ⟶ globalNormalCone A :=
  IsClosedImmersion.lift (iA) ((j₀) ≫ (fA)) ((cone_kernel_test A _).mpr
    (((joint_test (tA) (tB) (j₀)).mp le_rfl).1))

def vistoliZeroToConeRight : (H).subscheme ⟶ globalNormalCone B :=
  IsClosedImmersion.lift (iB) ((j₀) ≫ (fB)) ((cone_kernel_test B _).mpr
    (((joint_test (tA) (tB) (j₀)).mp le_rfl).2))

@[reassoc (attr := simp)] theorem vistoliZeroToConeLeft_fac : vistoliZeroToConeLeft A B ≫ (iA) = (j₀) ≫ (fA) :=
  IsClosedImmersion.lift_fac ..
@[reassoc (attr := simp)] theorem vistoliZeroToConeRight_fac : vistoliZeroToConeRight A B ≫ (iB) = (j₀) ≫ (fB) :=
  IsClosedImmersion.lift_fac ..

def vistoliZeroToCorner : (H).subscheme ⟶ C :=
  pullback.lift (vistoliZeroToConeLeft A B) (vistoliZeroToConeRight A B) (by
    simp only [vistoliZeroToConeLeft_fac_assoc,vistoliZeroToConeRight_fac_assoc,Category.assoc,pullback.condition])

@[reassoc (attr := simp)] theorem vistoliZeroToCorner_over :
    vistoliZeroToCorner A B ≫ vistoliCornerInclusion A B = (j₀) := by
  apply pullback.hom_ext
  · simp [vistoliZeroToCorner,-Category.comp_id]
  · simp [vistoliZeroToCorner,-Category.comp_id]

/-- Identification of the simultaneous-zero scheme with the fibre product of
normal cones, including all nonreduced structure. -/
def vistoliCornerIso : C ≅ (H).subscheme where
  hom := IsClosedImmersion.lift (j₀) (vistoliCornerInclusion A B) (vistoliCorner_kills A B)
  inv := vistoliZeroToCorner A B
  hom_inv_id := by
    apply pullback.hom_ext
    · apply (cancel_mono (iA)).mp; simp [vistoliZeroToCorner]
    · apply (cancel_mono (iB)).mp; simp [vistoliZeroToCorner]
  inv_hom_id := by apply (cancel_mono (j₀)).mp; simp

@[reassoc (attr := simp)] theorem vistoliCornerIso_over :
    (vistoliCornerIso A B).hom ≫ (j₀) = vistoliCornerInclusion A B := IsClosedImmersion.lift_fac ..

instance : IsClosedImmersion (vistoliCornerInclusion A B) := by
  rw [←vistoliCornerIso_over]; infer_instance

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation