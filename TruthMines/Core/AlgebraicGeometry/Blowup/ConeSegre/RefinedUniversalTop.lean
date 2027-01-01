/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.RefinedSegreComputation
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.RefinedProjectiveEmbedding
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.UniversalNormalQuotient

/-! # Fulton’s universal-quotient computation of a refined intersection

Proposition 6.1(b), using the kernel in the quotient-line convention
(the dual of the universal quotient in the line convention). Its signed
top Chern class is evaluated on the pushed fundamental class of the
genuine compactification, with all generic lengths. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TruthMines.Core.AlgebraicGeometry.EtaleMotives ProjectiveSpace Projectivization Projectivization.Relative NormalDeformation
namespace TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
universe u
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
variable {X Y : Scheme.{u}} (f : Y ⟶ X) (I : X.IdealSheafData) (c : ℕ) (h : LocallyRegularSequence I c)
variable {K : Type u} [Field K] (s : Y ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
variable [IsAffineHom (pullback.diagonal (terminal.from I.subscheme))]
local notation "J" => I.comap f
local notation "F" => pulledConormal f I
local notation "hf" => pulledFrames f I c h
local notation "π" => VectorTotalSpace.completionProjection F c hf
local notation "A" => VectorTotalSpace.augmented F
local notation "ha" => VectorTotalSpace.augmented_hasLocalFrames F c hf
local notation "sZ" => (J).subschemeι ≫ s
local notation "sP" => π ≫ sZ
local notation "sD" => exceptionalToOldCenter J ≫ sZ
local notation "H" => isPolarizedBundle A c ha sZ
local notation "γ" => completedRefinedCone f I c h
local notation "S" => kernelSequence (tautologicalQuotient A (c+1) ha)
local notation "hK" => tautologicalKernelFrames A c ha

/-- The pure-dimensional fundamental class may be evaluated on the actual
projective completion with a single top Chern operation. The preceding
closed-embedding theorem identifies its push as a fundamental class on the
ambient projective normal bundle whenever both schemes are over the field. -/
theorem refinedGysin_fundamental_universal_top {d : ℕ} (hp : PureFieldDimension s d) (p : ℤ) (hd : p+c=d) :
    letI := noetherianOverField s
    letI := noetherianOverField sZ
    letI : (J).subscheme.IsSeparated := ⟨by rw [←terminal.comp_from sZ]; infer_instance⟩
    letI := completionProper J
    letI : IsProper π := ((H).proper_flat _ _ _ _ _).1
    letI := noetherianOverField sP
    letI := noetherianOverField sD
    letI := completedRefinedCone_proper f I c h s
    let e := (Category.assoc ..).symm.trans (completedRefinedCone_toCenter f I c h =≫ sZ)
    refinedGysin f I c h s p (fieldFundamentalFamily s (p+c)) =
      Graded.push π sZ sP rfl (((-1:ℤ)^c) • chowChernFamily (S).X₁ sP c hK c
        (Graded.push γ sP sD e (fieldFundamentalFamily sD))) p := by
  classical
  let := noetherianOverField s
  let := noetherianOverField sZ
  let : (J).subscheme.IsSeparated := ⟨by rw [←terminal.comp_from sZ]; infer_instance⟩
  let := completionProper J
  let : IsProper π := ((H).proper_flat _ _ _ _ _).1
  let := noetherianOverField sP
  let := noetherianOverField sD
  let := completedRefinedCone_proper f I c h s
  intro e
  rw [refinedGysin_fundamental_segre f I c h s hp p hd,
    push_signed_universal_kernel F c hf sZ (Graded.push γ sP sD e (fieldFundamentalFamily sD))]
  simp only [Finset.sum_apply,Pi.smul_apply]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  rw [pushed_normal_cone_moment f I c h s]
  apply chowChernFamily_at_congr
  have eq : p+(i.val:ℤ)=(d:ℤ)-((c-i.val:ℕ):ℤ) := by have := i.isLt; omega
  rw [eq,segreClass_pure_component J s hp]
omit [IsAffineHom (pullback.diagonal (terminal.from I.subscheme))] in
/-- The embedded-cone version over a field.  The cycle on the projective
bundle is that of the actual closed subscheme cut out by the kernel of the
comparison, including all of its scheme-theoretic multiplicities. -/
theorem refinedGysin_embedded_universal_top (t : X ⟶ Spec (.of K)) [IsSeparated t]
    (et : f ≫ t = s) {d : ℕ} (hp : PureFieldDimension s d) (p : ℤ) (hd : p+c=d) :
    letI := noetherianOverField s
    letI := noetherianOverField sZ
    letI : (J).subscheme.IsSeparated := ⟨by rw [←terminal.comp_from sZ]; infer_instance⟩
    letI : IsProper π := ((H).proper_flat _ _ _ _ _).1
    letI := noetherianOverField sP
    refinedGysin f I c h s p (fieldFundamentalFamily s (p+c)) =
      Graded.push π sZ sP rfl (((-1:ℤ)^c) • chowChernFamily (S).X₁ sP c hK c
        (fieldClosedFundamentalFamily sP (γ).ker)) p := by
  let := noetherianOverField s
  let := noetherianOverField sZ
  let : I.subscheme.IsSeparated := ⟨by rw [←terminal.comp_from (I.subschemeι ≫ t)]; infer_instance⟩
  let : (J).subscheme.IsSeparated := ⟨by rw [←terminal.comp_from sZ]; infer_instance⟩
  let := completionProper J
  let : IsProper π := ((H).proper_flat _ _ _ _ _).1
  let := noetherianOverField sP
  let := noetherianOverField sD
  let := completedRefinedCone_closed_overField f I c h s t et
  have compare {B T : Scheme.{u}} (j : B ⟶ T) [IsClosedImmersion j]
      (t₀ : T ⟶ Spec (.of K)) [LocallyOfFiniteType t₀] [QuasiCompact t₀]
      (s₀ : B ⟶ Spec (.of K)) [LocallyOfFiniteType s₀] [QuasiCompact s₀] (e : j ≫ t₀ = s₀) :
      letI := noetherianOverField t₀
      letI := noetherianOverField s₀
      Graded.push j t₀ s₀ e (fieldFundamentalFamily s₀) = fieldClosedFundamentalFamily t₀ j.ker := by
    subst s₀
    exact closedPush_fundamentalFamily j t₀
  rw [refinedGysin_fundamental_universal_top f I c h s hp p hd, compare γ sP sD]

end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
end
