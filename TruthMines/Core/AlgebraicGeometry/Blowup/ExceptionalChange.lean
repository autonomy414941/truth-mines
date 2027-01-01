/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.Blowup.ExceptionalTwistDescent
public import TruthMines.Core.AlgebraicGeometry.Blowup.Functorial
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.BundleQuotientKernelRank
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.ConormalSurjection
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorSheafLineFiltration

/-! # Arbitrary base change of the exceptional divisor and its invertible ideal -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
namespace TruthMines.Core.AlgebraicGeometry.Blowup
universe u
variable {X Y : Scheme.{u}} (I : X.IdealSheafData) (f : Y ⟶ X)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "J" => I.comap f
local notation "a" => baseChangeMap I f
local notation "b" => ChangeAmbient.centerMap f I

def exceptionalChange : exceptional J ⟶ exceptional I := by
  refine pullback.lift (divisorInBlowup J ≫ a) (divisorOverCenter J ≫ b) ?_
  calc
    (divisorInBlowup J ≫ a) ≫ projection I = (divisorInBlowup J ≫ projection J) ≫ f := by
      simp only [Category.assoc,baseChangeMap_projection]
    _ = (divisorOverCenter J ≫ (J).subschemeι) ≫ f := by
      rw [show divisorInBlowup J ≫ projection J = _ from pullback.condition]
    _ = (divisorOverCenter J ≫ b) ≫ I.subschemeι := by
      simp only [Category.assoc,(ChangeAmbient.centerCartesian f I).w]

@[reassoc] theorem exceptionalChange_inBlowup :
    exceptionalChange I f ≫ divisorInBlowup I = divisorInBlowup J ≫ a := pullback.lift_fst ..
@[reassoc] theorem exceptionalChange_overCenter :
    exceptionalChange I f ≫ divisorOverCenter I = divisorOverCenter J ≫ b := pullback.lift_snd ..

theorem exceptionalChange_cartesian :
    IsPullback (exceptionalChange I f) (divisorInBlowup J) (divisorInBlowup I) a := by
  apply IsPullback.of_right (t := (IsPullback.of_hasPullback (projection I) I.subschemeι).flip)
  · rw [exceptionalChange_overCenter,baseChangeMap_projection]
    exact (IsPullback.of_hasPullback (projection J) (J).subschemeι).flip.paste_horiz
      (ChangeAmbient.centerCartesian f I).flip
  · exact exceptionalChange_inBlowup I f

theorem exceptionalChange_overCenter_cartesian [Flat f] :
    IsPullback (exceptionalChange I f) (divisorOverCenter J) (divisorOverCenter I) b := by
  apply IsPullback.of_right (t := (IsPullback.of_hasPullback (projection I) I.subschemeι))
  · rw [exceptionalChange_inBlowup, (ChangeAmbient.centerCartesian f I).w.symm]
    exact (IsPullback.of_hasPullback (projection J) (J).subschemeι).paste_horiz (flat_base_change I f)
  · exact exceptionalChange_overCenter I f

open TruthMines.Core.AlgebraicGeometry.EtaleMotives Projectivization

theorem iso_of_epi_equal_frames {T : Scheme.{u}} {P Q : T.Modules} (g : P ⟶ Q) [Epi g]
    (r : ℕ) (hp : HasLocalFrames P r) (hq : HasLocalFrames Q r) : IsIso g := by
  have h0 : HasLocalFrames (kernel g : T.Modules) 0 := Quotient.kernel_hasLocalFrames g hp hq
  have : Mono g := (Preadditive.mono_iff_isZero_kernel g).mpr (isZero_of_rankZero h0)
  exact isIso_of_mono_of_epi g

theorem baseChangeExceptionalKer :
    (divisorInBlowup I).ker.comap a = (divisorInBlowup J).ker := by
  rw [divisorInBlowup_ker, ← Scheme.IdealSheafData.comap_comp,baseChangeMap_projection,
    Scheme.IdealSheafData.comap_comp, divisorInBlowup_ker]

/-- Arbitrary base change preserves the positive twisting line along its
canonical blowup map, including nonflat maps for which the blowups themselves
do not form a Cartesian square. -/
def baseChangeReesLine : (Scheme.Modules.pullback a).obj (reesTwist I 1) ≅ reesTwist J 1 := by
  let M := (divisorInBlowup I).ker
  have hm : IsRankOneSchemeModule (ambientIdealModule (M.comap a)) := by
    rw [show M.comap a = _ from baseChangeExceptionalKer I f]
    exact exceptionalIdeal_isLine J
  have : IsIso (ChangeAmbient.pullAmbientIdeal a M) := iso_of_epi_equal_frames _ 1
    ((hasLocalFrames_one _).mpr (isRankOneSchemeModule_pullback a (exceptionalIdeal_isLine I)))
    ((hasLocalFrames_one _).mpr hm)
  exact (Scheme.Modules.pullback a).mapIso (exceptionalIdealLineIso I) ≪≫ asIso (ChangeAmbient.pullAmbientIdeal a M) ≪≫
    eqToIso (congrArg ambientIdealModule (baseChangeExceptionalKer I f)) ≪≫ (exceptionalIdealLineIso J).symm
@[reassoc] theorem exceptionalTransport_inBlowup {Y : Scheme.{u}} {L M : Y.IdealSheafData} (e : L=M) :
    (eqToIso (congrArg exceptional e)).hom ≫ divisorInBlowup M =
      divisorInBlowup L ≫ (eqToIso (congrArg scheme e)).hom := by
  subst M
  simp

@[reassoc] theorem exceptionalTransport_overCenter {Y : Scheme.{u}} {L M : Y.IdealSheafData} (e : L=M) :
    (eqToIso (congrArg exceptional e)).hom ≫ divisorOverCenter M =
      divisorOverCenter L ≫ (eqToIso (congrArg Scheme.IdealSheafData.subscheme e)).hom := by
  subst M
  simp

theorem exceptionalChangeFlatTransport {B : Y.IdealSheafData} (e : B=J) [Flat f] :
    IsPullback ((eqToIso (congrArg exceptional e)).hom ≫ exceptionalChange I f)
      (divisorOverCenter B) (divisorOverCenter I)
      ((eqToIso (congrArg Scheme.IdealSheafData.subscheme e)).hom ≫ ChangeAmbient.centerMap f I) := by
  subst B
  simpa using exceptionalChange_overCenter_cartesian I f

@[reassoc] theorem transportedCenter_over {B : Y.IdealSheafData} (e : B=J) :
    ((eqToIso (congrArg Scheme.IdealSheafData.subscheme e)).hom ≫ ChangeAmbient.centerMap f I) ≫ I.subschemeι =
      B.subschemeι ≫ f := by
  subst B
  simp

end TruthMines.Core.AlgebraicGeometry.Blowup
end
