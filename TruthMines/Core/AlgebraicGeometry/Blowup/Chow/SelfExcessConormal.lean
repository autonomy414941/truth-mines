/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.Chow.ZeroCodimension
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.ExcessIntersection
/-! # The excess kernel in a Cartier self-square is the actual conormal line

This comparison is intrinsic to the closed immersion. No trivialization
of its normal bundle, or choice of a generator of the global ideal, enters.
The positive conormal and the normal which enters the excess formula are dual. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TruthMines.Core.Geometry.EtaleMotives
open NormalDeformation ChangeAmbient Projectivization
namespace TruthMines.Core.AlgebraicGeometry.Blowup.Chow
universe u
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X D T : Scheme.{u}} (j : D ⟶ X) [IsClosedImmersion j] (g : T ⟶ D)
local notation "I" => j.ker
local notation "J" => j.ker.comap j
local notation "P" => (j.ker.comap j).comap g
local notation "v" => centerMap g (J)
local notation "u₁" => centerMap j (I)

/-- On a self-test the small conormal sheaf has rank zero; the actual excess
kernel therefore maps isomorphically onto the pulled-back large conormal. -/
def selfExcessConormalIso :
    (testExcessSequence g j (I)).X₁ ≅ (Scheme.Modules.pullback (P).subschemeι).obj
      ((Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback j).obj (ambientIdealModule (I)))) := by
  let hJ : LocallyRegularSequence (J) 0 := by
    rw [comap_kernel_self]
    exact locallyRegularSequence_bottom D
  let S := excessSequence j (I)
  have hh := excessSequence_shortExact j (I)
  have : IsIso S.f := hh.isIso_f_iff.mpr
    (isZero_of_rankZero (locallyFree_conormal (J) 0 hJ))
  have base : (u₁) ≫ (I).subschemeι = (J).subschemeι ≫ j := (centerCartesian j (I)).w.symm
  let e : S.X₂ ≅ (Scheme.Modules.pullback (J).subschemeι).obj
        ((Scheme.Modules.pullback j).obj (ambientIdealModule (I))) :=
    (Scheme.Modules.pullbackComp (u₁) (I).subschemeι).app _ ≪≫
      (Scheme.Modules.pullbackCongr base).app _ ≪≫
      ((Scheme.Modules.pullbackComp (J).subschemeι j).app _).symm
  have test : (v) ≫ (J).subschemeι = (P).subschemeι ≫ g := (centerCartesian g (J)).w.symm
  exact (Scheme.Modules.pullback (v)).mapIso (asIso S.f ≪≫ e) ≪≫
    (Scheme.Modules.pullbackComp (v) (J).subschemeι).app _ ≪≫
    (Scheme.Modules.pullbackCongr test).app _ ≪≫
    ((Scheme.Modules.pullbackComp (P).subschemeι g).app _).symm

/-- Intrinsic rank-one assertion on the geometric domain, not merely on the
kernel ideal's chosen presentation of the domain as a subscheme. -/
theorem immersionConormal_rankOne (h : LocallyRegularSequence (I) 1) :
    IsRankOneSchemeModule ((Scheme.Modules.pullback j).obj (ambientIdealModule (I))) := by
  let b := ZeroSection.centerIso j (I) rfl
  let m := conormalModule (I)
  let hc := (hasLocalFrames_one m).mp (locallyFree_conormal (I) 1 h)
  let e : (Scheme.Modules.pullback b.hom).obj m ≅
      (Scheme.Modules.pullback j).obj (ambientIdealModule (I)) :=
    (Scheme.Modules.pullbackComp b.hom (I).subschemeι).app _ ≪≫
    (Scheme.Modules.pullbackCongr (ZeroSection.centerIso_over j (I) rfl)).app _
  exact isRankOneSchemeModule_iso e (isRankOneSchemeModule_pullback b.hom hc)

end TruthMines.Core.AlgebraicGeometry.Blowup.Chow
end
