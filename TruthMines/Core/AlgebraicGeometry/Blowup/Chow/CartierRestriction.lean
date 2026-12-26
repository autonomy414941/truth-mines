/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.Chow.CartierSelfTest

/-! # Restriction along a Cartier divisor on the blowup

The map is the regular-immersion Gysin, transported from the subscheme
of the kernel to the geometric domain of the closed immersion. Its value
on a class pushed out of the divisor is the negative conormal action. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TruthMines.Core.Geometry.EtaleMotives
open NormalDeformation ChangeAmbient Projectivization ChowPush
namespace TruthMines.Core.AlgebraicGeometry.Blowup.Chow
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] NormalDeformation.centerNoetherian NormalDeformation.bundleNoetherian
variable {k : Type u} [Field k] {X D : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X]
  [_root_.AlgebraicGeometry.IsNoetherian D] (j : D ⟶ X) [IsClosedImmersion j]
  (h : LocallyRegularSequence j.ker 1) (s : X ⟶ Spec (.of k))
  [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]

omit [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian D]
    [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s] in
/-- The inverse of the kernel-image comparison respects the structure morphisms. -/
theorem divisorIso_field : (ZeroSection.centerIso j j.ker rfl).inv ≫ j ≫ s = j.ker.subschemeι ≫ s := by
  let e := ZeroSection.centerIso j j.ker rfl
  have w : e.hom ≫ j.ker.subschemeι = j := ZeroSection.centerIso_over j j.ker rfl
  calc
    _ = e.inv ≫ (e.hom ≫ j.ker.subschemeι) ≫ s :=
      congrArg (fun f : D ⟶ X ↦ e.inv ≫ f ≫ s) w.symm
    _ = _ := by rw [Category.assoc,e.inv_hom_id_assoc]

/-- Restriction on Chow groups from the ambient scheme to the geometric Cartier divisor. -/
def divisorRestriction (p : ℤ) : ChowGroup (.ofField s) (p+1) →+ ChowGroup (.ofField (j ≫ s)) p :=
  (properChowPushOver (ZeroSection.centerIso j j.ker rfl).inv (j ≫ s) _ (divisorIso_field j s) p).comp
    (gysinOnAt (𝟙 X) j.ker j.ker j.ker.comap_id.symm 1 h s p (p+1) (by norm_num))

local notation "K₀" => (j.ker.comap j).comap (𝟙 D)

private def selfModelPush (p : ℤ) : ChowGroup (.ofField (j ≫ s)) (p+1) →+ ChowGroup (.ofField (j ≫ s)) p :=
  (properChowPush (K₀).subschemeι (j ≫ s) p).comp
    (gysinOnAt (𝟙 D ≫ j) j.ker (K₀) (j.ker.comap_comp (𝟙 D) j).symm
      1 h (j ≫ s) p (p+1) (by norm_num))

private theorem selfModel_covariance (p : ℤ) (a : ChowGroup (.ofField (j ≫ s)) (p+1)) :
    selfModelPush j h s p a = divisorRestriction j h s p (properChowPush j s (p+1) a) := by
  let I := j.ker
  let L := (I.comap j).comap (𝟙 D)
  let e := ZeroSection.centerIso j I rfl
  have eb : L = ⊥ := by
    change (j.ker.comap j).comap (𝟙 D) = ⊥
    rw [comap_kernel_self, Scheme.IdealSheafData.comap_bot]
  let : IsIso L.subschemeι := (Scheme.isIso_subschemeι_iff_eq_bot L).mpr eb
  let i := L.subschemeι ≫ e.hom
  have hv : j ≫ 𝟙 X = 𝟙 D ≫ j := by simp
  have wi : i ≫ I.subschemeι = L.subschemeι ≫ j := by simp [i,e]
  have sq : (asIso L.subschemeι).hom ≫ 𝟙 D = i ≫ e.symm.hom := by simp [i]
  have g := proper_gysinOnAt_models j (𝟙 X) (𝟙 D ≫ j) hv I I L I.comap_id.symm
    (I.comap_comp (𝟙 D) j).symm 1 h s (j ≫ s) rfl (j ≫ s) (j ≫ s)
    (asIso L.subschemeι) e.symm rfl (divisorIso_field j s) (𝟙 D) (Category.id_comp _) i wi sq
    p (p+1) (by norm_num) a
  have cancel := DFunLike.congr_fun (properChowPush_id (j ≫ s) p) (selfModelPush j h s p a)
  exact cancel.symm.trans g

private theorem selfModel_value (p : ℤ) (a : ChowGroup (.ofField (j ≫ s)) (p+1)) :
    selfModelPush j h s p a = -separatedChowCap (j ≫ s) p (immersionConormal_rankOne j h) a := by
  let I := j.ker
  let L := (I.comap j).comap (𝟙 D)
  have main (t : ℤ) (et : t=(p+1)-1) (et' : (p+1)=t+1) :
      properChowPush L.subschemeι (j ≫ s) t
        (gysinOnAt (𝟙 D ≫ j) I L (I.comap_comp (𝟙 D) j).symm 1 h (j ≫ s) t (p+1) (by omega) a) =
      -separatedChowCap (j ≫ s) t (immersionConormal_rankOne j h)
        (cast (congrArg (ChowGroup (.ofField (j ≫ s))) et') a) := by
    subst t
    have z := divisor_self_test j (𝟙 D) h (j ≫ s) (p+1) (p+1) rfl a
    rw [separatedChowCap_iso (j ≫ s) ((p+1)-1) ((Scheme.Modules.pullbackId D).app _)
      (isRankOneSchemeModule_pullback (𝟙 D) (immersionConormal_rankOne j h))
      (immersionConormal_rankOne j h)] at z
    exact z
  exact main p (by omega) rfl

/-- Self-intersection on every integral Chow class, without choosing a
trivialization of the conormal line. -/
theorem divisorRestriction_push (p : ℤ) (a : ChowGroup (.ofField (j ≫ s)) (p+1)) :
    divisorRestriction j h s p (properChowPush j s (p+1) a) =
      -separatedChowCap (j ≫ s) p (immersionConormal_rankOne j h) a :=
  (selfModel_covariance j h s p a).symm.trans (selfModel_value j h s p a)

end TruthMines.Core.AlgebraicGeometry.Blowup.Chow
end
