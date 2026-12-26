/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.Chow.RegularBlowupDecomposition
public import TruthMines.Core.AlgebraicGeometry.Blowup.Chow.RegularBlowupExcess

/-! # The excess formula in a single integral Chow degree

The inverse of the blowup decomposition on a class pushed from the
center is computed by pushing the actual excess Chern class from the
exceptional divisor. This is equation (2.2) of Jiang, §2.3, for the
normalized ambient lift specified by the blowup coordinates. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TruthMines.Core.Geometry.EtaleMotives NormalDeformation ChangeAmbient ChowPush ProjectiveSpace
open Projectivization Projectivization.Relative
namespace TruthMines.Core.AlgebraicGeometry.Blowup.Chow
universe u
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem fiberTop_depends {k : Type u} [Field k] {Y Z : Scheme.{u}}
    [_root_.AlgebraicGeometry.IsNoetherian Y] [_root_.AlgebraicGeometry.IsNoetherian Z]
    (g : Y ⟶ Z) [IsProper g] [Flat g] (s : Z ⟶ Spec (.of k))
    [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
    (n : ℕ) (hr : FibersOfPureDimension g n) (M : Y.Modules) (hM : HasLocalFrames M n)
    (p : ℤ) (a b : Graded.Family s) (e : a p = b p) :
    let F := Graded.pull g s (g ≫ s) rfl hr
    let K := chowChernFamily M (g ≫ s) n hM n
    K (F a) p = K (F b) p := by
  let F := Graded.pull g s (g ≫ s) rfl hr
  have hf : F a (p+(n:ℤ)) = F b (p+(n:ℤ)) := by
    change Graded.pull g s (g ≫ s) rfl hr a _ = Graded.pull g s (g ≫ s) rfl hr b _
    rw [Graded.pull_apply g s (g ≫ s) rfl hr (p+n) p rfl a,
      Graded.pull_apply g s (g ≫ s) rfl hr (p+n) p rfl b,e]
  have h₁ := chowChern_evaluate M (g ≫ s) n hM n (p+n) (F a)
  have h₂ := chowChern_evaluate M (g ≫ s) n hM n (p+n) (F b)
  rw [hf] at h₁
  simpa only [add_sub_cancel_right] using h₁.symm.trans h₂

variable {k : Type u} [Field k] {X : Scheme.{u}} (I : X.IdealSheafData) (n : ℕ)
  (h : LocallyRegularSequence I (n+1)) (s : X ⟶ Spec (.of k))
  [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
local notation "bπ" => projection I
local notation "eπ" => divisorOverCenter I
local notation "eι" => divisorInBlowup I
local notation "zσ" => I.subschemeι ≫ s
local notation "esq" => (IsPullback.of_hasPullback bπ I.subschemeι).w_assoc s

/-- In the genuine degree-`p` Chow group of the blowup, the normalized
ambient lift of a class pushed from the center equals the geometric
divisor image of the signed top excess operation on its flat pullback.
No injectivity of the center push is needed. -/
theorem regularBlowupChowEquiv_symm_center (p : ℤ) :
    letI := noetherianOverField s
    letI := AtInfinity.noetherianProjectionProper I
    let H := exceptional_isPolarizedBundle I n h (zσ)
    letI : IsProper eπ := (H.proper_flat n k _ _ _).1
    letI : Flat eπ := (H.proper_flat n k _ _ _).2
    letI := noetherianOverField (zσ)
    letI := noetherianOverField (bπ ≫ s)
    letI := noetherianOverField (eπ ≫ zσ)
    let hr := polarized_pureDimension n k eπ (zσ) (exceptionalConormalLine I) H
    ∀ a : ChowGroup (.ofField (zσ)) p,
      (regularBlowupChowEquiv I n h s p).symm (0,properChowPush I.subschemeι s p a) =
        properChowPushOver eι (bπ ≫ s) (eπ ≫ zσ) (esq) p
          (((-1:ℤ)^n) • chowChernFamily (exceptionalExcessSequence I).X₁ (eπ ≫ zσ) n
            (exceptionalExcess_rank I n h) n
            (Graded.pull eπ (zσ) (eπ ≫ zσ) rfl hr (Graded.single (zσ) p a)) p) := by
  letI := noetherianOverField s
  letI := AtInfinity.noetherianProjectionProper I
  let H := exceptional_isPolarizedBundle I n h (zσ)
  letI : IsProper eπ := (H.proper_flat n k _ _ _).1
  letI : Flat eπ := (H.proper_flat n k _ _ _).2
  letI := noetherianOverField (zσ)
  letI := noetherianOverField (bπ ≫ s)
  letI := noetherianOverField (eπ ≫ zσ)
  let hr := polarized_pureDimension n k eπ (zσ) (exceptionalConormalLine I) H
  intro a
  let A := Graded.single (zσ) p a
  let F := Graded.pull eπ (zσ) (eπ ≫ zσ) rfl hr
  let K := chowChernFamily (exceptionalExcessSequence I).X₁ (eπ ≫ zσ) n (exceptionalExcess_rank I n h) n
  let x := ((-1:ℤ)^n) • K (F A)
  let dx := Graded.push eι (bπ ≫ s) (eπ ≫ zσ) (esq) x
  have hd : Graded.single (bπ ≫ s) p (dx p) = dx := by
    funext q
    by_cases hq : q = p
    · subst q; exact Pi.single_eq_same _ _
    · have hk : K (F A) q = 0 := by
        have hh := fiberTop_depends eπ (zσ) n hr _ (exceptionalExcess_rank I n h) q A 0
          (Pi.single_eq_of_ne hq a)
        simpa only [map_zero,Pi.zero_apply] using hh
      change Pi.single p (dx p) q =
        properChowPushOver eι (bπ ≫ s) (eπ ≫ zσ) (esq) q (((-1:ℤ)^n) • K (F A) q)
      rw [Pi.single_eq_of_ne hq,hk,smul_zero,map_zero]
  have hcoords := regularBlowup_excess_coordinates I n h s A
  change (regularBlowupChowEquiv I n h s p).symm (0,_) = dx p
  apply (regularBlowupChowEquiv I n h s p).injective
  rw [LinearEquiv.apply_symm_apply]
  symm
  apply Prod.ext
  · rw [regularBlowupChowEquiv_fst]
    funext l
    change exceptionalFamilyRetraction eι (exceptional_regular I) (bπ ≫ s) n eπ (zσ) (esq) H
      (Graded.single (bπ ≫ s) p (dx p)) l _ = 0
    rw [hd,hcoords.1]
    rfl
  · rw [regularBlowupChowEquiv_snd]
    change Graded.push bπ s (bπ ≫ s) rfl dx p = properChowPush I.subschemeι s p a
    rw [hcoords.2]
    change properChowPush I.subschemeι s p (Pi.single p a p) = _
    rw [Pi.single_eq_same]

end TruthMines.Core.AlgebraicGeometry.Blowup.Chow
end
