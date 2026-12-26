/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.Chow.ExcessColumnMoments
public import TruthMines.Core.AlgebraicGeometry.Blowup.Chow.RegularExceptionalCharts
public import TruthMines.Core.AlgebraicGeometry.Blowup.Chow.ExceptionalRetraction
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.ProperBlowupDegree
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.ExcessTestSquare

/-! # The regular blowup's intrinsic excess bundle

The bundle integrated here is the kernel of the canonical comparison of
conormals, transported from the subscheme of the inverse-image ideal to
the geometric exceptional divisor. It is not an arbitrary extension
constrained by a Chern-class axiom. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TruthMines.Core.Geometry.EtaleMotives NormalDeformation ChangeAmbient ProjectiveSpace
open Projectivization Projectivization.Relative
namespace TruthMines.Core.AlgebraicGeometry.Blowup.Chow
universe u
variable {X : Scheme.{u}} (I : X.IdealSheafData)
local notation "b" => projection I
local notation "g" => divisorOverCenter I
local notation "j" => divisorInBlowup I
local notation "v" => (I.comapIso b).inv
local notation "J" => I.comap b
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev exceptionalExcessSequence := (excessSequence b I).map (Scheme.Modules.pullback v)
local notation "S" => exceptionalExcessSequence I

def excessAmbientIso : (S).X₂ ≅ (Scheme.Modules.pullback g).obj (conormalModule I) :=
  (Scheme.Modules.pullbackComp v (centerMap b I)).app _ ≪≫
  (Scheme.Modules.pullbackCongr ((I.comapIso b).inv_hom_id_assoc g)).app _

def excessLineIso : (S).X₃ ≅ exceptionalConormalLine I := by
  have e : v ≫ (J).subschemeι = j := by
    rw [←I.comapIso_hom_fst b]
    exact (I.comapIso b).inv_hom_id_assoc _
  exact (Scheme.Modules.pullbackComp v (J).subschemeι).app _ ≪≫
    (Scheme.Modules.pullbackCongr e).app _

variable (n : ℕ) (h : LocallyRegularSequence I (n+1))
include h

private theorem regularOrder : LocallyRegularSequence I (1+n) := Nat.add_comm n 1 ▸ h

theorem exceptionalExcess_rank : HasLocalFrames (S).X₁ n :=
  (excessFrames b I 1 n (regularOrder I n h) (exceptional_regular I)).pullback v

theorem exceptionalExcess_shortExact : (S).ShortExact :=
  ((locallySplit_of_shortExact (excessSequence_shortExact b I)
    (pulledFrames b I (1+n) (regularOrder I n h)) (locallyFree_conormal (J) 1 (exceptional_regular I))).pullback v).shortExact

private theorem excessPolarized {k : Type u} [Field k]
    (s : I.subscheme ⟶ Spec (.of k)) [IsSeparated s] :
    IsPolarizedBundle n k g s (S).X₃ := by
  intro x
  obtain ⟨U,hU,V,l,q,t,C,D,⟨e⟩⟩ := exceptional_isPolarizedBundle I n h s x
  exact ⟨U,hU,V,l,q,t,C,D,⟨(Scheme.Modules.pullback l).mapIso (excessLineIso I) ≪≫ e⟩⟩

/-- Jiang, Theorem 2.8(1), second equality, in all degrees of the actual
exceptional divisor. The conventional excess normal bundle is dual to
the conormal kernel here; hence its top Chern operator has the factor
`(-1)^n`. -/
theorem regularBlowup_push_topExcess {k : Type u} [Field k] (s : I.subscheme ⟶ Spec (.of k))
    [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s] :
    let H := exceptional_isPolarizedBundle I n h s
    letI : IsProper g := (H.proper_flat n k _ _ _).1
    letI : Flat g := (H.proper_flat n k _ _ _).2
    letI := noetherianOverField s
    letI := noetherianOverField (g ≫ s)
    let hr := polarized_pureDimension n k g s (exceptionalConormalLine I) H
    ∀ a : Graded.Family s, Graded.push g s (g ≫ s) rfl
      (((-1:ℤ)^n) • chowChernFamily (S).X₁ (g ≫ s) n (exceptionalExcess_rank I n h) n
        (Graded.pull g s (g ≫ s) rfl hr a)) = a := by
  let H := exceptional_isPolarizedBundle I n h s
  letI : IsProper g := (H.proper_flat n k _ _ _).1
  letI : Flat g := (H.proper_flat n k _ _ _).2
  letI := noetherianOverField s
  letI := noetherianOverField (g ≫ s)
  intro a
  exact push_excess_top g s n (S) (exceptionalExcess_shortExact I n h) (exceptionalExcess_rank I n h)
    ((locallyFree_conormal (J) 1 (exceptional_regular I)).pullback v)
    ((pulledFrames b I (1+n) (regularOrder I n h)).pullback v) (conormalModule I)
    (locallyFree_conormal I (1+n) (regularOrder I n h)) (excessAmbientIso I) (excessPolarized I n h s) a

/-- The divisor push of the signed excess column is the distinguished
ambient lift of the push from the center: its exceptional coordinates
vanish and its ordinary blowdown is exactly the center push. This is
the excess identity in the coordinates of the blowup decomposition. -/
theorem regularBlowup_excess_coordinates {k : Type u} [Field k] (s : X ⟶ Spec (.of k))
    [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s] :
    letI := noetherianOverField s
    letI := AtInfinity.noetherianProjectionProper I
    let z := I.subschemeι ≫ s
    let H := exceptional_isPolarizedBundle I n h z
    letI : IsProper g := (H.proper_flat n k _ _ _).1
    letI : Flat g := (H.proper_flat n k _ _ _).2
    letI := noetherianOverField z
    letI := noetherianOverField (b ≫ s)
    letI := noetherianOverField (g ≫ z)
    let e := (IsPullback.of_hasPullback b I.subschemeι).w_assoc s
    let hr := polarized_pureDimension n k g z (exceptionalConormalLine I) H
    ∀ a : Graded.Family z,
      let x := ((-1:ℤ)^n) • chowChernFamily (S).X₁ (g ≫ z) n (exceptionalExcess_rank I n h) n
        (Graded.pull g z (g ≫ z) rfl hr a)
      let dx := Graded.push j (b ≫ s) (g ≫ z) e x
      exceptionalFamilyRetraction j (exceptional_regular I) (b ≫ s) n g z e H dx = 0 ∧
        Graded.push b s (b ≫ s) rfl dx = Graded.push I.subschemeι s z rfl a := by
  letI := noetherianOverField s
  letI := AtInfinity.noetherianProjectionProper I
  let z := I.subschemeι ≫ s
  let H := exceptional_isPolarizedBundle I n h z
  letI : IsProper g := (H.proper_flat n k _ _ _).1
  letI : Flat g := (H.proper_flat n k _ _ _).2
  letI := noetherianOverField z
  letI := noetherianOverField (b ≫ s)
  letI := noetherianOverField (g ≫ z)
  let e := (IsPullback.of_hasPullback b I.subschemeι).w_assoc s
  let hr := polarized_pureDimension n k g z (exceptionalConormalLine I) H
  intro a
  let F := Graded.pull g z (g ≫ z) rfl hr
  let K := chowChernFamily (S).X₁ (g ≫ z) n (exceptionalExcess_rank I n h) n
  let x := ((-1:ℤ)^n) • K (F a)
  let hE := locallyFree_conormal I (1+n) (regularOrder I n h)
  let hL := (locallyFree_conormal (J) 1 (exceptional_regular I)).pullback v
  let y := chowChernFamily (conormalModule I) z (1+n) hE (n+1) a
  constructor
  · apply exceptionalRetraction_of_cap_pull j (exceptional_regular I) (b ≫ s) n g z e H x
      (((-1:ℤ)^n) • y)
    simp only [x,map_zsmul]
    apply congrArg (((-1:ℤ)^n) • ·)
    rw [←Graded.cap_iso (g ≫ z) (excessLineIso I) ((hasLocalFrames_one (S).X₃).mp hL)
      (immersionConormal_rankOne j (exceptional_regular I))]
    exact cap_excess_top g z n (S) (exceptionalExcess_shortExact I n h) (exceptionalExcess_rank I n h)
      hL ((pulledFrames b I (1+n) (regularOrder I n h)).pullback v) (conormalModule I) hE
      (excessAmbientIso I) hr a
  · have hp : Graded.push g z (g ≫ z) rfl x = a := regularBlowup_push_topExcess I n h z a
    funext p
    have q := DFunLike.congr_fun (properSquare j b g I.subschemeι
      (IsPullback.of_hasPullback b I.subschemeι).w (g ≫ z) (b ≫ s) z s e rfl rfl rfl p) (x p)
    exact q.trans (congrArg (ChowPush.properChowPush I.subschemeι s p) (congrFun hp p))

end TruthMines.Core.AlgebraicGeometry.Blowup.Chow
end
