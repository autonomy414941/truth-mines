/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.DiscreteContinuousRep
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.NativeDiscreteResolution
public import TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.QuasiIso

/-! The genuine homogeneous resolution of a discrete continuous
module lies in the continuous representation category, is exact
after augmentation. The previously field-specific degreewise
constructions are reused through the general discrete coefficient category. -/

@[expose] public noncomputable section

open CategoryTheory Limits TopRep ContRepresentation HomologicalComplex
open _root_.ContinuousCohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open TruthMines.Core.NumberTheory.PadicHodge
open TruthMines.Core.AlgebraicGeometry.EtaleMotives

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

universe u

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [LocallyCompactSpace G]

set_option backward.isDefEq.respectTransparency false

/-- A genuine discrete topological representation with jointly
continuous action as a continuous algebraic representation. -/
abbrev discreteContinuousOfTop (T : TopRep.{u} ℤ G) [DiscreteTopology (T : Type u)]
    (hT : Continuous (fun z : G × T => T.ρ z.1 z.2)) : DiscreteContinuousRep G :=
  ⟨underlyingRep T, fun a =>
    (IsLocallyConstant.iff_continuous _).2 (hT.comp (continuous_id.prodMk continuous_const))⟩

/-- Forget only the topology of an equivariant map. -/
def discreteContinuousOfTopMap {T U : TopRep.{u} ℤ G}
    [DiscreteTopology (T : Type u)] [DiscreteTopology (U : Type u)]
    {hT : Continuous (fun z : G × T => T.ρ z.1 z.2)}
    {hU : Continuous (fun z : G × U => U.ρ z.1 z.2)} (f : T ⟶ U) :
    discreteContinuousOfTop G T hT ⟶ discreteContinuousOfTop G U hU := by
  letI : Module ℤ (T : Type u) := T.hV2
  letI : Module ℤ (U : Type u) := U.hV2
  exact ObjectProperty.homMk (Rep.ofHom f.hom.toIntertwiningMap)

/-- The native coefficient representation with its actual discrete
topology. -/
abbrev discreteContinuousTop (A : DiscreteContinuousRep G) : TopRep.{u} ℤ G :=
  discreteTopRep A.obj

/-- The actual homogeneous term of the native continuous resolution,
viewed in the full discrete continuous representation category. -/
abbrev discreteContinuousResolutionTerm (A : DiscreteContinuousRep G) (n : ℕ) :
    DiscreteContinuousRep G := by
  let T := discreteContinuousTop G A
  letI := resolution_discrete T n
  exact discreteContinuousOfTop G (resolutionX T n)
    (resolutionJointAction_continuous T (discreteTopRep_action_continuous A.obj A.property) n)

/-- The degreewise native map is unchanged. -/
def discreteContinuousResolutionD (A : DiscreteContinuousRep G) (n : ℕ) :
    discreteContinuousResolutionTerm G A n ⟶ discreteContinuousResolutionTerm G A (n+1) := by
  let T := discreteContinuousTop G A
  letI := resolution_discrete T n
  letI := resolution_discrete T (n+1)
  exact discreteContinuousOfTopMap G
    (hT := resolutionJointAction_continuous T (discreteTopRep_action_continuous A.obj A.property) n)
    (hU := resolutionJointAction_continuous T (discreteTopRep_action_continuous A.obj A.property) (n+1))
    (TopRep.d T n)

theorem discreteContinuousResolutionD_comp (A : DiscreteContinuousRep G) (n : ℕ) :
    discreteContinuousResolutionD G A n ≫ discreteContinuousResolutionD G A (n+1) = 0 := by
  letI : Module ℤ ((discreteContinuousResolutionTerm G A n).obj : Type u) :=
    (discreteContinuousResolutionTerm G A n).obj.hV2
  letI : Module ℤ ((discreteContinuousResolutionTerm G A (n+2)).obj : Type u) :=
    (discreteContinuousResolutionTerm G A (n+2)).obj.hV2
  apply ObjectProperty.hom_ext
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  exact congrArg (fun f : resolutionX (discreteContinuousTop G A) n ⟶
    resolutionX (discreteContinuousTop G A) (n+2) => f.hom x)
    (d_comp_d (discreteContinuousTop G A) n)

/-- Naturality in the original continuous module. -/
def discreteContinuousResolutionMap {A B : DiscreteContinuousRep G} (f : A ⟶ B) (n : ℕ) :
    discreteContinuousResolutionTerm G A n ⟶ discreteContinuousResolutionTerm G B n := by
  let T := discreteContinuousTop G A
  let U := discreteContinuousTop G B
  letI := resolution_discrete T n
  letI := resolution_discrete U n
  exact discreteContinuousOfTopMap G
    (hT := resolutionJointAction_continuous T (discreteTopRep_action_continuous A.obj A.property) n)
    (hU := resolutionJointAction_continuous U (discreteTopRep_action_continuous B.obj B.property) n)
    (resolutionMap (ContinuousMonoidHom.id G) (discreteTopHom (f := MonoidHom.id G) f.hom) n)

theorem discreteContinuousResolutionMap_comm {A B : DiscreteContinuousRep G} (f : A ⟶ B) (n : ℕ) :
    discreteContinuousResolutionMap G f n ≫ discreteContinuousResolutionD G B n =
      discreteContinuousResolutionD G A n ≫ discreteContinuousResolutionMap G f (n+1) := by
  letI : Module ℤ ((discreteContinuousResolutionTerm G A n).obj : Type u) :=
    (discreteContinuousResolutionTerm G A n).obj.hV2
  letI : Module ℤ ((discreteContinuousResolutionTerm G B (n+1)).obj : Type u) :=
    (discreteContinuousResolutionTerm G B (n+1)).obj.hV2
  apply ObjectProperty.hom_ext
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  exact congrArg (fun g : resolutionX (discreteContinuousTop G A) n ⟶
    resolutionX (discreteContinuousTop G B) (n+1) => g.hom x)
    (resolutionMap_comp_d (ContinuousMonoidHom.id G) (discreteTopHom (f := MonoidHom.id G) f.hom) n)

/-- The unaugmented resolution is the shifted native homogeneous
complex (the first term is functions on G). -/
def discreteContinuousResolution (A : DiscreteContinuousRep G) :
    CochainComplex (DiscreteContinuousRep G) ℕ :=
  CochainComplex.of (fun n => discreteContinuousResolutionTerm G A (n+1))
    (fun n => discreteContinuousResolutionD G A (n+1))
    (fun n => discreteContinuousResolutionD_comp G A (n+1))

@[simp]
theorem discreteContinuousResolution_d (A : DiscreteContinuousRep G) (n : ℕ) :
    (discreteContinuousResolution G A).d n (n+1) = discreteContinuousResolutionD G A (n+1) := by
  unfold discreteContinuousResolution
  exact CochainComplex.of_d
    (V := DiscreteContinuousRep G) (fun n : ℕ => discreteContinuousResolutionTerm G A (n+1))
    (fun n : ℕ => discreteContinuousResolutionD G A (n+1)) n

/-- Its actual coefficient map. -/
def discreteContinuousResolutionHom {A B : DiscreteContinuousRep G} (f : A ⟶ B) :
    discreteContinuousResolution G A ⟶ discreteContinuousResolution G B where
  f n := discreteContinuousResolutionMap G f (n+1)
  comm' i j h := by
    obtain rfl : j = i+1 := by simpa using h.symm
    rw [discreteContinuousResolution_d, discreteContinuousResolution_d]
    exact discreteContinuousResolutionMap_comm G f (i+1)

/-- Exactness of the native positive-degree resolution, detected by
the exact faithful underlying-module functor. -/
theorem discreteContinuousResolution_exact (A : DiscreteContinuousRep G) (n : ℕ) :
    (discreteContinuousResolution G A).ExactAt (n+1) := by
  let R := discreteContinuousResolution G A
  rw [R.exactAt_iff' (i := n) (j := n+1) (k := n+2) (by simp) (by simp)]
  let S := R.sc' n (n+1) (n+2)
  apply (S.exact_map_iff_of_faithful (discreteContinuousForget G)).1
  apply (ShortComplex.moduleCat_exact_iff _).2
  intro a ha
  have hf : S.f = discreteContinuousResolutionD G A (n+1) := discreteContinuousResolution_d G A n
  have hg : S.g = discreteContinuousResolutionD G A (n+2) := discreteContinuousResolution_d G A (n+1)
  change ((discreteContinuousForget G).map S.g) a = 0 at ha
  rw [hg] at ha
  change ∃ b, ((discreteContinuousForget G).map S.f) b = a
  rw [hf]
  exact (native_resolution_exact (discreteContinuousTop G A) (n+1) a).1 ha

/-- The augmentation, by constant functions, into the shifted
native resolution. -/
abbrev discreteContinuousAugmentation (A : DiscreteContinuousRep G) :
    A ⟶ (discreteContinuousResolution G A).X 0 :=
  discreteContinuousResolutionD G A 0

theorem discreteContinuousAugmentation_exact (A : DiscreteContinuousRep G) :
    (ShortComplex.mk (discreteContinuousAugmentation G A) ((discreteContinuousResolution G A).d 0 1)
      (by rw [discreteContinuousResolution_d]; exact discreteContinuousResolutionD_comp G A 0)).Exact := by
  let S := ShortComplex.mk (discreteContinuousAugmentation G A) ((discreteContinuousResolution G A).d 0 1)
    (by rw [discreteContinuousResolution_d]; exact discreteContinuousResolutionD_comp G A 0)
  apply (S.exact_map_iff_of_faithful (discreteContinuousForget G)).1
  apply (ShortComplex.moduleCat_exact_iff _).2
  intro a ha
  exact (native_resolution_exact (discreteContinuousTop G A) 0 a).1 ha

instance discreteContinuousAugmentation_mono (A : DiscreteContinuousRep G) :
    Mono (discreteContinuousAugmentation G A) :=
  (discreteContinuous_mono_iff G _).2
    (native_resolution_augmentation_injective (discreteContinuousTop G A))

/-- The actual augmentation from the single complex, as a
quasi-isomorphism. -/
def discreteContinuousResolutionι (A : DiscreteContinuousRep G) :
    (CochainComplex.single₀ (DiscreteContinuousRep G)).obj A ⟶ discreteContinuousResolution G A :=
  (CochainComplex.fromSingle₀Equiv _ _).symm
    ⟨discreteContinuousAugmentation G A, by
      rw [discreteContinuousResolution_d]; exact discreteContinuousResolutionD_comp G A 0⟩

instance discreteContinuousResolutionι_quasiIso (A : DiscreteContinuousRep G) :
    QuasiIso (discreteContinuousResolutionι G A) := by
  constructor
  intro n
  cases n with
  | zero =>
      rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
      · simpa [discreteContinuousResolutionι] using
          And.intro (discreteContinuousAugmentation_exact G A)
            (inferInstance : Mono (discreteContinuousAugmentation G A))
      all_goals rfl
  | succ n =>
      rw [quasiIsoAt_iff_exactAt]
      · exact discreteContinuousResolution_exact G A n
      · exact CochainComplex.exactAt_succ_single_obj _ _

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
