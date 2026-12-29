module
public import TruthMines.Results.MyersPerryRigidity.ProductSections
public import TruthMines.Results.MyersPerryRigidity.FlowAction
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Work on the time cover, in the center of the symmetries commuting with the two given flows. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier Optics Radial
namespace Returns

/-- Auxiliary positive metric on a signed tube. The physical metric
is required to be invariant only on the positive side. -/
structure Tube extends SignedTube where
  physical : Sym2Field5
  auxiliary : Sym2Field5
  regular : Patch auxiliary region
  regular_phys : Patch physical region
  positive : ∀ x ∈ region, ∀ u : Vec5, u ≠ 0 → 0 < bilinForm5 (auxiliary x) u u
  orbit : ℝ → VecField5

variable {D : Tube} {F G : VecField5} {x : Vec5}

def commute (D : Tube) (F G : VecField5) : Prop :=
  ∀ x ∈ D.region, F (G x) = G (F x)

structure Motion (D : Tube) (F : VecField5) : Prop extends Rigid.Preserves D.auxiliary D.region F where
  param : ∀ x ∈ D.region, D.param (F x) = D.param x
  isometry : ∀ x ∈ D.region, 0 < D.param x → ∀ u v,
    bilinForm5 (D.physical (F x)) (fderiv ℝ F x u) (fderiv ℝ F x v) =
      bilinForm5 (D.physical x) u v
  time : ∀ t, commute D F (translate t)
  along : ∀ t, commute D F (D.orbit t)

structure Central (D : Tube) (F : VecField5) : Prop extends Motion D F where
  all : ∀ G, Motion D G → commute D F G

def generates (D : Tube) (X : VecField5) (Φ : ℝ → VecField5) :=
  Flow.Solves X D.region Φ ∧ ∀ t, Central D (Φ t)

def direction (D : Tube) (X : VecField5) := ∃ Φ, generates D X Φ

theorem Motion.diff (d : Motion D F) (hx : x ∈ D.region) : DifferentiableAt ℝ F x :=
  (d.smooth.contDiffAt (D.open_region.mem_nhds hx)).differentiableAt (by simp)

theorem Motion.comp (df : Motion D F) (dg : Motion D G) : Motion D (F ∘ G) := by
  have hd (x) (hx : x ∈ D.region) :
      fderiv ℝ (F ∘ G) x = (fderiv ℝ F (G x)).comp (fderiv ℝ G x) :=
    fderiv_comp x (df.diff (dg.maps hx)) (dg.diff hx)
  refine ⟨⟨df.smooth.comp dg.smooth dg.maps,df.maps.comp dg.maps,?_⟩,?_,?_,?_,?_⟩
  · intro x hx u v
    simp only [hd x hx,ContinuousLinearMap.comp_apply,Function.comp_apply,df.metric _ (dg.maps hx),
      dg.metric _ hx]
  · intro x hx
    exact (df.param _ (dg.maps hx)).trans (dg.param _ hx)
  · intro x hx hp u v
    have hp' : 0 < D.param (G x) := hp.trans_eq (dg.param _ hx).symm
    simp only [hd x hx,ContinuousLinearMap.comp_apply,Function.comp_apply,
      df.isometry _ (dg.maps hx) hp',dg.isometry _ hx hp]
  · intro t x hx
    simp only [Function.comp_apply,dg.time t _ hx,df.time t _ (dg.maps hx)]
  · intro t x hx
    simp only [Function.comp_apply,dg.along t _ hx,df.along t _ (dg.maps hx)]

theorem Central.comp (df : Central D F) (dg : Central D G) : Central D (F ∘ G) := by
  refine ⟨df.toMotion.comp dg.toMotion,fun H hh x hx => ?_⟩
  simp only [Function.comp_apply,dg.all H hh x hx,df.all H hh _ (dg.maps hx)]

theorem central_id (D : Tube) : Central D id := by
  refine ⟨⟨⟨contDiffOn_id,mapsTo_id _,?_⟩,fun _ _ => rfl,?_,
    fun _ _ _ => rfl,fun _ _ _ => rfl⟩,fun _ _ _ _ => rfl⟩
  · intro x _ u v
    rw [fderiv_id]
    rfl
  · intro x _ _ u v
    rw [fderiv_id]
    rfl

theorem direction.smooth {X : VecField5} (h : direction D X) :
    ContDiffOn ℝ ∞ X D.region := h.choose_spec.1.smooth

theorem direction.zero (D : Tube) : direction D 0 := by
  refine ⟨fun _ => id,⟨D.open_region,contDiffOn_const,fun _ => mapsTo_id _,
    fun _ _ => rfl,fun _ _ _ => hasDerivAt_const _ _⟩,fun _ => central_id D⟩

end Returns

end TruthMines.Results.MyersPerryRigidity
