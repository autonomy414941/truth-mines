module
public import TruthMines.Results.MyersPerryRigidity.CentralFlows
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Identify central velocities by their value and spatial differential at a base point. -/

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

abbrev Frame := Vec5 × (Vec5 →L[ℝ] Vec5)

def jet (X : VecField5) (p : Vec5) : Frame := (X p,fderiv ℝ X p)
def base (p : Vec5) : Frame := (p,ContinuousLinearMap.id ℝ Vec5)

def fields (D : Tube) : Submodule ℝ VecField5 where
  carrier := {X | direction D X}
  zero_mem' := direction.zero D
  add_mem' := fun h g => direction.add h g
  smul_mem' := fun c _ h => direction.scale h c

variable {D : Tube} {X Y : VecField5} {x : Vec5}

theorem direction.diff (d : direction D X) (hx : x ∈ D.region) : DifferentiableAt ℝ X x :=
  (d.smooth.contDiffAt (D.open_region.mem_nhds hx)).differentiableAt (by simp)

theorem jet_add (d : direction D X) (e : direction D Y) (hx : x ∈ D.region) :
    jet (X+Y) x = jet X x + jet Y x := by
  simp only [jet,fderiv_add (d.diff hx) (e.diff hx)]
  rfl

theorem jet_scale (X : VecField5) (x : Vec5) (a : ℝ) :
    jet (a • X) x = a • jet X x := by
  simp only [jet,fderiv_const_smul_field]
  rfl

variable (D) (p : D.region)

def record : fields D →ₗ[ℝ] Frame where
  toFun f := jet f.val p.val
  map_add' := fun f g => jet_add (D := D) f.property g.property p.property
  map_smul' := fun a f => jet_scale f.val p.val a

def W := LinearMap.range (record D p)

theorem jet_mem {X : VecField5} (h : direction D X) : jet X p ∈ W D p :=
  ⟨⟨X,h⟩,rfl⟩

private theorem split {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module ℝ A] [Module ℝ B]
    (f : A →ₗ[ℝ] B) : ∃ s : f.range →ₗ[ℝ] A, ∀ w, f (s w) = w.val := by
  obtain ⟨s,hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  exact ⟨s,fun w => congrArg Subtype.val (DFunLike.congr_fun hs w)⟩

theorem section_exists : ∃ σ : W D p →ₗ[ℝ] fields D, ∀ w, jet (σ w).val p = w.val :=
  split (record D p)

private theorem project {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] (B : Submodule ℝ A) :
    ∃ P : A →L[ℝ] B, ∀ w : B, P w = w := by
  obtain ⟨P,hP⟩ := B.subtype.exists_leftInverse_of_injective B.ker_subtype
  exact ⟨P.toContinuousLinearMap,fun w => DFunLike.congr_fun hP w⟩

theorem projection_exists : ∃ P : Frame →L[ℝ] W D p, ∀ w : W D p, P w = w :=
  project (W D p)

end Returns

end TruthMines.Results.MyersPerryRigidity
