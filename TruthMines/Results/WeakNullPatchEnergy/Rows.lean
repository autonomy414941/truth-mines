module

public import TruthMines.Results.WeakNullPatchEnergy.Mass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Compactly supported angular rows and cancellation on each cut -/

@[expose] public noncomputable section

open MeasureTheory Set Function Metric Filter
open scoped ContDiff Topology

namespace TruthMines.Results.WeakNullPatchEnergy

open Chart Optical

variable {g : Optical} {Y : Chart} {d : Data g Y} {z : ℝ × Plane} {v u : ℝ} {x : Plane}

lemma ang_deriv (v : ℝ) (x : Plane) (u : ℝ) :
    HasFDerivAt (fun y : Plane => (v,y,u))
      ((0 : Plane →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ Plane).prod
        (0 : Plane →L[ℝ] ℝ))) x :=
  (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _))

lemma ang_chain {f : Event → ℝ} (h : DifferentiableAt ℝ f (v,x,u)) (i : Plane) :
    D i (fun y => f (v,y,u)) x = fderiv ℝ f (v,x,u) (ang i) :=
  DFunLike.congr_fun (h.hasFDerivAt.comp x (ang_deriv v x u)).fderiv i

namespace Window

variable (W : Window d)

def row (i : Plane) (v u : ℝ) (x : Plane) : ℝ :=
  W.ζ u * (W.η x * w Y i (v,x,u))

def matrix (i j : Plane) (v : ℝ) (x : Plane) :=
  ∫ u in seg W.r, D j (W.row i v u) x

lemma row_support (i : Plane) (v u : ℝ) :
    tsupport (W.row i v u) ⊆ disc W.r := by
  rw [← W.η_support]
  apply closure_mono
  intro x h
  exact fun he => h (show W.row i v u x = 0 by simp [row, show W.η x = 0 from he])

lemma row_smooth (i : Plane) (hv : v ∈ Ico (-W.r) 0) (hu : u ∈ seg W.r) :
    ContDiff ℝ ∞ (W.row i v u) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ disc W.r
  · have hp := W.slab_of (z := (v,x)) ⟨hv,hx⟩ hu
    have hw : ContDiffAt ℝ ∞ (fun y => w Y i (v,y,u)) x :=
      (smooth_w d.attach hp i).comp (f := fun y => (v,y,u)) x (by fun_prop)
    exact contDiffAt_const.mul (W.η.contDiffAt.mul hw)
  apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
  exact notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (W.row_support i v u h))

lemma row_deriv (i j : Plane) (hz : z ∈ cut W.r) (hu : u ∈ seg W.r) :
    D j (W.row i z.1 u) z.2 = W.ζ u * (W.η z.2 *
      fderiv ℝ (w Y i) (z.1,z.2,u) (ang j) + w Y i (z.1,z.2,u) * D j W.η z.2) := by
  have hw := ((smooth_w d.attach (W.slab_of hz hu) i).differentiableAt (by simp)).hasFDerivAt
  have ht := hw.comp z.2 (ang_deriv z.1 z.2 u)
  have he := ((W.η.contDiff (n := ⊤)).differentiable (by simp) z.2).hasFDerivAt
  exact DFunLike.congr_fun ((he.fun_mul ht).const_mul (W.ζ u)).fderiv j

lemma row_cont (i j : Plane) (hv : v ∈ Ico (-W.r) 0) :
    ContinuousOn (fun z : Plane × ℝ => D j (W.row i v z.2) z.1) (tile W.r) := by
  have he : ContDiff ℝ ∞ (W.η : Plane → ℝ) := W.η.contDiff
  have hw : ContinuousOn (fun z : Plane × ℝ => w Y i (v,z)) (tile W.r) :=
    fun z hz => ((smooth_w d.attach (box_slab W.le_one (a := (v,z)) ⟨hv,hz⟩) i).continuousAt.comp
      (f := fun y => (v,y)) (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  have hf : ContinuousOn (fun z : Plane × ℝ => fderiv ℝ (w Y i) (v,z) (ang j)) (tile W.r) := by
    intro z hz
    have h := (smooth_w d.attach (box_slab W.le_one (a := (v,z)) ⟨hv,hz⟩) i).fderiv_right
      (m := ∞) (by simp)
    exact ((h.continuousAt.comp (f := fun y => (v,y))
      (continuous_const.prodMk continuous_id).continuousAt).clm_apply continuousAt_const).continuousWithinAt
  refine (W.ζ.continuous.comp continuous_snd).continuousOn.mul
    (((W.η.continuous.comp continuous_fst).continuousOn.mul hf).add
      (hw.mul (((smooth_D he j).continuous.comp continuous_fst).continuousOn))) |>.congr ?_
  intro z hz
  exact W.row_deriv i j (z := (v,z.1)) ⟨hv,hz.1⟩ hz.2

lemma matrix_cont (i j : Plane) (hv : v ∈ Ico (-W.r) 0) :
    ContinuousOn (W.matrix i j v) (disc W.r) :=
  compact_mean (f := fun x u => D j (W.row i v u) x)
    (disc_compact _) (seg_compact _) (W.row_cont i j hv)

lemma matrix_pair (hv : v ∈ Ico (-W.r) 0) :
    (∫ x in disc W.r, W.matrix ex ex v x * W.matrix ey ey v x) =
    ∫ x in disc W.r, W.matrix ex ey v x * W.matrix ey ex v x :=
  mean_jacobian (seg_compact _) (disc_compact _) (W.row ex v) (W.row ey v)
    (fun _ => W.row_smooth ex hv) (fun _ => W.row_smooth ey hv)
    (fun u _ => W.row_support ex v u) (fun j => W.row_cont ex j hv)
    (fun j => W.row_cont ey j hv) ex ey

end Window

end TruthMines.Results.WeakNullPatchEnergy
