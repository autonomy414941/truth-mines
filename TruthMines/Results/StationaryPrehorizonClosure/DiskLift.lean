module

public import TruthMines.Results.StationaryPrehorizonClosure.PlaneSystem
public import TruthMines.Results.StationaryPrehorizonClosure.Gravity
import Mathlib.Tactic.Module

@[expose] public section

noncomputable section
open Filter Set
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness

namespace TruthMines.Results.StationaryPrehorizonClosure

/-! # The fields on a smooth family of radial disks -/

def pick (y : Domain) : Params := (y.1.2,y.2)

theorem smooth_pick : ContDiff ℝ ∞ pick := by unfold pick; fun_prop

def center (Z : Height) (y : Domain) : Base := (y.1.1, diskPoint Z (pick y))

def onDisk (g : Sym2Field4) (Z : Height) : Disk where
  u y := mass g (center Z y)
  z y := complexify (defectX g y.1.2 (heightAt Z y.1.2) y.2)
      (defectY g y.1.2 (heightAt Z y.1.2) y.2)
  s y := shift g (center Z y).2
  d y := scale g (center Z y).2

variable {g : Sym2Field4} {U : Set Vec4} {Z : Height} {p q : Vec4}
    {k : ℝ} {y : Domain} {w : Plane} {f : Plane → ℝ}

theorem disk_point_smooth {s : Params} (hz : ContDiffAt ℝ ∞ Z s) :
    ContDiffAt ℝ ∞ (diskPoint Z) s := by
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i <;> simp [diskPoint, pt, mkVec4] <;> first | exact hz | fun_prop

theorem center_smooth (hz : ContDiffAt ℝ ∞ Z (pick y)) :
    ContDiffAt ℝ ∞ (center Z) y :=
  contDiffAt_fst.fst.prodMk ((disk_point_smooth hz).comp y smooth_pick.contDiffAt)

theorem IsLift.center_zero (hz : IsLift (A g 1) (A g 2) p Z) (k : ℝ) :
    center Z ((k,p),0) = (k,p) := by
  simp [center, diskPoint, pick, hz.initial.self_of_nhds, pt_zero]

theorem IsLift.center_tendsto (hz : IsLift (A g 1) (A g 2) p Z) (k : ℝ) :
    Tendsto (center Z) (𝓝 ((k,p),(0 : Plane))) (𝓝 (k,p)) := by
  have hd : ContDiffAt ℝ ∞ Z (pick ((k,p),0)) := hz.smooth.self_of_nhds
  simpa only [hz.center_zero k] using (center_smooth (y := ((k,p),0)) hd).continuousAt.tendsto

theorem Disk.zero_onDisk :
    (onDisk g Z).Zero y ↔ state g y.1.1 (diskPoint Z (pick y)) = 0 ∧
      defectX g y.1.2 (heightAt Z y.1.2) y.2 = 0 ∧
      defectY g y.1.2 (heightAt Z y.1.2) y.2 = 0 := by
  simp only [Disk.Zero, onDisk, complexify, Complex.ext_iff, Complex.zero_re, Complex.zero_im]
  rfl

namespace Stationary
variable (h : Stationary g U)
include h

theorem smooth_disk (hz : ∀ᶠ s in 𝓝 (pick y), ContDiffAt ℝ ∞ Z s)
    (hr : Regular g U (center Z y).2) : (onDisk g Z).SmoothAt y := by
  have hs := center_smooth (y := y) hz.self_of_nhds
  have hu := (h.smoothMass hr.mem (center Z y).1).comp (f := center Z) y hs
  have h1 := (h.smoothShift hr).comp (f := fun x => (center Z x).2) y hs.snd
  have h2 := (h.smoothScale hr).comp (f := fun x => (center Z x).2) y hs.snd
  refine ⟨hu, ?_, h1, h2, hr.scale_pos⟩
  have he (v : Plane) :
      ContDiffAt ℝ ∞ (fun x : Domain => along v (heightAt Z x.1.2) x.2) y :=
    (smooth_sliced (f := Z) (x := y.1.2) (w := y.2) hz v).comp
      (g := fun s : Params => along v (slice Z s.1) s.2) (f := pick) y smooth_pick.contDiffAt
  exact smoothComplex ((he ex).sub ((h.smoothA hr 1).comp (f := fun x => (center Z x).2) y hs.snd))
    ((he ey).sub ((h.smoothA hr 2).comp (f := fun x => (center Z x).2) y hs.snd))

theorem smooth_disks (hz : IsLift (A g 1) (A g 2) p Z) (hr : Regular g U p) (k : ℝ) :
    ∀ᶠ y in 𝓝 ((k,p),(0 : Plane)), (onDisk g Z).SmoothAt y := by
  have hh : ∀ᶠ y in 𝓝 ((k,p),(0 : Plane)), ∀ᶠ s in 𝓝 (pick y), ContDiffAt ℝ ∞ Z s :=
    (smooth_pick.continuous.tendsto ((k,p),0)).eventually (p := fun s =>
      ∀ᶠ y in 𝓝 s, ContDiffAt ℝ ∞ Z y) hz.smooth.eventually_nhds
  filter_upwards [hh, (hz.center_tendsto k).eventually (h.base_nhds hr k)] with y hy hq
  exact h.smooth_disk hy hq

end Stationary

def vertical (g : Sym2Field4) (b : Base) :=
  fderiv ℝ (state g b.1) b.2 (basisVec4 3)

def adjusted (g : Sym2Field4) (b : Base) :=
  shift g b.2 • vertical g b + scale g b.2 • rot (vertical g b)

theorem along_graph {F : Vec4 → DataSpace}
    (hF : DifferentiableAt ℝ F (liftPt q f w)) (hf : ContDiffAt ℝ ∞ f w)
    (g : Sym2Field4) :
    along ex (F ∘ liftPt q f) w = fderiv ℝ F (liftPt q f w) (H g 1 (liftPt q f w)) +
      defectX g q f w • fderiv ℝ F (liftPt q f w) (basisVec4 3) ∧
    along ey (F ∘ liftPt q f) w = fderiv ℝ F (liftPt q f w) (H g 2 (liftPt q f w)) +
      defectY g q f w • fderiv ℝ F (liftPt q f w) (basisVec4 3) := by
  rw [chain_lift hF hf, chain_lift hF hf]
  simp [ex, ey, H, defectX, defectY, map_add, map_smul]
  constructor <;> module

namespace Stationary
variable (h : Stationary g U)
include h

theorem first_eq (hz : ContDiffAt ℝ ∞ Z (pick y))
    (hr : Regular g U (center Z y).2) :
    (onDisk g Z).first y = system g y.1.1 (center Z y).2 +
      ((onDisk g Z).z y).re • vertical g (center Z y) +
      ((onDisk g Z).z y).im • adjusted g (center Z y) := by
  have hd := (h.smoothState hr.mem y.1.1).differentiableAt (by simp)
  have hh : ContDiffAt ℝ ∞ (heightAt Z y.1.2) y.2 :=
    slice_smooth (x := y.1.2) (w := y.2) hz
  have hL := along_graph (q := y.1.2) (f := heightAt Z y.1.2) (w := y.2) (F := state g y.1.1) hd hh g
  have hu : slice (onDisk g Z).u y.1 =
      state g y.1.1 ∘ liftPt y.1.2 (heightAt Z y.1.2) := rfl
  rw [Disk.first, hu, hL.1, hL.2, system_eq, adjusted]
  simp only [onDisk, center, pick, diskPoint, liftPt, heightAt, complexify, vertical,
    map_add, map_smul]
  module

omit h in
theorem project_second {D : Disk} (hs : D.SmoothAt y) (π : ℂ →L[ℝ] ℝ) :
    π (D.second y) = along y.2 (π ∘ slice D.z y.1) y.2 + π (D.z y) := by
  have hd := (slice_smooth (x := y.1) (w := y.2) hs.z).differentiableAt (by simp)
  unfold Disk.second along
  rw [map_add, (π.hasFDerivAt.comp y.2 hd.hasFDerivAt).fderiv]
  rfl

theorem second_eq (hz : IsLift (A g 1) (A g 2) p Z) (hr : Regular g U p) (k : ℝ) :
    ∀ᶠ y in 𝓝 ((k,p),(0 : Plane)),
      ((onDisk g Z).second y).re =
        y.2.2 * diskCurl g y.1.2 (heightAt Z y.1.2) y.2 ∧
      ((onDisk g Z).second y).im =
        -y.2.1 * diskCurl g y.1.2 (heightAt Z y.1.2) y.2 := by
  have hv : Tendsto pick (𝓝 ((k,p),(0 : Plane))) (𝓝 (p,(0 : Plane))) :=
    smooth_pick.continuous.tendsto _
  filter_upwards [h.smooth_disks hz hr k, hv.eventually hz.smooth,
    hv.eventually hz.radial.eventually_nhds, (hz.center_tendsto k).eventually
      (h.base_nhds hr k)] with y hy hs he hr'
  have hd : ContDiffAt ℝ ∞ (heightAt Z y.1.2) y.2 :=
    slice_smooth (f := Z) (x := y.1.2) (w := y.2) hs
  have hl := h.radial_defect (q := y.1.2) (f := heightAt Z y.1.2) (w := y.2)
    hr' hd (near_slice (x := y.1.2) (w := y.2) he)
  exact ⟨(project_second hy Complex.reCLM).trans hl.1,
    (project_second hy Complex.imCLM).trans hl.2⟩

theorem continuous_vertical (hr : Regular g U p) (k : ℝ) :
    ContinuousAt (vertical g) (k,p) := by
  let v := basisVec4 3
  have hd := (h.smoothMass hr.mem k).continuousAt_fderiv (by simp)
  refine (hd.clm_apply (continuousAt_const (y := ((0 : ℝ),v)))).congr ?_
  filter_upwards [h.base_nhds hr k] with b hb
  have he := ((h.smoothMass hb.mem b.1).differentiableAt (by simp)).hasFDerivAt.comp b.2
    ((hasFDerivAt_const (𝕜 := ℝ) b.1 b.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) b.2))
  exact congrArg (fun L : Vec4 →L[ℝ] DataSpace => L v) he.fderiv.symm

end Stationary

end TruthMines.Results.StationaryPrehorizonClosure
