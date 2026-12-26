module

public import TruthMines.Results.StationaryPrehorizonClosure.RadialFlow
public import TruthMines.Results.StationaryPrehorizonClosure.Discrepancy
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section
open Filter Set
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness

namespace TruthMines.Results.StationaryPrehorizonClosure

/-! # Pullback to a graph and the radial curl equation -/

abbrev ex : Plane := (1,0)
abbrev ey : Plane := (0,1)

section PlaneCalculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def along (v : Plane) (f : Plane → E) (w : Plane) := fderiv ℝ f w v

theorem decomp (f : Plane → E) (w v : Plane) :
    along v f w = v.1 • along ex f w + v.2 • along ey f w := by
  have hv : v.1 • ex + v.2 • ey = v := by ext <;> simp [ex, ey]
  rw [along, along, along, ← map_smul, ← map_smul, ← map_add, hv]

theorem along_eq {f g : Plane → E} {w : Plane} (h : f =ᶠ[𝓝 w] g) (v : Plane) :
    along v f w = along v g w := by rw [along, along, h.fderiv_eq]

theorem along_zero {f : Plane → E} {w : Plane} (h : ∀ᶠ u in 𝓝 w, f u = 0) (v : Plane) :
    along v f w = 0 := by
  rw [along_eq (g := fun _ => 0) h]
  simp [along]

theorem along_smooth {f : Plane → E} {w : Plane} (h : ContDiffAt ℝ ∞ f w) (v : Plane) :
    ContDiffAt ℝ ∞ (along v f) w :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem along_comm {f : Plane → E} {w : Plane} (h : ContDiffAt ℝ ∞ f w) (x y : Plane) :
    along x (along y f) w = along y (along x f) w := by
  have hd := (h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h' (u v : Plane) :
      along u (along v f) w = fderiv ℝ (fderiv ℝ f) w u v := by
    let L := ContinuousLinearMap.apply ℝ E v
    change fderiv ℝ (L ∘ fderiv ℝ f) w u = _
    rw [(L.hasFDerivAt.comp w hd.hasFDerivAt).fderiv]
    rfl
  rw [h', h']
  exact (h.isSymmSndFDerivAt (by simp)).eq _ _

theorem along_sub {f g : Plane → E} {w : Plane}
    (hf : DifferentiableAt ℝ f w) (hg : DifferentiableAt ℝ g w) (v : Plane) :
    along v (fun y => f y - g y) w = along v f w - along v g w := by
  unfold along
  change fderiv ℝ (f - g) w v = _
  rw [(hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv]
  rfl

end PlaneCalculus

def liftPt (q : Vec4) (f : Plane → ℝ) (w : Plane) := pt q w (f w)

variable {q : Vec4} {w : Plane} {f : Plane → ℝ}

theorem smooth_liftPt (q : Vec4) (hf : ContDiffAt ℝ ∞ f w) :
    ContDiffAt ℝ ∞ (liftPt q f) w := by
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i <;> simp [liftPt, pt, mkVec4] <;> fun_prop

theorem tangent (q : Vec4) (hf : DifferentiableAt ℝ f w) (v : Plane) :
    along v (liftPt q f) w = v.1 • basisVec4 1 + v.2 • basisVec4 2 +
      along v f w • basisVec4 3 := by
  have he : liftPt q f = fun y : Plane => (q + (y.1 • basisVec4 1 + y.2 • basisVec4 2)) +
      (f y - q 3) • basisVec4 3 := by
    ext y i
    fin_cases i <;> simp [liftPt, pt, mkVec4, basisVec4]
  have dh := (((hasFDerivAt_fst (𝕜 := ℝ) (p := w)).smul_const (basisVec4 1)).add
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := w)).smul_const (basisVec4 2))).const_add q
  have dd := dh.add ((hf.hasFDerivAt.sub_const (q 3)).smul_const (basisVec4 3))
  unfold along
  rw [he]
  exact congrArg (fun L : Plane →L[ℝ] Vec4 => L v) dd.fderiv

theorem chain_lift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Vec4 → E}
    (hF : DifferentiableAt ℝ F (liftPt q f w)) (hf : ContDiffAt ℝ ∞ f w) (v : Plane) :
    along v (F ∘ liftPt q f) w =
      fderiv ℝ F (liftPt q f w) (v.1 • basisVec4 1 + v.2 • basisVec4 2 +
        along v f w • basisVec4 3) := by
  rw [← tangent q (hf.differentiableAt (by simp))]
  unfold along
  rw [(hF.hasFDerivAt.comp w ((smooth_liftPt q hf).differentiableAt (by simp)).hasFDerivAt).fderiv]
  rfl

theorem chain_x {F : Vec4 → ℝ}
    (hF : DifferentiableAt ℝ F (liftPt q f w)) (hf : ContDiffAt ℝ ∞ f w) :
    along ex (F ∘ liftPt q f) w =
      part 0 F (liftPt q f w) + along ex f w * part 2 F (liftPt q f w) := by
  rw [chain_lift hF hf]
  simp [ex, part, pderiv4]

theorem chain_y {F : Vec4 → ℝ}
    (hF : DifferentiableAt ℝ F (liftPt q f w)) (hf : ContDiffAt ℝ ∞ f w) :
    along ey (F ∘ liftPt q f) w =
      part 1 F (liftPt q f w) + along ey f w * part 2 F (liftPt q f w) := by
  rw [chain_lift hF hf]
  simp [ey, part, pderiv4]


/-- The components of the difference between the tangent plane to
the graph and the horizontal plane, in its preferred trivialization. -/
def defectX (g : Sym2Field4) (q : Vec4) (f : Plane → ℝ) (w : Plane) :=
  along ex f w - A g 1 (liftPt q f w)

def defectY (g : Sym2Field4) (q : Vec4) (f : Plane → ℝ) (w : Plane) :=
  along ey f w - A g 2 (liftPt q f w)

def diskCurl (g : Sym2Field4) (q : Vec4) (f : Plane → ℝ) (w : Plane) :=
  curvature g (liftPt q f w) +
    defectX g q f w * part 2 (A g 2) (liftPt q f w) -
    defectY g q f w * part 2 (A g 1) (liftPt q f w)

theorem radial_transport {a b : Plane → ℝ}
    (ha : DifferentiableAt ℝ a w) (hb : DifferentiableAt ℝ b w)
    (hzero : ∀ᶠ y in 𝓝 w, y.1 * a y + y.2 * b y = 0) :
    along w a w + a w = w.2 * (along ey a w - along ex b w) ∧
    along w b w + b w = -w.1 * (along ey a w - along ex b w) := by
  have eq (v : Plane) :
      w.1 * along v a w + a w * v.1 + (w.2 * along v b w + b w * v.2) = 0 := by
    have hd := ((hasFDerivAt_fst (𝕜 := ℝ) (p := w)).mul ha.hasFDerivAt).add
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := w)).mul hb.hasFDerivAt)
    have h := along_zero (f := Prod.fst * a + Prod.snd * b) hzero v
    unfold along at h
    rw [hd.fderiv] at h
    exact h
  constructor
  · rw [decomp, smul_eq_mul, smul_eq_mul]
    have hh := eq ex
    simp only [ex, mul_one, mul_zero, add_zero] at hh ⊢
    linear_combination hh
  · rw [decomp, smul_eq_mul, smul_eq_mul]
    have hh := eq ey
    simp only [ey, mul_one, mul_zero, add_zero] at hh ⊢
    linear_combination hh

variable {g : Sym2Field4} {U : Set Vec4}

namespace Stationary
variable (h : Stationary g U)
include h

theorem smoothDefects (hr : Regular g U (liftPt q f w)) (hf : ContDiffAt ℝ ∞ f w) :
    ContDiffAt ℝ ∞ (defectX g q f) w ∧ ContDiffAt ℝ ∞ (defectY g q f) w :=
  ⟨(along_smooth hf _).sub ((h.smoothA hr _).comp w (smooth_liftPt _ hf)),
    (along_smooth hf _).sub ((h.smoothA hr _).comp w (smooth_liftPt _ hf))⟩

theorem curl_defect (hr : Regular g U (liftPt q f w)) (hf : ContDiffAt ℝ ∞ f w) :
    along ey (defectX g q f) w - along ex (defectY g q f) w = diskCurl g q f w := by
  have ha := (h.smoothA hr 1).differentiableAt (by simp)
  have hb := (h.smoothA hr 2).differentiableAt (by simp)
  have hp := (smooth_liftPt q hf).differentiableAt (by simp)
  change along ey (fun y => along ex f y - (A g 1 ∘ liftPt q f) y) w -
    along ex (fun y => along ey f y - (A g 2 ∘ liftPt q f) y) w = _
  rw [along_sub ((along_smooth hf _).differentiableAt (by simp)) (ha.comp w hp),
      along_sub ((along_smooth hf _).differentiableAt (by simp)) (hb.comp w hp),
      chain_x hb hf, chain_y ha hf, along_comm hf ey ex]
  unfold diskCurl curvature defectX defectY
  ring

theorem radial_defect (hr : Regular g U (liftPt q f w)) (hf : ContDiffAt ℝ ∞ f w)
    (he : ∀ᶠ y in 𝓝 w, along y f y =
      y.1 * A g 1 (liftPt q f y) + y.2 * A g 2 (liftPt q f y)) :
    along w (defectX g q f) w + defectX g q f w = w.2 * diskCurl g q f w ∧
    along w (defectY g q f) w + defectY g q f w = -w.1 * diskCurl g q f w := by
  rw [← h.curl_defect hr hf]
  obtain ⟨hx,hy⟩ := h.smoothDefects hr hf
  apply radial_transport (hx.differentiableAt (by simp)) (hy.differentiableAt (by simp))
  filter_upwards [he] with y hy'
  rw [decomp, smul_eq_mul, smul_eq_mul] at hy'
  unfold defectX defectY
  linear_combination hy'

end Stationary

end TruthMines.Results.StationaryPrehorizonClosure
