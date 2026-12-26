module

public import TruthMines.Results.StationaryPrehorizonClosure.Pullback
public import TruthMines.Results.StationaryPrehorizonClosure.VectorSystem
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
open Filter Set
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness

namespace TruthMines.Results.StationaryPrehorizonClosure

/-! # Centered graph germs -/

variable {g : Sym2Field4} {U : Set Vec4} {p q : Vec4} {w : Plane} {f : Plane → ℝ}

def OnLeaf (g : Sym2Field4) (U : Set Vec4) (q : Vec4) (f : Plane → ℝ) (w : Plane) :=
  ContDiffAt ℝ ∞ f w ∧ Regular g U (liftPt q f w) ∧ X g (liftPt q f w) = 0 ∧
  defectX g q f w = 0 ∧ defectY g q f w = 0

def Leaf (g : Sym2Field4) (U : Set Vec4) (q : Vec4) (f : Plane → ℝ) :=
  f 0 = q 3 ∧ ∀ᶠ w in 𝓝 (0 : Plane), OnLeaf g U q f w

theorem Leaf.horizontal (hl : Leaf g U q f) : horizontalGraph (A g 1) (A g 2) q f := by
  refine ⟨hl.1, ?_⟩
  filter_upwards [hl.2] with w hw
  obtain ⟨hf,_,_,hx,hy⟩ := hw
  refine ⟨hf.differentiableAt (by simp), ?_⟩
  intro v
  change along v f w = _
  rw [decomp, smul_eq_mul, smul_eq_mul, sub_eq_zero.mp hx, sub_eq_zero.mp hy]
  rfl

theorem PrehorizonAt.null (hp : PrehorizonAt g U p) : X g p = 0 := by
  obtain ⟨φ, hφ, hv⟩ := hp
  have he : graph p φ (xy p) = p := by
    unfold graph
    rw [hφ]
    ext i
    fin_cases i <;> rfl
  have hx := hv.self_of_nhds.2.2.1
  rw [he] at hx
  exact hx

theorem translate (a : Plane) (hf : ContDiffAt ℝ ∞ f (a + w)) :
    ContDiffAt ℝ ∞ (fun u => f (a + u)) w ∧
    fderiv ℝ (fun u => f (a + u)) w = fderiv ℝ f (a + w) := by
  have ht : ContDiff ℝ ∞ (fun u : Plane => a + u) := by fun_prop
  refine ⟨hf.comp w ht.contDiffAt, ?_⟩
  exact (((hf.differentiableAt (by simp)).hasFDerivAt).comp w
    ((hasFDerivAt_id (𝕜 := ℝ) w).const_add a)).fderiv

namespace Stationary
variable (h : Stationary g U)
include h

theorem slope_iff (hr : Regular g U p) (i : Ix) (x : ℝ) :
    x - A g i p = 0 ↔ g p 0 i + g p 0 3 * x = 0 := by
  rw [h.sym hr.mem 0 i, h.sym hr.mem 0 3, sub_eq_zero, A, eq_div_iff hr.trans.ne']
  change x * c g p = -α g i p ↔ α g i p + c g p * x = 0
  constructor <;> intro he <;> linarith

theorem leaf_of_prehorizon (hr : Regular g U q) (hq : PrehorizonAt g U q) :
    ∃ f, Leaf g U q f := by
  obtain ⟨φ, hφ, hv⟩ := hq
  let f := fun w => φ (xy q + w)
  have hi : f 0 = q 3 := by simpa [f]
  have he (w : Plane) : liftPt q f w = graph q φ (xy q + w) := rfl
  have ht : Tendsto (fun w => xy q + w) (𝓝 (0 : Plane)) (𝓝 (xy q)) := by
    have hc : Continuous (fun w => xy q + w) := by fun_prop
    simpa using hc.tendsto 0
  have hg := ht.eventually hv
  have hd : ContDiffAt ℝ ∞ f 0 := (translate (xy q) hg.self_of_nhds.1).1
  have h0 : liftPt q f 0 = q := by simp [liftPt, hi, pt_zero]
  have hm : ∀ᶠ w in 𝓝 (0 : Plane), Regular g U (liftPt q f w) :=
    (smooth_liftPt q hd).continuousAt.eventually (by rw [h0]; exact h.regular_nhds hr)
  refine ⟨f, hi, ?_⟩
  filter_upwards [hg, hm] with w hw hr'
  obtain ⟨hf, _, hx, h1, h2⟩ := hw
  obtain ⟨hd', hf'⟩ := translate (xy q) hf
  change fderiv ℝ f w = _ at hf'
  refine ⟨hd', hr', hx, (h.slope_iff hr' 1 _).mpr ?_, (h.slope_iff hr' 2 _).mpr ?_⟩
  · rw [he, along, hf']
    exact h1
  · rw [he, along, hf']
    exact h2

theorem prehorizon_of_leaf (hf : Leaf g U q f) : PrehorizonAt g U q := by
  let φ := fun a => f (-xy q + a)
  have hi : φ (xy q) = q 3 := by simpa [φ] using hf.1
  have he (a : Plane) : graph q φ a = liftPt q f (-xy q + a) := by
    change graph q φ a = graph q (fun y => f (-xy q + a)) (xy q + (-xy q + a))
    rw [add_neg_cancel_left]
    rfl
  have ht : Tendsto (fun a => -xy q + a) (𝓝 (xy q)) (𝓝 (0 : Plane)) := by
    have hc : Continuous (fun w => -xy q + w) := by fun_prop
    simpa using hc.tendsto (xy q)
  refine ⟨φ, hi, ?_⟩
  filter_upwards [ht.eventually hf.2] with a ha
  obtain ⟨hs, hr, hx, h1, h2⟩ := ha
  obtain ⟨hd, hf'⟩ := translate (-xy q) hs
  change fderiv ℝ φ a = _ at hf'
  rw [he, hf']
  exact ⟨hd, hr.mem, hx, (h.slope_iff hr 1 _).mp h1, (h.slope_iff hr 2 _).mp h2⟩

end Stationary
end TruthMines.Results.StationaryPrehorizonClosure
