module

public import TruthMines.Results.VacuumCurvatureContinuation.PatchSize
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-! # A segment primitive for coframes on compact strips -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open Average
open TruthMines.Results.VacuumCurvatureContinuation.Frame
open TruthMines.Results.VacuumCurvatureContinuation.Radial
namespace Fermi

abbrev Sheet := V → V →L[ℝ] Col

def shifted (a : V) (B : Sheet) : Sheet := fun u => B (u+a)
def potential (a : V) (B : Sheet) (p : V) :=
  Average.primitive 0 (shifted a B) (p-a)

def rayTo (a p : V) (s : ℝ) := Average.path 0 s (p-a) + a

theorem ray_eq (a p : V) (s : ℝ) : rayTo a p s = (1-s) • p + s • a := by
  rw [rayTo,Average.path_apply,zero_apply]
  module

theorem ray_mem {R : ℝ} {p a : V} {s : ℝ} (ha : a ∈ cone R) (hp : p ∈ cone R)
    (hs : s ∈ Icc (0:ℝ) 1) : rayTo a p s ∈ cone R := by
  rw [ray_eq]
  exact cone_convex R hp ha (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel _ _)

theorem ray_strip {R b : ℝ} {p a : V} {s : ℝ} (ha : a ∈ strip R b) (hp : p ∈ strip R b)
    (hs : s ∈ Icc (0:ℝ) 1) : rayTo a p s ∈ strip R b := by
  refine ⟨ray_mem ha.1 hp.1 hs,?_⟩
  rw [ray_eq]
  change (1-s)*p 0+s*a 0 ≤ b
  linarith [mul_le_mul_of_nonneg_left hp.2 (sub_nonneg.mpr hs.2),mul_le_mul_of_nonneg_left ha.2 hs.1]

theorem potential_eq {R b : ℝ} {p a : V} {B H : Sheet} (ha : a ∈ strip R b)
    (hp : p ∈ strip R b) (he : EqOn H B (strip R b)) :
    potential a B p = potential a H p := by
  apply setIntegral_congr_fun measurableSet_Icc
  intro s hs
  unfold part shifted
  exact DFunLike.congr_fun (he (ray_strip ha hp hs)).symm _

theorem shifted_curl {a u : V} {B : Sheet} (h : ContDiff ℝ 1 B) (v w : V) :
    curl (shifted a B) u v w = curl B (u+a) v w := by
  have he : fderiv ℝ (shifted a B) u = fderiv ℝ B (u+a) :=
    ((h.differentiable one_ne_zero _).hasFDerivAt.comp u
      ((hasFDerivAt_id (𝕜 := ℝ) u).add_const a)).fderiv
  rw [Average.curl,Average.curl,he]

theorem pot_smooth {B : Sheet} (h : ContDiff ℝ 1 B) (a : V) :
    ContDiff ℝ 1 (potential a B) := by
  have he : ContDiff ℝ 1 (shifted a B) := h.comp (contDiff_id.add contDiff_const)
  exact (Average.smooth (μ := volume) (f := part 0 (shifted a B))
    isCompact_Icc (cont_part he _)).comp (contDiff_id.sub contDiff_const)

theorem pot_rate {B : Sheet} (h : ContDiff ℝ 1 B) (a p v : V) :
    fderiv ℝ (potential a B) p v = B p v +
      ∫ s in Icc (0:ℝ) 1, curl B (rayTo a p s) (Average.path 0 s v) (p-a) := by
  have he : ContDiff ℝ 1 (shifted a B) := h.comp (contDiff_id.add contDiff_const)
  have hf : ContDiff ℝ 1 (Average.primitive 0 (shifted a B)) :=
    Average.smooth (μ := volume) (f := part 0 (shifted a B)) isCompact_Icc (cont_part he _)
  have hd : fderiv ℝ (potential a B) p = fderiv ℝ (Average.primitive 0 (shifted a B)) (p-a) :=
    ((hf.differentiable one_ne_zero _).hasFDerivAt.comp p
      ((hasFDerivAt_id (𝕜 := ℝ) p).sub_const a)).fderiv
  rw [hd,diff_primitive he]
  simp only [zero_apply,map_zero,sub_zero,shifted_curl h]
  rw [show shifted a B (p-a) = B p by simp [shifted]]
  rfl

end Fermi

end TruthMines.Results.VacuumCurvatureContinuation
