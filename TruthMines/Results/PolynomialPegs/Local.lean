module

public import TruthMines.Results.PolynomialPegs.Certificate
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public noncomputable section

namespace TruthMines.PolynomialPegs
open Polynomial
open scoped ComplexConjugate
variable {d : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Filter Topology Set

theorem sample_cont (z : ℂ) : Continuous (sample (d := d) z) :=
  (sample z).continuous_of_finiteDimensional

theorem norm_diff (z : ℂ) :
    HasStrictFDerivAt (fun u : Frame d => ‖sample z u‖^2)
      (radial z).toContinuousLinearMap (baseFrame d) := by
  let L : Frame d →L[ℝ] ℂ := (sample z).toContinuousLinearMap
  have he := (hasStrictFDerivAt_norm_sq (L (baseFrame d))).comp (baseFrame d)
    L.hasStrictFDerivAt
  have e : (2 • innerSL ℝ (L (baseFrame d))).comp L =
      (radial z).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro x
    have hl : L (baseFrame d) = 1 := sample_base z
    rw [hl]
    simp [Complex.inner,radial_eq,L]
  rw [e] at he
  exact he

namespace Nodes
variable (s : Nodes d ι) (a : ι)

def energy (u : Frame d) : Rest a → ℝ :=
  fun i => ‖sample (s.z i) u‖ ^ 2

theorem energy_diff :
    HasStrictFDerivAt (s.energy a) (s.sectionMap a : Frame d →L[ℝ] (Rest a → ℝ))
      (baseFrame d) := by
  exact (hasStrictFDerivAt_pi (φ := fun i : Rest a => fun u : Frame d =>
    ‖sample (s.z i) u‖^2)
    (φ' := fun i : Rest a => (radial (d := d) (s.z i)).toContinuousLinearMap)).mpr
      (fun i => norm_diff _)

def unwind (y : ι → ℝ) : Frame d :=
  (s.energy_diff a).toOpenPartialHomeomorph (s.energy a) |>.symm (project a y)

omit [DecidableEq ι] in
theorem one_proj : project a (fun _ => 1) = s.energy a (baseFrame d) := by
  ext i
  change (1:ℝ) = ‖sample (s.z i) (baseFrame d)‖^2
  simp

theorem unwind_good :
    ∀ᶠ y in 𝓝 (fun _ : ι => (1:ℝ)),
      ContinuousAt (s.unwind a) y ∧ 0 < (s.unwind a y).1 ∧
      (∀ i, 0 < (sample (s.z i) (s.unwind a y)).re) ∧
      s.energy a (s.unwind a y) = project a y := by
  let e := (s.energy_diff a).toOpenPartialHomeomorph (s.energy a)
  have he : project a (fun _ => 1) ∈ e.target := by
    rw [s.one_proj a]
    exact (s.energy_diff a).image_mem_toOpenPartialHomeomorph_target
  have hc := (project a).continuous_of_finiteDimensional
  have hu : ContinuousAt (s.unwind a) (fun _ => 1) :=
    (e.continuousAt_symm he).comp hc.continuousAt
  have h0 : s.unwind a (fun _ => 1) = baseFrame d := by
    unfold unwind
    rw [s.one_proj a]
    exact e.left_inv (s.energy_diff a).mem_toOpenPartialHomeomorph_source
  have h1 : ∀ᶠ y in 𝓝 (fun _ : ι => (1:ℝ)), ∀ i, 0 < (sample (s.z i) (s.unwind a y)).re := by
    refine eventually_all.mpr fun i => ?_
    have hs : ContinuousAt (fun y => (sample (s.z i) (s.unwind a y)).re) (fun _ => 1) :=
      Complex.continuous_re.continuousAt.comp ((sample_cont (s.z i)).continuousAt.comp hu)
    exact hs.eventually (lt_mem_nhds (by dsimp; rw [h0]; simp))
  filter_upwards [h1, hu.fst.eventually (lt_mem_nhds
    (show 0 < (s.unwind a (fun _ => 1)).1 by rw [h0]; exact one_pos)),
    hc.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds he)] with y hy hpos ht
  exact ⟨(e.continuousAt_symm ht).comp hc.continuousAt,hpos,hy,e.right_inv ht⟩
end Nodes

end TruthMines.PolynomialPegs
