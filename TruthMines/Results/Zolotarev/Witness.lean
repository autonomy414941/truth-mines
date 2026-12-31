module

public import TruthMines.Results.Zolotarev.Statement
public import TruthMines.Results.Zolotarev.Diagonal

/-!
# Sharp dependence on dimension and derivative order
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.Zolotarev

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar
open TruthMines.MomentSlicing hiding loss
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold (gap massBeyond axis)
open TruthMines.Core.Analysis.TransportDual TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open Finset
open scoped ContDiff

open TruthMines.WeightedFourier
open TruthMines.SlicingSharpness hiding axis

namespace Examples

open TruthMines.Core.Analysis.FourierTransport.Sharp TruthMines.Core.Probability.ProbabilityMixtures

open TruthMines.CramerWold (unitDir unitDir_norm unitDir_scale)

variable {d n p : ℕ} {v : Space d}

lemma projection (p : ℕ) {μ ν : Measure (Space d)}
    (he : ∀ f : Space d → ℝ, Continuous f →
      gap μ ν f = 2/2^p * diff (fun j => f ((j:ℝ) • v)) p 0) :
    Projected μ ν p (2/2^p * ‖v‖^p) := by
  refine ⟨by positivity,fun e hu g L hg => ?_⟩
  have hh : Continuous (fun x => g ⟪x,e⟫) := hg.regular.continuous.comp (by fun_prop)
  have ht := hg.difference 0 ⟪v,e⟫ 0
  have hl := hg.nonneg
  have hv : ‖⟪v,e⟫‖ ≤ ‖v‖ := by simpa [hu] using norm_inner_le_norm (𝕜 := ℝ) v e
  rw [he _ hh,abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)/2^p)]
  simp only [real_inner_smul_left]
  simp only [zero_add,smul_eq_mul] at ht
  exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans (by rw [mul_left_comm]; gcongr)

lemma size_pos (hp : 0 < p) : 0 < size p := by unfold size; positivity

theorem example_pair (d : ℕ) [NeZero d] (hp : 0 < p) :
    ∃ U : Pair d, Inside U.l.μ 1 ∧ Inside U.r.μ 1 ∧ Projected U.l.μ U.r.μ p (size p) ∧
      ∃ f : Space d → ℝ, Coordinate f p ∧ gap U.l.μ U.r.μ f = (√d)^p * size p := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hd := NeZero.pos d
  have hv : ones d ≠ 0 := norm_ne_zero_iff.mp (by rw [ones_norm]; positivity)
  let v := (p:ℝ)⁻¹ • unitDir (ones d)
  have hn : ‖v‖ = (p:ℝ)⁻¹ := by
    rw [show v = (p:ℝ)⁻¹ • unitDir (ones d) from rfl,norm_smul,unitDir_norm hv,Real.norm_of_nonneg (by positivity),mul_one]
  have ha : ⟪ones d,v⟫ = (p:ℝ)⁻¹ * √d := by
    have hu : ⟪ones d,unitDir (ones d)⟫ = √d := by
      conv_lhs => lhs; rw [← unitDir_scale hv]
      rw [real_inner_smul_left,real_inner_self_eq_norm_sq,unitDir_norm hv,ones_norm]
      ring
    rw [show v = (p:ℝ)⁻¹ • unitDir (ones d) from rfl,real_inner_smul_right,hu]
  obtain ⟨U,hl,hr,he⟩ := stencil hp v
  have hs := projection p he
  rw [hn,mul_inv_cancel₀ hp'.ne'] at hl hr
  rw [hn] at hs
  refine ⟨U,hl,hr,hs,probe d p,probe_coordinate d p,?_⟩
  rw [he _ (probe_coordinate d p).regular.continuous,probe_diff,ha,mul_pow,size]
  ring

end Examples

end TruthMines.Zolotarev
