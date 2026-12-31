module

public import TruthMines.Results.Zolotarev.Statement
public import TruthMines.Results.Zolotarev.Anchor

/-!
# A quantitative Cramér–Wold theorem in every integer order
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

variable {d p : ℕ} [NeZero d] {W : Profile} {D q L : ℝ} {μ ν : Measure (Space d)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : Space d → ℝ}

omit [NeZero d] in
lemma exponent_eq (d : ℕ) (hp : 0 < p) :
    exponent d p = 2 * p / (2 * p + d : ℝ) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  unfold exponent loss
  field_simp

/-- All unnormalized operator norm tests, for any nondecreasing weight. -/
theorem Projected.weighted (h : Projected μ ν p D) (hp : 0 < p)
    (hμ : Budget W p μ) (hν : Budget W p ν) (hD : 0 < D) (hf : Smooth f p L) :
    |gap μ ν f| ≤ absolute^p * L / p.factorial *
      W.modulus (loss d / p) (p.factorial * D) := by
  obtain ⟨_,_,g,hg,he⟩ := h.anchor hμ hν hf
  rw [he]
  exact Zolotarev.weighted hg hp hμ hν hD h.uniform.angular

lemma comparison_pos : 0 < comparisonConstant := mul_pos (by norm_num) absolute_pos

/-- Uniform in the order, dimension and available moment. -/
theorem Projected.operator (h : Projected μ ν p D) (hp : 0 < p)
    (hq : (p:ℝ) < q) (hμ : Moment μ q) (hν : Moment ν q) (hf : Smooth f p L) :
    |gap μ ν f| ≤ comparisonConstant^p * L / p.factorial *
      (p.factorial * D * (q/(q-p))) ^ exponent d p := by
  have hc := comparison_pos
  have hl := hf.nonneg
  rcases h.nn.eq_or_lt with he|hd
  · subst D
    rw [h.uniform.angular.eq_zero,gap,sub_self,abs_zero,mul_zero,zero_mul,
      Real.zero_rpow (exponent_pos d p).ne',mul_zero]
  have hv := sub_pos.mpr hq
  have hq' : 0 < q := by linarith
  have hb := absolute_pos
  refine (h.weighted hp (hμ.budget hq) (hν.budget hq) hd hf).trans
    ((mul_le_mul_of_nonneg_left (power_modulus hp hq d (by positivity)) (by positivity)).trans ?_)
  rw [← mul_assoc,comparisonConstant,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have he : (8:ℝ) ≤ 8^p := le_self_pow₀ (by norm_num) hp.ne'
  calc
    _ = 8 * absolute^p * L / p.factorial := by ring
    _ ≤ _ := by gcongr

/-- Coordinate partials bounded by one as in Bobkov and Götze, Theorem 1.2.
Only the compact-support exponent occurs, even for an arbitrarily small
positive surplus of moments. -/
theorem comparison (h : Projected μ ν p D) (hp : 0 < p)
    (hq : (p:ℝ) < q) (hμ : Moment μ q) (hν : Moment ν q) (hf : Coordinate f p) :
    |gap μ ν f| ≤ (comparisonConstant * √d)^p / p.factorial *
      (p.factorial * D * (q/(q-p))) ^ (2*p / (2*p + d : ℝ)) := by
  rw [← exponent_eq d hp,mul_pow]
  exact h.operator hp hq hμ hν hf.smooth

end TruthMines.Zolotarev
