module

public import TruthMines.Results.Zolotarev.BlindSpots

/-!
# Normalizing all partial derivatives of the separating test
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
open TruthMines.Core.Analysis.TransportDual TruthMines.FourierTransport
open Finset
open scoped ContDiff

open TruthMines.WeightedFourier
open TruthMines.SlicingSharpness hiding axis

namespace Plates

open TruthMines.Core.Probability.ProbabilityMixtures
open TruthMines.SlicingSharpness renaming axis → along, noise → jitter, band → strata

variable {d n p : ℕ} {S : Set (Space d)} {f : Space d → ℝ} {r h H : ℝ}

lemma coordinate_of_smooth (hf : Smooth f p 1) : Coordinate f p := by
  refine ⟨hf.regular,fun x a => ?_⟩
  rw [← Real.norm_eq_abs]
  exact ((iteratedFDeriv ℝ p f x).le_opNorm _).trans (by simpa using hf.bound x)

def factor (d : ℕ) := 2 * (1+√d)

lemma factor_pos (d : ℕ) : 0 < factor d := by unfold factor; positivity

def meshRadius (d : ℕ) (h : ℝ) := h / factor d / 2

lemma mesh_pos (d : ℕ) (hh : 0 < h) : 0 < meshRadius d h := by
  have := factor_pos d
  unfold meshRadius
  positivity

lemma mesh_small (d : ℕ) (hh : 0 < h) :
    2 * meshRadius d h ≤ h ∧ 2 * meshRadius d h * √d ≤ h/2 := by
  rw [meshRadius,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have he := factor_pos d
  constructor
  · rw [div_le_iff₀ he]
    exact le_mul_of_one_le_right hh.le (by unfold factor; linarith [Real.sqrt_nonneg d])
  rw [div_mul_eq_mul_div,div_le_div_iff₀ he (by norm_num)]
  unfold factor
  linarith

def gain (d n p : ℕ) (H : ℝ) :=
  (1 / (2:ℝ)^n / 2) / ((5:ℝ)^d * H * factor d ^ p)

lemma gain_pos (d n p : ℕ) (hH : 0 < H) : 0 < gain d n p H := by
  have := factor_pos d
  unfold gain
  positivity

lemma normalize {μ ν : Measure (Space d)}
    (hd : Detects S (meshRadius d h) f p H) (hH : 0 < H) (hh : 0 < h)
    (hs : 1 / (2:ℝ)^n / 2 ≤ gap μ ν f) :
    ∃ g, Smooth g p 1 ∧ gain d n p H * h^p ≤ gap μ ν g := by
  have hc := factor_pos d
  let c := h^p / (5^d * H * factor d ^ p)
  have he : 0 < c := by unfold c; positivity
  refine ⟨c • f,⟨hd.smooth.regular.const_smul c,fun x => ?_⟩,?_⟩
  · rw [iteratedFDeriv_const_smul_apply (hd.smooth.regular.of_le (by simp)).contDiffAt,
      norm_smul,Real.norm_eq_abs,abs_of_pos he]
    refine (mul_le_mul_of_nonneg_left (hd.smooth.bound x) he.le).trans_eq ?_
    rw [meshRadius,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),div_pow]
    unfold c
    field_simp
  have hv : gap μ ν (c • f) = c * gap μ ν f := by
    simp only [gap,Pi.smul_apply,smul_eq_mul,integral_const_mul,mul_sub]
  rw [hv]
  exact (show gain d n p H * h^p = c * (1/2^n/2) by unfold gain c; ring).le.trans
    (mul_le_mul_of_nonneg_left hs he.le)

end Plates

end TruthMines.Zolotarev
