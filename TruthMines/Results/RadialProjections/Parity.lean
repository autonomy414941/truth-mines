module

public import TruthMines.Results.RadialProjections.Pareto

/-!
# Matching the parity of the surviving homogeneous term
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.RadialProjections

open TruthMines.EvenSlicing TruthMines.Core.MeasureTheory.OrthogonalHaar
open TruthMines.MomentSlicing hiding loss
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold (gap massBeyond axis)
open TruthMines.Core.Analysis.TransportDual TruthMines.FourierTransport
open Finset
open scoped ContDiff

open TruthMines.WeightedFourier
open TruthMines.SlicingSharpness hiding axis
open TruthMines.Zolotarev TruthMines.Zolotarev.Plates
open TruthMines.Core.Probability.ProbabilityMixtures
open TruthMines.SlicingSharpness renaming axis → along, noise → jitter, band → strata

open TruthMines.CramerWold.Sharp

variable {p : ℕ} {s a L : ℝ} {g : ℝ → ℝ}

def parity (p : ℕ) (g : ℝ → ℝ) (x : ℝ) := (g x + (-1:ℝ)^p * g (-x))/2

lemma parity_neg (p : ℕ) (g : ℝ → ℝ) (x : ℝ) :
    parity p g (-x) = (-1:ℝ)^p * parity p g x := by
  have he : (-1:ℝ)^p * (-1)^p = 1 := by rw [← mul_pow]; simp
  simp only [parity,neg_neg]
  linear_combination -(g (-x))/2 * he

lemma Growth.parity (h : Growth g p L) : Growth (parity p g) p L := by
  have hc := h.cont
  refine ⟨by unfold RadialProjections.parity; fun_prop,h.nn,fun x => ?_⟩
  rw [RadialProjections.parity,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),
    div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,mul_two]
  exact add_le_add (h.bound x) (by simpa only [abs_neg] using h.bound (-x))

lemma parity_transform (h : Growth g p L) (hp : 0 < p) (hs : (p:ℝ) < s) :
    parity p (transform s g) = transform s (parity p g) := by
  ext x
  have hi := (h.int hp hs (-x)).const_mul ((-1:ℝ)^p)
  simp only [neg_mul] at hi
  simp only [parity,transform,neg_mul,integral_div,integral_add (h.int hp hs x) hi,
    integral_const_mul]

lemma Growth.polynomial (h : Growth g p L) (hp : 0 < p) (hs : (p:ℝ) < s)
    (ha : 0 < a) :
    ∃ c : ℝ, ∀ x : ℝ, |x| ≤ a →
      |RadialProjections.parity p (transform s g) x - c * x^p| ≤ 2 * L * a^p := by
  let F := RadialProjections.parity p (transform s g)
  let c := F a / a^p
  have he (x : ℝ) (hx : |x| ≤ a) : |F |x| - c * |x|^p| ≤ 2 * L * a^p := by
    have hu := h.parity.approx hp hs (div_nonneg (abs_nonneg x) ha.le) ((div_le_one ha).mpr hx) a
    rw [← parity_transform h hp hs,mul_div_cancel₀ _ ha.ne',div_pow,abs_of_pos ha] at hu
    change |F |x| - |x|^p / a^p * F a| ≤ _ at hu
    rwa [show c * |x|^p = |x|^p / a^p * F a by unfold c; ring]
  refine ⟨c,fun x hx => ?_⟩
  have ht := he x hx
  rcases le_total 0 x with hn|hn
  · rwa [abs_of_nonneg hn] at ht
  rw [abs_of_nonpos hn,show F (-x) = (-1:ℝ)^p * F x from parity_neg ..,
    ← neg_one_mul x,mul_pow,show (-1:ℝ)^p * F x - c * ((-1)^p * x^p) =
      (-1:ℝ)^p * (F x - c * x^p) by ring,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] at ht
  exact ht

end TruthMines.RadialProjections
