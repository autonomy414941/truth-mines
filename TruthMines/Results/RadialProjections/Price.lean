module

public import TruthMines.Results.RadialProjections.Mixture

/-!
# Average projection price of the symmetric mixture
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.RadialProjections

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
open TruthMines.Zolotarev TruthMines.Zolotarev.Plates
open TruthMines.Core.Probability.ProbabilityMixtures
open TruthMines.SlicingSharpness renaming axis → along, noise → jitter, band → strata

variable {n m k p : ℕ} {x y θ : Space (n+2)} {h s L : ℝ} {i j : Index n m}
variable {g : ℝ → ℝ} [NeZero m]

lemma Spacing.projection (hs : Spacing k m h) (p : ℕ) (θ : Space (n+2)) (hg : Continuous g) :
    gap (pair n m k p h true) (pair n m k p h false) (fun x => g ⟪x,θ⟫) =
      (∑ i : Index n m, observationGap i h k θ (parity p g)) / Fintype.card (Index n m) := by
  let G := fun x => g ⟪x,θ⟫
  have hc : Continuous G := by unfold G; fun_prop
  have he (b : Bool) : (∫ x, parity p g ⟪x,θ⟫ ∂spread n m k h b) =
      ((∫ x, G x ∂spread n m k h b) + (-1:ℝ)^p * ∫ x, G (-x) ∂spread n m k h b)/2 := by
    have hi := hs.bounded n b
    have hj : Integrable (fun x => G (-x)) (spread n m k h b) := hi.int (by fun_prop)
    simp only [parity,← inner_neg_left,integral_div]
    exact congrArg (· / 2) ((integral_add (hi.int hc) (hj.const_mul ((-1:ℝ)^p))).trans
      (by rw [integral_const_mul]))
  have hmid : gap (pair n m k p h true) (pair n m k p h false) G =
      gap (spread n m k h true) (spread n m k h false) (fun x => parity p g ⟪x,θ⟫) := by
    rw [gap,hs.sym_mean _ _ hc,hs.sym_mean _ _ hc,gap,he,he]
    by_cases hp : Even p
    · simp only [swap,ite_eq_left hp,hp.neg_one_pow]; ring
    simp only [swap,ite_eq_right hp,(Nat.not_even_iff_odd.mp hp).neg_one_pow,Bool.not_false,Bool.not_true]
    ring
  have ht : Continuous (fun x => parity p g ⟪x,θ⟫) := by unfold parity; fun_prop
  refine hmid.trans ?_
  rw [gap,hs.mean _ ht,hs.mean _ ht,← sub_div,← sum_sub_distrib]
  simp only [observation,observationGap,signal,Plates.read]

lemma Spacing.zero (hs : Spacing k m h) (p : ℕ) (θ : Space (n+2))
    {l : ℕ} (hl : l ≤ k) (c : ℝ) :
    gap (pair n m k p h true) (pair n m k p h false) (fun x => c * ⟪x,θ⟫^l) = 0 := by
  rw [hs.projection p θ (g := fun z => c * z^l) (by fun_prop)]
  have he : parity p (fun z => c * z^l) =
      fun z => ((c + (-1:ℝ)^p*c*(-1)^l)/2) * z^l := by
    ext z
    rw [parity,show -z = -1 * z by ring,mul_pow]
    ring
  simp only [he,observationGap,signal_monomial hl,sum_const_zero,zero_div]

def charge (d p : ℕ) := price d p * quota d

omit [NeZero m] in
lemma charge_pos (d p : ℕ) : 0 < charge d p := mul_pos (price_pos d p) (quota_pos d)

lemma Spacing.transform_price (hs : Spacing (steps (n+2) p) m h) (hp : 0 < p)
    (ht : (p:ℝ) < s) (hθ : ‖θ‖ = 1) (hg : Growth g p L) :
    |gap (pair n m (steps (n+2) p) p h true) (pair n m (steps (n+2) p) p h false)
      (fun x => transform s g ⟪x,θ⟫)| ≤ L * charge (n+2) p * h^p / (m:ℝ)^(n+2) := by
  have hL := hg.nn
  have hc := charge_pos (n+2) p
  have hh := hs.pos
  have hF := hg.continuous hp ht
  rw [hs.projection _ _ hF,abs_div,index_count,Nat.cast_pow,abs_of_nonneg (by positivity : 0 ≤ (m:ℝ)^(n+2))]
  refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs ..).trans ?_) (by positivity : 0 ≤ (m:ℝ)^(n+2))
  by_cases ha : coord θ = 0
  · have hm : Continuous (parity p (transform s g)) := by unfold parity; fun_prop
    have hz (i : Index n m) : observationGap i h (steps (n+2) p) θ (parity p (transform s g)) = 0 :=
      zero_observation ha i h (p+(n+2)) hm
    simp only [hz,abs_zero,sum_const_zero]
    positivity
  refine (sum_le_sum (fun i _ => hs.price hp ha hθ i hg ht)).trans ?_
  rw [← mul_sum,charge]
  have hP := price_pos (n+2) p
  exact (mul_le_mul_of_nonneg_left (separated_total _ (focus_separated ha))
    (by positivity)).trans_eq (by ring)

end TruthMines.RadialProjections
