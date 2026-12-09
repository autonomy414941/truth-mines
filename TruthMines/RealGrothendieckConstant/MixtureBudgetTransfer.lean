import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TruthMines.RealGrothendieckConstant.TensorFeatureTransfer

/-!
# Multi-Channel Signed Head Cancellation and Outward Interval/Tail Budget Transfer

In a convex mixture `H(t) = ∑_{r : Fin R} w_r H_r(t)` of sign-realizable rounding kernels
`((2 / π) · H_r)` (such as our five-variable cubic-preprocessed channels combined with closed-form
`1`-dimensional Sheppard hyperplane channels), harmonics `t^k` (`2 ≤ k ≤ N + 1`) cancel *across*
channels with opposite signs before absolute values are taken.

This module proves `mixture_denominator_ge_of_budgets` and
`realGrothendieckConstant_lt_of_mixtureBudgets`:

Given:
* weights `w : Fin R → ℝ` with `0 ≤ w r` and `∑ r, w r = 1`,
* odd power-series expansions `H_r(t) = ∑'_{k : ℕ} c_{r, k} t^k` (`c_{r, 0} = 0`) on `[-1, 1]`
  such that `(2 / π) · H_r` is sign-realizable for each `r`,
* finite rational/real head approximations `cApprox : Fin R → ℕ → ℝ` through degree `N + 1` with
  per-channel `ℓ¹` head error `∑ k ∈ Finset.range (N + 1), |c r (k + 1) - cApprox r (k + 1)| ≤ headErr r`,
* per-channel infinite tail bounds `∑' k : ℕ, |c r (k + N + 2)| ≤ tailBound r`,

the mixture denominator `Γ = c_1 - ∑'_{j : ℕ} |c_{j + 2}|` satisfies

`Γ ≥ (∑ r, w r * cApprox r 1) - (∑ j ∈ Finset.range N, |∑ r, w r * cApprox r (j + 2)|)`
`    - ∑ r, w r * (headErr r + tailBound r)`.

Whenever `0 < Γ₀ ≤` that lower bound and `π < piHi ≤ 2 * B * Γ₀`, we obtain
`realGrothendieckConstant < B`.
-/

set_option autoImplicit false

namespace TruthMines.RealGrothendieckConstant

noncomputable section

private lemma summable_shift_real {f : ℕ → ℝ} (hf : Summable f) (M : ℕ) :
    Summable (fun j : ℕ => f (j + M)) :=
  (summable_nat_add_iff M).mpr hf

private lemma tsum_finset_sum_fin {R : ℕ}
    (f : Fin R → ℕ → ℝ) (hf : ∀ r : Fin R, Summable (f r)) :
    (∑' k : ℕ, ∑ r : Fin R, f r k) = ∑ r : Fin R, ∑' k : ℕ, f r k := by
  have haux : ∀ (S : Finset (Fin R)),
      (∑' k : ℕ, ∑ r ∈ S, f r k) = ∑ r ∈ S, ∑' k : ℕ, f r k := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert r₀ S hr₀ ih =>
      have hf₀ : Summable (f r₀) := hf r₀
      have hfS : Summable (fun k => ∑ r ∈ S, f r k) :=
        summable_sum fun r _ => hf r
      have hcongr : (fun k => ∑ r ∈ insert r₀ S, f r k) =
          fun k => f r₀ k + ∑ r ∈ S, f r k := by
        ext k; exact Finset.sum_insert hr₀
      rw [hcongr, hf₀.tsum_add hfS, Finset.sum_insert hr₀, ih]
  exact haux Finset.univ

private lemma tsum_split_prefix (g : ℕ → ℝ) (hg : Summable g) (M : ℕ) :
    (∑' k : ℕ, g k) = (∑ k ∈ Finset.range M, g k) + ∑' k : ℕ, g (k + M) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hgM : Summable (fun k : ℕ => g (k + M)) := summable_shift_real hg M
    rw [ih, Finset.sum_range_succ, hgM.tsum_eq_zero_add]
    simp only [zero_add]
    have hassoc : (fun k : ℕ => g (k + 1 + M)) = fun k : ℕ => g (k + (M + 1)) := by
      ext k; congr 1; omega
    rw [hassoc]
    ring

private lemma mixture_denom_abstract (cmix capx : ℕ → ℝ) (N : ℕ) {E T : ℝ}
    (hsum_all : Summable (fun k : ℕ => |cmix k|))
    (hhead_diff : ∑ k ∈ Finset.range (N + 1), |cmix (k + 1) - capx (k + 1)| ≤ E)
    (htail_le : (∑' j : ℕ, |cmix (j + (N + 2))|) ≤ T) :
    capx 1 - (∑ j ∈ Finset.range N, |capx (j + 2)|) - (E + T) ≤
      cmix 1 - ∑' j : ℕ, |cmix (j + 2)| := by
  have hsum_mix : Summable (fun j : ℕ => |cmix (j + 2)|) :=
    summable_shift_real hsum_all 2
  have hsplit := tsum_split_prefix (fun j : ℕ => |cmix (j + 2)|) hsum_mix N
  have hshift_eq : (∑' j : ℕ, |cmix (j + (N + 2))|) = ∑' k : ℕ, |cmix (k + N + 2)| := by
    refine tsum_congr fun k => by rw [Nat.add_assoc]
  have htail_mix : (∑' k : ℕ, |cmix (k + N + 2)|) ≤ T := by
    rwa [← hshift_eq]
  have h1 : capx 1 - cmix 1 ≤ |cmix 1 - capx 1| := by
    rw [abs_sub_comm]; exact le_abs_self _
  have h2 : ∑ j ∈ Finset.range N, (|cmix (j + 2)| - |capx (j + 2)|) ≤
      ∑ j ∈ Finset.range N, |cmix (j + 2) - capx (j + 2)| :=
    Finset.sum_le_sum fun j _ => abs_sub_abs_le_abs_sub (cmix (j + 2)) (capx (j + 2))
  have hcomb : |cmix 1 - capx 1| + (∑ j ∈ Finset.range N, |cmix (j + 2) - capx (j + 2)|) =
      ∑ k ∈ Finset.range (N + 1), |cmix (k + 1) - capx (k + 1)| := by
    rw [Finset.sum_range_succ']
    ring
  have hhead_mix :
      (capx 1 - cmix 1) + (∑ j ∈ Finset.range N, (|cmix (j + 2)| - |capx (j + 2)|)) ≤ E :=
    ((add_le_add h1 h2).trans_eq hcomb).trans hhead_diff
  have hsum_split : (∑ j ∈ Finset.range N, (|cmix (j + 2)| - |capx (j + 2)|)) =
      (∑ j ∈ Finset.range N, |cmix (j + 2)|) - ∑ j ∈ Finset.range N, |capx (j + 2)| :=
    Finset.sum_sub_distrib _ _
  linarith

/-- Signed cross-channel head cancellation plus per-channel `ℓ¹` head error and infinite tail
bounds lower-bound the mixture majorant denominator `c_1 - ∑'_{j : ℕ} |c_{j + 2}|`. -/
theorem mixture_denominator_ge_of_budgets {R : ℕ}
    (w : Fin R → ℝ) (hw : ∀ r, 0 ≤ w r)
    (c cApprox : Fin R → ℕ → ℝ) (N : ℕ)
    (headErr tailBound : Fin R → ℝ)
    (hsum : ∀ r, Summable (fun k : ℕ => |c r k|))
    (hhead : ∀ r, (∑ k ∈ Finset.range (N + 1), |c r (k + 1) - cApprox r (k + 1)|) ≤ headErr r)
    (htail : ∀ r, (∑' k : ℕ, |c r (k + N + 2)|) ≤ tailBound r) :
    (∑ r : Fin R, w r * cApprox r 1) -
        (∑ j ∈ Finset.range N, |∑ r : Fin R, w r * cApprox r (j + 2)|) -
        (∑ r : Fin R, w r * (headErr r + tailBound r)) ≤
      (∑ r : Fin R, w r * c r 1) -
        ∑' j : ℕ, |∑ r : Fin R, w r * c r (j + 2)| := by
  have hsum_all : Summable (fun k : ℕ => |∑ r : Fin R, w r * c r k|) := by
    have hdom : Summable (fun k : ℕ => ∑ r : Fin R, w r * |c r k|) :=
      summable_sum fun r _ => (hsum r).mul_left (w r)
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) ?_ hdom
    intro k
    calc
      |∑ r : Fin R, w r * c r k|
          ≤ ∑ r : Fin R, |w r * c r k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ r : Fin R, w r * |c r k| := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [abs_mul, abs_of_nonneg (hw r)]
  have hhead_diff : (∑ k ∈ Finset.range (N + 1),
      |(∑ r : Fin R, w r * c r (k + 1)) - ∑ r : Fin R, w r * cApprox r (k + 1)|) ≤
      ∑ r : Fin R, w r * headErr r := by
    calc
      (∑ k ∈ Finset.range (N + 1),
          |(∑ r : Fin R, w r * c r (k + 1)) - ∑ r : Fin R, w r * cApprox r (k + 1)|)
          ≤ ∑ k ∈ Finset.range (N + 1), ∑ r : Fin R, w r * |c r (k + 1) - cApprox r (k + 1)| := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hsub_eq : (∑ r : Fin R, w r * c r (k + 1)) - (∑ r : Fin R, w r * cApprox r (k + 1)) =
                ∑ r : Fin R, w r * (c r (k + 1) - cApprox r (k + 1)) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun r _ => by ring
            rw [hsub_eq]
            calc
              |∑ r : Fin R, w r * (c r (k + 1) - cApprox r (k + 1))|
                  ≤ ∑ r : Fin R, |w r * (c r (k + 1) - cApprox r (k + 1))| :=
                    Finset.abs_sum_le_sum_abs _ _
              _ = ∑ r : Fin R, w r * |c r (k + 1) - cApprox r (k + 1)| := by
                    refine Finset.sum_congr rfl fun r _ => ?_
                    rw [abs_mul, abs_of_nonneg (hw r)]
      _ = ∑ r : Fin R, w r * (∑ k ∈ Finset.range (N + 1), |c r (k + 1) - cApprox r (k + 1)|) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => by rw [Finset.mul_sum]
      _ ≤ ∑ r : Fin R, w r * headErr r :=
            Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hhead r) (hw r)
  have htail_le : (∑' j : ℕ, |∑ r : Fin R, w r * c r (j + (N + 2))|) ≤
      ∑ r : Fin R, w r * tailBound r := by
    have hshift_r : ∀ r : Fin R, Summable (fun j : ℕ => |c r (j + (N + 2))|) :=
      fun r => summable_shift_real (hsum r) (N + 2)
    have hdom_tail : ∀ r : Fin R, Summable (fun j : ℕ => w r * |c r (j + (N + 2))|) :=
      fun r => (hshift_r r).mul_left (w r)
    have hsum_dom : Summable (fun j : ℕ => ∑ r : Fin R, w r * |c r (j + (N + 2))|) :=
      summable_sum fun r _ => hdom_tail r
    have hmix_tail : Summable (fun j : ℕ => |∑ r : Fin R, w r * c r (j + (N + 2))|) := by
      refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) ?_ hsum_dom
      intro j
      calc
        |∑ r : Fin R, w r * c r (j + (N + 2))|
            ≤ ∑ r : Fin R, |w r * c r (j + (N + 2))| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ r : Fin R, w r * |c r (j + (N + 2))| := by
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [abs_mul, abs_of_nonneg (hw r)]
    calc
      (∑' j : ℕ, |∑ r : Fin R, w r * c r (j + (N + 2))|)
          ≤ ∑' j : ℕ, ∑ r : Fin R, w r * |c r (j + (N + 2))| := by
            refine hmix_tail.tsum_le_tsum ?_ hsum_dom
            intro j
            calc
              |∑ r : Fin R, w r * c r (j + (N + 2))|
                  ≤ ∑ r : Fin R, |w r * c r (j + (N + 2))| := Finset.abs_sum_le_sum_abs _ _
              _ = ∑ r : Fin R, w r * |c r (j + (N + 2))| := by
                    refine Finset.sum_congr rfl fun r _ => ?_
                    rw [abs_mul, abs_of_nonneg (hw r)]
      _ = ∑ r : Fin R, ∑' j : ℕ, w r * |c r (j + (N + 2))| :=
            tsum_finset_sum_fin _ hdom_tail
      _ = ∑ r : Fin R, w r * ∑' j : ℕ, |c r (j + N + 2)| := by
            refine Finset.sum_congr rfl fun r _ => ?_
            have hts : (∑' j : ℕ, |c r (j + (N + 2))|) = ∑' j : ℕ, |c r (j + N + 2)| :=
              tsum_congr fun j => by rw [Nat.add_assoc]
            rw [(hshift_r r).tsum_mul_left (w r), hts]
      _ ≤ ∑ r : Fin R, w r * tailBound r :=
            Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (htail r) (hw r)
  have habs := @mixture_denom_abstract
    (fun k => ∑ r : Fin R, w r * c r k)
    (fun k => ∑ r : Fin R, w r * cApprox r k)
    N (∑ r : Fin R, w r * headErr r) (∑ r : Fin R, w r * tailBound r)
    hsum_all hhead_diff htail_le
  have hw_dist : (∑ r : Fin R, w r * headErr r) + ∑ r : Fin R, w r * tailBound r =
      ∑ r : Fin R, w r * (headErr r + tailBound r) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => by ring
  rwa [hw_dist] at habs

/-- End-to-end multi-channel upper-bound theorem on `realGrothendieckConstant`:
combining a convex mixture of sign-realizable kernels `(2 / π) · H_r`, signed cross-channel
head cancellation through degree `N + 1`, per-channel head error and tail budgets, and an upper
rational bound `Real.pi < piHi` with `piHi ≤ 2 * B * Γ₀` yields `realGrothendieckConstant < B`. -/
theorem realGrothendieckConstant_lt_of_mixtureBudgets {R : ℕ}
    (w : Fin R → ℝ) (hw_nn : ∀ r, 0 ≤ w r) (hw_sum : ∑ r : Fin R, w r = 1)
    (H : Fin R → ℝ → ℝ) (c cApprox : Fin R → ℕ → ℝ) (N : ℕ)
    (headErr tailBound : Fin R → ℝ)
    {Γ₀ piHi B : ℝ}
    (hreal : ∀ r, IsSignRealizableKernel (fun t => (2 / Real.pi) * H r t))
    (hsum : ∀ r, Summable (fun k : ℕ => |c r k|))
    (hc0 : ∀ r, c r 0 = 0)
    (hseries : ∀ r t, |t| ≤ 1 → (∑' k : ℕ, c r k * t ^ k) = H r t)
    (hhead : ∀ r, (∑ k ∈ Finset.range (N + 1), |c r (k + 1) - cApprox r (k + 1)|) ≤ headErr r)
    (htail : ∀ r, (∑' k : ℕ, |c r (k + N + 2)|) ≤ tailBound r)
    (hΓ₀_pos : 0 < Γ₀)
    (hΓ₀_le : Γ₀ ≤ (∑ r : Fin R, w r * cApprox r 1) -
        (∑ j ∈ Finset.range N, |∑ r : Fin R, w r * cApprox r (j + 2)|) -
        (∑ r : Fin R, w r * (headErr r + tailBound r)))
    (hpi : Real.pi < piHi)
    (hcmp : piHi ≤ 2 * B * Γ₀) :
    realGrothendieckConstant < B := by
  let Hmix : ℝ → ℝ := fun t => ∑ r : Fin R, w r * H r t
  let cmix : ℕ → ℝ := fun k => ∑ r : Fin R, w r * c r k
  have hreal_mix : IsSignRealizableKernel (fun t => (2 / Real.pi) * Hmix t) := by
    have heq : (fun t => (2 / Real.pi) * Hmix t) =
        fun t => ∑ r : Fin R, w r * ((2 / Real.pi) * H r t) := by
      ext t; dsimp [Hmix]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [heq]
    exact isSignRealizableKernel_convexCombination w _ hw_nn hw_sum hreal
  have hsum_mix : Summable (fun k : ℕ => |cmix k|) := by
    have hdom : Summable (fun k : ℕ => ∑ r : Fin R, w r * |c r k|) :=
      summable_sum fun r _ => (hsum r).mul_left (w r)
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) ?_ hdom
    intro k
    calc
      |∑ r : Fin R, w r * c r k|
          ≤ ∑ r : Fin R, |w r * c r k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ r : Fin R, w r * |c r k| := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [abs_mul, abs_of_nonneg (hw_nn r)]
  have hcmix0 : cmix 0 = 0 := by
    dsimp [cmix]; simp [hc0]
  have hseries_mix : ∀ t : ℝ, |t| ≤ 1 → (∑' k : ℕ, cmix k * t ^ k) = Hmix t := by
    intro t ht
    have hsr : ∀ r : Fin R, Summable (fun k : ℕ => w r * (c r k * t ^ k)) := by
      intro r
      refine (Summable.of_norm_bounded (g := fun k => |c r k|) (hsum r) fun k => ?_).mul_left (w r)
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) ht)
    have hcongr : (fun k : ℕ => cmix k * t ^ k) =
        fun k : ℕ => ∑ r : Fin R, w r * (c r k * t ^ k) := by
      ext k; dsimp [cmix]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hcongr, tsum_finset_sum_fin _ hsr]
    dsimp [Hmix]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hsc : Summable (fun k : ℕ => c r k * t ^ k) := by
      refine Summable.of_norm_bounded (g := fun k => |c r k|) (hsum r) fun k => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) ht)
    rw [hsc.tsum_mul_left, hseries r t ht]
  have hΓ_ge : Γ₀ ≤ cmix 1 - ∑' j : ℕ, |cmix (j + 2)| :=
    hΓ₀_le.trans (mixture_denominator_ge_of_budgets w hw_nn c cApprox N headErr tailBound hsum hhead htail)
  have hΓ_pos : 0 < cmix 1 - ∑' j : ℕ, |cmix (j + 2)| := lt_of_lt_of_le hΓ₀_pos hΓ_ge
  have hkg_le := realGrothendieckConstant_le_pi_div_two_of_scaledMajorant
    Hmix cmix hreal_mix hsum_mix hcmix0 hseries_mix hΓ_pos
  have h2Γ₀_pos : 0 < 2 * Γ₀ := by positivity
  calc
    realGrothendieckConstant
        ≤ Real.pi / (2 * (cmix 1 - ∑' j : ℕ, |cmix (j + 2)|)) := hkg_le
    _ ≤ Real.pi / (2 * Γ₀) :=
          div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) h2Γ₀_pos (mul_le_mul_of_nonneg_left hΓ_ge (by norm_num))
    _ < piHi / (2 * Γ₀) := (div_lt_div_iff_of_pos_right h2Γ₀_pos).mpr hpi
    _ ≤ B := (div_le_iff₀ h2Γ₀_pos).mpr (by linarith)

end

end TruthMines.RealGrothendieckConstant
