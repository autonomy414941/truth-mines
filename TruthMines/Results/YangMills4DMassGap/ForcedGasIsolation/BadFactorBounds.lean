/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.ForcedGasIsolation.ClusterBounds
public import TruthMines.Results.YangMills4DMassGap.ForcedGasIsolation.CoreCounting

/-! # The bad factor bound with the original spare winding weight

The finite mandatory core is covered by distinct chosen bad sites. The
deleted cluster sum has magnitude at most epsilon times the number of
sites in the core union. Combine this with the actual source majorant and
the original weighted KP hypotheses. The same proof includes a
subcollection whose total polymer diameter is at least T, retaining
the factor exp(-kappa T).
-/

@[expose] public noncomputable section

namespace TruthMines.Results.YangMills4DMassGap.ForcedGasIsolation

open Finset Set
open TruthMines.Results.YangMills4DMassGap.MandatoryCover
open TruthMines.Core.Probability.StatMech

variable {P X : Type*} [DecidableEq X]

theorem core_covered_card_eq {polymers : Finset P} {support : P → Finset X}
    {bad : Finset X} {F : Finset P} (hF : F ∈ forcedCores polymers support bad) :
    ((covered support F).card : ℝ) = ∑ p ∈ F, size support p := by
  classical
  have hi := (mem_coverFamilies.mp (mem_forcedCores.mp hF).1).2.1
  have hd : (F : Set P).PairwiseDisjoint support := fun p hp q hq hne =>
    support_disjoint_of_indep hi hp hq hne
  rw [covered,card_biUnion hd]
  simp [size]

theorem core_bad_card_le {polymers : Finset P} {support : P → Finset X}
    {bad : Finset X} {F : Finset P} (hF : F ∈ forcedCores polymers support bad) :
    (bad.card : ℝ) ≤ ∑ p ∈ F, size support p := by
  rw [← core_covered_card_eq hF]
  exact_mod_cast card_le_card (mem_coverFamilies.mp (mem_forcedCores.mp hF).1).2.2

/-- One term of the actual bad factor carries the full source weight and
a leftover exp(-(kappa+3)|bad| - kappa T) when its total diameter is >= T. -/
theorem badFactor_term_bound (polymers : Finset P) (support : P → Finset X)
    (diam : P → ℝ) (bad : Finset X) {K z : P → ℝ} {κ ε T : ℝ}
    (hκ : 0 ≤ κ) (hε : ε ≤ 1)
    (hz : ∀ p, 0 ≤ z p) (hK : ∀ p, ‖K p‖ ≤ z p)
    (hd : ∀ p, 0 ≤ diam p) (hn : ∀ p, (support p).Nonempty)
    (hs : SiteMajorant support diam z κ ε)
    (single : X → P) (hsingle : ∀ x, support (single x) = {x})
    {F : Finset P} (hF : F ∈ forcedCores polymers support bad)
    (hT : T ≤ ∑ p ∈ F, diam p) :
    ‖(∏ p ∈ F, K p) * Real.exp (-deletedLog polymers support K (covered support F))‖ ≤
      Real.exp (-(κ+3)*(bad.card : ℝ)-κ*T) *
        ∏ p ∈ F, majorantWeight support diam z κ p := by
  classical
  have hweight := weighted_kp_of_siteMajorant support diam z hε hz hn hs
  have hdel := deletedLog_abs_le polymers support (covered support F) hK hz
    (kpD_nonneg support diam hκ hd) hweight single hsingle
  have hdel' : -deletedLog polymers support K (covered support F) ≤ ε * ∑ p ∈ F, size support p := by
    have hh : ∑ x ∈ covered support F, kpA support ε (single x) =
      ε * ∑ p ∈ F, size support p := by
      simp only [kpA,size,hsingle,card_singleton,Nat.cast_one,mul_one,sum_const,nsmul_eq_mul]
      rw [← core_covered_card_eq hF]
      ring
    rw [hh,Real.norm_eq_abs] at hdel
    exact (neg_le_abs _).trans hdel
  have hsize := core_bad_card_le hF
  have hsz : 0 ≤ ∑ p ∈ F, size support p := sum_nonneg fun _ _ => size_nonneg _ _
  have hexp : -deletedLog polymers support K (covered support F) ≤
      (∑ p ∈ F, ((κ+4)*size support p + κ*diam p)) - (κ+3)*(bad.card : ℝ)-κ*T := by
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    nlinarith only [hdel',mul_le_mul_of_nonneg_right hε hsz,
      mul_le_mul_of_nonneg_left hsize (show 0≤κ+3 by linarith),
      mul_le_mul_of_nonneg_left hT hκ]
  rw [norm_mul,norm_prod,Real.norm_of_nonneg (Real.exp_pos _).le]
  calc
    _ ≤ (∏ p ∈ F, z p) *
        Real.exp ((∑ p ∈ F, ((κ+4)*size support p + κ*diam p)) -
          (κ+3)*(bad.card : ℝ)-κ*T) := by
      gcongr
      exact hK _
    _ = _ := by
      simp_rw [majorantWeight,prod_mul_distrib,← Real.exp_sum]
      rw [← mul_assoc, mul_comm (Real.exp _),mul_assoc,← Real.exp_add]
      congr 1
      ring_nf

/-- The whole weighted core count is bounded by the real source
exponential minus one, retaining exclusion of the empty core. -/
theorem core_majorant_sum_le (polymers : Finset P) (support : P → Finset X)
    (diam z : P → ℝ) {κ ε : ℝ} (hz : ∀ p, 0 ≤ z p)
    (hs : SiteMajorant support diam z κ ε) (bad : Finset X) (hb : bad.Nonempty) :
    ∑ F ∈ forcedCores polymers support bad, ∏ p ∈ F, majorantWeight support diam z κ p ≤
      Real.exp (ε * (bad.card : ℝ))-1 := by
  have hn (p : P) : 0 ≤ majorantWeight support diam z κ p := mul_nonneg (hz p) (Real.exp_pos _).le
  have hh := forcedCores_weight_bound polymers support bad _ hn hb
  apply hh.trans
  apply sub_le_sub_right
  calc
    _ ≤ ∏ x ∈ bad, Real.exp ε := by
      refine prod_le_prod (fun _ _ => by positivity) fun x _ => ?_
      have he := Real.add_one_le_exp (∑ p ∈ polymers.filter (fun p => x ∈ support p), majorantWeight support diam z κ p)
      exact (by simpa [add_comm] using he : (1 + ∑ p ∈ polymers.filter (fun p => x ∈ support p), majorantWeight support diam z κ p) ≤ _).trans
        (Real.exp_le_exp.mpr (hs x _ fun p hp => (mem_filter.mp hp).2))
    _ = _ := by rw [← Real.exp_sum, sum_const, nsmul_eq_mul, mul_comm]

private theorem exp_sub_one_le_mul_exp {s : ℝ} (hs : 0 ≤ s) :
    Real.exp s - 1 ≤ s * Real.exp s := by
  have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-s)) (Real.exp_pos s).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at hh
  linarith

/-- Bound any restricted subcollection of the actual bad cores, provided
their total diameters are at least T. This is the winding-sensitive
version of the source estimate. -/
theorem badFactor_subcollection_bound (polymers : Finset P) (support : P → Finset X)
    (diam : P → ℝ) (bad : Finset X) {K z : P → ℝ} {κ ε T : ℝ}
    (hκ : 0 ≤ κ) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hz : ∀ p, 0 ≤ z p) (hK : ∀ p, ‖K p‖ ≤ z p)
    (hd : ∀ p, 0 ≤ diam p) (hn : ∀ p, (support p).Nonempty)
    (hs : SiteMajorant support diam z κ ε)
    (single : X → P) (hsingle : ∀ x, support (single x) = {x})
    (hb : bad.Nonempty) (S : Finset (Finset P)) (hS : S ⊆ forcedCores polymers support bad)
    (hT : ∀ F ∈ S, T ≤ ∑ p ∈ F, diam p) :
    ‖∑ F ∈ S, (∏ p ∈ F,K p)*Real.exp (-deletedLog polymers support K (covered support F))‖ ≤
      ε*(bad.card : ℝ)*Real.exp (-(κ+2)*(bad.card : ℝ)-κ*T) := by
  classical
  let C := Real.exp (-(κ+3)*(bad.card : ℝ)-κ*T)
  have hn' (p : P) : 0 ≤ majorantWeight support diam z κ p := mul_nonneg (hz p) (Real.exp_pos _).le
  have hsum : ε * (bad.card : ℝ) ≥ 0 := by positivity
  calc
    _ ≤ ∑ F ∈ S, ‖(∏ p ∈ F,K p)*Real.exp
        (-deletedLog polymers support K (covered support F))‖ := norm_sum_le _ _
    _ ≤ ∑ F ∈ S, C * ∏ p ∈ F, majorantWeight support diam z κ p :=
      sum_le_sum fun F hF => badFactor_term_bound polymers support diam bad hκ hε₁
        hz hK hd hn hs single hsingle (hS hF) (hT F hF)
    _ ≤ ∑ F ∈ forcedCores polymers support bad, C * ∏ p ∈ F, majorantWeight support diam z κ p :=
      sum_le_sum_of_subset_of_nonneg hS fun F _ _ => mul_nonneg (Real.exp_pos _).le
        (prod_nonneg fun p _ => hn' p)
    _ = C * ∑ F ∈ forcedCores polymers support bad, ∏ p ∈ F, majorantWeight support diam z κ p := by
      rw [mul_sum]
    _ ≤ C * (Real.exp (ε*(bad.card : ℝ))-1) := mul_le_mul_of_nonneg_left
      (core_majorant_sum_le polymers support diam z hz hs bad hb) (Real.exp_pos _).le
    _ ≤ C * (ε*(bad.card : ℝ) * Real.exp (ε*(bad.card : ℝ))) := mul_le_mul_of_nonneg_left
      (exp_sub_one_le_mul_exp hsum) (Real.exp_pos _).le
    _ = ε*(bad.card : ℝ)*Real.exp (-(κ+3)*(bad.card : ℝ)-κ*T+ε*(bad.card : ℝ)) := by
      unfold C
      rw [Real.exp_add]
      ring
    _ ≤ _ := by
      gcongr
      nlinarith only [mul_le_mul_of_nonneg_right hε₁ (show (0:ℝ)≤bad.card by positivity)]

theorem badFactor_bound (polymers : Finset P) (support : P → Finset X)
    (diam : P → ℝ) (bad : Finset X) {K z : P → ℝ} {κ ε : ℝ}
    (hκ : 0 ≤ κ) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hz : ∀ p, 0 ≤ z p) (hK : ∀ p, ‖K p‖ ≤ z p)
    (hd : ∀ p, 0 ≤ diam p) (hn : ∀ p, (support p).Nonempty)
    (hs : SiteMajorant support diam z κ ε)
    (single : X → P) (hsingle : ∀ x, support (single x) = {x}) (hb : bad.Nonempty) :
    ‖badFactor polymers support K bad‖ ≤
      ε*(bad.card : ℝ)*Real.exp (-(κ+2)*(bad.card : ℝ)) := by
  simpa [badFactor] using badFactor_subcollection_bound polymers support diam bad
    (T := 0) hκ hε₀ hε₁ hz hK hd hn hs single hsingle hb
      (forcedCores polymers support bad) Subset.rfl (fun F _ => sum_nonneg fun p _ => hd p)

open Classical in
/-- The part of the actual bad factor whose core contains at least one
winding polymer, where T is the specified minimum winding diameter. -/
def windingCoreFactor (polymers : Finset P) (support : P → Finset X) (diam : P → ℝ)
    (K : P → ℝ) (bad : Finset X) (T : ℝ) : ℝ :=
  ∑ F ∈ (forcedCores polymers support bad).filter (fun F => ∃ p ∈ F, T ≤ diam p),
    (∏ p ∈ F,K p)*Real.exp (-deletedLog polymers support K (covered support F))

theorem windingCoreFactor_bound (polymers : Finset P) (support : P → Finset X)
    (diam : P → ℝ) (bad : Finset X) {K z : P → ℝ} {κ ε T : ℝ}
    (hκ : 0 ≤ κ) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hz : ∀ p, 0 ≤ z p) (hK : ∀ p, ‖K p‖ ≤ z p)
    (hd : ∀ p, 0 ≤ diam p) (hn : ∀ p, (support p).Nonempty)
    (hs : SiteMajorant support diam z κ ε)
    (single : X → P) (hsingle : ∀ x, support (single x) = {x}) (hb : bad.Nonempty) :
    ‖windingCoreFactor polymers support diam K bad T‖ ≤
      ε*(bad.card : ℝ)*Real.exp (-(κ+2)*(bad.card : ℝ))*Real.exp (-κ*T) := by
  classical
  rw [← mul_assoc,← Real.exp_add]
  unfold windingCoreFactor
  apply badFactor_subcollection_bound polymers support diam bad hκ hε₀ hε₁
    hz hK hd hn hs single hsingle hb _ (filter_subset _ _)
  intro F hF
  obtain ⟨p,hp,hdiam⟩ := (mem_filter.mp hF).2
  exact hdiam.trans (single_le_sum (fun q _ => hd q) hp)

end TruthMines.Results.YangMills4DMassGap.ForcedGasIsolation
