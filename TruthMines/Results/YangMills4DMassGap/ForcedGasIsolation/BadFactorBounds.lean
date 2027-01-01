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
  exact_mod_cast Finset.card_le_card (mem_coverFamilies.mp (mem_forcedCores.mp hF).1).2.2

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
      calc
        _ = ((covered support F).card : ℝ) * ε := by simp [kpA,size,hsingle,nsmul_eq_mul]
        _ = _ := by rw [core_covered_card_eq hF]; ring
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
      exact mul_le_mul (Finset.prod_le_prod₀ (fun p _ => norm_nonneg _) (fun p _ => hK p))
        (Real.exp_le_exp.mpr hexp) (Real.exp_pos _).le (prod_nonneg fun p _ => hz p)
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
      refine Finset.prod_le_prod₀ (fun x _ => add_nonneg zero_le_one
        (sum_nonneg fun q _ => hn q)) fun x _ => ?_
      have he := Real.add_one_le_exp (∑ p ∈ polymers.filter (fun p => x ∈ support p), majorantWeight support diam z κ p)
      exact (by simpa [add_comm] using he : (1 + ∑ p ∈ polymers.filter (fun p => x ∈ support p), majorantWeight support diam z κ p) ≤ _).trans
        (Real.exp_le_exp.mpr (hs x _ fun p hp => (mem_filter.mp hp).2))
    _ = _ := by rw [← Real.exp_sum, sum_const, nsmul_eq_mul, mul_comm]

private theorem exp_sub_one_le_mul_exp {s : ℝ} (_hs : 0 ≤ s) :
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
      (forcedCores polymers support bad) Finset.Subset.rfl (fun F _ => sum_nonneg fun p _ => hd p)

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
  rw [mul_assoc,← Real.exp_add]
  unfold windingCoreFactor
  let S := (forcedCores polymers support bad).filter (fun F => ∃ p ∈ F, T ≤ diam p)
  have hh (F : Finset P) (hF : F ∈ S) : T ≤ ∑ p ∈ F, diam p := by
    obtain ⟨p,hp,hdiam⟩ := (mem_filter.mp hF).2
    exact hdiam.trans (single_le_sum (fun q _ => hd q) hp)
  simpa [S,sub_eq_add_neg,neg_mul] using
    badFactor_subcollection_bound polymers support diam bad (T := T) hκ hε₀ hε₁
      hz hK hd hn hs single hsingle hb S (filter_subset _ _) hh

/-- Pointwise Theorem 2 isolation and both true bad-factor bounds under
the source site majorant. The site-envelope theorem gives the common
quasilocal weight separately, including for varying configurations.
No comparison between different torus shapes is asserted here. -/
theorem forcedGas_isolation (polymers : Finset P) (support : P → Finset X)
    (diam : P → ℝ) (bad : Finset X) {K z : P → ℝ} {κ ε : ℝ} (A : ℝ)
    (hκ : 0 ≤ κ) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hz : ∀ p, 0 ≤ z p) (hK : ∀ p, ‖K p‖ ≤ z p)
    (hd : ∀ p, 0 ≤ diam p) (hn : ∀ p, (support p).Nonempty)
    (hs : SiteMajorant support diam z κ ε)
    (single : X → P) (hsingle : ∀ x, support (single x) = {x}) :
    Real.exp (-A) * mandatoryGas polymers support bad K =
      Real.exp (-A - (-clusterLog polymers support K)) * badFactor polymers support K bad ∧
    (bad = ∅ → badFactor polymers support K bad = 1) ∧
    (bad.Nonempty → ‖badFactor polymers support K bad‖ ≤
      ε*(bad.card : ℝ)*Real.exp (-(κ+2)*(bad.card : ℝ))) ∧
    (∀ T, bad.Nonempty → ‖windingCoreFactor polymers support diam K bad T‖ ≤
      ε*(bad.card : ℝ)*Real.exp (-(κ+2)*(bad.card : ℝ))*Real.exp (-κ*T)) := by
  have hW := weighted_kp_of_siteMajorant support diam z hε₁ hz hn hs
  have hKP := real_kp_of_majorant support hK hz
    (hW.of_weighted (kpD_nonneg support diam hκ hd))
  refine ⟨action_weighted_factorization _ _ _ A hn hKP,?_,?_,?_⟩
  · intro h; subst bad; exact badFactor_empty _ _ _
  · exact badFactor_bound polymers support diam bad hκ hε₀ hε₁ hz hK hd hn hs single hsingle
  · intro T
    exact windingCoreFactor_bound polymers support diam bad hκ hε₀ hε₁ hz hK hd hn hs single hsingle

omit [DecidableEq X] in
/-- Invariance of the unconstrained potential under an actual
configuration transformation preserving the real activity kernels. -/
theorem clusterLog_invariant {V : Type*} (polymers : Finset P) (support : P → Finset X)
    (K : V → P → ℝ) (g : V → V) (h : ∀ v p, K (g v) p = K v p) (v : V) :
    clusterLog polymers support (K (g v)) = clusterLog polymers support (K v) := by
  rw [show K (g v) = K v from funext (h v)]

end TruthMines.Results.YangMills4DMassGap.ForcedGasIsolation
