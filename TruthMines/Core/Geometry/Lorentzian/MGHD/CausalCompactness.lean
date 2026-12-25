module

public import TruthMines.Core.Geometry.Lorentzian.MGHD.Development
public import TruthMines.Core.Geometry.Lorentzian.MGHD.CausalConvexity
public import TruthMines.Core.Geometry.Lorentzian.MGHD.MaximalCommon
public import TruthMines.Core.Geometry.Lorentzian.MGHD.ParallelFrame
public import TruthMines.Core.Geometry.Lorentzian.LeviCivitaChart
public import TruthMines.Core.Geometry.Lorentzian.CauchySplitting.TimelikeOrbits
public import TruthMines.Core.Geometry.Lorentzian.GeodesicFlow.CausalEscape
public import TruthMines.Core.Geometry.Lorentzian.CauchyTime.NonImprisonment
public import TruthMines.Core.Geometry.Lorentzian.GlobalMaximization.AvezSeifert
public import TruthMines.Core.Geometry.Lorentzian.GlobalMaximization.TimeSeparation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Causal compactness and embedding rigidity for globally hyperbolic developments

We establish:
1. Time-reversal duality for `TimeOrientation`, `Chronological`, `Causal`,
   `IsCauchyOn`, `Achronal`, `StronglyCausal`, and `causalDiamond`.
2. Smooth 1D barrier decay function `exists_smooth_decay_barrier` to push a
   past-inextendible causal geodesic slightly along a smooth future-timelike
   flow (`CauchySplitting.exists_timelike_maximal_flow`), turning it into a
   smooth inextendible future-timelike curve. Thus every past-inextendible
   causal geodesic starting in `I⁺(A)` enters `I⁻(A)` under the Fewster--Verch
   smooth timelike Cauchy convention.
3. Compactness of `J⁻(p) ∩ J⁺(A)`, `J⁺(p) ∩ J⁻(A)`, `J⁻(p) ∩ A`, and
   `J⁺(p) ∩ A` for any achronal Cauchy hypersurface `A` in a globally
   hyperbolic spacetime (Ringström, *The Cauchy Problem in General Relativity*,
   Ch. 14/16; O'Neill, Ch. 14).
4. Invariance of chronological/causal relations, causal diamonds, and
   `timeSeparation` under `IsCauchyFixingEmbedding`, and uniqueness of
   Cauchy-fixing embeddings.
-/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Bundle
open scoped ContDiff Manifold Topology ENNReal

namespace TruthMines.Core.Geometry.Lorentzian.MGHD

noncomputable section

/-! ### 1. Smooth 1D decay barrier for pushing causal geodesics into timelike curves -/

private theorem exists_smooth_decay_barrier
    {I : Set ℝ} {t : ℕ → ℝ} {r K : ℕ → ℝ}
    (oI : IsOpen I) (ht0 : t 0 = 0) (ht_anti : StrictAnti t)
    (ht_mem : ∀ n, t n ∈ I)
    (hcov : ∀ s ∈ I, s ≤ 0 → ∃ n, t (n + 1) ≤ s ∧ s ≤ t n)
    (hbelow : ∀ n, ∀ s ∈ I, t n < s → Ioo (t n) (max s 1) ⊆ I)
    (hr_pos : ∀ n, 0 < r n) (hr_anti : Antitone r)
    (hK_ge : ∀ n, max 1 (1 / (t n - t (n + 1))) ≤ K n) (hK_mono : Monotone K) :
    ∃ h : ℝ → ℝ, ContDiffOn ℝ ∞ h I ∧
      (∀ s ∈ I, 0 < h s ∧ 0 < deriv h s) ∧
      (∀ n, ∀ s ∈ Icc (t (n + 1)) (t n), h s ≤ r n ∧ K n ≤ deriv h s / h s) ∧
      (∀ n, h (t n) ≤ r 0 * Real.exp (-(n : ℝ))) ∧
      (∀ s ∈ I, 0 ≤ s → h 0 * Real.exp s ≤ h s) := by
  let η (n : ℕ) (s : ℝ) : ℝ :=
    Real.smoothTransition ((s - t (n + 1)) / (t n - t (n + 1)))
  have hη_sm (n : ℕ) : ContDiff ℝ ∞ (η n) :=
    Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const (t n - t (n + 1)))
  have hη_zero (n : ℕ) {s : ℝ} (hs : s ≤ t (n + 1)) : η n s = 0 :=
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hs) (sub_pos.2 (ht_anti (Nat.lt_succ_self n))).le)
  have hη_one (n : ℕ) {s : ℝ} (hs : t n ≤ s) : η n s = 1 :=
    Real.smoothTransition.one_of_one_le
      ((one_le_div (sub_pos.2 (ht_anti (Nat.lt_succ_self n)))).2 (by linarith))
  have hη_nn (n : ℕ) (s : ℝ) : 0 ≤ η n s := Real.smoothTransition.nonneg _
  have hη_le1 (n : ℕ) (s : ℝ) : η n s ≤ 1 := Real.smoothTransition.le_one _
  let k (s : ℝ) : ℝ := K 0 + ∑' n : ℕ, (K (n + 1) - K n) * (1 - η n s)
  let R (s : ℝ) : ℝ :=
    Real.log (1 / r 0) + ∑' n : ℕ, (Real.log (1 / r (n + 1)) - Real.log (1 / r n)) * (1 - η n s)
  have htsum_eq_fin (c : ℕ → ℝ) (N : ℕ) {s : ℝ} (hs : t N ≤ s) :
      c 0 + ∑' n : ℕ, (c (n + 1) - c n) * (1 - η n s) =
        c 0 + ∑ n ∈ Finset.range N, (c (n + 1) - c n) * (1 - η n s) := by
    congr 1
    exact tsum_eq_sum fun n hn => by
      have hge : N ≤ n := Nat.le_of_not_lt (by simpa using hn)
      have ht_le : t n ≤ s := (ht_anti.antitone hge).trans hs
      rw [hη_one n ht_le, sub_self, mul_zero]
  have hk_sm : ContDiffOn ℝ ∞ k I := by
    intro s hs
    by_cases hpos : 0 < s
    · have hev : k =ᶠ[𝓝 s] fun _ => K 0 :=
        Filter.mem_of_superset (isOpen_Ioi.mem_nhds hpos) fun u hu => by
          change K 0 + ∑' n : ℕ, (K (n + 1) - K n) * (1 - η n u) = K 0
          rw [htsum_eq_fin K 0 (by rw [ht0]; exact hu.le)]; simp
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
    · obtain ⟨N, hlo, _⟩ := hcov s hs (le_of_not_gt hpos)
      have hlt : t (N + 2) < s := lt_of_lt_of_le (ht_anti (Nat.lt_succ_self (N + 1))) hlo
      have hev : k =ᶠ[𝓝 s] fun u => K 0 + ∑ n ∈ Finset.range (N + 2), (K (n + 1) - K n) * (1 - η n u) :=
        Filter.mem_of_superset (isOpen_Ioi.mem_nhds hlt) fun u hu =>
          htsum_eq_fin K (N + 2) (le_of_lt hu)
      have hfin : ContDiff ℝ ∞ (fun u => K 0 + ∑ n ∈ Finset.range (N + 2), (K (n + 1) - K n) * (1 - η n u)) :=
        contDiff_const.add (ContDiff.sum fun n _ => contDiff_const.mul (contDiff_const.sub (hη_sm n)))
      exact (hfin.contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt
  have hR_sm : ContDiffOn ℝ ∞ R I := by
    intro s hs
    by_cases hpos : 0 < s
    · have hev : R =ᶠ[𝓝 s] fun _ => Real.log (1 / r 0) :=
        Filter.mem_of_superset (isOpen_Ioi.mem_nhds hpos) fun u hu => by
          change Real.log (1 / r 0) + ∑' n : ℕ, _ = Real.log (1 / r 0)
          rw [htsum_eq_fin (fun n => Real.log (1 / r n)) 0 (by rw [ht0]; exact hu.le)]; simp
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
    · obtain ⟨N, hlo, _⟩ := hcov s hs (le_of_not_gt hpos)
      have hlt : t (N + 2) < s := lt_of_lt_of_le (ht_anti (Nat.lt_succ_self (N + 1))) hlo
      have hev : R =ᶠ[𝓝 s] fun u => Real.log (1 / r 0) +
          ∑ n ∈ Finset.range (N + 2), (Real.log (1 / r (n + 1)) - Real.log (1 / r n)) * (1 - η n u) :=
        Filter.mem_of_superset (isOpen_Ioi.mem_nhds hlt) fun u hu =>
          htsum_eq_fin (fun n => Real.log (1 / r n)) (N + 2) (le_of_lt hu)
      have hfin : ContDiff ℝ ∞ (fun u => Real.log (1 / r 0) +
          ∑ n ∈ Finset.range (N + 2), (Real.log (1 / r (n + 1)) - Real.log (1 / r n)) * (1 - η n u)) :=
        contDiff_const.add (ContDiff.sum fun n _ => contDiff_const.mul (contDiff_const.sub (hη_sm n)))
      exact (hfin.contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt
  let g (s : ℝ) : ℝ := k s + Real.sqrt ((deriv R s) ^ 2 + 1)
  have hg_sm : ContDiffOn ℝ ∞ g I := by
    have hdR_sm : ContDiffOn ℝ ∞ (deriv R) I := by
      intro s hs
      by_cases hpos : 0 < s
      · have hev : R =ᶠ[𝓝 s] fun _ => Real.log (1 / r 0) :=
          Filter.mem_of_superset (isOpen_Ioi.mem_nhds hpos) fun u hu => by
            change Real.log (1 / r 0) + ∑' n : ℕ, _ = Real.log (1 / r 0)
            rw [htsum_eq_fin (fun n => Real.log (1 / r n)) 0 (by rw [ht0]; exact hu.le)]; simp
        exact ((contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
          (by simpa [deriv_const'] using hev.deriv)).contDiffWithinAt
      · obtain ⟨N, hlo, _⟩ := hcov s hs (le_of_not_gt hpos)
        have hlt : t (N + 2) < s := lt_of_lt_of_le (ht_anti (Nat.lt_succ_self (N + 1))) hlo
        have hev : R =ᶠ[𝓝 s] fun u => Real.log (1 / r 0) +
            ∑ n ∈ Finset.range (N + 2), (Real.log (1 / r (n + 1)) - Real.log (1 / r n)) * (1 - η n u) :=
          Filter.mem_of_superset (isOpen_Ioi.mem_nhds hlt) fun u hu =>
            htsum_eq_fin (fun n => Real.log (1 / r n)) (N + 2) (le_of_lt hu)
        have hfin : ContDiff ℝ ∞ (fun u => Real.log (1 / r 0) +
            ∑ n ∈ Finset.range (N + 2), (Real.log (1 / r (n + 1)) - Real.log (1 / r n)) * (1 - η n u)) :=
          contDiff_const.add (ContDiff.sum fun n _ => contDiff_const.mul (contDiff_const.sub (hη_sm n)))
        have hfd : ContDiffAt ℝ ∞ (fun u => fderiv ℝ (fun v => Real.log (1 / r 0) +
            ∑ n ∈ Finset.range (N + 2), (Real.log (1 / r (n + 1)) - Real.log (1 / r n)) * (1 - η n v)) u 1) s :=
          (hfin.contDiffAt.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
        have heq_f : deriv (fun v => Real.log (1 / r 0) +
            ∑ n ∈ Finset.range (N + 2), (Real.log (1 / r (n + 1)) - Real.log (1 / r n)) * (1 - η n v)) =
            fun u => fderiv ℝ (fun v => Real.log (1 / r 0) +
            ∑ n ∈ Finset.range (N + 2), (Real.log (1 / r (n + 1)) - Real.log (1 / r n)) * (1 - η n v)) u 1 :=
          funext fun u => (fderiv_apply_one_eq_deriv).symm
        exact (hfd.congr_of_eventuallyEq (hev.deriv.trans (Eventually.of_forall (congrFun heq_f)))).contDiffWithinAt
    have hsq_pos (s : ℝ) : (deriv R s) ^ 2 + 1 ≠ 0 := by positivity
    exact hk_sm.add ((hdR_sm.pow 2 |>.add contDiffOn_const).sqrt fun s _ => hsq_pos s)
  have hk_ge_1 (s : ℝ) : 1 ≤ k s := by
    have hnn : 0 ≤ ∑' j : ℕ, (K (j + 1) - K j) * (1 - η j s) :=
      tsum_nonneg fun j => mul_nonneg (sub_nonneg.2 (hK_mono (Nat.le_succ j))) (sub_nonneg.2 (hη_le1 j s))
    have hK0 : 1 ≤ K 0 := (le_max_left 1 _).trans (hK_ge 0)
    linarith
  have hk_ge_Kn (n : ℕ) {s : ℝ} (hs : s ∈ Icc (t (n + 1)) (t n)) : K n ≤ k s := by
    rw [show k s = K 0 + ∑ j ∈ Finset.range (n + 1), (K (j + 1) - K j) * (1 - η j s) from
      htsum_eq_fin K (n + 1) hs.1]
    have hsub : ∑ j ∈ Finset.range n, (K (j + 1) - K j) * (1 - η j s) ≤
        ∑ j ∈ Finset.range (n + 1), (K (j + 1) - K j) * (1 - η j s) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ n))
        fun j _ _ => mul_nonneg (sub_nonneg.2 (hK_mono (Nat.le_succ j))) (sub_nonneg.2 (hη_le1 j s))
    have heq : ∑ j ∈ Finset.range n, (K (j + 1) - K j) * (1 - η j s) = K n - K 0 := by
      have : ∑ j ∈ Finset.range n, (K (j + 1) - K j) * (1 - η j s) =
          ∑ j ∈ Finset.range n, (K (j + 1) - K j) :=
        Finset.sum_congr rfl fun j hj => by
          have hj_le : j + 1 ≤ n := Finset.mem_range.1 hj
          rw [hη_zero j (hs.2.trans (ht_anti.antitone hj_le)), sub_zero, mul_one]
      rw [this, Finset.sum_range_sub]
    linarith
  have hR_ge_n (n : ℕ) {s : ℝ} (hs : s ∈ Icc (t (n + 1)) (t n)) : Real.log (1 / r n) ≤ R s := by
    have hlog_mono : Monotone (fun j => Real.log (1 / r j)) := fun i j hij =>
      Real.log_le_log (one_div_pos.2 (hr_pos i)) (one_div_le_one_div_of_le (hr_pos j) (hr_anti hij))
    rw [show R s = Real.log (1 / r 0) + ∑ j ∈ Finset.range (n + 1),
        (Real.log (1 / r (j + 1)) - Real.log (1 / r j)) * (1 - η j s) from
      htsum_eq_fin (fun j => Real.log (1 / r j)) (n + 1) hs.1]
    have hsub : ∑ j ∈ Finset.range n, (Real.log (1 / r (j + 1)) - Real.log (1 / r j)) * (1 - η j s) ≤
        ∑ j ∈ Finset.range (n + 1), (Real.log (1 / r (j + 1)) - Real.log (1 / r j)) * (1 - η j s) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ n))
        fun j _ _ => mul_nonneg (sub_nonneg.2 (hlog_mono (Nat.le_succ j))) (sub_nonneg.2 (hη_le1 j s))
    have heq : ∑ j ∈ Finset.range n, (Real.log (1 / r (j + 1)) - Real.log (1 / r j)) * (1 - η j s) =
        Real.log (1 / r n) - Real.log (1 / r 0) := by
      have : ∑ j ∈ Finset.range n, (Real.log (1 / r (j + 1)) - Real.log (1 / r j)) * (1 - η j s) =
          ∑ j ∈ Finset.range n, (Real.log (1 / r (j + 1)) - Real.log (1 / r j)) :=
        Finset.sum_congr rfl fun j hj => by
          have hj_le : j + 1 ≤ n := Finset.mem_range.1 hj
          rw [hη_zero j (hs.2.trans (ht_anti.antitone hj_le)), sub_zero, mul_one]
      rw [this, Finset.sum_range_sub (fun j => Real.log (1 / r j))]
    linarith
  have hI_conn_seg {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b) :
      uIcc a b ⊆ I := by
    rw [uIcc_of_le hab]
    intro x hx
    rcases hx.1.eq_or_lt with rfl | hax; · exact ha
    rcases hx.2.eq_or_lt with rfl | hxb; · exact hb
    have hlo : ∃ n, t n < x := by
      by_cases hax0 : a ≤ 0
      · obtain ⟨n, hn1, _⟩ := hcov a ha hax0
        exact ⟨n + 1, lt_of_le_of_lt hn1 hax⟩
      · exact ⟨0, by rw [ht0]; linarith⟩
    obtain ⟨n, htn⟩ := hlo
    exact hbelow n b hb (lt_trans htn hxb) ⟨htn, lt_of_lt_of_le hxb (le_max_left b 1)⟩
  let w (s : ℝ) : ℝ := Real.log (1 / r 0) - ∫ u in (0 : ℝ)..s, g u
  have hw_deriv {s : ℝ} (hs : s ∈ I) : HasDerivAt w (-g s) s := by
    have h0I : (0 : ℝ) ∈ I := ht0 ▸ ht_mem 0
    have hint : IntervalIntegrable g MeasureTheory.volume 0 s := by
      refine (hg_sm.continuousOn.mono ?_).intervalIntegrable
      rcases le_total 0 s with h | h
      · exact hI_conn_seg h0I hs h
      · rw [uIcc_comm]; exact hI_conn_seg hs h0I h
    have hmeas : StronglyMeasurableAtFilter g (𝓝 s) MeasureTheory.volume :=
      ContinuousOn.stronglyMeasurableAtFilter (μ := MeasureTheory.volume) oI hg_sm.continuousOn s hs
    have hc : ContinuousAt g s := hg_sm.continuousOn.continuousAt (oI.mem_nhds hs)
    have hd := intervalIntegral.integral_hasDerivAt_right hint hmeas hc
    simpa [w] using hd.const_sub (Real.log (1 / r 0))
  have hw_sm : ContDiffOn ℝ ∞ w I := by
    intro s hs
    have hlin : ContDiffAt ℝ ∞ (fun u => (-g u) • ContinuousLinearMap.id ℝ ℝ) s :=
      (hg_sm.contDiffAt (oI.mem_nhds hs)).neg.smul contDiffAt_const
    have hderiv_f (u : ℝ) (hu : u ∈ I) :
        HasFDerivAt w ((-g u) • ContinuousLinearMap.id ℝ ℝ) u := by
      have hd := (hw_deriv hu).hasFDerivAt
      convert hd using 1
      ext; simp [mul_comm]
    refine (contDiffAt_infty.2 fun m => ?_).contDiffWithinAt
    cases m with
    | zero =>
      exact contDiffAt_zero.2 ⟨I, oI.mem_nhds hs, fun u hu => (hw_deriv hu).continuousAt.continuousWithinAt⟩
    | succ k =>
      exact (contDiffAt_succ_iff_hasFDerivAt (n := k)).2
        ⟨fun u => (-g u) • ContinuousLinearMap.id ℝ ℝ,
         ⟨I, oI.mem_nhds hs, hderiv_f⟩,
         hlin.of_le (by simp)⟩
  have hdiff_anti {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b) :
      w b - R b ≤ w a - R a := by
    have hsub := hI_conn_seg ha hb hab
    rw [uIcc_of_le hab] at hsub
    have hanti : AntitoneOn (fun s => w s - R s) (Icc a b) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc a b) ?_ ?_ ?_
      · exact (hw_sm.continuousOn.sub hR_sm.continuousOn).mono hsub
      · intro x hx
        have hxI := hsub (interior_subset hx)
        exact ((hw_deriv hxI).differentiableAt.sub
          ((hR_sm.contDiffAt (oI.mem_nhds hxI)).differentiableAt (by simp))).differentiableWithinAt
      · intro x hx
        have hxI := hsub (interior_subset hx)
        have hdw := hw_deriv hxI
        have hdR := ((hR_sm.contDiffAt (oI.mem_nhds hxI)).differentiableAt (by simp)).hasDerivAt
        have hsub_d : HasDerivAt (fun s => w s - R s) (-g x - deriv R x) x := hdw.sub hdR
        rw [hsub_d.deriv]
        have hsqrt_ge : -deriv R x ≤ Real.sqrt ((deriv R x) ^ 2 + 1) := by
          have h1 : |deriv R x| ≤ Real.sqrt ((deriv R x) ^ 2 + 1) := by
            rw [← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_le_sqrt (by linarith)
          linarith [neg_le_abs (deriv R x)]
        have hk_pos : 0 ≤ k x := by linarith [hk_ge_1 x]
        dsimp only [g]
        linarith
    exact hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  let h (s : ℝ) : ℝ := Real.exp (-w s)
  have hh_sm : ContDiffOn ℝ ∞ h I := Real.contDiff_exp.comp_contDiffOn hw_sm.neg
  have hh_deriv {s : ℝ} (hs : s ∈ I) : HasDerivAt h (g s * h s) s := by
    have hnw : HasDerivAt (fun r => -w r) (g s) s :=
      ((hasDerivAt_neg (w s)).comp s (hw_deriv hs)).congr_deriv (by ring)
    have hd : HasDerivAt (fun r => Real.exp (-w r)) (Real.exp (-w s) * g s) s :=
      HasDerivAt.exp hnw
    exact hd.congr_deriv (by dsimp [h]; ring)
  have hR0_eq : R 0 = Real.log (1 / r 0) := by
    change Real.log (1 / r 0) + ∑' n : ℕ, _ = Real.log (1 / r 0)
    rw [htsum_eq_fin (fun j => Real.log (1 / r j)) 0 (by rw [ht0])]; simp
  have hw0_eq : w 0 = Real.log (1 / r 0) := by simp [w]
  refine ⟨h, hh_sm, fun s hs => ?_, fun n s hs => ?_, fun n => ?_, fun s hs hs0 => ?_⟩
  · refine ⟨Real.exp_pos _, ?_⟩
    rw [(hh_deriv hs).deriv]
    exact mul_pos (by dsimp [g]; linarith [hk_ge_1 s, Real.sqrt_nonneg ((deriv R s) ^ 2 + 1)]) (Real.exp_pos _)
  · have hsI : s ∈ I := by
      have := hI_conn_seg (ht_mem (n + 1)) (ht_mem n) (ht_anti (Nat.lt_succ_self n)).le
      rw [uIcc_of_le (ht_anti (Nat.lt_succ_self n)).le] at this
      exact this hs
    have hs_le0 : s ≤ 0 := hs.2.trans (ht0 ▸ ht_anti.antitone (Nat.zero_le n))
    have h0I : (0 : ℝ) ∈ I := ht0 ▸ ht_mem 0
    have hwr : Real.log (1 / r n) ≤ w s := by
      have h1 := hdiff_anti hsI h0I hs_le0
      rw [hw0_eq, hR0_eq, sub_self] at h1
      linarith [hR_ge_n n hs]
    refine ⟨?_, ?_⟩
    · calc h s = Real.exp (-w s) := rfl
        _ ≤ Real.exp (-Real.log (1 / r n)) := Real.exp_le_exp.2 (by linarith)
        _ = r n := by rw [Real.exp_neg, Real.exp_log (one_div_pos.2 (hr_pos n)), one_div, inv_inv]
    · rw [(hh_deriv hsI).deriv, mul_div_cancel_right₀ _ (Real.exp_pos _).ne']
      dsimp [g]
      linarith [hk_ge_Kn n hs, Real.sqrt_nonneg ((deriv R s) ^ 2 + 1)]
  · have hw_ge : Real.log (1 / r 0) + (n : ℝ) ≤ w (t n) := by
      induction n with
      | zero => simp [ht0, hw0_eq]
      | succ m ih =>
        have hstep : 1 ≤ w (t (m + 1)) - w (t m) := by
          have hsub := hI_conn_seg (ht_mem (m + 1)) (ht_mem m) (ht_anti (Nat.lt_succ_self m)).le
          rw [uIcc_of_le (ht_anti (Nat.lt_succ_self m)).le] at hsub
          have hlo_diff : ∀ x ∈ Ioo (t (m + 1)) (t m), 1 / (t m - t (m + 1)) ≤ -g x * (-1) := by
            intro x hx
            have := hk_ge_Kn m (Ioo_subset_Icc_self hx)
            have hK1 := (le_max_right 1 _).trans (hK_ge m)
            dsimp [g]
            linarith [Real.sqrt_nonneg ((deriv R x) ^ 2 + 1)]
          have hnw_d (x : ℝ) (hx : x ∈ I) : HasDerivAt (fun r => -w r) (g x) x :=
            ((hasDerivAt_neg (w x)).comp x (hw_deriv hx)).congr_deriv (by ring)
          have hmv := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc (t (m + 1)) (t m))
            (hw_sm.neg.continuousOn.mono hsub)
            (fun x hx => (hnw_d x (hsub (interior_subset hx))).differentiableAt.differentiableWithinAt)
            (fun x hx => by
              rw [interior_Icc] at hx
              have hdw := hnw_d x (hsub (Ioo_subset_Icc_self hx))
              rw [hdw.deriv]
              have h1 := hk_ge_Kn m (Ioo_subset_Icc_self hx)
              have h2 := (le_max_right 1 _).trans (hK_ge m)
              dsimp [g]
              linarith [Real.sqrt_nonneg ((deriv R x) ^ 2 + 1)])
            (t (m + 1)) ⟨le_rfl, (ht_anti (Nat.lt_succ_self m)).le⟩
            (t m) ⟨(ht_anti (Nat.lt_succ_self m)).le, le_rfl⟩
            (ht_anti (Nat.lt_succ_self m)).le
          have hdt_pos : 0 < t m - t (m + 1) := sub_pos.2 (ht_anti (Nat.lt_succ_self m))
          have hcalc : (1 / (t m - t (m + 1))) * (t m - t (m + 1)) = 1 := by field_simp
          linarith
        push_cast
        linarith
    calc h (t n) = Real.exp (-w (t n)) := rfl
      _ ≤ Real.exp (-(Real.log (1 / r 0) + (n : ℝ))) := Real.exp_le_exp.2 (by linarith)
      _ = r 0 * Real.exp (-(n : ℝ)) := by
          rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (one_div_pos.2 (hr_pos 0)), one_div, inv_inv]
  · have hsub := hI_conn_seg (ht0 ▸ ht_mem 0) hs hs0
    rw [uIcc_of_le hs0] at hsub
    have hnw_d (x : ℝ) (hx : x ∈ I) : HasDerivAt (fun r => -w r) (g x) x :=
      ((hasDerivAt_neg (w x)).comp x (hw_deriv hx)).congr_deriv (by ring)
    have hmv := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc (0 : ℝ) s)
      (hw_sm.neg.continuousOn.mono hsub)
      (fun x hx => (hnw_d x (hsub (interior_subset hx))).differentiableAt.differentiableWithinAt)
      (C := 1)
      (fun x hx => by
        have hdw := hnw_d x (hsub (interior_subset hx))
        rw [hdw.deriv]
        dsimp [g]; linarith [hk_ge_1 x, Real.sqrt_nonneg ((deriv R x) ^ 2 + 1)])
      0 ⟨le_rfl, hs0⟩ s ⟨hs0, le_rfl⟩ hs0
    have heq : h 0 * Real.exp s = Real.exp (-w 0 + s) := by
      rw [Real.exp_add]
    rw [heq]
    exact Real.exp_le_exp.2 (by linarith)

private theorem tangent_trivializationAt_snd {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (y p : M) (hp : p ∈ (chartAt E y).source) (v : TangentSpace 𝓘(ℝ, E) p) :
    ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) y) (TotalSpace.mk' E p v)).2 =
      mvfderiv 𝓘(ℝ, E) (chartAt E y) p v := by
  have hmem_p : p ∈ (chartAt E p).source := mem_chart_source E p
  have h1 : ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) y) (TotalSpace.mk' E p v)).2 =
      fderiv ℝ (chartAt E y ∘ (chartAt E p).symm) (chartAt E p p) v := by
    change (FiberBundle.trivializationAt' y ⟨p, v⟩).2 = _
    rw [TangentBundle.trivializationAt_apply]
    simp only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, fderivWithin_univ,
      Function.id_comp, Function.comp_id]
  rw [h1]
  have hc1 := (contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) (IsManifold.chart_mem_maximalAtlas y) hp).mdifferentiableAt (by simp)
  have hc2 := (contMDiffAt_symm_of_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) (IsManifold.chart_mem_maximalAtlas p)
    ((chartAt E p).map_source hmem_p)).mdifferentiableAt (by simp)
  have hcomp : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E y ∘ (chartAt E p).symm) (chartAt E p p) v =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E y) ((chartAt E p).symm (chartAt E p p))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p).symm (chartAt E p p) v) :=
    mfderiv_comp_apply (chartAt E p p) (by rwa [(chartAt E p).left_inv hmem_p]) hc2 v
  have hf_eq : fderiv ℝ (chartAt E y ∘ (chartAt E p).symm) (chartAt E p p) v =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E y ∘ (chartAt E p).symm) (chartAt E p p) v := by
    rw [mfderiv_eq_fderiv]; rfl
  rw [hf_eq, hcomp]
  simp only [mvfderiv]
  have hcomp_id : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p).symm (chartAt E p p) v = v := by
    have hinv_ev : ((chartAt E p).symm ∘ chartAt E p) =ᶠ[𝓝 p] id :=
      Filter.mem_of_superset ((chartAt E p).open_source.mem_nhds hmem_p) fun x hx =>
        (chartAt E p).left_inv hx
    have h1' : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((chartAt E p).symm ∘ chartAt E p) p v = v := by
      rw [hinv_ev.mfderiv_eq, mfderiv_id]; rfl
    have hc_p := (contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) (IsManifold.chart_mem_maximalAtlas p) hmem_p).mdifferentiableAt (by simp)
    rw [mfderiv_comp_apply p hc2 hc_p v] at h1'
    have hid_p : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p) p v = v := by
      have hev_r : (chartAt E p : M → E) ∘ (chartAt E p).symm =ᶠ[𝓝 (chartAt E p p)] _root_.id :=
        Filter.mem_of_superset ((chartAt E p).open_target.mem_nhds ((chartAt E p).map_source hmem_p)) fun z hz =>
          (chartAt E p).right_inv hz
      rw [mfderiv, ite_eq_left hc_p]
      simp only [writtenInExtChartAt, extChartAt_coe, extChartAt_coe_symm,
        modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, chartAt_self_eq,
        Function.id_comp, Function.comp_id, range_id, fderivWithin_univ]
      rw [show (↑(OpenPartialHomeomorph.refl E) : E → E) = _root_.id from rfl, Function.id_comp,
        hev_r.fderiv_eq, fderiv_id]; rfl
    rwa [hid_p] at h1'
  rw [hcomp_id]
  have heq_p := (chartAt E p).left_inv hmem_p
  generalize (chartAt E p).symm (chartAt E p p) = q at heq_p ⊢
  subst heq_p
  rfl

/-! ### 2. Time-reversal duality -/

section TimeReversal

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {G : LorentzianMetric 𝓘(ℝ, E) M}

/-- Reverse a continuous time orientation by negating its timelike field. -/
def reverseTime (T : TimeOrientation G) : TimeOrientation G where
  field x := -T.field x
  continuous := by
    have hcont := T.continuous
    rw [continuous_iff_continuousAt] at hcont ⊢
    intro x
    let tr := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x
    have hmem : x ∈ tr.baseSet := mem_baseSet_trivializationAt E _ x
    let sec (y : M) : TangentBundle 𝓘(ℝ, E) M := ⟨y, T.field y⟩
    have hsrc : sec x ∈ tr.source := by rw [tr.mem_source]; exact hmem
    have hfc : ContinuousAt (fun y => (tr (sec y)).2) x :=
      continuousAt_snd.comp ((tr.continuousOn_toFun.continuousAt (tr.open_source.mem_nhds hsrc)).comp (hcont x))
    have htgt : (x, -(tr (sec x)).2) ∈ tr.target := by
      rw [tr.mem_target]; exact hmem
    have hback : ContinuousAt (fun y => tr.toOpenPartialHomeomorph.symm (y, -(tr (sec y)).2)) x :=
      ContinuousAt.comp (f := fun y : M => (y, -(tr (sec y)).2))
        (g := tr.toOpenPartialHomeomorph.symm)
        (tr.continuousOn_invFun.continuousAt (tr.open_target.mem_nhds htgt))
        (continuousAt_id.prodMk hfc.neg)
    refine hback.congr ?_
    filter_upwards [tr.open_baseSet.mem_nhds hmem] with y hy
    have hlin : (tr ⟨y, -T.field y⟩).2 = -(tr (sec y)).2 := by
      simpa [sec] using (tr.linear ℝ hy).map_neg (T.field y)
    have hmem_y : (⟨y, -T.field y⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ tr.source := by
      rw [tr.mem_source]; exact hy
    have hsym := tr.left_inv hmem_y
    have hproj : (tr ⟨y, -T.field y⟩).1 = y := tr.proj_toFun ⟨y, -T.field y⟩ hmem_y
    change tr.toOpenPartialHomeomorph.symm (y, -(tr (sec y)).2) = ⟨y, -T.field y⟩
    rw [← hlin, ← hproj]; exact hsym
  timelike x := by
    simpa [map_neg, neg_apply] using T.timelike x

private theorem reverseTime_piece_iff (T : TimeOrientation G) {p q : M} :
    (∃ c : SmoothCurvePiece 𝓘(ℝ, E) q p, c.IsFutureTimelike (reverseTime T)) ↔
      ∃ c : SmoothCurvePiece 𝓘(ℝ, E) p q, c.IsFutureTimelike T := by
  have hflip (S : TimeOrientation G) {a b : M} (c : SmoothCurvePiece 𝓘(ℝ, E) a b)
      (hc : c.IsFutureTimelike S) :
      ∃ c' : SmoothCurvePiece 𝓘(ℝ, E) b a, c'.IsFutureTimelike (reverseTime S) := by
    let c' : SmoothCurvePiece 𝓘(ℝ, E) b a :=
      { start := -c.finish
        finish := -c.start
        ordered := by linarith [c.ordered]
        curve := fun t => c.curve (-t)
        start_eq := by simp [c.finish_eq]
        finish_eq := by simp [c.start_eq]
        smooth := fun t ht =>
          (c.smooth (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).comp t
            contDiff_neg.contMDiff.contMDiffAt }
    refine ⟨c', fun t ht => (c'.smooth t ht).contMDiffWithinAt, fun t ht => ?_⟩
    have ht' : -t ∈ Icc c.start c.finish := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hv : curveVelocity (I := 𝓘(ℝ, E)) c'.curve t =
        -(curveVelocity (I := 𝓘(ℝ, E)) c.curve (-t)) := by
      have hcv := curveVelocity_affine_comp (γ := c.curve) (a := -1) (b := 0) (t := t)
        (by simpa using (c.smooth (-t) ht').mdifferentiableAt (by simp))
      have hfn : (c.curve ∘ fun s : ℝ => -1 * s + 0) = c'.curve :=
        funext fun s => by dsimp [c', Function.comp_apply]; congr 1; ring
      rw [hfn, show -1 * t + 0 = -t by ring, neg_one_smul] at hcv
      exact hcv
    have h := hc.2 (-t) ht'
    refine ⟨?_, ?_⟩
    · rw [show c'.curve t = c.curve (-t) from rfl, hv]
      simpa [map_neg, neg_apply] using h.1
    · rw [show c'.curve t = c.curve (-t) from rfl, hv]
      change G.form (c.curve (-t)) (-S.field (c.curve (-t))) (-curveVelocity (I := 𝓘(ℝ, E)) c.curve (-t)) < 0
      simpa [map_neg, neg_apply] using h.2
  constructor
  · rintro ⟨c, hc⟩
    have ⟨c', hc'⟩ := hflip (reverseTime T) c hc
    refine ⟨c', hc'.1, fun t ht => ?_⟩
    have h := hc'.2 t ht; exact ⟨h.1, by simpa [reverseTime] using h.2⟩
  · rintro ⟨c, hc⟩; exact hflip T c hc

theorem reverseTime_chronological (T : TimeOrientation G) {p q : M} :
    (reverseTime T).Chronological p q ↔ T.Chronological q p := by
  constructor
  · intro h
    induction h with
    | single r => exact Relation.TransGen.single ((reverseTime_piece_iff T).1 r)
    | tail _ r ih => exact Relation.TransGen.head ((reverseTime_piece_iff T).1 r) ih
  · intro h
    induction h with
    | single r => exact Relation.TransGen.single ((reverseTime_piece_iff T).2 r)
    | tail _ r ih => exact Relation.TransGen.head ((reverseTime_piece_iff T).2 r) ih

theorem reverseTime_causal (T : TimeOrientation G) {p q : M} :
    (reverseTime T).Causal p q ↔ T.Causal q p := by
  have hpiece (S : TimeOrientation G) {a b : M} (c : SmoothCurvePiece 𝓘(ℝ, E) a b)
      (hc : c.IsFutureCausal S) :
      ∃ c' : SmoothCurvePiece 𝓘(ℝ, E) b a, c'.IsFutureCausal (reverseTime S) := by
    let c' : SmoothCurvePiece 𝓘(ℝ, E) b a :=
      { start := -c.finish
        finish := -c.start
        ordered := by linarith [c.ordered]
        curve := fun t => c.curve (-t)
        start_eq := by simp [c.finish_eq]
        finish_eq := by simp [c.start_eq]
        smooth := fun t ht =>
          (c.smooth (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).comp t
            contDiff_neg.contMDiff.contMDiffAt }
    refine ⟨c', fun t ht => ?_⟩
    have ht' : -t ∈ Icc c.start c.finish := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hv : curveVelocity (I := 𝓘(ℝ, E)) c'.curve t =
        -(curveVelocity (I := 𝓘(ℝ, E)) c.curve (-t)) := by
      have hcv := curveVelocity_affine_comp (γ := c.curve) (a := -1) (b := 0) (t := t)
        (by simpa using (c.smooth (-t) ht').mdifferentiableAt (by simp))
      have hfn : (c.curve ∘ fun s : ℝ => -1 * s + 0) = c'.curve :=
        funext fun s => by dsimp [c', Function.comp_apply]; congr 1; ring
      rw [hfn, show -1 * t + 0 = -t by ring, neg_one_smul] at hcv
      exact hcv
    have h := hc (-t) ht'
    refine ⟨?_, ?_⟩
    · rw [show c'.curve t = c.curve (-t) from rfl, hv]
      exact ⟨by simpa [map_neg, neg_apply] using h.1.1,
             by change G.form (c.curve (-t)) (-S.field (c.curve (-t))) (-curveVelocity (I := 𝓘(ℝ, E)) c.curve (-t)) ≤ 0
                simpa [map_neg, neg_apply] using h.1.2⟩
    · rw [hv]; exact neg_ne_zero.2 h.2
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ r ih =>
      obtain ⟨c, hc⟩ := r
      obtain ⟨c', hc'⟩ := hpiece (reverseTime T) c hc
      exact Relation.ReflTransGen.head ⟨c', fun t ht => by obtain ⟨⟨h1, h2⟩, h3⟩ := hc' t ht; exact ⟨⟨h1, by simpa [reverseTime] using h2⟩, h3⟩⟩ ih
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ r ih =>
      obtain ⟨c, hc⟩ := r
      obtain ⟨c', hc'⟩ := hpiece T c hc
      exact Relation.ReflTransGen.head ⟨c', hc'⟩ ih

theorem reverseTime_achronal (T : TimeOrientation G) {A : Set M}
    (hA : CauchySplitting.Achronal T A) : CauchySplitting.Achronal (reverseTime T) A :=
  fun x hx y hy h => hA y hy x hx ((reverseTime_chronological T).1 h)

theorem reverseTime_isCauchyOn (T : TimeOrientation G) {A U : Set M}
    (hC : T.IsCauchyOn A U) : (reverseTime T).IsCauchyOn A U := by
  refine ⟨hC.1, fun J hJ oJ ordJ γ hfut hmap hfree => ?_⟩
  let J' : Set ℝ := Neg.neg ⁻¹' J
  have hJ' : J'.Nonempty := by obtain ⟨t, ht⟩ := hJ; exact ⟨-t, by simpa [J'] using ht⟩
  have oJ' : IsOpen J' := oJ.preimage continuous_neg
  have ordJ' : J'.OrdConnected := ⟨fun a ha b hb x hx =>
    ordJ.out hb ha ⟨by linarith [hx.2], by linarith [hx.1]⟩⟩
  let γ' : ℝ → M := fun t => γ (-t)
  have hfut' : T.IsFutureTimelikeCurveOn J' γ' := by
    refine ⟨hfut.1.comp contDiff_neg.contMDiff.contMDiffOn fun t ht => ht, fun t ht => ?_⟩
    have hv : curveVelocity (I := 𝓘(ℝ, E)) γ' t = -(curveVelocity (I := 𝓘(ℝ, E)) γ (-t)) := by
      have hcv := curveVelocity_affine_comp (γ := γ) (a := -1) (b := 0) (t := t)
        (by simpa using (hfut.1.contMDiffAt (oJ.mem_nhds ht)).mdifferentiableAt (by simp))
      have hfn : (γ ∘ fun s : ℝ => -1 * s + 0) = γ' :=
        funext fun s => by dsimp [γ', Function.comp_apply]; congr 1; ring
      rw [hfn, show -1 * t + 0 = -t by ring, neg_one_smul] at hcv
      exact hcv
    have h := hfut.2 (-t) ht
    refine ⟨?_, ?_⟩
    · rw [show γ' t = γ (-t) from rfl, hv]; simpa [map_neg, neg_apply] using h.1
    · rw [show γ' t = γ (-t) from rfl, hv]
      have h2 := h.2
      change G.form (γ (-t)) (-T.field (γ (-t))) (curveVelocity (I := 𝓘(ℝ, E)) γ (-t)) < 0 at h2
      simpa [map_neg, neg_apply] using h2
  have hfree' : EndpointFreeOn γ' J' U := by
    intro y hy
    have hf := hfree y hy
    let negE : J' ≃o Jᵒᵈ :=
      { toFun := fun t => OrderDual.toDual ⟨-t.1, t.2⟩
        invFun := fun t => ⟨-(OrderDual.ofDual t).1, by simp [J']⟩
        left_inv := fun ⟨t, _⟩ => by ext; simp
        right_inv := fun _ => by ext; simp
        map_rel_iff' := by intro a b; change -b.1 ≤ -a.1 ↔ a.1 ≤ b.1; constructor <;> intro h <;> linarith }
    refine ⟨fun hb => hf.2 ?_, fun ht => hf.1 ?_⟩
    · simpa only [Function.comp_def, γ', neg_neg] using hb.comp
        (show Tendsto (fun s : J => (⟨-s.1, by simp [J', s.2]⟩ : J')) atTop atBot from
          tendsto_atBot.2 fun a => (eventually_ge_atTop (⟨-a.1, a.2⟩ : J)).mono fun s hs => by
            change -s.1 ≤ a.1; linarith [show -a.1 ≤ s.1 from hs])
    · simpa only [Function.comp_def, γ', neg_neg] using ht.comp
        (show Tendsto (fun s : J => (⟨-s.1, by simp [J', s.2]⟩ : J')) atBot atTop from
          tendsto_atTop.2 fun a => (eventually_le_atBot (⟨-a.1, a.2⟩ : J)).mono fun s hs => by
            change a.1 ≤ -s.1; linarith [show s.1 ≤ -a.1 from hs])
  obtain ⟨r, ⟨hrJ', hrA⟩, huniq⟩ := hC.2 J' hJ' oJ' ordJ' γ' hfut' (fun t ht => hmap ht) hfree'
  exact ⟨-r, ⟨hrJ', hrA⟩, fun s ⟨hsJ, hsA⟩ => by
    have := huniq (-s) ⟨by simpa [J'] using hsJ, by simpa [γ'] using hsA⟩
    linarith⟩

private def reverseCausalPiece (S : TimeOrientation G) {a b : M}
    (c : SmoothCurvePiece 𝓘(ℝ, E) a b) (hc : c.IsFutureCausal S) :
    {c' : SmoothCurvePiece 𝓘(ℝ, E) b a // c'.IsFutureCausal (reverseTime S) ∧
      c'.curve '' Icc c'.start c'.finish = c.curve '' Icc c.start c.finish} :=
  let c' : SmoothCurvePiece 𝓘(ℝ, E) b a :=
    { start := -c.finish
      finish := -c.start
      ordered := by linarith [c.ordered]
      curve := fun t => c.curve (-t)
      start_eq := by simp [c.finish_eq]
      finish_eq := by simp [c.start_eq]
      smooth := fun t ht =>
        (c.smooth (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).comp t
          contDiff_neg.contMDiff.contMDiffAt }
  ⟨c', fun t ht => by
    have ht' : -t ∈ Icc c.start c.finish := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hv : curveVelocity (I := 𝓘(ℝ, E)) c'.curve t =
        -(curveVelocity (I := 𝓘(ℝ, E)) c.curve (-t)) := by
      have hcv := curveVelocity_affine_comp (γ := c.curve) (a := -1) (b := 0) (t := t)
        (by simpa using (c.smooth (-t) ht').mdifferentiableAt (by simp))
      have hfn : (c.curve ∘ fun s : ℝ => -1 * s + 0) = c'.curve :=
        funext fun s => by dsimp [c', Function.comp_apply]; congr 1; ring
      rw [hfn, show -1 * t + 0 = -t by ring, neg_one_smul] at hcv
      exact hcv
    have h := hc (-t) ht'
    refine ⟨?_, ?_⟩
    · rw [show c'.curve t = c.curve (-t) from rfl, hv]
      exact ⟨by simpa [map_neg, neg_apply] using h.1.1,
             by change G.form (c.curve (-t)) (-S.field (c.curve (-t))) (-curveVelocity (I := 𝓘(ℝ, E)) c.curve (-t)) ≤ 0
                simpa [map_neg, neg_apply] using h.1.2⟩
    · rw [hv]; exact neg_ne_zero.2 h.2, by
    ext x; constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp [c']⟩⟩

private def prependCausalChain {S : TimeOrientation G} {U : Set M}
    {a b : M} (p : SmoothCurvePiece 𝓘(ℝ, E) a b) (hp : p.IsFutureCausal S)
    (hmap : MapsTo p.curve (Icc p.start p.finish) U) :
    ∀ {c : M}, S.CausalChainWithin U b c → S.CausalChainWithin U a c
  | _, .nil _ _ => TimeOrientation.CausalChainWithin.snoc (.nil a (p.start_eq ▸ hmap ⟨le_rfl, p.ordered.le⟩)) p hp hmap
  | _, .snoc prev q hq hqmap => TimeOrientation.CausalChainWithin.snoc (prependCausalChain p hp hmap prev) q hq hqmap

private theorem image_prependCausalChain {S : TimeOrientation G} {U : Set M}
    {a b c : M} (p : SmoothCurvePiece 𝓘(ℝ, E) a b) (hp : p.IsFutureCausal S)
    (hmap : MapsTo p.curve (Icc p.start p.finish) U) (Q : S.CausalChainWithin U b c) :
    (prependCausalChain p hp hmap Q).image = p.curve '' Icc p.start p.finish ∪ Q.image := by
  induction Q with
  | nil _ =>
    ext x; simp only [prependCausalChain, TimeOrientation.CausalChainWithin.image, mem_union, mem_singleton_iff]
    constructor
    · rintro (rfl | hx)
      · exact Or.inl ⟨p.start, ⟨le_rfl, p.ordered.le⟩, p.start_eq⟩
      · exact Or.inl hx
    · rintro (hx | rfl)
      · exact Or.inr hx
      · exact Or.inr ⟨p.finish, ⟨p.ordered.le, le_rfl⟩, p.finish_eq⟩
  | snoc prev q hq hqmap ih =>
    simp only [prependCausalChain, TimeOrientation.CausalChainWithin.image, ih, union_assoc]

theorem reverseTime_stronglyCausal (T : TimeOrientation G) (strong : T.StronglyCausal) :
    (reverseTime T).StronglyCausal := by
  have hrev : ∀ {a b : M} (P : (reverseTime T).CausalChainWithin univ a b),
      ∃ Q : T.CausalChainWithin univ b a, Q.image = P.image := by
    intro a b P
    induction P with
    | nil _ => exact ⟨.nil a (mem_univ a), by simp [TimeOrientation.CausalChainWithin.image]⟩
    | snoc prev c hc _ ih =>
      obtain ⟨Q, hQ⟩ := ih
      obtain ⟨c', hc', himg⟩ := reverseCausalPiece (reverseTime T) c hc
      have hc'' : c'.IsFutureCausal T := fun t ht => by
        obtain ⟨⟨h1, h2⟩, h3⟩ := hc' t ht
        exact ⟨⟨h1, by simpa [reverseTime] using h2⟩, h3⟩
      refine ⟨prependCausalChain c' hc'' (mapsTo_univ _ _) Q, ?_⟩
      rw [image_prependCausalChain, himg, hQ, TimeOrientation.CausalChainWithin.image, union_comm]
  intro p U oU hpU
  obtain ⟨V, oV, hpV, hVU, hcap⟩ := strong p U oU hpU
  exact ⟨V, oV, hpV, hVU, fun hx hy P => by
    obtain ⟨Q, hQ⟩ := hrev P
    rw [← hQ]; exact hcap hy hx Q⟩

theorem reverseTime_causalDiamond (T : TimeOrientation G) (p q : M) :
    (reverseTime T).causalDiamond p q = T.causalDiamond q p := by
  ext x; simp [TimeOrientation.causalDiamond, reverseTime_causal, and_comm]

theorem reverseTime_chronologicalFuture (T : TimeOrientation G) (A : Set M) :
    (reverseTime T).chronologicalFuture A = T.chronologicalPast A := by
  ext x; simp [TimeOrientation.chronologicalFuture, TimeOrientation.chronologicalPast,
    reverseTime_chronological]

theorem reverseTime_chronologicalPast (T : TimeOrientation G) (A : Set M) :
    (reverseTime T).chronologicalPast A = T.chronologicalFuture A := by
  ext x; simp [TimeOrientation.chronologicalFuture, TimeOrientation.chronologicalPast,
    reverseTime_chronological]

theorem reverseTime_causalFuture (T : TimeOrientation G) (A : Set M) :
    (reverseTime T).causalFuture A = T.causalPast A := by
  ext x; simp [TimeOrientation.causalFuture, TimeOrientation.causalPast, reverseTime_causal]

theorem reverseTime_causalPast (T : TimeOrientation G) (A : Set M) :
    (reverseTime T).causalPast A = T.causalFuture A := by
  ext x; simp [TimeOrientation.causalFuture, TimeOrientation.causalPast, reverseTime_causal]

end TimeReversal

/-! ### 3. Past-inextendible causal geodesics enter `I⁻(A)` -/

section CausalCompact

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
local notation "I₀" => 𝓘(ℝ, E)
variable {G : LorentzianMetric 𝓘(ℝ, E) M} (T : TimeOrientation G)

/-- A past-infinite future-causal maximal geodesic has no past limit event. -/
private theorem causal_maximalGeodesic_no_limit_atBot
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (met : G.toPseudoRiemannianMetric.Compatible D)
    (u : TangentBundle I₀ M)
    (hu : G.FutureCausalAt (T.field u.1) u.2) (hnz : u.2 ≠ 0)
    (hunb : ¬ BddBelow (GeodesicFlow.geodesicTimeDomain D hreg u))
    (y : M) :
    ¬ Tendsto (fun t : GeodesicFlow.geodesicTimeDomain D hreg u =>
        GeodesicFlow.maximalGeodesic D hreg u t.1) atBot (𝓝 y) := by
  intro hlim
  let J := GeodesicFlow.geodesicTimeDomain D hreg u
  let γ := GeodesicFlow.maximalGeodesic D hreg u
  have oJ : IsOpen J := GeodesicFlow.geodesicTimeDomain_open D hreg u
  have ordJ : J.OrdConnected := GeodesicFlow.geodesicTimeDomain_interval D hreg u
  have h0J : (0 : ℝ) ∈ J := GeodesicFlow.geodesicTimeDomain_zero D hreg u
  have hgeo := (GeodesicFlow.maximalGeodesic_spec D hreg u).1
  have hsub_past {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (hle : t ≤ t₀) : t ∈ J := by
    by_contra hnot
    refine hunb ⟨t, fun s hs => ?_⟩
    by_contra hlt
    push Not at hlt
    exact hnot (ordJ.out hs ht₀ ⟨hlt.le, hle⟩)
  let c := chartAt E y
  have hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas y
  have hy_src : y ∈ c.source := mem_chart_source E y
  have hy_tgt : c y ∈ c.target := c.map_source hy_src
  obtain ⟨C⟩ := CausalRelations.exists_futureChartControl T c hc hy_tgt
  let r₁ : ℝ := C.radius / 2
  have hr₁_pos : 0 < r₁ := half_pos C.radius_pos
  have hcb_sub : Metric.closedBall (c y) r₁ ⊆ Metric.ball (c y) C.radius :=
    Metric.closedBall_subset_ball (half_lt_self C.radius_pos)
  have hcb_tgt : Metric.closedBall (c y) r₁ ⊆ c.target := hcb_sub.trans C.ball_target
  have hcb_cpt : IsCompact (Metric.closedBall (c y) r₁) := isCompact_closedBall (c y) r₁
  -- Bound the Christoffel symbol operator norm on the closed ball
  let Γ := AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D
  have hΓ_cont : ContinuousOn (fun z : E => ‖Γ (c.symm z)‖) (Metric.closedBall (c y) r₁) := by
    have hsm := GeodesicExponential.chartSymbol_smooth (Module.finBasis ℝ E) c hc D hreg
    exact (continuous_norm (E := E →L[ℝ] E →L[ℝ] E)).comp_continuousOn (hsm.continuousOn.mono hcb_tgt)
  obtain ⟨K₀, hK₀⟩ := hcb_cpt.exists_bound_of_continuousOn hΓ_cont
  let K : ℝ := max K₀ 0
  have hK_nn : 0 ≤ K := le_max_right _ _
  -- Pick t₀ ∈ J such that for all t ≤ t₀, c (γ t) ∈ closedBall (c y) r₁
  have hev : ∀ᶠ t : J in atBot, γ t.1 ∈ c.source ∩ c ⁻¹' Metric.ball (c y) r₁ :=
    hlim (c.continuousOn_toFun.isOpen_inter_preimage c.open_source Metric.isOpen_ball
      |>.mem_nhds ⟨hy_src, Metric.mem_ball_self hr₁_pos⟩)
  have : Nonempty J := ⟨⟨0, h0J⟩⟩
  obtain ⟨⟨t₁, ht₁J⟩, ht₁⟩ := eventually_atBot.1 hev
  have ht_in {t : ℝ} (hle : t ≤ t₁) :
      t ∈ J ∧ γ t ∈ c.source ∧ c (γ t) ∈ Metric.closedBall (c y) r₁ := by
    have htJ := hsub_past ht₁J hle
    have h := ht₁ ⟨t, htJ⟩ hle
    exact ⟨htJ, h.1, Metric.ball_subset_closedBall h.2⟩
  let x (t : ℝ) : E := c (γ t)
  let v (t : ℝ) : E := GeodesicExponential.chartVelocity c γ t
  let B := AtlasChart.metricInChart G.toPseudoRiemannianMetric c
  let f (t : ℝ) : ℝ := B (c y) C.axis (x t)
  have hxd (t : ℝ) (hle : t ≤ t₁) : HasDerivAt x (v t) t := by
    obtain ⟨htJ, hsrc, _⟩ := ht_in hle
    have hgt := hgeo.1.contMDiffAt (oJ.mem_nhds htJ)
    have hmd := (contMDiffAt_of_mem_maximalAtlas hc hsrc).mdifferentiableAt (by simp)
    have hgd := hgt.mdifferentiableAt (by simp)
    have hdiff := (hmd.comp t hgd).differentiableAt
    have hcγ : HasDerivAt x (fderiv ℝ (c ∘ γ) t 1) t := by
      rw [fderiv_apply_one_eq_deriv]; exact hdiff.hasDerivAt
    have hch : fderiv ℝ (c ∘ γ) t 1 = mfderiv I₀ I₀ c (γ t) (curveVelocity (I := I₀) γ t) := by
      have hm := mfderiv_comp_apply t hmd hgd ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) t)
      rw [mfderiv_eq_fderiv] at hm; exact hm
    change HasDerivAt x (mvfderiv I₀ c (γ t) (curveVelocity (I := I₀) γ t)) t
    exact hcγ.congr_deriv hch
  have hvd (t : ℝ) (hle : t ≤ t₁) : HasDerivAt v (-Γ (γ t) (v t) (v t)) t := by
    obtain ⟨htJ, hsrc, _⟩ := ht_in hle
    have hgt := hgeo.1.contMDiffAt (oJ.mem_nhds htJ)
    have hgd_v := hgeo.2 c hc t htJ hsrc
    have hY_md : MDifferentiableAt I₀ 𝓘(ℝ, E).tangent
        (fun q => TotalSpace.mk' E q (AtlasChart.field c (v t) q)) (γ t) :=
      AtlasChart.field_mdifferentiable c hc (v t) hsrc
    have hproj := AtlasChart.projected_covariant_action_vec (Module.finBasis ℝ E) c hc D hsrc
      (AtlasChart.field c (v t)) hY_md (AtlasChart.field c (v t) (γ t))
    have hcv_const : AtlasConnection.coordinateVelocity c (AtlasChart.field c (v t)) =ᶠ[𝓝 (γ t)]
        fun _ => v t :=
      Filter.mem_of_superset (c.open_source.mem_nhds hsrc) fun q hq =>
        AtlasChart.push_field c hc (v t) hq
    have hmv_zero : mvfderiv I₀ (AtlasConnection.coordinateVelocity c (AtlasChart.field c (v t)))
        (γ t) (AtlasChart.field c (v t) (γ t)) = 0 := by
      have : mvfderiv I₀ (AtlasConnection.coordinateVelocity c (AtlasChart.field c (v t))) (γ t) = 0 := by
        change mfderiv I₀ I₀ _ (γ t) = 0
        rw [hcv_const.mfderiv_eq]; exact mfderiv_const (c := v t)
      rw [this]; rfl
    have hpush := AtlasChart.push_field c hc (v t) hsrc
    have hsym_eq : mvfderiv I₀ c (γ t)
        (D (AtlasChart.field c (v t)) (γ t) (AtlasChart.field c (v t) (γ t))) =
        Γ (γ t) (v t) (v t) := by
      have hcv_eq : AtlasConnection.coordinateVelocity c (AtlasChart.field c (v t)) (γ t) = v t := hpush
      have hpf : mvfderiv I₀ c (γ t) (AtlasChart.field c (v t) (γ t)) = v t := hpush
      rw [hproj, hmv_zero, zero_add, hcv_eq]
      dsimp only [mvfderiv] at hpf ⊢; rw [hpf]
    exact hgd_v.congr_deriv (congrArg Neg.neg hsym_eq)
  have hv_nz (t : ℝ) (hle : t ≤ t₁) : v t ≠ 0 := by
    obtain ⟨htJ, hsrc, _⟩ := ht_in hle
    intro hz
    have hnz' := GeodesicFlow.geodesic_velocity_nonzero D hreg u hnz htJ
    have hz' : mvfderiv I₀ c (γ t) (curveVelocity (I := I₀) γ t) = mvfderiv I₀ c (γ t) 0 := by
      simpa [v, GeodesicExponential.chartVelocity, map_zero] using hz
    exact hnz' ((AtlasChart.deriv_invertible c hc hsrc).injective hz')
  have hf_deriv (t : ℝ) (hle : t ≤ t₁) : HasDerivAt f (B (c y) C.axis (v t)) t :=
    (B (c y) C.axis).hasFDerivAt.comp_hasDerivAt t (hxd t hle)
  have hf_le (t : ℝ) (hle : t ≤ t₁) : B (c y) C.axis (v t) ≤ -C.sep * ‖v t‖ := by
    obtain ⟨htJ, hsrc, hcb⟩ := ht_in hle
    have hfc := (GeodesicFlow.geodesic_future_causal D hreg T met u hu hnz htJ).1
    have h1 := AtlasChart.field_eq_inverse_derivative c hc (c.map_source hsrc) (v t)
    have h2 : c.symm (x t) = γ t := c.left_inv hsrc
    have hf_eq : AtlasChart.field c (v t) (γ t) = curveVelocity (I := I₀) γ t :=
      (AtlasChart.deriv_invertible c hc hsrc).injective (AtlasChart.push_field c hc (v t) hsrc)
    have hfc_f : G.FutureCausalAt (T.field (γ t)) (AtlasChart.field c (v t) (γ t)) := by
      rwa [hf_eq]
    have hfc_symm : G.FutureCausalAt (T.field (c.symm (x t))) (AtlasChart.field c (v t) (c.symm (x t))) := by
      have h := h2.symm; generalize c.symm (x t) = p at h ⊢; subst h; exact hfc_f
    have hfc' : G.FutureCausalAt (T.field (c.symm (x t))) (mfderiv I₀ I₀ c.symm (x t) (v t)) := by
      rwa [← h1]
    exact C.cross (x t) (hcb_sub hcb) (c y) (Metric.mem_ball_self C.radius_pos) (v t) hfc'
  -- Lyapunov function L(t) = (1/2) log ‖v t‖² + (K / C.sep) * f t is nonincreasing on (-∞, t₁]
  let L (t : ℝ) : ℝ := (1 / 2 : ℝ) * Real.log (‖v t‖ ^ 2) + (K / C.sep) * f t
  have hL_deriv (t : ℝ) (hle : t ≤ t₁) :
      ∃ d : ℝ, HasDerivAt L d t ∧ d ≤ 0 := by
    obtain ⟨htJ, hsrc, hcb⟩ := ht_in hle
    have hvn : 0 < ‖v t‖ := norm_pos_iff.2 (hv_nz t hle)
    have hsq_pos : 0 < ‖v t‖ ^ 2 := sq_pos_of_pos hvn
    have hnorm_d : HasDerivAt (fun s => ‖v s‖ ^ 2) (2 * @inner ℝ E _ (v t) (-Γ (γ t) (v t) (v t))) t := by
      have heq : (fun s => ‖v s‖ ^ 2) = fun s => @inner ℝ E _ (v s) (v s) :=
        funext fun s => (real_inner_self_eq_norm_sq (v s)).symm
      rw [heq]
      have hd := (hvd t hle).inner ℝ (hvd t hle)
      exact hd.congr_deriv (by rw [real_inner_comm (v t)]; ring)
    have hlog_d : HasDerivAt (fun s => (1 / 2 : ℝ) * Real.log (‖v s‖ ^ 2))
        (@inner ℝ E _ (v t) (-Γ (γ t) (v t) (v t)) / ‖v t‖ ^ 2) t := by
      have hd := (Real.hasDerivAt_log hsq_pos.ne').comp t hnorm_d
      exact (hd.const_mul (1 / 2 : ℝ)).congr_deriv (by field_simp)
    have hdL := hlog_d.add ((hf_deriv t hle).const_mul (K / C.sep))
    have hΓb : ‖Γ (γ t)‖ ≤ K := by
      have h := hK₀ (x t) hcb
      rw [show c.symm (x t) = γ t from c.left_inv hsrc] at h
      exact (le_abs_self _).trans (h.trans (le_max_left _ _))
    have hacc : ‖-Γ (γ t) (v t) (v t)‖ ≤ K * ‖v t‖ ^ 2 := by
      calc ‖-Γ (γ t) (v t) (v t)‖ = ‖Γ (γ t) (v t) (v t)‖ := norm_neg _
        _ ≤ ‖Γ (γ t) (v t)‖ * ‖v t‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖Γ (γ t)‖ * ‖v t‖) * ‖v t‖ := mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) hvn.le
        _ = ‖Γ (γ t)‖ * ‖v t‖ ^ 2 := by ring
        _ ≤ K * ‖v t‖ ^ 2 := mul_le_mul_of_nonneg_right hΓb (sq_nonneg _)
    have hlog_le : @inner ℝ E _ (v t) (-Γ (γ t) (v t) (v t)) / ‖v t‖ ^ 2 ≤ K * ‖v t‖ := by
      rw [div_le_iff₀ hsq_pos]
      calc @inner ℝ E _ (v t) (-Γ (γ t) (v t) (v t))
          ≤ ‖v t‖ * ‖-Γ (γ t) (v t) (v t)‖ := real_inner_le_norm _ _
        _ ≤ ‖v t‖ * (K * ‖v t‖ ^ 2) := mul_le_mul_of_nonneg_left hacc hvn.le
        _ = K * ‖v t‖ * ‖v t‖ ^ 2 := by ring
    have hf_term : (K / C.sep) * B (c y) C.axis (v t) ≤ -K * ‖v t‖ := by
      have h := mul_le_mul_of_nonneg_left (hf_le t hle) (div_nonneg hK_nn C.sep_pos.le)
      have heq : (K / C.sep) * (-C.sep * ‖v t‖) = -K * ‖v t‖ := by
        have hs := C.sep_pos.ne'; field_simp
      linarith
    exact ⟨_, hdL, by linarith⟩
  have hL_anti : ∀ t ≤ t₁, L t₁ ≤ L t := fun t hle => by
    have hanti : AntitoneOn L (Iic t₁) := antitoneOn_of_deriv_nonpos (convex_Iic t₁)
      (fun s hs => by obtain ⟨_, hd, _⟩ := hL_deriv s (show s ≤ t₁ from hs); exact hd.differentiableAt.continuousAt.continuousWithinAt)
      (fun s hs => by have hs' : s ∈ Iic t₁ := interior_subset hs; obtain ⟨_, hd, _⟩ := hL_deriv s hs'; exact hd.differentiableAt.differentiableWithinAt)
      (fun s hs => by have hs' : s ∈ Iic t₁ := interior_subset hs; obtain ⟨_, hd, hle0⟩ := hL_deriv s hs'; rwa [hd.deriv])
    exact hanti hle le_rfl hle
  -- f is bounded above on (-∞, t₁]
  obtain ⟨M₀, hM₀⟩ := hcb_cpt.exists_bound_of_continuousOn
    ((B (c y) C.axis).continuous.continuousOn)
  let M : ℝ := max M₀ 0
  have hf_ub (t : ℝ) (hle : t ≤ t₁) : f t ≤ M := by
    have h := hM₀ (x t) (ht_in hle).2.2
    exact (le_abs_self _).trans (h.trans (le_max_left _ _))
  -- Lower bound ‖v t‖ ≥ c₀ > 0 for all t ≤ t₁
  let c₀ : ℝ := Real.exp (L t₁ - (K / C.sep) * M)
  have hc₀_pos : 0 < c₀ := Real.exp_pos _
  have hv_lb (t : ℝ) (hle : t ≤ t₁) : c₀ ≤ ‖v t‖ := by
    have hL := hL_anti t hle
    have hfm := mul_le_mul_of_nonneg_left (hf_ub t hle) (div_nonneg hK_nn C.sep_pos.le)
    have hlog_ge : L t₁ - (K / C.sep) * M ≤ Real.log ‖v t‖ := by
      have hsq_log : (1 / 2 : ℝ) * Real.log (‖v t‖ ^ 2) = Real.log ‖v t‖ := by
        rw [Real.log_pow]; push_cast; ring
      change L t₁ ≤ (1 / 2 : ℝ) * Real.log (‖v t‖ ^ 2) + (K / C.sep) * f t at hL
      rw [hsq_log] at hL; linarith
    have hexp := Real.exp_le_exp.2 hlog_ge
    rwa [Real.exp_log (norm_pos_iff.2 (hv_nz t hle))] at hexp
  -- Then f(t) ≥ f(t₁) + C.sep * c₀ * (t₁ - t) → +∞ as t → -∞, contradicting f(t) ≤ M!
  have hlin_anti (t : ℝ) (hle : t ≤ t₁) : f t₁ + C.sep * c₀ * (t₁ - t) ≤ f t := by
    have hanti : AntitoneOn (fun s => f s + C.sep * c₀ * s) (Iic t₁) :=
      antitoneOn_of_deriv_nonpos (convex_Iic t₁)
        (fun s hs => ((hf_deriv s (show s ≤ t₁ from hs)).add ((hasDerivAt_id s).const_mul (C.sep * c₀))).differentiableAt.continuousAt.continuousWithinAt)
        (fun s hs => by have hs' : s ∈ Iic t₁ := interior_subset hs; exact ((hf_deriv s hs').add ((hasDerivAt_id s).const_mul (C.sep * c₀))).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          have hs' : s ∈ Iic t₁ := interior_subset hs
          have hd : HasDerivAt (fun r => f r + C.sep * c₀ * r) (B (c y) C.axis (v s) + C.sep * c₀) s :=
            ((hf_deriv s hs').add ((hasDerivAt_id s).const_mul (C.sep * c₀))).congr_deriv (by ring)
          rw [hd.deriv]
          have h1 := hf_le s hs'
          have h2 := hv_lb s hs'
          nlinarith [C.sep_pos])
    have := hanti hle le_rfl hle
    linarith
  let tbad : ℝ := t₁ - (M - f t₁ + 1) / (C.sep * c₀)
  have hpos_d : 0 < (M - f t₁ + 1) / (C.sep * c₀) :=
    div_pos (by linarith [hf_ub t₁ le_rfl]) (mul_pos C.sep_pos hc₀_pos)
  have htbad_le : tbad ≤ t₁ := by dsimp [tbad]; linarith
  have h1 := hlin_anti tbad htbad_le
  have h2 := hf_ub tbad htbad_le
  have h3 : C.sep * c₀ * (t₁ - tbad) = M - f t₁ + 1 := by
    dsimp [tbad]; field_simp [C.sep_pos.ne', hc₀_pos.ne']; ring
  linarith

omit [T2Space M] in
/-- A future-infinite orbit of a smooth future-timelike vector field has no
future limit event. -/
private theorem smooth_timelike_orbit_no_limit_atTop
    {X : (p : M) → TangentSpace I₀ p}
    (hX_sm : ContMDiff I₀ 𝓘(ℝ, E).tangent ∞ (fun p => TotalSpace.mk' E p (X p)))
    (hX_fut : ∀ p, T.FutureTimelikeAt p (X p))
    (F : ManifoldFlow.NativeMaximalFlow X)
    (q : M) (hunb : ¬ BddAbove {s : ℝ | (s, q) ∈ F.domain})
    (y : M) :
    ¬ Tendsto (fun s : {s : ℝ | (s, q) ∈ F.domain} => F.flow s.1 q) atTop (𝓝 y) := by
  intro hlim
  let J := {s : ℝ | (s, q) ∈ F.domain}
  have hsub_fut {s₀ s : ℝ} (hs₀ : s₀ ∈ J) (hle : s₀ ≤ s) : s ∈ J := by
    by_contra hnot
    refine hunb ⟨s, fun r hr => ?_⟩
    by_contra hgt
    push Not at hgt
    exact hnot ((F.interval q).out hs₀ hr ⟨hle, hgt.le⟩)
  let c := chartAt E y
  have hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas y
  have hy_src : y ∈ c.source := mem_chart_source E y
  obtain ⟨C⟩ := CausalRelations.exists_futureChartControl T c hc (c.map_source hy_src)
  let B := AtlasChart.metricInChart G.toPseudoRiemannianMetric c
  let Xc (z : E) : E := mvfderiv I₀ c (c.symm z) (X (c.symm z))
  have hXc_cont : ContinuousAt Xc (c y) := by
    have h1 := (contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source hy_src))
    have h2 : ContMDiffAt I₀ 𝓘(ℝ, E).tangent ∞ (fun z : E => TotalSpace.mk' E (c.symm z) (X (c.symm z))) (c y) :=
      (hX_sm.contMDiffAt).comp (c y) h1
    let htr := trivializationAt E (TangentSpace I₀) y
    have hbase : TotalSpace.mk' E y (X y) ∈ htr.source := by
      rw [htr.mem_source]; exact mem_baseSet_trivializationAt E (TangentSpace I₀) y
    have h3 : ContinuousAt (fun z => (htr z).2) (TotalSpace.mk' E y (X y)) :=
      continuousAt_snd.comp (htr.continuousOn_toFun.continuousAt (htr.open_source.mem_nhds hbase))
    have h2c : ContinuousAt (fun z : E => TotalSpace.mk' E (c.symm z) (X (c.symm z))) (c y) := h2.continuousAt
    have heq_y : TotalSpace.mk' E (c.symm (c y)) (X (c.symm (c y))) = TotalSpace.mk' E y (X y) :=
      congrArg (fun p : M => TotalSpace.mk' E p (X p)) (c.left_inv hy_src)
    have h4 : ContinuousAt (fun z : E => (htr (TotalSpace.mk' E (c.symm z) (X (c.symm z)))).2) (c y) :=
      ContinuousAt.comp (f := fun z : E => TotalSpace.mk' E (c.symm z) (X (c.symm z)))
        (g := fun z => (htr z).2) (by rwa [heq_y]) h2c
    refine h4.congr (Filter.mem_of_superset (c.open_target.mem_nhds (c.map_source hy_src)) ?_)
    intro z hz
    exact tangent_trivializationAt_snd y (c.symm z) (c.map_target hz) (X (c.symm z))
  have hXy_nz : Xc (c y) ≠ 0 := by
    intro hz
    have hz' : mvfderiv I₀ c y (X y) = mvfderiv I₀ c y 0 := by
      dsimp only [Xc] at hz; rw [c.left_inv hy_src] at hz; simpa [map_zero] using hz
    have h : X y = 0 := (AtlasChart.deriv_invertible c hc hy_src).injective hz'
    have ht := (hX_fut y).1
    rw [h, map_zero] at ht
    exact lt_irrefl 0 ht
  have hε_pos : 0 < C.sep * ‖Xc (c y)‖ / 2 := by positivity [C.sep_pos, norm_pos_iff.2 hXy_nz]
  have hX_big : ∀ᶠ z in 𝓝 (c y), C.sep * ‖Xc (c y)‖ / 2 ≤ C.sep * ‖Xc z‖ := by
    have hlt : C.sep * ‖Xc (c y)‖ / 2 < C.sep * ‖Xc (c y)‖ := half_lt_self (by positivity [C.sep_pos, norm_pos_iff.2 hXy_nz])
    exact ((continuousAt_const.mul hXc_cont.norm).eventually (Ioi_mem_nhds hlt)).mono fun _ h => h.le
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.1 hX_big
  let r : ℝ := min r₁ (C.radius / 2)
  have hr_pos : 0 < r := lt_min hr₁_pos (half_pos C.radius_pos)
  have hev : ∀ᶠ s : J in atTop, F.flow s.1 q ∈ c.source ∩ c ⁻¹' Metric.ball (c y) r :=
    hlim ((c.continuousOn_toFun.isOpen_inter_preimage c.open_source Metric.isOpen_ball).mem_nhds
      ⟨hy_src, Metric.mem_ball_self hr_pos⟩)
  have : Nonempty J := ⟨⟨0, F.zero_mem q⟩⟩
  obtain ⟨⟨s₁, hs₁J⟩, hs₁⟩ := eventually_atTop.1 hev
  let f (s : ℝ) : ℝ := B (c y) C.axis (c (F.flow s q))
  have hgen_at (s : ℝ) (hsJ : (s, q) ∈ F.domain) :
      curveVelocity (I := I₀) (fun r => F.flow r q) s = X (F.flow s q) := by
    have oJ : IsOpen J := F.open_domain.preimage (continuous_id.prodMk continuous_const)
    have hd := (F.integral q s hsJ).hasMFDerivAt (oJ.mem_nhds hsJ)
    change mfderiv 𝓘(ℝ, ℝ) I₀ (fun r => F.flow r q) s (1 : ℝ) = X (F.flow s q)
    rw [hd.mfderiv]; exact one_smul ℝ _
  have hf_d (s : ℝ) (hle : s₁ ≤ s) :
      HasDerivAt f (B (c y) C.axis (Xc (c (F.flow s q)))) s ∧
      B (c y) C.axis (Xc (c (F.flow s q))) ≤ -(C.sep * ‖Xc (c y)‖ / 2) := by
    have hsJ := hsub_fut hs₁J hle
    have hmem := hs₁ ⟨s, hsJ⟩ hle
    have hgen := hgen_at s hsJ
    have hmd := (contMDiffAt_of_mem_maximalAtlas hc hmem.1).mdifferentiableAt (by simp)
    have htr_d := (F.trajectory_smooth q).contMDiffAt ((F.open_domain.preimage (continuous_id.prodMk continuous_const)).mem_nhds hsJ) |>.mdifferentiableAt (by simp)
    have hdiff_r := (hmd.comp s htr_d).differentiableAt
    have hcγ : HasDerivAt (fun r => c (F.flow r q)) (fderiv ℝ (c ∘ fun r => F.flow r q) s 1) s := by
      rw [fderiv_apply_one_eq_deriv]; exact hdiff_r.hasDerivAt
    have hch : fderiv ℝ (c ∘ fun r => F.flow r q) s 1 =
        mfderiv I₀ I₀ c (F.flow s q) (curveVelocity (I := I₀) (fun r => F.flow r q) s) := by
      have hm := mfderiv_comp_apply s hmd htr_d ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) s)
      rw [mfderiv_eq_fderiv] at hm; exact hm
    rw [hgen] at hch
    have hXc_eq : mfderiv I₀ I₀ (c : M → E) (F.flow s q) (X (F.flow s q)) = Xc (c (F.flow s q)) := by
      dsimp only [Xc]
      have hl : c.symm (c (F.flow s q)) = F.flow s q := c.left_inv hmem.1
      generalize c.symm (c (F.flow s q)) = p at hl ⊢; subst hl; rfl
    have hxd : HasDerivAt (fun r => c (F.flow r q)) (Xc (c (F.flow s q))) s :=
      hcγ.congr_deriv (hch.trans hXc_eq)
    have hfd : HasDerivAt f (B (c y) C.axis (Xc (c (F.flow s q)))) s :=
      (B (c y) C.axis).hasFDerivAt.comp_hasDerivAt s hxd
    have hfc : G.FutureCausalAt (T.field (c.symm (c (F.flow s q))))
        (mfderiv I₀ I₀ c.symm (c (F.flow s q)) (Xc (c (F.flow s q)))) := by
      have h1 := AtlasChart.field_eq_inverse_derivative c hc (c.map_source hmem.1) (Xc (c (F.flow s q)))
      have hf2 : AtlasChart.field c (Xc (c (F.flow s q))) (F.flow s q) = X (F.flow s q) :=
        (AtlasChart.deriv_invertible c hc hmem.1).injective
          ((AtlasChart.push_field c hc _ hmem.1).trans hXc_eq.symm)
      have hfc0 : G.FutureCausalAt (T.field (F.flow s q)) (AtlasChart.field c (Xc (c (F.flow s q))) (F.flow s q)) := by
        rw [hf2]; exact (hX_fut (F.flow s q)).causal
      have hfc1 : G.FutureCausalAt (T.field (c.symm (c (F.flow s q))))
          (AtlasChart.field c (Xc (c (F.flow s q))) (c.symm (c (F.flow s q)))) := by
        have hl : c.symm (c (F.flow s q)) = F.flow s q := c.left_inv hmem.1
        generalize c.symm (c (F.flow s q)) = p at hl ⊢; subst hl; exact hfc0
      rwa [← h1]
    have hcr := C.cross (c (F.flow s q))
      (Metric.ball_subset_ball ((min_le_right _ _).trans (half_lt_self C.radius_pos).le) hmem.2)
      (c y) (Metric.mem_ball_self C.radius_pos) (Xc (c (F.flow s q))) hfc
    have hlb : C.sep * ‖Xc (c y)‖ / 2 ≤ C.sep * ‖Xc (c (F.flow s q))‖ :=
      hr₁_sub (Metric.ball_subset_ball (min_le_left _ _) hmem.2)
    exact ⟨hfd, by linarith⟩
  let δ : ℝ := C.sep * ‖Xc (c y)‖ / 2
  have hanti : AntitoneOn (fun s => f s + δ * s) (Ici s₁) :=
    antitoneOn_of_deriv_nonpos (convex_Ici s₁)
      (fun s hs => ((hf_d s hs).1.add ((hasDerivAt_id s).const_mul δ)).differentiableAt.continuousAt.continuousWithinAt)
      (fun s hs => ((hf_d s (interior_subset hs)).1.add ((hasDerivAt_id s).const_mul δ)).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        obtain ⟨hd, hle⟩ := hf_d s (interior_subset hs)
        have hsum : HasDerivAt (fun r => f r + δ * r) (B (c y) C.axis (Xc (c (F.flow s q))) + δ) s := by
          have hd' := hd.add ((hasDerivAt_id s).const_mul δ)
          exact hd'.congr_deriv (by ring)
        rw [hsum.deriv]; dsimp only [δ] at hle ⊢; linarith)
  have hf_lim : Tendsto (fun s : J => f s.1) atTop (𝓝 (B (c y) C.axis (c y))) := by
    have hclm : Tendsto (B (c y) C.axis) (𝓝 (c y)) (𝓝 (B (c y) C.axis (c y))) :=
      ((B (c y) C.axis).continuous.continuousAt (x := c y)).tendsto
    have hclm2 := (contMDiffAt_of_mem_maximalAtlas hc hy_src).continuousAt.tendsto.comp hlim
    exact hclm.comp hclm2
  have hf_bdd : ∀ᶠ s : J in atTop, B (c y) C.axis (c y) - 1 ≤ f s.1 :=
    hf_lim (Ici_mem_nhds (by linarith))
  obtain ⟨⟨s₂, hs₂J⟩, hs₂⟩ := eventually_atTop.1 hf_bdd
  have hnum_nn : 0 ≤ f s₁ - (B (c y) C.axis (c y) - 1) + 1 := by
    have hm_ge : s₁ ≤ max s₁ s₂ := le_max_left _ _
    have hfm : B (c y) C.axis (c y) - 1 ≤ f (max s₁ s₂) :=
      hs₂ ⟨max s₁ s₂, hsub_fut hs₁J hm_ge⟩ (le_max_right _ _)
    have hstep : f (max s₁ s₂) + δ * max s₁ s₂ ≤ f s₁ + δ * s₁ :=
      hanti (le_rfl : s₁ ≤ s₁) hm_ge hm_ge
    have hdm : 0 ≤ δ * (max s₁ s₂ - s₁) := mul_nonneg hε_pos.le (sub_nonneg.2 hm_ge)
    linarith
  have hdiv_nn : 0 ≤ (f s₁ - (B (c y) C.axis (c y) - 1) + 1) / δ :=
    div_nonneg hnum_nn hε_pos.le
  let s₃ : ℝ := max s₁ s₂ + (f s₁ - (B (c y) C.axis (c y) - 1) + 1) / δ
  have hs₁_le_s₃ : s₁ ≤ s₃ := by dsimp [s₃]; linarith [le_max_left s₁ s₂]
  have h1 : f s₃ + δ * s₃ ≤ f s₁ + δ * s₁ := hanti (le_rfl : s₁ ≤ s₁) hs₁_le_s₃ hs₁_le_s₃
  have hs₃J : s₃ ∈ J := hsub_fut hs₁J hs₁_le_s₃
  have h2 : B (c y) C.axis (c y) - 1 ≤ f s₃ :=
    hs₂ ⟨s₃, hs₃J⟩ (Subtype.mk_le_mk.2 (by dsimp [s₃]; linarith [le_max_right s₁ s₂]))
  have hmul : δ * ((f s₁ - (B (c y) C.axis (c y) - 1) + 1) / δ) = f s₁ - (B (c y) C.axis (c y) - 1) + 1 :=
    mul_div_cancel₀ _ hε_pos.ne'
  have h3 : f s₁ - (B (c y) C.axis (c y) - 1) + 1 ≤ δ * (s₃ - s₁) := by
    have hs_eq : s₃ - s₁ = (max s₁ s₂ - s₁) + (f s₁ - (B (c y) C.axis (c y) - 1) + 1) / δ := by
      dsimp [s₃]; ring
    have hδ_pos : 0 < δ := hε_pos
    rw [hs_eq, mul_add, hmul]; nlinarith [hδ_pos, le_max_left s₁ s₂]
  linarith

/-- Pushing a past-inextendible future-causal geodesic slightly along a smooth
future-timelike flow yields a smooth inextendible future-timelike curve.
Hence every past-inextendible causal geodesic starting in `I⁺(A)` enters `I⁻(A)`. -/
theorem isPastInextendible_geodesic_enters_past [SigmaCompactSpace M]
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (met : G.toPseudoRiemannianMetric.Compatible D)
    (strong : T.StronglyCausal)
    {A : Set M} (hA : CauchySplitting.Achronal T A) (hC : T.IsCauchyOn A univ)
    (u : TangentBundle I₀ M)
    (hp : u.1 ∈ T.chronologicalFuture A)
    (hu : G.FutureCausalAt (T.field u.1) u.2) (hnz : u.2 ≠ 0) :
    ∃ t ∈ GeodesicFlow.geodesicTimeDomain D hreg u,
      t < 0 ∧ GeodesicFlow.maximalGeodesic D hreg u t ∈ T.chronologicalPast A := by
  by_contra hnone
  push Not at hnone
  let J₀ := GeodesicFlow.geodesicTimeDomain D hreg u
  let γ := GeodesicFlow.maximalGeodesic D hreg u
  have oJ₀ : IsOpen J₀ := GeodesicFlow.geodesicTimeDomain_open D hreg u
  have ordJ₀ : J₀.OrdConnected := GeodesicFlow.geodesicTimeDomain_interval D hreg u
  have h0J : (0 : ℝ) ∈ J₀ := GeodesicFlow.geodesicTimeDomain_zero D hreg u
  have hγ0 : γ 0 = u.1 := by
    have h := congrArg TotalSpace.proj (GeodesicFlow.maximalGeodesic_initial D hreg u)
    simpa [GeodesicFlow.tangentLift] using h
  have hγ_sm : ContMDiffOn 𝓘(ℝ, ℝ) I₀ ∞ γ J₀ := (GeodesicFlow.maximalGeodesic_spec D hreg u).1.1
  -- Pick δ > 0 with [-3δ, 0] ⊆ J₀
  obtain ⟨ε₀, hε₀, hball₀⟩ := Metric.isOpen_iff.1 oJ₀ 0 h0J
  let δ : ℝ := ε₀ / 4
  have hδ : 0 < δ := by positivity
  have hsub_δ : Icc (-3 * δ) 0 ⊆ J₀ := fun s hs => hball₀ (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonpos hs.2]
    dsimp [δ] at hs; linarith [hs.1])
  -- Cutoff ψ : ℝ → ℝ with ψ(t) = 0 for t ≥ -δ, ψ'(t) ∈ [0, 1], ψ'(t) = 1 for t ≤ -2δ
  let ρ (s : ℝ) : ℝ := Real.smoothTransition ((-s - δ) / δ)
  have hρ_sm : ContDiff ℝ ∞ ρ :=
    Real.smoothTransition.contDiff.comp (((contDiff_id.neg).sub contDiff_const).div_const δ)
  have hρ_zero {s : ℝ} (hs : -δ ≤ s) : ρ s = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
  have hρ_one {s : ℝ} (hs : s ≤ -2 * δ) : ρ s = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 (by linarith))
  let ψ (s : ℝ) : ℝ := ∫ r in (-δ : ℝ)..s, ρ r
  have hψ_deriv (s : ℝ) : HasDerivAt ψ (ρ s) s :=
    intervalIntegral.integral_hasDerivAt_right
      (hρ_sm.continuous.intervalIntegrable _ _)
      (hρ_sm.continuous.stronglyMeasurableAtFilter _ _)
      hρ_sm.continuous.continuousAt
  have hψ_sm : ContDiff ℝ ∞ ψ := by
    rw [contDiff_infty_iff_deriv]
    exact ⟨fun s => (hψ_deriv s).differentiableAt,
      by simpa [show deriv ψ = ρ from funext fun s => (hψ_deriv s).deriv] using hρ_sm⟩
  have hψ_zero {s : ℝ} (hs : -δ ≤ s) : ψ s = 0 := by
    have : ∫ r in (-δ : ℝ)..s, ρ r = ∫ _ in (-δ : ℝ)..s, (0 : ℝ) :=
      intervalIntegral.integral_congr fun r hr => hρ_zero (by rw [uIcc_of_le hs] at hr; exact hr.1)
    simp [ψ, this]
  have hψ_le0 (s : ℝ) : ψ s ≤ 0 := by
    by_cases hs : -δ ≤ s
    · rw [hψ_zero hs]
    · have := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) (le_of_not_ge hs)
        (fun r _ => Real.smoothTransition.nonneg ((-r - δ) / δ))
      rw [show ψ s = -∫ r in s..(-δ), ρ r from intervalIntegral.integral_symm s (-δ)]
      linarith
  have hψ_ge (s : ℝ) : min s (-δ) ≤ ψ s := by
    by_cases hs : -δ ≤ s
    · rw [min_eq_right hs, hψ_zero hs]; linarith
    · have hs' : s ≤ -δ := le_of_not_ge hs
      rw [min_eq_left hs']
      have h1 : ∫ r in s..(-δ), ρ r ≤ ∫ _ in s..(-δ), (1 : ℝ) :=
        intervalIntegral.integral_mono_on hs'
          (hρ_sm.continuous.intervalIntegrable _ _) intervalIntegrable_const
          (fun r _ => Real.smoothTransition.le_one _)
      rw [show ψ s = -∫ r in s..(-δ), ρ r from intervalIntegral.integral_symm s (-δ)]
      simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h1
      linarith
  have hψ_neg2 {s : ℝ} (hs : s ≤ -2 * δ) : ψ s = s + (2 * δ + ψ (-2 * δ)) := by
    have hconst : (ψ (-2 * δ) - (-2 * δ)) = ψ s - s := by
      have h1 : MonotoneOn (fun r => ψ r - r) (Icc s (-2 * δ)) :=
        monotoneOn_of_deriv_nonneg (convex_Icc s (-2 * δ))
          (fun r _ => ((hψ_deriv r).differentiableAt.sub differentiableAt_id).continuousAt.continuousWithinAt)
          (fun r _ => ((hψ_deriv r).differentiableAt.sub differentiableAt_id).differentiableWithinAt)
          (fun r hr => by
            rw [interior_Icc] at hr
            have hd : HasDerivAt (fun x => ψ x - x) (ρ r - 1) r := (hψ_deriv r).sub (hasDerivAt_id r)
            rw [hd.deriv, hρ_one hr.2.le, sub_self])
      have h2 : AntitoneOn (fun r => ψ r - r) (Icc s (-2 * δ)) :=
        antitoneOn_of_deriv_nonpos (convex_Icc s (-2 * δ))
          (fun r _ => ((hψ_deriv r).differentiableAt.sub differentiableAt_id).continuousAt.continuousWithinAt)
          (fun r _ => ((hψ_deriv r).differentiableAt.sub differentiableAt_id).differentiableWithinAt)
          (fun r hr => by
            rw [interior_Icc] at hr
            have hd : HasDerivAt (fun x => ψ x - x) (ρ r - 1) r := (hψ_deriv r).sub (hasDerivAt_id r)
            rw [hd.deriv, hρ_one hr.2.le, sub_self])
      exact le_antisymm (h2 ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs) (h1 ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs)
    linarith
  -- Domain I = ψ⁻¹'(J₀) and curve β = γ ∘ ψ
  let I : Set ℝ := ψ ⁻¹' J₀
  have oI : IsOpen I := oJ₀.preimage hψ_sm.continuous
  have hI_nonneg {s : ℝ} (hs : -δ ≤ s) : s ∈ I := by change ψ s ∈ J₀; rwa [hψ_zero hs]
  have hI_ord : I.OrdConnected := ⟨fun a ha b hb x hx => by
    have hmono : Monotone ψ := monotone_of_deriv_nonneg (fun r => (hψ_deriv r).differentiableAt)
      (fun r => by rw [(hψ_deriv r).deriv]; exact Real.smoothTransition.nonneg _)
    exact ordJ₀.out ha hb ⟨hmono hx.1, hmono hx.2⟩⟩
  let β (s : ℝ) : M := γ (ψ s)
  have hβ_sm : ContMDiffOn 𝓘(ℝ, ℝ) I₀ ∞ β I :=
    hγ_sm.comp hψ_sm.contMDiff.contMDiffOn (fun _ h => h)
  -- Smooth future-timelike vector field and its maximal flow
  obtain ⟨X, hX_sm, hX_fut⟩ := CauchySplitting.exists_smooth_timelike_field T
  let F := ManifoldFlow.fundamental_theorem_on_flows hX_sm
  let Φ (s : ℝ) (q : M) : M := F.flow s q
  -- Local uniform control: for each t ∈ I, pushing β(t') by Φ(s, ·) stays strictly future timelike
  -- whenever s ∈ (0, r], a > 0, lam ∈ [0, 1], and K ≤ a / s.
  have hlocal_ctrl : ∀ t ∈ I, ∃ (ε r K : ℝ), 0 < ε ∧ 0 < r ∧ 1 ≤ K ∧
      Icc (t - ε) (t + ε) ⊆ I ∧
      (∀ t' ∈ Icc (t - ε) (t + ε), ∀ s ∈ Icc 0 r, (s, β t') ∈ F.domain) ∧
      (∀ t' ∈ Icc (t - ε) (t + ε), ∀ s ∈ Icc 0 r, ∀ (lam : ℝ), 0 ≤ lam → lam ≤ 1 →
        ∀ (a : ℝ), 0 < a → K * s ≤ a →
          T.FutureTimelikeAt (Φ s (β t'))
            (a • X (Φ s (β t')) +
              mfderiv I₀ I₀ (Φ s) (β t')
                ((lam • curveVelocity (I := I₀) γ (ψ t')) : TangentSpace I₀ (β t')))) := by
    intro t htI
    let q₀ := β t
    let c₀ := chartAt E q₀
    have hc₀ : c₀ ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas _
    have hq₀_src : q₀ ∈ c₀.source := mem_chart_source E q₀
    let W₀ : Set (ℝ × M) := F.domain ∩ (fun z : ℝ × M => Φ z.1 z.2) ⁻¹' c₀.source
    have oW₀ : IsOpen W₀ := F.smooth.continuousOn.isOpen_inter_preimage F.open_domain c₀.open_source
    have h0qW : (0, q₀) ∈ W₀ := ⟨F.zero_mem q₀, by change F.flow 0 q₀ ∈ c₀.source; rwa [F.initial]⟩
    let ϕ (z : ℝ × E) : E := c₀ (Φ z.1 (c₀.symm z.2))
    let y₀ : E := c₀ q₀
    have hϕ_sm : ContDiffAt ℝ ∞ ϕ (0, y₀) := by
      have hsrc_symm : (0, c₀.symm y₀) ∈ W₀ := by rwa [c₀.left_inv hq₀_src]
      have h1 : ContMDiffAt 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod I₀) ∞
          (fun z : ℝ × E => (z.1, c₀.symm z.2)) (0, y₀) :=
        (contDiff_fst.contDiffAt.contMDiffAt).prodMk
          ((contMDiffAt_symm_of_mem_maximalAtlas hc₀ (c₀.map_source hq₀_src)).comp (0, y₀)
            contDiff_snd.contDiffAt.contMDiffAt)
      have h2 := F.smooth.contMDiffAt (F.open_domain.mem_nhds hsrc_symm.1)
      have h3 := contMDiffAt_of_mem_maximalAtlas hc₀ hsrc_symm.2
      have hcomp : ContMDiffAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) ∞ ϕ (0, y₀) :=
        h3.comp (0, y₀) (h2.comp (0, y₀) h1)
      exact contMDiffAt_iff_contDiffAt.1 hcomp
    let B := AtlasChart.metricInChart G.toPseudoRiemannianMetric c₀
    have hB_sm : ContDiffAt ℝ ∞ B y₀ :=
      (AtlasChart.metricInChart_smooth G.toPseudoRiemannianMetric c₀ hc₀).contDiffAt
        (c₀.open_target.mem_nhds (c₀.map_source hq₀_src))
    let Xc (y : E) : E := mvfderiv I₀ c₀ (c₀.symm y) (X (c₀.symm y))
    have hXc_sm : ContDiffAt ℝ ∞ Xc y₀ := by
      have h1 := contMDiffAt_symm_of_mem_maximalAtlas hc₀ (c₀.map_source hq₀_src)
      have h2 : ContMDiffAt I₀ 𝓘(ℝ, E).tangent ∞ (fun y : E => TotalSpace.mk' E (c₀.symm y) (X (c₀.symm y))) y₀ :=
        hX_sm.contMDiffAt.comp y₀ h1
      let htr := trivializationAt E (TangentSpace I₀) q₀
      have hbase : TotalSpace.mk' E q₀ (X q₀) ∈ htr.source := by
        rw [htr.mem_source]; exact mem_baseSet_trivializationAt E (TangentSpace I₀) q₀
      have h3 : ContMDiffAt 𝓘(ℝ, E).tangent I₀ ∞ (fun z => (htr z).2) (TotalSpace.mk' E q₀ (X q₀)) :=
        contMDiffAt_snd.comp _ (htr.contMDiffOn.contMDiffAt (htr.open_source.mem_nhds hbase))
      have heq_q : TotalSpace.mk' E (c₀.symm y₀) (X (c₀.symm y₀)) = TotalSpace.mk' E q₀ (X q₀) :=
        congrArg (fun p : M => TotalSpace.mk' E p (X p)) (c₀.left_inv hq₀_src)
      have h4 : ContDiffAt ℝ ∞ (fun y : E => (htr (TotalSpace.mk' E (c₀.symm y) (X (c₀.symm y)))).2) y₀ :=
        (ContMDiffAt.comp (f := fun y : E => TotalSpace.mk' E (c₀.symm y) (X (c₀.symm y)))
          (g := fun z => (htr z).2) y₀ (by rwa [heq_q]) h2).contDiffAt
      exact h4.congr_of_eventuallyEq (Filter.mem_of_superset (c₀.open_target.mem_nhds (c₀.map_source hq₀_src))
        fun y hy => by
          change Xc y = _
          dsimp only [Xc, htr, c₀]
          exact (tangent_trivializationAt_snd q₀ (c₀.symm y) (c₀.map_target hy) (X (c₀.symm y))).symm)
    let Tfc (y : E) : E := mvfderiv I₀ c₀ (c₀.symm y) (T.field (c₀.symm y))
    have hTfc_cont : ContinuousAt Tfc y₀ := by
      have h1 := (contMDiffAt_symm_of_mem_maximalAtlas hc₀ (c₀.map_source hq₀_src)).continuousAt
      have h2 : ContinuousAt (fun y : E => TotalSpace.mk' E (c₀.symm y) (T.field (c₀.symm y))) y₀ :=
        (T.continuous.continuousAt).comp h1
      let htr := trivializationAt E (TangentSpace I₀) q₀
      have hbase : TotalSpace.mk' E q₀ (T.field q₀) ∈ htr.source := by
        rw [htr.mem_source]; exact mem_baseSet_trivializationAt E (TangentSpace I₀) q₀
      have h3 : ContinuousAt (fun z => (htr z).2) (TotalSpace.mk' E q₀ (T.field q₀)) :=
        continuousAt_snd.comp (htr.continuousOn_toFun.continuousAt (htr.open_source.mem_nhds hbase))
      have heq_q : TotalSpace.mk' E (c₀.symm y₀) (T.field (c₀.symm y₀)) = TotalSpace.mk' E q₀ (T.field q₀) :=
        congrArg (fun p : M => TotalSpace.mk' E p (T.field p)) (c₀.left_inv hq₀_src)
      refine (ContinuousAt.comp (f := fun y : E => TotalSpace.mk' E (c₀.symm y) (T.field (c₀.symm y)))
        (g := fun z => (htr z).2) (by rwa [heq_q]) h2).congr ?_
      filter_upwards [c₀.open_target.mem_nhds (c₀.map_source hq₀_src)] with y hy
      dsimp only [htr, c₀]
      exact tangent_trivializationAt_snd q₀ (c₀.symm y) (c₀.map_target hy) (T.field (c₀.symm y))
    let v (t' : ℝ) : E := GeodesicExponential.chartVelocity c₀ γ (ψ t')
    have hv_sm : ContDiffAt ℝ ∞ v t := by
      have hgt := hγ_sm.contMDiffAt (oJ₀.mem_nhds htI)
      have hvs := Jacobi.chartField_smoothAt (V := curveVelocity (I := I₀) γ) c₀ hc₀ hq₀_src
        (by
          unfold Jacobi.SmoothAt Jacobi.fieldLift
          have h := GeodesicFlow.tangentLift_smoothAt hgt
          rw [modelWithCornersSelf_prod] at h; exact h)
      exact hvs.comp t hψ_sm.contDiffAt
    let u1 (z : ℝ × ℝ) : E := Xc (ϕ (z.1, c₀ (β z.2)))
    let u2 (z : ℝ × ℝ) : E := fderiv ℝ (fun y : E => ϕ (z.1, y)) (c₀ (β z.2)) (v z.2)
    let fval (z : ℝ × ℝ) : ℝ := B (ϕ (z.1, c₀ (β z.2))) (u2 z) (u2 z)
    let gval (z : ℝ × ℝ) : ℝ := B (ϕ (z.1, c₀ (β z.2))) (u1 z) (u2 z)
    let eval (z : ℝ × ℝ) : ℝ := B (ϕ (z.1, c₀ (β z.2))) (u1 z) (u1 z)
    let m1 (z : ℝ × ℝ) : ℝ := B (ϕ (z.1, c₀ (β z.2))) (Tfc (ϕ (z.1, c₀ (β z.2)))) (u1 z)
    let m2 (z : ℝ × ℝ) : ℝ := B (ϕ (z.1, c₀ (β z.2))) (Tfc (ϕ (z.1, c₀ (β z.2)))) (u2 z)
    have hβc_sm : ContDiffAt ℝ ∞ (fun t' : ℝ => c₀ (β t')) t :=
      ((contMDiffAt_of_mem_maximalAtlas hc₀ hq₀_src).comp t (hβ_sm.contMDiffAt (oI.mem_nhds htI))).contDiffAt
    have hpair_sm : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => (z.1, c₀ (β z.2))) (0, t) :=
      (contDiffAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).prodMk
        (ContDiffAt.comp (g := fun t' : ℝ => c₀ (β t')) (f := Prod.snd) (0, t) hβc_sm
          (contDiffAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)))
    have hϕz_sm : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => ϕ (z.1, c₀ (β z.2))) (0, t) :=
      ContDiffAt.comp (0, t) (f := fun z : ℝ × ℝ => (z.1, c₀ (β z.2)))
        (g := ϕ) (by simpa [y₀, q₀] using hϕ_sm) hpair_sm
    have hDq_sm : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => fderiv ℝ (fun y : E => ϕ (z.1, y)) (c₀ (β z.2))) (0, t) := by
      have hfd := hϕ_sm.fderiv_right (m := ∞) (by simp)
      have hfd' : ContDiffAt ℝ ∞ (fderiv ℝ ϕ) ((0 : ℝ), c₀ (β t)) := by
        simpa [y₀, q₀] using hfd
      have hfd_z : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => fderiv ℝ ϕ (z.1, c₀ (β z.2))) ((0 : ℝ), t) :=
        hfd'.comp ((0 : ℝ), t) hpair_sm
      have hcomp : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => (fderiv ℝ ϕ (z.1, c₀ (β z.2))).comp (ContinuousLinearMap.inr ℝ ℝ E)) ((0 : ℝ), t) :=
        hfd_z.clm_comp contDiffAt_const
      exact hcomp.congr_of_eventuallyEq (by
        have hopen : ∀ᶠ p : ℝ × E in 𝓝 ((0 : ℝ), y₀), DifferentiableAt ℝ ϕ p :=
          ((hϕ_sm.of_le (WithTop.coe_le_coe.2 le_top : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).eventually (by norm_num)).mono fun p hp =>
            hp.differentiableAt one_ne_zero
        have htend : Tendsto (fun z : ℝ × ℝ => (z.1, c₀ (β z.2))) (𝓝 ((0 : ℝ), t)) (𝓝 ((0 : ℝ), y₀)) :=
          hpair_sm.continuousAt.tendsto
        exact (htend.eventually hopen).mono fun z hz => by
          ext w
          have hd := hz.hasFDerivAt.comp (c₀ (β z.2)) ((hasFDerivAt_const z.1 _).prodMk (hasFDerivAt_id _))
          have hfeq := hd.fderiv
          exact congrArg (fun L : E →L[ℝ] E => L w) hfeq)
    have hu2_sm : ContDiffAt ℝ ∞ u2 (0, t) :=
      hDq_sm.clm_apply (ContDiffAt.comp (g := v) (f := Prod.snd) ((0 : ℝ), t) hv_sm contDiffAt_snd)
    have hϕ_eq0 : ϕ ((0 : ℝ), c₀ (β t)) = c₀ (β t) := by
      change c₀ (F.flow 0 (c₀.symm (c₀ (β t)))) = c₀ (β t)
      rw [c₀.left_inv (by simpa [q₀] using hq₀_src), F.initial]
    have hXc_sm' : ContDiffAt ℝ ∞ Xc (ϕ ((0 : ℝ), c₀ (β t))) := by
      rw [hϕ_eq0]; simpa [y₀, q₀] using hXc_sm
    have hu1_sm : ContDiffAt ℝ ∞ u1 (0, t) := by
      change ContDiffAt ℝ ∞ (Xc ∘ fun z : ℝ × ℝ => ϕ (z.1, c₀ (β z.2))) (0, t)
      exact hXc_sm'.comp ((0 : ℝ), t) hϕz_sm
    have hBz_sm : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => B (ϕ (z.1, c₀ (β z.2)))) (0, t) := by
      have hB_sm' : ContDiffAt ℝ ∞ B (ϕ ((0 : ℝ), c₀ (β t))) := by
        rw [hϕ_eq0]; simpa [y₀, q₀] using hB_sm
      exact hB_sm'.comp ((0 : ℝ), t) hϕz_sm
    have hf_sm : ContDiffAt ℝ ∞ fval (0, t) := (hBz_sm.clm_apply hu2_sm).clm_apply hu2_sm
    have hg_cont : ContinuousAt gval (0, t) := ((hBz_sm.clm_apply hu1_sm).clm_apply hu2_sm).continuousAt
    have he_cont : ContinuousAt eval (0, t) := ((hBz_sm.clm_apply hu1_sm).clm_apply hu1_sm).continuousAt
    have hTfc_z : ContinuousAt (fun z : ℝ × ℝ => Tfc (ϕ (z.1, c₀ (β z.2)))) (0, t) := by
      have hTfc_cont' : ContinuousAt Tfc (ϕ ((0 : ℝ), c₀ (β t))) := by
        rw [hϕ_eq0]; exact hTfc_cont
      exact ContinuousAt.comp (g := Tfc) (f := fun z : ℝ × ℝ => ϕ (z.1, c₀ (β z.2))) hTfc_cont' hϕz_sm.continuousAt
    have hm1_cont : ContinuousAt m1 (0, t) := ((hBz_sm.continuousAt.clm_apply hTfc_z).clm_apply hu1_sm.continuousAt)
    have hm2_cont : ContinuousAt m2 (0, t) := ((hBz_sm.continuousAt.clm_apply hTfc_z).clm_apply hu2_sm.continuousAt)
    -- Values at (0, t)
    have hϕ0 : ϕ (0, y₀) = y₀ := by change c₀ (F.flow 0 (c₀.symm (c₀ q₀))) = c₀ q₀; rw [c₀.left_inv hq₀_src, F.initial]
    have hDq0 : fderiv ℝ (fun y : E => ϕ (0, y)) y₀ = ContinuousLinearMap.id ℝ E := by
      have hev : (fun y : E => ϕ (0, y)) =ᶠ[𝓝 y₀] id :=
        Filter.mem_of_superset (c₀.open_target.mem_nhds (c₀.map_source hq₀_src)) fun y hy => by
          change c₀ (F.flow 0 (c₀.symm y)) = y; rw [F.initial, c₀.right_inv hy]
      rw [hev.fderiv_eq, fderiv_id]
    have hpair0 (a b : E) : B y₀ a b = G.form q₀ (AtlasChart.field c₀ a q₀) (AtlasChart.field c₀ b q₀) := by
      have h := CausalRelations.metric_pair G c₀ hc₀ (c₀.map_source hq₀_src) a b
      rw [← AtlasChart.field_eq_inverse_derivative c₀ hc₀ (c₀.map_source hq₀_src) a,
          ← AtlasChart.field_eq_inverse_derivative c₀ hc₀ (c₀.map_source hq₀_src) b,
          c₀.left_inv hq₀_src] at h
      exact h
    have hX_id : AtlasChart.field c₀ (Xc y₀) q₀ = X q₀ := by
      apply (AtlasChart.deriv_invertible c₀ hc₀ hq₀_src).injective
      rw [AtlasChart.push_field c₀ hc₀ _ hq₀_src]
      have hq : c₀.symm y₀ = q₀ := c₀.left_inv hq₀_src
      change (mfderiv I₀ I₀ c₀ (c₀.symm y₀)) (X (c₀.symm y₀)) = _
      rw [hq]
    have hT_id : AtlasChart.field c₀ (Tfc y₀) q₀ = T.field q₀ := by
      apply (AtlasChart.deriv_invertible c₀ hc₀ hq₀_src).injective
      rw [AtlasChart.push_field c₀ hc₀ _ hq₀_src]
      have hq : c₀.symm y₀ = q₀ := c₀.left_inv hq₀_src
      change (mfderiv I₀ I₀ c₀ (c₀.symm y₀)) (T.field (c₀.symm y₀)) = _
      rw [hq]
    have hv_id : AtlasChart.field c₀ (v t) q₀ = curveVelocity (I := I₀) γ (ψ t) := by
      apply (AtlasChart.deriv_invertible c₀ hc₀ hq₀_src).injective
      rw [AtlasChart.push_field c₀ hc₀ _ hq₀_src]; rfl
    have hgc0 := GeodesicFlow.geodesic_future_causal D hreg T met u hu hnz htI
    have hg0_neg : gval (0, t) < 0 := by
      change B (ϕ (0, y₀)) (Xc (ϕ (0, y₀))) (fderiv ℝ (fun y => ϕ (0, y)) y₀ (v t)) < 0
      rw [hϕ0, hDq0, ContinuousLinearMap.id_apply, hpair0, hX_id, hv_id]
      exact G.pair_neg_of_future (T.timelike q₀) (hX_fut q₀).1 (hX_fut q₀).2 hgc0.1 hgc0.2
    have he0_neg : eval (0, t) < 0 := by
      change B (ϕ (0, y₀)) (Xc (ϕ (0, y₀))) (Xc (ϕ (0, y₀))) < 0
      rw [hϕ0, hpair0, hX_id]; exact (hX_fut q₀).1
    have hm10_neg : m1 (0, t) < 0 := by
      change B (ϕ (0, y₀)) (Tfc (ϕ (0, y₀))) (Xc (ϕ (0, y₀))) < 0
      rw [hϕ0, hpair0, hT_id, hX_id]; exact (hX_fut q₀).2
    have hm20_neg : m2 (0, t) < 0 := by
      change B (ϕ (0, y₀)) (Tfc (ϕ (0, y₀))) (fderiv ℝ (fun y => ϕ (0, y)) y₀ (v t)) < 0
      rw [hϕ0, hDq0, ContinuousLinearMap.id_apply, hpair0, hT_id, hv_id]
      exact G.pair_neg_of_future (T.timelike q₀) (T.timelike q₀) (T.timelike q₀) hgc0.1 hgc0.2
    let c₂ : ℝ := -gval (0, t) / 2
    have hc₂_pos : 0 < c₂ := by dsimp [c₂]; linarith
    have hdf_cont : ContinuousAt (fun z : ℝ × ℝ => fderiv ℝ fval z (1, 0)) (0, t) :=
      ((hf_sm.fderiv_right (m := 1) (by simp)).clm_apply contDiffAt_const).continuousAt
    let M₀ : ℝ := max (|fderiv ℝ fval (0, t) (1, 0)| + 1) 1
    have hM₀_pos : 0 < M₀ := by positivity
    have hgood : ∀ᶠ z : ℝ × ℝ in 𝓝 (0, t),
        z.2 ∈ I ∧ (z.1, β z.2) ∈ W₀ ∧
        gval z ≤ -c₂ ∧ eval z < 0 ∧ m1 z < 0 ∧ m2 z < 0 ∧
        DifferentiableAt ℝ fval z ∧ fderiv ℝ fval z (1, 0) ≤ M₀ := by
      have h1 : ∀ᶠ z : ℝ × ℝ in 𝓝 (0, t), z.2 ∈ I := continuousAt_snd.eventually (oI.mem_nhds htI)
      have h2 : ∀ᶠ z : ℝ × ℝ in 𝓝 (0, t), (z.1, β z.2) ∈ W₀ :=
        (ContinuousAt.prodMk continuousAt_fst
          (ContinuousAt.comp (f := Prod.snd) (g := β) (hβ_sm.contMDiffAt (oI.mem_nhds htI)).continuousAt continuousAt_snd)).eventually
          (oW₀.mem_nhds h0qW)
      have h3 : ∀ᶠ z : ℝ × ℝ in 𝓝 (0, t), gval z < -c₂ :=
        hg_cont.eventually (Iio_mem_nhds (by dsimp [c₂]; linarith))
      have h4 : ∀ᶠ z : ℝ × ℝ in 𝓝 (0, t), eval z < 0 := he_cont.eventually (Iio_mem_nhds he0_neg)
      have h5 : ∀ᶠ z : ℝ × ℝ in 𝓝 (0, t), m1 z < 0 := hm1_cont.eventually (Iio_mem_nhds hm10_neg)
      have h6 : ∀ᶠ z : ℝ × ℝ in 𝓝 (0, t), m2 z < 0 := hm2_cont.eventually (Iio_mem_nhds hm20_neg)
      have h7 : ∀ᶠ z : ℝ × ℝ in 𝓝 (0, t), DifferentiableAt ℝ fval z :=
        ((hf_sm.of_le (WithTop.coe_le_coe.2 le_top : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).eventually (by norm_num)).mono fun _ h =>
          h.differentiableAt one_ne_zero
      have h8 : ∀ᶠ z : ℝ × ℝ in 𝓝 (0, t), fderiv ℝ fval z (1, 0) < M₀ :=
        hdf_cont.eventually (Iio_mem_nhds (by
          calc fderiv ℝ fval (0, t) (1, 0) ≤ |fderiv ℝ fval (0, t) (1, 0)| := le_abs_self _
            _ < |fderiv ℝ fval (0, t) (1, 0)| + 1 := by linarith
            _ ≤ M₀ := le_max_left _ _))
      exact (h1.and (h2.and (h3.and (h4.and (h5.and (h6.and (h7.and h8))))))).mono
        fun _ ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ => ⟨a1, a2, a3.le, a4, a5, a6, a7, a8.le⟩
    obtain ⟨η, hη_pos, hη_sub⟩ := Metric.mem_nhds_iff.1 hgood
    let ε : ℝ := η / 2
    let r : ℝ := η / 2
    let K : ℝ := max 1 (M₀ / (2 * c₂))
    refine ⟨ε, r, K, half_pos hη_pos, half_pos hη_pos, le_max_left _ _, ?_, ?_, ?_⟩
    · intro t' ht'
      exact (hη_sub (show ((0 : ℝ), t') ∈ Metric.ball (0, t) η by
        rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt (by simpa using hη_pos) (by
          rw [Real.dist_eq, abs_lt]; constructor <;> (dsimp only [ε] at ht'; linarith [ht'.1, ht'.2, hη_pos])))).1
    · intro t' ht' s hs
      exact (hη_sub (show (s, t') ∈ Metric.ball (0, t) η by
        rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt
          (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]; dsimp only [r] at hs; linarith [hs.2, hη_pos])
          (by rw [Real.dist_eq, abs_lt]; constructor <;> (dsimp only [ε] at ht'; linarith [ht'.1, ht'.2, hη_pos])))).2.1.1
    · intro t' ht' s hs lam hlam0 hlam1 a ha hKas
      have hbox (s' : ℝ) (hs' : s' ∈ Icc 0 s) := hη_sub (show (s', t') ∈ Metric.ball (0, t) η by
        rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt
          (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hs'.1]; dsimp only [r] at hs; linarith [hs'.2, hs.2, hη_pos])
          (by rw [Real.dist_eq, abs_lt]; constructor <;> (dsimp only [ε] at ht'; linarith [ht'.1, ht'.2, hη_pos])))
      have hst := hbox s ⟨hs.1, le_rfl⟩
      have h0t := hbox 0 ⟨le_rfl, hs.1⟩
      -- fval(s, t') ≤ M₀ * s by mean value theorem from fval(0, t') ≤ 0
      have hf0_le : fval (0, t') ≤ 0 := by
        have hsrc_t' : β t' ∈ c₀.source := by
          have := h0t.2.1.2; change F.flow 0 (β t') ∈ c₀.source at this; rwa [F.initial] at this
        have hϕ0' : ϕ (0, c₀ (β t')) = c₀ (β t') := by
          change c₀ (F.flow 0 (c₀.symm (c₀ (β t')))) = c₀ (β t'); rw [c₀.left_inv hsrc_t', F.initial]
        have hDq0' : fderiv ℝ (fun y : E => ϕ (0, y)) (c₀ (β t')) = ContinuousLinearMap.id ℝ E := by
          have hev : (fun y : E => ϕ (0, y)) =ᶠ[𝓝 (c₀ (β t'))] id :=
            Filter.mem_of_superset (c₀.open_target.mem_nhds (c₀.map_source hsrc_t')) fun y hy => by
              change c₀ (F.flow 0 (c₀.symm y)) = y; rw [F.initial, c₀.right_inv hy]
          rw [hev.fderiv_eq, fderiv_id]
        have hp' := CausalRelations.metric_pair G c₀ hc₀ (c₀.map_source hsrc_t') (v t') (v t')
        rw [← AtlasChart.field_eq_inverse_derivative c₀ hc₀ (c₀.map_source hsrc_t') (v t'),
            c₀.left_inv hsrc_t'] at hp'
        have hv' : AtlasChart.field c₀ (v t') (β t') = curveVelocity (I := I₀) γ (ψ t') := by
          apply (AtlasChart.deriv_invertible c₀ hc₀ hsrc_t').injective
          rw [AtlasChart.push_field c₀ hc₀ _ hsrc_t']; rfl
        change B (ϕ (0, c₀ (β t'))) (fderiv ℝ (fun y => ϕ (0, y)) (c₀ (β t')) (v t'))
          (fderiv ℝ (fun y => ϕ (0, y)) (c₀ (β t')) (v t')) ≤ 0
        rw [hϕ0', hDq0', ContinuousLinearMap.id_apply, hp', hv']
        exact (GeodesicFlow.geodesic_future_causal D hreg T met u hu hnz h0t.1).1.1
      have hfs_le : fval (s, t') ≤ M₀ * s := by
        have hder (r' : ℝ) (hr' : r' ∈ Icc 0 s) :
            HasDerivAt (fun r'' => fval (r'', t') - M₀ * r'') (fderiv ℝ fval (r', t') (1, 0) - M₀) r' := by
          have hpair : HasFDerivAt (fun r'' : ℝ => (r'', t'))
              ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) r' :=
            (hasFDerivAt_id r').prodMk (hasFDerivAt_const t' r')
          have h1 : HasDerivAt (fun r'' : ℝ => fval (r'', t')) (fderiv ℝ fval (r', t') (1, 0)) r' := by
            change HasDerivAt (fval ∘ fun r'' : ℝ => (r'', t')) (fderiv ℝ fval (r', t') (1, 0)) r'
            exact ((hbox r' hr').2.2.2.2.2.2.1.hasFDerivAt.comp r' hpair).hasDerivAt
          have h2 : HasDerivAt (fun r'' : ℝ => M₀ * r'') M₀ r' := by
            simpa [mul_one] using (hasDerivAt_id r').const_mul M₀
          exact h1.sub h2
        have hanti : AntitoneOn (fun r' => fval (r', t') - M₀ * r') (Icc 0 s) :=
          antitoneOn_of_deriv_nonpos (convex_Icc 0 s)
            (fun r' hr' => (hder r' hr').continuousAt.continuousWithinAt)
            (fun r' hr' => (hder r' (interior_subset hr')).differentiableAt.differentiableWithinAt)
            (fun r' hr' => by
              rw [(hder r' (interior_subset hr')).deriv]
              linarith [(hbox r' (interior_subset hr')).2.2.2.2.2.2.2])
        have h := hanti ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1
        simp only [mul_zero, sub_zero] at h; linarith
      -- Translate the coordinate quadratic form back to T_{Φ(s, β(t'))} M
      have hsrc_s : Φ s (β t') ∈ c₀.source := hst.2.1.2
      have hsrc_0 : β t' ∈ c₀.source := by
        have := h0t.2.1.2; change F.flow 0 (β t') ∈ c₀.source at this; rwa [F.initial] at this
      have hpair_s (w₁ w₂ : E) :
          B (ϕ (s, c₀ (β t'))) w₁ w₂ =
            G.form (Φ s (β t')) (AtlasChart.field c₀ w₁ (Φ s (β t'))) (AtlasChart.field c₀ w₂ (Φ s (β t'))) := by
        have hpt : ϕ (s, c₀ (β t')) = c₀ (Φ s (β t')) := by simp [ϕ, c₀.left_inv hsrc_0]
        rw [hpt]
        have h := CausalRelations.metric_pair G c₀ hc₀ (c₀.map_source hsrc_s) w₁ w₂
        rw [← AtlasChart.field_eq_inverse_derivative c₀ hc₀ (c₀.map_source hsrc_s) w₁,
            ← AtlasChart.field_eq_inverse_derivative c₀ hc₀ (c₀.map_source hsrc_s) w₂,
            c₀.left_inv hsrc_s] at h
        exact h
      have hpt_eq : ϕ (s, c₀ (β t')) = c₀ (Φ s (β t')) := by simp [ϕ, c₀.left_inv hsrc_0]
      have hX_s : AtlasChart.field c₀ (u1 (s, t')) (Φ s (β t')) = X (Φ s (β t')) := by
        apply (AtlasChart.deriv_invertible c₀ hc₀ hsrc_s).injective
        rw [AtlasChart.push_field c₀ hc₀ _ hsrc_s]
        have hq : c₀.symm (ϕ (s, c₀ (β t'))) = Φ s (β t') := by rw [hpt_eq, c₀.left_inv hsrc_s]
        change (mfderiv I₀ I₀ c₀ (c₀.symm (ϕ (s, c₀ (β t')))))
          (X (c₀.symm (ϕ (s, c₀ (β t'))))) = _
        rw [hq]
      have hT_s : AtlasChart.field c₀ (Tfc (ϕ (s, c₀ (β t')))) (Φ s (β t')) = T.field (Φ s (β t')) := by
        apply (AtlasChart.deriv_invertible c₀ hc₀ hsrc_s).injective
        rw [AtlasChart.push_field c₀ hc₀ _ hsrc_s]
        have hq : c₀.symm (ϕ (s, c₀ (β t'))) = Φ s (β t') := by rw [hpt_eq, c₀.left_inv hsrc_s]
        change (mfderiv I₀ I₀ c₀ (c₀.symm (ϕ (s, c₀ (β t')))))
          (T.field (c₀.symm (ϕ (s, c₀ (β t'))))) = _
        rw [hq]
      have hu2_s : AtlasChart.field c₀ (u2 (s, t')) (Φ s (β t')) =
          mfderiv I₀ I₀ (Φ s) (β t') (curveVelocity (I := I₀) γ (ψ t')) := by
        apply (AtlasChart.deriv_invertible c₀ hc₀ hsrc_s).injective
        rw [AtlasChart.push_field c₀ hc₀ _ hsrc_s]
        have hd_symm := (contMDiffAt_symm_of_mem_maximalAtlas hc₀ (c₀.map_source hsrc_0)).mdifferentiableAt (by simp)
        have hd_Φ : MDifferentiableAt I₀ I₀ (Φ s) (β t') :=
          ((F.smooth_slice s).contMDiffAt ((F.open_slice s).mem_nhds hst.2.1.1)).mdifferentiableAt (by simp)
        have hd_c := (contMDiffAt_of_mem_maximalAtlas hc₀ hsrc_s).mdifferentiableAt (by simp)
        have hv_eq : mfderiv I₀ I₀ c₀.symm (c₀ (β t')) (v t') = curveVelocity (I := I₀) γ (ψ t') := by
          rw [← AtlasChart.field_eq_inverse_derivative c₀ hc₀ (c₀.map_source hsrc_0) (v t'), c₀.left_inv hsrc_0]
          apply (AtlasChart.deriv_invertible c₀ hc₀ hsrc_0).injective
          rw [AtlasChart.push_field c₀ hc₀ _ hsrc_0]; rfl
        have hpt0 : c₀.symm (c₀ (β t')) = β t' := c₀.left_inv hsrc_0
        have hch_all := mfderiv_comp_apply (c₀ (β t'))
          (show MDifferentiableAt I₀ I₀ (c₀ ∘ Φ s) (c₀.symm (c₀ (β t'))) by rw [hpt0]; exact hd_c.comp (β t') hd_Φ)
          hd_symm (v t')
        have hch_in := mfderiv_comp_apply (β t') hd_c hd_Φ (curveVelocity (I := I₀) γ (ψ t'))
        change fderiv ℝ (fun y : E => c₀ (Φ s (c₀.symm y))) (c₀ (β t')) (v t') = _
        have hfeq : fderiv ℝ (fun y : E => c₀ (Φ s (c₀.symm y))) (c₀ (β t')) (v t') =
            mfderiv I₀ I₀ ((c₀ ∘ Φ s) ∘ c₀.symm) (c₀ (β t')) (v t') := by
          rw [mfderiv_eq_fderiv]; rfl
        rw [hfeq, hch_all, hv_eq, hpt0, hch_in]
      have hvec : a • X (Φ s (β t')) + mfderiv I₀ I₀ (Φ s) (β t') ((lam • curveVelocity (I := I₀) γ (ψ t')) : TangentSpace I₀ (β t')) =
          a • X (Φ s (β t')) + lam • mfderiv I₀ I₀ (Φ s) (β t') (curveVelocity (I := I₀) γ (ψ t')) := by
        rw [map_smul]
      change G.form (Φ s (β t')) _ _ < 0 ∧ G.form (Φ s (β t')) (T.field (Φ s (β t'))) _ < 0
      rw [hvec]
      constructor
      · have hq : G.form (Φ s (β t'))
            (a • X (Φ s (β t')) + lam • mfderiv I₀ I₀ (Φ s) (β t') (curveVelocity (I := I₀) γ (ψ t')))
            (a • X (Φ s (β t')) + lam • mfderiv I₀ I₀ (Φ s) (β t') (curveVelocity (I := I₀) γ (ψ t'))) =
            a ^ 2 * eval (s, t') + 2 * a * lam * gval (s, t') + lam ^ 2 * fval (s, t') := by
          simp only [eval, gval, fval, hpair_s, hX_s, hu2_s, map_add, map_smul,
            add_apply, smul_apply, smul_eq_mul,
            G.symmetric (Φ s (β t')) _ (X (Φ s (β t')))]
          ring
        rw [hq]
        have h1 : a ^ 2 * eval (s, t') < 0 := mul_neg_of_pos_of_neg (sq_pos_of_pos ha) hst.2.2.2.1
        have h2 : M₀ / (2 * c₂) * s ≤ a := (mul_le_mul_of_nonneg_right (le_max_right _ _) hs.1).trans hKas
        have h3 : M₀ * s ≤ 2 * c₂ * a := by
          have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * c₂ by positivity)
          have hne : (2 * c₂) ≠ 0 := by positivity
          have : 2 * c₂ * (M₀ / (2 * c₂) * s) = M₀ * s := by field_simp
          linarith
        have h4 : 2 * a * lam * gval (s, t') + lam ^ 2 * fval (s, t') ≤ 0 := by
          have ha_g : gval (s, t') ≤ -c₂ := hst.2.2.1
          calc 2 * a * lam * gval (s, t') + lam ^ 2 * fval (s, t')
              ≤ 2 * a * lam * (-c₂) + lam ^ 2 * (M₀ * s) :=
                add_le_add (mul_le_mul_of_nonneg_left ha_g (by positivity))
                  (mul_le_mul_of_nonneg_left hfs_le (sq_nonneg lam))
            _ = lam * (lam * (M₀ * s) - 2 * c₂ * a) := by ring
            _ ≤ lam * (1 * (2 * c₂ * a) - 2 * c₂ * a) :=
                mul_le_mul_of_nonneg_left (sub_le_sub_right
                  (mul_le_mul hlam1 h3 (mul_nonneg hM₀_pos.le hs.1) zero_le_one) _) hlam0
            _ = 0 := by ring
        linarith
      · have hm : G.form (Φ s (β t')) (T.field (Φ s (β t')))
            (a • X (Φ s (β t')) + lam • mfderiv I₀ I₀ (Φ s) (β t') (curveVelocity (I := I₀) γ (ψ t'))) =
            a * m1 (s, t') + lam * m2 (s, t') := by
          simp only [m1, m2, hpair_s, hT_s, hX_s, hu2_s, map_add, map_smul, smul_eq_mul]
        rw [hm]
        exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg ha hst.2.2.2.2.1)
          (mul_nonpos_of_nonneg_of_nonpos hlam0 hst.2.2.2.2.2.1.le)
  -- Build a decreasing sequence t : ℕ → ℝ covering I ∩ (-∞, 0]
  have hI_past : ∃ t : ℕ → ℝ, t 0 = 0 ∧ StrictAnti t ∧ (∀ n, t n ∈ I) ∧
      (∀ s ∈ I, s ≤ 0 → ∃ n, t (n + 1) ≤ s ∧ s ≤ t n) := by
    by_cases hbdd : BddBelow I
    · let a : ℝ := sInf I
      have ha_lt : a < 0 := lt_of_le_of_lt (csInf_le hbdd (hI_nonneg (le_refl (-δ)))) (by linarith)
      have ha_not : a ∉ I := fun haI => by
        obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 oI a haI
        have hlt := csInf_le hbdd (hb (show a - ε / 2 ∈ Metric.ball a ε by
          rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos hε)]; linarith))
        linarith
      let t (n : ℕ) : ℝ := a + (0 - a) * (1 / 2 : ℝ) ^ n
      refine ⟨t, by simp [t], fun i j hij => by
        dsimp [t]; nlinarith [pow_lt_pow_right_of_lt_one₀ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hij],
        fun n => ?_, fun s hs hs0 => ?_⟩
      · have hgt : a < t n := by dsimp [t]; have := pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n; nlinarith
        have hle : t n ≤ 0 := by dsimp [t]; have := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := n); nlinarith
        obtain ⟨r, hrI, hrlt⟩ := Real.lt_sInf_add_pos (⟨0, hI_nonneg (by linarith)⟩ : I.Nonempty) (sub_pos.2 hgt)
        exact hI_ord.out hrI (hI_nonneg (by linarith)) ⟨by linarith, hle⟩
      · have hs_gt : a < s := lt_of_le_of_ne (csInf_le hbdd hs) fun heq => ha_not (heq ▸ hs)
        have hlim : Tendsto t atTop (𝓝 a) := by
          simpa [t] using tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one
            (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul (0 - a))
        obtain ⟨m, hm⟩ := (hlim.eventually (Iio_mem_nhds hs_gt)).exists
        let S : Set ℕ := {k | t k ≤ s}
        have hne : S.Nonempty := ⟨m, hm.le⟩
        let k := Nat.find hne
        have hk : t k ≤ s := Nat.find_spec hne
        cases hk_eq : Nat.find hne with
        | zero =>
          have h0 : t 0 ≤ s := hk_eq ▸ hk
          exact ⟨0, by dsimp [t]; linarith [show s = 0 from le_antisymm hs0 (by simpa [t] using h0)], by simpa [t] using hs0⟩
        | succ n =>
          have hgt : s < t n := lt_of_not_ge (Nat.find_min hne (by omega))
          exact ⟨n, hk_eq ▸ hk, hgt.le⟩
    · let t (n : ℕ) : ℝ := -(n : ℝ)
      refine ⟨t, by simp [t], fun i j hij => by dsimp [t]; linarith [show (i : ℝ) < (j : ℝ) from Nat.cast_lt.2 hij],
        fun n => by
          by_contra hnot
          refine hbdd ⟨t n, fun s hs => ?_⟩
          by_contra hlt; push Not at hlt
          exact hnot (hI_ord.out hs (hI_nonneg (by linarith : -δ ≤ 0)) ⟨hlt.le, by dsimp [t]; linarith⟩),
        fun s _ hs0 => ⟨Nat.floor (-s),
          by dsimp [t]; push_cast; linarith [Nat.lt_floor_add_one (-s)],
          by dsimp [t]; linarith [Nat.floor_le (neg_nonneg.2 hs0)]⟩⟩
  obtain ⟨t, ht0, ht_anti, ht_mem, hcov⟩ := hI_past
  -- On each compact interval [t(n+1), t(n)], cover by finitely many hlocal_ctrl balls to get r_n, K_n!
  have hstep_ctrl (n : ℕ) : ∃ rn Kn : ℝ, 0 < rn ∧ 1 ≤ Kn ∧
      ∀ s ∈ Icc (t (n + 1)) (t n),
        (∀ u ∈ Icc 0 rn, (u, β s) ∈ F.domain) ∧
        (∀ u ∈ Icc 0 rn, ∀ lam ∈ Icc (0 : ℝ) 1, ∀ a : ℝ, 0 < a → Kn * u ≤ a →
          T.FutureTimelikeAt (Φ u (β s))
            (a • X (Φ u (β s)) + mfderiv I₀ I₀ (Φ u) (β s)
              ((lam • curveVelocity (I := I₀) γ (ψ s)) : TangentSpace I₀ (β s)))) := by
    choose ε r K hε hr hK _ hdom hfut using fun s : Icc (t (n + 1)) (t n) =>
      hlocal_ctrl s.1 (hI_ord.out (ht_mem (n + 1)) (ht_mem n) s.2)
    obtain ⟨S, hS⟩ := isCompact_Icc.elim_finite_subcover
      (fun s : Icc (t (n + 1)) (t n) => Ioo (s.1 - ε s) (s.1 + ε s))
      (fun _ => isOpen_Ioo)
      (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, ⟨by linarith [hε ⟨x, hx⟩], by linarith [hε ⟨x, hx⟩]⟩⟩)
    have hSne : S.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have := hS ⟨le_rfl, (ht_anti (Nat.lt_succ_self n)).le⟩
      simp [hempty] at this
    let rn := S.inf' hSne r
    let Kn := S.sup' hSne K
    refine ⟨rn, Kn, (Finset.lt_inf'_iff _).2 fun s _ => hr s, ?_, fun s hs => ?_⟩
    · obtain ⟨s₀, hs₀⟩ := hSne; exact (hK s₀).trans (Finset.le_sup' K hs₀)
    · obtain ⟨s₀, hs₀, hmem⟩ := mem_iUnion₂.1 (hS hs)
      have hmem_cc : s ∈ Icc (s₀.1 - ε s₀) (s₀.1 + ε s₀) := ⟨hmem.1.le, hmem.2.le⟩
      have hr_le : rn ≤ r s₀ := Finset.inf'_le r hs₀
      have hK_le : K s₀ ≤ Kn := Finset.le_sup' K hs₀
      exact ⟨fun u hu => hdom s₀ s hmem_cc u ⟨hu.1, hu.2.trans hr_le⟩,
        fun u hu lam hlam a ha hKua =>
          hfut s₀ s hmem_cc u ⟨hu.1, hu.2.trans hr_le⟩ lam hlam.1 hlam.2 a ha
            ((mul_le_mul_of_nonneg_right hK_le hu.1).trans hKua)⟩
  choose rraw Kraw hrraw hKraw hctrl using hstep_ctrl
  let rseq (n : ℕ) : ℝ := (Finset.range (n + 1)).inf' (by simp) rraw
  let Kseq (n : ℕ) : ℝ := max (1 / (t n - t (n + 1))) ((Finset.range (n + 1)).sup' (by simp) Kraw)
  let Kmon (n : ℕ) : ℝ := (Finset.range (n + 1)).sup' (by simp) Kseq
  have hr_pos (n : ℕ) : 0 < rseq n := (Finset.lt_inf'_iff _).2 fun k _ => hrraw k
  have hr_anti : Antitone rseq := fun i j hij =>
    Finset.le_inf' _ _ fun k hk => Finset.inf'_le rraw (Finset.range_mono (Nat.succ_le_succ hij) hk)
  have hK_ge (n : ℕ) : max 1 (1 / (t n - t (n + 1))) ≤ Kmon n := by
    have h1 : 1 ≤ Kseq n := (hKraw n).trans ((Finset.le_sup' Kraw (Finset.mem_range.2 (Nat.lt_succ_self n))).trans (le_max_right _ _))
    have h2 : 1 / (t n - t (n + 1)) ≤ Kseq n := le_max_left _ _
    exact (max_le h1 h2).trans (Finset.le_sup' Kseq (Finset.mem_range.2 (Nat.lt_succ_self n)))
  have hK_mono : Monotone Kmon := fun i j hij =>
    Finset.sup'_le _ _ fun k hk => Finset.le_sup' Kseq (Finset.range_mono (Nat.succ_le_succ hij) hk)
  have hbelow (n : ℕ) (s : ℝ) (hs : s ∈ I) (_hgt : t n < s) : Ioo (t n) (max s 1) ⊆ I :=
    fun x hx => hI_ord.out (ht_mem n) (by
      rcases max_cases s 1 with ⟨heq, _⟩ | ⟨heq, _⟩
      · rw [heq]; exact hs
      · rw [heq]; exact hI_nonneg (by linarith : -δ ≤ 1)) ⟨hx.1.le, hx.2.le⟩
  obtain ⟨h, hh_sm, hh_pos, hh_bd, hh_dec, hh_grow⟩ := exists_smooth_decay_barrier
    oI ht0 ht_anti ht_mem hcov hbelow hr_pos hr_anti hK_ge hK_mono
  -- Build the pushed curve σ(s) = Φ(h s, β s) on Jσ = {s ∈ I | (h s, β s) ∈ F.domain}
  let σ (s : ℝ) : M := Φ (h s) (β s)
  let Jσ : Set ℝ := {s ∈ I | (h s, β s) ∈ F.domain}
  have oJσ : IsOpen Jσ := by
    have hcont : ContinuousOn (fun s => (h s, β s)) I := hh_sm.continuousOn.prodMk hβ_sm.continuousOn
    exact hcont.isOpen_inter_preimage oI F.open_domain
  have hJσ_past {s : ℝ} (hs : s ∈ I) (hle : s ≤ 0) : s ∈ Jσ := by
    obtain ⟨n, hlo, hhi⟩ := hcov s hs hle
    have hh_le : h s ≤ rraw n := (hh_bd n s ⟨hlo, hhi⟩).1.trans (Finset.inf'_le rraw (Finset.mem_range.2 (Nat.lt_succ_self n)))
    exact ⟨hs, (hctrl n s ⟨hlo, hhi⟩).1 (h s) ⟨(hh_pos s hs).1.le, hh_le⟩⟩
  have hJσ_ord : Jσ.OrdConnected := ⟨fun a ha b hb x hx => by
    have hxI : x ∈ I := hI_ord.out ha.1 hb.1 hx
    by_cases hx0 : x ≤ 0
    · exact hJσ_past hxI hx0
    · have hb0 : 0 ≤ b := le_trans (le_of_not_ge hx0) hx.2
      have hmono : MonotoneOn h I := monotoneOn_of_deriv_nonneg (isPreconnected_iff_ordConnected.2 hI_ord |>.convex)
        hh_sm.continuousOn
        (fun s hs => (hh_sm.contDiffAt (oI.mem_nhds (interior_subset hs))).differentiableAt (by simp) |>.differentiableWithinAt)
        (fun s hs => (hh_pos s (interior_subset hs)).2.le)
      have hβx : β x = γ 0 := by dsimp [β]; rw [hψ_zero (by linarith)]
      have hβb : β b = γ 0 := by dsimp [β]; rw [hψ_zero (by linarith)]
      have h0d : (0, γ 0) ∈ F.domain := F.zero_mem _
      have hbd : (h b, γ 0) ∈ F.domain := by rw [← hβb]; exact hb.2
      have hxd : (h x, γ 0) ∈ F.domain := (F.interval (γ 0)).out h0d hbd ⟨(hh_pos x hxI).1.le, hmono hxI hb.1 hx.2⟩
      exact ⟨hxI, by rwa [hβx]⟩⟩
  -- σ is smooth and strictly future timelike on Jσ
  have hgen_F (u : ℝ) (p : M) (hd : (u, p) ∈ F.domain) :
      curveVelocity (I := I₀) (fun r => F.flow r p) u = X (F.flow u p) := by
    have oU : IsOpen {r : ℝ | (r, p) ∈ F.domain} :=
      F.open_domain.preimage (continuous_id.prodMk continuous_const)
    have hdu := (F.integral p u hd).hasMFDerivAt (oU.mem_nhds hd)
    change mfderiv 𝓘(ℝ, ℝ) I₀ (fun r => F.flow r p) u (1 : ℝ) = X (F.flow u p)
    rw [hdu.mfderiv]; exact one_smul ℝ _
  have hσ_sm : ContMDiffOn 𝓘(ℝ, ℝ) I₀ ∞ σ Jσ := by
    have hmap : ContMDiffOn 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I₀) ∞ (fun s => (h s, β s)) Jσ :=
      (hh_sm.mono fun _ hs => hs.1).contMDiffOn.prodMk (hβ_sm.mono fun _ hs => hs.1)
    exact F.smooth.comp hmap (fun _ hs => hs.2)
  have hσ_fut : T.IsFutureTimelikeCurveOn Jσ σ := by
    refine ⟨hσ_sm, fun s hs => ?_⟩
    have hd_pair : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I₀) (fun r => (h r, β r)) s :=
      ((hh_sm.contDiffAt (oI.mem_nhds hs.1)).contMDiffAt.prodMk
        (hβ_sm.contMDiffAt (oI.mem_nhds hs.1))).mdifferentiableAt (by simp)
    have hd_F : MDifferentiableAt (𝓘(ℝ, ℝ).prod I₀) I₀ (fun z : ℝ × M => Φ z.1 z.2) (h s, β s) :=
      (F.smooth.contMDiffAt (F.open_domain.mem_nhds hs.2)).mdifferentiableAt (by simp)
    have hvel : curveVelocity (I := I₀) σ s =
        deriv h s • X (σ s) + mfderiv I₀ I₀ (Φ (h s)) (β s)
          ((ρ s • curveVelocity (I := I₀) γ (ψ s)) : TangentSpace I₀ (β s)) := by
      have hch := mfderiv_comp_apply s hd_F hd_pair (1 : ℝ)
      have hsplit : mfderiv (𝓘(ℝ, ℝ).prod I₀) I₀ (fun z : ℝ × M => Φ z.1 z.2) (h s, β s)
          (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I₀) (fun r => (h r, β r)) s (1 : ℝ)) =
          deriv h s • X (σ s) + mfderiv I₀ I₀ (Φ (h s)) (β s) (curveVelocity (I := I₀) β s) := by
        have hsum_v : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I₀) (fun r => (h r, β r)) s (1 : ℝ) =
            (deriv h s, curveVelocity (I := I₀) β s) := by
          have hdh := ((hh_sm.contDiffAt (oI.mem_nhds hs.1)).differentiableAt (by simp)).mdifferentiableAt
          have hdβ := (hβ_sm.contMDiffAt (oI.mem_nhds hs.1)).mdifferentiableAt (by simp)
          refine Prod.ext ?_ ?_
          · have hm := mfderiv_comp_apply s mdifferentiableAt_fst (hdh.prodMk hdβ) ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) s)
            rw [mfderiv_fst] at hm
            refine hm.symm.trans ?_
            change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) h s ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) s) = deriv h s
            rw [mfderiv_eq_fderiv]; change fderiv ℝ h s 1 = deriv h s; exact fderiv_apply_one_eq_deriv
          · have hm := mfderiv_comp_apply s mdifferentiableAt_snd (hdh.prodMk hdβ) ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) s)
            rw [mfderiv_snd] at hm; exact hm.symm
        rw [hsum_v]
        have hpair_add : ((deriv h s, curveVelocity (I := I₀) β s) : ℝ × TangentSpace I₀ (β s)) =
            (deriv h s, 0) + (0, curveVelocity (I := I₀) β s) := by
          ext <;> simp
        rw [hpair_add, map_add]
        have h1 : mfderiv (𝓘(ℝ, ℝ).prod I₀) I₀ (fun z : ℝ × M => Φ z.1 z.2) (h s, β s) (deriv h s, 0) =
            deriv h s • X (σ s) := by
          have hd_mk1 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I₀) (fun r : ℝ => (r, β s)) (h s) :=
            mdifferentiableAt_id.prodMk mdifferentiableAt_const
          have hcomp := mfderiv_comp_apply (h s) hd_F hd_mk1
            ((deriv h s : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (h s))
          have harg1 : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I₀) (fun r : ℝ => (r, β s)) (h s) (deriv h s) = (deriv h s, 0) := by
            refine Prod.ext ?_ ?_
            · have hm := mfderiv_comp_apply (h s) (mdifferentiableAt_fst (x := (h s, β s))) hd_mk1 (deriv h s)
              rw [mfderiv_fst] at hm
              exact hm.symm.trans (by
                change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) _root_.id (h s) (deriv h s) = deriv h s
                rw [mfderiv_id]; rfl)
            · have hm := mfderiv_comp_apply (h s) (mdifferentiableAt_snd (x := (h s, β s))) hd_mk1 (deriv h s)
              rw [mfderiv_snd] at hm
              exact hm.symm.trans (by
                change mfderiv 𝓘(ℝ, ℝ) I₀ (fun _ : ℝ => β s) (h s) (deriv h s) = 0
                rw [mfderiv_const]; rfl)
          rw [harg1] at hcomp
          have hgen : mfderiv 𝓘(ℝ, ℝ) I₀ (fun r => Φ r (β s)) (h s) ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (h s)) = X (σ s) :=
            hgen_F (h s) (β s) hs.2
          have hlin : mfderiv 𝓘(ℝ, ℝ) I₀ (fun r => Φ r (β s)) (h s) (deriv h s) = deriv h s • X (σ s) := by
            have hsm_eq : ((deriv h s : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (h s)) =
                deriv h s • ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (h s)) := by
              change deriv h s = deriv h s * 1; ring
            conv_lhs => rw [hsm_eq]
            rw [map_smul, hgen]
          exact hcomp.symm.trans hlin
        have h2 : mfderiv (𝓘(ℝ, ℝ).prod I₀) I₀ (fun z : ℝ × M => Φ z.1 z.2) (h s, β s) (0, curveVelocity (I := I₀) β s) =
            mfderiv I₀ I₀ (Φ (h s)) (β s) (curveVelocity (I := I₀) β s) := by
          have hd_mk2 : MDifferentiableAt I₀ (𝓘(ℝ, ℝ).prod I₀) (Prod.mk (h s)) (β s) :=
            mdifferentiableAt_const.prodMk mdifferentiableAt_id
          have hcomp := mfderiv_comp_apply (β s) hd_F hd_mk2 (curveVelocity (I := I₀) β s)
          have harg2 : mfderiv I₀ (𝓘(ℝ, ℝ).prod I₀) (Prod.mk (h s)) (β s) (curveVelocity (I := I₀) β s) =
              (0, curveVelocity (I := I₀) β s) := by
            refine Prod.ext ?_ ?_
            · have hm := mfderiv_comp_apply (β s) (mdifferentiableAt_fst (x := (h s, β s))) hd_mk2
                (curveVelocity (I := I₀) β s)
              rw [mfderiv_fst] at hm
              exact hm.symm.trans (by
                change mfderiv I₀ 𝓘(ℝ, ℝ) (fun _ : M => h s) (β s) (curveVelocity (I := I₀) β s) = 0
                rw [mfderiv_const]; rfl)
            · have hm := mfderiv_comp_apply (β s) (mdifferentiableAt_snd (x := (h s, β s))) hd_mk2
                (curveVelocity (I := I₀) β s)
              rw [mfderiv_snd] at hm
              exact hm.symm.trans (by
                change mfderiv I₀ I₀ _root_.id (β s) (curveVelocity (I := I₀) β s) = curveVelocity (I := I₀) β s
                rw [mfderiv_id]; rfl)
          rw [harg2] at hcomp
          exact hcomp.symm
        rw [h1, h2]
      have hβ_vel : curveVelocity (I := I₀) β s = ρ s • curveVelocity (I := I₀) γ (ψ s) := by
        have hd1 := (hγ_sm.contMDiffAt (oJ₀.mem_nhds hs.1)).mdifferentiableAt (by simp)
        have hd2 := (hψ_deriv s).differentiableAt.mdifferentiableAt
        have h := mfderiv_comp_apply s hd1 hd2 ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) s)
        change mfderiv 𝓘(ℝ, ℝ) I₀ (γ ∘ ψ) s ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) s) = _
        have hdψ : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ψ s ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) s) = ρ s := by
          rw [mfderiv_eq_fderiv]; change fderiv ℝ ψ s 1 = ρ s
          rw [fderiv_apply_one_eq_deriv, (hψ_deriv s).deriv]
        have hsm_eq : ((ρ s : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (ψ s)) =
            ρ s • ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (ψ s)) := by
          change ρ s = ρ s * 1; ring
        rw [h, hdψ]; conv_lhs => rw [hsm_eq]
        rw [map_smul]; rfl
      exact (hch.trans hsplit).trans (by rw [hβ_vel])
    rw [hvel]
    by_cases hs0 : s ≤ 0
    · obtain ⟨n, hlo, hhi⟩ := hcov s hs.1 hs0
      have hh_b := hh_bd n s ⟨hlo, hhi⟩
      have hh_le : h s ≤ rraw n := hh_b.1.trans (Finset.inf'_le rraw (Finset.mem_range.2 (Nat.lt_succ_self n)))
      have hK_le : Kraw n ≤ Kmon n :=
        (Finset.le_sup' Kraw (Finset.mem_range.2 (Nat.lt_succ_self n))).trans
          ((le_max_right _ _).trans (Finset.le_sup' Kseq (Finset.mem_range.2 (Nat.lt_succ_self n))))
      have hK_mul : Kraw n * h s ≤ deriv h s := by
        have h1 : Kraw n ≤ deriv h s / h s := hK_le.trans hh_b.2
        exact (le_div_iff₀ (hh_pos s hs.1).1).1 h1
      exact (hctrl n s ⟨hlo, hhi⟩).2 (h s) ⟨(hh_pos s hs.1).1.le, hh_le⟩ (ρ s)
        ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
        (deriv h s) (hh_pos s hs.1).2 hK_mul
    · rw [hρ_zero (by linarith), zero_smul, map_zero, add_zero]
      exact ⟨by simp only [map_smul, smul_apply, smul_eq_mul]
                exact mul_neg_of_pos_of_neg (hh_pos s hs.1).2
                  (mul_neg_of_pos_of_neg (hh_pos s hs.1).2 (hX_fut (σ s)).1),
             by simp only [map_smul, smul_eq_mul]
                exact mul_neg_of_pos_of_neg (hh_pos s hs.1).2 (hX_fut (σ s)).2⟩
  -- σ is EndpointFreeOn Jσ univ
  have hσ_free : EndpointFreeOn σ Jσ univ := fun y _ => by
    have : Nonempty Jσ := ⟨⟨0, hJσ_past (hI_nonneg (by linarith)) le_rfl⟩⟩
    have hh_to_zero : Tendsto (fun s : Jσ => h s.1) atBot (𝓝 (0 : ℝ)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      rw [eventually_atBot]
      have hlim_seq : Tendsto (fun n : ℕ => rseq 0 * Real.exp (-(n : ℝ))) atTop (𝓝 0) := by
        simpa [mul_zero] using
          ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).comp tendsto_natCast_atTop_atTop).const_mul (rseq 0)
      obtain ⟨N, hN⟩ := (hlim_seq.eventually (Iio_mem_nhds hε)).exists
      refine ⟨⟨t N, hJσ_past (ht_mem N) (by rw [← ht0]; exact ht_anti.antitone (Nat.zero_le N))⟩, fun s hs => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_pos (hh_pos s.1 s.2.1).1]
      have hmono : MonotoneOn h I := monotoneOn_of_deriv_nonneg
        (isPreconnected_iff_ordConnected.2 hI_ord |>.convex)
        hh_sm.continuousOn
        (fun r hr => (hh_sm.contDiffAt (oI.mem_nhds (interior_subset hr))).differentiableAt (by simp) |>.differentiableWithinAt)
        (fun r hr => (hh_pos r (interior_subset hr)).2.le)
      have h1 : h s.1 ≤ h (t N) := hmono s.2.1 (ht_mem N) hs
      have h2 : h (t N) ≤ rseq 0 * Real.exp (-(N : ℝ)) := hh_dec N
      linarith [hN]
    constructor
    · -- Past end: σ(s) → y forces β(s) = Φ(-h(s), σ(s)) → y, contradicting γ's past inextendibility
      intro hlim
      have hneg_lim : Tendsto (fun s : Jσ => (-h s.1, σ s.1)) atBot (𝓝 ((0 : ℝ), y)) := by
        simpa only [neg_zero] using hh_to_zero.neg.prodMk_nhds hlim
      have hev_dom : ∀ᶠ s : Jσ in atBot, (-h s.1, σ s.1) ∈ F.domain :=
        hneg_lim (F.open_domain.mem_nhds (F.zero_mem y))
      have hβ_lim : Tendsto (fun s : Jσ => β s.1) atBot (𝓝 y) := by
        have hFlim := ((F.smooth.contMDiffAt (F.open_domain.mem_nhds (F.zero_mem y))).continuousAt.tendsto).comp hneg_lim
        rw [F.initial] at hFlim
        refine hFlim.congr' (hev_dom.mono fun s hs => ?_)
        change F.flow (-h s.1) (F.flow (h s.1) (β s.1)) = β s.1
        rw [← F.add_value s.2.2 hs, add_neg_cancel, F.initial]
      -- On (-∞, -2δ], ψ(s) = s + C is an affine bijection onto (-∞, ψ(-2δ)]
      let Cψ : ℝ := 2 * δ + ψ (-2 * δ)
      have hψ_m2_ge : -2 * δ ≤ ψ (-2 * δ) := by
        have h1 := hψ_ge (-2 * δ); rw [min_eq_left (by linarith : -2 * δ ≤ -δ)] at h1; exact h1
      have hψ_m2_J : ψ (-2 * δ) ∈ J₀ := hsub_δ ⟨by linarith, hψ_le0 (-2 * δ)⟩
      have hψ_m2_I : (-2 * δ) ∈ I := hψ_m2_J
      have hshift_to_Jσ {r : ℝ} (hr : r ∈ J₀) (hle : r ≤ ψ (-2 * δ)) : r - Cψ ∈ Jσ := by
        have hs_le : r - Cψ ≤ -2 * δ := by dsimp [Cψ]; linarith
        have hψs : ψ (r - Cψ) = r := by rw [hψ_neg2 hs_le]; ring
        exact hJσ_past (show ψ (r - Cψ) ∈ J₀ by rwa [hψs]) (by linarith)
      have hγ_lim : Tendsto (fun r : J₀ => γ r.1) atBot (𝓝 y) := by
        let subMap (r : J₀) : Jσ :=
          if hle : r.1 ≤ ψ (-2 * δ) then ⟨r.1 - Cψ, hshift_to_Jσ r.2 hle⟩
          else ⟨-2 * δ, hJσ_past hψ_m2_I (by linarith)⟩
        have htend_sub : Tendsto subMap atBot atBot := by
          rw [tendsto_atBot]
          intro ⟨s₀, hs₀⟩
          have : Nonempty J₀ := ⟨⟨0, h0J⟩⟩
          rw [eventually_atBot]
          refine ⟨⟨min (ψ (-2 * δ)) (s₀ + Cψ), ?_⟩, fun r hr => ?_⟩
          · rcases min_cases (ψ (-2 * δ)) (s₀ + Cψ) with ⟨heq, _⟩ | ⟨heq, hlt⟩
            · rw [heq]; exact hψ_m2_J
            · have hs₀_le : s₀ ≤ -2 * δ := by
                by_contra hgt; push Not at hgt
                have hψs : ψ (-2 * δ) ≤ ψ s₀ := by
                  have hmono : Monotone ψ := monotone_of_deriv_nonneg (fun r => (hψ_deriv r).differentiableAt)
                    (fun r => by rw [(hψ_deriv r).deriv]; exact Real.smoothTransition.nonneg _)
                  exact hmono hgt.le
                linarith [show ψ (-2 * δ) = -2 * δ + Cψ by dsimp [Cψ]; ring]
              have hmem_s : s₀ + Cψ ∈ J₀ := by rw [← hψ_neg2 hs₀_le]; exact hs₀.1
              change min (ψ (-2 * δ)) (s₀ + Cψ) ∈ J₀; rw [heq]; exact hmem_s
          · have hr' : r.1 ≤ min (ψ (-2 * δ)) (s₀ + Cψ) := hr
            have hle : r.1 ≤ ψ (-2 * δ) := hr'.trans (min_le_left _ _)
            have h1 : r.1 ≤ s₀ + Cψ := hr'.trans (min_le_right _ _)
            change (subMap r).1 ≤ s₀
            simp only [subMap, dite_eq_left hle]; linarith
        refine (hβ_lim.comp htend_sub).congr' ?_
        filter_upwards [eventually_le_atBot (⟨ψ (-2 * δ), hψ_m2_J⟩ : J₀)] with r hr
        have hle : r.1 ≤ ψ (-2 * δ) := hr
        simp only [Function.comp_def, subMap, dite_eq_left hle, β]
        congr 1
        rw [hψ_neg2 (by dsimp [Cψ]; linarith)]; ring
      by_cases hbdd : BddBelow J₀
      · let b : ℝ := sInf J₀
        have hb_cl : b ∈ closure J₀ := Metric.mem_closure_iff.2 fun ε hε => by
          obtain ⟨r, hrJ, hrlt⟩ := Real.lt_sInf_add_pos (⟨0, h0J⟩ : J₀.Nonempty) hε
          refine ⟨r, hrJ, ?_⟩
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 (csInf_le hbdd hrJ))]; linarith
        have hb_not : b ∉ J₀ := fun hb => by
          obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 oJ₀ b hb
          have := csInf_le hbdd (hball (show b - ε / 2 ∈ Metric.ball b ε by
            rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos hε)]; linarith))
          linarith
        let cy := chartAt E y
        have hcy_src : y ∈ cy.source := mem_chart_source E y
        obtain ⟨rK, hrK_pos, hrK_sub⟩ := Metric.isOpen_iff.1 cy.open_target (cy y) (cy.map_source hcy_src)
        let K : Set M := cy.symm '' Metric.closedBall (cy y) (rK / 2)
        have hK_cpt : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn
          (cy.continuousOn_symm.mono ((Metric.closedBall_subset_ball (half_lt_self hrK_pos)).trans hrK_sub))
        have hK_nhds : K ∈ 𝓝 y := Filter.mem_of_superset
          ((cy.continuousOn_toFun.isOpen_inter_preimage cy.open_source Metric.isOpen_ball).mem_nhds
            ⟨hcy_src, Metric.mem_ball_self (half_pos hrK_pos)⟩)
          fun z hz => ⟨cy z, Metric.ball_subset_closedBall hz.2, cy.left_inv hz.1⟩
        have hev_out := GeodesicFlow.geodesic_causal_base_escape T D hreg met strong u hu hnz hb_cl hb_not hK_cpt
        obtain ⟨U, hU_nhds, hU_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hev_out
        obtain ⟨η, hη_pos, hη_sub⟩ := Metric.mem_nhds_iff.1 hU_nhds
        have hev_in := hγ_lim hK_nhds
        have : Nonempty J₀ := ⟨⟨0, h0J⟩⟩
        obtain ⟨⟨r₁, hr₁J⟩, hr₁⟩ := eventually_atBot.1 hev_in
        obtain ⟨r₂, hr₂J, hr₂_lt⟩ := Real.lt_sInf_add_pos (⟨0, h0J⟩ : J₀.Nonempty) hη_pos
        let r₀ : ℝ := min r₁ r₂
        have hr₀J : r₀ ∈ J₀ := by
          rcases min_cases r₁ r₂ with ⟨h1, _⟩ | ⟨h1, _⟩
          · change min r₁ r₂ ∈ J₀; rw [h1]; exact hr₁J
          · change min r₁ r₂ ∈ J₀; rw [h1]; exact hr₂J
        have hmem_U : r₀ ∈ U := hη_sub (by
          rw [Metric.mem_ball, Real.dist_eq]
          have hge : b ≤ r₀ := csInf_le hbdd hr₀J
          have hle : r₀ < b + η := lt_of_le_of_lt (min_le_right _ _) hr₂_lt
          rw [abs_of_nonneg (by linarith)]; linarith)
        exact hU_sub ⟨hmem_U, hr₀J⟩ (hr₁ ⟨r₀, hr₀J⟩ (min_le_left _ _))
      · exact causal_maximalGeodesic_no_limit_atBot T D hreg met u hu hnz hbdd y hγ_lim
    · -- Future end: for s ≥ 0, σ(s) = Φ(h(s), γ(0)), and h(s) → +∞
      intro hlim
      let JF : Set ℝ := {r : ℝ | (r, γ 0) ∈ F.domain}
      have h0I : (0 : ℝ) ∈ I := hI_nonneg (by linarith)
      have h0Jσ : (0 : ℝ) ∈ Jσ := hJσ_past h0I le_rfl
      have hmono_h : MonotoneOn h I := monotoneOn_of_deriv_nonneg
        (isPreconnected_iff_ordConnected.2 hI_ord |>.convex)
        hh_sm.continuousOn
        (fun r hr => (hh_sm.contDiffAt (oI.mem_nhds (interior_subset hr))).differentiableAt (by simp) |>.differentiableWithinAt)
        (fun r hr => (hh_pos r (interior_subset hr)).2.le)
      have hstrict_h : StrictMonoOn h I := strictMonoOn_of_deriv_pos
        (isPreconnected_iff_ordConnected.2 hI_ord |>.convex)
        hh_sm.continuousOn
        (fun r hr => (hh_pos r (interior_subset hr)).2)
      have hinv_h {r : ℝ} (hr : r ∈ JF) (hge : h 0 ≤ r) : ∃ s ∈ Jσ, 0 ≤ s ∧ h s = r := by
        let s_hi : ℝ := Real.log (r / h 0)
        have hs_hi_nn : 0 ≤ s_hi := Real.log_nonneg ((one_le_div (hh_pos 0 h0I).1).2 hge)
        have hhi_ge : r ≤ h s_hi := by
          have := hh_grow s_hi (hI_nonneg (by linarith)) hs_hi_nn
          rwa [Real.exp_log (div_pos (lt_of_lt_of_le (hh_pos 0 h0I).1 hge) (hh_pos 0 h0I).1),
               mul_div_cancel₀ _ (hh_pos 0 h0I).1.ne'] at this
        have hcont_h : ContinuousOn h (Icc 0 s_hi) := hh_sm.continuousOn.mono fun x hx => hI_nonneg (by linarith [hx.1])
        obtain ⟨s, hs, hhs⟩ := intermediate_value_Icc hs_hi_nn hcont_h ⟨hge, hhi_ge⟩
        have hsI : s ∈ I := hI_nonneg (by linarith [hs.1])
        have hβs : β s = γ 0 := by dsimp [β]; rw [hψ_zero (by linarith [hs.1])]
        exact ⟨s, ⟨hsI, by rw [hβs, hhs]; exact hr⟩, hs.1, hhs⟩
      have hΦ_lim : Tendsto (fun r : JF => F.flow r.1 (γ 0)) atTop (𝓝 y) := by
        rw [tendsto_def]
        intro W hW
        obtain ⟨⟨s₁, hs₁Jσ⟩, hs₁⟩ := eventually_atTop.1 (hlim hW)
        have h0_le : h 0 ≤ h (max s₁ 0) := hmono_h h0I (hI_nonneg (by linarith [le_max_right s₁ 0])) (le_max_right _ _)
        have hmax_Jσ : max s₁ 0 ∈ Jσ := by
          rcases max_cases s₁ 0 with ⟨heq, _⟩ | ⟨heq, _⟩
          · rw [heq]; exact hs₁Jσ
          · rw [heq]; exact h0Jσ
        have hmax_JF : h (max s₁ 0) ∈ JF := by
          have := hmax_Jσ.2; rwa [show β (max s₁ 0) = γ 0 by dsimp [β]; rw [hψ_zero (by linarith [le_max_right s₁ 0])]] at this
        filter_upwards [eventually_ge_atTop (⟨h (max s₁ 0), hmax_JF⟩ : JF)] with r hr
        obtain ⟨s, hsJσ, hs0, hhs⟩ := hinv_h r.2 (h0_le.trans hr)
        have hs_ge : max s₁ 0 ≤ s := by
          by_contra hlt; push Not at hlt
          have hlt' : h s < h (max s₁ 0) := hstrict_h hsJσ.1 hmax_Jσ.1 hlt
          rw [hhs] at hlt'; exact (not_lt_of_ge hr) hlt'
        have hmem := hs₁ ⟨s, hsJσ⟩ ((le_max_left s₁ 0).trans hs_ge)
        have hβs : β s = γ 0 := by dsimp [β]; rw [hψ_zero (by linarith)]
        simpa [σ, Φ, hβs, hhs] using hmem
      by_cases hbdd : BddAbove JF
      · let b : ℝ := sSup JF
        have hb_not : (b, γ 0) ∉ F.domain := fun hb => by
          have oJF : IsOpen JF := F.open_domain.preimage (continuous_id.prodMk continuous_const)
          obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 oJF b hb
          have := le_csSup hbdd (show b + ε / 2 ∈ JF from hball (by
            rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos hε)]; linarith))
          linarith
        let cy := chartAt E y
        have hcy_src : y ∈ cy.source := mem_chart_source E y
        obtain ⟨rK, hrK_pos, hrK_sub⟩ := Metric.isOpen_iff.1 cy.open_target (cy y) (cy.map_source hcy_src)
        let K : Set M := cy.symm '' Metric.closedBall (cy y) (rK / 2)
        have hK_cpt : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn
          (cy.continuousOn_symm.mono ((Metric.closedBall_subset_ball (half_lt_self hrK_pos)).trans hrK_sub))
        have hK_nhds : K ∈ 𝓝 y := Filter.mem_of_superset
          ((cy.continuousOn_toFun.isOpen_inter_preimage cy.open_source Metric.isOpen_ball).mem_nhds
            ⟨hcy_src, Metric.mem_ball_self (half_pos hrK_pos)⟩)
          fun z hz => ⟨cy z, Metric.ball_subset_closedBall hz.2, cy.left_inv hz.1⟩
        have hev_out := F.eventually_escape_compact hb_not hK_cpt
        obtain ⟨U, hU_nhds, hU_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hev_out
        obtain ⟨η, hη_pos, hη_sub⟩ := Metric.mem_nhds_iff.1 hU_nhds
        have : Nonempty JF := ⟨⟨0, F.zero_mem _⟩⟩
        obtain ⟨⟨r₁, hr₁J⟩, hr₁⟩ := eventually_atTop.1 (hΦ_lim hK_nhds)
        obtain ⟨r₂, hr₂J, hr₂_gt⟩ := exists_lt_of_lt_csSup (⟨0, F.zero_mem _⟩ : JF.Nonempty) (show b - η < b by linarith)
        let r₀ : ℝ := max r₁ r₂
        have hr₀J : r₀ ∈ JF := by
          rcases max_cases r₁ r₂ with ⟨h1, _⟩ | ⟨h1, _⟩
          · change max r₁ r₂ ∈ JF; rw [h1]; exact hr₁J
          · change max r₁ r₂ ∈ JF; rw [h1]; exact hr₂J
        have hmem_U : r₀ ∈ U := hη_sub (by
          rw [Metric.mem_ball, Real.dist_eq]
          have hle : r₀ ≤ b := le_csSup hbdd hr₀J
          have hgt : b - η < r₀ := lt_of_lt_of_le hr₂_gt (le_max_right _ _)
          rw [abs_of_nonpos (by linarith)]; linarith)
        exact hU_sub ⟨hmem_U, hr₀J⟩ (hr₁ ⟨r₀, hr₀J⟩ (le_max_left _ _))
      · exact smooth_timelike_orbit_no_limit_atTop T hX_sm hX_fut F (γ 0) hbdd y hΦ_lim
  -- By Cauchy property, σ hits A at some sA ∈ Jσ
  obtain ⟨sA, ⟨hsA, hσA⟩, _⟩ := hC.2 Jσ ⟨0, hJσ_past (hI_nonneg (by linarith)) le_rfl⟩ oJσ hJσ_ord σ hσ_fut (fun _ _ => mem_univ _) hσ_free
  have hβ_past : β sA ∈ T.chronologicalPast A :=
    ⟨σ sA, hσA, by
      have hpos := (hh_pos sA hsA.1).1
      let piece : SmoothCurvePiece I₀ (β sA) (σ sA) :=
        { start := 0, finish := h sA, ordered := hpos, curve := fun r => Φ r (β sA)
          start_eq := F.initial _, finish_eq := rfl
          smooth := fun r hr =>
            (F.trajectory_smooth (β sA)).contMDiffAt
              ((F.open_domain.preimage (continuous_id.prodMk continuous_const)).mem_nhds
                ((F.interval (β sA)).out (F.zero_mem _) hsA.2 hr)) }
      exact TimeOrientation.TimelikePiece.chronological ⟨piece,
        fun r hr => (piece.smooth r hr).contMDiffWithinAt,
        fun r hr => by
          have hd : (r, β sA) ∈ F.domain := (F.interval (β sA)).out (F.zero_mem _) hsA.2 hr
          have hvel : curveVelocity (I := I₀) piece.curve r = X (Φ r (β sA)) := hgen_F r (β sA) hd
          rw [hvel]; exact hX_fut (Φ r (β sA))⟩⟩
  have hψ_le : ψ sA ≤ 0 := hψ_le0 sA
  rcases hψ_le.eq_or_lt with hzero | hlt
  · have hγp : u.1 ∈ T.chronologicalPast A := by simpa [β, hzero, hγ0] using hβ_past
    exact (disjoint_chronologicalFuture_past hA).le_bot ⟨hp, hγp⟩
  · exact hnone (ψ sA) hsA.1 hlt hβ_past

/-- Time-reversed dual: every future-inextendible future-causal geodesic
starting in `I⁻(A)` enters `I⁺(A)`. -/
theorem isFutureInextendible_geodesic_enters_future [SigmaCompactSpace M]
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (met : G.toPseudoRiemannianMetric.Compatible D)
    (strong : T.StronglyCausal)
    {A : Set M} (hA : CauchySplitting.Achronal T A) (hC : T.IsCauchyOn A univ)
    (u : TangentBundle I₀ M)
    (hp : u.1 ∈ T.chronologicalPast A)
    (hu : G.FutureCausalAt (T.field u.1) u.2) (hnz : u.2 ≠ 0) :
    ∃ t ∈ GeodesicFlow.geodesicTimeDomain D hreg u,
      0 < t ∧ GeodesicFlow.maximalGeodesic D hreg u t ∈ T.chronologicalFuture A := by
  let u' : TangentBundle I₀ M := TotalSpace.mk' E u.1 (-u.2)
  have hu' : G.FutureCausalAt ((reverseTime T).field u'.1) u'.2 :=
    ⟨by simpa [u', map_neg, neg_apply, neg_neg] using hu.1,
     by simpa [u', reverseTime, map_neg] using hu.2⟩
  have hnz' : u'.2 ≠ 0 := neg_ne_zero.2 hnz
  have hp' : u'.1 ∈ (reverseTime T).chronologicalFuture A := by
    rwa [reverseTime_chronologicalFuture]
  obtain ⟨t, ht, ht_neg, hmem⟩ := isPastInextendible_geodesic_enters_past (reverseTime T)
    D hreg met (reverseTime_stronglyCausal T strong)
    (reverseTime_achronal T hA) (reverseTime_isCauchyOn T hC) u' hp' hu' hnz'
  rw [reverseTime_chronologicalPast] at hmem
  have hsc : GeodesicFlow.scaleVector (-1) u = u' :=
    TotalSpace.ext rfl (heq_of_eq (by dsimp [GeodesicFlow.scaleVector, u']; exact neg_one_smul ℝ u.2))
  have ht_pos : -t ∈ GeodesicFlow.geodesicTimeDomain D hreg u := by
    have h := (GeodesicFlow.rescale_domain D hreg (-1) u t).1
    rw [hsc] at h; simpa using h.1 ht
  have heq : GeodesicFlow.maximalGeodesic D hreg u (-t) = GeodesicFlow.maximalGeodesic D hreg u' t := by
    have h := GeodesicFlow.maximalGeodesic_rescale D hreg (-1) u (t := t) (by simpa using ht_pos)
    rw [hsc] at h; simpa using h.symm
  exact ⟨-t, ht_pos, by linarith, heq.symm ▸ hmem⟩

/-- `J⁺(A)` and `I⁻(A)` are disjoint for an achronal Cauchy hypersurface `A`. -/
theorem disjoint_causalFuture_chronologicalPast [SigmaCompactSpace M]
    (strong : T.StronglyCausal) {A : Set M}
    (hA : CauchySplitting.Achronal T A) (hC : T.IsCauchyOn A univ) :
    Disjoint (T.causalFuture A) (T.chronologicalPast A) := by
  rw [Set.disjoint_left]
  intro x hxF hxP
  rw [causalFuture_eq_union_chronologicalFuture strong hA hC] at hxF
  rcases hxF with hxA | hxF'
  · exact Set.disjoint_left.1 (disjoint_self_chronologicalPast hA) hxA hxP
  · exact Set.disjoint_left.1 (disjoint_chronologicalFuture_past hA) hxF' hxP

/-- `J⁻(A)` and `I⁺(A)` are disjoint for an achronal Cauchy hypersurface `A`. -/
theorem disjoint_causalPast_chronologicalFuture [SigmaCompactSpace M]
    (strong : T.StronglyCausal) {A : Set M}
    (hA : CauchySplitting.Achronal T A) (hC : T.IsCauchyOn A univ) :
    Disjoint (T.causalPast A) (T.chronologicalFuture A) := by
  rw [← reverseTime_causalFuture, ← reverseTime_chronologicalPast]
  exact disjoint_causalFuture_chronologicalPast (reverseTime T)
    (reverseTime_stronglyCausal T strong) (reverseTime_achronal T hA) (reverseTime_isCauchyOn T hC)

/-- Compactness of `J⁻(p) ∩ J⁺(A)` in a globally hyperbolic spacetime with
achronal Cauchy hypersurface `A` (O'Neill Ch. 14 Lemma 40; Ringström Ch. 14). -/
theorem isCompact_causalPast_inter_cauchyFuture [SigmaCompactSpace M]
    (strong : T.StronglyCausal)
    (compact : ∀ p q : M, IsCompact (T.causalDiamond p q))
    {A : Set M} (hA : CauchySplitting.Achronal T A) (hC : T.IsCauchyOn A univ) (p : M) :
    IsCompact (T.causalPast {p} ∩ T.causalFuture A) := by
  by_cases hpP : p ∈ T.chronologicalPast A
  · have hemp : T.causalPast {p} ∩ T.causalFuture A = ∅ := by
      ext x; constructor
      · rintro ⟨⟨_, rfl, hxp⟩, hxF⟩
        obtain ⟨a, ha, hpa⟩ := hpP
        exact (Set.disjoint_left.1 (disjoint_causalFuture_chronologicalPast T strong hA hC)
          hxF ⟨a, ha, hxp.trans_chronological hpa⟩).elim
      · exact False.elim
    rw [hemp]; exact isCompact_empty
  have hcl : IsClosed (T.causalPast {p} ∩ T.causalFuture A) := by
    have h1 : IsClosed (T.causalPast {p}) := by
      have heq : T.causalPast {p} = (fun x : M => (x, p)) ⁻¹' {z : M × M | T.Causal z.1 z.2} := by
        ext x; simp [TimeOrientation.causalPast]
      rw [heq]
      exact (GeodesicExponential.globallyHyperbolic_causal_simplicity strong compact).2.preimage
        (continuous_id.prodMk continuous_const)
    exact h1.inter (isClosed_causalFuture_of_cauchy strong hA hC)
  obtain ⟨D, met, tor⟩ := AtlasConnection.existsCompatibleTorsionFree G.toPseudoRiemannianMetric
  have hreg := G.toPseudoRiemannianMetric.compatible_torsionFree_smooth D met tor
  -- Pick p⁺ ∈ I⁺(p), hence p⁺ ∈ I⁺(A)
  let up : TangentBundle I₀ M := TotalSpace.mk' E p (T.field p)
  obtain ⟨εp, hεp, hballp⟩ := Metric.isOpen_iff.1 (GeodesicFlow.geodesicTimeDomain_open D hreg up)
    0 (GeodesicFlow.geodesicTimeDomain_zero D hreg up)
  let tpos : ℝ := εp / 2
  have htpos_mem : tpos ∈ GeodesicFlow.geodesicTimeDomain D hreg up := hballp (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hεp)]; linarith)
  let pPlus : M := GeodesicFlow.maximalGeodesic D hreg up tpos
  have hp_lt : T.Chronological p pPlus := by
    have hft := GeodesicFlow.geodesic_future_timelike D hreg T met up ⟨T.timelike p, T.timelike p⟩
    have h0J := GeodesicFlow.geodesicTimeDomain_zero D hreg up
    let piece : SmoothCurvePiece I₀ p pPlus :=
      { start := 0, finish := tpos, ordered := half_pos hεp
        curve := GeodesicFlow.maximalGeodesic D hreg up
        start_eq := congrArg TotalSpace.proj (GeodesicFlow.maximalGeodesic_initial D hreg up)
        finish_eq := rfl
        smooth := fun s hs => hft.1.contMDiffAt
          ((GeodesicFlow.geodesicTimeDomain_open D hreg up).mem_nhds
            ((GeodesicFlow.geodesicTimeDomain_interval D hreg up).out h0J htpos_mem hs)) }
    exact TimeOrientation.TimelikePiece.chronological ⟨piece,
      fun s hs => (piece.smooth s hs).contMDiffWithinAt,
      fun s hs => hft.2 s ((GeodesicFlow.geodesicTimeDomain_interval D hreg up).out h0J htpos_mem hs)⟩
  have hpPlus_F : pPlus ∈ T.chronologicalFuture A := by
    rcases mem_or_chronological_of_cauchy strong hC p with hpA | hpF | hpP'
    · exact ⟨p, hpA, hp_lt⟩
    · obtain ⟨a, ha, hap⟩ := hpF; exact ⟨a, ha, hap.trans hp_lt⟩
    · exact (hpP hpP').elim
  -- Cover the compact unit future-causal sphere at pPlus in chart coordinates
  let c := chartAt E pPlus
  have hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas pPlus
  have hp_src : pPlus ∈ c.source := mem_chart_source E pPlus
  let liftV (w : E) : TangentBundle I₀ M := TotalSpace.mk' E pPlus (AtlasChart.field c w pPlus)
  have hlift_cont : Continuous liftV := by
    let triv := trivializationAt E (TangentSpace I₀) pPlus
    have hinv : Continuous (fun w : E => TotalSpace.mk' E pPlus (triv.symm pPlus w)) :=
      triv.continuousOn_symm.comp_continuous (continuous_const.prodMk continuous_id)
        fun w => triv.mem_target.2 (mem_baseSet_trivializationAt E (TangentSpace I₀) pPlus)
    exact hinv.congr fun w => by
      have h1 : AtlasChart.field c w pPlus = triv.symm pPlus w := by
        have hp_c := AtlasChart.push_field c hc w hp_src
        have hmem_b : pPlus ∈ triv.baseSet := mem_baseSet_trivializationAt E (TangentSpace I₀) pPlus
        have h2 := triv.apply_mk_symm hmem_b w
        have h3 : mvfderiv I₀ c pPlus (triv.symm pPlus w) = w := by
          have hsnd := congrArg Prod.snd h2
          dsimp only [triv, c] at hsnd ⊢
          rwa [tangent_trivializationAt_snd pPlus pPlus hp_src (triv.symm pPlus w)] at hsnd
        exact (AtlasChart.deriv_invertible c hc hp_src).injective (hp_c.trans h3.symm)
      exact TotalSpace.ext rfl (heq_of_eq h1.symm)
  let Splus : Set E := {w : E | G.FutureCausalAt (T.field pPlus) (AtlasChart.field c w pPlus) ∧ ‖w‖ = 1}
  have hSplus_cpt : IsCompact Splus := by
    refine (isCompact_sphere (0 : E) 1).of_isClosed_subset ?_ (fun w hw => by simpa [Metric.mem_sphere] using hw.2)
    let B := AtlasChart.metricInChart G.toPseudoRiemannianMetric c (c pPlus)
    let t0 : E := mvfderiv I₀ c pPlus (T.field pPlus)
    have hpair (w₁ w₂ : E) : G.form pPlus (AtlasChart.field c w₁ pPlus) (AtlasChart.field c w₂ pPlus) = B w₁ w₂ := by
      have h := (CausalRelations.metric_pair G c hc (c.map_source hp_src) w₁ w₂).symm
      rw [← AtlasChart.field_eq_inverse_derivative c hc (c.map_source hp_src) w₁,
          ← AtlasChart.field_eq_inverse_derivative c hc (c.map_source hp_src) w₂] at h
      have hinv := c.left_inv hp_src
      generalize c.symm (c pPlus) = q at hinv h
      subst hinv; exact h
    have hT_eq : AtlasChart.field c t0 pPlus = T.field pPlus :=
      (AtlasChart.deriv_invertible c hc hp_src).injective (AtlasChart.push_field c hc t0 hp_src)
    have heq : Splus = {w : E | B w w ≤ 0} ∩ {w : E | B t0 w ≤ 0} ∩ Metric.sphere (0 : E) 1 := by
      ext w; simp only [Splus, mem_inter_iff, mem_ofPred_eq, Metric.mem_sphere, dist_zero_right]
      constructor
      · rintro ⟨⟨h1, h2⟩, hn⟩
        refine ⟨⟨by rwa [← hpair w w], by rwa [← hpair t0 w, hT_eq]⟩, hn⟩
      · rintro ⟨⟨h1, h2⟩, hn⟩
        exact ⟨⟨by rwa [hpair w w], by rw [← hT_eq, hpair t0 w]; exact h2⟩, hn⟩
    rw [heq]
    refine ((isClosed_le ((B.continuous.comp continuous_id).clm_apply continuous_id) continuous_const).inter
      (isClosed_le (B t0).continuous continuous_const)).inter Metric.isClosed_sphere
  have hcover_ex : ∀ w ∈ Splus, ∃ (tw δw : ℝ), tw < 0 ∧ 0 < δw ∧
      (∀ z ∈ Metric.closedBall w δw,
        tw ∈ GeodesicFlow.geodesicTimeDomain D hreg (liftV z) ∧
        GeodesicFlow.maximalGeodesic D hreg (liftV z) tw ∈ T.chronologicalPast A) := by
    intro w hw
    have hnz_w : (liftV w).2 ≠ 0 := fun hz => by
      have h0 : mvfderiv I₀ c pPlus (AtlasChart.field c w pPlus) = 0 := by
        simpa [liftV, map_zero] using congrArg (mvfderiv I₀ c pPlus) hz
      have hpf : mvfderiv I₀ c pPlus (AtlasChart.field c w pPlus) = w :=
        AtlasChart.push_field c hc w hp_src
      rw [hpf] at h0
      have := hw.2; rw [h0, norm_zero] at this; norm_num at this
    obtain ⟨tw, htw_dom, htw_neg, htw_past⟩ :=
      isPastInextendible_geodesic_enters_past T D hreg met strong hA hC (liftV w) hpPlus_F hw.1 hnz_w
    let := GeodesicFlow.tangentProductCharts (E := E) (M := M)
    let := GeodesicFlow.tangentProductManifold (E := E) (M := M)
    let := GeodesicFlow.tangentProductT2 (E := E) (M := M)
    let Fg := GeodesicFlow.maximalGeodesicFlow D hreg
    have hopen : IsOpen {z : E | (tw, liftV z) ∈ Fg.domain ∧ (Fg.flow tw (liftV z)).1 ∈ T.chronologicalPast A} := by
      have hcont_pair : Continuous (fun z : E => (tw, liftV z)) := continuous_const.prodMk hlift_cont
      have h1 : IsOpen {z : E | (tw, liftV z) ∈ Fg.domain} := Fg.open_domain.preimage hcont_pair
      have hcont_flow : ContinuousOn (fun z : E => (Fg.flow tw (liftV z)).1) {z : E | (tw, liftV z) ∈ Fg.domain} :=
        (FiberBundle.continuous_proj E (TangentSpace I₀ : M → Type _)).comp_continuousOn (Fg.smooth.continuousOn.comp hcont_pair.continuousOn (fun _ hz => hz))
      exact hcont_flow.isOpen_inter_preimage h1 (T.isOpen_chronologicalPast A)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen w ⟨htw_dom, htw_past⟩
    exact ⟨tw, ε / 2, htw_neg, half_pos hε, fun z hz =>
      hball (Metric.closedBall_subset_ball (half_lt_self hε) hz)⟩
  choose tw δw htw_neg hδw_pos hball_w using fun w : Splus => hcover_ex w.1 w.2
  obtain ⟨F, hF_cov⟩ := hSplus_cpt.elim_finite_subcover
    (fun w : Splus => Metric.ball w.1 (δw w))
    (fun _ => Metric.isOpen_ball)
    (fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, Metric.mem_ball_self (hδw_pos ⟨z, hz⟩)⟩)
  let K_union : Set M := {pPlus} ∪ ⋃ w ∈ F,
    (fun q : ℝ × E => GeodesicFlow.maximalGeodesic D hreg (liftV q.2) q.1) ''
      (Icc (tw w) 0 ×ˢ Metric.closedBall w.1 (δw w))
  have hK_cpt : IsCompact K_union := by
    refine isCompact_singleton.union (F.isCompact_biUnion fun w _ => ?_)
    have hcont_map : ContinuousOn
        (fun q : ℝ × E => GeodesicFlow.maximalGeodesic D hreg (liftV q.2) q.1)
        (Icc (tw w) 0 ×ˢ Metric.closedBall w.1 (δw w)) := by
      let := GeodesicFlow.tangentProductCharts (E := E) (M := M)
      let := GeodesicFlow.tangentProductManifold (E := E) (M := M)
      let := GeodesicFlow.tangentProductT2 (E := E) (M := M)
      let Fg := GeodesicFlow.maximalGeodesicFlow D hreg
      have hmaps : MapsTo (fun q : ℝ × E => (q.1, liftV q.2))
          (Icc (tw w) 0 ×ˢ Metric.closedBall w.1 (δw w)) Fg.domain := fun q hq =>
        (GeodesicFlow.geodesicTimeDomain_interval D hreg (liftV q.2)).out
          (hball_w w q.2 hq.2).1 (GeodesicFlow.geodesicTimeDomain_zero D hreg (liftV q.2)) hq.1
      exact (FiberBundle.continuous_proj E (TangentSpace I₀ : M → Type _)).comp_continuousOn (Fg.smooth.continuousOn.comp
        (continuous_fst.prodMk (hlift_cont.comp continuous_snd)).continuousOn hmaps)
    exact (isCompact_Icc.prod (isCompact_closedBall w.1 (δw w))).image_of_continuousOn hcont_map
  refine hK_cpt.of_isClosed_subset hcl ?_
  rintro x ⟨⟨_, rfl, hxp⟩, hxF⟩
  by_cases heq : x = pPlus
  · exact Or.inl heq
  right
  have hx_le : T.Causal x pPlus := (hxp.trans_chronological hp_lt).causal
  obtain ⟨D', met', tor', cseg, hcseg, hgeod', _⟩ :=
    GeodesicExponential.avez_seifert strong hx_le heq (compact x pPlus)
  obtain ⟨a, b, ha, hb, hgeo_ab'⟩ := hgeod'
  have hgeo_ab : GeodesicExponential.IsGeodesicOn D cseg.curve (Ioo a b) :=
    ⟨hgeo_ab'.1, fun c' hc' t ht hsrc' => by
      have hd' := hgeo_ab'.2 c' hc' t ht hsrc'
      have hY_md := AtlasChart.field_mdifferentiable c' hc' (GeodesicExponential.chartVelocity c' cseg.curve t) hsrc'
      have heq_D := G.toPseudoRiemannianMetric.compatible_torsionFree_unique D' D met' met tor' tor
        (cseg.curve t) (AtlasChart.field c' (GeodesicExponential.chartVelocity c' cseg.curve t)) hY_md
        (AtlasChart.field c' (GeodesicExponential.chartVelocity c' cseg.curve t) (cseg.curve t))
      rwa [heq_D] at hd'⟩
  have hfin_mem : cseg.finish ∈ Ioo a b := ⟨cseg.ordered.trans' ha, hb⟩
  have hvel_fc := (hcseg cseg.finish ⟨cseg.ordered.le, le_rfl⟩)
  let vfin : TangentSpace I₀ pPlus := cseg.finish_eq ▸ curveVelocity (I := I₀) cseg.curve cseg.finish
  let w0 : E := mvfderiv I₀ c pPlus vfin
  have hw0_nz : w0 ≠ 0 := fun hz => by
    have h1 : vfin = 0 := (AtlasChart.deriv_invertible c hc hp_src).injective
      (show mvfderiv I₀ c pPlus vfin = mvfderiv I₀ c pPlus 0 by simpa [w0] using hz)
    have hgen : ∀ {q₁ q₂ : M} (hq : q₁ = q₂) (v : TangentSpace I₀ q₁), (hq ▸ v) = 0 → v = 0 := by
      rintro _ _ rfl _ h; exact h
    exact hvel_fc.2 (hgen cseg.finish_eq _ h1)
  have hwn_pos : 0 < ‖w0‖ := norm_pos_iff.2 hw0_nz
  let w : E := ‖w0‖⁻¹ • w0
  have hw_S : w ∈ Splus := by
    refine ⟨?_, by simp [w, norm_smul, inv_mul_cancel₀ hwn_pos.ne']⟩
    have hf_eq : AtlasChart.field c w pPlus = ‖w0‖⁻¹ • vfin := by
      apply (AtlasChart.deriv_invertible c hc hp_src).injective
      have hpf : mfderiv I₀ 𝓘(ℝ, E) c pPlus (AtlasChart.field c w pPlus) = w :=
        AtlasChart.push_field c hc w hp_src
      rw [hpf, map_smul]; rfl
    rw [hf_eq]
    have hfc_fin : G.FutureCausalAt (T.field pPlus) vfin := by
      have hgen : ∀ {q₁ q₂ : M} (hq : q₁ = q₂) (v : TangentSpace I₀ q₁),
          G.FutureCausalAt (T.field q₁) v → G.FutureCausalAt (T.field q₂) (hq ▸ v) := by
        rintro _ _ rfl _ h; exact h
      exact hgen cseg.finish_eq _ hvel_fc.1
    refine ⟨?_, ?_⟩
    · simp only [map_smul, smul_apply, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 hwn_pos).le
        (mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 hwn_pos).le hfc_fin.1)
    · simp only [map_smul, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 hwn_pos).le hfc_fin.2
  obtain ⟨w_ctr, hw_F, hw_ball⟩ := mem_iUnion₂.1 (hF_cov hw_S)
  have hw_cb : w ∈ Metric.closedBall w_ctr.1 (δw w_ctr) := Metric.ball_subset_closedBall hw_ball
  -- Reparametrize cseg linearly so η(0) = pPlus, η'(0) = liftV w, η(s) = x
  let α : ℝ := ‖w0‖⁻¹
  have hα_pos : 0 < α := inv_pos.2 hwn_pos
  let η (r : ℝ) : M := cseg.curve (cseg.finish + α * r)
  let Jη : Set ℝ := (fun r => cseg.finish + α * r) ⁻¹' Ioo a b
  have oJη : IsOpen Jη := isOpen_Ioo.preimage (continuous_const.add (continuous_const.mul continuous_id))
  have ordJη : Jη.OrdConnected := ⟨fun r₁ hr₁ r₂ hr₂ r hr =>
    ⟨by nlinarith [hr₁.1, hr.1], by nlinarith [hr₂.2, hr.2]⟩⟩
  have h0Jη : (0 : ℝ) ∈ Jη := by simpa [Jη] using hfin_mem
  have hη_geod : GeodesicExponential.IsGeodesicOn D η Jη := by
    refine ⟨hgeo_ab.1.comp (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff.contMDiffOn
      (fun _ hr => hr), fun c' hc' r hr hsr' => ?_⟩
    have hhd := hgeo_ab.2 c' hc' (cseg.finish + α * r) hr hsr'
    have haff_d : HasDerivAt (fun s : ℝ => cseg.finish + α * s) α r :=
      ((hasDerivAt_id r |>.const_mul α).const_add cseg.finish).congr_deriv (by ring)
    have hcomp := HasDerivAt.scomp r hhd haff_d
    have hscale := hcomp.const_smul α
    have hev_v : GeodesicExponential.chartVelocity c' η =ᶠ[𝓝 r]
        fun s => α • GeodesicExponential.chartVelocity c' cseg.curve (cseg.finish + α * s) :=
      Filter.mem_of_superset (oJη.mem_nhds hr) fun s hs => by
        have hsm_s := (hgeo_ab.1.contMDiffAt (isOpen_Ioo.mem_nhds hs)).mdifferentiableAt (by simp)
        have haff := ((hasDerivAt_id s |>.const_mul α).const_add cseg.finish).differentiableAt.mdifferentiableAt
        have hm := mfderiv_comp_apply s hsm_s haff ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) s)
        have hd1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u => cseg.finish + α * u) s ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) s) = α := by
          rw [mfderiv_eq_fderiv]; change fderiv ℝ (fun u => cseg.finish + α * u) s 1 = α
          rw [fderiv_apply_one_eq_deriv]
          simp
        have hm' : mfderiv 𝓘(ℝ, ℝ) I₀ (cseg.curve ∘ fun u => cseg.finish + α * u) s ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) s) =
            mfderiv 𝓘(ℝ, ℝ) I₀ cseg.curve (cseg.finish + α * s)
              (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u => cseg.finish + α * u) s ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) s)) := hm
        change mvfderiv I₀ c' (cseg.curve (cseg.finish + α * s))
          (mfderiv 𝓘(ℝ, ℝ) I₀ (cseg.curve ∘ fun u => cseg.finish + α * u) s ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) s)) = _
        rw [hm', hd1, show (α : ℝ) = α • (1 : ℝ) by simp, map_smul, map_smul]; simp only [GeodesicExponential.chartVelocity, smul_eq_mul, mul_one]; rfl
    have hvel_eq : GeodesicExponential.chartVelocity c' η r =
        α • GeodesicExponential.chartVelocity c' cseg.curve (cseg.finish + α * r) := hev_v.self_of_nhds
    have hsym_of (u : E) :
        mvfderiv I₀ c' (η r) (D (AtlasChart.field c' u) (η r) (AtlasChart.field c' u (η r))) =
          AtlasChart.connectionSymbol (Module.finBasis ℝ E) c' D (η r) u u := by
      have hY_md := AtlasChart.field_mdifferentiable c' hc' u hsr'
      have hproj := AtlasChart.projected_covariant_action_vec (Module.finBasis ℝ E) c' hc' D hsr'
        (AtlasChart.field c' u) hY_md (AtlasChart.field c' u (η r))
      have hcv_const : AtlasConnection.coordinateVelocity c' (AtlasChart.field c' u) =ᶠ[𝓝 (η r)] fun _ => u :=
        Filter.mem_of_superset (c'.open_source.mem_nhds hsr') fun q hq => AtlasChart.push_field c' hc' u hq
      have hmv_zero : mvfderiv I₀ (AtlasConnection.coordinateVelocity c' (AtlasChart.field c' u))
          (η r) (AtlasChart.field c' u (η r)) = 0 := by
        have : mvfderiv I₀ (AtlasConnection.coordinateVelocity c' (AtlasChart.field c' u)) (η r) = 0 := by
          change mfderiv I₀ I₀ _ (η r) = 0
          rw [hcv_const.mfderiv_eq]; exact mfderiv_const (c := u)
        rw [this]; rfl
      rw [hproj, hmv_zero, zero_add, hcv_const.self_of_nhds]
      exact congrArg (AtlasChart.connectionSymbol (Module.finBasis ℝ E) c' D (η r) u)
        (AtlasChart.push_field c' hc' u hsr')
    refine (hscale.congr_of_eventuallyEq hev_v).congr_deriv ?_
    rw [hsym_of, hsym_of, hvel_eq]
    simp only [map_smul, smul_apply, smul_neg]
  have hη_init : GeodesicFlow.tangentLift (E := E) η 0 = liftV w := by
    have hbase : η 0 = pPlus := by simpa [η] using cseg.finish_eq
    have hvel : curveVelocity (I := I₀) η 0 = α • curveVelocity (I := I₀) cseg.curve cseg.finish := by
      have hsm0 : ContMDiffAt 𝓘(ℝ, ℝ) I₀ ∞ cseg.curve cseg.finish := hgeo_ab.1.contMDiffAt (isOpen_Ioo.mem_nhds hfin_mem)
      have hd := ((hasDerivAt_id (0 : ℝ) |>.const_mul α).const_add cseg.finish).differentiableAt.mdifferentiableAt
      have h := mfderiv_comp_apply (0 : ℝ) (by simpa using hsm0.mdifferentiableAt (by simp)) hd ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))
      have hd1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s => cseg.finish + α * s) (0 : ℝ) ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) = α := by
        rw [mfderiv_eq_fderiv]; change fderiv ℝ (fun s => cseg.finish + α * s) 0 1 = α
        rw [fderiv_apply_one_eq_deriv]
        simp
      change mfderiv 𝓘(ℝ, ℝ) I₀ (cseg.curve ∘ fun s => cseg.finish + α * s) (0 : ℝ) ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) = _
      have h' : mfderiv 𝓘(ℝ, ℝ) I₀ (cseg.curve ∘ fun s => cseg.finish + α * s) (0 : ℝ) ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) =
          mfderiv 𝓘(ℝ, ℝ) I₀ cseg.curve (cseg.finish + α * 0)
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s => cseg.finish + α * s) (0 : ℝ) ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))) := h
      rw [h', hd1]
      change mfderiv 𝓘(ℝ, ℝ) I₀ cseg.curve (cseg.finish + α * 0) ((α : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (cseg.finish + α * 0)) =
        α • curveVelocity (I := I₀) cseg.curve cseg.finish
      generalize hs' : cseg.finish + α * 0 = s₁
      have hs_eq : s₁ = cseg.finish := by rw [← hs']; ring
      subst hs_eq
      rw [show (α : ℝ) = α • (1 : ℝ) by simp, map_smul]; simp only [curveVelocity, smul_eq_mul, mul_one]
    refine TotalSpace.ext hbase ?_
    have hgen_heq : ∀ {p₁ p₂ : M} (hp : p₁ = p₂) (v₁ : TangentSpace I₀ p₁) (v₂ : TangentSpace I₀ p₂),
        (hp ▸ v₁) = v₂ → HEq v₁ v₂ := by rintro _ _ rfl _ _ h; exact heq_of_eq h
    refine hgen_heq hbase _ _ ?_
    have hf_eq : AtlasChart.field c w pPlus = α • vfin := by
      apply (AtlasChart.deriv_invertible c hc hp_src).injective
      have hpf : mfderiv I₀ 𝓘(ℝ, E) c pPlus (AtlasChart.field c w pPlus) = w :=
        AtlasChart.push_field c hc w hp_src
      rw [hpf, map_smul]; rfl
    change hbase ▸ curveVelocity (I := I₀) η 0 = AtlasChart.field c w pPlus
    have hgen_t : ∀ (s₁ : ℝ) (hs₁ : s₁ = cseg.finish) (h1 : cseg.curve s₁ = pPlus),
        (h1 ▸ (mfderiv 𝓘(ℝ, ℝ) I₀ cseg.curve s₁ ((α : ℝ) : TangentSpace 𝓘(ℝ, ℝ) s₁))) =
          α • (cseg.finish_eq ▸ curveVelocity (I := I₀) cseg.curve cseg.finish) := by
      rintro _ rfl h1
      have hsm_eq : ((α : ℝ) : TangentSpace 𝓘(ℝ, ℝ) cseg.finish) = α • ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) cseg.finish) := by
        change α = α * 1; ring
      conv_lhs => rw [hsm_eq]
      rw [map_smul]
      have htrans : ∀ {q : M} (hq : q = pPlus) (w : TangentSpace I₀ q), hq ▸ (α • w) = α • (hq ▸ w) := by
        rintro _ rfl _; rfl
      exact htrans h1 (mfderiv 𝓘(ℝ, ℝ) I₀ cseg.curve cseg.finish ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) cseg.finish))
    have h0_eq : mfderiv 𝓘(ℝ, ℝ) I₀ η (0 : ℝ) ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) =
        mfderiv 𝓘(ℝ, ℝ) I₀ cseg.curve (cseg.finish + α * (0 : ℝ)) ((α : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (cseg.finish + α * (0 : ℝ))) := by
      have hsm0 : ContMDiffAt 𝓘(ℝ, ℝ) I₀ ∞ cseg.curve cseg.finish := hgeo_ab.1.contMDiffAt (isOpen_Ioo.mem_nhds hfin_mem)
      have hd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => cseg.finish + α * s) (0 : ℝ) :=
        (((hasDerivAt_id (0 : ℝ)).const_mul α).const_add cseg.finish).differentiableAt.mdifferentiableAt
      have h := mfderiv_comp_apply (0 : ℝ)
        (show MDifferentiableAt 𝓘(ℝ, ℝ) I₀ cseg.curve (cseg.finish + α * (0 : ℝ)) by
          rw [mul_zero, add_zero]; exact hsm0.mdifferentiableAt (by simp))
        hd ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))
      have hd1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => cseg.finish + α * s) (0 : ℝ) ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) = α := by
        rw [mfderiv_eq_fderiv]; change fderiv ℝ (fun s : ℝ => cseg.finish + α * s) 0 1 = α
        rw [fderiv_apply_one_eq_deriv]; simp
      exact h.trans (by rw [hd1])
    have hgoal_eq : hbase ▸ mfderiv 𝓘(ℝ, ℝ) I₀ η (0 : ℝ) ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) =
        AtlasChart.field c w pPlus := by
      rw [h0_eq, hgen_t (cseg.finish + α * (0 : ℝ)) (by ring) hbase, ← hf_eq]
    exact hgoal_eq
  have hmax := GeodesicFlow.maximalGeodesic_maximal D hreg (liftV w) oJη ordJη h0Jη hη_geod hη_init
  let sx : ℝ := -‖w0‖ * (cseg.finish - cseg.start)
  have hsx_neg : sx < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos hwn_pos) (sub_pos.2 cseg.ordered)
  have hsx_Jη : sx ∈ Jη := by
    have : cseg.finish + α * sx = cseg.start := by dsimp [α, sx]; field_simp; ring
    change cseg.finish + α * sx ∈ Ioo a b; rw [this]; exact ⟨ha, cseg.ordered.trans hb⟩
  have hsx_dom : sx ∈ GeodesicFlow.geodesicTimeDomain D hreg (liftV w) := hmax.1 hsx_Jη
  have hsx_val : GeodesicFlow.maximalGeodesic D hreg (liftV w) sx = x := by
    rw [hmax.2 hsx_Jη]
    change cseg.curve (cseg.finish + α * sx) = x
    have : cseg.finish + α * sx = cseg.start := by dsimp [α, sx]; field_simp; ring
    rw [this, cseg.start_eq]
  have hsx_ge : tw w_ctr ≤ sx := by
    by_contra hlt; push Not at hlt
    have htw_d := (hball_w w_ctr w hw_cb).1
    have htw_p := (hball_w w_ctr w hw_cb).2
    have hnz_w : (liftV w).2 ≠ 0 := fun hz => by
      have h0 : mvfderiv I₀ c pPlus (AtlasChart.field c w pPlus) = 0 := by
        simpa [liftV, map_zero] using congrArg (mvfderiv I₀ c pPlus) hz
      have hpf : mvfderiv I₀ c pPlus (AtlasChart.field c w pPlus) = w :=
        AtlasChart.push_field c hc w hp_src
      rw [hpf] at h0
      have := hw_S.2; rw [h0, norm_zero] at this; norm_num at this
    have hcau := GeodesicFlow.geodesic_causal_between D hreg T met (liftV w) hw_S.1 hnz_w hsx_dom htw_d hlt.le
    rw [hsx_val] at hcau
    obtain ⟨a', ha', hpa'⟩ := htw_p
    exact Set.disjoint_left.1 (disjoint_causalFuture_chronologicalPast T strong hA hC)
      hxF ⟨a', ha', hcau.trans_chronological hpa'⟩
  exact mem_iUnion₂.2 ⟨w_ctr, hw_F, ⟨(sx, w), ⟨⟨hsx_ge, hsx_neg.le⟩, hw_cb⟩, hsx_val⟩⟩

/-- Time-reversed dual: `J⁺(p) ∩ J⁻(A)` is compact. -/
theorem isCompact_causalFuture_inter_cauchyPast [SigmaCompactSpace M]
    (strong : T.StronglyCausal)
    (compact : ∀ p q : M, IsCompact (T.causalDiamond p q))
    {A : Set M} (hA : CauchySplitting.Achronal T A) (hC : T.IsCauchyOn A univ) (p : M) :
    IsCompact (T.causalFuture {p} ∩ T.causalPast A) := by
  have h := isCompact_causalPast_inter_cauchyFuture (reverseTime T)
    (reverseTime_stronglyCausal T strong)
    (fun x y => by rw [reverseTime_causalDiamond]; exact compact y x)
    (reverseTime_achronal T hA) (reverseTime_isCauchyOn T hC) p
  rwa [reverseTime_causalPast, reverseTime_causalFuture] at h

/-- Compactness of `J⁻(p) ∩ A`. -/
theorem isCompact_causalPast_inter_cauchy [SigmaCompactSpace M]
    (strong : T.StronglyCausal)
    (compact : ∀ p q : M, IsCompact (T.causalDiamond p q))
    {A : Set M} (hA : CauchySplitting.Achronal T A) (hC : T.IsCauchyOn A univ) (p : M) :
    IsCompact (T.causalPast {p} ∩ A) := by
  have heq : T.causalPast {p} ∩ A = (T.causalPast {p} ∩ T.causalFuture A) ∩ A := by
    ext x; constructor
    · rintro ⟨hx1, hx2⟩; exact ⟨⟨hx1, ⟨x, hx2, Relation.ReflTransGen.refl⟩⟩, hx2⟩
    · rintro ⟨⟨hx1, _⟩, hx2⟩; exact ⟨hx1, hx2⟩
  rw [heq]
  exact (isCompact_causalPast_inter_cauchyFuture T strong compact hA hC p).inter_right
    (isClosed_of_achronal_cauchy strong hA hC)

/-- Compactness of `J⁺(p) ∩ A`. -/
theorem isCompact_causalFuture_inter_cauchy [SigmaCompactSpace M]
    (strong : T.StronglyCausal)
    (compact : ∀ p q : M, IsCompact (T.causalDiamond p q))
    {A : Set M} (hA : CauchySplitting.Achronal T A) (hC : T.IsCauchyOn A univ) (p : M) :
    IsCompact (T.causalFuture {p} ∩ A) := by
  rw [← reverseTime_causalPast]
  exact isCompact_causalPast_inter_cauchy (reverseTime T)
    (reverseTime_stronglyCausal T strong)
    (fun x y => by rw [reverseTime_causalDiamond]; exact compact y x)
    (reverseTime_achronal T hA) (reverseTime_isCauchyOn T hC) p

end CausalCompact

/-! ### 4. Causal convexity, invariance, and uniqueness of Cauchy-fixing embeddings -/

section EmbeddingRigidity

universe uM₁ uM₂ uX uS uV
variable {X : Type uX} {S : Type uS}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [FiniteDimensional ℝ X]
  [TopologicalSpace S] [ChartedSpace X S] [IsManifold 𝓘(ℝ, X) ∞ S]
  {a : VacuumInitialData X S}
  {V : Type uV} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V] [FiniteDimensional ℝ V]

private theorem cauchy_image_eq_range
    {D₁ : GHDevelopment.{uM₁, uX, uS, uV} a V} {D₂ : GHDevelopment.{uM₂, uX, uS, uV} a V}
    {ι : D₁.M → D₂.M} (hι : IsCauchyFixingEmbedding D₁ D₂ ι) :
    ι '' range D₁.marking.map = range D₂.marking.map := by
  ext y; constructor
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩; exact ⟨s, (hι.fixes_marking s).symm⟩
  · rintro ⟨s, rfl⟩; exact ⟨D₁.marking.map s, mem_range_self s, hι.fixes_marking s⟩

private theorem localIsometry_symm {E M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    {G : LorentzianMetric 𝓘(ℝ, E) M} {H : LorentzianMetric 𝓘(ℝ, E) N}
    {e : OpenPartialHomeomorph M N} (iso : G.IsLocalIsometry H e) :
    H.IsLocalIsometry G e.symm := by
  refine ⟨iso.2.1, iso.1, fun y hy v w => ?_⟩
  have h1 := iso.2.2 (e.symm y) (e.map_target hy)
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y w)
  have hcast : ∀ {z : N} (hz : z = y) (u : TangentSpace 𝓘(ℝ, E) y),
      tangentSpaceCast 𝓘(ℝ, E) y z u = hz.symm ▸ u := by rintro _ rfl _; rfl
  have hcomp_id (u : TangentSpace 𝓘(ℝ, E) y) :
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (e.symm y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y u) = (e.right_inv hy).symm ▸ u := by
    have hcomp := mfderiv_comp_apply y
      (iso.1.contMDiffAt (e.open_source.mem_nhds (e.map_target hy)) |>.mdifferentiableAt (by simp))
      (iso.2.1.contMDiffAt (e.open_target.mem_nhds hy) |>.mdifferentiableAt (by simp)) u
    have hev : (e ∘ e.symm : N → N) =ᶠ[𝓝 y] id :=
      Filter.mem_of_superset (e.open_target.mem_nhds hy) fun z hz => e.right_inv hz
    rw [← hcomp, hev.mfderiv_eq]; simp [mfderiv_id, hcast (e.right_inv hy)]
  have hgen : ∀ {z : N} (hz : z = y) (a b : TangentSpace 𝓘(ℝ, E) y),
      H.form z (hz.symm ▸ a) (hz.symm ▸ b) = H.form y a b := by rintro _ rfl _ _; rfl
  rw [hcomp_id v, hcomp_id w, hgen (e.right_inv hy)] at h1
  exact h1.symm

private theorem timelikePiece_causal {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {G : LorentzianMetric 𝓘(ℝ, E) M} {T : TimeOrientation G}
    {p q : M} (h : T.TimelikePiece p q) : T.Causal p q := by
  obtain ⟨c, hc⟩ := h
  exact Relation.ReflTransGen.single ⟨c, fun t ht =>
    ⟨⟨(hc.2 t ht).1.le, (hc.2 t ht).2.le⟩,
      fun hz => by have := (hc.2 t ht).1; rw [hz, map_zero] at this; exact lt_irrefl 0 this⟩⟩

private theorem inverse_tangent_apply {E M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    {G : LorentzianMetric 𝓘(ℝ, E) M} {H : LorentzianMetric 𝓘(ℝ, E) N}
    {e : OpenPartialHomeomorph M N} (iso : G.IsLocalIsometry H e)
    {y : N} (hy : y ∈ e.target) (w : TangentSpace 𝓘(ℝ, E) y) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (e.symm y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y w) = w := by
  have hd : e.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) :=
    ⟨iso.1.mdifferentiableOn (by simp), iso.2.1.mdifferentiableOn (by simp)⟩
  exact (hd.symm.mfderiv hy).left_inv w

private theorem forward_inverse_tangent_apply {E M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    {G : LorentzianMetric 𝓘(ℝ, E) M} {H : LorentzianMetric 𝓘(ℝ, E) N}
    {e : OpenPartialHomeomorph M N} (iso : G.IsLocalIsometry H e)
    {x : M} (hx : x ∈ e.source) (v : TangentSpace 𝓘(ℝ, E) x) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x v) = v := by
  have hd : e.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) :=
    ⟨iso.1.mdifferentiableOn (by simp), iso.2.1.mdifferentiableOn (by simp)⟩
  exact (hd.mfderiv hx).left_inv v

private theorem image_chronological_imp
    {D₁ : GHDevelopment.{uM₁, uX, uS, uV} a V} {D₂ : GHDevelopment.{uM₂, uX, uS, uV} a V}
    {ι : D₁.M → D₂.M} (hι : IsCauchyFixingEmbedding D₁ D₂ ι)
    {p q : D₁.M} (h : D₁.orient.Chronological p q) :
    D₂.orient.Chronological (ι p) (ι q) := by
  let e := hι.openEmbedding.toOpenPartialHomeomorph ι
  have hpiece {x y : D₁.M} (hp : D₁.orient.TimelikePiece x y) : D₂.orient.TimelikePiece (ι x) (ι y) := by
    obtain ⟨c, hc⟩ := hp
    let c' : SmoothCurvePiece 𝓘(ℝ, V) (ι x) (ι y) :=
      { start := c.start, finish := c.finish, ordered := c.ordered
        curve := ι ∘ c.curve, start_eq := congrArg ι c.start_eq, finish_eq := congrArg ι c.finish_eq
        smooth := fun t ht => (hι.isometry.1.contMDiffAt (e.open_source.mem_nhds (mem_univ (c.curve t)))).comp t (c.smooth t ht) }
    refine ⟨c', fun t ht => (c'.smooth t ht).contMDiffWithinAt, fun t ht => ?_⟩
    have hd_ι := (hι.isometry.1.contMDiffAt (e.open_source.mem_nhds (mem_univ (c.curve t)))).mdifferentiableAt (by simp)
    have hd_c := (c.smooth t ht).mdifferentiableAt (by simp)
    have hch : curveVelocity (I := 𝓘(ℝ, V)) (ι ∘ c.curve) t =
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e (c.curve t) (curveVelocity (I := 𝓘(ℝ, V)) c.curve t) :=
      mfderiv_comp_apply t hd_ι hd_c ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) t)
    rw [hch]
    have hnorm : D₂.metric.form (e (c.curve t))
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e (c.curve t) (curveVelocity (I := 𝓘(ℝ, V)) c.curve t))
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e (c.curve t) (curveVelocity (I := 𝓘(ℝ, V)) c.curve t)) < 0 := by
      rw [hι.isometry.2.2 (c.curve t) (mem_univ _)]; exact (hc.2 t ht).1
    have hfut : D₂.metric.form (e (c.curve t)) (D₂.orient.field (e (c.curve t)))
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e (c.curve t) (curveVelocity (I := 𝓘(ℝ, V)) c.curve t)) < 0 := by
      have hy : e (c.curve t) ∈ e.target := e.map_source (mem_univ _)
      have hinv_pres := hι.preserves_orient.inverse hι.isometry
      have hS_pair : D₁.metric.form (c.curve t) (D₁.orient.field (c.curve t))
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e.symm (e (c.curve t)) (D₂.orient.field (e (c.curve t)))) < 0 := by
        have h := hinv_pres (e (c.curve t)) hy
        have hl := e.left_inv (mem_univ (c.curve t))
        generalize e.symm (e (c.curve t)) = q at hl h ⊢; subst hl; exact h
      have hinv_eq : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e (c.curve t)
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e.symm (e (c.curve t)) (D₂.orient.field (e (c.curve t)))) =
          D₂.orient.field (e (c.curve t)) := by
        have h := inverse_tangent_apply hι.isometry hy (D₂.orient.field (e (c.curve t)))
        have hl := e.left_inv (mem_univ (c.curve t))
        generalize e.symm (e (c.curve t)) = q at hl h ⊢; subst hl; exact h
      have hS_norm : D₁.metric.form (c.curve t)
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e.symm (e (c.curve t)) (D₂.orient.field (e (c.curve t))))
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e.symm (e (c.curve t)) (D₂.orient.field (e (c.curve t)))) < 0 := by
        have hmet := hι.isometry.2.2 (c.curve t) (mem_univ _)
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e.symm (e (c.curve t)) (D₂.orient.field (e (c.curve t))))
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e.symm (e (c.curve t)) (D₂.orient.field (e (c.curve t))))
        rw [hinv_eq] at hmet; rw [← hmet]; exact D₂.orient.timelike _
      have hmet := hι.isometry.2.2 (c.curve t) (mem_univ _)
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e.symm (e (c.curve t)) (D₂.orient.field (e (c.curve t))))
        (curveVelocity (I := 𝓘(ℝ, V)) c.curve t)
      rw [hinv_eq] at hmet; rw [hmet]
      exact D₁.metric.pair_neg_of_future (D₁.orient.timelike (c.curve t)) hS_norm hS_pair
        ⟨(hc.2 t ht).1.le, (hc.2 t ht).2.le⟩ (by
          intro hz; have := (hc.2 t ht).1; rw [hz, map_zero] at this; exact lt_irrefl 0 this)
    exact ⟨hnorm, hfut⟩
  induction h with
  | single hp => exact Relation.TransGen.single (hpiece hp)
  | tail _ hp ih => exact Relation.TransGen.tail ih (hpiece hp)

private theorem localIsometry_preserves_futureCausal {E M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    {G : LorentzianMetric 𝓘(ℝ, E) M} {H : LorentzianMetric 𝓘(ℝ, E) N}
    {T : TimeOrientation G} {S : TimeOrientation H}
    {e : OpenPartialHomeomorph M N} (iso : G.IsLocalIsometry H e)
    (hpres : T.Preserves S e) {x : M} (hx : x ∈ e.source)
    {v : TangentSpace 𝓘(ℝ, E) x} (hv : G.FutureCausalAt (T.field x) v) :
    H.FutureCausalAt (S.field (e x)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x v) := by
  have hnorm : H.form (e x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x v)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x v) ≤ 0 := by
    rw [iso.2.2 x hx v v]; exact hv.1
  have hinv_pres := hpres.inverse iso
  have hy : e x ∈ e.target := e.map_source hx
  have hS_pair : G.form x (T.field x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e x) (S.field (e x))) < 0 := by
    have h := hinv_pres (e x) hy
    have hl := e.left_inv hx
    generalize e.symm (e x) = q at hl h ⊢; subst hl; exact h
  have hinv_eq : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e x) (S.field (e x))) = S.field (e x) := by
    have h := inverse_tangent_apply iso hy (S.field (e x))
    have hl := e.left_inv hx
    generalize e.symm (e x) = q at hl h ⊢; subst hl; exact h
  have hS_norm : G.form x (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e x) (S.field (e x)))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e x) (S.field (e x))) < 0 := by
    have hmet := iso.2.2 x hx
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e x) (S.field (e x)))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e x) (S.field (e x)))
    rw [hinv_eq] at hmet
    rw [← hmet]; exact S.timelike (e x)
  have hfut : H.form (e x) (S.field (e x)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x v) ≤ 0 := by
    have hmet := iso.2.2 x hx (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e x) (S.field (e x))) v
    rw [hinv_eq] at hmet
    rw [hmet]
    exact G.future_pair_nonpos (T.timelike x) ⟨hS_norm.le, hS_pair.le⟩ hv
  exact ⟨hnorm, hfut⟩

private theorem image_causal_imp
    {D₁ : GHDevelopment.{uM₁, uX, uS, uV} a V} {D₂ : GHDevelopment.{uM₂, uX, uS, uV} a V}
    {ι : D₁.M → D₂.M} (hι : IsCauchyFixingEmbedding D₁ D₂ ι)
    {p q : D₁.M} (h : D₁.orient.Causal p q) :
    D₂.orient.Causal (ι p) (ι q) := by
  let e := hι.openEmbedding.toOpenPartialHomeomorph ι
  have hpiece {x y : D₁.M} (hp : D₁.orient.CausalPiece x y) : D₂.orient.CausalPiece (ι x) (ι y) := by
    obtain ⟨c, hc⟩ := hp
    refine ⟨{ start := c.start, finish := c.finish, ordered := c.ordered
              curve := ι ∘ c.curve, start_eq := congrArg ι c.start_eq, finish_eq := congrArg ι c.finish_eq
              smooth := fun t ht => (hι.isometry.1.contMDiffAt (e.open_source.mem_nhds (mem_univ (c.curve t)))).comp t (c.smooth t ht) },
      fun t ht => ?_⟩
    have hd_ι := (hι.isometry.1.contMDiffAt (e.open_source.mem_nhds (mem_univ (c.curve t)))).mdifferentiableAt (by simp)
    have hd_c := (c.smooth t ht).mdifferentiableAt (by simp)
    have hch : curveVelocity (I := 𝓘(ℝ, V)) (ι ∘ c.curve) t =
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e (c.curve t) (curveVelocity (I := 𝓘(ℝ, V)) c.curve t) :=
      mfderiv_comp_apply t hd_ι hd_c (1 : ℝ)
    rw [hch]
    have hfc := hc t ht
    refine ⟨localIsometry_preserves_futureCausal hι.isometry hι.preserves_orient (mem_univ _) hfc.1, ?_⟩
    intro hz
    have hzero := congrArg (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e.symm (e (c.curve t))) hz
    rw [forward_inverse_tangent_apply hι.isometry (mem_univ _), map_zero] at hzero
    exact hfc.2 hzero
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hp ih => exact Relation.ReflTransGen.tail ih (hpiece hp)

/-- Smooth local isometries preserve intrinsic geodesics. -/
theorem localIsometry_preserves_geodesic {E M N : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]
    {G : LorentzianMetric 𝓘(ℝ, E) M} {H : LorentzianMetric 𝓘(ℝ, E) N}
    {e : OpenPartialHomeomorph M N} (iso : G.IsLocalIsometry H e)
    (DM : CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : M → Type _))
    (DN : CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : N → Type _))
    (hGM : G.toPseudoRiemannianMetric.Compatible DM) (htM : DM.torsion = 0)
    (hHN : H.toPseudoRiemannianMetric.Compatible DN) (htN : DN.torsion = 0)
    {γ : ℝ → M} {J : Set ℝ} (oJ : IsOpen J) (into : MapsTo γ J e.source)
    (hgeo : GeodesicExponential.IsGeodesicOn DM γ J) :
    GeodesicExponential.IsGeodesicOn DN (e ∘ γ) J := by
  have he_sm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (e : M → N) e.source := iso.1
  have hvel_sm : Jacobi.SmoothOn γ (curveVelocity (I := 𝓘(ℝ, E)) γ) J := fun t ht => by
    apply ContMDiffAt.contMDiffWithinAt
    unfold Jacobi.fieldLift
    have h := GeodesicFlow.tangentLift_smoothAt (hgeo.1.contMDiffAt (oJ.mem_nhds ht))
    rw [modelWithCornersSelf_prod] at h; exact h
  have hparM : IsParallelOn DM γ (curveVelocity (I := 𝓘(ℝ, E)) γ) J := by
    refine (isParallelOn_iff_chart DM oJ hgeo.1 hvel_sm).2 fun c hc t ht hsrc => ?_
    have h := hgeo.2 c hc t ht hsrc
    have heq_sym : -mvfderiv 𝓘(ℝ, E) c (γ t)
        (DM (AtlasChart.field c (GeodesicExponential.chartVelocity c γ t)) (γ t)
          (AtlasChart.field c (GeodesicExponential.chartVelocity c γ t) (γ t))) =
        -(AtlasChart.connectionSymbol (Module.finBasis ℝ E) c DM (γ t)
          (GeodesicExponential.chartField c γ (curveVelocity (I := 𝓘(ℝ, E)) γ) t)
          (GeodesicExponential.chartVelocity c γ t)) := by
      congr 1
      let b := Module.finBasis ℝ E
      let v := GeodesicExponential.chartVelocity c γ t
      have hdecomp : v = ∑ i, b.repr v i • b i := (b.sum_repr v).symm
      change mvfderiv 𝓘(ℝ, E) c (γ t)
        (DM (AtlasChart.field c v) (γ t) (AtlasChart.field c v (γ t))) = _
      have hfield_ev (p : M) (hp : p ∈ c.source) :
          AtlasChart.field c v p = ∑ i, b.repr v i • AtlasChart.field c (b i) p := by
        apply (AtlasChart.deriv_invertible c hc hp).injective
        rw [AtlasChart.push_field c hc v hp, map_sum]
        conv_lhs => rw [hdecomp]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul, AtlasChart.push_field c hc (b i) hp]
      have hmd (i : Fin (Module.finrank ℝ E)) := AtlasChart.field_mdifferentiable c hc (b i) hsrc
      have hdm : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
          (fun p => TotalSpace.mk' E p (AtlasChart.field c v p)) (γ t) :=
        AtlasChart.field_mdifferentiable c hc v hsrc
      have hterm_md (i : Fin (Module.finrank ℝ E)) :
          MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
            (fun p => TotalSpace.mk' E p (b.repr v i • AtlasChart.field c (b i) p)) (γ t) :=
        (mdifferentiableAt_const (c := b.repr v i)).smul_section (hmd i)
      have hsum_md_s : ∀ s : Finset (Fin (Module.finrank ℝ E)),
          MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
            (fun p => TotalSpace.mk' E p (∑ i ∈ s, b.repr v i • AtlasChart.field c (b i) p)) (γ t) := by
        intro s
        refine Finset.induction_on s ?_ ?_
        · exact mdifferentiableAt_zeroSection (𝕜 := ℝ) (IB := 𝓘(ℝ, E)) (F := E) (E := TangentSpace 𝓘(ℝ, E)) (x := γ t)
        · intro i s' hi ih
          simp only [Finset.sum_insert hi]
          exact mdifferentiableAt_add_section (hterm_md i) ih
      have h1 := DM.isCovariantDerivativeOn.congr_of_eventuallyEq hdm (hsum_md_s Finset.univ)
        Filter.univ_mem (Filter.mem_of_superset (c.open_source.mem_nhds hsrc) hfield_ev)
      have hlin : ∀ (s : Finset (Fin (Module.finrank ℝ E))),
          DM (fun p => ∑ i ∈ s, b.repr v i • AtlasChart.field c (b i) p) (γ t)
            (AtlasChart.field c v (γ t)) =
          ∑ i ∈ s, b.repr v i • DM (AtlasChart.field c (b i)) (γ t) (AtlasChart.field c v (γ t)) := by
        intro s
        refine Finset.induction_on s ?_ ?_
        · simp only [Finset.sum_empty]; rw [show (fun p : M => (0 : TangentSpace 𝓘(ℝ, E) p)) = 0 from rfl, DM.isCovariantDerivativeOnUniv.zero (mem_univ (γ t))]; rfl
        · intro i s' hi ih
          have hadd := DM.isCovariantDerivativeOnUniv.add (hterm_md i) (hsum_md_s s')
          have hsm := DM.isCovariantDerivativeOnUniv.smul_const (b.repr v i) (hmd i)
          simp only [Finset.sum_insert hi]
          change DM ((fun p => b.repr v i • AtlasChart.field c (b i) p) +
              (fun p => ∑ j ∈ s', b.repr v j • AtlasChart.field c (b j) p)) (γ t) (AtlasChart.field c v (γ t)) = _
          rw [congrArg (fun L => L (AtlasChart.field c v (γ t))) hadd, add_apply]
          change DM (b.repr v i • AtlasChart.field c (b i)) (γ t) (AtlasChart.field c v (γ t)) + _ = _
          rw [congrArg (fun L => L (AtlasChart.field c v (γ t))) hsm, smul_apply, ih]
      rw [h1, hlin Finset.univ, hfield_ev (γ t) hsrc]
      simp only [map_sum, map_smul, AtlasChart.connectionSymbol]
      conv_rhs =>
        rw [show GeodesicExponential.chartField c γ (curveVelocity (I := 𝓘(ℝ, E)) γ) t = v from rfl,
            show GeodesicExponential.chartVelocity c γ t = v from rfl, hdecomp]
      dsimp only [b]
      simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
        smul_apply, LinearMap.coe_toContinuousLinearMap',
        Module.Basis.constr_basis, Finset.smul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
        smul_comm _ _ _
    have h' := h
    rw [heq_sym] at h'
    exact h'
  have hparN := localIsometry_preserves_parallel iso DM DN hGM htM hHN htN oJ hgeo.1 into hparM
  have heγ_sm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (e ∘ γ) J := he_sm.comp hgeo.1 into
  have hvel_eq : ∀ t ∈ J, curveVelocity (I := 𝓘(ℝ, E)) (e ∘ γ) t =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (e : M → N) (γ t) (curveVelocity (I := 𝓘(ℝ, E)) γ t) := fun t ht =>
    mfderiv_comp_apply t
      ((he_sm.contMDiffAt (e.open_source.mem_nhds (into ht))).mdifferentiableAt (by simp))
      ((hgeo.1.contMDiffAt (oJ.mem_nhds ht)).mdifferentiableAt (by simp)) (1 : ℝ)
  have hparN' : IsParallelOn DN (e ∘ γ) (curveVelocity (I := 𝓘(ℝ, E)) (e ∘ γ)) J := by
    have hev_eq : Jacobi.fieldLift (e ∘ γ) (curveVelocity (I := 𝓘(ℝ, E)) (e ∘ γ)) =ᶠ[𝓝ˢ J]
        Jacobi.fieldLift (e ∘ γ) (fun t => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (e : M → N) (γ t) (curveVelocity (I := 𝓘(ℝ, E)) γ t)) := by
      filter_upwards [oJ.mem_nhdsSet.2 Subset.rfl] with t ht
      exact TotalSpace.ext rfl (heq_of_eq (hvel_eq t ht))
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · have htmp := (hparN.1.contMDiffAt (oJ.mem_nhds ht)).congr_of_eventuallyEq
        (hev_eq.filter_mono (nhds_le_nhdsSet ht))
      exact htmp.contMDiffWithinAt
    · have hrate := hparN.2 t ht
      let c := chartAt E ((e ∘ γ) t)
      have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ N := IsManifold.chart_mem_maximalAtlas _
      have hp : (e ∘ γ) t ∈ c.source := mem_chart_source E _
      have hsm_t := (heγ_sm.contMDiffAt (oJ.mem_nhds ht))
      have hV1 : Jacobi.SmoothAt (e ∘ γ) (curveVelocity (I := 𝓘(ℝ, E)) (e ∘ γ)) t := by
        unfold Jacobi.SmoothAt Jacobi.fieldLift
        have h := GeodesicFlow.tangentLift_smoothAt hsm_t; rw [modelWithCornersSelf_prod] at h; exact h
      have hV2 : Jacobi.SmoothAt (e ∘ γ)
          (fun s => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (e : M → N) (γ s) (curveVelocity (I := 𝓘(ℝ, E)) γ s)) t :=
        hparN.1.contMDiffAt (oJ.mem_nhds ht)
      have hcf_ev : GeodesicExponential.chartField c (e ∘ γ) (curveVelocity (I := 𝓘(ℝ, E)) (e ∘ γ)) =ᶠ[𝓝 t]
          GeodesicExponential.chartField c (e ∘ γ)
            (fun s => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (e : M → N) (γ s) (curveVelocity (I := 𝓘(ℝ, E)) γ s)) :=
        Filter.mem_of_superset (oJ.mem_nhds ht) fun s hs => by
          simp [GeodesicExponential.chartField, hvel_eq s hs]
      apply (AtlasChart.deriv_invertible c hc hp).injective
      rw [map_zero]
      change GeodesicExponential.chartField c (e ∘ γ) (Jacobi.alongRate DN (e ∘ γ) (curveVelocity (I := 𝓘(ℝ, E)) (e ∘ γ))) t = 0
      have h2 := Jacobi.alongRate_chart DN c hc hp hsm_t hV2
      rw [Jacobi.alongRate_chart DN c hc hp hsm_t hV1, hcf_ev.deriv_eq, hcf_ev.self_of_nhds, ← h2]
      have hr : Jacobi.alongRate DN (e ∘ γ) (fun s => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (e : M → N) (γ s) (curveVelocity (I := 𝓘(ℝ, E)) γ s)) t = 0 := hrate
      unfold GeodesicExponential.chartField
      exact (congrArg (mvfderiv 𝓘(ℝ, E) c ((e ∘ γ) t)) hr).trans (map_zero _)
  refine ⟨heγ_sm, fun c hc t ht hsrc => ?_⟩
  have hch := (isParallelOn_iff_chart DN oJ heγ_sm hparN'.1).1 hparN' c hc t ht hsrc
  have hcv := hch
  have hback : (AtlasChart.connectionSymbol (Module.finBasis ℝ E) c DN ((e ∘ γ) t)
      (GeodesicExponential.chartField c (e ∘ γ) (curveVelocity (I := 𝓘(ℝ, E)) (e ∘ γ)) t)
      (GeodesicExponential.chartVelocity c (e ∘ γ) t)) =
      mvfderiv 𝓘(ℝ, E) c ((e ∘ γ) t)
        (DN (AtlasChart.field c (GeodesicExponential.chartVelocity c (e ∘ γ) t)) ((e ∘ γ) t)
          (AtlasChart.field c (GeodesicExponential.chartVelocity c (e ∘ γ) t) ((e ∘ γ) t))) := by
    let b := Module.finBasis ℝ E
    let v := GeodesicExponential.chartVelocity c (e ∘ γ) t
    have hdecomp : v = ∑ i, b.repr v i • b i := (b.sum_repr v).symm
    have hmd (i : Fin (Module.finrank ℝ E)) := AtlasChart.field_mdifferentiable c hc (b i) hsrc
    have hdm := AtlasChart.field_mdifferentiable c hc v hsrc
    have hfield_ev (p : N) (hp : p ∈ c.source) :
        AtlasChart.field c v p = ∑ i, b.repr v i • AtlasChart.field c (b i) p := by
      apply (AtlasChart.deriv_invertible c hc hp).injective
      rw [AtlasChart.push_field c hc v hp, map_sum]
      conv_lhs => rw [hdecomp]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, AtlasChart.push_field c hc (b i) hp]
    have hterm_md (i : Fin (Module.finrank ℝ E)) :
        MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
          (fun p => TotalSpace.mk' E p (b.repr v i • AtlasChart.field c (b i) p)) ((e ∘ γ) t) :=
      (mdifferentiableAt_const (c := b.repr v i)).smul_section (hmd i)
    have hsum_md_s : ∀ s : Finset (Fin (Module.finrank ℝ E)),
        MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
          (fun p => TotalSpace.mk' E p (∑ i ∈ s, b.repr v i • AtlasChart.field c (b i) p)) ((e ∘ γ) t) := by
      intro s
      refine Finset.induction_on s ?_ ?_
      · exact mdifferentiableAt_zeroSection (𝕜 := ℝ) (IB := 𝓘(ℝ, E)) (F := E) (E := TangentSpace 𝓘(ℝ, E)) (x := (e ∘ γ) t)
      · intro i s' hi ih
        simp only [Finset.sum_insert hi]
        exact mdifferentiableAt_add_section (hterm_md i) ih
    have h1 := DN.isCovariantDerivativeOn.congr_of_eventuallyEq hdm (hsum_md_s Finset.univ)
      Filter.univ_mem (Filter.mem_of_superset (c.open_source.mem_nhds hsrc) hfield_ev)
    have hlin : ∀ (s : Finset (Fin (Module.finrank ℝ E))),
        DN (fun p => ∑ i ∈ s, b.repr v i • AtlasChart.field c (b i) p) ((e ∘ γ) t)
          (AtlasChart.field c v ((e ∘ γ) t)) =
        ∑ i ∈ s, b.repr v i • DN (AtlasChart.field c (b i)) ((e ∘ γ) t) (AtlasChart.field c v ((e ∘ γ) t)) := by
      intro s
      refine Finset.induction_on s ?_ ?_
      · simp only [Finset.sum_empty]; rw [show (fun p : N => (0 : TangentSpace 𝓘(ℝ, E) p)) = 0 from rfl, DN.isCovariantDerivativeOnUniv.zero (mem_univ ((e ∘ γ) t))]; rfl
      · intro i s' hi ih
        have hadd := DN.isCovariantDerivativeOnUniv.add (hterm_md i) (hsum_md_s s')
        have hsm := DN.isCovariantDerivativeOnUniv.smul_const (b.repr v i) (hmd i)
        simp only [Finset.sum_insert hi]
        change DN ((fun p => b.repr v i • AtlasChart.field c (b i) p) +
            (fun p => ∑ j ∈ s', b.repr v j • AtlasChart.field c (b j) p)) ((e ∘ γ) t) (AtlasChart.field c v ((e ∘ γ) t)) = _
        rw [congrArg (fun L => L (AtlasChart.field c v ((e ∘ γ) t))) hadd, add_apply]
        change DN (b.repr v i • AtlasChart.field c (b i)) ((e ∘ γ) t) (AtlasChart.field c v ((e ∘ γ) t)) + _ = _
        rw [congrArg (fun L => L (AtlasChart.field c v ((e ∘ γ) t))) hsm, smul_apply, ih]
    rw [h1, hlin Finset.univ, hfield_ev ((e ∘ γ) t) hsrc]
    simp only [map_sum, map_smul, AtlasChart.connectionSymbol]
    conv_lhs =>
      rw [show GeodesicExponential.chartField c (e ∘ γ) (curveVelocity (I := 𝓘(ℝ, E)) (e ∘ γ)) t = v from rfl,
          show GeodesicExponential.chartVelocity c (e ∘ γ) t = v from rfl, hdecomp]
    dsimp only [b]
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, LinearMap.coe_toContinuousLinearMap',
      Module.Basis.constr_basis, Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
      smul_comm _ _ _
  rw [hback] at hcv
  exact hcv

private theorem pull_mem_chronologicalFuture
    {D₁ : GHDevelopment.{uM₁, uX, uS, uV} a V} {D₂ : GHDevelopment.{uM₂, uX, uS, uV} a V}
    {ι : D₁.M → D₂.M} (hι : IsCauchyFixingEmbedding D₁ D₂ ι) {x : D₁.M}
    (h : ι x ∈ D₂.orient.chronologicalFuture (range D₂.marking.map)) :
    x ∈ D₁.orient.chronologicalFuture (range D₁.marking.map) := by
  let : LocallyCompactSpace D₁.M := ChartedSpace.locallyCompactSpace V D₁.M
  let : SigmaCompactSpace D₁.M := inferInstance
  have hA_eq := cauchy_image_eq_range hι
  rcases mem_or_chronological_of_cauchy D₁.stronglyCausal D₁.cauchy x with hA | hF | hP
  · exfalso; exact Set.disjoint_left.1 (disjoint_self_chronologicalFuture D₂.achronal)
      (hA_eq ▸ ⟨x, hA, rfl⟩) h
  · exact hF
  · exfalso
    obtain ⟨a₁, ha₁, hxa₁⟩ := hP
    exact Set.disjoint_left.1 (disjoint_chronologicalFuture_past D₂.achronal) h
      ⟨ι a₁, hA_eq ▸ ⟨a₁, ha₁, rfl⟩, image_chronological_imp hι hxa₁⟩

private theorem pull_mem_chronologicalPast
    {D₁ : GHDevelopment.{uM₁, uX, uS, uV} a V} {D₂ : GHDevelopment.{uM₂, uX, uS, uV} a V}
    {ι : D₁.M → D₂.M} (hι : IsCauchyFixingEmbedding D₁ D₂ ι) {x : D₁.M}
    (h : ι x ∈ D₂.orient.chronologicalPast (range D₂.marking.map)) :
    x ∈ D₁.orient.chronologicalPast (range D₁.marking.map) := by
  let : LocallyCompactSpace D₁.M := ChartedSpace.locallyCompactSpace V D₁.M
  let : SigmaCompactSpace D₁.M := inferInstance
  have hA_eq := cauchy_image_eq_range hι
  rcases mem_or_chronological_of_cauchy D₁.stronglyCausal D₁.cauchy x with hA | hF | hP
  · exfalso; exact Set.disjoint_left.1 (disjoint_self_chronologicalPast D₂.achronal)
      (hA_eq ▸ ⟨x, hA, rfl⟩) h
  · exfalso
    obtain ⟨a₁, ha₁, ha₁x⟩ := hF
    exact Set.disjoint_left.1 (disjoint_chronologicalFuture_past D₂.achronal)
      ⟨ι a₁, hA_eq ▸ ⟨a₁, ha₁, rfl⟩, image_chronological_imp hι ha₁x⟩ h
  · exact hP

/-- Every point in `J⁻(ι q) ∩ J⁺(A₂)` lies in `range ι`. -/
theorem IsCauchyFixingEmbedding.causalPast_inter_cauchyFuture_subset_range
    {D₁ : GHDevelopment.{uM₁, uX, uS, uV} a V} {D₂ : GHDevelopment.{uM₂, uX, uS, uV} a V}
    {ι : D₁.M → D₂.M} (hι : IsCauchyFixingEmbedding D₁ D₂ ι) (q : D₁.M) :
    D₂.orient.causalPast {ι q} ∩ D₂.orient.causalFuture (range D₂.marking.map) ⊆ range ι := by
  let := D₁.top; let := D₁.charted; let := D₁.manifold; let := D₁.t2; let := D₁.secondCountable
  let := D₂.top; let := D₂.charted; let := D₂.manifold; let := D₂.t2; let := D₂.secondCountable
  let : LocallyCompactSpace D₂.M := ChartedSpace.locallyCompactSpace V D₂.M
  let : SigmaCompactSpace D₂.M := inferInstance
  let A₁ : Set D₁.M := range D₁.marking.map
  let A₂ : Set D₂.M := range D₂.marking.map
  have hA_eq : ι '' A₁ = A₂ := cauchy_image_eq_range hι
  let e := hι.openEmbedding.toOpenPartialHomeomorph ι
  rintro r ⟨hrq, hrF_cau⟩
  rcases mem_or_chronological_of_cauchy D₂.stronglyCausal D₂.cauchy r with hrA | hrF | hrP
  · change r ∈ A₂ at hrA; rw [← hA_eq] at hrA; obtain ⟨x, _, rfl⟩ := hrA; exact mem_range_self x
  · by_cases heq : r = ι q
    · rw [heq]; exact mem_range_self q
    obtain ⟨_, rfl, hrq'⟩ := hrq
    obtain ⟨D₂conn, met₂, tor₂, cseg, hcseg, hgeod₂, _⟩ :=
      GeodesicExponential.avez_seifert D₂.stronglyCausal hrq' heq (D₂.compactDiamonds r (ι q))
    have hreg₂ := D₂.metric.toPseudoRiemannianMetric.compatible_torsionFree_smooth D₂conn met₂ tor₂
    obtain ⟨D₁conn, met₁, tor₁⟩ := AtlasConnection.existsCompatibleTorsionFree D₁.metric.toPseudoRiemannianMetric
    have hreg₁ := D₁.metric.toPseudoRiemannianMetric.compatible_torsionFree_smooth D₁conn met₁ tor₁
    obtain ⟨a₀, b₀, ha₀, hb₀, hgeo_ab⟩ := hgeod₂
    have hcont_c : ContinuousOn cseg.curve (Icc cseg.start cseg.finish) :=
      (hgeo_ab.1.continuousOn.mono fun t ht => ⟨ha₀.trans_le ht.1, ht.2.trans_lt hb₀⟩)
    let S_good : Set ℝ := {s ∈ Icc cseg.start cseg.finish | ∀ t ∈ Icc s cseg.finish, cseg.curve t ∈ range ι}
    let sStar : ℝ := sInf S_good
    have hfin_good : cseg.finish ∈ S_good := ⟨⟨cseg.ordered.le, le_rfl⟩, fun t ht => by
      have : t = cseg.finish := le_antisymm ht.2 ht.1; rw [this, cseg.finish_eq]; exact mem_range_self q⟩
    have hbdd : BddBelow S_good := ⟨cseg.start, fun _ hs => hs.1.1⟩
    have hs_ge : cseg.start ≤ sStar := le_csInf ⟨cseg.finish, hfin_good⟩ fun _ hs => hs.1.1
    have hs_lt : sStar < cseg.finish := by
      have hopen_pre : IsOpen (Ioo a₀ b₀ ∩ cseg.curve ⁻¹' range ι) :=
        hgeo_ab.1.continuousOn.isOpen_inter_preimage isOpen_Ioo hι.openEmbedding.isOpen_range
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hopen_pre cseg.finish
        ⟨⟨ha₀.trans cseg.ordered, hb₀⟩, by change cseg.curve cseg.finish ∈ range ι; rw [cseg.finish_eq]; exact mem_range_self q⟩
      let s₁ := max cseg.start (cseg.finish - ε / 2)
      have hm : s₁ ∈ S_good :=
        ⟨⟨le_max_left _ _, max_le cseg.ordered.le (by linarith)⟩, fun t ht =>
          (hb (by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith [ht.2])]
            linarith [ht.1, le_max_right cseg.start (cseg.finish - ε / 2)])).2⟩
      exact lt_of_le_of_lt (csInf_le hbdd hm) (max_lt cseg.ordered (by linarith))
    have hmem_Ioc : ∀ t ∈ Ioc sStar cseg.finish, cseg.curve t ∈ range ι := by
      intro t ht
      obtain ⟨s, hs, hst⟩ := exists_lt_of_csInf_lt ⟨cseg.finish, hfin_good⟩ ht.1
      exact hs.2 t ⟨hst.le, ht.2⟩
    let s₀ : ℝ := (sStar + cseg.finish) / 2
    have hs₀_Ioc : s₀ ∈ Ioc sStar cseg.finish := ⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith⟩
    have hs₀_Icc : s₀ ∈ Icc cseg.start cseg.finish := ⟨hs_ge.trans hs₀_Ioc.1.le, hs₀_Ioc.2⟩
    have hs₀_ab : s₀ ∈ Ioo a₀ b₀ := ⟨ha₀.trans_le hs₀_Icc.1, hs₀_Icc.2.trans_lt hb₀⟩
    let η₁ (u : ℝ) : D₁.M := e.symm (cseg.curve (s₀ + u))
    let J₁ : Set ℝ := Ioo (sStar - s₀) (cseg.finish - s₀)
    have oJ₁ : IsOpen J₁ := isOpen_Ioo
    have ordJ₁ : J₁.OrdConnected := ordConnected_Ioo
    have h0J₁ : (0 : ℝ) ∈ J₁ := ⟨by linarith [hs_lt, show s₀ = (sStar + cseg.finish) / 2 from rfl], by linarith [hs_lt, show s₀ = (sStar + cseg.finish) / 2 from rfl]⟩
    have hmap_J₁ : ∀ u ∈ J₁, s₀ + u ∈ Ioc sStar cseg.finish := fun u hu =>
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hη₁_geo : GeodesicExponential.IsGeodesicOn D₁conn η₁ J₁ := by
      have hshift : GeodesicExponential.IsGeodesicOn D₂conn (fun u => cseg.curve (s₀ + u)) J₁ := by
        have hsm_s : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, V) ∞ (fun u => cseg.curve (s₀ + u)) J₁ :=
          hgeo_ab.1.comp (contDiff_const.add contDiff_id).contMDiff.contMDiffOn
            fun u hu => ⟨ha₀.trans_le (hs_ge.trans (hmap_J₁ u hu).1.le), (hmap_J₁ u hu).2.trans_lt hb₀⟩
        refine ⟨hsm_s, fun c hc u hu hsrc => ?_⟩
        have hmem_ab : s₀ + u ∈ Ioo a₀ b₀ :=
          ⟨ha₀.trans_le (hs_ge.trans (hmap_J₁ u hu).1.le), (hmap_J₁ u hu).2.trans_lt hb₀⟩
        have hhd := hgeo_ab.2 c hc (s₀ + u) hmem_ab hsrc
        have heq_vel : GeodesicExponential.chartVelocity c (fun v => cseg.curve (s₀ + v)) =ᶠ[𝓝 u]
            fun v => GeodesicExponential.chartVelocity c cseg.curve (s₀ + v) :=
          Filter.mem_of_superset (oJ₁.mem_nhds hu) fun v hv => by
            have hm : s₀ + v ∈ Ioo a₀ b₀ :=
              ⟨ha₀.trans_le (hs_ge.trans (hmap_J₁ v hv).1.le), (hmap_J₁ v hv).2.trans_lt hb₀⟩
            have hd1 := (hgeo_ab.1.contMDiffAt (isOpen_Ioo.mem_nhds hm)).mdifferentiableAt (by simp)
            have hd2 := (hasDerivAt_id v |>.const_add s₀).differentiableAt.mdifferentiableAt
            have hcv := mfderiv_comp_apply v hd1 hd2 ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) v)
            have hid1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun w => s₀ + w) v ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) v) =
                ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (s₀ + v)) := by
              rw [mfderiv_eq_fderiv]; change fderiv ℝ (fun w => s₀ + w) v 1 = 1
              rw [fderiv_apply_one_eq_deriv]; exact (hasDerivAt_id v |>.const_add s₀).deriv
            change mvfderiv 𝓘(ℝ, V) c (cseg.curve (s₀ + v))
              (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) (cseg.curve ∘ fun w => s₀ + w) v ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) v)) = _
            rw [hcv, hid1]; rfl
        have hcomp := HasDerivAt.scomp u hhd (hasDerivAt_id u |>.const_add s₀)
        rw [one_smul] at hcomp
        rw [heq_vel.self_of_nhds]
        exact hcomp.congr_of_eventuallyEq heq_vel
      have hgeo_inv := localIsometry_preserves_geodesic (localIsometry_symm hι.isometry) D₂conn D₁conn
        met₂ tor₂ met₁ tor₁ oJ₁ (fun u hu => by
          change cseg.curve (s₀ + u) ∈ e.target
          rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
          exact hmem_Ioc (s₀ + u) (hmap_J₁ u hu)) hshift
      exact hgeo_inv
    let u₀ : TangentBundle 𝓘(ℝ, V) D₁.M := GeodesicFlow.tangentLift (E := V) η₁ 0
    have hι_u₀ : ι u₀.1 = cseg.curve s₀ := by
      change e (e.symm (cseg.curve (s₀ + 0))) = cseg.curve s₀
      rw [add_zero, e.right_inv (by rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]; exact hmem_Ioc s₀ hs₀_Ioc)]
    have hu₀_fut : D₁.metric.FutureCausalAt (D₁.orient.field u₀.1) u₀.2 := by
      have hd_inv := (hι.isometry.2.1.contMDiffAt (e.open_target.mem_nhds (by rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]; exact hmem_Ioc s₀ hs₀_Ioc))).mdifferentiableAt (by simp)
      have hcv_eq : u₀.2 = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e.symm (cseg.curve s₀)
          (curveVelocity (I := 𝓘(ℝ, V)) cseg.curve s₀) := by
        have h1 := (hgeo_ab.1.contMDiffAt (isOpen_Ioo.mem_nhds hs₀_ab)).mdifferentiableAt (by simp)
        have h2 := (hasDerivAt_id (0 : ℝ) |>.const_add s₀).differentiableAt.mdifferentiableAt
        have hd_inv' : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (e.symm : D₂.M → D₁.M) ((cseg.curve ∘ fun w => s₀ + w) (0 : ℝ)) := by
          simpa [Function.comp_apply] using hd_inv
        have h1' : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, V) cseg.curve (s₀ + (0 : ℝ)) := by simpa using h1
        have hc1 := mfderiv_comp_apply (0 : ℝ) hd_inv' (h1'.comp (0 : ℝ) h2) ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))
        have hc2 := mfderiv_comp_apply (0 : ℝ) h1' h2 ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))
        have hid1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun w => s₀ + w) (0 : ℝ) ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) =
            ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (s₀ + (0 : ℝ))) := by
          rw [mfderiv_eq_fderiv]; change fderiv ℝ (fun w => s₀ + w) 0 1 = 1
          rw [fderiv_apply_one_eq_deriv]; exact (hasDerivAt_id (0 : ℝ) |>.const_add s₀).deriv
        change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) ((e.symm : D₂.M → D₁.M) ∘ (cseg.curve ∘ fun w => s₀ + w)) (0 : ℝ) ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) = _
        rw [hc1, hc2, hid1]
        generalize hs' : s₀ + (0 : ℝ) = s₁; have heq' : s₁ = s₀ := by rw [← hs']; ring
        have heq_f : ∀ s₁, s₁ = s₀ →
          mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (e.symm : D₂.M → D₁.M) (cseg.curve s₁) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) cseg.curve s₀ (1 : ℝ)) =
          mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (e.symm : D₂.M → D₁.M) (cseg.curve s₀) (curveVelocity (I := 𝓘(ℝ, V)) cseg.curve s₀) := by
          rintro _ rfl; rfl
        subst heq'; simp only [Function.comp_apply]; exact heq_f _ (add_zero s₀)
      have hres := localIsometry_preserves_futureCausal (localIsometry_symm hι.isometry)
        (hι.preserves_orient.inverse hι.isometry) (by
          change cseg.curve s₀ ∈ e.target; rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]; exact hmem_Ioc s₀ hs₀_Ioc)
        (hcseg s₀ hs₀_Icc).1
      change D₁.metric.FutureCausalAt (D₁.orient.field u₀.1) u₀.2
      rw [hcv_eq]
      change D₁.metric.FutureCausalAt (D₁.orient.field (e.symm (cseg.curve (s₀ + 0)))) _
      rw [add_zero]; exact hres
    have hu₀_nz : u₀.2 ≠ 0 := fun hz => by
      have hd_e := (hι.isometry.1.contMDiffAt (e.open_source.mem_nhds (mem_univ u₀.1))).mdifferentiableAt (by simp)
      have h1 := (hgeo_ab.1.contMDiffAt (isOpen_Ioo.mem_nhds hs₀_ab)).mdifferentiableAt (by simp)
      have h2 := (hasDerivAt_id (0 : ℝ) |>.const_add s₀).differentiableAt.mdifferentiableAt
      have hd_inv := (hι.isometry.2.1.contMDiffAt (e.open_target.mem_nhds (by rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]; exact hmem_Ioc s₀ hs₀_Ioc))).mdifferentiableAt (by simp)
      have hcv_eq : u₀.2 = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e.symm (cseg.curve s₀)
          (curveVelocity (I := 𝓘(ℝ, V)) cseg.curve s₀) := by
        have hd_inv' : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (e.symm : D₂.M → D₁.M) ((cseg.curve ∘ fun w => s₀ + w) (0 : ℝ)) := by
          simpa [Function.comp_apply] using hd_inv
        have h1' : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, V) cseg.curve (s₀ + (0 : ℝ)) := by simpa using h1
        have hc1 := mfderiv_comp_apply (0 : ℝ) hd_inv' (h1'.comp (0 : ℝ) h2) ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))
        have hc2 := mfderiv_comp_apply (0 : ℝ) h1' h2 ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))
        have hid1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun w => s₀ + w) (0 : ℝ) ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) =
            ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (s₀ + (0 : ℝ))) := by
          rw [mfderiv_eq_fderiv]; change fderiv ℝ (fun w => s₀ + w) 0 1 = 1
          rw [fderiv_apply_one_eq_deriv]; exact (hasDerivAt_id (0 : ℝ) |>.const_add s₀).deriv
        change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) ((e.symm : D₂.M → D₁.M) ∘ (cseg.curve ∘ fun w => s₀ + w)) (0 : ℝ) ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) = _
        rw [hc1, hc2, hid1]
        generalize hs' : s₀ + (0 : ℝ) = s₁; have heq' : s₁ = s₀ := by rw [← hs']; ring
        have heq_f : ∀ s₁, s₁ = s₀ →
          mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (e.symm : D₂.M → D₁.M) (cseg.curve s₁) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) cseg.curve s₀ (1 : ℝ)) =
          mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (e.symm : D₂.M → D₁.M) (cseg.curve s₀) (curveVelocity (I := 𝓘(ℝ, V)) cseg.curve s₀) := by
          rintro _ rfl; rfl
        subst heq'; simp only [Function.comp_apply]; exact heq_f _ (add_zero s₀)
      rw [hcv_eq] at hz
      have hback := congrArg (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e (e.symm (cseg.curve s₀))) hz
      rw [inverse_tangent_apply hι.isometry (by rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]; exact hmem_Ioc s₀ hs₀_Ioc), map_zero] at hback
      exact (hcseg s₀ hs₀_Icc).2 hback
    have hu₀_F : u₀.1 ∈ D₁.orient.chronologicalFuture A₁ := by
      refine pull_mem_chronologicalFuture hι ?_
      rw [hι_u₀]
      obtain ⟨a₂, ha₂, ha₂r⟩ := hrF
      have hr_s₀ : D₂.orient.Causal r (cseg.curve s₀) :=
        Relation.ReflTransGen.single ⟨({
          start := cseg.start, finish := s₀, ordered := by linarith [hs_ge, hs₀_Ioc.1]
          curve := cseg.curve, start_eq := cseg.start_eq, finish_eq := rfl
          smooth := fun t ht => cseg.smooth t ⟨ht.1, ht.2.trans hs₀_Icc.2⟩ } : SmoothCurvePiece 𝓘(ℝ, V) r (cseg.curve s₀)),
          fun t ht => hcseg t ⟨ht.1, ht.2.trans hs₀_Icc.2⟩⟩
      exact ⟨a₂, ha₂, ha₂r.trans_causal hr_s₀⟩
    let : LocallyCompactSpace D₁.M := ChartedSpace.locallyCompactSpace V D₁.M
    let : SigmaCompactSpace D₁.M := inferInstance
    obtain ⟨t_hit, ht_hit_dom, ht_hit_neg, ht_hit_past⟩ :=
      isPastInextendible_geodesic_enters_past D₁.orient D₁conn hreg₁ met₁ D₁.stronglyCausal
        D₁.achronal D₁.cauchy u₀ hu₀_F hu₀_fut hu₀_nz
    have hmax₁ := GeodesicFlow.maximalGeodesic_maximal D₁conn hreg₁ u₀ oJ₁ ordJ₁ h0J₁ hη₁_geo rfl
    have hagree (u : ℝ) (hu : u ∈ J₁) : ι (GeodesicFlow.maximalGeodesic D₁conn hreg₁ u₀ u) = cseg.curve (s₀ + u) := by
      rw [hmax₁.2 hu]
      change e (e.symm (cseg.curve (s₀ + u))) = cseg.curve (s₀ + u)
      exact e.right_inv (by rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]; exact hmem_Ioc (s₀ + u) (hmap_J₁ u hu))
    by_cases hhit_le : s₀ + t_hit ≤ sStar
    · have hsStar_dom : sStar - s₀ ∈ GeodesicFlow.geodesicTimeDomain D₁conn hreg₁ u₀ :=
        (GeodesicFlow.geodesicTimeDomain_interval D₁conn hreg₁ u₀).out ht_hit_dom
          (GeodesicFlow.geodesicTimeDomain_zero D₁conn hreg₁ u₀)
          ⟨by linarith, by linarith [hs₀_Ioc.1]⟩
      let xStar := GeodesicFlow.maximalGeodesic D₁conn hreg₁ u₀ (sStar - s₀)
      have hlim_seq : Tendsto (fun n : ℕ => sStar + (s₀ - sStar) / (n + 2 : ℝ)) atTop (𝓝 sStar) := by
        have hdiv : Tendsto (fun n : ℕ => 1 / (n + 2 : ℝ)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
            fun n => by dsimp [Function.comp_apply]; push_cast; ring
        have hz : Tendsto (fun n : ℕ => (s₀ - sStar) / (n + 2 : ℝ)) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := s₀ - sStar)).mul hdiv
        simpa using tendsto_const_nhds.add hz
      have hmem_seq (n : ℕ) : (sStar + (s₀ - sStar) / (n + 2 : ℝ)) - s₀ ∈ J₁ := by
        have hd : 0 < s₀ - sStar := sub_pos.2 hs₀_Ioc.1
        have hlt1 : (s₀ - sStar) / (n + 2 : ℝ) < s₀ - sStar := div_lt_self hd (by linarith)
        have hpos1 : 0 < (s₀ - sStar) / (n + 2 : ℝ) := div_pos hd (by positivity)
        exact ⟨by linarith, by linarith [hs₀_Ioc.2]⟩
      have hlim_lhs : Tendsto (fun n : ℕ => ι (GeodesicFlow.maximalGeodesic D₁conn hreg₁ u₀
          ((sStar + (s₀ - sStar) / (n + 2 : ℝ)) - s₀))) atTop (𝓝 (ι xStar)) := by
        have hg_cont : ContinuousAt (GeodesicFlow.maximalGeodesic D₁conn hreg₁ u₀) (sStar - s₀) :=
          (GeodesicFlow.maximalGeodesic_spec D₁conn hreg₁ u₀).1.1.contMDiffAt
            ((GeodesicFlow.geodesicTimeDomain_open D₁conn hreg₁ u₀).mem_nhds hsStar_dom) |>.continuousAt
        exact (hι.openEmbedding.continuous.continuousAt.comp hg_cont).tendsto.comp
          (by simpa using hlim_seq.sub_const s₀)
      have hlim_rhs : Tendsto (fun n : ℕ => cseg.curve (sStar + (s₀ - sStar) / (n + 2 : ℝ)))
          atTop (𝓝 (cseg.curve sStar)) := by
        have hcs_mem : sStar ∈ Ioo a₀ b₀ := ⟨ha₀.trans_le hs_ge, hs_lt.trans hb₀⟩
        exact ((hgeo_ab.1.contMDiffAt (isOpen_Ioo.mem_nhds hcs_mem)).continuousAt).tendsto.comp hlim_seq
      have hpt_eq : ι xStar = cseg.curve sStar :=
        tendsto_nhds_unique (hlim_lhs.congr fun n => by
          simpa using hagree _ (hmem_seq n)) hlim_rhs
      have hstar_in : cseg.curve sStar ∈ range ι := ⟨xStar, hpt_eq⟩
      by_cases hstar_eq : sStar = cseg.start
      · rw [← cseg.start_eq, ← hstar_eq]; exact hstar_in
      · exfalso
        have hstar_gt : cseg.start < sStar := lt_of_le_of_ne hs_ge (Ne.symm hstar_eq)
        have hopen_pre : IsOpen (Ioo a₀ b₀ ∩ cseg.curve ⁻¹' range ι) :=
          hgeo_ab.1.continuousOn.isOpen_inter_preimage isOpen_Ioo hι.openEmbedding.isOpen_range
        obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hopen_pre sStar
          ⟨⟨ha₀.trans hstar_gt, hs_lt.trans hb₀⟩, hstar_in⟩
        let s₁ := max cseg.start (sStar - ε / 2)
        have hs₁_lt : s₁ < sStar := max_lt hstar_gt (by linarith)
        have hs₁_good : s₁ ∈ S_good :=
          ⟨⟨le_max_left _ _, hs₁_lt.le.trans hs_lt.le⟩, fun t ht => by
            by_cases hts : t ≤ sStar
            · exact (hb (by
                rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith)]
                linarith [ht.1, le_max_right cseg.start (sStar - ε / 2)])).2
            · push Not at hts; exact hmem_Ioc t ⟨hts, ht.2⟩⟩
        linarith [csInf_le hbdd hs₁_good]
    · exfalso
      push Not at hhit_le
      have hhit_J₁ : t_hit ∈ J₁ := ⟨by linarith, by linarith [hs₀_Ioc.2]⟩
      have hhit_eq := hagree t_hit hhit_J₁
      have hhit_P2 : cseg.curve (s₀ + t_hit) ∈ D₂.orient.chronologicalPast A₂ := by
        rw [← hhit_eq]
        obtain ⟨a₁, ha₁, hpa₁⟩ := ht_hit_past
        exact ⟨ι a₁, hA_eq ▸ ⟨a₁, ha₁, rfl⟩, image_chronological_imp hι hpa₁⟩
      have hhit_F2 : cseg.curve (s₀ + t_hit) ∈ D₂.orient.chronologicalFuture A₂ := by
        obtain ⟨a₂, ha₂, ha₂r⟩ := hrF
        have hlt_s : cseg.start < s₀ + t_hit := hs_ge.trans_lt hhit_le
        have hle_s : s₀ + t_hit ≤ cseg.finish := by linarith [hs₀_Ioc.2]
        have hr_hit : D₂.orient.Causal r (cseg.curve (s₀ + t_hit)) :=
          Relation.ReflTransGen.single ⟨{
            start := cseg.start, finish := s₀ + t_hit, ordered := hlt_s
            curve := cseg.curve, start_eq := cseg.start_eq, finish_eq := rfl
            smooth := fun t ht => cseg.smooth t ⟨ht.1, ht.2.trans hle_s⟩ },
            fun t ht => hcseg t ⟨ht.1, ht.2.trans hle_s⟩⟩
        exact ⟨a₂, ha₂, ha₂r.trans_causal hr_hit⟩
      exact Set.disjoint_left.1 (disjoint_chronologicalFuture_past D₂.achronal) hhit_F2 hhit_P2
  · exfalso
    exact Set.disjoint_left.1 (disjoint_causalFuture_chronologicalPast D₂.orient D₂.stronglyCausal D₂.achronal D₂.cauchy)
      hrF_cau hrP

/-- Every point in `J⁺(ι p) ∩ J⁻(A₂)` lies in `range ι`. -/
theorem IsCauchyFixingEmbedding.causalFuture_inter_cauchyPast_subset_range
    {D₁ : GHDevelopment.{uM₁, uX, uS, uV} a V} {D₂ : GHDevelopment.{uM₂, uX, uS, uV} a V}
    {ι : D₁.M → D₂.M} (hι : IsCauchyFixingEmbedding D₁ D₂ ι) (p : D₁.M) :
    D₂.orient.causalFuture {ι p} ∩ D₂.orient.causalPast (range D₂.marking.map) ⊆ range ι := by
  let := D₁.top; let := D₁.charted; let := D₁.manifold; let := D₁.t2; let := D₁.secondCountable
  let := D₂.top; let := D₂.charted; let := D₂.manifold; let := D₂.t2; let := D₂.secondCountable
  let : LocallyCompactSpace D₂.M := ChartedSpace.locallyCompactSpace V D₂.M
  let : SigmaCompactSpace D₂.M := inferInstance
  let A₁ : Set D₁.M := range D₁.marking.map
  let A₂ : Set D₂.M := range D₂.marking.map
  have hA_eq : ι '' A₁ = A₂ := cauchy_image_eq_range hι
  let e := hι.openEmbedding.toOpenPartialHomeomorph ι
  rintro r ⟨hpr, hrP_cau⟩
  rcases mem_or_chronological_of_cauchy D₂.stronglyCausal D₂.cauchy r with hrA | hrF | hrP
  · change r ∈ A₂ at hrA; rw [← hA_eq] at hrA; obtain ⟨x, _, rfl⟩ := hrA; exact mem_range_self x
  · exfalso
    exact Set.disjoint_left.1 (disjoint_causalPast_chronologicalFuture D₂.orient D₂.stronglyCausal D₂.achronal D₂.cauchy)
      hrP_cau hrF
  · by_cases heq : ι p = r
    · rw [← heq]; exact mem_range_self p
    obtain ⟨_, rfl, hpr'⟩ := hpr
    obtain ⟨D₂conn, met₂, tor₂, cseg, hcseg, hgeod₂, _⟩ :=
      GeodesicExponential.avez_seifert D₂.stronglyCausal hpr' heq (D₂.compactDiamonds (ι p) r)
    have hreg₂ := D₂.metric.toPseudoRiemannianMetric.compatible_torsionFree_smooth D₂conn met₂ tor₂
    obtain ⟨D₁conn, met₁, tor₁⟩ := AtlasConnection.existsCompatibleTorsionFree D₁.metric.toPseudoRiemannianMetric
    have hreg₁ := D₁.metric.toPseudoRiemannianMetric.compatible_torsionFree_smooth D₁conn met₁ tor₁
    obtain ⟨a₀, b₀, ha₀, hb₀, hgeo_ab⟩ := hgeod₂
    let S_good : Set ℝ := {s ∈ Icc cseg.start cseg.finish | ∀ t ∈ Icc cseg.start s, cseg.curve t ∈ range ι}
    let sStar : ℝ := sSup S_good
    have hst_good : cseg.start ∈ S_good := ⟨⟨le_rfl, cseg.ordered.le⟩, fun t ht => by
      have : t = cseg.start := le_antisymm ht.2 ht.1; rw [this, cseg.start_eq]; exact mem_range_self p⟩
    have hbdd : BddAbove S_good := ⟨cseg.finish, fun _ hs => hs.1.2⟩
    have hs_le : sStar ≤ cseg.finish := csSup_le ⟨cseg.start, hst_good⟩ fun _ hs => hs.1.2
    have hs_gt : cseg.start < sStar := by
      have hopen_pre : IsOpen (Ioo a₀ b₀ ∩ cseg.curve ⁻¹' range ι) :=
        hgeo_ab.1.continuousOn.isOpen_inter_preimage isOpen_Ioo hι.openEmbedding.isOpen_range
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hopen_pre cseg.start
        ⟨⟨ha₀, cseg.ordered.trans hb₀⟩, by change cseg.curve cseg.start ∈ range ι; rw [cseg.start_eq]; exact mem_range_self p⟩
      let s₁ := min cseg.finish (cseg.start + ε / 2)
      have hm : s₁ ∈ S_good :=
        ⟨⟨le_min cseg.ordered.le (by linarith), min_le_left _ _⟩, fun t ht =>
          (hb (by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
            linarith [ht.2, min_le_right cseg.finish (cseg.start + ε / 2)])).2⟩
      exact lt_of_lt_of_le (lt_min cseg.ordered (by linarith)) (le_csSup hbdd hm)
    have hmem_Ico : ∀ t ∈ Ico cseg.start sStar, cseg.curve t ∈ range ι := by
      intro t ht
      obtain ⟨s, hs, hts⟩ := exists_lt_of_lt_csSup ⟨cseg.start, hst_good⟩ ht.2
      exact hs.2 t ⟨ht.1, hts.le⟩
    let s₀ : ℝ := (cseg.start + sStar) / 2
    have hs₀_Ico : s₀ ∈ Ico cseg.start sStar := ⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith⟩
    have hs₀_Icc : s₀ ∈ Icc cseg.start cseg.finish := ⟨hs₀_Ico.1, hs₀_Ico.2.le.trans hs_le⟩
    have hs₀_ab : s₀ ∈ Ioo a₀ b₀ := ⟨ha₀.trans_le hs₀_Icc.1, hs₀_Icc.2.trans_lt hb₀⟩
    let η₁ (u : ℝ) : D₁.M := e.symm (cseg.curve (s₀ + u))
    let J₁ : Set ℝ := Ioo (cseg.start - s₀) (sStar - s₀)
    have oJ₁ : IsOpen J₁ := isOpen_Ioo
    have ordJ₁ : J₁.OrdConnected := ordConnected_Ioo
    have h0J₁ : (0 : ℝ) ∈ J₁ := ⟨by linarith [hs_gt, show s₀ = (cseg.start + sStar) / 2 from rfl], by linarith [hs_gt, show s₀ = (cseg.start + sStar) / 2 from rfl]⟩
    have hmap_J₁ : ∀ u ∈ J₁, s₀ + u ∈ Ico cseg.start sStar := fun u hu =>
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hη₁_geo : GeodesicExponential.IsGeodesicOn D₁conn η₁ J₁ := by
      have hshift : GeodesicExponential.IsGeodesicOn D₂conn (fun u => cseg.curve (s₀ + u)) J₁ := by
        have hsm_s : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, V) ∞ (fun u => cseg.curve (s₀ + u)) J₁ :=
          hgeo_ab.1.comp (contDiff_const.add contDiff_id).contMDiff.contMDiffOn
            fun u hu => ⟨ha₀.trans_le (hmap_J₁ u hu).1, ((hmap_J₁ u hu).2.le.trans hs_le).trans_lt hb₀⟩
        refine ⟨hsm_s, fun c hc u hu hsrc => ?_⟩
        have hmem_ab : s₀ + u ∈ Ioo a₀ b₀ :=
          ⟨ha₀.trans_le (hmap_J₁ u hu).1, ((hmap_J₁ u hu).2.le.trans hs_le).trans_lt hb₀⟩
        have hhd := hgeo_ab.2 c hc (s₀ + u) hmem_ab hsrc
        have heq_vel : GeodesicExponential.chartVelocity c (fun v => cseg.curve (s₀ + v)) =ᶠ[𝓝 u]
            fun v => GeodesicExponential.chartVelocity c cseg.curve (s₀ + v) :=
          Filter.mem_of_superset (oJ₁.mem_nhds hu) fun v hv => by
            have hm : s₀ + v ∈ Ioo a₀ b₀ :=
              ⟨ha₀.trans_le (hmap_J₁ v hv).1, ((hmap_J₁ v hv).2.le.trans hs_le).trans_lt hb₀⟩
            have hd1 := (hgeo_ab.1.contMDiffAt (isOpen_Ioo.mem_nhds hm)).mdifferentiableAt (by simp)
            have hd2 := (hasDerivAt_id v |>.const_add s₀).differentiableAt.mdifferentiableAt
            have hcv := mfderiv_comp_apply v hd1 hd2 ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) v)
            have hid1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun w => s₀ + w) v ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) v) =
                ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (s₀ + v)) := by
              rw [mfderiv_eq_fderiv]; change fderiv ℝ (fun w => s₀ + w) v 1 = 1
              rw [fderiv_apply_one_eq_deriv]; exact (hasDerivAt_id v |>.const_add s₀).deriv
            change mvfderiv 𝓘(ℝ, V) c (cseg.curve (s₀ + v))
              (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) (cseg.curve ∘ fun w => s₀ + w) v ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) v)) = _
            rw [hcv, hid1]; rfl
        have hcomp := HasDerivAt.scomp u hhd (hasDerivAt_id u |>.const_add s₀)
        rw [one_smul] at hcomp
        rw [heq_vel.self_of_nhds]
        exact hcomp.congr_of_eventuallyEq heq_vel
      exact localIsometry_preserves_geodesic (localIsometry_symm hι.isometry) D₂conn D₁conn
        met₂ tor₂ met₁ tor₁ oJ₁ (fun u hu => by
          change cseg.curve (s₀ + u) ∈ e.target
          rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
          exact hmem_Ico (s₀ + u) (hmap_J₁ u hu)) hshift
    let u₀ : TangentBundle 𝓘(ℝ, V) D₁.M := GeodesicFlow.tangentLift (E := V) η₁ 0
    have hι_u₀ : ι u₀.1 = cseg.curve s₀ := by
      change e (e.symm (cseg.curve (s₀ + 0))) = cseg.curve s₀
      rw [add_zero, e.right_inv (by rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]; exact hmem_Ico s₀ hs₀_Ico)]
    have hcv_eq : u₀.2 = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e.symm (cseg.curve s₀)
        (curveVelocity (I := 𝓘(ℝ, V)) cseg.curve s₀) := by
      have hd_inv := (hι.isometry.2.1.contMDiffAt (e.open_target.mem_nhds (by rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]; exact hmem_Ico s₀ hs₀_Ico))).mdifferentiableAt (by simp)
      have h1 := (hgeo_ab.1.contMDiffAt (isOpen_Ioo.mem_nhds hs₀_ab)).mdifferentiableAt (by simp)
      have h2 := (hasDerivAt_id (0 : ℝ) |>.const_add s₀).differentiableAt.mdifferentiableAt
      have hd_inv' : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (e.symm : D₂.M → D₁.M) ((cseg.curve ∘ fun w => s₀ + w) (0 : ℝ)) := by
        simpa [Function.comp_apply] using hd_inv
      have h1' : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, V) cseg.curve (s₀ + (0 : ℝ)) := by simpa using h1
      have hc1 := mfderiv_comp_apply (0 : ℝ) hd_inv' (h1'.comp (0 : ℝ) h2) ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))
      have hc2 := mfderiv_comp_apply (0 : ℝ) h1' h2 ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))
      have hid1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun w => s₀ + w) (0 : ℝ) ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) =
          ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (s₀ + (0 : ℝ))) := by
        rw [mfderiv_eq_fderiv]; change fderiv ℝ (fun w => s₀ + w) 0 1 = 1
        rw [fderiv_apply_one_eq_deriv]; exact (hasDerivAt_id (0 : ℝ) |>.const_add s₀).deriv
      change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) ((e.symm : D₂.M → D₁.M) ∘ (cseg.curve ∘ fun w => s₀ + w)) (0 : ℝ) ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) = _
      rw [hc1, hc2, hid1]
      generalize hs' : s₀ + (0 : ℝ) = s₁; have heq' : s₁ = s₀ := by rw [← hs']; ring
      have heq_f : ∀ s₁, s₁ = s₀ →
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (e.symm : D₂.M → D₁.M) (cseg.curve s₁) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) cseg.curve s₀ (1 : ℝ)) =
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (e.symm : D₂.M → D₁.M) (cseg.curve s₀) (curveVelocity (I := 𝓘(ℝ, V)) cseg.curve s₀) := by
        rintro _ rfl; rfl
      subst heq'; simp only [Function.comp_apply]; exact heq_f _ (add_zero s₀)
    have hu₀_fut : D₁.metric.FutureCausalAt (D₁.orient.field u₀.1) u₀.2 := by
      have hres := localIsometry_preserves_futureCausal (localIsometry_symm hι.isometry)
        (hι.preserves_orient.inverse hι.isometry) (by
          change cseg.curve s₀ ∈ e.target; rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]; exact hmem_Ico s₀ hs₀_Ico)
        (hcseg s₀ hs₀_Icc).1
      change D₁.metric.FutureCausalAt (D₁.orient.field u₀.1) u₀.2
      rw [hcv_eq]
      change D₁.metric.FutureCausalAt (D₁.orient.field (e.symm (cseg.curve (s₀ + 0)))) _
      rw [add_zero]; exact hres
    have hu₀_nz : u₀.2 ≠ 0 := fun hz => by
      rw [hcv_eq] at hz
      have hback := congrArg (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e (e.symm (cseg.curve s₀))) hz
      rw [inverse_tangent_apply hι.isometry (by rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]; exact hmem_Ico s₀ hs₀_Ico), map_zero] at hback
      exact (hcseg s₀ hs₀_Icc).2 hback
    have hu₀_P : u₀.1 ∈ D₁.orient.chronologicalPast A₁ := by
      refine pull_mem_chronologicalPast hι ?_
      rw [hι_u₀]
      obtain ⟨a₂, ha₂, hra₂⟩ := hrP
      have hs₀_r : D₂.orient.Causal (cseg.curve s₀) r :=
        Relation.ReflTransGen.single ⟨{
          start := s₀, finish := cseg.finish, ordered := lt_of_lt_of_le hs₀_Ico.2 hs_le
          curve := cseg.curve, start_eq := rfl, finish_eq := cseg.finish_eq
          smooth := fun t ht => cseg.smooth t ⟨hs₀_Icc.1.trans ht.1, ht.2⟩ },
          fun t ht => hcseg t ⟨hs₀_Icc.1.trans ht.1, ht.2⟩⟩
      exact ⟨a₂, ha₂, hs₀_r.trans_chronological hra₂⟩
    let : LocallyCompactSpace D₁.M := ChartedSpace.locallyCompactSpace V D₁.M
    let : SigmaCompactSpace D₁.M := inferInstance
    obtain ⟨t_hit, ht_hit_dom, ht_hit_pos, ht_hit_fut⟩ :=
      isFutureInextendible_geodesic_enters_future D₁.orient D₁conn hreg₁ met₁ D₁.stronglyCausal
        D₁.achronal D₁.cauchy u₀ hu₀_P hu₀_fut hu₀_nz
    have hmax₁ := GeodesicFlow.maximalGeodesic_maximal D₁conn hreg₁ u₀ oJ₁ ordJ₁ h0J₁ hη₁_geo rfl
    have hagree (u : ℝ) (hu : u ∈ J₁) : ι (GeodesicFlow.maximalGeodesic D₁conn hreg₁ u₀ u) = cseg.curve (s₀ + u) := by
      rw [hmax₁.2 hu]
      exact e.right_inv (by rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]; exact hmem_Ico (s₀ + u) (hmap_J₁ u hu))
    by_cases hhit_ge : sStar ≤ s₀ + t_hit
    · have hsStar_dom : sStar - s₀ ∈ GeodesicFlow.geodesicTimeDomain D₁conn hreg₁ u₀ :=
        (GeodesicFlow.geodesicTimeDomain_interval D₁conn hreg₁ u₀).out
          (GeodesicFlow.geodesicTimeDomain_zero D₁conn hreg₁ u₀) ht_hit_dom
          ⟨by linarith [hs₀_Ico.2], by linarith⟩
      let xStar := GeodesicFlow.maximalGeodesic D₁conn hreg₁ u₀ (sStar - s₀)
      have hlim_seq : Tendsto (fun n : ℕ => sStar - (sStar - s₀) / (n + 2 : ℝ)) atTop (𝓝 sStar) := by
        have hdiv : Tendsto (fun n : ℕ => 1 / (n + 2 : ℝ)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
            fun n => by dsimp [Function.comp_apply]; push_cast; ring
        have hz : Tendsto (fun n : ℕ => (sStar - s₀) / (n + 2 : ℝ)) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := sStar - s₀)).mul hdiv
        simpa using tendsto_const_nhds.sub hz
      have hmem_seq (n : ℕ) : (sStar - (sStar - s₀) / (n + 2 : ℝ)) - s₀ ∈ J₁ := by
        have hd : 0 < sStar - s₀ := sub_pos.2 hs₀_Ico.2
        have hlt1 : (sStar - s₀) / (n + 2 : ℝ) < sStar - s₀ := div_lt_self hd (by linarith)
        have hpos1 : 0 < (sStar - s₀) / (n + 2 : ℝ) := div_pos hd (by positivity)
        exact ⟨by linarith [hs₀_Ico.1], by linarith⟩
      have hlim_lhs : Tendsto (fun n : ℕ => ι (GeodesicFlow.maximalGeodesic D₁conn hreg₁ u₀
          ((sStar - (sStar - s₀) / (n + 2 : ℝ)) - s₀))) atTop (𝓝 (ι xStar)) := by
        have hg_cont : ContinuousAt (GeodesicFlow.maximalGeodesic D₁conn hreg₁ u₀) (sStar - s₀) :=
          (GeodesicFlow.maximalGeodesic_spec D₁conn hreg₁ u₀).1.1.contMDiffAt
            ((GeodesicFlow.geodesicTimeDomain_open D₁conn hreg₁ u₀).mem_nhds hsStar_dom) |>.continuousAt
        exact (hι.openEmbedding.continuous.continuousAt.comp hg_cont).tendsto.comp
          (by simpa using hlim_seq.sub_const s₀)
      have hlim_rhs : Tendsto (fun n : ℕ => cseg.curve (sStar - (sStar - s₀) / (n + 2 : ℝ)))
          atTop (𝓝 (cseg.curve sStar)) := by
        have hcs_mem : sStar ∈ Ioo a₀ b₀ := ⟨ha₀.trans hs_gt, hs_le.trans_lt hb₀⟩
        exact ((hgeo_ab.1.contMDiffAt (isOpen_Ioo.mem_nhds hcs_mem)).continuousAt).tendsto.comp hlim_seq
      have hpt_eq : ι xStar = cseg.curve sStar :=
        tendsto_nhds_unique (hlim_lhs.congr fun n => by simpa using hagree _ (hmem_seq n)) hlim_rhs
      have hstar_in : cseg.curve sStar ∈ range ι := ⟨xStar, hpt_eq⟩
      by_cases hstar_eq : sStar = cseg.finish
      · rw [← cseg.finish_eq, ← hstar_eq]; exact hstar_in
      · exfalso
        have hstar_lt : sStar < cseg.finish := lt_of_le_of_ne hs_le hstar_eq
        have hopen_pre : IsOpen (Ioo a₀ b₀ ∩ cseg.curve ⁻¹' range ι) :=
          hgeo_ab.1.continuousOn.isOpen_inter_preimage isOpen_Ioo hι.openEmbedding.isOpen_range
        obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hopen_pre sStar
          ⟨⟨ha₀.trans hs_gt, hstar_lt.trans hb₀⟩, hstar_in⟩
        let s₁ := min cseg.finish (sStar + ε / 2)
        have hs₁_gt : sStar < s₁ := lt_min hstar_lt (by linarith)
        have hs₁_good : s₁ ∈ S_good :=
          ⟨⟨hs_gt.le.trans hs₁_gt.le, min_le_left _ _⟩, fun t ht => by
            by_cases hts : t < sStar
            · exact hmem_Ico t ⟨ht.1, hts⟩
            · push Not at hts
              exact (hb (by
                rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]
                linarith [ht.2, min_le_right cseg.finish (sStar + ε / 2)])).2⟩
        linarith [le_csSup hbdd hs₁_good]
    · exfalso
      push Not at hhit_ge
      have hhit_J₁ : t_hit ∈ J₁ := ⟨by linarith [hs₀_Ico.1], by linarith⟩
      have hhit_eq := hagree t_hit hhit_J₁
      have hhit_F2 : cseg.curve (s₀ + t_hit) ∈ D₂.orient.chronologicalFuture A₂ := by
        rw [← hhit_eq]
        obtain ⟨a₁, ha₁, ha₁p⟩ := ht_hit_fut
        exact ⟨ι a₁, hA_eq ▸ ⟨a₁, ha₁, rfl⟩, image_chronological_imp hι ha₁p⟩
      have hhit_P2 : cseg.curve (s₀ + t_hit) ∈ D₂.orient.chronologicalPast A₂ := by
        obtain ⟨a₂, ha₂, hra₂⟩ := hrP
        have hlt_s : s₀ + t_hit < cseg.finish := hhit_ge.trans_le hs_le
        have hge_s : cseg.start ≤ s₀ + t_hit := by linarith [hs₀_Ico.1]
        have hhit_r : D₂.orient.Causal (cseg.curve (s₀ + t_hit)) r :=
          Relation.ReflTransGen.single ⟨{
            start := s₀ + t_hit, finish := cseg.finish, ordered := hlt_s
            curve := cseg.curve, start_eq := rfl, finish_eq := cseg.finish_eq
            smooth := fun t ht => cseg.smooth t ⟨hge_s.trans ht.1, ht.2⟩ },
            fun t ht => hcseg t ⟨hge_s.trans ht.1, ht.2⟩⟩
        exact ⟨a₂, ha₂, hhit_r.trans_chronological hra₂⟩
      exact Set.disjoint_left.1 (disjoint_chronologicalFuture_past D₂.achronal) hhit_F2 hhit_P2

/-- The image of a Cauchy-fixing embedding is causally convex in the target. -/
theorem IsCauchyFixingEmbedding.causalDiamond_subset_range
    {D₁ : GHDevelopment.{uM₁, uX, uS, uV} a V} {D₂ : GHDevelopment.{uM₂, uX, uS, uV} a V}
    {ι : D₁.M → D₂.M} (hι : IsCauchyFixingEmbedding D₁ D₂ ι)
    {p q : D₁.M} :
    D₂.orient.causalDiamond (ι p) (ι q) ⊆ range ι := by
  let : LocallyCompactSpace D₂.M := ChartedSpace.locallyCompactSpace V D₂.M
  let : SigmaCompactSpace D₂.M := inferInstance
  have hA_eq : ι '' range D₁.marking.map = range D₂.marking.map := cauchy_image_eq_range hι
  rintro r ⟨hpr, hrq⟩
  rcases mem_or_chronological_of_cauchy D₂.stronglyCausal D₂.cauchy r with hrA | hrF | hrP
  · rw [← hA_eq] at hrA; obtain ⟨x, _, rfl⟩ := hrA; exact mem_range_self x
  · obtain ⟨a₂, ha₂, ha₂r⟩ := hrF
    exact hι.causalPast_inter_cauchyFuture_subset_range q ⟨⟨ι q, rfl, hrq⟩, ⟨a₂, ha₂, ha₂r.causal⟩⟩
  · obtain ⟨a₂, ha₂, hra₂⟩ := hrP
    exact hι.causalFuture_inter_cauchyPast_subset_range p ⟨⟨ι p, rfl, hpr⟩, ⟨a₂, ha₂, hra₂.causal⟩⟩

private theorem pullback_piece
    {D₁ : GHDevelopment.{uM₁, uX, uS, uV} a V} {D₂ : GHDevelopment.{uM₂, uX, uS, uV} a V}
    {ι : D₁.M → D₂.M} (hι : IsCauchyFixingEmbedding D₁ D₂ ι)
    {x y : D₁.M} (c : SmoothCurvePiece 𝓘(ℝ, V) (ι x) (ι y))
    (hin : ∀ t ∈ Icc c.start c.finish, c.curve t ∈ range ι) :
    let e := hι.openEmbedding.toOpenPartialHomeomorph ι
    ∃ c₁ : SmoothCurvePiece 𝓘(ℝ, V) x y,
      (∀ t, c₁.curve t = e.symm (c.curve t)) ∧
      c₁.start = c.start ∧ c₁.finish = c.finish ∧
      (∀ t ∈ Icc c.start c.finish,
        curveVelocity (I := 𝓘(ℝ, V)) c₁.curve t =
          mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e.symm (c.curve t) (curveVelocity (I := 𝓘(ℝ, V)) c.curve t)) := by
  let e := hι.openEmbedding.toOpenPartialHomeomorph ι
  refine ⟨{ start := c.start, finish := c.finish, ordered := c.ordered
            curve := fun t => e.symm (c.curve t)
            start_eq := by rw [c.start_eq]; exact e.left_inv (mem_univ x)
            finish_eq := by rw [c.finish_eq]; exact e.left_inv (mem_univ y)
            smooth := fun t ht =>
              (hι.isometry.2.1.contMDiffAt (e.open_target.mem_nhds (by rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]; exact hin t ht))).comp t (c.smooth t ht) },
    fun _ => rfl, rfl, rfl, fun t ht =>
      mfderiv_comp_apply t
        ((hι.isometry.2.1.contMDiffAt (e.open_target.mem_nhds (by rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]; exact hin t ht))).mdifferentiableAt (by simp))
        ((c.smooth t ht).mdifferentiableAt (by simp)) (1 : ℝ)⟩

/-- Exact preservation and reflection of the chronological relation under a Cauchy-fixing embedding. -/
theorem IsCauchyFixingEmbedding.chronological_iff
    {D₁ : GHDevelopment.{uM₁, uX, uS, uV} a V} {D₂ : GHDevelopment.{uM₂, uX, uS, uV} a V}
    {ι : D₁.M → D₂.M} (hι : IsCauchyFixingEmbedding D₁ D₂ ι) (p q : D₁.M) :
    D₁.orient.Chronological p q ↔ D₂.orient.Chronological (ι p) (ι q) := by
  refine ⟨image_chronological_imp hι, fun h => ?_⟩
  let e := hι.openEmbedding.toOpenPartialHomeomorph ι
  have haux {u v : D₂.M} (huv : D₂.orient.Chronological u v)
      (hpu : D₂.orient.Causal (ι p) u) (hvq : D₂.orient.Causal v (ι q)) :
      ∃ x y : D₁.M, ι x = u ∧ ι y = v ∧ D₁.orient.Chronological x y := by
    induction huv with
    | @single w hpw =>
      have hpw_c : D₂.orient.Causal u w := timelikePiece_causal hpw
      obtain ⟨x, hx⟩ := hι.causalDiamond_subset_range ⟨hpu, hpw_c.trans hvq⟩
      obtain ⟨y, hy⟩ := hι.causalDiamond_subset_range ⟨hpu.trans hpw_c, hvq⟩
      obtain ⟨c, hc⟩ := hpw
      let hc' : SmoothCurvePiece 𝓘(ℝ, V) (ι x) (ι y) :=
        { start := c.start, finish := c.finish, ordered := c.ordered, curve := c.curve
          start_eq := c.start_eq.trans hx.symm, finish_eq := c.finish_eq.trans hy.symm, smooth := c.smooth }
      have hin (t : ℝ) (ht : t ∈ Icc c.start c.finish) : c.curve t ∈ range ι := by
        have h1 : D₂.orient.Causal (ι x) (c.curve t) := by
          by_cases hts : t = c.start
          · rw [hts, c.start_eq, hx]; exact Relation.ReflTransGen.refl
          · exact Relation.ReflTransGen.single ⟨{
              start := c.start, finish := t, ordered := lt_of_le_of_ne ht.1 (Ne.symm hts)
              curve := c.curve, start_eq := c.start_eq.trans hx.symm, finish_eq := rfl
              smooth := fun s hs => c.smooth s ⟨hs.1, hs.2.trans ht.2⟩ },
              fun s hs => ⟨⟨(hc.2 s ⟨hs.1, hs.2.trans ht.2⟩).1.le, (hc.2 s ⟨hs.1, hs.2.trans ht.2⟩).2.le⟩,
                fun hz => by have := (hc.2 s ⟨hs.1, hs.2.trans ht.2⟩).1; rw [hz, map_zero] at this; exact lt_irrefl 0 this⟩⟩
        have h2 : D₂.orient.Causal (c.curve t) (ι y) := by
          by_cases htf : t = c.finish
          · rw [htf, c.finish_eq, hy]; exact Relation.ReflTransGen.refl
          · exact Relation.ReflTransGen.single ⟨{
              start := t, finish := c.finish, ordered := lt_of_le_of_ne ht.2 htf
              curve := c.curve, start_eq := rfl, finish_eq := c.finish_eq.trans hy.symm
              smooth := fun s hs => c.smooth s ⟨ht.1.trans hs.1, hs.2⟩ },
              fun s hs => ⟨⟨(hc.2 s ⟨ht.1.trans hs.1, hs.2⟩).1.le, (hc.2 s ⟨ht.1.trans hs.1, hs.2⟩).2.le⟩,
                fun hz => by have := (hc.2 s ⟨ht.1.trans hs.1, hs.2⟩).1; rw [hz, map_zero] at this; exact lt_irrefl 0 this⟩⟩
        exact hι.causalDiamond_subset_range ⟨(hx.symm ▸ hpu).trans h1, h2.trans (hy.symm ▸ hvq)⟩
      obtain ⟨c₁, hc₁_eq, hs₁, hf₁, hv₁⟩ := pullback_piece hι hc' (fun t ht => hin t ht)
      refine ⟨x, y, hx, hy, Relation.TransGen.single ⟨c₁, fun t ht => (c₁.smooth t ht).contMDiffWithinAt, fun t ht => ?_⟩⟩
      rw [hs₁, hf₁] at ht
      change D₁.metric.form (c₁.curve t) (curveVelocity (I := 𝓘(ℝ, V)) c₁.curve t) (curveVelocity (I := 𝓘(ℝ, V)) c₁.curve t) < 0 ∧
        D₁.metric.form (c₁.curve t) (D₁.orient.field (c₁.curve t)) (curveVelocity (I := 𝓘(ℝ, V)) c₁.curve t) < 0
      rw [hv₁ t ht, hc₁_eq t]
      dsimp only [hc'] at ht ⊢
      have hpres_inv := hι.preserves_orient.inverse hι.isometry
      have htgt : c.curve t ∈ e.target := by rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]; exact hin t ht
      have hnorm : D₁.metric.form (e.symm (c.curve t))
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e.symm (c.curve t) (curveVelocity (I := 𝓘(ℝ, V)) c.curve t))
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e.symm (c.curve t) (curveVelocity (I := 𝓘(ℝ, V)) c.curve t)) < 0 := by
        have hpair := hι.isometry.2.2 (e.symm (c.curve t)) (mem_univ _)
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e.symm (c.curve t) (curveVelocity (I := 𝓘(ℝ, V)) c.curve t))
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e.symm (c.curve t) (curveVelocity (I := 𝓘(ℝ, V)) c.curve t))
        rw [inverse_tangent_apply hι.isometry htgt, e.right_inv htgt] at hpair
        rw [← hpair]; exact (hc.2 t ht).1
      have hfut : D₁.metric.form (e.symm (c.curve t)) (D₁.orient.field (e.symm (c.curve t)))
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e.symm (c.curve t) (curveVelocity (I := 𝓘(ℝ, V)) c.curve t)) < 0 := by
        have hS_inv : D₁.metric.FutureCausalAt (D₁.orient.field (e.symm (c.curve t)))
            (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e.symm (c.curve t) (D₂.orient.field (c.curve t))) := by
          refine ⟨?_, (hpres_inv (c.curve t) htgt).le⟩
          have hpair := hι.isometry.2.2 (e.symm (c.curve t)) (mem_univ _)
            (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e.symm (c.curve t) (D₂.orient.field (c.curve t)))
            (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e.symm (c.curve t) (D₂.orient.field (c.curve t)))
          rw [inverse_tangent_apply hι.isometry htgt, e.right_inv htgt] at hpair
          rw [← hpair]; exact (D₂.orient.timelike _).le
        have hpair := hι.isometry.2.2 (e.symm (c.curve t)) (mem_univ _)
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e.symm (c.curve t) (D₂.orient.field (c.curve t)))
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e.symm (c.curve t) (curveVelocity (I := 𝓘(ℝ, V)) c.curve t))
        rw [inverse_tangent_apply hι.isometry htgt, inverse_tangent_apply hι.isometry htgt, e.right_inv htgt] at hpair
        have hneg : D₁.metric.form (e.symm (c.curve t))
            (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e.symm (c.curve t) (D₂.orient.field (c.curve t)))
            (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e.symm (c.curve t) (curveVelocity (I := 𝓘(ℝ, V)) c.curve t)) < 0 := by
          rw [← hpair]; exact (hc.2 t ht).2
        by_contra hge; push Not at hge
        have hnonpos := D₁.metric.future_pair_nonpos (D₁.orient.timelike _) hS_inv
          (v := -(mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e.symm (c.curve t) (curveVelocity (I := 𝓘(ℝ, V)) c.curve t)))
          ⟨by simpa [map_neg] using hnorm.le, by rw [map_neg]; linarith⟩
        rw [map_neg] at hnonpos; linarith
      exact ⟨hnorm, hfut⟩
    | @tail w z hpw hwz ih =>
      have hwz_c : D₂.orient.Causal w z := timelikePiece_causal hwz
      obtain ⟨x, y, hx, hy, hxy⟩ := ih (hwz_c.trans hvq)
      obtain ⟨c, hc⟩ := hwz
      have hpu_w : D₂.orient.Causal (ι p) w := hpu.trans (TimeOrientation.Chronological.causal hpw)
      obtain ⟨z₁, hz₁⟩ := hι.causalDiamond_subset_range ⟨hpu_w.trans hwz_c, hvq⟩
      let hc' : SmoothCurvePiece 𝓘(ℝ, V) (ι y) (ι z₁) :=
        { start := c.start, finish := c.finish, ordered := c.ordered, curve := c.curve
          start_eq := c.start_eq.trans hy.symm, finish_eq := c.finish_eq.trans hz₁.symm, smooth := c.smooth }
      have hin (t : ℝ) (ht : t ∈ Icc c.start c.finish) : c.curve t ∈ range ι := by
        have h1 : D₂.orient.Causal (ι y) (c.curve t) := by
          by_cases hts : t = c.start
          · rw [hts, c.start_eq, hy]; exact Relation.ReflTransGen.refl
          · exact Relation.ReflTransGen.single ⟨{
              start := c.start, finish := t, ordered := lt_of_le_of_ne ht.1 (Ne.symm hts)
              curve := c.curve, start_eq := c.start_eq.trans hy.symm, finish_eq := rfl
              smooth := fun s hs => c.smooth s ⟨hs.1, hs.2.trans ht.2⟩ },
              fun s hs => ⟨⟨(hc.2 s ⟨hs.1, hs.2.trans ht.2⟩).1.le, (hc.2 s ⟨hs.1, hs.2.trans ht.2⟩).2.le⟩,
                fun hz => by have := (hc.2 s ⟨hs.1, hs.2.trans ht.2⟩).1; rw [hz, map_zero] at this; exact lt_irrefl 0 this⟩⟩
        have h2 : D₂.orient.Causal (c.curve t) (ι z₁) := by
          by_cases htf : t = c.finish
          · rw [htf, c.finish_eq, hz₁]; exact Relation.ReflTransGen.refl
          · exact Relation.ReflTransGen.single ⟨{
              start := t, finish := c.finish, ordered := lt_of_le_of_ne ht.2 htf
              curve := c.curve, start_eq := rfl, finish_eq := c.finish_eq.trans hz₁.symm
              smooth := fun s hs => c.smooth s ⟨ht.1.trans hs.1, hs.2⟩ },
              fun s hs => ⟨⟨(hc.2 s ⟨ht.1.trans hs.1, hs.2⟩).1.le, (hc.2 s ⟨ht.1.trans hs.1, hs.2⟩).2.le⟩,
                fun hz => by have := (hc.2 s ⟨ht.1.trans hs.1, hs.2⟩).1; rw [hz, map_zero] at this; exact lt_irrefl 0 this⟩⟩
        exact hι.causalDiamond_subset_range ⟨(hy.symm ▸ hpu_w).trans h1, h2.trans (hz₁.symm ▸ hvq)⟩
      obtain ⟨c₁, hc₁_eq, hs₁, hf₁, hv₁⟩ := pullback_piece hι hc' (fun t ht => hin t ht)
      refine ⟨x, z₁, hx, hz₁, hxy.tail ⟨c₁, fun t ht => (c₁.smooth t ht).contMDiffWithinAt, fun t ht => ?_⟩⟩
      rw [hs₁, hf₁] at ht
      change D₁.metric.form (c₁.curve t) (curveVelocity (I := 𝓘(ℝ, V)) c₁.curve t) (curveVelocity (I := 𝓘(ℝ, V)) c₁.curve t) < 0 ∧
        D₁.metric.form (c₁.curve t) (D₁.orient.field (c₁.curve t)) (curveVelocity (I := 𝓘(ℝ, V)) c₁.curve t) < 0
      rw [hv₁ t ht, hc₁_eq t]
      dsimp only [hc'] at ht ⊢
      have htgt : c.curve t ∈ e.target := by rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]; exact hin t ht
      have hpres_inv := hι.preserves_orient.inverse hι.isometry
      have hnorm : D₁.metric.form (e.symm (c.curve t))
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e.symm (c.curve t) (curveVelocity (I := 𝓘(ℝ, V)) c.curve t))
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e.symm (c.curve t) (curveVelocity (I := 𝓘(ℝ, V)) c.curve t)) < 0 := by
        have hpair := hι.isometry.2.2 (e.symm (c.curve t)) (mem_univ _)
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e.symm (c.curve t) (curveVelocity (I := 𝓘(ℝ, V)) c.curve t))
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e.symm (c.curve t) (curveVelocity (I := 𝓘(ℝ, V)) c.curve t))
        rw [inverse_tangent_apply hι.isometry htgt, e.right_inv htgt] at hpair
        rw [← hpair]; exact (hc.2 t ht).1
      have hfut : D₁.metric.form (e.symm (c.curve t)) (D₁.orient.field (e.symm (c.curve t)))
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e.symm (c.curve t) (curveVelocity (I := 𝓘(ℝ, V)) c.curve t)) < 0 := by
        have hS_inv : D₁.metric.FutureCausalAt (D₁.orient.field (e.symm (c.curve t)))
            (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e.symm (c.curve t) (D₂.orient.field (c.curve t))) := by
          refine ⟨?_, (hpres_inv (c.curve t) htgt).le⟩
          have hpair := hι.isometry.2.2 (e.symm (c.curve t)) (mem_univ _)
            (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e.symm (c.curve t) (D₂.orient.field (c.curve t)))
            (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e.symm (c.curve t) (D₂.orient.field (c.curve t)))
          rw [inverse_tangent_apply hι.isometry htgt, e.right_inv htgt] at hpair
          rw [← hpair]; exact (D₂.orient.timelike _).le
        have hpair := hι.isometry.2.2 (e.symm (c.curve t)) (mem_univ _)
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e.symm (c.curve t) (D₂.orient.field (c.curve t)))
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e.symm (c.curve t) (curveVelocity (I := 𝓘(ℝ, V)) c.curve t))
        rw [inverse_tangent_apply hι.isometry htgt, inverse_tangent_apply hι.isometry htgt, e.right_inv htgt] at hpair
        have hneg : D₁.metric.form (e.symm (c.curve t))
            (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e.symm (c.curve t) (D₂.orient.field (c.curve t)))
            (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e.symm (c.curve t) (curveVelocity (I := 𝓘(ℝ, V)) c.curve t)) < 0 := by
          rw [← hpair]; exact (hc.2 t ht).2
        by_contra hge; push Not at hge
        have hnonpos := D₁.metric.future_pair_nonpos (D₁.orient.timelike _) hS_inv
          (v := -(mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e.symm (c.curve t) (curveVelocity (I := 𝓘(ℝ, V)) c.curve t)))
          ⟨by simpa [map_neg] using hnorm.le, by rw [map_neg]; linarith⟩
        rw [map_neg] at hnonpos; linarith
      exact ⟨hnorm, hfut⟩
  obtain ⟨x, y, hx, hy, hxy⟩ := haux h Relation.ReflTransGen.refl Relation.ReflTransGen.refl
  rw [hι.openEmbedding.injective hx, hι.openEmbedding.injective hy] at hxy
  exact hxy

/-- Exact preservation and reflection of the causal relation under a Cauchy-fixing embedding. -/
theorem IsCauchyFixingEmbedding.causal_iff
    {D₁ : GHDevelopment.{uM₁, uX, uS, uV} a V} {D₂ : GHDevelopment.{uM₂, uX, uS, uV} a V}
    {ι : D₁.M → D₂.M} (hι : IsCauchyFixingEmbedding D₁ D₂ ι) (p q : D₁.M) :
    D₁.orient.Causal p q ↔ D₂.orient.Causal (ι p) (ι q) := by
  refine ⟨image_causal_imp hι, fun h => ?_⟩
  let e := hι.openEmbedding.toOpenPartialHomeomorph ι
  have haux {u v : D₂.M} (huv : D₂.orient.Causal u v)
      (hpu : D₂.orient.Causal (ι p) u) (hvq : D₂.orient.Causal v (ι q)) :
      ∃ x y : D₁.M, ι x = u ∧ ι y = v ∧ D₁.orient.Causal x y := by
    induction huv with
    | refl =>
      obtain ⟨x, hx⟩ := hι.causalDiamond_subset_range ⟨hpu, hvq⟩
      exact ⟨x, x, hx, hx, Relation.ReflTransGen.refl⟩
    | @tail w z hpw hwz ih =>
      obtain ⟨x, y, hx, hy, hxy⟩ := ih ((Relation.ReflTransGen.single hwz).trans hvq)
      obtain ⟨c, hc⟩ := hwz
      have hpu_w : D₂.orient.Causal (ι p) w := hpu.trans hpw
      obtain ⟨z₁, hz₁⟩ := hι.causalDiamond_subset_range ⟨hpu_w.trans (Relation.ReflTransGen.single ⟨c, hc⟩), hvq⟩
      let hc' : SmoothCurvePiece 𝓘(ℝ, V) (ι y) (ι z₁) :=
        { start := c.start, finish := c.finish, ordered := c.ordered, curve := c.curve
          start_eq := c.start_eq.trans hy.symm, finish_eq := c.finish_eq.trans hz₁.symm, smooth := c.smooth }
      have hin (t : ℝ) (ht : t ∈ Icc c.start c.finish) : c.curve t ∈ range ι := by
        have h1 : D₂.orient.Causal (ι y) (c.curve t) := by
          by_cases hts : t = c.start
          · rw [hts, c.start_eq, hy]; exact Relation.ReflTransGen.refl
          · exact Relation.ReflTransGen.single ⟨{
              start := c.start, finish := t, ordered := lt_of_le_of_ne ht.1 (Ne.symm hts)
              curve := c.curve, start_eq := c.start_eq.trans hy.symm, finish_eq := rfl
              smooth := fun s hs => c.smooth s ⟨hs.1, hs.2.trans ht.2⟩ },
              fun s hs => hc s ⟨hs.1, hs.2.trans ht.2⟩⟩
        have h2 : D₂.orient.Causal (c.curve t) (ι z₁) := by
          by_cases htf : t = c.finish
          · rw [htf, c.finish_eq, hz₁]; exact Relation.ReflTransGen.refl
          · exact Relation.ReflTransGen.single ⟨{
              start := t, finish := c.finish, ordered := lt_of_le_of_ne ht.2 htf
              curve := c.curve, start_eq := rfl, finish_eq := c.finish_eq.trans hz₁.symm
              smooth := fun s hs => c.smooth s ⟨ht.1.trans hs.1, hs.2⟩ },
              fun s hs => hc s ⟨ht.1.trans hs.1, hs.2⟩⟩
        exact hι.causalDiamond_subset_range ⟨(hy.symm ▸ hpu_w).trans h1, h2.trans (hz₁.symm ▸ hvq)⟩
      obtain ⟨c₁, hc₁_eq, hs₁, hf₁, hv₁⟩ := pullback_piece hι hc' (fun t ht => hin t ht)
      refine ⟨x, z₁, hx, hz₁, hxy.tail ⟨c₁, fun t ht => ?_⟩⟩
      rw [hs₁, hf₁] at ht
      rw [hv₁ t ht, hc₁_eq t]
      dsimp only [hc'] at ht ⊢
      have htgt : c.curve t ∈ e.target := by rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]; exact hin t ht
      have hres := localIsometry_preserves_futureCausal (localIsometry_symm hι.isometry)
        (hι.preserves_orient.inverse hι.isometry) htgt (hc t ht).1
      refine ⟨hres, fun hz => ?_⟩
      have hback := congrArg (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e (e.symm (c.curve t))) hz
      rw [inverse_tangent_apply hι.isometry (by rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]; exact hin t ht), map_zero] at hback
      exact (hc t ht).2 hback
  obtain ⟨x, y, hx, hy, hxy⟩ := haux h Relation.ReflTransGen.refl Relation.ReflTransGen.refl
  rw [hι.openEmbedding.injective hx, hι.openEmbedding.injective hy] at hxy
  exact hxy

/-- Exact image of causal diamonds under a Cauchy-fixing embedding. -/
theorem IsCauchyFixingEmbedding.image_causalDiamond
    {D₁ : GHDevelopment.{uM₁, uX, uS, uV} a V} {D₂ : GHDevelopment.{uM₂, uX, uS, uV} a V}
    {ι : D₁.M → D₂.M} (hι : IsCauchyFixingEmbedding D₁ D₂ ι) (p q : D₁.M) :
    ι '' D₁.orient.causalDiamond p q = D₂.orient.causalDiamond (ι p) (ι q) := by
  ext y; constructor
  · rintro ⟨x, ⟨hpx, hxq⟩, rfl⟩
    exact ⟨(hι.causal_iff p x).1 hpx, (hι.causal_iff x q).1 hxq⟩
  · intro hy
    obtain ⟨x, rfl⟩ := hι.causalDiamond_subset_range hy
    exact ⟨x, ⟨(hι.causal_iff p x).2 hy.1, (hι.causal_iff x q).2 hy.2⟩, rfl⟩

/-- Exact image of `J⁻(q) ∩ J⁺(A₁)` under a Cauchy-fixing embedding. -/
theorem IsCauchyFixingEmbedding.image_causalPast_inter_cauchyFuture
    {D₁ : GHDevelopment.{uM₁, uX, uS, uV} a V} {D₂ : GHDevelopment.{uM₂, uX, uS, uV} a V}
    {ι : D₁.M → D₂.M} (hι : IsCauchyFixingEmbedding D₁ D₂ ι) (q : D₁.M) :
    ι '' (D₁.orient.causalPast {q} ∩ D₁.orient.causalFuture (range D₁.marking.map)) =
      D₂.orient.causalPast {ι q} ∩ D₂.orient.causalFuture (range D₂.marking.map) := by
  have hA_eq := cauchy_image_eq_range hι
  ext y; constructor
  · rintro ⟨x, ⟨⟨b, hb, hxq⟩, a₁, ha₁, ha₁x⟩, rfl⟩
    rw [mem_singleton_iff] at hb; subst hb
    exact ⟨⟨ι b, rfl, (hι.causal_iff x b).1 hxq⟩, ι a₁, hA_eq ▸ ⟨a₁, ha₁, rfl⟩, (hι.causal_iff a₁ x).1 ha₁x⟩
  · intro hy
    obtain ⟨x, rfl⟩ := hι.causalPast_inter_cauchyFuture_subset_range q hy
    obtain ⟨b, hb, hxq⟩ := hy.1
    rw [mem_singleton_iff] at hb; subst hb
    obtain ⟨a₂, ha₂, ha₂x⟩ := hy.2
    rw [← hA_eq] at ha₂; obtain ⟨a₁, ha₁, rfl⟩ := ha₂
    exact ⟨x, ⟨⟨q, rfl, (hι.causal_iff x q).2 hxq⟩, a₁, ha₁, (hι.causal_iff a₁ x).2 ha₂x⟩, rfl⟩

/-- Exact preservation of the Lorentzian time separation under a Cauchy-fixing embedding. -/
theorem IsCauchyFixingEmbedding.timeSeparation_eq
    {D₁ : GHDevelopment.{uM₁, uX, uS, uV} a V} {D₂ : GHDevelopment.{uM₂, uX, uS, uV} a V}
    {ι : D₁.M → D₂.M} (hι : IsCauchyFixingEmbedding D₁ D₂ ι) (p q : D₁.M) :
    GeodesicExponential.timeSeparation D₁.orient p q = GeodesicExponential.timeSeparation D₂.orient (ι p) (ι q) := by
  let e := hι.openEmbedding.toOpenPartialHomeomorph ι
  have hfwd {x y : D₁.M} (P : D₁.orient.CausalChainWithin univ x y) :
      ∃ Q : D₂.orient.CausalChainWithin univ (ι x) (ι y), Q.length = P.length := by
    induction P with
    | nil _ => exact ⟨.nil (ι _) (mem_univ (ι _)), by simp [TimeOrientation.CausalChainWithin.length]⟩
    | snoc prev c hc _ ih =>
      obtain ⟨Q, hQ⟩ := ih
      let c' : SmoothCurvePiece 𝓘(ℝ, V) (ι _) (ι _) :=
        { start := c.start, finish := c.finish, ordered := c.ordered
          curve := ι ∘ c.curve, start_eq := congrArg ι c.start_eq, finish_eq := congrArg ι c.finish_eq
          smooth := fun t ht => (hι.isometry.1.contMDiffAt (e.open_source.mem_nhds (mem_univ _))).comp t (c.smooth t ht) }
      have hc' : c'.IsFutureCausal D₂.orient := fun t ht => by
        have hd_ι := (hι.isometry.1.contMDiffAt (e.open_source.mem_nhds (mem_univ (c.curve t)))).mdifferentiableAt (by simp)
        have hd_c := (c.smooth t ht).mdifferentiableAt (by simp)
        have hch := mfderiv_comp_apply t hd_ι hd_c ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) t)
        change D₂.metric.FutureCausalAt _ (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) ((e : D₁.M → D₂.M) ∘ c.curve) t ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) t)) ∧ _
        rw [hch]
        refine ⟨localIsometry_preserves_futureCausal hι.isometry hι.preserves_orient (mem_univ _) (hc t ht).1, fun hz => ?_⟩
        have hzero := congrArg (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e.symm (e (c.curve t))) hz
        have hvel_eq : curveVelocity (I := 𝓘(ℝ, V)) c'.curve t =
            mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e (c.curve t) (curveVelocity (I := 𝓘(ℝ, V)) c.curve t) := hch
        rw [hvel_eq, forward_inverse_tangent_apply hι.isometry (mem_univ _), map_zero] at hzero
        exact (hc t ht).2 hzero
      have hlen : c'.properTime D₂.metric = c.properTime D₁.metric := by
        unfold SmoothCurvePiece.properTime
        refine intervalIntegral.integral_congr fun t ht => ?_
        have ht' : t ∈ Icc c.start c.finish := by rwa [uIcc_of_le c.ordered.le] at ht
        have hd_ι := (hι.isometry.1.contMDiffAt (e.open_source.mem_nhds (mem_univ (c.curve t)))).mdifferentiableAt (by simp)
        have hd_c := (c.smooth t ht').mdifferentiableAt (by simp)
        have hch := mfderiv_comp_apply t hd_ι hd_c (1 : ℝ)
        change Real.sqrt (-(D₂.metric.form (e (c.curve t))
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) ((e : D₁.M → D₂.M) ∘ c.curve) t (1 : ℝ))
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) ((e : D₁.M → D₂.M) ∘ c.curve) t (1 : ℝ)))) = _
        rw [hch, hι.isometry.2.2 (c.curve t) (mem_univ _)]; rfl
      exact ⟨.snoc Q c' hc' (fun _ _ => mem_univ _), by simp [TimeOrientation.CausalChainWithin.length, hQ, hlen]⟩
  have hbwd {u v : D₂.M} (Q : D₂.orient.CausalChainWithin univ u v)
      (hpu : D₂.orient.Causal (ι p) u) (hvq : D₂.orient.Causal v (ι q)) :
      ∃ (x y : D₁.M) (P : D₁.orient.CausalChainWithin univ x y), ι x = u ∧ ι y = v ∧ P.length = Q.length := by
    induction Q with
    | nil _ =>
      obtain ⟨x, hx⟩ := hι.causalDiamond_subset_range ⟨hpu, hvq⟩
      exact ⟨x, x, .nil x (mem_univ x), hx, hx, by simp [TimeOrientation.CausalChainWithin.length]⟩
    | @snoc w z prev c hc _ ih =>
      have hc_w : D₂.orient.Causal w z := Relation.ReflTransGen.single ⟨c, hc⟩
      have hprev_c : D₂.orient.Causal u w :=
        Relation.ReflTransGen.mono (fun _ _ ⟨c₀, hc₀, _⟩ => ⟨c₀, hc₀⟩) _ _ prev.causalWithin.2
      obtain ⟨x, y, P, hx, hy, hP⟩ := ih (hc_w.trans hvq)
      obtain ⟨z₁, hz₁⟩ := hι.causalDiamond_subset_range ⟨(hpu.trans hprev_c).trans hc_w, hvq⟩
      let hc' : SmoothCurvePiece 𝓘(ℝ, V) (ι y) (ι z₁) :=
        { start := c.start, finish := c.finish, ordered := c.ordered, curve := c.curve
          start_eq := c.start_eq.trans hy.symm, finish_eq := c.finish_eq.trans hz₁.symm, smooth := c.smooth }
      have hin (t : ℝ) (ht : t ∈ Icc c.start c.finish) : c.curve t ∈ range ι := by
        have h1 : D₂.orient.Causal (ι y) (c.curve t) := by
          by_cases hts : t = c.start
          · rw [hts, c.start_eq, hy]; exact Relation.ReflTransGen.refl
          · exact Relation.ReflTransGen.single ⟨{
              start := c.start, finish := t, ordered := lt_of_le_of_ne ht.1 (Ne.symm hts)
              curve := c.curve, start_eq := c.start_eq.trans hy.symm, finish_eq := rfl
              smooth := fun s hs => c.smooth s ⟨hs.1, hs.2.trans ht.2⟩ },
              fun s hs => hc s ⟨hs.1, hs.2.trans ht.2⟩⟩
        have h2 : D₂.orient.Causal (c.curve t) (ι z₁) := by
          by_cases htf : t = c.finish
          · rw [htf, c.finish_eq, hz₁]; exact Relation.ReflTransGen.refl
          · exact Relation.ReflTransGen.single ⟨{
              start := t, finish := c.finish, ordered := lt_of_le_of_ne ht.2 htf
              curve := c.curve, start_eq := rfl, finish_eq := c.finish_eq.trans hz₁.symm
              smooth := fun s hs => c.smooth s ⟨ht.1.trans hs.1, hs.2⟩ },
              fun s hs => hc s ⟨ht.1.trans hs.1, hs.2⟩⟩
        have hpu_y : D₂.orient.Causal (ι p) (ι y) := by rw [hy]; exact hpu.trans hprev_c
        have hz₁_q : D₂.orient.Causal (ι z₁) (ι q) := by rw [hz₁]; exact hvq
        exact hι.causalDiamond_subset_range ⟨hpu_y.trans h1, h2.trans hz₁_q⟩
      obtain ⟨c₁, hc₁_eq, hs₁, hf₁, hv₁⟩ := pullback_piece hι hc' hin
      have hc₁_fut : c₁.IsFutureCausal D₁.orient := fun t ht => by
        rw [hs₁, hf₁] at ht; rw [hv₁ t ht, hc₁_eq t]
        have htgt : c.curve t ∈ e.target := by rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]; exact hin t ht
        refine ⟨localIsometry_preserves_futureCausal (localIsometry_symm hι.isometry)
          (hι.preserves_orient.inverse hι.isometry) htgt (hc t ht).1, fun hz => ?_⟩
        have hback := congrArg (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e (e.symm (c.curve t))) hz
        rw [inverse_tangent_apply hι.isometry (by rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]; exact hin t ht), map_zero] at hback
        exact (hc t ht).2 hback
      have hlen : c₁.properTime D₁.metric = c.properTime D₂.metric := by
        unfold SmoothCurvePiece.properTime
        rw [hs₁, hf₁]
        refine intervalIntegral.integral_congr fun t ht => ?_
        have ht' : t ∈ Icc c.start c.finish := by rwa [uIcc_of_le c.ordered.le] at ht
        rw [hv₁ t ht', hc₁_eq t]
        have hpair := hι.isometry.2.2 (e.symm (c.curve t)) (mem_univ _)
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e.symm (c.curve t) (curveVelocity (I := 𝓘(ℝ, V)) c.curve t))
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e.symm (c.curve t) (curveVelocity (I := 𝓘(ℝ, V)) c.curve t))
        rw [inverse_tangent_apply hι.isometry (by rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]; exact hin t ht'), e.right_inv (by rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]; exact hin t ht')] at hpair
        rw [← hpair]
      exact ⟨x, z₁, .snoc P c₁ hc₁_fut (fun _ _ => mem_univ _), hx, hz₁,
        by simp [TimeOrientation.CausalChainWithin.length, hP, hlen]⟩
  unfold GeodesicExponential.timeSeparation
  congr 1; ext l; constructor
  · rintro ⟨P, rfl⟩; obtain ⟨Q, hQ⟩ := hfwd P; exact ⟨Q, by rw [hQ]⟩
  · rintro ⟨Q, rfl⟩
    obtain ⟨x, y, P, hx, hy, hP⟩ := hbwd Q Relation.ReflTransGen.refl Relation.ReflTransGen.refl
    have hx' := hι.openEmbedding.injective hx
    have hy' := hι.openEmbedding.injective hy
    subst hx'; subst hy'
    exact ⟨P, by rw [hP]⟩

/-- Uniqueness of Cauchy-fixing time-oriented isometric embeddings between
connected globally hyperbolic developments of a nonempty initial manifold. -/
theorem IsCauchyFixingEmbedding.unique [Nonempty S]
    (hdim : Module.finrank ℝ (ℝ × X) = Module.finrank ℝ V)
    {D₁ : GHDevelopment.{uM₁, uX, uS, uV} a V} {D₂ : GHDevelopment.{uM₂, uX, uS, uV} a V}
    {ι₁ ι₂ : D₁.M → D₂.M}
    (h₁ : IsCauchyFixingEmbedding D₁ D₂ ι₁) (h₂ : IsCauchyFixingEmbedding D₁ D₂ ι₂) :
    ι₁ = ι₂ := by
  let s₀ : S := Classical.choice ‹Nonempty S›
  let e₁ := h₁.openEmbedding.toOpenPartialHomeomorph ι₁
  let e₂ := h₂.openEmbedding.toOpenPartialHomeomorph ι₂
  have hd := mfderiv_eq_of_fixes_marking_normal hdim h₁.isometry h₂.isometry s₀
    (mem_univ _) (mem_univ _) h₁.fixes_marking h₂.fixes_marking (h₁.fixes_normal s₀) (h₂.fixes_normal s₀)
  have heq_on := localIsometry_agrees_on_preconnected h₁.isometry h₂.isometry
    isOpen_univ isPreconnected_univ Subset.rfl Subset.rfl (mem_univ (D₁.marking.map s₀))
    ((h₁.fixes_marking s₀).trans (h₂.fixes_marking s₀).symm) hd
  exact funext fun x => heq_on (mem_univ x)

/-- Mutual Cauchy-fixing embeddings between connected globally hyperbolic developments
are automatically mutually inverse global isometries. -/
theorem IsCauchyFixingEmbedding.isMaximal_of_mutual_embeddings [Nonempty S]
    (hdim : Module.finrank ℝ (ℝ × X) = Module.finrank ℝ V)
    {D₁ : GHDevelopment.{uM₁, uX, uS, uV} a V} {D₂ : GHDevelopment.{uM₂, uX, uS, uV} a V}
    {ι₁ : D₁.M → D₂.M} {ι₂ : D₂.M → D₁.M}
    (h₁ : IsCauchyFixingEmbedding D₁ D₂ ι₁) (h₂ : IsCauchyFixingEmbedding D₂ D₁ ι₂) :
    IsCauchyFixingIsometry D₁ D₂ ι₁ := by
  have hright : ι₁ ∘ ι₂ = _root_.id :=
    IsCauchyFixingEmbedding.unique hdim (h₂.comp h₁) (IsCauchyFixingEmbedding.id D₂)
  exact ⟨h₁, fun y => ⟨ι₂ y, congrFun hright y⟩⟩

end EmbeddingRigidity

end

end TruthMines.Core.Geometry.Lorentzian.MGHD
