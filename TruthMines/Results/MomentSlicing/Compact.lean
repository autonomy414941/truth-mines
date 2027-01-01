module

public import TruthMines.Results.MomentSlicing.Statement
public import TruthMines.Results.MomentSlicing.Geometric

/-!
# Simultaneous weak estimate on the truncated laws
-/

@[expose] public section

open TruthMines.Core.MeasureTheory.WeakMoment

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.MomentSlicing

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing

lemma local_ge : 1 ≤ localConstant :=
  one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) inflation_ge) (one_le_pow₀ rate_ge)

lemma local_absorb {s : ℝ} (hs : 1 < s) :
    72 * inflation * rateConstant^(⌈s⌉₊+2) ≤ localConstant^s := by
  have ha := zero_le_one.trans inflation_ge
  have hr := zero_le_one.trans rate_ge
  rw [localConstant,Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast rateConstant 4, ← Real.rpow_mul hr,← Real.rpow_natCast]
  refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le rate_ge ?_) (by positivity) (by positivity)
  · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (show (1:ℝ) ≤ 72 * inflation by linarith [inflation_ge]) hs.le
  push_cast
  linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ s)]

variable {d m k : ℕ} {q s t D : ℝ}

lemma target_integral (hk : 0 < k) (ht : 0 < t)
    (γ : Measure (Disk d × Disk d)) [IsProbabilityMeasure γ] :
    t^(k+1) * γ.real {z | t ≤ dist z.1 z.2} ≤ ∫ z, (target hk ht).cost (dist z.1 z.2) ∂γ := by
  let P := target hk ht
  have he : 0 ≤ᵐ[γ] (P.test d) := ae_of_all _ fun _ => P.cost_nn dist_nonneg
  refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg he
    (compact_int (P.test d).continuous) (t^(k+1)))
  exact mul_le_mul_of_nonneg_left (measureReal_mono (fun _ hz =>
    target_above hk ht hz)) (by positivity)

lemma normalize_target (hs : 1 < s) (hq : 1 < q) (hD : 0 ≤ D) (ht : 0 < t) (T : ℝ)
    (h : t^(⌈s⌉₊+1) * T ≤ 3 * (coefficient (⌈s⌉₊+2) D *
      (t^(⌈s⌉₊+1)/t^s * (4 * lossFactor q)))) :
    t^s * T ≤ localConstant^s * lossFactor q * D := by
  have hq' := zero_le_one.trans (loss_ge hq)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < t^(⌈s⌉₊+1)/t^s)
  rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  refine h.trans ((le_of_eq ?_).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (local_absorb hs) hq') hD)
    (by positivity : 0 ≤ t^(⌈s⌉₊+1)/t^s)))
  unfold coefficient
  ring

theorem AtScales.weak [NeZero d] {A : Convolver d} {μ ν : Measure (Disk d)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hprice : AtScales A μ ν s D) (hs : 1 < s) (hq : 1 < q) (hloss : (q-1)/(q+1) ≤ s-1) :
    ∃ γ : Measure (Disk d × Disk d), IsProbabilityMeasure γ ∧
      γ.fst = μ ∧ γ.snd = ν ∧
      Weak γ (fun z => dist z.1 z.2) s (localConstant ^ s * lossFactor q * D) := by
  obtain ⟨γ,hγ,hl,hr,he⟩ := compact_plan hprice ⌈s⌉₊
  refine ⟨γ,hγ,hl,hr,fun t ht => ?_⟩
  have hk := Nat.ceil_pos.mpr (zero_lt_one.trans hs)
  have hp := loss_ge hq
  refine normalize_target hs hq hprice.nn ht _ ((target_integral hk ht γ).trans ?_)
  exact he _ _ (by positivity) (target_funded hq hloss hk (Nat.le_ceil _) ht)

variable [NeZero d] {V : Submodule ℝ (Space d)} {μ ν : Measure (Space d)}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {M L : ℝ}

theorem compact_weak (hm : 0 < m) (hd : m < d) (hv : Module.finrank ℝ V = m)
    (hq : 1 < q) (hμ : Tails μ q M) (hν : Tails ν q M) (hL : 0 < L)
    (hB : Balanced m q M (average μ ν V) L) :
    ∃ γ : Measure (Disk d × Disk d), IsProbabilityMeasure γ ∧
      γ.fst = trunc μ L ∧ γ.snd = trunc ν L ∧
      Weak γ (fun z => dist z.1 z.2) (critical m q)
        (localConstant ^ critical m q * lossFactor q * (M/L^q)) := by
  obtain ⟨_,A,hinv⟩ := local_inverse hm hd V hv
  have he : AtScales A.convolver (trunc μ L) (trunc ν L) (critical m q) (M/L^q) :=
    ⟨div_nonneg (Weak.nonneg hμ) (by positivity),fun i _ _ => price hinv hq hμ hν hL hB i⟩
  exact he.weak (critical_gt hm hq) hq (critical_gap hm hq)

end TruthMines.MomentSlicing
