module

public import TruthMines.Results.MomentSlicing.Statement
public import TruthMines.Results.MomentSlicing.PlanTails

/-!
# From truncated laws to the full weak bound
-/

@[expose] public section

open TruthMines.Core.MeasureTheory.WeakMoment

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.MomentSlicing

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing

variable {d m : ℕ} {L t s q M : ℝ} {μ ν : Measure (Space d)}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma lower_power {T : ℝ} (h : t^q * T ≤ 2 * 2^q * M) (hM : 0 ≤ M) (hL : 0 < L)
    (ht : 2*L ≤ t) (hs : s < q) :
    t^s * T ≤ 2 * 2^s * M * L^(s-q) := by
  have ht' : 0 < t := by linarith
  calc
    _ = t^q * T * t^(s-q) := by rw [Real.rpow_sub ht', div_eq_mul_inv]; field_simp
    _ ≤ 2 * 2^q * M * (2*L)^(s-q) := by
      exact mul_le_mul h (Real.rpow_le_rpow_of_nonpos (by positivity) ht (by linarith))
        (by positivity) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num) hL.le,Real.rpow_sub (by norm_num : (0:ℝ) < 2)]
      field_simp

lemma upper_power {T : ℝ} (h : L^q * T ≤ M) (hL : 0 < L)
    (ht : 0 < t) (hu : t ≤ 2*L) (hs : 1 < s) (hT : 0 ≤ T) :
    t^s * T ≤ 2^s * M * L^(s-q) := by
  calc
    _ ≤ (2*L)^s * T :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht.le hu (by linarith)) hT
    _ = 2^s * (L^q * T) * L^(s-q) := by
      rw [Real.mul_rpow (by norm_num) hL.le,Real.rpow_sub hL]
      field_simp
    _ ≤ _ := by gcongr

lemma global_ge : 1 ≤ globalConstant :=
  one_le_mul_of_one_le_of_one_le (by norm_num) local_ge

lemma absorption (hs : 1 < s) (hq : 1 < q) :
    localConstant^s * lossFactor q + 2 * 2^s ≤ globalConstant^s * lossFactor q := by
  have hc : 1 ≤ localConstant^s := Real.one_le_rpow local_ge (by linarith)
  have he := one_le_mul_of_one_le_of_one_le hc (loss_ge hq)
  have hp : (2:ℝ) ≤ 2^s := by simpa using Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num) hs.le
  have hf : (2:ℝ)*2^s ≤ 4^s := by
    conv_rhs => rw [show (4:ℝ) = 2*2 by norm_num,Real.mul_rpow (by norm_num) (by norm_num)]
    exact mul_le_mul_of_nonneg_right hp (by positivity)
  have ho : (1:ℝ) ≤ 4^s := Real.one_le_rpow (by norm_num) (by linarith)
  rw [globalConstant,Real.mul_rpow (by norm_num) (zero_le_one.trans local_ge),mul_assoc]
  refine le_trans (b := (1+2*2^s)*(localConstant^s * lossFactor q)) (by nlinarith) ?_
  refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans he)
  rw [show (8:ℝ) = 2*4 by norm_num,Real.mul_rpow (by norm_num) (by norm_num)]
  nlinarith

variable [NeZero d] {γ : Measure (Disk d × Disk d)} [IsProbabilityMeasure γ]

lemma lift_weak {u : ℝ} (hq : 1 < u) (hs : 1 < s) (hsq : s < q) (hμ : Tails μ q M)
    (hν : Tails ν q M) (hL : 0 < L) (hl : γ.fst = trunc μ L) (hr : γ.snd = trunc ν L)
    (he : Weak γ (fun z => dist z.1 z.2) s (localConstant ^ s * lossFactor u * (M/L^q))) :
    Weak (liftPlan μ ν L γ) (fun z => dist z.1 z.2) s
      (globalConstant^s * lossFactor u * M * L^(s-q)) := by
  have hM := Weak.nonneg hμ
  intro t ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (absorption hs hq) hM) (Real.rpow_nonneg hL.le (s-q)))
  rcases le_total t (2*L) with hu|hu
  · have hc := mul_le_mul_of_nonneg_left (he (t/L) (by positivity)) (Real.rpow_nonneg hL.le s)
    rw [← mul_assoc,← Real.mul_rpow hL.le (by positivity),mul_div_cancel₀ _ hL.ne'] at hc
    have ha := upper_power (hμ _ hL) hL ht hu hs measureReal_nonneg
    have hb := upper_power (hν _ hL) hL ht hu hs measureReal_nonneg
    refine (mul_le_mul_of_nonneg_left (lifted_tail hL hl hr t) (Real.rpow_nonneg ht.le s)).trans ?_
    rw [mul_add,mul_add]
    refine (add_le_add hc (add_le_add ha hb)).trans_eq ?_
    rw [Real.rpow_sub hL]
    ring
  have hd := distance_tail hμ hν (lift_left μ ν L γ hl) (lift_right μ ν L γ hr)
  refine (lower_power (hd t ht) hM hL hu hsq).trans ?_
  have hq' := zero_le_one.trans (loss_ge hq)
  have ho := zero_le_one.trans local_ge
  gcongr
  exact le_add_of_nonneg_left (by positivity)

theorem arbitrary_radius {V : Submodule ℝ (Space d)} (hm : 0 < m) (hd : m < d)
    (hv : Module.finrank ℝ V = m) (hq : 1 < q) (hμ : Tails μ q M) (hν : Tails ν q M)
    (hL : 0 < L) (hB : Balanced m q M (average μ ν V) L) :
    ∃ η : Measure (Space d × Space d), IsProbabilityMeasure η ∧ η.fst = μ ∧ η.snd = ν ∧
      Weak η (fun z => dist z.1 z.2) (critical m q)
        (globalConstant ^ critical m q * lossFactor q * M * L^(critical m q-q)) := by
  obtain ⟨γ,hγ,hl,hr,he⟩ := compact_weak hm hd hv hq hμ hν hL hB
  exact ⟨_,lift_prob ..,lift_left μ ν L γ hl,lift_right μ ν L γ hr,
    lift_weak hq (critical_gt hm hq) (critical_lt m hq) hμ hν hL hl hr he⟩

end TruthMines.MomentSlicing
