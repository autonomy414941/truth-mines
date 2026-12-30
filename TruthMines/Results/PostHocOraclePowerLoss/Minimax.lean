module

public import TruthMines.Results.PostHocOraclePowerLoss.Experiments
public import TruthMines.Results.PostHocOraclePowerLoss.PowerBound
public import TruthMines.Results.PostHocOraclePowerLoss.ThreePoint
public import TruthMines.Results.PostHocOraclePowerLoss.SmoothPower

/-! # Exact minimax cost of choosing a significance level post hoc -/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff

namespace TruthMines.Results.PostHocOraclePowerLoss

open TruthMines.Core.Probability.NeymanPearson

/-- On any observation space one score controls every offered level, including menus
with unattained endpoints. -/
theorem optimalLoss_le_endpoints {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hQP : Q ≪ P)
    {A : Set ℝ} (hne : A.Nonempty) (hA : A ⊆ Ioc 0 1) :
    optimalLoss A P Q ≤ (1 - sInf A / sSup A) / 4 := by
  have hbelow : BddBelow A := ⟨0, fun _ hj => (hA hj).1.le⟩
  have habove : BddAbove A := ⟨1, fun _ hj => (hA hj).2⟩
  obtain ⟨j, hj⟩ := hne
  have hjb := le_csSup habove hj
  obtain ⟨E, hE, H⟩ := measure_upper P Q hQP
    (le_csInf ⟨j, hj⟩ (fun _ hi => (hA hi).1.le))
    ((csInf_le hbelow hj).trans hjb) ((hA hj).1.trans_le hjb)
    (csSup_le ⟨j, hj⟩ fun _ hi => (hA hi).2)
  apply (optimalLoss_le ⟨j, hj⟩ hA hE).trans
  unfold menuLoss
  refine csSup_le (Nonempty.image _ ⟨j, hj⟩) ?_
  rintro _ ⟨α, hα, rfl⟩
  exact H α (hA hα).1 (csInf_le hbelow hα) (le_csSup habove hα)

private lemma upperBound_all {A : Set ℝ} (hne : A.Nonempty) (hA : A ⊆ Ioc 0 1) :
    (1 - sInf A / sSup A) / 4 ∈ upperBounds (experimentLosses A) := by
  rintro _ ⟨Ω, m, P, Q, hp, hq, _, hqp, rfl⟩
  exact optimalLoss_le_endpoints P Q hqp hne hA

private lemma all_nonneg {A : Set ℝ} (hne : A.Nonempty) (hA : A ⊆ Ioc 0 1) :
    (0 : ℝ) ∈ lowerBounds (experimentLosses A) := by
  rintro _ ⟨Ω, m, P, Q, hp, hq, _, _, rfl⟩
  exact optimalLoss_nonneg hne hA

private lemma pair_le_optimal {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure Q] {A : Set ℝ} (hA : A ⊆ Ioc 0 1) {l h c : ℝ}
    (hl : l ∈ A) (hh : h ∈ A)
    (H : ∀ E, IsScore P E →
      c ≤ max (oracle P Q l - power Q E l) (oracle P Q h - power Q E h)) :
    c ≤ optimalLoss A P Q :=
  le_optimalLoss fun E hE => (H E hE).trans
    (max_le (regret_le_menuLoss hA hE hl) (regret_le_menuLoss hA hE hh))

/-- The three-observation lower bounds exhaust the minimax constant. -/
theorem threePoint_isLUB {A : Set ℝ} (hne : A.Nonempty) (hA : A ⊆ Ioc 0 1) :
    IsLUB (threePointLosses A) ((1 - sInf A / sSup A) / 4) := by
  refine ⟨fun _ hx => upperBound_all hne hA (threePoint_subset A hx), ?_⟩
  intro c hc
  obtain ⟨v, hv⟩ := threePoint_nonempty A
  refine sharp_of_pair_bounds hne hA ((all_nonneg hne hA (threePoint_subset A hv)).trans (hc hv)) ?_
  intro l hl h hh hlh η hη
  obtain ⟨P,Q,hp,hq,hpq,hqp,H⟩ := finite_lower (hA hl).1 hlh (hA hh).2 hη.1 hη.2
  exact (pair_le_optimal hA hl hh H).trans (hc ⟨P,Q,hp,hq,hpq,hqp,rfl⟩)

/-- The same lower bounds hold under a uniform null with smooth positive strictly
decreasing alternative densities. -/
theorem smooth_isLUB {A : Set ℝ} (hne : A.Nonempty) (hA : A ⊆ Ioc 0 1) :
    IsLUB (smoothLosses A) ((1 - sInf A / sSup A) / 4) := by
  have memSmooth (f : ℝ → ℝ) (hs : ContDiff ℝ ∞ f) (ha : StrictAnti f)
      (hp : ∀ x, 0 < f x) (hi : Integrable f unitLaw) (hn : ∫ x, f x ∂unitLaw = 1) :
      optimalLoss A unitLaw (unitLaw.withDensity fun x => ENNReal.ofReal (f x)) ∈ smoothLosses A := by
    obtain ⟨hq,hpq,hqp⟩ := densityLaw_probability_equivalent hs.continuous.measurable hp hi hn
    exact ⟨f, hs.contDiffOn, ha.strictAntiOn _, fun x _ => hp x, hq, hpq, hqp, rfl⟩
  refine ⟨fun _ hx => upperBound_all hne hA (smooth_subset A hx), ?_⟩
  intro c hc
  have hc0 : 0 ≤ c := by
    obtain ⟨f,hs,ha,hp,hi,hn,_⟩ := exists_smooth_density (l := 1/2) (h := 1) (ε := 1)
      (by norm_num) (by norm_num) le_rfl zero_lt_one
    have hm := memSmooth f hs ha hp hi hn
    exact (all_nonneg hne hA (smooth_subset A hm)).trans (hc hm)
  apply sharp_of_pair_bounds hne hA hc0
  intro l hl h hh hlh η hη
  have hpos : 0 < (1-l/h)/4 :=
    div_pos (sub_pos.mpr ((div_lt_one (hA hh).1).mpr hlh)) (by norm_num)
  obtain ⟨f,hs,ha,hp,hi,hn,H⟩ := smooth_lower (hA hl).1 hlh (hA hh).2 (mul_pos hη.1 hpos)
  have hq := (densityLaw_probability_equivalent hs.continuous.measurable hp hi hn).1
  have := (pair_le_optimal hA hl hh H).trans (hc (memSmooth f hs ha hp hi hn))
  linarith

/-- Exact minimax regret for arbitrary equivalent simple laws, with both sharp
restrictions on the observation model. -/
theorem minimax_eq {A : Set ℝ} (hne : A.Nonempty) (hA : A ⊆ Ioc 0 1) :
    sSup (experimentLosses A) = (1 - sInf A / sSup A) / 4 ∧
    sSup (threePointLosses A) = (1 - sInf A / sSup A) / 4 ∧
    sSup (smoothLosses A) = (1 - sInf A / sSup A) / 4 := by
  have hf := threePoint_isLUB hne hA
  have hs := smooth_isLUB hne hA
  have ha : IsLUB (experimentLosses A) ((1 - sInf A / sSup A) / 4) := by
    refine ⟨upperBound_all hne hA, fun _ hc => hf.2 (fun _ hv => hc (threePoint_subset A hv))⟩
  exact ⟨ha.csSup_eq ((threePoint_nonempty A).mono (threePoint_subset A)),
    hf.csSup_eq (threePoint_nonempty A), hs.csSup_eq hs.nonempty⟩

end TruthMines.Results.PostHocOraclePowerLoss
