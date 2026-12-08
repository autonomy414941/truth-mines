module

public import TruthMines.PostHocOraclePowerLoss.Score

/-! # Worst-level regret and sharp constants for arbitrary menus -/

@[expose] public section

open Set MeasureTheory

namespace TruthMines.PostHocOraclePowerLoss

open TruthMines.Core.NeymanPearson

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Worst absolute power loss across the offered levels for a fixed score. -/
noncomputable def menuLoss (A : Set ℝ) (P Q : Measure Ω) (E : Ω → ℝ) : ℝ :=
  sSup ((fun α => oracle P Q α - power Q E α) '' A)

/-- The analyst chooses a single score before the level is selected. -/
noncomputable def optimalLoss (A : Set ℝ) (P Q : Measure Ω) : ℝ :=
  sInf (menuLoss A P Q '' {E | IsScore P E})

lemma zero_score (P : Measure Ω) : IsScore P (fun _ => 0) :=
  ⟨measurable_const, fun _ => le_rfl, integrable_zero _ _ _, by simp⟩

lemma power_nonneg {P Q : Measure Ω} {α : ℝ} (hα : 0 ≤ α) {E : Ω → ℝ}
    (hE : IsScore P E) : 0 ≤ power Q E α :=
  integral_nonneg fun x => le_min zero_le_one (mul_nonneg hα (hE.2.1 x))

lemma regret_nonneg {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {α : ℝ} (hα : 0 ≤ α) {E : Ω → ℝ} (hE : IsScore P E) :
    0 ≤ oracle P Q α - power Q E α := sub_nonneg.mpr (le_oracle (score_test hE hα))

lemma regret_le_menuLoss {P Q : Measure Ω} [IsProbabilityMeasure Q] {A : Set ℝ}
    (hA : A ⊆ Ioc 0 1) {E : Ω → ℝ} (hE : IsScore P E) {α : ℝ} (hα : α ∈ A) :
    oracle P Q α - power Q E α ≤ menuLoss A P Q E := by
  unfold menuLoss
  refine le_csSup ⟨1, ?_⟩ (mem_image_of_mem _ hα)
  rintro _ ⟨j, hj, rfl⟩
  have hj0 := (hA hj).1.le
  have := oracle_le (P := P) (Q := Q) hj0 (fun _ hf => test_power_le_one hf.1 hf.2.1)
  linarith [power_nonneg (Q := Q) hj0 hE]

lemma menuLoss_nonneg {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {A : Set ℝ} (hne : A.Nonempty) (hA : A ⊆ Ioc 0 1) {E : Ω → ℝ} (hE : IsScore P E) :
    0 ≤ menuLoss A P Q E := by
  obtain ⟨j, hj⟩ := hne
  exact (regret_nonneg (Q := Q) (hA hj).1.le hE).trans (regret_le_menuLoss hA hE hj)

lemma optimalLoss_le {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {A : Set ℝ} (hne : A.Nonempty) (hA : A ⊆ Ioc 0 1) {E : Ω → ℝ} (hE : IsScore P E) :
    optimalLoss A P Q ≤ menuLoss A P Q E := by
  unfold optimalLoss
  refine csInf_le ⟨0, ?_⟩ (mem_image_of_mem _ hE)
  rintro _ ⟨F, hF, rfl⟩
  exact menuLoss_nonneg hne hA hF

lemma le_optimalLoss {P Q : Measure Ω} {A : Set ℝ} {c : ℝ}
    (hc : ∀ E, IsScore P E → c ≤ menuLoss A P Q E) : c ≤ optimalLoss A P Q := by
  unfold optimalLoss
  refine le_csInf ⟨_, mem_image_of_mem _ (zero_score P)⟩ ?_
  rintro _ ⟨E, hE, rfl⟩
  exact hc E hE

/-- The extremal ratio can be recovered from pairs even when neither endpoint belongs to the menu. -/
lemma sharp_of_pair_bounds {A : Set ℝ} (hne : A.Nonempty) (hA : A ⊆ Ioc 0 1)
    {c : ℝ} (hc : 0 ≤ c)
    (hp : ∀ l ∈ A, ∀ h ∈ A, l < h → ∀ η ∈ Ioo (0 : ℝ) 1, (1-η)*(1-l/h)/4 ≤ c) :
    (1 - sInf A / sSup A) / 4 ≤ c := by
  have hbelow : BddBelow A := ⟨0, fun _ hi => (hA hi).1.le⟩
  have habove : BddAbove A := ⟨1, fun _ hi => (hA hi).2⟩
  obtain ⟨j, hj⟩ := hne
  have hb : 0 < sSup A := (hA hj).1.trans_le (le_csSup habove hj)
  have ha : 0 ≤ sInf A := le_csInf ⟨j, hj⟩ fun _ hi => (hA hi).1.le
  by_cases hc' : 1 - 4 * c ≤ 0
  · linarith [div_nonneg ha hb.le]
  have hd : 0 < 1 - 4*c := lt_of_not_ge hc'
  have pair : ∀ h ∈ A, (1 - 4*c) * h ≤ sInf A := by
    intro h hh
    refine le_csInf ⟨j, hj⟩ (fun l hl => ?_)
    by_cases hlh : l < h
    · let d := (1-l/h)/4
      have hh0 := (hA hh).1
      have hd0 : 0 < d := by dsimp [d]; exact div_pos (sub_pos.mpr ((div_lt_one hh0).mpr hlh)) (by norm_num)
      have hdc : d ≤ c := by
        by_contra! hlt
        let η := (d-c)/(2*d)
        have hη : η ∈ Ioo (0 : ℝ) 1 := by
          refine ⟨div_pos (sub_pos.mpr hlt) (by positivity), (div_lt_one (by positivity)).mpr ?_⟩
          linarith
        have hηd : η * (2*d) = d-c := div_mul_cancel₀ _ (by positivity)
        have hsmall := hp l hl h hh hlh η hη
        change (1-η)*(1-l/h)/4 ≤ c at hsmall
        have : (1-η)*d ≤ c := by dsimp [d]; linarith
        nlinarith
      dsimp [d] at hdc
      have : 1 - 4*c ≤ l/h := by linarith
      exact (le_div_iff₀ hh0).mp this
    · calc
        _ ≤ 1 * h := mul_le_mul_of_nonneg_right (by linarith) (hA hh).1.le
        _ ≤ l := by simpa using le_of_not_gt hlh
  have hs : sSup A ≤ sInf A / (1 - 4*c) := csSup_le ⟨j, hj⟩ fun h hh =>
    (le_div_iff₀ hd).mpr (by simpa [mul_comm] using pair h hh)
  have hs' := (le_div_iff₀ hd).mp hs
  have : 1 - 4*c ≤ sInf A / sSup A := (le_div_iff₀ hb).mpr (by linarith)
  linarith

end TruthMines.PostHocOraclePowerLoss
