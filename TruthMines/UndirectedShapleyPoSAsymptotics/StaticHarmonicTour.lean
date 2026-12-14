/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.UndirectedShapleyPoSAsymptotics.MultiScaleCharging
import TruthMines.UndirectedShapleyPoSAsymptotics.TourAndJoinCharging

/-!
# Static Harmonic Tour Intervals, Interval-Graph Coloring, and Crowded Multi-Scale Charging

In the non-global equilibrium selection method of Bilò, Flammini, and Moscardelli (*FOCS* 2013;
*Games and Economic Behavior* 2020) and Freeman, Haney, and Panigrahi (*WINE* 2016 /
`arXiv:1610.06515`, Section 2 and Section 4.2, Lemmas 12–13), each surviving non-contracting
external edge/super-edge of base-`256` dyadic class `α` is charged to a **static, time-independent**
maximal right harmonic interval `I⁺(j, α)` along the Euler shortcut tour of an optimal tree `T*`.

Defining `I⁺(j, α)` purely from the static dyadic classes `cls(s)` of the optimal tour connectors
decouples the multi-scale charging geometry from intermediate dynamic player payments:

1. **Quadratic Harmonic Increment Bound (`harmonicSum_sq_succ_sub_le`)**:
   For every `n : ℕ`, `(H_{n+1})² - (H_n)² ≤ 3 / 2`.
2. **Static Maximal Right Harmonic Endpoint (`rightHarmonicEnd`) and Automatic Trichotomy
   (`rightHarmonicEnd_trichotomy`)**:
   Given tour length `m`, reference connector set `Ref ⊆ range m`, class map `cls : ℕ → ℕ`, class
   `α ≥ 2`, and start index `j ≤ m`, let `r := rightHarmonicEnd m Ref cls α j` be the maximal
   `r ∈ [j, m]` such that every `s ∈ Ico j r ∩ Ref` has `cls s + 2 ≤ α` and
   `2 * ∑_{β < α - 1} 256^(β + 1) * H_{n_β}² ≤ 256^α / 16`. Then automatically:
   * either `r = m` (reaches the end of the tour),
   * or `r < m`, `r ∈ Ref`, and `α ≤ cls r + 1` (**Case 1**: heavy right-boundary connector),
   * or `r < m`, `r ∈ Ref`, `cls r + 2 ≤ α`, and the Case-2 saturation inequality
     `256^α / 64 ≤ ∑_{β < α - 1} 256^(β + 1) * H_{n_β}²` holds on `Ico j r ∩ Ref` (**Case 2**).
3. **Automatic Interval Disjointness & Boundary Injectivity (`rightHarmonicEnd_separated_props`)**:
   Whenever `j₁ ≤ j₂ ≤ m` satisfy `rightHarmonicEnd m Ref cls α j₁ < j₂`, their intervals
   `Ico j₁ r₁ ∩ Ref` and `Ico j₂ r₂ ∩ Ref` are disjoint and `r₁ < r₂` (so `r₁ ≠ r₂`).
4. **Interval-Graph Greedy `M₀`-Coloring & Crowded Multi-Scale Charging
   (`exists_color_partition_of_rightHarmonic_crowding_le`,
   `multiscale_crowded_harmonic_tour_charging_bound`)**:
   If within each class `α`, every ball `[idx w₀, rightHarmonicEnd ... (idx w₀)]` contains at most
   `M₀` items `w` (`idx w₀ ≤ idx w ≤ r(w₀)`), then all items partition into `M₀` color classes
   within each of which all items of the same class `α` are strictly separated, yielding total cost
   at most `(M₀ : ℝ) * multiScaleChargingConst * ∑ s ∈ Ref, c_ref s`.
-/

namespace TruthMines.ShapleyNetworkDesignPoS

open Finset SimpleGraph Classical

namespace ShapleyNetworkGame

/-! ## 1. Quadratic Harmonic Increment Bound -/

/-- For every `n : ℕ`, `(H_{n + 1})² - (H_n)² ≤ 3 / 2` (attaining `5 / 4 ≤ 3 / 2` at `n = 1`). -/
lemma harmonicSum_sq_succ_sub_le (n : ℕ) :
    (harmonicSum (n + 1)) ^ 2 - (harmonicSum n) ^ 2 ≤ (3 / 2 : ℝ) := by
  cases n with
  | zero =>
    simp only [harmonicSum]
    norm_num
  | succ k =>
    have hle_next : harmonicSum (k + 1) ≤ harmonicSum (k + 1 + 1) :=
      harmonicSum_mono (Nat.le_succ (k + 1))
    have hsub :
        harmonicSum (k + 1 + 1) - harmonicSum (k + 1) = 1 / ((k + 1 + 1 : ℕ) : ℝ) := by
      conv_lhs => rw [show harmonicSum (k + 1 + 1) = harmonicSum (k + 1) + 1 / ((k + 1 + 1 : ℕ) : ℝ)
        from rfl]
      ring
    have hdiff :
        (harmonicSum (k + 1 + 1)) ^ 2 - (harmonicSum (k + 1)) ^ 2 =
          (harmonicSum (k + 1 + 1) + harmonicSum (k + 1)) / ((k + 1 + 1 : ℕ) : ℝ) := by
      have hfac :
          (harmonicSum (k + 1 + 1)) ^ 2 - (harmonicSum (k + 1)) ^ 2 =
            (harmonicSum (k + 1 + 1) - harmonicSum (k + 1)) *
              (harmonicSum (k + 1 + 1) + harmonicSum (k + 1)) := by ring
      rw [hfac, hsub]
      ring
    have hpos : (0 : ℝ) < ((k + 1 + 1 : ℕ) : ℝ) := by positivity
    have h1 :
        (harmonicSum (k + 1 + 1) + harmonicSum (k + 1)) / ((k + 1 + 1 : ℕ) : ℝ) ≤
          2 * (harmonicSum (k + 1 + 1) / ((k + 1 + 1 : ℕ) : ℝ)) := by
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hpos]
      linarith
    have hant := harmonicSum_div_antitone (a := 2) (b := k + 1 + 1) (by omega) (by omega)
    have hH2 : harmonicSum 2 / ((2 : ℕ) : ℝ) = (3 / 4 : ℝ) := by
      simp only [harmonicSum]
      norm_num
    rw [hH2] at hant
    linarith

/-! ## 2. Static Right Harmonic Intervals on a Reference Connector Tour -/

/-- Static harmonic homogenization budget of a connector subset `J ⊆ Ref` for dyadic class `α`:
`2 * ∑_{β < α - 1} 256^(β + 1) * (H_{|{s ∈ J : cls s = β}|})²`. -/
noncomputable def harmonicIntervalBudget
    (_Ref : Finset ℕ) (cls : ℕ → ℕ) (α : ℕ) (J : Finset ℕ) : ℝ :=
  2 * ∑ β ∈ range (α - 1),
    (256 : ℝ) ^ (β + 1) * (harmonicSum ((J.filter fun s ↦ cls s = β).card)) ^ 2

lemma harmonicIntervalBudget_empty (Ref : Finset ℕ) (cls : ℕ → ℕ) (α : ℕ) :
    harmonicIntervalBudget Ref cls α ∅ = 0 := by
  unfold harmonicIntervalBudget
  have hH0 : harmonicSum 0 = 0 := rfl
  simp [hH0]

lemma harmonicIntervalBudget_mono
    (Ref : Finset ℕ) (cls : ℕ → ℕ) (α : ℕ) {J₁ J₂ : Finset ℕ} (hsub : J₁ ⊆ J₂) :
    harmonicIntervalBudget Ref cls α J₁ ≤ harmonicIntervalBudget Ref cls α J₂ := by
  unfold harmonicIntervalBudget
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum
  intro β _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hcard : (J₁.filter fun s ↦ cls s = β).card ≤ (J₂.filter fun s ↦ cls s = β).card :=
    card_le_card (filter_subset_filter _ hsub)
  have hH := harmonicSum_mono hcard
  have hnn := harmonicSum_nonneg (J₁.filter fun s ↦ cls s = β).card
  nlinarith

/-- Predicate stating that `[j, r)` is a valid class-`α` right harmonic prefix:
`j ≤ r`, every connector `s ∈ Ico j r ∩ Ref` has `cls s + 2 ≤ α`, and its harmonic budget is at
most `256^α / 16`. -/
def IsValidHarmonicRange
    (Ref : Finset ℕ) (cls : ℕ → ℕ) (α j r : ℕ) : Prop :=
  j ≤ r ∧
    (∀ s ∈ (Ico j r) ∩ Ref, cls s + 2 ≤ α) ∧
    harmonicIntervalBudget Ref cls α ((Ico j r) ∩ Ref) ≤ (256 : ℝ) ^ α / 16

lemma isValidHarmonicRange_self (Ref : Finset ℕ) (cls : ℕ → ℕ) (α j : ℕ) :
    IsValidHarmonicRange Ref cls α j j := by
  refine ⟨le_rfl, by simp, ?_⟩
  simp only [Ico_self, empty_inter, harmonicIntervalBudget_empty]
  positivity

lemma isValidHarmonicRange_sub
    (Ref : Finset ℕ) (cls : ℕ → ℕ) (α : ℕ) {j₁ j₂ r₁ r₂ : ℕ}
    (hj : j₁ ≤ j₂) (hj₂r₂ : j₂ ≤ r₂) (hr : r₂ ≤ r₁)
    (hval : IsValidHarmonicRange Ref cls α j₁ r₁) :
    IsValidHarmonicRange Ref cls α j₂ r₂ := by
  have hsub : (Ico j₂ r₂) ∩ Ref ⊆ (Ico j₁ r₁) ∩ Ref := by
    intro s hs
    rcases mem_inter.mp hs with ⟨hico, href⟩
    rw [mem_Ico] at hico
    exact mem_inter.mpr ⟨mem_Ico.mpr ⟨le_trans hj hico.1, lt_of_lt_of_le hico.2 hr⟩, href⟩
  refine ⟨hj₂r₂, fun s hs ↦ hval.2.1 s (hsub hs), ?_⟩
  exact (harmonicIntervalBudget_mono Ref cls α hsub).trans hval.2.2

/-- Maximal right endpoint `r ∈ [j, m]` of a valid class-`α` right harmonic prefix starting at `j`
(or `j` when `m < j`). -/
noncomputable def rightHarmonicEnd
    (m : ℕ) (Ref : Finset ℕ) (cls : ℕ → ℕ) (α j : ℕ) : ℕ :=
  if hjm : j ≤ m then
    ((Icc j m).filter fun r ↦ IsValidHarmonicRange Ref cls α j r).max'
      ⟨j, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hjm⟩, isValidHarmonicRange_self Ref cls α j⟩⟩
  else j
/-- The static right harmonic connector interval `Ico j (rightHarmonicEnd m Ref cls α j) ∩ Ref`. -/
noncomputable def rightHarmonicInterval
    (m : ℕ) (Ref : Finset ℕ) (cls : ℕ → ℕ) (α j : ℕ) : Finset ℕ :=
  (Ico j (rightHarmonicEnd m Ref cls α j)) ∩ Ref

lemma rightHarmonicEnd_mem_and_valid
    (m : ℕ) (Ref : Finset ℕ) (cls : ℕ → ℕ) (α : ℕ) {j : ℕ} (hjm : j ≤ m) :
    j ≤ rightHarmonicEnd m Ref cls α j ∧
      rightHarmonicEnd m Ref cls α j ≤ m ∧
      IsValidHarmonicRange Ref cls α j (rightHarmonicEnd m Ref cls α j) := by
  let S := (Icc j m).filter fun r ↦ IsValidHarmonicRange Ref cls α j r
  have hne : S.Nonempty :=
    ⟨j, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hjm⟩, isValidHarmonicRange_self Ref cls α j⟩⟩
  have hmem : S.max' hne ∈ S := max'_mem S hne
  have heq : rightHarmonicEnd m Ref cls α j = S.max' hne := by
    unfold rightHarmonicEnd
    rw [dite_eq_left_of_eq_true (eq_true hjm)]
  rw [heq]
  rcases mem_filter.mp hmem with ⟨hicc, hval⟩
  rcases mem_Icc.mp hicc with ⟨h1, h2⟩
  exact ⟨h1, h2, hval⟩

lemma le_rightHarmonicEnd_of_valid
    (m : ℕ) (Ref : Finset ℕ) (cls : ℕ → ℕ) (α : ℕ) {j r : ℕ}
    (hjm : j ≤ m) (hrm : r ≤ m) (hval : IsValidHarmonicRange Ref cls α j r) :
    r ≤ rightHarmonicEnd m Ref cls α j := by
  let S := (Icc j m).filter fun x ↦ IsValidHarmonicRange Ref cls α j x
  have hne : S.Nonempty :=
    ⟨j, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hjm⟩, isValidHarmonicRange_self Ref cls α j⟩⟩
  have hmem : r ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨hval.1, hrm⟩, hval⟩
  have heq : rightHarmonicEnd m Ref cls α j = S.max' hne := by
    unfold rightHarmonicEnd
    rw [dite_eq_left_of_eq_true (eq_true hjm)]
  rw [heq]
  exact le_max' S r hmem

lemma not_isValidHarmonicRange_succ_rightHarmonicEnd
    (m : ℕ) (Ref : Finset ℕ) (cls : ℕ → ℕ) (α : ℕ) {j : ℕ}
    (hjm : j ≤ m) (hlt : rightHarmonicEnd m Ref cls α j < m) :
    ¬ IsValidHarmonicRange Ref cls α j (rightHarmonicEnd m Ref cls α j + 1) := by
  intro hval
  have hle := le_rightHarmonicEnd_of_valid m Ref cls α hjm (Nat.succ_le_of_lt hlt) hval
  omega

/-- **Separation Implies Interval Disjointness and Boundary Injectivity (FHP Lemma 12)**:
Whenever `j₁ ≤ j₂ ≤ m` satisfy `rightHarmonicEnd m Ref cls α j₁ < j₂`:
1. `rightHarmonicInterval ... j₁` and `rightHarmonicInterval ... j₂` are disjoint; and
2. `rightHarmonicEnd m Ref cls α j₁ < rightHarmonicEnd m Ref cls α j₂` (so their right endpoints
   are strictly distinct). -/
theorem rightHarmonicEnd_separated_props
    (m : ℕ) (Ref : Finset ℕ) (cls : ℕ → ℕ) (α : ℕ) {j₁ j₂ : ℕ}
    (hj₂m : j₂ ≤ m)
    (hsep : rightHarmonicEnd m Ref cls α j₁ < j₂) :
    Disjoint (rightHarmonicInterval m Ref cls α j₁) (rightHarmonicInterval m Ref cls α j₂) ∧
      rightHarmonicEnd m Ref cls α j₁ < rightHarmonicEnd m Ref cls α j₂ := by
  have hj₂_le_r₂ : j₂ ≤ rightHarmonicEnd m Ref cls α j₂ :=
    (rightHarmonicEnd_mem_and_valid m Ref cls α hj₂m).1
  refine ⟨Finset.disjoint_left.mpr ?_, lt_of_lt_of_le hsep hj₂_le_r₂⟩
  intro s hs₁ hs₂
  have h1 : s < rightHarmonicEnd m Ref cls α j₁ := (mem_Ico.mp (mem_inter.mp hs₁).1).2
  have h2 : j₂ ≤ s := (mem_Ico.mp (mem_inter.mp hs₂).1).1
  omega

/-! ## 3. Automatic Case-1 / Case-2 Saturation Trichotomy -/

/-- **Automatic Case-1 / Case-2 Trichotomy for Static Right Harmonic Intervals (FHP Lemma 13)**:
For any `j ≤ m` and `2 ≤ α`, letting `r := rightHarmonicEnd m Ref cls α j` and
`I := rightHarmonicInterval m Ref cls α j`:
- either `r = m` (reaches the tour boundary `m`),
- or `r < m ∧ r ∈ Ref ∧ α ≤ cls r + 1` (**Case 1**: heavy right-boundary connector `r ∈ Ref`),
- or `r < m ∧ r ∈ Ref ∧ cls r + 2 ≤ α` and `I` satisfies the exact Case-2 saturation inequality
  `256^α / 64 ≤ ∑ β ∈ range (α - 1), 256^(β + 1) * (H_{|{s ∈ I : cls s = β}|})²` (**Case 2**). -/
theorem rightHarmonicEnd_trichotomy
    (m : ℕ) (Ref : Finset ℕ) (cls : ℕ → ℕ) {α j : ℕ}
    (hα : 2 ≤ α) (hjm : j ≤ m) :
    let r := rightHarmonicEnd m Ref cls α j
    let I := rightHarmonicInterval m Ref cls α j
    r = m ∨
      (r < m ∧ r ∈ Ref ∧ α ≤ cls r + 1) ∨
      (r < m ∧ r ∈ Ref ∧ cls r + 2 ≤ α ∧
        (256 : ℝ) ^ α / 64 ≤
          ∑ β ∈ range (α - 1),
            (256 : ℝ) ^ (β + 1) * (harmonicSum ((I.filter fun s ↦ cls s = β).card)) ^ 2) := by
  dsimp only
  set r := rightHarmonicEnd m Ref cls α j
  set I := rightHarmonicInterval m Ref cls α j
  rcases hspec : rightHarmonicEnd_mem_and_valid m Ref cls α hjm with ⟨hjr, hrm, hval⟩
  by_cases heq : r = m
  · exact Or.inl heq
  · have hlt : r < m := lt_of_le_of_ne hrm heq
    have hnot := not_isValidHarmonicRange_succ_rightHarmonicEnd m Ref cls α hjm hlt
    change ¬ IsValidHarmonicRange Ref cls α j (r + 1) at hnot
    -- Note `Ico j (r + 1) = insert r (Ico j r)` since `j ≤ r`!
    have hico_succ : Ico j (r + 1) = insert r (Ico j r) := by
      ext s
      simp only [mem_Ico, mem_insert]
      omega
    -- First show `r ∈ Ref`: otherwise `(Ico j (r + 1)) ∩ Ref = I`, contradicting `hnot`!
    have hr_ref : r ∈ Ref := by
      by_contra hnr
      have hinter_eq : (Ico j (r + 1)) ∩ Ref = I := by
        change (Ico j (r + 1)) ∩ Ref = (Ico j r) ∩ Ref
        ext s
        rw [hico_succ]
        simp only [mem_inter, mem_insert]
        constructor
        · rintro ⟨rfl | hs, href⟩
          · exact False.elim (hnr href)
          · exact ⟨hs, href⟩
        · rintro ⟨hs, href⟩
          exact ⟨Or.inr hs, href⟩
      apply hnot
      refine ⟨by omega, ?_, ?_⟩
      · rw [hinter_eq]; exact hval.2.1
      · rw [hinter_eq]; exact hval.2.2
    -- Split on whether `cls r + 2 ≤ α`!
    by_cases hcls_r : cls r + 2 ≤ α
    · right; right
      refine ⟨hlt, hr_ref, hcls_r, ?_⟩
      -- Since `cls r + 2 ≤ α`, `IsValidHarmonicRange Ref cls α j (r + 1)` failed on the budget!
      have hinter_ins : (Ico j (r + 1)) ∩ Ref = insert r I := by
        change (Ico j (r + 1)) ∩ Ref = insert r ((Ico j r) ∩ Ref)
        ext s
        rw [hico_succ]
        simp only [mem_inter, mem_insert]
        constructor
        · rintro ⟨rfl | hs, href⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hs, href⟩
        · rintro (rfl | ⟨hs, href⟩)
          · exact ⟨Or.inl rfl, hr_ref⟩
          · exact ⟨Or.inr hs, href⟩
      have hr_notMem_I : r ∉ I := by
        intro hmem
        have hlt_r := (mem_Ico.mp (mem_inter.mp hmem).1).2
        omega
      have hall_cls : ∀ s ∈ (Ico j (r + 1)) ∩ Ref, cls s + 2 ≤ α := by
        rw [hinter_ins]
        intro s hs
        rcases mem_insert.mp hs with rfl | hsI
        · exact hcls_r
        · exact hval.2.1 s hsI
      have hbud_gt : (256 : ℝ) ^ α / 16 < harmonicIntervalBudget Ref cls α (insert r I) := by
        by_contra hle
        push Not at hle
        apply hnot
        refine ⟨by omega, hall_cls, ?_⟩
        rwa [hinter_ins]
      -- Bound `harmonicIntervalBudget Ref cls α (insert r I) - harmonicIntervalBudget Ref cls α I`!
      let β₀ := cls r
      have hβ₀_mem : β₀ ∈ range (α - 1) := mem_range.mpr (by omega)
      have hinc :
          harmonicIntervalBudget Ref cls α (insert r I) -
            harmonicIntervalBudget Ref cls α I ≤ 3 * (256 : ℝ) ^ (α - 1) := by
        unfold harmonicIntervalBudget
        rw [← mul_sub, ← sum_sub_distrib]
        have hterm_le :
            (∑ β ∈ range (α - 1),
                ((256 : ℝ) ^ (β + 1) *
                    (harmonicSum (((insert r I).filter fun s ↦ cls s = β).card)) ^ 2 -
                  (256 : ℝ) ^ (β + 1) *
                    (harmonicSum ((I.filter fun s ↦ cls s = β).card)) ^ 2)) ≤
              (3 / 2 : ℝ) * (256 : ℝ) ^ (α - 1) := by
          have hsub_single :
              (∑ β ∈ range (α - 1),
                  ((256 : ℝ) ^ (β + 1) *
                      (harmonicSum (((insert r I).filter fun s ↦ cls s = β).card)) ^ 2 -
                    (256 : ℝ) ^ (β + 1) *
                      (harmonicSum ((I.filter fun s ↦ cls s = β).card)) ^ 2)) =
                (256 : ℝ) ^ (β₀ + 1) *
                  ((harmonicSum (((insert r I).filter fun s ↦ cls s = β₀).card)) ^ 2 -
                    (harmonicSum ((I.filter fun s ↦ cls s = β₀).card)) ^ 2) := by
            rw [mul_sub, ← sum_singleton (f := fun β ↦
              (256 : ℝ) ^ (β + 1) *
                (harmonicSum (((insert r I).filter fun s ↦ cls s = β).card)) ^ 2 -
              (256 : ℝ) ^ (β + 1) *
                (harmonicSum ((I.filter fun s ↦ cls s = β).card)) ^ 2) β₀]
            symm
            refine sum_subset (singleton_subset_iff.mpr hβ₀_mem) ?_
            intro β _ hne
            have hne' : cls r ≠ β := fun h ↦ hne (mem_singleton.mpr h.symm)
            rw [filter_insert, ite_eq_right_iff.mpr fun h ↦ False.elim (hne' h), sub_self]
          rw [hsub_single]
          have hcard_β₀ :
              ((insert r I).filter fun s ↦ cls s = β₀).card =
                (I.filter fun s ↦ cls s = β₀).card + 1 := by
            have hflt : (insert r I).filter (fun s ↦ cls s = β₀) =
                insert r (I.filter fun s ↦ cls s = β₀) := by
              rw [filter_insert, ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
            rw [hflt, card_insert_of_notMem (fun hm ↦ hr_notMem_I (mem_of_mem_filter r hm))]
          rw [hcard_β₀]
          have hsq := harmonicSum_sq_succ_sub_le (I.filter fun s ↦ cls s = β₀).card
          have hpow : (256 : ℝ) ^ (β₀ + 1) ≤ (256 : ℝ) ^ (α - 1) := by
            have hle_exp : β₀ + 1 ≤ α - 1 := by omega
            exact pow_le_pow_right₀ (by norm_num) hle_exp
          have hdiff_nn :
              0 ≤ (harmonicSum ((I.filter fun s ↦ cls s = β₀).card + 1)) ^ 2 -
                    (harmonicSum ((I.filter fun s ↦ cls s = β₀).card)) ^ 2 := by
            have hm := harmonicSum_mono (Nat.le_succ (I.filter fun s ↦ cls s = β₀).card)
            have hnn := harmonicSum_nonneg (I.filter fun s ↦ cls s = β₀).card
            nlinarith
          calc (256 : ℝ) ^ (β₀ + 1) *
                ((harmonicSum ((I.filter fun s ↦ cls s = β₀).card + 1)) ^ 2 -
                  (harmonicSum ((I.filter fun s ↦ cls s = β₀).card)) ^ 2)
              ≤ (256 : ℝ) ^ (α - 1) *
                  ((harmonicSum ((I.filter fun s ↦ cls s = β₀).card + 1)) ^ 2 -
                    (harmonicSum ((I.filter fun s ↦ cls s = β₀).card)) ^ 2) :=
                mul_le_mul_of_nonneg_right hpow hdiff_nn
            _ ≤ (256 : ℝ) ^ (α - 1) * (3 / 2 : ℝ) :=
                mul_le_mul_of_nonneg_left hsq (by positivity)
            _ = (3 / 2 : ℝ) * (256 : ℝ) ^ (α - 1) := by ring
        linarith
      have hpow_α : (256 : ℝ) ^ α = 256 * (256 : ℝ) ^ (α - 1) := by
        have hα1 : α = (α - 1) + 1 := by omega
        conv_lhs => rw [hα1, pow_succ']
      have hbud_I : (13 / 256 : ℝ) * (256 : ℝ) ^ α ≤ harmonicIntervalBudget Ref cls α I := by
        linarith
      have hbud_unfold :
          harmonicIntervalBudget Ref cls α I =
            2 * ∑ β ∈ range (α - 1),
              (256 : ℝ) ^ (β + 1) * (harmonicSum ((I.filter fun s ↦ cls s = β).card)) ^ 2 := rfl
      rw [hbud_unfold] at hbud_I
      have hpow_nn : (0 : ℝ) ≤ (256 : ℝ) ^ α := by positivity
      linarith
    · right; left
      exact ⟨hlt, hr_ref, by omega⟩
/-! ## 4. Interval-Graph Greedy `M₀`-Coloring and Crowded Multi-Scale Charging -/

/-- **Single-Class Interval-Graph Greedy `M₀`-Coloring**:
Given any finite set `S : Finset E`, start index `idx : E → ℕ`, and right endpoint `rend : E → ℕ`
with `∀ e ∈ S, idx e ≤ rend e`, if every forward ball `[idx e₀, rend e₀]` contains at most `M₀`
elements of `S` (`(S.filter fun e ↦ idx e₀ ≤ idx e ∧ idx e ≤ rend e₀).card ≤ M₀`), then `S` admits
an `M₀`-coloring `col : E → ℕ` (`∀ e ∈ S, col e < M₀`) such that any two distinct monochromatic
elements `e₁ ≠ e₂ ∈ S` with `idx e₁ ≤ idx e₂` satisfy `rend e₁ < idx e₂`. -/
theorem exists_interval_coloring_of_forward_crowding_le
    {E : Type*} [DecidableEq E]
    (S : Finset E) (idx rend : E → ℕ) (M₀ : ℕ)
    (hle : ∀ e ∈ S, idx e ≤ rend e)
    (hcrowd : ∀ e₀ ∈ S, (S.filter fun e ↦ idx e₀ ≤ idx e ∧ idx e ≤ rend e₀).card ≤ M₀) :
    ∃ col : E → ℕ,
      (∀ e ∈ S, col e < M₀) ∧
      (∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ → col e₁ = col e₂ → idx e₁ ≤ idx e₂ → rend e₁ < idx e₂) := by
  suffices haux :
      ∀ (n : ℕ) (T : Finset E), T.card = n →
        (∀ e ∈ T, idx e ≤ rend e) →
        (∀ e₀ ∈ T, (T.filter fun e ↦ idx e₀ ≤ idx e ∧ idx e ≤ rend e₀).card ≤ M₀) →
        ∃ col : E → ℕ,
          (∀ e ∈ T, col e < M₀) ∧
          (∀ e₁ ∈ T, ∀ e₂ ∈ T, e₁ ≠ e₂ → col e₁ = col e₂ → idx e₁ ≤ idx e₂ →
            rend e₁ < idx e₂) by
    exact haux S.card S rfl hle hcrowd
  intro n
  induction n with
  | zero =>
    intro T hcard _ _
    rw [card_eq_zero.mp hcard]
    exact ⟨fun _ ↦ 0, by simp, by simp⟩
  | succ k ih =>
    intro T hcard hT_le hT_crowd
    have hT_ne : T.Nonempty := card_pos.mp (by omega)
    -- Pick `w_max ∈ T` maximizing `idx`!
    obtain ⟨w_max, hw_max_mem, hw_max_ge⟩ := exists_max_image T idx hT_ne
    let T' := T.erase w_max
    have hcard' : T'.card = k := by
      have hc : T'.card = T.card - 1 := card_erase_of_mem hw_max_mem
      omega
    have hsub' : T' ⊆ T := erase_subset w_max T
    have hle' : ∀ e ∈ T', idx e ≤ rend e := fun e he ↦ hT_le e (hsub' he)
    have hcrowd' : ∀ e₀ ∈ T', (T'.filter fun e ↦ idx e₀ ≤ idx e ∧ idx e ≤ rend e₀).card ≤ M₀ := by
      intro e₀ he₀
      have hs : (T'.filter fun e ↦ idx e₀ ≤ idx e ∧ idx e ≤ rend e₀) ⊆
          (T.filter fun e ↦ idx e₀ ≤ idx e ∧ idx e ≤ rend e₀) :=
        filter_subset_filter _ hsub'
      exact (card_le_card hs).trans (hT_crowd e₀ (hsub' he₀))
    obtain ⟨col', hcol'_lt, hcol'_sep⟩ := ih T' hcard' hle' hcrowd'
    -- Define `Conflict` as the elements `e ∈ T'` with `idx w_max ≤ rend e`!
    let Conflict := T'.filter fun e ↦ idx w_max ≤ rend e
    -- Show `(insert w_max Conflict).card ≤ M₀` by picking `w_first` minimizing `idx`!
    have hnot_mem_C : w_max ∉ Conflict := fun hm ↦ notMem_erase w_max T (mem_of_mem_filter _ hm)
    let C_all := insert w_max Conflict
    have hC_ne : C_all.Nonempty := insert_nonempty w_max Conflict
    obtain ⟨w_first, hw_first_mem, hw_first_le⟩ := exists_min_image C_all idx hC_ne
    have hw_first_T : w_first ∈ T := by
      rcases mem_insert.mp hw_first_mem with hfw | hC
      · exact hfw.symm ▸ hw_max_mem
      · exact hsub' (mem_of_mem_filter _ hC)
    have hw_max_le_rend_first : idx w_max ≤ rend w_first := by
      rcases mem_insert.mp hw_first_mem with hfw | hC
      · rw [hfw]; exact hT_le w_max hw_max_mem
      · exact (mem_filter.mp hC).2
    have hC_sub_ball :
        C_all ⊆ T.filter (fun e ↦ idx w_first ≤ idx e ∧ idx e ≤ rend w_first) := by
      intro e he
      have he_T : e ∈ T := by
        rcases mem_insert.mp he with hew | hC
        · exact hew.symm ▸ hw_max_mem
        · exact hsub' (mem_of_mem_filter _ hC)
      refine mem_filter.mpr ⟨he_T, hw_first_le e he, ?_⟩
      exact (hw_max_ge e he_T).trans hw_max_le_rend_first
    have hC_card_le : C_all.card ≤ M₀ :=
      (card_le_card hC_sub_ball).trans (hT_crowd w_first hw_first_T)
    have hConflict_lt : Conflict.card < M₀ := by
      have hc_ins : C_all.card = Conflict.card + 1 := card_insert_of_notMem hnot_mem_C
      omega
    have himg_lt : (Conflict.image col').card < (range M₀).card := by
      rw [card_range]
      exact lt_of_le_of_lt card_image_le hConflict_lt
    obtain ⟨c₀, hc₀_range, hc₀_notMem⟩ := exists_mem_notMem_of_card_lt_card himg_lt
    let col : E → ℕ := Function.update col' w_max c₀
    refine ⟨col, ?_, ?_⟩
    · intro e he
      by_cases heq : e = w_max
      · rw [heq]
        simp only [col, Function.update_self]
        exact mem_range.mp hc₀_range
      · have he' : e ∈ T' := mem_erase.mpr ⟨heq, he⟩
        simp only [col, Function.update_of_ne heq]
        exact hcol'_lt e he'
    · intro e₁ he₁ e₂ he₂ hne hcol_eq hidx_le
      by_cases h1 : e₁ = w_max
      · have he₂_ne : e₂ ≠ w_max := fun h2 ↦ hne (h1.trans h2.symm)
        have he₂' : e₂ ∈ T' := mem_erase.mpr ⟨he₂_ne, he₂⟩
        have hidx_le' : idx w_max ≤ idx e₂ := h1 ▸ hidx_le
        have hidx_eq : idx e₂ = idx w_max := le_antisymm (hw_max_ge e₂ he₂) hidx_le'
        have hrend_e₂ : idx w_max ≤ rend e₂ := hidx_eq ▸ hT_le e₂ he₂
        have he₂_C : e₂ ∈ Conflict := mem_filter.mpr ⟨he₂', hrend_e₂⟩
        have hc_e₂ : col e₂ = col' e₂ := Function.update_of_ne he₂_ne c₀ col'
        have hc_e₁ : col e₁ = c₀ := by rw [h1]; exact Function.update_self w_max c₀ col'
        have hmem_img : c₀ ∈ Conflict.image col' :=
          mem_image.mpr ⟨e₂, he₂_C, (hc_e₂.symm.trans hcol_eq.symm).trans hc_e₁⟩
        exact False.elim (hc₀_notMem hmem_img)
      · have he₁' : e₁ ∈ T' := mem_erase.mpr ⟨h1, he₁⟩
        have hc_e₁ : col e₁ = col' e₁ := Function.update_of_ne h1 c₀ col'
        by_cases h2 : e₂ = w_max
        · have hc_e₂ : col e₂ = c₀ := by rw [h2]; exact Function.update_self w_max c₀ col'
          by_contra hnot_lt
          push Not at hnot_lt
          have hnot_lt' : idx w_max ≤ rend e₁ := h2 ▸ hnot_lt
          have he₁_C : e₁ ∈ Conflict := mem_filter.mpr ⟨he₁', hnot_lt'⟩
          have hmem_img : c₀ ∈ Conflict.image col' :=
            mem_image.mpr ⟨e₁, he₁_C, (hc_e₁.symm.trans hcol_eq).trans hc_e₂⟩
          exact hc₀_notMem hmem_img
        · have he₂' : e₂ ∈ T' := mem_erase.mpr ⟨h2, he₂⟩
          have hc_e₂ : col e₂ = col' e₂ := Function.update_of_ne h2 c₀ col'
          exact hcol'_sep e₁ he₁' e₂ he₂' hne (hc_e₁.symm.trans (hcol_eq.trans hc_e₂)) hidx_le

/-- **Multi-Class Crowded Static Harmonic Tour Charging Theorem**:
Suppose `E_star : Finset E` has cost function `c_ext : E → ℝ` (`0 ≤ c_ext e`), dyadic class
`α : E → ℕ` (`2 ≤ α e`, `c_ext e ≤ 256^(α e + 1)`), and anchor index `idx : E → ℕ` (`idx e ≤ m`)
such that:
1. No element reaches the end of the tour (`rightHarmonicEnd m Ref cls (α e) (idx e) < m`), and
2. Within each class `α₀`, at most `M₀` elements of `E_star` of class `α₀` fall inside any same-class
   ball `[idx e₀, rightHarmonicEnd m Ref cls α₀ (idx e₀)]`.
Then `∑ e ∈ E_star, c_ext e ≤ (M₀ : ℝ) * multiScaleChargingConst * ∑ s ∈ Ref, c_ref s`. -/
theorem multiscale_crowded_harmonic_tour_charging_bound
    {E : Type*} [DecidableEq E]
    (m : ℕ) (Ref : Finset ℕ) (c_ref : ℕ → ℝ) (cls : ℕ → ℕ)
    (href_cls : ∀ s ∈ Ref, (256 : ℝ) ^ (cls s) ≤ c_ref s)
    (E_star : Finset E) (c_ext : E → ℝ) (_hc_nn : ∀ e ∈ E_star, 0 ≤ c_ext e)
    (α : E → ℕ) (idx : E → ℕ) (M₀ : ℕ)
    (hidx_le : ∀ e ∈ E_star, idx e ≤ m)
    (hα_ge : ∀ e ∈ E_star, 2 ≤ α e)
    (hc_upper : ∀ e ∈ E_star, c_ext e ≤ (256 : ℝ) ^ (α e + 1))
    (hno_wrap : ∀ e ∈ E_star, rightHarmonicEnd m Ref cls (α e) (idx e) < m)
    (hcrowd : ∀ e₀ ∈ E_star,
      (E_star.filter fun e ↦
        α e = α e₀ ∧
        idx e₀ ≤ idx e ∧
        idx e ≤ rightHarmonicEnd m Ref cls (α e₀) (idx e₀)).card ≤ M₀) :
    (∑ e ∈ E_star, c_ext e) ≤
      (M₀ : ℝ) * multiScaleChargingConst * ∑ s ∈ Ref, c_ref s := by
  -- Color each dyadic fiber `F k := E_star.filter (fun e => α e = k)` independently with `< M₀`!
  have hfiber_col :
      ∀ k : ℕ,
        ∃ col_k : E → ℕ,
          (∀ e ∈ E_star.filter (fun e ↦ α e = k), col_k e < M₀) ∧
          (∀ e₁ ∈ E_star.filter (fun e ↦ α e = k),
           ∀ e₂ ∈ E_star.filter (fun e ↦ α e = k),
            e₁ ≠ e₂ → col_k e₁ = col_k e₂ → idx e₁ ≤ idx e₂ →
              rightHarmonicEnd m Ref cls k (idx e₁) < idx e₂) := by
    intro k
    let Fk := E_star.filter fun e ↦ α e = k
    refine exists_interval_coloring_of_forward_crowding_le Fk idx
      (fun e ↦ rightHarmonicEnd m Ref cls k (idx e)) M₀ ?_ ?_
    · intro e he
      exact (rightHarmonicEnd_mem_and_valid m Ref cls k (hidx_le e (mem_of_mem_filter _ he))).1
    · intro e₀ he₀
      rcases mem_filter.mp he₀ with ⟨he₀_mem, hα_e₀⟩
      have hsub :
          (Fk.filter fun e ↦
            idx e₀ ≤ idx e ∧ idx e ≤ rightHarmonicEnd m Ref cls k (idx e₀)) ⊆
          (E_star.filter fun e ↦
            α e = α e₀ ∧ idx e₀ ≤ idx e ∧
              idx e ≤ rightHarmonicEnd m Ref cls (α e₀) (idx e₀)) := by
        intro e he
        rcases mem_filter.mp he with ⟨he_Fk, h1, h2⟩
        rcases mem_filter.mp he_Fk with ⟨he_S, hα_e⟩
        refine mem_filter.mpr ⟨he_S, hα_e.trans hα_e₀.symm, h1, ?_⟩
        rwa [hα_e₀]
      exact (card_le_card hsub).trans (hcrowd e₀ he₀_mem)
  let col : E → ℕ := fun e ↦ (hfiber_col (α e)).choose e
  have hcol_lt : ∀ e ∈ E_star, col e < M₀ := by
    intro e he
    exact (hfiber_col (α e)).choose_spec.1 e (mem_filter.mpr ⟨he, rfl⟩)
  have hcol_sep :
      ∀ e₁ ∈ E_star, ∀ e₂ ∈ E_star,
        e₁ ≠ e₂ → α e₁ = α e₂ → col e₁ = col e₂ → idx e₁ ≤ idx e₂ →
          rightHarmonicEnd m Ref cls (α e₁) (idx e₁) < idx e₂ := by
    intro e₁ he₁ e₂ he₂ hne hα_eq hcol_eq hle
    have h1 : e₁ ∈ E_star.filter (fun e ↦ α e = α e₁) := mem_filter.mpr ⟨he₁, rfl⟩
    have h2 : e₂ ∈ E_star.filter (fun e ↦ α e = α e₁) := mem_filter.mpr ⟨he₂, hα_eq.symm⟩
    have hce₂ : (hfiber_col (α e₁)).choose e₂ = col e₂ := by
      dsimp only [col]
      rw [hα_eq]
    exact (hfiber_col (α e₁)).choose_spec.2 e₁ h1 e₂ h2 hne (hcol_eq.trans hce₂.symm) hle
  -- Define `b`, `I`, and `isCase1` directly from `rightHarmonicEnd` & `rightHarmonicInterval`!
  let b : E → ℕ := fun e ↦ rightHarmonicEnd m Ref cls (α e) (idx e)
  let I : E → Finset ℕ := fun e ↦ rightHarmonicInterval m Ref cls (α e) (idx e)
  let isCase1 : E → Bool := fun e ↦ decide (α e ≤ cls (b e) + 1)
  -- Apply `multiscale_disjoint_interval_charging_bound` to each color fiber `Ec c` (`c < M₀`)!
  have hper_color :
      ∀ c ∈ range M₀,
        (∑ e ∈ E_star.filter (fun e ↦ col e = c), c_ext e) ≤
          multiScaleChargingConst * ∑ s ∈ Ref, c_ref s := by
    intro c _
    let Ec := E_star.filter fun e ↦ col e = c
    refine multiscale_disjoint_interval_charging_bound Ref c_ref cls href_cls Ec c_ext
      α isCase1 b I
      (fun e he ↦ hc_upper e (mem_of_mem_filter _ he))
      ?_ ?_ ?_ ?_ ?_
      (fun e he _ ↦ hα_ge e (mem_of_mem_filter _ he))
      ?_
    · -- `hb_mem`
      intro e he _
      have heS := mem_of_mem_filter _ he
      have htri := rightHarmonicEnd_trichotomy m Ref cls (hα_ge e heS) (hidx_le e heS)
      have hne_m : b e ≠ m := ne_of_lt (hno_wrap e heS)
      rcases htri with hwrap | ⟨_, href, _⟩ | ⟨_, href, _, _⟩
      · exact False.elim (hne_m hwrap)
      · exact href
      · exact href
    · -- `hb_heavy`
      intro e _ hcase1
      exact of_decide_eq_true hcase1
    · -- `hb_inj`
      intro e₁ he₁ e₂ he₂ _ _ hα_eq hb_eq
      by_contra hne
      rcases mem_filter.mp he₁ with ⟨he₁S, hcol₁⟩
      rcases mem_filter.mp he₂ with ⟨he₂S, hcol₂⟩
      rcases le_total (idx e₁) (idx e₂) with hle12 | hle21
      · have hsep := hcol_sep e₁ he₁S e₂ he₂S hne hα_eq (hcol₁.trans hcol₂.symm) hle12
        have hlt_b :=
          (rightHarmonicEnd_separated_props m Ref cls (α e₁) (hidx_le e₂ he₂S) hsep).2
        dsimp only [b] at hb_eq
        rw [← hα_eq] at hb_eq
        omega
      · have hsep :=
          hcol_sep e₂ he₂S e₁ he₁S (Ne.symm hne) hα_eq.symm (hcol₂.trans hcol₁.symm) hle21
        have hlt_b :=
          (rightHarmonicEnd_separated_props m Ref cls (α e₂) (hidx_le e₁ he₁S) hsep).2
        dsimp only [b] at hb_eq
        rw [hα_eq] at hb_eq
        omega
    · -- `hI_sub`
      intro e _ _
      exact inter_subset_right
    · -- `hdisj`
      intro e₁ he₁ e₂ he₂ _ _ hne hα_eq
      rcases mem_filter.mp he₁ with ⟨he₁S, hcol₁⟩
      rcases mem_filter.mp he₂ with ⟨he₂S, hcol₂⟩
      rcases le_total (idx e₁) (idx e₂) with hle12 | hle21
      · have hsep := hcol_sep e₁ he₁S e₂ he₂S hne hα_eq (hcol₁.trans hcol₂.symm) hle12
        have hdisj :=
          (rightHarmonicEnd_separated_props m Ref cls (α e₁) (hidx_le e₂ he₂S) hsep).1
        dsimp only [I]
        rwa [← hα_eq]
      · have hsep :=
          hcol_sep e₂ he₂S e₁ he₁S (Ne.symm hne) hα_eq.symm (hcol₂.trans hcol₁.symm) hle21
        have hdisj :=
          (rightHarmonicEnd_separated_props m Ref cls (α e₂) (hidx_le e₁ he₁S) hsep).1
        dsimp only [I]
        rw [hα_eq]
        exact hdisj.symm
    · -- `hsat`
      intro e he hcase2
      have heS := mem_of_mem_filter _ he
      have hnot_heavy : ¬ (α e ≤ cls (b e) + 1) := of_decide_eq_false hcase2
      have htri := rightHarmonicEnd_trichotomy m Ref cls (hα_ge e heS) (hidx_le e heS)
      have hne_m : b e ≠ m := ne_of_lt (hno_wrap e heS)
      rcases htri with hwrap | ⟨_, _, hheavy⟩ | ⟨_, _, _, hsat⟩
      · exact False.elim (hne_m hwrap)
      · exact False.elim (hnot_heavy hheavy)
      · exact hsat
  -- Partition `E_star` across `c ∈ range M₀`!
  have hpart :
      (∑ e ∈ E_star, c_ext e) =
        ∑ c ∈ range M₀, ∑ e ∈ E_star.filter (fun e ↦ col e = c), c_ext e := by
    rw [← sum_biUnion]
    · congr 1
      ext e
      simp only [mem_biUnion, mem_range, mem_filter]
      constructor
      · intro he
        exact ⟨col e, hcol_lt e he, he, rfl⟩
      · rintro ⟨c, _, he, _⟩
        exact he
    · intro c₁ _ c₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  calc (∑ e ∈ E_star, c_ext e)
      = ∑ c ∈ range M₀, ∑ e ∈ E_star.filter (fun e ↦ col e = c), c_ext e := hpart
    _ ≤ ∑ _c ∈ range M₀, (multiScaleChargingConst * ∑ s ∈ Ref, c_ref s) :=
        sum_le_sum hper_color
    _ = (M₀ : ℝ) * multiScaleChargingConst * ∑ s ∈ Ref, c_ref s := by
        rw [sum_const, card_range, nsmul_eq_mul, mul_assoc]

end ShapleyNetworkGame

end TruthMines.ShapleyNetworkDesignPoS
