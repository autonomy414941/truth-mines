import TruthMines.AbcCounting.Partition
import TruthMines.Core.NumberTheory.AdelicPlaceCharges

/-!
# Uniform upper bounds from the cluster estimate

The logarithmic height cap H, defect cap Z, and position interval can
all vary independently. The final global estimate counts ordered
triples, including both orders of the addends.
-/

open Real Finset TruthMines.Core.NumberTheory.ABC.Effective
  TruthMines.Core.NumberTheory.AdelicPlaceCharges

noncomputable section

namespace AbcCounting

/-- The expected order of magnitude in a window, with a small height loss. -/
def IntervalBound (ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ H Z a w : ℝ, 0 ≤ H → 0 ≤ Z → 0 ≤ w →
    ∀ s : Finset RawTriple, (∀ t ∈ s, Admissible t ∧ t.1 ≤ t.2.1 ∧
      log t.2.2 ≤ H ∧ defect t ≤ Z ∧ position t ∈ Set.Icc a (a + w)) →
    (#s : ℝ) ≤ C * exp (ε * H) * (1 + w * exp Z)

/-- A bound for the full range of ratios of the two addends. -/
def DefectBound (ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ H Z : ℝ, 0 ≤ H → 0 ≤ Z →
    ∀ s : Finset RawTriple, (∀ t ∈ s, Admissible t ∧ log t.2.2 ≤ H ∧ defect t ≤ Z) →
    (#s : ℝ) ≤ C * exp (Z + ε * H)

private lemma bin_cost {H Z Z' k ε w : ℝ} (hH : 0 ≤ H) (hZ : Z' ≤ Z)
    (he : 0 < ε) (hw : 0 ≤ w) (B : ℕ) :
    (w / (exp (-(Z' + ε * H + k)) / 2) + 1) * B ≤
      ((B : ℝ) + 1) * (1 + 2 * exp k) * exp (ε * H) * (1 + w * exp Z) := by
  rw [exp_neg, div_div_eq_mul_div, div_inv_eq_mul, exp_add, exp_add]
  have hm : exp Z' ≤ exp Z := exp_le_exp.mpr hZ
  calc
    _ ≤ (w * 2 * (exp Z * exp (ε * H) * exp k) + exp (ε * H)) * B := by
      gcongr
      exact one_le_exp_iff.mpr (mul_nonneg he.le hH)
    _ ≤ _ := by
      rw [show (w * 2 * (exp Z * exp (ε * H) * exp k) + exp (ε * H)) * B =
        (B : ℝ) * (1 + 2 * exp k * (w * exp Z)) * exp (ε * H) by ring]
      rw [mul_right_comm _ (exp (ε * H)) (1 + _), mul_assoc ((B : ℝ) + 1)]
      gcongr
      · exact le_add_of_nonneg_right zero_le_one
      · nlinarith only [show 0 ≤ w * exp Z by positivity, exp_pos k]

theorem BoundedClusters.intervals {ε : ℝ} (hu : BoundedClusters ε) (he : 0 < ε) :
    IntervalBound ε := by
  obtain ⟨B, k, _, hb⟩ := hu
  refine ⟨((B : ℝ) + 1) * (1 + 2 * exp k), by positivity, ?_⟩
  intro H Z a w hH hZ hw s hs
  let Z' := min Z (2 * H)
  let r := exp (-(Z' + ε * H + k)) / 2
  have hr : 0 < r := by unfold r; positivity
  apply le_trans _ (bin_cost hH (show Z' ≤ Z from min_le_left _ _) he hw B)
  refine bin_bound s (fun t => position t - a) hr hw (fun t ht => ?_) ?_
  · obtain ⟨hl,hu⟩ := (hs t ht).2.2.2.2
    exact ⟨sub_nonneg.mpr hl, by linarith⟩
  intro t ht hh
  refine hb H Z' hH (le_min hZ (by positivity)) (min_le_right _ _) t ?_ ?_
  · intro i hi
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := hs i (ht hi)
    exact ⟨h₁,h₂,h₃,le_min h₄ ((defect_le h₁).trans (by gcongr))⟩
  · intro i hi j hj
    simpa only [sub_sub_sub_cancel_right] using hh i hi j hj

def swap (t : RawTriple) : RawTriple := (t.2.1, t.1, t.2.2)

lemma swap_admissible {t : RawTriple} (ht : Admissible t) : Admissible (swap t) :=
  ⟨ht.2.1, ht.1, (add_comm _ _).trans ht.2.2.1, ht.2.2.2.symm⟩

@[simp] lemma swap_swap (t : RawTriple) : swap (swap t) = t := rfl

@[simp] lemma swap_defect (t : RawTriple) : defect (swap t) = defect t := by
  simp only [defect, rad, swap, mul_comm t.2.1 t.1]

def orient (t : RawTriple) : RawTriple := if t.1 ≤ t.2.1 then t else swap t

lemma orient_spec {t : RawTriple} (ht : Admissible t) :
    Admissible (orient t) ∧ (orient t).1 ≤ (orient t).2.1 ∧ (orient t).2.2 = t.2.2 ∧
      defect (orient t) = defect t := by
  unfold orient
  split
  · exact ⟨ht, by assumption, rfl, rfl⟩
  · exact ⟨swap_admissible ht, le_of_not_ge (by assumption), rfl, swap_defect t⟩

lemma card_orient (s : Finset RawTriple) : #s ≤ 2 * #(s.image orient) := by
  let t := s.image orient
  have hs : s ⊆ t ∪ t.image swap := by
    intro i hi
    have h : orient i ∈ t := mem_image_of_mem orient hi
    by_cases h' : i.1 ≤ i.2.1
    · exact mem_union_left _ (by simpa [orient, h'] using h)
    · exact mem_union_right _ (mem_image.mpr ⟨_, h, by simp [orient, h']⟩)
  rw [two_mul]
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

private lemma absorb_length {η H Z : ℝ} (hη : 0 < η) (hH : 0 ≤ H) (hZ : 0 ≤ Z) :
    1 + H * exp Z ≤ (1 + η⁻¹) * exp (η * H) * exp Z := by
  have he := one_le_exp_iff.mpr (mul_nonneg hη.le hH)
  have he' := one_le_exp_iff.mpr hZ
  have hx : H ≤ η⁻¹ * exp (η * H) := by
    rw [← div_eq_inv_mul, le_div_iff₀ hη]
    linarith [add_one_le_exp (η * H)]
  rw [add_mul, one_mul, add_mul]
  exact add_le_add (one_le_mul_of_one_le_of_one_le he he')
    (mul_le_mul_of_nonneg_right hx (exp_pos _).le)

theorem IntervalBound.global {ε : ℝ} (hu : IntervalBound (ε / 2)) (he : 0 < ε) :
    DefectBound ε := by
  obtain ⟨C,hC,h⟩ := hu
  refine ⟨2 * C * (1 + (ε / 2)⁻¹), by positivity, ?_⟩
  intro H Z hH hZ s hs
  have h₁ := h H Z 0 H hH hZ hH (s.image orient) (by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    obtain ⟨ha,hb,hc⟩ := hs i hi
    obtain ⟨ha',ho,hs',hd⟩ := orient_spec ha
    rw [hs', hd, zero_add]
    obtain ⟨hp,hq⟩ := log_bounds ha'
    rw [hs'] at hq
    exact ⟨ha', ho, hb, hc, hp, hq.trans hb⟩)
  have h₂ : (#s : ℝ) ≤ 2 * (#(s.image orient) : ℝ) := by exact_mod_cast card_orient s
  refine h₂.trans ((mul_le_mul_of_nonneg_left h₁ (by norm_num)).trans ?_)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (absorb_length (show 0 < ε / 2 by positivity) hH hZ) (by positivity)) (by norm_num)).trans ?_
  rw [exp_add Z, show ε * H = ε / 2 * H + ε / 2 * H by ring, exp_add]
  exact le_of_eq (by ring)

end AbcCounting
