module

public import TruthMines.Results.FiveBody.Visits

/-!
# Entry through a size or exterior-distance boundary
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

def visitRegion (S Q : ℝ → ℝ) (q T : ℝ) :=
  {t : ℝ | t ∈ Icc 0 T ∧ S t ≤ 2 ∧ q ≤ Q t}

variable {S Q : ℝ → ℝ} {q T : ℝ}

lemma visitRegion_compact (hS : ContinuousOn S (Icc 0 T)) (hQ : ContinuousOn Q (Icc 0 T)) :
    IsCompact (visitRegion S Q q T) := by
  apply isCompact_Icc.of_isClosed_subset _ (fun t ht => ht.1)
  have he : visitRegion S Q q T =
      {t | t ∈ Icc 0 T ∧ S t ≤ 2} ∩ {t | t ∈ Icc 0 T ∧ q ≤ Q t} := by
    ext
    simp [visitRegion]
    tauto
  rw [he]
  exact (isClosed_Icc.isClosed_le hS continuousOn_const).inter
    (isClosed_Icc.isClosed_le continuousOn_const hQ)

lemma visitRegion_left (hS : ContinuousOn S (Icc 0 T)) (hQ : ContinuousOn Q (Icc 0 T))
    (h₀ : Q 0 < q) {t : ℝ} (ht : t ∈ Icc 0 T) (hs : S t < 2) (hq : q < Q t) :
    visitRegion S Q q T ∈ 𝓝[≤] t := by
  have ht' : t ∈ Ioc 0 T := ⟨ht.1.lt_of_ne (by rintro rfl; linarith),ht.2⟩
  have hm := Icc_mem_nhdsLE_of_mem ht'
  have hu := nhdsWithin_le_of_mem hm
  have h₁ := (hS t ht).mono_left hu
  have h₂ := (hQ t ht).mono_left hu
  filter_upwards [hm,h₁.eventually_lt_const hs,h₂.eventually_const_lt hq] with u hu' h₃ h₄
  exact ⟨hu',h₃.le,h₄.le⟩

lemma visit_entry (hS : ContinuousOn S (Icc 0 T)) (hQ : ContinuousOn Q (Icc 0 T))
    (h₀ : Q 0 < q) {a : ℝ} (ha : a ∈ visitRegion S Q q T)
    (he : visitRegion S Q q T ∉ 𝓝[≤] a) : S a = 2 ∨ Q a = q := by
  rcases ha.2.1.eq_or_lt with h|h
  · exact Or.inl h
  rcases ha.2.2.eq_or_lt with h'|h'
  · exact Or.inr h'.symm
  exact (he (visitRegion_left hS hQ h₀ ha.1 h h')).elim

/-- A dichotomy useful when a slow visit suffices by itself. Either the
whole trajectory has incoming cost at least c, or the sum of all important
work is controlled by the incoming cost with the same factor C as on a
single visit. -/
theorem sum_incoming (hS : ContinuousOn S (Icc 0 T)) (hQ : ContinuousOn Q (Icc 0 T))
    (h₀ : Q 0 < q) {E : Set ℝ} (hE : ∀ t ∈ E, t ∈ Icc 0 T ∧ S t < 2 ∧ q < Q t)
    (f g : ℝ → ENNReal) (C c : ENNReal)
    (hcost : ∀ a b, a < b → Icc a b ⊆ visitRegion S Q q T → (S a = 2 ∨ Q a = q) →
      (∃ t ∈ E, t ∈ Ioc a b) →
      c ≤ (∫⁻ t in Icc a b, g t) ∨ (∫⁻ t in Icc a b, f t) ≤ C * ∫⁻ t in Icc a b, g t) :
    c ≤ (∫⁻ t in Icc 0 T, g t) ∨ (∫⁻ t in E, f t) ≤ C * ∫⁻ t in Icc 0 T, g t := by
  have hsub : visitRegion S Q q T ⊆ Icc 0 T := fun _ h => h.1
  have hl : ∀ t ∈ E, visitRegion S Q q T ∈ 𝓝[≤] t := by
    intro t ht
    obtain ⟨h₁,h₂,h₃⟩ := hE t ht
    exact visitRegion_left hS hQ h₀ h₁ h₂ h₃
  refine or_iff_not_imp_left.mpr fun h => ?_
  refine (sum_visit_cost (visitRegion_compact hS hQ) hl f g C ?_).trans
    (mul_le_mul_right (lintegral_mono_set hsub) C)
  intro a b hab hi he ht
  have hu := visit_entry hS hQ h₀ (hi (left_mem_Icc.mpr hab.le)) he
  exact (hcost a b hab hi hu ht).resolve_left fun h' =>
    h (h'.trans (lintegral_mono_set (hi.trans hsub)))

end TruthMines.FiveBody
