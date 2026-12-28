module

public import TruthMines.Results.FewDistances.ThreeDistance64.Questions
public import TruthMines.Results.FewDistances.ThreeDistance64.MetricReduction
public import Mathlib.Data.Finset.Max

/-! # Connecting the ordered normalized palette to the exact target -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

theorem positive_palette_divisor (D : Finset ℝ)
    (hne : D.Nonempty) (hD : D.card ≤ 3) (hpos : ∀ d ∈ D, 0 < d) :
    ∃ r b c : ℝ, 0 < r ∧ 1 < b ∧ b < c ∧
      ∀ d ∈ D, InPalette b c (d / r) := by
  classical
  let r := D.min' hne
  have hrm : r ∈ D := Finset.min'_mem _ _
  have hr : 0 < r := hpos r hrm
  let U := D.erase r
  by_cases hU : U.Nonempty
  · let t := U.min' hU
    have htm : t ∈ U := Finset.min'_mem _ _
    have ht' := Finset.mem_erase.mp htm
    have hrt : r < t := lt_of_le_of_ne (Finset.min'_le D t ht'.2) ht'.1.symm
    have hb : 1 < t / r := (lt_div_iff₀ hr).2 (by simpa only [one_mul] using hrt)
    let W := U.erase t
    have hcardU : U.card + 1 = D.card := Finset.card_erase_add_one hrm
    have hcardW : W.card + 1 = U.card := Finset.card_erase_add_one htm
    have hW1 : W.card ≤ 1 := by omega
    by_cases hW : W.Nonempty
    · obtain ⟨z, hz⟩ := hW
      have hz' := Finset.mem_erase.mp hz
      have htz : t < z := lt_of_le_of_ne (Finset.min'_le U z hz'.2) hz'.1.symm
      refine ⟨r, t / r, z / r, hr, hb, div_lt_div_of_pos_right htz hr, ?_⟩
      intro d hd
      by_cases h₁ : d = r
      · subst d
        exact Or.inr (Or.inl (div_self hr.ne'))
      have hdU : d ∈ U := Finset.mem_erase.mpr ⟨h₁, hd⟩
      by_cases h₂ : d = t
      · subst d
        exact Or.inr (Or.inr (Or.inl rfl))
      have hdW : d ∈ W := Finset.mem_erase.mpr ⟨h₂, hdU⟩
      have hdz := Finset.card_le_one.mp hW1 d hdW z hz
      subst d
      exact Or.inr (Or.inr (Or.inr rfl))
    · refine ⟨r, t / r, t / r + 1, hr, hb, by linarith, ?_⟩
      intro d hd
      by_cases h₁ : d = r
      · subst d
        exact Or.inr (Or.inl (div_self hr.ne'))
      have hdU : d ∈ U := Finset.mem_erase.mpr ⟨h₁, hd⟩
      by_cases h₂ : d = t
      · subst d
        exact Or.inr (Or.inr (Or.inl rfl))
      exact (hW ⟨d, Finset.mem_erase.mpr ⟨h₂, hdU⟩⟩).elim
  · refine ⟨r, 2, 3, hr, by norm_num, by norm_num, ?_⟩
    intro d hd
    by_cases h₁ : d = r
    · subst d
      exact Or.inr (Or.inl (div_self hr.ne'))
    exact (hU ⟨d, Finset.mem_erase.mpr ⟨h₁, hd⟩⟩).elim

universe u

/-- It is enough to prove the theorem for the ordered normalized palette,
including zero for pairs of coincident marks. -/
theorem threeDistance64_of_normalized
    (h : ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (T : Finset E) (b c : ℝ), Module.finrank ℝ E = 3 → 1 < b → b < c →
      (∀ x ∈ T, ∀ y ∈ T, InPalette b c ‖x - y‖) → T.card ≤ 64) :
    ThreeDistance64Statement.{u} := by
  classical
  intro E _ _ _ S D hd hD hdist
  by_cases hs : S.card ≤ 1
  · omega
  have hn : 1 < S.card := Nat.lt_of_not_ge hs
  let D' := D.filter (fun t => 0 < t)
  have pmem (x y : E) (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
      ‖x - y‖ ∈ D' := by
    apply Finset.mem_filter.mpr
    refine ⟨?_, norm_pos_iff.mpr (sub_ne_zero.mpr hxy)⟩
    simpa only [dist_eq_norm] using hdist x hx y hy hxy
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hn
  have hD'n : D'.Nonempty := ⟨‖x - y‖, pmem x y hx hy hxy⟩
  have hD'c : D'.card ≤ 3 := (Finset.card_filter_le _ _).trans hD
  have hD'p (d : ℝ) (hm : d ∈ D') : 0 < d := (Finset.mem_filter.mp hm).2
  obtain ⟨r, b, c, hr, hb, hc, hp⟩ := positive_palette_divisor D' hD'n hD'c hD'p
  let f (z : E) : E := (r⁻¹ : ℝ) • z
  have hf : Function.Injective f := by
    intro z w he
    have hw := congrArg (fun v : E => r • v) he
    simpa [f, smul_smul, mul_inv_cancel₀ hr.ne'] using hw
  have hscaled (z w : E) : ‖f z - f w‖ = ‖z - w‖ / r := by
    change ‖(r⁻¹ : ℝ) • z - r⁻¹ • w‖ = ‖z - w‖ / r
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hr.le),
      div_eq_mul_inv, mul_comm]
  have hnT : ∀ z ∈ S.image f, ∀ w ∈ S.image f, InPalette b c ‖z - w‖ := by
    intro z hz w hw
    obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hw
    by_cases he : z' = w'
    · subst w'
      exact Or.inl (by simp)
    rw [hscaled]
    exact hp _ (pmem z' w' hz' hw' he)
  simpa only [Finset.card_image_of_injective S hf] using h E (S.image f) b c hd hb hc hnT

end TruthMines.FewDistances.ThreeDistance64
