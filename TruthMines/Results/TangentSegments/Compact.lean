module

public import TruthMines.Results.TangentSegments.Statement
import Mathlib.Tactic.Linarith

/-! Uniform bounds over a compact interval of normalized coefficients. -/

public section

namespace TruthMines.Results.TangentSegments

open Matrix Filter Set Topology

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {X : Type*} [TopologicalSpace X]


theorem interval_bounds {f : X × ℝ → ℝ} (hf : Continuous f) (x₀ : X)
    (h : ∀ z ∈ Icc (0 : ℝ) 1, 0 < f (x₀,z)) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ᶠ x in 𝓝 x₀, ∀ z ∈ Icc (0 : ℝ) 1, f (x,z) ∈ Icc a b := by
  have hs : (Icc (0 : ℝ) 1).Nonempty := nonempty_Icc.mpr zero_le_one
  have hc : Continuous (fun z => f (x₀,z)) :=
    hf.comp (continuous_const.prodMk continuous_id)
  obtain ⟨l, hl, hmin⟩ := isCompact_Icc.exists_isMinOn hs hc.continuousOn
  obtain ⟨r, hr, hmax⟩ := isCompact_Icc.exists_isMaxOn hs hc.continuousOn
  let a := f (x₀,l) / 2
  let b := f (x₀,r) + 1
  have ha : a < f (x₀,l) := half_lt_self (h l hl)
  have hb : f (x₀,r) < b := lt_add_one _
  have ho : IsOpen (f ⁻¹' Ioo a b) := isOpen_Ioo.preimage hf
  have hi : ({x₀} : Set X) ×ˢ Icc (0 : ℝ) 1 ⊆ f ⁻¹' Ioo a b := by
    rintro ⟨x,z⟩ ⟨hx,hz⟩
    have hx' : x = x₀ := hx
    subst x
    exact ⟨ha.trans_le (hmin hz), lt_of_le_of_lt (hmax hz) hb⟩
  obtain ⟨u, v, hu, _, hux, hvz, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc ho hi
  refine ⟨a, b, half_pos (h l hl), (h r hr).trans hb, ?_⟩
  filter_upwards [hu.eventually_mem (hux (mem_singleton x₀))] with x hx
  intro z hz
  have hh : f (x,z) ∈ Ioo a b := huv ⟨hx,hvz hz⟩
  exact Ioo_subset_Icc_self hh

theorem normalize_parameters (u v w : ℝ) (hu : 0 ≤ u) (hm : 0 ≤ v*w) :
    ∃ z ∈ Icc (0 : ℝ) 1, (u + v*w) * z = u := by
  rcases (add_nonneg hu hm).eq_or_lt with h | h
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [mul_zero]; linarith⟩
  exact ⟨u / (u + v*w), ⟨div_nonneg hu h.le,
    (div_le_one h).mpr (le_add_of_nonneg_right hm)⟩, mul_div_cancel₀ _ h.ne'⟩

theorem normalized_continuous (x₀ : X) (A E : X → Matrix ι ι ℝ)
    (B : X → Matrix ι κ ℝ) (C : X → Matrix κ ι ℝ) (D : X → Matrix κ κ ℝ)
    (hA : Continuous A) (hE : Continuous E) (hB : Continuous B) (hC : Continuous C)
    (hD : Continuous D) :
    Continuous fun p : X × ℝ => (D x₀).det *
      (fromBlocks (p.2 • A p.1 + (1-p.2) • E p.1) (B p.1) ((1-p.2) • C p.1) (D p.1)).det := by
  have h : Continuous (fun p : X × ℝ => 1 - p.2) := continuous_const.sub continuous_snd
  exact continuous_const.mul
    ((((continuous_snd.smul (hA.comp continuous_fst)).add
      (h.smul (hE.comp continuous_fst))).matrix_fromBlocks (hB.comp continuous_fst)
      (h.smul (hC.comp continuous_fst)) (hD.comp continuous_fst)).matrix_det)


end TruthMines.Results.TangentSegments
