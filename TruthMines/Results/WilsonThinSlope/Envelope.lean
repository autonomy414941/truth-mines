module
public import TruthMines.Results.WilsonThinSlope.Statement
public import TruthMines.Results.WilsonThinSlope.Split
public import TruthMines.Results.WilsonThinSlope.LowLead
public import TruthMines.Results.WilsonThinSlope.CovBounds


@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators Real ComplexConjugate

namespace TruthMines.Results.WilsonThinSlope

noncomputable section

def state (n : ℕ) (k : X) : Parameters := (gradient k, cov n k)
def leftEnd (k : X) : Parameters := (flatG (direction k), flatCov (direction k))
def rightEnd (n : ℕ) (k : X) : Parameters := (flatG (direction k), gPart n • eye)

lemma blend_norm {a b : Block} {B : ℝ} (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B) (t : ℝ) :
    ‖blend t a b‖ ≤ B := by
  have ht := (mix_pos t).le
  have hs := sub_nonneg.mpr (mix_le t)
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ht, Real.norm_of_nonneg hs]
  exact (add_le_add (mul_le_mul_of_nonneg_left ha ht) (mul_le_mul_of_nonneg_left hb hs)).trans
    (le_of_eq (by ring))

lemma blend_lead {a b : Block} {δ : ℝ} (ha : Lead δ a) (hb : Lead δ b) (t : ℝ) :
    Lead δ (blend t a b) := by
  intro i
  simp only [blend, Pi.add_apply, Pi.smul_apply, Complex.add_re, Complex.smul_re, smul_eq_mul]
  have h := add_le_add (mul_le_mul_of_nonneg_left (ha i) (mix_pos t).le)
    (mul_le_mul_of_nonneg_left (hb i) (sub_nonneg.mpr (mix_le t)))
  linarith

lemma state_leads :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n, 2 ≤ n → ∀ k ∈ zone, k ≠ 0 →
      ∀ x ∈ ({state n k,leftEnd k,rightEnd n k} : Set Parameters),
        Lead δ x.2 ∧ δ ≤ strength x.1 := by
  obtain ⟨c,hc,hc',hs⟩ := sinc_floor
  let δ := min (c^2) (1/32)
  have h₁ : δ ≤ c^2 := min_le_left _ _
  have h₂ : δ ≤ 1/32 := min_le_right _ _
  refine ⟨δ,by unfold δ; positivity, fun n hn k hk h0 x hx => ?_⟩
  have h₃ : δ ≤ strength (flatG (direction k)) := by
    rw [strength_flat (direction_unit h0)]
    linarith
  rcases hx with rfl|rfl|hx
  · refine ⟨blend_lead (a := low n k) (b := high n k) ?_ ?_ _,
      h₁.trans (strength_low hc hs hk h0)⟩
    · exact fun i => h₁.trans (low_lead hc hc' hs hn hk h0 i)
    · exact fun i => h₂.trans (high_lead hn hk i)
  · refine ⟨?_, h₃⟩
    intro i
    simp [leftEnd, flatCov, flatP, diag, jet]
    linarith
  · rw [mem_singleton_iff] at hx
    subst x
    refine ⟨?_, h₃⟩
    intro i
    simp [rightEnd, eye, atom, jet]
    linarith [gPart_lower hn]

lemma envelope :
    ∃ B : ℝ, 0 < B ∧ ∀ n, 2 ≤ n → ∀ k ∈ zone, k ≠ 0 →
      ‖low n k‖ ≤ B ∧ ‖high n k‖ ≤ B ∧
      ∀ x ∈ ({state n k,leftEnd k,rightEnd n k} : Set Parameters), ‖x‖ ≤ B := by
  obtain ⟨C,hC,H⟩ := central_bounds
  obtain ⟨D,hD,J⟩ := low_control
  obtain ⟨E,hE,F⟩ := high_control
  obtain ⟨M,hM,G⟩ := part_bound
  let B := C+M+(D+E)*(2*π)
  have hA : C+M ≤ B := le_add_of_nonneg_right (by positivity)
  have h₁ : C ≤ B := by linarith
  have h₂ : M ≤ B := by linarith
  refine ⟨B,by linarith,fun n hn k hk h0 => ?_⟩
  obtain ⟨_,hf,hg,hu,_⟩ := H n hn k hk h0
  have hl : ‖low n k‖ ≤ B := by
    apply (norm_le_norm_sub_add _ (flatCov (direction k))).trans
    unfold B
    nlinarith [J n hn k hk h0, mul_le_mul_of_nonneg_left (norm_zone hk) hD.le, Real.pi_pos]
  have hj : ‖high n k‖ ≤ B := by
    apply (norm_le_norm_sub_add _ (gPart n • eye)).trans
    unfold B
    nlinarith [F n hn k hk, G n, mul_le_mul_of_nonneg_left (norm_zone hk) hE.le, Real.pi_pos]
  refine ⟨hl,hj,fun x hx => ?_⟩
  rcases hx with rfl|rfl|hx
  · rw [state,Prod.norm_def]
    exact max_le (hg.trans h₁) (blend_norm hl hj _)
  · rw [leftEnd,Prod.norm_def]
    exact max_le (hu.trans h₁) (hf.trans h₁)
  · rw [mem_singleton_iff] at hx
    rw [hx,rightEnd,Prod.norm_def]
    exact max_le (hu.trans h₁) ((G n).trans h₂)

lemma uniform_good :
    ∃ δ B : ℝ, 0 < δ ∧ ∀ n, 2 ≤ n → ∀ k ∈ zone, k ≠ 0 →
      state n k ∈ good δ B ∧ leftEnd k ∈ good δ B ∧ rightEnd n k ∈ good δ B := by
  obtain ⟨δ,hδ,H⟩ := state_leads
  obtain ⟨B,_,F⟩ := envelope
  refine ⟨δ,B,hδ,fun n hn k hk h0 => ?_⟩
  have h (x) (hx : x ∈ ({state n k,leftEnd k,rightEnd n k} : Set Parameters)) :
      x ∈ good δ B := ⟨(F n hn k hk h0).2.2 x hx,H n hn k hk h0 x hx⟩
  exact ⟨h _ (by simp),h _ (by simp),h _ (by simp)⟩

end

end TruthMines.Results.WilsonThinSlope
