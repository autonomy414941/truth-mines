module

public import TruthMines.Results.SubextremalKerrHorizonGluing.CollarFields

/-!
# Smooth positive substitution with a uniform lower bound
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar


open Superposition TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


def protect (d t : ℝ) := t * Real.smoothTransition (t/d) + d * (1-Real.smoothTransition (t/d))

lemma protect_eq {d t : ℝ} (hd : 0 < d) (ht : d ≤ t) : protect d t = t := by
  simp [protect, Real.smoothTransition.one_of_one_le ((one_le_div hd).mpr ht)]

lemma protect_pos {d : ℝ} (hd : 0 < d) (t : ℝ) : 0 < protect d t := by
  by_cases h : d ≤ t
  · rw [protect_eq hd h]; exact hd.trans_le h
  by_cases h' : t ≤ 0
  · simpa [protect, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg h' hd.le)]
      using hd
  have ht := lt_of_not_ge h'
  have hχ := Real.smoothTransition.le_one (t/d)
  have hpos := mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (sub_nonneg.mpr hχ)
  unfold protect
  linarith

lemma protect_smooth (d : ℝ) : ContDiff ℝ ∞ (protect d) := by
  have h : ContDiff ℝ ∞ (fun t : ℝ => Real.smoothTransition (t/d)) :=
    Real.smoothTransition.contDiff.comp (contDiff_id.div_const d)
  exact (contDiff_id.mul h).add (contDiff_const.mul (contDiff_const.sub h))

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {P : Patch}
    {s r : ℕ} {f g : Field X}

/-- Strict positivity uniformly on the open cylinder for nearby parameters. -/
def Lower (P : Patch) (f : Field X) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ᶠ q in P.near X, d ≤ f q.1 q.2

omit [NormedSpace ℝ X] in
theorem Lower.pos (h : Lower P f) : ∀ᶠ q in P.near X, 0 < f q.1 q.2 := by
  obtain ⟨d,hd,h⟩ := h
  exact h.mono fun q hq => hd.trans_le hq

omit [NormedSpace ℝ X] in
theorem Lower.mul (hf : Lower P f) (hg : Lower P g) : Lower P (fun x z => f x z * g x z) := by
  obtain ⟨a,ha,h⟩ := hf
  obtain ⟨b,hb,k⟩ := hg
  refine ⟨a*b,mul_pos ha hb,?_⟩
  filter_upwards [h,k] with q u v
  exact mul_le_mul u v hb.le (ha.le.trans u)

omit [NormedSpace ℝ X] in
theorem Lower.const {a : ℝ} (ha : 0 < a) : Lower P (fun (_ : X) _ => a) :=
  ⟨a,ha,Eventually.of_forall fun _ => le_rfl⟩

omit [NormedSpace ℝ X] in
theorem Lower.sq (hf : Lower P f) : Lower P (fun x z => (f x z)^2) := by
  simp only [pow_two]
  exact hf.mul hf

lemma Rep.protected (hf : Rep P s f) (h : Lower P f) {a : ℝ → ℝ}
    (ha : ∀ (d : ℝ), 0 < d → ContDiff ℝ ∞ (a ∘ protect d)) :
    Rep P s (fun x z => a (f x z)) := by
  obtain ⟨d,hd,h⟩ := h
  apply (hf.map (ha d hd)).congr
  filter_upwards [h] with q hq
  simp only [Function.comp_apply,protect_eq hd hq]

lemma Rep.inv (hf : Rep P s f) (h : Lower P f) : Rep P s (fun x z => (f x z)⁻¹) :=
  hf.protected h (a := fun t => t⁻¹)
    (fun d hd => (protect_smooth d).inv (fun t => (protect_pos hd t).ne'))

lemma Rep.div (hf : Rep P s f) (hg : Rep P s g) (h : Lower P g) :
    Rep P s (fun x z => f x z / g x z) := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv h)

lemma Rep.sqrt (hf : Rep P s f) (h : Lower P f) :
    Rep P s (fun x z => Real.sqrt (f x z)) :=
  hf.protected h (a := Real.sqrt)
    (fun d hd => (protect_smooth d).sqrt (fun t => (protect_pos hd t).ne'))

lemma Rep.log (hf : Rep P s f) (h : Lower P f) :
    Rep P s (fun x z => Real.log (f x z)) :=
  hf.protected h (a := Real.log)
    (fun d hd => (protect_smooth d).log (fun t => (protect_pos hd t).ne'))

end TruthMines.SubextremalKerrHorizonGluing.Collar
