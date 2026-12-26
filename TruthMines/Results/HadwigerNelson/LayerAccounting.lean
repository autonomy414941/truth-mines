module

public import TruthMines.Results.HadwigerNelson.SweepLayer

/-!
# Accounting for the continuous sweep

A lower bound on an integral is witnessed by a bounded measurable
minorant. This lets us add the bounds even when the pointwise budget
is expressed in terms of a cut that varies with the height.
-/

@[expose] public noncomputable section

open MeasureTheory Set Real Function
open scoped Classical

namespace TruthMines.Results.HadwigerNelson

/-- A measurable minorant of `budget` on the height-by-distance rectangle. -/
def Earns (budget : ℝ → ℝ → ℝ) (amount : ℝ) : Prop :=
  ∃ (f : ℝ → ℝ → ℝ) (M : ℝ), Measurable (fun x : ℝ × ℝ => f x.1 x.2) ∧
    (∀ t u, |f t u| ≤ M) ∧
    (∀ t ∈ Icc (1/4:ℝ) (3/8), ∀ u ∈ Icc (0:ℝ) sweepDepth, f t u ≤ budget t u) ∧
    amount ≤ ∫ t in (1/4:ℝ)..3/8, ∫ u in (0:ℝ)..sweepDepth, f t u

theorem ii_section {f : ℝ → ℝ → ℝ} {M : ℝ}
    (hm : Measurable (fun x : ℝ × ℝ => f x.1 x.2)) (hb : ∀ t u, |f t u| ≤ M) (t : ℝ) :
    IntervalIntegrable (f t) volume 0 sweepDepth :=
  ii_of_bound (hm.comp (show Measurable fun u => (t, u) by fun_prop)) (hb t) _ _

theorem ii_rectangle {f : ℝ → ℝ → ℝ} {M : ℝ}
    (hm : Measurable (fun x : ℝ × ℝ => f x.1 x.2)) (hb : ∀ t u, |f t u| ≤ M)
    {g : ℝ → ℝ} (hg : Measurable g) (a b : ℝ) :
    IntervalIntegrable (fun t => ∫ u in (0:ℝ)..sweepDepth, f (g t) u) volume a b :=
  ii_of_bound ((measurable_interval _ _ hm).comp hg) (fun _ => abs_interval (hb _)) _ _

namespace Earns

variable {α β γ : ℝ → ℝ → ℝ} {A B C : ℝ}

theorem zero (h : ∀ t ∈ Icc (1/4:ℝ) (3/8), ∀ u ∈ Icc (0:ℝ) sweepDepth, 0 ≤ α t u) :
    Earns α 0 := by
  exact ⟨fun _ _ => 0, 0, measurable_const, by simp, h, by simp⟩

theorem mono (ha : Earns α A)
    (h : ∀ t ∈ Icc (1/4:ℝ) (3/8), ∀ u ∈ Icc (0:ℝ) sweepDepth, α t u ≤ β t u)
    (hB : B ≤ A) : Earns β B := by
  obtain ⟨f, M, hm, hb, hf, he⟩ := ha
  exact ⟨f, M, hm, hb, fun t ht u hu => (hf t ht u hu).trans (h t ht u hu), hB.trans he⟩

theorem add (ha : Earns α A) (hb : Earns β B)
    (h : ∀ t ∈ Icc (1/4:ℝ) (3/8), ∀ u ∈ Icc (0:ℝ) sweepDepth, α t u + β t u ≤ γ t u)
    (hC : C ≤ A + B) : Earns γ C := by
  obtain ⟨f, M, hm, hf, hl, he⟩ := ha
  obtain ⟨g, N, hn, hg, hr, hd⟩ := hb
  refine ⟨fun t u => f t u + g t u, M+N, hm.add hn,
    fun t u => (abs_add_le ..).trans (add_le_add (hf t u) (hg t u)),
    fun t ht u hu => (add_le_add (hl _ ht _ hu) (hr _ ht _ hu)).trans (h _ ht _ hu), ?_⟩
  simp_rw [intervalIntegral.integral_add (ii_section hm hf _) (ii_section hn hg _)]
  rw [intervalIntegral.integral_add (ii_rectangle hm hf (g := fun t => t) measurable_id _ _)
    (ii_rectangle hn hg (g := fun t => t) measurable_id _ _)]
  exact hC.trans (add_le_add he hd)

end Earns

/-- Restrict a budget to a half-open height interval. -/
def withinBand (a b : ℝ) (f : ℝ → ℝ → ℝ) (t u : ℝ) : ℝ :=
  if t ∈ Ioc a b then f t u else 0

theorem restrict_ribbon (S : Finset ℝ) (rev : Bool) {p q : Ramp} {F : Forecast}
    (hp : p.Valid) (hq : q.Valid) (hn : p.Nested q) (hf : F.Valid)
    {a b h c L T : ℝ} (n : ℕ) (hl : 0 ≤ L) (hT : F.upper q.margin ≤ T)
    (hfit' : n = 0 ∨ T + (n+1:ℝ)*L ≤ h) (hc : MeanBound p q F c)
    (ha : 1/4 ≤ a) (hab : a ≤ b) (hb : b ≤ 3/8)
    (hh : 0 ≤ h) (ht : h ≤ turn)
    (hs : h ≤ 2157 / 1000 * (b-a)) :
    Earns (withinBand a b (ribbon S rev p q F))
      (patchReward S p q F h c L T n) := by
  let f := ribbon S rev p q F
  refine ⟨withinBand a b f, S.card * (q.margin * q.rate),
    Measurable.ite (measurableSet_Ioc.preimage measurable_fst) (by unfold f; fun_prop)
      measurable_const, ?_, fun _ _ _ _ => le_rfl, ?_⟩
  · intro t u
    unfold withinBand
    split
    · exact abs_ribbon S rev F hp hq hn t u
    · rw [abs_zero]
      exact (abs_nonneg _).trans (abs_ribbon S rev F hp hq hn t u)
  have he : (fun t => ∫ u in (0:ℝ)..sweepDepth, withinBand a b f t u) =
      (Ioc a b).indicator (fun t => ∫ u in (0:ℝ)..sweepDepth, f t u) := by
    funext t
    by_cases h : t ∈ Ioc a b <;> simp [h, withinBand]
  refine le_trans (ribbon_bound S rev hp hq hn hf n hl hT hfit' hc ha hab hb hh ht hs) (le_of_eq ?_)
  rw [he, intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le (by norm_num),
    setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr (Ioc_subset_Ioc ha hb)]

/-- Disjoint height intervals may be combined within a layer. -/
theorem join_bands {f : ℝ → ℝ → ℝ} {a b c d A B C : ℝ}
    (ha : Earns (withinBand b c f) A) (hb : Earns (withinBand c d f) B)
    (h : ∀ t u, 0 ≤ f t u) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hc : C ≤ A+B) :
    Earns (withinBand a d f) C := by
  refine ha.add hb ?_ hc
  intro t _ u _
  unfold withinBand
  by_cases ht : t ≤ c
  · rw [ite_eq_right (show t ∉ Ioc c d from fun hm => not_lt.mpr ht hm.1), add_zero]
    split
    next hm => rw [ite_eq_left (show t ∈ Ioc a d from ⟨hab.trans_lt hm.1, hm.2.trans hcd⟩)]
    next => split <;> [exact h _ _; exact le_rfl]
  · rw [ite_eq_right (show t ∉ Ioc b c from fun hm => ht hm.2), zero_add]
    split
    next hm => rw [ite_eq_left (show t ∈ Ioc a d from ⟨(hab.trans hbc).trans_lt hm.1, hm.2⟩)]
    next => split <;> [exact h _ _; exact le_rfl]

end TruthMines.Results.HadwigerNelson
