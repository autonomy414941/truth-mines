module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SlabContrast
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonShapeGap

/-!
# A two-slab exit test for Wilson measures through auxiliary actions

The common extensive scalar in a comparison is unrestricted. The
input compares the small partition function from above and the large
one from below. Error bounds may include both winding and finite
range truncation errors. Only the original law uses transfer positivity.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSlabExit

open _root_.MeasureTheory SlabContrast WilsonShapeTwo

/-- Positive partition functions on the two geometries, with the
short partition function entered only once. -/
structure Pair where
  small : ℝ
  big : ℝ
  s : 0 < small
  b : 0 < big

def Pair.excess (P : Pair) := Real.log (P.small^2/P.big)

/-- The common scalar is additive on the logarithmic scale, occurring
with twice the multiplicity on the long torus. -/
def Match (P Q : Pair) (e : ℝ) : Prop :=
  ∃ v u w, Real.log P.small ≤ v + Real.log Q.small + u ∧
    2*v + Real.log Q.big ≤ Real.log P.big + w ∧ 2*u + w ≤ e

variable {P Q R : Pair} {e f v u w r : ℝ}

theorem Match.of_absolute
    (h : |Real.log P.small - v - Real.log Q.small| ≤ u)
    (g : |Real.log P.big - 2*v - Real.log Q.big| ≤ w) (he : 2*u+w ≤ e) :
    Match P Q e :=
  ⟨v, u, w, by linarith only [(abs_le.mp h).2], by linarith only [(abs_le.mp g).1], he⟩

theorem Match.same (P : Pair) : Match P P 0 :=
  ⟨0, 0, 0, by simp, by simp, by simp⟩

theorem Match.trans (h : Match P Q e) (g : Match Q R f) : Match P R (e+f) := by
  obtain ⟨v,u,w,h1,h2,h3⟩ := h
  obtain ⟨v',u',w',g1,g2,g3⟩ := g
  exact ⟨v+v', u+u', w+w', by linarith only [h1,g1], by linarith only [h2,g2],
    by linarith only [h3,g3]⟩

theorem telescope (A : ℕ → Pair) (err : ℕ → ℝ) (n : ℕ)
    (h : ∀ j < n, Match (A j) (A (j+1)) (err j)) :
    Match (A 0) (A n) (∑ j ∈ Finset.range n, err j) := by
  induction n with
  | zero => simpa using Match.same (A 0)
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (ih (fun j hj => h j (by omega))).trans (h n (by omega))

theorem Match.transport (h : Match P Q e) : P.excess ≤ Q.excess + e := by
  obtain ⟨v,u,w,h1,h2,h3⟩ := h
  rw [Pair.excess, Pair.excess, Real.log_div (pow_pos P.s _).ne' P.b.ne',
    Real.log_div (pow_pos Q.s _).ne' Q.b.ne', Real.log_pow, Real.log_pow]
  push_cast
  linarith only [h1,h2,h3]

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] {F G : X × Y → ℝ}

/-- An exact positive two-slab representation of the terminal pair.
The kernels may contain hard restrictions. -/
structure EndLaw (μ : Measure X) (ν : Measure Y) (Q : Pair) (F G : X × Y → ℝ) : Prop where
  mf : Measurable F
  mg : Measurable G
  pf : ∀ z, 0 ≤ F z
  pg : ∀ z, 0 ≤ G z
  brief : Integrable (short F G) (μ.prod ν) ∧ (∫ z, short F G z ∂μ.prod ν) = Q.small
  full : Integrable (sewn F G) ((μ.prod ν).prod (μ.prod ν)) ∧
    (∫ z, sewn F G z ∂(μ.prod ν).prod (μ.prod ν)) = Q.big

/-- The only numerical input uses two independent copies of the short
geometry. In particular no ratio of rare-event probabilities occurs. -/
def Budget (μ : Measure X) (ν : Measure Y) (Q : Pair) (F G : X × Y → ℝ) (j : ℝ) : Prop :=
  (∫ z, bill F G z ∂(μ.prod ν).prod (μ.prod ν)) ≤ j * Q.small^2

theorem EndLaw.log_le (h : EndLaw μ ν Q F G) {j : ℝ} (hj : j < 1)
    (hc : Budget μ ν Q F G j) : Q.excess ≤ j / (1-j) := by
  have hs := (two_slabs h.mf h.mg h.pf h.pg h.brief.1 h.full.1).2.1
  rw [h.brief.2, h.full.2] at hs
  unfold Budget at hc
  have hb : (1-j)*Q.small^2 ≤ Q.big := by linarith only [hs,hc]
  have hp : 0 < 1-j := by linarith only [hj]
  apply (Real.log_le_sub_one_of_pos (div_pos (pow_pos Q.s 2) Q.b)).trans
  rw [sub_le_iff_le_add, show j/(1-j)+1 = 1/(1-j) by field_simp; ring]
  rw [div_le_div_iff₀ Q.b hp, one_mul, mul_comm]
  exact hb

variable (N : ℕ) (β : ℝ) (t : ℕ) [NeZero t]

/-- The only pair on which spectral positivity will be used. -/
def original : Pair where
  small := box N β t (2*t) (2*t) (2*t)
  big := box N β (2*t) (2*t) (2*t) (2*t)
  s := box_pos _ _ _ _ _ _
  b := box_pos _ _ _ _ _ _

variable {N β t} {L p : ℕ} [NeZero L] [NeZero p]

theorem short_bound (h : EndLaw μ ν Q F G) (hs : Match (original N β t) Q e)
    (he : e ≤ 0.012) (hc : Budget μ ν Q F G 0.0176) : seam N β t ≤ 0.03 := by
  change (original N β t).excess ≤ _
  exact hs.transport.trans (by linarith only [h.log_le (by norm_num) hc, he])

/-- End-to-end from a bounded average on an auxiliary law to a uniform
physical Wilson transfer estimate and a bound on the original symmetric
or longer torus. No reflection positivity of the auxiliary law is used. -/
theorem exit (hβ : 0 ≤ β) (h : EndLaw μ ν Q F G)
    (hs : Match (original N β t) Q e) (he : e ≤ 0.012)
    (hc : Budget μ ν Q F G 0.0176)
    (hr : 0 < r) (ht : r*(t:ℝ) ≤ 0.0158) (hL : 2*t ≤ L) (hp : L ≤ p) :
    Separated N hβ L L L (Real.exp (-r)) ∧ Real.exp (-r) < 1 ∧
    ratio N β p L L L - 1 ≤ Real.exp (-r*p) :=
  spectrum_and_trace hβ (short_bound h hs he hc) hr ht hL hp

/-- A larger allowed loss for even lifted periods. -/
theorem even_exit (hβ : 0 ≤ β) (h : EndLaw μ ν Q F G)
    (hs : Match (original N β (2*t)) Q e) (he : e ≤ 0.012)
    (hc : Budget μ ν Q F G 0.0314)
    (hr : 0 ≤ r) (ht : r*↑(2*t) ≤ 0.00212) (hL : 2*(2*t) ≤ L) :
    Anchor N hβ L (Real.exp (-r)) := by
  apply even_large_rate hβ _ hr ht hL
  change (original N β (2*t)).excess ≤ _
  exact hs.transport.trans (by linarith only [h.log_le (by norm_num) hc, he])

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSlabExit
