module

public import TruthMines.ThermalPressure.Torus

/-!
# Compactness and the loss of a thermal band
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic WilsonThermal
open scoped ENNReal InnerProductSpace ComplexConjugate

open TruthMines.YangMills4DPlaquetteCorrelationLength
open Filter Topology

private def slack (j : ℕ) : ℝ := ((j:ℝ)+2)⁻¹

private theorem slack_pos (j : ℕ) : 0 < slack j := by unfold slack; positivity

private theorem slack_lt (j : ℕ) : slack j < 1 :=
  inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) j])

private theorem slack_zero : Tendsto slack atTop (𝓝 0) :=
  (tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop).inv_tendsto_atTop

private theorem pass_difference {X Y : ℕ → ℝ} {x y r β : ℝ} {n k : ℕ} {j : ℕ → ℕ}
    (hx : Tendsto X atTop (𝓝 x)) (hy : Tendsto Y atTop (𝓝 y))
    (hj : Tendsto j atTop atTop)
    (h : ∀ᶠ i in atTop, X i - Y i ≤
      β^2 * (r^(n+1) + (1-(1-slack (j i))^k) + slack (j i))) :
    x-y ≤ β^2 * r^(n+1) := by
  have hd := slack_zero.comp hj
  have h1 := (((hd.const_sub 1).pow k).const_sub 1).const_add (r^(n+1))
  have hl := ((h1.add hd).const_mul (β^2))
  simpa using le_of_tendsto_of_tendsto (hx.sub hy) hl h

/-- Absence of uniform weight up to any fixed q below one would produce
a periodic weak limit with small nonstationary differences at every delay. -/
theorem fast_limit {β r : ℝ} (hβ : 0 ≤ β) (hr : 0 ≤ r)
    (h : ¬∃ q δ : ℝ, 0 < q ∧ q < 1 ∧ 0 < δ ∧ ∃ N : ℕ,
      ∀ (L : ℕ) [NeZero L] (m : ℕ), N ≤ L → N ≤ m →
        δ * L^3 ≤ magneticMass L hβ (2*m) r q) :
    ∃ μ : ProbabilityMeasure (InfiniteGaugeConfig 2), IsEvenTimePeriodicLimit 2 β μ ∧
      ∀ n k : ℕ, plaquetteAxialCorrelator β μ (n+1) - plaquetteAxialCorrelator β μ (n+1+k)
        ≤ β^2 * r^(n+1) := by
  have bad (j : ℕ) : ∃ (L : ℕ) (hl : NeZero L) (m : ℕ), j+1 ≤ L ∧ j+1 ≤ m ∧
      magneticMass L hβ (2*m) r (1 - slack j) < slack j * L^3 := by
    by_contra! hn
    apply h
    refine ⟨1-slack j, slack j, sub_pos.mpr (slack_lt j),
      sub_lt_self _ (slack_pos j), slack_pos j, j+1, ?_⟩
    exact fun L inst m hL hm => hn L inst m hL hm
  choose L hL m hl hm hb using bad
  have hm' (j : ℕ) : NeZero (2*m j) := ⟨by have := hm j; omega⟩
  let D (j : ℕ) := slabShape (2*m j) (L j)
  have hp (j : ℕ) : ∀ i, NeZero (D j i) := by
    intro i
    exact Fin.cases (hm' j) (fun _ => hL j) i
  have hlim (i : Fin 4) : Tendsto (fun j => D j i) atTop atTop := by
    refine tendsto_atTop_mono (f := fun j : ℕ => j) ?_ tendsto_id
    intro j
    have hs := hl j
    have ht := hm j
    refine Fin.cases ?_ (fun k => ?_) i
    · change j ≤ 2*m j
      omega
    change j ≤ L j
    omega
  obtain ⟨μ,j,hj,hμ,hper⟩ := exists_evenTimePeriodicLimit_of_torusSeq 2 β D m hp
    (fun _ => rfl) hlim
  refine ⟨μ,hper,?_⟩
  intro n k
  refine pass_difference (k := k) (tendsto_plaquetteAxialCorrelator hμ β (n+1))
    (tendsto_plaquetteAxialCorrelator hμ β (n+1+k)) hj.tendsto_atTop ?_
  filter_upwards [hj.tendsto_atTop.eventually (eventually_ge_atTop (n+1+k))] with i hi
  have hu := hm (j i)
  let _ : NeZero (2*m (j i)) := hm' _
  let _ : NeZero (L (j i)) := hL _
  exact torus_difference hβ (by omega : n+1+k < 2*m (j i)) hr
    (sub_nonneg.mpr (slack_lt _).le) (sub_le_self 1 (slack_pos _).le)
    (L (j i)) (hb (j i)).le

end TruthMines.ThermalPressure
