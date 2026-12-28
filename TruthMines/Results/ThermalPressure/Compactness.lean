module

public import TruthMines.Results.ThermalPressure.Transfer
public import TruthMines.Results.ThermalPressure.Anchor
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Mesoscopic.RestrictedMoments

/-!
# From finite-volume bands to moments in a periodic limit
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

/-!
## Averaging over the translates of one spatial plaquette
-/

section

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic WilsonThermal
open scoped ENNReal InnerProductSpace ComplexConjugate

open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.YangMills4DPlaquetteCorrelationLength

variable {p : ℕ} {β r q : ℝ}

/-- One orientation already has L³ distinct translates. No symmetry
between different spatial orientations is required. -/
theorem small_anchor (hβ : 0 ≤ β) (hp : 0 < p) (r q : ℝ) (L : ℕ) [NeZero L] :
    ∃ x : Site L, (L:ℝ)^3 *
        intervalMass (transfer 2 (cube L) hβ) p r q (loop (face12 x)).M ≤
      magneticMass L hβ p r q := by
  let T := transfer 2 (cube L) hβ
  let w (f : Face L) := intervalMass T p r q (loop f).M
  obtain ⟨x,_,hx⟩ := Finset.exists_min_image Finset.univ (fun x : Site L => w (face12 x))
    Finset.univ_nonempty
  refine ⟨x,?_⟩
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun y h => hx y h)
  rw [Finset.sum_const, Finset.card_univ, sites, nsmul_eq_mul, Nat.cast_pow] at hs
  have h1 : ∑ y : Site L, w (face12 y) ≤ ∑ f, w f := by
    rw [← Finset.sum_image (face12_injective L).injOn]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro f _ _
    exact portion_nonneg T (fun z => r*T.value z.1 ≤ T.value z.2 ∧ T.value z.2 ≤ q*T.value z.1)
      hp (loop f).M
  exact hs.trans h1

variable [NeZero p]

/-- A small total band forces every fixed positive-delay difference
to be small in the actual four-dimensional torus measure. -/
theorem torus_difference (hβ : 0 ≤ β) {n k : ℕ} (hn : n+1+k < p) (hr : 0 ≤ r)
    (hq : 0 ≤ q) (h : q ≤ 1) {δ : ℝ} (L : ℕ) [NeZero L]
    (hb : magneticMass L hβ p r q ≤ δ * L^3) :
    let μ := wilsonPeriodicProbMeasure 2 (slabShape p L) β
    plaquetteAxialCorrelator β μ (n+1) - plaquetteAxialCorrelator β μ (n+1+k) ≤
      β^2 * (r^(n+1) + (1-q^k) + δ) := by
  let T := transfer 2 (cube L) hβ
  obtain ⟨x,hx⟩ := small_anchor hβ (by omega : 0 < p) r q L
  have h0 : intervalMass T p r q (loop (face12 x)).M ≤ δ := by
    have hL := NeZero.pos L
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < (L:ℝ)^3 by positivity)
    rw [mul_comm _ δ]
    exact hx.trans hb
  have hd := delayed_difference T hn hr hq h (loop (face12 x)).M (loop_bound _)
  dsimp only
  have h2 := canonical_pair hβ x (by omega : n+k+1 < p)
  rw [show n+k+1 = n+1+k by omega] at h2
  rw [canonical_pair hβ x (by omega : n+1 < p), h2, ← mul_sub, sub_sub_sub_cancel_right]
  exact mul_le_mul_of_nonneg_left (hd.trans (add_le_add_right h0 _)) (sq_nonneg _)

end

/-!
## Compactness and the loss of a thermal band
-/

section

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

end

/-!
## Exponential moments and spectral support
-/

section

open MeasureTheory Filter Topology

private theorem tangent_bound {r x : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) (n : ℕ) :
    ((n:ℝ)+1) * r^n * max (x-r) 0 ≤ x^(n+1) := by
  rcases le_total x r with h|h
  · rw [max_eq_right (sub_nonpos.mpr h), mul_zero]
    exact pow_nonneg hx _
  rw [max_eq_left (sub_nonneg.mpr h)]
  induction n with
  | zero => simpa using sub_le_self x hr
  | succ n ih =>
    have h1 := mul_le_mul_of_nonneg_right ih hr
    have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr h (n+1)) (sub_nonneg.mpr h)
    rw [pow_succ r] at h2
    rw [Nat.cast_succ, pow_succ r, pow_succ x (n+1)]
    linarith

/-- Control of the moments by a pure exponential locates the support,
including the endpoint. Use this on the restriction below one. -/
theorem support_of_power {r B : ℝ} (hr : 0 < r) (ν : Measure unitInterval)
    [IsFiniteMeasure ν] (h : ∀ n : ℕ, (∫ t, t.val ^ (n+1) ∂ν) ≤ B * r^(n+1)) :
    ∀ᵐ t ∂ν, t.val ≤ r := by
  let f (t : unitInterval) := max (t.val-r) 0
  have hf : Integrable f ν :=
    ((continuous_subtype_val.sub continuous_const).max continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h0 (n : ℕ) : ((n:ℝ)+1) * (∫ t, f t ∂ν) ≤ B * r := by
    apply le_of_mul_le_mul_left _ (pow_pos hr n)
    rw [← mul_assoc, mul_comm (r^n) _, ← integral_const_mul,
      show r^n * (B*r) = B*r^(n+1) by ring]
    refine le_trans ?_ (h n)
    apply integral_mono (hf.const_mul _)
      ((continuous_subtype_val.pow _).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
    exact fun t => tangent_bound hr.le t.property.1 n
  have hn : ∀ t, 0 ≤ f t := fun _ => le_max_right _ _
  have he : (∫ t, f t ∂ν) = 0 := by
    refine le_antisymm ?_ (integral_nonneg hn)
    by_contra! hp
    obtain ⟨n, hlt⟩ := exists_nat_gt (B*r/(∫ t, f t ∂ν))
    have hu := (div_lt_iff₀ hp).mp hlt
    linarith [h0 n]
  filter_upwards [(integral_eq_zero_iff_of_nonneg hn hf).mp he] with t ht
  apply sub_nonpos.mp
  exact (le_max_left _ _).trans_eq ht

end

end TruthMines.ThermalPressure
