module

public import TruthMines.ThermalPressure.Delay
public import TruthMines.ThermalPressure.Anchor

/-!
# Averaging over the translates of one spatial plaquette
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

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

end TruthMines.ThermalPressure
