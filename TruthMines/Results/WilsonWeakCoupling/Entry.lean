module

public import TruthMines.Results.WilsonWeakCoupling.Energy

/-!
# A single expensive jump to the flat orbit
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.WilsonWeakCoupling

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory SU2WilsonBessel
open WilsonTransfer WilsonThermal

variable {L : ℕ} [NeZero L]

open Real

private theorem start_sum {s : ℝ} {G U : Slice L}
    (hu : ∀ i, ∑ x, chord (spatial U i x) (spatial G i x)^2 ≤ 10^35 * L^3 / s) :
    ∑ e, chord (U e) (G e)^2 ≤ 3 * (10^35 * L^3 / s) := by
  rw [← Equiv.sum_comp (linkEquiv L), Fintype.sum_prod_type]
  exact (Finset.sum_le_card_nsmul _ _ _ (fun i _ => hu i)).trans_eq
    (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num)

private theorem entrance {s : ℝ} (hs : 1 ≤ s) {U G V : Slice L}
    (hu : ∀ i, ∑ x, chord (spatial U i x) (spatial G i x)^2 ≤ 10^35 * L^3 / s)
    (hg : ∀ i j x, bend (spatial G) i j x = 0)
    (he : spatialActionOnSlice (s^2) (sliceLift U) ≤ 30000 * (L:ℝ)^3)
    (hv : V ∈ box s G) :
    exp (-(10^36 * L^3 * s)) * exp (-overhead L) ≤ (bare L s).K U V := by
  have hs' : 0 < s := by linarith
  have hd (e) : s^2 * chord (V e) (U e)^2 ≤
      2*s^2 * chord (U e) (G e)^2 + 32 := by
    rw [chord_comm (V e) (U e)]
    have hk := box_near hs hv e
    have ht : s * chord (G e) (V e) ≤ 4 := by
      rw [mul_comm]
      exact (le_div_iff₀ hs').mp hk
    have hm := pow_le_pow_left₀ (mul_nonneg hs'.le (chord_nonneg _ _)) ht 2
    have htri := pow_le_pow_left₀ (chord_nonneg _ _) (chord_tri (U e) (G e) (V e)) 2
    linarith only [hm, mul_le_mul_of_nonneg_left htri (sq_nonneg s),
      sq_nonneg (s * chord (U e) (G e) - s * chord (G e) (V e))]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun e _ => hd e)
  rw [← Finset.mul_sum, ← moving_sq, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, link_count, nsmul_eq_mul] at hsum
  push_cast at hsum
  have h₁ := mul_le_mul_of_nonneg_left (start_sum hu) (by positivity : 0 ≤ 2*s^2)
  rw [show 2*s^2*(3*(10^35 * L^3 / s)) = 6*10^35 * L^3 * s by field_simp; ring] at h₁
  rw [bare_eq, ← exp_add, exp_le_exp, overhead]
  linarith only [hsum, h₁, he, spatial_near hs hg hv,
    mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (L:ℝ)^3), show 0 ≤ (L:ℝ)^3 by positivity]

private theorem access {s : ℝ} (hs : 1 ≤ s) (U : Slice L)
    (h : massBox L s * exp (-overhead L) / 4 < (bare L s).step (law L) 1 U) :
    ∃ u : ℕ → Slice L, u ⌈s⌉₊ = 1 ∧
      (∀ V ∈ box s (u 0), exp (-(10^36 * L^3 * s)) * exp (-overhead L) ≤
        (bare L s).K U V) ∧
      (∀ i < ⌈s⌉₊, ∀ V ∈ box s (u i), ∀ W ∈ box s (u (i+1)),
        exp (-overhead L) ≤ (bare L s).K W V) := by
  have he := localization hs U h
  obtain ⟨f, hp, h₀, hf, hi⟩ := flat_path hs (bend_small hs he)
  have hflat (n) : ∀ i j x, bend (spatial (slice (f n))) i j x = 0 := by
    rw [spatial_slice]
    exact hf n
  refine ⟨fun n => slice (f n), by change slice (f ⌈s⌉₊) = 1; rw [hp, slice_one], ?_, ?_⟩
  · have hstart : ∀ i, ∑ x, chord (spatial U i x) (spatial (slice (f 0)) i x)^2 ≤
        10^35 * L^3 / s := by rw [spatial_slice]; exact h₀
    exact fun _ hv => entrance hs hstart (hflat 0) he hv
  · intro i _ V hv W hw
    exact adjacent_weight hs (hflat i) (hflat (i+1)) (fun e => hi i _ _) hv hw

/-- Relative eigenvalue bound for the raw kernel, given the two actual
continuous eigenfunctions. -/
theorem bare_gap {s : ℝ} (hs : 1 ≤ s) {Ω f : C(Slice L, ℝ)} {v r : ℝ}
    (hΩ : ∀ x, 0 < Ω x) (he : (bare L s).step (law L) Ω = v • Ω)
    (hf : (bare L s).step (law L) f = r • f) (hn : ∃ x, f x ≠ 0) (hlt : r < v) :
    r ≤ (1 - exp (-(10^37 * L^3 * s))) * v := by
  have ho : ∀ i j x, bend (spatial (1 : Slice L)) i j x = 0 := by
    intros
    simp [bend, spatial]
  have hp : (⌈s⌉₊ : ℝ) ≤ 8*s := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ s)]
  have hk (V) (hV : V ∈ box s (1 : Slice L)) (W) (hW : W ∈ box s (1 : Slice L)) :
      exp (-overhead L) ≤ (bare L s).K V W :=
    adjacent_weight hs ho ho (fun _ => by
      rw [chord_self]
      exact div_nonneg (by norm_num) (by linarith)) hW hV
  have hh := (bare L s).gap_from_boxes (law L) (a := 10^36 * L^3) (by positivity)
    hΩ he hf hn hlt (overhead_one L) hs hp (box_lower hs L)
    (box s) 1 (fun x => (box_compact s x).measurableSet)
    (fun x => (box_volume s x).ge) (box_compact s _) ⟨1,box_self s _⟩ hk
    (row_bound hs) (access hs)
  have hv : 0 ≤ v := by
    have hh' := (bare L s).step_nonneg (law L) (f := Ω) (fun x => (hΩ x).le) 1
    rw [he, ContinuousMap.smul_apply, smul_eq_mul] at hh'
    exact nonneg_of_mul_nonneg_left hh' (hΩ 1)
  apply hh.trans
  apply mul_le_mul_of_nonneg_right _ hv
  apply sub_le_sub_left
  rw [exp_le_exp]
  unfold overhead
  have hs' : 0 < s := by linarith
  linarith only [show 0 ≤ (L:ℝ)^3 * s by positivity]

end TruthMines.WilsonWeakCoupling
