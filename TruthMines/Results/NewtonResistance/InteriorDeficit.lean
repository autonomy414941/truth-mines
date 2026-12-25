module

public import TruthMines.Results.NewtonResistance.Envelope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A badly aligned tangent can cost at most the square of its slope.
A single such tangent forces a *linear* height deficit on a ball of
fixed area. This is the compensation needed for the global estimate. -/

@[expose] public noncomputable section

open scoped Classical
open scoped Real
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace TruthMines.Results.NewtonResistance

variable {M D : ℝ} {u : ℂ → ℝ} {x c : ℂ}

theorem inner_norm (hc : ‖c‖ ≤ 1 / 2) (hx : x ∈ ball c (1 / 8)) : ‖x‖ ≤ 5 / 8 := by
  rw [mem_ball, dist_eq_norm] at hx
  linarith [norm_sub_norm_le x c]

theorem inner_subset (hc : ‖c‖ ≤ 1 / 2) : ball c (1 / 8) ⊆ disk := by
  intro y hy
  rw [mem_disk]
  linarith [inner_norm hc hy]

theorem Admissible.inner_speed (hu : Admissible M u) (hM : M ≤ 1 / 10000)
    (hc : ‖c‖ ≤ 1 / 2) (hx : x ∈ ball c (1 / 8)) : speed u x ≤ 1 / 16 := by
  have hd := inner_subset hc hx
  by_contra! h
  have h' := hu.support_bound hd (by linarith)
  have he := mul_le_mul_of_nonneg_left (inner_norm hc hx) (speed_nonneg u x)
  linarith [(hu.2 _ hd).2, drop_le u x]

theorem Admissible.bad_small (hu : Admissible M u) (hx : x ∈ disk)
    (h : dropAt u x < speed u x / 4) : speed u x ≤ 2 * M := by
  by_contra! h'
  linarith [hu.support_bound hx (by linarith [hu.nonneg]), (hu.2 _ hx).2, hu.nonneg]

/-- A ball witnessing the deficit associated with a given tangent. -/
theorem Admissible.deficit_ball (hu : Admissible M u) (hx : x ∈ disk)
    (h : dropAt u x < speed u x / 4) (hp : 0 < speed u x) :
    ∃ c : ℂ, ‖c‖ ≤ 1 / 2 ∧ ∀ y ∈ ball c (1 / 8), envelope u y ≤ M - speed u x / 8 := by
  obtain ⟨e, he, he'⟩ := down_direction (fderiv ℝ u x) hp
  let c := (1 / 2 : ℝ) • e
  refine ⟨c, by simp [c, he], ?_⟩
  intro y hy
  rw [mem_ball, dist_eq_norm] at hy
  have hh := (fderiv ℝ u x).le_opNorm_of_le hy.le
  rw [Real.norm_eq_abs, map_sub, show c = (1 / 2 : ℝ) • e from rfl, map_smul,
    smul_eq_mul, he'] at hh
  have hf : fderiv ℝ u x y ≤ -(3 / 8) * speed u x := by
    unfold speed
    linarith [(abs_le.mp hh).2]
  apply envelope_le (by linarith [hu.bad_small hx h])
  intro t ht hy'
  have hb := hu.support hx hp hy'
  rw [map_smul, smul_eq_mul] at hb
  linarith [(hu.2 _ hx).2, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht)
      (show fderiv ℝ u x y ≤ 0 by linarith)]

structure Deficit (M : ℝ) (u : ℂ → ℝ) (D : ℝ) (c : ℂ) : Prop where
  lower : 0 ≤ D
  upper : D ≤ 2 * M
  center : ‖c‖ ≤ 1 / 2
  loss : ∀ x ∈ disk, dropAt u x < speed u x / 4 → speed u x ≤ D
  compensation : ∀ y ∈ ball c (1 / 8), envelope u y ≤ M - D / 16

/-- It suffices to select a tangent within a factor two of the supremum. -/
theorem Admissible.deficit (hu : Admissible M u) : ∃ D c, Deficit M u D c := by
  let s := insert (0 : ℝ) {p | ∃ x ∈ disk, dropAt u x < speed u x / 4 ∧ p = speed u x}
  have hs : s.Nonempty := ⟨0, Or.inl rfl⟩
  have hb : ∀ p ∈ s, p ≤ 2 * M := by
    rintro p (rfl | ⟨x, hx, h, rfl⟩)
    · linarith [hu.nonneg]
    · exact hu.bad_small hx h
  have hbounded : BddAbove s := ⟨2 * M, hb⟩
  have h0 := le_csSup hbounded (show (0 : ℝ) ∈ s from Or.inl rfl)
  have hM := csSup_le hs hb
  have hbad (x : ℂ) (hx : x ∈ disk) (h : dropAt u x < speed u x / 4) :
      speed u x ≤ sSup s := le_csSup hbounded (Or.inr ⟨x, hx, h, rfl⟩)
  refine ⟨sSup s, ?_⟩
  rcases h0.eq_or_lt with he | he
  · refine ⟨0, h0, hM, by simp, hbad, ?_⟩
    intro y _
    linarith [(hu.envelope_bounds y).2]
  obtain ⟨p, hp, hp'⟩ := exists_lt_of_lt_csSup hs (show sSup s / 2 < sSup s by linarith)
  rcases hp with rfl | ⟨x, hx, h, rfl⟩
  · linarith
  obtain ⟨c, hc, hdef⟩ := hu.deficit_ball hx h (by linarith)
  exact ⟨c, h0, hM, hc, hbad, fun y hy => by linarith [hdef y hy]⟩

end TruthMines.Results.NewtonResistance
