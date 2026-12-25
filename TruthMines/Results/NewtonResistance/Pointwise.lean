module

public import TruthMines.Results.NewtonResistance.InteriorDeficit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A pointwise inequality ready for integration by dilation. Only a
vanishing boundary layer needs the trivial bound of one for the saving. -/

@[expose] public noncomputable section

open scoped Classical
open scoped Real
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace TruthMines.Results.NewtonResistance

def credit (D : ℝ) (c : ℂ) := (ball c (1 / 8)).indicator (fun _ => D / 64)

def potential (M : ℝ) (u : ℂ → ℝ) (x : ℂ) := g M (envelope u x)

def inside : ℂ → ℝ := disk.indicator (fun _ => 1)

variable {u : ℂ → ℝ} {M D e : ℝ} {c x : ℂ}

theorem Deficit.credit_le (h : Deficit M u D c) (hu : Admissible M u)
    (hM : M ≤ 1 / 10000) (x : ℂ) :
    credit D c x + 2 * potential M u x ≤ 2 * g M M := by
  obtain ⟨hl, hh⟩ := hu.envelope_bounds x
  have he := g_increase hM hl hh
  unfold credit potential
  by_cases hx : x ∈ ball c (1 / 8)
  · rw [indicator_of_mem hx]
    linarith [h.compensation x hx, h.lower]
  · rw [indicator_of_notMem hx]
    linarith

theorem Admissible.potential_step (hu : Admissible M u) (hM : M ≤ 1 / 10000)
    (hx : x ∈ disk) (hp : 0 < speed u x) (hd : 0 ≤ dropAt u x)
    (he : 0 < e) (hy : (1 + e) • x ∈ disk) :
    gSlope M (u x) * min (dropAt u x) 4 ≤
      (potential M u x - potential M u ((1 + e) • x)) / e + 12 * e := by
  have hb : envelope u ((1 + e) • x) ≤ u x - e * min (dropAt u x) 4 :=
    (hu.envelope_support hx hp hd he.le hy).trans
      (sub_le_sub_left (mul_le_mul_of_nonneg_left (min_le_left _ _) he.le) _)
  have hg := g_mono hM (hu.envelope_bounds _).1 hb
  unfold potential
  rw [hu.envelope_eq hx hp hd, ← sub_le_iff_le_add, le_div_iff₀ he, mul_comm]
  exact (g_step (le_min hd (by norm_num)) (min_le_right _ _)).trans (sub_le_sub_left hg _)

theorem Deficit.pointwise (h : Deficit M u D c) (hu : Admissible M u)
    (hM : M ≤ 1 / 10000) (he : 0 < e) (hx : x ∈ disk) :
    gain (speed u x) + credit D c x + 2 * potential M u x ≤
      2 * g M M + D ^ 2 + 12 * e + 1 - inside ((1 + e) • x) +
        (potential M u x - potential M u ((1 + e) • x)) / e := by
  have hc := h.credit_le hu hM x
  have hn : 0 ≤ (potential M u x - potential M u ((1 + e) • x)) / e :=
    div_nonneg (sub_nonneg.mpr (g_mono hM (hu.envelope_bounds _).1
      (hu.envelope_anti x (by linarith)))) he.le
  unfold inside
  by_cases hy : (1 + e) • x ∈ disk
  swap
  · rw [indicator_of_notMem hy]
    linarith [gain_le_one (speed u x), sq_nonneg D]
  rw [indicator_of_mem hy]
  have h0 := speed_nonneg u x
  by_cases hd : speed u x / 4 ≤ dropAt u x
  swap
  · have hb := h.loss x hx (lt_of_not_ge hd)
    linarith [gain_le_sq (speed u x), pow_le_pow_left₀ h0 hb 2]
  rcases h0.eq_or_lt with hz | hp
  · rw [← hz, show gain 0 = 0 by norm_num [gain]]
    linarith [sq_nonneg D]
  have hd' : 0 ≤ dropAt u x := by linarith
  have hs := hu.potential_step hM hx hp hd' he hy
  obtain ⟨ht, ht'⟩ := hu.2 x hx
  rcases lt_or_ge (1 / 16) (speed u x) with hb | hb
  · have hy' : x ∉ ball c (1 / 8) := fun h' => hb.not_ge (hu.inner_speed hM h.center h')
    have hk := calibrated hM ht ht' hb.le (hu.support_bound hx hp)
    have hpot : potential M u x = g M (u x) := congrArg _ (hu.envelope_eq hx hp hd')
    rw [show credit D c x = 0 from indicator_of_notMem hy' _]
    linarith [sq_nonneg D]
  · linarith [calibrated_small hM ht hp.le hb hd, sq_nonneg D]

end TruthMines.Results.NewtonResistance
