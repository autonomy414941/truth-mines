module

public import TruthMines.CircleFillingArea.BilinearGrid
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Asymptotic cost of square fillings

At scale `δ = L / N`, refine every boundary edge into `N` equal parts.
Take `N` through factorials so the grid in each direction can independently
use `N / p` steps for any fixed positive integer `p`. The two successive
eventual quantifiers allow all the pieces of any finite chain to use exactly
the same boundary vertices.
-/

@[expose] public noncomputable section

open Filter Topology

namespace TruthMines.CircleFillingArea.Rectangles

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Affordable (z : Chain E) (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop, ∀ᶠ k : ℕ in atTop,
    Fills (L / k.factorial) (refineChain k.factorial z) (r + ε)

lemma eventually_small (L c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, c * k.factorial * (L / k.factorial) ^ 2 ≤ ε := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (c * L ^ 2 / ε))] with k hk
  have hf : 0 < (k.factorial : ℝ) := by exact_mod_cast k.factorial_pos
  have h : c * L ^ 2 / ε ≤ (k.factorial : ℝ) :=
    le_trans hk (by exact_mod_cast k.self_le_factorial)
  rw [div_le_iff₀ hε] at h
  field_simp
  nlinarith

lemma eventually_coarsen {R R' : ℝ} (hr : 0 ≤ R) (hh : R < R') :
    ∀ᶠ L : ℝ in atTop, ∀ᶠ k : ℕ in atTop, ∃ m : ℕ, 0 < m ∧ m ∣ k.factorial ∧
      R ≤ (m : ℝ) * (L / k.factorial) ∧ (m : ℝ) * (L / k.factorial) ≤ R' := by
  have hR' : 0 < R' := hr.trans_lt hh
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (R * R' / (R' - R))] with L hL h
  let p := ⌈L / R'⌉₊
  have hp : 0 < p := Nat.ceil_pos.mpr (by positivity)
  have hlo : L ≤ (p : ℝ) * R' := (div_le_iff₀ hR').mp (Nat.le_ceil _)
  have hhi : R * p ≤ L := by
    have hu : (p : ℝ) < L / R' + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [div_le_iff₀ (sub_pos.mpr hh)] at h
    have h₁ := (lt_div_iff₀ hR').mp (show (p : ℝ) - 1 < L / R' by linarith)
    apply le_of_mul_le_mul_right _ hR'
    nlinarith [mul_le_mul_of_nonneg_left h₁.le hr]
  filter_upwards [eventually_ge_atTop p] with k hk
  obtain ⟨m, hm⟩ := Nat.dvd_factorial hp hk
  have hm' : 0 < m := Nat.pos_of_mul_pos_left (hm ▸ k.factorial_pos : 0 < p * m)
  refine ⟨m, hm', hm ▸ dvd_mul_left _ _, ?_⟩
  have he : (m : ℝ) * (L / k.factorial) = L / p := by
    rw [hm, Nat.cast_mul]
    field_simp
  rw [he, le_div_iff₀ (by positivity : 0 < (p : ℝ)), div_le_iff₀ (by positivity : 0 < (p : ℝ))]
  exact ⟨hhi, by rwa [mul_comm]⟩

namespace Affordable

variable {z w : Chain E} {r s : ℝ}

lemma zero : Affordable (0 : Chain E) 0 := by
  intro ε hε
  refine Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ ?_
  rw [map_zero]
  exact Fills.zero.mono (by linarith)

lemma add (h : Affordable z r) (g : Affordable w s) : Affordable (z + w) (r + s) := by
  intro ε hε
  filter_upwards [h (ε / 2) (by linarith), g (ε / 2) (by linarith)] with L hL gL
  filter_upwards [hL, gL] with k hk gk
  rw [map_add]
  exact (hk.add gk).mono (by linarith)

lemma neg (h : Affordable z r) : Affordable (-z) r := by
  intro ε hε
  filter_upwards [h ε hε] with L hL
  filter_upwards [hL] with k hk
  rw [map_neg]
  exact hk.neg

lemma mono (h : Affordable z r) (hrs : r ≤ s) : Affordable z s := by
  intro ε hε
  filter_upwards [h ε hε] with L hL
  filter_upwards [hL] with k hk
  exact hk.mono (by linarith)

lemma close (h : ∀ a : ℝ, 0 < a → Affordable z (r + a)) : Affordable z r := by
  intro ε hε
  filter_upwards [h (ε / 2) (by linarith) (ε / 2) (by linarith)] with L hL
  filter_upwards [hL] with k hk
  exact hk.mono (by linarith)

lemma bisect (x u : E) : Affordable (tri x (x + u) (x + u + u)) 0 := by
  intro ε hε
  filter_upwards [eventually_ge_atTop ‖x + u + u - x‖] with L hL
  filter_upwards [eventually_small L 2 hε] with k hk
  have hn := k.factorial_pos
  rw [tri, map_sub, map_add, refine_edge, refine_edge, refine_edge, segment_mid x u hn,
    Nat.mul_comm 2, zero_add]
  refine (segment_refine _ _ hn (by decide : 0 < 2) ?_).mono ?_
  · rwa [mul_div_cancel₀ _ (by positivity : (k.factorial : ℝ) ≠ 0)]
  · push_cast
    rwa [mul_comm (k.factorial : ℝ)]

lemma quad (q : Quad E) {R S : ℝ} (hab : ‖q.b - q.a‖ ≤ R) (hdc : ‖q.c - q.d‖ ≤ R)
    (had : ‖q.d - q.a‖ ≤ S) (hbc : ‖q.c - q.b‖ ≤ S) : Affordable q.rim (R * S) := by
  intro ε hε
  have hr := (norm_nonneg _).trans hab
  have hs := (norm_nonneg _).trans had
  have h₀ : Tendsto (fun u : ℝ ↦ u) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ht : Tendsto (fun u : ℝ ↦ (R + u) * (S + u)) (𝓝[>] 0) (𝓝 (R * S)) := by
    simpa only [add_zero] using (h₀.const_add R).mul (h₀.const_add S)
  have hpos : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < u := self_mem_nhdsWithin
  obtain ⟨u, hu, hc⟩ := (hpos.and
    (ht.eventually_lt_const (show R * S < R * S + ε / 2 by linarith))).exists
  filter_upwards [eventually_coarsen hr (show R < R + u by linarith),
    eventually_coarsen hs (show S < S + u by linarith)] with L hL gL
  filter_upwards [hL, gL, eventually_small L 4 (show 0 < ε / 2 by linarith)] with k h g he
  obtain ⟨m, hm, hmN, hm₁, hm₂⟩ := h
  obtain ⟨n, hn, hnN, hn₁, hn₂⟩ := g
  refine (grid_refined q hm hn k.factorial_pos hmN hnN (hab.trans hm₁) (hdc.trans hm₁)
    (had.trans hn₁) (hbc.trans hn₁)).mono ?_
  have hmn := mul_le_mul hm₂ hn₂ (hs.trans hn₁) (by linarith)
  nlinarith only [hmn, hc, he]

lemma rectangle (x u v : E) : Affordable (box x u v) (‖u‖ * ‖v‖) := by
  refine quad ⟨x, x + u, x + u + v, x + v⟩ ?_ ?_ ?_ ?_
  all_goals simp

lemma coarse (x u v : E) : Affordable (tri x (x + u) (x + v)) (4 * (‖u‖ + ‖v‖) ^ 2) := by
  have h := quad (R := ‖u‖ + ‖v‖) (S := ‖u‖ + ‖v‖) (⟨x, x + u, x + v, x + v⟩ : Quad E)
    (by simp) (by simp; positivity) (by simp)
    (by simpa [add_comm ‖u‖] using norm_sub_le v u)
  simp only [Quad.rim, edge_self, sub_zero] at h
  exact h.mono (by nlinarith [sq_nonneg (‖u‖ + ‖v‖)])

end Affordable

def squareBudget (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Budget E where
  fits := Affordable
  zero := Affordable.zero
  add := Affordable.add
  neg := Affordable.neg
  mono := Affordable.mono
  close := Affordable.close
  bisect := Affordable.bisect
  coarse := Affordable.coarse
  rectangle := Affordable.rectangle

end TruthMines.CircleFillingArea.Rectangles
