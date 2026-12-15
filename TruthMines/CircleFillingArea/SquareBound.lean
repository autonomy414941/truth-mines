module

public import TruthMines.CircleFillingArea.FiniteSquare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# From a discrete square count to the sharp area inequality

First coarsen the highly subdivided boundary of a square filling so that
each new edge has length `δ`. This costs arbitrarily little by taking the
subdivision sufficiently fine. Then add the collar of width one coarse side
to realize a much larger regular profile polygon at that same scale.
-/

@[expose] public noncomputable section

open Filter Real

namespace TruthMines.CircleFillingArea

namespace Rectangles

variable {n : ℕ} {r : ℝ}

lemma Affordable.fine (hn : 0 < n) (h : Affordable (samples (wave n) (2*n)) r)
    {ε : ℝ} (hε : 0 < ε) (m₀ : ℕ) :
    ∃ m ≥ m₀, Fills (π / m) (samples (wave m) (2*m)) (r + ε + 2 * π ^ 2 / n) := by
  obtain ⟨L₀, hL⟩ := eventually_atTop.1 (h (ε / 2) (by linarith))
  obtain ⟨p, hp, hp₀⟩ := ((tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (L₀ / (π / n)))).and (eventually_gt_atTop 0)).exists
  let L : ℝ := p * (π / n)
  have he : L₀ ≤ L := (div_le_iff₀ (by positivity : 0 < π / n)).mp hp
  obtain ⟨k, hk, hs, hk₁, hk₂⟩ := ((hL L he).and
    ((eventually_small L (2*n) (show 0 < ε / 2 by linarith)).and
      ((eventually_ge_atTop p).and (eventually_ge_atTop (p*m₀))))).exists
  obtain ⟨M, hM⟩ := Nat.dvd_factorial hp₀ hk₁
  rw [hM] at hk hs
  have hm : 0 < M := Nat.pos_of_mul_pos_left (hM ▸ k.factorial_pos : 0 < p*M)
  have hm' : m₀ ≤ M := Nat.le_of_mul_le_mul_left ((hk₂.trans k.self_le_factorial).trans_eq hM) hp₀
  refine ⟨n*M, hm'.trans (Nat.le_mul_of_pos_left M hn), Fills.add_collar hn hm ?_⟩
  have hδ : L / (p*M : ℕ) = π / (n*M : ℕ) := by
    unfold L
    push_cast
    field_simp
  have heq : 2*n*(p*M) = 2*(n*M)*p := by ring
  rw [hδ, refine_samples (polygonal_regular n) (Nat.mul_pos hp₀ hm), heq] at hk
  have hg := short_refinement (m := 2*(n*M)) (wave n) hp₀
    (fun i _ _ ht _ hu ↦ wave_arc n (Nat.mul_pos hn hm) i ht hu)
  have hf := hk.sub hg
  rw [sub_sub_cancel] at hf
  refine hf.mono ?_
  rw [hδ] at hs
  push_cast at hs ⊢
  linarith

theorem SquareLimit.coarse (H : SquareLimit) (hn : 0 < n)
    (h : Affordable (samples (wave n) (2*n)) r) :
    π ^ 2 / 2 ≤ r + 2 * π ^ 2 / n := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨m₀, hm⟩ := eventually_atTop.1 (H.bound (show 0 < ε / 2 by linarith))
  obtain ⟨m, hm', hf⟩ := h.fine hn (show 0 < ε / 2 by linarith) m₀
  linarith [hm m hm' _ hf]

theorem SquareLimit.polygons (H : SquareLimit) : SharpPolygons := by
  intro ε hε
  obtain ⟨n, hn, hn'⟩ := ((tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (8 * π / ε))).and (eventually_gt_atTop 0)).exists
  refine ⟨n, hn', ?_⟩
  intro N T _ hb
  have hc := H.coarse hn' (affordable_of_triangles T hb)
  have he : 2 * π ^ 2 / n ≤ π / 4 * ε := by
    rw [div_le_iff₀ (by positivity : 0 < (n : ℝ))]
    have hh : 8 * π ≤ n * ε := (div_le_iff₀ hε).mp hn
    nlinarith [mul_le_mul_of_nonneg_left hh pi_pos.le]
  apply le_of_mul_le_mul_left _ pi_pos
  nlinarith

end Rectangles

/-- The asymptotic square count suffices, with no restriction on the topology
of the spanning chain. -/
theorem area_ge_two_pi_of_squareLimit (H : Rectangles.SquareLimit)
    {X J : Type*} [PseudoMetricSpace X] [Fintype J] {c : ℝ → X} (hc : IsCircle c)
    {P : J → Patch X} (hP : Spans P c) :
    2 * π ≤ ∑ j, (P j).area :=
  area_ge_two_pi_of_sharpPolygons H.polygons hc hP

end TruthMines.CircleFillingArea
