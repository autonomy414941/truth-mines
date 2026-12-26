module

public import TruthMines.Results.PositiveTwists.Cauchy
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # Completeness for a contraction on weighted boundary values -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory
open scoped ComplexConjugate

namespace Rows

variable {ι : Type} {D : Rows ι} {L A : ℝ}

variable {f g : ι → ℝ → ℂ} {ε : ℝ}

/-- The input needs only the values on one vertical line. -/
structure Boundary (D : Rows ι) (f : ι → ℝ → ℂ) : Prop where
  cont : ∀ i, Continuous (f i)
  sym : ∀ i t, f (D.dual i) (-t) = conj (f i t)
  bound : ∀ i t, ‖f i t‖ ≤ 40 * D.decay i t

def Close (D : Rows ι) (ε : ℝ) (f g : ι → ℝ → ℂ) : Prop :=
  ∀ i t, ‖f i t - g i t‖ ≤ ε * D.decay i t

theorem Boundary.zero (D : Rows ι) : D.Boundary 0 := by
  refine ⟨fun i => continuous_const, by simp, fun i t => ?_⟩
  simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 40) (D.dpos i t).le

theorem Boundary.dist (h : D.Boundary f) (h' : D.Boundary g) : D.Close 80 f g := by
  intro i t
  apply (norm_sub_le _ _).trans
  linarith only [h.bound i t, h'.bound i t]

theorem Boundary.difference (h : D.Boundary f) (h' : D.Boundary g) :
    ∀ i, Continuous ((f-g) i) := fun i => (h.cont i).sub (h'.cont i)

theorem Close.uniform (h : D.Close ε f g) (he : 0 ≤ ε) (i : ι) (t : ℝ) :
    dist (f i t) (g i t) ≤ ε := by
  rw [dist_eq_norm]
  exact (h i t).trans (mul_le_of_le_one_right he (D.decay_one i t))

theorem Boundary.limit {u : ℕ → ι → ℝ → ℂ} (h : ∀ n, D.Boundary (u n))
    (hu : ∀ i, TendstoUniformly (fun n => u n i) (f i) atTop) :
    D.Boundary f := by
  refine ⟨fun i => (hu i).continuous (Frequently.of_forall (fun n => (h n).cont i)), ?_, ?_⟩
  · intro i t
    refine tendsto_nhds_unique ((hu (D.dual i)).tendsto_at (-t)) ?_
    exact (Complex.continuous_conj.continuousAt.tendsto.comp
      ((hu i).tendsto_at t)).congr (fun n => ((h n).sym i t).symm)
  · intro i t
    exact le_of_tendsto' ((hu i).tendsto_at t).norm (fun n => (h n).bound i t)

/-- Picard iteration. Limits are taken in the scalar field at each point.
The same geometric bound gives continuity and the weighted contraction
estimate against the limit. -/
theorem fixed_boundary (D : Rows ι) (T : (ι → ℝ → ℂ) → ι → ℝ → ℂ)
    (hmap : ∀ f, D.Boundary f → D.Boundary (T f))
    (hs : ∀ f g ε, D.Boundary f → D.Boundary g → 0 ≤ ε →
      D.Close ε f g → D.Close (ε / 2) (T f) (T g)) :
    ∃ f, D.Boundary f ∧ T f = f := by
  let u : ℕ → ι → ℝ → ℂ := fun n => T^[n] 0
  have step (n : ℕ) : u (n+1) = T (u n) := Function.iterate_succ_apply' _ _ _
  have mem (n : ℕ) : D.Boundary (u n) := by
    induction n with
    | zero => exact Boundary.zero D
    | succ n ih => rw [step]; exact hmap _ ih
  have hh (n : ℕ) : D.Close (80 * (1/2)^n) (u n) (u (n+1)) := by
    induction n with
    | zero => simpa using (mem 0).dist (mem 1)
    | succ n ih =>
      nth_rw 1 [step n]
      rw [step (n+1), pow_succ, ← mul_assoc, ← div_eq_mul_one_div]
      exact hs _ _ _ (mem n) (mem (n+1)) (by positivity) ih
  have hd (i : ι) (t : ℝ) (n : ℕ) :
      dist (u n i t) (u (n+1) i t) ≤ 80 * D.decay i t * (1/2)^n := by
    rw [dist_eq_norm]
    exact (hh n i t).trans (le_of_eq (by ring))
  let f : ι → ℝ → ℂ := fun i t => limUnder atTop (fun n => u n i t)
  have hl (i : ι) (t : ℝ) : Tendsto (fun n => u n i t) atTop (𝓝 (f i t)) :=
    (cauchySeq_of_le_geometric _ _ (by norm_num) (hd i t)).tendsto_limUnder
  let δ (n : ℕ) := 160 * ((1/2:ℝ)^n)
  have hz : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (160:ℝ)
  have hn (n : ℕ) : D.Close (δ n) (u n) f := by
    intro i t
    rw [← dist_eq_norm]
    exact (dist_le_of_le_geometric_of_tendsto _ _ (by norm_num) (hd i t) (hl i t) n).trans
      (le_of_eq (by unfold δ; ring))
  have hf : D.Boundary f := by
    refine Boundary.limit mem fun i => Metric.tendstoUniformly_iff.mpr ?_
    intro r hr
    filter_upwards [hz.eventually (gt_mem_nhds hr)] with n hδ t
    rw [dist_comm]
    exact lt_of_le_of_lt ((hn n).uniform (by unfold δ; positivity) i t) hδ
  refine ⟨f, hf, ?_⟩
  funext i t
  apply tendsto_nhds_unique (f := fun n => u (n + 1) i t) _ ((hl i t).comp (tendsto_add_atTop_nat 1))
  apply Metric.tendsto_nhds.mpr
  intro r hr
  filter_upwards [hz.eventually (gt_mem_nhds hr)] with n hδ
  rw [step]
  have hpos : 0 ≤ δ n := by unfold δ; positivity
  apply lt_of_le_of_lt ((hs _ _ _ (mem n) hf hpos (hn n)).uniform (by positivity) i t)
  linarith

end Rows

end TruthMines.Results.PositiveTwists
