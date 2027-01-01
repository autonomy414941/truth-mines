module

public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.Precision
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.Tables
import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Projective.SinglePlaceForms

/-!
# Projecting a prospective period relation

Apply the same linear projection to every entry of the period matrix.
The projected form has coefficients in the original number field and
converges to a nonzero number. The period form before projection is
exponentially small. Their simultaneous presence forces a uniform bound
on the exponent.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

namespace TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables

open TruthMines.Core.NumberTheory Arith Transcendence.CurvePeriods
open Filter Module Real
open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)
open scoped Classical Topology

variable {K A D : Type} [Field K] [NumberField K] [Algebra K ℂ]
  [Fintype A] [Fintype D] [Sampling] {x : A → ℕ → K} {p : D → ℕ → K}

/-- The chosen complex embedding applied to a sequence. -/
def embed (s : ℕ → K) (n : ℕ) := algebraMap K ℂ (s n)

omit [Sampling] in
theorem map_period (c : K) : algebraMap K ℂ c ∈ PeriodComplex :=
  TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.SinglePlaceForms.mem_coeffField (b := none) (algebraMap K ℂ) c

namespace Table

variable (T : Table x p) (b : D → ℂ)

def matrix (i : T.I) (j : T.J) : ℂ := ∑ k, T.C k i j • b k

theorem mem (hb : ∀ k, b k ∈ PeriodComplex) (i : T.I) (j : T.J) :
    T.matrix b i j ∈ PeriodComplex := by
  apply sum_mem
  intro k _
  rw [Algebra.smul_def]
  exact mul_mem (map_period _) (hb k)

theorem span (i : T.I) (j : T.J) :
    T.matrix b i j ∈ Submodule.span K (Set.range b) :=
  Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k))

theorem project (f : ℂ →ₗ[K] K) :
    ∀ᶠ n in along, ∀ i, (∑ j, f (T.matrix b i j) * T.v j n) =
      (∑ k, f (b k) * p k n) * T.u i n := by
  filter_upwards [T.eval] with n hn i
  simp only [matrix, map_sum, map_smul, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp_rw [mul_comm _ (f (b k)), mul_assoc, ← Finset.mul_sum, hn]

theorem evaluate :
    ∀ᶠ n in along, ∀ i, lin (T.matrix b i) (fun j => T.v j n) =
      (∑ k, b k * embed (p k) n) * embed (T.u i) n := by
  filter_upwards [T.eval] with n hn i
  simp only [matrix, lin, embed, Algebra.smul_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp_rw [mul_comm _ (b k), mul_assoc, ← Finset.mul_sum, ← map_mul, ← map_sum, hn]

theorem small {w : ℝ} (h : (fun n => ∑ k, b k * embed (p k) n) ∈ growth (-(w / mass K + 1))) :
    ∀ᶠ n in along, ∀ i, lin (T.matrix b i) (fun j => T.v j n) ≠ 0 →
      logSize K (lin (T.matrix b i) (fun j => T.v j n)) ≤
        logSize K (algebraMap K ℂ (T.u i n)) - w * n := by
  have he := growth.bound h (show -(w / mass K + 1) < -(w / mass K) by linarith)
  filter_upwards [he,T.evaluate b] with n hn hn' i hne
  rw [hn'] at hne ⊢
  have hl := left_ne_zero_of_mul hne
  have hb : logSize K (∑ k, b k * embed (p k) n) ≤ -(w * n) := by
    rw [logSize_le_iff hl, neg_div, mul_div_right_comm, ← neg_mul]
    exact hn
  rw [logSize_mul K hl (right_ne_zero_of_mul hne), add_comm, sub_eq_add_neg]
  exact add_le_add le_rfl hb

end Table

private theorem projected_large {q : ℕ → K} {z : ℂ} (hz : z ≠ 0) (h : Tendsto (embed q) along (𝓝 z)) :
    ∀ᶠ n in along, q n ≠ 0 ∧ -(n : ℝ) ≤ logSize K (algebraMap K ℂ (q n)) := by
  have hl : Tendsto (fun n => logSize K (embed q n)) along (𝓝 (logSize K z)) :=
    ((Real.continuousAt_log (norm_ne_zero_iff.mpr hz)).tendsto.comp h.norm).const_mul _
  filter_upwards [h.eventually_ne hz, hl.eventually (lt_mem_nhds (sub_one_lt (logSize K z))),
    scale_tendsto.eventually (eventually_ge_atTop (1 - logSize K z))] with n hn hl' he
  refine ⟨fun h => hn (by simp [embed, h]), ?_⟩
  change -(n : ℝ) ≤ logSize K (embed q n)
  exact le_trans (by linarith only [he] : -(n : ℝ) ≤ logSize K z - 1) hl'.le

theorem relation_bound (hx : ∀ a, Moderate (x a)) (hx' : ∃ a, x a = 1)
    {H : ℝ} (hH : 0 ≤ H) (hh : ∀ᶠ n in along, (∑ a, height (x a n)) ≤ H * n)
    (hp : ∀ k, p k ∈ shifted x) (b : D → ℂ) (hb : ∀ k, b k ∈ PeriodComplex)
    (f : ℂ →ₗ[K] K) {z : ℂ} (hz : z ≠ 0)
    (hlim : Tendsto (fun n => ∑ k, f (b k) • embed (p k) n) along (𝓝 z))
    {w : ℝ} (h : (fun n => ∑ k, b k * embed (p k) n) ∈ growth (-(w / mass K + 1))) :
    w ≤ 3 + finrank K (Submodule.span K (Set.range b)) * (4 * Fintype.card A * H + 1) := by
  obtain ⟨T⟩ := make_table x hx' p hp
  have : Module.Finite K (Submodule.span K (Set.range b)) :=
    Module.Finite.span_of_finite _ (Set.finite_range _)
  let q := fun n => ∑ k, f (b k) * p k n
  have hq : Tendsto (embed q) along (𝓝 z) := by
    unfold embed
    simpa only [embed, q, map_sum, map_mul, Algebra.smul_def] using hlim
  exact precision_bound T.shift T.left T.right hx T.a T.factor T.decomp T.dim hH hh _
    (T.matrix b) (T.mem b hb) (T.span b) f q (projected_large hz hq) (T.project b f) (T.small b h)

end TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
