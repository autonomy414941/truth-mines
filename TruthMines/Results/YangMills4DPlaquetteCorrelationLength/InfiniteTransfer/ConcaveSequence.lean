module

public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.FieldSimp

/-!
# Growth rates of concave sequences and arrays

For a nonnegative concave sequence with `f 0 = 0` the quotients `f n / n` decrease to a limit `s`,
and `s n ≤ f n` for every `n`. For a nonnegative array `f a b` which vanishes on both axes and is
concave in each index, `f a b / (a b)` converges as `a` and `b` tend to infinity independently.

Convergence along one index also follows from Fekete's lemma, `Subadditive.tendsto_lim`. The two
indices need the monotonicity.
-/

@[expose] public section

open Filter
open scoped Topology

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

theorem div_antitone_of_concave {f : ℕ → ℝ} (h0 : f 0 = 0)
    (hf : ∀ n, f n + f (n + 2) ≤ 2 * f (n + 1)) :
    Antitone fun n : ℕ => f (n + 1) / ((n + 1 : ℕ) : ℝ) := by
  have h (n : ℕ) : (n : ℝ) * f (n + 1) ≤ (n + 1) * f n := by
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left (hf n) (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
  refine antitone_nat_of_succ_le fun n => ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have := h (n + 1)
  push_cast at this ⊢
  linarith

/-- The growth rate of a nonnegative concave sequence. -/
theorem exists_tendsto_div_of_concave {f : ℕ → ℝ} (h0 : f 0 = 0) (hf0 : ∀ n, 0 ≤ f n)
    (hf : ∀ n, f n + f (n + 2) ≤ 2 * f (n + 1)) :
    ∃ s, 0 ≤ s ∧ (∀ n : ℕ, s * n ≤ f n) ∧ Tendsto (fun n : ℕ => f n / n) atTop (𝓝 s) := by
  have hbdd : BddBelow (Set.range fun n : ℕ => f (n + 1) / ((n + 1 : ℕ) : ℝ)) :=
    ⟨0, Set.forall_mem_range.mpr fun n => div_nonneg (hf0 _) (Nat.cast_nonneg _)⟩
  refine ⟨_, le_ciInf fun n => div_nonneg (hf0 _) (Nat.cast_nonneg _), fun n => ?_,
    (tendsto_add_atTop_iff_nat 1).mp
      (tendsto_atTop_ciInf (div_antitone_of_concave h0 hf) hbdd)⟩
  rcases n with _ | n
  · simp [h0]
  · exact (le_div_iff₀ (by positivity)).mp (ciInf_le hbdd n)

/-- The growth rate of a nonnegative array which is concave in each index. -/
theorem exists_tendsto_div_mul_of_concave {f : ℕ → ℕ → ℝ} (h0 : ∀ b, f 0 b = 0)
    (h0' : ∀ a, f a 0 = 0) (hf0 : ∀ a b, 0 ≤ f a b)
    (hf : ∀ a b, f a b + f (a + 2) b ≤ 2 * f (a + 1) b)
    (hf' : ∀ a b, f a b + f a (b + 2) ≤ 2 * f a (b + 1)) :
    ∃ s, 0 ≤ s ∧ (∀ a b : ℕ, s * (a * b) ≤ f a b) ∧
      Tendsto (fun p : ℕ × ℕ => f p.1 p.2 / (p.1 * p.2)) atTop (𝓝 s) := by
  let g : ℕ × ℕ → ℝ := fun p =>
    f (p.1 + 1) (p.2 + 1) / (((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ))
  have hg : Antitone g := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨ha, hb⟩
    dsimp only at ha hb
    calc
      f (a' + 1) (b' + 1) / (((a' + 1 : ℕ) : ℝ) * ((b' + 1 : ℕ) : ℝ))
          = f (a' + 1) (b' + 1) / ((b' + 1 : ℕ) : ℝ) / ((a' + 1 : ℕ) : ℝ) := by
        rw [div_div, mul_comm]
      _ ≤ f (a' + 1) (b + 1) / ((b + 1 : ℕ) : ℝ) / ((a' + 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right
          (div_antitone_of_concave (h0' (a' + 1)) (hf' (a' + 1)) hb) (Nat.cast_nonneg _)
      _ = f (a' + 1) (b + 1) / ((a' + 1 : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ) := div_right_comm ..
      _ ≤ f (a + 1) (b + 1) / ((a + 1 : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right
          (div_antitone_of_concave (f := fun a => f a (b + 1)) (h0 (b + 1)) (hf · (b + 1)) ha)
          (Nat.cast_nonneg _)
      _ = _ := div_div ..
  have hg0 (p : ℕ × ℕ) : 0 ≤ g p := div_nonneg (hf0 _ _) (by positivity)
  have hbdd : BddBelow (Set.range g) := ⟨0, Set.forall_mem_range.mpr hg0⟩
  refine ⟨⨅ p, g p, le_ciInf hg0, fun a b => ?_, ?_⟩
  · rcases a with _ | a
    · simp [h0]
    rcases b with _ | b
    · simp [h0']
    exact (le_div_iff₀ (by positivity)).mp (ciInf_le hbdd (a, b))
  · have hpred : Tendsto (fun p : ℕ × ℕ => (p.1 - 1, p.2 - 1)) atTop atTop := by
      rw [← prod_atTop_atTop_eq]
      exact (tendsto_sub_atTop_nat 1).prodMap (tendsto_sub_atTop_nat 1)
    refine ((tendsto_atTop_ciInf hg hbdd).comp hpred).congr' ?_
    filter_upwards [eventually_ge_atTop ((1, 1) : ℕ × ℕ)] with p hp
    obtain ⟨h1, h2⟩ : 1 ≤ p.1 ∧ 1 ≤ p.2 := hp
    simp only [g, Function.comp_apply, Nat.sub_add_cancel h1, Nat.sub_add_cancel h2]

end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
