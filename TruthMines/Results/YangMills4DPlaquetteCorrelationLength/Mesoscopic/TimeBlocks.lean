module

public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Mesoscopic.Contractions

/-!
# Normalized sums on two blocks

The normalization is by the square root of the block size. This makes
the pair of sums a contraction on the original list, including when the
same observation appears more than once.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open MeasureTheory Filter
open scoped Topology

variable {m : ℕ}

/-- Two equal-sized blocks of observations. -/
abbrev Slots (m : ℕ) := Fin 2 × Fin m

def block (m : ℕ) (c : ℝ) (x : Slots m → ℝ) (a : Fin 2) :=
  (∑ i : Fin m, (x (a, i) - c)) / Real.sqrt m

theorem block_contraction (hm : 0 < m) (c : ℝ) : Contraction (block m c) := by
  refine ⟨by unfold block; fun_prop, ?_⟩
  intro x y
  rw [Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro a _
  let v (i : Fin m) := x (a, i) - y (a, i)
  have he : block m c x a - block m c y a = (∑ i, v i) / Real.sqrt m := by
    rw [block, block, ← sub_div, ← Finset.sum_sub_distrib]
    simp only [sub_sub_sub_cancel_right, v]
  rw [he, div_pow, Real.sq_sqrt (Nat.cast_nonneg _), div_le_iff₀ (by positivity)]
  simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (fun _ => (1 : ℝ))

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Slots m → ℝ}

theorem block_expectation (c : ℝ) (a : Fin 2)
    (hi : ∀ i, Integrable (fun ω => X ω i) P) :
    (∫ ω, block m c (X ω) a ∂P) =
      (∑ i : Fin m, ((∫ ω, X ω (a, i) ∂P) - c)) / Real.sqrt m := by
  unfold block
  have hk (i : Fin m) : Integrable (fun ω => X ω (a, i) - c) P :=
    (hi (a, i)).sub (integrable_const c)
  rw [integral_div, integral_finsetSum Finset.univ fun i _ => hk i]
  simp_rw [fun i => integral_sub (hi (a, i)) (integrable_const c)]
  simp

private theorem shifted_mixed {f g : Ω → ℝ} (c : ℝ)
    (hf : Integrable f P) (hg : Integrable g P)
    (hfg : Integrable (fun ω => f ω * g ω) P) :
    Integrable (fun ω => (f ω - c) * (g ω - c)) P ∧
    (∫ ω, (f ω - c) * (g ω - c) ∂P) - ((∫ ω, f ω ∂P) - c) * ((∫ ω, g ω ∂P) - c) =
      (∫ ω, f ω * g ω ∂P) - (∫ ω, f ω ∂P) * (∫ ω, g ω ∂P) := by
  have he : (fun ω => (f ω - c) * (g ω - c)) =
      fun ω => (f ω * g ω - f ω * c) - c * (g ω - c) := by
    funext ω
    ring
  have h₁ : Integrable (fun ω => f ω * g ω - f ω * c) P := hfg.sub (hf.mul_const c)
  have h₂ : Integrable (fun ω => c * (g ω - c)) P := (hg.sub (integrable_const c)).const_mul c
  rw [he]
  refine ⟨h₁.sub h₂, ?_⟩
  rw [integral_sub h₁ h₂, integral_sub hfg (hf.mul_const c), integral_mul_const,
    integral_const_mul, integral_sub hg (integrable_const c)]
  simp
  ring

/-- Subtraction of the block means eliminates the arbitrary shift. -/
theorem block_covariance (c : ℝ) (a b : Fin 2)
    (hi : ∀ i, Integrable (fun ω => X ω i) P)
    (hp : ∀ i j, Integrable (fun ω => X ω i * X ω j) P) :
    (∫ ω, block m c (X ω) a * block m c (X ω) b ∂P) -
      (∫ ω, block m c (X ω) a ∂P) * (∫ ω, block m c (X ω) b ∂P) =
    (∑ i : Fin m, ∑ j : Fin m, ((∫ ω, X ω (a, i) * X ω (b, j) ∂P) -
      (∫ ω, X ω (a, i) ∂P) * (∫ ω, X ω (b, j) ∂P))) / m := by
  have hs (i j : Fin m) := shifted_mixed c (hi (a, i)) (hi (b, j)) (hp (a, i) (b, j))
  rw [block_expectation c a hi, block_expectation c b hi]
  simp only [block, div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg m), integral_div]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum Finset.univ (fun i _ =>
    integrable_finsetSum Finset.univ (fun j _ => (hs i j).1)), ← sub_div,
    ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum Finset.univ (fun j _ => (hs i j).1), ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => (hs i j).2

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
