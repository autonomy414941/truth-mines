module

public import TruthMines.Results.SparseSeries.Statement
public import TruthMines.Results.SparseSeries.Sparsity
public import TruthMines.Results.SparseSeries.Quotients
public import TruthMines.Results.LacunarySeries.Tail

/-!
# Convergence and truncation in total degree

A uniform contraction dominates the coefficient heights. Logarithmic
counting makes the majorant summable even after reserving half of its
exponent for the approximation error.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

namespace TruthMines.SparseSeries

open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Transcendence
open TruthMines.MahlerPeriods Filter Real Finset Module
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
open scoped Classical Topology

open TruthMines.LacunarySeries (Small Geometric)

variable {K I : Type} [Field K] [NumberField K] [Fintype I] {σ : K →ₐ[ℚ] ℂ}
    {α : I → K} {u : ℕ → I → ℕ} {c : ℕ → K}

theorem geometric (hd : Sparse (degrees u)) (hc : Small (degrees u) c)
    (hα : ∀ i, ‖σ (α i)‖ < 1) :
    ∃ b : ℝ, Geometric (degrees u) (fun k => σ (entry α u c k)) b := by
  have he : ∀ᶠ r in 𝓝[<] (1 : ℝ), 0 < r ∧ r < 1 ∧ ∀ i, ‖σ (α i)‖ ≤ r :=
    ((lt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds).and
      ((show ∀ᶠ r in 𝓝[<] (1 : ℝ), r < 1 from self_mem_nhdsWithin).and
        (eventually_all.mpr fun i => (le_mem_nhds (hα i)).filter_mono nhdsWithin_le_nhds))
  obtain ⟨r,hr,hr',he⟩ := he.exists
  have hr₀ : ‖(r : ℂ)‖ = r := by simp [abs_of_pos hr]
  obtain ⟨b,hb⟩ := hc.geometric_at_of_eventually σ.toRingHom
    (hd.grows.eventually (eventually_gt_atTop 0)) (hr₀.symm ▸ hr : 0 < ‖(r : ℂ)‖)
    (hr₀.trans_lt hr')
  refine ⟨b,hb.pos,?_⟩
  filter_upwards [hb.bound] with k hk
  refine le_trans ?_ hk
  rw [entry, map_mul, norm_mul, norm_mul, norm_pow, hr₀, mon, map_prod, norm_prod,
    degrees, weight, ← prod_pow_eq_pow_sum]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun i _ => by rw [map_pow, norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (he i) _))
    (norm_nonneg _)

namespace Sparse

variable {d : ℕ → ℕ} {z : ℕ → ℂ} {b : ℝ}

theorem summable (hd : Sparse d) (hz : Geometric d z b) : Summable z := by
  apply Summable.of_norm_bounded_eventually (hd.summable_exp hz.pos)
  rw [Nat.cofinite_eq_atTop]
  exact hz.bound

theorem tail (hd : Sparse d) (hz : Geometric d z b) (A : ℕ) (w : ℝ) :
    ∃ (W : ℕ) (C : ℝ), A ≤ W ∧ 0 ≤ C ∧ ∀ᶠ n in atTop,
      ‖(∑' k, z k) - ∑ k ∈ hd.pre (W*n), z k‖ ≤ C * scale (-w) n := by
  obtain ⟨N,hN⟩ := exists_nat_gt (w / (b/2))
  let W := A + N + 1
  have hb := half_pos hz.pos
  have hw : w ≤ (b/2) * W := by
    rw [mul_comm]
    exact (div_le_iff₀ hb).mp (hN.le.trans (Nat.cast_le.mpr (by unfold W; omega)))
  let f (k : ℕ) := exp (-(b/2) * d k)
  have hf : Summable f := hd.summable_exp hb
  have hf' : ∀ k, 0 ≤ f k := fun k => (exp_pos _).le
  have hs := hd.summable hz
  refine ⟨W,∑' k, f k,by unfold W; omega, tsum_nonneg hf', ?_⟩
  filter_upwards [eventually_large d hz.bound] with n hn
  let s := hd.pre (W*n)
  let t := (↑s : Set ℕ)ᶜ
  rw [← hs.sum_add_tsum_compl (s := s), add_sub_cancel_left]
  refine (norm_tsum_le_tsum_norm (hs.subtype t).norm).trans ?_
  have he (k : t) : ‖z k‖ ≤ f k * scale (-w) n := by
    have hk : W*n ≤ d k := le_of_not_gt fun h => k.property (hd.mem_pre.mpr h)
    refine (hn k ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hk)).trans ?_
    have ht : w * n ≤ b/2 * (d k : ℝ) := (mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg n)).trans (by
      rw [mul_assoc, ← Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) hb.le)
    unfold f scale
    rw [← exp_add, exp_le_exp]
    linarith
  have hs₁ : Summable (fun k : t => ‖z k‖) := (hs.subtype t).norm
  have hf₁ : Summable (fun k : t => f k) := hf.subtype t
  refine (hs₁.tsum_le_tsum he (hf₁.mul_right _)).trans ?_
  rw [hf₁.tsum_mul_right]
  exact mul_le_mul_of_nonneg_right (tsum_comp_le_tsum_of_inj (i := fun k : t => (k : ℕ)) hf hf' Subtype.val_injective)
    (scale_pos _ _).le

end Sparse

end TruthMines.SparseSeries
