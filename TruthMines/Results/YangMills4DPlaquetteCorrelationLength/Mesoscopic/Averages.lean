module

public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Mesoscopic.Axial

/-!
# Positive averages over a pair of time blocks

When a family of lags is contained in a short interval, it suffices
to check convergence along every choice of one pair from each block.
The proof selects a minimizing and a maximizing pair.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open MeasureTheory Filter
open scoped Topology

variable {m d : ℕ}

theorem mean_ge {f : ℕ → ℝ} (hm : 0 < m) {a : ℝ}
    (hl : ∀ i j : Fin m, a ≤ f (d + i.val + j.val)) :
    a ≤ blockMean f d m := by
  rw [blockMean, le_div_iff₀ (by positivity)]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => hl i j))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
  refine le_trans (le_of_eq ?_) hh
  ring

theorem mean_le {f : ℕ → ℝ} (hm : 0 < m) {a : ℝ}
    (hu : ∀ i j : Fin m, f (d + i.val + j.val) ≤ a) :
    blockMean f d m ≤ a := by
  rw [blockMean, div_le_iff₀ (by positivity)]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => hu i j))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
  refine hh.trans_eq ?_
  ring

private theorem extrema (f : ℕ → ℝ) (d : ℕ) (hm : 0 < m) :
    ∃ i j a b : Fin m,
      f (d + i.val + j.val) ≤ blockMean f d m ∧ blockMean f d m ≤ f (d + a.val + b.val) := by
  let g := fun t : Fin m × Fin m => f (d + t.1.val + t.2.val)
  have hn : (Finset.univ : Finset (Fin m × Fin m)).Nonempty :=
    ⟨(⟨0, hm⟩, ⟨0, hm⟩), Finset.mem_univ _⟩
  obtain ⟨x, _, hx⟩ := Finset.exists_min_image _ g hn
  obtain ⟨y, _, hy⟩ := Finset.exists_max_image _ g hn
  exact ⟨x.1, x.2, y.1, y.2, mean_ge hm fun i j => hx (i, j) (Finset.mem_univ _),
    mean_le hm fun i j => hy (i, j) (Finset.mem_univ _)⟩

theorem block_tendsto (f : ℕ → ℝ) {d m r : ℕ → ℕ} (hm : ∀ k, 0 < m k) {A : ℝ}
    (h : ∀ i j : (k : ℕ) → Fin (m k),
      Tendsto (fun k => (r k : ℝ) ^ 8 * f (d k + (i k).val + (j k).val)) atTop (𝓝 A)) :
    Tendsto (fun k => (r k : ℝ) ^ 8 * blockMean f (d k) (m k)) atTop (𝓝 A) := by
  choose i j a b hl hu using fun k => extrema f (d k) (hm k)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (h i j) (h a b)
    (fun k => mul_le_mul_of_nonneg_left (hl k) (by positivity))
    (fun k => mul_le_mul_of_nonneg_left (hu k) (by positivity))

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
