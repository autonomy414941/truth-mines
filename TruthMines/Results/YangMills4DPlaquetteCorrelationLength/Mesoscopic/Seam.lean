module

public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Mesoscopic.Copies

/-!
# Boundary cost of the cover

For every coordinate the exact proportion of sites in the last layer
is the reciprocal period. We bound a sum of local defects by charging
one unit per affected coordinate, allowing overlaps.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open MeasureTheory Filter
open scoped Topology

open TruthMines.Core.MeasureTheory.GaugeTheory

namespace Cover

variable {N : ℕ} {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]

def seam (x : Site4D L) : ℝ := ∑ i : Fin 4, if x i = -1 then (1 : ℝ) else 0

omit [∀ i, NeZero (L i)] in
theorem seam_nonneg (x : Site4D L) : 0 ≤ seam x := by
  exact Finset.sum_nonneg fun i _ => by split <;> norm_num

omit [∀ i, NeZero (L i)] in
theorem seam_ge {x : Site4D L} {i : Fin 4} (h : x i = -1) : 1 ≤ seam x := by
  have he : (if x i = -1 then (1 : ℝ) else 0) = 1 := ite_eq_left h
  rw [← he]
  exact Finset.single_le_sum (f := fun j => if x j = -1 then (1 : ℝ) else 0)
    (fun j _ => by split <;> norm_num) (Finset.mem_univ i)

private theorem layer_count (i : Fin 4) :
    (L i : ℝ) * (∑ x : Site4D L, if x i = -1 then (1 : ℝ) else 0) =
      Fintype.card (Site4D L) := by
  let f := fun x : Site4D L => if x i = -1 then (1 : ℝ) else 0
  have h (a : ZMod (L i)) :
      ∑ x : Site4D L, (if x i + a = -1 then (1 : ℝ) else 0) = ∑ x, f x := by
    simpa [f, Equiv.addRight] using Equiv.sum_comp (Equiv.addRight (Pi.single i a : Site4D L)) f
  have hg (x : Site4D L) :
      (∑ a : ZMod (L i), if x i + a = -1 then (1 : ℝ) else 0) = 1 := by
    simp_rw [add_comm (x i), ← eq_sub_iff_add_eq]
    simp
  have eq : (∑ a : ZMod (L i), ∑ x : Site4D L, if x i + a = -1 then (1 : ℝ) else 0) =
      Fintype.card (Site4D L) := by
    rw [Finset.sum_comm]
    simp_rw [hg]
    simp
  simp_rw [h] at eq
  simpa [ZMod.card, f] using eq

theorem seam_bound {K ε : ℝ} (hL : ∀ i, 4 * K ≤ ε * (L i : ℝ)) :
    (∑ x : Site4D L, K * seam x) ≤ ε * Fintype.card (Site4D L) := by
  have hl (i : Fin 4) :
      (∑ x : Site4D L, K * (if x i = -1 then (1 : ℝ) else 0)) ≤
        ε * Fintype.card (Site4D L) / 4 := by
    rw [← Finset.mul_sum]
    have h0 : 0 ≤ ∑ x : Site4D L, if x i = -1 then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun x _ => by split <;> norm_num
    have he := mul_le_mul_of_nonneg_right (hL i) h0
    rw [mul_assoc ε, layer_count i] at he
    linarith
  simp only [seam, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (fun i _ => hl i)).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)

end Cover

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
