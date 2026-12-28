module

public import TruthMines.Results.FiveBody.Guard

/-!
# Grouping the tight pairs at different radii
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace Guard

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {hm : ∀ i, 0 < m i}
    {d B : ℝ} {q u : Config ι} {i j : ι}

lemma account (m : ι → ℝ) (q u : Config ι) (r B : ℝ) :
    2*(∑ i, single m q u r i) + (∑ i, ∑ j, (share m q u r i j + B)) =
      2*totalEnergy m q u + (Fintype.card ι : ℝ)^2*B := by
  have he : (∑ i, ∑ j, credit m q u r j i) = ∑ j, ∑ i, credit m q u r j i := Finset.sum_comm
  simp only [single,share,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,totalEnergy,kinetic,potential,he]
  ring

lemma budget (h : Guard hm d B q u) (r : ℝ) :
    2*(∑ i, single m q u r i) + (∑ i, ∑ j, (share m q u r i j + B)) ≤ allowance ι B := by
  rw [account,allowance]
  linarith only [h.upper]

lemma free_speed (h : Guard hm d B q u) (hi : ∀ j, i ≠ j → d ≤ ‖q j-q i‖) :
    m i * ‖u i‖^2 ≤ allowance ι B := by
  have hu : 0 ≤ ∑ a, ∑ b, (share m q u d a b + B) :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      neg_le_iff_add_nonneg.mp (h.share_lower le_rfl a b)
  have he := Finset.single_le_sum
    (fun a _ => h.single_nonneg (by linarith [h.positive] : d ≤ 42*d) a) (Finset.mem_univ i)
  rw [singleton hi] at he
  linarith only [hu,he,h.budget d]

lemma tight (h : Guard hm d B q u) (hij : i ≠ j) (hne : ‖q j-q i‖ < 42*d) :
    (massesAt hm i j).total/2 * ‖(massesAt hm i j).center (u i) (u j)‖^2 +
      (binding hm q u i j + B) ≤ allowance ι B := by
  have h₀ : d ≤ 42*d := by linarith [h.positive]
  have hu := Finset.sum_nonneg (s := Finset.univ) (fun a _ => h.single_nonneg le_rfl a)
  have hn : ∀ a b, 0 ≤ share m q u (42*d) a b + B := fun a b =>
    neg_le_iff_add_nonneg.mp (h.share_lower h₀ a b)
  have h₁ := Finset.single_le_sum (fun a _ => Finset.sum_nonneg (s := Finset.univ) fun b _ => hn a b)
    (Finset.mem_univ i)
  have h₂ := Finset.single_le_sum (fun b _ => hn i b) (Finset.mem_univ j)
  rw [← add_assoc,← share_eq (r := 42*d) ⟨hij,hne⟩]
  linarith only [h₁,h₂,hu,h.budget (42*d)]

lemma pair_speed (h : Guard hm d B q u) (hij : i ≠ j) (hne : ‖q j-q i‖ < 42*d) :
    (massesAt hm i j).total/2 * ‖(massesAt hm i j).center (u i) (u j)‖^2 ≤ allowance ι B :=
  (le_add_of_nonneg_right (neg_le_iff_add_nonneg.mp (h.lower i j hij))).trans (h.tight hij hne)

lemma pair_energy (h : Guard hm d B q u) (hij : i ≠ j) (hne : ‖q j-q i‖ < 42*d) :
    |binding hm q u i j| ≤ allowance ι B := by
  have hn : B ≤ allowance ι B := by
    unfold allowance
    exact le_mul_of_one_le_left h.nonneg (by linarith [sq_nonneg (Fintype.card ι : ℝ)])
  have he := mul_nonneg (half_pos (massesAt hm i j).total_pos).le
    (sq_nonneg ‖(massesAt hm i j).center (u i) (u j)‖)
  exact abs_le.mpr ⟨(neg_le_neg hn).trans (h.lower i j hij),
    by linarith only [he,h.tight hij hne,h.nonneg]⟩

lemma relative (h : Guard hm d B q u) (hij : i ≠ j) (hne : ‖q j-q i‖ < 42*d) :
    (massesAt hm i j).μ/2 * ‖u j-u i‖^2 * ‖q j-q i‖ ≤
      allowance ι B * (42*d) + m i*m j := by
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr (h.free.ne hij.symm))
  have he := mul_le_mul_of_nonneg_right (abs_le.mp (h.pair_energy hij hne)).2 hp.le
  rw [binding,PairMass.energy,newton,add_mul,mul_assoc _ (-(1/_)),neg_mul,one_div,
    inv_mul_cancel₀ hp.ne',mul_neg,mul_one] at he
  have hn : 0 ≤ allowance ι B := mul_nonneg (by positivity) h.nonneg
  exact (sub_le_iff_le_add.mp he).trans (add_le_add_left (mul_le_mul_of_nonneg_left hne.le hn) _)

end Guard
end TruthMines.FiveBody
