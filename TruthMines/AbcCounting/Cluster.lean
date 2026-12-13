import TruthMines.AbcCounting.Global
import TruthMines.AbcCounting.Partition
import TruthMines.AbcCounting.Sampling

/-!
# Bounded occupancy at the reciprocal radical-defect scale

Use many satellites to amortize the centre. Its individual defect costs
at most twice the maximum log denominator. Choose the coefficient in
the linear forms theorem after choosing the number of satellites.
Then the total error in log precision per satellite is at most εH
plus a constant independent of the height and defect caps.
-/

open Filter Real TruthMines.Core.NumberTheory ABC.Effective Transcendence.Arith
open Vojta.Unbounded Vojta.Unbounded.LinearForms Finset

noncomputable section

namespace AbcCounting

private lemma choose_precision (α γ : Type) [Fintype α] [Fintype γ] [Nonempty γ] :
    ∃ E : ℕ, 10 * Fintype.card α ≤ E ∧
      factor α γ E ≤ Fintype.card α + (Fintype.card γ : ℝ)⁻¹ := by
  simp only [factor, add_le_add_iff_left]
  exact ((eventually_ge_atTop _).and
    ((tendsto_const_div_atTop_nhds_zero_nat _).eventually_le_const
      (by have := Fintype.card_pos (α := γ); positivity))).exists

private lemma impossible {ε n H Z A k : ℝ}
    (hn : 1 ≤ n) (hε : 4 ≤ n * ε) (hH : 0 ≤ H) (hZ : Z ≤ 2 * H)
    (hk : k = (n + 2) * log 2 + |A| + 1) (hk' : 0 ≤ k)
    (h : n * (Z + ε * H + k) ≤ (n + 1) * Z + (n + 1) * log 2 +
      (log 2 + 2 * H + A)) : False := by
  have ht := mul_le_mul_of_nonneg_right hε hH
  have hu := mul_le_mul_of_nonneg_right hn hk'
  linarith only [h, ht, hu, hk, hZ, le_abs_self A]

/-- Passing from the uniform linear forms estimate to a statement with
no exceptional equation and with constants independent of both caps. -/
theorem boundedClusters_of_forms {deg} (forms : UniformFormsBound deg)
    {ε : ℝ} (he : 0 < ε) : BoundedClusters ε := by
  classical
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (4 / ε))
  obtain ⟨hn₁,hn₂⟩ := max_lt_iff.mp hn
  have hnε := (div_lt_iff₀ he).mp hn₂
  let ι := Fin n
  obtain ⟨E, hE, hfac⟩ := choose_precision (Axis ι) (Label ι)
  obtain ⟨_, hf⟩ := forms (Axis ι) (Choice ι)
  obtain ⟨P, hp, hd, bound⟩ := hf (Label ι) index identityFrame frames E hE
  obtain ⟨B,hB⟩ := sample hp hd
  obtain ⟨C,hC⟩ := bound 1 zero_lt_one
  let A := C * cost 1 ℚ
  let k := ((n : ℝ) + 2) * log 2 + |A| + 1
  have hk : 0 ≤ k := by unfold k; positivity
  refine ⟨B, k, hk, ?_⟩
  intro H Z hH hZ hcap s hs hh
  by_contra! hsize
  have hi : Set.InjOn frac s := fun i h j h' => frac_inj (hs i h).1 (hs j h').1
  obtain ⟨y,hy,hneq,hp'⟩ := hB s frac hi hsize
  have hy₀ (i) := (hs (y i) (hy i)).1
  have hy₁ (i) := (hs (y i) (hy i)).2.1
  have hy₂ (i) := (hs (y i) (hy i)).2.2.1
  have hy₃ (i) := (hs (y i) (hy i)).2.2.2
  let L := Z + ε * H + k
  have hl : 0 ≤ L := by unfold L; positivity
  have hclose (i : ι) :
      |log (frac (y none) : ℝ) - log (frac (y (some i)) : ℝ)| ≤ exp (-L) / 2 := by
    have hu := hh _ (hy none) _ (hy (some i))
    rw [position, position, neg_sub_neg, abs_sub_comm] at hu
    exact hu
  have ht := tuple_bound hy₀ hH hy₂
  let a := values (frac ∘ y)
  have hc : 0 < (Fintype.card (Label ι) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hm : factor (Axis ι) (Label ι) E * projectiveHeight a ≤
      Fintype.card (Axis ι) * projectiveHeight a + (log 2 + 2 * H) := by
    apply (mul_le_mul_of_nonneg_right hfac (projectiveHeight_nonneg _)).trans
    rw [add_mul]
    exact add_le_add le_rfl ((inv_mul_le_iff₀ hc).mpr ht)
  have hb := hC ℚ a hp' (nonzero hy₀ hneq) (frames_apply _)
  have hu := cluster_loss hy₀ hy₁ hneq hl hclose (A := log 2 + 2 * H + A) (by
    intro sel
    apply (hb sel).trans
    change _ ≤ Fintype.card (Axis ι) * projectiveHeight a + radical a + (log 2 + 2 * H + A)
    unfold A
    linarith only [hm])
  have hd' := sum_le_card_nsmul (univ : Finset (Option ι)) (fun i => defect (y i)) Z
    (fun i _ => hy₃ i)
  rw [card_univ, nsmul_eq_mul] at hd'
  have hu' := hu.trans (add_le_add (add_le_add hd' le_rfl) le_rfl)
  simp only [ι, Fintype.card_option, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at hu'
  exact impossible hn₁.le hnε.le hH hcap rfl hk hu'

end AbcCounting
