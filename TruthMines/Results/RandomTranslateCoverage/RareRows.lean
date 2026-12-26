module

public import TruthMines.Results.RandomTranslateCoverage.Mixing
public import TruthMines.Results.RandomTranslateCoverage.Replacement
import Mathlib.Tactic.Linarith

/-!
# Replacement on an unrevealed block

We count words before imposing distinctness. The index set in the final bound
can include all later assignments and their respective candidate lists. It is
chosen after fixing the exterior rows and before revealing this block.
-/

@[expose] public section

namespace TruthMines.Results.RandomTranslateCoverage

open Finset

variable {N s q e : ℕ} [NeZero N]

/-- At least q coordinates must land in the exceptional set. This count also
covers q > s, when the binomial coefficient vanishes. -/
theorem rare_rows_count (E : Finset (ZMod N)) (he : E.card ≤ e)
    (bad : Finset (Fin s → ZMod N))
    (hbad : ∀ a ∈ bad, q ≤ (univ.filter fun i => a i ∈ E).card) :
    bad.card ≤ s.choose q * (e ^ q * N ^ (s - q)) := by
  classical
  let box (J : Finset (Fin s)) : Finset (Fin s → ZMod N) :=
    Fintype.piFinset fun i => if i ∈ J then E else univ
  let masks := (univ : Finset (Fin s)).powersetCard q
  have hc : masks.card = s.choose q := by simp [masks]
  rw [← hc]
  apply le_trans _ (card_biUnion_le_card_mul masks box _ ?_)
  · apply card_le_card
    intro a ha
    obtain ⟨J, hJ, hq⟩ := exists_subset_card_eq (hbad a ha)
    refine mem_biUnion.mpr ⟨J, mem_powersetCard.mpr ⟨subset_univ _, hq⟩, ?_⟩
    apply Fintype.mem_piFinset.mpr
    intro i
    by_cases h : i ∈ J
    · simpa [h] using (mem_filter.mp (hJ h)).2
    · simp [h]
  · intro J hJ
    have hj := (mem_powersetCard.mp hJ).2
    unfold box
    rw [Fintype.card_piFinset]
    simp only [apply_ite Finset.card, card_univ, ZMod.card]
    rw [prod_ite (fun _ => E.card) (fun _ => N), filter_mem_eq_of_subset (subset_univ J),
      filter_notMem_eq_sdiff, prod_const, prod_const, card_sdiff_of_subset (subset_univ J),
      card_univ, Fintype.card_fin, hj]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left he _)

variable (F : ZMod N → ℝ) (B R : Finset (ZMod N))

private noncomputable def gap (x : ZMod N) : ℝ :=
  (∑ b ∈ B, F (x + b)) - ∑ b ∈ R, F (x + b)

private lemma exceptional_count {r A : ℝ} (hr : 0 < r)
    (hF : ∀ x, F x ∈ Set.Icc (0 : ℝ) 1)
    (hm : ∀ j, ‖phaseSum B j - phaseSum R j‖ ≤ A)
    (he : A ^ 2 * N ≤ e * r ^ 2) :
    (univ.filter fun x => r ≤ gap F B R x).card ≤ e := by
  let f (x : ZMod N) : ℂ := F x
  have hf (x : ZMod N) : ‖f x‖ ≤ 1 := by
    simpa [f, Real.norm_eq_abs, abs_of_nonneg (hF x).1] using (hF x).2
  let E := univ.filter fun x => r ≤ gap F B R x
  have hs : (E.card : ℝ) * r ^ 2 ≤ e * r ^ 2 := by
    apply le_trans _ ((replacement_energy B R f hf hm).trans he)
    apply count_large _ E hr.le
    intro x hx
    have h := (mem_filter.mp hx).2
    have hcast : ((gap F B R x : ℝ) : ℂ) =
        (∑ b ∈ B, f (b + x)) - ∑ b ∈ R, f (b + x) := by
      simp [gap, f, add_comm x]
    rw [← hcast, Complex.norm_real, Real.norm_eq_abs]
    exact h.trans (le_abs_self _)
  exact Nat.cast_le.mp ((mul_le_mul_iff_left₀ (by positivity : 0 < r ^ 2)).mp hs)

private lemma many_exceptional {r ξ : ℝ} (hr : 0 < r)
    (hF : ∀ x, F x ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ j : ℕ, j < q → s * r + j * (B.card : ℝ) ≤ ξ * N)
    (a : Fin s → ZMod N) (ha : Function.Injective a)
    (hbad : hitMean F (univ.image a) R + ξ < hitMean F (univ.image a) B) :
    q ≤ (univ.filter fun i => r ≤ gap F B R (a i)).card := by
  by_contra! h
  have hsum : (∑ i, gap F B R (a i)) ≤ ξ * N := by
    refine le_trans ?_ (hq _ h)
    have hpt (i : Fin s) : gap F B R (a i) ≤
        r + if r ≤ gap F B R (a i) then (B.card : ℝ) else 0 := by
      split
      · have hb := sum_le_card_nsmul B (fun b => F (a i + b)) 1
          (fun b _ => (hF _).2)
        rw [nsmul_eq_mul, mul_one] at hb
        exact (sub_le_self _ (sum_nonneg fun b _ => (hF (a i + b)).1)).trans
          (hb.trans (le_add_of_nonneg_left hr.le))
      · rw [add_zero]
        exact le_of_not_ge (by assumption)
    have hu := sum_le_sum (s := univ) (fun i _ => hpt i)
    rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, nsmul_eq_mul] at hu
    exact hu
  rw [hitMean_eq_sum, hitMean_eq_sum, sum_image ha.injOn, sum_image ha.injOn] at hbad
  rw [← lt_sub_iff_add_lt', ← sub_div] at hbad
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  rw [lt_div_iff₀ hN] at hbad
  simp only [gap, sum_sub_distrib] at hsum
  exact hbad.not_ge hsum

/-- Finite conditional union bound for (5). The hypothesis on q allows
rounding the required number of exceptional rows up to a whole coordinate.
Here r is a threshold for the unnormalized row sum. -/
theorem replacement_failure_count {ι : Type*} (I : Finset ι)
    (W : ι → ZMod N → ℝ) (U V : ι → Finset (ZMod N)) {r A ξ : ℝ}
    (hr : 0 < r) (he : A ^ 2 * N ≤ e * r ^ 2)
    (hW : ∀ i ∈ I, ∀ x, W i x ∈ Set.Icc (0 : ℝ) 1)
    (hm : ∀ i ∈ I, ∀ j, ‖phaseSum (U i) j - phaseSum (V i) j‖ ≤ A)
    (hq : ∀ i ∈ I, ∀ j : ℕ, j < q → s * r + j * ((U i).card : ℝ) ≤ ξ * N)
    (bad : Finset (Fin s → ZMod N))
    (hbad : ∀ a ∈ bad, Function.Injective a ∧ ∃ i ∈ I,
      hitMean (W i) (univ.image a) (V i) + ξ < hitMean (W i) (univ.image a) (U i)) :
    bad.card ≤ I.card * (s.choose q * (e ^ q * N ^ (s - q))) := by
  classical
  let D (i : ι) := bad.filter fun a =>
    hitMean (W i) (univ.image a) (V i) + ξ < hitMean (W i) (univ.image a) (U i)
  apply le_trans _ (card_biUnion_le_card_mul I D _ ?_)
  · apply card_le_card
    intro a ha
    obtain ⟨i, hi, h⟩ := (hbad a ha).2
    exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨ha, h⟩⟩
  · intro i hi
    apply rare_rows_count _ (exceptional_count _ _ _ hr (hW i hi) (hm i hi) he)
    intro a ha
    obtain ⟨ha', hv⟩ := mem_filter.mp ha
    simpa only [mem_filter, mem_univ, true_and] using
      many_exceptional _ _ _ hr (hW i hi) (hq i hi) a (hbad a ha').1 hv

end TruthMines.Results.RandomTranslateCoverage
