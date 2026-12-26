module

public import TruthMines.Results.BlackwellCorner.Grouping

/-!
# Frequency of usable groups

When there is room with high probability, the number of groups
per source symbol converges to half the mark probability. The loss of
a single unpaired mark and the overflow probability both vanish.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner

open Finset Filter Real
open scoped Classical
open TruthMines.Core.InformationTheory.UniformAverage
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

namespace Groups

variable {Ω X Y I : Type} [Fintype Ω] [Nonempty Ω] (F : Ω → Prop) (d : ℕ)

def mean (n : ℕ) :=
  avg (fun w : Word Ω n ↦ (groups d (level F w) : ℝ)) / n

private theorem mean_level (n : ℕ) :
    avg (fun w : Word Ω n ↦ ((level F w).val : ℝ)) = n * portion F := by
  change avg (fun w : Word Ω n ↦ (weight (F ∘ w) : ℝ)) = _
  simp_rw [weight_real]
  exact avg_blocks (fun w ↦ ind (F w)) n

private theorem mean_range (h : d * portion F < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, 0 < n ∧ mean F d n ≤ portion F / 2 ∧ portion F / 2 - δ ≤ mean F d n := by
  have ha : avg (fun w ↦ (d : ℝ) * ind (F w)) < 1 := by rw [avg_const_mul]; exact h
  obtain ⟨n, ⟨hn,hs⟩,ht⟩ := (((eventually_gt_atTop 0).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1/δ)))).and
    (typical _ ha hδ)).exists
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let v (w : Word Ω n) := (groups d (level F w) : ℝ)
  let a (w : Word Ω n) := ((level F w).val : ℝ)
  let b (w : Word Ω n) := ind (n < (level F w).val * d)
  have he : avg b < δ := by
    refine lt_of_eq_of_lt ?_ ht
    congr 1
    funext w
    rw [← mul_sum, mul_one]
    change ind (n < weight (F ∘ w) * d) = ind ((n : ℝ) < d * ∑ i, ind ((F ∘ w) i))
    rw [← weight_real,mul_comm (d : ℝ),← Nat.cast_mul,Nat.cast_lt]
  have hu : avg (fun w ↦ 2*v w) ≤ avg a := by
    apply avg_mono
    intro w
    change 2 * (groups d (level F w) : ℝ) ≤ ((level F w).val : ℝ)
    exact_mod_cast (show 2 * groups d (level F w) ≤ (level F w).val by unfold groups; split <;> omega)
  have hl : avg a ≤ avg (fun w ↦ (2*v w + 1) + (n : ℝ) * b w) := by
    apply avg_mono
    intro w
    unfold a v b groups
    split
    next hfit =>
      rw [ind_false (not_lt.mpr hfit),mul_zero,add_zero]
      exact_mod_cast (show (level F w).val ≤ 2*((level F w).val / 2) + 1 by omega)
    next hfit =>
      rw [ind_true (lt_of_not_ge hfit)]
      have hh : ((level F w).val : ℝ) ≤ n := Nat.cast_le.mpr (Nat.le_of_lt_succ (level F w).isLt)
      linarith
  rw [avg_const_mul] at hu
  rw [avg_add (fun w ↦ 2*v w + 1) (fun w ↦ (n:ℝ) * b w),
    avg_add (fun w ↦ 2*v w) (fun _ ↦ 1),avg_const_mul,avg_const_mul,avg_const] at hl
  have hm : avg a = n * portion F := mean_level F n
  refine ⟨n,hn,(div_le_iff₀ hp).mpr ?_,(le_div_iff₀ hp).mpr ?_⟩
  · change avg v ≤ _
    linarith
  · change _ ≤ avg v
    linarith [(div_lt_iff₀ hδ).mp hs,mul_lt_mul_of_pos_left he hp]

variable {F} {T : (I → Prop) → Prop} {P : Point} {x : Ω → X} {y : Ω → Y} {t r s : ℝ}
  [Fintype X] [Fintype Y] [Fintype I] [DecidableEq I]
  [Nonempty (Subtype F)] [Nonempty (Subtype (unmarked F))] [Nonempty (Subtype (template F T))]

private theorem at_length (h : Joint x y) (hl : Local x F) (ht : ∀ v, T v → weight v = 2)
    (j : Gain P (branch (template F T) (atIndices I x))
      (branch (template F T) (atIndices I y)) t r s) {n : ℕ} (hn : 0 < n) :
    let a := mean F (Fintype.card I) n
    Gain P x y (a*t) (a*r) (a*s) := by
  let g (k : Fin (n+1)) : ℝ := groups (Fintype.card I) k
  have he : Local (block n x) (level F) := by
    intro w v hw
    apply Fin.ext
    exact congrArg weight (hl.block_map n w v hw)
  have hh := free (P := P) (y := block n y) (u := fun i ↦ g i*t)
    (l := fun i ↦ g i*r) (m := fun i ↦ g i*s) he
    (fun k hk ↦ Gain.inst (at_level h hl ht j k hk))
  have hm (a : ℝ) :
      (∑ i, portion (fun w : Word Ω n ↦ level F w = i) * (g i * a)) / n =
        mean F (Fintype.card I) n * a := by
    simp_rw [← mul_assoc,← sum_mul]
    rw [portion_average]
    change (avg (g ∘ level F) * a / n) = avg (g ∘ level F) / n * a
    ring
  have hg := hh.unblock hn
  rw [hm,hm,hm] at hg
  exact hg

theorem pair_rate (h : Joint x y) (hl : Local x F) (ht : ∀ v, T v → weight v = 2)
    (hf : Fintype.card I * portion F < 1) (ht' : 0 ≤ t) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (j : Gain P (branch (template F T) (atIndices I x))
      (branch (template F T) (atIndices I y)) t r s) :
    Gain P x y (portion F / 2 * t) (portion F / 2 * r) (portion F / 2 * s) := by
  apply Gain.close
  intro ε hε
  let δ := ε / (r+s+1)
  have hp : 0 < r+s+1 := by linarith
  have hh : 0 < δ := div_pos hε hp
  have he : δ * (r+s+1) = ε := div_mul_cancel₀ _ hp.ne'
  obtain ⟨n,hn,hu,hl'⟩ := mean_range F _ hf hh
  apply (at_length h hl ht j hn).mono
  · exact (mul_le_mul_of_nonneg_right hu ht').trans (le_add_of_nonneg_right hε.le)
  · linarith [mul_le_mul_of_nonneg_right hl' hr,mul_nonneg hh.le hs]
  · linarith [mul_le_mul_of_nonneg_right hl' hs,mul_nonneg hh.le hr]

end Groups

end TruthMines.BMC.Corner
