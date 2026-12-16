module

public import TruthMines.WalshGrowth.Averaging
public import TruthMines.WalshGrowth.Quadratic

/-!
# Induction on the number of free coordinates
-/

@[expose] public section

noncomputable section

namespace TruthMines.WalshGrowth

open Finset Real
open scoped Classical BigOperators

variable {ι J : Type*}

def shrink (D : ℝ) (a : Finset ι → ℝ) (S : Finset ι) := a S / D

def budget (L : ℝ) (d : ℕ) :=
  2 * halfCost d * (12*L^2)^((3:ℝ)/4) / scale L 2

lemma budget_pos {d : ℕ} (hd : 0 < d) {L : ℝ} (hL : 0 < L) : 0 < budget L d := by
  have := halfCost_pos hd
  have := scale_pos L 2
  unfold budget
  positivity

variable {U : Finset ι} {a : Finset ι → ℝ} {d : ℕ} {L : ℝ}

private theorem normalize (D : ℝ) (hb : Bdd U a 1) (he : Deg U a d)
    (h : 1 ≤ potential (scale L) U (shrink D a)) :
    ∃ b, Bdd U b 1 ∧ Deg U b d ∧ potential (scale L) U (shrink D b) = 1 := by
  let f (z : ℝ) := potential (scale L) U (shrink D (fun S => z*a S))
  have hf : Continuous f := by
    unfold f potential
    apply continuous_finsetSum
    intro S hS
    apply continuous_const.mul
    unfold atom shrink
    exact Continuous.rpow_const (by fun_prop) (fun _ => Or.inr (by unfold pr; positivity))
  have h0 : f 0 = 0 := by
    refine sum_eq_zero fun S hS => ?_
    have hs := (mem_filter.mp hS).2
    have hp := pr_pos (show (0:ℝ) < S.card by exact_mod_cast (show 0 < S.card by omega))
    simp [atom, shrink, Real.zero_rpow hp.ne']
  have h1 : 1 ≤ f 1 := by simpa [f] using h
  obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc zero_le_one hf.continuousOn
    (Set.mem_Icc.mpr ⟨h0.le.trans zero_le_one,h1⟩)
  refine ⟨fun S => z*a S, ?_, ?_, hz'⟩
  · intro x hx
    have hh : poly U (fun S => z*a S) x = z*poly U a x := by
      simp only [poly, mul_sum, mul_assoc]
    rw [hh, abs_mul, abs_of_nonneg hz.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hz.2).trans (hb x hx)
  · intro S hS hs
    simp [he _ hS hs]

private theorem split_focus (L : ℝ) (U : Finset ι) (a : Finset ι → ℝ) :
    potential (scale L) U a =
      3 * (∑ S ∈ U.powerset with S.card = 2, (|a S| / scale L 2)^((4:ℝ)/3)) +
      highPart (scale L) U a := by
  unfold potential
  rw [← sum_filter_add_sum_filter_not (focus U) (fun S => S.card = 2)]
  congr 1
  · rw [mul_sum]
    refine sum_congr ?_ fun S hS => ?_
    · ext S
      simp only [focus, mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,h.2.ge⟩,h.2⟩⟩
    · have h := (mem_filter.mp hS).2
      rw [atom,h]
      norm_num [pr]
  · symm
    apply sum_subset
    · intro S hs
      obtain ⟨hS,hc,_⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hS, by omega⟩, by omega⟩
    · intro S hs hn
      obtain ⟨hS,hne⟩ := mem_filter.mp hs
      obtain ⟨hS,hc⟩ := mem_filter.mp hS
      have hh : a S = 0 := by
        by_contra h
        exact hn (mem_filter.mpr ⟨hS,by omega,h⟩)
      have hp := pr_pos (show (0:ℝ) < S.card by exact_mod_cast (show 0 < S.card by omega))
      simp [atom,hh,Real.zero_rpow hp.ne']

variable [DecidableEq ι] [Fintype ι]

theorem low_cost (hd : 0 < d) (hL : 0 < L)
    (hb : Bdd U a 1) (he : Deg U a d) :
    potential (scale L) U (shrink (budget L d) a) ≤
      1 / (2 * L^2) + highPart (scale L) U (shrink (budget L d) a) := by
  rw [split_focus]
  apply add_le_add_left
  have hv := scale_pos L 2
  have hc := halfCost_pos hd
  have hp := budget_pos hd hL
  have h1 : ∀ S : Finset ι, (|shrink (budget L d) a S| / scale L 2)^((4:ℝ)/3) =
      |a S|^((4:ℝ)/3) / ((2 * halfCost d)^((4:ℝ)/3) * (12*L^2)) := by
    intro S
    rw [shrink, abs_div, abs_of_pos hp, div_div, budget, div_mul_cancel₀ _ hv.ne',
      Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), show (3:ℝ)/4*(4/3)=1 by norm_num, Real.rpow_one]
  simp_rw [h1]
  rw [← sum_div]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (second_bound hd hb he) (by positivity)) (by norm_num : (0:ℝ) ≤ 3)).trans_eq ?_
  field_simp
  ring

omit [Fintype ι] in
private theorem fix_shrink (D : ℝ) (a : Finset ι → ℝ) (V : Finset ι) (x : ι → ℝ) :
    fixBlock V (shrink D a) x = shrink D (fixBlock V a x) := by
  funext S
  unfold shrink fixBlock poly
  rw [sum_div]
  exact sum_congr rfl fun _ _ => by ring

/-- Subcritical normalization in every dimension. -/
theorem potential_bound [DecidableEq J] [Fintype J] [Nonempty J]
    (hd : 0 < d) (hL : 1000 ≤ L) (hl : (Fintype.card J:ℝ) = L)
    (hb : Bdd U a 1) (he : Deg U a d) :
    potential (scale L) U (shrink (budget L d) a) < 1 := by
  have hp : 0 < L := by linarith
  induction U using Finset.strongInductionOn generalizing a with
  | _ U ih =>
    by_contra! h
    obtain ⟨b,hb',he',hh⟩ := normalize (L := L) _ hb he h
    have hfix (D : Finset ι) (hD : D ⊆ U) (y : ι → Bool) :
        potential (scale L) (U \ D)
          (fixBlock D (shrink (budget L d) b) (sign ∘ y)) ≤ 1 := by
      rcases D.eq_empty_or_nonempty with h0|hne
      · subst D
        have hf : fixBlock ∅ (shrink (budget L d) b) (sign ∘ y) = shrink (budget L d) b := by
          funext S
          simp [fixBlock,poly]
        rw [hf, sdiff_empty, hh]
      rw [fix_shrink]
      have hbb : Bdd (U \ D ∪ D) b 1 := by rwa [sdiff_union_of_subset hD]
      have hdd : Deg (U \ D ∪ D) b d := by rwa [sdiff_union_of_subset hD]
      exact (ih (U \ D) (sdiff_ssubset hD hne)
        (hbb.fix sdiff_disjoint (y := sign ∘ y) (by simp)) (hdd.fix _)).le
    have hg := high_bound hL hl hh.le hfix
    have hx := low_cost hd hp hb' he'
    rw [hh] at hx
    have hz := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ L + 1/L)
    rw [mul_add] at hz
    have hlt : (L+1/L) * (1/(2*L^2)) < 1/L := by
      field_simp
      nlinarith
    linarith

end TruthMines.WalshGrowth
