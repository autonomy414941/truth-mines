module

public import TruthMines.Results.Composition.Series
public import TruthMines.Results.Composition.Benchmark

/-!
# A generating function upper bound for the entropy benchmark’s collision probability
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.Composition

open Finset Function Real
open scoped Classical

open EvenSums TruthMines.Core.InformationTheory.SubsetSum

variable {q s : ℕ}

theorem size_product {u : Fin q → ℕ} (ht : ∑ i, u i = s) :
    ((fiber s u).card:ℝ) ^ 2 * 5^s = (s.factorial:ℝ)^2 * ∏ i, term (u i) := by
  have he : ((fiber s u).card:ℝ) * ∏ j, ((u j).factorial:ℝ) = (s.factorial:ℝ) := by
    exact_mod_cast fiber_size u ht
  have hp (j) (_ : j ∈ univ) : (0:ℝ) < (u j).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hn := prod_pos hp
  rw [← he,mul_pow]
  unfold term
  rw [prod_div_distrib,prod_pow,prod_pow_eq_pow_sum,ht]
  field_simp

theorem series_total (q : ℕ) (hs : 5 ≤ s) :
    ∑ u ∈ histograms q s, ∏ i, term (u i) ≤ (171/10:ℝ)^q := by
  let v (z : Fin q → Fin (s+1)) (i : Fin q) := (z i).val
  have he : histograms q s ⊆ univ.image v := by
    intro u hu
    have hh := mem_histograms.mp hu
    have hl (i) : u i ≤ s :=
      (single_le_sum (f := u) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)).trans_eq hh
    exact mem_image.mpr ⟨fun i ↦ ⟨u i,Nat.lt_succ_iff.mpr (hl i)⟩,mem_univ _,rfl⟩
  have hp (u : Fin q → ℕ) : 0 ≤ ∏ i, term (u i) :=
    prod_nonneg (fun _ _ ↦ by unfold term; positivity)
  have hh := (sum_le_sum_of_subset_of_nonneg he (f := fun u ↦ ∏ i, term (u i))
    (fun u _ _ ↦ hp u)).trans (sum_image_le_of_nonneg (fun u _ ↦ hp u))
  refine hh.trans ?_
  unfold v
  rw [← Fintype.prod_sum (fun _ : Fin q ↦ fun i : Fin (s+1) ↦ term i.val),
    prod_const,card_univ,Fintype.card_fin,Fin.sum_univ_eq_sum_range term (s+1)]
  exact pow_le_pow_left₀ (sum_nonneg (fun _ _ ↦ by unfold term; positivity))
    (term_bound (s+1) (by omega)) q

theorem series_bound (q : ℕ) (hs : 5 ≤ s) :
    ((ties q s).card:ℝ) * 5^s ≤ (s.factorial:ℝ)^2 * (171/10:ℝ)^q := by
  rw [collision_sum,sum_mul]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (series_total q hs) (sq_nonneg _))
  rw [mul_sum]
  exact sum_congr rfl fun _ hu ↦ size_product (mem_histograms.mp hu)

theorem benchmark_cost (hq : 10000 ≤ q) :
    1.6*q < log (inverseChance q (2*q)) := by
  have hn : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hc := ties_pos (by omega : 2 ≤ q) (2*q)
  have hf : (0:ℝ) < (2*q).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hi := log_le_log (by positivity) (series_bound q (show 5 ≤ 2*q by omega))
  rw [log_mul hc.ne' (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow] at hi
  have hh := log_cost hq (by omega) (le_refl (2*q))
  unfold lf at hh
  rw [inverseChance,log_div (by positivity) hc.ne',log_pow]
  push_cast at hh hi ⊢
  rw [log_mul (by norm_num) hn.ne'] at hh
  linarith [mul_le_mul_of_nonneg_left ln2_upper hn.le,mul_le_mul_of_nonneg_left ln5_lower hn.le,
    mul_le_mul_of_nonneg_left lnBessel_upper hn.le]

end TruthMines.Results.Composition
