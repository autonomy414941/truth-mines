module

public import TruthMines.Results.Composition.Logs

/-!
# A family of histograms with entries zero to three
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.Composition

open Finset Function Real
open scoped Classical

open EvenSums TruthMines.Core.InformationTheory.SubsetSum

variable {q k : ℕ}

def shape (q k : ℕ) : Fin 4 → ℕ := ![6*k,q-11*k,4*k,k]

def profile {q : ℕ} (w : Fin q → Fin 4) (i : Fin q) := (w i).val

theorem profile_inj (q : ℕ) : Injective (@profile q) := by
  intro u v he
  exact funext (fun i ↦ Fin.ext (congrFun he i))

theorem shape_sum (hk : k = q/20) : ∑ j, shape q k j = q := by
  simp [shape,Fin.sum_univ_succ]
  omega

theorem profile_sum (hk : k = q/20) {w : Fin q → Fin 4}
    (hw : w ∈ fiber q (shape q k)) : ∑ i, profile w i = q := by
  unfold profile
  rw [length_labels (mem_filter.mp hw).2]
  simp [shape,Fin.sum_univ_succ]
  omega

theorem profile_factorials {w : Fin q → Fin 4} (hw : w ∈ fiber q (shape q k)) :
    ∑ i, lf (profile w i) = 4*k*log 2 + k*log 6 := by
  have hh := sum_labels (mem_filter.mp hw).2 (fun j ↦ lf j.val)
  unfold profile
  rw [hh]
  norm_num [Fin.sum_univ_succ,shape,lf,Nat.factorial]

theorem shape_count (hq : 10000 ≤ q) (hk : k = q/20) :
    0.728*(q:ℝ) + 2*(4*k*log 2 + k*log 6) ≤
      log ((fiber q (shape q k)).card:ℝ) := by
  have h1 := partial_cost (n := 6*k) hq (by omega) (by omega) (by norm_num : (0:ℝ)<10/3)
    lnSmall_lower (by
      push_cast
      linarith [show (20:ℝ)*k ≤ q by exact_mod_cast (show 20*k ≤ q by omega)])
  have h2 := partial_cost (n := q-11*k) hq (by omega) (by omega) (by norm_num : (0:ℝ)<250/113)
    lnLarge_lower (by
      have hh : 250*(q-11*k) ≤ 113*q := by omega
      have hl : (250:ℝ)*↑(q-11*k) ≤ 113*q := by exact_mod_cast hh
      linarith)
  have h3 := partial_cost (n := 4*k) hq (by omega) (by omega) (by norm_num : (0:ℝ)<5)
    ln5_lower (by exact_mod_cast (show 5*(4*k) ≤ q by omega))
  have h4 := partial_cost (n := k) hq (by omega) (by omega) (by norm_num : (0:ℝ)<20)
    ln20_lower (by exact_mod_cast (show 20*k ≤ q by omega))
  have hl : (20:ℝ)*k ≤ q := by exact_mod_cast (show 20*k ≤ q by omega)
  rw [fiber_log (shape_sum hk)]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty, sum_empty]
  norm_num [shape]
  rw [Nat.cast_sub (by omega : 11*k ≤ q)] at h2
  push_cast at h1 h2 h3
  linarith [(factorial_bounds q (by omega)).1,
    mul_le_mul_of_nonneg_left ln2_upper (Nat.cast_nonneg (α := ℝ) k),
    mul_le_mul_of_nonneg_left ln6_upper (Nat.cast_nonneg (α := ℝ) k)]

end TruthMines.Results.Composition
