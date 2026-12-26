module

public import TruthMines.Results.TripleGap.Switch

/-!
# How a parity sign controls all four shortened triple counts
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TripleGap

open Finset Function Real
open scoped Classical

open TruthMines.Core.InformationTheory.SubsetSum

variable {A : Type} {b : ℕ}

def extreme (n : ℕ) := if n = 0 ∨ n = 3 then 1 else 0

def kernel (n : ℕ) : ℝ := if n = 2 then 1 else if n = 1 ∨ n = 3 then r else 0

theorem kernel_nonneg (n : ℕ) : 0 ≤ kernel n := by
  unfold kernel
  split_ifs <;> first | exact r_pos.le | norm_num

def ones (v : I → Bool) (d : Bool) := ∑ j : Fin 2, (v (d,j)).toNat

def shortened (v : I → Bool) (j : I) := ∑ i ∈ univ.erase j, bit i.1 (v i)

set_option maxHeartbeats 1000000 in
private theorem table :
    ∀ v : I → Bool,
    (∀ j, shortened v j + bit j.1 (v j) + ones v false = ones v true + 2) ∧
    ((ones v true = ones v false ∨ ones v true + ones v false ≠ 2) →
      (∑ j, extreme (shortened v j)) = if ones v true = ones v false then 0 else 1) := by
  decide +kernel

theorem kernel_eq (j : I) (g : A → Word b) (u : Quad A) (k : Fin b) :
    K (row g u true k) (row g u false k) =
      kernel ((digit j g u k).val + bit j.1 (g (u j) k)) := by
  have he : (digit j g u k).val + bit j.1 (g (u j) k) + row g u false k =
      row g u true k + 2 := (table (fun i ↦ g (u i) k)).1 j
  have := row_le g u true k
  have := row_le g u false k
  unfold K kernel
  split_ifs <;> first | rfl | omega

theorem prod_parity (g : A → Word b) (u : Quad A) (k : Fin b) :
    ∏ i, parity (g (u i) k) = (-1:ℝ)^(row g u true k+row g u false k) := by
  have he (d : Bool) : parity d = (-1:ℝ)^d.toNat := by cases d <;> norm_num [parity]
  simp_rw [he, prod_pow_eq_pow_sum, Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

theorem extremes (g : A → Word b) (u : Quad A) (k : Fin b) (hv : value g u ≠ 0) :
    2 * ∑ j, (extreme (digit j g u k).val : ℝ) = 1 - ∏ i, parity (g (u i) k) := by
  have hk : K (row g u true k) (row g u false k) ≠ 0 := by
    intro he
    exact hv (prod_eq_zero (mem_univ k) he)
  have he : row g u true k = row g u false k ∨ row g u true k + row g u false k ≠ 2 := by
    unfold K at hk
    split_ifs at hk <;> tauto
  have ha : (∑ j, extreme (digit j g u k).val) =
      if row g u true k = row g u false k then 0 else 1 :=
    (table (fun i ↦ g (u i) k)).2 he
  rw [← Nat.cast_sum, ha, prod_parity]
  generalize hp : row g u true k = p at *
  generalize hq : row g u false k = q at *
  have h1 := hp ▸ row_le g u true k
  have h2 := hq ▸ row_le g u false k
  interval_cases p <;> interval_cases q <;> norm_num at he <;> norm_num

end TruthMines.Results.TripleGap
