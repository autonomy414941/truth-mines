module

public import TruthMines.Composition.Channel

/-!
# The mean square of a signed histogram over all prefix matches
-/

@[expose] public section

noncomputable section

namespace TruthMines.Composition

open Finset Function Real
open scoped Classical

open EvenSums TruthMines.Core.InformationTheory.SubsetSum

variable {A : Type} {q a b s : ℕ}

def displacement (z : Fin q → Grid s) (c : Fin q) := ((z c).val:ℝ) - s

def normSq (z : Fin q → Grid s) := ∑ c, displacement z c ^ 2

def diff (g : A → Column q b) (u : Tuple s A) (i : Fin b) (c : Fin q) :=
  delta (expand g) u (finProdFinEquiv (i,c))

theorem diff_eq (g : A → Column q b) (u : Tuple s A) (i : Fin b) (c : Fin q) :
    displacement (diff g u i) c =
      (tally (fun k ↦ g (u (true,k)) i) c : ℝ) - tally (fun k ↦ g (u (false,k)) i) c := by
  simp only [displacement,diff,delta_val,row,expand_entry,tally]

theorem sum_diff (g : A → Column q b) (u : Tuple s A) (i : Fin b) :
    ∑ c, displacement (diff g u i) c = 0 := by
  simp only [diff_eq, sum_sub_distrib, ← Nat.cast_sum,tally_sum,sub_self]

def centered (d c : Fin q) := (if d=c then (1:ℝ) else 0) - 1/q

theorem norm_centered (hq : 2 ≤ q) (d : Fin q) : ∑ c, centered d c ^ 2 = 1-1/q := by
  have hn : (q:ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have he (c : Fin q) : centered d c ^ 2 =
      (if d=c then (1:ℝ)-2/q else 0) + (1/q:ℝ)^2 := by
    unfold centered
    split <;> ring
  simp_rw [he,sum_add_distrib]
  simp
  field_simp
  ring

theorem center_sum (g : A → Column q b) (u : Tuple s A) (i : Fin b) (c : Fin q) :
    ∑ j, sign j.1 * centered (g (u j) i) c = displacement (diff g u i) c := by
  simp only [centered,mul_sub,sum_sub_distrib,← sum_mul,sign_sum,zero_mul,sub_zero]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, ← mul_sum,diff_eq,tally]
  push_cast
  norm_num [sign]
  ring

def variance (q s : ℕ) := 2*(s:ℝ)*(1-1/q)

theorem var_pos (hq : 2 ≤ q) (hs : 2 ≤ s) : 0 < variance q s := by
  have hq' : (1:ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hs' : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  exact mul_pos (by positivity) (sub_pos.mpr ((div_lt_one (by linarith)).mpr hq'))

theorem average [Fintype A] (hq : 2 ≤ q) (hs : 2 ≤ s) (f : A → Word a)
    (g : A → Column q b) (i : Fin b) :
    ∑ u ∈ hits s f, normSq (diff g u i) ≤ variance q s * energy s f := by
  have hh (c : Fin q) := weighted_signed_sq hs f (fun x ↦ centered (g x i) c)
  simp_rw [center_sum] at hh
  unfold normSq
  rw [sum_comm]
  refine (sum_le_sum (fun c _ ↦ hh c)).trans_eq ?_
  rw [sum_comm]
  conv_lhs =>
    arg 2
    ext j
    rw [sum_comm]
  simp_rw [norm_centered hq,sum_const,nsmul_eq_mul,card_univ,card_slots]
  unfold energy variance
  push_cast
  ring

end TruthMines.Composition
