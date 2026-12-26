module

public import TruthMines.Results.Switching.Characters
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.NormNum

/-! Centered vectors with inner product minus one on edges for the
partner and for the complete graph on six vertices. -/

@[expose] public noncomputable section

open scoped Classical
open Finset Real
namespace TruthMines.Results.Switching

def spike (x : Point) : Point → ℝ :=
  Pi.single x 1 - Pi.single (antipode x) 1

theorem spike_char (x y : Point) : spike x ⬝ᵥ character y = 2 * character y x := by
  simp [spike,sub_dotProduct,single_dotProduct,sign_flip,two_mul]

theorem spike_self (x : Point) : spike x ⬝ᵥ spike x = 2 := by
  simp [spike,anti_ne x,
    (anti_ne x).symm]
  norm_num

theorem not_anti {x y : Point} (e : x.val ⬝ᵥ y.val ≠ 0) : y ≠ antipode x := by
  rintro rfl
  simp [anti_val,dotProduct_add,x.property] at e

theorem spike_edge {x y : Point} (h : x ≠ y) (e : x.val ⬝ᵥ y.val ≠ 0) :
    spike x ⬝ᵥ spike y = 0 := by
  have a := not_anti e
  have b := not_anti (x := y) (y := x) (by rwa [dotProduct_comm])
  simp [spike,a,b,h]

def base (x : Point) : Point → ℝ := spike x + (1/4:ℝ) • character x

theorem base_dot {x y : Point} (e : x.val ⬝ᵥ y.val ≠ 0) :
    base x ⬝ᵥ base y = if x = y then 3 else -1 := by
  unfold base
  rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_smul,
    smul_dotProduct, smul_dotProduct,dotProduct_smul,
    dotProduct_comm (character x) (spike y),spike_char,spike_char]
  have hx : character x y = -1 := by simp [character,sign,e]
  have hy : character y x = -1 := by unfold character; rwa [dotProduct_comm]
  rw [hx,hy]
  split_ifs with h
  · subst y
    rw [spike_self,char_self]
    norm_num
  rw [spike_edge h e,char_edge h e]
  norm_num

def partnerVec (x : Option Point) (j : Option Point) : ℝ :=
  x.elim (j.elim (-2) (fun _ => 0))
    (fun p => j.elim (1/2) (fun i => √(5/4) * base p i))

theorem partner_self (x : Option Point) : partnerVec x ⬝ᵥ partnerVec x = 4 := by
  rw [dotProduct,Fintype.sum_option]
  cases x with
  | none => norm_num [partnerVec]
  | some p =>
    have hp := base_dot (x := p) (y := p) (by simp [p.property])
    rw [ite_eq_left rfl,dotProduct] at hp
    simp only [partnerVec, Option.elim_some,Option.elim_none]
    simp_rw [mul_mul_mul_comm (√(5/4:ℝ)) _ (√(5/4:ℝ)) _,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 5/4)]
    rw [← mul_sum,hp]
    norm_num

theorem partner_edge (x y : Option Point) (e : partner.Adj x y) :
    partnerVec x ⬝ᵥ partnerVec y = -1 := by
  rw [dotProduct,Fintype.sum_option]
  cases x <;> cases y
  · exact e.elim
  · norm_num [partnerVec]
  · norm_num [partnerVec]
  rename_i p q
  have hp := base_dot (x := p) (y := q) e.2
  rw [ite_eq_right e.1,dotProduct] at hp
  simp only [partnerVec, Option.elim_some,Option.elim_none]
  simp_rw [mul_mul_mul_comm (√(5/4:ℝ)) _ (√(5/4:ℝ)) _,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 5/4)]
  rw [← mul_sum,hp]
  norm_num

def simplex (i j : Fin 6) : ℝ := √6 * ((if i = j then 1 else 0) - 1/6)

theorem simplex_dot (i j : Fin 6) :
    simplex i ⬝ᵥ simplex j = if i = j then 5 else -1 := by
  unfold dotProduct simplex
  simp_rw [mul_mul_mul_comm (√6) _ (√6) _, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 6)]
  rw [← mul_sum]
  simp_rw [sub_mul, mul_sub,sum_sub_distrib]
  simp [ite_mul,mul_ite]
  split <;> norm_num

end TruthMines.Results.Switching
