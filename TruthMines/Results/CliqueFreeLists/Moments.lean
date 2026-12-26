module

public import TruthMines.Results.CliqueFreeLists.Distribution

/-!
# First and second moments of the weight covered in one trial
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.CliqueFreeLists

variable {V : Type*}

open CliqueFreeFractional

variable {G : SimpleGraph V} {S T U : Finset V} {x y z : V} {d r m : ℕ} {a b s : ℝ} {f : V → ℕ}

variable {L : Law (Independent G S)} {w : V → ℝ}

def draw (U : Finset V) (w : V → ℝ) (I : Finset V) :=
  ∑ x ∈ U, w x * hit x I

def Bounded (U : Finset V) (w : V → ℝ) := ∀ x ∈ U, 0 ≤ w x ∧ w x ≤ 1

theorem Bounded.nn (h : Bounded U w) (I : Finset V) : 0 ≤ draw U w I :=
  sum_nonneg fun x hx => mul_nonneg (h _ hx).1 (hit_nn x I)

theorem Spread.first (t : Spread S d m b L) (sub : U ⊆ S) (h : Bounded U w) :
    (4*b/d) * ∑ x ∈ U, w x ≤ L.E (draw U w) := by
  unfold draw
  rw [L.sum,mul_sum]
  exact sum_le_sum fun x hx => by
    rw [L.mul,mul_comm (4*b/d)]
    exact mul_le_mul_of_nonneg_left (t.lower x (sub hx)) (h _ hx).1

private theorem pair_bound (t : Spread S d m b L) (hx : x ∈ S) (hy : y ∈ S)
    (hw : w y ≤ 1) :
    L.E (fun I => hit x I * (w y * hit y I)) ≤
      ((m:ℝ)/d)^2 + (if x = y then (m:ℝ)/d else 0) := by
  have cmp : L.E (fun I => hit x I * (w y * hit y I)) ≤ L.E (allIn {x,y}) := by
    rw [allIn_pair]
    apply L.mono
    intro I _
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hit_nn _ _) hw) (hit_nn _ _)
  apply cmp.trans
  by_cases ne : x = y
  · subst y
    simpa only [pair_eq_singleton, allIn_one, ite_true] using
      (t.upper x hx).trans (le_add_of_nonneg_left (sq_nonneg ((m:ℝ)/d)))
  rw [ite_eq_right ne,add_zero]
  exact t.pair x hx y hy ne

private theorem row (t : Spread S d m b L) (sub : U ⊆ S) (size : #U ≤ d)
    (hd : 0 < d) (h : Bounded U w) (hx : x ∈ U) :
    L.E (fun I => hit x I * draw U w I) ≤ ((m:ℝ)+m^2)/d := by
  simp only [draw,mul_sum,L.sum]
  refine (sum_le_sum (s := U) (fun y hy =>
    pair_bound t (sub hx) (sub hy) (h y hy).2)).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq,ite_eq_left hx]
  have le : (#U : ℝ) ≤ d := by exact_mod_cast size
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_right le
    (sq_nonneg ((m:ℝ)/d))) (le_refl _)) ?_
  apply le_of_eq
  field_simp
  ring

theorem Spread.second (t : Spread S d m b L) (sub : U ⊆ S) (size : #U ≤ d)
    (hd : 0 < d) (h : Bounded U w) :
    L.E (fun I => (draw U w I)^2) ≤ (((m:ℝ)+m^2)/d) * ∑ x ∈ U, w x := by
  have he (I : Finset V) :
      draw U w I ^ 2 = ∑ x ∈ U, w x * (hit x I * draw U w I) := by
    rw [sq]
    conv_lhs => lhs; unfold draw
    rw [sum_mul]
    simp only [mul_assoc]
  simp only [he,L.sum,L.mul]
  rw [mul_sum]
  exact sum_le_sum fun x hx => by
    rw [mul_comm _ (w x)]
    exact mul_le_mul_of_nonneg_left (row t sub size hd h hx) (h _ hx).1

end TruthMines.Results.CliqueFreeLists
