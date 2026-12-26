module

public import TruthMines.Results.LiftComposition.Casimir
public import TruthMines.Results.LiftComposition.Cycle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! The connected cover is a balanced blow-up of an eight-cycle. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.LiftComposition

open Finset TruthMines.Core TruthMines.Core.InformationTheory
open scoped Classical InnerProductSpace

variable {R : Type} [Fintype R]

def crossed (R : Type) : Twist R := fun i j => (!i.1) && j.1

private def locate (R : Type) : Sector × R ≃ Vertex R where
  toFun x := (x.1.1,x.1.2.1,x.1.2.2,x.2)
  invFun y := ((y.1,y.2.1,y.2.2.1),y.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private def grouped (w : Wave R) (a b : Sector) : ℝ :=
  ∑ i, ∑ j, loss w (locate R (a,i)) (locate R (b,j))

private theorem grouped_symm (w : Wave R) (a b : Sector) : grouped w a b = grouped w b a := by
  unfold grouped
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => loss_symm ..

private theorem grouped_path [Nonempty R] (w : Wave R) (a b c : Sector) :
    grouped w a c ≤ 6 * grouped w a b + 3 * grouped w b c := by
  let d := fun x y => loss w (locate R x) (locate R y)
  have h (i j : R) :
      Fintype.card R * d (a,i) (c,j) ≤
        6 * (∑ k, d (a,i) (b,k)) + 3 * (∑ k, d (b,k) (c,j)) := by
    simpa only [sum_const,card_univ,nsmul_eq_mul,sum_add_distrib,← mul_sum] using
      sum_le_sum (s := univ) fun k _ =>
        loss_path w (locate R (a,i)) (locate R (b,k)) (locate R (c,j))
  have hs := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => h i j
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum] at hs
  rw [sum_comm (f := fun j k => d (b,k) (c,j))] at hs
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card R : ℝ) by positivity)
  unfold grouped
  unfold d at hs
  linarith only [hs]

private theorem all_groups (w : Wave R) :
    ∑ a, ∑ b, loss w a b = ∑ a, ∑ b, grouped w a b := by
  rw [← Equiv.sum_comp (locate R) (fun a => ∑ b, loss w a b), Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  have h (i : R) :
      (∑ b, loss w (locate R (a,i)) b) =
      ∑ b, ∑ j, loss w (locate R (a,i)) (locate R (b,j)) := by
    rw [← Equiv.sum_comp (locate R) (loss w _),Fintype.sum_prod_type]
  simp only [h,grouped]
  exact sum_comm

private theorem orientations (d : Sector → Sector → ℝ) (hs : ∀ a b, d a b = d b a) :
    travel d next =
    ∑ s, ∑ i, ∑ j, d (s,false,i) (xor s ((!i) && j),true,j) := by
  simp only [travel,Fintype.sum_prod_type,Fintype.sum_bool,next,Equiv.coe_fn_mk,
    Bool.false_eq_true,↓reduceIte,Bool.not_true,Bool.not_false,Bool.xor_true,
    Bool.xor_false,Bool.false_and,Bool.true_and]
  rw [hs (true,true,true),hs (true,true,false),hs (false,true,true),hs (false,true,false)]
  abel

private theorem all_edges (w : Wave R) :
    travel (grouped w) next =
    ∑ s, ∑ i, ∑ j, reject w (left s i) (right (crossed R) s i j) := by
  rw [orientations _ (grouped_symm w)]
  refine sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [Fintype.sum_prod_type (α₁ := Bool) (α₂ := R)]
  rw [sum_comm (s := (univ : Finset R)) (t := (univ : Finset Bool))]
  unfold grouped
  refine sum_congr rfl fun j _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  unfold loss
  rw [ite_eq_right (by simp [locate])]
  rfl

theorem connected_bound [Nonempty R] (w : Wave R) (hw : unit w) :
    1 / 88 ≤ logical (crossed R) w := by
  have h := complete_bound w hw
  rw [all_groups] at h
  have h' := cycle_bound _ (grouped_symm w) (grouped_path w)
  rw [all_edges] at h'
  unfold logical mass
  apply (le_div_iff₀ (by positivity)).mpr
  simp only [Letter,Vertex,Part,Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,
    Nat.cast_ofNat] at h ⊢
  linarith only [h,h']

end TruthMines.Results.LiftComposition
