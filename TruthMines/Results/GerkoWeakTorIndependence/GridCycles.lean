module

public import TruthMines.Results.GerkoWeakTorIndependence.Resolution
public import Mathlib.Data.Fin.Basic

@[expose] public noncomputable section

namespace TruthMines.Results.GerkoWeakTorIndependence

open TrivSqZeroExt
open scoped RightActions

def c0 (s : S) : F := s.fst.fst
def cx (s : S) : F := s.fst.snd
def cy (s : S) : F := s.snd.fst
def cxy (s : S) : F := s.snd.snd

@[simp] theorem c0_mk (a b c d : F) : c0 (mkS a b c d)=a := rfl
@[simp] theorem cx_mk (a b c d : F) : cx (mkS a b c d)=b := rfl
@[simp] theorem cy_mk (a b c d : F) : cy (mkS a b c d)=c := rfl
@[simp] theorem cxy_mk (a b c d : F) : cxy (mkS a b c d)=d := rfl

@[simp] theorem mkS_add (a b c d A B C' D' : F) :
    mkS a b c d + mkS A B C' D' = mkS (a+A) (b+B) (c+C') (d+D') := rfl

@[simp] theorem x_act_mk (a b c d : F) :
    x • mkS a b c d = mkS 0 a 0 c := by
  change (mkS 0 1 0 0)*mkS a b c d = _
  rw [mkS_mul]
  simp

@[simp] theorem y_act_mk (a b c d : F) :
    y • mkS a b c d = mkS 0 0 a b := by
  change (mkS 0 0 1 0)*mkS a b c d = _
  rw [mkS_mul]
  simp

theorem act_sum_coords (u v : S) :
    x • u + y • v = mkS 0 (c0 u) (c0 v) (cy u + cx v) := by
  conv_lhs => rw [mkS_surj u,mkS_surj v]
  simp only [x_act_mk,y_act_mk,mkS_add,c0,cx,cy,zero_add,add_zero]

theorem F_add_self (a : F) : a+a=0 := by
  rw [← two_mul]
  have h : (2:F)=0 := by decide
  rw [h,zero_mul]

theorem coeff_eq_of_add_zero (a b : F) (h : a+b=0) : a=b := by
  calc
    a = a + (b+b) := by rw [F_add_self,add_zero]
    _ = (a+b)+b := by rw [add_assoc]
    _ = b := by rw [h,zero_add]

/-- In the explicit rectangular tensor coordinates the differential
is x times the next component plus y times the current component.
Characteristic two makes the standard alternating sign equal to +1. -/
def gridDiff {n : ℕ} (v : Fin (n+2) → S) : Fin (n+1) → S :=
  fun p => x • v p.succ + y • v p.castSucc

theorem grid_cycle_coeff {n : ℕ} (v : Fin (n+2) → S)
    (hv : gridDiff v = 0) (p : Fin (n+1)) :
    c0 (v p.succ)=0 ∧ c0 (v p.castSucc)=0 ∧
    cy (v p.succ)=cx (v p.castSucc) := by
  have he := congrFun hv p
  change x • v p.succ + y • v p.castSucc = 0 at he
  rw [act_sum_coords] at he
  have ha := congrArg cx he
  have hb := congrArg cy he
  have hc := congrArg cxy he
  refine ⟨ha,hb,?_⟩
  exact coeff_eq_of_add_zero _ _ hc

theorem grid_cycle_constant_zero {n : ℕ} (v : Fin (n+2) → S)
    (hv : gridDiff v=0) (p : Fin (n+2)) : c0 (v p)=0 := by
  by_cases hp : p.val=0
  · have e : p=(0 : Fin (n+1)).castSucc := Fin.ext hp
    rw [e]
    exact (grid_cycle_coeff v hv 0).2.1
  · let q : Fin (n+1) := ⟨p.val-1,by omega⟩
    have e : p=q.succ := Fin.ext (by dsimp [q]; omega)
    rw [e]
    exact (grid_cycle_coeff v hv q).1

/-- The all-degree constructive cycle-boundary argument in the
two-variable dual-number algebra. This is not an enumeration. -/
theorem grid_exact (n : ℕ) (v : Fin (n+2) → S)
    (hv : gridDiff v=0) : ∃ w : Fin (n+3) → S, gridDiff w=v := by
  let w : Fin (n+3) → S := fun i =>
    if hi : i.val=0 then
      mkS (cy (v 0)) 0 0 0
    else
      let j : Fin (n+2) := ⟨i.val-1,by omega⟩
      mkS (cx (v j)) 0 (cxy (v j)) 0
  refine ⟨w,?_⟩
  funext p
  change x • w p.succ + y • w p.castSucc = v p
  have hw₁ : w p.succ = mkS (cx (v p)) 0 (cxy (v p)) 0 := by
    simp [w,Fin.succ]
  have hw₀ : c0 (w p.castSucc) = cy (v p) := by
    by_cases hp : p.val=0
    · have h : p=0 := Fin.ext hp
      subst p
      simp [w]
    · let q : Fin (n+1) := ⟨p.val-1,by omega⟩
      have h₁ : p=q.succ := Fin.ext (by dsimp [q]; omega)
      have h₂ : (⟨p.val-1, by omega⟩ : Fin (n+2)) = q.castSucc := Fin.ext rfl
      simp only [w,Fin.val_castSucc, dite_eq_right hp, c0_mk,h₂]
      rw [h₁]
      exact (grid_cycle_coeff v hv q).2.2.symm
  have hwx : cx (w p.castSucc)=0 := by
    dsimp [w]
    split <;> rfl
  rw [act_sum_coords,hw₁,hw₀,hwx,c0_mk,cy_mk,add_zero]
  rw [← grid_cycle_constant_zero v hv p]
  exact (mkS_surj (v p)).symm

theorem grid_zero_class_nonzero :
    ¬ ∃ w : Fin 2 → S, gridDiff w = fun _ : Fin 1 => (1:S) := by
  rintro ⟨w,hw⟩
  have e := congrFun hw 0
  change x • w (0 : Fin 1).succ + y • w (0 : Fin 1).castSucc = 1 at e
  rw [act_sum_coords] at e
  have he := congrArg c0 e
  change (0:F)=1 at he
  exact zero_ne_one he

end TruthMines.Results.GerkoWeakTorIndependence
