module

public import TruthMines.Martin.Dichotomy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # An expanding family that preserves a designated row difference -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.Martin

variable {n : ℕ}


abbrev Step := Option (Option (Bool × Bool × Fin 5))
abbrev port : Row := some true

def act : Step → X → X
  | none => id
  | some none => gen none port true 0
  | some (some (i,b,r)) => gen (some i) (some (!i)) b r

def finiteAct : Step → Block n → Block n
  | none => id
  | some none => test none port true 0
  | some (some (i,b,r)) => test (some i) (some (!i)) b r

theorem finiteAct_inv (s : Step) : Function.Involutive (finiteAct (n:=n) s) := by
  rcases s with _|(_|⟨i,b,r⟩)
  · exact fun _ => rfl
  · exact row_inv (by decide : (none : Row) ≠ port) _
  · rw [finiteAct,test]
    exact row_inv (by simp) _

theorem act_law (s : Step) : MeasurePreserving (act s) fair fair := by
  rcases s with _|(_|⟨i,b,r⟩)
  · exact MeasurePreserving.id _
  · exact gen_law (by decide : (none : Row) ≠ port) _ _
  · exact gen_law (by simp : (some i : Row) ≠ some (!i)) _ _

theorem trunc_act (n : ℕ) (s : Step) (x : X) :
    trunc n (act s x) = finiteAct s (trunc n x) := by
  rcases s with _|(_|⟨i,b,r⟩)
  · rfl
  · exact trunc_gen _ _ _ _ _ _
  · exact trunc_gen _ _ _ _ _ _

def addTwin (a : Twin n) := panel (Equiv.refl Row) (fun _ => unitWord n 0) a

def twFrame (n : ℕ) : Frame n (Block n) where
  P := addTwin
  S i j := mix (Equiv.refl Row) i (j.val+1)
  zero _ := panel_zero _ _ _
  add _ _ _ := panel_add _ _ _ _ _
  inv i _ := mix_inv _ i _
  conj _ _ _ _ := panel_conj _ _ _ _ _ _

theorem addTwin_bound (v : Block n → ℝ) {δ : ℝ} (h : ∀ s, energy v (finiteAct s) ≤ δ)
    (a : Twin n) : energy v (addTwin a) ≤ 96*δ := by
  apply (twFrame n).relative_gap v
  · intro i j
    simp only [twFrame,addTwin,panel_unit,Equiv.refl_apply]
    have hh := h (some (some (i,false,⟨j.val,by omega⟩)))
    rw [finiteAct,test] at hh
    exact hh
  · intro i j
    have hh := h (some (some (i,true,⟨j.val+1,by omega⟩)))
    rw [finiteAct,test] at hh
    exact hh

@[simp] theorem addTwin_none (a : Twin n) (x : Block n) : addTwin a x none = x none := rfl
@[simp] theorem addTwin_some (a : Twin n) (x : Block n) (i : Bool) :
    addTwin a x (some i) = x (some i) + a i := by
  change _ + conv (a i) (unitWord n 0) = _
  rw [conv_one]

theorem lag_zero (x : Word n) : lag 0 x = x := by ext; simp [lag]

def bus (x : Block n) := finiteAct (some none) x
@[simp] theorem bus_none (x : Block n) : bus x none = x none + x port := by
  simp [bus,finiteAct,test,rowOp,src,lag_zero]
@[simp] theorem bus_some (x : Block n) (i : Bool) : bus x (some i) = x (some i) := rfl

theorem make_shift (b : Block n) : ∃ a c : Twin n,
    (fun x => x+b) = bus ∘ addTwin c ∘ bus ∘ addTwin a := by
  let c : Twin n := fun _ => b none
  let a : Twin n := fun i => b (some i) + b none
  refine ⟨a,c,?_⟩
  funext x r k
  rcases r with _|i
  · simp only [Function.comp_apply,Pi.add_apply,port,bus_none,bus_some,addTwin_none,
      addTwin_some,a,c]
    simp [CharTwo.add_self_eq_zero,add_comm,add_left_comm]
  · simp [a,c,add_assoc,CharTwo.add_self_eq_zero]

theorem energy_comp {Ω : Type} [Fintype Ω] (v : Ω → ℝ) {f : Ω → Ω}
    (hf : Function.Involutive f) (g : Ω → Ω) :
    energy v (g ∘ f) ≤ 2*energy v g + 2*energy v f := by
  have he : energy v g = ∑ x, (v (g (f x)) - v (f x))^2 :=
    (Equiv.sum_comp hf.toPerm (fun x => (v (g x)-v x)^2)).symm
  rw [he,energy,energy,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ => by
    simp only [Function.comp_apply]
    nlinarith [sq_nonneg (v (g (f x)) - 2*v (f x) + v x)]

theorem shift_bound (v : Block n → ℝ) {δ : ℝ} (h : ∀ s, energy v (finiteAct s) ≤ δ)
    (b : Block n) : energy v (fun x => x+b) ≤ 1000*δ := by
  obtain ⟨a,c,he⟩ := make_shift b
  rw [he]
  have hi : Function.Involutive (bus (n:=n)) := finiteAct_inv _
  have ht (x : Twin n) : Function.Involutive (addTwin x) := (twFrame n).invP x
  have hb : energy v bus ≤ δ := h (some none)
  have hn : 0 ≤ energy v bus := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h₁ := energy_comp v (ht a) (bus ∘ addTwin c ∘ bus)
  have h₂ := energy_comp v hi (bus ∘ addTwin c)
  have h₃ := energy_comp v (ht c) bus
  simp only [Function.comp_assoc] at h₁ h₂
  linarith [addTwin_bound v h a,addTwin_bound v h c]

end TruthMines.Martin
