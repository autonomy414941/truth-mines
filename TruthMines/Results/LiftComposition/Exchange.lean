module

public import TruthMines.Results.LiftComposition.Statement.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The symmetric projector of an involution and its matrix elements. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.LiftComposition

open Finset TruthMines.Core TruthMines.Core.InformationTheory
open scoped Classical InnerProductSpace

namespace Grid
open scoped ComplexOrder

variable {X : Type} [Fintype X] [DecidableEq X]

def check (f : X → X) : Matrix X X ℂ :=
  Matrix.of fun x y => ((if x = y then 1 else 0) + (if f x = y then 1 else 0)) / 2

private theorem action (f : X → X) (x : X) (v : X → ℂ) :
    ∑ y, check f x y * v y = (v x + v (f x)) / 2 := by
  simp only [check,Matrix.of_apply,div_mul_eq_mul_div,add_mul,← sum_div,sum_add_distrib]
  simp [ite_mul]

theorem effect (f : X → X) (hf : Function.Involutive f) :
    (check f).PosSemidef ∧ (1 - check f).PosSemidef := by
  let M := check f
  have h : M.conjTranspose = M := by
    ext i j
    have he : f j = i ↔ f i = j := ⟨fun e => e ▸ hf j,fun e => e ▸ hf i⟩
    simp [M,check,Matrix.conjTranspose_apply,star_div₀,he,eq_comm (a := j) (b := i)]
  have hs : M * M = M := by
    ext i j
    change (∑ y, check f i y * M y j) = _
    rw [action f i (fun y => M y j)]
    simp only [M,check, Matrix.of_apply,hf i]
    ring
  constructor
  · have he := Matrix.posSemidef_conjTranspose_mul_self M
    rw [h,hs] at he
    exact he
  have he := Matrix.posSemidef_conjTranspose_mul_self (1-M)
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one,h,sub_mul,one_mul,
    mul_sub,mul_one,hs,sub_self,sub_zero] at he
  exact he

theorem expectation (f : X → X) (hf : Function.Involutive f) (w : X → ℂ) :
    (∑ x, ∑ y, star (w x) * check f x y * w y).re =
      (∑ x, ‖w x + w (f x)‖^2) / 4 := by
  let g (x) := star (w x) * ((w x + w (f x))/2)
  have h (x) : (∑ y, star (w x) * check f x y * w y) = g x := by
    rw [← show (∑ y, star (w x) * (check f x y * w y)) =
      ∑ y, star (w x) * check f x y * w y from by simp [mul_assoc]]
    rw [← mul_sum,action]
  have he (x) : g x + g (f x) = ↑(‖w x + w (f x)‖^2) / 2 := by
    rw [Complex.ofReal_pow,← Complex.conj_mul']
    simp only [g,hf x,Complex.star_def,map_add]
    ring
  simp_rw [h]
  have ht := sum_congr (s₁ := univ) rfl fun x _ => he x
  rw [sum_add_distrib, show (∑ x, g (f x)) = ∑ x, g x from
    Equiv.sum_comp (Function.Involutive.toPerm _ hf) g,
    ← sum_div,← Complex.ofReal_sum] at ht
  have hr := congrArg Complex.re ht
  simp only [Complex.add_re,Complex.div_ofNat_re,Complex.ofReal_re] at hr
  linarith

variable {R : Type} {m k : ℕ}

private theorem match_word (p : Fin k → Site R × Fin m)
    (x y : Layout R (Bits m)) :
    (∀ z ∉ Set.range p, Function.uncurry x z = Function.uncurry y z) ∧
    Function.uncurry x ∘ p = Function.uncurry y ∘ p ↔ x = y := by
  constructor
  · rintro ⟨h,he⟩
    funext i j
    by_cases hs : (i,j) ∈ Set.range p
    · obtain ⟨t,ht⟩ := hs
      have hx := congrFun he t
      simpa only [Function.comp_apply,ht,Function.uncurry_apply_pair] using hx
    exact h (i,j) hs
  rintro rfl
  exact ⟨fun _ _ => rfl,rfl⟩

theorem on_wires [Fintype R] (p : Fin k → Site R × Fin m)
    (f : Bits k → Bits k) (g : Layout R (Bits m) → Layout R (Bits m))
    (x y : Layout R (Bits m))
    (hout : ∀ z ∉ Set.range p, Function.uncurry (g x) z = Function.uncurry x z)
    (hin : Function.uncurry (g x) ∘ p = f (Function.uncurry x ∘ p)) :
    (if ∀ z ∉ Set.range p, Function.uncurry x z = Function.uncurry y z then
      check f (Function.uncurry x ∘ p) (Function.uncurry y ∘ p) else 0) =
      check g x y := by
  have hout' : (∀ z ∉ Set.range p, Function.uncurry (g x) z = Function.uncurry y z) ↔
      (∀ z ∉ Set.range p, Function.uncurry x z = Function.uncurry y z) := by
    exact forall_congr' fun z => forall_congr' fun hz => by rw [hout z hz]
  have hm := match_word p (g x) y
  rw [hout',hin] at hm
  have he := match_word p x y
  by_cases hs : ∀ z ∉ Set.range p, Function.uncurry x z = Function.uncurry y z
  · rw [and_iff_right hs] at he hm
    rw [ite_eq_left hs]
    simp only [check,Matrix.of_apply,he,hm]
  have hh : x ≠ y := fun h => hs (he.mpr h).1
  have hg : g x ≠ y := fun h => hs (hm.mpr h).1
  rw [ite_eq_right hs]
  simp [check,hh,hg]

end Grid

end TruthMines.Results.LiftComposition
