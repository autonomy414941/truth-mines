module

public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth.Parameters
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Laurent Lines -/

@[expose] public section

open Set
open TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth (RationalOn)
open scoped BigOperators

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.CasselmanAlgebra

variable {ι : Type*} [DecidableEq ι]

/-- The common pointwise rationality API on every punctured coordinate line. -/
abbrev HasLaurentLines (f : (ι → ℂ) → ℂ) : Prop :=
  ∀ a i, RationalOn {t : ℂ | t ≠ 0} (fun t => f (Function.update a i t))

theorem lines_coord (i : ι) (e : ℤ) : HasLaurentLines (fun a : ι → ℂ => (a i)^e) := by
  intro a j
  by_cases h : i = j
  · subst j
    exact ((RationalOn.id (D := {t : ℂ | t ≠ 0})).zpow (fun _ ht => ht) e).congr
      (fun t _ => by simp)
  · exact (RationalOn.const ((a i)^e)).congr (fun t _ => by simp [Function.update_of_ne h])

theorem lines_perm {f : (ι → ℂ) → ℂ} (hf : HasLaurentLines f) (w : Equiv.Perm ι) :
    HasLaurentLines (fun a => f (a ∘ w)) := by
  intro a i
  refine (hf (a ∘ w) (w.symm i)).congr fun t _ => ?_
  congr 1
  funext k
  change Function.update (a ∘ w) (w.symm i) t k = Function.update a i t (w k)
  by_cases h : k = w.symm i
  · subst k
    simp
  · rw [Function.update_of_ne h, Function.update_of_ne (fun e => h (w.eq_symm_apply.mpr e))]
    rfl

theorem infinite_unit_circle : {t : ℂ | ‖t‖ = 1}.Infinite := by
  let I : Set ℝ := Icc 0 1
  let e (x : ℝ) : ℂ := ↑(Circle.exp x)
  have he : InjOn e I := fun x hx y hy h => by
    apply Circle.exp_injOn_Icc (a := 0) (b := 1) (by linarith [Real.one_le_pi_div_two]) hx hy
    exact Subtype.ext h
  have hinf : I.Infinite := Set.Icc_infinite (by norm_num : (0 : ℝ) < 1)
  exact (hinf.image he).mono (by rintro _ ⟨t,_,rfl⟩; exact (Circle.exp t).norm_coe)

theorem eq_zero_of_unit_circle [Fintype ι] {f : (ι → ℂ) → ℂ} (hf : HasLaurentLines f)
    (h : ∀ a : ι → ℂ, (∀ i, ‖a i‖ = 1) → f a = 0) (a : ι → ℂ)
    (ha : ∀ i, a i ≠ 0) : f a = 0 := by
  classical
  have aux (S : Finset ι) : ∀ a : ι → ℂ, (∀ i, a i ≠ 0) →
      (∀ i ∉ S, ‖a i‖ = 1) → f a = 0 := by
    induction S using Finset.induction_on with
    | empty => exact fun a _ hS => h a (fun i => hS i (Finset.notMem_empty i))
    | @insert i S hi ih =>
      intro a ha hS
      have ht := (hf a i).unique_from (RationalOn.const 0) infinite_unit_circle
        (by
          intro t ht he
          change ‖t‖ = 1 at ht
          simp [he] at ht) (by
        intro t ht
        change ‖t‖ = 1 at ht
        have hne : t ≠ 0 := fun he => by simp [he] at ht
        refine ih (Function.update a i t) ?_ ?_
        · intro j
          by_cases hji : j=i
          · subst j; simpa using hne
          · simpa only [Function.update_of_ne hji] using ha j
        · intro j hj
          by_cases he : j=i
          · subst j; simpa using ht
          · rw [Function.update_of_ne he]
            exact hS j (by simp [he,hj])) (a i) (ha i)
      simpa only [Function.update_eq_self] using ht
  exact aux Finset.univ a ha (by simp)

end CasselmanAlgebra
