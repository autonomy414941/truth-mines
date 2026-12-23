module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Laurent interpolation on coordinate lines
-/

@[expose] public section

open Polynomial Set
open scoped BigOperators Polynomial

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.CasselmanAlgebra

variable {ι : Type*} [DecidableEq ι]

/-- A function admits a polynomial on each coordinate line after clearing
the pole at the removed coordinate hyperplane. -/
def HasLaurentLines (f : (ι → ℂ) → ℂ) : Prop :=
  ∀ a i, ∃ m : ℕ, ∃ p : ℂ[X], ∀ t : ℂ, t ≠ 0 →
    p.eval t = t^m * f (Function.update a i t)

theorem lines_const (c : ℂ) : HasLaurentLines (fun _ : ι → ℂ => c) :=
  fun _ _ => ⟨0,C c,fun _ _ => by simp⟩

theorem lines_coord (i : ι) (e : ℤ) : HasLaurentLines (fun a : ι → ℂ => (a i)^e) := by
  intro a j
  by_cases h : i=j
  · subst j
    refine ⟨(-e).toNat,X^e.toNat,fun t ht => ?_⟩
    have he : ((-e).toNat : ℤ) + e = (e.toNat : ℤ) := by omega
    simp only [eval_pow,eval_X,Function.update_self]
    rw [← zpow_natCast,← zpow_natCast,← zpow_add₀ ht,he]
  · exact ⟨0,C ((a i)^e),fun t _ => by simp [Function.update_of_ne h]⟩

theorem lines_add {f g : (ι → ℂ) → ℂ} (hf : HasLaurentLines f) (hg : HasLaurentLines g) :
    HasLaurentLines (fun a => f a + g a) := by
  intro a i
  obtain ⟨m,p,hp⟩ := hf a i
  obtain ⟨n,q,hq⟩ := hg a i
  refine ⟨m+n,X^n*p+X^m*q,fun t ht => ?_⟩
  simp only [eval_add,eval_mul,eval_pow,eval_X,hp t ht,hq t ht,pow_add]
  ring

theorem lines_mul {f g : (ι → ℂ) → ℂ} (hf : HasLaurentLines f) (hg : HasLaurentLines g) :
    HasLaurentLines (fun a => f a * g a) := by
  intro a i
  obtain ⟨m,p,hp⟩ := hf a i
  obtain ⟨n,q,hq⟩ := hg a i
  refine ⟨m+n,p*q,fun t ht => ?_⟩
  simp only [eval_mul,hp t ht,hq t ht,pow_add]
  ring

theorem lines_sub {f g : (ι → ℂ) → ℂ} (hf : HasLaurentLines f) (hg : HasLaurentLines g) :
    HasLaurentLines (fun a => f a - g a) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using lines_add hf (lines_mul (lines_const (-1)) hg)

theorem lines_sum {T : Type*} (S : Finset T) (f : T → (ι → ℂ) → ℂ)
    (h : ∀ d ∈ S, HasLaurentLines (f d)) : HasLaurentLines (fun a => ∑ d ∈ S, f d a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (lines_const (ι := ι) 0)
  | @insert d S hd ih =>
    simp only [Finset.sum_insert hd]
    exact lines_add (h d (Finset.mem_insert_self d S))
      (ih fun e he => h e (Finset.mem_insert_of_mem he))

theorem lines_prod {T : Type*} (S : Finset T) (f : T → (ι → ℂ) → ℂ)
    (h : ∀ d ∈ S, HasLaurentLines (f d)) : HasLaurentLines (fun a => ∏ d ∈ S, f d a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (lines_const (ι := ι) 1)
  | @insert d S hd ih =>
    simp only [Finset.prod_insert hd]
    exact lines_mul (h d (Finset.mem_insert_self d S))
      (ih fun e he => h e (Finset.mem_insert_of_mem he))

theorem lines_perm {f : (ι → ℂ) → ℂ} (hf : HasLaurentLines f) (w : Equiv.Perm ι) :
    HasLaurentLines (fun a => f (a ∘ w)) := by
  intro a i
  obtain ⟨m,p,hp⟩ := hf (a ∘ w) (w.symm i)
  refine ⟨m,p,fun t ht => ?_⟩
  rw [hp t ht]
  congr 2
  funext k
  change Function.update (a ∘ w) (w.symm i) t k = Function.update a i t (w k)
  by_cases h : k = w.symm i
  · subst k
    simp
  · rw [Function.update_of_ne h,Function.update_of_ne (fun e => h (w.eq_symm_apply.mpr e))]
    rfl

/-- Vanishing determines a Laurent line from any infinite set of parameters
that avoid its possible pole. -/
theorem lines_zero_at {f : (ι → ℂ) → ℂ} (hf : HasLaurentLines f)
    (a : ι → ℂ) (i : ι) {s : Set ℂ} (hs : s.Infinite)
    (hzero : ∀ t ∈ s, t ≠ 0 ∧ f (Function.update a i t) = 0)
    {t : ℂ} (ht : t ≠ 0) : f (Function.update a i t) = 0 := by
  obtain ⟨m,p,hp⟩ := hf a i
  have hz : p = 0 := p.eq_zero_of_infinite_isRoot (hs.mono fun x hx => by
    have h := hzero x hx
    change p.eval x = 0
    rw [hp x h.1,h.2,mul_zero])
  have he := hp t ht
  rw [hz,eval_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero m ht)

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
      have ht := lines_zero_at hf a i infinite_unit_circle (by
        intro t ht
        change ‖t‖ = 1 at ht
        have hne : t ≠ 0 := fun he => by simp [he] at ht
        refine ⟨hne,ih (Function.update a i t) ?_ ?_⟩
        · intro j
          by_cases hji : j=i
          · subst j; simpa using hne
          · simpa only [Function.update_of_ne hji] using ha j
        · intro j hj
          by_cases he : j=i
          · subst j; simpa using ht
          · rw [Function.update_of_ne he]
            exact hS j (by simp [he,hj])) (ha i)
      simpa only [Function.update_eq_self] using ht
  exact aux Finset.univ a ha (by simp)

end CasselmanAlgebra
