module

public import TruthMines.Results.VacuumLens.Fractions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The matrix expansion at the two ends
-/

public section

namespace TruthMines.Results.VacuumLens

open Finset


open Filter Topology Polynomial
open scoped Matrix

namespace Clears
variable {s : Finset ℝ} {h : ℝ} {f g : ℝ → ℝ}

noncomputable def mult (h : ℝ) := if h = 0 then (X : Polynomial ℝ) else 1

theorem mult_eval (h x : ℝ) : (mult h).eval x = if h = 0 then x else 1 := by
  unfold mult
  split <;> simp

theorem polynomial (s : Finset ℝ) (h : ℝ) (p : Polynomial ℝ) :
    Clears s h (fun x => p.eval x) := by
  exact ⟨mult h*divisor s*p, fun x _ => by simp only [eval_mul,mult_eval,eval_divisor]⟩

theorem linear (s : Finset ℝ) (h a b : ℝ) : Clears s h (fun x => a*x+b) := by
  have he : (fun x : ℝ => a*x+b) = (fun x => (C a*X+C b).eval x) := by
    funext x
    rw [eval_add,eval_mul,eval_C,eval_X,eval_C]
  rw [he]
  exact polynomial s h _

theorem part (s : Finset ℝ) (h offset : ℝ) (i j : Fin 3) :
    Clears s h (fun x => affine offset x i j) := by
  have hc (c : ℝ) : Clears s h (fun _ => c) := by
    simpa using polynomial s h (C c)
  have hv : Clears s h (fun x => offset-x) := by
    have he : (fun x : ℝ => offset-x) = (fun x => (C offset-X).eval x) := by
      funext x
      rw [eval_sub,eval_C,eval_X]
    rw [he]
    exact polynomial s h _
  fin_cases i <;> fin_cases j <;> first | exact hc 0 | exact hc 1 | exact hv

theorem add (a : Clears s h f) (b : Clears s h g) : Clears s h (fun x => f x+g x) := by
  obtain ⟨p,hp⟩ := a
  obtain ⟨q,hq⟩ := b
  exact ⟨p+q,fun x hx => by rw [eval_add,mul_add,hp x hx,hq x hx]⟩

theorem sub (a : Clears s h f) (b : Clears s h g) : Clears s h (fun x => f x-g x) := by
  obtain ⟨p,hp⟩ := a
  obtain ⟨q,hq⟩ := b
  exact ⟨p-q,fun x hx => by rw [eval_sub,mul_sub,hp x hx,hq x hx]⟩

end Clears

theorem punctured_ne (a b : ℝ) : ∀ᶠ x in 𝓝[≠] a, x ≠ b := by
  by_cases he : a=b
  · subst b; exact self_mem_nhdsWithin
  exact (eventually_ne_nhds he).filter_mono nhdsWithin_le_nhds

theorem avoid_near (s : Finset ℝ) (a : ℝ) : ∀ᶠ x in 𝓝[≠] a, x ∉ s :=
  Clears.avoid s _ (punctured_ne a)

theorem Side.off {A B : Side} {h x : ℝ} :
    x ∉ A.poles h B ↔ x ∉ A.sites ∧ h-x ∉ B.sites := by
  simp only [poles,mem_union,mem_image,not_or]
  refine and_congr_right fun _ => not_congr ⟨?_,?_⟩
  · rintro ⟨y,hy,he⟩
    rwa [← he,sub_sub_cancel]
  · exact fun hy => ⟨_,hy,sub_sub_cancel _ _⟩

theorem Side.flip {A B : Side} {h x : ℝ} :
    h-x ∈ B.poles h A ↔ x ∈ A.poles h B := by
  apply not_iff_not.mp
  rw [off,off,sub_sub_cancel,and_comm]

theorem Side.near {A B : Side} {h i : ℝ} (hi : i ∈ A.sites) :
    i ∈ A.poles h B := mem_union_left _ hi

theorem Side.far {A B : Side} {h i : ℝ} (hi : i ∈ B.sites) :
    h-i ∈ A.poles h B := Side.flip.mpr (Side.near hi)

theorem Side.zero {A B : Side} {h : ℝ} (hi : h ∈ B.sites) :
    0 ∈ A.poles h B := by simpa using! (Side.far (A := A) (h := h) hi)

/-- Entrywise polynomial division makes no rank or sign assumption
on the singular coefficients. -/
structure Expansion (s : Finset ℝ) (h b : ℝ) (F : ℝ → Mat) where
  R : ℝ → Mat
  D : Mat
  extra : h ≠ 0 → D = 0
  value : ∀ x ∉ s, ∀ i j, F x i j =
    affine b x i j + (∑ a ∈ s, R a i j/(x-a)) + D i j/x^2

theorem EndData.expand {A B : Side} {h u v : ℝ} {F G : ℝ → Mat}
    {α : ℝ} (p : EndData A h B F G u v α) (hz : h ∈ B.sites) :
    Nonempty (Expansion (A.poles h B) h A.offset F) := by
  have ht (i j : Fin 3) :=
    ((p.rational i j).sub (Clears.part _ _ _ i j)).fractions
      (Side.zero hz) (p.infinity i j)
  choose r c hc he using ht
  refine ⟨⟨(fun a => Matrix.of fun i j => r i j a), Matrix.of c,?_,?_⟩⟩
  · intro hh
    ext i j
    exact hc i j hh
  · intro x hx i j
    have hs := he i j x hx
    simp only [Matrix.of_apply]
    linarith only [hs]

end TruthMines.Results.VacuumLens
