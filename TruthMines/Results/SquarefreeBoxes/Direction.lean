module

public import TruthMines.Results.SquarefreeBoxes.Projected
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Choosing an integral shear with a constant leading coefficient

The factorial in the interpolation grid allows us to insist that one
coordinate is exactly one and all the others are nonpositive integers.
The inverse shear then sends the positive box into another positive box.
-/

@[expose] public section

open Finset MvPolynomial
noncomputable section
namespace SquarefreeBoxes

variable {α τ : Type}

lemma top_ne {F : MvPolynomial α ℤ} (hF : F ≠ 0) :
    homogeneousComponent F.totalDegree F ≠ 0 := by
  obtain ⟨m,hm,he⟩ := exists_mem_eq_sup F.support (support_nonempty.mpr hF)
    (fun m => m.sum fun _ e => e)
  have he' : m.degree = F.totalDegree := by rw [Finsupp.degree_apply]; exact he.symm
  intro hz
  have hh := coeff_homogeneousComponent F.totalDegree F m
  rw [hz, ite_eq_left he'] at hh
  exact mem_support_iff.mp hm hh.symm

lemma scale_component (F : MvPolynomial α ℤ) (d : ℕ) (u : α → ℤ) (a : ℤ) :
    eval (fun i => a * u i) (homogeneousComponent d F) =
      a ^ d * eval u (homogeneousComponent d F) := by
  rw [homogeneousComponent_apply, map_sum, map_sum, mul_sum]
  apply sum_congr rfl
  intro m hm
  have he := (mem_filter.mp hm).2
  rw [eval_monomial, eval_monomial]
  simp only [Finsupp.prod, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, ← Finsupp.degree_apply, he]
  ring

def direction (v : τ → ℕ) : Option τ → ℤ
  | none => 1
  | some i => -(v i : ℤ)

theorem choose_direction [Fintype τ] {F : MvPolynomial (Option τ) ℤ} (hF : F ≠ 0) :
    ∃ v : τ → ℕ, eval (direction v) (homogeneousComponent F.totalDegree F) ≠ 0 := by
  classical
  by_contra! h
  let G := homogeneousComponent F.totalDegree F
  let d := G.totalDegree + 1
  let a (n : ℕ) := (n : ℤ) + 1
  let b (n : ℕ) := -(d.factorial : ℤ) * n
  let S (i : Option τ) := (range d).image (i.elim a (fun _ => b))
  have ha : Function.Injective a := fun i j he => Nat.cast_injective (add_right_cancel he)
  have hb : Function.Injective b := by
    intro i j he
    exact Nat.cast_injective (mul_left_cancel₀ (neg_ne_zero.mpr
      (Nat.cast_ne_zero.mpr (Nat.factorial_pos d).ne')) he)
  apply top_ne hF
  apply eq_zero_of_eval_zero_at_prod_finset G S
  · intro j
    have hi : Function.Injective (j.elim a (fun _ => b)) := by cases j; exact ha; exact hb
    unfold S
    rw [card_image_of_injective _ hi, card_range]
    exact (degreeOf_le_totalDegree G j).trans_lt (Nat.lt_succ_self _)
  · intro x hx
    obtain ⟨m,hm,hxm⟩ := mem_image.mp (hx none)
    choose n _ hn using fun i => mem_image.mp (hx (some i))
    obtain ⟨r, hr⟩ := Nat.dvd_factorial (Nat.succ_pos m) (mem_range.mp hm)
    let v (i : τ) := r * n i
    have he : x = fun i => a m * direction v i := by
      funext i
      cases i with
      | none => simpa [direction] using hxm.symm
      | some i =>
        rw [← hn]
        change -(d.factorial : ℤ) * n i = a m * -(v i : ℤ)
        simp only [hr, Nat.cast_mul, Nat.cast_succ, a, v]
        ring
    rw [he, scale_component, h v, mul_zero]

end SquarefreeBoxes
