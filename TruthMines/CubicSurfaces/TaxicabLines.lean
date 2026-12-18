import TruthMines.CubicSurfaces.Fermat

/-! # Excluding all lines in the positive nontrivial taxicab problem -/

open Finset MvPolynomial TruthMines.Core.NumberTheory.SurfaceSieve
open scoped Classical
noncomputable section
namespace CubicSurfaces

lemma weighted_line {A B C D a b c d : ℚ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (hAC : A ≠ C) (hAD : A ≠ D)
    (h : ∀ t : ℚ, A*(1+t*a)^3+B*(1+t*b)^3 = C*(1+t*c)^3+D*(1+t*d)^3) :
    a = b ∧ a = c ∧ a = d := by
  refine matching hA hB hC hD hAC hAD ?_ ?_ ?_ ?_
  · simpa using h 0
  · linear_combination (2/9)*(h 1 - h (-1)) - (1/36)*(h 2 - h (-2))
  · linear_combination (1/6)*(h 1 + h (-1) - 2*h 0)
  · linear_combination (1/12)*(h 2 - h (-2) - 2*(h 1 - h (-1)))

/-- A positive, non-diagonal solution. -/
structure Taxicab (x : Point) : Prop where
  pos : ∀ j, 0 < x j
  eq : x 0 ^ 3 + x 1 ^ 3 = x 2 ^ 3 + x 3 ^ 3
  first : x 0 ≠ x 2
  second : x 0 ≠ x 3

variable {x : Point}

theorem Taxicab.off (hx : Taxicab x) : OffLines fermat x := by
  intro v hv
  let a := fun j => v j / (x j : ℚ)
  let A := fun j => (x j : ℚ)^3
  have hp (j) : 0 < (x j : ℚ) := by exact_mod_cast hx.pos j
  have hA (j) : 0 < A j := pow_pos (hp _) _
  have hn (i j) (h : x i ≠ x j) : A i ≠ A j :=
    fun he => h (Int.cast_injective ((show Odd 3 by decide).strictMono_pow.injective he))
  have he (t : ℚ) (j) : A j*(1+t*a j)^3 = ((x j : ℚ)+t*v j)^3 := by
    have hu := (hp j).ne'
    rw [show A j = (x j : ℚ)^3 from rfl,← mul_pow]
    unfold a
    field_simp
  have hh (t : ℚ) :
      A 0*(1+t*a 0)^3+A 1*(1+t*a 1)^3 = A 2*(1+t*a 2)^3+A 3*(1+t*a 3)^3 := by
    simp only [he]
    have hb := hv t
    simp [fermat,value] at hb
    linarith
  obtain ⟨hb,hc,hd⟩ := weighted_line (hA _) (hA _) (hA _) (hA _)
    (hn _ _ hx.first) (hn _ _ hx.second) hh
  refine ⟨a 0,fun j => ?_⟩
  have ha : a 0 = a j := by fin_cases j <;> first | rfl | exact hb | exact hc | exact hd
  rw [ha]
  exact (div_mul_cancel₀ _ (hp j).ne').symm

lemma Taxicab.on_surface (hx : Taxicab x) : eval x fermat = 0 := by
  simp [fermat,hx.eq]

end CubicSurfaces
