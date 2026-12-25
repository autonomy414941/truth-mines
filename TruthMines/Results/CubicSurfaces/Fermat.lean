module

public import TruthMines.Results.CubicSurfaces.Projective

@[expose] public section

/-! # The cubic surface of sums of two cubes -/

open Finset MvPolynomial TruthMines.Core.NumberTheory.SurfaceSieve
open scoped Classical
noncomputable section
namespace TruthMines.Results.CubicSurfaces

def fermat : Form := X 0 ^ 3 + X 1 ^ 3 - X 2 ^ 3 - X 3 ^ 3

theorem fermat_homogeneous : fermat.IsHomogeneous 3 := by
  have hh (i : Fin 4) : (X i ^ 3 : Form).IsHomogeneous 3 := by
    simpa using (isHomogeneous_X ℤ i).pow 3
  exact (((hh 0).add (hh 1)).sub (hh 2)).sub (hh 3)

theorem fermat_smooth : Smooth fermat := by
  intro u h
  ext j
  have hh := h j
  fin_cases j <;> norm_num [fermat,value,pderiv_pow,pderiv_X] at hh ⊢ <;> grind

/-- Two positive weighted two-point measures agreeing through degree three
have the same support. In the case of unmatched first weight, both concentrate
at a single point. -/
lemma matching {A B C D a b c d : ℚ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (hAC : A ≠ C) (hAD : A ≠ D)
    (h₀ : A+B = C+D) (h₁ : A*a+B*b = C*c+D*d)
    (h₂ : A*a^2+B*b^2 = C*c^2+D*d^2) (h₃ : A*a^3+B*b^3 = C*c^3+D*d^3) :
    a = b ∧ a = c ∧ a = d := by
  have ha : A*(a-b)*(a-c)*(a-d) = 0 := by
    linear_combination h₃ - (b+c+d)*h₂ + (b*c+b*d+c*d)*h₁ - b*c*d*h₀
  have hb : B*(b-a)*(b-c)*(b-d) = 0 := by
    linear_combination h₃ - (a+c+d)*h₂ + (a*c+a*d+c*d)*h₁ - a*c*d*h₀
  have hab : a = b := by
    by_contra hn
    simp [hA.ne',hn,sub_eq_zero] at ha
    simp [hB.ne',Ne.symm hn,sub_eq_zero] at hb
    rcases ha with h|h <;> rcases hb with g|g
    · exact hn (h.trans g.symm)
    · rw [← h,← g] at h₁
      apply hAC
      have hh : (A-C)*(a-b) = 0 := by linear_combination h₁ - b*h₀
      exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hn))
    · rw [← h,← g] at h₁
      apply hAD
      have hh : (A-D)*(a-b) = 0 := by linear_combination h₁ - b*h₀
      exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hn))
    · exact hn (h.trans g.symm)
  subst b
  have hv : C*(a-c)^2+D*(a-d)^2 = 0 := by
    linear_combination -h₂ + 2*a*h₁ - a^2*h₀
  have hcp : C*(a-c)^2 = 0 := le_antisymm (by linarith [show 0 ≤ D*(a-d)^2 by positivity])
    (by positivity)
  have hdp : D*(a-d)^2 = 0 := by linarith
  simp [hC.ne',hD.ne',sub_eq_zero] at hcp hdp
  exact ⟨rfl,hcp,hdp⟩

end TruthMines.Results.CubicSurfaces
