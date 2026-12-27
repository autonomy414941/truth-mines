module

public import TruthMines.Results.RingSpinMoments.Statement.Radial
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The polynomial part at infinity is at most quadratic. -/
@[expose] public noncomputable section
open Polynomial
namespace TruthMines.Results.RingSpinMoments


lemma radial_top (g p : ℂ[X]) (d j : ℕ)
    (hd : g.natDegree = d+1) (hj : p.natDegree = j+1) :
    (radial g p).coeff (d+1+j) =
      (2*((j:ℂ)+1)-(d+1))*g.leadingCoeff*p.leadingCoeff := by
  have h₁ : (derivative g).natDegree ≤ d := by
    simp [hd]
  have h₂ : (derivative p).natDegree ≤ j := by
    simp [hj]
  have e : 2 * g * derivative p = C 2 * (g * derivative p) := by
    rw [map_ofNat]; ring
  rw [radial, coeff_sub, e, coeff_C_mul, coeff_mul_add_eq_of_natDegree_le hd.le h₂,
    show d+1+j = d+(j+1) by omega,
    coeff_mul_add_eq_of_natDegree_le h₁ hj.le, coeff_derivative, coeff_derivative,
    leadingCoeff, leadingCoeff, hd, hj]
  ring

lemma degree_bound {g p : ℂ[X]} (h₁ : 3 ≤ g.natDegree) (h₂ : g.natDegree ≤ 4)
    (h₃ : (radial g p).natDegree ≤ 4) : p.natDegree ≤ 2 := by
  by_contra! hp
  obtain ⟨d,hd⟩ : ∃ d, g.natDegree = d+1 := ⟨g.natDegree-1, by omega⟩
  obtain ⟨j,hj⟩ : ∃ j, p.natDegree = j+1 := ⟨p.natDegree-1, by omega⟩
  have hg : g ≠ 0 := by intro e; simp [e] at h₁
  have hn : p ≠ 0 := by intro e; simp [e] at hp
  have hz := coeff_eq_zero_of_natDegree_lt (p := radial g p)
    (show (radial g p).natDegree < d+1+j by omega)
  rw [radial_top g p d j hd hj] at hz
  have hne : (2:ℂ)*((j:ℂ)+1) ≠ (d:ℂ)+1 := by
    exact_mod_cast (show 2*(j+1) ≠ d+1 by omega)
  exact (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hne) (leadingCoeff_ne_zero.mpr hg))
    (leadingCoeff_ne_zero.mpr hn)) hz

def quadratic (a b c : ℂ) : ℂ[X] := C a + C b*X + C c*X^2

namespace RingData

variable (r : RingData)

lemma degree_G : 3 ≤ r.G.natDegree ∧ r.G.natDegree ≤ 4 := by
  unfold G
  by_cases h : r.nu = 0
  · rw [h]
    simp only [Complex.ofReal_zero, map_zero, zero_mul, add_zero]
    have he : ((1-X^2)*(1+C (r.l:ℂ)*X)).natDegree = 3 := by
      compute_degree!
      all_goals simp [r.l_pos.ne']
    omega
  · have he : ((1-X^2)*(1+C (r.l:ℂ)*X+C (r.nu:ℂ)*X^2)).natDegree = 4 := by
      compute_degree!
    omega

lemma degree_P : r.P.natDegree ≤ 4 := by
  unfold P diagonal
  dsimp only
  compute_degree!

lemma quadratic_of_degree {p : ℂ[X]} (h : (radial r.G p).natDegree ≤ 4) :
    ∃ a b c, p = quadratic a b c := by
  have hp := degree_bound r.degree_G.1 r.degree_G.2 h
  refine ⟨p.coeff 0,p.coeff 1,p.coeff 2,?_⟩
  simpa [quadratic, Finset.sum_range_succ] using
    p.as_sum_range_C_mul_X_pow' (n := 3) (by omega)

end RingData

end TruthMines.Results.RingSpinMoments
