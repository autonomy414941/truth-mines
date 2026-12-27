module

public import TruthMines.Results.RingSpinMoments.Minors
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination

/-! No rational function solves the radial equation of a balanced ring. -/
@[expose] public noncomputable section
open Polynomial
namespace TruthMines.Results.RingSpinMoments


lemma Solves.cancel {g b p q t : ℂ[X]} (ht : t ≠ 0) (h : Solves g b (t*p) (t*q)) :
    Solves g b p q := by
  unfold Solves radial at *
  simp only [derivative_mul] at h
  apply mul_left_cancel₀ (pow_ne_zero 2 ht)
  linear_combination h

namespace RingData

variable (r : RingData)

lemma degree_rhs (d : ℂ) :
    (-4*r.P - C d*r.poleImage).natDegree ≤ 4 := by
  unfold P diagonal poleImage repeated
  dsimp only
  compute_degree!

lemma no_reduced {p q : ℂ[X]} (hq : q ≠ 0) (hc : IsCoprime p q)
    (h : Solves r.G (-4*r.P) p q) : False := by
  rcases r.denominator h hq hc with ⟨k,hk,rfl⟩ | ⟨he,hz,k,hk,rfl⟩
  · have hp := h.polynomial hk
    have hd := r.degree_rhs 0
    rw [map_zero, zero_mul, sub_zero, ← hp] at hd
    obtain ⟨a,b,c,habc⟩ := r.quadratic_of_degree hd
    rw [habc] at hp
    apply r.exclude (a := a) (b := b) (c := c)
    exact r.equations (by simpa using hp)
  · have hs := h.normalize hk
    obtain ⟨w,d,hw⟩ := r.split (C k⁻¹ * p) hz
    rw [hw] at hs
    have hp := r.principal_part he hs
    have hd := r.degree_rhs d
    rw [← eq_sub_of_add_eq hp] at hd
    obtain ⟨a,b,c,habc⟩ := r.quadratic_of_degree hd
    rw [habc] at hp
    exact r.exclude_pole (r.equations hp) he hz

theorem no_rational {p q : ℂ[X]} (hq : q ≠ 0) (h : Solves r.G (-4*r.P) p q) : False := by
  let g := GCDMonoid.gcd p q
  have hg : g ≠ 0 := gcd_ne_zero_of_right hq
  apply r.no_reduced (right_div_gcd_ne_zero hq) (isCoprime_div_gcd_div_gcd (p := p) hq)
  apply Solves.cancel hg
  rw [EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left p q),
      EuclideanDomain.mul_div_cancel' hg (gcd_dvd_right p q)]
  exact h

end RingData

end TruthMines.Results.RingSpinMoments
