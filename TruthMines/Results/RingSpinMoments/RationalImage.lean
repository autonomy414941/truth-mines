module

public import TruthMines.Results.RingSpinMoments.Nonrational
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.LinearCombination

/-! A varying argument of the quartic cannot turn a rational radial response into a solution. -/
@[expose] public noncomputable section
open Polynomial
namespace TruthMines.Results.RingSpinMoments


variable {S : Type*} [CommRing S] [IsDomain S] [Algebra ℂ S] (δ : Derivation ℂ S S)
  {u d : S}

lemma polynomial_detection (hu : δ u ≠ 0) (p : ℂ[X]) (h : aeval u p = 0) : p = 0 := by
  by_cases hd : p.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hd] at h ⊢
    simpa using h
  have h' := congrArg δ h
  rw [δ.map_aeval, smul_eq_mul, map_zero] at h'
  have hi := (mul_eq_zero.mp h').resolve_right hu
  have hn := natDegree_derivative_lt hd
  exact (derivative_ne_zero.mpr hd (polynomial_detection hu p.derivative hi)).elim
termination_by p.natDegree

lemma evaluate_ode (hu : δ u ≠ 0)
    {g b p q : ℂ[X]}
    (h : 2 * aeval u g * δ d - aeval u (derivative g) * δ u * d = aeval u b * δ u)
    (hp : aeval u p = d * aeval u q) :
    Solves g b p q := by
  have hd := congrArg δ hp
  simp only [δ.map_aeval, Derivation.leibniz, smul_eq_mul] at hd
  unfold Solves radial
  rw [← sub_eq_zero]
  apply polynomial_detection δ hu
  simp only [map_sub,map_mul,map_add,map_ofNat,map_pow]
  apply mul_right_cancel₀ hu
  linear_combination (aeval u q)^2*h + 2*(aeval u g)*(aeval u q)*hd -
    (aeval u (derivative g)*aeval u q + 2 * aeval u g * aeval u (derivative q))*δ u*hp

lemma RingData.obstruct (r : RingData) (hu : δ u ≠ 0)
    (hg : 2 * aeval u r.G * δ d - aeval u (derivative r.G) * δ u * d =
      -4 * aeval u r.P * δ u) {p q : ℂ[X]} (hq : q ≠ 0)
    (hp : aeval u p = d * aeval u q) : False := by
  apply r.no_rational (p := p) hq
  exact evaluate_ode δ hu (by simpa only [map_mul,map_neg,map_ofNat] using hg) hp

end TruthMines.Results.RingSpinMoments
