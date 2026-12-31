module

public import TruthMines.Results.LexicographicSpectrum.Contexts
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# A different Fourier basis at every base letter

The phase of a clone is a distinct (18d)-th root of unity. Clones at
one letter have the same d-th power, so they give an orthogonal basis.
Across letters, any d Fourier rows are still independent by Vandermonde.
-/

@[expose] public noncomputable section

open scoped Classical
open TruthMines.Core.Combinatorics.GraphSpectrum
namespace TruthMines.Results.LexicographicSpectrum

open Finset

abbrev Letter (d : ℕ) := Fin 18 × Fin d
abbrev Axis (d : ℕ) := Fin 4 × Fin d

def blown (d : ℕ) : Graph := lex base (.clique d)

variable {d : ℕ}

def root (d : ℕ) := Complex.exp (2 * Real.pi * Complex.I / (↑(18 * d : ℕ) : ℂ))

def phase (x : Letter d) : ℂ := root d ^ (x.1.val + 18 * x.2.val)

def vector (x : Letter d) (i : Axis d) : ℂ :=
  ray x.1 i.1 * phase x ^ i.2.val

theorem primitive (h : d ≠ 0) : IsPrimitiveRoot (root d) (18 * d) :=
  Complex.isPrimitiveRoot_exp _ (by positivity)

theorem phase_injective : Function.Injective (phase (d := d)) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  have e : i.val + 18 * a.val = j.val + 18 * b.val :=
    (primitive (d := d) (by have := a.isLt; omega)).pow_inj (by omega) (by omega) h
  exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))

theorem phase_power (x : Letter d) :
    phase x ^ d = (root d ^ x.1.val) ^ d := by
  have r := (primitive (d := d) (by have := x.2.isLt; omega)).pow_eq_one
  unfold phase
  rw [pow_add, mul_pow, ← pow_mul _ (18 * _), mul_right_comm 18 x.2.val d,
    pow_mul, r, one_pow, mul_one]

theorem phase_unit (x : Letter d) : star (phase x) * phase x = 1 := by
  have h : d ≠ 0 := by have := x.2.isLt; omega
  have n := Complex.norm_eq_one_of_pow_eq_one (primitive h).pow_eq_one (by positivity)
  rw [← starRingEnd_apply, Complex.conj_mul']
  simp [phase, norm_pow, n]

theorem clone_orth (x y : Letter d) (e : x.1 = y.1) (ne : x.2 ≠ y.2) :
    ∑ j : Fin d, (star (phase x) * phase y) ^ j.val = 0 := by
  have pow : (star (phase x) * phase y) ^ d = 1 := by
    have same : phase y ^ d = phase x ^ d := by rw [phase_power, phase_power, e]
    rw [mul_pow, same, ← mul_pow, phase_unit, one_pow]
  have sep : star (phase x) * phase y ≠ 1 := by
    intro h
    have nz : star (phase x) ≠ 0 := left_ne_zero_of_mul_eq_one (phase_unit x)
    exact ne (congrArg Prod.snd
      (phase_injective (mul_left_cancel₀ nz ((phase_unit x).trans h.symm))))
  rw [Fin.sum_univ_eq_sum_range (fun j => (star (phase x) * phase y) ^ j)]
  apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr sep)
  rw [geom_sum_mul, pow, sub_self]

theorem vector_orth (x y : Letter d) (h : (blown d).D.Adj x y) :
    star (vector x) ⬝ᵥ vector y = 0 := by
  have fac : star (vector x) ⬝ᵥ vector y =
      (∑ i, (ray x.1 i : ℂ) * ray y.1 i) *
        ∑ j : Fin d, (star (phase x) * phase y) ^ j.val := by
    unfold dotProduct
    rw [Fintype.sum_prod_type, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [Pi.star_apply, vector, star_mul, star_pow, star_intCast, mul_pow]
    ring
  rw [fac]
  rcases h with adj | ⟨eq, ne⟩
  · exact mul_eq_zero_of_left (by exact_mod_cast ray_dot adj) _
  · rw [clone_orth x y eq ne, mul_zero]

theorem vector_independent (s : Finset (Letter d)) (h : #s ≤ d) :
    LinearIndependent ℂ (fun a : ↥s => vector a.val) := by
  let e : Fin (#s) ≃ ↥s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  have hinj : Function.Injective (fun i => phase (e i).val) :=
    phase_injective.comp (Subtype.val_injective.comp e.injective)
  refine Fintype.linearIndependent_iff.mpr ?_
  intro c hc a
  obtain ⟨t, ht⟩ := ray_ne a.val.1
  let z := fun j => c j * (ray (j : ↥s).val.1 t : ℂ)
  have he : (fun i => z (e i)) = 0 := by
    refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hinj ?_
    intro i
    have eq := congrFun hc (t, Fin.castLE h i)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vector, Pi.zero_apply] at eq
    rw [← e.sum_comp] at eq
    simpa only [z, Fin.val_castLE, mul_assoc] using eq
  have hz : z a = 0 := by simpa using congrFun he (e.symm a)
  exact (mul_eq_zero.mp hz).resolve_right (by exact_mod_cast ht)

end TruthMines.Results.LexicographicSpectrum
