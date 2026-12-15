module

public import TruthMines.LacunarySeries.Realization.Independent

/-!
# The entire ideal of the derivatives

Substitute the prescribed polynomial for the output derivative. All
remaining coordinates are algebraically independent, so a relation
reduces to the zero polynomial. The substitution preserves the class
modulo the single graph equation.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries.Realization

open Filter
open scoped Classical Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open TruthMines.Core.NumberTheory
open Arith Transcendence.CurvePeriods

variable {b : ℕ} {c : Finset ι → ℕ} {ν : ℕ → ι}
variable {A : Coding b c ν} {i : ι} {s : Scale}

open MvPolynomial

private theorem graph {J R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (x : J → S) (t : J) (q : MvPolynomial {j // j ≠ t} R)
    (hi : AlgebraicIndependent R (fun j : {j // j ≠ t} => x j.val))
    (he : x t = aeval (fun j : {j // j ≠ t} => x j.val) q) :
    RingHom.ker (aeval x : MvPolynomial J R →ₐ[R] S) =
      Ideal.span {X t - rename Subtype.val q} := by
  let y (j : {j // j ≠ t}) := x j.val
  let f (j : J) := if h : j ≠ t then X (R := R) (⟨j,h⟩ : {j // j ≠ t}) else q
  let I := Ideal.span {X t - rename Subtype.val q}
  have hq : (fun j => aeval y (f j)) = x := by
    funext j
    by_cases h : j = t
    · subst j
      simp [f,y,he]
    · simp [f,h,y]
  have hid : (Ideal.Quotient.mkₐ R I).comp ((rename Subtype.val).comp (bind₁ f)) =
      Ideal.Quotient.mkₐ R I := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [AlgHom.comp_apply,AlgHom.comp_apply,bind₁_X_right]
    by_cases h : j = t
    · subst j
      simp only [f,ne_eq,not_true_eq_false,dite_false,Ideal.Quotient.mkₐ_eq_mk]
      exact (Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_singleton _))).symm
    · rw [show f j = _ from dite_eq_left h, rename_X]
  apply le_antisymm
  · intro p hp
    have hz : bind₁ f p = 0 := (algebraicIndependent_iff.mp hi _) (by
      change aeval y _ = 0
      rw [aeval_bind₁,hq]
      exact RingHom.mem_ker.mp hp)
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change Ideal.Quotient.mkₐ R I p = 0
    rw [← hid,AlgHom.comp_apply,AlgHom.comp_apply,hz,map_zero,map_zero]
  · rw [Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,map_sub,aeval_X,aeval_rename]
    exact sub_eq_zero.mpr he

/-- The prescribed ordinary derivative as a polynomial in the free coordinates. -/
def rhs (b : ℕ) (c : Finset ι → ℕ) : MvPolynomial (Free ι) PeriodComplex :=
  (b : MvPolynomial (Free ι) PeriodComplex) * (form c (fun i => 1 + X (⟨(some i,0),by simp⟩ : Free ι)) -
    form c (fun _ => (1 : MvPolynomial (Free ι) PeriodComplex)))

/-- The single graph equation in all the derivative variables. -/
def equation (b : ℕ) (c : Finset ι → ℕ) : MvPolynomial (Option ι × ℕ) PeriodComplex :=
  X (none,1) - rename Subtype.val (rhs b c)

theorem Coding.kernel (A : Coding b c ν) (hν : Fair ν) :
    RingHom.ker (aeval A.jet : MvPolynomial (Option ι × ℕ) PeriodComplex →ₐ[PeriodComplex] ℂ) =
      Ideal.span {equation b c} := by
  refine graph A.jet (none,1) (rhs b c) (A.independent_derivatives hν) ?_
  rw [A.output_jet,rhs,map_mul,map_natCast,map_sub]
  simp [form,Coding.values,Coding.jet]

end TruthMines.LacunarySeries.Realization
