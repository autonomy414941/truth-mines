module

public import TruthMines.LacunarySeries.Realization.Reading
public import TruthMines.LacunarySeries.Derivatives

/-!
# All coordinates except the prescribed derivative are free

A nonconstant least relation must have a nonvanishing partial derivative.
The bivariate coefficient test rules this out on a suitably chosen row.
To pass from Euler derivatives to ordinary derivatives, include all
lower orders in a finite block and recover the missing first derivative
of the output using the identity.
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

open MvPolynomial Set

/-- All input derivatives and all output derivatives except the first. -/
abbrev Free (ι : Type) := {j : Option ι × ℕ // j ≠ (none,1)}

namespace Coding

variable (A : Coding b c ν)

theorem independent_finite {J : Type} [Fintype J] (hν : Fair ν)
    (τ : J → Option ι × ℕ) (hinj : Function.Injective τ) (hτ : ∀ t, τ t ≠ (none,1)) :
    AlgebraicIndependent PeriodComplex (A.euler ∘ τ) := by
  by_contra hn
  obtain ⟨p,hp⟩ := exists_least_relation hn
  obtain ⟨j,hj⟩ := hp.restrict.1
  obtain ⟨m,hm,hjm⟩ := (mem_vars_iff_mem_support j).mp hj
  obtain ⟨l,hl,_⟩ := partial_witness hm hjm
  let i := (τ j).1.getD (ν 0)
  obtain ⟨s,hs⟩ := sample_exists A hν i
  have hi : factor i (slope c i A.values) (τ j) ≠ 0 := by
    have hh := hs.slope_ne
    unfold i at *
    rcases he : τ j with ⟨_ | t,d⟩ <;> simp [he,factor] at hh ⊢
    exact hh
  have he := read_term hinj hτ _ (hs.moment_relation τ hp) j hi
  exact (support_nonempty.mp ⟨l,hl⟩) (hp.least _ he
    ((partial_degree_le p j).trans_lt (Nat.sub_lt hp.pos zero_lt_one)))

theorem independent_moments (hν : Fair ν) :
    AlgebraicIndependent PeriodComplex (fun j : Free ι => A.euler j.val) := by
  refine algebraicIndependent_of_finite_type fun T hT => ?_
  let := hT.fintype
  exact A.independent_finite hν (fun j : T => j.val.val)
    (Subtype.val_injective.comp Subtype.val_injective) (fun j => j.val.property)

/-- Ordinary derivatives of our analytic functions at the common point. -/
def jet (j : Option ι × ℕ) := iteratedDeriv j.2 (A.F j.1) (rat (point b))

theorem output_jet :
    A.jet (none,1) = b * (form c A.values - form c (fun _ => (1 : ℂ))) := by
  have hb : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := A.base; omega)
  simp only [jet,iteratedDeriv_one,← A.output,point,map_inv₀,map_natCast,
    mul_inv_cancel_left₀ hb]

omit [DecidableEq ι] in
private theorem form_mem (L : IntermediateField PeriodComplex ℂ)
    {x : ι → ℂ} (hx : ∀ i, x i ∈ L) : form c x ∈ L :=
  sum_mem fun _ _ => mul_mem (natCast_mem _ _) (prod_mem fun j _ => hx j)

theorem independent_derivatives (hν : Fair ν) :
    AlgebraicIndependent PeriodComplex (fun j : Free ι => A.jet j.val) := by
  apply (A.independent_moments hν).replace_blocks
  intro T hT
  obtain ⟨D,hD⟩ := (hT.image (fun j => j.val.2)).bddAbove
  let U : Set (Free ι) := Subtype.val ⁻¹' (univ ×ˢ Iic D)
  refine ⟨U,fun j hj => ⟨mem_univ _,hD (mem_image_of_mem _ hj)⟩,
    (finite_univ.prod (finite_Iic D)).preimage Subtype.val_injective.injOn,?_⟩
  let L := IntermediateField.adjoin PeriodComplex ((fun j : Free ι => A.jet j.val) '' U)
  have he (j : Option ι × ℕ) (hj : j.2 ≤ D) (hne : j ≠ (none,1)) : A.jet j ∈ L :=
    IntermediateField.subset_adjoin _ _ ⟨⟨j,hne⟩,⟨mem_univ _,hj⟩,rfl⟩
  have ho : A.jet (none,1) ∈ L := by
    rw [A.output_jet]
    refine mul_mem (natCast_mem _ _) (sub_mem (form_mem L ?_) (form_mem L fun _ => one_mem _))
    exact fun j => add_mem (one_mem _) (by
      simpa only [jet,iteratedDeriv_zero] using he (some j,0) (Nat.zero_le D) (by simp))
  intro j hj
  suffices hh : A.euler j.val ∈ L from isAlgebraic_algebraMap (A := ℂ) (⟨_,hh⟩ : L)
  apply euler_mem (A.hadamard j.val.1) (digit_small _ _ _) (norm_point A.base)
  intro k hk
  by_cases hn : (j.val.1,k) = (none,1)
  · change A.jet (j.val.1,k) ∈ L
    rw [hn]
    exact ho
  · exact he _ (hk.trans hj.2) hn

end Coding

end TruthMines.LacunarySeries.Realization
