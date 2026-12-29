/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.KernelIntegral
public import TruthMines.Results.TripleProductBasic.ShellIntegration

/-!
# Finite support in the hyperspecial orbits and the total weight

The orbit exponent gives precisely the missing power of the
residue cardinal in the chart integrand.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open Finset

variable {v}

open Whittaker.Spherical Whittaker.StandardCharacter

variable {χ : Scale v} {A : Weights} {F : Bundle v} {α : Satake}
  {W : Functions v} (h : Lifts χ (average (balanced v) A) F) (hw : unramified v χ α W)

public lemma mass_prefactor (P : Parameters) (α : Satake) (W : Functions v) (x : Base) (p : ℤ) :
    (mass v x.diagonal : ℂ) * prefactor P α W x p = weight v P α W x p := by
  rw [mass,Complex.ofReal_prod,prefactor,weight,mul_left_comm,← prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro i _
  have he : -positiveRootOrderSum (x.diagonal i) + ((x.T i : ℤ) + p + x.κ i) =
      -3 * ((x.a i : ℤ) + x.b i) + x.a i - x.b i + x.T i + p + x.κ i := by
    rw [root_order_three]
    change -(2 * ((x.b i : ℤ) - -((x.a i : ℤ) + x.b i))) + _ = _
    ring
  rw [Complex.ofReal_zpow,Complex.ofReal_natCast,radial,← he,zpow_add₀ (q_ne_zero v) (-positiveRootOrderSum _)]
  unfold q
  ac_rfl

include h in
public lemma Lifts.window (P : Parameters) (α : Satake) (W : Functions v) (t : Shell)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : ℂ → E) (hφ : φ 0 = 0)
    (u : Uppers v) (m : Exponents) (k : CompactFactors v)
    (hne : (∫ a, φ (kernel v χ F P α W t (matrixTuple u m k) a) ∂localMeasures v) ≠ 0) :
    ∃ l ∈ t.window, m = (t.point l).diagonal := by
  have ha : ∃ a, kernel v χ F P α W t (matrixTuple u m k) a ≠ 0 := by
    by_contra! hh
    exact hne (by simp only [hh,hφ,integral_zero])
  obtain ⟨a,ha⟩ := ha
  by_cases hm : (Base.read t.T t.κ m).diagonal = m
  swap
  · rw [h.kernel_zero P α W t u m k hm,Pi.zero_apply] at ha
    exact (ha rfl).elim
  let x := Base.read t.T t.κ m
  have hn : average (balanced v) A x a.2.1 (lastRoot (rows a.2.2.1 u)) a.2.2.2 ≠ 0 := by
    intro hz
    rw [kernel,translate_tuple,h,value,ite_eq_left hm,hz,mul_zero,zero_mul,mul_zero] at ha
    exact ha rfl
  exact ⟨(x.a,x.b),t.window_mem _ (average_supported A (balanced_support v) _ _ _ _ hn).1,hm.symm⟩

end TruthMines.Results.TripleProductBasic
