/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.Positivity
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! # The analytic logarithmic series of the actual Hermitian Euler factor -/

@[expose] public noncomputable section
set_option autoImplicit false
open Complex
open scoped Classical
namespace TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

/-- The logarithmic coefficient at the positive power `k+1`, with
all multiplicities in the actual Satake multiset retained. -/
def hermitianLogCoefficient (a : Multiset ℂ) (k : ℕ) : ℝ :=
  ‖powerTrace a (k+1)‖^2/(k+1:ℕ)

theorem hermitianLogCoefficient_nonneg (a : Multiset ℂ) (k : ℕ) :
    0≤hermitianLogCoefficient a k := by
  unfold hermitianLogCoefficient
  positivity

/-- The convergent logarithmic series and its exact exponential
for the actual Hermitian local Euler denominator. -/
theorem hasSum_hermitian_log_product (a : Multiset ℂ) (u : ℂ)
    (hu : ∀ z∈eigenProducts a a,‖z*u‖<1) :
    ∃ l : ℂ,HasSum (fun k : ℕ=>(hermitianLogCoefficient a k:ℂ)*u^(k+1)) l ∧
      Complex.exp l=((eigenProducts a a).map fun z=>1-z*u).prod⁻¹ := by
  let t := eigenProducts a a
  have hterm (k : ℕ) : ((t.map fun z=>(z*u)^(k+1)/((k+1:ℕ):ℂ)).sum) =
      (hermitianLogCoefficient a k:ℂ)*u^(k+1) := by
    have hp : (t.map fun z=>z^(k+1)).sum =
        ((‖powerTrace a (k+1)‖^2:ℝ):ℂ) := by
      change powerTrace (eigenProducts a a) (k+1)=_
      have htrace := trace_eigenProducts a a (k+1)
      change powerTrace (eigenProducts a a) (k+1) =
        powerTrace a (k+1) * starRingEnd ℂ (powerTrace a (k+1)) at htrace
      rw [Complex.mul_conj'] at htrace
      exact htrace.trans (Complex.ofReal_pow _ _).symm
    unfold hermitianLogCoefficient
    rw [Complex.ofReal_div,←hp]
    simp only [div_eq_mul_inv]
    rw [← Multiset.sum_map_mul_right, ← Multiset.sum_map_mul_right]
    simp only [mul_pow, div_eq_mul_inv]
    apply congrArg Multiset.sum
    apply Multiset.map_congr rfl
    intro z _
    push_cast
    ring
  have hlog (v : Multiset ℂ) (hv : ∀ z∈v,‖z*u‖<1) :
      HasSum (fun k : ℕ=>(v.map fun z=>(z*u)^(k+1)/((k+1:ℕ):ℂ)).sum)
        ((v.map fun z=>-Complex.log (1-z*u)).sum) := by
    induction v using Multiset.induction_on with
    | empty => simp [hasSum_zero]
    | cons z v ih =>
      have hz : ‖z*u‖<1 := hv z (Multiset.mem_cons_self z v)
      have hv' : ∀ w∈v,‖w*u‖<1 := fun w hw=>hv w (Multiset.mem_cons_of_mem hw)
      have h₁ : HasSum (fun k : ℕ=>(z*u)^(k+1)/((k+1:ℕ):ℂ))
          (-Complex.log (1-z*u)) := by
        simpa only [Nat.cast_add,Nat.cast_one] using
          (Complex.hasSum_taylorSeries_neg_log' (z:=z*u) hz)
      have h₂ := ih hv'
      simp only [Multiset.map_cons,Multiset.sum_cons]
      exact h₁.add h₂
  have hexp (v : Multiset ℂ) : Complex.exp v.sum=(v.map Complex.exp).prod := by
    induction v using Multiset.induction_on with
    | empty => simp
    | cons z v ih => simp [Complex.exp_add,ih]
  refine ⟨(t.map fun z=>-Complex.log (1-z*u)).sum,?_,?_⟩
  · simpa only [hterm] using hlog t hu
  · rw [hexp,←Multiset.prod_map_inv',Multiset.map_map,Multiset.map_map]
    apply congrArg Multiset.prod
    apply Multiset.map_congr rfl
    intro z hz
    dsimp only [Function.comp_apply]
    rw [Complex.exp_neg,Complex.exp_log]
    intro h0
    have h := hu z hz
    rw [(sub_eq_zero.mp h0).symm,norm_one] at h
    exact (lt_irrefl _ h)

end TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
end
