/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson.Lattice
import TruthMines.Core.NumberTheory.Arith.Thesis.FourierHilbert

/-! # Fourier uniqueness and Parseval on adelic vector quotients

Use the same principal lattice, dot-product character, and self-dual
product measure as the native adelic Poisson summation theory.
-/
@[expose] public noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Set NumberField
open TruthMines.Core.NumberTheory.Arith
open scoped Classical Topology BigOperators
namespace TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson

variable {ι : Type*} [Fintype ι] {K : Type*} [Field K] [NumberField K]

omit [Fintype ι] in
theorem mem_principalVec {x : ι → Adele K} :
    x ∈ principalVec ι K ↔ ∀ i, x i ∈ Adele.principal K := by
  simp [principalVec,AddSubgroup.mem_pi]

/-- The actual continuous periodic vector function vanishes when all its
rational dot-product Fourier coefficients do. -/
theorem vecFourier_zero_of_coefficients_zero {s : Set (ι→Adele K)}
    (hs : IsAddFundamentalDomain (principalVec ι K) s (dxVec ι K))
    (hvol : dxVec ι K s=1)
    (f : (ι→Adele K)→ℂ) (hf : Continuous f)
    (hp : ∀ (q : principalVec ι K) x,f (q +ᵥ x)=f x)
    (hz : ∀ a : ι→K,∫ x in s,
      f x*vecChar ι K (-a) x ∂dxVec ι K=0) : f=0 := by
  have : CompactSpace ((ι→Adele K)⧸principalVec ι K) := compact_quotient_vec ι K
  have : (dxVec ι K).IsAddHaarMeasure := by unfold dxVec; infer_instance
  exact Thesis.quotient_zero_of_fourier_zero hs hvol (vecChar ι K) (continuous_vecChar ι K)
    (vecChar_zero ι K) (vecChar_add ι K) (norm_vecChar ι K) (vecChar_principal ι K)
    (vecChar_separates ι K) (vecChar_nondegenerate ι K) f hf hp hz

/-- Complete mixed Parseval identity, with absolute summability, on the
genuine compact additive quotient of adelic vectors by the rational
vectors. This is valid at every finite vector dimension. -/
theorem vecFourier_parseval {s : Set (ι→Adele K)}
    (hs : IsAddFundamentalDomain (principalVec ι K) s (dxVec ι K))
    (hvol : dxVec ι K s=1)
    (f g : (ι→Adele K)→ℂ) (hf : Continuous f) (hg : Continuous g)
    (hpf : ∀ (q : principalVec ι K) x,f (q +ᵥ x)=f x)
    (hpg : ∀ (q : principalVec ι K) x,g (q +ᵥ x)=g x) :
    let cf (v : (ι→Adele K)→ℂ) (a : ι→K) :=
      ∫ x in s,v x*vecChar ι K (-a) x ∂dxVec ι K
    Summable (fun a=>‖cf f a‖*‖cf g a‖) ∧
    HasSum (fun a=>cf f a*starRingEnd ℂ (cf g a))
      (∫ x in s,f x*starRingEnd ℂ (g x) ∂dxVec ι K) := by
  have : CompactSpace ((ι→Adele K)⧸principalVec ι K) := compact_quotient_vec ι K
  have : IsClosed (principalVec ι K : Set (ι→Adele K)) :=
    (principalVec ι K).isClosed_of_discreteTopology
  have : (dxVec ι K).IsAddHaarMeasure := by unfold dxVec; infer_instance
  exact Thesis.quotient_characterParseval hs hvol (vecChar ι K) (continuous_vecChar ι K)
    (vecChar_zero ι K) (vecChar_add ι K) (norm_vecChar ι K) (vecChar_principal ι K)
    (vecChar_separates ι K) (vecChar_nondegenerate ι K) f g hf hg hpf hpg

end TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
end
