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

omit [Fintype ι] in
theorem existsUnique_vecDomain {s : Set (Adele K)}
    (hu : ∀ x : Adele K, ∃! q : Adele.principal K, q +ᵥ x ∈ s)
    (x : ι → Adele K) : ∃! q : principalVec ι K,
      q +ᵥ x ∈ Set.pi Set.univ (fun _ => s) := by
  choose q hq huniq using fun i => hu (x i)
  let y : principalVec ι K :=
    ⟨fun i => (q i).val, mem_principalVec.mpr fun i => (q i).property⟩
  refine ⟨y,?_,?_⟩
  · exact fun i _ => hq i
  · intro z hz
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val
      (huniq i ⟨z.val i,mem_principalVec.mp z.property i⟩ (hz i (mem_univ i)))

theorem vecDomain_isAddFundamentalDomain {s : Set (Adele K)} (hs : MeasurableSet s)
    (hu : ∀ x : Adele K, ∃! q : Adele.principal K, q +ᵥ x ∈ s) :
    IsAddFundamentalDomain (principalVec ι K) (Set.pi Set.univ fun _ : ι=>s) (dxVec ι K) := by
  have : (dxVec ι K).IsAddHaarMeasure := by unfold dxVec; infer_instance
  exact .mk' (MeasurableSet.univ_pi (fun _ => hs)).nullMeasurableSet (existsUnique_vecDomain hu)

theorem vecDomain_volume_eq_one {s : Set (Adele K)} (hvol : Adele.dx K s=1) :
    dxVec ι K (Set.pi Set.univ fun _ : ι=>s)=1 := by
  simp [dxVec,Measure.pi_pi,hvol]

/-- The actual continuous periodic vector function vanishes when all its
rational dot-product Fourier coefficients do. -/
theorem vecFourier_zero_of_coefficients_zero {s : Set (Adele K)} (hs : MeasurableSet s)
    (hu : ∀ x : Adele K, ∃! q : Adele.principal K, q +ᵥ x ∈ s)
    (hvol : Adele.dx K s=1)
    (f : (ι→Adele K)→ℂ) (hf : Continuous f)
    (hp : ∀ (q : principalVec ι K) x,f (q +ᵥ x)=f x)
    (hz : ∀ a : ι→K,∫ x in Set.pi Set.univ (fun _=>s),
      f x*vecChar ι K (-a) x ∂dxVec ι K=0) : f=0 := by
  have : CompactSpace ((ι→Adele K)⧸principalVec ι K) := compact_quotient_vec ι K
  have : (dxVec ι K).IsAddHaarMeasure := by unfold dxVec; infer_instance
  exact Thesis.quotient_zero_of_fourier_zero (vecDomain_isAddFundamentalDomain hs hu)
    (vecDomain_volume_eq_one hvol) (vecChar ι K) (continuous_vecChar ι K)
    (vecChar_zero ι K) (vecChar_add ι K) (norm_vecChar ι K) (vecChar_principal ι K)
    (vecChar_separates ι K) (vecChar_nondegenerate ι K) f hf hp hz

/-- Complete mixed Parseval identity, with absolute summability, on the
genuine compact additive quotient of adelic vectors by the rational
vectors. This is valid at every finite vector dimension. -/
theorem vecFourier_parseval {s : Set (Adele K)} (hs : MeasurableSet s)
    (hu : ∀ x : Adele K, ∃! q : Adele.principal K, q +ᵥ x ∈ s)
    (hvol : Adele.dx K s=1)
    (f g : (ι→Adele K)→ℂ) (hf : Continuous f) (hg : Continuous g)
    (hpf : ∀ (q : principalVec ι K) x,f (q +ᵥ x)=f x)
    (hpg : ∀ (q : principalVec ι K) x,g (q +ᵥ x)=g x) :
    let cf (v : (ι→Adele K)→ℂ) (a : ι→K) :=
      ∫ x in Set.pi Set.univ (fun _=>s),v x*vecChar ι K (-a) x ∂dxVec ι K
    Summable (fun a=>‖cf f a‖*‖cf g a‖) ∧
    HasSum (fun a=>cf f a*starRingEnd ℂ (cf g a))
      (∫ x in Set.pi Set.univ (fun _=>s),f x*starRingEnd ℂ (g x) ∂dxVec ι K) := by
  have : CompactSpace ((ι→Adele K)⧸principalVec ι K) := compact_quotient_vec ι K
  have : IsClosed (principalVec ι K : Set (ι→Adele K)) :=
    (principalVec ι K).isClosed_of_discreteTopology
  have : (dxVec ι K).IsAddHaarMeasure := by unfold dxVec; infer_instance
  exact Thesis.quotient_characterParseval (vecDomain_isAddFundamentalDomain hs hu)
    (vecDomain_volume_eq_one hvol) (vecChar ι K) (continuous_vecChar ι K)
    (vecChar_zero ι K) (vecChar_add ι K) (norm_vecChar ι K) (vecChar_principal ι K)
    (vecChar_separates ι K) (vecChar_nondegenerate ι K) f g hf hg hpf hpg

end TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
end
