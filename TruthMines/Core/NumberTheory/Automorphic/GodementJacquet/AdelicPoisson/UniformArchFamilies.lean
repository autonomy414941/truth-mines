/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson.Growth

/-! # Uniform height estimates for variable restricted tests -/

@[expose] public noncomputable section
set_option autoImplicit false
open Filter MeasureTheory NumberField Set Bornology
open TruthMines.Core.NumberTheory.Arith
open scoped Classical ENNReal SchwartzMap Topology
namespace TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson

variable {I J K : Type*} [Fintype I] [Field K] [NumberField K]

/-- Replace only the joint Archimedean factor of a genuine restricted
Schwartz--Bruhat tensor, preserving exactly its finite test functions. -/
def RestrictedTest.withArch (T : RestrictedTest I K) (f : 𝓢(ArchVector I K,ℂ)) :
    RestrictedTest I K := { T with arch:=f }

/-- The existing restricted-test uniform height estimate applies to the
same finite test functions and a bounded family of Archimedean factors. -/
theorem uniform_heightBound_withArch (T : RestrictedTest I K)
    (f : J→𝓢(ArchVector I K,ℂ)) (hf : IsVonNBounded ℝ (Set.range f)) (k : ℕ) :
    ∃ C≥0,∀ j x,(∏ i : I,(x i).height^k)*‖(T.withArch (f j)).eval x‖≤C := by
  let P : Set (RestrictedTest I K) := Set.range (fun j=>T.withArch (f j))
  let S := (eventually_cofinite.mp T.standard).toFinset
  have hA : IsVonNBounded ℝ ((fun Q : RestrictedTest I K=>Q.arch) '' P) := by
    convert hf using 1
    ext a
    simp only [P,Set.mem_image,Set.mem_range]
    constructor
    · rintro ⟨Q,⟨j,rfl⟩,rfl⟩
      exact ⟨j,rfl⟩
    · rintro ⟨j,rfl⟩
      exact ⟨T.withArch (f j),⟨j,rfl⟩,rfl⟩
  have hstandard : ∀ Q∈P,∀ w∉S,Q.fin w=basicVec I w := by
    rintro Q ⟨j,rfl⟩ w hw
    change T.fin w=basicVec I w
    by_contra hn
    exact hw ((eventually_cofinite.mp T.standard).mem_toFinset.mpr hn)
  have hfinite : ∀ w∈S, ((fun Q : RestrictedTest I K=>Q.fin w) '' P).Finite := by
    intro w hw
    apply (Set.finite_singleton (T.fin w)).subset
    rintro _ ⟨Q,⟨j,rfl⟩,rfl⟩
    exact mem_singleton _
  obtain ⟨C,hC,h⟩ := restrictedTest_uniform_heightBound k P hA S hstandard hfinite
  exact ⟨C,hC,fun j x=>h (T.withArch (f j)) ⟨j,rfl⟩ x⟩

/-- The Fourier transform of such a family replaces its Archimedean
factor by the native trace/self-dual-Haar Schwartz Fourier map while
applying the same fixed finite Fourier transforms to every member. -/
theorem RestrictedTest.hat_withArch_eval (T : RestrictedTest I K)
    (f : 𝓢(ArchVector I K,ℂ)) :
    (T.withArch f).hat.eval=(T.hat.withArch (archVectorFourierCLM I K f)).eval := by
  funext x
  unfold RestrictedTest.eval restrictedTensor
  rw [(T.withArch f).hat_arch]
  simp only [RestrictedTest.withArch,archVectorFourierCLM_apply,RestrictedTest.hat]

/-- Simultaneous arithmetic height bounds for the variable restricted
tests themselves and their actual adelic Fourier transforms. -/
theorem uniform_heightBound_withArch_and_fourier (T : RestrictedTest I K)
    (f : J→𝓢(ArchVector I K,ℂ)) (hf : IsVonNBounded ℝ (Set.range f)) (k : ℕ) :
    ∃ C≥0,∀ j x,
      (∏ i : I,(x i).height^k)*‖(T.withArch (f j)).eval x‖≤C ∧
      (∏ i : I,(x i).height^k)*‖vecFourier I K (T.withArch (f j)).eval x‖≤C := by
  let fhat (j : J) := archVectorFourierCLM I K (f j)
  have hfhat : IsVonNBounded ℝ (Set.range fhat) := by
    convert hf.image (archVectorFourierCLM I K) using 1
    ext a
    simp [fhat]
  obtain ⟨C,hC,h⟩ := uniform_heightBound_withArch T f hf k
  obtain ⟨D,hD,hhat⟩ := uniform_heightBound_withArch T.hat fhat hfhat k
  refine ⟨max C D,hC.trans (le_max_left C D),fun j x=>⟨(h j x).trans (le_max_left _ _),?_⟩⟩
  rw [←(T.withArch (f j)).hat_eval,RestrictedTest.hat_withArch_eval]
  exact (hhat j x).trans (le_max_right _ _)

end TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
end
