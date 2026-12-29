-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.QuarticYunCompletion4

/-! # The entire reduced Yun series at one is the true zeta residue -/

@[expose] public noncomputable section
set_option autoImplicit false

open Filter Set NumberField Polynomial
open scoped Classical Topology Polynomial
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta

namespace TruthMines.Results.GL4BeyondEndoscopy

variable (a : Fin 3 → ℤ) (c : ℤ)
local notation "P" => steinbergCharPoly 4 a c
local notation "E₀" => monogenicRationalAlgebra4 P
variable [Fact (Irreducible ((steinbergCharPoly 4 a c).map (algebraMap ℤ ℚ)))]
variable [NumberField (monogenicRationalAlgebra4 (steinbergCharPoly 4 a c))]
local notation "cor" => globalYunConductorCorrection4 P (quarticMonic4 a c)

/-- The prescribed Dirichlet series determines the residue value of
any entire continuation; no particular construction of that continuation
is required. -/
theorem quarticYunValueAtOne4 (L : ℂ → ℂ) (hL : Continuous L)
    (hEq : ∀ s : ℂ, 1<s.re → HasSum (fun m : ℕ =>
      (quarticReducedCoeffZ a c (m+1):ℂ)/((m+1:ℕ):ℂ)^s) (L s)) :
    L 1=cor 1*(dedekindZeta_residue E₀ : ℂ) := by
  have hc : Tendsto (fun s : ℝ => (s:ℂ)) (𝓝[>] (1:ℝ)) (𝓝 (1:ℂ)) := by
    simpa using (Complex.continuous_ofReal.continuousAt (x := (1:ℝ))).mono_left nhdsWithin_le_nhds
  have hcp : Tendsto (fun s : ℝ => (s:ℂ)) (𝓝[>] (1:ℝ)) (𝓝[≠] (1:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hc,?_⟩
    filter_upwards [eventually_mem_nhdsWithin] with s hs
    have hs' : 1<s := hs
    change (s:ℂ)≠1
    exact_mod_cast hs'.ne'
  have hQ := riemannZeta_residue_one.comp hcp
  have hE := tendsto_sub_one_mul_dedekindZeta_nhdsGT E₀
  have h1 := ((hL.continuousAt (x := 1)).tendsto.comp hc).mul hQ
  have hC := ((globalYunConductorCorrection4_differentiable P
    (quarticMonic4 a c)).continuous.continuousAt (x := 1)).tendsto.comp hc
  have h2 := hC.mul hE
  have hloc : (fun s : ℝ => L s*((s:ℂ)-1)*riemannZeta s) =ᶠ[𝓝[>] (1:ℝ)]
      (fun s : ℝ => cor s*((s:ℂ)-1)*dedekindZeta E₀ s) := by
    filter_upwards [eventually_mem_nhdsWithin] with s hs
    have hs' : 1<(s:ℂ).re := by exact_mod_cast (show 1<s from hs)
    have he := (hEq s hs').unique (quarticYunReduced4_hasSum a c hs')
    rw [he]
    have hz : riemannZeta (s:ℂ)≠0 := riemannZeta_ne_zero_of_one_lt_re hs'
    field_simp [hz]
  have h1' : Tendsto (fun s : ℝ => L s*((s:ℂ)-1)*riemannZeta s)
      (𝓝[>] (1:ℝ)) (𝓝 (L 1)) := by
    simpa only [Function.comp_def, mul_assoc, mul_one] using h1
  have h2' : Tendsto (fun s : ℝ => cor s*((s:ℂ)-1)*dedekindZeta E₀ s)
      (𝓝[>] (1:ℝ)) (𝓝 (cor 1*(dedekindZeta_residue E₀ : ℂ))) := by
    simpa only [Function.comp_def,mul_assoc] using h2
  exact tendsto_nhds_unique h1' (h2'.congr' hloc.symm)

end TruthMines.Results.GL4BeyondEndoscopy
