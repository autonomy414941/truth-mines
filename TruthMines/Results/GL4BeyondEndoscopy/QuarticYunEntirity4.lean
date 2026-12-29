-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.QuarticYunReducedZeta4
public import TruthMines.Results.GL4BeyondEndoscopy.QuarticArtinDivisibility

/-! # Entire continuation of the frozen Yun coefficient series

The quartic relative Dedekind divisibility is transported along the
actual complex embedding of the monogenic number field, preserving its
ideal-index series exactly. Multiplication by the entire, finite,
actual conductor correction supplies the required continuation. -/

@[expose] public noncomputable section
set_option autoImplicit false

open NumberField Polynomial Filter IntermediateField
open scoped Classical BigOperators Polynomial Topology
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis
open TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta

namespace TruthMines.Results.GL4BeyondEndoscopy

theorem quarticRelativeZeta4 (K : Type) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 4) :
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      ∀ s : ℂ, 1 < s.re → L s = dedekindZeta K s / riemannZeta s := by
  let j : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let E := j.fieldRange
  let F : IntermediateField ℚ ℂ := ⊥
  let e := j.equivFieldRange
  let b : ℚ ≃ₐ[ℚ] F := (IntermediateField.botEquiv ℚ ℂ).symm
  let : NumberField E := NumberField.of_ringEquiv _ _ e.toRingEquiv
  let : NumberField F := NumberField.of_ringEquiv _ _ b.toRingEquiv
  have hf : F ≤ E := bot_le
  let := incAlg hf
  let : IsScalarTower ℚ F E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hd : Module.finrank ℚ F = 1 := IntermediateField.finrank_bot
  have he : Module.finrank ℚ E = 4 := e.toLinearEquiv.finrank_eq.symm.trans hK
  have hr : Module.finrank F E = 4 := by
    have h := Module.finrank_mul_finrank ℚ F E
    rw [hd,one_mul,he] at h
    exact h
  obtain ⟨L,hL,h⟩ := quartic_relative_zeta_entire hf hr
  refine ⟨L,hL,fun s hs => ?_⟩
  rw [h s hs, ← Artin.Dedekind.transport e.toRingEquiv,
    ← Artin.Dedekind.transport b.toRingEquiv, dedekindZeta_rat hs]

/-- For every actual irreducible parameter, the frozen reduced Yun
series has an entire continuation, with the exact coefficient equality
and absolute convergence on `Re(s) > 1`. -/
theorem quarticYunEntire4 (a : Fin 3 → ℤ) (c : ℤ)
    (ha : a ∈ contributingQuarticLocus c) :
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      ∀ s : ℂ, 1 < s.re →
        HasSum (fun m : ℕ => (quarticReducedCoeffZ a c (m+1) : ℂ)/
          ((m+1 : ℕ) : ℂ)^s) (L s) := by
  let P := steinbergCharPoly 4 a c
  have hP : P.Monic := steinbergCharPoly_monic (n := 4) (by decide) a c
  let hI : Fact (Irreducible (P.map (algebraMap ℤ ℚ))) := ⟨ha⟩
  let E := monogenicRationalAlgebra4 P
  let hN : NumberField E := monogenicRationalNumberField4 P
  have hd : Module.finrank ℚ E = 4 := by
    change Module.finrank ℚ (AdjoinRoot (P.map (algebraMap ℤ ℚ))) = 4
    rw [(AdjoinRoot.powerBasis (hP.map (algebraMap ℤ ℚ)).ne_zero).finrank,
      AdjoinRoot.powerBasis_dim, hP.natDegree_map]
    exact steinbergCharPoly_natDegree (n := 4) (by decide) a c
  obtain ⟨L,hL,h⟩ := quarticRelativeZeta4 E hd
  let C := @globalYunConductorCorrection4 P hI hN hP
  refine ⟨fun s => C s * L s, (globalYunConductorCorrection4_differentiable P hP).mul hL,
    fun s hs => ?_⟩
  change HasSum _ (C s * L s)
  rw [h s hs]
  exact @quarticYunReduced4_hasSum a c hI hN s hs

end TruthMines.Results.GL4BeyondEndoscopy
