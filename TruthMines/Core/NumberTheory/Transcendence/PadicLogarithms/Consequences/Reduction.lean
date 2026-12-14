-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines to group interface lemmas with their definitions.
module
public import TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Spec.Main
public import TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.LocalLaw
import TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Log.Basic
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-!
# Reduction of independence to the local setting

Given linearly independent logarithms, change scale by positive
integers so the local quantitative estimate applies (also the
starting point for our measure bound). In particular this gives
nonvanishing; return to the original scale. This proves the first
assertion of `thm:main`.
-/

noncomputable section
namespace TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms
open PadicComplex MvPolynomial

/-- Untwisting a diagonal change of scale. -/
private lemma unscale {ι K E : Type*} [Field K] [Field E] [Algebra K E]
    (m : ι → K) (hm : ∀ i, m i ≠ 0) (x : ι → E)
    (h : AlgebraicIndependent K (fun i => m i • x i)) :
    AlgebraicIndependent K x := by
  let f := aeval (R := K) (fun i => C (m i) * X i)
  let g := aeval (R := K) (fun i => C (m i)⁻¹ * X i)
  have hfg : f.comp g = AlgHom.id _ _ := by
    ext1 i
    simp only [f, g, AlgHom.comp_apply, aeval_X, map_mul, aeval_C, algebraMap_eq,
      AlgHom.id_apply]
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (hm i), map_one, one_mul]
  have he : (aeval (fun i => m i • x i)).comp g = aeval x := by
    ext i
    simp only [g, AlgHom.comp_apply, aeval_X, map_mul, aeval_C]
    rw [Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hm i), map_one, one_mul]
  have hg : Function.Injective g :=
    (show Function.LeftInverse f g from DFunLike.congr_fun hfg).injective
  unfold AlgebraicIndependent at *
  rw [← he]
  exact h.comp hg

private lemma bound_coeff {ι : Type*} (A : MvPolynomial ι ℤ) :
    ∃ H : ℝ, 2 ≤ H ∧ ∀ k, ‖A.coeff k‖ ≤ H := by
  refine ⟨max 2 (∑ k ∈ A.support, ‖A.coeff k‖), le_max_left .., fun k => ?_⟩
  by_cases hk : A.coeff k = 0
  · rw [hk, norm_zero]
    exact le_max_of_le_left (by norm_num)
  exact le_max_of_le_right (Finset.single_le_sum (fun _ _ => norm_nonneg _) (mem_support_iff.mpr hk))

section
variable {p : ℕ} [hp : Fact p.Prime]

-- Prioritize the rational scalar multiplication from the algebra structure
-- (vs an alternative definition via completion).
local instance (priority := 2000) : SMul ℚ ℂ_[p] := Algebra.toSMul

private lemma independence_fin (h : LocalLaw) {s : ℕ} (hs : 0 < s)
    (a : Fin s → ℂ_[p]) (hne : ∀ i, a i ≠ 0) (halg : ∀ i, IsAlgebraic ℚ (a i))
    (hli : LinearIndependent ℚ (log ∘ a)) :
    AlgebraicIndependent (cpAlg p) (log ∘ a) := by
  obtain ⟨m, hm, hbound⟩ := rescale_bound h hs a hne halg hli
  have hi : AlgebraicIndependent ℤ (fun i => (m i : ℂ_[p]) * log (a i)) := by
    rw [algebraicIndependent_iff]
    intro A hroot
    by_contra hA
    obtain ⟨C, _, hl⟩ := hbound A.totalDegree
    obtain ⟨H, hH, hcoeff⟩ := bound_coeff A
    have hb := hl H hH A hA le_rfl hcoeff
    rw [hroot, norm_zero] at hb
    exact (Real.rpow_pos_of_pos (by linarith : 0 < H) (-C)).not_ge hb
  have : Algebra.IsAlgebraic ℤ ℚ :=
    IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  apply AlgebraicIndependent.algebraicClosure
  apply unscale (fun i => (m i : ℚ)) (fun i => Nat.cast_ne_zero.mpr (hm i).ne')
  simpa only [Function.comp_apply, Algebra.smul_def, map_natCast] using hi.extendScalars ℚ
end

public theorem Independence.assemblyStep : LocalLaw → Independence := by
  intro h p hp ι a hne halg hli
  apply algebraicIndependent_of_finite_type
  intro t ht
  let := ht.fintype
  rcases isEmpty_or_nonempty t with hempty | hnon
  · exact algebraicIndependent_empty_type
  let e := Fintype.equivFin t
  have hi := independence_fin h Fintype.card_pos (fun i => a (e.symm i))
    (fun _ => hne _) (fun _ => halg _)
    (hli.comp _ (Subtype.val_injective.comp e.symm.injective))
  simpa only [Function.comp_def, Equiv.symm_apply_apply] using hi.comp _ e.injective

end TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms
