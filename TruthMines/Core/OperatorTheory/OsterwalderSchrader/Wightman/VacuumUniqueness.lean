module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Clustering makes the reconstructed vacuum unique

The actual spacelike distribution cluster axiom passes to polynomial
matrix elements. A uniform unitary norm estimate then rules out any
second translation-invariant vector in the completed Hilbert space.
-/

@[expose] public section

set_option autoImplicit false

open Filter Set
open scoped SchwartzMap Topology

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman

open Schwinger

variable {W : DistributionFamily} (d : Axioms W)

theorem word_cluster (x y : Word) (b : Euclidean4) (hb : minkowskiSq b < 0) :
    Tendsto (fun t : ℝ =>
        inner ℂ (wordVector (positivity d) x : Hilbert (positivity d))
          (unitary d (Poincare.translate (t • b)) (wordVector (positivity d) y))) atTop
      (𝓝 (inner ℂ (wordVector (positivity d) x : Hilbert (positivity d))
          (vacuum (positivity d) : Hilbert (positivity d)) *
        inner ℂ (vacuum (positivity d) : Hilbert (positivity d))
          (wordVector (positivity d) y))) := by
  have he (t : ℝ) :
      inner ℂ (wordVector (positivity d) x : Hilbert (positivity d))
        (unitary d (Poincare.translate (t • b)) (wordVector (positivity d) y)) =
        W (x.degree+y.degree) (combineTests x.adjoint.test
          (actTest (Poincare.translate (t • b)) y.degree y.test)) := by
    change inner ℂ (quantize (positivity d) (basis x))
      (unitary d (Poincare.translate (t • b)) (quantize (positivity d) (basis y))) = _
    rw [unitary_quantize, actPolynomial_basis, inner_quantize]
    simp [basis, kernel, evaluate, Word.tensor, Word.act]
    rfl
  simp_rw [he]
  rw [vacuum, kernel_wordVector, kernel_wordVector]
  have h1 : kernel W x vacuumWord = W x.degree x.adjoint.test := by
    rw [kernel, Word.tensor_vacuum]
    rfl
  have h2 : kernel W vacuumWord y = W y.degree y.test := by
    rw [kernel, Word.adjoint_vacuum, Word.vacuum_tensor]
    rfl
  rw [h1,h2]
  exact d.cluster x.degree y.degree x.adjoint.test y.test b hb

theorem polynomial_cluster (p q : Polynomial) (b : Euclidean4) (hb : minkowskiSq b < 0) :
    Tendsto (fun t : ℝ =>
      inner ℂ (quantize (positivity d) p) (unitary d (Poincare.translate (t • b))
        (quantize (positivity d) q))) atTop
      (𝓝 (inner ℂ (quantize (positivity d) p) (vacuum (positivity d) : Hilbert (positivity d)) *
        inner ℂ (vacuum (positivity d) : Hilbert (positivity d)) (quantize (positivity d) q))) := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p r hp hr =>
      simpa only [map_add, inner_add_left, add_mul] using hp.add hr
  | single x a =>
      induction q using Finsupp.induction_linear with
      | zero => simp
      | add q r hq hr =>
          simpa only [map_add, inner_add_right, mul_add] using hq.add hr
      | single y c =>
          have e₁ : Finsupp.single x a = a • basis x := by simp [basis]
          have e₂ : Finsupp.single y c = c • basis y := by simp [basis]
          rw [e₁, e₂]
          simp only [map_smul, inner_smul_left, inner_smul_right]
          have ht := ((word_cluster d x y b hb).const_mul (star a)).const_mul c
          have hl : c * (star a *
              (inner ℂ (wordVector (positivity d) x : Hilbert (positivity d))
                (vacuum (positivity d) : Hilbert (positivity d)) *
              inner ℂ (vacuum (positivity d) : Hilbert (positivity d))
                (wordVector (positivity d) y))) =
              (star a * inner ℂ (quantize (positivity d) (basis x)) (vacuum (positivity d) : Hilbert (positivity d))) *
              (c * inner ℂ (vacuum (positivity d) : Hilbert (positivity d)) (quantize (positivity d) (basis y))) := by
            simp only [wordVector, domainVector_coe]
            ring
          rw [hl] at ht
          exact ht

/-- Every translation-invariant vector of the reconstructed Hilbert
space is a scalar multiple of the normalized vacuum. -/
theorem invariant_vacuum_unique (z : Hilbert (positivity d))
    (hz : ∀ a : Euclidean4, unitary d (Poincare.translate a) z = z) :
    ∃ c : ℂ, z = c • (vacuum (positivity d) : Hilbert (positivity d)) := by
  let Ω : Hilbert (positivity d) := vacuum (positivity d)
  let b : Euclidean4 := EuclideanSpace.single 1 1
  have hb : minkowskiSq b < 0 := by
    norm_num [minkowskiSq, b, Fin.sum_univ_four, Finset.sum_erase]
  have hpoly (p : Polynomial) :
      ‖inner ℂ z z - inner ℂ (quantize (positivity d) p) Ω *
        inner ℂ Ω (quantize (positivity d) p)‖ ≤
        (‖z‖ + ‖quantize (positivity d) p‖) * ‖z-quantize (positivity d) p‖ := by
    let v := quantize (positivity d) p
    have ht := (polynomial_cluster d p p b hb).const_sub (inner ℂ z z) |>.norm
    apply le_of_tendsto ht
    filter_upwards with t
    let U := unitary d (Poincare.translate (t • b))
    have e : inner ℂ z z - inner ℂ v (U v) =
        inner ℂ (z-v) (U z) + inner ℂ v (U (z-v)) := by
      rw [hz, inner_sub_left, map_sub, inner_sub_right, hz]
      ring
    change ‖inner ℂ z z - inner ℂ v (U v)‖ ≤ _
    rw [e]
    calc
      _ ≤ ‖inner ℂ (z-v) (U z)‖ + ‖inner ℂ v (U (z-v))‖ := norm_add_le _ _
      _ ≤ ‖z-v‖ * ‖U z‖ + ‖v‖ * ‖U (z-v)‖ :=
        add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
      _ = _ := by rw [U.norm_map, U.norm_map]; dsimp [v]; ring
  have hclosed : IsClosed {v : Hilbert (positivity d) |
      ‖inner ℂ z z - inner ℂ v Ω * inner ℂ Ω v‖ ≤
        (‖z‖ + ‖v‖) * ‖z-v‖} := isClosed_le (by fun_prop) (by fun_prop)
  have he := (denseRange_quantize (positivity d)).induction_on
    (p:=fun v => ‖inner ℂ z z - inner ℂ v Ω * inner ℂ Ω v‖ ≤ (‖z‖+‖v‖)*‖z-v‖)
    z hclosed hpoly
  simp only [sub_self, norm_zero, mul_zero, norm_le_zero_iff] at he
  have hi : inner ℂ z z = inner ℂ z Ω * inner ℂ Ω z := sub_eq_zero.mp he
  have hΩ : inner ℂ Ω Ω = 1 := by
    change inner ℂ (vacuum (positivity d) : Hilbert (positivity d)) (vacuum (positivity d) : Hilbert (positivity d)) = 1
    rw [vacuum, kernel_wordVector]
    simpa [kernel] using d.normalized
  refine ⟨inner ℂ Ω z, sub_eq_zero.mp ?_⟩
  apply (inner_self_eq_zero (𝕜:=ℂ)).mp
  rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left,
    inner_smul_right, inner_smul_right, hi, hΩ]
  rw [inner_conj_symm]
  ring

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman
