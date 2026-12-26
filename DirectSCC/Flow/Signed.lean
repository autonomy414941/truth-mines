module

public import TruthMines.Core.Geometry.Lorentzian.BelRobinsonObserver
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
public import Mathlib.LinearAlgebra.Trace

/-! # An index-one trace estimate with timelike eigenvector -/

@[expose] public noncomputable section
open Set Filter Function Bundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.StrongCosmicCensorship.Direct.Flow


lemma sq_trace (X : Matrix (Fin 4) (Fin 4) ℝ) (hs : ∀ i j, X i j = X j i) :
    X.trace ^ 2 ≤ 4 * (X * X).trace := by
  have hd : ∑ i, (X i i)^2 ≤ (X * X).trace := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    change X i i ^ 2 ≤ (X * X) i i
    rw [Matrix.mul_apply,pow_two]
    refine Finset.single_le_sum (f := fun j => X i j * X j i) (fun j _ => ?_) (Finset.mem_univ i)
    rw [hs j i]
    exact mul_self_nonneg _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 4))
  simp only [Matrix.trace,Matrix.diag,Fin.sum_univ_four]
  nlinarith only [sq_nonneg (X 0 0 - X 1 1),sq_nonneg (X 0 0 - X 2 2),
    sq_nonneg (X 0 0 - X 3 3),sq_nonneg (X 1 1 - X 2 2),
    sq_nonneg (X 1 1 - X 3 3),sq_nonneg (X 2 2 - X 3 3)]

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  (g : LorentzianMetric 𝓘(ℝ,E) M) {p : M}

local notation "V" => TangentSpace 𝓘(ℝ,E) p

lemma observer_trace (h4 : Module.finrank ℝ E = 4) {u : V} (ht : g.form p u u = -1)
    (S : V →ₗ[ℝ] V) (μ : ℝ)
    (he : ∀ a, g.form p u (S a) = μ * g.form p u a)
    (hs : ∀ a b, g.form p a (S b) = g.form p b (S a)) :
    LinearMap.trace ℝ V S ^ 2 ≤ 4 * LinearMap.trace ℝ V (S * S) := by
  classical
  obtain ⟨b,hb,hG⟩ := ObserverFrame.observer_basis_signed g h4 ht
  let X := LinearMap.toMatrix b b S
  have hx (i j : Fin 4) :
      g.form p (b i) (S (b j)) = (if i = 0 then -1 else 1 : ℝ) * X i j := by
    have hc : (g.form p (b i)).toLinearMap =
        (if i = 0 then -1 else 1 : ℝ) • b.coord i := by
      apply b.ext
      intro k
      change g.form p (b i) (b k) = (if i = 0 then -1 else 1 : ℝ) * b.repr (b k) i
      rw [hG]
      by_cases h : i = k
      · subst k; simp
      · simp [h]
    simpa only [X,LinearMap.toMatrix_apply,LinearMap.smul_apply,smul_eq_mul,
      Module.Basis.coord_apply,ContinuousLinearMap.coe_coe] using DFunLike.congr_fun hc (S (b j))
  have hrow (i : Fin 4) (hi : i ≠ 0) : X 0 i = X i 0 := by
    have hz : g.form p (b 0) (S (b i)) = 0 := by
      rw [hb,he,←hb,hG,ite_eq_right (Ne.symm hi),mul_zero]
    have hy := (hs (b i) (b 0)).trans hz
    rw [hx] at hy hz
    simp only [ite_eq_right hi,one_mul] at hy
    simp at hz
    exact hz.trans hy.symm
  rw [LinearMap.trace_eq_matrix_trace ℝ b,LinearMap.trace_eq_matrix_trace ℝ b,
    LinearMap.toMatrix_mul]
  apply sq_trace X
  intro i j
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0
    · rw [hj]
    · exact hrow j hj
  by_cases hj : j = 0
  · subst j; exact (hrow i hi).symm
  simpa only [hx,ite_eq_right hi,ite_eq_right hj,one_mul] using hs (b i) (b j)


lemma timelike_trace (h4 : Module.finrank ℝ E = 4) {u : V} (ht : g.form p u u < 0)
    (S : V →ₗ[ℝ] V) (μ : ℝ)
    (he : ∀ a, g.form p u (S a) = μ * g.form p u a)
    (hs : ∀ a b, g.form p a (S b) = g.form p b (S a)) :
    LinearMap.trace ℝ V S ^ 2 ≤ 4 * LinearMap.trace ℝ V (S * S) := by
  let a := Real.sqrt (-g.form p u u)
  have ha : a ^ 2 = -g.form p u u := Real.sq_sqrt (neg_nonneg.mpr ht.le)
  have hz : a ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr ht)).ne'
  have hn : g.form p (a⁻¹ • u) (a⁻¹ • u) = -1 := by
    simp only [map_smul,smul_apply,smul_eq_mul]
    field_simp
    linarith only [ha]
  apply observer_trace g h4 hn S μ _ hs
  intro x
  simp only [map_smul,smul_apply,smul_eq_mul,he]
  ring

end TruthMines.Results.StrongCosmicCensorship.Direct.Flow
