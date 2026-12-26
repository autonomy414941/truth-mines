module

public import TruthMines.Results.NegativeSimplex.Link
public import TruthMines.Results.NegativeSimplex.Expansion
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Maximal correlation after lifting
-/

@[expose] public section

open ProbabilityTheory MeasureTheory Filter Set Real Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace TruthMines.Results.NegativeSimplex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → E} {t : ℝ}

omit [BorelSpace E] [IsProbabilityMeasure P] in
private theorem projection (hX : MeasurePreserving X P γ) {f : Ω → ℝ} (hf : MemLp f 2 P) :
    ∃ a : Space E, ‖a‖^2 ≤ (∫ x, f x ^ 2 ∂P) ∧
      ∀ g : E → ℝ, MemLp g 2 γ →
        (∫ y, g y * a y ∂γ) = ∫ x, g (X x) * f x ∂P := by
  let L : Space E →ₗᵢ[ℝ] Lp ℝ 2 P := Lp.compMeasurePreservingₗᵢ ℝ X hX
  let F := hf.toLp _
  let a := (ContinuousLinearMap.adjoint L.toContinuousLinearMap) F
  have he (b : Space E) : ⟪b,a⟫ = ⟪L b,F⟫ :=
    ContinuousLinearMap.adjoint_inner_right L.toContinuousLinearMap b F
  refine ⟨a, ?_, ?_⟩
  · have hn := real_inner_le_norm (L a) F
    rw [← he, real_inner_self_eq_norm_sq, L.norm_map] at hn
    have hne : ‖a‖ ≤ ‖F‖ := by nlinarith [norm_nonneg F]
    refine le_trans (pow_le_pow_left₀ (norm_nonneg _) hne 2) ?_
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    dsimp only [F]
    rw [hx, RCLike.inner_apply, conj_trivial, sq]
  · intro g hg
    rw [← dot_eq (hg.toLp _) a hg.coeFn_toLp Filter.EventuallyEq.rfl, he, L2.inner_def]
    have hl : (L (hg.toLp _) : Ω → ℝ) =ᵐ[P] g ∘ X :=
      (Lp.coeFn_compMeasurePreserving _ hX).trans
        (hX.quasiMeasurePreserving.ae_eq_comp hg.coeFn_toLp)
    apply integral_congr_ae
    filter_upwards [hl,hf.coeFn_toLp] with x hx hy
    dsimp only [F]
    rw [hx, hy, RCLike.inner_apply, conj_trivial, mul_comm]
    rfl

theorem link_maximal (ht : t^2 < 1) (ht0 : 0 ≤ t) (hX : MeasurePreserving X P γ)
    {f : Ω → ℝ} (hf : MemLp f 2 P) (hz : (∫ y, f y ∂P) = 0) :
    (∫ z, f z.1 * f z.2 ∂link P X t) ≤ t * (∫ y, f y^2 ∂P) := by
  obtain ⟨a,ha,he⟩ := projection hX hf
  have hm := (Lp.stronglyMeasurable a).measurable
  have hg := Lp.memLp a
  have hw (x : E) :
      (∫ y, kernel t x (X y) * f y ∂P) =
        ∫ y, kernel t x (X y) * a (X y) ∂P :=
    (he (kernel t x) (kernel_lp ht x)).symm.trans
      (expect_map hX ((kernel_measurable t x).mul hm)).symm
  let b := (a : E → ℝ) ∘ X
  have hb : MemLp b 2 P := hg.comp_measurePreserving hX
  have hs (g : Ω → ℝ) (hi : MemLp g 2 P) :
      (∫ z, g z.1 * f z.2 ∂link P X t) = ∫ z, g z.1 * b z.2 ∂link P X t := by
    rw [link_pair ht hX hi hf, link_pair ht hX hi hb]
    simp_rw [hw]
    rfl
  have hz' : ⟪a,zeroTest⟫ = 0 := by
    rw [real_inner_comm, dot_eq _ _ zeroTest_ae Filter.EventuallyEq.rfl,
      he (fun _ => 1) (memLp_const _)]
    simpa using hz
  have hr : (-t)^2 ≤ 1 := by rw [neg_sq]; exact ht.le
  have h := maximal ht0 (by nlinarith) hr a
  rw [cross_eq hr _ _ Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl, hz', zero_pow (by decide),
    zero_add] at h
  rw [hs _ hf, link_symm ht hX hf hb, hs _ hb]
  exact ((link_function ht hX hg hg hm hm).le.trans h).trans (mul_le_mul_of_nonneg_left ha ht0)
