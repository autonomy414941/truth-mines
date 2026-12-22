module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactGroupConvolutionSymbol
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Haar Fourier blocks on Lᵖ and the Peter–Weyl square bound

The continuous and measurable transforms use the same Bochner Fourier
matrix. On probability Haar this gives a bounded Lᵖ block map for p ≥ 1.
Bessel's inequality for the existing Haar basis gives the weighted L²
bound on every finite spectral slice, including arbitrary right
orthonormal bases and norm-at-most-one left test vectors.
-/

@[expose] public section

noncomputable section

open MeasureTheory Module InnerProductSpace
open scoped InnerProductSpace ENNReal ComplexConjugate

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic

open CompactGraph

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
variable (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]

omit [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G] [BorelSpace G]
  [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ] in
private theorem memLp_conj {f : G → ℂ} (hf : MemLp f 2 μ) :
    MemLp (fun g => conj (f g)) 2 μ :=
  Complex.conjCLE.toContinuousLinearMap.comp_memLp' hf

omit [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G] [BorelSpace G]
  [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ] in
private theorem norm_conj_toL2 {f : G → ℂ} (hf : MemLp f 2 μ) :
    ‖(memLp_conj μ hf).toLp (fun g => conj (f g))‖ = ‖hf.toLp f‖ := by
  rw [Lp.norm_toLp, Lp.norm_toLp]
  congr 1
  apply eLpNorm_congr_norm_ae (memLp_conj μ hf).aestronglyMeasurable hf.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun g => Complex.norm_conj _)

omit [IsTopologicalGroup G] [Measure.IsMulLeftInvariant μ] in
private theorem fourierIrrepBlock_atom_sq {f : G → ℂ} (hf : MemLp f 2 μ)
    (a : IrrepClass G) (i j : Fin a.dimension) :
    ‖⟪haarFourierAtom μ ⟨a,i,j⟩, (memLp_conj μ hf).toLp (fun g => conj (f g))⟫_ℂ‖^2 =
      (a.dimension : ℝ) * ‖fourierIrrepBlockOfFunction μ f a (EuclideanSpace.basisFun (Fin a.dimension) ℂ j) i‖^2 := by
  have hInt : Integrable f μ := hf.integrable (by norm_num)
  rw [fourierIrrepBlock_entry_of_integrable μ hInt a i j, L2.inner_def]
  have he : (∫ g, ⟪haarFourierAtom μ ⟨a,i,j⟩ g,
      (memLp_conj μ hf).toLp (fun g => conj (f g)) g⟫_ℂ ∂μ) =
      ∫ g, conj (irrepCoefficientScale a * (f g * (a.representative.matrices g).1 i j)) ∂μ := by
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℂ) (normalizedCoefficient a i j),
      (memLp_conj μ hf).coeFn_toLp] with g h₁ h₂
    change ⟪((ContinuousMap.toLp 2 μ ℂ (normalizedCoefficient a i j) : HaarL2 μ) g),
      (memLp_conj μ hf).toLp (fun g => conj (f g)) g⟫_ℂ = _
    rw [h₁, h₂, normalizedCoefficient_apply]
    simp [RCLike.inner_apply, mul_left_comm]
  rw [he, integral_conj, Complex.norm_conj, integral_const_mul, norm_mul, mul_pow, irrepCoefficientScale,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]

theorem fourierIrrepBlock_weightedEntryBessel {f : G → ℂ} (hf : MemLp f 2 μ)
    (s : Finset (IrrepClass G)) :
    ∑ a ∈ s, (a.dimension : ℝ) *
      ∑ i : Fin a.dimension, ∑ j : Fin a.dimension,
        ‖fourierIrrepBlockOfFunction μ f a (EuclideanSpace.basisFun (Fin a.dimension) ℂ j) i‖^2 ≤ ‖hf.toLp f‖^2 := by
  classical
  let S : Finset (HaarFourierIndex G) := s.sigma (fun a => Finset.univ)
  have hB := (orthonormal_haarFourierAtom μ).sum_inner_products_le
    (s := S) ((memLp_conj μ hf).toLp (fun g => conj (f g)))
  rw [norm_conj_toL2 μ hf] at hB
  simpa only [S, Finset.sum_sigma, Fintype.sum_prod_type, fourierIrrepBlock_atom_sq μ hf, Finset.mul_sum]
    using hB


section HilbertSchmidt
variable {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [CompleteSpace E] [Fintype ι] [Fintype κ]

omit [FiniteDimensional ℂ E] in
private theorem sum_sq_norm_action_eq_trace (A : E →L[ℂ] E) (b : OrthonormalBasis ι ℂ E) :
    (∑ j, ‖A (b j)‖^2) = ((LinearMap.trace ℂ E) (A.adjoint.comp A).toLinearMap).re := by
  rw [LinearMap.trace_eq_sum_inner _ b]
  change (∑ j, ‖A (b j)‖^2) = Complex.reCLM (∑ j, ⟪b j, A.adjoint (A (b j))⟫_ℂ)
  rw [map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  change ‖A (b j)‖^2 = (⟪b j, A.adjoint (A (b j))⟫_ℂ).re
  rw [A.adjoint_inner_right]
  exact norm_sq_eq_re_inner (𝕜 := ℂ) _

omit [FiniteDimensional ℂ E] in
theorem sum_sq_norm_action_change_basis (A : E →L[ℂ] E)
    (b : OrthonormalBasis ι ℂ E) (c : OrthonormalBasis κ ℂ E) :
    (∑ j, ‖A (b j)‖^2) = ∑ j, ‖A (c j)‖^2 :=
  (sum_sq_norm_action_eq_trace A b).trans (sum_sq_norm_action_eq_trace A c).symm

end HilbertSchmidt

section Slice

abbrev FourierSlice (s : Finset (IrrepClass G)) := Σ a : s, Fin a.val.dimension

variable (s : Finset (IrrepClass G))
variable (v : ∀ a : s, OrthonormalBasis (Fin a.val.dimension) ℂ (IrrepCarrier a.val))
variable (u : ∀ a : s, Fin a.val.dimension → IrrepCarrier a.val)

def sliceWeight (k : FourierSlice s) : ℝ := (k.1.val.dimension : ℝ)

def sliceFourier (f : G → ℂ) (k : FourierSlice s) : ℂ :=
  ⟪u k.1 k.2, fourierIrrepBlockOfFunction μ f k.1.val (v k.1 k.2)⟫_ℂ

omit [CompactSpace G] [IsTopologicalGroup G] [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ] in
theorem norm_sliceFourier_le {f : G → ℂ} (hf : Integrable f μ)
    (hu : ∀ a i, ‖u a i‖ ≤ 1) (k : FourierSlice s) :
    ‖sliceFourier μ s v u f k‖ ≤ ∫ x, ‖f x‖ ∂μ := by
  calc
    _ ≤ ‖u k.1 k.2‖ * ‖fourierIrrepBlockOfFunction μ f k.1.val (v k.1 k.2)‖ := norm_inner_le_norm _ _
    _ ≤ ‖fourierIrrepBlockOfFunction μ f k.1.val (v k.1 k.2)‖ := mul_le_of_le_one_left (norm_nonneg _) (hu _ _)
    _ ≤ ‖fourierIrrepBlockOfFunction μ f k.1.val‖ * ‖v k.1 k.2‖ := (fourierIrrepBlockOfFunction μ f k.1.val).le_opNorm _
    _ = ‖fourierIrrepBlockOfFunction μ f k.1.val‖ := by rw [(v k.1).orthonormal.norm_eq_one k.2, mul_one]
    _ ≤ _ := norm_fourierIrrepBlock_le_integral_norm μ _ hf

theorem sq_sum_sliceFourier_le {f : G → ℂ} (hf : MemLp f 2 μ)
    (hu : ∀ a i, ‖u a i‖ ≤ 1) :
    ∑ k, sliceWeight s k * ‖sliceFourier μ s v u f k‖^2 ≤ ‖hf.toLp f‖^2 := by
  classical
  rw [Fintype.sum_sigma]
  have he (a : s) :
      (∑ j, ‖fourierIrrepBlockOfFunction μ f a.val (v a j)‖^2) = ∑ i : Fin a.val.dimension,
        ∑ j : Fin a.val.dimension,
          ‖fourierIrrepBlockOfFunction μ f a.val (EuclideanSpace.basisFun (Fin a.val.dimension) ℂ j) i‖^2 := by
    rw [sum_sq_norm_action_change_basis _ (v a) (EuclideanSpace.basisFun _ _), Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simpa only [EuclideanSpace.basisFun_inner] using
      ((EuclideanSpace.basisFun (Fin a.val.dimension) ℂ).sum_sq_norm_inner_right
        (fourierIrrepBlockOfFunction μ f a.val (EuclideanSpace.basisFun (Fin a.val.dimension) ℂ j))).symm
  have hh := fourierIrrepBlock_weightedEntryBessel μ hf s
  have hp : (∑ a : s, (a.val.dimension : ℝ) * ∑ i : Fin a.val.dimension,
        ∑ j : Fin a.val.dimension,
          ‖fourierIrrepBlockOfFunction μ f a.val (EuclideanSpace.basisFun (Fin a.val.dimension) ℂ j) i‖^2) ≤ ‖hf.toLp f‖^2 := by
    rw [Finset.sum_subtype s (fun a => Finset.mem_coe)] at hh
    exact hh
  refine le_trans (Finset.sum_le_sum (fun a _ => ?_)) hp
  rw [← he a, Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  change (a.val.dimension : ℝ) * ‖⟪u a i, fourierIrrepBlockOfFunction μ f a.val (v a i)⟫_ℂ‖^2 ≤ _
  have h := (norm_inner_le_norm (𝕜 := ℂ) (u a i) (fourierIrrepBlockOfFunction μ f a.val (v a i))).trans
    (mul_le_of_le_one_left (norm_nonneg _) (hu a i))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2)
    (Nat.cast_nonneg a.val.dimension)

end Slice

section LpExtension
variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

omit [CompactSpace G] [IsTopologicalGroup G] [Measure.IsMulLeftInvariant μ] in
private theorem fourierIrrepBlock_norm_Lp_le (a : IrrepClass G) (f : Lp ℂ p μ) :
    ‖fourierIrrepBlockOfFunction μ f a‖ ≤ ‖f‖ := by
  calc
    _ ≤ ∫ g, ‖f g‖ ∂μ := norm_fourierIrrepBlock_le_integral_norm μ a ((Lp.memLp f).integrable (Fact.out : 1 ≤ p))
    _ = lpNorm f 1 μ := (lpNorm_one_eq_integral_norm (Lp.memLp f).aestronglyMeasurable).symm
    _ = (eLpNorm f 1 μ).toReal := rfl
    _ ≤ (eLpNorm f p μ).toReal := ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le (Fact.out : 1 ≤ p))
    _ = ‖f‖ := rfl

def fourierIrrepBlockLp (a : IrrepClass G) : Lp ℂ p μ →L[ℂ] (IrrepCarrier a →L[ℂ] IrrepCarrier a) :=
  LinearMap.mkContinuous
    { toFun := fun f => fourierIrrepBlockOfFunction μ f a
      map_add' := by
        intro f g
        have hf := (Lp.memLp f).integrable (Fact.out : 1 ≤ p)
        have hg := (Lp.memLp g).integrable (Fact.out : 1 ≤ p)
        unfold fourierIrrepBlockOfFunction
        rw [← integral_add (integrable_fourierIrrepKernel μ hf a) (integrable_fourierIrrepKernel μ hg a)]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add f g] with x hx
        change (f+g : Lp ℂ p μ) x • irrepActionCLM a x = _
        rw [hx]
        change (f x + g x) • irrepActionCLM a x = f x • irrepActionCLM a x + g x • irrepActionCLM a x
        exact add_smul (f x) (g x) (irrepActionCLM a x)
      map_smul' := by
        intro c f
        change fourierIrrepBlockOfFunction μ (c • f : Lp ℂ p μ) a = c • fourierIrrepBlockOfFunction μ f a
        unfold fourierIrrepBlockOfFunction
        rw [← integral_smul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c f] with x hx
        change (c • f : Lp ℂ p μ) x • irrepActionCLM a x = _
        rw [hx]
        change (c * f x) • irrepActionCLM a x = c • (f x • irrepActionCLM a x)
        exact mul_smul _ _ _ }
    1 (fun f => by rw [one_mul]; exact fourierIrrepBlock_norm_Lp_le μ p a f)

omit [CompactSpace G] [IsTopologicalGroup G] [Measure.IsMulLeftInvariant μ] in
theorem fourierIrrepBlockLp_toLp {f : G → ℂ} (hf : MemLp f p μ) (a : IrrepClass G) :
    fourierIrrepBlockLp μ p a (hf.toLp f) = fourierIrrepBlockOfFunction μ f a := by
  change fourierIrrepBlockOfFunction μ (hf.toLp f) a = _
  unfold fourierIrrepBlockOfFunction
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

end LpExtension

end TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic
