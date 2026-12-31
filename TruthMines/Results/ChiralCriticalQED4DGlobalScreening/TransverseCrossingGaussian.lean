/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.CoulombSliceAction
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.GaussianCrossingKernel
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-!
# Positive actual crossing-field Gaussian modes

A transverse gradient on the finite three-dimensional torus is
constant-free on the actual mean-zero space. Thus the native
finite-dimensional spectral theorem provides strictly positive
coefficients for its gradient energy, and the Gaussian Fourier
integral is the positive exponential of the resulting quadratic
form on each retained minor's real crossing frequency.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace BigOperators ENNReal NNReal
open TruthMines.Core.MeasureTheory.GaugeTheory

section PositiveModes

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Positive spectral coordinates of the genuine quadratic form
of any injective finite-dimensional real linear map. -/
theorem exists_positive_norm_sq_modes (d : E →L[ℝ] F) (hd : Function.Injective d) :
    ∃ (a : Fin (Module.finrank ℝ E) → ℝ)
      (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E),
      (∀ i, 0 < a i) ∧
      ∀ y, ‖d (b.repr.symm (WithLp.toLp 2 y))‖^2=∑ i, a i*(y i)^2 := by
  obtain ⟨a,b,ha,hs,hnorm⟩ := exists_nonnegative_norm_sq_modes d
  refine ⟨a,b,?_,hnorm⟩
  intro i
  apply lt_of_le_of_ne (ha i)
  intro hzero
  have hh : ‖d (b i)‖^2 = ⟪b i,d.adjoint (d (b i))⟫ :=
    d.apply_norm_sq_eq_inner_adjoint_right _
  rw [hs i,← hzero,zero_smul,inner_zero_right] at hh
  have hdeq : d (b i)=d 0 := by
    rw [map_zero]
    exact norm_eq_zero.mp ((sq_eq_zero_iff).mp hh)
  exact (b.orthonormal.ne_zero i) (hd hdeq)

end PositiveModes

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- A transverse mean-zero function with zero true gradient vanishes. -/
theorem transverseZeroMean_gradient_zero (α : Fin 4) (a : TransverseZeroMean L α)
    (ha : ∀ p, transverseGradient α a.val p=0) : a=0 := by
  let f : Site4D L → ℝ := fun x ↦ a.val (axisSliceEquiv α x).2
  have hf (μ : Fin 4) (x : Site4D L) : fwdDiff μ f x=0 := by
    obtain ⟨⟨t,u⟩,rfl⟩ := (axisSliceEquiv α).symm.surjective x
    unfold fwdDiff f
    by_cases hm : μ=α
    · subst μ
      rw [sliceSite_shift_axis,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
      exact sub_self _
    · let j : TransverseDirection α := ⟨μ,hm⟩
      change a.val (axisSliceEquiv α (shiftSite ((axisSliceEquiv α).symm (t,u)) j.val)).2 -
        a.val (axisSliceEquiv α ((axisSliceEquiv α).symm (t,u))).2 = 0
      rw [sliceSite_shift_transverse,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
      exact ha (u,j)
  have hc (u : TransverseSite L α) : a.val u=a.val 0 := by
    have h := site_function_constant_of_fwdDiff_zero f hf ((axisSliceEquiv α).symm (0,u))
      ((axisSliceEquiv α).symm (0,0))
    simpa [f] using h
  have hz : (∑ u : TransverseSite L α, a.val u)=0 := a.property
  simp_rw [hc,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hz
  have hcard : (Fintype.card (TransverseSite L α) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h0 := (mul_eq_zero.mp hz).resolve_left hcard
  apply Subtype.ext
  funext u
  exact (hc u).trans h0

abbrev TransverseEuclidean (L : Fin 4 → ℕ) (α : Fin 4) :=
  EuclideanSpace ℝ (TransverseSite L α)

def transverseEuclideanZeroMean (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (α : Fin 4) :
    Submodule ℝ (TransverseEuclidean L α) :=
  ((transverseSiteSum α).comp
    (WithLp.linearEquiv 2 ℝ (TransverseSite L α → ℝ)).toLinearMap).ker

def transverseEuclideanZeroMeanEquiv (α : Fin 4) :
    transverseEuclideanZeroMean L α ≃ₗ[ℝ] TransverseZeroMean L α where
  toFun x := ⟨WithLp.ofLp (x : TransverseEuclidean L α),x.property⟩
  invFun x := ⟨WithLp.toLp 2 x.val,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The actual transverse gradient as a real linear map. -/
def transverseGradientLinear (α : Fin 4) :
    TransverseZeroMean L α →ₗ[ℝ] SpatialSliceField L α where
  toFun a := transverseGradient α a.val
  map_add' a b := by
    funext p
    change (a.val (transverseShift α p.1 p.2)+b.val (transverseShift α p.1 p.2))-
      (a.val p.1+b.val p.1) = _
    unfold transverseGradient
    simp only [Pi.add_apply]
    ring
  map_smul' r a := by
    funext p
    change r*a.val (transverseShift α p.1 p.2)-r*a.val p.1 = r*(a.val (transverseShift α p.1 p.2)-a.val p.1)
    ring

def transverseGradientCLM (α : Fin 4) :
    transverseEuclideanZeroMean L α →L[ℝ] EuclideanSpace ℝ (TransverseLink L α) :=
  (((WithLp.linearEquiv 2 ℝ (SpatialSliceField L α)).symm.toLinearMap).comp
    ((transverseGradientLinear α).comp (transverseEuclideanZeroMeanEquiv α).toLinearMap)).toContinuousLinearMap

theorem transverseGradientCLM_injective (α : Fin 4) :
    Function.Injective (transverseGradientCLM (L := L) α) := by
  let d := transverseGradientCLM (L := L) α
  change Function.Injective d.toLinearMap
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro a ha
  have hd : d a=0 := LinearMap.mem_ker.mp ha
  have hg (p : TransverseLink L α) :
      transverseGradient α (transverseEuclideanZeroMeanEquiv α a).val p=0 := by
    exact congrArg (fun z : EuclideanSpace ℝ (TransverseLink L α) ↦ z p) hd
  apply (transverseEuclideanZeroMeanEquiv α).injective
  rw [map_zero]
  exact transverseZeroMean_gradient_zero α _ hg

abbrev CrossingModeIndex (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (α : Fin 4) :=
  Fin (Module.finrank ℝ (transverseEuclideanZeroMean L α))

/-- The actual coordinate chart for the mean-zero crossing fields. -/
def crossingModeChart (α : Fin 4)
    (b : OrthonormalBasis (CrossingModeIndex L α) ℝ (transverseEuclideanZeroMean L α)) :
    (CrossingModeIndex L α → ℝ) ≃ₗ[ℝ] TransverseZeroMean L α :=
  ((WithLp.linearEquiv 2 ℝ (CrossingModeIndex L α → ℝ)).symm.trans
    b.repr.symm.toLinearEquiv).trans (transverseEuclideanZeroMeanEquiv α)

theorem crossingGradient_positive_modes (α : Fin 4) :
    ∃ (a : CrossingModeIndex L α → ℝ)
      (b : OrthonormalBasis (CrossingModeIndex L α) ℝ (transverseEuclideanZeroMean L α)),
      (∀ i, 0<a i) ∧
      ∀ y, axialGradientEnergy α (crossingModeChart α b y).val=∑ i, a i*y i^2 := by
  obtain ⟨a,b,ha,hQ⟩ :=
    exists_positive_norm_sq_modes (transverseGradientCLM (L := L) α) (transverseGradientCLM_injective α)
  refine ⟨fun i ↦ a i/2,b,fun i ↦ div_pos (ha i) (by norm_num),?_⟩
  intro y
  have h := hQ y
  rw [EuclideanSpace.real_norm_sq_eq] at h
  change (∑ p, transverseGradient α (crossingModeChart α b y).val p^2) = _ at h
  rw [Fintype.sum_prod_type] at h
  unfold axialGradientEnergy
  rw [h,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The Fourier factor in the independent, actual positive crossing
modes. This is a genuine Gaussian integral, not an assumed
positive kernel. -/
theorem crossingMode_linear_fourier (α : Fin 4)
    (a : CrossingModeIndex L α → ℝ) (ha : ∀ i, 0<a i)
    (b : OrthonormalBasis (CrossingModeIndex L α) ℝ (transverseEuclideanZeroMean L α))
    (ℓ : TransverseZeroMean L α →ₗ[ℝ] ℝ) :
    ∃ c : ℝ, 0<c ∧
      (∫ y : CrossingModeIndex L α → ℝ,
        Complex.exp ((ℓ (crossingModeChart α b y) : ℂ)*Complex.I)
        ∂Measure.pi (fun i ↦ normalModeMeasure (a i))) = (c : ℂ) := by
  let k (i : CrossingModeIndex L α) := ℓ (crossingModeChart α b (Pi.single i 1))
  have he (y : CrossingModeIndex L α → ℝ) :
      ℓ (crossingModeChart α b y) = ∑ i, k i*y i := by
    have hy : y=(∑ i, y i • Pi.single i (1:ℝ)) := by
      funext j
      simp [Pi.single_apply,smul_eq_mul]
    nth_rw 1 [hy]
    rw [map_sum,map_sum]
    simp only [map_smul,smul_eq_mul,k]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  refine ⟨Real.exp (-(modeSumVariance a ha k : ℝ)/2),Real.exp_pos _,?_⟩
  simp_rw [he]
  rw [modeSum_fourier a ha k,Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-- Haar measure associated with the actual transverse eigenmode
chart. Haar uniqueness permits this convenient normalization of the
two crossing factors in the Coulomb coordinate decomposition. -/
def crossingHaar (α : Fin 4)
    (b : OrthonormalBasis (CrossingModeIndex L α) ℝ (transverseEuclideanZeroMean L α)) :
    Measure (TransverseZeroMean L α) :=
  Measure.map (crossingModeChart α b) volume

instance crossingHaar_isHaar (α : Fin 4)
    (b : OrthonormalBasis (CrossingModeIndex L α) ℝ (transverseEuclideanZeroMean L α)) :
    Measure.IsAddHaarMeasure (crossingHaar α b) :=
  Measure.MapLinearEquiv.isAddHaarMeasure _ (crossingModeChart α b)

private theorem crossingModeDensity_eq (α : Fin 4) (a : CrossingModeIndex L α → ℝ)
    (ha : ∀ i, 0<a i) :
    (volume : Measure (CrossingModeIndex L α → ℝ)).withDensity
      (fun y ↦ ENNReal.ofReal (Real.exp (-∑ i, a i*y i^2))) =
      ENNReal.ofReal (∏ i, normalModeMass (a i)) • Measure.pi (fun i ↦ normalModeMeasure (a i)) := by
  ext D hD
  rw [withDensity_apply _ hD,Measure.smul_apply,smul_eq_mul]
  have he := gaussian_lintegral_from_modes (MeasurableEquiv.refl (CrossingModeIndex L α → ℝ))
    (MeasurePreserving.id volume) a (fun i ↦ (ha i).le) (fun y ↦ ∑ i, a i*y i^2)
    (fun _ ↦ rfl) D hD (fun _ ↦ 1) measurable_const
  have hpre : MeasurableEquiv.refl (CrossingModeIndex L α → ℝ) ⁻¹' D = D := rfl
  simpa only [mul_one,one_mul,MeasurableEquiv.refl_apply,hpre,lintegral_const,
    Measure.restrict_apply_univ] using he

/-- Strictly positive Fourier transform of the unnormalized actual
gradient Gaussian on its genuine mean-zero crossing space. -/
theorem crossingHaar_linear_fourier (α : Fin 4) (a : CrossingModeIndex L α → ℝ) (ha : ∀ i, 0<a i)
    (b : OrthonormalBasis (CrossingModeIndex L α) ℝ (transverseEuclideanZeroMean L α))
    (hQ : ∀ y, axialGradientEnergy α (crossingModeChart α b y).val=∑ i, a i*y i^2)
    (ℓ : TransverseZeroMean L α →ₗ[ℝ] ℝ) :
    ∃ c : ℝ, 0<c ∧
      (∫ x, (Real.exp (-axialGradientEnergy α x.val) : ℂ)*Complex.exp ((ℓ x : ℂ)*Complex.I)
        ∂crossingHaar α b) = (c : ℂ) := by
  obtain ⟨c,hc,hf⟩ := crossingMode_linear_fourier α a ha b ℓ
  refine ⟨(∏ i, normalModeMass (a i))*c,mul_pos (Finset.prod_pos fun i _ ↦ normalModeMass_pos (a i)) hc,?_⟩
  let T := (crossingModeChart α b).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  change (∫ x, (Real.exp (-axialGradientEnergy α x.val) : ℂ)*Complex.exp ((ℓ x : ℂ)*Complex.I)
      ∂Measure.map T volume) = _
  rw [integral_map_equiv]
  change (∫ y, (Real.exp (-axialGradientEnergy α (crossingModeChart α b y).val) : ℂ)*
    Complex.exp ((ℓ (crossingModeChart α b y) : ℂ)*Complex.I)) = _
  simp_rw [hQ]
  have hm : Measurable (fun y : CrossingModeIndex L α → ℝ ↦ ENNReal.ofReal (Real.exp (-∑ i, a i*y i^2))) := by
    apply Measurable.ennreal_ofReal
    apply Continuous.measurable
    fun_prop
  let g := fun y : CrossingModeIndex L α → ℝ ↦ Complex.exp ((ℓ (crossingModeChart α b y) : ℂ)*Complex.I)
  have h := integral_withDensity_eq_integral_toReal_smul
    (μ := (volume : Measure (CrossingModeIndex L α → ℝ))) hm
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) g
  simp only [ENNReal.toReal_ofReal (Real.exp_nonneg _),Complex.real_smul] at h
  rw [← h,crossingModeDensity_eq α a ha,integral_smul_measure]
  simp only [ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ ↦ (normalModeMass_pos (a i)).le),
    Complex.real_smul,g,hf,Complex.ofReal_mul]

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
