module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration.Kernel
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Topology.ContinuousMap.Compact

/-! # Weyl integration on the entire trace algebra

The two normalized integrals annihilate the same finite-dimensional
Casimir image. Its kernel consists only of constants, so rank-nullity
identifies that image with the mean-zero subspace in each filtration.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Matrix
open Finset MeasureTheory
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration

variable {N : ℕ}

/-- Normalized special-unitary Haar integral on continuous functions. -/
def groupMean (N : ℕ) : C(SUN N,ℂ) →L[ℂ] ℂ :=
  (show C(SUN N,ℂ) →ₗ[ℂ] ℂ from
    { toFun := fun f => ∫ g, f g ∂sunHaar N
      map_add' := fun f g => integral_add
        (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      map_smul' := fun c f => integral_smul c (fun g => f g) }).mkContinuous 1
      (fun f => by
        change ‖∫ g, f g ∂sunHaar N‖ ≤ 1*‖f‖
        simpa using norm_integral_le_of_norm_le_const (μ := sunHaar N)
          (Filter.Eventually.of_forall f.norm_coe_le_norm))

/-- Normalized Weyl-weighted integral on the native maximal torus. -/
def torusMean (N : ℕ) : C(SUN N,ℂ) →L[ℂ] ℂ :=
  (show C(SUN N,ℂ) →ₗ[ℂ] ℂ from
    { toFun := fun f => (N.factorial:ℂ)⁻¹ * ∫ t, weylWeight N t * f t.val ∂torusHaar N
      map_add' := fun f g => by
        have hi (u : C(SUN N,ℂ)) : Integrable (fun t : Torus N => weylWeight N t * u t.val)
            (torusHaar N) :=
          ((weylWeight N).continuous.mul (u.continuous.comp continuous_subtype_val))
            |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        simp only [ContinuousMap.add_apply,mul_add]
        rw [integral_add (hi f) (hi g),mul_add]
      map_smul' := fun c f => by
        simp only [ContinuousMap.smul_apply,smul_eq_mul,RingHom.id_apply]
        simp_rw [show ∀ t : Torus N, weylWeight N t * (c * f t.val) =
          c * (weylWeight N t * f t.val) from fun t => by ring]
        rw [integral_const_mul]
        ring }).mkContinuous (‖(N.factorial:ℂ)⁻¹‖ * ‖weylWeight N‖)
      (fun f => by
        change ‖(N.factorial:ℂ)⁻¹ * ∫ t, weylWeight N t * f t.val ∂torusHaar N‖ ≤ _
        rw [norm_mul,mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        simpa using norm_integral_le_of_norm_le_const (μ := torusHaar N)
          (f := fun t => weylWeight N t * f t.val)
          (Filter.Eventually.of_forall fun t => by
            rw [norm_mul]
            exact mul_le_mul ((weylWeight N).norm_coe_le_norm t) (f.norm_coe_le_norm t.val)
              (norm_nonneg _) (norm_nonneg _)))

@[simp] theorem groupMean_apply (f : C(SUN N,ℂ)) :
    groupMean N f = ∫ g, f g ∂sunHaar N := rfl

@[simp] theorem torusMean_apply (f : C(SUN N,ℂ)) :
    torusMean N f = (N.factorial:ℂ)⁻¹ * ∫ t, weylWeight N t * f t.val ∂torusHaar N := rfl

private theorem groupMean_one (N : ℕ) : groupMean N 1 = 1 := by
  simp [groupMean_apply]

private theorem torusMean_one (hN : 0 < N) : torusMean N 1 = 1 := by
  have hn : (N.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
  simp [torusMean_apply,integral_weylWeight hN,hn]

/-- Weyl integration holds on every finite-degree signed trace
polynomial subspace, with no bound on degree. -/
theorem traceSpan_means_eq (hN : 0 < N) (d : ℕ) (f : traceSpan N d) :
    groupMean N f.val = torusMean N f.val := by
  let V := traceSpan N d
  let one : V := ⟨1,one_mem_traceSpan⟩
  let L := spanLaplace hN d
  let μ := (groupMean N).toLinearMap.comp V.subtype
  let ν := (torusMean N).toLinearMap.comp V.subtype
  have hμ1 : μ one = 1 := groupMean_one N
  have hν1 : ν one = 1 := torusMean_one hN
  have one_ne : one ≠ 0 := fun h => by rw [h,map_zero] at hμ1; exact zero_ne_one hμ1
  have hμzero (x : V) : μ (L x) = 0 := integral_spanLaplace_zero hN x
  have hνzero (x : V) : ν (L x) = 0 := by
    change (N.factorial:ℂ)⁻¹ * ∫ t, (weylWeight N * torusRestrict N (L x).val) t ∂torusHaar N = 0
    rw [integral_weighted_spanLaplace_zero hN x,mul_zero]
  have hker : LinearMap.ker L ≤ ℂ ∙ one := by
    intro x hx
    obtain ⟨c,hc⟩ := spanLaplace_kernel_const hN x (LinearMap.mem_ker.mp hx)
    apply Submodule.mem_span_singleton.mpr
    refine ⟨c,Subtype.ext ?_⟩
    change c • (1 : C(SUN N,ℂ)) = x.val
    rw [hc]
    ext g
    simp
  have hkerdim : Module.finrank ℂ (LinearMap.ker L) ≤ 1 := by
    calc
      _ ≤ Module.finrank ℂ (ℂ ∙ one) := Submodule.finrank_mono hker
      _ = 1 := finrank_span_singleton one_ne
  have hμsurj : Function.Surjective μ := by
    intro c
    exact ⟨c • one,by simp [hμ1]⟩
  have hμdim : Module.finrank ℂ (LinearMap.range μ) = 1 := by
    rw [LinearMap.range_eq_top.mpr hμsurj,finrank_top,Module.finrank_self]
  have hL := L.finrank_range_add_finrank_ker
  have hμ := μ.finrank_range_add_finrank_ker
  change Module.finrank ℂ (LinearMap.range L) + Module.finrank ℂ (LinearMap.ker L) =
    Module.finrank ℂ V at hL
  rw [hμdim] at hμ
  have hle : LinearMap.range L ≤ LinearMap.ker μ := by
    rintro y ⟨x,rfl⟩
    exact LinearMap.mem_ker.mpr (hμzero x)
  have he : LinearMap.range L = LinearMap.ker μ :=
    Submodule.eq_of_le_of_finrank_le hle (by
      apply Nat.le_of_add_le_add_right (b := 1)
      calc
        _ = Module.finrank ℂ V := by rw [add_comm]; exact hμ
        _ = Module.finrank ℂ (LinearMap.range L) + Module.finrank ℂ (LinearMap.ker L) := hL.symm
        _ ≤ _ := Nat.add_le_add_left hkerdim _)
  have hmean : f - μ f • one ∈ LinearMap.ker μ := by
    apply LinearMap.mem_ker.mpr
    simp [hμ1]
  rw [← he] at hmean
  obtain ⟨x,hx⟩ := hmean
  have hh := hνzero x
  rw [hx,map_sub,map_smul,hν1,smul_eq_mul,mul_one,sub_eq_zero] at hh
  exact hh.symm

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration
