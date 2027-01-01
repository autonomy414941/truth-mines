module

public import TruthMines.Core.MeasureTheory.GaugeTheory.ContinuousSlabIntegralKernel
public import Mathlib.Topology.UniformSpace.Dini

/-! # Powers of actual continuous integral kernels

The convolution uses the original finite measure and acts on the ordinary
Haar L² Hilbert space. The signed and positive powers are compared
pointwise before any trace is taken. -/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Results.YangMills4DMassGap.HighMoment

open TruthMines.Core.MeasureTheory.GaugeTheory.ContinuousSlabIntegralKernel
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

noncomputable section

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

theorem continuous_cintegral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] : Continuous (fun f : C(X,F)=>∫ x,f x ∂μ) := by
  have he : (fun f : C(X,F)=>∫ x,f x ∂μ) =
      (fun u : Lp F 1 μ=>∫ x,u x ∂μ) ∘ ContinuousMap.toLp 1 μ ℝ := by
    funext f
    exact (integral_congr_ae (ContinuousMap.coeFn_toLp (p:=1) μ (𝕜:=ℝ) f)).symm
  rw [he]
  exact continuous_integral.comp (ContinuousMap.toLp 1 μ ℝ).continuous

/-- One actual integrated intermediate spatial slice. -/
def kernelConvolve (K L : C(X×X,ℂ)) : C(X×X,ℂ) := by
  let F (z : X×X) : C(X,ℂ) := ⟨fun y=>K (z.1,y)*L (y,z.2),by fun_prop⟩
  have hF : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : (X×X)×X=>K (z.1.1,z.2)*L (z.2,z.1.2))
    fun_prop
  exact ⟨fun z=>∫ y,K (z.1,y)*L (y,z.2) ∂μ,(continuous_cintegral μ).comp hF⟩

@[simp] theorem kernelConvolve_apply (K L : C(X×X,ℂ)) (x z : X) :
    kernelConvolve μ K L (x,z)=∫ y,K (x,y)*L (y,z) ∂μ := rfl

omit [SecondCountableTopology X] in
private theorem kernelToContinuous_toLp (K : C(X×X,ℂ)) (f : C(X,ℂ)) (x : X) :
    kernelToContinuous μ K (ContinuousMap.toLp 2 μ ℂ f) x =
      ∫ y,K (x,y)*f y ∂μ := by
  rw [kernelToContinuous_apply]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p:=2) μ (𝕜:=ℂ) f] with y hy
  rw [hy]

omit [SecondCountableTopology X] in
private theorem compact_integrable {F : Type*} [NormedAddCommGroup F] (f : X→F)
    (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

section Multiplication
variable [T2Space X] [μ.WeaklyRegular]

/-- Actual operator multiplication agrees with integration of the intermediate
point. Dense continuous inputs suffice, after an ordinary compact Fubini
calculation; no trace-class assumption is used here. -/
theorem kernelToL2_convolve (K L : C(X×X,ℂ)) :
    kernelToL2 μ (kernelConvolve μ K L)=kernelToL2 μ K*kernelToL2 μ L := by
  let E := Lp ℂ (2:ℝ≥0∞) μ
  have hd : DenseRange (ContinuousMap.toLp 2 μ ℂ : C(X,ℂ)→L[ℂ]E) :=
    ContinuousMap.toLp_denseRange ℂ μ ℂ (by norm_num)
  apply ContinuousLinearMap.ext
  intro f
  have he : (kernelToL2 μ (kernelConvolve μ K L) : E→E)=
      (kernelToL2 μ K*kernelToL2 μ L : E→L[ℂ]E) := by
    apply hd.equalizer (kernelToL2 μ _).continuous (kernelToL2 μ K*kernelToL2 μ L).continuous
    funext g
    change ContinuousMap.toLp 2 μ ℂ (kernelToContinuous μ (kernelConvolve μ K L)
      (ContinuousMap.toLp 2 μ ℂ g)) =
      ContinuousMap.toLp 2 μ ℂ (kernelToContinuous μ K
        (ContinuousMap.toLp 2 μ ℂ (kernelToContinuous μ L (ContinuousMap.toLp 2 μ ℂ g))))
    apply congrArg (ContinuousMap.toLp 2 μ ℂ)
    ext x
    rw [kernelToContinuous_toLp,kernelToContinuous_toLp]
    simp_rw [kernelConvolve_apply,kernelToContinuous_toLp]
    have hc : Continuous (fun q : X×X=>K (x,q.1)*L (q.1,q.2)*g q.2) := by fun_prop
    have hInt : Integrable (fun q : X×X=>K (x,q.1)*L (q.1,q.2)*g q.2) (μ.prod μ) :=
      hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc
      _ = ∫ z,∫ y,K (x,y)*L (y,z)*g z ∂μ ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun z=> (integral_mul_const _ _).symm
      _ = ∫ y,∫ z,K (x,y)*L (y,z)*g z ∂μ ∂μ :=
        (integral_integral_swap hInt).symm
      _ = _ := by
        apply integral_congr_ae
        refine Eventually.of_forall fun y=>?_
        change (∫ z,K (x,y)*L (y,z)*g z ∂μ)=K (x,y)*(∫ z,L (y,z)*g z ∂μ)
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact Eventually.of_forall fun z=>mul_assoc _ _ _
  exact congrFun he f

end Multiplication

/-- Positive powers of a kernel; index n represents the n+1 power. There is
no artificial continuous identity (Dirac) kernel. -/
def kernelPower (K : C(X×X,ℂ)) : ℕ→C(X×X,ℂ)
  | 0=>K
  | n+1=>kernelConvolve μ K (kernelPower K n)

@[simp] theorem kernelPower_zero (K : C(X×X,ℂ)) : kernelPower μ K 0=K := rfl

@[simp] theorem kernelPower_succ (K : C(X×X,ℂ)) (n : ℕ) :
    kernelPower μ K (n+1)=kernelConvolve μ K (kernelPower μ K n) := rfl

section MultiplicationPower
variable [T2Space X] [μ.WeaklyRegular]

theorem kernelToL2_power (K : C(X×X,ℂ)) (n : ℕ) :
    kernelToL2 μ (kernelPower μ K n) = (kernelToL2 μ K)^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [kernelPower_succ,kernelToL2_convolve,ih,pow_succ' _ (n+1)]

end MultiplicationPower

theorem kernelPower_rightInvariant (K : C(X×X,ℂ)) (g : X→X)
    (hg : ∀ x y,K (x,g y)=K (x,y)) (n : ℕ) (x y : X) :
    kernelPower μ K n (x,g y)=kernelPower μ K n (x,y) := by
  induction n generalizing x y with
  | zero => exact hg x y
  | succ n ih =>
    simp only [kernelPower_succ,kernelConvolve_apply]
    apply integral_congr_ae
    exact Eventually.of_forall fun z=> by
      change K (x,z)*kernelPower μ K n (z,g y)=K (x,z)*kernelPower μ K n (z,y)
      rw [ih z y]

/-- The unmarked kernel is real and nonnegative pointwise. -/
def NonnegativeKernel (K : C(X×X,ℂ)) : Prop :=
  ∀ z,K z=((K z).re:ℂ) ∧ 0≤(K z).re

theorem nonnegative_convolve {K L : C(X×X,ℂ)} (hK : NonnegativeKernel K)
    (hL : NonnegativeKernel L) : NonnegativeKernel (kernelConvolve μ K L) := by
  rintro ⟨x,y⟩
  have h : kernelConvolve μ K L (x,y) =
      ((∫ z,(K (x,z)).re*(L (z,y)).re ∂μ):ℝ) := by
    rw [kernelConvolve_apply,← integral_complex_ofReal]
    apply integral_congr_ae
    exact Eventually.of_forall fun z=>by
      change K (x,z)*L (z,y)=((K (x,z)).re*(L (z,y)).re:ℝ)
      rw [Complex.ofReal_mul]
      exact congrArg₂ (·*·) (hK _).1 (hL _).1
  rw [h,Complex.ofReal_re]
  exact ⟨rfl,integral_nonneg fun z=>mul_nonneg (hK _).2 (hL _).2⟩

theorem kernelPower_nonnegative {K : C(X×X,ℂ)} (hK : NonnegativeKernel K) (n : ℕ) :
    NonnegativeKernel (kernelPower μ K n) := by
  induction n with
  | zero => exact hK
  | succ n ih => exact nonnegative_convolve μ hK ih

theorem kernelPower_dominated (J K : C(X×X,ℂ)) (R : ℝ) (hR : 0≤R)
    (hK : NonnegativeKernel K) (h : ∀ z,‖J z‖≤R*(K z).re) (n : ℕ) (z : X×X) :
    ‖kernelPower μ J n z‖≤R^(n+1)*(kernelPower μ K n z).re := by
  induction n generalizing z with
  | zero => simpa using h z
  | succ n ih =>
    rcases z with ⟨x,y⟩
    have hN := kernelPower_nonnegative μ hK n
    have hInt : Integrable (fun t=>‖J (x,t)*kernelPower μ J n (t,y)‖) μ :=
      compact_integrable μ _ (by fun_prop)
    have hInt' : Integrable (fun t=>R^(n+2)*((K (x,t)).re*(kernelPower μ K n (t,y)).re)) μ :=
      compact_integrable μ _ (by fun_prop)
    rw [kernelPower_succ,kernelConvolve_apply]
    calc
      _ ≤ ∫ t,‖J (x,t)*kernelPower μ J n (t,y)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ t,R^(n+2)*((K (x,t)).re*(kernelPower μ K n (t,y)).re) ∂μ := by
        apply integral_mono hInt hInt'
        intro t
        change ‖J (x,t)*kernelPower μ J n (t,y)‖ ≤
          R^(n+2)*((K (x,t)).re*(kernelPower μ K n (t,y)).re)
        rw [norm_mul]
        calc
          _ ≤ (R*(K (x,t)).re)*(R^(n+1)*(kernelPower μ K n (t,y)).re) :=
            mul_le_mul (h _) (ih _) (norm_nonneg _) (mul_nonneg hR (hK _).2)
          _ = _ := by rw [pow_succ' R (n+1)]; ring
      _ = _ := by
        have hc : Continuous (fun t=> K (x,t)*kernelPower μ K n (t,y)) := by fun_prop
        have he : (∫ t,K (x,t)*kernelPower μ K n (t,y) ∂μ).re =
            ∫ t,(K (x,t)*kernelPower μ K n (t,y)).re ∂μ :=
          (integral_re (compact_integrable μ _ hc)).symm
        rw [integral_const_mul,kernelPower_succ,kernelConvolve_apply,he]
        congr 1
        apply integral_congr_ae
        exact Eventually.of_forall fun t=>by
          change (K (x,t)).re*(kernelPower μ K n (t,y)).re =
            (K (x,t)*kernelPower μ K n (t,y)).re
          have hz : (K (x,t)).im=0 := by nth_rw 1 [(hK (x,t)).1]; simp
          simp [Complex.mul_re,hz]

end
end TruthMines.Results.YangMills4DMassGap.HighMoment

