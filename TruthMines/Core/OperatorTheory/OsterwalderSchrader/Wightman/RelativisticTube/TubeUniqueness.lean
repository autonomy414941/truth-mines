module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube.TubeCovariance
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-! The full forward tube is convex. A holomorphic continuation of its
native imaginary-time slices is unique by a genuine complex affine
line from the native slice to any complex point. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter Complex Function
open scoped Topology BigOperators ContDiff SchwartzMap InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube

theorem openForwardCone_convex : Convex ℝ openForwardCone := by
  intro p hp q hq a b ha hb hab
  change ‖spatialPart p‖<p 0 at hp
  change ‖spatialPart q‖<q 0 at hq
  change ‖spatialPart (a•p+b•q)‖<(a•p+b•q) 0
  rw [spatialPart_add,spatialPart_smul,spatialPart_smul]
  calc
    _ ≤ ‖a • spatialPart p‖+‖b • spatialPart q‖ := norm_add_le _ _
    _ = a*‖spatialPart p‖+b*‖spatialPart q‖ := by
      simp [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]
    _ < _ := by
      change a*‖spatialPart p‖+b*‖spatialPart q‖<a*p 0+b*q 0
      rcases ha.eq_or_lt with h₀ | h₀
      · have hb₁ : 0<b := by linarith
        rw [←h₀,zero_mul,zero_add,zero_mul,zero_add]
        exact mul_lt_mul_of_pos_left hq hb₁
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hp h₀) (mul_le_mul_of_nonneg_left hq.le hb)

theorem forwardTube_convex (k : ℕ) : Convex ℝ (forwardTube k) := by
  rw [show forwardTube k=⋂ i : Fin k,(gapImCLM k i)⁻¹' openForwardCone from by
    ext w; simp [forwardTube]]
  exact convex_iInter fun i=>openForwardCone_convex.linear_preimage (gapImCLM k i).toLinearMap

/-- Equality of holomorphic functions on every native real-gap slice
at unit imaginary-time heights determines them on the entire forward
tube. No unproved several-complex-variable identity principle is needed. -/
theorem forwardTube_unique (k : ℕ) {f g : ComplexGaps k→ℂ}
    (hf : DifferentiableOn ℂ f (forwardTube k)) (hg : DifferentiableOn ℂ g (forwardTube k))
    (he : ∀ r : Tuples k,f (nativeSliceGaps k (fun _=>1) r)=g (nativeSliceGaps k (fun _=>1) r)) :
    EqOn f g (forwardTube k) := by
  intro w hw
  let r := gapRe w
  let v := fun i : Fin k=>gapIm w i-spacetimePoint 1 0
  let b := nativeSliceGaps k (fun _=>1) r
  let d := realGaps k v
  let p := fun z : ℂ=>b+z•d
  let Ω := p ⁻¹'forwardTube k
  have hOpen : IsOpen Ω := (forwardTube_isOpen k).preimage (continuous_const.add (continuous_id.smul continuous_const))
  let M : ℂ→ₗ[ℝ]ComplexGaps k :=
    ((LinearMap.id (R:=ℂ) (M:=ℂ)).smulRight d).restrictScalars ℝ
  have hcv : Convex ℝ Ω :=
    ((forwardTube_convex k).translate_preimage_right b).linear_preimage M
  have hreal (a : ℝ) : p (a:ℂ)=nativeSliceGaps k (fun _=>1) (r+a•v) := by
    funext i μ
    simp only [p,b,d,nativeSliceGaps,realGaps,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,Complex.ofReal_add,PiLp.add_apply,PiLp.smul_apply]
    push_cast
    ring
  have hI : p I=w := by
    funext i μ
    refine Fin.cases ?_ (fun j=>?_) μ
    · simp [p,b,d,r,v,nativeSliceGaps,heightGaps,realGaps,gapIm,gapRe,smul_eq_mul]
      have h := Complex.re_add_im (w i 0)
      linear_combination h
    · simp [p,b,d,r,v,nativeSliceGaps,heightGaps,realGaps,gapIm,gapRe,spacetimePoint,smul_eq_mul]
      rw [mul_comm I]
      exact Complex.re_add_im _
  have h₀ : (0:ℂ)∈Ω := by
    change p 0∈forwardTube k
    simp [p,b,nativeSliceGaps_mem]
  have h₁ : I∈Ω := by change p I∈forwardTube k; rwa [hI]
  have hp : Differentiable ℂ p := by dsimp [p]; fun_prop
  have hf' : DifferentiableOn ℂ (f ∘ p) Ω := by
    intro z hz
    exact (((hf (p z) hz).differentiableAt ((forwardTube_isOpen k).mem_nhds hz)).comp z
      (hp z)).differentiableWithinAt
  have hg' : DifferentiableOn ℂ (g ∘ p) Ω := by
    intro z hz
    exact (((hg (p z) hz).differentiableAt ((forwardTube_isOpen k).mem_nhds hz)).comp z
      (hp z)).differentiableWithinAt
  let s (n : ℕ) : ℂ := (packetRadius n:ℂ)
  have hS : Tendsto s atTop (𝓝 0) := by
    simpa only [s,Complex.ofReal_zero,Function.comp_def] using
      (Complex.continuous_ofReal.tendsto 0).comp packetRadius_tendsto
  have hCl : (0:ℂ)∈closure ({z | (f ∘ p) z=(g ∘ p) z} \ {0}) := by
    apply mem_closure_of_tendsto hS
    apply Eventually.of_forall
    intro n
    refine ⟨?_,?_⟩
    · change f (p (s n))=g (p (s n))
      rw [hreal]
      exact he _
    · simpa only [Set.mem_singleton_iff,s,Complex.ofReal_eq_zero] using (packetRadius_pos n).ne'
  have hx := (hf'.analyticOnNhd hOpen).eqOn_of_preconnected_of_mem_closure
    (hg'.analyticOnNhd hOpen) hcv.isPreconnected h₀ hCl h₁
  simpa only [Function.comp_apply,hI] using hx

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube
