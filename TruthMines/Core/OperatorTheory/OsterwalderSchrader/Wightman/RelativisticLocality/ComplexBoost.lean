module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube.Reconstruction
public import Mathlib.Analysis.Complex.Trigonometric
/-! The actual complexified Lorentz boosts, their Wick-rotated real slice, and invariance along admissible imaginary rapidity arcs. -/
open scoped BigOperators InnerProductSpace
open Complex Set Filter Function
open scoped Topology
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticLocality
local notation "C4" => Fin 4 → ℂ
def longC (u : SpatialGap) (v : C4) : ℂ := ∑ i : Fin 3,(u i:ℂ)*v i.succ
def boostC (u : SpatialGap) (z : ℂ) (v : C4) : C4 :=
  Fin.cons (Complex.cosh z*v 0+Complex.sinh z*longC u v)
    (fun i=>v i.succ+(Complex.sinh z*v 0+(Complex.cosh z-1)*longC u v)*(u i:ℂ))

theorem long_boost (u : SpatialGap) (hu : inner ℝ u u=1) (z : ℂ) (v : C4) :
    longC u (boostC u z v)=Complex.sinh z*v 0+Complex.cosh z*longC u v := by
  have hU : (∑ i : Fin 3,(u i:ℂ)*(u i:ℂ))=1 := by
    have h := hu
    rw [PiLp.inner_apply] at h
    change (∑ i : Fin 3,u i*u i)=1 at h
    exact_mod_cast h
  unfold longC boostC
  simp only [Fin.cons_succ,mul_add,Finset.sum_add_distrib]
  have h : (∑ i : Fin 3,(u i:ℂ)*((Complex.sinh z*v 0+(Complex.cosh z-1)*
      (∑ j : Fin 3,(u j:ℂ)*v j.succ))*(u i:ℂ)))=
      (Complex.sinh z*v 0+(Complex.cosh z-1)*(∑ j : Fin 3,(u j:ℂ)*v j.succ)) := by
    simp_rw [mul_left_comm (↑(u _) : ℂ),←mul_assoc, mul_assoc]
    rw [←Finset.mul_sum,hU,mul_one]
  simp only [longC]
  rw [h]
  ring

theorem boost_add (u : SpatialGap) (hu : inner ℝ u u=1) (a b : ℂ) (v : C4) :
    boostC u (a+b) v=boostC u a (boostC u b v) := by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i
  · simp only [boostC,Fin.cons_zero,Complex.cosh_add,Complex.sinh_add]
    change (Complex.cosh a*Complex.cosh b+Complex.sinh a*Complex.sinh b)*v 0+
      (Complex.sinh a*Complex.cosh b+Complex.cosh a*Complex.sinh b)*longC u v=
      Complex.cosh a*(Complex.cosh b*v 0+Complex.sinh b*longC u v)+
      Complex.sinh a*longC u (boostC u b v)
    rw [long_boost u hu]
    ring
  · change v j.succ+(Complex.sinh (a+b)*v 0+(Complex.cosh (a+b)-1)*longC u v)*(u j:ℂ)=
      (boostC u b v) j.succ+(Complex.sinh a*(boostC u b v) 0+
      (Complex.cosh a-1)*longC u (boostC u b v))*(u j:ℂ)
    rw [long_boost u hu]
    simp only [boostC,Fin.cons_zero,Fin.cons_succ,Complex.cosh_add,Complex.sinh_add]
    ring

theorem boost_zero (u : SpatialGap) (v : C4) : boostC u 0 v=v := by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i <;> simp [boostC]

theorem boost_holomorphic (u : SpatialGap) (v : C4) : Differentiable ℂ (fun z=>boostC u z v) := by
  apply differentiable_pi.2
  intro i
  refine Fin.cases ?_ (fun j=>?_) i
  · change Differentiable ℂ (fun z=>Complex.cosh z*v 0+Complex.sinh z*longC u v)
    fun_prop
  · change Differentiable ℂ (fun z=>v j.succ+(Complex.sinh z*v 0+
      (Complex.cosh z-1)*longC u v)*(u j:ℂ))
    fun_prop

def boostLinearC (u : SpatialGap) (z : ℂ) : C4 →L[ℂ] C4 :=
  ({ toFun := boostC u z
     map_add' := by
       intro v w
       have hl : longC u (v+w)=longC u v+longC u w := by
         simp [longC,Pi.add_apply,mul_add,Finset.sum_add_distrib]
       funext i
       refine Fin.cases ?_ (fun j=>?_) i <;> simp [boostC,hl,Pi.add_apply] <;> ring
     map_smul' := by
       intro c v
       have hl : longC u (c•v)=c*longC u v := by
         simp only [longC,Pi.smul_apply,smul_eq_mul,mul_left_comm _ c,←Finset.mul_sum]
       funext i
       refine Fin.cases ?_ (fun j=>?_) i <;> simp [boostC,hl,Pi.smul_apply,smul_eq_mul] <;> ring } :
    C4→ₗ[ℂ] C4).toContinuousLinearMap

theorem boost_realVec (u : SpatialGap) (hu : inner ℝ u u=1) (a : ℝ) (x : Euclidean4) :
    boostC u (a:ℂ) (fun μ=>(x μ:ℂ))=
      fun μ=>((Lorentz.boost u hu (Real.exp a) (Real.exp_pos a)).linear x μ:ℂ) := by
  have hl : longC u (fun μ=>(x μ:ℂ))=(inner ℝ u (spatialPart x):ℂ) := by
    rw [PiLp.inner_apply]
    push_cast
    simp [longC,spatialPart,real_inner_comm,mul_comm]
  funext μ
  rw [Lorentz.boost_formula]
  refine Fin.cases ?_ (fun j=>?_) μ
  · simp only [boostC,Fin.cons_zero,hl,spacetimePoint_time,←Complex.ofReal_cosh,←Complex.ofReal_sinh,
      Real.cosh_eq,Real.sinh_eq,Real.exp_neg]
    push_cast
    rfl
  · simp only [boostC,Fin.cons_succ,hl,spacetimePoint,
      TruthMines.Core.Geometry.Lorentzian.TimeSpatialCoordinates4.joinTimeSpatial4_succ,
      ←Complex.ofReal_cosh,←Complex.ofReal_sinh,Real.cosh_eq,Real.sinh_eq,Real.exp_neg,
      PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,spatialPart,
      TruthMines.Core.Geometry.Lorentzian.TimeSpatialCoordinates4.spatialProj4_apply]
    push_cast
    rfl


theorem boost_realComplex (u : SpatialGap) (hu : inner ℝ u u=1) (a : ℝ) (v : C4) :
    boostC u (a:ℂ) v=
      fun μ=>((Lorentz.boost u hu (Real.exp a) (Real.exp_pos a)).linear
        (WithLp.toLp 2 (fun ν=>(v ν).re)) μ:ℂ)+I*
        ((Lorentz.boost u hu (Real.exp a) (Real.exp_pos a)).linear
        (WithLp.toLp 2 (fun ν=>(v ν).im)) μ:ℂ) := by
  let vr : Euclidean4 := WithLp.toLp 2 (fun ν=>(v ν).re)
  let vi : Euclidean4 := WithLp.toLp 2 (fun ν=>(v ν).im)
  have h : v=(fun μ=>(vr μ:ℂ))+I • (fun μ=>(vi μ:ℂ)) := by
    funext μ
    simp [vr,vi,smul_eq_mul]
    rw [mul_comm I]
    exact (Complex.re_add_im _).symm
  change boostLinearC u (a:ℂ) v=_
  conv_lhs => rw [h,map_add,map_smul]
  change boostC u (a:ℂ) (fun μ=>(vr μ:ℂ))+I • boostC u (a:ℂ) (fun μ=>(vi μ:ℂ))=_
  rw [boost_realVec u hu,boost_realVec u hu]
  rfl

def nativeFour (r : Euclidean4) (s : ℝ) : C4 :=
  Fin.cons ((r 0:ℂ)+I*(s:ℂ)) (fun j=> (r j.succ:ℂ))

theorem long_native (u : SpatialGap) (r : Euclidean4) (s : ℝ) :
    longC u (nativeFour r s)=(inner ℝ u (spatialPart r):ℂ) := by
  rw [PiLp.inner_apply]
  push_cast
  simp [longC,nativeFour,spatialPart,mul_comm]

theorem boost_imag_native (u : SpatialGap) (r : Euclidean4) (s θ : ℝ) :
    WithLp.toLp 2 (fun μ=>(boostC u ((θ:ℂ)*I) (nativeFour r s) μ).im)=
      spacetimePoint (s*Real.cos θ + inner ℝ u (spatialPart r)*Real.sin θ)
        ((r 0*Real.sin θ)•u) := by
  ext μ
  refine Fin.cases ?_ (fun j=>?_) μ
  · change (Complex.cosh ((θ:ℂ)*I)*nativeFour r s 0+
        Complex.sinh ((θ:ℂ)*I)*longC u (nativeFour r s)).im=_
    rw [long_native,Complex.cosh_mul_I,Complex.sinh_mul_I]
    simp [nativeFour,Complex.mul_im,Complex.mul_re,Complex.cos_ofReal_re,Complex.sin_ofReal_re]
    ring
  · change (nativeFour r s j.succ+(Complex.sinh ((θ:ℂ)*I)*nativeFour r s 0+
      (Complex.cosh ((θ:ℂ)*I)-1)*longC u (nativeFour r s))*(u j:ℂ)).im=_
    rw [long_native,Complex.cosh_mul_I,Complex.sinh_mul_I]
    simp [nativeFour,Complex.mul_im,Complex.mul_re,spacetimePoint,Complex.sin_ofReal_re,mul_comm]

def wickFour (x : Euclidean4) : C4 :=
  Fin.cons (I*(x 0:ℂ)) (fun j=> (x j.succ:ℂ))

theorem boost_imag_wick (u : SpatialGap) (x : Euclidean4) (θ : ℝ) :
    boostC u ((θ:ℂ)*I) (wickFour x)=
      wickFour (spacetimePoint (x 0*Real.cos θ+inner ℝ u (spatialPart x)*Real.sin θ)
        (spatialPart x+(-x 0*Real.sin θ+(Real.cos θ-1)*inner ℝ u (spatialPart x))•u)) := by
  have hl : longC u (wickFour x)=(inner ℝ u (spatialPart x):ℂ) := by
    rw [PiLp.inner_apply]
    push_cast
    simp [longC,wickFour,spatialPart,mul_comm]
  funext μ
  refine Fin.cases ?_ (fun j=>?_) μ
  · change Complex.cosh ((θ:ℂ)*I)*wickFour x 0+
      Complex.sinh ((θ:ℂ)*I)*longC u (wickFour x)=_
    rw [hl,Complex.cosh_mul_I,Complex.sinh_mul_I]
    simp only [wickFour,Fin.cons_zero,←Complex.ofReal_cos,←Complex.ofReal_sin,spacetimePoint_time]
    push_cast
    ring
  · change wickFour x j.succ+(Complex.sinh ((θ:ℂ)*I)*wickFour x 0+
        (Complex.cosh ((θ:ℂ)*I)-1)*longC u (wickFour x))*(u j:ℂ)=_
    rw [hl,Complex.cosh_mul_I,Complex.sinh_mul_I]
    simp only [wickFour,Fin.cons_succ,Fin.cons_zero,←Complex.ofReal_cos,←Complex.ofReal_sin,
      spacetimePoint,
      TruthMines.Core.Geometry.Lorentzian.TimeSpatialCoordinates4.joinTimeSpatial4_succ,WithLp.ofLp_toLp,
      PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,spatialPart,
      TruthMines.Core.Geometry.Lorentzian.TimeSpatialCoordinates4.spatialProj4_apply]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring


def boostGaps (u : SpatialGap) (z : ℂ) {k : ℕ} (w : ComplexGaps k) : ComplexGaps k := fun i=>boostC u z (w i)

theorem boostGaps_add (u : SpatialGap) (hu : inner ℝ u u=1) (a b : ℂ) {k : ℕ} (w : ComplexGaps k) :
    boostGaps u (a+b) w=boostGaps u a (boostGaps u b w) :=
  funext fun i=>boost_add u hu a b (w i)

theorem boostGaps_real (u : SpatialGap) (hu : inner ℝ u u=1) (a : ℝ) {k : ℕ} (w : ComplexGaps k) :
    boostGaps u (a:ℂ) w=complexLorentzGaps (Lorentz.boost u hu (Real.exp a) (Real.exp_pos a)) k w := by
  funext i
  exact boost_realComplex u hu a (w i)

theorem boostGaps_zero (u : SpatialGap) {k : ℕ} (w : ComplexGaps k) : boostGaps u 0 w=w :=
  funext fun i=>boost_zero u (w i)

theorem boostGaps_holomorphic (u : SpatialGap) {k : ℕ} (w : ComplexGaps k) :
    Differentiable ℂ (fun z=>boostGaps u z w) :=
  differentiable_pi.2 fun i=>boost_holomorphic u (w i)

theorem boostGaps_admissible (u : SpatialGap) (hu : inner ℝ u u=1) {k : ℕ} (w : ComplexGaps k)
    (H : ComplexGaps k→ℂ) (hH : DifferentiableOn ℂ H (forwardTube k))
    (hCov : ∀ L z,z∈forwardTube k → H (complexLorentzGaps L k z)=H z) (θ : ℝ)
    (hw : ∀ t∈Icc (min 0 θ) (max 0 θ),boostGaps u ((t:ℂ)*I) w∈forwardTube k) :
    H (boostGaps u ((θ:ℂ)*I) w)=H w := by
  let P := fun z : ℂ=>boostGaps u z w
  let O := P ⁻¹' forwardTube k
  have hO : IsOpen O := (forwardTube_isOpen k).preimage (boostGaps_holomorphic u w).continuous
  have hz : (0:ℂ)∈O := by
    have h := hw 0 ⟨min_le_left _ _,le_max_left _ _⟩
    simpa [O,P] using h
  have hF : DifferentiableOn ℂ (H ∘ P) O := by
    intro z hz
    exact (((hH (P z) hz).differentiableAt ((forwardTube_isOpen k).mem_nhds hz)).comp z
      (boostGaps_holomorphic u w z)).differentiableWithinAt
  have hw₀ : w∈forwardTube k := by
    have h := hz
    simpa [O,P,boostGaps_zero] using h
  let C := connectedComponentIn O (0:ℂ)
  have hC₀ : (0:ℂ)∈C := mem_connectedComponentIn hz
  let path := fun t : ℝ=>(t:ℂ)*I
  have hp : Continuous path := Complex.continuous_ofReal.mul continuous_const
  let S := path '' Icc (min 0 θ) (max 0 θ)
  have hSc : IsPreconnected S :=
    (convex_Icc (min 0 θ) (max 0 θ)).isPreconnected.image _ hp.continuousOn
  have hSO : S⊆O := by rintro _ ⟨t,ht,rfl⟩; exact hw t ht
  have hS₀ : (0:ℂ)∈S := ⟨0,⟨min_le_left _ _,le_max_left _ _⟩,by simp [path]⟩
  have hSθ : (θ:ℂ)*I∈S := ⟨θ,⟨min_le_right _ _,le_max_right _ _⟩,rfl⟩
  have hCθ := hSc.subset_connectedComponentIn hS₀ hSO hSθ
  let seq (n : ℕ) : ℂ := (packetRadius n:ℂ)
  have hSeq : Tendsto seq atTop (𝓝 0) := by
    simpa only [seq,Complex.ofReal_zero,Function.comp_def] using
      (Complex.continuous_ofReal.tendsto 0).comp packetRadius_tendsto
  have hCl : (0:ℂ)∈closure ({z | (H ∘ P) z=(fun _ : ℂ=>H w) z} \ {0}) := by
    apply mem_closure_of_tendsto hSeq
    apply Eventually.of_forall
    intro n
    refine ⟨?_,?_⟩
    · change H (boostGaps u (packetRadius n:ℂ) w)=H w
      rw [boostGaps_real u hu]
      exact hCov _ _ hw₀
    · simpa only [Set.mem_singleton_iff,seq,Complex.ofReal_eq_zero] using (packetRadius_pos n).ne'
  have hEq := ((hF.analyticOnNhd hO).mono (connectedComponentIn_subset O 0)).eqOn_of_preconnected_of_mem_closure
    analyticOnNhd_const isPreconnected_connectedComponentIn hC₀ hCl hCθ
  exact hEq


/-- The diagonal complex boost is complex-linear in every spacetime gap. -/
def boostGapsCLM (k : ℕ) (u : SpatialGap) (z : ℂ) : ComplexGaps k →L[ℂ] ComplexGaps k :=
  ContinuousLinearMap.pi fun i => (boostLinearC u z).comp (ContinuousLinearMap.proj i)

theorem boostGapsCLM_apply (k : ℕ) (u : SpatialGap) (z : ℂ) (w : ComplexGaps k) :
    boostGapsCLM k u z w=boostGaps u z w := rfl

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticLocality
