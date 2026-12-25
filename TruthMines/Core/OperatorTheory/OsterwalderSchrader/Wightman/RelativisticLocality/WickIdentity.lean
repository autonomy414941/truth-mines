module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube.Reconstruction
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ComplexGerms
/-! Uniqueness from a nonempty real Wick slice in an open convex complex domain. The proof uses only ordinary one-variable holomorphic uniqueness. -/
open Set Filter Complex Function
open scoped Topology BigOperators InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ComplexGerms
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticLocality

def wickFactor (μ : Fin 4) : ℂ := if μ=0 then I else 1
private theorem wickFactor_ne (μ : Fin 4) : wickFactor μ≠0 := by
  by_cases h : μ=0 <;> simp [wickFactor,h]

def wickEmbed (k : ℕ) (r : Tuples k) : ComplexGaps k :=
  fun i μ=>wickFactor μ*(r i μ:ℂ)

private def wickCoordEquiv (k : ℕ) : ComplexCoords (k*4)≃L[ℂ]ComplexGaps k :=
  ({ toFun := fun z i μ=>wickFactor μ*z (finProdFinEquiv (i,μ))
     invFun := fun w j=>(wickFactor ((finProdFinEquiv.symm j).2))⁻¹*
       w (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
     left_inv := by
       intro z
       funext j
       simp only [Equiv.apply_symm_apply]
       rw [←mul_assoc,inv_mul_cancel₀ (wickFactor_ne _),one_mul]
       exact congrArg z ((finProdFinEquiv : (Fin k × Fin 4) ≃ Fin (k*4)).apply_symm_apply j)
     right_inv := by
       intro w
       funext i μ
       simp only [Equiv.symm_apply_apply]
       rw [←mul_assoc,mul_inv_cancel₀ (wickFactor_ne _),one_mul]
     map_add' := by
       intro z w
       funext i μ
       simp [Pi.add_apply,mul_add]
     map_smul' := by
       intro c z
       funext i μ
       simp [Pi.smul_apply,smul_eq_mul,mul_assoc,mul_comm,mul_left_comm] } :
      ComplexCoords (k*4)≃ₗ[ℂ]ComplexGaps k).toContinuousLinearEquiv

private def fromRealCoord (k : ℕ) (x : Eucl (k*4)) : Tuples k :=
  fun i=>WithLp.toLp 2 (fun μ=>x (finProdFinEquiv (i,μ)))

private def toRealCoord (k : ℕ) (r : Tuples k) : Eucl (k*4) :=
  WithLp.toLp 2 (fun j=>r (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)

private theorem from_to (k : ℕ) (r : Tuples k) : fromRealCoord k (toRealCoord k r)=r := by
  funext i
  ext μ
  change (r ((finProdFinEquiv : (Fin k × Fin 4) ≃ Fin (k*4)).symm
    (finProdFinEquiv (i,μ))).1) ((finProdFinEquiv : (Fin k × Fin 4) ≃ Fin (k*4)).symm
    (finProdFinEquiv (i,μ))).2=(r i) μ
  rw [Equiv.symm_apply_apply]

private theorem wickCoord_real (k : ℕ) (x : Eucl (k*4)) :
    wickCoordEquiv k (embedReal x)=wickEmbed k (fromRealCoord k x) := rfl

private theorem line_identity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {O : Set E} (ho : IsOpen O) (hc : Convex ℝ O) {f g : E→ℂ}
    (hf : DifferentiableOn ℂ f O) (hg : DifferentiableOn ℂ g O)
    (b d : E) (hb : b∈O) (ζ : ℂ) (hz : b+ζ•d∈O)
    (he : ∀ᶠ t : ℝ in 𝓝 0, f (b+(t:ℂ)•d)=g (b+(t:ℂ)•d)) :
    f (b+ζ•d)=g (b+ζ•d) := by
  let p := fun z : ℂ=>b+z•d
  let Ω := p ⁻¹' O
  have hp : Differentiable ℂ p := by dsimp [p]; fun_prop
  have hOpen : IsOpen Ω := ho.preimage hp.continuous
  let M : ℂ→ₗ[ℝ]E := ((LinearMap.id (R:=ℂ) (M:=ℂ)).smulRight d).restrictScalars ℝ
  have hcv : Convex ℝ Ω := (hc.translate_preimage_right b).linear_preimage M
  have h₀ : (0:ℂ)∈Ω := by simpa [Ω,p]
  have h₁ : ζ∈Ω := hz
  have hf' : DifferentiableOn ℂ (f ∘ p) Ω := by
    intro z hz
    exact (((hf (p z) hz).differentiableAt (ho.mem_nhds hz)).comp z (hp z)).differentiableWithinAt
  have hg' : DifferentiableOn ℂ (g ∘ p) Ω := by
    intro z hz
    exact (((hg (p z) hz).differentiableAt (ho.mem_nhds hz)).comp z (hp z)).differentiableWithinAt
  let s (n : ℕ) : ℂ := (packetRadius n:ℂ)
  have hS : Tendsto s atTop (𝓝 0) := by
    simpa only [s,Complex.ofReal_zero,Function.comp_def] using
      (Complex.continuous_ofReal.tendsto 0).comp packetRadius_tendsto
  have hCl : (0:ℂ)∈closure ({z | (f ∘ p) z=(g ∘ p) z} \ {0}) := by
    apply mem_closure_of_tendsto hS
    filter_upwards [packetRadius_tendsto.eventually he] with n hn
    exact ⟨hn,by simpa only [Set.mem_singleton_iff,s,Complex.ofReal_eq_zero] using (packetRadius_pos n).ne'⟩
  exact (hf'.analyticOnNhd hOpen).eqOn_of_preconnected_of_mem_closure
    (hg'.analyticOnNhd hOpen) hcv.isPreconnected h₀ hCl h₁

private theorem coord_real_identity (d : ℕ) {V : Set (ComplexCoords d)} (hV : IsOpen V)
    (hVc : Convex ℝ V) {f g : ComplexCoords d→ℂ} (hf : DifferentiableOn ℂ f V)
    (hg : DifferentiableOn ℂ g V) (he : ∀ x : Eucl d,embedReal x∈V → f (embedReal x)=g (embedReal x))
    (r₀ : Eucl d) (hr₀ : embedReal r₀∈V) : EqOn f g V := by
  let re (w : ComplexCoords d) : Eucl d := WithLp.toLp 2 (fun i=>(w i).re)
  let im (w : ComplexCoords d) : Eucl d := WithLp.toLp 2 (fun i=>(w i).im)
  have hcRe : Continuous (fun w=>embedReal (re w)) := by
    apply continuous_pi
    intro i
    exact Complex.continuous_ofReal.comp (Complex.continuous_re.comp (continuous_apply i))
  have hRe : embedReal (re (embedReal r₀))=embedReal r₀ := by funext i; simp [re,embedReal]
  have hNear : ∀ᶠ w : ComplexCoords d in 𝓝 (embedReal r₀), f w=g w := by
    have h1 := hV.mem_nhds hr₀
    have h2 : ∀ᶠ w : ComplexCoords d in 𝓝 (embedReal r₀),embedReal (re w)∈V :=
      (hcRe.tendsto _).eventually (hV.mem_nhds (hRe.symm ▸ hr₀))
    filter_upwards [h1,h2] with w hw hr
    have hI : embedReal (re w)+I•embedReal (im w)=w := by
      funext i
      change ((w i).re:ℂ)+I*((w i).im:ℂ)=w i
      rw [mul_comm I]
      exact Complex.re_add_im _
    rw [←hI]
    apply line_identity hV hVc hf hg _ _ hr I (hI.symm ▸ hw)
    have hp : Continuous (fun t : ℝ=>embedReal (re w)+(t:ℂ)•embedReal (im w)) :=
      continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
    have hh : ∀ᶠ t : ℝ in 𝓝 0,embedReal (re w)+(t:ℂ)•embedReal (im w)∈V :=
      (hp.tendsto _).eventually (hV.mem_nhds (by simpa using hr))
    filter_upwards [hh] with t ht
    have hreal : embedReal (re w)+(t:ℂ)•embedReal (im w)=embedReal (re w+t•im w) := by
      funext i
      change ((w i).re:ℂ)+(t:ℂ)*((w i).im:ℂ)=_
      simp [embedReal,re,im,Complex.ofReal_add,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    rw [hreal] at ht ⊢
    exact he _ ht
  intro w hw
  have hw' : embedReal r₀+(1:ℂ)•(w-embedReal r₀)=w := by simp
  rw [←hw']
  apply line_identity hV hVc hf hg _ _ hr₀ 1 (hw'.symm ▸ hw)
  have hp : Continuous (fun t : ℝ=>embedReal r₀+(t:ℂ)•(w-embedReal r₀)) :=
    continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
  exact (hp.tendsto 0).eventually (by simpa using hNear)

theorem wick_real_identity (k : ℕ) {O : Set (ComplexGaps k)} (ho : IsOpen O) (hc : Convex ℝ O)
    {f g : ComplexGaps k→ℂ} (hf : DifferentiableOn ℂ f O) (hg : DifferentiableOn ℂ g O)
    (he : ∀ r : Tuples k,wickEmbed k r∈O → f (wickEmbed k r)=g (wickEmbed k r))
    (r₀ : Tuples k) (hr₀ : wickEmbed k r₀∈O) :
    EqOn f g O := by
  let C := wickCoordEquiv k
  let V := C ⁻¹' O
  have hV : IsOpen V := ho.preimage C.continuous
  have hVc : Convex ℝ V := hc.linear_preimage (C.toLinearEquiv.toLinearMap.restrictScalars ℝ)
  have hF : DifferentiableOn ℂ (f ∘ C) V := by
    intro z hz
    exact (((hf (C z) hz).differentiableAt (ho.mem_nhds hz)).comp z C.differentiable.differentiableAt).differentiableWithinAt
  have hG : DifferentiableOn ℂ (g ∘ C) V := by
    intro z hz
    exact (((hg (C z) hz).differentiableAt (ho.mem_nhds hz)).comp z C.differentiable.differentiableAt).differentiableWithinAt
  let x₀ := toRealCoord k r₀
  have hx₀ : embedReal x₀∈V := by
    change C (embedReal x₀)∈O
    rw [show C (embedReal x₀)=wickEmbed k r₀ by change wickCoordEquiv k (embedReal x₀)=_; rw [wickCoord_real,from_to]]
    exact hr₀
  have hreal (x : Eucl (k*4)) (hx : embedReal x∈V) :
      (f ∘ C) (embedReal x)=(g ∘ C) (embedReal x) := by
    change f (wickCoordEquiv k (embedReal x))=g (wickCoordEquiv k (embedReal x))
    rw [wickCoord_real]
    apply he
    change wickCoordEquiv k (embedReal x)∈O at hx
    rwa [wickCoord_real] at hx
  have hEq := coord_real_identity _ hV hVc hF hG hreal x₀ hx₀
  intro w hw
  have hw' : C.symm w∈V := by change C (C.symm w)∈O; simpa
  simpa only [Function.comp_apply,ContinuousLinearEquiv.apply_symm_apply] using hEq hw'

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticLocality
