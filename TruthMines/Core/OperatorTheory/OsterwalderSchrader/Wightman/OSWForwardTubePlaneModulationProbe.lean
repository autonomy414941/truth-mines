module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeAnalyticPairingProbe
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeSchwartzFeaturesProbe

@[expose] public section

noncomputable section
open Set Filter MeasureTheory Complex
open scoped SchwartzMap Topology ContDiff BigOperators FourierTransform
open OSWForwardTubeMaskedExponential OSWForwardTubeExponentialJets OSWForwardTubeSchwartzFeatures

namespace OSWForwardTubePlaneModulation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The actual inverse-Fourier phase in real Euclidean momentum
coordinates. Its norm is controlled by a fixed continuous linear map. -/
def planeMode : E→L[ℝ] (E→L[ℝ]ℂ) :=
  ((((2*Real.pi:ℝ):ℂ)*Complex.I):ℂ) •
    ((ContinuousLinearMap.compL ℝ E ℝ ℂ Complex.ofRealCLM).comp (innerSL ℝ))

@[simp] theorem planeMode_apply (x p : E) :
    planeMode x p = ((2*Real.pi*inner ℝ x p:ℝ):ℂ)*Complex.I := by
  simp [planeMode,Complex.ofReal_mul]; ring

theorem planeMode_re (x p : E) : (planeMode x p).re=0 := by
  rw [planeMode_apply,Complex.mul_re]
  simp

theorem planeWave_temperate (x : E) : (fun p : E=>Complex.exp (planeMode x p)).HasTemperateGrowth := by
  refine ⟨(planeMode x).contDiff.cexp,fun n=>⟨0,‖planeMode x‖^n,fun p=>?_⟩⟩
  simpa only [planeMode_re,Real.exp_zero,one_mul,pow_zero,mul_one] using
    iteratedFDeriv_linear_exp_norm (planeMode x) n p

def planeModulate (x : E) (f : 𝓢(E,ℂ)) : 𝓢(E,ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun p=>Complex.exp (planeMode x p)) f

@[simp] theorem planeModulate_apply (x p : E) (f : 𝓢(E,ℂ)) :
    planeModulate x f p=Complex.exp (planeMode x p)*f p :=
  SchwartzMap.smulLeftCLM_apply_apply (planeWave_temperate x) f p

/-- Uniform polynomial growth of the entire finite Schwartz jet in
the real spacetime position. The exponent is exactly the derivative
order; no uniform bound in position is erroneously assumed. -/
theorem planeModulate_weightedJet_bound (f : 𝓢(E,ℂ)) (k n : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ x : E, ‖weightedJet k n (planeModulate x f)‖≤C*(1+‖x‖)^n := by
  let A (i : ℕ) := SchwartzMap.seminorm ℂ k i f
  let D : ℝ := ‖(planeMode : E→L[ℝ] (E→L[ℝ]ℂ))‖
  have hA (i : ℕ) : 0≤A i := apply_nonneg _ _
  have hD : 0≤D := norm_nonneg (planeMode : E→L[ℝ] (E→L[ℝ]ℂ))
  let B (i : ℕ) := (n.choose i:ℝ)*A i*D^(n-i)
  let C := ∑ i∈Finset.range (n+1),B i
  have hB (i : ℕ) : 0≤B i := by
    have := hA i
    dsimp [B]; positivity
  have hC : 0≤C := Finset.sum_nonneg fun i _=>hB i
  refine ⟨C,hC,fun x=>?_⟩
  apply (BoundedContinuousFunction.norm_le (mul_nonneg hC (by positivity))).2
  intro p
  rw [weightedJet_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg p) k)]
  have e : (planeModulate x f:E→ℂ)=(fun y=>f y*Complex.exp (planeMode x y)) :=
    funext fun y=>by rw [planeModulate_apply,mul_comm]
  rw [e]
  have he := norm_iteratedFDeriv_mul_le f.smooth' (planeMode x).contDiff.cexp p (n:=n) (by simp)
  apply (mul_le_mul_of_nonneg_left he (by positivity)).trans
  rw [Finset.mul_sum]
  dsimp only [C]
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hA' : ‖p‖^k*‖iteratedFDeriv ℝ i (f:E→ℂ) p‖≤A i := SchwartzMap.le_seminorm ℂ k i f p
  have him := (iteratedFDeriv_linear_exp_norm (planeMode x) (n-i) p).trans
    (by simp only [planeMode_re,Real.exp_zero,one_mul]; exact
      pow_le_pow_left₀ (norm_nonneg _) ((planeMode : E→L[ℝ] (E→L[ℝ]ℂ)).le_opNorm x) _)
  have him' : ‖iteratedFDeriv ℝ (n-i) (fun p=>Complex.exp (planeMode x p)) p‖≤D^(n-i)*(1+‖x‖)^n := by
    refine him.trans ?_
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (pow_le_pow_left₀ (norm_nonneg x) (by linarith) _).trans
      (pow_le_pow_right₀ (by linarith [norm_nonneg x]) (Nat.sub_le _ _))
  calc
    _ = (n.choose i:ℝ)*(‖p‖^k*‖iteratedFDeriv ℝ i (f:E→ℂ) p‖)*
          ‖iteratedFDeriv ℝ (n-i) (fun p=>Complex.exp (planeMode x p)) p‖ := by
      change _ = (n.choose i:ℝ)*(‖p‖^k*‖iteratedFDeriv ℝ i f.toFun p‖)*
        ‖iteratedFDeriv ℝ (n-i) (fun p=>Complex.exp (planeMode x p)) p‖
      ring
    _ ≤ ((n.choose i:ℝ)*A i)*(D^(n-i)*(1+‖x‖)^n) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hA' (by positivity)) him' (norm_nonneg _) (by have := hA i; positivity)
    _ = _ := by dsimp [B]; ring

end OSWForwardTubePlaneModulation
