import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeExponentialJetsProbe

noncomputable section
open Filter Set Complex Function
open scoped Topology ContDiff SchwartzMap BigOperators

namespace OSWForwardTubeMaskedExponential
open OSWForwardTubeExponentialJets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem iteratedFDeriv_of_off_tsupport {f : E→ℂ} {p : E} (hp : p∉tsupport f) (n : ℕ) :
    iteratedFDeriv ℝ n f p = 0 := by
  have hU : ∀ᶠ x in 𝓝 p, x∉tsupport f :=
    (isClosed_tsupport f).isOpen_compl.mem_nhds hp
  have he : f =ᶠ[𝓝 p] (fun _=>0) :=
    hU.mono fun _ hx=> image_eq_zero_of_notMem_tsupport hx
  rw [(he.iteratedFDeriv (𝕜:=ℝ) n).eq_of_nhds]
  simp

/-- Uniform control of all the real Schwartz seminorms of a masked
Fourier–Laplace exponential in a whole bounded neighborhood of a tube
point. The real part must decay only on the closed cutoff support. -/
theorem maskedExponential_uniform_bound {χ : E→ℂ} (hχ : χ.HasTemperateGrowth)
    {a : ℝ} (ha : 0<a) (b : ℝ) (V : ℝ) (hV : 0≤V) (k n : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ v : E→L[ℝ]ℂ, ‖v‖≤V →
      (∀ p∈tsupport χ, (v p).re≤ b-a*‖p‖) →
      ∀ p, ‖p‖^k*‖iteratedFDeriv ℝ n (fun x=>χ x*Complex.exp (v x)) p‖ ≤ C := by
  classical
  choose m A hA using hχ.2
  let B (i : ℕ) : ℝ := (n.choose i:ℝ)*(max 0 (A i))*V^(n-i)*Real.exp b*
    (Real.exp a*((k+m i).factorial:ℝ)/a^(k+m i))
  let C := ∑ i ∈ Finset.range (n+1), B i
  have hB : ∀ i, 0≤ B i := fun i=> by
    dsimp [B]
    positivity
  have hC : 0≤C := Finset.sum_nonneg fun i _=> hB i
  refine ⟨C,hC,fun v hv hdec p=>?_⟩
  by_cases hp : p∈tsupport χ
  · have h_exp : Real.exp (v p).re ≤ Real.exp b*Real.exp (-a*‖p‖) := by
      rw [←Real.exp_add]
      exact Real.exp_le_exp.mpr (by simpa only [sub_eq_add_neg,neg_mul] using hdec p hp)
    have hs : ContDiff ℝ ∞ (fun x=>Complex.exp (v x)) := v.contDiff.cexp
    have hder := norm_iteratedFDeriv_mul_le hχ.1 hs p (n:=n) (by simp)
    apply (mul_le_mul_of_nonneg_left hder (by positivity)).trans
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hAi : ‖iteratedFDeriv ℝ i χ p‖ ≤ max 0 (A i)*(1+‖p‖)^m i :=
      (hA i p).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    have hvpow : ‖v‖^(n-i) ≤ V^(n-i) :=
      pow_le_pow_left₀ (norm_nonneg _) hv _
    have hde : ‖iteratedFDeriv ℝ (n-i) (fun x=>Complex.exp (v x)) p‖ ≤
        (Real.exp b*Real.exp (-a*‖p‖))*V^(n-i) :=
      (iteratedFDeriv_linear_exp_norm v _ p).trans
        (mul_le_mul h_exp hvpow (by positivity) (by positivity))
    have hr : ‖p‖^k ≤ (1+‖p‖)^k :=
      pow_le_pow_left₀ (norm_nonneg _) (by linarith) _
    calc
      _ ≤ (1+‖p‖)^k*((n.choose i:ℝ)*(max 0 (A i)*(1+‖p‖)^m i)*
          ((Real.exp b*Real.exp (-a*‖p‖))*V^(n-i))) := by gcongr
      _ = ((n.choose i:ℝ)*max 0 (A i)*V^(n-i)*Real.exp b)*
          ((1+‖p‖)^(k+m i)*Real.exp (-a*‖p‖)) := by rw [pow_add]; ring
      _ ≤ B i := mul_le_mul_of_nonneg_left
        (shifted_power_exp_decay ha _ (norm_nonneg _)) (by positivity)
  · have hsub : tsupport (fun x=>χ x*Complex.exp (v x)) ⊆ tsupport χ := by
      apply closure_minimal _ (isClosed_tsupport χ)
      intro x hx
      by_contra hw
      exact hx (show χ x*Complex.exp (v x)=0 by rw [image_eq_zero_of_notMem_tsupport hw,zero_mul])
    rw [iteratedFDeriv_of_off_tsupport (fun he=>hp (hsub he)),norm_zero,mul_zero]
    exact hC

/-- Actual Schwartz test used to evaluate a supported distribution at
a complex spacetime point. -/
def maskedExponential {χ : E→ℂ} (hχ : χ.HasTemperateGrowth) (v : E→L[ℝ]ℂ)
    {a : ℝ} (ha : 0<a) (b : ℝ) (hdec : ∀ p∈tsupport χ, (v p).re≤ b-a*‖p‖) :
    𝓢(E,ℂ) where
  toFun p := χ p*Complex.exp (v p)
  smooth' := hχ.1.mul v.contDiff.cexp
  decay' k n := by
    obtain ⟨C,_,hC⟩ := maskedExponential_uniform_bound hχ ha b ‖v‖ (norm_nonneg _) k n
    exact ⟨C,hC v le_rfl hdec⟩

@[simp] theorem maskedExponential_apply {χ : E→ℂ} (hχ : χ.HasTemperateGrowth) (v : E→L[ℝ]ℂ)
    {a : ℝ} (ha : 0<a) (b : ℝ) (hdec : ∀ p∈tsupport χ, (v p).re≤ b-a*‖p‖) (p : E) :
    maskedExponential hχ v ha b hdec p=χ p*Complex.exp (v p) := rfl

#print axioms maskedExponential_uniform_bound
#print axioms maskedExponential
end OSWForwardTubeMaskedExponential
