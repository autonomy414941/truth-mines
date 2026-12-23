module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeExponentialTaylorProbe

@[expose] public section

noncomputable section
open Filter Set Complex Function
open scoped SchwartzMap Topology ContDiff BigOperators

namespace OSWForwardTubeMaskedTaylor
open OSWForwardTubeExponentialJets OSWForwardTubeMaskedExponential OSWForwardTubeExponentialTaylor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In the distribution's actual test topology, the exponential
remainder after the complex-linear parameter term is quadratic.
The loss of half the exponential cone margin is uniform. -/
theorem maskedRemainder_bound {χ : E→ℂ} (hχ : χ.HasTemperateGrowth) (v : E→L[ℝ]ℂ)
    {a : ℝ} (ha : 0<a) (b : ℝ) (hdec : ∀ p∈tsupport χ, (v p).re≤b-a*‖p‖)
    (k n : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ h : E→L[ℝ]ℂ, ‖h‖≤1 → ‖h‖≤a/2 →
      ∀ p, ‖p‖^k * ‖iteratedFDeriv ℝ n (fun x=>χ x*exponentialRemainder v h x) p‖ ≤
        C*‖h‖^2 := by
  classical
  choose m A hA using hχ.2
  choose B hB hBctrl using exponentialRemainder_jet_bound v
  let D (i : ℕ) : ℝ := (n.choose i:ℝ)*max 0 (A i)*B (n-i)*Real.exp b*
    (Real.exp (a/2)*((k+m i+2).factorial:ℝ)/(a/2)^(k+m i+2))
  have hD : ∀ i, 0≤D i := by
    intro i
    dsimp [D]
    have : 0≤B (n-i) := hB _
    positivity
  let C := ∑ i∈Finset.range (n+1),D i
  have hC : 0≤ C := Finset.sum_nonneg fun i _=>hD i
  refine ⟨C,hC,fun h hh hh' p=>?_⟩
  by_cases hp : p∈tsupport χ
  · have h_exp : Real.exp ((v p).re+‖h‖*‖p‖) ≤ Real.exp b*Real.exp (-(a/2)*‖p‖) := by
      rw [←Real.exp_add]
      apply Real.exp_le_exp.mpr
      have he := mul_le_mul_of_nonneg_right hh' (norm_nonneg p)
      linarith [hdec p hp]
    have hder := norm_iteratedFDeriv_mul_le hχ.1 (exponentialRemainder_smooth v h) p (n:=n) (by simp)
    apply (mul_le_mul_of_nonneg_left hder (by positivity)).trans
    rw [Finset.mul_sum]
    dsimp only [C]
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have hAi : ‖iteratedFDeriv ℝ i χ p‖ ≤ max 0 (A i)*(1+‖p‖)^m i :=
      (hA i p).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    have hBi : ‖iteratedFDeriv ℝ (n-i) (exponentialRemainder v h) p‖ ≤
        B (n-i)*‖h‖^2*(1+‖p‖)^2*(Real.exp b*Real.exp (-(a/2)*‖p‖)) :=
      (hBctrl (n-i) h hh p).trans (mul_le_mul_of_nonneg_left h_exp (by have := hB (n-i); positivity))
    have hr : ‖p‖^k ≤ (1+‖p‖)^k := pow_le_pow_left₀ (norm_nonneg _) (by linarith) _
    calc
      _ ≤ (1+‖p‖)^k*((n.choose i:ℝ)*(max 0 (A i)*(1+‖p‖)^m i)*
          (B (n-i)*‖h‖^2*(1+‖p‖)^2*(Real.exp b*Real.exp (-(a/2)*‖p‖)))) := by
        have := hB (n-i)
        gcongr
      _ = ((n.choose i:ℝ)*max 0 (A i)*B (n-i)*Real.exp b*‖h‖^2)*
          ((1+‖p‖)^(k+m i+2)*Real.exp (-(a/2)*‖p‖)) := by simp only [pow_add]; ring
      _ ≤ D i*‖h‖^2 := by
        have hb : 0≤(n.choose i:ℝ)*max 0 (A i)*B (n-i)*Real.exp b*‖h‖^2 := by
          have := hB (n-i); positivity
        exact (mul_le_mul_of_nonneg_left
          (shifted_power_exp_decay (show 0<a/2 by positivity) _ (norm_nonneg p)) hb).trans_eq
          (by dsimp [D]; ring)
  · have hU : ∀ᶠ x : E in 𝓝 p, x∉tsupport χ :=
      (isClosed_tsupport χ).isOpen_compl.mem_nhds hp
    have he : (fun x=>χ x*exponentialRemainder v h x)=ᶠ[𝓝 p] (fun _=>0) :=
      hU.mono fun x hx=>show χ x*exponentialRemainder v h x=0 by
        rw [image_eq_zero_of_notMem_tsupport hx,zero_mul]
    rw [(he.iteratedFDeriv (𝕜:=ℝ) n).eq_of_nhds]
    simp [iteratedFDeriv_fun_zero]
    exact mul_nonneg hC (sq_nonneg _)

end OSWForwardTubeMaskedTaylor
