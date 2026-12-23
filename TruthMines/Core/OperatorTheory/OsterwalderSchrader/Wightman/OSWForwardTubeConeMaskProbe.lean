import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubePolarMarginProbe
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
open Filter Set Function Complex
open scoped Topology ContDiff

namespace OSWForwardTubeConeMask

private theorem smoothTransition_deriv_bound (n : ℕ) :
    ∃ C : ℝ, ∀ x : ℝ, ‖iteratedFDeriv ℝ n Real.smoothTransition x‖≤ C := by
  by_cases hn : n=0
  · subst n
    refine ⟨1,fun x=>?_⟩
    rw [norm_iteratedFDeriv_zero,Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  · let K := Icc (0:ℝ) 1
    have hK : IsCompact K := isCompact_Icc
    have hNE : K.Nonempty := ⟨0,le_rfl,zero_le_one⟩
    have hd : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
    have hC : Continuous (fun x : ℝ=>‖iteratedFDeriv ℝ n Real.smoothTransition x‖) :=
      (hd.continuous_iteratedFDeriv (by simp)).norm
    obtain ⟨p,hp,hm⟩ := hK.exists_isMaxOn hNE hC.continuousOn
    refine ⟨‖iteratedFDeriv ℝ n Real.smoothTransition p‖,fun x=>?_⟩
    by_cases hx : x∈K
    · exact hm hx
    · have ez : iteratedFDeriv ℝ n Real.smoothTransition x=0 := by
        by_cases hx₀ : x<0
        · have hm : ∀ᶠ t : ℝ in 𝓝 x, t<0 := Iio_mem_nhds hx₀
          have he : Real.smoothTransition =ᶠ[𝓝 x] (fun _=>0) :=
            hm.mono fun t ht=> Real.smoothTransition.zero_of_nonpos ht.le
          rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜:=ℝ) he n).eq_of_nhds,
            iteratedFDeriv_const_of_ne hn] <;> rfl
        · have hx₁ : 1< x := lt_of_not_ge fun h=> hx ⟨not_lt.mp hx₀,h⟩
          have hm : ∀ᶠ t : ℝ in 𝓝 x, 1<t := Ioi_mem_nhds hx₁
          have he : Real.smoothTransition =ᶠ[𝓝 x] (fun _=>1) :=
            hm.mono fun t ht=> Real.smoothTransition.one_of_one_le ht.le
          rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜:=ℝ) he n).eq_of_nhds,
            iteratedFDeriv_const_of_ne hn] <;> rfl
      rw [ez,norm_zero]
      exact norm_nonneg _

theorem smoothTransition_hasTemperateGrowth :
    (Real.smoothTransition : ℝ→ℝ).HasTemperateGrowth := by
  refine ⟨Real.smoothTransition.contDiff,fun n=>?_⟩
  obtain ⟨A,hA⟩ := smoothTransition_deriv_bound n
  exact ⟨0,A,fun x=> by simpa only [pow_zero,mul_one] using hA x⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem norm_sq_hasTemperateGrowth : (fun x : E=>‖x‖^2).HasTemperateGrowth := by
  have h : (fun x : E=> x).HasTemperateGrowth := (ContinuousLinearMap.id ℝ E).hasTemperateGrowth
  have he : (fun x : E=>(innerSL ℝ x) x)=(fun x : E=>‖x‖^2) :=
    funext (real_inner_self_eq_norm_sq )
  rw [←he]
  exact (innerSL ℝ : E→L[ℝ] E→L[ℝ]ℝ).bilinear_hasTemperateGrowth h h

/-- A single smooth polynomially controlled cutoff equals one around the
entire supported cone and suppresses the bad exponential directions.
Only polynomial functions of the coordinates occur before the bounded
smooth transitions; no nonsmooth radial angular partition is used. -/
theorem exists_cone_mask (y : E) {S : Set E} {δ : ℝ} (hδ : 0<δ)
    (hS : ∀ p∈S, δ*‖p‖≤ inner ℝ p y) :
    ∃ (χ : E→ℂ) (U : Set E), χ.HasTemperateGrowth ∧ IsOpen U ∧ S⊆U ∧
      EqOn χ (fun _=>1) U ∧
      ∀ p∈tsupport χ, (δ/2)*‖p‖-1≤ inner ℝ p y := by
  let ℓ (p : E) := inner ℝ p y
  let c := δ/2
  let A (p : E) := ℓ p+1
  let B (p : E) := (A p)^2-c^2*‖p‖^2
  let χ (p : E) : ℂ := (Real.smoothTransition (2*A p)*Real.smoothTransition (2*B p):ℝ)
  let U := {p : E | (1:ℝ)<2*A p} ∩ {p : E | (1:ℝ)<2*B p}
  have c₀ : 0≤ c := by dsimp [c]; positivity
  have hL : ℓ.HasTemperateGrowth := ((innerSL ℝ).flip y).hasTemperateGrowth
  have hA : A.HasTemperateGrowth := by unfold A; fun_prop
  have hN := norm_sq_hasTemperateGrowth (E:=E)
  have hA₂ : (fun p=> A p^2).HasTemperateGrowth := by
    have hEq : (fun p : E => A p^2) =
        (fun p => (ContinuousLinearMap.mul ℝ ℝ (A p)) (A p)) := by
      funext p; simp [pow_two]
    rw [hEq]
    exact (ContinuousLinearMap.mul ℝ ℝ).bilinear_hasTemperateGrowth hA hA
  have hB : B.HasTemperateGrowth := by unfold B; fun_prop
  have hA' : (fun p=>2*A p).HasTemperateGrowth := by fun_prop
  have hB' : (fun p=>2*B p).HasTemperateGrowth := by fun_prop
  have hχ : χ.HasTemperateGrowth := Complex.ofRealCLM.hasTemperateGrowth.comp
    ((smoothTransition_hasTemperateGrowth.comp hA').mul (smoothTransition_hasTemperateGrowth.comp hB'))
  refine ⟨χ,U,hχ,(isOpen_lt continuous_const hA'.1.continuous).inter
    (isOpen_lt continuous_const hB'.1.continuous),?_,?_,?_⟩
  · intro p hp
    have h := hS p hp
    have l₀ : 0≤ℓ p := (mul_nonneg hδ.le (norm_nonneg _)).trans h
    have hl : c*‖p‖ ≤ ℓ p :=
      (mul_le_mul_of_nonneg_right (by dsimp [c]; linarith) (norm_nonneg _)).trans h
    have hsq := pow_le_pow_left₀ (mul_nonneg c₀ (norm_nonneg p)) hl 2
    rw [mul_pow] at hsq
    change (1 < 2*(ℓ p+1)) ∧ (1 < 2*((ℓ p+1)^2-c^2*‖p‖^2))
    constructor
    · linarith
    · nlinarith
  · intro p hp
    have ha : 1≤2*A p := (show 1<2*A p from hp.1).le
    have hb : 1≤2*B p := (show 1<2*B p from hp.2).le
    simp [χ,Real.smoothTransition.one_of_one_le ha,Real.smoothTransition.one_of_one_le hb]
  · have hC : IsClosed ({p : E | 0≤ A p} ∩ {p : E | 0≤ B p}) :=
      (isClosed_le continuous_const hA.1.continuous).inter (isClosed_le continuous_const hB.1.continuous)
    have hSub : support χ ⊆ ({p : E | 0≤ A p} ∩ {p : E | 0≤ B p}) := by
      intro p hp
      constructor
      · by_contra h
        change ¬ 0≤A p at h
        have h' : 2*A p≤0 := by linarith [not_le.mp h]
        exact hp (by simp [χ,Real.smoothTransition.zero_of_nonpos h'])
      · by_contra h
        change ¬ 0≤B p at h
        have h' : 2*B p≤0 := by linarith [not_le.mp h]
        exact hp (by simp [χ,Real.smoothTransition.zero_of_nonpos h'])
    intro p hp
    have hz := (closure_minimal hSub hC) hp
    have hw : (c*‖p‖)^2≤(A p)^2 := by
      rw [mul_pow]
      exact sub_nonneg.mp hz.2
    have h := (sq_le_sq₀ (mul_nonneg c₀ (norm_nonneg _)) hz.1).mp hw
    change c*‖p‖-1≤ℓ p
    linarith

#print axioms smoothTransition_hasTemperateGrowth
#print axioms exists_cone_mask
end OSWForwardTubeConeMask
