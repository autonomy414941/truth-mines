module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube.ConeCutoff
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Rapidly decreasing Fourier--Laplace packets on genuine cone supports.
All estimates concern the full Schwartz topology. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter Complex Function
open scoped Topology BigOperators ContDiff SchwartzMap

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem real_restriction_derivative_bound {f : ℂ → ℂ}
    (hf : ContDiff ℂ ∞ f) (L : E →L[ℝ] ℂ) (j : ℕ) (p : E) :
    ‖iteratedFDeriv ℝ j (f ∘ L) p‖ ≤ ‖iteratedDeriv j f (L p)‖ * ‖L‖^j := by
  rw [L.iteratedFDeriv_comp_right (hf.restrict_scalars ℝ) p (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq ?_
  rw [← (hf.of_le (show (j : ℕ∞ω) ≤ ∞ by simp)).contDiffAt.restrictScalars_iteratedFDeriv (𝕜 := ℝ)]
  simp only [Function.comp_apply,ContinuousMultilinearMap.norm_restrictScalars,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

private theorem exp_derivative_bound (L : E →L[ℝ] ℂ) (j : ℕ) (p : E) :
    ‖iteratedFDeriv ℝ j (fun p=>Complex.exp (L p)) p‖ ≤
      Real.exp (L p).re * ‖L‖^j := by
  have h := real_restriction_derivative_bound Complex.contDiff_exp L j p
  rw [iteratedDeriv_eq_iterate,Complex.iter_deriv_exp,Complex.norm_exp] at h
  exact h

private theorem polynomial_exp_bound (a : ℝ) (ha : 0<a) (n : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ t : ℝ,0≤t→(1+t)^n*Real.exp (-a*t)≤C := by
  refine ⟨Real.exp a*(n.factorial : ℝ)/a^n,by positivity,?_⟩
  intro t ht
  have h := Real.pow_div_factorial_le_exp (a*(1+t)) (show 0≤a*(1+t) by positivity) n
  rw [mul_pow,div_le_iff₀ (show (0:ℝ)<n.factorial by exact_mod_cast Nat.factorial_pos n)] at h
  have h' := mul_le_mul_of_nonneg_right h (Real.exp_pos (-a*t)).le
  apply (le_div_iff₀ (pow_pos ha n)).2
  calc
    _ ≤ Real.exp (a*(1+t))*(n.factorial:ℝ)*Real.exp (-a*t) := by
      simpa only [mul_assoc,mul_left_comm,mul_comm] using h'
    _ = _ := by rw [mul_right_comm,←Real.exp_add,show a*(1+t)+-a*t=a by ring]

/-- Weighted uniform derivative bounds, including an exponential reserve
strictly smaller than the support margin. -/
theorem exponentialPacket_weighted_bound (χ : E → ℂ) (hχ : HasTemperateGrowth χ)
    (L : E →L[ℝ] ℂ) (A a b : ℝ) (hb : b<a)
    (hmargin : ∀ p∈tsupport χ, (L p).re≤A-a*‖p‖) (k j : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ p : E,((1+‖p‖)^k*Real.exp (b*‖p‖))*
      ‖iteratedFDeriv ℝ j (fun p=>χ p*Complex.exp (L p)) p‖≤C := by
  classical
  have hterm (i : ℕ) : ∃ C : ℝ,0≤C ∧ ∀ p : E,
      ((1+‖p‖)^k*Real.exp (b*‖p‖))*‖iteratedFDeriv ℝ i χ p‖*
        ‖iteratedFDeriv ℝ (j-i) (fun p=>Complex.exp (L p)) p‖≤C := by
    obtain ⟨N,B,hB⟩ := hχ.2 i
    obtain ⟨C,hC,hC'⟩ := polynomial_exp_bound (a-b) (sub_pos.mpr hb) (k+N)
    refine ⟨|B| *Real.exp A*‖L‖^(j-i)*C,by positivity,?_⟩
    intro p
    by_cases hp : p∈tsupport χ
    · have hE := (exp_derivative_bound L (j-i) p).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hmargin p hp)) (by positivity))
      have hb := (hB p).trans (mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity))
      calc
        _ ≤ ((1+‖p‖)^k*Real.exp (b*‖p‖))*(|B| *(1+‖p‖)^N)*(Real.exp (A-a*‖p‖)*‖L‖^(j-i)) := by gcongr
        _ = |B| *Real.exp A*‖L‖^(j-i)*((1+‖p‖)^(k+N)*Real.exp (-(a-b)*‖p‖)) := by
          rw [pow_add,show -(a-b)*‖p‖=b*‖p‖+(-a*‖p‖) by ring,
            sub_eq_add_neg,Real.exp_add,Real.exp_add]
          ring
        _ ≤ _ := by gcongr; exact hC' _ (norm_nonneg p)
    · have hz : iteratedFDeriv ℝ i χ p=0 := by
        by_contra hn
        exact hp (support_iteratedFDeriv_subset i hn)
      simp [hz]
      positivity
  choose C hC0 hC using hterm
  refine ⟨∑ i∈Finset.range (j+1),(j.choose i:ℝ)*C i,Finset.sum_nonneg (fun i _=>mul_nonneg (Nat.cast_nonneg _) (hC0 i)),?_⟩
  intro p
  refine (mul_le_mul_of_nonneg_left
    (norm_iteratedFDeriv_mul_le hχ.1 (Complex.contDiff_exp.comp L.contDiff) p (by simp)) (by positivity)).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  change ((1+‖p‖)^k*Real.exp (b*‖p‖))*((j.choose i:ℝ)*‖iteratedFDeriv ℝ i χ p‖*
    ‖iteratedFDeriv ℝ (j-i) (fun p=>Complex.exp (L p)) p‖)≤(j.choose i:ℝ)*C i
  simpa only [mul_assoc,mul_left_comm,mul_comm] using
    mul_le_mul_of_nonneg_left (hC i p) (Nat.cast_nonneg (j.choose i))

/-- A smooth polynomial-growth multiplier whose closed support lies
inside an exponential damping region gives a full Schwartz packet. -/
def exponentialPacket (χ : E → ℂ) (hχ : HasTemperateGrowth χ)
    (L : E →L[ℝ] ℂ) (A a : ℝ) (ha : 0<a)
    (hmargin : ∀ p∈tsupport χ, (L p).re≤A-a*‖p‖) : 𝓢(E,ℂ) where
  toFun := fun p=>χ p*Complex.exp (L p)
  smooth' := hχ.1.mul (Complex.contDiff_exp.comp L.contDiff)
  decay' := by
    intro k j
    obtain ⟨C,hC,h⟩ := exponentialPacket_weighted_bound χ hχ L A a 0 ha hmargin k j
    refine ⟨C,fun p=>?_⟩
    have hs := h p
    simp only [zero_mul,Real.exp_zero,mul_one] at hs
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg p) (by linarith) k) (norm_nonneg _)).trans hs

@[simp] theorem exponentialPacket_apply (χ : E → ℂ) (hχ : HasTemperateGrowth χ)
    (L : E →L[ℝ] ℂ) (A a : ℝ) (ha : 0<a)
    (hmargin : ∀ p∈tsupport χ, (L p).re≤A-a*‖p‖) (p : E) :
    exponentialPacket χ hχ L A a ha hmargin p=χ p*Complex.exp (L p) := rfl

private def expRemainder (z : ℂ) : ℂ := Complex.exp z-1-z

private theorem expRemainder_smooth : ContDiff ℂ ∞ expRemainder :=
  (Complex.contDiff_exp.sub contDiff_const).sub contDiff_id

private theorem expRemainder_derivative (j : ℕ) (z : ℂ) :
    iteratedDeriv j expRemainder z =
      if j=0 then Complex.exp z-1-z else if j=1 then Complex.exp z-1 else Complex.exp z := by
  change iteratedDeriv j ((fun x : ℂ => Complex.exp x - 1) - id) z=_
  have he : ContDiffAt ℂ j Complex.exp z := Complex.contDiff_exp.contDiffAt
  have hc : ContDiffAt ℂ j (fun _ : ℂ => (1:ℂ)) z := contDiff_const.contDiffAt
  have hi : ContDiffAt ℂ j id z := contDiff_id.contDiffAt
  rw [iteratedDeriv_sub (he.sub hc) hi,
    iteratedDeriv_fun_sub he hc,
    iteratedDeriv_id, iteratedDeriv_const,iteratedDeriv_eq_iterate,Complex.iter_deriv_exp]
  split_ifs <;> simp_all

private theorem expRemainder_derivative_bound (L : E →L[ℝ] ℂ)
    (hL : ‖L‖≤1) (j : ℕ) (p : E) :
    ‖iteratedFDeriv ℝ j (expRemainder ∘ L) p‖ ≤
      ‖L‖^2*(1+‖p‖)^2*Real.exp (‖L‖*‖p‖) := by
  refine (real_restriction_derivative_bound expRemainder_smooth L j p).trans ?_
  rw [expRemainder_derivative]
  have hp := L.le_opNorm p
  have hE := Real.exp_le_exp.mpr hp
  by_cases h0 : j=0
  · subst j
    simp only [if_true,pow_zero,mul_one]
    have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (L p) 2
    have h' : ‖Complex.exp (L p)-1-L p‖≤‖L p‖^2*Real.exp ‖L p‖ := by
      simpa [Finset.sum_range_succ,sub_sub] using h
    refine h'.trans ?_
    calc
      _ ≤ (‖L‖*‖p‖)^2*Real.exp (‖L‖*‖p‖) := by gcongr
      _ ≤ _ := by rw [mul_pow]; gcongr; linarith [norm_nonneg p]
  · by_cases h1 : j=1
    · subst j
      simp only [show (1:ℕ)≠0 by decide,if_false,if_true,pow_one]
      have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (L p) 1
      have h' : ‖Complex.exp (L p)-1‖≤‖L p‖*Real.exp ‖L p‖ := by simpa using h
      calc
        _ ≤ (‖L‖*‖p‖*Real.exp (‖L‖*‖p‖))*‖L‖ := by
          gcongr
          exact h'.trans (mul_le_mul hp hE (Real.exp_pos _).le (by positivity))
        _ = ‖L‖^2*‖p‖*Real.exp (‖L‖*‖p‖) := by ring
        _ ≤ _ := by gcongr; nlinarith [norm_nonneg p]
    · simp only [h0,h1,if_false]
      have hj : 2≤j := by omega
      have hl := pow_le_pow_of_le_one (norm_nonneg L) hL hj
      calc
        _ ≤ Real.exp (‖L‖*‖p‖)*‖L‖^2 := by
          gcongr
          exact (Complex.norm_exp_le_exp_norm _).trans hE
        _ ≤ _ := by
          have hn : 1≤(1+‖p‖)^2 := by nlinarith [norm_nonneg p]
          nlinarith [mul_le_mul_of_nonneg_left hn (show 0≤‖L‖^2*Real.exp (‖L‖*‖p‖) by positivity)]


/-- Uniform second-order estimates in every Schwartz seminorm for the
actual exponential Taylor remainder. -/
theorem exponentialPacket_remainder_bound (χ : E → ℂ) (hχ : HasTemperateGrowth χ)
    (L : E →L[ℝ] ℂ) (A a b : ℝ) (hb : 0<b) (hba : b<a)
    (hmargin : ∀ p∈tsupport χ, (L p).re≤A-a*‖p‖) (k j : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ (M : E →L[ℝ] ℂ),‖M‖≤1→‖M‖≤b→
      ∀ (g : 𝓢(E,ℂ)),(∀ p,g p=(χ p*Complex.exp (L p))*(Complex.exp (M p)-1-M p))→
        SchwartzMap.seminorm ℂ k j g≤C*‖M‖^2 := by
  classical
  choose C hC0 hC using fun i : ℕ =>
    exponentialPacket_weighted_bound χ hχ L A a b hba hmargin (k+2) i
  refine ⟨∑ i∈Finset.range (j+1),(j.choose i:ℝ)*C i,
    Finset.sum_nonneg (fun i _=>mul_nonneg (Nat.cast_nonneg _) (hC0 i)),?_⟩
  intro M hM hMb g hg
  apply SchwartzMap.seminorm_le_bound _ _ _ _ (mul_nonneg (Finset.sum_nonneg (fun i _=>mul_nonneg (Nat.cast_nonneg _) (hC0 i))) (sq_nonneg ‖M‖))
  intro p
  rw [show (g:E→ℂ)=fun p=>(χ p*Complex.exp (L p))*(expRemainder ∘ M) p from funext hg]
  have hsm : ContDiff ℝ ∞ (fun p=>χ p*Complex.exp (L p)) :=
    hχ.1.mul (Complex.contDiff_exp.comp L.contDiff)
  have hR : ContDiff ℝ ∞ (expRemainder ∘ M) :=
    (expRemainder_smooth.restrict_scalars ℝ).comp M.contDiff
  refine (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_mul_le hsm hR p (by simp)) (by positivity)).trans ?_
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  let d := ‖iteratedFDeriv ℝ i (fun p=>χ p*Complex.exp (L p)) p‖
  let r := ‖iteratedFDeriv ℝ (j-i) (expRemainder ∘ M) p‖
  have hr : r≤‖M‖^2*(1+‖p‖)^2*Real.exp (b*‖p‖) := by
    refine (expRemainder_derivative_bound M hM _ _).trans ?_
    gcongr
  have hd : 0≤d := norm_nonneg _
  have hk : ‖p‖^k≤(1+‖p‖)^k :=
    pow_le_pow_left₀ (norm_nonneg p) (by linarith) _
  have h : ‖p‖^k*d*r≤C i*‖M‖^2 := calc
    _ ≤ (1+‖p‖)^k*d*(‖M‖^2*(1+‖p‖)^2*Real.exp (b*‖p‖)) := by gcongr
    _ = (((1+‖p‖)^(k+2)*Real.exp (b*‖p‖))*d)*‖M‖^2 := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hC i p) (by positivity)
  change ‖p‖^k*((j.choose i:ℝ)*d*r)≤(j.choose i:ℝ)*C i*‖M‖^2
  simpa only [mul_assoc,mul_left_comm,mul_comm] using
    mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (j.choose i))


end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube
