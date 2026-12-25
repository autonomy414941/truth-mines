/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.WishartCovariance

/-! # The inverse-square variance estimate for complex Wishart moments -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Equiv MeasureTheory MvPolynomial
open scoped BigOperators
namespace TruthMines.Core.Probability.GaussianWick.Wishart
open scoped GaussianWick
open TruthMines.Core.Probability.FreeProbability

def wishartMomentPolynomial (N M k : ℕ) : GPoly (Fin N×Fin M) :=
  if k=0 then C ((N:ℂ)⁻¹*(N:ℂ)) else
    C (((N:ℂ)⁻¹)^(k+1))*wishTracePolynomial N M (finRotate (2*k)) (rotate_alternating k)

theorem wishartMomentPolynomial_realize (N M k : ℕ) (z : Fin N×Fin M→ℂ) :
    realize (wishartMomentPolynomial N M k) z=wishartMoment N M k z := by
  unfold wishartMomentPolynomial
  by_cases hk : k=0
  · subst k
    rw [ite_eq_left rfl]
    simp [realize,wishartMoment,Matrix.trace_one]
  · rw [ite_eq_right hk,wishartMoment_nonempty N M k (Nat.pos_of_ne_zero hk),← wishTracePolynomial_realize]
    simp [realize]

theorem wishartMoment_integrable (N M k : ℕ) :
    Integrable (wishartMoment N M k) (iidComplexGaussian (Fin N×Fin M)) := by
  simpa only [show wishartMoment N M k=realize (wishartMomentPolynomial N M k) from
    funext (fun z=>(wishartMomentPolynomial_realize N M k z).symm)] using realize_integrable (wishartMomentPolynomial N M k)

theorem wishartMoment_square_integrable (N M k : ℕ) :
    Integrable (fun z=>wishartMoment N M k z*wishartMoment N M k z) (iidComplexGaussian (Fin N×Fin M)) := by
  have he : (fun z=>wishartMoment N M k z*wishartMoment N M k z)=
      realize (wishartMomentPolynomial N M k*wishartMomentPolynomial N M k) := by
    funext z
    rw [← wishartMomentPolynomial_realize]
    simp [realize]
  rw [he]
  exact realize_integrable _

theorem wishartMoment_centered_square (N M k : ℕ) :
    let μ := iidComplexGaussian (Fin N×Fin M)
    let f := wishartMoment N M k
    let m := ∫ z,f z ∂μ
    Integrable (fun z=>‖f z-m‖^2) μ ∧
      Complex.ofReal (∫ z,‖f z-m‖^2 ∂μ)=(∫ z,f z*f z ∂μ)-m*m := by
  dsimp
  let μ := iidComplexGaussian (Fin N×Fin M)
  let f := wishartMoment N M k
  let g : (Fin N×Fin M→ℂ)→ℝ := fun z=>(f z).re
  let m := ∫ z,f z ∂μ
  let mR := ∫ z,g z ∂μ
  have hr (z) : (g z:ℂ)=f z := by
    apply Complex.ext
    · simp [g]
    · have hi := congrArg Complex.im (wishartMoment_real N M k z)
      change (star (f z)).im=(f z).im at hi
      simp at hi
      simp
      linarith
  have hm : (mR:ℂ)=m := by
    unfold mR m
    rw [← integral_complex_ofReal]
    simp_rw [hr]
  have hI : Integrable (fun z=>g z^2) μ := by
    have h := (wishartMoment_square_integrable N M k).re
    change Integrable (fun z=>Complex.re (f z*f z)) μ at h
    have he : (fun z=>Complex.re (f z*f z))=(fun z=>g z^2) := by
      funext z
      rw [← hr z,← Complex.ofReal_mul,Complex.ofReal_re,pow_two]
    rwa [he] at h
  have hg : AEStronglyMeasurable g μ := ((Complex.continuous_re.comp (wishartMoment_continuous N M k)).aestronglyMeasurable)
  have hLp : MemLp g 2 μ := (memLp_two_iff_integrable_sq hg).2 hI
  have hPoint (z) : ‖f z-m‖^2=(g z-mR)^2 := by
    rw [← hr,← hm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have hcenter : Integrable (fun z=>(g z-mR)^2) μ := (hLp.sub (memLp_const mR)).integrable_sq
  refine ⟨?_,?_⟩
  · change Integrable (fun z=>‖f z-m‖^2) μ
    simp_rw [hPoint]
    exact hcenter
  change Complex.ofReal (∫ z,‖f z-m‖^2 ∂μ)=(∫ z,f z*f z ∂μ)-m*m
  simp_rw [hPoint]
  rw [← ProbabilityTheory.variance_eq_integral hLp.aemeasurable,ProbabilityTheory.variance_eq_sub hLp]
  have he : Complex.ofReal (∫ z,g z^2 ∂μ)=∫ z,f z*f z ∂μ := by
    rw [← integral_complex_ofReal]
    congr 1
    funext z
    rw [Complex.ofReal_pow,hr,pow_two]
  change Complex.ofReal ((∫ z,g z^2 ∂μ)-mR^2)=_
  rw [Complex.ofReal_sub,Complex.ofReal_pow,he,hm,pow_two]

local instance {α : Type*} [Fintype α] [LinearOrder α] (P : FullPairing (α⊕α)) : Decidable (CrossesSum P) :=
  Classical.propDecidable _

theorem wishartMoment_covariance (N M k : ℕ) (hk : 0<k) :
    let μ := iidComplexGaussian (Fin N×Fin M)
    let f := wishartMoment N M k
    (∫ z,f z*f z ∂μ)-(∫ z,f z ∂μ)*(∫ z,f z ∂μ)=
      ((N:ℂ)⁻¹)^(2*k+2)*∑ P : FullPairing (Fin (2*k)⊕Fin (2*k)),
        if CrossesSum P then wishPairTerm N M P (Equiv.sumCongr (finRotate (2*k)) (finRotate (2*k)))
          (alternating_sum (rotate_alternating k) (rotate_alternating k)) else 0 := by
  dsimp
  let c := ((N:ℂ)⁻¹)^(k+1)
  let γ := finRotate (2*k)
  let f := wishTraceRaw N M γ (rotate_alternating k)
  have h (z) : wishartMoment N M k z=c*f z := wishartMoment_nonempty N M k hk z
  simp_rw [h,show ∀ a b : ℂ,c*a*(c*b)=c^2*(a*b) from fun _ _=>by ring,integral_const_mul]
  rw [show ∀ a b : ℂ,c*a*(c*b)=c^2*(a*b) from fun _ _=>by ring,← mul_sub,wishTraceRaw_covariance]
  congr 1
  unfold c
  rw [← pow_mul]
  congr 1
  omega

theorem wishartMoment_variance_bound (N M k : ℕ) [NeZero N] (R : ℝ)
    (hR : 1≤R) (hRatio : (M:ℝ)/(N:ℝ)≤R) :
    let μ := iidComplexGaussian (Fin N×Fin M)
    let f := wishartMoment N M k
    let m := ∫ z,f z ∂μ
    (∫ z,‖f z-m‖^2 ∂μ)≤
      (Fintype.card (FullPairing (Fin (2*k)⊕Fin (2*k))):ℝ)*R^(2*k)/(N:ℝ)^2 := by
  classical
  dsimp
  have hn : (N:ℂ)≠0 := by exact_mod_cast NeZero.ne N
  have hnR : (1:ℝ)≤N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  by_cases hk : k=0
  · subst k
    simp_rw [wishartMoment_zero]
    simp
    positivity
  · let μ := iidComplexGaussian (Fin N×Fin M)
    let f := wishartMoment N M k
    let m := ∫ z,f z ∂μ
    let γ := finRotate (2*k)
    let σ := Equiv.sumCongr γ γ
    let hγ := rotate_alternating k
    let hσ := alternating_sum hγ hγ
    let g := Sum.elim (@oddSide k) (@oddSide k)
    have hcy (i j : Fin (2*k)) : γ.SameCycle i j := by
      have hCycle : γ.IsCycle := by
        obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero hk
        subst k
        exact isCycle_finRotate (n:=2*t)
      exact hCycle.sameCycle
        (fun h=>WishartWeights.rotate_flips i (congrArg (fun x : Fin (2*k)=>x.val%2) h))
        (fun h=>WishartWeights.rotate_flips j (congrArg (fun x : Fin (2*k)=>x.val%2) h))
    have hi : 0≤(∫ z,‖f z-m‖^2 ∂μ) := integral_nonneg (fun _=>sq_nonneg _)
    have hc := (wishartMoment_centered_square N M k).2
    rw [wishartMoment_covariance N M k (Nat.pos_of_ne_zero hk)] at hc
    change (∫ z,‖f z-m‖^2 ∂μ)≤_
    calc
      _ = ‖Complex.ofReal (∫ z,‖f z-m‖^2 ∂μ)‖ := by
        rw [Complex.norm_real,Real.norm_of_nonneg hi]
      _ = ‖((N:ℂ)⁻¹)^(2*k+2)*∑ P : FullPairing (Fin (2*k)⊕Fin (2*k)),
          if CrossesSum P then wishPairTerm N M P σ hσ else 0‖ := congrArg norm hc
      _ ≤ ∑ P : FullPairing (Fin (2*k)⊕Fin (2*k)), R^(2*k)/(N:ℝ)^2 := by
        rw [mul_sum]
        apply (norm_sum_le _ _).trans
        apply sum_le_sum
        intro P _
        by_cases hcross : CrossesSum P
        · rw [ite_eq_left hcross]
          unfold wishPairTerm
          by_cases hp : OppositePairs P g
          · rw [dite_eq_left hp]
            have hpcount := pair_count P
            simp only [Fintype.card_sum,Fintype.card_fin] at hpcount
            have hp2 : P.val.parts.card=2*k := by omega
            have hb := crossPairing_cycle_bound P γ γ hcy hcy hcross
            change Nat.card (PairCycleVertex P σ)≤P.val.parts.card at hb
            rw [hp2] at hb
            let a := Nat.card (RowCycles P σ g hσ hp)
            let b := Nat.card (ColCycles P σ g hσ hp)
            have hsum : a+b=Nat.card (PairCycleVertex P σ) := cycle_card_row_col P σ g hσ hp
            have hab : a+b≤2*k := hsum ▸ hb
            change ‖((N:ℂ)⁻¹)^(2*k+2)*((N:ℂ)^a*(M:ℂ)^b)‖≤_
            rw [normalize_bipartite _ _ hn (by omega : a+b≤2*k+2),norm_mul,norm_pow,norm_pow,norm_inv,norm_div,
              Complex.norm_natCast,Complex.norm_natCast]
            have h₁ : ((N:ℝ)⁻¹)^(2*k+2-(a+b))≤((N:ℝ)⁻¹)^2 :=
              pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hnR) (by omega)
            have h₂ : ((M:ℝ)/(N:ℝ))^b≤R^(2*k) :=
              (pow_le_pow_left₀ (by positivity) hRatio b).trans (pow_le_pow_right₀ hR (by omega))
            calc
              _ ≤ ((N:ℝ)⁻¹)^2*R^(2*k) := mul_le_mul h₁ h₂ (by positivity) (by positivity)
              _ = _ := by rw [inv_pow,div_eq_mul_inv,mul_comm]
          · rw [dite_eq_right hp]
            simp
            positivity
        · simp [hcross]
          positivity
      _ = _ := by simp [div_eq_mul_inv,mul_assoc]

end TruthMines.Core.Probability.GaussianWick.Wishart
