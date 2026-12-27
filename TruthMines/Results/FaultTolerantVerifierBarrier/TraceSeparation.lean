module

public import TruthMines.Results.FaultTolerantVerifierBarrier.OutputBounds

/-! # Trace distance against every sufficiently low-density noisy verifier output -/

@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder
namespace TruthMines.Results.FaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Core
open TruthMines.Core.InformationTheory.Quantum
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev
open TruthMines.Results.ABN24SuperpolynomialBarrier

theorem re_hsInner_ftAcceptEffect_eq_expVal {D s k : ℕ} (hqD : ftBlockExp s k≤D)
    {Ψ : ABNVec (2^D) D} (hΨ : IsUnitVec Ψ) :
    (hsInner (ftAcceptEffect hqD) (abnOutputState hΨ).mat).re =
      expVal (Matrix.diagonal fun x : ABNSystem (2^D) D =>
        if 40*(Finset.univ.filter fun b : Fin (2^(D-ftBlockExp s k)) =>
          x.2 (ftAccWire hqD b)=0).card < 39*2^(D-ftBlockExp s k) then (1:ℂ) else 0) Ψ := by
  rw [hsInner_abnOutputState_of_conjTranspose_eq (conjTranspose_ftAcceptEffect hqD) hΨ]
  unfold expVal ftAcceptEffect
  simp only [dotProduct, Pi.star_apply, Matrix.mulVec_diagonal, Fintype.sum_prod_type]

/-- The accepting projector has expectation at least one minus the one-bit rejection
mean divided by the threshold 39/40 (Markov's inequality). -/
theorem ftAcceptEffect_lower {D s k : ℕ} (hqD : ftBlockExp s k≤D)
    {Ψ : ABNVec (2^D) D} (hΨ : IsUnitVec Ψ) :
    1-(40/39:ℝ)*expVal (abnHOutSingleBit (ftAccWire hqD)) Ψ ≤
      (hsInner (ftAcceptEffect hqD) (abnOutputState hΨ).mat).re := by
  rw [re_hsInner_ftAcceptEffect_eq_expVal hqD hΨ]
  let R := 2^(D-ftBlockExp s k)
  let count := fun y : ABNSystem (2^D) D =>
    (Finset.univ.filter fun b : Fin R => y.2 (ftAccWire hqD b)=0).card
  let d := fun y : ABNSystem (2^D) D => (count y:ℝ)/(R:ℝ)
  let f := fun y : ABNSystem (2^D) D => if 40*count y<39*R then (1:ℝ) else 0
  have hpos : 0<(R:ℝ) := by positivity
  have hd : abnHOutSingleBit (n:=2^D) (D:=D) (ftAccWire hqD) =
      Matrix.diagonal fun y => ((d y:ℝ):ℂ) := by
    unfold abnHOutSingleBit d count
    congr 1
    funext y
    push_cast
    rw [div_eq_mul_inv,mul_comm]
    congr 1
    rw [Finset.sum_boole]
    norm_cast
    all_goals simp [R]
  have hf : (Matrix.diagonal fun x : ABNSystem (2^D) D =>
        if 40*(Finset.univ.filter fun b : Fin R => x.2 (ftAccWire hqD b)=0).card < 39*R
        then (1:ℂ) else 0) = Matrix.diagonal fun y => ((f y:ℝ):ℂ) := by
    congr 1; funext y; unfold f count; split_ifs <;> simp
  rw [hd,hf,expVal_diagonal_eq,expVal_diagonal_eq]
  have hpt (y : ABNSystem (2^D) D) : 1-(40/39:ℝ)*d y ≤ f y := by
    unfold f
    split_ifs with h
    · have : 0≤d y := by positivity
      linarith
    · have hh : (39:ℝ)*(R:ℝ) ≤ 40*(count y:ℝ) := by exact_mod_cast Nat.le_of_not_gt h
      dsimp [d]
      apply sub_nonpos.mpr
      rw [← mul_div_assoc,le_div_iff₀ hpos]
      linarith
  have hs : (∑ y, (1-(40/39:ℝ)*d y)*‖Ψ y‖^2) ≤
      ∑ y,f y*‖Ψ y‖^2 := Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_right (hpt y) (sq_nonneg _)
  simp only [sub_mul, one_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum,hΨ] at hs
  unfold IsUnitVec at hΨ
  rwa [hΨ] at hs

theorem ftPEPS_noisy_traceDistance {D s k B : ℕ} (hk : 1≤k) (hqD : ftBlockExp s k≤D)
    (hDepth : 2*k+4+7*s≤D) {δ ε : ℝ}
    (hε : ε*((2^ftBlockExp s k : ℕ):ℝ)≤1/40)
    (hcut : expVal (abnHOutSingleBit (ftAccWire hqD)) (ftPEPS hk hqD B true δ)<1/20)
    (ρ : DensityMatrix (ABNOut (2^D)))
    (hρ : IsABN24NoisyMixed (ftVerifierLayers D s k hk hqD) (2^D) ε ρ) :
    (9/10:ℝ) < matExpVal (abnOutSingleBitReject (ftAccWire hqD)) ρ ∧
    (9/10:ℝ) < matExpVal (abnOutBlockMajReject (ftRepWire hqD)) ρ ∧
    (9/10:ℝ) < traceDistance (abnOutputState (isUnitVec_ftPEPS hk hqD B true δ)) ρ := by
  obtain ⟨h1,h2,h3⟩ := noisyMixed_reject_and_acceptEffect_zero hk hqD hDepth hε ρ hρ
  refine ⟨h1,h2,?_⟩
  have hlow := ftAcceptEffect_lower hqD (isUnitVec_ftPEPS hk hqD B true δ)
  have hdist := re_hsInner_effect_sub_le_traceDistance
    (abnOutputState (isUnitVec_ftPEPS hk hqD B true δ)) ρ (isQuantumEffect_ftAcceptEffect hqD)
  have hsub : hsInner (ftAcceptEffect hqD)
      ((abnOutputState (isUnitVec_ftPEPS hk hqD B true δ)).mat - ρ.mat) =
        hsInner (ftAcceptEffect hqD) (abnOutputState (isUnitVec_ftPEPS hk hqD B true δ)).mat -
        hsInner (ftAcceptEffect hqD) ρ.mat := by
    simp [hsInner,Matrix.mul_sub,Matrix.trace_sub]
  rw [hsub,h3,sub_zero] at hdist
  linarith

end

end TruthMines.Results.FaultTolerantVerifierBarrier
