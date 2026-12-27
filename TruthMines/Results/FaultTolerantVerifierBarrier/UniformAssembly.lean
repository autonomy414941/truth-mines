module

public import TruthMines.Results.FaultTolerantVerifierBarrier.Statement
public import TruthMines.Results.FaultTolerantVerifierBarrier.UniformScale

/-! # Uniform fault-tolerant verifier soundness barrier -/

@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder
namespace TruthMines.Results.FaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Core
open TruthMines.Core.InformationTheory.Quantum
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev
open TruthMines.Results.ABN24SuperpolynomialBarrier

/-- For any positive exponent β, the selected height eventually exceeds each fixed K. -/
theorem ftChooseS_eventually_ge {β : ℝ} (hβ : 0<β) (K : ℕ) :
    ∃ N : ℕ, ∀ D : ℕ, N≤D → K≤ftChooseS β D := by
  obtain ⟨N,hN,h⟩ := ft_exists_nat_rpow_neg_le hβ
    (show 0<((2^K:ℕ):ℝ)⁻¹ by positivity)
  refine ⟨max N (K+1),?_⟩
  intro D hD
  have hpos : 0<(D:ℝ) := by exact_mod_cast (show 0<D by omega)
  have h1 := mul_le_mul_of_nonneg_right (h D (by omega)) (Real.rpow_nonneg hpos.le β)
  rw [← Real.rpow_add hpos,neg_add_cancel,Real.rpow_zero] at h1
  have hpow : ((2^K:ℕ):ℝ)≤(D:ℝ)^β := by
    have hk : 0<((2^K:ℕ):ℝ) := by positivity
    have h2 := mul_le_mul_of_nonneg_left h1 hk.le
    rwa [← mul_assoc,mul_inv_cancel₀ hk.ne',one_mul,mul_one] at h2
  exact (ftChooseS_max (by omega : K<D) hpow).2.2

theorem ftBarrier_rowTail {D s : ℕ} {β p : ℝ} (hβ : 0<β) (hp0 : 0≤p)
    (hp : p≤(D:ℝ)^(-β)) (hsmall : 4*(D:ℝ)^(-β)≤(D:ℝ)^(-(β/2))) :
    (2:ℝ)^(3^s)*p^((3^s+1)/2)≤((D:ℝ)^(-(β/2)))^((3^s+1)/2) := by
  let m := (3^s+1)/2
  have hm : 3^s≤2*m := by dsimp [m]; omega
  calc
    _ ≤ (2:ℝ)^(2*m)*p^m := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hm) (pow_nonneg hp0 _)
    _ = (4*p)^m := by rw [pow_mul,mul_pow]; norm_num
    _ ≤ _ := pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left hp (by norm_num)).trans hsmall) _


end

end TruthMines.Results.FaultTolerantVerifierBarrier
