module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.AngularExhaustion
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.StageBounds

/-! Convert the quantitative angular exhaustion and the actual iterated
stage estimates to the all-arity polynomial bound of a tempered joint
time tube, with a single exponential coefficient in the squared arity. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Complex
open scoped BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube

def tubeGrowthRate (C : ℝ) (B M : ℕ) : ℝ := max 1 C*(2:ℝ)^(15*B)*(3:ℝ)^M

private theorem stage_coefficient_bound {C D : ℝ} (hC : 0≤C) (hD : 1≤D)
    (B M k N : ℕ) (hk : 0<k) (hN : (2:ℝ)^N≤2*((2:ℝ)^k*(8*D))^3) :
    stageEnvelope C B k (N+1)*(3:ℝ)^(M*k) ≤
      Real.exp (tubeGrowthRate C B M*(k:ℝ)^2)*D^(3*B*k) := by
  let a := max 1 C
  have ha : 1≤a := le_max_left _ _
  have hD' : 0≤D := by linarith
  have hk₂ : k≤k*k := Nat.le_mul_of_pos_right k hk
  have hk2 : (k:ℝ)≤(2:ℝ)^k := by exact_mod_cast k.lt_two_pow_self.le
  have hn : (2:ℝ)^N*2 ≤ (2:ℝ)^(3*k+11)*D^3 := by
    calc
      _ ≤ (2*((2:ℝ)^k*(8*D))^3)*2 := mul_le_mul_of_nonneg_right hN (by norm_num)
      _ = _ := by
        rw [show 3*k=k*3 by ring,pow_add,pow_mul]
        ring
  have h₁ : C^k≤a^(k*k) :=
    (pow_le_pow_left₀ hC (le_max_right _ _) _).trans (pow_le_pow_right₀ ha hk₂)
  have h₂ : (k:ℝ)^(B*k)≤(2:ℝ)^(B*k*k) := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg k) hk2 (B*k)
    rw [←pow_mul,show k*(B*k)=B*k*k by ring] at h
    exact h
  have h₃ : (2:ℝ)^(B*k*(N+1)) ≤ (2:ℝ)^((3*k+11)*(B*k))*D^(3*B*k) := by
    have h := pow_le_pow_left₀ (by positivity : 0≤(2:ℝ)^N*2) hn (B*k)
    rw [←pow_succ,←pow_mul,show (N+1)*(B*k)=B*k*(N+1) by ring,
      mul_pow,←pow_mul,←pow_mul,show 3*(B*k)=3*B*k by ring] at h
    exact h
  have h₄ : (3:ℝ)^(M*k)≤(3:ℝ)^(M*(k*k)) :=
    pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left M hk₂)
  have hExp : B*k*k+(3*k+11)*(B*k) ≤ 15*B*(k*k) := by
    have hBk : B*k≤B*(k*k) := Nat.mul_le_mul_left B hk₂
    calc
      _ = 4*B*(k*k)+11*(B*k) := by ring
      _ ≤ 4*B*(k*k)+11*(B*(k*k)) := Nat.add_le_add_left (Nat.mul_le_mul_left _ hBk) _
      _ = _ := by ring
  have hRate : 0≤tubeGrowthRate C B M := by unfold tubeGrowthRate; positivity
  have hPow : (tubeGrowthRate C B M)^(k*k) ≤ Real.exp (tubeGrowthRate C B M*(k:ℝ)^2) := by
    have h := pow_le_pow_left₀ hRate ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (k*k)
    rwa [←Real.exp_nat_mul,show (↑(k*k):ℝ)*tubeGrowthRate C B M=
      tubeGrowthRate C B M*(k:ℝ)^2 by push_cast; ring] at h
  calc
    _ ≤ a^(k*k)*(2:ℝ)^(B*k*k)*((2:ℝ)^((3*k+11)*(B*k))*D^(3*B*k))*
          (3:ℝ)^(M*(k*k)) := by
      unfold stageEnvelope
      gcongr
    _ = a^(k*k)*(2:ℝ)^(B*k*k+(3*k+11)*(B*k))*(3:ℝ)^(M*(k*k))*D^(3*B*k) := by
      rw [pow_add]
      ring
    _ ≤ a^(k*k)*(2:ℝ)^(15*B*(k*k))*(3:ℝ)^(M*(k*k))*D^(3*B*k) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hExp) (by positivity)
    _ = tubeGrowthRate C B M^(k*k)*D^(3*B*k) := by
      unfold tubeGrowthRate
      simp only [mul_pow,←pow_mul,a]
    _ ≤ _ := mul_le_mul_of_nonneg_right hPow (by positivity)

/-- The precise joint polynomial estimate follows from the existence of
a quantitatively bounded angular stage, rather than any uniform bound
assumed on the unbounded union of stages. -/
theorem joint_tube_bound_of_angular_stage {C : ℝ} (hC : 0≤C) (M B : ℕ)
    {k N : ℕ} (hk : 0<k) {z : Fin k→ℂ} (hz : z∈positiveProductTube k)
    (x : Fin k→SpatialGap) (f : ℂ)
    (hN : (2:ℝ)^N≤2*((2:ℝ)^k*(8*(timeSize z*inverseTime z)))^3)
    (hf : ‖f‖≤stageEnvelope C B k (N+1)*
      (‖(1+∑ i,z i)/(k:ℂ)‖*regulator k (1/(2*inverseTime z))*(1+‖x‖))^(M*k)) :
    ‖f‖ ≤ Real.exp (tubeGrowthRate C B M*(k:ℝ)^2) *
      (((1+‖x‖)*timeSize z)*inverseTime z)^((M+3*B)*k) := by
  let A := timeSize z
  let I := inverseTime z
  let D := A*I
  let E := (1+‖x‖)*A*I
  have hA : 1≤A := timeSize_ge_one z
  have hI : 1≤I := inverseTime_ge_one z hz
  have hD : 1≤D := one_le_mul_of_one_le_of_one_le hA hI
  have hD' : 0≤D := by linarith
  have hE : 0≤E := by dsimp [E]; positivity
  have hDE : D≤E := by
    dsimp [D,E]
    calc
      _ = 1*A*I := by ring
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (norm_nonneg x)) (by linarith)) (by linarith)
  have hk' : 0<(k:ℝ) := Nat.cast_pos.mpr hk
  have hk1 : 1≤(k:ℝ) := by exact_mod_cast hk
  have hNorm : ‖(1+∑ i,z i)/(k:ℂ)‖ ≤ A := by
    rw [norm_div,Complex.norm_natCast]
    apply (div_le_iff₀ hk').2
    calc
      _ ≤ 1+∑ i,‖z i‖ := (norm_add_le _ _).trans
        (add_le_add (by simp) (norm_sum_le _ _))
      _ = A := rfl
      _ ≤ A*(k:ℝ) := le_mul_of_one_le_right (by linarith) hk1
  have hReg : regulator k (1/(2*I))≤3*I := by
    unfold regulator
    rw [one_div,inv_inv]
    have hkInv : (k:ℝ)⁻¹≤1 := inv_le_one_of_one_le₀ hk1
    linarith
  have hReg₀ : 0≤regulator k (1/(2*I)) := by unfold regulator; positivity
  have hFactor : ‖(1+∑ i,z i)/(k:ℂ)‖*regulator k (1/(2*I))*(1+‖x‖)≤3*E := by
    calc
      _ ≤ A*(3*I)*(1+‖x‖) := by gcongr
      _ = _ := by unfold E; ring
  calc
    _ ≤ stageEnvelope C B k (N+1)*(3*E)^(M*k) := hf.trans (by
      apply mul_le_mul_of_nonneg_left
      · exact pow_le_pow_left₀ (by positivity) hFactor _
      · unfold stageEnvelope; positivity)
    _ = (stageEnvelope C B k (N+1)*3^(M*k))*E^(M*k) := by rw [mul_pow]; ring
    _ ≤ (Real.exp (tubeGrowthRate C B M*(k:ℝ)^2)*D^(3*B*k))*E^(M*k) :=
      mul_le_mul_of_nonneg_right (stage_coefficient_bound hC hD B M k N hk hN) (by positivity)
    _ ≤ (Real.exp (tubeGrowthRate C B M*(k:ℝ)^2)*E^(3*B*k))*E^(M*k) := by
      gcongr
    _ = _ := by rw [mul_assoc,←pow_add,show 3*B*k+M*k=(M+3*B)*k by ring]

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube
