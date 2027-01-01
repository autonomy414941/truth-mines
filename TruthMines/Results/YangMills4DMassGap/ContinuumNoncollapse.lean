/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.ContinuumBoxContraction
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Covariance
import Mathlib.Tactic

/-! # A genuine low-energy spectral weight criterion

For the actual positive transfer and its complete Hilbert basis,
a centered slab pair with a positive normalized vacuum covariance
forces spectral weight below a fixed physical energy in both
vectors. This is the spectral step of the local non-collapse
argument. The positive *local* covariance (from a proved observation
/ RG transport estimate), its support size and normalization are
separate inputs; finite-link nonvanishing is not used instead. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Set
open scoped Topology NNReal InnerProductSpace BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.PhysicalScaleLimit
namespace TruthMines.Results.YangMills4DMassGap.ContinuumBridge

section Spectral
attribute [local instance] Classical.propDecidable

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : ThermalTransfer H)

/-- The exact squared Hilbert-basis weight in excited modes with
energy at most the cutoff, expressed by normalized transfer
eigenvalues. The top mode is excluded. -/
def excitedWeight (i : T.Index) (r : ℝ) (x : H) : ℝ := by
  classical
  exact ∑' j,if j≠i ∧ r*T.value i≤T.value j then ‖⟪T.basis j,x⟫_ℂ‖^2 else 0

theorem excitedWeight_summable (i : T.Index) (r : ℝ) (x : H) :
    Summable (fun j=>if j≠i ∧ r*T.value i≤T.value j then ‖⟪T.basis j,x⟫_ℂ‖^2 else 0) := by
  classical
  apply Summable.of_nonneg_of_le _ _ (hasSum_sq_basis T.basis x).summable
  · intro j
    split <;> positivity
  · intro j
    split <;> simp

/-- Spectral split of the actual propagated vector, with no finite
rank assumption. Above the energy cutoff, the eigenvalue ratios
are bounded by r. -/
theorem propagated_norm_sq_le_excitedWeight (i : T.Index)
    (hi : 0<T.value i) (htop : ∀ j,T.value j≤T.value i)
    {r : ℝ} (hr : 0≤r) (n : ℕ) (x : H) (hx : ⟪T.basis i,x⟫_ℂ=0) :
    ‖(T.op^n) x‖^2≤T.value i^(2*n)*(excitedWeight T i r x+r^(2*n)*‖x‖^2) := by
  classical
  have Hlow := (excitedWeight_summable T i r x).hasSum
  change HasSum (fun j=>if j≠i ∧ r*T.value i≤T.value j then ‖⟪T.basis j,x⟫_ℂ‖^2 else 0)
    (excitedWeight T i r x) at Hlow
  have H := (Hlow.add ((hasSum_sq_basis T.basis x).mul_left (r^(2*n)))).mul_left (T.value i^(2*n))
  apply hasSum_le (fun j=>?_) (hasSum_sq_basis T.basis ((T.op^n) x)) H
  rw [←T.self_pow,T.op_pow_basis,inner_smul_left,norm_mul,RCLike.norm_conj,
    Complex.norm_real,Real.norm_of_nonneg (pow_nonneg (T.nonneg _) _)]
  change (T.value j^n*‖⟪T.basis j,x⟫_ℂ‖)^2≤
    T.value i^(2*n)*((if j≠i ∧ r*T.value i≤T.value j then ‖⟪T.basis j,x⟫_ℂ‖^2 else 0)+
      r^(2*n)*‖⟪T.basis j,x⟫_ℂ‖^2)
  by_cases hj:j=i
  · subst j
    simp [hx]
  · by_cases hl:r*T.value i≤T.value j
    · rw [ite_eq_left ⟨hj,hl⟩]
      calc
        _ = T.value j^(2*n)*‖⟪T.basis j,x⟫_ℂ‖^2 := by rw [mul_pow,←pow_mul,Nat.mul_comm]
        _ ≤ T.value i^(2*n)*‖⟪T.basis j,x⟫_ℂ‖^2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (T.nonneg _) (htop _) _) (sq_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
    · rw [ite_eq_right (fun H=>hl H.2),zero_add]
      calc
        _ = T.value j^(2*n)*‖⟪T.basis j,x⟫_ℂ‖^2 := by rw [mul_pow,←pow_mul,Nat.mul_comm]
        _ ≤ (r*T.value i)^(2*n)*‖⟪T.basis j,x⟫_ℂ‖^2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (T.nonneg _) (le_of_not_ge hl) _) (sq_nonneg _)
        _ = _ := by rw [mul_pow];ring

private theorem weight_of_cross_covariance_left (i : T.Index)
    (hi : 0<T.value i) (htop : ∀ j,T.value j≤T.value i)
    {r κ : ℝ} (hr : 0≤r) (hκ : 0<κ) (n : ℕ) (x y : H)
    (hx : ⟪T.basis i,x⟫_ℂ=0) (hxnorm : ‖x‖≤1) (hynorm : ‖y‖≤1)
    (hc : κ*T.value i^n≤‖⟪y,(T.op^n) x⟫_ℂ‖)
    (htail : r^(2*n)≤κ^2/2) :
    κ^2/2≤excitedWeight T i r x := by
  have hprop : κ*T.value i^n≤‖(T.op^n) x‖ :=
    hc.trans ((norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hynorm))
  have hsq : (κ*T.value i^n)^2≤‖(T.op^n) x‖^2 :=
    pow_le_pow_left₀ (mul_nonneg hκ.le (pow_nonneg hi.le _)) hprop 2
  have hbound := hsq.trans (propagated_norm_sq_le_excitedWeight T i hi htop hr n x hx)
  rw [mul_pow,←pow_mul,Nat.mul_comm n 2] at hbound
  have he : κ^2≤excitedWeight T i r x+r^(2*n)*‖x‖^2 := by
    apply (le_of_mul_le_mul_left · (pow_pos hi (2*n)))
    simpa only [mul_comm (κ^2) (T.value i ^ (2*n))] using hbound
  have hsmall : r^(2*n)*‖x‖^2≤κ^2/2 :=
    (mul_le_of_le_one_right (pow_nonneg hr _) (pow_le_one₀ (norm_nonneg _) hxnorm)).trans htail
  linarith

/-- Genuine two-sided low-energy spectral weight from a normalized
local slab covariance. For a physical cutoff E and lattice spacing
a take r=exp(-aE); the native period power handles the high-energy
tail. The covariance and norm/centering inputs are explicit. -/
theorem excitedWeight_of_local_covariance (i : T.Index)
    (hi : 0<T.value i) (htop : ∀ j,T.value j≤T.value i)
    {r κ : ℝ} (hr : 0≤r) (hκ : 0<κ) (n : ℕ) (x y : H)
    (hx : ⟪T.basis i,x⟫_ℂ=0) (hy : ⟪T.basis i,y⟫_ℂ=0)
    (hxnorm : ‖x‖≤1) (hynorm : ‖y‖≤1)
    (hc : κ*T.value i^n≤‖⟪y,(T.op^n) x⟫_ℂ‖)
    (htail : r^(2*n)≤κ^2/2) :
    κ^2/2≤excitedWeight T i r x ∧ κ^2/2≤excitedWeight T i r y := by
  refine ⟨weight_of_cross_covariance_left T i hi htop hr hκ n x y hx hxnorm hynorm hc htail,
    weight_of_cross_covariance_left T i hi htop hr hκ n y x hy hynorm hxnorm ?_ htail⟩
  rw [←T.self_pow, norm_inner_symm]
  exact hc

/-- The spectral weight cannot be positive unless the selected
non-vacuum energy interval contains an actual transfer mode. -/
theorem exists_excited_of_weight (i : T.Index) (r : ℝ) (x : H)
    (h : 0<excitedWeight T i r x) :
    ∃ j:T.Index,j≠i ∧ r*T.value i≤T.value j := by
  classical
  by_contra H
  have E (j : T.Index) :
      (if j≠i ∧ r*T.value i≤T.value j then ‖⟪T.basis j,x⟫_ℂ‖^2 else 0)=0 := by
    split
    · rename_i hh
      exact False.elim (H ⟨j,hh.1,hh.2⟩)
    · rfl
  unfold excitedWeight at h
  simp only [E,tsum_zero,lt_irrefl] at h

end Spectral

section Limit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Nonzero connected covariance of a surviving actual state is
an excitation in the native vacuum complement. -/
theorem vacuumOrthogonal_nontrivial_of_connected (U : ℝ≥0→H→L[ℂ]H)
    (Ω : H) (hΩ : ‖Ω‖=1) (hinv : ∀ t,U t Ω=Ω)
    (x : H) (t : ℝ≥0) (h : connected U Ω x t≠0) :
    ∃ y : vacuumOrthogonal Ω,y≠0 := by
  let y := (vacuumOrthogonal Ω).orthogonalProjectionOnto x
  refine ⟨y,?_⟩
  intro hy
  have hCenter := coe_centered Ω hΩ x
  change (y:H)=x-(inner ℂ Ω x)•Ω at hCenter
  rw [hy,Submodule.coe_zero,eq_comm,sub_eq_zero] at hCenter
  have hunit : inner ℂ Ω Ω=1 := by
    rw [inner_self_eq_norm_sq_to_K,hΩ]
    norm_num
  apply h
  unfold connected
  rw [show x=(inner ℂ Ω x)•Ω from hCenter, map_smul,hinv,inner_smul_left,inner_smul_right,hunit]
  simp

/-- A uniform lower bound at a sampled fixed physical delay passes
to the actual connected limit and supplies a non-vacuum state. -/
theorem vacuumOrthogonal_nontrivial_of_covariance_limit
    (U : ℝ≥0→H→L[ℂ]H) (Ω : H) (hΩ : ‖Ω‖=1)
    (hinv : ∀ t,U t Ω=Ω) (x : H) (t : ℝ≥0) (v : ℕ→ℂ)
    (hlim : Tendsto v atTop (𝓝 (connected U Ω x t))) {κ : ℝ} (hκ : 0<κ)
    (hc : ∀ᶠ n in atTop,κ≤‖v n‖) : ∃ y : vacuumOrthogonal Ω,y≠0 := by
  have H := ge_of_tendsto ((continuous_norm.tendsto _).comp hlim) hc
  apply vacuumOrthogonal_nontrivial_of_connected U Ω hΩ hinv x t
  exact norm_ne_zero_iff.mp (hκ.trans_le H).ne'

end Limit
end TruthMines.Results.YangMills4DMassGap.ContinuumBridge
