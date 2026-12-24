module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.PowerSums
public import Mathlib.Data.Fintype.BigOperators

/-!
# Power-sum detection with a second-moment bound

The multiplicities of nearby poles determine the length of the Turán block. Distant poles
are controlled by their second moment, losing only a geometric factor in the block index.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Complex
open scoped BigOperators Classical

private theorem finite_weighted_turan {α : Type*} (S : Finset α) (m : α → ℕ) (p : α → ℂ)
    (M : ℕ) (hM : (∑ z ∈ S, m z) ≤ M)
    (hlarge : ∃ z ∈ S, 0 < m z ∧ 1/3 ≤ ‖p z‖) :
    ∃ l ∈ Finset.Icc (M+1) (M+∑ z ∈ S,m z),
      Real.exp (-13*(M:ℝ)) ≤ ‖∑ z ∈ S,(m z:ℂ)*(p z)^l‖ := by
  classical
  let ι := Σ z : S, Fin (m z)
  let u : ι → ℂ := fun i => p i.1
  have hcard : Fintype.card ι = ∑ z ∈ S,m z := by
    simp [ι,Fintype.card_sigma,Finset.sum_attach]
  have humax : ∃ i, 1/3 ≤ ‖u i‖ := by
    obtain ⟨z,hz,hm,hp⟩ := hlarge
    exact ⟨⟨⟨z,hz⟩,⟨0,hm⟩⟩,hp⟩
  obtain ⟨l,hl,hlb⟩ := turan_power_sum u humax M (hcard.trans_le hM)
  rw [hcard] at hl
  refine ⟨l,hl,?_⟩
  have he : (∑ i : ι, (u i)^l) = ∑ z ∈ S,(m z:ℂ)*(p z)^l := by
    simp [ι,u,Fintype.sum_sigma,nsmul_eq_mul]
    exact Finset.sum_attach S (fun z => (m z:ℂ)*(p z)^l)
  rwa [he] at hlb

/-- A weighted power sum is detected in the block M+1 through 2M by a second-moment
bound, without bounding the total number of far-away terms. -/
theorem weighted_power_sum_detection {α : Type*} (S : Finset α)
    (m : α → ℕ) (p : α → ℂ) {A B : ℝ} (hA : 3 ≤ A) (_hB : 0 ≤ B)
    (M : ℕ) (hM : 1 ≤ M) (hMass : A^2*B ≤ M)
    (hsecond : (∑ z ∈ S,(m z:ℝ)*‖p z‖^2) ≤ B)
    (hlarge : ∃ z ∈ S, 0 < m z ∧ 1/3 ≤ ‖p z‖) :
    ∃ l ∈ Finset.Icc (M+1) (2*M), Real.exp (-13*(M:ℝ)) -
      B*(1/A)^(M-1) ≤ ‖∑ z ∈ S,(m z:ℂ)*(p z)^l‖ := by
  classical
  let T := S.filter (fun z => 1/A ≤ ‖p z‖)
  let U := S.filter (fun z => ¬1/A ≤ ‖p z‖)
  have hA0 : 0 < A := by linarith
  have hA1 : 1 ≤ A := by linarith
  have hInv0 : 0 ≤ 1/A := by positivity
  have hInv1 : 1/A ≤ 1 := (div_le_one hA0).mpr hA1
  have hcount : (∑ z ∈ T,m z) ≤ M := by
    have hc : ((∑ z ∈ T,m z):ℝ) ≤ (M:ℝ) := by
      calc
        _ ≤ ∑ z ∈ T, A^2*((m z:ℝ)*‖p z‖^2) := by
          apply Finset.sum_le_sum
          intro z hz
          have hp := (Finset.mem_filter.mp hz).2
          have hp' : 1 ≤ A*‖p z‖ := by
            exact (div_le_iff₀ hA0).mp hp |>.trans_eq (mul_comm _ _)
          have hp2 : 1 ≤ A^2*‖p z‖^2 := by
            rw [← mul_pow]
            nlinarith
          nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (m z)) (sub_nonneg.mpr hp2)]
        _ = A^2*∑ z ∈ T,(m z:ℝ)*‖p z‖^2 := (Finset.mul_sum ..).symm
        _ ≤ A^2*B := mul_le_mul_of_nonneg_left
          ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)).trans hsecond)
          (by positivity)
        _ ≤ _ := hMass
    exact_mod_cast hc
  have hlargeT : ∃ z ∈ T, 0 < m z ∧ 1/3 ≤ ‖p z‖ := by
    obtain ⟨z,hz,hm,hp⟩ := hlarge
    exact ⟨z,Finset.mem_filter.mpr ⟨hz,((div_le_div_of_nonneg_left (by norm_num) (by norm_num) hA)).trans hp⟩,hm,hp⟩
  obtain ⟨l,hl,hPower⟩ := finite_weighted_turan T m p M hcount hlargeT
  have hl0 := (Finset.mem_Icc.mp hl).1
  have hl1 := (Finset.mem_Icc.mp hl).2
  refine ⟨l,Finset.mem_Icc.mpr ⟨hl0,by omega⟩,?_⟩
  have hFar : ‖∑ z ∈ U,(m z:ℂ)*(p z)^l‖ ≤ B*(1/A)^(M-1) := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ z ∈ U,(m z:ℝ)*‖p z‖^2*(1/A)^(M-1) := by
        apply Finset.sum_le_sum
        intro z hz
        have hp : ‖p z‖ ≤ 1/A := le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hz).2)
        rw [norm_mul,norm_pow,Complex.norm_natCast,show l=2+(l-2) by omega,pow_add]
        have hp' : ‖p z‖^(l-2) ≤ (1/A)^(M-1) :=
          (pow_le_pow_left₀ (norm_nonneg _) hp _).trans (pow_le_pow_of_le_one hInv0 hInv1 (by omega))
        nlinarith [mul_nonneg (show 0≤(m z:ℝ)*‖p z‖^2 by positivity) (sub_nonneg.mpr hp')]
      _ = _ * (1/A)^(M-1) := (Finset.sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)).trans hsecond)
        (by positivity)
  have hsplit : (∑ z ∈ T,(m z:ℂ)*(p z)^l) + (∑ z ∈ U,(m z:ℂ)*(p z)^l) =
      ∑ z ∈ S,(m z:ℂ)*(p z)^l := Finset.sum_filter_add_sum_filter_not _ _ _
  have htriangle := norm_sub_le (∑ z ∈ S,(m z:ℂ)*(p z)^l) (∑ z ∈ U,(m z:ℂ)*(p z)^l)
  rw [← hsplit,add_sub_cancel_right,hsplit] at htriangle
  linarith

end TruthMines.Core.NumberTheory.Analytic
