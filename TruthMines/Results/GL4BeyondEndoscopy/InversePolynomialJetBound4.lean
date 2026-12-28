-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.FlatJetPasting4
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Local polynomial-growth control of the reciprocal of a smooth denominator -/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter
open scoped Classical BigOperators Topology

namespace TruthMines.Results.GL4BeyondEndoscopy

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem inverseRealJetBound4 (n i : ℕ) (hi : i≤n) (x : ℝ) :
    ‖iteratedFDeriv ℝ i (fun s : ℝ=>s⁻¹) x‖ ≤ (n.factorial:ℝ)*(max 1 |x|⁻¹)^(n+1) := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_eq_iterate,iter_deriv_inv,norm_mul,norm_mul,
    norm_pow,norm_neg,norm_one,one_pow,one_mul,Real.norm_natCast,norm_zpow,Real.norm_eq_abs,
    show (-1-(i:ℤ))= -((i+1:ℕ):ℤ) by push_cast; ring,zpow_neg,zpow_natCast,←inv_pow]
  have hmax : 1≤max 1 |x|⁻¹ := le_max_left _ _
  apply mul_le_mul
  · exact_mod_cast Nat.factorial_le hi
  · exact (pow_le_pow_left₀ (by positivity) (le_max_right 1 |x|⁻¹) _).trans
      (pow_le_pow_right₀ hmax (by omega))
  · positivity
  · positivity

/-- A compact set controls the ordinary jets of the numerator and
denominator, and the only singularity in the quotient jets is a
polynomial in the inverse denominator. -/
theorem exists_inverseSmoothJetBound4 (S : E→ℝ) (G : E→F) (U K : Set E)
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K⊆U)
    (hS : ContDiff ℝ (⊤:ℕ∞) S) (hG : ContDiffOn ℝ (⊤:ℕ∞) G U) (n : ℕ) :
    ∃ C : ℝ,0<C ∧ ∀ (i : ℕ),i≤n→∀ x∈K,S x≠0→
      ‖iteratedFDeriv ℝ i (fun y=>(S y)⁻¹ • G y) x‖≤C*(max 1 |S x|⁻¹)^(n+1) := by
  obtain ⟨A,hA,hAb⟩ := exists_compactJetBound4 S Set.univ K isOpen_univ hK (subset_univ _) hS.contDiffOn n
  obtain ⟨B,hB,hBb⟩ := exists_compactJetBound4 G U K hU hK hKU hG n
  let V : Set E := {x|S x≠0}
  have hV : IsOpen V := isOpen_ne_fun hS.continuous continuous_const
  let W : Set ℝ := {0}ᶜ
  have hW : IsOpen W := isOpen_compl_singleton
  have hInv : ContDiffOn ℝ (⊤:ℕ∞) (fun x : ℝ=>x⁻¹) W := contDiffOn_inv ℝ
  have hMaps : MapsTo S V W := fun x hx=>hx
  have hComp : ContDiffOn ℝ (⊤:ℕ∞) (fun x=>(S x)⁻¹) V := hInv.comp hS.contDiffOn hMaps
  let C₀ := (n.factorial:ℝ)*(n.factorial:ℝ)*A^n
  have hC₀ : 0<C₀ := by unfold C₀; positivity
  have hI (i : ℕ) (hi : i≤n) (x : E) (hx : x∈K) (hs : S x≠0) :
      ‖iteratedFDeriv ℝ i (fun y=>(S y)⁻¹) x‖≤C₀*(max 1 |S x|⁻¹)^(n+1) := by
    have hxV : x∈V := hs
    have hxW : S x∈W := hs
    let M := max 1 |S x|⁻¹
    have hM : 1≤M := le_max_left _ _
    have h₁ (j : ℕ) (hj : j ≤ i) :
        ‖iteratedFDerivWithin ℝ j (fun x : ℝ=>x⁻¹) W (S x)‖≤(n.factorial:ℝ)*M^(n+1) := by
      rw [iteratedFDerivWithin_of_isOpen j hW hxW]
      exact inverseRealJetBound4 n j (hj.trans hi) _
    have h₂ (j : ℕ) (hj : 1 ≤ j) (hji : j ≤ i) :
        ‖iteratedFDerivWithin ℝ j S V x‖≤A^j := by
      rw [iteratedFDerivWithin_of_isOpen j hV hxV]
      exact (hAb j (hji.trans hi) x hx).trans (by
        simpa only [pow_one] using (pow_le_pow_right₀ hA hj : A^1≤A^j))
    have hc := norm_iteratedFDerivWithin_comp_le hInv (hS.contDiffOn (s:=V))
      (by exact_mod_cast (le_top : (i:ℕ∞)≤⊤)) hW.uniqueDiffOn hV.uniqueDiffOn hMaps hxV h₁ h₂
    rw [iteratedFDerivWithin_of_isOpen i hV hxV] at hc
    apply hc.trans
    unfold C₀
    calc
      _ ≤ (n.factorial:ℝ)*((n.factorial:ℝ)*M^(n+1))*A^n := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hi) (by positivity)
        · exact pow_le_pow_right₀ hA hi
        · positivity
        · positivity
      _ = _ := by ring
  refine ⟨(2:ℝ)^n*C₀*B,by positivity,fun i hi x hx hs=>?_⟩
  let M := max 1 |S x|⁻¹
  let Ω := U∩V
  have hΩ : IsOpen Ω := hU.inter hV
  have hxΩ : x∈Ω := ⟨hKU hx,hs⟩
  have hProd := norm_iteratedFDerivWithin_smul_le (s:=Ω) (hComp.mono inter_subset_right)
    (hG.mono inter_subset_left) hΩ.uniqueDiffOn hxΩ
      (n:=i) (by exact_mod_cast (le_top : (i:ℕ∞)≤⊤))
  simp_rw [iteratedFDerivWithin_of_isOpen (𝕜:=ℝ) _ hΩ hxΩ] at hProd
  apply hProd.trans
  calc
    _ ≤ ∑ j∈Finset.range (i+1),(i.choose j:ℝ)*(C₀*M^(n+1))*B := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' : j ≤ i := by have := Finset.mem_range.mp hj; omega
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hI j (hj'.trans hi) x hx hs) (by positivity))
        (hBb _ (by omega) x hx) (norm_nonneg _) (by positivity)
    _ = (2:ℝ)^i*(C₀*M^(n+1))*B := by
      simp_rw [←Finset.sum_mul]
      rw [←Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]
    _ ≤ _ := by
      calc
        _ ≤ (2:ℝ)^n*(C₀*M^(n+1))*B := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) (by positivity)) (by positivity)
        _ = _ := by ring

end TruthMines.Results.GL4BeyondEndoscopy
