-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.QuarticAFEFlatWeight4
public import TruthMines.Results.GL4BeyondEndoscopy.FlatJetPasting4
public import TruthMines.Results.GL4BeyondEndoscopy.QuarticSignatureOpen4

/-! # Flat AFE weights on the true coefficient space, across all signatures and the entire swallowtail -/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter
open scoped Classical BigOperators Topology

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "V3" => Fin 3→ℝ

theorem quarticDiscPoly_contDiff4 (c : ℝ) : ContDiff ℝ (⊤:ℕ∞) (fun x : V3=>quarticDiscPoly x c) := by
  unfold quarticDiscPoly
  fun_prop

def coefficientFlatAFEWeight4 (c m α : ℝ) (b : V3) : ℂ :=
  signedFlatAFEWeight4 (quarticRealSignatureR2 b c) m α (quarticDiscPoly b c)

private def coefficientSignatureFin4 (c : ℝ) (b : V3) : Fin 3 :=
  ⟨quarticRealSignatureR2 b c,by have := quarticRealSignatureR2_le4 b c; omega⟩

private theorem coefficientJetPasting4 (c m α : ℝ) (hc : c≠0) (hm : 1≤m) (hα : 0<α) (hα' : α<1) :
    ContDiff ℝ (⊤:ℕ∞) (coefficientFlatAFEWeight4 c m α) ∧
      ∀ n b,iteratedFDeriv ℝ n (coefficientFlatAFEWeight4 c m α) b=
        iteratedFDeriv ℝ n (fun x : V3=>signedFlatAFEWeight4 (quarticRealSignatureR2 b c) m α (quarticDiscPoly x c)) b := by
  let B (r : Fin 3) := fun x : V3=>signedFlatAFEWeight4 r m α (quarticDiscPoly x c)
  let σ := coefficientSignatureFin4 c
  let W := {b : V3|quarticDiscPoly b c=0}
  have hB (r : Fin 3) : ContDiff ℝ (⊤:ℕ∞) (B r) :=
    (signedFlatAFEWeight4_contDiff r (by omega) m α hm hα hα').comp (quarticDiscPoly_contDiff4 c)
  have hσ (x : V3) (hx : x∉W) : σ =ᶠ[𝓝 x] fun _=>σ x := by
    filter_upwards [quarticRealSignatureR2_eventuallyEq x c hc hx] with b hb
    exact Fin.ext hb
  have hW (x : V3) (hx : x∈W) (r : Fin 3) (n : ℕ) : iteratedFDeriv ℝ n (B r) x=0 := by
    have hx0 : quarticDiscPoly x c=0 := hx
    obtain ⟨A,hA,hAb⟩ := exists_compactJetBound4 (fun b : V3=>quarticDiscPoly b c) Set.univ {x}
      isOpen_univ isCompact_singleton (subset_univ _) (quarticDiscPoly_contDiff4 c).contDiffOn n
    have h₁ (i : ℕ) (hi : i≤ n) :
        ‖iteratedFDeriv ℝ i (signedFlatAFEWeight4 r m α) (quarticDiscPoly x c)‖≤0 := by
      obtain ⟨C,hC,hCb⟩ := signedFlatAFEWeight4_jetBound r (by omega) α hα hα' i 0 1 1
      have h := hCb m hm (quarticDiscPoly x c) (by simp [hx0])
      simpa [hx0] using h
    have h₂ (i : ℕ) (hi₁ : 1≤ i) (hi₂ : i≤ n) : ‖iteratedFDeriv ℝ i (fun b : V3=>quarticDiscPoly b c) x‖≤A^i :=
      (hAb i hi₂ x (mem_singleton x)).trans (by simpa only [pow_one] using (pow_le_pow_right₀ hA hi₁ : A^1≤A^i))
    have h := norm_iteratedFDeriv_comp_le (signedFlatAFEWeight4_contDiff r (by omega) m α hm hα hα')
      (quarticDiscPoly_contDiff4 c) (by exact_mod_cast (le_top : (n:ℕ∞)≤⊤)) x h₁ h₂
    apply norm_eq_zero.mp
    exact le_antisymm (by simpa only [B,Function.comp_def,mul_zero,zero_mul] using h) (norm_nonneg _)
  exact contDiff_finiteFlatPasting4 B σ W hB hσ hW

theorem coefficientFlatAFEWeight4_contDiff (c m α : ℝ) (hc : c≠0) (hm : 1≤m) (hα : 0<α) (hα' : α<1) :
    ContDiff ℝ (⊤:ℕ∞) (coefficientFlatAFEWeight4 c m α) :=
  (coefficientJetPasting4 c m α hc hm hα hα').1

theorem coefficientFlatAFEWeight4_jetBound (c α : ℝ) (hc : c≠0) (hα : 0<α) (hα' : α<1)
    (K : Set V3) (hK : IsCompact K) (n N P : ℕ) :
    ∃ C : ℝ,0<C ∧ ∀ m : ℝ,1≤m→∀ i≤ n,∀ b∈K,
      ‖iteratedFDeriv ℝ i (coefficientFlatAFEWeight4 c m α) b‖≤
        C*m^(-(N:ℝ))*|quarticDiscPoly b c|^(P:ℝ) := by
  obtain ⟨R,hR⟩ := hK.bddAbove_image ((quarticDiscPoly_contDiff4 c).continuous.abs.continuousOn)
  obtain ⟨A,hA,hAb⟩ := exists_compactJetBound4 (fun b : V3=>quarticDiscPoly b c) Set.univ K
    isOpen_univ hK (subset_univ _) (quarticDiscPoly_contDiff4 c).contDiffOn n
  have h (r : Fin 3) (i : Fin (n+1)) :=
    signedFlatAFEWeight4_jetBound r (by omega) α hα hα' i N P R
  let B := fun r i=>(h r i).choose
  have hB (r : Fin 3) (i : Fin (n+1)) := (h r i).choose_spec
  let M := 1+∑ r,∑ i,B r i
  have hM : 0<M := zero_lt_one.trans_le (le_add_of_nonneg_right (Finset.sum_nonneg fun r _=>Finset.sum_nonneg fun i _=>(hB r i).1.le))
  refine ⟨(n.factorial:ℝ)*M*A^n,by positivity,fun m hm i hi b hb=>?_⟩
  let r := coefficientSignatureFin4 c b
  have hP := (coefficientJetPasting4 c m α hc hm hα hα').2 i b
  rw [hP]
  have hD : |quarticDiscPoly b c|≤R := hR ⟨b,hb,rfl⟩
  let E := m^(-(N:ℝ))*|quarticDiscPoly b c|^(P:ℝ)
  have hE : 0≤E := by unfold E; positivity
  have h₁ (j : ℕ) (hj : j≤ i) :
      ‖iteratedFDeriv ℝ j (signedFlatAFEWeight4 r m α) (quarticDiscPoly b c)‖≤M*E := by
    let l : Fin (n+1) := ⟨j,by omega⟩
    have ha := (hB r l).2 m hm (quarticDiscPoly b c) hD
    have hle : B r l≤M :=
      ((Finset.single_le_sum (f:=B r) (fun i _=>(hB r i).1.le) (Finset.mem_univ l)).trans
        (Finset.single_le_sum (f:=fun r=>∑ i,B r i) (fun r _=>Finset.sum_nonneg fun i _=>(hB r i).1.le) (Finset.mem_univ r))).trans
        (by unfold M; linarith)
    exact ha.trans (by change B r l*m^(-(N:ℝ))*|quarticDiscPoly b c|^(P:ℝ)≤M*E; unfold E; rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hle hE)
  have h₂ (j : ℕ) (hj₁ : 1≤ j) (hj₂ : j≤ i) : ‖iteratedFDeriv ℝ j (fun b : V3=>quarticDiscPoly b c) b‖≤A^j :=
    (hAb j (hj₂.trans hi) b hb).trans (by simpa only [pow_one] using (pow_le_pow_right₀ hA hj₁ : A^1≤A^j))
  have hC := norm_iteratedFDeriv_comp_le (signedFlatAFEWeight4_contDiff r (by omega) m α hm hα hα')
    (quarticDiscPoly_contDiff4 c) (by exact_mod_cast (le_top : (i:ℕ∞)≤⊤)) b h₁ h₂
  change ‖iteratedFDeriv ℝ i ((signedFlatAFEWeight4 r m α) ∘ fun b : V3=>quarticDiscPoly b c) b‖≤_
  apply hC.trans
  calc
    _ ≤ (n.factorial:ℝ)*(M*E)*A^n := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hi) (by positivity)
      · exact pow_le_pow_right₀ hA hi
      · positivity
      · positivity
    _ = _ := by unfold E; ring

end TruthMines.Results.GL4BeyondEndoscopy
