/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.AllPairsCollapse

/-! # The full product formula for free cumulants

Nica--Speicher Theorem 14.4, equation (14.4), for arbitrary free
families. Exact simultaneous contraction fibers are combined with the
Kreweras connectedness characterization; no complement or cumulant
identity is assumed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Finset
open scoped BigOperators
namespace TruthMines.Core.Probability.FreeProbability

variable {α : Type*} [LinearOrder α] {s : Finset α}
variable {A : Type*} [Ring A] [Algebra ℂ A]

theorem cumulantPart_allPairs_product (φ : A →ₗ[ℂ] ℂ) (a b : α → A) (P : NCPartition s) :
    cumulantPart φ (fun i=>a i*b i) P=
      ∑ R∈(univ : Finset (NCPartition (alternatingSet s))).filter (fun R=>allPairsCollapseNC R=P),
        cumulantPart φ (alternatingWord a b) R := by
  classical
  let F (T : NCPartition s) := ∑ R∈(univ : Finset (NCPartition (alternatingSet s))).filter (fun R=>allPairsCollapseNC R=T),
    cumulantPart φ (alternatingWord a b) R
  let g : NCPartition s→ℂ := momentPart φ (fun i=>a i*b i)
  have hF (T : NCPartition s) : g T=∑ V∈Iic T,F V := by
    change momentPart φ (fun i=>a i*b i) T=_
    rw [← inflate_momentPart φ a b T,momentPart_sum]
    have he : Iic (inflateNC T)=
        (univ : Finset (NCPartition (alternatingSet s))).filter (fun R=>allPairsCollapseNC R ≤ T) := by
      ext R
      simp only [mem_Iic,mem_filter,mem_univ,true_and,allPairsCollapse_le_iff]
    rw [he,Finset.sum_filter]
    simp only [F,Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro R _
    rw [Finset.sum_ite_eq]
    simp only [mem_Iic]
  exact (IncidenceAlgebra.moebius_inversion_bot F g hF P).symm

theorem free_multiplication_cumulant (s : Finset α) (hs : s.Nonempty)
    (φ : A →ₗ[ℂ] ℂ) (hφ : φ 1=1) (S : Bool → Subalgebra ℂ A) (hFree : FreelyIndependent φ S)
    (a b : α → A) (ha : ∀ i,a i∈S false) (hb : ∀ i,b i∈S true) :
    freeCum φ (fun i=>a i*b i) s=
      ∑ P : NCPartition s,cumulantPart φ a P*cumulantPart φ b (kreweras P) := by
  classical
  rw [freeCum,cumulantPart_allPairs_product,Finset.sum_filter]
  have hz : (∑ R : NCPartition (alternatingSet s),if allPairsCollapseNC R=⊤ then cumulantPart φ (alternatingWord a b) R else 0)=
      ∑ R : NCPartition (alternatingSet s),if TagHomogeneous R.val then
        (if allPairsCollapseNC R=⊤ then cumulantPart φ (alternatingWord a b) R else 0) else 0 := by
    apply Finset.sum_congr rfl
    intro R _
    by_cases h : TagHomogeneous R.val
    · rw [ite_eq_left h]
    · rw [ite_eq_right h,alternating_not_homogeneous_zero φ hφ S hFree a b ha hb R h]
      split_ifs <;> rfl
  rw [hz,← Finset.sum_filter,Finset.sum_subtype (p:=fun R : NCPartition (alternatingSet s)=>TagHomogeneous R.val) _ (by simp)]
  let e : CompatiblePairs s ≃ HomogeneousAlternating s := Equiv.ofBijective _ compatibleToAlternating_bijective
  rw [← e.sum_comp]
  have he (p : CompatiblePairs s) : cumulantPart φ (alternatingWord a b) (e p).val=
      cumulantPart φ a p.1*cumulantPart φ b p.2.val :=
    alternatingUnion_cumulantPart φ a b p.1 p.2.val ((gapCompatible_iff_le _ _).mpr p.2.property)
  have hc (p : CompatiblePairs s) : allPairsCollapseNC (e p).val=⊤ ↔ p.2.val=kreweras p.1 :=
    (allPairsCollapse_alternating_top_iff p.1 p.2.val ((gapCompatible_iff_le _ _).mpr p.2.property)).trans
      (joinConnected_iff_kreweras p.2.property hs)
  simp_rw [he,hc]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro P _
  change (∑ Q : {Q : NCPartition s // Q ≤ kreweras P},if Q.val=kreweras P then cumulantPart φ a P*cumulantPart φ b Q.val else 0)=_
  rw [Finset.sum_eq_single (⟨kreweras P,le_rfl⟩ : {Q : NCPartition s // Q ≤ kreweras P})]
  · rw [ite_eq_left rfl]
  · intro Q _ hQ
    rw [ite_eq_right (fun he=>hQ (Subtype.ext he))]
  · intro h
    exact False.elim (h (mem_univ _))

end TruthMines.Core.Probability.FreeProbability
