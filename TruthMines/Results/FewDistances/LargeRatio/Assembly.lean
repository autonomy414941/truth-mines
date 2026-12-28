module

public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic

@[expose] public section

open Finset
namespace TruthMines.FewDistances.LargeRatio
namespace SWAssembly

def ActualClasses (E : Type*) [NormedAddCommGroup E]
    (n : ℕ) (I : Fin n → Type*) (X : ∀ i,I i → E) (r : ℝ) : Prop :=
  (∀ i p q,p≠q → ‖X i p-X i q‖=r) ∧
  ∀ i j,i≠j → ∀ p q,‖X i p-X j q‖=1

theorem seven_sample_blocks_third_class
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (I : Fin n → Type*) [∀ i,Fintype (I i)]
    (X : ∀ i,I i → E) (rep : ∀ i,I i) (r : ℝ) (rp : 0<r) (rs : r<1/2)
    (H : ActualClasses E n I X r)
    (short7 : ∀ P : Fin 7 → E,
      (∀ i j,i≠j → ‖P i-P j‖=1) → ∀ R : ℝ,2<R → ∀ B C : E,
      (∀ i,‖P i-B‖=R) → (∀ i,‖P i-C‖=R) → ‖C-B‖=R → False) :
    (∃ i,7≤Fintype.card (I i)) → n≤2 := by
  classical
  rintro ⟨i,N⟩
  by_contra! big
  let S := (Finset.univ : Finset (Fin n)).erase i
  have C : 1<S.card := by dsimp [S]; rw [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]; omega
  obtain ⟨j,J,k,K,jk⟩ := Finset.one_lt_card.mp C
  have ji := (Finset.mem_erase.mp J).1
  have ki := (Finset.mem_erase.mp K).1
  let f : Fin 7 → I i := (Fintype.equivFin (I i)).symm ∘ Fin.castLE N
  have fi : Function.Injective f :=
    (Fintype.equivFin (I i)).symm.injective.comp (Fin.castLE_injective N)
  let P (j : Fin 7) := r⁻¹ • X i (f j)
  have coeff (p q : E) : ‖r⁻¹ • p-r⁻¹ • q‖=r⁻¹*‖p-q‖ := by
    rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr rp)]
  have Q (a b : Fin 7) (ne : a≠b) : ‖P a-P b‖=1 := by
    dsimp [P]
    rw [coeff,H.1 _ _ _ (fi.ne ne),inv_mul_cancel₀ rp.ne']
  have iv : 2<r⁻¹ := by
    rw [←one_div,lt_div_iff₀ rp]
    linarith
  apply short7 P Q r⁻¹ iv (r⁻¹ • X j (rep j)) (r⁻¹ • X k (rep k))
  · intro l
    dsimp [P]
    rw [coeff,H.2 _ _ ji.symm,mul_one]
  · intro l
    dsimp [P]
    rw [coeff,H.2 _ _ ki.symm,mul_one]
  · rw [coeff,H.2 _ _ jk.symm,mul_one]

theorem normalized_short_class_assembly_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (r : ℝ)
    (rp : 0<r) (rs : r<1/2) (bound : ℕ) (hbound : 24≤bound)
    (eq8 : ∀ (J : Type) [Fintype J] (A : J→E),
      (∀ i j,i≠j → ‖A i-A j‖=1) → Fintype.card J≤8)
    (short7 : ∀ P : Fin 7 → E,
      (∀ i j,i≠j → ‖P i-P j‖=1) → ∀ R : ℝ,2<R → ∀ B C : E,
      (∀ i,‖P i-B‖=R) → (∀ i,‖P i-C‖=R) → ‖C-B‖=R → False)
    (long7 : ∀ (I : Fin 7→Type) [∀ i,Fintype (I i)] (X : ∀ i,I i→E),
      (∀ i,Nonempty (I i)) → (∀ i,Fintype.card (I i)≤8) →
      ActualClasses E 7 I X r → ∑ i,Fintype.card (I i)≤bound)
    (long8 : ∀ (I : Fin 8→Type) [∀ i,Fintype (I i)] (X : ∀ i,I i→E),
      (∀ i,Nonempty (I i)) → ActualClasses E 8 I X r → ∑ i,Fintype.card (I i)≤bound)
    (long5 : ∀ (I : Fin 5→Type) [∀ i,Fintype (I i)] (X : ∀ i,I i→E),
      (∀ i,Nonempty (I i)) → (∀ i,Fintype.card (I i)≤6) →
      ActualClasses E 5 I X r → ∑ i,Fintype.card (I i)≤bound)
    (long6 : ∀ (I : Fin 6→Type) [∀ i,Fintype (I i)] (X : ∀ i,I i→E),
      (∀ i,Nonempty (I i)) → (∀ i,Fintype.card (I i)≤6) →
      ActualClasses E 6 I X r → ∑ i,Fintype.card (I i)≤bound)
    (n : ℕ) (I : Fin n→Type) [∀ i,Fintype (I i)]
    (X : ∀ i,I i→E) (inh : ∀ i,Nonempty (I i))
    (H : ActualClasses E n I X r) : ∑ i,Fintype.card (I i)≤bound := by
  classical
  let rep (i : Fin n) : I i := Classical.choice (inh i)
  have re (i j) (ne : i≠j) : ‖X i (rep i)-X j (rep j)‖=1 := H.2 i j ne _ _
  have n8 := eq8 (Fin n) (fun i=>X i (rep i)) re
  rw [Fintype.card_fin] at n8
  have cap (i) : Fintype.card (I i)≤8 := by
    apply eq8 (I i) (fun p=>r⁻¹ • X i p)
    intro p q ne
    rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr rp),H.1 _ _ _ ne,
      inv_mul_cancel₀ rp.ne']
  have short := seven_sample_blocks_third_class n I X rep r rp rs H short7
  by_cases bp : ∃ i,7≤Fintype.card (I i)
  · have c : (∑ i,Fintype.card (I i))≤8*n :=
      (Finset.sum_le_sum (s:=Finset.univ) (fun i _=>cap i)).trans (by simp [Nat.mul_comm])
    linarith [short bp,hbound]
  have sm (i) : Fintype.card (I i)≤6 := by
    by_contra! P
    exact bp ⟨i,P⟩
  by_cases a : n=5
  · subst n; exact long5 I X inh sm H
  by_cases b : n=6
  · subst n; exact long6 I X inh sm H
  by_cases c : n=7
  · subst n; exact long7 I X inh cap H
  by_cases d : n=8
  · subst n; exact long8 I X inh H
  have L : n≤4 := by omega
  have G : (∑ i,Fintype.card (I i))≤6*n :=
    (Finset.sum_le_sum (s:=Finset.univ) (fun i _=>sm i)).trans (by simp [Nat.mul_comm])
  linarith [hbound]

theorem large_ratio_normalized_class_assembly
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (r : ℝ)
    (rp : 0<r) (rs : r<1/2)
    (eq8 : ∀ (J : Type) [Fintype J] (A : J→E),
      (∀ i j,i≠j → ‖A i-A j‖=1) → Fintype.card J≤8)
    (short7 : ∀ P : Fin 7 → E,
      (∀ i j,i≠j → ‖P i-P j‖=1) → ∀ R : ℝ,2<R → ∀ B C : E,
      (∀ i,‖P i-B‖=R) → (∀ i,‖P i-C‖=R) → ‖C-B‖=R → False)
    (long7 : ∀ (I : Fin 7→Type) [∀ i,Fintype (I i)] (X : ∀ i,I i→E),
      (∀ i,Nonempty (I i)) → (∀ i,Fintype.card (I i)≤8) →
      ActualClasses E 7 I X r → ∑ i,Fintype.card (I i)≤25)
    (long8 : ∀ (I : Fin 8→Type) [∀ i,Fintype (I i)] (X : ∀ i,I i→E),
      (∀ i,Nonempty (I i)) → ActualClasses E 8 I X r → ∑ i,Fintype.card (I i)≤25)
    (long5 : ∀ (I : Fin 5→Type) [∀ i,Fintype (I i)] (X : ∀ i,I i→E),
      (∀ i,Nonempty (I i)) → (∀ i,Fintype.card (I i)≤6) →
      ActualClasses E 5 I X r → ∑ i,Fintype.card (I i)≤25)
    (long6 : ∀ (I : Fin 6→Type) [∀ i,Fintype (I i)] (X : ∀ i,I i→E),
      (∀ i,Nonempty (I i)) → (∀ i,Fintype.card (I i)≤6) →
      ActualClasses E 6 I X r → ∑ i,Fintype.card (I i)≤25)
    (n : ℕ) (I : Fin n→Type) [∀ i,Fintype (I i)]
    (X : ∀ i,I i→E) (inh : ∀ i,Nonempty (I i))
    (H : ActualClasses E n I X r) : ∑ i,Fintype.card (I i)≤25 :=
  normalized_short_class_assembly_bound r rp rs 25 (by decide)
    eq8 short7 long7 long8 long5 long6 n I X inh H

end SWAssembly
end TruthMines.FewDistances.LargeRatio
