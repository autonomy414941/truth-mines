/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.Relabel

/-! # Vanishing of mixed free cumulants

Nica–Speicher, *Lectures on the Combinatorics of Free Probability*
(2006), Lecture 11, Theorem 11.16: free independence of unital
subalgebras is equivalent to the vanishing of every heterogeneous
free cumulant.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped BigOperators
namespace TruthMines.Core.Probability.FreeProbability

variable {α : Type*} [LinearOrder α] {s : Finset α}
variable {A : Type*} [Ring A] [Algebra ℂ A]
variable {ι : Type*}

private theorem mixed_card (color : α→ι) (hm : Mixed s color) : 1<s.card := by
  obtain ⟨a,ha,b,hb,he⟩ := hm
  exact one_lt_card.mpr ⟨a,ha,b,hb,fun h => he (congrArg color h)⟩

private theorem mixed_erase_adjacent {i j : α} (color : α→ι) (hij : adjacentIn s i j)
    (he : color i=color j) (hm : Mixed s color) : Mixed (s.erase j) color := by
  obtain ⟨a,ha,b,hb,hn⟩ := hm
  have hcolor (k : α) : color (retractAt i j k)=color k := by
    by_cases hh : k=j
    · subst k; simpa [retractAt] using he
    · simp [retractAt,hh]
  refine ⟨retractAt i j a,retractAt_mem hij ha,retractAt i j b,retractAt_mem hij hb,?_⟩
  rw [hcolor,hcolor]
  exact hn

private theorem exists_mixed_block_of_collapse_top (P : NCPartition s) {i j : α}
    (hij : adjacentIn s i j) (hP : collapseNC P hij=⊤) (color : α→ι)
    (hc : color i=color j) (hM : Mixed s color) :
    ∃ B∈P.val.parts, Mixed B color := by
  classical
  by_contra hn
  have hall (a : α) (ha : a∈s) : color a=color i := by
    rcases collapseNC_top_part P hij hP a ha with he|he
    · have haB := (P.val.mem_part_iff_part_eq_part ha hij.1).2 he
      by_contra hh
      exact hn ⟨P.val.part i,P.val.part_mem.mpr hij.1,
        a,haB,i,P.val.mem_part hij.1,hh⟩
    · have haB := (P.val.mem_part_iff_part_eq_part ha hij.2.1).2 he
      have hh : color a=color j := by
        by_contra hh
        exact hn ⟨P.val.part j,P.val.part_mem.mpr hij.2.1,
          a,haB,j,P.val.mem_part hij.2.1,hh⟩
      exact hh.trans hc.symm
  obtain ⟨a,ha,b,hb,hne⟩ := hM
  exact hne ((hall a ha).trans (hall b hb).symm)

/-- Freeness forces every heterogeneous cumulant to vanish, on any
finite ordered index set. No assumption of centered or alternating
arguments is needed in the conclusion. -/
theorem mixed_freeCum_zero_of_free (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1)
    (S : ι→Subalgebra ℂ A) (hF : FreelyIndependent φ S)
    (s : Finset α) (color : α→ι) (x : α→A) (hM : Mixed s color)
    (hX : ∀ a∈s,x a∈S (color a)) : freeCum φ x s=0 := by
  classical
  suffices H : ∀ n : ℕ, ∀ s : Finset α, s.card=n →
      ∀ color : α→ι, ∀ x : α→A, Mixed s color →
      (∀ a∈s,x a∈S (color a)) → freeCum φ x s=0 from H s.card s rfl color x hM hX
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s hs color x hM hX
    have hcard := mixed_card color hM
    have hnon : s.Nonempty := card_pos.mp (by omega)
    by_cases hAlt : Alternates s color
    · let y := fun a => centerValue φ (x a)
      have he := freeCum_centered φ hφ x hcard
      change freeCum φ y s=freeCum φ x s at he
      rw [← he]
      have hY (a : α) (ha : a∈s) : y a∈S (color a) := centerValue_mem φ _ (hX a ha)
      have hZ (a : α) (_ha : a∈s) : φ (y a)=0 := centerValue_mean φ hφ _
      have hmean := alternates_moment_zero φ S hF s hnon color y hAlt hY hZ
      have hpart (P : NCPartition s) (hP : P≠⊤) : cumulantPart φ y P=0 := by
        rw [cumulantPart_factor]
        by_cases h : ∃ B∈P.val.parts,Mixed B color
        · obtain ⟨B,hB,hBM⟩ := h
          apply Finset.prod_eq_zero hB
          exact ih B.card ((proper_part_card_lt P hP B hB).trans_le hs.le)
            B rfl color y hBM (fun a ha => hY a (P.val.subset hB ha))
        · have hmono (B : Finset α) (hB : B∈P.val.parts) : ¬Mixed B color :=
            fun hm => h ⟨B,hB,hm⟩
          obtain ⟨a,ha,hS⟩ := monochromatic_has_singleton P hnon color hAlt hmono
          apply Finset.prod_eq_zero hS
          rw [freeCum_singleton,hZ a ha]
      have hm := momentPart_sum φ y (⊤ : NCPartition s)
      rw [Iic_top,momentPart_top _ _ _ hnon,hmean] at hm
      have hsum : ∑ P : NCPartition s,cumulantPart φ y P=freeCum φ y s := by
        rw [Finset.sum_eq_single (⊤ : NCPartition s)]
        · rfl
        · intro P _ hP
          exact hpart P hP
        · simp
      exact (hm.trans hsum).symm
    · have hpair : ∃ i j, adjacentIn s i j ∧ color i=color j := by
        by_contra hh
        apply hAlt
        intro i j hij he
        exact hh ⟨i,j,hij,he⟩
      obtain ⟨i,j,hij,hc⟩ := hpair
      let y := Function.update x i (x i*x j)
      have hY (a : α) (ha : a∈s.erase j) : y a∈S (color a) := by
        by_cases he : a=i
        · subst a
          change Function.update x i (x i*x j) i∈S (color i)
          rw [Function.update_self]
          exact (S (color i)).mul_mem (hX i hij.1) (hc.symm ▸ hX j hij.2.1)
        · change Function.update x i (x i*x j) a∈S (color a)
          rw [Function.update_of_ne he]
          exact hX a (mem_erase.mp ha).2
      have hsm : (s.erase j).card<n := by rw [card_erase_of_mem hij.2.1,hs]; omega
      have hz := ih _ hsm (s.erase j) rfl color y (mixed_erase_adjacent color hij hc hM) hY
      have hm := freeCum_adjacent_product φ x hij
      change freeCum φ y (s.erase j)=_ at hm
      rw [hz] at hm
      have hpart (P : NCPartition s) (hP : P≠⊤) (hcollapse : collapseNC P hij=⊤) :
          cumulantPart φ x P=0 := by
        obtain ⟨B,hB,hBM⟩ := exists_mixed_block_of_collapse_top P hij hcollapse color hc hM
        rw [cumulantPart_factor]
        apply Finset.prod_eq_zero hB
        exact ih B.card ((proper_part_card_lt P hP B hB).trans_le hs.le)
          B rfl color x hBM (fun a ha => hX a (P.val.subset hB ha))
      have hsum : ∑ P∈(univ : Finset (NCPartition s)).filter
            (fun P => collapseNC P hij=(⊤ : NCPartition (s.erase j))),cumulantPart φ x P =
          freeCum φ x s := by
        rw [Finset.sum_eq_single (⊤ : NCPartition s)]
        · rfl
        · intro P hp hP
          exact hpart P hP (mem_filter.mp hp).2
        · intro h
          exact False.elim (h (mem_filter.mpr ⟨mem_univ _,collapseNC_top hij⟩))
      exact (hm.trans hsum).symm

/-- The conventional all-orders mixed-vanishing condition, on words
indexed by initial finite ordinals. -/
def MixedCumulantsVanish (φ : A→ₗ[ℂ] ℂ) (S : ι→Subalgebra ℂ A) : Prop :=
  ∀ (n : ℕ) (color : Fin n→ι) (x : Fin n→A),
    Mixed univ color → (∀ a,x a∈S (color a)) → freeCum φ x univ=0

theorem mixed_freeCum_zero_relabel (φ : A→ₗ[ℂ] ℂ) (S : ι→Subalgebra ℂ A)
    (h : MixedCumulantsVanish φ S) (s : Finset α) (color : α→ι) (x : α→A)
    (hM : Mixed s color) (hX : ∀ a∈s,x a∈S (color a)) : freeCum φ x s=0 := by
  let e := s.orderEmbOfFin rfl
  have he : Finset.univ.map e.toEmbedding=s := Finset.map_orderEmbOfFin_univ s rfl
  rw [← he,freeCum_map]
  apply h s.card (color ∘ e) (x ∘ e)
  · obtain ⟨a,ha,b,hb,hn⟩ := hM
    have ham : a∈Finset.univ.map e.toEmbedding := he.symm ▸ ha
    have hbm : b∈Finset.univ.map e.toEmbedding := he.symm ▸ hb
    obtain ⟨u,_,rfl⟩ := mem_map.mp ham
    obtain ⟨v,_,rfl⟩ := mem_map.mp hbm
    exact ⟨u,mem_univ _,v,mem_univ _,hn⟩
  · intro a
    exact hX (e a) (s.orderEmbOfFin_mem rfl a)

/-- Mixed-cumulant vanishing implies the centered moment condition
for arbitrary finite alternating words. -/
theorem alternating_moment_zero_of_mixedVanish (φ : A→ₗ[ℂ] ℂ) (S : ι→Subalgebra ℂ A)
    (h : MixedCumulantsVanish φ S) (s : Finset α) (hs : s.Nonempty)
    (color : α→ι) (x : α→A) (hAlt : Alternates s color)
    (hX : ∀ a∈s,x a∈S (color a)) (hZ : ∀ a∈s,φ (x a)=0) :
    φ (wordProd s x)=0 := by
  classical
  have hp (P : NCPartition s) : cumulantPart φ x P=0 := by
    rw [cumulantPart_factor]
    by_cases hh : ∃ B∈P.val.parts,Mixed B color
    · obtain ⟨B,hB,hBM⟩ := hh
      exact Finset.prod_eq_zero hB (mixed_freeCum_zero_relabel φ S h B color x hBM
        (fun a ha => hX a (P.val.subset hB ha)))
    · obtain ⟨a,ha,hS⟩ := monochromatic_has_singleton P hs color hAlt
        (fun B hB hm => hh ⟨B,hB,hm⟩)
      apply Finset.prod_eq_zero hS
      rw [freeCum_singleton,hZ a ha]
  have hm := momentPart_sum φ x (⊤ : NCPartition s)
  rw [Iic_top,momentPart_top _ _ _ hs] at hm
  simpa only [hp,Finset.sum_const_zero] using hm

/-- Nica–Speicher Theorem 11.16, fully quantified in both directions
using a normalized linear functional and genuine unital subalgebras. -/
theorem freelyIndependent_iff_mixedCumulantsVanish (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1)
    (S : ι→Subalgebra ℂ A) :
    FreelyIndependent φ S ↔ MixedCumulantsVanish φ S := by
  constructor
  · intro hF n color x hM hX
    exact mixed_freeCum_zero_of_free φ hφ S hF univ color x hM (fun a _ => hX a)
  · intro h w hw hchain hX hZ
    let color : Fin w.length→ι := fun a => (w.get a).1
    let x : Fin w.length→A := fun a => (w.get a).2
    have hword : ((univ : Finset (Fin w.length)).sort.map fun a => (color a,x a))=w := by
      rw [Fin.sort_univ,← List.ofFn_eq_map]
      exact List.ofFn_get w
    have hAlt : Alternates (univ : Finset (Fin w.length)) color := by
      rw [alternates_iff_chain]
      have hc : ((univ : Finset (Fin w.length)).sort.map fun a => (color a,x a)).IsChain
          (fun p q : ι×A => p.1≠q.1) := by rw [hword]; exact hchain
      exact (List.isChain_map (fun a => (color a,x a))).1 hc
    have hnon : (univ : Finset (Fin w.length)).Nonempty := by
      apply Finset.card_pos.mp
      rw [card_univ,Fintype.card_fin]
      exact List.length_pos_iff.mpr hw
    have hm := alternating_moment_zero_of_mixedVanish φ S h univ hnon color x hAlt
      (fun a _ => hX (w.get a) (List.get_mem w a))
      (fun a _ => hZ (w.get a) (List.get_mem w a))
    have he : wordProd (univ : Finset (Fin w.length)) x=(w.map Prod.snd).prod := by
      have hh := congrArg (List.map (Prod.snd : ι×A→A)) hword
      simp only [List.map_map,Function.comp_def] at hh
      exact congrArg List.prod hh
    rwa [he] at hm

end TruthMines.Core.Probability.FreeProbability
