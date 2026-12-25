/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.AdjacentProduct
public import TruthMines.Core.Probability.FreeProbability.Centering
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.FinRange

/-! # Alternating finite words and genuine free independence -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped BigOperators
namespace TruthMines.Core.Probability.FreeProbability

variable {α : Type*} [LinearOrder α] {s : Finset α}
variable {A : Type*} [Ring A] [Algebra ℂ A]
variable {ι : Type*}

/-- Ordinary alternating centered moments of a family of unital
subalgebras, with no tracial or positivity hypothesis. -/
def FreelyIndependent (φ : A→ₗ[ℂ] ℂ) (S : ι→Subalgebra ℂ A) : Prop :=
  ∀ w : List (ι×A), w≠[] →
    w.IsChain (fun p q => p.1≠q.1) →
    (∀ p∈w, p.2∈S p.1) →
    (∀ p∈w, φ p.2=0) →
    φ (w.map Prod.snd).prod=0

def Mixed (s : Finset α) (color : α→ι) : Prop :=
  ∃ a∈s, ∃ b∈s, color a≠color b

def Alternates (s : Finset α) (color : α→ι) : Prop :=
  ∀ ⦃i j : α⦄, adjacentIn s i j → color i≠color j

theorem sort_adjacent_getElem (s : Finset α) (k : ℕ) (hk : k+1<s.sort.length) :
    adjacentIn s s.sort[k] s.sort[k+1] := by
  have hk0 : k<s.sort.length := by omega
  have hp := (Finset.sortedLT_sort s).pairwise
  refine ⟨(Finset.mem_sort (fun x y : α => x≤y)).mp (List.getElem_mem hk0),
    (Finset.mem_sort (fun x y : α => x≤y)).mp (List.getElem_mem hk),hp.rel_getElem_of_lt hk0 hk (by omega),?_⟩
  intro z hz
  obtain ⟨n,hn,he⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (fun x y : α => x≤y)).mpr hz)
  rw [← he]
  by_cases h : n≤k
  · left
    rcases eq_or_lt_of_le h with e|e
    · subst n; exact le_rfl
    · exact (hp.rel_getElem_of_lt hn hk0 e).le
  · right
    have h' : k+1≤n := by omega
    rcases eq_or_lt_of_le h' with e|e
    · subst n; exact le_rfl
    · exact (hp.rel_getElem_of_lt hk hn e).le

private theorem adjacent_getElem_indices {i j : α} (hij : adjacentIn s i j) :
    ∃ k : ℕ, ∃ hk : k+1<s.sort.length, s.sort[k]=i ∧ s.sort[k+1]=j := by
  obtain ⟨m,hm,hei⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (fun x y : α => x≤y)).mpr hij.1)
  obtain ⟨n,hn,hej⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (fun x y : α => x≤y)).mpr hij.2.1)
  have hp := (Finset.sortedLT_sort s).pairwise
  have hmn : m<n := by
    by_contra h
    rcases eq_or_lt_of_le (le_of_not_gt h) with e|e
    · subst n
      exact hij.2.2.1.ne (hei.symm.trans hej)
    · have hn' := hp.rel_getElem_of_lt hn hm e
      rw [hej,hei] at hn'
      exact (not_lt_of_gt hij.2.2.1) hn'
  have hEq : m+1=n := by
    by_contra h
    have hlt : m+1<n := by omega
    have hmid : m+1<s.sort.length := by omega
    have h1 := hp.rel_getElem_of_lt hm hmid (by omega : m<m+1)
    have h2 := hp.rel_getElem_of_lt hmid hn hlt
    rw [hei] at h1
    rw [hej] at h2
    exact (hij.2.2.2 s.sort[m+1] ((Finset.mem_sort (fun x y : α => x≤y)).mp (List.getElem_mem hmid))).elim
      (not_le_of_gt h1) (not_le_of_gt h2)
  subst n
  exact ⟨m,hn,hei,hej⟩

theorem alternates_iff_chain (s : Finset α) (color : α→ι) :
    Alternates s color ↔ s.sort.IsChain (fun a b => color a≠color b) := by
  constructor
  · intro h
    rw [List.isChain_iff_getElem]
    intro k hk
    exact h (sort_adjacent_getElem s k hk)
  · intro h i j hij
    obtain ⟨k,hk,hi,hj⟩ := adjacent_getElem_indices hij
    have he := List.isChain_iff_getElem.mp h k hk
    rw [hi,hj] at he
    exact he

theorem alternates_moment_zero (φ : A→ₗ[ℂ] ℂ) (S : ι→Subalgebra ℂ A)
    (hF : FreelyIndependent φ S) (s : Finset α) (hs : s.Nonempty)
    (color : α→ι) (x : α→A) (ha : Alternates s color)
    (hm : ∀ a∈s,x a∈S (color a)) (hz : ∀ a∈s,φ (x a)=0) :
    φ (wordProd s x)=0 := by
  let w := s.sort.map (fun a => (color a,x a))
  have hw : w≠[] := by
    intro h
    have hlen := congrArg List.length h
    simp [w] at hlen
    exact hs.ne_empty hlen
  have hchain : w.IsChain (fun p q : ι×A => p.1≠q.1) :=
    (List.isChain_map (fun a => (color a,x a))).2 ((alternates_iff_chain s color).1 ha)
  have hmem (p : ι×A) (hp : p∈w) : p.2∈S p.1 := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
    exact hm a ((Finset.mem_sort (fun x y : α => x≤y)).mp ha)
  have hmean (p : ι×A) (hp : p∈w) : φ p.2=0 := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
    exact hz a ((Finset.mem_sort (fun x y : α => x≤y)).mp ha)
  simpa [w,wordProd,List.map_map,Function.comp_def] using hF w hw hchain hmem hmean

private theorem interval_has_adjacent (B : Finset α) (hB : B⊆s)
    (hI : ∀ ⦃a b x : α⦄, a∈B → b∈B → x∈s → a≤x → x≤b → x∈B)
    (hcard : 1<B.card) : ∃ i∈B,∃ j∈B,adjacentIn s i j := by
  obtain ⟨u,hu,v,hv,hne⟩ := one_lt_card.mp hcard
  have h : ∃ a∈B,∃ b∈B,a<b := by
    rcases lt_or_gt_of_ne hne with h|h
    · exact ⟨u,hu,v,hv,h⟩
    · exact ⟨v,hv,u,hu,h⟩
  obtain ⟨i,hi,b,hb,hib⟩ := h
  let T := B.filter (i<·)
  have hT : T.Nonempty := ⟨b,mem_filter.mpr ⟨hb,hib⟩⟩
  let j := T.min' hT
  have hj := mem_filter.mp (T.min'_mem hT)
  refine ⟨i,hi,j,hj.1,hB hi,hB hj.1,hj.2,?_⟩
  intro a ha
  by_cases h : a≤i
  · exact Or.inl h
  · right
    by_contra hh
    have hia : i<a := lt_of_not_ge h
    have haj : a<j := lt_of_not_ge hh
    have haB := hI hi hj.1 ha hia.le haj.le
    exact (not_le_of_gt haj) (T.min'_le _ (mem_filter.mpr ⟨haB,hia⟩))

/-- Each monochromatic noncrossing partition of a nonempty alternating
word has a singleton block. Its first cumulant vanishes at a centered
argument. -/
theorem monochromatic_has_singleton (P : NCPartition s) (hs : s.Nonempty)
    (color : α→ι) (ha : Alternates s color)
    (hmono : ∀ B∈P.val.parts, ¬Mixed B color) :
    ∃ a∈s, ({a}:Finset α)∈P.val.parts := by
  obtain ⟨B,hB,hI⟩ := intervalPart_exists P.val P.property hs
  have hcard : B.card=1 := by
    refine le_antisymm ?_ (card_pos.mpr (P.val.nonempty_of_mem_parts hB))
    by_contra hn
    obtain ⟨i,hi,j,hj,hij⟩ := interval_has_adjacent B (P.val.subset hB) hI (lt_of_not_ge hn)
    exact hmono B hB ⟨i,hi,j,hj,ha hij⟩
  obtain ⟨a,he⟩ := card_eq_one.mp hcard
  subst B
  exact ⟨a,P.val.subset hB (mem_singleton_self a),hB⟩

end TruthMines.Core.Probability.FreeProbability
