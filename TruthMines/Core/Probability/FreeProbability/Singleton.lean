/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.CumulantLinearity

/-! # Singleton-block deletion and the unit cumulant identity -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped BigOperators
namespace TruthMines.Core.Probability.FreeProbability

variable {α : Type*} [LinearOrder α] {s : Finset α}
variable {A : Type*} [Ring A] [Algebra ℂ A]

theorem singleton_restrict_parts (P : Finpartition s) (a : α)
    (hS : ({a}:Finset α)∈P.parts) :
    (P.restrict (erase_subset a s)).parts=P.parts.erase {a} := by
  ext C
  rw [Finpartition.parts_restrict,mem_erase,mem_image,mem_erase]
  constructor
  · rintro ⟨hne,D,hD,rfl⟩
    have hDne : D≠{a} := by
      intro he
      subst D
      apply hne
      ext x
      simp
    have hnot : a∉D := fun ha => hDne (P.eq_of_mem_parts hD hS ha (mem_singleton_self a))
    have hsub : D⊆s.erase a := fun x hx =>
      mem_erase.mpr ⟨fun he => hnot (he ▸ hx),P.subset hD hx⟩
    rw [inf_eq_left.mpr hsub]
    exact ⟨hDne,hD⟩
  · rintro ⟨hne,hC⟩
    have hnot : a∉C := fun ha => hne (P.eq_of_mem_parts hC hS ha (mem_singleton_self a))
    have hsub : C⊆s.erase a := fun x hx =>
      mem_erase.mpr ⟨fun he => hnot (he ▸ hx),P.subset hC hx⟩
    exact ⟨P.ne_bot hC,C,hC,inf_eq_left.mpr hsub⟩

theorem singleton_restrict_noncrossing (P : NCPartition s) (a : α)
    (hS : ({a}:Finset α)∈P.val.parts) :
    IsNoncrossing (P.val.restrict (erase_subset a s)) := by
  rw [nc_blocks_iff]
  intro B C hB hC u v w z hu hw hv hz h₁ h₂ h₃
  rw [singleton_restrict_parts P.val a hS,mem_erase] at hB hC
  exact (nc_blocks_iff _).1 P.property hB.2 hC.2 hu hw hv hz h₁ h₂ h₃

def singletonExtend (a : α) (ha : a∈s) (Q : NCPartition (s.erase a)) : NCPartition s := by
  have hd : Disjoint (s.erase a) ({a}:Finset α) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (mem_erase.mp hx).1 (mem_singleton.mp hy)
  have hu : s.erase a ⊔ ({a}:Finset α)=s := by
    ext x
    simp only [sup_eq_union,mem_union,mem_erase,mem_singleton]
    constructor
    · rintro (h|rfl)
      · exact h.2
      · exact ha
    · intro h
      by_cases he : x=a
      · exact Or.inr he
      · exact Or.inl ⟨he,h⟩
  let P := Q.val.extend (singleton_ne_empty a) hd hu
  refine ⟨P,?_⟩
  rw [nc_blocks_iff]
  intro B C hB hC u v w z hBu hBw hCv hCz huv hvw hwz
  change B∈insert {a} Q.val.parts at hB
  change C∈insert {a} Q.val.parts at hC
  rcases mem_insert.mp hB with he|hB
  · subst B
    exact False.elim ((huv.trans hvw).ne ((mem_singleton.mp hBu).trans (mem_singleton.mp hBw).symm))
  · rcases mem_insert.mp hC with he|hC
    · subst C
      exact False.elim ((hvw.trans hwz).ne ((mem_singleton.mp hCv).trans (mem_singleton.mp hCz).symm))
    · exact (nc_blocks_iff _).mp Q.property hB hC hBu hBw hCv hCz huv hvw hwz

theorem singletonExtend_parts (a : α) (ha : a∈s) (Q : NCPartition (s.erase a)) :
    (singletonExtend a ha Q).val.parts=insert {a} Q.val.parts := rfl

/-- Noncrossing partitions whose distinguished point is a singleton
are precisely the noncrossing partitions of the remaining ordered set. -/
def singletonEquiv (a : α) (ha : a∈s) :
    NCPartition (s.erase a)≃{P : NCPartition s // ({a}:Finset α)∈P.val.parts} where
  toFun Q := ⟨singletonExtend a ha Q,by rw [singletonExtend_parts]; exact mem_insert_self _ _⟩
  invFun P := ⟨P.val.val.restrict (erase_subset a s),singleton_restrict_noncrossing P.val a P.property⟩
  left_inv Q := by
    apply Subtype.ext
    apply Finpartition.ext
    change ((singletonExtend a ha Q).val.restrict (erase_subset a s)).parts=Q.val.parts
    rw [singleton_restrict_parts _ a (by rw [singletonExtend_parts]; exact mem_insert_self _ _),
      singletonExtend_parts,erase_insert]
    exact fun h => (mem_erase.mp (Q.val.subset h (mem_singleton_self a))).1 rfl
  right_inv P := by
    apply Subtype.ext
    apply Subtype.ext
    apply Finpartition.ext
    change (singletonExtend a ha ⟨P.val.val.restrict (erase_subset a s),_⟩).val.parts=P.val.val.parts
    rw [singletonExtend_parts,singleton_restrict_parts _ a P.property,insert_erase P.property]

theorem freeCum_singleton (φ : A→ₗ[ℂ] ℂ) (x : α→A) (a : α) :
    freeCum φ x {a}=φ (x a) := by
  have hQ (Q : NCPartition ({a}:Finset α)) : Q=⊤ := by
    apply Subtype.ext
    apply Finpartition.ext
    change Q.val.parts=(⊤ : Finpartition ({a}:Finset α)).parts
    rw [top_parts_nonempty _ (singleton_nonempty a)]
    apply eq_singleton_iff_unique_mem.mpr
    have hB (B : Finset α) (hB : B∈Q.val.parts) : B={a} := by
      have hsub := Q.val.subset hB
      obtain ⟨b,hb⟩ := Q.val.nonempty_of_mem_parts hB
      have hb' := mem_singleton.mp (hsub hb)
      exact Finset.Subset.antisymm hsub (singleton_subset_iff.mpr (hb' ▸ hb))
    obtain ⟨B,hB',_⟩ := Q.val.exists_mem (mem_singleton_self a)
    exact ⟨hB B hB' ▸ hB',hB⟩
  have hm := momentPart_sum φ x (⊤ : NCPartition ({a}:Finset α))
  rw [momentPart_top _ _ _ (singleton_nonempty a)] at hm
  have hI : Iic (⊤ : NCPartition ({a}:Finset α))={⊤} := by
    ext Q
    simp [hQ]
  rw [hI,Finset.sum_singleton] at hm
  unfold wordProd at hm
  simpa only [Finset.sort_singleton,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,freeCum]
    using hm.symm

private theorem sum_singleton_partitions (φ : A→ₗ[ℂ] ℂ) (x : α→A) (a : α) (ha : a∈s)
    (hx : x a=1) (hφ : φ 1=1) :
    (∑ P∈(univ : Finset (NCPartition s)).filter (fun P => ({a}:Finset α)∈P.val.parts),
      ∏ B∈P.val.parts, freeCum φ x B)=
      ∑ Q : NCPartition (s.erase a),cumulantPart φ x Q := by
  classical
  rw [Finset.sum_subtype (p := fun P : NCPartition s => ({a}:Finset α)∈P.val.parts) _ (by intro P; simp) (fun P : NCPartition s => ∏ B∈P.val.parts,freeCum φ x B)]
  symm
  apply Fintype.sum_equiv (singletonEquiv a ha)
  intro Q
  change cumulantPart φ x Q=∏ B∈(singletonExtend a ha Q).val.parts,freeCum φ x B
  rw [cumulantPart_factor,singletonExtend_parts,Finset.prod_insert,
    freeCum_singleton φ x a,hx,hφ,one_mul]
  exact fun h => (mem_erase.mp (Q.val.subset h (mem_singleton_self a))).1 rfl

/-- Nica–Speicher Proposition 11.15: a free cumulant of order at least two
vanishes whenever one of its arguments equals the algebra unit. -/
theorem freeCum_unit (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1) (x : α→A) (a : α) (ha : a∈s)
    (hx : x a=1) (hs : 1<s.card) : freeCum φ x s=0 := by
  suffices H : ∀ n : ℕ, ∀ s : Finset α, s.card=n →
      a∈s → 1<n → freeCum φ x s=0 from H s.card s rfl ha hs
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s hsn ha hn
    classical
    let Good := (univ : Finset (NCPartition s)).filter (fun P => ({a}:Finset α)∈P.val.parts)
    let W (P : NCPartition s) := ∏ B∈P.val.parts,freeCum φ x B
    have hs : s.Nonempty := ⟨a,ha⟩
    have htop : (⊤ : NCPartition s)∉Good := by
      intro h
      have hS : ({a}:Finset α)∈(⊤ : Finpartition s).parts := (mem_filter.mp h).2
      rw [top_parts_nonempty s hs] at hS
      have he := mem_singleton.mp hS
      have hcard := congrArg Finset.card he
      simp at hcard
      omega
    have hz (P : NCPartition s) (hp : P∉Good) (hP : P≠⊤) : W P=0 := by
      have hB : P.val.part a∈P.val.parts := P.val.part_mem.mpr ha
      have hnot : P.val.part a≠{a} := fun h => hp (mem_filter.mpr ⟨mem_univ _,h ▸ hB⟩)
      have hm : a∈P.val.part a := P.val.mem_part ha
      have hcard : 1<(P.val.part a).card := by
        have hle : ({a}:Finset α)⊂P.val.part a :=
          Finset.ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr hm,hnot.symm⟩
        simpa only [Finset.card_singleton] using card_lt_card hle
      have hh : (P.val.part a).card<n := (proper_part_card_lt P hP _ hB).trans_le hsn.le
      exact Finset.prod_eq_zero hB (ih _ hh _ rfl hm hcard)
    have hbad : ∑ P∈(univ : Finset (NCPartition s)) \ Good,W P=freeCum φ x s := by
      rw [Finset.sum_eq_single (⊤ : NCPartition s)]
      · change (∏ B∈(⊤ : Finpartition s).parts,freeCum φ x B)=_
        rw [top_parts_nonempty s hs,Finset.prod_singleton]
      · intro P hp hP
        exact hz P (mem_sdiff.mp hp).2 hP
      · intro hp
        exact False.elim (hp (mem_sdiff.mpr ⟨mem_univ _,htop⟩))
    have hgood : ∑ P∈Good,W P=φ (wordProd (s.erase a) x) := by
      rw [sum_singleton_partitions φ x a ha hx hφ]
      have hnon : (s.erase a).Nonempty := by
        apply card_pos.mp
        rw [card_erase_of_mem ha]
        omega
      have he := momentPart_sum φ x (⊤ : NCPartition (s.erase a))
      rw [Iic_top,momentPart_top _ _ _ hnon] at he
      exact he.symm
    have hm := momentPart_sum φ x (⊤ : NCPartition s)
    rw [Iic_top,momentPart_top _ _ _ hs] at hm
    simp only [cumulantPart_factor] at hm
    change φ (wordProd s x)=∑ P,W P at hm
    have hsum := Finset.sum_sdiff (show Good⊆(univ : Finset (NCPartition s)) from subset_univ _) (f:=W)
    rw [hbad,hgood] at hsum
    rw [wordProd_erase_of_one x a ha hx,← hsum] at hm
    exact add_right_cancel (by simpa only [zero_add] using hm.symm)

end TruthMines.Core.Probability.FreeProbability
