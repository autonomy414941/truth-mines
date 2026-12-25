module

public import TruthMines.Results.SevenQuadratics.Paths

/-! Small difference sets extracted from dense graphs whose labels have
bounded multiplicity. -/

@[expose] public section

open Finset
open scoped Classical Pointwise
noncomputable section

namespace TruthMines.Results.SevenQuadratics.Paths

variable {α G : Type} [DecidableEq α] [AddCommGroup G] [DecidableEq G]
  {E : Finset α} {B : α → Finset α} {W : Finset G} {D M : ℕ}

def labels (f : α → G) (y z : α) (p : α × α × α) : G × G × G × G :=
  (f y - f p.2.1, f p.1 - f p.2.1, f p.1 - f p.2.2, f z - f p.2.2)

def alt (t : G × G × G × G) : G := t.1 - t.2.1 + t.2.2.1 - t.2.2.2

def words (W : Finset G) := W ×ˢ W ×ˢ W ×ˢ W

lemma label_fiber (f : α → G) (hm : ∀ a, #{x ∈ E | f x = a} ≤ M)
    {y z : α} {s : Finset (α × α × α)} (hs : s ⊆ pathSet E B y z)
    (t : G × G × G × G) (he : ∀ p ∈ s, labels f y z p = t) :
    #s ≤ M^3 := by
  let F (a : G) := E.filter fun x ↦ f x = a
  calc
    _ ≤ #(F (t.2.1 + (f y - t.1)) ×ˢ F (f y - t.1) ×ˢ F (f z - t.2.2.2)) := by
      apply card_le_card
      intro p hp
      obtain ⟨h1,h2,h3⟩ := show p.1 ∈ E ∧ p.2.1 ∈ E ∧ p.2.2 ∈ E by
        simpa only [mem_product] using (mem_filter.mp (hs hp)).1
      rw [← he p hp]
      simp only [labels, sub_sub_cancel, sub_add_cancel, F, mem_product, mem_filter, h1, h2, h3,
        and_self]
    _ ≤ _ := by
      rw [card_product, card_product, pow_succ, sq, mul_comm (M*M)]
      exact Nat.mul_le_mul (hm _) (Nat.mul_le_mul (hm _) (hm _))

lemma path_count (f : α → G) (hm : ∀ a, #{x ∈ E | f x = a} ≤ M)
    (hw : ∀ x ∈ E, ∀ b ∈ B x, f b - f x ∈ W) (y z : α) :
    #(pathSet E B y z) ≤ M^3 * #{t ∈ words W | alt t = f y - f z} := by
  refine count (labels f y z) ?_ (fun t _ s hs he ↦ label_fiber f hm hs t he)
  intro p hp
  obtain ⟨_,h1,h2⟩ := mem_filter.mp hp
  obtain ⟨hx,hy,ht⟩ := mem_filter.mp h1
  obtain ⟨hu,hz,ht'⟩ := mem_filter.mp h2
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hw _ hx _ hy, mem_product.mpr
    ⟨hw _ hx _ ht, mem_product.mpr ⟨hw _ hu _ ht',hw _ hu _ hz⟩⟩⟩,
    by simp only [alt,labels]; abel⟩

/-- A form of the graph Balog–Szemerédi argument with multiplicities. -/
lemma extract (hE : E.Nonempty) (sub : ∀ x ∈ E, B x ⊆ E)
    (hd : #E ^ 2 ≤ D * ∑ x ∈ E, #(B x)) (f : α → G)
    (hm : ∀ a, #{x ∈ E | f x = a} ≤ M)
    (hw : ∀ x ∈ E, ∀ b ∈ B x, f b - f x ∈ W) :
    ∃ F ⊆ E, #E ≤ 4 * D * #F ∧
      #(F.image f - F.image f) * #E ^ 3 ≤ 4096 * D ^ 5 * M^3 * #W^4 := by
  obtain ⟨F,hF,hc,hp⟩ := many E B hE sub hd
  refine ⟨F,hF,hc,?_⟩
  let S := F.image f - F.image f
  let T (a : G) := (words W).filter fun t ↦ alt t = a
  let c := 4096 * D ^ 5 * M^3
  have hh (a) (ha : a ∈ S) : #E ^ 3 ≤ c * #(T a) := by
    obtain ⟨b,hb,d,hd',rfl⟩ := mem_sub.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hd'
    unfold c
    rw [mul_assoc (4096 * _)]
    exact (hp y hy z hz).trans (Nat.mul_le_mul_left _ (path_count f hm hw y z))
  have hs : ∑ a ∈ S, #(T a) ≤ #W ^ 4 := by
    have hh' : ∑ a ∈ S, #(T a) = #((words W).filter fun t ↦ alt t ∈ S) := by
      rw [card_eq_sum_card_fiberwise (s := (words W).filter fun t ↦ alt t ∈ S)
        (t := S) (f := alt) (fun _ ht ↦ (mem_filter.mp ht).2)]
      apply sum_congr rfl
      intro a ha
      apply congrArg Finset.card
      ext t
      simp only [T, mem_filter]
      exact ⟨fun h ↦ ⟨⟨h.1,h.2.symm ▸ ha⟩,h.2⟩, fun h ↦ ⟨h.1.1,h.2⟩⟩
    rw [hh']
    refine (card_filter_le _ _).trans_eq ?_
    simp only [words,card_product]
    ring
  calc
    _ = ∑ _ ∈ S, #E ^ 3 := by simp [S]
    _ ≤ ∑ a ∈ S, c * #(T a) := sum_le_sum hh
    _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ hs

end TruthMines.Results.SevenQuadratics.Paths
