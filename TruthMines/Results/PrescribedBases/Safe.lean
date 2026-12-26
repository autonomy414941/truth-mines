module

public import TruthMines.Results.PrescribedBases.Usable

/-! # Shared vertices and competing incident buckets -/

@[expose] public section

open Finset TruthMines.Results.FixedOrderBases TruthMines.Results.CyclicTripleBasis
open scoped Classical

namespace TruthMines.Results.PrescribedBases.Buckets

variable {T H : Type} {h b : ℕ} {B : Layer T h} {t : Choice B} {p : Band T h}
    {x : (B.join B).Inputs} {s : Marks B} {y : Tag T h b → (B.join B).Inputs}

lemma one_tag (hh : 2 ≤ h) (hs : ¬ fails B b t (p,x))
    (hy : ∀ q, place B t q.2 (y q) = s + q.1.val)
    (a : T → Tag T h b) (ha : Mix.Valid p a)
    (he : ∀ l ∈ p.val, (B.join B).input (a l).2 (y (a l)) l = (B.join B).input p x l) :
    ∃ q, q.2 = p ∧ ∀ l ∈ p.val, a l = q := by
  have hc : (Mix.used p a).card ≤ 1 := by
    by_contra! h
    exact hs ⟨a, ha, h, s, y, fun q _ => hy q, he⟩
  obtain ⟨l, hl⟩ := card_pos.mp (show 0 < p.val.card by rw [p.2]; omega)
  have he' (i) (hi : i ∈ p.val) : a i = a l :=
    card_le_one.mp hc (a i) (mem_image_of_mem a hi) (a l) (mem_image_of_mem a hl)
  have hu : p.val ⊆ (a l).2.val := by
    intro i hi
    rw [← he' i hi]
    exact ha i hi
  exact ⟨a l, (Subtype.ext (eq_of_subset_of_card_le hu (by rw [p.2, (a l).2.2]))).symm, he'⟩

lemma matching (hh : 2 ≤ h) {r q : Tag T h b} (hs : ¬ fails B b t (r.2, y r))
    (hy : ∀ q, place B t q.2 (y q) = s + q.1.val) (e : H ≃ Fin h) {i j : H}
    (he : (B.join B).edge e r.2 (y r) i = (B.join B).edge e q.2 (y q) j) : r = q := by
  obtain ⟨hl, hx⟩ := Prod.mk.inj he
  let l := q.2.labels (e j)
  let a (m : T) := if m = l then q else r
  have ha : Mix.Valid r.2 a := by
    intro m hm
    by_cases h : m = l
    · rw [h]; simpa [a] using q.2.label_mem (e j)
    · simpa [a, h] using hm
  have he' (m : T) (_ : m ∈ r.2.val) :
      (B.join B).input (a m).2 (y (a m)) m = (B.join B).input r.2 (y r) m := by
    by_cases h : m = l
    · subst m
      rw [hl] at hx
      simpa [a, l] using hx.symm
    · simp [a, h]
  obtain ⟨z, _, hz⟩ := one_tag hh hs hy a ha he'
  have hm : l ∈ r.2.val := by unfold l; rw [← hl]; exact r.2.label_mem _
  obtain ⟨d, hd, hn⟩ := exists_mem_ne (s := r.2.val) (by rw [r.2.2]; exact hh : 1 < _) l
  exact (show r = z by simpa [a, hn] using hz d hd).trans
    (by simpa [a] using (hz l hm).symm)

lemma unique (hh : 2 ≤ h) {r : Tag T h b} (hs : ¬ fails B b t (r.2, x))
    (hy : ∀ q, place B t q.2 (y q) = s + q.1.val) (e : H ≃ Fin h)
    (he : ∀ i, ∃ q j, (B.join B).edge e r.2 x i = (B.join B).edge e q.2 (y q) j) :
    ∃ j : Fin b, place B t r.2 x = s + j.val := by
  have hu (l : T) : ∃ q : Tag T h b,
      l ∈ r.2.val → l ∈ q.2.val ∧
        (B.join B).input q.2 (y q) l = (B.join B).input r.2 x l := by
    by_cases hl : l ∈ r.2.val
    · obtain ⟨a, ha⟩ := r.2.label_onto l hl
      obtain ⟨i, rfl⟩ := e.surjective a
      obtain ⟨q, j, hj⟩ := he i
      obtain ⟨ht, hx⟩ := Prod.mk.inj hj
      rw [ha] at ht hx
      rw [← ht] at hx
      exact ⟨q, fun _ => ⟨ht.symm ▸ q.2.label_mem _, hx.symm⟩⟩
    · exact ⟨r, fun h => (hl h).elim⟩
  choose a ha using hu
  obtain ⟨q,hq,hh'⟩ := one_tag hh hs hy a (fun l h => (ha l h).1) (fun l h => (ha l h).2)
  refine ⟨q.1, Eq.trans ?_ (hy q)⟩
  unfold place Layer.mark
  rw [hq]
  congr 2
  apply sum_congr rfl
  intro l hl
  have ht := (ha l hl).2
  rw [hh' l hl, hq] at ht
  rw [ht]

end TruthMines.Results.PrescribedBases.Buckets
