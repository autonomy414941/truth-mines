module

public import TruthMines.Results.IdentityFreeDimension.Labellings

@[expose] public section

/-!
# Two bijections between sets of labellings

* `sum_lab_relabel`: renaming the labels by a map that is injective on the labels in use.
* `sum_lab_commRel`: labellings of two trees that differ by commutativity correspond to each
  other, by labelled trees that again differ by commutativity.
-/

namespace TruthMines.Results.IdentityFreeDimension

open Finset

variable {X : Type*} [DecidableEq X]

/-- Renaming labels along a map `g` that is injective on the label set `L` in use. -/
theorem sum_lab_relabel {M : Type*} [AddCommMonoid M] {S L : Finset ℕ} {g : ℕ → ℕ}
    (hLS : L ⊆ S) (hg : ∀ a ∈ L, g a ∈ S) (hinj : Set.InjOn g (L : Set ℕ))
    {m : Multiset (X × ℕ)} (hm : ∀ p ∈ m, p.2 ∈ L) (F : FreeMagma (X × ℕ) → M)
    (w : FreeMagma X) :
    ∑ t ∈ lab S w with leaves t = m, F (tmap (Prod.map id g) t)
      = ∑ t ∈ lab S w with leaves t = m.map (Prod.map id g), F t := by
  have hgh : ∀ a ∈ L, Function.invFunOn g (L : Set ℕ) (g a) = a := fun a ha =>
    hinj.leftInvOn_invFunOn (Finset.mem_coe.mpr ha)
  generalize Function.invFunOn g (L : Set ℕ) = h at hgh
  refine Finset.sum_nbij' (fun t => tmap (Prod.map id g) t) (fun t => tmap (Prod.map id h) t)
    ?_ ?_ ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_filter, mem_lab] at ht ⊢
    obtain ⟨⟨h1, _⟩, h3⟩ := ht
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [tmap_tmap]
      exact (tmap_congr fun _ _ => rfl).trans h1
    · intro p hp
      rw [leaves_tmap, h3, Multiset.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      exact hg _ (hm q hq)
    · rw [leaves_tmap, h3]
  · intro t ht
    rw [Finset.mem_filter, mem_lab] at ht ⊢
    obtain ⟨⟨h1, _⟩, h3⟩ := ht
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [tmap_tmap]
      exact (tmap_congr fun _ _ => rfl).trans h1
    · intro p hp
      rw [leaves_tmap, h3, Multiset.map_map, Multiset.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      show h (g q.2) ∈ S
      rw [hgh _ (hm q hq)]
      exact hLS (hm q hq)
    · rw [leaves_tmap, h3, Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id m]
      exact Multiset.map_congr rfl fun p hp => Prod.ext rfl (hgh _ (hm p hp))
  · intro t ht
    rw [Finset.mem_filter] at ht
    show tmap (Prod.map id h) (tmap (Prod.map id g) t) = t
    rw [tmap_tmap]
    refine tmap_id' fun p hp => ?_
    rw [ht.2] at hp
    exact Prod.ext rfl (hgh _ (hm p hp))
  · intro t ht
    rw [Finset.mem_filter] at ht
    show tmap (Prod.map id g) (tmap (Prod.map id h) t) = t
    rw [tmap_tmap]
    refine tmap_id' fun p hp => ?_
    rw [ht.2, Multiset.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    refine Prod.ext rfl ?_
    show g (h (g q.2)) = g q.2
    rw [hgh _ (hm q hq)]
  · intro t _
    rfl

/-- Swap the two children of the root. -/
private def swapRoot {β : Type*} : FreeMagma β → FreeMagma β
  | .of a => .of a
  | .mul u v => .mul v u

/-- Apply `e₁` to the left child of the root and `e₂` to the right child. -/
private def mapRoot {β : Type*} (e₁ e₂ : FreeMagma β → FreeMagma β) : FreeMagma β → FreeMagma β
  | .of a => .of a
  | .mul u v => .mul (e₁ u) (e₂ v)

/-- Two trees that differ by commutativity have their preimages under `tmap f` matched by a pair of
mutually inverse maps, each of which moves a tree inside its commutativity class. -/
private theorem exists_commRel_lift {α β : Type*} (f : β → α) {w w' : FreeMagma α}
    (h : CommRel w w') :
    ∃ e e' : FreeMagma β → FreeMagma β,
      (∀ t, tmap f t = w → tmap f (e t) = w' ∧ CommRel t (e t) ∧ e' (e t) = t) ∧
      (∀ t, tmap f t = w' → tmap f (e' t) = w ∧ CommRel t (e' t) ∧ e (e' t) = t) := by
  induction h with
  | refl t =>
    exact ⟨id, id, fun t ht => ⟨ht, CommRel.refl _, rfl⟩, fun t ht => ⟨ht, CommRel.refl _, rfl⟩⟩
  | symm _ ih =>
    obtain ⟨e, e', h1, h2⟩ := ih
    exact ⟨e', e, h2, h1⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨e1, e1', h1, h1'⟩ := ih1
    obtain ⟨e2, e2', h2, h2'⟩ := ih2
    refine ⟨fun t => e2 (e1 t), fun t => e1' (e2' t), fun t ht => ?_, fun t ht => ?_⟩
    · obtain ⟨a, b, c⟩ := h1 t ht
      obtain ⟨a', b', c'⟩ := h2 (e1 t) a
      refine ⟨a', b.trans b', ?_⟩
      show e1' (e2' (e2 (e1 t))) = t
      rw [c', c]
    · obtain ⟨a, b, c⟩ := h2' t ht
      obtain ⟨a', b', c'⟩ := h1' (e2' t) a
      refine ⟨a', b.trans b', ?_⟩
      show e2 (e1 (e1' (e2' t))) = t
      rw [c', c]
  | swap x y =>
    refine ⟨swapRoot, swapRoot, fun t ht => ?_, fun t ht => ?_⟩
    · cases t with
      | of p => simp [tmap] at ht
      | mul u v =>
        simp only [tmap] at ht
        injection ht with hu hv
        refine ⟨?_, CommRel.swap u v, rfl⟩
        show tmap f (FreeMagma.mul v u) = FreeMagma.mul y x
        simp only [tmap, hu, hv]
    · cases t with
      | of p => simp [tmap] at ht
      | mul u v =>
        simp only [tmap] at ht
        injection ht with hu hv
        refine ⟨?_, CommRel.swap u v, rfl⟩
        show tmap f (FreeMagma.mul v u) = FreeMagma.mul x y
        simp only [tmap, hu, hv]
  | @mul x x' y y' _ _ ih1 ih2 =>
    obtain ⟨e1, e1', h1, h1'⟩ := ih1
    obtain ⟨e2, e2', h2, h2'⟩ := ih2
    refine ⟨mapRoot e1 e2, mapRoot e1' e2', fun t ht => ?_, fun t ht => ?_⟩
    · cases t with
      | of p => simp [tmap] at ht
      | mul u v =>
        simp only [tmap] at ht
        injection ht with hu hv
        obtain ⟨a1, b1, c1⟩ := h1 u hu
        obtain ⟨a2, b2, c2⟩ := h2 v hv
        refine ⟨?_, CommRel.mul b1 b2, ?_⟩
        · show tmap f (FreeMagma.mul (e1 u) (e2 v)) = FreeMagma.mul x' y'
          simp only [tmap, a1, a2]
        · show FreeMagma.mul (e1' (e1 u)) (e2' (e2 v)) = FreeMagma.mul u v
          rw [c1, c2]
    · cases t with
      | of p => simp [tmap] at ht
      | mul u v =>
        simp only [tmap] at ht
        injection ht with hu hv
        obtain ⟨a1, b1, c1⟩ := h1' u hu
        obtain ⟨a2, b2, c2⟩ := h2' v hv
        refine ⟨?_, CommRel.mul b1 b2, ?_⟩
        · show tmap f (FreeMagma.mul (e1' u) (e2' v)) = FreeMagma.mul x y
          simp only [tmap, a1, a2]
        · show FreeMagma.mul (e1 (e1' u)) (e2 (e2' v)) = FreeMagma.mul u v
          rw [c1, c2]

/-- A sum over the labellings with prescribed leaf multiset of a function that is invariant under
commutativity only depends on the commutativity class of the underlying tree. -/
theorem sum_lab_commRel {M : Type*} [AddCommMonoid M] (S : Finset ℕ) (m : Multiset (X × ℕ))
    (F : FreeMagma (X × ℕ) → M) (hF : ∀ t t', CommRel t t' → F t = F t')
    {w w' : FreeMagma X} (h : CommRel w w') :
    ∑ t ∈ lab S w with leaves t = m, F t = ∑ t ∈ lab S w' with leaves t = m, F t := by
  obtain ⟨e, e', h1, h2⟩ := exists_commRel_lift (Prod.fst : X × ℕ → X) h
  refine Finset.sum_nbij' e e' ?_ ?_ ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_filter, mem_lab] at ht ⊢
    obtain ⟨⟨ht1, ht2⟩, ht3⟩ := ht
    obtain ⟨a, b, _⟩ := h1 t ht1
    rw [← b.leaves_eq]
    exact ⟨⟨a, ht2⟩, ht3⟩
  · intro t ht
    rw [Finset.mem_filter, mem_lab] at ht ⊢
    obtain ⟨⟨ht1, ht2⟩, ht3⟩ := ht
    obtain ⟨a, b, _⟩ := h2 t ht1
    rw [← b.leaves_eq]
    exact ⟨⟨a, ht2⟩, ht3⟩
  · intro t ht
    rw [Finset.mem_filter, mem_lab] at ht
    exact (h1 t ht.1.1).2.2
  · intro t ht
    rw [Finset.mem_filter, mem_lab] at ht
    exact (h2 t ht.1.1).2.2
  · intro t ht
    rw [Finset.mem_filter, mem_lab] at ht
    exact hF _ _ (h1 t ht.1.1).2.1

end TruthMines.Results.IdentityFreeDimension
