module

public import TruthMines.Results.FixedOrderBases.Clean

/-! # Selecting matchings with a unique common mark -/

@[expose] public section

open Finset
open scoped Classical

namespace TruthMines.Results.FixedOrderBases

/-- At each retained mark, the representations form a matching.
No other retained mark is incident to all vertices of any one edge. -/
structure Design (V S H : Type) [Fintype H] (q : ℕ) where
  good : ZMod q → Prop
  point : V → ZMod q
  edge : ZMod q → S → H ↪ V
  represents : ∀ s, good s → ∀ e, ∑ i, point (edge s e i) = s
  matching : ∀ s, good s → Function.Injective (fun y : S × H => edge s y.1 y.2)
  unique : ∀ s, good s → ∀ e r, good r →
    (∀ i, ∃ f j, edge s e i = edge r f j) → s = r

namespace Layer

variable {T H : Type} {h : ℕ} (B : Layer T h)

def point (t : T → ZMod B.q) (v : B.Vertex) := t v.1 + B.A v.1 v.2

noncomputable def edge (e : H ≃ Fin h) (p : Band T h) (x : B.Inputs) : H ↪ B.Vertex where
  toFun i := (p.labels (e i), B.input p x (p.labels (e i)))
  inj' _ _ he := e.injective (p.labels.injective (congrArg Prod.fst he))

lemma represents [Fintype H] (t : T → ZMod B.q) (e : H ≃ Fin h) (p : Band T h) (x : B.Inputs) :
    ∑ i, B.point t (B.edge e p x i) = B.mark t p x := by
  let g (l : T) := t l + B.A l (B.input p x l)
  have he := (Equiv.sum_comp e (fun i => g (p.labels i))).trans (p.sum_labels g)
  unfold g at he
  conv_rhs at he => rw [sum_add_distrib]
  exact he

variable {B} {t : T → ZMod B.q} {p : Band T h} {x : B.Inputs} {s : ZMod B.q}
    {y : Band T h → B.Inputs}

/-- If an edge is safe, any cover by the representatives at one mark
uses only the original label set. This also excludes shared vertices. -/
lemma same_source (hs : ¬B.fails t (p, x)) (hy : ∀ q, B.mark t q (y q) = s)
    (a : T → Band T h) (ha : p.Valid a)
    (he : ∀ l ∈ p.val, B.input (a l) (y (a l)) l = B.input p x l) :
    ∀ l ∈ p.val, a l = p := by
  have hc : (p.used a).card ≤ 1 := by
    by_contra! h
    exact hs ⟨a, ha, h, s, y, fun q _ => hy q, he⟩
  intro l hl
  have hu : p.val ⊆ (a l).val := by
    intro i hi
    have hh := card_le_one.mp hc (a l) (mem_image_of_mem a hl) (a i) (mem_image_of_mem a hi)
    rw [hh]
    exact ha i hi
  exact (Subtype.ext (eq_of_subset_of_card_le hu (by rw [p.2, (a l).2]))).symm

lemma disjoint_edges (hs : ¬B.fails t (p, y p)) (hy : ∀ q, B.mark t q (y q) = s)
    (e : H ≃ Fin h) {q : Band T h} {i j : H}
    (he : B.edge e p (y p) i = B.edge e q (y q) j) : p = q := by
  obtain ⟨hl, hx⟩ := Prod.mk.inj he
  let l := q.labels (e j)
  let a (m : T) := if m = l then q else p
  have ha : p.Valid a := by
    intro m hm
    by_cases h : m = l
    · rw [h]; simpa [a] using q.label_mem (e j)
    · simpa [a, h] using hm
  have he' (m : T) (_ : m ∈ p.val) :
      B.input (a m) (y (a m)) m = B.input p (y p) m := by
    by_cases h : m = l
    · subst m
      rw [hl] at hx
      simpa [a, l] using hx.symm
    · simp [a, h]
  have hu := same_source hs hy a ha he' l (by unfold l; rw [← hl]; exact p.label_mem _)
  simpa [a] using hu.symm

lemma unique_mark (hs : ¬B.fails t (p, x)) (hy : ∀ q, B.mark t q (y q) = s)
    (e : H ≃ Fin h) (he : ∀ i, ∃ q j, B.edge e p x i = B.edge e q (y q) j) :
    B.mark t p x = s := by
  have hu (l : T) : ∃ q : Band T h,
      l ∈ p.val → l ∈ q.val ∧ B.input q (y q) l = B.input p x l := by
    by_cases hl : l ∈ p.val
    · obtain ⟨a, ha⟩ := p.label_onto l hl
      obtain ⟨i, rfl⟩ := e.surjective a
      obtain ⟨q, j, hj⟩ := he i
      obtain ⟨ht, hx⟩ := Prod.mk.inj hj
      rw [ha] at ht hx
      rw [← ht] at hx
      exact ⟨q, fun _ => ⟨ht.symm ▸ q.label_mem _, hx.symm⟩⟩
    · exact ⟨p, fun h => (hl h).elim⟩
  choose a ha using hu
  have hh := same_source hs hy a (fun l h => (ha l h).1) (fun l h => (ha l h).2)
  apply Eq.trans _ (hy p)
  unfold mark
  congr 1
  apply sum_congr rfl
  intro l hl
  have ht := (ha l hl).2
  rw [hh l hl] at ht
  rw [ht]

theorem design [Fintype H] (B : Layer T h) (t : T → ZMod B.q) (e : H ≃ Fin h) :
    ∃ D : Design B.Vertex (Band T h) H B.q, D.good = B.usable t := by
  have hu (s : ZMod B.q) (p : Band T h) :
      ∃ x, B.usable t s → B.mark t p x = s ∧ ¬B.fails t (p,x) := by
    by_cases hs : B.usable t s
    · obtain ⟨x, hx⟩ := hs p
      exact ⟨x, fun _ => hx⟩
    · exact ⟨Classical.arbitrary _, fun h => (hs h).elim⟩
  choose y hy using hu
  refine ⟨⟨B.usable t, B.point t, fun s p => B.edge e p (y s p), ?_, ?_, ?_⟩, rfl⟩
  · intro s hs p
    exact (B.represents t e p _).trans (hy s p hs).1
  · rintro s hs ⟨p, i⟩ ⟨q, j⟩ he
    have hp : p = q := disjoint_edges (y := y s) (hy s p hs).2 (fun q => (hy s q hs).1) e he
    subst q
    exact Prod.ext rfl ((B.edge e p (y s p)).injective he)
  · intro s hs p r hr h
    exact (hy s p hs).1.symm.trans (unique_mark (hy s p hs).2 (y := y r)
      (fun q => (hy r q hr).1) e h)

end Layer

end TruthMines.Results.FixedOrderBases
