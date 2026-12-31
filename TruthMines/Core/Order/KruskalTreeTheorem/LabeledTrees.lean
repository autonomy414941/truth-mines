/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Data.List.Forall2
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Logic.Embedding.Basic

import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Finite Rooted Labeled Trees and Homeomorphic Tree Embeddings

This module defines finite rooted ordered labeled trees `LTree α` together with their size,
proper-subtree structure, and both ordered (`TreeEmbed r`) and unordered
(`UnorderedTreeEmbed r`) homeomorphic (inf-preserving) tree embeddings, following:

- J. B. Kruskal, *Well-quasi-ordering, the tree theorem, and Vazsonyi's conjecture*,
  Trans. Amer. Math. Soc. 95 (1960), 210–225.
- C. St. J. A. Nash-Williams, *On well-quasi-ordering finite trees*,
  Proc. Cambridge Philos. Soc. 59 (1963), 833–835.
- J. H. Gallier, *What's so special about Kruskal's theorem and the ordinal Γ₀? A survey of some
  results in proof theory*, Ann. Pure Appl. Logic 53 (1991), 199–260.

## Main Definitions

- `LTree α`: finite rooted ordered trees with vertex labels in `α`.
- `LTree.size`: vertex count of a tree (`≥ 1`).
- `LTree.HasLabel`: predicate asserting that a label occurs at some vertex of a tree.
- `LTree.ProperSubtree`: strict subtree relation on `LTree α`.
- `TreeEmbed r`: ordered homeomorphic tree embedding relative to a label relation `r`, built
  directly over Mathlib's `List.SublistForall₂`.
- `UnorderedTreeEmbed r`: unordered homeomorphic tree embedding relative to `r`, proved equivalent
  to the permutation-plus-`List.SublistForall₂` formulation (`unorderedTreeEmbed_node_iff_perm`).

## Main Results

- `LTree.ind`: structural induction principle for `LTree α`.
- `TreeEmbed.refl`, `TreeEmbed.trans`, `TreeEmbed.isPreorder`, `TreeEmbed.mono`,
  `TreeEmbed.size_le`, `TreeEmbed.eq_of_size_eq`.
- `UnorderedTreeEmbed.refl`, `UnorderedTreeEmbed.trans`, `UnorderedTreeEmbed.isPreorder`,
  `UnorderedTreeEmbed.mono`, `UnorderedTreeEmbed.size_le`, and `TreeEmbed.toUnordered`.
- `hasLabel_iff_treeEmbed_leaf`, `hasLabel_iff_unorderedTreeEmbed_leaf`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Order.KruskalTreeTheorem

universe u

/-- A finite rooted ordered tree with vertex labels in `α`. -/
inductive LTree (α : Type u) : Type u
  | node (label : α) (children : List (LTree α)) : LTree α

namespace LTree

variable {α : Type u}

/-- The label at the root of a finite rooted labeled tree. -/
def label : LTree α → α
  | .node a _ => a

/-- The ordered list of immediate child subtrees of the root. -/
def children : LTree α → List (LTree α)
  | .node _ cs => cs

@[simp]
theorem label_node (a : α) (cs : List (LTree α)) : (LTree.node a cs).label = a := rfl

@[simp]
theorem children_node (a : α) (cs : List (LTree α)) : (LTree.node a cs).children = cs := rfl

@[simp]
theorem eta : ∀ t : LTree α, LTree.node t.label t.children = t
  | .node _ _ => rfl

mutual
  /-- The number of vertices in a finite rooted labeled tree. -/
  def size : LTree α → ℕ
    | .node _ cs => 1 + sizeList cs

  /-- The total number of vertices across a list of finite rooted labeled trees. -/
  def sizeList : List (LTree α) → ℕ
    | [] => 0
    | t :: ts => t.size + sizeList ts
end

theorem sizeList_eq_sum : ∀ cs : List (LTree α), sizeList cs = (cs.map size).sum
  | [] => rfl
  | t :: ts => by simp [sizeList, sizeList_eq_sum ts]

@[simp]
theorem size_node (a : α) (cs : List (LTree α)) :
    (LTree.node a cs).size = 1 + (cs.map size).sum := by
  rw [size, sizeList_eq_sum]

theorem size_pos (t : LTree α) : 0 < t.size := by
  cases t
  rw [size_node]
  omega

theorem one_le_size (t : LTree α) : 1 ≤ t.size :=
  t.size_pos

theorem size_le_sum_of_mem {c : LTree α} {cs : List (LTree α)} (hc : c ∈ cs) :
    c.size ≤ (cs.map size).sum := by
  induction cs with
  | nil => cases hc
  | cons t ts ih =>
    rcases List.mem_cons.mp hc with rfl | h
    · simp
    · have := ih h
      simp
      omega

theorem size_lt_of_mem_children {a : α} {cs : List (LTree α)} {c : LTree α} (hc : c ∈ cs) :
    c.size < (LTree.node a cs).size := by
  have h := size_le_sum_of_mem hc
  rw [size_node]
  omega

theorem size_lt_of_mem_children' {t c : LTree α} (hc : c ∈ t.children) : c.size < t.size := by
  cases t
  exact size_lt_of_mem_children hc

theorem length_le_sum_size (cs : List (LTree α)) : cs.length ≤ (cs.map size).sum := by
  induction cs with
  | nil => simp
  | cons t ts ih =>
    have hpos := t.one_le_size
    simp
    omega

theorem size_eq_one_iff {t : LTree α} : t.size = 1 ↔ t.children = [] := by
  cases t with
  | node a cs =>
    rw [size_node, children_node]
    constructor
    · intro h
      have hlen := length_le_sum_size cs
      exact List.eq_nil_of_length_eq_zero (by omega)
    · rintro rfl
      simp

/-- Structural induction principle for `LTree α`. -/
theorem ind {motive : LTree α → Prop}
    (hnode : ∀ (a : α) (cs : List (LTree α)), (∀ c ∈ cs, motive c) → motive (.node a cs))
    (t : LTree α) : motive t := by
  suffices ∀ n (t : LTree α), t.size = n → motive t from this t.size t rfl
  intro n
  refine Nat.strongRecOn (motive := fun n => ∀ (t : LTree α), t.size = n → motive t) n ?_
  intro n ih
  rintro ⟨a, cs⟩ hsz
  refine hnode a cs fun c hc => ih c.size ?_ c rfl
  rw [← hsz]
  exact size_lt_of_mem_children hc

/-- `HasLabel a t` holds if label `a` occurs at some vertex of the tree `t`. -/
def HasLabel (a : α) : LTree α → Prop
  | .node b cs => a = b ∨ ∃ c : {x // x ∈ cs}, HasLabel a c.1
termination_by t => t.size
decreasing_by exact size_lt_of_mem_children c.2

theorem hasLabel_node_iff {a b : α} {cs : List (LTree α)} :
    HasLabel a (.node b cs) ↔ a = b ∨ ∃ c ∈ cs, HasLabel a c := by
  rw [HasLabel]
  exact or_congr_right ⟨fun ⟨⟨c, hc⟩, h⟩ => ⟨c, hc, h⟩, fun ⟨c, hc, h⟩ => ⟨⟨c, hc⟩, h⟩⟩

/-- Strict (proper) subtree relation on `LTree α`: `t₁` is a proper subtree of `t₂` if `t₁`
equals an immediate child of `t₂` or is a proper subtree of an immediate child of `t₂`. -/
def ProperSubtree (t₁ : LTree α) : LTree α → Prop
  | .node _ cs => ∃ c : {x // x ∈ cs}, t₁ = c.1 ∨ ProperSubtree t₁ c.1
termination_by t₂ => t₂.size
decreasing_by exact size_lt_of_mem_children c.2

theorem properSubtree_node_iff {t₁ : LTree α} {a₂ : α} {c₂ : List (LTree α)} :
    ProperSubtree t₁ (.node a₂ c₂) ↔ ∃ c ∈ c₂, t₁ = c ∨ ProperSubtree t₁ c := by
  rw [ProperSubtree]
  exact ⟨fun ⟨⟨c, hc⟩, h⟩ => ⟨c, hc, h⟩, fun ⟨c, hc, h⟩ => ⟨⟨c, hc⟩, h⟩⟩

theorem ProperSubtree.size_lt {t₁ t₂ : LTree α} (h : ProperSubtree t₁ t₂) : t₁.size < t₂.size := by
  induction t₂ using LTree.ind with
  | hnode a₂ c₂ ih =>
    rw [properSubtree_node_iff] at h
    rcases h with ⟨c, hc, rfl | hsub⟩
    · exact size_lt_of_mem_children hc
    · exact Nat.lt_trans (ih c hc hsub) (size_lt_of_mem_children hc)

end LTree

section ListHelpers

private theorem sublistForall₂_refl_of_mem {β : Type u} {R : β → β → Prop} {l : List β}
    (h : ∀ x ∈ l, R x x) : List.SublistForall₂ R l l := by
  induction l with
  | nil => exact .nil
  | cons x xs ih =>
    exact .cons (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem x hy))

private theorem sublistForall₂_mono {β : Type u} {R S : β → β → Prop} {l₁ l₂ : List β}
    (hRS : ∀ x ∈ l₁, ∀ y ∈ l₂, R x y → S x y) (h : List.SublistForall₂ R l₁ l₂) :
    List.SublistForall₂ S l₁ l₂ := by
  induction h with
  | nil => exact .nil
  | @cons a₁ a₂ l₁ l₂ hab _ ih =>
    exact .cons (hRS a₁ List.mem_cons_self a₂ List.mem_cons_self hab)
      (ih fun x hx y hy => hRS x (List.mem_cons_of_mem a₁ hx) y (List.mem_cons_of_mem a₂ hy))
  | @cons_right a l₁ l₂ _ ih =>
    exact .cons_right (ih fun x hx y hy => hRS x hx y (List.mem_cons_of_mem a hy))

private theorem sublistForall₂_exists_right {β : Type u} {R : β → β → Prop} {l₁ l₂ : List β}
    (h : List.SublistForall₂ R l₁ l₂) {x : β} (hx : x ∈ l₁) :
    ∃ y ∈ l₂, R x y := by
  induction h with
  | nil => cases hx
  | @cons a₁ a₂ l₁ l₂ hab _ ih =>
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨a₂, List.mem_cons_self, hab⟩
    · rcases ih hx' with ⟨y, hy, hxy⟩
      exact ⟨y, List.mem_cons_of_mem a₂ hy, hxy⟩
  | @cons_right a l₁ l₂ _ ih =>
    rcases ih hx with ⟨y, hy, hxy⟩
    exact ⟨y, List.mem_cons_of_mem a hy, hxy⟩

private theorem sublistForall₂_trans_of_mem {β : Type u} {R : β → β → Prop} {l₁ l₂ l₃ : List β}
    (htrans : ∀ z ∈ l₃, ∀ x y, R x y → R y z → R x z)
    (h₁₂ : List.SublistForall₂ R l₁ l₂) (h₂₃ : List.SublistForall₂ R l₂ l₃) :
    List.SublistForall₂ R l₁ l₃ := by
  induction h₂₃ generalizing l₁ with
  | nil =>
    cases h₁₂
    exact .nil
  | @cons b c l₂ l₃ hbc _ ih =>
    cases h₁₂ with
    | nil => exact .nil
    | cons hab h₁₂' =>
      exact .cons (htrans c List.mem_cons_self _ _ hab hbc)
        (ih (fun z hz => htrans z (List.mem_cons_of_mem c hz)) h₁₂')
    | cons_right h₁₂' =>
      exact .cons_right (ih (fun z hz => htrans z (List.mem_cons_of_mem c hz)) h₁₂')
  | @cons_right c l₂ l₃ _ ih =>
    exact .cons_right (ih (fun z hz => htrans z (List.mem_cons_of_mem c hz)) h₁₂)

private theorem sublistForall₂_sum_le {β : Type u} {R : β → β → Prop} {f : β → ℕ}
    {l₁ l₂ : List β} (h : List.SublistForall₂ R l₁ l₂)
    (hmono : ∀ y ∈ l₂, ∀ x, R x y → f x ≤ f y) :
    (l₁.map f).sum ≤ (l₂.map f).sum := by
  induction h with
  | nil => simp
  | @cons x y xs ys hxy _ ih =>
    have h1 := hmono y List.mem_cons_self x hxy
    have h2 := ih fun z hz => hmono z (List.mem_cons_of_mem y hz)
    simp
    omega
  | @cons_right y xs ys _ ih =>
    have h2 := ih fun z hz => hmono z (List.mem_cons_of_mem y hz)
    simp
    omega

private theorem sublistForall₂_to_embedding {β : Type u} {R : β → β → Prop} {l₁ l₂ : List β}
    (h : List.SublistForall₂ R l₁ l₂) :
    ∃ φ : Fin l₁.length ↪ Fin l₂.length, ∀ i : Fin l₁.length, R l₁[i] l₂[φ i] := by
  induction h with
  | nil =>
    exact ⟨⟨Fin.elim0, fun i => Fin.elim0 i⟩, fun i => Fin.elim0 i⟩
  | @cons a₁ a₂ l₁ l₂ hab _ ih =>
    rcases ih with ⟨φ, hφ⟩
    refine ⟨⟨fun i => Fin.cases 0 (fun j => (φ j).succ) i, ?_⟩, ?_⟩
    · intro i₁ i₂ heq
      cases i₁ using Fin.cases with
      | zero =>
        cases i₂ using Fin.cases with
        | zero => rfl
        | succ j₂ => exact absurd heq (Fin.succ_ne_zero _).symm
      | succ j₁ =>
        cases i₂ using Fin.cases with
        | zero => exact absurd heq (Fin.succ_ne_zero _)
        | succ j₂ =>
          have hsucc : (φ j₁).succ = (φ j₂).succ := heq
          exact congrArg Fin.succ (φ.injective (Fin.succ_inj.mp hsucc))
    · intro i
      cases i using Fin.cases with
      | zero => exact hab
      | succ j => exact hφ j
  | @cons_right a l₁ l₂ _ ih =>
    rcases ih with ⟨φ, hφ⟩
    refine ⟨φ.trans ⟨Fin.succ, fun _ _ h => Fin.succ_inj.mp h⟩, fun i => hφ i⟩

private theorem perm_to_equiv {β : Type u} {l₁ l₂ : List β} (h : l₁.Perm l₂) :
    ∃ e : Fin l₁.length ≃ Fin l₂.length, ∀ i : Fin l₁.length, l₁[i] = l₂[e i] := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | @cons x l₁ l₂ _ ih =>
    rcases ih with ⟨e, he⟩
    refine ⟨⟨fun i => Fin.cases 0 (fun j => (e j).succ) i,
             fun i => Fin.cases 0 (fun j => (e.symm j).succ) i,
             fun i => by cases i using Fin.cases <;> simp,
             fun i => by cases i using Fin.cases <;> simp⟩, ?_⟩
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact he j
  | swap x y l =>
    let sw : Fin (y :: x :: l).length ≃ Fin (x :: y :: l).length :=
      Equiv.swap ⟨0, by simp⟩ ⟨1, by simp⟩
    refine ⟨sw, fun i => ?_⟩
    rcases i with ⟨i, hi⟩
    match i with
    | 0 => simp [sw]
    | 1 => simp [sw]
    | k + 2 =>
      have h0 : (⟨k + 2, hi⟩ : Fin (y :: x :: l).length) ≠ ⟨0, by simp⟩ := by simp
      have h1 : (⟨k + 2, hi⟩ : Fin (y :: x :: l).length) ≠ ⟨1, by simp⟩ := by
        intro heq; have hval := congrArg Fin.val heq; dsimp at hval; omega
      have hsw : sw ⟨k + 2, hi⟩ = ⟨k + 2, hi⟩ := Equiv.swap_apply_of_ne_of_ne h0 h1
      simp only [hsw]
      rfl
  | trans _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨e₁, he₁⟩
    rcases ih₂ with ⟨e₂, he₂⟩
    exact ⟨e₁.trans e₂, fun i => (he₁ i).trans (he₂ (e₁ i))⟩

private theorem perm_cons_eraseIdx {β : Type u} (l : List β) (j : Fin l.length) :
    (l[j] :: l.eraseIdx j.1).Perm l := by
  induction l with
  | nil => exact Fin.elim0 j
  | cons a l ih =>
    cases j using Fin.cases with
    | zero => exact .refl _
    | succ k => exact (List.Perm.swap a l[k] (l.eraseIdx k.1)).trans ((ih k).cons a)

private theorem exists_embedding_iff_exists_perm_sublistForall₂ {β : Type u} {R : β → β → Prop}
    {l₁ l₂ : List β} :
    (∃ φ : Fin l₁.length ↪ Fin l₂.length, ∀ i : Fin l₁.length, R l₁[i] l₂[φ i]) ↔
      ∃ l₂' : List β, l₂'.Perm l₂ ∧ List.SublistForall₂ R l₁ l₂' := by
  constructor
  · intro h
    induction l₁ generalizing l₂ with
    | nil => exact ⟨l₂, .refl _, .nil⟩
    | cons a as ih =>
      rcases h with ⟨φ, hφ⟩
      let j₀ : Fin l₂.length := φ 0
      let l₂' : List β := l₂.eraseIdx j₀.1
      have hlen : l₂'.length = l₂.length - 1 := List.length_eraseIdx_of_lt j₀.2
      have hne : ∀ i : Fin as.length, (φ i.succ).1 ≠ j₀.1 := fun i heq =>
        Fin.succ_ne_zero i (φ.injective (Fin.ext heq))
      let ψfun : Fin as.length → Fin l₂'.length := fun i =>
        if hlt : (φ i.succ).1 < j₀.1 then
          ⟨(φ i.succ).1, by rw [hlen]; omega⟩
        else
          ⟨(φ i.succ).1 - 1, by rw [hlen]; have := (φ i.succ).2; have := hne i; omega⟩
      have hψ_inj : Function.Injective ψfun := by
        intro i₁ i₂ heq
        have hval : (ψfun i₁).1 = (ψfun i₂).1 := congrArg Fin.val heq
        by_cases h1 : (φ i₁.succ).1 < j₀.1 <;> by_cases h2 : (φ i₂.succ).1 < j₀.1
        · simp only [ψfun, h1, h2, ↓reduceDIte] at hval
          exact Fin.succ_inj.mp (φ.injective (Fin.ext hval))
        · simp only [ψfun, h1, h2, ↓reduceDIte] at hval
          have := hne i₂
          omega
        · simp only [ψfun, h1, h2, ↓reduceDIte] at hval
          have := hne i₁
          omega
        · simp only [ψfun, h1, h2, ↓reduceDIte] at hval
          have := hne i₁
          have := hne i₂
          exact Fin.succ_inj.mp (φ.injective (Fin.ext (by omega)))
      have hψ_get : ∀ i : Fin as.length, l₂'[ψfun i] = l₂[φ i.succ] := by
        intro i
        by_cases hlt : (φ i.succ).1 < j₀.1
        · simp only [ψfun, hlt, ↓reduceDIte, l₂', Fin.getElem_fin]
          rw [List.getElem_eraseIdx, dite_eq_left hlt]
        · simp only [ψfun, hlt, ↓reduceDIte, l₂', Fin.getElem_fin]
          have hne' := hne i
          have hnotlt : ¬ (φ i.succ).1 - 1 < j₀.1 := by omega
          rw [List.getElem_eraseIdx, dite_eq_right hnotlt]
          congr 1
          omega
      rcases ih (l₂ := l₂') ⟨⟨ψfun, hψ_inj⟩, fun i => by
          change R as[i] l₂'[ψfun i]
          rw [hψ_get i]
          exact hφ i.succ⟩ with ⟨l'', hl''_perm, hl''_sub⟩
      refine ⟨l₂[j₀] :: l'', ?_, .cons (hφ 0) hl''_sub⟩
      exact (hl''_perm.cons l₂[j₀]).trans (perm_cons_eraseIdx l₂ j₀)
  · rintro ⟨l₂', hperm, hsub⟩
    rcases sublistForall₂_to_embedding hsub with ⟨φ, hφ⟩
    rcases perm_to_equiv hperm with ⟨e, he⟩
    refine ⟨φ.trans e.toEmbedding, fun i => ?_⟩
    simpa [he (φ i)] using hφ i

end ListHelpers

/-- Homeomorphic (inf-preserving) ordered tree embedding relative to a label relation `r`.
`TreeEmbed r t₁ t₂` holds when either `t₁` embeds into some immediate child of `t₂`, or the roots
are related by `r` and the children of `t₁` embed order-preservingly into the children of `t₂`
via Mathlib's `List.SublistForall₂`. -/
def TreeEmbed {α : Type u} (r : α → α → Prop) (t₁ : LTree α) : LTree α → Prop
  | .node a₂ c₂ =>
      (∃ c : {x // x ∈ c₂}, TreeEmbed r t₁ c.1) ∨
      (match t₁ with
       | .node a₁ c₁ =>
           r a₁ a₂ ∧
           List.SublistForall₂ (fun x (y : {y // y ∈ c₂}) => TreeEmbed r x y.1) c₁ c₂.attach)
termination_by t₂ => t₂.size
decreasing_by
  · exact LTree.size_lt_of_mem_children c.2
  · exact LTree.size_lt_of_mem_children y.2

theorem treeEmbed_node_iff {α : Type u} {r : α → α → Prop} {a₁ a₂ : α}
    {c₁ c₂ : List (LTree α)} :
    TreeEmbed r (.node a₁ c₁) (.node a₂ c₂) ↔
      (∃ c ∈ c₂, TreeEmbed r (.node a₁ c₁) c) ∨
      (r a₁ a₂ ∧ List.SublistForall₂ (TreeEmbed r) c₁ c₂) := by
  rw [TreeEmbed]
  have h1 : (∃ c : {x // x ∈ c₂}, TreeEmbed r (.node a₁ c₁) c.1) ↔
      (∃ c ∈ c₂, TreeEmbed r (.node a₁ c₁) c) :=
    ⟨fun ⟨⟨c, hc⟩, h⟩ => ⟨c, hc, h⟩, fun ⟨c, hc, h⟩ => ⟨⟨c, hc⟩, h⟩⟩
  have h2 : List.SublistForall₂ (fun x (y : {y // y ∈ c₂}) => TreeEmbed r x y.1) c₁ c₂.attach ↔
      List.SublistForall₂ (TreeEmbed r) c₁ c₂ := by
    have hmap : c₂.attach.map Subtype.val = c₂ := by simp
    rw [← List.sublistForall₂_map_right_iff (f := Subtype.val), hmap]
  simp only [h1, h2]

namespace TreeEmbed

variable {α : Type u}

/-- Embedding into an immediate child of a node yields an embedding into the node. -/
theorem of_mem_children {r : α → α → Prop} {t₁ : LTree α} {a₂ : α} {c₂ : List (LTree α)}
    {c : LTree α} (hc : c ∈ c₂) (h : TreeEmbed r t₁ c) :
    TreeEmbed r t₁ (.node a₂ c₂) := by
  cases t₁ with
  | node a₁ c₁ => exact treeEmbed_node_iff.mpr (.inl ⟨c, hc, h⟩)

/-- Matching roots under `r` and children via `List.SublistForall₂ (TreeEmbed r)` yields a tree
embedding. -/
theorem node {r : α → α → Prop} {a₁ a₂ : α} {c₁ c₂ : List (LTree α)}
    (ha : r a₁ a₂) (hc : List.SublistForall₂ (TreeEmbed r) c₁ c₂) :
    TreeEmbed r (.node a₁ c₁) (.node a₂ c₂) :=
  treeEmbed_node_iff.mpr (.inr ⟨ha, hc⟩)

theorem of_mem_children' {r : α → α → Prop} {t₁ t₂ c : LTree α}
    (hc : c ∈ t₂.children) (h : TreeEmbed r t₁ c) :
    TreeEmbed r t₁ t₂ := by
  cases t₂
  exact of_mem_children hc h

/-- Reflexivity of `TreeEmbed r` for any reflexive label relation `r`. -/
theorem refl {r : α → α → Prop} (hr : ∀ a, r a a) (t : LTree α) : TreeEmbed r t t := by
  induction t using LTree.ind with
  | hnode a cs ih => exact node (hr a) (sublistForall₂_refl_of_mem ih)

/-- Monotonicity of `TreeEmbed r` in the label relation `r`. -/
theorem mono {r s : α → α → Prop} (hrs : ∀ a b, r a b → s a b) {t₁ t₂ : LTree α}
    (h : TreeEmbed r t₁ t₂) : TreeEmbed s t₁ t₂ := by
  induction t₂ using LTree.ind generalizing t₁ with
  | hnode a₂ c₂ ih =>
    cases t₁ with
    | node a₁ c₁ =>
      rcases treeEmbed_node_iff.mp h with ⟨c, hc, hsub⟩ | ⟨ha, hlist⟩
      · exact of_mem_children hc (ih c hc hsub)
      · exact node (hrs a₁ a₂ ha)
          (sublistForall₂_mono (fun _ _ y hy => ih y hy) hlist)

/-- Transitivity of `TreeEmbed r` for any transitive label relation `r`. -/
theorem trans {r : α → α → Prop} (hr : ∀ a b c, r a b → r b c → r a c)
    {t₁ t₂ t₃ : LTree α} (h₁₂ : TreeEmbed r t₁ t₂) (h₂₃ : TreeEmbed r t₂ t₃) :
    TreeEmbed r t₁ t₃ := by
  induction t₃ using LTree.ind generalizing t₁ t₂ with
  | hnode a₃ c₃ ih =>
    cases t₂ with
    | node a₂ c₂ =>
      rcases treeEmbed_node_iff.mp h₂₃ with ⟨c, hc, h₂c⟩ | ⟨ha₂₃, hlist₂₃⟩
      · exact of_mem_children hc (ih c hc h₁₂ h₂c)
      · cases t₁ with
        | node a₁ c₁ =>
          rcases treeEmbed_node_iff.mp h₁₂ with ⟨c, hc, h₁c⟩ | ⟨ha₁₂, hlist₁₂⟩
          · rcases sublistForall₂_exists_right hlist₂₃ hc with ⟨c', hc', hcc'⟩
            exact of_mem_children hc' (ih c' hc' h₁c hcc')
          · exact node (hr a₁ a₂ a₃ ha₁₂ ha₂₃)
              (sublistForall₂_trans_of_mem (fun z hz _ _ => ih z hz) hlist₁₂ hlist₂₃)

/-- If `r` is a preorder on `α`, then `TreeEmbed r` is a preorder on `LTree α`. -/
theorem isPreorder (r : α → α → Prop) [IsPreorder α r] : IsPreorder (LTree α) (TreeEmbed r) :=
  { refl := refl (fun a => refl_of r a)
    trans := fun _ _ _ h1 h2 => trans (r := r) (fun _ _ _ hab hbc => trans_of r hab hbc) h1 h2 }

/-- Proper subtrees embed into their host tree whenever `r` is reflexive. -/
theorem of_properSubtree {r : α → α → Prop} (hr : ∀ a, r a a) {t₁ t₂ : LTree α}
    (h : LTree.ProperSubtree t₁ t₂) : TreeEmbed r t₁ t₂ := by
  induction t₂ using LTree.ind with
  | hnode a₂ c₂ ih =>
    rw [LTree.properSubtree_node_iff] at h
    rcases h with ⟨c, hc, heq | hsub⟩
    · subst heq
      exact of_mem_children hc (refl hr t₁)
    · exact of_mem_children hc (ih c hc hsub)

/-- Ordered tree embedding never decreases vertex count. -/
theorem size_le {r : α → α → Prop} {t₁ t₂ : LTree α} (h : TreeEmbed r t₁ t₂) :
    t₁.size ≤ t₂.size := by
  induction t₂ using LTree.ind generalizing t₁ with
  | hnode a₂ c₂ ih =>
    cases t₁ with
    | node a₁ c₁ =>
      rcases treeEmbed_node_iff.mp h with ⟨c, hc, hsub⟩ | ⟨_, hlist⟩
      · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (ih c hc hsub) (LTree.size_lt_of_mem_children hc))
      · rw [LTree.size_node, LTree.size_node]
        have := sublistForall₂_sum_le (f := LTree.size) hlist (fun y hy x => ih y hy)
        omega

/-- For equality of labels, an ordered tree embedding between trees of equal size is an equality. -/
theorem eq_of_size_eq {t₁ t₂ : LTree α} (h : TreeEmbed Eq t₁ t₂) (hsz : t₁.size = t₂.size) :
    t₁ = t₂ := by
  induction t₂ using LTree.ind generalizing t₁ with
  | hnode a₂ c₂ ih =>
    cases t₁ with
    | node a₁ c₁ =>
      rcases treeEmbed_node_iff.mp h with ⟨c, hc, hsub⟩ | ⟨rfl, hlist⟩
      · exfalso
        have h1 := size_le hsub
        have h2 := LTree.size_lt_of_mem_children (a := a₂) hc
        omega
      · congr 1
        have hsum_eq : (c₁.map LTree.size).sum = (c₂.map LTree.size).sum := by
          rw [LTree.size_node, LTree.size_node] at hsz
          omega
        have hlist_eq : ∀ {l₁ l₂ : List (LTree α)},
            List.SublistForall₂ (TreeEmbed Eq) l₁ l₂ →
            (∀ y ∈ l₂, ∀ x, TreeEmbed Eq x y → x.size = y.size → x = y) →
            (l₁.map LTree.size).sum = (l₂.map LTree.size).sum →
            l₁ = l₂ := by
          intro l₁ l₂ hl hih heq
          induction hl with
          | @nil l₂' =>
            cases l₂' with
            | nil => rfl
            | cons y ys =>
              have hy := y.size_pos
              simp at heq
              omega
          | @cons x y xs ys hxy hrest ihl =>
            have hxy_le := size_le hxy
            have hrest_le : (xs.map LTree.size).sum ≤ (ys.map LTree.size).sum :=
              sublistForall₂_sum_le (f := LTree.size) hrest (fun _ _ _ => size_le)
            simp at heq
            have hxy_eq : x.size = y.size := by omega
            have hrest_eq : (xs.map LTree.size).sum = (ys.map LTree.size).sum := by omega
            rw [hih y List.mem_cons_self x hxy hxy_eq,
              ihl (fun z hz => hih z (List.mem_cons_of_mem y hz)) hrest_eq]
          | @cons_right y xs ys hrest _ =>
            exfalso
            have hrest_le : (xs.map LTree.size).sum ≤ (ys.map LTree.size).sum :=
              sublistForall₂_sum_le (f := LTree.size) hrest (fun _ _ _ => size_le)
            have hy_pos := y.size_pos
            simp at heq
            omega
        exact hlist_eq hlist (fun y hy x => ih y hy) hsum_eq

end TreeEmbed

/-- Homeomorphic (inf-preserving) unordered tree embedding relative to a label relation `r`.
`UnorderedTreeEmbed r t₁ t₂` holds when either `t₁` embeds into some immediate child of `t₂`, or
the roots are related by `r` and the children of `t₁` injectively embed into the children of `t₂`.
By `unorderedTreeEmbed_node_iff_perm`, this is equivalent to child matching via a permutation and
`List.SublistForall₂`. -/
def UnorderedTreeEmbed {α : Type u} (r : α → α → Prop) (t₁ : LTree α) : LTree α → Prop
  | .node a₂ c₂ =>
      (∃ c : {x // x ∈ c₂}, UnorderedTreeEmbed r t₁ c.1) ∨
      (match t₁ with
       | .node a₁ c₁ =>
           r a₁ a₂ ∧
           ∃ φ : Fin c₁.length ↪ Fin c₂.length,
             ∀ i : Fin c₁.length, UnorderedTreeEmbed r c₁[i] c₂[φ i])
termination_by t₂ => t₂.size
decreasing_by
  · exact LTree.size_lt_of_mem_children c.2
  · exact LTree.size_lt_of_mem_children (List.getElem_mem (φ i).2)

theorem unorderedTreeEmbed_node_iff {α : Type u} {r : α → α → Prop} {a₁ a₂ : α}
    {c₁ c₂ : List (LTree α)} :
    UnorderedTreeEmbed r (.node a₁ c₁) (.node a₂ c₂) ↔
      (∃ c ∈ c₂, UnorderedTreeEmbed r (.node a₁ c₁) c) ∨
      (r a₁ a₂ ∧ ∃ φ : Fin c₁.length ↪ Fin c₂.length,
        ∀ i : Fin c₁.length, UnorderedTreeEmbed r c₁[i] c₂[φ i]) := by
  rw [UnorderedTreeEmbed]
  exact or_congr_left ⟨fun ⟨⟨c, hc⟩, h⟩ => ⟨c, hc, h⟩, fun ⟨c, hc, h⟩ => ⟨⟨c, hc⟩, h⟩⟩

/-- Permutation + `List.SublistForall₂` characterization of `UnorderedTreeEmbed`. -/
theorem unorderedTreeEmbed_node_iff_perm {α : Type u} {r : α → α → Prop} {a₁ a₂ : α}
    {c₁ c₂ : List (LTree α)} :
    UnorderedTreeEmbed r (.node a₁ c₁) (.node a₂ c₂) ↔
      (∃ c ∈ c₂, UnorderedTreeEmbed r (.node a₁ c₁) c) ∨
      (r a₁ a₂ ∧ ∃ c₂' : List (LTree α),
        c₂'.Perm c₂ ∧ List.SublistForall₂ (UnorderedTreeEmbed r) c₁ c₂') := by
  rw [unorderedTreeEmbed_node_iff, exists_embedding_iff_exists_perm_sublistForall₂]

namespace UnorderedTreeEmbed

variable {α : Type u}

theorem of_mem_children {r : α → α → Prop} {t₁ : LTree α} {a₂ : α} {c₂ : List (LTree α)}
    {c : LTree α} (hc : c ∈ c₂) (h : UnorderedTreeEmbed r t₁ c) :
    UnorderedTreeEmbed r t₁ (.node a₂ c₂) := by
  cases t₁ with
  | node a₁ c₁ => exact unorderedTreeEmbed_node_iff.mpr (.inl ⟨c, hc, h⟩)

theorem node {r : α → α → Prop} {a₁ a₂ : α} {c₁ c₂ : List (LTree α)}
    (ha : r a₁ a₂) (φ : Fin c₁.length ↪ Fin c₂.length)
    (hφ : ∀ i : Fin c₁.length, UnorderedTreeEmbed r c₁[i] c₂[φ i]) :
    UnorderedTreeEmbed r (.node a₁ c₁) (.node a₂ c₂) :=
  unorderedTreeEmbed_node_iff.mpr (.inr ⟨ha, φ, hφ⟩)

theorem refl {r : α → α → Prop} (hr : ∀ a, r a a) (t : LTree α) : UnorderedTreeEmbed r t t := by
  induction t using LTree.ind with
  | hnode a cs ih =>
    exact node (hr a) (Function.Embedding.refl _) fun i => ih cs[i] (List.getElem_mem i.2)

theorem mono {r s : α → α → Prop} (hrs : ∀ a b, r a b → s a b) {t₁ t₂ : LTree α}
    (h : UnorderedTreeEmbed r t₁ t₂) : UnorderedTreeEmbed s t₁ t₂ := by
  induction t₂ using LTree.ind generalizing t₁ with
  | hnode a₂ c₂ ih =>
    cases t₁ with
    | node a₁ c₁ =>
      rcases unorderedTreeEmbed_node_iff.mp h with ⟨c, hc, hsub⟩ | ⟨ha, φ, hφ⟩
      · exact of_mem_children hc (ih c hc hsub)
      · exact node (hrs a₁ a₂ ha) φ fun i => ih c₂[φ i] (List.getElem_mem (φ i).2) (hφ i)

theorem trans {r : α → α → Prop} (hr : ∀ a b c, r a b → r b c → r a c)
    {t₁ t₂ t₃ : LTree α} (h₁₂ : UnorderedTreeEmbed r t₁ t₂)
    (h₂₃ : UnorderedTreeEmbed r t₂ t₃) :
    UnorderedTreeEmbed r t₁ t₃ := by
  induction t₃ using LTree.ind generalizing t₁ t₂ with
  | hnode a₃ c₃ ih =>
    cases t₂ with
    | node a₂ c₂ =>
      rcases unorderedTreeEmbed_node_iff.mp h₂₃ with ⟨c, hc, h₂c⟩ | ⟨ha₂₃, φ₂₃, hφ₂₃⟩
      · exact of_mem_children hc (ih c hc h₁₂ h₂c)
      · cases t₁ with
        | node a₁ c₁ =>
          rcases unorderedTreeEmbed_node_iff.mp h₁₂ with ⟨c, hc, h₁c⟩ | ⟨ha₁₂, φ₁₂, hφ₁₂⟩
          · rcases List.getElem_of_mem hc with ⟨idx, hidx, rfl⟩
            let j : Fin c₂.length := ⟨idx, hidx⟩
            exact of_mem_children (List.getElem_mem (φ₂₃ j).2)
              (ih c₃[φ₂₃ j] (List.getElem_mem (φ₂₃ j).2) h₁c (hφ₂₃ j))
          · exact node (hr a₁ a₂ a₃ ha₁₂ ha₂₃) (φ₁₂.trans φ₂₃) fun i =>
              ih c₃[φ₂₃ (φ₁₂ i)] (List.getElem_mem (φ₂₃ (φ₁₂ i)).2) (hφ₁₂ i) (hφ₂₃ (φ₁₂ i))

theorem isPreorder (r : α → α → Prop) [IsPreorder α r] :
    IsPreorder (LTree α) (UnorderedTreeEmbed r) :=
  { refl := refl (fun a => refl_of r a)
    trans := fun _ _ _ h1 h2 => trans (r := r) (fun _ _ _ hab hbc => trans_of r hab hbc) h1 h2 }

/-- Unordered tree embedding never decreases vertex count. -/
theorem size_le {r : α → α → Prop} {t₁ t₂ : LTree α} (h : UnorderedTreeEmbed r t₁ t₂) :
    t₁.size ≤ t₂.size := by
  induction t₂ using LTree.ind generalizing t₁ with
  | hnode a₂ c₂ ih =>
    cases t₁ with
    | node a₁ c₁ =>
      rcases unorderedTreeEmbed_node_iff_perm.mp h with ⟨c, hc, hsub⟩ | ⟨_, c₂', hperm, hsub⟩
      · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (ih c hc hsub) (LTree.size_lt_of_mem_children hc))
      · rw [LTree.size_node, LTree.size_node]
        have hsum_le : (c₁.map LTree.size).sum ≤ (c₂'.map LTree.size).sum :=
          sublistForall₂_sum_le (f := LTree.size) hsub fun y hy x =>
            ih y (hperm.subset hy)
        have hsum_eq : (c₂'.map LTree.size).sum = (c₂.map LTree.size).sum :=
          (hperm.map LTree.size).sum_eq
        omega

end UnorderedTreeEmbed

/-- Every ordered tree embedding is also an unordered tree embedding. -/
theorem TreeEmbed.toUnordered {α : Type u} {r : α → α → Prop} {t₁ t₂ : LTree α}
    (h : TreeEmbed r t₁ t₂) : UnorderedTreeEmbed r t₁ t₂ := by
  induction t₂ using LTree.ind generalizing t₁ with
  | hnode a₂ c₂ ih =>
    cases t₁ with
    | node a₁ c₁ =>
      rcases treeEmbed_node_iff.mp h with ⟨c, hc, hsub⟩ | ⟨ha, hlist⟩
      · exact UnorderedTreeEmbed.of_mem_children hc (ih c hc hsub)
      · rcases sublistForall₂_to_embedding hlist with ⟨φ, hφ⟩
        exact UnorderedTreeEmbed.node ha φ fun i =>
          ih c₂[φ i] (List.getElem_mem (φ i).2) (hφ i)

/-- A single-vertex tree `node a []` embeds into `t` (ordered, under `Eq`) iff `a` appears in `t`. -/
theorem hasLabel_iff_treeEmbed_leaf {α : Type u} {a : α} {t : LTree α} :
    LTree.HasLabel a t ↔ TreeEmbed Eq (.node a []) t := by
  induction t using LTree.ind with
  | hnode b cs ih =>
    rw [LTree.hasLabel_node_iff, treeEmbed_node_iff]
    constructor
    · rintro (rfl | ⟨c, hc, h⟩)
      · exact .inr ⟨rfl, .nil⟩
      · exact .inl ⟨c, hc, (ih c hc).mp h⟩
    · rintro (⟨c, hc, h⟩ | ⟨rfl, _⟩)
      · exact .inr ⟨c, hc, (ih c hc).mpr h⟩
      · exact .inl rfl

/-- A single-vertex tree `node a []` embeds into `t` (unordered, under `Eq`) iff `a` appears in `t`. -/
theorem hasLabel_iff_unorderedTreeEmbed_leaf {α : Type u} {a : α} {t : LTree α} :
    LTree.HasLabel a t ↔ UnorderedTreeEmbed Eq (.node a []) t := by
  induction t using LTree.ind with
  | hnode b cs ih =>
    rw [LTree.hasLabel_node_iff, unorderedTreeEmbed_node_iff]
    constructor
    · rintro (rfl | ⟨c, hc, h⟩)
      · exact .inr ⟨rfl, ⟨Fin.elim0, fun i => Fin.elim0 i⟩, fun i => Fin.elim0 i⟩
      · exact .inl ⟨c, hc, (ih c hc).mp h⟩
    · rintro (⟨c, hc, h⟩ | ⟨rfl, _⟩)
      · exact .inr ⟨c, hc, (ih c hc).mpr h⟩
      · exact .inl rfl

end TruthMines.Core.Order.KruskalTreeTheorem
