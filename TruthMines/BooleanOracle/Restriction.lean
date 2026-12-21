-- SPDX-License-Identifier: MIT
module

public import TruthMines.BooleanOracle.Queries

/-!
# Partial assignments and positive certificates

A short positive certificate for each yes-input suffices. The order in which
we look for a live certificate is fixed before revealing the restriction.
-/

@[expose] public section
namespace TruthMines.BooleanOracle
namespace Switch
open Finset
noncomputable section

abbrev Cube (A : Type) := A → Bool
abbrev Partial (A : Type) := A → Option Bool

variable {A : Type} {w k : ℕ} {f : Cube A → Bool}

def fill (ρ : Partial A) (x : Cube A) : Cube A := fun a ↦ (ρ a).getD (x a)
def pin (ρ : Partial A) (f : Cube A → Bool) : Cube A → Bool := fun x ↦ f (fill ρ x)
def Extends (ρ σ : Partial A) : Prop := ∀ a b, ρ a = some b → σ a = some b

lemma Extends.refl (ρ : Partial A) : Extends ρ ρ := fun _ _ h ↦ h

lemma Extends.trans {ρ σ τ : Partial A} (h : Extends ρ σ) (h' : Extends σ τ) :
    Extends ρ τ := fun a b ha ↦ h' a b (h a b ha)

lemma full_const (k : ℕ) {b : Bool} (he : ∀ x, f x = b) : FullQuery k f := by
  intro x
  exact ⟨∅,by simp,fun y _ ↦ (he x).trans (he y).symm⟩

structure Terms (w : ℕ) (f : Cube A → Bool) where
  set : Cube A → Finset A
  size : ∀ u, (set u).card ≤ w
  cert : ∀ u, f u = true → ∀ x, (∀ a ∈ set u, u a = x a) → f x = true

theorem has_terms (h : PositiveQuery w f) : Nonempty (Terms w f) := by
  have hn (u : Cube A) : ∃ s : Finset A, s.card ≤ w ∧
      (f u = true → ∀ x, (∀ a ∈ s, u a = x a) → f x = true) := by
    by_cases he : f u = true
    · obtain ⟨s,hs,hc⟩ := h u he
      exact ⟨s,hs,fun _ x hx ↦ (hc x hx).symm.trans he⟩
    · exact ⟨∅,by simp,fun h' ↦ False.elim (he h')⟩
  choose s hs hc using hn
  exact ⟨s,hs,hc⟩

variable [DecidableEq A]

def patch (ρ : Partial A) (s : Finset A) (u : Cube A) : Partial A :=
  fun a ↦ if a ∈ s then some (u a) else ρ a

def erase (ρ : Partial A) (s : Finset A) : Partial A := fun a ↦ if a ∈ s then none else ρ a

lemma full_patch (ρ : Partial A) (s : Finset A) (hfree : ∀ a ∈ s, ρ a = none)
    (hle : s.card ≤ k) (h : ∀ u, FullQuery (k-s.card) (pin (patch ρ s u) f)) :
    FullQuery k (pin ρ f) := by
  intro x
  obtain ⟨t,ht,hc⟩ := h x x
  refine ⟨s ∪ t, (card_union_le _ _).trans (by omega), fun y hy ↦ ?_⟩
  have he (z : Cube A) (hz : ∀ a ∈ s, x a = z a) : fill (patch ρ s x) z = fill ρ z := by
    funext a
    by_cases ha : a ∈ s
    · simp [fill, patch, ha, hfree a ha, hz a ha]
    · simp [fill, patch, ha]
  have hxy := hc y (fun a ha ↦ hy a (mem_union_right _ ha))
  simpa only [pin, he x (fun _ _ ↦ rfl), he y (fun a ha ↦ hy a (mem_union_left _ ha))]
    using hxy

namespace Terms
variable (D : Terms w f) {ρ σ : Partial A} {u : Cube A}

def Live (ρ : Partial A) (u : Cube A) : Prop :=
  f u = true ∧ ∀ a ∈ D.set u, ∀ b, ρ a = some b → u a = b

def fresh (ρ : Partial A) (u : Cube A) : Finset A := (D.set u).filter (fun a ↦ ρ a = none)

section
omit [DecidableEq A]

lemma fresh_sub (ρ : Partial A) (u : Cube A) : D.fresh ρ u ⊆ D.set u := filter_subset _ _
lemma fresh_free {a : A} (ha : a ∈ D.fresh ρ u) : ρ a = none := (mem_filter.mp ha).2

lemma live_of_yes {x : Cube A} (h : pin ρ f x = true) :
    D.Live ρ (fill ρ x) := by
  refine ⟨h,fun a _ b ha ↦ ?_⟩
  simp [fill, ha]

lemma no_live (k : ℕ) (h : ¬ ∃ v, D.Live ρ v) : FullQuery k (pin ρ f) := by
  refine full_const (b := false) k fun x ↦ ?_
  cases he : pin ρ f x with
  | false => rfl
  | true => exact False.elim (h ⟨_,D.live_of_yes he⟩)

lemma no_fresh (k : ℕ) (hu : D.Live ρ u) (he : (D.fresh ρ u).card = 0) :
    FullQuery k (pin ρ f) := by
  refine full_const (b := true) k (fun x ↦ D.cert u hu.1 (fill ρ x) ?_)
  intro a ha
  cases h : ρ a with
  | none =>
    have hm : a ∈ D.fresh ρ u := mem_filter.mpr ⟨ha,h⟩
    simp [card_eq_zero.mp he] at hm
  | some b => simp [fill, h, hu.2 a ha b h]

end

lemma persist (hu : D.Live ρ u) (he : Extends (patch ρ (D.fresh ρ u) u) σ) :
    D.Live σ u := by
  refine ⟨hu.1, fun a ha b hb ↦ ?_⟩
  have hv : patch ρ (D.fresh ρ u) u a = some (u a) := by
    cases h : ρ a with
    | none => simp [patch, fresh, ha, h]
    | some c => simp [patch, fresh, h, hu.2 a ha c h]
  exact Option.some.inj ((he a (u a) hv).symm.trans hb)

variable [Fintype A]

def First (ρ : Partial A) (u : Cube A) : Prop :=
  D.Live ρ u ∧ ∀ v, D.Live ρ v → Fintype.equivFin (Cube A) u ≤ Fintype.equivFin (Cube A) v

lemma first (h : ¬ FullQuery k (pin ρ f)) :
    ∃ u, D.First ρ u ∧ 0 < (D.fresh ρ u).card := by
  classical
  have hn : (univ.filter (D.Live ρ)).Nonempty := by
    by_contra hem
    exact h (D.no_live k (fun ⟨v,hv⟩ ↦ hem ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩⟩))
  obtain ⟨u,hu,hmin⟩ := exists_min_image _ (Fintype.equivFin (Cube A)) hn
  have hl := (mem_filter.mp hu).2
  refine ⟨u,⟨hl, fun v hv ↦ hmin v (mem_filter.mpr ⟨mem_univ _,hv⟩)⟩, ?_⟩
  exact Nat.pos_of_ne_zero (fun he ↦ h (D.no_fresh k hl he))

lemma same_first {v : Cube A} (hu : D.First ρ u) (hv : D.First ρ v) : u = v :=
  (Fintype.equivFin (Cube A)).injective (le_antisymm (hu.2 v hv.1) (hv.2 u hu.1))

lemma first_persist (hu : D.First ρ u) (he : Extends ρ σ)
    (hs : Extends (patch ρ (D.fresh ρ u) u) σ) : D.First σ u :=
  ⟨D.persist hu.1 hs, fun v hv ↦ hu.2 v ⟨hv.1, fun a ha b hb ↦ hv.2 a ha b (he a b hb)⟩⟩

end Terms
end
end Switch
end TruthMines.BooleanOracle
