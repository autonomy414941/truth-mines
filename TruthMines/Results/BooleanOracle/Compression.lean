-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.BooleanOracle.Packet

/-!
# Compressing a bad restriction

An input with no short certificate after the restriction gives a sequence of
terms. The compressed restriction fixes the still free positions of each term
to make that term satisfied. The saved message allows a decoder to follow
the original, possibly unsatisfying, branch. Only the number of positions
fixed matters for the counting argument.
-/

@[expose] public section
namespace TruthMines.Results.BooleanOracle.Switch
open Finset
noncomputable section
variable {A : Type} [Fintype A] [DecidableEq A] {w k : ℕ} {f : Cube A → Bool}
  {ρ σ τ : Partial A} {s : Finset A} {x : Cube A}

def fixed (ρ : Partial A) : Finset A := univ.filter fun a ↦ ρ a ≠ none

lemma fixed_patch (ρ : Partial A) (s : Finset A) (x : Cube A) :
    fixed (patch ρ s x) = s ∪ fixed ρ := by
  ext a
  simp only [fixed, mem_filter, mem_univ, true_and, mem_union]
  by_cases he : a ∈ s <;> simp [patch, he]

lemma fixed_add (h : ∀ a ∈ s, ρ a = none) (x : Cube A) :
    (fixed (patch ρ s x)).card = s.card + (fixed ρ).card := by
  rw [fixed_patch, card_union_of_disjoint]
  exact disjoint_left.mpr fun a ha hb ↦ (mem_filter.mp hb).2 (h a ha)

lemma fixed_unchanged (h : Extends (patch ρ s x) τ) (u : Cube A) :
    fixed (patch τ s u) = fixed τ := by
  rw [fixed_patch, union_eq_right]
  intro a ha
  have hh := h a (x a) (by simp [patch,ha])
  simp [fixed,hh]

omit [Fintype A] in
lemma patch_extends (h : ∀ a ∈ s, ρ a = none) (x : Cube A) : Extends ρ (patch ρ s x) := by
  intro a b ha
  have hn : a ∉ s := fun hs ↦ by simp [h a hs] at ha
  simp [patch,hn,ha]

omit [Fintype A] in
lemma repatch (h : Extends (patch ρ s x) τ) (u : Cube A) :
    Extends (patch ρ s u) (patch τ s u) := by
  intro a b ha
  by_cases hm : a ∈ s
  · simpa [patch,hm] using ha
  · simpa [patch,hm] using h a b (by simpa [patch,hm] using ha)

omit [Fintype A] in
lemma unpatch (h : Extends (patch ρ s x) τ) (u y : Cube A) (hy : ∀ a ∈ s, y a = x a) :
    patch (patch τ s u) s y = τ := by
  funext a
  by_cases hm : a ∈ s
  · have hh := h a (x a) (by simp [patch,hm])
    simp [patch,hm,hy a hm,hh]
  · simp [patch,hm]

omit [Fintype A] in
lemma erase_patch (h : ∀ a ∈ s, ρ a = none) (x : Cube A) :
    erase (patch ρ s x) s = ρ := by
  funext a
  by_cases hm : a ∈ s
  · simp [erase,hm,h a hm]
  · simp [erase,patch,hm]

namespace Terms
variable (D : Terms w f)

def ShortTape (k : ℕ) (z : Tape w) : Prop := ∀ j, k+w ≤ j → z j = blank w j

def Record (k : ℕ) (ρ σ : Partial A) (z : Tape w) : Prop :=
  Extends ρ σ ∧ (fixed ρ).card + k + 1 ≤ (fixed σ).card ∧
    ShortTape k z ∧ ∀ n, k < n → D.recover n σ z = ρ

lemma compress (k : ℕ) {ρ : Partial A} (h : ¬ FullQuery k (pin ρ f)) :
    ∃ σ z, D.Record k ρ σ z := by
  induction k using Nat.strong_induction_on generalizing ρ with
  | h k ih =>
    obtain ⟨u,hu,hm⟩ := D.first h
    let s := D.fresh ρ u
    have hfree : ∀ a ∈ s, ρ a = none := fun _ ha ↦ D.fresh_free ha
    have hsize : s.card ≤ w := (card_le_card (D.fresh_sub ρ u)).trans (D.size u)
    have hp : 0 < s.card := hm
    have hn : s ≠ ∅ := card_pos.mp hp |>.ne_empty
    have hh : ∃ (x : Cube A) (τ : Partial A) (t : Tape w),
        Extends (patch ρ s x) τ ∧
        (fixed ρ).card + k + 1 ≤ (fixed τ).card ∧
        (∀ j, k+w ≤ s.card+j → t j = blank w j) ∧
        ∀ n, k ≤ n → D.recover n τ t = patch ρ s x := by
      by_cases he : s.card ≤ k
      · have hf : ¬ ∀ x, FullQuery (k-s.card) (pin (patch ρ s x) f) :=
          fun hb ↦ h (full_patch ρ s hfree he hb)
        obtain ⟨x,hx⟩ := not_forall.mp hf
        obtain ⟨τ,t,hext,hc,hz,hr⟩ := ih (k-s.card) (by omega) hx
        refine ⟨x,τ,t,hext,?_,fun j hj ↦ hz j (by omega),fun n hl ↦ hr n (by omega)⟩
        rw [fixed_add hfree] at hc
        omega
      · refine ⟨u,patch ρ s u,blank w, Extends.refl _,?_,fun _ _ ↦ rfl,
            fun n _ ↦ D.recover_blank n _⟩
        rw [fixed_add hfree]
        omega
    obtain ⟨x,τ,t,ht,hc,hz,hr⟩ := hh
    obtain ⟨z,hs,hx,he⟩ := D.message hp (D.fresh_sub ρ u) x t
    let σ := patch τ s u
    have hext : Extends ρ σ := (patch_extends hfree u).trans (repatch ht u)
    have hsel : D.selected σ = u := D.selected_eq (D.first_persist hu hext (repatch ht u))
    refine ⟨σ,z,hext,?_,?_,?_⟩
    · unfold σ
      rw [fixed_unchanged ht]
      exact hc
    · intro j hj
      have hl : j = s.card + (j-s.card) := by omega
      rw [hl, he]
      exact hz _ (by omega)
    · rintro (_|n) hnk
      · omega
      · rw [recover]
        simp only [hsel,hs,hn,ite_false]
        have hbr : patch σ s (D.branch u z) = τ := unpatch ht u (D.branch u z) hx
        rw [hbr, funext he, hr n (by omega), erase_patch hfree]

end Terms
end
end TruthMines.Results.BooleanOracle.Switch
