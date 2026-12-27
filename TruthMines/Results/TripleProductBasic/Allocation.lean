/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Center

/-!
# Allocating the two lower rows

The common scalar shift is the sum of three nonnegative integers.
Each block may use its whole tail unless that would make the
corresponding tensor order negative. At most one block is clipped.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth (descentExponents)
open scoped Classical

open Finset

@[expose] public def size (a : Orders) := ∑ i, a i
@[expose] public def rest (a : Orders) (i : B) := ∑ j ∈ univ.erase i, a j

public lemma rest_add (a : Orders) (i : B) : rest a i + a i = size a :=
  sum_erase_add _ _ (mem_univ i)

public lemma le_rest (a : Orders) {i j : B} (hn : j ≠ i) : a j ≤ rest a i :=
  single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hn,mem_univ _⟩)

public lemma le_size (a : Orders) (i : B) : a i ≤ size a :=
  single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ _)

public lemma rest_congr {a b : Orders} (i : B) (h : ∀ j, j ≠ i → a j = b j) :
    rest a i = rest b i :=
  sum_congr rfl fun j hj => h j (mem_erase.mp hj).1

public lemma size_three (a : Orders) : size a = a 0 + a 1 + a 2 :=
  Fin.sum_univ_three a

namespace Raw

variable (r : Raw)

@[expose] public def shares : Orders := fun i => min (r.tail i) (r.1.k i + r.other i)
@[expose] public def E := size r.shares
@[expose] public def early : Prop := r.1.n < r.E

public structure Safe (e : Orders) : Prop where
  room : ∀ i, r.u i ≤ e i + r.1.l i
  limit : ∀ i, e i ≤ r.tail i
  balance : ∀ i, 2 * e i ≤ r.1.k i + size e

public lemma reset_shares (d : ℕ) : (r.reset d).shares = r.shares := by
  funext i
  simp only [shares,reset_tail,reset_k,reset_other]

public lemma reset_E (d : ℕ) : (r.reset d).E = r.E := by rw [E,E,reset_shares]

public lemma shares_le (i : B) : r.shares i ≤ r.tail i := min_le_left _ _

public lemma strict_share {i : B} (h : r.shares i < r.tail i) :
    r.shares i = r.1.k i + r.other i := by
  unfold shares at h ⊢
  omega

public lemma other_full {i : B} (h : r.shares i < r.tail i) (j : B) (hj : j ≠ i) :
    r.shares j = r.tail j := by
  have hh := r.strict_share h
  have h₁ : r.tail j ≤ r.other i := le_rest r.tail hj
  have h₂ : r.tail i ≤ r.other j := le_rest r.tail (Ne.symm hj)
  exact min_eq_left (by omega)

public lemma tight {i : B} (h : r.shares i < r.tail i) :
    2 * r.shares i = r.1.k i + r.E := by
  have he := rest_add r.shares i
  rw [rest_congr i (r.other_full h)] at he
  have hh : rest r.tail i = r.other i := rfl
  have hh' := r.strict_share h
  unfold E
  omega

public lemma shares_safe (hf : r.fits) : r.Safe r.shares := by
  refine ⟨?_,r.shares_le,?_⟩
  · intro i
    have hi := hf i
    unfold room at hi
    unfold shares tail
    omega
  · intro i
    have he := rest_add r.shares i
    by_cases h : ∀ j, j ≠ i → r.shares j = r.tail j
    · rw [rest_congr i h] at he
      have hl : r.shares i ≤ r.1.k i + rest r.tail i := min_le_right _ _
      omega
    · push Not at h
      obtain ⟨j,hj,hn⟩ := h
      have h' := r.strict_share (lt_of_le_of_ne (r.shares_le j) hn)
      have hl : r.tail i ≤ r.other j := le_rest r.tail (Ne.symm hj)
      have hs := le_rest r.shares hj
      have hi := r.shares_le i
      omega

end Raw

end TruthMines.Results.TripleProductBasic
