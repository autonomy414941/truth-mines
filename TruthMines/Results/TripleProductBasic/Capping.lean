/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.ChartFormulas
public import TruthMines.Results.TripleProductBasic.Tables
import Mathlib.Tactic.FinCases

/-!
# Allocation of orders to a finite rectangle
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth (descentExponents)
open scoped Classical

/-!
## Changing just the leading tensor cell

Its multiplicity controls the moving first row. All the other
indices, including the two lower rows in each block, stay fixed.
-/

section

open Finset

namespace Raw

variable (r : Raw)

@[expose] public def reset (d : ℕ) : Raw :=
  (Function.update r.1 (.inl 0) d,r.2)

@[expose] public def start := (r.reset 0).1.n

public lemma reset_reset (a b : ℕ) : (r.reset a).reset b = r.reset b := by
  simp [reset]

public lemma reset_tri (d : ℕ) : (r.reset d).1.tri 0 = d := by
  simp [reset,Table.tri]

public lemma reset_self : r.reset (r.1.tri 0) = r := by
  simp [reset,Table.tri]

public lemma reset_else (d : ℕ) {c : Cell} (hc : c ≠ 0) :
    (r.reset d).1.tri c = r.1.tri c := by
  simp [reset,Table.tri,hc]

public lemma reset_n (d : ℕ) : (r.reset d).1.n = r.start + d := by
  have he (a : ℕ) : (r.reset a).1.n = ∑ c ∈ univ.erase 0, r.1.tri c + a := by
    rw [Table.n,← sum_erase_add _ _ (mem_univ (0 : Cell)),reset_tri]
    exact congrArg (· + a) (sum_congr rfl fun c hc => reset_else _ _ (mem_erase.mp hc).1)
  rw [start,he,he,add_zero]

public lemma n_eq : r.1.n = r.start + r.1.tri 0 := by
  simpa only [reset_self] using r.reset_n (r.1.tri 0)

public lemma start_le_n : r.start ≤ r.1.n := r.n_eq ▸ Nat.le_add_right _ _

public lemma start_le_total (h : r.lower) : r.start ≤ r.total := by
  have hn := r.n_eq
  have ho := r.outside_le h
  omega

public lemma reset_k (d : ℕ) : (r.reset d).1.k = r.1.k := by
  funext i
  simp [reset,Table.k,Table.single]

public lemma reset_l (d : ℕ) : (r.reset d).1.l = r.1.l := by
  funext i
  simp [reset,Table.l,Table.pair]

public lemma reset_wt (d : ℕ) (i a : B) (ha : a ≠ 0) :
    (r.reset d).wt i a = r.wt i a := by
  have he : (r.reset d).1.margin i a = r.1.margin i a := by
    apply sum_congr rfl
    intro c _
    by_cases hc : c = 0
    · simp [hc,Ne.symm ha]
    · rw [reset_else _ _ hc]
  unfold wt Table.count
  rw [he]
  simp [reset,Table.single,Table.wedge,Table.pair]

public lemma reset_u (d : ℕ) : (r.reset d).u = r.u := by
  funext i
  rw [u,u,reset_wt _ _ _ _ (by decide)]

public lemma reset_v (d : ℕ) : (r.reset d).v = r.v := by
  funext i
  exact reset_wt _ _ _ _ (by decide)

public lemma reset_tail (d : ℕ) : (r.reset d).tail = r.tail := by
  funext i
  rw [tail,tail,reset_l,reset_u,reset_v]

public lemma reset_lower (d : ℕ) : (r.reset d).lower ↔ r.lower := by
  unfold lower
  simp only [reset_wt _ _ _ 2 (by decide),reset_wt _ _ _ 1 (by decide)]

public lemma reset_other (d : ℕ) : (r.reset d).other = r.other := by
  funext i
  simp only [other,reset_tail]

public lemma reset_fits (d : ℕ) : (r.reset d).fits ↔ r.fits := by
  simp only [fits,room,reset_other,reset_l,reset_k,reset_u]

public lemma ext_center {s : Raw} (he : r.reset 0 = s.reset 0) (hn : r.1.n = s.1.n) :
    r = s := by
  have hs : r.start = s.start := congrArg (fun q : Raw => q.1.n) he
  have hh : r.1.tri 0 = s.1.tri 0 := by have := r.n_eq; have := s.n_eq; omega
  have hz := congrArg (fun q => reset q (r.1.tri 0)) he
  simp only [reset_reset] at hz
  rwa [reset_self,hh,reset_self] at hz

end Raw

end

/-!
## Allocating the two lower rows

The common scalar shift is the sum of three nonnegative integers.
Each block may use its whole tail unless that would make the
corresponding tensor order negative. At most one block is clipped.
-/

section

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

end

/-!
## Short initial intervals of the expansion

Before the stable range, cap the shares while keeping their sum
strictly larger than the tensor degree. This will place the Fourier
cutoff in the integer ring.
-/

namespace Raw

variable (r : Raw)

public lemma row_sum (h : r.ordered) (i : B) :
    2 * r.u i + r.v i ≤ r.1.n + r.1.k i + 2 * r.1.l i := by
  have hh := r.lower_of_ordered h
  have he := r.first_row hh i
  obtain ⟨ha,hb⟩ := r.ordered_iff.mp h i
  unfold u v at *
  omega

public lemma tail_bound (h : r.ordered) (i : B) :
    3 * r.tail i ≤ 2 * r.1.n + 2 * r.1.k i + r.1.l i := by
  have hl := r.lower_of_ordered h
  have hh := r.row_sum h i
  have hv := r.v_le hl i
  have ht := r.tail_add hl i
  omega

@[expose] public def cap := r.1.n / 2 + 1

@[expose] public def capped : Orders := fun i => min (r.shares i) (r.1.k i + r.cap)

private lemma rest_lower (i : B) :
    min (rest r.shares i) r.cap ≤ rest r.capped i := by
  by_cases h : ∀ j, j ≠ i → r.capped j = r.shares j
  · rw [rest_congr i h]
    exact min_le_left _ _
  push Not at h
  obtain ⟨j,hj,hne⟩ := h
  apply le_trans _ (le_rest r.capped hj)
  unfold capped at *
  omega

public lemma capped_safe (ho : r.ordered) (hf : r.fits) : r.Safe r.capped := by
  have h := r.shares_safe hf
  refine ⟨?_,fun i => (min_le_left _ _).trans (h.limit i),?_⟩
  · intro i
    have hh := r.row_sum ho i
    have he := h.room i
    unfold capped cap
    omega
  · intro i
    have hl := r.rest_lower i
    have he := h.balance i
    have hr := rest_add r.shares i
    have hr' := rest_add r.capped i
    have hd : r.capped i = min (r.shares i) (r.1.k i + r.cap) := rfl
    omega

public lemma capped_large (hf : r.fits) (he : r.early) : r.1.n < size r.capped := by
  by_cases h : ∀ i, r.capped i = r.shares i
  · rw [funext h]
    exact he
  push Not at h
  obtain ⟨i,hi⟩ := h
  have ha : r.capped i = min (r.shares i) (r.1.k i + r.cap) := rfl
  have hs := (r.shares_safe hf).balance i
  have hc : r.1.n < 2 * r.cap := by unfold cap; omega
  have hr := rest_add r.shares i
  have hl := r.rest_lower i
  have ht := rest_add r.capped i
  omega

public lemma capped_bound : size r.capped ≤ 3 * (r.1.n / 2 + 1) + size r.1.k := by
  rw [size_three,size_three]
  have h (i) : r.capped i ≤ r.1.k i + (r.1.n / 2 + 1) := min_le_right _ _
  have := h 0
  have := h 1
  have := h 2
  omega

public lemma capped_total (ho : r.ordered) (hf : r.fits) :
    3 * size r.capped ≤ 6 * r.1.n + 2 * size r.1.k + size r.1.l := by
  have hl i := (r.capped_safe ho hf).limit i
  rw [size_three,size_three,size_three]
  have := r.tail_bound ho 0
  have := r.tail_bound ho 1
  have := r.tail_bound ho 2
  have := hl 0
  have := hl 1
  have := hl 2
  omega

end Raw

/-!
## The equality case in the saving

If the available saving vanishes, all three partitions are rectangles
without any auxiliary letters. Lower a single share by one. The
strict support inequality and the three balance conditions survive.
-/

namespace Raw

variable (r : Raw)

@[expose] public def cost := 2 * r.1.n + size r.1.k + size r.1.l

@[expose] public def exception : Prop := size r.capped = r.cost

@[expose] public def reduced : Orders := fun i => if i = 0 then r.capped i - 1 else r.capped i

public lemma rectangles (ho : r.ordered) (hf : r.fits) (he : r.early) (hx : r.exception) :
    ∃ d : ℕ, 0 < d ∧ r.1.n = 3 * d ∧ ∀ i,
      r.1.k i = 0 ∧ r.1.l i = 0 ∧ r.capped i = 2 * d ∧ r.u i = d := by
  have hs := r.capped_safe ho hf
  have h₁ := r.capped_total ho hf
  have h₂ := r.capped_large hf he
  unfold exception cost at hx
  have k0 (i : B) : r.1.k i = 0 := by have := le_size r.1.k i; omega
  have l0 (i : B) : r.1.l i = 0 := by have := le_size r.1.l i; omega
  have h₃ : size r.capped = 2 * r.1.n := by omega
  have h₄ (i : B) : 3 * r.capped i ≤ 2 * r.1.n := by
    have h := r.tail_bound ho i
    rw [k0,l0] at h
    have := hs.limit i
    omega
  have h₅ (i : B) : 3 * r.capped i = 2 * r.1.n := by
    rw [size_three] at h₃
    have := h₄ 0
    have := h₄ 1
    have := h₄ 2
    fin_cases i
    · change 3 * r.capped 0 = _
      omega
    · change 3 * r.capped 1 = _
      omega
    · change 3 * r.capped 2 = _
      omega
  have h₆ (i : B) : r.1.n = 3 * r.u i := by
    have hl := r.lower_of_ordered ho
    have hv := r.v_le hl i
    have ht := r.tail_add hl i
    have hr := r.row_sum ho i
    have := hs.limit i
    have := h₅ i
    have := k0 i
    have := l0 i
    omega
  refine ⟨r.u 0,by have := h₆ 0; omega,h₆ 0,?_⟩
  intro i
  have := h₆ 0
  have := h₆ i
  have := h₅ i
  exact ⟨k0 i,l0 i,by omega,by omega⟩

public lemma reduced_properties (ho : r.ordered) (hf : r.fits) (he : r.early)
    (hx : r.exception) :
    r.Safe r.reduced ∧ r.1.n < size r.reduced ∧ size r.reduced + 1 = size r.capped := by
  obtain ⟨d,hd,hn,h⟩ := r.rectangles ho hf he hx
  have heq : size r.reduced = 6*d - 1 := by
    simp only [size_three,reduced,(h _).2.2.1]
    norm_num
    omega
  refine ⟨⟨?_,?_,?_⟩,by omega,?_⟩
  · intro i
    rw [(h i).2.2.2,reduced,(h i).2.2.1]
    split <;> omega
  · intro i
    refine le_trans ?_ ((r.capped_safe ho hf).limit i)
    unfold reduced
    split <;> omega
  · intro i
    rw [reduced,(h i).2.2.1]
    split <;> omega
  · rw [size_three r.capped,(h 0).2.2.1,(h 1).2.2.1,(h 2).2.2.1]
    omega

end Raw

end TruthMines.Results.TripleProductBasic
