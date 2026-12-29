/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Statement.Spectral
import Mathlib.Tactic.FinCases

/-!
# Exponent tables for the seven Euler factors
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth (descentExponents)
open scoped Classical

/-!
## Signed tables in the expansion of the Euler product

The first 27 letters are the tensor weights, the remaining 18 the
standard and exterior-square weights. The ordering below is imposed
after multiplying by all three Vandermonde determinants.
-/

section

@[expose] public section

abbrev Letter := Cell ⊕ ((B × B) ⊕ (B × B))
abbrev Table := Letter → ℕ
abbrev Weyl := B → Equiv.Perm B
abbrev Raw := Table × Weyl
abbrev Rows := B → B → ℕ

namespace Table

variable (t : Table)

def tri (c : Cell) := t (.inl c)
def single (i a : B) := t (.inr (.inl (i,a)))
def pair (i a : B) := t (.inr (.inr (i,a)))

def n := ∑ c, t.tri c
def k (i : B) := ∑ a, t.single i a
def l (i : B) := ∑ a, t.pair i a

def margin (i a : B) := ∑ c : Cell, if c i = a then t.tri c else 0
def wedge (i a : B) := ∑ b, if b = a then 0 else t.pair i b
def count (i a : B) := t.margin i a + t.single i a + t.wedge i a

lemma sum_margin (i : B) : ∑ a, t.margin i a = t.n := by
  unfold margin n
  rw [Finset.sum_comm]
  simp

lemma wedge_pair (i a : B) : t.wedge i a + t.pair i a = t.l i := by
  conv_lhs =>
    rhs
    rw [← Fintype.sum_ite_eq' a (t.pair i)]
  rw [wedge,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  split <;> simp

lemma sum_wedge (i : B) : ∑ a, t.wedge i a = 2 * t.l i := by
  rw [show (∑ a, t.wedge i a) = t.wedge i 0 + t.wedge i 1 + t.wedge i 2
    from Fin.sum_univ_three _]
  simp [wedge,l,B,Fin.sum_univ_three]
  omega

lemma sum_count (i : B) : ∑ a, t.count i a = t.n + t.k i + 2 * t.l i := by
  simp only [count,Finset.sum_add_distrib,sum_margin,sum_wedge,k]

end Table

def parity (σ : Weyl) : ℂ :=
  ∏ i, ((Equiv.Perm.sign (σ i) : ℤˣ) : ℤ)

namespace Raw

variable (r : Raw)

def wt (i a : B) := r.1.count i a + descentExponents (r.2 i a)
def ordered : Prop := ∀ i, StrictAnti (r.wt i)
def shape (i a : B) := r.wt i a - descentExponents a

lemma wt_sum (i : B) :
    ∑ a, r.wt i a = r.1.n + r.1.k i + 2 * r.1.l i + 3 := by
  unfold wt
  rw [Finset.sum_add_distrib,Table.sum_count,Equiv.sum_comp]
  rfl

lemma ordered_iff : r.ordered ↔ ∀ i, r.wt i 1 < r.wt i 0 ∧ r.wt i 2 < r.wt i 1 := by
  constructor
  · intro h i
    exact ⟨h i (by decide : (0 : B) < 1),h i (by decide : (1 : B) < 2)⟩
  · intro h i
    apply Fin.strictAnti_iff_succ_lt.mpr
    intro j
    fin_cases j
    · exact (h i).1
    · exact (h i).2

lemma shape_spec (h : r.ordered) (i a : B) :
    r.shape i a + descentExponents a = r.wt i a := by
  apply Nat.sub_add_cancel
  obtain ⟨ha,hb⟩ := r.ordered_iff.mp h i
  fin_cases a
  · change 2 ≤ r.wt i 0
    omega
  · change 1 ≤ r.wt i 1
    omega
  · exact Nat.zero_le _

def partition (h : r.ordered) (i : B) : SchurPartition 3 := by
  refine ⟨r.shape i,Fin.antitone_iff_succ_le.mpr ?_⟩
  intro a
  obtain ⟨ha,hb⟩ := r.ordered_iff.mp h i
  fin_cases a
  · change r.wt i 1 - 1 ≤ r.wt i 0 - 2
    omega
  · change r.wt i 2 - 0 ≤ r.wt i 1 - 1
    omega

lemma partition_size (h : r.ordered) (i : B) :
    ∑ a, (r.partition h i).val a = r.1.n + r.1.k i + 2 * r.1.l i := by
  apply Nat.add_right_cancel (m := 3)
  rw [← wt_sum]
  change (∑ a, r.shape i a) + 3 = _
  have he : (∑ a : B, descentExponents a) = 3 := by decide
  conv_lhs => rhs; rw [← he]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => r.shape_spec h i a

end Raw

end

end

/-!
## The three simultaneous Weyl actions

Relabel the variables, table entries and staircase shifts at the
same time. The Euler arguments and all seven multiplicities stay
fixed. Only the sign of the permutation is introduced.
-/

section

public lemma parity_mul (σ τ : Weyl) : parity (σ * τ) = parity σ * parity τ := by
  simp only [parity,Pi.mul_apply,map_mul,Units.val_mul,Int.cast_mul,Finset.prod_mul_distrib]

public lemma norm_parity (σ : Weyl) : ‖parity σ‖ = 1 := by
  rw [parity,norm_prod]
  apply Finset.prod_eq_one
  intro i _
  rcases Int.units_eq_one_or (Equiv.Perm.sign (σ i)) with h|h <;> simp [h]

public lemma parity_sq (σ : Weyl) : parity σ * parity σ = 1 := by
  rw [parity,← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  rcases Int.units_eq_one_or (Equiv.Perm.sign (σ i)) with h|h <;> simp [h]

namespace Table

variable (τ : Weyl)

@[expose] public def onCell : Equiv.Perm Cell := Equiv.piCongrRight τ

private def onPair : Equiv.Perm (B × B) where
  toFun p := (p.1,τ p.1 p.2)
  invFun p := (p.1,(τ p.1).symm p.2)
  left_inv p := by simp
  right_inv p := by simp

private def onLetter : Equiv.Perm Letter :=
  (onCell τ).sumCongr ((onPair τ).sumCongr (onPair τ))

public def reindex : Equiv.Perm Table :=
  (onLetter τ).symm.arrowCongr (Equiv.refl ℕ)

variable (t : Table)

public lemma reindex_tri (c : Cell) : (reindex τ t).tri c = t.tri (onCell τ c) := by rfl

public lemma reindex_single (i a : B) : (reindex τ t).single i a = t.single i (τ i a) := by rfl

public lemma reindex_pair (i a : B) : (reindex τ t).pair i a = t.pair i (τ i a) := by rfl

public lemma reindex_n : (reindex τ t).n = t.n :=
  Equiv.sum_comp (onCell τ) t.tri

public lemma reindex_k (i : B) : (reindex τ t).k i = t.k i :=
  Equiv.sum_comp (τ i) (t.single i)

public lemma reindex_l (i : B) : (reindex τ t).l i = t.l i :=
  Equiv.sum_comp (τ i) (t.pair i)

public lemma reindex_margin (i a : B) : (reindex τ t).margin i a = t.margin i (τ i a) := by
  unfold margin
  conv_rhs =>
    rw [← Equiv.sum_comp (onCell τ) (fun c : Cell => if c i = τ i a then t.tri c else 0)]
  simp only [reindex_tri,show ∀ c, onCell τ c i = τ i (c i) from fun _ => rfl,Equiv.apply_eq_iff_eq]

public lemma reindex_wedge (i a : B) : (reindex τ t).wedge i a = t.wedge i (τ i a) := by
  have h := (reindex τ t).wedge_pair i a
  rw [reindex_l,reindex_pair] at h
  exact Nat.add_right_cancel (h.trans (t.wedge_pair i (τ i a)).symm)

public lemma reindex_count (i a : B) : (reindex τ t).count i a = t.count i (τ i a) := by
  rw [count,reindex_margin,reindex_single,reindex_wedge]
  rfl

end Table

namespace Raw

@[expose] public def permute (τ : Weyl) : Equiv.Perm Raw :=
  (Table.reindex τ).prodCongr (Equiv.mulRight τ)

public lemma permute_wt (τ : Weyl) (r : Raw) (i a : B) :
    (permute τ r).wt i a = r.wt i (τ i a) := by
  change (Table.reindex τ r.1).count i a + descentExponents ((r.2 * τ) i a) = _
  rw [Table.reindex_count]
  rfl

end Raw

end

/-!
## The two lower rows and the off-axis counts

At least one exponent of each exterior letter lies off the first
coordinate. The two lower rows therefore contain the exterior degree
and all off-axis tensor letters.
-/

section

open Finset

namespace Table

variable (t : Table)

@[expose] public def off (i : B) := t.margin i 1 + t.margin i 2

public lemma wedge_off (i : B) : t.wedge i 1 + t.wedge i 2 = t.l i + t.pair i 0 := by
  have h := t.sum_wedge i
  rw [Fin.sum_univ_three] at h
  have h0 := t.wedge_pair i 0
  omega

public lemma single_le (i a : B) : t.single i a ≤ t.k i :=
  single_le_sum (f := t.single i) (fun _ _ => Nat.zero_le _) (mem_univ a)

public lemma wedge_le (i a : B) : t.wedge i a ≤ t.l i :=
  (Nat.le_add_right _ _).trans_eq (t.wedge_pair i a)

public lemma off_sum (i : B) :
    t.off i = ∑ c : Cell, if c i = 0 then 0 else t.tri c := by
  unfold off margin
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro c _
  have h : c i = 0 ∨ c i = 1 ∨ c i = 2 := by
    generalize c i = a
    fin_cases a <;> decide
  rcases h with e|e|e <;> simp [e]

end Table

namespace Raw

variable (r : Raw)

@[expose] public def lower : Prop := ∀ i, r.wt i 2 < r.wt i 1
@[expose] public def u (i : B) := r.wt i 1 - 1
@[expose] public def v (i : B) := r.wt i 2
@[expose] public def tail (i : B) := r.u i + r.v i - r.1.l i
@[expose] public def total := ∑ i, r.tail i
@[expose] public def other (i : B) := ∑ j ∈ univ.erase i, r.tail j
@[expose] public def room (i : B) := r.1.l i + r.1.k i + r.other i
@[expose] public def fits : Prop := ∀ i, r.u i ≤ r.room i

public lemma lower_of_ordered (h : r.ordered) : r.lower := fun i => (r.ordered_iff.mp h i).2

public lemma shift_sum (i : B) :
    descentExponents (r.2 i 0) + descentExponents (r.2 i 1) + descentExponents (r.2 i 2) = 3 := by
  rw [← Fin.sum_univ_three (fun a => descentExponents (r.2 i a)),Equiv.sum_comp]
  rfl

public lemma lower_bound (h : r.lower) (i : B) :
    r.1.l i + r.1.off i ≤ r.u i + r.v i := by
  have hw := r.1.wedge_off i
  have hs := r.shift_sum i
  have hx : descentExponents (r.2 i 0) ≤ 2 := Nat.sub_le _ _
  have hh := h i
  unfold u v Table.off wt Table.count at *
  omega

public lemma tail_add (h : r.lower) (i : B) : r.tail i + r.1.l i = r.u i + r.v i :=
  Nat.sub_add_cancel ((Nat.le_add_right _ _).trans (r.lower_bound h i))

public lemma off_le (h : r.lower) (i : B) : r.1.off i ≤ r.tail i := by
  have h₁ := r.lower_bound h i
  have h₂ := r.tail_add h i
  omega

public lemma v_le (h : r.lower) (i : B) : r.v i ≤ r.u i :=
  Nat.le_sub_one_of_lt (h i)

public lemma first_row (h : r.lower) (i : B) :
    r.wt i 0 + r.u i + r.v i = r.1.n + r.1.k i + 2 * r.1.l i + 2 := by
  have hu := h i
  have he := r.wt_sum i
  rw [Fin.sum_univ_three] at he
  unfold u v
  omega

end Raw

end

/-!
## Getting room to interchange two staircase exponents

Along a chosen axis at most the two other tail counts can come from
non-axial tensor letters. The omitted count where all three indices
are first gives the starting position of a ray.
-/

section

open Finset

@[expose] public def axis (i a : B) : Cell := fun j => if j = i then a else 0

public lemma axis_self (i a : B) : axis i a i = a := by simp [axis]

public lemma axis_injective (i : B) : Function.Injective (axis i) := by
  intro a b h
  simpa only [axis_self] using congrFun h i

namespace Table

variable (t : Table)

private lemma cover (s : Finset B) (d : Cell) (f : Cell → ℕ)
    (hf : ∀ c, f c ≤ t.tri c)
    (hs : ∀ c, f c ≠ 0 → (∀ j ∈ s, c j = 0) → c = d) :
    ∑ c, f c ≤ t.tri d + ∑ i ∈ s, t.off i := by
  simp_rw [off_sum]
  conv_rhs =>
    rhs
    rw [sum_comm]
  conv_rhs =>
    lhs
    rw [← Fintype.sum_ite_eq' d t.tri]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro c _
  by_cases hc : f c = 0
  · rw [hc]
    exact Nat.zero_le _
  by_cases he : c = d
  · rw [ite_eq_left he]
    exact (hf c).trans (Nat.le_add_right _ _)
  have hn := mt (hs c hc) he
  push Not at hn
  obtain ⟨i,hi,hne⟩ := hn
  apply (hf c).trans
  apply Nat.le_add_left_of_le
  simpa only [ite_eq_right hne] using single_le_sum
    (f := fun j => if c j = 0 then 0 else t.tri c) (fun _ _ => Nat.zero_le _) hi

public lemma outside_origin : t.n ≤ t.tri 0 + ∑ i, t.off i := by
  apply t.cover univ 0 t.tri (fun _ => le_rfl)
  exact fun c _ h => funext fun j => h j (mem_univ _)

public lemma outside_axis (i a : B) :
    t.margin i a ≤ t.tri (axis i a) + ∑ j ∈ univ.erase i, t.off j := by
  unfold margin
  apply t.cover
  · intro c
    split <;> omega
  intro c hc h
  funext j
  by_cases hj : j = i
  · subst j
    rw [axis_self]
    split at hc
    · assumption
    · contradiction
  · simp [axis,hj,h j (mem_erase.mpr ⟨hj,mem_univ _⟩)]

end Table

namespace Raw

variable (r : Raw)

public lemma outside_le (h : r.lower) : r.1.n ≤ r.1.tri 0 + r.total := by
  exact r.1.outside_origin.trans (Nat.add_le_add_left (sum_le_sum fun i _ => r.off_le h i) _)

public lemma room_bound (h : r.lower) (i a : B) :
    r.1.count i a ≤ r.1.tri (axis i a) + r.room i := by
  have ha := (r.1.outside_axis i a).trans
    (Nat.add_le_add_left (sum_le_sum fun j _ => r.off_le h j) _)
  have hs := r.1.single_le i a
  have hw := r.1.wedge_le i a
  unfold Table.count room other
  omega

public lemma free_shift (h : r.ordered) (i : B) (hi : r.room i < r.u i)
    (a : B) (ha : a ≤ 1) :
    2 ≤ r.1.tri (axis i a) + descentExponents (r.2 i a) := by
  have hh : r.wt i 1 ≤ r.wt i a := (h i).antitone ha
  have hb := r.room_bound (r.lower_of_ordered h) i a
  unfold u at hi
  unfold wt at hh hi
  omega

end Raw

end

end TruthMines.Results.TripleProductBasic
