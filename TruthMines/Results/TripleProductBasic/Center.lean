/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Axis
public import TruthMines.Results.TripleProductBasic.Statement.Indices

/-!
# Changing just the leading tensor cell

Its multiplicity controls the moving first row. All the other
indices, including the two lower rows in each block, stay fixed.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth (descentExponents)
open scoped Classical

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

public lemma reset_start (d : ℕ) : (r.reset d).start = r.start := by
  rw [start,reset_reset]
  rfl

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

end TruthMines.Results.TripleProductBasic
