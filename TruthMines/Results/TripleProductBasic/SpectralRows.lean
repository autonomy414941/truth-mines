/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Observations
public import TruthMines.Results.TripleProductBasic.RadialBound
public import TruthMines.Results.TripleProductBasic.Alternation

/-!
# Recovery of all independent exponents from one degree and three partitions
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open scoped ENNReal
open Geometry

namespace Fourier

namespace Canonical

open Whittaker.Spherical

@[expose] public def rows (s : Label) (n : ℤ) : Rows := fun i =>
  ![(n + s.k i - s.u i - s.tail i).toNat,s.u i,s.tail i]

@[expose] public def tag (t : Base × ℤ) : Label × ℤ :=
  (label t.1,frequency t.1 t.2)

@[expose] public def active (t : Base × ℤ) : Prop := t.1.integral ∧ t.1.dominant t.2

@[expose] public def charge (s : Label) (n : ℤ) : ℤ := 2 * n + ∑ i, s.k i

public lemma charge_eq (x : Base) (p : ℤ) :
    charge (label x) (frequency x p) = degreeAt x p := by
  rw [charge,sum_singleton,frequency,degreeAt,Base.mass_eq]
  omega

public lemma charge_order (x : Base) (n : ℤ) :
    degreeAt x (orderAt x n) = charge (label x) n := by
  rw [← charge_eq,frequency,orderAt,sub_add_cancel]

variable {x : Base} {p : ℤ} {s s' : Label} {n n' : ℤ}

public lemma rows_highest (hi : x.integral) (p : ℤ) :
    rows (label x) (frequency x p) = x.highest p := by
  funext i
  have := hi i
  simp only [rows,label,Base.highest,frequency]
  congr 2
  omega

public lemma rows_sorted (hi : x.integral) (hd : x.dominant p) :
    ∀ i, Antitone (rows (label x) (frequency x p) i) := by
  rw [rows_highest hi]
  exact fun i => (Base.partition hi hd i).property

public lemma row_sum (hn : lower s ≤ n) (i : B) :
    (size (rows s n i) : ℤ) = n + s.k i := by
  have ht : 2 * (s.u i : ℤ) + s.tail i - s.k i ≤ n :=
    (le_sup' (fun j => 2 * (s.u j : ℤ) + s.tail j - s.k j) (mem_univ i)).trans hn
  rw [size,Fin.sum_univ_three]
  change (((n + s.k i - s.u i - s.tail i).toNat + s.u i + s.tail i : ℕ) : ℤ) = _
  omega

public lemma recover_frequency (hn : lower s ≤ n) :
    (∑ i, (size (rows s n i) : ℤ)) - charge s n = n := by
  simp only [row_sum hn,Fin.sum_univ_three,charge]
  ring

public lemma recover (hn : lower s ≤ n) (hn' : lower s' ≤ n')
    (hd : charge s n = charge s' n') (hr : rows s n = rows s' n') :
    s = s' ∧ n = n' := by
  have h := recover_frequency hn
  rw [hd,hr,recover_frequency hn'] at h
  subst n'
  have hu : s.u = s'.u := funext fun i => congrFun (congrFun hr i) 1
  have ht : s.tail = s'.tail := funext fun i => congrFun (congrFun hr i) 2
  have hk : s.k = s'.k := by
    funext i
    have he := row_sum hn i
    rw [hr,row_sum hn'] at he
    exact add_left_cancel he.symm
  cases s
  cases s'
  exact ⟨by congr,rfl⟩

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
