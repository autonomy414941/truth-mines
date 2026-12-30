module

public import TruthMines.Results.CyclicTripleBasis.Layout
public import TruthMines.Core.NumberTheory.MixedRadix
public import TruthMines.Results.CyclicTripleBasis.Exponential
public import TruthMines.Results.CyclicTripleBasis.Primes
import Mathlib.Data.ZMod.QuotientRing

/-! # The nonlinear block

Two special labels have opposite contributions in every main digit.
Each ordinary label uses its current digit in the first two rows and
its previous digit in the high row. The three types of prime rows
are high, auxiliary and starter-first, in that order.
-/

@[expose] public section

open TruthMines.Core.NumberTheory.MixedRadix

open Finset

namespace TruthMines.Results.CyclicTripleBasis

abbrev Tag (T : Type) := Bool ⊕ T
abbrev RowIndex (L K : ℕ) := Stage L K ⊕ Stage L K ⊕ Fin (K + 1)

variable {T : Type} {L K C R : ℕ}

structure Encoding (w : T) (L K C R : ℕ) where
  a : Layout w L K
  bound : a.Bounded C
  s : Scale C R
  p : RowIndex L K ↪ ℕ
  prime : ∀ i, s.PrimeRow (p i)
  graph : ∀ t : Stage L K, Graph s.N (p (.inl t))

namespace Encoding

variable {w : T} (E : Encoding w L K C R)

theorem exists_encoding (a : Layout w L K) (h : a.Bounded C) (R : ℕ) :
    Nonempty (Encoding w L K C R) := by
  obtain ⟨s, p, hp⟩ := exists_scale (RowIndex L K) C R (lt_of_lt_of_le (by decide) h.two_le)
  exact ⟨a, h, s, p, hp, fun t =>
    Classical.choice (graph_exists (hp (.inl t)).1 (hp (.inl t)).above)⟩

abbrev high (t : Stage L K) := E.p (.inl t)
abbrev aux (t : Stage L K) := E.p (.inr (.inl t))
abbrev starter (k : Fin (K + 1)) := E.p (.inr (.inr k))
def radix (l : Fin (L + 1)) := E.high (.inl l) - 1
def low : Stage L K → ℕ := Sum.elim E.radix E.starter

def M := ∏ l, E.radix l
def Q := E.M * ∏ j, E.p j

abbrev U := Stage L K → Fin E.s.N
abbrev G := ZMod E.M × ((j : RowIndex L K) → ZMod (E.p j))

lemma radix_pos (l : Fin (L + 1)) : 0 < E.radix l := by
  have := (E.prime (.inl (.inl l))).1.two_le
  unfold radix high
  omega

lemma cyclic (hr : 2 ≤ R) : Nonempty (E.G ≃+ ZMod E.Q) := by
  have hc : Pairwise fun i j => (E.p i).Coprime (E.p j) :=
    fun i j h => (E.prime i).coprime (E.prime j) (E.p.injective.ne h)
  have hn (i : _) : E.M.Coprime (E.p i) :=
    (Nat.Coprime.prod_right (fun l _ =>
      (E.prime i).coprime_pred (E.prime (.inl (.inl l))) hr)).symm
  have hh : E.M.Coprime (∏ i, E.p i) := Nat.Coprime.prod_right (fun i _ => hn i)
  exact ⟨((AddEquiv.refl _).prodCongr (ZMod.prodEquivPi E.p hc).symm.toAddEquiv).trans
    (ZMod.chineseRemainder hh).symm.toAddEquiv⟩

lemma prime_gt (j : RowIndex L K) : C < E.p j :=
  (Nat.self_le_factorial C).trans_lt (E.prime j).2.1

lemma pair_fits (t : Stage L K) (i j : T) (h : i ≠ j) :
    Fit E.s (pairMat (E.a.d t i) (E.a.d t j)) (E.low t) := by
  refine ⟨E.a.two t i j h, E.bound.pair t i j, ?_⟩
  cases t with
  | inl l => exact Or.inr ⟨(E.prime _).pred, ((E.a.main l).two i j h).2⟩
  | inr k => exact Or.inl (E.prime _).row

lemma tri_fits (t : Stage L K) (i j k : T) (h : i ≠ j) (g : i ≠ k) (f : j ≠ k) :
    Fit E.s (triMat (E.a.d t i) (E.a.d t j) (E.a.d t k)) (E.low t) := by
  refine ⟨E.a.three t i j k h g f, E.bound.tri t i j k, ?_⟩
  cases t with
  | inl l => exact Or.inr ⟨(E.prime _).pred, ((E.a.main l).three i j k h g f).2⟩
  | inr k => exact Or.inl (E.prime _).row

def first (t : Stage L K) : Tag T → Fin E.s.N → ℤ
  | .inl true, u => dig u
  | .inl false, u => (Sum.elim (fun _ => -1) (fun _ => 1) t : ℤ) * dig u
  | .inr i, u => (E.a.d t i).m * dig u

def second (t : Stage L K) : Tag T → Fin E.s.N → ℤ
  | .inl _, _ => 0
  | .inr i, u => (E.a.d t i).a * dig u

def delay (t : Stage L K) : Tag T → Fin E.s.N → ℤ
  | .inl _, _ => 0
  | .inr i, u => (E.a.d t i).b * dig u

def instant (t : Stage L K) (i : Tag T) (u : Fin E.s.N) : ZMod (E.high t) :=
  match t, i with
  | .inl l, .inl true => (E.graph (.inl l)).val u
  | .inl l, .inl false => -(E.graph (.inl l)).val u
  | .inr _, .inl true => (dig u : ℤ)
  | .inr _, .inl false => (2 * dig u : ℤ)
  | _, .inr _ => 0

def highRow (t : Stage L K) (i : Tag T) (u : E.U) : ZMod (E.high t) :=
  E.instant t i (u t) + (E.delay (Stage.prev t) i (u (Stage.prev t)) : ℤ)

def rows (i : Tag T) (u : E.U) : (j : RowIndex L K) → ZMod (E.p j)
  | .inl t => E.highRow t i u
  | .inr (.inl t) => (E.second t i (u t) : ℤ)
  | .inr (.inr k) => (E.first (.inr k) i (u (.inr k)) : ℤ)

def points (i : Tag T) (u : E.U) : E.G :=
  (pack E.radix (fun l => E.first (.inl l) i (u (.inl l))), E.rows i u)

end Encoding

end TruthMines.Results.CyclicTripleBasis
