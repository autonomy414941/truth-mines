module

public import TruthMines.Results.FixedOrderBases.Array
public import TruthMines.Results.CyclicTripleBasis.Exponential
public import TruthMines.Results.CyclicTripleBasis.Primes
import Mathlib.Data.ZMod.QuotientRing
public import TruthMines.Core.NumberTheory.MixedRadix

/-! # The mixed-radix block and its prime rows -/

@[expose] public section

open TruthMines.Core.NumberTheory.MixedRadix

open Finset TruthMines.Results.CyclicTripleBasis

namespace TruthMines.Results.FixedOrderBases

abbrev PrimeIndex (J : Type) (L K : ℕ) :=
  Stage L K ⊕ (Stage L K × J) ⊕ Fin (K+1)

variable {T J : Type} [Fintype J] [DecidableEq J] {L K C R : ℕ}

structure Codec (w : J ↪ T) (L K C R : ℕ) where
  a : Schedule w L K
  bound : a.Bounded C
  s : Scale C R
  p : PrimeIndex J L K ↪ ℕ
  prime : ∀ i, s.PrimeRow (p i)
  graph : ∀ t : Stage L K, Graph s.N (p (.inl t))

namespace Codec

variable {w : J ↪ T} (E : Codec w L K C R)

theorem exists_codec (a : Schedule w L K) (h : a.Bounded C) (R : ℕ) :
    Nonempty (Codec w L K C R) := by
  obtain ⟨s, p, hp⟩ := exists_scale (PrimeIndex J L K) C R (lt_of_lt_of_le (by decide) h.base)
  exact ⟨a, h, s, p, hp, fun t =>
    Classical.choice (graph_exists (hp (.inl t)).1 (hp (.inl t)).above)⟩

abbrev high (t : Stage L K) := E.p (.inl t)
abbrev mid (t : Stage L K) (i : J) := E.p (.inr (.inl (t, i)))
abbrev starter (k : Fin (K + 1)) := E.p (.inr (.inr k))
def radix (l : Fin (L + 1)) := E.high (.inl l) - 1
def low : Stage L K → ℕ := Sum.elim E.radix E.starter

def M := ∏ l, E.radix l
def Q := E.M * ∏ j, E.p j

abbrev U := Stage L K → Fin E.s.N
abbrev G := ZMod E.M × ((j : PrimeIndex J L K) → ZMod (E.p j))
abbrev Data := (Stage L K → ℤ) × (Stage L K → J → ℤ) ×
  ((t : Stage L K) → ZMod (E.high t))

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

def rows (x : E.Data) : (i : PrimeIndex J L K) → ZMod (E.p i)
  | .inl t => x.2.2 t
  | .inr (.inl (t, j)) => (x.2.1 t j : ℤ)
  | .inr (.inr k) => (x.1 (.inr k) : ℤ)

/-- Combine the exponent digits and reduce all other rows. -/
def render : E.Data →+ E.G where
  toFun x := (pack E.radix (fun l => x.1 (.inl l)), E.rows x)
  map_zero' := by
    refine Prod.ext (map_zero (pack E.radix)) ?_
    ext (t | ⟨t, j⟩ | k) <;> simp [rows]
  map_add' x y := by
    refine Prod.ext (map_add (pack E.radix)
      (fun l => x.1 (.inl l)) (fun l => y.1 (.inl l))) ?_
    ext (t | ⟨t, j⟩ | k) <;> simp [rows]

lemma read_low {z : E.Data} (hz : E.render z = 0) (t : Stage L K)
    (he : Stage.Earlier (fun i => z.1 i = 0) t) : (E.low t : ℤ) ∣ z.1 t := by
  cases t with
  | inl l =>
    exact read_pack E.radix E.radix_pos (fun j => z.1 (.inl j))
      (congrArg Prod.fst hz) l he
  | inr k =>
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      (congrFun (congrArg Prod.snd hz) (.inr (.inr k)))

lemma read_mid {z : E.Data} (hz : E.render z = 0) (t : Stage L K) (j : J) :
    (E.mid t j : ℤ) ∣ z.2.1 t j :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    (congrFun (congrArg Prod.snd hz) (.inr (.inl (t, j))))

lemma read_high {z : E.Data} (hz : E.render z = 0) (t : Stage L K) : z.2.2 t = 0 :=
  congrFun (congrArg Prod.snd hz) (.inl t)

end Codec

end TruthMines.Results.FixedOrderBases
