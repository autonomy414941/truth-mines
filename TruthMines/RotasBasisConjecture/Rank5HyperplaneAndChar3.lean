import Mathlib.Data.ZMod.Basic
import TruthMines.RotasBasisConjecture.HyperplaneCoatomZappa

/-!
# Rank-5 Hyperplane-Coatom Non-Vanishing (`ZAT(5) = -576`) and Unconstrained-5th-Basis Theorem

Building on `HyperplaneCoatomZappa.lean`, this module establishes the pure-kernel evaluation
`ZAT(5) = zatConst 4 = -576 = -2^6 * 3^2 ≠ 0` (`zat5_eq_neg_576`) over the `1,344`
constant-diagonal `5 × 5` Latin squares (`384` positive, `960` negative) using Radix-24
lists (`length ≤ 24 < 32`), and deduces Linear Rota's Basis Conjecture in dimension `5` over
every field `F` with `ringChar F ≠ 2` and `ringChar F ≠ 3` whenever `4` bases share a
`4`-dimensional hyperplane intersection and the `5`-th basis is completely arbitrary
(`rank5_hyperplane_coatom_unconstrained_5th_basis`).
-/

set_option autoImplicit false

namespace TruthMines.RotasBasisConjecture

/-- Index pair `(a, b) : Fin 5 × Fin 24` parameterizing all `120` permutations of `Fin 5` with
maximum list depth `24 < 32`. -/
abbrev Pair5 := Fin 5 × Fin 24

lemma forall_pair5 {P : Pair5 → Prop} [DecidablePred P]
    (h0 : ∀ b : Fin 24, P (0, b)) (h1 : ∀ b : Fin 24, P (1, b))
    (h2 : ∀ b : Fin 24, P (2, b)) (h3 : ∀ b : Fin 24, P (3, b))
    (h4 : ∀ b : Fin 24, P (4, b)) : ∀ p : Pair5, P p := by
  intro ⟨a, b⟩
  match a with
  | ⟨0, _⟩ => exact h0 b | ⟨1, _⟩ => exact h1 b | ⟨2, _⟩ => exact h2 b
  | ⟨3, _⟩ => exact h3 b | ⟨4, _⟩ => exact h4 b

/-- Explicit transposition-chain Lehmer parameterization `Pair5 → Equiv.Perm (Fin 5)`. -/
def perm5OfPair (p : Pair5) : Equiv.Perm (Fin 5) :=
  let i0 : Fin 5 := p.1
  let i1 : Fin 5 := ⟨1 + p.2.1 / 6, by omega⟩
  let i2 : Fin 5 := ⟨2 + (p.2.1 / 2) % 3, by omega⟩
  let i3 : Fin 5 := ⟨3 + p.2.1 % 2, by omega⟩
  Equiv.swap 0 i0 * (Equiv.swap 1 i1 * (Equiv.swap 2 i2 * Equiv.swap 3 i3))

/-- `O(1)` inverse Lehmer code `Equiv.Perm (Fin 5) → Pair5`. -/
def pairOfPerm5 (σ : Equiv.Perm (Fin 5)) : Pair5 :=
  let i0 := σ 0
  let σ1 := Equiv.swap 0 (σ 0) * σ
  let i1 := (σ1 1).1 - 1
  let σ2 := Equiv.swap 1 (σ1 1) * σ1
  let i2 := (σ2 2).1 - 2
  let σ3 := Equiv.swap 2 (σ2 2) * σ2
  let i3 := (σ3 3).1 - 3
  let sub := (i1 * 3 + i2) * 2 + i3
  (i0, if h : sub < 24 then ⟨sub, h⟩ else 0)

lemma pairOfPerm5_perm5OfPair : ∀ p : Pair5, pairOfPerm5 (perm5OfPair p) = p :=
  forall_pair5 (by decide) (by decide) (by decide) (by decide) (by decide)

lemma perm5OfPair_bijective : Function.Bijective perm5OfPair := by
  have hinj : Function.Injective perm5OfPair := fun p q h => by
    rw [← pairOfPerm5_perm5OfPair p, ← pairOfPerm5_perm5OfPair q, h]
  refine (Fintype.bijective_iff_injective_and_card perm5OfPair).mpr ⟨hinj, ?_⟩
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_perm, Fintype.card_fin]
  decide

lemma perm5OfPair_pairOfPerm5 (σ : Equiv.Perm (Fin 5)) :
    perm5OfPair (pairOfPerm5 σ) = σ := by
  obtain ⟨p, rfl⟩ := perm5OfPair_bijective.2 σ
  rw [pairOfPerm5_perm5OfPair]

/-- Computable equivalence `Pair5 ≃ Equiv.Perm (Fin 5)`. -/
def perm5PairEquiv : Pair5 ≃ Equiv.Perm (Fin 5) where
  toFun := perm5OfPair
  invFun := pairOfPerm5
  left_inv := pairOfPerm5_perm5OfPair
  right_inv := perm5OfPair_pairOfPerm5

abbrev RawPerm5 := Nat × Nat × Nat × Nat × Nat × Int

def rawPerm5Table : List (List RawPerm5) :=
[
  [(0, 1, 2, 3, 4, 1), (0, 1, 2, 4, 3, -1), (0, 1, 3, 2, 4, -1), (0, 1, 3, 4, 2, 1), (0, 1, 4, 3, 2, -1), (0, 1, 4, 2, 3, 1), (0, 2, 1, 3, 4, -1), (0, 2, 1, 4, 3, 1), (0, 2, 3, 1, 4, 1), (0, 2, 3, 4, 1, -1), (0, 2, 4, 3, 1, 1), (0, 2, 4, 1, 3, -1), (0, 3, 2, 1, 4, -1), (0, 3, 2, 4, 1, 1), (0, 3, 1, 2, 4, 1), (0, 3, 1, 4, 2, -1), (0, 3, 4, 1, 2, 1), (0, 3, 4, 2, 1, -1), (0, 4, 2, 3, 1, -1), (0, 4, 2, 1, 3, 1), (0, 4, 3, 2, 1, 1), (0, 4, 3, 1, 2, -1), (0, 4, 1, 3, 2, 1), (0, 4, 1, 2, 3, -1)],
  [(1, 0, 2, 3, 4, -1), (1, 0, 2, 4, 3, 1), (1, 0, 3, 2, 4, 1), (1, 0, 3, 4, 2, -1), (1, 0, 4, 3, 2, 1), (1, 0, 4, 2, 3, -1), (1, 2, 0, 3, 4, 1), (1, 2, 0, 4, 3, -1), (1, 2, 3, 0, 4, -1), (1, 2, 3, 4, 0, 1), (1, 2, 4, 3, 0, -1), (1, 2, 4, 0, 3, 1), (1, 3, 2, 0, 4, 1), (1, 3, 2, 4, 0, -1), (1, 3, 0, 2, 4, -1), (1, 3, 0, 4, 2, 1), (1, 3, 4, 0, 2, -1), (1, 3, 4, 2, 0, 1), (1, 4, 2, 3, 0, 1), (1, 4, 2, 0, 3, -1), (1, 4, 3, 2, 0, -1), (1, 4, 3, 0, 2, 1), (1, 4, 0, 3, 2, -1), (1, 4, 0, 2, 3, 1)],
  [(2, 1, 0, 3, 4, -1), (2, 1, 0, 4, 3, 1), (2, 1, 3, 0, 4, 1), (2, 1, 3, 4, 0, -1), (2, 1, 4, 3, 0, 1), (2, 1, 4, 0, 3, -1), (2, 0, 1, 3, 4, 1), (2, 0, 1, 4, 3, -1), (2, 0, 3, 1, 4, -1), (2, 0, 3, 4, 1, 1), (2, 0, 4, 3, 1, -1), (2, 0, 4, 1, 3, 1), (2, 3, 0, 1, 4, 1), (2, 3, 0, 4, 1, -1), (2, 3, 1, 0, 4, -1), (2, 3, 1, 4, 0, 1), (2, 3, 4, 1, 0, -1), (2, 3, 4, 0, 1, 1), (2, 4, 0, 3, 1, 1), (2, 4, 0, 1, 3, -1), (2, 4, 3, 0, 1, -1), (2, 4, 3, 1, 0, 1), (2, 4, 1, 3, 0, -1), (2, 4, 1, 0, 3, 1)],
  [(3, 1, 2, 0, 4, -1), (3, 1, 2, 4, 0, 1), (3, 1, 0, 2, 4, 1), (3, 1, 0, 4, 2, -1), (3, 1, 4, 0, 2, 1), (3, 1, 4, 2, 0, -1), (3, 2, 1, 0, 4, 1), (3, 2, 1, 4, 0, -1), (3, 2, 0, 1, 4, -1), (3, 2, 0, 4, 1, 1), (3, 2, 4, 0, 1, -1), (3, 2, 4, 1, 0, 1), (3, 0, 2, 1, 4, 1), (3, 0, 2, 4, 1, -1), (3, 0, 1, 2, 4, -1), (3, 0, 1, 4, 2, 1), (3, 0, 4, 1, 2, -1), (3, 0, 4, 2, 1, 1), (3, 4, 2, 0, 1, 1), (3, 4, 2, 1, 0, -1), (3, 4, 0, 2, 1, -1), (3, 4, 0, 1, 2, 1), (3, 4, 1, 0, 2, -1), (3, 4, 1, 2, 0, 1)],
  [(4, 1, 2, 3, 0, -1), (4, 1, 2, 0, 3, 1), (4, 1, 3, 2, 0, 1), (4, 1, 3, 0, 2, -1), (4, 1, 0, 3, 2, 1), (4, 1, 0, 2, 3, -1), (4, 2, 1, 3, 0, 1), (4, 2, 1, 0, 3, -1), (4, 2, 3, 1, 0, -1), (4, 2, 3, 0, 1, 1), (4, 2, 0, 3, 1, -1), (4, 2, 0, 1, 3, 1), (4, 3, 2, 1, 0, 1), (4, 3, 2, 0, 1, -1), (4, 3, 1, 2, 0, -1), (4, 3, 1, 0, 2, 1), (4, 3, 0, 1, 2, -1), (4, 3, 0, 2, 1, 1), (4, 0, 2, 3, 1, 1), (4, 0, 2, 1, 3, -1), (4, 0, 3, 2, 1, -1), (4, 0, 3, 1, 2, 1), (4, 0, 1, 3, 2, -1), (4, 0, 1, 2, 3, 1)]
]

def rawPerm5 (a b : Nat) : RawPerm5 :=
  match rawPerm5Table[a]? with
  | some row =>
    match row[b]? with
    | some entry => entry
    | none => (0, 1, 2, 3, 4, 1)
  | none => (0, 1, 2, 3, 4, 1)

lemma rawPerm5_spec :
    ∀ p : Pair5,
      rawPerm5 p.1.1 p.2.1 =
        ((perm5OfPair p 0).1, (perm5OfPair p 1).1, (perm5OfPair p 2).1,
         (perm5OfPair p 3).1, (perm5OfPair p 4).1, (Equiv.Perm.sign (perm5OfPair p) : ℤ)) :=
  forall_pair5 (by decide) (by decide) (by decide) (by decide) (by decide)

def rawDisjoint (u w : RawPerm5) : Bool :=
  (u.1 != w.1) && (u.2.1 != w.2.1) && (u.2.2.1 != w.2.2.1) &&
  (u.2.2.2.1 != w.2.2.2.1) && (u.2.2.2.2.1 != w.2.2.2.2.1)

lemma rawDisjoint_iff (p q : Pair5) :
    rawDisjoint (rawPerm5 p.1.1 p.2.1) (rawPerm5 q.1.1 q.2.1) = true ↔
      ∀ c : Fin 5, perm5OfPair p c ≠ perm5OfPair q c := by
  rw [rawPerm5_spec p, rawPerm5_spec q]
  unfold rawDisjoint
  simp only [Bool.and_eq_true, bne_iff_ne]
  constructor
  · rintro ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ c hc
    have hval := congrArg Fin.val hc
    match c with
    | ⟨0, _⟩ => exact h0 hval | ⟨1, _⟩ => exact h1 hval | ⟨2, _⟩ => exact h2 hval
    | ⟨3, _⟩ => exact h3 hval | ⟨4, _⟩ => exact h4 hval
  · intro h
    exact ⟨⟨⟨⟨fun hv => h 0 (Fin.ext hv), fun hv => h 1 (Fin.ext hv)⟩,
              fun hv => h 2 (Fin.ext hv)⟩, fun hv => h 3 (Fin.ext hv)⟩,
            fun hv => h 4 (Fin.ext hv)⟩

def invSign5 (v0 v1 v2 v3 v4 : Nat) : Int :=
  let inv :=
    (if v0 > v1 then 1 else 0) + (if v0 > v2 then 1 else 0) +
    (if v0 > v3 then 1 else 0) + (if v0 > v4 then 1 else 0) +
    (if v1 > v2 then 1 else 0) + (if v1 > v3 then 1 else 0) + (if v1 > v4 then 1 else 0) +
    (if v2 > v3 then 1 else 0) + (if v2 > v4 then 1 else 0) +
    (if v3 > v4 then 1 else 0)
  if inv % 2 = 0 then 1 else -1

lemma invSign5_eq_perm_sign :
    ∀ p : Pair5,
      invSign5 (perm5OfPair p 0).1 (perm5OfPair p 1).1 (perm5OfPair p 2).1
        (perm5OfPair p 3).1 (perm5OfPair p 4).1 =
      (Equiv.Perm.sign (perm5OfPair p) : ℤ) :=
  forall_pair5 (by decide) (by decide) (by decide) (by decide) (by decide)

def rawZat5Term (u0 u1 u2 u3 u4 : RawPerm5) : Int :=
  let rowS := u0.2.2.2.2.2 * u1.2.2.2.2.2 * u2.2.2.2.2.2 * u3.2.2.2.2.2 * u4.2.2.2.2.2
  let c0 := invSign5 u0.1 u1.1 u2.1 u3.1 u4.1
  let c1 := invSign5 u0.2.1 u1.2.1 u2.2.1 u3.2.1 u4.2.1
  let c2 := invSign5 u0.2.2.1 u1.2.2.1 u2.2.2.1 u3.2.2.1 u4.2.2.1
  let c3 := invSign5 u0.2.2.2.1 u1.2.2.2.1 u2.2.2.2.1 u3.2.2.2.1 u4.2.2.2.1
  let c4 := invSign5 u0.2.2.2.2.1 u1.2.2.2.2.1 u2.2.2.2.2.1 u3.2.2.2.2.1 u4.2.2.2.2.1
  rowS * (c0 * c1 * c2 * c3 * c4)

def pin4RawPairs : List (List (Nat × Nat)) :=
[
  [(4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (4, 11), (4, 12), (4, 13), (4, 14), (4, 15), (4, 16), (4, 17), (4, 18), (4, 19), (4, 20), (4, 21), (4, 22), (4, 23)],
  [(0, 18), (0, 19), (0, 20), (0, 21), (0, 22), (0, 23), (1, 18), (1, 19), (1, 20), (1, 21), (1, 22), (1, 23), (2, 18), (2, 19), (2, 20), (2, 21), (2, 22), (2, 23), (3, 18), (3, 19), (3, 20), (3, 21), (3, 22), (3, 23)],
  [(0, 4), (0, 5), (0, 10), (0, 11), (0, 16), (0, 17), (1, 4), (1, 5), (1, 10), (1, 11), (1, 16), (1, 17), (2, 4), (2, 5), (2, 10), (2, 11), (2, 16), (2, 17), (3, 4), (3, 5), (3, 10), (3, 11), (3, 16), (3, 17)],
  [(0, 1), (0, 3), (0, 7), (0, 9), (0, 13), (0, 15), (1, 1), (1, 3), (1, 7), (1, 9), (1, 13), (1, 15), (2, 1), (2, 3), (2, 7), (2, 9), (2, 13), (2, 15), (3, 1), (3, 3), (3, 7), (3, 9), (3, 13), (3, 15)],
  [(0, 0), (0, 2), (0, 6), (0, 8), (0, 12), (0, 14), (1, 0), (1, 2), (1, 6), (1, 8), (1, 12), (1, 14), (2, 0), (2, 2), (2, 6), (2, 8), (2, 12), (2, 14), (3, 0), (3, 2), (3, 6), (3, 8), (3, 12), (3, 14)]
]

def getPin4List (r : Nat) : List (Nat × Nat) :=
  match pin4RawPairs[r]? with
  | some l => l
  | none => []

def mapSum {α : Type*} (f : α → ℤ) : List α → ℤ
  | [] => 0
  | x :: xs => f x + mapSum f xs

lemma mapSum_eq_sum {α : Type*} (f : α → ℤ) (l : List α) :
    mapSum f l = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a tl ih => simp [mapSum, ih]

lemma mapSum_map {α β : Type*} (g : α → β) (f : β → ℤ) (l : List α) :
    mapSum f (l.map g) = (l.map (fun x => f (g x))).sum := by
  rw [mapSum_eq_sum, List.map_map]; rfl

def fastZat5Go (u0 : RawPerm5) (U1 U2 U3 U4 : List RawPerm5) : ℤ :=
  mapSum (fun u1 =>
    if rawDisjoint u0 u1 then
      mapSum (fun u2 =>
        if rawDisjoint u0 u2 && rawDisjoint u1 u2 then
          mapSum (fun u3 =>
            if rawDisjoint u0 u3 && rawDisjoint u1 u3 && rawDisjoint u2 u3 then
              mapSum (fun u4 =>
                if rawDisjoint u0 u4 && rawDisjoint u1 u4 &&
                   rawDisjoint u2 u4 && rawDisjoint u3 u4 then
                  rawZat5Term u0 u1 u2 u3 u4
                else 0) U4
            else 0) U3
        else 0) U2
    else 0) U1

def toRawList (r : Nat) : List RawPerm5 :=
  (getPin4List r).map (fun p => rawPerm5 p.1 p.2)

def fastZat5ForP0 (p0 : Nat × Nat) : ℤ :=
  fastZat5Go (rawPerm5 p0.1 p0.2) (toRawList 1) (toRawList 2) (toRawList 3) (toRawList 4)

lemma fastZat5ForP0_eq_neg_24 (b : Nat) (hb : b < 24) : fastZat5ForP0 (4, b) = -24 := by
  match b with
  | 0 => decide | 1 => decide | 2 => decide | 3 => decide | 4 => decide | 5 => decide
  | 6 => decide | 7 => decide | 8 => decide | 9 => decide | 10 => decide | 11 => decide
  | 12 => decide | 13 => decide | 14 => decide | 15 => decide | 16 => decide | 17 => decide
  | 18 => decide | 19 => decide | 20 => decide | 21 => decide | 22 => decide | 23 => decide
  | _ + 24 => omega

def fastZat5 : ℤ := ((getPin4List 0).map fastZat5ForP0).sum

lemma fastZat5_eq_neg_576 : fastZat5 = -576 := by
  have hL0 : getPin4List 0 = [(4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (4, 11), (4, 12), (4, 13), (4, 14), (4, 15), (4, 16), (4, 17), (4, 18), (4, 19), (4, 20), (4, 21), (4, 22), (4, 23)] := rfl
  unfold fastZat5
  rw [hL0]
  dsimp only [List.map]
  rw [fastZat5ForP0_eq_neg_24 0 (by decide), fastZat5ForP0_eq_neg_24 1 (by decide), fastZat5ForP0_eq_neg_24 2 (by decide), fastZat5ForP0_eq_neg_24 3 (by decide), fastZat5ForP0_eq_neg_24 4 (by decide), fastZat5ForP0_eq_neg_24 5 (by decide), fastZat5ForP0_eq_neg_24 6 (by decide), fastZat5ForP0_eq_neg_24 7 (by decide), fastZat5ForP0_eq_neg_24 8 (by decide), fastZat5ForP0_eq_neg_24 9 (by decide), fastZat5ForP0_eq_neg_24 10 (by decide), fastZat5ForP0_eq_neg_24 11 (by decide), fastZat5ForP0_eq_neg_24 12 (by decide), fastZat5ForP0_eq_neg_24 13 (by decide), fastZat5ForP0_eq_neg_24 14 (by decide), fastZat5ForP0_eq_neg_24 15 (by decide), fastZat5ForP0_eq_neg_24 16 (by decide), fastZat5ForP0_eq_neg_24 17 (by decide), fastZat5ForP0_eq_neg_24 18 (by decide), fastZat5ForP0_eq_neg_24 19 (by decide), fastZat5ForP0_eq_neg_24 20 (by decide), fastZat5ForP0_eq_neg_24 21 (by decide), fastZat5ForP0_eq_neg_24 22 (by decide), fastZat5ForP0_eq_neg_24 23 (by decide)]
  decide

lemma getPin4List_nodup : ∀ r : Fin 5, (getPin4List r.1).Nodup := by
  decide

lemma getPin4List_bounds : ∀ r : Fin 5, ∀ q ∈ getPin4List r.1, q.1 < 5 ∧ q.2 < 24 := by
  decide

lemma mem_getPin4List_iff (r : Fin 5) :
    ∀ p : Pair5, ((p.1.1, p.2.1) ∈ getPin4List r.1) ↔ perm5OfPair p r = 4 := by
  have h0 : ∀ p : Pair5, ((p.1.1, p.2.1) ∈ getPin4List (0 : Fin 5).1) ↔ perm5OfPair p 0 = 4 :=
    forall_pair5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : ∀ p : Pair5, ((p.1.1, p.2.1) ∈ getPin4List (1 : Fin 5).1) ↔ perm5OfPair p 1 = 4 :=
    forall_pair5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 : ∀ p : Pair5, ((p.1.1, p.2.1) ∈ getPin4List (2 : Fin 5).1) ↔ perm5OfPair p 2 = 4 :=
    forall_pair5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 : ∀ p : Pair5, ((p.1.1, p.2.1) ∈ getPin4List (3 : Fin 5).1) ↔ perm5OfPair p 3 = 4 :=
    forall_pair5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4 : ∀ p : Pair5, ((p.1.1, p.2.1) ∈ getPin4List (4 : Fin 5).1) ↔ perm5OfPair p 4 = 4 :=
    forall_pair5 (by decide) (by decide) (by decide) (by decide) (by decide)
  match r with
  | ⟨0, _⟩ => exact h0 | ⟨1, _⟩ => exact h1 | ⟨2, _⟩ => exact h2 | ⟨3, _⟩ => exact h3 | ⟨4, _⟩ => exact h4

lemma foldl_add_int {α : Type*} (l : List α) (f : α → ℤ) (init : ℤ) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih]; ring

lemma foldl_cond_int {α : Type*} (l : List α) (c : α → Bool) (f : α → ℤ) (init : ℤ) :
    l.foldl (fun acc x => if c x then acc + f x else acc) init =
      init + (l.map (fun x => if c x then f x else 0)).sum := by
  have h : (fun acc x => if c x then acc + f x else acc) =
      (fun acc x => acc + if c x then f x else 0) := by
    funext acc x; cases c x <;> simp
  rw [h, foldl_add_int]

lemma sum_getPin4List_eq (r : Fin 5) (g : Nat × Nat → ℤ) :
    ((getPin4List r.1).map g).sum =
      ∑ p : Pair5, if perm5OfPair p r = 4 then g (p.1.1, p.2.1) else 0 := by
  classical
  let toP : Nat × Nat → Pair5 := fun q =>
    (if h1 : q.1 < 5 then ⟨q.1, h1⟩ else 0, if h2 : q.2 < 24 then ⟨q.2, h2⟩ else 0)
  have hmap : (getPin4List r.1).map g =
      ((getPin4List r.1).map toP).map (fun p : Pair5 => g (p.1.1, p.2.1)) := by
    rw [List.map_map]
    refine List.map_congr_left (fun q hq => ?_)
    obtain ⟨h1, h2⟩ := getPin4List_bounds r q hq
    dsimp [toP]
    rw [dif_pos h1, dif_pos h2]
  have hnodupP : ((getPin4List r.1).map toP).Nodup := by
    refine List.Nodup.map_on ?_ (getPin4List_nodup r)
    intro q1 hq1 q2 hq2 heq
    obtain ⟨h1a, h1b⟩ := getPin4List_bounds r q1 hq1
    obtain ⟨h2a, h2b⟩ := getPin4List_bounds r q2 hq2
    dsimp [toP] at heq
    rw [dif_pos h1a, dif_pos h1b, dif_pos h2a, dif_pos h2b] at heq
    have hf1 := congrArg (fun p : Pair5 => p.1.1) heq
    have hf2 := congrArg (fun p : Pair5 => p.2.1) heq
    exact Prod.ext hf1 hf2
  rw [hmap, ← List.sum_toFinset _ hnodupP, ← Finset.sum_filter]
  congr 1
  ext p
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    ← mem_getPin4List_iff r p]
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨h1, h2⟩ := getPin4List_bounds r q hq
    dsimp [toP]; rw [dif_pos h1, dif_pos h2]; exact hq
  · intro hp
    refine ⟨(p.1.1, p.2.1), hp, ?_⟩
    simp [toP, p.1.2, p.2.2]

lemma last_pin4_of_col4_inj {p0 p1 p2 p3 p4 : Pair5}
    (h0 : perm5OfPair p0 0 = 4) (h1 : perm5OfPair p1 1 = 4)
    (h2 : perm5OfPair p2 2 = 4) (h3 : perm5OfPair p3 3 = 4)
    (hinj4 : Function.Injective (fun r : Fin 5 =>
      (![perm5OfPair p0, perm5OfPair p1, perm5OfPair p2, perm5OfPair p3, perm5OfPair p4] r) 4)) :
    perm5OfPair p4 4 = 4 := by
  let f : Fin 5 → Fin 5 := fun r =>
    (![perm5OfPair p0, perm5OfPair p1, perm5OfPair p2, perm5OfPair p3, perm5OfPair p4] r) 4
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj4, rfl⟩
  obtain ⟨r, hr⟩ := hbij.2 4
  match r with
  | ⟨0, _⟩ => exact absurd ((perm5OfPair p0).injective (h0.trans hr.symm)) (by decide)
  | ⟨1, _⟩ => exact absurd ((perm5OfPair p1).injective (h1.trans hr.symm)) (by decide)
  | ⟨2, _⟩ => exact absurd ((perm5OfPair p2).injective (h2.trans hr.symm)) (by decide)
  | ⟨3, _⟩ => exact absurd ((perm5OfPair p3).injective (h3.trans hr.symm)) (by decide)
  | ⟨4, _⟩ => exact hr

def isLatin5Pairs (p0 p1 p2 p3 p4 : Pair5) : Bool :=
  let u0 := rawPerm5 p0.1.1 p0.2.1
  let u1 := rawPerm5 p1.1.1 p1.2.1
  let u2 := rawPerm5 p2.1.1 p2.2.1
  let u3 := rawPerm5 p3.1.1 p3.2.1
  let u4 := rawPerm5 p4.1.1 p4.2.1
  rawDisjoint u0 u1 && rawDisjoint u0 u2 && rawDisjoint u1 u2 &&
  rawDisjoint u0 u3 && rawDisjoint u1 u3 && rawDisjoint u2 u3 &&
  rawDisjoint u0 u4 && rawDisjoint u1 u4 && rawDisjoint u2 u4 && rawDisjoint u3 u4

lemma isLatin5Pairs_iff_col_inj (p0 p1 p2 p3 p4 : Pair5) :
    isLatin5Pairs p0 p1 p2 p3 p4 = true ↔
      ∀ c : Fin 5, Function.Injective (fun r : Fin 5 =>
        (![perm5OfPair p0, perm5OfPair p1, perm5OfPair p2, perm5OfPair p3, perm5OfPair p4] r) c) := by
  unfold isLatin5Pairs
  simp only [Bool.and_eq_true, rawDisjoint_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨d01, d02⟩, d12⟩, d03⟩, d13⟩, d23⟩, d04⟩, d14⟩, d24⟩, d34⟩ c a b heq
    match a, b with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl | ⟨1, _⟩, ⟨1, _⟩ => rfl | ⟨2, _⟩, ⟨2, _⟩ => rfl
    | ⟨3, _⟩, ⟨3, _⟩ => rfl | ⟨4, _⟩, ⟨4, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ => exact (d01 c heq).elim | ⟨1, _⟩, ⟨0, _⟩ => exact (d01 c heq.symm).elim
    | ⟨0, _⟩, ⟨2, _⟩ => exact (d02 c heq).elim | ⟨2, _⟩, ⟨0, _⟩ => exact (d02 c heq.symm).elim
    | ⟨1, _⟩, ⟨2, _⟩ => exact (d12 c heq).elim | ⟨2, _⟩, ⟨1, _⟩ => exact (d12 c heq.symm).elim
    | ⟨0, _⟩, ⟨3, _⟩ => exact (d03 c heq).elim | ⟨3, _⟩, ⟨0, _⟩ => exact (d03 c heq.symm).elim
    | ⟨1, _⟩, ⟨3, _⟩ => exact (d13 c heq).elim | ⟨3, _⟩, ⟨1, _⟩ => exact (d13 c heq.symm).elim
    | ⟨2, _⟩, ⟨3, _⟩ => exact (d23 c heq).elim | ⟨3, _⟩, ⟨2, _⟩ => exact (d23 c heq.symm).elim
    | ⟨0, _⟩, ⟨4, _⟩ => exact (d04 c heq).elim | ⟨4, _⟩, ⟨0, _⟩ => exact (d04 c heq.symm).elim
    | ⟨1, _⟩, ⟨4, _⟩ => exact (d14 c heq).elim | ⟨4, _⟩, ⟨1, _⟩ => exact (d14 c heq.symm).elim
    | ⟨2, _⟩, ⟨4, _⟩ => exact (d24 c heq).elim | ⟨4, _⟩, ⟨2, _⟩ => exact (d24 c heq.symm).elim
    | ⟨3, _⟩, ⟨4, _⟩ => exact (d34 c heq).elim | ⟨4, _⟩, ⟨3, _⟩ => exact (d34 c heq.symm).elim
  · intro hinj
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · exact fun c h => absurd (hinj c (a₁ := 0) (a₂ := 1) h) (by decide)
    · exact fun c h => absurd (hinj c (a₁ := 0) (a₂ := 2) h) (by decide)
    · exact fun c h => absurd (hinj c (a₁ := 1) (a₂ := 2) h) (by decide)
    · exact fun c h => absurd (hinj c (a₁ := 0) (a₂ := 3) h) (by decide)
    · exact fun c h => absurd (hinj c (a₁ := 1) (a₂ := 3) h) (by decide)
    · exact fun c h => absurd (hinj c (a₁ := 2) (a₂ := 3) h) (by decide)
    · exact fun c h => absurd (hinj c (a₁ := 0) (a₂ := 4) h) (by decide)
    · exact fun c h => absurd (hinj c (a₁ := 1) (a₂ := 4) h) (by decide)
    · exact fun c h => absurd (hinj c (a₁ := 2) (a₂ := 4) h) (by decide)
    · exact fun c h => absurd (hinj c (a₁ := 3) (a₂ := 4) h) (by decide)

/-- **Exact Hyperplane-Coatom Constant at Rank 5**:
`ZAT(5) = zatConst 4 = -576 = -2^6 * 3^2 ≠ 0`, counting the `1,344` constant-diagonal `5 × 5`
Latin squares (`384` positive, `960` negative). -/
theorem zat5_eq_neg_576 : zatConst 4 = -576 := by
  rw [← fastZat5_eq_neg_576]
  have hreidx :
      zatConst 4 =
        ∑ p : Fin 5 → Pair5,
          coatomWeight ℤ 4 (fun r => perm5OfPair (p r)) *
            colDetProduct (fun _ => (1 : Matrix (Fin 5) (Fin 5) ℤ))
              (fun r => perm5OfPair (p r)) := by
    unfold zatConst weightedColDetSum
    exact Fintype.sum_equiv (Equiv.piCongrRight (fun _ => perm5PairEquiv)).symm _ _ (fun π => by
      have hπ : (fun r => perm5OfPair (pairOfPerm5 (π r))) = π := by
        funext r; exact perm5OfPair_pairOfPerm5 (π r)
      change coatomWeight ℤ 4 π * colDetProduct _ π =
        coatomWeight ℤ 4 (fun r => perm5OfPair (pairOfPerm5 (π r))) *
          colDetProduct _ (fun r => perm5OfPair (pairOfPerm5 (π r)))
      rw [hπ])
  rw [hreidx]
  let termZ (p0 p1 p2 p3 p4 : Pair5) : ℤ :=
    let π : Fin 5 → Equiv.Perm (Fin 5) :=
      ![perm5OfPair p0, perm5OfPair p1, perm5OfPair p2, perm5OfPair p3, perm5OfPair p4]
    coatomWeight ℤ 4 π * colDetProduct (fun _ => (1 : Matrix (Fin 5) (Fin 5) ℤ)) π
  have htuple :
      (∑ p : Fin 5 → Pair5,
        coatomWeight ℤ 4 (fun r => perm5OfPair (p r)) *
          colDetProduct (fun _ => (1 : Matrix (Fin 5) (Fin 5) ℤ)) (fun r => perm5OfPair (p r))) =
      ∑ p0 : Pair5, ∑ p1 : Pair5, ∑ p2 : Pair5, ∑ p3 : Pair5, ∑ p4 : Pair5,
        termZ p0 p1 p2 p3 p4 := by
    let e5 : (Fin 5 → Pair5) ≃ Pair5 × Pair5 × Pair5 × Pair5 × Pair5 :=
      { toFun := fun p => (p 0, p 1, p 2, p 3, p 4)
        invFun := fun t => ![t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2]
        left_inv := fun p => by
          funext i
          match i with
          | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _, _⟩ => rfl }
    rw [Fintype.sum_equiv e5 _ (fun t => termZ t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) (fun p => by
      have hp : (fun r => perm5OfPair (p r)) =
          ![perm5OfPair (p 0), perm5OfPair (p 1), perm5OfPair (p 2), perm5OfPair (p 3), perm5OfPair (p 4)] := by
        funext i
        match i with
        | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl
      simp only [e5, Equiv.coe_fn_mk, termZ]
      rw [hp])]
    simp_rw [Fintype.sum_prod_type]
  rw [htuple]
  have hterm_eq : ∀ p0 p1 p2 p3 p4 : Pair5,
      termZ p0 p1 p2 p3 p4 =
        if perm5OfPair p0 0 = 4 then
          if perm5OfPair p1 1 = 4 then
            if perm5OfPair p2 2 = 4 then
              if perm5OfPair p3 3 = 4 then
                if perm5OfPair p4 4 = 4 then
                  if isLatin5Pairs p0 p1 p2 p3 p4 then
                    rawZat5Term (rawPerm5 p0.1.1 p0.2.1) (rawPerm5 p1.1.1 p1.2.1)
                      (rawPerm5 p2.1.1 p2.2.1) (rawPerm5 p3.1.1 p3.2.1)
                      (rawPerm5 p4.1.1 p4.2.1)
                  else 0
                else 0
              else 0
            else 0
          else 0
        else 0 := by
    intro p0 p1 p2 p3 p4
    let π : Fin 5 → Equiv.Perm (Fin 5) :=
      ![perm5OfPair p0, perm5OfPair p1, perm5OfPair p2, perm5OfPair p3, perm5OfPair p4]
    by_cases h0 : perm5OfPair p0 0 = 4
    · by_cases h1 : perm5OfPair p1 1 = 4
      · by_cases h2 : perm5OfPair p2 2 = 4
        · by_cases h3 : perm5OfPair p3 3 = 4
          · simp only [h0, h1, h2, h3, ↓reduceIte]
            have hpin : ∀ i : Fin 4, π i.castSucc i.castSucc = Fin.last 4 := by
              intro i
              match i with
              | ⟨0, _⟩ => exact h0 | ⟨1, _⟩ => exact h1 | ⟨2, _⟩ => exact h2 | ⟨3, _⟩ => exact h3
            by_cases hlat : isLatin5Pairs p0 p1 p2 p3 p4 = true
            · have hinj := (isLatin5Pairs_iff_col_inj p0 p1 p2 p3 p4).mp hlat
              have h4 : perm5OfPair p4 4 = 4 := last_pin4_of_col4_inj h0 h1 h2 h3 (hinj 4)
              simp only [h4, hlat, ↓reduceIte]
              change coatomWeight ℤ 4 π * colDetProduct (fun _ => (1 : Matrix (Fin 5) (Fin 5) ℤ)) π = _
              have hcw : coatomWeight ℤ 4 π =
                  (Equiv.Perm.sign (perm5OfPair p0) : ℤ) * (Equiv.Perm.sign (perm5OfPair p1) : ℤ) *
                  (Equiv.Perm.sign (perm5OfPair p2) : ℤ) * (Equiv.Perm.sign (perm5OfPair p3) : ℤ) *
                  (Equiv.Perm.sign (perm5OfPair p4) : ℤ) := by
                unfold coatomWeight
                rw [if_pos hpin, Fin.prod_univ_five]
                simp [π]
              have hcol_det : ∀ c : Fin 5,
                  (colTransversalMatrix (fun _ => (1 : Matrix (Fin 5) (Fin 5) ℤ)) π c).det =
                    invSign5 (π 0 c).1 (π 1 c).1 (π 2 c).1 (π 3 c).1 (π 4 c).1 := by
                intro c
                let σc : Equiv.Perm (Fin 5) :=
                  Equiv.ofBijective (fun r : Fin 5 => π r c)
                    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj c, rfl⟩)
                have hmat : colTransversalMatrix (fun _ => (1 : Matrix (Fin 5) (Fin 5) ℤ)) π c =
                    permColMatrix ℤ σc := by ext r l; rfl
                rw [hmat, permColMatrix_det]
                have hσc : σc = perm5OfPair (pairOfPerm5 σc) := (perm5OfPair_pairOfPerm5 σc).symm
                have hpar := invSign5_eq_perm_sign (pairOfPerm5 σc)
                rw [← hσc] at hpar
                simpa [σc] using hpar.symm
              rw [hcw, rawPerm5_spec p0, rawPerm5_spec p1, rawPerm5_spec p2, rawPerm5_spec p3, rawPerm5_spec p4]
              unfold colDetProduct rawZat5Term
              rw [Fin.prod_univ_five, hcol_det 0, hcol_det 1, hcol_det 2, hcol_det 3, hcol_det 4]
              dsimp [π]
            · have hlatF : isLatin5Pairs p0 p1 p2 p3 p4 = false := Bool.eq_false_iff.mpr hlat
              simp only [hlatF]
              have hzero_det : colDetProduct (fun _ => (1 : Matrix (Fin 5) (Fin 5) ℤ)) π = 0 := by
                have hnot_inj : ¬(∀ c : Fin 5, Function.Injective (fun r : Fin 5 => π r c)) :=
                  fun h => hlat ((isLatin5Pairs_iff_col_inj p0 p1 p2 p3 p4).mpr h)
                have hex : ∃ (c a b : Fin 5), a ≠ b ∧ π a c = π b c := by
                  by_contra hall; apply hnot_inj; intro c a b heq; by_contra hab
                  exact hall ⟨c, a, b, hab, heq⟩
                rcases hex with ⟨c, a, b, hab, heq⟩
                refine Finset.prod_eq_zero (Finset.mem_univ c) ?_
                apply Matrix.det_zero_of_column_eq hab
                intro r; dsimp [colTransversalMatrix]; rw [heq]
              change coatomWeight ℤ 4 π * colDetProduct (fun _ => (1 : Matrix (Fin 5) (Fin 5) ℤ)) π = _
              rw [hzero_det, mul_zero]
              by_cases h4 : perm5OfPair p4 4 = 4 <;> simp [h4]
          · simp only [h0, h1, h2, h3, ↓reduceIte]
            have hnot_pin : ¬(∀ i : Fin 4, π i.castSucc i.castSucc = Fin.last 4) := fun hp => h3 (hp 3)
            change coatomWeight ℤ 4 π * _ = 0
            rw [show coatomWeight ℤ 4 π = 0 from if_neg hnot_pin, zero_mul]
        · simp only [h0, h1, h2, ↓reduceIte]
          have hnot_pin : ¬(∀ i : Fin 4, π i.castSucc i.castSucc = Fin.last 4) := fun hp => h2 (hp 2)
          change coatomWeight ℤ 4 π * _ = 0
          rw [show coatomWeight ℤ 4 π = 0 from if_neg hnot_pin, zero_mul]
      · simp only [h0, h1, ↓reduceIte]
        have hnot_pin : ¬(∀ i : Fin 4, π i.castSucc i.castSucc = Fin.last 4) := fun hp => h1 (hp 1)
        change coatomWeight ℤ 4 π * _ = 0
        rw [show coatomWeight ℤ 4 π = 0 from if_neg hnot_pin, zero_mul]
    · simp only [h0, ↓reduceIte]
      have hnot_pin : ¬(∀ i : Fin 4, π i.castSucc i.castSucc = Fin.last 4) := fun hp => h0 (hp 0)
      change coatomWeight ℤ 4 π * _ = 0
      rw [show coatomWeight ℤ 4 π = 0 from if_neg hnot_pin, zero_mul]
  simp_rw [hterm_eq]
  unfold fastZat5 fastZat5ForP0 fastZat5Go toRawList
  simp_rw [mapSum_map]
  rw [show getPin4List 0 = getPin4List (0 : Fin 5).1 from rfl, sum_getPin4List_eq (0 : Fin 5)]
  refine Finset.sum_congr rfl (fun p0 _ => ?_)
  by_cases h0 : perm5OfPair p0 0 = 4
  · simp only [h0, ↓reduceIte]
    rw [show getPin4List 1 = getPin4List (1 : Fin 5).1 from rfl, sum_getPin4List_eq (1 : Fin 5)]
    refine Finset.sum_congr rfl (fun p1 _ => ?_)
    by_cases h1 : perm5OfPair p1 1 = 4
    · simp only [h1, ↓reduceIte]
      by_cases d01 : rawDisjoint (rawPerm5 p0.1.1 p0.2.1) (rawPerm5 p1.1.1 p1.2.1)
      · simp only [d01, ↓reduceIte]
        rw [show getPin4List 2 = getPin4List (2 : Fin 5).1 from rfl, sum_getPin4List_eq (2 : Fin 5)]
        refine Finset.sum_congr rfl (fun p2 _ => ?_)
        by_cases h2 : perm5OfPair p2 2 = 4
        · simp only [h2, ↓reduceIte]
          by_cases d2 : (rawDisjoint (rawPerm5 p0.1.1 p0.2.1) (rawPerm5 p2.1.1 p2.2.1) &&
              rawDisjoint (rawPerm5 p1.1.1 p1.2.1) (rawPerm5 p2.1.1 p2.2.1))
          · simp only [d2, ↓reduceIte]
            rw [show getPin4List 3 = getPin4List (3 : Fin 5).1 from rfl, sum_getPin4List_eq (3 : Fin 5)]
            refine Finset.sum_congr rfl (fun p3 _ => ?_)
            by_cases h3 : perm5OfPair p3 3 = 4
            · simp only [h3, ↓reduceIte]
              by_cases d3 : (rawDisjoint (rawPerm5 p0.1.1 p0.2.1) (rawPerm5 p3.1.1 p3.2.1) &&
                  rawDisjoint (rawPerm5 p1.1.1 p1.2.1) (rawPerm5 p3.1.1 p3.2.1) &&
                  rawDisjoint (rawPerm5 p2.1.1 p2.2.1) (rawPerm5 p3.1.1 p3.2.1))
              · simp only [d3, ↓reduceIte]
                rw [show getPin4List 4 = getPin4List (4 : Fin 5).1 from rfl, sum_getPin4List_eq (4 : Fin 5)]
                refine Finset.sum_congr rfl (fun p4 _ => ?_)
                by_cases h4 : perm5OfPair p4 4 = 4
                · simp only [h4, ↓reduceIte, isLatin5Pairs]
                  have hd2' := Bool.and_eq_true_iff.mp d2
                  have hd3_a := Bool.and_eq_true_iff.mp d3
                  have hd3_b := Bool.and_eq_true_iff.mp hd3_a.1
                  simp only [d01, hd2'.1, hd2'.2, hd3_b.1, hd3_b.2, hd3_a.2, Bool.true_and]
                · simp [h4]
              · simp only [d3]
                refine Finset.sum_eq_zero (fun p4 _ => ?_)
                by_cases h4 : perm5OfPair p4 4 = 4
                · simp only [h4, ↓reduceIte]
                  have hlatF : ¬(isLatin5Pairs p0 p1 p2 p3 p4 = true) := by
                    intro hl; apply d3; unfold isLatin5Pairs at hl
                    simp only [Bool.and_eq_true] at hl ⊢
                    exact ⟨⟨hl.1.1.1.1.1.1.2, hl.1.1.1.1.1.2⟩, hl.1.1.1.1.2⟩
                  simp [hlatF]
                · simp [h4]
            · simp [h3]
          · simp only [d2]
            refine Finset.sum_eq_zero (fun p3 _ => ?_)
            by_cases h3 : perm5OfPair p3 3 = 4
            · simp only [h3, ↓reduceIte]
              refine Finset.sum_eq_zero (fun p4 _ => ?_)
              by_cases h4 : perm5OfPair p4 4 = 4
              · simp only [h4, ↓reduceIte]
                have hlatF : ¬(isLatin5Pairs p0 p1 p2 p3 p4 = true) := by
                  intro hl; apply d2; unfold isLatin5Pairs at hl
                  simp only [Bool.and_eq_true] at hl ⊢
                  exact ⟨hl.1.1.1.1.1.1.1.1.2, hl.1.1.1.1.1.1.1.2⟩
                simp [hlatF]
              · simp [h4]
            · simp [h3]
        · simp [h2]
      · simp only [d01]
        refine Finset.sum_eq_zero (fun p2 _ => ?_)
        by_cases h2 : perm5OfPair p2 2 = 4
        · simp only [h2, ↓reduceIte]
          refine Finset.sum_eq_zero (fun p3 _ => ?_)
          by_cases h3 : perm5OfPair p3 3 = 4
          · simp only [h3, ↓reduceIte]
            refine Finset.sum_eq_zero (fun p4 _ => ?_)
            by_cases h4 : perm5OfPair p4 4 = 4
            · simp only [h4, ↓reduceIte]
              have hlatF : ¬(isLatin5Pairs p0 p1 p2 p3 p4 = true) := by
                intro hl; apply d01; unfold isLatin5Pairs at hl
                simp only [Bool.and_eq_true] at hl
                exact hl.1.1.1.1.1.1.1.1.1
              simp [hlatF]
            · simp [h4]
          · simp [h3]
        · simp [h2]
    · simp [h1]
  · simp [h0]

/-- **Rank-5 Hyperplane-Coatom Rota Basis Theorem with Arbitrary 5th Basis**:
Over any field `F` with `ringChar F ≠ 2` and `ringChar F ≠ 3` (including `ℚ, ℝ, ℂ`, and every
finite field `𝔽_{p^k}` with `p ≥ 5`), if `B_0, B_1, B_2, B_3` are invertible `5 × 5` matrices whose
first `4` columns lie in the coordinate hyperplane `{x_4 = 0}` and `B_4` is **completely
arbitrary** (invertible), then `B` admits a `5 × 5` Rota transversal basis decomposition. -/
theorem rank5_hyperplane_coatom_unconstrained_5th_basis {F : Type*} [Field F]
    (hchar2 : ringChar F ≠ 2) (hchar3 : ringChar F ≠ 3)
    (B : Fin 5 → Matrix (Fin 5) (Fin 5) F)
    (hB : ∀ k : Fin 5, IsUnit (B k).det)
    (hH : ∀ i j : Fin 4, B i.castSucc (Fin.last 4) j.castSucc = 0) :
    ∃ π : Fin 5 → Equiv.Perm (Fin 5),
      ∀ c : Fin 5, IsUnit (colTransversalMatrix B π c).det := by
  apply linearRotasBasis_of_weightedColDetSum_ne_zero (w := coatomWeight F 4)
  rw [hyperplane_coatom_zappa_identity B hH, zat5_eq_neg_576]
  apply mul_ne_zero
  · have h2 : (2 : F) ≠ 0 := by
      intro h0
      have hp2 : Nat.Prime 2 := by decide
      exact hchar2 (CharP.ringChar_of_prime_eq_zero hp2 (by exact_mod_cast h0))
    have h3 : (3 : F) ≠ 0 := by
      intro h0
      have hp3 : Nat.Prime 3 := by decide
      exact hchar3 (CharP.ringChar_of_prime_eq_zero hp3 (by exact_mod_cast h0))
    have h576 : ((-576 : ℤ) : F) = -((2 : F) ^ 6 * (3 : F) ^ 2) := by norm_num
    rw [h576, neg_ne_zero]
    exact mul_ne_zero (pow_ne_zero 6 h2) (pow_ne_zero 2 h3)
  · exact Finset.prod_ne_zero_iff.mpr (fun k _ => (hB k).ne_zero)

/-- **Characteristic-2 and Characteristic-3 Vanishing of the Rank-5 Hyperplane-Coatom Sum**:
Unlike rank `3` (`rank3_char3_colDet_quotient_identity`), where `ZAT(3) = 2` is invertible in
characteristic `3` and `ringChar F = 3` admits an unconstrained `3 × 3` column-determinant
quotient identity, in rank `5` (`ZAT(5) = -576 = -2^6 * 3^2`) the hyperplane-coatom determinant
sum vanishes identically whenever `ringChar F = 2` or `ringChar F = 3`. -/
theorem rank5_hyperplane_coatom_vanishes_of_char2_or_char3 {F : Type*} [Field F]
    (hchar : ringChar F = 2 ∨ ringChar F = 3)
    (B : Fin 5 → Matrix (Fin 5) (Fin 5) F)
    (hH : ∀ i j : Fin 4, B i.castSucc (Fin.last 4) j.castSucc = 0) :
    weightedColDetSum (coatomWeight F 4) B = 0 := by
  rw [hyperplane_coatom_zappa_identity B hH, zat5_eq_neg_576]
  have h576 : ((-576 : ℤ) : F) = -((2 : F) ^ 6 * (3 : F) ^ 2) := by norm_num
  rw [h576]
  rcases hchar with h2 | h3
  · have h2z : ((ringChar F : ℕ) : F) = 0 := CharP.cast_eq_zero F (ringChar F)
    rw [h2] at h2z; norm_num at h2z; simp [h2z]
  · have h3z : ((ringChar F : ℕ) : F) = 0 := CharP.cast_eq_zero F (ringChar F)
    rw [h3] at h3z; norm_num at h3z; simp [h3z]

end TruthMines.RotasBasisConjecture
