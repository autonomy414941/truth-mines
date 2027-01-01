/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Computability.RE
public import TruthMines.Core.Computability.FriedbergMuchnik.OracleCode

/-!
# Turing Join, Bottom Degree `0`, and the Turing Jump Operator

This module develops the order-theoretic and jump structure on Mathlib's `TuringReducible` (`≤ᵀ`)
and `TuringDegree`:

1. **Lazy Guarding & Branching for Oracle Computations** (`nat_recursiveIn_guard`,
   `nat_recursiveIn_cond`): arbitrary partial functions in `Nat.RecursiveIn O` can be guarded by
   a primitive recursive flag without evaluating the untaken branch.
2. **Turing Join and Upper Semilattice Structure** (`turingJoin`, `turingDegreeSup`):
   even/odd interleaving gives the least upper bound on `TuringReducible` and descends to
   `turingDegreeSup : TuringDegree → TuringDegree → TuringDegree`.
3. **Bottom Degree `0`** (`zeroDegree`, `zeroDegree_le`, `charPart_turingReducible_zero_iff`):
   the degree of computable functions is the least Turing degree, and a predicate `P` reduces to
   `0` iff `ComputablePred P`.
4. **Turing Jump Theorem** (`jumpSet`, `turingJump`, `turingReducible_turingJump`,
   `not_turingJump_turingReducible`, `turingJump_mono`, `turingDegreeJump`,
   `lt_turingDegreeJump`, `turingDegreeJump_mono`):
   for every partial function `f : ℕ →. ℕ`, `f ≤ᵀ f'`, `¬ (f' ≤ᵀ f)`, and `f ≤ᵀ g → f' ≤ᵀ g'`.
5. **Upper Bound `0'` for R.E. Predicates** (`rePred_turingReducible_jump_zero`,
   `rePred_turingDegree_le_jump_zero`): every recursively enumerable predicate `REPred P`
   satisfies `charPart P ≤ᵀ turingJump (fun _ => Part.some 0)`.

No global orphan instances are declared on `TuringDegree`.

## References

- S. C. Kleene and E. L. Post, *The upper semi-lattice of degrees of recursive unsolvability*,
  Ann. of Math. (2) 59 (1954), 379–407.
- P. Odifreddi, *Classical Recursion Theory*, Vol. I, North-Holland, 1989, Chapter II & Chapter V.
- R. I. Soare, *Turing Computability: Theory and Applications*, Springer, 2016, Chapter 3.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Encodable Denumerable
open scoped Computability

namespace TruthMines.Core.Computability.FriedbergMuchnik

/-! ### Lazy guarding and conditional branching in `Nat.RecursiveIn` -/

private theorem nat_recursiveIn_of_primrec {O : Set (ℕ →. ℕ)} {f : ℕ → ℕ} (hf : Primrec f) :
    Nat.RecursiveIn O (fun n => Part.some (f n)) :=
  (Primrec.nat_iff.1 hf).recursiveIn

private theorem part_some_bind_eq (a : ℕ) (f : ℕ → Part ℕ) :
    (Part.some a >>= f) = f a := by
  ext y
  change y ∈ (Part.some a).bind f ↔ y ∈ f a
  simp

/-- Lazy guarding of an arbitrary partial function in `Nat.RecursiveIn O`: on input `Nat.pair 0 a`,
returns `Part.some 0` without evaluating `f a`; on input `Nat.pair (b + 1) a`, evaluates `f a`. -/
theorem nat_recursiveIn_guard {O : Set (ℕ →. ℕ)} {f : ℕ →. ℕ} (hf : Nat.RecursiveIn O f) :
    Nat.RecursiveIn O (fun p => if p.unpair.1 = 0 then Part.some 0 else f p.unpair.2) := by
  induction hf with
  | zero =>
    refine Nat.RecursiveIn.zero.of_eq fun p => ?_
    split_ifs <;> rfl
  | succ =>
    have hp : Primrec (fun p : ℕ => if p.unpair.1 = 0 then 0 else p.unpair.2.succ) :=
      Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 0))
        (Primrec.const 0) (Primrec.succ.comp <| Primrec.snd.comp Primrec.unpair)
    refine (nat_recursiveIn_of_primrec hp).of_eq fun p => ?_
    split_ifs <;> rfl
  | left =>
    have hp : Primrec (fun p : ℕ => if p.unpair.1 = 0 then 0 else p.unpair.2.unpair.1) :=
      Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 0))
        (Primrec.const 0) (Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.snd.comp Primrec.unpair)
    refine (nat_recursiveIn_of_primrec hp).of_eq fun p => ?_
    split_ifs <;> rfl
  | right =>
    have hp : Primrec (fun p : ℕ => if p.unpair.1 = 0 then 0 else p.unpair.2.unpair.2) :=
      Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 0))
        (Primrec.const 0) (Primrec.snd.comp <| Primrec.unpair.comp <| Primrec.snd.comp Primrec.unpair)
    refine (nat_recursiveIn_of_primrec hp).of_eq fun p => ?_
    split_ifs <;> rfl
  | oracle g hg =>
    have hstep : Nat.RecursiveIn O (fun q => g q.unpair.1) :=
      ((Nat.RecursiveIn.oracle g hg).comp Nat.RecursiveIn.left).of_eq fun q =>
        part_some_bind_eq _ _
    have hprec : Nat.RecursiveIn O (fun r =>
        let (a, m) := Nat.unpair r
        m.rec (Part.some 0) fun y IH => IH >>= fun i => g (Nat.pair a (Nat.pair y i)).unpair.1) :=
      Nat.RecursiveIn.prec Nat.RecursiveIn.zero hstep
    have harg : Primrec (fun p : ℕ => Nat.pair p.unpair.2 (if p.unpair.1 = 0 then 0 else 1)) :=
      Primrec₂.natPair.comp (Primrec.snd.comp Primrec.unpair)
        (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 0))
          (Primrec.const 0) (Primrec.const 1))
    refine (hprec.comp (nat_recursiveIn_of_primrec harg)).of_eq fun p => ?_
    rw [part_some_bind_eq]
    dsimp only
    rw [Nat.unpair_pair]
    by_cases hb : p.unpair.1 = 0
    · simp [hb]
    · simp only [hb, ↓reduceIte]
      change (Part.some 0 >>= fun i => g (Nat.pair p.unpair.2 (Nat.pair 0 i)).unpair.1) = _
      rw [part_some_bind_eq, Nat.unpair_pair]
  | @pair f₁ f₂ _ _ ih₁ ih₂ =>
    have hcomb : Primrec (fun q : ℕ => if q.unpair.1 = 0 then 0 else q.unpair.2) :=
      Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 0))
        (Primrec.const 0) (Primrec.snd.comp Primrec.unpair)
    refine ((nat_recursiveIn_of_primrec hcomb).comp
      (Nat.RecursiveIn.left.pair (ih₁.pair ih₂))).of_eq fun p => ?_
    by_cases hb : p.unpair.1 = 0
    · ext x
      simp [Seq.seq, Part.map_eq_map, Part.bind_eq_bind, hb]
    · ext x
      simp [hb, Seq.seq, Part.map_eq_map, Part.bind_eq_bind, Part.mem_bind_iff, Part.mem_map_iff, eq_comm]
      constructor
      · rintro ⟨a, b, ⟨ha, hb'⟩, rfl⟩; exact ⟨a, ha, b, hb', rfl⟩
      · rintro ⟨a, ha, b, hb', rfl⟩; exact ⟨a, b, ⟨ha, hb'⟩, rfl⟩
  | @comp f₁ f₂ _ _ ih₁ ih₂ =>
    refine (ih₁.comp (Nat.RecursiveIn.left.pair ih₂)).of_eq fun p => ?_
    by_cases hb : p.unpair.1 = 0
    · ext x
      simp [Seq.seq, Part.map_eq_map, Part.bind_eq_bind, hb]
    · simp only [hb, ↓reduceIte]
      ext x
      change x ∈ (Nat.pair <$> Part.some p.unpair.1 <*> f₂ p.unpair.2).bind
        (fun q => if q.unpair.1 = 0 then Part.some 0 else f₁ q.unpair.2) ↔
        x ∈ (f₂ p.unpair.2).bind (fun y => f₁ y)
      simp [Seq.seq, Part.map_eq_map, Part.mem_bind_iff, hb]
  | @prec f₁ f₂ _ _ ih₁ ih₂ =>
    have hstepArg : Primrec (fun r : ℕ =>
        Nat.pair r.unpair.1.unpair.1
          (Nat.pair r.unpair.1.unpair.2 (Nat.pair r.unpair.2.unpair.1 r.unpair.2.unpair.2))) :=
      Primrec₂.natPair.comp
        (Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.fst.comp Primrec.unpair)
        (Primrec₂.natPair.comp
          (Primrec.snd.comp <| Primrec.unpair.comp <| Primrec.fst.comp Primrec.unpair)
          (Primrec₂.natPair.comp
            (Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.snd.comp Primrec.unpair)
            (Primrec.snd.comp <| Primrec.unpair.comp <| Primrec.snd.comp Primrec.unpair)))
    have hstep : Nat.RecursiveIn O (fun r =>
        if r.unpair.1.unpair.1 = 0 then Part.some 0
        else f₂ (Nat.pair r.unpair.1.unpair.2 (Nat.pair r.unpair.2.unpair.1 r.unpair.2.unpair.2))) :=
      (ih₂.comp (nat_recursiveIn_of_primrec hstepArg)).of_eq fun r => by
        rw [part_some_bind_eq, Nat.unpair_pair]
    have hprec := Nat.RecursiveIn.prec ih₁ hstep
    have harg : Primrec (fun p : ℕ =>
        Nat.pair (Nat.pair p.unpair.1 p.unpair.2.unpair.1)
          (if p.unpair.1 = 0 then 0 else p.unpair.2.unpair.2)) :=
      Primrec₂.natPair.comp
        (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.unpair)
          (Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.snd.comp Primrec.unpair))
        (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 0))
          (Primrec.const 0)
          (Primrec.snd.comp <| Primrec.unpair.comp <| Primrec.snd.comp Primrec.unpair))
    refine (hprec.comp (nat_recursiveIn_of_primrec harg)).of_eq fun p => ?_
    rw [part_some_bind_eq]
    dsimp only
    rw [Nat.unpair_pair]
    by_cases hb : p.unpair.1 = 0
    · simp [hb]
    · simp [hb]
  | @rfind f₁ _ ih₁ =>
    have harg : Primrec (fun q : ℕ => Nat.pair q.unpair.1.unpair.1 (Nat.pair q.unpair.1.unpair.2 q.unpair.2)) :=
      Primrec₂.natPair.comp
        (Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.fst.comp Primrec.unpair)
        (Primrec₂.natPair.comp
          (Primrec.snd.comp <| Primrec.unpair.comp <| Primrec.fst.comp Primrec.unpair)
          (Primrec.snd.comp Primrec.unpair))
    have hinner : Nat.RecursiveIn O (fun q =>
        if q.unpair.1.unpair.1 = 0 then Part.some 0
        else f₁ (Nat.pair q.unpair.1.unpair.2 q.unpair.2)) :=
      (ih₁.comp (nat_recursiveIn_of_primrec harg)).of_eq fun q => by
        rw [part_some_bind_eq, Nat.unpair_pair]
    refine (Nat.RecursiveIn.rfind hinner).of_eq fun p => ?_
    by_cases hb : p.unpair.1 = 0
    · simp only [hb, ↓reduceIte, Nat.unpair_pair]
      ext x
      rw [Nat.mem_rfind]
      simp only [Part.map_eq_map, Part.map_some, decide_true, Part.mem_some_iff]
      constructor
      · rintro ⟨_, hlt⟩
        cases x with
        | zero => rfl
        | succ y => exact absurd (hlt (Nat.zero_lt_succ y)) (by simp)
      · rintro rfl
        exact ⟨trivial, fun {m} hm => (Nat.not_lt_zero _ hm).elim⟩
    · simp only [hb, ↓reduceIte, Nat.unpair_pair]

/-- Lazy conditional branching for partial functions in `Nat.RecursiveIn O` with a primitive
recursive condition `c : ℕ → Bool`. -/
theorem nat_recursiveIn_cond {O : Set (ℕ →. ℕ)} {c : ℕ → Bool} {f g : ℕ →. ℕ}
    (hc : Primrec c) (hf : Nat.RecursiveIn O f) (hg : Nat.RecursiveIn O g) :
    Nat.RecursiveIn O (fun n => if c n then f n else g n) := by
  have h1 : Primrec (fun n : ℕ => Nat.pair (if c n then 1 else 0) n) :=
    Primrec₂.natPair.comp (Primrec.cond hc (Primrec.const 1) (Primrec.const 0) |>.of_eq
      fun n => by simp [Bool.cond_eq_ite]) Primrec.id
  have h2 : Primrec (fun n : ℕ => Nat.pair (if c n then 0 else 1) n) :=
    Primrec₂.natPair.comp (Primrec.cond hc (Primrec.const 0) (Primrec.const 1) |>.of_eq
      fun n => by simp [Bool.cond_eq_ite]) Primrec.id
  have hf' : Nat.RecursiveIn O (fun n => if c n then f n else Part.some 0) :=
    ((nat_recursiveIn_guard hf).comp (nat_recursiveIn_of_primrec h1)).of_eq fun n => by
      rw [part_some_bind_eq, Nat.unpair_pair]
      cases c n <;> simp
  have hg' : Nat.RecursiveIn O (fun n => if c n then Part.some 0 else g n) :=
    ((nat_recursiveIn_guard hg).comp (nat_recursiveIn_of_primrec h2)).of_eq fun n => by
      rw [part_some_bind_eq, Nat.unpair_pair]
      cases c n <;> simp
  have hsel : Primrec (fun q : ℕ => if c q.unpair.1 then q.unpair.2.unpair.1 else q.unpair.2.unpair.2) :=
    (Primrec.cond (hc.comp <| Primrec.fst.comp Primrec.unpair)
      (Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.snd.comp Primrec.unpair)
      (Primrec.snd.comp <| Primrec.unpair.comp <| Primrec.snd.comp Primrec.unpair)).of_eq
      fun q => by simp [Bool.cond_eq_ite]
  have hid : Nat.RecursiveIn O (fun n => Part.some n) := nat_recursiveIn_of_primrec Primrec.id
  refine ((nat_recursiveIn_of_primrec hsel).comp (hid.pair (hf'.pair hg'))).of_eq fun n => ?_
  cases hcn : c n
  · simp only [Bool.false_eq_true, ↓reduceIte]
    ext x
    change x ∈ (Nat.pair <$> Part.some n <*> (Nat.pair <$> Part.some 0 <*> g n)).bind
      (fun q => Part.some (if c q.unpair.1 then q.unpair.2.unpair.1 else q.unpair.2.unpair.2)) ↔
      x ∈ g n
    simp [Seq.seq, Part.map_eq_map, hcn]
  · simp only [↓reduceIte]
    ext x
    change x ∈ (Nat.pair <$> Part.some n <*> (Nat.pair <$> f n <*> Part.some 0)).bind
      (fun q => Part.some (if c q.unpair.1 then q.unpair.2.unpair.1 else q.unpair.2.unpair.2)) ↔
      x ∈ f n
    simp [Seq.seq, Part.map_eq_map, Part.mem_bind_iff, hcn]

/-! ### Turing join and upper semilattice structure on `TuringDegree` -/

/-- Effective join `f ⊕ g` of two partial functions `ℕ →. ℕ`: even inputs query `f`, odd inputs
query `g`. -/
def turingJoin (f g : ℕ →. ℕ) : ℕ →. ℕ := fun n =>
  if n.bodd then g n.div2 else f n.div2

theorem turingReducible_turingJoin_left (f g : ℕ →. ℕ) : f ≤ᵀ turingJoin f g := by
  rw [TuringReducible, RecursiveIn.iff_nat]
  have h2 : Nat.RecursiveIn {turingJoin f g} (fun n => Part.some (2 * n)) :=
    nat_recursiveIn_of_primrec Primrec.nat_double
  refine ((Nat.RecursiveIn.oracle _ (Set.mem_singleton _)).comp h2).of_eq fun n => ?_
  rw [part_some_bind_eq]
  simp [turingJoin, Nat.bodd_mul, Nat.div2_val]

theorem turingReducible_turingJoin_right (f g : ℕ →. ℕ) : g ≤ᵀ turingJoin f g := by
  rw [TuringReducible, RecursiveIn.iff_nat]
  have h2 : Nat.RecursiveIn {turingJoin f g} (fun n => Part.some (2 * n + 1)) :=
    nat_recursiveIn_of_primrec Primrec.nat_double_succ
  refine ((Nat.RecursiveIn.oracle _ (Set.mem_singleton _)).comp h2).of_eq fun n => ?_
  rw [part_some_bind_eq]
  simp [turingJoin, Nat.bodd_succ, Nat.bodd_mul, Nat.div2_val]

theorem turingJoin_turingReducible {f g h : ℕ →. ℕ} (hf : f ≤ᵀ h) (hg : g ≤ᵀ h) :
    turingJoin f g ≤ᵀ h := by
  rw [TuringReducible, RecursiveIn.iff_nat] at hf hg ⊢
  have hdiv : Nat.RecursiveIn {h} (fun n => Part.some n.div2) :=
    nat_recursiveIn_of_primrec Primrec.nat_div2
  have hf' : Nat.RecursiveIn {h} (fun n => f n.div2) :=
    (hf.comp hdiv).of_eq fun n => part_some_bind_eq _ _
  have hg' : Nat.RecursiveIn {h} (fun n => g n.div2) :=
    (hg.comp hdiv).of_eq fun n => part_some_bind_eq _ _
  exact nat_recursiveIn_cond Primrec.nat_bodd hg' hf'

theorem turingJoin_mono {f₁ f₂ g₁ g₂ : ℕ →. ℕ} (hf : f₁ ≤ᵀ f₂) (hg : g₁ ≤ᵀ g₂) :
    turingJoin f₁ g₁ ≤ᵀ turingJoin f₂ g₂ :=
  turingJoin_turingReducible
    (hf.trans (turingReducible_turingJoin_left f₂ g₂))
    (hg.trans (turingReducible_turingJoin_right f₂ g₂))

/-- Map a partial function `f : ℕ →. ℕ` to its Turing degree in `TuringDegree`. -/
def turingDegree (f : ℕ →. ℕ) : TuringDegree :=
  toAntisymmetrization TuringReducible f

theorem turingDegree_le_iff {f g : ℕ →. ℕ} :
    turingDegree f ≤ turingDegree g ↔ f ≤ᵀ g :=
  Iff.rfl

theorem turingDegree_eq_iff {f g : ℕ →. ℕ} :
    turingDegree f = turingDegree g ↔ f ≡ᵀ g :=
  toAntisymmetrization_eq _ _ _

/-- Join (least upper bound) operation on `TuringDegree`. -/
def turingDegreeSup : TuringDegree → TuringDegree → TuringDegree :=
  Quotient.lift₂ (fun f g => turingDegree (turingJoin f g)) fun _ _ _ _ h₁ h₂ =>
    turingDegree_eq_iff.2 ⟨turingJoin_mono h₁.1 h₂.1, turingJoin_mono h₁.2 h₂.2⟩

theorem turingDegreeSup_mk (f g : ℕ →. ℕ) :
    turingDegreeSup (turingDegree f) (turingDegree g) = turingDegree (turingJoin f g) :=
  rfl

theorem le_turingDegreeSup_left (a b : TuringDegree) : a ≤ turingDegreeSup a b :=
  Quotient.inductionOn₂ a b fun f g =>
    turingDegree_le_iff.2 (turingReducible_turingJoin_left f g)

theorem le_turingDegreeSup_right (a b : TuringDegree) : b ≤ turingDegreeSup a b :=
  Quotient.inductionOn₂ a b fun f g =>
    turingDegree_le_iff.2 (turingReducible_turingJoin_right f g)

theorem turingDegreeSup_le {a b c : TuringDegree} (ha : a ≤ c) (hb : b ≤ c) :
    turingDegreeSup a b ≤ c :=
  Quotient.inductionOn₃ a b c (fun _ _ _ ha' hb' =>
    turingDegree_le_iff.2 (turingJoin_turingReducible ha' hb')) ha hb

/-! ### Bottom degree `0` -/

/-- The bottom Turing degree `0`, consisting of all partial recursive functions.
Note that Mathlib's `TuringDegree` is defined as the quotient of partial functions `ℕ →. ℕ`
(rather than total functions or subsets of `ℕ`), so `turingDegreeSup` and `turingDegreeJump`
operate natively on partial-function degrees, while set-level theorems embed predicates via
`charPart`. -/
def zeroDegree : TuringDegree :=
  turingDegree (fun _ => Part.some 0)

theorem zeroDegree_le (d : TuringDegree) : zeroDegree ≤ d :=
  Quotient.inductionOn d fun g =>
    turingDegree_le_iff.2 ((Partrec.nat_iff.2 Nat.Partrec.zero).turingReducible (g := g))

theorem charPart_turingReducible_zero_iff {P : ℕ → Prop} :
    charPart P ≤ᵀ (fun _ => Part.some 0) ↔ ComputablePred P := by
  constructor
  · intro h
    have hp : Partrec (charPart P) := TuringReducible.partrec_of_const h
    classical
    refine ⟨inferInstance, ?_⟩
    have hcomp : Computable (fun n : ℕ => if P n then 1 else 0) :=
      hp.of_eq fun n => charPart_eq_some P n
    have heq1 : Primrec (fun v : ℕ => decide (v = 1)) :=
      (Primrec.eq.comp Primrec.id (Primrec.const 1)).decide
    refine (heq1.to_comp.comp hcomp).of_eq fun n => ?_
    by_cases hP : P n <;> simp [hP]
  · intro h
    obtain ⟨f, hf, hP⟩ := ComputablePred.computable_iff.1 h
    have hchar : Partrec (charPart P) := by
      have htot : Computable (fun n : ℕ => if f n then 1 else 0) :=
        (Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0) |>.to_comp.comp hf).of_eq
          fun n => by simp [Bool.cond_eq_ite]
      refine htot.partrec.of_eq fun n => ?_
      have hiff : P n ↔ f n = true := by rw [hP]
      unfold charPart
      by_cases hfn : f n = true
      · simp [hfn, hiff.2 hfn]
      · have hnp : ¬ P n := fun hp => hfn (hiff.1 hp)
        simp [hfn, hnp]
    exact hchar.turingReducible

theorem turingDegree_charPart_eq_zero_iff {P : ℕ → Prop} :
    turingDegree (charPart P) = zeroDegree ↔ ComputablePred P := by
  rw [le_antisymm_iff, and_iff_left (zeroDegree_le _), zeroDegree, turingDegree_le_iff,
    charPart_turingReducible_zero_iff]

/-! ### The Turing jump operator -/

/-- The relativized self-halting set `K^g = { e | Φ_e^g(e) ↓ }`. -/
def jumpSet (g : ℕ →. ℕ) : ℕ → Prop :=
  fun e => (evalOracle g (ofNat OracleCode e) e).Dom

/-- The Turing jump `g'` of a partial function `g : ℕ →. ℕ`, represented as the characteristic
partial function of `jumpSet g`. -/
noncomputable def turingJump (g : ℕ →. ℕ) : ℕ →. ℕ :=
  charPart (jumpSet g)

/-- **Turing Jump Theorem (Part 1)**: every partial function `f : ℕ →. ℕ` is Turing reducible to its
jump `turingJump f`. -/
theorem turingReducible_turingJump (f : ℕ →. ℕ) : f ≤ᵀ turingJump f := by
  have hF : Nat.RecursiveIn {f}
      (fun p => (f p.unpair.1.unpair.1).map (fun y => if y = p.unpair.1.unpair.2 then 0 else 1)) := by
    have hf1 : Nat.RecursiveIn {f} (fun p => f p.unpair.1.unpair.1) :=
      ((Nat.RecursiveIn.oracle f (Set.mem_singleton f)).comp
        (nat_recursiveIn_of_primrec
          (Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.fst.comp Primrec.unpair))).of_eq
        fun p => part_some_bind_eq _ _
    have htarget : Nat.RecursiveIn {f} (fun p => Part.some p.unpair.1.unpair.2) :=
      nat_recursiveIn_of_primrec
        (Primrec.snd.comp <| Primrec.unpair.comp <| Primrec.fst.comp Primrec.unpair)
    have hcmp : Primrec (fun q : ℕ => if q.unpair.1 = q.unpair.2 then 0 else 1) :=
      Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair))
        (Primrec.const 0) (Primrec.const 1)
    refine ((nat_recursiveIn_of_primrec hcmp).comp (hf1.pair htarget)).of_eq fun p => ?_
    ext z
    change z ∈ (Nat.pair <$> f p.unpair.1.unpair.1 <*> Part.some p.unpair.1.unpair.2).bind
      (fun q => Part.some (if q.unpair.1 = q.unpair.2 then 0 else 1)) ↔ _
    simp [Seq.seq, Part.map_eq_map, Part.mem_bind_iff, Part.mem_map_iff, eq_comm]
  have hH : Nat.RecursiveIn {f}
      (fun p => Nat.rfind fun _ => (fun z => z = 0) <$>
        ((f p.unpair.1.unpair.1).map (fun y => if y = p.unpair.1.unpair.2 then 0 else 1))) :=
    (Nat.RecursiveIn.rfind ((hF.comp Nat.RecursiveIn.left).of_eq fun q =>
      part_some_bind_eq _ _)).of_eq fun p => by simp
  obtain ⟨c₀, hc₀⟩ := turingReducible_iff_exists_code.1 (RecursiveIn.iff_nat.2 hH)
  have hdom : ∀ n m x, (evalOracle f c₀ (Nat.pair (Nat.pair n m) x)).Dom ↔ m ∈ f n := by
    intro n m x
    rw [hc₀]
    simp only [Nat.unpair_pair, Part.dom_iff_mem]
    constructor
    · rintro ⟨k, hk⟩
      rw [Nat.mem_rfind] at hk
      have htrue := hk.1
      simp only [Part.map_eq_map, Part.mem_map_iff, decide_eq_true_eq] at htrue
      rcases htrue with ⟨z, ⟨y, hy, rfl⟩, hz⟩
      split_ifs at hz with hym
      · exact hym ▸ hy
    · intro hm
      refine ⟨0, ?_⟩
      rw [Nat.mem_rfind]
      refine ⟨?_, fun {i} hi => (Nat.not_lt_zero _ hi).elim⟩
      simp only [Part.map_eq_map, Part.mem_map_iff, decide_eq_true_eq]
      exact ⟨0, ⟨m, hm, by simp⟩, rfl⟩
  let s : ℕ → ℕ := fun q => encode (c₀.curry q)
  have hs : Primrec s :=
    Primrec.encode.comp (OracleCode.primrec₂_curry.comp (Primrec.const c₀) Primrec.id)
  have hjump : ∀ n m, jumpSet f (s (Nat.pair n m)) ↔ m ∈ f n := by
    intro n m
    unfold jumpSet
    simp only [s, Denumerable.ofNat_encode, evalOracle_curry]
    exact hdom n m _
  rw [TuringReducible, RecursiveIn.iff_nat]
  have hquery : Nat.RecursiveIn {turingJump f} (fun q => turingJump f (s q)) :=
    ((Nat.RecursiveIn.oracle _ (Set.mem_singleton _)).comp (nat_recursiveIn_of_primrec hs)).of_eq
      fun q => part_some_bind_eq _ _
  have hflip : Primrec (fun v : ℕ => 1 - v) := Primrec.nat_sub.comp (Primrec.const 1) Primrec.id
  have hinv : Nat.RecursiveIn {turingJump f}
      (fun q => (turingJump f (s q)).map (fun v => 1 - v)) :=
    ((nat_recursiveIn_of_primrec hflip).comp hquery).of_eq fun q => by
      ext z
      change z ∈ (turingJump f (s q)).bind (fun v => Part.some (1 - v)) ↔ _
      simp [Part.mem_bind_iff, Part.mem_map_iff, eq_comm]
  refine (Nat.RecursiveIn.rfind hinv).of_eq fun n => ?_
  ext y
  rw [Nat.mem_rfind]
  simp only [Part.map_eq_map, Part.mem_map_iff, decide_eq_true_eq, decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨z, ⟨v, hv, rfl⟩, hz⟩, _⟩
    have hv' := mem_charPart_iff.1 hv
    rcases hv' with ⟨hj, rfl⟩ | ⟨_, rfl⟩
    · exact (hjump n y).1 hj
    · exact absurd hz (by decide)
  · intro hy
    refine ⟨⟨0, ⟨1, one_mem_charPart ((hjump n y).2 hy), rfl⟩, rfl⟩, fun {m} hmy => ?_⟩
    have hnm : m ∉ f n := fun hm => absurd (Part.mem_unique hm hy) (ne_of_lt hmy)
    exact ⟨1, ⟨0, zero_mem_charPart (fun hj => hnm ((hjump n m).1 hj)), rfl⟩, by decide⟩

/-- **Turing Jump Theorem (Part 2)**: no partial function `f : ℕ →. ℕ` computes its own jump
`turingJump f`. -/
theorem not_turingJump_turingReducible (f : ℕ →. ℕ) : ¬ (turingJump f ≤ᵀ f) := by
  intro h
  rw [TuringReducible, RecursiveIn.iff_nat] at h
  have hd : Nat.RecursiveIn {f}
      (fun e => Nat.rfind fun _ => (fun v => v = 0) <$> turingJump f e) :=
    (Nat.RecursiveIn.rfind ((h.comp Nat.RecursiveIn.left).of_eq fun q =>
      part_some_bind_eq _ _)).of_eq fun e => by simp
  obtain ⟨c, hc⟩ := turingReducible_iff_exists_code.1 (RecursiveIn.iff_nat.2 hd)
  let e := encode c
  have hdom : jumpSet f e ↔ ¬ jumpSet f e := by
    have h1 : jumpSet f e ↔ (evalOracle f c e).Dom := by
      simp [jumpSet, e]
    conv_lhs => rw [h1, hc]
    simp only [Part.dom_iff_mem]
    constructor
    · rintro ⟨k, hk⟩ hj
      rw [Nat.mem_rfind] at hk
      have htrue := hk.1
      simp only [Part.map_eq_map, Part.mem_map_iff, decide_eq_true_eq] at htrue
      rcases htrue with ⟨v, hv, rfl⟩
      have := Part.mem_unique hv (one_mem_charPart hj)
      omega
    · intro hnj
      refine ⟨0, ?_⟩
      rw [Nat.mem_rfind]
      refine ⟨?_, fun {i} hi => (Nat.not_lt_zero _ hi).elim⟩
      simp only [Part.map_eq_map, Part.mem_map_iff, decide_eq_true_eq]
      exact ⟨0, zero_mem_charPart hnj, rfl⟩
  exact iff_not_self hdom

/-- **Turing Jump Theorem (Part 3)**: the Turing jump is monotone under Turing reducibility. -/
theorem turingJump_mono {f g : ℕ →. ℕ} (h : f ≤ᵀ g) : turingJump f ≤ᵀ turingJump g := by
  obtain ⟨d, hd⟩ := turingReducible_iff_exists_code.1 h
  let u : ℕ → OracleCode := fun e =>
    OracleCode.comp ((ofNat OracleCode e).substOracle d) (OracleCode.const e)
  let t : ℕ → ℕ := fun e => encode (u e)
  have ht : Primrec t :=
    Primrec.encode.comp <|
      OracleCode.primrec₂_comp.comp
        ((OracleCode.primrec_substOracle d).comp (Primrec.ofNat OracleCode))
        OracleCode.primrec_const
  have hbind : ∀ (a : ℕ) (h : ℕ →. ℕ), (Part.some a).bind h = h a := fun a h =>
    Part.ext fun y => by
      change y ∈ (Part.some a).bind (fun z => h z) ↔ _
      simp
  have hiff : ∀ e, jumpSet f e ↔ jumpSet g (t e) := by
    intro e
    unfold jumpSet
    simp only [t, Denumerable.ofNat_encode, u, evalOracle, evalOracle_const]
    rw [hbind, evalOracle_substOracle, hd]
  rw [TuringReducible, RecursiveIn.iff_nat]
  refine ((Nat.RecursiveIn.oracle _ (Set.mem_singleton _)).comp
    (nat_recursiveIn_of_primrec ht)).of_eq fun e => ?_
  rw [part_some_bind_eq]
  unfold turingJump charPart
  by_cases hj : jumpSet f e
  · simp [hj, (hiff e).1 hj]
  · have hnj : ¬ jumpSet g (t e) := fun hg => hj ((hiff e).2 hg)
    simp [hj, hnj]

/-- The Turing jump operator descended to `TuringDegree`. -/
noncomputable def turingDegreeJump : TuringDegree → TuringDegree :=
  Quotient.lift (fun f => turingDegree (turingJump f)) fun _ _ h =>
    turingDegree_eq_iff.2 ⟨turingJump_mono h.1, turingJump_mono h.2⟩

theorem turingDegreeJump_mk (f : ℕ →. ℕ) :
    turingDegreeJump (turingDegree f) = turingDegree (turingJump f) :=
  rfl

theorem turingDegreeJump_mono : Monotone turingDegreeJump := by
  intro a b hab
  exact Quotient.inductionOn₂ a b (fun _ _ h => turingDegree_le_iff.2 (turingJump_mono h)) hab

theorem lt_turingDegreeJump (d : TuringDegree) : d < turingDegreeJump d :=
  Quotient.inductionOn d fun f =>
    lt_iff_le_not_ge.2
      ⟨turingDegree_le_iff.2 (turingReducible_turingJump f),
        fun h => not_turingJump_turingReducible f (turingDegree_le_iff.1 h)⟩

/-! ### Upper bound `0'` for recursively enumerable predicates -/

/-- Every recursively enumerable predicate `P : ℕ → Prop` is Turing reducible to `0'`, i.e.,
`charPart P ≤ᵀ turingJump (fun _ => Part.some 0)`. -/
theorem rePred_turingReducible_jump_zero {P : ℕ → Prop} (hP : REPred P) :
    charPart P ≤ᵀ turingJump (fun _ => Part.some 0) := by
  let f : ℕ →. ℕ := fun n => Part.assert (P n) fun _ => Part.some 0
  have hf : Partrec f :=
    (hP.map (Computable.const (0 : ℕ)).to₂).of_eq fun n => by
      ext x; simp [f, Part.mem_map_iff, eq_comm]
  obtain ⟨c, hc⟩ := turingReducible_iff_exists_code.1
    (hf.turingReducible (g := fun _ => Part.some 0))
  let u : ℕ → OracleCode := fun n => OracleCode.comp c (OracleCode.const n)
  let t : ℕ → ℕ := fun n => encode (u n)
  have ht : Primrec t :=
    Primrec.encode.comp <|
      OracleCode.primrec₂_comp.comp (Primrec.const c) OracleCode.primrec_const
  have hbind : ∀ (a : ℕ) (h : ℕ →. ℕ), (Part.some a).bind h = h a := fun a h =>
    Part.ext fun y => by
      change y ∈ (Part.some a).bind (fun z => h z) ↔ _
      simp
  have hiff : ∀ n, P n ↔ jumpSet (fun _ => Part.some 0) (t n) := by
    intro n
    unfold jumpSet
    simp only [t, Denumerable.ofNat_encode, u, evalOracle]
    rw [evalOracle_const, hbind, hc, Part.dom_iff_mem]
    simp [f]
  rw [TuringReducible, RecursiveIn.iff_nat]
  refine ((Nat.RecursiveIn.oracle _ (Set.mem_singleton _)).comp
    (nat_recursiveIn_of_primrec ht)).of_eq fun n => ?_
  rw [part_some_bind_eq]
  unfold turingJump charPart
  by_cases hp : P n
  · simp [hp, (hiff n).1 hp]
  · have hnj : ¬ jumpSet (fun _ => Part.some 0) (t n) := fun hj => hp ((hiff n).2 hj)
    simp [hp, hnj]

theorem rePred_turingDegree_le_jump_zero {P : ℕ → Prop} (hP : REPred P) :
    turingDegree (charPart P) ≤ turingDegreeJump zeroDegree :=
  turingDegree_le_iff.2 (rePred_turingReducible_jump_zero hP)

end TruthMines.Core.Computability.FriedbergMuchnik
