/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Computability.ArithmeticalHierarchy.Hierarchy
public import TruthMines.Core.Computability.FriedbergMuchnik.TuringJump

/-!
# Post's Theorem, Universal `Σ⁰_n` Sets, and the Strict Hierarchy Theorem

This module builds directly on `Hierarchy.lean` and the pure-MIT oracle / Turing-jump
infrastructure in `TruthMines.Core.Computability.FriedbergMuchnik` to prove:

1. **Relativized Computable Enumerability and Iterated Turing Jumps** (`REPredIn`,
   `iteratedJump`, `iteratedJumpSet`, `emptyJumpSet`), including the relativized Post
   complement theorem (`charPart_turingReducible_iff_rePredIn_and_compl`) and many-one
   completeness of `jumpSet (charPart B)` for `REPredIn (charPart B)`
   (`rePredIn_iff_manyOne_jumpSet`).
2. **Post's Theorem** (Soare Ch. IV, Theorem 4.3.2; Rogers Ch. 14):
   - `post_sigma0_iff_rePredIn`: `IsSigma0 (n + 1) P ↔ REPredIn (charPart (emptyJumpSet n)) P`.
   - `post_delta0_iff_turingReducible`: `IsDelta0 (n + 1) P ↔ charPart P ≤ᵀ charPart (emptyJumpSet n)`.
   - `post_emptyJumpSet_complete`: for every `n ≥ 1`, `∅^{(n)}` is `Σ⁰_n`-complete under
     many-one reducibility (`≤₀`).
3. **Universal `Σ⁰_n` / `Π⁰_n` Sets and Post's Strict Hierarchy Theorem**:
   - `exists_universal_sigma0` / `exists_universal_pi0`: existence of universal `Σ⁰_n` and `Π⁰_n`
     relations for every `n ≥ 1`.
   - `post_emptyJumpSet_not_isPi0`, `arithmetical_hierarchy_strict`: for every `n ≥ 1`,
     `∅^{(n)} ∈ Σ⁰_n \ Π⁰_n`, hence `Σ⁰_n ≠ Π⁰_n`, `Δ⁰_n ⊊ Σ⁰_n ⊊ Δ⁰_{n+1}`, and
     `Δ⁰_n ⊊ Π⁰_n ⊊ Δ⁰_{n+1}`.

## References

- E. L. Post, *Degrees of recursive unsolvability*, Bull. Amer. Math. Soc. 54 (1948), 641–642.
- H. Rogers, Jr., *Theory of Recursive Functions and Effective Computability*, McGraw-Hill, 1967,
  Chapter 14.
- P. Odifreddi, *Classical Recursion Theory*, Vol. I, North-Holland, 1989, Chapter IV.
- R. I. Soare, *Turing Computability: Theory and Applications*, Springer, 2016, Chapter 4.
-/

@[expose] public section

set_option autoImplicit false

open Encodable Denumerable
open scoped Computability
open TruthMines.Core.Computability.FriedbergMuchnik

namespace TruthMines.Core.Computability.ArithmeticalHierarchy

/-! ### Helper lemmas for `Nat.RecursiveIn` -/

private theorem nat_recursiveIn_of_primrec {O : Set (ℕ →. ℕ)} {f : ℕ → ℕ} (hf : Primrec f) :
    Nat.RecursiveIn O (fun n => Part.some (f n)) :=
  (Primrec.nat_iff.1 hf).recursiveIn

private theorem nat_recursiveIn_of_computable {O : Set (ℕ →. ℕ)} {f : ℕ → ℕ} (hf : Computable f) :
    Nat.RecursiveIn O (fun n => Part.some (f n)) :=
  (Partrec.nat_iff.1 hf.partrec).recursiveIn

private theorem part_some_bind_eq (a : ℕ) (f : ℕ → Part ℕ) :
    (Part.some a >>= f) = f a := by
  ext y
  change y ∈ (Part.some a).bind f ↔ y ∈ f a
  simp

private theorem part_some_bind_pfun (a : ℕ) (f : ℕ →. ℕ) :
    (Part.some a >>= f) = f a := by
  ext y
  change y ∈ (Part.some a).bind (fun z => f z) ↔ y ∈ f a
  simp

private theorem rfind_zero_dom_iff {f : ℕ →. ℕ} :
    (Nat.rfind (p := fun k => (fun z => decide (z = 0)) <$> f k)).Dom ↔
      ∃ k, 0 ∈ f k ∧ ∀ m < k, (f m).Dom := by
  let p : ℕ →. Bool := fun k => (fun z => decide (z = 0)) <$> f k
  change (Nat.rfind p).Dom ↔ _
  rw [Nat.rfind_dom]
  constructor
  · rintro ⟨k, hk, hlt⟩
    simp only [p, Part.map_eq_map, Part.mem_map_iff, decide_eq_true_eq] at hk
    rcases hk with ⟨z, hz, rfl⟩
    refine ⟨k, hz, fun m hm => ?_⟩
    have hdm : (p m).Dom := hlt hm
    rw [Part.dom_iff_mem] at hdm ⊢
    obtain ⟨b, hb⟩ := hdm
    simp only [p, Part.map_eq_map, Part.mem_map_iff] at hb
    obtain ⟨v, hv, _⟩ := hb
    exact ⟨v, hv⟩
  · rintro ⟨k, hk, hlt⟩
    refine ⟨k, ?_, fun {m} hm => ?_⟩
    · simp only [p, Part.map_eq_map, Part.mem_map_iff, decide_eq_true_eq]
      exact ⟨0, hk, rfl⟩
    · obtain ⟨v, hv⟩ := Part.dom_iff_mem.1 (hlt m hm)
      exact Part.dom_iff_mem.2 ⟨decide (v = 0), by
        simp only [p, Part.map_eq_map, Part.mem_map_iff]
        exact ⟨v, hv, rfl⟩⟩

/-! ### Relativized computable enumerability and iterated Turing jumps -/

/-- A predicate `P : ℕ → Prop` is computably enumerable (recursively enumerable) relative to a
partial oracle `g : ℕ →. ℕ` when `P` is the domain of some `g`-partial recursive function. -/
def REPredIn (g : ℕ →. ℕ) (P : ℕ → Prop) : Prop :=
  ∃ f : ℕ →. ℕ, f ≤ᵀ g ∧ ∀ x, P x ↔ (f x).Dom

theorem rePredIn_iff_exists_code {g : ℕ →. ℕ} {P : ℕ → Prop} :
    REPredIn g P ↔ ∃ c : OracleCode, ∀ x, P x ↔ (evalOracle g c x).Dom := by
  constructor
  · rintro ⟨f, hf, hdom⟩
    obtain ⟨c, rfl⟩ := turingReducible_iff_exists_code.1 hf
    exact ⟨c, hdom⟩
  · rintro ⟨c, hdom⟩
    exact ⟨evalOracle g c, turingReducible_iff_exists_code.2 ⟨c, rfl⟩, hdom⟩

theorem REPredIn.of_eq {g : ℕ →. ℕ} {P Q : ℕ → Prop} (hP : REPredIn g P)
    (h : ∀ x, P x ↔ Q x) : REPredIn g Q := by
  rcases hP with ⟨f, hf, hdom⟩
  exact ⟨f, hf, fun x => (h x).symm.trans (hdom x)⟩

theorem REPredIn.mono {g h : ℕ →. ℕ} {P : ℕ → Prop} (hgh : g ≤ᵀ h) (hP : REPredIn g P) :
    REPredIn h P := by
  rcases hP with ⟨f, hf, hdom⟩
  exact ⟨f, hf.trans hgh, hdom⟩

theorem REPredIn.of_manyOneReducible {g : ℕ →. ℕ} {P Q : ℕ → Prop}
    (hm : P ≤₀ Q) (hQ : REPredIn g Q) : REPredIn g P := by
  rcases hm with ⟨t, ht, hiff⟩
  rcases hQ with ⟨f, hf, hdom⟩
  rw [TuringReducible, RecursiveIn.iff_nat] at hf
  have hcomp : Nat.RecursiveIn {g} (fun x => f (t x)) :=
    (hf.comp (nat_recursiveIn_of_computable ht)).of_eq fun x => part_some_bind_eq _ _
  exact ⟨fun x => f (t x), RecursiveIn.iff_nat.2 hcomp, fun x => (hiff x).trans (hdom (t x))⟩

theorem rePredIn_zero_iff_rePred {P : ℕ → Prop} :
    REPredIn (fun _ => Part.some 0) P ↔ REPred P := by
  constructor
  · rintro ⟨f, hf, hdom⟩
    have hp : Partrec f := TuringReducible.partrec_of_const hf
    exact hp.dom_re.of_eq fun x => (hdom x).symm
  · intro hRE
    let f : ℕ →. ℕ := fun x => Part.assert (P x) fun _ => Part.some 0
    have hf : Partrec f :=
      (hRE.map (Computable.const (0 : ℕ)).to₂).of_eq fun x => by
        ext v; simp [f, Part.mem_map_iff, eq_comm]
    refine ⟨f, hf.turingReducible, fun x => ?_⟩
    rw [Part.dom_iff_mem]
    simp [f]

/-- The `n`-th iterated Turing jump `g^{(n)}` of a partial function `g : ℕ →. ℕ`. -/
noncomputable def iteratedJump : ℕ → (ℕ →. ℕ) → (ℕ →. ℕ)
  | 0, g => g
  | n + 1, g => turingJump (iteratedJump n g)

/-- The `n`-th iterated Turing jump of a predicate `B : ℕ → Prop`, represented as a predicate
`ℕ → Prop`. -/
noncomputable def iteratedJumpSet : ℕ → (ℕ → Prop) → (ℕ → Prop)
  | 0, B => B
  | n + 1, B => jumpSet (charPart (iteratedJumpSet n B))

/-- The `n`-th Turing jump `∅^{(n)}` of the empty set, represented as a predicate `ℕ → Prop`. -/
noncomputable def emptyJumpSet (n : ℕ) : ℕ → Prop :=
  iteratedJumpSet n (fun _ => False)

theorem charPart_iteratedJumpSet (n : ℕ) (B : ℕ → Prop) :
    charPart (iteratedJumpSet n B) = iteratedJump n (charPart B) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [iteratedJumpSet, iteratedJump, ← ih]
    rfl

theorem charPart_emptyJumpSet_zero :
    charPart (emptyJumpSet 0) = fun _ => Part.some 0 := by
  funext n
  simp [emptyJumpSet, iteratedJumpSet, charPart]

theorem emptyJumpSet_succ (n : ℕ) :
    emptyJumpSet (n + 1) = jumpSet (charPart (emptyJumpSet n)) :=
  rfl

theorem charPart_emptyJumpSet_succ (n : ℕ) :
    charPart (emptyJumpSet (n + 1)) = turingJump (charPart (emptyJumpSet n)) :=
  rfl

theorem iteratedJump_mono {f g : ℕ →. ℕ} (h : f ≤ᵀ g) :
    ∀ n, iteratedJump n f ≤ᵀ iteratedJump n g
  | 0 => h
  | n + 1 => turingJump_mono (iteratedJump_mono h n)

theorem turingReducible_iteratedJump_succ (n : ℕ) (f : ℕ →. ℕ) :
    iteratedJump n f ≤ᵀ iteratedJump (n + 1) f :=
  turingReducible_turingJump (iteratedJump n f)

theorem turingReducible_iteratedJump_of_le {m n : ℕ} (hmn : m ≤ n) (f : ℕ →. ℕ) :
    iteratedJump m f ≤ᵀ iteratedJump n f := by
  induction hmn with
  | refl => exact TuringReducible.rfl
  | step _ ih => exact ih.trans (turingReducible_iteratedJump_succ _ f)

theorem turingDegree_charPart_emptyJumpSet (n : ℕ) :
    turingDegree (charPart (emptyJumpSet n)) = (turingDegreeJump^[n]) zeroDegree := by
  induction n with
  | zero =>
    simp only [Function.iterate_zero, id_eq, zeroDegree, charPart_emptyJumpSet_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih, charPart_emptyJumpSet_succ, turingDegreeJump_mk]

/-! ### Prefix bitmasks, universal relativized r.e. predicate, and relativized Post complement -/

/-- Computing `prefixMask B k` from `k` is Turing reducible to `charPart B`. -/
theorem prefixMask_turingReducible (B : ℕ → Prop) :
    (fun k => Part.some (prefixMask B k)) ≤ᵀ charPart B := by
  refine RecursiveIn.iff_nat.2 ?_
  have hB : Nat.RecursiveIn {charPart B} (fun r => charPart B r.unpair.2.unpair.1) :=
    ((Nat.RecursiveIn.oracle _ (Set.mem_singleton _)).comp
      (nat_recursiveIn_of_primrec
        (Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.snd.comp Primrec.unpair))).of_eq
      fun r => part_some_bind_eq _ _
  have hupd : Primrec (fun q : ℕ =>
      if q.unpair.1 = 1 then setBit q.unpair.2.unpair.2 q.unpair.2.unpair.1
      else q.unpair.2.unpair.2) :=
    Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 1))
      (primrec₂_setBit.comp
        (Primrec.snd.comp <| Primrec.unpair.comp <| Primrec.snd.comp Primrec.unpair)
        (Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.snd.comp Primrec.unpair))
      (Primrec.snd.comp <| Primrec.unpair.comp <| Primrec.snd.comp Primrec.unpair)
  have hstep : Nat.RecursiveIn {charPart B} (fun r =>
      (charPart B r.unpair.2.unpair.1).map fun v =>
        if v = 1 then setBit r.unpair.2.unpair.2 r.unpair.2.unpair.1 else r.unpair.2.unpair.2) := by
    refine ((nat_recursiveIn_of_primrec hupd).comp (hB.pair Nat.RecursiveIn.right)).of_eq fun r => ?_
    ext y
    change y ∈ (Nat.pair <$> charPart B r.unpair.2.unpair.1 <*> Part.some r.unpair.2).bind
      (fun q => Part.some (if q.unpair.1 = 1 then setBit q.unpair.2.unpair.2 q.unpair.2.unpair.1
        else q.unpair.2.unpair.2)) ↔ _
    simp [Seq.seq, Part.map_eq_map, Part.mem_bind_iff, Part.mem_map_iff, eq_comm]
  have harg : Primrec (fun k : ℕ => Nat.pair 0 k) :=
    Primrec₂.natPair.comp (Primrec.const 0) Primrec.id
  refine ((Nat.RecursiveIn.prec Nat.RecursiveIn.zero hstep).comp
    (nat_recursiveIn_of_primrec harg)).of_eq fun k => ?_
  rw [part_some_bind_eq]
  dsimp only [Nat.unpaired]
  rw [Nat.unpair_pair]
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only
    rw [ih, part_some_bind_eq]
    simp only [Nat.unpair_pair]
    conv_rhs => unfold prefixMask
    by_cases hBk : B k
    · have h1 : charPart B k = Part.some 1 := Part.eq_some_iff.2 (one_mem_charPart hBk)
      simp [h1, hBk]
    · have h0 : charPart B k = Part.some 0 := Part.eq_some_iff.2 (zero_mem_charPart hBk)
      simp [h0, hBk]

/-- Step-bounded evaluation of `ofNat OracleCode e` on input `x` against `prefixMask B k` returns
a `0/1` halting flag Turing reducible to `charPart B`. -/
private theorem evalnBitmask_isSome_turingReducible (B : ℕ → Prop) :
    (fun p : ℕ => Part.some (if (evalnBitmask p.unpair.2 (prefixMask B p.unpair.2)
        (ofNat OracleCode p.unpair.1.unpair.1) p.unpair.1.unpair.2).isSome then 0 else 1)) ≤ᵀ
      charPart B := by
  refine RecursiveIn.iff_nat.2 ?_
  have hpm : Nat.RecursiveIn {charPart B} (fun p => Part.some (prefixMask B p.unpair.2)) :=
    ((RecursiveIn.iff_nat.1 (prefixMask_turingReducible B)).comp Nat.RecursiveIn.right).of_eq
      fun p => part_some_bind_eq _ _
  have hcomb : Primrec (fun q : ℕ =>
      if (evalnBitmask q.unpair.1.unpair.2 q.unpair.2
          (ofNat OracleCode q.unpair.1.unpair.1.unpair.1) q.unpair.1.unpair.1.unpair.2).isSome
      then 0 else 1) := by
    have hev : Primrec (fun q : ℕ =>
        (evalnBitmask q.unpair.1.unpair.2 q.unpair.2
          (ofNat OracleCode q.unpair.1.unpair.1.unpair.1) q.unpair.1.unpair.1.unpair.2).isSome) :=
      Primrec.option_isSome.comp <|
        primrec_evalnBitmask.comp
          ((((Primrec.snd.comp <| Primrec.unpair.comp <| Primrec.fst.comp Primrec.unpair).pair
              (Primrec.snd.comp Primrec.unpair)).pair
            ((Primrec.ofNat OracleCode).comp <|
              Primrec.fst.comp <| Primrec.unpair.comp <|
              Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.fst.comp Primrec.unpair)).pair
            (Primrec.snd.comp <| Primrec.unpair.comp <|
              Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.fst.comp Primrec.unpair))
    exact (Primrec.cond hev (Primrec.const 0) (Primrec.const 1)).of_eq fun _ => by
      simp [Bool.cond_eq_ite]
  have hid : Nat.RecursiveIn {charPart B} (fun p => Part.some p) :=
    nat_recursiveIn_of_primrec Primrec.id
  refine ((nat_recursiveIn_of_primrec hcomb).comp (hid.pair hpm)).of_eq fun p => ?_
  ext y
  change y ∈ (Nat.pair <$> Part.some p <*> Part.some (prefixMask B p.unpair.2)).bind _ ↔ _
  simp [Seq.seq, Part.map_eq_map]

/-- Universal relativized r.e. relation `W_e^B(x) ↔ Φ_e^B(x) ↓`. -/
def univREIn (B : ℕ → Prop) (e x : ℕ) : Prop :=
  (evalOracle (charPart B) (ofNat OracleCode e) x).Dom

theorem univREIn_iff_exists_evalnBitmask (B : ℕ → Prop) (e x : ℕ) :
    univREIn B e x ↔
      ∃ k, (evalnBitmask k (prefixMask B k) (ofNat OracleCode e) x).isSome = true := by
  unfold univREIn
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨k, mask, hagree, hmem⟩ := evalOracle_charPart_iff_exists_evalnBitmask.1 hy
    have huse : evalnBitmask k mask (ofNat OracleCode e) x =
        evalnBitmask k (prefixMask B k) (ofNat OracleCode e) x :=
      evalnBitmask_use fun q hq => by
        rw [Bool.eq_iff_iff, hagree q hq, testBit_prefixMask B hq]
    rw [huse] at hmem
    exact ⟨k, Option.isSome_iff_exists.2 ⟨y, hmem⟩⟩
  · rintro ⟨k, hk⟩
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hk
    exact ⟨y, evalnBitmask_sound_charPart (fun q hq => testBit_prefixMask B hq) hy⟩

theorem rePredIn_univREIn (B : ℕ → Prop) :
    REPredIn (charPart B) (fun p => univREIn B p.unpair.1 p.unpair.2) := by
  have hflag := RecursiveIn.iff_nat.1 (evalnBitmask_isSome_turingReducible B)
  have hrf : Nat.RecursiveIn {charPart B} (fun p =>
      Nat.rfind fun k => (fun z => z = 0) <$> Part.some (if (evalnBitmask k (prefixMask B k)
        (ofNat OracleCode p.unpair.1) p.unpair.2).isSome then 0 else 1)) :=
    (Nat.RecursiveIn.rfind hflag).of_eq fun p => by simp
  refine ⟨_, RecursiveIn.iff_nat.2 hrf, fun p => ?_⟩
  dsimp only
  rw [univREIn_iff_exists_evalnBitmask, rfind_zero_dom_iff (f := fun k =>
    Part.some (if (evalnBitmask k (prefixMask B k) (ofNat OracleCode p.unpair.1) p.unpair.2).isSome
      then 0 else 1))]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by simp [hk], fun _ _ => trivial⟩
  · rintro ⟨k, hk, _⟩
    simp only [Part.mem_some_iff] at hk
    by_cases hs : (evalnBitmask k (prefixMask B k) (ofNat OracleCode p.unpair.1) p.unpair.2).isSome = true
    · exact ⟨k, hs⟩
    · simp [hs] at hk

theorem rePredIn_jumpSet (B : ℕ → Prop) :
    REPredIn (charPart B) (jumpSet (charPart B)) := by
  have hdiag : (jumpSet (charPart B)) ≤₀ (fun p : ℕ => univREIn B p.unpair.1 p.unpair.2) := by
    refine ⟨fun e => Nat.pair e e, Primrec₂.natPair.to_comp.comp Computable.id Computable.id,
      fun e => ?_⟩
    simp [jumpSet, univREIn]
  exact (rePredIn_univREIn B).of_manyOneReducible hdiag

/-- For any predicate oracle `B`, `jumpSet (charPart B)` is many-one complete for
`REPredIn (charPart B)`. -/
theorem rePredIn_iff_manyOne_jumpSet {B P : ℕ → Prop} :
    REPredIn (charPart B) P ↔ P ≤₀ jumpSet (charPart B) := by
  constructor
  · intro hP
    obtain ⟨c, hc⟩ := rePredIn_iff_exists_code.1 hP
    let u : ℕ → OracleCode := fun x => OracleCode.comp c (OracleCode.const x)
    let f : ℕ → ℕ := fun x => encode (u x)
    have hf : Primrec f :=
      Primrec.encode.comp <|
        OracleCode.primrec₂_comp.comp (Primrec.const c) OracleCode.primrec_const
    refine ⟨f, hf.to_comp, fun x => ?_⟩
    rw [hc x]
    unfold jumpSet
    simp only [f, Denumerable.ofNat_encode, u, evalOracle, evalOracle_const]
    have hbind : (Part.some x).bind (fun z => evalOracle (charPart B) c z) =
        evalOracle (charPart B) c x := by
      ext y; simp
    exact Iff.of_eq (congrArg Part.Dom hbind).symm
  · intro hm
    exact (rePredIn_jumpSet B).of_manyOneReducible hm

theorem manyOneReducible_imp_charPart_turingReducible {P Q : ℕ → Prop} (hm : P ≤₀ Q) :
    charPart P ≤ᵀ charPart Q := by
  rcases hm with ⟨f, hf, hiff⟩
  rw [TuringReducible, RecursiveIn.iff_nat]
  refine ((Nat.RecursiveIn.oracle _ (Set.mem_singleton _)).comp
    (nat_recursiveIn_of_computable hf)).of_eq fun x => ?_
  rw [part_some_bind_pfun]
  unfold charPart
  by_cases hPx : P x
  · simp [hPx, (hiff x).1 hPx]
  · have hnq : ¬ Q (f x) := fun hq => hPx ((hiff x).2 hq)
    simp [hPx, hnq]

theorem charPart_not_turingReducible (P : ℕ → Prop) :
    charPart (fun x => ¬ P x) ≤ᵀ charPart P := by
  rw [TuringReducible, RecursiveIn.iff_nat]
  have hflip : Primrec (fun v : ℕ => 1 - v) := Primrec.nat_sub.comp (Primrec.const 1) Primrec.id
  refine ((nat_recursiveIn_of_primrec hflip).comp
    (Nat.RecursiveIn.oracle _ (Set.mem_singleton _))).of_eq fun x => ?_
  unfold charPart
  by_cases hPx : P x
  · simp [hPx]
  · simp [hPx]

theorem rePredIn_of_exists_turingReducible {B P Q : ℕ → Prop}
    (hQ : charPart Q ≤ᵀ charPart B) (hPQ : ∀ x, P x ↔ ∃ y, Q (Nat.pair x y)) :
    REPredIn (charPart B) P := by
  rw [TuringReducible, RecursiveIn.iff_nat] at hQ
  have hflip : Primrec (fun v : ℕ => 1 - v) := Primrec.nat_sub.comp (Primrec.const 1) Primrec.id
  have hinv : Nat.RecursiveIn {charPart B} (fun p => (charPart Q p).map fun v => 1 - v) :=
    ((nat_recursiveIn_of_primrec hflip).comp hQ).of_eq fun p => by
      ext z
      change z ∈ (charPart Q p).bind (fun v => Part.some (1 - v)) ↔ _
      simp [Part.mem_bind_iff, Part.mem_map_iff, eq_comm]
  have hrf : Nat.RecursiveIn {charPart B}
      (fun x => Nat.rfind fun y => (fun v => v = 0) <$> ((charPart Q (Nat.pair x y)).map fun v => 1 - v)) :=
    (Nat.RecursiveIn.rfind hinv).of_eq fun x => by simp
  refine ⟨_, RecursiveIn.iff_nat.2 hrf, fun x => ?_⟩
  rw [hPQ x, rfind_zero_dom_iff (f := fun y => (charPart Q (Nat.pair x y)).map fun v => 1 - v)]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_, fun m _ => ?_⟩
    · simp only [Part.mem_map_iff]
      exact ⟨1, one_mem_charPart hy, rfl⟩
    · simp only [Part.dom_iff_mem, Part.mem_map_iff]
      by_cases hQm : Q (Nat.pair x m)
      · exact ⟨0, 1, one_mem_charPart hQm, rfl⟩
      · exact ⟨1, 0, zero_mem_charPart hQm, rfl⟩
  · rintro ⟨y, hy, _⟩
    simp only [Part.mem_map_iff] at hy
    rcases hy with ⟨v, hv, hv0⟩
    rcases mem_charPart_iff.1 hv with ⟨hQy, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨y, hQy⟩
    · omega

/-- **Relativized Post's Complement Theorem**: a predicate `P` is computable in `B` if and only if
both `P` and `¬ P` are computably enumerable in `B`. -/
theorem charPart_turingReducible_iff_rePredIn_and_compl {B P : ℕ → Prop} :
    charPart P ≤ᵀ charPart B ↔ REPredIn (charPart B) P ∧ REPredIn (charPart B) (fun x => ¬ P x) := by
  constructor
  · intro h
    refine ⟨rePredIn_of_exists_turingReducible (Q := fun p => P p.unpair.1) ?_ (fun x => by simp),
            rePredIn_of_exists_turingReducible (Q := fun p => ¬ P p.unpair.1) ?_ (fun x => by simp)⟩
    · exact (manyOneReducible_imp_charPart_turingReducible
        ⟨fun p => p.unpair.1, Primrec.fst.to_comp.comp Primrec.unpair.to_comp, fun _ => Iff.rfl⟩).trans h
    · exact (manyOneReducible_imp_charPart_turingReducible
        ⟨fun p => p.unpair.1, Primrec.fst.to_comp.comp Primrec.unpair.to_comp, fun _ => Iff.rfl⟩).trans
        ((charPart_not_turingReducible P).trans h)
  · rintro ⟨hP, hnP⟩
    obtain ⟨c₁, hc₁⟩ := rePredIn_iff_exists_code.1 hP
    obtain ⟨c₂, hc₂⟩ := rePredIn_iff_exists_code.1 hnP
    let check : ℕ → ℕ → ℕ → Bool := fun x k mask =>
      (evalnBitmask k mask c₁ x).isSome || (evalnBitmask k mask c₂ x).isSome
    have hcheck_prim : Primrec (fun q : (ℕ × ℕ) × ℕ => check q.1.1 q.1.2 q.2) := by
      have h1 : Primrec (fun q : (ℕ × ℕ) × ℕ => (evalnBitmask q.1.2 q.2 c₁ q.1.1).isSome) :=
        Primrec.option_isSome.comp <|
          primrec_evalnBitmask.comp
            ((((Primrec.snd.comp Primrec.fst).pair Primrec.snd).pair (Primrec.const c₁)).pair
              (Primrec.fst.comp Primrec.fst))
      have h2 : Primrec (fun q : (ℕ × ℕ) × ℕ => (evalnBitmask q.1.2 q.2 c₂ q.1.1).isSome) :=
        Primrec.option_isSome.comp <|
          primrec_evalnBitmask.comp
            ((((Primrec.snd.comp Primrec.fst).pair Primrec.snd).pair (Primrec.const c₂)).pair
              (Primrec.fst.comp Primrec.fst))
      exact (Primrec.cond h1 (Primrec.const true) h2).of_eq fun q => by
        dsimp only [check]
        cases (evalnBitmask q.1.2 q.2 c₁ q.1.1).isSome <;> rfl
    have hpm : Nat.RecursiveIn {charPart B} (fun p => Part.some (prefixMask B p.unpair.2)) :=
      ((RecursiveIn.iff_nat.1 (prefixMask_turingReducible B)).comp Nat.RecursiveIn.right).of_eq
        fun p => part_some_bind_eq _ _
    have hflag_prim : Primrec (fun r : ℕ =>
        if check r.unpair.1.unpair.1 r.unpair.1.unpair.2 r.unpair.2 then 0 else 1) :=
      (Primrec.cond
        (hcheck_prim.comp
          (((Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.fst.comp Primrec.unpair).pair
              (Primrec.snd.comp <| Primrec.unpair.comp <| Primrec.fst.comp Primrec.unpair)).pair
            (Primrec.snd.comp Primrec.unpair)))
        (Primrec.const 0) (Primrec.const 1)).of_eq fun _ => by simp [Bool.cond_eq_ite]
    have hflag : Nat.RecursiveIn {charPart B} (fun p =>
        Part.some (if check p.unpair.1 p.unpair.2 (prefixMask B p.unpair.2) then 0 else 1)) := by
      have hid : Nat.RecursiveIn {charPart B} (fun p => Part.some p) :=
        nat_recursiveIn_of_primrec Primrec.id
      refine ((nat_recursiveIn_of_primrec hflag_prim).comp (hid.pair hpm)).of_eq fun p => ?_
      ext y
      change y ∈ (Nat.pair <$> Part.some p <*> Part.some (prefixMask B p.unpair.2)).bind _ ↔ _
      simp [Seq.seq, Part.map_eq_map]
    have hfind : Nat.RecursiveIn {charPart B} (fun x =>
        Nat.rfind fun k => (fun z => z = 0) <$>
          Part.some (if check x k (prefixMask B k) then 0 else 1)) :=
      (Nat.RecursiveIn.rfind hflag).of_eq fun x => by simp
    -- Given `(x, k)` from `hfind`, return `1` if `evalnBitmask k (prefixMask B k) c₁ x` isSome else `0`.
    have hout_prim : Primrec (fun r : ℕ =>
        if (evalnBitmask r.unpair.1.unpair.2 r.unpair.2 c₁ r.unpair.1.unpair.1).isSome then 1 else 0) :=
      (Primrec.cond
        (Primrec.option_isSome.comp <|
          primrec_evalnBitmask.comp
            ((((Primrec.snd.comp <| Primrec.unpair.comp <| Primrec.fst.comp Primrec.unpair).pair
                (Primrec.snd.comp Primrec.unpair)).pair (Primrec.const c₁)).pair
              (Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.fst.comp Primrec.unpair)))
        (Primrec.const 1) (Primrec.const 0)).of_eq fun _ => by simp [Bool.cond_eq_ite]
    have heval : Nat.RecursiveIn {charPart B} (fun p =>
        Part.some (if (evalnBitmask p.unpair.2 (prefixMask B p.unpair.2) c₁ p.unpair.1).isSome then 1 else 0)) := by
      have hid : Nat.RecursiveIn {charPart B} (fun p => Part.some p) :=
        nat_recursiveIn_of_primrec Primrec.id
      refine ((nat_recursiveIn_of_primrec hout_prim).comp (hid.pair hpm)).of_eq fun p => ?_
      ext y
      change y ∈ (Nat.pair <$> Part.some p <*> Part.some (prefixMask B p.unpair.2)).bind _ ↔ _
      simp [Seq.seq, Part.map_eq_map]
    rw [TuringReducible, RecursiveIn.iff_nat]
    have hid : Nat.RecursiveIn {charPart B} (fun x => Part.some x) :=
      nat_recursiveIn_of_primrec Primrec.id
    refine (heval.comp (hid.pair hfind)).of_eq fun x => ?_
    -- Show `hfind x` halts at some `k` and `heval (Nat.pair x k) = charPart P x`
    have hex : ∃ k, check x k (prefixMask B k) = true := by
      by_cases hPx : P x
      · have hd := (hc₁ x).1 hPx
        have h1 : ∃ k, (evalnBitmask k (prefixMask B k) c₁ x).isSome = true := by
          have := (univREIn_iff_exists_evalnBitmask B (encode c₁) x).1
          simp only [univREIn, Denumerable.ofNat_encode] at this
          exact this hd
        obtain ⟨k, hk⟩ := h1
        exact ⟨k, by simp [check, hk]⟩
      · have hd := (hc₂ x).1 hPx
        have h2 : ∃ k, (evalnBitmask k (prefixMask B k) c₂ x).isSome = true := by
          have := (univREIn_iff_exists_evalnBitmask B (encode c₂) x).1
          simp only [univREIn, Denumerable.ofNat_encode] at this
          exact this hd
        obtain ⟨k, hk⟩ := h2
        exact ⟨k, by simp [check, hk]⟩
    have hdom_find : (Nat.rfind (p := fun k => (fun z => decide (z = 0)) <$>
        Part.some (if check x k (prefixMask B k) then 0 else 1))).Dom := by
      rw [rfind_zero_dom_iff (f := fun k => Part.some (if check x k (prefixMask B k) then 0 else 1))]
      obtain ⟨k, hk⟩ := hex
      exact ⟨k, by simp [hk], fun _ _ => trivial⟩
    obtain ⟨k, hk⟩ := Part.dom_iff_mem.1 hdom_find
    have hk_true : check x k (prefixMask B k) = true := by
      have hspec := (Nat.mem_rfind (p := fun k => (fun z => decide (z = 0)) <$>
        Part.some (if check x k (prefixMask B k) then 0 else 1)).1 hk).1
      simp only [Part.map_eq_map, Part.map_some, Part.mem_some_iff] at hspec
      by_cases hc : check x k (prefixMask B k) = true
      · exact hc
      · simp [hc] at hspec
    have hk_eq : (Nat.rfind fun k => (fun z => z = 0) <$>
        Part.some (if check x k (prefixMask B k) then 0 else 1)) = Part.some k :=
      Part.eq_some_iff.2 hk
    ext v
    change v ∈ (Nat.pair <$> Part.some x <*> _).bind _ ↔ v ∈ charPart P x
    rw [hk_eq]
    simp only [Seq.seq, Part.map_eq_map, Part.map_some, Part.bind_some, Nat.unpair_pair,
      Part.mem_some_iff, mem_charPart_iff]
    by_cases h1 : (evalnBitmask k (prefixMask B k) c₁ x).isSome = true
    · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h1
      have hPx : P x := (hc₁ x).2 (Part.dom_iff_mem.2
        ⟨y, evalnBitmask_sound_charPart (fun q hq => testBit_prefixMask B hq) hy⟩)
      simp [h1, hPx]
    · have h2 : (evalnBitmask k (prefixMask B k) c₂ x).isSome = true := by
        simp [check, h1] at hk_true
        exact hk_true
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h2
      have hnPx : ¬ P x := (hc₂ x).2 (Part.dom_iff_mem.2
        ⟨y, evalnBitmask_sound_charPart (fun q hq => testBit_prefixMask B hq) hy⟩)
      simp [h1, hnPx]

/-! ### Upper-bound step: `REPredIn (charPart B)` from `IsSigma0 n B` lands in `Σ⁰_{n+1}` -/

theorem isSigma0_succ_of_rePredIn {n : ℕ} {B P : ℕ → Prop}
    (hB : IsSigma0 n B) (hP : REPredIn (charPart B) P) :
    IsSigma0 (n + 1) P := by
  obtain ⟨c, hc⟩ := rePredIn_iff_exists_code.1 hP
  have hchar : ∀ x, P x ↔ ∃ w : ℕ,
      (evalnBitmask w.unpair.1 w.unpair.2 c x).isSome = true ∧
      (∀ q < w.unpair.1, w.unpair.2.testBit q = true → B q) ∧
      (∀ q < w.unpair.1, w.unpair.2.testBit q = false → ¬ B q) := by
    intro x
    rw [hc x, Part.dom_iff_mem]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨k, mask, hagree, hmem⟩ := evalOracle_charPart_iff_exists_evalnBitmask.1 hy
      refine ⟨Nat.pair k mask, ?_, ?_, ?_⟩
      · simp only [Nat.unpair_pair]
        exact Option.isSome_iff_exists.2 ⟨y, hmem⟩
      · intro q hq htb
        simp only [Nat.unpair_pair] at hq htb
        exact (hagree q hq).1 htb
      · intro q hq htb hBq
        simp only [Nat.unpair_pair] at hq htb
        have ht := (hagree q hq).2 hBq
        rw [htb] at ht
        exact Bool.false_ne_true ht
    · rintro ⟨w, hsome, hpos, hneg⟩
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hsome
      refine ⟨y, evalnBitmask_sound_charPart (fun q hq => ?_) hy⟩
      constructor
      · exact hpos q hq
      · intro hBq
        cases htb : w.unpair.2.testBit q
        · exact absurd hBq (hneg q hq htb)
        · rfl
  have hEvalComp : ComputablePred (fun p : ℕ =>
      (evalnBitmask p.unpair.2.unpair.1 p.unpair.2.unpair.2 c p.unpair.1).isSome = true) := by
    have hp : Primrec (fun p : ℕ =>
        (evalnBitmask p.unpair.2.unpair.1 p.unpair.2.unpair.2 c p.unpair.1).isSome) :=
      Primrec.option_isSome.comp <|
        primrec_evalnBitmask.comp
          ((((Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.snd.comp Primrec.unpair).pair
              (Primrec.snd.comp <| Primrec.unpair.comp <| Primrec.snd.comp Primrec.unpair)).pair
            (Primrec.const c)).pair
            (Primrec.fst.comp Primrec.unpair))
    exact (Primrec.eq.comp hp (Primrec.const true)).computablePred
  -- `PosCond w ↔ ∀ q < w.unpair.1, w.unpair.2.testBit q = true → B q` is `IsSigma0 n`
  have hPos : IsSigma0 n (fun w : ℕ => ∀ q < w.unpair.1, w.unpair.2.testBit q = true → B q) := by
    have hbitF : ComputablePred (fun r : ℕ => r.unpair.1.testBit r.unpair.2 ≠ true) :=
      (PrimrecPred.not (Primrec.eq.comp
        (primrec₂_testBit.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair))
        (Primrec.const true))).computablePred
    have hbody : IsSigma0 n (fun r : ℕ => r.unpair.1.testBit r.unpair.2 = true → B r.unpair.2) :=
      ((IsSigma0.of_computable hbitF).or
        (hB.comp_computable (Primrec.snd.to_comp.comp Primrec.unpair.to_comp))).of_eq
        fun r => by tauto
    have hbd := hbody.bounded_forall
    have hswap : Computable (fun w : ℕ => Nat.pair w.unpair.2 w.unpair.1) :=
      Primrec₂.natPair.to_comp.comp
        (Primrec.snd.to_comp.comp Primrec.unpair.to_comp)
        (Primrec.fst.to_comp.comp Primrec.unpair.to_comp)
    exact (hbd.comp_computable hswap).of_eq fun w => by simp
  -- `NegCond w ↔ ∀ q < w.unpair.1, w.unpair.2.testBit q = false → ¬ B q` is `IsPi0 n`
  have hNeg : IsPi0 n (fun w : ℕ => ∀ q < w.unpair.1, w.unpair.2.testBit q = false → ¬ B q) := by
    have hbitT : ComputablePred (fun r : ℕ => r.unpair.1.testBit r.unpair.2 ≠ false) :=
      (PrimrecPred.not (Primrec.eq.comp
        (primrec₂_testBit.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair))
        (Primrec.const false))).computablePred
    have hbody : IsPi0 n (fun r : ℕ => r.unpair.1.testBit r.unpair.2 = false → ¬ B r.unpair.2) :=
      ((IsPi0.of_computable hbitT).or
        (hB.not.comp_computable (Primrec.snd.to_comp.comp Primrec.unpair.to_comp))).of_eq
        fun r => by tauto
    have hbd := hbody.bounded_forall
    have hswap : Computable (fun w : ℕ => Nat.pair w.unpair.2 w.unpair.1) :=
      Primrec₂.natPair.to_comp.comp
        (Primrec.snd.to_comp.comp Primrec.unpair.to_comp)
        (Primrec.fst.to_comp.comp Primrec.unpair.to_comp)
    exact (hbd.comp_computable hswap).of_eq fun w => by simp
  cases n with
  | zero =>
    have hPosPi : IsPi0 0 (fun w : ℕ => ∀ q < w.unpair.1, w.unpair.2.testBit q = true → B q) := hPos
    have hMat : IsPi0 0 (fun p : ℕ =>
        (evalnBitmask p.unpair.2.unpair.1 p.unpair.2.unpair.2 c p.unpair.1).isSome = true ∧
        (∀ q < p.unpair.2.unpair.1, p.unpair.2.unpair.2.testBit q = true → B q) ∧
        (∀ q < p.unpair.2.unpair.1, p.unpair.2.unpair.2.testBit q = false → ¬ B q)) :=
      (IsPi0.of_computable hEvalComp).and
        ((hPosPi.comp_computable (Primrec.snd.to_comp.comp Primrec.unpair.to_comp)).and
          (hNeg.comp_computable (Primrec.snd.to_comp.comp Primrec.unpair.to_comp)))
    exact ⟨_, hMat, fun x => by simpa using hchar x⟩
  | succ m =>
    rcases hPos with ⟨R, hR, hPosR⟩
    let fst1 : ℕ → ℕ := fun p => Nat.pair p.unpair.1 p.unpair.2.unpair.1
    have hfst1 : Computable fst1 :=
      Primrec₂.natPair.to_comp.comp
        (Primrec.fst.to_comp.comp Primrec.unpair.to_comp)
        (Primrec.fst.to_comp.comp <| Primrec.unpair.to_comp.comp <|
          Primrec.snd.to_comp.comp Primrec.unpair.to_comp)
    let sndW : ℕ → ℕ := fun p => p.unpair.2.unpair.1
    have hsndW : Computable sndW :=
      Primrec.fst.to_comp.comp <| Primrec.unpair.to_comp.comp <|
        Primrec.snd.to_comp.comp Primrec.unpair.to_comp
    have hMat : IsPi0 (m + 1) (fun p : ℕ =>
        (evalnBitmask p.unpair.2.unpair.1.unpair.1 p.unpair.2.unpair.1.unpair.2 c p.unpair.1).isSome = true ∧
        R p.unpair.2 ∧
        (∀ q < p.unpair.2.unpair.1.unpair.1, p.unpair.2.unpair.1.unpair.2.testBit q = false → ¬ B q)) :=
      (((IsPi0.of_computable hEvalComp).comp_computable hfst1).of_eq (fun p => by simp [fst1])).and
        (((hR.mono_succ).comp_computable (Primrec.snd.to_comp.comp Primrec.unpair.to_comp)).and
          (hNeg.comp_computable hsndW))
    refine ⟨_, hMat, fun x => ?_⟩
    rw [hchar x]
    constructor
    · rintro ⟨w, h1, h2, h3⟩
      obtain ⟨u, hu⟩ := (hPosR w).1 h2
      exact ⟨Nat.pair w u, by simpa using And.intro h1 (And.intro hu h3)⟩
    · rintro ⟨wu, h1, h2, h3⟩
      simp only [Nat.unpair_pair] at h1 h2 h3
      exact ⟨wu.unpair.1, h1, (hPosR wu.unpair.1).2 ⟨wu.unpair.2, by simpa using h2⟩, h3⟩

/-! ### Post's Theorem (Soare Ch. IV, Theorem 4.3.2) -/

private theorem post_theorem_aux :
    ∀ n : ℕ,
      IsSigma0 n (emptyJumpSet n) ∧
      (∀ P, IsSigma0 (n + 1) P ↔ REPredIn (charPart (emptyJumpSet n)) P) ∧
      (∀ P, IsDelta0 (n + 1) P ↔ charPart P ≤ᵀ charPart (emptyJumpSet n))
  | 0 => by
    have h0 : IsSigma0 0 (emptyJumpSet 0) := by
      have : ComputablePred (fun _ : ℕ => False) :=
        ComputablePred.computable_iff.2 ⟨fun _ => false, Computable.const false, by funext _; simp⟩
      exact this
    have hSig : ∀ P, IsSigma0 1 P ↔ REPredIn (charPart (emptyJumpSet 0)) P := by
      intro P
      rw [isSigma0_one_iff_rePred, charPart_emptyJumpSet_zero, rePredIn_zero_iff_rePred]
    have hDel : ∀ P, IsDelta0 1 P ↔ charPart P ≤ᵀ charPart (emptyJumpSet 0) := by
      intro P
      rw [IsDelta0, isPi0_iff_isSigma0_not, hSig, hSig,
        ← charPart_turingReducible_iff_rePredIn_and_compl]
    exact ⟨h0, hSig, hDel⟩
  | n + 1 => by
    obtain ⟨_, ihSig, _⟩ := post_theorem_aux n
    have hEmpty : IsSigma0 (n + 1) (emptyJumpSet (n + 1)) :=
      (ihSig (emptyJumpSet (n + 1))).2 (rePredIn_jumpSet (emptyJumpSet n))
    have hSig : ∀ P, IsSigma0 (n + 2) P ↔ REPredIn (charPart (emptyJumpSet (n + 1))) P := by
      intro P
      constructor
      · rintro ⟨Q, hQ, hPQ⟩
        have hQnot : IsSigma0 (n + 1) (fun z => ¬ Q z) := hQ.not
        have hREnot : REPredIn (charPart (emptyJumpSet n)) (fun z => ¬ Q z) :=
          (ihSig _).1 hQnot
        have hm : (fun z => ¬ Q z) ≤₀ emptyJumpSet (n + 1) :=
          rePredIn_iff_manyOne_jumpSet.1 hREnot
        have hTnot : charPart (fun z => ¬ Q z) ≤ᵀ charPart (emptyJumpSet (n + 1)) :=
          manyOneReducible_imp_charPart_turingReducible hm
        have hTQ : charPart Q ≤ᵀ charPart (emptyJumpSet (n + 1)) := by
          have hnn : charPart Q = charPart (fun z => ¬ ¬ Q z) := by
            congr 1; funext z; exact propext not_not.symm
          rw [hnn]
          exact (charPart_not_turingReducible (fun z => ¬ Q z)).trans hTnot
        exact rePredIn_of_exists_turingReducible hTQ hPQ
      · intro hRE
        exact isSigma0_succ_of_rePredIn hEmpty hRE
    have hDel : ∀ P, IsDelta0 (n + 2) P ↔ charPart P ≤ᵀ charPart (emptyJumpSet (n + 1)) := by
      intro P
      rw [IsDelta0, isPi0_iff_isSigma0_not, hSig, hSig,
        ← charPart_turingReducible_iff_rePredIn_and_compl]
    exact ⟨hEmpty, hSig, hDel⟩

/-- **Post's Theorem (Part 1)**: `∅^{(n)}` is `Σ⁰_n` for every `n : ℕ`. -/
theorem post_emptyJumpSet_isSigma0 (n : ℕ) : IsSigma0 n (emptyJumpSet n) :=
  (post_theorem_aux n).1

/-- **Post's Theorem (Part 2)**: a predicate `P` is `Σ⁰_{n+1}` if and only if `P` is computably
enumerable relative to `∅^{(n)}`. -/
theorem post_sigma0_iff_rePredIn (n : ℕ) (P : ℕ → Prop) :
    IsSigma0 (n + 1) P ↔ REPredIn (charPart (emptyJumpSet n)) P :=
  (post_theorem_aux n).2.1 P

/-- **Post's Theorem (Part 2, dual)**: a predicate `P` is `Π⁰_{n+1}` if and only if `¬ P` is
computably enumerable relative to `∅^{(n)}`. -/
theorem post_pi0_iff_coREPredIn (n : ℕ) (P : ℕ → Prop) :
    IsPi0 (n + 1) P ↔ REPredIn (charPart (emptyJumpSet n)) (fun x => ¬ P x) :=
  isPi0_iff_isSigma0_not.trans (post_sigma0_iff_rePredIn n _)

/-- **Post's Theorem (Part 3)**: a predicate `P` is `Δ⁰_{n+1}` if and only if `P ≤_T ∅^{(n)}`. -/
theorem post_delta0_iff_turingReducible (n : ℕ) (P : ℕ → Prop) :
    IsDelta0 (n + 1) P ↔ charPart P ≤ᵀ charPart (emptyJumpSet n) :=
  (post_theorem_aux n).2.2 P

/-- **Post's Theorem (Part 4, `Σ⁰_{n+1}` characterization via `≤_m`)**: a predicate `P` is
`Σ⁰_{n+1}` if and only if `P ≤_m ∅^{(n+1)}`. -/
theorem post_sigma0_iff_manyOne_emptyJumpSet (n : ℕ) (P : ℕ → Prop) :
    IsSigma0 (n + 1) P ↔ P ≤₀ emptyJumpSet (n + 1) :=
  (post_sigma0_iff_rePredIn n P).trans rePredIn_iff_manyOne_jumpSet

/-- **Post's Theorem (Part 4, completeness)**: for every `n`, `∅^{(n+1)}` is `Σ⁰_{n+1}`-complete
under many-one reducibility (`≤₀`). -/
theorem post_emptyJumpSet_complete (n : ℕ) :
    IsSigma0 (n + 1) (emptyJumpSet (n + 1)) ∧
      ∀ P : ℕ → Prop, IsSigma0 (n + 1) P → P ≤₀ emptyJumpSet (n + 1) :=
  ⟨post_emptyJumpSet_isSigma0 (n + 1), fun P hP =>
    (post_sigma0_iff_manyOne_emptyJumpSet n P).1 hP⟩

/-- For every `n`, `∅^{(n+1)}` is not `Π⁰_{n+1}`. -/
theorem post_emptyJumpSet_not_isPi0 (n : ℕ) : ¬ IsPi0 (n + 1) (emptyJumpSet (n + 1)) := by
  intro hPi
  have hDel : IsDelta0 (n + 1) (emptyJumpSet (n + 1)) :=
    ⟨post_emptyJumpSet_isSigma0 (n + 1), hPi⟩
  have hRed : charPart (emptyJumpSet (n + 1)) ≤ᵀ charPart (emptyJumpSet n) :=
    (post_delta0_iff_turingReducible n _).1 hDel
  exact not_turingJump_turingReducible (charPart (emptyJumpSet n)) hRed

/-- For every `n`, the complement of `∅^{(n+1)}` is `Π⁰_{n+1}` but not `Σ⁰_{n+1}`. -/
theorem post_emptyJumpSet_compl_not_isSigma0 (n : ℕ) :
    ¬ IsSigma0 (n + 1) (fun x => ¬ emptyJumpSet (n + 1) x) :=
  fun h => post_emptyJumpSet_not_isPi0 n (isPi0_iff_isSigma0_not.2 h)

/-! ### Universal `Σ⁰_n` / `Π⁰_n` sets and Post's Strict Hierarchy Theorem -/

/-- Canonical universal `Σ⁰_{n+1}` binary relation `U_{n+1}(e, x) ↔ Φ_e^{∅^{(n)}}(x) ↓`. -/
def univSigma0 (n : ℕ) (e x : ℕ) : Prop :=
  univREIn (emptyJumpSet n) e x

theorem univSigma0_isSigma0 (n : ℕ) :
    IsSigma0 (n + 1) (fun p => univSigma0 n p.unpair.1 p.unpair.2) :=
  (post_sigma0_iff_rePredIn n _).2 (rePredIn_univREIn (emptyJumpSet n))

theorem univSigma0_universal (n : ℕ) {P : ℕ → Prop} (hP : IsSigma0 (n + 1) P) :
    ∃ e : ℕ, ∀ x, P x ↔ univSigma0 n e x := by
  obtain ⟨c, hc⟩ := rePredIn_iff_exists_code.1 ((post_sigma0_iff_rePredIn n P).1 hP)
  refine ⟨encode c, fun x => ?_⟩
  simpa [univSigma0, univREIn] using hc x

/-- **Universal `Σ⁰_n` Theorem**: for every `n ≥ 1`, there exists a `Σ⁰_n` binary relation
indexing all `Σ⁰_n` predicates. -/
theorem exists_universal_sigma0 (n : ℕ) (hn : 1 ≤ n) :
    ∃ U : ℕ → ℕ → Prop,
      IsSigma0 n (fun p => U p.unpair.1 p.unpair.2) ∧
      ∀ P : ℕ → Prop, IsSigma0 n P → ∃ e, ∀ x, P x ↔ U e x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact ⟨univSigma0 m, univSigma0_isSigma0 m, fun _ hP => univSigma0_universal m hP⟩

/-- **Universal `Π⁰_n` Theorem**: for every `n ≥ 1`, there exists a `Π⁰_n` binary relation
indexing all `Π⁰_n` predicates. -/
theorem exists_universal_pi0 (n : ℕ) (hn : 1 ≤ n) :
    ∃ U : ℕ → ℕ → Prop,
      IsPi0 n (fun p => U p.unpair.1 p.unpair.2) ∧
      ∀ P : ℕ → Prop, IsPi0 n P → ∃ e, ∀ x, P x ↔ U e x := by
  obtain ⟨U, hU, hUniv⟩ := exists_universal_sigma0 n hn
  refine ⟨fun e x => ¬ U e x, hU.not, fun P hP => ?_⟩
  obtain ⟨e, he⟩ := hUniv (fun x => ¬ P x) hP.not
  exact ⟨e, fun x => by
    have := not_congr (he x)
    simpa using this⟩

/-- For every `n ≥ 1`, there exists a `Σ⁰_n` predicate that is not `Π⁰_n`. -/
theorem exists_sigma0_not_pi0 (n : ℕ) (hn : 1 ≤ n) :
    ∃ P : ℕ → Prop, IsSigma0 n P ∧ ¬ IsPi0 n P := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact ⟨emptyJumpSet (m + 1), post_emptyJumpSet_isSigma0 (m + 1), post_emptyJumpSet_not_isPi0 m⟩

/-- For every `n ≥ 1`, there exists a `Π⁰_n` predicate that is not `Σ⁰_n`. -/
theorem exists_pi0_not_sigma0 (n : ℕ) (hn : 1 ≤ n) :
    ∃ P : ℕ → Prop, IsPi0 n P ∧ ¬ IsSigma0 n P := by
  obtain ⟨P, hS, hnP⟩ := exists_sigma0_not_pi0 n hn
  exact ⟨fun x => ¬ P x, hS.not, fun h => hnP (isPi0_iff_isSigma0_not.2 h)⟩

/-- For every `n ≥ 1`, `Δ⁰_n ⊊ Σ⁰_n`. -/
theorem exists_sigma0_not_delta0 (n : ℕ) (hn : 1 ≤ n) :
    ∃ P : ℕ → Prop, IsSigma0 n P ∧ ¬ IsDelta0 n P := by
  obtain ⟨P, hS, hnP⟩ := exists_sigma0_not_pi0 n hn
  exact ⟨P, hS, fun h => hnP h.2⟩

/-- For every `n ≥ 1`, `Δ⁰_n ⊊ Π⁰_n`. -/
theorem exists_pi0_not_delta0 (n : ℕ) (hn : 1 ≤ n) :
    ∃ P : ℕ → Prop, IsPi0 n P ∧ ¬ IsDelta0 n P := by
  obtain ⟨P, hP, hnS⟩ := exists_pi0_not_sigma0 n hn
  exact ⟨P, hP, fun h => hnS h.1⟩

/-- For every `n ≥ 1`, `Σ⁰_n ⊊ Δ⁰_{n+1}`. -/
theorem exists_delta0_succ_not_sigma0 (n : ℕ) (hn : 1 ≤ n) :
    ∃ P : ℕ → Prop, IsDelta0 (n + 1) P ∧ ¬ IsSigma0 n P := by
  obtain ⟨P, hP, hnS⟩ := exists_pi0_not_sigma0 n hn
  exact ⟨P, hP.to_isDelta0_succ, hnS⟩

/-- For every `n ≥ 1`, `Π⁰_n ⊊ Δ⁰_{n+1}`. -/
theorem exists_delta0_succ_not_pi0 (n : ℕ) (hn : 1 ≤ n) :
    ∃ P : ℕ → Prop, IsDelta0 (n + 1) P ∧ ¬ IsPi0 n P := by
  obtain ⟨P, hS, hnP⟩ := exists_sigma0_not_pi0 n hn
  exact ⟨P, hS.to_isDelta0_succ, hnP⟩

/-- **Post's Strict Hierarchy Theorem**: for every `n ≥ 1`, all strict inclusions
`Δ⁰_n ⊊ Σ⁰_n ⊊ Δ⁰_{n+1}`, `Δ⁰_n ⊊ Π⁰_n ⊊ Δ⁰_{n+1}`, and `Σ⁰_n ≠ Π⁰_n` hold. -/
theorem arithmetical_hierarchy_strict (n : ℕ) (hn : 1 ≤ n) :
    (∃ P, IsSigma0 n P ∧ ¬ IsDelta0 n P) ∧
    (∃ P, IsPi0 n P ∧ ¬ IsDelta0 n P) ∧
    (∃ P, IsDelta0 (n + 1) P ∧ ¬ IsSigma0 n P) ∧
    (∃ P, IsDelta0 (n + 1) P ∧ ¬ IsPi0 n P) ∧
    (IsSigma0 n ≠ IsPi0 n) := by
  refine ⟨exists_sigma0_not_delta0 n hn,
    exists_pi0_not_delta0 n hn,
    exists_delta0_succ_not_sigma0 n hn,
    exists_delta0_succ_not_pi0 n hn, ?_⟩
  intro heq
  obtain ⟨P, hS, hnP⟩ := exists_sigma0_not_pi0 n hn
  exact hnP (heq ▸ hS)

end TruthMines.Core.Computability.ArithmeticalHierarchy
