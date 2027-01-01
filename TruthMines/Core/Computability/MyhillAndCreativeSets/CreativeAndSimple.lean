/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Computability.Halting
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.Set.Finite.Basic
public import TruthMines.Core.Computability.MyhillAndCreativeSets.MyhillIsomorphism

/-!
# Creative, Productive, Immune, and Simple Sets

This module formalizes Post's program on strong reducibilities and Myhill's characterization
of creative sets:

1. **Standard indexing of r.e. sets and the halting set** (`reSet`, `rePred_iff_exists_reSet`,
   `haltingSet`, `oneOneReducible_haltingSet`, `fixed_point_param`): canonical enumeration
   `W_e = dom(φ_e)` built directly on Mathlib's `Nat.Partrec.Code`, together with the
   parameterized Kleene recursion theorem.
2. **Productive and creative sets** (`IsProductive`, `IsCompletelyProductive`, `IsCreative`):
   equivalence of productivity and complete productivity (`isProductive_iff_isCompletelyProductive`),
   upward transfer along many-one reductions (`IsProductive.of_manyOneReducible`), and
   `≤₁`-universality of sets with productive complements (`oneOneReducible_of_isProductive_not`).
3. **Myhill's Theorem (1955)** (`isCreative_tfae`, `isCreative_iff_isManyOneCompleteRE`,
   `isCreative_iff_isOneOneCompleteRE`, `isCreative_iff_recursivelyIsomorphic_haltingSet`):
   for any `A : ℕ → Prop`, creativity, `≤_m`-completeness among r.e. sets, `≤_1`-completeness
   among r.e. sets, and recursive isomorphism to the halting set `K` are all equivalent.
4. **Post's Simple Set Theorem (1944)** (`IsImmune`, `IsSimple`, `postSimple`,
   `isSimple_postSimple`, `exists_simple_set`, `IsSimple.not_computablePred`,
   `IsSimple.not_isCreative`, `exists_re_not_computable_not_manyOneComplete`): unconditional
   existence of a simple r.e. set, separating non-computable r.e. sets into strictly distinct
   many-one degrees.

## References

- E. L. Post, *Recursively enumerable sets of positive integers and their decision problems*,
  Bull. Amer. Math. Soc. 50 (1944), 284–316.
- J. Myhill, *Creative sets*, Z. Math. Logik Grundlag. Math. 1 (1955), 97–108.
- H. Rogers, Jr., *Theory of Recursive Functions and Effective Computability*,
  McGraw-Hill, 1967, Chapters 7 and 8.
- P. Odifreddi, *Classical Recursion Theory*, Vol. I, North-Holland, 1989, Chapter III.
- R. I. Soare, *Turing Computability: Theory and Applications*, Springer, 2016, Chapters 2 and 5.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Computability.MyhillAndCreativeSets

open Function Denumerable Nat.Partrec

/-! ### Standard Enumeration of R.E. Sets and Basic Helpers -/

/-- The `e`-th recursively enumerable subset of `ℕ`, defined as the domain of the `e`-th
partial computable function `W_e = dom(φ_e)`. -/
def reSet (e : ℕ) : ℕ → Prop :=
  fun x => (Code.eval (ofNat Code e) x).Dom

/-- The canonical diagonal halting set `K = {e : ℕ | e ∈ W_e}`. -/
def haltingSet : ℕ → Prop :=
  fun e => reSet e e

theorem rePred_comp_computable {α β : Type*} [Primcodable α] [Primcodable β]
    {q : β → Prop} {f : α → β} (hq : REPred q) (hf : Computable f) :
    REPred (fun a => q (f a)) :=
  hq.comp hf

theorem rePred_of_manyOneReducible {α β : Type*} [Primcodable α] [Primcodable β]
    {p : α → Prop} {q : β → Prop} (hpq : p ≤₀ q) (hq : REPred q) : REPred p := by
  rcases hpq with ⟨f, hf, hiff⟩
  exact (rePred_comp_computable hq hf).of_eq fun a => (hiff a).symm

theorem rePred_iff_exists_partrec_nat {A : ℕ → Prop} :
    REPred A ↔ ∃ f : ℕ →. ℕ, Nat.Partrec f ∧ ∀ x, A x ↔ (f x).Dom := by
  constructor
  · intro hA
    have hf : Partrec (fun x : ℕ => (Part.assert (A x) fun _ => Part.some ()).map (fun _ => (0 : ℕ))) :=
      hA.map (Computable₂.mk (Computable.const 0))
    refine ⟨_, Partrec.nat_iff.mp hf, fun x => ?_⟩
    rw [Part.dom_iff_mem]
    constructor
    · intro hx
      exact ⟨0, by simp [hx]⟩
    · rintro ⟨_, hmem⟩
      simp only [Part.mem_map_iff, Part.mem_assert_iff] at hmem
      rcases hmem with ⟨_, ⟨hx, _⟩, _⟩
      exact hx
  · rintro ⟨f, hf, hiff⟩
    exact (Partrec.nat_iff.mpr hf).dom_re.of_eq fun x => (hiff x).symm

theorem rePred_reSet (e : ℕ) : REPred (reSet e) := by
  have heval : Partrec (fun x : ℕ => Code.eval (ofNat Code e) x) :=
    Code.eval_part.comp (Computable.const (ofNat Code e)) Computable.id
  exact heval.dom_re

theorem rePred_iff_exists_reSet {A : ℕ → Prop} :
    REPred A ↔ ∃ e : ℕ, A = reSet e := by
  constructor
  · intro hA
    rcases rePred_iff_exists_partrec_nat.mp hA with ⟨f, hf, hiff⟩
    rcases Code.exists_code.mp hf with ⟨c, hc⟩
    refine ⟨Encodable.encode c, funext fun x => propext ?_⟩
    simp only [reSet, Denumerable.ofNat_encode, hc]
    exact hiff x
  · rintro ⟨e, rfl⟩
    exact rePred_reSet e

theorem rePred_of_exists_computable_bool {α : Type*} [Primcodable α]
    {P : α → ℕ → Bool} (hP : Computable₂ P) :
    REPred (fun a : α => ∃ n : ℕ, P a n = true) := by
  let Q : α → ℕ →. Bool := fun a n => Part.some (P a n)
  have hQ : Partrec₂ Q := Partrec.to₂ (Partrec.some.comp hP)
  have hr : Partrec (fun a : α => Nat.rfind (Q a)) := Partrec.rfind hQ
  refine hr.dom_re.of_eq fun a => ?_
  rw [Nat.rfind_dom]
  constructor
  · rintro ⟨n, hn, _⟩
    exact ⟨n, by simpa [Q] using hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, by simpa [Q] using hn, fun _ => Part.some_dom _⟩

theorem rePred_haltingSet : REPred haltingSet := by
  have heval : Partrec (fun e : ℕ => Code.eval (ofNat Code e) e) :=
    Code.eval_part.comp (Computable.ofNat Code) Computable.id
  exact heval.dom_re

private lemma computable_curry : Computable (fun p : Code × ℕ => Code.curry p.1 p.2) :=
  Primrec₂.to_comp Code.primrec₂_curry

/-- Effective s-m-n parameterization over any `Primcodable` parameter type `α`. -/
theorem exists_code_param {α : Type*} [Primcodable α] {Φ : α × ℕ →. ℕ} (hΦ : Partrec Φ) :
    ∃ idx : α → Code, Computable idx ∧ ∀ a z, (idx a).eval z = Φ (a, z) := by
  have hu1 : Computable (fun u : ℕ => (Nat.unpair u).1) := Computable.fst.comp Computable.unpair
  have hu2 : Computable (fun u : ℕ => (Nat.unpair u).2) := Computable.snd.comp Computable.unpair
  have hdec : Partrec (fun u : ℕ => (Encodable.decode (α := α) (Nat.unpair u).1 : Part α)) :=
    Computable.ofOption (Computable.decode.comp hu1)
  have hbody : Partrec₂ (fun (u : ℕ) (a : α) => Φ (a, (Nat.unpair u).2)) :=
    Partrec.to₂ (hΦ.comp (Computable.pair Computable.snd (hu2.comp Computable.fst)))
  have hbind : Partrec (fun u : ℕ =>
      (Encodable.decode (α := α) (Nat.unpair u).1 : Part α).bind (fun a => Φ (a, (Nat.unpair u).2))) :=
    Partrec.bind hdec hbody
  rcases Code.exists_code.mp (Partrec.nat_iff.mp hbind) with ⟨c, hc⟩
  let idx : α → Code := fun a => Code.curry c (Encodable.encode a)
  have hidx : Computable idx :=
    computable_curry.comp (Computable.pair (Computable.const c) Computable.encode)
  refine ⟨idx, hidx, fun a z => ?_⟩
  simp [idx, Code.eval_curry, hc, Nat.unpair_pair, Encodable.encodek]

/-- Every recursively enumerable predicate on `ℕ` is one-one reducible to `haltingSet`. -/
theorem oneOneReducible_haltingSet {B : ℕ → Prop} (hB : REPred B) : B ≤₁ haltingSet := by
  rcases rePred_iff_exists_partrec_nat.mp hB with ⟨f, hf, hiff⟩
  have hfn : Partrec (fun u : ℕ => f (Nat.unpair u).1) :=
    (Partrec.nat_iff.mpr hf).comp (Computable.fst.comp Computable.unpair)
  rcases Code.exists_code.mp (Partrec.nat_iff.mp hfn) with ⟨c, hc⟩
  let r : ℕ → ℕ := fun x => Encodable.encode (Code.curry c x)
  have hr_comp : Computable r :=
    Computable.encode.comp
      (computable_curry.comp (Computable.pair (Computable.const c) Computable.id))
  have hr_inj : Injective r := fun x₁ x₂ h =>
    (Code.curry_inj (Encodable.encode_injective h)).2
  refine ⟨r, hr_comp, hr_inj, fun x => ?_⟩
  simp only [haltingSet, reSet, r, Denumerable.ofNat_encode, Code.eval_curry, hc, Nat.unpair_pair]
  exact hiff x

theorem manyOneReducible_haltingSet {B : ℕ → Prop} (hB : REPred B) : B ≤₀ haltingSet :=
  (oneOneReducible_haltingSet hB).to_many_one

/-- `haltingSet` is recursively isomorphic to Mathlib's `fun c : Code => (c.eval 0).Dom`. -/
theorem recursivelyIsomorphic_haltingSet_mathlib :
    RecursivelyIsomorphic haltingSet (fun c : Code => (c.eval 0).Dom) := by
  refine oneOneEquiv_iff_recursivelyIsomorphic_denumerable.mp ⟨?_, ?_⟩
  · have hfn : Partrec (fun u : ℕ => Code.eval (ofNat Code (Nat.unpair u).1) (Nat.unpair u).1) :=
      Code.eval_part.comp
        ((Computable.ofNat Code).comp (Computable.fst.comp Computable.unpair))
        (Computable.fst.comp Computable.unpair)
    rcases Code.exists_code.mp (Partrec.nat_iff.mp hfn) with ⟨c, hc⟩
    refine ⟨fun e => Code.curry c e,
      computable_curry.comp (Computable.pair (Computable.const c) Computable.id),
      fun _ _ h => (Code.curry_inj h).2, fun e => ?_⟩
    simp only [haltingSet, reSet, Code.eval_curry, hc, Nat.unpair_pair]
  · have hre : REPred (fun e : ℕ => ((ofNat Code e).eval 0).Dom) :=
      rePred_comp_computable (q := fun c : Code => (c.eval 0).Dom) (ComputablePred.halting_problem_re 0) (Computable.ofNat Code)
    have h1 : (fun c : Code => (c.eval 0).Dom) ≤₁ (fun e : ℕ => ((ofNat Code e).eval 0).Dom) := by
      refine ⟨Encodable.encode, Computable.encode, Encodable.encode_injective, fun c => ?_⟩
      simp
    exact h1.trans (oneOneReducible_haltingSet hre)

theorem not_computablePred_haltingSet : ¬ ComputablePred haltingSet := by
  intro h
  have h0 : ComputablePred (fun c : Code => (c.eval 0).Dom) :=
    ComputablePred.computable_of_oneOneReducible
      recursivelyIsomorphic_haltingSet_mathlib.symm.to_oneOneEquiv.1 h
  exact ComputablePred.halting_problem 0 h0

theorem not_rePred_not_haltingSet : ¬ REPred (fun e => ¬ haltingSet e) := by
  intro h
  exact not_computablePred_haltingSet
    (ComputablePred.computable_iff_re_compl_re'.mpr ⟨rePred_haltingSet, h⟩)

/-! ### Parameterized Kleene Recursion Theorem -/

/-- **Parameterized Recursion Theorem**: for every computable partial binary operation
`f : Code → ℕ → ℕ →. ℕ`, there is an injective computable `g : ℕ → Code` such that
`(g x).eval = f (g x) x` for all `x : ℕ`. -/
theorem fixed_point_param {f : Code → ℕ → ℕ →. ℕ}
    (hf : Partrec (fun p : (Code × ℕ) × ℕ => f p.1.1 p.1.2 p.2)) :
    ∃ g : ℕ → Code, Computable g ∧ Injective g ∧ ∀ x, (g x).eval = f (g x) x := by
  have hu_a : Computable (fun u : ℕ => (Nat.unpair u).1) := Computable.fst.comp Computable.unpair
  have hu_v : Computable (fun u : ℕ => (Nat.unpair u).2) := Computable.snd.comp Computable.unpair
  have hu_x : Computable (fun u : ℕ => (Nat.unpair (Nat.unpair u).2).1) :=
    Computable.fst.comp (Computable.unpair.comp hu_v)
  have hu_y : Computable (fun u : ℕ => (Nat.unpair (Nat.unpair u).2).2) :=
    Computable.snd.comp (Computable.unpair.comp hu_v)
  have hc1 : Computable (fun u : ℕ => Code.curry (ofNat Code (Nat.unpair u).1) (Nat.unpair u).1) :=
    (computable_curry.comp (Computable.pair ((Computable.ofNat Code).comp hu_a) hu_a)).of_eq
      fun _ => rfl
  have hc2 : Computable (fun u : ℕ =>
      Code.curry (Code.curry (ofNat Code (Nat.unpair u).1) (Nat.unpair u).1)
        (Nat.unpair (Nat.unpair u).2).1) :=
    (computable_curry.comp (Computable.pair hc1 hu_x)).of_eq fun _ => rfl
  have hH : Partrec (fun u : ℕ =>
      f (Code.curry (Code.curry (ofNat Code (Nat.unpair u).1) (Nat.unpair u).1)
          (Nat.unpair (Nat.unpair u).2).1)
        (Nat.unpair (Nat.unpair u).2).1
        (Nat.unpair (Nat.unpair u).2).2) :=
    hf.comp (Computable.pair (Computable.pair hc2 hu_x) hu_y)
  rcases Code.exists_code.mp (Partrec.nat_iff.mp hH) with ⟨d, hd⟩
  let g : ℕ → Code := fun x => Code.curry (Code.curry d (Encodable.encode d)) x
  have hg_comp : Computable g :=
    computable_curry.comp (Computable.pair (Computable.const _) Computable.id)
  have hg_inj : Injective g := fun x₁ x₂ h => (Code.curry_inj h).2
  refine ⟨g, hg_comp, hg_inj, fun x => funext fun y => ?_⟩
  simp only [g, Code.eval_curry, hd, Nat.unpair_pair, Denumerable.ofNat_encode]

/-! ### Productive, Completely Productive, Creative, Immune, and Simple Sets -/

/-- A predicate `P : ℕ → Prop` is *productive* if there is a computable total function
`f : ℕ → ℕ` producing, from every index `e` with `W_e ⊆ P`, an element `f e ∈ P \ W_e`. -/
def IsProductive (P : ℕ → Prop) : Prop :=
  ∃ f : ℕ → ℕ, Computable f ∧
    ∀ e : ℕ, (∀ x, reSet e x → P x) → P (f e) ∧ ¬ reSet e (f e)

/-- A predicate `P : ℕ → Prop` is *completely productive* if there is a computable total
function `g : ℕ → ℕ` such that `P (g e) ↔ ¬ reSet e (g e)` for every `e : ℕ`. -/
def IsCompletelyProductive (P : ℕ → Prop) : Prop :=
  ∃ g : ℕ → ℕ, Computable g ∧ ∀ e : ℕ, P (g e) ↔ ¬ reSet e (g e)

/-- A predicate `A : ℕ → Prop` is *creative* if `A` is r.e. and its complement is productive. -/
def IsCreative (A : ℕ → Prop) : Prop :=
  REPred A ∧ IsProductive (fun x => ¬ A x)

/-- A predicate `A : ℕ → Prop` is *many-one complete r.e.* (`≤₀`-complete) if `A` is r.e.
and every r.e. predicate on `ℕ` is many-one reducible to `A`. -/
def IsManyOneCompleteRE (A : ℕ → Prop) : Prop :=
  REPred A ∧ ∀ B : ℕ → Prop, REPred B → B ≤₀ A

/-- A predicate `A : ℕ → Prop` is *one-one complete r.e.* (`≤₁`-complete) if `A` is r.e.
and every r.e. predicate on `ℕ` is one-one reducible to `A`. -/
def IsOneOneCompleteRE (A : ℕ → Prop) : Prop :=
  REPred A ∧ ∀ B : ℕ → Prop, REPred B → B ≤₁ A

/-- A predicate `I : ℕ → Prop` is *immune* if `{x | I x}` is infinite and contains no
infinite recursively enumerable subset. -/
def IsImmune (I : ℕ → Prop) : Prop :=
  Set.Infinite {x | I x} ∧ ∀ B : ℕ → Prop, REPred B → (∀ x, B x → I x) → Set.Finite {x | B x}

/-- A predicate `S : ℕ → Prop` is *simple* if `S` is r.e. and its complement is immune. -/
def IsSimple (S : ℕ → Prop) : Prop :=
  REPred S ∧ IsImmune (fun x => ¬ S x)

/-! ### Productivity Transfer and Complete Productivity -/

theorem isProductive_not_haltingSet : IsProductive (fun x => ¬ haltingSet x) := by
  refine ⟨id, Computable.id, fun e he => ?_⟩
  have hnot : ¬ haltingSet e := fun h => he e h h
  exact ⟨hnot, hnot⟩

theorem isCreative_haltingSet : IsCreative haltingSet :=
  ⟨rePred_haltingSet, isProductive_not_haltingSet⟩

/-- Productivity transfers upward along many-one reductions. -/
theorem IsProductive.of_manyOneReducible {P Q : ℕ → Prop}
    (hP : IsProductive P) (hPQ : P ≤₀ Q) : IsProductive Q := by
  rcases hP with ⟨f, hf_comp, hf⟩
  rcases hPQ with ⟨r, hr_comp, hr_iff⟩
  have hfn : Partrec (fun u : ℕ =>
      Code.eval (ofNat Code (Nat.unpair u).1) (r (Nat.unpair u).2)) :=
    Code.eval_part.comp
      ((Computable.ofNat Code).comp (Computable.fst.comp Computable.unpair))
      (hr_comp.comp (Computable.snd.comp Computable.unpair))
  rcases Code.exists_code.mp (Partrec.nat_iff.mp hfn) with ⟨c, hc⟩
  let s : ℕ → ℕ := fun e => Encodable.encode (Code.curry c e)
  have hs_comp : Computable s :=
    Computable.encode.comp
      (computable_curry.comp (Computable.pair (Computable.const c) Computable.id))
  have hs_iff : ∀ e x, reSet (s e) x ↔ reSet e (r x) := by
    intro e x
    simp only [reSet, s, Denumerable.ofNat_encode, Code.eval_curry, hc, Nat.unpair_pair]
  refine ⟨fun e => r (f (s e)), hr_comp.comp (hf_comp.comp hs_comp), fun e he => ?_⟩
  have hsub : ∀ x, reSet (s e) x → P x := fun x hx =>
    (hr_iff x).mpr (he (r x) ((hs_iff e x).mp hx))
  rcases hf (s e) hsub with ⟨hPf, hnot⟩
  exact ⟨(hr_iff _).mp hPf, fun hmem => hnot ((hs_iff e _).mpr hmem)⟩

/-- **Myhill's Complete Productivity Lemma (1955)**: a predicate `P : ℕ → Prop` is productive
if and only if it is completely productive. -/
theorem isProductive_iff_isCompletelyProductive {P : ℕ → Prop} :
    IsProductive P ↔ IsCompletelyProductive P := by
  constructor
  · rintro ⟨f, hf_comp, hf⟩
    let F : Code → ℕ → ℕ →. ℕ := fun c x y =>
      if y = f (Encodable.encode c) then
        Code.eval (ofNat Code x) (f (Encodable.encode c))
      else Part.none
    have hF : Partrec (fun p : (Code × ℕ) × ℕ => F p.1.1 p.1.2 p.2) := by
      have hp1 : Computable (fun p : (Code × ℕ) × ℕ => p.1) := Computable.fst
      have hpc : Computable (fun p : (Code × ℕ) × ℕ => p.1.1) := Computable.fst.comp hp1
      have hpx : Computable (fun p : (Code × ℕ) × ℕ => p.1.2) := Computable.snd.comp hp1
      have hpy : Computable (fun p : (Code × ℕ) × ℕ => p.2) := Computable.snd
      have hfe : Computable (fun p : (Code × ℕ) × ℕ => f (Encodable.encode p.1.1)) :=
        hf_comp.comp (Computable.encode.comp hpc)
      have hcond : Computable (fun p : (Code × ℕ) × ℕ =>
          decide (p.2 = f (Encodable.encode p.1.1))) :=
        (Primrec.eq.decide.to_comp.comp hpy hfe).of_eq fun _ => rfl
      have hbranch : Partrec (fun p : (Code × ℕ) × ℕ =>
          Code.eval (ofNat Code p.1.2) (f (Encodable.encode p.1.1))) :=
        Code.eval_part.comp ((Computable.ofNat Code).comp hpx) hfe
      refine (Partrec.cond hcond hbranch Partrec.none).of_eq fun p => ?_
      by_cases h : p.2 = f (Encodable.encode p.1.1) <;> simp [F, h]
    rcases fixed_point_param hF with ⟨g, hg_comp, _, hg_eq⟩
    let r : ℕ → ℕ := fun x => Encodable.encode (g x)
    have hr_comp : Computable r := Computable.encode.comp hg_comp
    have hre_r : ∀ x y, reSet (r x) y ↔ y = f (r x) ∧ reSet x (f (r x)) := by
      intro x y
      simp only [reSet, r, Denumerable.ofNat_encode, hg_eq, F]
      by_cases hy : y = f (Encodable.encode (g x))
      · simp [hy]
      · simp [hy]
    refine ⟨fun x => f (r x), hf_comp.comp hr_comp, fun x => ?_⟩
    by_cases hx : reSet x (f (r x))
    · constructor
      · intro hP _
        have hsub : ∀ y, reSet (r x) y → P y := by
          intro y hy
          rcases (hre_r x y).mp hy with ⟨rfl, _⟩
          exact hP
        exact (hf (r x) hsub).2 ((hre_r x (f (r x))).mpr ⟨rfl, hx⟩)
      · intro hnot
        exact (hnot hx).elim
    · constructor
      · intro _
        exact hx
      · intro _
        have hsub : ∀ y, reSet (r x) y → P y := by
          intro y hy
          exact (hx ((hre_r x y).mp hy).2).elim
        exact (hf (r x) hsub).1
  · rintro ⟨g, hg_comp, hg⟩
    refine ⟨g, hg_comp, fun e he => ?_⟩
    have hnot : ¬ reSet e (g e) := fun hmem =>
      (hg e).mp (he (g e) hmem) hmem
    exact ⟨(hg e).mpr hnot, hnot⟩

/-! ### Bounded Avoidance Construction: Productive Complement Implies `≤₁`-Universality -/

private lemma primrec_list_mem_nat_cs :
    Primrec (fun p : List ℕ × ℕ => decide (p.2 ∈ p.1)) := by
  have h : PrimrecRel (fun (L : List ℕ) (a : ℕ) => ∃ b ∈ L, b = a) :=
    PrimrecRel.exists_mem_list Primrec.eq
  have hdec : Primrec (fun p : List ℕ × ℕ => decide (∃ b ∈ p.1, b = p.2)) := h.decide
  exact hdec.of_eq fun p => by simp

private def avoidList (g : ℕ → ℕ) (idx : List ℕ → List ℕ → ℕ → ℕ)
    (L : List ℕ) (x : ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 =>
    let E := avoidList g idx L x k
    let y := g (idx L E x)
    if y ∈ L then y :: E else E

private lemma avoidList_invariant {A B : ℕ → Prop} {g : ℕ → ℕ}
    {idx : List ℕ → List ℕ → ℕ → ℕ} {L : List ℕ} {x : ℕ}
    (hg : ∀ e, A (g e) ↔ reSet e (g e))
    (hidx : ∀ E z, reSet (idx L E x) z ↔ z ∉ E ∧ (z ∈ L ∨ B x)) :
    ∀ k, (avoidList g idx L x k).Nodup ∧
      (∀ z ∈ avoidList g idx L x k, z ∈ L ∧ A z) ∧
      (g (idx L (avoidList g idx L x k) x) ∉ L ∨ (avoidList g idx L x k).length = k) := by
  intro k
  induction k with
  | zero =>
    exact ⟨List.nodup_nil, fun _ h => by simp [avoidList] at h, Or.inr rfl⟩
  | succ k ih =>
    rcases ih with ⟨hnodup, hmemA, hlen⟩
    set E := avoidList g idx L x k
    set y := g (idx L E x)
    have hy_not_E : y ∉ E := by
      intro hyE
      have hAy : A y := (hmemA y hyE).2
      have hre : reSet (idx L E x) y := (hg _).mp hAy
      exact ((hidx E y).mp hre).1 hyE
    by_cases hyL : y ∈ L
    · have hAy : A y := (hg _).mpr ((hidx E y).mpr ⟨hy_not_E, Or.inl hyL⟩)
      have hE' : avoidList g idx L x (k + 1) = y :: E := by simp [avoidList, E, y, hyL]
      rw [hE']
      refine ⟨List.nodup_cons.mpr ⟨hy_not_E, hnodup⟩, ?_, ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hzE
        · exact ⟨hyL, hAy⟩
        · exact hmemA z hzE
      · rcases hlen with hnotL | hEq
        · exact (hnotL hyL).elim
        · exact Or.inr (by simp [hEq])
    · have hE' : avoidList g idx L x (k + 1) = E := by simp [avoidList, E, y, hyL]
      rw [hE']
      exact ⟨hnodup, hmemA, Or.inl hyL⟩

private lemma avoidList_hits_outside {A B : ℕ → Prop} {g : ℕ → ℕ}
    {idx : List ℕ → List ℕ → ℕ → ℕ} {L : List ℕ} {x : ℕ}
    (hg : ∀ e, A (g e) ↔ reSet e (g e))
    (hidx : ∀ E z, reSet (idx L E x) z ↔ z ∉ E ∧ (z ∈ L ∨ B x)) :
    let y := g (idx L (avoidList g idx L x L.length) x)
    y ∉ L ∧ (B x ↔ A y) := by
  have hinv := avoidList_invariant hg hidx (L.length + 1)
  have hinv0 := avoidList_invariant hg hidx L.length
  set E := avoidList g idx L x L.length
  set y := g (idx L E x)
  have hy_not_E : y ∉ E := by
    intro hyE
    have hAy : A y := (hinv0.2.1 y hyE).2
    exact ((hidx E y).mp ((hg _).mp hAy)).1 hyE
  have hy_not_L : y ∉ L := by
    intro hyL
    have hE1 : avoidList g idx L x (L.length + 1) = y :: E := by simp [avoidList, E, y, hyL]
    have hnodup1 : (y :: E).Nodup := hE1 ▸ hinv.1
    have hsub1 : ∀ z ∈ y :: E, z ∈ L := fun z hz => (hinv.2.1 z (hE1.symm ▸ hz)).1
    have hlenE : E.length = L.length := by
      rcases hinv0.2.2 with hnot | hEq
      · exact (hnot hyL).elim
      · exact hEq
    have hcard : (y :: E).toFinset.card ≤ L.toFinset.card :=
      Finset.card_le_card fun z hz => List.mem_toFinset.mpr (hsub1 z (List.mem_toFinset.mp hz))
    have h1 : (y :: E).toFinset.card = L.length + 1 := by
      rw [List.toFinset_card_of_nodup hnodup1]
      simp [hlenE]
    have h2 : L.toFinset.card ≤ L.length := List.toFinset_card_le L
    omega
  refine ⟨hy_not_L, ?_⟩
  have hAy : A y ↔ reSet (idx L E x) y := hg _
  rw [hAy, hidx]
  simp [hy_not_E, hy_not_L]

private lemma computable_avoidList {g : ℕ → ℕ} {idx : List ℕ → List ℕ → ℕ → ℕ}
    (hg : Computable g)
    (hidx : Computable (fun p : (List ℕ × List ℕ) × ℕ => idx p.1.1 p.1.2 p.2)) :
    Computable (fun p : (List ℕ × ℕ) × ℕ => avoidList g idx p.1.1 p.1.2 p.2) := by
  have hmem : Computable (fun q : List ℕ × ℕ => decide (q.2 ∈ q.1)) :=
    primrec_list_mem_nat_cs.to_comp
  let stepFn : ((List ℕ × ℕ) × ℕ) → (ℕ × List ℕ) → List ℕ :=
    fun p kE =>
      let y := g (idx p.1.1 kE.2 p.1.2)
      if y ∈ p.1.1 then y :: kE.2 else kE.2
  have hq1 : Computable (fun q : ((List ℕ × ℕ) × ℕ) × (ℕ × List ℕ) => q.1) := Computable.fst
  have hq11 : Computable (fun q : ((List ℕ × ℕ) × ℕ) × (ℕ × List ℕ) => q.1.1) :=
    Computable.fst.comp hq1
  have hqL : Computable (fun q : ((List ℕ × ℕ) × ℕ) × (ℕ × List ℕ) => q.1.1.1) :=
    Computable.fst.comp hq11
  have hqx : Computable (fun q : ((List ℕ × ℕ) × ℕ) × (ℕ × List ℕ) => q.1.1.2) :=
    Computable.snd.comp hq11
  have hq2 : Computable (fun q : ((List ℕ × ℕ) × ℕ) × (ℕ × List ℕ) => q.2) := Computable.snd
  have hqE : Computable (fun q : ((List ℕ × ℕ) × ℕ) × (ℕ × List ℕ) => q.2.2) :=
    Computable.snd.comp hq2
  have hqy : Computable (fun q : ((List ℕ × ℕ) × ℕ) × (ℕ × List ℕ) =>
      g (idx q.1.1.1 q.2.2 q.1.1.2)) :=
    (hg.comp (hidx.comp (Computable.pair (Computable.pair hqL hqE) hqx))).of_eq fun _ => rfl
  have hqc : Computable (fun q : ((List ℕ × ℕ) × ℕ) × (ℕ × List ℕ) =>
      decide (g (idx q.1.1.1 q.2.2 q.1.1.2) ∈ q.1.1.1)) :=
    (hmem.comp (Computable.pair hqL hqy)).of_eq fun _ => rfl
  have hcons : Computable (fun q : ((List ℕ × ℕ) × ℕ) × (ℕ × List ℕ) =>
      g (idx q.1.1.1 q.2.2 q.1.1.2) :: q.2.2) :=
    (Computable.list_cons.comp hqy hqE).of_eq fun _ => rfl
  have hstep : Computable₂ stepFn := by
    refine Computable₂.mk ((Computable.cond hqc hcons hqE).of_eq fun q => ?_)
    by_cases h : g (idx q.1.1.1 q.2.2 q.1.1.2) ∈ q.1.1.1 <;> simp [stepFn, h]
  have hrec := Computable.nat_rec Computable.snd (Computable.const ([] : List ℕ)) hstep
  refine hrec.of_eq fun p => ?_
  rcases p with ⟨⟨L, x⟩, k⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    change stepFn ((L, x), k + 1) (k, _) = avoidList g idx L x (k + 1)
    dsimp only [stepFn, avoidList]
    rw [ih]

private def avoidPrefix (g : ℕ → ℕ) (idx : List ℕ → List ℕ → ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    let L := avoidPrefix g idx n
    let y := g (idx L (avoidList g idx L n L.length) n)
    y :: L

/-- If the complement of `A` is productive, then every r.e. predicate `B` is one-one
reducible to `A` (`B ≤₁ A`). -/
theorem oneOneReducible_of_isProductive_not {A B : ℕ → Prop}
    (hA : IsProductive (fun x => ¬ A x)) (hB : REPred B) : B ≤₁ A := by
  rcases isProductive_iff_isCompletelyProductive.mp hA with ⟨g, hg_comp, hg_raw⟩
  have hg : ∀ e, A (g e) ↔ reSet e (g e) := fun e => by
    have h := hg_raw e
    tauto
  rcases rePred_iff_exists_partrec_nat.mp hB with ⟨fB, hfB, hB_iff⟩
  have hmem : Computable (fun q : List ℕ × ℕ => decide (q.2 ∈ q.1)) :=
    primrec_list_mem_nat_cs.to_comp
  let Φ : ((List ℕ × List ℕ) × ℕ) × ℕ →. ℕ := fun p =>
    if p.2 ∈ p.1.1.2 then Part.none
    else if p.2 ∈ p.1.1.1 then Part.some 0
    else fB p.1.2
  have hΦ : Partrec Φ := by
    have hp1 : Computable (fun p : ((List ℕ × List ℕ) × ℕ) × ℕ => p.1) := Computable.fst
    have hp11 : Computable (fun p : ((List ℕ × List ℕ) × ℕ) × ℕ => p.1.1) :=
      Computable.fst.comp hp1
    have hpL : Computable (fun p : ((List ℕ × List ℕ) × ℕ) × ℕ => p.1.1.1) :=
      Computable.fst.comp hp11
    have hpE : Computable (fun p : ((List ℕ × List ℕ) × ℕ) × ℕ => p.1.1.2) :=
      Computable.snd.comp hp11
    have hpx : Computable (fun p : ((List ℕ × List ℕ) × ℕ) × ℕ => p.1.2) :=
      Computable.snd.comp hp1
    have hpz : Computable (fun p : ((List ℕ × List ℕ) × ℕ) × ℕ => p.2) := Computable.snd
    have hcE : Computable (fun p : ((List ℕ × List ℕ) × ℕ) × ℕ => decide (p.2 ∈ p.1.1.2)) :=
      (hmem.comp (Computable.pair hpE hpz)).of_eq fun _ => rfl
    have hcL : Computable (fun p : ((List ℕ × List ℕ) × ℕ) × ℕ => decide (p.2 ∈ p.1.1.1)) :=
      (hmem.comp (Computable.pair hpL hpz)).of_eq fun _ => rfl
    have hfBx : Partrec (fun p : ((List ℕ × List ℕ) × ℕ) × ℕ => fB p.1.2) :=
      (Partrec.nat_iff.mpr hfB).comp hpx
    have hinner := Partrec.cond hcL (Partrec.some.comp (Computable.const 0)) hfBx
    refine (Partrec.cond hcE Partrec.none hinner).of_eq fun p => ?_
    by_cases hE : p.2 ∈ p.1.1.2
    · simp [Φ, hE]
    · by_cases hL : p.2 ∈ p.1.1.1 <;> simp [Φ, hE, hL]
  rcases exists_code_param hΦ with ⟨idxC, hidxC_comp, hidxC_eq⟩
  let idx : List ℕ → List ℕ → ℕ → ℕ := fun L E x => Encodable.encode (idxC ((L, E), x))
  have hidx_comp : Computable (fun p : (List ℕ × List ℕ) × ℕ => idx p.1.1 p.1.2 p.2) :=
    Computable.encode.comp hidxC_comp
  have hidx_iff : ∀ L E x z, reSet (idx L E x) z ↔ z ∉ E ∧ (z ∈ L ∨ B x) := by
    intro L E x z
    simp only [reSet, idx, Denumerable.ofNat_encode, hidxC_eq, Φ]
    by_cases hE : z ∈ E
    · simp [hE]
    · by_cases hL : z ∈ L
      · simp [hE, hL]
      · simp [hE, hL, hB_iff]
  have havoid := computable_avoidList hg_comp hidx_comp
  let h : ℕ → ℕ := fun n =>
    let L := avoidPrefix g idx n
    g (idx L (avoidList g idx L n L.length) n)
  have hpref_comp : Computable (avoidPrefix g idx) := by
    let stepFn : ℕ → (ℕ × List ℕ) → List ℕ :=
      fun _ q => g (idx q.2 (avoidList g idx q.2 q.1 q.2.length) q.1) :: q.2
    have hq2 : Computable (fun r : ℕ × (ℕ × List ℕ) => r.2) := Computable.snd
    have hqn : Computable (fun r : ℕ × (ℕ × List ℕ) => r.2.1) := Computable.fst.comp hq2
    have hqL : Computable (fun r : ℕ × (ℕ × List ℕ) => r.2.2) := Computable.snd.comp hq2
    have hqE : Computable (fun r : ℕ × (ℕ × List ℕ) =>
        avoidList g idx r.2.2 r.2.1 r.2.2.length) :=
      (havoid.comp (Computable.pair (Computable.pair hqL hqn)
        (Primrec.list_length.to_comp.comp hqL))).of_eq fun _ => rfl
    have hqy : Computable (fun r : ℕ × (ℕ × List ℕ) =>
        g (idx r.2.2 (avoidList g idx r.2.2 r.2.1 r.2.2.length) r.2.1)) :=
      (hg_comp.comp (hidx_comp.comp (Computable.pair (Computable.pair hqL hqE) hqn))).of_eq
        fun _ => rfl
    have hstep : Computable₂ stepFn :=
      Computable₂.mk ((Computable.list_cons.comp hqy hqL).of_eq fun _ => rfl)
    have hrec := Computable.nat_rec Computable.id (Computable.const ([] : List ℕ)) hstep
    refine hrec.of_eq fun n => ?_
    induction n with
    | zero => rfl
    | succ n ih =>
      change stepFn (n + 1) (n, _) = avoidPrefix g idx (n + 1)
      dsimp only [stepFn, id] at ih
      dsimp only [stepFn, avoidPrefix]
      rw [ih]
  have hh_comp : Computable h := by
    have hE : Computable (fun n : ℕ =>
        avoidList g idx (avoidPrefix g idx n) n (avoidPrefix g idx n).length) :=
      (havoid.comp (Computable.pair (Computable.pair hpref_comp Computable.id)
        (Primrec.list_length.to_comp.comp hpref_comp))).of_eq fun _ => rfl
    exact (hg_comp.comp (hidx_comp.comp (Computable.pair (Computable.pair hpref_comp hE)
      Computable.id))).of_eq fun _ => rfl
  have hmem_prefix : ∀ {m n}, m < n → h m ∈ avoidPrefix g idx n := by
    intro m n hmn
    induction n with
    | zero => exact (Nat.not_lt_zero _ hmn).elim
    | succ n ih =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hmn) with rfl | hlt
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hlt)
  have hh_spec : ∀ n, h n ∉ avoidPrefix g idx n ∧ (B n ↔ A (h n)) := fun n =>
    avoidList_hits_outside hg (fun E z => hidx_iff (avoidPrefix g idx n) E n z)
  have hh_inj : Injective h := by
    intro m n hEq
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · exfalso
      have hm := hmem_prefix hlt
      rw [hEq] at hm
      exact (hh_spec n).1 hm
    · rfl
    · exfalso
      have hn := hmem_prefix hgt
      rw [← hEq] at hn
      exact (hh_spec m).1 hn
  exact ⟨h, hh_comp, hh_inj, fun n => (hh_spec n).2⟩

/-! ### Myhill's Theorem (1955) Characterizing Creative Sets -/

theorem IsCreative.to_isOneOneCompleteRE {A : ℕ → Prop} (hA : IsCreative A) :
    IsOneOneCompleteRE A :=
  ⟨hA.1, fun _ hB => oneOneReducible_of_isProductive_not hA.2 hB⟩

theorem IsOneOneCompleteRE.to_isManyOneCompleteRE {A : ℕ → Prop} (hA : IsOneOneCompleteRE A) :
    IsManyOneCompleteRE A :=
  ⟨hA.1, fun B hB => (hA.2 B hB).to_many_one⟩

theorem IsManyOneCompleteRE.to_isCreative {A : ℕ → Prop} (hA : IsManyOneCompleteRE A) :
    IsCreative A := by
  refine ⟨hA.1, ?_⟩
  rcases hA.2 haltingSet rePred_haltingSet with ⟨r, hr_comp, hr_iff⟩
  have hred : (fun x => ¬ haltingSet x) ≤₀ (fun x => ¬ A x) :=
    ⟨r, hr_comp, fun x => not_congr (hr_iff x)⟩
  exact isProductive_not_haltingSet.of_manyOneReducible hred

theorem IsOneOneCompleteRE.recursivelyIsomorphic_haltingSet {A : ℕ → Prop}
    (hA : IsOneOneCompleteRE A) : RecursivelyIsomorphic A haltingSet :=
  oneOneEquiv_iff_recursivelyIsomorphic.mp
    ⟨oneOneReducible_haltingSet hA.1, hA.2 haltingSet rePred_haltingSet⟩

theorem RecursivelyIsomorphic.to_isOneOneCompleteRE {A : ℕ → Prop}
    (hA : RecursivelyIsomorphic A haltingSet) : IsOneOneCompleteRE A := by
  have heq := hA.to_oneOneEquiv
  refine ⟨rePred_of_manyOneReducible heq.1.to_many_one rePred_haltingSet, fun B hB => ?_⟩
  exact (oneOneReducible_haltingSet hB).trans heq.2

/-- **Myhill's Theorem (1955)**: for any `A : ℕ → Prop`, creativity, `≤₀`-completeness among
r.e. sets, `≤₁`-completeness among r.e. sets, and recursive isomorphism to `haltingSet` are
all equivalent. -/
theorem isCreative_tfae (A : ℕ → Prop) :
    List.TFAE
      [ IsCreative A
      , IsManyOneCompleteRE A
      , IsOneOneCompleteRE A
      , RecursivelyIsomorphic A haltingSet ] := by
  tfae_have 1 → 3 := IsCreative.to_isOneOneCompleteRE
  tfae_have 3 → 2 := IsOneOneCompleteRE.to_isManyOneCompleteRE
  tfae_have 2 → 1 := IsManyOneCompleteRE.to_isCreative
  tfae_have 3 → 4 := IsOneOneCompleteRE.recursivelyIsomorphic_haltingSet
  tfae_have 4 → 3 := RecursivelyIsomorphic.to_isOneOneCompleteRE
  tfae_finish

theorem isCreative_iff_isManyOneCompleteRE {A : ℕ → Prop} :
    IsCreative A ↔ IsManyOneCompleteRE A :=
  (isCreative_tfae A).out 1 2

theorem isCreative_iff_isOneOneCompleteRE {A : ℕ → Prop} :
    IsCreative A ↔ IsOneOneCompleteRE A :=
  (isCreative_tfae A).out 1 3

theorem isCreative_iff_recursivelyIsomorphic_haltingSet {A : ℕ → Prop} :
    IsCreative A ↔ RecursivelyIsomorphic A haltingSet :=
  (isCreative_tfae A).out 1 4

/-- Every creative set is a cylinder. -/
theorem IsCreative.isCylinder {A : ℕ → Prop} (hA : IsCreative A) : IsCylinder A := by
  refine isCylinder_iff_manyOneReducible_imp_oneOneReducible.mpr fun B hBA => ?_
  have hB : REPred B := rePred_of_manyOneReducible hBA hA.1
  exact (isCreative_iff_isOneOneCompleteRE.mp hA).2 B hB

/-! ### Productive Sets Contain Infinite R.E. Subsets (Hence Are Not Immune) -/

private def prodChain (f : ℕ → ℕ) (listIdx : List ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    let L := prodChain f listIdx n
    f (listIdx L) :: L

/-- Every productive set contains an infinite recursively enumerable subset. -/
theorem IsProductive.exists_infinite_re_subset {P : ℕ → Prop} (hP : IsProductive P) :
    ∃ B : ℕ → Prop, REPred B ∧ (∀ x, B x → P x) ∧ Set.Infinite {x | B x} := by
  rcases hP with ⟨f, hf_comp, hf⟩
  have hmem : Computable (fun q : List ℕ × ℕ => decide (q.2 ∈ q.1)) :=
    primrec_list_mem_nat_cs.to_comp
  let Φ : List ℕ × ℕ →. ℕ := fun p => if p.2 ∈ p.1 then Part.some 0 else Part.none
  have hΦ : Partrec Φ := by
    refine (Partrec.cond hmem (Partrec.some.comp (Computable.const 0)) Partrec.none).of_eq fun p => ?_
    by_cases h : p.2 ∈ p.1 <;> simp [Φ, h]
  rcases exists_code_param hΦ with ⟨listC, hlistC_comp, hlistC_eq⟩
  let listIdx : List ℕ → ℕ := fun L => Encodable.encode (listC L)
  have hlistIdx_comp : Computable listIdx := Computable.encode.comp hlistC_comp
  have hlistIdx_iff : ∀ L z, reSet (listIdx L) z ↔ z ∈ L := by
    intro L z
    simp only [reSet, listIdx, Denumerable.ofNat_encode, hlistC_eq, Φ]
    by_cases h : z ∈ L <;> simp [h]
  have hchain_inv : ∀ n, (∀ x ∈ prodChain f listIdx n, P x) ∧
      f (listIdx (prodChain f listIdx n)) ∉ prodChain f listIdx n ∧
      P (f (listIdx (prodChain f listIdx n))) := by
    intro n
    induction n with
    | zero =>
      have h0 := hf (listIdx []) (fun x hx => by simp [hlistIdx_iff] at hx)
      exact ⟨fun _ h => by simp [prodChain] at h,
        fun hmem => h0.2 ((hlistIdx_iff [] _).mpr hmem), h0.1⟩
    | succ n ih =>
      rcases ih with ⟨hsub, _, hPn⟩
      have hsub' : ∀ x ∈ prodChain f listIdx (n + 1), P x := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | htl
        · exact hPn
        · exact hsub x htl
      have hn1 := hf (listIdx (prodChain f listIdx (n + 1)))
        (fun x hx => hsub' x ((hlistIdx_iff _ x).mp hx))
      exact ⟨hsub', fun hmem => hn1.2 ((hlistIdx_iff _ _).mpr hmem), hn1.1⟩
  let seq : ℕ → ℕ := fun n => f (listIdx (prodChain f listIdx n))
  have hchain_comp : Computable (prodChain f listIdx) := by
    let stepFn : ℕ → (ℕ × List ℕ) → List ℕ := fun _ q => f (listIdx q.2) :: q.2
    have hq2 : Computable (fun r : ℕ × (ℕ × List ℕ) => r.2) := Computable.snd
    have hqL : Computable (fun r : ℕ × (ℕ × List ℕ) => r.2.2) := Computable.snd.comp hq2
    have hstep : Computable₂ stepFn :=
      Computable₂.mk ((Computable.list_cons.comp (hf_comp.comp (hlistIdx_comp.comp hqL)) hqL).of_eq
        fun _ => rfl)
    have hrec := Computable.nat_rec Computable.id (Computable.const ([] : List ℕ)) hstep
    refine hrec.of_eq fun n => ?_
    induction n with
    | zero => rfl
    | succ n ih =>
      change stepFn (n + 1) (n, _) = prodChain f listIdx (n + 1)
      dsimp only [stepFn, id] at ih
      dsimp only [stepFn, prodChain]
      rw [ih]
  have hseq_comp : Computable seq := hf_comp.comp (hlistIdx_comp.comp hchain_comp)
  have hseq_mem : ∀ {m n}, m < n → seq m ∈ prodChain f listIdx n := by
    intro m n hmn
    induction n with
    | zero => exact (Nat.not_lt_zero _ hmn).elim
    | succ n ih =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hmn) with rfl | hlt
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hlt)
  have hseq_inj : Injective seq := by
    intro m n hEq
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · exfalso
      have hm := hseq_mem hlt
      rw [hEq] at hm
      exact (hchain_inv n).2.1 hm
    · rfl
    · exfalso
      have hn := hseq_mem hgt
      rw [← hEq] at hn
      exact (hchain_inv m).2.1 hn
  let B : ℕ → Prop := fun x => ∃ n : ℕ, seq n = x
  have hB_re : REPred B := by
    have hpred : Computable₂ (fun x n => decide (seq n = x)) :=
      Computable₂.mk
        ((Primrec.eq.decide.to_comp.comp (hseq_comp.comp Computable.snd) Computable.fst).of_eq
          fun _ => rfl)
    exact (rePred_of_exists_computable_bool hpred).of_eq fun x => by simp [B]
  have hB_sub : ∀ x, B x → P x := by
    rintro x ⟨n, rfl⟩
    exact (hchain_inv n).2.2
  have hB_inf : Set.Infinite {x | B x} := by
    classical
    intro hfin
    let F : Finset ℕ := hfin.toFinset
    have himg : (Finset.range (F.card + 1)).image seq ⊆ F := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨n, _, rfl⟩
      exact hfin.mem_toFinset.mpr ⟨n, rfl⟩
    have hcard : ((Finset.range (F.card + 1)).image seq).card ≤ F.card :=
      Finset.card_le_card himg
    rw [Finset.card_image_of_injective _ hseq_inj, Finset.card_range] at hcard
    omega
  exact ⟨B, hB_re, hB_sub, hB_inf⟩

theorem IsProductive.not_isImmune {P : ℕ → Prop} (hP : IsProductive P) : ¬ IsImmune P := by
  intro hI
  rcases hP.exists_infinite_re_subset with ⟨B, hB_re, hB_sub, hB_inf⟩
  exact hB_inf (hI.2 B hB_re hB_sub)

/-! ### Structural Properties of Simple Sets -/

theorem IsSimple.rePred {S : ℕ → Prop} (hS : IsSimple S) : REPred S :=
  hS.1

theorem IsSimple.not_computablePred {S : ℕ → Prop} (hS : IsSimple S) : ¬ ComputablePred S := by
  intro hcomp
  have hnot_re : REPred (fun x => ¬ S x) := hcomp.not.to_re
  exact hS.2.1 (hS.2.2 (fun x => ¬ S x) hnot_re fun _ hx => hx)

theorem IsSimple.not_isCreative {S : ℕ → Prop} (hS : IsSimple S) : ¬ IsCreative S :=
  fun hC => hC.2.not_isImmune hS.2

theorem IsSimple.not_isManyOneCompleteRE {S : ℕ → Prop} (hS : IsSimple S) :
    ¬ IsManyOneCompleteRE S :=
  fun hM => hS.not_isCreative (isCreative_iff_isManyOneCompleteRE.mpr hM)

theorem IsSimple.not_haltingSet_manyOneReducible {S : ℕ → Prop} (hS : IsSimple S) :
    ¬ (haltingSet ≤₀ S) := by
  intro hK
  exact hS.not_isManyOneCompleteRE
    ⟨hS.1, fun B hB => (manyOneReducible_haltingSet hB).trans hK⟩

/-! ### Post's Simple Set Theorem (1944) -/

/-- Bounded step predicate for Post's simple set: at code `e` and encoded pair `t = ⟨s, x⟩`,
return `some x` if `x > 2 * e` and `φ_e(x)` halts within `s` steps. -/
def postStep (e t : ℕ) : Option ℕ :=
  let s := (Nat.unpair t).1
  let x := (Nat.unpair t).2
  if 2 * e < x ∧ (Code.evaln s (ofNat Code e) x).isSome then some x else none

/-- The unique witness (if any) chosen for requirement `e` in Post's simple set construction. -/
def postWitness (e : ℕ) : Part ℕ :=
  Nat.rfindOpt (postStep e)

/-- **Post's simple set** (1944): the set of all witnesses chosen across requirements `e : ℕ`. -/
def postSimple : ℕ → Prop :=
  fun y => ∃ e : ℕ, y ∈ postWitness e

private lemma computable_postStep : Computable₂ postStep := by
  have he : Computable (fun p : ℕ × ℕ => p.1) := Computable.fst
  have ht : Computable (fun p : ℕ × ℕ => p.2) := Computable.snd
  have hs : Computable (fun p : ℕ × ℕ => (Nat.unpair p.2).1) :=
    Computable.fst.comp (Computable.unpair.comp ht)
  have hx : Computable (fun p : ℕ × ℕ => (Nat.unpair p.2).2) :=
    Computable.snd.comp (Computable.unpair.comp ht)
  have h2e : Computable (fun p : ℕ × ℕ => 2 * p.1) :=
    ((Primrec₂.to_comp Primrec.nat_mul).comp (Computable.const 2) he).of_eq fun _ => rfl
  have hlt : Computable (fun p : ℕ × ℕ => decide (2 * p.1 < (Nat.unpair p.2).2)) :=
    (Primrec.nat_lt.decide.to_comp.comp h2e hx).of_eq fun _ => rfl
  have hevaln : Computable (fun p : ℕ × ℕ =>
      Code.evaln (Nat.unpair p.2).1 (ofNat Code p.1) (Nat.unpair p.2).2) :=
    (Code.primrec_evaln.to_comp.comp
      (Computable.pair (Computable.pair hs ((Computable.ofNat Code).comp he)) hx)).of_eq
      fun _ => rfl
  have hisSome : Computable (fun p : ℕ × ℕ =>
      (Code.evaln (Nat.unpair p.2).1 (ofNat Code p.1) (Nat.unpair p.2).2).isSome) :=
    (Primrec.option_isSome.to_comp.comp hevaln).of_eq fun _ => rfl
  have hand : Computable (fun p : ℕ × ℕ =>
      decide (2 * p.1 < (Nat.unpair p.2).2) &&
        (Code.evaln (Nat.unpair p.2).1 (ofNat Code p.1) (Nat.unpair p.2).2).isSome) :=
    ((Primrec₂.to_comp Primrec.and).comp hlt hisSome).of_eq fun _ => rfl
  refine Computable₂.mk
    ((Computable.cond hand (Computable.option_some.comp hx) (Computable.const none)).of_eq fun p => ?_)
  unfold postStep
  by_cases h1 : 2 * p.1 < (Nat.unpair p.2).2
  · by_cases h2 : (Code.evaln (Nat.unpair p.2).1 (ofNat Code p.1) (Nat.unpair p.2).2).isSome
    · simp [h1, h2]
    · simp [h1, h2]
  · simp [h1]

private lemma partrec_postWitness : Partrec postWitness :=
  Partrec.rfindOpt computable_postStep

theorem rePred_postSimple : REPred postSimple := by
  rcases Code.exists_code.mp (Partrec.nat_iff.mp partrec_postWitness) with ⟨cw, hcw⟩
  have htest : Computable₂ (fun y p : ℕ =>
      decide (Code.evaln (Nat.unpair p).1 cw (Nat.unpair p).2 = some y)) := by
    have hy : Computable (fun q : ℕ × ℕ => q.1) := Computable.fst
    have hp : Computable (fun q : ℕ × ℕ => q.2) := Computable.snd
    have hs : Computable (fun q : ℕ × ℕ => (Nat.unpair q.2).1) :=
      Computable.fst.comp (Computable.unpair.comp hp)
    have he : Computable (fun q : ℕ × ℕ => (Nat.unpair q.2).2) :=
      Computable.snd.comp (Computable.unpair.comp hp)
    have hev : Computable (fun q : ℕ × ℕ => Code.evaln (Nat.unpair q.2).1 cw (Nat.unpair q.2).2) :=
      (Code.primrec_evaln.to_comp.comp
        (Computable.pair (Computable.pair hs (Computable.const cw)) he)).of_eq fun _ => rfl
    exact Computable₂.mk
      ((Primrec.eq.decide.to_comp.comp hev (Computable.option_some.comp hy)).of_eq
        fun _ => rfl)
  refine (rePred_of_exists_computable_bool htest).of_eq fun y => ?_
  constructor
  · rintro ⟨p, hp⟩
    have heq : Code.evaln (Nat.unpair p).1 cw (Nat.unpair p).2 = some y := of_decide_eq_true hp
    refine ⟨(Nat.unpair p).2, ?_⟩
    rw [← hcw]
    exact Code.evaln_sound heq
  · rintro ⟨e, hy⟩
    rw [← hcw] at hy
    rcases Code.evaln_complete.mp hy with ⟨s, hs⟩
    refine ⟨Nat.pair s e, ?_⟩
    have hs' : Code.evaln s cw e = some y := Option.mem_def.mp hs
    simp [Nat.unpair_pair, hs']

private lemma postWitness_gt_two_mul {e y : ℕ} (hy : y ∈ postWitness e) : 2 * e < y := by
  rcases Nat.rfindOpt_spec hy with ⟨t, ht⟩
  dsimp only [postStep] at ht
  split_ifs at ht with hcond
  · have hEq : y = (Nat.unpair t).2 := Option.some.inj (Option.mem_def.mp ht).symm
    exact hEq ▸ hcond.1
  · simp at ht

private lemma postWitness_mem_reSet {e y : ℕ} (hy : y ∈ postWitness e) : reSet e y := by
  rcases Nat.rfindOpt_spec hy with ⟨t, ht⟩
  dsimp only [postStep] at ht
  split_ifs at ht with hcond
  · have hEq : y = (Nat.unpair t).2 := Option.some.inj (Option.mem_def.mp ht).symm
    rcases Option.isSome_iff_exists.mp hcond.2 with ⟨v, hv⟩
    exact hEq ▸ Part.dom_iff_mem.mpr ⟨v, Code.evaln_sound hv⟩
  · simp at ht

/-- **Post's Simple Set Theorem (1944)**: `postSimple` is a simple r.e. set. -/
theorem isSimple_postSimple : IsSimple postSimple := by
  classical
  refine ⟨rePred_postSimple, ?_, ?_⟩
  · -- `{x | ¬ postSimple x}` is infinite: for every `m`, at most `m` elements of `range (2 * m)`
    -- lie in `postSimple`, so at least `m` elements of `range (2 * m)` lie outside `postSimple`.
    intro hfin
    let F : Finset ℕ := hfin.toFinset
    let m := F.card + 1
    let Sfin : Finset ℕ := (Finset.range (2 * m)).filter (fun y => postSimple y)
    let Cfin : Finset ℕ := (Finset.range (2 * m)).filter (fun y => ¬ postSimple y)
    have hdisj : Sfin.card + Cfin.card = 2 * m := by
      have hd : Disjoint Sfin Cfin := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        exact (Finset.mem_filter.mp hy2).2 (Finset.mem_filter.mp hy1).2
      have hu : Sfin ∪ Cfin = Finset.range (2 * m) := by
        ext y
        simp only [Sfin, Cfin, Finset.mem_union, Finset.mem_filter]
        tauto
      rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_range]
    have hex : ∀ y ∈ Sfin, ∃ e ∈ Finset.range m, y ∈ postWitness e := by
      intro y hy
      have hy_lt : y < 2 * m := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
      rcases (Finset.mem_filter.mp hy).2 with ⟨e, he⟩
      have h2e : 2 * e < y := postWitness_gt_two_mul he
      exact ⟨e, Finset.mem_range.mpr (by omega), he⟩
    let pick : ℕ → ℕ := fun y =>
      if h : y ∈ Sfin then (hex y h).choose else 0
    have hpick_maps : Set.MapsTo pick (Sfin : Set ℕ) (Finset.range m : Set ℕ) := by
      intro y hy
      have hy' : y ∈ Sfin := hy
      simp only [pick, Finset.mem_coe, hy', dite_true]
      exact (hex y hy').choose_spec.1
    have hpick_inj : Set.InjOn pick (Sfin : Set ℕ) := by
      intro y₁ hy₁ y₂ hy₂ hEq
      have hy₁' : y₁ ∈ Sfin := hy₁
      have hy₂' : y₂ ∈ Sfin := hy₂
      have h1 : y₁ ∈ postWitness (pick y₁) := by
        simpa [pick, hy₁'] using (hex y₁ hy₁').choose_spec.2
      have h2 : y₂ ∈ postWitness (pick y₂) := by
        simpa [pick, hy₂'] using (hex y₂ hy₂').choose_spec.2
      rw [hEq] at h1
      exact Part.mem_unique h1 h2
    have hSfin_le : Sfin.card ≤ m := by
      have hle := Finset.card_le_card_of_injOn pick hpick_maps hpick_inj
      simpa using hle
    have hCfin_le : Cfin.card ≤ F.card := by
      refine Finset.card_le_card fun y hy => ?_
      exact hfin.mem_toFinset.mpr (Finset.mem_filter.mp hy).2
    omega
  · -- Every r.e. subset of `¬ postSimple` is finite.
    intro B hB_re hB_sub
    by_contra hB_inf
    rcases rePred_iff_exists_reSet.mp hB_re with ⟨e, rfl⟩
    have hinf : Set.Infinite {x | reSet e x} := hB_inf
    have hnot_sub : ¬ {x | reSet e x} ⊆ (Finset.range (2 * e + 1) : Set ℕ) := fun hsub =>
      hinf ((Finset.range (2 * e + 1)).finite_toSet.subset hsub)
    rw [Set.not_subset] at hnot_sub
    rcases hnot_sub with ⟨x, hx_re, hx_not⟩
    have h2ex : 2 * e < x := by
      simp only [Finset.mem_coe, Finset.mem_range] at hx_not
      omega
    rcases Part.dom_iff_mem.mp hx_re with ⟨v, hv⟩
    rcases Code.evaln_complete.mp hv with ⟨s, hs⟩
    have hs' : Code.evaln s (ofNat Code e) x = some v := Option.mem_def.mp hs
    have hstep_some : x ∈ postStep e (Nat.pair s x) := by
      simp [postStep, Nat.unpair_pair, h2ex, hs']
    have hdom : (postWitness e).Dom :=
      Nat.rfindOpt_dom.mpr ⟨Nat.pair s x, x, hstep_some⟩
    rcases Part.dom_iff_mem.mp hdom with ⟨y, hy⟩
    exact hB_sub y (postWitness_mem_reSet hy) ⟨e, hy⟩

/-- **Post's Simple Set Theorem (1944)**: there exists a simple r.e. set. -/
theorem exists_simple_set : ∃ S : ℕ → Prop, IsSimple S :=
  ⟨postSimple, isSimple_postSimple⟩

/-- Post's separation of non-computable r.e. many-one degrees: there exists an r.e. predicate
that is neither computable nor many-one complete. -/
theorem exists_re_not_computable_not_manyOneComplete :
    ∃ S : ℕ → Prop, REPred S ∧ ¬ ComputablePred S ∧ ¬ (haltingSet ≤₀ S) :=
  ⟨postSimple, isSimple_postSimple.rePred, isSimple_postSimple.not_computablePred,
    isSimple_postSimple.not_haltingSet_manyOneReducible⟩

end TruthMines.Core.Computability.MyhillAndCreativeSets
