module

public import Mathlib.Computability.RE
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Data.List.OfFn
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Gurevich's conjecture on a logic for polynomial time: formal statement

This file only *states* the problem and checks that the notions involved are not vacuous.
It contains no resolution.

Source: Y. Gurevich, *Logic and the challenge of computer science*, in: Current Trends in
Theoretical Computer Science (E. Börger, ed.), Computer Science Press, 1988, pp. 1–57,
Section 7, Definitions 1.14–1.19, the Conjecture, Claim 2 and Theorem 1.14.

* A *graph logic* (Definition 1.17) is a recursive set of sentences together with a recursive,
  isomorphism-invariant satisfaction relation between finite graphs and sentences.
* It *captures polynomial time* (Definition 1.19) if (1) every class `MOD φ` is polynomial-time
  recognizable, **and moreover** a Turing machine produces, from `φ`, a polynomial-time *bounded*
  machine (a machine together with an explicit polynomial clock) recognizing `MOD φ`, and
  (2) every polynomial-time recognizable isomorphism-closed class of graphs is some `MOD φ`.
* **Conjecture (Gurevich).** No logic captures polynomial time.  By Theorem 1.14 of the source
  it suffices to consider graph logics, which is what is formalized here.  A "graph" is a finite
  structure with one binary relation.

The machine clause is stated in the equivalent single-algorithm form of Y. Chen and J. Flum,
*On p-optimal proof systems and logics for PTIME* (ICALP 2010), Definition 4: one algorithm decides
`G ⊨ φ`, and for every sentence it runs in time polynomial in the size of the graph
(`IsPBounded`, their "P-bounded"), with the polynomial computable from the sentence
(`IsEffectivelyPBounded`, their "effectively P-bounded", which is Gurevich's clause: hard-wire
the sentence into the algorithm, respectively run the produced clocked machine).

**Why the machine clause cannot be dropped.**  `IsLogicForP` alone (Chen–Flum Definition 4(a)) is
*satisfiable*: Gurevich's Claim 2 takes clocked machines as sentences and lets `G ⊨ M` hold iff
`M` is isomorphism-invariant on the graphs of the size of `G` and `M` accepts `G`.  A formal
resolution of the conjecture must therefore be about `CapturesPTIME` (or about the stronger
non-existence statement `ChenFlumConjecture2`), never about `IsLogicForP`.

**Machine model.**  Polynomial time is Mathlib's `Turing.TM2ComputableInPolyTime` /
`Turing.TM2OutputsInTime` for multi-stack machines `Turing.FinTM2`.  A `FinTM2` has finitely many
stacks, labels and internal states; its program can therefore write only finitely many symbols,
so this is the usual finite model even though only the input alphabet is required to be finite.

The last section contains sanity checks: the encoding of graphs is injective, a constant machine
shows that `PolyTimeRecognizable` and `IsEffectivelyPBounded` are inhabited, and the logic
without models is effectively P-bounded but is not a logic for P.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.GurevichLogicForPTIME

open Turing StateTransition

/-- A finite structure with one binary relation, on the universe `Fin card`. -/
structure FinGraph where
  /-- number of elements of the universe -/
  card : ℕ
  /-- the binary relation -/
  adj : Fin card → Fin card → Bool

namespace FinGraph

/-- Isomorphism of finite graphs. -/
def Iso (G H : FinGraph) : Prop :=
  ∃ e : Fin G.card ≃ Fin H.card, ∀ i j, H.adj (e i) (e j) = G.adj i j

lemma Iso.refl (G : FinGraph) : G.Iso G :=
  ⟨Equiv.refl _, fun _ _ => rfl⟩

lemma Iso.symm {G H : FinGraph} (h : G.Iso H) : H.Iso G := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun i j => ?_⟩
  have := he (e.symm i) (e.symm j)
  simpa using this.symm

lemma Iso.trans {G H K : FinGraph} (h₁ : G.Iso H) (h₂ : H.Iso K) : G.Iso K := by
  obtain ⟨e, he⟩ := h₁
  obtain ⟨f, hf⟩ := h₂
  exact ⟨e.trans f, fun i j => by simp [hf, he]⟩

/-- The adjacency matrix, row by row: position `j + card * i` holds `adj i j`. -/
def matrixBits (G : FinGraph) : List Bool :=
  List.ofFn fun p : Fin (G.card * G.card) =>
    G.adj (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2

/-- Standard encoding: the number of vertices in unary, a separator, then the adjacency matrix
row by row. -/
def encode (G : FinGraph) : List Bool :=
  List.replicate G.card true ++ false :: G.matrixBits

lemma matrixBits_length (G : FinGraph) : G.matrixBits.length = G.card * G.card := by
  simp [matrixBits]

lemma encode_length (G : FinGraph) : G.encode.length = G.card + 1 + G.card * G.card := by
  simp only [encode, List.length_append, List.length_replicate, List.length_cons,
    matrixBits_length]
  omega

lemma one_le_encode_length (G : FinGraph) : 1 ≤ G.encode.length := by
  rw [encode_length]
  omega

end FinGraph

/-- A class of finite graphs is closed under isomorphism. -/
def IsoClosed (K : Set FinGraph) : Prop :=
  ∀ G H : FinGraph, G.Iso H → G ∈ K → H ∈ K

open Classical in
/-- A class of finite graphs is polynomial-time recognizable: its characteristic function is
computed, on standard encodings, by a Turing machine within a polynomial number of steps. -/
def PolyTimeRecognizable (K : Set FinGraph) : Prop :=
  Nonempty (TM2ComputableInPolyTime FinGraph.encode (fun b : Bool => [b])
    (fun G : FinGraph => decide (G ∈ K)))

/-- Input of the model-checking algorithm: the sentence in unary, a separator, then the standard
encoding of the graph. -/
def encodeQuery (φ : ℕ) (G : FinGraph) : List Bool :=
  List.replicate φ true ++ false :: G.encode

/-- A graph logic (Gurevich, Definition 1.17); sentences are coded by natural numbers. -/
structure GraphLogic where
  /-- the set of sentences -/
  Sen : Set ℕ
  /-- the satisfaction relation -/
  Sat : FinGraph → ℕ → Prop
  /-- the set of sentences is recursive -/
  sen_recursive : ComputablePred fun φ : ℕ => φ ∈ Sen
  /-- the satisfaction relation is recursive -/
  sat_recursive : ComputablePred fun p : List Bool × ℕ =>
    ∃ G : FinGraph, G.encode = p.1 ∧ p.2 ∈ Sen ∧ Sat G p.2
  /-- satisfaction is invariant under isomorphism -/
  sat_iso : ∀ (G H : FinGraph) (φ : ℕ), G.Iso H → Sat G φ → Sat H φ

namespace GraphLogic

variable (L : GraphLogic)

/-- The class of models of a sentence. -/
def Mod (φ : ℕ) : Set FinGraph := {G | L.Sat G φ}

lemma isoClosed_mod (φ : ℕ) : IsoClosed (L.Mod φ) :=
  fun G H h hG => L.sat_iso G H φ h hG

/-- The *liberal* notion (Chen–Flum, Definition 4(a); Gurevich's Definition 1.19 with the machine
clause waived): the classes of models are exactly the polynomial-time recognizable
isomorphism-closed classes.  By Gurevich's Claim 2 this notion is satisfiable, so it is **not**
the notion in the conjecture. -/
def IsLogicForP : Prop :=
  (∀ φ ∈ L.Sen, PolyTimeRecognizable (L.Mod φ)) ∧
    ∀ K : Set FinGraph, IsoClosed K → PolyTimeRecognizable K → ∃ φ ∈ L.Sen, L.Mod φ = K

open Classical in
/-- `tm` decides `G ⊨ φ` on the input `encodeQuery φ G` within `G.encode.length ^ d + d` steps,
for every graph `G`. -/
def DecidesWithin (tm : FinTM2) (ein : tm.Γ tm.k₀ ≃ Bool) (eout : tm.Γ tm.k₁ ≃ Bool)
    (φ d : ℕ) : Prop :=
  ∀ G : FinGraph,
    Nonempty (TM2OutputsInTime tm ((encodeQuery φ G).map ein.symm)
      (some ([decide (L.Sat G φ)].map eout.symm)) (G.encode.length ^ d + d))

/-- Chen–Flum, Definition 4(b) ("P-bounded"): a single algorithm decides satisfaction and, for
every fixed sentence, runs in time polynomial in the size of the graph. -/
def IsPBounded : Prop :=
  ∃ (tm : FinTM2) (ein : tm.Γ tm.k₀ ≃ Bool) (eout : tm.Γ tm.k₁ ≃ Bool),
    ∀ φ ∈ L.Sen, ∃ d : ℕ, L.DecidesWithin tm ein eout φ d

/-- Chen–Flum, Definition 4(c) ("effectively P-bounded"), equivalently the machine clause of
Gurevich's Definition 1.19: moreover a polynomial clock is computable from the sentence. -/
def IsEffectivelyPBounded : Prop :=
  ∃ (tm : FinTM2) (ein : tm.Γ tm.k₀ ≃ Bool) (eout : tm.Γ tm.k₁ ≃ Bool) (clock : ℕ → ℕ),
    Computable clock ∧ ∀ φ ∈ L.Sen, L.DecidesWithin tm ein eout φ (clock φ)

/-- A graph logic captures polynomial time (Gurevich, Definition 1.19). -/
def CapturesPTIME : Prop :=
  L.IsLogicForP ∧ L.IsEffectivelyPBounded

lemma IsEffectivelyPBounded.isPBounded {L : GraphLogic} (h : L.IsEffectivelyPBounded) :
    L.IsPBounded := by
  obtain ⟨tm, ein, eout, clock, -, h⟩ := h
  exact ⟨tm, ein, eout, fun φ hφ => ⟨clock φ, h φ hφ⟩⟩

end GraphLogic

/-- **Gurevich's conjecture** (1988): no (graph) logic captures polynomial time. -/
def GurevichConjecture : Prop :=
  ¬ ∃ L : GraphLogic, L.CapturesPTIME

/-- Conjecture 2 of Chen and Flum (2010): there is no P-bounded logic for P.  It asserts the
non-existence of a formally weaker object, so it implies Gurevich's conjecture; the converse
implication is not known. -/
def ChenFlumConjecture2 : Prop :=
  ¬ ∃ L : GraphLogic, L.IsLogicForP ∧ L.IsPBounded

theorem ChenFlumConjecture2.gurevichConjecture (h : ChenFlumConjecture2) : GurevichConjecture :=
  fun ⟨L, hL, hb⟩ => h ⟨L, hL, hb.isPBounded⟩

/-! ## Sanity checks -/

section Sanity

lemma replicate_true_append_false_inj {n m : ℕ} {l₁ l₂ : List Bool}
    (h : List.replicate n true ++ false :: l₁ = List.replicate m true ++ false :: l₂) :
    n = m ∧ l₁ = l₂ := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => simpa using h
    | succ m => simp [List.replicate_succ] at h
  | succ n ih =>
    cases m with
    | zero => simp [List.replicate_succ] at h
    | succ m =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨rfl, rfl⟩ := ih h
      exact ⟨rfl, rfl⟩

/-- The standard encoding determines the graph. -/
theorem FinGraph.encode_injective : Function.Injective FinGraph.encode := by
  rintro ⟨n, a⟩ ⟨m, b⟩ h
  obtain ⟨rfl, h⟩ := replicate_true_append_false_inj h
  simp only [FinGraph.matrixBits] at h
  have h' := List.ofFn_injective h
  congr 1
  funext i j
  have := congrFun h' (finProdFinEquiv (i, j))
  simpa using this

/-- Program of `constTM`: pop the input stack until it is empty, then push `c` on the output
stack and halt. -/
def constProg (c : Bool) : Unit → TM2.Stmt (fun _ : Bool => Bool) Unit Bool := fun _ =>
  .pop false (fun _ o => o.isSome)
    (.branch (fun v => v) (.goto fun _ => ())
      (.push true (fun _ => c) .halt))

/-- A two-stack machine that empties its input stack and then outputs the constant `c`. -/
def constTM (c : Bool) : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := fun _ => Bool
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  m := constProg c

lemma constProg_evals (c : Bool) :
    ∀ (xs : List Bool) (v : Bool) (S : Bool → List Bool), S false = xs → S true = [] →
      (flip bind (TM2.step (constProg c)))^[xs.length + 1]
          (some (⟨some (), v, S⟩ : TM2.Cfg (fun _ : Bool => Bool) Unit Bool)) =
        some ⟨none, false, fun k => if k then [c] else []⟩
  | [], v, S, h0, h1 => by
      have hS : Function.update (Function.update S false ([] : List Bool)) true [c] =
          fun k => if k then [c] else [] := by
        funext k
        cases k <;> simp [Function.update]
      simp [flip, TM2.step, constProg, TM2.stepAux, h0, h1, hS]
  | x :: rest, v, S, h0, h1 => by
      have hstep : flip bind (TM2.step (constProg c))
          (some (⟨some (), v, S⟩ : TM2.Cfg (fun _ : Bool => Bool) Unit Bool)) =
            some ⟨some (), true, Function.update S false rest⟩ := by
        simp [flip, TM2.step, constProg, TM2.stepAux, h0]
      rw [List.length_cons, Function.iterate_succ_apply, hstep]
      exact constProg_evals c rest true _ (Function.update_self ..) (by simp [h1])

lemma constTM_evals (c : Bool) (xs : List Bool) :
    (flip bind (constTM c).step)^[xs.length + 1] (some (initList (constTM c) xs)) =
      Option.map (haltList (constTM c)) (some [c]) := by
  have hstk : (haltList (constTM c) [c]).stk = fun k : Bool => if k then [c] else [] := by
    funext k
    cases k <;> rfl
  change _ = some (⟨none, false, (haltList (constTM c) [c]).stk⟩ :
    TM2.Cfg (fun _ : Bool => Bool) Unit Bool)
  rw [hstk]
  exact constProg_evals c xs false (initList (constTM c) xs).stk rfl rfl

/-- On every input `xs` the machine `constTM c` halts with output `[c]` after `xs.length + 1`
steps. -/
def constTMOutputsInTime (c : Bool) (xs : List Bool) :
    TM2OutputsInTime (constTM c) xs (some [c]) (xs.length + 1) :=
  EvalsToInTime.mk ⟨xs.length + 1, constTM_evals c xs⟩ le_rfl

/-- Transport a timed computation along equalities of input and output, and weaken the time
bound. -/
def outputsInTimeCongr {tm : FinTM2} {l₁ l₂ : List (tm.Γ tm.k₀)}
    {o₁ o₂ : Option (List (tm.Γ tm.k₁))} {m₁ m₂ : ℕ} (h : TM2OutputsInTime tm l₁ o₁ m₁)
    (hl : l₁ = l₂) (ho : o₁ = o₂) (hm : m₁ ≤ m₂) : TM2OutputsInTime tm l₂ o₂ m₂ := by
  subst hl
  subst ho
  exact EvalsToInTime.mk h.toEvalsTo (h.steps_le_m.trans hm)

open Classical in
lemma polyTimeRecognizable_of_decide_eq {K : Set FinGraph} (c : Bool)
    (hK : ∀ G : FinGraph, decide (G ∈ K) = c) : PolyTimeRecognizable K := by
  refine ⟨{ tm := constTM c
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.X + 1
            outputsFun := fun G => ?_ }⟩
  refine outputsInTimeCongr (constTMOutputsInTime c G.encode) ?_ ?_ ?_
  · exact (List.map_id _).symm
  · exact congrArg (fun b : Bool => some [b]) (hK G).symm
  · simp

/-- The class of all finite graphs is polynomial-time recognizable. -/
theorem polyTimeRecognizable_univ : PolyTimeRecognizable Set.univ :=
  polyTimeRecognizable_of_decide_eq true fun _ => by simp

/-- The empty class is polynomial-time recognizable. -/
theorem polyTimeRecognizable_empty : PolyTimeRecognizable ∅ :=
  polyTimeRecognizable_of_decide_eq false fun _ => by simp

/-- The logic without models: every natural number is a sentence, and no graph satisfies any
sentence. -/
def emptyLogic : GraphLogic where
  Sen := Set.univ
  Sat := fun _ _ => False
  sen_recursive :=
    ComputablePred.computable_iff.2 ⟨fun _ => true, Computable.const true, by funext φ; simp⟩
  sat_recursive :=
    ComputablePred.computable_iff.2 ⟨fun _ => false, Computable.const false, by funext p; simp⟩
  sat_iso := fun _ _ _ _ h => h

/-- The machine clause is satisfiable: the logic without models is effectively P-bounded. -/
theorem emptyLogic_isEffectivelyPBounded : emptyLogic.IsEffectivelyPBounded := by
  classical
  refine ⟨constTM false, Equiv.refl Bool, Equiv.refl Bool, fun φ => φ + 2, ?_,
    fun φ _ G => ⟨?_⟩⟩
  · exact (Primrec.nat_add.comp Primrec.id (Primrec.const 2)).to_comp
  · have h := constTMOutputsInTime false (encodeQuery φ G)
    have hlen : (encodeQuery φ G).length + 1 ≤ G.encode.length ^ (φ + 2) + (φ + 2) := by
      have h1 : 1 ≤ G.encode.length := G.one_le_encode_length
      have h2 : G.encode.length ≤ G.encode.length ^ (φ + 2) := Nat.le_self_pow (by omega) _
      simp only [encodeQuery, List.length_append, List.length_replicate, List.length_cons]
      omega
    have e2 : decide (emptyLogic.Sat G φ) = false := decide_eq_false_iff_not.2 fun hsat => hsat
    refine outputsInTimeCongr h ?_ ?_ hlen
    · exact (List.map_id _).symm
    · exact congrArg (fun b : Bool => some [b]) e2.symm

/-- Clause (2) of `IsLogicForP` has content: the logic without models misses the class of all
graphs. -/
theorem not_emptyLogic_isLogicForP : ¬ emptyLogic.IsLogicForP := by
  rintro ⟨-, h⟩
  obtain ⟨φ, -, hφ⟩ := h Set.univ (fun _ _ _ _ => trivial) polyTimeRecognizable_univ
  have hmem : (⟨0, Fin.elim0⟩ : FinGraph) ∈ emptyLogic.Mod φ := hφ ▸ Set.mem_univ _
  exact hmem

end Sanity

end TruthMines.GurevichLogicForPTIME
