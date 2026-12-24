/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Computability.Encoding
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Rat.Defs
public import TruthMines.Core.Complexity.CookLevin.Classes
public import TruthMines.Core.OperatorTheory.ManyBody.Kitaev.Verifier

/-!
# Target Statement Specification: The Quantum PCP Conjecture (Open Quantum Problem A6)

Self-contained formal specification of the constant-promise-gap Quantum PCP Conjecture
(Open Quantum Problem A6; fixed-threshold normalized `0 ≼ h_i ≼ I` strengthening of Aharonov, Arad,
and Vidick, *ACM SIGACT News* **44**(2), 47–79 (2013), `arXiv:1309.7495`, Definition 1.1 (p. 4),
Conjecture 1.3 (p. 6), and the paragraph after Conjecture 1.4 with Footnote 5 (p. 6); Buhrman,
Helsen, and Weggemans, *Quantum* **9**, 1791 (2025), `arXiv:2403.04841`, Section 1.2.2), depending
exclusively on `Mathlib.*` and `TruthMines.Core.*`:

* `PromiseProblem`, `UnivGate`, `evalUnivGate`, `evalUnivCircuit`, `CircuitSym`: self-contained
  promise-problem container and exact universal elementary gate set
  `{H, S, S†, T, T†, X, Z, CNOT, Toffoli}` with lossless flat serialization over `CircuitSym`.
* `LocalHamiltonianData d` and `LocalHamiltonianPromise d k a b`: `n`-qudit normalized
  `k`-local Hamiltonians `H = m⁻¹ ∑_{i=1}^m h_i` (`n ≥ 1`, `m ≥ 1`, `0 ≼ h_i ≼ I`) lifted via
  `Kitaev.inflate`, serialized injectively over `LHSym` with unary `n` and binary entries in
  `ℚ(i, √2)`.
* `InQMA`, `QuantumPolyTimeReducible`, `QMAHardQuantum`, and `Claim.QuantumPCPConjecture : Prop`:
  uniform polynomial-time `QMA` promise class (`completeness ≥ 2/3`, `soundness ≤ 1/3`), uniform
  quantum polynomial-time (`BQP`) promise reductions (`BQPSamplerData`), and `QMA`-hardness of
  `LocalHamiltonianPromise d k a b` for fixed `k ≥ 1`, `d ≥ 2`, `0 ≤ a < b ≤ 1`.

Sanity witnesses, classical Karp reduction hierarchy (`QuantumPCPConjecture_Karp`), `Kitaev.lift`
compatibility, complexity-collapse bridges, gap-amplification bridges, and finite-dimensional
structural obstructions live in `TruthMines.Results.QuantumPCP.Bridges`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.QuantumPCP

open Computability Turing
open scoped BigOperators Matrix ComplexOrder
open TruthMines.Core.Complexity.CookLevin
open TruthMines.Core.OperatorTheory.ManyBody

/-! ## 1. Promise Problems and Self-Contained Universal Quantum Gate Circuits -/

/-- A promise problem over an instance type `X` with disjoint `yes` and `no` sets. -/
structure PromiseProblem (X : Type*) where
  yes : Set X
  no : Set X
  disjoint : Disjoint yes no

/-- Computational basis of an `n`-qubit register. -/
abbrev QubitBasis (n : ℕ) : Type := Fin n → Bool

/-- Update wire `a` of an `N`-qubit computational-basis configuration `x`. -/
def updateWire {N : ℕ} (x : QubitBasis N) (a : Fin N) (v : Bool) : QubitBasis N :=
  fun i => if i = a then v else x i

/-- Standard elementary universal quantum gate set `{H, S, S†, T, T†, X, Z, CNOT, Toffoli}` on `N`
wires. -/
inductive UnivGate (N : ℕ) : Type
  | hadamard (a : Fin N)
  | phaseS (a : Fin N)
  | phaseSdg (a : Fin N)
  | phaseT (a : Fin N)
  | phaseTdg (a : Fin N)
  | pauliX (a : Fin N)
  | pauliZ (a : Fin N)
  | cnot (ctrl targ : Fin N) (hne : ctrl ≠ targ)
  | toffoli (c₁ c₂ targ : Fin N) (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ targ) (h₂t : c₂ ≠ targ)
  deriving DecidableEq

/-- Exact `2^N × 2^N` unitary matrix semantics of an elementary gate `UnivGate N`. -/
noncomputable def evalUnivGate {N : ℕ} (g : UnivGate N) :
    Matrix (QubitBasis N) (QubitBasis N) ℂ :=
  match g with
  | .hadamard a =>
      Matrix.of fun x y =>
        if ∀ i : Fin N, i ≠ a → x i = y i then
          ((1 / Real.sqrt 2 : ℝ) : ℂ) * (if x a && y a then -1 else 1)
        else 0
  | .phaseS a =>
      Matrix.of fun x y => if x = y then (if y a then Complex.I else 1) else 0
  | .phaseSdg a =>
      Matrix.of fun x y => if x = y then (if y a then -Complex.I else 1) else 0
  | .phaseT a =>
      Matrix.of fun x y =>
        if x = y then
          if y a then ((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 + Complex.I) else 1
        else 0
  | .phaseTdg a =>
      Matrix.of fun x y =>
        if x = y then
          if y a then ((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 - Complex.I) else 1
        else 0
  | .pauliX a =>
      Matrix.of fun x y => if x = updateWire y a (!y a) then 1 else 0
  | .pauliZ a =>
      Matrix.of fun x y => if x = y then (if y a then -1 else 1) else 0
  | .cnot ctrl targ _ =>
      Matrix.of fun x y => if x = updateWire y targ (xor (y ctrl) (y targ)) then 1 else 0
  | .toffoli c₁ c₂ targ _ _ _ =>
      Matrix.of fun x y =>
        if x = updateWire y targ (xor (y c₁ && y c₂) (y targ)) then 1 else 0

/-- Unitary matrix evaluated by running `C : List (UnivGate N)` from head to tail. -/
noncomputable def evalUnivCircuit {N : ℕ} (C : List (UnivGate N)) :
    Matrix (QubitBasis N) (QubitBasis N) ℂ :=
  C.foldl (fun acc g => evalUnivGate g * acc) 1

/-- Finite tape alphabet for lossless flat serialization of `UnivGate` circuits. -/
inductive CircuitSym : Type
  | tick
  | sep
  | stageSep
  | opH
  | opS
  | opSdg
  | opT
  | opTdg
  | opX
  | opZ
  | opCNOT
  | opToffoli
  deriving DecidableEq, Repr

instance : Inhabited CircuitSym := ⟨.sep⟩

instance : Fintype CircuitSym where
  elems := {.tick, .sep, .stageSep, .opH, .opS, .opSdg, .opT, .opTdg, .opX, .opZ, .opCNOT,
    .opToffoli}
  complete x := by cases x <;> simp

/-- Unary natural-number field `1^n,` in `CircuitSym`. -/
def encodeNatField (n : ℕ) : List CircuitSym :=
  List.replicate n .tick ++ [.sep]

/-- Flat gate-by-gate serialization of `UnivGate N` over `CircuitSym`. -/
def encodeUnivGate {N : ℕ} (g : UnivGate N) : List CircuitSym :=
  match g with
  | .hadamard a => .opH :: encodeNatField a.val
  | .phaseS a => .opS :: encodeNatField a.val
  | .phaseSdg a => .opSdg :: encodeNatField a.val
  | .phaseT a => .opT :: encodeNatField a.val
  | .phaseTdg a => .opTdg :: encodeNatField a.val
  | .pauliX a => .opX :: encodeNatField a.val
  | .pauliZ a => .opZ :: encodeNatField a.val
  | .cnot c t _ => .opCNOT :: (encodeNatField c.val ++ encodeNatField t.val)
  | .toffoli c₁ c₂ t _ _ _ =>
      .opToffoli :: (encodeNatField c₁.val ++ encodeNatField c₂.val ++ encodeNatField t.val)

/-! ## 2. Qudit `k`-Local Hamiltonians `H = m⁻¹ ∑_{i=1}^m h_i` (`0 ≼ h_i ≼ I`) -/

/-- Exact matrix entry `(r₀ + r₁ √2) + i (s₀ + s₁ √2) ∈ ℚ(i, √2) ⊂ ℂ`.
Restricting target local-term entries to `ℚ(i, √2)` defines a subproblem of general polynomial-bit
algebraic or rational-imaginary local Hamiltonians (while directly covering Clifford+T and
Feynman–Kitaev terms), so proving `QMA`-hardness (`Claim.QuantumPCPConjecture`) over `ℚ(i, √2)`
implies `QMA`-hardness for larger entry families. -/
abbrev AlgEntry : Type := ℚ × ℚ × ℚ × ℚ

/-- Complex evaluation of an `AlgEntry`. -/
noncomputable def AlgEntry.toComplex (e : AlgEntry) : ℂ :=
  (e.1 : ℂ) + (e.2.1 : ℂ) * Real.sqrt 2 +
    Complex.I * ((e.2.2.1 : ℂ) + (e.2.2.2 : ℂ) * Real.sqrt 2)

/-- Computational basis of `n` qudits of local dimension `d`. -/
abbrev QuditBasis (d n : ℕ) : Type := Fin n → Fin d

/-- Computational basis on a subset `S` of qudit sites. -/
abbrev OnQudits (d : ℕ) {n : ℕ} (S : Finset (Fin n)) : Type := { j : Fin n // j ∈ S } → Fin d

/-- Syntactic local Hamiltonian term supported on `sites ⊆ Fin n`. -/
structure LocalTermData (d n : ℕ) where
  sites : Finset (Fin n)
  entries : Matrix (OnQudits d sites) (OnQudits d sites) AlgEntry

/-- Lift a local term to the full `n`-qudit Hilbert space via `Kitaev.inflate`. -/
noncomputable def LocalTermData.toMatrix {d n : ℕ} (t : LocalTermData d n) :
    Matrix (QuditBasis d n) (QuditBasis d n) ℂ :=
  Kitaev.inflate (Equiv.piEquivPiSubtypeProd (fun j : Fin n => j ∈ t.sites) (fun _ => Fin d))
    (t.entries.map AlgEntry.toComplex)

/-- Finite description of an `n`-qudit local Hamiltonian `H = m⁻¹ ∑_{i=1}^m h_i`. -/
structure LocalHamiltonianData (d : ℕ) where
  n : ℕ
  terms : List (LocalTermData d n)

/-- `I` is a valid `k`-local normalized Hamiltonian if `n ≥ 1`, `m ≥ 1`, and every term `h_i` acts
on at most `k` qudits and satisfies `0 ≼ h_i ≼ I` in the Loewner positive-semidefinite order. -/
def LocalHamiltonianData.IsValid {d : ℕ} (k : ℕ) (I : LocalHamiltonianData d) : Prop :=
  1 ≤ I.n ∧ 1 ≤ I.terms.length ∧
    ∀ t ∈ I.terms, t.sites.card ≤ k ∧ t.toMatrix.PosSemidef ∧ (1 - t.toMatrix).PosSemidef

/-- Normalized `n`-qudit Hamiltonian `H = m⁻¹ ∑_{i=1}^m h_i`. -/
noncomputable def LocalHamiltonianData.hamiltonian {d : ℕ} (I : LocalHamiltonianData d) :
    Matrix (QuditBasis d I.n) (QuditBasis d I.n) ℂ :=
  (((I.terms.length : ℝ)⁻¹ : ℝ) : ℂ) • (I.terms.map LocalTermData.toMatrix).sum

/-- Ground-state energy upper bound `λ_min(H) ≤ a` via unit-norm Rayleigh quotient. -/
def HasGroundEnergyAtMost {ι : Type*} [Fintype ι] (H : Matrix ι ι ℂ) (a : ℝ) : Prop :=
  ∃ ψ : ι → ℂ, Kitaev.vectorNormSq ψ = 1 ∧ Kitaev.energy H ψ ≤ a

/-- Ground-state energy lower bound `λ_min(H) ≥ b` across the full Hilbert space. -/
def HasGroundEnergyAtLeast {ι : Type*} [Fintype ι] (H : Matrix ι ι ℂ) (b : ℝ) : Prop :=
  ∀ ψ : ι → ℂ, b * Kitaev.vectorNormSq ψ ≤ Kitaev.energy H ψ

theorem not_groundEnergyAtMost_and_atLeast {ι : Type*} [Fintype ι]
    (H : Matrix ι ι ℂ) {a b : ℝ} (hab : a < b) :
    ¬ (HasGroundEnergyAtMost H a ∧ HasGroundEnergyAtLeast H b) := by
  rintro ⟨⟨ψ, hnorm, hle⟩, hge⟩
  have h1 := hge ψ
  rw [hnorm, mul_one] at h1
  linarith

/-! ## 3. Injective Finite-Alphabet Serialization of `LocalHamiltonianData` -/

/-- Finite tape alphabet for `LocalHamiltonianData` (unary site counts, binary rational entries). -/
inductive LHSym : Type
  | bit (b : Bool)
  | tick
  | neg
  | sep
  | termSep
  deriving DecidableEq, Repr

instance : Inhabited LHSym := ⟨.sep⟩

instance : Fintype LHSym where
  elems := {.bit false, .bit true, .tick, .neg, .sep, .termSep}
  complete x := by cases x with | bit b => cases b <;> simp | _ => simp

/-- Unary field `1^u,` bounding system size and site indices linearly in output length. -/
def encodeUnary (u : ℕ) : List LHSym := List.replicate u .tick ++ [.sep]

/-- Binary natural-number field `bin(u),` via `Computability.encodingNatBool`. -/
def encodeBinNat (u : ℕ) : List LHSym := (encodingNatBool.encode u).map .bit ++ [.sep]

/-- Binary signed-integer field. -/
def encodeBinInt (z : ℤ) : List LHSym :=
  (if z < 0 then [.neg] else []) ++ encodeBinNat z.natAbs

/-- Binary rational field `(q.num, q.den)`. -/
def encodeRat (q : ℚ) : List LHSym := encodeBinInt q.num ++ encodeBinNat q.den

/-- Binary encoding of an `AlgEntry ∈ ℚ(i, √2)`. -/
def encodeAlgEntry (e : AlgEntry) : List LHSym :=
  encodeRat e.1 ++ encodeRat e.2.1 ++ encodeRat e.2.2.1 ++ encodeRat e.2.2.2

/-- Deterministic lexicographic enumeration of `Fin r → Fin d`. -/
def allFinTuples (d : ℕ) : (r : ℕ) → List (Fin r → Fin d)
  | 0 => [Fin.elim0]
  | r + 1 =>
      (List.finRange d).flatMap fun a =>
        (allFinTuples d r).map fun f => Fin.cons a f

private lemma mem_allFinTuples (d : ℕ) : ∀ (r : ℕ) (u : Fin r → Fin d), u ∈ allFinTuples d r
  | 0, u => by
      simp only [allFinTuples, List.mem_singleton]; funext i; exact i.elim0
  | r + 1, u => by
      simp only [allFinTuples, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
      exact ⟨u 0, Fin.tail u, mem_allFinTuples d r (Fin.tail u), Fin.cons_self_tail u⟩

/-- Canonical enumeration of `OnQudits d S` in site-sorted order. -/
def allOnQudits (d : ℕ) {n : ℕ} (S : Finset (Fin n)) : List (OnQudits d S) :=
  let e := S.orderIsoOfFin rfl
  (allFinTuples d S.card).map fun f j => f (e.symm j)

private lemma mem_allOnQudits (d : ℕ) {n : ℕ} (S : Finset (Fin n)) (u : OnQudits d S) :
    u ∈ allOnQudits d S := by
  simp only [allOnQudits, List.mem_map]
  refine ⟨fun i => u ((S.orderIsoOfFin rfl) i), mem_allFinTuples d S.card _, ?_⟩
  funext j; simp

/-- All pairs `(u, v)` from a list `l`. -/
def allPairs {α : Type*} (l : List α) : List (α × α) :=
  l.flatMap fun u => l.map fun v => (u, v)

private lemma mem_allPairs {α : Type*} {l : List α} {a b : α} (ha : a ∈ l) (hb : b ∈ l) :
    (a, b) ∈ allPairs l := by
  simp only [allPairs, List.mem_flatMap, List.mem_map]
  exact ⟨a, ha, b, hb, rfl⟩

/-- Serialize the `d^|S| × d^|S|` matrix entries of a local term supported on `S`. -/
def encodeTermEntries (d : ℕ) {n : ℕ} (S : Finset (Fin n))
    (M : Matrix (OnQudits d S) (OnQudits d S) AlgEntry) : List LHSym :=
  ((allPairs (allOnQudits d S)).flatMap fun p => encodeAlgEntry (M p.1 p.2)) ++ [.termSep]

/-- Serialize a single `LocalTermData d n`: sorted site list followed by `d^|S| × d^|S|` entries. -/
def encodeLocalTerm {d n : ℕ} (t : LocalTermData d n) : List LHSym :=
  encodeUnary t.sites.card ++
    ((t.sites.sort (· ≤ ·)).flatMap fun j => encodeUnary j.val) ++
    encodeTermEntries d t.sites t.entries

/-- Serialize `I : LocalHamiltonianData d` over `LHSym`. -/
def encodeLHInstance (d : ℕ) (I : LocalHamiltonianData d) : List LHSym :=
  encodeUnary I.n ++ (I.terms.flatMap encodeLocalTerm)

theorem take_drop_sep_inj {α : Type} {p : α → Bool} {a₁ a₂ r₁ r₂ : List α}
    (ha₁ : ∀ x ∈ a₁, p x = true) (ha₂ : ∀ x ∈ a₂, p x = true)
    {s : α} (hs : p s = false)
    (h : (a₁ ++ [s]) ++ r₁ = (a₂ ++ [s]) ++ r₂) :
    a₁ = a₂ ∧ r₁ = r₂ := by
  induction a₁ generalizing a₂ with
  | nil =>
      cases a₂ with
      | nil => simpa using h
      | cons y _ =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
          have hy := ha₂ y (List.mem_cons_self ..); rw [← h.1, hs] at hy; cases hy
  | cons x xs ih =>
      cases a₂ with
      | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
          have hx := ha₁ x (List.mem_cons_self ..); rw [h.1, hs] at hx; cases hx
      | cons y ys =>
          simp only [List.cons_append, List.cons.injEq] at h
          obtain ⟨rfl, hrest⟩ := h
          obtain ⟨rfl, rfl⟩ := ih (fun z hz => ha₁ z (List.mem_cons_of_mem _ hz))
            (fun z hz => ha₂ z (List.mem_cons_of_mem _ hz)) hrest
          exact ⟨rfl, rfl⟩

private lemma encodeUnary_append_inj {u₁ u₂ : ℕ} {r₁ r₂ : List LHSym}
    (h : encodeUnary u₁ ++ r₁ = encodeUnary u₂ ++ r₂) : u₁ = u₂ ∧ r₁ = r₂ := by
  unfold encodeUnary at h
  obtain ⟨hl, hr⟩ := take_drop_sep_inj (p := fun x : LHSym => x != LHSym.sep)
    (fun x hx => by rw [List.mem_replicate] at hx; rw [hx.2]; rfl)
    (fun x hx => by rw [List.mem_replicate] at hx; rw [hx.2]; rfl)
    (s := LHSym.sep) rfl h
  exact ⟨by simpa using congrArg List.length hl, hr⟩

private lemma encodeBinNat_append_inj {u₁ u₂ : ℕ} {r₁ r₂ : List LHSym}
    (h : encodeBinNat u₁ ++ r₁ = encodeBinNat u₂ ++ r₂) : u₁ = u₂ ∧ r₁ = r₂ := by
  unfold encodeBinNat at h
  obtain ⟨hl, hr⟩ := take_drop_sep_inj (p := fun x : LHSym => x != LHSym.sep)
    (fun _ hx => by rcases List.mem_map.mp hx with ⟨b, _, rfl⟩; cases b <;> rfl)
    (fun _ hx => by rcases List.mem_map.mp hx with ⟨b, _, rfl⟩; cases b <;> rfl)
    (s := LHSym.sep) rfl h
  have hmap : Function.Injective (List.map LHSym.bit) :=
    List.map_injective_iff.mpr fun _ _ h => by injection h
  exact ⟨encodingNatBool.encode_injective (hmap hl), hr⟩

private lemma encodeBinInt_append_inj {z₁ z₂ : ℤ} {r₁ r₂ : List LHSym}
    (h : encodeBinInt z₁ ++ r₁ = encodeBinInt z₂ ++ r₂) : z₁ = z₂ ∧ r₁ = r₂ := by
  unfold encodeBinInt at h
  by_cases hz₁ : z₁ < 0 <;> by_cases hz₂ : z₂ < 0
  · simp only [hz₁, hz₂, ↓reduceIte, List.cons_append, List.cons.injEq, true_and] at h
    obtain ⟨ha, hr⟩ := encodeBinNat_append_inj h; exact ⟨by omega, hr⟩
  · simp only [hz₁, hz₂, ↓reduceIte, List.nil_append, List.cons_append] at h
    unfold encodeBinNat at h; cases henc : encodingNatBool.encode z₂.natAbs <;> simp [henc] at h
  · simp only [hz₁, hz₂, ↓reduceIte, List.nil_append, List.cons_append] at h
    unfold encodeBinNat at h; cases henc : encodingNatBool.encode z₁.natAbs <;> simp [henc] at h
  · simp only [hz₁, hz₂, ↓reduceIte, List.nil_append] at h
    obtain ⟨ha, hr⟩ := encodeBinNat_append_inj h; exact ⟨by omega, hr⟩

theorem encodeRat_append_inj {q₁ q₂ : ℚ} {r₁ r₂ : List LHSym}
    (h : encodeRat q₁ ++ r₁ = encodeRat q₂ ++ r₂) : q₁ = q₂ ∧ r₁ = r₂ := by
  simp only [encodeRat, List.append_assoc] at h
  obtain ⟨hn, h1⟩ := encodeBinInt_append_inj h
  obtain ⟨hd, hr⟩ := encodeBinNat_append_inj h1
  exact ⟨Rat.ext hn hd, hr⟩

private lemma encodeAlgEntry_append_inj {e₁ e₂ : AlgEntry} {r₁ r₂ : List LHSym}
    (h : encodeAlgEntry e₁ ++ r₁ = encodeAlgEntry e₂ ++ r₂) : e₁ = e₂ ∧ r₁ = r₂ := by
  simp only [encodeAlgEntry, List.append_assoc] at h
  obtain ⟨h1, h⟩ := encodeRat_append_inj h
  obtain ⟨h2, h⟩ := encodeRat_append_inj h
  obtain ⟨h3, h⟩ := encodeRat_append_inj h
  obtain ⟨h4, hr⟩ := encodeRat_append_inj h
  rcases e₁ with ⟨a₁, b₁, c₁, d₁⟩; rcases e₂ with ⟨a₂, b₂, c₂, d₂⟩
  dsimp at h1 h2 h3 h4; subst h1 h2 h3 h4; exact ⟨rfl, hr⟩

private lemma flatMap_encodeUnary_fin_inj {n : ℕ} :
    ∀ {l₁ l₂ : List (Fin n)} {r₁ r₂ : List LHSym},
      l₁.length = l₂.length →
      (l₁.flatMap fun j => encodeUnary j.val) ++ r₁ =
        (l₂.flatMap fun j => encodeUnary j.val) ++ r₂ →
      l₁ = l₂ ∧ r₁ = r₂
  | [], [], _, _, _, h => ⟨rfl, h⟩
  | _ :: _, [], _, _, hlen, _ => by simp at hlen
  | [], _ :: _, _, _, hlen, _ => by simp at hlen
  | x :: xs, y :: ys, r₁, r₂, hlen, h => by
      simp only [List.flatMap_cons, List.append_assoc] at h
      obtain ⟨hxy, hrest⟩ := encodeUnary_append_inj h
      obtain ⟨hxs, hr⟩ := flatMap_encodeUnary_fin_inj (by simpa using hlen) hrest
      exact ⟨congrArg₂ List.cons (Fin.ext hxy) hxs, hr⟩

private lemma flatMap_encodeAlgEntry_eq {α : Type*} (f g : α → AlgEntry) :
    ∀ (l : List α) {r₁ r₂ : List LHSym},
      (l.flatMap fun a => encodeAlgEntry (f a)) ++ r₁ =
        (l.flatMap fun a => encodeAlgEntry (g a)) ++ r₂ →
      (∀ a ∈ l, f a = g a) ∧ r₁ = r₂
  | [], _, _, h => ⟨(fun _ hm => by cases hm), h⟩
  | x :: xs, r₁, r₂, h => by
      simp only [List.flatMap_cons, List.append_assoc] at h
      obtain ⟨hx, hrest⟩ := encodeAlgEntry_append_inj h
      obtain ⟨hxs, hr⟩ := flatMap_encodeAlgEntry_eq f g xs hrest
      exact ⟨fun a ha => by
        rcases List.mem_cons.mp ha with rfl | hm
        · exact hx
        · exact hxs a hm, hr⟩

private lemma sites_of_encodeLocalTerm {d n : ℕ} {t₁ t₂ : LocalTermData d n}
    {r₁ r₂ : List LHSym}
    (h : encodeLocalTerm t₁ ++ r₁ = encodeLocalTerm t₂ ++ r₂) : t₁.sites = t₂.sites := by
  unfold encodeLocalTerm at h
  simp only [List.append_assoc] at h
  obtain ⟨hcard, h1⟩ := encodeUnary_append_inj h
  have hlen : (t₁.sites.sort (· ≤ ·)).length = (t₂.sites.sort (· ≤ ·)).length := by
    rw [Finset.length_sort, Finset.length_sort, hcard]
  obtain ⟨hsort, _⟩ := flatMap_encodeUnary_fin_inj hlen h1
  ext j
  rw [← Finset.mem_sort (r := (· ≤ ·)), ← Finset.mem_sort (r := (· ≤ ·)), hsort]

private lemma encodeTermEntries_append_inj {d n : ℕ} (S : Finset (Fin n))
    {M₁ M₂ : Matrix (OnQudits d S) (OnQudits d S) AlgEntry} {r₁ r₂ : List LHSym}
    (h : encodeTermEntries d S M₁ ++ r₁ = encodeTermEntries d S M₂ ++ r₂) :
    M₁ = M₂ ∧ r₁ = r₂ := by
  dsimp only [encodeTermEntries] at h
  rw [List.append_assoc, List.append_assoc] at h
  obtain ⟨hent, h3⟩ := flatMap_encodeAlgEntry_eq (fun p => M₁ p.1 p.2) (fun p => M₂ p.1 p.2)
    (allPairs (allOnQudits d S)) (r₁ := [.termSep] ++ r₁) (r₂ := [.termSep] ++ r₂) h
  injection h3 with _ hr
  exact ⟨funext fun u => funext fun v =>
    hent (u, v) (mem_allPairs (mem_allOnQudits d S u) (mem_allOnQudits d S v)), hr⟩

private lemma encodeLocalTerm_append_inj {d n : ℕ} {t₁ t₂ : LocalTermData d n}
    {r₁ r₂ : List LHSym}
    (h : encodeLocalTerm t₁ ++ r₁ = encodeLocalTerm t₂ ++ r₂) : t₁ = t₂ ∧ r₁ = r₂ := by
  have hsites : t₁.sites = t₂.sites := sites_of_encodeLocalTerm h
  cases t₁ with | mk S₁ M₁ =>
  cases t₂ with | mk S₂ M₂ =>
  change S₁ = S₂ at hsites
  subst hsites
  dsimp only [encodeLocalTerm] at h
  rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc] at h
  obtain ⟨_, h1⟩ := encodeUnary_append_inj h
  obtain ⟨_, h2⟩ :=
    flatMap_encodeUnary_fin_inj (l₁ := S₁.sort (· ≤ ·)) (l₂ := S₁.sort (· ≤ ·)) rfl h1
  obtain ⟨hM, hr⟩ := encodeTermEntries_append_inj S₁ h2
  exact ⟨congrArg (LocalTermData.mk S₁) hM, hr⟩

private lemma flatMap_encodeLocalTerm_inj {d n : ℕ} :
    ∀ (ts₁ ts₂ : List (LocalTermData d n)),
      ts₁.flatMap encodeLocalTerm = ts₂.flatMap encodeLocalTerm → ts₁ = ts₂
  | [], [] => fun _ => rfl
  | [], t₂ :: _ => fun h => by
      simp only [List.flatMap_nil, List.flatMap_cons] at h
      unfold encodeLocalTerm encodeUnary at h; cases t₂.sites.card <;> simp at h
  | t₁ :: _, [] => fun h => by
      simp only [List.flatMap_cons, List.flatMap_nil] at h
      unfold encodeLocalTerm encodeUnary at h; cases t₁.sites.card <;> simp at h
  | t₁ :: rest₁, t₂ :: rest₂ => fun h => by
      simp only [List.flatMap_cons] at h
      obtain ⟨rfl, hrest⟩ := encodeLocalTerm_append_inj h
      exact congrArg (List.cons t₁) (flatMap_encodeLocalTerm_inj rest₁ rest₂ hrest)

/-- `encodeLHInstance d` is strictly injective (lossless). -/
theorem encodeLHInstance_injective (d : ℕ) : Function.Injective (encodeLHInstance d) := by
  rintro ⟨n₁, ts₁⟩ ⟨n₂, ts₂⟩ h
  unfold encodeLHInstance at h
  obtain ⟨hn, hts⟩ := encodeUnary_append_inj h
  subst hn
  exact congrArg (LocalHamiltonianData.mk n₁) (flatMap_encodeLocalTerm_inj ts₁ ts₂ hts)

/-- The `k`-local Hamiltonian promise problem with local dimension `d ≥ 2` and thresholds `a < b`. -/
def LocalHamiltonianPromise (d k : ℕ) (a b : ℝ) (_hd : 2 ≤ d) (hab : a < b) :
    PromiseProblem (List LHSym) where
  yes := { s | ∃ I : LocalHamiltonianData d,
    encodeLHInstance d I = s ∧ I.IsValid k ∧ HasGroundEnergyAtMost I.hamiltonian a }
  no := { s | ∃ I : LocalHamiltonianData d,
    encodeLHInstance d I = s ∧ I.IsValid k ∧ HasGroundEnergyAtLeast I.hamiltonian b }
  disjoint := Set.disjoint_left.mpr fun _ ⟨I₁, h₁, _, hyes⟩ ⟨_, h₂, _, hno⟩ =>
    not_groundEnergyAtMost_and_atLeast I₁.hamiltonian hab
      ⟨hyes, encodeLHInstance_injective d (h₁.trans h₂.symm) ▸ hno⟩

/-! ## 4. Uniform `QMA`, Quantum Polynomial-Time Reductions, and `Claim.QuantumPCPConjecture` -/

/-- Concrete gate-level `QMA` verifier circuit over `UnivGate`. -/
structure QMAVerifierData where
  n : ℕ
  hn : 1 ≤ n
  ancillaCount : ℕ
  hAnc : ancillaCount ≤ n
  out : Fin n
  gates : List (UnivGate n)

/-- Initial state lies in `|0^ancillaCount⟩ ⊗ (ℂ²)^(n - ancillaCount)`. -/
def QMAVerifierData.IsAllowedWitness (D : QMAVerifierData) (w : QubitBasis D.n → ℂ) : Prop :=
  ∀ x : QubitBasis D.n, (∃ j : Fin D.n, j.val < D.ancillaCount ∧ x j = true) → w x = 0

/-- Acceptance probability mass of `D` on pure state `w`. -/
noncomputable def QMAVerifierData.acceptProb (D : QMAVerifierData) (w : QubitBasis D.n → ℂ) : ℝ :=
  Kitaev.vectorNormSq fun x => if x D.out = true then (evalUnivCircuit D.gates *ᵥ w) x else 0

/-- Lossless serialization of `QMAVerifierData` over `CircuitSym`. -/
def encodeQMAVerifier (D : QMAVerifierData) : List CircuitSym :=
  encodeNatField D.n ++ encodeNatField D.ancillaCount ++ encodeNatField D.out.val ++
    (D.gates.flatMap encodeUnivGate)

/-- Standard uniform `QMA` class (`completeness ≥ 2/3`, `soundness ≤ 1/3`) over binary promise
problems, generated in polynomial time by a `FinTM2`. -/
def InQMA (P : PromiseProblem (List Bool)) : Prop :=
  ∃ (pN pGates : Polynomial ℕ) (gen : List Bool → QMAVerifierData),
    Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) encodeQMAVerifier gen) ∧
    (∀ x : List Bool,
      (gen x).n ≤ pN.eval x.length ∧ (gen x).gates.length ≤ pGates.eval x.length) ∧
    (∀ x ∈ P.yes, ∃ w : QubitBasis (gen x).n → ℂ,
      (gen x).IsAllowedWitness w ∧ Kitaev.vectorNormSq w = 1 ∧
      (2 : ℝ) / 3 ≤ (gen x).acceptProb w) ∧
    (∀ x ∈ P.no, ∀ w : QubitBasis (gen x).n → ℂ,
      (gen x).IsAllowedWitness w →
      (gen x).acceptProb w ≤ ((1 : ℝ) / 3) * Kitaev.vectorNormSq w)

/-- Decode 3-bit blocks from a measured computational-basis bitstring until an end-of-output prefix
(`true :: true :: _`) or end of register is reached. -/
def decodeBitsToLHSym : List Bool → List LHSym
  | false :: false :: false :: rest => .bit false :: decodeBitsToLHSym rest
  | false :: false :: true  :: rest => .bit true  :: decodeBitsToLHSym rest
  | false :: true  :: false :: rest => .tick      :: decodeBitsToLHSym rest
  | false :: true  :: true  :: rest => .neg       :: decodeBitsToLHSym rest
  | true  :: false :: false :: rest => .sep       :: decodeBitsToLHSym rest
  | true  :: false :: true  :: rest => .termSep   :: decodeBitsToLHSym rest
  | _ => []

/-- Concrete gate-level `BQP` sampling circuit: initializes computational-basis state `|initBits⟩`
on `initBits.length` qubits, runs `gates`, and decodes the measured computational-basis string via
`decodeBitsToLHSym`. -/
structure BQPSamplerData where
  initBits : List Bool
  gates : List (UnivGate initBits.length)

/-- Initial computational-basis state vector `|initBits⟩`. -/
def BQPSamplerData.initVec (S : BQPSamplerData) : QubitBasis S.initBits.length → ℂ :=
  fun y => if y = S.initBits.get then 1 else 0

/-- Decoded `List LHSym` output produced by computational-basis measurement outcome `y`. -/
def BQPSamplerData.decodeOutcome (S : BQPSamplerData)
    (y : QubitBasis S.initBits.length) : List LHSym :=
  decodeBitsToLHSym (List.ofFn y)

/-- Total probability mass of computational-basis outcomes of `S` whose decoded `List LHSym` string
belongs to target set `T`. -/
noncomputable def BQPSamplerData.outputProbIn (S : BQPSamplerData)
    (T : Set (List LHSym)) : ℝ :=
  let ψ := evalUnivCircuit S.gates *ᵥ S.initVec
  let _ : DecidablePred (· ∈ T) := Classical.decPred _
  ∑ y : QubitBasis S.initBits.length,
    if S.decodeOutcome y ∈ T then ‖ψ y‖ ^ 2 else 0

/-- Lossless serialization of `BQPSamplerData` over `CircuitSym`. -/
def encodeBQPSampler (S : BQPSamplerData) : List CircuitSym :=
  (S.initBits.map fun b => if b then CircuitSym.opX else CircuitSym.opZ) ++
    [CircuitSym.stageSep] ++ (S.gates.flatMap encodeUnivGate)

/-- Uniform quantum polynomial-time (`BQP`) promise reduction (`AAV13` Conjecture 1.3 and p. 6,
Footnote 5; `BHW25` Section 1.2.2): a polynomial-time generated quantum circuit outputs a single
sampled `LHSym` instance (decoded from full-register computational-basis measurement) lying in
`Q.yes` with probability `≥ 2/3` on `x ∈ P.yes` and in `Q.no` with probability `≥ 2/3` on
`x ∈ P.no` (fixing a two-sided success threshold strictly above the trivial `1/2` coin-flip bound). -/
def QuantumPolyTimeReducible
    (P : PromiseProblem (List Bool)) (Q : PromiseProblem (List LHSym)) : Prop :=
  ∃ gen : List Bool → BQPSamplerData,
    Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) encodeBQPSampler gen) ∧
    (∀ x ∈ P.yes, (2 : ℝ) / 3 ≤ (gen x).outputProbIn Q.yes) ∧
    (∀ x ∈ P.no, (2 : ℝ) / 3 ≤ (gen x).outputProbIn Q.no)

/-- `QMA`-hardness under uniform quantum polynomial-time (`BQP`) promise reductions (`AAV13`
Conjecture 1.3 and p. 6, Footnote 5). -/
def QMAHardQuantum (Q : PromiseProblem (List LHSym)) : Prop :=
  ∀ P : PromiseProblem (List Bool), InQMA P → QuantumPolyTimeReducible P Q

/-- **The Quantum PCP Conjecture (Open Quantum Problem A6; fixed-threshold normalized `0 ≼ h_i ≼ I`
formulation strengthening Aharonov, Arad, and Vidick, arXiv:1309.7495, Definition 1.1 &
Conjecture 1.3)**:
There exist fixed `k ≥ 1`, fixed finite local dimension `d ≥ 2`, and constants `0 ≤ a < b ≤ 1`
(constant promise gap `b - a > 0`) such that distinguishing `λ_min(H) ≤ a` from `λ_min(H) ≥ b`
for `k`-local Hamiltonians `H = m⁻¹ ∑_{i=1}^m h_i` (`0 ≼ h_i ≼ I`, `n ≥ 1`, `m ≥ 1`, entries in
`ℚ(i, √2)`) is `QMA`-hard under quantum polynomial-time reductions. -/
def Claim.QuantumPCPConjecture : Prop :=
  ∃ (k d : ℕ) (a b : ℝ) (hd : 2 ≤ d) (hab : a < b),
    1 ≤ k ∧ 0 ≤ a ∧ b ≤ 1 ∧
    QMAHardQuantum (LocalHamiltonianPromise d k a b hd hab)

end TruthMines.Results.QuantumPCP
