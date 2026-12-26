module

public import TruthMines.Results.AlternatingRank.Statement
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Module.AEval
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Projection

/-!
# Deterministic Parity Decision Tree Policy — Algorithm Definitions

Self-contained definitions of the polynomial pencil probes, finite linear-algebra systems,
table-walk evaluator, adaptive search, batch rounds, ANF encoding, and deterministic policy
`build`, together with its work-bound predicate `Tables.Covered`.
-/

@[expose] public section

open Matrix Polynomial Module TruthMines.AlternatingRank

namespace TruthMines.ParityPolicy

noncomputable section

/-! ## Pencils -/

abbrev Poly := Polynomial Bit
abbrev Frac := FractionRing Poly

def up : Poly →+* Frac := algebraMap Poly Frac

def grid (n : ℕ) : Finset Poly := by
  classical
  exact (Finset.range (n+2)).image (fun i => X^i)

/-! ## Search -/

abbrev Vec (ι : Type) := ι → Poly
abbrev Word (ι : Type) := List (Vec ι)

section SearchDefs

variable {ι α β : Type}

def Small (H : ℕ) (l : Word ι) : Prop :=
  ∀ v ∈ l, ∀ i, (v i).natDegree ≤ H

inductive Test (ι : Type) where
  | rank (l : Word ι)
  | signal (l : Word ι)

def Test.word : Test ι → Word ι
  | .rank l | .signal l => l

inductive Search (ι α : Type) where
  | done (a : α)
  | ask (q : Test ι) (next : ℕ → Search ι α)

namespace Search

def bind : Search ι α → (α → Search ι β) → Search ι β
  | .done a, k => k a
  | .ask q next, k => .ask q (fun i => (next i).bind k)

def measure (l : Word ι) : Search ι ℕ := .ask (.rank l) .done

def signal (l : Word ι) : Search ι ℕ := .ask (.signal l) .done

/-- Linear scan with early exit. -/
def scan (p : α → Search ι Bool) : List α → Search ι (Option α)
  | [] => .done none
  | x :: xs => (p x).bind (fun b => if b then .done (some x) else scan p xs)

def pick (s : Finset α) (p : α → Search ι Bool) := scan p s.toList

end Search

variable [Fintype ι] [DecidableEq ι]

def matrix (f : Bits ι → Bit) (l : Word ι) := gram (C ∘ f) l

def score (f : Bits ι → Bit) (l : Word ι) := ((matrix f l).map up).rank

def active (f : Bits ι → Bit) (l : Word ι) : Prop :=
  applyList l (C ∘ f) 0 ≠ 0

def reply (f : Bits ι → Bit) : Test ι → ℕ := by
  classical
  exact fun q => match q with
    | .rank l => score f l
    | .signal l => if active f l then 1 else 0

namespace Search

def eval (f : Bits ι → Bit) : Search ι α → α
  | .done a => a
  | .ask q next => (next (reply f q)).eval f

def Within (f : Bits ι → Bit) (d H : ℕ) : Search ι α → ℕ → Prop
  | .done _, _ => True
  | .ask _ _, 0 => False
  | .ask q next, b+1 => q.word.length ≤ d ∧ Small H q.word ∧
      (next (reply f q)).Within f d H b

end Search

end SearchDefs

/-! ## Window -/

section WindowDefs

variable {ι : Type}

def window (ι : Type) (e : ℕ) : Submodule Bit (Vec ι) :=
  Submodule.pi Set.univ (fun _ => degreeLT Bit e)

theorem mem_window {e : ℕ} {v : Vec ι} :
    v ∈ window ι e ↔ ∀ i, (v i).degree < (e : WithBot ℕ) := by
  simp [window, Submodule.mem_pi, mem_degreeLT]

theorem mem_window_succ {e : ℕ} {v : Vec ι} :
    v ∈ window ι (e+1) ↔ ∀ i, (v i).natDegree ≤ e := by
  rw [mem_window]
  refine forall_congr' fun i => ?_
  by_cases h : v i = 0
  · simp [h]
  · rw [← natDegree_lt_iff_degree_lt h]; omega

def windowEquiv (ι : Type) (e : ℕ) :
    window ι e ≃ₗ[Bit] (ι → degreeLT Bit e) where
  toFun x i := ⟨x.val i, Submodule.mem_pi.mp x.prop i (Set.mem_univ _)⟩
  invFun x := ⟨fun i => (x i).val, Submodule.mem_pi.mpr fun i _ => (x i).prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype ι]

instance window_finite (e : ℕ) : Module.Finite Bit (window ι e) := by
  let : Module.Finite Bit (degreeLT Bit e) := Module.Finite.equiv (degreeLTEquiv Bit e).symm
  exact Module.Finite.equiv (windowEquiv ι e).symm

def solutions (A : Matrix ι ι Poly) (e : ℕ) : Submodule Bit (Vec ι) :=
  window ι e ⊓ LinearMap.ker (A.mulVecLin.restrictScalars Bit)

instance solutions_finite (A : Matrix ι ι Poly) (e : ℕ) : Module.Finite Bit (solutions A e) :=
  Submodule.finiteDimensional_of_le (show solutions A e ≤ window ι e from inf_le_left)

def residue (ι : Type) : Vec ι →ₗ[Bit] Bits ι := (lcoeff Bit 0).compLeft ι

def binarySpace (A : Matrix ι ι Poly) (e : ℕ) := (solutions A e).map (residue ι)

end WindowDefs

/-! ## System & Rank -/

section SystemDefs

variable {ι : Type} [Fintype ι]

def height (A : Matrix ι ι Poly) :=
  Finset.univ.sup fun i => Finset.univ.sup fun j => (A i j).natDegree

theorem entry_height (A : Matrix ι ι Poly) (i j : ι) : (A i j).natDegree ≤ height A :=
  le_trans (Finset.le_sup (f := fun j => (A i j).natDegree) (Finset.mem_univ j))
    (Finset.le_sup (f := fun i => Finset.univ.sup fun j => (A i j).natDegree)
      (Finset.mem_univ i))

def pack (ι : Type) (e : ℕ) : window ι e ≃ₗ[Bit] Bits (ι × Fin e) :=
  ((windowEquiv ι e).trans (LinearEquiv.piCongrRight fun _ => degreeLTEquiv Bit e)).trans
    (LinearEquiv.curry Bit Bit ι (Fin e)).symm

section SystemMatrixDefs
variable (A : Matrix ι ι Poly) (L : ℕ)

def multiply : window ι (L+1) →ₗ[Bit] window ι (height A + L + 1) :=
  LinearMap.codRestrict _ ((A.mulVecLin.restrictScalars Bit).comp (window ι (L+1)).subtype)
    fun x => mem_window_succ.mpr fun i => natDegree_sum_le_of_forall_le _ _
      (fun j _ => natDegree_mul_le.trans
        (Nat.add_le_add (entry_height A i j) (mem_window_succ.mp x.prop j)))

variable [DecidableEq ι]

def system : Matrix (ι × Fin (height A + L + 1)) (ι × Fin (L+1)) Bit :=
  LinearMap.toMatrix' <| (pack ι _).toLinearMap.comp
    ((multiply A L).comp (pack ι _).symm.toLinearMap)

end SystemMatrixDefs

def bitRank [DecidableEq ι] (A : Matrix ι ι Poly) :=
  let L := Fintype.card ι * height A
  (system A L).rank / (L+1)

end SystemDefs

/-! ## Tables -/

/-- There are J tables, each with a bit for every address in Bits τ. -/
abbrev State (J τ R : Type) := J × Bits τ → R

structure Tables (ι J τ : Type) where
  loc : J → (Bits ι →ₗ[Bit] Bits τ)
  data : State J τ Bit

namespace Tables

section TablesDefs

variable {ι J τ R : Type}
variable (T : Tables ι J τ)

def restrict (P : Bits ι →ₗ[Bit] Bits ι) (a : Bits ι) : Tables ι J τ where
  loc j := (T.loc j).comp P
  data p := T.data (p.1, p.2 + T.loc p.1 a)

variable [Fintype J] [CommRing R]

def read (g : State J τ R) (x : Bits ι) : R := ∑ j, g (j, T.loc j x)

def value := T.read T.data

def out : State J τ R →ₗ[R] R where
  toFun g := ∑ j, g (j,0)
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.mul_sum]

variable [Fintype ι] [DecidableEq ι]

omit [Fintype J] in
def step (u : ι → R) (g : State J τ R) : State J τ R :=
  fun p => ∑ i, u i * (g (p.1,p.2 + T.loc p.1 (Pi.single i 1)) + g p)

omit [Fintype J] in
def walk : List (ι → R) → State J τ R → State J τ R
  | [], g => g
  | u::l, g => T.step u (walk l g)

def evaluate (l : Word ι) : Poly := out (T.walk l (C ∘ T.data))

omit [Fintype J] in
def state (l : Word ι) : State J τ Bit := T.walk (l.map (residue ι)) T.data

end TablesDefs

end Tables

/-! ## Prune, Frontier, and Witness -/

section PruneDefs

variable {α V : Type} [AddCommGroup V] [Module Bit V]

def generated (g : α → V) (xs : List α) :=
  Submodule.span Bit (g '' {x | x ∈ xs})

open Classical in
def prune (g : α → V) : List α → List α
  | [] => []
  | x::xs =>
    let ys := prune g xs
    if g x ∈ generated g ys then ys else x :: ys

end PruneDefs

section FrontierDefs

variable {ι J τ : Type} [Fintype ι]

/-- An arbitrary basis of the solution space works. -/
def alphabet (S : Submodule Bit (Vec ι)) [Module.Finite Bit S] : List (Vec ι) :=
  List.ofFn fun i => (finBasis Bit S i).val

variable [DecidableEq ι]

def extendWords (S : Submodule Bit (Vec ι)) [Module.Finite Bit S] (xs : List (Word ι)) :=
  (alphabet S).flatMap fun u => xs.map (u :: ·)

namespace Tables

def frontier (T : Tables ι J τ) (S : Submodule Bit (Vec ι)) [Module.Finite Bit S] : ℕ → List (Word ι)
  | 0 => [[]]
  | m+1 => prune T.state (extendWords S (frontier T S m))

def width (J τ : Type) [Fintype J] [Fintype τ] :=
  Fintype.card J * 2 ^ Fintype.card τ

def witness [Fintype J] (T : Tables ι J τ) (A : Matrix ι ι Poly) (L d : ℕ) : Option (Word ι) :=
  (T.frontier (solutions A (L+1)) d).find? fun l => decide (out (T.state l) ≠ 0)

end Tables

end FrontierDefs

/-! ## Climb, Reset, Execute, and Rounds -/

section ClimbResetExecute

open Search

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def jump (b : ℕ) (a : Vec ι) (tail : Word ι) : Search ι (Option (ι × Poly)) :=
  pick (Finset.univ ×ˢ grid (Fintype.card ι)) fun (i,t) =>
    (measure ((a + t • Pi.single i 1)::tail)).bind fun v => .done (decide (b < v))

def slide (b : ℕ) (a u : Vec ι) (tail rest : Word ι) : Search ι (Option Poly) :=
  pick (grid (Fintype.card ι)) fun t =>
    let v := a + t • u
    (measure (v::tail)).bind fun r =>
      (signal (v::rest)).bind fun z => .done (decide (b ≤ r ∧ z ≠ 0))

/-- The first list consists of unprocessed anchors and the second of
processed anchors. The last supplies the kernel directions in sequence. -/
def climb (b : ℕ) : Word ι → Word ι → Word ι → Search ι (Word ι)
  | [], r, _ => .done r
  | a::l, r, [] => .done (a::(l++r))
  | a::l, r, u::us =>
    (jump b a (l++r)).bind fun o =>
      match o with
      | some (i,t) => .done ((a + t • Pi.single i 1)::(l++r))
      | none =>
        (slide b a u (l++r) (us++r)).bind fun p =>
          climb b l ((a + p.getD 0 • u)::r) us

def resetOne (b : ℕ) (l : Word ι) : List ι → Vec ι → Search ι (Vec ι)
  | [], a => .done a
  | i::is, a =>
    (pick (grid (Fintype.card ι)) fun t =>
      (measure (Function.update a i t::l)).bind fun z => .done (decide (b ≤ z))).bind
      fun t => resetOne b l is (Function.update a i (t.getD 0))

def reset (b : ℕ) : Word ι → Word ι → Search ι (Word ι)
  | [], r => .done r
  | a::l, r =>
    (resetOne b (l++r) Finset.univ.toList a).bind fun v => reset b l (v::r)

end ClimbResetExecute

section ExecuteDefs

open Search

variable {ι J τ α : Type} [Fintype ι] [DecidableEq ι] [Fintype J]

namespace Tables

variable (T : Tables ι J τ)

def buildMatrix (l : Word ι) : Matrix ι ι Poly :=
  Matrix.of fun i j => T.evaluate (Pi.single i 1 :: Pi.single j 1 :: l)

def answer : Test ι → ℕ
  | .rank l => bitRank (T.buildMatrix l)
  | .signal l => if T.evaluate l = 0 then 0 else 1

def execute : Search ι α → α
  | .done x => x
  | .ask q next => execute (next (T.answer q))

end Tables

end ExecuteDefs

section ImproveDefs

open Search

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def improve (b : ℕ) (l us : Word ι) : Search ι (Word ι) :=
  (climb b l [] us).bind fun r => reset (b+1) r []

def testCount (n k : ℕ) := k * (n+2)^2 + k * (n * (n+2))

def liftLimit (n k : ℕ) := n * (k * (n+1))

def testLimit (n k : ℕ) := (liftLimit n k + (n+1)) + (n+1)

end ImproveDefs

section RoundsDefs

variable {ι J τ : Type} [Fintype ι] [DecidableEq ι] [Fintype J]

namespace Tables

variable (T : Tables ι J τ) (k : ℕ)

def violation (l : Word ι) :=
  T.witness (T.buildMatrix l) (liftLimit (Fintype.card ι) k) (k+2)

def trial (l us : Word ι) :=
  improve (bitRank (T.buildMatrix l)) l us

def rounds : ℕ → Word ι → Word ι
  | 0, l => l
  | fuel+1, l =>
    match T.violation k l with
    | none => l
    | some us => rounds fuel (T.execute (T.trial l us))

def anchors :=
  T.rounds k (Fintype.card ι + 1) (List.replicate k 0)

def batch :=
  binarySpace (T.buildMatrix (T.anchors k)) (liftLimit (Fintype.card ι) k + 1)

variable [Fintype τ] [DecidableEq τ]

/-- Space and test bounds for every iteration actually reached. The
search fuel counts whole passes, including the terminating pass. -/
def Bounded : ℕ → Word ι → Prop
  | 0, _ => False
  | fuel+1, l =>
    let n := Fintype.card ι
    let A := T.buildMatrix l
    let e := liftLimit n k + 1
    let S := solutions A e
    l.length = k ∧ Small (n+1) l ∧ height A ≤ k*(n+1) ∧
    (alphabet S).length ≤ n*e ∧
    (∀ m : ℕ, (T.frontier S m).length ≤ width J τ + 1 ∧
      (extendWords S (T.frontier S m)).length ≤ n * e * (width J τ + 1)) ∧
    match T.violation k l with
    | none => True
    | some us =>
      let op := T.trial l us
      op.Within T.value (k+2) (testLimit n k) (testCount n k) ∧
        score T.value l < score T.value (T.execute op) ∧
        Bounded fuel (T.execute op)

def BatchBound := T.Bounded k (Fintype.card ι + 1) (List.replicate k 0)

end Tables

end RoundsDefs

/-! ## Queries, Policy, ANF, and Build -/

section QueriesPolicyANF

variable {ι : Type}

/-- Read the listed forms, then use the answers to choose a continuation. -/
def askList : (r : ℕ) → (Fin r → Bits ι →ₗ[Bit] Bit) → (Bits (Fin r) → AlternatingRank.Tree ι) → AlternatingRank.Tree ι
  | 0, _, k => k 0
  | r+1, Q, k => .ask (Q 0) fun b =>
    askList r (fun i => Q i.succ) (fun u => k (Matrix.vecCons b u))

section FiniteQueries

variable [Fintype ι]

def askCosets (U : Submodule Bit (Bits ι))
    (k : (Bits ι →ₗ[Bit] Bits ι) → Bits ι → AlternatingRank.Tree ι) : AlternatingRank.Tree ι :=
  let W := U.exists_isCompl.choose
  let hw : IsCompl U W := U.exists_isCompl.choose_spec
  let e := (finBasis Bit W).equivFun
  let L := e.toLinearMap.comp (W.projectionOnto U hw.symm)
  askList (finrank Bit W) (fun i => (LinearMap.proj i).comp L)
    (fun a => k (U.projection W hw) (e.symm a).val)

def allBits (f : Bits ι → Bit) : AlternatingRank.Tree ι :=
  let e := (finBasis Bit (Bits ι)).equivFun
  askList _ (fun i => (LinearMap.proj i).comp e.toLinearMap)
    (fun a => .leaf (f (e.symm a)))

variable [DecidableEq ι]

def finish (f : Bits ι → Bit) : AlternatingRank.Tree ι :=
  let q : Bits ι →ₗ[Bit] Bit := ∑ i, (f (Pi.single i 1) + f 0) • LinearMap.proj i
  .ask q (fun a => .leaf (a + f 0))

end FiniteQueries

namespace Tables

variable {J τ : Type} [Fintype ι] [DecidableEq ι] [Fintype J]

/-- At parameter k the input has binary degree at most k+1. The
continuation reads only the answers to the current batch. -/
def policy : (k : ℕ) → Tables ι J τ → AlternatingRank.Tree ι
  | 0, T => finish T.value
  | k+1, T => askCosets (T.batch k) fun P a => policy k (T.restrict P a)

variable [Fintype τ] [DecidableEq τ]

/-- The work bounds hold at the root and every affine restriction
arising from a batch, for every choice of complement and coset. -/
def Covered : ℕ → Tables ι J τ → Prop
  | 0, _ => True
  | k+1, T => T.BatchBound k ∧ ∀ P : Bits ι →ₗ[Bit] Bits ι,
      (∀ x, P x ∈ T.batch k) → ∀ a, Covered k (T.restrict P a)

end Tables

abbrev ANF (ι : Type) := Finset (Finset ι)

def monomial (s : Finset ι) (x : Bits ι) := ∏ i ∈ s, x i

def anf (A : ANF ι) (x : Bits ι) := ∑ s ∈ A, monomial s x

def maxDegree (A : ANF ι) := A.sup Finset.card

def slot {d : ℕ} {s : Finset ι} (h : s.card ≤ d) : s ↪ Fin d :=
  (Function.Embedding.nonempty_of_card_le (show Fintype.card s ≤ Fintype.card (Fin d) by
    simpa using h)).some

def address {d : ℕ} {s : Finset ι} (h : s.card ≤ d) : Bits ι →ₗ[Bit] Bits (Fin d) where
  toFun x := ∑ i : s, Pi.single (slot h i) (x i)
  map_add' _ _ := by simp [Pi.single_add, Finset.sum_add_distrib]
  map_smul' c x := by
    funext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Pi.single_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp

def encode (A : ANF ι) (d : ℕ) (h : maxDegree A ≤ d) : Tables ι A (Fin d) :=
  let hs (s : A) : s.val.card ≤ d := (Finset.le_sup (f := Finset.card) s.prop).trans h
  { loc := fun s => address (hs s)
    data := fun p => ∏ i : p.1.val, p.2 (slot (hs p.1) i) }

/-- At high degree, use the affine shortcut or ask every bit. Only
construct local truth tables in the range where they are small. -/
def build [Fintype ι] [DecidableEq ι] (A : ANF ι) (k : ℕ) (h : maxDegree A ≤ k+2) :
    AlternatingRank.Tree ι :=
  if Fintype.card ι ≤ 2^k then
    if maxDegree A ≤ 1 then finish (anf A) else allBits (anf A)
  else
    (encode A (k+2) h).policy (k+1)

end QueriesPolicyANF

end

end TruthMines.ParityPolicy
