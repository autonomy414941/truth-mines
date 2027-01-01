module

public import TruthMines.Results.ChowdhuryArcMatrixRankSeparation.Field9
public import TruthMines.Results.ChowdhuryArcMatrixRankSeparation.TailMinors
public import Mathlib.Data.List.OfFn
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Enumerating normalized tail coordinates over the nine-element field

The first column is fixed at `(1,1)`. Subsequent columns are added in
increasing order of their first code. Each insertion checks the two-column
and three-column minors whose other columns are already present.
-/

@[expose] public section

namespace TruthMines.Results.ChowdhuryArcMatrixRankSeparation

abbrev K9Point := Fin 9 × Fin 9

/-- Arithmetic on ternary digits for checking minors during enumeration. -/
def mulCode9 (x y : Fin 9) : Fin 9 :=
  let a := x.val % 3
  let b := x.val / 3
  let c := y.val % 3
  let d := y.val / 3
  ⟨(a*c+b*d)%3 + 3*((a*d+b*c+b*d)%3), by omega⟩

def subCode9 (x y : Fin 9) : Fin 9 :=
  ⟨(x.val%3+3-y.val%3)%3 + 3*((x.val/3+3-y.val/3)%3), by omega⟩

private theorem mulCode9_correct : ∀ x y : Fin 9, mulCode9 x y =
    encodeK9 (decodeK9 x.val * decodeK9 y.val) := by decide

private theorem subCode9_correct : ∀ x y : Fin 9, subCode9 x y =
    encodeK9 (decodeK9 x.val - decodeK9 y.val) := by decide

def pairGood (p x : K9Point) : Bool :=
  decide (p.1 < x.1 ∧ p.2 ≠ x.2 ∧ mulCode9 p.1 x.2 ≠ mulCode9 x.1 p.2)

def tripleGood (p q x : K9Point) : Bool :=
  if p.1 < q.1 then
    decide (mulCode9 (subCode9 q.1 p.1) (subCode9 x.2 p.2) ≠
      mulCode9 (subCode9 x.1 p.1) (subCode9 q.2 p.2))
  else true

def accepts (L : List K9Point) (x : K9Point) : Bool :=
  decide (x.2 ≠ 0) && L.all (fun p => pairGood p x && L.all (fun q => tripleGood p q x))

def extend (L : List K9Point) : List (List K9Point) :=
  (List.finRange 9).flatMap fun i => (List.finRange 9).filterMap fun j =>
    if accepts L (i,j) then some (L ++ [(i,j)]) else none

def prefixes : ℕ → List (List K9Point)
  | 0 => [[(1,1)]]
  | n+1 => (prefixes n).flatMap extend

/-- All admissible five-column tails, with the normalized first column
fixed and the remaining columns in increasing first-coordinate order. -/
def census9 : List (List K9Point) := prefixes 4

private theorem mem_extend {L : List K9Point} {x : K9Point} (hx : accepts L x) :
    L ++ [x] ∈ extend L := by
  rcases x with ⟨i,j⟩
  apply List.mem_flatMap.mpr
  refine ⟨i, List.mem_finRange _, List.mem_filterMap.mpr ⟨j, List.mem_finRange _, ?_⟩⟩
  simp [hx]

private def subList (f : Fin 5 → K9Point) (n : ℕ) (hn : n ≤ 5) :=
  List.ofFn (fun j : Fin n => f (Fin.castLE hn j))

private theorem accepts_subList (a b : Fin 5 → K9) (hb : Function.Injective b)
    (hs : StrictMono (encodeK9 ∘ a)) (hbz : ∀ i, b i ≠ 0)
    (hc : ∀ i j, i ≠ j → a i * b j ≠ a j * b i)
    (ht : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      (a j - a i) * (b k - b i) ≠ (a k - a i) * (b j - b i))
    (n : ℕ) (hn : n < 5) :
    accepts (subList (fun i => (encodeK9 (a i), encodeK9 (b i))) n hn.le)
      (encodeK9 (a ⟨n,hn⟩), encodeK9 (b ⟨n,hn⟩)) := by
  let k : Fin 5 := ⟨n,hn⟩
  have hinj : Function.Injective encodeK9 := fun _ _ h => by
    simpa only [decodeK9_encodeK9] using congrArg (fun i : Fin 9 => decodeK9 i.val) h
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, subList,
    List.mem_ofFn]
  constructor
  · exact fun h => hbz k (hinj (h.trans (show (0 : Fin 9) = encodeK9 0 by decide)))
  intro p hp
  obtain ⟨i,hi'⟩ := hp
  subst p
  have hi : Fin.castLE hn.le i < k := i.isLt
  constructor
  · simpa only [pairGood, decide_eq_true_eq, mulCode9_correct, decodeK9_encodeK9, hinj.ne_iff, Function.comp_apply, k] using
      And.intro (hs hi) (And.intro (hinj.ne (hb.ne hi.ne)) (hc _ _ hi.ne))
  intro q hq
  obtain ⟨j,hj'⟩ := hq
  subst q
  unfold tripleGood
  split
  next hij =>
    have hij' : Fin.castLE hn.le i ≠ Fin.castLE hn.le j :=
      fun h => hij.ne (congrArg (fun l => encodeK9 (a l)) h)
    simpa only [decide_eq_true_eq, mulCode9_correct, subCode9_correct, decodeK9_encodeK9, hinj.ne_iff] using ht _ _ _ hij' hi.ne (show Fin.castLE hn.le j < k from j.isLt).ne
  next => rfl

/-- Completeness of the census for a sorted pair of normalized tail rows. -/
theorem sortedCensus_of_minors (a b : Fin 5 → K9) (ha0 : a 0 = 1) (hb0 : b 0 = 1)
    (hb : Function.Injective b) (hs : StrictMono (encodeK9 ∘ a)) (hbz : ∀ i, b i ≠ 0)
    (hc : ∀ i j, i ≠ j → a i * b j ≠ a j * b i)
    (ht : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      (a j - a i) * (b k - b i) ≠ (a k - a i) * (b j - b i)) :
    List.ofFn (fun i => (encodeK9 (a i), encodeK9 (b i))) ∈ census9 := by
  let f : Fin 5 → K9Point := fun i => (encodeK9 (a i), encodeK9 (b i))
  have hm (n : ℕ) (hn : n+1 ≤ 5) : subList f (n+1) hn ∈ prefixes n := by
    induction n with
    | zero =>
      have hf : f 0 = (1,1) := by simp [f,ha0,hb0]; rfl
      change [f 0] ∈ [[(1,1)]]
      simp [hf]
    | succ n ih =>
      have hn' : n+1 ≤ 5 := by omega
      refine List.mem_flatMap.mpr ⟨_, ih hn', ?_⟩
      change List.ofFn _ ∈ extend _
      rw [List.ofFn_succ', List.concat_eq_append]
      exact mem_extend (accepts_subList a b hb hs hbz hc ht _ (by omega))
  exact hm 4 (by decide)

/-- Sorting the first tail fixes the distinguished column because its code
is one and every first-coordinate code is positive. -/
theorem exists_sorted_tail (a : Fin 5 → K9) (ha0 : a 0 = 1) (ha : Function.Injective a)
    (haz : ∀ i, a i ≠ 0) : ∃ σ : Equiv.Perm (Fin 5), σ 0 = 0 ∧
      StrictMono (encodeK9 ∘ a ∘ σ) := by
  let f := encodeK9 ∘ a
  let σ := Tuple.sort f
  have hinj : Function.Injective encodeK9 := fun x y h => by
    simpa only [decodeK9_encodeK9] using congrArg (fun i : Fin 9 => decodeK9 i.val) h
  have hmono := Tuple.monotone_sort f
  have hsort : StrictMono (f ∘ σ) :=
    hmono.strictMono_of_injective ((hinj.comp ha).comp σ.injective)
  refine ⟨σ, ?_, hsort⟩
  have hleast := hmono (Fin.zero_le (σ.symm 0))
  change f (σ 0) ≤ f (σ (σ.symm 0)) at hleast
  rw [σ.apply_symm_apply] at hleast
  have hcode : f 0 = 1 := by simp [f,ha0]; rfl
  have hpos : f (σ 0) ≠ 0 := fun h => haz _ (hinj (h.trans (show (0 : Fin 9) = encodeK9 0 by decide)))
  apply (hinj.comp ha)
  change f (σ 0) = f 0
  rw [hcode] at hleast ⊢
  omega

/-- Every sorted normalized tail of a genuine arc occurs in the finite census. -/
theorem sortedCensus (a b : Fin 5 → K9) (ha0 : a 0 = 1) (hb0 : b 0 = 1)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (haz : ∀ i, a i ≠ 0) (hbz : ∀ i, b i ≠ 0)
    (hs : StrictMono (encodeK9 ∘ a)) (h : TruthMines.Core.LinearAlgebra.ArcMatrix.IsArc (systematicArc a b)) :
    List.ofFn (fun i => (encodeK9 (a i), encodeK9 (b i))) ∈ census9 :=
  sortedCensus_of_minors a b ha0 hb0 hb hs hbz
    (fun _ _ => systematicArc_cross a b h haz)
    (fun _ _ _ => systematicArc_nonlinear a b h ha)

end TruthMines.Results.ChowdhuryArcMatrixRankSeparation
