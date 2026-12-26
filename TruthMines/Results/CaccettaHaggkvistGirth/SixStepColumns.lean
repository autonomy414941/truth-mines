module

public import TruthMines.Results.CaccettaHaggkvistGirth.SixStepWords
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Column capacity for reflected pure orbits

A common target of rows i,j rules out every orbit walk from i−1 to j and
from j−1 to i of length at most four. Counting these restrictions over all
columns rules out the thirteen- and nineteen-vertex orbit types.
-/

@[expose] public section

namespace TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep

variable {V : Type*} {D : Digraph V} {m : ℕ} [NeZero m]

def shortWords (A : List (ZMod m)) : ℕ → List (List (ZMod m))
  | 0 => [[]]
  | n+1 => [] :: A.flatMap (fun z => (shortWords A n).map (z :: ·))

private theorem shortWords_sound (A : List (ZMod m)) {n : ℕ} {s : List (ZMod m)}
    (hs : s∈shortWords A n) : s.length≤n ∧ ∀ h∈s, h∈A := by
  induction n generalizing s with
  | zero =>
    have e : s=[] := by simpa [shortWords] using hs
    simp [e]
  | succ n ih =>
    rcases List.mem_cons.mp hs with rfl|hs
    · simp
    · obtain ⟨z,hz,ht⟩ := List.mem_flatMap.mp hs
      obtain ⟨t,hmem,rfl⟩ := List.mem_map.mp ht
      obtain ⟨hl,ha⟩ := ih hmem
      exact ⟨by simp;omega,fun h hh => (List.mem_cons.mp hh).elim (fun he => he ▸ hz) (ha h)⟩

def reachesByFour (A : List (ZMod m)) (v : ZMod m) : Bool :=
  (shortWords A 4).any fun w => w.sum==v

def compatibleDifference (A : List (ZMod m)) (v : ZMod m) : Bool :=
  !reachesByFour A (1+v) && !reachesByFour A (1-v)

private theorem compatible_of_common {x : ZMod m → V} (hr : PureReturn D x)
    (hg : ¬ D.HasCycleAtMost 6) (A : List (ZMod m)) (ha : ∀ z∈A,D.Adj (x 0) (x z))
    {i j : ZMod m} {v : V} (hi : D.Adj (x i) v) (hj : D.Adj (x j) v) :
    compatibleDifference A (j-i)=true := by
  have no (p q : ZMod m) (hp : D.Adj (x p) v) (hq : D.Adj (x q) v) :
      reachesByFour A (1+(q-p))=false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨w,hm,hs⟩ := List.any_eq_true.mp h
    have eq : w.sum=1+(q-p) := by simpa using hs
    obtain ⟨hl,hA⟩ := shortWords_sound A hm
    obtain ⟨l,hw,hlen⟩ := step_word_walk hr w (fun z hz => ha z (hA z hz)) (p-1)
    have eq' : p-1+w.sum=q := by rw [eq];ring
    rw [eq'] at hw
    exact shared_column_excludes_short_walk hr hg hp hq hw (hlen ▸ hl)
  have a := no i j hi hj
  have b := no j i hj hi
  have shift : (1 : ZMod m)-(j-i)=1+(i-j) := by ring
  simp [compatibleDifference,a,shift,b]

abbrev small13 (t : ZMod 13) := t=0 ∨ t=4 ∨ t=9
abbrev small19 (t : ZMod 19) := t=0 ∨ t=5 ∨ t=9 ∨ t=10 ∨ t=14

private theorem allowed13 : ∀ t : ZMod 13, compatibleDifference [4,8] t=true → small13 t := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
private theorem allowed19 : ∀ t : ZMod 19, compatibleDifference [4,9,14] t=true → small19 t := by decide

private theorem forbidden13 : ∀ a b : ZMod 13, small13 a → small13 b → small13 (b-a) →
    a≠0 → b≠0 → a≠b → False := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem forbidden19 : ∀ a b c : ZMod 19,
    small19 a → small19 b → small19 c → small19 (b-a) → small19 (c-a) → small19 (c-b) →
    a≠0 → b≠0 → c≠0 → a≠b → a≠c → b≠c → False := by
  rintro a b c (rfl|rfl|rfl|rfl|rfl) (rfl|rfl|rfl|rfl|rfl) (rfl|rfl|rfl|rfl|rfl)
  all_goals simp +decide [small19]

private theorem centered {n k : ℕ} (f : Fin k ↪ ZMod n) (base : Fin k) :
    Function.Injective (fun i => f i-f base) := by
  intro i j h
  apply f.injective
  simpa using h

private theorem cap13 (T : Finset (ZMod 13)) (h : ∀ i∈T, ∀ j∈T,small13 (j-i)) : T.card≤2 := by
  by_contra! bad
  obtain ⟨f,hf⟩ := Function.Embedding.exists_of_card_le_finset (α:=Fin 3) (s:=T) (by simp; omega)
  have H (i j : Fin 3) : small13 ((f j-f 0)-(f i-f 0)) := by
    rw [show ((f j-f 0)-(f i-f 0))=f j-f i by ring]
    exact h _ (hf ⟨i,rfl⟩) _ (hf ⟨j,rfl⟩)
  have H0 (j : Fin 3) : small13 (f j-f 0) := by simpa using H 0 j
  have n0 (i : Fin 3) (hi : i≠0) : f i-f 0≠0 := sub_ne_zero.mpr (f.injective.ne hi)
  exact forbidden13 _ _ (H0 1) (H0 2) (H 1 2) (n0 1 (by decide)) (n0 2 (by decide))
    ((centered f 0).ne (by decide : (1:Fin 3)≠2))

private theorem cap19 (T : Finset (ZMod 19)) (h : ∀ i∈T, ∀ j∈T,small19 (j-i)) : T.card≤3 := by
  by_contra! bad
  obtain ⟨f,hf⟩ := Function.Embedding.exists_of_card_le_finset (α:=Fin 4) (s:=T) (by simp; omega)
  have H (i j : Fin 4) : small19 ((f j-f 0)-(f i-f 0)) := by
    rw [show ((f j-f 0)-(f i-f 0))=f j-f i by ring]
    exact h _ (hf ⟨i,rfl⟩) _ (hf ⟨j,rfl⟩)
  have H0 (j : Fin 4) : small19 (f j-f 0) := by simpa using H 0 j
  have n0 (i : Fin 4) (hi : i≠0) : f i-f 0≠0 := sub_ne_zero.mpr (f.injective.ne hi)
  have ne (i j : Fin 4) (hij : i≠j) := (centered f 0).ne hij
  exact forbidden19 _ _ _ (H0 1) (H0 2) (H0 3) (H 1 2) (H 1 3) (H 2 3)
    (n0 1 (by decide)) (n0 2 (by decide)) (n0 3 (by decide)) (ne 1 2 (by decide))
    (ne 1 3 (by decide)) (ne 2 3 (by decide))

/-- Exact weighted row/column double-counting identity, also valid when the
column capacity depends on the vertex. -/
theorem column_mass_identity {I : Type*} [Fintype I] [Fintype V] [DecidableEq V]
    (rows : I → Finset V) (w : V → ℕ) :
    (∑ i : I, ∑ y ∈ rows i, w y) = ∑ y : V, (Finset.univ.filter (fun i : I => y∈rows i)).card * w y := by
  classical
  calc
    _ = ∑ i : I, ∑ y : V, if y∈rows i then w y else 0 := by
      apply Finset.sum_congr rfl; intro i _
      rw [← Finset.sum_filter]
      simp
    _ = ∑ y : V, ∑ i : I, if y∈rows i then w y else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl; intro y _
      rw [← Finset.sum_filter]
      simp

/-- Double-count weighted row/column incidences for arbitrary finite indices. -/
theorem column_mass_count {I : Type*} [Fintype I] [Fintype V] [DecidableEq V]
    (rows : I → Finset V) (w : V → ℕ) {d c : ℕ} (hrows : ∀ i, d≤∑ y ∈ rows i, w y)
    (hcols : ∀ y, (Finset.univ.filter (fun i : I => y∈rows i)).card≤c) :
    Fintype.card I*d ≤ c*∑ y : V, w y := by
  classical
  have count := column_mass_identity rows w
  calc
    _ = ∑ _i : I, d := by simp
    _ ≤ ∑ i : I, ∑ y ∈ rows i, w y := Finset.sum_le_sum (fun i _ => hrows i)
    _ = _ := count
    _ ≤ ∑ y : V, c*w y := Finset.sum_le_sum (fun y _ => Nat.mul_le_mul_right _ (hcols y))
    _ = _ := (Finset.mul_sum ..).symm

/-- With total mass at most 6d and all orbit row masses at least d>0,
the orders 13 and 19 are impossible. Among orders ≥9 only 9 or 14 survive. -/
theorem weighted_pure_orders [Fintype V] [DecidableEq V] [DecidableRel D.Adj]
    {x : ZMod m → V} (hr : PureReturn D x) (hinj : Function.Injective x)
    (hg : ¬ D.HasCycleAtMost 6) (h4 : D.independenceAtMostFour)
    (child : ∀ n, ∃ y, D.Adj (x n) y) (hm : 9≤m)
    (w : V → ℕ) {d : ℕ} (hd : 0<d) (hrow : ∀ i, d≤∑ y ∈ D.outNeighbors (x i), w y)
    (htot : ∑ y : V, w y ≤ 6*d) : m=9 ∨ m=14 := by
  have complete := pure_orbit_steps hr hinj hg h4 child hm
  rcases pure_orbit_orders hr hinj hg h4 child hm with he|he|he|he
  · exact Or.inl he
  · subst m; exfalso
    have hl (z : ZMod 13) (hz : z∈[4,8]) : D.Adj (x 0) (x z) := (complete z).2 hz
    have mass := column_mass_count (fun i => D.outNeighbors (x i)) w hrow (c:=2) (by
      intro y; apply cap13
      intro i hi j hj
      apply allowed13
      exact compatible_of_common hr hg [4,8] hl
        (mem_outNeighbors.mp (Finset.mem_filter.mp hi).2)
        (mem_outNeighbors.mp (Finset.mem_filter.mp hj).2))
    simp only [ZMod.card] at mass
    omega
  · exact Or.inr he
  · subst m; exfalso
    have hl (z : ZMod 19) (hz : z∈[4,9,14]) : D.Adj (x 0) (x z) := (complete z).2 hz
    have mass := column_mass_count (fun i => D.outNeighbors (x i)) w hrow (c:=3) (by
      intro y; apply cap19
      intro i hi j hj
      apply allowed19
      exact compatible_of_common hr hg [4,9,14] hl
        (mem_outNeighbors.mp (Finset.mem_filter.mp hi).2)
        (mem_outNeighbors.mp (Finset.mem_filter.mp hj).2))
    simp only [ZMod.card] at mass
    omega

/-- In an actual fourteen-orbit, a common column can be hit only at original
index differences 0, ±9 or ±18 (one or two positions in the directed labeling). -/
theorem fourteen_column_steps {x : ZMod 14 → V} (hr : PureReturn D x)
    (hg : ¬ D.HasCycleAtMost 6) (hL : ∀ z∈([4,9] : List (ZMod 14)),D.Adj (x 0) (x z))
    {i j : ZMod 14} {y : V} (hi : D.Adj (x i) y) (hj : D.Adj (x j) y) :
    j-i=0 ∨ j-i=4 ∨ j-i=5 ∨ j-i=9 ∨ j-i=10 := by
  have table : ∀ t : ZMod 14, compatibleDifference [4,9] t=true →
      t=0 ∨ t=4 ∨ t=5 ∨ t=9 ∨ t=10 := by decide
  exact table _ (compatible_of_common hr hg [4,9] hL hi hj)

/-- At order seven, increment three forbids every repeated target in two
distinct whole rows. -/
theorem seven_column_injective {x : ZMod 7 → V} (hr : PureReturn D x)
    (hg : ¬ D.HasCycleAtMost 6) (step : D.Adj (x 0) (x 3))
    {i j : ZMod 7} {y : V} (hi : D.Adj (x i) y) (hj : D.Adj (x j) y) : i=j := by
  have table : ∀ t : ZMod 7, compatibleDifference [3] t=true → t=0 := by decide
  have mem : ∀ t∈([3] : List (ZMod 7)),D.Adj (x 0) (x t) := by simpa using step
  exact (sub_eq_zero.mp (table _ (compatible_of_common hr hg [3] mem hi hj))).symm

/-- In a nine-orbit the only possible nonzero common-column differences are
±4 in the original indexing, i.e. adjacent positions in directed order. -/
theorem nine_column_steps {x : ZMod 9 → V} (hr : PureReturn D x)
    (hg : ¬ D.HasCycleAtMost 6) (step : D.Adj (x 0) (x 4))
    {i j : ZMod 9} {y : V} (hi : D.Adj (x i) y) (hj : D.Adj (x j) y) :
    j-i=0 ∨ j-i=4 ∨ j-i=5 := by
  have table : ∀ t : ZMod 9, compatibleDifference [4] t=true → t=0 ∨ t=4 ∨ t=5 := by decide
  have hL : ∀ t∈([4] : List (ZMod 9)),D.Adj (x 0) (x t) := by simpa using step
  exact table _ (compatible_of_common hr hg [4] hL hi hj)

end TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep
