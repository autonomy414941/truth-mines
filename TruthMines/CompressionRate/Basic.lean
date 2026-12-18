module

public import TruthMines.CubeJoin.Messages
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp

/-!
# Repeated joins and a test on one copy

Pálvölgyi and Tardos ask about the growth of unlabeled compression under
repeated disjoint joins (arXiv:1811.12471, pp. 5 and 8). We use the same
compression model as in the cube join theorem.
-/

@[expose] public section

namespace TruthMines.CompressionRate

open Finset Real

open CubeJoin

noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}

/-- An observation is a domain and a witnessing row. Only the restriction
of that row is to be recovered. The encoder constructed below sees only
the domain and the restriction. -/
abbrev Obs (F : Finset (Finset X)) := Finset X × ↥F

/-- A word of n local sets, used for messages as well as predictions. -/
abbrev Word (X : Type*) (n : ℕ) := Fin n → Finset X

variable {F : Finset (Finset X)}

/-- Local success requires an eligible message and a correct extension. -/
def Hit (s : Obs F) (T g : Finset X) : Prop :=
  T ⊆ s.1 ∧ s.1 ∩ g = s.1 ∩ s.2.val

instance (s : Obs F) (T g : Finset X) : Decidable (Hit s T g) := by
  unfold Hit
  infer_instance

/-- Number of sites transmitted across the n copies. -/
def cost (u : Word X n) := ∑ i, (u i).card

/-- Read a subset of the disjoint union one block at a time. -/
def splitSet (A : Finset (Fin n × X)) : Word X n :=
  fun i => univ.filter (fun x => (i,x) ∈ A)

/-- Form a subset of the disjoint union. -/
def combine (u : Word X n) : Finset (Fin n × X) :=
  univ.filter (fun p => p.2 ∈ u p.1)

@[simp] theorem mem_splitSet {A : Finset (Fin n × X)} {i : Fin n} {x : X} :
    x ∈ splitSet A i ↔ (i,x) ∈ A := by simp [splitSet]

@[simp] theorem mem_combine {u : Word X n} {i : Fin n} {x : X} :
    (i,x) ∈ combine u ↔ x ∈ u i := by simp [combine]

@[simp] theorem splitSet_combine (u : Word X n) : splitSet (combine u) = u := by
  funext i
  ext x
  simp

@[simp] theorem combine_splitSet (A : Finset (Fin n × X)) : combine (splitSet A) = A := by
  ext ⟨i,x⟩
  simp

@[simp] theorem card_combine (u : Word X n) : (combine u).card = cost u := by
  unfold combine cost
  rw [card_filter, Fintype.sum_prod_type]
  simp

theorem cost_splitSet (A : Finset (Fin n × X)) : cost (splitSet A) = A.card := by
  rw [← card_combine, combine_splitSet]

/-- The n-fold join of F on disjoint copies of the original domain. -/
def power (F : Finset (Finset X)) (n : ℕ) : Finset (Finset (Fin n × X)) :=
  univ.filter (fun f => ∀ i, splitSet f i ∈ F)

@[simp] theorem mem_power {f : Finset (Fin n × X)} :
    f ∈ power F n ↔ ∀ i, splitSet f i ∈ F := by simp [power]

/-- Optimal worst-case size for the n-fold join. -/
def size (F : Finset (Finset X)) (n : ℕ) := ucs (power F n)

/-- Read any ordinary unlabeled scheme as a table on words. -/
theorem exists_table (F : Finset (Finset X)) (n : ℕ) :
    ∃ D : Word X n → Word X n, ∀ s : Fin n → Obs F,
      ∃ u, cost u ≤ size F n ∧ ∀ i, Hit (s i) (u i) (D u i) := by
  obtain ⟨enc, dec, h⟩ := compressible_ucs (power F n)
  refine ⟨fun u => splitSet (dec (combine u)), fun s => ?_⟩
  let A := combine fun i => (s i).1
  let f := combine fun i => (s i).2.val
  have hf : f ∈ power F n := by
    simp only [f, mem_power, splitSet_combine]
    exact fun i => (s i).2.property
  obtain ⟨hsub, hsize, hagree⟩ := h A f hf
  refine ⟨splitSet (enc A (A ∩ f)), by rw [cost_splitSet]; exact hsize, ?_⟩
  intro i
  constructor
  · intro x hx
    exact mem_combine.1 (hsub (mem_splitSet.1 hx))
  · simp only [combine_splitSet]
    ext x
    have hh := Finset.ext_iff.1 hagree (i,x)
    simpa only [mem_inter, mem_splitSet, A, f, mem_combine] using hh

/-- A covering table gives a deterministic compressor by selecting a
message from the domain and observed positives alone. -/
theorem size_le_of_table {k : ℕ} (D : Word X n → Word X n)
    (h : ∀ s : Fin n → Obs F, ∃ u, cost u ≤ k ∧ ∀ i, Hit (s i) (u i) (D u i)) :
    size F n ≤ k := by
  classical
  let dec := fun t => combine (D (splitSet t))
  have aux (A P : Finset (Fin n × X)) :
      ∃ t, (∃ f ∈ power F n, A ∩ f = P) → t ⊆ A ∧ t.card ≤ k ∧ A ∩ dec t = P := by
    by_cases hP : ∃ f ∈ power F n, A ∩ f = P
    · obtain ⟨f, hf, rfl⟩ := hP
      let s : Fin n → Obs F := fun i => (splitSet A i, ⟨_, mem_power.1 hf i⟩)
      obtain ⟨u, hu, hg⟩ := h s
      refine ⟨combine u, fun _ => ⟨?_, by rwa [card_combine], ?_⟩⟩
      · rintro ⟨i,x⟩ hx
        exact mem_splitSet.1 ((hg i).1 (mem_combine.1 hx))
      · unfold dec
        rw [splitSet_combine]
        ext ⟨i,x⟩
        simpa only [s, mem_inter, mem_splitSet, mem_combine] using Finset.ext_iff.1 (hg i).2 x
    exact ⟨∅, fun hh => (hP hh).elim⟩
  apply Compressible.ucs_le
  exact ⟨fun A P => (aux A P).choose, dec, fun A f hf =>
    (aux A (A ∩ f)).choose_spec ⟨f, hf, rfl⟩⟩

/-- Weight of samples that can use T for the prediction g. -/
def load (w : Obs F → ℝ) (T g : Finset X) : ℝ :=
  ∑ s, if Hit s T g then w s else 0

/-- Single-copy criterion for rate r. For each nonnegative price t
and each weighting of partial samples, a decoder can achieve at least
the indicated discounted total, counting all successful messages.
There are no quantifiers over repeated joins in this condition. -/
def Test (F : Finset (Finset X)) (r : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ w : Obs F → ℝ, (∀ s, 0 ≤ w s) →
    ∃ D : Finset X → Finset X,
      exp (-t * r) * (∑ s, w s) ≤ ∑ T, exp (-t * T.card) * load w T (D T)

end

end TruthMines.CompressionRate
