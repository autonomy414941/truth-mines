module

public import TruthMines.Results.KalaiGraphPrisms.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Reading a face on one height layer

A pattern records the coordinates on which we impose upper bounds at equality.
A single witness realizes exactly the indicated tight edges. This is stronger
than exhibiting a point where the indicated equalities hold.
-/

@[expose] public section

namespace TruthMines.Results.KalaiGraphPrisms

variable {V : Type*} (G : SimpleGraph V) (S : Set V)

/-- Isolation in the subgraph induced by a set. -/
def Iso (i : V) : Prop := i ∈ S ∧ ∀ j ∈ S, ¬ G.Adj i j

/-- An isolated vertex fixed at one forces each of its neighbors to zero. -/
def Blocked (i : V) : Prop := ∃ j, Iso G S j ∧ G.Adj j i

def Edge (i j : V) : Prop := i ∈ S ∧ j ∈ S ∧ G.Adj i j

theorem not_blocked_of_mem {G : SimpleGraph V} {S : Set V} {i : V}
    (hi : i ∈ S) : ¬ Blocked G S i := by
  rintro ⟨j, hj, hji⟩
  exact hj.2 i hi hji

/-- Tight edge equations on a set of active coordinates. Isolated vertices
of that set always use their singleton equations. -/
@[ext] structure Shape (V : Type*) where
  active : Set V
  tight : V → V → Prop

def standard : Shape V := ⟨S, Edge G S⟩

namespace Shape

variable (p : Shape V)

/-- The upper equalities connect to every active vertex. -/
structure Valid : Prop where
  edge : ∀ ⦃i j⦄, p.tight i j → Edge G p.active i j
  cover : ∀ i ∈ p.active, Iso G p.active i ∨ ∃ j, p.tight i j
  witness : ∃ x ∈ fractionalStable G, (∀ i, i ∈ p.active ↔ 0 < x i) ∧
    (∀ i, Iso G p.active i → x i = 1) ∧
    ∀ ⦃i j⦄, Edge G p.active i j → (p.tight i j ↔ x i + x j = 1)

def Meets (x : V → ℝ) : Prop :=
  (∀ i, Iso G p.active i → x i = 1) ∧ ∀ ⦃i j⦄, p.tight i j → x i + x j = 1

/-- The trace in base coordinates, with the coordinates of Z fixed to zero. -/
def layer (Z : Set V) : Set (V → ℝ) :=
  {x ∈ fractionalStable G | p.Meets G x ∧ ∀ i ∈ Z, x i = 0}

variable {G p} {Z : Set V}

theorem Valid.realize (hp : p.Valid G) (hd : Disjoint p.active Z) :
    ∃ x ∈ p.layer G Z, (∀ i ∈ p.active, 0 < x i) ∧
      ∀ ⦃i j⦄, Edge G p.active i j → (p.tight i j ↔ x i + x j = 1) := by
  obtain ⟨x, hx, hs, hi, he⟩ := hp.witness
  refine ⟨x, ⟨hx, ⟨hi, fun _ _ ht => (he (hp.edge ht)).mp ht⟩, ?_⟩,
    fun i h => (hs i).mp h, he⟩
  intro i h
  exact le_antisymm (le_of_not_gt fun hpos => Set.disjoint_left.mp hd ((hs i).mpr hpos) h)
    (hx.1 i).1

/-- If two traces agree, every active coordinate in the first must also be
active in the second. Decreasing a missing coordinate would preserve only
the second trace. -/
private theorem active_mono {q : Shape V} {W : Set V}
    (hp : p.Valid G) (hq : q.Valid G) (hd : Disjoint p.active Z)
    (he : p.layer G Z = q.layer G W) : p.active ⊆ q.active := by
  classical
  intro i hi
  by_contra hn
  obtain ⟨x, hx, hpos, -⟩ := hp.realize hd
  have hxq : x ∈ q.layer G W := he ▸ hx
  let y (j : V) := if j = i then (0 : ℝ) else x j
  have hyi : y i = 0 := by simp [y]
  have hle (j : V) : y j ≤ x j := by
    unfold y
    split
    · exact (hx.1.1 j).1
    exact le_rfl
  have hfix (j : V) (hj : j ∈ q.active) : y j = x j :=
    ite_eq_right (fun h : j = i => hn (h ▸ hj))
  have hy : y ∈ q.layer G W := by
    refine ⟨⟨fun j => ⟨?_, (hle j).trans (hx.1.1 j).2⟩,
      fun j k hjk => (add_le_add (hle j) (hle k)).trans (hx.1.2 hjk)⟩,
      ⟨?_, ?_⟩, ?_⟩
    · unfold y
      split
      · exact le_rfl
      exact (hx.1.1 j).1
    · intro j hj
      rw [hfix j hj.1, hxq.2.1.1 j hj]
    · intro j k ht
      rw [hfix j (hq.edge ht).1, hfix k (hq.edge ht).2.1, hxq.2.1.2 ht]
    · intro j hj
      simp [y, hxq.2.2 j hj]
  rw [← he] at hy
  rcases hp.cover i hi with h | ⟨j, hj⟩
  · linarith [hy.2.1.1 i h]
  linarith [hy.2.1.2 hj, hx.2.1.2 hj, hpos i hi, hle j]

theorem eq_of_layer_eq {q : Shape V} {W : Set V}
    (hp : p.Valid G) (hq : q.Valid G) (hd : Disjoint p.active Z)
    (hd' : Disjoint q.active W) (he : p.layer G Z = q.layer G W) : p = q := by
  have hs := Set.Subset.antisymm (active_mono hp hq hd he) (active_mono hq hp hd' he.symm)
  obtain ⟨x, hx, -, hxt⟩ := hp.realize hd
  obtain ⟨y, hy, -, hyt⟩ := hq.realize hd'
  rw [he] at hx
  rw [← he] at hy
  refine Shape.ext hs (funext fun i => funext fun j => propext ⟨fun ht => ?_, fun ht => ?_⟩)
  · exact (hyt (hs ▸ hp.edge ht)).mpr (hy.2.1.2 ht)
  · exact (hxt (hs.symm ▸ hq.edge ht)).mpr (hx.2.1.2 ht)

end Shape

open Classical in
/-- Set isolates to one, other vertices of a chosen set to one half, and
the remaining vertices to zero. -/
private noncomputable def flat (X : Set V) (i : V) : ℝ :=
  if Iso G S i then 1 else if i ∈ X then 1/2 else 0

private theorem flat_ok {G : SimpleGraph V} {S X : Set V}
    (hX : ∀ i ∈ X, ¬ Blocked G S i) :
    flat G S X ∈ fractionalStable G := by
  constructor
  · intro i
    unfold flat
    split_ifs <;> norm_num
  intro i j hij
  have aux (a b : V) (hab : G.Adj a b) (ha : Iso G S a) : flat G S X b = 0 := by
    have h : ¬ Iso G S b := fun hb => ha.2 b hb.1 hab
    have hb : b ∉ X := fun hb => hX b hb ⟨a, ha, hab⟩
    simp [flat, h, hb]
  by_cases hi : Iso G S i
  · rw [aux i j hij hi]
    simp [flat, hi]
  by_cases hj : Iso G S j
  · rw [aux j i hij.symm hj]
    simp [flat, hj]
  simp only [flat, hi, hj, ↓reduceIte]
  split_ifs <;> norm_num

private theorem flat_meets {G : SimpleGraph V} {S X : Set V} (h : S ⊆ X) :
    (standard G S).Meets G (flat G S X) := by
  constructor
  · intro i hi
    change Iso G S i at hi
    simp [flat, hi]
  · intro i j he
    change Edge G S i j at he
    have hi : ¬ Iso G S i := fun hi => hi.2 j he.2.1 he.2.2
    have hj : ¬ Iso G S j := fun hj => hj.2 i he.1 he.2.2.symm
    norm_num [flat, hi, hj, h he.1, h he.2.1]

theorem standard_valid : (standard G S).Valid G := by
  refine ⟨fun _ _ h => h, ?_, flat G S S,
    flat_ok (fun _ hi => not_blocked_of_mem hi), ?_, (flat_meets (Set.Subset.refl S)).1, ?_⟩
  · intro i hi
    by_cases h : ∃ j, Edge G S i j
    · exact Or.inr h
    exact Or.inl ⟨hi, fun j hj hij => h ⟨j, hi, hj, hij⟩⟩
  · intro i
    change i ∈ S ↔ _
    by_cases h : i ∈ S
    · unfold flat
      split_ifs <;> norm_num [h] at *
    have hi : ¬ Iso G S i := fun hi => h hi.1
    simp [flat, hi, h]
  · intro i j he
    exact iff_of_true he ((flat_meets (Set.Subset.refl S)).2 he)

/-- This witness detects every additional zero that cannot be explained
by opposition or adjacency to an isolate. -/
theorem standard_positive {G : SimpleGraph V} {S Z : Set V} {i : V}
    (hd : Disjoint S Z) (hi : i ∉ Z) (hn : ¬ Blocked G S i) :
    ∃ x ∈ (standard G S).layer G Z, 0 < x i := by
  let X := insert i S
  have hX : ∀ j ∈ X, ¬ Blocked G S j := by
    rintro j (rfl | hj)
    · exact hn
    · exact not_blocked_of_mem hj
  refine ⟨flat G S X, ⟨flat_ok hX, flat_meets (Set.subset_insert i S), ?_⟩, ?_⟩
  · intro j hj
    have hs : j ∉ S := fun h => Set.disjoint_left.mp hd h hj
    have his : ¬ Iso G S j := fun h => hs h.1
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    simp [flat, X, hs, his, hji]
  have h : i ∈ X := Set.mem_insert _ _
  unfold flat
  split_ifs <;> norm_num [h] at *

end TruthMines.Results.KalaiGraphPrisms
