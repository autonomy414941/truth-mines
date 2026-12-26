module

public import TruthMines.Results.TriangularPacking.Boxes

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.Results.TriangularPacking

/-!
## A grid with one unpaired block

Each index labels a four-set. Indices with the same group form
pairs, except for `none`. In addition to the four-sets, the alphabet
has one common letter and `d` further shared letters.
-/

abbrev Idx (t : ℕ) := Option (Fin t × Bool)
abbrev GroupId (t : ℕ) := Option (Fin t)
abbrev Letter (t d : ℕ) := (Idx t × Fin 4) ⊕ Fin (d + 1)

variable {t d : ℕ} {i j k l : Idx t} {x y z : Letter t d}

def grp (i : Idx t) : GroupId t := i.map Prod.fst

def ordinary (d : ℕ) (i : Idx t) (u : Fin 4) : Letter t d := .inl (i, u)

def At (i : Idx t) (x : Letter t d) : Prop := ∃ u, x = ordinary d i u

theorem at_ordinary (i : Idx t) (u : Fin 4) : At i (ordinary d i u) := ⟨u, rfl⟩

theorem ordinary_inj (i : Idx t) : Function.Injective (ordinary d i) := by
  intro u v h
  simpa [ordinary] using h

theorem At.unique (h : At i x) (h' : At j x) : i = j := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨v, e⟩ := h'
  exact (Prod.mk.inj (Sum.inl.inj e)).1

theorem At.not_shared (h : At i x) (c : Fin (d+1)) : x ≠ .inr c := by
  obtain ⟨u, rfl⟩ := h
  simp [ordinary]

def remote (i j k : Idx t) := ¬ (grp i = grp j ∧ grp j = grp k)

theorem remote.rot (h : remote i j k) : remote j k i :=
  fun h' => h ⟨(h'.1.trans h'.2).symm, h'.1⟩

/-- Where a marked triple puts its face opposite the two indices
`i,j`. Paired indices transfer it to the first letter of block `i`. -/
def tip (d : ℕ) (i j : Idx t) : Letter t d :=
  if grp i = grp j then ordinary d i 0 else .inr 0

def Stripe (i j : Idx t) (x : Letter t d) : Prop :=
  if grp i = grp j then x = ordinary d i 0 else ∃ a, x = .inr a

theorem stripe_tip (i j : Idx t) : Stripe i j (tip d i j) := by
  by_cases h : grp i = grp j
  · simp [Stripe, tip, h]
  · simp [Stripe, tip, h]

theorem Stripe.matching (h : Stripe i j x) (ha : At k x) :
    k = i ∧ grp i = grp j := by
  unfold Stripe at h
  split at h
  · subst x
    exact ⟨ha.unique (at_ordinary ..), by assumption⟩
  · obtain ⟨a, rfl⟩ := h
    exact (ha.not_shared a rfl).elim

/-- A face, including any extra shared layers. -/
def Wing (i j : Idx t) (x y z : Letter t d) : Prop :=
  i ≠ j ∧ Stripe i j x ∧ At i y ∧ At j z

theorem Wing.unique (h : Wing i j x y z) (h' : Wing k l x y z) : i = k ∧ j = l :=
  ⟨h.2.2.1.unique h'.2.2.1, h.2.2.2.unique h'.2.2.2⟩

theorem Wing.skew (h : Wing i j x y z) (h' : Wing k l y z x) : False := by
  have e : i = k := (h'.2.1.matching h.2.2.1).1
  exact h.1 (e.trans (h'.2.2.1.unique h.2.2.2))

def Interior (i j k : Idx t) (x y z : Letter t d) :=
  remote i j k ∧ At i x ∧ At j y ∧ At k z

theorem Interior.rot (h : Interior i j k x y z) : Interior j k i y z x :=
  ⟨h.1.rot, h.2.2.1, h.2.2.2, h.2.1⟩

theorem Interior.no_wing {a b : Idx t} (h : Interior i j k x y z) (h' : Wing a b x y z) :
    False := by
  obtain rfl := h'.2.2.1.unique h.2.2.1
  obtain rfl := h'.2.2.2.unique h.2.2.2
  obtain ⟨rfl, hg⟩ := h'.2.1.matching h.2.1
  exact h.1 ⟨rfl, hg⟩

/-- A block group owns only its letters and shared letters. The
all-shared part is assigned exclusively to the singleton group. -/
def Belongs (g : GroupId t) (x : Letter t d) := ∀ i, At i x → grp i = g

def Local (g : GroupId t) (x y z : Letter t d) : Prop :=
  Belongs g x ∧ Belongs g y ∧ Belongs g z ∧
  (g = none ∨ (∃ i, At i x) ∨ (∃ i, At i y) ∨ (∃ i, At i z)) ∧
  ∀ i j, ¬Wing i j x y z ∧ ¬Wing i j y z x ∧ ¬Wing i j z x y

theorem Local.unique {g g' : GroupId t} (h : Local g x y z) (h' : Local g' x y z) :
    g = g' := by
  obtain ⟨a, b, c, u, _⟩ := h
  obtain ⟨a', b', c', u', _⟩ := h'
  rcases u with rfl|⟨i, hi⟩|⟨i, hi⟩|⟨i, hi⟩
  · rcases u' with rfl|⟨i, hi⟩|⟨i, hi⟩|⟨i, hi⟩
    · rfl
    · exact (a i hi).symm.trans (a' i hi)
    · exact (b i hi).symm.trans (b' i hi)
    · exact (c i hi).symm.trans (c' i hi)
  · exact (a i hi).symm.trans (a' i hi)
  · exact (b i hi).symm.trans (b' i hi)
  · exact (c i hi).symm.trans (c' i hi)

theorem Local.no_interior {g : GroupId t} (h : Local g x y z) (h' : Interior i j k x y z) :
    False := by
  obtain ⟨a, b, c, _⟩ := h
  obtain ⟨r, p, q, s⟩ := h'
  exact r ⟨(a i p).trans (b j q).symm, (b j q).trans (c k s).symm⟩

end TruthMines.Results.TriangularPacking
