module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases
public import TruthMines.Core.Probability.StatMech.Percolation.Basic

/-!
# The triangular lattice, its faces and contours

The sites of the triangular lattice are the points of `ℤ²`. The site `(a, b)` stands for the point
`a + b exp(2πi/3)` of the plane, and its neighbours are its translates by `±(1, 0)`, `±(0, 1)` and
`±(1, 1)`. The faces are triangles. They are the vertices of the dual hexagonal lattice.

Every edge has one of three directions `k : ZMod 3`, and every face has one side of each direction.
In counterclockwise order the sides of `f` have the directions `0, 1, 2`, and the side with
direction `k` leads from `f.vert k` to `f.vert (k + 1)`. The face on the other side of it is
`f.nbr k`.

A *contour* is a set of edges, given by a function on pairs of a direction and a face with values in
`ZMod 2`. Colourings `c` of the sites by `ZMod 2` give the contours `disagree c` of the edges whose
endpoints have different colours. They have an even number of edges in each face. Conversely, on a
set of faces which consists of columns with a common base, a contour with this property comes from a
colouring (`exists_disagree_of_columns`). This is the only topological input for the planar
arguments about site percolation on the triangular lattice.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech.TriangularLattice

/-- The triangular lattice: the graph on `ℤ²` in which the neighbours of a site are its translates
by `±(1, 0)`, `±(0, 1)` and `±(1, 1)`. -/
def triangular : SimpleGraph (ℤ × ℤ) where
  Adj x y := (y.1 = x.1 + 1 ∧ y.2 = x.2) ∨ (y.1 = x.1 ∧ y.2 = x.2 + 1) ∨
    (y.1 = x.1 + 1 ∧ y.2 = x.2 + 1) ∨ (x.1 = y.1 + 1 ∧ x.2 = y.2) ∨
    (x.1 = y.1 ∧ x.2 = y.2 + 1) ∨ (x.1 = y.1 + 1 ∧ x.2 = y.2 + 1)
  symm := ⟨fun x y h ↦ by omega⟩
  loopless := ⟨fun x h ↦ by omega⟩

theorem triangular_adj {x y : ℤ × ℤ} : triangular.Adj x y ↔
    (y.1 = x.1 + 1 ∧ y.2 = x.2) ∨ (y.1 = x.1 ∧ y.2 = x.2 + 1) ∨
    (y.1 = x.1 + 1 ∧ y.2 = x.2 + 1) ∨ (x.1 = y.1 + 1 ∧ x.2 = y.2) ∨
    (x.1 = y.1 ∧ x.2 = y.2 + 1) ∨ (x.1 = y.1 + 1 ∧ x.2 = y.2 + 1) := Iff.rfl

/-- There is a path of the triangular lattice from `x` to `y` whose sites all lie in `S`. -/
abbrev Joined (S : Set (ℤ × ℤ)) (x y : ℤ × ℤ) : Prop := ConnectedIn triangular Set.univ S x y

theorem Joined.of_adj {S : Set (ℤ × ℤ)} {x y : ℤ × ℤ} (h : triangular.Adj x y) (hx : x ∈ S)
    (hy : y ∈ S) : Joined S x y :=
  ConnectedIn.of_adj (openGraph_adj.2 ⟨h, trivial⟩) hx hy

theorem Joined.step {S : Set (ℤ × ℤ)} {x y : ℤ × ℤ} (hx : x ∈ S) (hy : y ∈ S)
    (h₁ : y.1 = x.1 + 1) (h₂ : y.2 = x.2) : Joined S x y :=
  Joined.of_adj (triangular_adj.2 (.inl ⟨h₁, h₂⟩)) hx hy

theorem Joined.column {S : Set (ℤ × ℤ)} {a b b' : ℤ} (h : ∀ t, b ≤ t → t ≤ b' → (a, t) ∈ S)
    (hb : b ≤ b') : Joined S (a, b) (a, b') := by
  obtain ⟨n, rfl⟩ := Int.le.dest hb
  clear hb
  induction n with
  | zero => simpa using ConnectedIn.refl (h b le_rfl (by omega))
  | succ n ih =>
    exact (ih fun t h₁ h₂ ↦ h t h₁ (by omega)).trans (Joined.of_adj
      (by simp [triangular_adj]; omega)
      (h _ (by omega) (by omega)) (h _ (by omega) le_rfl))

theorem Joined.row {S : Set (ℤ × ℤ)} {a a' b : ℤ} (h : ∀ t, a ≤ t → t ≤ a' → (t, b) ∈ S)
    (ha : a ≤ a') : Joined S (a, b) (a', b) := by
  obtain ⟨n, rfl⟩ := Int.le.dest ha
  clear ha
  induction n with
  | zero => simpa using ConnectedIn.refl (h a le_rfl (by omega))
  | succ n ih =>
    exact (ih fun t h₁ h₂ ↦ h t h₁ (by omega)).trans (Joined.of_adj
      (by simp [triangular_adj]; omega)
      (h _ (by omega) (by omega)) (h _ (by omega) le_rfl))

/-! ## Faces -/

/-- A face of the triangular lattice. If `up = true` it is the triangle with the vertices `(a, b)`,
`(a + 1, b)` and `(a + 1, b + 1)`, and otherwise the one with the vertices `(a, b)`,
`(a + 1, b + 1)` and `(a, b + 1)`. -/
@[ext]
structure Face where
  /-- The first coordinate of the base point. -/
  a : ℤ
  /-- The second coordinate of the base point. -/
  b : ℤ
  /-- The orientation of the triangle. -/
  up : Bool
deriving DecidableEq

namespace Face

/-- The vertices of a face in counterclockwise order. -/
def vert : Face → ZMod 3 → ℤ × ℤ
  | ⟨a, b, true⟩ => ![(a, b), (a + 1, b), (a + 1, b + 1)]
  | ⟨a, b, false⟩ => ![(a + 1, b + 1), (a, b + 1), (a, b)]

/-- The neighbour of a face on the other side of its edge with direction `k`. -/
def nbr : Face → ZMod 3 → Face
  | ⟨a, b, true⟩ => ![⟨a, b - 1, false⟩, ⟨a + 1, b, false⟩, ⟨a, b, false⟩]
  | ⟨a, b, false⟩ => ![⟨a, b + 1, true⟩, ⟨a - 1, b, true⟩, ⟨a, b, true⟩]

@[simp]
theorem nbr_nbr (f : Face) (k : ZMod 3) : (f.nbr k).nbr k = f := by
  obtain ⟨a, b, _ | _⟩ := f <;> fin_cases k <;> simp [nbr]

theorem nbr_ne (f : Face) (k : ZMod 3) : f.nbr k ≠ f := by
  obtain ⟨a, b, _ | _⟩ := f <;> fin_cases k <;> simp [nbr]

theorem nbr_injective (f : Face) : Function.Injective f.nbr := by
  obtain ⟨a, b, _ | _⟩ := f <;> intro k l h <;> fin_cases k <;> fin_cases l <;>
    first | rfl | (simp [nbr] at h; done) | (simp [nbr] at h; omega)

@[simp]
theorem vert_nbr (f : Face) (k : ZMod 3) : (f.nbr k).vert k = f.vert (k + 1) := by
  obtain ⟨a, b, _ | _⟩ := f <;> fin_cases k <;> simp [nbr, vert] <;> rfl

@[simp]
theorem vert_nbr_add_one (f : Face) (k : ZMod 3) : (f.nbr k).vert (k + 1) = f.vert k := by
  conv_rhs => rw [← nbr_nbr f k]
  exact (vert_nbr _ _).symm

end Face

theorem zmod_three_eq (k : ZMod 3) : k = 0 ∨ k = 1 ∨ k = 2 := by revert k; decide

theorem zmod_three_cases (j k : ZMod 3) : j = k ∨ j = k + 1 ∨ j = k + 2 := by
  revert j k; decide

namespace Face

variable (a b : ℤ)

@[simp] theorem vert_up_zero : vert ⟨a, b, true⟩ 0 = (a, b) := rfl
@[simp] theorem vert_up_one : vert ⟨a, b, true⟩ 1 = (a + 1, b) := rfl
@[simp] theorem vert_up_two : vert ⟨a, b, true⟩ 2 = (a + 1, b + 1) := rfl
@[simp] theorem vert_down_zero : vert ⟨a, b, false⟩ 0 = (a + 1, b + 1) := rfl
@[simp] theorem vert_down_one : vert ⟨a, b, false⟩ 1 = (a, b + 1) := rfl
@[simp] theorem vert_down_two : vert ⟨a, b, false⟩ 2 = (a, b) := rfl
@[simp] theorem nbr_up_zero : nbr ⟨a, b, true⟩ 0 = ⟨a, b - 1, false⟩ := rfl
@[simp] theorem nbr_up_one : nbr ⟨a, b, true⟩ 1 = ⟨a + 1, b, false⟩ := rfl
@[simp] theorem nbr_up_two : nbr ⟨a, b, true⟩ 2 = ⟨a, b, false⟩ := rfl
@[simp] theorem nbr_down_zero : nbr ⟨a, b, false⟩ 0 = ⟨a, b + 1, true⟩ := rfl
@[simp] theorem nbr_down_one : nbr ⟨a, b, false⟩ 1 = ⟨a - 1, b, true⟩ := rfl
@[simp] theorem nbr_down_two : nbr ⟨a, b, false⟩ 2 = ⟨a, b, true⟩ := rfl

theorem adj_vert (f : Face) (k : ZMod 3) : triangular.Adj (f.vert k) (f.vert (k + 1)) := by
  have h₁ : (1 + 1 : ZMod 3) = 2 := rfl
  have h₂ : (2 + 1 : ZMod 3) = 0 := rfl
  obtain ⟨a, b, _ | _⟩ := f <;> obtain rfl | rfl | rfl := zmod_three_eq k <;>
    simp [triangular_adj, h₁, h₂]

end Face

/-! ## Contours and colourings -/

open Face

theorem sum_zmod_three {M : Type*} [AddCommMonoid M] (g : ZMod 3 → M) (k : ZMod 3) :
    ∑ j, g j = g k + g (k + 1) + g (k + 2) := by
  rw [← Equiv.sum_comp (Equiv.addLeft k)]
  have h := Fin.sum_univ_three fun j : ZMod 3 ↦ g (k + j)
  exact h.trans (congrArg (· + g (k + 1) + g (k + 2)) (congrArg g (add_zero k)))

/-- The edges whose endpoints have different colours. -/
def disagree (c : ℤ × ℤ → ZMod 2) (k : ZMod 3) (f : Face) : ZMod 2 :=
  c (f.vert k) + c (f.vert (k + 1))

theorem disagree_nbr (c : ℤ × ℤ → ZMod 2) (k : ZMod 3) (f : Face) :
    disagree c k (f.nbr k) = disagree c k f := by
  simp [disagree, add_comm]

/-- The number modulo `2` of the edges of a contour in a face. -/
def source (η : ZMod 3 → Face → ZMod 2) (f : Face) : ZMod 2 := ∑ k, η k f

theorem source_disagree (c : ℤ × ℤ → ZMod 2) (f : Face) : source (disagree c) f = 0 := by
  simp only [source, disagree, Finset.sum_add_distrib]
  have h := Equiv.sum_comp (Equiv.addRight (1 : ZMod 3)) fun k ↦ c (f.vert k)
  simp only [Equiv.coe_addRight] at h
  rw [h, CharTwo.add_self_eq_zero]

/-- Let `D` be a set of faces which consists of columns with the common base `b₀`. Then a contour
with an even number of edges in each face of `D` consists of the edges in `D` whose endpoints have
different colours, for some colouring of the sites. -/
theorem exists_disagree_of_columns {D : Set Face} {a₀ b₀ : ℤ} (ha : ∀ f ∈ D, a₀ ≤ f.a)
    (hb : ∀ f ∈ D, b₀ ≤ f.b) (hdown : ∀ a b, ⟨a, b, false⟩ ∈ D → ⟨a, b, true⟩ ∈ D)
    (hup : ∀ a b, b₀ < b → ⟨a, b, true⟩ ∈ D → ⟨a, b - 1, false⟩ ∈ D)
    {η : ZMod 3 → Face → ZMod 2} (hη : ∀ k f, η k (f.nbr k) = η k f)
    (hD : ∀ f ∈ D, source η f = 0) :
    ∃ c : ℤ × ℤ → ZMod 2, ∀ f ∈ D, ∀ k, η k f = disagree c k f := by
  -- Integrate along the base and then along the columns.
  let c (x : ℤ × ℤ) : ZMod 2 := ∑ i ∈ Finset.range (x.1 - a₀).toNat, η 0 ⟨a₀ + i, b₀, true⟩ +
    ∑ j ∈ Finset.range (x.2 - b₀).toNat, η 1 ⟨x.1, b₀ + j, false⟩
  have hv (a b : ℤ) (h : b₀ ≤ b) : c (a, b) + c (a, b + 1) = η 1 ⟨a, b, false⟩ := by
    obtain ⟨j, rfl⟩ := Int.le.dest h
    simp only [c, show (b₀ + (j : ℤ) + 1 - b₀).toNat = j + 1 by omega,
      show (b₀ + (j : ℤ) - b₀).toNat = j by omega, Finset.sum_range_succ]
    grind
  have hbase (a : ℤ) (h : a₀ ≤ a) : c (a, b₀) + c (a + 1, b₀) = η 0 ⟨a, b₀, true⟩ := by
    obtain ⟨i, rfl⟩ := Int.le.dest h
    simp only [c, show (a₀ + (i : ℤ) + 1 - a₀).toNat = i + 1 by omega,
      show (a₀ + (i : ℤ) - a₀).toNat = i by omega, Finset.sum_range_succ, sub_self, Int.toNat_zero,
      Finset.sum_range_zero, add_zero]
    grind
  clear_value c
  have hU {a b : ℤ} (h : ⟨a, b, true⟩ ∈ D) :
      η 0 ⟨a, b, true⟩ + η 1 ⟨a + 1, b, false⟩ + η 2 ⟨a, b, false⟩ = 0 := by
    have h₁ := hD _ h
    rw [source, sum_zmod_three _ 0, ← hη _ ⟨a, b, true⟩, ← hη _ ⟨a, b, true⟩, ← hη _ ⟨a, b, true⟩]
      at h₁
    have h₀ := hη 0 ⟨a, b, true⟩
    rw [h₀] at h₁
    exact h₁
  have hW {a b : ℤ} (h : ⟨a, b, false⟩ ∈ D) :
      η 0 ⟨a, b + 1, true⟩ + η 1 ⟨a, b, false⟩ + η 2 ⟨a, b, false⟩ = 0 := by
    have h₁ := hD _ h
    rw [source, sum_zmod_three _ 0, ← hη 0] at h₁
    exact h₁
  have key (n : ℕ) : ∀ a, ⟨a, b₀ + n, true⟩ ∈ D →
      c (a, b₀ + n) + c (a + 1, b₀ + n) = η 0 ⟨a, b₀ + n, true⟩ := by
    induction n with
    | zero => exact fun a h ↦ by simpa using hbase a (ha _ h)
    | succ n ih =>
      intro a h
      have h₁ : ⟨a, b₀ + n, false⟩ ∈ D := by
        have := hup _ _ (by push_cast; omega) h
        rwa [show b₀ + ((n + 1 : ℕ) : ℤ) - 1 = b₀ + n by push_cast; ring] at this
      have h₂ := hdown _ _ h₁
      have e : b₀ + ((n + 1 : ℕ) : ℤ) = b₀ + n + 1 := by push_cast; ring
      rw [e]
      have v₁ := hv a (b₀ + n) (by omega)
      have v₂ := hv (a + 1) (b₀ + n) (by omega)
      have := ih a h₂
      have := hU h₂
      have := hW h₁
      grind
  refine ⟨c, fun ⟨a, b, u⟩ h k ↦ ?_⟩
  obtain ⟨n, hn⟩ := Int.le.dest (hb _ h)
  simp only at hn
  subst hn
  have hdiag {a : ℤ} (h : ⟨a, b₀ + n, true⟩ ∈ D) :
      η 2 ⟨a, b₀ + n, false⟩ = c (a, b₀ + n) + c (a + 1, b₀ + n + 1) := by
    have := hU h
    have := key n a h
    have := hv (a + 1) (b₀ + n) (by omega)
    grind
  have h₁ : (1 + 1 : ZMod 3) = 2 := rfl
  have h₂ : (2 + 1 : ZMod 3) = 0 := rfl
  cases u with
  | true =>
    obtain rfl | rfl | rfl := zmod_three_eq k
    · simpa [disagree] using (key n a h).symm
    · rw [← hη]
      simpa [disagree, h₁] using (hv (a + 1) (b₀ + n) (by omega)).symm
    · rw [← hη]
      simpa [disagree, h₂, add_comm] using hdiag h
  | false =>
    have hd := hdiag (hdown _ _ h)
    have hw := hv a (b₀ + n) (by omega)
    obtain rfl | rfl | rfl := zmod_three_eq k
    · rw [← hη]
      simp only [disagree, nbr_down_zero, vert_down_zero, zero_add, vert_down_one]
      have := hW h
      grind
    · simpa [disagree, h₁, add_comm] using hw.symm
    · simpa [disagree, h₂] using hd

end TruthMines.Core.Probability.StatMech.TriangularLattice
