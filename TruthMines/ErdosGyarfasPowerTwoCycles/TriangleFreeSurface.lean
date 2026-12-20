module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Short power-of-two cycles in triangle-free surface graphs

The proposition-valued statements are not assumed as theorems. The planar statement
is recorded for comparison with Rehwaldt's planar result. The verified cubic
polyhedral case at nonnegative Euler characteristic lives in
`TriangleFreeSurfaceCubicProof.lean`; the full minimum-degree-three polyhedral
toroidal result lives in `TriangleFreeSurfaceToroidalProof.lean`. The integer
charge bounds and annulus arithmetic below are used by the formalization.
-/

@[expose] public section

namespace TruthMines.ErdosGyarfasPowerTwoCycles.TriangleFreeSurface

open scoped BigOperators

/-- At each vertex, a single cyclic permutation orders its outgoing darts. -/
structure CyclicNeighbors {V : Type*} (G : SimpleGraph V) where
  next : Equiv.Perm G.Dart
  preservesTail : ∀ d : G.Dart, (next d).fst = d.fst
  orbitOnTail : ∀ d e : G.Dart, d.fst = e.fst → next.SameCycle d e

def reverseDart {V : Type*} {G : SimpleGraph V} : Equiv.Perm G.Dart where
  toFun := SimpleGraph.Dart.symm
  invFun := SimpleGraph.Dart.symm
  left_inv := SimpleGraph.Dart.symm_symm
  right_inv := SimpleGraph.Dart.symm_symm

/-- Face boundaries are the orbits obtained by reversing a dart and then advancing
in the cyclic order at the vertex reached. -/
def CyclicNeighbors.faceStep {V : Type*} {G : SimpleGraph V}
    (R : CyclicNeighbors G) : Equiv.Perm G.Dart :=
  reverseDart.trans R.next

@[simp] theorem CyclicNeighbors.faceStep_fst {V : Type*} {G : SimpleGraph V}
    (R : CyclicNeighbors G) (d : G.Dart) : (R.faceStep d).fst = d.snd := by
  change (R.next d.symm).fst = d.snd
  rw [R.preservesTail]
  rfl

def CyclicNeighbors.Face {V : Type*} {G : SimpleGraph V} (R : CyclicNeighbors G) :=
  Quotient (Equiv.Perm.SameCycle.setoid R.faceStep)

noncomputable def CyclicNeighbors.eulerCharacteristic {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : CyclicNeighbors G) : ℤ :=
  (Fintype.card V : ℤ) - (G.edgeFinset.card : ℤ) + (Nat.card R.Face : ℤ)

/-- Membership of a vertex in the boundary orbit represented by a dart. -/
def CyclicNeighbors.faceHasVertex {V : Type*} {G : SimpleGraph V}
    (R : CyclicNeighbors G) (d : G.Dart) (x : V) : Prop :=
  ∃ e : G.Dart, R.faceStep.SameCycle d e ∧ e.fst = x

/-- Membership of an undirected edge in the boundary orbit represented by a dart. -/
def CyclicNeighbors.faceHasEdge {V : Type*} {G : SimpleGraph V}
    (R : CyclicNeighbors G) (d : G.Dart) (x y : V) : Prop :=
  ∃ e : G.Dart, R.faceStep.SameCycle d e ∧
    ((e.fst = x ∧ e.snd = y) ∨ (e.fst = y ∧ e.snd = x))

/-- Every orbit gives a simple boundary; distinct boundaries meet in the empty set,
one vertex, or one shared edge and its endpoints. -/
def CyclicNeighbors.IsPolyhedral {V : Type*} {G : SimpleGraph V}
    (R : CyclicNeighbors G) : Prop :=
  (∀ d e : G.Dart, R.faceStep.SameCycle d e → d.fst = e.fst → d = e) ∧
  ∀ d e : G.Dart, ¬ R.faceStep.SameCycle d e →
    ∀ x y : V, x ≠ y →
      R.faceHasVertex d x → R.faceHasVertex d y →
      R.faceHasVertex e x → R.faceHasVertex e y →
      R.faceHasEdge d x y ∧ R.faceHasEdge e x y ∧
        ∀ z : V, R.faceHasVertex d z → R.faceHasVertex e z → z = x ∨ z = y

def HasCycleLength {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = k

def HasShortDyadicCycle {V : Type*} (G : SimpleGraph V) : Prop :=
  HasCycleLength G 4 ∨ HasCycleLength G 8 ∨ HasCycleLength G 16

/-- Reference for comparison with Rehwaldt's planar result, not a novelty claim
or a verified theorem in this module. Euler characteristic two refers to the
orientable rotation system of a sphere. -/
def TargetConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    0 < n → G.Connected → (∀ v, 3 ≤ G.degree v) → ¬ HasCycleLength G 3 →
      (∃ R : CyclicNeighbors G, R.eulerCharacteristic = 2) →
      HasShortDyadicCycle G

/-- The minimum-degree-three target for a polyhedral embedding in the torus.
It is proved in `TriangleFreeSurfaceToroidalProof.lean`. -/
def ToroidalTargetConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    0 < n → G.Connected → (∀ v, 3 ≤ G.degree v) → ¬ HasCycleLength G 3 →
      (∃ R : CyclicNeighbors G, R.eulerCharacteristic = 0 ∧ R.IsPolyhedral) →
      HasShortDyadicCycle G

/-- The initial charge, in half units, is 24 times the Euler characteristic. -/
theorem initial_charge_sum {V F : Type*} (vs : Finset V) (fs : Finset F)
    (degree : V → ℤ) (boundaryLen : F → ℤ) (m χ : ℤ)
    (hv : ∑ v ∈ vs, degree v = 2 * m)
    (hf : ∑ f ∈ fs, boundaryLen f = 2 * m)
    (hχ : (vs.card : ℤ) - m + (fs.card : ℤ) = χ) :
    (∑ v ∈ vs, (24 - 8 * degree v)) + (∑ f ∈ fs, (24 - 4 * boundaryLen f)) =
      24 * χ := by
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  rw [hv, hf]
  omega

/-- An edge slot receiving directly ties up both of its endpoints. -/
theorem large_face_charge_nonpositive (len direct indirect : ℕ) (hlen : 12 ≤ len)
    (hslots : 2 * direct + indirect ≤ len) :
    (24 : ℤ) - 4 * (len : ℤ) + 4 * (direct : ℤ) + (indirect : ℤ) ≤ 0 := by
  omega

/-- A pentagonal corner at a high-degree vertex rules out two of its incident edges
as incoming hexagon links. -/
theorem high_vertex_charge_nonpositive (d pent links : ℕ) (hd : 4 ≤ d)
    (hslots : 2 * pent + links ≤ d) :
    (24 : ℤ) - 8 * (d : ℤ) + 4 * (pent : ℤ) + (links : ℤ) ≤ 0 := by
  omega

theorem high_vertex_charge_eq_zero (d pent links : ℕ) (hd : 4 ≤ d)
    (hslots : 2 * pent + links ≤ d)
    (hzero : (24 : ℤ) - 8 * (d : ℤ) + 4 * (pent : ℤ) + (links : ℤ) = 0) :
    d = 4 ∧ pent = 2 ∧ links = 0 := by
  omega

private theorem five_side_arc
    (a b aRest bRest : ℕ) (ha : 0 < a) (hb : 0 < b) (hsum : a + b = 5)
    (hsa : a + aRest = 5) (hsb : b + bRest = 9)
    (hmix₁ : a + bRest + 2 ≠ 8)
    (hmix₂ : b + aRest + 2 ≠ 4 ∧ b + aRest + 2 ≠ 8) : a = 3 := by
  omega

private theorem seven_side_arc
    (a b aRest bRest : ℕ) (ha : 0 < a) (hb : 0 < b) (hsum : a + b = 5)
    (hsa : a + aRest = 7) (hsb : b + bRest = 7)
    (hmix₁ : a + bRest + 2 ≠ 8)
    (hmix₂ : b + aRest + 2 ≠ 8) : a = 1 ∨ a = 4 := by
  omega

/-- Arc lengths on the two boundary curves of a 7/7/6 orientable annulus.
The mixed lengths are measured by crossing the two shared edges of a heptagon. -/
theorem seven_seven_six_annulus_arcs (a0 a1 a2 b0 b1 b2 : ℕ)
    (hpos : 0 < a0 ∧ 0 < a1 ∧ 0 < a2 ∧ 0 < b0 ∧ 0 < b1 ∧ 0 < b2)
    (h0 : a0 + b0 = 5) (h1 : a1 + b1 = 5) (h2 : a2 + b2 = 4)
    (ha : 5 ≤ a0 + a1 + a2 ∧ a0 + a1 + a2 ≠ 8)
    (hb : 5 ≤ b0 + b1 + b2 ∧ b0 + b1 + b2 ≠ 8)
    (hma0 : a0 + b1 + b2 + 2 ≠ 4 ∧ a0 + b1 + b2 + 2 ≠ 8)
    (hma1 : b0 + a1 + b2 + 2 ≠ 4 ∧ b0 + a1 + b2 + 2 ≠ 8)
    (hmb0 : b0 + a1 + a2 + 2 ≠ 4 ∧ b0 + a1 + a2 + 2 ≠ 8)
    (hmb1 : a0 + b1 + a2 + 2 ≠ 4 ∧ a0 + b1 + a2 + 2 ≠ 8) :
    (a0 = 1 ∧ a1 = 4 ∧ a2 = 2 ∧ b0 = 4 ∧ b1 = 1 ∧ b2 = 2) ∨
    (a0 = 4 ∧ a1 = 1 ∧ a2 = 2 ∧ b0 = 1 ∧ b1 = 4 ∧ b2 = 2) := by
  obtain ⟨ha0, ha1, ha2, hb0, hb1, hb2⟩ := hpos
  have hcases : a0 + a1 + a2 = 5 ∨ a0 + a1 + a2 = 9 ∨ a0 + a1 + a2 = 7 := by
    clear hma0 hma1 hmb0 hmb1
    omega
  rcases hcases with hfive | hnine | hseven
  · have hb9 : b0 + b1 + b2 = 9 := by omega
    have hfirst := five_side_arc a0 b0 (a1 + a2) (b1 + b2) ha0 hb0 h0
      (by omega) (by omega)
      (by simpa [Nat.add_assoc] using hma0.2)
      (by simpa [Nat.add_assoc] using hmb0)
    have hsecond := five_side_arc a1 b1 (a0 + a2) (b0 + b2) ha1 hb1 h1
      (by omega) (by omega)
      (by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hma1.2)
      (by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hmb1)
    clear hma0 hma1 hmb0 hmb1
    omega
  · have hb5 : b0 + b1 + b2 = 5 := by omega
    have hfirst := five_side_arc b0 a0 (b1 + b2) (a1 + a2) hb0 ha0 (by omega)
      (by omega) (by omega)
      (by simpa [Nat.add_assoc] using hmb0.2)
      (by simpa [Nat.add_assoc] using hma0)
    have hsecond := five_side_arc b1 a1 (b0 + b2) (a0 + a2) hb1 ha1 (by omega)
      (by omega) (by omega)
      (by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hmb1.2)
      (by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hma1)
    clear hma0 hma1 hmb0 hmb1
    omega
  · have hb7 : b0 + b1 + b2 = 7 := by omega
    have hfirst := seven_side_arc a0 b0 (a1 + a2) (b1 + b2) ha0 hb0 h0
      (by omega) (by omega)
      (by simpa [Nat.add_assoc] using hma0.2)
      (by simpa [Nat.add_assoc] using hmb0.2)
    have hsecond := seven_side_arc a1 b1 (a0 + a2) (b0 + b2) ha1 hb1 h1
      (by omega) (by omega)
      (by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hma1.2)
      (by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hmb1.2)
    clear hma0 hma1 hmb0 hmb1
    rcases hfirst with hs₀ | hs₀ <;> rcases hsecond with hs₁ | hs₁ <;> omega

end TruthMines.ErdosGyarfasPowerTwoCycles.TriangleFreeSurface