module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.Statement

/-!
# Basic lemmas and charge arithmetic for triangle-free surface maps

This module proves basic dart-step properties, initial Euler-characteristic
charge accounting, and integer charge and annulus inequalities used by the
discharging proof in `TriangleFreeSurfaceToroidalProof.lean`.
-/

@[expose] public section

namespace TruthMines.Results.TriangleFreeToroidalDyadicCycles

open scoped BigOperators

@[simp] theorem CyclicNeighbors.faceStep_fst {V : Type*} {G : SimpleGraph V}
    (R : CyclicNeighbors G) (d : G.Dart) : (R.faceStep d).fst = d.snd := by
  change (R.next d.symm).fst = d.snd
  rw [R.preservesTail]
  rfl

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

end TruthMines.Results.TriangleFreeToroidalDyadicCycles
