module

public import TruthMines.Results.Saari.Frame

/-!
# Identities at one time

The constant-potential constraint enters twice. Its first derivative
fixes the phase relating the transverse velocity and force. Its second
derivative compares a sum of pair contributions with the squared
acceleration, which is itself a product of sums.
-/

@[expose] public section

noncomputable section

open ComplexConjugate Finset

namespace TruthMines.Results.Saari.Frame

variable {E : Type*} [Fintype E] {D : Frame E} {x u a : Plane}

lemma law.radial (h : D.law x a) (hx : D.free x) :
    ip x a = - D.potential x := by rw [h, D.pull_self hx]

lemma law.transverse (h : D.law x a) :
    det x a = - D.shear x := by rw [← ip_orth, h]; rfl

lemma law.work (h : D.law x a) (w : Plane) :
    D.flux x w = -(ip w a + ip a w) := by
  rw [flux_eq, ← ip_conj w a, h w, map_neg]
  ring

lemma law.squared (h : D.law x a) (hx : D.free x) :
    ip x x * ip a a = sq (D.potential x) + sq (D.shear x) := by
  rw [gram, h.radial hx, h.transverse]
  simp [sq]

lemma phase (h : D.law x a) (hx : D.free x)
    (ht : ip x u + ip u x = 0) (hf : D.flux x u = 0) :
    det x u * conj (D.shear x) + conj (det x u) * D.shear x = 0 := by
  have hw : ip u a + ip a u = 0 := by
    rwa [h.work, neg_eq_zero] at hf
  have hg : ip x x * (ip u a + ip a u) =
      ip x a * ip u x + ip a x * ip x u +
      (det x u * conj (det x a) + conj (det x u) * det x a) := by
    simp only [ip, det, map_mul, map_sub]
    ring
  rw [hw, ← ip_conj x a, h.radial hx, h.transverse, map_neg, map_neg,
    potential_conj] at hg
  linear_combination hg - D.potential x * ht

end TruthMines.Results.Saari.Frame
