module

public import TruthMines.Results.RingSpinMoments.RealRing

/-! Substitution of real component functions into the factored polynomials. -/
@[expose] public noncomputable section
open Filter Polynomial
open scoped ContDiff Topology
namespace TruthMines.Results.RingSpinMoments

namespace Chart


variable (r : RingData) {S : Type*} [CommRing S] [Algebra ℝ S]


variable {T : Type*} [CommRing T] [Algebra ℝ T] (φ : S →ₐ[ℝ] T)

@[simp] lemma map_g (x : S) : φ (g r x) = g r (φ x) := by
  simp [g]

@[simp] lemma map_G (x : S) : φ (G r x) = G r (φ x) := by
  simp [G]

@[simp] lemma map_Gp (x : S) : φ (Gp r x) = Gp r (φ x) := by
  simp [Gp,map_ofNat]

@[simp] lemma map_H (x y : S) : φ (H r x y) = H r (φ x) (φ y) := by
  simp [H,map_ofNat]

@[simp] lemma map_P (x y : S) : φ (P r x y) = P r (φ x) (φ y) := by
  simp [P]

@[simp] lemma map_F (x y : S) : φ (F r x y) = F r (φ x) (φ y) := by
  simp [F,map_ofNat]

@[simp] lemma map_J (x y : S) : φ (J r x y) = J r (φ x) (φ y) := by
  simp [J,map_ofNat]

@[simp] lemma map_mx (x y : S) : φ (mx r x y) = mx r (φ x) (φ y) := by
  simp [mx]

@[simp] lemma map_my (x y : S) : φ (my r x y) = my r (φ x) (φ y) := by
  simp [my,map_ofNat]

@[simp] lemma map_lapse (x y : S) : φ (lapse r x y) = lapse r (φ x) (φ y) := by
  simp [lapse,map_ofNat]

end Chart

end TruthMines.Results.RingSpinMoments
