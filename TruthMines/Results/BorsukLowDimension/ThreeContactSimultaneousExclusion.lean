module

public import TruthMines.Results.BorsukLowDimension.SimplePolytopeCert
public import TruthMines.Results.BorsukLowDimension.ThreeContactAngularSpan
public import TruthMines.Results.BorsukLowDimension.ThreeContactSimultaneousExclusionCertificate

/-!
# Complete `125`-triple simultaneous three-contact cell classification on `H₃(1/3)`

At any fixed second-plane angle `θ ∈ ℝ`, the three adaptive frames `(0, θ)`,
`(1, θ)`, and `(2, θ)` partition `H₃(1/3)` (`InEquilateralHull`) into `5³ = 125`
simultaneous cell intersections `cell 0 θ j₀ ∩ cell 1 θ j₁ ∩ cell 2 θ j₂`
(`(j₀, j₁, j₂) ∈ (Fin 5)³`). Under the `D₃ × ℤ₂` symmetry group fixing `θ` up to
reflection (`rotFirstPlane`, first-plane reflection `b ↦ -b`, and second-plane
reflection `e ↦ -e`), these `125` triples split into `19` orbits:

1. **One affine-empty orbit (`opp_second_middle_cell_inter_empty`, size `6`):**
   `cell 0 θ 2 ∩ cell 1 θ 3 ∩ cell 2 θ 4 = ∅` across *all* of `ℝ⁴`.
2. **Seventeen strict-contraction orbits (`three_contact_nondiagonal_dist_sq_le`,
   total size `117`):** Every triple `(j₀, j₁, j₂) ∉ {(2, 2, 2), (3, 3, 3)}` has
   squared Euclidean diameter `≤ 998 / 1000 < 1` on `InEquilateralHull`, certified
   by `ThreeContactSimultaneousExclusionCertificate`.
3. **One surviving diagonal second-plane orbit (`three_contact_chord_eq_second_plane_diagonal`,
   size `2`):** Any unit chord `(p, q)` in `InEquilateralHull` simultaneously lying in
   `cell 0 θ j₀ ∩ cell 1 θ j₁ ∩ cell 2 θ j₂` must satisfy
   `(j₀, j₁, j₂) = (2, 2, 2) ∨ (j₀, j₁, j₂) = (3, 3, 3)`.

Consequently:
- **Wide-arc and middle-cell two-contact ceiling (`side_or_mid_chord_blocks_at_most_two_contacts`):**
  No unit chord in `cell k θ j` with `j ∈ {0, 1, 4}` can block all three contacts at
  angle `θ`, explaining why two-contact bisector-ray blockers (`TwoContactFrameBlocker`)
  cannot extend to the third contact and why discrete grid blockers
  (`Frame18Blocker`, `WeierstrassNineFrameBlocker`) are forced to use narrow
  cell-`2`/`3` pinhole windows.
- **Three-angle pigeonhole impossibility (`no_single_chord_blocks_three_contacts_at_three_separated_angles`):**
  Combining `three_contact_chord_eq_second_plane_diagonal` with
  `ThreeContactAngularSpan.second_plane_cell_cos_sub_gt` via pigeonhole over `{2, 3}`,
  no single unit chord in `InEquilateralHull` can block all three contacts at three
  angles `θ₀, θ₁, θ₂` pairwise separated by `Real.cos (θ_b - θ_a) ≤ 7 / 8`
  (such as `θ, θ + 2π/3, θ + 4π/3`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.BorsukLowDimension.ThreeContactSimultaneousExclusion

open Set
open SimplePolytopeCert
open ThreeContactAdaptiveFrames
open ThreeContactCellBounds
open DoubleTriangleSectors (contact)
open TruthMines.Core.Geometry.QuaternionRotation (mk4_0 mk4_1 mk4_2 mk4_3 norm_sq_eq_four)

local notation "E" => EuclideanSpace ℝ (Fin 4)

noncomputable section

private lemma root_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private def ballValue (z p : R4) : ℝ :=
  (z 0 - p 0) ^ 2 + 3 * (z 1 - p 1) ^ 2 + (z 2 - p 2) ^ 2 + 3 * (z 3 - p 3) ^ 2

private def InBalls (z : R4) : Prop :=
  ∀ m : Fin 4, ballValue z (site m).normalR ≤ (site m).d

/-- Scaled ten-times score of contact `k` and cell `j` in `z = frameCoords 0 θ x` coordinates. -/
private def score10R (k : Fin 3) (j : Fin 5) (z : R4) : ℝ :=
  dotR (score10Row k j).normalR z + (score10Row k j).d

private def InTriple (j₀ j₁ j₂ : Fin 5) (z : R4) : Prop :=
  (∀ j : Fin 5, score10R 0 j z ≤ score10R 0 j₀ z) ∧
  (∀ j : Fin 5, score10R 1 j z ≤ score10R 1 j₁ z) ∧
  (∀ j : Fin 5, score10R 2 j z ≤ score10R 2 j₂ z)

private def TripleBound (j₀ j₁ j₂ : Fin 5) : Prop :=
  ∀ {z w : R4}, InBalls z → InBalls w → InTriple j₀ j₁ j₂ z → InTriple j₀ j₁ j₂ w →
    distSqG metricFull.gR4 z w ≤ 998 / 1000

/-! ## Soundness of `SimultaneousBox` and coordinate bridge from `InEquilateralHull` -/

private lemma relaxHalfspace_holds {h : HalfspaceZ} {z : R4} (hz : h.holds z)
    (mult bump : Nat) : (relaxHalfspace h mult bump).holds z := by
  unfold relaxHalfspace
  unfold HalfspaceZ.holds dotR HalfspaceZ.normalR at hz ⊢
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hz ⊢
  have hm : (0 : ℝ) ≤ (mult : ℝ) := Nat.cast_nonneg mult
  have hb : (0 : ℝ) ≤ (bump : ℝ) := Nat.cast_nonneg bump
  push_cast
  nlinarith

private lemma rawTangent_holds {z : R4} (hz : InBalls z) (m : Fin 4) (u v w t : Int) :
    (rawTangent m u v w t).holds z := by
  have h := hz m
  simp only [ballValue, HalfspaceZ.normalR, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at h
  simp [rawTangent, HalfspaceZ.holds, dotR, HalfspaceZ.normalR]
  nlinarith only [h,
    sq_nonneg (16 * (z 0 - (site m).a0) - u),
    sq_nonneg (16 * (z 1 - (site m).a1) - v),
    sq_nonneg (16 * (z 2 - (site m).a2) - w),
    sq_nonneg (16 * (z 3 - (site m).a3) - t)]

private lemma rawTripleWall_holds {j₀ j₁ j₂ : Fin 5} {z : R4}
    (ht : InTriple j₀ j₁ j₂ z) (k : Fin 3) (jo : Fin 5) :
    (rawTripleWall j₀ j₁ j₂ k jo).holds z := by
  rcases ht with ⟨h0, h1, h2⟩
  fin_cases k
  · have hk := h0 jo
    unfold score10R at hk
    unfold rawTripleWall
    dsimp only
    unfold HalfspaceZ.holds
    unfold dotR HalfspaceZ.normalR at hk ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hk ⊢
    push_cast; linarith
  · have hk := h1 jo
    unfold score10R at hk
    unfold rawTripleWall
    dsimp only
    unfold HalfspaceZ.holds
    unfold dotR HalfspaceZ.normalR at hk ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hk ⊢
    push_cast; linarith
  · have hk := h2 jo
    unfold score10R at hk
    unfold rawTripleWall
    dsimp only
    unfold HalfspaceZ.holds
    unfold dotR HalfspaceZ.normalR at hk ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hk ⊢
    push_cast; linarith

private lemma simultaneousBox_tripleBound {j₀ j₁ j₂ : Fin 5} {b : SimultaneousBox}
    (hv : b.valid j₀ j₁ j₂ = true) : TripleBound j₀ j₁ j₂ := by
  intro z w hz hw hzt hwt
  have hf {u : R4} (hu : InBalls u) (hut : InTriple j₀ j₁ j₂ u) :
      ∀ h ∈ (b.polyCert j₀ j₁ j₂).facets.toList, h.holds u := by
    intro h hh
    change h ∈ (b.cuts.map (simultaneousFacet j₀ j₁ j₂)).toList at hh
    rw [BTree.toList_map, List.mem_map] at hh
    obtain ⟨c, _, rfl⟩ := hh
    cases c with
    | wall k jo mult bump =>
        exact relaxHalfspace_holds (rawTripleWall_holds hut k jo) mult bump
    | tangent m u0 v0 w0 t0 mult bump =>
        exact relaxHalfspace_holds (rawTangent_holds hu m u0 v0 w0 t0) mult bump
  have hd := (b.polyCert j₀ j₁ j₂).diam_le hv (hf hz hzt) (hf hw hwt)
  simpa [SimultaneousBox.polyCert, metricFull, MetricBoundZ.D2] using hd

private lemma frameCoords_zero_eq (θ : ℝ) (x : E) :
    frameCoords 0 θ x =
      ![2 * Real.sqrt 3 * x 0,
        2 * x 1,
        2 * Real.sqrt 3 * (Real.cos θ * x 2 + Real.sin θ * x 3),
        2 * (-Real.sin θ * x 2 + Real.cos θ * x 3)] := by
  ext i
  fin_cases i <;> simp [frameCoords]

private lemma frameCoords_inBalls {x : E} (hx : InEquilateralHull x) (θ : ℝ) :
    InBalls (frameCoords 0 θ x) := by
  have hnorm : ‖x‖ ^ 2 ≤ 1 / 3 := hx.1
  have hd : ∀ i : Fin 3, dist x (contact false i) ^ 2 ≤ 1 := fun i => by
    have h1 := hx.2 i
    nlinarith [dist_nonneg (x := x) (y := contact false i)]
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hp2 : (2 * Real.sqrt 3 * (Real.cos θ * x 2 + Real.sin θ * x 3)) ^ 2 +
      3 * (2 * (-Real.sin θ * x 2 + Real.cos θ * x 3)) ^ 2 = 12 * (x 2 ^ 2 + x 3 ^ 2) := by
    ring_nf; rw [root_sq]
    linear_combination 12 * (x 2 ^ 2 + x 3 ^ 2) * hsc
  rw [norm_sq_eq_four] at hnorm
  rw [frameCoords_zero_eq]
  intro m
  fin_cases m
  · simp [ballValue, site, HalfspaceZ.normalR]
    have hp1 : (2 * Real.sqrt 3 * x 0) ^ 2 + 3 * (2 * x 1) ^ 2 = 12 * (x 0 ^ 2 + x 1 ^ 2) := by
      ring_nf; rw [root_sq]; ring
    linarith
  · have h0 := hd 0
    rw [dist_eq_norm_sub, norm_sq_eq_four] at h0; simp [contact] at h0
    simp [ballValue, site, HalfspaceZ.normalR]
    have hp1 : (2 * Real.sqrt 3 * x 0 - 2) ^ 2 + 3 * (2 * x 1) ^ 2 =
        12 * ((x 0 - Real.sqrt 3 / 3) ^ 2 + x 1 ^ 2) := by
      ring_nf; rw [root_sq]; ring
    linarith
  · have h1 := hd 1
    rw [dist_eq_norm_sub, norm_sq_eq_four] at h1; simp [contact] at h1
    simp [ballValue, site, HalfspaceZ.normalR]
    have hp1 : (2 * Real.sqrt 3 * x 0 - -1) ^ 2 + 3 * (2 * x 1 - 1) ^ 2 =
        12 * ((x 0 - -(Real.sqrt 3 / 6)) ^ 2 + (x 1 - 1 / 2) ^ 2) := by
      ring_nf; rw [root_sq]; ring
    have h1' : (x 0 - -(Real.sqrt 3 / 6)) ^ 2 + (x 1 - 1 / 2) ^ 2 + x 2 ^ 2 + x 3 ^ 2 ≤ 1 := by
      convert h1 using 3; ring
    linarith
  · have h2 := hd 2
    rw [dist_eq_norm_sub, norm_sq_eq_four] at h2; simp [contact] at h2
    simp [ballValue, site, HalfspaceZ.normalR]
    have hp1 : (2 * Real.sqrt 3 * x 0 - -1) ^ 2 + 3 * (2 * x 1 - -1) ^ 2 =
        12 * ((x 0 - -(Real.sqrt 3 / 6)) ^ 2 + (x 1 - -(1 / 2)) ^ 2) := by
      ring_nf; rw [root_sq]; ring
    have h2' : (x 0 - -(Real.sqrt 3 / 6)) ^ 2 + (x 1 - -(1 / 2)) ^ 2 + x 2 ^ 2 + x 3 ^ 2 ≤ 1 := by
      convert h2 using 3; ring
    linarith

private lemma dist_sq_eq_metricFull (θ : ℝ) (x y : E) :
    dist x y ^ 2 = distSqG metricFull.gR4 (frameCoords 0 θ x) (frameCoords 0 θ y) := by
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  rw [frameCoords_zero_eq θ x, frameCoords_zero_eq θ y, dist_eq_norm_sub, norm_sq_eq_four]
  simp only [PiLp.sub_apply, distSqG, metricFull, MetricBoundZ.gR4,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Nat.cast_one, Nat.cast_ofNat]
  ring_nf; rw [root_sq]
  linear_combination -(((x 2 - y 2) ^ 2 + (x 3 - y 3) ^ 2)) * hsc

private lemma score10R_eq_10_mul_score (k : Fin 3) (θ : ℝ) (x : E) (j : Fin 5) :
    score10R k j (frameCoords 0 θ x) = 10 * score k θ x j := by
  have hc1 : Real.cos (Real.pi * (2 / 3)) = -1 / 2 := by
    rw [show Real.pi * (2 / 3) = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  have hs1 : Real.sin (Real.pi * (2 / 3)) = Real.sqrt 3 / 2 := by
    rw [show Real.pi * (2 / 3) = Real.pi - Real.pi / 3 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]
  have hc2 : Real.cos (Real.pi * (4 / 3)) = -1 / 2 := by
    rw [show Real.pi * (4 / 3) = Real.pi / 3 + Real.pi by ring,
      Real.cos_add_pi, Real.cos_pi_div_three]; ring
  have hs2 : Real.sin (Real.pi * (4 / 3)) = -(Real.sqrt 3 / 2) := by
    rw [show Real.pi * (4 / 3) = Real.pi / 3 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_three]
  fin_cases k
  · fin_cases j <;>
      (simp [score10R, score10Row, dotR, HalfspaceZ.normalR, score, frameCoords]; ring)
  · fin_cases j <;>
      (simp [score10R, score10Row, dotR, HalfspaceZ.normalR, score, frameCoords];
       ring_nf; rw [hc1, hs1]; ring_nf; rw [root_sq]; ring)
  · fin_cases j <;>
      (simp [score10R, score10Row, dotR, HalfspaceZ.normalR, score, frameCoords];
       ring_nf; rw [hc2, hs2]; ring_nf; rw [root_sq]; ring)

private lemma inTriple_of_mem_cells {θ : ℝ} {j₀ j₁ j₂ : Fin 5} {x : E}
    (h0 : x ∈ cell 0 θ j₀) (h1 : x ∈ cell 1 θ j₁) (h2 : x ∈ cell 2 θ j₂) :
    InTriple j₀ j₁ j₂ (frameCoords 0 θ x) := by
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_⟩
  · rw [score10R_eq_10_mul_score, score10R_eq_10_mul_score]; linarith [h0 j]
  · rw [score10R_eq_10_mul_score, score10R_eq_10_mul_score]; linarith [h1 j]
  · rw [score10R_eq_10_mul_score, score10R_eq_10_mul_score]; linarith [h2 j]

/-! ## `D₃ × ℤ₂` coordinate symmetries and empty `(2, 3, 4)` orbit -/

private def rotCoord (z : R4) : R4 :=
  ![-z 0 / 2 + 3 * z 1 / 2, -z 0 / 2 - z 1 / 2, z 2, z 3]

private def flipFirst (z : R4) : R4 := ![z 0, -z 1, z 2, z 3]

private def flipFourth (z : R4) : R4 := ![z 0, z 1, z 2, -z 3]

private def swap01 : Fin 5 → Fin 5 := ![1, 0, 2, 3, 4]

private def swap23 : Fin 5 → Fin 5 := ![0, 1, 3, 2, 4]

private lemma rotCoord_inBalls {z : R4} (hz : InBalls z) : InBalls (rotCoord z) := by
  intro m
  fin_cases m
  · have h := hz 0; simp [rotCoord, ballValue, site, HalfspaceZ.normalR] at h ⊢; linarith
  · have h := hz 2; simp [rotCoord, ballValue, site, HalfspaceZ.normalR] at h ⊢; linarith
  · have h := hz 3; simp [rotCoord, ballValue, site, HalfspaceZ.normalR] at h ⊢; linarith
  · have h := hz 1; simp [rotCoord, ballValue, site, HalfspaceZ.normalR] at h ⊢; linarith

private lemma rotCoord_distSqG (z w : R4) :
    distSqG metricFull.gR4 (rotCoord z) (rotCoord w) = distSqG metricFull.gR4 z w := by
  simp [rotCoord, distSqG, metricFull, MetricBoundZ.gR4]; ring

private lemma rotCoord_inTriple {j₀ j₁ j₂ : Fin 5} {z : R4} (ht : InTriple j₀ j₁ j₂ z) :
    InTriple j₁ j₂ j₀ (rotCoord z) := by
  have hsc0 : ∀ j : Fin 5, score10R 0 j (rotCoord z) = score10R 1 j z := fun j => by
    fin_cases j <;> simp [rotCoord, score10R, score10Row, dotR, HalfspaceZ.normalR] <;> ring
  have hsc1 : ∀ j : Fin 5, score10R 1 j (rotCoord z) = score10R 2 j z := fun j => by
    fin_cases j <;> simp [rotCoord, score10R, score10Row, dotR, HalfspaceZ.normalR] <;> ring
  have hsc2 : ∀ j : Fin 5, score10R 2 j (rotCoord z) = score10R 0 j z := fun j => by
    fin_cases j <;> simp [rotCoord, score10R, score10Row, dotR, HalfspaceZ.normalR] <;> ring
  rcases ht with ⟨h0, h1, h2⟩
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_⟩
  · rw [hsc0 j, hsc0 j₁]; exact h1 j
  · rw [hsc1 j, hsc1 j₂]; exact h2 j
  · rw [hsc2 j, hsc2 j₀]; exact h0 j

private lemma tripleBound_of_rot {j₀ j₁ j₂ : Fin 5} (h : TripleBound j₁ j₂ j₀) :
    TripleBound j₀ j₁ j₂ := by
  intro z w hz hw hzt hwt
  rw [← rotCoord_distSqG z w]
  exact h (rotCoord_inBalls hz) (rotCoord_inBalls hw) (rotCoord_inTriple hzt) (rotCoord_inTriple hwt)

private lemma flipFirst_inBalls {z : R4} (hz : InBalls z) : InBalls (flipFirst z) := by
  intro m
  fin_cases m
  · have h := hz 0; simp [flipFirst, ballValue, site, HalfspaceZ.normalR] at h ⊢; linarith
  · have h := hz 1; simp [flipFirst, ballValue, site, HalfspaceZ.normalR] at h ⊢; linarith
  · have h := hz 3; simp [flipFirst, ballValue, site, HalfspaceZ.normalR] at h ⊢; linarith
  · have h := hz 2; simp [flipFirst, ballValue, site, HalfspaceZ.normalR] at h ⊢; linarith

private lemma flipFirst_distSqG (z w : R4) :
    distSqG metricFull.gR4 (flipFirst z) (flipFirst w) = distSqG metricFull.gR4 z w := by
  simp [flipFirst, distSqG, metricFull, MetricBoundZ.gR4]; ring

private lemma flipFirst_inTriple {j₀ j₁ j₂ : Fin 5} {z : R4} (ht : InTriple j₀ j₁ j₂ z) :
    InTriple (swap01 j₀) (swap01 j₂) (swap01 j₁) (flipFirst z) := by
  have hinv : ∀ j : Fin 5, swap01 (swap01 j) = j := fun j => by fin_cases j <;> rfl
  have hsc0 : ∀ j : Fin 5, score10R 0 j (flipFirst z) = score10R 0 (swap01 j) z := fun j => by
    fin_cases j <;> simp [flipFirst, swap01, score10R, score10Row, dotR, HalfspaceZ.normalR]
  have hsc1 : ∀ j : Fin 5, score10R 1 j (flipFirst z) = score10R 2 (swap01 j) z := fun j => by
    fin_cases j <;> simp [flipFirst, swap01, score10R, score10Row, dotR, HalfspaceZ.normalR]
  have hsc2 : ∀ j : Fin 5, score10R 2 j (flipFirst z) = score10R 1 (swap01 j) z := fun j => by
    fin_cases j <;> simp [flipFirst, swap01, score10R, score10Row, dotR, HalfspaceZ.normalR]
  rcases ht with ⟨h0, h1, h2⟩
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_⟩
  · rw [hsc0 j, hsc0 (swap01 j₀), hinv]; exact h0 (swap01 j)
  · rw [hsc1 j, hsc1 (swap01 j₂), hinv]; exact h2 (swap01 j)
  · rw [hsc2 j, hsc2 (swap01 j₁), hinv]; exact h1 (swap01 j)

private lemma tripleBound_of_flipFirst {a b c : Fin 5}
    (h : TripleBound a b c) : TripleBound (swap01 a) (swap01 c) (swap01 b) := by
  have hinv : ∀ j : Fin 5, swap01 (swap01 j) = j := fun j => by fin_cases j <;> rfl
  intro z w hz hw hzt hwt
  rw [← flipFirst_distSqG z w]
  have hzt' := flipFirst_inTriple hzt
  have hwt' := flipFirst_inTriple hwt
  rw [hinv a, hinv b, hinv c] at hzt' hwt'
  exact h (flipFirst_inBalls hz) (flipFirst_inBalls hw) hzt' hwt'

private lemma flipFourth_inBalls {z : R4} (hz : InBalls z) : InBalls (flipFourth z) := by
  intro m
  have h := hz m
  fin_cases m <;> simp [flipFourth, ballValue, site, HalfspaceZ.normalR] at h ⊢ <;> linarith

private lemma flipFourth_distSqG (z w : R4) :
    distSqG metricFull.gR4 (flipFourth z) (flipFourth w) = distSqG metricFull.gR4 z w := by
  simp [flipFourth, distSqG, metricFull, MetricBoundZ.gR4]; ring

private lemma flipFourth_inTriple {j₀ j₁ j₂ : Fin 5} {z : R4} (ht : InTriple j₀ j₁ j₂ z) :
    InTriple (swap23 j₀) (swap23 j₁) (swap23 j₂) (flipFourth z) := by
  have hinv : ∀ j : Fin 5, swap23 (swap23 j) = j := fun j => by fin_cases j <;> rfl
  have hsc : ∀ (k : Fin 3) (j : Fin 5),
      score10R k j (flipFourth z) = score10R k (swap23 j) z := fun k j => by
    fin_cases k <;> fin_cases j <;>
      simp [flipFourth, swap23, score10R, score10Row, dotR, HalfspaceZ.normalR]
  rcases ht with ⟨h0, h1, h2⟩
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_⟩
  · rw [hsc 0 j, hsc 0 (swap23 j₀), hinv]; exact h0 (swap23 j)
  · rw [hsc 1 j, hsc 1 (swap23 j₁), hinv]; exact h1 (swap23 j)
  · rw [hsc 2 j, hsc 2 (swap23 j₂), hinv]; exact h2 (swap23 j)

private lemma tripleBound_of_flipFourth {a b c : Fin 5}
    (h : TripleBound a b c) : TripleBound (swap23 a) (swap23 b) (swap23 c) := by
  have hinv : ∀ j : Fin 5, swap23 (swap23 j) = j := fun j => by fin_cases j <;> rfl
  intro z w hz hw hzt hwt
  rw [← flipFourth_distSqG z w]
  have hzt' := flipFourth_inTriple hzt
  have hwt' := flipFourth_inTriple hwt
  rw [hinv a, hinv b, hinv c] at hzt' hwt'
  exact h (flipFourth_inBalls hz) (flipFourth_inBalls hw) hzt' hwt'

private lemma not_inTriple_opp_second_middle (z : R4) : ¬ InTriple 2 3 4 z := by
  rintro ⟨h0, h1, h2⟩
  have h00 := h0 0; have h01 := h0 1; have h03 := h0 3
  have h10 := h1 0; have h11 := h1 1; have h12 := h1 2
  have h20 := h2 0; have h21 := h2 1; have h22 := h2 2
  simp [score10R, score10Row, dotR, HalfspaceZ.normalR] at h00 h01 h03 h10 h11 h12 h20 h21 h22
  linarith

/-- Across all of `ℝ⁴`, `cell 0 θ 2 ∩ cell 1 θ 3 ∩ cell 2 θ 4` is empty for every `θ ∈ ℝ`. -/
theorem opp_second_middle_cell_inter_empty (θ : ℝ) (x : E) :
    ¬ (x ∈ cell 0 θ 2 ∧ x ∈ cell 1 θ 3 ∧ x ∈ cell 2 θ 4) := by
  rintro ⟨h0, h1, h2⟩
  exact not_inTriple_opp_second_middle (frameCoords 0 θ x) (inTriple_of_mem_cells h0 h1 h2)

private lemma tripleBound_oppSecondMiddleEmpty : TripleBound 2 3 4 := by
  intro z _ _ _ hzt _
  exact (not_inTriple_opp_second_middle z hzt).elim

private lemma tripleBound_allFirstPos : TripleBound 0 0 0 :=
  simultaneousBox_tripleBound allFirstPosBox_valid
private lemma tripleBound_twoFirstPosOneNeg : TripleBound 0 0 1 :=
  simultaneousBox_tripleBound twoFirstPosOneNegBox_valid
private lemma tripleBound_twoFirstPosSecondPos : TripleBound 0 0 2 :=
  simultaneousBox_tripleBound twoFirstPosSecondPosBox_valid
private lemma tripleBound_twoFirstPosMiddle : TripleBound 0 0 4 :=
  simultaneousBox_tripleBound twoFirstPosMiddleBox_valid
private lemma tripleBound_oppFirstSecondPos : TripleBound 0 1 2 :=
  simultaneousBox_tripleBound oppFirstSecondPosBox_valid
private lemma tripleBound_oppFirstMiddle : TripleBound 0 1 4 :=
  simultaneousBox_tripleBound oppFirstMiddleBox_valid
private lemma tripleBound_firstPosSecondPosFirstNeg : TripleBound 0 2 1 :=
  simultaneousBox_tripleBound firstPosSecondPosFirstNegBox_valid
private lemma tripleBound_firstPosTwoSecondPos : TripleBound 0 2 2 :=
  simultaneousBox_tripleBound firstPosTwoSecondPosBox_valid
private lemma tripleBound_firstPosOppSecond : TripleBound 0 2 3 :=
  simultaneousBox_tripleBound firstPosOppSecondBox_valid
private lemma tripleBound_firstPosSecondPosMiddle : TripleBound 0 2 4 :=
  simultaneousBox_tripleBound firstPosSecondPosMiddleBox_valid
private lemma tripleBound_firstPosMiddleFirstNeg : TripleBound 0 4 1 :=
  simultaneousBox_tripleBound firstPosMiddleFirstNegBox_valid
private lemma tripleBound_firstPosMiddleSecondPos : TripleBound 0 4 2 :=
  simultaneousBox_tripleBound firstPosMiddleSecondPosBox_valid
private lemma tripleBound_firstPosTwoMiddle : TripleBound 0 4 4 :=
  simultaneousBox_tripleBound firstPosTwoMiddleBox_valid
private lemma tripleBound_twoSecondPosOneNeg : TripleBound 2 2 3 :=
  simultaneousBox_tripleBound twoSecondPosOneNegBox_valid
private lemma tripleBound_twoSecondPosMiddle : TripleBound 2 2 4 :=
  simultaneousBox_tripleBound twoSecondPosMiddleBox_valid
private lemma tripleBound_secondPosTwoMiddle : TripleBound 2 4 4 :=
  simultaneousBox_tripleBound secondPosTwoMiddleBox_valid
private lemma tripleBound_allMiddle : TripleBound 4 4 4 :=
  simultaneousBox_tripleBound allMiddleBox_valid

private lemma tripleBounds_row0 (j₁ j₂ : Fin 5) : TripleBound 0 j₁ j₂ := by
  fin_cases j₁ <;> fin_cases j₂
  · exact tripleBound_allFirstPos
  · exact tripleBound_twoFirstPosOneNeg
  · exact tripleBound_twoFirstPosSecondPos
  · exact (tripleBound_of_flipFourth tripleBound_twoFirstPosSecondPos)
  · exact tripleBound_twoFirstPosMiddle
  · exact (tripleBound_of_rot (tripleBound_of_rot tripleBound_twoFirstPosOneNeg))
  · exact (tripleBound_of_flipFirst (tripleBound_of_rot tripleBound_twoFirstPosOneNeg))
  · exact tripleBound_oppFirstSecondPos
  · exact (tripleBound_of_flipFourth tripleBound_oppFirstSecondPos)
  · exact tripleBound_oppFirstMiddle
  · exact (tripleBound_of_rot (tripleBound_of_rot tripleBound_twoFirstPosSecondPos))
  · exact tripleBound_firstPosSecondPosFirstNeg
  · exact tripleBound_firstPosTwoSecondPos
  · exact tripleBound_firstPosOppSecond
  · exact tripleBound_firstPosSecondPosMiddle
  · exact (tripleBound_of_flipFourth (tripleBound_of_rot (tripleBound_of_rot tripleBound_twoFirstPosSecondPos)))
  · exact (tripleBound_of_flipFourth tripleBound_firstPosSecondPosFirstNeg)
  · exact (tripleBound_of_flipFourth tripleBound_firstPosOppSecond)
  · exact (tripleBound_of_flipFourth tripleBound_firstPosTwoSecondPos)
  · exact (tripleBound_of_flipFourth tripleBound_firstPosSecondPosMiddle)
  · exact (tripleBound_of_rot (tripleBound_of_rot tripleBound_twoFirstPosMiddle))
  · exact tripleBound_firstPosMiddleFirstNeg
  · exact tripleBound_firstPosMiddleSecondPos
  · exact (tripleBound_of_flipFourth tripleBound_firstPosMiddleSecondPos)
  · exact tripleBound_firstPosTwoMiddle

private lemma tripleBounds_row1 (j₁ j₂ : Fin 5) : TripleBound 1 j₁ j₂ := by
  fin_cases j₁ <;> fin_cases j₂
  · exact (tripleBound_of_rot tripleBound_twoFirstPosOneNeg)
  · exact (tripleBound_of_flipFirst tripleBound_twoFirstPosOneNeg)
  · exact (tripleBound_of_rot tripleBound_firstPosSecondPosFirstNeg)
  · exact (tripleBound_of_flipFourth (tripleBound_of_rot tripleBound_firstPosSecondPosFirstNeg))
  · exact (tripleBound_of_rot tripleBound_firstPosMiddleFirstNeg)
  · exact (tripleBound_of_rot (tripleBound_of_flipFirst tripleBound_twoFirstPosOneNeg))
  · exact (tripleBound_of_flipFirst tripleBound_allFirstPos)
  · exact (tripleBound_of_rot (tripleBound_of_flipFirst tripleBound_twoFirstPosSecondPos))
  · exact (tripleBound_of_flipFourth (tripleBound_of_rot (tripleBound_of_flipFirst tripleBound_twoFirstPosSecondPos)))
  · exact (tripleBound_of_rot (tripleBound_of_flipFirst tripleBound_twoFirstPosMiddle))
  · exact (tripleBound_of_flipFirst tripleBound_oppFirstSecondPos)
  · exact (tripleBound_of_flipFirst tripleBound_twoFirstPosSecondPos)
  · exact (tripleBound_of_flipFirst tripleBound_firstPosTwoSecondPos)
  · exact (tripleBound_of_flipFourth (tripleBound_of_flipFirst tripleBound_firstPosOppSecond))
  · exact (tripleBound_of_flipFirst tripleBound_firstPosMiddleSecondPos)
  · exact (tripleBound_of_flipFourth (tripleBound_of_flipFirst tripleBound_oppFirstSecondPos))
  · exact (tripleBound_of_flipFourth (tripleBound_of_flipFirst tripleBound_twoFirstPosSecondPos))
  · exact (tripleBound_of_flipFirst tripleBound_firstPosOppSecond)
  · exact (tripleBound_of_flipFourth (tripleBound_of_flipFirst tripleBound_firstPosTwoSecondPos))
  · exact (tripleBound_of_flipFourth (tripleBound_of_flipFirst tripleBound_firstPosMiddleSecondPos))
  · exact (tripleBound_of_flipFirst tripleBound_oppFirstMiddle)
  · exact (tripleBound_of_flipFirst tripleBound_twoFirstPosMiddle)
  · exact (tripleBound_of_flipFirst tripleBound_firstPosSecondPosMiddle)
  · exact (tripleBound_of_flipFourth (tripleBound_of_flipFirst tripleBound_firstPosSecondPosMiddle))
  · exact (tripleBound_of_flipFirst tripleBound_firstPosTwoMiddle)

private lemma tripleBounds_row2 (j₁ j₂ : Fin 5) (h222 : ¬ ((2 : Fin 5) = 2 ∧ j₁ = 2 ∧ j₂ = 2)) : TripleBound 2 j₁ j₂ := by
  fin_cases j₁ <;> fin_cases j₂
  · exact (tripleBound_of_rot tripleBound_twoFirstPosSecondPos)
  · exact (tripleBound_of_rot tripleBound_oppFirstSecondPos)
  · exact (tripleBound_of_rot tripleBound_firstPosTwoSecondPos)
  · exact (tripleBound_of_flipFourth (tripleBound_of_rot tripleBound_firstPosOppSecond))
  · exact (tripleBound_of_rot tripleBound_firstPosMiddleSecondPos)
  · exact (tripleBound_of_rot (tripleBound_of_rot tripleBound_firstPosSecondPosFirstNeg))
  · exact (tripleBound_of_flipFirst (tripleBound_of_rot tripleBound_twoFirstPosSecondPos))
  · exact (tripleBound_of_rot (tripleBound_of_flipFirst tripleBound_firstPosTwoSecondPos))
  · exact (tripleBound_of_rot (tripleBound_of_flipFirst tripleBound_firstPosOppSecond))
  · exact (tripleBound_of_rot (tripleBound_of_flipFirst tripleBound_firstPosSecondPosMiddle))
  · exact (tripleBound_of_rot (tripleBound_of_rot tripleBound_firstPosTwoSecondPos))
  · exact (tripleBound_of_flipFirst (tripleBound_of_rot tripleBound_firstPosTwoSecondPos))
  · exact (h222 ⟨rfl, rfl, rfl⟩).elim
  · exact tripleBound_twoSecondPosOneNeg
  · exact tripleBound_twoSecondPosMiddle
  · exact (tripleBound_of_rot (tripleBound_of_rot tripleBound_firstPosOppSecond))
  · exact (tripleBound_of_flipFourth (tripleBound_of_flipFirst (tripleBound_of_rot tripleBound_firstPosOppSecond)))
  · exact (tripleBound_of_flipFirst tripleBound_twoSecondPosOneNeg)
  · exact (tripleBound_of_flipFourth (tripleBound_of_rot tripleBound_twoSecondPosOneNeg))
  · exact tripleBound_oppSecondMiddleEmpty
  · exact (tripleBound_of_rot (tripleBound_of_rot tripleBound_firstPosSecondPosMiddle))
  · exact (tripleBound_of_flipFirst (tripleBound_of_rot tripleBound_firstPosMiddleSecondPos))
  · exact (tripleBound_of_flipFirst tripleBound_twoSecondPosMiddle)
  · exact (tripleBound_of_flipFirst tripleBound_oppSecondMiddleEmpty)
  · exact tripleBound_secondPosTwoMiddle

private lemma tripleBounds_row3 (j₁ j₂ : Fin 5) (h333 : ¬ ((3 : Fin 5) = 3 ∧ j₁ = 3 ∧ j₂ = 3)) : TripleBound 3 j₁ j₂ := by
  fin_cases j₁ <;> fin_cases j₂
  · exact (tripleBound_of_flipFourth (tripleBound_of_rot tripleBound_twoFirstPosSecondPos))
  · exact (tripleBound_of_flipFourth (tripleBound_of_rot tripleBound_oppFirstSecondPos))
  · exact (tripleBound_of_rot tripleBound_firstPosOppSecond)
  · exact (tripleBound_of_flipFourth (tripleBound_of_rot tripleBound_firstPosTwoSecondPos))
  · exact (tripleBound_of_flipFourth (tripleBound_of_rot tripleBound_firstPosMiddleSecondPos))
  · exact (tripleBound_of_flipFourth (tripleBound_of_rot (tripleBound_of_rot tripleBound_firstPosSecondPosFirstNeg)))
  · exact (tripleBound_of_flipFourth (tripleBound_of_flipFirst (tripleBound_of_rot tripleBound_twoFirstPosSecondPos)))
  · exact (tripleBound_of_flipFourth (tripleBound_of_rot (tripleBound_of_flipFirst tripleBound_firstPosOppSecond)))
  · exact (tripleBound_of_flipFourth (tripleBound_of_rot (tripleBound_of_flipFirst tripleBound_firstPosTwoSecondPos)))
  · exact (tripleBound_of_flipFourth (tripleBound_of_rot (tripleBound_of_flipFirst tripleBound_firstPosSecondPosMiddle)))
  · exact (tripleBound_of_flipFourth (tripleBound_of_rot (tripleBound_of_rot tripleBound_firstPosOppSecond)))
  · exact (tripleBound_of_flipFirst (tripleBound_of_rot tripleBound_firstPosOppSecond))
  · exact (tripleBound_of_rot tripleBound_twoSecondPosOneNeg)
  · exact (tripleBound_of_flipFourth (tripleBound_of_flipFirst tripleBound_twoSecondPosOneNeg))
  · exact (tripleBound_of_flipFourth tripleBound_oppSecondMiddleEmpty)
  · exact (tripleBound_of_flipFourth (tripleBound_of_rot (tripleBound_of_rot tripleBound_firstPosTwoSecondPos)))
  · exact (tripleBound_of_flipFourth (tripleBound_of_flipFirst (tripleBound_of_rot tripleBound_firstPosTwoSecondPos)))
  · exact (tripleBound_of_flipFourth tripleBound_twoSecondPosOneNeg)
  · exact (h333 ⟨rfl, rfl, rfl⟩).elim
  · exact (tripleBound_of_flipFourth tripleBound_twoSecondPosMiddle)
  · exact (tripleBound_of_flipFourth (tripleBound_of_rot (tripleBound_of_rot tripleBound_firstPosSecondPosMiddle)))
  · exact (tripleBound_of_flipFourth (tripleBound_of_flipFirst (tripleBound_of_rot tripleBound_firstPosMiddleSecondPos)))
  · exact (tripleBound_of_rot (tripleBound_of_rot tripleBound_oppSecondMiddleEmpty))
  · exact (tripleBound_of_flipFourth (tripleBound_of_flipFirst tripleBound_twoSecondPosMiddle))
  · exact (tripleBound_of_flipFourth tripleBound_secondPosTwoMiddle)

private lemma tripleBounds_row4 (j₁ j₂ : Fin 5) : TripleBound 4 j₁ j₂ := by
  fin_cases j₁ <;> fin_cases j₂
  · exact (tripleBound_of_rot tripleBound_twoFirstPosMiddle)
  · exact (tripleBound_of_rot tripleBound_oppFirstMiddle)
  · exact (tripleBound_of_rot tripleBound_firstPosSecondPosMiddle)
  · exact (tripleBound_of_flipFourth (tripleBound_of_rot tripleBound_firstPosSecondPosMiddle))
  · exact (tripleBound_of_rot tripleBound_firstPosTwoMiddle)
  · exact (tripleBound_of_rot (tripleBound_of_rot tripleBound_firstPosMiddleFirstNeg))
  · exact (tripleBound_of_flipFirst (tripleBound_of_rot tripleBound_twoFirstPosMiddle))
  · exact (tripleBound_of_rot (tripleBound_of_flipFirst tripleBound_firstPosMiddleSecondPos))
  · exact (tripleBound_of_flipFourth (tripleBound_of_rot (tripleBound_of_flipFirst tripleBound_firstPosMiddleSecondPos)))
  · exact (tripleBound_of_rot (tripleBound_of_flipFirst tripleBound_firstPosTwoMiddle))
  · exact (tripleBound_of_rot (tripleBound_of_rot tripleBound_firstPosMiddleSecondPos))
  · exact (tripleBound_of_flipFirst (tripleBound_of_rot tripleBound_firstPosSecondPosMiddle))
  · exact (tripleBound_of_rot tripleBound_twoSecondPosMiddle)
  · exact (tripleBound_of_rot tripleBound_oppSecondMiddleEmpty)
  · exact (tripleBound_of_rot tripleBound_secondPosTwoMiddle)
  · exact (tripleBound_of_flipFourth (tripleBound_of_rot (tripleBound_of_rot tripleBound_firstPosMiddleSecondPos)))
  · exact (tripleBound_of_flipFourth (tripleBound_of_flipFirst (tripleBound_of_rot tripleBound_firstPosSecondPosMiddle)))
  · exact (tripleBound_of_flipFirst (tripleBound_of_rot tripleBound_oppSecondMiddleEmpty))
  · exact (tripleBound_of_flipFourth (tripleBound_of_rot tripleBound_twoSecondPosMiddle))
  · exact (tripleBound_of_flipFourth (tripleBound_of_rot tripleBound_secondPosTwoMiddle))
  · exact (tripleBound_of_rot (tripleBound_of_rot tripleBound_firstPosTwoMiddle))
  · exact (tripleBound_of_flipFirst (tripleBound_of_rot tripleBound_firstPosTwoMiddle))
  · exact (tripleBound_of_rot (tripleBound_of_rot tripleBound_secondPosTwoMiddle))
  · exact (tripleBound_of_flipFourth (tripleBound_of_rot (tripleBound_of_rot tripleBound_secondPosTwoMiddle)))
  · exact tripleBound_allMiddle

private lemma all_nondiagonal_tripleBounds (j₀ j₁ j₂ : Fin 5)
    (h222 : ¬ (j₀ = 2 ∧ j₁ = 2 ∧ j₂ = 2))
    (h333 : ¬ (j₀ = 3 ∧ j₁ = 3 ∧ j₂ = 3)) :
    TripleBound j₀ j₁ j₂ := by
  fin_cases j₀
  · exact tripleBounds_row0 j₁ j₂
  · exact tripleBounds_row1 j₁ j₂
  · exact tripleBounds_row2 j₁ j₂ h222
  · exact tripleBounds_row3 j₁ j₂ h333
  · exact tripleBounds_row4 j₁ j₂

/-! ## Main 125-triple classification and multi-angle impossibility theorems -/

/-- Every non-diagonal simultaneous cell triple `(j₀, j₁, j₂) ∉ {(2, 2, 2), (3, 3, 3)}`
at fixed second-plane angle `θ` has squared Euclidean diameter `≤ 998 / 1000 < 1`
on `InEquilateralHull`. -/
theorem three_contact_nondiagonal_dist_sq_le {θ : ℝ} {j₀ j₁ j₂ : Fin 5}
    (h222 : ¬ (j₀ = 2 ∧ j₁ = 2 ∧ j₂ = 2))
    (h333 : ¬ (j₀ = 3 ∧ j₁ = 3 ∧ j₂ = 3))
    {p q : E} (hp : InEquilateralHull p) (hq : InEquilateralHull q)
    (hp0 : p ∈ cell 0 θ j₀) (hp1 : p ∈ cell 1 θ j₁) (hp2 : p ∈ cell 2 θ j₂)
    (hq0 : q ∈ cell 0 θ j₀) (hq1 : q ∈ cell 1 θ j₁) (hq2 : q ∈ cell 2 θ j₂) :
    dist p q ^ 2 ≤ 998 / 1000 := by
  rw [dist_sq_eq_metricFull θ p q]
  exact all_nondiagonal_tripleBounds j₀ j₁ j₂ h222 h333
    (frameCoords_inBalls hp θ) (frameCoords_inBalls hq θ)
    (inTriple_of_mem_cells hp0 hp1 hp2) (inTriple_of_mem_cells hq0 hq1 hq2)

/-- Complete `125`-triple simultaneous three-contact classification: any unit chord
`(p, q)` in `InEquilateralHull` simultaneously lying in `cell 0 θ j₀`, `cell 1 θ j₁`,
and `cell 2 θ j₂` must belong to the diagonal second-plane triples `(2, 2, 2)` or `(3, 3, 3)`. -/
theorem three_contact_chord_eq_second_plane_diagonal {θ : ℝ} {j₀ j₁ j₂ : Fin 5}
    {p q : E} (hp : InEquilateralHull p) (hq : InEquilateralHull q)
    (hp0 : p ∈ cell 0 θ j₀) (hp1 : p ∈ cell 1 θ j₁) (hp2 : p ∈ cell 2 θ j₂)
    (hq0 : q ∈ cell 0 θ j₀) (hq1 : q ∈ cell 1 θ j₁) (hq2 : q ∈ cell 2 θ j₂)
    (hd : dist p q = 1) :
    (j₀ = 2 ∧ j₁ = 2 ∧ j₂ = 2) ∨ (j₀ = 3 ∧ j₁ = 3 ∧ j₂ = 3) := by
  by_contra hnot
  rcases not_or.mp hnot with ⟨h222, h333⟩
  have hle := three_contact_nondiagonal_dist_sq_le h222 h333 hp hq hp0 hp1 hp2 hq0 hq1 hq2
  rw [hd] at hle
  norm_num at hle

/-- Two-contact ceiling for wide-arc and middle-cell chords: any unit chord `(p, q)` in
`InEquilateralHull` lying in `cell k θ j` with `j ∈ {0, 1, 4}` cannot block all three
contacts at angle `θ`. -/
theorem side_or_mid_chord_blocks_at_most_two_contacts {k : Fin 3} {θ : ℝ} {j : Fin 5}
    (hj : j = 0 ∨ j = 1 ∨ j = 4)
    {p q : E} (hp : InEquilateralHull p) (hq : InEquilateralHull q)
    (hpc : p ∈ cell k θ j) (hqc : q ∈ cell k θ j) (hd : dist p q = 1) :
    ¬ ∀ k' : Fin 3, ∃ j' : Fin 5, p ∈ cell k' θ j' ∧ q ∈ cell k' θ j' := by
  intro hall
  obtain ⟨j₀, hp0, hq0⟩ := hall 0
  obtain ⟨j₁, hp1, hq1⟩ := hall 1
  obtain ⟨j₂, hp2, hq2⟩ := hall 2
  have hne2 : j ≠ 2 := by
    rcases hj with rfl | rfl | rfl <;> decide
  have hne3 : j ≠ 3 := by
    rcases hj with rfl | rfl | rfl <;> decide
  fin_cases k
  · rcases three_contact_chord_eq_second_plane_diagonal hp hq hpc hp1 hp2 hqc hq1 hq2 hd with
      ⟨h, _, _⟩ | ⟨h, _, _⟩
    · exact hne2 h
    · exact hne3 h
  · rcases three_contact_chord_eq_second_plane_diagonal hp hq hp0 hpc hp2 hq0 hqc hq2 hd with
      ⟨_, h, _⟩ | ⟨_, h, _⟩
    · exact hne2 h
    · exact hne3 h
  · rcases three_contact_chord_eq_second_plane_diagonal hp hq hp0 hp1 hpc hq0 hq1 hqc hd with
      ⟨_, _, h⟩ | ⟨_, _, h⟩
    · exact hne2 h
    · exact hne3 h

/-- Three-angle pigeonhole impossibility: for any three angles `θ₀, θ₁, θ₂ ∈ ℝ` pairwise
separated by `Real.cos (θ_b - θ_a) ≤ 7 / 8` (for instance `θ, θ + 2π/3, θ + 4π/3`),
no single unit chord `(p, q)` in `InEquilateralHull` can block all three contacts at
all three angles. -/
theorem no_single_chord_blocks_three_contacts_at_three_separated_angles
    {θ : Fin 3 → ℝ}
    (h01 : Real.cos (θ 1 - θ 0) ≤ 7 / 8)
    (h02 : Real.cos (θ 2 - θ 0) ≤ 7 / 8)
    (h12 : Real.cos (θ 2 - θ 1) ≤ 7 / 8)
    {p q : E} (hp : InEquilateralHull p) (hq : InEquilateralHull q)
    (hd : dist p q = 1) :
    ¬ ∀ a : Fin 3, ∀ k : Fin 3, ∃ j : Fin 5, p ∈ cell k (θ a) j ∧ q ∈ cell k (θ a) j := by
  intro hall
  have hcell : ∀ a : Fin 3,
      (p ∈ cell 0 (θ a) 2 ∧ q ∈ cell 0 (θ a) 2) ∨
      (p ∈ cell 0 (θ a) 3 ∧ q ∈ cell 0 (θ a) 3) := by
    intro a
    obtain ⟨j₀, hp0, hq0⟩ := hall a 0
    obtain ⟨j₁, hp1, hq1⟩ := hall a 1
    obtain ⟨j₂, hp2, hq2⟩ := hall a 2
    rcases three_contact_chord_eq_second_plane_diagonal hp hq hp0 hp1 hp2 hq0 hq1 hq2 hd with
      ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
    · exact Or.inl ⟨hp0, hq0⟩
    · exact Or.inr ⟨hp0, hq0⟩
  rcases hcell 0 with ⟨hp02, hq02⟩ | ⟨hp03, hq03⟩
  · rcases hcell 1 with ⟨hp12, hq12⟩ | ⟨hp13, hq13⟩
    · have hgt := ThreeContactAngularSpan.second_plane_cell_cos_sub_gt
        0 (Or.inl rfl) hp hq hp02 hq02 hp12 hq12 hd
      linarith
    · rcases hcell 2 with ⟨hp22, hq22⟩ | ⟨hp23, hq23⟩
      · have hgt := ThreeContactAngularSpan.second_plane_cell_cos_sub_gt
          0 (Or.inl rfl) hp hq hp02 hq02 hp22 hq22 hd
        linarith
      · have hgt := ThreeContactAngularSpan.second_plane_cell_cos_sub_gt
          0 (Or.inr rfl) hp hq hp13 hq13 hp23 hq23 hd
        linarith
  · rcases hcell 1 with ⟨hp12, hq12⟩ | ⟨hp13, hq13⟩
    · rcases hcell 2 with ⟨hp22, hq22⟩ | ⟨hp23, hq23⟩
      · have hgt := ThreeContactAngularSpan.second_plane_cell_cos_sub_gt
          0 (Or.inl rfl) hp hq hp12 hq12 hp22 hq22 hd
        linarith
      · have hgt := ThreeContactAngularSpan.second_plane_cell_cos_sub_gt
          0 (Or.inr rfl) hp hq hp03 hq03 hp23 hq23 hd
        linarith
    · have hgt := ThreeContactAngularSpan.second_plane_cell_cos_sub_gt
        0 (Or.inr rfl) hp hq hp03 hq03 hp13 hq13 hd
      linarith

end

end TruthMines.BorsukLowDimension.ThreeContactSimultaneousExclusion
