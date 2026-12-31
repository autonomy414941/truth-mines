module

public import TruthMines.Core.LinearAlgebra.ArcMatrix.NormalRationalCurves

/-! A Cremona obstruction in coordinates relative to six arbitrary arc points. -/

@[expose] public section

open TruthMines.Core.LinearAlgebra.ArcMatrix.ProjectiveArcs TruthMines.Core.LinearAlgebra.ArcMatrix.NormalRationalCurves

namespace TruthMines.FanSubfieldObstruction.NrcSecant

open Finset Matrix TruthMines.ArcMatrixKernelRigidity

variable {K : Type*} [Field K]

/-- Before frame normalization, the coordinatewise ratios of the three
subsequent rows satisfy one affine relation whenever the arc lies on an NRC. -/
theorem frame_ratio_relations {v : Fin 11 → Fin 6 → K} (ha : IsArc v) (hn : LiesOnNRC v)
    (c : Fin 11 → Fin 6 → K)
    (hc : ∀ i, v i = ∑ j : Fin 6, c i j • v ⟨j.val, by omega⟩) :
    (∀ i : Fin 11, 6 ≤ i.val → ∀ j, c i j ≠ 0) ∧
      ∀ i : Fin 11, 7 ≤ i.val → ∃ a b : K, ∀ j : Fin 6, c 6 j / c i j = a + b * (c 6 j / c 7 j) := by
  classical
  obtain ⟨P,s,hP,hs,hfr⟩ := exists_standard_frame (by decide : 6 + 1 ≤ 11) ha
  let w := fun i => s i • P.mulVec (v i)
  have hwa : IsArc w := isArc_transform hP hs ha
  have hwn : LiesOnNRC w := (liesOnNRC_transform_iff hP hs).mpr hn
  have he (j : Fin 6) : P.mulVec (v ⟨j.val, by omega⟩) =
      (s ⟨j.val, by omega⟩)⁻¹ • Pi.single j 1 := by
    rw [← hfr.1 j, inv_smul_smul₀ (hs _)]
  have hw (i : Fin 11) (j : Fin 6) :
      w i j = s i * c i j / s ⟨j.val, by omega⟩ := by
    change s i * P.mulVec (v i) j = _
    calc
      _ = s i * P.mulVec (∑ k : Fin 6, c i k • v ⟨k.val, by omega⟩) j := by rw [← hc i]
      _ = _ := by
        simp [Matrix.mulVec_sum, Matrix.mulVec_smul, he, Pi.single_apply, Finset.sum_apply,
          div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
  have h6 (j : Fin 6) : s ⟨j.val, by omega⟩ = s 6 * c 6 j := by
    have h : w 6 j = 1 := congrFun hfr.2 j
    rw [hw, div_eq_iff (hs _), one_mul] at h
    exact h.symm
  have hinv (i : Fin 11) (j : Fin 6) :
      (w i j)⁻¹ = (s 6 / s i) * (c 6 j / c i j) := by
    rw [hw, h6]
    simp only [div_eq_mul_inv, _root_.mul_inv_rev, inv_inv]
    ring
  constructor
  · intro i hi j e
    by_cases h : i=6
    · subst i
      apply hs ⟨j.val, by omega⟩
      rw [h6,e,mul_zero]
    have hn := framed_arc_coords_ne_zero (by decide) hwa hfr (r := i) (by omega) j
    apply hn
    rw [hw,e,mul_zero,zero_div]
  intro i hi
  obtain ⟨a,b,hab⟩ := (framed_liesOnNRC_iff_cremona_collinear (by decide) (by decide)
    hwa hfr).mp hwn i hi
  refine ⟨a * (s i / s 6), (b * (s i / s 7)), fun j => ?_⟩
  have eq := hab j
  change (w i j)⁻¹ = a + b * (w 7 j)⁻¹ at eq
  rw [hinv, hinv] at eq
  field_simp [hs] at eq ⊢
  linear_combination eq

/-- Before frame normalization, the coordinatewise ratios of the three
subsequent rows satisfy one affine relation whenever the arc lies on an NRC. -/
theorem frame_ratio_relation {v : Fin 11 → Fin 6 → K} (ha : IsArc v) (hn : LiesOnNRC v)
    (c : Fin 11 → Fin 6 → K)
    (hc : ∀ i, v i = ∑ j : Fin 6, c i j • v ⟨j.val, by omega⟩) :
    ∃ a b : K, ∀ j : Fin 6, c 6 j / c 8 j = a + b * (c 6 j / c 7 j) :=
  (frame_ratio_relations ha hn c hc).2 8 (by decide)

end TruthMines.FanSubfieldObstruction.NrcSecant
