module

public import TruthMines.Results.ArcMatrixKernelRigidity.Statement
public import TruthMines.Core.LinearAlgebra.ArcMatrix.NormalRationalCurves
public import TruthMines.Results.FanSystemConicRigidity.ProjectiveConicRigidity

/-!
# Six-point conic comparisons for the arc matrix results

The general projective arc and normal rational curve machinery now resides in
Core. This file retains only the two bridges to the application's six-point
conic predicates.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.ArcMatrixKernelRigidity

open Finset Matrix Polynomial
open TruthMines.Core.LinearAlgebra.ArcMatrix.ProjectiveArcs TruthMines.Core.LinearAlgebra.ArcMatrix.NormalRationalCurves

section GeneralArcs

variable {K : Type*} [Field K]

/-- Equivalence between `IsArc` (at `m = 6, k = 3`) and `FanSystemConicRigidity.IsArc6`. -/
theorem isArc_iff_isArc6 {v : Fin 6 → Fin 3 → K} :
    IsArc v ↔ TruthMines.FanSystemConicRigidity.IsArc6 v := by
  constructor
  · intro hv i j k hij hik hjk
    rw [TruthMines.FanSystemConicRigidity.det3_eq_matrix_det]
    let idx : Fin 3 → Fin 6 := ![i, j, k]
    have hidx : Function.Injective idx := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp [idx] at hab ⊢
      · exact (hij hab).elim
      · exact (hik hab).elim
      · exact (hij hab.symm).elim
      · exact (hjk hab).elim
      · exact (hik hab.symm).elim
      · exact (hjk hab.symm).elim
    have hmat : Matrix.of ![v i, v j, v k] = Matrix.of (fun r => v (idx r)) := by
      ext r c; fin_cases r <;> rfl
    rw [hmat]
    exact hv idx hidx
  · intro hv idx hidx
    have hmat : Matrix.of (fun r => v (idx r)) = Matrix.of ![v (idx 0), v (idx 1), v (idx 2)] := by
      ext r c; fin_cases r <;> rfl
    rw [hmat, ← TruthMines.FanSystemConicRigidity.det3_eq_matrix_det]
    exact hv (idx 0) (idx 1) (idx 2)
      (hidx.ne (by decide)) (hidx.ne (by decide)) (hidx.ne (by decide))

end GeneralArcs

section NormalRationalCurves

variable {K : Type*} [Field K]

/-- Exact equivalence between `LiesOnConic` (from `FanSystemConicRigidity`) and `LiesOnNRC` for
6-arcs in `PG(2, K)`. -/
theorem liesOnConic_iff_liesOnNRC {v : Fin 6 → Fin 3 → K} (hv : IsArc v) :
    TruthMines.FanSystemConicRigidity.LiesOnConic v ↔ LiesOnNRC v := by
  obtain ⟨P, s, hP, hs, hfr⟩ := exists_standard_frame (by omega : 3 + 1 ≤ 6) hv
  set v' : Fin 6 → Fin 3 → K := fun i => s i • P.mulVec (v i)
  have hv' : IsArc v' := isArc_transform hP hs hv
  rw [← TruthMines.FanSystemConicRigidity.liesOnConic_transform hP hs,
    ← liesOnNRC_transform_iff hP hs]
  -- Normalize points 4 and 5 so coordinate 0 is 1 (matching framed6 a b c d).
  have h40 := framed_arc_coords_ne_zero (by omega : 3 + 1 ≤ 6) hv' hfr (by decide : 4 ≤ (4 : Fin 6).val) 0
  have h50 := framed_arc_coords_ne_zero (by omega : 3 + 1 ≤ 6) hv' hfr (by decide : 4 ≤ (5 : Fin 6).val) 0
  let t : Fin 6 → K := fun i => if i = 4 then (v' 4 0)⁻¹ else if i = 5 then (v' 5 0)⁻¹ else 1
  have ht : ∀ i : Fin 6, t i ≠ 0 := by
    intro i; fin_cases i <;> simp [t, h40, h50]
  let a : K := v' 4 1 * (v' 4 0)⁻¹
  let b : K := v' 4 2 * (v' 4 0)⁻¹
  let c : K := v' 5 1 * (v' 5 0)⁻¹
  let d : K := v' 5 2 * (v' 5 0)⁻¹
  have hfeq : (fun i => t i • (1 : Matrix (Fin 3) (Fin 3) K).mulVec (v' i)) =
      TruthMines.FanSystemConicRigidity.framed6 a b c d := by
    funext i m
    fin_cases i
    · have h0 : v' 0 = Pi.single 0 (1 : K) := hfr.1 0
      fin_cases m <;> simp [t, h0, TruthMines.FanSystemConicRigidity.framed6]
    · have h1 : v' 1 = Pi.single 1 (1 : K) := hfr.1 1
      fin_cases m <;> simp [t, h1, TruthMines.FanSystemConicRigidity.framed6]
    · have h2 : v' 2 = Pi.single 2 (1 : K) := hfr.1 2
      fin_cases m <;> simp [t, h2, TruthMines.FanSystemConicRigidity.framed6]
    · have h3 : v' 3 = fun _ => 1 := hfr.2
      fin_cases m <;> simp [t, h3, TruthMines.FanSystemConicRigidity.framed6]
    · fin_cases m <;> simp [t, a, b, TruthMines.FanSystemConicRigidity.framed6, inv_mul_cancel₀ h40, mul_comm]
    · fin_cases m <;> simp [t, c, d, TruthMines.FanSystemConicRigidity.framed6, inv_mul_cancel₀ h50, mul_comm]
  rw [← TruthMines.FanSystemConicRigidity.liesOnConic_transform (P := (1 : Matrix (Fin 3) (Fin 3) K)) (by simp) ht,
    ← liesOnNRC_transform_iff (P := (1 : Matrix (Fin 3) (Fin 3) K)) (by simp) ht, hfeq]
  have hfr_f6 : IsFramed (by omega : 3 + 1 ≤ 6) (TruthMines.FanSystemConicRigidity.framed6 a b c d) := by
    refine ⟨fun j => ?_, ?_⟩
    · fin_cases j <;> funext m <;> fin_cases m <;> simp [TruthMines.FanSystemConicRigidity.framed6]
    · funext m; fin_cases m <;> simp [TruthMines.FanSystemConicRigidity.framed6]
  have harc_f6 : IsArc (TruthMines.FanSystemConicRigidity.framed6 a b c d) := by
    rw [← hfeq]; exact isArc_transform (by simp) ht hv'
  have harc6_f6 : TruthMines.FanSystemConicRigidity.IsArc6 (TruthMines.FanSystemConicRigidity.framed6 a b c d) :=
    isArc_iff_isArc6.mp harc_f6
  rw [TruthMines.FanSystemConicRigidity.framed6_liesOnConic_iff_det_eq_zero harc6_f6,
    framed_liesOnNRC_iff_cremona_collinear (by omega) (by omega) harc_f6 hfr_f6]
  have ha0 : a ≠ 0 := by
    simpa [TruthMines.FanSystemConicRigidity.framed6] using
      framed_arc_coords_ne_zero (by omega : 3 + 1 ≤ 6) harc_f6 hfr_f6 (by decide : 4 ≤ (4 : Fin 6).val) 1
  have hb0 : b ≠ 0 := by
    simpa [TruthMines.FanSystemConicRigidity.framed6] using
      framed_arc_coords_ne_zero (by omega : 3 + 1 ≤ 6) harc_f6 hfr_f6 (by decide : 4 ≤ (4 : Fin 6).val) 2
  have hc0 : c ≠ 0 := by
    simpa [TruthMines.FanSystemConicRigidity.framed6] using
      framed_arc_coords_ne_zero (by omega : 3 + 1 ≤ 6) harc_f6 hfr_f6 (by decide : 4 ≤ (5 : Fin 6).val) 1
  have hd0 : d ≠ 0 := by
    simpa [TruthMines.FanSystemConicRigidity.framed6] using
      framed_arc_coords_ne_zero (by omega : 3 + 1 ≤ 6) harc_f6 hfr_f6 (by decide : 4 ≤ (5 : Fin 6).val) 2
  have ha1 : a ≠ 1 := by
    intro h
    have := framed_arc_coords_injective (by omega : 3 + 1 ≤ 6) harc_f6 hfr_f6 (by decide : 4 ≤ (4 : Fin 6).val)
      (show TruthMines.FanSystemConicRigidity.framed6 a b c d 4 1 =
        TruthMines.FanSystemConicRigidity.framed6 a b c d 4 0 by simpa [TruthMines.FanSystemConicRigidity.framed6] using h)
    exact absurd this (by decide)
  constructor
  · intro hdet r hr
    have hr45 : r = 4 ∨ r = 5 := by fin_cases r <;> simp at hr ⊢
    rcases hr45 with rfl | rfl
    · exact ⟨0, 1, fun j => by simp⟩
    · have ha1' : a⁻¹ - 1 ≠ 0 := by
        intro h0
        apply ha1
        have : a⁻¹ = 1 := sub_eq_zero.mp h0
        exact inv_injective (by simpa using this)
      let β : K := (c⁻¹ - 1) * (a⁻¹ - 1)⁻¹
      let α : K := 1 - β
      refine ⟨α, β, fun j => ?_⟩
      fin_cases j
      · simp [TruthMines.FanSystemConicRigidity.framed6, α]
      · simp only [TruthMines.FanSystemConicRigidity.framed6, Matrix.cons_val_one, Matrix.head_cons,
          α, β]
        have : (1 - (c⁻¹ - 1) * (a⁻¹ - 1)⁻¹) + (c⁻¹ - 1) * (a⁻¹ - 1)⁻¹ * a⁻¹ = c⁻¹ := by
          have : (c⁻¹ - 1) * (a⁻¹ - 1)⁻¹ * (a⁻¹ - 1) = c⁻¹ - 1 := by
            rw [mul_assoc, inv_mul_cancel₀ ha1', mul_one]
          linear_combination this
        exact this.symm
      · change d⁻¹ = α + β * b⁻¹
        simp only [TruthMines.FanSystemConicRigidity.framedConicDet] at hdet
        have hstep : (d⁻¹ - 1) * (a⁻¹ - 1) = (c⁻¹ - 1) * (b⁻¹ - 1) := by
          have h1 : (a * b * c * d) * ((c⁻¹ - 1) * (b⁻¹ - 1) - (d⁻¹ - 1) * (a⁻¹ - 1)) =
              a * d * (b - 1) * (c - 1) - b * c * (a - 1) * (d - 1) := by
            field_simp [ha0, hb0, hc0, hd0]; ring
          rw [hdet] at h1
          have habcd : a * b * c * d ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero ha0 hb0) hc0) hd0
          exact (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left habcd)).symm
        have hstep2 : d⁻¹ - 1 = (c⁻¹ - 1) * (a⁻¹ - 1)⁻¹ * (b⁻¹ - 1) := by
          calc d⁻¹ - 1 = ((d⁻¹ - 1) * (a⁻¹ - 1)) * (a⁻¹ - 1)⁻¹ := by
                rw [mul_assoc, mul_inv_cancel₀ ha1', mul_one]
            _ = (c⁻¹ - 1) * (b⁻¹ - 1) * (a⁻¹ - 1)⁻¹ := by rw [hstep]
            _ = (c⁻¹ - 1) * (a⁻¹ - 1)⁻¹ * (b⁻¹ - 1) := by ring
        dsimp only [α, β]
        linear_combination hstep2
  · intro hcoll
    obtain ⟨α, β, h5⟩ := hcoll 5 (by decide)
    have h50' : (1 : K) = α + β := by
      simpa [TruthMines.FanSystemConicRigidity.framed6] using h5 0
    have h51' : c⁻¹ = α + β * a⁻¹ := by
      simpa [TruthMines.FanSystemConicRigidity.framed6] using h5 1
    have h52' : d⁻¹ = α + β * b⁻¹ := by
      simpa [TruthMines.FanSystemConicRigidity.framed6] using h5 2
    have hmul : (c⁻¹ - 1) * (b⁻¹ - 1) = (d⁻¹ - 1) * (a⁻¹ - 1) := by
      linear_combination (b⁻¹ - 1) * (h51' - h50') - (a⁻¹ - 1) * (h52' - h50')
    simp only [TruthMines.FanSystemConicRigidity.framedConicDet]
    have hclear : (a * b * c * d) * ((c⁻¹ - 1) * (b⁻¹ - 1) - (d⁻¹ - 1) * (a⁻¹ - 1)) = 0 := by
      rw [sub_eq_zero.mpr hmul, mul_zero]
    have hident : (a * b * c * d) * ((c⁻¹ - 1) * (b⁻¹ - 1) - (d⁻¹ - 1) * (a⁻¹ - 1)) =
        a * d * (b - 1) * (c - 1) - b * c * (a - 1) * (d - 1) := by
      field_simp [ha0, hb0, hc0, hd0]
      ring
    rw [← hident]
    exact hclear

end NormalRationalCurves

end TruthMines.ArcMatrixKernelRigidity
