module

public import TruthMines.Results.PPWEigenvalueSumConjecture3D.CertificateData3D
public import TruthMines.Results.PPWEigenvalueSumConjecture3D.WitnessRegularity3D

/-!
# Full 3D Ordered Anisotropy Simplex Reduction (`three_dim_barta_family_of_certificate`)

Bridges the 73-region dyadic rational certificate `ThreeDimPPWBartaCoverHolds`
(`1` Regime I `O(h²)`-divided unit-ball corner triangle on `0 ≤ p + q ≤ 1 / 8` + `42` unit-ball
trapezoid mesh triangles + `30` two-zone outer-ellipsoid trapezoid mesh triangles on
`1 / 8 ≤ p + q < 1`) to the continuum 3D anisotropic Barta witness hypothesis of
`three_dim_ppw_sum_le_of_barta_family` across every ordered positive anisotropy triple
`0 < a₁ ≤ a₂ ≤ a₃` with `a₁ + a₂ + a₃ = 3`.
-/


@[expose] public section

set_option autoImplicit false

open Set Filter ContinuousLinearMap
open scoped BigOperators Topology
open TruthMines.DirichletEigenvalueRatioBounds
open TruthMines.ThreeDimDirichletEigenvalueRatios

namespace TruthMines.PPWEigenvalueSumConjecture3D

noncomputable section

/-! ## 1. Finite Sum Unpackers, Vector Evaluation Helpers, and Piece-to-Witness Reduction -/

private lemma sum_fin3 (f : Fin 3 → ℝ) :
    ∑ i : Fin 3, f i = f 0 + f 1 + f 2 := by
  rw [Fin.sum_univ_three]

private lemma sum_fin5 (f : Fin 5 → ℝ) :
    ∑ i : Fin 5, f i = f 0 + f 1 + f 2 + f 3 + f 4 := by
  iterate 5 rw [Fin.sum_univ_succ]
  rw [Fin.sum_univ_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + 0)))) = _
  ring

private lemma sum_fin10 (f : Fin 10 → ℝ) :
    ∑ i : Fin 10, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  iterate 10 rw [Fin.sum_univ_succ]
  rw [Fin.sum_univ_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + 0))))))))) = _
  ring

private lemma vec3_0 (a0 a1 a2 : ℝ) : (![a0, a1, a2] : Fin 3 → ℝ) 0 = a0 := rfl
private lemma vec3_1 (a0 a1 a2 : ℝ) : (![a0, a1, a2] : Fin 3 → ℝ) 1 = a1 := rfl
private lemma vec3_2 (a0 a1 a2 : ℝ) : (![a0, a1, a2] : Fin 3 → ℝ) 2 = a2 := rfl
private lemma vec5_0 (a0 a1 a2 a3 a4 : ℝ) : (![a0, a1, a2, a3, a4] : Fin 5 → ℝ) 0 = a0 := rfl
private lemma fin5_val_0 : (((0 : Fin 5)).val) = 0 := rfl
private lemma vec5_1 (a0 a1 a2 a3 a4 : ℝ) : (![a0, a1, a2, a3, a4] : Fin 5 → ℝ) 1 = a1 := rfl
private lemma fin5_val_1 : (((1 : Fin 5)).val) = 1 := rfl
private lemma vec5_2 (a0 a1 a2 a3 a4 : ℝ) : (![a0, a1, a2, a3, a4] : Fin 5 → ℝ) 2 = a2 := rfl
private lemma fin5_val_2 : (((2 : Fin 5)).val) = 2 := rfl
private lemma vec5_3 (a0 a1 a2 a3 a4 : ℝ) : (![a0, a1, a2, a3, a4] : Fin 5 → ℝ) 3 = a3 := rfl
private lemma fin5_val_3 : (((3 : Fin 5)).val) = 3 := rfl
private lemma vec5_4 (a0 a1 a2 a3 a4 : ℝ) : (![a0, a1, a2, a3, a4] : Fin 5 → ℝ) 4 = a4 := rfl
private lemma fin5_val_4 : (((4 : Fin 5)).val) = 4 := rfl
private lemma vec10_0 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : ℝ) : (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] : Fin 10 → ℝ) 0 = a0 := rfl
private lemma fin10_val_0 : (((0 : Fin 10)).val) = 0 := rfl
private lemma vec10_1 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : ℝ) : (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] : Fin 10 → ℝ) 1 = a1 := rfl
private lemma fin10_val_1 : (((1 : Fin 10)).val) = 1 := rfl
private lemma vec10_2 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : ℝ) : (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] : Fin 10 → ℝ) 2 = a2 := rfl
private lemma fin10_val_2 : (((2 : Fin 10)).val) = 2 := rfl
private lemma vec10_3 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : ℝ) : (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] : Fin 10 → ℝ) 3 = a3 := rfl
private lemma fin10_val_3 : (((3 : Fin 10)).val) = 3 := rfl
private lemma vec10_4 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : ℝ) : (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] : Fin 10 → ℝ) 4 = a4 := rfl
private lemma fin10_val_4 : (((4 : Fin 10)).val) = 4 := rfl
private lemma vec10_5 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : ℝ) : (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] : Fin 10 → ℝ) 5 = a5 := rfl
private lemma fin10_val_5 : (((5 : Fin 10)).val) = 5 := rfl
private lemma vec10_6 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : ℝ) : (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] : Fin 10 → ℝ) 6 = a6 := rfl
private lemma fin10_val_6 : (((6 : Fin 10)).val) = 6 := rfl
private lemma vec10_7 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : ℝ) : (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] : Fin 10 → ℝ) 7 = a7 := rfl
private lemma fin10_val_7 : (((7 : Fin 10)).val) = 7 := rfl
private lemma vec10_8 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : ℝ) : (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] : Fin 10 → ℝ) 8 = a8 := rfl
private lemma fin10_val_8 : (((8 : Fin 10)).val) = 8 := rfl
private lemma vec10_9 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : ℝ) : (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] : Fin 10 → ℝ) 9 = a9 := rfl
private lemma fin10_val_9 : (((9 : Fin 10)).val) = 9 := rfl

private lemma regime1DirE_0 (τ : ℝ) : regime1DirE τ 0 = -1 := rfl
private lemma regime1DirE_1 (τ : ℝ) : regime1DirE τ 1 = (1 / 2 : ℝ) - (3 / 2 : ℝ) * τ := rfl
private lemma regime1DirE_2 (τ : ℝ) : regime1DirE τ 2 = (1 / 2 : ℝ) + (3 / 2 : ℝ) * τ := rfl

private lemma poly3DDk_0 (off : ℕ) (cs : Array ℤ) (den : ℝ) (e : Space3) :
    poly3DDk 0 off cs den e = poly3DD1 off cs den e := rfl
private lemma poly3DDk_1 (off : ℕ) (cs : Array ℤ) (den : ℝ) (e : Space3) :
    poly3DDk 1 off cs den e = poly3DD2 off cs den e := rfl
private lemma poly3DDk_2 (off : ℕ) (cs : Array ℤ) (den : ℝ) (e : Space3) :
    poly3DDk 2 off cs den e = poly3DD3 off cs den e := rfl

private lemma poly3DDkk_0 (off : ℕ) (cs : Array ℤ) (den : ℝ) (e : Space3) :
    poly3DDkk 0 off cs den e = poly3DD11 off cs den e := rfl
private lemma poly3DDkk_1 (off : ℕ) (cs : Array ℤ) (den : ℝ) (e : Space3) :
    poly3DDkk 1 off cs den e = poly3DD22 off cs den e := rfl
private lemma poly3DDkk_2 (off : ℕ) (cs : Array ℤ) (den : ℝ) (e : Space3) :
    poly3DDkk 2 off cs den e = poly3DD33 off cs den e := rfl

private lemma ellCoord3_one (y : Space3) :
    ellCoord3 1 1 1 y = (y.1 ^ 2, y.2.1 ^ 2, y.2.2 ^ 2) := by
  unfold ellCoord3
  exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))

private lemma ellSlack3_one (y : Space3) :
    ellSlack3 1 1 1 y = 1 - normSq3 y := by
  unfold ellSlack3 ellCoord3 normSq3
  ring

private lemma ellCoord3_div (R₀ R₁ R₂ : ℝ) (y : Space3) :
    ellCoord3 R₀ R₁ R₂ y = (y.1 ^ 2 / R₀ ^ 2, y.2.1 ^ 2 / R₁ ^ 2, y.2.2 ^ 2 / R₂ ^ 2) := by
  unfold ellCoord3
  exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))

private lemma ite_pos3 {α : Type*} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := by simp only [h, ↓reduceIte]

private lemma ite_neg3 {α : Type*} {P : Prop} [Decidable P] (h : ¬ P) (a b : α) :
    (if P then a else b) = b := by simp only [h, ↓reduceIte]

private lemma abProfile3_eq_besselP3_of_lt_one {t : ℝ} (ht : t < 1) :
    abProfile3 t = besselP3 t ∧ abProfileDeriv3 t = besselPD1_3 t := by
  unfold abProfile3 abProfileDeriv3 besselP3 besselPD1_3
  rw [ite_pos3 ht, ite_pos3 ht]
  exact ⟨rfl, rfl⟩

private lemma ppw3dBartaPotential_lt_one (a₁ a₂ a₃ c₁ c₂ c₃ : ℝ) {y : Space3}
    (hlt : normSq3 y < 1) :
    ppw3dBartaPotential a₁ a₂ a₃ c₁ c₂ c₃ y =
      besselW0_3 (normSq3 y) +
        (-4 * besselPD1_3 (normSq3 y) *
          (besselP3 (normSq3 y) + normSq3 y * besselPD1_3 (normSq3 y))) *
          ((a₁ - 1) * y.1 ^ 2 + (a₂ - 1) * y.2.1 ^ 2 + (a₃ - 1) * y.2.2 ^ 2) +
        (besselP3 (normSq3 y)) ^ 2 * (c₁ * y.1 ^ 2 + c₂ * y.2.1 ^ 2 + c₃ * y.2.2 ^ 2) := by
  obtain ⟨hp_eq, hpd_eq⟩ := abProfile3_eq_besselP3_of_lt_one hlt
  unfold ppw3dBartaPotential besselW0_3
  dsimp only
  rw [ite_pos3 hlt, hp_eq, hpd_eq]
  ring

private lemma besselWeightPiece3_eval (R₁ R₂ R₃ : ℝ) (y : Space3) :
    (besselWeightPiece3 R₁ R₂ R₃).w y = besselBaseW3 y ∧
    (besselWeightPiece3 R₁ R₂ R₃).w11 y =
      (if normSq3 y < 1 then 2 * besselGp3 (normSq3 y) + 4 * y.1 ^ 2 * besselGpp3 (normSq3 y) else 0) ∧
    (besselWeightPiece3 R₁ R₂ R₃).w22 y =
      (if normSq3 y < 1 then 2 * besselGp3 (normSq3 y) + 4 * y.2.1 ^ 2 * besselGpp3 (normSq3 y) else 0) ∧
    (besselWeightPiece3 R₁ R₂ R₃).w33 y =
      (if normSq3 y < 1 then 2 * besselGp3 (normSq3 y) + 4 * y.2.2 ^ 2 * besselGpp3 (normSq3 y) else 0) :=
  ⟨rfl, rfl, rfl, rfl⟩

private lemma besselDriftPiece3_eval (k : Fin 3) (R₁ R₂ R₃ : ℝ) (y : Space3) :
    (besselDriftPiece3 k R₁ R₂ R₃).U y =
      (if normSq3 y < 1 then coord3 k y * (1 - normSq3 y) * (2 * besselK0_3 (normSq3 y)) else 0) ∧
    (besselDriftPiece3 k R₁ R₂ R₃).dU y =
      (if normSq3 y < 1 then
        2 * besselU0_3 (normSq3 y) + 4 * (coord3 k y) ^ 2 * besselU0D1_3 (normSq3 y) else 0) :=
  ⟨rfl, rfl⟩

private lemma barta_deficit_nonneg_of_pieces {R₁ R₂ R₃ a₁ a₂ a₃ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (c₁ c₂ c₃ : ℝ)
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hR₃ : 0 < R₃)
    (WP : WeightPiece3 R₁ R₂ R₃)
    (DP1 : DriftPiece3 0 R₁ R₂ R₃)
    (DP2 : DriftPiece3 1 R₁ R₂ R₃)
    (DP3 : DriftPiece3 2 R₁ R₂ R₃)
    (hw_nn : ∀ y, 0 ≤ WP.w y)
    (hU0 : ∀ y, WP.w y = 0 → DP1.U y = 0 ∧ DP2.U y = 0 ∧ DP3.U y = 0)
    (hpt_pos : ∀ y : Space3, 0 < WP.w y →
      0 ≤ ppw3dBartaPotential a₁ a₂ a₃ c₁ c₂ c₃ y -
        (Real.pi ^ 2 * WP.w y +
          (1 / 2 : ℝ) * (a₁ * WP.w11 y + a₂ * WP.w22 y + a₃ * WP.w33 y) +
          a₁ * (DP1.dU y + (DP1.U y) ^ 2 / WP.w y) +
          a₂ * (DP2.dU y + (DP2.U y) ^ 2 / WP.w y) +
          a₃ * (DP3.dU y + (DP3.U y) ^ 2 / WP.w y)))
    (hext : ∀ y : Space3, y ∉ bartaSurfaceSet3 R₁ R₂ R₃ → WP.w y = 0 →
      WP.w11 y = 0 ∧ WP.w22 y = 0 ∧ WP.w33 y = 0 ∧
      DP1.dU y = 0 ∧ DP2.dU y = 0 ∧ DP3.dU y = 0 ∧
      0 ≤ ppw3dBartaPotential a₁ a₂ a₃ c₁ c₂ c₃ y) :
    ∃ W : AnisotropicBartaWitness3 R₁ R₂ R₃,
      ∀ y : Space3, y ∉ bartaSurfaceSet3 R₁ R₂ R₃ →
        0 ≤ ppw3dBartaPotential a₁ a₂ a₃ c₁ c₂ c₃ y - ppw3dBartaOp a₁ a₂ a₃ W y := by
  let W := mkWitness3OfPieces ha₁ ha₂ ha₃ c₁ c₂ c₃ hR₁ hR₂ hR₃ WP DP1 DP2 DP3 hw_nn hU0 hpt_pos
  refine ⟨W, fun y hy => ?_⟩
  rcases eq_or_lt_of_le (hw_nn y) with hw0 | hw_pos
  · obtain ⟨hw11, hw22, hw33, hd1, hd2, hd3, hpot⟩ := hext y hy hw0.symm
    obtain ⟨hU1, hU2, hU3⟩ := hU0 y hw0.symm
    unfold ppw3dBartaOp
    change 0 ≤ ppw3dBartaPotential a₁ a₂ a₃ c₁ c₂ c₃ y -
      (Real.pi ^ 2 * WP.w y +
        (1 / 2 : ℝ) * (a₁ * WP.w11 y + a₂ * WP.w22 y + a₃ * WP.w33 y) +
        a₁ * (DP1.dU y + (DP1.U y) ^ 2 / WP.w y) +
        a₂ * (DP2.dU y + (DP2.U y) ^ 2 / WP.w y) +
        a₃ * (DP3.dU y + (DP3.U y) ^ 2 / WP.w y))
    rw [← hw0, hw11, hw22, hw33, hd1, hd2, hd3, hU1, hU2, hU3]
    simp only [div_zero, mul_zero, add_zero, sub_zero]
    exact hpot
  · exact hpt_pos y hw_pos

/-! ## 2. Exact Isotropic 3D Witness (`a₁ = a₂ = a₃ = 1`) -/

private lemma isotropic_barta_witness3 :
    ∃ (R₁ R₂ R₃ c₁ c₂ c₃ : ℝ) (W : AnisotropicBartaWitness3 R₁ R₂ R₃),
      c₁ + c₂ + c₃ = 0 ∧
      ∀ y : Space3, y ∉ bartaSurfaceSet3 R₁ R₂ R₃ →
        0 ≤ ppw3dBartaPotential 1 1 1 c₁ c₂ c₃ y - ppw3dBartaOp 1 1 1 W y := by
  have hw_nn : ∀ y, 0 ≤ (besselWeightPiece3 1 1 1).w y := besselBaseW3_nonneg
  have hU0 : ∀ y, (besselWeightPiece3 1 1 1).w y = 0 →
      (besselDriftPiece3 0 1 1 1).U y = 0 ∧
      (besselDriftPiece3 1 1 1 1).U y = 0 ∧
      (besselDriftPiece3 2 1 1 1).U y = 0 := by
    intro y hw0
    have hge : ¬ (normSq3 y < 1) := by
      intro hlt
      have hpos : 0 < (besselWeightPiece3 1 1 1).w y := by
        rw [(besselWeightPiece3_eval 1 1 1 y).1, besselBaseW3_eq_of_lt_one hlt]
        exact mul_pos (sq_pos_of_pos (by linarith)) (besselHw0_3_pos hlt)
      linarith
    rw [(besselDriftPiece3_eval 0 1 1 1 y).1, (besselDriftPiece3_eval 1 1 1 1 y).1,
        (besselDriftPiece3_eval 2 1 1 1 y).1]
    simp only [hge, ↓reduceIte, and_self]
  have hpt_pos : ∀ y : Space3, 0 < (besselWeightPiece3 1 1 1).w y →
      0 ≤ ppw3dBartaPotential 1 1 1 0 0 0 y -
        (Real.pi ^ 2 * (besselWeightPiece3 1 1 1).w y +
          (1 / 2 : ℝ) * (1 * (besselWeightPiece3 1 1 1).w11 y +
            1 * (besselWeightPiece3 1 1 1).w22 y +
            1 * (besselWeightPiece3 1 1 1).w33 y) +
          1 * ((besselDriftPiece3 0 1 1 1).dU y +
            ((besselDriftPiece3 0 1 1 1).U y) ^ 2 / (besselWeightPiece3 1 1 1).w y) +
          1 * ((besselDriftPiece3 1 1 1 1).dU y +
            ((besselDriftPiece3 1 1 1 1).U y) ^ 2 / (besselWeightPiece3 1 1 1).w y) +
          1 * ((besselDriftPiece3 2 1 1 1).dU y +
            ((besselDriftPiece3 2 1 1 1).U y) ^ 2 / (besselWeightPiece3 1 1 1).w y)) := by
    intro y hw_pos
    have hlt : normSq3 y < 1 := by
      by_contra hge
      have hw0 : (besselWeightPiece3 1 1 1).w y = 0 :=
        besselBaseW3_eq_zero_of_ge_one (not_lt.mp hge)
      linarith
    have hu_ne : 1 - normSq3 y ≠ 0 := ne_of_gt (by linarith)
    have hHw_ne : besselHw0_3 (normSq3 y) ≠ 0 := ne_of_gt (besselHw0_3_pos hlt)
    obtain ⟨hw0, hw11, hw22, hw33⟩ := besselWeightPiece3_eval 1 1 1 y
    rw [ppw3dBartaPotential_lt_one 1 1 1 0 0 0 hlt, hw0, besselBaseW3_eq_of_lt_one hlt,
      hw11, hw22, hw33,
      (besselDriftPiece3_eval 0 1 1 1 y).1, (besselDriftPiece3_eval 0 1 1 1 y).2,
      (besselDriftPiece3_eval 1 1 1 1 y).1, (besselDriftPiece3_eval 1 1 1 1 y).2,
      (besselDriftPiece3_eval 2 1 1 1 y).1, (besselDriftPiece3_eval 2 1 1 1 y).2]
    simp only [hlt, ↓reduceIte]
    have hc0 : coord3 0 y = y.1 := rfl
    have hc1 : coord3 1 y = y.2.1 := rfl
    have hc2 : coord3 2 y = y.2.2 := rfl
    rw [hc0, hc1, hc2, besselW0_3_eq_isotropic_barta hlt]
    have ht_sum : y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2 = normSq3 y := rfl
    have hzero :
        Real.pi ^ 2 * ((1 - normSq3 y) ^ 2 * besselHw0_3 (normSq3 y)) +
          (3 * besselGp3 (normSq3 y) + 2 * normSq3 y * besselGpp3 (normSq3 y)) +
          (6 * besselU0_3 (normSq3 y) + 4 * normSq3 y * besselU0D1_3 (normSq3 y)) +
          4 * normSq3 y * (besselK0_3 (normSq3 y)) ^ 2 / besselHw0_3 (normSq3 y) +
          (-4 * besselPD1_3 (normSq3 y) *
            (besselP3 (normSq3 y) + normSq3 y * besselPD1_3 (normSq3 y))) *
            ((1 - 1) * y.1 ^ 2 + (1 - 1) * y.2.1 ^ 2 + (1 - 1) * y.2.2 ^ 2) +
          (besselP3 (normSq3 y)) ^ 2 * (0 * y.1 ^ 2 + 0 * y.2.1 ^ 2 + 0 * y.2.2 ^ 2) -
          (Real.pi ^ 2 * ((1 - normSq3 y) ^ 2 * besselHw0_3 (normSq3 y)) +
            (1 / 2 : ℝ) * (1 * (2 * besselGp3 (normSq3 y) + 4 * y.1 ^ 2 * besselGpp3 (normSq3 y)) +
              1 * (2 * besselGp3 (normSq3 y) + 4 * y.2.1 ^ 2 * besselGpp3 (normSq3 y)) +
              1 * (2 * besselGp3 (normSq3 y) + 4 * y.2.2 ^ 2 * besselGpp3 (normSq3 y))) +
            1 * (2 * besselU0_3 (normSq3 y) + 4 * y.1 ^ 2 * besselU0D1_3 (normSq3 y) +
              (y.1 * (1 - normSq3 y) * (2 * besselK0_3 (normSq3 y))) ^ 2 /
                ((1 - normSq3 y) ^ 2 * besselHw0_3 (normSq3 y))) +
            1 * (2 * besselU0_3 (normSq3 y) + 4 * y.2.1 ^ 2 * besselU0D1_3 (normSq3 y) +
              (y.2.1 * (1 - normSq3 y) * (2 * besselK0_3 (normSq3 y))) ^ 2 /
                ((1 - normSq3 y) ^ 2 * besselHw0_3 (normSq3 y))) +
            1 * (2 * besselU0_3 (normSq3 y) + 4 * y.2.2 ^ 2 * besselU0D1_3 (normSq3 y) +
              (y.2.2 * (1 - normSq3 y) * (2 * besselK0_3 (normSq3 y))) ^ 2 /
                ((1 - normSq3 y) ^ 2 * besselHw0_3 (normSq3 y)))) = 0 := by
      field_simp [hu_ne, hHw_ne]
      rw [← ht_sum]
      ring
    linarith
  obtain ⟨W, hW⟩ := barta_deficit_nonneg_of_pieces zero_lt_one zero_lt_one zero_lt_one 0 0 0
    zero_lt_one zero_lt_one zero_lt_one (besselWeightPiece3 1 1 1)
    (besselDriftPiece3 0 1 1 1) (besselDriftPiece3 1 1 1 1) (besselDriftPiece3 2 1 1 1)
    hw_nn hU0 hpt_pos
    (fun y _ hw0 => by
      have hge : 1 ≤ normSq3 y := by
        by_contra hlt; push Not at hlt
        have hpos : 0 < (besselWeightPiece3 1 1 1).w y := by
          rw [(besselWeightPiece3_eval 1 1 1 y).1, besselBaseW3_eq_of_lt_one hlt]
          exact mul_pos (sq_pos_of_pos (by linarith)) (besselHw0_3_pos hlt)
        linarith
      have hnot : ¬ (normSq3 y < 1) := not_lt.mpr hge
      refine ⟨by rw [(besselWeightPiece3_eval 1 1 1 y).2.1, ite_neg3 hnot],
              by rw [(besselWeightPiece3_eval 1 1 1 y).2.2.1, ite_neg3 hnot],
              by rw [(besselWeightPiece3_eval 1 1 1 y).2.2.2, ite_neg3 hnot],
              by rw [(besselDriftPiece3_eval 0 1 1 1 y).2, ite_neg3 hnot],
              by rw [(besselDriftPiece3_eval 1 1 1 1 y).2, ite_neg3 hnot],
              by rw [(besselDriftPiece3_eval 2 1 1 1 y).2, ite_neg3 hnot], ?_⟩
      unfold ppw3dBartaPotential
      dsimp only
      rw [ite_neg3 hnot]
      have ht_pos : 0 < normSq3 y := lt_of_lt_of_le zero_lt_one hge
      have hinv : 1 / normSq3 y ≤ 1 := div_le_one_of_le₀ hge ht_pos.le
      have hΔ := ppwDelta3_gt_1032
      nlinarith)
  exact ⟨1, 1, 1, 0, 0, 0, W, by ring, hW⟩

/-! ## 3. Regime I Corner Pieces and Witness (`0 < h ≤ 1 / 8`, `τ ∈ [0, 1]`) -/

private def sumCoord3 (e : Space3) : ℝ := e.1 + e.2.1 + e.2.2

private lemma contDiff_sumCoord3 : ContDiff ℝ (⊤ : ℕ∞) sumCoord3 :=
  (contDiff_fst.add (contDiff_fst.comp contDiff_snd)).add (contDiff_snd.comp contDiff_snd)

private lemma hasFDerivAt_sumCoord3 (e : Space3) :
    HasFDerivAt sumCoord3 ((1 : ℝ) • linProj3_1 + (1 : ℝ) • linProj3_2 + (1 : ℝ) • linProj3_3) e := by
  unfold sumCoord3
  exact (((linProj3_1.hasFDerivAt (x := e)).add (linProj3_2.hasFDerivAt (x := e))).add
    (linProj3_3.hasFDerivAt (x := e))).congr_fderiv
    (ContinuousLinearMap.ext (fun v => by simp [linProj3_1, linProj3_2, linProj3_3]))

private def ballPoly1MulWeightSqPiece3 (cs : Array ℤ) (denom : ℝ)
    (M M1 M2 M3 M11 M22 M33 : Space3 → ℝ)
    (hM : ContDiff ℝ 1 M)
    (hM1 : Continuous M1) (hM2 : Continuous M2) (hM3 : Continuous M3)
    (hM11 : Continuous M11) (hM22 : Continuous M22) (hM33 : Continuous M33)
    (hfdM : ∀ e : Space3,
      HasFDerivAt M ((M1 e) • linProj3_1 + (M2 e) • linProj3_2 + (M3 e) • linProj3_3) e)
    (hdM1 : ∀ e : Space3, HasDerivAt (fun s => M (s, e.2.1, e.2.2)) (M1 e) e.1)
    (hdM11 : ∀ e : Space3, HasDerivAt (fun s => M1 (s, e.2.1, e.2.2)) (M11 e) e.1)
    (hdM2 : ∀ e : Space3, HasDerivAt (fun s => M (e.1, s, e.2.2)) (M2 e) e.2.1)
    (hdM22 : ∀ e : Space3, HasDerivAt (fun s => M2 (e.1, s, e.2.2)) (M22 e) e.2.1)
    (hdM3 : ∀ e : Space3, HasDerivAt (fun s => M (e.1, e.2.1, s)) (M3 e) e.2.2)
    (hdM33 : ∀ e : Space3, HasDerivAt (fun s => M3 (e.1, e.2.1, s)) (M33 e) e.2.2) :
    WeightPiece3 1 1 1 :=
  let P0 := fun e : Space3 => poly1DP3 cs denom (sumCoord3 e)
  let P1 := fun e : Space3 => poly1DD1_3 cs denom (sumCoord3 e)
  let P2 := fun e : Space3 => poly1DD2_3 cs denom (sumCoord3 e)
  let Φ := fun e : Space3 => P0 e * M e
  let Φ1 := fun e : Space3 => P1 e * M e + P0 e * M1 e
  let Φ2 := fun e : Space3 => P1 e * M e + P0 e * M2 e
  let Φ3 := fun e : Space3 => P1 e * M e + P0 e * M3 e
  let Φ11 := fun e : Space3 => P2 e * M e + 2 * P1 e * M1 e + P0 e * M11 e
  let Φ22 := fun e : Space3 => P2 e * M e + 2 * P1 e * M2 e + P0 e * M22 e
  let Φ33 := fun e : Space3 => P2 e * M e + 2 * P1 e * M3 e + P0 e * M33 e
  have hP0_cd : ContDiff ℝ 1 P0 :=
    ((contDiff_poly1DP3 cs denom).comp contDiff_sumCoord3).of_le (by simp)
  have hP1_c : Continuous P1 :=
    ((contDiff_poly1DD1_3 cs denom).comp contDiff_sumCoord3).continuous
  have hP2_c : Continuous P2 :=
    ((contDiff_poly1DD2_3 cs denom).comp contDiff_sumCoord3).continuous
  truncEllWeightSqPiece3 1 1 1 1 1 1 zero_lt_one zero_lt_one zero_lt_one
    (Or.inl ⟨rfl, rfl, rfl⟩) Φ Φ1 Φ2 Φ3 Φ11 Φ22 Φ33
    (hP0_cd.mul hM)
    ((hP1_c.mul hM.continuous).add (hP0_cd.continuous.mul hM1))
    ((hP1_c.mul hM.continuous).add (hP0_cd.continuous.mul hM2))
    ((hP1_c.mul hM.continuous).add (hP0_cd.continuous.mul hM3))
    (((hP2_c.mul hM.continuous).add ((continuous_const.mul hP1_c).mul hM1)).add (hP0_cd.continuous.mul hM11))
    (((hP2_c.mul hM.continuous).add ((continuous_const.mul hP1_c).mul hM2)).add (hP0_cd.continuous.mul hM22))
    (((hP2_c.mul hM.continuous).add ((continuous_const.mul hP1_c).mul hM3)).add (hP0_cd.continuous.mul hM33))
    (fun e => by
      have hp := HasDerivAt.comp_hasFDerivAt e (hasDerivAt_poly1DP3 cs denom (sumCoord3 e))
        (hasFDerivAt_sumCoord3 e)
      exact (hp.mul (hfdM e)).congr_fderiv
        (ContinuousLinearMap.ext (fun v => by
          dsimp [Φ, Φ1, Φ2, Φ3, P0, P1]
          simp [linProj3_1, linProj3_2, linProj3_3, smul_eq_mul]
          ring)))
    (fun e => by
      have hs : HasDerivAt (fun s => sumCoord3 (s, e.2.1, e.2.2)) 1 e.1 := by
        unfold sumCoord3
        simpa using ((hasDerivAt_id' e.1).add_const e.2.1).add_const e.2.2
      have hp := (HasDerivAt.comp e.1 (hasDerivAt_poly1DP3 cs denom _) hs).congr_deriv (by ring)
      exact hp.mul (hdM1 e))
    (fun e => by
      rcases e with ⟨e1, e2, e3⟩
      have hs : HasDerivAt (fun s => sumCoord3 (s, e2, e3)) 1 e1 := by
        unfold sumCoord3
        simpa using ((hasDerivAt_id' e1).add_const e2).add_const e3
      have hp0 := (HasDerivAt.comp e1 (hasDerivAt_poly1DP3 cs denom _) hs).congr_deriv (by ring)
      have hp1 := (HasDerivAt.comp e1 (hasDerivAt_poly1DD1_3 cs denom _) hs).congr_deriv (by ring)
      exact ((hp1.mul (hdM1 (e1, e2, e3))).add (hp0.mul (hdM11 (e1, e2, e3)))).congr_deriv
        (by dsimp only [Φ11, P0, P1, P2, Function.comp_apply]; ring))
    (fun e => by
      have hs : HasDerivAt (fun s => sumCoord3 (e.1, s, e.2.2)) 1 e.2.1 := by
        unfold sumCoord3
        simpa using ((hasDerivAt_id' e.2.1).const_add e.1).add_const e.2.2
      have hp := (HasDerivAt.comp e.2.1 (hasDerivAt_poly1DP3 cs denom _) hs).congr_deriv (by ring)
      exact hp.mul (hdM2 e))
    (fun e => by
      rcases e with ⟨e1, e2, e3⟩
      have hs : HasDerivAt (fun s => sumCoord3 (e1, s, e3)) 1 e2 := by
        unfold sumCoord3
        simpa using ((hasDerivAt_id' e2).const_add e1).add_const e3
      have hp0 := (HasDerivAt.comp e2 (hasDerivAt_poly1DP3 cs denom _) hs).congr_deriv (by ring)
      have hp1 := (HasDerivAt.comp e2 (hasDerivAt_poly1DD1_3 cs denom _) hs).congr_deriv (by ring)
      exact ((hp1.mul (hdM2 (e1, e2, e3))).add (hp0.mul (hdM22 (e1, e2, e3)))).congr_deriv
        (by dsimp only [Φ22, P0, P1, P2, Function.comp_apply]; ring))
    (fun e => by
      have hs : HasDerivAt (fun s => sumCoord3 (e.1, e.2.1, s)) 1 e.2.2 := by
        unfold sumCoord3
        simpa using (hasDerivAt_id' e.2.2).const_add (e.1 + e.2.1)
      have hp := (HasDerivAt.comp e.2.2 (hasDerivAt_poly1DP3 cs denom _) hs).congr_deriv (by ring)
      exact hp.mul (hdM3 e))
    (fun e => by
      rcases e with ⟨e1, e2, e3⟩
      have hs : HasDerivAt (fun s => sumCoord3 (e1, e2, s)) 1 e3 := by
        unfold sumCoord3
        simpa using (hasDerivAt_id' e3).const_add (e1 + e2)
      have hp0 := (HasDerivAt.comp e3 (hasDerivAt_poly1DP3 cs denom _) hs).congr_deriv (by ring)
      have hp1 := (HasDerivAt.comp e3 (hasDerivAt_poly1DD1_3 cs denom _) hs).congr_deriv (by ring)
      exact ((hp1.mul (hdM3 (e1, e2, e3))).add (hp0.mul (hdM33 (e1, e2, e3)))).congr_deriv
        (by dsimp only [Φ33, P0, P1, P2, Function.comp_apply]; ring))

private def ballPoly1MulDrift1Piece3 (k : Fin 3) (cs : Array ℤ) (denom : ℝ)
    (J Jk : Space3 → ℝ) (hJ : Continuous J) (hJk : Continuous Jk)
    (hdJk : ∀ e : Space3,
      match k.val with
      | 0 => HasDerivAt (fun s => J (s, e.2.1, e.2.2)) (Jk e) e.1
      | 1 => HasDerivAt (fun s => J (e.1, s, e.2.2)) (Jk e) e.2.1
      | _ => HasDerivAt (fun s => J (e.1, e.2.1, s)) (Jk e) e.2.2) :
    DriftPiece3 k 1 1 1 :=
  let P0 := fun e : Space3 => poly1DP3 cs denom (sumCoord3 e)
  let P1 := fun e : Space3 => poly1DD1_3 cs denom (sumCoord3 e)
  let Ψ := fun e : Space3 => P0 e * J e
  let Ψk := fun e : Space3 => P1 e * J e + P0 e * Jk e
  have hP0_c : Continuous P0 := ((contDiff_poly1DP3 cs denom).comp contDiff_sumCoord3).continuous
  have hP1_c : Continuous P1 := ((contDiff_poly1DD1_3 cs denom).comp contDiff_sumCoord3).continuous
  truncEllDrift1Piece3 k 1 1 1 1 1 1 zero_lt_one zero_lt_one zero_lt_one
    (Or.inl ⟨rfl, rfl, rfl⟩) Ψ Ψk (hP0_c.mul hJ) ((hP1_c.mul hJ).add (hP0_c.mul hJk))
    (fun e => by
      have hdJ := hdJk e
      fin_cases k
      · dsimp only at hdJ ⊢
        have hs : HasDerivAt (fun s => sumCoord3 (s, e.2.1, e.2.2)) 1 e.1 := by
          unfold sumCoord3; simpa using ((hasDerivAt_id' e.1).add_const e.2.1).add_const e.2.2
        have hp := (HasDerivAt.comp e.1 (hasDerivAt_poly1DP3 cs denom _) hs).congr_deriv (by ring)
        exact hp.mul hdJ
      · dsimp only at hdJ ⊢
        have hs : HasDerivAt (fun s => sumCoord3 (e.1, s, e.2.2)) 1 e.2.1 := by
          unfold sumCoord3; simpa using ((hasDerivAt_id' e.2.1).const_add e.1).add_const e.2.2
        have hp := (HasDerivAt.comp e.2.1 (hasDerivAt_poly1DP3 cs denom _) hs).congr_deriv (by ring)
        exact hp.mul hdJ
      · dsimp only at hdJ ⊢
        have hs : HasDerivAt (fun s => sumCoord3 (e.1, e.2.1, s)) 1 e.2.2 := by
          unfold sumCoord3; simpa using (hasDerivAt_id' e.2.2).const_add (e.1 + e.2.1)
        have hp := (HasDerivAt.comp e.2.2 (hasDerivAt_poly1DP3 cs denom _) hs).congr_deriv (by ring)
        exact hp.mul hdJ)

private def affForm3 (a0 a1 a2 a3 : ℝ) (e : Space3) : ℝ :=
  a0 + a1 * e.1 + a2 * e.2.1 + a3 * e.2.2

private lemma contDiff_affForm3 (a0 a1 a2 a3 : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (affForm3 a0 a1 a2 a3) :=
  (((contDiff_const.add (contDiff_const.mul contDiff_fst)).add
    (contDiff_const.mul (contDiff_fst.comp contDiff_snd))).add
    (contDiff_const.mul (contDiff_snd.comp contDiff_snd)))

private lemma hasFDerivAt_affForm3 (a0 a1 a2 a3 : ℝ) (e : Space3) :
    HasFDerivAt (affForm3 a0 a1 a2 a3)
      (a1 • linProj3_1 + a2 • linProj3_2 + a3 • linProj3_3) e := by
  unfold affForm3
  have h0 : HasFDerivAt (fun _ : Space3 => a0) (0 : Space3 →L[ℝ] ℝ) e :=
    hasFDerivAt_const (𝕜 := ℝ) a0 e
  have h1 := (linProj3_1.hasFDerivAt (x := e)).const_mul a1
  have h2 := (linProj3_2.hasFDerivAt (x := e)).const_mul a2
  have h3 := (linProj3_3.hasFDerivAt (x := e)).const_mul a3
  exact (((h0.add h1).add h2).add h3).congr_fderiv
    (ContinuousLinearMap.ext (fun v => by simp [linProj3_1, linProj3_2, linProj3_3, smul_eq_mul]))

private def ballPoly1BilinWeightSqPiece3 (cs : Array ℤ) (denom : ℝ)
    (l0 l1 l2 l3 r0 r1 r2 r3 : ℝ) : WeightPiece3 1 1 1 :=
  let L := affForm3 l0 l1 l2 l3
  let R := affForm3 r0 r1 r2 r3
  let M := fun e : Space3 => L e * R e
  let M1 := fun e : Space3 => l1 * R e + L e * r1
  let M2 := fun e : Space3 => l2 * R e + L e * r2
  let M3 := fun e : Space3 => l3 * R e + L e * r3
  let M11 := fun _ : Space3 => 2 * l1 * r1
  let M22 := fun _ : Space3 => 2 * l2 * r2
  let M33 := fun _ : Space3 => 2 * l3 * r3
  have hL : ContDiff ℝ 1 L := (contDiff_affForm3 l0 l1 l2 l3).of_le (by simp)
  have hR : ContDiff ℝ 1 R := (contDiff_affForm3 r0 r1 r2 r3).of_le (by simp)
  ballPoly1MulWeightSqPiece3 cs denom M M1 M2 M3 M11 M22 M33
    (hL.mul hR)
    ((continuous_const.mul hR.continuous).add (hL.continuous.mul continuous_const))
    ((continuous_const.mul hR.continuous).add (hL.continuous.mul continuous_const))
    ((continuous_const.mul hR.continuous).add (hL.continuous.mul continuous_const))
    continuous_const continuous_const continuous_const
    (fun e =>
      ((hasFDerivAt_affForm3 l0 l1 l2 l3 e).mul (hasFDerivAt_affForm3 r0 r1 r2 r3 e)).congr_fderiv
        (ContinuousLinearMap.ext (fun v => by
          dsimp [M1, M2, M3, L, R]
          simp [linProj3_1, linProj3_2, linProj3_3, smul_eq_mul]
          ring)))
    (fun e => by
      dsimp [M, M1, L, R, affForm3]
      have hLd : HasDerivAt (fun s => l0 + l1 * s + l2 * e.2.1 + l3 * e.2.2) l1 e.1 := by
        simpa using ((((hasDerivAt_id' e.1).const_mul l1).const_add l0).add_const (l2 * e.2.1)).add_const (l3 * e.2.2)
      have hRd : HasDerivAt (fun s => r0 + r1 * s + r2 * e.2.1 + r3 * e.2.2) r1 e.1 := by
        simpa using ((((hasDerivAt_id' e.1).const_mul r1).const_add r0).add_const (r2 * e.2.1)).add_const (r3 * e.2.2)
      exact (hLd.mul hRd).congr_deriv (by ring))
    (fun e => by
      dsimp [M1, M11, L, R, affForm3]
      have hLd : HasDerivAt (fun s => l0 + l1 * s + l2 * e.2.1 + l3 * e.2.2) l1 e.1 := by
        simpa using ((((hasDerivAt_id' e.1).const_mul l1).const_add l0).add_const (l2 * e.2.1)).add_const (l3 * e.2.2)
      have hRd : HasDerivAt (fun s => r0 + r1 * s + r2 * e.2.1 + r3 * e.2.2) r1 e.1 := by
        simpa using ((((hasDerivAt_id' e.1).const_mul r1).const_add r0).add_const (r2 * e.2.1)).add_const (r3 * e.2.2)
      exact ((hRd.const_mul l1).add (hLd.mul_const r1)).congr_deriv (by ring))
    (fun e => by
      dsimp [M, M2, L, R, affForm3]
      have hLd : HasDerivAt (fun s => l0 + l1 * e.1 + l2 * s + l3 * e.2.2) l2 e.2.1 := by
        simpa using (((hasDerivAt_id' e.2.1).const_mul l2).const_add (l0 + l1 * e.1)).add_const (l3 * e.2.2)
      have hRd : HasDerivAt (fun s => r0 + r1 * e.1 + r2 * s + r3 * e.2.2) r2 e.2.1 := by
        simpa using (((hasDerivAt_id' e.2.1).const_mul r2).const_add (r0 + r1 * e.1)).add_const (r3 * e.2.2)
      exact (hLd.mul hRd).congr_deriv (by ring))
    (fun e => by
      dsimp [M2, M22, L, R, affForm3]
      have hLd : HasDerivAt (fun s => l0 + l1 * e.1 + l2 * s + l3 * e.2.2) l2 e.2.1 := by
        simpa using (((hasDerivAt_id' e.2.1).const_mul l2).const_add (l0 + l1 * e.1)).add_const (l3 * e.2.2)
      have hRd : HasDerivAt (fun s => r0 + r1 * e.1 + r2 * s + r3 * e.2.2) r2 e.2.1 := by
        simpa using (((hasDerivAt_id' e.2.1).const_mul r2).const_add (r0 + r1 * e.1)).add_const (r3 * e.2.2)
      exact ((hRd.const_mul l2).add (hLd.mul_const r2)).congr_deriv (by ring))
    (fun e => by
      dsimp [M, M3, L, R, affForm3]
      have hLd : HasDerivAt (fun s => l0 + l1 * e.1 + l2 * e.2.1 + l3 * s) l3 e.2.2 := by
        simpa using ((hasDerivAt_id' e.2.2).const_mul l3).const_add (l0 + l1 * e.1 + l2 * e.2.1)
      have hRd : HasDerivAt (fun s => r0 + r1 * e.1 + r2 * e.2.1 + r3 * s) r3 e.2.2 := by
        simpa using ((hasDerivAt_id' e.2.2).const_mul r3).const_add (r0 + r1 * e.1 + r2 * e.2.1)
      exact (hLd.mul hRd).congr_deriv (by ring))
    (fun e => by
      dsimp [M3, M33, L, R, affForm3]
      have hLd : HasDerivAt (fun s => l0 + l1 * e.1 + l2 * e.2.1 + l3 * s) l3 e.2.2 := by
        simpa using ((hasDerivAt_id' e.2.2).const_mul l3).const_add (l0 + l1 * e.1 + l2 * e.2.1)
      have hRd : HasDerivAt (fun s => r0 + r1 * e.1 + r2 * e.2.1 + r3 * s) r3 e.2.2 := by
        simpa using ((hasDerivAt_id' e.2.2).const_mul r3).const_add (r0 + r1 * e.1 + r2 * e.2.1)
      exact ((hRd.const_mul l3).add (hLd.mul_const r3)).congr_deriv (by ring))

private def ballPoly1BilinDrift1Piece3 (k : Fin 3) (cs : Array ℤ) (denom : ℝ)
    (l0 l1 l2 l3 r0 r1 r2 r3 : ℝ) : DriftPiece3 k 1 1 1 :=
  let L := affForm3 l0 l1 l2 l3
  let R := affForm3 r0 r1 r2 r3
  let lk := match k.val with | 0 => l1 | 1 => l2 | _ => l3
  let rk := match k.val with | 0 => r1 | 1 => r2 | _ => r3
  let J := fun e : Space3 => L e * R e
  let Jk := fun e : Space3 => lk * R e + L e * rk
  have hLc : Continuous L := (contDiff_affForm3 l0 l1 l2 l3).continuous
  have hRc : Continuous R := (contDiff_affForm3 r0 r1 r2 r3).continuous
  ballPoly1MulDrift1Piece3 k cs denom J Jk (hLc.mul hRc)
    ((continuous_const.mul hRc).add (hLc.mul continuous_const))
    (fun e => by
      fin_cases k
      · change HasDerivAt (fun s => affForm3 l0 l1 l2 l3 (s, e.2.1, e.2.2) *
            affForm3 r0 r1 r2 r3 (s, e.2.1, e.2.2))
          (l1 * affForm3 r0 r1 r2 r3 e + affForm3 l0 l1 l2 l3 e * r1) e.1
        unfold affForm3
        have hLd : HasDerivAt (fun s => l0 + l1 * s + l2 * e.2.1 + l3 * e.2.2) l1 e.1 := by
          simpa using ((((hasDerivAt_id' e.1).const_mul l1).const_add l0).add_const (l2 * e.2.1)).add_const (l3 * e.2.2)
        have hRd : HasDerivAt (fun s => r0 + r1 * s + r2 * e.2.1 + r3 * e.2.2) r1 e.1 := by
          simpa using ((((hasDerivAt_id' e.1).const_mul r1).const_add r0).add_const (r2 * e.2.1)).add_const (r3 * e.2.2)
        exact (hLd.mul hRd).congr_deriv (by ring)
      · change HasDerivAt (fun s => affForm3 l0 l1 l2 l3 (e.1, s, e.2.2) *
            affForm3 r0 r1 r2 r3 (e.1, s, e.2.2))
          (l2 * affForm3 r0 r1 r2 r3 e + affForm3 l0 l1 l2 l3 e * r2) e.2.1
        unfold affForm3
        have hLd : HasDerivAt (fun s => l0 + l1 * e.1 + l2 * s + l3 * e.2.2) l2 e.2.1 := by
          simpa using (((hasDerivAt_id' e.2.1).const_mul l2).const_add (l0 + l1 * e.1)).add_const (l3 * e.2.2)
        have hRd : HasDerivAt (fun s => r0 + r1 * e.1 + r2 * s + r3 * e.2.2) r2 e.2.1 := by
          simpa using (((hasDerivAt_id' e.2.1).const_mul r2).const_add (r0 + r1 * e.1)).add_const (r3 * e.2.2)
        exact (hLd.mul hRd).congr_deriv (by ring)
      · change HasDerivAt (fun s => affForm3 l0 l1 l2 l3 (e.1, e.2.1, s) *
            affForm3 r0 r1 r2 r3 (e.1, e.2.1, s))
          (l3 * affForm3 r0 r1 r2 r3 e + affForm3 l0 l1 l2 l3 e * r3) e.2.2
        unfold affForm3
        have hLd : HasDerivAt (fun s => l0 + l1 * e.1 + l2 * e.2.1 + l3 * s) l3 e.2.2 := by
          simpa using ((hasDerivAt_id' e.2.2).const_mul l3).const_add (l0 + l1 * e.1 + l2 * e.2.1)
        have hRd : HasDerivAt (fun s => r0 + r1 * e.1 + r2 * e.2.1 + r3 * s) r3 e.2.2 := by
          simpa using ((hasDerivAt_id' e.2.2).const_mul r3).const_add (r0 + r1 * e.1 + r2 * e.2.1)
        exact (hLd.mul hRd).congr_deriv (by ring))

private lemma hasDerivAt_regime1A3 (R1 : Regime1Data3D) (t : ℝ) :
    HasDerivAt (regime1A3 R1) (regime1AD1_3 R1 t) t := by
  let den := (R1.denom : ℝ)
  have hu : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
    simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
  have hp := hasDerivAt_poly1DP3 R1.cPAs den t
  have hPA : HasDerivAt (regime1PA3 R1) (regime1PAD1_3 R1 t) t := by
    unfold regime1PA3 regime1PAD1_3
    have h1 := (hu.mul hp).const_add (-(1 / 2 : ℝ) - ((R1.delta1 : ℝ) / den) / 6)
    change HasDerivAt (fun s => -(1 / 2 : ℝ) - ((R1.delta1 : ℝ) / den) / 6 +
      (1 - s) * poly1DP3 R1.cPAs den s) _ t at h1
    exact h1.congr_deriv (by ring)
  unfold regime1A3 regime1AD1_3
  exact (hu.mul hPA).congr_deriv (by ring)

private def regime1DP1Piece3 (R1 : Regime1Data3D) (P : ClampedBesselPack3 R1)
    (τ : ℝ) (k : Fin 3) : DriftPiece3 k 1 1 1 :=
  let e := regime1DirE τ
  let ek := e k
  let He_y := fun y : Space3 => e 0 * y.1 ^ 2 + e 1 * y.2.1 ^ 2 + e 2 * y.2.2 ^ 2
  have hHe_c : Continuous He_y :=
    (((continuous_const.mul (continuous_fst.pow 2)).add
      (continuous_const.mul ((continuous_fst.comp continuous_snd).pow 2)))).add
      (continuous_const.mul ((continuous_snd.comp continuous_snd).pow 2))
  have ht_c : Continuous normSq3 := contDiff_normSq3.continuous
  have hPA_c : Continuous (fun y : Space3 => regime1PA3 R1 (normSq3 y)) :=
    ((contDiff_const.add ((contDiff_const.sub contDiff_id).mul
      (contDiff_poly1DP3 R1.cPAs (R1.denom : ℝ)))).continuous).comp ht_c
  have hA_c : Continuous (fun y : Space3 => regime1A3 R1 (normSq3 y)) :=
    (continuous_const.sub ht_c).mul hPA_c
  have hAD1_c : Continuous (fun y : Space3 => regime1AD1_3 R1 (normSq3 y)) :=
    (hPA_c.neg).add ((continuous_const.sub ht_c).mul
      (((contDiff_poly1DP3 R1.cPAs (R1.denom : ℝ)).neg.add
        ((contDiff_const.sub contDiff_id).mul
          (contDiff_poly1DD1_3 R1.cPAs (R1.denom : ℝ)))).continuous.comp ht_c))
  have hcoord_c : Continuous (coord3 k) := by
    fin_cases k
    · exact continuous_fst
    · exact continuous_fst.comp continuous_snd
    · exact continuous_snd.comp continuous_snd
  mkBallDriftPiece3 k 1 1 1
    (K := fun y =>
      (regime1PA3 R1 (normSq3 y) - regime1KB3 R1 (normSq3 y)) * He_y y +
        normSq3 y * regime1KB3 R1 (normSq3 y) * ek)
    (K_c := fun y =>
      (regime1PA3 R1 (normSq3 y) - P.KB_c (normSq3 y)) * He_y y +
        normSq3 y * P.KB_c (normSq3 y) * ek)
    (dG := fun y =>
      let t := normSq3 y
      (regime1A3 R1 t - regime1B3 R1 t) * He_y y + t * regime1B3 R1 t * ek +
        2 * (coord3 k y) ^ 2 *
          ((regime1AD1_3 R1 t - deriv (regime1B3 R1) t) * He_y y +
            (regime1A3 R1 t + t * deriv (regime1B3 R1) t) * ek))
    (dG_c := fun y =>
      let t := normSq3 y
      let Bc := (1 - t) * P.KB_c t
      (regime1A3 R1 t - Bc) * He_y y + t * Bc * ek +
        2 * (coord3 k y) ^ 2 *
          ((regime1AD1_3 R1 t - P.Bd_c t) * He_y y +
            (regime1A3 R1 t + t * P.Bd_c t) * ek))
    ((((hPA_c.sub (P.cont_KB.comp ht_c)).mul hHe_c)).add
      (((ht_c.mul (P.cont_KB.comp ht_c)).mul continuous_const)))
    ((((hA_c.sub ((continuous_const.sub ht_c).mul (P.cont_KB.comp ht_c))).mul hHe_c).add
      ((ht_c.mul ((continuous_const.sub ht_c).mul (P.cont_KB.comp ht_c))).mul continuous_const)).add
      (((continuous_const.mul (hcoord_c.pow 2))).mul
        (((hAD1_c.sub (P.cont_Bd.comp ht_c)).mul hHe_c).add
          ((hA_c.add (ht_c.mul (P.cont_Bd.comp ht_c))).mul continuous_const))))
    (fun y hlt => by
      have he := P.eq_on (normSq3 y) ⟨normSq3_nonneg y, hlt⟩
      rw [he.2.2.2.2.2.2.2.1])
    (fun y hlt => by
      have he := P.eq_on (normSq3 y) ⟨normSq3_nonneg y, hlt⟩
      have hu : 1 - normSq3 y ≠ 0 := ne_of_gt (by linarith)
      have hB : (1 - normSq3 y) * P.KB_c (normSq3 y) = regime1B3 R1 (normSq3 y) := by
        rw [he.2.2.2.2.2.2.2.1]; unfold regime1KB3; field_simp [hu]
      dsimp only
      rw [hB, he.2.2.2.2.2.2.2.2])
    (fun y hlt => by
      rcases y with ⟨y1, y2, y3⟩
      have hA_d := hasDerivAt_regime1A3 R1 (normSq3 (y1, y2, y3))
      have hB_d := P.hasDerivAt_B (normSq3 (y1, y2, y3)) hlt
      fin_cases k
      · have hek : ek = e 0 := rfl
        have hco : coord3 ((fun i => i) ⟨0, by decide⟩) (y1, y2, y3) = y1 := rfl
        dsimp only
        rw [hek, hco]
        have hct : Continuous (fun s : ℝ => normSq3 (s, y2, y3)) :=
          ht_c.comp (continuous_id.prodMk continuous_const)
        have hev : (fun s => s * (1 - normSq3 (s, y2, y3)) *
            ((regime1PA3 R1 (normSq3 (s, y2, y3)) - regime1KB3 R1 (normSq3 (s, y2, y3))) *
              He_y (s, y2, y3) +
              normSq3 (s, y2, y3) * regime1KB3 R1 (normSq3 (s, y2, y3)) * e 0)) =ᶠ[𝓝 y1]
            fun s => s * ((regime1A3 R1 (normSq3 (s, y2, y3)) -
              regime1B3 R1 (normSq3 (s, y2, y3))) * He_y (s, y2, y3) +
              normSq3 (s, y2, y3) * regime1B3 R1 (normSq3 (s, y2, y3)) * e 0) := by
          filter_upwards [hct.continuousAt.eventually (Iio_mem_nhds hlt)] with s hs
          have hs' : normSq3 (s, y2, y3) < 1 := hs
          have hu : 1 - normSq3 (s, y2, y3) ≠ 0 := ne_of_gt (by linarith)
          unfold regime1A3 regime1KB3; field_simp [hu]
        have ht_d : HasDerivAt (fun s : ℝ => normSq3 (s, y2, y3)) (2 * y1) y1 := by
          unfold normSq3; simpa using ((hasDerivAt_pow 2 y1).add_const (y2 ^ 2)).add_const (y3 ^ 2)
        have hHe_d : HasDerivAt (fun s : ℝ => He_y (s, y2, y3)) (2 * e 0 * y1) y1 := by
          dsimp [He_y]
          exact ((((hasDerivAt_pow 2 y1).const_mul (e 0)).add_const (e 1 * y2 ^ 2)).add_const
            (e 2 * y3 ^ 2)).congr_deriv (by ring)
        have hAB_d := (HasDerivAt.comp y1 hA_d ht_d).sub (HasDerivAt.comp y1 hB_d ht_d)
        have htB_d := ht_d.mul (HasDerivAt.comp y1 hB_d ht_d)
        have hinner := (hAB_d.mul hHe_d).add (htB_d.mul_const (e 0))
        exact (((hasDerivAt_id' y1).mul hinner).congr_deriv
          (by dsimp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; ring)).congr_of_eventuallyEq hev
      · have hek : ek = e 1 := rfl
        have hco : coord3 ((fun i => i) ⟨1, by decide⟩) (y1, y2, y3) = y2 := rfl
        dsimp only
        rw [hek, hco]
        have hct : Continuous (fun s : ℝ => normSq3 (y1, s, y3)) :=
          ht_c.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
        have hev : (fun s => s * (1 - normSq3 (y1, s, y3)) *
            ((regime1PA3 R1 (normSq3 (y1, s, y3)) - regime1KB3 R1 (normSq3 (y1, s, y3))) *
              He_y (y1, s, y3) +
              normSq3 (y1, s, y3) * regime1KB3 R1 (normSq3 (y1, s, y3)) * e 1)) =ᶠ[𝓝 y2]
            fun s => s * ((regime1A3 R1 (normSq3 (y1, s, y3)) -
              regime1B3 R1 (normSq3 (y1, s, y3))) * He_y (y1, s, y3) +
              normSq3 (y1, s, y3) * regime1B3 R1 (normSq3 (y1, s, y3)) * e 1) := by
          filter_upwards [hct.continuousAt.eventually (Iio_mem_nhds hlt)] with s hs
          have hs' : normSq3 (y1, s, y3) < 1 := hs
          have hu : 1 - normSq3 (y1, s, y3) ≠ 0 := ne_of_gt (by linarith)
          unfold regime1A3 regime1KB3; field_simp [hu]
        have ht_d : HasDerivAt (fun s : ℝ => normSq3 (y1, s, y3)) (2 * y2) y2 := by
          unfold normSq3; simpa using ((hasDerivAt_pow 2 y2).const_add (y1 ^ 2)).add_const (y3 ^ 2)
        have hHe_d : HasDerivAt (fun s : ℝ => He_y (y1, s, y3)) (2 * e 1 * y2) y2 := by
          dsimp [He_y]
          exact ((((hasDerivAt_pow 2 y2).const_mul (e 1)).const_add (e 0 * y1 ^ 2)).add_const
            (e 2 * y3 ^ 2)).congr_deriv (by ring)
        have hAB_d := (HasDerivAt.comp y2 hA_d ht_d).sub (HasDerivAt.comp y2 hB_d ht_d)
        have htB_d := ht_d.mul (HasDerivAt.comp y2 hB_d ht_d)
        have hinner := (hAB_d.mul hHe_d).add (htB_d.mul_const (e 1))
        exact (((hasDerivAt_id' y2).mul hinner).congr_deriv
          (by dsimp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; ring)).congr_of_eventuallyEq hev
      · have hek : ek = e 2 := rfl
        have hco : coord3 ((fun i => i) ⟨2, by decide⟩) (y1, y2, y3) = y3 := rfl
        dsimp only
        rw [hek, hco]
        have hct : Continuous (fun s : ℝ => normSq3 (y1, y2, s)) :=
          ht_c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
        have hev : (fun s => s * (1 - normSq3 (y1, y2, s)) *
            ((regime1PA3 R1 (normSq3 (y1, y2, s)) - regime1KB3 R1 (normSq3 (y1, y2, s))) *
              He_y (y1, y2, s) +
              normSq3 (y1, y2, s) * regime1KB3 R1 (normSq3 (y1, y2, s)) * e 2)) =ᶠ[𝓝 y3]
            fun s => s * ((regime1A3 R1 (normSq3 (y1, y2, s)) -
              regime1B3 R1 (normSq3 (y1, y2, s))) * He_y (y1, y2, s) +
              normSq3 (y1, y2, s) * regime1B3 R1 (normSq3 (y1, y2, s)) * e 2) := by
          filter_upwards [hct.continuousAt.eventually (Iio_mem_nhds hlt)] with s hs
          have hs' : normSq3 (y1, y2, s) < 1 := hs
          have hu : 1 - normSq3 (y1, y2, s) ≠ 0 := ne_of_gt (by linarith)
          unfold regime1A3 regime1KB3; field_simp [hu]
        have ht_d : HasDerivAt (fun s : ℝ => normSq3 (y1, y2, s)) (2 * y3) y3 := by
          unfold normSq3; simpa using (hasDerivAt_pow 2 y3).const_add (y1 ^ 2 + y2 ^ 2)
        have hHe_d : HasDerivAt (fun s : ℝ => He_y (y1, y2, s)) (2 * e 2 * y3) y3 := by
          dsimp [He_y]
          exact (((hasDerivAt_pow 2 y3).const_mul (e 2)).const_add
            (e 0 * y1 ^ 2 + e 1 * y2 ^ 2)).congr_deriv (by ring)
        have hAB_d := (HasDerivAt.comp y3 hA_d ht_d).sub (HasDerivAt.comp y3 hB_d ht_d)
        have htB_d := ht_d.mul (HasDerivAt.comp y3 hB_d ht_d)
        have hinner := (hAB_d.mul hHe_d).add (htB_d.mul_const (e 2))
        exact (((hasDerivAt_id' y3).mul hinner).congr_deriv
          (by dsimp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; ring)).congr_of_eventuallyEq hev)

private def regime1WP2Piece3 (R1 : Regime1Data3D) (τ : ℝ) : WeightPiece3 1 1 1 :=
  let den := (R1.denom : ℝ)
  let e0 := regime1DirE τ 0
  let e1 := regime1DirE τ 1
  let e2 := regime1DirE τ 2
  let S2 : ℝ := (3 / 2 : ℝ) + (9 / 2 : ℝ) * τ ^ 2
  let W0 := ballPoly1BilinWeightSqPiece3 (R1.cP2.getD 0 #[]) den S2 0 0 0 1 0 0 0
  let W1 := ballPoly1BilinWeightSqPiece3 (R1.cP2.getD 1 #[]) den 0 e0 e1 e2 S2 0 0 0
  let W2 := ballPoly1BilinWeightSqPiece3 (R1.cP2.getD 2 #[]) den 0 (e0 ^ 2) (e1 ^ 2) (e2 ^ 2) 1 0 0 0
  let W3 := ballPoly1BilinWeightSqPiece3 (R1.cP2.getD 3 #[]) den 0 e0 e1 e2 0 e0 e1 e2
  let W4 := ballPoly1BilinWeightSqPiece3 (R1.cP2.getD 4 #[]) den 0 e0 e1 e2 0 (e0 ^ 2) (e1 ^ 2) (e2 ^ 2)
  W0.add (W1.add (W2.add (W3.add W4)))

private def regime1DP2Piece3 (R1 : Regime1Data3D) (τ : ℝ) (k : Fin 3) : DriftPiece3 k 1 1 1 :=
  let den := (R1.denom : ℝ)
  let e0 := regime1DirE τ 0
  let e1 := regime1DirE τ 1
  let e2 := regime1DirE τ 2
  let ek := regime1DirE τ k
  let ek2 := ek ^ 2
  let d0 : ℝ := (![ek, 0, 0] : Fin 3 → ℝ) k
  let d1 : ℝ := (![0, ek, 0] : Fin 3 → ℝ) k
  let d2 : ℝ := (![0, 0, ek] : Fin 3 → ℝ) k
  let S2 : ℝ := (3 / 2 : ℝ) + (9 / 2 : ℝ) * τ ^ 2
  let J0 := ballPoly1BilinDrift1Piece3 k (R1.cQ2.getD 0 #[]) den S2 0 0 0 1 0 0 0
  let J1 := ballPoly1BilinDrift1Piece3 k (R1.cQ2.getD 1 #[]) den (S2 * ek) 0 0 0 1 0 0 0
  let J2 := ballPoly1BilinDrift1Piece3 k (R1.cQ2.getD 2 #[]) den ek2 0 0 0 1 0 0 0
  let J3 := ballPoly1BilinDrift1Piece3 k (R1.cQ2.getD 3 #[]) den 0 (e0 ^ 2) (e1 ^ 2) (e2 ^ 2) 1 0 0 0
  let J4 := ballPoly1BilinDrift1Piece3 k (R1.cQ2.getD 4 #[]) den 0 e0 e1 e2 ek 0 0 0
  let J5 := ballPoly1BilinDrift1Piece3 k (R1.cQ2.getD 5 #[]) den 0 e0 e1 e2 0 e0 e1 e2
  let J6 := ballPoly1BilinDrift1Piece3 k (R1.cQ2.getD 6 #[]) den 0 d0 d1 d2 ek 0 0 0
  let J7 := ballPoly1BilinDrift1Piece3 k (R1.cQ2.getD 7 #[]) den 0 d0 d1 d2 0 e0 e1 e2
  let J8 := ballPoly1BilinDrift1Piece3 k (R1.cQ2.getD 8 #[]) den 0 (e0 ^ 2) (e1 ^ 2) (e2 ^ 2) ek 0 0 0
  let J9 := ballPoly1BilinDrift1Piece3 k (R1.cQ2.getD 9 #[]) den 0 e0 e1 e2 0 (e0 ^ 2) (e1 ^ 2) (e2 ^ 2)
  J0.add (J1.add (J2.add (J3.add (J4.add (J5.add (J6.add (J7.add (J8.add J9))))))))

private def regime1TotalWP (R1 : Regime1Data3D) (h τ : ℝ) : WeightPiece3 1 1 1 :=
  (besselWeightPiece3 1 1 1).add
    ((WeightPiece3.smul h
      (ballPoly1BilinWeightSqPiece3 R1.cP1 (R1.denom : ℝ) 0
        (regime1DirE τ 0) (regime1DirE τ 1) (regime1DirE τ 2) 1 0 0 0)).add
      (WeightPiece3.smul (h ^ 2) (regime1WP2Piece3 R1 τ)))

private def regime1TotalDP (R1 : Regime1Data3D) (h τ : ℝ) (k : Fin 3) : DriftPiece3 k 1 1 1 :=
  let Ppack := Classical.choice (exists_clampedBesselPack3 R1)
  (besselDriftPiece3 k 1 1 1).add
    ((DriftPiece3.smul h (regime1DP1Piece3 R1 Ppack τ k)).add
      (DriftPiece3.smul (h ^ 2) (regime1DP2Piece3 R1 τ k)))

private lemma regime1TotalWP_w_lt (R1 : Regime1Data3D) (h τ : ℝ) {y : Space3}
    (hlt : normSq3 y < 1) :
    (regime1TotalWP R1 h τ).w y =
      (1 - normSq3 y) ^ 2 * regime1EvalHw R1 h τ (normSq3 y) (rayU3 y) := by
  have hpos_sq : posPartSq3 (ellSlack3 1 1 1 y) = (1 - normSq3 y) ^ 2 := by
    rw [ellSlack3_one]; exact posPartSq3_eq_sq_of_nonneg (by linarith)
  have hray := normSq3_mul_rayU3 y
  have hy1 : normSq3 y * (rayU3 y).1 = y.1 ^ 2 := congr_arg Prod.fst hray
  have hy2 : normSq3 y * (rayU3 y).2.1 = y.2.1 ^ 2 := congr_arg (fun p => p.2.1) hray
  have hy3 : normSq3 y * (rayU3 y).2.2 = y.2.2 ^ 2 := congr_arg (fun p => p.2.2) hray
  unfold regime1TotalWP regime1WP2Piece3 regime1EvalHw
  dsimp only [WeightPiece3.add, WeightPiece3.smul, ballPoly1BilinWeightSqPiece3,
    ballPoly1MulWeightSqPiece3, truncEllWeightSqPiece3, truncEllWeightSq3]
  rw [(besselWeightPiece3_eval 1 1 1 y).1, besselBaseW3_eq_of_lt_one hlt,
    sum_fin5, hpos_sq, ellCoord3_one]
  simp only [vec3_0, vec3_1, vec3_2, vec5_0, fin5_val_0, vec5_1, fin5_val_1, vec5_2, fin5_val_2, vec5_3, fin5_val_3, vec5_4, fin5_val_4, hy1, hy2, hy3]
  have hsc : sumCoord3 (y.1 ^ 2, y.2.1 ^ 2, y.2.2 ^ 2) = normSq3 y := rfl
  rw [hsc]
  dsimp only [affForm3]
  ring

private lemma regime1TotalWP_ge (R1 : Regime1Data3D) (h τ : ℝ) {y : Space3}
    (hge : 1 ≤ normSq3 y) :
    (regime1TotalWP R1 h τ).w y = 0 ∧
    (regime1TotalWP R1 h τ).w11 y = 0 ∧
    (regime1TotalWP R1 h τ).w22 y = 0 ∧
    (regime1TotalWP R1 h τ).w33 y = 0 := by
  have hnot : ¬ (normSq3 y < 1) := not_lt.mpr hge
  have hsl_not : ¬ (0 < ellSlack3 1 1 1 y) := by rw [ellSlack3_one]; linarith
  have hpos0 : posPartSq3 (ellSlack3 1 1 1 y) = 0 := by
    rw [ellSlack3_one]; exact posPartSq3_eq_zero_of_nonpos (by linarith)
  unfold regime1TotalWP regime1WP2Piece3
  dsimp only [WeightPiece3.add, WeightPiece3.smul, ballPoly1BilinWeightSqPiece3,
    ballPoly1MulWeightSqPiece3, truncEllWeightSqPiece3, truncEllWeightSq3, truncEllWeightSqDkk3]
  obtain ⟨hw0, hw11, hw22, hw33⟩ := besselWeightPiece3_eval 1 1 1 y
  rw [hw0, besselBaseW3_eq_zero_of_ge_one hge, hw11, hw22, hw33, hpos0]
  simp only [hnot, hsl_not, ↓reduceIte]
  exact ⟨by ring, by ring, by ring, by ring⟩

private lemma regime1TotalDP_ge (R1 : Regime1Data3D) (h τ : ℝ) (k : Fin 3) {y : Space3}
    (hge : 1 ≤ normSq3 y) :
    (regime1TotalDP R1 h τ k).U y = 0 ∧ (regime1TotalDP R1 h τ k).dU y = 0 := by
  have hnot : ¬ (normSq3 y < 1) := not_lt.mpr hge
  have hsl_not : ¬ (0 < ellSlack3 1 1 1 y) := by rw [ellSlack3_one]; linarith
  have hp0 : posPart3 (ellSlack3 1 1 1 y) = 0 := by
    rw [ellSlack3_one]; exact posPart3_eq_zero_of_nonpos (by linarith)
  unfold regime1TotalDP regime1DP1Piece3 regime1DP2Piece3
  dsimp only [DriftPiece3.add, DriftPiece3.smul, mkBallDriftPiece3,
    ballPoly1BilinDrift1Piece3, ballPoly1MulDrift1Piece3,
    truncEllDrift1Piece3, truncEllDrift1_3, truncEllDrift1D_3]
  rw [(besselDriftPiece3_eval k 1 1 1 y).1, (besselDriftPiece3_eval k 1 1 1 y).2]
  simp only [hnot, hsl_not, ↓reduceIte, hp0]
  exact ⟨by ring, by ring⟩

/-- Exact 1-axis quotient decomposition `(y_k (1 - t) (2 F Hw0 + h KG1 + h² KG2))² / ((1 - t)² Hw)`
so `Hw` never needs to be cleared across the 60-term linear operator in Regime I. -/
private lemma regime1_quot_axis_decomp
    {yk um F Hw0 Hw1 Hw2 KG1 KG2 h Hw : ℝ}
    (hum : um ≠ 0) (hHw : Hw ≠ 0)
    (hHw_def : Hw = Hw0 + h * Hw1 + h ^ 2 * Hw2) :
    (yk * um * (2 * (Hw0 * F) + (h * KG1 + h ^ 2 * KG2))) ^ 2 / (um ^ 2 * Hw) =
      4 * yk ^ 2 * Hw0 * F ^ 2 +
      4 * h * F * yk ^ 2 * (KG1 - F * Hw1) +
      4 * h ^ 2 * F * yk ^ 2 * (KG2 - F * Hw2) +
      h ^ 2 * (yk ^ 2 * ((KG1 - 2 * F * Hw1) + h * (KG2 - 2 * F * Hw2)) ^ 2) / Hw := by
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hum) hHw)
  field_simp [hum, hHw]
  rw [hHw_def]
  ring

private lemma wp_add_w11 {R₁ R₂ R₃ : ℝ} (A B : WeightPiece3 R₁ R₂ R₃) (y : Space3) :
    (A.add B).w11 y = A.w11 y + B.w11 y := rfl
private lemma wp_add_w22 {R₁ R₂ R₃ : ℝ} (A B : WeightPiece3 R₁ R₂ R₃) (y : Space3) :
    (A.add B).w22 y = A.w22 y + B.w22 y := rfl
private lemma wp_add_w33 {R₁ R₂ R₃ : ℝ} (A B : WeightPiece3 R₁ R₂ R₃) (y : Space3) :
    (A.add B).w33 y = A.w33 y + B.w33 y := rfl
private lemma wp_smul_w11 {R₁ R₂ R₃ : ℝ} (c : ℝ) (A : WeightPiece3 R₁ R₂ R₃) (y : Space3) :
    (WeightPiece3.smul c A).w11 y = c * A.w11 y := rfl
private lemma wp_smul_w22 {R₁ R₂ R₃ : ℝ} (c : ℝ) (A : WeightPiece3 R₁ R₂ R₃) (y : Space3) :
    (WeightPiece3.smul c A).w22 y = c * A.w22 y := rfl
private lemma wp_smul_w33 {R₁ R₂ R₃ : ℝ} (c : ℝ) (A : WeightPiece3 R₁ R₂ R₃) (y : Space3) :
    (WeightPiece3.smul c A).w33 y = c * A.w33 y := rfl
private lemma dp_add_dU {k : Fin 3} {R₁ R₂ R₃ : ℝ} (A B : DriftPiece3 k R₁ R₂ R₃) (y : Space3) :
    (A.add B).dU y = A.dU y + B.dU y := rfl
private lemma dp_smul_dU {k : Fin 3} {R₁ R₂ R₃ : ℝ} (c : ℝ) (A : DriftPiece3 k R₁ R₂ R₃) (y : Space3) :
    (DriftPiece3.smul c A).dU y = c * A.dU y := rfl

private lemma ballPoly1BilinWeightSqPiece3_eval_lt
    (cs : Array ℤ) (denom l0 l1 l2 l3 r0 r1 r2 r3 : ℝ) {y : Space3}
    (hlt : normSq3 y < 1) :
    let um := 1 - normSq3 y
    let Lv := l0 + l1 * y.1 ^ 2 + l2 * y.2.1 ^ 2 + l3 * y.2.2 ^ 2
    let Rv := r0 + r1 * y.1 ^ 2 + r2 * y.2.1 ^ 2 + r3 * y.2.2 ^ 2
    let P0 := poly1DP3 cs denom (normSq3 y)
    let P1 := poly1DD1_3 cs denom (normSq3 y)
    let P2 := poly1DD2_3 cs denom (normSq3 y)
    let Φ := P0 * (Lv * Rv)
    let Φ1 := P1 * (Lv * Rv) + P0 * (l1 * Rv + Lv * r1)
    let Φ2 := P1 * (Lv * Rv) + P0 * (l2 * Rv + Lv * r2)
    let Φ3 := P1 * (Lv * Rv) + P0 * (l3 * Rv + Lv * r3)
    let Φ11 := P2 * (Lv * Rv) + 2 * P1 * (l1 * Rv + Lv * r1) + P0 * (2 * l1 * r1)
    let Φ22 := P2 * (Lv * Rv) + 2 * P1 * (l2 * Rv + Lv * r2) + P0 * (2 * l2 * r2)
    let Φ33 := P2 * (Lv * Rv) + 2 * P1 * (l3 * Rv + Lv * r3) + P0 * (2 * l3 * r3)
    (ballPoly1BilinWeightSqPiece3 cs denom l0 l1 l2 l3 r0 r1 r2 r3).w11 y =
      2 * (-2 * um * Φ + um ^ 2 * Φ1) + 4 * y.1 ^ 2 * (2 * Φ - 4 * um * Φ1 + um ^ 2 * Φ11) ∧
    (ballPoly1BilinWeightSqPiece3 cs denom l0 l1 l2 l3 r0 r1 r2 r3).w22 y =
      2 * (-2 * um * Φ + um ^ 2 * Φ2) + 4 * y.2.1 ^ 2 * (2 * Φ - 4 * um * Φ2 + um ^ 2 * Φ22) ∧
    (ballPoly1BilinWeightSqPiece3 cs denom l0 l1 l2 l3 r0 r1 r2 r3).w33 y =
      2 * (-2 * um * Φ + um ^ 2 * Φ3) + 4 * y.2.2 ^ 2 * (2 * Φ - 4 * um * Φ3 + um ^ 2 * Φ33) := by
  have hu_pos : 0 < 1 - normSq3 y := by linarith
  unfold ballPoly1BilinWeightSqPiece3 ballPoly1MulWeightSqPiece3
    truncEllWeightSqPiece3 truncEllWeightSqDkk3
  dsimp only
  simp only [ellCoord3_one, ellSlack3_one, hu_pos, ↓reduceIte]
  have hsc : sumCoord3 (y.1 ^ 2, y.2.1 ^ 2, y.2.2 ^ 2) = normSq3 y := rfl
  rw [hsc]
  dsimp [coord3, affForm3]
  simp only [div_one, one_pow, one_mul]
  exact ⟨trivial, trivial, trivial⟩

private lemma ballPoly1BilinWeightSqPiece3_w11_lt
    (cs : Array ℤ) (denom l0 l1 l2 l3 r0 r1 r2 r3 : ℝ) {y : Space3}
    (hlt : normSq3 y < 1) :
    (ballPoly1BilinWeightSqPiece3 cs denom l0 l1 l2 l3 r0 r1 r2 r3).w11 y =
      let um := 1 - normSq3 y
      let Lv := l0 + l1 * y.1 ^ 2 + l2 * y.2.1 ^ 2 + l3 * y.2.2 ^ 2
      let Rv := r0 + r1 * y.1 ^ 2 + r2 * y.2.1 ^ 2 + r3 * y.2.2 ^ 2
      let P0 := poly1DP3 cs denom (normSq3 y)
      let P1 := poly1DD1_3 cs denom (normSq3 y)
      let P2 := poly1DD2_3 cs denom (normSq3 y)
      let Φ := P0 * (Lv * Rv)
      let Φ1 := P1 * (Lv * Rv) + P0 * (l1 * Rv + Lv * r1)
      let Φ11 := P2 * (Lv * Rv) + 2 * P1 * (l1 * Rv + Lv * r1) + P0 * (2 * l1 * r1)
      2 * (-2 * um * Φ + um ^ 2 * Φ1) + 4 * y.1 ^ 2 * (2 * Φ - 4 * um * Φ1 + um ^ 2 * Φ11) :=
  (ballPoly1BilinWeightSqPiece3_eval_lt cs denom l0 l1 l2 l3 r0 r1 r2 r3 hlt).1

private lemma ballPoly1BilinWeightSqPiece3_w22_lt
    (cs : Array ℤ) (denom l0 l1 l2 l3 r0 r1 r2 r3 : ℝ) {y : Space3}
    (hlt : normSq3 y < 1) :
    (ballPoly1BilinWeightSqPiece3 cs denom l0 l1 l2 l3 r0 r1 r2 r3).w22 y =
      let um := 1 - normSq3 y
      let Lv := l0 + l1 * y.1 ^ 2 + l2 * y.2.1 ^ 2 + l3 * y.2.2 ^ 2
      let Rv := r0 + r1 * y.1 ^ 2 + r2 * y.2.1 ^ 2 + r3 * y.2.2 ^ 2
      let P0 := poly1DP3 cs denom (normSq3 y)
      let P1 := poly1DD1_3 cs denom (normSq3 y)
      let P2 := poly1DD2_3 cs denom (normSq3 y)
      let Φ := P0 * (Lv * Rv)
      let Φ2 := P1 * (Lv * Rv) + P0 * (l2 * Rv + Lv * r2)
      let Φ22 := P2 * (Lv * Rv) + 2 * P1 * (l2 * Rv + Lv * r2) + P0 * (2 * l2 * r2)
      2 * (-2 * um * Φ + um ^ 2 * Φ2) + 4 * y.2.1 ^ 2 * (2 * Φ - 4 * um * Φ2 + um ^ 2 * Φ22) :=
  (ballPoly1BilinWeightSqPiece3_eval_lt cs denom l0 l1 l2 l3 r0 r1 r2 r3 hlt).2.1

private lemma ballPoly1BilinWeightSqPiece3_w33_lt
    (cs : Array ℤ) (denom l0 l1 l2 l3 r0 r1 r2 r3 : ℝ) {y : Space3}
    (hlt : normSq3 y < 1) :
    (ballPoly1BilinWeightSqPiece3 cs denom l0 l1 l2 l3 r0 r1 r2 r3).w33 y =
      let um := 1 - normSq3 y
      let Lv := l0 + l1 * y.1 ^ 2 + l2 * y.2.1 ^ 2 + l3 * y.2.2 ^ 2
      let Rv := r0 + r1 * y.1 ^ 2 + r2 * y.2.1 ^ 2 + r3 * y.2.2 ^ 2
      let P0 := poly1DP3 cs denom (normSq3 y)
      let P1 := poly1DD1_3 cs denom (normSq3 y)
      let P2 := poly1DD2_3 cs denom (normSq3 y)
      let Φ := P0 * (Lv * Rv)
      let Φ3 := P1 * (Lv * Rv) + P0 * (l3 * Rv + Lv * r3)
      let Φ33 := P2 * (Lv * Rv) + 2 * P1 * (l3 * Rv + Lv * r3) + P0 * (2 * l3 * r3)
      2 * (-2 * um * Φ + um ^ 2 * Φ3) + 4 * y.2.2 ^ 2 * (2 * Φ - 4 * um * Φ3 + um ^ 2 * Φ33) :=
  (ballPoly1BilinWeightSqPiece3_eval_lt cs denom l0 l1 l2 l3 r0 r1 r2 r3 hlt).2.2

private lemma ballPoly1BilinDrift1Piece3_dU_lt
    (k : Fin 3) (cs : Array ℤ) (denom l0 l1 l2 l3 r0 r1 r2 r3 : ℝ) {y : Space3}
    (hlt : normSq3 y < 1) :
    (ballPoly1BilinDrift1Piece3 k cs denom l0 l1 l2 l3 r0 r1 r2 r3).dU y =
      let um := 1 - normSq3 y
      let Lv := l0 + l1 * y.1 ^ 2 + l2 * y.2.1 ^ 2 + l3 * y.2.2 ^ 2
      let Rv := r0 + r1 * y.1 ^ 2 + r2 * y.2.1 ^ 2 + r3 * y.2.2 ^ 2
      let lk := (![l1, l2, l3] : Fin 3 → ℝ) k
      let rk := (![r1, r2, r3] : Fin 3 → ℝ) k
      let Yk := (![y.1 ^ 2, y.2.1 ^ 2, y.2.2 ^ 2] : Fin 3 → ℝ) k
      let P0 := poly1DP3 cs denom (normSq3 y)
      let P1 := poly1DD1_3 cs denom (normSq3 y)
      let Ψ := P0 * (Lv * Rv)
      let Ψk := P1 * (Lv * Rv) + P0 * (lk * Rv + Lv * rk)
      um * Ψ + 2 * Yk * (-Ψ + um * Ψk) := by
  have hu_pos : 0 < 1 - normSq3 y := by linarith
  unfold ballPoly1BilinDrift1Piece3 ballPoly1MulDrift1Piece3
    truncEllDrift1Piece3 truncEllDrift1D_3
  dsimp only
  simp only [ellCoord3_one, ellSlack3_one, hu_pos, ↓reduceIte]
  have hsc : sumCoord3 (y.1 ^ 2, y.2.1 ^ 2, y.2.2 ^ 2) = normSq3 y := rfl
  rw [hsc]
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by fin_cases k <;> simp) with rfl | rfl | rfl
  · dsimp [coord3, affForm3]; rfl
  · dsimp [coord3, affForm3]; rfl
  · dsimp [coord3, affForm3]; rfl

private lemma regime1DP1Piece3_dU_lt
    (R1 : Regime1Data3D) (P : ClampedBesselPack3 R1) (τ : ℝ) (k : Fin 3) {y : Space3}
    (hlt : normSq3 y < 1) :
    (regime1DP1Piece3 R1 P τ k).dU y =
      let t := normSq3 y
      let He := regime1DirE τ 0 * y.1 ^ 2 + regime1DirE τ 1 * y.2.1 ^ 2 + regime1DirE τ 2 * y.2.2 ^ 2
      let ek := regime1DirE τ k
      let Yk := (![y.1 ^ 2, y.2.1 ^ 2, y.2.2 ^ 2] : Fin 3 → ℝ) k
      (regime1A3 R1 t - regime1B3 R1 t) * He + t * regime1B3 R1 t * ek +
        2 * Yk * ((regime1AD1_3 R1 t - deriv (regime1B3 R1) t) * He +
          (regime1A3 R1 t + t * deriv (regime1B3 R1) t) * ek) := by
  unfold regime1DP1Piece3 mkBallDriftPiece3
  dsimp only
  rw [ite_pos3 hlt]
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by fin_cases k <;> simp) with rfl | rfl | rfl
  · dsimp [coord3]; rfl
  · dsimp [coord3]; rfl
  · dsimp [coord3]; rfl


private def regime1Yvec3 (y : Space3) : Fin 3 → ℝ :=
  ![y.1 ^ 2, y.2.1 ^ 2, y.2.2 ^ 2]

private lemma regime1_ray_Yvec_eq (y : Space3) :
    (![normSq3 y * (rayU3 y).1, normSq3 y * (rayU3 y).2.1, normSq3 y * (rayU3 y).2.2] : Fin 3 → ℝ) =
      regime1Yvec3 y := by
  have hray := normSq3_mul_rayU3 y
  funext k
  fin_cases k
  · exact congr_arg Prod.fst hray
  · exact congr_arg (fun p => p.2.1) hray
  · exact congr_arg (fun p => p.2.2) hray

private def regime1Hw2_3 (R1 : Regime1Data3D) (τ : ℝ) (y : Space3) : ℝ :=
  let den := (R1.denom : ℝ)
  let Y := regime1Yvec3 y
  let e := regime1DirE τ
  let Sigma2 : ℝ := (3 / 2 : ℝ) + (9 / 2 : ℝ) * τ ^ 2
  let H_poly : ℝ := e 0 * Y 0 + e 1 * Y 1 + e 2 * Y 2
  let Q_poly : ℝ := (e 0) ^ 2 * Y 0 + (e 1) ^ 2 * Y 1 + (e 2) ^ 2 * Y 2
  let I_p : Fin 5 → ℝ := ![Sigma2, Sigma2 * H_poly, Q_poly, H_poly ^ 2, H_poly * Q_poly]
  ∑ m : Fin 5, poly1DP3 (R1.cP2.getD m.val #[]) den (normSq3 y) * I_p m

private def regime1KG2_3 (R1 : Regime1Data3D) (τ : ℝ) (y : Space3) (k : Fin 3) : ℝ :=
  let den := (R1.denom : ℝ)
  let Y := regime1Yvec3 y
  let e := regime1DirE τ
  let ek := e k
  let ek2 := ek ^ 2
  let Sigma2 : ℝ := (3 / 2 : ℝ) + (9 / 2 : ℝ) * τ ^ 2
  let H_poly : ℝ := e 0 * Y 0 + e 1 * Y 1 + e 2 * Y 2
  let Q_poly : ℝ := (e 0) ^ 2 * Y 0 + (e 1) ^ 2 * Y 1 + (e 2) ^ 2 * Y 2
  let Jmk : Fin 10 → ℝ :=
    ![Sigma2, Sigma2 * ek, ek2, Q_poly, ek * H_poly,
      H_poly ^ 2, ek2 * Y k, ek * Y k * H_poly, ek * Q_poly, H_poly * Q_poly]
  ∑ m : Fin 10, poly1DP3 (R1.cQ2.getD m.val #[]) den (normSq3 y) * Jmk m

private def regime1WP2Axis_3 (R1 : Regime1Data3D) (τ : ℝ) (y : Space3) (k : Fin 3) : ℝ :=
  let den := (R1.denom : ℝ)
  let t := normSq3 y
  let um := 1 - t
  let u2 := um ^ 2
  let Y := regime1Yvec3 y
  let e := regime1DirE τ
  let ek := e k
  let ek2 := ek ^ 2
  let Sigma2 : ℝ := (3 / 2 : ℝ) + (9 / 2 : ℝ) * τ ^ 2
  let H_poly : ℝ := e 0 * Y 0 + e 1 * Y 1 + e 2 * Y 2
  let Q_poly : ℝ := (e 0) ^ 2 * Y 0 + (e 1) ^ 2 * Y 1 + (e 2) ^ 2 * Y 2
  let I_p : Fin 5 → ℝ := ![Sigma2, Sigma2 * H_poly, Q_poly, H_poly ^ 2, H_poly * Q_poly]
  let f2 : Fin 5 → ℝ := fun m => u2 * poly1DP3 (R1.cP2.getD m.val #[]) den t
  let f2p : Fin 5 → ℝ := fun m =>
    (-2) * um * poly1DP3 (R1.cP2.getD m.val #[]) den t +
      u2 * poly1DD1_3 (R1.cP2.getD m.val #[]) den t
  let f2pp : Fin 5 → ℝ := fun m =>
    2 * poly1DP3 (R1.cP2.getD m.val #[]) den t -
      4 * um * poly1DD1_3 (R1.cP2.getD m.val #[]) den t +
      u2 * poly1DD2_3 (R1.cP2.getD m.val #[]) den t
  let y_dkI : Fin 5 → ℝ :=
    ![0, 2 * Sigma2 * ek * Y k, 2 * ek2 * Y k,
      4 * ek * H_poly * Y k, 2 * Y k * (ek * Q_poly + ek2 * H_poly)]
  let dkkI : Fin 5 → ℝ :=
    ![0, 2 * Sigma2 * ek, 2 * ek2,
      4 * ek * H_poly + 8 * ek2 * Y k,
      2 * (ek * Q_poly + ek2 * H_poly) + 8 * ek ^ 3 * Y k]
  ∑ m : Fin 5, ((2 * f2p m + 4 * f2pp m * Y k) * I_p m + 4 * f2p m * y_dkI m + f2 m * dkkI m)

private def regime1AccG_3 (R1 : Regime1Data3D) (τ : ℝ) (y : Space3) (k : Fin 3) : ℝ :=
  let den := (R1.denom : ℝ)
  let t := normSq3 y
  let um := 1 - t
  let Y := regime1Yvec3 y
  let e := regime1DirE τ
  let ek := e k
  let ek2 := ek ^ 2
  let Sigma2 : ℝ := (3 / 2 : ℝ) + (9 / 2 : ℝ) * τ ^ 2
  let H_poly : ℝ := e 0 * Y 0 + e 1 * Y 1 + e 2 * Y 2
  let Q_poly : ℝ := (e 0) ^ 2 * Y 0 + (e 1) ^ 2 * Y 1 + (e 2) ^ 2 * Y 2
  let Q2_0 : Fin 10 → ℝ := fun m => poly1DP3 (R1.cQ2.getD m.val #[]) den t
  let q2 : Fin 10 → ℝ := fun m => um * Q2_0 m
  let q2p : Fin 10 → ℝ := fun m =>
    (-Q2_0 m) + um * poly1DD1_3 (R1.cQ2.getD m.val #[]) den t
  let Jmk : Fin 10 → ℝ :=
    ![Sigma2, Sigma2 * ek, ek2, Q_poly, ek * H_poly,
      H_poly ^ 2, ek2 * Y k, ek * Y k * H_poly, ek * Q_poly, H_poly * Q_poly]
  let y_dkJ : Fin 10 → ℝ :=
    ![0, 0, 0,
      2 * ek2 * Y k, 2 * ek2 * Y k,
      4 * ek * H_poly * Y k, 2 * ek2 * Y k,
      2 * ek * Y k * H_poly + 2 * ek2 * (Y k) ^ 2,
      2 * ek ^ 3 * Y k,
      2 * Y k * (ek * Q_poly + ek2 * H_poly)]
  ∑ m : Fin 10, ((q2 m + 2 * q2p m * Y k) * Jmk m + q2 m * y_dkJ m)

private lemma regime1WP2Piece3_eval_lt (R1 : Regime1Data3D) (τ : ℝ) {y : Space3}
    (hlt : normSq3 y < 1) :
    (regime1WP2Piece3 R1 τ).w11 y = regime1WP2Axis_3 R1 τ y 0 ∧
    (regime1WP2Piece3 R1 τ).w22 y = regime1WP2Axis_3 R1 τ y 1 ∧
    (regime1WP2Piece3 R1 τ).w33 y = regime1WP2Axis_3 R1 τ y 2 := by
  have hw11_ev := fun cs denom l0 l1 l2 l3 r0 r1 r2 r3 =>
    ballPoly1BilinWeightSqPiece3_w11_lt cs denom l0 l1 l2 l3 r0 r1 r2 r3 hlt
  have hw22_ev := fun cs denom l0 l1 l2 l3 r0 r1 r2 r3 =>
    ballPoly1BilinWeightSqPiece3_w22_lt cs denom l0 l1 l2 l3 r0 r1 r2 r3 hlt
  have hw33_ev := fun cs denom l0 l1 l2 l3 r0 r1 r2 r3 =>
    ballPoly1BilinWeightSqPiece3_w33_lt cs denom l0 l1 l2 l3 r0 r1 r2 r3 hlt
  unfold regime1WP2Piece3 regime1WP2Axis_3 regime1Yvec3
  simp only [wp_add_w11, wp_add_w22, wp_add_w33, hw11_ev, hw22_ev, hw33_ev,
    sum_fin5, vec3_0, vec3_1, vec3_2,
    vec5_0, fin5_val_0, vec5_1, fin5_val_1, vec5_2, fin5_val_2, vec5_3, fin5_val_3, vec5_4, fin5_val_4]
  clear hw11_ev hw22_ev hw33_ev
  generalize
    1 - normSq3 y = um,
    regime1DirE τ 0 = e0,
    regime1DirE τ 1 = e1,
    regime1DirE τ 2 = e2,
    (3 / 2 : ℝ) + (9 / 2 : ℝ) * τ ^ 2 = S2,
    poly1DP3 (R1.cP2.getD 0 #[]) (R1.denom : ℝ) (normSq3 y) = v_0,
    poly1DP3 (R1.cP2.getD 1 #[]) (R1.denom : ℝ) (normSq3 y) = v_1,
    poly1DP3 (R1.cP2.getD 2 #[]) (R1.denom : ℝ) (normSq3 y) = v_2,
    poly1DP3 (R1.cP2.getD 3 #[]) (R1.denom : ℝ) (normSq3 y) = v_3,
    poly1DP3 (R1.cP2.getD 4 #[]) (R1.denom : ℝ) (normSq3 y) = v_4,
    poly1DD1_3 (R1.cP2.getD 0 #[]) (R1.denom : ℝ) (normSq3 y) = vd1_0,
    poly1DD1_3 (R1.cP2.getD 1 #[]) (R1.denom : ℝ) (normSq3 y) = vd1_1,
    poly1DD1_3 (R1.cP2.getD 2 #[]) (R1.denom : ℝ) (normSq3 y) = vd1_2,
    poly1DD1_3 (R1.cP2.getD 3 #[]) (R1.denom : ℝ) (normSq3 y) = vd1_3,
    poly1DD1_3 (R1.cP2.getD 4 #[]) (R1.denom : ℝ) (normSq3 y) = vd1_4,
    poly1DD2_3 (R1.cP2.getD 0 #[]) (R1.denom : ℝ) (normSq3 y) = vd2_0,
    poly1DD2_3 (R1.cP2.getD 1 #[]) (R1.denom : ℝ) (normSq3 y) = vd2_1,
    poly1DD2_3 (R1.cP2.getD 2 #[]) (R1.denom : ℝ) (normSq3 y) = vd2_2,
    poly1DD2_3 (R1.cP2.getD 3 #[]) (R1.denom : ℝ) (normSq3 y) = vd2_3,
    poly1DD2_3 (R1.cP2.getD 4 #[]) (R1.denom : ℝ) (normSq3 y) = vd2_4
  generalize y.1 = y1, y.2.1 = y2, y.2.2 = y3
  exact ⟨by ring, by ring, by ring⟩

private lemma regime1DP2Piece3_dU_lt (R1 : Regime1Data3D) (τ : ℝ) (k : Fin 3) {y : Space3}
    (hlt : normSq3 y < 1) :
    (regime1DP2Piece3 R1 τ k).dU y = regime1AccG_3 R1 τ y k := by
  have hbilin_dU_ev := fun k' cs denom l0 l1 l2 l3 r0 r1 r2 r3 =>
    ballPoly1BilinDrift1Piece3_dU_lt k' cs denom l0 l1 l2 l3 r0 r1 r2 r3 hlt
  unfold regime1DP2Piece3 regime1AccG_3 regime1Yvec3
  simp only [dp_add_dU, hbilin_dU_ev, sum_fin10,
    vec10_0, fin10_val_0, vec10_1, fin10_val_1, vec10_2, fin10_val_2, vec10_3, fin10_val_3,
    vec10_4, fin10_val_4, vec10_5, fin10_val_5, vec10_6, fin10_val_6, vec10_7, fin10_val_7,
    vec10_8, fin10_val_8, vec10_9, fin10_val_9]
  clear hbilin_dU_ev
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by fin_cases k <;> simp) with rfl | rfl | rfl <;>
  · simp only [vec3_0, vec3_1, vec3_2]
    generalize
      1 - normSq3 y = um,
      regime1DirE τ 0 = e0,
      regime1DirE τ 1 = e1,
      regime1DirE τ 2 = e2,
      (3 / 2 : ℝ) + (9 / 2 : ℝ) * τ ^ 2 = S2,
      poly1DP3 (R1.cQ2.getD 0 #[]) (R1.denom : ℝ) (normSq3 y) = v_0,
      poly1DP3 (R1.cQ2.getD 1 #[]) (R1.denom : ℝ) (normSq3 y) = v_1,
      poly1DP3 (R1.cQ2.getD 2 #[]) (R1.denom : ℝ) (normSq3 y) = v_2,
      poly1DP3 (R1.cQ2.getD 3 #[]) (R1.denom : ℝ) (normSq3 y) = v_3,
      poly1DP3 (R1.cQ2.getD 4 #[]) (R1.denom : ℝ) (normSq3 y) = v_4,
      poly1DP3 (R1.cQ2.getD 5 #[]) (R1.denom : ℝ) (normSq3 y) = v_5,
      poly1DP3 (R1.cQ2.getD 6 #[]) (R1.denom : ℝ) (normSq3 y) = v_6,
      poly1DP3 (R1.cQ2.getD 7 #[]) (R1.denom : ℝ) (normSq3 y) = v_7,
      poly1DP3 (R1.cQ2.getD 8 #[]) (R1.denom : ℝ) (normSq3 y) = v_8,
      poly1DP3 (R1.cQ2.getD 9 #[]) (R1.denom : ℝ) (normSq3 y) = v_9,
      poly1DD1_3 (R1.cQ2.getD 0 #[]) (R1.denom : ℝ) (normSq3 y) = vd1_0,
      poly1DD1_3 (R1.cQ2.getD 1 #[]) (R1.denom : ℝ) (normSq3 y) = vd1_1,
      poly1DD1_3 (R1.cQ2.getD 2 #[]) (R1.denom : ℝ) (normSq3 y) = vd1_2,
      poly1DD1_3 (R1.cQ2.getD 3 #[]) (R1.denom : ℝ) (normSq3 y) = vd1_3,
      poly1DD1_3 (R1.cQ2.getD 4 #[]) (R1.denom : ℝ) (normSq3 y) = vd1_4,
      poly1DD1_3 (R1.cQ2.getD 5 #[]) (R1.denom : ℝ) (normSq3 y) = vd1_5,
      poly1DD1_3 (R1.cQ2.getD 6 #[]) (R1.denom : ℝ) (normSq3 y) = vd1_6,
      poly1DD1_3 (R1.cQ2.getD 7 #[]) (R1.denom : ℝ) (normSq3 y) = vd1_7,
      poly1DD1_3 (R1.cQ2.getD 8 #[]) (R1.denom : ℝ) (normSq3 y) = vd1_8,
      poly1DD1_3 (R1.cQ2.getD 9 #[]) (R1.denom : ℝ) (normSq3 y) = vd1_9
    generalize y.1 = y1, y.2.1 = y2, y.2.2 = y3
    ring

private lemma regime1TotalDP_U_lt (R1 : Regime1Data3D) (h τ : ℝ) (k : Fin 3) {y : Space3}
    (hlt : normSq3 y < 1) :
    (regime1TotalDP R1 h τ k).U y =
      coord3 k y * (1 - normSq3 y) *
        (2 * (besselHw0_3 (normSq3 y) * besselF3 (normSq3 y)) +
          (h * ((regime1PA3 R1 (normSq3 y) - regime1KB3 R1 (normSq3 y)) *
            (regime1DirE τ 0 * y.1 ^ 2 + regime1DirE τ 1 * y.2.1 ^ 2 + regime1DirE τ 2 * y.2.2 ^ 2) +
            normSq3 y * regime1KB3 R1 (normSq3 y) * regime1DirE τ k) +
           h ^ 2 * regime1KG2_3 R1 τ y k)) := by
  have hpos1 : posPart3 (ellSlack3 1 1 1 y) = 1 - normSq3 y := by
    rw [ellSlack3_one]; exact posPart3_eq_self_of_nonneg (by linarith)
  unfold regime1TotalDP regime1DP1Piece3 regime1DP2Piece3 regime1KG2_3 regime1Yvec3
  dsimp only [DriftPiece3.add, DriftPiece3.smul, mkBallDriftPiece3,
    ballPoly1BilinDrift1Piece3, ballPoly1MulDrift1Piece3,
    truncEllDrift1Piece3, truncEllDrift1_3]
  rw [(besselDriftPiece3_eval k 1 1 1 y).1, ite_pos3 hlt, ite_pos3 hlt,
    hpos1, ellCoord3_one]
  have hsc : sumCoord3 (y.1 ^ 2, y.2.1 ^ 2, y.2.2 ^ 2) = normSq3 y := rfl
  rw [hsc]
  simp only [sum_fin10, vec10_0, fin10_val_0, vec10_1, fin10_val_1, vec10_2, fin10_val_2,
    vec10_3, fin10_val_3, vec10_4, fin10_val_4, vec10_5, fin10_val_5, vec10_6, fin10_val_6,
    vec10_7, fin10_val_7, vec10_8, fin10_val_8, vec10_9, fin10_val_9]
  unfold besselK0_3 affForm3
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by fin_cases k <;> simp) with rfl | rfl | rfl
  · dsimp [coord3]; ring
  · dsimp [coord3]; ring
  · dsimp [coord3]; ring

set_option maxRecDepth 16384 in
set_option maxHeartbeats 400000 in
/-- Exact zero-residual algebraic identity on `|y|² < 1` in Regime I. -/
private lemma regime1_barta_identity_lt (R1 : Regime1Data3D) (h τ : ℝ) {y : Space3}
    (hlt : normSq3 y < 1)
    (hHw_ne : regime1EvalHw R1 h τ (normSq3 y) (rayU3 y) ≠ 0) :
    let e := regime1DirE τ
    let S2 : ℝ := (3 / 2 : ℝ) + (9 / 2 : ℝ) * τ ^ 2
    let den : ℝ := (R1.denom : ℝ)
    let d1 : ℝ := (R1.delta1 : ℝ) / den
    let cq1 : ℝ := (R1.cQuad1 : ℝ) / den
    let cq2 : ℝ := (R1.cQuad2 : ℝ) / den
    let a₁ := 1 + h * e 0
    let a₂ := 1 + h * e 1
    let a₃ := 1 + h * e 2
    let c₁ := h * (ppwDelta3 + d1) * e 0 + h ^ 2 * (cq1 * ((e 0) ^ 2 - (1 / 3 : ℝ) * S2) + cq2 * S2 * e 0)
    let c₂ := h * (ppwDelta3 + d1) * e 1 + h ^ 2 * (cq1 * ((e 1) ^ 2 - (1 / 3 : ℝ) * S2) + cq2 * S2 * e 1)
    let c₃ := h * (ppwDelta3 + d1) * e 2 + h ^ 2 * (cq1 * ((e 2) ^ 2 - (1 / 3 : ℝ) * S2) + cq2 * S2 * e 2)
    let WP := regime1TotalWP R1 h τ
    let DP1 := regime1TotalDP R1 h τ 0
    let DP2 := regime1TotalDP R1 h τ 1
    let DP3 := regime1TotalDP R1 h τ 2
    ppw3dBartaPotential a₁ a₂ a₃ c₁ c₂ c₃ y -
      (Real.pi ^ 2 * WP.w y +
        (1 / 2 : ℝ) * (a₁ * WP.w11 y + a₂ * WP.w22 y + a₃ * WP.w33 y) +
        a₁ * (DP1.dU y + (DP1.U y) ^ 2 / WP.w y) +
        a₂ * (DP2.dU y + (DP2.U y) ^ 2 / WP.w y) +
        a₃ * (DP3.dU y + (DP3.U y) ^ 2 / WP.w y)) =
      h ^ 2 * regime1EvalNum R1 h τ (normSq3 y) (rayU3 y) /
        regime1EvalHw R1 h τ (normSq3 y) (rayU3 y) := by
  dsimp only
  have hu_ne : 1 - normSq3 y ≠ 0 := ne_of_gt (by linarith)
  have hHw0_ne : besselHw0_3 (normSq3 y) ≠ 0 := ne_of_gt (besselHw0_3_pos hlt)
  rw [ppw3dBartaPotential_lt_one _ _ _ _ _ _ hlt, regime1TotalWP_w_lt R1 h τ hlt]
  have hiso := besselW0_3_eq_isotropic_barta hlt
  have hK0_eq : 4 * normSq3 y * (besselK0_3 (normSq3 y)) ^ 2 / besselHw0_3 (normSq3 y) =
      4 * normSq3 y * besselHw0_3 (normSq3 y) * (besselF3 (normSq3 y)) ^ 2 := by
    unfold besselK0_3; field_simp [hHw0_ne]
  rw [hK0_eq] at hiso
  rw [hiso]
  have hHw_def :
      regime1EvalHw R1 h τ (normSq3 y) (rayU3 y) =
        besselHw0_3 (normSq3 y) +
        h * (poly1DP3 R1.cP1 (R1.denom : ℝ) (normSq3 y) *
          (regime1DirE τ 0 * y.1 ^ 2 + regime1DirE τ 1 * y.2.1 ^ 2 + regime1DirE τ 2 * y.2.2 ^ 2)) +
        h ^ 2 * regime1Hw2_3 R1 τ y := by
    unfold regime1EvalHw regime1Hw2_3
    rw [regime1_ray_Yvec_eq y]
    dsimp only [regime1Yvec3]
    simp only [vec3_0, vec3_1, vec3_2]
  rw [regime1TotalDP_U_lt R1 h τ 0 hlt,
      regime1TotalDP_U_lt R1 h τ 1 hlt,
      regime1TotalDP_U_lt R1 h τ 2 hlt,
      regime1_quot_axis_decomp hu_ne hHw_ne hHw_def,
      regime1_quot_axis_decomp hu_ne hHw_ne hHw_def,
      regime1_quot_axis_decomp hu_ne hHw_ne hHw_def]
  rw [hHw_def] at hHw_ne ⊢
  -- Unfold `regime1EvalNum` and rewrite `![t * u.1, ...]` to `regime1Yvec3 y` BEFORE expanding sums!
  unfold regime1EvalNum
  rw [regime1_ray_Yvec_eq y]
  -- Now fold `Hw2`, `KG2_yk`, `accG`, and `P_w2` to our helper defs by `change` / `rfl`!
  have hHw_rhs :
      besselHw0_3 (normSq3 y) +
        h * (poly1DP3 R1.cP1 (R1.denom : ℝ) (normSq3 y) *
          (regime1DirE τ 0 * regime1Yvec3 y 0 + regime1DirE τ 1 * regime1Yvec3 y 1 +
           regime1DirE τ 2 * regime1Yvec3 y 2)) +
        h ^ 2 * regime1Hw2_3 R1 τ y =
      besselHw0_3 (normSq3 y) +
        h * (poly1DP3 R1.cP1 (R1.denom : ℝ) (normSq3 y) *
          (regime1DirE τ 0 * y.1 ^ 2 + regime1DirE τ 1 * y.2.1 ^ 2 + regime1DirE τ 2 * y.2.2 ^ 2)) +
        h ^ 2 * regime1Hw2_3 R1 τ y := rfl
  -- Evaluate `WP.wkk` and `DP.dU` down to `regime1WP2Piece3` and `regime1DP2Piece3`
  obtain ⟨hwp2_0, hwp2_1, hwp2_2⟩ := regime1WP2Piece3_eval_lt R1 τ hlt
  unfold regime1TotalWP regime1TotalDP
  simp only [wp_add_w11, wp_add_w22, wp_add_w33, wp_smul_w11, wp_smul_w22, wp_smul_w33,
    dp_add_dU, dp_smul_dU]
  rw [(besselWeightPiece3_eval 1 1 1 y).2.1, (besselWeightPiece3_eval 1 1 1 y).2.2.1,
      (besselWeightPiece3_eval 1 1 1 y).2.2.2,
      (besselDriftPiece3_eval 0 1 1 1 y).2,
      (besselDriftPiece3_eval 1 1 1 1 y).2,
      (besselDriftPiece3_eval 2 1 1 1 y).2,
      ballPoly1BilinWeightSqPiece3_w11_lt _ _ _ _ _ _ _ _ _ _ hlt,
      ballPoly1BilinWeightSqPiece3_w22_lt _ _ _ _ _ _ _ _ _ _ hlt,
      ballPoly1BilinWeightSqPiece3_w33_lt _ _ _ _ _ _ _ _ _ _ hlt,
      regime1DP1Piece3_dU_lt _ _ _ 0 hlt,
      regime1DP1Piece3_dU_lt _ _ _ 1 hlt,
      regime1DP1Piece3_dU_lt _ _ _ 2 hlt,
      hwp2_0, hwp2_1, hwp2_2,
      regime1DP2Piece3_dU_lt R1 τ 0 hlt,
      regime1DP2Piece3_dU_lt R1 τ 1 hlt,
      regime1DP2Piece3_dU_lt R1 τ 2 hlt,
      show coord3 0 y = y.1 from rfl,
      show coord3 1 y = y.2.1 from rfl,
      show coord3 2 y = y.2.2 from rfl]
  simp only [hlt, ↓reduceIte]
  -- Fold the 4 O(h²) sums inside `regime1EvalNum` to `regime1Hw2_3`, `regime1WP2Axis_3`, `regime1AccG_3`, `regime1KG2_3`!
  change _ =
    h ^ 2 *
      ((besselHw0_3 (normSq3 y) +
          h * (poly1DP3 R1.cP1 (R1.denom : ℝ) (normSq3 y) *
            (regime1DirE τ 0 * y.1 ^ 2 + regime1DirE τ 1 * y.2.1 ^ 2 + regime1DirE τ 2 * y.2.2 ^ 2)) +
          h ^ 2 * regime1Hw2_3 R1 τ y) *
        (let den := (R1.denom : ℝ)
         let t := normSq3 y
         let um := 1 - t
         let u2 := um ^ 2
         let Y := regime1Yvec3 y
         let e := regime1DirE τ
         let a : Fin 3 → ℝ := fun k => 1 + h * e k
         let Sigma2 : ℝ := (3 / 2 : ℝ) + (9 / 2 : ℝ) * τ ^ 2
         let H_poly : ℝ := e 0 * Y 0 + e 1 * Y 1 + e 2 * Y 2
         let Q_poly : ℝ := (e 0) ^ 2 * Y 0 + (e 1) ^ 2 * Y 1 + (e 2) ^ 2 * Y 2
         let P1 := poly1DP3 R1.cP1 den t
         let P1d := poly1DD1_3 R1.cP1 den t
         let P1dd := poly1DD2_3 R1.cP1 den t
         let Hw1 : ℝ := P1 * H_poly
         let Hw2 : ℝ := regime1Hw2_3 R1 τ y
         let cq1 : ℝ := (R1.cQuad1 : ℝ) / den
         let cq2 : ℝ := (R1.cQuad2 : ℝ) / den
         let W2 : ℝ := (besselP3 t) ^ 2 *
           (cq1 * (Q_poly - (1 / 3 : ℝ) * t * Sigma2) + cq2 * (Sigma2 * H_poly))
         let P_pi2 : ℝ := Real.pi ^ 2 * u2 * Hw2
         let g1 := u2 * P1
         let g1p := -2 * um * P1 + u2 * P1d
         let g1pp := 2 * P1 - 4 * um * P1d + u2 * P1dd
         let P_w1_aniso : ℝ := ∑ k : Fin 3,
           (1 / 2 : ℝ) * e k *
             (2 * g1p * H_poly + 4 * g1pp * Y k * H_poly + 8 * g1p * e k * Y k + 2 * g1 * e k)
         let P_w2 : ℝ := ∑ k : Fin 3, (1 / 2 : ℝ) * a k * regime1WP2Axis_3 R1 τ y k
         let PA := regime1PA3 R1 t
         let A := regime1A3 R1 t
         let Ap := regime1AD1_3 R1 t
         let B := regime1B3 R1 t
         let Bp := deriv (regime1B3 R1) t
         let KB := regime1KB3 R1 t
         let P_dG1_aniso : ℝ := ∑ k : Fin 3,
           e k * ((A - B) * H_poly + t * B * e k +
             2 * Y k * ((Ap - Bp) * H_poly + (A + t * Bp) * e k))
         let F := besselF3 t
         let KG1_yk : Fin 3 → ℝ := fun k => (PA - KB) * H_poly + t * KB * e k
         let P_dG2 : ℝ := ∑ k : Fin 3, a k * regime1AccG_3 R1 τ y k
         let P_quot_lin : ℝ := ∑ k : Fin 3,
           (4 * F * e k * Y k * (KG1_yk k - F * Hw1) + 4 * F * a k * Y k * (regime1KG2_3 R1 τ y k - F * Hw2))
         W2 - (P_pi2 + P_w1_aniso + P_w2 + P_dG1_aniso + P_dG2 + P_quot_lin)) -
        (∑ k : Fin 3,
          (1 + h * regime1DirE τ k) * regime1Yvec3 y k *
            (((regime1PA3 R1 (normSq3 y) - regime1KB3 R1 (normSq3 y)) *
                (regime1DirE τ 0 * regime1Yvec3 y 0 + regime1DirE τ 1 * regime1Yvec3 y 1 +
                 regime1DirE τ 2 * regime1Yvec3 y 2) +
                normSq3 y * regime1KB3 R1 (normSq3 y) * regime1DirE τ k -
              2 * besselF3 (normSq3 y) *
                (poly1DP3 R1.cP1 (R1.denom : ℝ) (normSq3 y) *
                  (regime1DirE τ 0 * regime1Yvec3 y 0 + regime1DirE τ 1 * regime1Yvec3 y 1 +
                   regime1DirE τ 2 * regime1Yvec3 y 2))) +
             h * (regime1KG2_3 R1 τ y k - 2 * besselF3 (normSq3 y) * regime1Hw2_3 R1 τ y)) ^ 2)) /
      (besselHw0_3 (normSq3 y) +
        h * (poly1DP3 R1.cP1 (R1.denom : ℝ) (normSq3 y) *
          (regime1DirE τ 0 * y.1 ^ 2 + regime1DirE τ 1 * y.2.1 ^ 2 + regime1DirE τ 2 * y.2.2 ^ 2)) +
        h ^ 2 * regime1Hw2_3 R1 τ y)
  dsimp only
  generalize hHw_gen :
    besselHw0_3 (normSq3 y) +
      h * (poly1DP3 R1.cP1 (R1.denom : ℝ) (normSq3 y) *
        (regime1DirE τ 0 * y.1 ^ 2 + regime1DirE τ 1 * y.2.1 ^ 2 + regime1DirE τ 2 * y.2.2 ^ 2)) +
      h ^ 2 * regime1Hw2_3 R1 τ y = Hw_v at hHw_ne ⊢
  have hsplit : ∀ (Lin Pq : ℝ), h ^ 2 * (Hw_v * Lin - Pq) / Hw_v = h ^ 2 * Lin - h ^ 2 * Pq / Hw_v := by
    intro Lin Pq; field_simp [hHw_ne]
  rw [hsplit]
  simp only [div_eq_mul_inv]
  generalize Hw_v⁻¹ = v_Hw_inv
  rw [← hHw_gen]
  simp only [sum_fin3, regime1Yvec3, vec3_0, vec3_1, vec3_2]
  generalize
    regime1Hw2_3 R1 τ y = v_Hw2,
    regime1WP2Axis_3 R1 τ y 0 = v_Pw2_0,
    regime1WP2Axis_3 R1 τ y 1 = v_Pw2_1,
    regime1WP2Axis_3 R1 τ y 2 = v_Pw2_2,
    regime1AccG_3 R1 τ y 0 = v_accG_0,
    regime1AccG_3 R1 τ y 1 = v_accG_1,
    regime1AccG_3 R1 τ y 2 = v_accG_2,
    regime1KG2_3 R1 τ y 0 = v_KG2_0,
    regime1KG2_3 R1 τ y 1 = v_KG2_1,
    regime1KG2_3 R1 τ y 2 = v_KG2_2,
    deriv (regime1B3 R1) (normSq3 y) = v_Bp
  unfold besselU0_3 besselK0_3 regime1A3 regime1AD1_3 regime1PA3 regime1PAD1_3
    regime1B3 besselB0_3 besselBd1_3 regime1BAdd3 besselS0_3
  rw [regime1DirE_0, regime1DirE_1, regime1DirE_2]
  simp only [div_eq_mul_inv]
  generalize
    besselW0_3 (normSq3 y) = v_W0,
    besselHw0_3 (normSq3 y) = v_Hw0,
    besselP3 (normSq3 y) = v_P,
    besselPD1_3 (normSq3 y) = v_Pd1,
    besselGp3 (normSq3 y) = v_Gp,
    besselGpp3 (normSq3 y) = v_Gpp,
    besselF3 (normSq3 y) = v_F,
    besselU0D1_3 (normSq3 y) = v_U0d1,
    regime1KB3 R1 (normSq3 y) = v_KB,
    poly1DP3 R1.cP1 (R1.denom : ℝ) (normSq3 y) = v_P1,
    poly1DD1_3 R1.cP1 (R1.denom : ℝ) (normSq3 y) = v_P1d1,
    poly1DD2_3 R1.cP1 (R1.denom : ℝ) (normSq3 y) = v_P1d2,
    poly1DP3 R1.cPAs (R1.denom : ℝ) (normSq3 y) = v_cPAs,
    poly1DD1_3 R1.cPAs (R1.denom : ℝ) (normSq3 y) = v_cPAsd1
  generalize
    (R1.denom : ℝ)⁻¹ = v_den_inv,
    (R1.delta1 : ℝ) = v_d1,
    (R1.cQuad1 : ℝ) = v_cq1,
    (R1.cQuad2 : ℝ) = v_cq2,

    Real.pi = v_pi,
    ppwDelta3 = v_Delta
  have ht_sum : normSq3 y = y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2 := rfl
  rw [ht_sum]
  generalize y.1 ^ 2 = Y1, y.2.1 ^ 2 = Y2, y.2.2 ^ 2 = Y3
  ring


private lemma regime1_exterior_potential_nonneg
    {h τ d1 cq1 cq2 : ℝ}
    (hh_pos : 0 < h) (hh_le : h ≤ 1 / 8) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hd1_val : d1 = 139211 / 1048576)
    (hcq1_val : cq1 = 551262 / 1048576)
    (hcq2_val : cq2 = -13348 / 1048576)
    {y : Space3} (hge : 1 ≤ normSq3 y) :
    let e := regime1DirE τ
    let S2 : ℝ := (3 / 2 : ℝ) + (9 / 2 : ℝ) * τ ^ 2
    let a₁ := 1 + h * e 0
    let a₂ := 1 + h * e 1
    let a₃ := 1 + h * e 2
    let c₁ := h * (ppwDelta3 + d1) * e 0 + h ^ 2 * (cq1 * ((e 0) ^ 2 - (1 / 3 : ℝ) * S2) + cq2 * S2 * e 0)
    let c₂ := h * (ppwDelta3 + d1) * e 1 + h ^ 2 * (cq1 * ((e 1) ^ 2 - (1 / 3 : ℝ) * S2) + cq2 * S2 * e 1)
    let c₃ := h * (ppwDelta3 + d1) * e 2 + h ^ 2 * (cq1 * ((e 2) ^ 2 - (1 / 3 : ℝ) * S2) + cq2 * S2 * e 2)
    0 ≤ ppw3dBartaPotential a₁ a₂ a₃ c₁ c₂ c₃ y := by
  intro e S2 a₁ a₂ a₃ c₁ c₂ c₃
  unfold ppw3dBartaPotential
  dsimp only
  rw [ite_neg3 (not_lt.mpr hge)]
  have ht_pos : 0 < normSq3 y := lt_of_lt_of_le zero_lt_one hge
  have hinv_nn : 0 ≤ 1 / normSq3 y := by positivity
  have hinv_le1 : 1 / normSq3 y ≤ 1 := div_le_one_of_le₀ hge ht_pos.le
  have hΔ := ppwDelta3_gt_1032
  have hτ2_nn : 0 ≤ τ ^ 2 := sq_nonneg τ
  have hτ2_le1 : τ ^ 2 ≤ 1 := by
    have h1 : 0 ≤ (1 - τ) * (1 + τ) := mul_nonneg (by linarith) (by linarith)
    linarith [show (1 - τ) * (1 + τ) = 1 - τ ^ 2 by ring]
  have hS2_lo : (3 / 2 : ℝ) ≤ S2 := by change (3 / 2 : ℝ) ≤ (3 / 2 : ℝ) + (9 / 2 : ℝ) * τ ^ 2; linarith
  have hS2_hi : S2 ≤ 6 := by change (3 / 2 : ℝ) + (9 / 2 : ℝ) * τ ^ 2 ≤ 6; linarith
  have hh2_nn : 0 ≤ h ^ 2 := sq_nonneg h
  have hh2_le : h ^ 2 ≤ 1 / 64 := by
    have h1 : 0 ≤ (1 / 8 - h) * (1 / 8 + h) := mul_nonneg (by linarith) (by linarith)
    linarith [show (1 / 8 - h) * (1 / 8 + h) = 1 / 64 - h ^ 2 by ring]
  have h_ek_c : ∀ ek : ℝ, -1 ≤ ek → ek ≤ 2 →
      -(1 / 8 : ℝ) * ppwDelta3 - 1 ≤
        h * (ppwDelta3 + d1) * ek + h ^ 2 * (cq1 * (ek ^ 2 - (1 / 3 : ℝ) * S2) + cq2 * S2 * ek) := by
    intro ek hek_lo hek_hi
    have hlin1 : -(1 / 8 : ℝ) * (ppwDelta3 + d1) ≤ h * (ppwDelta3 + d1) * ek := by
      have hp_d : 0 < ppwDelta3 + d1 := by rw [hd1_val]; linarith
      have h_a : 0 ≤ h * (ppwDelta3 + d1) * (ek + 1) :=
        mul_nonneg (mul_nonneg hh_pos.le hp_d.le) (by linarith)
      have h_b : 0 ≤ (1 / 8 - h) * (ppwDelta3 + d1) :=
        mul_nonneg (by linarith) hp_d.le
      linarith
    have hS2_ek : S2 * ek ≤ 12 := by
      have h_a : 0 ≤ S2 * (2 - ek) := mul_nonneg (by linarith) (by linarith)
      linarith
    have hq_br : -3 ≤ cq1 * (ek ^ 2 - (1 / 3 : ℝ) * S2) + cq2 * S2 * ek := by
      rw [hcq1_val, hcq2_val]
      linarith [sq_nonneg ek]
    have hq_h2 : -(3 / 64 : ℝ) ≤ h ^ 2 * (cq1 * (ek ^ 2 - (1 / 3 : ℝ) * S2) + cq2 * S2 * ek) := by
      have h1 : 0 ≤ h ^ 2 * (cq1 * (ek ^ 2 - (1 / 3 : ℝ) * S2) + cq2 * S2 * ek + 3) :=
        mul_nonneg hh2_nn (by linarith)
      linarith
    have hd1_le : (1 / 8 : ℝ) * d1 ≤ 1 / 8 := by rw [hd1_val]; norm_num
    linarith
  have he0_val : e 0 = -1 := regime1DirE_0 τ
  have he1_lo : -1 ≤ e 1 := by change -1 ≤ regime1DirE τ 1; rw [regime1DirE_1]; linarith
  have he1_hi : e 1 ≤ 2 := by change regime1DirE τ 1 ≤ 2; rw [regime1DirE_1]; linarith
  have he2_lo : 0 ≤ e 2 := by change 0 ≤ regime1DirE τ 2; rw [regime1DirE_2]; linarith
  have he2_hi : e 2 ≤ 7 / 2 := by change regime1DirE τ 2 ≤ 7 / 2; rw [regime1DirE_2]; linarith
  --Wait: for `e 2 = 1/2 + 3*τ ∈ [1/2, 7/2]`, `e 2 ≥ 0` so `c₃` is bounded even more easily!
  have hc3_direct : -(1 / 8 : ℝ) * ppwDelta3 - 1 ≤ c₃ := by
    change -(1 / 8 : ℝ) * ppwDelta3 - 1 ≤
      h * (ppwDelta3 + d1) * e 2 + h ^ 2 * (cq1 * ((e 2) ^ 2 - (1 / 3 : ℝ) * S2) + cq2 * S2 * e 2)
    have hp_d : 0 ≤ h * (ppwDelta3 + d1) * e 2 :=
      mul_nonneg (mul_nonneg hh_pos.le (by rw [hd1_val]; linarith)) he2_lo
    have hS2_e2 : S2 * e 2 ≤ 21 := by
      have h_a : 0 ≤ S2 * (7 / 2 - e 2) := mul_nonneg (by linarith) (by linarith)
      linarith
    have hq_br : -3 ≤ cq1 * ((e 2) ^ 2 - (1 / 3 : ℝ) * S2) + cq2 * S2 * e 2 := by
      rw [hcq1_val, hcq2_val]; linarith [sq_nonneg (e 2)]
    have hq_h2 : -(3 / 64 : ℝ) ≤ h ^ 2 * (cq1 * ((e 2) ^ 2 - (1 / 3 : ℝ) * S2) + cq2 * S2 * e 2) := by
      have h1 : 0 ≤ h ^ 2 * (cq1 * ((e 2) ^ 2 - (1 / 3 : ℝ) * S2) + cq2 * S2 * e 2 + 3) :=
        mul_nonneg hh2_nn (by linarith)
      linarith
    linarith
  have ha1_m : -(1 / 8 : ℝ) ≤ a₁ - 1 := by change -(1 / 8 : ℝ) ≤ 1 + h * e 0 - 1; rw [he0_val]; linarith
  have ha2_m : -(1 / 8 : ℝ) ≤ a₂ - 1 := by
    change -(1 / 8 : ℝ) ≤ 1 + h * e 1 - 1
    have h1 : 0 ≤ h * (e 1 + 1) := mul_nonneg hh_pos.le (by linarith)
    linarith
  have ha3_m : -(1 / 8 : ℝ) ≤ a₃ - 1 := by
    change -(1 / 8 : ℝ) ≤ 1 + h * e 2 - 1
    have h1 : 0 ≤ h * e 2 := mul_nonneg hh_pos.le he2_lo
    linarith
  have hc1_lo : -(1 / 8 : ℝ) * ppwDelta3 - 1 ≤ c₁ :=
    h_ek_c (e 0) (by linarith) (by linarith)
  have hc2_lo : -(1 / 8 : ℝ) * ppwDelta3 - 1 ≤ c₂ :=
    h_ek_c (e 1) he1_lo he1_hi
  have hc3_lo : -(1 / 8 : ℝ) * ppwDelta3 - 1 ≤ c₃ := hc3_direct
  have hq_a : -(1 / 8 : ℝ) * normSq3 y ≤
      (a₁ - 1) * y.1 ^ 2 + (a₂ - 1) * y.2.1 ^ 2 + (a₃ - 1) * y.2.2 ^ 2 := by
    unfold normSq3
    have p1 := mul_le_mul_of_nonneg_right ha1_m (sq_nonneg y.1)
    have p2 := mul_le_mul_of_nonneg_right ha2_m (sq_nonneg y.2.1)
    have p3 := mul_le_mul_of_nonneg_right ha3_m (sq_nonneg y.2.2)
    linarith
  have hq_c : (-(1 / 8 : ℝ) * ppwDelta3 - 1) * normSq3 y ≤
      c₁ * y.1 ^ 2 + c₂ * y.2.1 ^ 2 + c₃ * y.2.2 ^ 2 := by
    unfold normSq3
    have p1 := mul_le_mul_of_nonneg_right hc1_lo (sq_nonneg y.1)
    have p2 := mul_le_mul_of_nonneg_right hc2_lo (sq_nonneg y.2.1)
    have p3 := mul_le_mul_of_nonneg_right hc3_lo (sq_nonneg y.2.2)
    linarith
  have h1 : -(1 / 8 : ℝ) * (1 / normSq3 y) ≤
      ((a₁ - 1) * y.1 ^ 2 + (a₂ - 1) * y.2.1 ^ 2 + (a₃ - 1) * y.2.2 ^ 2) * (1 / normSq3 y) ^ 2 := by
    calc
      -(1 / 8 : ℝ) * (1 / normSq3 y) = (-(1 / 8 : ℝ) * normSq3 y) * (1 / normSq3 y) ^ 2 := by
        field_simp [ht_pos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right hq_a (sq_nonneg _)
  have h2 : -(1 / 8 : ℝ) * ppwDelta3 - 1 ≤
      (c₁ * y.1 ^ 2 + c₂ * y.2.1 ^ 2 + c₃ * y.2.2 ^ 2) * (1 / normSq3 y) := by
    calc
      -(1 / 8 : ℝ) * ppwDelta3 - 1 = ((-(1 / 8 : ℝ) * ppwDelta3 - 1) * normSq3 y) * (1 / normSq3 y) := by
        field_simp [ht_pos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right hq_c hinv_nn
  linarith

private lemma regime1_barta_witness3
    (hCertR1 : Regime1CornerCert3D certRegime1)
    {h τ : ℝ} (hh_pos : 0 < h) (hh_le : h ≤ 1 / 8) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    let e := regime1DirE τ
    let a₁ := 1 + h * e 0
    let a₂ := 1 + h * e 1
    let a₃ := 1 + h * e 2
    ∃ (R₁ R₂ R₃ c₁ c₂ c₃ : ℝ) (W : AnisotropicBartaWitness3 R₁ R₂ R₃),
      c₁ + c₂ + c₃ = 0 ∧
      ∀ y : Space3, y ∉ bartaSurfaceSet3 R₁ R₂ R₃ →
        0 ≤ ppw3dBartaPotential a₁ a₂ a₃ c₁ c₂ c₃ y - ppw3dBartaOp a₁ a₂ a₃ W y := by
  dsimp only
  obtain ⟨hh1_num, hh1_den, _, hR1_pos⟩ := hCertR1
  have hh_mem : h ∈ Icc (0 : ℝ) ((certRegime1.h1Num : ℝ) / (certRegime1.h1Den : ℝ)) := by
    rw [hh1_num, hh1_den]; norm_num; exact ⟨hh_pos.le, hh_le⟩
  have hτ_mem : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ0, hτ1⟩
  let e := regime1DirE τ
  let S2 : ℝ := (3 / 2 : ℝ) + (9 / 2 : ℝ) * τ ^ 2
  let den : ℝ := (certRegime1.denom : ℝ)
  let d1 : ℝ := (certRegime1.delta1 : ℝ) / den
  let cq1 : ℝ := (certRegime1.cQuad1 : ℝ) / den
  let cq2 : ℝ := (certRegime1.cQuad2 : ℝ) / den
  let a₁ := 1 + h * e 0
  let a₂ := 1 + h * e 1
  let a₃ := 1 + h * e 2
  have ha₁ : 0 < a₁ := by
    change 0 < 1 + h * regime1DirE τ 0; rw [regime1DirE_0]; linarith
  have ha₂ : 0 < a₂ := by
    change 0 < 1 + h * regime1DirE τ 1; rw [regime1DirE_1]
    have h1 : 0 ≤ h * ((1 / 2 - (3 / 2 : ℝ) * τ) + 1) := mul_nonneg hh_pos.le (by linarith)
    linarith
  have ha₃ : 0 < a₃ := by
    change 0 < 1 + h * regime1DirE τ 2; rw [regime1DirE_2]
    have h1 : 0 ≤ h * (1 / 2 + 3 * τ) := mul_nonneg hh_pos.le (by linarith)
    linarith
  let c₁ : ℝ := h * (ppwDelta3 + d1) * e 0 + h ^ 2 * (cq1 * ((e 0) ^ 2 - (1 / 3 : ℝ) * S2) + cq2 * S2 * e 0)
  let c₂ : ℝ := h * (ppwDelta3 + d1) * e 1 + h ^ 2 * (cq1 * ((e 1) ^ 2 - (1 / 3 : ℝ) * S2) + cq2 * S2 * e 1)
  let c₃ : ℝ := h * (ppwDelta3 + d1) * e 2 + h ^ 2 * (cq1 * ((e 2) ^ 2 - (1 / 3 : ℝ) * S2) + cq2 * S2 * e 2)
  have hc_sum : c₁ + c₂ + c₃ = 0 := by
    dsimp [c₁, c₂, c₃, e, S2]
    rw [regime1DirE_0, regime1DirE_1, regime1DirE_2]
    ring
  have hw_nn : ∀ y, 0 ≤ (regime1TotalWP certRegime1 h τ).w y := by
    intro y
    rcases lt_or_ge (normSq3 y) 1 with hlt | hge
    · rw [regime1TotalWP_w_lt certRegime1 h τ hlt]
      exact mul_nonneg (sq_nonneg _)
        (hR1_pos h hh_mem τ hτ_mem (normSq3 y) ⟨normSq3_nonneg y, hlt⟩
          (rayU3 y) (isSimplex3_rayU3 y)).1.le
    · rw [(regime1TotalWP_ge certRegime1 h τ hge).1]
  have hge_of_w0 : ∀ y, (regime1TotalWP certRegime1 h τ).w y = 0 → 1 ≤ normSq3 y := by
    intro y hw0
    by_contra hlt; push Not at hlt
    have hHw := (hR1_pos h hh_mem τ hτ_mem (normSq3 y) ⟨normSq3_nonneg y, hlt⟩
      (rayU3 y) (isSimplex3_rayU3 y)).1
    have hpos : 0 < (regime1TotalWP certRegime1 h τ).w y := by
      rw [regime1TotalWP_w_lt certRegime1 h τ hlt]
      exact mul_pos (sq_pos_of_pos (by linarith)) hHw
    linarith
  have hU0 : ∀ y, (regime1TotalWP certRegime1 h τ).w y = 0 →
      (regime1TotalDP certRegime1 h τ 0).U y = 0 ∧
      (regime1TotalDP certRegime1 h τ 1).U y = 0 ∧
      (regime1TotalDP certRegime1 h τ 2).U y = 0 := by
    intro y hw0
    have hge := hge_of_w0 y hw0
    exact ⟨(regime1TotalDP_ge certRegime1 h τ 0 hge).1,
           (regime1TotalDP_ge certRegime1 h τ 1 hge).1,
           (regime1TotalDP_ge certRegime1 h τ 2 hge).1⟩
  have hpt_pos : ∀ y : Space3, 0 < (regime1TotalWP certRegime1 h τ).w y →
      0 ≤ ppw3dBartaPotential a₁ a₂ a₃ c₁ c₂ c₃ y -
        (Real.pi ^ 2 * (regime1TotalWP certRegime1 h τ).w y +
          (1 / 2 : ℝ) * (a₁ * (regime1TotalWP certRegime1 h τ).w11 y +
            a₂ * (regime1TotalWP certRegime1 h τ).w22 y +
            a₃ * (regime1TotalWP certRegime1 h τ).w33 y) +
          a₁ * ((regime1TotalDP certRegime1 h τ 0).dU y +
            ((regime1TotalDP certRegime1 h τ 0).U y) ^ 2 / (regime1TotalWP certRegime1 h τ).w y) +
          a₂ * ((regime1TotalDP certRegime1 h τ 1).dU y +
            ((regime1TotalDP certRegime1 h τ 1).U y) ^ 2 / (regime1TotalWP certRegime1 h τ).w y) +
          a₃ * ((regime1TotalDP certRegime1 h τ 2).dU y +
            ((regime1TotalDP certRegime1 h τ 2).U y) ^ 2 / (regime1TotalWP certRegime1 h τ).w y)) := by
    intro y hw_pos
    have hlt : normSq3 y < 1 := by
      by_contra hge
      linarith [(regime1TotalWP_ge certRegime1 h τ (not_lt.mp hge)).1]
    obtain ⟨hHw_pos, hNum_pos⟩ :=
      hR1_pos h hh_mem τ hτ_mem (normSq3 y) ⟨normSq3_nonneg y, hlt⟩ (rayU3 y) (isSimplex3_rayU3 y)
    rw [regime1_barta_identity_lt certRegime1 h τ hlt hHw_pos.ne']
    exact div_nonneg (mul_nonneg (sq_nonneg h) hNum_pos.le) hHw_pos.le
  have hden_eq : certRegime1.denom = 1048576 := rfl
  have hd1_eq : certRegime1.delta1 = 139211 := rfl
  have hcq1_eq : certRegime1.cQuad1 = 551262 := rfl
  have hcq2_eq : certRegime1.cQuad2 = -13348 := rfl
  have hd1_val : d1 = 139211 / 1048576 := by dsimp only [d1, den]; rw [hd1_eq, hden_eq]; norm_num
  have hcq1_val : cq1 = 551262 / 1048576 := by dsimp only [cq1, den]; rw [hcq1_eq, hden_eq]; norm_num
  have hcq2_val : cq2 = -13348 / 1048576 := by dsimp only [cq2, den]; rw [hcq2_eq, hden_eq]; norm_num
  obtain ⟨W, hW⟩ := barta_deficit_nonneg_of_pieces ha₁ ha₂ ha₃ c₁ c₂ c₃
    zero_lt_one zero_lt_one zero_lt_one (regime1TotalWP certRegime1 h τ)
    (regime1TotalDP certRegime1 h τ 0) (regime1TotalDP certRegime1 h τ 1)
    (regime1TotalDP certRegime1 h τ 2) hw_nn hU0 hpt_pos
    (fun y _ hw0 => by
      have hge := hge_of_w0 y hw0
      obtain ⟨_, hw11, hw22, hw33⟩ := regime1TotalWP_ge certRegime1 h τ hge
      exact ⟨hw11, hw22, hw33,
             (regime1TotalDP_ge certRegime1 h τ 0 hge).2,
             (regime1TotalDP_ge certRegime1 h τ 1 hge).2,
             (regime1TotalDP_ge certRegime1 h τ 2 hge).2,
             regime1_exterior_potential_nonneg hh_pos hh_le hτ0 hτ1 hd1_val hcq1_val hcq2_val hge⟩)
  exact ⟨1, 1, 1, c₁, c₂, c₃, W, hc_sum, hW⟩

/-! ## 4. Polymorphic Unit-Ball and Outer-Ellipsoid Trapezoid Triangle Witnesses -/

private lemma triA_bounds_and_sum {T : TriCertData3D} (hd : 0 < T.pqDenom)
    (hverts : ∀ vi : Fin 3,
      0 ≤ (triVert T vi).1 ∧ 0 ≤ (triVert T vi).2 ∧
      (triVert T vi).1 + (triVert T vi).2 ≤ T.pqDenom)
    (vi : Fin 3) :
    (∀ k : Fin 3, 0 ≤ triA T vi k ∧ triA T vi k ≤ 3) ∧
    triA T vi 0 + triA T vi 1 + triA T vi 2 = 3 := by
  obtain ⟨hp_i, hq_i, hpq_i⟩ := hverts vi
  have hd_r : (0 : ℝ) < (T.pqDenom : ℝ) := by exact_mod_cast hd
  have hp : (0 : ℝ) ≤ ((triVert T vi).1 : ℝ) := by exact_mod_cast hp_i
  have hq : (0 : ℝ) ≤ ((triVert T vi).2 : ℝ) := by exact_mod_cast hq_i
  have hpq : ((triVert T vi).1 : ℝ) + ((triVert T vi).2 : ℝ) ≤ (T.pqDenom : ℝ) := by
    exact_mod_cast hpq_i
  refine ⟨fun k => ?_, ?_⟩
  · fin_cases k
    · change 0 ≤ ((T.pqDenom - (triVert T vi).1 - (triVert T vi).2 : ℤ) : ℝ) / (T.pqDenom : ℝ) ∧
        ((T.pqDenom - (triVert T vi).1 - (triVert T vi).2 : ℤ) : ℝ) / (T.pqDenom : ℝ) ≤ 3
      push_cast
      exact ⟨div_nonneg (by linarith) hd_r.le, (div_le_iff₀ hd_r).mpr (by linarith)⟩
    · change 0 ≤ ((2 * T.pqDenom + (triVert T vi).1 - 2 * (triVert T vi).2 : ℤ) : ℝ) / (2 * (T.pqDenom : ℝ)) ∧
        ((2 * T.pqDenom + (triVert T vi).1 - 2 * (triVert T vi).2 : ℤ) : ℝ) / (2 * (T.pqDenom : ℝ)) ≤ 3
      push_cast
      have h2d : (0 : ℝ) < 2 * (T.pqDenom : ℝ) := by linarith
      exact ⟨div_nonneg (by linarith) h2d.le, (div_le_iff₀ h2d).mpr (by linarith)⟩
    · change 0 ≤ ((2 * T.pqDenom + (triVert T vi).1 + 4 * (triVert T vi).2 : ℤ) : ℝ) / (2 * (T.pqDenom : ℝ)) ∧
        ((2 * T.pqDenom + (triVert T vi).1 + 4 * (triVert T vi).2 : ℤ) : ℝ) / (2 * (T.pqDenom : ℝ)) ≤ 3
      push_cast
      have h2d : (0 : ℝ) < 2 * (T.pqDenom : ℝ) := by linarith
      exact ⟨div_nonneg (by linarith) h2d.le, (div_le_iff₀ h2d).mpr (by linarith)⟩
  · change ((T.pqDenom - (triVert T vi).1 - (triVert T vi).2 : ℤ) : ℝ) / (T.pqDenom : ℝ) +
      ((2 * T.pqDenom + (triVert T vi).1 - 2 * (triVert T vi).2 : ℤ) : ℝ) / (2 * (T.pqDenom : ℝ)) +
      ((2 * T.pqDenom + (triVert T vi).1 + 4 * (triVert T vi).2 : ℤ) : ℝ) / (2 * (T.pqDenom : ℝ)) = 3
    push_cast
    field_simp [hd_r.ne']
    ring

private lemma triC_sum_zero (T : TriCertData3D) (vi : Fin 3) :
    triC T vi 0 + triC T vi 1 + triC T vi 2 = 0 := by
  change ((triG T vi).1 : ℝ) / (T.denom : ℝ) + ((triG T vi).2 : ℝ) / (T.denom : ℝ) +
    -(((triG T vi).1 : ℝ) / (T.denom : ℝ) + ((triG T vi).2 : ℝ) / (T.denom : ℝ)) = 0
  ring

private lemma ppw3dBartaPotential_barycentric (T : TriCertData3D)
    {θ₀ θ₁ θ₂ : ℝ} (hθ : θ₀ + θ₁ + θ₂ = 1) (y : Space3) :
    let a₁ := θ₀ * triA T 0 0 + θ₁ * triA T 1 0 + θ₂ * triA T 2 0
    let a₂ := θ₀ * triA T 0 1 + θ₁ * triA T 1 1 + θ₂ * triA T 2 1
    let a₃ := θ₀ * triA T 0 2 + θ₁ * triA T 1 2 + θ₂ * triA T 2 2
    let c₁ := θ₀ * triC T 0 0 + θ₁ * triC T 1 0 + θ₂ * triC T 2 0
    let c₂ := θ₀ * triC T 0 1 + θ₁ * triC T 1 1 + θ₂ * triC T 2 1
    let c₃ := θ₀ * triC T 0 2 + θ₁ * triC T 1 2 + θ₂ * triC T 2 2
    ppw3dBartaPotential a₁ a₂ a₃ c₁ c₂ c₃ y =
      θ₀ * ppw3dBartaPotential (triA T 0 0) (triA T 0 1) (triA T 0 2)
             (triC T 0 0) (triC T 0 1) (triC T 0 2) y +
      θ₁ * ppw3dBartaPotential (triA T 1 0) (triA T 1 1) (triA T 1 2)
             (triC T 1 0) (triC T 1 1) (triC T 1 2) y +
      θ₂ * ppw3dBartaPotential (triA T 2 0) (triA T 2 1) (triA T 2 2)
             (triC T 2 0) (triC T 2 1) (triC T 2 2) y := by
  dsimp only
  unfold ppw3dBartaPotential
  by_cases hlt : normSq3 y < 1
  · simp only [hlt, ↓reduceIte]
    linear_combination
      -(ppwDelta3 * (normSq3 y * (abProfile3 (normSq3 y)) ^ 2) -
        (2 * (abProfile3 (normSq3 y)) ^ 2 +
          (abProfile3 (normSq3 y) + 2 * normSq3 y * abProfileDeriv3 (normSq3 y)) ^ 2) +
        4 * abProfileDeriv3 (normSq3 y) *
          (abProfile3 (normSq3 y) + normSq3 y * abProfileDeriv3 (normSq3 y)) *
          (y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2)) * hθ
  · simp only [hlt, ↓reduceIte]
    linear_combination
      -(ppwDelta3 - 2 * (1 / normSq3 y) -
        (y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2) * (1 / normSq3 y) ^ 2) * hθ

private lemma ppw3dBartaPotential_ge_one_mul_tSq {a₁ a₂ a₃ c₁ c₂ c₃ : ℝ} {y : Space3}
    (hge : 1 ≤ normSq3 y) :
    (normSq3 y) ^ 2 * ppw3dBartaPotential a₁ a₂ a₃ c₁ c₂ c₃ y =
      ((ppwDelta3 + c₁) * normSq3 y * y.1 ^ 2 + (a₁ - 3) * y.1 ^ 2) +
      ((ppwDelta3 + c₂) * normSq3 y * y.2.1 ^ 2 + (a₂ - 3) * y.2.1 ^ 2) +
      ((ppwDelta3 + c₃) * normSq3 y * y.2.2 ^ 2 + (a₃ - 3) * y.2.2 ^ 2) := by
  have ht_pos : 0 < normSq3 y := lt_of_lt_of_le zero_lt_one hge
  have hnot : ¬ (normSq3 y < 1) := not_lt.mpr hge
  unfold ppw3dBartaPotential
  dsimp only
  rw [ite_neg3 hnot]
  have ht_eq : y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2 = normSq3 y := rfl
  field_simp [ht_pos.ne']
  rw [← ht_eq]
  ring

private lemma tri_exterior_vertex_potential_pos {T : TriCertData3D}
    (hd : 0 < T.pqDenom)
    (hverts : ∀ vi : Fin 3,
      0 ≤ (triVert T vi).1 ∧ 0 ≤ (triVert T vi).2 ∧
      (triVert T vi).1 + (triVert T vi).2 ≤ T.pqDenom)
    (hR0 : 1 ≤ triR T 0)
    (hR1 : 1 ≤ triR T 1)
    (hR2 : 1 ≤ triR T 2)
    (vi : Fin 3)
    (hM : ∀ j k : Fin 3, 0 < triEvalMExt T vi j k)
    {y : Space3}
    (hs_ge : 1 ≤ ellSum3 (triR T 0) (triR T 1) (triR T 2) y) :
    0 < ppw3dBartaPotential (triA T vi 0) (triA T vi 1) (triA T vi 2)
          (triC T vi 0) (triC T vi 1) (triC T vi 2) y := by
  set R0 := triR T 0
  set R1 := triR T 1
  set R2 := triR T 2
  set s := ellSum3 R0 R1 R2 y
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs_ge
  have hR0_pos : 0 < R0 := lt_of_lt_of_le zero_lt_one hR0
  have hR1_pos : 0 < R1 := lt_of_lt_of_le zero_lt_one hR1
  have hR2_pos : 0 < R2 := lt_of_lt_of_le zero_lt_one hR2
  set eh := ellU3 R0 R1 R2 y
  obtain ⟨heh0, heh1, heh2, heh_sum⟩ := isSimplex3_ellU3 R0 R1 R2 y
  have hmul := ellSum3_mul_ellU3 (R₁ := R0) (R₂ := R1) (R₃ := R2) (y := y) hs_pos
  have hec := ellCoord3_div R0 R1 R2 y
  have hy1 : y.1 ^ 2 = s * R0 ^ 2 * eh.1 := by
    have h1 : s * eh.1 = y.1 ^ 2 / R0 ^ 2 := (congr_arg Prod.fst hmul).trans (congr_arg Prod.fst hec)
    field_simp [hR0_pos.ne'] at h1; linarith
  have hy2 : y.2.1 ^ 2 = s * R1 ^ 2 * eh.2.1 := by
    have h1 : s * eh.2.1 = y.2.1 ^ 2 / R1 ^ 2 :=
      (congr_arg (fun p => p.2.1) hmul).trans (congr_arg (fun p => p.2.1) hec)
    field_simp [hR1_pos.ne'] at h1; linarith
  have hy3 : y.2.2 ^ 2 = s * R2 ^ 2 * eh.2.2 := by
    have h1 : s * eh.2.2 = y.2.2 ^ 2 / R2 ^ 2 :=
      (congr_arg (fun p => p.2.2) hmul).trans (congr_arg (fun p => p.2.2) hec)
    field_simp [hR2_pos.ne'] at h1; linarith
  have ht_ge_s : s ≤ normSq3 y := by
    have hR0_sq : 1 ≤ R0 ^ 2 := by nlinarith
    have hR1_sq : 1 ≤ R1 ^ 2 := by nlinarith
    have hR2_sq : 1 ≤ R2 ^ 2 := by nlinarith
    have p0 : s * eh.1 ≤ s * R0 ^ 2 * eh.1 := by
      have : eh.1 ≤ R0 ^ 2 * eh.1 := le_mul_of_one_le_left heh0 hR0_sq
      nlinarith
    have p1 : s * eh.2.1 ≤ s * R1 ^ 2 * eh.2.1 := by
      have : eh.2.1 ≤ R1 ^ 2 * eh.2.1 := le_mul_of_one_le_left heh1 hR1_sq
      nlinarith
    have p2 : s * eh.2.2 ≤ s * R2 ^ 2 * eh.2.2 := by
      have : eh.2.2 ≤ R2 ^ 2 * eh.2.2 := le_mul_of_one_le_left heh2 hR2_sq
      nlinarith
    have hs_eq : s * eh.1 + s * eh.2.1 + s * eh.2.2 = s := by
      calc s * eh.1 + s * eh.2.1 + s * eh.2.2 = s * (eh.1 + eh.2.1 + eh.2.2) := by ring
        _ = s := by rw [heh_sum, mul_one]
    unfold normSq3
    rw [hy1, hy2, hy3]
    linarith
  have ht_ge1 : 1 ≤ normSq3 y := le_trans hs_ge ht_ge_s
  have hA_b := (triA_bounds_and_sum hd hverts vi).1
  have ha0_le3 : triA T vi 0 - 3 ≤ 0 := by linarith [(hA_b 0).2]
  have ha1_le3 : triA T vi 1 - 3 ≤ 0 := by linarith [(hA_b 1).2]
  have ha2_le3 : triA T vi 2 - 3 ≤ 0 := by linarith [(hA_b 2).2]
  let A : ℝ :=
    ((ppwDelta3 + triC T vi 0) * R0 ^ 2 * eh.1 +
     (ppwDelta3 + triC T vi 1) * R1 ^ 2 * eh.2.1 +
     (ppwDelta3 + triC T vi 2) * R2 ^ 2 * eh.2.2) *
    (R0 ^ 2 * eh.1 + R1 ^ 2 * eh.2.1 + R2 ^ 2 * eh.2.2)
  let B : ℝ :=
    (triA T vi 0 - 3) * R0 ^ 2 * eh.1 +
    (triA T vi 1 - 3) * R1 ^ 2 * eh.2.1 +
    (triA T vi 2 - 3) * R2 ^ 2 * eh.2.2
  have hB_np : B ≤ 0 := by
    dsimp [B]
    have t0 : (triA T vi 0 - 3) * R0 ^ 2 * eh.1 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ha0_le3 (sq_nonneg _)) heh0
    have t1 : (triA T vi 1 - 3) * R1 ^ 2 * eh.2.1 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ha1_le3 (sq_nonneg _)) heh1
    have t2 : (triA T vi 2 - 3) * R2 ^ 2 * eh.2.2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ha2_le3 (sq_nonneg _)) heh2
    linarith
  have hAB_eq :
      2 * (A + B) =
        triEvalMExt T vi 0 0 * (eh.1 * eh.1) +
        triEvalMExt T vi 0 1 * (eh.1 * eh.2.1) +
        triEvalMExt T vi 0 2 * (eh.1 * eh.2.2) +
        triEvalMExt T vi 1 0 * (eh.2.1 * eh.1) +
        triEvalMExt T vi 1 1 * (eh.2.1 * eh.2.1) +
        triEvalMExt T vi 1 2 * (eh.2.1 * eh.2.2) +
        triEvalMExt T vi 2 0 * (eh.2.2 * eh.1) +
        triEvalMExt T vi 2 1 * (eh.2.2 * eh.2.1) +
        triEvalMExt T vi 2 2 * (eh.2.2 * eh.2.2) := by
    dsimp [A, B, triEvalMExt, R0, R1, R2]
    linear_combination -2 * B * heh_sum
  have hAB_pos : 0 < A + B := by
    have h00 := hM 0 0; have h01 := hM 0 1; have h02 := hM 0 2
    have h10 := hM 1 0; have h11 := hM 1 1; have h12 := hM 1 2
    have h20 := hM 2 0; have h21 := hM 2 1; have h22 := hM 2 2
    have p01 : 0 ≤ triEvalMExt T vi 0 1 * (eh.1 * eh.2.1) := by positivity
    have p02 : 0 ≤ triEvalMExt T vi 0 2 * (eh.1 * eh.2.2) := by positivity
    have p10 : 0 ≤ triEvalMExt T vi 1 0 * (eh.2.1 * eh.1) := by positivity
    have p12 : 0 ≤ triEvalMExt T vi 1 2 * (eh.2.1 * eh.2.2) := by positivity
    have p20 : 0 ≤ triEvalMExt T vi 2 0 * (eh.2.2 * eh.1) := by positivity
    have p21 : 0 ≤ triEvalMExt T vi 2 1 * (eh.2.2 * eh.2.1) := by positivity
    have p00 : 0 ≤ triEvalMExt T vi 0 0 * (eh.1 * eh.1) := by positivity
    have p11 : 0 ≤ triEvalMExt T vi 1 1 * (eh.2.1 * eh.2.1) := by positivity
    have p22 : 0 ≤ triEvalMExt T vi 2 2 * (eh.2.2 * eh.2.2) := by positivity
    have hmax : (1 / 3 : ℝ) ≤ eh.1 ∨ (1 / 3 : ℝ) ≤ eh.2.1 ∨ (1 / 3 : ℝ) ≤ eh.2.2 := by
      by_contra hlt; push Not at hlt; linarith [hlt.1, hlt.2.1, hlt.2.2]
    rcases hmax with h1 | h2 | h3
    · have q : 0 < triEvalMExt T vi 0 0 * (eh.1 * eh.1) :=
        mul_pos h00 (mul_pos (by linarith) (by linarith))
      linarith
    · have q : 0 < triEvalMExt T vi 1 1 * (eh.2.1 * eh.2.1) :=
        mul_pos h11 (mul_pos (by linarith) (by linarith))
      linarith
    · have q : 0 < triEvalMExt T vi 2 2 * (eh.2.2 * eh.2.2) :=
        mul_pos h22 (mul_pos (by linarith) (by linarith))
      linarith
  have hA_pos : 0 < A := by linarith
  have htSq_eq :
      (normSq3 y) ^ 2 * ppw3dBartaPotential (triA T vi 0) (triA T vi 1) (triA T vi 2)
        (triC T vi 0) (triC T vi 1) (triC T vi 2) y =
      s * (s - 1) * A + s * (A + B) := by
    rw [ppw3dBartaPotential_ge_one_mul_tSq ht_ge1]
    have ht_exp : normSq3 y = s * R0 ^ 2 * eh.1 + s * R1 ^ 2 * eh.2.1 + s * R2 ^ 2 * eh.2.2 := by
      unfold normSq3; rw [hy1, hy2, hy3]
    rw [ht_exp, hy1, hy2, hy3]
    dsimp [A, B]
    ring
  have hrhs_pos : 0 < s * (s - 1) * A + s * (A + B) := by
    have h1 : 0 ≤ s * (s - 1) * A :=
      mul_nonneg (mul_nonneg hs_pos.le (by linarith)) hA_pos.le
    have h2 : 0 < s * (A + B) := mul_pos hs_pos hAB_pos
    linarith
  rw [← htSq_eq] at hrhs_pos
  exact pos_of_mul_pos_right hrhs_pos (sq_nonneg _)

/-! ### Top-Level Unit-Ball Triangle Pieces and Evaluation Lemmas -/

private def ballTriWP (T : TriCertData3D) : WeightPiece3 1 1 1 :=
  (WeightPiece3.smul (certCoeff3D T.cwInt (T.denom : ℝ) 0) (besselWeightPiece3 1 1 1)).add
    (truncPoly3WeightSqPiece3 1 1 1 1 1 1 zero_lt_one zero_lt_one zero_lt_one
      (Or.inl ⟨rfl, rfl, rfl⟩) 1 T.cwInt (T.denom : ℝ))

private def ballTriJPiece (T : TriCertData3D) (vi k : Fin 3) : DriftPiece3 k 1 1 1 :=
  if triFluxActive T vi k then
    let ck := triFluxArr T vi k
    let den := (T.denom : ℝ)
    (DriftPiece3.smul (certCoeff3D ck den 0) (besselDriftPiece3 k 1 1 1)).add
      (truncPoly3Drift1Piece3 k 1 1 1 1 1 1 zero_lt_one zero_lt_one zero_lt_one
        (Or.inl ⟨rfl, rfl, rfl⟩) 1 ck den)
  else DriftPiece3.zero k 1 1 1

private def ballTriDP (T : TriCertData3D) (θ₀ θ₁ θ₂ ak : ℝ) (k : Fin 3) : DriftPiece3 k 1 1 1 :=
  DriftPiece3.smul (1 / ak)
    ((DriftPiece3.smul θ₀ (ballTriJPiece T 0 k)).add
      ((DriftPiece3.smul θ₁ (ballTriJPiece T 1 k)).add
        (DriftPiece3.smul θ₂ (ballTriJPiece T 2 k))))

private lemma ballTriWP_w_lt (T : TriCertData3D) {y : Space3} (hlt : normSq3 y < 1) :
    (ballTriWP T).w y = (1 - normSq3 y) ^ 2 * ballTriEvalWRed T (normSq3 y) (rayU3 y) := by
  unfold ballTriWP ballTriEvalWRed
  dsimp only [WeightPiece3.add, WeightPiece3.smul, truncPoly3WeightSqPiece3,
    truncEllWeightSqPiece3, truncEllWeightSq3]
  rw [(besselWeightPiece3_eval 1 1 1 y).1, besselBaseW3_eq_of_lt_one hlt,
    ellSlack3_one, posPartSq3_eq_sq_of_nonneg (by linarith), ellCoord3_one,
    ← normSq3_mul_rayU3 y]
  ring

private lemma ballTriWP_ge (T : TriCertData3D) {y : Space3} (hge : 1 ≤ normSq3 y) :
    (ballTriWP T).w y = 0 ∧
    (ballTriWP T).w11 y = 0 ∧
    (ballTriWP T).w22 y = 0 ∧
    (ballTriWP T).w33 y = 0 := by
  have hnot : ¬ (normSq3 y < 1) := not_lt.mpr hge
  have hsl_not : ¬ (0 < ellSlack3 1 1 1 y) := by rw [ellSlack3_one]; linarith
  have hpos0 : posPartSq3 (ellSlack3 1 1 1 y) = 0 := by
    rw [ellSlack3_one]; exact posPartSq3_eq_zero_of_nonpos (by linarith)
  unfold ballTriWP
  dsimp only [WeightPiece3.add, WeightPiece3.smul, truncPoly3WeightSqPiece3,
    truncEllWeightSqPiece3, truncEllWeightSq3, truncEllWeightSqDkk3]
  obtain ⟨hw0, hw11, hw22, hw33⟩ := besselWeightPiece3_eval 1 1 1 y
  rw [hw0, besselBaseW3_eq_zero_of_ge_one hge, hw11, hw22, hw33, hpos0]
  simp only [hnot, hsl_not, ↓reduceIte]
  exact ⟨by ring, by ring, by ring, by ring⟩

private lemma ballTriJPiece_ge (T : TriCertData3D) (vi k : Fin 3) {y : Space3}
    (hge : 1 ≤ normSq3 y) :
    (ballTriJPiece T vi k).U y = 0 ∧ (ballTriJPiece T vi k).dU y = 0 := by
  have hnot : ¬ (normSq3 y < 1) := not_lt.mpr hge
  have hsl_not : ¬ (0 < ellSlack3 1 1 1 y) := by rw [ellSlack3_one]; linarith
  have hp0 : posPart3 (ellSlack3 1 1 1 y) = 0 := by
    rw [ellSlack3_one]; exact posPart3_eq_zero_of_nonpos (by linarith)
  unfold ballTriJPiece
  by_cases hact : triFluxActive T vi k = true
  · rw [ite_pos3 hact]
    dsimp only [DriftPiece3.add, DriftPiece3.smul, truncPoly3Drift1Piece3,
      truncEllDrift1Piece3, truncEllDrift1_3, truncEllDrift1D_3]
    rw [(besselDriftPiece3_eval k 1 1 1 y).1, (besselDriftPiece3_eval k 1 1 1 y).2]
    simp only [hnot, hsl_not, ↓reduceIte, hp0]
    exact ⟨by ring, by ring⟩
  · rw [ite_neg3 hact]; exact ⟨rfl, rfl⟩

private lemma ballTri_vertex_identity_lt (T : TriCertData3D) (vi : Fin 3) {y : Space3}
    (hlt : normSq3 y < 1)
    (hWR_ne : ballTriEvalWRed T (normSq3 y) (rayU3 y) ≠ 0) :
    ppw3dBartaPotential (triA T vi 0) (triA T vi 1) (triA T vi 2)
      (triC T vi 0) (triC T vi 1) (triC T vi 2) y -
    (Real.pi ^ 2 * (ballTriWP T).w y +
      (1 / 2 : ℝ) * (triA T vi 0 * (ballTriWP T).w11 y +
        triA T vi 1 * (ballTriWP T).w22 y +
        triA T vi 2 * (ballTriWP T).w33 y) +
      ((ballTriJPiece T vi 0).dU y + (ballTriJPiece T vi 1).dU y + (ballTriJPiece T vi 2).dU y) +
      ((ballTriJPiece T vi 0).U y ^ 2 / triA T vi 0 +
       (ballTriJPiece T vi 1).U y ^ 2 / triA T vi 1 +
       (ballTriJPiece T vi 2).U y ^ 2 / triA T vi 2) / (ballTriWP T).w y) =
    ballTriEvalNum T vi (normSq3 y) (rayU3 y) /
      ballTriEvalWRed T (normSq3 y) (rayU3 y) := by
  have hu_ne : 1 - normSq3 y ≠ 0 := ne_of_gt (by linarith)
  have hsl_pos : 0 < ellSlack3 1 1 1 y := by rw [ellSlack3_one]; linarith
  have hpos1 : posPart3 (ellSlack3 1 1 1 y) = 1 - normSq3 y := by
    rw [ellSlack3_one]; exact posPart3_eq_self_of_nonneg (by linarith)
  have hYs := normSq3_mul_rayU3 y
  have hJ_dU : ∀ k : Fin 3,
      (ballTriJPiece T vi k).dU y =
        if triFluxActive T vi k then
          let ck := triFluxArr T vi k
          let den := (T.denom : ℝ)
          let ck0 := certCoeff3D ck den 0
          let M := poly3DP 1 ck den (y.1 ^ 2, y.2.1 ^ 2, y.2.2 ^ 2)
          let Mk := poly3DDk k 1 ck den (y.1 ^ 2, y.2.1 ^ 2, y.2.2 ^ 2)
          ck0 * 2 * besselU0_3 (normSq3 y) + ck0 * 4 * besselU0D1_3 (normSq3 y) * (coord3 k y) ^ 2 +
            (1 - normSq3 y) * M + 2 * (coord3 k y) ^ 2 * (-M + (1 - normSq3 y) * Mk)
        else 0 := by
    intro k
    unfold ballTriJPiece
    by_cases hact : triFluxActive T vi k = true
    · rw [ite_pos3 hact, ite_pos3 hact]
      dsimp only [DriftPiece3.add, DriftPiece3.smul, truncPoly3Drift1Piece3,
        truncEllDrift1Piece3, truncEllDrift1D_3]
      rw [(besselDriftPiece3_eval k 1 1 1 y).2, ite_pos3 hlt, ite_pos3 hsl_pos,
        ellCoord3_one, ellSlack3_one]
      have hce : coord3 k (y.1 ^ 2, y.2.1 ^ 2, y.2.2 ^ 2) = (coord3 k y) ^ 2 := by
        fin_cases k <;> rfl
      rw [hce]; ring
    · rw [ite_neg3 hact, ite_neg3 hact]; rfl
  have hJ_sq : ∀ k : Fin 3,
      ((ballTriJPiece T vi k).U y ^ 2 / triA T vi k) /
        ((1 - normSq3 y) ^ 2 * ballTriEvalWRed T (normSq3 y) (rayU3 y)) =
        (if triFluxActive T vi k then
          let ck := triFluxArr T vi k
          let den := (T.denom : ℝ)
          let ck0 := certCoeff3D ck den 0
          let M := poly3DP 1 ck den (y.1 ^ 2, y.2.1 ^ 2, y.2.2 ^ 2)
          (coord3 k y) ^ 2 * (ck0 * 2 * besselK0_3 (normSq3 y) + M) ^ 2 / triA T vi k
        else 0) / ballTriEvalWRed T (normSq3 y) (rayU3 y) := by
    intro k
    unfold ballTriJPiece
    by_cases hact : triFluxActive T vi k = true
    · rw [ite_pos3 hact, ite_pos3 hact]
      dsimp only [DriftPiece3.add, DriftPiece3.smul, truncPoly3Drift1Piece3,
        truncEllDrift1Piece3, truncEllDrift1_3]
      rw [(besselDriftPiece3_eval k 1 1 1 y).1, ite_pos3 hlt, hpos1, ellCoord3_one]
      field_simp [hu_ne, hWR_ne]
    · rw [ite_neg3 hact, ite_neg3 hact]; dsimp [DriftPiece3.zero]; simp
  have hw_val : (ballTriWP T).w y =
      certCoeff3D T.cwInt (T.denom : ℝ) 0 * (1 - normSq3 y * (besselP3 (normSq3 y)) ^ 2) +
        (1 - normSq3 y) ^ 2 * poly3DP 1 T.cwInt (T.denom : ℝ) (y.1 ^ 2, y.2.1 ^ 2, y.2.2 ^ 2) := by
    rw [ballTriWP_w_lt T hlt]
    unfold ballTriEvalWRed besselHw0_3
    rw [hYs]; field_simp [hu_ne]
  have hdiv_add :
      ((ballTriJPiece T vi 0).U y ^ 2 / triA T vi 0 +
       (ballTriJPiece T vi 1).U y ^ 2 / triA T vi 1 +
       (ballTriJPiece T vi 2).U y ^ 2 / triA T vi 2) / (ballTriWP T).w y =
      ((ballTriJPiece T vi 0).U y ^ 2 / triA T vi 0) / ((1 - normSq3 y) ^ 2 * ballTriEvalWRed T (normSq3 y) (rayU3 y)) +
      ((ballTriJPiece T vi 1).U y ^ 2 / triA T vi 1) / ((1 - normSq3 y) ^ 2 * ballTriEvalWRed T (normSq3 y) (rayU3 y)) +
      ((ballTriJPiece T vi 2).U y ^ 2 / triA T vi 2) / ((1 - normSq3 y) ^ 2 * ballTriEvalWRed T (normSq3 y) (rayU3 y)) := by
    rw [ballTriWP_w_lt T hlt]; ring
  rw [ppw3dBartaPotential_lt_one _ _ _ _ _ _ hlt, hdiv_add,
      hJ_sq 0, hJ_sq 1, hJ_sq 2, hJ_dU 0, hJ_dU 1, hJ_dU 2, hw_val]
  unfold ballTriWP
  dsimp only [WeightPiece3.add, WeightPiece3.smul, truncPoly3WeightSqPiece3,
    truncEllWeightSqPiece3, truncEllWeightSqDkk3]
  rw [(besselWeightPiece3_eval 1 1 1 y).2.1, (besselWeightPiece3_eval 1 1 1 y).2.2.1,
      (besselWeightPiece3_eval 1 1 1 y).2.2.2]
  simp only [hlt, hsl_pos, ↓reduceIte]
  rw [ellCoord3_one, ellSlack3_one]
  have hc0 : coord3 0 y = y.1 := rfl
  have hc1 : coord3 1 y = y.2.1 := rfl
  have hc2 : coord3 2 y = y.2.2 := rfl
  have hce0 : coord3 ⟨0, by decide⟩ (y.1 ^ 2, y.2.1 ^ 2, y.2.2 ^ 2) = y.1 ^ 2 := rfl
  have hce1 : coord3 ⟨1, by decide⟩ (y.1 ^ 2, y.2.1 ^ 2, y.2.2 ^ 2) = y.2.1 ^ 2 := rfl
  have hce2 : coord3 ⟨2, by decide⟩ (y.1 ^ 2, y.2.1 ^ 2, y.2.2 ^ 2) = y.2.2 ^ 2 := rfl
  rw [hc0, hc1, hc2, hce0, hce1, hce2]
  -- Split `ballTriEvalNum / W_red = (Wpot + Lw - dJ_sum) - Jsq_sum / W_red` so `W_red` cancels!
  unfold ballTriEvalNum
  unfold ballTriEvalWRed at hWR_ne ⊢
  rw [hYs] at hWR_ne ⊢
  dsimp only at hWR_ne ⊢
  have hsplit : ∀ (WR Lin Jsq : ℝ), WR ≠ 0 → (WR * Lin - Jsq) / WR = Lin - Jsq / WR := by
    intro WR Lin Jsq hne; field_simp [hne]
  rw [hsplit _ _ _ hWR_ne]
  simp only [sum_fin3, vec3_0, vec3_1, vec3_2,
    poly3DDk_0, poly3DDk_1, poly3DDk_2, poly3DDkk_0, poly3DDkk_1, poly3DDkk_2]
  ring

private lemma ball_tri_barta_witness3 {T : TriCertData3D} (hT : BallTriCert3D T)
    {θ₀ θ₁ θ₂ a₁ a₂ a₃ : ℝ}
    (hθ₀ : 0 ≤ θ₀) (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂) (hθ_sum : θ₀ + θ₁ + θ₂ = 1)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (ha₁_eq : a₁ = θ₀ * triA T 0 0 + θ₁ * triA T 1 0 + θ₂ * triA T 2 0)
    (ha₂_eq : a₂ = θ₀ * triA T 0 1 + θ₁ * triA T 1 1 + θ₂ * triA T 2 1)
    (ha₃_eq : a₃ = θ₀ * triA T 0 2 + θ₁ * triA T 1 2 + θ₂ * triA T 2 2) :
    ∃ (R₁ R₂ R₃ c₁ c₂ c₃ : ℝ) (W : AnisotropicBartaWitness3 R₁ R₂ R₃),
      c₁ + c₂ + c₃ = 0 ∧
      ∀ y : Space3, y ∉ bartaSurfaceSet3 R₁ R₂ R₃ →
        0 ≤ ppw3dBartaPotential a₁ a₂ a₃ c₁ c₂ c₃ y - ppw3dBartaOp a₁ a₂ a₃ W y := by
  obtain ⟨_, hpqD, hrDen, _, hr0, hr1, hr2, hverts, hact_iff, hWRed_pos, hV⟩ := hT
  have hrDen_r : (0 : ℝ) < (T.rDen : ℝ) := by exact_mod_cast hrDen
  have hR0_1 : triR T 0 = 1 := by change (T.rNum0 : ℝ) / (T.rDen : ℝ) = 1; rw [hr0]; exact div_self hrDen_r.ne'
  have hR1_1 : triR T 1 = 1 := by change (T.rNum1 : ℝ) / (T.rDen : ℝ) = 1; rw [hr1]; exact div_self hrDen_r.ne'
  have hR2_1 : triR T 2 = 1 := by change (T.rNum2 : ℝ) / (T.rDen : ℝ) = 1; rw [hr2]; exact div_self hrDen_r.ne'
  let c₁ : ℝ := θ₀ * triC T 0 0 + θ₁ * triC T 1 0 + θ₂ * triC T 2 0
  let c₂ : ℝ := θ₀ * triC T 0 1 + θ₁ * triC T 1 1 + θ₂ * triC T 2 1
  let c₃ : ℝ := θ₀ * triC T 0 2 + θ₁ * triC T 1 2 + θ₂ * triC T 2 2
  have hc_sum : c₁ + c₂ + c₃ = 0 := by
    dsimp [c₁, c₂, c₃]
    linear_combination θ₀ * triC_sum_zero T 0 + θ₁ * triC_sum_zero T 1 + θ₂ * triC_sum_zero T 2
  have hw_nn : ∀ y, 0 ≤ (ballTriWP T).w y := by
    intro y
    rcases lt_or_ge (normSq3 y) 1 with hlt | hge
    · rw [ballTriWP_w_lt T hlt]
      exact mul_nonneg (sq_nonneg _)
        (hWRed_pos (normSq3 y) ⟨normSq3_nonneg y, hlt⟩ (rayU3 y) (isSimplex3_rayU3 y)).le
    · rw [(ballTriWP_ge T hge).1]
  have hge_of_w0 : ∀ y, (ballTriWP T).w y = 0 → 1 ≤ normSq3 y := by
    intro y hw0
    by_contra hlt; push Not at hlt
    have hpos : 0 < (ballTriWP T).w y := by
      rw [ballTriWP_w_lt T hlt]
      exact mul_pos (sq_pos_of_pos (by linarith))
        (hWRed_pos (normSq3 y) ⟨normSq3_nonneg y, hlt⟩ (rayU3 y) (isSimplex3_rayU3 y))
    linarith
  have hDP_eval : ∀ (ak : ℝ) (k : Fin 3) (y : Space3),
      (ballTriDP T θ₀ θ₁ θ₂ ak k).U y =
        (1 / ak) * (θ₀ * (ballTriJPiece T 0 k).U y +
          θ₁ * (ballTriJPiece T 1 k).U y + θ₂ * (ballTriJPiece T 2 k).U y) ∧
      (ballTriDP T θ₀ θ₁ θ₂ ak k).dU y =
        (1 / ak) * (θ₀ * (ballTriJPiece T 0 k).dU y +
          θ₁ * (ballTriJPiece T 1 k).dU y + θ₂ * (ballTriJPiece T 2 k).dU y) :=
    fun _ _ _ =>
      ⟨by unfold ballTriDP DriftPiece3.smul DriftPiece3.add; ring,
       by unfold ballTriDP DriftPiece3.smul DriftPiece3.add; ring⟩
  have hU0 : ∀ y, (ballTriWP T).w y = 0 →
      (ballTriDP T θ₀ θ₁ θ₂ a₁ 0).U y = 0 ∧
      (ballTriDP T θ₀ θ₁ θ₂ a₂ 1).U y = 0 ∧
      (ballTriDP T θ₀ θ₁ θ₂ a₃ 2).U y = 0 := by
    intro y hw0
    have hge := hge_of_w0 y hw0
    rw [(hDP_eval a₁ 0 y).1, (hDP_eval a₂ 1 y).1, (hDP_eval a₃ 2 y).1,
      (ballTriJPiece_ge T 0 0 hge).1, (ballTriJPiece_ge T 1 0 hge).1, (ballTriJPiece_ge T 2 0 hge).1,
      (ballTriJPiece_ge T 0 1 hge).1, (ballTriJPiece_ge T 1 1 hge).1, (ballTriJPiece_ge T 2 1 hge).1,
      (ballTriJPiece_ge T 0 2 hge).1, (ballTriJPiece_ge T 1 2 hge).1, (ballTriJPiece_ge T 2 2 hge).1]
    exact ⟨by ring, by ring, by ring⟩
  have hpt_pos : ∀ y : Space3, 0 < (ballTriWP T).w y →
      0 ≤ ppw3dBartaPotential a₁ a₂ a₃ c₁ c₂ c₃ y -
        (Real.pi ^ 2 * (ballTriWP T).w y +
          (1 / 2 : ℝ) * (a₁ * (ballTriWP T).w11 y + a₂ * (ballTriWP T).w22 y + a₃ * (ballTriWP T).w33 y) +
          a₁ * ((ballTriDP T θ₀ θ₁ θ₂ a₁ 0).dU y + ((ballTriDP T θ₀ θ₁ θ₂ a₁ 0).U y) ^ 2 / (ballTriWP T).w y) +
          a₂ * ((ballTriDP T θ₀ θ₁ θ₂ a₂ 1).dU y + ((ballTriDP T θ₀ θ₁ θ₂ a₂ 1).U y) ^ 2 / (ballTriWP T).w y) +
          a₃ * ((ballTriDP T θ₀ θ₁ θ₂ a₃ 2).dU y + ((ballTriDP T θ₀ θ₁ θ₂ a₃ 2).U y) ^ 2 / (ballTriWP T).w y)) := by
    intro y hw_pos
    have hlt : normSq3 y < 1 := by
      by_contra hge; linarith [(ballTriWP_ge T (not_lt.mp hge)).1]
    have hWR_pos : 0 < ballTriEvalWRed T (normSq3 y) (rayU3 y) :=
      hWRed_pos (normSq3 y) ⟨normSq3_nonneg y, hlt⟩ (rayU3 y) (isSimplex3_rayU3 y)
    have hA_nn : ∀ vi k, 0 ≤ triA T vi k := fun vi k => ((triA_bounds_and_sum hpqD hverts vi).1 k).1
    have hJ0_of_A0 : ∀ vi k, triA T vi k = 0 → (ballTriJPiece T vi k).U y = 0 := by
      intro vi k ha0
      have hact_f : triFluxActive T vi k = false := (hact_iff vi k).mpr ha0
      unfold ballTriJPiece; rw [hact_f]; rfl
    have hpersp : ∀ (ak : ℝ) (k : Fin 3), 0 < ak →
        ak = θ₀ * triA T 0 k + θ₁ * triA T 1 k + θ₂ * triA T 2 k →
        ak * (((ballTriDP T θ₀ θ₁ θ₂ ak k).U y) ^ 2 / (ballTriWP T).w y) ≤
          (θ₀ * ((ballTriJPiece T 0 k).U y ^ 2 / triA T 0 k) +
           θ₁ * ((ballTriJPiece T 1 k).U y ^ 2 / triA T 1 k) +
           θ₂ * ((ballTriJPiece T 2 k).U y ^ 2 / triA T 2 k)) / (ballTriWP T).w y := by
      intro ak k hak hak_eq
      have hp := sq_div_simplex3_le hθ₀ hθ₁ hθ₂ (hA_nn 0 k) (hA_nn 1 k) (hA_nn 2 k)
        (hJ0_of_A0 0 k) (hJ0_of_A0 1 k) (hJ0_of_A0 2 k) (hak_eq ▸ hak)
      rw [← hak_eq] at hp
      have heq : ak * (((ballTriDP T θ₀ θ₁ θ₂ ak k).U y) ^ 2 / (ballTriWP T).w y) =
          ((θ₀ * (ballTriJPiece T 0 k).U y + θ₁ * (ballTriJPiece T 1 k).U y +
            θ₂ * (ballTriJPiece T 2 k).U y) ^ 2 / ak) / (ballTriWP T).w y := by
        rw [(hDP_eval ak k y).1]; field_simp [hak.ne', hw_pos.ne']
      rw [heq]; exact div_le_div_of_nonneg_right hp hw_pos.le
    have hp1 := hpersp a₁ 0 ha₁ ha₁_eq
    have hp2 := hpersp a₂ 1 ha₂ ha₂_eq
    have hp3 := hpersp a₃ 2 ha₃ ha₃_eq
    have hd1 : a₁ * (ballTriDP T θ₀ θ₁ θ₂ a₁ 0).dU y =
        θ₀ * (ballTriJPiece T 0 0).dU y + θ₁ * (ballTriJPiece T 1 0).dU y + θ₂ * (ballTriJPiece T 2 0).dU y := by
      rw [(hDP_eval a₁ 0 y).2]; field_simp [ha₁.ne']
    have hd2 : a₂ * (ballTriDP T θ₀ θ₁ θ₂ a₂ 1).dU y =
        θ₀ * (ballTriJPiece T 0 1).dU y + θ₁ * (ballTriJPiece T 1 1).dU y + θ₂ * (ballTriJPiece T 2 1).dU y := by
      rw [(hDP_eval a₂ 1 y).2]; field_simp [ha₂.ne']
    have hd3 : a₃ * (ballTriDP T θ₀ θ₁ θ₂ a₃ 2).dU y =
        θ₀ * (ballTriJPiece T 0 2).dU y + θ₁ * (ballTriJPiece T 1 2).dU y + θ₂ * (ballTriJPiece T 2 2).dU y := by
      rw [(hDP_eval a₃ 2 y).2]; field_simp [ha₃.ne']
    have hv0_nn : 0 ≤ ballTriEvalNum T 0 (normSq3 y) (rayU3 y) / ballTriEvalWRed T (normSq3 y) (rayU3 y) :=
      div_nonneg ((hV 0).2 (normSq3 y) ⟨normSq3_nonneg y, hlt⟩ (rayU3 y) (isSimplex3_rayU3 y)).le hWR_pos.le
    have hv1_nn : 0 ≤ ballTriEvalNum T 1 (normSq3 y) (rayU3 y) / ballTriEvalWRed T (normSq3 y) (rayU3 y) :=
      div_nonneg ((hV 1).2 (normSq3 y) ⟨normSq3_nonneg y, hlt⟩ (rayU3 y) (isSimplex3_rayU3 y)).le hWR_pos.le
    have hv2_nn : 0 ≤ ballTriEvalNum T 2 (normSq3 y) (rayU3 y) / ballTriEvalWRed T (normSq3 y) (rayU3 y) :=
      div_nonneg ((hV 2).2 (normSq3 y) ⟨normSq3_nonneg y, hlt⟩ (rayU3 y) (isSimplex3_rayU3 y)).le hWR_pos.le
    rw [← ballTri_vertex_identity_lt T 0 hlt hWR_pos.ne'] at hv0_nn
    rw [← ballTri_vertex_identity_lt T 1 hlt hWR_pos.ne'] at hv1_nn
    rw [← ballTri_vertex_identity_lt T 2 hlt hWR_pos.ne'] at hv2_nn
    have hpot_b : ppw3dBartaPotential a₁ a₂ a₃ c₁ c₂ c₃ y =
        θ₀ * ppw3dBartaPotential (triA T 0 0) (triA T 0 1) (triA T 0 2) (triC T 0 0) (triC T 0 1) (triC T 0 2) y +
        θ₁ * ppw3dBartaPotential (triA T 1 0) (triA T 1 1) (triA T 1 2) (triC T 1 0) (triC T 1 1) (triC T 1 2) y +
        θ₂ * ppw3dBartaPotential (triA T 2 0) (triA T 2 1) (triA T 2 2) (triC T 2 0) (triC T 2 1) (triC T 2 2) y := by
      rw [ha₁_eq, ha₂_eq, ha₃_eq]; exact ppw3dBartaPotential_barycentric T hθ_sum y
    have hw_lin : Real.pi ^ 2 * (ballTriWP T).w y =
        (θ₀ + θ₁ + θ₂) * (Real.pi ^ 2 * (ballTriWP T).w y) := by rw [hθ_sum, one_mul]
    have hcomb0 := mul_nonneg hθ₀ hv0_nn
    have hcomb1 := mul_nonneg hθ₁ hv1_nn
    have hcomb2 := mul_nonneg hθ₂ hv2_nn
    have h_id :
        ppw3dBartaPotential a₁ a₂ a₃ c₁ c₂ c₃ y -
          (Real.pi ^ 2 * (ballTriWP T).w y +
            (1 / 2 : ℝ) * (a₁ * (ballTriWP T).w11 y + a₂ * (ballTriWP T).w22 y + a₃ * (ballTriWP T).w33 y) +
            (a₁ * (ballTriDP T θ₀ θ₁ θ₂ a₁ 0).dU y +
             a₂ * (ballTriDP T θ₀ θ₁ θ₂ a₂ 1).dU y +
             a₃ * (ballTriDP T θ₀ θ₁ θ₂ a₃ 2).dU y) +
            ((θ₀ * ((ballTriJPiece T 0 0).U y ^ 2 / triA T 0 0) +
              θ₁ * ((ballTriJPiece T 1 0).U y ^ 2 / triA T 1 0) +
              θ₂ * ((ballTriJPiece T 2 0).U y ^ 2 / triA T 2 0)) / (ballTriWP T).w y +
             (θ₀ * ((ballTriJPiece T 0 1).U y ^ 2 / triA T 0 1) +
              θ₁ * ((ballTriJPiece T 1 1).U y ^ 2 / triA T 1 1) +
              θ₂ * ((ballTriJPiece T 2 1).U y ^ 2 / triA T 2 1)) / (ballTriWP T).w y +
             (θ₀ * ((ballTriJPiece T 0 2).U y ^ 2 / triA T 0 2) +
              θ₁ * ((ballTriJPiece T 1 2).U y ^ 2 / triA T 1 2) +
              θ₂ * ((ballTriJPiece T 2 2).U y ^ 2 / triA T 2 2)) / (ballTriWP T).w y)) =
        θ₀ * (ppw3dBartaPotential (triA T 0 0) (triA T 0 1) (triA T 0 2) (triC T 0 0) (triC T 0 1) (triC T 0 2) y -
          (Real.pi ^ 2 * (ballTriWP T).w y +
            (1 / 2 : ℝ) * (triA T 0 0 * (ballTriWP T).w11 y + triA T 0 1 * (ballTriWP T).w22 y + triA T 0 2 * (ballTriWP T).w33 y) +
            ((ballTriJPiece T 0 0).dU y + (ballTriJPiece T 0 1).dU y + (ballTriJPiece T 0 2).dU y) +
            ((ballTriJPiece T 0 0).U y ^ 2 / triA T 0 0 + (ballTriJPiece T 0 1).U y ^ 2 / triA T 0 1 + (ballTriJPiece T 0 2).U y ^ 2 / triA T 0 2) / (ballTriWP T).w y)) +
        θ₁ * (ppw3dBartaPotential (triA T 1 0) (triA T 1 1) (triA T 1 2) (triC T 1 0) (triC T 1 1) (triC T 1 2) y -
          (Real.pi ^ 2 * (ballTriWP T).w y +
            (1 / 2 : ℝ) * (triA T 1 0 * (ballTriWP T).w11 y + triA T 1 1 * (ballTriWP T).w22 y + triA T 1 2 * (ballTriWP T).w33 y) +
            ((ballTriJPiece T 1 0).dU y + (ballTriJPiece T 1 1).dU y + (ballTriJPiece T 1 2).dU y) +
            ((ballTriJPiece T 1 0).U y ^ 2 / triA T 1 0 + (ballTriJPiece T 1 1).U y ^ 2 / triA T 1 1 + (ballTriJPiece T 1 2).U y ^ 2 / triA T 1 2) / (ballTriWP T).w y)) +
        θ₂ * (ppw3dBartaPotential (triA T 2 0) (triA T 2 1) (triA T 2 2) (triC T 2 0) (triC T 2 1) (triC T 2 2) y -
          (Real.pi ^ 2 * (ballTriWP T).w y +
            (1 / 2 : ℝ) * (triA T 2 0 * (ballTriWP T).w11 y + triA T 2 1 * (ballTriWP T).w22 y + triA T 2 2 * (ballTriWP T).w33 y) +
            ((ballTriJPiece T 2 0).dU y + (ballTriJPiece T 2 1).dU y + (ballTriJPiece T 2 2).dU y) +
            ((ballTriJPiece T 2 0).U y ^ 2 / triA T 2 0 + (ballTriJPiece T 2 1).U y ^ 2 / triA T 2 1 + (ballTriJPiece T 2 2).U y ^ 2 / triA T 2 2) / (ballTriWP T).w y)) := by
      conv_lhs => rw [hw_lin]
      rw [hpot_b, hd1, hd2, hd3, ha₁_eq, ha₂_eq, ha₃_eq]; ring
    have h_op :
        a₁ * ((ballTriDP T θ₀ θ₁ θ₂ a₁ 0).dU y + ((ballTriDP T θ₀ θ₁ θ₂ a₁ 0).U y) ^ 2 / (ballTriWP T).w y) +
        a₂ * ((ballTriDP T θ₀ θ₁ θ₂ a₂ 1).dU y + ((ballTriDP T θ₀ θ₁ θ₂ a₂ 1).U y) ^ 2 / (ballTriWP T).w y) +
        a₃ * ((ballTriDP T θ₀ θ₁ θ₂ a₃ 2).dU y + ((ballTriDP T θ₀ θ₁ θ₂ a₃ 2).U y) ^ 2 / (ballTriWP T).w y) =
        (a₁ * (ballTriDP T θ₀ θ₁ θ₂ a₁ 0).dU y +
         a₂ * (ballTriDP T θ₀ θ₁ θ₂ a₂ 1).dU y +
         a₃ * (ballTriDP T θ₀ θ₁ θ₂ a₃ 2).dU y) +
        (a₁ * (((ballTriDP T θ₀ θ₁ θ₂ a₁ 0).U y) ^ 2 / (ballTriWP T).w y) +
         a₂ * (((ballTriDP T θ₀ θ₁ θ₂ a₂ 1).U y) ^ 2 / (ballTriWP T).w y) +
         a₃ * (((ballTriDP T θ₀ θ₁ θ₂ a₃ 2).U y) ^ 2 / (ballTriWP T).w y)) := by ring
    linarith [hp1, hp2, hp3, h_op, h_id, hcomb0, hcomb1, hcomb2]
  obtain ⟨W, hW⟩ := barta_deficit_nonneg_of_pieces ha₁ ha₂ ha₃ c₁ c₂ c₃
    zero_lt_one zero_lt_one zero_lt_one (ballTriWP T)
    (ballTriDP T θ₀ θ₁ θ₂ a₁ 0) (ballTriDP T θ₀ θ₁ θ₂ a₂ 1) (ballTriDP T θ₀ θ₁ θ₂ a₃ 2)
    hw_nn hU0 hpt_pos
    (fun y _ hw0 => by
      have hge := hge_of_w0 y hw0
      obtain ⟨_, hw11, hw22, hw33⟩ := ballTriWP_ge T hge
      refine ⟨hw11, hw22, hw33, ?_, ?_, ?_, ?_⟩
      · rw [(hDP_eval a₁ 0 y).2, (ballTriJPiece_ge T 0 0 hge).2,
          (ballTriJPiece_ge T 1 0 hge).2, (ballTriJPiece_ge T 2 0 hge).2]; ring
      · rw [(hDP_eval a₂ 1 y).2, (ballTriJPiece_ge T 0 1 hge).2,
          (ballTriJPiece_ge T 1 1 hge).2, (ballTriJPiece_ge T 2 1 hge).2]; ring
      · rw [(hDP_eval a₃ 2 y).2, (ballTriJPiece_ge T 0 2 hge).2,
          (ballTriJPiece_ge T 1 2 hge).2, (ballTriJPiece_ge T 2 2 hge).2]; ring
      · have hs_ge : 1 ≤ ellSum3 (triR T 0) (triR T 1) (triR T 2) y := by
          rw [hR0_1, hR1_1, hR2_1]; unfold ellSum3; rw [ellCoord3_one]; exact hge
        have hv0 := tri_exterior_vertex_potential_pos hpqD hverts
          (by rw [hR0_1]) (by rw [hR1_1]) (by rw [hR2_1]) 0 (hV 0).1 hs_ge
        have hv1 := tri_exterior_vertex_potential_pos hpqD hverts
          (by rw [hR0_1]) (by rw [hR1_1]) (by rw [hR2_1]) 1 (hV 1).1 hs_ge
        have hv2 := tri_exterior_vertex_potential_pos hpqD hverts
          (by rw [hR0_1]) (by rw [hR1_1]) (by rw [hR2_1]) 2 (hV 2).1 hs_ge
        rw [ha₁_eq, ha₂_eq, ha₃_eq, ppw3dBartaPotential_barycentric T hθ_sum y]
        linarith [mul_nonneg hθ₀ hv0.le, mul_nonneg hθ₁ hv1.le, mul_nonneg hθ₂ hv2.le])
  exact ⟨1, 1, 1, c₁, c₂, c₃, W, hc_sum, hW⟩

/-! ### Top-Level Outer-Ellipsoid Triangle Pieces and Evaluation Lemmas -/

private def outerTriWP (T : TriCertData3D)
    (hR0 : 0 < triR T 0) (hR1 : 0 < triR T 1) (hR2 : 0 < triR T 2) :
    WeightPiece3 (triR T 0) (triR T 1) (triR T 2) :=
  (WeightPiece3.smul (certCoeff3D T.cwInt (T.denom : ℝ) 0)
    (besselWeightPiece3 (triR T 0) (triR T 1) (triR T 2))).add
    (truncPoly3WeightCubePiece3 (triR T 0) (triR T 1) (triR T 2)
      (triR T 0) (triR T 1) (triR T 2) hR0 hR1 hR2
      (Or.inr ⟨rfl, rfl, rfl⟩) 1 T.cwInt (T.denom : ℝ))

private def outerTriJPiece (T : TriCertData3D)
    (hR0 : 0 < triR T 0) (hR1 : 0 < triR T 1) (hR2 : 0 < triR T 2)
    (vi k : Fin 3) : DriftPiece3 k (triR T 0) (triR T 1) (triR T 2) :=
  if triFluxActive T vi k then
    let ck := triFluxArr T vi k
    let den := (T.denom : ℝ)
    (DriftPiece3.smul (certCoeff3D ck den 0)
      (besselDriftPiece3 k (triR T 0) (triR T 1) (triR T 2))).add
      (truncPoly3Drift2Piece3 k (triR T 0) (triR T 1) (triR T 2)
        (triR T 0) (triR T 1) (triR T 2) hR0 hR1 hR2
        (Or.inr ⟨rfl, rfl, rfl⟩) 1 ck den)
  else DriftPiece3.zero k (triR T 0) (triR T 1) (triR T 2)

private def outerTriDP (T : TriCertData3D)
    (hR0 : 0 < triR T 0) (hR1 : 0 < triR T 1) (hR2 : 0 < triR T 2)
    (θ₀ θ₁ θ₂ ak : ℝ) (k : Fin 3) : DriftPiece3 k (triR T 0) (triR T 1) (triR T 2) :=
  DriftPiece3.smul (1 / ak)
    ((DriftPiece3.smul θ₀ (outerTriJPiece T hR0 hR1 hR2 0 k)).add
      ((DriftPiece3.smul θ₁ (outerTriJPiece T hR0 hR1 hR2 1 k)).add
        (DriftPiece3.smul θ₂ (outerTriJPiece T hR0 hR1 hR2 2 k))))

private lemma outerTriWP_ge (T : TriCertData3D)
    (hR0 : 0 < triR T 0) (hR1 : 0 < triR T 1) (hR2 : 0 < triR T 2)
    {y : Space3} (hs_ge : 1 ≤ ellSum3 (triR T 0) (triR T 1) (triR T 2) y)
    (ht_ge : 1 ≤ normSq3 y) :
    (outerTriWP T hR0 hR1 hR2).w y = 0 ∧
    (outerTriWP T hR0 hR1 hR2).w11 y = 0 ∧
    (outerTriWP T hR0 hR1 hR2).w22 y = 0 ∧
    (outerTriWP T hR0 hR1 hR2).w33 y = 0 := by
  have hnot : ¬ (normSq3 y < 1) := not_lt.mpr ht_ge
  have hsl_not : ¬ (0 < ellSlack3 (triR T 0) (triR T 1) (triR T 2) y) := by
    unfold ellSlack3 ellSum3 at *; linarith
  have hpos0 : posPartCube3 (ellSlack3 (triR T 0) (triR T 1) (triR T 2) y) = 0 :=
    posPartCube3_eq_zero_of_nonpos (by unfold ellSlack3 ellSum3 at *; linarith)
  unfold outerTriWP
  dsimp only [WeightPiece3.add, WeightPiece3.smul, truncPoly3WeightCubePiece3,
    truncEllWeightCubePiece3, truncEllWeightCube3, truncEllWeightCubeDkk3]
  obtain ⟨hw0, hw11, hw22, hw33⟩ := besselWeightPiece3_eval (triR T 0) (triR T 1) (triR T 2) y
  rw [hw0, besselBaseW3_eq_zero_of_ge_one ht_ge, hw11, hw22, hw33, hpos0]
  simp only [hnot, hsl_not, ↓reduceIte]
  exact ⟨by ring, by ring, by ring, by ring⟩

private lemma outerTriJPiece_ge (T : TriCertData3D)
    (hR0 : 0 < triR T 0) (hR1 : 0 < triR T 1) (hR2 : 0 < triR T 2)
    (vi k : Fin 3) {y : Space3}
    (hs_ge : 1 ≤ ellSum3 (triR T 0) (triR T 1) (triR T 2) y)
    (ht_ge : 1 ≤ normSq3 y) :
    (outerTriJPiece T hR0 hR1 hR2 vi k).U y = 0 ∧
    (outerTriJPiece T hR0 hR1 hR2 vi k).dU y = 0 := by
  have hnot : ¬ (normSq3 y < 1) := not_lt.mpr ht_ge
  have hsl_not : ¬ (0 < ellSlack3 (triR T 0) (triR T 1) (triR T 2) y) := by
    unfold ellSlack3 ellSum3 at *; linarith
  have hp0 : posPartSq3 (ellSlack3 (triR T 0) (triR T 1) (triR T 2) y) = 0 :=
    posPartSq3_eq_zero_of_nonpos (by unfold ellSlack3 ellSum3 at *; linarith)
  unfold outerTriJPiece
  by_cases hact : triFluxActive T vi k = true
  · rw [ite_pos3 hact]
    dsimp only [DriftPiece3.add, DriftPiece3.smul, truncPoly3Drift2Piece3,
      truncEllDrift2Piece3, truncEllDrift2_3, truncEllDrift2D_3]
    rw [(besselDriftPiece3_eval k (triR T 0) (triR T 1) (triR T 2) y).1,
        (besselDriftPiece3_eval k (triR T 0) (triR T 1) (triR T 2) y).2]
    simp only [hnot, hsl_not, ↓reduceIte, hp0]
    exact ⟨by ring, by ring⟩
  · rw [ite_neg3 hact]; exact ⟨rfl, rfl⟩

private lemma outerTri_zoneB_identity (T : TriCertData3D)
    (hR0 : 0 < triR T 0) (hR1 : 0 < triR T 1) (hR2 : 0 < triR T 2)
    (vi : Fin 3) {y : Space3}
    (hlt : normSq3 y < 1)
    (hsl_pos : 0 < ellSlack3 (triR T 0) (triR T 1) (triR T 2) y)
    (hw_ne : (outerTriWP T hR0 hR1 hR2).w y ≠ 0) :
    ppw3dBartaPotential (triA T vi 0) (triA T vi 1) (triA T vi 2)
      (triC T vi 0) (triC T vi 1) (triC T vi 2) y -
    (Real.pi ^ 2 * (outerTriWP T hR0 hR1 hR2).w y +
      (1 / 2 : ℝ) * (triA T vi 0 * (outerTriWP T hR0 hR1 hR2).w11 y +
        triA T vi 1 * (outerTriWP T hR0 hR1 hR2).w22 y +
        triA T vi 2 * (outerTriWP T hR0 hR1 hR2).w33 y) +
      ((outerTriJPiece T hR0 hR1 hR2 vi 0).dU y +
       (outerTriJPiece T hR0 hR1 hR2 vi 1).dU y +
       (outerTriJPiece T hR0 hR1 hR2 vi 2).dU y) +
      ((outerTriJPiece T hR0 hR1 hR2 vi 0).U y ^ 2 / triA T vi 0 +
       (outerTriJPiece T hR0 hR1 hR2 vi 1).U y ^ 2 / triA T vi 1 +
       (outerTriJPiece T hR0 hR1 hR2 vi 2).U y ^ 2 / triA T vi 2) /
        (outerTriWP T hR0 hR1 hR2).w y) =
    outerTriEvalZoneBNum T vi (normSq3 y) (rayU3 y) / (outerTriWP T hR0 hR1 hR2).w y := by
  have hu_ne : 1 - normSq3 y ≠ 0 := ne_of_gt (by linarith)
  have hYs := normSq3_mul_rayU3 y
  have hEps : ellCoord3 (triR T 0) (triR T 1) (triR T 2) y =
      (y.1 ^ 2 / (triR T 0) ^ 2, y.2.1 ^ 2 / (triR T 1) ^ 2, y.2.2 ^ 2 / (triR T 2) ^ 2) :=
    ellCoord3_div _ _ _ y
  have hsl_eq : ellSlack3 (triR T 0) (triR T 1) (triR T 2) y =
      1 - (y.1 ^ 2 / (triR T 0) ^ 2 + y.2.1 ^ 2 / (triR T 1) ^ 2 + y.2.2 ^ 2 / (triR T 2) ^ 2) := by
    unfold ellSlack3; rw [hEps]
  have hpos2 : posPartSq3 (ellSlack3 (triR T 0) (triR T 1) (triR T 2) y) =
      (ellSlack3 (triR T 0) (triR T 1) (triR T 2) y) ^ 2 :=
    posPartSq3_eq_sq_of_nonneg hsl_pos.le
  have hpos3 : posPartCube3 (ellSlack3 (triR T 0) (triR T 1) (triR T 2) y) =
      (ellSlack3 (triR T 0) (triR T 1) (triR T 2) y) ^ 3 :=
    posPartCube3_eq_cube_of_nonneg hsl_pos.le
  have hw_exp : (outerTriWP T hR0 hR1 hR2).w y =
      certCoeff3D T.cwInt (T.denom : ℝ) 0 * (1 - normSq3 y * (besselP3 (normSq3 y)) ^ 2) +
        (ellSlack3 (triR T 0) (triR T 1) (triR T 2) y) ^ 3 *
          poly3DP 1 T.cwInt (T.denom : ℝ) (ellCoord3 (triR T 0) (triR T 1) (triR T 2) y) := by
    unfold outerTriWP
    dsimp only [WeightPiece3.add, WeightPiece3.smul, truncPoly3WeightCubePiece3,
      truncEllWeightCubePiece3, truncEllWeightCube3]
    rw [(besselWeightPiece3_eval _ _ _ y).1, besselBaseW3_eq_of_lt_one hlt, hpos3]
    unfold besselHw0_3; field_simp [hu_ne]
  have hJ_dU : ∀ k : Fin 3,
      (outerTriJPiece T hR0 hR1 hR2 vi k).dU y =
        if triFluxActive T vi k then
          let ck := triFluxArr T vi k
          let den := (T.denom : ℝ)
          let ck0 := certCoeff3D ck den 0
          let Eps := ellCoord3 (triR T 0) (triR T 1) (triR T 2) y
          let uE := ellSlack3 (triR T 0) (triR T 1) (triR T 2) y
          let M := poly3DP 1 ck den Eps
          let Mk := poly3DDk k 1 ck den Eps
          ck0 * 2 * besselU0_3 (normSq3 y) + ck0 * 4 * besselU0D1_3 (normSq3 y) * (coord3 k y) ^ 2 +
            uE ^ 2 * M + 2 * coord3 k Eps * (-2 * uE * M + uE ^ 2 * Mk)
        else 0 := by
    intro k
    unfold outerTriJPiece
    by_cases hact : triFluxActive T vi k = true
    · rw [ite_pos3 hact, ite_pos3 hact]
      dsimp only [DriftPiece3.add, DriftPiece3.smul, truncPoly3Drift2Piece3,
        truncEllDrift2Piece3, truncEllDrift2D_3]
      rw [(besselDriftPiece3_eval k _ _ _ y).2, ite_pos3 hlt, ite_pos3 hsl_pos]; ring
    · rw [ite_neg3 hact, ite_neg3 hact]; rfl
  have hJ_sq : ∀ k : Fin 3,
      (outerTriJPiece T hR0 hR1 hR2 vi k).U y ^ 2 / triA T vi k =
        if triFluxActive T vi k then
          let ck := triFluxArr T vi k
          let den := (T.denom : ℝ)
          let ck0 := certCoeff3D ck den 0
          let Eps := ellCoord3 (triR T 0) (triR T 1) (triR T 2) y
          let uE := ellSlack3 (triR T 0) (triR T 1) (triR T 2) y
          let M := poly3DP 1 ck den Eps
          (coord3 k y) ^ 2 * (ck0 * 2 * besselU0_3 (normSq3 y) + uE ^ 2 * M) ^ 2 / triA T vi k
        else 0 := by
    intro k
    unfold outerTriJPiece
    by_cases hact : triFluxActive T vi k = true
    · rw [ite_pos3 hact, ite_pos3 hact]
      dsimp only [DriftPiece3.add, DriftPiece3.smul, truncPoly3Drift2Piece3,
        truncEllDrift2Piece3, truncEllDrift2_3]
      rw [(besselDriftPiece3_eval k _ _ _ y).1, ite_pos3 hlt, hpos2]
      unfold besselU0_3; ring
    · rw [ite_neg3 hact, ite_neg3 hact]; dsimp [DriftPiece3.zero]; simp
  rw [ppw3dBartaPotential_lt_one _ _ _ _ _ _ hlt,
      hJ_sq 0, hJ_sq 1, hJ_sq 2, hJ_dU 0, hJ_dU 1, hJ_dU 2]
  -- Split `outerTriEvalZoneBNum / W_val = (Wpot + Lw - dJ_sum) - Jsq_sum / W_val` so `W_val` cancels!
  rw [hw_exp] at hw_ne ⊢
  unfold outerTriEvalZoneBNum
  rw [hYs]
  dsimp only
  rw [hEps, hsl_eq] at hw_ne ⊢
  have hsplit : ∀ (Wv Lin Jsq : ℝ), Wv ≠ 0 → (Wv * Lin - Jsq) / Wv = Lin - Jsq / Wv := by
    intro Wv Lin Jsq hne; field_simp [hne]
  rw [hsplit _ _ _ hw_ne]
  unfold outerTriWP
  dsimp only [WeightPiece3.add, WeightPiece3.smul, truncPoly3WeightCubePiece3,
    truncEllWeightCubePiece3, truncEllWeightCubeDkk3]
  rw [(besselWeightPiece3_eval _ _ _ y).2.1, (besselWeightPiece3_eval _ _ _ y).2.2.1,
      (besselWeightPiece3_eval _ _ _ y).2.2.2]
  simp only [hlt, hsl_pos, ↓reduceIte]
  have hc0 : coord3 0 y = y.1 := rfl
  have hc1 : coord3 1 y = y.2.1 := rfl
  have hc2 : coord3 2 y = y.2.2 := rfl
  have hce0 : coord3 ⟨0, by decide⟩ (ellCoord3 (triR T 0) (triR T 1) (triR T 2) y) = y.1 ^ 2 / (triR T 0) ^ 2 := by
    rw [hEps]; rfl
  have hce1 : coord3 ⟨1, by decide⟩ (ellCoord3 (triR T 0) (triR T 1) (triR T 2) y) = y.2.1 ^ 2 / (triR T 1) ^ 2 := by
    rw [hEps]; rfl
  have hce2 : coord3 ⟨2, by decide⟩ (ellCoord3 (triR T 0) (triR T 1) (triR T 2) y) = y.2.2 ^ 2 / (triR T 2) ^ 2 := by
    rw [hEps]; rfl
  have hcm0 : ∀ a b c : ℝ, coord3 0 (a, b, c) = a := fun _ _ _ => rfl
  have hcm1 : ∀ a b c : ℝ, coord3 1 (a, b, c) = b := fun _ _ _ => rfl
  have hcm2 : ∀ a b c : ℝ, coord3 2 (a, b, c) = c := fun _ _ _ => rfl
  rw [hc0, hc1, hc2, hce0, hce1, hce2, hEps, hsl_eq]
  simp only [hcm0, hcm1, hcm2, sum_fin3, vec3_0, vec3_1, vec3_2,
    poly3DDk_0, poly3DDk_1, poly3DDk_2, poly3DDkk_0, poly3DDkk_1, poly3DDkk_2]
  have hdivR : ∀ (a R : ℝ), (1 / R) ^ 2 * a = a / R ^ 2 := fun a R => by ring
  rw [hdivR, hdivR, hdivR]
  ring

private lemma outerTri_zoneA_identity (T : TriCertData3D)
    (hR0 : 0 < triR T 0) (hR1 : 0 < triR T 1) (hR2 : 0 < triR T 2)
    (vi : Fin 3) {y : Space3}
    (hge : 1 ≤ normSq3 y)
    (hs_pos : 0 < ellSum3 (triR T 0) (triR T 1) (triR T 2) y)
    (hs_lt : ellSum3 (triR T 0) (triR T 1) (triR T 2) y < 1)
    (hPw_ne : outerTriEvalPw T (ellSum3 (triR T 0) (triR T 1) (triR T 2) y)
      (ellU3 (triR T 0) (triR T 1) (triR T 2) y) ≠ 0) :
    ppw3dBartaPotential (triA T vi 0) (triA T vi 1) (triA T vi 2)
      (triC T vi 0) (triC T vi 1) (triC T vi 2) y -
    (Real.pi ^ 2 * (outerTriWP T hR0 hR1 hR2).w y +
      (1 / 2 : ℝ) * (triA T vi 0 * (outerTriWP T hR0 hR1 hR2).w11 y +
        triA T vi 1 * (outerTriWP T hR0 hR1 hR2).w22 y +
        triA T vi 2 * (outerTriWP T hR0 hR1 hR2).w33 y) +
      ((outerTriJPiece T hR0 hR1 hR2 vi 0).dU y +
       (outerTriJPiece T hR0 hR1 hR2 vi 1).dU y +
       (outerTriJPiece T hR0 hR1 hR2 vi 2).dU y) +
      ((outerTriJPiece T hR0 hR1 hR2 vi 0).U y ^ 2 / triA T vi 0 +
       (outerTriJPiece T hR0 hR1 hR2 vi 1).U y ^ 2 / triA T vi 1 +
       (outerTriJPiece T hR0 hR1 hR2 vi 2).U y ^ 2 / triA T vi 2) /
        (outerTriWP T hR0 hR1 hR2).w y) =
    outerTriEvalZoneANum T vi (ellSum3 (triR T 0) (triR T 1) (triR T 2) y)
      (ellU3 (triR T 0) (triR T 1) (triR T 2) y) /
      ((normSq3 y) ^ 2 *
        outerTriEvalPw T (ellSum3 (triR T 0) (triR T 1) (triR T 2) y)
          (ellU3 (triR T 0) (triR T 1) (triR T 2) y)) := by
  have ht_pos : 0 < normSq3 y := lt_of_lt_of_le zero_lt_one hge
  have hnot : ¬ (normSq3 y < 1) := not_lt.mpr hge
  have hsl_eq : ellSlack3 (triR T 0) (triR T 1) (triR T 2) y =
      1 - ellSum3 (triR T 0) (triR T 1) (triR T 2) y := rfl
  have hsl_pos : 0 < ellSlack3 (triR T 0) (triR T 1) (triR T 2) y := by rw [hsl_eq]; linarith
  have huE_ne : 1 - ellSum3 (triR T 0) (triR T 1) (triR T 2) y ≠ 0 := ne_of_gt (by linarith)
  have hEps := (ellSum3_mul_ellU3 hs_pos).symm
  have hec := ellCoord3_div (triR T 0) (triR T 1) (triR T 2) y
  generalize hs_gen : ellSum3 (triR T 0) (triR T 1) (triR T 2) y = s at hs_pos hs_lt hsl_eq huE_ne hEps hPw_ne ⊢
  generalize heh_gen : ellU3 (triR T 0) (triR T 1) (triR T 2) y = eh at hEps hPw_ne ⊢
  have hy1 : y.1 ^ 2 = (triR T 0) ^ 2 * (s * eh.1) := by
    have h1 : s * eh.1 = y.1 ^ 2 / (triR T 0) ^ 2 :=
      (congr_arg Prod.fst hEps).symm.trans (congr_arg Prod.fst hec)
    field_simp [hR0.ne'] at h1; linarith
  have hy2 : y.2.1 ^ 2 = (triR T 1) ^ 2 * (s * eh.2.1) := by
    have h1 : s * eh.2.1 = y.2.1 ^ 2 / (triR T 1) ^ 2 :=
      (congr_arg (fun p => p.2.1) hEps).symm.trans (congr_arg (fun p => p.2.1) hec)
    field_simp [hR1.ne'] at h1; linarith
  have hy3 : y.2.2 ^ 2 = (triR T 2) ^ 2 * (s * eh.2.2) := by
    have h1 : s * eh.2.2 = y.2.2 ^ 2 / (triR T 2) ^ 2 :=
      (congr_arg (fun p => p.2.2) hEps).symm.trans (congr_arg (fun p => p.2.2) hec)
    field_simp [hR2.ne'] at h1; linarith
  have hpos2 : posPartSq3 (ellSlack3 (triR T 0) (triR T 1) (triR T 2) y) = (1 - s) ^ 2 := by
    rw [hsl_eq]; exact posPartSq3_eq_sq_of_nonneg (by linarith)
  have hpos3 : posPartCube3 (ellSlack3 (triR T 0) (triR T 1) (triR T 2) y) = (1 - s) ^ 3 := by
    rw [hsl_eq]; exact posPartCube3_eq_cube_of_nonneg (by linarith)
  have hw_val : (outerTriWP T hR0 hR1 hR2).w y = (1 - s) ^ 3 * outerTriEvalPw T s eh := by
    unfold outerTriWP outerTriEvalPw
    dsimp only [WeightPiece3.add, WeightPiece3.smul, truncPoly3WeightCubePiece3,
      truncEllWeightCubePiece3, truncEllWeightCube3]
    rw [(besselWeightPiece3_eval _ _ _ y).1, besselBaseW3_eq_zero_of_ge_one hge, hpos3, hEps]
    ring
  have hJ_dU : ∀ k : Fin 3,
      (outerTriJPiece T hR0 hR1 hR2 vi k).dU y =
        if triFluxActive T vi k then
          let ck := triFluxArr T vi k
          let den := (T.denom : ℝ)
          let Eps := (s * eh.1, s * eh.2.1, s * eh.2.2)
          let uE := 1 - s
          let M := poly3DP 1 ck den Eps
          let Mk := poly3DDk k 1 ck den Eps
          uE ^ 2 * M + 2 * coord3 k Eps * (-2 * uE * M + uE ^ 2 * Mk)
        else 0 := by
    intro k
    unfold outerTriJPiece
    by_cases hact : triFluxActive T vi k = true
    · rw [ite_pos3 hact, ite_pos3 hact]
      dsimp only [DriftPiece3.add, DriftPiece3.smul, truncPoly3Drift2Piece3,
        truncEllDrift2Piece3, truncEllDrift2D_3]
      rw [(besselDriftPiece3_eval k _ _ _ y).2, ite_neg3 hnot, ite_pos3 hsl_pos, hsl_eq, hEps]
      ring
    · rw [ite_neg3 hact, ite_neg3 hact]; rfl
  have hJ_sq : ∀ k : Fin 3,
      ((outerTriJPiece T hR0 hR1 hR2 vi k).U y ^ 2 / triA T vi k) /
        ((1 - s) ^ 3 * outerTriEvalPw T s eh) =
        (1 - s) * (if triFluxActive T vi k then
          let ck := triFluxArr T vi k
          let den := (T.denom : ℝ)
          let Eps := (s * eh.1, s * eh.2.1, s * eh.2.2)
          let M := poly3DP 1 ck den Eps
          (coord3 k y) ^ 2 * M ^ 2 / triA T vi k
        else 0) / outerTriEvalPw T s eh := by
    intro k
    unfold outerTriJPiece
    by_cases hact : triFluxActive T vi k = true
    · rw [ite_pos3 hact, ite_pos3 hact]
      dsimp only [DriftPiece3.add, DriftPiece3.smul, truncPoly3Drift2Piece3,
        truncEllDrift2Piece3, truncEllDrift2_3]
      rw [(besselDriftPiece3_eval k _ _ _ y).1, ite_neg3 hnot, hpos2, hEps]
      field_simp [huE_ne, hPw_ne]; ring
    · rw [ite_neg3 hact, ite_neg3 hact]; dsimp [DriftPiece3.zero]; simp
  have hdiv_add :
      ((outerTriJPiece T hR0 hR1 hR2 vi 0).U y ^ 2 / triA T vi 0 +
       (outerTriJPiece T hR0 hR1 hR2 vi 1).U y ^ 2 / triA T vi 1 +
       (outerTriJPiece T hR0 hR1 hR2 vi 2).U y ^ 2 / triA T vi 2) /
        (outerTriWP T hR0 hR1 hR2).w y =
      ((outerTriJPiece T hR0 hR1 hR2 vi 0).U y ^ 2 / triA T vi 0) / ((1 - s) ^ 3 * outerTriEvalPw T s eh) +
      ((outerTriJPiece T hR0 hR1 hR2 vi 1).U y ^ 2 / triA T vi 1) / ((1 - s) ^ 3 * outerTriEvalPw T s eh) +
      ((outerTriJPiece T hR0 hR1 hR2 vi 2).U y ^ 2 / triA T vi 2) / ((1 - s) ^ 3 * outerTriEvalPw T s eh) := by
    rw [hw_val]; ring
  have hpot_div : ppw3dBartaPotential (triA T vi 0) (triA T vi 1) (triA T vi 2)
      (triC T vi 0) (triC T vi 1) (triC T vi 2) y =
      (((ppwDelta3 + triC T vi 0) * normSq3 y * y.1 ^ 2 + (triA T vi 0 - 3) * y.1 ^ 2) +
       ((ppwDelta3 + triC T vi 1) * normSq3 y * y.2.1 ^ 2 + (triA T vi 1 - 3) * y.2.1 ^ 2) +
       ((ppwDelta3 + triC T vi 2) * normSq3 y * y.2.2 ^ 2 + (triA T vi 2 - 3) * y.2.2 ^ 2)) /
      (normSq3 y) ^ 2 := by
    rw [← ppw3dBartaPotential_ge_one_mul_tSq hge]; field_simp [ht_pos.ne']
  rw [hpot_div, hdiv_add, hJ_sq 0, hJ_sq 1, hJ_sq 2, hJ_dU 0, hJ_dU 1, hJ_dU 2, hw_val]
  unfold outerTriWP
  dsimp only [WeightPiece3.add, WeightPiece3.smul, truncPoly3WeightCubePiece3,
    truncEllWeightCubePiece3, truncEllWeightCubeDkk3]
  rw [(besselWeightPiece3_eval _ _ _ y).2.1, (besselWeightPiece3_eval _ _ _ y).2.2.1,
      (besselWeightPiece3_eval _ _ _ y).2.2.2]
  simp only [hnot, hsl_pos, ↓reduceIte]
  rw [hsl_eq, hEps]
  have hc0 : coord3 0 y = y.1 := rfl
  have hc1 : coord3 1 y = y.2.1 := rfl
  have hc2 : coord3 2 y = y.2.2 := rfl
  have hce0 : coord3 ⟨0, by decide⟩ (s * eh.1, s * eh.2.1, s * eh.2.2) = s * eh.1 := rfl
  have hce1 : coord3 ⟨1, by decide⟩ (s * eh.1, s * eh.2.1, s * eh.2.2) = s * eh.2.1 := rfl
  have hce2 : coord3 ⟨2, by decide⟩ (s * eh.1, s * eh.2.1, s * eh.2.2) = s * eh.2.2 := rfl
  have hce0' : coord3 0 (s * eh.1, s * eh.2.1, s * eh.2.2) = s * eh.1 := rfl
  have hce1' : coord3 1 (s * eh.1, s * eh.2.1, s * eh.2.2) = s * eh.2.1 := rfl
  have hce2' : coord3 2 (s * eh.1, s * eh.2.1, s * eh.2.2) = s * eh.2.2 := rfl
  rw [hc0, hc1, hc2, hce0, hce1, hce2, hce0', hce1', hce2']
  have ht_exp : normSq3 y = (triR T 0) ^ 2 * (s * eh.1) + (triR T 1) ^ 2 * (s * eh.2.1) + (triR T 2) ^ 2 * (s * eh.2.2) := by
    change y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2 = _; rw [hy1, hy2, hy3]
  generalize ht_gen : normSq3 y = T_v at ht_pos ht_exp ⊢
  rw [hy1, hy2, hy3]
  -- Split `outerTriEvalZoneANum / (T_v² * Pw) = T2_W / T_v² + (Lw - dJ_sum) - uE * Jred_sq_sum / Pw`!
  unfold outerTriEvalZoneANum
  unfold outerTriEvalPw at hPw_ne ⊢
  dsimp only at hPw_ne ⊢
  simp only [sum_fin3, vec3_0, vec3_1, vec3_2,
    poly3DDk_0, poly3DDk_1, poly3DDk_2, poly3DDkk_0, poly3DDkk_1, poly3DDkk_2]
  rw [← ht_exp]
  have hsplit : ∀ (Pw T2W Tv LwD Jsq uE : ℝ), Tv ≠ 0 → Pw ≠ 0 →
      (Pw * (T2W + Tv ^ 2 * LwD) - uE * Tv ^ 2 * Jsq) / (Tv ^ 2 * Pw) =
        T2W / Tv ^ 2 + LwD - uE * Jsq / Pw := by
    intro Pw T2W Tv LwD Jsq uE hTv hPw
    field_simp [hTv, hPw]
  rw [hsplit _ _ _ _ _ _ ht_pos.ne' hPw_ne]
  have hdivR : ∀ (a R : ℝ), (1 / R) ^ 2 * a = a / R ^ 2 := fun a R => by ring
  rw [hdivR, hdivR, hdivR]
  ring

private lemma outer_tri_barta_witness3 {T : TriCertData3D} (hT : OuterTriCert3D T)
    {θ₀ θ₁ θ₂ a₁ a₂ a₃ : ℝ}
    (hθ₀ : 0 ≤ θ₀) (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂) (hθ_sum : θ₀ + θ₁ + θ₂ = 1)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (ha₁_eq : a₁ = θ₀ * triA T 0 0 + θ₁ * triA T 1 0 + θ₂ * triA T 2 0)
    (ha₂_eq : a₂ = θ₀ * triA T 0 1 + θ₁ * triA T 1 1 + θ₂ * triA T 2 1)
    (ha₃_eq : a₃ = θ₀ * triA T 0 2 + θ₁ * triA T 1 2 + θ₂ * triA T 2 2) :
    ∃ (R₁ R₂ R₃ c₁ c₂ c₃ : ℝ) (W : AnisotropicBartaWitness3 R₁ R₂ R₃),
      c₁ + c₂ + c₃ = 0 ∧
      ∀ y : Space3, y ∉ bartaSurfaceSet3 R₁ R₂ R₃ →
        0 ≤ ppw3dBartaPotential a₁ a₂ a₃ c₁ c₂ c₃ y - ppw3dBartaOp a₁ a₂ a₃ W y := by
  obtain ⟨_, hpqD, hrDen, _, hr0_gt, hr1_gt, hr2_gt, hverts, hact_iff, hcw0_nn, hPw_pos, hV⟩ := hT
  have hrDen_r : (0 : ℝ) < (T.rDen : ℝ) := by exact_mod_cast hrDen
  have hR0_gt1 : 1 < triR T 0 := by
    change 1 < (T.rNum0 : ℝ) / (T.rDen : ℝ); exact (one_lt_div hrDen_r).mpr (by exact_mod_cast hr0_gt)
  have hR1_gt1 : 1 < triR T 1 := by
    change 1 < (T.rNum1 : ℝ) / (T.rDen : ℝ); exact (one_lt_div hrDen_r).mpr (by exact_mod_cast hr1_gt)
  have hR2_gt1 : 1 < triR T 2 := by
    change 1 < (T.rNum2 : ℝ) / (T.rDen : ℝ); exact (one_lt_div hrDen_r).mpr (by exact_mod_cast hr2_gt)
  have hR0 : 0 < triR T 0 := lt_trans zero_lt_one hR0_gt1
  have hR1 : 0 < triR T 1 := lt_trans zero_lt_one hR1_gt1
  have hR2 : 0 < triR T 2 := lt_trans zero_lt_one hR2_gt1
  let c₁ : ℝ := θ₀ * triC T 0 0 + θ₁ * triC T 1 0 + θ₂ * triC T 2 0
  let c₂ : ℝ := θ₀ * triC T 0 1 + θ₁ * triC T 1 1 + θ₂ * triC T 2 1
  let c₃ : ℝ := θ₀ * triC T 0 2 + θ₁ * triC T 1 2 + θ₂ * triC T 2 2
  have hc_sum : c₁ + c₂ + c₃ = 0 := by
    dsimp [c₁, c₂, c₃]
    linear_combination θ₀ * triC_sum_zero T 0 + θ₁ * triC_sum_zero T 1 + θ₂ * triC_sum_zero T 2
  have hs_le_t : ∀ y : Space3, ellSum3 (triR T 0) (triR T 1) (triR T 2) y ≤ normSq3 y := by
    intro y
    unfold ellSum3 normSq3
    rw [ellCoord3_div]
    have p0 : y.1 ^ 2 / (triR T 0) ^ 2 ≤ y.1 ^ 2 := div_le_self (sq_nonneg _) (by nlinarith)
    have p1 : y.2.1 ^ 2 / (triR T 1) ^ 2 ≤ y.2.1 ^ 2 := div_le_self (sq_nonneg _) (by nlinarith)
    have p2 : y.2.2 ^ 2 / (triR T 2) ^ 2 ≤ y.2.2 ^ 2 := div_le_self (sq_nonneg _) (by nlinarith)
    linarith
  have hs_nonneg : ∀ y : Space3, 0 ≤ ellSum3 (triR T 0) (triR T 1) (triR T 2) y := by
    intro y; unfold ellSum3 ellCoord3; positivity
  have hPw_y_pos : ∀ y : Space3, ellSum3 (triR T 0) (triR T 1) (triR T 2) y < 1 →
      0 < poly3DP 1 T.cwInt (T.denom : ℝ) (ellCoord3 (triR T 0) (triR T 1) (triR T 2) y) := by
    intro y hs_lt
    rcases eq_or_lt_of_le (hs_nonneg y) with hs0 | hs_pos
    · have hec0 : ellCoord3 (triR T 0) (triR T 1) (triR T 2) y = (0, 0, 0) := by
        have hs0' : y.1 ^ 2 * (1 / triR T 0) ^ 2 + y.2.1 ^ 2 * (1 / triR T 1) ^ 2 +
            y.2.2 ^ 2 * (1 / triR T 2) ^ 2 = 0 := hs0.symm
        have p0 : 0 ≤ y.1 ^ 2 * (1 / triR T 0) ^ 2 := by positivity
        have p1 : 0 ≤ y.2.1 ^ 2 * (1 / triR T 1) ^ 2 := by positivity
        have p2 : 0 ≤ y.2.2 ^ 2 * (1 / triR T 2) ^ 2 := by positivity
        unfold ellCoord3
        exact Prod.ext (by linarith) (Prod.ext (by linarith) (by linarith))
      rw [hec0]
      have h0 : ((0 : ℝ) * 1, (0 : ℝ) * 0, (0 : ℝ) * 0) = ((0 : ℝ), (0 : ℝ), (0 : ℝ)) := by norm_num
      have hp := hPw_pos 0 ⟨le_rfl, zero_lt_one⟩ (1, 0, 0) ⟨zero_le_one, le_rfl, le_rfl, by norm_num⟩
      unfold outerTriEvalPw at hp
      rwa [h0] at hp
    · have hp := hPw_pos _ ⟨hs_pos.le, hs_lt⟩
        (ellU3 (triR T 0) (triR T 1) (triR T 2) y) (isSimplex3_ellU3 _ _ _ y)
      unfold outerTriEvalPw at hp
      rwa [ellSum3_mul_ellU3 hs_pos] at hp
  have hw_pos_of_s_lt : ∀ y : Space3, ellSum3 (triR T 0) (triR T 1) (triR T 2) y < 1 →
      0 < (outerTriWP T hR0 hR1 hR2).w y := by
    intro y hs_lt
    unfold outerTriWP
    dsimp only [WeightPiece3.add, WeightPiece3.smul, truncPoly3WeightCubePiece3,
      truncEllWeightCubePiece3, truncEllWeightCube3]
    rw [(besselWeightPiece3_eval _ _ _ y).1]
    have h1 : 0 ≤ certCoeff3D T.cwInt (T.denom : ℝ) 0 * besselBaseW3 y :=
      mul_nonneg hcw0_nn (besselBaseW3_nonneg y)
    have hpos3 : posPartCube3 (ellSlack3 (triR T 0) (triR T 1) (triR T 2) y) =
        (1 - ellSum3 (triR T 0) (triR T 1) (triR T 2) y) ^ 3 :=
      posPartCube3_eq_cube_of_nonneg (by unfold ellSlack3 ellSum3 at *; linarith)
    rw [hpos3]
    have h2 : 0 < (1 - ellSum3 (triR T 0) (triR T 1) (triR T 2) y) ^ 3 *
        poly3DP 1 T.cwInt (T.denom : ℝ) (ellCoord3 (triR T 0) (triR T 1) (triR T 2) y) :=
      mul_pos (pow_pos (by linarith) 3) (hPw_y_pos y hs_lt)
    linarith
  have hw_nn : ∀ y, 0 ≤ (outerTriWP T hR0 hR1 hR2).w y := by
    intro y
    rcases lt_or_ge (ellSum3 (triR T 0) (triR T 1) (triR T 2) y) 1 with hlt | hge
    · exact (hw_pos_of_s_lt y hlt).le
    · rw [(outerTriWP_ge T hR0 hR1 hR2 hge (le_trans hge (hs_le_t y))).1]
  have hs_ge_of_w0 : ∀ y, (outerTriWP T hR0 hR1 hR2).w y = 0 →
      1 ≤ ellSum3 (triR T 0) (triR T 1) (triR T 2) y := by
    intro y hw0
    by_contra hlt; push Not at hlt; linarith [hw_pos_of_s_lt y hlt]
  have hDP_eval : ∀ (ak : ℝ) (k : Fin 3) (y : Space3),
      (outerTriDP T hR0 hR1 hR2 θ₀ θ₁ θ₂ ak k).U y =
        (1 / ak) * (θ₀ * (outerTriJPiece T hR0 hR1 hR2 0 k).U y +
          θ₁ * (outerTriJPiece T hR0 hR1 hR2 1 k).U y +
          θ₂ * (outerTriJPiece T hR0 hR1 hR2 2 k).U y) ∧
      (outerTriDP T hR0 hR1 hR2 θ₀ θ₁ θ₂ ak k).dU y =
        (1 / ak) * (θ₀ * (outerTriJPiece T hR0 hR1 hR2 0 k).dU y +
          θ₁ * (outerTriJPiece T hR0 hR1 hR2 1 k).dU y +
          θ₂ * (outerTriJPiece T hR0 hR1 hR2 2 k).dU y) :=
    fun _ _ _ =>
      ⟨by unfold outerTriDP DriftPiece3.smul DriftPiece3.add; ring,
       by unfold outerTriDP DriftPiece3.smul DriftPiece3.add; ring⟩
  have hU0 : ∀ y, (outerTriWP T hR0 hR1 hR2).w y = 0 →
      (outerTriDP T hR0 hR1 hR2 θ₀ θ₁ θ₂ a₁ 0).U y = 0 ∧
      (outerTriDP T hR0 hR1 hR2 θ₀ θ₁ θ₂ a₂ 1).U y = 0 ∧
      (outerTriDP T hR0 hR1 hR2 θ₀ θ₁ θ₂ a₃ 2).U y = 0 := by
    intro y hw0
    have hs_ge := hs_ge_of_w0 y hw0
    have ht_ge := le_trans hs_ge (hs_le_t y)
    rw [(hDP_eval a₁ 0 y).1, (hDP_eval a₂ 1 y).1, (hDP_eval a₃ 2 y).1,
      (outerTriJPiece_ge T hR0 hR1 hR2 0 0 hs_ge ht_ge).1,
      (outerTriJPiece_ge T hR0 hR1 hR2 1 0 hs_ge ht_ge).1,
      (outerTriJPiece_ge T hR0 hR1 hR2 2 0 hs_ge ht_ge).1,
      (outerTriJPiece_ge T hR0 hR1 hR2 0 1 hs_ge ht_ge).1,
      (outerTriJPiece_ge T hR0 hR1 hR2 1 1 hs_ge ht_ge).1,
      (outerTriJPiece_ge T hR0 hR1 hR2 2 1 hs_ge ht_ge).1,
      (outerTriJPiece_ge T hR0 hR1 hR2 0 2 hs_ge ht_ge).1,
      (outerTriJPiece_ge T hR0 hR1 hR2 1 2 hs_ge ht_ge).1,
      (outerTriJPiece_ge T hR0 hR1 hR2 2 2 hs_ge ht_ge).1]
    exact ⟨by ring, by ring, by ring⟩
  have hpt_pos : ∀ y : Space3, 0 < (outerTriWP T hR0 hR1 hR2).w y →
      0 ≤ ppw3dBartaPotential a₁ a₂ a₃ c₁ c₂ c₃ y -
        (Real.pi ^ 2 * (outerTriWP T hR0 hR1 hR2).w y +
          (1 / 2 : ℝ) * (a₁ * (outerTriWP T hR0 hR1 hR2).w11 y +
            a₂ * (outerTriWP T hR0 hR1 hR2).w22 y +
            a₃ * (outerTriWP T hR0 hR1 hR2).w33 y) +
          a₁ * ((outerTriDP T hR0 hR1 hR2 θ₀ θ₁ θ₂ a₁ 0).dU y +
            ((outerTriDP T hR0 hR1 hR2 θ₀ θ₁ θ₂ a₁ 0).U y) ^ 2 / (outerTriWP T hR0 hR1 hR2).w y) +
          a₂ * ((outerTriDP T hR0 hR1 hR2 θ₀ θ₁ θ₂ a₂ 1).dU y +
            ((outerTriDP T hR0 hR1 hR2 θ₀ θ₁ θ₂ a₂ 1).U y) ^ 2 / (outerTriWP T hR0 hR1 hR2).w y) +
          a₃ * ((outerTriDP T hR0 hR1 hR2 θ₀ θ₁ θ₂ a₃ 2).dU y +
            ((outerTriDP T hR0 hR1 hR2 θ₀ θ₁ θ₂ a₃ 2).U y) ^ 2 / (outerTriWP T hR0 hR1 hR2).w y)) := by
    intro y hw_pos
    have hs_lt : ellSum3 (triR T 0) (triR T 1) (triR T 2) y < 1 := by
      by_contra hge
      have hge' := not_lt.mp hge
      linarith [(outerTriWP_ge T hR0 hR1 hR2 hge' (le_trans hge' (hs_le_t y))).1]
    have hsl_pos : 0 < ellSlack3 (triR T 0) (triR T 1) (triR T 2) y := by
      unfold ellSlack3 ellSum3 at *; linarith
    have hA_nn : ∀ vi k, 0 ≤ triA T vi k := fun vi k => ((triA_bounds_and_sum hpqD hverts vi).1 k).1
    have hJ0_of_A0 : ∀ vi k, triA T vi k = 0 → (outerTriJPiece T hR0 hR1 hR2 vi k).U y = 0 := by
      intro vi k ha0
      have hact_f : triFluxActive T vi k = false := (hact_iff vi k).mpr ha0
      unfold outerTriJPiece; rw [hact_f]; rfl
    have hpersp : ∀ (ak : ℝ) (k : Fin 3), 0 < ak →
        ak = θ₀ * triA T 0 k + θ₁ * triA T 1 k + θ₂ * triA T 2 k →
        ak * (((outerTriDP T hR0 hR1 hR2 θ₀ θ₁ θ₂ ak k).U y) ^ 2 / (outerTriWP T hR0 hR1 hR2).w y) ≤
          (θ₀ * ((outerTriJPiece T hR0 hR1 hR2 0 k).U y ^ 2 / triA T 0 k) +
           θ₁ * ((outerTriJPiece T hR0 hR1 hR2 1 k).U y ^ 2 / triA T 1 k) +
           θ₂ * ((outerTriJPiece T hR0 hR1 hR2 2 k).U y ^ 2 / triA T 2 k)) /
            (outerTriWP T hR0 hR1 hR2).w y := by
      intro ak k hak hak_eq
      have hp := sq_div_simplex3_le hθ₀ hθ₁ hθ₂ (hA_nn 0 k) (hA_nn 1 k) (hA_nn 2 k)
        (hJ0_of_A0 0 k) (hJ0_of_A0 1 k) (hJ0_of_A0 2 k) (hak_eq ▸ hak)
      rw [← hak_eq] at hp
      have heq : ak * (((outerTriDP T hR0 hR1 hR2 θ₀ θ₁ θ₂ ak k).U y) ^ 2 / (outerTriWP T hR0 hR1 hR2).w y) =
          ((θ₀ * (outerTriJPiece T hR0 hR1 hR2 0 k).U y +
            θ₁ * (outerTriJPiece T hR0 hR1 hR2 1 k).U y +
            θ₂ * (outerTriJPiece T hR0 hR1 hR2 2 k).U y) ^ 2 / ak) /
            (outerTriWP T hR0 hR1 hR2).w y := by
        rw [(hDP_eval ak k y).1]; field_simp [hak.ne', hw_pos.ne']
      rw [heq]; exact div_le_div_of_nonneg_right hp hw_pos.le
    have hp1 := hpersp a₁ 0 ha₁ ha₁_eq
    have hp2 := hpersp a₂ 1 ha₂ ha₂_eq
    have hp3 := hpersp a₃ 2 ha₃ ha₃_eq
    have hd1 : a₁ * (outerTriDP T hR0 hR1 hR2 θ₀ θ₁ θ₂ a₁ 0).dU y =
        θ₀ * (outerTriJPiece T hR0 hR1 hR2 0 0).dU y +
        θ₁ * (outerTriJPiece T hR0 hR1 hR2 1 0).dU y +
        θ₂ * (outerTriJPiece T hR0 hR1 hR2 2 0).dU y := by
      rw [(hDP_eval a₁ 0 y).2]; field_simp [ha₁.ne']
    have hd2 : a₂ * (outerTriDP T hR0 hR1 hR2 θ₀ θ₁ θ₂ a₂ 1).dU y =
        θ₀ * (outerTriJPiece T hR0 hR1 hR2 0 1).dU y +
        θ₁ * (outerTriJPiece T hR0 hR1 hR2 1 1).dU y +
        θ₂ * (outerTriJPiece T hR0 hR1 hR2 2 1).dU y := by
      rw [(hDP_eval a₂ 1 y).2]; field_simp [ha₂.ne']
    have hd3 : a₃ * (outerTriDP T hR0 hR1 hR2 θ₀ θ₁ θ₂ a₃ 2).dU y =
        θ₀ * (outerTriJPiece T hR0 hR1 hR2 0 2).dU y +
        θ₁ * (outerTriJPiece T hR0 hR1 hR2 1 2).dU y +
        θ₂ * (outerTriJPiece T hR0 hR1 hR2 2 2).dU y := by
      rw [(hDP_eval a₃ 2 y).2]; field_simp [ha₃.ne']
    have hvert_nn : ∀ vi : Fin 3,
        0 ≤ ppw3dBartaPotential (triA T vi 0) (triA T vi 1) (triA T vi 2)
              (triC T vi 0) (triC T vi 1) (triC T vi 2) y -
            (Real.pi ^ 2 * (outerTriWP T hR0 hR1 hR2).w y +
              (1 / 2 : ℝ) * (triA T vi 0 * (outerTriWP T hR0 hR1 hR2).w11 y +
                triA T vi 1 * (outerTriWP T hR0 hR1 hR2).w22 y +
                triA T vi 2 * (outerTriWP T hR0 hR1 hR2).w33 y) +
              ((outerTriJPiece T hR0 hR1 hR2 vi 0).dU y +
               (outerTriJPiece T hR0 hR1 hR2 vi 1).dU y +
               (outerTriJPiece T hR0 hR1 hR2 vi 2).dU y) +
              ((outerTriJPiece T hR0 hR1 hR2 vi 0).U y ^ 2 / triA T vi 0 +
               (outerTriJPiece T hR0 hR1 hR2 vi 1).U y ^ 2 / triA T vi 1 +
               (outerTriJPiece T hR0 hR1 hR2 vi 2).U y ^ 2 / triA T vi 2) /
                (outerTriWP T hR0 hR1 hR2).w y) := by
      intro vi
      rcases lt_or_ge (normSq3 y) 1 with hlt | hge
      · rw [outerTri_zoneB_identity T hR0 hR1 hR2 vi hlt hsl_pos hw_pos.ne']
        exact div_nonneg
          ((hV vi).2.1 (normSq3 y) ⟨normSq3_nonneg y, hlt⟩ (rayU3 y) (isSimplex3_rayU3 y)).le
          hw_pos.le
      · have hs_pos : 0 < ellSum3 (triR T 0) (triR T 1) (triR T 2) y := by
          by_contra hs_np; push Not at hs_np
          have hs0 : ellSum3 (triR T 0) (triR T 1) (triR T 2) y = 0 :=
            le_antisymm hs_np (hs_nonneg y)
          have hs0' : y.1 ^ 2 * (1 / triR T 0) ^ 2 + y.2.1 ^ 2 * (1 / triR T 1) ^ 2 +
              y.2.2 ^ 2 * (1 / triR T 2) ^ 2 = 0 := hs0
          have p0 : 0 ≤ y.1 ^ 2 * (1 / triR T 0) ^ 2 := by positivity
          have p1 : 0 ≤ y.2.1 ^ 2 * (1 / triR T 1) ^ 2 := by positivity
          have p2 : 0 ≤ y.2.2 ^ 2 * (1 / triR T 2) ^ 2 := by positivity
          have h10 : y.1 ^ 2 = 0 :=
            (mul_eq_zero.mp (le_antisymm (by linarith) p0)).resolve_right (ne_of_gt (by positivity))
          have h20 : y.2.1 ^ 2 = 0 :=
            (mul_eq_zero.mp (le_antisymm (by linarith) p1)).resolve_right (ne_of_gt (by positivity))
          have h30 : y.2.2 ^ 2 = 0 :=
            (mul_eq_zero.mp (le_antisymm (by linarith) p2)).resolve_right (ne_of_gt (by positivity))
          have ht0 : normSq3 y = 0 := by change y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2 = 0; linarith
          linarith
        let s := ellSum3 (triR T 0) (triR T 1) (triR T 2) y
        let eh := ellU3 (triR T 0) (triR T 1) (triR T 2) y
        have hPw_s : 0 < outerTriEvalPw T s eh :=
          hPw_pos s ⟨hs_pos.le, hs_lt⟩ eh (isSimplex3_ellU3 _ _ _ y)
        rw [outerTri_zoneA_identity T hR0 hR1 hR2 vi hge hs_pos hs_lt hPw_s.ne']
        have hmul := ellSum3_mul_ellU3 hs_pos
        have hec := ellCoord3_div (triR T 0) (triR T 1) (triR T 2) y
        have hy1 : y.1 ^ 2 = (triR T 0) ^ 2 * (s * eh.1) := by
          have h1 : s * eh.1 = y.1 ^ 2 / (triR T 0) ^ 2 :=
            (congr_arg Prod.fst hmul).trans (congr_arg Prod.fst hec)
          field_simp [hR0.ne'] at h1; linarith
        have hy2 : y.2.1 ^ 2 = (triR T 1) ^ 2 * (s * eh.2.1) := by
          have h1 : s * eh.2.1 = y.2.1 ^ 2 / (triR T 1) ^ 2 :=
            (congr_arg (fun p => p.2.1) hmul).trans (congr_arg (fun p => p.2.1) hec)
          field_simp [hR1.ne'] at h1; linarith
        have hy3 : y.2.2 ^ 2 = (triR T 2) ^ 2 * (s * eh.2.2) := by
          have h1 : s * eh.2.2 = y.2.2 ^ 2 / (triR T 2) ^ 2 :=
            (congr_arg (fun p => p.2.2) hmul).trans (congr_arg (fun p => p.2.2) hec)
          field_simp [hR2.ne'] at h1; linarith
        have ht_cond : 1 ≤ s * ((triR T 0) ^ 2 * eh.1 + (triR T 1) ^ 2 * eh.2.1 + (triR T 2) ^ 2 * eh.2.2) := by
          have ht_eq : normSq3 y = y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2 := rfl
          linarith
        exact div_nonneg
          ((hV vi).2.2 s ⟨hs_pos.le, hs_lt⟩ eh (isSimplex3_ellU3 _ _ _ y) ht_cond).le
          (mul_nonneg (sq_nonneg _) hPw_s.le)
    have hcomb0 := mul_nonneg hθ₀ (hvert_nn 0)
    have hcomb1 := mul_nonneg hθ₁ (hvert_nn 1)
    have hcomb2 := mul_nonneg hθ₂ (hvert_nn 2)
    have hpot_b : ppw3dBartaPotential a₁ a₂ a₃ c₁ c₂ c₃ y =
        θ₀ * ppw3dBartaPotential (triA T 0 0) (triA T 0 1) (triA T 0 2) (triC T 0 0) (triC T 0 1) (triC T 0 2) y +
        θ₁ * ppw3dBartaPotential (triA T 1 0) (triA T 1 1) (triA T 1 2) (triC T 1 0) (triC T 1 1) (triC T 1 2) y +
        θ₂ * ppw3dBartaPotential (triA T 2 0) (triA T 2 1) (triA T 2 2) (triC T 2 0) (triC T 2 1) (triC T 2 2) y := by
      rw [ha₁_eq, ha₂_eq, ha₃_eq]; exact ppw3dBartaPotential_barycentric T hθ_sum y
    have hw_lin : Real.pi ^ 2 * (outerTriWP T hR0 hR1 hR2).w y =
        (θ₀ + θ₁ + θ₂) * (Real.pi ^ 2 * (outerTriWP T hR0 hR1 hR2).w y) := by rw [hθ_sum, one_mul]
    have h_id :
        ppw3dBartaPotential a₁ a₂ a₃ c₁ c₂ c₃ y -
          (Real.pi ^ 2 * (outerTriWP T hR0 hR1 hR2).w y +
            (1 / 2 : ℝ) * (a₁ * (outerTriWP T hR0 hR1 hR2).w11 y + a₂ * (outerTriWP T hR0 hR1 hR2).w22 y + a₃ * (outerTriWP T hR0 hR1 hR2).w33 y) +
            (a₁ * (outerTriDP T hR0 hR1 hR2 θ₀ θ₁ θ₂ a₁ 0).dU y +
             a₂ * (outerTriDP T hR0 hR1 hR2 θ₀ θ₁ θ₂ a₂ 1).dU y +
             a₃ * (outerTriDP T hR0 hR1 hR2 θ₀ θ₁ θ₂ a₃ 2).dU y) +
            ((θ₀ * ((outerTriJPiece T hR0 hR1 hR2 0 0).U y ^ 2 / triA T 0 0) +
              θ₁ * ((outerTriJPiece T hR0 hR1 hR2 1 0).U y ^ 2 / triA T 1 0) +
              θ₂ * ((outerTriJPiece T hR0 hR1 hR2 2 0).U y ^ 2 / triA T 2 0)) / (outerTriWP T hR0 hR1 hR2).w y +
             (θ₀ * ((outerTriJPiece T hR0 hR1 hR2 0 1).U y ^ 2 / triA T 0 1) +
              θ₁ * ((outerTriJPiece T hR0 hR1 hR2 1 1).U y ^ 2 / triA T 1 1) +
              θ₂ * ((outerTriJPiece T hR0 hR1 hR2 2 1).U y ^ 2 / triA T 2 1)) / (outerTriWP T hR0 hR1 hR2).w y +
             (θ₀ * ((outerTriJPiece T hR0 hR1 hR2 0 2).U y ^ 2 / triA T 0 2) +
              θ₁ * ((outerTriJPiece T hR0 hR1 hR2 1 2).U y ^ 2 / triA T 1 2) +
              θ₂ * ((outerTriJPiece T hR0 hR1 hR2 2 2).U y ^ 2 / triA T 2 2)) / (outerTriWP T hR0 hR1 hR2).w y)) =
        θ₀ * (ppw3dBartaPotential (triA T 0 0) (triA T 0 1) (triA T 0 2) (triC T 0 0) (triC T 0 1) (triC T 0 2) y -
          (Real.pi ^ 2 * (outerTriWP T hR0 hR1 hR2).w y +
            (1 / 2 : ℝ) * (triA T 0 0 * (outerTriWP T hR0 hR1 hR2).w11 y + triA T 0 1 * (outerTriWP T hR0 hR1 hR2).w22 y + triA T 0 2 * (outerTriWP T hR0 hR1 hR2).w33 y) +
            ((outerTriJPiece T hR0 hR1 hR2 0 0).dU y + (outerTriJPiece T hR0 hR1 hR2 0 1).dU y + (outerTriJPiece T hR0 hR1 hR2 0 2).dU y) +
            ((outerTriJPiece T hR0 hR1 hR2 0 0).U y ^ 2 / triA T 0 0 + (outerTriJPiece T hR0 hR1 hR2 0 1).U y ^ 2 / triA T 0 1 + (outerTriJPiece T hR0 hR1 hR2 0 2).U y ^ 2 / triA T 0 2) / (outerTriWP T hR0 hR1 hR2).w y)) +
        θ₁ * (ppw3dBartaPotential (triA T 1 0) (triA T 1 1) (triA T 1 2) (triC T 1 0) (triC T 1 1) (triC T 1 2) y -
          (Real.pi ^ 2 * (outerTriWP T hR0 hR1 hR2).w y +
            (1 / 2 : ℝ) * (triA T 1 0 * (outerTriWP T hR0 hR1 hR2).w11 y + triA T 1 1 * (outerTriWP T hR0 hR1 hR2).w22 y + triA T 1 2 * (outerTriWP T hR0 hR1 hR2).w33 y) +
            ((outerTriJPiece T hR0 hR1 hR2 1 0).dU y + (outerTriJPiece T hR0 hR1 hR2 1 1).dU y + (outerTriJPiece T hR0 hR1 hR2 1 2).dU y) +
            ((outerTriJPiece T hR0 hR1 hR2 1 0).U y ^ 2 / triA T 1 0 + (outerTriJPiece T hR0 hR1 hR2 1 1).U y ^ 2 / triA T 1 1 + (outerTriJPiece T hR0 hR1 hR2 1 2).U y ^ 2 / triA T 1 2) / (outerTriWP T hR0 hR1 hR2).w y)) +
        θ₂ * (ppw3dBartaPotential (triA T 2 0) (triA T 2 1) (triA T 2 2) (triC T 2 0) (triC T 2 1) (triC T 2 2) y -
          (Real.pi ^ 2 * (outerTriWP T hR0 hR1 hR2).w y +
            (1 / 2 : ℝ) * (triA T 2 0 * (outerTriWP T hR0 hR1 hR2).w11 y + triA T 2 1 * (outerTriWP T hR0 hR1 hR2).w22 y + triA T 2 2 * (outerTriWP T hR0 hR1 hR2).w33 y) +
            ((outerTriJPiece T hR0 hR1 hR2 2 0).dU y + (outerTriJPiece T hR0 hR1 hR2 2 1).dU y + (outerTriJPiece T hR0 hR1 hR2 2 2).dU y) +
            ((outerTriJPiece T hR0 hR1 hR2 2 0).U y ^ 2 / triA T 2 0 + (outerTriJPiece T hR0 hR1 hR2 2 1).U y ^ 2 / triA T 2 1 + (outerTriJPiece T hR0 hR1 hR2 2 2).U y ^ 2 / triA T 2 2) / (outerTriWP T hR0 hR1 hR2).w y)) := by
      conv_lhs => rw [hw_lin]
      rw [hpot_b, hd1, hd2, hd3, ha₁_eq, ha₂_eq, ha₃_eq]; ring
    have h_op :
        a₁ * ((outerTriDP T hR0 hR1 hR2 θ₀ θ₁ θ₂ a₁ 0).dU y + ((outerTriDP T hR0 hR1 hR2 θ₀ θ₁ θ₂ a₁ 0).U y) ^ 2 / (outerTriWP T hR0 hR1 hR2).w y) +
        a₂ * ((outerTriDP T hR0 hR1 hR2 θ₀ θ₁ θ₂ a₂ 1).dU y + ((outerTriDP T hR0 hR1 hR2 θ₀ θ₁ θ₂ a₂ 1).U y) ^ 2 / (outerTriWP T hR0 hR1 hR2).w y) +
        a₃ * ((outerTriDP T hR0 hR1 hR2 θ₀ θ₁ θ₂ a₃ 2).dU y + ((outerTriDP T hR0 hR1 hR2 θ₀ θ₁ θ₂ a₃ 2).U y) ^ 2 / (outerTriWP T hR0 hR1 hR2).w y) =
        (a₁ * (outerTriDP T hR0 hR1 hR2 θ₀ θ₁ θ₂ a₁ 0).dU y +
         a₂ * (outerTriDP T hR0 hR1 hR2 θ₀ θ₁ θ₂ a₂ 1).dU y +
         a₃ * (outerTriDP T hR0 hR1 hR2 θ₀ θ₁ θ₂ a₃ 2).dU y) +
        (a₁ * (((outerTriDP T hR0 hR1 hR2 θ₀ θ₁ θ₂ a₁ 0).U y) ^ 2 / (outerTriWP T hR0 hR1 hR2).w y) +
         a₂ * (((outerTriDP T hR0 hR1 hR2 θ₀ θ₁ θ₂ a₂ 1).U y) ^ 2 / (outerTriWP T hR0 hR1 hR2).w y) +
         a₃ * (((outerTriDP T hR0 hR1 hR2 θ₀ θ₁ θ₂ a₃ 2).U y) ^ 2 / (outerTriWP T hR0 hR1 hR2).w y)) := by ring
    linarith [hp1, hp2, hp3, h_op, h_id, hcomb0, hcomb1, hcomb2]
  obtain ⟨W, hW⟩ := barta_deficit_nonneg_of_pieces ha₁ ha₂ ha₃ c₁ c₂ c₃
    hR0 hR1 hR2 (outerTriWP T hR0 hR1 hR2)
    (outerTriDP T hR0 hR1 hR2 θ₀ θ₁ θ₂ a₁ 0)
    (outerTriDP T hR0 hR1 hR2 θ₀ θ₁ θ₂ a₂ 1)
    (outerTriDP T hR0 hR1 hR2 θ₀ θ₁ θ₂ a₃ 2)
    hw_nn hU0 hpt_pos
    (fun y _ hw0 => by
      have hs_ge := hs_ge_of_w0 y hw0
      have ht_ge := le_trans hs_ge (hs_le_t y)
      obtain ⟨_, hw11, hw22, hw33⟩ := outerTriWP_ge T hR0 hR1 hR2 hs_ge ht_ge
      refine ⟨hw11, hw22, hw33, ?_, ?_, ?_, ?_⟩
      · rw [(hDP_eval a₁ 0 y).2,
          (outerTriJPiece_ge T hR0 hR1 hR2 0 0 hs_ge ht_ge).2,
          (outerTriJPiece_ge T hR0 hR1 hR2 1 0 hs_ge ht_ge).2,
          (outerTriJPiece_ge T hR0 hR1 hR2 2 0 hs_ge ht_ge).2]; ring
      · rw [(hDP_eval a₂ 1 y).2,
          (outerTriJPiece_ge T hR0 hR1 hR2 0 1 hs_ge ht_ge).2,
          (outerTriJPiece_ge T hR0 hR1 hR2 1 1 hs_ge ht_ge).2,
          (outerTriJPiece_ge T hR0 hR1 hR2 2 1 hs_ge ht_ge).2]; ring
      · rw [(hDP_eval a₃ 2 y).2,
          (outerTriJPiece_ge T hR0 hR1 hR2 0 2 hs_ge ht_ge).2,
          (outerTriJPiece_ge T hR0 hR1 hR2 1 2 hs_ge ht_ge).2,
          (outerTriJPiece_ge T hR0 hR1 hR2 2 2 hs_ge ht_ge).2]; ring
      · have hv0 := tri_exterior_vertex_potential_pos hpqD hverts
          hR0_gt1.le hR1_gt1.le hR2_gt1.le 0 (hV 0).1 hs_ge
        have hv1 := tri_exterior_vertex_potential_pos hpqD hverts
          hR0_gt1.le hR1_gt1.le hR2_gt1.le 1 (hV 1).1 hs_ge
        have hv2 := tri_exterior_vertex_potential_pos hpqD hverts
          hR0_gt1.le hR1_gt1.le hR2_gt1.le 2 (hV 2).1 hs_ge
        rw [ha₁_eq, ha₂_eq, ha₃_eq, ppw3dBartaPotential_barycentric T hθ_sum y]
        linarith [mul_nonneg hθ₀ hv0.le, mul_nonneg hθ₁ hv1.le, mul_nonneg hθ₂ hv2.le])
  exact ⟨triR T 0, triR T 1, triR T 2, c₁, c₂, c₃, W, hc_sum, hW⟩

private lemma tri_barta_witness3 {T : TriCertData3D} (hT : TriCertHolds3D T)
    {θ₀ θ₁ θ₂ a₁ a₂ a₃ : ℝ}
    (hθ₀ : 0 ≤ θ₀) (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂) (hθ_sum : θ₀ + θ₁ + θ₂ = 1)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (ha₁_eq : a₁ = θ₀ * triA T 0 0 + θ₁ * triA T 1 0 + θ₂ * triA T 2 0)
    (ha₂_eq : a₂ = θ₀ * triA T 0 1 + θ₁ * triA T 1 1 + θ₂ * triA T 2 1)
    (ha₃_eq : a₃ = θ₀ * triA T 0 2 + θ₁ * triA T 1 2 + θ₂ * triA T 2 2) :
    ∃ (R₁ R₂ R₃ c₁ c₂ c₃ : ℝ) (W : AnisotropicBartaWitness3 R₁ R₂ R₃),
      c₁ + c₂ + c₃ = 0 ∧
      ∀ y : Space3, y ∉ bartaSurfaceSet3 R₁ R₂ R₃ →
        0 ≤ ppw3dBartaPotential a₁ a₂ a₃ c₁ c₂ c₃ y - ppw3dBartaOp a₁ a₂ a₃ W y := by
  unfold TriCertHolds3D at hT
  by_cases ho : T.isOuter = true
  · rw [ite_pos3 ho] at hT
    exact outer_tri_barta_witness3 hT hθ₀ hθ₁ hθ₂ hθ_sum ha₁ ha₂ ha₃ ha₁_eq ha₂_eq ha₃_eq
  · rw [ite_neg3 ho] at hT
    exact ball_tri_barta_witness3 hT hθ₀ hθ₁ hθ₂ hθ_sum ha₁ ha₂ ha₃ ha₁_eq ha₂_eq ha₃_eq

/-! ## 5. 72-Triangle Trapezoid Mesh Lookup and Master Reduction Theorem -/

private lemma mem_certTri0 : certTri0 ∈ certTriangles3D := .head _
private lemma mem_certTri1 : certTri1 ∈ certTriangles3D := .tail _ (.head _)
private lemma mem_certTri2 : certTri2 ∈ certTriangles3D := .tail _ (.tail _ (.head _))
private lemma mem_certTri3 : certTri3 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.head _)))
private lemma mem_certTri4 : certTri4 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
private lemma mem_certTri5 : certTri5 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
private lemma mem_certTri6 : certTri6 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
private lemma mem_certTri7 : certTri7 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
private lemma mem_certTri8 : certTri8 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
private lemma mem_certTri9 : certTri9 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
private lemma mem_certTri10 : certTri10 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
private lemma mem_certTri11 : certTri11 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
private lemma mem_certTri12 : certTri12 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
private lemma mem_certTri13 : certTri13 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
private lemma mem_certTri14 : certTri14 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
private lemma mem_certTri15 : certTri15 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))
private lemma mem_certTri16 : certTri16 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))
private lemma mem_certTri17 : certTri17 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))
private lemma mem_certTri18 : certTri18 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))
private lemma mem_certTri19 : certTri19 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))
private lemma mem_certTri20 : certTri20 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))
private lemma mem_certTri21 : certTri21 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))
private lemma mem_certTri22 : certTri22 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))
private lemma mem_certTri23 : certTri23 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))
private lemma mem_certTri24 : certTri24 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))
private lemma mem_certTri25 : certTri25 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))
private lemma mem_certTri26 : certTri26 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))
private lemma mem_certTri27 : certTri27 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))
private lemma mem_certTri28 : certTri28 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))
private lemma mem_certTri29 : certTri29 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))
private lemma mem_certTri30 : certTri30 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))
private lemma mem_certTri31 : certTri31 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))
private lemma mem_certTri32 : certTri32 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))
private lemma mem_certTri33 : certTri33 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))
private lemma mem_certTri34 : certTri34 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))
private lemma mem_certTri35 : certTri35 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))
private lemma mem_certTri36 : certTri36 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))
private lemma mem_certTri37 : certTri37 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))
private lemma mem_certTri38 : certTri38 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))
private lemma mem_certTri39 : certTri39 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))
private lemma mem_certTri40 : certTri40 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))
private lemma mem_certTri41 : certTri41 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))
private lemma mem_certTri42 : certTri42 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))
private lemma mem_certTri43 : certTri43 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))
private lemma mem_certTri44 : certTri44 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))
private lemma mem_certTri45 : certTri45 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))
private lemma mem_certTri46 : certTri46 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))
private lemma mem_certTri47 : certTri47 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))
private lemma mem_certTri48 : certTri48 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))
private lemma mem_certTri49 : certTri49 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))
private lemma mem_certTri50 : certTri50 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))
private lemma mem_certTri51 : certTri51 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))
private lemma mem_certTri52 : certTri52 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))
private lemma mem_certTri53 : certTri53 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))
private lemma mem_certTri54 : certTri54 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))
private lemma mem_certTri55 : certTri55 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))
private lemma mem_certTri56 : certTri56 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private lemma mem_certTri57 : certTri57 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private lemma mem_certTri58 : certTri58 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private lemma mem_certTri59 : certTri59 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private lemma mem_certTri60 : certTri60 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private lemma mem_certTri61 : certTri61 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private lemma mem_certTri62 : certTri62 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private lemma mem_certTri63 : certTri63 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private lemma mem_certTri64 : certTri64 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private lemma mem_certTri65 : certTri65 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private lemma mem_certTri66 : certTri66 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private lemma mem_certTri67 : certTri67 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private lemma mem_certTri68 : certTri68 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private lemma mem_certTri69 : certTri69 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private lemma mem_certTri70 : certTri70 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private lemma mem_certTri71 : certTri71 ∈ certTriangles3D := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private lemma exists_upright_certTri3D {d m i : ℤ}
    (hdm : (d = 16 ∧ (2 ≤ m ∧ m ≤ 3)) ∨ (d = 8 ∧ (2 ≤ m ∧ m ≤ 7)))
    (hi0 : 0 ≤ i) (him : i ≤ m) :
    ∃ T ∈ certTriangles3D,
      T.pqDenom = d ∧ T.v0 = (i, m - i) ∧ T.v1 = (i + 1, m - i) ∧ T.v2 = (i, m - i + 1) := by
  rcases hdm with ⟨rfl, hm2, hm3⟩ | ⟨rfl, hm2, hm7⟩
  · interval_cases m
    · interval_cases i
      · exact ⟨certTri0, mem_certTri0, rfl, rfl, rfl, rfl⟩
      · exact ⟨certTri1, mem_certTri1, rfl, rfl, rfl, rfl⟩
      · exact ⟨certTri2, mem_certTri2, rfl, rfl, rfl, rfl⟩
    · interval_cases i
      · exact ⟨certTri5, mem_certTri5, rfl, rfl, rfl, rfl⟩
      · exact ⟨certTri6, mem_certTri6, rfl, rfl, rfl, rfl⟩
      · exact ⟨certTri7, mem_certTri7, rfl, rfl, rfl, rfl⟩
      · exact ⟨certTri8, mem_certTri8, rfl, rfl, rfl, rfl⟩
  · interval_cases m
    · interval_cases i
      · exact ⟨certTri12, mem_certTri12, rfl, rfl, rfl, rfl⟩
      · exact ⟨certTri13, mem_certTri13, rfl, rfl, rfl, rfl⟩
      · exact ⟨certTri14, mem_certTri14, rfl, rfl, rfl, rfl⟩
    · interval_cases i
      · exact ⟨certTri17, mem_certTri17, rfl, rfl, rfl, rfl⟩
      · exact ⟨certTri18, mem_certTri18, rfl, rfl, rfl, rfl⟩
      · exact ⟨certTri19, mem_certTri19, rfl, rfl, rfl, rfl⟩
      · exact ⟨certTri20, mem_certTri20, rfl, rfl, rfl, rfl⟩
    · interval_cases i
      · exact ⟨certTri24, mem_certTri24, rfl, rfl, rfl, rfl⟩
      · exact ⟨certTri25, mem_certTri25, rfl, rfl, rfl, rfl⟩
      · exact ⟨certTri26, mem_certTri26, rfl, rfl, rfl, rfl⟩
      · exact ⟨certTri27, mem_certTri27, rfl, rfl, rfl, rfl⟩
      · exact ⟨certTri28, mem_certTri28, rfl, rfl, rfl, rfl⟩
    · interval_cases i
      · exact ⟨certTri33, mem_certTri33, rfl, rfl, rfl, rfl⟩
      · exact ⟨certTri34, mem_certTri34, rfl, rfl, rfl, rfl⟩
      · exact ⟨certTri35, mem_certTri35, rfl, rfl, rfl, rfl⟩
      · exact ⟨certTri36, mem_certTri36, rfl, rfl, rfl, rfl⟩
      · exact ⟨certTri37, mem_certTri37, rfl, rfl, rfl, rfl⟩
      · exact ⟨certTri38, mem_certTri38, rfl, rfl, rfl, rfl⟩
    · interval_cases i
      · exact ⟨certTri44, mem_certTri44, rfl, rfl, rfl, rfl⟩
      · exact ⟨certTri45, mem_certTri45, rfl, rfl, rfl, rfl⟩
      · exact ⟨certTri46, mem_certTri46, rfl, rfl, rfl, rfl⟩
      · exact ⟨certTri47, mem_certTri47, rfl, rfl, rfl, rfl⟩
      · exact ⟨certTri48, mem_certTri48, rfl, rfl, rfl, rfl⟩
      · exact ⟨certTri49, mem_certTri49, rfl, rfl, rfl, rfl⟩
      · exact ⟨certTri50, mem_certTri50, rfl, rfl, rfl, rfl⟩
    · interval_cases i
      · exact ⟨certTri57, mem_certTri57, rfl, rfl, rfl, rfl⟩
      · exact ⟨certTri58, mem_certTri58, rfl, rfl, rfl, rfl⟩
      · exact ⟨certTri59, mem_certTri59, rfl, rfl, rfl, rfl⟩
      · exact ⟨certTri60, mem_certTri60, rfl, rfl, rfl, rfl⟩
      · exact ⟨certTri61, mem_certTri61, rfl, rfl, rfl, rfl⟩
      · exact ⟨certTri62, mem_certTri62, rfl, rfl, rfl, rfl⟩
      · exact ⟨certTri63, mem_certTri63, rfl, rfl, rfl, rfl⟩
      · exact ⟨certTri64, mem_certTri64, rfl, rfl, rfl, rfl⟩

private lemma exists_inverted_certTri3D {d m i : ℤ}
    (hdm : (d = 16 ∧ (2 ≤ m ∧ m ≤ 3)) ∨ (d = 8 ∧ (2 ≤ m ∧ m ≤ 7)))
    (hi0 : 0 ≤ i) (him : i ≤ m - 1) :
    ∃ T ∈ certTriangles3D,
      T.pqDenom = d ∧ T.v0 = (i + 1, m - i) ∧ T.v1 = (i + 1, m - 1 - i) ∧ T.v2 = (i, m - i) := by
  rcases hdm with ⟨rfl, hm2, hm3⟩ | ⟨rfl, hm2, hm7⟩
  · interval_cases m
    · interval_cases i
      · exact ⟨certTri3, mem_certTri3, rfl, rfl, rfl, rfl⟩
      · exact ⟨certTri4, mem_certTri4, rfl, rfl, rfl, rfl⟩
    · interval_cases i
      · exact ⟨certTri9, mem_certTri9, rfl, rfl, rfl, rfl⟩
      · exact ⟨certTri10, mem_certTri10, rfl, rfl, rfl, rfl⟩
      · exact ⟨certTri11, mem_certTri11, rfl, rfl, rfl, rfl⟩
  · interval_cases m
    · interval_cases i
      · exact ⟨certTri15, mem_certTri15, rfl, rfl, rfl, rfl⟩
      · exact ⟨certTri16, mem_certTri16, rfl, rfl, rfl, rfl⟩
    · interval_cases i
      · exact ⟨certTri21, mem_certTri21, rfl, rfl, rfl, rfl⟩
      · exact ⟨certTri22, mem_certTri22, rfl, rfl, rfl, rfl⟩
      · exact ⟨certTri23, mem_certTri23, rfl, rfl, rfl, rfl⟩
    · interval_cases i
      · exact ⟨certTri29, mem_certTri29, rfl, rfl, rfl, rfl⟩
      · exact ⟨certTri30, mem_certTri30, rfl, rfl, rfl, rfl⟩
      · exact ⟨certTri31, mem_certTri31, rfl, rfl, rfl, rfl⟩
      · exact ⟨certTri32, mem_certTri32, rfl, rfl, rfl, rfl⟩
    · interval_cases i
      · exact ⟨certTri39, mem_certTri39, rfl, rfl, rfl, rfl⟩
      · exact ⟨certTri40, mem_certTri40, rfl, rfl, rfl, rfl⟩
      · exact ⟨certTri41, mem_certTri41, rfl, rfl, rfl, rfl⟩
      · exact ⟨certTri42, mem_certTri42, rfl, rfl, rfl, rfl⟩
      · exact ⟨certTri43, mem_certTri43, rfl, rfl, rfl, rfl⟩
    · interval_cases i
      · exact ⟨certTri51, mem_certTri51, rfl, rfl, rfl, rfl⟩
      · exact ⟨certTri52, mem_certTri52, rfl, rfl, rfl, rfl⟩
      · exact ⟨certTri53, mem_certTri53, rfl, rfl, rfl, rfl⟩
      · exact ⟨certTri54, mem_certTri54, rfl, rfl, rfl, rfl⟩
      · exact ⟨certTri55, mem_certTri55, rfl, rfl, rfl, rfl⟩
      · exact ⟨certTri56, mem_certTri56, rfl, rfl, rfl, rfl⟩
    · interval_cases i
      · exact ⟨certTri65, mem_certTri65, rfl, rfl, rfl, rfl⟩
      · exact ⟨certTri66, mem_certTri66, rfl, rfl, rfl, rfl⟩
      · exact ⟨certTri67, mem_certTri67, rfl, rfl, rfl, rfl⟩
      · exact ⟨certTri68, mem_certTri68, rfl, rfl, rfl, rfl⟩
      · exact ⟨certTri69, mem_certTri69, rfl, rfl, rfl, rfl⟩
      · exact ⟨certTri70, mem_certTri70, rfl, rfl, rfl, rfl⟩
      · exact ⟨certTri71, mem_certTri71, rfl, rfl, rfl, rfl⟩

private lemma strip_barta_witness3
    (hTris : ∀ T ∈ certTriangles3D, TriCertHolds3D T)
    {d m : ℤ} (hdm : (d = 16 ∧ (2 ≤ m ∧ m ≤ 3)) ∨ (d = 8 ∧ (2 ≤ m ∧ m ≤ 7)))
    {p q a₁ a₂ a₃ : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hm_lo : (m : ℝ) ≤ (d : ℝ) * (p + q))
    (hm_hi : (d : ℝ) * (p + q) ≤ (m : ℝ) + 1)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (ha₁_p : a₁ = 1 - p - q)
    (ha₂_p : a₂ = 1 + p / 2 - q)
    (ha₃_p : a₃ = 1 + p / 2 + 2 * q) :
    ∃ (R₁ R₂ R₃ c₁ c₂ c₃ : ℝ) (W : AnisotropicBartaWitness3 R₁ R₂ R₃),
      c₁ + c₂ + c₃ = 0 ∧
      ∀ y : Space3, y ∉ bartaSurfaceSet3 R₁ R₂ R₃ →
        0 ≤ ppw3dBartaPotential a₁ a₂ a₃ c₁ c₂ c₃ y - ppw3dBartaOp a₁ a₂ a₃ W y := by
  have hd_pos_i : 0 < d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos_i
  have hm_nn_i : 0 ≤ m := by omega
  set P : ℝ := (d : ℝ) * p
  set Q : ℝ := (d : ℝ) * q
  have hP_nn : 0 ≤ P := mul_nonneg hd_pos.le hp
  have hQ_nn : 0 ≤ Q := mul_nonneg hd_pos.le hq
  have hPQ_lo : (m : ℝ) ≤ P + Q := by dsimp [P, Q]; linarith
  have hPQ_hi : P + Q ≤ (m : ℝ) + 1 := by dsimp [P, Q]; linarith
  let i : ℤ := min m ⌊P⌋
  have hi0 : 0 ≤ i := le_min hm_nn_i (Int.floor_nonneg.mpr hP_nn)
  have him : i ≤ m := min_le_left _ _
  have hi_le_P : (i : ℝ) ≤ P := by
    have h1 : i ≤ ⌊P⌋ := min_le_right _ _
    exact le_trans (by exact_mod_cast h1) (Int.floor_le P)
  have hP_le_i1 : P ≤ (i : ℝ) + 1 := by
    rcases le_or_gt ⌊P⌋ m with hfl | hfl
    · have hi_eq : i = ⌊P⌋ := min_eq_right hfl
      rw [hi_eq]; exact (Int.lt_floor_add_one P).le
    · have hi_eq : i = m := min_eq_left hfl.le
      rw [hi_eq]; linarith
  have hp_eq : p = P / (d : ℝ) := by dsimp [P]; field_simp [hd_pos.ne']
  have hq_eq : q = Q / (d : ℝ) := by dsimp [Q]; field_simp [hd_pos.ne']
  have htriA_0 : ∀ (T : TriCertData3D) (vi : Fin 3),
      triA T vi 0 = ((T.pqDenom - (triVert T vi).1 - (triVert T vi).2 : ℤ) : ℝ) / (T.pqDenom : ℝ) :=
    fun _ _ => rfl
  have htriA_1 : ∀ (T : TriCertData3D) (vi : Fin 3),
      triA T vi 1 = ((2 * T.pqDenom + (triVert T vi).1 - 2 * (triVert T vi).2 : ℤ) : ℝ) / (2 * (T.pqDenom : ℝ)) :=
    fun _ _ => rfl
  have htriA_2 : ∀ (T : TriCertData3D) (vi : Fin 3),
      triA T vi 2 = ((2 * T.pqDenom + (triVert T vi).1 + 4 * (triVert T vi).2 : ℤ) : ℝ) / (2 * (T.pqDenom : ℝ)) :=
    fun _ _ => rfl
  have htv0 : ∀ T : TriCertData3D, triVert T 0 = T.v0 := fun _ => rfl
  have htv1 : ∀ T : TriCertData3D, triVert T 1 = T.v1 := fun _ => rfl
  have htv2 : ∀ T : TriCertData3D, triVert T 2 = T.v2 := fun _ => rfl
  rcases le_or_gt ((m - i : ℤ) : ℝ) Q with hQ_ge | hQ_lt
  · obtain ⟨T, hT_mem, hdT, hv0, hv1, hv2⟩ := exists_upright_certTri3D hdm hi0 him
    let θ₁ : ℝ := P - (i : ℝ)
    let θ₂ : ℝ := Q - ((m - i : ℤ) : ℝ)
    let θ₀ : ℝ := 1 - θ₁ - θ₂
    have hθ₁ : 0 ≤ θ₁ := by dsimp [θ₁]; linarith
    have hθ₂ : 0 ≤ θ₂ := by dsimp [θ₂]; linarith
    have hθ₀ : 0 ≤ θ₀ := by dsimp [θ₀, θ₁, θ₂]; push_cast; linarith
    have hθ_sum : θ₀ + θ₁ + θ₂ = 1 := by dsimp [θ₀]; ring
    refine tri_barta_witness3 (hTris T hT_mem) hθ₀ hθ₁ hθ₂ hθ_sum ha₁ ha₂ ha₃ ?_ ?_ ?_
    · rw [ha₁_p, hp_eq, hq_eq, htriA_0, htriA_0, htriA_0, htv0, htv1, htv2, hdT, hv0, hv1, hv2]
      dsimp [θ₀, θ₁, θ₂]; push_cast; field_simp [hd_pos.ne']; ring
    · rw [ha₂_p, hp_eq, hq_eq, htriA_1, htriA_1, htriA_1, htv0, htv1, htv2, hdT, hv0, hv1, hv2]
      dsimp [θ₀, θ₁, θ₂]; push_cast; field_simp [hd_pos.ne']; ring
    · rw [ha₃_p, hp_eq, hq_eq, htriA_2, htriA_2, htriA_2, htv0, htv1, htv2, hdT, hv0, hv1, hv2]
      dsimp [θ₀, θ₁, θ₂]; push_cast; field_simp [hd_pos.ne']; ring
  · have him1 : i ≤ m - 1 := by
      by_contra hgt
      have hi_eq : i = m := by omega
      rw [hi_eq, sub_self, Int.cast_zero] at hQ_lt
      linarith
    obtain ⟨T, hT_mem, hdT, hv0, hv1, hv2⟩ := exists_inverted_certTri3D hdm hi0 him1
    let θ₁ : ℝ := ((m - i : ℤ) : ℝ) - Q
    let θ₂ : ℝ := (i : ℝ) + 1 - P
    let θ₀ : ℝ := 1 - θ₁ - θ₂
    have hθ₁ : 0 ≤ θ₁ := by dsimp [θ₁]; linarith
    have hθ₂ : 0 ≤ θ₂ := by dsimp [θ₂]; linarith
    have hθ₀ : 0 ≤ θ₀ := by dsimp [θ₀, θ₁, θ₂]; push_cast; linarith
    have hθ_sum : θ₀ + θ₁ + θ₂ = 1 := by dsimp [θ₀]; ring
    refine tri_barta_witness3 (hTris T hT_mem) hθ₀ hθ₁ hθ₂ hθ_sum ha₁ ha₂ ha₃ ?_ ?_ ?_
    · rw [ha₁_p, hp_eq, hq_eq, htriA_0, htriA_0, htriA_0, htv0, htv1, htv2, hdT, hv0, hv1, hv2]
      dsimp [θ₀, θ₁, θ₂]; push_cast; field_simp [hd_pos.ne']; ring
    · rw [ha₂_p, hp_eq, hq_eq, htriA_1, htriA_1, htriA_1, htv0, htv1, htv2, hdT, hv0, hv1, hv2]
      dsimp [θ₀, θ₁, θ₂]; push_cast; field_simp [hd_pos.ne']; ring
    · rw [ha₃_p, hp_eq, hq_eq, htriA_2, htriA_2, htriA_2, htv0, htv1, htv2, hdT, hv0, hv1, hv2]
      dsimp [θ₀, θ₁, θ₂]; push_cast; field_simp [hd_pos.ne']; ring

/-- **Complete 3D Anisotropy Simplex Certificate Reduction**:
Given `ThreeDimPPWBartaCoverHolds`, every ordered positive anisotropy triple
`0 < a₁ ≤ a₂ ≤ a₃` with `a₁ + a₂ + a₃ = 3` admits a piecewise-`C¹` anisotropic Barta witness `W`
and trace-zero multiplier `(c₁, c₂, c₃)` with non-negative pointwise Barta deficit across `ℝ³`
away from `bartaSurfaceSet3 R₁ R₂ R₃`. -/
theorem three_dim_barta_family_of_certificate
    (hCert : ThreeDimPPWBartaCoverHolds) :
    ∀ a₁ a₂ a₃ : ℝ,
      0 < a₁ → a₁ ≤ a₂ → a₂ ≤ a₃ → a₁ + a₂ + a₃ = 3 →
      ∃ (R₁ R₂ R₃ c₁ c₂ c₃ : ℝ) (W : AnisotropicBartaWitness3 R₁ R₂ R₃),
        c₁ + c₂ + c₃ = 0 ∧
        ∀ y : Space3, y ∉ bartaSurfaceSet3 R₁ R₂ R₃ →
          0 ≤ ppw3dBartaPotential a₁ a₂ a₃ c₁ c₂ c₃ y - ppw3dBartaOp a₁ a₂ a₃ W y := by
  obtain ⟨hCertR1, hTris⟩ := hCert
  intro a₁ a₂ a₃ ha₁ ha₁₂ ha₂₃ ha_sum
  have ha₂ : 0 < a₂ := lt_of_lt_of_le ha₁ ha₁₂
  have ha₃ : 0 < a₃ := lt_of_lt_of_le ha₂ ha₂₃
  let p : ℝ := (2 / 3 : ℝ) * (a₂ - a₁)
  let q : ℝ := (1 / 3 : ℝ) * (a₃ - a₂)
  have hp : 0 ≤ p := by dsimp [p]; linarith
  have hq : 0 ≤ q := by dsimp [q]; linarith
  have hpq_eq : p + q = 1 - a₁ := by dsimp [p, q]; linarith
  have hpq_lt1 : p + q < 1 := by linarith
  have ha₁_p : a₁ = 1 - p - q := by dsimp [p, q]; linarith
  have ha₂_p : a₂ = 1 + p / 2 - q := by dsimp [p, q]; linarith
  have ha₃_p : a₃ = 1 + p / 2 + 2 * q := by dsimp [p, q]; linarith
  rcases eq_or_lt_of_le (add_nonneg hp hq) with hh0 | hh_pos
  · have hp0 : p = 0 := by linarith
    have hq0 : q = 0 := by linarith
    have h1 : a₁ = 1 := by linarith
    have h2 : a₂ = 1 := by linarith
    have h3 : a₃ = 1 := by linarith
    rw [h1, h2, h3]
    exact isotropic_barta_witness3
  · rcases le_or_gt (p + q) (1 / 8 : ℝ) with hh_le | hh_gt
    · let h : ℝ := p + q
      let τ : ℝ := q / h
      have hτ0 : 0 ≤ τ := div_nonneg hq hh_pos.le
      have hτ1 : τ ≤ 1 := (div_le_one hh_pos).mpr (by linarith)
      have hq_τ : (p + q) * τ = q := mul_div_cancel₀ q hh_pos.ne'
      have hh_def : h = p + q := rfl
      have he1 : a₁ = 1 + h * regime1DirE τ 0 := by
        rw [regime1DirE_0, hh_def]; linarith
      have he2 : a₂ = 1 + h * regime1DirE τ 1 := by
        rw [regime1DirE_1, hh_def]; linarith
      have he3 : a₃ = 1 + h * regime1DirE τ 2 := by
        rw [regime1DirE_2, hh_def]; linarith
      rw [he1, he2, he3]
      exact regime1_barta_witness3 hCertR1 hh_pos hh_le hτ0 hτ1
    · rcases le_or_gt (p + q) (3 / 16 : ℝ) with hs1 | hs1
      · exact strip_barta_witness3 hTris (d := 16) (m := 2) (Or.inl ⟨rfl, by omega, by omega⟩)
          hp hq (by norm_num; linarith) (by norm_num; linarith) ha₁ ha₂ ha₃ ha₁_p ha₂_p ha₃_p
      rcases le_or_gt (p + q) (1 / 4 : ℝ) with hs2 | hs2
      · exact strip_barta_witness3 hTris (d := 16) (m := 3) (Or.inl ⟨rfl, by omega, by omega⟩)
          hp hq (by norm_num; linarith) (by norm_num; linarith) ha₁ ha₂ ha₃ ha₁_p ha₂_p ha₃_p
      rcases le_or_gt (p + q) (3 / 8 : ℝ) with hs3 | hs3
      · exact strip_barta_witness3 hTris (d := 8) (m := 2) (Or.inr ⟨rfl, by omega, by omega⟩)
          hp hq (by norm_num; linarith) (by norm_num; linarith) ha₁ ha₂ ha₃ ha₁_p ha₂_p ha₃_p
      rcases le_or_gt (p + q) (4 / 8 : ℝ) with hs4 | hs4
      · exact strip_barta_witness3 hTris (d := 8) (m := 3) (Or.inr ⟨rfl, by omega, by omega⟩)
          hp hq (by norm_num; linarith) (by norm_num; linarith) ha₁ ha₂ ha₃ ha₁_p ha₂_p ha₃_p
      rcases le_or_gt (p + q) (5 / 8 : ℝ) with hs5 | hs5
      · exact strip_barta_witness3 hTris (d := 8) (m := 4) (Or.inr ⟨rfl, by omega, by omega⟩)
          hp hq (by norm_num; linarith) (by norm_num; linarith) ha₁ ha₂ ha₃ ha₁_p ha₂_p ha₃_p
      rcases le_or_gt (p + q) (6 / 8 : ℝ) with hs6 | hs6
      · exact strip_barta_witness3 hTris (d := 8) (m := 5) (Or.inr ⟨rfl, by omega, by omega⟩)
          hp hq (by norm_num; linarith) (by norm_num; linarith) ha₁ ha₂ ha₃ ha₁_p ha₂_p ha₃_p
      rcases le_or_gt (p + q) (7 / 8 : ℝ) with hs7 | hs7
      · exact strip_barta_witness3 hTris (d := 8) (m := 6) (Or.inr ⟨rfl, by omega, by omega⟩)
          hp hq (by norm_num; linarith) (by norm_num; linarith) ha₁ ha₂ ha₃ ha₁_p ha₂_p ha₃_p
      · exact strip_barta_witness3 hTris (d := 8) (m := 7) (Or.inr ⟨rfl, by omega, by omega⟩)
          hp hq (by norm_num; linarith) (by norm_num; linarith) ha₁ ha₂ ha₃ ha₁_p ha₂_p ha₃_p

end

end TruthMines.PPWEigenvalueSumConjecture3D
