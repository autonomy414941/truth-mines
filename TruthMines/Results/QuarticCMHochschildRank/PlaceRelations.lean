module

public import TruthMines.Results.QuarticCMHochschildRank.GrassmannBridge
public import TruthMines.Results.QuarticCMHochschildRank.MatrixModel

/-!
# Single-Place and Two-Place Exterior-Algebra Identities on `DolbeaultCohomology K 8`

This module establishes the fundamental exterior-algebra relations for the two-place RM `(1, 1)`
polarizations `placeThetaForm u off` and rational `(2, 2)` `F`-Weil classes `placeWeilForm u off`
inside Mathlib's `DolbeaultCohomology K 8 = ExteriorAlgebra K (CotangentSpace K 8)`:

* Centrality of even-degree place generators (`placeThetaForm_central`, `placeWeilForm_central`).
* Orthogonality `placeThetaForm u off * placeWeilForm u off = 0` (`placeThetaForm_mul_placeWeilForm`).
* Exact square identity `placeWeilForm u off * placeWeilForm u off = (216 * u ^ 3) • placeTopForm off`
  over any commutative ring `K` (`placeWeilForm_sq`).
-/


@[expose] public section
noncomputable section

namespace TruthMines.QuarticCMHochschildRank

open scoped BigOperators ExteriorAlgebra

section SinglePlaceExteriorIdentities

variable {K : Type*} [CommRing K] {M : Type*} [AddCommGroup M] [Module K M]

private lemma ext_quad_central (x₁ x₂ y₁ y₂ : M) (z : ExteriorAlgebra K M) :
    (ExteriorAlgebra.ι K x₁ * ExteriorAlgebra.ι K x₂ *
        ExteriorAlgebra.ι K y₁ * ExteriorAlgebra.ι K y₂) * z =
      z * (ExteriorAlgebra.ι K x₁ * ExteriorAlgebra.ι K x₂ *
        ExteriorAlgebra.ι K y₁ * ExteriorAlgebra.ι K y₂) := by
  have h1 : ExteriorAlgebra.ι K x₁ * ExteriorAlgebra.ι K x₂ *
      ExteriorAlgebra.ι K y₁ * ExteriorAlgebra.ι K y₂ =
    (ExteriorAlgebra.ι K x₁ * ExteriorAlgebra.ι K x₂) *
      (ExteriorAlgebra.ι K y₁ * ExteriorAlgebra.ι K y₂) := by
    simp only [mul_assoc]
  rw [h1, mul_assoc, exterior_pair_central y₁ y₂ z, ← mul_assoc,
    exterior_pair_central x₁ x₂ z, mul_assoc]

private lemma pair_kill_a1 (x₁ v x₂ y₁ y₂ : M) :
    (ExteriorAlgebra.ι K x₁ * ExteriorAlgebra.ι K v) *
      (ExteriorAlgebra.ι K x₁ * ExteriorAlgebra.ι K x₂ *
        ExteriorAlgebra.ι K y₁ * ExteriorAlgebra.ι K y₂) = 0 := by
  have h : (ExteriorAlgebra.ι K x₁ * ExteriorAlgebra.ι K v) * ExteriorAlgebra.ι K x₁ = 0 := by
    rw [mul_assoc, exterior_ι_anticomm (K := K) v x₁, mul_neg, ← mul_assoc,
      ExteriorAlgebra.ι_sq_zero, zero_mul, neg_zero]
  simp only [← mul_assoc]
  rw [h, zero_mul, zero_mul, zero_mul]

private lemma pair_kill_a2 (x₂ v x₁ y₁ y₂ : M) :
    (ExteriorAlgebra.ι K x₂ * ExteriorAlgebra.ι K v) *
      (ExteriorAlgebra.ι K x₁ * ExteriorAlgebra.ι K x₂ *
        ExteriorAlgebra.ι K y₁ * ExteriorAlgebra.ι K y₂) = 0 := by
  have hswap : ExteriorAlgebra.ι K x₁ * ExteriorAlgebra.ι K x₂ *
      ExteriorAlgebra.ι K y₁ * ExteriorAlgebra.ι K y₂ =
    -(ExteriorAlgebra.ι K x₂ * ExteriorAlgebra.ι K x₁ *
      ExteriorAlgebra.ι K y₁ * ExteriorAlgebra.ι K y₂) := by
    rw [exterior_ι_anticomm (K := K) x₁ x₂]
    simp only [neg_mul]
  rw [hswap, mul_neg, pair_kill_a1, neg_zero]

private lemma pair_kill_b1 (u y₁ x₁ x₂ y₂ : M) :
    (ExteriorAlgebra.ι K u * ExteriorAlgebra.ι K y₁) *
      (ExteriorAlgebra.ι K x₁ * ExteriorAlgebra.ι K x₂ *
        ExteriorAlgebra.ι K y₁ * ExteriorAlgebra.ι K y₂) = 0 := by
  have hassoc : ExteriorAlgebra.ι K x₁ * ExteriorAlgebra.ι K x₂ *
      ExteriorAlgebra.ι K y₁ * ExteriorAlgebra.ι K y₂ =
    (ExteriorAlgebra.ι K x₁ * ExteriorAlgebra.ι K x₂) *
      (ExteriorAlgebra.ι K y₁ * ExteriorAlgebra.ι K y₂) := by
    simp only [mul_assoc]
  rw [hassoc, ← mul_assoc, ← exterior_pair_central x₁ x₂, mul_assoc]
  have h : (ExteriorAlgebra.ι K u * ExteriorAlgebra.ι K y₁) *
      (ExteriorAlgebra.ι K y₁ * ExteriorAlgebra.ι K y₂) = 0 := by
    rw [← mul_assoc, mul_assoc (ExteriorAlgebra.ι K u), ExteriorAlgebra.ι_sq_zero,
      mul_zero, zero_mul]
  rw [h, mul_zero]

private lemma pair_kill_b2 (u y₂ x₁ x₂ y₁ : M) :
    (ExteriorAlgebra.ι K u * ExteriorAlgebra.ι K y₂) *
      (ExteriorAlgebra.ι K x₁ * ExteriorAlgebra.ι K x₂ *
        ExteriorAlgebra.ι K y₁ * ExteriorAlgebra.ι K y₂) = 0 := by
  have hswap : ExteriorAlgebra.ι K x₁ * ExteriorAlgebra.ι K x₂ *
      ExteriorAlgebra.ι K y₁ * ExteriorAlgebra.ι K y₂ =
    -(ExteriorAlgebra.ι K x₁ * ExteriorAlgebra.ι K x₂ *
      ExteriorAlgebra.ι K y₂ * ExteriorAlgebra.ι K y₁) := by
    rw [mul_assoc (ExteriorAlgebra.ι K x₁ * ExteriorAlgebra.ι K x₂),
      exterior_ι_anticomm (K := K) y₁ y₂, mul_neg, ← mul_assoc]
  rw [hswap, mul_neg, pair_kill_b1, neg_zero]

private lemma cross_pair_swap₁ (u₀ u₁ u₂ v₀ v₁ v₂ : M) :
    (ExteriorAlgebra.ι K u₀ * ExteriorAlgebra.ι K v₀) *
      (ExteriorAlgebra.ι K u₁ * ExteriorAlgebra.ι K u₂ *
        ExteriorAlgebra.ι K v₁ * ExteriorAlgebra.ι K v₂) =
    (ExteriorAlgebra.ι K u₁ * ExteriorAlgebra.ι K v₁) *
      (ExteriorAlgebra.ι K u₀ * ExteriorAlgebra.ι K u₂ *
        ExteriorAlgebra.ι K v₀ * ExteriorAlgebra.ι K v₂) := by
  let g := ExteriorAlgebra.ι K (M := M)
  have hlhs : (g u₀ * g v₀) * (g u₁ * g u₂ * g v₁ * g v₂) =
      (g u₀ * g u₁ * g u₂) * (g v₀ * g v₁ * g v₂) := by
    have h1 : g u₁ * g u₂ * g v₁ * g v₂ = (g u₁ * g u₂) * (g v₁ * g v₂) := by
      simp only [mul_assoc]
    rw [h1, ← mul_assoc, mul_assoc (g u₀) (g v₀) (g u₁ * g u₂),
      ← exterior_pair_central u₁ u₂ (g v₀)]
    dsimp only [g]
    simp only [mul_assoc]
  have hrhs : (g u₁ * g v₁) * (g u₀ * g u₂ * g v₀ * g v₂) =
      (g u₀ * g u₁ * g u₂) * (g v₀ * g v₁ * g v₂) := by
    have h1 : g u₀ * g u₂ * g v₀ * g v₂ = (g u₀ * g u₂) * (g v₀ * g v₂) := by
      simp only [mul_assoc]
    rw [h1, ← mul_assoc, mul_assoc (g u₁) (g v₁) (g u₀ * g u₂),
      ← exterior_pair_central u₀ u₂ (g v₁)]
    dsimp only [g]
    have hu : ExteriorAlgebra.ι K u₁ * (ExteriorAlgebra.ι K u₀ * ExteriorAlgebra.ι K u₂) =
        -(ExteriorAlgebra.ι K u₀ * ExteriorAlgebra.ι K u₁ * ExteriorAlgebra.ι K u₂) := by
      rw [← mul_assoc, exterior_ι_anticomm (K := K) u₁ u₀, neg_mul]
    have hv : ExteriorAlgebra.ι K v₁ * (ExteriorAlgebra.ι K v₀ * ExteriorAlgebra.ι K v₂) =
        -(ExteriorAlgebra.ι K v₀ * ExteriorAlgebra.ι K v₁ * ExteriorAlgebra.ι K v₂) := by
      rw [← mul_assoc, exterior_ι_anticomm (K := K) v₁ v₀, neg_mul]
    have hassoc : ExteriorAlgebra.ι K u₁ *
        (ExteriorAlgebra.ι K u₀ * ExteriorAlgebra.ι K u₂ * ExteriorAlgebra.ι K v₁) *
        (ExteriorAlgebra.ι K v₀ * ExteriorAlgebra.ι K v₂) =
      (ExteriorAlgebra.ι K u₁ * (ExteriorAlgebra.ι K u₀ * ExteriorAlgebra.ι K u₂)) *
        (ExteriorAlgebra.ι K v₁ * (ExteriorAlgebra.ι K v₀ * ExteriorAlgebra.ι K v₂)) := by
      simp only [mul_assoc]
    rw [hassoc, hu, hv, neg_mul_neg]
  exact hlhs.trans hrhs.symm

private lemma cross_pair_swap₂ (u₀ u₂ u₃ v₀ v₂ v₃ : M) :
    (ExteriorAlgebra.ι K u₂ * ExteriorAlgebra.ι K v₂) *
      (ExteriorAlgebra.ι K u₀ * ExteriorAlgebra.ι K u₃ *
        ExteriorAlgebra.ι K v₀ * ExteriorAlgebra.ι K v₃) =
    (ExteriorAlgebra.ι K u₃ * ExteriorAlgebra.ι K v₃) *
      (ExteriorAlgebra.ι K u₀ * ExteriorAlgebra.ι K u₂ *
        ExteriorAlgebra.ι K v₀ * ExteriorAlgebra.ι K v₂) := by
  let g := ExteriorAlgebra.ι K (M := M)
  have hL : g u₀ * g u₃ * g v₀ * g v₃ = g u₃ * g u₀ * g v₃ * g v₀ := by
    calc g u₀ * g u₃ * g v₀ * g v₃
        = (g u₀ * g u₃) * (g v₀ * g v₃) := by simp only [mul_assoc]
      _ = (-(g u₃ * g u₀)) * (-(g v₃ * g v₀)) := by
          rw [exterior_ι_anticomm (K := K) u₀ u₃, exterior_ι_anticomm (K := K) v₀ v₃]
      _ = g u₃ * g u₀ * g v₃ * g v₀ := by rw [neg_mul_neg]; simp only [mul_assoc]
  have hR : g u₀ * g u₂ * g v₀ * g v₂ = g u₂ * g u₀ * g v₂ * g v₀ := by
    calc g u₀ * g u₂ * g v₀ * g v₂
        = (g u₀ * g u₂) * (g v₀ * g v₂) := by simp only [mul_assoc]
      _ = (-(g u₂ * g u₀)) * (-(g v₂ * g v₀)) := by
          rw [exterior_ι_anticomm (K := K) u₀ u₂, exterior_ι_anticomm (K := K) v₀ v₂]
      _ = g u₂ * g u₀ * g v₂ * g v₀ := by rw [neg_mul_neg]; simp only [mul_assoc]
  rw [hL, hR]
  exact cross_pair_swap₁ u₂ u₃ u₀ v₂ v₃ v₀

lemma placeThetaForm_central (u : K) (off : Fin 2) (z : DolbeaultCohomology K 8) :
    placeThetaForm u off * z = z * placeThetaForm u off := by
  dsimp [placeThetaForm, holGen, antiGen]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  repeat rw [exterior_pair_central]

lemma placeWeilForm_central (u : K) (off : Fin 2) (z : DolbeaultCohomology K 8) :
    placeWeilForm u off * z = z * placeWeilForm u off := by
  dsimp [placeWeilForm, holGen, antiGen]
  simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
  repeat rw [ext_quad_central]

lemma placeThetaForm_mul_placeWeilForm (u : K) (off : Fin 2) :
    placeThetaForm u off * placeWeilForm u off = 0 := by
  dsimp [placeThetaForm, placeWeilForm, holGen, antiGen]
  set x0 : CotangentSpace K 8 := (Pi.single ⟨4 * off.val, by omega⟩ 1, 0)
  set x1 : CotangentSpace K 8 := (Pi.single ⟨4 * off.val + 1, by omega⟩ 1, 0)
  set x2 : CotangentSpace K 8 := (Pi.single ⟨4 * off.val + 2, by omega⟩ 1, 0)
  set x3 : CotangentSpace K 8 := (Pi.single ⟨4 * off.val + 3, by omega⟩ 1, 0)
  set y0 : CotangentSpace K 8 := (0, Pi.single ⟨4 * off.val, by omega⟩ 1)
  set y1 : CotangentSpace K 8 := (0, Pi.single ⟨4 * off.val + 1, by omega⟩ 1)
  set y2 : CotangentSpace K 8 := (0, Pi.single ⟨4 * off.val + 2, by omega⟩ 1)
  set y3 : CotangentSpace K 8 := (0, Pi.single ⟨4 * off.val + 3, by omega⟩ 1)
  simp only [add_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul,
    pair_kill_a1, pair_kill_a2, pair_kill_b1, pair_kill_b2,
    smul_zero, add_zero, zero_add]
  rw [cross_pair_swap₁ x0 x1 x3 y0 y1 y2,
      cross_pair_swap₁ x0 x1 x2 y0 y1 y3,
      cross_pair_swap₂ x1 x2 x3 y0 y2 y3,
      cross_pair_swap₂ x0 x2 x3 y1 y2 y3]
  have hcoef : (3 * u) * (3 * u) = 9 * u ^ 2 := by ring
  rw [hcoef]
  abel

end SinglePlaceExteriorIdentities

section WeilSquaresAndCubes

variable {K : Type*} [CommRing K]

/-- Top `8`-form `a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃` of place `off` in `DolbeaultCohomology K 8`. -/
def placeTopForm (off : Fin 2) : DolbeaultCohomology K 8 :=
  let o : ℕ := 4 * off.val
  holGen ⟨o + 0, by omega⟩ * holGen ⟨o + 1, by omega⟩ *
  holGen ⟨o + 2, by omega⟩ * holGen ⟨o + 3, by omega⟩ *
  antiGen ⟨o + 0, by omega⟩ * antiGen ⟨o + 1, by omega⟩ *
  antiGen ⟨o + 2, by omega⟩ * antiGen ⟨o + 3, by omega⟩

private lemma quad_mul_same_zero {M : Type*} [AddCommGroup M] [Module K M]
    (x₁ x₂ y₁ y₂ z₁ z₂ w₁ w₂ : M)
    (h : x₁ = z₁ ∨ x₁ = z₂ ∨ x₂ = z₁ ∨ x₂ = z₂ ∨ y₁ = w₁ ∨ y₁ = w₂ ∨ y₂ = w₁ ∨ y₂ = w₂) :
    (ExteriorAlgebra.ι K x₁ * ExteriorAlgebra.ι K x₂ *
        ExteriorAlgebra.ι K y₁ * ExteriorAlgebra.ι K y₂) *
      (ExteriorAlgebra.ι K z₁ * ExteriorAlgebra.ι K z₂ *
        ExteriorAlgebra.ι K w₁ * ExteriorAlgebra.ι K w₂) = 0 := by
  let g := ExteriorAlgebra.ι K (M := M)
  have hmid : (g x₁ * g x₂ * g y₁ * g y₂) * (g z₁ * g z₂ * g w₁ * g w₂) =
      ((g x₁ * g x₂) * (g z₁ * g z₂)) * ((g y₁ * g y₂) * (g w₁ * g w₂)) := by
    have h1 : g x₁ * g x₂ * g y₁ * g y₂ = (g x₁ * g x₂) * (g y₁ * g y₂) := by
      simp only [mul_assoc]
    have h2 : g z₁ * g z₂ * g w₁ * g w₂ = (g z₁ * g z₂) * (g w₁ * g w₂) := by
      simp only [mul_assoc]
    rw [h1, h2, mul_assoc (g x₁ * g x₂), ← mul_assoc (g y₁ * g y₂),
      ← exterior_pair_central z₁ z₂ (g y₁ * g y₂)]
    dsimp only [g]
    simp only [mul_assoc]
  rw [hmid]
  have hp1 : ∀ a b c : M, (g a * g b) * (g a * g c) = 0 := by
    intro a b c
    rw [← mul_assoc, mul_assoc (g a), exterior_ι_anticomm (K := K) b a, mul_neg,
      ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul, neg_zero, zero_mul]
  have hp2 : ∀ a b c : M, (g a * g b) * (g c * g a) = 0 := by
    intro a b c
    rw [exterior_ι_anticomm (K := K) c a, mul_neg, hp1, neg_zero]
  have hp3 : ∀ a b c : M, (g b * g a) * (g a * g c) = 0 := by
    intro a b c
    rw [← mul_assoc, mul_assoc (g b), ExteriorAlgebra.ι_sq_zero, mul_zero, zero_mul]
  have hp4 : ∀ a b c : M, (g b * g a) * (g c * g a) = 0 := by
    intro a b c
    rw [exterior_ι_anticomm (K := K) c a, mul_neg, hp3, neg_zero]
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hp1, zero_mul]
  · rw [hp2, zero_mul]
  · rw [hp3, zero_mul]
  · rw [hp4, zero_mul]
  · rw [hp1 y₁ y₂ w₂, mul_zero]
  · rw [hp2 y₁ y₂ w₁, mul_zero]
  · rw [hp3 y₂ y₁ w₂, mul_zero]
  · rw [hp4 y₂ y₁ w₁, mul_zero]

lemma placeWeilForm_sq (u : K) (off : Fin 2) :
    placeWeilForm u off * placeWeilForm u off = (216 * u ^ 3) • placeTopForm off := by
  dsimp [placeWeilForm, placeTopForm, holGen, antiGen]
  set x0 : CotangentSpace K 8 := (Pi.single ⟨4 * off.val, by omega⟩ 1, 0)
  set x1 : CotangentSpace K 8 := (Pi.single ⟨4 * off.val + 1, by omega⟩ 1, 0)
  set x2 : CotangentSpace K 8 := (Pi.single ⟨4 * off.val + 2, by omega⟩ 1, 0)
  set x3 : CotangentSpace K 8 := (Pi.single ⟨4 * off.val + 3, by omega⟩ 1, 0)
  set y0 : CotangentSpace K 8 := (0, Pi.single ⟨4 * off.val, by omega⟩ 1)
  set y1 : CotangentSpace K 8 := (0, Pi.single ⟨4 * off.val + 1, by omega⟩ 1)
  set y2 : CotangentSpace K 8 := (0, Pi.single ⟨4 * off.val + 2, by omega⟩ 1)
  set y3 : CotangentSpace K 8 := (0, Pi.single ⟨4 * off.val + 3, by omega⟩ 1)
  let g := ExteriorAlgebra.ι K (M := CotangentSpace K 8)
  let T := g x0 * g x1 * g x2 * g x3 * g y0 * g y1 * g y2 * g y3
  have hmid : ∀ a b c d p q r s : CotangentSpace K 8,
      (g a * g b * g p * g q) * (g c * g d * g r * g s) =
        ((g a * g b) * (g c * g d)) * ((g p * g q) * (g r * g s)) := by
    intro a b c d p q r s
    have h1 : g a * g b * g p * g q = (g a * g b) * (g p * g q) := by simp only [mul_assoc]
    have h2 : g c * g d * g r * g s = (g c * g d) * (g r * g s) := by simp only [mul_assoc]
    rw [h1, h2, mul_assoc (g a * g b), ← mul_assoc (g p * g q),
      ← exterior_pair_central c d (g p * g q)]
    dsimp only [g]
    simp only [mul_assoc]
  have hx_12_03 : (g x1 * g x2) * (g x0 * g x3) = g x0 * g x1 * g x2 * g x3 := by
    rw [← mul_assoc, exterior_pair_central x1 x2 (g x0)]
    dsimp only [g]
    simp only [mul_assoc]
  have hx_03_12 : (g x0 * g x3) * (g x1 * g x2) = g x0 * g x1 * g x2 * g x3 := by
    rw [exterior_pair_central x0 x3 (g x1 * g x2), hx_12_03]
  have hx_02_13 : (g x0 * g x2) * (g x1 * g x3) = -(g x0 * g x1 * g x2 * g x3) := by
    rw [← mul_assoc, mul_assoc (g x0), exterior_ι_anticomm (K := K) x2 x1, mul_neg]
    dsimp only [g]
    simp only [← mul_assoc, neg_mul]
  have hx_13_02 : (g x1 * g x3) * (g x0 * g x2) = -(g x0 * g x1 * g x2 * g x3) := by
    rw [exterior_pair_central x1 x3 (g x0 * g x2)]
    exact hx_02_13
  have hy_02_13 : (g y0 * g y2) * (g y1 * g y3) = -(g y0 * g y1 * g y2 * g y3) := by
    rw [← mul_assoc, mul_assoc (g y0), exterior_ι_anticomm (K := K) y2 y1, mul_neg]
    dsimp only [g]
    simp only [← mul_assoc, neg_mul]
  have hy_13_02 : (g y1 * g y3) * (g y0 * g y2) = -(g y0 * g y1 * g y2 * g y3) := by
    rw [exterior_pair_central y1 y3 (g y0 * g y2)]
    exact hy_02_13
  have hy_12_03 : (g y1 * g y2) * (g y0 * g y3) = g y0 * g y1 * g y2 * g y3 := by
    rw [← mul_assoc, exterior_pair_central y1 y2 (g y0)]
    dsimp only [g]
    simp only [mul_assoc]
  have hy_03_12 : (g y0 * g y3) * (g y1 * g y2) = g y0 * g y1 * g y2 * g y3 := by
    rw [exterior_pair_central y0 y3 (g y1 * g y2), hy_12_03]
  have hT : (g x0 * g x1 * g x2 * g x3) * (g y0 * g y1 * g y2 * g y3) = T := by
    dsimp [T]; simp only [mul_assoc]
  -- Expand the 8 x 8 = 64 products: 56 vanish by quad_mul_same_zero, 8 give -T
  let m0 := g x1 * g x2 * g y0 * g y2
  let m1 := g x0 * g x3 * g y0 * g y2
  let m2 := g x0 * g x2 * g y1 * g y2
  let m3 := g x1 * g x3 * g y1 * g y2
  let m4 := g x0 * g x2 * g y0 * g y3
  let m5 := g x1 * g x3 * g y0 * g y3
  let m6 := g x1 * g x2 * g y1 * g y3
  let m7 := g x0 * g x3 * g y1 * g y3
  change ((9 * u ^ 2) • m0 + (9 * u ^ 2) • m1 + (9 * u ^ 2) • m2 - (3 * u) • m3 +
      (9 * u ^ 2) • m4 - (3 * u) • m5 - (3 * u) • m6 - (3 * u) • m7) *
    ((9 * u ^ 2) • m0 + (9 * u ^ 2) • m1 + (9 * u ^ 2) • m2 - (3 * u) • m3 +
      (9 * u ^ 2) • m4 - (3 * u) • m5 - (3 * u) • m6 - (3 * u) • m7) =
    (216 * u ^ 3) • T
  have hz : ∀ (a b : DolbeaultCohomology K 8), a * b = 0 →
      ∀ (c₁ c₂ : K), (c₁ • a) * (c₂ • b) = 0 := by
    intro a b hab c₁ c₂; rw [smul_mul_assoc, mul_smul_comm, hab, smul_zero, smul_zero]
  have h07 : m0 * m7 = -T := by rw [hmid, hx_12_03, hy_02_13, mul_neg, hT]
  have h70 : m7 * m0 = -T := by rw [hmid, hx_03_12, hy_13_02, mul_neg, hT]
  have h16 : m1 * m6 = -T := by rw [hmid, hx_03_12, hy_02_13, mul_neg, hT]
  have h61 : m6 * m1 = -T := by rw [hmid, hx_12_03, hy_13_02, mul_neg, hT]
  have h25 : m2 * m5 = -T := by rw [hmid, hx_02_13, hy_12_03, neg_mul, hT]
  have h52 : m5 * m2 = -T := by rw [hmid, hx_13_02, hy_03_12, neg_mul, hT]
  have h34 : m3 * m4 = -T := by rw [hmid, hx_13_02, hy_12_03, neg_mul, hT]
  have h43 : m4 * m3 = -T := by rw [hmid, hx_02_13, hy_03_12, neg_mul, hT]
  have h00 : m0 * m0 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h01 : m0 * m1 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have h02 : m0 * m2 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have h03 : m0 * m3 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h04 : m0 * m4 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have h05 : m0 * m5 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h06 : m0 * m6 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h10 : m1 * m0 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have h11 : m1 * m1 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h12 : m1 * m2 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h13 : m1 * m3 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have h14 : m1 * m4 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h15 : m1 * m5 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have h17 : m1 * m7 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h20 : m2 * m0 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have h21 : m2 * m1 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h22 : m2 * m2 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h23 : m2 * m3 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have h24 : m2 * m4 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h26 : m2 * m6 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have h27 : m2 * m7 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h30 : m3 * m0 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h31 : m3 * m1 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have h32 : m3 * m2 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have h33 : m3 * m3 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h35 : m3 * m5 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h36 : m3 * m6 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h37 : m3 * m7 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have h40 : m4 * m0 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have h41 : m4 * m1 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h42 : m4 * m2 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h44 : m4 * m4 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h45 : m4 * m5 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have h46 : m4 * m6 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have h47 : m4 * m7 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h50 : m5 * m0 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h51 : m5 * m1 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have h53 : m5 * m3 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h54 : m5 * m4 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have h55 : m5 * m5 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h56 : m5 * m6 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h57 : m5 * m7 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have h60 : m6 * m0 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h62 : m6 * m2 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have h63 : m6 * m3 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h64 : m6 * m4 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have h65 : m6 * m5 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h66 : m6 * m6 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h67 : m6 * m7 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have h71 : m7 * m1 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h72 : m7 * m2 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h73 : m7 * m3 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have h74 : m7 * m4 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h75 : m7 * m5 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have h76 : m7 * m6 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have h77 : m7 * m7 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  simp only [add_mul, sub_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul,
    h00, h01, h02, h03, h04, h05, h06, h07,
    h10, h11, h12, h13, h14, h15, h16, h17,
    h20, h21, h22, h23, h24, h25, h26, h27,
    h30, h31, h32, h33, h34, h35, h36, h37,
    h40, h41, h42, h43, h44, h45, h46, h47,
    h50, h51, h52, h53, h54, h55, h56, h57,
    h60, h61, h62, h63, h64, h65, h66, h67,
    h70, h71, h72, h73, h74, h75, h76, h77,
    smul_zero, smul_neg, add_zero, zero_add, sub_zero, sub_neg_eq_add]
  rw [← add_smul, ← add_smul, ← add_smul, ← add_smul, ← add_smul, ← add_smul, ← add_smul]
  congr 1
  ring

end WeilSquaresAndCubes

end TruthMines.QuarticCMHochschildRank
