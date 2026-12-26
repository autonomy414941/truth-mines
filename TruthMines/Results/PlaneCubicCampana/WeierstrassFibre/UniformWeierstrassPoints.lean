-- SPDX-License-Identifier: Apache-2.0
/-
Copyright 2026 Truth Mines Contributors.
Portions adapted from `https://github.com/AndrewVSutherland/alpoge-anon-claude`
(Copyright 2026 Levent Alpöge; Copyright 2026 Andrew V. Sutherland),
licensed under the Apache License, Version 2.0.

# Curve-Uniform Rational Point Helper on Rational Weierstrass Elliptic Curves

Internal helper module for `TruthMines.Results.PlaneCubicCampana`: combines `HalvingFieldRankBound`,
`DoublingArakelovDeterminant`, `CanonicalHeightLowerBound`, and Mordell–Weil lattice ball packing
(`TruthMines.Core.NumberTheory.Transcendence.Packing`) to obtain the curve-uniform rational point
bound `weierstrass_uniform_rational_points_le` (`O_ε(B^ε)` points of projective height
`H([x : y : 1]) ≤ B` in `ℙ²(ℚ)`, with `0` assigned projective height `1`, across all smooth
Weierstrass elliptic curves over `ℚ`; compare Glas and Hochfilzer, `arXiv:2401.04759v1`,
Proposition 1.4, together with `ClassGroupsAndFields` in `AndrewVSutherland/alpoge-anon-claude`
and Goel, `hexagon:2612.01114v1`). Used exclusively to bound genus-`1` Campana twists over
transversal lines in `CurveBound.lean`.
-/


module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import TruthMines.Core.NumberTheory.Transcendence.Packing
public import TruthMines.Results.PlaneCubicCampana.WeierstrassFibre.CanonicalHeightLowerBound

@[expose] public section

noncomputable section

open scoped Classical Finset BigOperators NumberField Polynomial nonZeroDivisors
open Real NumberField Polynomial WeierstrassCurve WeierstrassCurve.Affine
open TruthMines.Core
open TruthMines.Core.NumberTheory

set_option linter.style.haveILetI false

namespace TruthMines.Results.PlaneCubicCampana.WeierstrassFibre

/-! ## Section 1: Mordell–Weil Lattice Euclidean Packing Bound -/

private structure QuadSpace (n : ℕ) where
  vec : Fin n → ℝ

private instance (n : ℕ) : AddCommGroup (QuadSpace n) where
  zero := ⟨0⟩
  add x y := ⟨x.vec + y.vec⟩
  neg x := ⟨-x.vec⟩
  sub x y := ⟨x.vec - y.vec⟩
  nsmul k x := ⟨k • x.vec⟩
  zsmul k x := ⟨k • x.vec⟩
  add_assoc _ _ _ := congrArg QuadSpace.mk (add_assoc _ _ _)
  zero_add _ := congrArg QuadSpace.mk (zero_add _)
  add_zero _ := congrArg QuadSpace.mk (add_zero _)
  neg_add_cancel _ := congrArg QuadSpace.mk (neg_add_cancel _)
  add_comm _ _ := congrArg QuadSpace.mk (add_comm _ _)
  sub_eq_add_neg _ _ := congrArg QuadSpace.mk (sub_eq_add_neg _ _)
  nsmul_zero _ := congrArg QuadSpace.mk (zero_nsmul _)
  nsmul_succ k x := congrArg QuadSpace.mk (succ_nsmul x.vec k)
  zsmul_zero' _ := congrArg QuadSpace.mk (zero_zsmul _)
  zsmul_succ' k x := congrArg QuadSpace.mk (SubNegMonoid.zsmul_succ' k x.vec)
  zsmul_neg' k x := congrArg QuadSpace.mk (SubNegMonoid.zsmul_neg' k x.vec)

private instance (n : ℕ) : Module ℝ (QuadSpace n) where
  smul c x := ⟨c • x.vec⟩
  one_smul _ := congrArg QuadSpace.mk (one_smul ℝ _)
  mul_smul _ _ _ := congrArg QuadSpace.mk (mul_smul _ _ _)
  smul_zero _ := congrArg QuadSpace.mk (smul_zero _)
  smul_add _ _ _ := congrArg QuadSpace.mk (smul_add _ _ _)
  add_smul _ _ _ := congrArg QuadSpace.mk (add_smul _ _ _)
  zero_smul _ := congrArg QuadSpace.mk (zero_smul ℝ _)

private def quadSpaceLinearEquiv (n : ℕ) : QuadSpace n ≃ₗ[ℝ] (Fin n → ℝ) where
  toFun := QuadSpace.vec
  invFun := QuadSpace.mk
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private instance (n : ℕ) : FiniteDimensional ℝ (QuadSpace n) :=
  Module.Finite.equiv (quadSpaceLinearEquiv n).symm

private lemma finrank_quadSpace (n : ℕ) : Module.finrank ℝ (QuadSpace n) = n := by
  rw [(quadSpaceLinearEquiv n).finrank_eq, Module.finrank_pi, Fintype.card_fin]

private lemma quad_neg {G : Type*} [AddCommGroup G] {h : G → ℝ}
    (h0 : h 0 = 0) (hpara : ∀ P Q : G, h (P + Q) + h (P - Q) = 2 * h P + 2 * h Q) (Q : G) :
    h (-Q) = h Q := by
  have hp := hpara 0 Q
  simp only [zero_add, zero_sub, h0, mul_zero] at hp
  linarith

private lemma quad_nsmul {G : Type*} [AddCommGroup G] {h : G → ℝ}
    (h0 : h 0 = 0) (hpara : ∀ P Q : G, h (P + Q) + h (P - Q) = 2 * h P + 2 * h Q)
    (Q : G) (k : ℕ) :
    h (k • Q) = (k : ℝ) ^ 2 * h Q := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | k
    · simp [h0]
    · simp
    · have hp := hpara ((k + 1) • Q) Q
      have h1 : (k + 1) • Q + Q = (k + 2) • Q := (succ_nsmul Q (k + 1)).symm
      have h2 : (k + 1) • Q - Q = k • Q := by rw [succ_nsmul, add_sub_cancel_right]
      rw [h1, h2, ih (k + 1) (by omega), ih k (by omega)] at hp
      push_cast at hp ⊢
      linarith

private lemma quad_eq_zero_of_torsion {G : Type*} [AddCommGroup G] {h : G → ℝ}
    (h0 : h 0 = 0) (hpara : ∀ P Q : G, h (P + Q) + h (P - Q) = 2 * h P + 2 * h Q)
    {Q : G} (hQ : IsOfFinAddOrder Q) :
    h Q = 0 := by
  obtain ⟨m, hm_pos, hm0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hQ
  have hmul := quad_nsmul h0 hpara Q m
  rw [hm0, h0] at hmul
  have hm_ne : ((m : ℝ) ^ 2) ≠ 0 := by positivity
  exact (mul_eq_zero.mp hmul.symm).resolve_left hm_ne

private lemma quad_add_torsion {G : Type*} [AddCommGroup G] {h : G → ℝ}
    (h0 : h 0 = 0) (hpara : ∀ P Q : G, h (P + Q) + h (P - Q) = 2 * h P + 2 * h Q)
    (P : G) {Q : G} (hQ : IsOfFinAddOrder Q) :
    h (P + Q) = h P := by
  have hQ0 : h Q = 0 := quad_eq_zero_of_torsion h0 hpara hQ
  have hlin : ∀ k : ℕ, h (P + k • Q) = h P + (k : ℝ) * (h (P + Q) - h P) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rcases k with _ | _ | k
      · simp
      · simp
      · have hp := hpara (P + (k + 1) • Q) Q
        have h1 : P + (k + 1) • Q + Q = P + (k + 2) • Q := by
          rw [add_assoc, ← succ_nsmul Q (k + 1)]
        have h2 : P + (k + 1) • Q - Q = P + k • Q := by
          rw [succ_nsmul, ← add_assoc, add_sub_cancel_right]
        rw [h1, h2, hQ0, ih (k + 1) (by omega), ih k (by omega)] at hp
        push_cast at hp ⊢
        linarith
  obtain ⟨m, hm_pos, hm0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hQ
  have hm := hlin m
  rw [hm0, add_zero] at hm
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  have hdiff : h (P + Q) - h P = 0 := by
    have : (m : ℝ) * (h (P + Q) - h P) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hm_ne
  linarith

private lemma jordan_von_neumann_int_quad {n : ℕ} {q : (Fin n → ℤ) → ℝ}
    (hq0 : q 0 = 0)
    (hqpara : ∀ u w : Fin n → ℤ, q (u + w) + q (u - w) = 2 * q u + 2 * q w) :
    ∃ M : Fin n → Fin n → ℝ,
      (∀ i j, M i j = M j i) ∧
      ∀ v : Fin n → ℤ, q v = ∑ i : Fin n, ∑ j : Fin n, M i j * (v i : ℝ) * (v j : ℝ) := by
  let b : (Fin n → ℤ) → (Fin n → ℤ) → ℝ := fun u w => (q (u + w) - q u - q w) / 2
  have hb_symm : ∀ u w, b u w = b w u := fun u w => by
    dsimp only [b]; rw [add_comm u w]; ring
  have hb_diag : ∀ u, b u u = q u := fun u => by
    dsimp only [b]
    have h2 := quad_nsmul hq0 hqpara u 2
    rw [two_nsmul] at h2
    norm_num at h2
    linarith
  have hq_neg : ∀ u, q (-u) = q u := quad_neg hq0 hqpara
  have hb_add_left : ∀ u₁ u₂ w, b (u₁ + u₂) w = b u₁ w + b u₂ w := by
    intro u₁ u₂ w
    have e1 := hqpara (u₁ + w) u₂
    have e2 := hqpara (u₂ + w) u₁
    have e3 := hqpara (u₁ - u₂) w
    have e4 := hqpara u₁ u₂
    have hrew1 : u₁ + w + u₂ = u₁ + u₂ + w := by abel
    have hrew2 : u₂ + w + u₁ = u₁ + u₂ + w := by abel
    have hrew3 : u₁ + w - u₂ = u₁ - u₂ + w := by abel
    have hrew4 : u₂ + w - u₁ = -(u₁ - u₂ - w) := by abel
    rw [hrew1, hrew3] at e1
    rw [hrew2, hrew4, hq_neg] at e2
    dsimp only [b]
    linarith
  let hb_hom : ∀ w, (Fin n → ℤ) →+ ℝ := fun w =>
    AddMonoidHom.mk' (fun u => b u w) (fun u₁ u₂ => hb_add_left u₁ u₂ w)
  have hb_zsmul_left : ∀ (c : ℤ) u w, b (c • u) w = (c : ℝ) * b u w := by
    intro c u w
    simpa [hb_hom, zsmul_eq_mul] using map_zsmul (hb_hom w) c u
  have hb_sum_left : ∀ (s : Finset (Fin n)) (f : Fin n → (Fin n → ℤ)) w,
      b (∑ i ∈ s, f i) w = ∑ i ∈ s, b (f i) w := by
    intro s f w
    exact map_sum (hb_hom w) f s
  let e : Fin n → (Fin n → ℤ) := fun i => Pi.single i 1
  have hv_decomp : ∀ v : Fin n → ℤ, v = ∑ i : Fin n, v i • e i := by
    intro v
    ext j
    simp [e, Pi.single_apply]
  refine ⟨fun i j => b (e i) (e j), fun i j => hb_symm (e i) (e j), fun v => ?_⟩
  rw [← hb_diag v]
  conv_lhs => rw [hv_decomp v]
  rw [hb_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hb_zsmul_left, hb_symm (e i), hb_sum_left]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hb_zsmul_left, hb_symm (e j) (e i)]
  ring

private lemma real_quadForm_nonneg_of_int_nonneg {n : ℕ} {M : Fin n → Fin n → ℝ}
    (hZ : ∀ v : Fin n → ℤ,
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, M i j * (v i : ℝ) * (v j : ℝ))
    (x : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, M i j * x i * x j := by
  by_contra hneg_not
  have hneg : ∑ i : Fin n, ∑ j : Fin n, M i j * x i * x j < 0 := lt_of_not_ge hneg_not
  let K : ℝ := ∑ i : Fin n, ∑ j : Fin n, |M i j|
  let X_max : ℝ := 1 + ∑ i : Fin n, |x i|
  have hX_pos : 0 < X_max := by
    dsimp only [X_max]
    have : 0 ≤ ∑ i : Fin n, |x i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hK_nn : 0 ≤ K :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  let δ : ℝ := -(∑ i : Fin n, ∑ j : Fin n, M i j * x i * x j)
  have hδ_pos : 0 < δ := neg_pos.mpr hneg
  obtain ⟨m, hm⟩ := exists_nat_gt ((2 * K * X_max) / δ + 1)
  have hm_pos : 0 < m := by
    have hnn : 0 ≤ (2 * K * X_max) / δ := by positivity
    have : (1 : ℝ) < (m : ℝ) := by linarith
    exact_mod_cast ( zero_lt_one.trans this )
  have hmR_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  let v : Fin n → ℤ := fun i => ⌊(m : ℝ) * x i⌋
  let y : Fin n → ℝ := fun i => (v i : ℝ) / (m : ℝ)
  have hy_nonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, M i j * y i * y j := by
    have hv := hZ v
    have hscale : (∑ i : Fin n, ∑ j : Fin n, M i j * y i * y j) =
        (∑ i : Fin n, ∑ j : Fin n, M i j * (v i : ℝ) * (v j : ℝ)) / (m : ℝ) ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [y]
      field_simp
    rw [hscale]
    exact div_nonneg hv (sq_nonneg _)
  have hy_diff : ∀ i : Fin n, |y i - x i| ≤ 1 / (m : ℝ) := by
    intro i
    dsimp only [y, v]
    have h1 : (m : ℝ) * x i - 1 < (⌊(m : ℝ) * x i⌋ : ℝ) := Int.sub_one_lt_floor _
    have h2 : (⌊(m : ℝ) * x i⌋ : ℝ) ≤ (m : ℝ) * x i := Int.floor_le _
    have hrew : (⌊(m : ℝ) * x i⌋ : ℝ) / (m : ℝ) - x i =
        ((⌊(m : ℝ) * x i⌋ : ℝ) - (m : ℝ) * x i) / (m : ℝ) := by
      field_simp
    rw [hrew, abs_div, abs_of_pos hmR_pos]
    refine div_le_div_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) hmR_pos.le <;> linarith
  have hx_bound : ∀ i : Fin n, |x i| ≤ X_max := fun i => by
    dsimp only [X_max]
    have : |x i| ≤ ∑ j : Fin n, |x j| :=
      Finset.single_le_sum (f := fun j : Fin n => |x j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)
    linarith
  have hy_bound : ∀ i : Fin n, |y i| ≤ X_max := fun i => by
    have h1 : |y i| ≤ |x i| + |y i - x i| := by
      calc |y i| = |x i + (y i - x i)| := by ring_nf
        _ ≤ |x i| + |y i - x i| := abs_add_le _ _
    have h2 : |y i - x i| ≤ 1 :=
      (hy_diff i).trans (div_le_one_of_le₀ (by exact_mod_cast hm_pos) hmR_pos.le)
    have h3 : |x i| ≤ ∑ j : Fin n, |x j| :=
      Finset.single_le_sum (f := fun j : Fin n => |x j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)
    dsimp only [X_max]
    linarith
  have hdiff_le :
      |(∑ i : Fin n, ∑ j : Fin n, M i j * y i * y j) -
        (∑ i : Fin n, ∑ j : Fin n, M i j * x i * x j)| ≤ (2 * K * X_max) / (m : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have houter : (2 * K * X_max) / (m : ℝ) =
        ∑ i : Fin n, ∑ j : Fin n, |M i j| * (2 * X_max / (m : ℝ)) := by
      dsimp only [K]
      simp_rw [← Finset.sum_mul]
      ring
    rw [houter]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have hfactor : M i j * y i * y j - M i j * x i * x j =
        M i j * ((y i - x i) * y j + x i * (y j - x j)) := by ring
    rw [hfactor, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc |(y i - x i) * y j + x i * (y j - x j)|
        ≤ |(y i - x i) * y j| + |x i * (y j - x j)| := abs_add_le _ _
      _ = |y i - x i| * |y j| + |x i| * |y j - x j| := by rw [abs_mul, abs_mul]
      _ ≤ (1 / (m : ℝ)) * X_max + X_max * (1 / (m : ℝ)) :=
          add_le_add (mul_le_mul (hy_diff i) (hy_bound j) (abs_nonneg _) (by positivity))
            (mul_le_mul (hx_bound i) (hy_diff j) (abs_nonneg _) hX_pos.le)
      _ = 2 * X_max / (m : ℝ) := by ring
  have hge_δ : δ ≤ (2 * K * X_max) / (m : ℝ) := by
    have hle := (le_abs_self _).trans hdiff_le
    dsimp only [δ]
    linarith
  have hlt_δ : (2 * K * X_max) / (m : ℝ) < δ := by
    rw [div_lt_iff₀ hmR_pos]
    have hmul : ((2 * K * X_max) / δ + 1) * δ < (m : ℝ) * δ :=
      mul_lt_mul_of_pos_right hm hδ_pos
    have hsimp : ((2 * K * X_max) / δ + 1) * δ = 2 * K * X_max + δ := by
      rw [add_mul, div_mul_cancel₀ _ hδ_pos.ne', one_mul]
    linarith
  linarith

private lemma free_lattice_quad_packing {n : ℕ} {q : (Fin n → ℤ) → ℝ} {B₀ R : ℝ}
    (hq0 : q 0 = 0) (hqnn : ∀ v, 0 ≤ q v)
    (hqpara : ∀ u w : Fin n → ℤ, q (u + w) + q (u - w) = 2 * q u + 2 * q w)
    (hB₀ : 0 < B₀) (hR : 0 ≤ R)
    (hqlow : ∀ v : Fin n → ℤ, v ≠ 0 → B₀ ≤ q v)
    (V : Finset (Fin n → ℤ)) (hV : ∀ v ∈ V, q v ≤ R) :
    (V.card : ℝ) ≤ (1 + 2 * Real.sqrt (R / B₀ + 1)) ^ n := by
  obtain ⟨M, hMsymm, hMq⟩ := jordan_von_neumann_int_quad hq0 hqpara
  have hM_real_nn : ∀ x : Fin n → ℝ, 0 ≤ ∑ i : Fin n, ∑ j : Fin n, M i j * x i * x j :=
    real_quadForm_nonneg_of_int_nonneg (fun v => hMq v ▸ hqnn v)
  let M_sup : ℕ := V.sup (fun v => ∑ i : Fin n, (v i).natAbs ^ 2)
  let η : ℝ := B₀ / ((M_sup : ℝ) + 1)
  have hη_pos : 0 < η := div_pos hB₀ (by positivity)
  let B_η : QuadSpace n → QuadSpace n → ℝ := fun x y =>
    (∑ i : Fin n, ∑ j : Fin n, M i j * x.vec i * y.vec j) +
      η * ∑ i : Fin n, x.vec i * y.vec i
  have hB_symm : ∀ x y, B_η x y = B_η y x := by
    intro x y
    dsimp only [B_η]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hMsymm j i]; ring
    · congr 1
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hB_nn : ∀ x, 0 ≤ B_η x x := fun x =>
    add_nonneg (hM_real_nn x.vec)
      (mul_nonneg hη_pos.le (Finset.sum_nonneg fun i _ => mul_self_nonneg (x.vec i)))
  have hB_def : ∀ x, B_η x x = 0 → x = 0 := by
    intro x hx0
    have h1 := hM_real_nn x.vec
    have h2 : 0 ≤ ∑ i : Fin n, x.vec i * x.vec i :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg (x.vec i)
    have h3 : 0 ≤ η * ∑ i : Fin n, x.vec i * x.vec i := mul_nonneg hη_pos.le h2
    dsimp only [B_η] at hx0
    have hsum0 : ∑ i : Fin n, x.vec i * x.vec i = 0 := by
      have : η * ∑ i : Fin n, x.vec i * x.vec i = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hη_pos.ne'
    cases x with
    | mk xv =>
      change QuadSpace.mk xv = QuadSpace.mk 0
      congr 1
      ext i
      have hi0 : xv i * xv i = 0 := by
        have hle := Finset.single_le_sum (fun j _ => mul_self_nonneg (xv j)) (Finset.mem_univ i)
        have hge := mul_self_nonneg (xv i)
        dsimp only at hsum0
        linarith
      exact mul_self_eq_zero.mp hi0
  let preCore : PreInnerProductSpace.Core ℝ (QuadSpace n) :=
    { inner := B_η
      conj_inner_symm := fun x y => by simpa using hB_symm y x
      re_inner_nonneg := fun x => by simpa using hB_nn x
      add_left := fun x y z => by
        change B_η ⟨x.vec + y.vec⟩ z = B_η x z + B_η y z
        dsimp only [B_η, Pi.add_apply]
        have h1 : (∑ i : Fin n, ∑ j : Fin n, M i j * (x.vec i + y.vec i) * z.vec j) =
            (∑ i : Fin n, ∑ j : Fin n, M i j * x.vec i * z.vec j) +
            (∑ i : Fin n, ∑ j : Fin n, M i j * y.vec i * z.vec j) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        have h2 : (∑ i : Fin n, (x.vec i + y.vec i) * z.vec i) =
            (∑ i : Fin n, x.vec i * z.vec i) + (∑ i : Fin n, y.vec i * z.vec i) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [h1, h2]
        ring
      smul_left := fun x y r => by
        have hstar : (starRingEnd ℝ) r = r := rfl
        rw [hstar]
        change B_η ⟨r • x.vec⟩ y = r * B_η x y
        dsimp only [B_η, Pi.smul_apply, smul_eq_mul]
        rw [mul_add]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        · rw [Finset.mul_sum, ← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring }
  let core : InnerProductSpace.Core ℝ (QuadSpace n) :=
    { toCore := preCore
      definite := hB_def }
  letI : NormedAddCommGroup (QuadSpace n) := core.toNormedAddCommGroup
  letI : InnerProductSpace ℝ (QuadSpace n) := InnerProductSpace.ofCore preCore
  let f : (Fin n → ℤ) → QuadSpace n := fun v => ⟨fun i => (v i : ℝ)⟩
  have hnorm_sq : ∀ x : QuadSpace n, ‖x‖ ^ 2 = B_η x x := fun x => by
    have h : ‖x‖ = Real.sqrt (B_η x x) := rfl
    rw [h, Real.sq_sqrt (hB_nn x)]
  have hdist_sq : ∀ u w : Fin n → ℤ, dist (f u) (f w) ^ 2 = B_η (f (u - w)) (f (u - w)) := by
    intro u w
    rw [dist_eq_norm]
    have hsub : f u - f w = f (u - w) := by
      change QuadSpace.mk ((f u).vec - (f w).vec) = f (u - w)
      congr 1
      ext i
      simp [f]
    rw [hsub, hnorm_sq]
  have hf0 : f 0 = (0 : QuadSpace n) := by
    change QuadSpace.mk (fun _ => ((0 : ℤ) : ℝ)) = QuadSpace.mk 0
    congr 1; ext i; simp
  have hb_ball : ∀ v ∈ V, dist (f v) 0 ≤ Real.sqrt (R + B₀) := by
    intro v hv
    rw [← hf0]
    have hsq : dist (f v) (f 0) ^ 2 ≤ R + B₀ := by
      rw [hdist_sq, sub_zero]
      dsimp only [B_η, f]
      rw [← hMq v]
      have hsup_nat : (∑ i : Fin n, (v i).natAbs ^ 2) ≤ M_sup :=
        Finset.le_sup (f := fun w : Fin n → ℤ => ∑ i : Fin n, (w i).natAbs ^ 2) hv
      have hsum_le : (∑ i : Fin n, (v i : ℝ) * (v i : ℝ)) ≤ (M_sup : ℝ) := by
        have hcast : (∑ i : Fin n, (v i : ℝ) * (v i : ℝ)) =
            ((∑ i : Fin n, (v i).natAbs ^ 2 : ℕ) : ℝ) := by
          push_cast
          refine Finset.sum_congr rfl fun i _ => ?_
          have hsqR : ((v i).natAbs : ℝ) ^ 2 = (v i : ℝ) ^ 2 := by
            rw [← Nat.cast_pow, ← Int.cast_natCast, Nat.cast_pow, Int.natAbs_sq, Int.cast_pow]
          rw [hsqR, sq]
        rw [hcast]
        exact_mod_cast hsup_nat
      have hη_le : η * ∑ i : Fin n, (v i : ℝ) * (v i : ℝ) ≤ B₀ := by
        dsimp only [η]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        have : (M_sup : ℝ) ≤ (M_sup : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
        nlinarith
      linarith [hV v hv]
    exact Real.le_sqrt_of_sq_le hsq
  have hpair : (V : Set (Fin n → ℤ)).Pairwise fun u w => Real.sqrt B₀ ≤ dist (f u) (f w) := by
    intro u _ w _ huw
    rw [Real.sqrt_le_iff]
    refine ⟨dist_nonneg, ?_⟩
    rw [hdist_sq]
    dsimp only [B_η, f]
    rw [← hMq (u - w)]
    have hlow_uw : B₀ ≤ q (u - w) := hqlow (u - w) (sub_ne_zero.mpr huw)
    have hrest : 0 ≤ η * ∑ i : Fin n, ((u - w) i : ℝ) * ((u - w) i : ℝ) :=
      mul_nonneg hη_pos.le (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
    linarith
  have hpack := TruthMines.Core.NumberTheory.Transcendence.Packing.card_le
    (E := QuadSpace n) (Real.sqrt_pos.mpr hB₀) (Real.sqrt_nonneg (R + B₀)) V f 0 hb_ball hpair
  rw [finrank_quadSpace] at hpack
  have hratio : 2 * Real.sqrt (R + B₀) / Real.sqrt B₀ = 2 * Real.sqrt (R / B₀ + 1) := by
    rw [mul_div_assoc, ← Real.sqrt_div (by positivity : 0 ≤ R + B₀)]
    congr 2
    field_simp
  rwa [hratio] at hpack

private theorem mordell_weil_canonicalHeight_card_bound
    {G : Type*} [AddCommGroup G] [AddGroup.FG G]
    {h : G → ℝ} {B₀ R : ℝ} {N_tors : ℕ}
    (h0 : h 0 = 0) (hnn : ∀ P : G, 0 ≤ h P)
    (hpara : ∀ P Q : G, h (P + Q) + h (P - Q) = 2 * h P + 2 * h Q)
    (hB₀ : 0 < B₀) (hR : 0 ≤ R)
    (hlow : ∀ P : G, ¬ IsOfFinAddOrder P → B₀ ≤ h P)
    (htors : ∀ t : Finset G, (∀ P ∈ t, IsOfFinAddOrder P) → t.card ≤ N_tors)
    (S : Finset G) (hS : ∀ P ∈ S, h P ≤ R) :
    (S.card : ℝ) ≤
      (N_tors : ℝ) * (1 + 2 * Real.sqrt (R / B₀ + 1)) ^ (Module.finrank ℤ G) := by
  obtain ⟨n, ι, hi, p, hp, e_exp, ⟨f_eqv⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
  letI : Fintype ι := hi
  let T := DirectSum ι (fun i => ZMod (p i ^ e_exp i))
  haveI : ∀ i : ι, NeZero (p i ^ e_exp i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  haveI : Finite T := Finite.of_equiv (∀ i, ZMod (p i ^ e_exp i)) DFinsupp.equivFunOnFintype.symm
  letI : Fintype T := Fintype.ofFinite T
  let e : G ≃+ (Fin n → ℤ) × T := f_eqv.trans
    ((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin n)).toAddEquiv.prodCongr (AddEquiv.refl T))
  let π₁ : ((Fin n → ℤ) × T) →ₗ[ℤ] (Fin n → ℤ) := LinearMap.fst ℤ (Fin n → ℤ) T
  have hπ₁_surj : Function.Surjective π₁ := fun v => ⟨(v, 0), rfl⟩
  have hker_tor : LinearMap.ker π₁ ≤ Submodule.torsion ℤ ((Fin n → ℤ) × T) := by
    intro x hx
    have hx1 : x.1 = 0 := hx
    have hord : 0 < addOrderOf x.2 := addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite x.2)
    refine ⟨⟨(addOrderOf x.2 : ℤ), mem_nonZeroDivisors_of_ne_zero (by positivity)⟩, ?_⟩
    apply Prod.ext
    · change (addOrderOf x.2 : ℤ) • x.1 = 0; rw [hx1, smul_zero]
    · change (addOrderOf x.2 : ℤ) • x.2 = 0; simp
  have hfin_G : Module.finrank ℤ G = n := by
    rw [e.toIntLinearEquiv.finrank_eq, ← finrank_quotient_eq_of_le_torsion hker_tor,
      (π₁.quotKerEquivOfSurjective hπ₁_surj).finrank_eq, Module.finrank_pi, Fintype.card_fin]
  have ht_tors : ∀ t : T, IsOfFinAddOrder (e.symm (0, t)) := by
    intro t
    obtain ⟨m, hm, hm0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (isOfFinAddOrder_of_finite t)
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨m, hm, by rw [← map_nsmul, Prod.smul_mk, smul_zero, hm0, Prod.mk_zero_zero, map_zero]⟩
  have hT_card : Fintype.card T ≤ N_tors := by
    let tSet : Finset G := (Finset.univ : Finset T).image (fun t => e.symm (0, t))
    have hinj : Function.Injective (fun t : T => e.symm (0, t)) := fun t₁ t₂ h =>
      (Prod.mk.inj (e.symm.injective h)).2
    have hcard_eq : tSet.card = Fintype.card T := by
      dsimp only [tSet]
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    rw [← hcard_eq]
    refine htors tSet fun P hP => ?_
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hP
    exact ht_tors t
  let q : (Fin n → ℤ) → ℝ := fun v => h (e.symm (v, 0))
  have hq0 : q 0 = 0 := by dsimp only [q]; rw [Prod.mk_zero_zero, map_zero, h0]
  have hqnn : ∀ v, 0 ≤ q v := fun v => hnn _
  have hqpara : ∀ u w, q (u + w) + q (u - w) = 2 * q u + 2 * q w := by
    intro u w
    dsimp only [q]
    have h1 : (u + w, (0 : T)) = (u, 0) + (w, 0) := by ext <;> simp
    have h2 : (u - w, (0 : T)) = (u, 0) - (w, 0) := by ext <;> simp
    rw [h1, h2, map_add, map_sub]
    exact hpara _ _
  have hqlow : ∀ v : Fin n → ℤ, v ≠ 0 → B₀ ≤ q v := by
    intro v hv
    refine hlow _ fun hfin => hv ?_
    obtain ⟨m, hm_pos, hm0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
    have hm_pair : m • (v, (0 : T)) = 0 := by
      apply e.symm.injective
      rw [map_nsmul, hm0, map_zero]
    have hmv : m • v = 0 := (Prod.mk.inj hm_pair).1
    ext i
    have hi : (m : ℤ) * v i = 0 := by simpa using congrFun hmv i
    exact (mul_eq_zero.mp hi).resolve_left (by positivity)
  let V : Finset (Fin n → ℤ) := S.image (fun P => (e P).1)
  have hV : ∀ v ∈ V, q v ≤ R := by
    intro v hv
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hv
    have hdecomp : P = e.symm ((e P).1, 0) + e.symm (0, (e P).2) := by
      rw [← map_add]
      have : ((e P).1, (0 : T)) + (0, (e P).2) = e P := by ext <;> simp
      rw [this, e.symm_apply_apply]
    have heq_h : h P = q (e P).1 := by
      conv_lhs => rw [hdecomp]
      exact quad_add_torsion h0 hpara _ (ht_tors (e P).2)
    rw [← heq_h]
    exact hS P hP
  have hS_le_VT : S.card ≤ N_tors * V.card := by
    let box : Finset ((Fin n → ℤ) × T) := V ×ˢ (Finset.univ : Finset T)
    have hinj : Set.InjOn (fun P : G => e P) S := fun P₁ _ P₂ _ h => e.injective h
    have hmaps : Set.MapsTo (fun P : G => e P) S box := fun P hP => by
      rw [Finset.mem_coe] at hP ⊢
      exact Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem (fun Q => (e Q).1) hP, Finset.mem_univ (e P).2⟩
    calc S.card ≤ box.card :=
          Finset.card_le_card_of_injOn _ hmaps hinj
      _ = V.card * Fintype.card T := by dsimp only [box]; rw [Finset.card_product, Finset.card_univ]
      _ = Fintype.card T * V.card := Nat.mul_comm _ _
      _ ≤ N_tors * V.card := Nat.mul_le_mul_right _ hT_card
  have hV_pack := free_lattice_quad_packing hq0 hqnn hqpara hB₀ hR hqlow V hV
  rw [hfin_G]
  calc (S.card : ℝ) ≤ ((N_tors * V.card : ℕ) : ℝ) := by exact_mod_cast hS_le_VT
    _ = (N_tors : ℝ) * (V.card : ℝ) := by push_cast; ring
    _ ≤ (N_tors : ℝ) * (1 + 2 * Real.sqrt (R / B₀ + 1)) ^ n :=
        mul_le_mul_of_nonneg_left hV_pack (Nat.cast_nonneg _)

/-! ## Section 2: 5×5 Cramer Height Bound & Curve-Uniform `O_ε(B^ε)` on Smooth Weierstrass Curves -/

/-- Multiplicative projective height `H([x : y : 1])` in `ℙ²(ℚ)` of a rational point on a
Weierstrass curve `W : WeierstrassCurve ℚ`, sending the point at infinity `0 = [0 : 1 : 0]` to `1`
and an affine rational point `(x, y)` to `Height.mulHeight ![x, y, 1]`. -/
def weierstrassProjectiveHeight {W : WeierstrassCurve ℚ} : W.toAffine.Point → ℝ
  | .zero => 1
  | .some x y _ => Height.mulHeight ![x, y, 1]

private lemma exists_prim_int_vec_of_mulHeight {m : ℕ} (v : Fin (m + 1) → ℚ) (hv : v ≠ 0) :
    ∃ (w : Fin (m + 1) → ℤ) (t : ℚ), 0 < t ∧ Finset.univ.gcd w = 1 ∧
      (fun i => (w i : ℚ)) = t • v ∧
      Height.mulHeight v = ((⨆ i, |w i| : ℤ) : ℝ) ∧
      ∀ i : Fin (m + 1), (|w i| : ℝ) ≤ Height.mulHeight v := by
  let D : ℕ := ∏ i : Fin (m + 1), (v i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ => (v i).pos
  have hD_dvd : ∀ i : Fin (m + 1), (v i).den ∣ D := fun i =>
    Finset.dvd_prod_of_mem (fun j => (v j).den) (Finset.mem_univ i)
  let u : Fin (m + 1) → ℤ := fun i => ((D / (v i).den : ℕ) : ℤ) * (v i).num
  have hu_eq : ∀ i : Fin (m + 1), (u i : ℚ) = (D : ℚ) * v i := by
    intro i
    obtain ⟨k, hk⟩ := hD_dvd i
    have hdiv : D / (v i).den = k := by
      rw [hk, Nat.mul_div_cancel_left k (v i).pos]
    dsimp only [u]
    rw [hdiv, hk]
    push_cast
    calc (k : ℚ) * ((v i).num : ℚ)
        = (k : ℚ) * (v i * ((v i).den : ℚ)) := by rw [Rat.mul_den_eq_num]
      _ = ((v i).den : ℚ) * (k : ℚ) * v i := by ring
  have hu_ne : u ≠ 0 := by
    intro hu0
    apply hv
    ext i
    have h0 : (u i : ℚ) = 0 := by simp [hu0]
    rw [hu_eq i] at h0
    exact (mul_eq_zero.mp h0).resolve_left (by positivity)
  let g_nat : ℕ := Finset.univ.gcd (fun i => (u i).natAbs)
  have hg_nat_ne : g_nat ≠ 0 := by
    intro hg0
    apply hu_ne
    ext i
    have hdvd : g_nat ∣ (u i).natAbs := Finset.gcd_dvd (Finset.mem_univ i)
    rw [hg0, zero_dvd_iff, Int.natAbs_eq_zero] at hdvd
    exact hdvd
  have hg_nat_pos : 0 < g_nat := Nat.pos_of_ne_zero hg_nat_ne
  let g : ℤ := (g_nat : ℤ)
  have hg_pos : 0 < g := Int.natCast_pos.mpr hg_nat_pos
  have hg_ne : g ≠ 0 := hg_pos.ne'
  have hg_dvd : ∀ i : Fin (m + 1), g ∣ u i := fun i =>
    Int.ofNat_dvd_left.mpr (Finset.gcd_dvd (Finset.mem_univ i))
  let w : Fin (m + 1) → ℤ := fun i => u i / g
  have huw : ∀ i : Fin (m + 1), u i = g * w i := fun i =>
    (Int.mul_ediv_cancel' (hg_dvd i)).symm
  have hw_gcd : Finset.univ.gcd w = 1 := by
    let h_nat : ℕ := (Finset.univ.gcd w).natAbs
    have hgh_dvd : g_nat * h_nat ∣ g_nat := by
      refine Finset.dvd_gcd fun i _ => ?_
      have hw_dvd : h_nat ∣ (w i).natAbs :=
        Int.natAbs_dvd_natAbs.mpr (Finset.gcd_dvd (Finset.mem_univ i))
      have hu_abs : (u i).natAbs = g_nat * (w i).natAbs := by
        rw [huw i, Int.natAbs_mul, Int.natAbs_natCast]
      rw [hu_abs]
      exact Nat.mul_dvd_mul_left g_nat hw_dvd
    have hh_le1 : h_nat ≤ 1 := by
      have hle := Nat.le_of_dvd hg_nat_pos hgh_dvd
      nlinarith
    have hh_ne0 : h_nat ≠ 0 := by
      intro hh0
      have hgcd0 : Finset.univ.gcd w = 0 := Int.natAbs_eq_zero.mp hh0
      apply hu_ne
      ext i
      have hdvd0 : Finset.univ.gcd w ∣ w i := Finset.gcd_dvd (Finset.mem_univ i)
      rw [hgcd0, zero_dvd_iff] at hdvd0
      rw [huw i, hdvd0, mul_zero]
      rfl
    have hh_eq1 : h_nat = 1 := by omega
    have hu_unit : IsUnit (Finset.univ.gcd w) := Int.isUnit_iff_natAbs_eq.mpr hh_eq1
    rw [← Finset.normalize_gcd, normalize_eq_one.mpr hu_unit]
  let t : ℚ := (D : ℚ) / (g : ℚ)
  have ht_pos : 0 < t := div_pos (by positivity) (by exact_mod_cast hg_pos)
  have hw_smul : (fun i => (w i : ℚ)) = t • v := by
    ext i
    dsimp only [t, Pi.smul_apply, smul_eq_mul]
    have h1 : (g : ℚ) * (w i : ℚ) = (D : ℚ) * v i := by
      rw [← hu_eq i, huw i]; push_cast; rfl
    have hgQ_ne : (g : ℚ) ≠ 0 := by exact_mod_cast hg_ne
    field_simp
    linarith
  have hH_eq : Height.mulHeight v = ((⨆ i, |w i| : ℤ) : ℝ) := by
    rw [← Height.mulHeight_smul_eq_mulHeight v ht_pos.ne', ← hw_smul]
    simpa [Function.comp_def] using Rat.mulHeight_eq_max_abs_of_gcd_eq_one hw_gcd
  refine ⟨w, t, ht_pos, hw_gcd, hw_smul, hH_eq, fun i => ?_⟩
  rw [hH_eq]
  have hleZ : |w i| ≤ ⨆ j, |w j| := Finite.le_ciSup_of_le i le_rfl
  exact_mod_cast hleZ

private lemma int_vec2_logHeight_le (U V : ℤ) (hV : V ≠ 0) :
    Height.logHeight ![(U : ℚ), (V : ℚ)] ≤ Real.log (max (max (|U| : ℝ) (|V| : ℝ)) 1) := by
  have hv_ne : (![(U : ℚ), (V : ℚ)] : Fin 2 → ℚ) ≠ 0 := by
    intro h0
    have := congrFun h0 1
    simp [hV] at this
  obtain ⟨w, t, ht_pos, hw_gcd, hw_smul, hH_eq, hw_le⟩ :=
    exists_prim_int_vec_of_mulHeight ![(U : ℚ), (V : ℚ)] hv_ne
  have hV_eq : (w 1 : ℚ) = t * (V : ℚ) := by
    simpa using congrFun hw_smul 1
  have hw1_ne : w 1 ≠ 0 := by
    intro hw1
    rw [hw1, Int.cast_zero] at hV_eq
    exact (mul_ne_zero ht_pos.ne' (Int.cast_ne_zero.mpr hV)) hV_eq.symm
  have ht_le1 : t ≤ 1 := by
    have hV_div : (V : ℚ) / (w 1 : ℚ) = t⁻¹ := by
      have hw1Q : (w 1 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hw1_ne
      field_simp [hw1Q, ht_pos.ne']
      linarith
    -- Actually, check gcd directly: u = ![U, V] has gcd g_0 >= 1, and w = ± u / g_0!
    -- Even simpler: since w 0 / w 1 = U / V and gcd(w 0, w 1) = 1, w 1 ∣ V!
    have hcross : w 0 * V = U * w 1 := by
      have h0 : (w 0 : ℚ) = t * (U : ℚ) := by simpa using congrFun hw_smul 0
      have hQ : (w 0 : ℚ) * (V : ℚ) = (U : ℚ) * (w 1 : ℚ) := by
        rw [h0, hV_eq]; ring
      exact_mod_cast hQ
    have hcop : IsCoprime (w 1) (w 0) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have hgcd : Finset.univ.gcd ![w 0, w 1] = 1 := by
        convert hw_gcd
        ext i; fin_cases i <;> rfl
      simp only [Finset.univ_fin2, Finset.gcd_insert, Finset.gcd_singleton,
        Matrix.cons_val_zero, Matrix.cons_val_one] at hgcd
      rw [(normalize_associated (w 1)).gcd_eq_right (w 0), ← Int.coe_gcd] at hgcd
      rw [Int.gcd_comm]
      exact_mod_cast hgcd
    have hdvd : w 1 ∣ V :=
      hcop.dvd_of_dvd_mul_left ⟨U, by linarith⟩
    have habs_nat : (w 1).natAbs ≤ V.natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hV) (Int.natAbs_dvd_natAbs.mpr hdvd)
    have habs_le : |w 1| ≤ |V| := by
      rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
      exact Int.ofNat_le.mpr habs_nat
    have hpos_t : |(w 1 : ℚ)| = t * |(V : ℚ)| := by
      have := congrArg abs hV_eq
      rwa [abs_mul, abs_of_pos ht_pos] at this
    have hVQ_pos : (0 : ℚ) < |(V : ℚ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hV)
    have hleQ : |(w 1 : ℚ)| ≤ |(V : ℚ)| := by
      rw [← Int.cast_abs, ← Int.cast_abs]
      exact_mod_cast habs_le
    nlinarith
  have hw_bound : ∀ i : Fin 2, ((|w i| : ℤ) : ℝ) ≤ max (max (|U| : ℝ) (|V| : ℝ)) 1 := by
    intro i
    have hi : (w i : ℚ) = t * (![(U : ℚ), (V : ℚ)] i) := congrFun hw_smul i
    have hiR : (w i : ℝ) = (t : ℝ) * ((![U, V] i : ℤ) : ℝ) := by
      fin_cases i <;> exact_mod_cast hi
    have htR_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
    have htR_le1 : (t : ℝ) ≤ 1 := by exact_mod_cast ht_le1
    rw [Int.cast_abs, hiR, abs_mul, abs_of_pos htR_pos]
    calc (t : ℝ) * |((![U, V] i : ℤ) : ℝ)|
        ≤ 1 * |((![U, V] i : ℤ) : ℝ)| :=
          mul_le_mul_of_nonneg_right htR_le1 (abs_nonneg _)
      _ = |((![U, V] i : ℤ) : ℝ)| := one_mul _
      _ ≤ max (|U| : ℝ) (|V| : ℝ) := by
          fin_cases i
          · simp
          · simp
      _ ≤ max (max (|U| : ℝ) (|V| : ℝ)) 1 := le_max_left _ _
  have hH_le : Height.mulHeight ![(U : ℚ), (V : ℚ)] ≤ max (max (|U| : ℝ) (|V| : ℝ)) 1 := by
    rw [hH_eq]
    obtain ⟨i₀, hi₀⟩ := exists_eq_ciSup_of_finite (f := fun i : Fin 2 => |w i|)
    rw [← hi₀]
    exact hw_bound i₀
  rw [Height.logHeight_eq_log_mulHeight]
  exact Real.log_le_log (Height.mulHeight_pos _) hH_le

private lemma ellipticConductorRadical_shortWeierstrass_le {A B : ℤ}
    (hΔ : negCubicDiscr A B ≠ 0) :
    letI : (shortWeierstrass A B).IsElliptic := shortWeierstrass_isElliptic hΔ
    ellipticConductorRadical (shortWeierstrass A B) ≤ 16 * (negCubicDiscr A B).natAbs := by
  let W := shortWeierstrass A B
  letI : W.IsElliptic := shortWeierstrass_isElliptic hΔ
  let Δ_Z : ℤ := -16 * negCubicDiscr A B
  have hΔ_Z : Δ_Z ≠ 0 := mul_ne_zero (by decide) hΔ
  have hW_Δ : W.Δ = (Δ_Z : ℚ) := by
    dsimp only [W, Δ_Z]
    rw [shortWeierstrass_Δ]
  have hq : (Δ_Z : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hΔ_Z
  let S_Δ := sUnitSupport (Δ_Z : ℚ) hq
  have hsub : ellipticBadPlacesRat W ⊆ S_Δ := by
    intro v hv
    have hbad := (mem_ellipticBadPlacesRat_iff W v).mp hv
    by_contra hv_not
    have hv1 : v (Δ_Z : ℚ) = 1 := by_contra fun hne =>
      hv_not ((mem_sUnitSupport_iff hq v).mpr hne)
    let R_v := ratPlaceDVR v
    have hint_lift : ∀ z : ℤ, ∃ r : R_v, algebraMap R_v ℚ r = (z : ℚ) := fun z =>
      ⟨(z : R_v), by simp⟩
    have hIntW : W.IsIntegral R_v := by
      apply WeierstrassCurve.isIntegral_of_exists_lift R_v
      · simp [W, shortWeierstrass]
      · simp [W, shortWeierstrass]
      · simp [W, shortWeierstrass]
      · simpa [W, shortWeierstrass] using hint_lift A
      · simpa [W, shortWeierstrass] using hint_lift B
    let C_min : WeierstrassCurve.VariableChange ℚ := (W.exists_isMinimal R_v).choose
    have hW_min_eq : W.minimal R_v = C_min • W := rfl
    have hMin : (W.minimal R_v).IsMinimal R_v := inferInstance
    have hrel : W = C_min⁻¹ • (W.minimal R_v) := by rw [hW_min_eq, inv_smul_smul]
    have hInt' : (C_min⁻¹ • (W.minimal R_v)).IsIntegral R_v := hrel ▸ hIntW
    have hmax := @hMin.val_Δ_maximal.2 C_min⁻¹ hInt'
    have hnot_lt :
        ¬ (WeierstrassCurve.valuation_Δ_aux R_v
              ((1 : WeierstrassCurve.VariableChange ℚ) • W.minimal R_v) <
            WeierstrassCurve.valuation_Δ_aux R_v (C_min⁻¹ • W.minimal R_v)) :=
      fun hlt => not_le_of_gt hlt (hmax hlt.le)
    rw [one_smul, ← hrel] at hnot_lt
    have hge_aux :
        (WeierstrassCurve.valuation_Δ_aux R_v W).1 ≤
          (WeierstrassCurve.valuation_Δ_aux R_v (W.minimal R_v)).1 :=
      Subtype.coe_le_coe.mpr (le_of_not_gt hnot_lt)
    rw [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral (hW := hIntW),
      WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral] at hge_aux
    have hle_one_min :
        (IsDiscreteValuationRing.maximalIdeal R_v).valuation ℚ (W.minimal R_v).Δ ≤ 1 := by
      have := (WeierstrassCurve.valuation_Δ_aux R_v (W.minimal R_v)).2
      rwa [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral] at this
    let p_max := IsDiscreteValuationRing.maximalIdeal R_v
    have hr₁_mem : (v.maximalIdeal.valuation ℚ) W.Δ ≤ 1 :=
      (heightOne_valuation_le_one_iff_finitePlace_le_one v W.Δ).mpr (by rw [hW_Δ, hv1])
    have hr₂_mem : (v.maximalIdeal.valuation ℚ) (W.Δ)⁻¹ ≤ 1 :=
      (heightOne_valuation_le_one_iff_finitePlace_le_one v (W.Δ)⁻¹).mpr
        (by rw [map_inv₀, hW_Δ, hv1, inv_one])
    let r₁ : R_v := ⟨W.Δ, hr₁_mem⟩
    let r₂ : R_v := ⟨(W.Δ)⁻¹, hr₂_mem⟩
    have hval_r₁ : p_max.valuation ℚ W.Δ ≤ 1 := by
      change p_max.valuation ℚ (algebraMap R_v ℚ r₁) ≤ 1
      rw [p_max.valuation_of_algebraMap]
      exact p_max.intValuation_le_one r₁
    have hval_r₂ : p_max.valuation ℚ (W.Δ)⁻¹ ≤ 1 := by
      change p_max.valuation ℚ (algebraMap R_v ℚ r₂) ≤ 1
      rw [p_max.valuation_of_algebraMap]
      exact p_max.intValuation_le_one r₂
    have hprod_one : p_max.valuation ℚ W.Δ * p_max.valuation ℚ (W.Δ)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ (hW_Δ ▸ hq), map_one]
    have hge_one_W : 1 ≤ p_max.valuation ℚ W.Δ := by
      calc (1 : WithZero (Multiplicative ℤ))
          = p_max.valuation ℚ W.Δ * p_max.valuation ℚ (W.Δ)⁻¹ := hprod_one.symm
        _ ≤ p_max.valuation ℚ W.Δ * 1 := mul_le_mul_right hval_r₂ _
        _ = p_max.valuation ℚ W.Δ := mul_one _
    have hval_min_eq : p_max.valuation ℚ (W.minimal R_v).Δ = 1 :=
      le_antisymm hle_one_min (hge_one_W.trans hge_aux)
    exact hbad ((WeierstrassCurve.hasGoodReduction_iff R_v (W.minimal R_v)).mpr ⟨hMin, hval_min_eq⟩)
  have hprod_Δ : ∏ u ∈ S_Δ,
      (Ideal.absNorm u.maximalIdeal.asIdeal) ^ (ordPlace u (Δ_Z : ℚ)).toNat = Δ_Z.natAbs := by
    have hpf := NumberField.prod_abs_eq_one hq
    have hsupp : (fun u : FinitePlace ℚ => u (Δ_Z : ℚ)).mulSupport ⊆ (S_Δ : Set (FinitePlace ℚ)) :=
      fun u hu => (mem_sUnitSupport_iff hq u).mpr hu
    rw [finprod_eq_prod_of_mulSupport_subset _ hsupp] at hpf
    have hinf : ∏ w : InfinitePlace ℚ, w (Δ_Z : ℚ) ^ w.mult = (Δ_Z.natAbs : ℝ) := by
      have hval : ∀ w : InfinitePlace ℚ, w (Δ_Z : ℚ) = (Δ_Z.natAbs : ℝ) := fun w => by
        obtain ⟨φ, hφ⟩ := w.2
        have h1 : ‖φ (Δ_Z : ℚ)‖ = w (Δ_Z : ℚ) := DFunLike.congr_fun hφ (Δ_Z : ℚ)
        rw [← h1, eq_ratCast φ, Rat.cast_intCast, Complex.norm_intCast, ← Int.cast_abs,
          Int.abs_eq_natAbs Δ_Z, Int.cast_natCast]
      calc ∏ w : InfinitePlace ℚ, w (Δ_Z : ℚ) ^ w.mult
          = ∏ w : InfinitePlace ℚ, (Δ_Z.natAbs : ℝ) ^ w.mult :=
              Finset.prod_congr rfl fun w _ => by rw [hval w]
        _ = (Δ_Z.natAbs : ℝ) ^ (∑ w : InfinitePlace ℚ, w.mult) :=
              Finset.prod_pow_eq_pow_sum Finset.univ _ (Δ_Z.natAbs : ℝ)
        _ = (Δ_Z.natAbs : ℝ) := by rw [InfinitePlace.sum_mult_eq, Module.finrank_self, pow_one]
    rw [hinf] at hpf
    let P_nat : ℕ := ∏ u ∈ S_Δ,
      (Ideal.absNorm u.maximalIdeal.asIdeal) ^ (ordPlace u (Δ_Z : ℚ)).toNat
    have hfin : ∏ u ∈ S_Δ, u (Δ_Z : ℚ) = (P_nat : ℝ)⁻¹ := by
      dsimp only [P_nat]
      rw [Nat.cast_prod, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun u _ => ?_
      rw [finitePlace_eq_absNorm_zpow_neg_ordPlace u hq]
      have hnn : 0 ≤ ordPlace u (Δ_Z : ℚ) := ordPlace_intCast_nonneg u hΔ_Z
      have htoNat : ordPlace u (Δ_Z : ℚ) = ((ordPlace u (Δ_Z : ℚ)).toNat : ℤ) :=
        (Int.toNat_of_nonneg hnn).symm
      conv_lhs => rw [htoNat]
      rw [zpow_neg, zpow_natCast, Nat.cast_pow]
    rw [hfin] at hpf
    have hP_pos : 0 < P_nat :=
      Finset.prod_pos fun u _ =>
        pow_pos (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm u.maximalIdeal)) _
    have hP_posR : (0 : ℝ) < (P_nat : ℝ) := by exact_mod_cast hP_pos
    have hreal : (Δ_Z.natAbs : ℝ) = (P_nat : ℝ) := (mul_inv_eq_one₀ hP_posR.ne').mp hpf
    exact_mod_cast hreal.symm
  have hord_pos : ∀ u ∈ S_Δ, 1 ≤ (ordPlace u (Δ_Z : ℚ)).toNat := by
    intro u hu
    have hnn : 0 ≤ ordPlace u (Δ_Z : ℚ) := ordPlace_intCast_nonneg u hΔ_Z
    have hne : ordPlace u (Δ_Z : ℚ) ≠ 0 := by
      intro h0
      have hu1 : u (Δ_Z : ℚ) = 1 := by
        rw [finitePlace_eq_absNorm_zpow_neg_ordPlace u hq, h0, neg_zero, zpow_zero]
      exact ((mem_sUnitSupport_iff hq u).mp hu) hu1
    omega
  have hΔ_natAbs : Δ_Z.natAbs = 16 * (negCubicDiscr A B).natAbs := by
    dsimp only [Δ_Z]
    rw [Int.natAbs_mul]
    rfl
  rw [← hΔ_natAbs, ← hprod_Δ]
  unfold ellipticConductorRadical
  calc ∏ v ∈ ellipticBadPlacesRat W, Ideal.absNorm v.maximalIdeal.asIdeal
      ≤ ∏ u ∈ S_Δ, Ideal.absNorm u.maximalIdeal.asIdeal :=
        Finset.prod_le_prod_of_subset_of_one_le hsub fun u _ _ =>
          (NumberField.HeightOneSpectrum.one_lt_absNorm u.maximalIdeal).le
    _ ≤ ∏ u ∈ S_Δ, (Ideal.absNorm u.maximalIdeal.asIdeal) ^ (ordPlace u (Δ_Z : ℚ)).toNat :=
        Finset.prod_le_prod fun u hu =>
          Nat.le_self_pow (by have := hord_pos u hu; omega) _

private def weierstrassMonomialVec (q : ℚ × ℚ) : Fin 5 → ℚ :=
  ![-q.1 * q.2, q.1 ^ 2, -q.2, q.1, 1]

private lemma quadratic_y_fiber_card_le_two (W : WeierstrassCurve ℚ) (x : ℚ)
    (A_pts : Finset (ℚ × ℚ)) (hEq : ∀ q ∈ A_pts, W.toAffine.Equation q.1 q.2) :
    (A_pts.filter (fun q => q.1 = x)).card ≤ 2 := by
  let P_y : ℚ[X] :=
    X ^ 2 + C (W.a₁ * x + W.a₃) * X - C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
  have hdeg_le : P_y.natDegree ≤ 2 := by
    dsimp only [P_y]
    compute_degree!
  have hcoeff2 : P_y.coeff 2 = 1 := by
    dsimp only [P_y]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hPy_ne : P_y ≠ 0 := fun h0 => by
    have := congrArg (fun f : ℚ[X] => f.coeff 2) h0
    simp [hcoeff2] at this
  let fib : Finset (ℚ × ℚ) := A_pts.filter (fun q => q.1 = x)
  let rts : Finset ℚ := P_y.roots.toFinset
  have hmaps : Set.MapsTo (fun q : ℚ × ℚ => q.2) fib rts := by
    intro q hq
    rw [Finset.mem_coe] at hq ⊢
    dsimp only [fib, rts] at hq ⊢
    rw [Finset.mem_filter] at hq
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPy_ne, Polynomial.IsRoot.def]
    have he := (WeierstrassCurve.Affine.equation_iff q.1 q.2).mp (hEq q hq.1)
    rw [hq.2] at he
    dsimp only [P_y]
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    linarith
  have hinj : Set.InjOn (fun q : ℚ × ℚ => q.2) fib := by
    intro q₁ hq₁ q₂ hq₂ hy
    rw [Finset.mem_coe] at hq₁ hq₂
    dsimp only [fib] at hq₁ hq₂
    rw [Finset.mem_filter] at hq₁ hq₂
    exact Prod.ext (hq₁.2.trans hq₂.2.symm) hy
  calc fib.card
      ≤ rts.card := Finset.card_le_card_of_injOn (fun q : ℚ × ℚ => q.2) hmaps hinj
    _ ≤ P_y.roots.card := Multiset.toFinset_card_le _
    _ ≤ P_y.natDegree := Polynomial.card_roots' P_y
    _ ≤ 2 := hdeg_le

private lemma affine_pts_card_le_seven_of_orth (W : WeierstrassCurve ℚ)
    (A_pts : Finset (ℚ × ℚ)) (hEq : ∀ q ∈ A_pts, W.toAffine.Equation q.1 q.2)
    (c : Fin 5 → ℚ) (hc : c ≠ 0)
    (horth : ∀ q ∈ A_pts, ∑ j : Fin 5, weierstrassMonomialVec q j * c j = 0) :
    A_pts.card ≤ 7 := by
  let L : ℚ[X] := C (c 0) * X + C (c 2)
  let Q_poly : ℚ[X] := C (c 1) * X ^ 2 + C (c 3) * X + C (c 4)
  have hLQ : ∀ q ∈ A_pts, L.eval q.1 * q.2 = Q_poly.eval q.1 := by
    intro q hq
    have hsum := horth q hq
    have hexpand : (∑ j : Fin 5, weierstrassMonomialVec q j * c j) =
        (-q.1 * q.2) * c 0 + (q.1 ^ 2) * c 1 + (-q.2) * c 2 + q.1 * c 3 + 1 * c 4 := by
      rw [Fin.sum_univ_five]
      rfl
    rw [hexpand] at hsum
    dsimp only [L, Q_poly]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    linarith
  by_cases hL0 : c 0 = 0 ∧ c 2 = 0
  · have hQ_ne : Q_poly ≠ 0 := by
      intro hQ0
      apply hc
      ext j
      have h0 := congrArg (fun f : ℚ[X] => f.coeff 0) hQ0
      have h1 := congrArg (fun f : ℚ[X] => f.coeff 1) hQ0
      have h2 := congrArg (fun f : ℚ[X] => f.coeff 2) hQ0
      dsimp only [Q_poly] at h0 h1 h2
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at h0 h1 h2
      fin_cases j
      · exact hL0.1
      · simpa using h2
      · exact hL0.2
      · simpa using h1
      · simpa using h0
    have hQ_deg : Q_poly.natDegree ≤ 2 := by
      dsimp only [Q_poly]; compute_degree!
    have hx_mem : ∀ q ∈ A_pts, q.1 ∈ Q_poly.roots.toFinset := by
      intro q hq
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def]
      have h := hLQ q hq
      have hLeval : L.eval q.1 = 0 := by simp [L, hL0.1, hL0.2]
      rw [hLeval, zero_mul] at h
      exact h.symm
    have hcov : A_pts ⊆ Q_poly.roots.toFinset.biUnion (fun x => A_pts.filter (fun q => q.1 = x)) := by
      intro q hq
      exact Finset.mem_biUnion.mpr ⟨q.1, hx_mem q hq, Finset.mem_filter.mpr ⟨hq, rfl⟩⟩
    calc A_pts.card
        ≤ (Q_poly.roots.toFinset.biUnion (fun x => A_pts.filter (fun q => q.1 = x))).card :=
            Finset.card_le_card hcov
      _ ≤ ∑ x ∈ Q_poly.roots.toFinset, (A_pts.filter (fun q => q.1 = x)).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ Q_poly.roots.toFinset, 2 :=
            Finset.sum_le_sum fun x _ => quadratic_y_fiber_card_le_two W x A_pts hEq
      _ = Q_poly.roots.toFinset.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 * 2 := Nat.mul_le_mul_right 2
            ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' Q_poly).trans hQ_deg))
      _ ≤ 7 := by omega
  · let F : ℚ[X] :=
      Q_poly ^ 2 + (C W.a₁ * X + C W.a₃) * L * Q_poly -
        L ^ 2 * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)
    have hFeval : ∀ q ∈ A_pts, F.eval q.1 = 0 := by
      intro q hq
      have he := (WeierstrassCurve.Affine.equation_iff q.1 q.2).mp (hEq q hq)
      have hly := hLQ q hq
      dsimp only [F]
      simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      calc (Q_poly.eval q.1) ^ 2 + (W.a₁ * q.1 + W.a₃) * L.eval q.1 * Q_poly.eval q.1 -
              L.eval q.1 ^ 2 * (q.1 ^ 3 + W.a₂ * q.1 ^ 2 + W.a₄ * q.1 + W.a₆)
          = (L.eval q.1 * q.2) ^ 2 + (W.a₁ * q.1 + W.a₃) * L.eval q.1 * (L.eval q.1 * q.2) -
              L.eval q.1 ^ 2 * (q.1 ^ 3 + W.a₂ * q.1 ^ 2 + W.a₄ * q.1 + W.a₆) := by rw [← hly]
        _ = L.eval q.1 ^ 2 *
              ((q.2 ^ 2 + W.a₁ * q.1 * q.2 + W.a₃ * q.2) -
                (q.1 ^ 3 + W.a₂ * q.1 ^ 2 + W.a₄ * q.1 + W.a₆)) := by ring
        _ = 0 := by rw [he, sub_self, mul_zero]
    have hF_deg : F.natDegree ≤ 5 := by
      dsimp only [F, L, Q_poly]
      compute_degree!
    have hF_ne : F ≠ 0 := by
      by_cases hc0 : c 0 = 0
      · have hc2 : c 2 ≠ 0 := fun hc2 => hL0 ⟨hc0, hc2⟩
        by_cases hc1 : c 1 = 0
        · intro hF0
          have h3 := congrArg (fun f : ℚ[X] => f.coeff 3) hF0
          have hcoeff3 : F.coeff 3 = -(c 2 ^ 2) := by
            dsimp only [F, L, Q_poly]
            rw [hc0, hc1]
            have hpoly : (C 0 * X ^ 2 + C (c 3) * X + C (c 4)) ^ 2 +
                (C W.a₁ * X + C W.a₃) * (C 0 * X + C (c 2)) *
                  (C 0 * X ^ 2 + C (c 3) * X + C (c 4)) -
                (C 0 * X + C (c 2)) ^ 2 *
                  (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) =
                C (-(c 2 ^ 2)) * X ^ 3 +
                C (c 3 ^ 2 + W.a₁ * c 2 * c 3 - c 2 ^ 2 * W.a₂) * X ^ 2 +
                C (2 * c 3 * c 4 + W.a₁ * c 2 * c 4 + W.a₃ * c 2 * c 3 - c 2 ^ 2 * W.a₄) * X +
                C (c 4 ^ 2 + W.a₃ * c 2 * c 4 - c 2 ^ 2 * W.a₆) := by
              simp only [C_0, map_ofNat, C_add, C_sub, C_mul, C_neg, C_pow]
              ring
            rw [hpoly]
            simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
              Polynomial.coeff_X, Polynomial.coeff_C]
            norm_num
          rw [hcoeff3] at h3
          simp [hc2] at h3
        · intro hF0
          have h4 := congrArg (fun f : ℚ[X] => f.coeff 4) hF0
          have hcoeff4 : F.coeff 4 = c 1 ^ 2 := by
            dsimp only [F, L, Q_poly]
            rw [hc0]
            have hpoly : (C (c 1) * X ^ 2 + C (c 3) * X + C (c 4)) ^ 2 +
                (C W.a₁ * X + C W.a₃) * (C 0 * X + C (c 2)) *
                  (C (c 1) * X ^ 2 + C (c 3) * X + C (c 4)) -
                (C 0 * X + C (c 2)) ^ 2 *
                  (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) =
                C (c 1 ^ 2) * X ^ 4 +
                C (2 * c 1 * c 3 + W.a₁ * c 2 * c 1 - c 2 ^ 2) * X ^ 3 +
                C (2 * c 1 * c 4 + c 3 ^ 2 + W.a₁ * c 2 * c 3 + W.a₃ * c 2 * c 1 -
                    c 2 ^ 2 * W.a₂) * X ^ 2 +
                C (2 * c 3 * c 4 + W.a₁ * c 2 * c 4 + W.a₃ * c 2 * c 3 - c 2 ^ 2 * W.a₄) * X +
                C (c 4 ^ 2 + W.a₃ * c 2 * c 4 - c 2 ^ 2 * W.a₆) := by
              simp only [C_0, map_ofNat, C_add, C_sub, C_mul, C_pow]
              ring
            rw [hpoly]
            simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
              Polynomial.coeff_X, Polynomial.coeff_C]
            norm_num
          rw [hcoeff4] at h4
          simp [hc1] at h4
      · intro hF0
        have h5 := congrArg (fun f : ℚ[X] => f.coeff 5) hF0
        have hcoeff5 : F.coeff 5 = -(c 0 ^ 2) := by
          dsimp only [F, L, Q_poly]
          have hpoly : (C (c 1) * X ^ 2 + C (c 3) * X + C (c 4)) ^ 2 +
              (C W.a₁ * X + C W.a₃) * (C (c 0) * X + C (c 2)) *
                (C (c 1) * X ^ 2 + C (c 3) * X + C (c 4)) -
              (C (c 0) * X + C (c 2)) ^ 2 *
                (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) =
              C (-(c 0 ^ 2)) * X ^ 5 +
              C (c 1 ^ 2 + W.a₁ * c 0 * c 1 - 2 * c 0 * c 2 - c 0 ^ 2 * W.a₂) * X ^ 4 +
              C (2 * c 1 * c 3 + W.a₁ * c 0 * c 3 + W.a₁ * c 2 * c 1 + W.a₃ * c 0 * c 1 -
                  c 2 ^ 2 - 2 * c 0 * c 2 * W.a₂ - c 0 ^ 2 * W.a₄) * X ^ 3 +
              C (2 * c 1 * c 4 + c 3 ^ 2 + W.a₁ * c 0 * c 4 + W.a₁ * c 2 * c 3 +
                  W.a₃ * c 0 * c 3 + W.a₃ * c 2 * c 1 - c 2 ^ 2 * W.a₂ -
                  2 * c 0 * c 2 * W.a₄ - c 0 ^ 2 * W.a₆) * X ^ 2 +
              C (2 * c 3 * c 4 + W.a₁ * c 2 * c 4 + W.a₃ * c 0 * c 4 + W.a₃ * c 2 * c 3 -
                  c 2 ^ 2 * W.a₄ - 2 * c 0 * c 2 * W.a₆) * X +
              C (c 4 ^ 2 + W.a₃ * c 2 * c 4 - c 2 ^ 2 * W.a₆) := by
            simp only [map_ofNat, C_add, C_sub, C_mul, C_neg, C_pow]
            ring
          rw [hpoly]
          simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            Polynomial.coeff_X, Polynomial.coeff_C]
          norm_num
        rw [hcoeff5] at h5
        simp [hc0] at h5
    let A₁ := A_pts.filter (fun q => L.eval q.1 = 0)
    let A₂ := A_pts.filter (fun q => ¬ (L.eval q.1 = 0))
    have hsplit : A_pts.card = A₁.card + A₂.card :=
      (Finset.card_filter_add_card_filter_not (s := A_pts) (p := fun q => L.eval q.1 = 0)).symm
    have hA₂_le : A₂.card ≤ 5 := by
      let rtsF : Finset ℚ := F.roots.toFinset
      have hmaps : Set.MapsTo (fun q : ℚ × ℚ => q.1) A₂ rtsF := by
        intro q hq
        rw [Finset.mem_coe] at hq ⊢
        dsimp only [A₂, rtsF] at hq ⊢
        rw [Finset.mem_filter] at hq
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hF_ne, Polynomial.IsRoot.def]
        exact hFeval q hq.1
      have hinj : Set.InjOn (fun q : ℚ × ℚ => q.1) A₂ := by
        intro q₁ hq₁ q₂ hq₂ hx
        rw [Finset.mem_coe] at hq₁ hq₂
        dsimp only [A₂] at hq₁ hq₂
        rw [Finset.mem_filter] at hq₁ hq₂
        dsimp only at hx
        have hy₁ := hLQ q₁ hq₁.1
        have hy₂ := hLQ q₂ hq₂.1
        rw [hx] at hy₁
        have hy : q₁.2 = q₂.2 := mul_left_cancel₀ hq₂.2 (hy₁.trans hy₂.symm)
        exact Prod.ext hx hy
      calc A₂.card ≤ rtsF.card := Finset.card_le_card_of_injOn (fun q : ℚ × ℚ => q.1) hmaps hinj
        _ ≤ F.roots.card := Multiset.toFinset_card_le _
        _ ≤ F.natDegree := Polynomial.card_roots' F
        _ ≤ 5 := hF_deg
    have hA₁_le : A₁.card ≤ 2 := by
      by_cases hc0 : c 0 = 0
      · have hc2 : c 2 ≠ 0 := fun hc2 => hL0 ⟨hc0, hc2⟩
        have hemp : A₁ = ∅ := by
          ext q
          simp only [A₁, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro _
          dsimp only [L]
          simp [hc0, hc2]
        rw [hemp, Finset.card_empty]
        omega
      · let x₀ : ℚ := -c 2 / c 0
        have hsub₁ : A₁ ⊆ A_pts.filter (fun q => q.1 = x₀) := by
          intro q hq
          rw [Finset.mem_filter] at hq ⊢
          refine ⟨hq.1, ?_⟩
          have hL : c 0 * q.1 + c 2 = 0 := by
            simpa [L] using hq.2
          dsimp only [x₀]
          field_simp [hc0]
          linarith
        exact (Finset.card_le_card hsub₁).trans (quadratic_y_fiber_card_le_two W x₀ A_pts hEq)
    omega

private lemma weierstrass_card_le_eight_or_exists_five_indep (W : WeierstrassCurve ℚ)
    (s : Finset W.toAffine.Point) :
    s.card ≤ 8 ∨
      ∃ (p : Fin 5 → ℚ × ℚ) (hp : ∀ k : Fin 5, W.toAffine.Nonsingular (p k).1 (p k).2),
        (∀ k : Fin 5, Affine.Point.some (p k).1 (p k).2 (hp k) ∈ s) ∧
        (Matrix.of fun k : Fin 5 => weierstrassMonomialVec (p k)).det ≠ 0 := by
  let s_aff : Finset W.toAffine.Point := s.erase .zero
  have hs_le : s.card ≤ s_aff.card + 1 := by
    have hsub : s ⊆ insert .zero s_aff := fun P hP => by
      by_cases h0 : P = .zero
      · simp [h0]
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h0, hP⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  let ptToPair : W.toAffine.Point → ℚ × ℚ
    | .zero => (0, 0)
    | .some x y _ => (x, y)
  have hinj_pair : Set.InjOn ptToPair s_aff := by
    intro P₁ hP₁ P₂ hP₂ heq
    rw [Finset.mem_coe, Finset.mem_erase] at hP₁ hP₂
    rcases P₁ with _ | ⟨x₁, y₁, h₁⟩
    · exact absurd rfl hP₁.1
    rcases P₂ with _ | ⟨x₂, y₂, h₂⟩
    · exact absurd rfl hP₂.1
    dsimp only [ptToPair] at heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    rfl
  let A_pts : Finset (ℚ × ℚ) := s_aff.image ptToPair
  have hcard_aff : s_aff.card = A_pts.card :=
    (Finset.card_image_of_injOn hinj_pair).symm
  have hA_mem : ∀ q ∈ A_pts, ∃ h : W.toAffine.Nonsingular q.1 q.2,
      Affine.Point.some q.1 q.2 h ∈ s := by
    intro q hq
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hne, hPs⟩ := Finset.mem_erase.mp hP
    rcases P with _ | ⟨x, y, h⟩
    · exact absurd rfl hne
    exact ⟨h, hPs⟩
  have hA_eq : ∀ q ∈ A_pts, W.toAffine.Equation q.1 q.2 := fun q hq =>
    (hA_mem q hq).choose.1
  have hstep : ∀ m : ℕ, m ≤ 5 →
      A_pts.card ≤ 7 ∨
        ∃ q : Fin m → ℚ × ℚ, (∀ i : Fin m, q i ∈ A_pts) ∧
          LinearIndependent ℚ (fun i : Fin m => weierstrassMonomialVec (q i)) := by
    intro m hm
    induction m with
    | zero =>
      exact Or.inr ⟨Fin.elim0, fun i => i.elim0, linearIndependent_empty_type⟩
    | succ m ih =>
      rcases ih (by omega) with h7 | ⟨q, hq_mem, hq_li⟩
      · exact Or.inl h7
      let W_m : Submodule ℚ (Fin 5 → ℚ) :=
        Submodule.span ℚ (Set.range (fun i : Fin m => weierstrassMonomialVec (q i)))
      by_cases hsub : weierstrassMonomialVec '' (A_pts : Set (ℚ × ℚ)) ⊆ (W_m : Set (Fin 5 → ℚ))
      · left
        let evalMap : (Fin 5 → ℚ) →ₗ[ℚ] (Fin m → ℚ) :=
          { toFun := fun c i => ∑ j : Fin 5, weierstrassMonomialVec (q i) j * c j
            map_add' := fun c₁ c₂ => by
              ext i
              simp [mul_add, Finset.sum_add_distrib]
            map_smul' := fun r c => by
              ext i
              simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring }
        have hnot_inj : ¬ Function.Injective evalMap := by
          intro hinj
          have hle := LinearMap.finrank_le_finrank_of_injective hinj
          rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, Fintype.card_fin] at hle
          omega
        have hker_ne : LinearMap.ker evalMap ≠ ⊥ := fun hbot =>
          hnot_inj (LinearMap.ker_eq_bot.mp hbot)
        obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
        let φ_c : (Fin 5 → ℚ) →ₗ[ℚ] ℚ :=
          { toFun := fun v => ∑ j : Fin 5, v j * c j
            map_add' := fun v₁ v₂ => by simp [add_mul, Finset.sum_add_distrib]
            map_smul' := fun r v => by
              simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring }
        have hWm_le_ker : W_m ≤ LinearMap.ker φ_c := by
          dsimp only [W_m]
          rw [Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          have h0 : evalMap c = 0 := hc_mem
          exact congrFun h0 i
        have horth : ∀ q₀ ∈ A_pts, ∑ j : Fin 5, weierstrassMonomialVec q₀ j * c j = 0 :=
          fun q₀ hq₀ => hWm_le_ker (hsub ⟨q₀, hq₀, rfl⟩)
        exact affine_pts_card_le_seven_of_orth W A_pts hA_eq c hc_ne horth
      · right
        obtain ⟨_, ⟨q_new, hq_new_mem, rfl⟩, hq_new_not⟩ := Set.not_subset.mp hsub
        let q' : Fin (m + 1) → ℚ × ℚ := @Fin.cons m (fun _ => ℚ × ℚ) q_new q
        refine ⟨q', fun i => Fin.cases hq_new_mem hq_mem i, ?_⟩
        have hcons_eq : (fun i : Fin (m + 1) => weierstrassMonomialVec (q' i)) =
            @Fin.cons m (fun _ => Fin 5 → ℚ) (weierstrassMonomialVec q_new)
              (fun i : Fin m => weierstrassMonomialVec (q i)) := by
          ext i x
          refine Fin.cases rfl (fun _ => rfl) i
        rw [hcons_eq]
        exact linearIndependent_finCons.mpr ⟨hq_li, hq_new_not⟩
  rcases hstep 5 le_rfl with h7 | ⟨p, hp_mem, hp_li⟩
  · left; omega
  · right
    refine ⟨p, fun k => (hA_mem (p k) (hp_mem k)).choose,
      fun k => (hA_mem (p k) (hp_mem k)).choose_spec, ?_⟩
    intro hdet0
    let M : Matrix (Fin 5) (Fin 5) ℚ := Matrix.of fun k : Fin 5 => weierstrassMonomialVec (p k)
    have hdetT : M.transpose.det = 0 := by
      rw [Matrix.det_transpose]
      exact hdet0
    obtain ⟨a, ha_ne, ha0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
    have hcomb : ∑ k : Fin 5, a k • weierstrassMonomialVec (p k) = 0 := by
      ext j
      have hj := congrFun ha0 j
      simpa [M, Matrix.mulVec, dotProduct, mul_comm] using hj
    exact ha_ne (_root_.funext (Fintype.linearIndependent_iff.mp hp_li a hcomb))

private lemma det_fin5_int_abs_le (M : Matrix (Fin 5) (Fin 5) ℤ) {H : ℝ}
    (hent : ∀ i j : Fin 5, |(M i j : ℝ)| ≤ H) :
    |(M.det : ℝ)| ≤ 120 * H ^ 5 := by
  have hcast : (M.det : ℝ) =
      ∑ σ : Equiv.Perm (Fin 5), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin 5, (M (σ i) i : ℝ) := by
    rw [Matrix.det_apply]
    push_cast
    refine Finset.sum_congr rfl fun σ _ => ?_
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  rw [hcast]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ σ : Equiv.Perm (Fin 5),
      |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin 5, (M (σ i) i : ℝ)| ≤ H ^ 5 := by
    intro σ
    rw [abs_mul]
    have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
    rw [hsign, one_mul, Finset.abs_prod]
    calc ∏ i : Fin 5, |(M (σ i) i : ℝ)|
        ≤ ∏ _i : Fin 5, H := by gcongr with i _; exact hent (σ i) i
      _ = H ^ 5 := by simp
  calc ∑ σ : Equiv.Perm (Fin 5),
          |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin 5, (M (σ i) i : ℝ)|
      ≤ ∑ _σ : Equiv.Perm (Fin 5), H ^ 5 := Finset.sum_le_sum fun σ _ => hterm σ
    _ = (Fintype.card (Equiv.Perm (Fin 5)) : ℝ) * H ^ 5 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = 120 * H ^ 5 := by
          have hc : Fintype.card (Equiv.Perm (Fin 5)) = 120 := by
            rw [Fintype.card_perm, Fintype.card_fin]
            decide
          rw [hc]
          norm_num

private lemma cramer_five_points_weierstrass (W : WeierstrassCurve ℚ) {B : ℝ} (hB : 1 ≤ B)
    (p : Fin 5 → ℚ × ℚ) (hp : ∀ k : Fin 5, W.toAffine.Nonsingular (p k).1 (p k).2)
    (hH : ∀ k : Fin 5, Height.mulHeight ![(p k).1, (p k).2, 1] ≤ B)
    (hdet : (Matrix.of fun k : Fin 5 => weierstrassMonomialVec (p k)).det ≠ 0) :
    ∃ (D : ℤ) (n : Fin 5 → ℤ),
      D ≠ 0 ∧
      |(D : ℝ)| ≤ 120 * B ^ 15 ∧
      (∀ j : Fin 5, |(n j : ℝ)| ≤ 1200 * B ^ 18) ∧
      W.a₁ = (n 0 : ℚ) / (D : ℚ) ∧
      W.a₂ = (n 1 : ℚ) / (D : ℚ) ∧
      W.a₃ = (n 2 : ℚ) / (D : ℚ) ∧
      W.a₄ = (n 3 : ℚ) / (D : ℚ) ∧
      W.a₆ = (n 4 : ℚ) / (D : ℚ) := by
  have hv_ne : ∀ k : Fin 5, (![(p k).1, (p k).2, 1] : Fin 3 → ℚ) ≠ 0 := by
    intro k h0
    have := congrFun h0 2
    simp at this
  choose w t ht_pos _ hw_smul _ hw_le using fun k : Fin 5 =>
    exists_prim_int_vec_of_mulHeight ![(p k).1, (p k).2, 1] (hv_ne k)
  let xZ : Fin 5 → ℤ := fun k => w k 0
  let yZ : Fin 5 → ℤ := fun k => w k 1
  let zZ : Fin 5 → ℤ := fun k => w k 2
  have hZ_eq_t : ∀ k : Fin 5, (zZ k : ℚ) = t k := fun k => by
    simpa [zZ] using congrFun (hw_smul k) 2
  have hZ_posQ : ∀ k : Fin 5, (0 : ℚ) < (zZ k : ℚ) := fun k => by
    rw [hZ_eq_t k]; exact ht_pos k
  have hZ_neQ : ∀ k : Fin 5, (zZ k : ℚ) ≠ 0 := fun k => (hZ_posQ k).ne'
  have hx_eq : ∀ k : Fin 5, (p k).1 = (xZ k : ℚ) / (zZ k : ℚ) := fun k => by
    have h0 : (xZ k : ℚ) = t k * (p k).1 := by simpa [xZ] using congrFun (hw_smul k) 0
    rw [h0, hZ_eq_t k, mul_div_cancel_left₀ _ (ht_pos k).ne']
  have hy_eq : ∀ k : Fin 5, (p k).2 = (yZ k : ℚ) / (zZ k : ℚ) := fun k => by
    have h1 : (yZ k : ℚ) = t k * (p k).2 := by simpa [yZ] using congrFun (hw_smul k) 1
    rw [h1, hZ_eq_t k, mul_div_cancel_left₀ _ (ht_pos k).ne']
  have hX_le : ∀ k : Fin 5, |(xZ k : ℝ)| ≤ B := fun k => by
    have := (hw_le k 0).trans (hH k)
    simpa [xZ, Int.cast_abs] using this
  have hY_le : ∀ k : Fin 5, |(yZ k : ℝ)| ≤ B := fun k => by
    have := (hw_le k 1).trans (hH k)
    simpa [yZ, Int.cast_abs] using this
  have hZ_le : ∀ k : Fin 5, |(zZ k : ℝ)| ≤ B := fun k => by
    have := (hw_le k 2).trans (hH k)
    simpa [zZ, Int.cast_abs] using this
  have hB_pos : 0 < B := zero_lt_one.trans_le hB
  let M_Z : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of fun k : Fin 5 =>
    ![-xZ k * yZ k * zZ k, xZ k ^ 2 * zZ k, -yZ k * zZ k ^ 2, xZ k * zZ k ^ 2, zZ k ^ 3]
  let b_Z : Fin 5 → ℤ := fun k => yZ k ^ 2 * zZ k - xZ k ^ 3
  have hMZ_bound : ∀ k j : Fin 5, |(M_Z k j : ℝ)| ≤ B ^ 3 := by
    intro k j
    have h1 := hX_le k
    have h2 := hY_le k
    have h3 := hZ_le k
    have hmul3 : ∀ {a b c : ℝ}, |a| ≤ B → |b| ≤ B → |c| ≤ B → |a * b * c| ≤ B ^ 3 := by
      intro a b c ha hb hc
      rw [abs_mul, abs_mul]
      calc |a| * |b| * |c|
          ≤ (B * B) * B := mul_le_mul (mul_le_mul ha hb (abs_nonneg _) hB_pos.le)
              hc (abs_nonneg _) (by positivity)
        _ = B ^ 3 := by ring
    dsimp only [M_Z]
    rw [Matrix.of_apply]
    fin_cases j
    · change |(((-xZ k * yZ k * zZ k : ℤ) : ℝ))| ≤ B ^ 3; push_cast
      exact hmul3 (by simpa using h1) h2 h3
    · change |(((xZ k ^ 2 * zZ k : ℤ) : ℝ))| ≤ B ^ 3; push_cast
      simpa [sq] using hmul3 h1 h1 h3
    · change |(((-yZ k * zZ k ^ 2 : ℤ) : ℝ))| ≤ B ^ 3; push_cast
      have : -(yZ k : ℝ) * (zZ k : ℝ) ^ 2 = (-(yZ k : ℝ)) * (zZ k : ℝ) * (zZ k : ℝ) := by ring
      rw [this]
      exact hmul3 (by simpa using h2) h3 h3
    · change |(((xZ k * zZ k ^ 2 : ℤ) : ℝ))| ≤ B ^ 3; push_cast
      have : (xZ k : ℝ) * (zZ k : ℝ) ^ 2 = (xZ k : ℝ) * (zZ k : ℝ) * (zZ k : ℝ) := by ring
      rw [this]
      exact hmul3 h1 h3 h3
    · change |(((zZ k ^ 3 : ℤ) : ℝ))| ≤ B ^ 3; push_cast
      have : (zZ k : ℝ) ^ 3 = (zZ k : ℝ) * (zZ k : ℝ) * (zZ k : ℝ) := by ring
      rw [this]
      exact hmul3 h3 h3 h3
  have hbZ_bound : ∀ k : Fin 5, |(b_Z k : ℝ)| ≤ 2 * B ^ 3 := by
    intro k
    have h1 := hX_le k
    have h2 := hY_le k
    have h3 := hZ_le k
    dsimp only [b_Z]
    push_cast
    calc |(yZ k : ℝ) ^ 2 * (zZ k : ℝ) - (xZ k : ℝ) ^ 3|
        ≤ |(yZ k : ℝ) ^ 2 * (zZ k : ℝ)| + |(xZ k : ℝ) ^ 3| := abs_sub _ _
      _ = |(yZ k : ℝ)| ^ 2 * |(zZ k : ℝ)| + |(xZ k : ℝ)| ^ 3 := by
          rw [abs_mul, abs_pow, abs_pow]
      _ ≤ B ^ 2 * B + B ^ 3 := by
          refine add_le_add (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h2 2) h3
            (abs_nonneg _) (by positivity)) (pow_le_pow_left₀ (abs_nonneg _) h1 3)
      _ = 2 * B ^ 3 := by ring
  let M_Q : Matrix (Fin 5) (Fin 5) ℚ := Matrix.of fun k : Fin 5 => weierstrassMonomialVec (p k)
  let diagZ : Matrix (Fin 5) (Fin 5) ℚ := Matrix.diagonal fun k : Fin 5 => (zZ k : ℚ) ^ 3
  have hMZ_map : M_Z.map (Int.castRingHom ℚ) = diagZ * M_Q := by
    ext k j
    rw [Matrix.map_apply, Matrix.diagonal_mul]
    have hZk : (zZ k : ℚ) ≠ 0 := hZ_neQ k
    fin_cases j
    · change ((-xZ k * yZ k * zZ k : ℤ) : ℚ) = (zZ k : ℚ) ^ 3 * (-(p k).1 * (p k).2)
      rw [hx_eq k, hy_eq k]; push_cast; field_simp [hZk]
    · change ((xZ k ^ 2 * zZ k : ℤ) : ℚ) = (zZ k : ℚ) ^ 3 * ((p k).1 ^ 2)
      rw [hx_eq k]; push_cast; field_simp [hZk]
    · change ((-yZ k * zZ k ^ 2 : ℤ) : ℚ) = (zZ k : ℚ) ^ 3 * (-(p k).2)
      rw [hy_eq k]; push_cast; field_simp [hZk]
    · change ((xZ k * zZ k ^ 2 : ℤ) : ℚ) = (zZ k : ℚ) ^ 3 * (p k).1
      rw [hx_eq k]; push_cast; field_simp [hZk]
    · change ((zZ k ^ 3 : ℤ) : ℚ) = (zZ k : ℚ) ^ 3 * 1
      push_cast; ring
  let D : ℤ := M_Z.det
  have hDQ : (D : ℚ) = (∏ k : Fin 5, (zZ k : ℚ) ^ 3) * M_Q.det := by
    have h1 : (D : ℚ) = (M_Z.map (Int.castRingHom ℚ)).det := by
      simpa [D] using (RingHom.map_det (Int.castRingHom ℚ) M_Z)
    rw [h1, hMZ_map, Matrix.det_mul, Matrix.det_diagonal]
  have hD_neQ : (D : ℚ) ≠ 0 := by
    rw [hDQ]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero 3 (hZ_neQ k)) hdet
  have hD_ne : D ≠ 0 := Int.cast_ne_zero.mp hD_neQ
  have hD_le : |(D : ℝ)| ≤ 120 * B ^ 15 := by
    have h := det_fin5_int_abs_le M_Z hMZ_bound
    calc |(D : ℝ)| ≤ 120 * (B ^ 3) ^ 5 := h
      _ = 120 * B ^ 15 := by ring
  let a_vec : Fin 5 → ℚ := ![W.a₁, W.a₂, W.a₃, W.a₄, W.a₆]
  have hsys : (M_Z.map (Int.castRingHom ℚ)).mulVec a_vec = fun k : Fin 5 => (b_Z k : ℚ) := by
    ext k
    rw [hMZ_map, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
    have he := (WeierstrassCurve.Affine.equation_iff (p k).1 (p k).2).mp (hp k).1
    have hrow : (M_Q.mulVec a_vec) k = (p k).2 ^ 2 - (p k).1 ^ 3 := by
      change ∑ j : Fin 5, weierstrassMonomialVec (p k) j * a_vec j = _
      rw [Fin.sum_univ_five]
      change (-(p k).1 * (p k).2) * W.a₁ + ((p k).1 ^ 2) * W.a₂ +
          (-(p k).2) * W.a₃ + (p k).1 * W.a₄ + 1 * W.a₆ = (p k).2 ^ 2 - (p k).1 ^ 3
      dsimp only [WeierstrassCurve.toAffine] at he
      linarith
    rw [hrow, hx_eq k, hy_eq k]
    have hZk : (zZ k : ℚ) ≠ 0 := hZ_neQ k
    dsimp only [b_Z]
    push_cast
    field_simp [hZk]
  let n : Fin 5 → ℤ := M_Z.adjugate.mulVec b_Z
  have hn_eq : ∀ j : Fin 5, a_vec j = (n j : ℚ) / (D : ℚ) := by
    intro j
    have hadj : (M_Z.adjugate.map (Int.castRingHom ℚ)) * (M_Z.map (Int.castRingHom ℚ)) =
        (D : ℚ) • (1 : Matrix (Fin 5) (Fin 5) ℚ) := by
      have hZ_adj : M_Z.adjugate * M_Z = D • (1 : Matrix (Fin 5) (Fin 5) ℤ) :=
        Matrix.adjugate_mul M_Z
      have hmap := congrArg (Matrix.map · (Int.castRingHom ℚ)) hZ_adj
      rw [Matrix.map_mul] at hmap
      rw [hmap]
      ext r s
      rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
      by_cases hrs : r = s <;> simp [hrs]
    have hmulV := congrArg (fun v => ((M_Z.adjugate.map (Int.castRingHom ℚ)).mulVec v) j) hsys
    rw [Matrix.mulVec_mulVec, hadj, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
      smul_eq_mul] at hmulV
    have hRHS :
        ((M_Z.adjugate.map (Int.castRingHom ℚ)).mulVec fun k => (b_Z k : ℚ)) j = (n j : ℚ) := by
      dsimp only [n, Matrix.mulVec, dotProduct]
      push_cast
      refine Finset.sum_congr rfl fun k _ => by simp
    rw [hRHS] at hmulV
    rw [eq_div_iff hD_neQ, mul_comm]
    exact hmulV
  have hadj_bound : ∀ j i : Fin 5, |(M_Z.adjugate j i : ℝ)| ≤ 120 * B ^ 15 := by
    intro j i
    rw [Matrix.adjugate_apply]
    have hup : ∀ r s : Fin 5, |((M_Z.updateRow i (Pi.single j 1)) r s : ℝ)| ≤ B ^ 3 := by
      intro r s
      by_cases hr : r = i
      · subst hr
        rw [Matrix.updateRow_self]
        by_cases hs : s = j
        · subst hs; simp; exact one_le_pow₀ hB
        · simp [Pi.single_eq_of_ne hs]; positivity
      · rw [Matrix.updateRow_ne hr]
        exact hMZ_bound r s
    calc |(((M_Z.updateRow i (Pi.single j 1)).det : ℤ) : ℝ)|
        ≤ 120 * (B ^ 3) ^ 5 := det_fin5_int_abs_le _ hup
      _ = 120 * B ^ 15 := by ring
  have hn_bound : ∀ j : Fin 5, |(n j : ℝ)| ≤ 1200 * B ^ 18 := by
    intro j
    have hcast : (n j : ℝ) = ∑ i : Fin 5, (M_Z.adjugate j i : ℝ) * (b_Z i : ℝ) := by
      dsimp only [n, Matrix.mulVec, dotProduct]
      push_cast
      rfl
    rw [hcast]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : Fin 5, |(M_Z.adjugate j i : ℝ) * (b_Z i : ℝ)|
        ≤ ∑ _i : Fin 5, (120 * B ^ 15) * (2 * B ^ 3) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hadj_bound j i) (hbZ_bound i) (abs_nonneg _) (by positivity)
      _ = 5 * ((120 * B ^ 15) * (2 * B ^ 3)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
      _ = 1200 * B ^ 18 := by ring
  exact ⟨D, n, hD_ne, hD_le, hn_bound, hn_eq 0, hn_eq 1, hn_eq 2, hn_eq 3, hn_eq 4⟩

private lemma exists_scalingMinimal_factor_int (A₀ B₀ : ℤ) (hΔ : negCubicDiscr A₀ B₀ ≠ 0) :
    ∃ A B k : ℤ, k ≠ 0 ∧ negCubicDiscr A B ≠ 0 ∧ IsScalingMinimal A B ∧
      A₀ = k ^ 4 * A ∧ B₀ = k ^ 6 * B := by
  suffices ∀ (m : ℕ) (A₀ B₀ : ℤ), (negCubicDiscr A₀ B₀).natAbs = m → negCubicDiscr A₀ B₀ ≠ 0 →
      ∃ A B k : ℤ, k ≠ 0 ∧ negCubicDiscr A B ≠ 0 ∧ IsScalingMinimal A B ∧
        A₀ = k ^ 4 * A ∧ B₀ = k ^ 6 * B from this _ A₀ B₀ rfl hΔ
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro A₀ B₀ hm hΔ₀
    by_cases hmin : IsScalingMinimal A₀ B₀
    · exact ⟨A₀, B₀, 1, one_ne_zero, hΔ₀, hmin, by ring, by ring⟩
    · simp only [IsScalingMinimal, not_not] at hmin
      obtain ⟨p, hp, ⟨A₁, hA₁⟩, ⟨B₁, hB₁⟩⟩ := hmin
      have hΔ_eq : negCubicDiscr A₀ B₀ = (p : ℤ) ^ 12 * negCubicDiscr A₁ B₁ := by
        simp only [negCubicDiscr, hA₁, hB₁]; ring
      have hΔ₁ : negCubicDiscr A₁ B₁ ≠ 0 := fun h0 => hΔ₀ (by rw [hΔ_eq, h0, mul_zero])
      have hp12 : 1 < p ^ 12 := one_lt_pow₀ hp.one_lt (by decide)
      have hlt : (negCubicDiscr A₁ B₁).natAbs < m := by
        rw [← hm, hΔ_eq, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
        have hpos₁ : 0 < (negCubicDiscr A₁ B₁).natAbs := Int.natAbs_pos.mpr hΔ₁
        nlinarith
      obtain ⟨A, B, k₁, hk₁, hΔ, hminAB, hA, hB⟩ := ih _ hlt A₁ B₁ rfl hΔ₁
      refine ⟨A, B, (p : ℤ) * k₁, mul_ne_zero (Int.natCast_ne_zero.mpr hp.ne_zero) hk₁,
        hΔ, hminAB, ?_, ?_⟩
      · rw [hA₁, hA]; ring
      · rw [hB₁, hB]; ring

private lemma scalingMinimal_from_bounded_coeffs (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {B : ℝ} (hB : 1 ≤ B) {D : ℤ} {n : Fin 5 → ℤ}
    (hD_ne : D ≠ 0) (hD_le : |(D : ℝ)| ≤ 120 * B ^ 15)
    (hn_le : ∀ j : Fin 5, |(n j : ℝ)| ≤ 1200 * B ^ 18)
    (ha₁ : W.a₁ = (n 0 : ℚ) / (D : ℚ)) (ha₂ : W.a₂ = (n 1 : ℚ) / (D : ℚ))
    (ha₃ : W.a₃ = (n 2 : ℚ) / (D : ℚ)) (ha₄ : W.a₄ = (n 3 : ℚ) / (D : ℚ))
    (ha₆ : W.a₆ = (n 4 : ℚ) / (D : ℚ)) :
    let C_big : ℝ := (94230 * (1200 : ℝ) ^ 6 + 1) ^ 3
    let C_J : ℝ := Real.log C_big + 216
    ∃ (A B_min : ℤ) (C_tot : WeierstrassCurve.VariableChange ℚ),
      negCubicDiscr A B_min ≠ 0 ∧
      IsScalingMinimal A B_min ∧
      C_tot • W = shortWeierstrass A B_min ∧
      logCurveHeight A B_min ≤ C_J * (1 + Real.log B) ∧
      ∀ P : W.toAffine.Point, weierstrassProjectiveHeight P ≤ B →
        (varChangePointEquiv W C_tot P).naiveHeight ≤ C_J * (1 + Real.log B) := by
  intro C_big C_J
  letI : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  letI : Invertible (3 : ℚ) := invertibleOfNonzero three_ne_zero
  have hB_pos : 0 < B := zero_lt_one.trans_le hB
  have hDQ_ne : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD_ne
  let M₁ : ℝ := 1200 * B ^ 18
  have hM₁_ge1 : 1 ≤ M₁ := by
    dsimp only [M₁]
    have : (1 : ℝ) ≤ B ^ 18 := one_le_pow₀ hB
    linarith
  have hD_M₁ : |(D : ℝ)| ≤ M₁ := by
    dsimp only [M₁]
    have hpow : B ^ 15 ≤ B ^ 18 := pow_le_pow_right₀ hB (by omega)
    linarith
  let b₂_Z : ℤ := n 0 ^ 2 + 4 * D * n 1
  let b₄_Z : ℤ := 2 * D * n 3 + n 0 * n 2
  let b₆_Z : ℤ := n 2 ^ 2 + 4 * D * n 4
  have hb₂_Q : (b₂_Z : ℚ) = (D : ℚ) ^ 2 * W.b₂ := by
    dsimp only [b₂_Z, WeierstrassCurve.b₂]
    rw [ha₁, ha₂]; push_cast; field_simp [hDQ_ne]
  have hb₄_Q : (b₄_Z : ℚ) = (D : ℚ) ^ 2 * W.b₄ := by
    dsimp only [b₄_Z, WeierstrassCurve.b₄]
    rw [ha₁, ha₃, ha₄]; push_cast; field_simp [hDQ_ne]
  have hb₆_Q : (b₆_Z : ℚ) = (D : ℚ) ^ 2 * W.b₆ := by
    dsimp only [b₆_Z, WeierstrassCurve.b₆]
    rw [ha₃, ha₆]; push_cast; field_simp [hDQ_ne]
  let A₀ : ℤ := -27 * (b₂_Z ^ 2 - 24 * D ^ 2 * b₄_Z)
  let B₀ : ℤ := -54 * (-b₂_Z ^ 3 + 36 * D ^ 2 * b₂_Z * b₄_Z - 216 * D ^ 4 * b₆_Z)
  have hA₀_Q : (A₀ : ℚ) = -27 * (D : ℚ) ^ 4 * W.c₄ := by
    dsimp only [A₀, WeierstrassCurve.c₄]
    push_cast
    rw [hb₂_Q, hb₄_Q]; ring
  have hB₀_Q : (B₀ : ℚ) = -54 * (D : ℚ) ^ 6 * W.c₆ := by
    dsimp only [B₀, WeierstrassCurve.c₆]
    push_cast
    rw [hb₂_Q, hb₄_Q, hb₆_Q]; ring
  let W₁ := W.toShortNF • W
  haveI hW₁_short : W₁.IsShortNF := W.toShortNF_spec
  have hu_short : (W.toShortNF.u : ℚ) = 1 := by
    simp [WeierstrassCurve.toShortNF, WeierstrassCurve.toCharNeTwoNF,
      WeierstrassCurve.VariableChange.mul_def]
  have hr_short : W.toShortNF.r = -(b₂_Z : ℚ) / (12 * (D : ℚ) ^ 2) := by
    dsimp only [WeierstrassCurve.toShortNF, WeierstrassCurve.toCharNeTwoNF,
      WeierstrassCurve.VariableChange.mul_def]
    simp only [WeierstrassCurve.variableChange_a₂, Units.val_one, inv_one,
      one_pow, one_mul, mul_zero, invOf_eq_inv]
    rw [hb₂_Q]
    dsimp only [WeierstrassCurve.b₂]
    field_simp [hDQ_ne]
    ring
  have hW₁_a₄ : W₁.a₄ = -W.c₄ / 48 := by
    have hc4 : W₁.c₄ = W.c₄ := by
      dsimp only [W₁]
      rw [WeierstrassCurve.variableChange_c₄]
      have hu_inv : ((W.toShortNF.u⁻¹ : ℚˣ) : ℚ) = 1 := by
        rw [Units.val_inv_eq_inv_val, hu_short, inv_one]
      rw [hu_inv]; ring
    have hs4 : W₁.c₄ = -48 * W₁.a₄ := W₁.c₄_of_isShortNF
    linarith
  have hW₁_a₆ : W₁.a₆ = -W.c₆ / 864 := by
    have hc6 : W₁.c₆ = W.c₆ := by
      dsimp only [W₁]
      rw [WeierstrassCurve.variableChange_c₆]
      have hu_inv : ((W.toShortNF.u⁻¹ : ℚˣ) : ℚ) = 1 := by
        rw [Units.val_inv_eq_inv_val, hu_short, inv_one]
      rw [hu_inv]; ring
    have hs6 : W₁.c₆ = -864 * W₁.a₆ := W₁.c₆_of_isShortNF
    linarith
  have h6D_inv_ne : ((6 * (D : ℚ))⁻¹) ≠ 0 := inv_ne_zero (mul_ne_zero (by norm_num) hDQ_ne)
  let C_scale : WeierstrassCurve.VariableChange ℚ :=
    ⟨Units.mk0 ((6 * (D : ℚ))⁻¹) h6D_inv_ne, 0, 0, 0⟩
  have hC_scale : C_scale • W₁ = shortWeierstrass A₀ B₀ := by
    ext
    · simp [C_scale, WeierstrassCurve.variableChange_a₁, shortWeierstrass]
    · simp [C_scale, WeierstrassCurve.variableChange_a₂, shortWeierstrass]
    · simp [C_scale, WeierstrassCurve.variableChange_a₃, shortWeierstrass]
    · simp only [C_scale, WeierstrassCurve.variableChange_a₄, hW₁_short.a₁, hW₁_short.a₂,
        hW₁_short.a₃, shortWeierstrass, Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv,
        mul_zero, sub_zero, add_zero, zero_pow (by decide : 2 ≠ 0), hW₁_a₄, hA₀_Q]
      ring
    · simp only [C_scale, WeierstrassCurve.variableChange_a₆, hW₁_short.a₁, hW₁_short.a₂,
        hW₁_short.a₃, shortWeierstrass, Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv,
        mul_zero, zero_mul, sub_zero, add_zero, zero_pow (by decide : 2 ≠ 0),
        zero_pow (by decide : 3 ≠ 0), hW₁_a₆, hB₀_Q]
      ring
  haveI hW₀_ell : (shortWeierstrass A₀ B₀).IsElliptic := by
    rw [← hC_scale]; infer_instance
  have hΔ₀ : negCubicDiscr A₀ B₀ ≠ 0 := by
    intro h0
    have hΔ_zero : (shortWeierstrass A₀ B₀).Δ = 0 := by
      rw [shortWeierstrass_Δ, h0, mul_zero, Int.cast_zero]
    exact (shortWeierstrass A₀ B₀).isUnit_Δ.ne_zero hΔ_zero
  obtain ⟨A, B_min, k, hk, hΔ, hmin, hA₀_fac, hB₀_fac⟩ := exists_scalingMinimal_factor_int A₀ B₀ hΔ₀
  have hkQ_ne : (k : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hk
  let C_min : WeierstrassCurve.VariableChange ℚ := ⟨Units.mk0 (k : ℚ) hkQ_ne, 0, 0, 0⟩
  have hC_min : C_min • shortWeierstrass A₀ B₀ = shortWeierstrass A B_min := by
    ext
    · simp [C_min, WeierstrassCurve.variableChange_a₁, shortWeierstrass]
    · simp [C_min, WeierstrassCurve.variableChange_a₂, shortWeierstrass]
    · simp [C_min, WeierstrassCurve.variableChange_a₃, shortWeierstrass]
    · simp only [C_min, WeierstrassCurve.variableChange_a₄, shortWeierstrass, hA₀_fac,
        Units.val_inv_eq_inv_val, Units.val_mk0, mul_zero, sub_zero, add_zero,
        zero_pow (by decide : 2 ≠ 0)]
      push_cast; field_simp [hkQ_ne]
    · simp only [C_min, WeierstrassCurve.variableChange_a₆, shortWeierstrass, hB₀_fac,
        Units.val_inv_eq_inv_val, Units.val_mk0, mul_zero, zero_mul, sub_zero, add_zero,
        zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0)]
      push_cast; field_simp [hkQ_ne]
  let C_tot : WeierstrassCurve.VariableChange ℚ := C_min * (C_scale * W.toShortNF)
  have hC_tot : C_tot • W = shortWeierstrass A B_min := by
    dsimp only [C_tot]
    rw [mul_smul, mul_smul]
    change C_min • (C_scale • W₁) = _
    rw [hC_scale, hC_min]
  -- Quantitative bounds on b₂_Z, b₄_Z, b₆_Z, A₀, B₀, A, B_min, k²:
  have hb₂_le : |(b₂_Z : ℝ)| ≤ 5 * M₁ ^ 2 := by
    dsimp only [b₂_Z]; push_cast
    calc |(n 0 : ℝ) ^ 2 + 4 * (D : ℝ) * (n 1 : ℝ)|
        ≤ |(n 0 : ℝ) ^ 2| + |4 * (D : ℝ) * (n 1 : ℝ)| := abs_add_le _ _
      _ = |(n 0 : ℝ)| ^ 2 + 4 * (|(D : ℝ)| * |(n 1 : ℝ)|) := by
          rw [abs_pow, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), mul_assoc]
      _ ≤ M₁ ^ 2 + 4 * (M₁ * M₁) := add_le_add (pow_le_pow_left₀ (abs_nonneg _) (hn_le 0) 2)
          (mul_le_mul_of_nonneg_left (mul_le_mul hD_M₁ (hn_le 1) (abs_nonneg _) (by positivity))
            (by norm_num))
      _ = 5 * M₁ ^ 2 := by ring
  have hb₄_le : |(b₄_Z : ℝ)| ≤ 3 * M₁ ^ 2 := by
    dsimp only [b₄_Z]; push_cast
    calc |2 * (D : ℝ) * (n 3 : ℝ) + (n 0 : ℝ) * (n 2 : ℝ)|
        ≤ |2 * (D : ℝ) * (n 3 : ℝ)| + |(n 0 : ℝ) * (n 2 : ℝ)| := abs_add_le _ _
      _ = 2 * (|(D : ℝ)| * |(n 3 : ℝ)|) + |(n 0 : ℝ)| * |(n 2 : ℝ)| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
      _ ≤ 2 * (M₁ * M₁) + M₁ * M₁ := add_le_add
          (mul_le_mul_of_nonneg_left (mul_le_mul hD_M₁ (hn_le 3) (abs_nonneg _) (by positivity))
            (by norm_num))
          (mul_le_mul (hn_le 0) (hn_le 2) (abs_nonneg _) (by positivity))
      _ = 3 * M₁ ^ 2 := by ring
  have hb₆_le : |(b₆_Z : ℝ)| ≤ 5 * M₁ ^ 2 := by
    dsimp only [b₆_Z]; push_cast
    calc |(n 2 : ℝ) ^ 2 + 4 * (D : ℝ) * (n 4 : ℝ)|
        ≤ |(n 2 : ℝ) ^ 2| + |4 * (D : ℝ) * (n 4 : ℝ)| := abs_add_le _ _
      _ = |(n 2 : ℝ)| ^ 2 + 4 * (|(D : ℝ)| * |(n 4 : ℝ)|) := by
          rw [abs_pow, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), mul_assoc]
      _ ≤ M₁ ^ 2 + 4 * (M₁ * M₁) := add_le_add (pow_le_pow_left₀ (abs_nonneg _) (hn_le 2) 2)
          (mul_le_mul_of_nonneg_left (mul_le_mul hD_M₁ (hn_le 4) (abs_nonneg _) (by positivity))
            (by norm_num))
      _ = 5 * M₁ ^ 2 := by ring
  have hA₀_le : |(A₀ : ℝ)| ≤ 2619 * M₁ ^ 4 := by
    dsimp only [A₀]; push_cast
    rw [abs_mul, show |(-27 : ℝ)| = 27 by norm_num]
    have hsub_le : |(b₂_Z : ℝ) ^ 2 - 24 * (D : ℝ) ^ 2 * (b₄_Z : ℝ)| ≤ 97 * M₁ ^ 4 := by
      calc |(b₂_Z : ℝ) ^ 2 - 24 * (D : ℝ) ^ 2 * (b₄_Z : ℝ)|
          ≤ |(b₂_Z : ℝ) ^ 2| + |24 * (D : ℝ) ^ 2 * (b₄_Z : ℝ)| := abs_sub _ _
        _ = |(b₂_Z : ℝ)| ^ 2 + 24 * (|(D : ℝ)| ^ 2 * |(b₄_Z : ℝ)|) := by
            rw [abs_pow, abs_mul, abs_mul, abs_pow,
              abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 24), mul_assoc]
        _ ≤ (5 * M₁ ^ 2) ^ 2 + 24 * (M₁ ^ 2 * (3 * M₁ ^ 2)) := add_le_add
            (pow_le_pow_left₀ (abs_nonneg _) hb₂_le 2)
            (mul_le_mul_of_nonneg_left
              (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hD_M₁ 2) hb₄_le (abs_nonneg _)
                (by positivity)) (by norm_num))
        _ = 97 * M₁ ^ 4 := by ring
    linarith
  have hB₀_le : |(B₀ : ℝ)| ≤ 94230 * M₁ ^ 6 := by
    dsimp only [B₀]; push_cast
    rw [abs_mul, show |(-54 : ℝ)| = 54 by norm_num]
    have h1 : |-(b₂_Z : ℝ) ^ 3 + 36 * (D : ℝ) ^ 2 * (b₂_Z : ℝ) * (b₄_Z : ℝ)| ≤ 665 * M₁ ^ 6 := by
      calc |-(b₂_Z : ℝ) ^ 3 + 36 * (D : ℝ) ^ 2 * (b₂_Z : ℝ) * (b₄_Z : ℝ)|
          ≤ |-(b₂_Z : ℝ) ^ 3| + |36 * (D : ℝ) ^ 2 * (b₂_Z : ℝ) * (b₄_Z : ℝ)| := abs_add_le _ _
        _ = |(b₂_Z : ℝ)| ^ 3 + 36 * (|(D : ℝ)| ^ 2 * |(b₂_Z : ℝ)| * |(b₄_Z : ℝ)|) := by
            rw [abs_neg, abs_pow, abs_mul, abs_mul, abs_mul, abs_pow,
              abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 36)]
            ring
        _ ≤ (5 * M₁ ^ 2) ^ 3 + 36 * (M₁ ^ 2 * (5 * M₁ ^ 2) * (3 * M₁ ^ 2)) := by
            refine add_le_add (pow_le_pow_left₀ (abs_nonneg _) hb₂_le 3)
              (mul_le_mul_of_nonneg_left ?_ (by norm_num))
            refine mul_le_mul (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hD_M₁ 2) hb₂_le
              (abs_nonneg _) (by positivity)) hb₄_le (abs_nonneg _) (by positivity)
        _ = 665 * M₁ ^ 6 := by ring
    have h2 : |216 * (D : ℝ) ^ 4 * (b₆_Z : ℝ)| ≤ 1080 * M₁ ^ 6 := by
      rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 216), mul_assoc]
      calc 216 * (|(D : ℝ)| ^ 4 * |(b₆_Z : ℝ)|)
          ≤ 216 * (M₁ ^ 4 * (5 * M₁ ^ 2)) := mul_le_mul_of_nonneg_left
              (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hD_M₁ 4) hb₆_le (abs_nonneg _)
                (by positivity)) (by norm_num)
        _ = 1080 * M₁ ^ 6 := by ring
    have h3 : |-(b₂_Z : ℝ) ^ 3 + 36 * (D : ℝ) ^ 2 * (b₂_Z : ℝ) * (b₄_Z : ℝ) -
        216 * (D : ℝ) ^ 4 * (b₆_Z : ℝ)| ≤ 1745 * M₁ ^ 6 :=
      (abs_sub _ _).trans (by linarith)
    linarith
  have hk_abs_ge1 : (1 : ℝ) ≤ |(k : ℝ)| := by
    have : 1 ≤ |k| := Int.one_le_abs hk
    exact_mod_cast this
  have hA_le : |(A : ℝ)| ≤ |(A₀ : ℝ)| := by
    have hfacR : (A₀ : ℝ) = (k : ℝ) ^ 4 * (A : ℝ) := by rw [hA₀_fac]; push_cast; rfl
    rw [hfacR, abs_mul, abs_pow]
    exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hk_abs_ge1)
  have hBmin_le : |(B_min : ℝ)| ≤ |(B₀ : ℝ)| := by
    have hfacR : (B₀ : ℝ) = (k : ℝ) ^ 6 * (B_min : ℝ) := by rw [hB₀_fac]; push_cast; rfl
    rw [hfacR, abs_mul, abs_pow]
    exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hk_abs_ge1)
  have hk2_le : (k : ℝ) ^ 2 ≤ |(A₀ : ℝ)| + |(B₀ : ℝ)| + 1 := by
    by_cases hA0 : A = 0
    · have hB_ne : B_min ≠ 0 := fun hB0 => hΔ (by simp [negCubicDiscr, hA0, hB0])
      have hB1 : (1 : ℝ) ≤ |(B_min : ℝ)| := by
        have : 1 ≤ |B_min| := Int.one_le_abs hB_ne
        exact_mod_cast this
      have hfacR : |(B₀ : ℝ)| = |(k : ℝ)| ^ 6 * |(B_min : ℝ)| := by
        rw [hB₀_fac]; push_cast; rw [abs_mul, abs_pow]
      have hk6 : |(k : ℝ)| ^ 2 ≤ |(k : ℝ)| ^ 6 := pow_le_pow_right₀ hk_abs_ge1 (by omega)
      have hk6_le : |(k : ℝ)| ^ 6 ≤ |(B₀ : ℝ)| := by
        rw [hfacR]; exact le_mul_of_one_le_right (by positivity) hB1
      have hsq : (k : ℝ) ^ 2 = |(k : ℝ)| ^ 2 := (sq_abs _).symm
      have hnnA : 0 ≤ |(A₀ : ℝ)| := abs_nonneg _
      linarith
    · have hA1 : (1 : ℝ) ≤ |(A : ℝ)| := by
        have : 1 ≤ |A| := Int.one_le_abs hA0
        exact_mod_cast this
      have hfacR : |(A₀ : ℝ)| = |(k : ℝ)| ^ 4 * |(A : ℝ)| := by
        rw [hA₀_fac]; push_cast; rw [abs_mul, abs_pow]
      have hk4 : |(k : ℝ)| ^ 2 ≤ |(k : ℝ)| ^ 4 := pow_le_pow_right₀ hk_abs_ge1 (by omega)
      have hk4_le : |(k : ℝ)| ^ 4 ≤ |(A₀ : ℝ)| := by
        rw [hfacR]; exact le_mul_of_one_le_right (by positivity) hA1
      have hsq : (k : ℝ) ^ 2 = |(k : ℝ)| ^ 2 := (sq_abs _).symm
      have hnnB : 0 ≤ |(B₀ : ℝ)| := abs_nonneg _
      linarith
  have hlog_bound : ∀ X_val : ℝ, 0 < X_val → X_val ≤ C_big * B ^ 216 →
      Real.log X_val ≤ C_J * (1 + Real.log B) := by
    intro X_val hX_pos hX_le
    have hCbig_pos : 0 < C_big := by dsimp only [C_big]; positivity
    have h1 : Real.log X_val ≤ Real.log (C_big * B ^ 216) := Real.log_le_log hX_pos hX_le
    rw [Real.log_mul hCbig_pos.ne' (pow_ne_zero 216 hB_pos.ne'), Real.log_pow B 216] at h1
    have hlogB_nn : 0 ≤ Real.log B := Real.log_nonneg hB
    have hlogC_nn : 0 ≤ Real.log C_big :=
      Real.log_nonneg (by dsimp only [C_big]; norm_num)
    have hexp_rhs : C_J * (1 + Real.log B) =
        Real.log C_big + 216 * Real.log B + (Real.log C_big * Real.log B + 216) := by
      dsimp only [C_J]; ring
    rw [hexp_rhs]
    have hprod_nn : 0 ≤ Real.log C_big * Real.log B + 216 := by positivity
    push_cast at h1
    linarith
  have hJ_le : logCurveHeight A B_min ≤ C_J * (1 + Real.log B) := by
    unfold logCurveHeight
    apply hlog_bound _ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_right _ _))
    have hM1_pow : M₁ ^ 4 = (1200 : ℝ) ^ 4 * B ^ 72 := by dsimp only [M₁]; ring
    have hM1_pow6 : M₁ ^ 6 = (1200 : ℝ) ^ 6 * B ^ 108 := by dsimp only [M₁]; ring
    have hB1_le : (1 : ℝ) ≤ B ^ 216 := one_le_pow₀ hB
    have hA3 : |(A : ℝ)| ^ 3 ≤ C_big * B ^ 216 := by
      calc |(A : ℝ)| ^ 3 ≤ |(A₀ : ℝ)| ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hA_le 3
        _ ≤ (2619 * M₁ ^ 4) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hA₀_le 3
        _ = (2619 * (1200 : ℝ) ^ 4) ^ 3 * B ^ 216 := by rw [hM1_pow]; ring
        _ ≤ C_big * B ^ 216 := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            dsimp only [C_big]; norm_num
    have hB2 : (B_min : ℝ) ^ 2 ≤ C_big * B ^ 216 := by
      rw [← sq_abs]
      calc |(B_min : ℝ)| ^ 2 ≤ |(B₀ : ℝ)| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hBmin_le 2
        _ ≤ (94230 * M₁ ^ 6) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hB₀_le 2
        _ = (94230 * (1200 : ℝ) ^ 6) ^ 2 * B ^ 216 := by rw [hM1_pow6]; ring
        _ ≤ C_big * B ^ 216 := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            dsimp only [C_big]; norm_num
    have h2_le : (2 : ℝ) ≤ C_big * B ^ 216 := by
      have : (2 : ℝ) ≤ C_big := by dsimp only [C_big]; norm_num
      nlinarith
    exact max_le (max_le (by simpa using hA3) hB2) h2_le
  refine ⟨A, B_min, C_tot, hΔ, hmin, hC_tot, hJ_le, fun P hPH => ?_⟩
  letI : (shortWeierstrass A B_min).IsElliptic := shortWeierstrass_isElliptic hΔ
  rcases P with _ | ⟨x, y, hns⟩
  · have h0_map : varChangePointEquiv W C_tot 0 = 0 := map_zero _
    change (varChangePointEquiv W C_tot 0).naiveHeight ≤ _
    rw [h0_map, Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.xRep_zero]
    simp
    have h1 : 0 ≤ Real.log C_big := Real.log_nonneg (by dsimp only [C_big]; norm_num)
    have h2 : 0 ≤ Real.log B := Real.log_nonneg hB
    dsimp only [C_J]; positivity
  · dsimp only [weierstrassProjectiveHeight] at hPH
    have hv_ne : (![x, y, 1] : Fin 3 → ℚ) ≠ 0 := fun h0 => by
      have := congrFun h0 2; simp at this
    obtain ⟨w, t, ht_pos, _, hw_smul, _, hw_le⟩ := exists_prim_int_vec_of_mulHeight ![x, y, 1] hv_ne
    let xZ : ℤ := w 0
    let zZ : ℤ := w 2
    have hZ_eq_t : (zZ : ℚ) = t := by simpa [zZ] using congrFun hw_smul 2
    have hZ_neQ : (zZ : ℚ) ≠ 0 := by rw [hZ_eq_t]; exact ht_pos.ne'
    have hZ_ne : zZ ≠ 0 := Int.cast_ne_zero.mp hZ_neQ
    have hx_eq : x = (xZ : ℚ) / (zZ : ℚ) := by
      have h0 : (xZ : ℚ) = t * x := by simpa [xZ] using congrFun hw_smul 0
      rw [h0, hZ_eq_t, mul_div_cancel_left₀ _ ht_pos.ne']
    have hX_le : |(xZ : ℝ)| ≤ B := by
      have := (hw_le 0).trans hPH
      simpa [xZ, Int.cast_abs] using this
    have hZ_le : |(zZ : ℝ)| ≤ B := by
      have := (hw_le 2).trans hPH
      simpa [zZ, Int.cast_abs] using this
    have hCu : ((C_tot.u⁻¹ : ℚˣ) : ℚ) = 6 * (D : ℚ) / (k : ℚ) := by
      dsimp only [C_tot, C_min, C_scale]
      simp only [WeierstrassCurve.VariableChange.mul_def, Units.val_inv_eq_inv_val,
        Units.val_mul, Units.val_mk0, hu_short, mul_one]
      field_simp [hkQ_ne, hDQ_ne]
    have hCr : C_tot.r = -(b₂_Z : ℚ) / (12 * (D : ℚ) ^ 2) := by
      dsimp only [C_tot, C_min, C_scale]
      simp only [WeierstrassCurve.VariableChange.mul_def, zero_mul, zero_add, hr_short]
    let U_num : ℤ := 36 * D ^ 2 * xZ + 3 * b₂_Z * zZ
    let U_den : ℤ := k ^ 2 * zZ
    have hUden_ne : U_den ≠ 0 := mul_ne_zero (pow_ne_zero 2 hk) hZ_ne
    have hUden_neQ : (U_den : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hUden_ne
    let x' : ℚ := ((C_tot.u⁻¹ : ℚˣ) : ℚ) ^ 2 * (x - C_tot.r)
    have hx'_eq : x' = (U_num : ℚ) / (U_den : ℚ) := by
      dsimp only [x', U_num, U_den]
      rw [hCu, hCr, hx_eq]
      push_cast
      field_simp [hkQ_ne, hDQ_ne, hZ_neQ]
      ring
    have hxRep : (varChangePointEquiv W C_tot (.some x y hns)).xRep =
        ((U_den : ℚ)⁻¹) • ![(U_num : ℚ), (U_den : ℚ)] := by
      rw [varChangePointEquiv_some]
      change ![x', 1] = ((U_den : ℚ)⁻¹) • ![(U_num : ℚ), (U_den : ℚ)]
      ext i
      fin_cases i
      · simp [hx'_eq, div_eq_inv_mul]
      · simp [inv_mul_cancel₀ hUden_neQ]
    rw [Affine.Point.naiveHeight_eq_logHeight, hxRep,
      Height.logHeight_smul_eq_logHeight _ (inv_ne_zero hUden_neQ)]
    refine (int_vec2_logHeight_le U_num U_den hUden_ne).trans
      (hlog_bound _ (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) ?_)
    have hM2_B : M₁ ^ 2 * B ≤ (1200 : ℝ) ^ 2 * B ^ 216 := by
      have : M₁ ^ 2 * B = (1200 : ℝ) ^ 2 * B ^ 37 := by dsimp only [M₁]; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (by omega)) (by positivity)
    have hUnum_le : |(U_num : ℝ)| ≤ C_big * B ^ 216 := by
      dsimp only [U_num]; push_cast
      calc |36 * (D : ℝ) ^ 2 * (xZ : ℝ) + 3 * (b₂_Z : ℝ) * (zZ : ℝ)|
          ≤ |36 * (D : ℝ) ^ 2 * (xZ : ℝ)| + |3 * (b₂_Z : ℝ) * (zZ : ℝ)| := abs_add_le _ _
        _ = 36 * (|(D : ℝ)| ^ 2 * |(xZ : ℝ)|) + 3 * (|(b₂_Z : ℝ)| * |(zZ : ℝ)|) := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow,
              abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 36),
              abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), mul_assoc, mul_assoc]
        _ ≤ 36 * (M₁ ^ 2 * B) + 3 * ((5 * M₁ ^ 2) * B) := add_le_add
            (mul_le_mul_of_nonneg_left
              (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hD_M₁ 2) hX_le (abs_nonneg _)
                (by positivity)) (by norm_num))
            (mul_le_mul_of_nonneg_left
              (mul_le_mul hb₂_le hZ_le (abs_nonneg _) (by positivity)) (by norm_num))
        _ = 51 * (M₁ ^ 2 * B) := by ring
        _ ≤ 51 * ((1200 : ℝ) ^ 2 * B ^ 216) := mul_le_mul_of_nonneg_left hM2_B (by norm_num)
        _ ≤ C_big * B ^ 216 := by
            have : (51 : ℝ) * (1200 : ℝ) ^ 2 ≤ C_big := by dsimp only [C_big]; norm_num
            nlinarith [ (by positivity : (0 : ℝ) ≤ B ^ 216) ]
    have hUden_le : |(U_den : ℝ)| ≤ C_big * B ^ 216 := by
      dsimp only [U_den]; push_cast
      rw [abs_mul, abs_of_nonneg (sq_nonneg (k : ℝ))]
      have hk2_big : (k : ℝ) ^ 2 ≤ (2619 * (1200 : ℝ) ^ 4 + 94230 * (1200 : ℝ) ^ 6 + 1) * B ^ 108 := by
        have hM4 : M₁ ^ 4 ≤ (1200 : ℝ) ^ 4 * B ^ 108 := by
          have : M₁ ^ 4 = (1200 : ℝ) ^ 4 * B ^ 72 := by dsimp only [M₁]; ring
          rw [this]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (by omega)) (by positivity)
        have hM6 : M₁ ^ 6 = (1200 : ℝ) ^ 6 * B ^ 108 := by dsimp only [M₁]; ring
        have h1_108 : (1 : ℝ) ≤ B ^ 108 := one_le_pow₀ hB
        linarith
      calc (k : ℝ) ^ 2 * |(zZ : ℝ)|
          ≤ ((2619 * (1200 : ℝ) ^ 4 + 94230 * (1200 : ℝ) ^ 6 + 1) * B ^ 108) * B :=
            mul_le_mul hk2_big hZ_le (abs_nonneg _) (by positivity)
        _ = (2619 * (1200 : ℝ) ^ 4 + 94230 * (1200 : ℝ) ^ 6 + 1) * B ^ 109 := by ring
        _ ≤ (2619 * (1200 : ℝ) ^ 4 + 94230 * (1200 : ℝ) ^ 6 + 1) * B ^ 216 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (by omega)) (by positivity)
        _ ≤ C_big * B ^ 216 := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            dsimp only [C_big]; norm_num
    have h1_le : (1 : ℝ) ≤ C_big * B ^ 216 := by
      have : (1 : ℝ) ≤ C_big := by dsimp only [C_big]; norm_num
      have : (1 : ℝ) ≤ B ^ 216 := one_le_pow₀ hB
      nlinarith
    exact max_le (max_le hUnum_le hUden_le) h1_le

private lemma naiveHeight_curve_eq {W₁ W₂ : WeierstrassCurve ℚ} (h : W₁ = W₂)
    (Q : W₁.toAffine.Point) :
    ((by rw [h] : W₁.toAffine.Point ≃+ W₂.toAffine.Point) Q).naiveHeight = Q.naiveHeight := by
  subst h
  rfl

private lemma log_one_add_two_sqrt_le (u : ℝ) (hu : 0 ≤ u) :
    Real.log (1 + 2 * Real.sqrt (u + 1)) ≤ 2 + Real.sqrt (u + 1) := by
  have hs1 : 1 ≤ Real.sqrt (u + 1) := by
    rw [Real.le_sqrt zero_le_one (by linarith)]
    linarith
  have hpos : 0 < 1 + 2 * Real.sqrt (u + 1) := by positivity
  have hle3 : 1 + 2 * Real.sqrt (u + 1) ≤ 3 * Real.sqrt (u + 1) := by linarith
  have hlog3 : Real.log 3 ≤ 2 := by
    have : (3 : ℝ) ≤ Real.exp 2 := by
      have h1 : (2 : ℝ) + 1 ≤ Real.exp 2 := Real.add_one_le_exp 2
      linarith
    exact (Real.log_le_iff_le_exp (by norm_num)).mpr this
  have hlog_sqrt : Real.log (Real.sqrt (u + 1)) ≤ Real.sqrt (u + 1) :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  calc Real.log (1 + 2 * Real.sqrt (u + 1))
      ≤ Real.log (3 * Real.sqrt (u + 1)) := Real.log_le_log hpos hle3
    _ = Real.log 3 + Real.log (Real.sqrt (u + 1)) := Real.log_mul (by norm_num) (by positivity)
    _ ≤ 2 + Real.sqrt (u + 1) := add_le_add hlog3 hlog_sqrt

/-- Internal curve-uniform sub-polynomial rational point helper on smooth Weierstrass elliptic
curves over `ℚ` (used exclusively for genus-`1` Campana twists over transversal lines in
`CurveBound.lean`): for every `ε > 0`, there exists `C > 0` depending only on `ε` such that
for every elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`), every `B ≥ 1`, and every
finite set `s : Finset W.toAffine.Point` satisfying `∀ P ∈ s, weierstrassProjectiveHeight P ≤ B`,
`(s.card : ℝ) ≤ C * B ^ ε`. -/
lemma weierstrass_uniform_rational_points_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic] (B : ℝ), 1 ≤ B →
        ∀ s : Finset W.toAffine.Point,
          (∀ P ∈ s, weierstrassProjectiveHeight P ≤ B) →
            (s.card : ℝ) ≤ C * B ^ ε := by
  obtain ⟨C_diff, hC_diff_pos, h_diff⟩ := shortWeierstrass_canonicalHeight_sub_naiveHeight_le
  obtain ⟨c_lang, hc_lang_pos, h_lang⟩ := shortWeierstrass_canonicalHeight_lower_bound
  obtain ⟨N₀, hN₀_ge1, h_tors⟩ := shortWeierstrass_torsion_card_bound
  let C_big : ℝ := (94230 * (1200 : ℝ) ^ 6 + 1) ^ 3
  let C_J : ℝ := Real.log C_big + 216
  have hCJ_pos : 0 < C_J := by
    dsimp only [C_J]
    have : 0 ≤ Real.log C_big := Real.log_nonneg (by dsimp only [C_big]; norm_num)
    linarith
  let C_R : ℝ := C_J * (1 + C_diff)
  have hCR_pos : 0 < C_R := by dsimp only [C_R]; positivity
  let K₁ : ℝ := 2 * C_J + Real.sqrt (C_J * C_R / c_lang + C_J ^ 2)
  have hK₁_pos : 0 < K₁ := by dsimp only [K₁]; positivity
  let η : ℝ := (ε / 2) / K₁
  have hη_pos : 0 < η := div_pos (half_pos hε) hK₁_pos
  obtain ⟨C_rank, hC_rank_pos, h_rank_all⟩ := elliptic_rank_le_rpow_conductor hη_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let K₂ : ℝ := C_R / (c_lang * Real.log 2) + 1
  have hK₂_pos : 0 < K₂ := by dsimp only [K₂]; positivity
  let M_const : ℝ := (7 * η + C_rank) * Real.sqrt K₂
  let C_exp : ℝ := ε + 2 * (7 * η + C_rank) + M_const ^ 2 / (2 * ε)
  let C : ℝ := max 8 ((N₀ : ℝ) * Real.exp C_exp)
  have hC_pos : 0 < C := lt_max_of_lt_left (by norm_num)
  refine ⟨C, hC_pos, fun W _ B hB s hs => ?_⟩
  have hB_pos : 0 < B := zero_lt_one.trans_le hB
  rcases weierstrass_card_le_eight_or_exists_five_indep W s with h8 | ⟨p, hp, hp_mem, hdet⟩
  · have h8R : (s.card : ℝ) ≤ 8 := by exact_mod_cast h8
    have h1_rpow : (1 : ℝ) ≤ B ^ ε := Real.one_le_rpow hB hε.le
    calc (s.card : ℝ) ≤ 8 := h8R
      _ ≤ C := le_max_left _ _
      _ = C * 1 := (mul_one C).symm
      _ ≤ C * B ^ ε := mul_le_mul_of_nonneg_left h1_rpow hC_pos.le
  · have hp_H : ∀ k : Fin 5, Height.mulHeight ![(p k).1, (p k).2, 1] ≤ B := fun k =>
      hs (Affine.Point.some (p k).1 (p k).2 (hp k)) (hp_mem k)
    obtain ⟨D, n, hD_ne, hD_le, hn_le, ha₁, ha₂, ha₃, ha₄, ha₆⟩ :=
      cramer_five_points_weierstrass W hB p hp hp_H hdet
    obtain ⟨A, B_min, C_tot, hΔ, hmin, hC_tot, hJ_le, hP_nh⟩ :=
      scalingMinimal_from_bounded_coeffs W hB hD_ne hD_le hn_le ha₁ ha₂ ha₃ ha₄ ha₆
    let E_min := shortWeierstrass A B_min
    letI : E_min.IsElliptic := shortWeierstrass_isElliptic hΔ
    let eqv : W.toAffine.Point ≃+ E_min.toAffine.Point :=
      (varChangePointEquiv W C_tot).trans (by rw [hC_tot])
    let J : ℝ := logCurveHeight A B_min
    have hJ_ge_log2 : Real.log 2 ≤ J := by
      dsimp only [J, logCurveHeight]
      exact Real.log_le_log (by norm_num) (le_max_right _ _)
    have hJ_pos : 0 < J := hlog2_pos.trans_le hJ_ge_log2
    let L : ℝ := 1 + Real.log B
    have hL_ge1 : 1 ≤ L := by
      dsimp only [L]
      linarith [Real.log_nonneg hB]
    let S_min : Finset E_min.toAffine.Point := s.image eqv
    have hS_card : S_min.card = s.card := Finset.card_image_of_injective s eqv.injective
    let R : ℝ := C_R * L
    have hR_pos : 0 < R := by dsimp only [R]; positivity
    have hS_height : ∀ Q ∈ S_min, ellipticCanonicalHeight E_min Q ≤ R := by
      intro Q hQ
      obtain ⟨P, hPs, rfl⟩ := Finset.mem_image.mp hQ
      have hnh_eq : (eqv P).naiveHeight = (varChangePointEquiv W C_tot P).naiveHeight :=
        naiveHeight_curve_eq hC_tot (varChangePointEquiv W C_tot P)
      have hnh_le : (eqv P).naiveHeight ≤ C_J * L := hnh_eq ▸ hP_nh P (hs P hPs)
      have hdiff_Q := (abs_le.mp (h_diff A B_min hΔ (eqv P))).2
      dsimp only [R, C_R]
      nlinarith [hC_diff_pos]
    obtain ⟨hFG, hrank_E⟩ := h_rank_all E_min
    haveI : AddGroup.FG E_min.toAffine.Point := hFG
    obtain ⟨_, hch0, hchnn, hchpara, _⟩ := ellipticCanonicalHeight_properties E_min
    have hpack := mordell_weil_canonicalHeight_card_bound
      hch0 hchnn hchpara (mul_pos hc_lang_pos hJ_pos) hR_pos.le
      (h_lang A B_min hΔ hmin) (h_tors A B_min hΔ) S_min hS_height
    -- Bound log(ellipticConductorRadical E_min) ≤ 7 + J:
    have hcond_le : (ellipticConductorRadical E_min : ℝ) ≤ 496 * Real.exp J := by
      have hnat := ellipticConductorRadical_shortWeierstrass_le hΔ
      have hcast : (ellipticConductorRadical E_min : ℝ) ≤ 16 * |(negCubicDiscr A B_min : ℝ)| := by
        have hnatR : ((negCubicDiscr A B_min).natAbs : ℝ) = |(negCubicDiscr A B_min : ℝ)| := by
          simp
        have h1 : ((16 * (negCubicDiscr A B_min).natAbs : ℕ) : ℝ) =
            16 * |(negCubicDiscr A B_min : ℝ)| := by
          push_cast
          rw [hnatR]
        calc (ellipticConductorRadical E_min : ℝ)
            ≤ ((16 * (negCubicDiscr A B_min).natAbs : ℕ) : ℝ) := by exact_mod_cast hnat
          _ = 16 * |(negCubicDiscr A B_min : ℝ)| := h1
      have hexpJ : max (max (|(A : ℝ)| ^ 3) ((B_min : ℝ) ^ 2)) 2 = Real.exp J := by
        dsimp only [J, logCurveHeight]
        simpa using (Real.exp_log (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_right _ _))).symm
      have hA3_exp : |(A : ℝ)| ^ 3 ≤ Real.exp J := by
        rw [← hexpJ]
        exact (le_max_left _ _).trans (le_max_left _ _)
      have hB2_exp : (B_min : ℝ) ^ 2 ≤ Real.exp J := by
        rw [← hexpJ]
        exact (le_max_right _ _).trans (le_max_left _ _)
      have hdiscr_le : |(negCubicDiscr A B_min : ℝ)| ≤ 31 * Real.exp J := by
        dsimp only [negCubicDiscr]; push_cast
        calc |4 * (A : ℝ) ^ 3 + 27 * (B_min : ℝ) ^ 2|
            ≤ |4 * (A : ℝ) ^ 3| + |27 * (B_min : ℝ) ^ 2| := abs_add_le _ _
          _ = 4 * |(A : ℝ)| ^ 3 + 27 * (B_min : ℝ) ^ 2 := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
                abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 27), abs_pow,
                abs_of_nonneg (sq_nonneg (B_min : ℝ))]
          _ ≤ 4 * Real.exp J + 27 * Real.exp J := by linarith
          _ = 31 * Real.exp J := by ring
      linarith
    have hlog_cond : Real.log (ellipticConductorRadical E_min : ℝ) ≤ 7 + J := by
      have hpos_cond : (0 : ℝ) < (ellipticConductorRadical E_min : ℝ) := by
        exact_mod_cast ellipticConductorRadical_pos E_min
      have hlog496 : Real.log 496 ≤ 7 := by
        have he14 : (5 / 4 : ℝ) ≤ Real.exp (1 / 4) := by
          have := Real.add_one_le_exp (1 / 4); linarith
        have hp28 : (5 / 4 : ℝ) ^ 28 ≤ (Real.exp (1 / 4)) ^ 28 :=
          pow_le_pow_left₀ (by norm_num) he14 28
        rw [← Real.exp_nat_mul] at hp28
        have hmul28 : (28 : ℕ) * (1 / 4 : ℝ) = 7 := by norm_num
        rw [hmul28] at hp28
        have h496_le : (496 : ℝ) ≤ (5 / 4 : ℝ) ^ 28 := by norm_num
        exact (Real.log_le_iff_le_exp (by norm_num)).mpr (h496_le.trans hp28)
      calc Real.log (ellipticConductorRadical E_min : ℝ)
          ≤ Real.log (496 * Real.exp J) := Real.log_le_log hpos_cond hcond_le
        _ = Real.log 496 + Real.log (Real.exp J) :=
            Real.log_mul (by norm_num) (Real.exp_pos J).ne'
        _ = Real.log 496 + J := by rw [Real.log_exp]
        _ ≤ 7 + J := by linarith
    let r_nat : ℕ := Module.finrank ℤ E_min.toAffine.Point
    have hr_le : (r_nat : ℝ) ≤ η * J + (7 * η + C_rank) := by
      dsimp only [r_nat]
      linarith [mul_le_mul_of_nonneg_left hlog_cond hη_pos.le]
    let base : ℝ := 1 + 2 * Real.sqrt (R / (c_lang * J) + 1)
    have hbase_ge1 : 1 ≤ base := by
      dsimp only [base]
      have : 0 ≤ Real.sqrt (R / (c_lang * J) + 1) := Real.sqrt_nonneg _
      linarith
    have hlog_base : Real.log base ≤ 2 + Real.sqrt (R / (c_lang * J) + 1) :=
      log_one_add_two_sqrt_le _ (by positivity)
    -- Bound 1 (J-dependent term η * J * log base ≤ (ε / 2) * L):
    have hterm1 : η * J * Real.log base ≤ (ε / 2) * L := by
      have hJ_sqrt : J * Real.sqrt (R / (c_lang * J) + 1) ≤
          Real.sqrt (C_J * C_R / c_lang + C_J ^ 2) * L := by
        have h1 : J * Real.sqrt (R / (c_lang * J) + 1) =
            Real.sqrt (J ^ 2 * (R / (c_lang * J) + 1)) := by
          rw [Real.sqrt_mul (sq_nonneg J), Real.sqrt_sq hJ_pos.le]
        have h2 : J ^ 2 * (R / (c_lang * J) + 1) = J * R / c_lang + J ^ 2 := by
          field_simp [hc_lang_pos.ne', hJ_pos.ne']
        have h3 : J * R / c_lang + J ^ 2 ≤ (C_J * C_R / c_lang + C_J ^ 2) * L ^ 2 := by
          have hJR : J * R ≤ (C_J * L) * (C_R * L) :=
            mul_le_mul hJ_le le_rfl hR_pos.le (by positivity)
          have hJR_div : J * R / c_lang ≤ (C_J * C_R / c_lang) * L ^ 2 := by
            calc J * R / c_lang ≤ ((C_J * L) * (C_R * L)) / c_lang :=
                  div_le_div_of_nonneg_right hJR hc_lang_pos.le
              _ = (C_J * C_R / c_lang) * L ^ 2 := by ring
          have hJ2 : J ^ 2 ≤ C_J ^ 2 * L ^ 2 := by
            calc J ^ 2 ≤ (C_J * L) ^ 2 := pow_le_pow_left₀ hJ_pos.le hJ_le 2
              _ = C_J ^ 2 * L ^ 2 := by ring
          linarith
        rw [h1, h2]
        calc Real.sqrt (J * R / c_lang + J ^ 2)
            ≤ Real.sqrt ((C_J * C_R / c_lang + C_J ^ 2) * L ^ 2) := Real.sqrt_le_sqrt h3
          _ = Real.sqrt (C_J * C_R / c_lang + C_J ^ 2) * L := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      have hJ_log : J * Real.log base ≤ K₁ * L := by
        calc J * Real.log base
            ≤ J * (2 + Real.sqrt (R / (c_lang * J) + 1)) :=
              mul_le_mul_of_nonneg_left hlog_base hJ_pos.le
          _ = 2 * J + J * Real.sqrt (R / (c_lang * J) + 1) := by ring
          _ ≤ 2 * (C_J * L) + Real.sqrt (C_J * C_R / c_lang + C_J ^ 2) * L :=
              add_le_add (by linarith) hJ_sqrt
          _ = K₁ * L := by dsimp only [K₁]; ring
      calc η * J * Real.log base = η * (J * Real.log base) := by ring
        _ ≤ η * (K₁ * L) := mul_le_mul_of_nonneg_left hJ_log hη_pos.le
        _ = (ε / 2) * L := by dsimp only [η]; field_simp [hK₁_pos.ne']
    -- Bound 2 (J-independent term (7 * η + C_rank) * log base):
    have hterm2 : (7 * η + C_rank) * Real.log base ≤
        2 * (7 * η + C_rank) + (ε / 2) * L + M_const ^ 2 / (2 * ε) := by
      have hu_le : R / (c_lang * J) + 1 ≤ K₂ * L := by
        have hdiv : R / (c_lang * J) ≤ R / (c_lang * Real.log 2) :=
          div_le_div_of_nonneg_left hR_pos.le (mul_pos hc_lang_pos hlog2_pos)
            (mul_le_mul_of_nonneg_left hJ_ge_log2 hc_lang_pos.le)
        dsimp only [R, K₂] at hdiv ⊢
        have : C_R * L / (c_lang * Real.log 2) + 1 ≤
            (C_R / (c_lang * Real.log 2) + 1) * L := by
          have hrew : C_R * L / (c_lang * Real.log 2) =
              (C_R / (c_lang * Real.log 2)) * L := by ring
          linarith
        linarith
      have hsqrt_le : Real.sqrt (R / (c_lang * J) + 1) ≤ Real.sqrt K₂ * Real.sqrt L := by
        calc Real.sqrt (R / (c_lang * J) + 1)
            ≤ Real.sqrt (K₂ * L) := Real.sqrt_le_sqrt hu_le
          _ = Real.sqrt K₂ * Real.sqrt L := Real.sqrt_mul hK₂_pos.le L
      have hamgm : M_const * Real.sqrt L ≤ (ε / 2) * L + M_const ^ 2 / (2 * ε) := by
        have hsq : 0 ≤ (ε * Real.sqrt L - M_const) ^ 2 := sq_nonneg _
        have hsqL : (Real.sqrt L) ^ 2 = L := Real.sq_sqrt (by positivity)
        have hexp_sq : (ε * Real.sqrt L - M_const) ^ 2 =
            ε ^ 2 * L - 2 * ε * (M_const * Real.sqrt L) + M_const ^ 2 := by
          calc (ε * Real.sqrt L - M_const) ^ 2
              = ε ^ 2 * (Real.sqrt L) ^ 2 - 2 * ε * (M_const * Real.sqrt L) + M_const ^ 2 := by ring
            _ = ε ^ 2 * L - 2 * ε * (M_const * Real.sqrt L) + M_const ^ 2 := by rw [hsqL]
        rw [hexp_sq] at hsq
        have hmul_eps : (2 * ε) * (M_const * Real.sqrt L) ≤
            (2 * ε) * ((ε / 2) * L + M_const ^ 2 / (2 * ε)) := by
          have hrhs : (2 * ε) * ((ε / 2) * L + M_const ^ 2 / (2 * ε)) =
              ε ^ 2 * L + M_const ^ 2 := by
            field_simp [hε.ne']
          linarith
        exact le_of_mul_le_mul_left hmul_eps (by positivity)
      have hc_nn : 0 ≤ 7 * η + C_rank := by positivity
      calc (7 * η + C_rank) * Real.log base
          ≤ (7 * η + C_rank) * (2 + Real.sqrt (R / (c_lang * J) + 1)) :=
            mul_le_mul_of_nonneg_left hlog_base hc_nn
        _ ≤ (7 * η + C_rank) * (2 + Real.sqrt K₂ * Real.sqrt L) :=
            mul_le_mul_of_nonneg_left (by linarith) hc_nn
        _ = 2 * (7 * η + C_rank) + M_const * Real.sqrt L := by dsimp only [M_const]; ring
        _ ≤ 2 * (7 * η + C_rank) + ((ε / 2) * L + M_const ^ 2 / (2 * ε)) := by linarith
        _ = 2 * (7 * η + C_rank) + (ε / 2) * L + M_const ^ 2 / (2 * ε) := by ring
    have hlog_pow : (r_nat : ℝ) * Real.log base ≤ C_exp + ε * Real.log B := by
      have hlog_nn : 0 ≤ Real.log base := Real.log_nonneg hbase_ge1
      calc (r_nat : ℝ) * Real.log base
          ≤ (η * J + (7 * η + C_rank)) * Real.log base :=
            mul_le_mul_of_nonneg_right hr_le hlog_nn
        _ = η * J * Real.log base + (7 * η + C_rank) * Real.log base := by ring
        _ ≤ (ε / 2) * L + (2 * (7 * η + C_rank) + (ε / 2) * L + M_const ^ 2 / (2 * ε)) :=
            add_le_add hterm1 hterm2
        _ = C_exp + ε * Real.log B := by dsimp only [C_exp, L]; ring
    have hpow_le : base ^ r_nat ≤ Real.exp C_exp * B ^ ε := by
      have hbase_pos : 0 < base := zero_lt_one.trans_le hbase_ge1
      have h1 : base ^ r_nat = Real.exp ((r_nat : ℝ) * Real.log base) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hbase_pos, mul_comm]
      rw [h1]
      calc Real.exp ((r_nat : ℝ) * Real.log base)
          ≤ Real.exp (C_exp + ε * Real.log B) := Real.exp_le_exp.mpr hlog_pow
        _ = Real.exp C_exp * Real.exp (Real.log B * ε) := by rw [Real.exp_add, mul_comm ε]
        _ = Real.exp C_exp * B ^ ε := by rw [← Real.rpow_def_of_pos hB_pos]
    rw [← hS_card]
    calc (S_min.card : ℝ) ≤ (N₀ : ℝ) * base ^ r_nat := hpack
      _ ≤ (N₀ : ℝ) * (Real.exp C_exp * B ^ ε) :=
          mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)
      _ = ((N₀ : ℝ) * Real.exp C_exp) * B ^ ε := by ring
      _ ≤ C * B ^ ε := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end TruthMines.Results.PlaneCubicCampana.WeierstrassFibre

end
