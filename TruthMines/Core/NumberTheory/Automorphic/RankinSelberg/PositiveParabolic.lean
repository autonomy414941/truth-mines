/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.LocalCongruence
public import TruthMines.Core.NumberTheory.Automorphic.LocalIntegralDeterminant
public import TruthMines.Core.NumberTheory.Automorphic.ParabolicPattern
import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.GLMeasureBridge

/-!
# Positive matrix translations for the actual finite-place radicals
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

open Matrix Metric Filter NumberField Topology
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)

local notation "Fv" => Place.Completion (Place.fin v)

/-- A sufficiently small entrywise neighborhood of the identity consists
of genuine integral matrix units. This uses the same open matrix chart as
the finite-place Godement--Jacquet measure. -/
theorem exists_integralUnit_of_entrywise_close (m : ℕ) :
    ∃ r : ℝ, 0 < r ∧
      ∀ D : Matrix (Fin m) (Fin m) Fv, (∀ i j, ‖(D - 1) i j‖ ≤ r) →
        ∃ d : FinitePlaceGL m v, d ∈ finitePlaceIntegralSubgroup m v ∧ d.val = D := by
  let f : FinitePlaceGL m v → Fin m → Fin m → Fv := fun g => g.val
  let S : Set (Fin m → Fin m → Fv) := f '' (finitePlaceIntegralSubgroup m v : Set (FinitePlaceGL m v))
  have hS : IsOpen S := (GodementJacquet.matrixVal_isOpenEmbedding v m).isOpenMap _
    (finitePlaceIntegralSubgroup_isOpen m v)
  have h1 : f 1 ∈ S := ⟨1, (finitePlaceIntegralSubgroup m v).one_mem, rfl⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hS.mem_nhds h1)
  refine ⟨δ / 2, by positivity, fun D hD => ?_⟩
  let d : Fin m → Fin m → Fv := fun i j => D i j
  have hb : d ∈ Metric.ball (f 1) δ := by
    change dist d (f 1) < δ
    refine (dist_pi_lt_iff hδ).2 fun i => (dist_pi_lt_iff hδ).2 fun j => ?_
    change dist (D i j) ((1 : Matrix (Fin m) (Fin m) Fv) i j) < δ
    rw [dist_eq_norm]
    exact (hD i j).trans_lt (half_lt_self hδ)
  exact hball hb


/-- Positive diagonal associated with the standard maximal cut. When the
scalar is the uniformizer, this specializes to the existing minuscule
diagonal for the first block of coordinates. -/
noncomputable def maximalParabolicDiagonal {n : ℕ} (p : ℕ) (a : Fvˣ) :
    FinitePlaceGL n v :=
  Gn.diag fun i : Fin n => if i.val < p then a else 1

/-- Inverse conjugation by a contracting block diagonal preserves the
principal level on the lower-block triangular side. -/
theorem maximalParabolicDiagonal_inv_conj_mem_level {n p : ℕ}
    {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (a : Fvˣ) (ha : ‖a.val‖ ≤ 1)
    {g : FinitePlaceGL n v} (hg : g ∈ finitePlacePrincipalCongruence v hr)
    (hzero : ∀ i j : Fin n, i.val < p → p ≤ j.val → g.val i j = 0) :
    (maximalParabolicDiagonal v p a)⁻¹ * g * maximalParabolicDiagonal v p a ∈
      finitePlacePrincipalCongruence v hr := by
  obtain ⟨hgK, hgr⟩ := (mem_finitePlacePrincipalCongruence v hr g).1 hg
  let d : Fin n → Fvˣ := fun i => if i.val < p then a else 1
  let t := maximalParabolicDiagonal (n := n) v p a
  let y := t⁻¹ * g * t
  have hy (i j : Fin n) :
      y.val i j = ((d i)⁻¹ / (d j)⁻¹).val * g.val i j := by
    simpa only [y, t, maximalParabolicDiagonal, d, Pi.inv_apply, map_inv, inv_inv] using
      (Gn.diag_conj d⁻¹ g i j)
  have hnorm (i j : Fin n) : ‖(y.val - 1) i j‖ ≤ r := by
    rw [Matrix.sub_apply, hy]
    by_cases hi : i.val < p <;> by_cases hj : j.val < p
    · simpa [d, hi, hj, Matrix.sub_apply] using hgr i j
    · have hne : i ≠ j := fun e => hj (e ▸ hi)
      simp [d, hi, hj, hzero i j hi (Nat.le_of_not_gt hj), Matrix.one_apply_ne hne, hr.le]
    · have hne : i ≠ j := fun e => hi (e.symm ▸ hj)
      simp only [d, ite_eq_right hi, ite_eq_left hj, inv_one, one_div, inv_inv, Matrix.one_apply_ne hne,
        sub_zero, norm_mul]
      have hgij : ‖g.val i j‖ ≤ r := by
        simpa only [Matrix.sub_apply, Matrix.one_apply_ne hne, sub_zero] using hgr i j
      simpa only [one_mul] using (mul_le_mul_of_nonneg_right ha
        (norm_nonneg (g.val i j))).trans (by simpa only [one_mul] using hgij)
    · simpa [d, hi, hj, Matrix.sub_apply] using hgr i j
  refine (mem_finitePlacePrincipalCongruence v hr y).2 ⟨?_, hnorm⟩
  apply mem_finitePlaceIntegralSubgroup_of_norm_det_eq_one v
  · intro i j
    have hδ : ‖(1 : Matrix (Fin n) (Fin n) Fv) i j‖ ≤ 1 := by
      by_cases e : i = j <;> simp [Matrix.one_apply, e]
    have h := (IsUltrametricDist.norm_add_le_max
      ((y.val - 1) i j) ((1 : Matrix (Fin n) (Fin n) Fv) i j)).trans
        (max_le ((hnorm i j).trans hr₁) hδ)
    simpa only [Matrix.sub_apply, sub_add_cancel] using h
  · have hdet : Matrix.GeneralLinearGroup.det y = Matrix.GeneralLinearGroup.det g := by
      simp [y, map_mul, mul_assoc, mul_left_comm]
    change ‖(Matrix.GeneralLinearGroup.det y : Fv)‖ = 1
    rw [hdet]
    exact finitePlaceIntegralSubgroup_norm_det v hgK

section SplitMatrix

variable {R : Type*} [CommRing R] {ι κ : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private def upperBlockUnit (B : Matrix ι κ R) : (Matrix (ι ⊕ κ) (ι ⊕ κ) R)ˣ :=
  ⟨Matrix.fromBlocks 1 B 0 1, Matrix.fromBlocks 1 (-B) 0 1,
    by rw [Matrix.fromBlocks_multiply]; simp,
    by rw [Matrix.fromBlocks_multiply]; simp⟩

/-- Left multiplication by the actual upper block-unit inverse
eliminates the entire upper-right block using the lower-right unit. -/
private theorem inverse_upperBlockUnit_mul
    (A : Matrix ι ι R) (B : Matrix ι κ R) (C : Matrix κ ι R)
    (D : (Matrix κ κ R)ˣ) :
    (upperBlockUnit (B * D⁻¹.val))⁻¹.val * Matrix.fromBlocks A B C D.val =
      Matrix.fromBlocks (A - (B * D⁻¹.val) * C) 0 C D.val := by
  change Matrix.fromBlocks 1 (-(B * D⁻¹.val)) 0 1 * _ = _
  rw [Matrix.fromBlocks_multiply]
  simp [sub_eq_add_neg]

end SplitMatrix



section Borel

private theorem upperBorel_zero {n : ℕ} (b : upperBorel (F := Fv) n)
    {i j : Fin n} (h : j < i) : b.val.val i j = 0 := by
  have hb := b.property
  change b.val ∈ (Matrix.blockTriangularSubsemiring Fv (id : Fin n → Fin n)).toSubmonoid.units at hb
  rw [Submonoid.mem_units_iff] at hb
  exact hb.1 h

private theorem crossBlock_mul_left {n p : ℕ} (b : upperBorel (F := Fv) n)
    (X : Matrix (Fin n) (Fin n) Fv)
    (hX : ∀ i j : Fin n, ¬(maximalParabolicPattern n p).lt i j → X i j = 0)
    (i j : Fin n) (hij : ¬(maximalParabolicPattern n p).lt i j) :
    (b.val.val * X) i j = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : k < i
  · rw [upperBorel_zero v b hk, zero_mul]
  · have hki : i.val ≤ k.val := le_of_not_gt hk
    have hkj : ¬(maximalParabolicPattern n p).lt k j :=
      fun h => hij ((maximalParabolicPattern_lt _ _).2
        ⟨hki.trans_lt ((maximalParabolicPattern_lt _ _).1 h).1,
          ((maximalParabolicPattern_lt _ _).1 h).2⟩)
    rw [hX k j hkj, mul_zero]

private theorem crossBlock_mul_right {n p : ℕ} (b : upperBorel (F := Fv) n)
    (X : Matrix (Fin n) (Fin n) Fv)
    (hX : ∀ i j : Fin n, ¬(maximalParabolicPattern n p).lt i j → X i j = 0)
    (i j : Fin n) (hij : ¬(maximalParabolicPattern n p).lt i j) :
    (X * b.val.val) i j = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : j < k
  · rw [upperBorel_zero v b hk, mul_zero]
  · have hkj : k.val ≤ j.val := le_of_not_gt hk
    have hik : ¬(maximalParabolicPattern n p).lt i k :=
      fun h => hij ((maximalParabolicPattern_lt _ _).2
        ⟨((maximalParabolicPattern_lt _ _).1 h).1,
          ((maximalParabolicPattern_lt _ _).1 h).2.trans hkj⟩)
    rw [hX i k hik, zero_mul]

/-- The existing upper Borel normalizes the maximal-parabolic radical. -/
theorem upperBorel_conj_mem_maximalParabolicRadical {n p : ℕ}
    (b : upperBorel (F := Fv) n) (u : (maximalParabolicPattern n p).grp Fv) :
    b.val * u.val * b.val⁻¹ ∈ (maximalParabolicPattern n p).grp Fv := by
  intro i j hij
  have h : ((b.val * u.val * b.val⁻¹).val - 1) =
      (b.val.val * (u.val.val - 1)) * b.val⁻¹.val := by
    rw [Units.val_mul, Units.val_mul, mul_sub, mul_one, sub_mul, b.val.mul_inv]
  have hz := crossBlock_mul_right v b⁻¹ _ (fun i j h =>
    crossBlock_mul_left v b _ (fun a c hac => sub_eq_zero.mpr (u.property hac)) i j h) i j hij
  apply sub_eq_zero.mp
  change ((b.val * u.val * b.val⁻¹).val - 1) i j = 0
  rw [h]
  exact hz

/-- The positive diagonal is central modulo the same radical on the
upper Borel, so ordinary Iwasawa suffices for the generation step. -/
theorem maximalParabolicDiagonal_mul_borel_mod_radical {n p : ℕ} (a : Fvˣ)
    (b : upperBorel (F := Fv) n) :
    ∃ u : (maximalParabolicPattern n p).grp Fv,
      maximalParabolicDiagonal v p a * b.val = u.val * b.val * maximalParabolicDiagonal v p a := by
  let t := maximalParabolicDiagonal (n := n) v p a
  let D := (t * b.val * t⁻¹).val - b.val.val
  have hD (i j : Fin n) (h : ¬(maximalParabolicPattern n p).lt i j) : D i j = 0 := by
    change ((Gn.diag (fun i : Fin n => if i.val < p then a else 1) * b.val *
      (Gn.diag (fun i : Fin n => if i.val < p then a else 1))⁻¹).val -
        b.val.val) i j = 0
    rw [Matrix.sub_apply, Gn.diag_conj]
    by_cases hi : i.val < p <;> by_cases hj : j.val < p
    · simp [hi, hj]
    · exact (h ((maximalParabolicPattern_lt _ _).2 ⟨hi, Nat.le_of_not_gt hj⟩)).elim
    · have hji : j < i := Fin.lt_def.mpr (hj.trans_le (Nat.le_of_not_gt hi))
      simp [upperBorel_zero v b hji]
    · simp [hi, hj]
  let c := t * b.val * t⁻¹ * b.val⁻¹
  have hc : c ∈ (maximalParabolicPattern n p).grp Fv := by
    intro i j hij
    apply sub_eq_zero.mp
    change (c.val - 1) i j = 0
    have he : c.val - 1 = D * b.val⁻¹.val := by
      dsimp only [D, c]
      rw [Units.val_mul, sub_mul, b.val.mul_inv]
    rw [he]
    exact crossBlock_mul_right v b⁻¹ D hD i j hij
  exact ⟨⟨c, hc⟩, by simp [c, t, mul_assoc]⟩

end Borel

section LocalSplit

private abbrev splitReindex (p q : ℕ) :
    Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) Fv ≃+*
      Matrix (Fin (p + q)) (Fin (p + q)) Fv :=
  Matrix.reindexRingEquiv Fv finSumFinEquiv

private theorem split_one {p q : ℕ} (i j : Fin p ⊕ Fin q) :
    (1 : Matrix (Fin (p + q)) (Fin (p + q)) Fv)
      (finSumFinEquiv i) (finSumFinEquiv j) =
      (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) Fv) i j := by
  simp [Matrix.one_apply]

private theorem split_pattern {p q : ℕ} (i j : Fin p ⊕ Fin q) :
    (maximalParabolicPattern (p + q) p).lt (finSumFinEquiv i) (finSumFinEquiv j) ↔
      ∃ a : Fin p, ∃ b : Fin q, i = Sum.inl a ∧ j = Sum.inr b := by
  rw [maximalParabolicPattern_lt]
  cases i <;> cases j <;> simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]

private def splitUpper (p q : ℕ) (X : Matrix (Fin p) (Fin q) Fv) :
    FinitePlaceGL (p + q) v :=
  Units.map (splitReindex v p q).toMonoidHom (upperBlockUnit X)

private theorem splitUpper_entry {p q : ℕ} (X : Matrix (Fin p) (Fin q) Fv)
    (i j : Fin p ⊕ Fin q) :
    (splitUpper v p q X).val (finSumFinEquiv i) (finSumFinEquiv j) =
      (Matrix.fromBlocks 1 X 0 1) i j := by
  change (upperBlockUnit X).val (finSumFinEquiv.symm (finSumFinEquiv i))
    (finSumFinEquiv.symm (finSumFinEquiv j)) = _
  simp only [Equiv.symm_apply_apply, upperBlockUnit]

private theorem splitUpper_radical {p q : ℕ} (X : Matrix (Fin p) (Fin q) Fv) :
    splitUpper v p q X ∈ (maximalParabolicPattern (p + q) p).grp Fv := by
  intro i j hij
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rw [splitUpper_entry, split_one]
  rw [split_pattern] at hij
  cases i <;> cases j <;> simp [Matrix.one_apply] at hij ⊢

private theorem splitUpper_mem_level {p q : ℕ} (X : Matrix (Fin p) (Fin q) Fv)
    {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hX : ∀ i j, ‖X i j‖ ≤ r) :
    splitUpper v p q X ∈ finitePlacePrincipalCongruence v hr := by
  let u := splitUpper v p q X
  have hu : u ∈ (maximalParabolicPattern (p + q) p).grp Fv := splitUpper_radical v X
  have hε (i j : Fin (p + q)) : ‖(u.val - 1) i j‖ ≤ r := by
    by_cases h : (maximalParabolicPattern (p + q) p).lt i j
    · obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
      obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
      obtain ⟨a, b, rfl, rfl⟩ := (split_pattern _ _).1 h
      rw [Matrix.sub_apply, splitUpper_entry, split_one]
      simpa [Matrix.one_apply] using hX a b
    · change ‖u.val i j - (1 : Matrix (Fin (p + q)) (Fin (p + q)) Fv) i j‖ ≤ r
      simp [hu h, hr.le]
  refine (mem_finitePlacePrincipalCongruence v hr u).2 ⟨?_, hε⟩
  apply mem_finitePlaceIntegralSubgroup_of_norm_det_eq_one v
  · intro i j
    have hδ : ‖(1 : Matrix (Fin (p + q)) (Fin (p + q)) Fv) i j‖ ≤ 1 := by
      by_cases e : i = j <;> simp [Matrix.one_apply, e]
    have h := (IsUltrametricDist.norm_add_le_max ((u.val - 1) i j)
      ((1 : Matrix (Fin (p + q)) (Fin (p + q)) Fv) i j)).trans
        (max_le ((hε i j).trans hr₁) hδ)
    simpa only [Matrix.sub_apply, sub_add_cancel] using h
  · have hdet : u.val.det = 1 := Pattern.Fits.det hu
    rw [hdet, norm_one]

/-- At every sufficiently small level, one member of the compact radical
eliminates the upper-right block without leaving that level. -/
theorem exists_splitUpper_eliminating (p q : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {r : ℝ} (hr : 0 < r), r ≤ min ε 1 →
      ∀ (g : FinitePlaceGL (p + q) v), g ∈ finitePlacePrincipalCongruence v hr →
        ∃ u : (maximalParabolicPattern (p + q) p).grp Fv,
          u.val ∈ finitePlacePrincipalCongruence v hr ∧
          ∀ i j : Fin (p + q), i.val < p → p ≤ j.val → (u.val⁻¹ * g).val i j = 0 := by
  obtain ⟨ε, hε, hsmall⟩ := exists_integralUnit_of_entrywise_close v q
  refine ⟨ε, hε, fun {r} hr hrmin g hg => ?_⟩
  have hrε := hrmin.trans (min_le_left _ _)
  have hrone := hrmin.trans (min_le_right _ _)
  let e : Fin p ⊕ Fin q ≃ Fin (p + q) := finSumFinEquiv
  let E := (splitReindex v p q).symm
  let Gs : (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) Fv)ˣ :=
    Units.map E.toMonoidHom g
  let A := Gs.val.toBlocks₁₁
  let B := Gs.val.toBlocks₁₂
  let C := Gs.val.toBlocks₂₁
  let D := Gs.val.toBlocks₂₂
  have hgr := ((mem_finitePlacePrincipalCongruence v hr g).1 hg).2
  have hb (a : Fin p) (b : Fin q) : ‖B a b‖ ≤ r := by
    have h := hgr (e (Sum.inl a)) (e (Sum.inr b))
    change ‖B a b - (1 : Matrix (Fin (p + q)) (Fin (p + q)) Fv)
      (e (Sum.inl a)) (e (Sum.inr b))‖ ≤ r at h
    have hδ : (1 : Matrix (Fin (p + q)) (Fin (p + q)) Fv)
        (e (Sum.inl a)) (e (Sum.inr b)) = 0 :=
      (split_one v (Sum.inl a) (Sum.inr b)).trans (Matrix.one_apply_ne (by simp))
    rwa [hδ, sub_zero] at h
  have hd (a b : Fin q) : ‖(D - 1) a b‖ ≤ ε := by
    have h := hgr (e (Sum.inr a)) (e (Sum.inr b))
    change ‖D a b - (1 : Matrix (Fin (p + q)) (Fin (p + q)) Fv)
      (e (Sum.inr a)) (e (Sum.inr b))‖ ≤ r at h
    have h' : ‖(D - 1) a b‖ ≤ r := by
      simpa [e, split_one, Matrix.sub_apply, Matrix.one_apply] using h
    exact h'.trans hrε
  obtain ⟨d, hdK, hdD⟩ := hsmall D hd
  let X := B * d⁻¹.val
  have hX (i : Fin p) (j : Fin q) : ‖X i j‖ ≤ r :=
    (finitePlace_norm_matrixMul_entry_le v hr.le zero_le_one hb
      (finitePlaceIntegralEntryNorm v ((finitePlaceIntegralSubgroup q v).inv_mem hdK)) i j).trans
      (by rw [mul_one])
  let z : (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) Fv)ˣ := upperBlockUnit X
  let u := splitUpper v p q X
  refine ⟨⟨u, splitUpper_radical v X⟩, splitUpper_mem_level v X hr hrone hX, ?_⟩
  have hGs : Gs.val = Matrix.fromBlocks A B C d.val := by
    rw [hdD]
    exact (Matrix.fromBlocks_toBlocks Gs.val).symm
  have hu : Units.map E.toMonoidHom u = z := by
    apply Units.ext
    change E ((splitReindex v p q) z.val) = z.val
    exact (splitReindex v p q).symm_apply_apply z.val
  intro i j hi hj
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  have hpatt : (maximalParabolicPattern (p + q) p).lt (e i) (e j) :=
    (maximalParabolicPattern_lt _ _).2 ⟨hi, hj⟩
  obtain ⟨i, j, rfl, rfl⟩ := (split_pattern _ _).1 hpatt
  calc
    _ = (Units.map E.toMonoidHom (u⁻¹ * g)).val (Sum.inl i) (Sum.inr j) := rfl
    _ = (z⁻¹.val * Gs.val) (Sum.inl i) (Sum.inr j) := by rw [map_mul, map_inv, hu]; rfl
    _ = 0 := by
      rw [hGs]
      exact congrArg (fun M : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) Fv =>
        M (Sum.inl i) (Sum.inr j)) (inverse_upperBlockUnit_mul A B C d)

/-- Genuine positive double-coset factorization on a cofinal system of
compact open principal levels. -/
theorem exists_maximalParabolic_positive_factorization (p q : ℕ) (a : Fvˣ) (ha : ‖a.val‖ ≤ 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {r : ℝ} (hr : 0 < r), r ≤ min ε 1 →
      ∀ j : finitePlacePrincipalCongruence (n := p + q) v hr,
        ∃ u : (maximalParabolicPattern (p + q) p).grp Fv,
          ∃ k : finitePlacePrincipalCongruence (n := p + q) v hr,
            j.val * maximalParabolicDiagonal v p a = u.val * maximalParabolicDiagonal v p a * k.val := by
  obtain ⟨ε, hε, hf⟩ := exists_splitUpper_eliminating v p q
  refine ⟨ε, hε, fun {r} hr hrε j => ?_⟩
  obtain ⟨u, hu, hzero⟩ := hf hr hrε j.val j.property
  let J := finitePlacePrincipalCongruence (n := p + q) v hr
  let t := maximalParabolicDiagonal (n := p + q) v p a
  have hj : u.val⁻¹ * j.val ∈ J := J.mul_mem (J.inv_mem hu) j.property
  have hk := maximalParabolicDiagonal_inv_conj_mem_level v hr
    (hrε.trans (min_le_right _ _)) a ha hj hzero
  exact ⟨u, ⟨t⁻¹ * (u.val⁻¹ * j.val) * t, hk⟩, by simp [t, mul_assoc]⟩

end LocalSplit

end TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
