module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import TruthMines.Core.LinearAlgebra.ArcMatrix.NormalRationalCurves
public import TruthMines.Results.ArcMatrixKernelRigidity.ChowdhuryMatrix

/-!
# Universal Subfield-Arc Left Kernel for Chowdhury's Matrix `M_v^{↑e}`

This module proves a universal algebraic obstruction for Chowdhury's arc matrix `M_v^{↑e}` over
arbitrary extension fields of an odd finite field `F`:

- `subfield_arc_chowdhury_kernel`: let `F` be any finite field of odd cardinality `q`, let
  `φ : F →+* K` be any field homomorphism, and let `v : Fin m → Fin (r + 2) → F` be any `m`-arc
  in `PG(r + 1, F)` (`r + 2 ≤ m`). For any positive even integer `a` (`2 ≤ a`, `Even a`) and any
  `e : ℕ` satisfying `a * (m - r - 1) = (a - 1) * q + 1 + e`, the all-nonzero vector
  `y C = ((∏ u ∈ Finset.univ \ C, detRow (φ ∘ v) u C)⁻¹) ^ a`
  lies in `InChowdhuryLeftKernel (φ ∘ v) e y`.
- `subfield_arc_chowdhury_kernel_sq`: the `a = 2` specialization (`2 * (m - r - 1) = q + 1 + e`,
  which at `m = q + 2` matches Fan's exact `e_Fan = q - 2k + 5` and at `q = 9, k = 4, m = 9`
  gives `e = 2`).
- `liesOnNRC_map_iff`: universal field-extension descent of `LiesOnNRC` along any ring homomorphism
  `φ : F →+* K` for any `m`-arc (`k ≥ 2, m ≥ k + 2`).
-/

@[expose] public section

open TruthMines.Core.LinearAlgebra.ArcMatrix.ProjectiveArcs TruthMines.Core.LinearAlgebra.ArcMatrix.NormalRationalCurves

namespace TruthMines.FanSubfieldObstruction

open Finset Matrix Polynomial TruthMines.ArcMatrixKernelRigidity

section FieldHomHelpers

variable {F K : Type*} [Field F] [Field K]

private theorem det_map_hom {n : ℕ} (φ : F →+* K) (M : Matrix (Fin n) (Fin n) F) :
    (M.map φ).det = φ M.det :=
  (RingHom.map_det φ M).symm

/-- Pushing an arc forward along a ring homomorphism preserves `IsArc`. -/
theorem isArc_map {m k : ℕ} (φ : F →+* K) {v : Fin m → Fin k → F} (hv : IsArc v) :
    IsArc (fun i j => φ (v i j)) := by
  intro idx hidx
  have hmat : (Matrix.of fun r c => φ (v (idx r) c)) =
      (Matrix.of fun r c => v (idx r) c).map φ := rfl
  rw [hmat, det_map_hom]
  exact (map_ne_zero φ).mpr (hv idx hidx)

/-- `detRow` commutes with any field homomorphism `φ : F →+* K`. -/
theorem detRow_map {m r : ℕ} (φ : F →+* K) (v : Fin m → Fin (r + 2) → F)
    (u : Fin m) (C : Finset (Fin m)) :
    detRow (fun i j => φ (v i j)) u C = φ (detRow v u C) := by
  by_cases hC : C.card = r + 1
  · simp only [detRow, hC, ↓reduceDIte]
    have hmat : Matrix.of (Fin.cons (fun j => φ (v u j))
          (fun j : Fin (r + 1) => fun c => φ (v (C.orderEmbOfFin hC j) c))) =
        (Matrix.of (Fin.cons (v u) (fun j : Fin (r + 1) => v (C.orderEmbOfFin hC j)))).map φ := by
      ext t c
      cases t using Fin.cases <;> rfl
    rw [hmat, det_map_hom]
  · simp [detRow, hC]

/-- `InChowdhuryLeftKernel` pushes forward along any field homomorphism `φ : F →+* K`. -/
theorem inChowdhuryLeftKernel_map {m r e : ℕ} (φ : F →+* K)
    {v : Fin m → Fin (r + 2) → F} {y : Finset (Fin m) → F}
    (hy : InChowdhuryLeftKernel v e y) :
    InChowdhuryLeftKernel (fun i j => φ (v i j)) e (fun C => φ (y C)) := by
  intro S U hS hU hdisj
  have hterm : ∀ i ∈ Finset.univ \ S,
      φ (y (insert i S)) * ∏ u ∈ U, detRow (fun t c => φ (v t c)) u (insert i S) =
        φ (y (insert i S) * ∏ u ∈ U, detRow v u (insert i S)) := by
    intro i _
    rw [map_mul, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun u _ => detRow_map φ v u (insert i S)
  rw [Finset.sum_congr rfl hterm, ← map_sum, hy S U hS hU hdisj, map_zero]

/-- `InFanKernelD` pushes forward along any field homomorphism `φ : F →+* K`. -/
theorem inFanKernelD_map {m r e : ℕ} (φ : F →+* K)
    {v : Fin m → Fin (r + 2) → F} {y : Finset (Fin m) → F}
    (hy : InFanKernelD v e y) :
    InFanKernelD (fun i j => φ (v i j)) e (fun C => φ (y C)) := by
  intro U p hU hp
  have hterm : ∀ σ : Fin (r + 1) → Bool,
      matchingSign (K := K) σ * φ (y (matchingTransversal p σ)) *
        ∏ u ∈ U, detRow (fun t c => φ (v t c)) u (matchingTransversal p σ) =
      φ (matchingSign (K := F) σ * y (matchingTransversal p σ) *
        ∏ u ∈ U, detRow v u (matchingTransversal p σ)) := by
    intro σ
    have hsign : matchingSign (K := K) σ = φ (matchingSign (K := F) σ) := by
      simp [matchingSign]
    rw [hsign, map_mul, map_mul, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun u _ => detRow_map φ v u (matchingTransversal p σ)
  rw [Finset.sum_congr rfl (fun σ _ => hterm σ), ← map_sum, hy U p hU hp, map_zero]

/-- **Universal Field-Extension Descent of `LiesOnNRC`**:
for any field homomorphism `φ : F →+* K` and any `m`-arc `v` in `PG(k - 1, F)` (`k ≥ 2`,
`m ≥ k + 2`), `φ ∘ v` lies on a normal rational curve over `K` if and only if `v` lies on a normal
rational curve over `F`. -/
theorem liesOnNRC_map_iff {m k : ℕ} (hk : 2 ≤ k) (hkm : k + 2 ≤ m)
    (φ : F →+* K) {v : Fin m → Fin k → F} (hv : IsArc v) :
    LiesOnNRC (fun i j => φ (v i j)) ↔ LiesOnNRC v := by
  constructor
  · intro hK
    obtain ⟨P, s, hP, hs, hfr⟩ := exists_standard_frame (by omega) hv
    let w : Fin m → Fin k → F := fun i => s i • P.mulVec (v i)
    have hw_arc : IsArc w := isArc_transform hP hs hv
    let wK : Fin m → Fin k → K := fun i j => φ (w i j)
    have hwK_eq : wK = fun i => φ (s i) • (P.map φ).mulVec (fun j => φ (v i j)) := by
      funext i j
      simp only [wK, w, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.map_apply,
        map_mul, map_sum]
    have hPK : (P.map φ).det ≠ 0 := by
      rw [det_map_hom]; exact (map_ne_zero φ).mpr hP
    have hsK : ∀ i, φ (s i) ≠ 0 := fun i => (map_ne_zero φ).mpr (hs i)
    have hwK_nrc : LiesOnNRC wK := by
      rw [hwK_eq]
      exact (liesOnNRC_transform_iff hPK hsK).mpr hK
    have hwK_arc : IsArc wK := isArc_map φ hw_arc
    have hwK_fr : IsFramed (by omega) wK := by
      refine ⟨fun j => ?_, ?_⟩
      · funext c
        have hfr1 : w ⟨j.val, by omega⟩ c = (Pi.single j (1 : F) : Fin k → F) c :=
          congrFun (hfr.1 j) c
        change φ (w ⟨j.val, by omega⟩ c) = (Pi.single j (1 : K) : Fin k → K) c
        rw [hfr1]
        by_cases hcj : c = j
        · subst hcj; simp
        · simp [hcj]
      · funext c
        have hfr2 : w ⟨k, by omega⟩ c = 1 := congrFun hfr.2 c
        change φ (w ⟨k, by omega⟩ c) = (1 : K)
        rw [hfr2, map_one]
    have hcollK := (framed_liesOnNRC_iff_cremona_collinear hk hkm hwK_arc hwK_fr).mp hwK_nrc
    have hw_nrc : LiesOnNRC w := by
      rw [framed_liesOnNRC_iff_cremona_collinear hk hkm hw_arc hfr]
      intro r hr
      obtain ⟨αK, βK, hαβK⟩ := hcollK r hr
      let j0 : Fin k := ⟨0, by omega⟩
      let j1 : Fin k := ⟨1, by omega⟩
      have hj01 : j0 ≠ j1 := by intro h; simp [j0, j1, Fin.ext_iff] at h
      have hy01_ne : (w ⟨k + 1, by omega⟩ j0)⁻¹ - (w ⟨k + 1, by omega⟩ j1)⁻¹ ≠ 0 := by
        intro h0
        have heq := sub_eq_zero.mp h0
        exact hj01 (framed_arc_coords_injective (by omega) hw_arc hfr (le_refl _) (inv_injective heq))
      let βF : F := ((w r j0)⁻¹ - (w r j1)⁻¹) *
        ((w ⟨k + 1, by omega⟩ j0)⁻¹ - (w ⟨k + 1, by omega⟩ j1)⁻¹)⁻¹
      let αF : F := (w r j0)⁻¹ - βF * (w ⟨k + 1, by omega⟩ j0)⁻¹
      have hβ_eq : φ βF = βK := by
        have h0 := hαβK j0
        have h1 := hαβK j1
        have hdiff : φ ((w r j0)⁻¹ - (w r j1)⁻¹) =
            βK * φ ((w ⟨k + 1, by omega⟩ j0)⁻¹ - (w ⟨k + 1, by omega⟩ j1)⁻¹) := by
          simp only [map_sub, map_inv₀]
          change (wK r j0)⁻¹ - (wK r j1)⁻¹ = βK * ((wK ⟨k + 1, by omega⟩ j0)⁻¹ - (wK ⟨k + 1, by omega⟩ j1)⁻¹)
          rw [h0, h1]; ring
        have hneK : φ ((w ⟨k + 1, by omega⟩ j0)⁻¹ - (w ⟨k + 1, by omega⟩ j1)⁻¹) ≠ 0 :=
          (map_ne_zero φ).mpr hy01_ne
        simp only [βF, map_mul, map_inv₀]
        rw [hdiff, mul_assoc, mul_inv_cancel₀ hneK, mul_one]
      have hα_eq : φ αF = αK := by
        have h0 := hαβK j0
        simp only [αF, map_sub, map_mul, map_inv₀, hβ_eq]
        change (wK r j0)⁻¹ - βK * (wK ⟨k + 1, by omega⟩ j0)⁻¹ = αK
        rw [h0]; ring
      refine ⟨αF, βF, fun j => ?_⟩
      apply φ.injective
      simp only [map_add, map_mul, map_inv₀, hα_eq, hβ_eq]
      exact hαβK j
    exact (liesOnNRC_transform_iff hP hs).mp hw_nrc
  · rintro ⟨P, s, u, w, hP, hs, hpd, heq⟩
    refine ⟨P.map φ, fun i => φ (s i), fun i => φ (u i), fun i => φ (w i),
      by rw [det_map_hom]; exact (map_ne_zero φ).mpr hP,
      fun i => (map_ne_zero φ).mpr (hs i),
      fun i j hij => by
        rw [← map_mul, ← map_mul, ← map_sub]
        exact (map_ne_zero φ).mpr (hpd i j hij),
      fun i => ?_⟩
    funext j
    have h1 := congrArg φ (congrFun (heq i) j)
    simpa only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.map_apply,
      homMomentVec, map_mul, map_sum, map_pow] using h1

end FieldHomHelpers

section TwoDimProjectionAndLagrange

variable {F : Type*} [Field F]

/-- Two-dimensional determinant `det2 u w = u 0 * w 1 - u 1 * w 0`. -/
def det2 (u w : Fin 2 → F) : F :=
  u 0 * w 1 - u 1 * w 0

theorem det2_self (u : Fin 2 → F) : det2 u u = 0 := by
  simp [det2]; ring

theorem det2_smul_left (a : F) (u w : Fin 2 → F) : det2 (a • u) w = a * det2 u w := by
  simp [det2]; ring

theorem det2_smul_right (a : F) (u w : Fin 2 → F) : det2 u (a • w) = a * det2 u w := by
  simp [det2]; ring

/-- Iterated linear projection along `r` rows `B : Fin r → Fin (r + 2) → F`:
whenever `(u₁, u₂, B)` has nonzero determinant, there is a linear map `L : K^{r+2} → K^2`
and `c ≠ 0` such that `det(x, y, B) = c * det2 (L x) (L y)` for all `x, y`. -/
theorem exists_det_proj_two :
    ∀ {r : ℕ} (B : Fin r → Fin (r + 2) → F),
      (∃ u₁ u₂ : Fin (r + 2) → F, (Matrix.of (Fin.cons u₁ (Fin.cons u₂ B))).det ≠ 0) →
      ∃ (L : (Fin (r + 2) → F) → (Fin 2 → F)) (c : F), c ≠ 0 ∧
        ∀ x y : Fin (r + 2) → F,
          (Matrix.of (Fin.cons x (Fin.cons y B))).det = c * det2 (L x) (L y)
  | 0, B, _ => by
    refine ⟨id, 1, one_ne_zero, fun x y => ?_⟩
    rw [one_mul, Matrix.det_fin_two]
    rfl
  | r + 1, B, ⟨u₁, u₂, hne⟩ => by
    have hB0_nz : ∃ c₀ : Fin (r + 3), B 0 c₀ ≠ 0 := by
      by_contra h
      push Not at h
      apply hne
      apply Matrix.det_eq_zero_of_row_eq_zero (⟨2, by omega⟩ : Fin (r + 3))
      intro c
      have h2 : (⟨2, by omega⟩ : Fin (r + 3)) = (0 : Fin (r + 1)).succ.succ := Fin.ext rfl
      rw [Matrix.of_apply, h2, Fin.cons_succ, Fin.cons_succ]
      exact h c
    obtain ⟨c₀, hc₀⟩ := hB0_nz
    let E : (Fin (r + 3) → F) → (Fin (r + 2) → F) := elimCoord (B 0) c₀
    let B' : Fin r → Fin (r + 2) → F := fun j => E (B j.succ)
    -- Moving row 2 (`B 0`) to row 0 preserves the determinant (two row swaps, `(-1)^2 = 1`).
    have hmove : ∀ x y : Fin (r + 3) → F,
        (Matrix.of (Fin.cons (B 0) (Fin.cons x (Fin.cons y (fun j : Fin r => B j.succ))))).det =
          (Matrix.of (Fin.cons x (Fin.cons y B))).det := by
      intro x y
      let M : Matrix (Fin (r + 3)) (Fin (r + 3)) F := Matrix.of (Fin.cons x (Fin.cons y B))
      let p2 : Fin (r + 3) := ⟨2, by omega⟩
      have hmat : Matrix.of (Fin.cons (M p2) (fun j : Fin (r + 2) => M (p2.succAbove j))) =
          Matrix.of (Fin.cons (B 0) (Fin.cons x (Fin.cons y (fun j : Fin r => B j.succ)))) := by
        ext i c
        cases i using Fin.cases with
        | zero =>
          have hp2 : p2 = (0 : Fin (r + 1)).succ.succ := Fin.ext rfl
          simp only [Matrix.of_apply, Fin.cons_zero]
          dsimp only [M]
          rw [Matrix.of_apply, hp2, Fin.cons_succ, Fin.cons_succ]
        | succ j =>
          cases j using Fin.cases with
          | zero =>
            have hlt : (0 : Fin (r + 2)).castSucc < p2 := Fin.lt_def.mpr (by simp [p2])
            rw [Matrix.of_apply, Matrix.of_apply, Fin.cons_succ, Fin.cons_succ, Fin.cons_zero,
              Fin.succAbove_of_castSucc_lt _ _ hlt]
            rfl
          | succ t =>
            cases t using Fin.cases with
            | zero =>
              have hlt : (0 : Fin (r + 1)).succ.castSucc < p2 := Fin.lt_def.mpr (by simp [p2])
              rw [Matrix.of_apply, Matrix.of_apply, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ,
                Fin.cons_zero, Fin.succAbove_of_castSucc_lt _ _ hlt]
              rfl
            | succ s =>
              have hle : p2 ≤ s.succ.succ.castSucc := Fin.le_def.mpr (by simp [p2])
              rw [Matrix.of_apply, Matrix.of_apply, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ,
                Fin.cons_succ, Fin.succAbove_of_le_castSucc _ _ hle]
              rfl
      rw [← hmat, det_cons_succAbove M p2]
      simp [p2, M]
    have hstep : ∀ x y : Fin (r + 3) → F,
        (Matrix.of (Fin.cons (E x) (Fin.cons (E y) B'))).det =
          ((-1 : F) ^ (c₀ : ℕ)) * (B 0 c₀)⁻¹ * (Matrix.of (Fin.cons x (Fin.cons y B))).det := by
      intro x y
      let rows : Fin (r + 2) → Fin (r + 3) → F := Fin.cons x (Fin.cons y (fun j : Fin r => B j.succ))
      have hfun : (fun i : Fin (r + 2) => E (rows i)) =
          Fin.cons (E x) (Fin.cons (E y) B') := by
        funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ j =>
          cases j using Fin.cases with
          | zero => rfl
          | succ s => rfl
      rw [← hfun]
      simpa [E, rows, hmove x y] using det_elimCoord hc₀ rows
    have hne' : (Matrix.of (Fin.cons (E u₁) (Fin.cons (E u₂) B'))).det ≠ 0 := by
      rw [hstep u₁ u₂]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (inv_ne_zero hc₀)) hne
    obtain ⟨L', c', hc', hL'⟩ := exists_det_proj_two B' ⟨E u₁, E u₂, hne'⟩
    refine ⟨L' ∘ E, ((-1 : F) ^ (c₀ : ℕ)) * B 0 c₀ * c',
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hc₀) hc', fun x y => ?_⟩
    have h1 := hstep x y
    rw [hL' (E x) (E y)] at h1
    have hsign2 : ((-1 : F) ^ (c₀ : ℕ)) * ((-1 : F) ^ (c₀ : ℕ)) = 1 := by
      rw [← mul_pow]; norm_num
    calc (Matrix.of (Fin.cons x (Fin.cons y B))).det
        = (((-1 : F) ^ (c₀ : ℕ)) * B 0 c₀) *
            (((-1 : F) ^ (c₀ : ℕ)) * (B 0 c₀)⁻¹ *
              (Matrix.of (Fin.cons x (Fin.cons y B))).det) := by
            have hmul : (((-1 : F) ^ (c₀ : ℕ)) * B 0 c₀) *
                (((-1 : F) ^ (c₀ : ℕ)) * (B 0 c₀)⁻¹) = 1 := by
              calc (((-1 : F) ^ (c₀ : ℕ)) * B 0 c₀) *
                    (((-1 : F) ^ (c₀ : ℕ)) * (B 0 c₀)⁻¹)
                  = (((-1 : F) ^ (c₀ : ℕ)) * ((-1 : F) ^ (c₀ : ℕ))) * (B 0 c₀ * (B 0 c₀)⁻¹) := by ring
                _ = 1 * 1 := by rw [hsign2, mul_inv_cancel₀ hc₀]
                _ = 1 := one_mul 1
            rw [← mul_assoc, hmul, one_mul]
      _ = (((-1 : F) ^ (c₀ : ℕ)) * B 0 c₀) * (c' * det2 (L' (E x)) (L' (E y))) := by rw [← h1]
      _ = (((-1 : F) ^ (c₀ : ℕ)) * B 0 c₀ * c') * det2 ((L' ∘ E) x) ((L' ∘ E) y) := by
          dsimp only [Function.comp]; ring

/-- Classical 1D Lagrange coefficient identity: for a nonempty finite set `S` and injective nodes
`x : ι → F` on `S`, the sum `∑ i ∈ S, x_i^b / ∏_{j ∈ S \ {i}} (x_i - x_j)` equals `0` for
`b < S.card - 1` and `1` for `b = S.card - 1`. -/
theorem lagrange_sum_pow {ι : Type*} [DecidableEq ι] (S : Finset ι) (hS : 1 ≤ S.card)
    (x : ι → F) (hx : Set.InjOn x S) {b : ℕ} (hb : b ≤ S.card - 1) :
    ∑ i ∈ S, (x i) ^ b * (∏ j ∈ S.erase i, (x i - x j))⁻¹ =
      if b = S.card - 1 then 1 else 0 := by
  let L : ι → F[X] := fun i => ∏ j ∈ S.erase i, (Polynomial.X - Polynomial.C (x j))
  let P : F[X] :=
    (∑ i ∈ S, Polynomial.C ((x i) ^ b * (∏ j ∈ S.erase i, (x i - x j))⁻¹) * L i) -
      Polynomial.X ^ b
  have hL_monic : ∀ i ∈ S, (L i).Monic := fun i _ =>
    Polynomial.monic_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C (x j))
  have hL_deg : ∀ i ∈ S, (L i).natDegree = S.card - 1 := by
    intro i hi
    have h1 := Polynomial.natDegree_prod_of_monic (s := S.erase i)
      (f := fun j => Polynomial.X - Polynomial.C (x j))
      (fun j _ => Polynomial.monic_X_sub_C (x j))
    simp only [L, h1, Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem hi]
  have hP_deg : P.natDegree < S.card := by
    let term : ι → F[X] := fun i =>
      Polynomial.C ((x i) ^ b * (∏ j ∈ S.erase i, (x i - x j))⁻¹) * L i
    have hsum_deg : ∀ T : Finset ι, (∀ i ∈ T, (term i).natDegree ≤ S.card - 1) →
        (∑ i ∈ T, term i).natDegree ≤ S.card - 1 := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; simp
      | @insert a T ha ih =>
        intro hle
        rw [Finset.sum_insert ha]
        exact le_trans (Polynomial.natDegree_add_le _ _)
          (max_le (hle a (Finset.mem_insert_self a T))
            (ih fun i hi => hle i (Finset.mem_insert_of_mem hi)))
    refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt ?_ ?_)
    · have hle : (∑ i ∈ S, term i).natDegree ≤ S.card - 1 := hsum_deg S (fun i hi => by
        dsimp only [term]
        exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by rw [hL_deg i hi]))
      change (∑ i ∈ S, term i).natDegree < S.card
      omega
    · rw [Polynomial.natDegree_X_pow]; omega
  have hP_eval : ∀ k ∈ S, P.eval (x k) = 0 := by
    intro k hk
    simp only [P, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [Finset.sum_eq_single k]
    · have hLk : (L k).eval (x k) = ∏ j ∈ S.erase k, (x k - x j) := by
        simp [L, Polynomial.eval_prod]
      have hne : ∏ j ∈ S.erase k, (x k - x j) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
        have hj' := Finset.mem_erase.mp hj
        exact sub_ne_zero.mpr (fun heq => hj'.1 (hx hj'.2 hk heq.symm))
      rw [hLk, mul_assoc, inv_mul_cancel₀ hne, mul_one, sub_self]
    · intro i hi hik
      have hLi : (L i).eval (x k) = 0 := by
        simp only [L, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hik, hk⟩) (sub_self _)
      rw [hLi, mul_zero]
    · intro h; exact (h hk).elim
  have hP_zero : P = 0 := by
    classical
    by_contra hne
    have hsub : S.image x ⊆ P.roots.toFinset := by
      intro y hy
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (hP_eval k hk))
    have hcard1 : (S.image x).card = S.card := Finset.card_image_of_injOn hx
    have hcard2 : P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
    have hcard3 : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
    have hcard4 : (S.image x).card ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    omega
  have hcoeff := congrArg (fun Q : F[X] => Q.coeff (S.card - 1)) hP_zero
  simp only [P, Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_zero] at hcoeff
  have hL_lead : ∀ i ∈ S, (L i).coeff (S.card - 1) = 1 := by
    intro i hi
    rw [← hL_deg i hi]
    exact (hL_monic i hi).leadingCoeff
  have hsum : ∑ i ∈ S, (x i) ^ b * (∏ j ∈ S.erase i, (x i - x j))⁻¹ * (L i).coeff (S.card - 1) =
      ∑ i ∈ S, (x i) ^ b * (∏ j ∈ S.erase i, (x i - x j))⁻¹ := by
    refine Finset.sum_congr rfl fun i hi => by rw [hL_lead i hi, mul_one]
  rw [hsum] at hcoeff
  have hiff : (S.card - 1 = b) ↔ (b = S.card - 1) := eq_comm
  simpa [hiff, sub_eq_zero] using hcoeff

/-- Monomial homogeneous Lagrange identity on `ℙ¹`:
for `I` with `|I| ≥ 2` and pairwise non-proportional `w : ι → Fin 2 → F`,
`∑ i ∈ I, (w i 0)^a * (w i 1)^b / ∏_{j ∈ I \ {i}} det2 (w j) (w i) = 0`
whenever `a + b = I.card - 2`. -/
theorem homogeneous_lagrange_monomial {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (hI : 2 ≤ I.card) (w : ι → Fin 2 → F)
    (hw : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → det2 (w i) (w j) ≠ 0)
    {a b : ℕ} (hab : a + b = I.card - 2) :
    ∑ i ∈ I, (w i 0) ^ a * (w i 1) ^ b * (∏ j ∈ I.erase i, det2 (w j) (w i))⁻¹ = 0 := by
  by_cases hex : ∃ i₀ ∈ I, w i₀ 0 = 0
  · obtain ⟨i₀, hi₀I, hi₀0⟩ := hex
    let I' : Finset ι := I.erase i₀
    have hI'_card : I'.card = I.card - 1 := Finset.card_erase_of_mem hi₀I
    have hi₀1_ne : w i₀ 1 ≠ 0 := by
      have hne_I' : I'.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨j, hj⟩ := hne_I'
      have hj' := Finset.mem_erase.mp hj
      have hd := hw i₀ hi₀I j hj'.2 hj'.1.symm
      intro h0
      apply hd
      simp [det2, hi₀0, h0]
    have hw0_ne : ∀ i ∈ I', w i 0 ≠ 0 := by
      intro i hi h0
      have hi' := Finset.mem_erase.mp hi
      apply hw i hi'.2 i₀ hi₀I hi'.1
      simp [det2, h0, hi₀0]
    let x : ι → F := fun i => w i 1 * (w i 0)⁻¹
    have hx_inj : Set.InjOn x I' := by
      intro i hi j hj hij
      by_contra hne
      have hi' := Finset.mem_erase.mp hi
      have hj' := Finset.mem_erase.mp hj
      apply hw i hi'.2 j hj'.2 hne
      have hwi := hw0_ne i hi
      have hwj := hw0_ne j hj
      have h1 : w i 1 * (w i 0)⁻¹ = w j 1 * (w j 0)⁻¹ := hij
      have h2 : w i 0 * w j 1 = w i 1 * w j 0 := by
        calc w i 0 * w j 1 = (w j 1 * (w j 0)⁻¹) * w i 0 * w j 0 := by field_simp [hwj]
          _ = (w i 1 * (w i 0)⁻¹) * w i 0 * w j 0 := by rw [← h1]
          _ = w i 1 * w j 0 := by field_simp [hwi]
      simp [det2, h2]
    let P0 : F := ∏ j ∈ I', w j 0
    have hP0_ne : P0 ≠ 0 := Finset.prod_ne_zero_iff.mpr hw0_ne
    -- Split the sum at `i₀`.
    rw [← Finset.add_sum_erase I _ hi₀I]
    -- Compute the `i₀` term.
    have hterm0 : (w i₀ 0) ^ a * (w i₀ 1) ^ b * (∏ j ∈ I', det2 (w j) (w i₀))⁻¹ =
        if a = 0 then (w i₀ 1)⁻¹ * P0⁻¹ else 0 := by
      have hprod0 : ∏ j ∈ I', det2 (w j) (w i₀) = P0 * (w i₀ 1) ^ (I.card - 1) := by
        have h1 : ∏ j ∈ I', det2 (w j) (w i₀) = ∏ j ∈ I', (w j 0 * w i₀ 1) := by
          refine Finset.prod_congr rfl fun j _ => by simp [det2, hi₀0]
        rw [h1, Finset.prod_mul_distrib, Finset.prod_const, hI'_card]
      rw [hprod0]
      by_cases ha0 : a = 0
      · subst ha0
        have hb_eq : b = I.card - 2 := by omega
        have hpow : (w i₀ 1) ^ (I.card - 1) = w i₀ 1 * (w i₀ 1) ^ b := by
          have : I.card - 1 = b + 1 := by omega
          rw [this, pow_succ']
        simp only [pow_zero, one_mul, ↓reduceIte, hpow]
        field_simp [hi₀1_ne, hP0_ne]
      · simp only [ha0, ↓reduceIte, hi₀0, zero_pow ha0, zero_mul]
    -- Compute each `i ∈ I'` term.
    have hterm_rest : ∀ i ∈ I',
        (w i 0) ^ a * (w i 1) ^ b * (∏ j ∈ I.erase i, det2 (w j) (w i))⁻¹ =
          -((w i₀ 1)⁻¹ * P0⁻¹) * ((x i) ^ b * (∏ j ∈ I'.erase i, (x i - x j))⁻¹) := by
      intro i hi
      have hi' := Finset.mem_erase.mp hi
      have hwi : w i 0 ≠ 0 := hw0_ne i hi
      have hi₀_in : i₀ ∈ I.erase i := Finset.mem_erase.mpr ⟨hi'.1.symm, hi₀I⟩
      have herase : (I.erase i).erase i₀ = I'.erase i := Finset.erase_right_comm
      have hprod_i : ∏ j ∈ I.erase i, det2 (w j) (w i) =
          -(w i₀ 1) * P0 * (w i 0) ^ (I.card - 2) * ∏ j ∈ I'.erase i, (x i - x j) := by
        rw [← Finset.mul_prod_erase (I.erase i) _ hi₀_in, herase]
        have hd0 : det2 (w i₀) (w i) = -(w i₀ 1) * w i 0 := by simp [det2, hi₀0]
        have hfac : ∀ j ∈ I'.erase i, det2 (w j) (w i) = (w j 0 * w i 0) * (x i - x j) := by
          intro j hj
          have hwj : w j 0 ≠ 0 := hw0_ne j (Finset.mem_of_mem_erase hj)
          simp only [det2, x]
          field_simp [hwi, hwj]
        rw [hd0, Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
          Finset.prod_const, Finset.card_erase_of_mem hi, hI'_card]
        have hP0_split : P0 = w i 0 * ∏ j ∈ I'.erase i, w j 0 :=
          (Finset.mul_prod_erase I' (fun j => w j 0) hi).symm
        have hexp : I.card - 1 - 1 = I.card - 2 := by omega
        rw [hexp, hP0_split]
        ring
      have hnum : (w i 0) ^ a * (w i 1) ^ b = (w i 0) ^ (I.card - 2) * (x i) ^ b := by
        have hw1 : w i 1 = w i 0 * x i := by simp only [x]; field_simp [hwi]
        rw [hw1, mul_pow, ← mul_assoc, ← pow_add, hab]
      rw [hprod_i, hnum]
      have hden_ne : ∏ j ∈ I'.erase i, (x i - x j) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
        have hj' := Finset.mem_erase.mp hj
        exact sub_ne_zero.mpr (fun heq => hj'.1 (hx_inj hj'.2 hi heq.symm))
      have hwipow : (w i 0) ^ (I.card - 2) ≠ 0 := pow_ne_zero _ hwi
      field_simp [hi₀1_ne, hP0_ne, hwipow, hden_ne]
    rw [hterm0, Finset.sum_congr rfl hterm_rest, ← Finset.mul_sum,
      lagrange_sum_pow I' (by omega) x hx_inj (by omega)]
    by_cases ha0 : a = 0
    · have hb_eq : b = I'.card - 1 := by omega
      simp [ha0, hb_eq]
    · have hb_ne : b ≠ I'.card - 1 := by omega
      simp [ha0, hb_ne]
  · push Not at hex
    let x : ι → F := fun i => w i 1 * (w i 0)⁻¹
    have hx_inj : Set.InjOn x I := by
      intro i hi j hj hij
      by_contra hne
      apply hw i hi j hj hne
      have hwi := hex i hi
      have hwj := hex j hj
      have h1 : w i 1 * (w i 0)⁻¹ = w j 1 * (w j 0)⁻¹ := hij
      have h2 : w i 0 * w j 1 = w i 1 * w j 0 := by
        calc w i 0 * w j 1 = (w j 1 * (w j 0)⁻¹) * w i 0 * w j 0 := by field_simp [hwj]
          _ = (w i 1 * (w i 0)⁻¹) * w i 0 * w j 0 := by rw [← h1]
          _ = w i 1 * w j 0 := by field_simp [hwi]
      simp [det2, h2]
    let P0 : F := ∏ j ∈ I, w j 0
    have hP0_ne : P0 ≠ 0 := Finset.prod_ne_zero_iff.mpr hex
    have hterm : ∀ i ∈ I,
        (w i 0) ^ a * (w i 1) ^ b * (∏ j ∈ I.erase i, det2 (w j) (w i))⁻¹ =
          P0⁻¹ * ((x i) ^ b * (∏ j ∈ I.erase i, (x i - x j))⁻¹) := by
      intro i hi
      have hwi := hex i hi
      have hprod_i : ∏ j ∈ I.erase i, det2 (w j) (w i) =
          P0 * (w i 0) ^ (I.card - 2) * ∏ j ∈ I.erase i, (x i - x j) := by
        have hfac : ∀ j ∈ I.erase i, det2 (w j) (w i) = (w j 0 * w i 0) * (x i - x j) := by
          intro j hj
          have hwj := hex j (Finset.mem_of_mem_erase hj)
          simp only [det2, x]
          field_simp [hwi, hwj]
        rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
          Finset.prod_const, Finset.card_erase_of_mem hi]
        have hP0_split : P0 = w i 0 * ∏ j ∈ I.erase i, w j 0 :=
          (Finset.mul_prod_erase I (fun j => w j 0) hi).symm
        have hpow : (w i 0) ^ (I.card - 1) = w i 0 * (w i 0) ^ (I.card - 2) := by
          have : I.card - 1 = (I.card - 2) + 1 := by omega
          rw [this, pow_succ']
        rw [hpow, hP0_split]
        ring
      have hnum : (w i 0) ^ a * (w i 1) ^ b = (w i 0) ^ (I.card - 2) * (x i) ^ b := by
        have hw1 : w i 1 = w i 0 * x i := by simp only [x]; field_simp [hwi]
        rw [hw1, mul_pow, ← mul_assoc, ← pow_add, hab]
      rw [hprod_i, hnum]
      have hden_ne : ∏ j ∈ I.erase i, (x i - x j) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
        have hj' := Finset.mem_erase.mp hj
        exact sub_ne_zero.mpr (fun heq => hj'.1 (hx_inj hj'.2 hi heq.symm))
      have hwipow : (w i 0) ^ (I.card - 2) ≠ 0 := pow_ne_zero _ hwi
      field_simp [hP0_ne, hwipow, hden_ne]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      lagrange_sum_pow I (by omega) x hx_inj (by omega)]
    have hb_ne : b ≠ I.card - 1 := by omega
    simp [hb_ne]

/-- Product-of-linear-forms homogeneous Lagrange vanishing on `ℙ¹`:
for `I` with `|I| ≥ 2`, pairwise non-proportional `w : ι → Fin 2 → F`, and ANY `I.card - 2`
vectors `z : Fin (I.card - 2) → Fin 2 → F`,
`∑ i ∈ I, (∏ l, det2 (z l) (w i)) / (∏ j ∈ I \ {i}, det2 (w j) (w i)) = 0`. -/
theorem homogeneous_lagrange_prod_linear {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (hI : 2 ≤ I.card) (w : ι → Fin 2 → F)
    (hw : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → det2 (w i) (w j) ≠ 0) :
    ∀ {d : ℕ}, d = I.card - 2 → ∀ (z : Fin d → Fin 2 → F),
      ∑ i ∈ I, (∏ l : Fin d, det2 (z l) (w i)) *
        (∏ j ∈ I.erase i, det2 (w j) (w i))⁻¹ = 0 := by
  -- Prove the slightly more general statement with an arbitrary monomial prefix `(w i 0)^a * (w i 1)^b`.
  have hgen : ∀ (d : ℕ) (a b : ℕ), a + b + d = I.card - 2 → ∀ (z : Fin d → Fin 2 → F),
      ∑ i ∈ I, ((w i 0) ^ a * (w i 1) ^ b * ∏ l : Fin d, det2 (z l) (w i)) *
        (∏ j ∈ I.erase i, det2 (w j) (w i))⁻¹ = 0 := by
    intro d
    induction d with
    | zero =>
      intro a b hab _
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
      exact homogeneous_lagrange_monomial I hI w hw (by omega)
    | succ d ih =>
      intro a b hab z
      have hsplit : ∀ i ∈ I,
          ((w i 0) ^ a * (w i 1) ^ b * ∏ l : Fin (d + 1), det2 (z l) (w i)) *
            (∏ j ∈ I.erase i, det2 (w j) (w i))⁻¹ =
          z 0 0 * (((w i 0) ^ a * (w i 1) ^ (b + 1) * ∏ l : Fin d, det2 (z l.succ) (w i)) *
            (∏ j ∈ I.erase i, det2 (w j) (w i))⁻¹) -
          z 0 1 * (((w i 0) ^ (a + 1) * (w i 1) ^ b * ∏ l : Fin d, det2 (z l.succ) (w i)) *
            (∏ j ∈ I.erase i, det2 (w j) (w i))⁻¹) := by
        intro i _
        rw [Fin.prod_univ_succ]
        simp only [det2, pow_succ]
        ring
      rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ih a (b + 1) (by omega) (fun l => z l.succ),
        ih (a + 1) b (by omega) (fun l => z l.succ)]
      ring
  intro d hd z
  simpa using hgen d 0 0 (by omega) z

end TwoDimProjectionAndLagrange

section PG1ProductIdentity

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Canonical representatives of the `q + 1` points of `PG(1, F)`: `some x ↦ (1, x)` and
`none ↦ (0, 1)`. -/
def pg1Rep (p : Option F) : Fin 2 → F :=
  match p with
  | some x => ![1, x]
  | none => ![0, 1]

/-- Projective class of a nonzero vector `w ∈ F^2` in `Option F ≃ PG(1, F)`. -/
def pg1Proj (w : Fin 2 → F) : Option F :=
  if w 0 = 0 then none else some (w 1 * (w 0)⁻¹)

/-- Scaling factor `λ(w)` satisfying `w = λ(w) • pg1Rep (pg1Proj w)`. -/
def pg1Scale (w : Fin 2 → F) : F :=
  if w 0 = 0 then w 1 else w 0

omit [Fintype F] in
theorem vec_eq_pg1Scale_smul_pg1Rep (w : Fin 2 → F) :
    w = pg1Scale w • pg1Rep (pg1Proj w) := by
  funext c
  fin_cases c
  · by_cases h0 : w 0 = 0
    · simp [pg1Scale, pg1Proj, pg1Rep, h0]
    · simp [pg1Scale, pg1Proj, pg1Rep, h0]
  · by_cases h0 : w 0 = 0
    · simp [pg1Scale, pg1Proj, pg1Rep, h0]
    · simp [pg1Scale, pg1Proj, pg1Rep, h0]
      rw [mul_left_comm, mul_inv_cancel₀ h0, mul_one]

omit [Fintype F] in
theorem pg1Scale_ne_zero_of_det2_ne_zero {u w : Fin 2 → F} (h : det2 u w ≠ 0) :
    pg1Scale u ≠ 0 ∧ pg1Scale w ≠ 0 := by
  constructor
  · intro h0
    apply h
    have hu : u = 0 := by rw [vec_eq_pg1Scale_smul_pg1Rep u, h0, zero_smul]
    simp [det2, hu]
  · intro h0
    apply h
    have hw : w = 0 := by rw [vec_eq_pg1Scale_smul_pg1Rep w, h0, zero_smul]
    simp [det2, hw]

omit [Fintype F] in
theorem pg1Proj_ne_of_det2_ne_zero {u w : Fin 2 → F} (h : det2 u w ≠ 0) :
    pg1Proj u ≠ pg1Proj w := by
  intro heq
  apply h
  rw [vec_eq_pg1Scale_smul_pg1Rep u, vec_eq_pg1Scale_smul_pg1Rep w, heq,
    det2_smul_left, det2_smul_right, det2_self, mul_zero, mul_zero]

/-- Wilson's product theorem in any finite field: `∏ z ≠ 0, z = -1`. -/
theorem prod_erase_zero_eq_neg_one :
    ∏ z ∈ (Finset.univ : Finset F).erase 0, z = (-1 : F) := by
  let S : Finset F := (Finset.univ : Finset F).erase 0
  let Sfix : Finset F := S.filter (fun z => z * z = 1)
  let Smove : Finset F := S.filter (fun z => z * z ≠ 1)
  have hsplit : ∏ z ∈ S, z = (∏ z ∈ Sfix, z) * (∏ z ∈ Smove, z) :=
    (Finset.prod_filter_mul_prod_filter_not S (fun z => z * z = 1) (fun z => z)).symm
  have hmove : ∏ z ∈ Smove, z = 1 := by
    refine Finset.prod_involution (fun z _ => z⁻¹) ?_ ?_ ?_ ?_
    · intro z hz
      have hz0 : z ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hz).1).1
      exact mul_inv_cancel₀ hz0
    · intro z hz _ hinv_eq
      have hne := (Finset.mem_filter.mp hz).2
      have hz0 : z ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hz).1).1
      apply hne
      calc z * z = z * z⁻¹ := by rw [hinv_eq]
        _ = 1 := mul_inv_cancel₀ hz0
    · intro z hz
      have hz0 : z ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hz).1).1
      have hne := (Finset.mem_filter.mp hz).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨inv_ne_zero hz0, Finset.mem_univ _⟩, ?_⟩
      intro h1
      apply hne
      have : (z * z) * (z⁻¹ * z⁻¹) = 1 := by
        calc (z * z) * (z⁻¹ * z⁻¹) = (z * z⁻¹) * (z * z⁻¹) := by ring
          _ = 1 * 1 := by rw [mul_inv_cancel₀ hz0]
          _ = 1 := one_mul 1
      rw [h1, mul_one] at this
      exact this
    · intro z _; exact inv_inv z
  have hfix : ∏ z ∈ Sfix, z = -1 := by
    by_cases h1neg : (1 : F) = -1
    · have hSfix : Sfix = {1} := by
        ext z
        simp only [Sfix, S, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_singleton]
        constructor
        · rintro ⟨_, hsq⟩
          have hfac : (z - 1) * (z + 1) = 0 := by linear_combination hsq
          rcases mul_eq_zero.mp hfac with h | h
          · exact sub_eq_zero.mp h
          · have : z = -1 := by linear_combination h
            exact this.trans h1neg.symm
        · rintro rfl; exact ⟨one_ne_zero, one_mul 1⟩
      rw [hSfix, Finset.prod_singleton]
      exact h1neg
    · have hSfix : Sfix = {1, -1} := by
        ext z
        simp only [Sfix, S, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hsq⟩
          have hfac : (z - 1) * (z + 1) = 0 := by linear_combination hsq
          rcases mul_eq_zero.mp hfac with h | h
          · exact Or.inl (sub_eq_zero.mp h)
          · exact Or.inr (by linear_combination h)
        · rintro (rfl | rfl)
          · exact ⟨one_ne_zero, one_mul 1⟩
          · exact ⟨neg_ne_zero.mpr one_ne_zero, by ring⟩
      rw [hSfix, Finset.prod_pair h1neg, one_mul]
  rw [hsplit, hfix, hmove, mul_one]

/-- Exact `PG(1, F)` product identity: for every `p₀ ∈ PG(1, F)`,
`∏_{p ≠ p₀} det2 (pg1Rep p) (pg1Rep p₀) = 1`. -/
theorem prod_pg1Rep_det2_eq_one (p₀ : Option F) :
    ∏ p ∈ (Finset.univ : Finset (Option F)).erase p₀, det2 (pg1Rep p) (pg1Rep p₀) = 1 := by
  cases p₀ with
  | none =>
    refine Finset.prod_eq_one fun p hp => ?_
    cases p with
    | none => exact ((Finset.mem_erase.mp hp).1 rfl).elim
    | some x => simp [pg1Rep, det2]
  | some x =>
    have hnone_mem : (none : Option F) ∈ (Finset.univ : Finset (Option F)).erase (some x) :=
      Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ none⟩
    rw [← Finset.mul_prod_erase _ _ hnone_mem]
    have hd_none : det2 (pg1Rep (none : Option F)) (pg1Rep (some x)) = -1 := by
      simp [pg1Rep, det2]
    have hrest : ∏ p ∈ ((Finset.univ : Finset (Option F)).erase (some x)).erase none,
        det2 (pg1Rep p) (pg1Rep (some x)) = ∏ z ∈ (Finset.univ : Finset F).erase 0, z := by
      refine Finset.prod_bij (fun p _ => match p with | some y => x - y | none => 0) ?_ ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_erase.mp hp with ⟨hp_none, hp1⟩
        rcases Finset.mem_erase.mp hp1 with ⟨hp_x, _⟩
        cases p with
        | none => exact (hp_none rfl).elim
        | some y =>
          refine Finset.mem_erase.mpr ⟨sub_ne_zero.mpr ?_, Finset.mem_univ _⟩
          intro hxy; exact hp_x (congrArg some hxy.symm)
      · intro p₁ hp₁ p₂ hp₂ heq
        rcases Finset.mem_erase.mp hp₁ with ⟨h1n, _⟩
        rcases Finset.mem_erase.mp hp₂ with ⟨h2n, _⟩
        cases p₁ with
        | none => exact (h1n rfl).elim
        | some y₁ =>
          cases p₂ with
          | none => exact (h2n rfl).elim
          | some y₂ =>
            dsimp only at heq
            exact congrArg some (by linear_combination -heq)
      · intro z hz
        have hz0 : z ≠ 0 := (Finset.mem_erase.mp hz).1
        refine ⟨some (x - z), ?_, by ring⟩
        refine Finset.mem_erase.mpr ⟨by simp,
          Finset.mem_erase.mpr ⟨fun h => hz0 (by
            have h' := Option.some.inj h
            linear_combination -h'), Finset.mem_univ _⟩⟩
      · intro p hp
        rcases Finset.mem_erase.mp hp with ⟨hp_none, _⟩
        cases p with
        | none => exact (hp_none rfl).elim
        | some y => simp [pg1Rep, det2]
    rw [hd_none, hrest, prod_erase_zero_eq_neg_one]
    ring

/-- **Tangent-Product Identity in `PG(1, F)`**:
for any pairwise non-proportional set `{w_i : i ∈ I}` (`|I| ≥ 2`) in `F^2`, letting
`T = PG(1, F) \ {pg1Proj (w i) | i ∈ I}` be the set of tangent directions,
`(∏_{j ∈ I \ {i}} det2 (w j) (w i)) * (∏_{τ ∈ T} det2 (pg1Rep τ) (w i)) = ∏_{j ∈ I} pg1Scale (w j)`
is completely independent of `i ∈ I` (and nonzero). -/
theorem pg1_tangent_product_identity {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (hI : 2 ≤ I.card) (w : ι → Fin 2 → F)
    (hw : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → det2 (w i) (w j) ≠ 0) :
    let P_hit : Finset (Option F) := I.image (fun i => pg1Proj (w i))
    let T : Finset (Option F) := Finset.univ \ P_hit
    I.card ≤ Fintype.card F + 1 ∧
    T.card = Fintype.card F + 1 - I.card ∧
    (∏ j ∈ I, pg1Scale (w j)) ≠ 0 ∧
    ∀ i ∈ I,
      (∏ j ∈ I.erase i, det2 (w j) (w i)) * (∏ τ ∈ T, det2 (pg1Rep τ) (w i)) =
        ∏ j ∈ I, pg1Scale (w j) := by
  intro P_hit T
  have hinj : Set.InjOn (fun i => pg1Proj (w i)) I := by
    intro i hi j hj heq
    by_contra hne
    exact pg1Proj_ne_of_det2_ne_zero (hw i hi j hj hne) heq
  have hPhit_card : P_hit.card = I.card := Finset.card_image_of_injOn hinj
  have huniv_card : (Finset.univ : Finset (Option F)).card = Fintype.card F + 1 := by
    rw [Finset.card_univ, Fintype.card_option]
  have hI_le : I.card ≤ Fintype.card F + 1 := by
    rw [← hPhit_card, ← huniv_card]
    exact Finset.card_le_univ P_hit
  have hT_card : T.card = Fintype.card F + 1 - I.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ P_hit), huniv_card, hPhit_card]
  have hscale_ne : ∀ j ∈ I, pg1Scale (w j) ≠ 0 := by
    intro j hj
    have hne : (I.erase j).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hj]; omega)
    obtain ⟨k, hk⟩ := hne
    have hk' := Finset.mem_erase.mp hk
    exact (pg1Scale_ne_zero_of_det2_ne_zero (hw j hj k hk'.2 hk'.1.symm)).1
  refine ⟨hI_le, hT_card, Finset.prod_ne_zero_iff.mpr hscale_ne, fun i hi => ?_⟩
  -- Factor `pg1Scale` out of every `det2`.
  have h1 : ∏ j ∈ I.erase i, det2 (w j) (w i) =
      (∏ j ∈ I.erase i, pg1Scale (w j)) * (pg1Scale (w i)) ^ (I.card - 1) *
        ∏ j ∈ I.erase i, det2 (pg1Rep (pg1Proj (w j))) (pg1Rep (pg1Proj (w i))) := by
    have hf : ∀ j ∈ I.erase i,
        det2 (w j) (w i) =
          pg1Scale (w j) * pg1Scale (w i) *
            det2 (pg1Rep (pg1Proj (w j))) (pg1Rep (pg1Proj (w i))) := by
      intro j _
      conv_lhs => rw [vec_eq_pg1Scale_smul_pg1Rep (w j), vec_eq_pg1Scale_smul_pg1Rep (w i)]
      rw [det2_smul_left, det2_smul_right]; ring
    rw [Finset.prod_congr rfl hf, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_erase_of_mem hi]
  have h2 : ∏ τ ∈ T, det2 (pg1Rep τ) (w i) =
      (pg1Scale (w i)) ^ T.card *
        ∏ τ ∈ T, det2 (pg1Rep τ) (pg1Rep (pg1Proj (w i))) := by
    have hf : ∀ τ ∈ T,
        det2 (pg1Rep τ) (w i) = pg1Scale (w i) * det2 (pg1Rep τ) (pg1Rep (pg1Proj (w i))) := by
      intro τ _
      conv_lhs => rw [vec_eq_pg1Scale_smul_pg1Rep (w i)]
      rw [det2_smul_right]
    rw [Finset.prod_congr rfl hf, Finset.prod_mul_distrib, Finset.prod_const]
  -- Reindex the `I.erase i` product over `P_hit.erase (pg1Proj (w i))`.
  have h3 : ∏ j ∈ I.erase i, det2 (pg1Rep (pg1Proj (w j))) (pg1Rep (pg1Proj (w i))) =
      ∏ p ∈ P_hit.erase (pg1Proj (w i)), det2 (pg1Rep p) (pg1Rep (pg1Proj (w i))) := by
    refine Finset.prod_bij (fun j _ => pg1Proj (w j)) ?_ ?_ ?_ ?_
    · intro j hj
      have hj' := Finset.mem_erase.mp hj
      exact Finset.mem_erase.mpr ⟨fun heq => hj'.1 (hinj hj'.2 hi heq),
        Finset.mem_image.mpr ⟨j, hj'.2, rfl⟩⟩
    · intro a ha b hb hab
      exact hinj (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb) hab
    · intro p hp
      rcases Finset.mem_erase.mp hp with ⟨hpi, hpim⟩
      obtain ⟨j, hjI, rfl⟩ := Finset.mem_image.mp hpim
      exact ⟨j, Finset.mem_erase.mpr ⟨fun hji => hpi (by rw [hji]), hjI⟩, rfl⟩
    · intro _ _; rfl
  -- Combine `P_hit.erase (pg1Proj (w i))` and `T` into `Finset.univ.erase (pg1Proj (w i))`.
  have hdisj : Disjoint (P_hit.erase (pg1Proj (w i))) T := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact (Finset.mem_sdiff.mp hp2).2 (Finset.mem_of_mem_erase hp1)
  have hunion : P_hit.erase (pg1Proj (w i)) ∪ T =
      (Finset.univ : Finset (Option F)).erase (pg1Proj (w i)) := by
    ext p
    simp only [T, Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and]
    by_cases hp : p ∈ P_hit
    · simp [hp]
    · have hne : p ≠ pg1Proj (w i) := fun heq => hp (heq ▸ Finset.mem_image.mpr ⟨i, hi, rfl⟩)
      simp [hp, hne]
  have hdet_prod :
      (∏ j ∈ I.erase i, det2 (pg1Rep (pg1Proj (w j))) (pg1Rep (pg1Proj (w i)))) *
        (∏ τ ∈ T, det2 (pg1Rep τ) (pg1Rep (pg1Proj (w i)))) = 1 := by
    rw [h3, ← Finset.prod_union hdisj, hunion, prod_pg1Rep_det2_eq_one]
  -- Combine powers of `pg1Scale (w i)` using Frobenius `x^q = x`!
  have hexp : (I.card - 1) + T.card = Fintype.card F := by omega
  have hfrob : (pg1Scale (w i)) ^ (I.card - 1) * (pg1Scale (w i)) ^ T.card = pg1Scale (w i) := by
    rw [← pow_add, hexp, FiniteField.pow_card]
  rw [h1, h2]
  calc ((∏ j ∈ I.erase i, pg1Scale (w j)) * (pg1Scale (w i)) ^ (I.card - 1) *
          ∏ j ∈ I.erase i, det2 (pg1Rep (pg1Proj (w j))) (pg1Rep (pg1Proj (w i)))) *
        ((pg1Scale (w i)) ^ T.card *
          ∏ τ ∈ T, det2 (pg1Rep τ) (pg1Rep (pg1Proj (w i))))
      = (∏ j ∈ I.erase i, pg1Scale (w j)) *
          ((pg1Scale (w i)) ^ (I.card - 1) * (pg1Scale (w i)) ^ T.card) *
          ((∏ j ∈ I.erase i, det2 (pg1Rep (pg1Proj (w j))) (pg1Rep (pg1Proj (w i)))) *
            (∏ τ ∈ T, det2 (pg1Rep τ) (pg1Rep (pg1Proj (w i))))) := by ring
    _ = (∏ j ∈ I.erase i, pg1Scale (w j)) * pg1Scale (w i) * 1 := by rw [hfrob, hdet_prod]
    _ = pg1Scale (w i) * ∏ j ∈ I.erase i, pg1Scale (w j) := by ring
    _ = ∏ j ∈ I, pg1Scale (w j) := Finset.mul_prod_erase I (fun j => pg1Scale (w j)) hi

end PG1ProductIdentity

section UniversalSubfieldArcKernel

/-- **Universal Subfield-Arc Left-Kernel Theorem for Chowdhury's Matrix `M_v^{↑e}`**:
let `F` be any finite field of odd cardinality `q = Fintype.card F`, let `φ : F →+* K` be any
ring homomorphism into a field `K`, and let `v : Fin m → Fin (r + 2) → F` be any `m`-arc in
`PG(r + 1, F)` (`r + 2 ≤ m`). For any positive even integer `a` (`2 ≤ a`, `Even a`) and any
`e : ℕ` satisfying `a * (m - r - 1) = (a - 1) * Fintype.card F + 1 + e`, the explicit vector
`y C = ((∏ u ∈ Finset.univ \ C, detRow (φ ∘ v) u C)⁻¹) ^ a`
is nonzero on every `(r + 1)`-subset `C` and satisfies `InChowdhuryLeftKernel (φ ∘ v) e y`. -/
theorem subfield_arc_chowdhury_kernel {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K]
    (hodd : Odd (Fintype.card F)) (φ : F →+* K)
    {m r a e : ℕ} (hmr : r + 2 ≤ m) (ha2 : 2 ≤ a) (ha_even : Even a)
    (hdeg : a * (m - r - 1) = (a - 1) * Fintype.card F + 1 + e)
    {v : Fin m → Fin (r + 2) → F} (hv : IsArc v) :
    let vK : Fin m → Fin (r + 2) → K := fun i j => φ (v i j)
    let yK : Finset (Fin m) → K :=
      fun C => ((∏ u ∈ Finset.univ \ C, detRow vK u C)⁻¹) ^ a
    (∀ C : Finset (Fin m), C.card = r + 1 → yK C ≠ 0) ∧
    InChowdhuryLeftKernel vK e yK := by
  intro vK yK
  -- First prove over `F` itself, then push forward via `φ`.
  let yF : Finset (Fin m) → F :=
    fun C => ((∏ u ∈ Finset.univ \ C, detRow v u C)⁻¹) ^ a
  have hyK_eq : yK = fun C => φ (yF C) := by
    funext C
    simp only [yK, yF, map_pow, map_inv₀, map_prod]
    congr 2
    refine Finset.prod_congr rfl fun u _ => detRow_map φ v u C
  have hyF_ne : ∀ C : Finset (Fin m), C.card = r + 1 → yF C ≠ 0 := by
    intro C hC
    refine pow_ne_zero a (inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun u hu => ?_))
    exact detRow_ne_zero_of_isArc hv hC (Finset.mem_sdiff.mp hu).2
  have he_even : Even e := by
    have hL : Even (a * (m - r - 1)) := ha_even.mul_right _
    have ha1_odd : Odd (a - 1) := by
      obtain ⟨k, rfl⟩ := ha_even
      exact ⟨k - 1, by omega⟩
    have hR1 : Even ((a - 1) * Fintype.card F + 1) := by
      obtain ⟨t, ht⟩ := ha1_odd.mul hodd
      exact ⟨t + 1, by omega⟩
    rw [hdeg] at hL
    obtain ⟨x, hx⟩ := hL
    obtain ⟨y, hy⟩ := hR1
    exact ⟨x - y, by omega⟩
  have hyF_ker : InChowdhuryLeftKernel v e yF := by
    intro S U hS hU hdisj
    let I : Finset (Fin m) := Finset.univ \ S
    have hI_card : I.card = m - r := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hS]
    have hI_ge2 : 2 ≤ I.card := by omega
    -- Pick two distinct elements of `I` to invoke `exists_det_proj_two` along `S`.
    obtain ⟨i₁, hi₁, i₂, hi₂, hi12⟩ := Finset.one_lt_card.mp (by omega : 1 < I.card)
    have hne12 : (Matrix.of (Fin.cons (v i₁) (Fin.cons (v i₂)
        (fun j : Fin r => v (S.orderEmbOfFin hS j))))).det ≠ 0 := by
      have hdet := detRow_insert v i₁ hS (Finset.mem_sdiff.mp hi₂).2
      have hne0 := detRow_ne_zero_of_isArc hv (u := i₁) (C := insert i₂ S)
        (by rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hi₂).2, hS])
        (by
          intro hm
          rcases Finset.mem_insert.mp hm with h | hS1
          · exact hi12 h
          · exact (Finset.mem_sdiff.mp hi₁).2 hS1)
      rw [hdet] at hne0
      exact right_ne_zero_of_mul hne0
    obtain ⟨L, cS, hcS, hL⟩ := exists_det_proj_two (fun j : Fin r => v (S.orderEmbOfFin hS j))
      ⟨v i₁, v i₂, hne12⟩
    let w : Fin m → Fin 2 → F := fun x => L (v x)
    have hw_det : ∀ x y : Fin m,
        (Matrix.of (Fin.cons (v x) (Fin.cons (v y)
          (fun j : Fin r => v (S.orderEmbOfFin hS j))))).det = cS * det2 (w x) (w y) :=
      fun x y => hL (v x) (v y)
    have hw_arc : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → det2 (w i) (w j) ≠ 0 := by
      intro i hi j hj hij
      have hiS : i ∉ S := (Finset.mem_sdiff.mp hi).2
      have hjS : j ∉ S := (Finset.mem_sdiff.mp hj).2
      have hne0 := detRow_ne_zero_of_isArc hv (u := i) (C := insert j S)
        (by rw [Finset.card_insert_of_notMem hjS, hS])
        (by intro hm; rcases Finset.mem_insert.mp hm with h | h; exact hij h; exact hiS h)
      rw [detRow_insert v i hS hjS, hw_det i j] at hne0
      exact right_ne_zero_of_mul (right_ne_zero_of_mul hne0)
    -- Apply `pg1_tangent_product_identity` on `I`.
    let P_hit : Finset (Option F) := I.image (fun i => pg1Proj (w i))
    let T : Finset (Option F) := Finset.univ \ P_hit
    obtain ⟨_, hT_card, hLam_ne, hpg1⟩ := pg1_tangent_product_identity I hI_ge2 w hw_arc
    let Lam : F := ∏ j ∈ I, pg1Scale (w j)
    -- Both `a` and `e` are even, so all `(-1)^p` signs cancel!
    have hsign_pow_even : ∀ (n : ℕ) (k : ℕ), Even k → ((-1 : F) ^ n) ^ k = 1 := by
      intro n k ⟨t, ht⟩
      subst ht
      rw [← pow_mul, show n * (t + t) = 2 * (n * t) by ring, pow_mul]
      norm_num
    -- Simplify each summand `i ∈ I`.
    let constS : F := ((cS ^ (I.card - 1))⁻¹) ^ a * cS ^ e * (Lam⁻¹) ^ (a - 1)
    have hterm : ∀ i ∈ I,
        yF (insert i S) * (∏ u ∈ U, detRow v u (insert i S)) =
          constS * (((∏ τ ∈ T, det2 (pg1Rep τ) (w i)) ^ (a - 1) *
              ∏ u ∈ U, det2 (w u) (w i)) *
            (∏ u ∈ I.erase i, det2 (w u) (w i))⁻¹) := by
      intro i hi
      have hiS : i ∉ S := (Finset.mem_sdiff.mp hi).2
      have hdiff_eq : Finset.univ \ insert i S = I.erase i := by
        ext u; simp [I, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      -- Compute `∏ u ∈ univ \ insert i S, detRow v u (insert i S)`.
      have hprod_den : ∏ u ∈ Finset.univ \ insert i S, detRow v u (insert i S) =
          ((-1 : F) ^ (S.filter (· < i)).card * cS) ^ (I.card - 1) *
            ∏ u ∈ I.erase i, det2 (w u) (w i) := by
        rw [hdiff_eq]
        have hf : ∀ u ∈ I.erase i,
            detRow v u (insert i S) =
              ((-1 : F) ^ (S.filter (· < i)).card * cS) * det2 (w u) (w i) := by
          intro u _
          rw [detRow_insert v u hS hiS, hw_det u i, mul_assoc]
        rw [Finset.prod_congr rfl hf, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_erase_of_mem hi]
      -- Compute `∏ u ∈ U, detRow v u (insert i S)`.
      have hprod_U : ∏ u ∈ U, detRow v u (insert i S) =
          cS ^ e * ∏ u ∈ U, det2 (w u) (w i) := by
        have hf : ∀ u ∈ U,
            detRow v u (insert i S) =
              ((-1 : F) ^ (S.filter (· < i)).card * cS) * det2 (w u) (w i) := by
          intro u _
          rw [detRow_insert v u hS hiS, hw_det u i, mul_assoc]
        rw [Finset.prod_congr rfl hf, Finset.prod_mul_distrib, Finset.prod_const, hU, mul_pow,
          hsign_pow_even _ e he_even, one_mul]
      -- Simplify `yF (insert i S)` using `a = (a - 1) + 1` and `hpg1 i hi`.
      have hD_ne : ∏ u ∈ I.erase i, det2 (w u) (w i) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun u hu =>
          hw_arc u (Finset.mem_of_mem_erase hu) i hi (Finset.mem_erase.mp hu).1
      have hinv_eq : (∏ u ∈ I.erase i, det2 (w u) (w i))⁻¹ =
          Lam⁻¹ * ∏ τ ∈ T, det2 (pg1Rep τ) (w i) := by
        have hrel : (∏ u ∈ I.erase i, det2 (w u) (w i)) *
            (∏ τ ∈ T, det2 (pg1Rep τ) (w i)) = Lam := hpg1 i hi
        calc (∏ u ∈ I.erase i, det2 (w u) (w i))⁻¹
            = Lam⁻¹ * (Lam * (∏ u ∈ I.erase i, det2 (w u) (w i))⁻¹) := by
                rw [← mul_assoc, inv_mul_cancel₀ hLam_ne, one_mul]
          _ = Lam⁻¹ * (((∏ u ∈ I.erase i, det2 (w u) (w i)) *
                (∏ τ ∈ T, det2 (pg1Rep τ) (w i))) *
                (∏ u ∈ I.erase i, det2 (w u) (w i))⁻¹) := by rw [← hrel]
          _ = Lam⁻¹ * ∏ τ ∈ T, det2 (pg1Rep τ) (w i) := by
                rw [mul_comm (∏ u ∈ I.erase i, det2 (w u) (w i)), mul_assoc,
                  mul_inv_cancel₀ hD_ne, mul_one]
      have hy_val : yF (insert i S) =
          ((cS ^ (I.card - 1))⁻¹) ^ a * (Lam⁻¹) ^ (a - 1) *
            (∏ τ ∈ T, det2 (pg1Rep τ) (w i)) ^ (a - 1) *
            (∏ u ∈ I.erase i, det2 (w u) (w i))⁻¹ := by
        simp only [yF, hprod_den, mul_inv, mul_pow]
        have hsign_a : ((((-1 : F) ^ (S.filter (· < i)).card) ^ (I.card - 1))⁻¹) ^ a = 1 := by
          rw [inv_pow, ← pow_mul, hsign_pow_even _ _ (ha_even.mul_left _), inv_one]
        have ha_split : a = (a - 1) + 1 := by omega
        have hD_pow : ((∏ u ∈ I.erase i, det2 (w u) (w i))⁻¹) ^ a =
            ((∏ u ∈ I.erase i, det2 (w u) (w i))⁻¹) ^ (a - 1) *
              (∏ u ∈ I.erase i, det2 (w u) (w i))⁻¹ := by
          conv_lhs => rw [ha_split]
          rw [pow_succ]
        calc ((((-1 : F) ^ (S.filter (· < i)).card) ^ (I.card - 1))⁻¹) ^ a *
              ((cS ^ (I.card - 1))⁻¹) ^ a *
              ((∏ u ∈ I.erase i, det2 (w u) (w i))⁻¹) ^ a
            = 1 * ((cS ^ (I.card - 1))⁻¹) ^ a *
              (((∏ u ∈ I.erase i, det2 (w u) (w i))⁻¹) ^ (a - 1) *
                (∏ u ∈ I.erase i, det2 (w u) (w i))⁻¹) := by
              rw [hsign_a, hD_pow]
          _ = ((cS ^ (I.card - 1))⁻¹) ^ a *
              ((Lam⁻¹ * ∏ τ ∈ T, det2 (pg1Rep τ) (w i)) ^ (a - 1) *
                (∏ u ∈ I.erase i, det2 (w u) (w i))⁻¹) := by rw [hinv_eq, one_mul]
          _ = ((cS ^ (I.card - 1))⁻¹) ^ a * (Lam⁻¹) ^ (a - 1) *
              (∏ τ ∈ T, det2 (pg1Rep τ) (w i)) ^ (a - 1) *
              (∏ u ∈ I.erase i, det2 (w u) (w i))⁻¹ := by rw [mul_pow]; ring
      rw [hy_val, hprod_U]
      simp only [constS]
      ring
    -- Package `(a - 1)` copies of `T` plus `U` as a single family `z : Fin d → Fin 2 → F` of size `I.card - 2`.
    have hd_eq : (a - 1) * T.card + U.card = I.card - 2 := by
      have hsub : (a - 1) * (Fintype.card F + 1 - (m - r)) + e = m - r - 2 := by
        have hle : m - r ≤ Fintype.card F + 1 := by omega
        have h1 : (a - 1) * (Fintype.card F + 1) = (a - 1) * Fintype.card F + (a - 1) := by ring
        have h2 : a * (m - r - 1) = a * (m - r) - a := by
          rw [Nat.mul_sub_left_distrib, mul_one]
        zify [hle, show 1 ≤ a by omega, show 2 ≤ m - r by omega, show 1 ≤ m - r by omega] at hdeg ⊢
        linarith
      rw [hT_card, hU, hI_card]; exact hsub
    let eT : Fin T.card ≃ {τ // τ ∈ T} := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
    let eU : Fin U.card ≃ {u // u ∈ U} := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
    let d : ℕ := (a - 1) * T.card + U.card
    let z : Fin d → Fin 2 → F := fun l =>
      if h : l.val < (a - 1) * T.card then
        pg1Rep (eT ⟨l.val % T.card, Nat.mod_lt _ (by
          by_contra hT0
          push Not at hT0
          have hT0' : T.card = 0 := Nat.eq_zero_of_le_zero hT0
          rw [hT0', mul_zero] at h
          exact Nat.not_lt_zero _ h)⟩).val
      else
        w (eU ⟨l.val - (a - 1) * T.card, by omega⟩).val
    have hz_prod : ∀ i ∈ I,
        (∏ τ ∈ T, det2 (pg1Rep τ) (w i)) ^ (a - 1) * (∏ u ∈ U, det2 (w u) (w i)) =
          ∏ l : Fin d, det2 (z l) (w i) := by
      intro i _
      -- Split `Fin d` into `< (a - 1) * T.card` and `≥ (a - 1) * T.card` via `Fin.prod_univ_add`.
      have hsplit_d : ∏ l : Fin d, det2 (z l) (w i) =
          (∏ l : Fin ((a - 1) * T.card), det2 (z (Fin.castAdd U.card l)) (w i)) *
            (∏ l : Fin U.card, det2 (z (Fin.natAdd ((a - 1) * T.card) l)) (w i)) :=
        Fin.prod_univ_add (fun l => det2 (z l) (w i))
      rw [hsplit_d]
      congr 1
      · -- First part: `(a - 1)` identical blocks of `∏ τ ∈ T, det2 (pg1Rep τ) (w i)`.
        have hblock : ∀ k : ℕ, (hk : k ≤ a - 1) →
            ∏ l : Fin (k * T.card),
              det2 (z ⟨l.val, by
                have := Nat.mul_le_mul_right T.card hk; omega⟩) (w i) =
            (∏ τ ∈ T, det2 (pg1Rep τ) (w i)) ^ k := by
          intro k
          induction k with
          | zero => intro _; simp
          | succ k ih =>
            intro hk
            have hadd : (k + 1) * T.card = k * T.card + T.card := Nat.succ_mul k T.card
            have hcast : ∏ l : Fin ((k + 1) * T.card),
                det2 (z ⟨l.val, by have := Nat.mul_le_mul_right T.card hk; omega⟩) (w i) =
                ∏ l : Fin (k * T.card + T.card),
                  det2 (z ⟨l.val, by have := Nat.mul_le_mul_right T.card hk; omega⟩) (w i) := by
              refine Finset.prod_bij (fun l _ => ⟨l.val, by omega⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                (fun b _ => ⟨⟨b.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
                (fun _ _ => rfl)
            rw [hcast, Fin.prod_univ_add]
            simp only [Fin.val_castAdd]
            rw [ih (by omega), pow_succ]
            congr 1
            -- Second piece is `∏ t : Fin T.card, det2 (pg1Rep (eT t)) (w i) = ∏ τ ∈ T, ...`.
            have hlast : ∀ t : Fin T.card,
                z ⟨(Fin.natAdd (k * T.card) t).val, by
                  have := Nat.mul_le_mul_right T.card hk; omega⟩ =
                pg1Rep (eT t).val := by
              intro t
              have hlt : k * T.card + t.val < (a - 1) * T.card := by
                have h1 : (k + 1) * T.card ≤ (a - 1) * T.card := Nat.mul_le_mul_right T.card hk
                have ht := t.isLt
                omega
              simp only [z, Fin.val_natAdd, hlt, ↓reduceDIte]
              have hmod : (k * T.card + t.val) % T.card = t.val := by
                rw [mul_comm k, Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
              apply congrArg pg1Rep
              apply congrArg Subtype.val
              apply congrArg eT
              exact Fin.ext hmod
            simp_rw [hlast]
            rw [← Finset.prod_coe_sort T (fun τ => det2 (pg1Rep τ) (w i))]
            exact Equiv.prod_comp eT (fun τ : {τ // τ ∈ T} => det2 (pg1Rep τ.val) (w i))
        exact (hblock (a - 1) (le_refl _)).symm
      · -- Second part: `∏ l : Fin U.card, det2 (w (eU l)) (w i) = ∏ u ∈ U, ...`.
        have hpart2 : ∀ l : Fin U.card,
            z (Fin.natAdd ((a - 1) * T.card) l) = w (eU l).val := by
          intro l
          have hnot : ¬ ((a - 1) * T.card + l.val < (a - 1) * T.card) := by omega
          simp only [z, Fin.val_natAdd, hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
        simp_rw [hpart2]
        rw [← Finset.prod_coe_sort U (fun u => det2 (w u) (w i))]
        exact (Equiv.prod_comp eU (fun u : {u // u ∈ U} => det2 (w u.val) (w i))).symm
    change ∑ i ∈ I, yF (insert i S) * ∏ u ∈ U, detRow v u (insert i S) = 0
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hsum0 : ∑ i ∈ I, ((∏ τ ∈ T, det2 (pg1Rep τ) (w i)) ^ (a - 1) *
          ∏ u ∈ U, det2 (w u) (w i)) * (∏ u ∈ I.erase i, det2 (w u) (w i))⁻¹ = 0 := by
      have hrew : ∀ i ∈ I,
          ((∏ τ ∈ T, det2 (pg1Rep τ) (w i)) ^ (a - 1) * ∏ u ∈ U, det2 (w u) (w i)) *
            (∏ u ∈ I.erase i, det2 (w u) (w i))⁻¹ =
          (∏ l : Fin d, det2 (z l) (w i)) * (∏ u ∈ I.erase i, det2 (w u) (w i))⁻¹ := by
        intro i hi; rw [hz_prod i hi]
      rw [Finset.sum_congr rfl hrew]
      exact homogeneous_lagrange_prod_linear I hI_ge2 w hw_arc hd_eq z
    rw [hsum0, mul_zero]
  refine ⟨fun C hC => ?_, ?_⟩
  · rw [hyK_eq]; exact (map_ne_zero φ).mpr (hyF_ne C hC)
  · rw [hyK_eq]; exact inChowdhuryLeftKernel_map φ hyF_ker

/-- `a = 2` specialization of `subfield_arc_chowdhury_kernel`:
when `2 * (m - r - 1) = Fintype.card F + 1 + e` (in particular, `m = q + 2` gives Fan's exact
`e = q - 2k + 5`, and `q = 9, k = 4, m = 9` gives `e = 2`), the inverse-squared determinant
product lies in `InChowdhuryLeftKernel (φ ∘ v) e`. -/
theorem subfield_arc_chowdhury_kernel_sq {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field K] (hodd : Odd (Fintype.card F)) (φ : F →+* K)
    {m r e : ℕ} (hmr : r + 2 ≤ m)
    (hdeg : 2 * (m - r - 1) = Fintype.card F + 1 + e)
    {v : Fin m → Fin (r + 2) → F} (hv : IsArc v) :
    let vK : Fin m → Fin (r + 2) → K := fun i j => φ (v i j)
    let yK : Finset (Fin m) → K :=
      fun C => ((∏ u ∈ Finset.univ \ C, detRow vK u C)⁻¹) ^ 2
    (∀ C : Finset (Fin m), C.card = r + 1 → yK C ≠ 0) ∧
    InChowdhuryLeftKernel vK e yK :=
  subfield_arc_chowdhury_kernel hodd φ hmr (le_refl 2) ⟨1, rfl⟩ (by simpa using hdeg) hv

end UniversalSubfieldArcKernel

end TruthMines.FanSubfieldObstruction
