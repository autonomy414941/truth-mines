module

public import TruthMines.Results.ArcMatrixKernelRigidity.ProjectedNrcObstruction

/-!
# Boundary kernels on affine normal rational curves

When `e + 1 ≤ r + 2`, the Lagrange assignment sum on distinct affine nodes with
multiplicities `p - 1` produces a nonzero Chowdhury kernel at
`m = (r + 1) + (p - 1) * (e + 1)`. The affine Vandermonde row removes
one degree per lifted factor compared to the projected rational curve.
At `(p,r,e) = (3,4,2)` this gives the 11-point witness over GF(81).
-/

@[expose] public section

open TruthMines.Core.LinearAlgebra.ArcMatrix.ProjectiveArcs

namespace TruthMines.FanSubfieldObstruction

open Finset Polynomial TruthMines.ArcMatrixKernelRigidity

variable {K : Type*} [Field K]

private theorem detRow_affine {m r : ℕ} (t : Fin m → K) (u : Fin m)
    {C : Finset (Fin m)} (hC : C.card = r + 1) :
    detRow (fun i (j : Fin (r + 2)) => t i ^ (j : ℕ)) u C =
      ordVandermonde t C * ∏ c ∈ C, (t c - t u) := by
  let idx : Fin (r + 2) → Fin m := Fin.cons u (fun j : Fin (r + 1) => C.orderEmbOfFin hC j)
  have hmat : Matrix.of (Fin.cons (fun j : Fin (r + 2) => t u ^ (j : ℕ))
      (fun j : Fin (r + 1) => fun c : Fin (r + 2) => t (C.orderEmbOfFin hC j) ^ (c : ℕ))) =
      Matrix.vandermonde (fun i => t (idx i)) := by
    ext a c
    cases a using Fin.cases <;> rfl
  simp only [detRow, hC, ↓reduceDIte]
  rw [hmat, Matrix.det_vandermonde, Fin.prod_univ_succ]
  have h0 : ∏ b ∈ Finset.Ioi (0 : Fin (r + 2)), (t (idx b) - t (idx 0)) =
      ∏ c ∈ C, (t c - t u) := by
    have hIoi : Finset.Ioi (0 : Fin (r + 2)) = Finset.univ.map (Fin.succEmb (r + 1)) := by
      ext x
      simp only [Finset.mem_Ioi, Finset.mem_map, Finset.mem_univ, true_and, Fin.succEmb,
        Function.Embedding.coeFn_mk]
      constructor
      · intro hx; obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt hx); exact ⟨j, rfl⟩
      · rintro ⟨j, rfl⟩; exact Fin.succ_pos j
    rw [hIoi, Finset.prod_map]
    have hprod := prod_orderEmbOfFin hC (fun c => t c - t u)
    simpa [idx, Fin.succEmb] using hprod
  have hsucc : ∏ a' : Fin (r + 1), ∏ b ∈ Finset.Ioi a'.succ, (t (idx b) - t (idx a'.succ)) =
      ordVandermonde t C := by
    rw [ordVandermonde_eq_of_card t hC]
    refine Finset.prod_congr rfl fun a' _ => ?_
    have hIoi : Finset.Ioi a'.succ = (Finset.Ioi a').map (Fin.succEmb (r + 1)) := by
      ext x
      simp only [Finset.mem_Ioi, Finset.mem_map, Fin.succEmb, Function.Embedding.coeFn_mk]
      constructor
      · intro hx
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hx))
        exact ⟨j, Fin.succ_lt_succ_iff.mp hx, rfl⟩
      · rintro ⟨j, hj, rfl⟩; exact Fin.succ_lt_succ_iff.mpr hj
    rw [hIoi, Finset.prod_map]
    rfl
  rw [h0, hsucc, mul_comm]

/-- Every affine NRC at the assignment-sum boundary has a nonzero left kernel. -/
theorem affineNrc_chowdhury_kernel_nonzero_boundary {p r e : ℕ} [Fact p.Prime] [CharP K p]
    (hdle : e + 1 ≤ r + 2)
    {t : Fin ((r + 1) + (p - 1) * (e + 1)) → K} (ht : Function.Injective t) :
    ∃ y : Finset (Fin ((r + 1) + (p - 1) * (e + 1))) → K,
      (∃ C : Finset (Fin ((r + 1) + (p - 1) * (e + 1))), C.card = r + 1 ∧ y C ≠ 0) ∧
      InChowdhuryLeftKernel (fun i (j : Fin (r + 2)) => t i ^ (j : ℕ)) e y := by
  let d : ℕ := e + 1
  let m₀ : ℕ := (r + 1) + (p - 1) * d
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hd_pos : 1 ≤ d := by dsimp [d]; omega
  have hd_le_m₀ : d ≤ m₀ := by
    have : 1 * d ≤ (p - 1) * d := Nat.mul_le_mul_right d (by omega)
    dsimp [m₀]; omega
  let E₁ : Fin d ↪ Fin m₀ := ⟨fun j => ⟨j.val, by omega⟩,
    fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let L : Fin d → K[X] := fun j =>
    ∏ l ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (t (E₁ l)))
  let f : Fin d → Fin m₀ → K := fun j x => (L j).eval (t x)
  let μstar : Fin d → ℕ := fun _ => p - 1
  let y : Finset (Fin m₀) → K := fun C =>
    ((ordVandermonde t C) ^ e)⁻¹ * assignSum f μstar (Finset.univ \ C)
  refine ⟨y, ?_, ?_⟩
  · have hm₀_cond : (p - 1) * d + d - 1 ≤ m₀ := by dsimp [m₀, d]; omega
    obtain ⟨Y, hdisj, hYcard, hYne⟩ := exists_assignSum_ne_zero (p := p) hd_pos hm₀_cond ht E₁
    let D : Finset (Fin m₀) := Finset.univ.map E₁ ∪ Y
    have hDcard : D.card = (p - 1) * d := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_univ, Fintype.card_fin,
        hYcard]
      have : p - 2 + 1 = p - 1 := by omega
      calc d + (p - 2) * d = (p - 2 + 1) * d := by ring
        _ = (p - 1) * d := by rw [this]
    let C₀ : Finset (Fin m₀) := Finset.univ \ D
    have hC₀_card : C₀.card = r + 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ, Fintype.card_fin,
        hDcard]
      dsimp [m₀]; omega
    have hcomp : Finset.univ \ C₀ = D := by ext x; simp [C₀]
    have hf_off : ∀ l j : Fin d, l ≠ j → f l (E₁ j) = 0 := by
      intro l j hlj
      simp only [f, L, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hlj.symm, Finset.mem_univ j⟩) (sub_self _)
    have hassign_D : assignSum f μstar D = (∏ j : Fin d, f j (E₁ j)) * assignSum f (fun _ => p - 2) Y := by
      have h := assignSum_union_lagrange (p := p) E₁ f hf_off Finset.univ hdisj
      simpa [μstar, D] using h
    have hf_diag_prod : (∏ j : Fin d, f j (E₁ j)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
      simp only [f, L, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      refine Finset.prod_ne_zero_iff.mpr fun l hl => ?_
      exact sub_ne_zero.mpr (ht.ne (E₁.injective.ne (Finset.mem_erase.mp hl).1.symm))
    refine ⟨C₀, hC₀_card, ?_⟩
    simp only [y, hcomp, hassign_D]
    exact mul_ne_zero (inv_ne_zero (pow_ne_zero e (ordVandermonde_ne_zero ht C₀)))
      (mul_ne_zero hf_diag_prod hYne)
  · intro S U hS hU _
    let D : Finset (Fin m₀) := Finset.univ \ S
    let Q : K[X] := ∏ u ∈ U, (X - Polynomial.C (t u))
    have hQ_deg : Q.natDegree < d := by
      have hle : Q.natDegree ≤ e := by
        calc Q.natDegree ≤ ∑ u ∈ U, (X - Polynomial.C (t u)).natDegree :=
              Polynomial.natDegree_prod_le U _
          _ = e := by simp [hU]
      dsimp [d]; omega
    let pref : K := ∏ u ∈ U, ∏ s ∈ S, (t s - t u)
    let v := fun i (j : Fin (r + 2)) => t i ^ (j : ℕ)
    have hterm : ∀ i ∈ D,
        y (insert i S) * ∏ u ∈ U, detRow v u (insert i S) =
          pref * (assignSum f μstar (D.erase i) * Q.eval (t i)) := by
      intro i hi
      have hiS : i ∉ S := (Finset.mem_sdiff.mp hi).2
      have hcomp : Finset.univ \ insert i S = D.erase i := by
        ext z; simp only [D, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_erase, not_or]
      have hC : (insert i S).card = r + 1 := by rw [Finset.card_insert_of_notMem hiS, hS]
      have hprod : ∏ u ∈ U, detRow v u (insert i S) =
          (ordVandermonde t (insert i S)) ^ e * pref * Q.eval (t i) := by
        have hrew : ∀ u ∈ U, detRow v u (insert i S) =
            (ordVandermonde t (insert i S) * (∏ s ∈ S, (t s - t u))) * (t i - t u) := by
          intro u _
          rw [detRow_affine t u hC, Finset.prod_insert hiS]
          ring
        rw [Finset.prod_congr rfl hrew, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
          Finset.prod_const, hU]
        simp only [pref, Q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      rw [hprod]
      simp only [y, hcomp]
      have hov_ne := pow_ne_zero e (ordVandermonde_ne_zero ht (insert i S))
      field_simp
    change ∑ i ∈ D, y (insert i S) * ∏ u ∈ U, detRow v u (insert i S) = 0
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hQ_lag := poly_eq_sum_lagrange hd_pos (ht.comp E₁.injective) Q hQ_deg
    have hsum0 : ∑ i ∈ D, assignSum f μstar (D.erase i) * Q.eval (t i) = 0 := by
      have heval : ∀ i ∈ D,
          assignSum f μstar (D.erase i) * Q.eval (t i) =
          ∑ j : Fin d,
            (Q.eval (t (E₁ j)) * (∏ l ∈ Finset.univ.erase j, (t (E₁ j) - t (E₁ l)))⁻¹) *
              (assignSum f μstar (D.erase i) * f j i) := by
        intro i _
        conv_lhs => rw [hQ_lag]
        rw [Polynomial.eval_finsetSum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Polynomial.eval_mul, Polynomial.eval_C]
        change assignSum f μstar (D.erase i) * _ = _
        dsimp only [f, L, Function.comp_apply]
        ring
      rw [Finset.sum_congr rfl heval, Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← Finset.mul_sum, sum_assignSum_erase_mul_eq_zero (p := p) f D j, mul_zero]
    rw [hsum0, mul_zero]

/-- Any 11 distinct field elements give an affine NRC with a nonzero
dimension-six Chowdhury kernel in characteristic three. -/
theorem affineNrc_11_kernel [CharP K 3] (emb : Fin 11 ↪ K) :
    ∃ v : Fin 11 → Fin 6 → K, IsArc v ∧ LiesOnNRC v ∧
      ∃ y : Finset (Fin 11) → K, InChowdhuryLeftKernel v 2 y ∧
        ∃ C : Finset (Fin 11), C.card = 5 ∧ y C ≠ 0 := by
  let v : Fin 11 → Fin 6 → K := fun i j => emb i ^ (j : ℕ)
  refine ⟨v, ?_, ?_, ?_⟩
  · intro idx hidx
    change (Matrix.vandermonde (fun i => emb (idx i))).det ≠ 0
    exact Matrix.det_vandermonde_ne_zero_iff.mpr (emb.injective.comp hidx)
  · refine ⟨1, fun _ => 1, emb, fun _ => 1, by simp, fun _ => one_ne_zero, ?_, ?_⟩
    · intro i j h
      simpa using sub_ne_zero.mpr (emb.injective.ne h)
    · intro i
      ext j
      simp [v, homMomentVec]
  · obtain ⟨y, hsupp, hker⟩ := affineNrc_chowdhury_kernel_nonzero_boundary
      (p := 3) (r := 4) (e := 2) (by decide) emb.injective
    exact ⟨y, hker, hsupp⟩

/-- The characteristic-three boundary kernel occurs on an actual 11-point NRC over GF(81). -/
theorem nrc_11_kernel_gf81 :
    ∃ v : Fin 11 → Fin 6 → GaloisField 3 4, IsArc v ∧ LiesOnNRC v ∧
      ∃ y : Finset (Fin 11) → GaloisField 3 4, InChowdhuryLeftKernel v 2 y ∧
        ∃ C : Finset (Fin 11), C.card = 5 ∧ y C ≠ 0 := by
  classical
  let K := GaloisField 3 4
  let _ := Fintype.ofFinite K
  have hcard : Fintype.card K = 81 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 4 (by decide : 4 ≠ 0)]
    decide
  let emb : Fin 11 ↪ K :=
    (Fin.castLEEmb (by rw [hcard]; decide : 11 ≤ Fintype.card K)).trans
      (Fintype.equivFin K).symm.toEmbedding
  exact affineNrc_11_kernel emb

end TruthMines.FanSubfieldObstruction
