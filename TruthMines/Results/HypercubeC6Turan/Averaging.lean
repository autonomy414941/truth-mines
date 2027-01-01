module

public import Mathlib.Tactic.FieldSimp
public import TruthMines.Core.Combinatorics.Hypercube.Averaging
public import TruthMines.Core.Verification.KroneckerPackingSoundness
public import TruthMines.Results.HypercubeC6Turan.Sound

/-!
# Oriented-`Q₄` Double-Counting, Kronecker PSD Averaging, and Exact Finite-`n` Density Bound

Averages `any_c6free_q4_psi_le` over all `n(n-1)(n-2)(n-3)·2^{n-4}` oriented `Q₄`-subcubes of `Qₙ`
(`n ≥ 4`), applying `TruthMines.Core.Verification.KroneckerPacking.gram_quadForm_nonneg` to both the `Q₂ → Q₃` and
`Q₁ → Q₂` integer Gram matrices and `ZeroDensity.dirtyOrientedQ2_density_le` to the dirty-face
penalty, yielding the exact finite-`n` bound:

  `edgeDensity G ≤ 36037459 / 100663296 + 236320301 / (1048576 * (n - 1))`
  `                 + 1394529 / (1048576 * (n - 2)) + 393955 / (1048576 * (n - 3))`

and the clean single-term corollary `edgeDensity G ≤ 179 / 500 + 228 / (n - 3)`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.HypercubeC6Turan

open TruthMines.Core.Verification.HypercubeMask

open TruthMines.Core.Combinatorics.Hypercube

lemma f2RowOfExt_comp {m n : ℕ} (G : SimpleGraph (QVert n)) [DecidableRel G.Adj]
    (E : OrientedSubcube m n) (F : OrientedSubcube 2 m) (c : Fin m) :
    f2RowOfExt G (E.comp F) (E.dirs c) = f2RowOfExt (E.pullback G) F c := by
  unfold f2RowOfExt
  congr 1
  · refine eq_of_bit_eq (show q2Mask ((E.comp F).pullback G) < 2 ^ 4 from q2Mask_lt _)
      (show q2Mask (F.pullback (E.pullback G)) < 2 ^ 4 from q2Mask_lt _) fun k hk => ?_
    rw [q2Mask, bit_graphMaskOfEdges, ite_eq_left (show k < q2Edges.length from hk),
      q2Mask, bit_graphMaskOfEdges, ite_eq_left (show k < q2Edges.length from hk)]
    exact if_congr (by simp only [OrientedSubcube.pullback, OrientedSubcube.comp_vertex, SimpleGraph.comap_adj]) rfl rfl
  · unfold extQ2Mask
    refine Finset.sum_congr rfl fun k _ => ?_
    exact if_congr (by simp only [OrientedSubcube.pullback, extendQ2ToQ3_comp, SimpleGraph.comap_adj]) rfl rfl

lemma q2EdgeCount_comp {m n : ℕ} (G : SimpleGraph (QVert n)) [DecidableRel G.Adj]
    (E : OrientedSubcube m n) (F : OrientedSubcube 2 m) :
    q2EdgeCount G (E.comp F) = q2EdgeCount (E.pullback G) F := by
  unfold q2EdgeCount
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  fin_cases s <;>
    simp only [q2EdgeAdj, OrientedSubcube.comp, OrientedSubcube.pullback,
      Function.Embedding.trans_apply, E.vertex_flip, SimpleGraph.comap_adj]

/-- Exact dirty `Q₂`-face count sum over all oriented `Q₄`-subcubes:
`∑ E : OrientedSubcube 4 n, dirtyQ2Count4 (E.pullback G) = 6 * (n-2)(n-3) * (dirtyOrientedQ2 G).card`. -/
theorem sum_oriented4_dirtyQ2Count {n : ℕ} (G : SimpleGraph (QVert n)) [DecidableRel G.Adj] :
    (∑ E : OrientedSubcube 4 n, dirtyQ2Count4 (E.pullback G)) =
      6 * (n - 2).descFactorial 2 * (dirtyOrientedQ2 G).card := by
  have heq_in : ∀ E : OrientedSubcube 4 n,
      dirtyQ2Count4 (E.pullback G) =
      ∑ idx : Fin 24, if 3 ≤ q2EdgeCount G (E.comp (face2Subcube4 idx)) then 1 else 0 := by
    intro E
    rw [dirtyQ2Count4, Finset.card_filter]
    refine Finset.sum_congr rfl fun idx _ => by rw [q2EdgeCount_comp]
  simp_rw [heq_in]
  rw [← Fintype.sum_prod_type', Fintype.sum_equiv (compFace2Equiv n)
    (fun p => if 3 ≤ q2EdgeCount G (p.1.comp (face2Subcube4 p.2)) then 1 else 0)
    (fun q => if 3 ≤ q2EdgeCount G q.1 then 1 else 0) (fun _ => rfl)]
  rw [Fintype.sum_sigma]
  have hcard_compl : ∀ E2 : OrientedSubcube 2 n,
      Fintype.card {j : Fin n // j ∉ Set.range E2.dirs} = n - 2 := by
    intro E2
    have hrange : (Finset.univ.image E2.dirs).card = 2 := by
      rw [Finset.card_image_of_injective _ E2.dirs.injective, Finset.card_fin]
    have hfilt : (Finset.univ.filter fun j : Fin n => j ∉ Set.range E2.dirs) =
        Finset.univ \ Finset.univ.image E2.dirs := by
      ext j; simp [Set.mem_range]
    rw [Fintype.card_subtype, hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, hrange]
  have hfib : ∀ E2 : OrientedSubcube 2 n,
      (∑ _x : Fin 6 × (Fin 2 ↪ {j : Fin n // j ∉ Set.range E2.dirs}),
        if 3 ≤ q2EdgeCount G E2 then (1 : ℕ) else 0) =
      6 * (n - 2).descFactorial 2 * (if 3 ≤ q2EdgeCount G E2 then 1 else 0) := by
    intro E2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_embedding_eq, Fintype.card_fin, hcard_compl E2, smul_eq_mul]
  simp_rw [hfib, ← Finset.mul_sum, ← Finset.card_filter]
  rfl

/-- Exact `Q₂ → Q₃` Kronecker PSD lower bound over all oriented `Q₄`-subcubes:
`∑ E : OrientedSubcube 4 n, q4Q2Score (q4Mask (E.pullback G)) ≥ -6 * N₂ * (n - 2) * D2_INT`. -/
theorem sum_oriented4_q4Q2Score_ge {n : ℕ} (G : SimpleGraph (QVert n)) [DecidableRel G.Adj] :
    -(6 * (Fintype.card (OrientedSubcube 2 n) : ℤ) * ((n - 2 : ℕ) : ℤ) * (D2_INT : ℤ)) ≤
      ∑ E : OrientedSubcube 4 n, q4Q2Score (q4Mask (E.pullback G)) := by
  have heq_in : ∀ E : OrientedSubcube 4 n,
      q4Q2Score (q4Mask (E.pullback G)) =
      ∑ idx : Fin 24,
        M2 (f2RowOfExt G (E.comp (face2Subcube4 idx)) (E.dirs (face2FixedDirs idx).2))
           (f2RowOfExt G (E.comp (face2Subcube4 idx)) (E.dirs (face2FixedDirs idx).1)) := by
    intro E
    rw [q4Q2Score_eq_sum_face2]
    refine Finset.sum_congr rfl fun idx _ => by
      rw [f2RowOfExt_comp, f2RowOfExt_comp]
  simp_rw [heq_in]
  apply sum_squareFlags_ge (fun E c d => M2 (f2RowOfExt G E c) (f2RowOfExt G E d)) D2_INT
  · intro E
    rw [Finset.sum_comm]
    exact TruthMines.Core.Verification.KroneckerPacking.gram_sum_nonneg (fun a : {j : Fin n // j ∉ Set.range E.dirs} =>
      f2Row (f2RowOfExt G E a.1))
  · intro E c
    exact M2_diag_le_D2 _ (f2RowOfExt_lt G E c)

/-- Exact `Q₁ → Q₂` Kronecker PSD lower bound over all oriented `Q₄`-subcubes (`n ≥ 4`):
`∑ E, ∑ f, q1ScoreQ3(E|_f) ≥ -12 * (n - 3) * (n - 1) * N₁ * D1_INT`. -/
theorem sum_oriented4_q4Q1Score_ge {n : ℕ} (hn : 4 ≤ n)
    (G : SimpleGraph (QVert n)) [DecidableRel G.Adj] :
    -(12 * ((n - 3 : ℕ) : ℤ) * ((n - 1 : ℕ) : ℤ) * (Fintype.card (OrientedSubcube 1 n) : ℤ) * (D1_INT : ℤ)) ≤
      ∑ E : OrientedSubcube 4 n,
        ∑ f : Fin 8,
          q1ScoreQ3 f1EmptyRows f1EdgeRows (facetMask (q4Mask (E.pullback G)) f) := by
  have h2 :
      2 * (∑ E : OrientedSubcube 4 n, ∑ f : Fin 8,
          q1ScoreQ3 f1EmptyRows f1EdgeRows (facetMask (q4Mask (E.pullback G)) f)) =
      ∑ E : OrientedSubcube 4 n, ∑ F : OrientedSubcube 1 4,
        ∑ cA : Fin 4, ∑ cB : Fin 4,
          if cA ≠ F.dirs 0 ∧ cB ≠ F.dirs 0 ∧ cA ≠ cB then
            M1 (q1Bit G (E.comp F)) (extQ1Mask G (E.comp F) (E.dirs cA)) (extQ1Mask G (E.comp F) (E.dirs cB))
          else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun E _ => ?_
    rw [two_mul_q4Q1Score_eq_sum_oriented1]
    refine Finset.sum_congr rfl fun F _ => Finset.sum_congr rfl fun cA _ =>
      Finset.sum_congr rfl fun cB _ => by
        split_ifs
        · rw [q1Bit_comp, extQ1Mask_comp, extQ1Mask_comp]
        · rfl
  have hbound := sum_edgeFlags_ge hn
    (fun E c d => M1 (q1Bit G E) (extQ1Mask G E c) (extQ1Mask G E d)) D1_INT
    (fun E => by
      let S := {j : Fin n // j ≠ E.dirs 0}
      have h (a b : S) :
          M1 (q1Bit G E) (extQ1Mask G E a.1) (extQ1Mask G E b.1) =
            ∑ k, f1Row (q1Bit G E) (extQ1Mask G E a.1) k *
              f1Row (q1Bit G E) (extQ1Mask G E b.1) k :=
        M1_eq_sum_f1Row (q1Bit_lt G E) (extQ1Mask_lt G E a.1) (extQ1Mask_lt G E b.1)
      simp_rw [h]
      exact TruthMines.Core.Verification.KroneckerPacking.gram_sum_nonneg (fun a : S => f1Row (q1Bit G E) (extQ1Mask G E a.1)))
    (fun E c => M1_diag_le_D1 (q1Bit_lt G E) (extQ1Mask_lt G E c))
  rw [← h2] at hbound
  linarith

/-! ## Master Finite-`n` Edge Density Inequality (`n ≥ 4`) -/

/-- Exact three-term finite-`n` edge density bound for every `C₆`-free subgraph `G ≤ Qₙ` (`n ≥ 4`):
`edgeDensity G ≤ 36037459 / 100663296 + 236320301 / (1048576 * (n - 1))`
`                 + 1394529 / (1048576 * (n - 2)) + 393955 / (1048576 * (n - 3))`. -/
theorem hypercube_c6_edge_density_exact {n : ℕ} (hn : 4 ≤ n)
    {G : SimpleGraph (QVert n)} [DecidableRel G.Adj] (hG : IsC6Free G) :
    edgeDensity G ≤
      (TARGET_NUM : ℝ) / (DENOM : ℝ) +
      (G_DIRTY : ℝ) / ((SCALE_S2 : ℝ) * ((n : ℝ) - 1)) +
      (D1_INT : ℝ) / ((SCALE_S2 : ℝ) * ((n : ℝ) - 2)) +
      (D2_INT : ℝ) / ((SCALE_S2 : ℝ) * ((n : ℝ) - 3)) := by
  -- Sum `any_c6free_q4_psi_le` over all `E : OrientedSubcube 4 n`
  have hsum_psi :
      (∑ E : OrientedSubcube 4 n, psiQ4 (q4Mask (E.pullback G))) ≤
      (Fintype.card (OrientedSubcube 4 n) : ℤ) * (TARGET_NUM : ℤ) +
      (G_DIRTY : ℤ) * ((∑ E : OrientedSubcube 4 n, dirtyQ2Count4 (E.pullback G) : ℕ) : ℤ) := by
    calc ∑ E : OrientedSubcube 4 n, psiQ4 (q4Mask (E.pullback G))
        ≤ ∑ E : OrientedSubcube 4 n,
            ((TARGET_NUM : ℤ) + (G_DIRTY : ℤ) * (dirtyQ2Count4 (E.pullback G) : ℤ)) :=
          Finset.sum_le_sum fun E _ => any_c6free_q4_psi_le (pullback_isC6Free hG E)
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← Finset.mul_sum, Nat.cast_sum]
  -- Expand LHS of `hsum_psi` into edge + Q₁ + 4*Q₂ terms
  have hsum_expand :
      (∑ E : OrientedSubcube 4 n, psiQ4 (q4Mask (E.pullback G))) =
      (SCALE_S2 : ℤ) * 3 * (4 * ((n - 1).descFactorial 3 : ℤ) * (edgeCount G : ℤ)) +
      (∑ E : OrientedSubcube 4 n, ∑ f : Fin 8,
        q1ScoreQ3 f1EmptyRows f1EdgeRows (facetMask (q4Mask (E.pullback G)) f)) +
      4 * (∑ E : OrientedSubcube 4 n, q4Q2Score (q4Mask (E.pullback G))) := by
    have hper : ∀ E : OrientedSubcube 4 n,
        psiQ4 (q4Mask (E.pullback G)) =
        (SCALE_S2 : ℤ) * 3 * (edgeCount (E.pullback G) : ℤ) +
        (∑ f : Fin 8, q1ScoreQ3 f1EmptyRows f1EdgeRows (facetMask (q4Mask (E.pullback G)) f)) +
        4 * q4Q2Score (q4Mask (E.pullback G)) := by
      intro E
      unfold psiQ4 q3BaseInt
      simp only [Finset.sum_add_distrib, Int.ofNat_eq_natCast]
      have hedge :
          (∑ f : Fin 8, ((Nat.mul SCALE_S2 (popcountN 12 (facetMask (q4Mask (E.pullback G)) f)) : ℕ) : ℤ)) =
          (SCALE_S2 : ℤ) * 3 * (edgeCount (E.pullback G) : ℤ) := by
        have h1 : ∀ f : Fin 8,
            ((Nat.mul SCALE_S2 (popcountN 12 (facetMask (q4Mask (E.pullback G)) f)) : ℕ) : ℤ) =
            (SCALE_S2 : ℤ) * (popcountN 12 (facetMask (q4Mask (E.pullback G)) f) : ℤ) := fun f =>
          Nat.cast_mul SCALE_S2 _
        simp_rw [h1, ← Finset.mul_sum]
        rw [← Nat.cast_sum, sum_facet_popcount_eq_three, popcount_q4Mask_eq_edgeCount (pullback_isC6Free hG E).1,
          Nat.cast_mul, Nat.cast_ofNat]
        ring
      rw [hedge]
    simp_rw [hper, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 2
    rw [← Nat.cast_sum, sum_oriented4_edgeCount hG.1, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
  have hdirty_eq := sum_oriented4_dirtyQ2Count G
  have hq1_ge := sum_oriented4_q4Q1Score_ge hn G
  have hq2_ge := sum_oriented4_q4Q2Score_ge G
  -- Combine into a single integer inequality and cast to ℝ
  have hint :
      (SCALE_S2 : ℤ) * 12 * ((n - 1).descFactorial 3 : ℤ) * (edgeCount G : ℤ) ≤
      (Fintype.card (OrientedSubcube 4 n) : ℤ) * (TARGET_NUM : ℤ) +
      (G_DIRTY : ℤ) * (6 * ((n - 2).descFactorial 2 : ℤ) * ((dirtyOrientedQ2 G).card : ℤ)) +
      12 * ((n - 3 : ℕ) : ℤ) * ((n - 1 : ℕ) : ℤ) * (Fintype.card (OrientedSubcube 1 n) : ℤ) * (D1_INT : ℤ) +
      24 * (Fintype.card (OrientedSubcube 2 n) : ℤ) * ((n - 2 : ℕ) : ℤ) * (D2_INT : ℤ) := by
    rw [hsum_expand, hdirty_eq, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at hsum_psi
    linarith
  have hreal :
      (SCALE_S2 : ℝ) * 12 * (((n - 1).descFactorial 3 : ℕ) : ℝ) * (edgeCount G : ℝ) ≤
      (Fintype.card (OrientedSubcube 4 n) : ℝ) * (TARGET_NUM : ℝ) +
      (G_DIRTY : ℝ) * (6 * (((n - 2).descFactorial 2 : ℕ) : ℝ) * ((dirtyOrientedQ2 G).card : ℝ)) +
      12 * ((n - 3 : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ) * (Fintype.card (OrientedSubcube 1 n) : ℝ) * (D1_INT : ℝ) +
      24 * (Fintype.card (OrientedSubcube 2 n) : ℝ) * ((n - 2 : ℕ) : ℝ) * (D2_INT : ℝ) := by
    exact_mod_cast hint
  -- Exact cardinality formulas in ℝ
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hn3 : (0 : ℝ) < (n : ℝ) - 3 := by linarith
  have hsub1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hsub2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
  have hsub3 : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; simp
  have hpow1 : (2 : ℝ) ^ (n - 1) = 8 * (2 : ℝ) ^ (n - 4) := by
    have : n - 1 = (n - 4) + 3 := by omega
    rw [this, pow_add]; ring
  have hpow2 : (2 : ℝ) ^ (n - 2) = 4 * (2 : ℝ) ^ (n - 4) := by
    have : n - 2 = (n - 4) + 2 := by omega
    rw [this, pow_add]; ring
  have hdesc2 : (((n - 2).descFactorial 2 : ℕ) : ℝ) = ((n : ℝ) - 2) * ((n : ℝ) - 3) := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_one]
    have : n - 2 - 1 = n - 3 := by omega
    rw [this]; push_cast; rw [hsub2, hsub3]; ring
  have hdesc3 : (((n - 1).descFactorial 3 : ℕ) : ℝ) = ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one]
    have h1 : n - 1 - 1 = n - 2 := by omega
    have h2 : n - 1 - 2 = n - 3 := by omega
    rw [h1, h2]; push_cast; rw [hsub1, hsub2, hsub3]; ring
  have hcard1 : (Fintype.card (OrientedSubcube 1 n) : ℝ) = (n : ℝ) * (8 * (2 : ℝ) ^ (n - 4)) := by
    rw [card_orientedSubcube, Nat.descFactorial_one]; push_cast; rw [hpow1]
  have hcard2 : (Fintype.card (OrientedSubcube 2 n) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * (4 * (2 : ℝ) ^ (n - 4)) := by
    rw [card_orientedSubcube, Nat.descFactorial_succ, Nat.descFactorial_one]
    push_cast; rw [hsub1, hpow2]; ring
  have hcard4 : (Fintype.card (OrientedSubcube 4 n) : ℝ) =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * (2 : ℝ) ^ (n - 4) := by
    rw [card_orientedSubcube, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.descFactorial_succ, Nat.descFactorial_one]
    push_cast; rw [hsub1, hsub2, hsub3]; ring
  -- Apply `dirtyOrientedQ2_density_le` to bound `(dirtyOrientedQ2 G).card`!
  have hdirty_bound : ((dirtyOrientedQ2 G).card : ℝ) ≤
      4 * (n : ℝ) * (4 * (2 : ℝ) ^ (n - 4)) := by
    have hzd := dirtyOrientedQ2_density_le G (by omega) hG
    have hden2 : (0 : ℝ) < (Fintype.card (OrientedSubcube 2 n) : ℝ) := by
      rw [hcard2]; positivity
    rw [div_le_div_iff₀ hden2 hn1] at hzd
    rw [hcard2] at hzd
    have : ((dirtyOrientedQ2 G).card : ℝ) * ((n : ℝ) - 1) ≤
        (4 * (n : ℝ) * (4 * (2 : ℝ) ^ (n - 4))) * ((n : ℝ) - 1) := by linarith
    exact le_of_mul_le_mul_right this hn1
  have hreal2 :
      (SCALE_S2 : ℝ) * 12 * (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) * (edgeCount G : ℝ) ≤
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * (2 : ℝ) ^ (n - 4) * (TARGET_NUM : ℝ) +
      (G_DIRTY : ℝ) * (6 * (((n : ℝ) - 2) * ((n : ℝ) - 3)) * (4 * (n : ℝ) * (4 * (2 : ℝ) ^ (n - 4)))) +
      12 * ((n : ℝ) - 3) * ((n : ℝ) - 1) * ((n : ℝ) * (8 * (2 : ℝ) ^ (n - 4))) * (D1_INT : ℝ) +
      24 * ((n : ℝ) * ((n : ℝ) - 1) * (4 * (2 : ℝ) ^ (n - 4))) * ((n : ℝ) - 2) * (D2_INT : ℝ) := by
    rw [hdesc3, hcard4, hdesc2, hsub3, hsub1, hsub2, hcard1, hcard2] at hreal
    have hg_nonneg : (0 : ℝ) ≤ (G_DIRTY : ℝ) * (6 * (((n : ℝ) - 2) * ((n : ℝ) - 3))) := by positivity
    have hdmul := mul_le_mul_of_nonneg_left hdirty_bound hg_nonneg
    linarith
  -- Divide through by `96 * SCALE_S2 * n * (n - 1) * (n - 2) * (n - 3) * 2^(n - 4)`!
  have hden_eq : (DENOM : ℝ) = 96 * (SCALE_S2 : ℝ) := by
    unfold DENOM SCALE_S2; norm_num
  have hS2_pos : (0 : ℝ) < (SCALE_S2 : ℝ) := by unfold SCALE_S2; norm_num
  have hpow4_pos : (0 : ℝ) < (2 : ℝ) ^ (n - 4) := by positivity
  unfold edgeDensity
  rw [hpow1, hden_eq]
  have hcommon_pos :
      (0 : ℝ) < 96 * (SCALE_S2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * (2 : ℝ) ^ (n - 4) := by
    positivity
  rw [← mul_le_mul_iff_left₀ hcommon_pos]
  have hlhs_simp :
      (edgeCount G : ℝ) / ((n : ℝ) * (8 * (2 : ℝ) ^ (n - 4))) *
        (96 * (SCALE_S2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * (2 : ℝ) ^ (n - 4)) =
      (SCALE_S2 : ℝ) * 12 * (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) * (edgeCount G : ℝ) := by
    field_simp
    ring
  have hrhs_simp :
      ((TARGET_NUM : ℝ) / (96 * (SCALE_S2 : ℝ)) +
       (G_DIRTY : ℝ) / ((SCALE_S2 : ℝ) * ((n : ℝ) - 1)) +
       (D1_INT : ℝ) / ((SCALE_S2 : ℝ) * ((n : ℝ) - 2)) +
       (D2_INT : ℝ) / ((SCALE_S2 : ℝ) * ((n : ℝ) - 3))) *
        (96 * (SCALE_S2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * (2 : ℝ) ^ (n - 4)) =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * (2 : ℝ) ^ (n - 4) * (TARGET_NUM : ℝ) +
      (G_DIRTY : ℝ) * (6 * (((n : ℝ) - 2) * ((n : ℝ) - 3)) * (4 * (n : ℝ) * (4 * (2 : ℝ) ^ (n - 4)))) +
      12 * ((n : ℝ) - 3) * ((n : ℝ) - 1) * ((n : ℝ) * (8 * (2 : ℝ) ^ (n - 4))) * (D1_INT : ℝ) +
      24 * ((n : ℝ) * ((n : ℝ) - 1) * (4 * (2 : ℝ) ^ (n - 4))) * ((n : ℝ) - 2) * (D2_INT : ℝ) := by
    field_simp
    ring
  rw [hlhs_simp, hrhs_simp]
  exact hreal2

end TruthMines.Results.HypercubeC6Turan
