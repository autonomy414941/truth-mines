module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Basic
public import TruthMines.Core.Combinatorics.Hypercube.Geometry
public import TruthMines.Results.HypercubeC10Turan.CertMath
public import TruthMines.Results.HypercubeC10Turan.Defs
public import TruthMines.Results.HypercubeC10Turan.ZeroDensity

/-!
# Hypercube `Q₄` Graph-to-Mask Bridge, Coordinate Expansions, and `Aut(Q₄)` Invariance

Bridges abstract `SimpleGraph (QVert d)` subgraphs and `OrientedSubcube` embeddings from
`Defs.lean`/`ZeroDensity.lean` to the bitmask evaluators in `Core.lean`/`CertMath.lean`:
* Canonical vertex/edge encodings `natToVert`, `vertToNat`, `q2Mask`, `q3Mask`, `q4Mask`.
* Exact facet/face/edge subcube embeddings (`facetSubcube`, `face2Subcube4`, `edge1Subcube3`,
  `extendQ2ToQ3`, `extQ2Mask`, `f2RowOfExt`, `q1Bit`, `extQ1Mask`) with coordinate-expansion
  identities for `edgeCount`, `q1ScoreQ3`, and `q4Q2Score`.
* Full `Aut(Q₄) = S₄ ⋉ (ℤ/2ℤ)⁴` invariance of `IsC10Free`, `HasP5InQ3`, `HasB5InQ4`, and `psiQ4`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.HypercubeC10Turan

open TruthMines.Core.Verification.HypercubeMask

open TruthMines.Core.Combinatorics.Hypercube

/-- Global `F₂` row index for extending `E2 : OrientedSubcube 2 n` in direction `c`. -/
noncomputable def f2RowOfExt {n : ℕ} (G : SimpleGraph (QVert n)) [DecidableRel G.Adj]
    (E2 : OrientedSubcube 2 n) (c : Fin n) : ℕ :=
  f2GlobalIdx (q2Mask (E2.pullback G)) (extQ2Mask G E2 c)

lemma f2RowOfExt_lt {n : ℕ} (G : SimpleGraph (QVert n)) [DecidableRel G.Adj]
    (E2 : OrientedSubcube 2 n) (c : Fin n) : f2RowOfExt G E2 c < GLOBAL_ROW_COUNT :=
  f2GlobalIdx_lt (q2Mask (E2.pullback G)) (extQ2Mask G E2 c)

/-- Exact coordinate expansion of `q4Q2Score (q4Mask K)` in terms of `face2Subcube4` and `f2RowOfExt`. -/
theorem q4Q2Score_eq_sum_face2 (K : SimpleGraph (QVert 4)) [DecidableRel K.Adj] :
    q4Q2Score (q4Mask K) =
      ∑ idx : Fin 24,
        M2 (f2RowOfExt K (face2Subcube4 idx) (face2FixedDirs idx).2)
           (f2RowOfExt K (face2Subcube4 idx) (face2FixedDirs idx).1) := by
  unfold q4Q2Score
  refine Finset.sum_congr rfl fun idx _ => ?_
  dsimp only
  set p := pairings24.getD idx.1 (0, 0, 0, 0)
  set fa : Fin 8 := ⟨p.1 % 8, Nat.mod_lt _ (by decide)⟩
  set lfa : Fin 6 := ⟨p.2.1 % 6, Nat.mod_lt _ (by decide)⟩
  set fb : Fin 8 := ⟨p.2.2.1 % 8, Nat.mod_lt _ (by decide)⟩
  set lfb : Fin 6 := ⟨p.2.2.2 % 6, Nat.mod_lt _ (by decide)⟩
  have hm2A : extractMask (facetMask (q4Mask K) fa) (q3FaceExtEdges.getD lfa.1 ([], [])).1 =
      q2Mask ((face2Subcube4 idx).pullback K) := by
    have hlen4 : (q3FaceExtEdges.getD lfa.1 ([], [])).1.length = 4 := by
      have : ∀ l : Fin 6, (q3FaceExtEdges.getD l.1 ([], [])).1.length = 4 := fun l => by
        fin_cases l <;> decide
      exact this lfa
    refine eq_of_bit_eq (by rw [← hlen4]; exact extractMask_lt _ _)
      (show q2Mask ((face2Subcube4 idx).pullback K) < 2 ^ 4 from q2Mask_lt _) fun k hk => ?_
    have hlen12 : (q4FacetEdges.getD fa.1 []).length = 12 := by
      have : ∀ f : Fin 8, (q4FacetEdges.getD f.1 []).length = 12 := fun f => by fin_cases f <;> decide
      exact this fa
    have hk12 : (q3FaceExtEdges.getD lfa.1 ([], [])).1.getD k 0 < 12 := by
      have : ∀ (l : Fin 6) (j : Fin 4), (q3FaceExtEdges.getD l.1 ([], [])).1.getD j.1 0 < 12 :=
        fun l j => by fin_cases l <;> fin_cases j <;> decide
      exact this lfa ⟨k, hk⟩
    have he32 : (q4FacetEdges.getD fa.1 []).getD ((q3FaceExtEdges.getD lfa.1 ([], [])).1.getD k 0) 0 < 32 := by
      have : ∀ (f : Fin 8) (j : Fin 12), (q4FacetEdges.getD f.1 []).getD j.1 0 < 32 :=
        fun f j => by fin_cases f <;> fin_cases j <;> decide
      exact this fa ⟨_, hk12⟩
    rw [bit_extractMask, ite_eq_left (by omega), facetMask, bit_extractMask, ite_eq_left (by omega),
      q4Mask, bit_graphMaskOfEdges, ite_eq_left (show _ < q4Edges.length from he32),
      q2Mask, bit_graphMaskOfEdges, ite_eq_left (show k < q2Edges.length from hk)]
    have hm := (pairings24_face2_q2_match idx ⟨k, hk⟩).2
    dsimp only at hm
    change (if K.Adj _ _ then 1 else 0) =
      if K.Adj ((face2Subcube4 idx).vertex (natToVert 2 (q2Edges.getD k (0, 0)).1))
               ((face2Subcube4 idx).vertex (natToVert 2 (q2Edges.getD k (0, 0)).2)) then 1 else 0
    rw [face2Subcube4_vertex_eq, face2Subcube4_vertex_eq]
    have hu := natToVert_vertToNat (face2Vertex4 idx (natToVert 2 (q2Edges.getD k (0, 0)).1))
    have hv := natToVert_vertToNat (face2Vertex4 idx (natToVert 2 (q2Edges.getD k (0, 0)).2))
    rw [← hu, ← hv]
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]; exact ite_adj_symm K _ _
  have hm2B : extractMask (facetMask (q4Mask K) fb) (q3FaceExtEdges.getD lfb.1 ([], [])).1 =
      q2Mask ((face2Subcube4 idx).pullback K) := by
    rw [← hm2A]
    have hlen4A : (q3FaceExtEdges.getD lfa.1 ([], [])).1.length = 4 := by
      have : ∀ l : Fin 6, (q3FaceExtEdges.getD l.1 ([], [])).1.length = 4 := fun l => by fin_cases l <;> decide
      exact this lfa
    have hlen4B : (q3FaceExtEdges.getD lfb.1 ([], [])).1.length = 4 := by
      have : ∀ l : Fin 6, (q3FaceExtEdges.getD l.1 ([], [])).1.length = 4 := fun l => by fin_cases l <;> decide
      exact this lfb
    refine eq_of_bit_eq (show extractMask (facetMask (q4Mask K) fb) (q3FaceExtEdges.getD lfb.1 ([], [])).1 < 2 ^ 4 by
        rw [← hlen4B]; exact extractMask_lt _ _)
      (show extractMask (facetMask (q4Mask K) fa) (q3FaceExtEdges.getD lfa.1 ([], [])).1 < 2 ^ 4 by
        rw [← hlen4A]; exact extractMask_lt _ _) fun k hk => ?_
    have hlen12A : (q4FacetEdges.getD fa.1 []).length = 12 := by
      have : ∀ f : Fin 8, (q4FacetEdges.getD f.1 []).length = 12 := fun f => by fin_cases f <;> decide
      exact this fa
    have hlen12B : (q4FacetEdges.getD fb.1 []).length = 12 := by
      have : ∀ f : Fin 8, (q4FacetEdges.getD f.1 []).length = 12 := fun f => by fin_cases f <;> decide
      exact this fb
    have hk12A : (q3FaceExtEdges.getD lfa.1 ([], [])).1.getD k 0 < 12 := by
      have : ∀ (l : Fin 6) (j : Fin 4), (q3FaceExtEdges.getD l.1 ([], [])).1.getD j.1 0 < 12 :=
        fun l j => by fin_cases l <;> fin_cases j <;> decide
      exact this lfa ⟨k, hk⟩
    have hk12B : (q3FaceExtEdges.getD lfb.1 ([], [])).1.getD k 0 < 12 := by
      have : ∀ (l : Fin 6) (j : Fin 4), (q3FaceExtEdges.getD l.1 ([], [])).1.getD j.1 0 < 12 :=
        fun l j => by fin_cases l <;> fin_cases j <;> decide
      exact this lfb ⟨k, hk⟩
    rw [bit_extractMask, ite_eq_left (by omega), facetMask, bit_extractMask, ite_eq_left (by omega),
      bit_extractMask, ite_eq_left (by omega), facetMask, bit_extractMask, ite_eq_left (by omega)]
    have heq := (pairings24_face2_q2_match idx ⟨k, hk⟩).1
    dsimp only at heq
    rw [heq]
  have hemA : extractMask (facetMask (q4Mask K) fa) (q3FaceExtEdges.getD lfa.1 ([], [])).2 =
      extQ2Mask K (face2Subcube4 idx) (face2FixedDirs idx).2 := by
    have hlen8 : (q3FaceExtEdges.getD lfa.1 ([], [])).2.length = 8 := by
      have : ∀ l : Fin 6, (q3FaceExtEdges.getD l.1 ([], [])).2.length = 8 := fun l => by fin_cases l <;> decide
      exact this lfa
    refine eq_of_bit_eq (by rw [← hlen8]; exact extractMask_lt _ _)
      (show extQ2Mask K (face2Subcube4 idx) (face2FixedDirs idx).2 < 2 ^ 8 from extQ2Mask_lt _ _ _) fun k hk => ?_
    have hlen12 : (q4FacetEdges.getD fa.1 []).length = 12 := by
      have : ∀ f : Fin 8, (q4FacetEdges.getD f.1 []).length = 12 := fun f => by fin_cases f <;> decide
      exact this fa
    have hk12 : (q3FaceExtEdges.getD lfa.1 ([], [])).2.getD k 0 < 12 := by
      have : ∀ (l : Fin 6) (j : Fin 8), (q3FaceExtEdges.getD l.1 ([], [])).2.getD j.1 0 < 12 :=
        fun l j => by fin_cases l <;> fin_cases j <;> decide
      exact this lfa ⟨k, hk⟩
    have he32 : (q4FacetEdges.getD fa.1 []).getD ((q3FaceExtEdges.getD lfa.1 ([], [])).2.getD k 0) 0 < 32 := by
      have : ∀ (f : Fin 8) (j : Fin 12), (q4FacetEdges.getD f.1 []).getD j.1 0 < 32 :=
        fun f j => by fin_cases f <;> fin_cases j <;> decide
      exact this fa ⟨_, hk12⟩
    rw [bit_extractMask, ite_eq_left (by omega), facetMask, bit_extractMask, ite_eq_left (by omega),
      q4Mask, bit_graphMaskOfEdges, ite_eq_left (show _ < q4Edges.length from he32),
      bit_extQ2Mask K (face2Subcube4 idx) _ ⟨k, hk⟩,
      extendQ2ToQ3_face2_eq, extendQ2ToQ3_face2_eq]
    have hm := pairings24_face2_extA_match idx ⟨k, hk⟩
    dsimp only at hm
    have hu := natToVert_vertToNat (face2ExtVertex4 idx (face2FixedDirs idx).2
      (natToVert 3 (q3Edges.getD (extInQ3.getD k 0) (0, 0)).1))
    have hv := natToVert_vertToNat (face2ExtVertex4 idx (face2FixedDirs idx).2
      (natToVert 3 (q3Edges.getD (extInQ3.getD k 0) (0, 0)).2))
    dsimp only
    rw [← hu, ← hv]
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]; exact ite_adj_symm K _ _
  have hemB : extractMask (facetMask (q4Mask K) fb) (q3FaceExtEdges.getD lfb.1 ([], [])).2 =
      extQ2Mask K (face2Subcube4 idx) (face2FixedDirs idx).1 := by
    have hlen8 : (q3FaceExtEdges.getD lfb.1 ([], [])).2.length = 8 := by
      have : ∀ l : Fin 6, (q3FaceExtEdges.getD l.1 ([], [])).2.length = 8 := fun l => by fin_cases l <;> decide
      exact this lfb
    refine eq_of_bit_eq (by rw [← hlen8]; exact extractMask_lt _ _)
      (show extQ2Mask K (face2Subcube4 idx) (face2FixedDirs idx).1 < 2 ^ 8 from extQ2Mask_lt _ _ _) fun k hk => ?_
    have hlen12 : (q4FacetEdges.getD fb.1 []).length = 12 := by
      have : ∀ f : Fin 8, (q4FacetEdges.getD f.1 []).length = 12 := fun f => by fin_cases f <;> decide
      exact this fb
    have hk12 : (q3FaceExtEdges.getD lfb.1 ([], [])).2.getD k 0 < 12 := by
      have : ∀ (l : Fin 6) (j : Fin 8), (q3FaceExtEdges.getD l.1 ([], [])).2.getD j.1 0 < 12 :=
        fun l j => by fin_cases l <;> fin_cases j <;> decide
      exact this lfb ⟨k, hk⟩
    have he32 : (q4FacetEdges.getD fb.1 []).getD ((q3FaceExtEdges.getD lfb.1 ([], [])).2.getD k 0) 0 < 32 := by
      have : ∀ (f : Fin 8) (j : Fin 12), (q4FacetEdges.getD f.1 []).getD j.1 0 < 32 :=
        fun f j => by fin_cases f <;> fin_cases j <;> decide
      exact this fb ⟨_, hk12⟩
    rw [bit_extractMask, ite_eq_left (by omega), facetMask, bit_extractMask, ite_eq_left (by omega),
      q4Mask, bit_graphMaskOfEdges, ite_eq_left (show _ < q4Edges.length from he32),
      bit_extQ2Mask K (face2Subcube4 idx) _ ⟨k, hk⟩,
      extendQ2ToQ3_face2_eq, extendQ2ToQ3_face2_eq]
    have hm := pairings24_face2_extB_match idx ⟨k, hk⟩
    dsimp only at hm
    have hu := natToVert_vertToNat (face2ExtVertex4 idx (face2FixedDirs idx).1
      (natToVert 3 (q3Edges.getD (extInQ3.getD k 0) (0, 0)).1))
    have hv := natToVert_vertToNat (face2ExtVertex4 idx (face2FixedDirs idx).1
      (natToVert 3 (q3Edges.getD (extInQ3.getD k 0) (0, 0)).2))
    dsimp only
    rw [← hu, ← hv]
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]; exact ite_adj_symm K _ _
  unfold faceGidx f2RowOfExt
  dsimp only
  rw [hm2A, hm2B, hemA, hemB]

/-- Dirty `Q₃`-facet count of `K` across the 8 facets `facetSubcube` of `Q₄`. -/
noncomputable def dirtyQ3Count4 (K : SimpleGraph (QVert 4)) : ℕ := by
  classical
  exact (Finset.univ.filter fun f : Fin 8 => HasP5InQ3 ((facetSubcube f).pullback K)).card

/-- Exact coordinate expansion of `q1ScoreQ3 (q3Mask K3)` in terms of `edge1Subcube3`. -/
theorem q1ScoreQ3_eq_sum_edge1 (K3 : SimpleGraph (QVert 3)) [DecidableRel K3.Adj] :
    q1ScoreQ3 f1EmptyRows f1EdgeRows (q3Mask K3) =
      ∑ idx : Fin 12,
        M1 (q1Bit K3 (edge1Subcube3 idx))
           (extQ1Mask K3 (edge1Subcube3 idx) (edge1OtherDirs3 idx).1)
           (extQ1Mask K3 (edge1Subcube3 idx) (edge1OtherDirs3 idx).2) := by
  have hgo : q1ScoreQ3 f1EmptyRows f1EdgeRows (q3Mask K3) =
      ∑ idx : Fin 12,
        let item := q3Q1Pairs.getD idx.1 (0, [], [])
        M1 (bit (q3Mask K3) item.1)
           (extractMask (q3Mask K3) item.2.1)
           (extractMask (q3Mask K3) item.2.2) := by
    simp only [q1ScoreQ3, q1ScoreQ3Go, q3Q1Pairs, M1, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    rfl
  rw [hgo]
  refine Finset.sum_congr rfl fun idx _ => ?_
  have hm := q3Q1Pairs_match idx
  rcases hm with ⟨hBase, hAF, hAS, hAT, hBF, hBS, hBT, hi12, hlenA, hlenB, hAlt, hBlt⟩
  set item := q3Q1Pairs.getD idx.1 (0, [], [])
  have hbitBase : bit (q3Mask K3) item.1 = q1Bit K3 (edge1Subcube3 idx) := by
    rw [q3Mask, bit_graphMaskOfEdges, ite_eq_left (show item.1 < q3Edges.length from hi12), q1Bit]
    have hiff := adj_iff_of_vertToNat_pair K3 hBase
    by_cases h : K3.Adj (edge1Subcube3 idx).base (flipCoord (edge1Subcube3 idx).base ((edge1Subcube3 idx).dirs 0))
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]
  have hextA : extractMask (q3Mask K3) item.2.1 =
      extQ1Mask K3 (edge1Subcube3 idx) (edge1OtherDirs3 idx).1 := by
    rw [extractMask_eq_sum]
    have hsum3 : ∑ k : Fin item.2.1.length, bit (q3Mask K3) (item.2.1.getD k.1 0) * 2 ^ k.1 =
        bit (q3Mask K3) (item.2.1.getD 0 0) +
        2 * bit (q3Mask K3) (item.2.1.getD 1 0) +
        4 * bit (q3Mask K3) (item.2.1.getD 2 0) := by
      have heq := Fintype.sum_equiv (finCongr hlenA)
        (fun k : Fin item.2.1.length => bit (q3Mask K3) (item.2.1.getD k.1 0) * 2 ^ k.1)
        (fun k : Fin 3 => bit (q3Mask K3) (item.2.1.getD k.1 0) * 2 ^ k.1)
        (fun _ => rfl)
      rw [heq, Fin.sum_univ_three]
      dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two]
      ring
    rw [hsum3, q3Mask, bit_graphMaskOfEdges, ite_eq_left (show _ < q3Edges.length from hAlt 0 (by decide)),
      bit_graphMaskOfEdges, ite_eq_left (show _ < q3Edges.length from hAlt 1 (by decide)),
      bit_graphMaskOfEdges, ite_eq_left (show _ < q3Edges.length from hAlt 2 (by decide))]
    unfold extQ1Mask; dsimp only
    have hiF := adj_iff_of_vertToNat_pair K3 hAF
    have hiS := adj_iff_of_vertToNat_pair K3 hAS
    have hiT := adj_iff_of_vertToNat_pair K3 hAT
    simp only [← hiF, ← hiS, ← hiT]
    split_ifs <;> omega
  have hextB : extractMask (q3Mask K3) item.2.2 =
      extQ1Mask K3 (edge1Subcube3 idx) (edge1OtherDirs3 idx).2 := by
    rw [extractMask_eq_sum]
    have hsum3 : ∑ k : Fin item.2.2.length, bit (q3Mask K3) (item.2.2.getD k.1 0) * 2 ^ k.1 =
        bit (q3Mask K3) (item.2.2.getD 0 0) +
        2 * bit (q3Mask K3) (item.2.2.getD 1 0) +
        4 * bit (q3Mask K3) (item.2.2.getD 2 0) := by
      have heq := Fintype.sum_equiv (finCongr hlenB)
        (fun k : Fin item.2.2.length => bit (q3Mask K3) (item.2.2.getD k.1 0) * 2 ^ k.1)
        (fun k : Fin 3 => bit (q3Mask K3) (item.2.2.getD k.1 0) * 2 ^ k.1)
        (fun _ => rfl)
      rw [heq, Fin.sum_univ_three]
      dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two]
      ring
    rw [hsum3, q3Mask, bit_graphMaskOfEdges, ite_eq_left (show _ < q3Edges.length from hBlt 0 (by decide)),
      bit_graphMaskOfEdges, ite_eq_left (show _ < q3Edges.length from hBlt 1 (by decide)),
      bit_graphMaskOfEdges, ite_eq_left (show _ < q3Edges.length from hBlt 2 (by decide))]
    unfold extQ1Mask; dsimp only
    have hiF := adj_iff_of_vertToNat_pair K3 hBF
    have hiS := adj_iff_of_vertToNat_pair K3 hBS
    have hiT := adj_iff_of_vertToNat_pair K3 hBT
    simp only [← hiF, ← hiS, ← hiT]
    split_ifs <;> omega
  dsimp only
  rw [hbitBase, hextA, hextB]

lemma comap_hasP5InQ3_imp (g : AutQ 3) {K3 : SimpleGraph (QVert 3)}
    (h : HasP5InQ3 (g.comap K3)) : HasP5InQ3 K3 := by
  rcases h with ⟨f, a0, hf5, hA, hB, hC, hD, hE⟩
  refine ⟨f.trans g.equiv.toEmbedding, g.perm.symm a0, ?_, hA, hB, hC, hD, hE⟩
  change g.apply (f 5) = flipCoord (g.apply (f 0)) (g.perm.symm a0)
  rw [hf5, g.apply_flipCoord]

lemma comap_hasP5InQ3_iff (g : AutQ 3) (K3 : SimpleGraph (QVert 3)) :
    HasP5InQ3 (g.comap K3) ↔ HasP5InQ3 K3 :=
  ⟨(comap_hasP5InQ3_imp g), fun h => by
    rw [← g.comap_inv_comap K3] at h
    exact (comap_hasP5InQ3_imp g.inv) h⟩

lemma comap_hasB5InQ4_imp (g : AutQ 4) {K4 : SimpleGraph (QVert 4)}
    (h : HasB5InQ4 (g.comap K4)) : HasB5InQ4 K4 := by
  rcases h with ⟨j, dA, dB, dC, u, hAj, hBj, hCj, hAB, hAC, hBC, h1, h2, h3, h4, h5⟩
  refine ⟨g.perm.symm j, g.perm.symm dA, g.perm.symm dB, g.perm.symm dC, g.apply u,
    g.perm.symm.injective.ne hAj, g.perm.symm.injective.ne hBj, g.perm.symm.injective.ne hCj,
    g.perm.symm.injective.ne hAB, g.perm.symm.injective.ne hAC, g.perm.symm.injective.ne hBC, ?_⟩
  dsimp only [AutQ.comap, SimpleGraph.comap] at h1 h2 h3 h4 h5
  simp only [g.apply_flipCoord] at h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

lemma comap_hasB5InQ4_iff (g : AutQ 4) (K4 : SimpleGraph (QVert 4)) :
    HasB5InQ4 (g.comap K4) ↔ HasB5InQ4 K4 :=
  ⟨(comap_hasB5InQ4_imp g), fun h => by
    rw [← g.comap_inv_comap K4] at h
    exact (comap_hasB5InQ4_imp g.inv) h⟩

lemma M2_f2RowOfExt_swap {n : ℕ} (G : SimpleGraph (QVert n)) [DecidableRel G.Adj]
    (E2 : OrientedSubcube 2 n) (cA cB : Fin n) :
    M2 (f2RowOfExt G (swapOrientedQ2 E2) cA) (f2RowOfExt G (swapOrientedQ2 E2) cB) =
      M2 (f2RowOfExt G E2 cA) (f2RowOfExt G E2 cB) := by
  have hp2 : (q2AutEdgePerms.getD q2SwapIdx.1 []).length = 4 ∧
      ∀ k < 4, k ∈ q2AutEdgePerms.getD q2SwapIdx.1 [] := by decide
  have hpe : (q2ExtPerms.getD q2SwapIdx.1 []).length = 8 ∧
      ∀ k < 8, k ∈ q2ExtPerms.getD q2SwapIdx.1 [] := by decide
  have hm2 : q2Perm q2SwapIdx.1 (q2Mask ((swapOrientedQ2 E2).pullback G)) = q2Mask (E2.pullback G) := by
    refine eq_of_bit_eq (permMask_perm_spec hp2.1 hp2.2 _).1
      (show q2Mask (E2.pullback G) < 2 ^ 4 from q2Mask_lt _) fun j hj => ?_
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp (hp2.2 j hj)
    have hk4 : k < 4 := hp2.1 ▸ hk
    have hkd : (q2AutEdgePerms.getD q2SwapIdx.1 []).getD k 0 = j := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]; exact hget
    rw [← hkd]
    unfold q2Perm
    rw [(permMask_perm_spec hp2.1 hp2.2 _).2 ⟨k, hk4⟩, q2Mask, bit_graphMaskOfEdges,
      ite_eq_left (show (⟨k, hk4⟩ : Fin 4).1 < q2Edges.length from hk4),
      q2Mask, bit_graphMaskOfEdges,
      ite_eq_left (show (q2AutEdgePerms.getD q2SwapIdx.1 []).getD k 0 < q2Edges.length from by change _ < 4; omega)]
    have hm := q2Swap_edge_match ⟨k, hk4⟩
    dsimp only at hm
    change (if G.Adj ((swapOrientedQ2 E2).vertex _) ((swapOrientedQ2 E2).vertex _) then 1 else 0) =
      if G.Adj (E2.vertex _) (E2.vertex _) then 1 else 0
    rw [swapOrientedQ2_vertex, swapOrientedQ2_vertex]
    have hu := natToVert_vertToNat (fun i : Fin 2 => natToVert 2 (q2Edges.getD k (0, 0)).1 ⟨1 - i.1, by omega⟩)
    have hv := natToVert_vertToNat (fun i : Fin 2 => natToVert 2 (q2Edges.getD k (0, 0)).2 ⟨1 - i.1, by omega⟩)
    rw [← hu, ← hv]
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]; exact ite_adj_symm G _ _
  have hext : ∀ c : Fin n, extPerm q2SwapIdx.1 (extQ2Mask G (swapOrientedQ2 E2) c) = extQ2Mask G E2 c := by
    intro c
    refine eq_of_bit_eq (permMask_perm_spec hpe.1 hpe.2 _).1
      (show extQ2Mask G E2 c < 2 ^ 8 from extQ2Mask_lt _ _ _) fun j hj => ?_
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp (hpe.2 j hj)
    have hk8 : k < 8 := hpe.1 ▸ hk
    have hkd : (q2ExtPerms.getD q2SwapIdx.1 []).getD k 0 = j := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]; exact hget
    rw [← hkd]
    unfold extPerm
    rw [(permMask_perm_spec hpe.1 hpe.2 _).2 ⟨k, hk8⟩,
      bit_extQ2Mask G (swapOrientedQ2 E2) c ⟨k, hk8⟩,
      bit_extQ2Mask G E2 c ⟨_, by omega⟩]
    have hm := q2Swap_ext_match ⟨k, hk8⟩
    dsimp only at hm
    have hsw : ∀ x : QVert 3, extendQ2ToQ3 (swapOrientedQ2 E2) c x =
        extendQ2ToQ3 E2 c (fun i => if i.1 = 0 then x 1 else if i.1 = 1 then x 0 else x 2) := by
      intro x
      unfold extendQ2ToQ3
      dsimp only
      rw [swapOrientedQ2_vertex]
      have harg : (fun i : Fin 2 => x ⟨(⟨1 - i.1, by omega⟩ : Fin 2).1, by omega⟩) =
          (fun i : Fin 2 => if i.1 = 0 then x 1 else if i.1 = 1 then x 0 else x 2) := by
        ext i; fin_cases i <;> rfl
      rw [harg]
      by_cases hx2 : x 2 = true
      · simp only [hx2, Fin.val_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
      · simp only [hx2, Fin.val_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Bool.false_eq_true, ↓reduceIte]
    rw [hsw, hsw]
    have hu := natToVert_vertToNat (fun i : Fin 3 =>
      if i.1 = 0 then natToVert 3 (q3Edges.getD (extInQ3.getD k 0) (0, 0)).1 1
      else if i.1 = 1 then natToVert 3 (q3Edges.getD (extInQ3.getD k 0) (0, 0)).1 0
      else natToVert 3 (q3Edges.getD (extInQ3.getD k 0) (0, 0)).1 2)
    have hv := natToVert_vertToNat (fun i : Fin 3 =>
      if i.1 = 0 then natToVert 3 (q3Edges.getD (extInQ3.getD k 0) (0, 0)).2 1
      else if i.1 = 1 then natToVert 3 (q3Edges.getD (extInQ3.getD k 0) (0, 0)).2 0
      else natToVert 3 (q3Edges.getD (extInQ3.getD k 0) (0, 0)).2 2)
    rw [← hu, ← hv]
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]; exact ite_adj_symm G _ _
  unfold f2RowOfExt
  rw [← hm2, ← hext cA, ← hext cB]
  exact (M2_autQ2_inv (q2Mask_lt _) (by decide : q2SwapIdx.1 < 8)).symm

lemma M2_f2RowOfExt_comap {d : ℕ} (g : AutQ d) (K : SimpleGraph (QVert d)) [DecidableRel K.Adj]
    (E2 : OrientedSubcube 2 d) (cA cB : Fin d) :
    M2 (f2RowOfExt (g.comap K) E2 cA) (f2RowOfExt (g.comap K) E2 cB) =
      M2 (f2RowOfExt K (g.actSubcube E2) (g.perm.symm cA))
         (f2RowOfExt K (g.actSubcube E2) (g.perm.symm cB)) := by
  set fA := g.flip (g.perm.symm (E2.dirs 0))
  set fB := g.flip (g.perm.symm (E2.dirs 1))
  set h := q2FlipIdx fA fB
  have hp2 := q2FlipIdx_edge_perm fA fB
  have hpe := q2FlipIdx_ext_perm fA fB
  have hm2 : q2Perm h.1 (q2Mask (E2.pullback (g.comap K))) = q2Mask ((g.actSubcube E2).pullback K) := by
    refine eq_of_bit_eq (permMask_perm_spec hp2.1 hp2.2 _).1
      (show q2Mask ((g.actSubcube E2).pullback K) < 2 ^ 4 from q2Mask_lt _) fun j hj => ?_
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp (hp2.2 j hj)
    have hk4 : k < 4 := hp2.1 ▸ hk
    have hkd : (q2AutEdgePerms.getD h.1 []).getD k 0 = j := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]; exact hget
    rw [← hkd]
    unfold q2Perm
    rw [(permMask_perm_spec hp2.1 hp2.2 _).2 ⟨k, hk4⟩, q2Mask, bit_graphMaskOfEdges,
      ite_eq_left (show (⟨k, hk4⟩ : Fin 4).1 < q2Edges.length from hk4),
      q2Mask, bit_graphMaskOfEdges,
      ite_eq_left (show (q2AutEdgePerms.getD h.1 []).getD k 0 < q2Edges.length from by change _ < 4; omega)]
    have hm := q2Flip_edge_match fA fB ⟨k, hk4⟩
    dsimp only at hm
    change (if K.Adj (g.apply (E2.vertex _)) (g.apply (E2.vertex _)) then 1 else 0) =
      if K.Adj ((g.actSubcube E2).vertex _) ((g.actSubcube E2).vertex _) then 1 else 0
    rw [g.apply_vertex_eq, g.apply_vertex_eq]
    have hfl : ∀ x : QVert 2,
        (fun i : Fin 2 => xor (x i) (g.flip (g.perm.symm (E2.dirs i)))) =
        (fun i : Fin 2 => xor (x i) (if i.1 = 0 then fA else fB)) := fun x => by
      ext i; fin_cases i <;> rfl
    rw [hfl, hfl,
      ← natToVert_vertToNat (fun i : Fin 2 => xor (natToVert 2 (q2Edges.getD k (0, 0)).1 i) (if i.1 = 0 then fA else fB)),
      ← natToVert_vertToNat (fun i : Fin 2 => xor (natToVert 2 (q2Edges.getD k (0, 0)).2 i) (if i.1 = 0 then fA else fB))]
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]; exact ite_adj_symm K _ _
  have hext : ∀ c : Fin d,
      extPerm h.1 (extQ2Mask (g.comap K) E2 c) = extQ2Mask K (g.actSubcube E2) (g.perm.symm c) := by
    intro c
    refine eq_of_bit_eq (permMask_perm_spec hpe.1 hpe.2 _).1
      (show extQ2Mask K (g.actSubcube E2) (g.perm.symm c) < 2 ^ 8 from extQ2Mask_lt _ _ _) fun j hj => ?_
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp (hpe.2 j hj)
    have hk8 : k < 8 := hpe.1 ▸ hk
    have hkd : (q2ExtPerms.getD h.1 []).getD k 0 = j := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]; exact hget
    rw [← hkd]
    unfold extPerm
    rw [(permMask_perm_spec hpe.1 hpe.2 _).2 ⟨k, hk8⟩,
      bit_extQ2Mask (g.comap K) E2 c ⟨k, hk8⟩,
      bit_extQ2Mask K (g.actSubcube E2) (g.perm.symm c) ⟨_, by omega⟩]
    have hm := q2Flip_ext_match fA fB ⟨k, hk8⟩
    dsimp only at hm
    have hfl3 : ∀ x : QVert 3,
        g.apply (extendQ2ToQ3 E2 c x) =
          extendQ2ToQ3 (g.actSubcube E2) (g.perm.symm c)
            (fun i => if i.1 = 0 then xor (x 0) fA else if i.1 = 1 then xor (x 1) fB else x 2) := by
      intro x
      unfold extendQ2ToQ3
      dsimp only
      have harg : (fun i : Fin 2 => xor (x ⟨i.1, by omega⟩) (g.flip (g.perm.symm (E2.dirs i)))) =
          (fun i : Fin 2 => if i.1 = 0 then xor (x 0) fA else if i.1 = 1 then xor (x 1) fB else x 2) := by
        ext i; fin_cases i <;> rfl
      by_cases hx2 : x 2 = true
      · simp only [hx2, Fin.val_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte,
          g.apply_flipCoord, g.apply_vertex_eq, harg]
      · simp only [hx2, Fin.val_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Bool.false_eq_true,
          ↓reduceIte, g.apply_vertex_eq, harg]
    change (if K.Adj (g.apply (extendQ2ToQ3 E2 c _)) (g.apply (extendQ2ToQ3 E2 c _)) then 1 else 0) = _
    rw [hfl3, hfl3]
    have hu := natToVert_vertToNat (fun i : Fin 3 =>
      if i.1 = 0 then xor (natToVert 3 (q3Edges.getD (extInQ3.getD k 0) (0, 0)).1 0) fA
      else if i.1 = 1 then xor (natToVert 3 (q3Edges.getD (extInQ3.getD k 0) (0, 0)).1 1) fB
      else natToVert 3 (q3Edges.getD (extInQ3.getD k 0) (0, 0)).1 2)
    have hv := natToVert_vertToNat (fun i : Fin 3 =>
      if i.1 = 0 then xor (natToVert 3 (q3Edges.getD (extInQ3.getD k 0) (0, 0)).2 0) fA
      else if i.1 = 1 then xor (natToVert 3 (q3Edges.getD (extInQ3.getD k 0) (0, 0)).2 1) fB
      else natToVert 3 (q3Edges.getD (extInQ3.getD k 0) (0, 0)).2 2)
    rw [← hu, ← hv]
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]; exact ite_adj_symm K _ _
  unfold f2RowOfExt
  rw [← hm2, ← hext cA, ← hext cB]
  exact (M2_autQ2_inv (q2Mask_lt _) h.2).symm

theorem two_mul_q4Q2Score_eq_sum_oriented2 (K : SimpleGraph (QVert 4)) [DecidableRel K.Adj] :
    2 * q4Q2Score (q4Mask K) =
      ∑ E2 : OrientedSubcube 2 4,
        M2 (f2RowOfExt K E2 (otherDirs2 E2).2) (f2RowOfExt K E2 (otherDirs2 E2).1) := by
  rw [← Fintype.sum_equiv face2PairEquiv _ _ (fun _ => rfl), Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, face2PairEquiv, Equiv.ofBijective_apply, ↓reduceIte,
    Bool.false_eq_true, (otherDirs2_face2 _).1, (otherDirs2_face2 _).2,
    M2_f2RowOfExt_swap, q4Q2Score_eq_sum_face2]
  rw [Finset.sum_add_distrib, two_mul]

theorem q4Q2Score_autQ4_inv (g : AutQ 4) (K : SimpleGraph (QVert 4)) [DecidableRel K.Adj] :
    q4Q2Score (q4Mask (g.comap K)) = q4Q2Score (q4Mask K) := by
  have h2 : 2 * q4Q2Score (q4Mask (g.comap K)) = 2 * q4Q2Score (q4Mask K) := by
    rw [two_mul_q4Q2Score_eq_sum_oriented2, two_mul_q4Q2Score_eq_sum_oriented2]
    refine Fintype.sum_equiv g.actSubcubeEquiv _ _ fun E2 => ?_
    dsimp only [AutQ.actSubcubeEquiv, Equiv.coe_fn_mk]
    rw [M2_f2RowOfExt_comap]
    rcases otherDirs2_act g E2 with h | h
    · rw [h]
    · rw [h, M2_symm]
  omega

/-- Exact `AutQ 4`-manifestly-invariant expansion of `2 * ∑ f : Fin 8, q1ScoreQ3 (facetMask m f)`. -/
theorem two_mul_q4Q1Score_eq_sum_oriented1 (K : SimpleGraph (QVert 4)) [DecidableRel K.Adj] :
    2 * (∑ f : Fin 8, q1ScoreQ3 f1EmptyRows f1EdgeRows (facetMask (q4Mask K) f)) =
      ∑ E1 : OrientedSubcube 1 4, ∑ cA : Fin 4, ∑ cB : Fin 4,
        if cA ≠ E1.dirs 0 ∧ cB ≠ E1.dirs 0 ∧ cA ≠ cB then
          M1 (q1Bit K E1) (extQ1Mask K E1 cA) (extQ1Mask K E1 cB)
        else 0 := by
  have hlhs :
      ∑ f : Fin 8, q1ScoreQ3 f1EmptyRows f1EdgeRows (facetMask (q4Mask K) f) =
      ∑ f : Fin 8, ∑ idx : Fin 12,
        M1 (q1Bit K (q4FacetEdgeSub1 f idx))
           (extQ1Mask K (q4FacetEdgeSub1 f idx) ((facetSubcube f).dirs (edge1OtherDirs3 idx).1))
           (extQ1Mask K (q4FacetEdgeSub1 f idx) ((facetSubcube f).dirs (edge1OtherDirs3 idx).2)) := by
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [facetMask_q4Mask_eq, q1ScoreQ3_eq_sum_edge1]
    refine Finset.sum_congr rfl fun idx _ => ?_
    have hflip : ∀ (v : QVert 3) (i : Fin 3),
        (facetSubcube f).vertex (flipCoord v i) =
          flipCoord ((facetSubcube f).vertex v) ((facetSubcube f).dirs i) :=
      fun v i => (facetSubcube f).vertex_flip v i
    dsimp only [q1Bit, extQ1Mask, OrientedSubcube.pullback, q4FacetEdgeSub1, SimpleGraph.comap]
    simp only [Function.Embedding.trans_apply, hflip]
  have hrhs_eq :
      (∑ E1 : OrientedSubcube 1 4, ∑ cA : Fin 4, ∑ cB : Fin 4,
        if cA ≠ E1.dirs 0 ∧ cB ≠ E1.dirs 0 ∧ cA ≠ cB then
          M1 (q1Bit K E1) (extQ1Mask K E1 cA) (extQ1Mask K E1 cB)
        else 0) =
      ∑ t ∈ q4Q1ValidTriples, M1 (q1Bit K t.1) (extQ1Mask K t.1 t.2.1) (extQ1Mask K t.1 t.2.2) := by
    unfold q4Q1ValidTriples
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Fintype.sum_prod_type]
  rw [hlhs, hrhs_eq]
  have hdouble :
      2 * (∑ f : Fin 8, ∑ idx : Fin 12,
        M1 (q1Bit K (q4FacetEdgeSub1 f idx))
           (extQ1Mask K (q4FacetEdgeSub1 f idx) ((facetSubcube f).dirs (edge1OtherDirs3 idx).1))
           (extQ1Mask K (q4FacetEdgeSub1 f idx) ((facetSubcube f).dirs (edge1OtherDirs3 idx).2))) =
      ∑ q : (Fin 8 × Fin 12) × Bool,
        M1 (q1Bit K (q4Q1ToTriple q).1)
           (extQ1Mask K (q4Q1ToTriple q).1 (q4Q1ToTriple q).2.1)
           (extQ1Mask K (q4Q1ToTriple q).1 (q4Q1ToTriple q).2.2) := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Fintype.sum_bool, two_mul]
    dsimp only [q4Q1ToTriple]
    simp only [↓reduceIte, Bool.false_eq_true, M1_symm]
  rw [hdouble]
  exact Finset.sum_bij (fun q _ => q4Q1ToTriple q) (fun q _ => q4Q1ToTriple_mem q)
    (fun _ _ _ _ h => q4Q1ToTriple_inj h) q4Q1ToTriple_surj (fun _ _ => rfl)

theorem q4Q1Score_autQ4_inv (g : AutQ 4) (K : SimpleGraph (QVert 4)) [DecidableRel K.Adj] :
    ∑ f : Fin 8, q1ScoreQ3 f1EmptyRows f1EdgeRows (facetMask (q4Mask (g.comap K)) f) =
      ∑ f : Fin 8, q1ScoreQ3 f1EmptyRows f1EdgeRows (facetMask (q4Mask K) f) := by
  have h2 :
      2 * (∑ f : Fin 8, q1ScoreQ3 f1EmptyRows f1EdgeRows (facetMask (q4Mask (g.comap K)) f)) =
      2 * (∑ f : Fin 8, q1ScoreQ3 f1EmptyRows f1EdgeRows (facetMask (q4Mask K) f)) := by
    rw [two_mul_q4Q1Score_eq_sum_oriented1, two_mul_q4Q1Score_eq_sum_oriented1]
    refine Fintype.sum_equiv g.actSubcubeEquiv _ _ fun E1 => ?_
    refine Fintype.sum_equiv g.perm.symm _ _ fun cA => ?_
    refine Fintype.sum_equiv g.perm.symm _ _ fun cB => ?_
    have hact_eq : g.actSubcubeEquiv E1 = g.actSubcube E1 := rfl
    rw [hact_eq]
    have hcond : (cA ≠ E1.dirs 0 ∧ cB ≠ E1.dirs 0 ∧ cA ≠ cB) ↔
        (g.perm.symm cA ≠ (g.actSubcube E1).dirs 0 ∧
         g.perm.symm cB ≠ (g.actSubcube E1).dirs 0 ∧
         g.perm.symm cA ≠ g.perm.symm cB) := by
      simp [AutQ.actSubcube, g.perm.symm.injective.ne_iff]
    by_cases hc : cA ≠ E1.dirs 0 ∧ cB ≠ E1.dirs 0 ∧ cA ≠ cB
    · rw [ite_eq_left hc, ite_eq_left (hcond.mp hc)]
      set E1' := g.actSubcube E1
      set d0' := g.perm.symm (E1.dirs 0)
      have hd0'_eq : E1'.dirs 0 = d0' := rfl
      have hu : g.apply E1.base = if g.flip d0' then flipCoord E1'.base d0' else E1'.base := by
        have h1 := g.apply_vertex_eq E1 (fun _ => false)
        rw [E1.vertex_false] at h1
        rw [h1]
        cases hf : g.flip d0'
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have : (fun i : Fin 1 => xor false (g.flip (g.perm.symm (E1.dirs i)))) = (fun _ => false) := by
            ext i; fin_cases i; simp [d0', hf]
          rw [this, E1'.vertex_false]
        · simp only [↓reduceIte]
          have : (fun i : Fin 1 => xor false (g.flip (g.perm.symm (E1.dirs i)))) =
              flipCoord (fun _ => false) 0 := by
            ext i; fin_cases i; simp [d0', hf, flipCoord]
          rw [this, E1'.vertex_flip, E1'.vertex_false, hd0'_eq]
      have hv : g.apply (flipCoord E1.base (E1.dirs 0)) =
          if g.flip d0' then E1'.base else flipCoord E1'.base d0' := by
        rw [g.apply_flipCoord, hu]
        cases g.flip d0'
        · simp [d0']
        · simp [d0', flipCoord_flipCoord]
      have hbit : q1Bit (g.comap K) E1 = q1Bit K E1' := by
        simp only [q1Bit, AutQ.comap, hu, hv, hd0'_eq, SimpleGraph.comap_adj]
        cases g.flip d0'
        · rfl
        · simp only [↓reduceIte]
          exact ite_adj_symm K _ _
      have hd0'_def : g.perm.symm (E1.dirs 0) = d0' := rfl
      have hext : ∀ c : Fin 4,
          extQ1Mask (g.comap K) E1 c =
            if g.flip d0' then swapExt3 (extQ1Mask K E1' (g.perm.symm c))
            else extQ1Mask K E1' (g.perm.symm c) := by
        intro c
        simp only [extQ1Mask, AutQ.comap, g.apply_flipCoord, hu, hd0'_eq, hd0'_def, SimpleGraph.comap_adj]
        cases g.flip d0'
        · simp only [Bool.false_eq_true, ↓reduceIte]
        · simp only [↓reduceIte, flipCoord_flipCoord]
          have hsym : K.Adj (flipCoord (flipCoord E1'.base d0') (g.perm.symm c))
              (flipCoord E1'.base (g.perm.symm c)) ↔
            K.Adj (flipCoord E1'.base (g.perm.symm c))
              (flipCoord (flipCoord E1'.base d0') (g.perm.symm c)) :=
            ⟨K.adj_symm, K.adj_symm⟩
          simp only [hsym]
          by_cases h1 : K.Adj E1'.base (flipCoord E1'.base (g.perm.symm c)) <;>
          by_cases h2 : K.Adj (flipCoord E1'.base d0') (flipCoord (flipCoord E1'.base d0') (g.perm.symm c)) <;>
          by_cases h3 : K.Adj (flipCoord E1'.base (g.perm.symm c)) (flipCoord (flipCoord E1'.base d0') (g.perm.symm c)) <;>
          (simp [h1, h2, h3, swapExt3, bit]; try decide)
      rw [hbit, hext cA, hext cB]
      cases g.flip d0'
      · simp only [Bool.false_eq_true, ↓reduceIte]
      · simp only [↓reduceIte]
        exact M1_swapExt3 (q1Bit_lt K E1') (extQ1Mask_lt K E1' _) (extQ1Mask_lt K E1' _)
    · rw [ite_eq_right hc, ite_eq_right (fun h' => hc (hcond.mpr h'))]
  omega

/-- Full `Aut(Q₄)` invariance of `psiQ4 (q4Mask K)` for every subgraph `K ≤ hypercubeGraph 4`. -/
theorem psiQ4_autQ4_inv (g : AutQ 4) {K : SimpleGraph (QVert 4)} [DecidableRel K.Adj]
    (hK : K ≤ hypercubeGraph 4) :
    psiQ4 (q4Mask (g.comap K)) = psiQ4 (q4Mask K) := by
  have hK' : g.comap K ≤ hypercubeGraph 4 := g.comap_le_hypercube hK
  unfold psiQ4 q3BaseInt
  simp only [Finset.sum_add_distrib, Int.ofNat_eq_natCast]
  have hedge :
      (∑ f : Fin 8, ((Nat.mul SCALE_S2 (popcountN 12 (facetMask (q4Mask (g.comap K)) f)) : ℕ) : ℤ)) =
      (∑ f : Fin 8, ((Nat.mul SCALE_S2 (popcountN 12 (facetMask (q4Mask K) f)) : ℕ) : ℤ)) := by
    have h1 : ∀ (G : SimpleGraph (QVert 4)) [DecidableRel G.Adj],
        G ≤ hypercubeGraph 4 →
        (∑ f : Fin 8, ((Nat.mul SCALE_S2 (popcountN 12 (facetMask (q4Mask G) f)) : ℕ) : ℤ)) =
          (SCALE_S2 : ℤ) * (3 * (edgeCount G : ℤ)) := by
      intro G _ hG
      have hterm : ∀ f : Fin 8,
          ((Nat.mul SCALE_S2 (popcountN 12 (facetMask (q4Mask G) f)) : ℕ) : ℤ) =
          (SCALE_S2 : ℤ) * (popcountN 12 (facetMask (q4Mask G) f) : ℤ) := fun f => by
        change ((SCALE_S2 * popcountN 12 (facetMask (q4Mask G) f) : ℕ) : ℤ) = _
        rw [Nat.cast_mul]
      simp_rw [hterm, ← Finset.mul_sum, ← Nat.cast_sum]
      rw [sum_facet_popcount_eq_three, popcount_q4Mask_eq_edgeCount hG, Nat.cast_mul]
      rfl
    rw [h1 (g.comap K) hK', h1 K hK, g.comap_edgeCount K]
  rw [hedge, q4Q1Score_autQ4_inv g K, q4Q2Score_autQ4_inv g K]

end TruthMines.Results.HypercubeC10Turan
