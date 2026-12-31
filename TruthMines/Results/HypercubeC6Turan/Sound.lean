module

public import TruthMines.Core.Combinatorics.Hypercube.Automorphisms
public import TruthMines.Results.HypercubeC6Turan.Geometry
public import TruthMines.Results.HypercubeC6Turan.ShardDoubleClawLow
public import TruthMines.Results.HypercubeC6Turan.ShardDoubleClawMid
public import TruthMines.Results.HypercubeC6Turan.ShardDoubleClawHigh
public import TruthMines.Results.HypercubeC6Turan.ShardPathSixSlice1
public import TruthMines.Results.HypercubeC6Turan.ShardPathSixSlice2
public import TruthMines.Results.HypercubeC6Turan.ShardPathSixSlice3
public import TruthMines.Results.HypercubeC6Turan.ShardPathSixSlice4
public import TruthMines.Results.HypercubeC6Turan.ShardPathSixSlice5
public import TruthMines.Results.HypercubeC6Turan.ShardPathSixSlice6
public import TruthMines.Results.HypercubeC6Turan.ShardClawPathLow
public import TruthMines.Results.HypercubeC6Turan.ShardClawPathMid
public import TruthMines.Results.HypercubeC6Turan.ShardClawPathHigh
public import TruthMines.Results.HypercubeC6Turan.ShardTwinPathsLow
public import TruthMines.Results.HypercubeC6Turan.ShardTwinPathsMid
public import TruthMines.Results.HypercubeC6Turan.ShardTwinPathsHigh
public import TruthMines.Results.HypercubeC6Turan.ShardPathFiveLow
public import TruthMines.Results.HypercubeC6Turan.ShardPathFiveMid
public import TruthMines.Results.HypercubeC6Turan.ShardPathFiveHigh
public import TruthMines.Results.HypercubeC6Turan.ShardClawEdgeLow
public import TruthMines.Results.HypercubeC6Turan.ShardClawEdgeHigh
public import TruthMines.Results.HypercubeC6Turan.ShardCherryEdgeLow
public import TruthMines.Results.HypercubeC6Turan.ShardCherryEdgeHigh
public import TruthMines.Results.HypercubeC6Turan.ShardPathFiveEdge
public import TruthMines.Results.HypercubeC6Turan.ShardMinorRoots

/-!
# Complete `Q₄` Certificate Soundness (`clean_q4_psi_le` and `any_c6free_q4_psi_le`)

Combines `Geometry.lean`, `CertMath.lean`, `CertTablesCheck.lean`, and all 24 pure-kernel
branch-and-bound shards to prove:
* `clean_q4_psi_le`: for every clean `C₆`-free subgraph `K ≤ Q₄`, `psiQ4 (q4Mask K) ≤ TARGET_NUM`.
* `any_c6free_q4_psi_le`: for EVERY `C₆`-free subgraph `K ≤ Q₄` (clean or dirty),
  `psiQ4 (q4Mask K) ≤ TARGET_NUM + G_DIRTY * dirtyQ2Count4 K`, where `G_DIRTY = 236320301`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.HypercubeC6Turan

open TruthMines.Core.Verification.HypercubeMask

open TruthMines.Core.Combinatorics.Hypercube

/-- Exact algebraic penalty per dirty `Q₂`-face:
`DENOM + 96 * D2_INT + 96 * D1_INT - TARGET_NUM = 236320301`. -/
def G_DIRTY : ℕ := 236320301

private lemma q3Ub_gen_inv (gi : Fin 3) (K : SimpleGraph (QVert 3)) [DecidableRel K.Adj]
    (hcl : isCleanQ3 (q3Mask K) = true) :
    let g := match gi with | ⟨0, _⟩ => aut3GenSwap01 | ⟨1, _⟩ => aut3GenSwap12 | ⟨2, _⟩ => aut3GenFlip0
    isCleanQ3 (q3Mask (g.comap K)) = true ∧
    getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (q3Mask (g.comap K))) =
      getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (q3Mask K)) := by
  dsimp only
  set g := match gi with | ⟨0, _⟩ => aut3GenSwap01 | ⟨1, _⟩ => aut3GenSwap12 | ⟨2, _⟩ => aut3GenFlip0
  have hidx := q3Idx_spec (q3Mask_lt K)
  simp only [hcl, ↓reduceIte] at hidx
  have hmem : q3Mask K ∈ cleanQ3Masks := by
    have hc : getQ3Idx q3IdxTbl (q3Mask K) < cleanQ3Masks.length := cleanQ3Masks_length ▸ hidx.1
    rw [← hidx.2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]
    exact List.getElem_mem hc
  have hgen := cert_q3UbGenInv
  unfold checkQ3UbGenInv at hgen
  have h1 := List.all_eq_true.mp hgen (q3Mask K) hmem
  have hgi_mem : q3GenEdgePerms.getD gi.1 [] ∈ q3GenEdgePerms := by
    have hgl : gi.1 < q3GenEdgePerms.length := gi.2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hgl]
    exact List.getElem_mem hgl
  have h2 := List.all_eq_true.mp h1 _ hgi_mem
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h2
  rw [← q3Mask_comap_gen gi K] at h2
  have h2g : getQ3Idx q3IdxTbl (q3Mask (g.comap K)) < CLEAN_Q3_COUNT ∧
      getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (q3Mask (g.comap K))) =
        getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (q3Mask K)) := h2
  have hidx' := q3Idx_spec (q3Mask_lt (g.comap K))
  have hcl' : isCleanQ3 (q3Mask (g.comap K)) = true := by
    by_contra hnot
    have hf : isCleanQ3 (q3Mask (g.comap K)) = false := Bool.eq_false_iff.mpr hnot
    simp only [hf, Bool.false_eq_true, ↓reduceIte] at hidx'
    omega
  exact ⟨hcl', h2g.2⟩

private def Q3UbInv (a : AutQ 3) : Prop :=
  ∀ (G : SimpleGraph (QVert 3)) [DecidableRel G.Adj],
    isCleanQ3 (q3Mask G) = true →
    isCleanQ3 (q3Mask (a.comap G)) = true ∧
    getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (q3Mask (a.comap G))) =
      getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (q3Mask G))

/-- Full `Aut(Q₃)` invariance of `isCleanQ3` and `getQ3Ub`, deduced from the 3 generators in `cert_q3UbGenInv`. -/
theorem q3Ub_autQ3_inv (g : AutQ 3) (K : SimpleGraph (QVert 3)) [DecidableRel K.Adj]
    (hcl : isCleanQ3 (q3Mask K) = true) :
    isCleanQ3 (q3Mask (g.comap K)) = true ∧
    getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (q3Mask (g.comap K))) =
      getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (q3Mask K)) := by
  have hcomp : ∀ {a b : AutQ 3}, Q3UbInv a → Q3UbInv b → Q3UbInv (a.comp b) := by
    intro a b ha hb G _ hG
    have h1 := ha G hG
    have h2 := hb (a.comap G) h1.1
    have hm : q3Mask ((a.comp b).comap G) = q3Mask (b.comap (a.comap G)) :=
      q3Mask_eq_of_adj_iff fun u v => by rw [AutQ.comap_comp]
    rw [hm]
    exact ⟨h2.1, h2.2.trans h1.2⟩
  have hid : Q3UbInv ⟨Equiv.refl _, fun _ => false⟩ := by
    intro G _ hG
    have hm : q3Mask ((⟨Equiv.refl _, fun _ => false⟩ : AutQ 3).comap G) = q3Mask G :=
      q3Mask_eq_of_adj_iff fun u v => by
        have h1 : ∀ x : QVert 3, (⟨Equiv.refl _, fun _ => false⟩ : AutQ 3).apply x = x := by
          intro x; ext i; simp [AutQ.apply]
        simp only [AutQ.comap, h1, SimpleGraph.comap_adj]
    rw [hm]; exact ⟨hG, rfl⟩
  have hS01 : Q3UbInv aut3GenSwap01 := fun G _ hG => q3Ub_gen_inv 0 G hG
  have hS12 : Q3UbInv aut3GenSwap12 := fun G _ hG => q3Ub_gen_inv 1 G hG
  have hF0 : Q3UbInv aut3GenFlip0 := fun G _ hG => q3Ub_gen_inv 2 G hG
  exact aut3_induction Q3UbInv hcomp hid hS01 hS12 hF0 g K hcl

/-! ## Cleanliness & Side-Facet Decomposition Helpers -/

private lemma allFacesAtMostTwo_eq_true (m : ℕ) :
    ∀ (fs : List (List ℕ)), (∀ f ∈ fs, popcountList m f ≤ 2) → allFacesAtMostTwo m fs = true
  | [], _ => rfl
  | f :: rest, h => by
    simp only [allFacesAtMostTwo, Nat.ble_eq.mpr (h f List.mem_cons_self), ↓reduceIte]
    exact allFacesAtMostTwo_eq_true m rest fun g hg => h g (List.mem_cons_of_mem _ hg)

private lemma isCleanLoP_go_eq_true (lo p : ℕ) :
    ∀ (idx : ℕ) (es : List (ℕ × ℕ)),
      (∀ (k : ℕ) (hk : k < es.length),
        bit lo (idx + k) + bit p (es[k]'hk).1 + bit p (es[k]'hk).2 ≤ 2) →
      isCleanLoP.go lo p idx es = true
  | _, [], _ => rfl
  | idx, (u, v) :: rest, h => by
    have h0 := h 0 (Nat.zero_lt_succ _)
    simp only [Nat.add_zero] at h0
    simp only [isCleanLoP.go]
    have hble : Nat.ble (Nat.add (bit lo idx) (Nat.add (bit p u) (bit p v))) 2 = true :=
      Nat.ble_eq.mpr (by
        simp only [List.getElem_cons_zero] at h0
        change bit lo idx + (bit p u + bit p v) ≤ 2
        omega)
    rw [hble]; simp only [↓reduceIte]
    exact isCleanLoP_go_eq_true lo p (idx + 1) rest fun k hk => by
      have hk' := h (k + 1) (Nat.succ_lt_succ hk)
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using hk'

/-- Every clean `C₆`-free `K ≤ Q₄` has `isCleanQ3 (facetMask (q4Mask K) f) = true` for all `f : Fin 8`
and `isCleanLoP (facetMask (q4Mask K) 6) (pillarMask (q4Mask K)) = true`. -/
lemma clean_facets_of_clean_q4 {K : SimpleGraph (QVert 4)} [DecidableRel K.Adj]
    (hK : IsC6Free K) (hclean : dirtyQ2Count4 K = 0) :
    (∀ f : Fin 8, isCleanQ3 (facetMask (q4Mask K) f) = true) ∧
    isCleanLoP (facetMask (q4Mask K) 6) (pillarMask (q4Mask K)) = true := by
  have hall_le2 : ∀ idx : Fin 24, q2EdgeCount K (face2Subcube4 idx) ≤ 2 := by
    intro idx
    by_contra hgt
    have hmem : idx ∈ Finset.univ.filter (fun i : Fin 24 => 3 ≤ q2EdgeCount K (face2Subcube4 i)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hpos : 0 < dirtyQ2Count4 K := Finset.card_pos.mpr ⟨idx, hmem⟩
    omega
  have hq2_cnt : ∀ (G : SimpleGraph (QVert 4)) [DecidableRel G.Adj] (idx : Fin 24),
      q2EdgeCount G (face2Subcube4 idx) = popcountN 4 (q2Mask ((face2Subcube4 idx).pullback G)) := by
    intro G _ idx
    rw [q2EdgeCount, Finset.card_filter, popcountN_eq_sum_bit]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [q2Mask, bit_graphMaskOfEdges, ite_eq_left (show s.1 < q2Edges.length from s.2)]
    have hv0 : (face2Subcube4 idx).vertex (natToVert 2 0) = (face2Subcube4 idx).base := by
      have : natToVert 2 0 = (fun _ => false) := by ext i; fin_cases i <;> decide
      rw [this, (face2Subcube4 idx).vertex_false]
    have hv1 : (face2Subcube4 idx).vertex (natToVert 2 1) =
        flipCoord (face2Subcube4 idx).base ((face2Subcube4 idx).dirs 0) := by
      have : natToVert 2 1 = flipCoord (fun _ => false) 0 := by ext i; fin_cases i <;> decide
      rw [this, (face2Subcube4 idx).vertex_flip, (face2Subcube4 idx).vertex_false]
    have hv2 : (face2Subcube4 idx).vertex (natToVert 2 2) =
        flipCoord (face2Subcube4 idx).base ((face2Subcube4 idx).dirs 1) := by
      have : natToVert 2 2 = flipCoord (fun _ => false) 1 := by ext i; fin_cases i <;> decide
      rw [this, (face2Subcube4 idx).vertex_flip, (face2Subcube4 idx).vertex_false]
    have hv3 : (face2Subcube4 idx).vertex (natToVert 2 3) =
        flipCoord (flipCoord (face2Subcube4 idx).base ((face2Subcube4 idx).dirs 0)) ((face2Subcube4 idx).dirs 1) := by
      have : natToVert 2 3 = flipCoord (flipCoord (fun _ => false) 0) 1 := by ext i; fin_cases i <;> decide
      rw [this, (face2Subcube4 idx).vertex_flip, (face2Subcube4 idx).vertex_flip, (face2Subcube4 idx).vertex_false]
    fin_cases s <;>
      simp [q2EdgeAdj, q2Edges, OrientedSubcube.pullback, hv0, hv1, hv2, hv3]
  have hface_match : ∀ (f : Fin 8) (lf : Fin 6),
      ∃ idx : Fin 24,
        ∀ (G : SimpleGraph (QVert 4)) [DecidableRel G.Adj],
          popcountList (facetMask (q4Mask G) f) (q2FacesQ3.getD lf.1 []) =
            q2EdgeCount G (face2Subcube4 idx) := by
    intro f lf
    have hex : ∃ idx : Fin 24,
        let p := pairings24.getD idx.1 (0, 0, 0, 0)
        (p.1 = f.1 ∧ p.2.1 = lf.1) ∨ (p.2.2.1 = f.1 ∧ p.2.2.2 = lf.1) := by
      fin_cases f <;> fin_cases lf <;> decide
    obtain ⟨idx, hidx⟩ := hex
    refine ⟨idx, fun G _ => ?_⟩
    have hpop_eq : popcountList (facetMask (q4Mask G) f) (q2FacesQ3.getD lf.1 []) =
        popcountN 4 (extractMask (facetMask (q4Mask G) f) (q3FaceExtEdges.getD lf.1 ([], [])).1) := by
      have hq : q2FacesQ3.getD lf.1 [] = (q3FaceExtEdges.getD lf.1 ([], [])).1 := by
        fin_cases lf <;> decide
      have hlen4 : (q3FaceExtEdges.getD lf.1 ([], [])).1.length = 4 := by fin_cases lf <;> decide
      rw [hq, popcountList_eq_sum_bit, popcountN_eq_sum_bit]
      refine Fintype.sum_equiv (finCongr hlen4) _ _ fun i => ?_
      simp only [finCongr, Equiv.coe_fn_mk, Fin.val_cast, bit_extractMask, i.2, ↓reduceIte]
    rw [hpop_eq, hq2_cnt G idx]
    congr 1
    have hlen4 : (q3FaceExtEdges.getD lf.1 ([], [])).1.length = 4 := by fin_cases lf <;> decide
    refine eq_of_bit_eq (by rw [← hlen4]; exact extractMask_lt _ _)
      (show q2Mask ((face2Subcube4 idx).pullback G) < 2 ^ 4 from q2Mask_lt _) fun k hk => ?_
    have hlen12 : (q4FacetEdges.getD f.1 []).length = 12 := by fin_cases f <;> decide
    have hk12 : (q3FaceExtEdges.getD lf.1 ([], [])).1.getD k 0 < 12 := by
      have : ∀ (l : Fin 6) (j : Fin 4), (q3FaceExtEdges.getD l.1 ([], [])).1.getD j.1 0 < 12 :=
        fun l j => by fin_cases l <;> fin_cases j <;> decide
      exact this lf ⟨k, hk⟩
    have he32 : (q4FacetEdges.getD f.1 []).getD ((q3FaceExtEdges.getD lf.1 ([], [])).1.getD k 0) 0 < 32 := by
      have : ∀ (fa : Fin 8) (j : Fin 12), (q4FacetEdges.getD fa.1 []).getD j.1 0 < 32 :=
        fun fa j => by fin_cases fa <;> fin_cases j <;> decide
      exact this f ⟨_, hk12⟩
    rw [bit_extractMask, ite_eq_left (by omega), facetMask, bit_extractMask, ite_eq_left (by omega),
      q4Mask, bit_graphMaskOfEdges, ite_eq_left (show _ < q4Edges.length from he32),
      q2Mask, bit_graphMaskOfEdges, ite_eq_left (show k < q2Edges.length from hk)]
    have hidx_eq :
        (q4FacetEdges.getD f.1 []).getD ((q3FaceExtEdges.getD lf.1 ([], [])).1.getD k 0) 0 =
        (q4FacetEdges.getD ((pairings24.getD idx.1 (0, 0, 0, 0)).1 % 8) []).getD
          ((q3FaceExtEdges.getD ((pairings24.getD idx.1 (0, 0, 0, 0)).2.1 % 6) ([], [])).1.getD k 0) 0 := by
      have hlt_p : (pairings24.getD idx.1 (0, 0, 0, 0)).1 < 8 ∧
          (pairings24.getD idx.1 (0, 0, 0, 0)).2.1 < 6 ∧
          (pairings24.getD idx.1 (0, 0, 0, 0)).2.2.1 < 8 ∧
          (pairings24.getD idx.1 (0, 0, 0, 0)).2.2.2 < 6 := by
        fin_cases idx <;> decide
      have hsh :
          (q4FacetEdges.getD ((pairings24.getD idx.1 (0, 0, 0, 0)).1 % 8) []).getD
            ((q3FaceExtEdges.getD ((pairings24.getD idx.1 (0, 0, 0, 0)).2.1 % 6) ([], [])).1.getD k 0) 0 =
          (q4FacetEdges.getD ((pairings24.getD idx.1 (0, 0, 0, 0)).2.2.1 % 8) []).getD
            ((q3FaceExtEdges.getD ((pairings24.getD idx.1 (0, 0, 0, 0)).2.2.2 % 6) ([], [])).1.getD k 0) 0 := by
        have : ∀ (i : Fin 24) (j : Fin 4),
            (q4FacetEdges.getD ((pairings24.getD i.1 (0, 0, 0, 0)).1 % 8) []).getD
              ((q3FaceExtEdges.getD ((pairings24.getD i.1 (0, 0, 0, 0)).2.1 % 6) ([], [])).1.getD j.1 0) 0 =
            (q4FacetEdges.getD ((pairings24.getD i.1 (0, 0, 0, 0)).2.2.1 % 8) []).getD
              ((q3FaceExtEdges.getD ((pairings24.getD i.1 (0, 0, 0, 0)).2.2.2 % 6) ([], [])).1.getD j.1 0) 0 := by
          decide
        exact this idx ⟨k, hk⟩
      rcases hidx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [Nat.mod_eq_of_lt hlt_p.1, Nat.mod_eq_of_lt hlt_p.2.1, h1, h2]
      · rw [hsh, Nat.mod_eq_of_lt hlt_p.2.2.1, Nat.mod_eq_of_lt hlt_p.2.2.2, h1, h2]
    have hm := (pairings24_face2_q2_match idx ⟨k, hk⟩).2
    dsimp only at hm
    change (if G.Adj _ _ then 1 else 0) =
      if G.Adj ((face2Subcube4 idx).vertex (natToVert 2 (q2Edges.getD k (0, 0)).1))
               ((face2Subcube4 idx).vertex (natToVert 2 (q2Edges.getD k (0, 0)).2)) then 1 else 0
    rw [hidx_eq, face2Subcube4_vertex_eq, face2Subcube4_vertex_eq]
    have hu := natToVert_vertToNat (face2Vertex4 idx (natToVert 2 (q2Edges.getD k (0, 0)).1))
    have hv := natToVert_vertToNat (face2Vertex4 idx (natToVert 2 (q2Edges.getD k (0, 0)).2))
    rw [← hu, ← hv]
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]; exact ite_adj_symm G _ _
  constructor
  · intro f
    unfold isCleanQ3
    have hall2 : allFacesAtMostTwo (facetMask (q4Mask K) f) q2FacesQ3 = true := by
      apply allFacesAtMostTwo_eq_true
      intro face hmem
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem
      have hj6 : j < 6 := hj
      obtain ⟨idx, hidx⟩ := hface_match f ⟨j, hj6⟩
      have hget : q2FacesQ3.getD j [] = q2FacesQ3[j]'hj := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
      rw [← hget, hidx K]
      exact hall_le2 idx
    rw [hall2, ite_eq_left rfl]
    -- Show `noC6InList (facetMask (q4Mask K) f) q3C6EdgeLists = true` via `cert_q3C6Cycles`!
    by_contra hnot
    have hK3 : IsC6Free ((facetSubcube f).pullback K) := pullback_isC6Free hK (facetSubcube f)
    rw [facetMask_q4Mask_eq] at hnot
    have hex : ∃ ci : Fin 16, hasAllEdges (q3Mask ((facetSubcube f).pullback K)) (q3C6EdgeLists.getD ci.1 []) = true := by
      have hgo : ∀ (ms : List (List ℕ)), noC6InList (q3Mask ((facetSubcube f).pullback K)) ms ≠ true →
          ∃ i : Fin ms.length, hasAllEdges (q3Mask ((facetSubcube f).pullback K)) (ms.getD i.1 []) = true := by
        intro ms
        induction ms with
        | nil => simp [noC6InList]
        | cons c rest ih =>
          intro h
          simp only [noC6InList] at h
          cases hc : hasAllEdges (q3Mask ((facetSubcube f).pullback K)) c
          · rw [hc] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨i, hi⟩ := ih h
            exact ⟨i.succ, hi⟩
          · exact ⟨0, hc⟩
      have := hgo q3C6EdgeLists hnot
      exact this
    obtain ⟨ci, hci⟩ := hex
    -- Extract the 6-vertex simple cycle from `q3C6VertCycles[ci]` via `cert_q3C6Cycles`!
    have hcyc := cert_q3C6Cycles
    unfold checkQ3C6Cycles at hcyc
    simp only [Bool.and_eq_true, Nat.beq_eq, List.all_eq_true] at hcyc
    have hmem_zip : (q3C6VertCycles.getD ci.1 [], q3C6EdgeLists.getD ci.1 []) ∈
        List.zip q3C6VertCycles q3C6EdgeLists := by
      have h1 : ci.1 < q3C6VertCycles.length := by
        have : q3C6EdgeLists.length = 16 := rfl; omega
      have h2 : ci.1 < q3C6EdgeLists.length := ci.2
      have hz : ci.1 < (List.zip q3C6VertCycles q3C6EdgeLists).length := by simp [h1, h2]
      have hget : (List.zip q3C6VertCycles q3C6EdgeLists)[ci.1]'hz =
          (q3C6VertCycles.getD ci.1 [], q3C6EdgeLists.getD ci.1 []) := by
        simp [List.getElem_zip, List.getD_eq_getElem?_getD, h1, h2]
      rw [← hget]; exact List.getElem_mem hz
    have hok := hcyc.2 _ hmem_zip
    set vs := q3C6VertCycles.getD ci.1 []
    set es := q3C6EdgeLists.getD ci.1 []
    have hv_lt8 : ∀ i : Fin 6, vs.getD i.1 99 < 8 := by
      intro i; fin_cases ci <;> fin_cases i <;> decide
    let cyc : Fin 6 → QVert 3 := fun i => natToVert 3 (vs.getD i.1 99)
    have hcyc_inj : Function.Injective cyc := by
      intro a b hab
      by_contra hne
      have h1 := hok.1.2 a.1 (List.mem_range.mpr a.2) b.1 (List.mem_range.mpr b.2)
      have hne_val : a.1 ≠ b.1 := fun h => hne (Fin.ext h)
      rw [ite_eq_right hne_val] at h1
      simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Nat.beq_eq] at h1
      have hblt : b.1 < vs.length := by have hlen_vs : vs.length = 6 := hok.1.1.1; omega
      have hdef : vs.getD b.1 98 = vs.getD b.1 99 := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hblt, Option.getD_some]
      rw [hdef] at h1
      have hveq : vs.getD a.1 99 = vs.getD b.1 99 := natToVert_inj (hv_lt8 a) (hv_lt8 b) hab
      exact h1 hveq
    apply hK3.2
    refine ⟨⟨cyc, hcyc_inj⟩, fun i => ?_⟩
    have hei := hok.2 i.1 (List.mem_range.mpr i.2)
    simp only [Nat.blt_eq] at hei
    have hmem_es : edgeIdxQ3 (vs.getD i.1 99) (vs.getD ((i.1 + 1) % 6) 99) ∈ es :=
      List.contains_iff_mem.mp hei.2
    have hbit_one : bit (q3Mask ((facetSubcube f).pullback K))
        (edgeIdxQ3 (vs.getD i.1 99) (vs.getD ((i.1 + 1) % 6) 99)) = 1 := by
      have hgo : ∀ (l : List ℕ), hasAllEdges (q3Mask ((facetSubcube f).pullback K)) l = true →
          ∀ e ∈ l, bit (q3Mask ((facetSubcube f).pullback K)) e = 1 := by
        intro l
        induction l with
        | nil => intro _ _ h; cases h
        | cons x rest ih =>
          intro h e he
          simp only [hasAllEdges] at h
          cases hb : Nat.beq (bit (q3Mask ((facetSubcube f).pullback K)) x) 1
          · rw [hb] at h; simp at h
          · rw [hb] at h; simp only [↓reduceIte] at h
            rcases List.mem_cons.mp he with rfl | hrest
            · exact Nat.beq_eq.mp hb
            · exact ih h e hrest
      exact hgo es hci _ hmem_es
    have hi12 : edgeIdxQ3 (vs.getD i.1 99) (vs.getD ((i.1 + 1) % 6) 99) < q3Edges.length := hei.1
    rw [q3Mask, bit_graphMaskOfEdges, ite_eq_left hi12] at hbit_one
    have hadj_e : ((facetSubcube f).pullback K).Adj
        (natToVert 3 (q3Edges.getD (edgeIdxQ3 (vs.getD i.1 99) (vs.getD ((i.1 + 1) % 6) 99)) (0, 0)).1)
        (natToVert 3 (q3Edges.getD (edgeIdxQ3 (vs.getD i.1 99) (vs.getD ((i.1 + 1) % 6) 99)) (0, 0)).2) := by
      by_contra hn; rw [ite_eq_right hn] at hbit_one; omega
    have hpair_eq :
        let u := vs.getD i.1 99
        let v := vs.getD ((i.1 + 1) % 6) 99
        let e := q3Edges.getD (edgeIdxQ3 u v) (0, 0)
        (u = e.1 ∧ v = e.2) ∨ (u = e.2 ∧ v = e.1) := by
      fin_cases ci <;> fin_cases i <;> decide
    have hsucc_mod : (i + 1 : Fin 6).1 = (i.1 + 1) % 6 := rfl
    change ((facetSubcube f).pullback K).Adj
      (natToVert 3 (vs.getD i.1 99)) (natToVert 3 (vs.getD (i + 1 : Fin 6).1 99))
    rw [hsucc_mod]
    rcases hpair_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2] at hadj_e; exact hadj_e
    · rw [← h1, ← h2] at hadj_e; exact ((facetSubcube f).pullback K).adj_symm hadj_e
  · -- Show `isCleanLoP (facetMask (q4Mask K) 6) (pillarMask (q4Mask K)) = true`!
    -- For each of the 12 edges `(u, v) = q3Edges[idx]`, `{lo[idx], pil[u], pil[v]}` are 3 of the 4
    -- edges of a vertical Q2 face `face2Subcube4`!
    have hvert_face : ∀ idx : Fin 12,
        let e := q3Edges.getD idx.1 (0, 0)
        bit (facetMask (q4Mask K) 6) idx.1 + bit (pillarMask (q4Mask K)) e.1 +
          bit (pillarMask (q4Mask K)) e.2 ≤ 2 := by
      intro idx
      have hex3 : ∃ (f2 : Fin 24) (s0 s1 s2 : Fin 4),
          s0 ≠ s1 ∧ s0 ≠ s2 ∧ s1 ≠ s2 ∧
          let e := q3Edges.getD idx.1 (0, 0)
          let eLo := q4Edges.getD ((q4FacetEdges.getD 6 []).getD idx.1 0) (0, 0)
          let ePu := q4Edges.getD (24 + e.1) (0, 0)
          let ePv := q4Edges.getD (24 + e.2) (0, 0)
          let f2e := fun s : Fin 4 =>
            let e2 := q2Edges.getD s.1 (0, 0)
            (vertToNat (face2Vertex4 f2 (natToVert 2 e2.1)),
             vertToNat (face2Vertex4 f2 (natToVert 2 e2.2)))
          ((f2e s0).1 = eLo.1 ∧ (f2e s0).2 = eLo.2 ∨ (f2e s0).1 = eLo.2 ∧ (f2e s0).2 = eLo.1) ∧
          ((f2e s1).1 = ePu.1 ∧ (f2e s1).2 = ePu.2 ∨ (f2e s1).1 = ePu.2 ∧ (f2e s1).2 = ePu.1) ∧
          ((f2e s2).1 = ePv.1 ∧ (f2e s2).2 = ePv.2 ∨ (f2e s2).1 = ePv.2 ∧ (f2e s2).2 = ePv.1) := by
        fin_cases idx <;> decide
      obtain ⟨f2, s0, s1, s2, h01, h02, h12, hm0, hm1, hm2⟩ := hex3
      have hslot : ∀ (s : Fin 4) (e4Idx : ℕ), e4Idx < 32 →
          ((vertToNat (face2Vertex4 f2 (natToVert 2 (q2Edges.getD s.1 (0, 0)).1)) =
              (q4Edges.getD e4Idx (0, 0)).1 ∧
            vertToNat (face2Vertex4 f2 (natToVert 2 (q2Edges.getD s.1 (0, 0)).2)) =
              (q4Edges.getD e4Idx (0, 0)).2) ∨
           (vertToNat (face2Vertex4 f2 (natToVert 2 (q2Edges.getD s.1 (0, 0)).1)) =
              (q4Edges.getD e4Idx (0, 0)).2 ∧
            vertToNat (face2Vertex4 f2 (natToVert 2 (q2Edges.getD s.1 (0, 0)).2)) =
              (q4Edges.getD e4Idx (0, 0)).1)) →
          bit (q4Mask K) e4Idx = bit (q2Mask ((face2Subcube4 f2).pullback K)) s.1 := by
        intro s e4Idx he4 hm
        rw [q4Mask, bit_graphMaskOfEdges, ite_eq_left (show e4Idx < q4Edges.length from he4),
          q2Mask, bit_graphMaskOfEdges, ite_eq_left (show s.1 < q2Edges.length from s.2)]
        change (if K.Adj _ _ then 1 else 0) =
          if K.Adj ((face2Subcube4 f2).vertex (natToVert 2 (q2Edges.getD s.1 (0, 0)).1))
                   ((face2Subcube4 f2).vertex (natToVert 2 (q2Edges.getD s.1 (0, 0)).2)) then 1 else 0
        rw [face2Subcube4_vertex_eq, face2Subcube4_vertex_eq]
        have hu := natToVert_vertToNat (face2Vertex4 f2 (natToVert 2 (q2Edges.getD s.1 (0, 0)).1))
        have hv := natToVert_vertToNat (face2Vertex4 f2 (natToVert 2 (q2Edges.getD s.1 (0, 0)).2))
        rw [← hu, ← hv]
        rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2]; exact ite_adj_symm K _ _
      have heLo_lt : (q4FacetEdges.getD 6 []).getD idx.1 0 < 32 := by fin_cases idx <;> decide
      have he1_lt : (q3Edges.getD idx.1 (0, 0)).1 < 8 := by fin_cases idx <;> decide
      have he2_lt : (q3Edges.getD idx.1 (0, 0)).2 < 8 := by fin_cases idx <;> decide
      have hpil_idx : ∀ v < 8, ([24, 25, 26, 27, 28, 29, 30, 31].getD v 0) = 24 + v := by
        intro v hv; interval_cases v <;> decide
      have hb0 : bit (facetMask (q4Mask K) 6) idx.1 = bit (q2Mask ((face2Subcube4 f2).pullback K)) s0.1 := by
        unfold facetMask
        rw [bit_extractMask, ite_eq_left (show idx.1 < (q4FacetEdges.getD (6 : Fin 8).1 []).length from idx.2)]
        exact hslot s0 _ heLo_lt hm0
      have hb1 : bit (pillarMask (q4Mask K)) (q3Edges.getD idx.1 (0, 0)).1 =
          bit (q2Mask ((face2Subcube4 f2).pullback K)) s1.1 := by
        unfold pillarMask
        rw [bit_extractMask, ite_eq_left (show _ < ([24, 25, 26, 27, 28, 29, 30, 31] : List ℕ).length from he1_lt),
          hpil_idx _ he1_lt]
        exact hslot s1 _ (by omega) hm1
      have hb2 : bit (pillarMask (q4Mask K)) (q3Edges.getD idx.1 (0, 0)).2 =
          bit (q2Mask ((face2Subcube4 f2).pullback K)) s2.1 := by
        unfold pillarMask
        rw [bit_extractMask, ite_eq_left (show _ < ([24, 25, 26, 27, 28, 29, 30, 31] : List ℕ).length from he2_lt),
          hpil_idx _ he2_lt]
        exact hslot s2 _ (by omega) hm2
      dsimp only
      rw [hb0, hb1, hb2]
      have hle_cnt : bit (q2Mask ((face2Subcube4 f2).pullback K)) s0.1 +
          bit (q2Mask ((face2Subcube4 f2).pullback K)) s1.1 +
          bit (q2Mask ((face2Subcube4 f2).pullback K)) s2.1 ≤
          q2EdgeCount K (face2Subcube4 f2) := by
        rw [hq2_cnt K f2, popcountN_eq_sum_bit]
        have hsub : ({s0, s1, s2} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
        have hsum_le := Finset.sum_le_sum_of_subset (f := fun s : Fin 4 =>
          bit (q2Mask ((face2Subcube4 f2).pullback K)) s.1) hsub
        have hcard3 : ∑ s ∈ ({s0, s1, s2} : Finset (Fin 4)),
            bit (q2Mask ((face2Subcube4 f2).pullback K)) s.1 =
            bit (q2Mask ((face2Subcube4 f2).pullback K)) s0.1 +
            bit (q2Mask ((face2Subcube4 f2).pullback K)) s1.1 +
            bit (q2Mask ((face2Subcube4 f2).pullback K)) s2.1 := by
          rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
            Finset.sum_singleton]
          omega
        omega
      exact le_trans hle_cnt (hall_le2 f2)
    unfold isCleanLoP
    apply isCleanLoP_go_eq_true
    intro k hk
    have hk12 : k < 12 := hk
    have hget : q3Edges.getD k (0, 0) = q3Edges[k]'hk := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
    have hv := hvert_face ⟨k, hk12⟩
    dsimp only at hv
    rw [hget] at hv
    simpa only [Nat.zero_add] using hv

/-! ## Side-Facet Decomposition and Root Coverage Extraction -/

private lemma checkRootHiCoverGo_sound (ubLo : ℕ) :
    ∀ (c0 : ℕ) (ms : List ℕ) (his : List HiEntry),
      checkRootHiCoverGo ubLo c0 ms his = true →
      ∀ (i : ℕ) (hi : i < ms.length),
        getQ3Ub q3UbTbl (c0 + i) ≤ ubLo →
        TARGET_NUM < 7 * ubLo + getQ3Ub q3UbTbl (c0 + i) →
        ∃ he ∈ his,
          he.cHi = c0 + i ∧ he.ubHi = getQ3Ub q3UbTbl (c0 + i) ∧
          he.h0 = sideContrib (ms[i]'hi) (hiToSide.getD 0 []) ∧
          he.h1 = sideContrib (ms[i]'hi) (hiToSide.getD 1 []) ∧
          he.h2 = sideContrib (ms[i]'hi) (hiToSide.getD 2 []) ∧
          he.h3 = sideContrib (ms[i]'hi) (hiToSide.getD 3 []) ∧
          he.h4 = sideContrib (ms[i]'hi) (hiToSide.getD 4 []) ∧
          he.h5 = sideContrib (ms[i]'hi) (hiToSide.getD 5 [])
  | _, [], _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | c0, m :: restM, [], hchk, i, hi => by
    unfold checkRootHiCoverGo at hchk
    dsimp only at hchk
    set u := getQ3Ub q3UbTbl c0
    set need := !(Nat.blt ubLo u) && !(Nat.ble (Nat.add (Nat.mul 7 ubLo) u) TARGET_NUM)
    have hneed : need = false ∧ checkRootHiCoverGo ubLo (c0 + 1) restM [] = true := by
      cases hn : need
      · rw [hn] at hchk; exact ⟨rfl, by simpa using hchk⟩
      · rw [hn] at hchk; simp at hchk
    cases i with
    | zero =>
      intro hle hgt
      exfalso
      have hnt : need = true := by
        simp only [need, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
          Nat.blt_eq, Nat.ble_eq]
        have hle0 : u ≤ ubLo := by simpa [u] using hle
        have hgt0 : TARGET_NUM < 7 * ubLo + u := by simpa [u] using hgt
        exact ⟨by omega, by change ¬ (7 * ubLo + u ≤ TARGET_NUM); omega⟩
      rw [hneed.1] at hnt; cases hnt
    | succ i' =>
      intro hle hgt
      have ih := checkRootHiCoverGo_sound ubLo (c0 + 1) restM [] hneed.2 i' (Nat.lt_of_succ_lt_succ hi)
      have hle' : getQ3Ub q3UbTbl (c0 + 1 + i') ≤ ubLo := by
        simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hle
      have hgt' : TARGET_NUM < 7 * ubLo + getQ3Ub q3UbTbl (c0 + 1 + i') := by
        simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hgt
      obtain ⟨he, hmem, _⟩ := ih hle' hgt'
      cases hmem
  | c0, m :: restM, he :: restH, hchk, i, hi => by
    unfold checkRootHiCoverGo at hchk
    dsimp only at hchk
    by_cases hmatch : he.cHi = c0
    · have hbeq : Nat.beq he.cHi c0 = true := Nat.beq_eq.mpr hmatch
      rw [hbeq] at hchk
      simp only [↓reduceIte] at hchk
      set okEntry :=
        Nat.beq he.ubHi (getQ3Ub q3UbTbl c0) &&
        Nat.beq he.h0 (sideContrib m (hiToSide.getD 0 [])) &&
        Nat.beq he.h1 (sideContrib m (hiToSide.getD 1 [])) &&
        Nat.beq he.h2 (sideContrib m (hiToSide.getD 2 [])) &&
        Nat.beq he.h3 (sideContrib m (hiToSide.getD 3 [])) &&
        Nat.beq he.h4 (sideContrib m (hiToSide.getD 4 [])) &&
        Nat.beq he.h5 (sideContrib m (hiToSide.getD 5 []))
      have hstep : okEntry = true ∧ checkRootHiCoverGo ubLo (c0 + 1) restM restH = true := by
        cases ho : okEntry
        · rw [ho] at hchk; simp at hchk
        · rw [ho] at hchk; exact ⟨rfl, by simpa using hchk⟩
      cases i with
      | zero =>
        intro _ _
        have hok := hstep.1
        simp only [okEntry, Bool.and_eq_true, Nat.beq_eq] at hok
        refine ⟨he, List.mem_cons_self, by simpa using hmatch, by simpa using hok.1.1.1.1.1.1,
          hok.1.1.1.1.1.2, hok.1.1.1.1.2, hok.1.1.1.2, hok.1.1.2, hok.1.2, hok.2⟩
      | succ i' =>
        intro hle hgt
        have ih := checkRootHiCoverGo_sound ubLo (c0 + 1) restM restH hstep.2 i' (Nat.lt_of_succ_lt_succ hi)
        obtain ⟨he', hmem', hspec⟩ := ih (by simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hle)
          (by simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hgt)
        exact ⟨he', List.mem_cons_of_mem _ hmem', by simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hspec⟩
    · have hbeq : Nat.beq he.cHi c0 = false := by rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; exact hmatch
      rw [hbeq] at hchk
      simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      set u := getQ3Ub q3UbTbl c0
      set need := !(Nat.blt ubLo u) && !(Nat.ble (Nat.add (Nat.mul 7 ubLo) u) TARGET_NUM)
      have hneed : need = false ∧ checkRootHiCoverGo ubLo (c0 + 1) restM (he :: restH) = true := by
        cases hn : need
        · rw [hn] at hchk; exact ⟨rfl, by simpa using hchk⟩
        · rw [hn] at hchk; simp at hchk
      cases i with
      | zero =>
        intro hle hgt
        exfalso
        have hnt : need = true := by
          simp only [need, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
            Nat.blt_eq, Nat.ble_eq]
          have hle0 : u ≤ ubLo := by simpa [u] using hle
          have hgt0 : TARGET_NUM < 7 * ubLo + u := by simpa [u] using hgt
          exact ⟨by omega, by change ¬ (7 * ubLo + u ≤ TARGET_NUM); omega⟩
        rw [hneed.1] at hnt; cases hnt
      | succ i' =>
        intro hle hgt
        have ih := checkRootHiCoverGo_sound ubLo (c0 + 1) restM (he :: restH) hneed.2 i' (Nat.lt_of_succ_lt_succ hi)
        obtain ⟨he', hmem', hspec⟩ := ih (by simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hle)
          (by simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hgt)
        exact ⟨he', hmem', by simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hspec⟩

private lemma checkRootHiCoverFast_sound {ubLo : ℕ} {hiList : List HiEntry}
    (hchk : checkRootHiCoverFast ubLo hiList = true)
    {mHi : ℕ} (hmHi : mHi < 4096) (hcl : isCleanQ3 mHi = true)
    (hle : getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl mHi) ≤ ubLo)
    (hgt : TARGET_NUM < 7 * ubLo + getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl mHi)) :
    ∃ he ∈ hiList,
      he.cHi = getQ3Idx q3IdxTbl mHi ∧
      he.ubHi = getQ3Ub q3UbTbl he.cHi ∧
      he.h0 = sideContrib mHi (hiToSide.getD 0 []) ∧
      he.h1 = sideContrib mHi (hiToSide.getD 1 []) ∧
      he.h2 = sideContrib mHi (hiToSide.getD 2 []) ∧
      he.h3 = sideContrib mHi (hiToSide.getD 3 []) ∧
      he.h4 = sideContrib mHi (hiToSide.getD 4 []) ∧
      he.h5 = sideContrib mHi (hiToSide.getD 5 []) := by
  have hidx := q3Idx_spec hmHi
  simp only [hcl, ↓reduceIte] at hidx
  have hc : getQ3Idx q3IdxTbl mHi < cleanQ3Masks.length := cleanQ3Masks_length ▸ hidx.1
  obtain ⟨he, hmem, hcEq, hubEq, h0, h1, h2, h3, h4, h5⟩ :=
    checkRootHiCoverGo_sound ubLo 0 cleanQ3Masks hiList hchk (getQ3Idx q3IdxTbl mHi) hc
      (by simpa using hle) (by simpa using hgt)
  have hm_eq : cleanQ3Masks[getQ3Idx q3IdxTbl mHi]'hc = mHi := by
    have := hidx.2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc] at this
    exact this
  rw [hm_eq] at h0 h1 h2 h3 h4 h5
  rw [Nat.zero_add] at hcEq hubEq
  refine ⟨he, hmem, hcEq, by rw [hcEq]; exact hubEq, h0, h1, h2, h3, h4, h5⟩

private lemma checkRootPCoverFast_sound {lo : ℕ} {pList : List PEntry}
    (hchk : checkRootPCoverFast lo pList = true)
    (hnd : (pList.map PEntry.pMask).Nodup)
    {p : ℕ} (hp : p < 256) (hcl : isCleanLoP lo p = true) :
    ∃ (idx : Fin 48) (pe : PEntry),
      pe ∈ pList ∧
      permMask lo (q3AutEdgePerms.getD idx.1 []) = lo ∧
      pe.pMask = permMask p (q3AutVertPerms.getD idx.1 []) ∧
      pe.b0 = sideContrib lo (loToSide.getD 0 []) + sideContrib pe.pMask (pilToSide.getD 0 []) ∧
      pe.b1 = sideContrib lo (loToSide.getD 1 []) + sideContrib pe.pMask (pilToSide.getD 1 []) ∧
      pe.b2 = sideContrib lo (loToSide.getD 2 []) + sideContrib pe.pMask (pilToSide.getD 2 []) ∧
      pe.b3 = sideContrib lo (loToSide.getD 3 []) + sideContrib pe.pMask (pilToSide.getD 3 []) ∧
      pe.b4 = sideContrib lo (loToSide.getD 4 []) + sideContrib pe.pMask (pilToSide.getD 4 []) ∧
      pe.b5 = sideContrib lo (loToSide.getD 5 []) + sideContrib pe.pMask (pilToSide.getD 5 []) := by
  unfold checkRootPCoverFast at hchk
  simp only [Bool.and_eq_true, List.all_eq_true] at hchk
  have hcov := hchk.2 p (List.mem_range.mpr hp)
  simp only [hcl, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.any_eq_true] at hcov
  rcases hcov with ⟨vp, hmem_vp, hbit_eq⟩
  rw [List.mem_filterMap] at hmem_vp
  rcases hmem_vp with ⟨⟨ep, vp'⟩, hmem_zip, hfilt⟩
  have hstab : permMask lo ep = lo ∧ vp' = vp := by
    by_cases he : permMask lo ep = lo
    · have hbeq : Nat.beq (permMask lo ep) lo = true := Nat.beq_eq.mpr he
      simp only [hbeq, ↓reduceIte, Option.some.injEq] at hfilt
      exact ⟨he, hfilt⟩
    · have hbeq : Nat.beq (permMask lo ep) lo = false := by
        rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; exact he
      simp [hbeq] at hfilt
  rcases hstab with ⟨hstab_lo, rfl⟩
  -- Recover index `idx : Fin 48` from `(ep, vp') ∈ List.zip q3AutEdgePerms q3AutVertPerms`
  obtain ⟨i, hi, hget_zip⟩ := List.mem_iff_getElem.mp hmem_zip
  have hlenE : q3AutEdgePerms.length = 48 := by decide
  have hlenV : q3AutVertPerms.length = 48 := by decide
  have hi48 : i < 48 := by simp [List.length_zip, hlenE, hlenV] at hi; exact hi
  have hep_eq : q3AutEdgePerms.getD i [] = ep := by
    have h1 := congrArg Prod.fst hget_zip
    rw [List.getElem_zip] at h1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < q3AutEdgePerms.length)]
    exact h1
  have hvp_eq : q3AutVertPerms.getD i [] = vp' := by
    have h1 := congrArg Prod.snd hget_zip
    rw [List.getElem_zip] at h1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < q3AutVertPerms.length)]
    exact h1
  -- Extract `pe ∈ pList` from `bit (mkBitset (pList.map PEntry.pMask)) (permMask p vp') = 1`
  have hb1 : bit (mkBitset (pList.map PEntry.pMask)) (permMask p vp') = 1 := Nat.beq_eq.mp hbit_eq
  rw [bit_mkBitset_of_nodup _ hnd] at hb1
  have hmem_pm : permMask p vp' ∈ pList.map PEntry.pMask := by
    by_contra hnot; rw [ite_eq_right hnot] at hb1; omega
  rcases List.mem_map.mp hmem_pm with ⟨pe, hpe_mem, hpe_eq⟩
  have hpe_ok := hchk.1 pe hpe_mem
  simp only [Nat.beq_eq] at hpe_ok
  refine ⟨⟨i, hi48⟩, pe, hpe_mem, hep_eq ▸ hstab_lo, hvp_eq ▸ hpe_eq,
    hpe_ok.1.1.1.1.1, hpe_ok.1.1.1.1.2, hpe_ok.1.1.1.2, hpe_ok.1.1.2, hpe_ok.1.2, hpe_ok.2⟩

/-! ## Assembled Full-Root `checkAllP` Theorems from the 24 Shards -/

private theorem fullShard_DoubleClaw :
    checkAllP polyAscTbl polyDescTbl sumBiasedTbl q3IdxTbl q3UbTbl q3BaseTbl q3FacesTbl
      rootIdxDoubleClaw rootUbDoubleClaw hiListDoubleClaw pListDoubleClaw = true :=
  checkAllP_append (checkAllP_append checkShard_DoubleClawLow checkShard_DoubleClawMid)
    checkShard_DoubleClawHigh

private theorem fullShard_PathSix :
    checkAllP polyAscTbl polyDescTbl sumBiasedTbl q3IdxTbl q3UbTbl q3BaseTbl q3FacesTbl
      rootIdxPathSix rootUbPathSix hiListPathSix pListPathSix = true :=
  checkAllP_append
    (checkAllP_append
      (checkAllP_append
        (checkAllP_append
          (checkAllP_append checkShard_PathSixSlice1 checkShard_PathSixSlice2)
          checkShard_PathSixSlice3)
        checkShard_PathSixSlice4)
      checkShard_PathSixSlice5)
    checkShard_PathSixSlice6

private theorem fullShard_ClawPath :
    checkAllP polyAscTbl polyDescTbl sumBiasedTbl q3IdxTbl q3UbTbl q3BaseTbl q3FacesTbl
      rootIdxClawPath rootUbClawPath hiListClawPath pListClawPath = true :=
  checkAllP_append (checkAllP_append checkShard_ClawPathLow checkShard_ClawPathMid)
    checkShard_ClawPathHigh

private theorem fullShard_TwinPaths :
    checkAllP polyAscTbl polyDescTbl sumBiasedTbl q3IdxTbl q3UbTbl q3BaseTbl q3FacesTbl
      rootIdxTwinPaths rootUbTwinPaths hiListTwinPaths pListTwinPaths = true :=
  checkAllP_append (checkAllP_append checkShard_TwinPathsLow checkShard_TwinPathsMid)
    checkShard_TwinPathsHigh

private theorem fullShard_PathFive :
    checkAllP polyAscTbl polyDescTbl sumBiasedTbl q3IdxTbl q3UbTbl q3BaseTbl q3FacesTbl
      rootIdxPathFive rootUbPathFive hiListPathFive pListPathFive = true :=
  checkAllP_append (checkAllP_append checkShard_PathFiveLow checkShard_PathFiveMid)
    checkShard_PathFiveHigh

private theorem fullShard_ClawEdge :
    checkAllP polyAscTbl polyDescTbl sumBiasedTbl q3IdxTbl q3UbTbl q3BaseTbl q3FacesTbl
      rootIdxClawEdge rootUbClawEdge hiListClawEdge pListClawEdge = true :=
  checkAllP_append checkShard_ClawEdgeLow checkShard_ClawEdgeHigh

private theorem fullShard_CherryEdge :
    checkAllP polyAscTbl polyDescTbl sumBiasedTbl q3IdxTbl q3UbTbl q3BaseTbl q3FacesTbl
      rootIdxCherryEdge rootUbCherryEdge hiListCherryEdge pListCherryEdge = true :=
  checkAllP_append checkShard_CherryEdgeLow checkShard_CherryEdgeHigh

/-- Unified handler for any surviving root once `lo` is fixed and facet 6 maximizes `ub`. -/
private lemma surviving_root_psi_le
    {lo cLo ubLo : ℕ} {hiList : List HiEntry} {pList : List PEntry}
    (hcLo : cLo = getQ3Idx q3IdxTbl lo)
    (hubLo : ubLo = getQ3Ub q3UbTbl cLo)
    (hpCov : checkRootPCoverFast lo pList = true)
    (hpNd : (pList.map PEntry.pMask).Nodup)
    (hhiCov : checkRootHiCoverFast ubLo hiList = true)
    (hAllP : checkAllP polyAscTbl polyDescTbl sumBiasedTbl q3IdxTbl q3UbTbl q3BaseTbl q3FacesTbl
      cLo ubLo hiList pList = true)
    {K : SimpleGraph (QVert 4)} [DecidableRel K.Adj]
    (hK : IsC6Free K) (hclean : dirtyQ2Count4 K = 0)
    (hlo : facetMask (q4Mask K) 6 = lo)
    (hmax0 : ∀ f : Fin 8,
      getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (facetMask (q4Mask K) f)) ≤
        getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (facetMask (q4Mask K) 6))) :
    psiQ4 (q4Mask K) ≤ (TARGET_NUM : ℤ) := by
  have hmax : ∀ f : Fin 8, getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (facetMask (q4Mask K) f)) ≤ ubLo := by
    intro f
    have hf := hmax0 f
    rw [hlo, ← hcLo, ← hubLo] at hf
    exact hf
  have hcl_K := clean_facets_of_clean_q4 hK hclean
  have hloP : isCleanLoP lo (pillarMask (q4Mask K)) = true := hlo ▸ hcl_K.2
  obtain ⟨idx, pe, hpe_mem, hstab_lo, hpe_pm, hb0, hb1, hb2, hb3, hb4, hb5⟩ :=
    checkRootPCoverFast_sound hpCov hpNd (pillarMask_lt _) hloP
  set g := AutQ3.toAutQ4 (aut3OfIdx idx).inv
  set K3 := g.comap K
  have hK3 : IsC6Free K3 := (comap_isC6Free g) hK
  have hclean3 : dirtyQ2Count4 K3 = 0 := by rw [dirtyQ2Count4_autQ4_inv g K, hclean]
  have hcl3 := clean_facets_of_clean_q4 hK3 hclean3
  have hlp := aut3OfIdx_lo_and_pillar idx K
  have hlo3 : facetMask (q4Mask K3) 6 = lo := by rw [hlp.1, hlo, hstab_lo]
  have hp3 : pillarMask (q4Mask K3) = pe.pMask := by rw [hlp.2, hpe_pm]
  have hmax3 : ∀ f : Fin 8, getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (facetMask (q4Mask K3) f)) ≤ ubLo := by
    intro f
    obtain ⟨f', σ, hspec⟩ := autQ4_facet_pullback g f
    have hfac_eq : facetMask (q4Mask K3) f = q3Mask (σ.comap ((facetSubcube f').pullback K)) := by
      rw [facetMask_q4Mask_eq]
      exact q3Mask_eq_of_adj_iff fun u v => by simp only [OrientedSubcube.pullback, AutQ.comap, K3, hspec, SimpleGraph.comap_adj]
    have hcl_f' : isCleanQ3 (q3Mask ((facetSubcube f').pullback K)) = true := by
      rw [← facetMask_q4Mask_eq]; exact hcl_K.1 f'
    have hinv := (q3Ub_autQ3_inv σ ((facetSubcube f').pullback K) hcl_f').2
    rw [hfac_eq, hinv, ← facetMask_q4Mask_eq]
    exact hmax f'
  rw [← psiQ4_autQ4_inv g hK.1]
  by_cases hhi_prune : 7 * ubLo + getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (facetMask (q4Mask K3) 7)) ≤ TARGET_NUM
  · have hub_eq : ∀ f : Fin 8,
        q3UbInt f1EmptyRows f1EdgeRows u2Table (facetMask (q4Mask K3) f) =
          (getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (facetMask (q4Mask K3) f)) : ℤ) := fun f =>
      (q3Tables_spec_of_clean (facetMask_lt _ f) (hcl3.1 f)).2.2.1.symm
    have hsum_le : ∑ f : Fin 8, q3UbInt f1EmptyRows f1EdgeRows u2Table (facetMask (q4Mask K3) f) ≤
        (TARGET_NUM : ℤ) := by
      simp only [Fin.sum_univ_eight, hub_eq]
      have h0 := hmax3 0; have h1 := hmax3 1; have h2 := hmax3 2
      have h3 := hmax3 3; have h4 := hmax3 4; have h5 := hmax3 5; have h6 := hmax3 6
      omega
    exact le_trans (q4_ub_bound hcl3.1) hsum_le
  · obtain ⟨he, hhe_mem, hcHi, hubHi, hh0, hh1, hh2, hh3, hh4, hh5⟩ :=
      checkRootHiCoverFast_sound hhiCov (facetMask_lt _ 7) (hcl3.1 7) (hmax3 7) (by omega)
    have hpair := checkAllP_mem hAllP hpe_mem hhe_mem
    have hs : ∀ s : Fin 6,
        (sideContrib lo (loToSide.getD s.1 []) + sideContrib pe.pMask (pilToSide.getD s.1 [])) +
          sideContrib (facetMask (q4Mask K3) 7) (hiToSide.getD s.1 []) =
          facetMask (q4Mask K3) ⟨s.1, by omega⟩ := fun s => by
      rw [← hlo3, ← hp3]; exact side_decomp_eq (q4Mask K3) s
    exact checkOnePair_sound hcl3.1 hmax3 (by rw [hcLo, hlo3]) hubLo hcHi hubHi
      (by rw [hb0, hh0]; exact hs 0)
      (by rw [hb1, hh1]; exact hs 1)
      (by rw [hb2, hh2]; exact hs 2)
      (by rw [hb3, hh3]; exact hs 3)
      (by rw [hb4, hh4]; exact hs 4)
      (by rw [hb5, hh5]; exact hs 5)
      hpair

/-! ## Headline `Q₄` Certificate Theorems (`clean_q4_psi_le` & `any_c6free_q4_psi_le`) -/

private lemma canonQ3Masks_nodup : canonQ3Masks.Nodup := by decide

/-- Main clean-`Q₄` certificate soundness: every clean `C₆`-free subgraph `K ≤ Q₄` satisfies
`psiQ4 (q4Mask K) ≤ TARGET_NUM = 36037459`. -/
theorem clean_q4_psi_le {K : SimpleGraph (QVert 4)} [DecidableRel K.Adj]
    (hK : IsC6Free K) (hclean : dirtyQ2Count4 K = 0) :
    psiQ4 (q4Mask K) ≤ (TARGET_NUM : ℤ) := by
  -- Step 1: pick a facet `fStar : Fin 8` maximizing `getQ3Ub` and move it to facet `6` (`lo`)
  obtain ⟨fStar, _, hfStar_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin 8))
      (fun f => getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (facetMask (q4Mask K) f)))
      ⟨0, Finset.mem_univ _⟩
  have hcl_K := clean_facets_of_clean_q4 hK hclean
  set g1 := moveFacetToLo fStar
  set K1 := g1.comap K
  have hK1 : IsC6Free K1 := (comap_isC6Free g1) hK
  have hclean1 : dirtyQ2Count4 K1 = 0 := by rw [dirtyQ2Count4_autQ4_inv g1 K, hclean]
  have hcl_K1 := clean_facets_of_clean_q4 hK1 hclean1
  have hlo1_ub : getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (facetMask (q4Mask K1) 6)) =
      getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (facetMask (q4Mask K) fStar)) := by
    obtain ⟨σ, hspec⟩ := moveFacetToLo_maps_lo fStar
    have hspec' : ∀ x : QVert 3, g1.apply ((facetSubcube 6).vertex x) = (facetSubcube fStar).vertex (σ.apply x) := hspec
    have hfac_eq : facetMask (q4Mask K1) 6 =
        q3Mask (σ.comap ((facetSubcube fStar).pullback K)) := by
      rw [facetMask_q4Mask_eq]
      exact q3Mask_eq_of_adj_iff fun u v => by simp only [OrientedSubcube.pullback, AutQ.comap, K1, hspec', SimpleGraph.comap_adj]
    have hcl_f : isCleanQ3 (q3Mask ((facetSubcube fStar).pullback K)) = true := by
      rw [← facetMask_q4Mask_eq]; exact hcl_K.1 fStar
    rw [hfac_eq, (q3Ub_autQ3_inv σ ((facetSubcube fStar).pullback K) hcl_f).2, ← facetMask_q4Mask_eq]
  have hmax1 : ∀ f : Fin 8,
      getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (facetMask (q4Mask K1) f)) ≤
        getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (facetMask (q4Mask K1) 6)) := by
    intro f
    obtain ⟨f', σ, hspec⟩ := autQ4_facet_pullback g1 f
    have hfac_eq : facetMask (q4Mask K1) f = q3Mask (σ.comap ((facetSubcube f').pullback K)) := by
      rw [facetMask_q4Mask_eq]
      exact q3Mask_eq_of_adj_iff fun u v => by simp only [OrientedSubcube.pullback, AutQ.comap, K1, hspec, SimpleGraph.comap_adj]
    have hcl_f' : isCleanQ3 (q3Mask ((facetSubcube f').pullback K)) = true := by
      rw [← facetMask_q4Mask_eq]; exact hcl_K.1 f'
    rw [hfac_eq, (q3Ub_autQ3_inv σ ((facetSubcube f').pullback K) hcl_f').2,
      ← facetMask_q4Mask_eq, hlo1_ub]
    exact hfStar_max f' (Finset.mem_univ _)
  -- Step 2: map `lo(K1)` into `canonQ3Masks` via `cert_canonCoverage`
  have hlo1_mem : facetMask (q4Mask K1) 6 ∈ cleanQ3Masks := by
    have hidx := q3Idx_spec (facetMask_lt (q4Mask K1) 6)
    simp only [hcl_K1.1 6, ↓reduceIte] at hidx
    have hc : getQ3Idx q3IdxTbl (facetMask (q4Mask K1) 6) < cleanQ3Masks.length :=
      cleanQ3Masks_length ▸ hidx.1
    rw [← hidx.2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]
    exact List.getElem_mem hc
  have hcan := cert_canonCoverage
  unfold checkCanonCoverFast at hcan
  have hcan1 := List.all_eq_true.mp hcan _ hlo1_mem
  rw [List.any_eq_true] at hcan1
  rcases hcan1 with ⟨ep, hep_mem, hbit_can⟩
  obtain ⟨i, hi, hget_ep⟩ := List.mem_iff_getElem.mp hep_mem
  have hlenE : q3AutEdgePerms.length = 48 := by decide
  have hi48 : i < 48 := hlenE ▸ hi
  have hep_eq : q3AutEdgePerms.getD i [] = ep := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact hget_ep
  have hbit_bs : canonQ3Bitset = mkBitset canonQ3Masks := by
    have h := cert_bitsetsMatch
    unfold checkBitsetsMatch at h
    exact Nat.beq_eq.mp h
  have hcan_mem : permMask (facetMask (q4Mask K1) 6) ep ∈ canonQ3Masks := by
    have hb1 : bit canonQ3Bitset (permMask (facetMask (q4Mask K1) 6) ep) = 1 := Nat.beq_eq.mp hbit_can
    rw [hbit_bs, bit_mkBitset_of_nodup _ canonQ3Masks_nodup] at hb1
    by_contra hnot; rw [ite_eq_right hnot] at hb1; omega
  set g2 := AutQ3.toAutQ4 (aut3OfIdx ⟨i, hi48⟩).inv
  set K2 := g2.comap K1
  have hK2 : IsC6Free K2 := (comap_isC6Free g2) hK1
  have hclean2 : dirtyQ2Count4 K2 = 0 := by rw [dirtyQ2Count4_autQ4_inv g2 K1, hclean1]
  have hcl_K2 := clean_facets_of_clean_q4 hK2 hclean2
  have hlo2_eq : facetMask (q4Mask K2) 6 = permMask (facetMask (q4Mask K1) 6) ep := by
    rw [(aut3OfIdx_lo_and_pillar ⟨i, hi48⟩ K1).1, hep_eq]
  have hlo2_can : facetMask (q4Mask K2) 6 ∈ canonQ3Masks := hlo2_eq ▸ hcan_mem
  have hlo2_ub : getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (facetMask (q4Mask K2) 6)) =
      getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (facetMask (q4Mask K1) 6)) := by
    -- `g2` fixes facet `6` up to `(aut3OfIdx ⟨i, hi48⟩).inv`!
    obtain ⟨f', σ, hspec⟩ := autQ4_facet_pullback g2 6
    have hf'6 : f' = 6 := by
      have hcoord : ∀ x : QVert 3, g2.apply ((facetSubcube 6).vertex x) 3 = false := by
        intro x
        dsimp only [g2, AutQ3.toAutQ4, AutQ.apply, Equiv.coe_fn_mk]
        have h3 : ¬ ((3 : Fin 4).1 < 3) := by decide
        simp only [h3, ↓reduceDIte, Bool.xor_false]
        rw [(facetSubcube 6).vertex_other x (by
          intro j hj; have hv := congrArg Fin.val hj
          change (rem3Of4 ⟨(6 : Fin 8).1 / 2, by omega⟩ j).1 = 3 at hv
          rw [rem3Of4_val] at hv; dsimp only at hv; split_ifs at hv <;> omega)]
        simp [facetSubcube]
      have hconst : ∀ y : QVert 3, (facetSubcube f').vertex y 3 = false := by
        intro y
        have := congrFun (hspec (σ.inv.apply y)) 3
        rw [σ.apply_apply_inv, hcoord] at this; exact this.symm
      have hdiv : f'.1 / 2 = 3 := by
        by_contra hne
        have hmem : ∃ j : Fin 3, (facetSubcube f').dirs j = 3 := by
          refine ⟨2, Fin.ext ?_⟩
          change (rem3Of4 ⟨f'.1 / 2, by omega⟩ 2).1 = 3
          rw [rem3Of4_val]; dsimp only; rw [ite_eq_right (by omega)]; rfl
        rcases hmem with ⟨j, hj⟩
        have hT := hconst (fun _ => true)
        rw [← hj, (facetSubcube f').vertex_dirs] at hT; cases hT
      have hmod : f'.1 % 2 = 0 := by
        have hF := hconst (fun _ => false)
        rw [(facetSubcube f').vertex_other _ (by
          intro j hj; have hv := congrArg Fin.val hj
          change (rem3Of4 ⟨f'.1 / 2, by omega⟩ j).1 = 3 at hv
          rw [rem3Of4_val] at hv; dsimp only at hv; split_ifs at hv <;> omega)] at hF
        simp only [facetSubcube, hdiv] at hF
        by_cases h1 : f'.1 % 2 = 1 <;> simp_all
      exact Fin.ext (by omega)
    subst hf'6
    have hfac_eq : facetMask (q4Mask K2) 6 = q3Mask (σ.comap ((facetSubcube 6).pullback K1)) := by
      rw [facetMask_q4Mask_eq]
      exact q3Mask_eq_of_adj_iff fun u v => by simp only [OrientedSubcube.pullback, AutQ.comap, K2, hspec, SimpleGraph.comap_adj]
    have hcl6 : isCleanQ3 (q3Mask ((facetSubcube 6).pullback K1)) = true := by
      rw [← facetMask_q4Mask_eq]; exact hcl_K1.1 6
    rw [hfac_eq, (q3Ub_autQ3_inv σ ((facetSubcube 6).pullback K1) hcl6).2, ← facetMask_q4Mask_eq]
  have hmax2 : ∀ f : Fin 8,
      getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (facetMask (q4Mask K2) f)) ≤
        getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (facetMask (q4Mask K2) 6)) := by
    intro f
    obtain ⟨f', σ, hspec⟩ := autQ4_facet_pullback g2 f
    have hfac_eq : facetMask (q4Mask K2) f = q3Mask (σ.comap ((facetSubcube f').pullback K1)) := by
      rw [facetMask_q4Mask_eq]
      exact q3Mask_eq_of_adj_iff fun u v => by simp only [OrientedSubcube.pullback, AutQ.comap, K2, hspec, SimpleGraph.comap_adj]
    have hcl_f' : isCleanQ3 (q3Mask ((facetSubcube f').pullback K1)) = true := by
      rw [← facetMask_q4Mask_eq]; exact hcl_K1.1 f'
    rw [hfac_eq, (q3Ub_autQ3_inv σ ((facetSubcube f').pullback K1) hcl_f').2,
      ← facetMask_q4Mask_eq, hlo2_ub]
    exact hmax1 f'
  rw [← psiQ4_autQ4_inv g1 hK.1, ← psiQ4_autQ4_inv g2 hK1.1]
  -- Step 3: either `lo(K2)` is pruned (`8 * ub ≤ TARGET_NUM`) or it is one of the 12 surviving roots!
  by_cases hsurv : facetMask (q4Mask K2) 6 ∈ survivingRootMasks
  · simp only [survivingRootMasks, List.mem_cons, List.not_mem_nil, or_false] at hsurv
    rcases hsurv with h | h | h | h | h | h | h | h | h | h | h | h
    · exact surviving_root_psi_le (by decide +kernel) (by decide +kernel) rootPCover_DoubleClaw
        (by decide +kernel) rootHiCover_DoubleClaw fullShard_DoubleClaw hK2 hclean2 h hmax2
    · exact surviving_root_psi_le (by decide +kernel) (by decide +kernel) rootPCover_PathSix
        (by decide +kernel) rootHiCover_PathSix fullShard_PathSix hK2 hclean2 h hmax2
    · exact surviving_root_psi_le (by decide +kernel) (by decide +kernel) rootPCover_ClawPath
        (by decide +kernel) rootHiCover_ClawPath fullShard_ClawPath hK2 hclean2 h hmax2
    · exact surviving_root_psi_le (by decide +kernel) (by decide +kernel) rootPCover_TwinPaths
        (by decide +kernel) rootHiCover_TwinPaths fullShard_TwinPaths hK2 hclean2 h hmax2
    · exact surviving_root_psi_le (by decide +kernel) (by decide +kernel) rootPCover_PathFive
        (by decide +kernel) rootHiCover_PathFive fullShard_PathFive hK2 hclean2 h hmax2
    · exact surviving_root_psi_le (by decide +kernel) (by decide +kernel) rootPCover_ClawEdge
        (by decide +kernel) rootHiCover_ClawEdge fullShard_ClawEdge hK2 hclean2 h hmax2
    · exact surviving_root_psi_le (by decide +kernel) (by decide +kernel) rootPCover_CherryEdge
        (by decide +kernel) rootHiCover_CherryEdge fullShard_CherryEdge hK2 hclean2 h hmax2
    · exact surviving_root_psi_le (by decide +kernel) (by decide +kernel) rootPCover_PathFiveEdge
        (by decide +kernel) rootHiCover_PathFiveEdge checkShard_PathFiveEdge hK2 hclean2 h hmax2
    · exact surviving_root_psi_le (by decide +kernel) (by decide +kernel) rootPCover_SplitPaths
        (by decide +kernel) rootHiCover_SplitPaths checkShard_SplitPaths hK2 hclean2 h hmax2
    · exact surviving_root_psi_le (by decide +kernel) (by decide +kernel) rootPCover_DoublePathThree
        (by decide +kernel) rootHiCover_DoublePathThree checkShard_DoublePathThree hK2 hclean2 h hmax2
    · exact surviving_root_psi_le (by decide +kernel) (by decide +kernel) rootPCover_Claw
        (by decide +kernel) rootHiCover_Claw checkShard_Claw hK2 hclean2 h hmax2
    · exact surviving_root_psi_le (by decide +kernel) (by decide +kernel) rootPCover_SkewPaths
        (by decide +kernel) rootHiCover_SkewPaths checkShard_SkewPaths hK2 hclean2 h hmax2
  · have hpr := cert_prunedRoots
    unfold checkPrunedRoots at hpr
    have hp1 := List.all_eq_true.mp hpr _ hlo2_can
    have hnot_c : survivingRootMasks.contains (facetMask (q4Mask K2) 6) = false := by
      simp [hsurv]
    rw [hnot_c] at hp1
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.ble_eq] at hp1
    change 8 * getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (facetMask (q4Mask K2) 6)) ≤ TARGET_NUM at hp1
    have hub_eq : ∀ f : Fin 8,
        q3UbInt f1EmptyRows f1EdgeRows u2Table (facetMask (q4Mask K2) f) =
          (getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (facetMask (q4Mask K2) f)) : ℤ) := fun f =>
      (q3Tables_spec_of_clean (facetMask_lt _ f) (hcl_K2.1 f)).2.2.1.symm
    have hsum_le : ∑ f : Fin 8, q3UbInt f1EmptyRows f1EdgeRows u2Table (facetMask (q4Mask K2) f) ≤
        (TARGET_NUM : ℤ) := by
      simp only [Fin.sum_univ_eight, hub_eq]
      have h0 := hmax2 0; have h1 := hmax2 1; have h2 := hmax2 2
      have h3 := hmax2 3; have h4 := hmax2 4; have h5 := hmax2 5; have h7 := hmax2 7
      omega
    exact le_trans (q4_ub_bound hcl_K2.1) hsum_le

/-- Universal `C₆`-free `Q₄` inequality (both clean and dirty configurations):
`psiQ4 (q4Mask K) ≤ TARGET_NUM + G_DIRTY * dirtyQ2Count4 K`. -/
theorem any_c6free_q4_psi_le {K : SimpleGraph (QVert 4)} [DecidableRel K.Adj]
    (hK : IsC6Free K) :
    psiQ4 (q4Mask K) ≤ (TARGET_NUM : ℤ) + (G_DIRTY : ℤ) * (dirtyQ2Count4 K : ℤ) := by
  by_cases hclean : dirtyQ2Count4 K = 0
  · rw [hclean]; simp only [Nat.cast_zero, mul_zero, add_zero]
    exact clean_q4_psi_le hK hclean
  · have hd_ge1 : (1 : ℤ) ≤ (dirtyQ2Count4 K : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hclean
    -- Trivial upper bound for any subgraph of Q₄: 96*S² + 96*D1_INT + 96*D2_INT = TARGET_NUM + G_DIRTY!
    have hedge_le : (∑ f : Fin 8, ((SCALE_S2 * popcountN 12 (facetMask (q4Mask K) f) : ℕ) : ℤ)) ≤
        (DENOM : ℤ) := by
      have h1 : ∑ f : Fin 8, popcountN 12 (facetMask (q4Mask K) f) ≤ 96 := by
        calc ∑ f : Fin 8, popcountN 12 (facetMask (q4Mask K) f)
            ≤ ∑ _f : Fin 8, 12 := Finset.sum_le_sum fun f _ => popcountN_le 12 _
          _ = 96 := by decide
      have h2 : (∑ f : Fin 8, ((SCALE_S2 * popcountN 12 (facetMask (q4Mask K) f) : ℕ) : ℤ)) =
          (SCALE_S2 : ℤ) * ((∑ f : Fin 8, popcountN 12 (facetMask (q4Mask K) f) : ℕ) : ℤ) := by
        simp only [Nat.cast_mul, ← Finset.mul_sum, Nat.cast_sum]
      rw [h2]
      have h1Z : ((∑ f : Fin 8, popcountN 12 (facetMask (q4Mask K) f) : ℕ) : ℤ) ≤ 96 := by
        exact_mod_cast h1
      have hden : (SCALE_S2 : ℤ) * 96 = (DENOM : ℤ) := by decide
      nlinarith
    have hq1_le : (∑ f : Fin 8, q1ScoreQ3 f1EmptyRows f1EdgeRows (facetMask (q4Mask K) f)) ≤
        96 * (D1_INT : ℤ) := by
      have hf : ∀ f : Fin 8, q1ScoreQ3 f1EmptyRows f1EdgeRows (facetMask (q4Mask K) f) ≤ 12 * (D1_INT : ℤ) := by
        intro f
        rw [facetMask_q4Mask_eq, q1ScoreQ3_eq_sum_edge1]
        calc ∑ idx : Fin 12, M1 _ _ _
            ≤ ∑ _idx : Fin 12, (D1_INT : ℤ) :=
              Finset.sum_le_sum fun idx _ => M1_le_D1 (q1Bit_lt _ _) (extQ1Mask_lt _ _ _) (extQ1Mask_lt _ _ _)
          _ = 12 * (D1_INT : ℤ) := by simp
      calc ∑ f : Fin 8, q1ScoreQ3 f1EmptyRows f1EdgeRows (facetMask (q4Mask K) f)
          ≤ ∑ _f : Fin 8, 12 * (D1_INT : ℤ) := Finset.sum_le_sum fun f _ => hf f
        _ = 96 * (D1_INT : ℤ) := by simp; ring
    have hq2_le : 4 * q4Q2Score (q4Mask K) ≤ 96 * (D2_INT : ℤ) := by
      have h1 : q4Q2Score (q4Mask K) ≤ 24 * (D2_INT : ℤ) := by
        unfold q4Q2Score
        calc ∑ idx : Fin 24, M2 _ _
            ≤ ∑ _idx : Fin 24, (D2_INT : ℤ) :=
              Finset.sum_le_sum fun idx _ => M2_le_D2 _ _ (faceGidx_lt _ _) (faceGidx_lt _ _)
          _ = 24 * (D2_INT : ℤ) := by simp
      linarith
    have hpsi_le : psiQ4 (q4Mask K) ≤ (DENOM : ℤ) + 96 * (D1_INT : ℤ) + 96 * (D2_INT : ℤ) := by
      unfold psiQ4 q3BaseInt
      have hmul : ∀ a b : ℕ, a.mul b = a * b := fun _ _ => rfl
      simp only [Finset.sum_add_distrib, Int.ofNat_eq_natCast, hmul]
      linarith
    have hg_eq : (DENOM : ℤ) + 96 * (D1_INT : ℤ) + 96 * (D2_INT : ℤ) = (TARGET_NUM : ℤ) + (G_DIRTY : ℤ) := by
      decide
    have hg_pos : (0 : ℤ) ≤ (G_DIRTY : ℤ) := by decide
    nlinarith

end TruthMines.Results.HypercubeC6Turan
