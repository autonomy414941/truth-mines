module

public import TruthMines.Core.Combinatorics.Hypercube.Geometry
public import TruthMines.Core.Verification.HypercubeAutomorphismTables

/-!
# Hypercube automorphism generators and facet transport

The native coordinate-permutation and bit-flip actions agree with the exact
ordered geometry tables. Generation, extension of a three-face automorphism
to the four-cube, and moving a facet to the lower one are independent of the
numerical flag certificates and forbidden-cycle hypotheses.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Combinatorics.Hypercube

open TruthMines.Core.Verification.HypercubeMask

/-- Extract the 8-bit pillar mask (edges `24..31`) from a 32-bit `Q₄` mask `m4`. -/
def pillarMask (m4 : ℕ) : ℕ :=
  extractMask m4 [24, 25, 26, 27, 28, 29, 30, 31]

lemma pillarMask_lt (m4 : ℕ) : pillarMask m4 < 256 :=
  extractMask_lt m4 [24, 25, 26, 27, 28, 29, 30, 31]

/-! ## Automorphism composition and three-cube generators -/

/-- Composition `(g1 * g2).apply v = g1.apply (g2.apply v)`. -/
def AutQ.comp {d : ℕ} (g1 g2 : AutQ d) : AutQ d where
  perm := g1.perm.trans g2.perm
  flip := fun i => xor (g2.flip (g1.perm i)) (g1.flip i)

lemma AutQ.comp_apply {d : ℕ} (g1 g2 : AutQ d) (v : QVert d) :
    (g1.comp g2).apply v = g1.apply (g2.apply v) := by
  ext i
  simp only [AutQ.comp, AutQ.apply, Equiv.trans_apply]
  cases v (g2.perm (g1.perm i)) <;> cases g2.flip (g1.perm i) <;> cases g1.flip i <;> rfl

lemma AutQ.comap_comp {d : ℕ} (g1 g2 : AutQ d) (K : SimpleGraph (QVert d)) :
    (g1.comp g2).comap K = g2.comap (g1.comap K) := by
  ext u v; simp only [AutQ.comap, AutQ.comp_apply, SimpleGraph.comap_adj]

lemma q3Mask_eq_of_adj_iff {G1 G2 : SimpleGraph (QVert 3)} [DecidableRel G1.Adj]
    [DecidableRel G2.Adj] (h : ∀ u v, G1.Adj u v ↔ G2.Adj u v) : q3Mask G1 = q3Mask G2 := by
  refine eq_of_bit_eq (show q3Mask G1 < 2 ^ 12 from q3Mask_lt _)
    (show q3Mask G2 < 2 ^ 12 from q3Mask_lt _) fun k hk => ?_
  rw [q3Mask, bit_graphMaskOfEdges, ite_eq_left (show k < q3Edges.length from hk),
    q3Mask, bit_graphMaskOfEdges, ite_eq_left (show k < q3Edges.length from hk)]
  by_cases hadj : G1.Adj (natToVert 3 (q3Edges.getD k (0, 0)).1) (natToVert 3 (q3Edges.getD k (0, 0)).2)
  · rw [ite_eq_left hadj, ite_eq_left ((h _ _).mp hadj)]
  · rw [ite_eq_right hadj, ite_eq_right (fun h2 => hadj ((h _ _).mpr h2))]

/-- The 3 generators of `AutQ 3` corresponding to `q3GenEdgePerms`: `swap01`, `swap12`, `flip0`. -/
def aut3GenSwap01 : AutQ 3 := ⟨Equiv.swap 0 1, fun _ => false⟩
def aut3GenSwap12 : AutQ 3 := ⟨Equiv.swap 1 2, fun _ => false⟩
def aut3GenFlip0 : AutQ 3 := ⟨Equiv.refl _, fun i => decide (i = 0)⟩

private lemma aut3Gen_edges_match (gi : Fin 3) (k : Fin 12) :
    let g := match gi with | ⟨0, _⟩ => aut3GenSwap01 | ⟨1, _⟩ => aut3GenSwap12 | ⟨2, _⟩ => aut3GenFlip0
    let ep := q3GenEdgePerms.getD gi.1 []
    let e := q3Edges.getD k.1 (0, 0)
    let u := vertToNat (g.inv.apply (natToVert 3 e.1))
    let v := vertToNat (g.inv.apply (natToVert 3 e.2))
    let e' := q3Edges.getD (ep.getD k.1 0) (0, 0)
    (u = e'.1 ∧ v = e'.2) ∨ (u = e'.2 ∧ v = e'.1) := by
  fin_cases gi <;> fin_cases k <;> decide

private lemma aut3Gen_isPerm (gi : Fin 3) :
    (q3GenEdgePerms.getD gi.1 []).length = 12 ∧ ∀ k < 12, k ∈ q3GenEdgePerms.getD gi.1 [] := by
  fin_cases gi <;> decide

lemma q3Mask_comap_gen (gi : Fin 3) (K : SimpleGraph (QVert 3)) [DecidableRel K.Adj] :
    let g := match gi with | ⟨0, _⟩ => aut3GenSwap01 | ⟨1, _⟩ => aut3GenSwap12 | ⟨2, _⟩ => aut3GenFlip0
    q3Mask (g.comap K) = permMask (q3Mask K) (q3GenEdgePerms.getD gi.1 []) := by
  dsimp only
  set g := match gi with | ⟨0, _⟩ => aut3GenSwap01 | ⟨1, _⟩ => aut3GenSwap12 | ⟨2, _⟩ => aut3GenFlip0
  set ep := q3GenEdgePerms.getD gi.1 []
  have hp := aut3Gen_isPerm gi
  refine eq_of_bit_eq (show q3Mask (g.comap K) < 2 ^ 12 from q3Mask_lt _)
    (permMask_perm_spec hp.1 hp.2 _).1 fun j hj => ?_
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp (hp.2 j hj)
  have hk12 : k < 12 := hp.1 ▸ hk
  have hkd : ep.getD k 0 = j := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]; exact hget
  rw [← hkd, (permMask_perm_spec hp.1 hp.2 _).2 ⟨k, hk12⟩,
    q3Mask, bit_graphMaskOfEdges, ite_eq_left (show ep.getD k 0 < q3Edges.length from by change _ < 12; omega),
    q3Mask, bit_graphMaskOfEdges, ite_eq_left (show (⟨k, hk12⟩ : Fin 12).1 < q3Edges.length from hk12)]
  have hm := aut3Gen_edges_match gi ⟨k, hk12⟩
  dsimp only at hm
  set e := q3Edges.getD k (0, 0)
  set e' := q3Edges.getD (ep.getD k 0) (0, 0)
  -- Notice `g.apply (g.inv.apply x) = x`, so `(g.comap K).Adj (natToVert 3 e'.1) (natToVert 3 e'.2)` ↔ `K.Adj (natToVert 3 e.1) (natToVert 3 e.2)`!
  have hiff : K.Adj (g.apply (natToVert 3 e'.1)) (g.apply (natToVert 3 e'.2)) ↔
      K.Adj (natToVert 3 e.1) (natToVert 3 e.2) := by
    have hu : natToVert 3 (vertToNat (g.inv.apply (natToVert 3 e.1))) = g.inv.apply (natToVert 3 e.1) :=
      natToVert_vertToNat _
    have hv : natToVert 3 (vertToNat (g.inv.apply (natToVert 3 e.2))) = g.inv.apply (natToVert 3 e.2) :=
      natToVert_vertToNat _
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2, hu, hv, g.apply_apply_inv, g.apply_apply_inv]
    · rw [← h1, ← h2, hu, hv, g.apply_apply_inv, g.apply_apply_inv]
      exact ⟨K.adj_symm, K.adj_symm⟩
  change (if K.Adj (g.apply (natToVert 3 e'.1)) (g.apply (natToVert 3 e'.2)) then 1 else 0) =
    if K.Adj (natToVert 3 e.1) (natToVert 3 e.2) then 1 else 0
  by_cases hadj : K.Adj (natToVert 3 e.1) (natToVert 3 e.2)
  · rw [ite_eq_left (hiff.mpr hadj), ite_eq_left hadj]
  · rw [ite_eq_right (fun h => hadj (hiff.mp h)), ite_eq_right hadj]

/-- The three certified generators suffice for every automorphism of the three-cube:
two adjacent coordinate swaps and a flip of the first coordinate. -/
theorem aut3_induction (P : AutQ 3 → Prop)
    (hcomp : ∀ {a b : AutQ 3}, P a → P b → P (a.comp b))
    (hid : P ⟨Equiv.refl _, fun _ => false⟩)
    (hS01 : P aut3GenSwap01) (hS12 : P aut3GenSwap12) (hF0 : P aut3GenFlip0)
    (g : AutQ 3) : P g := by
  have hF1 : P ⟨Equiv.refl _, fun i => decide (i = 1)⟩ := by
    have heq : (⟨Equiv.refl _, fun i => decide (i = 1)⟩ : AutQ 3) =
        (aut3GenSwap01.comp aut3GenFlip0).comp aut3GenSwap01 := by
      ext i
      · fin_cases i <;> decide
      · fin_cases i <;> decide
    rw [heq]; exact hcomp (hcomp hS01 hF0) hS01
  have hF2 : P ⟨Equiv.refl _, fun i => decide (i = 2)⟩ := by
    have heq : (⟨Equiv.refl _, fun i => decide (i = 2)⟩ : AutQ 3) =
        (aut3GenSwap12.comp ⟨Equiv.refl _, fun i => decide (i = 1)⟩).comp aut3GenSwap12 := by
      ext i
      · fin_cases i <;> decide
      · fin_cases i <;> decide
    rw [heq]; exact hcomp (hcomp hS12 hF1) hS12
  have hfl : ∀ fl : QVert 3, P ⟨Equiv.refl _, fl⟩ := by
    intro fl
    let a0 : AutQ 3 := if fl 0 then aut3GenFlip0 else ⟨Equiv.refl _, fun _ => false⟩
    let a1 : AutQ 3 := if fl 1 then ⟨Equiv.refl _, fun i => decide (i = 1)⟩ else ⟨Equiv.refl _, fun _ => false⟩
    let a2 : AutQ 3 := if fl 2 then ⟨Equiv.refl _, fun i => decide (i = 2)⟩ else ⟨Equiv.refl _, fun _ => false⟩
    have ha0 : P a0 := by
      cases h0 : fl 0
      · simpa [a0, h0] using hid
      · simpa [a0, h0] using hF0
    have ha1 : P a1 := by
      cases h1 : fl 1
      · simpa [a1, h1] using hid
      · simpa [a1, h1] using hF1
    have ha2 : P a2 := by
      cases h2 : fl 2
      · simpa [a2, h2] using hid
      · simpa [a2, h2] using hF2
    have heq : (⟨Equiv.refl _, fl⟩ : AutQ 3) = (a0.comp a1).comp a2 := by
      ext i
      · cases h0 : fl 0 <;> cases h1 : fl 1 <;> cases h2 : fl 2 <;>
          simp [a0, a1, a2, h0, h1, h2, AutQ.comp, aut3GenFlip0]
      · fin_cases i <;> cases h0 : fl 0 <;> cases h1 : fl 1 <;> cases h2 : fl 2 <;>
          simp [a0, a1, a2, h0, h1, h2, AutQ.comp, aut3GenFlip0]
    rw [heq]; exact hcomp (hcomp ha0 ha1) ha2
  have hperm : ∀ π : Equiv.Perm (Fin 3), P ⟨π, fun _ => false⟩ := by
    intro π
    have hmem : π = Equiv.refl _ ∨ π = Equiv.swap 0 1 ∨ π = Equiv.swap 1 2 ∨
        π = (Equiv.swap 1 2).trans (Equiv.swap 0 1) ∨
        π = (Equiv.swap 0 1).trans (Equiv.swap 1 2) ∨
        π = ((Equiv.swap 0 1).trans (Equiv.swap 1 2)).trans (Equiv.swap 0 1) := by
      have hfin : ∀ σ : Equiv.Perm (Fin 3),
          σ = Equiv.refl _ ∨ σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 1 2 ∨
          σ = (Equiv.swap 1 2).trans (Equiv.swap 0 1) ∨
          σ = (Equiv.swap 0 1).trans (Equiv.swap 1 2) ∨
          σ = ((Equiv.swap 0 1).trans (Equiv.swap 1 2)).trans (Equiv.swap 0 1) := by decide
      exact hfin π
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hid
    · exact hS01
    · exact hS12
    · have heq : (⟨(Equiv.swap 1 2).trans (Equiv.swap 0 1), fun _ => false⟩ : AutQ 3) =
          aut3GenSwap12.comp aut3GenSwap01 := by ext i <;> simp [AutQ.comp, aut3GenSwap01, aut3GenSwap12]
      rw [heq]; exact hcomp hS12 hS01
    · have heq : (⟨(Equiv.swap 0 1).trans (Equiv.swap 1 2), fun _ => false⟩ : AutQ 3) =
          aut3GenSwap01.comp aut3GenSwap12 := by ext i <;> simp [AutQ.comp, aut3GenSwap01, aut3GenSwap12]
      rw [heq]; exact hcomp hS01 hS12
    · have heq : (⟨((Equiv.swap 0 1).trans (Equiv.swap 1 2)).trans (Equiv.swap 0 1), fun _ => false⟩ : AutQ 3) =
          aut3GenSwap01.comp (aut3GenSwap12.comp aut3GenSwap01) := by
        ext i <;> simp [AutQ.comp, aut3GenSwap01, aut3GenSwap12, Equiv.trans_assoc]
      rw [heq]; exact hcomp hS01 (hcomp hS12 hS01)
  have hg_decomp : g = (⟨Equiv.refl _, g.flip⟩ : AutQ 3).comp ⟨g.perm, fun _ => false⟩ := by
    ext i <;> simp [AutQ.comp]
  rw [hg_decomp]
  exact hcomp (hfl g.flip) (hperm g.perm)

/-! ## Explicit `AutQ 3` Table Embedding into `AutQ 4` -/

/-- The 6 permutations of `Fin 3` in `itertools.permutations(range(3))` order. -/
def perms3 : List (Equiv.Perm (Fin 3)) :=
  [Equiv.refl _,
   Equiv.swap 1 2,
   Equiv.swap 0 1,
   (Equiv.swap 1 2).trans (Equiv.swap 0 1),
   (Equiv.swap 0 1).trans (Equiv.swap 1 2),
   ((Equiv.swap 0 1).trans (Equiv.swap 1 2)).trans (Equiv.swap 0 1)]

/-- The `idx`-th element (`idx : Fin 48`) of `AutQ 3`, matching `q3AutVertPerms` and `q3AutEdgePerms`. -/
def aut3OfIdx (idx : Fin 48) : AutQ 3 where
  perm := perms3.getD (idx.1 % 6) (Equiv.refl _)
  flip := natToVert 3 (idx.1 / 6)

private lemma aut3OfIdx_vert_match (idx : Fin 48) (v : Fin 8) :
    vertToNat ((aut3OfIdx idx).apply (natToVert 3 v.1)) =
      (q3AutVertPerms.getD idx.1 []).getD v.1 0 := by
  revert idx v; decide

private lemma aut3OfIdx_edge_match (idx : Fin 48) (k : Fin 12) :
    let e := q3Edges.getD k.1 (0, 0)
    let u := vertToNat ((aut3OfIdx idx).apply (natToVert 3 e.1))
    let v := vertToNat ((aut3OfIdx idx).apply (natToVert 3 e.2))
    let e' := q3Edges.getD ((q3AutEdgePerms.getD idx.1 []).getD k.1 0) (0, 0)
    (u = e'.1 ∧ v = e'.2) ∨ (u = e'.2 ∧ v = e'.1) := by
  revert idx k; decide

lemma q3AutEdgePerms_isPerm (idx : Fin 48) :
    (q3AutEdgePerms.getD idx.1 []).length = 12 ∧ ∀ k < 12, k ∈ q3AutEdgePerms.getD idx.1 [] := by
  revert idx; decide

private lemma q3AutVertPerms_isPerm (idx : Fin 48) :
    (q3AutVertPerms.getD idx.1 []).length = 8 ∧ ∀ k < 8, k ∈ q3AutVertPerms.getD idx.1 [] := by
  revert idx; decide

/-- Extend `σ : AutQ 3` to `AutQ 4` acting trivially on coordinate `3`. -/
def AutQ3.toAutQ4 (σ : AutQ 3) : AutQ 4 where
  perm :=
    { toFun := fun i => if h : i.1 < 3 then ⟨(σ.perm ⟨i.1, h⟩).1, by omega⟩ else ⟨3, by decide⟩
      invFun := fun i => if h : i.1 < 3 then ⟨(σ.perm.symm ⟨i.1, h⟩).1, by omega⟩ else ⟨3, by decide⟩
      left_inv := fun i => by
        dsimp only; by_cases h : i.1 < 3
        · simp only [h, ↓reduceDIte, Fin.is_lt, Fin.eta, Equiv.symm_apply_apply]
        · simp only [h, ↓reduceDIte]
          have h3 : ¬ ((⟨3, by decide⟩ : Fin 4).1 < 3) := by decide
          rw [dite_eq_right h3]; exact Fin.ext (by dsimp only; omega)
      right_inv := fun i => by
        dsimp only; by_cases h : i.1 < 3
        · simp only [h, ↓reduceDIte, Fin.is_lt, Fin.eta, Equiv.apply_symm_apply]
        · simp only [h, ↓reduceDIte]
          have h3 : ¬ ((⟨3, by decide⟩ : Fin 4).1 < 3) := by decide
          rw [dite_eq_right h3]; exact Fin.ext (by dsimp only; omega) }
  flip := fun i => if h : i.1 < 3 then σ.flip ⟨i.1, h⟩ else false

/-- Pushing `K` forward by `σ = aut3OfIdx idx` (i.e. `comap (σ.inv.toAutQ4)`) transforms facet `6`
(`lo`) by `permMask · ep` and `pillarMask` by `permMask · vp`. -/
lemma aut3OfIdx_lo_and_pillar (idx : Fin 48) (K : SimpleGraph (QVert 4)) [DecidableRel K.Adj] :
    let g := (AutQ3.toAutQ4 (aut3OfIdx idx).inv)
    facetMask (q4Mask (g.comap K)) 6 = permMask (facetMask (q4Mask K) 6) (q3AutEdgePerms.getD idx.1 []) ∧
    pillarMask (q4Mask (g.comap K)) = permMask (pillarMask (q4Mask K)) (q3AutVertPerms.getD idx.1 []) := by
  dsimp only
  set σ := aut3OfIdx idx
  set g := AutQ3.toAutQ4 σ.inv
  have hto4_vert : ∀ (x : QVert 3) (b : Bool),
      g.apply (fun j : Fin 4 => if h : j.1 < 3 then x ⟨j.1, h⟩ else b) =
        fun j : Fin 4 => if h : j.1 < 3 then σ.inv.apply x ⟨j.1, h⟩ else b := by
    intro x b; ext j; dsimp only [g, AutQ3.toAutQ4, AutQ.apply, Equiv.coe_fn_mk]
    by_cases h : j.1 < 3
    · simp only [h, ↓reduceDIte, Fin.is_lt]
    · simp only [h, ↓reduceDIte, Bool.xor_false]
      rw [dite_eq_right (by decide)]
  have hfac6_vert : ∀ x : QVert 3,
      (facetSubcube 6).vertex x = fun j : Fin 4 => if h : j.1 < 3 then x ⟨j.1, h⟩ else false := by
    intro x; ext j
    by_cases h : j.1 < 3
    · rw [dite_eq_left h]
      have hd : (facetSubcube 6).dirs ⟨j.1, h⟩ = j := by
        apply Fin.ext
        change (rem3Of4 ⟨(6 : Fin 8).1 / 2, by omega⟩ ⟨j.1, h⟩).1 = j.1
        have h6 : (6 : Fin 8).1 / 2 = 3 := by decide
        rw [rem3Of4_val]; dsimp only; split_ifs <;> omega
      conv_lhs => rw [← hd]
      rw [(facetSubcube 6).vertex_dirs]
    · rw [dite_eq_right h]
      rw [(facetSubcube 6).vertex_other x (by
        intro i hi; have hv := congrArg Fin.val hi
        change (rem3Of4 ⟨(6 : Fin 8).1 / 2, by omega⟩ i).1 = j.1 at hv
        rw [rem3Of4_val] at hv; dsimp only at hv; split_ifs at hv <;> omega)]
      simp [facetSubcube]
  constructor
  · have hp := q3AutEdgePerms_isPerm idx
    rw [facetMask_q4Mask_eq, facetMask_q4Mask_eq]
    refine eq_of_bit_eq (show q3Mask _ < 2 ^ 12 from q3Mask_lt _)
      (permMask_perm_spec hp.1 hp.2 _).1 fun j hj => ?_
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp (hp.2 j hj)
    have hk12 : k < 12 := hp.1 ▸ hk
    have hkd : (q3AutEdgePerms.getD idx.1 []).getD k 0 = j := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]; exact hget
    rw [← hkd, (permMask_perm_spec hp.1 hp.2 _).2 ⟨k, hk12⟩,
      q3Mask, bit_graphMaskOfEdges,
      ite_eq_left (show (q3AutEdgePerms.getD idx.1 []).getD k 0 < q3Edges.length from by change _ < 12; omega),
      q3Mask, bit_graphMaskOfEdges, ite_eq_left (show (⟨k, hk12⟩ : Fin 12).1 < q3Edges.length from hk12)]
    have hm := aut3OfIdx_edge_match idx ⟨k, hk12⟩
    dsimp only at hm
    set e := q3Edges.getD k (0, 0)
    set e' := q3Edges.getD ((q3AutEdgePerms.getD idx.1 []).getD k 0) (0, 0)
    change (if K.Adj (g.apply ((facetSubcube 6).vertex (natToVert 3 e'.1)))
                     (g.apply ((facetSubcube 6).vertex (natToVert 3 e'.2))) then 1 else 0) =
      if K.Adj ((facetSubcube 6).vertex (natToVert 3 e.1))
               ((facetSubcube 6).vertex (natToVert 3 e.2)) then 1 else 0
    simp only [hfac6_vert, hto4_vert]
    have hu := natToVert_vertToNat (σ.apply (natToVert 3 e.1))
    have hv := natToVert_vertToNat (σ.apply (natToVert 3 e.2))
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2, hu, hv, σ.apply_inv_apply, σ.apply_inv_apply]
    · rw [← h1, ← h2, hu, hv, σ.apply_inv_apply, σ.apply_inv_apply]
      exact ite_adj_symm K _ _
  · have hp := q3AutVertPerms_isPerm idx
    refine eq_of_bit_eq (show pillarMask _ < 2 ^ 8 from pillarMask_lt _)
      (permMask_perm_spec hp.1 hp.2 _).1 fun j hj => ?_
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp (hp.2 j hj)
    have hk8 : k < 8 := hp.1 ▸ hk
    have hkd : (q3AutVertPerms.getD idx.1 []).getD k 0 = j := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]; exact hget
    rw [← hkd, (permMask_perm_spec hp.1 hp.2 _).2 ⟨k, hk8⟩]
    have hpil_bit : ∀ (G : SimpleGraph (QVert 4)) [DecidableRel G.Adj] (v : Fin 8),
        bit (pillarMask (q4Mask G)) v.1 =
          if G.Adj (fun i : Fin 4 => if h : i.1 < 3 then natToVert 3 v.1 ⟨i.1, h⟩ else false)
                   (fun i : Fin 4 => if h : i.1 < 3 then natToVert 3 v.1 ⟨i.1, h⟩ else true)
          then 1 else 0 := by
      intro G _ v
      unfold pillarMask
      rw [bit_extractMask, ite_eq_left (show v.1 < ([24, 25, 26, 27, 28, 29, 30, 31] : List ℕ).length from v.2),
        q4Mask, bit_graphMaskOfEdges]
      have hv24 : ([24, 25, 26, 27, 28, 29, 30, 31].getD v.1 0) = 24 + v.1 := by fin_cases v <;> decide
      rw [hv24, ite_eq_left (show 24 + v.1 < q4Edges.length from by change _ < 32; omega)]
      have he1 : natToVert 4 (q4Edges.getD (24 + v.1) (0, 0)).1 =
          fun i : Fin 4 => if h : i.1 < 3 then natToVert 3 v.1 ⟨i.1, h⟩ else false := by
        fin_cases v <;> decide
      have he2 : natToVert 4 (q4Edges.getD (24 + v.1) (0, 0)).2 =
          fun i : Fin 4 => if h : i.1 < 3 then natToVert 3 v.1 ⟨i.1, h⟩ else true := by
        fin_cases v <;> decide
      rw [he1, he2]
    rw [hpil_bit (g.comap K) ⟨_, by omega⟩, hpil_bit K ⟨k, hk8⟩]
    change (if K.Adj (g.apply _) (g.apply _) then 1 else 0) = _
    rw [hto4_vert, hto4_vert]
    dsimp only
    have hm : (q3AutVertPerms.getD idx.1 []).getD k 0 = vertToNat (σ.apply (natToVert 3 k)) :=
      (aut3OfIdx_vert_match idx ⟨k, hk8⟩).symm
    simp only [hm, natToVert_vertToNat, σ.apply_inv_apply]

/-! ## Every `AutQ 4` Permutes the 8 Facets up to `AutQ 3` -/

private lemma mod2_two_mul_add_ite (n : ℕ) (x : Bool) :
    decide ((2 * n + if x then 1 else 0) % 2 = 1) = x := by
  cases x
  · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]; omega
  · simp only [↓reduceIte, decide_eq_true_eq]; omega

/-- For any `g : AutQ 4` and any facet `f : Fin 8`, there exist `f' : Fin 8` and `σ : AutQ 3`
such that `(facetSubcube f).pullback (g.comap K) = σ.comap ((facetSubcube f').pullback K)`. -/
lemma autQ4_facet_pullback (g : AutQ 4) (f : Fin 8) :
    ∃ (f' : Fin 8) (σ : AutQ 3),
      ∀ x : QVert 3, g.apply ((facetSubcube f).vertex x) = (facetSubcube f').vertex (σ.apply x) := by
  set df : Fin 4 := ⟨f.1 / 2, by omega⟩
  set b : Bool := decide (f.1 % 2 = 1)
  set df' : Fin 4 := g.perm.symm df
  set b' : Bool := xor b (g.flip df')
  let f' : Fin 8 := ⟨2 * df'.1 + (if b' then 1 else 0), by
    cases b' <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega⟩
  -- For each i : Fin 3, `g.perm.symm ((facetSubcube f).dirs i) ≠ df'`, so it equals `(facetSubcube f').dirs (π i)`!
  have hdir_ne : ∀ i : Fin 3, g.perm.symm ((facetSubcube f).dirs i) ≠ df' := fun i h => by
    have h1 := congrArg Fin.val (g.perm.symm.injective h)
    change (rem3Of4 ⟨f.1 / 2, by omega⟩ i).1 = f.1 / 2 at h1
    rw [rem3Of4_val] at h1; dsimp only at h1; split_ifs at h1 <;> omega
  have hmem_range : ∀ j : Fin 4, j ≠ df' → ∃ i : Fin 3, (facetSubcube f').dirs i = j := by
    intro j hj
    have hdiv : f'.1 / 2 = df'.1 := by
      dsimp only [f']; cases b' <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
    by_cases hlt : j.1 < df'.1
    · refine ⟨⟨j.1, by omega⟩, Fin.ext ?_⟩
      change (rem3Of4 ⟨f'.1 / 2, by omega⟩ ⟨j.1, by omega⟩).1 = j.1
      rw [rem3Of4_val]; dsimp only; split_ifs <;> omega
    · refine ⟨⟨j.1 - 1, by omega⟩, Fin.ext ?_⟩
      change (rem3Of4 ⟨f'.1 / 2, by omega⟩ ⟨j.1 - 1, by omega⟩).1 = j.1
      rw [rem3Of4_val]; dsimp only
      have : j.1 ≠ df'.1 := fun h => hj (Fin.ext h)
      split_ifs <;> omega
  let toDir : Fin 3 → Fin 3 := fun i =>
    Classical.choose (hmem_range (g.perm.symm ((facetSubcube f).dirs i)) (hdir_ne i))
  have htoDir_spec : ∀ i : Fin 3, (facetSubcube f').dirs (toDir i) = g.perm.symm ((facetSubcube f).dirs i) :=
    fun i => Classical.choose_spec (hmem_range _ (hdir_ne i))
  have htoDir_inj : Function.Injective toDir := by
    intro a b hab
    have h1 := congrArg (facetSubcube f').dirs hab
    rw [htoDir_spec, htoDir_spec] at h1
    exact (facetSubcube f).dirs.injective (g.perm.symm.injective h1)
  let eDir : Equiv.Perm (Fin 3) := Equiv.ofBijective toDir (Finite.injective_iff_bijective.mp htoDir_inj)
  let π : Equiv.Perm (Fin 3) := eDir.symm
  let σ : AutQ 3 := ⟨π, fun k => g.flip ((facetSubcube f').dirs k)⟩
  refine ⟨f', σ, fun x => ?_⟩
  ext j
  by_cases hj : j = df'
  · subst hj
    have hdiv : f'.1 / 2 = df'.1 := by
      dsimp only [f']; cases b' <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
    have hmod : decide (f'.1 % 2 = 1) = b' := mod2_two_mul_add_ite df'.1 b'
    rw [(facetSubcube f').vertex_other _ (by
      intro i hi; have hv := congrArg Fin.val hi
      change (rem3Of4 ⟨f'.1 / 2, by omega⟩ i).1 = df'.1 at hv
      rw [rem3Of4_val] at hv; dsimp only at hv; split_ifs at hv <;> omega)]
    simp only [AutQ.apply, df', Equiv.apply_symm_apply]
    rw [(facetSubcube f).vertex_other x (by
      intro i hi; have hv := congrArg Fin.val hi
      change (rem3Of4 ⟨f.1 / 2, by omega⟩ i).1 = f.1 / 2 at hv
      rw [rem3Of4_val] at hv; dsimp only at hv; split_ifs at hv <;> omega)]
    simp only [facetSubcube, hdiv]
    have hL : decide (df.1 = f.1 / 2 ∧ f.1 % 2 = 1) = b := by
      change decide (f.1 / 2 = f.1 / 2 ∧ f.1 % 2 = 1) = decide (f.1 % 2 = 1); simp
    have hR : decide ((g.perm.symm df).1 = df'.1 ∧ f'.1 % 2 = 1) = b' := by
      change decide (df'.1 = df'.1 ∧ f'.1 % 2 = 1) = b'; simpa using hmod
    rw [hL, hR]
  · obtain ⟨k, rfl⟩ := hmem_range j hj
    rw [(facetSubcube f').vertex_dirs]
    have hto : (facetSubcube f').dirs k = g.perm.symm ((facetSubcube f).dirs (π k)) := by
      have h1 := htoDir_spec (π k)
      have h2 : toDir (π k) = k := by
        change eDir (eDir.symm k) = k
        exact eDir.apply_symm_apply k
      rwa [h2] at h1
    simp only [AutQ.apply, σ]
    have hg : g.perm ((facetSubcube f').dirs k) = (facetSubcube f).dirs (π k) := by
      rw [hto, Equiv.apply_symm_apply]
    rw [hg, (facetSubcube f).vertex_dirs]

/-- Moving facet `fStar` to facet `6` (`lo`) via an explicit `AutQ 4` element. -/
def moveFacetToLo (fStar : Fin 8) : AutQ 4 where
  perm := Equiv.swap ⟨fStar.1 / 2, by omega⟩ 3
  flip := fun i => decide (i = ⟨fStar.1 / 2, by omega⟩ ∧ fStar.1 % 2 = 1)

lemma moveFacetToLo_maps_lo (fStar : Fin 8) :
    ∃ σ : AutQ 3, ∀ x : QVert 3,
      (moveFacetToLo fStar).apply ((facetSubcube 6).vertex x) = (facetSubcube fStar).vertex (σ.apply x) := by
  obtain ⟨f', σ, hspec⟩ := autQ4_facet_pullback (moveFacetToLo fStar) 6
  have hf'_eq : f' = fStar := by
    have hdf' : (moveFacetToLo fStar).perm.symm 3 = ⟨fStar.1 / 2, by omega⟩ := by
      simp [moveFacetToLo]
    have hval : ∀ x : QVert 3,
        (moveFacetToLo fStar).apply ((facetSubcube 6).vertex x) ⟨fStar.1 / 2, by omega⟩ =
          decide (fStar.1 % 2 = 1) := by
      intro x
      dsimp only [moveFacetToLo, AutQ.apply]
      rw [Equiv.swap_apply_left]
      rw [(facetSubcube 6).vertex_other x (by
        intro i hi; have hv := congrArg Fin.val hi
        change (rem3Of4 ⟨(6 : Fin 8).1 / 2, by omega⟩ i).1 = 3 at hv
        rw [rem3Of4_val] at hv; dsimp only at hv; split_ifs at hv <;> omega)]
      simp [facetSubcube]
    -- Compare coordinate `fStar.1 / 2` on `x = false` and `x = true` to show `f'.1 / 2 = fStar.1 / 2` and `f'.1 % 2 = fStar.1 % 2`!
    have hconst : ∀ y : QVert 3,
        (facetSubcube f').vertex y ⟨fStar.1 / 2, by omega⟩ = decide (fStar.1 % 2 = 1) := by
      intro y
      have h1 := congrFun (hspec (σ.inv.apply y)) ⟨fStar.1 / 2, by omega⟩
      rw [σ.apply_apply_inv, hval] at h1
      exact h1.symm
    have hdiv : f'.1 / 2 = fStar.1 / 2 := by
      by_contra hne
      have hmem : ∃ i : Fin 3, (facetSubcube f').dirs i = ⟨fStar.1 / 2, by omega⟩ := by
        by_cases hlt : fStar.1 / 2 < f'.1 / 2
        · refine ⟨⟨fStar.1 / 2, by omega⟩, Fin.ext ?_⟩
          change (rem3Of4 ⟨f'.1 / 2, by omega⟩ ⟨fStar.1 / 2, by omega⟩).1 = fStar.1 / 2
          rw [rem3Of4_val]; dsimp only; rw [ite_eq_left hlt]
        · refine ⟨⟨fStar.1 / 2 - 1, by omega⟩, Fin.ext ?_⟩
          change (rem3Of4 ⟨f'.1 / 2, by omega⟩ ⟨fStar.1 / 2 - 1, by omega⟩).1 = fStar.1 / 2
          rw [rem3Of4_val]; dsimp only; rw [ite_eq_right (by omega)]; omega
      rcases hmem with ⟨i, hi⟩
      have hF := hconst (fun _ => false)
      have hT := hconst (fun _ => true)
      rw [← hi, (facetSubcube f').vertex_dirs] at hF hT
      have := hF.trans hT.symm
      cases this
    have hmod : f'.1 % 2 = fStar.1 % 2 := by
      have hF := hconst (fun _ => false)
      rw [(facetSubcube f').vertex_other _ (by
        intro i hi; have hv := congrArg Fin.val hi
        change (rem3Of4 ⟨f'.1 / 2, by omega⟩ i).1 = fStar.1 / 2 at hv
        rw [rem3Of4_val] at hv; dsimp only at hv; split_ifs at hv <;> omega)] at hF
      simp only [facetSubcube, hdiv] at hF
      by_cases h1 : f'.1 % 2 = 1 <;> by_cases h2 : fStar.1 % 2 = 1 <;> simp_all
    exact Fin.ext (by omega)
  subst hf'_eq
  exact ⟨σ, hspec⟩

/-! ## Exact side-facet mask decomposition -/

private lemma sideContrib_nil (m : ℕ) : sideContrib m [] = 0 := rfl
private lemma sideContrib_cons (m src dst : ℕ) (rest : List (ℕ × ℕ)) :
    sideContrib m ((src, dst) :: rest) = bit m src * 2 ^ dst + sideContrib m rest := rfl
private lemma extractMaskGo_nil (m p : ℕ) : extractMaskGo m p [] = 0 := rfl
private lemma extractMaskGo_cons (m p e : ℕ) (rest : List ℕ) :
    extractMaskGo m p (e :: rest) = bit m e * p + extractMaskGo m (p * 2) rest := rfl

/-- For any 32-bit `Q₄` mask `m4` and side facet `s : Fin 6`, summing the `lo`, `pillar`, and `hi`
side contributions reconstructs `facetMask m4 ⟨s.1, ...⟩` exactly. -/
lemma side_decomp_eq (m4 : ℕ) (s : Fin 6) :
    (sideContrib (facetMask m4 6) (loToSide.getD s.1 []) +
      sideContrib (pillarMask m4) (pilToSide.getD s.1 [])) +
      sideContrib (facetMask m4 7) (hiToSide.getD s.1 []) = facetMask m4 ⟨s.1, by omega⟩ := by
  have hfac6 : facetMask m4 6 = extractMask m4 [0, 1, 2, 3, 8, 9, 10, 11, 16, 17, 18, 19] := rfl
  have hfac7 : facetMask m4 7 = extractMask m4 [4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23] := rfl
  rcases s with ⟨s, hs⟩
  interval_cases s <;>
  · rw [hfac6, hfac7]
    simp only [facetMask, pillarMask, loToSide, hiToSide, pilToSide, q4FacetEdges,
      List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      sideContrib_cons, sideContrib_nil]
    simp only [bit_extractMask, List.length_cons, List.length_nil,
      List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      Nat.reduceAdd, Nat.reduceLT, ↓reduceIte]
    simp only [extractMask, extractMaskGo_cons, extractMaskGo_nil]
    ring

end TruthMines.Core.Combinatorics.Hypercube
