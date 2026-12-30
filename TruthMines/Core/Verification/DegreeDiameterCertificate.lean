module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.GCD.Basic
public import TruthMines.Core.Verification.PureKernelStreamSoundness
public import TruthMines.Core.Verification.PureKernelGraphCert

/-!
# Certified Pure-Kernel Arbitrary-Diameter Simple-Graph Verifier for the Degree-Diameter Problem

Formalizes the general degree-diameter problem over `Mathlib`'s `SimpleGraph V` (`G.Connected`,
`G.degree v ≤ Δ`, `G.edist u v ≤ D`, `G.dist u v ≤ D` for arbitrary degree `Δ` and diameter
`D ≥ 1`), together with complete soundness theorems bridging the pure-kernel radix-tree and
pairwise-coprime product-divisibility slice evaluators (`TruthMines.Core.PureKernelGraphCert`) to
`DegreeDiameterLowerBound Δ D n`:

* **Arbitrary-slice composition** (`verifyAdjSliceFast_combine`,
  `verifyDiamMulSliceWithWeightsFast_combine`): allows large graphs (`D = 3, 4, …`) to be verified
  across `1, 2, 4, 8, …` parallel pure-kernel slices and recombined without re-evaluation.
* **General-diameter and custom-weight soundness** (`degreeDiameterLowerBound_of_oneSlice`,
  `degreeDiameterLowerBound_of_twoSlices_withWeights`,
  `degreeDiameterLowerBound_of_twoSlices_anyDiam`, and `degreeDiameterLowerBound_of_twoSlices`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Verification.DegreeDiameter

open TruthMines.Core.Verification.PureKernelStream
open TruthMines.Core.Verification.PureKernelGraph

/-! ### Canonical Degree-Diameter Definitions -/

/-- A finite simple graph `G` is a `(Δ, D)`-graph if it is connected, has maximum degree at most
`Δ`, and every pair of vertices has graph extended distance `G.edist u v ≤ D` (and `ℕ`-valued
distance `G.dist u v ≤ D`). -/
def IsDegreeDiameterGraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (Δ D : ℕ) : Prop :=
  G.Connected ∧
    (∀ v : V, G.degree v ≤ Δ) ∧
    ∀ u v : V, G.edist u v ≤ (D : ℕ∞) ∧ G.dist u v ≤ D

/-- Lower bound `N(Δ, D) ≥ n`: there exists a simple graph on `n` vertices that is connected, has
maximum degree at most `Δ`, and has diameter at most `D`. -/
def DegreeDiameterLowerBound (Δ D n : ℕ) : Prop :=
  ∃ (G : SimpleGraph (Fin n)) (hdec : DecidableRel G.Adj),
    @IsDegreeDiameterGraph (Fin n) inferInstance G hdec Δ D

/-- Upper bound `N(Δ, D) ≤ M`: every connected simple graph on `Fin n` of maximum degree at most
`Δ` and diameter at most `D` has order `n ≤ M`. -/
def DegreeDiameterUpperBound (Δ D M : ℕ) : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (hdec : DecidableRel G.Adj),
    @IsDegreeDiameterGraph (Fin n) inferInstance G hdec Δ D → n ≤ M

/-! ### List-Slice Helpers and Adjacency Slice Soundness -/

private theorem bool_rec_false_eq_and (b c : Bool) :
    @Bool.rec (fun _ => Bool) false c b = (b && c) := by
  cases b <;> rfl

private theorem take_add_eq_append_drop {α : Type*} :
    ∀ (c1 c2 : ℕ) (ys : List α),
      ys.take (c1 + c2) = ys.take c1 ++ (ys.drop c1).take c2
  | 0, _, _ => by simp
  | _ + 1, _, [] => by simp
  | c1 + 1, c2, y :: ys => by
    have hadd : c1 + 1 + c2 = (c1 + c2) + 1 := by omega
    rw [hadd]
    simp only [List.take, List.drop, List.cons_append]
    exact congrArg (y :: ·) (take_add_eq_append_drop c1 c2 ys)

private theorem drop_drop_eq {α : Type*} :
    ∀ (start c1 : ℕ) (xs : List α),
      (xs.drop start).drop c1 = xs.drop (start + c1)
  | 0, _, _ => by simp
  | _ + 1, _, [] => by simp
  | start + 1, c1, _ :: xs => by
    have hadd : start + 1 + c1 = (start + c1) + 1 := by omega
    rw [hadd]
    exact drop_drop_eq start c1 xs

private theorem drop_take_combine {α : Type*} (xs : List α) (start c1 c2 : ℕ) :
    (xs.drop start).take (c1 + c2) =
      (xs.drop start).take c1 ++ (xs.drop (start + c1)).take c2 := by
  rw [take_add_eq_append_drop c1 c2 (xs.drop start), drop_drop_eq start c1 xs]

private theorem list_getElem?_of_lt {α : Type*} (xs : List α) {i : ℕ} (hi : i < xs.length) :
    ∃ x, xs[i]? = some x :=
  ⟨xs[i], List.getElem?_eq_getElem hi⟩

theorem rawAdjFast_eq (tAdj : PTree (List ℕ)) (u v : ℕ) :
    rawAdjFast tAdj u v = rawAdj tAdj u v := by
  simp only [rawAdjFast, rawAdj, ptreeLookupFast_eq]

theorem checkNeighborsFast_spec {n : ℕ} {tAdj : PTree (List ℕ)} {u : ℕ} :
    ∀ {ns : List ℕ},
      checkNeighborsFast n tAdj u ns = true →
      ∀ v ∈ ns, v < n ∧ v ≠ u ∧ rawAdj tAdj v u = true
  | [], _, v, hv => by cases hv
  | x :: xs, h, v, hv => by
    simp only [checkNeighborsFast] at h
    cases h1 : natLt x n
    · rw [h1] at h; cases h
    · rw [h1] at h; dsimp only at h
      cases h2 : Nat.beq x u
      · rw [h2] at h; dsimp only at h
        cases h3 : rawAdjFast tAdj x u
        · rw [h3] at h; cases h
        · rw [h3] at h; dsimp only at h
          rcases List.mem_cons.mp hv with rfl | hmem
          · refine ⟨natLt_iff.mp h1, ?_, ?_⟩
            · intro heq; rw [Nat.beq_eq.mpr heq] at h2; cases h2
            · rwa [← rawAdjFast_eq]
          · exact checkNeighborsFast_spec h v hmem
      · rw [h2] at h; cases h

theorem checkAllAdjFast_spec {n Δ : ℕ} {tAdj : PTree (List ℕ)} :
    ∀ (ls : List (List ℕ)) (start : ℕ),
      checkAllAdjFast n Δ tAdj ls start = true →
      ∀ idx < ls.length,
        (ls[idx]?.getD []).length ≤ Δ ∧
        ∀ v ∈ (ls[idx]?.getD []), v < n ∧ v ≠ start + idx ∧ rawAdj tAdj v (start + idx) = true
  | [], _, _, idx, hidx => by simp at hidx
  | ns :: rest, start, h, idx, hidx => by
    simp only [checkAllAdjFast, forceNatK_eq, Nat.add_eq, listLen_eq] at h
    rw [bool_rec_false_eq_and, bool_rec_false_eq_and, Bool.and_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨hdeg, hnb, hrest⟩
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.getD_some, Nat.add_zero]
      exact ⟨Nat.ble_eq.mp hdeg, checkNeighborsFast_spec hnb⟩
    | succ k =>
      have hk : k < rest.length := by simp at hidx; omega
      have ih := checkAllAdjFast_spec rest (start + 1) hrest k hk
      have hadd : start + 1 + k = start + (k + 1) := by omega
      rw [hadd] at ih
      simpa [List.getElem?_cons_succ] using ih

theorem checkAllAdjFast_append {n Δ : ℕ} {tAdj : PTree (List ℕ)} :
    ∀ (ls1 ls2 : List (List ℕ)) (start : ℕ),
      checkAllAdjFast n Δ tAdj ls1 start = true →
      checkAllAdjFast n Δ tAdj ls2 (start + ls1.length) = true →
      checkAllAdjFast n Δ tAdj (ls1 ++ ls2) start = true
  | [], ls2, start, _, h2 => by simpa using h2
  | ns :: rest, ls2, start, h1, h2 => by
    simp only [List.cons_append, checkAllAdjFast, forceNatK_eq, Nat.add_eq] at h1 ⊢
    rw [bool_rec_false_eq_and, bool_rec_false_eq_and, Bool.and_eq_true, Bool.and_eq_true] at h1 ⊢
    refine ⟨h1.1, h1.2.1, ?_⟩
    have hadd : start + (ns :: rest).length = (start + 1) + rest.length := by
      simp [List.length_cons]; omega
    rw [hadd] at h2
    exact checkAllAdjFast_append rest ls2 (start + 1) h1.2.2 h2

/-- Combines two adjacent `verifyAdjSliceFast` certificates `[start, start + c1)` and
`[start + c1, start + c1 + c2)` into `[start, start + c1 + c2)`. -/
theorem verifyAdjSliceFast_combine {d Δ : ℕ} {adjList : List (List ℕ)} {start c1 c2 : ℕ}
    (hbound : start + c1 ≤ adjList.length)
    (h1 : verifyAdjSliceFast d Δ adjList start c1 = true)
    (h2 : verifyAdjSliceFast d Δ adjList (start + c1) c2 = true) :
    verifyAdjSliceFast d Δ adjList start (c1 + c2) = true := by
  dsimp only [verifyAdjSliceFast] at h1 h2 ⊢
  simp only [forceNatK_eq, listLen_eq, strictPTreeList_eq, Nat.pow_eq] at h1 h2 ⊢
  rw [bool_rec_false_eq_and, bool_rec_false_eq_and, Bool.and_eq_true, Bool.and_eq_true] at h1 h2 ⊢
  refine ⟨h1.1, h1.2.1, ?_⟩
  rw [drop_take_combine adjList start c1 c2]
  have hlen1 : ((adjList.drop start).take c1).length = c1 := by
    simp [Nat.min_eq_left (by omega : c1 ≤ adjList.length - start)]
  apply checkAllAdjFast_append
  · exact h1.2.2
  · rw [hlen1]; exact h2.2.2

/-! ### Pairwise-Coprime Product Reachability Soundness for Arbitrary Diameter `D ≥ 1` -/

theorem prodList_eq : ∀ (ps : List ℕ) (acc : ℕ), prodList ps acc = acc * ps.prod
  | [], acc => by simp [prodList]
  | p :: ps, acc => by
    simp only [prodList, forceNatK_eq, Nat.mul_eq, prodList_eq ps (acc * p), List.prod_cons,
      Nat.mul_assoc]

theorem checkCoprimeSeq_spec :
    ∀ (ps : List ℕ) (accProd : ℕ),
      checkCoprimeSeq accProd ps = true →
      (∀ q ∈ ps, 2 ≤ q ∧ Nat.Coprime q accProd) ∧ ps.Pairwise Nat.Coprime
  | [], _ => fun _ => ⟨(fun _ h => by cases h), List.Pairwise.nil⟩
  | p :: rest, accProd => fun h => by
    simp only [checkCoprimeSeq, forceNatK_eq, Nat.mul_eq] at h
    rw [bool_rec_false_eq_and, bool_rec_false_eq_and, Bool.and_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨hp2_b, hcop_b, hrest⟩
    have hp2 : 2 ≤ p := Nat.ble_eq.mp hp2_b
    have hcop : Nat.Coprime p accProd := Nat.beq_eq.mp hcop_b
    rcases checkCoprimeSeq_spec rest (accProd * p) hrest with ⟨hq_all, hpw_rest⟩
    refine ⟨?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq_rest
      · exact ⟨hp2, hcop⟩
      · rcases hq_all q hq_rest with ⟨hq2, hq_mul⟩
        exact ⟨hq2, (Nat.coprime_mul_iff_right.mp hq_mul).1⟩
    · refine List.Pairwise.cons (fun q hq => ?_) hpw_rest
      exact (Nat.coprime_mul_iff_right.mp (hq_all q hq).2).2.symm

private theorem coprime_list_prod {p : ℕ} :
    ∀ {ys : List ℕ}, (∀ y ∈ ys, Nat.Coprime p y) → Nat.Coprime p ys.prod
  | [], _ => Nat.coprime_one_right p
  | y :: ys, h => by
    rw [List.prod_cons]
    exact Nat.Coprime.mul_right (h y List.mem_cons_self)
      (coprime_list_prod fun z hz => h z (List.mem_cons_of_mem y hz))

/-- Certified `SimpleGraph (Fin n)` built from `tAdj`. -/
def certSimpleGraph (n : ℕ) (tAdj : PTree (List ℕ))
    (hirr : ∀ u < n, rawAdj tAdj u u = false)
    (hsym : ∀ u < n, ∀ v < n, rawAdj tAdj u v = true → rawAdj tAdj v u = true) :
    SimpleGraph (Fin n) where
  Adj i j := rawAdj tAdj i.1 j.1 = true
  symm := ⟨fun {i j} hij => hsym i.1 i.2 j.1 j.2 hij⟩
  loopless := ⟨fun i hi => by rw [hirr i.1 i.2] at hi; cases hi⟩

instance certSimpleGraphDecidable (n : ℕ) (tAdj : PTree (List ℕ))
    (hirr : ∀ u < n, rawAdj tAdj u u = false)
    (hsym : ∀ u < n, ∀ v < n, rawAdj tAdj u v = true → rawAdj tAdj v u = true) :
    DecidableRel (certSimpleGraph n tAdj hirr hsym).Adj :=
  fun i j => inferInstanceAs (Decidable (rawAdj tAdj i.1 j.1 = true))

/-- Invariant asserting that `M` divides a product of vertex weights `ps[w]` of vertices `w` at
extended distance `≤ k` from `u`. -/
def ProdValidAt {n : ℕ} (G : SimpleGraph (Fin n)) (ps : List ℕ) (k : ℕ) (u : Fin n) (M : ℕ) :
    Prop :=
  ∃ L : List (Fin n),
    (∀ w ∈ L, G.edist u w ≤ (k : ℕ∞)) ∧
    M ∣ (L.map (fun w => ps[w.1]?.getD 1)).prod

theorem ProdValidAt.base {n : ℕ} (G : SimpleGraph (Fin n)) (ps : List ℕ) (u : Fin n) :
    ProdValidAt G ps 0 u (ps[u.1]?.getD 1) := by
  refine ⟨[u], ?_, ?_⟩
  · intro w hw
    rcases List.mem_singleton.mp hw with rfl
    simp
  · simp

theorem ProdValidAt.mono {n : ℕ} {G : SimpleGraph (Fin n)} {ps : List ℕ} {k₁ k₂ : ℕ}
    {u : Fin n} {M : ℕ} (h : ProdValidAt G ps k₁ u M) (hle : k₁ ≤ k₂) :
    ProdValidAt G ps k₂ u M := by
  rcases h with ⟨L, hdist, hdvd⟩
  exact ⟨L, fun w hw => le_trans (hdist w hw) (by exact_mod_cast hle), hdvd⟩

theorem mulLookupsFast_valid {n : ℕ} (G : SimpleGraph (Fin n)) (ps : List ℕ) (tM : PTree ℕ)
    (kStep : ℕ) (u : Fin n)
    (htM : ∀ w : Fin n, ∃ mw, tM.lookup w.1 = some mw ∧ ProdValidAt G ps kStep w mw) :
    ∀ (ns : List ℕ) (acc out : ℕ),
      ProdValidAt G ps (1 + kStep) u acc →
      (∀ w ∈ ns, ∃ hw : w < n, G.Adj u ⟨w, hw⟩) →
      mulLookupsFast tM acc ns = some out →
      ProdValidAt G ps (1 + kStep) u out
  | [], acc, out, hacc, _, hout => by
    simp only [mulLookupsFast, Option.some.injEq] at hout
    subst hout; exact hacc
  | w :: ws, acc, out, hacc, hns, hout => by
    rcases hns w List.mem_cons_self with ⟨hw, hadj⟩
    rcases htM ⟨w, hw⟩ with ⟨mw, hlook, hmw⟩
    simp only [mulLookupsFast, ptreeLookupFast_eq, hlook, forceNatK_eq, Nat.mul_eq] at hout
    apply mulLookupsFast_valid G ps tM kStep u htM ws (acc * mw) out _ _ hout
    · rcases hacc with ⟨L1, hL1_d, hL1_dvd⟩
      rcases hmw with ⟨L2, hL2_d, hL2_dvd⟩
      refine ⟨L1 ++ L2, ?_, ?_⟩
      · intro z hz
        rcases List.mem_append.mp hz with hz1 | hz2
        · exact hL1_d z hz1
        · have h1 : G.edist u ⟨w, hw⟩ ≤ (1 : ℕ∞) :=
            le_of_eq (G.edist_eq_one_iff_adj.mpr hadj)
          have h2 : G.edist ⟨w, hw⟩ z ≤ (kStep : ℕ∞) := hL2_d z hz2
          calc G.edist u z
            _ ≤ G.edist u ⟨w, hw⟩ + G.edist ⟨w, hw⟩ z := G.edist_triangle
            _ ≤ (1 : ℕ∞) + (kStep : ℕ∞) := add_le_add h1 h2
            _ = ((1 + kStep : ℕ) : ℕ∞) := by push_cast; rfl
      · rw [List.map_append, List.prod_append]
        exact Nat.mul_dvd_mul hL1_dvd hL2_dvd
    · intro x hx
      exact hns x (List.mem_cons_of_mem w hx)

theorem buildMulStepFast_spec (tM : PTree ℕ) :
    ∀ (nss : List (List ℕ)) (ms outs : List ℕ),
      buildMulStepFast tM nss ms = some outs →
      outs.length = nss.length ∧
      ∀ idx < nss.length,
        ∃ mPrev mOut, ms[idx]? = some mPrev ∧ outs[idx]? = some mOut ∧
          mulLookupsFast tM mPrev (nss[idx]?.getD []) = some mOut
  | [], [], outs, h => by
    simp only [buildMulStepFast, Option.some.injEq] at h
    subst h; exact ⟨rfl, fun _ hi => by simp at hi⟩
  | [], _ :: _, _, h => by simp [buildMulStepFast] at h
  | _ :: _, [], _, h => by simp [buildMulStepFast] at h
  | ns :: nss, m :: ms, outs, h => by
    simp only [buildMulStepFast] at h
    cases hu : mulLookupsFast tM m ns with
    | none => rw [hu] at h; simp at h
    | some mNext =>
      rw [hu] at h
      cases hb : buildMulStepFast tM nss ms with
      | none => rw [hb] at h; simp at h
      | some rest =>
        rw [hb] at h
        simp only [Option.some.injEq] at h
        subst h
        rcases buildMulStepFast_spec tM nss ms rest hb with ⟨hlen, hget⟩
        refine ⟨by simp [hlen], fun idx hidx => ?_⟩
        cases idx with
        | zero => exact ⟨m, mNext, rfl, rfl, hu⟩
        | succ k =>
          have hk : k < nss.length := by simp at hidx; omega
          simpa [List.getElem?_cons_succ] using hget k hk

theorem unitFuel_length : ∀ k : ℕ, (unitFuel k).length = k
  | 0 => rfl
  | k + 1 => by simp [unitFuel, unitFuel_length k]

theorem iterateMulStepsFast_valid {n d : ℕ} (G : SimpleGraph (Fin n)) (ps : List ℕ)
    (adjList : List (List ℕ))
    (hadj_len : adjList.length = n)
    (hcap : n ≤ 2 ^ d)
    (hns_adj : ∀ (u : Fin n), ∀ w ∈ (adjList[u.1]?.getD []), ∃ hw : w < n, G.Adj u ⟨w, hw⟩) :
    ∀ (steps : List Unit) (kCur : ℕ) (cur outs : List ℕ),
      cur.length = n →
      (∀ u : Fin n, ∃ m, cur[u.1]? = some m ∧ ProdValidAt G ps kCur u m) →
      iterateMulStepsFast d adjList steps cur = some outs →
      outs.length = n ∧
        ∀ u : Fin n, ∃ m, outs[u.1]? = some m ∧ ProdValidAt G ps (kCur + steps.length) u m
  | [], kCur, cur, outs, hcur_len, hcur_val, hout => by
    simp only [iterateMulStepsFast, Option.some.injEq] at hout
    subst hout
    simpa using ⟨hcur_len, hcur_val⟩
  | _ :: more, kCur, cur, outs, hcur_len, hcur_val, hout => by
    simp only [iterateMulStepsFast, strictPTreeNat_eq] at hout
    let tCur := PTree.ofList d cur
    cases hb : buildMulStepFast tCur adjList cur with
    | none => rw [hb] at hout; simp at hout
    | some next =>
      rw [hb] at hout
      dsimp only at hout
      rcases buildMulStepFast_spec tCur adjList cur next hb with ⟨hnext_len_raw, hnext_get⟩
      have hnext_len : next.length = n := by rw [hnext_len_raw, hadj_len]
      have htCur_val : ∀ w : Fin n, ∃ mw, tCur.lookup w.1 = some mw ∧ ProdValidAt G ps kCur w mw := by
        intro w
        rcases hcur_val w with ⟨mw, hmw_eq, hmw_val⟩
        refine ⟨mw, ?_, hmw_val⟩
        rw [PTree.lookup_ofList d cur w.1 (by rw [hcur_len]; exact hcap)
          (by rw [hcur_len]; exact w.2)]
        exact hmw_eq
      have hnext_val : ∀ u : Fin n, ∃ m, next[u.1]? = some m ∧ ProdValidAt G ps (kCur + 1) u m := by
        intro u
        rcases hnext_get u.1 (by rw [hadj_len]; exact u.2) with ⟨mPrev, mNext, hmPrev_eq, hmNext_eq, hmul⟩
        rcases hcur_val u with ⟨mPrev', hmPrev'_eq, hmPrev_val⟩
        have hsame : mPrev = mPrev' := Option.some.inj (hmPrev_eq.symm.trans hmPrev'_eq)
        subst hsame
        refine ⟨mNext, hmNext_eq, ?_⟩
        have h1 : ProdValidAt G ps (1 + kCur) u mNext :=
          mulLookupsFast_valid G ps tCur kCur u htCur_val (adjList[u.1]?.getD []) mPrev mNext
            (hmPrev_val.mono (by omega)) (hns_adj u) hmul
        simpa [Nat.add_comm] using h1
      rcases iterateMulStepsFast_valid G ps adjList hadj_len hcap hns_adj more (kCur + 1) next outs
        hnext_len hnext_val hout with ⟨houts_len, houts_val⟩
      refine ⟨houts_len, fun u => ?_⟩
      have hadd : kCur + 1 + more.length = kCur + (() :: more).length := by
        simp [List.length_cons]; omega
      simpa [hadd] using houts_val u

theorem checkFinalMulFast_append (tPrev : PTree ℕ) (fullP : ℕ) :
    ∀ (nss1 nss2 : List (List ℕ)) (accs1 accs2 : List ℕ),
      nss1.length = accs1.length →
      checkFinalMulFast tPrev fullP nss1 accs1 = true →
      checkFinalMulFast tPrev fullP nss2 accs2 = true →
      checkFinalMulFast tPrev fullP (nss1 ++ nss2) (accs1 ++ accs2) = true
  | [], _, [], _, _, _, h2 => by simpa using h2
  | [], _, _ :: _, _, hlen, _, _ => by simp at hlen
  | _ :: _, _, [], _, hlen, _, _ => by simp at hlen
  | ns :: nss1, nss2, acc :: accs1, accs2, hlen, h1, h2 => by
    simp only [List.cons_append, checkFinalMulFast] at h1 ⊢
    cases hu : mulLookupsFast tPrev acc ns with
    | none => rw [hu] at h1; simp at h1
    | some mFinal =>
      rw [hu] at h1
      dsimp only at h1 ⊢
      rw [bool_rec_false_eq_and, Bool.and_eq_true] at h1 ⊢
      have hlen' : nss1.length = accs1.length := by simp at hlen; omega
      exact ⟨h1.1, checkFinalMulFast_append tPrev fullP nss1 nss2 accs1 accs2 hlen' h1.2 h2⟩

theorem checkFinalMulFast_spec (tPrev : PTree ℕ) (fullP : ℕ) :
    ∀ (nss : List (List ℕ)) (accs : List ℕ),
      nss.length = accs.length →
      checkFinalMulFast tPrev fullP nss accs = true →
      ∀ idx < nss.length,
        ∃ acc mFinal, accs[idx]? = some acc ∧
          mulLookupsFast tPrev acc (nss[idx]?.getD []) = some mFinal ∧
          fullP ∣ mFinal
  | [], [], _, _, idx, hidx => by simp at hidx
  | [], _ :: _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _, _ => by simp at hlen
  | ns :: nss, acc :: accs, hlen, h, idx, hidx => by
    simp only [checkFinalMulFast] at h
    cases hu : mulLookupsFast tPrev acc ns with
    | none => rw [hu] at h; simp at h
    | some mFinal =>
      rw [hu] at h
      dsimp only at h
      rw [bool_rec_false_eq_and, Bool.and_eq_true] at h
      cases idx with
      | zero =>
        refine ⟨acc, mFinal, rfl, hu, ?_⟩
        exact Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h.1)
      | succ k =>
        have hk : k < nss.length := by simp at hidx; omega
        have hlen' : nss.length = accs.length := by simp at hlen; omega
        simpa [List.getElem?_cons_succ] using
          checkFinalMulFast_spec tPrev fullP nss accs hlen' h.2 k hk

/-- Combines two adjacent `verifyDiamMulSliceWithWeightsFast` certificates `[start, start + c1)`
and `[start + c1, start + c1 + c2)` into `[start, start + c1 + c2)`. -/
theorem verifyDiamMulSliceWithWeightsFast_combine {d D : ℕ} {weights : List ℕ}
    {adjList : List (List ℕ)} {start c1 c2 : ℕ}
    (hw_len : adjList.length ≤ weights.length)
    (h1 : verifyDiamMulSliceWithWeightsFast d D weights adjList start c1 = true)
    (h2 : verifyDiamMulSliceWithWeightsFast d D weights adjList (start + c1) c2 = true) :
    verifyDiamMulSliceWithWeightsFast d D weights adjList start (c1 + c2) = true := by
  dsimp only [verifyDiamMulSliceWithWeightsFast] at h1 h2 ⊢
  simp only [forceNatK_eq, listLen_eq, strictListNat_eq, strictPTreeNat_eq] at h1 h2 ⊢
  rw [bool_rec_false_eq_and, Bool.and_eq_true] at h1 h2 ⊢
  refine ⟨h1.1, ?_⟩
  cases hit : iterateMulStepsFast d adjList (unitFuel (D.sub 1)) (weights.take adjList.length) with
  | none => rw [hit] at h1; simp at h1
  | some bPrev =>
    rw [hit] at h1 h2
    dsimp only at h1 h2 ⊢
    rw [drop_take_combine adjList start c1 c2,
        drop_take_combine (weights.take adjList.length) start c1 c2]
    have hps_len : (weights.take adjList.length).length = adjList.length :=
      List.length_take_of_le hw_len
    have hlen_eq :
        ((adjList.drop start).take c1).length =
          (((weights.take adjList.length).drop start).take c1).length := by
      simp [hps_len]
    exact checkFinalMulFast_append (PTree.ofList d bPrev)
      (prodList (weights.take adjList.length) 1)
      ((adjList.drop start).take c1) ((adjList.drop (start + c1)).take c2)
      (((weights.take adjList.length).drop start).take c1)
      (((weights.take adjList.length).drop (start + c1)).take c2)
      hlen_eq h1.2 h2.2

theorem edist_le_of_fullProd_dvd {n : ℕ} (G : SimpleGraph (Fin n)) (ps : List ℕ) (D : ℕ)
    (hps_len : ps.length = n)
    (hps_ge2 : ∀ q ∈ ps, 2 ≤ q)
    (hps_pw  : ps.Pairwise Nat.Coprime)
    (u v : Fin n) {MD : ℕ}
    (hvalid : ProdValidAt G ps D u MD)
    (hdvd : ps.prod ∣ MD) :
    G.edist u v ≤ (D : ℕ∞) := by
  rcases hvalid with ⟨L, hL_dist, hL_dvd⟩
  by_cases hv : v ∈ L
  · exact hL_dist v hv
  · exfalso
    have hv_lt : v.1 < ps.length := by rw [hps_len]; exact v.2
    let pv := ps[v.1]'hv_lt
    have hpv_mem : pv ∈ ps := List.getElem_mem hv_lt
    have hpv_ge2 : 2 ≤ pv := hps_ge2 pv hpv_mem
    have hpv_dvd_prod : pv ∣ (L.map (fun w : Fin n => ps[w.1]?.getD 1)).prod :=
      dvd_trans (List.dvd_prod hpv_mem) (dvd_trans hdvd hL_dvd)
    have hcop_all : ∀ y ∈ L.map (fun w : Fin n => ps[w.1]?.getD 1), Nat.Coprime pv y := by
      intro y hy
      rcases List.mem_map.mp hy with ⟨w, hw_mem, rfl⟩
      have hw_lt : w.1 < ps.length := by rw [hps_len]; exact w.2
      have hne : v.1 ≠ w.1 := fun heq => hv (Fin.ext heq ▸ hw_mem)
      have hget_w : ps[w.1]?.getD 1 = ps[w.1]'hw_lt := by
        rw [List.getElem?_eq_getElem hw_lt]; rfl
      rw [hget_w]
      have hpw_get := List.pairwise_iff_getElem.mp hps_pw
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact hpw_get v.1 w.1 hv_lt hw_lt hlt
      · exact (hpw_get w.1 v.1 hw_lt hv_lt hgt).symm
    have hcop_prod : Nat.Coprime pv (L.map (fun w : Fin n => ps[w.1]?.getD 1)).prod :=
      coprime_list_prod hcop_all
    have hdvd_one : pv ∣ 1 := by
      rw [← hcop_prod.gcd_eq_one]
      exact Nat.dvd_gcd (dvd_refl pv) hpv_dvd_prod
    have hle1 : pv ≤ 1 := Nat.le_of_dvd Nat.one_pos hdvd_one
    omega

/-! ### Main General-Diameter Pure-Kernel Soundness Theorems -/

/-- **Single-Full-Slice Arbitrary-Diameter Pure-Kernel Soundness Theorem**:
establishes `DegreeDiameterLowerBound Δ D n` for any degree `Δ`, diameter `D ≥ 1`, order `n`, and
pairwise-coprime vertex-weight list `weights`. Any multi-slice verification reduces to this theorem
via `verifyAdjSliceFast_combine` and `verifyDiamMulSliceWithWeightsFast_combine`. -/
private theorem degreeDiameterLowerBound_of_oneSlice (d Δ D n : ℕ) (weights : List ℕ)
    (adjList : List (List ℕ))
    (hlen : listLen adjList 0 = n)
    (hadj : verifyAdjSliceFast d Δ adjList 0 n = true)
    (hwts : verifyWeightsListFast n weights = true)
    (hdiam : verifyDiamMulSliceWithWeightsFast d D weights adjList 0 n = true) :
    DegreeDiameterLowerBound Δ D n := by
  have hn_eq : adjList.length = n := by rw [← listLen_eq, hlen]
  dsimp only [verifyAdjSliceFast] at hadj
  simp only [forceNatK_eq, listLen_eq, hn_eq, strictPTreeList_eq, Nat.pow_eq, List.drop_zero] at hadj
  rw [bool_rec_false_eq_and, bool_rec_false_eq_and, Bool.and_eq_true, Bool.and_eq_true] at hadj
  have hn_pos : 0 < n := natLt_iff.mp hadj.1
  have hcap : n ≤ 2 ^ d := Nat.ble_eq.mp hadj.2.1
  have htake_adj : adjList.take n = adjList := List.take_of_length_le (le_of_eq hn_eq)
  rw [htake_adj] at hadj
  let tAdj := PTree.ofList d adjList
  have hadj_spec := checkAllAdjFast_spec adjList 0 hadj.2.2
  simp only [zero_add, hn_eq] at hadj_spec
  have htAdj_look : ∀ u < n, tAdj.lookup u = adjList[u]? :=
    fun u hu => PTree.lookup_ofList d adjList u (by simpa [hn_eq] using hcap)
      (by simpa [hn_eq] using hu)
  have hirr : ∀ u < n, rawAdj tAdj u u = false := by
    intro u hu
    rw [Bool.eq_false_iff]; intro hc
    simp only [rawAdj, htAdj_look u hu] at hc
    obtain ⟨ns, hget⟩ := list_getElem?_of_lt adjList (by simpa [hn_eq] using hu)
    rw [hget] at hc
    have hmem := mem_of_memSorted hc
    exact ((hadj_spec u hu).2 u (by simpa [hget] using hmem)).2.1 rfl
  have hsym : ∀ u < n, ∀ v < n, rawAdj tAdj u v = true → rawAdj tAdj v u = true := by
    intro u hu v _ huv
    simp only [rawAdj, htAdj_look u hu] at huv
    obtain ⟨ns, hget⟩ := list_getElem?_of_lt adjList (by simpa [hn_eq] using hu)
    rw [hget] at huv
    exact ((hadj_spec u hu).2 v (by simpa [hget] using mem_of_memSorted huv)).2.2
  let G := certSimpleGraph n tAdj hirr hsym
  let _ : DecidableRel G.Adj := certSimpleGraphDecidable n tAdj hirr hsym
  have hns_adj : ∀ (u : Fin n), ∀ w ∈ (adjList[u.1]?.getD []), ∃ hw : w < n, G.Adj u ⟨w, hw⟩ := by
    intro u w hw_mem
    have hsp := (hadj_spec u.1 u.2).2 w hw_mem
    exact ⟨hsp.1, hsym w hsp.1 u.1 u.2 hsp.2.2⟩
  let ps := weights.take n
  dsimp only [verifyWeightsListFast] at hwts
  simp only [strictListNat_eq, listLen_eq] at hwts
  rw [bool_rec_false_eq_and, Bool.and_eq_true] at hwts
  have hps_len : ps.length = n := Nat.beq_eq.mp hwts.1
  rcases checkCoprimeSeq_spec ps 1 hwts.2 with ⟨hps_info, hps_pw⟩
  have hps_ge2 : ∀ q ∈ ps, 2 ≤ q := fun q hq => (hps_info q hq).1
  dsimp only [verifyDiamMulSliceWithWeightsFast] at hdiam
  simp only [forceNatK_eq, listLen_eq, hn_eq, strictListNat_eq, strictPTreeNat_eq, prodList_eq,
    one_mul, Nat.sub_eq, List.drop_zero] at hdiam
  rw [bool_rec_false_eq_and, Bool.and_eq_true] at hdiam
  have hD_ge1 : 1 ≤ D := Nat.ble_eq.mp hdiam.1
  have htake_ps : ps.take n = ps := List.take_of_length_le (le_of_eq hps_len)
  rw [htake_adj, htake_ps] at hdiam
  cases hit : iterateMulStepsFast d adjList (unitFuel (D - 1)) ps with
  | none => rw [hit] at hdiam; simp at hdiam
  | some bPrev =>
    rw [hit] at hdiam
    dsimp only at hdiam
    have hps_base : ∀ u : Fin n, ∃ m, ps[u.1]? = some m ∧ ProdValidAt G ps 0 u m := by
      intro u
      have hu_ps : u.1 < ps.length := by rw [hps_len]; exact u.2
      refine ⟨ps[u.1]'hu_ps, List.getElem?_eq_getElem hu_ps, ?_⟩
      have hget : ps[u.1]?.getD 1 = ps[u.1]'hu_ps := by
        rw [List.getElem?_eq_getElem hu_ps]; rfl
      rw [← hget]
      exact ProdValidAt.base G ps u
    rcases iterateMulStepsFast_valid G ps adjList hn_eq hcap hns_adj (unitFuel (D - 1)) 0 ps bPrev
      hps_len hps_base hit with ⟨hbPrev_len, hbPrev_val⟩
    let tPrev := PTree.ofList d bPrev
    have htPrev_val : ∀ w : Fin n,
        ∃ mw, tPrev.lookup w.1 = some mw ∧ ProdValidAt G ps (D - 1) w mw := by
      intro w
      rcases hbPrev_val w with ⟨mw, hmw_eq, hmw_val⟩
      refine ⟨mw, ?_, by simpa [unitFuel_length] using hmw_val⟩
      rw [PTree.lookup_ofList d bPrev w.1 (by rw [hbPrev_len]; exact hcap)
        (by rw [hbPrev_len]; exact w.2)]
      exact hmw_eq
    have hfinal_all := checkFinalMulFast_spec tPrev ps.prod adjList ps
      (by rw [hn_eq, hps_len]) hdiam.2
    have hedist_leD : ∀ u v : Fin n, G.edist u v ≤ (D : ℕ∞) := by
      intro u v
      rcases hfinal_all u.1 (by rw [hn_eq]; exact u.2) with ⟨pu, mD, hpu_eq, hmulD, hdvdD⟩
      rcases hps_base u with ⟨pu', hpu'_eq, hpu_val⟩
      have hsame : pu = pu' := Option.some.inj (hpu_eq.symm.trans hpu'_eq)
      subst hsame
      have hmD_val : ProdValidAt G ps (1 + (D - 1)) u mD :=
        mulLookupsFast_valid G ps tPrev (D - 1) u htPrev_val
          (adjList[u.1]?.getD []) pu mD (hpu_val.mono (by omega)) (hns_adj u) hmulD
      have hD_add : 1 + (D - 1) = D := by omega
      rw [hD_add] at hmD_val
      exact edist_le_of_fullProd_dvd G ps D hps_len hps_ge2 hps_pw u v hmD_val hdvdD
    have hconn : G.Connected := by
      have _ : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
      refine SimpleGraph.Connected.mk (fun u v => ?_)
      apply SimpleGraph.reachable_of_edist_ne_top
      have hle := hedist_leD u v
      intro htop
      rw [htop] at hle
      exact absurd (lt_of_le_of_lt hle (WithTop.coe_lt_top D)) (lt_irrefl _)
    have hdeg : ∀ v : Fin n, G.degree v ≤ Δ := by
      intro v
      rw [← G.card_neighborFinset_eq_degree v]
      obtain ⟨ns, hget⟩ := @list_getElem?_of_lt _ adjList v.1 (by rw [hn_eq]; exact v.2)
      have hsub : (G.neighborFinset v).image Fin.val ⊆ ns.toFinset := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨w, hw, rfl⟩
        have hadj_vw : rawAdj tAdj v.1 w.1 = true := (G.mem_neighborFinset v w).mp hw
        simp only [rawAdj, htAdj_look v.1 v.2, hget] at hadj_vw
        exact List.mem_toFinset.mpr (mem_of_memSorted hadj_vw)
      have hinj : Set.InjOn (Fin.val : Fin n → ℕ) (G.neighborFinset v : Set (Fin n)) :=
        fun _ _ _ _ h => Fin.ext h
      calc (G.neighborFinset v).card
        _ = ((G.neighborFinset v).image Fin.val).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ ns.toFinset.card := Finset.card_le_card hsub
        _ ≤ ns.length := List.toFinset_card_le ns
        _ ≤ Δ := by
          have := (hadj_spec v.1 v.2).1
          simpa [hget] using this
    refine ⟨G, inferInstance, hconn, hdeg, fun u v => ⟨hedist_leD u v, ?_⟩⟩
    have hr : G.Reachable u v := hconn u v
    have hcoe : (G.dist u v : ℕ∞) ≤ (D : ℕ∞) := by
      rw [hr.coe_dist_eq_edist]
      exact hedist_leD u v
    exact_mod_cast hcoe

/-- **Two-Slice Arbitrary-Diameter Custom-Weight Pure-Kernel Soundness Theorem**:
combines two pure-kernel adjacency slices, custom pairwise-coprime vertex weights `weights`, and two
pure-kernel diameter-`D` product slices into `DegreeDiameterLowerBound Δ D n`. -/
private theorem degreeDiameterLowerBound_of_twoSlices_withWeights (d Δ D n mid : ℕ) (weights : List ℕ)
    (adjList : List (List ℕ))
    (hlen : listLen adjList 0 = n)
    (hmid : mid ≤ n)
    (hadj1 : verifyAdjSliceFast d Δ adjList 0 mid = true)
    (hadj2 : verifyAdjSliceFast d Δ adjList mid (n - mid) = true)
    (hwts  : verifyWeightsListFast n weights = true)
    (hd1   : verifyDiamMulSliceWithWeightsFast d D weights adjList 0 mid = true)
    (hd2   : verifyDiamMulSliceWithWeightsFast d D weights adjList mid (n - mid) = true) :
    DegreeDiameterLowerBound Δ D n := by
  have hn_eq : adjList.length = n := by rw [← listLen_eq, hlen]
  have hadd : mid + (n - mid) = n := Nat.add_sub_of_le hmid
  have hadj : verifyAdjSliceFast d Δ adjList 0 n = true := by
    rw [← hadd]
    exact verifyAdjSliceFast_combine (by simp [hn_eq, hmid]) hadj1 (by simpa using hadj2)
  have hw_len : adjList.length ≤ weights.length := by
    dsimp only [verifyWeightsListFast] at hwts
    simp only [strictListNat_eq, listLen_eq] at hwts
    rw [bool_rec_false_eq_and, Bool.and_eq_true] at hwts
    have htake_len : (weights.take n).length = n := Nat.beq_eq.mp hwts.1
    rw [hn_eq]
    have : (weights.take n).length ≤ weights.length := List.length_take_le' n weights
    omega
  have hdiam : verifyDiamMulSliceWithWeightsFast d D weights adjList 0 n = true := by
    rw [← hadd]
    exact verifyDiamMulSliceWithWeightsFast_combine hw_len hd1 (by simpa using hd2)
  exact degreeDiameterLowerBound_of_oneSlice d Δ D n weights adjList hlen hadj hwts hdiam

/-- **Two-Slice Arbitrary-Diameter Pure-Kernel Soundness Theorem** (using `primes2909`). -/
private theorem degreeDiameterLowerBound_of_twoSlices_anyDiam (d Δ D n mid : ℕ)
    (adjList : List (List ℕ))
    (hlen : listLen adjList 0 = n)
    (hmid : mid ≤ n)
    (hadj1 : verifyAdjSliceFast d Δ adjList 0 mid = true)
    (hadj2 : verifyAdjSliceFast d Δ adjList mid (n - mid) = true)
    (hwts  : verifyWeightsFast n = true)
    (hd1   : verifyDiamMulSliceFast d D adjList 0 mid = true)
    (hd2   : verifyDiamMulSliceFast d D adjList mid (n - mid) = true) :
    DegreeDiameterLowerBound Δ D n :=
  degreeDiameterLowerBound_of_twoSlices_withWeights d Δ D n mid primes2909 adjList
    hlen hmid hadj1 hadj2 hwts hd1 hd2

/-- **Two-Slice Diameter-3 Pure-Kernel Soundness Theorem** (using `primes2909`). -/
theorem degreeDiameterLowerBound_of_twoSlices (d Δ n mid : ℕ) (adjList : List (List ℕ))
    (hlen : listLen adjList 0 = n)
    (hmid : mid ≤ n)
    (hadj1 : verifyAdjSliceFast d Δ adjList 0 mid = true)
    (hadj2 : verifyAdjSliceFast d Δ adjList mid (n - mid) = true)
    (hwts  : verifyWeightsFast n = true)
    (hb3_1 : verifyDiam3MulSliceFast d adjList 0 mid = true)
    (hb3_2 : verifyDiam3MulSliceFast d adjList mid (n - mid) = true) :
    DegreeDiameterLowerBound Δ 3 n :=
  degreeDiameterLowerBound_of_twoSlices_anyDiam d Δ 3 n mid adjList
    hlen hmid hadj1 hadj2 hwts hb3_1 hb3_2

end TruthMines.Core.Verification.DegreeDiameter
