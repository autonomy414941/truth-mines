import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.GCD.Basic
import TruthMines.DegreeDiameterBounds.PureKernelCert

/-!
# Certified Pure-Kernel Diameter-3 Simple-Graph Verifier for the Degree-Diameter Problem

Formalizes the degree-diameter problem over `Mathlib`'s `SimpleGraph V` (`G.Connected`,
`G.degree v ≤ Δ`, `G.edist u v ≤ D`, `G.dist u v ≤ D`), together with the soundness proof bridging
the pure-kernel radix-tree and pairwise-coprime product evaluator (`PureKernelCert`) to
`DegreeDiameterLowerBound Δ 3 n`.
-/

namespace TruthMines.DegreeDiameterBounds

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

/-! ### Equivalence of Strict Evaluators and `PTree` Indexing -/

private lemma bool_rec_false_eq_and (b c : Bool) :
    @Bool.rec (fun _ => Bool) false c b = (b && c) := by
  cases b <;> rfl

private lemma nat_mod_eq (a b : ℕ) : a.mod b = a % b := rfl
private lemma nat_div_eq (a b : ℕ) : a.div b = a / b := rfl

lemma listLen_add {α : Type} :
    ∀ (xs : List α) (acc : ℕ), listLen xs acc = acc + xs.length
  | [], acc => by simp [listLen]
  | _ :: xs, acc => by
    simp only [listLen, forceNatK_eq, Nat.add_eq, listLen_add xs (acc + 1), List.length_cons]
    omega

lemma listLen_eq {α : Type} (xs : List α) : listLen xs 0 = xs.length := by
  simpa using listLen_add xs 0

lemma natLt_iff {a b : ℕ} : natLt a b = true ↔ a < b := by
  cases h : Nat.ble b a
  · have hle : ¬ b ≤ a := by rw [← Nat.ble_eq, h]; decide
    simp [natLt, h]; omega
  · have hle : b ≤ a := Nat.ble_eq.mp h
    simp [natLt, h]; omega

lemma mem_of_memSorted : ∀ {ns : List ℕ} {y : ℕ}, memSorted ns y = true → y ∈ ns
  | [], _, h => by simp [memSorted] at h
  | x :: xs, y, h => by
    simp only [memSorted] at h
    cases hxy : Nat.beq x y
    · simp only [hxy] at h
      cases hle : Nat.ble x y
      · simp only [hle] at h; cases h
      · simp only [hle] at h
        exact List.mem_cons_of_mem x (mem_of_memSorted h)
    · exact List.mem_cons.mpr (Or.inl (Nat.beq_eq.mp hxy).symm)

lemma strictListNat_eq : ∀ xs : List ℕ, strictListNat xs = some xs
  | [] => rfl
  | x :: xs => by simp [strictListNat, forceNatK_eq, strictListNat_eq xs]

lemma strictPTreeList_eq : ∀ t : PTree (List ℕ), strictPTreeList t = some t
  | .empty => rfl
  | .leaf xs => by simp [strictPTreeList, strictListNat_eq xs]
  | .node l r => by simp [strictPTreeList, strictPTreeList_eq l, strictPTreeList_eq r]

lemma strictPTreeNat_eq : ∀ t : PTree ℕ, strictPTreeNat t = some t
  | .empty => rfl
  | .leaf x => by simp [strictPTreeNat, forceNatK_eq]
  | .node l r => by simp [strictPTreeNat, strictPTreeNat_eq l, strictPTreeNat_eq r]

lemma splitEO_lengths {α : Type} :
    ∀ xs : List α,
      (splitEO xs).1.length = (xs.length + 1) / 2 ∧
      (splitEO xs).2.length = xs.length / 2
  | [] => by simp [splitEO]
  | a :: rest => by
    rcases splitEO_lengths rest with ⟨h1, h2⟩
    simp only [splitEO]
    cases hsp : splitEO rest with
    | mk ev od =>
      rw [hsp] at h1 h2
      simp only [List.length_cons] at h1 h2 ⊢
      omega

lemma splitEO_getElem? {α : Type} :
    ∀ (xs : List α) (k : ℕ),
      (splitEO xs).1[k]? = xs[2 * k]? ∧
      (splitEO xs).2[k]? = xs[2 * k + 1]?
  | [], k => by simp [splitEO]
  | a :: rest, k => by
    have ih := splitEO_getElem? rest
    simp only [splitEO]
    cases hsp : splitEO rest with
    | mk ev od =>
      have hev : ∀ m, ev[m]? = rest[2 * m]? := fun m => by
        have := (ih m).1; simpa [hsp] using this
      have hod : ∀ m, od[m]? = rest[2 * m + 1]? := fun m => by
        have := (ih m).2; simpa [hsp] using this
      cases k with
      | zero =>
        simp [hev 0]
      | succ m =>
        have e1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
        have e2 : 2 * (m + 1) + 1 = (2 * (m + 1)) + 1 := by omega
        refine ⟨?_, ?_⟩
        · rw [e1, List.getElem?_cons_succ, List.getElem?_cons_succ, hod m]
        · rw [e2, List.getElem?_cons_succ, hev (m + 1)]

lemma PTree.lookup_ofList {α : Type} :
    ∀ (fuel : ℕ) (xs : List α) (i : ℕ),
      xs.length ≤ 2 ^ fuel → i < xs.length →
      (PTree.ofList fuel xs).lookup i = xs[i]?
  | _, [], i, _, hi => by simp at hi
  | fuel, [a], i, _, hi => by
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; cases fuel <;> rfl
  | 0, a :: b :: rest, _, hlen, _ => by
    simp only [List.length_cons, pow_zero] at hlen; omega
  | fuel + 1, a :: b :: rest, i, hlen, hi => by
    have hsp_len := splitEO_lengths (a :: b :: rest)
    have hsp_get := splitEO_getElem? (a :: b :: rest) (i / 2)
    have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ]; omega
    simp only [PTree.ofList]
    cases hsp : splitEO (a :: b :: rest) with
    | mk ev od =>
      rw [hsp] at hsp_len hsp_get
      dsimp only at hsp_len hsp_get
      simp only [PTree.lookup, nat_mod_eq, nat_div_eq]
      by_cases hev : i % 2 = 0
      · have hbeq : Nat.beq (i % 2) 0 = true := Nat.beq_eq.mpr hev
        rw [hbeq]
        dsimp only
        have hlen1 : ev.length ≤ 2 ^ fuel := by omega
        have hi1 : i / 2 < ev.length := by omega
        rw [PTree.lookup_ofList fuel ev (i / 2) hlen1 hi1, hsp_get.1]
        have heq : 2 * (i / 2) = i := by omega
        rw [heq]
      · have hbeq : Nat.beq (i % 2) 0 = false := by
          have : i % 2 = 1 := by omega
          rw [this]; rfl
        rw [hbeq]
        dsimp only
        have hlen2 : od.length ≤ 2 ^ fuel := by omega
        have hi2 : i / 2 < od.length := by omega
        rw [PTree.lookup_ofList fuel od (i / 2) hlen2 hi2, hsp_get.2]
        have heq : 2 * (i / 2) + 1 = i := by omega
        rw [heq]

private def ptreeDepth {α : Type} : PTree α → ℕ
  | .empty => 0
  | .leaf _ => 0
  | .node l r => 1 + max (ptreeDepth l) (ptreeDepth r)

private lemma ptreeLookupFast_eq_aux {α : Type} :
    ∀ (s : ℕ) (t : PTree α), ptreeDepth t ≤ s → ∀ j : ℕ, ptreeLookupFast t j = t.lookup j
  | _, .empty, _, _ => rfl
  | _, .leaf a, _, j => by cases j <;> rfl
  | 0, .node _ _, hs, _ => by simp [ptreeDepth] at hs
  | s + 1, .node .empty r, hs, j => by
    have hr : ptreeDepth r ≤ s := by simp [ptreeDepth] at hs; omega
    simp only [ptreeLookupFast, forceNatK_eq, PTree.lookup, nat_div_eq, nat_mod_eq]
    cases Nat.beq (j % 2) 0
    · exact ptreeLookupFast_eq_aux s r hr (j / 2)
    · rfl
  | s + 1, .node (.leaf a) r, hs, j => by
    have hr : ptreeDepth r ≤ s := by simp [ptreeDepth] at hs; omega
    simp only [ptreeLookupFast, forceNatK_eq, PTree.lookup, nat_div_eq, nat_mod_eq]
    cases Nat.beq (j % 2) 0
    · exact ptreeLookupFast_eq_aux s r hr (j / 2)
    · exact ptreeLookupFast_eq_aux s (.leaf a) (by simp [ptreeDepth]) (j / 2)
  | s + 1, .node (.node c0 c2) .empty, hs, j => by
    have hl : ptreeDepth (.node c0 c2) ≤ s := by simp only [ptreeDepth] at hs ⊢; omega
    simp only [ptreeLookupFast, forceNatK_eq, PTree.lookup, nat_div_eq, nat_mod_eq]
    cases Nat.beq (j % 2) 0
    · rfl
    · exact ptreeLookupFast_eq_aux s (.node c0 c2) hl (j / 2)
  | s + 1, .node (.node c0 c2) (.leaf b), hs, j => by
    have hl : ptreeDepth (.node c0 c2) ≤ s := by simp only [ptreeDepth] at hs ⊢; omega
    simp only [ptreeLookupFast, forceNatK_eq, PTree.lookup, nat_div_eq, nat_mod_eq]
    cases Nat.beq (j % 2) 0
    · exact ptreeLookupFast_eq_aux s (.leaf b) (by simp [ptreeDepth]) (j / 2)
    · exact ptreeLookupFast_eq_aux s (.node c0 c2) hl (j / 2)
  | s + 1, .node (.node c0 c2) (.node c1 c3), hs, j => by
    have h0 : ptreeDepth c0 ≤ s := by simp [ptreeDepth] at hs; omega
    have h1 : ptreeDepth c1 ≤ s := by simp [ptreeDepth] at hs; omega
    have h2 : ptreeDepth c2 ≤ s := by simp [ptreeDepth] at hs; omega
    have h3 : ptreeDepth c3 ≤ s := by simp [ptreeDepth] at hs; omega
    simp only [ptreeLookupFast, forceNatK_eq, PTree.lookup, nat_div_eq, nat_mod_eq]
    have hj4 : (j / 2) / 2 = j / 4 := by omega
    have hcases : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hcases with hc0 | hc1 | hc2 | hc3
    · have hm1 : j % 2 = 0 := by omega
      have hm2 : (j / 2) % 2 = 0 := by omega
      rw [hc0, hm1, hm2, hj4]; exact ptreeLookupFast_eq_aux s c0 h0 (j / 4)
    · have hm1 : j % 2 = 1 := by omega
      have hm2 : (j / 2) % 2 = 0 := by omega
      rw [hc1, hm1, hm2, hj4]; exact ptreeLookupFast_eq_aux s c1 h1 (j / 4)
    · have hm1 : j % 2 = 0 := by omega
      have hm2 : (j / 2) % 2 = 1 := by omega
      rw [hc2, hm1, hm2, hj4]; exact ptreeLookupFast_eq_aux s c2 h2 (j / 4)
    · have hm1 : j % 2 = 1 := by omega
      have hm2 : (j / 2) % 2 = 1 := by omega
      rw [hc3, hm1, hm2, hj4]; exact ptreeLookupFast_eq_aux s c3 h3 (j / 4)

lemma ptreeLookupFast_eq {α : Type} (t : PTree α) (j : ℕ) :
    ptreeLookupFast t j = t.lookup j :=
  ptreeLookupFast_eq_aux (ptreeDepth t) t (le_refl _) j

lemma rawAdjFast_eq (tAdj : PTree (List ℕ)) (u v : ℕ) :
    rawAdjFast tAdj u v = rawAdj tAdj u v := by
  simp only [rawAdjFast, rawAdj, ptreeLookupFast_eq]

/-! ### Adjacency Slice Soundness -/

lemma checkNeighborsFast_spec {n : ℕ} {tAdj : PTree (List ℕ)} {u : ℕ} :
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

lemma checkAllAdjFast_spec {n Δ : ℕ} {tAdj : PTree (List ℕ)} :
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

lemma checkAllAdjFast_append {n Δ : ℕ} {tAdj : PTree (List ℕ)} :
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

/-! ### Pairwise-Coprime Product Reachability Soundness -/

lemma prodList_eq : ∀ (ps : List ℕ) (acc : ℕ), prodList ps acc = acc * ps.prod
  | [], acc => by simp [prodList]
  | p :: ps, acc => by
    simp only [prodList, forceNatK_eq, Nat.mul_eq, prodList_eq ps (acc * p), List.prod_cons,
      Nat.mul_assoc]

lemma checkCoprimeSeq_spec :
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

private lemma coprime_list_prod {p : ℕ} :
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
def ProdValidAt {n : ℕ} (G : SimpleGraph (Fin n)) (ps : List ℕ) (k : ℕ) (u : Fin n) (M : ℕ) : Prop :=
  ∃ L : List (Fin n),
    (∀ w ∈ L, G.edist u w ≤ (k : ℕ∞)) ∧
    M ∣ (L.map (fun w => ps[w.1]?.getD 1)).prod

lemma ProdValidAt.base {n : ℕ} (G : SimpleGraph (Fin n)) (ps : List ℕ) (u : Fin n) :
    ProdValidAt G ps 0 u (ps[u.1]?.getD 1) := by
  refine ⟨[u], ?_, ?_⟩
  · intro w hw
    rcases List.mem_singleton.mp hw with rfl
    simp
  · simp

lemma ProdValidAt.mono {n : ℕ} {G : SimpleGraph (Fin n)} {ps : List ℕ} {k₁ k₂ : ℕ}
    {u : Fin n} {M : ℕ} (h : ProdValidAt G ps k₁ u M) (hle : k₁ ≤ k₂) :
    ProdValidAt G ps k₂ u M := by
  rcases h with ⟨L, hdist, hdvd⟩
  exact ⟨L, fun w hw => le_trans (hdist w hw) (by exact_mod_cast hle), hdvd⟩

lemma mulLookupsFast_valid {n : ℕ} (G : SimpleGraph (Fin n)) (ps : List ℕ) (tM : PTree ℕ)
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

lemma buildMulStepFast_spec (tM : PTree ℕ) :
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

lemma checkB3MulFast_append (tB2 : PTree ℕ) (fullP : ℕ) :
    ∀ (nss1 nss2 : List (List ℕ)) (m1s1 m1s2 : List ℕ),
      nss1.length = m1s1.length →
      checkB3MulFast tB2 fullP nss1 m1s1 = true →
      checkB3MulFast tB2 fullP nss2 m1s2 = true →
      checkB3MulFast tB2 fullP (nss1 ++ nss2) (m1s1 ++ m1s2) = true
  | [], nss2, [], m1s2, _, _, h2 => by simpa using h2
  | [], _, _ :: _, _, hlen, _, _ => by simp at hlen
  | _ :: _, _, [], _, hlen, _, _ => by simp at hlen
  | ns :: nss1, nss2, m1 :: m1s1, m1s2, hlen, h1, h2 => by
    simp only [List.cons_append, checkB3MulFast] at h1 ⊢
    cases hu : mulLookupsFast tB2 m1 ns with
    | none => rw [hu] at h1; simp at h1
    | some m3 =>
      rw [hu] at h1
      dsimp only at h1 ⊢
      rw [bool_rec_false_eq_and, Bool.and_eq_true] at h1 ⊢
      have hlen' : nss1.length = m1s1.length := by simp at hlen; omega
      exact ⟨h1.1, checkB3MulFast_append tB2 fullP nss1 nss2 m1s1 m1s2 hlen' h1.2 h2⟩

lemma checkB3MulFast_spec (tB2 : PTree ℕ) (fullP : ℕ) :
    ∀ (nss : List (List ℕ)) (m1s : List ℕ),
      nss.length = m1s.length →
      checkB3MulFast tB2 fullP nss m1s = true →
      ∀ idx < nss.length,
        ∃ m1 m3, m1s[idx]? = some m1 ∧
          mulLookupsFast tB2 m1 (nss[idx]?.getD []) = some m3 ∧
          fullP ∣ m3
  | [], [], _, _, idx, hidx => by simp at hidx
  | [], _ :: _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _, _ => by simp at hlen
  | ns :: nss, m1 :: m1s, hlen, h, idx, hidx => by
    simp only [checkB3MulFast] at h
    cases hu : mulLookupsFast tB2 m1 ns with
    | none => rw [hu] at h; simp at h
    | some m3 =>
      rw [hu] at h
      dsimp only at h
      rw [bool_rec_false_eq_and, Bool.and_eq_true] at h
      cases idx with
      | zero =>
        refine ⟨m1, m3, rfl, hu, ?_⟩
        exact Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h.1)
      | succ k =>
        have hk : k < nss.length := by simp at hidx; omega
        have hlen' : nss.length = m1s.length := by simp at hlen; omega
        simpa [List.getElem?_cons_succ] using
          checkB3MulFast_spec tB2 fullP nss m1s hlen' h.2 k hk

lemma edist_le_three_of_fullProd_dvd {n : ℕ} (G : SimpleGraph (Fin n)) (ps : List ℕ)
    (hps_len : ps.length = n)
    (hps_ge2 : ∀ q ∈ ps, 2 ≤ q)
    (hps_pw  : ps.Pairwise Nat.Coprime)
    (u v : Fin n) {M3 : ℕ}
    (hvalid : ProdValidAt G ps 3 u M3)
    (hdvd : ps.prod ∣ M3) :
    G.edist u v ≤ (3 : ℕ∞) := by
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

private lemma slice_two_halves {α : Type*} (xs : List α) {mid n : ℕ}
    (hlen : xs.length = n) :
    (xs.drop 0).take mid ++ (xs.drop mid).take (n - mid) = xs := by
  simp only [List.drop_zero]
  have hdrop_len : (xs.drop mid).length ≤ n - mid := by simp [hlen]
  rw [List.take_of_length_le hdrop_len, List.take_append_drop]

private lemma list_getElem?_of_lt {α : Type*} (xs : List α) {i : ℕ} (hi : i < xs.length) :
    ∃ x, xs[i]? = some x :=
  ⟨xs[i], List.getElem?_eq_getElem hi⟩

/-- **Main Two-Slice Pure-Kernel Soundness Theorem**:
combines two pure-kernel adjacency slices, the pairwise-coprime vertex-weight check, and two
pure-kernel diameter-3 product slices into `DegreeDiameterLowerBound Δ 3 n`. -/
theorem degreeDiameterLowerBound_of_twoSlices (d Δ n mid : ℕ) (adjList : List (List ℕ))
    (hlen : listLen adjList 0 = n)
    (hmid : mid ≤ n)
    (hadj1 : verifyAdjSliceFast d Δ adjList 0 mid = true)
    (hadj2 : verifyAdjSliceFast d Δ adjList mid (n - mid) = true)
    (hwts  : verifyWeightsFast n = true)
    (hb3_1 : verifyDiam3MulSliceFast d adjList 0 mid = true)
    (hb3_2 : verifyDiam3MulSliceFast d adjList mid (n - mid) = true) :
    DegreeDiameterLowerBound Δ 3 n := by
  have hn_eq : adjList.length = n := by rw [← listLen_eq, hlen]
  dsimp only [verifyAdjSliceFast] at hadj1 hadj2
  simp only [forceNatK_eq, listLen_eq, hn_eq, strictPTreeList_eq, Nat.pow_eq] at hadj1 hadj2
  rw [bool_rec_false_eq_and, bool_rec_false_eq_and, Bool.and_eq_true, Bool.and_eq_true]
    at hadj1 hadj2
  have hn_pos : 0 < n := natLt_iff.mp hadj1.1
  have hcap : n ≤ 2 ^ d := Nat.ble_eq.mp hadj1.2.1
  let tAdj := PTree.ofList d adjList
  have hslice1_len : 0 + ((adjList.drop 0).take mid).length = mid := by
    simp [hn_eq, Nat.min_eq_left hmid]
  have hadj2' :
      checkAllAdjFast n Δ tAdj ((adjList.drop mid).take (n - mid))
        (0 + ((adjList.drop 0).take mid).length) = true := by
    rw [hslice1_len]; exact hadj2.2.2
  have hadj_all_slices := checkAllAdjFast_append
    ((adjList.drop 0).take mid) ((adjList.drop mid).take (n - mid)) 0
    hadj1.2.2 hadj2'
  rw [slice_two_halves adjList hn_eq] at hadj_all_slices
  have hadj_spec := checkAllAdjFast_spec adjList 0 hadj_all_slices
  simp only [zero_add, hn_eq] at hadj_spec
  have htAdj_look : ∀ u < n, tAdj.lookup u = adjList[u]? :=
    fun u hu => PTree.lookup_ofList d adjList u (by simpa [hn_eq] using hcap) (by simpa [hn_eq] using hu)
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
  let ps := primes2909.take n
  dsimp only [verifyWeightsFast] at hwts
  simp only [strictListNat_eq, listLen_eq] at hwts
  rw [bool_rec_false_eq_and, Bool.and_eq_true] at hwts
  have hps_len : ps.length = n := Nat.beq_eq.mp hwts.1
  rcases checkCoprimeSeq_spec ps 1 hwts.2 with ⟨hps_info, hps_pw⟩
  have hps_ge2 : ∀ q ∈ ps, 2 ≤ q := fun q hq => (hps_info q hq).1
  dsimp only [verifyDiam3MulSliceFast] at hb3_1 hb3_2
  simp only [forceNatK_eq, listLen_eq, hn_eq, strictListNat_eq, strictPTreeNat_eq, prodList_eq,
    one_mul] at hb3_1 hb3_2
  let tP := PTree.ofList d ps
  cases hb1_match : buildMulStepFast tP adjList ps with
  | none => rw [hb1_match] at hb3_1; simp at hb3_1
  | some b1 =>
    rw [hb1_match] at hb3_1 hb3_2
    dsimp only at hb3_1 hb3_2
    let tB1 := PTree.ofList d b1
    cases hb2_match : buildMulStepFast tB1 adjList b1 with
    | none => rw [hb2_match] at hb3_1; simp at hb3_1
    | some b2 =>
      rw [hb2_match] at hb3_1 hb3_2
      dsimp only at hb3_1 hb3_2
      let tB2 := PTree.ofList d b2
      rcases buildMulStepFast_spec tP adjList ps b1 hb1_match with ⟨hb1_len_raw, hb1_get⟩
      have hb1_len : b1.length = n := by rw [hb1_len_raw, hn_eq]
      rcases buildMulStepFast_spec tB1 adjList b1 b2 hb2_match with ⟨hb2_len_raw, hb2_get⟩
      have hb2_len : b2.length = n := by rw [hb2_len_raw, hn_eq]
      have hlen_sub1 :
          ((adjList.drop 0).take mid).length = ((b1.drop 0).take mid).length := by
        simp [hn_eq, hb1_len]
      have hb3_comb := checkB3MulFast_append tB2 ps.prod
        ((adjList.drop 0).take mid) ((adjList.drop mid).take (n - mid))
        ((b1.drop 0).take mid) ((b1.drop mid).take (n - mid))
        hlen_sub1 hb3_1 hb3_2
      rw [slice_two_halves adjList hn_eq, slice_two_halves b1 hb1_len] at hb3_comb
      have htP_valid : ∀ w : Fin n,
          ∃ pw, tP.lookup w.1 = some pw ∧ ProdValidAt G ps 0 w pw := by
        intro w
        have hw_ps : w.1 < ps.length := by rw [hps_len]; exact w.2
        refine ⟨ps[w.1]'hw_ps, ?_, ?_⟩
        · rw [PTree.lookup_ofList d ps w.1 (by rw [hps_len]; exact hcap) hw_ps,
            List.getElem?_eq_getElem hw_ps]
        · have hget : ps[w.1]?.getD 1 = ps[w.1]'hw_ps := by
            rw [List.getElem?_eq_getElem hw_ps]; rfl
          rw [← hget]
          exact ProdValidAt.base G ps w
      have hb1_valid : ∀ u : Fin n,
          ∃ m1, b1[u.1]? = some m1 ∧ tB1.lookup u.1 = some m1 ∧ ProdValidAt G ps 1 u m1 := by
        intro u
        rcases hb1_get u.1 (by rw [hn_eq]; exact u.2) with ⟨pu, m1, hpu_eq, hm1_eq, hmul1⟩
        have hpu_val : ps[u.1]?.getD 1 = pu := by rw [hpu_eq]; rfl
        have hlook1 : tB1.lookup u.1 = some m1 := by
          rw [PTree.lookup_ofList d b1 u.1 (by rw [hb1_len]; exact hcap)
            (by rw [hb1_len]; exact u.2)]
          exact hm1_eq
        refine ⟨m1, hm1_eq, hlook1, ?_⟩
        have hbase1 : ProdValidAt G ps (1 + 0) u pu := by
          rw [← hpu_val]
          exact (ProdValidAt.base G ps u).mono (by omega)
        exact mulLookupsFast_valid G ps tP 0 u htP_valid
          (adjList[u.1]?.getD []) pu m1 hbase1 (hns_adj u) hmul1
      have hb2_valid : ∀ u : Fin n,
          ∃ m2, tB2.lookup u.1 = some m2 ∧ ProdValidAt G ps 2 u m2 := by
        intro u
        rcases hb2_get u.1 (by rw [hn_eq]; exact u.2) with ⟨m1, m2, hm1_eq, hm2_eq, hmul2⟩
        rcases hb1_valid u with ⟨m1', hm1'_eq, _, hm1_val⟩
        have hm1_same : m1 = m1' := Option.some.inj (hm1_eq.symm.trans hm1'_eq)
        subst hm1_same
        have hlook2 : tB2.lookup u.1 = some m2 := by
          rw [PTree.lookup_ofList d b2 u.1 (by rw [hb2_len]; exact hcap)
            (by rw [hb2_len]; exact u.2)]
          exact hm2_eq
        refine ⟨m2, hlook2, ?_⟩
        exact mulLookupsFast_valid G ps tB1 1 u
          (fun w => let ⟨mw, _, hl, hv⟩ := hb1_valid w; ⟨mw, hl, hv⟩)
          (adjList[u.1]?.getD []) m1 m2 (hm1_val.mono (by omega)) (hns_adj u) hmul2
      have hb3_all := checkB3MulFast_spec tB2 ps.prod adjList b1
        (by rw [hn_eq, hb1_len]) hb3_comb
      have hedist_le3 : ∀ u v : Fin n, G.edist u v ≤ (3 : ℕ∞) := by
        intro u v
        rcases hb3_all u.1 (by rw [hn_eq]; exact u.2) with ⟨m1, m3, hm1_eq, hmul3, hdvd3⟩
        rcases hb1_valid u with ⟨m1', hm1'_eq, _, hm1_val⟩
        have hm1_same : m1 = m1' := Option.some.inj (hm1_eq.symm.trans hm1'_eq)
        subst hm1_same
        have hm3_val : ProdValidAt G ps 3 u m3 :=
          mulLookupsFast_valid G ps tB2 2 u hb2_valid
            (adjList[u.1]?.getD []) m1 m3 (hm1_val.mono (by omega)) (hns_adj u) hmul3
        exact edist_le_three_of_fullProd_dvd G ps hps_len hps_ge2 hps_pw u v hm3_val hdvd3
      have hconn : G.Connected := by
        have _ : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
        refine SimpleGraph.Connected.mk (fun u v => ?_)
        apply SimpleGraph.reachable_of_edist_ne_top
        have hle := hedist_le3 u v
        intro htop
        rw [htop] at hle
        exact absurd hle (by decide)
      have hdeg : ∀ v : Fin n, G.degree v ≤ Δ := by
        intro v
        rw [← G.card_neighborFinset_eq_degree v]
        obtain ⟨ns, hget⟩ := @list_getElem?_of_lt _ adjList v.1 (by rw [hn_eq]; exact v.2)
        have hsub : (G.neighborFinset v).image Fin.val ⊆ ns.toFinset := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨w, hw, rfl⟩
          have hadj : rawAdj tAdj v.1 w.1 = true := (G.mem_neighborFinset v w).mp hw
          simp only [rawAdj, htAdj_look v.1 v.2, hget] at hadj
          exact List.mem_toFinset.mpr (mem_of_memSorted hadj)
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
      refine ⟨G, inferInstance, hconn, hdeg, fun u v => ⟨hedist_le3 u v, ?_⟩⟩
      have hr : G.Reachable u v := hconn u v
      have hcoe : (G.dist u v : ℕ∞) ≤ (3 : ℕ∞) := by
        rw [hr.coe_dist_eq_edist]
        exact hedist_le3 u v
      exact_mod_cast hcoe

end TruthMines.DegreeDiameterBounds
