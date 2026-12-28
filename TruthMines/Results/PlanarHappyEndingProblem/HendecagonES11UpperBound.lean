module

public import TruthMines.Results.PlanarHappyEndingProblem.HendecagonC11Part0
public import TruthMines.Results.PlanarHappyEndingProblem.HendecagonC11Part1
public import TruthMines.Results.PlanarHappyEndingProblem.HendecagonC11Part2
public import TruthMines.Results.PlanarHappyEndingProblem.HendecagonC11Part3
public import TruthMines.Results.PlanarHappyEndingProblem.HendecagonC11Part4
public import TruthMines.Results.PlanarHappyEndingProblem.HendecagonC11Part5
public import TruthMines.Results.PlanarHappyEndingProblem.HendecagonD11Cert
public import TruthMines.Results.PlanarHappyEndingProblem.ProjectiveDirectBlockCompression

/-!
# Pure-Kernel Hendecagon Upper Bound: `ES(11) ≤ 19,992` (`< 20,000`)

This module combines the `6`-part balanced hereditary convex cycle dual-LP certificate on `C_11`
(`3,558` cycles, max load `256`, total weighted excess `256,581 ≥ 256 * 1,002`, proving
`C_11 ≤ 12,870 - 1,002 = 11,868`) with the joint hereditary cycle + horizontal `4`-cap block
dual-LP certificate on `D_11` (`733` cycles + `191` `4`-cap blocks, max load `256`, total weighted
excess `80,640 = 256 * 315`, proving `D_11 ≤ 8,437 - 315 = 8,122`).

By `erdos_szekeres_le_balanced_add_residual_add_two` (`11,868 + 8,122 + 2 = 19,992`), every
general-position set of `19,992` points in `ℝ²` contains `11` points in convex position
(`0 sorry`, `0` extra `axiom`, `0 native_decide`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 40000000

@[expose] public section

namespace TruthMines.Results.PlanarHappyEndingProblem

open scoped Classical
open OrderedPlanarConfig

/-! ## 1. Combined `C_11` Certificate Verification -/

def c11Cycles : List (ℕ × List ℕ) :=
  c11Part0 ++ c11Part1 ++ c11Part2 ++ c11Part3 ++ c11Part4 ++ c11Part5

lemma c11Cycles_valid : c11Cycles.all (fun p => validCycleIds 12870 c11Trie p.2) = true := by
  simp only [c11Cycles, List.all_append, c11Part0_valid, c11Part1_valid, c11Part2_valid,
    c11Part3_valid, c11Part4_valid, c11Part5_valid, Bool.and_self]

def childAt (r : ℕ) : Trie4 ℕ → Trie4 ℕ
  | .node c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 =>
    Trie4.getChild r c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15
  | _ => .empty

def fastModifyAux {α : Type} (d : α) (f : α → α) : ℕ → ℕ → Trie4 α → Trie4 α
  | 0, _, .leaf v => .leaf (f v)
  | 0, _, _ => .leaf (f d)
  | s + 1, k, .node t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 =>
    let idx := k &&& 15
    let ch := Trie4.getChild idx t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15
    Trie4.setChild idx (fastModifyAux d f s (k >>> 4) ch) t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15
  | s + 1, k, _ =>
    Trie4.setChild (k &&& 15) (fastModifyAux d f s (k >>> 4) .empty)
      .empty .empty .empty .empty .empty .empty .empty .empty
      .empty .empty .empty .empty .empty .empty .empty .empty

private lemma fastModifyAux_eq_modifyAux {α : Type} (d : α) (f : α → α) :
    ∀ (s k : ℕ) (t : Trie4 α), fastModifyAux d f s k t = Trie4.modifyAux d f s k t
  | 0, _, .empty => rfl
  | 0, _, .leaf _ => rfl
  | 0, _, .node _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | s + 1, k, t => by
    have hAnd : (k &&& 15) = k % 16 := by simpa using Nat.and_two_pow_sub_one_eq_mod k 4
    have hShr : (k >>> 4) = k / 16 := by simpa using Nat.shiftRight_eq_div_pow k 4
    cases t <;>
      simp only [fastModifyAux, Trie4.modifyAux, hAnd, hShr, fastModifyAux_eq_modifyAux d f s]

def addBucketIds (r m : ℕ) (t : Trie4 ℕ) (ids : List ℕ) : Trie4 ℕ :=
  ids.foldl (fun acc id =>
    if Nat.beq (id &&& 15) r then fastModifyAux 0 (· + m) 3 (id >>> 4) acc else acc) t

def accBucketCycles (r : ℕ) (cycles : List (ℕ × List ℕ)) (t : Trie4 ℕ) : Trie4 ℕ :=
  cycles.foldl (fun acc p => addBucketIds r p.1 acc p.2) t

private lemma childAt_setChild_aux {r k : ℕ} (hr : r < 16) (hk : k < 16) (v : Trie4 ℕ)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : Trie4 ℕ) :
    childAt r (Trie4.setChild k v c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15) =
      if Nat.beq k r then v
      else Trie4.getChild r c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 := by
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨
    r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  (rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
    k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
  rfl

private lemma getChild_all_empty {r : ℕ} (hr : r < 16) :
    Trie4.getChild r (.empty : Trie4 ℕ) .empty .empty .empty .empty .empty .empty .empty
      .empty .empty .empty .empty .empty .empty .empty .empty = .empty := by
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨
    r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rfl

private lemma childAt_modify {r : ℕ} (hr : r < 16) (t : Trie4 ℕ) (id m : ℕ) :
    childAt r (t.modify 0 id (· + m)) =
      if Nat.beq (id &&& 15) r then fastModifyAux 0 (· + m) 3 (id >>> 4) (childAt r t)
      else childAt r t := by
  have hAnd : (id &&& 15) = id % 16 := by simpa using Nat.and_two_pow_sub_one_eq_mod id 4
  have hShr : (id >>> 4) = id / 16 := by simpa using Nat.shiftRight_eq_div_pow id 4
  rw [hAnd, hShr, fastModifyAux_eq_modifyAux]
  have hk : id % 16 < 16 := Nat.mod_lt id (by decide)
  cases t with
  | empty =>
    change childAt r (Trie4.setChild (id % 16) (Trie4.modifyAux 0 (· + m) 3 (id / 16) .empty)
      .empty .empty .empty .empty .empty .empty .empty .empty
      .empty .empty .empty .empty .empty .empty .empty .empty) = _
    rw [childAt_setChild_aux hr hk, getChild_all_empty hr]; rfl
  | leaf _ =>
    change childAt r (Trie4.setChild (id % 16) (Trie4.modifyAux 0 (· + m) 3 (id / 16) .empty)
      .empty .empty .empty .empty .empty .empty .empty .empty
      .empty .empty .empty .empty .empty .empty .empty .empty) = _
    rw [childAt_setChild_aux hr hk, getChild_all_empty hr]; rfl
  | node c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 =>
    change childAt r (Trie4.setChild (id % 16) (Trie4.modifyAux 0 (· + m) 3 (id / 16)
      (Trie4.getChild (id % 16) c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15))
      c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15) = _
    rw [childAt_setChild_aux hr hk]
    by_cases hEq : id % 16 = r
    · subst hEq; simp [childAt]
    · have hBeq : Nat.beq (id % 16) r = false := by
        cases hb : Nat.beq (id % 16) r
        · rfl
        · exact (hEq (Nat.beq_eq.mp hb)).elim
      simp [hBeq, childAt]

private lemma childAt_addLoadIds {r : ℕ} (hr : r < 16) (m : ℕ) :
    ∀ (ids : List ℕ) (t : Trie4 ℕ),
      childAt r (addLoadIds m t ids) = addBucketIds r m (childAt r t) ids
  | [], _ => rfl
  | id :: ids, t => by
    have ih := childAt_addLoadIds hr m ids (t.modify 0 id (· + m))
    rw [childAt_modify hr t id m] at ih
    exact ih

private lemma childAt_accCycleLoads {r : ℕ} (hr : r < 16) :
    ∀ (cycles : List (ℕ × List ℕ)) (t : Trie4 ℕ),
      childAt r (accCycleLoads cycles t) = accBucketCycles r cycles (childAt r t)
  | [], _ => rfl
  | p :: cs, t => by
    have ih := childAt_accCycleLoads hr cs (addLoadIds p.1 t p.2)
    rw [childAt_addLoadIds hr p.1 p.2 t] at ih
    exact ih

private lemma checkLoadsLe_of_buckets {M S : ℕ} (t : Trie4 ℕ)
    (h : ∀ r < 16, allLeAux M 3 (childAt r t) = true) :
    checkLoadsLe M S t = true := by
  cases t with
  | empty => rfl
  | leaf _ => rfl
  | node t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 =>
    have h0 : allLeAux M 3 t0 = true := h 0 (by decide)
    have h1 : allLeAux M 3 t1 = true := h 1 (by decide)
    have h2 : allLeAux M 3 t2 = true := h 2 (by decide)
    have h3 : allLeAux M 3 t3 = true := h 3 (by decide)
    have h4 : allLeAux M 3 t4 = true := h 4 (by decide)
    have h5 : allLeAux M 3 t5 = true := h 5 (by decide)
    have h6 : allLeAux M 3 t6 = true := h 6 (by decide)
    have h7 : allLeAux M 3 t7 = true := h 7 (by decide)
    have h8 : allLeAux M 3 t8 = true := h 8 (by decide)
    have h9 : allLeAux M 3 t9 = true := h 9 (by decide)
    have h10 : allLeAux M 3 t10 = true := h 10 (by decide)
    have h11 : allLeAux M 3 t11 = true := h 11 (by decide)
    have h12 : allLeAux M 3 t12 = true := h 12 (by decide)
    have h13 : allLeAux M 3 t13 = true := h 13 (by decide)
    have h14 : allLeAux M 3 t14 = true := h 14 (by decide)
    have h15 : allLeAux M 3 t15 = true := h 15 (by decide)
    simp [checkLoadsLe, allLeAux, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

private lemma checkLoadsLe_of_16_buckets (cycles : List (ℕ × List ℕ))
    (h0 : allLeAux 256 3 (accBucketCycles 0 cycles .empty) = true)
    (h1 : allLeAux 256 3 (accBucketCycles 1 cycles .empty) = true)
    (h2 : allLeAux 256 3 (accBucketCycles 2 cycles .empty) = true)
    (h3 : allLeAux 256 3 (accBucketCycles 3 cycles .empty) = true)
    (h4 : allLeAux 256 3 (accBucketCycles 4 cycles .empty) = true)
    (h5 : allLeAux 256 3 (accBucketCycles 5 cycles .empty) = true)
    (h6 : allLeAux 256 3 (accBucketCycles 6 cycles .empty) = true)
    (h7 : allLeAux 256 3 (accBucketCycles 7 cycles .empty) = true)
    (h8 : allLeAux 256 3 (accBucketCycles 8 cycles .empty) = true)
    (h9 : allLeAux 256 3 (accBucketCycles 9 cycles .empty) = true)
    (h10 : allLeAux 256 3 (accBucketCycles 10 cycles .empty) = true)
    (h11 : allLeAux 256 3 (accBucketCycles 11 cycles .empty) = true)
    (h12 : allLeAux 256 3 (accBucketCycles 12 cycles .empty) = true)
    (h13 : allLeAux 256 3 (accBucketCycles 13 cycles .empty) = true)
    (h14 : allLeAux 256 3 (accBucketCycles 14 cycles .empty) = true)
    (h15 : allLeAux 256 3 (accBucketCycles 15 cycles .empty) = true) :
    checkLoadsLe 256 12870 (accCycleLoads cycles Trie4.empty) = true := by
  refine checkLoadsLe_of_buckets _ (fun r hr => ?_)
  rw [childAt_accCycleLoads hr cycles Trie4.empty]
  change allLeAux 256 3 (accBucketCycles r cycles .empty) = true
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨
    r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15

private lemma c11Bucket0_le : allLeAux 256 3 (accBucketCycles 0 c11Cycles .empty) = true := by decide +kernel
private lemma c11Bucket1_le : allLeAux 256 3 (accBucketCycles 1 c11Cycles .empty) = true := by decide +kernel
private lemma c11Bucket2_le : allLeAux 256 3 (accBucketCycles 2 c11Cycles .empty) = true := by decide +kernel
private lemma c11Bucket3_le : allLeAux 256 3 (accBucketCycles 3 c11Cycles .empty) = true := by decide +kernel
private lemma c11Bucket4_le : allLeAux 256 3 (accBucketCycles 4 c11Cycles .empty) = true := by decide +kernel
private lemma c11Bucket5_le : allLeAux 256 3 (accBucketCycles 5 c11Cycles .empty) = true := by decide +kernel
private lemma c11Bucket6_le : allLeAux 256 3 (accBucketCycles 6 c11Cycles .empty) = true := by decide +kernel
private lemma c11Bucket7_le : allLeAux 256 3 (accBucketCycles 7 c11Cycles .empty) = true := by decide +kernel
private lemma c11Bucket8_le : allLeAux 256 3 (accBucketCycles 8 c11Cycles .empty) = true := by decide +kernel
private lemma c11Bucket9_le : allLeAux 256 3 (accBucketCycles 9 c11Cycles .empty) = true := by decide +kernel
private lemma c11Bucket10_le : allLeAux 256 3 (accBucketCycles 10 c11Cycles .empty) = true := by decide +kernel
private lemma c11Bucket11_le : allLeAux 256 3 (accBucketCycles 11 c11Cycles .empty) = true := by decide +kernel
private lemma c11Bucket12_le : allLeAux 256 3 (accBucketCycles 12 c11Cycles .empty) = true := by decide +kernel
private lemma c11Bucket13_le : allLeAux 256 3 (accBucketCycles 13 c11Cycles .empty) = true := by decide +kernel
private lemma c11Bucket14_le : allLeAux 256 3 (accBucketCycles 14 c11Cycles .empty) = true := by decide +kernel
private lemma c11Bucket15_le : allLeAux 256 3 (accBucketCycles 15 c11Cycles .empty) = true := by decide +kernel

lemma c11Loads_valid :
    checkLoadsLe 256 12870 (accCycleLoads c11Cycles Trie4.empty) = true :=
  checkLoadsLe_of_16_buckets c11Cycles
    c11Bucket0_le c11Bucket1_le c11Bucket2_le c11Bucket3_le
    c11Bucket4_le c11Bucket5_le c11Bucket6_le c11Bucket7_le
    c11Bucket8_le c11Bucket9_le c11Bucket10_le c11Bucket11_le
    c11Bucket12_le c11Bucket13_le c11Bucket14_le c11Bucket15_le

lemma c11Savings_valid :
    256 * 1002 ≤ (c11Cycles.map (fun p => p.1 * (p.2.length - 10))).sum := by
  decide +kernel

/-! ## 2. Shared `Trie4` Lookup Injectivity & Occupation Helpers -/

private lemma trie_get_eq_getElem {pt : Trie4 (List ℕ)} {states : List (List ℕ)}
    (hMatch : checkTrieFast pt 0 states = true) {k : ℕ} (hk : k < states.length) :
    pt.get [] k = states[k] := by
  simpa using checkTrieFast_sound pt 0 states hMatch k hk

private lemma trie_inj_of_matches {S : ℕ} {pt : Trie4 (List ℕ)} {states : List (List ℕ)}
    (hLen : states.length = S) (hNodup : states.Nodup)
    (hMatch : checkTrieFast pt 0 states = true) :
    ∀ {id₁ id₂ : ℕ}, id₁ < S → id₂ < S → pt.get [] id₁ = pt.get [] id₂ → id₁ = id₂ := by
  intro id₁ id₂ h1 h2 hEq
  have hk1 : id₁ < states.length := by omega
  have hk2 : id₂ < states.length := by omega
  rw [trie_get_eq_getElem hMatch hk1, trie_get_eq_getElem hMatch hk2] at hEq
  exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hNodup)
    (a₁ := ⟨id₁, hk1⟩) (a₂ := ⟨id₂, hk2⟩) hEq)

private lemma card_le_occ_of_matches {N S : ℕ} {pt : Trie4 (List ℕ)} {states : List (List ℕ)}
    (hLen : states.length = S)
    (hMatch : checkTrieFast pt 0 states = true)
    (prof : Fin N → List ℕ) (hProfInj : Function.Injective prof)
    (hProfMem : ∀ v : Fin N, prof v ∈ states) :
    N ≤ ((Finset.range S).filter (fun id => ∃ v : Fin N, pt.get [] id = prof v)).card := by
  classical
  have hEx : ∀ v : Fin N, ∃ id < S, pt.get [] id = prof v := by
    intro v
    rcases List.mem_iff_getElem.mp (hProfMem v) with ⟨id, hid, hEq⟩
    exact ⟨id, by omega, (trie_get_eq_getElem hMatch hid).trans hEq⟩
  let idxOf : Fin N → ℕ := fun v => (hEx v).choose
  have hCard : (Finset.univ : Finset (Fin N)).card ≤
      ((Finset.range S).filter (fun id => ∃ v : Fin N, pt.get [] id = prof v)).card := by
    refine Finset.card_le_card_of_injOn idxOf ?_ ?_
    · intro v _
      have hSpec := (hEx v).choose_spec
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hSpec.1, ⟨v, hSpec.2⟩⟩
    · intro v₁ _ v₂ _ hEq
      have h1 := (hEx v₁).choose_spec.2
      have h2 := (hEx v₂).choose_spec.2
      change pt.get [] (idxOf v₁) = prof v₁ at h1
      change pt.get [] (idxOf v₂) = prof v₂ at h2
      rw [hEq] at h1
      exact hProfInj (h1.symm.trans h2)
  simpa using hCard

/-! ## 3. Balanced Class Bound: `C_11 ≤ 11,868` -/

private lemma c11States_len : c11States.length = 12870 := by
  decide +kernel

private lemma balanced_11_of_cert
    (pt : Trie4 (List ℕ)) (cycles : List (ℕ × List ℕ))
    (hMatch : checkTrieFast pt 0 c11States = true)
    (hCyc : cycles.all (fun p => validCycleIds 12870 pt p.2) = true)
    (hLoad : checkLoadsLe 256 12870 (accCycleLoads cycles Trie4.empty) = true)
    (hSav : 256 * 1002 ≤ (cycles.map (fun p => p.1 * (p.2.length - 10))).sum)
    {N : ℕ} {cfg : OrderedPlanarConfig N}
    (hAvoid : AvoidsCapCupGon 11 10 10 cfg) :
    N ≤ 11868 := by
  have hn5 : 5 ≤ 11 := by decide
  obtain ⟨hBdsFull, hCapG, hCupG⟩ := balanced_aLabQ_bLab_props (n := 11) hn5 hAvoid
  obtain ⟨hProfAntitone, hStep⟩ := balancedProfile_mem_and_step cfg hn5 hAvoid
  let prof : Fin N → List ℕ := fun v => listOfProfile (balancedProfile cfg hn5 hAvoid v)
  have hProfInj : Function.Injective prof :=
    listOfProfile_inj.comp (balancedAdmissibleSystem hn5 hAvoid).prof_injective
  have hProfMem : ∀ v : Fin N, prof v ∈ c11States := by
    intro v
    have h1 := listOfProfile_mem_genAntitoneAux (hProfAntitone v)
    change prof v ∈ genAntitoneAux 8 8 at h1
    exact h1
  have hProfLen : ∀ v : Fin N, (prof v).length = 8 := by
    intro v; simp [prof, listOfProfile]
  have hAvoid11 : ∀ f : Fin 11 → Point,
      (∀ j : Fin 11, f j ∈ Finset.univ.image cfg.pts) →
      InConvexPosition (Finset.univ.image f) →
      (Finset.univ.image f).card = 11 → False := by
    intro f hf hConv hCard
    exact hAvoid.2.2 ⟨Finset.univ.image f, by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      simpa [OrderedPlanarConfig.pointFinset] using hf j, hCard, hConv⟩
  have hProps : (∀ {u v : Fin N}, u < v →
        1 ≤ aLabQ cfg 11 u v ∧ 1 ≤ bLab cfg u v ∧ bLab cfg u v ≤ 8) ∧
      (∀ {t u v : Fin N}, cfg.CapTriple t u v → aLabQ cfg 11 t u < aLabQ cfg 11 u v) ∧
      (∀ {t u v : Fin N}, cfg.CupTriple t u v → bLab cfg t u < bLab cfg u v) :=
    ⟨fun huv => ⟨(hBdsFull huv).1, (hBdsFull huv).2.2.1, (hBdsFull huv).2.2.2⟩, hCapG, hCupG⟩
  have hStepDiff : ∀ {u v : Fin N} (huv : u < v),
      (prof u)[bLab cfg u v - 1]'(by have := (hProps.1 huv).2; rw [hProfLen u]; omega) <
        aLabQ cfg 11 u v ∧
      aLabQ cfg 11 u v ≤
        (prof v)[bLab cfg u v - 1]'(by have := (hProps.1 huv).2; rw [hProfLen v]; omega) := by
    intro u v huv
    have hs := hStep huv
    have hb : bLab cfg u v - 1 < 8 := by have := (hProps.1 huv).2; omega
    simpa [prof, listOfProfile, hb] using hs
  let occ := (Finset.range 12870).filter (fun id => ∃ v : Fin N, pt.get [] id = prof v)
  have hNLeOcc : N ≤ occ.card :=
    card_le_occ_of_matches c11States_len hMatch prof hProfInj hProfMem
  have hOccLe : occ.card ≤ 12870 - 1002 :=
    dual_lp_cycles_bound (S := 12870) (M := 256) (K := 1002) (by decide) (by decide)
      cfg hAvoid11 (aLabQ cfg 11) (bLab cfg) hProps prof hProfLen hStepDiff
      pt (trie_inj_of_matches c11States_len (nodup_genAntitoneAux 8 8) hMatch)
      occ (Finset.filter_subset _ _) (fun _ hid => (Finset.mem_filter.mp hid).2)
      cycles hCyc hLoad hSav
  exact le_trans hNLeOcc hOccLe

theorem balanced_11_le_11868 {N : ℕ} {cfg : OrderedPlanarConfig N}
    (hAvoid : AvoidsCapCupGon 11 10 10 cfg) :
    N ≤ 11868 :=
  balanced_11_of_cert c11Trie c11Cycles c11Trie_matches
    c11Cycles_valid c11Loads_valid c11Savings_valid hAvoid

/-! ## 4. Residual Class Bound: `D_11 ≤ 8,122` -/

private lemma d11States_len : d11States.length = 8437 := by
  decide +kernel

private lemma residual_11_of_cert
    (pt : Trie4 (List ℕ)) (cycles : List (ℕ × List ℕ))
    (blocks : List (ℕ × List (List ℕ) × List ℕ))
    (hMatch : checkTrieFast pt 0 d11States = true)
    (hCyc : cycles.all (fun p => validCycleIds 8437 pt p.2) = true)
    (hBlk : blocks.all (validBlockEntry11 8437 pt) = true)
    (hLoad : checkLoadsLe 256 8437 (accBlockLoads blocks (accCycleLoads cycles Trie4.empty)) = true)
    (hSav : 256 * 315 ≤
      (cycles.map (fun p => p.1 * (p.2.length - 10))).sum +
      (blocks.map (fun b => b.1 * 9)).sum)
    {N : ℕ} {cfg : OrderedPlanarConfig N}
    (hAvoid : AvoidsResidualJunction 11 cfg) :
    N ≤ 8122 := by
  have hn6 : 6 ≤ 11 := by decide
  obtain ⟨hBdsFull, hCapG, hCupG⟩ := aLab_bLab_props (n := 11) hn6 hAvoid
  obtain ⟨hResMem, hStep⟩ := residualProfile_mem_and_step cfg hn6 hAvoid
  let prof : Fin N → List ℕ :=
    fun v => listOfProfile (residualProfile cfg hn6 hAvoid v)
  have hProfInj : Function.Injective prof :=
    listOfProfile_inj.comp (residualProfile_injective cfg hn6 hAvoid)
  have hProfMem : ∀ v : Fin N, prof v ∈ d11States := by
    intro v
    have hm := hResMem v
    have hPos : 0 < 11 - 2 := by decide
    simp only [allowedResidualProfiles, hPos, ↓reduceDIte, Finset.mem_filter] at hm
    have hGen := listOfProfile_mem_genAntitoneAux hm.1
    change prof v ∈ genAntitoneAux 7 9 at hGen
    refine List.mem_filter.mpr ⟨hGen, ?_⟩
    have hGetD : (prof v).getD 8 0 =
        (residualProfile cfg hn6 hAvoid v ⟨8, by decide⟩).1 := by
      simp [prof, listOfProfile]
    rw [hGetD]
    exact bne_iff_ne.mpr hm.2
  have hProfLen : ∀ v : Fin N, (prof v).length = 9 := by
    intro v; simp [prof, listOfProfile]
  have hProps : (∀ {u v : Fin N}, u < v →
        1 ≤ aLab cfg 11 u v ∧ 1 ≤ bLab cfg u v ∧ bLab cfg u v ≤ 9) ∧
      (∀ {t u v : Fin N}, cfg.CapTriple t u v → aLab cfg 11 t u < aLab cfg 11 u v) ∧
      (∀ {t u v : Fin N}, cfg.CupTriple t u v → bLab cfg t u < bLab cfg u v) :=
    ⟨fun huv => ⟨(hBdsFull huv).1, (hBdsFull huv).2.2.1, (hBdsFull huv).2.2.2.1⟩, hCapG, hCupG⟩
  have hStepDiff : ∀ {u v : Fin N} (huv : u < v),
      (prof u)[bLab cfg u v - 1]'(by have := (hProps.1 huv).2; rw [hProfLen u]; omega) <
        aLab cfg 11 u v ∧
      aLab cfg 11 u v ≤
        (prof v)[bLab cfg u v - 1]'(by have := (hProps.1 huv).2; rw [hProfLen v]; omega) := by
    intro u v huv
    have hs := hStep huv
    have hb : bLab cfg u v - 1 < 9 := by have := (hProps.1 huv).2; omega
    simpa [prof, listOfProfile, hb] using hs
  let occ := (Finset.range 8437).filter (fun id => ∃ v : Fin N, pt.get [] id = prof v)
  have hNLeOcc : N ≤ occ.card :=
    card_le_occ_of_matches d11States_len hMatch prof hProfInj hProfMem
  have hOccLe : occ.card ≤ 8437 - 315 :=
    dual_lp_cycles_and_blocks_bound (S := 8437) (M := 256) (K := 315) (by decide) (by decide)
      cfg hAvoid (aLab cfg 11) (bLab cfg) hProps prof rfl hProfLen hStepDiff
      pt (trie_inj_of_matches d11States_len ((nodup_genAntitoneAux 9 7).filter _) hMatch)
      occ (Finset.filter_subset _ _) (fun _ hid => (Finset.mem_filter.mp hid).2)
      cycles blocks hCyc hBlk hLoad hSav
  exact le_trans hNLeOcc hOccLe

theorem residual_11_le_8122 {N : ℕ} {cfg : OrderedPlanarConfig N}
    (hAvoid : AvoidsResidualJunction 11 cfg) :
    N ≤ 8122 :=
  residual_11_of_cert d11Trie d11Cycles d11Blocks d11Trie_matches
    d11Cycles_valid d11Blocks_valid d11Loads_valid d11Savings_valid hAvoid

/-! ## 5. Main Hendecagon Upper Bound: `ES(11) ≤ 19,992` -/

/-- **Explicit Hendecagon Upper Bound (`ES(11) ≤ 19,992`)**:
every general-position set of `19,992` points in `ℝ²` contains `11` points in convex position
(improving `20,409` by `417` points and Nassajian Mojarrad & Vlachos 2016's `21,309` by `1,317`
points, breaking the `20,000` threshold in pure Lean 4 kernel). -/
theorem erdos_szekeres_11_le_19992 : ErdosSzekeresForcing 11 19992 := by
  have hC : ∀ cfg : OrderedPlanarConfig (11868 + 1), ¬ AvoidsCapCupGon 11 (11 - 1) (11 - 1) cfg := by
    intro cfg hAv
    have := balanced_11_le_11868 hAv
    omega
  have hD : ∀ cfg : OrderedPlanarConfig (8122 + 1), ¬ AvoidsResidualJunction 11 cfg := by
    intro cfg hAv
    have := residual_11_le_8122 hAv
    omega
  exact erdos_szekeres_le_balanced_add_residual_add_two (n := 11) (C := 11868) (D := 8122)
    (by decide) hC hD

end TruthMines.Results.PlanarHappyEndingProblem
