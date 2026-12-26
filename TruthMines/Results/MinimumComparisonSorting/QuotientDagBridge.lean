module

public import TruthMines.Results.MinimumComparisonSorting.StrideChainDilation
public import TruthMines.Results.MinimumComparisonSorting.QuotientDagSoundness

/-!
# Soundness Bridge for the Pure-Kernel Quotient-DAG Batch-Insertion Verifier

This module proves the complete pure-kernel soundness theorem `verifyQuotientDag_sound`:
whenever `verifyRange dag 0 numNodes = true` and
`verifyRootOfDag dag numNodes rootIdx packedRootMorph m k d = true`,
unordered `k`-element batch insertion into a sorted `m`-element chain is achievable in at most
`d` worst-case comparisons (`BatchInsertable m k d`).
-/

@[expose] public section

namespace TruthMines.MinimumComparisonSorting

private lemma ite_pos {α : Type} {c : Prop} [Decidable c] (hc : c) {a b : α} :
    (if c then a else b) = a := by
  split_ifs; rfl

private lemma ite_neg {α : Type} {c : Prop} [Decidable c] (hnc : ¬ c) {a b : α} :
    (if c then a else b) = b := by
  split_ifs; rfl

/-! ## Kernel Primitive Equivalences, Five-Slot Tuples, and 5-Bit Masks -/

@[simp] lemma nat_add_def (a b : ℕ) : Nat.add a b = a + b := rfl
@[simp] lemma nat_sub_def (a b : ℕ) : Nat.sub a b = a - b := rfl
@[simp] lemma nat_mul_def (a b : ℕ) : Nat.mul a b = a * b := rfl
@[simp] lemma nat_div_def (a b : ℕ) : Nat.div a b = a / b := rfl
@[simp] lemma nat_mod_def (a b : ℕ) : Nat.mod a b = a % b := rfl

lemma nat_ble_iff {a b : ℕ} : Nat.ble a b = true ↔ a ≤ b :=
  Iff.of_eq Nat.ble_eq

lemma nat_ble_false_iff {a b : ℕ} : Nat.ble a b = false ↔ b < a := by
  rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]
  omega

lemma nat_beq_iff {a b : ℕ} : Nat.beq a b = true ↔ a = b :=
  Iff.of_eq Nat.beq_eq

lemma nat_beq_false_iff {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
  rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]

lemma natMin_eq (a b : ℕ) : natMin a b = min a b := by
  unfold natMin
  by_cases h : Nat.ble a b = true
  · simp [h, nat_ble_iff.mp h]
  · have hf : Nat.ble a b = false := Bool.eq_false_iff.mpr h
    have hgt : b < a := nat_ble_false_iff.mp hf
    simp [hf, Nat.min_eq_right (le_of_lt hgt)]

lemma natMax_eq (a b : ℕ) : natMax a b = max a b := by
  unfold natMax
  by_cases h : Nat.ble a b = true
  · simp [h, nat_ble_iff.mp h]
  · have hf : Nat.ble a b = false := Bool.eq_false_iff.mpr h
    have hgt : b < a := nat_ble_false_iff.mp hf
    simp [hf, Nat.max_eq_left (le_of_lt hgt)]

lemma forallLt_iff (n : ℕ) (f : ℕ → Bool) :
    forallLt n f = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [forallLt]
  | succ m ih =>
      simp only [forallLt, Bool.and_eq_true, ih]
      constructor
      · rintro ⟨h1, h2⟩ i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact h1 i hlt
        · exact h2
      · intro h
        exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h m (Nat.lt_succ_self m)⟩

lemma ceilLogFuel_spec (fuel : ℕ) :
    ∀ (powVal acc len : ℕ), powVal = 2 ^ acc → len ≤ powVal * 2 ^ fuel →
      len ≤ 2 ^ ceilLogFuel fuel powVal acc len := by
  induction fuel with
  | zero =>
      intro powVal acc len hPow hBound
      simp only [ceilLogFuel, Nat.pow_zero, Nat.mul_one] at hBound ⊢
      omega
  | succ f ih =>
      intro powVal acc len hPow hBound
      unfold ceilLogFuel
      by_cases hLe : Nat.ble len powVal = true
      · simp only [hLe, ↓reduceIte]
        have h1 := nat_ble_iff.mp hLe
        omega
      · have hFalse : Nat.ble len powVal = false := Bool.eq_false_iff.mpr hLe
        simp only [hFalse, Bool.false_eq_true, ↓reduceIte]
        apply ih (Nat.mul powVal 2) (Nat.succ acc) len
        · change powVal * 2 = 2 ^ (acc + 1)
          rw [hPow, Nat.pow_succ]
        · change len ≤ (powVal * 2) * 2 ^ f
          have hMul : (powVal * 2) * 2 ^ f = powVal * 2 ^ (f + 1) := by
            rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ f)]
          rw [hMul]
          exact hBound

lemma le_two_pow_fastCeilLog {span : ℕ} (h : span ≤ 256) :
    span ≤ 2 ^ fastCeilLog span :=
  ceilLogFuel_spec 8 1 0 span rfl (by omega)

@[simp] lemma Tuple5.get_zero (i : ℕ) : Tuple5.zero.get i = 0 := by
  rcases i with _ | _ | _ | _ | _ <;> rfl

lemma Tuple5.get_set (t : Tuple5) {idx j : ℕ} (val : ℕ) (hIdx : idx < 5) (hJ : j < 5) :
    (t.set idx val).get j = if j = idx then val else t.get j := by
  cases t
  rcases idx with _ | _ | _ | _ | _ | idx
  · rcases j with _ | _ | _ | _ | _ <;> rfl
  · rcases j with _ | _ | _ | _ | _ <;> rfl
  · rcases j with _ | _ | _ | _ | _ <;> rfl
  · rcases j with _ | _ | _ | _ | _ <;> rfl
  · rcases j with _ | _ | _ | _ | _ | j
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · omega
  · omega

lemma hasBit_iff (mask idx : ℕ) :
    hasBit mask idx = true ↔ (mask / powTwo5 idx) % 2 = 1 := by
  unfold hasBit
  simp only [nat_div_def, nat_mod_def, nat_beq_iff]

@[simp] lemma hasBit_zero (idx : ℕ) : hasBit 0 idx = false := by
  unfold hasBit
  simp only [nat_div_def, nat_mod_def, Nat.zero_div, Nat.zero_mod]
  rfl

lemma hasBit_mod32 (m : ℕ) {b : ℕ} (hB : b < 5) :
    hasBit m b = hasBit (m % 32) b := by
  have hFactor : ∃ k : ℕ, 32 = powTwo5 b * (2 * k) ∧ 0 < powTwo5 b := by
    rcases b with _ | _ | _ | _ | _ | b
    · exact ⟨16, rfl, by decide⟩
    · exact ⟨8, rfl, by decide⟩
    · exact ⟨4, rfl, by decide⟩
    · exact ⟨2, rfl, by decide⟩
    · exact ⟨1, rfl, by decide⟩
    · omega
  rcases hFactor with ⟨k, h32, hPos⟩
  have hDecomp : m = powTwo5 b * (2 * (k * (m / 32))) + m % 32 := by
    have hDiv := (Nat.div_add_mod m 32).symm
    have hMul : 32 * (m / 32) = powTwo5 b * (2 * (k * (m / 32))) := by
      rw [h32]
      simp only [Nat.mul_assoc]
    omega
  have hDivEq : m / powTwo5 b = 2 * (k * (m / 32)) + (m % 32) / powTwo5 b := by
    conv_lhs => rw [hDecomp]
    exact Nat.mul_add_div hPos (2 * (k * (m / 32))) (m % 32)
  have hModEq : (m / powTwo5 b) % 2 = ((m % 32) / powTwo5 b) % 2 := by
    rw [hDivEq, Nat.mul_add_mod]
  rw [Bool.eq_iff_iff, hasBit_iff, hasBit_iff, hModEq]

lemma hasBit_setBit_fin :
    ∀ (r : Fin 32) (i j : Fin 5),
      hasBit (setBit r.val i.val) j.val = (hasBit r.val j.val || decide (j.val = i.val)) := by
  decide

lemma hasBit_setBit (mask : ℕ) {idx b : ℕ} (hIdx : idx < 5) (hB : b < 5) :
    hasBit (setBit mask idx) b = (hasBit mask b || decide (b = idx)) := by
  have hSetMod : hasBit (setBit mask idx) b = hasBit (setBit (mask % 32) idx) b := by
    unfold setBit
    rw [← hasBit_mod32 mask hIdx]
    split_ifs
    · exact hasBit_mod32 mask hB
    · simp only [nat_add_def]
      rw [hasBit_mod32 (mask + powTwo5 idx) hB, hasBit_mod32 (mask % 32 + powTwo5 idx) hB]
      congr 1
      conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [hSetMod, hasBit_mod32 mask hB]
  exact hasBit_setBit_fin ⟨mask % 32, Nat.mod_lt mask (by omega)⟩ ⟨idx, hIdx⟩ ⟨b, hB⟩

lemma bitOrTerm_eq (mA mB i : ℕ) :
    bitOrTerm mA mB (powTwo5 i) = if (hasBit mA i || hasBit mB i) then powTwo5 i else 0 := by
  unfold bitOrTerm hasBit
  cases Nat.beq (Nat.mod (Nat.div mA (powTwo5 i)) 2) 1 <;>
    cases Nat.beq (Nat.mod (Nat.div mB (powTwo5 i)) 2) 1 <;> rfl

lemma hasBit_orMask5 (mA mB : ℕ) {b : ℕ} (hB : b < 5) :
    hasBit (orMask5 mA mB) b = (hasBit mA b || hasBit mB b) := by
  have h0 : bitOrTerm mA mB 1 = if (hasBit mA 0 || hasBit mB 0) then 1 else 0 :=
    bitOrTerm_eq mA mB 0
  have h1 : bitOrTerm mA mB 2 = if (hasBit mA 1 || hasBit mB 1) then 2 else 0 :=
    bitOrTerm_eq mA mB 1
  have h2 : bitOrTerm mA mB 4 = if (hasBit mA 2 || hasBit mB 2) then 4 else 0 :=
    bitOrTerm_eq mA mB 2
  have h3 : bitOrTerm mA mB 8 = if (hasBit mA 3 || hasBit mB 3) then 8 else 0 :=
    bitOrTerm_eq mA mB 3
  have h4 : bitOrTerm mA mB 16 = if (hasBit mA 4 || hasBit mB 4) then 16 else 0 :=
    bitOrTerm_eq mA mB 4
  unfold orMask5
  rw [h0, h1, h2, h3, h4]
  rcases b with _ | _ | _ | _ | _ | b
  · generalize (hasBit mA 0 || hasBit mB 0) = z0
    generalize (hasBit mA 1 || hasBit mB 1) = z1
    generalize (hasBit mA 2 || hasBit mB 2) = z2
    generalize (hasBit mA 3 || hasBit mB 3) = z3
    generalize (hasBit mA 4 || hasBit mB 4) = z4
    cases z0 <;> cases z1 <;> cases z2 <;> cases z3 <;> cases z4 <;> rfl
  · generalize (hasBit mA 0 || hasBit mB 0) = z0
    generalize (hasBit mA 1 || hasBit mB 1) = z1
    generalize (hasBit mA 2 || hasBit mB 2) = z2
    generalize (hasBit mA 3 || hasBit mB 3) = z3
    generalize (hasBit mA 4 || hasBit mB 4) = z4
    cases z0 <;> cases z1 <;> cases z2 <;> cases z3 <;> cases z4 <;> rfl
  · generalize (hasBit mA 0 || hasBit mB 0) = z0
    generalize (hasBit mA 1 || hasBit mB 1) = z1
    generalize (hasBit mA 2 || hasBit mB 2) = z2
    generalize (hasBit mA 3 || hasBit mB 3) = z3
    generalize (hasBit mA 4 || hasBit mB 4) = z4
    cases z0 <;> cases z1 <;> cases z2 <;> cases z3 <;> cases z4 <;> rfl
  · generalize (hasBit mA 0 || hasBit mB 0) = z0
    generalize (hasBit mA 1 || hasBit mB 1) = z1
    generalize (hasBit mA 2 || hasBit mB 2) = z2
    generalize (hasBit mA 3 || hasBit mB 3) = z3
    generalize (hasBit mA 4 || hasBit mB 4) = z4
    cases z0 <;> cases z1 <;> cases z2 <;> cases z3 <;> cases z4 <;> rfl
  · generalize (hasBit mA 0 || hasBit mB 0) = z0
    generalize (hasBit mA 1 || hasBit mB 1) = z1
    generalize (hasBit mA 2 || hasBit mB 2) = z2
    generalize (hasBit mA 3 || hasBit mB 3) = z3
    generalize (hasBit mA 4 || hasBit mB 4) = z4
    cases z0 <;> cases z1 <;> cases z2 <;> cases z3 <;> cases z4 <;> rfl
  · omega

theorem verifyRange_append {dag : StaticTrie} {s a b : ℕ}
    (ha : verifyRange dag s a = true) (hb : verifyRange dag (s + a) b = true) :
    verifyRange dag s (a + b) = true := by
  induction a generalizing s with
  | zero => simpa [verifyRange] using hb
  | succ a' ih =>
      rw [Nat.succ_add]
      simp only [verifyRange, Bool.and_eq_true] at ha ⊢
      refine ⟨ha.1, ih ha.2 ?_⟩
      have hEq : Nat.succ s + a' = s + (a' + 1) := by omega
      rwa [hEq]

lemma verifyRange_at {dag : StaticTrie} {s cnt idx : ℕ}
    (h : verifyRange dag s cnt = true) (hLo : s ≤ idx) (hHi : idx < s + cnt) :
    verifyNodeAt dag idx = true := by
  induction cnt generalizing s with
  | zero => omega
  | succ cnt' ih =>
      simp only [verifyRange, Bool.and_eq_true] at h
      rcases eq_or_lt_of_le hLo with rfl | hGt
      · exact h.1
      · exact ih h.2 hGt (by omega)

/-! ## Semantic Invariants and PhaseTree Combinators -/

def PhaseTree.mapPayload {n : ℕ} {α β : Type} (f : α → β) : PhaseTree n α → PhaseTree n β
  | .done val => .done (f val)
  | .step i j l r => .step i j (l.mapPayload f) (r.mapPayload f)

@[simp] lemma PhaseTree.depth_mapPayload {n : ℕ} {α β : Type} (f : α → β) (p : PhaseTree n α) :
    (p.mapPayload f).depth = p.depth := by
  induction p with
  | done _ => rfl
  | step _ _ l r ihL ihR => simp [PhaseTree.mapPayload, PhaseTree.depth, ihL, ihR]

@[simp] lemma PhaseTree.eval_mapPayload {n : ℕ} {α β : Type} (f : α → β) (p : PhaseTree n α)
    (v : Fin n → ℤ) :
    (p.mapPayload f).eval v = f (p.eval v) := by
  induction p with
  | done _ => rfl
  | step i j l r ihL ihR =>
      simp only [PhaseTree.mapPayload, PhaseTree.eval]
      split_ifs <;> simp [ihL, ihR]

def PhaseTree.dualize {n : ℕ} {α : Type} : PhaseTree n α → PhaseTree n α
  | .done val => .done val
  | .step i j l r => .step j i l.dualize r.dualize

@[simp] lemma PhaseTree.depth_dualize {n : ℕ} {α : Type} (p : PhaseTree n α) :
    p.dualize.depth = p.depth := by
  induction p with
  | done _ => rfl
  | step _ _ l r ihL ihR => simp [PhaseTree.dualize, PhaseTree.depth, ihL, ihR]

lemma PhaseTree.eval_dualize {n : ℕ} {α : Type} (p : PhaseTree n α) (v : Fin n → ℤ) :
    p.dualize.eval v = p.eval (fun u => - v u) := by
  induction p with
  | done _ => rfl
  | step i j l r ihL ihR =>
      simp only [PhaseTree.dualize, PhaseTree.eval]
      split_ifs with h1 h2 h2
      · exact ihL
      · omega
      · omega
      · exact ihR

lemma PhaseTree.depth_toCompTree_leaf {n : ℕ} {α : Type} (p : PhaseTree n α)
    (f : α → List (Fin n)) :
    (p.mapPayload (fun a => CompTree.leaf (f a))).toCompTree.depth = p.depth := by
  induction p with
  | done _ => rfl
  | step _ _ l r ihL ihR =>
      simp [PhaseTree.mapPayload, PhaseTree.toCompTree, CompTree.depth, PhaseTree.depth, ihL, ihR]

def BoundsInRange (st : DagState) : Prop :=
  st.numIns ≤ 5 ∧
  ∀ i < st.numIns, st.loBound.get i ≤ st.chainLen ∧ st.hiBound.get i ≤ st.chainLen

structure ValidCtx {N M K : ℕ} (v : Fin N → ℤ) (c : Fin M → Fin N) (x : Fin K → Fin N) : Prop where
  injV : Function.Injective v
  chainMono : ∀ p q : Fin M, p < q → v (c p) < v (c q)
  injX : Function.Injective x
  disjCX : ∀ (q : Fin M) (a : Fin K), c q ≠ x a

structure SemHolds {N M K : ℕ} (v : Fin N → ℤ) (c : Fin M → Fin N) (x : Fin K → Fin N)
    (st : DagState) : Prop where
  numIns_eq : st.numIns = K
  chainLen_eq : st.chainLen = M
  k_le : K ≤ 5
  lo_sound : ∀ (a : Fin K) (q : Fin M), q.val < st.loBound.get a.val → v (c q) < v (x a)
  hi_sound : ∀ (a : Fin K) (q : Fin M), st.hiBound.get a.val ≤ q.val → v (x a) < v (c q)
  ord_sound : ∀ a b : Fin K, hasBit (st.ordMask.get a.val) b.val = true → v (x a) < v (x b)

structure ValidOutcome {N M K : ℕ} (v : Fin N → ℤ) (c : Fin M → Fin N) (x : Fin K → Fin N)
    (out : (Fin K → ℕ) × List (Fin K)) : Prop where
  slot_le : ∀ a : Fin K, out.1 a ≤ M
  slot_lt : ∀ (a : Fin K) (q : Fin M), q.val < out.1 a → v (c q) < v (x a)
  slot_ge : ∀ (a : Fin K) (q : Fin M), out.1 a ≤ q.val → v (x a) < v (c q)
  ord_len : out.2.length = K
  ord_pair : out.2.Pairwise (fun a b => v (x a) < v (x b))

lemma ValidOutcome.ord_mem {N M K : ℕ} {v : Fin N → ℤ} {c : Fin M → Fin N} {x : Fin K → Fin N}
    {out : (Fin K → ℕ) × List (Fin K)} (h : ValidOutcome v c x out) (a : Fin K) :
    a ∈ out.2 := by
  have hPerm : out.2.Perm (List.finRange K) :=
    perm_finRange_of_length_and_pairwise (v := v ∘ x) h.ord_len h.ord_pair
  exact hPerm.mem_iff.mpr (List.mem_finRange a)

def CertifiedState (st : DagState) (bud : ℕ) : Prop :=
  BoundsInRange st ∧
  ∀ (N : ℕ) (c : Fin st.chainLen → Fin N) (x : Fin st.numIns → Fin N),
    ∃ p : PhaseTree N ((Fin st.numIns → ℕ) × List (Fin st.numIns)),
      p.depth ≤ bud ∧
      ∀ v : Fin N → ℤ, ValidCtx v c x → SemHolds v c x st →
        ValidOutcome v c x (p.eval v)

lemma CertifiedState.mono {st : DagState} {b1 b2 : ℕ} (h : CertifiedState st b1) (hLe : b1 ≤ b2) :
    CertifiedState st b2 := by
  refine ⟨h.1, fun N c x => ?_⟩
  rcases h.2 N c x with ⟨p, hD, hOk⟩
  exact ⟨p, le_trans hD hLe, hOk⟩

/-! ## Closure Soundness (`closePairStep`, `closeOnePass`, `closeTwoPasses`) -/

lemma boundsInRange_of_stateConsistentBool {st : DagState} (hk : st.numIns ≤ 5)
    (h : stateConsistentBool st = true) : BoundsInRange st := by
  refine ⟨hk, fun i hi => ?_⟩
  unfold stateConsistentBool at h
  rw [forallLt_iff] at h
  have hiOk := h i hi
  simp only [Bool.and_eq_true, Bool.not_eq_true', nat_ble_iff] at hiOk
  exact ⟨le_trans hiOk.1.1 hiOk.1.2, hiOk.1.2⟩

lemma stateConsistentBool_true_of_semHolds {N M K : ℕ} {v : Fin N → ℤ} {c : Fin M → Fin N}
    {x : Fin K → Fin N} {st : DagState} (hB : BoundsInRange st) (_hCtx : ValidCtx v c x)
    (hSem : SemHolds v c x st) : stateConsistentBool st = true := by
  unfold stateConsistentBool
  rw [forallLt_iff]
  intro i hi
  rcases hB.2 i hi with ⟨hLoM, hHiM⟩
  let a : Fin K := ⟨i, by rw [← hSem.numIns_eq]; exact hi⟩
  simp only [Bool.and_eq_true, Bool.not_eq_true', nat_ble_iff]
  refine ⟨⟨?_, hHiM⟩, ?_⟩
  · by_contra hNot
    have hLt : st.hiBound.get i < st.loBound.get i := by omega
    have hQ : st.hiBound.get i < M := by rw [← hSem.chainLen_eq]; omega
    let q : Fin M := ⟨st.hiBound.get i, hQ⟩
    have h1 : v (c q) < v (x a) := hSem.lo_sound a q hLt
    have h2 : v (x a) < v (c q) := hSem.hi_sound a q (le_refl _)
    omega
  · by_contra hNot
    have hTrue : hasBit (st.ordMask.get i) i = true := by
      cases hBit : hasBit (st.ordMask.get i) i <;> simp_all
    have hSelf : v (x a) < v (x a) := hSem.ord_sound a a hTrue
    omega

lemma closePairStepRel_preserves (i j : ℕ) (st : DagState) (hi : i < st.numIns)
    (hj : j < st.numIns) (hB : BoundsInRange st) :
    (closePairStepRel i j st).numIns = st.numIns ∧
    (closePairStepRel i j st).chainLen = st.chainLen ∧
    BoundsInRange (closePairStepRel i j st) ∧
    ∀ {N M K : ℕ} {v : Fin N → ℤ} {c : Fin M → Fin N} {x : Fin K → Fin N},
      SemHolds v c x st → SemHolds v c x (closePairStepRel i j st) := by
  rcases st with ⟨ni, cl, lo, hiB, om⟩
  dsimp only [closePairStepRel]
  by_cases hCond : Nat.ble (Nat.succ (hiB.get i)) (lo.get j) = true
  · rw [ite_pos hCond]
    refine ⟨rfl, rfl, ⟨hB.1, hB.2⟩, ?_⟩
    intro N M K v c x hSem
    refine ⟨hSem.numIns_eq, hSem.chainLen_eq, hSem.k_le, hSem.lo_sound, hSem.hi_sound, ?_⟩
    intro a b hBit
    dsimp only at hBit
    have hi5 : i < 5 := lt_of_lt_of_le hi hB.1
    have ha5 : a.val < 5 := lt_of_lt_of_le a.isLt hSem.k_le
    have hb5 : b.val < 5 := lt_of_lt_of_le b.isLt hSem.k_le
    have hj5 : j < 5 := lt_of_lt_of_le hj hB.1
    rw [Tuple5.get_set om _ hi5 ha5] at hBit
    split_ifs at hBit with hEqA
    · rw [hasBit_setBit _ hj5 hb5, Bool.or_eq_true, decide_eq_true_eq] at hBit
      rcases hBit with hOld | hEqB
      · rw [← hEqA] at hOld
        exact hSem.ord_sound a b hOld
      · have hGap : hiB.get i + 1 ≤ lo.get j := nat_ble_iff.mp hCond
        have hLoJ : lo.get j ≤ M := by
          rw [← hSem.chainLen_eq]; exact (hB.2 j hj).1
        let q : Fin M := ⟨hiB.get i, by omega⟩
        have haEq : a = ⟨i, by rw [← hSem.numIns_eq]; exact hi⟩ := Fin.ext hEqA
        have hbEq : b = ⟨j, by rw [← hSem.numIns_eq]; exact hj⟩ := Fin.ext hEqB
        have h1 : v (x a) < v (c q) := by
          rw [haEq]; exact hSem.hi_sound _ q (le_refl _)
        have h2 : v (c q) < v (x b) := by
          rw [hbEq]; exact hSem.lo_sound _ q (by dsimp [q]; omega)
        exact lt_trans h1 h2
    · exact hSem.ord_sound a b hBit
  · rw [ite_neg hCond]
    exact ⟨rfl, rfl, hB, fun h => h⟩

lemma closePairStepProp_preserves (i j : ℕ) (stRel : DagState) (hi : i < stRel.numIns)
    (hj : j < stRel.numIns) (hB : BoundsInRange stRel) :
    (closePairStepProp i j stRel).numIns = stRel.numIns ∧
    (closePairStepProp i j stRel).chainLen = stRel.chainLen ∧
    BoundsInRange (closePairStepProp i j stRel) ∧
    ∀ {N M K : ℕ} {v : Fin N → ℤ} {c : Fin M → Fin N} {x : Fin K → Fin N},
      SemHolds v c x stRel → SemHolds v c x (closePairStepProp i j stRel) := by
  rcases stRel with ⟨ni, cl, lo, hiB, om⟩
  dsimp only [closePairStepProp]
  by_cases hCond : hasBit (om.get i) j = true
  · rw [ite_pos hCond]
    have hi5 : i < 5 := lt_of_lt_of_le hi hB.1
    have hj5 : j < 5 := lt_of_lt_of_le hj hB.1
    refine ⟨rfl, rfl, ?_, ?_⟩
    · refine ⟨hB.1, fun u hu => ?_⟩
      have hu5 : u < 5 := lt_of_lt_of_le hu hB.1
      dsimp only
      rw [Tuple5.get_set lo _ hj5 hu5, Tuple5.get_set hiB _ hi5 hu5, natMax_eq, natMin_eq]
      have hI := hB.2 i hi
      have hJ := hB.2 j hj
      have hU := hB.2 u hu
      dsimp only at hI hJ hU
      split_ifs <;> omega
    · intro N M K v c x hSem
      let fi : Fin K := ⟨i, by rw [← hSem.numIns_eq]; exact hi⟩
      let fj : Fin K := ⟨j, by rw [← hSem.numIns_eq]; exact hj⟩
      have hLtIJ : v (x fi) < v (x fj) := hSem.ord_sound fi fj hCond
      refine ⟨hSem.numIns_eq, hSem.chainLen_eq, hSem.k_le, ?_, ?_, ?_⟩
      · intro a q hq
        dsimp only at hq
        have ha5 : a.val < 5 := lt_of_lt_of_le a.isLt hSem.k_le
        rw [Tuple5.get_set lo _ hj5 ha5, natMax_eq] at hq
        split_ifs at hq with hEqJ
        · have haEq : a = fj := Fin.ext hEqJ
          rw [haEq]
          rcases lt_max_iff.mp hq with hqJ | hqI
          · exact hSem.lo_sound fj q hqJ
          · exact lt_trans (hSem.lo_sound fi q hqI) hLtIJ
        · exact hSem.lo_sound a q hq
      · intro a q hq
        dsimp only at hq
        have ha5 : a.val < 5 := lt_of_lt_of_le a.isLt hSem.k_le
        rw [Tuple5.get_set hiB _ hi5 ha5, natMin_eq] at hq
        split_ifs at hq with hEqI
        · have haEq : a = fi := Fin.ext hEqI
          rw [haEq]
          rcases min_le_iff.mp hq with hqI | hqJ
          · exact hSem.hi_sound fi q hqI
          · exact lt_trans hLtIJ (hSem.hi_sound fj q hqJ)
        · exact hSem.hi_sound a q hq
      · intro a b hBit
        dsimp only at hBit
        have ha5 : a.val < 5 := lt_of_lt_of_le a.isLt hSem.k_le
        have hb5 : b.val < 5 := lt_of_lt_of_le b.isLt hSem.k_le
        rw [Tuple5.get_set om _ hi5 ha5] at hBit
        split_ifs at hBit with hEqI
        · have haEq : a = fi := Fin.ext hEqI
          rw [haEq]
          rw [hasBit_orMask5 _ _ hb5, Bool.or_eq_true] at hBit
          rcases hBit with hIB | hJB
          · exact hSem.ord_sound fi b hIB
          · exact lt_trans hLtIJ (hSem.ord_sound fj b hJB)
        · exact hSem.ord_sound a b hBit
  · rw [ite_neg hCond]
    exact ⟨rfl, rfl, hB, fun h => h⟩

lemma closePairStep_preserves (i j : ℕ) (st : DagState) (hB : BoundsInRange st) :
    (closePairStep i j st).numIns = st.numIns ∧
    (closePairStep i j st).chainLen = st.chainLen ∧
    BoundsInRange (closePairStep i j st) ∧
    ∀ {N M K : ℕ} {v : Fin N → ℤ} {c : Fin M → Fin N} {x : Fin K → Fin N},
      SemHolds v c x st → SemHolds v c x (closePairStep i j st) := by
  dsimp only [closePairStep]
  by_cases hSkip : (Nat.beq i j || !Nat.ble (Nat.succ i) st.numIns ||
      !Nat.ble (Nat.succ j) st.numIns) = true
  · rw [ite_pos hSkip]
    exact ⟨rfl, rfl, hB, fun h => h⟩
  · rw [ite_neg hSkip]
    have hFalse : (Nat.beq i j || !Nat.ble (Nat.succ i) st.numIns ||
        !Nat.ble (Nat.succ j) st.numIns) = false := Bool.eq_false_iff.mpr hSkip
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false', nat_ble_iff] at hFalse
    have hi : i < st.numIns := hFalse.1.2
    have hj : j < st.numIns := hFalse.2
    obtain ⟨hNi1, hCl1, hB1, hS1⟩ := closePairStepRel_preserves i j st hi hj hB
    obtain ⟨hNi2, hCl2, hB2, hS2⟩ :=
      closePairStepProp_preserves i j (closePairStepRel i j st) (by omega) (by omega) hB1
    exact ⟨by omega, by omega, hB2, fun h => hS2 (hS1 h)⟩

lemma sweepCols_preserves (i cols : ℕ) (st : DagState) (hB : BoundsInRange st) :
    (sweepCols i cols st).numIns = st.numIns ∧
    (sweepCols i cols st).chainLen = st.chainLen ∧
    BoundsInRange (sweepCols i cols st) ∧
    ∀ {N M K : ℕ} {v : Fin N → ℤ} {c : Fin M → Fin N} {x : Fin K → Fin N},
      SemHolds v c x st → SemHolds v c x (sweepCols i cols st) := by
  induction cols with
  | zero => exact ⟨rfl, rfl, hB, fun h => h⟩
  | succ col ih =>
      rcases ih with ⟨hNi1, hCl1, hB1, hS1⟩
      obtain ⟨hNi2, hCl2, hB2, hS2⟩ := closePairStep_preserves i col (sweepCols i col st) hB1
      exact ⟨by simp [sweepCols]; omega, by simp [sweepCols]; omega, hB2, fun h => hS2 (hS1 h)⟩

lemma sweepRows_preserves (numCols rows : ℕ) (st : DagState) (hB : BoundsInRange st) :
    (sweepRows numCols rows st).numIns = st.numIns ∧
    (sweepRows numCols rows st).chainLen = st.chainLen ∧
    BoundsInRange (sweepRows numCols rows st) ∧
    ∀ {N M K : ℕ} {v : Fin N → ℤ} {c : Fin M → Fin N} {x : Fin K → Fin N},
      SemHolds v c x st → SemHolds v c x (sweepRows numCols rows st) := by
  induction rows with
  | zero => exact ⟨rfl, rfl, hB, fun h => h⟩
  | succ row ih =>
      rcases ih with ⟨hNi1, hCl1, hB1, hS1⟩
      obtain ⟨hNi2, hCl2, hB2, hS2⟩ :=
        sweepCols_preserves row numCols (sweepRows numCols row st) hB1
      exact ⟨by simp [sweepRows]; omega, by simp [sweepRows]; omega, hB2, fun h => hS2 (hS1 h)⟩

lemma closeOnePass_eq_some_props {raw ch : DagState} (hB : BoundsInRange raw)
    (h : closeOnePass raw = some ch) :
    ch.numIns = raw.numIns ∧ ch.chainLen = raw.chainLen ∧
    BoundsInRange ch ∧ stateConsistentBool ch = true := by
  unfold closeOnePass at h
  by_cases hC0 : stateConsistentBool raw = true
  · simp only [hC0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨hNi, hCl, hBSw, _⟩ := sweepRows_preserves raw.numIns raw.numIns raw hB
    rcases hSw : sweepRows raw.numIns raw.numIns raw with ⟨ni, cl, lo, hiB, om⟩
    rw [hSw] at h hNi hCl hBSw
    dsimp only at h
    by_cases hC1 : stateConsistentBool ⟨ni, cl, lo, hiB, om⟩ = true
    · simp only [hC1, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨hNi, hCl, hBSw, hC1⟩
    · have hf : stateConsistentBool ⟨ni, cl, lo, hiB, om⟩ = false := Bool.eq_false_iff.mpr hC1
      simp [hf] at h
  · have hf : stateConsistentBool raw = false := Bool.eq_false_iff.mpr hC0
    simp [hf] at h

lemma closeOnePass_sound {N M K : ℕ} {v : Fin N → ℤ} {c : Fin M → Fin N} {x : Fin K → Fin N}
    {raw : DagState} (hB : BoundsInRange raw) (hCtx : ValidCtx v c x) (hSem : SemHolds v c x raw) :
    ∃ ch, closeOnePass raw = some ch ∧ SemHolds v c x ch := by
  have hC0 : stateConsistentBool raw = true := stateConsistentBool_true_of_semHolds hB hCtx hSem
  obtain ⟨_, _, hBSw, hSSw⟩ := sweepRows_preserves raw.numIns raw.numIns raw hB
  have hSemSw : SemHolds v c x (sweepRows raw.numIns raw.numIns raw) := hSSw hSem
  have hC1 : stateConsistentBool (sweepRows raw.numIns raw.numIns raw) = true :=
    stateConsistentBool_true_of_semHolds hBSw hCtx hSemSw
  unfold closeOnePass
  simp only [hC0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rcases hSw : sweepRows raw.numIns raw.numIns raw with ⟨ni, cl, lo, hiB, om⟩
  rw [hSw] at hC1 hSemSw
  dsimp only
  simp only [hC1, ↓reduceIte]
  exact ⟨⟨ni, cl, lo, hiB, om⟩, rfl, hSemSw⟩

lemma closeTwoPasses_eq_some_props {raw ch : DagState} (hB : BoundsInRange raw)
    (h : closeTwoPasses raw = some ch) :
    ch.numIns = raw.numIns ∧ ch.chainLen = raw.chainLen ∧
    BoundsInRange ch ∧ stateConsistentBool ch = true := by
  unfold closeTwoPasses at h
  cases h1 : closeOnePass raw with
  | none => simp [h1] at h
  | some mid =>
      simp only [h1] at h
      obtain ⟨hNi1, hCl1, hB1, _⟩ := closeOnePass_eq_some_props hB h1
      obtain ⟨hNi2, hCl2, hB2, hC2⟩ := closeOnePass_eq_some_props hB1 h
      exact ⟨by omega, by omega, hB2, hC2⟩

lemma closeTwoPasses_sound {N M K : ℕ} {v : Fin N → ℤ} {c : Fin M → Fin N} {x : Fin K → Fin N}
    {raw : DagState} (hB : BoundsInRange raw) (hCtx : ValidCtx v c x) (hSem : SemHolds v c x raw) :
    ∃ ch, closeTwoPasses raw = some ch ∧ SemHolds v c x ch := by
  obtain ⟨mid, h1, hSem1⟩ := closeOnePass_sound hB hCtx hSem
  obtain ⟨_, _, hB1, _⟩ := closeOnePass_eq_some_props hB h1
  obtain ⟨ch, h2, hSem2⟩ := closeOnePass_sound hB1 hCtx hSem1
  unfold closeTwoPasses
  rw [h1]
  exact ⟨ch, h2, hSem2⟩

lemma certifiedState_of_closeTwoPasses_some {raw ch : DagState} {cost : ℕ}
    (hB : BoundsInRange raw) (hClose : closeTwoPasses raw = some ch)
    (hCert : CertifiedState ch cost) :
    CertifiedState raw cost := by
  obtain ⟨hNi, hCl, _, _⟩ := closeTwoPasses_eq_some_props hB hClose
  rcases raw with ⟨niR, clR, loR, hiR, omR⟩
  rcases ch with ⟨niC, clC, loC, hiC, omC⟩
  dsimp only at hNi hCl
  subst hNi hCl
  refine ⟨hB, fun N c x => ?_⟩
  rcases hCert.2 N c x with ⟨p, hDepth, hOk⟩
  refine ⟨p, hDepth, fun v hCtx hSemRaw => ?_⟩
  obtain ⟨ch', hClose', hSemCh'⟩ := closeTwoPasses_sound hB hCtx hSemRaw
  rw [hClose] at hClose'
  injection hClose' with hEq
  subst hEq
  exact hOk v hCtx hSemCh'

/-! ## Base Cases: Inconsistent Leaf, Resolved Leaf, and Single-Element Binary Search -/

lemma certifiedState_of_closeTwoPasses_none {raw : DagState}
    (hB : BoundsInRange raw) (hNone : closeTwoPasses raw = none) :
    CertifiedState raw 0 := by
  refine ⟨hB, fun N c x => ?_⟩
  refine ⟨.done (fun _ => 0, List.finRange raw.numIns), le_refl 0, fun v hCtx hSem => ?_⟩
  obtain ⟨ch, hSome, _⟩ := closeTwoPasses_sound hB hCtx hSem
  rw [hNone] at hSome
  cases hSome

def insertByMask {K : ℕ} (ch : DagState) (a : Fin K) : List (Fin K) → List (Fin K)
  | [] => [a]
  | b :: bs =>
      if hasBit (ch.ordMask.get a.val) b.val then a :: b :: bs
      else b :: insertByMask ch a bs

lemma length_insertByMask {K : ℕ} (ch : DagState) (a : Fin K) (bs : List (Fin K)) :
    (insertByMask ch a bs).length = bs.length + 1 := by
  induction bs with
  | nil => rfl
  | cons b tail ih =>
      unfold insertByMask
      split_ifs <;> simp [ih]

lemma mem_insertByMask {K : ℕ} (ch : DagState) (a u : Fin K) (bs : List (Fin K)) :
    u ∈ insertByMask ch a bs ↔ u = a ∨ u ∈ bs := by
  induction bs with
  | nil => simp [insertByMask]
  | cons b tail ih =>
      unfold insertByMask
      split_ifs
      · simp
      · simp only [List.mem_cons, ih]
        tauto

lemma pairwise_insertByMask {N M K : ℕ} {v : Fin N → ℤ} {c : Fin M → Fin N} {x : Fin K → Fin N}
    {ch : DagState} (hRes : isResolvedBool ch = true) (hSem : SemHolds v c x ch)
    (a : Fin K) (bs : List (Fin K)) (haNot : a ∉ bs)
    (hPair : bs.Pairwise (fun u z => v (x u) < v (x z))) :
    (insertByMask ch a bs).Pairwise (fun u z => v (x u) < v (x z)) := by
  induction bs with
  | nil => simp [insertByMask]
  | cons b tail ih =>
      rw [List.mem_cons, not_or] at haNot
      rw [List.pairwise_cons] at hPair
      unfold insertByMask
      by_cases hAB : hasBit (ch.ordMask.get a.val) b.val = true
      · simp only [hAB, ↓reduceIte, List.pairwise_cons]
        have hLtAB : v (x a) < v (x b) := hSem.ord_sound a b hAB
        refine ⟨?_, hPair.1, hPair.2⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hzTail
        · exact hLtAB
        · exact lt_trans hLtAB (hPair.1 z hzTail)
      · have hFalse : hasBit (ch.ordMask.get a.val) b.val = false := Bool.eq_false_iff.mpr hAB
        simp only [hFalse, Bool.false_eq_true, ↓reduceIte, List.pairwise_cons]
        have hBA : hasBit (ch.ordMask.get b.val) a.val = true := by
          unfold isResolvedBool at hRes
          simp only [Bool.and_eq_true, forallLt_iff] at hRes
          have hTot := hRes.2 a.val (by rw [hSem.numIns_eq]; exact a.isLt)
            b.val (by rw [hSem.numIns_eq]; exact b.isLt)
          have hNeVal : a.val ≠ b.val := fun hEq => haNot.1 (Fin.ext hEq)
          have hNeBool : Nat.beq a.val b.val = false := nat_beq_false_iff.mpr hNeVal
          simp only [hNeBool, hFalse, Bool.false_or] at hTot
          exact hTot
        have hLtBA : v (x b) < v (x a) := hSem.ord_sound b a hBA
        refine ⟨?_, ih haNot.2 hPair.2⟩
        intro z hz
        rcases (mem_insertByMask ch a z tail).mp hz with rfl | hzTail
        · exact hLtBA
        · exact hPair.1 z hzTail

def sortByMask (K : ℕ) (ch : DagState) : List (Fin K) :=
  (List.finRange K).foldr (insertByMask ch) []

lemma sortByMask_spec {N M K : ℕ} {v : Fin N → ℤ} {c : Fin M → Fin N} {x : Fin K → Fin N}
    {ch : DagState} (hRes : isResolvedBool ch = true) (hSem : SemHolds v c x ch) :
    (sortByMask K ch).length = K ∧
    (sortByMask K ch).Pairwise (fun u z => v (x u) < v (x z)) := by
  have hFold :
      ∀ l : List (Fin K), l.Nodup →
        (l.foldr (insertByMask ch) []).length = l.length ∧
        (∀ u, u ∈ l.foldr (insertByMask ch) [] ↔ u ∈ l) ∧
        (l.foldr (insertByMask ch) []).Pairwise (fun u z => v (x u) < v (x z)) := by
    intro l hNodup
    induction l with
    | nil => simp
    | cons a tail ih =>
        rw [List.nodup_cons] at hNodup
        obtain ⟨hLen, hMem, hPair⟩ := ih hNodup.2
        simp only [List.foldr_cons]
        refine ⟨?_, ?_, ?_⟩
        · rw [length_insertByMask, hLen, List.length_cons]
        · intro u
          rw [mem_insertByMask, hMem, List.mem_cons]
        · refine pairwise_insertByMask hRes hSem a _ ?_ hPair
          intro hIn
          exact hNodup.1 ((hMem a).mp hIn)
  obtain ⟨hLen, _, hPair⟩ := hFold (List.finRange K) (List.nodup_finRange K)
  rw [List.length_finRange] at hLen
  exact ⟨hLen, hPair⟩

lemma certifiedState_of_isResolvedBool {ch : DagState} (hB : BoundsInRange ch)
    (hRes : isResolvedBool ch = true) :
    CertifiedState ch 0 := by
  refine ⟨hB, fun N c x => ?_⟩
  refine ⟨.done (fun a => ch.loBound.get a.val, sortByMask ch.numIns ch), le_refl 0,
    fun v _hCtx hSem => ?_⟩
  obtain ⟨hLen, hPair⟩ := sortByMask_spec hRes hSem
  unfold isResolvedBool at hRes
  simp only [Bool.and_eq_true, forallLt_iff, nat_beq_iff] at hRes
  refine ⟨?_, ?_, ?_, hLen, hPair⟩
  · intro a
    exact (hB.2 a.val a.isLt).1
  · intro a q hq
    exact hSem.lo_sound a q hq
  · intro a q hq
    dsimp only [PhaseTree.eval] at hq
    have hEq : ch.loBound.get a.val = ch.hiBound.get a.val := hRes.1 a.val a.isLt
    rw [hEq] at hq
    exact hSem.hi_sound a q hq

def binarySearchSlot {N M : ℕ} (c : Fin M → Fin N) (y : Fin N) :
    (fuel lo len : ℕ) → (hBound : lo + len ≤ M) → PhaseTree N ℕ
  | 0, lo, _, _ => .done lo
  | _ + 1, lo, 0, _ => .done lo
  | fuel + 1, lo, len + 1, hBound =>
      let half := (len + 1) / 2
      let mid : Fin M := ⟨lo + half, by omega⟩
      .step y (c mid)
        (binarySearchSlot c y fuel lo half (by omega))
        (binarySearchSlot c y fuel (lo + half + 1) (len - half) (by omega))

lemma depth_binarySearchSlot_le {N M : ℕ} (c : Fin M → Fin N) (y : Fin N) :
    ∀ (fuel lo len : ℕ) (hBound : lo + len ≤ M),
      (binarySearchSlot c y fuel lo len hBound).depth ≤ fuel
  | 0, _, _, _ => le_refl 0
  | _ + 1, _, 0, _ => Nat.zero_le _
  | fuel + 1, lo, len + 1, hBound => by
      simp only [binarySearchSlot, PhaseTree.depth]
      have h1 := depth_binarySearchSlot_le c y fuel lo ((len + 1) / 2) (by omega)
      have h2 :=
        depth_binarySearchSlot_le c y fuel (lo + (len + 1) / 2 + 1) (len - (len + 1) / 2)
          (by omega)
      omega

lemma eval_binarySearchSlot_spec {N M : ℕ} (c : Fin M → Fin N) (y : Fin N) (v : Fin N → ℤ)
    (hInjV : Function.Injective v) (hMono : ∀ p q : Fin M, p < q → v (c p) < v (c q))
    (hDisj : ∀ q : Fin M, c q ≠ y) :
    ∀ (fuel lo len : ℕ) (hBound : lo + len ≤ M),
      len + 1 ≤ 2 ^ fuel →
      (∀ q : Fin M, q.val < lo → v (c q) < v y) →
      (∀ q : Fin M, lo + len ≤ q.val → v y < v (c q)) →
      let s := (binarySearchSlot c y fuel lo len hBound).eval v
      s ≤ M ∧ (∀ q : Fin M, q.val < s → v (c q) < v y) ∧
        (∀ q : Fin M, s ≤ q.val → v y < v (c q))
  | 0, lo, len, hBound, hPow, hLo, hHi => by
      have hZero : len = 0 := by simp only [Nat.pow_zero] at hPow; omega
      subst hZero
      simp only [binarySearchSlot, PhaseTree.eval]
      exact ⟨by omega, hLo, fun q hq => hHi q (by omega)⟩
  | _ + 1, lo, 0, hBound, _, hLo, hHi => by
      simp only [binarySearchSlot, PhaseTree.eval]
      exact ⟨by omega, hLo, fun q hq => hHi q (by omega)⟩
  | fuel + 1, lo, len + 1, hBound, hPow, hLo, hHi => by
      dsimp only [binarySearchSlot, PhaseTree.eval]
      let mid : Fin M := ⟨lo + (len + 1) / 2, by omega⟩
      have hPow2 : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ]; omega
      by_cases hLt : v y < v (c mid)
      · rw [ite_pos hLt]
        refine eval_binarySearchSlot_spec c y v hInjV hMono hDisj fuel lo ((len + 1) / 2)
          (by omega) (by omega) hLo ?_
        intro q hq
        rcases eq_or_lt_of_le hq with hEq | hGt
        · have hMidEq : q = mid := Fin.ext hEq.symm
          rwa [hMidEq]
        · exact lt_trans hLt (hMono mid q hGt)
      · rw [ite_neg hLt]
        have hNeVal : v (c mid) ≠ v y := fun hEq => hDisj mid (hInjV hEq)
        have hGtMid : v (c mid) < v y := by omega
        refine eval_binarySearchSlot_spec c y v hInjV hMono hDisj fuel
          (lo + (len + 1) / 2 + 1) (len - (len + 1) / 2) (by omega) (by omega) ?_ ?_
        · intro q hq
          rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hLtM | hEqM
          · exact lt_trans (hMono q mid hLtM) hGtMid
          · have hMidEq : q = mid := Fin.ext hEqM
            rwa [hMidEq]
        · intro q hq
          exact hHi q (by omega)

lemma certifiedState_of_baseOne {ch : DagState} (hB : BoundsInRange ch)
    (hCons : stateConsistentBool ch = true) (hOne : ch.numIns = 1)
    (hSpan : ch.hiBound.get 0 - ch.loBound.get 0 + 1 ≤ 256) :
    CertifiedState ch (fastCeilLog (ch.hiBound.get 0 - ch.loBound.get 0 + 1)) := by
  unfold stateConsistentBool at hCons
  rw [forallLt_iff] at hCons
  have h0 := hCons 0 (by omega)
  simp only [Bool.and_eq_true, Bool.not_eq_true', nat_ble_iff] at h0
  have hLoHi : ch.loBound.get 0 ≤ ch.hiBound.get 0 := h0.1.1
  have hHiM : ch.hiBound.get 0 ≤ ch.chainLen := h0.1.2
  set lo := ch.loBound.get 0
  set len := ch.hiBound.get 0 - ch.loBound.get 0
  set fuel := fastCeilLog (ch.hiBound.get 0 - ch.loBound.get 0 + 1)
  have hBound : lo + len ≤ ch.chainLen := by omega
  have hPow : len + 1 ≤ 2 ^ fuel := le_two_pow_fastCeilLog hSpan
  refine ⟨hB, fun N c x => ?_⟩
  let z0 : Fin ch.numIns := ⟨0, by omega⟩
  let pSlot := binarySearchSlot c (x z0) fuel lo len hBound
  refine ⟨pSlot.mapPayload (fun s => (fun _ => s, [z0])), ?_, ?_⟩
  · rw [PhaseTree.depth_mapPayload]
    exact depth_binarySearchSlot_le c (x z0) fuel lo len hBound
  · intro v hCtx hSem
    rw [PhaseTree.eval_mapPayload]
    obtain ⟨hSLe, hSLt, hSGe⟩ :=
      eval_binarySearchSlot_spec c (x z0) v hCtx.injV hCtx.chainMono
        (fun q => hCtx.disjCX q z0) fuel lo len hBound hPow
        (fun q hq => hSem.lo_sound z0 q hq)
        (fun q hq => hSem.hi_sound z0 q (by dsimp [z0]; omega))
    have hAllZero : ∀ a : Fin ch.numIns, a = z0 := fun a => Fin.ext (by have := a.isLt; omega)
    refine ⟨fun _ => hSLe, ?_, ?_, by simp [hOne], List.pairwise_singleton _ _⟩
    · intro a q hq
      rw [hAllZero a]
      exact hSLt q hq
    · intro a q hq
      rw [hAllZero a]
      exact hSGe q hq

/-! ## Symmetry Morphism Pullback Soundness -/

lemma certifiedState_of_checkMorphismBool {ch tgt : DagState} {tgtBud : ℕ} {mp : DagMorphism}
    (hBCh : BoundsInRange ch) (hCertTgt : CertifiedState tgt tgtBud)
    (hMorph : checkMorphismBool ch tgt mp = true) :
    CertifiedState ch tgtBud := by
  unfold checkMorphismBool at hMorph
  simp only [Bool.and_eq_true, nat_beq_iff, nat_ble_iff, nat_add_def, nat_sub_def,
    forallLt_iff] at hMorph
  rcases hMorph with ⟨⟨⟨hNumEq, hShiftLe⟩, hPerm⟩, hBoundsOrd⟩
  unfold isPermBool at hPerm
  simp only [Bool.and_eq_true, forallLt_iff, nat_ble_iff] at hPerm
  let π : Fin tgt.numIns → Fin ch.numIns := fun a =>
    ⟨mp.perm.get a.val, by have := hPerm.1 a.val a.isLt; omega⟩
  have hInjπ : Function.Injective π := by
    intro a b hab
    by_contra hNe
    have hValNe : a.val ≠ b.val := fun hV => hNe (Fin.ext hV)
    have hRow := hPerm.2 a.val a.isLt b.val b.isLt
    have hBeqF : Nat.beq a.val b.val = false := nat_beq_false_iff.mpr hValNe
    simp only [hBeqF, Bool.false_or, Bool.not_eq_true', nat_beq_false_iff] at hRow
    exact hRow (congrArg Fin.val hab)
  have hBijπ : Function.Bijective π :=
    (Fintype.bijective_iff_injective_and_card π).mpr ⟨hInjπ, by simp [hNumEq]⟩
  let ev : Fin tgt.numIns ≃ Fin ch.numIns := Equiv.ofBijective π hBijπ
  have hEvVal : ∀ a : Fin tgt.numIns, (ev a).val = mp.perm.get a.val := fun _ => rfl
  refine ⟨hBCh, fun N c x => ?_⟩
  let xTgt : Fin tgt.numIns → Fin N := fun a => x (ev a)
  cases hFlip : mp.flip with
  | false =>
      let cTgt : Fin tgt.chainLen → Fin N := fun q => c ⟨mp.shift + q.val, by omega⟩
      rcases hCertTgt.2 N cTgt xTgt with ⟨pTgt, hDTgt, hOkTgt⟩
      let pCh := pTgt.mapPayload (fun out =>
        (fun i : Fin ch.numIns => mp.shift + out.1 (ev.symm i), out.2.map ev))
      refine ⟨pCh, by simpa [pCh] using hDTgt, fun v hCtx hSemCh => ?_⟩
      rw [PhaseTree.eval_mapPayload]
      have hCtxTgt : ValidCtx v cTgt xTgt := by
        refine ⟨hCtx.injV, ?_, hCtx.injX.comp ev.injective, fun q a => hCtx.disjCX _ _⟩
        intro p q hpq
        have hpqVal : p.val < q.val := hpq
        exact hCtx.chainMono ⟨mp.shift + p.val, by omega⟩ ⟨mp.shift + q.val, by omega⟩
          (Fin.mk_lt_mk.mpr (by omega))
      have hSemTgt : SemHolds v cTgt xTgt tgt := by
        refine ⟨rfl, rfl, hCertTgt.1.1, ?_, ?_, ?_⟩
        · intro a q hq
          have hA := hBoundsOrd a.val a.isLt
          simp only [hFlip, Bool.false_eq_true, ↓reduceIte] at hA
          have hLoA : mp.shift + tgt.loBound.get a.val ≤ ch.loBound.get (ev a).val := by
            rw [hEvVal a]; exact hA.1.1
          exact hSemCh.lo_sound (ev a) ⟨mp.shift + q.val, by omega⟩ (by dsimp; omega)
        · intro a q hq
          have hA := hBoundsOrd a.val a.isLt
          simp only [hFlip, Bool.false_eq_true, ↓reduceIte] at hA
          have hHiA : ch.hiBound.get (ev a).val ≤ mp.shift + tgt.hiBound.get a.val := by
            rw [hEvVal a]; exact hA.1.2
          exact hSemCh.hi_sound (ev a) ⟨mp.shift + q.val, by omega⟩ (by dsimp; omega)
        · intro a b hBit
          have hA := hBoundsOrd a.val a.isLt
          simp only [hFlip, Bool.false_eq_true, ↓reduceIte] at hA
          have hB := hA.2 b.val b.isLt
          simp only [hBit, ↓reduceIte] at hB
          exact hSemCh.ord_sound (ev a) (ev b) hB
      have hOut := hOkTgt v hCtxTgt hSemTgt
      set out := pTgt.eval v
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro i
        dsimp only
        have h1 := hOut.slot_le (ev.symm i)
        omega
      · intro i q hq
        dsimp only at hq
        set a := ev.symm i
        have hEvA : ev a = i := ev.apply_symm_apply i
        have hA := hBoundsOrd a.val a.isLt
        simp only [hFlip, Bool.false_eq_true, ↓reduceIte] at hA
        by_cases hPre : q.val < mp.shift
        · have hLoCh : mp.shift ≤ ch.loBound.get i.val := by
            rw [← hEvA, hEvVal a]; have := hA.1.1; omega
          exact hSemCh.lo_sound i q (by omega)
        · let q' : Fin tgt.chainLen :=
            ⟨q.val - mp.shift, by have := hOut.slot_le a; omega⟩
          have hLt' : v (cTgt q') < v (xTgt a) := hOut.slot_lt a q' (by dsimp [q']; omega)
          have hCEq : cTgt q' = c q := by
            dsimp [cTgt, q']; congr 1; exact Fin.ext (by dsimp; omega)
          simpa [hCEq, xTgt, hEvA] using hLt'
      · intro i q hq
        dsimp only at hq
        set a := ev.symm i
        have hEvA : ev a = i := ev.apply_symm_apply i
        have hA := hBoundsOrd a.val a.isLt
        simp only [hFlip, Bool.false_eq_true, ↓reduceIte] at hA
        by_cases hIn : q.val < mp.shift + tgt.chainLen
        · let q' : Fin tgt.chainLen := ⟨q.val - mp.shift, by omega⟩
          have hGe' : v (xTgt a) < v (cTgt q') := hOut.slot_ge a q' (by dsimp [q']; omega)
          have hCEq : cTgt q' = c q := by
            dsimp [cTgt, q']; congr 1; exact Fin.ext (by dsimp; omega)
          simpa [hCEq, xTgt, hEvA] using hGe'
        · have hHiTgt : tgt.hiBound.get a.val ≤ tgt.chainLen := (hCertTgt.1.2 a.val a.isLt).2
          have hHiCh : ch.hiBound.get i.val ≤ q.val := by
            rw [← hEvA, hEvVal a]; have := hA.1.2; omega
          exact hSemCh.hi_sound i q hHiCh
      · simp [hOut.ord_len, hNumEq]
      · rw [List.pairwise_map]
        exact hOut.ord_pair
  | true =>
      let cTgt : Fin tgt.chainLen → Fin N := fun q =>
        c ⟨mp.shift + (tgt.chainLen - 1 - q.val), by have := q.isLt; omega⟩
      rcases hCertTgt.2 N cTgt xTgt with ⟨pTgt, hDTgt, hOkTgt⟩
      let pCh := pTgt.dualize.mapPayload (fun out =>
        (fun i : Fin ch.numIns => (mp.shift + tgt.chainLen) - out.1 (ev.symm i),
         out.2.reverse.map ev))
      refine ⟨pCh, by simpa [pCh] using hDTgt, fun v hCtx hSemCh => ?_⟩
      rw [PhaseTree.eval_mapPayload, PhaseTree.eval_dualize]
      let vDual : Fin N → ℤ := fun u => - v u
      have hInjDual : Function.Injective vDual := by
        intro u w huw; dsimp [vDual] at huw; exact hCtx.injV (by omega)
      have hCtxTgt : ValidCtx vDual cTgt xTgt := by
        refine ⟨hInjDual, ?_, hCtx.injX.comp ev.injective, fun q a => hCtx.disjCX _ _⟩
        intro p q hpq
        have hpqVal : p.val < q.val := hpq
        have hRev : v (cTgt q) < v (cTgt p) :=
          hCtx.chainMono ⟨mp.shift + (tgt.chainLen - 1 - q.val), by have := q.isLt; omega⟩
            ⟨mp.shift + (tgt.chainLen - 1 - p.val), by have := p.isLt; omega⟩
            (Fin.mk_lt_mk.mpr (by have := p.isLt; have := q.isLt; omega))
        dsimp [vDual]; omega
      have hSemTgt : SemHolds vDual cTgt xTgt tgt := by
        refine ⟨rfl, rfl, hCertTgt.1.1, ?_, ?_, ?_⟩
        · intro a q hq
          have hA := hBoundsOrd a.val a.isLt
          simp only [hFlip, ↓reduceIte] at hA
          have hHiCh : ch.hiBound.get (ev a).val ≤ mp.shift + tgt.chainLen - tgt.loBound.get a.val := by
            rw [hEvVal a]; exact hA.1.2
          have hLoTgt : tgt.loBound.get a.val ≤ tgt.chainLen := (hCertTgt.1.2 a.val a.isLt).1
          have hGt : v (x (ev a)) < v (cTgt q) :=
            hSemCh.hi_sound (ev a)
              ⟨mp.shift + (tgt.chainLen - 1 - q.val), by have := q.isLt; omega⟩
              (by dsimp; omega)
          dsimp [vDual, xTgt]; omega
        · intro a q hq
          have hA := hBoundsOrd a.val a.isLt
          simp only [hFlip, ↓reduceIte] at hA
          have hLoCh : mp.shift + tgt.chainLen - tgt.hiBound.get a.val ≤ ch.loBound.get (ev a).val := by
            rw [hEvVal a]; exact hA.1.1
          have hLt : v (cTgt q) < v (x (ev a)) :=
            hSemCh.lo_sound (ev a)
              ⟨mp.shift + (tgt.chainLen - 1 - q.val), by have := q.isLt; omega⟩
              (by dsimp; have := q.isLt; omega)
          dsimp [vDual, xTgt]; omega
        · intro a b hBit
          have hA := hBoundsOrd a.val a.isLt
          simp only [hFlip, ↓reduceIte] at hA
          have hB := hA.2 b.val b.isLt
          simp only [hBit, ↓reduceIte] at hB
          have hBA : v (x (ev b)) < v (x (ev a)) := hSemCh.ord_sound (ev b) (ev a) hB
          dsimp [vDual, xTgt]; omega
      have hOut := hOkTgt vDual hCtxTgt hSemTgt
      set out := pTgt.eval vDual
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro i
        dsimp only
        omega
      · intro i q hq
        dsimp only at hq
        set a := ev.symm i
        have hEvA : ev a = i := ev.apply_symm_apply i
        have hA := hBoundsOrd a.val a.isLt
        simp only [hFlip, ↓reduceIte] at hA
        by_cases hPre : q.val < mp.shift
        · have hHiTgt : tgt.hiBound.get a.val ≤ tgt.chainLen := (hCertTgt.1.2 a.val a.isLt).2
          have hLoCh : q.val < ch.loBound.get i.val := by
            rw [← hEvA, hEvVal a]; have := hA.1.1; omega
          exact hSemCh.lo_sound i q hLoCh
        · let q' : Fin tgt.chainLen :=
            ⟨mp.shift + tgt.chainLen - 1 - q.val, by omega⟩
          have hGe' : vDual (xTgt a) < vDual (cTgt q') :=
            hOut.slot_ge a q' (by dsimp [q']; omega)
          have hCEq : cTgt q' = c q := by
            dsimp [cTgt, q']; congr 1; exact Fin.ext (by dsimp; omega)
          dsimp [vDual, xTgt] at hGe'
          rw [hCEq, hEvA] at hGe'
          omega
      · intro i q hq
        dsimp only at hq
        set a := ev.symm i
        have hEvA : ev a = i := ev.apply_symm_apply i
        have hA := hBoundsOrd a.val a.isLt
        simp only [hFlip, ↓reduceIte] at hA
        by_cases hIn : q.val < mp.shift + tgt.chainLen
        · have hSlotLe : out.1 a ≤ tgt.chainLen := hOut.slot_le a
          let q' : Fin tgt.chainLen :=
            ⟨mp.shift + tgt.chainLen - 1 - q.val, by omega⟩
          have hLt' : vDual (cTgt q') < vDual (xTgt a) :=
            hOut.slot_lt a q' (by dsimp [q']; omega)
          have hCEq : cTgt q' = c q := by
            dsimp [cTgt, q']; congr 1; exact Fin.ext (by dsimp; omega)
          dsimp [vDual, xTgt] at hLt'
          rw [hCEq, hEvA] at hLt'
          omega
        · have hHiCh : ch.hiBound.get i.val ≤ q.val := by
            rw [← hEvA, hEvVal a]; have := hA.1.2; omega
          exact hSemCh.hi_sound i q hHiCh
      · simp [hOut.ord_len, hNumEq]
      · rw [List.pairwise_map, List.pairwise_reverse]
        exact hOut.ord_pair.imp (by intro a b h; dsimp [vDual, xTgt] at h; omega)

/-! ## Outgoing Edge, Separated Split, and Topological Node Soundness -/

lemma verifyEdgeAt_sound {dag : StaticTrie} {curIdx : ℕ}
    (hPrev : ∀ j < curIdx, ∀ p, StaticTrie.lookup trieFuel dag j = some p →
      CertifiedState (unpackStateOnly p) (unpackBudOnly p))
    {rawChild : DagState} {ed : DagEdge} {cost : ℕ}
    (hBRaw : BoundsInRange rawChild)
    (hEdge : verifyEdgeAt dag curIdx rawChild ed = some cost) :
    CertifiedState rawChild cost := by
  unfold verifyEdgeAt at hEdge
  cases hClose : closeTwoPasses rawChild with
  | none =>
      rw [hClose] at hEdge
      dsimp only at hEdge
      by_cases hT1 : Nat.beq ed.targetCode 1 = true
      · rw [ite_pos hT1] at hEdge
        injection hEdge with hEq
        subst hEq
        exact certifiedState_of_closeTwoPasses_none hBRaw hClose
      · rw [ite_neg hT1] at hEdge
        cases hEdge
  | some ch =>
      rw [hClose] at hEdge
      dsimp only at hEdge
      obtain ⟨_, _, hBCh, hConsCh⟩ := closeTwoPasses_eq_some_props hBRaw hClose
      refine certifiedState_of_closeTwoPasses_some hBRaw hClose ?_
      by_cases hT1 : Nat.beq ed.targetCode 1 = true
      · rw [ite_pos hT1] at hEdge
        by_cases hRes : isResolvedBool ch = true
        · rw [ite_pos hRes] at hEdge
          injection hEdge with hEq
          subst hEq
          exact certifiedState_of_isResolvedBool hBCh hRes
        · rw [ite_neg hRes] at hEdge
          cases hEdge
      · rw [ite_neg hT1] at hEdge
        by_cases hT0 : Nat.beq ed.targetCode 0 = true
        · rw [ite_pos hT0] at hEdge
          by_cases hBase : (Nat.beq ch.numIns 1 &&
              Nat.ble (Nat.succ (Nat.sub (ch.hiBound.get 0) (ch.loBound.get 0))) 256) = true
          · rw [ite_pos hBase] at hEdge
            injection hEdge with hEq
            subst hEq
            simp only [Bool.and_eq_true, nat_beq_iff, nat_ble_iff, nat_sub_def] at hBase
            exact certifiedState_of_baseOne hBCh hConsCh hBase.1 hBase.2
          · rw [ite_neg hBase] at hEdge
            cases hEdge
        · rw [ite_neg hT0] at hEdge
          by_cases hSkip : (!Nat.ble (Nat.succ (Nat.sub ed.targetCode 2)) curIdx) = true
          · rw [ite_pos hSkip] at hEdge
            cases hEdge
          · rw [ite_neg hSkip] at hEdge
            have hLt : ed.targetCode - 2 < curIdx := by
              have hf : (!Nat.ble (Nat.succ (Nat.sub ed.targetCode 2)) curIdx) = false :=
                Bool.eq_false_iff.mpr hSkip
              simp only [Bool.not_eq_false', nat_ble_iff, nat_sub_def] at hf
              exact hf
            cases hLook : StaticTrie.lookup trieFuel dag (Nat.sub ed.targetCode 2) with
            | none =>
                rw [hLook] at hEdge
                cases hEdge
            | some tgtPacked =>
                rw [hLook] at hEdge
                dsimp only at hEdge
                by_cases hM : checkMorphismBool ch (unpackStateOnly tgtPacked) ed.morph = true
                · rw [ite_pos hM] at hEdge
                  injection hEdge with hEq
                  subst hEq
                  have hTgtCert := hPrev (ed.targetCode - 2) hLt tgtPacked hLook
                  exact certifiedState_of_checkMorphismBool hBCh hTgtCert hM
                · rw [ite_neg hM] at hEdge
                  cases hEdge

lemma collectSplitIndices_spec (k mask : ℕ) (keepOne : Bool) :
    ∀ n ≤ 5,
      (collectSplitIndices k mask keepOne n).1 ≤ n ∧
      (∀ p < (collectSplitIndices k mask keepOne n).1,
        (collectSplitIndices k mask keepOne n).2.get p < n ∧
          hasBit mask ((collectSplitIndices k mask keepOne n).2.get p) = keepOne) ∧
      (∀ p q, p < q → q < (collectSplitIndices k mask keepOne n).1 →
        (collectSplitIndices k mask keepOne n).2.get p <
          (collectSplitIndices k mask keepOne n).2.get q) ∧
      (∀ i < n, hasBit mask i = keepOne →
        ∃ p < (collectSplitIndices k mask keepOne n).1,
          (collectSplitIndices k mask keepOne n).2.get p = i) := by
  intro n
  induction n with
  | zero =>
      intro _
      simp [collectSplitIndices]
  | succ idx ih =>
      intro hLe5
      obtain ⟨hCntLe, hElem, hMono, hSurj⟩ := ih (by omega)
      dsimp only [collectSplitIndices]
      rcases hPrev : collectSplitIndices k mask keepOne idx with ⟨cnt, orig⟩
      rw [hPrev] at hCntLe hElem hMono hSurj
      dsimp only at hCntLe hElem hMono hSurj ⊢
      have hCnt5 : cnt < 5 := by omega
      by_cases hMatch : Bool.beq (hasBit mask idx) keepOne = true
      · rw [ite_pos hMatch]
        dsimp only
        have hBitIdx : hasBit mask idx = keepOne := by
          cases h1 : hasBit mask idx <;> cases keepOne <;> simp_all [Bool.beq]
        refine ⟨by omega, ?_, ?_, ?_⟩
        · intro p hp
          have hp5 : p < 5 := by omega
          rw [Tuple5.get_set orig idx hCnt5 hp5]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hLt | hEq
          · rw [ite_neg (by omega : p ≠ cnt)]
            exact ⟨Nat.lt_succ_of_lt (hElem p hLt).1, (hElem p hLt).2⟩
          · rw [ite_pos hEq]
            exact ⟨Nat.lt_succ_self idx, hBitIdx⟩
        · intro p q hpq hq
          have hp5 : p < 5 := by omega
          have hq5 : q < 5 := by omega
          rw [Tuple5.get_set orig idx hCnt5 hp5, Tuple5.get_set orig idx hCnt5 hq5]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hqLt | hqEq
          · rw [ite_neg (by omega : p ≠ cnt), ite_neg (by omega : q ≠ cnt)]
            exact hMono p q hpq hqLt
          · rw [ite_neg (by omega : p ≠ cnt), ite_pos hqEq]
            exact (hElem p (by omega)).1
        · intro i hi hBitI
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hiLt | hiEq
          · rcases hSurj i hiLt hBitI with ⟨p, hp, hpEq⟩
            refine ⟨p, Nat.lt_succ_of_lt hp, ?_⟩
            rw [Tuple5.get_set orig idx hCnt5 (by omega), ite_neg (by omega : p ≠ cnt)]
            exact hpEq
          · refine ⟨cnt, Nat.lt_succ_self cnt, ?_⟩
            rw [Tuple5.get_set orig idx hCnt5 hCnt5, ite_pos rfl, hiEq]
      · rw [ite_neg hMatch]
        dsimp only
        refine ⟨by omega, ?_, hMono, ?_⟩
        · intro p hp
          exact ⟨Nat.lt_succ_of_lt (hElem p hp).1, (hElem p hp).2⟩
        · intro i hi hBitI
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hiLt | rfl
          · exact hSurj i hiLt hBitI
          · exfalso
            rw [hBitI] at hMatch
            cases keepOne <;> exact hMatch rfl

lemma buildSplitRelRow_hasBit (st : DagState) (subK : ℕ) (orig : Tuple5) (a : ℕ) :
    ∀ s ≤ 5, ∀ b < 5,
      hasBit (buildSplitRelRow st subK orig a s) b =
        (decide (b < s) && hasBit (st.ordMask.get (orig.get a)) (orig.get b)) := by
  intro s
  induction s with
  | zero =>
      intro _ b _
      simp [buildSplitRelRow]
  | succ s' ih =>
      intro hS5 b hB5
      have hPrev := ih (by omega) b hB5
      unfold buildSplitRelRow
      by_cases hEdge : hasBit (st.ordMask.get (orig.get a)) (orig.get b) = true
      · have hs5 : s' < 5 := by omega
        by_cases hEdgeS : hasBit (st.ordMask.get (orig.get a)) (orig.get s') = true
        · rw [ite_pos hEdgeS, hasBit_setBit _ hs5 hB5, hPrev]
          simp only [hEdge, Bool.and_true]
          rw [Bool.eq_iff_iff]
          simp only [Bool.or_eq_true, decide_eq_true_eq]
          omega
        · rw [ite_neg hEdgeS, hPrev]
          have hNe : b ≠ s' := fun hEq => by subst hEq; exact hEdgeS hEdge
          simp only [hEdge, Bool.and_true]
          rw [Bool.eq_iff_iff]
          simp only [decide_eq_true_eq]
          omega
      · have hfE : hasBit (st.ordMask.get (orig.get a)) (orig.get b) = false :=
          Bool.eq_false_iff.mpr hEdge
        by_cases hEdgeS : hasBit (st.ordMask.get (orig.get a)) (orig.get s') = true
        · rw [ite_pos hEdgeS, hasBit_setBit _ (by omega) hB5, hPrev]
          have hNe : b ≠ s' := fun hEq => by subst hEq; rw [hEdgeS] at hfE; cases hfE
          simp [hfE, hNe]
        · rw [ite_neg hEdgeS, hPrev]
          simp [hfE]

lemma fillSplitState_spec (st : DagState) (subK : ℕ) (orig : Tuple5) (hSub5 : subK ≤ 5) :
    ∀ r ≤ subK, ∀ a < r,
      (fillSplitState st subK orig r).1.get a = st.loBound.get (orig.get a) ∧
      (fillSplitState st subK orig r).2.1.get a = st.hiBound.get (orig.get a) ∧
      (fillSplitState st subK orig r).2.2.get a = buildSplitRelRow st subK orig a subK := by
  intro r
  induction r with
  | zero => intro _ a ha; omega
  | succ r' ih =>
      intro hrLe a ha
      have hPrev := ih (by omega)
      dsimp only [fillSplitState]
      rcases hF : fillSplitState st subK orig r' with ⟨loAcc, hiAcc, relAcc⟩
      have hPrev' : ∀ u < r',
          loAcc.get u = st.loBound.get (orig.get u) ∧
          hiAcc.get u = st.hiBound.get (orig.get u) ∧
          relAcc.get u = buildSplitRelRow st subK orig u subK := by
        intro u hu
        simpa [hF] using hPrev u hu
      dsimp only
      have hr5 : r' < 5 := by omega
      have ha5 : a < 5 := by omega
      rw [Tuple5.get_set loAcc _ hr5 ha5, Tuple5.get_set hiAcc _ hr5 ha5,
        Tuple5.get_set relAcc _ hr5 ha5]
      rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hLt | rfl
      · have hNe : a ≠ r' := by omega
        simp only [hNe, ↓reduceIte]
        exact hPrev' a hLt
      · simp

lemma splitSubstate_spec (st : DagState) (mask : ℕ) (keepOne : Bool) (hB : BoundsInRange st) :
    (splitSubstate st mask keepOne).1.numIns ≤ st.numIns ∧
    (splitSubstate st mask keepOne).1.chainLen = st.chainLen ∧
    BoundsInRange (splitSubstate st mask keepOne).1 ∧
    (∀ a < (splitSubstate st mask keepOne).1.numIns,
      (splitSubstate st mask keepOne).2.get a < st.numIns ∧
        hasBit mask ((splitSubstate st mask keepOne).2.get a) = keepOne) ∧
    (∀ a b, a < b → b < (splitSubstate st mask keepOne).1.numIns →
      (splitSubstate st mask keepOne).2.get a < (splitSubstate st mask keepOne).2.get b) ∧
    (∀ i < st.numIns, hasBit mask i = keepOne →
      ∃ a < (splitSubstate st mask keepOne).1.numIns,
        (splitSubstate st mask keepOne).2.get a = i) ∧
    (∀ {N : ℕ} {v : Fin N → ℤ} {c : Fin st.chainLen → Fin N} {x : Fin st.numIns → Fin N}
       (emb : Fin (splitSubstate st mask keepOne).1.numIns → Fin st.numIns),
       (∀ a : Fin (splitSubstate st mask keepOne).1.numIns,
         (emb a).val = (splitSubstate st mask keepOne).2.get a.val) →
       ValidCtx v c x → SemHolds v c x st →
       ValidCtx v c (x ∘ emb) ∧ SemHolds v c (x ∘ emb) (splitSubstate st mask keepOne).1) := by
  obtain ⟨hCntLe, hElem, hMono, hSurj⟩ :=
    collectSplitIndices_spec st.numIns mask keepOne st.numIns hB.1
  dsimp only [splitSubstate]
  rcases hC : collectSplitIndices st.numIns mask keepOne st.numIns with ⟨subK, orig⟩
  rw [hC] at hCntLe hElem hMono hSurj
  dsimp only at hCntLe hElem hMono hSurj ⊢
  have hSub5 : subK ≤ 5 := le_trans hCntLe hB.1
  have hFill := fillSplitState_spec st subK orig hSub5 subK (le_refl _)
  rcases hF : fillSplitState st subK orig subK with ⟨loSub, hiSub, relSub⟩
  have hFill' : ∀ a < subK,
      loSub.get a = st.loBound.get (orig.get a) ∧
      hiSub.get a = st.hiBound.get (orig.get a) ∧
      relSub.get a = buildSplitRelRow st subK orig a subK := by
    intro a ha
    simpa [hF] using hFill a ha
  dsimp only
  have hBSub : BoundsInRange (⟨subK, st.chainLen, loSub, hiSub, relSub⟩ : DagState) := by
    refine ⟨hSub5, fun a ha => ?_⟩
    obtain ⟨hLoEq, hHiEq, _⟩ := hFill' a ha
    dsimp only
    rw [hLoEq, hHiEq]
    exact hB.2 (orig.get a) (hElem a ha).1
  refine ⟨hCntLe, rfl, hBSub, hElem, hMono, hSurj, ?_⟩
  intro N v c x emb hEmbVal hCtx hSem
  have hInjEmb : Function.Injective emb := by
    intro a b hab
    by_contra hNe
    rcases lt_trichotomy a.val b.val with hLt | hEq | hGt
    · have := hMono a.val b.val hLt b.isLt
      have hV := congrArg Fin.val hab
      rw [hEmbVal a, hEmbVal b] at hV; omega
    · exact hNe (Fin.ext hEq)
    · have := hMono b.val a.val hGt a.isLt
      have hV := congrArg Fin.val hab
      rw [hEmbVal a, hEmbVal b] at hV; omega
  refine ⟨⟨hCtx.injV, hCtx.chainMono, hCtx.injX.comp hInjEmb, fun q a => hCtx.disjCX q (emb a)⟩,
    ⟨rfl, rfl, hSub5, ?_, ?_, ?_⟩⟩
  · intro a q hq
    dsimp only at hq ⊢
    rw [(hFill' a.val a.isLt).1, ← hEmbVal a] at hq
    exact hSem.lo_sound (emb a) q hq
  · intro a q hq
    dsimp only at hq ⊢
    rw [(hFill' a.val a.isLt).2.1, ← hEmbVal a] at hq
    exact hSem.hi_sound (emb a) q hq
  · intro a b hBit
    dsimp only at hBit ⊢
    rw [(hFill' a.val a.isLt).2.2] at hBit
    rw [buildSplitRelRow_hasBit st subK orig a.val subK hSub5 b.val (lt_of_lt_of_le b.isLt hSub5),
      Bool.and_eq_true, ← hEmbVal a, ← hEmbVal b] at hBit
    exact hSem.ord_sound (emb a) (emb b) hBit.2

lemma verifyNodeAt_sound {dag : StaticTrie} {idx : ℕ}
    (hPrev : ∀ j < idx, ∀ p, StaticTrie.lookup trieFuel dag j = some p →
      CertifiedState (unpackStateOnly p) (unpackBudOnly p))
    (hNode : verifyNodeAt dag idx = true) :
    ∀ p, StaticTrie.lookup trieFuel dag idx = some p →
      CertifiedState (unpackStateOnly p) (unpackBudOnly p) := by
  intro packed hLook
  unfold verifyNodeAt at hNode
  rw [hLook] at hNode
  dsimp only at hNode
  have hStEq : unpackStateOnly packed = (unpackDagNode packed).st := rfl
  have hBudEq : unpackBudOnly packed = (unpackDagNode packed).bud := rfl
  rw [hStEq, hBudEq]
  rcases hNd : unpackDagNode packed with ⟨st, bud, kind, actA, actB, edgeFirst, edgeSecond⟩
  rw [hNd] at hNode
  dsimp only at hNode ⊢
  by_cases hGuard : (!Nat.ble 1 st.numIns || !Nat.ble st.numIns 5 || !stateConsistentBool st) = true
  · rw [ite_pos hGuard] at hNode
    cases hNode
  · rw [ite_neg hGuard] at hNode
    have hGF : (!Nat.ble 1 st.numIns || !Nat.ble st.numIns 5 || !stateConsistentBool st) = false :=
      Bool.eq_false_iff.mpr hGuard
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false', nat_ble_iff] at hGF
    have hK5 : st.numIns ≤ 5 := hGF.1.2
    have hCons : stateConsistentBool st = true := hGF.2
    have hBSt : BoundsInRange st := boundsInRange_of_stateConsistentBool hK5 hCons
    by_cases hK0 : Nat.beq kind 0 = true
    · rw [ite_pos hK0] at hNode
      by_cases hAct : (Nat.ble (Nat.succ actA) st.numIns && Nat.ble (Nat.succ actB) st.numIns &&
          !Nat.beq actA actB) = true
      · rw [ite_pos hAct] at hNode
        simp only [Bool.and_eq_true, Bool.not_eq_true', nat_ble_iff, nat_beq_false_iff] at hAct
        cases hE1 : verifyEdgeAt dag idx (addRelEdge st actA actB) edgeFirst with
        | none => rw [hE1] at hNode; cases hNode
        | some c1 =>
            cases hE2 : verifyEdgeAt dag idx (addRelEdge st actB actA) edgeSecond with
            | none => rw [hE1, hE2] at hNode; cases hNode
            | some c2 =>
                rw [hE1, hE2] at hNode
                dsimp only at hNode
                rw [nat_ble_iff, natMax_eq] at hNode
                have hB1 : BoundsInRange (addRelEdge st actA actB) := by
                  rcases st with ⟨ni, cl, lo, hi, om⟩; exact hBSt
                have hB2 : BoundsInRange (addRelEdge st actB actA) := by
                  rcases st with ⟨ni, cl, lo, hi, om⟩; exact hBSt
                have hCert1 := verifyEdgeAt_sound hPrev hB1 hE1
                have hCert2 := verifyEdgeAt_sound hPrev hB2 hE2
                rcases st with ⟨ni, cl, lo, hi, om⟩
                dsimp only [addRelEdge] at hCert1 hCert2 ⊢
                refine ⟨hBSt, fun N c x => ?_⟩
                rcases hCert1.2 N c x with ⟨p1, hD1, hOk1⟩
                rcases hCert2.2 N c x with ⟨p2, hD2, hOk2⟩
                let fA : Fin ni := ⟨actA, hAct.1.1⟩
                let fB : Fin ni := ⟨actB, hAct.1.2⟩
                refine ⟨.step (x fA) (x fB) p1 p2, by simp [PhaseTree.depth]; omega,
                  fun v hCtx hSem => ?_⟩
                simp only [PhaseTree.eval]
                have hA5 : actA < 5 := lt_of_lt_of_le hAct.1.1 hK5
                have hB5 : actB < 5 := lt_of_lt_of_le hAct.1.2 hK5
                split_ifs with hLt
                · refine hOk1 v hCtx ⟨hSem.numIns_eq, hSem.chainLen_eq, hSem.k_le,
                    hSem.lo_sound, hSem.hi_sound, ?_⟩
                  intro a b hBit
                  dsimp only at hBit
                  rw [Tuple5.get_set om _ hA5 (lt_of_lt_of_le a.isLt hK5)] at hBit
                  split_ifs at hBit with hEqA
                  · rw [hasBit_setBit _ hB5 (lt_of_lt_of_le b.isLt hK5),
                      Bool.or_eq_true, decide_eq_true_eq] at hBit
                    rcases hBit with hOld | hEqB
                    · rw [← hEqA] at hOld; exact hSem.ord_sound a b hOld
                    · have haE : a = fA := Fin.ext hEqA
                      have hbE : b = fB := Fin.ext hEqB
                      rwa [haE, hbE]
                  · exact hSem.ord_sound a b hBit
                · have hNeX : x fA ≠ x fB := fun hE => hAct.2 (Fin.mk.inj (hCtx.injX hE))
                  have hNeV : v (x fA) ≠ v (x fB) := fun hE => hNeX (hCtx.injV hE)
                  have hGt : v (x fB) < v (x fA) := by omega
                  refine hOk2 v hCtx ⟨hSem.numIns_eq, hSem.chainLen_eq, hSem.k_le,
                    hSem.lo_sound, hSem.hi_sound, ?_⟩
                  intro a b hBit
                  dsimp only at hBit
                  rw [Tuple5.get_set om _ hB5 (lt_of_lt_of_le a.isLt hK5)] at hBit
                  split_ifs at hBit with hEqA
                  · rw [hasBit_setBit _ hA5 (lt_of_lt_of_le b.isLt hK5),
                      Bool.or_eq_true, decide_eq_true_eq] at hBit
                    rcases hBit with hOld | hEqB
                    · rw [← hEqA] at hOld; exact hSem.ord_sound a b hOld
                    · have haE : a = fB := Fin.ext hEqA
                      have hbE : b = fA := Fin.ext hEqB
                      rwa [haE, hbE]
                  · exact hSem.ord_sound a b hBit
      · rw [ite_neg hAct] at hNode
        cases hNode
    · rw [ite_neg hK0] at hNode
      by_cases hK1Kind : Nat.beq kind 1 = true
      · rw [ite_pos hK1Kind] at hNode
        by_cases hAct : (Nat.ble (Nat.succ actA) st.numIns &&
            Nat.ble (Nat.succ actB) st.chainLen) = true
        · rw [ite_pos hAct] at hNode
          simp only [Bool.and_eq_true, nat_ble_iff] at hAct
          cases hE1 : verifyEdgeAt dag idx (tightenHiEdge st actA actB) edgeFirst with
          | none => rw [hE1] at hNode; cases hNode
          | some c1 =>
              cases hE2 : verifyEdgeAt dag idx (tightenLoEdge st actA (Nat.succ actB)) edgeSecond with
              | none => rw [hE1, hE2] at hNode; cases hNode
              | some c2 =>
                  rw [hE1, hE2] at hNode
                  dsimp only at hNode
                  rw [nat_ble_iff, natMax_eq] at hNode
                  have hA5 : actA < 5 := lt_of_lt_of_le hAct.1 hK5
                  have hB1 : BoundsInRange (tightenHiEdge st actA actB) := by
                    rcases st with ⟨ni, cl, lo, hi, om⟩
                    dsimp only at hAct
                    refine ⟨hK5, fun i hiLt => ?_⟩
                    dsimp only [tightenHiEdge]
                    rw [Tuple5.get_set hi _ hA5 (lt_of_lt_of_le hiLt hK5), natMin_eq]
                    have hP := hBSt.2 i hiLt
                    dsimp only at hP
                    split_ifs <;> omega
                  have hB2 : BoundsInRange (tightenLoEdge st actA (Nat.succ actB)) := by
                    rcases st with ⟨ni, cl, lo, hi, om⟩
                    dsimp only at hAct
                    refine ⟨hK5, fun i hiLt => ?_⟩
                    dsimp only [tightenLoEdge]
                    rw [Tuple5.get_set lo _ hA5 (lt_of_lt_of_le hiLt hK5), natMax_eq]
                    have hP := hBSt.2 i hiLt
                    have hPA := hBSt.2 actA hAct.1
                    dsimp only at hP hPA
                    have hSucc : actB.succ = actB + 1 := rfl
                    rw [hSucc]
                    split_ifs <;> omega
                  have hCert1 := verifyEdgeAt_sound hPrev hB1 hE1
                  have hCert2 := verifyEdgeAt_sound hPrev hB2 hE2
                  rcases st with ⟨ni, cl, lo, hi, om⟩
                  dsimp only [tightenHiEdge, tightenLoEdge] at hCert1 hCert2 ⊢
                  refine ⟨hBSt, fun N c x => ?_⟩
                  rcases hCert1.2 N c x with ⟨p1, hD1, hOk1⟩
                  rcases hCert2.2 N c x with ⟨p2, hD2, hOk2⟩
                  let fA : Fin ni := ⟨actA, hAct.1⟩
                  let qB : Fin cl := ⟨actB, hAct.2⟩
                  refine ⟨.step (x fA) (c qB) p1 p2, by simp [PhaseTree.depth]; omega,
                    fun v hCtx hSem => ?_⟩
                  simp only [PhaseTree.eval]
                  split_ifs with hLt
                  · refine hOk1 v hCtx ⟨hSem.numIns_eq, hSem.chainLen_eq, hSem.k_le,
                      hSem.lo_sound, ?_, hSem.ord_sound⟩
                    intro a q hq
                    dsimp only at hq
                    rw [Tuple5.get_set hi _ hA5 (lt_of_lt_of_le a.isLt hK5), natMin_eq] at hq
                    split_ifs at hq with hEqA
                    · have haE : a = fA := Fin.ext hEqA
                      rw [haE]
                      rcases min_le_iff.mp hq with hOld | hNew
                      · exact hSem.hi_sound fA q hOld
                      · rcases eq_or_lt_of_le hNew with hQEq | hQGt
                        · have hqE : q = qB := Fin.ext hQEq.symm
                          rwa [hqE]
                        · exact lt_trans hLt (hCtx.chainMono qB q hQGt)
                    · exact hSem.hi_sound a q hq
                  · have hNeV : v (c qB) ≠ v (x fA) := fun hE => hCtx.disjCX qB fA (hCtx.injV hE)
                    have hGt : v (c qB) < v (x fA) := by omega
                    refine hOk2 v hCtx ⟨hSem.numIns_eq, hSem.chainLen_eq, hSem.k_le,
                      ?_, hSem.hi_sound, hSem.ord_sound⟩
                    intro a q hq
                    dsimp only at hq
                    rw [Tuple5.get_set lo _ hA5 (lt_of_lt_of_le a.isLt hK5), natMax_eq] at hq
                    split_ifs at hq with hEqA
                    · have haE : a = fA := Fin.ext hEqA
                      rw [haE]
                      rcases lt_max_iff.mp hq with hOld | hNew
                      · exact hSem.lo_sound fA q hOld
                      · rcases Nat.lt_succ_iff_lt_or_eq.mp hNew with hQLt | hQEq
                        · exact lt_trans (hCtx.chainMono q qB hQLt) hGt
                        · have hqE : q = qB := Fin.ext hQEq
                          rwa [hqE]
                    · exact hSem.lo_sound a q hq
        · rw [ite_neg hAct] at hNode
          cases hNode
      · rw [ite_neg hK1Kind] at hNode
        by_cases hK2Kind : Nat.beq kind 2 = true
        · rw [ite_pos hK2Kind] at hNode
          obtain ⟨hLNiLe, hLCl, hBL, hLElem, hLMono, hLSurj, hLSem⟩ :=
            splitSubstate_spec st actA true hBSt
          obtain ⟨hRNiLe, hRCl, hBR, hRElem, hRMono, hRSurj, hRSem⟩ :=
            splitSubstate_spec st actA false hBSt
          rcases hSL : splitSubstate st actA true with ⟨stLeft, origL⟩
          rcases hSR : splitSubstate st actA false with ⟨stRight, origR⟩
          rw [hSL] at hLNiLe hLCl hBL hLElem hLMono hLSurj hLSem hNode
          rw [hSR] at hRNiLe hRCl hBR hRElem hRMono hRSurj hRSem hNode
          dsimp only at hLNiLe hLCl hBL hLElem hLMono hLSurj hLSem hRNiLe hRCl hBR hRElem hRMono hRSurj hRSem hNode
          by_cases hSep : (Nat.ble 1 stLeft.numIns && Nat.ble 1 stRight.numIns &&
              forallLt st.numIns (fun i => forallLt st.numIns (fun j =>
                if hasBit actA i && !hasBit actA j then hasBit (st.ordMask.get i) j
                else true))) = true
          · rw [ite_pos hSep] at hNode
            simp only [Bool.and_eq_true, nat_ble_iff, forallLt_iff] at hSep
            cases hE1 : verifyEdgeAt dag idx stLeft edgeFirst with
            | none => rw [hE1] at hNode; cases hNode
            | some cL =>
                cases hE2 : verifyEdgeAt dag idx stRight edgeSecond with
                | none => rw [hE1, hE2] at hNode; cases hNode
                | some cR =>
                    rw [hE1, hE2] at hNode
                    dsimp only at hNode
                    rw [nat_ble_iff, nat_add_def] at hNode
                    have hCertL := verifyEdgeAt_sound hPrev hBL hE1
                    have hCertR := verifyEdgeAt_sound hPrev hBR hE2
                    rcases stLeft with ⟨niL, clL, loL, hiL, omL⟩
                    rcases stRight with ⟨niR, clR, loR, hiR, omR⟩
                    dsimp only at hLCl hRCl
                    subst hLCl hRCl
                    refine ⟨hBSt, fun N c x => ?_⟩
                    let embL : Fin niL → Fin st.numIns :=
                      fun a => ⟨origL.get a.val, (hLElem a.val a.isLt).1⟩
                    let embR : Fin niR → Fin st.numIns :=
                      fun b => ⟨origR.get b.val, (hRElem b.val b.isLt).1⟩
                    rcases hCertL.2 N c (x ∘ embL) with ⟨pL, hDL, hOkL⟩
                    rcases hCertR.2 N c (x ∘ embR) with ⟨pR, hDR, hOkR⟩
                    let combineOut :
                        ((Fin niL → ℕ) × List (Fin niL)) →
                        ((Fin niR → ℕ) × List (Fin niR)) →
                        ((Fin st.numIns → ℕ) × List (Fin st.numIns)) :=
                      fun outL outR =>
                        (fun u =>
                          match (List.finRange niL).find? (fun a => embL a == u) with
                          | some a => outL.1 a
                          | none =>
                              match (List.finRange niR).find? (fun b => embR b == u) with
                              | some b => outR.1 b
                              | none => 0,
                         outL.2.map embL ++ outR.2.map embR)
                    let pFull := pL.bind (fun outL => pR.mapPayload (combineOut outL))
                    have hPDepth : pFull.depth ≤ bud := by
                      refine le_trans (PhaseTree.depth_bind_le pL
                        (fun outL => pR.mapPayload (combineOut outL)) pR.depth
                        (fun _ => by rw [PhaseTree.depth_mapPayload])) ?_
                      omega
                    refine ⟨pFull, hPDepth, fun v hCtx hSem => ?_⟩
                    dsimp only [pFull]
                    rw [PhaseTree.eval_bind, PhaseTree.eval_mapPayload]
                    obtain ⟨hCtxL, hSemL⟩ := hLSem embL (fun _ => rfl) hCtx hSem
                    obtain ⟨hCtxR, hSemR⟩ := hRSem embR (fun _ => rfl) hCtx hSem
                    have hOutL := hOkL v hCtxL hSemL
                    have hOutR := hOkR v hCtxR hSemR
                    set outL := pL.eval v
                    set outR := pR.eval v
                    have hFindL : ∀ a : Fin niL,
                        (List.finRange niL).find? (fun a' => embL a' == embL a) = some a := by
                      intro a
                      have hEx : ∃ a', (List.finRange niL).find? (fun z => embL z == embL a) = some a' := by
                        rw [← Option.isSome_iff_exists, List.find?_isSome]
                        exact ⟨a, List.mem_finRange a, by simp⟩
                      rcases hEx with ⟨a', ha'⟩
                      have hPred : (embL a' == embL a) = true :=
                        List.find?_some (p := fun z => embL z == embL a) ha'
                      have hEqEmb : embL a' = embL a := of_decide_eq_true hPred
                      have hEqIdx : a' = a := by
                        by_contra hNe
                        rcases lt_trichotomy a'.val a.val with hLt | hEqV | hGt
                        · have := hLMono a'.val a.val hLt a.isLt
                          have hV := congrArg Fin.val hEqEmb
                          dsimp [embL] at hV; omega
                        · exact hNe (Fin.ext hEqV)
                        · have := hLMono a.val a'.val hGt a'.isLt
                          have hV := congrArg Fin.val hEqEmb
                          dsimp [embL] at hV; omega
                      rwa [hEqIdx] at ha'
                    have hFindLNone : ∀ u : Fin st.numIns, hasBit actA u.val = false →
                        (List.finRange niL).find? (fun a => embL a == u) = none := by
                      intro u huF
                      rw [List.find?_eq_none]
                      intro a _ hEqB
                      have hEq : embL a = u := of_decide_eq_true hEqB
                      have hBitTrue : hasBit actA (embL a).val = true := (hLElem a.val a.isLt).2
                      rw [hEq, huF] at hBitTrue
                      cases hBitTrue
                    have hFindR : ∀ b : Fin niR,
                        (List.finRange niR).find? (fun b' => embR b' == embR b) = some b := by
                      intro b
                      have hEx : ∃ b', (List.finRange niR).find? (fun z => embR z == embR b) = some b' := by
                        rw [← Option.isSome_iff_exists, List.find?_isSome]
                        exact ⟨b, List.mem_finRange b, by simp⟩
                      rcases hEx with ⟨b', hb'⟩
                      have hPred : (embR b' == embR b) = true :=
                        List.find?_some (p := fun z => embR z == embR b) hb'
                      have hEqEmb : embR b' = embR b := of_decide_eq_true hPred
                      have hEqIdx : b' = b := by
                        by_contra hNe
                        rcases lt_trichotomy b'.val b.val with hLt | hEqV | hGt
                        · have := hRMono b'.val b.val hLt b.isLt
                          have hV := congrArg Fin.val hEqEmb
                          dsimp [embR] at hV; omega
                        · exact hNe (Fin.ext hEqV)
                        · have := hRMono b.val b'.val hGt b'.isLt
                          have hV := congrArg Fin.val hEqEmb
                          dsimp [embR] at hV; omega
                      rwa [hEqIdx] at hb'
                    have hSlotSpec : ∀ u : Fin st.numIns,
                        (∃ a : Fin niL, embL a = u ∧ (combineOut outL outR).1 u = outL.1 a) ∨
                        (∃ b : Fin niR, embR b = u ∧ (combineOut outL outR).1 u = outR.1 b) := by
                      intro u
                      cases hBitU : hasBit actA u.val with
                      | true =>
                          rcases hLSurj u.val u.isLt hBitU with ⟨aVal, haLt, haEq⟩
                          let a : Fin niL := ⟨aVal, haLt⟩
                          have hEU : embL a = u := Fin.ext haEq
                          refine Or.inl ⟨a, hEU, ?_⟩
                          dsimp only [combineOut]
                          rw [← hEU, hFindL a]
                      | false =>
                          rcases hRSurj u.val u.isLt hBitU with ⟨bVal, hbLt, hbEq⟩
                          let b : Fin niR := ⟨bVal, hbLt⟩
                          have hEU : embR b = u := Fin.ext hbEq
                          refine Or.inr ⟨b, hEU, ?_⟩
                          dsimp only [combineOut]
                          rw [hFindLNone u hBitU, ← hEU, hFindR b]
                    have hPairComb :
                        (outL.2.map embL ++ outR.2.map embR).Pairwise
                          (fun u w => v (x u) < v (x w)) := by
                      rw [List.pairwise_append]
                      refine ⟨List.pairwise_map.mpr hOutL.ord_pair,
                        List.pairwise_map.mpr hOutR.ord_pair, ?_⟩
                      intro u hu w hw
                      rcases List.mem_map.mp hu with ⟨a, _, rfl⟩
                      rcases List.mem_map.mp hw with ⟨b, _, rfl⟩
                      have hBA : hasBit actA (embL a).val = true := (hLElem a.val a.isLt).2
                      have hBB : hasBit actA (embR b).val = false := (hRElem b.val b.isLt).2
                      have hCross := hSep.2 (embL a).val (embL a).isLt (embR b).val (embR b).isLt
                      simp [hBA, hBB] at hCross
                      exact hSem.ord_sound (embL a) (embR b) hCross
                    have hLenComb : (outL.2.map embL ++ outR.2.map embR).length = st.numIns := by
                      set combList := outL.2.map embL ++ outR.2.map embR
                      have hNodup : combList.Nodup := by
                        rw [List.Nodup]
                        exact hPairComb.imp (fun hLt hEq => by subst hEq; exact lt_irrefl _ hLt)
                      have hAllMem : ∀ u : Fin st.numIns, u ∈ combList := by
                        intro u
                        rcases hSlotSpec u with ⟨a, rfl, _⟩ | ⟨b, rfl, _⟩
                        · exact List.mem_append_left _ (List.mem_map_of_mem (hOutL.ord_mem a))
                        · exact List.mem_append_right _ (List.mem_map_of_mem (hOutR.ord_mem b))
                      have hUniv : combList.toFinset = Finset.univ := by
                        ext u; simp [hAllMem u]
                      calc
                        combList.length = combList.toFinset.card :=
                          (List.toFinset_card_of_nodup hNodup).symm
                        _ = (Finset.univ : Finset (Fin st.numIns)).card := by rw [hUniv]
                        _ = st.numIns := Fintype.card_fin st.numIns
                    refine ⟨?_, ?_, ?_, hLenComb, hPairComb⟩
                    · intro u
                      rcases hSlotSpec u with ⟨a, _, hEqS⟩ | ⟨b, _, hEqS⟩
                      · rw [hEqS]; exact hOutL.slot_le a
                      · rw [hEqS]; exact hOutR.slot_le b
                    · intro u q hq
                      rcases hSlotSpec u with ⟨a, rfl, hEqS⟩ | ⟨b, rfl, hEqS⟩
                      · rw [hEqS] at hq; exact hOutL.slot_lt a q hq
                      · rw [hEqS] at hq; exact hOutR.slot_lt b q hq
                    · intro u q hq
                      rcases hSlotSpec u with ⟨a, rfl, hEqS⟩ | ⟨b, rfl, hEqS⟩
                      · rw [hEqS] at hq; exact hOutL.slot_ge a q hq
                      · rw [hEqS] at hq; exact hOutR.slot_ge b q hq
          · rw [ite_neg hSep] at hNode
            cases hNode
        · rw [ite_neg hK2Kind] at hNode
          cases hNode

lemma verifyRange_zero_sound {dag : StaticTrie} {numNodes : ℕ}
    (hRange : verifyRange dag 0 numNodes = true) :
    ∀ idx < numNodes, ∀ p, StaticTrie.lookup trieFuel dag idx = some p →
      CertifiedState (unpackStateOnly p) (unpackBudOnly p) := by
  intro idx
  induction idx using Nat.strong_induction_on with
  | h i ih =>
      intro hiLt
      have hNode : verifyNodeAt dag i = true := verifyRange_at hRange (Nat.zero_le i) (by omega)
      exact verifyNodeAt_sound (fun j hj => ih j hj (lt_trans hj hiLt)) hNode

/-! ## Root Assembly to `BatchInsertable m k d` -/

def assemblePrefix (m k : ℕ) (slot : Fin k → ℕ) (ord : List (Fin k)) : ℕ → List (Fin (m + k))
  | 0 => (ord.filter (fun a => decide (slot a = 0))).map (Fin.natAdd m)
  | s + 1 =>
      if hs : s < m then
        assemblePrefix m k slot ord s ++
          [Fin.castAdd k ⟨s, hs⟩] ++
          (ord.filter (fun a => decide (slot a = s + 1))).map (Fin.natAdd m)
      else
        assemblePrefix m k slot ord s

lemma assemblePrefix_spec {m k : ℕ} {v : Fin (m + k) → ℤ}
    (hOrd : ChainOrdered m k v)
    {slot : Fin k → ℕ} {ord : List (Fin k)}
    (hOut : ValidOutcome v (Fin.castAdd k) (Fin.natAdd m) (slot, ord)) :
    ∀ s ≤ m,
      (∀ q : Fin m, Fin.castAdd k q ∈ assemblePrefix m k slot ord s ↔ q.val < s) ∧
      (∀ a : Fin k, Fin.natAdd m a ∈ assemblePrefix m k slot ord s ↔ slot a ≤ s) ∧
      (assemblePrefix m k slot ord s).Pairwise (fun u w => v u < v w) := by
  intro s
  induction s with
  | zero =>
      intro _
      refine ⟨?_, ?_, ?_⟩
      · intro q
        simp only [assemblePrefix, List.mem_map, List.mem_filter]
        constructor
        · rintro ⟨a, _, hEq⟩
          have hV := congrArg Fin.val hEq
          simp at hV; omega
        · intro hLt
          omega
      · intro a
        simp only [assemblePrefix, List.mem_map, List.mem_filter, decide_eq_true_eq, Nat.le_zero]
        constructor
        · rintro ⟨a', ⟨_, hS⟩, hEq⟩
          have hA : a' = a := by
            have hV := congrArg Fin.val hEq; simp at hV; exact Fin.ext (by omega)
          rwa [← hA]
        · intro hS
          exact ⟨a, ⟨hOut.ord_mem a, hS⟩, rfl⟩
      · simp only [assemblePrefix, List.pairwise_map]
        exact hOut.ord_pair.filter _
  | succ s' ih =>
      intro hsLe
      have hsLt : s' < m := by omega
      obtain ⟨hMemC, hMemX, hPairPrev⟩ := ih (by omega)
      simp only [assemblePrefix, hsLt, ↓reduceDIte]
      set pref := assemblePrefix m k slot ord s'
      set cCur := Fin.castAdd k ⟨s', hsLt⟩
      set buck := (ord.filter (fun a => decide (slot a = s' + 1))).map (Fin.natAdd m)
      have hCharPref : ∀ u ∈ pref,
          (∃ q : Fin m, q.val < s' ∧ u = Fin.castAdd k q) ∨
          (∃ a : Fin k, slot a ≤ s' ∧ u = Fin.natAdd m a) := by
        intro u hu
        by_cases hVal : u.val < m
        · let q : Fin m := ⟨u.val, hVal⟩
          have huEq : u = Fin.castAdd k q := Fin.ext rfl
          rw [huEq] at hu
          exact Or.inl ⟨q, (hMemC q).mp hu, huEq⟩
        · let a : Fin k := ⟨u.val - m, by omega⟩
          have huEq : u = Fin.natAdd m a := Fin.ext (by simp [a]; omega)
          rw [huEq] at hu
          exact Or.inr ⟨a, (hMemX a).mp hu, huEq⟩
      have hPrefLtCur : ∀ u ∈ pref, v u < v cCur := by
        intro u hu
        rcases hCharPref u hu with ⟨q, hqLt, rfl⟩ | ⟨a, haLe, rfl⟩
        · exact hOrd q ⟨s', hsLt⟩ hqLt
        · exact hOut.slot_ge a ⟨s', hsLt⟩ haLe
      have hCurLtBuck : ∀ w ∈ buck, v cCur < v w := by
        intro w hw
        rcases List.mem_map.mp hw with ⟨a, haFilt, rfl⟩
        rw [List.mem_filter, decide_eq_true_eq] at haFilt
        exact hOut.slot_lt a ⟨s', hsLt⟩ (by dsimp; omega)
      refine ⟨?_, ?_, ?_⟩
      · intro q
        simp only [List.mem_append, List.mem_singleton, hMemC q]
        have hNotBuck : Fin.castAdd k q ∉ buck := by
          dsimp [buck]
          rw [List.mem_map]
          rintro ⟨a, _, hEq⟩
          have hV := congrArg Fin.val hEq; simp at hV; omega
        have hEqCur : (Fin.castAdd k q = cCur) ↔ q.val = s' := by
          constructor
          · intro h; have hV := congrArg Fin.val h; simpa [cCur] using hV
          · intro h; exact Fin.ext (by simp [cCur, h])
        simp only [hNotBuck, or_false, hEqCur]
        omega
      · intro a
        simp only [List.mem_append, List.mem_singleton, hMemX a]
        have hNeCur : Fin.natAdd m a ≠ cCur := by
          intro h; have hV := congrArg Fin.val h; simp [cCur] at hV; omega
        have hInBuck : Fin.natAdd m a ∈ buck ↔ slot a = s' + 1 := by
          dsimp [buck]
          simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
          constructor
          · rintro ⟨a', ⟨_, hS⟩, hEq⟩
            have hA : a' = a := by
              have hV := congrArg Fin.val hEq; simp at hV; exact Fin.ext (by omega)
            rwa [← hA]
          · intro hS
            exact ⟨a, ⟨hOut.ord_mem a, hS⟩, rfl⟩
        simp only [hNeCur, or_false, hInBuck]
        omega
      · rw [List.pairwise_append]
        refine ⟨?_, ?_, ?_⟩
        · rw [List.pairwise_append]
          exact ⟨hPairPrev, List.pairwise_singleton _ _,
            fun u hu w hw => by rw [List.mem_singleton.mp hw]; exact hPrefLtCur u hu⟩
        · dsimp [buck]
          rw [List.pairwise_map]
          exact hOut.ord_pair.filter _
        · intro u hu w hw
          rcases List.mem_append.mp hu with huPref | huSing
          · exact lt_trans (hPrefLtCur u huPref) (hCurLtBuck w hw)
          · rw [List.mem_singleton.mp huSing]
            exact hCurLtBuck w hw

lemma initHi5_get_of_lt {m k i : ℕ} (hi : i < k) (hk : k ≤ 5) :
    (initHi5 m k).get i = m := by
  rcases i with _ | _ | _ | _ | _ | _
  · have h1 : Nat.ble 1 k = true := nat_ble_iff.mpr (by omega)
    simp [initHi5, Tuple5.get, h1]
  · have h2 : Nat.ble 2 k = true := nat_ble_iff.mpr (by omega)
    simp [initHi5, Tuple5.get, h2]
  · have h3 : Nat.ble 3 k = true := nat_ble_iff.mpr (by omega)
    simp [initHi5, Tuple5.get, h3]
  · have h4 : Nat.ble 4 k = true := nat_ble_iff.mpr (by omega)
    simp [initHi5, Tuple5.get, h4]
  · have h5 : Nat.ble 5 k = true := nat_ble_iff.mpr (by omega)
    simp [initHi5, Tuple5.get, h5]
  · omega

lemma batchInsertable_of_certifiedRoot {m k d : ℕ}
    (hCert : CertifiedState (initialRootState m k) d) :
    BatchInsertable m k d := by
  have hK5 : k ≤ 5 := hCert.1.1
  rcases hCert.2 (m + k) (Fin.castAdd k) (Fin.natAdd m) with ⟨p, hDepth, hOk⟩
  let t : CompTree (m + k) :=
    (p.mapPayload (fun out => CompTree.leaf (assemblePrefix m k out.1 out.2 m))).toCompTree
  refine ⟨t, ?_, ?_⟩
  · intro v hInj hOrd
    dsimp only [t]
    rw [PhaseTree.eval_toCompTree, PhaseTree.eval_mapPayload]
    dsimp only [CompTree.eval]
    have hCtx : ValidCtx v (Fin.castAdd k) (Fin.natAdd m) := by
      refine ⟨hInj, hOrd, ?_, ?_⟩
      · intro a b hab
        have hV := congrArg Fin.val hab; simp at hV; exact Fin.ext (by omega)
      · intro q a hEq
        have hV := congrArg Fin.val hEq; simp at hV; omega
    have hSem : SemHolds v (Fin.castAdd k) (Fin.natAdd m) (initialRootState m k) := by
      refine ⟨rfl, rfl, hK5, ?_, ?_, ?_⟩
      · intro a q hq
        simp [initialRootState] at hq
      · intro a q hq
        have hHiEq : (initialRootState m k).hiBound.get a.val = m :=
          initHi5_get_of_lt a.isLt hK5
        rw [hHiEq] at hq
        exact absurd hq (not_le_of_gt q.isLt)
      · intro a b hBit
        simp [initialRootState] at hBit
    have hOut := hOk v hCtx hSem
    obtain ⟨hMemC, hMemX, hPair⟩ := assemblePrefix_spec hOrd hOut m (le_refl m)
    set resList := assemblePrefix m k (p.eval v).1 (p.eval v).2 m
    have hAllMem : ∀ u : Fin (m + k), u ∈ resList := by
      intro u
      by_cases hLt : u.val < m
      · let q : Fin m := ⟨u.val, hLt⟩
        have huE : u = Fin.castAdd k q := Fin.ext rfl
        rw [huE]
        exact (hMemC q).mpr q.isLt
      · let a : Fin k := ⟨u.val - m, by omega⟩
        have huE : u = Fin.natAdd m a := Fin.ext (by simp [a]; omega)
        rw [huE]
        exact (hMemX a).mpr (hOut.slot_le a)
    have hNodup : resList.Nodup := by
      rw [List.Nodup]
      exact hPair.imp (fun hLt hEq => by subst hEq; exact lt_irrefl _ hLt)
    have hUniv : resList.toFinset = Finset.univ := by
      ext u; simp [hAllMem u]
    have hLen : resList.length = m + k := by
      calc
        resList.length = resList.toFinset.card := (List.toFinset_card_of_nodup hNodup).symm
        _ = (Finset.univ : Finset (Fin (m + k))).card := by rw [hUniv]
        _ = m + k := Fintype.card_fin (m + k)
    exact ⟨perm_finRange_of_length_and_pairwise hLen hPair, hPair⟩
  · dsimp only [t]
    rw [PhaseTree.depth_toCompTree_leaf]
    exact hDepth

/-- **Pure-Kernel Quotient-DAG Soundness Theorem**:
if all `numNodes` nodes in `dag` pass `verifyRange dag 0 numNodes = true` and root node `rootIdx`
passes `verifyRootOfDag dag numNodes rootIdx packedRootMorph m k d = true`, then `k` unordered
elements can be batch-inserted into a sorted `m`-element chain in at most `d` comparisons. -/
theorem verifyQuotientDag_sound {dag : StaticTrie} {numNodes rootIdx packedRootMorph m k d : ℕ}
    (hRange : verifyRange dag 0 numNodes = true)
    (hRoot : verifyRootOfDag dag numNodes rootIdx packedRootMorph m k d = true) :
    BatchInsertable m k d := by
  unfold verifyRootOfDag at hRoot
  simp only [Bool.and_eq_true, nat_ble_iff] at hRoot
  rcases hRoot with ⟨⟨⟨_, hK5⟩, hRootLt⟩, hRest⟩
  cases hLook : StaticTrie.lookup trieFuel dag rootIdx with
  | none => simp [hLook] at hRest
  | some rootPacked =>
      simp only [hLook, Bool.and_eq_true, nat_ble_iff] at hRest
      have hCertNode : CertifiedState (unpackStateOnly rootPacked) (unpackBudOnly rootPacked) :=
        verifyRange_zero_sound hRange rootIdx hRootLt rootPacked hLook
      have hBInit : BoundsInRange (initialRootState m k) := by
        refine ⟨hK5, fun i hi => ?_⟩
        dsimp [initialRootState]
        rw [Tuple5.get_zero, initHi5_get_of_lt (show i < k from hi) hK5]
        exact ⟨Nat.zero_le m, le_refl m⟩
      have hCertInit : CertifiedState (initialRootState m k) (unpackBudOnly rootPacked) :=
        certifiedState_of_checkMorphismBool hBInit hCertNode hRest.2
      exact batchInsertable_of_certifiedRoot (hCertInit.mono hRest.1)

end TruthMines.MinimumComparisonSorting
