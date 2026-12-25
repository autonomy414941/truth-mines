module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import TruthMines.Core.Complexity.ACC.Circuit
public import TruthMines.Core.Complexity.ACC.NormalForm
public import TruthMines.Core.Complexity.SwitchingLemma.Switching

/-!
# Depth reduction for `AC⁰` circuits and `PARITY ∉ AC⁰`

Using the merged circuit model `TruthMines.Core.Complexity.ACC.Circuit` (restricted to circuits
with no `MOD` gates, i.e., `NOT` and unbounded fan-in `AND`/`OR` gates), we prove:

1. **Inductive depth collapse** (`depth_collapse`): under a suitable surviving restriction
   leaving `ℓ` free variables, any depth-`d` `AC⁰` circuit with fewer than `2 ^ t` `AND`/`OR` gates
   collapses to a decision tree of depth at most `t` (when `n ≥ 17 * (16 * t + 1) ^ (d - 1) * ℓ`).
2. **Counting lower bound for parity (tight exponent up to constants)** (`parity_andOrCount_lower_bound`): any
   depth-`≤ d` (`d ≥ 2`) `AC⁰` circuit computing `parity` on `n ≥ 17 * (16 * t + 1) ^ (d - 2) * (t + 1)`
   inputs has at least `2 ^ t` `AND`/`OR` gates (and hence total size at least `2 ^ t`).
3. **Exponential lower bound** (`parity_exponential_andOrCount`,
   `parity_exponential_size`): for fixed depth `d ≥ 2` and `n ≥ 68 ^ (d - 1)`, every
   depth-`≤ d` `AC⁰` circuit computing `parity` has size at least
   `2 ^ (n ^ (1 / (d - 1)) / 34)`.
4. **Asymptotic separation** (`parity_not_in_AC0`): for every constant depth `d` and polynomial
   exponent `c`, there is `N` such that for all `n ≥ N`, no `AC⁰` circuit of depth `≤ d` and size
   `≤ n ^ c` computes `parity` on `n` inputs.
5. **Non-vacuity** (`parity_depth_two_ac0_circuits`): depth-`≤ 2` `AC⁰` circuits computing `parity`
   exist (via `ACC.dnf`) and every one of them has at least `2 ^ t` `AND`/`OR` gates whenever
   `n ≥ 17 * (t + 1)`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Complexity.SwitchingLemma

open TruthMines.Core.Complexity.ACC

/-! ### `AC⁰` circuits (the `MOD`-free fragment of `ACC.Circuit`) -/

/-- A gate belongs to `AC⁰` when it is `NOT`, `AND`, or `OR` (not `MOD`). -/
def isAC0Gate {m n s : ℕ} : Gate m n s → Prop
  | .mod _ _ _ => False
  | _ => True

/-- A gate DAG belongs to `AC⁰` when none of its gates is a `MOD` gate. -/
def isAC0Dag {m n : ℕ} : {s : ℕ} → Dag m n s → Prop
  | 0, .nil => True
  | _ + 1, .snoc prev g => isAC0Dag prev ∧ isAC0Gate g

/-- A circuit belongs to `AC⁰` when its DAG uses only `NOT`, `AND`, and `OR` gates. -/
def isAC0Circuit {m n : ℕ} (C : Circuit m n) : Prop :=
  isAC0Dag C.dag

/-- Retrieve gate `i` from a gate DAG. -/
def gateAt {m n : ℕ} : {s : ℕ} → Dag m n s → (i : Fin s) → Gate m n i.1
  | 0, .nil, i => i.elim0
  | _ + 1, .snoc prev g, i =>
      Fin.lastCases g (fun j => gateAt prev j) i

/-- `true` iff gate `i` in `d` is an `AND` or `OR` gate. -/
def isAndOrGate {m n s : ℕ} : Gate m n s → Bool
  | .and _ _ => true
  | .or _ _ => true
  | _ => false

def isAndOrAt {m n : ℕ} : {s : ℕ} → Dag m n s → Fin s → Bool
  | 0, .nil, i => i.elim0
  | _ + 1, .snoc prev g, i =>
      Fin.lastCases (isAndOrGate g) (fun j => isAndOrAt prev j) i

lemma isAndOrAt_eq_match {m n : ℕ} : {s : ℕ} → (d : Dag m n s) → (i : Fin s) →
    isAndOrAt d i = isAndOrGate (gateAt d i)
  | 0, .nil, i => i.elim0
  | _ + 1, .snoc prev g, i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [isAndOrAt, gateAt, Fin.lastCases_last]
    · simp only [isAndOrAt, gateAt, Fin.lastCases_castSucc]
      exact isAndOrAt_eq_match prev j

lemma isAC0_gateAt {m n : ℕ} : {s : ℕ} → (d : Dag m n s) → isAC0Dag d →
    ∀ i : Fin s, isAC0Gate (gateAt d i)
  | 0, .nil, _, i => i.elim0
  | _ + 1, .snoc prev g, h, i =>
      Fin.lastCases (by simpa [gateAt] using h.2) (fun j => by simpa [gateAt] using isAC0_gateAt prev h.1 j) i

lemma card_isAndOrAt_eq {m n : ℕ} :
    {s : ℕ} → (d : Dag m n s) →
      (Finset.univ.filter fun i : Fin s => isAndOrAt d i = true).card = d.andOrCount
  | 0, .nil => by simp [Dag.andOrCount]
  | s + 1, .snoc prev g => by
    have hsplit :
        (Finset.univ.filter fun i : Fin (s + 1) => isAndOrAt (Dag.snoc prev g) i = true).card =
          (Finset.univ.filter fun j : Fin s => isAndOrAt prev j = true).card + g.andOr := by
      have hcast :
          ∑ j : Fin s, (if isAndOrAt (Dag.snoc prev g) j.castSucc = true then 1 else 0) =
            (Finset.univ.filter fun j : Fin s => isAndOrAt prev j = true).card := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun j _ => by
          have h1 : isAndOrAt (Dag.snoc prev g) j.castSucc = isAndOrAt prev j := by
            simp only [isAndOrAt, Fin.lastCases_castSucc]
          rw [h1]
      have hsum :
          (Finset.univ.filter fun i : Fin (s + 1) =>
              isAndOrAt (Dag.snoc prev g) i = true).card =
            ∑ i : Fin (s + 1), if isAndOrAt (Dag.snoc prev g) i = true then 1 else 0 :=
        Finset.card_filter _ _
      rw [hsum, Fin.sum_univ_castSucc, ← hcast]
      congr 1
      cases g <;> simp [isAndOrAt, isAndOrGate, Gate.andOr]
    rw [hsplit, card_isAndOrAt_eq prev, Dag.andOrCount]

/-- Evaluation of a wire (input variable or gate) in a DAG `d`. -/
def evalWire {m n s : ℕ} (d : Dag m n s) (x : Fin n → Bool) (w : Wire n s) : Bool :=
  Sum.elim x (d.eval x) w

/-- Depth of a wire (input variable or gate) in a DAG `d`. -/
def depthWire {m n s : ℕ} (d : Dag m n s) (w : Wire n s) : ℕ :=
  Sum.elim (fun _ => 0) d.depth w

/-- Lift a wire available before gate `i` into a wire available before gate `s` (for `i ≤ s`). -/
def liftWire {n i s : ℕ} (h : i ≤ s) : Wire n i → Wire n s
  | .inl v => .inl v
  | .inr j => .inr ⟨j.1, lt_of_lt_of_le j.2 h⟩

private lemma eval_eq_gateAt {m n : ℕ} :
    {s : ℕ} → (d : Dag m n s) → (x : Fin n → Bool) → (i : Fin s) →
      d.eval x i =
        (gateAt d i).eval fun w => evalWire d x (liftWire (Nat.le_of_lt i.2) w)
  | 0, .nil, _, i => i.elim0
  | _ + 1, .snoc prev g, x, i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Dag.eval, Dag.run_snoc_last, gateAt, Fin.lastCases_last]
      congr 1
      funext w
      cases w with
      | inl v => simp [evalWire, liftWire]
      | inr k =>
        simp only [evalWire, liftWire, Sum.elim_inr]
        exact (Dag.run_snoc_castSucc x _ prev g k).symm
    · simp only [Dag.eval, Dag.run_snoc_castSucc, gateAt, Fin.lastCases_castSucc]
      change prev.eval x j = _
      rw [eval_eq_gateAt prev x j]
      congr 1
      funext w
      cases w with
      | inl v => simp [evalWire, liftWire]
      | inr k =>
        simp only [evalWire, liftWire, Sum.elim_inr]
        exact (Dag.run_snoc_castSucc x _ prev g ⟨k.1, lt_of_lt_of_le k.2 (Nat.le_of_lt j.2)⟩).symm

private lemma depth_eq_gateAt {m n : ℕ} :
    {s : ℕ} → (d : Dag m n s) → (i : Fin s) →
      d.depth i =
        (gateAt d i).depth fun w => depthWire d (liftWire (Nat.le_of_lt i.2) w)
  | 0, .nil, i => i.elim0
  | _ + 1, .snoc prev g, i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Dag.depth, Dag.run_snoc_last, gateAt, Fin.lastCases_last]
      congr 1
      funext w
      cases w with
      | inl v => simp [depthWire, liftWire]
      | inr k =>
        simp only [depthWire, liftWire, Sum.elim_inr]
        exact (Dag.run_snoc_castSucc _ _ prev g k).symm
    · simp only [Dag.depth, Dag.run_snoc_castSucc, gateAt, Fin.lastCases_castSucc]
      change prev.depth j = _
      rw [depth_eq_gateAt prev j]
      congr 1
      funext w
      cases w with
      | inl v => simp [depthWire, liftWire]
      | inr k =>
        simp only [depthWire, liftWire, Sum.elim_inr]
        exact (Dag.run_snoc_castSucc _ _ prev g ⟨k.1, lt_of_lt_of_le k.2 (Nat.le_of_lt j.2)⟩).symm

/-! ### Decision-tree representability and restriction closure -/

/-- `HasDT f k` states that Boolean function `f` is computed by a decision tree of depth `≤ k`. -/
def HasDT {n : ℕ} (f : (Fin n → Bool) → Bool) (k : ℕ) : Prop :=
  ∃ dt : DT n, dt.depth ≤ k ∧ ∀ x, dt.eval x = f x

/-- Specialize a decision tree by a restriction `σ`, pruning fixed branches. -/
def restrictDT {n : ℕ} : DT n → Restriction n → DT n
  | .leaf b, _ => .leaf b
  | .query i yes no, σ =>
      match σ i with
      | some true => restrictDT yes σ
      | some false => restrictDT no σ
      | none => .query i (restrictDT yes σ) (restrictDT no σ)

private lemma eval_restrictDT {n : ℕ} (dt : DT n) (σ : Restriction n) (x : Fin n → Bool) :
    (restrictDT dt σ).eval x = dt.eval (apply σ x) := by
  induction dt with
  | leaf b => simp [restrictDT, DT.eval]
  | query i yes no ihy ihn =>
    cases hσ : σ i with
    | none =>
      simp only [restrictDT, hσ, DT.eval, apply, Option.getD_none, ihy, ihn]
    | some b =>
      cases b <;> simp [restrictDT, hσ, DT.eval, apply, ihy, ihn]

private lemma depth_restrictDT_le {n : ℕ} (dt : DT n) (σ : Restriction n) :
    (restrictDT dt σ).depth ≤ dt.depth := by
  induction dt with
  | leaf b => simp [restrictDT, DT.depth]
  | query i yes no ihy ihn =>
    cases hσ : σ i with
    | none =>
      simp only [restrictDT, hσ, DT.depth]
      exact Nat.succ_le_succ (max_le_max ihy ihn)
    | some b =>
      cases b
      · simp only [restrictDT, hσ, DT.depth]; exact ihn.trans ((le_max_right _ _).trans (Nat.le_succ _))
      · simp only [restrictDT, hσ, DT.depth]; exact ihy.trans ((le_max_left _ _).trans (Nat.le_succ _))

private lemma hasDT_mono {n : ℕ} {f : (Fin n → Bool) → Bool} {k k' : ℕ}
    (h : HasDT f k) (hkk : k ≤ k') : HasDT f k' := by
  rcases h with ⟨dt, hd, he⟩
  exact ⟨dt, hd.trans hkk, he⟩

private lemma hasDT_not {n : ℕ} {f : (Fin n → Bool) → Bool} {k : ℕ}
    (h : HasDT f k) : HasDT (fun x => !f x) k := by
  rcases h with ⟨dt, hd, he⟩
  exact ⟨dt.negate, by simpa using hd, fun x => by simp [he x]⟩

private lemma hasDT_restrict_of_restricts {n : ℕ} {f : (Fin n → Bool) → Bool}
    {ρ σ : Restriction n} {k : ℕ} (hr : restricts ρ σ) (h : HasDT (restrictFn ρ f) k) :
    HasDT (restrictFn σ f) k := by
  rcases h with ⟨dt, hd, he⟩
  refine ⟨restrictDT dt σ, (depth_restrictDT_le dt σ).trans hd, fun x => ?_⟩
  rw [eval_restrictDT dt, he (apply σ x), restrictFn, restrictFn, apply_eq_of_restricts hr]

private lemma hasDT_input {n : ℕ} (ρ : Restriction n) (i : Fin n) :
    HasDT (restrictFn ρ fun x => x i) 1 := by
  cases hρ : ρ i with
  | none =>
    refine ⟨.query i (.leaf true) (.leaf false), by simp [DT.depth], fun x => ?_⟩
    simp only [DT.eval, restrictFn, apply, hρ, Option.getD_none]
    cases x i <;> simp
  | some b =>
    refine ⟨.leaf b, by simp [DT.depth], fun x => ?_⟩
    simp [DT.eval, restrictFn, apply, hρ]

private lemma exists_dnf_of_hasDT {n : ℕ} {f : (Fin n → Bool) → Bool} {k : ℕ}
    (h : HasDT f k) : ∃ F : DNF n, HasWidth F k ∧ ∀ x, evalDNF F x = f x := by
  rcases h with ⟨dt, hd, he⟩
  exact ⟨dt.toDNF, hasWidth_mono (DT.hasWidth_toDNF dt) hd, fun x => (DT.evalDNF_toDNF dt x).trans (he x)⟩

private lemma exists_dnf_or_list {n r k : ℕ} {fs : Fin r → (Fin n → Bool) → Bool}
    (h : ∀ j, HasDT (fs j) k) :
    ∃ F : DNF n, HasWidth F k ∧ ∀ x, evalDNF F x = decide (∃ j, fs j x = true) := by
  choose Fs hFw hFe using fun j => exists_dnf_of_hasDT (h j)
  refine ⟨(List.finRange r).flatMap Fs, ?_, ?_⟩
  · intro T hT
    rcases List.mem_flatMap.mp hT with ⟨j, _, hj⟩
    exact hFw j T hj
  · intro x
    cases hd : decide (∃ j, fs j x = true)
    · simp only [decide_eq_false_iff_not, not_exists] at hd
      simp only [evalDNF, List.any_eq_false, List.mem_flatMap]
      rintro T ⟨j, _, hj⟩
      have hfalse : evalDNF (Fs j) x = false := by
        rw [hFe j x]
        cases hfj : fs j x <;> simp_all
      exact List.any_eq_false.mp hfalse T hj
    · simp only [decide_eq_true_eq] at hd
      rcases hd with ⟨j, hj⟩
      have htrue : evalDNF (Fs j) x = true := by rw [hFe j x, hj]
      rcases List.any_eq_true.mp htrue with ⟨T, hT, hTe⟩
      exact List.any_eq_true.mpr ⟨T, List.mem_flatMap.mpr ⟨j, List.mem_finRange j, hT⟩, hTe⟩

private lemma exists_cnf_and_list {n r k : ℕ} {fs : Fin r → (Fin n → Bool) → Bool}
    (h : ∀ j, HasDT (fs j) k) :
    ∃ G : CNF n, HasWidth G k ∧ ∀ x, evalCNF G x = decide (∀ j, fs j x = true) := by
  have hneg : ∀ j, HasDT (fun x => !fs j x) k := fun j => hasDT_not (h j)
  rcases exists_dnf_or_list hneg with ⟨F, hFw, hFe⟩
  refine ⟨dualDNF F, hasWidth_dualDNF hFw, fun x => ?_⟩
  rw [evalCNF_eq_not_evalDNF_dualDNF]
  have hdd : dualDNF (dualDNF F) = F := by
    simp [dualDNF, List.map_map, Function.comp_def]
  rw [hdd, hFe x]
  by_cases hall : ∀ j, fs j x = true
  · have hno : ¬ ∃ j, (!fs j x) = true := by
      rintro ⟨j, hj⟩; simp [hall j] at hj
    rw [decide_eq_false hno, decide_eq_true hall]; rfl
  · have hyes : ∃ j, (!fs j x) = true := by
      push Not at hall
      rcases hall with ⟨j, hj⟩
      refine ⟨j, ?_⟩
      cases hfj : fs j x <;> simp_all
    rw [decide_eq_true hyes, decide_eq_false hall]; rfl

/-- Represent an `AND` or `OR` gate whose input wires all have depth-`≤ k` decision trees under
`ρ` as a width-`k` DNF computing either the gate or its negation. -/
private lemma gate_to_width_dnf {m n s k : ℕ} (d : Dag m n s) (ρ : Restriction n)
    (i : Fin s) (hgate : isAndOrAt d i = true)
    (hinputs : ∀ w : Wire n i.1,
      depthWire d (liftWire (Nat.le_of_lt i.2) w) < d.depth i →
      HasDT (restrictFn ρ (fun x => evalWire d x (liftWire (Nat.le_of_lt i.2) w))) k) :
    ∃ (neg : Bool) (F : DNF n), HasWidth F k ∧
      ∀ x, evalDNF F x = xor neg (d.eval (apply ρ x) i) := by
  have hdep_eq := depth_eq_gateAt d i
  have heval_eq : ∀ x, d.eval x i =
      (gateAt d i).eval fun w => evalWire d x (liftWire (Nat.le_of_lt i.2) w) :=
    fun x => eval_eq_gateAt d x i
  cases hg : gateAt d i with
  | not w =>
    exfalso
    have := isAndOrAt_eq_match d i
    rw [hg, hgate] at this
    simp [isAndOrGate] at this
  | mod A r ws =>
    exfalso
    have := isAndOrAt_eq_match d i
    rw [hg, hgate] at this
    simp [isAndOrGate] at this
  | or r ws =>
    have hws : ∀ a : Fin r,
        HasDT (restrictFn ρ (fun x => evalWire d x (liftWire (Nat.le_of_lt i.2) (ws a)))) k := by
      intro a
      refine hinputs (ws a) ?_
      rw [hdep_eq, hg, Gate.depth]
      exact Nat.lt_succ_of_le (Finset.le_sup (f := fun j =>
        depthWire d (liftWire (Nat.le_of_lt i.2) (ws j))) (Finset.mem_univ a))
    rcases exists_dnf_or_list hws with ⟨F, hFw, hFe⟩
    refine ⟨false, F, hFw, fun x => ?_⟩
    rw [hFe x, Bool.false_xor, heval_eq (apply ρ x), hg, Gate.eval]
    rfl
  | and r ws =>
    have hws : ∀ a : Fin r,
        HasDT (restrictFn ρ (fun x => evalWire d x (liftWire (Nat.le_of_lt i.2) (ws a)))) k := by
      intro a
      refine hinputs (ws a) ?_
      rw [hdep_eq, hg, Gate.depth]
      exact Nat.lt_succ_of_le (Finset.le_sup (f := fun j =>
        depthWire d (liftWire (Nat.le_of_lt i.2) (ws j))) (Finset.mem_univ a))
    rcases exists_cnf_and_list hws with ⟨G, hGw, hGe⟩
    refine ⟨true, dualDNF G, hasWidth_dualDNF hGw, fun x => ?_⟩
    rw [Bool.true_xor, heval_eq (apply ρ x), hg, Gate.eval]
    have h1 := hGe x
    rw [evalCNF_eq_not_evalDNF_dualDNF] at h1
    by_cases hall : ∀ j, evalWire d (apply ρ x) (liftWire (Nat.le_of_lt i.2) (ws j)) = true
    · simp only [restrictFn, hall] at h1 ⊢
      cases hA : evalDNF (dualDNF G) x <;> simp [hA] at h1 ⊢
    · simp only [restrictFn, hall, decide_false] at h1 ⊢
      cases hA : evalDNF (dualDNF G) x <;> simp [hA] at h1 ⊢

/-! ### Inductive depth collapse for `AC⁰` circuits -/

private lemma hasDT_of_not_gate_eq {m n s : ℕ} (d : Dag m n s) (i : Fin s)
    {w : Wire n i.1} (hg : gateAt d i = .not w) :
    d.depth i = depthWire d (liftWire (Nat.le_of_lt i.2) w) ∧
    ∀ x, d.eval x i = !evalWire d x (liftWire (Nat.le_of_lt i.2) w) := by
  constructor
  · rw [depth_eq_gateAt d i, hg, Gate.depth]
  · intro x; rw [eval_eq_gateAt d x i, hg, Gate.eval]

/-- Propagate decision-tree depth bounds through `NOT` gates in topological order. -/
private lemma dag_propagate_nots {m n s k : ℕ} (d : Dag m n s) (hAC0 : isAC0Dag d)
    (ρ : Restriction n) (j : ℕ) (hk : 1 ≤ k)
    (hprev : ∀ w : Wire n s, depthWire d w < j → HasDT (restrictFn ρ (fun x => evalWire d x w)) k)
    (hAO : ∀ i : Fin s, isAndOrAt d i = true → d.depth i = j →
      HasDT (restrictFn ρ (fun x => d.eval x i)) k) :
    ∀ w : Wire n s, depthWire d w ≤ j → HasDT (restrictFn ρ (fun x => evalWire d x w)) k := by
  have hgate : ∀ (r : ℕ), ∀ i : Fin s, i.1 = r → d.depth i ≤ j →
      HasDT (restrictFn ρ (fun x => d.eval x i)) k := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro i hr hd
      by_cases hlt : d.depth i < j
      · exact hprev (.inr i) hlt
      · have heq : d.depth i = j := le_antisymm hd (Nat.le_of_not_lt hlt)
        by_cases hao : isAndOrAt d i = true
        · exact hAO i hao heq
        · have hnot_mod : isAC0Gate (gateAt d i) := isAC0_gateAt d hAC0 i
          cases hg : gateAt d i with
          | mod _ _ _ => simp [hg, isAC0Gate] at hnot_mod
          | and _ _ =>
            exfalso; apply hao; rw [isAndOrAt_eq_match d i, hg]; rfl
          | or _ _ =>
            exfalso; apply hao; rw [isAndOrAt_eq_match d i, hg]; rfl
          | not w =>
            rcases hasDT_of_not_gate_eq d i hg with ⟨hdw, hew⟩
            have hfun : restrictFn ρ (fun x => d.eval x i) =
                fun x => !restrictFn ρ (fun y => evalWire d y (liftWire (Nat.le_of_lt i.2) w)) x := by
              funext x; exact hew (apply ρ x)
            rw [hfun]
            refine hasDT_not ?_
            cases w with
            | inl v =>
              exact hasDT_mono (hasDT_input ρ v) hk
            | inr a =>
              have ha_lt : a.1 < r := by rw [← hr]; exact a.2
              have ha_dep : d.depth ⟨a.1, lt_of_lt_of_le a.2 (Nat.le_of_lt i.2)⟩ ≤ j := by
                change depthWire d (liftWire (Nat.le_of_lt i.2) (.inr a)) ≤ j
                exact hdw.symm.le.trans hd
              exact ih a.1 ha_lt ⟨a.1, lt_of_lt_of_le a.2 (Nat.le_of_lt i.2)⟩ rfl ha_dep
  intro w hw
  cases w with
  | inl v => exact hasDT_mono (hasDT_input ρ v) hk
  | inr i => exact hgate i.1 i rfl hw

private lemma dag_switching_step_le {m n s k t ℓ : ℕ} (d : Dag m n s) (hAC0 : isAC0Dag d)
    (ρ₀ : Restriction n) (j : ℕ) (hk : 1 ≤ k) (hkt : k ≤ t)
    (hprev : ∀ w : Wire n s, depthWire d w < j → HasDT (restrictFn ρ₀ (fun x => evalWire d x w)) k)
    (hsize : d.andOrCount < 2 ^ t)
    (hℓ_lo : t ≤ ℓ) (hℓ_hi : (16 * k + 1) * ℓ ≤ freeCount ρ₀) :
    ∃ ρ ∈ restrictsSet ρ₀ ℓ,
      ∀ w : Wire n s, depthWire d w ≤ j → HasDT (restrictFn ρ (fun x => evalWire d x w)) t := by
  classical
  let layer : Finset (Fin s) :=
    Finset.univ.filter fun i : Fin s => isAndOrAt d i = true ∧ d.depth i = j
  have hlayer_card : layer.card ≤ d.andOrCount := by
    rw [← card_isAndOrAt_eq d]
    exact Finset.card_le_card fun i hi => by
      simp only [layer, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi.1
  have hrep : ∀ i ∈ layer, ∃ (neg : Bool) (F : DNF n), HasWidth F k ∧
      ∀ x, evalDNF F x = xor neg (d.eval (apply ρ₀ x) i) := by
    intro i hi
    simp only [layer, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine gate_to_width_dnf d ρ₀ i hi.1 fun w hw => ?_
    rw [hi.2] at hw
    exact hprev (liftWire (Nat.le_of_lt i.2) w) hw
  let negOf (i : Fin s) : Bool := if h : i ∈ layer then (hrep i h).choose else false
  let dnfOf (i : Fin s) : DNF n := if h : i ∈ layer then (hrep i h).choose_spec.choose else []
  have hwidth : ∀ i ∈ layer, HasWidth (dnfOf i) k := by
    intro i hi; simp only [dnfOf, hi, ↓reduceDIte]; exact (hrep i hi).choose_spec.choose_spec.1
  have heval : ∀ i ∈ layer, ∀ x, evalDNF (dnfOf i) x = xor (negOf i) (d.eval (apply ρ₀ x) i) := by
    intro i hi x; simp only [dnfOf, negOf, hi, ↓reduceDIte]
    exact (hrep i hi).choose_spec.choose_spec.2 x
  let badOf (i : Fin s) : Finset (Restriction n) :=
    (restrictsSet ρ₀ ℓ).filter fun ρ => t ≤ (canonicalDT (dnfOf i) ρ).depth
  have hℓ_le : ℓ ≤ freeCount ρ₀ := by nlinarith
  let total := (restrictsSet ρ₀ ℓ).card
  have htotal_pos : 0 < total := Finset.card_pos.mpr (restrictsSet_nonempty hℓ_le)
  have ht : 1 ≤ t := hk.trans hkt
  have hbad_bound : ∀ i ∈ layer, 2 ^ t * (badOf i).card ≤ total := by
    intro i hi
    have hnat := hastad_switching_nat_bound (dnfOf i) ρ₀ (hwidth i hi) hℓ_le (t := t)
    have hden : 2 * (8 * k * ℓ) ≤ freeCount ρ₀ - ℓ + 1 := by
      have h16 : 2 * (8 * k * ℓ) + ℓ ≤ freeCount ρ₀ := by
        calc 2 * (8 * k * ℓ) + ℓ = (16 * k + 1) * ℓ := by ring
          _ ≤ freeCount ρ₀ := hℓ_hi
      omega
    have hpow_le : 2 ^ t * (8 * k * ℓ) ^ t ≤ (freeCount ρ₀ - ℓ + 1) ^ t := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (by omega) t
    have hmul : (badOf i).card * (2 ^ t * (8 * k * ℓ) ^ t) ≤ (8 * k * ℓ) ^ t * total :=
      (Nat.mul_le_mul_left _ hpow_le).trans hnat
    have hpos : 0 < (8 * k * ℓ) ^ t := Nat.pow_pos (by nlinarith)
    have : (8 * k * ℓ) ^ t * (2 ^ t * (badOf i).card) ≤ (8 * k * ℓ) ^ t * total := by
      calc (8 * k * ℓ) ^ t * (2 ^ t * (badOf i).card)
          = (badOf i).card * (2 ^ t * (8 * k * ℓ) ^ t) := by ring
        _ ≤ (8 * k * ℓ) ^ t * total := hmul
    exact Nat.le_of_mul_le_mul_left this hpos
  let badUnion := layer.biUnion badOf
  have hunion_lt : badUnion.card < total := by
    have h1 : 2 ^ t * badUnion.card ≤ layer.card * total := by
      calc 2 ^ t * badUnion.card
          ≤ 2 ^ t * ∑ i ∈ layer, (badOf i).card := Nat.mul_le_mul_left _ Finset.card_biUnion_le
        _ = ∑ i ∈ layer, 2 ^ t * (badOf i).card := Finset.mul_sum _ _ _
        _ ≤ ∑ _i ∈ layer, total := Finset.sum_le_sum hbad_bound
        _ = layer.card * total := by rw [Finset.sum_const, smul_eq_mul]
    have h2 : layer.card * total < 2 ^ t * total :=
      Nat.mul_lt_mul_of_pos_right (hlayer_card.trans_lt hsize) htotal_pos
    exact Nat.lt_of_mul_lt_mul_left (h1.trans_lt h2)
  have hrem_ne : (restrictsSet ρ₀ ℓ \ badUnion).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : restrictsSet ρ₀ ℓ ⊆ badUnion := Finset.sdiff_eq_empty_iff_subset.mp hemp
    exact not_lt_of_ge (Finset.card_le_card hsub) hunion_lt
  rcases hrem_ne with ⟨ρ, hρ⟩
  rcases Finset.mem_sdiff.mp hρ with ⟨hρ_mem, hρ_good⟩
  have hρ_ext : restricts ρ₀ ρ := (mem_restrictsSet.mp hρ_mem).1
  refine ⟨ρ, hρ_mem, ?_⟩
  refine dag_propagate_nots d hAC0 ρ j ht ?_ ?_
  · intro w hw
    exact hasDT_mono (hasDT_restrict_of_restricts hρ_ext (hprev w hw)) hkt
  · intro i hao hdep
    have hi : i ∈ layer := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hao, hdep⟩
    have hnot_bad : ρ ∉ badOf i := fun hm =>
      hρ_good (Finset.mem_biUnion.mpr ⟨i, hi, hm⟩)
    have hlt_t : (canonicalDT (dnfOf i) ρ).depth < t := by
      by_contra hge
      exact hnot_bad (Finset.mem_filter.mpr ⟨hρ_mem, Nat.le_of_not_lt hge⟩)
    have hdt_eq : ∀ x, (canonicalDT (dnfOf i) ρ).eval x = xor (negOf i) (d.eval (apply ρ x) i) := by
      intro x
      rw [canonicalDT_eval, heval i hi (apply ρ x), apply_eq_of_restricts hρ_ext]
    cases hn : negOf i with
    | false =>
      refine ⟨canonicalDT (dnfOf i) ρ, hlt_t.le, fun x => ?_⟩
      simpa [hn, restrictFn] using hdt_eq x
    | true =>
      refine ⟨(canonicalDT (dnfOf i) ρ).negate, by simpa using hlt_t.le, fun x => ?_⟩
      have h := hdt_eq x
      rw [hn, Bool.true_xor] at h
      simp [h, restrictFn]

/-- Inductive depth collapse of an `AC⁰` DAG: after `j ≥ 1` switching rounds, all wires of depth
at most `j` are computed by decision trees of depth at most `t` under some restriction leaving `ℓ`
free variables. -/
private lemma dag_depth_collapse {m n s t : ℕ} (d : Dag m n s) (hAC0 : isAC0Dag d)
    (ht : 1 ≤ t) (hsize : d.andOrCount < 2 ^ t) :
    ∀ (j ℓ : ℕ), 1 ≤ j → t ≤ ℓ → 17 * (16 * t + 1) ^ (j - 1) * ℓ ≤ n →
      ∃ ρ ∈ restrictSet n ℓ,
        ∀ w : Wire n s, depthWire d w ≤ j → HasDT (restrictFn ρ (fun x => evalWire d x w)) t := by
  intro j
  induction j with
  | zero => intro _ h0; omega
  | succ j ih =>
    intro ℓ _ hℓ_lo hn
    cases j with
    | zero =>
      have h0 : ∀ w : Wire n s, depthWire d w < 1 →
          HasDT (restrictFn (fun _ => none) (fun x => evalWire d x w)) 1 := by
        intro w hw
        refine (dag_propagate_nots d hAC0 (fun _ => none) 0 le_rfl
          (fun _ h => absurd h (Nat.not_lt_zero _))
          (fun i hao hd => ?_) w (Nat.le_of_lt_succ hw))
        -- Impossible: an AND/OR gate has depth ≥ 1.
        exfalso
        have hpos : 1 ≤ d.depth i := by
          rw [depth_eq_gateAt d i]
          cases hg : gateAt d i with
          | and _ _ => simp [Gate.depth]
          | or _ _ => simp [Gate.depth]
          | not _ =>
            exfalso; have hm := isAndOrAt_eq_match d i; rw [hg, hao] at hm; simp [isAndOrGate] at hm
          | mod _ _ _ => simp [Gate.depth]
        omega
      have hf : freeCount (fun _ : Fin n => (none : Option Bool)) = n := by
        simp [freeCount, freeVars]
      have hn' : (16 * 1 + 1) * ℓ ≤ freeCount (fun _ : Fin n => (none : Option Bool)) := by
        rw [hf]; simpa using hn
      rcases dag_switching_step_le d hAC0 (fun _ => none) 1 le_rfl ht h0 hsize hℓ_lo hn' with
        ⟨ρ, hρ, hdt⟩
      exact ⟨ρ, by rwa [restrictSet_eq_restrictsSet], hdt⟩
    | succ j' =>
      let ℓ' := (16 * t + 1) * ℓ
      have hℓ'_lo : t ≤ ℓ' := hℓ_lo.trans (Nat.le_mul_of_pos_left ℓ (by omega))
      have hn' : 17 * (16 * t + 1) ^ (j' + 1 - 1) * ℓ' ≤ n := by
        calc 17 * (16 * t + 1) ^ (j' + 1 - 1) * ((16 * t + 1) * ℓ)
            = 17 * (16 * t + 1) ^ (j' + 1) * ℓ := by
              have : j' + 1 - 1 = j' := by omega
              rw [this, pow_succ]; ring
          _ ≤ n := by simpa using hn
      rcases ih ℓ' (Nat.succ_pos j') hℓ'_lo hn' with ⟨ρ₁, hρ₁, hdt₁⟩
      have hfc₁ : freeCount ρ₁ = ℓ' := mem_restrictSet.mp hρ₁
      have hhi : (16 * t + 1) * ℓ ≤ freeCount ρ₁ := by rw [hfc₁]
      rcases dag_switching_step_le d hAC0 ρ₁ (j' + 2) ht le_rfl
        (fun w hw => hdt₁ w (Nat.le_of_lt_succ hw)) hsize hℓ_lo hhi with ⟨ρ, hρ, hdt⟩
      exact ⟨ρ, mem_restrictSet.mpr (mem_restrictsSet.mp hρ).2, hdt⟩

/-- **Inductive depth collapse for `AC⁰` circuits.**
Every depth-`≤ d` (`d ≥ 1`) `AC⁰` circuit on `n` inputs with fewer than `2 ^ t` `AND`/`OR` gates
collapses to a decision tree of depth at most `t` under some restriction leaving `ℓ` free variables,
whenever `t ≥ 1`, `ℓ ≥ t`, and `17 * (16 * t + 1) ^ (d - 1) * ℓ ≤ n`. -/
theorem depth_collapse {m n d t ℓ : ℕ} (C : Circuit m n) (hAC0 : isAC0Circuit C)
    (hd : 1 ≤ d) (ht : 1 ≤ t) (hdepth : C.depth ≤ d) (hsize : C.andOrCount < 2 ^ t)
    (hℓ_lo : t ≤ ℓ) (hn : 17 * (16 * t + 1) ^ (d - 1) * ℓ ≤ n) :
    ∃ ρ ∈ restrictSet n ℓ, HasDT (restrictFn ρ C.eval) t := by
  rcases dag_depth_collapse C.dag hAC0 ht hsize d ℓ hd hℓ_lo hn with ⟨ρ, hρ, hdt⟩
  exact ⟨ρ, hρ, hdt C.out hdepth⟩

/-! ### Unconditional `AC⁰` lower bounds for `PARITY` -/

/-- No `AC⁰` circuit of depth `≤ 1` computes `parity` on `n ≥ 2` inputs. -/
theorem not_parity_of_depth_le_one {m n : ℕ} (C : Circuit m n) (hAC0 : isAC0Circuit C)
    (hn : 2 ≤ n) (hdepth : C.depth ≤ 1) : ¬ ∀ x, C.eval x = parity x := by
  intro heval
  have h0 : ∀ w : Wire n C.size, depthWire C.dag w < 1 →
      HasDT (restrictFn (fun _ => none) (fun x => evalWire C.dag x w)) 1 := by
    intro w hw
    exact dag_propagate_nots C.dag hAC0 (fun _ => none) 0 le_rfl
      (fun _ h => absurd h (Nat.not_lt_zero _))
      (fun i hao hd => by
        exfalso
        have hpos : 1 ≤ C.dag.depth i := by
          rw [depth_eq_gateAt C.dag i]
          cases hg : gateAt C.dag i with
          | and _ _ => simp [Gate.depth]
          | or _ _ => simp [Gate.depth]
          | mod _ _ _ => simp [Gate.depth]
          | not _ =>
            exfalso; have hm := isAndOrAt_eq_match C.dag i; rw [hg, hao] at hm; simp [isAndOrGate] at hm
        omega)
      w (Nat.le_of_lt_succ hw)
  have h1 : ∀ w : Wire n C.size, depthWire C.dag w ≤ 1 →
      ∃ (neg : Bool) (F : DNF n), HasWidth F 1 ∧
        ∀ x, evalDNF F x = xor neg (evalWire C.dag x w) := by
    -- Prove by strong induction on gate index for `NOT` gates.
    have hgate : ∀ (r : ℕ), ∀ i : Fin C.size, i.1 = r → C.dag.depth i ≤ 1 →
        ∃ (neg : Bool) (F : DNF n), HasWidth F 1 ∧
          ∀ x, evalDNF F x = xor neg (C.dag.eval x i) := by
      intro r
      induction r using Nat.strong_induction_on with
      | h r ih =>
        intro i hr hd
        by_cases hao : isAndOrAt C.dag i = true
        · rcases gate_to_width_dnf C.dag (fun _ => none) i hao (fun w hw => by
            exact h0 _ (hw.trans_le hd)) with ⟨neg, F, hFw, hFe⟩
          exact ⟨neg, F, hFw, fun x => by have := hFe x; rwa [show apply (fun _ => none) x = x by funext j; simp [apply]] at this⟩
        · have hnot_mod : isAC0Gate (gateAt C.dag i) := isAC0_gateAt C.dag hAC0 i
          cases hg : gateAt C.dag i with
          | mod _ _ _ => simp [hg, isAC0Gate] at hnot_mod
          | and _ _ =>
            exfalso; apply hao; rw [isAndOrAt_eq_match C.dag i, hg]; rfl
          | or _ _ =>
            exfalso; apply hao; rw [isAndOrAt_eq_match C.dag i, hg]; rfl
          | not w =>
            rcases hasDT_of_not_gate_eq C.dag i hg with ⟨hdw, hew⟩
            cases w with
            | inl v =>
              rcases exists_dnf_of_hasDT (hasDT_input (fun _ => none) v) with ⟨F, hFw, hFe⟩
              exact ⟨true, F, hFw, fun x => by
                rw [hFe x, Bool.true_xor, hew x, Bool.not_not]; rfl⟩
            | inr a =>
              have ha_lt : a.1 < r := by rw [← hr]; exact a.2
              have ha_dep : C.dag.depth ⟨a.1, lt_of_lt_of_le a.2 (Nat.le_of_lt i.2)⟩ ≤ 1 := by
                change depthWire C.dag (liftWire (Nat.le_of_lt i.2) (.inr a)) ≤ 1
                exact hdw.symm.le.trans hd
              rcases ih a.1 ha_lt ⟨a.1, lt_of_lt_of_le a.2 (Nat.le_of_lt i.2)⟩ rfl ha_dep with
                ⟨neg, F, hFw, hFe⟩
              refine ⟨!neg, F, hFw, fun x => ?_⟩
              have hFex : evalDNF F x = xor neg (evalWire C.dag x
                (liftWire (Nat.le_of_lt i.2) (.inr a))) := hFe x
              rw [hFex, hew x]
              cases neg <;>
                cases hval : evalWire C.dag x (liftWire (Nat.le_of_lt i.2) (.inr a)) <;>
                simp
    intro w hw
    cases w with
    | inl v =>
      rcases exists_dnf_of_hasDT (hasDT_input (fun _ => none) v) with ⟨F, hFw, hFe⟩
      exact ⟨false, F, hFw, fun x => by have := hFe x; simp only [restrictFn, apply, Option.getD_none] at this; simpa [evalWire] using this⟩
    | inr i => exact hgate i.1 i rfl hw
  rcases h1 C.out hdepth with ⟨neg, F, hFw, hFe⟩
  have hfc : freeCount (fun _ : Fin n => (none : Option Bool)) = n := by
    simp [freeCount, freeVars]
  refine not_dnf_parity_xor F (fun _ => none) neg hFw (by rw [hfc]; omega) fun x => ?_
  rw [hFe x]
  change xor neg (C.eval x) = xor neg (parity (apply (fun _ => none) x))
  rw [heval x]
  rw [show apply (fun _ => none) x = x by funext j; simp [apply]]

/-- **Håstad's parity lower bound (counting form).**
Any depth-`≤ d` (`d ≥ 2`) `AC⁰` circuit computing `parity` on `n ≥ 17 * (16 * t + 1) ^ (d - 2) * (t + 1)`
inputs (for `t ≥ 1`) has at least `2 ^ t` `AND`/`OR` gates. -/
theorem parity_andOrCount_lower_bound {m n d t : ℕ} (C : Circuit m n) (hAC0 : isAC0Circuit C)
    (hd : 2 ≤ d) (ht : 1 ≤ t) (hdepth : C.depth ≤ d)
    (hn : 17 * (16 * t + 1) ^ (d - 2) * (t + 1) ≤ n)
    (heval : ∀ x, C.eval x = parity x) :
    2 ^ t ≤ C.andOrCount := by
  by_contra hlt
  have hsize : C.andOrCount < 2 ^ t := Nat.lt_of_not_ge hlt
  have hcollapse := dag_depth_collapse C.dag hAC0 ht hsize (d - 1) (t + 1) (by omega)
    (Nat.le_succ t) (by simpa [show d - 1 - 1 = d - 2 by omega] using hn)
  rcases hcollapse with ⟨ρ, hρ, hdt⟩
  have hfc : freeCount ρ = t + 1 := mem_restrictSet.mp hρ
  -- Every wire of depth `≤ d` restricts under `ρ` to a width-`t` DNF (up to negation).
  have hgate : ∀ (r : ℕ), ∀ i : Fin C.size, i.1 = r → C.dag.depth i ≤ d →
      ∃ (neg : Bool) (F : DNF n), HasWidth F t ∧
        ∀ x, evalDNF F x = xor neg (C.dag.eval (apply ρ x) i) := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro i hr hdep
      by_cases hle : C.dag.depth i ≤ d - 1
      · rcases exists_dnf_of_hasDT (hdt (.inr i) hle) with ⟨F, hFw, hFe⟩
        exact ⟨false, F, hFw, fun x => by simpa [restrictFn, evalWire] using hFe x⟩
      · have heq : C.dag.depth i = d := by omega
        by_cases hao : isAndOrAt C.dag i = true
        · refine gate_to_width_dnf C.dag ρ i hao fun w hw => ?_
          exact hdt (liftWire (Nat.le_of_lt i.2) w) (by omega)
        · have hnot_mod : isAC0Gate (gateAt C.dag i) := isAC0_gateAt C.dag hAC0 i
          cases hg : gateAt C.dag i with
          | mod _ _ _ => simp [hg, isAC0Gate] at hnot_mod
          | and _ _ =>
            exfalso; apply hao; rw [isAndOrAt_eq_match C.dag i, hg]; rfl
          | or _ _ =>
            exfalso; apply hao; rw [isAndOrAt_eq_match C.dag i, hg]; rfl
          | not w =>
            rcases hasDT_of_not_gate_eq C.dag i hg with ⟨hdw, hew⟩
            cases w with
            | inl v =>
              have h0 : C.dag.depth i = 0 := by rw [hdw]; rfl
              omega
            | inr a =>
              have ha_lt : a.1 < r := by rw [← hr]; exact a.2
              have ha_dep : C.dag.depth ⟨a.1, lt_of_lt_of_le a.2 (Nat.le_of_lt i.2)⟩ ≤ d := by
                change depthWire C.dag (liftWire (Nat.le_of_lt i.2) (.inr a)) ≤ d
                exact hdw.symm.le.trans hdep
              rcases ih a.1 ha_lt ⟨a.1, lt_of_lt_of_le a.2 (Nat.le_of_lt i.2)⟩ rfl ha_dep with
                ⟨neg, F, hFw, hFe⟩
              refine ⟨!neg, F, hFw, fun x => ?_⟩
              rw [hFe x, hew (apply ρ x)]
              change xor neg (evalWire C.dag (apply ρ x) (liftWire (Nat.le_of_lt i.2) (.inr a))) = _
              cases neg <;>
                cases evalWire C.dag (apply ρ x) (liftWire (Nat.le_of_lt i.2) (.inr a)) <;> simp
  have hout : ∃ (neg : Bool) (F : DNF n), HasWidth F t ∧
      ∀ x, evalDNF F x = xor neg (C.eval (apply ρ x)) := by
    cases hC : C.out with
    | inl v =>
      rcases exists_dnf_of_hasDT (hasDT_mono (hasDT_input ρ v) ht) with ⟨F, hFw, hFe⟩
      exact ⟨false, F, hFw, fun x => by simpa [Circuit.eval, hC, restrictFn] using hFe x⟩
    | inr i =>
      rcases hgate i.1 i rfl (by simpa [Circuit.depth, hC] using hdepth) with ⟨neg, F, hFw, hFe⟩
      exact ⟨neg, F, hFw, fun x => by simpa [Circuit.eval, hC] using hFe x⟩
  rcases hout with ⟨neg, F, hFw, hFe⟩
  refine not_dnf_parity_xor F ρ neg hFw (by rw [hfc]; omega) fun x => ?_
  rw [hFe x, heval (apply ρ x)]

/-- **Håstad's parity lower bound (total gate count).** -/
theorem parity_size_lower_bound {m n d t : ℕ} (C : Circuit m n) (hAC0 : isAC0Circuit C)
    (hd : 2 ≤ d) (ht : 1 ≤ t) (hdepth : C.depth ≤ d)
    (hn : 17 * (16 * t + 1) ^ (d - 2) * (t + 1) ≤ n)
    (heval : ∀ x, C.eval x = parity x) :
    2 ^ t ≤ C.size :=
  (parity_andOrCount_lower_bound C hAC0 hd ht hdepth hn heval).trans C.andOrCount_le_size

/-- **Exponential `AND`/`OR` gate lower bound for `PARITY_n`.**
For fixed depth `d ≥ 2` and `n ≥ 68 ^ (d - 1)`, every depth-`≤ d` `AC⁰` circuit computing `parity`
on `n` inputs has at least `2 ^ (n ^ (1 / (d - 1)) / 34)` gates of type `AND` or `OR`. -/
theorem parity_exponential_andOrCount {m n d : ℕ} (C : Circuit m n) (hAC0 : isAC0Circuit C)
    (hd : 2 ≤ d) (hdepth : C.depth ≤ d) (hn : 68 ^ (d - 1) ≤ n)
    (heval : ∀ x, C.eval x = parity x) :
    (2 : ℝ) ^ ((n : ℝ) ^ (1 / ((d - 1 : ℕ) : ℝ)) / 34) ≤ (C.andOrCount : ℝ) := by
  have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  set r : ℝ := (n : ℝ) ^ (1 / ((d - 1 : ℕ) : ℝ)) with hr_def
  have hr_ge : (68 : ℝ) ≤ r := by
    have h1 : ((68 : ℝ) ^ (d - 1 : ℕ)) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2 : ((68 : ℝ) ^ (d - 1 : ℕ)) ^ (1 / ((d - 1 : ℕ) : ℝ)) ≤ r :=
      Real.rpow_le_rpow (by positivity) h1 (by positivity)
    rwa [← Real.rpow_natCast (68 : ℝ) (d - 1), ← Real.rpow_mul (by positivity),
      mul_one_div_cancel hd1_pos.ne', Real.rpow_one] at h2
  let k : ℕ := Nat.floor (r / 17)
  have hk_ge : 4 ≤ k := Nat.le_floor (by linarith)
  let t : ℕ := k - 1
  have ht_ge : 1 ≤ t := by omega
  have ht_add : t + 1 = k := by omega
  have hk_le : (k : ℝ) ≤ r / 17 := Nat.floor_le (by linarith)
  have hk_gt : r / 17 - 1 < (k : ℝ) := Nat.sub_one_lt_floor (r / 17)
  have h17_pow : (17 * (t + 1)) ^ (d - 1) ≤ n := by
    have hbase : ((17 * k : ℕ) : ℝ) ≤ r := by push_cast; linarith
    have hpow : (((17 * k : ℕ) : ℝ) ^ (d - 1 : ℕ)) ≤ r ^ (d - 1 : ℕ) :=
      pow_le_pow_left₀ (by positivity) hbase (d - 1)
    have hrpow : r ^ (d - 1 : ℕ) = (n : ℝ) := by
      rw [hr_def, ← Real.rpow_natCast r (d - 1), ← Real.rpow_mul (Nat.cast_nonneg n),
        one_div_mul_cancel hd1_pos.ne', Real.rpow_one]
    rw [ht_add]
    exact_mod_cast (hpow.trans_eq hrpow)
  have hbound_n : 17 * (16 * t + 1) ^ (d - 2) * (t + 1) ≤ n := by
    refine le_trans ?_ h17_pow
    have h1 : 16 * t + 1 ≤ 17 * (t + 1) := by omega
    calc 17 * (16 * t + 1) ^ (d - 2) * (t + 1)
        = (17 * (t + 1)) * (16 * t + 1) ^ (d - 2) := by ring
      _ ≤ (17 * (t + 1)) * (17 * (t + 1)) ^ (d - 2) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)
      _ = (17 * (t + 1)) ^ (d - 1) := by
          have : d - 1 = (d - 2) + 1 := by omega
          rw [this, pow_succ, mul_comm]
  have hnat : 2 ^ t ≤ C.andOrCount :=
    parity_andOrCount_lower_bound C hAC0 hd ht_ge hdepth hbound_n heval
  have ht_r : r / 34 ≤ (t : ℝ) := by
    have : (t : ℝ) = (k : ℝ) - 1 := by
      have : t + 1 = k := ht_add
      have hcast : (t : ℝ) + 1 = (k : ℝ) := by exact_mod_cast this
      linarith
    linarith
  calc (2 : ℝ) ^ (r / 34)
      ≤ (2 : ℝ) ^ (t : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ht_r
    _ = ((2 ^ t : ℕ) : ℝ) := by rw [Real.rpow_natCast]; norm_cast
    _ ≤ (C.andOrCount : ℝ) := by exact_mod_cast hnat

/-- **Exponential total size lower bound for `PARITY_n`.** -/
theorem parity_exponential_size {m n d : ℕ} (C : Circuit m n) (hAC0 : isAC0Circuit C)
    (hd : 2 ≤ d) (hdepth : C.depth ≤ d) (hn : 68 ^ (d - 1) ≤ n)
    (heval : ∀ x, C.eval x = parity x) :
    (2 : ℝ) ^ ((n : ℝ) ^ (1 / ((d - 1 : ℕ) : ℝ)) / 34) ≤ (C.size : ℝ) :=
  (parity_exponential_andOrCount C hAC0 hd hdepth hn heval).trans
    (Nat.cast_le.mpr C.andOrCount_le_size)

/-- Elementary domination: `C * (t + 2) ^ K < 2 ^ t` for all sufficiently large `t`. -/
private lemma exists_mul_pow_lt_two_pow (K : ℕ) :
    ∀ C : ℕ, ∃ T : ℕ, ∀ t ≥ T, C * (t + 2) ^ K < 2 ^ t := by
  induction K with
  | zero =>
    intro C
    exact ⟨C, fun t ht => by
      simpa using Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by omega) ht)⟩
  | succ K ih =>
    intro C
    rcases ih (2 ^ (K + 1) * C) with ⟨T₀, hT₀⟩
    refine ⟨2 * max T₀ 3, fun t ht => ?_⟩
    set q := t / 2 with hq_def
    have hq_T : T₀ ≤ q := by omega
    have hq_3 : 3 ≤ q := by omega
    have ht_le : t + 2 ≤ 2 * (q + 2) := by omega
    have h1 : 2 ^ (K + 1) * C * (q + 2) ^ K < 2 ^ q := hT₀ q hq_T
    have h2 : q + 2 ≤ 2 ^ q := by
      have haux : ∀ r : ℕ, 3 ≤ r → r + 2 ≤ 2 ^ r := by
        intro r hr
        induction r, hr using Nat.le_induction with
        | base => decide
        | succ m hm ihm =>
          calc m + 1 + 2 = (m + 2) + 1 := by ring
            _ ≤ 2 ^ m + 2 ^ m := Nat.add_le_add ihm Nat.one_le_two_pow
            _ = 2 ^ (m + 1) := by rw [pow_succ]; ring
      exact haux q hq_3
    have h2q : 2 ^ q * 2 ^ q ≤ 2 ^ t := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    calc C * (t + 2) ^ (K + 1)
        ≤ C * (2 * (q + 2)) ^ (K + 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht_le _)
      _ = (2 ^ (K + 1) * C * (q + 2) ^ K) * (q + 2) := by rw [mul_pow, pow_succ]; ring
      _ < 2 ^ q * 2 ^ q := by
          have hq_pos : 0 < q + 2 := by omega
          exact (Nat.mul_lt_mul_of_pos_right h1 hq_pos).trans_le (Nat.mul_le_mul_left _ h2)
      _ ≤ 2 ^ t := h2q

private lemma exists_pow_lt_two_pow (a b : ℕ) :
    ∃ T : ℕ, ∀ t ≥ T, (a * (t + 2)) ^ b < 2 ^ t := by
  simpa [mul_pow] using exists_mul_pow_lt_two_pow b (a ^ b)

/-- **`PARITY ∉ AC⁰`.**
For every constant depth `d` and polynomial degree `c`, there exists a threshold `N` such that for
all `n ≥ N`, no `AC⁰` circuit of depth at most `d` and size at most `n ^ c` computes `parity` on
`n` Boolean inputs. -/
theorem parity_not_in_AC0 (m d c : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ C : Circuit m n, isAC0Circuit C → C.depth ≤ d → C.size ≤ n ^ c →
      ¬ ∀ x, C.eval x = parity x := by
  by_cases hd : d ≤ 1
  · exact ⟨2, fun n hn C hAC0 hdepth _ => not_parity_of_depth_le_one C hAC0 hn (hdepth.trans hd)⟩
  · have hd2 : 2 ≤ d := Nat.lt_of_not_ge hd
    rcases exists_pow_lt_two_pow 17 ((d - 1) * c) with ⟨T, hT⟩
    let N := (17 * (max T 1 + 2)) ^ (d - 1)
    refine ⟨N, fun n hn C hAC0 hdepth hsize heval => ?_⟩
    -- Pick the largest `t` with `(17 * (t + 1)) ^ (d - 1) ≤ n`.
    let k := Nat.floor ((n : ℝ) ^ (1 / ((d - 1 : ℕ) : ℝ)) / 17)
    have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk_ge : max T 1 + 2 ≤ k := by
      refine Nat.le_floor ?_
      have h1 : (((17 * (max T 1 + 2) : ℕ) : ℝ) ^ (d - 1 : ℕ)) ≤ (n : ℝ) := by
        exact_mod_cast hn
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ 1 / ((d - 1 : ℕ) : ℝ))
      rw [← Real.rpow_natCast _ (d - 1), ← Real.rpow_mul (by positivity),
        mul_one_div_cancel hd1_pos.ne', Real.rpow_one] at h2
      have hcast : ((17 * (max T 1 + 2) : ℕ) : ℝ) = 17 * ((max T 1 + 2 : ℕ) : ℝ) := by push_cast; rfl
      rw [hcast] at h2
      linarith
    let t := k - 1
    have ht_ge_T : T ≤ t := by omega
    have ht_ge_1 : 1 ≤ t := by omega
    have ht_add : t + 1 = k := by omega
    have hlow_n : (17 * (t + 1)) ^ (d - 1) ≤ n := by
      have hk_le : (k : ℝ) ≤ (n : ℝ) ^ (1 / ((d - 1 : ℕ) : ℝ)) / 17 := Nat.floor_le (by positivity)
      have hbase : ((17 * k : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / ((d - 1 : ℕ) : ℝ)) := by
        push_cast; linarith
      have hpow := pow_le_pow_left₀ (by positivity) hbase (d - 1)
      have hrpow : ((n : ℝ) ^ (1 / ((d - 1 : ℕ) : ℝ))) ^ (d - 1 : ℕ) = (n : ℝ) := by
        rw [← Real.rpow_natCast _ (d - 1), ← Real.rpow_mul (Nat.cast_nonneg n),
          one_div_mul_cancel hd1_pos.ne', Real.rpow_one]
      rw [ht_add]
      exact_mod_cast (hpow.trans_eq hrpow)
    have hhi_n : n < (17 * (t + 2)) ^ (d - 1) := by
      have hk_lt : (n : ℝ) ^ (1 / ((d - 1 : ℕ) : ℝ)) / 17 < (k : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hbase : (n : ℝ) ^ (1 / ((d - 1 : ℕ) : ℝ)) < ((17 * (k + 1) : ℕ) : ℝ) := by
        push_cast; linarith
      have hpow := pow_lt_pow_left₀ hbase (by positivity) (by omega : d - 1 ≠ 0)
      have hrpow : ((n : ℝ) ^ (1 / ((d - 1 : ℕ) : ℝ))) ^ (d - 1 : ℕ) = (n : ℝ) := by
        rw [← Real.rpow_natCast _ (d - 1), ← Real.rpow_mul (Nat.cast_nonneg n),
          one_div_mul_cancel hd1_pos.ne', Real.rpow_one]
      rw [show t + 2 = k + 1 by omega]
      exact_mod_cast (hrpow.symm.trans_lt hpow)
    have hbound_n : 17 * (16 * t + 1) ^ (d - 2) * (t + 1) ≤ n := by
      refine le_trans ?_ hlow_n
      calc 17 * (16 * t + 1) ^ (d - 2) * (t + 1)
          = (17 * (t + 1)) * (16 * t + 1) ^ (d - 2) := by ring
        _ ≤ (17 * (t + 1)) * (17 * (t + 1)) ^ (d - 2) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        _ = (17 * (t + 1)) ^ (d - 1) := by
            have : d - 1 = (d - 2) + 1 := by omega
            rw [this, pow_succ, mul_comm]
    have hge : 2 ^ t ≤ C.size := parity_size_lower_bound C hAC0 hd2 ht_ge_1 hdepth hbound_n heval
    have hlt_size : n ^ c < 2 ^ t := by
      calc n ^ c
          ≤ ((17 * (t + 2)) ^ (d - 1)) ^ c := Nat.pow_le_pow_left hhi_n.le c
        _ = (17 * (t + 2)) ^ ((d - 1) * c) := (pow_mul _ _ _).symm
        _ < 2 ^ t := hT t ht_ge_T
    exact not_lt_of_ge (hge.trans hsize) hlt_size

/-- Every `ACC.dnf` circuit uses only `NOT`, `AND`, and `OR` gates (no `MOD` gates). -/
lemma dnf_isAC0 {m n : ℕ} (ys : List (Fin n → Bool)) : isAC0Circuit (ACC.dnf m ys) := by
  have hnots : ∀ (k : ℕ) (hk : k ≤ n), isAC0Dag (notsDag m k hk) := by
    intro k hk
    induction k with
    | zero => trivial
    | succ k ih => exact ⟨ih (Nat.le_of_succ_le hk), trivial⟩
  have hmin : ∀ (zs : List (Fin n → Bool)), isAC0Dag (mintermsDag m zs) := by
    intro zs
    induction zs with
    | nil => exact hnots n le_rfl
    | cons _ _ ih => exact ⟨ih, trivial⟩
  exact ⟨hmin ys, trivial⟩

/-- **Non-vacuity at depth two.**
Depth-`≤ 2` `AC⁰` circuits computing `parity` exist unconditionally for every `m` and `n`, and for
every `t ≥ 1` with `n ≥ 17 * (t + 1)` every such circuit has at least `2 ^ t` gates of type `AND`
or `OR`. -/
theorem parity_depth_two_ac0_circuits (m n : ℕ) :
    (∃ C : Circuit m n, isAC0Circuit C ∧ C.depth ≤ 2 ∧ ∀ x, C.eval x = parity x) ∧
    ∀ t : ℕ, 1 ≤ t → 17 * (t + 1) ≤ n →
      ∀ C : Circuit m n, isAC0Circuit C → C.depth ≤ 2 → (∀ x, C.eval x = parity x) →
        2 ^ t ≤ C.andOrCount := by
  constructor
  · refine ⟨ACC.dnf m (Finset.univ.filter fun y => parity y = true).toList,
      dnf_isAC0 _, dnf_depth_le _, fun x => ?_⟩
    rw [dnf_eval]
    cases h : parity x <;> simp [h]
  · intro t ht hn C hAC0 hdepth heval
    exact parity_andOrCount_lower_bound C hAC0 le_rfl ht hdepth (by simpa using hn) heval

end TruthMines.Core.Complexity.SwitchingLemma
