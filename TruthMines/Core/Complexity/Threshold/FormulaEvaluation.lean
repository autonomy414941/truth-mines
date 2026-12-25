module

public import TruthMines.Core.Complexity.Threshold.Inclusion

/-!
# Balanced formula evaluation is complete for `NC¹`

`NandTreeLang` is the language of words `w` on which the complete binary `NAND` tree of height
`⌊log₂ |w|⌋` accepts, the leaves reading the first `2 ^ ⌊log₂ |w|⌋` letters of `w` from left to
right.

* `nandTreeLang_mem_NC1`: the language is in `NC¹`.
* `NC1_subset_TC0_of_nandTreeLang`: if it is in `TC⁰`, then `NC¹ ⊆ TC⁰`.  A fan-in two circuit of
  depth `D` unfolds into a formula of depth `O(D)`, which is the complete `NAND` tree of height
  `O(D)` with literals and constants at the leaves (`embed`), and substituting these into a
  threshold circuit for the tree costs one layer of gates (`Circuit.subst`).
* `TC0_eq_NC1_iff`: `TC⁰ = NC¹` exactly when `NandTreeLang ∈ TC⁰`.

So the question whether `TC⁰ = NC¹` is the question whether one explicit family of read-once
formulas has polynomial-size constant-depth threshold circuits.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Complexity.Threshold

variable {n : ℕ}

/-- Value of the complete binary `NAND` tree of height `H` on the leaves
`y lo, …, y (lo + 2 ^ H - 1)`. -/
def nandTree (y : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => y lo
  | H + 1, lo => !(nandTree y H lo && nandTree y H (lo + 2 ^ H))

/-- Balanced formula evaluation: the words on which the complete binary `NAND` tree of height
`⌊log₂ |w|⌋` accepts. -/
def NandTreeLang : Set (List Bool) :=
  {w | nandTree (fun i => w.getD i false) (Nat.log 2 w.length) 0 = true}

lemma getD_ofFn {m : ℕ} (y : Fin m → Bool) (i : ℕ) (hi : i < m) :
    (List.ofFn y).getD i false = y ⟨i, hi⟩ := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- `2 ^ (a log₂ n + b)` gates and wires at constant depth witness membership in `TC⁰`. -/
lemma mem_TC0_of_log_size (L : Set (List Bool)) (d a b : ℕ)
    (h : ∀ n : ℕ, ∃ C : Circuit n, C.depth ≤ d ∧
      C.size + C.wires ≤ 2 ^ (a * Nat.log 2 n + b) ∧ C.Decides L) : L ∈ TC0 := by
  refine ⟨d, a + b + 2 ^ b, fun n => ?_⟩
  obtain ⟨C, hd, hs, hdec⟩ := h n
  exact ⟨C, hd, hs.trans ((two_pow_mul_log_add_le a b (2 ^ b) n).trans
    (Nat.add_le_add_left (Nat.le_add_left _ _) _)), hdec⟩

/-! ### Membership in `NC¹` -/

/-- The complete `NAND` tree of height `H` on the variables from `lo` on, as a formula. -/
def treeForm (n : ℕ) : ℕ → ℕ → BForm n
  | 0, lo => if h : lo < n then .var ⟨lo, h⟩ else .const false
  | H + 1, lo => .not (.and (treeForm n H lo) (treeForm n H (lo + 2 ^ H)))

lemma eval_treeForm (H lo : ℕ) (x : Fin n → Bool) :
    (treeForm n H lo).eval x = nandTree (fun i => (List.ofFn x).getD i false) H lo := by
  induction H generalizing lo with
  | zero =>
    simp only [treeForm, nandTree]
    split_ifs with h
    · rw [BForm.eval, getD_ofFn _ _ h]
    · simp [BForm.eval, List.getD_eq_getElem?_getD, h]
  | succ H ih => simp [treeForm, nandTree, BForm.eval, ih]

lemma depth_treeForm_le (H lo : ℕ) : (treeForm n H lo).depth ≤ 2 * H + 1 := by
  induction H generalizing lo with
  | zero =>
    simp only [treeForm]
    split_ifs <;> simp [BForm.depth]
  | succ H ih =>
    have h1 := ih lo
    have h2 := ih (lo + 2 ^ H)
    simp only [treeForm, BForm.depth]
    omega

/-- Balanced formula evaluation is in `NC¹`. -/
theorem nandTreeLang_mem_NC1 : NandTreeLang ∈ NC1 := by
  refine mem_NC1_of_log_depth _ 2 2 fun n =>
    ⟨(treeForm n (Nat.log 2 n) 0).toCircuit, BForm.fanIn_toCircuit_le _, ?_, ?_, fun x => ?_⟩
  · exact (BForm.depth_toCircuit_le _).trans ((depth_treeForm_le _ _).trans (by omega))
  · have h1 := BForm.size_toCircuit_lt (treeForm n (Nat.log 2 n) 0)
    have h2 : 2 ^ ((treeForm n (Nat.log 2 n) 0).depth + 1) ≤ 2 ^ (2 * Nat.log 2 n + 2) :=
      Nat.pow_le_pow_right (by norm_num)
        (Nat.succ_le_succ (depth_treeForm_le (n := n) (Nat.log 2 n) 0))
    exact (Nat.le_of_succ_le h1).trans h2
  · rw [BForm.eval_toCircuit, eval_treeForm]
    simp [NandTreeLang]

/-! ### Literals and substitution into a circuit -/

/-- A literal or a constant on `n` variables. -/
inductive Lit (n : ℕ) : Type
  | pos (i : Fin n)
  | neg (i : Fin n)
  | const (b : Bool)

namespace Lit

/-- Value of a literal on an input. -/
def eval : Lit n → (Fin n → Bool) → Bool
  | pos i, x => x i
  | neg i, x => !x i
  | const b, _ => b

/-- The complementary literal. -/
def flip : Lit n → Lit n
  | pos i => neg i
  | neg i => pos i
  | const b => const !b

@[simp]
lemma eval_flip (l : Lit n) (x : Fin n → Bool) : l.flip.eval x = !l.eval x := by
  cases l <;> simp [flip, eval]

/-- A gate computing a literal from the input variables. -/
def gate (s : ℕ) : Lit n → Gate n s
  | pos i => .thr 1 1 fun _ => .inl i
  | neg i => .not (.inl i)
  | const b => .thr (if b then 0 else 1) 0 Fin.elim0

lemma eval_gate (l : Lit n) (s : ℕ) (v : Wire n s → Bool) (x : Fin n → Bool)
    (hv : ∀ i, v (.inl i) = x i) : (l.gate s).eval v = l.eval x := by
  cases l with
  | pos i => cases h : x i <;> simp [gate, Gate.eval, eval, hv, h]
  | neg i => simp [gate, Gate.eval, eval, hv]
  | const b => cases b <;> simp [gate, Gate.eval, eval]

lemma depth_gate_le (l : Lit n) (s : ℕ) (v : Wire n s → ℕ) (hv : ∀ i, v (.inl i) = 0) :
    (l.gate s).depth v ≤ 1 := by
  cases l <;> simp [gate, Gate.depth, hv]

lemma fanIn_gate_le (l : Lit n) (s : ℕ) : (l.gate s).fanIn ≤ 1 := by
  cases l <;> simp [gate, Gate.fanIn]

end Lit

/-- One gate for each of the literals `ρ 0, …, ρ (m - 1)`. -/
def litDag (ρ : ℕ → Lit n) : (m : ℕ) → Dag n m
  | 0 => .nil
  | m + 1 => .snoc (litDag ρ m) ((ρ m).gate m)

lemma eval_litDag (ρ : ℕ → Lit n) (m : ℕ) (x : Fin n → Bool) (j : Fin m) :
    (litDag ρ m).eval x j = (ρ j).eval x := by
  induction m with
  | zero => exact j.elim0
  | succ m ih =>
    cases j using Fin.lastCases with
    | last =>
      rw [litDag, Dag.eval, Dag.run_snoc_last]
      exact Lit.eval_gate _ _ _ _ fun i => rfl
    | cast j =>
      rw [litDag, Dag.eval, Dag.run_snoc_castSucc]
      exact ih j

lemma depth_litDag_le (ρ : ℕ → Lit n) (m : ℕ) (j : Fin m) : (litDag ρ m).depth j ≤ 1 := by
  induction m with
  | zero => exact j.elim0
  | succ m ih =>
    cases j using Fin.lastCases with
    | last =>
      rw [litDag, Dag.depth, Dag.run_snoc_last]
      exact Lit.depth_gate_le _ _ _ fun i => rfl
    | cast j =>
      rw [litDag, Dag.depth, Dag.run_snoc_castSucc]
      exact ih j

lemma wires_litDag_le (ρ : ℕ → Lit n) (m : ℕ) : (litDag ρ m).wires ≤ m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    have := (ρ m).fanIn_gate_le m
    simp only [litDag, Dag.wires]
    omega

namespace Circuit

variable {m : ℕ}

/-- Substitute the literals `ρ 0, …, ρ (m - 1)` for the input variables of a circuit. -/
def subst (ρ : ℕ → Lit n) (T : Circuit m) : Circuit n :=
  ⟨m + T.size, (litDag ρ m).plug (fun j => .inr j) T.dag,
    Dag.plugWire (fun j => .inr j) _ T.out⟩

lemma eval_subst (ρ : ℕ → Lit n) (T : Circuit m) (x : Fin n → Bool) :
    (T.subst ρ).eval x = T.eval fun j => (ρ j).eval x := by
  rw [eval, eval, subst]
  cases T.out with
  | inl j => simp [Dag.plugWire, Dag.eval_plug_castAdd, eval_litDag]
  | inr b => simp [Dag.plugWire, Dag.eval_plug_natAdd, eval_litDag]

lemma depth_subst_le (ρ : ℕ → Lit n) (T : Circuit m) : (T.subst ρ).depth ≤ T.depth + 1 := by
  rw [depth, depth, subst]
  cases T.out with
  | inl j =>
    simpa [Dag.plugWire, Dag.depth_plug_castAdd] using depth_litDag_le ρ m j
  | inr b =>
    have := Dag.depth_plug_natAdd_le (litDag ρ m) (fun j => .inr j) T.dag 1
      (fun i => depth_litDag_le ρ m i) b
    simpa [Dag.plugWire, add_comm] using this

lemma size_add_wires_subst_le (ρ : ℕ → Lit n) (T : Circuit m) :
    (T.subst ρ).size + (T.subst ρ).wires ≤ 2 * m + (T.size + T.wires) := by
  have h := wires_litDag_le ρ m
  simp only [subst, wires, Dag.wires_plug]
  omega

end Circuit

/-! ### Formulas as complete `NAND` trees -/

/-- Complete binary `NAND` trees of height `H` with literals and constants at the leaves. -/
inductive PTree (n : ℕ) : ℕ → Type
  | leaf (l : Lit n) : PTree n 0
  | node {H : ℕ} (a b : PTree n H) : PTree n (H + 1)

namespace PTree

/-- Value of a tree on an input. -/
def eval : {H : ℕ} → PTree n H → (Fin n → Bool) → Bool
  | _, leaf l, x => l.eval x
  | _, node a b, x => !(a.eval x && b.eval x)

/-- The literal at leaf number `i`, counted from the left. -/
def label : {H : ℕ} → PTree n H → ℕ → Lit n
  | _, leaf l, _ => l
  | _, node (H := H) a b, i => if i < 2 ^ H then a.label i else b.label (i - 2 ^ H)

lemma nandTree_eq_eval {H : ℕ} (t : PTree n H) (x : Fin n → Bool) (y : ℕ → Bool) (lo : ℕ)
    (hy : ∀ i < 2 ^ H, y (lo + i) = (t.label i).eval x) : nandTree y H lo = t.eval x := by
  induction t generalizing lo with
  | leaf l => simpa [nandTree, label, eval] using hy 0 (by norm_num)
  | @node H a b iha ihb =>
    have ha := iha lo fun i hi => by
      have := hy i (by rw [pow_succ]; omega)
      simpa [label, hi] using this
    have hb := ihb (lo + 2 ^ H) fun i hi => by
      have := hy (2 ^ H + i) (by rw [pow_succ]; omega)
      simpa [label, add_assoc] using this
    rw [nandTree, eval, ha, hb]

/-- The tree of height `H` with constant value `b`. -/
def constT (b : Bool) : (H : ℕ) → PTree n H
  | 0 => leaf (.const b)
  | H + 1 => node (constT (!b) H) (constT (!b) H)

@[simp]
lemma eval_constT (b : Bool) (H : ℕ) (x : Fin n → Bool) : (constT (n := n) b H).eval x = b := by
  induction H generalizing b with
  | zero => rfl
  | succ H ih => simp [constT, eval, ih]

/-- The tree of height `H` computing a literal. -/
def litT (l : Lit n) : (H : ℕ) → PTree n H
  | 0 => leaf l
  | H + 1 => node (litT l.flip H) (constT true H)

@[simp]
lemma eval_litT (l : Lit n) (H : ℕ) (x : Fin n → Bool) : (litT l H).eval x = l.eval x := by
  induction H generalizing l with
  | zero => rfl
  | succ H ih => simp [litT, eval, ih]

end PTree

open PTree in
/-- The complete `NAND` tree of height `H` computing `f`, or its negation when `neg` is set.  It is
correct when `2 * f.depth ≤ H` (`eval_embed`). -/
def embed : BForm n → Bool → (H : ℕ) → PTree n H
  | .var i, neg, H => litT (if neg then .neg i else .pos i) H
  | .const b, neg, H => constT (b != neg) H
  | .not g, neg, H => embed g (!neg) H
  | .and g h, true, H + 1 => node (embed g false H) (embed h false H)
  | .and g h, false, H + 2 =>
      node (node (embed g false H) (embed h false H)) (constT true (H + 1))
  | .or g h, false, H + 1 => node (embed g true H) (embed h true H)
  | .or g h, true, H + 2 =>
      node (node (embed g true H) (embed h true H)) (constT true (H + 1))
  | _, _, H => constT false H

theorem eval_embed (f : BForm n) (neg : Bool) (H : ℕ) (hH : 2 * f.depth ≤ H)
    (x : Fin n → Bool) : (embed f neg H).eval x = (f.eval x != neg) := by
  induction f generalizing neg H with
  | var i => cases neg <;> simp [embed, Lit.eval, BForm.eval]
  | const b => simp [embed, BForm.eval]
  | not g ih =>
    simp only [BForm.depth] at hH
    rw [embed, ih _ _ (by omega), BForm.eval]
    cases g.eval x <;> cases neg <;> rfl
  | and g h ihg ihh =>
    simp only [BForm.depth] at hH
    cases neg with
    | true =>
      obtain ⟨H, rfl⟩ : ∃ H', H = H' + 1 := ⟨H - 1, by omega⟩
      rw [embed, PTree.eval, ihg _ _ (by omega), ihh _ _ (by omega), BForm.eval]
      cases g.eval x <;> cases h.eval x <;> rfl
    | false =>
      obtain ⟨H, rfl⟩ : ∃ H', H = H' + 2 := ⟨H - 2, by omega⟩
      rw [embed, PTree.eval, PTree.eval, ihg _ _ (by omega), ihh _ _ (by omega),
        PTree.eval_constT, BForm.eval]
      cases g.eval x <;> cases h.eval x <;> rfl
  | or g h ihg ihh =>
    simp only [BForm.depth] at hH
    cases neg with
    | false =>
      obtain ⟨H, rfl⟩ : ∃ H', H = H' + 1 := ⟨H - 1, by omega⟩
      rw [embed, PTree.eval, ihg _ _ (by omega), ihh _ _ (by omega), BForm.eval]
      cases g.eval x <;> cases h.eval x <;> rfl
    | true =>
      obtain ⟨H, rfl⟩ : ∃ H', H = H' + 2 := ⟨H - 2, by omega⟩
      rw [embed, PTree.eval, PTree.eval, ihg _ _ (by omega), ihh _ _ (by omega),
        PTree.eval_constT, BForm.eval]
      cases g.eval x <;> cases h.eval x <;> rfl

lemma mem_nandTreeLang_ofFn {H : ℕ} (t : PTree n H) (x : Fin n → Bool) :
    List.ofFn (fun j : Fin (2 ^ H) => (t.label j).eval x) ∈ NandTreeLang ↔ t.eval x = true := by
  change nandTree (fun i => (List.ofFn fun j : Fin (2 ^ H) => (t.label j).eval x).getD i false)
    (Nat.log 2 (List.ofFn fun j : Fin (2 ^ H) => (t.label j).eval x).length) 0 = true ↔ _
  rw [List.length_ofFn, Nat.log_pow (by norm_num),
    PTree.nandTree_eq_eval t x _ 0 fun i hi => by
      rw [zero_add]
      exact getD_ofFn (fun j : Fin (2 ^ H) => (t.label j).eval x) i hi]

/-! ### The reduction -/

lemma pow_bound (H c : ℕ) : 2 * 2 ^ H + ((2 ^ H) ^ c + c) ≤ 2 ^ ((c + 1) * H + c + 3) := by
  have hH : H ≤ (c + 1) * H := Nat.le_mul_of_pos_left H (Nat.succ_pos c)
  have hcH : H * c ≤ (c + 1) * H := by
    rw [Nat.mul_comm H c]
    exact Nat.mul_le_mul_right H (Nat.le_succ c)
  have h1 : 2 * 2 ^ H ≤ 2 ^ ((c + 1) * H + c + 1) := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : (2 ^ H) ^ c ≤ 2 ^ ((c + 1) * H + c + 1) := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : c ≤ 2 ^ ((c + 1) * H + c + 1) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h4 : 2 ^ ((c + 1) * H + c + 3) = 4 * 2 ^ ((c + 1) * H + c + 1) := by ring
  rw [h4]
  refine (Nat.add_le_add h1 (Nat.add_le_add h2 h3)).trans ?_
  generalize 2 ^ ((c + 1) * H + c + 1) = P
  omega

/-- If balanced formula evaluation has polynomial-size constant-depth threshold circuits, then so
does every language in `NC¹`. -/
theorem NC1_subset_TC0_of_nandTreeLang (h : NandTreeLang ∈ TC0) : NC1 ⊆ TC0 := by
  obtain ⟨d, c, hT⟩ := h
  rintro L ⟨c₁, hL⟩
  refine mem_TC0_of_log_size L (d + 1) (72 * c₁ * (c + 1))
    ((72 * c₁ + 2) * (c + 1) + c + 3) fun n => ?_
  obtain ⟨C, hfan, hdepth, -, hdec⟩ := hL n
  have hform : 2 * C.toForm.depth ≤ 72 * c₁ * Nat.log 2 n + (72 * c₁ + 2) := by
    have h1 := C.depth_toForm_le
    have h2 : Nat.size C.fanIn ≤ 2 := Nat.size_le.2 (lt_of_le_of_lt hfan (by norm_num))
    have h3 : (16 * Nat.size C.fanIn + 4) * C.depth ≤ 36 * (c₁ * Nat.log 2 n + c₁) :=
      Nat.mul_le_mul (by omega) hdepth
    have h4 : 2 * (36 * (c₁ * Nat.log 2 n + c₁) + 1) =
        72 * c₁ * Nat.log 2 n + (72 * c₁ + 2) := by ring
    rw [← h4]
    omega
  obtain ⟨H, hH⟩ : ∃ H, H = 72 * c₁ * Nat.log 2 n + (72 * c₁ + 2) := ⟨_, rfl⟩
  rw [← hH] at hform
  have hexp : 72 * c₁ * (c + 1) * Nat.log 2 n + ((72 * c₁ + 2) * (c + 1) + c + 3) =
      (c + 1) * H + c + 3 := by
    rw [hH]
    ring
  rw [hexp]
  obtain ⟨T, hTd, hTs, hTdec⟩ := hT (2 ^ H)
  refine ⟨T.subst (embed C.toForm false H).label,
    (Circuit.depth_subst_le _ _).trans (Nat.succ_le_succ hTd), ?_, fun x => ?_⟩
  · exact (Circuit.size_add_wires_subst_le _ T).trans
      ((Nat.add_le_add_left hTs _).trans (pow_bound H c))
  · rw [Circuit.eval_subst, hTdec, mem_nandTreeLang_ofFn, eval_embed _ _ _ hform,
      Circuit.eval_toForm]
    simpa using hdec x

/-- **Balanced formula evaluation is complete for the `TC⁰` versus `NC¹` question.** -/
theorem TC0_eq_NC1_iff : TC0 = NC1 ↔ NandTreeLang ∈ TC0 :=
  ⟨fun h => h ▸ nandTreeLang_mem_NC1,
    fun h => Set.Subset.antisymm TC0_subset_NC1 (NC1_subset_TC0_of_nandTreeLang h)⟩

end TruthMines.Core.Complexity.Threshold
