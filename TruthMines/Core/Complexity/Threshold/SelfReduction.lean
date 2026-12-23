module

public import TruthMines.Core.Complexity.Threshold.FormulaEvaluation

/-!
# Self-reducibility of balanced formula evaluation and size amplification

The complete `NAND` tree of height `H₁ + H₂` is the tree of height `H₁` applied to the values of
`2 ^ H₁` trees of height `H₂` on disjoint blocks of leaves (`nandTree_add`).  Threshold circuits
compose the same way: `TreeCkt.comp`.

Composing a fixed polynomial-size family on top of a recursively built family gives circuits of
almost linear size (`TreeCkt.amplify`): if trees of every height `H` have depth-`d` circuits with
`A * (2 ^ H) ^ (k + 1)` gates and wires, then for every `t` the tree on
`N = 2 ^ (((k + 1) ^ (t + 1) - k ^ (t + 1)) * h₀)` leaves has a circuit of depth `(t + 1) * d` with
`(t + 1) * A * 2 ^ ((k + 1) ^ (t + 1) * h₀)` gates and wires, which is `(t + 1) * A * N ^ (1 + ε)`
for `ε = 1 / (((k + 1) / k) ^ (t + 1) - 1)`.  The excess `ε` over linear size decays exponentially
in the depth.

Together with `TC0_eq_NC1_iff` this is the amplification of Allender and Koucký in the form of
Chen and Tell, for this language: a lower bound `N ^ (1 + ε)` with `ε` decaying slower than every
exponential in the depth separates `TC⁰` from `NC¹` (`TC0_ne_NC1_of_no_small_treeCkt`), and the
separation is equivalent to such bounds (`TC0_ne_NC1_iff_no_small_treeCkt`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Complexity.Threshold

variable {n : ℕ}

lemma nandTree_congr (y y' : ℕ → Bool) (H lo lo' : ℕ)
    (h : ∀ j < 2 ^ H, y (lo + j) = y' (lo' + j)) : nandTree y H lo = nandTree y' H lo' := by
  induction H generalizing lo lo' with
  | zero => simpa [nandTree] using h 0 (by norm_num)
  | succ H ih =>
    rw [nandTree, nandTree, ih lo lo' fun j hj => h j (by rw [pow_succ]; omega),
      ih (lo + 2 ^ H) (lo' + 2 ^ H) fun j hj => by
        have := h (2 ^ H + j) (by rw [pow_succ]; omega)
        simpa [add_assoc] using this]

/-- The tree of height `H₁ + H₂` is the tree of height `H₁` over trees of height `H₂`. -/
lemma nandTree_add (y : ℕ → Bool) (H₁ H₂ lo a : ℕ) :
    nandTree y (H₁ + H₂) (lo + a * 2 ^ H₂) =
      nandTree (fun i => nandTree y H₂ (lo + i * 2 ^ H₂)) H₁ a := by
  induction H₁ generalizing a with
  | zero => simp [nandTree]
  | succ H₁ ih =>
    have e : lo + a * 2 ^ H₂ + 2 ^ (H₁ + H₂) = lo + (a + 2 ^ H₁) * 2 ^ H₂ := by
      rw [pow_add]
      ring
    rw [Nat.succ_add, nandTree, nandTree, ih a, e, ih (a + 2 ^ H₁)]

/-- A circuit with `k` output wires. -/
structure Multi (n k : ℕ) : Type where
  /-- Number of gates. -/
  size : ℕ
  /-- The gates. -/
  dag : Dag n size
  /-- The output wires. -/
  outs : Fin k → Wire n size

namespace Multi

variable {m : ℕ}

/-- `k` copies of the circuit `B`, copy `i` reading variable `σ i j` in place of its variable
`j`. -/
def copies (σ : ℕ → Fin m → Fin n) (B : Circuit m) : (k : ℕ) → Multi n k
  | 0 => ⟨0, .nil, Fin.elim0⟩
  | k + 1 =>
    ⟨(copies σ B k).size + B.size, (copies σ B k).dag.plug (fun j => .inl (σ k j)) B.dag,
      Fin.lastCases (Dag.plugWire (fun j => .inl (σ k j)) _ B.out)
        fun i => Sum.map id (Fin.castAdd _) ((copies σ B k).outs i)⟩

lemma eval_copies (σ : ℕ → Fin m → Fin n) (B : Circuit m) (k : ℕ) (x : Fin n → Bool)
    (i : Fin k) :
    Sum.elim x ((copies σ B k).dag.eval x) ((copies σ B k).outs i) =
      B.eval fun j => x (σ i j) := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    cases i using Fin.lastCases with
    | last =>
      simp only [copies, Fin.lastCases_last]
      rw [Dag.elim_eval_plugWire]
      rfl
    | cast i =>
      simp only [copies, Fin.lastCases_castSucc]
      rw [Dag.elim_eval_plug_map]
      exact ih i

lemma depth_copies (σ : ℕ → Fin m → Fin n) (B : Circuit m) (k : ℕ) (i : Fin k) :
    Sum.elim (fun _ => 0) (copies σ B k).dag.depth ((copies σ B k).outs i) ≤ B.depth := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    cases i using Fin.lastCases with
    | last =>
      simp only [copies, Fin.lastCases_last]
      have := Dag.elim_depth_plugWire_le (copies σ B k).dag (fun j => .inl (σ k j)) B.dag 0
        (fun _ => le_rfl) B.out
      rwa [zero_add] at this
    | cast i =>
      simp only [copies, Fin.lastCases_castSucc]
      rw [Dag.elim_depth_plug_map]
      exact ih i

lemma size_copies (σ : ℕ → Fin m → Fin n) (B : Circuit m) (k : ℕ) :
    (copies σ B k).size = k * B.size := by
  induction k with
  | zero => simp [copies]
  | succ k ih => simp [copies, ih, Nat.succ_mul]

lemma wires_copies (σ : ℕ → Fin m → Fin n) (B : Circuit m) (k : ℕ) :
    (copies σ B k).dag.wires = k * B.wires := by
  induction k with
  | zero => simp [copies, Dag.wires]
  | succ k ih => simp [copies, Dag.wires_plug, ih, Nat.succ_mul, Circuit.wires]

variable {k : ℕ}

/-- Feed the outputs of a multi-output circuit into the circuit `T`. -/
def over (M : Multi n k) (T : Circuit k) : Circuit n :=
  ⟨M.size + T.size, M.dag.plug M.outs T.dag, Dag.plugWire M.outs _ T.out⟩

lemma eval_over (M : Multi n k) (T : Circuit k) (x : Fin n → Bool) :
    (M.over T).eval x = T.eval fun i => Sum.elim x (M.dag.eval x) (M.outs i) :=
  Dag.elim_eval_plugWire M.dag M.outs T.dag x T.out

lemma depth_over_le (M : Multi n k) (T : Circuit k) (δ : ℕ)
    (h : ∀ i, Sum.elim (fun _ => 0) M.dag.depth (M.outs i) ≤ δ) :
    (M.over T).depth ≤ δ + T.depth :=
  Dag.elim_depth_plugWire_le M.dag M.outs T.dag δ h T.out

lemma size_add_wires_over (M : Multi n k) (T : Circuit k) :
    (M.over T).size + (M.over T).wires = M.size + M.dag.wires + (T.size + T.wires) := by
  simp only [over, Circuit.wires, Dag.wires_plug]
  omega

end Multi

/-- The leaves read from an input; leaves beyond the input are `false`. -/
def leaves {m : ℕ} (x : Fin m → Bool) : ℕ → Bool :=
  fun i => if h : i < m then x ⟨i, h⟩ else false

/-- The complete `NAND` tree of height `H` has a threshold circuit of depth at most `d` with at
most `s` gates and wires. -/
def TreeCkt (H d s : ℕ) : Prop :=
  ∃ C : Circuit (2 ^ H), C.depth ≤ d ∧ C.size + C.wires ≤ s ∧
    ∀ x, C.eval x = nandTree (leaves x) H 0

/-- Variable `j` of block `i`, for blocks of `2 ^ H₂` consecutive variables. -/
def blockVar (H₁ H₂ : ℕ) (i : ℕ) (j : Fin (2 ^ H₂)) : Fin (2 ^ (H₁ + H₂)) :=
  if h : i * 2 ^ H₂ + j < 2 ^ (H₁ + H₂) then ⟨i * 2 ^ H₂ + j, h⟩ else ⟨0, Nat.two_pow_pos _⟩

lemma blockVar_val (H₁ H₂ i : ℕ) (hi : i < 2 ^ H₁) (j : Fin (2 ^ H₂)) :
    (blockVar H₁ H₂ i j : ℕ) = i * 2 ^ H₂ + j := by
  have h : i * 2 ^ H₂ + j < 2 ^ (H₁ + H₂) := by
    have h1 : (i + 1) * 2 ^ H₂ ≤ 2 ^ H₁ * 2 ^ H₂ := Nat.mul_le_mul_right _ hi
    have h2 := j.2
    rw [pow_add]
    rw [Nat.succ_mul] at h1
    omega
  simp [blockVar, h]

/-- **Self-reducibility.**  A circuit for trees of height `H₁` over copies of a circuit for trees
of height `H₂` computes trees of height `H₁ + H₂`. -/
theorem TreeCkt.comp {H₁ H₂ d₁ d₂ s₁ s₂ : ℕ} (h₁ : TreeCkt H₁ d₁ s₁) (h₂ : TreeCkt H₂ d₂ s₂) :
    TreeCkt (H₁ + H₂) (d₂ + d₁) (2 ^ H₁ * s₂ + s₁) := by
  obtain ⟨T, hTd, hTs, hT⟩ := h₁
  obtain ⟨B, hBd, hBs, hB⟩ := h₂
  refine ⟨(Multi.copies (blockVar H₁ H₂) B (2 ^ H₁)).over T, ?_, ?_, fun x => ?_⟩
  · exact (Multi.depth_over_le _ T B.depth fun i => Multi.depth_copies _ _ _ i).trans
      (Nat.add_le_add hBd hTd)
  · rw [Multi.size_add_wires_over]
    have h3 : 2 ^ H₁ * B.size + 2 ^ H₁ * B.wires ≤ 2 ^ H₁ * s₂ := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left _ hBs
    exact Nat.add_le_add ((congrArg₂ (· + ·) (Multi.size_copies _ B _)
      (Multi.wires_copies _ B _)).le.trans h3) hTs
  · rw [Multi.eval_over, hT]
    have h := nandTree_add (leaves x) H₁ H₂ 0 0
    simp only [zero_mul, add_zero, zero_add] at h
    rw [h]
    refine nandTree_congr _ _ H₁ 0 0 fun i hi => ?_
    simp only [zero_add]
    rw [leaves, dite_eq_left hi, Multi.eval_copies, hB]
    refine nandTree_congr _ _ H₂ 0 (i * 2 ^ H₂) fun j hj => ?_
    have hv := blockVar_val H₁ H₂ i hi ⟨j, hj⟩
    have hlt : i * 2 ^ H₂ + j < 2 ^ (H₁ + H₂) := hv ▸ (blockVar H₁ H₂ i ⟨j, hj⟩).2
    simp only [zero_add, leaves, dite_eq_left hj, dite_eq_left hlt]
    congr 1
    exact Fin.ext hv

/-- **Amplification.**  From depth-`d` circuits of size `A * (2 ^ H) ^ (k + 1)` for trees of every
height `H`, circuits of depth `(t + 1) * d` and size `(t + 1) * A * 2 ^ ((k + 1) ^ (t + 1) * h₀)`
for trees of height `((k + 1) ^ (t + 1) - k ^ (t + 1)) * h₀`. -/
theorem TreeCkt.amplify {d A k : ℕ} (h : ∀ H, TreeCkt H d (A * 2 ^ ((k + 1) * H)))
    (t h₀ : ℕ) :
    TreeCkt (((k + 1) ^ (t + 1) - k ^ (t + 1)) * h₀) ((t + 1) * d)
      ((t + 1) * A * 2 ^ ((k + 1) ^ (t + 1) * h₀)) := by
  induction t generalizing h₀ with
  | zero => simpa using h h₀
  | succ t ih =>
    have hc := (h ((k + 1) ^ (t + 1) * h₀)).comp (ih (k * h₀))
    have hba : k ^ (t + 1) ≤ (k + 1) ^ (t + 1) := Nat.pow_le_pow_left (Nat.le_succ k) _
    obtain ⟨c, hc'⟩ := Nat.exists_eq_add_of_le hba
    have e1 : (k + 1) ^ (t + 1) * h₀ + ((k + 1) ^ (t + 1) - k ^ (t + 1)) * (k * h₀) =
        ((k + 1) ^ (t + 1 + 1) - k ^ (t + 1 + 1)) * h₀ := by
      have s1 : (k + 1) ^ (t + 1) - k ^ (t + 1) = c := by
        rw [hc']
        exact Nat.add_sub_cancel_left _ _
      have s2 : (k + 1) ^ (t + 1 + 1) - k ^ (t + 1 + 1) = k ^ (t + 1) + c * k + c := by
        rw [pow_succ (k + 1) (t + 1), pow_succ k (t + 1), hc']
        have : (k ^ (t + 1) + c) * (k + 1) = k ^ (t + 1) * k + (k ^ (t + 1) + c * k + c) := by
          ring
        rw [this]
        exact Nat.add_sub_cancel_left _ _
      rw [s1, s2, hc']
      ring
    have e2 : (t + 1) * d + d = (t + 1 + 1) * d := by ring
    have e3 : 2 ^ ((k + 1) ^ (t + 1) * h₀) *
          ((t + 1) * A * 2 ^ ((k + 1) ^ (t + 1) * (k * h₀))) +
        A * 2 ^ ((k + 1) * ((k + 1) ^ (t + 1) * h₀)) =
        (t + 1 + 1) * A * 2 ^ ((k + 1) ^ (t + 1 + 1) * h₀) := by
      have hx : 2 ^ ((k + 1) ^ (t + 1) * h₀) *
          ((t + 1) * A * 2 ^ ((k + 1) ^ (t + 1) * (k * h₀))) =
          (t + 1) * A * 2 ^ ((k + 1) ^ (t + 1) * h₀ + (k + 1) ^ (t + 1) * (k * h₀)) := by
        rw [pow_add]
        ring
      have hxy : (k + 1) ^ (t + 1) * h₀ + (k + 1) ^ (t + 1) * (k * h₀) =
          (k + 1) ^ (t + 1 + 1) * h₀ := by ring
      have hE : (k + 1) * ((k + 1) ^ (t + 1) * h₀) = (k + 1) ^ (t + 1 + 1) * h₀ := by ring
      rw [hx, hxy, hE]
      ring
    rw [e1, e2, e3] at hc
    exact hc

lemma treeCkt_of_mem_TC0 (h : NandTreeLang ∈ TC0) :
    ∃ d c : ℕ, ∀ H, TreeCkt H d ((2 ^ H) ^ c + c) := by
  obtain ⟨d, c, hT⟩ := h
  refine ⟨d, c, fun H => ?_⟩
  obtain ⟨C, hd, hs, hdec⟩ := hT (2 ^ H)
  refine ⟨C, hd, hs, fun x => ?_⟩
  rw [Bool.eq_iff_iff, hdec x]
  change nandTree (fun i => (List.ofFn x).getD i false) (Nat.log 2 (List.ofFn x).length) 0 =
    true ↔ _
  rw [List.length_ofFn, Nat.log_pow (by norm_num),
    nandTree_congr _ (leaves x) H 0 0 fun j hj => by
      rw [zero_add, getD_ofFn x j hj, leaves, dite_eq_left hj]]

lemma getD_ofFn_eq_leaves (x : Fin n → Bool) (i : ℕ) :
    (List.ofFn x).getD i false = leaves x i := by
  unfold leaves
  split_ifs with h
  · exact getD_ofFn x i h
  · simp [List.getD_eq_getElem?_getD, h]

/-- The literal reading input variable `i`, or `false` beyond the input. -/
def prefixLit (n i : ℕ) : Lit n :=
  if h : i < n then .pos ⟨i, h⟩ else .const false

lemma eval_prefixLit (x : Fin n → Bool) (i : ℕ) : (prefixLit n i).eval x = leaves x i := by
  unfold prefixLit leaves
  split_ifs <;> rfl

/-- Polynomial-size constant-depth circuits for trees of every height decide `NandTreeLang` on
words of every length. -/
lemma mem_TC0_of_treeCkt {d A k : ℕ} (h : ∀ H, TreeCkt H d (A * 2 ^ ((k + 1) * H))) :
    NandTreeLang ∈ TC0 := by
  refine mem_TC0_of_log_size _ (d + 1) (k + 1) (A + 2) fun n => ?_
  obtain ⟨T, hd, hs, hT⟩ := h (Nat.log 2 n)
  refine ⟨T.subst (prefixLit n), (Circuit.depth_subst_le _ _).trans (Nat.succ_le_succ hd), ?_,
    fun x => ?_⟩
  · refine (Circuit.size_add_wires_subst_le _ T).trans ?_
    have h1 : 2 ^ Nat.log 2 n ≤ 2 ^ ((k + 1) * Nat.log 2 n) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))
    have h2 : A + 2 ≤ 2 ^ (A + 2) := Nat.lt_two_pow_self.le
    calc 2 * 2 ^ Nat.log 2 n + (T.size + T.wires)
        ≤ 2 * 2 ^ ((k + 1) * Nat.log 2 n) + A * 2 ^ ((k + 1) * Nat.log 2 n) :=
          Nat.add_le_add (Nat.mul_le_mul_left 2 h1) hs
      _ = (A + 2) * 2 ^ ((k + 1) * Nat.log 2 n) := by ring
      _ ≤ 2 ^ (A + 2) * 2 ^ ((k + 1) * Nat.log 2 n) := Nat.mul_le_mul_right _ h2
      _ = 2 ^ ((k + 1) * Nat.log 2 n + (A + 2)) := by
          rw [pow_add]
          ring
  · rw [Circuit.eval_subst, hT]
    change _ ↔ nandTree (fun i => (List.ofFn x).getD i false)
      (Nat.log 2 (List.ofFn x).length) 0 = true
    have hc := nandTree_congr
      (leaves fun j : Fin (2 ^ Nat.log 2 n) => (prefixLit n j).eval x)
      (fun i => (List.ofFn x).getD i false) (Nat.log 2 n) 0 0 fun j hj => by
        rw [zero_add, leaves, dite_eq_left hj, eval_prefixLit, getD_ofFn_eq_leaves]
    rw [List.length_ofFn, hc]

lemma treeCkt_pow_of_mem_TC0 (h : NandTreeLang ∈ TC0) :
    ∃ d A k : ℕ, ∀ H, TreeCkt H d (A * 2 ^ ((k + 1) * H)) := by
  obtain ⟨d, c, hfam⟩ := treeCkt_of_mem_TC0 h
  refine ⟨d, c + 1, c, fun H => ?_⟩
  obtain ⟨C, hd, hs, hC⟩ := hfam H
  refine ⟨C, hd, hs.trans ?_, hC⟩
  have hP : (2 ^ H) ^ c ≤ 2 ^ ((c + 1) * H) := by
    rw [← pow_mul]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right H (Nat.le_succ c)
  calc (2 ^ H) ^ c + c ≤ 2 ^ ((c + 1) * H) + c * 2 ^ ((c + 1) * H) :=
        Nat.add_le_add hP (Nat.le_mul_of_pos_right c (Nat.two_pow_pos _))
    _ = (c + 1) * 2 ^ ((c + 1) * H) := by ring

/-- `NandTreeLang ∈ TC⁰` in terms of circuits for trees of each height. -/
theorem nandTreeLang_mem_TC0_iff :
    NandTreeLang ∈ TC0 ↔ ∃ d A k : ℕ, ∀ H, TreeCkt H d (A * 2 ^ ((k + 1) * H)) :=
  ⟨treeCkt_pow_of_mem_TC0, fun ⟨_, _, _, h⟩ => mem_TC0_of_treeCkt h⟩

/-- **Magnification criterion.**  If for all constants `d`, `A`, `k` some tree has no threshold
circuit of the depth and almost linear size that `TreeCkt.amplify` would produce, then
`TC⁰ ≠ NC¹`. -/
theorem TC0_ne_NC1_of_no_small_treeCkt
    (h : ∀ d A k : ℕ, ∃ t h₀ : ℕ,
      ¬ TreeCkt (((k + 1) ^ (t + 1) - k ^ (t + 1)) * h₀) ((t + 1) * d)
        ((t + 1) * A * 2 ^ ((k + 1) ^ (t + 1) * h₀))) : TC0 ≠ NC1 := by
  intro heq
  obtain ⟨d, A, k, hbase⟩ := treeCkt_pow_of_mem_TC0 (TC0_eq_NC1_iff.1 heq)
  obtain ⟨t, h₀, hno⟩ := h d A k
  exact hno (TreeCkt.amplify hbase t h₀)

/-- The separation `TC⁰ ≠ NC¹` is equivalent to the almost-linear lower bounds of
`TC0_ne_NC1_of_no_small_treeCkt`.  The case `t = 0` of the right-hand side is the polynomial lower
bound itself; the content is that a lower bound for any `t` suffices. -/
theorem TC0_ne_NC1_iff_no_small_treeCkt :
    TC0 ≠ NC1 ↔ ∀ d A k : ℕ, ∃ t h₀ : ℕ,
      ¬ TreeCkt (((k + 1) ^ (t + 1) - k ^ (t + 1)) * h₀) ((t + 1) * d)
        ((t + 1) * A * 2 ^ ((k + 1) ^ (t + 1) * h₀)) := by
  refine ⟨fun hne d A k => ?_, TC0_ne_NC1_of_no_small_treeCkt⟩
  by_contra hcon
  refine hne (TC0_eq_NC1_iff.2 (mem_TC0_of_treeCkt (d := d) (A := A) (k := k) fun H => ?_))
  have hall : TreeCkt (((k + 1) ^ (0 + 1) - k ^ (0 + 1)) * H) ((0 + 1) * d)
      ((0 + 1) * A * 2 ^ ((k + 1) ^ (0 + 1) * H)) :=
    Classical.byContradiction fun hn => hcon ⟨0, H, hn⟩
  simpa using hall

end TruthMines.Core.Complexity.Threshold
