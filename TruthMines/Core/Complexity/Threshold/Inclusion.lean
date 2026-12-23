module

public import TruthMines.Core.Complexity.Threshold.CarrySave

/-!
# `TC⁰ ⊆ NC¹`

Every threshold circuit of depth `d` whose gates have fan-in at most `k` is equivalent to a circuit
of fan-in at most two and depth at most `(16 * Nat.size k + 4) * d + 1`
(`Circuit.exists_fanIn_two`).  Each threshold gate is replaced by the carry-save formula
`BForm.thrForm` of depth `O(log k)`, the DAG is unfolded into a formula, and the formula is laid out
as a circuit.  For constant `d` and polynomial `k` the depth is `O(log n)` and the size is
polynomial, which is the classical inclusion `TC0_subset_NC1`.

Negation gates are free in `Circuit.depth` but count in `BForm.depth`, so a chain of negations is
collapsed while unfolding: `BForm.neg` cancels a negation at the root, and the induction bounds the
depth below a root negation (`BForm.ndepth`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Complexity.Threshold

variable {n : ℕ}

namespace BForm

/-- Negation that cancels a negation at the root. -/
def neg : BForm n → BForm n
  | not f => f
  | f => not f

/-- Depth below the negation at the root, if there is one. -/
def ndepth : BForm n → ℕ
  | not f => f.depth
  | f => f.depth

lemma eval_neg (f : BForm n) (x : Fin n → Bool) : (neg f).eval x = !f.eval x := by
  cases f <;> simp [neg, eval]

lemma ndepth_le_depth (f : BForm n) : f.ndepth ≤ f.depth := by
  cases f <;> simp [ndepth, depth]

lemma depth_le_ndepth_succ (f : BForm n) : f.depth ≤ f.ndepth + 1 := by
  cases f <;> simp [ndepth, depth]

lemma ndepth_neg_le (f : BForm n) : (neg f).ndepth ≤ f.ndepth := by
  cases f with
  | not g => exact ndepth_le_depth g
  | var i => simp [neg, ndepth, depth]
  | const b => simp [neg, ndepth, depth]
  | and f g => simp [neg, ndepth, depth]
  | or f g => simp [neg, ndepth, depth]

end BForm

namespace Gate

variable {s : ℕ}

/-- The formula of a gate from the formulas of the wires before it. -/
def toForm : Gate n s → (Wire n s → BForm n) → BForm n
  | .not w, v => (v w).neg
  | .thr t k ws, v => BForm.thrForm t k fun j => v (ws j)

lemma eval_toForm (g : Gate n s) (v : Wire n s → BForm n) (x : Fin n → Bool) :
    (g.toForm v).eval x = g.eval fun w => (v w).eval x := by
  cases g with
  | not w => exact BForm.eval_neg _ _
  | thr t k ws => exact BForm.eval_thrForm _ _ _ _

lemma ndepth_toForm_le (g : Gate n s) (v : Wire n s → BForm n) (δ : Wire n s → ℕ) (B : ℕ)
    (hB : 16 * Nat.size g.fanIn + 4 ≤ B) (hv : ∀ w, (v w).ndepth ≤ B * δ w) :
    (g.toForm v).ndepth ≤ B * g.depth δ := by
  cases g with
  | not w => exact (BForm.ndepth_neg_le _).trans (hv w)
  | thr t k ws =>
    simp only [fanIn] at hB
    have hD : ∀ j, (v (ws j)).depth ≤ B * (Finset.univ.sup fun j => δ (ws j)) + 1 := fun j =>
      (BForm.depth_le_ndepth_succ _).trans (Nat.succ_le_succ ((hv (ws j)).trans
        (Nat.mul_le_mul_left B (Finset.le_sup (f := fun j => δ (ws j)) (Finset.mem_univ j)))))
    have h := BForm.depth_thrForm_le t k (fun j => v (ws j)) _ hD
    refine (BForm.ndepth_le_depth _).trans (h.trans ?_)
    simp only [depth, Nat.mul_succ]
    omega

end Gate

namespace Dag

variable {s : ℕ}

/-- The formulas of all gates, obtained by unfolding the DAG. -/
def toForm (d : Dag n s) : Fin s → BForm n :=
  d.run BForm.var fun _ g v => g.toForm v

lemma eval_toForm (d : Dag n s) (x : Fin n → Bool) (i : Fin s) :
    (d.toForm i).eval x = d.eval x i := by
  induction d with
  | nil => exact i.elim0
  | snoc d g ih =>
    cases i using Fin.lastCases with
    | last =>
      rw [toForm, eval, run_snoc_last, run_snoc_last, Gate.eval_toForm]
      congr 1
      funext w
      cases w with
      | inl a => rfl
      | inr b => exact ih b
    | cast i =>
      rw [toForm, eval, run_snoc_castSucc, run_snoc_castSucc]
      exact ih i

lemma ndepth_toForm_le (d : Dag n s) (B : ℕ) (hB : 16 * Nat.size d.fanIn + 4 ≤ B) (i : Fin s) :
    (d.toForm i).ndepth ≤ B * d.depth i := by
  induction d with
  | nil => exact i.elim0
  | snoc d g ih =>
    simp only [fanIn] at hB
    have hd : 16 * Nat.size d.fanIn + 4 ≤ B := by
      have := Nat.size_le_size (le_max_left d.fanIn g.fanIn)
      omega
    have hg : 16 * Nat.size g.fanIn + 4 ≤ B := by
      have := Nat.size_le_size (le_max_right d.fanIn g.fanIn)
      omega
    cases i using Fin.lastCases with
    | last =>
      rw [toForm, depth, run_snoc_last, run_snoc_last]
      refine g.ndepth_toForm_le _ _ B hg fun w => ?_
      cases w with
      | inl a => simp [BForm.ndepth, BForm.depth]
      | inr b => exact ih hd b
    | cast i =>
      rw [toForm, depth, run_snoc_castSucc, run_snoc_castSucc]
      exact ih hd i

end Dag

namespace Circuit

/-- The formula computed at the output, obtained by unfolding the circuit. -/
def toForm (C : Circuit n) : BForm n :=
  Sum.elim BForm.var C.dag.toForm C.out

lemma eval_toForm (C : Circuit n) (x : Fin n → Bool) : C.toForm.eval x = C.eval x := by
  rw [toForm, eval]
  cases C.out with
  | inl a => rfl
  | inr b => exact Dag.eval_toForm _ _ _

lemma depth_toForm_le (C : Circuit n) :
    C.toForm.depth ≤ (16 * Nat.size C.fanIn + 4) * C.depth + 1 := by
  refine (BForm.depth_le_ndepth_succ _).trans (Nat.succ_le_succ ?_)
  rw [toForm, depth]
  cases C.out with
  | inl a => simp [BForm.ndepth, BForm.depth]
  | inr b => exact Dag.ndepth_toForm_le _ _ le_rfl b

/-- A threshold circuit of depth `d` and fan-in at most `k` is equivalent to a circuit of fan-in at
most two and depth at most `(16 * Nat.size k + 4) * d + 1`, of size exponential in that depth. -/
theorem exists_fanIn_two (C : Circuit n) :
    ∃ C' : Circuit n, C'.fanIn ≤ 2 ∧
      C'.depth ≤ (16 * Nat.size C.fanIn + 4) * C.depth + 1 ∧
      C'.size + 1 ≤ 2 ^ ((16 * Nat.size C.fanIn + 4) * C.depth + 2) ∧
      ∀ x, C'.eval x = C.eval x :=
  ⟨C.toForm.toCircuit, C.toForm.fanIn_toCircuit_le,
    C.toForm.depth_toCircuit_le.trans C.depth_toForm_le,
    C.toForm.size_toCircuit_lt.trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_succ C.depth_toForm_le)),
    fun x => by rw [BForm.eval_toCircuit, C.eval_toForm]⟩

end Circuit

/-- `2 ^ (a log₂ n + b)` is polynomially bounded in `n`. -/
lemma two_pow_mul_log_add_le (a b m n : ℕ) :
    2 ^ (a * Nat.log 2 n + b) ≤ n ^ (a + b + m) + 2 ^ b := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have : Nat.log 2 n = 0 := Nat.log_of_lt hn
    simp [this]
  · have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    calc 2 ^ (a * Nat.log 2 n + b) = (2 ^ Nat.log 2 n) ^ a * 2 ^ b := by
          rw [pow_add, mul_comm a, pow_mul]
      _ ≤ n ^ a * n ^ b :=
          Nat.mul_le_mul (Nat.pow_le_pow_left h1 a) (Nat.pow_le_pow_left hn b)
      _ = n ^ (a + b) := (pow_add n a b).symm
      _ ≤ n ^ (a + b + m) := Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)
      _ ≤ n ^ (a + b + m) + 2 ^ b := Nat.le_add_right _ _

/-- A polynomial bound has logarithmically many binary digits. -/
lemma size_pow_add_le (c n : ℕ) : Nat.size (n ^ c + c) ≤ c * Nat.log 2 n + c + 1 := by
  rw [Nat.size_le]
  have hn : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h1 : n ^ c ≤ (2 ^ (Nat.log 2 n + 1)) ^ c := Nat.pow_le_pow_left hn.le c
  have h2 : (2 ^ (Nat.log 2 n + 1)) ^ c = 2 ^ (c * Nat.log 2 n + c) := by
    rw [← pow_mul]
    congr 1
    ring
  have h3 : c < 2 ^ c := Nat.lt_two_pow_self
  have h4 : 2 ^ c ≤ 2 ^ (c * Nat.log 2 n + c) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _)
  have h5 : 2 ^ (c * Nat.log 2 n + c + 1) =
      2 ^ (c * Nat.log 2 n + c) + 2 ^ (c * Nat.log 2 n + c) := by
    ring
  rw [h5]
  rw [h2] at h1
  exact Nat.add_lt_add_of_le_of_lt h1 (lt_of_lt_of_le h3 h4)

/-- Circuits of fan-in two, depth `a log₂ n + b` and size `2 ^ (a log₂ n + b)` witness membership
in `NC¹`. -/
lemma mem_NC1_of_log_depth (L : Set (List Bool)) (a b : ℕ)
    (h : ∀ n : ℕ, ∃ C : Circuit n, C.fanIn ≤ 2 ∧ C.depth ≤ a * Nat.log 2 n + b ∧
      C.size ≤ 2 ^ (a * Nat.log 2 n + b) ∧ C.Decides L) : L ∈ NC1 := by
  refine ⟨a + b + 2 ^ b, fun n => ?_⟩
  obtain ⟨C, hf, hd, hs, hdec⟩ := h n
  refine ⟨C, hf, hd.trans (Nat.add_le_add (Nat.mul_le_mul_right _ ?_) ?_), ?_, hdec⟩
  · exact (Nat.le_add_right a b).trans (Nat.le_add_right _ _)
  · exact (Nat.le_add_left b a).trans (Nat.le_add_right _ _)
  · exact hs.trans ((two_pow_mul_log_add_le a b (2 ^ b) n).trans
      (Nat.add_le_add_left (Nat.le_add_left _ _) _))

/-- **`TC⁰ ⊆ NC¹`.**  Polynomial-size constant-depth threshold circuits are simulated by
polynomial-size logarithmic-depth circuits of fan-in two. -/
theorem TC0_subset_NC1 : TC0 ⊆ NC1 := by
  rintro L ⟨d, c, h⟩
  refine mem_NC1_of_log_depth L (16 * c * d) ((16 * c + 20) * d + 2) fun n => ?_
  obtain ⟨C, hdepth, hsize, hdec⟩ := h n
  obtain ⟨C', hfan, hdepth', hsize', heval⟩ := C.exists_fanIn_two
  have hfanC : C.fanIn ≤ n ^ c + c := by
    have := Dag.fanIn_le_wires C.dag
    simp only [Circuit.fanIn, Circuit.wires] at hsize ⊢
    omega
  have hlog : Nat.size C.fanIn ≤ c * Nat.log 2 n + c + 1 :=
    (Nat.size_le_size hfanC).trans (size_pow_add_le c n)
  have h1 : (16 * Nat.size C.fanIn + 4) * C.depth ≤
      (16 * (c * Nat.log 2 n + c + 1) + 4) * d :=
    Nat.mul_le_mul (by omega) hdepth
  have h2 : (16 * (c * Nat.log 2 n + c + 1) + 4) * d + 2 =
      16 * c * d * Nat.log 2 n + ((16 * c + 20) * d + 2) := by ring
  have hB : (16 * Nat.size C.fanIn + 4) * C.depth + 2 ≤
      16 * c * d * Nat.log 2 n + ((16 * c + 20) * d + 2) :=
    h2 ▸ Nat.add_le_add_right h1 2
  refine ⟨C', hfan, ?_, ?_, fun x => by rw [heval]; exact hdec x⟩
  · exact hdepth'.trans ((Nat.le_succ _).trans hB)
  · exact (Nat.le_of_succ_le hsize').trans (Nat.pow_le_pow_right (by norm_num) hB)

end TruthMines.Core.Complexity.Threshold
