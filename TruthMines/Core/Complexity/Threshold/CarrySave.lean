module

public import TruthMines.Core.Complexity.Threshold.Formula
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Size

/-!
# Logarithmic-depth formulas for threshold gates

`BForm.thrForm t k fs` is a Boolean formula over binary `AND`/`OR` and `NOT` that accepts when at
least `t` of the `k` formulas `fs` accept.  Its depth exceeds the depth of the deepest `fs j` by at
most `16 * Nat.size k + 3`, which is logarithmic in `k`.

The construction is carry-save addition (Wallace, Ofman): a number is a sequence of formulas for
its binary digits, three numbers are replaced by two with the same sum by one layer of full adders
of constant depth, and a balanced tree of such steps adds the `k` input bits in depth `O(log k)`,
leaving two numbers of `Nat.size k` digits.  The comparison of their sum with `t` depends on
`2 * Nat.size k` formulas only and is expanded by cases on their values.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Complexity.Threshold

variable {n : ℕ}

namespace BForm

lemma modEq_of_eq {m a b : ℕ} (h : a = b) : a ≡ b [MOD m] :=
  h ▸ Nat.ModEq.refl a

/-- Exclusive or of two formulas. -/
def xor (f g : BForm n) : BForm n := or (and f (not g)) (and (not f) g)

/-- Sum digit of a full adder. -/
def xor3 (f g h : BForm n) : BForm n := xor (xor f g) h

/-- Carry digit of a full adder. -/
def maj3 (f g h : BForm n) : BForm n := or (and f g) (or (and f h) (and g h))

lemma toNat_xor3_add (f g h : BForm n) (x : Fin n → Bool) :
    ((xor3 f g h).eval x).toNat + 2 * ((maj3 f g h).eval x).toNat =
      (f.eval x).toNat + (g.eval x).toNat + (h.eval x).toNat := by
  simp only [xor3, xor, maj3, eval]
  cases f.eval x <;> cases g.eval x <;> cases h.eval x <;> rfl

lemma depth_xor3_le (f g h : BForm n) (D : ℕ) (hf : f.depth ≤ D) (hg : g.depth ≤ D)
    (hh : h.depth ≤ D) : (xor3 f g h).depth ≤ D + 6 := by
  simp only [xor3, xor, depth]
  omega

lemma depth_maj3_le (f g h : BForm n) (D : ℕ) (hf : f.depth ≤ D) (hg : g.depth ≤ D)
    (hh : h.depth ≤ D) : (maj3 f g h).depth ≤ D + 3 := by
  simp only [maj3, depth]
  omega

/-- Value of the first `W` binary digits of a number given by formulas for its digits. -/
def val (W : ℕ) (N : ℕ → BForm n) (x : Fin n → Bool) : ℕ :=
  ∑ i ∈ Finset.range W, ((N i).eval x).toNat * 2 ^ i

/-- Sum digits of a layer of full adders. -/
def csaSum (A B C : ℕ → BForm n) : ℕ → BForm n :=
  fun i => xor3 (A i) (B i) (C i)

/-- Carry digits of a layer of full adders, moved one place up. -/
def csaCarry (A B C : ℕ → BForm n) : ℕ → BForm n
  | 0 => const false
  | i + 1 => maj3 (A i) (B i) (C i)

lemma val_csa (W : ℕ) (A B C : ℕ → BForm n) (x : Fin n → Bool) :
    val W (csaSum A B C) x + val W (csaCarry A B C) x ≡
      val W A x + val W B x + val W C x [MOD 2 ^ W] := by
  have h1 : val W (csaSum A B C) x + val (W + 1) (csaCarry A B C) x =
      val W A x + val W B x + val W C x := by
    simp only [val]
    rw [Finset.sum_range_succ', ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    simp only [csaCarry, eval, Bool.toNat_false, zero_mul, add_zero]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := toNat_xor3_add (A i) (B i) (C i) x
    simp only [csaSum]
    rw [pow_succ, ← add_mul, ← add_mul, ← this]
    ring
  have h2 : val (W + 1) (csaCarry A B C) x =
      val W (csaCarry A B C) x + ((csaCarry A B C W).eval x).toNat * 2 ^ W := by
    simp only [val]
    rw [Finset.sum_range_succ]
  rw [← h1, h2, ← add_assoc]
  exact (Nat.add_mul_mod_self_right _ _ _).symm

lemma depth_csaSum_le (A B C : ℕ → BForm n) (D : ℕ) (hA : ∀ i, (A i).depth ≤ D)
    (hB : ∀ i, (B i).depth ≤ D) (hC : ∀ i, (C i).depth ≤ D) (i : ℕ) :
    (csaSum A B C i).depth ≤ D + 6 :=
  depth_xor3_le _ _ _ D (hA i) (hB i) (hC i)

lemma depth_csaCarry_le (A B C : ℕ → BForm n) (D : ℕ) (hA : ∀ i, (A i).depth ≤ D)
    (hB : ∀ i, (B i).depth ≤ D) (hC : ∀ i, (C i).depth ≤ D) (i : ℕ) :
    (csaCarry A B C i).depth ≤ D + 6 := by
  cases i with
  | zero =>
    simp only [csaCarry, depth]
    omega
  | succ i =>
    have := depth_maj3_le _ _ _ D (hA i) (hB i) (hC i)
    simp only [csaCarry]
    omega

/-- A number in carry-save form: two digit sequences whose values are added. -/
abbrev CS (n : ℕ) : Type := (ℕ → BForm n) × (ℕ → BForm n)

/-- Value of the first `W` digits of a carry-save number. -/
def pval (W : ℕ) (p : CS n) (x : Fin n → Bool) : ℕ :=
  val W p.1 x + val W p.2 x

/-- Add two carry-save numbers by two layers of full adders. -/
def merge (p q : CS n) : CS n :=
  (csaSum (csaSum p.1 p.2 q.1) (csaCarry p.1 p.2 q.1) q.2,
    csaCarry (csaSum p.1 p.2 q.1) (csaCarry p.1 p.2 q.1) q.2)

lemma pval_merge (W : ℕ) (p q : CS n) (x : Fin n → Bool) :
    pval W (merge p q) x ≡ pval W p x + pval W q x [MOD 2 ^ W] := by
  have h1 := val_csa W (csaSum p.1 p.2 q.1) (csaCarry p.1 p.2 q.1) q.2 x
  have h2 := (val_csa W p.1 p.2 q.1 x).add_right (val W q.2 x)
  refine (h1.trans h2).trans (modEq_of_eq ?_)
  simp only [pval]
  omega

/-- Every digit formula of a carry-save number has depth at most `D`. -/
def DepthLE (p : CS n) (D : ℕ) : Prop :=
  ∀ i, (p.1 i).depth ≤ D ∧ (p.2 i).depth ≤ D

lemma depthLE_merge (p q : CS n) (D : ℕ) (hp : DepthLE p D) (hq : DepthLE q D) :
    DepthLE (merge p q) (D + 12) := by
  have hs : ∀ i, (csaSum p.1 p.2 q.1 i).depth ≤ D + 6 :=
    depth_csaSum_le _ _ _ D (fun i => (hp i).1) (fun i => (hp i).2) fun i => (hq i).1
  have hc : ∀ i, (csaCarry p.1 p.2 q.1 i).depth ≤ D + 6 :=
    depth_csaCarry_le _ _ _ D (fun i => (hp i).1) (fun i => (hp i).2) fun i => (hq i).1
  have hq2 : ∀ i, (q.2 i).depth ≤ D + 6 := fun i => (hq i).2.trans (Nat.le_add_right _ _)
  exact fun i => ⟨depth_csaSum_le _ _ _ (D + 6) hs hc hq2 i,
    depth_csaCarry_le _ _ _ (D + 6) hs hc hq2 i⟩

/-- Carry-save sum of the `2 ^ r` formulas `f lo, …, f (lo + 2 ^ r - 1)`, read as bits. -/
def csum (f : ℕ → BForm n) : ℕ → ℕ → CS n
  | 0, lo => (fun i => if i = 0 then f lo else const false, fun _ => const false)
  | r + 1, lo => merge (csum f r lo) (csum f r (lo + 2 ^ r))

lemma pval_csum (W : ℕ) (f : ℕ → BForm n) (x : Fin n → Bool) (r lo : ℕ) :
    pval W (csum f r lo) x ≡
      ∑ j ∈ Finset.range (2 ^ r), ((f (lo + j)).eval x).toNat [MOD 2 ^ W] := by
  induction r generalizing lo with
  | zero =>
    cases W with
    | zero => simpa using Nat.modEq_one
    | succ W =>
      refine modEq_of_eq ?_
      simp [pval, val, csum, Finset.sum_range_succ', eval]
  | succ r ih =>
    have h := (pval_merge W (csum f r lo) (csum f r (lo + 2 ^ r)) x).trans
      ((ih lo).add (ih (lo + 2 ^ r)))
    refine h.trans (modEq_of_eq ?_)
    rw [pow_succ, mul_two, Finset.sum_range_add]
    simp only [add_assoc]

lemma depthLE_csum (f : ℕ → BForm n) (D : ℕ) (hf : ∀ j, (f j).depth ≤ D) (r lo : ℕ) :
    DepthLE (csum f r lo) (D + 1 + 12 * r) := by
  induction r generalizing lo with
  | zero =>
    intro i
    constructor
    · simp only [csum]
      split_ifs
      · exact (hf lo).trans (by omega)
      · simp only [depth]
        omega
    · simp only [csum, depth]
      omega
  | succ r ih =>
    have := depthLE_merge _ _ _ (ih lo) (ih (lo + 2 ^ r))
    simpa [csum, Nat.mul_succ, add_assoc] using this

/-- Expansion by cases on the values of a list of formulas: a formula for `F` applied to the list
of their values. -/
def shannon : List (BForm n) → (List Bool → Bool) → BForm n
  | [], F => const (F [])
  | g :: gs, F =>
      or (and g (shannon gs fun bs => F (true :: bs)))
        (and (not g) (shannon gs fun bs => F (false :: bs)))

lemma eval_shannon (gs : List (BForm n)) (F : List Bool → Bool) (x : Fin n → Bool) :
    (shannon gs F).eval x = F (gs.map fun g => g.eval x) := by
  induction gs generalizing F with
  | nil => rfl
  | cons g gs ih =>
    simp only [shannon, eval, ih, List.map_cons]
    cases g.eval x <;> simp

lemma depth_shannon_le (gs : List (BForm n)) (F : List Bool → Bool) (D : ℕ)
    (h : ∀ g ∈ gs, g.depth ≤ D) : (shannon gs F).depth ≤ D + 1 + 2 * gs.length := by
  induction gs generalizing F with
  | nil =>
    simp only [shannon, depth]
    omega
  | cons g gs ih =>
    have hg : g.depth ≤ D := h g List.mem_cons_self
    have h1 := ih (fun bs => F (true :: bs)) fun g' hg' => h g' (List.mem_cons_of_mem _ hg')
    have h0 := ih (fun bs => F (false :: bs)) fun g' hg' => h g' (List.mem_cons_of_mem _ hg')
    simp only [shannon, depth, List.length_cons]
    omega

/-- Value of a list of binary digits, least significant first. -/
def ofBits : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * ofBits bs

lemma ofBits_map_range (b : ℕ → Bool) (W : ℕ) :
    ofBits ((List.range W).map b) = ∑ i ∈ Finset.range W, (b i).toNat * 2 ^ i := by
  induction W generalizing b with
  | zero => rfl
  | succ W ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, ofBits, ih,
      Finset.sum_range_succ', Finset.mul_sum]
    simp only [Function.comp_apply, pow_zero, mul_one, pow_succ]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

/-- The sequence `fs` continued by the constant `false`. -/
def padded (k : ℕ) (fs : Fin k → BForm n) : ℕ → BForm n :=
  fun j => if h : j < k then fs ⟨j, h⟩ else const false

lemma sum_padded (k : ℕ) (fs : Fin k → BForm n) (x : Fin n → Bool) (m : ℕ) (hm : k ≤ m) :
    ∑ j ∈ Finset.range m, ((padded k fs j).eval x).toNat =
      (Finset.univ.filter fun j => (fs j).eval x = true).card := by
  rw [Finset.card_filter, ← Finset.sum_subset (Finset.range_subset_range.2 hm),
    ← Fin.sum_univ_eq_sum_range fun j => ((padded k fs j).eval x).toNat]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [padded, j.2, dite_true]
    cases (fs j).eval x <;> rfl
  · intro j _ hj
    have : ¬ j < k := by simpa using hj
    simp [padded, this, eval]

/-- A formula accepting when at least `t` of the `k` formulas `fs` accept. -/
def thrForm (t k : ℕ) (fs : Fin k → BForm n) : BForm n :=
  shannon
    ((List.range (Nat.size k)).map (csum (padded k fs) (Nat.size k) 0).1 ++
      (List.range (Nat.size k)).map (csum (padded k fs) (Nat.size k) 0).2)
    fun bs => decide (t ≤
      (ofBits (bs.take (Nat.size k)) + ofBits (bs.drop (Nat.size k))) % 2 ^ Nat.size k)

theorem eval_thrForm (t k : ℕ) (fs : Fin k → BForm n) (x : Fin n → Bool) :
    (thrForm t k fs).eval x =
      decide (t ≤ (Finset.univ.filter fun j => (fs j).eval x = true).card) := by
  set W := Nat.size k with hW
  set p := csum (padded k fs) W 0 with hp
  have hk : k < 2 ^ W := Nat.lt_size_self k
  have hcount : (Finset.univ.filter fun j => (fs j).eval x = true).card < 2 ^ W :=
    lt_of_le_of_lt ((Finset.card_filter_le _ _).trans (by simp)) hk
  have hmod : pval W p x % 2 ^ W =
      (Finset.univ.filter fun j => (fs j).eval x = true).card := by
    have h := pval_csum W (padded k fs) x W 0
    simp only [zero_add] at h
    rw [sum_padded k fs x (2 ^ W) hk.le] at h
    rw [← Nat.mod_eq_of_lt hcount]
    exact h
  rw [thrForm, eval_shannon, List.map_append, List.map_map, List.map_map,
    List.take_left' (by simp), List.drop_left' (by simp)]
  have e1 : ofBits ((List.range W).map ((fun g : BForm n => g.eval x) ∘ p.1)) = val W p.1 x :=
    ofBits_map_range (fun i => (p.1 i).eval x) W
  have e2 : ofBits ((List.range W).map ((fun g : BForm n => g.eval x) ∘ p.2)) = val W p.2 x :=
    ofBits_map_range (fun i => (p.2 i).eval x) W
  rw [e1, e2]
  change decide (t ≤ pval W p x % 2 ^ W) = _
  rw [hmod]

theorem depth_thrForm_le (t k : ℕ) (fs : Fin k → BForm n) (D : ℕ)
    (h : ∀ j, (fs j).depth ≤ D) : (thrForm t k fs).depth ≤ D + 16 * Nat.size k + 3 := by
  have hpad : ∀ j, (padded k fs j).depth ≤ D + 1 := by
    intro j
    simp only [padded]
    split_ifs
    · exact (h _).trans (Nat.le_add_right _ _)
    · simp only [depth]
      omega
  have hp := depthLE_csum (padded k fs) (D + 1) hpad (Nat.size k) 0
  have hd := depth_shannon_le
    ((List.range (Nat.size k)).map (csum (padded k fs) (Nat.size k) 0).1 ++
      (List.range (Nat.size k)).map (csum (padded k fs) (Nat.size k) 0).2)
    (fun bs => decide (t ≤
      (ofBits (bs.take (Nat.size k)) + ofBits (bs.drop (Nat.size k))) % 2 ^ Nat.size k))
    (D + 1 + 1 + 12 * Nat.size k) (by
      intro g hg
      rcases List.mem_append.1 hg with hg | hg
      · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hg
        exact (hp i).1
      · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hg
        exact (hp i).2)
  rw [thrForm]
  simp only [List.length_append, List.length_map, List.length_range] at hd
  omega

end BForm

end TruthMines.Core.Complexity.Threshold
