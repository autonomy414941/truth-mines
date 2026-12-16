import TruthMines.AffinePartitionHardness.Sparse

set_option autoImplicit false

namespace AffinePartitionSparse

def support (p : Nat → Bool) (d : Nat) : List Nat :=
  (List.range d).filter p

def parityAt {α : Type} (touch : Nat → α → Bool) (i : Nat) : List α → Bool
  | [] => false
  | a :: as => Bool.xor (touch i a) (parityAt touch i as)

theorem parityAt_hit {α : Type} (touch : Nat → α → Bool) (i : Nat) (xs : List α)
    (h : parityAt touch i xs = true) : xs.any (touch i) = true := by
  induction xs with
  | nil => simp [parityAt] at h
  | cons x xs ih =>
    cases hx : touch i x with
    | true => simp [hx]
    | false =>
      have ht : parityAt touch i xs = true := by simpa [parityAt,hx] using h
      simp [hx,ih ht]

/-- Scan coordinates in increasing order. An active position becomes the
final coordinate; its exact predecessor support is retained. -/
def emitSupport (p : Nat → Bool) : Nat → Option Constraint
  | 0 => none
  | d+1 => if p d then some ⟨support p d, d⟩ else emitSupport p d

theorem support_succ (p : Nat → Bool) (d : Nat) :
    support p (d+1) = support p d ++ (if p d then [d] else []) := by
  unfold support
  rw [List.range_succ,List.filter_append]
  cases h : p d <;> simp [h]

theorem emit_exact (p : Nat → Bool) (d : Nat) :
    match emitSupport p d with
    | none => support p d = []
    | some c => support p d = c.earlier ++ [c.last] ∧ p c.last = true ∧
      c.last < d ∧ ∀ j ∈ c.earlier, j < c.last := by
  induction d with
  | zero => simp [emitSupport,support]
  | succ d ih =>
    cases hd : p d with
    | false =>
      simp only [emitSupport,hd,Bool.false_eq_true,ite_false]
      cases he : emitSupport p d with
      | none => simpa [he,support_succ,hd] using ih
      | some c =>
        rw [he] at ih
        exact ⟨by simpa [support_succ,hd] using ih.1, ih.2.1,
          Nat.lt_trans ih.2.2.1 (Nat.lt_succ_self d), ih.2.2.2⟩
    | true =>
      simp [emitSupport,hd,support_succ]
      intro j hj
      exact List.mem_range.mp (List.mem_filter.mp hj).1

theorem support_empty_iff (p : Nat → Bool) (d : Nat) :
    support p d = [] ↔ ∀ i < d, p i = false := by
  constructor
  · intro h i hi
    cases he : p i with
    | false => rfl
    | true =>
      have hm : i ∈ support p d := List.mem_filter.mpr ⟨List.mem_range.mpr hi, he⟩
      simp [h] at hm
  · intro h
    cases he : support p d with
    | nil => rfl
    | cons i rem =>
      have hi : i ∈ support p d := by simp [he]
      have hh := List.mem_filter.mp hi
      rw [h i (List.mem_range.mp hh.1)] at hh
      simp at hh

def emitTuple {α : Type} (touch : Nat → α → Bool) (d : Nat)
    (xs : List α) : Option Constraint :=
  emitSupport (fun i => parityAt touch i xs) d

theorem emitTuple_none_iff {α : Type} (touch : Nat → α → Bool)
    (d : Nat) (xs : List α) :
    emitTuple touch d xs = none ↔ ∀ i < d, parityAt touch i xs = false := by
  have hh := emit_exact (fun i => parityAt touch i xs) d
  unfold emitTuple
  cases he : emitSupport (fun i => parityAt touch i xs) d with
  | none =>
    rw [he] at hh
    exact ⟨fun _ => (support_empty_iff _ _).mp hh, fun _ => rfl⟩
  | some c =>
    rw [he] at hh
    simp only [Option.some_ne_none,false_iff]
    intro h
    have hp := h c.last hh.2.2.1
    simp [hp] at hh

theorem exact_sparse_palette {α : Type} (xs : List α) (d : Nat)
    (touch : Nat → α → Bool) (hf : ∀ i, xs.countP (touch i) ≤ 3) :
    let k := 6*xs.length + 12*xs.length^3
    let cs := (tuples xs 2 ++ tuples xs 4).filterMap (emitTuple touch d)
    let output := compressSupports k d cs
    (∀ i, output i < 2^(k.log2+1)) ∧
      (∀ ts ∈ tuples xs 2 ++ tuples xs 4,
        evaluate output (support (fun i => parityAt touch i ts) d) = 0 ↔
          ∀ i < d, parityAt touch i ts = false) := by
  intro k cs output
  have facts (ts : List α) (c : Constraint) (he : emitTuple touch d ts = some c) :=
    show support (fun i => parityAt touch i ts) d = c.earlier ++ [c.last] ∧
      parityAt touch c.last ts = true ∧ c.last < d ∧ ∀ j ∈ c.earlier, j < c.last from by
        have hh := emit_exact (fun i => parityAt touch i ts) d
        change emitSupport (fun i => parityAt touch i ts) d = some c at he
        rwa [he] at hh
  have h := cubic_palette_of_emission xs d (emitTuple touch d) touch hf
    (fun ts c he => parityAt_hit touch c.last ts (facts ts c he).2.1)
    (fun ts c he => (facts ts c he).2.2)
  refine ⟨h.1, ?_⟩
  intro ts ht
  cases he : emitTuple touch d ts with
  | none =>
    have hz := (emitTuple_none_iff touch d ts).mp he
    rw [(support_empty_iff _ _).mpr hz]
    exact ⟨fun _ => hz, fun _ => rfl⟩
  | some c =>
    have hc : c ∈ cs := List.mem_filterMap.mpr ⟨ts,ht,he⟩
    have hh := facts ts c he
    rw [hh.1]
    have hf' : ¬∀ i < d, parityAt touch i ts = false := by
      intro habs
      simpa [habs c.last hh.2.2.1] using hh.2.1
    simp only [hf',iff_false]
    intro hz
    apply h.2 c hc
    -- The last coordinate may be placed at the head by XOR commutativity.
    have eq (l : List Nat) : evaluate output (l ++ [c.last]) =
        output c.last ^^^ evaluate output l := by
      induction l with
      | nil => simp [evaluate]
      | cons x l ih =>
        simp only [List.cons_append,evaluate,ih]
        rw [← Nat.xor_assoc, Nat.xor_comm (output x) (output c.last), Nat.xor_assoc]
    rwa [eq] at hz

#print axioms exact_sparse_palette

end AffinePartitionSparse
