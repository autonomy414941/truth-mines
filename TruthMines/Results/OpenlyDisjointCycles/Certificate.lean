module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Fin
public import TruthMines.Results.OpenlyDisjointCycles.Defs

/-!
# Certificates for regular digraphs with small separators

A `Certificate` describes a digraph on the vertices `0, …, n - 1` by bit masks: for every vertex
`v` a `Row` with the set of its out-neighbours, the set of its in-neighbours, a set `W` and a set
`S`. Bit `w` of a mask is set when `w` belongs to the set. `Certificate.Valid` states the
conditions on these numbers, and `Certificate.check` computes them
(`Certificate.valid_of_check`). `Certificate.toDigraph` is the digraph of a valid certificate. It
is `r`-regular (`Certificate.toDigraph_isRegular`), and the pair `(W, S)` is a separator of size
at most `t` at `v` (`Certificate.toDigraph_hasSeparator`).

`Certificate.toDigraph` and the counts read only the bits below position `n`; the two theorems
hold whatever the higher bits are. A certificate with `n = 0` and no rows is valid;
`Certificate.good` in `Main.lean` asks for `0 < n`.
-/

@[expose] public section

namespace TruthMines.Results.OpenlyDisjointCycles

/-- The number of `i < n` such that bit `i` of `m` is set. -/
def bitCount (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => bitCount m n + (m.testBit n).toNat

theorem card_filter_range_testBit (m n : ℕ) :
    ((Finset.range n).filter fun i => m.testBit i = true).card = bitCount m n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp), ih]
      simp [bitCount, h]
    · rw [ih]
      simp [bitCount, h]

/-- The elements of `Fin n` whose bit is set in `m` are counted by `bitCount m n`. -/
theorem ncard_fin_testBit (m n : ℕ) :
    {w : Fin n | m.testBit w.val = true}.ncard = bitCount m n := by
  have himg : Fin.val '' {w : Fin n | m.testBit w.val = true} =
      (↑((Finset.range n).filter fun i => m.testBit i = true) : Set ℕ) := by
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr w.isLt, hw⟩)
    · intro hx
      have hx' : x < n ∧ m.testBit x = true := by simpa using hx
      exact ⟨⟨x, hx'.1⟩, hx'.2, rfl⟩
  rw [← Set.ncard_image_of_injective _ Fin.val_injective, himg, Set.ncard_coe_finset,
    card_filter_range_testBit]

/-- If `a ||| b = b`, then every bit of `a` is a bit of `b`. -/
theorem testBit_of_lor_eq {a b i : ℕ} (h : a ||| b = b) (ha : a.testBit i = true) :
    b.testBit i = true := by
  rw [← h, Nat.testBit_or, ha, Bool.true_or]

/-- If `a &&& b = 0`, then no bit is set in both `a` and `b`. -/
theorem not_testBit_of_land_eq_zero {a b i : ℕ} (h : a &&& b = 0) (ha : a.testBit i = true) :
    ¬b.testBit i = true := by
  intro hb
  have hbit := Nat.testBit_and a b i
  rw [h, Nat.zero_testBit, ha, hb] at hbit
  exact Bool.false_ne_true hbit

/-- The data of one vertex `v`: its number and four sets as bit masks. Bit `w` of a mask says
whether `w` belongs to the set. -/
structure Row where
  /-- The number of the vertex. -/
  v : ℕ
  /-- The out-neighbours of `v`. -/
  out : ℕ
  /-- The in-neighbours of `v`. -/
  inn : ℕ
  /-- The set `W` of the separator at `v`. -/
  closed : ℕ
  /-- The set `S` of the separator at `v`. -/
  sep : ℕ

/-- The data of a digraph on `0, …, n - 1` with a separator for every vertex. -/
structure Certificate where
  /-- The number of vertices. -/
  n : ℕ
  /-- The degree. -/
  r : ℕ
  /-- The bound on the size of the separators. -/
  t : ℕ
  /-- One row per vertex, in the order of the vertices. -/
  rows : List Row

namespace Certificate

/-- The row of the vertex `v`. -/
def rowOf (c : Certificate) (v : ℕ) : Row := c.rows.getD v ⟨0, 0, 0, 0, 0⟩

/-- The conditions on the row `x` of a vertex `v`: `v` has `r` out-neighbours and `r`
in-neighbours, no loop, its out-neighbours agree with the in-neighbour masks of the other rows,
and `(W, S)` is a separator at `v`: `W` contains `v`, `S` has at most `t` elements, every arc
that leaves `W` ends in `S`, and no in-neighbour of `v` lies in `W`. -/
def ValidRow (c : Certificate) (x : Row) : Prop :=
  bitCount x.out c.n = c.r ∧
  bitCount x.inn c.n = c.r ∧
  x.out.testBit x.v = false ∧
  (∀ q ∈ c.rows, x.out.testBit q.v = q.inn.testBit x.v) ∧
  x.closed.testBit x.v = true ∧
  bitCount x.sep c.n ≤ c.t ∧
  (∀ q ∈ c.rows, x.closed.testBit q.v = true →
    q.out ||| (x.closed ||| x.sep) = x.closed ||| x.sep) ∧
  x.inn &&& x.closed = 0

/-- The conditions of `ValidRow` as a computation. -/
def checkRow (c : Certificate) (x : Row) : Bool :=
  Nat.beq (bitCount x.out c.n) c.r &&
  Nat.beq (bitCount x.inn c.n) c.r &&
  !x.out.testBit x.v &&
  c.rows.all (fun q => x.out.testBit q.v == q.inn.testBit x.v) &&
  x.closed.testBit x.v &&
  Nat.ble (bitCount x.sep c.n) c.t &&
  c.rows.all (fun q =>
    !x.closed.testBit q.v || Nat.beq (q.out ||| (x.closed ||| x.sep)) (x.closed ||| x.sep)) &&
  Nat.beq (x.inn &&& x.closed) 0

theorem validRow_of_checkRow {c : Certificate} {x : Row} (h : c.checkRow x = true) :
    c.ValidRow x := by
  simp only [checkRow, Bool.and_eq_true, and_assoc] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, by simpa using h3,
    fun q hq => beq_iff_eq.mp (List.all_eq_true.mp h4 q hq), h5, Nat.le_of_ble_eq_true h6,
    fun q hq hbit => ?_, Nat.eq_of_beq_eq_true h8⟩
  have hq' := List.all_eq_true.mp h7 q hq
  rw [Bool.or_eq_true] at hq'
  rcases hq' with hf | he
  · rw [hbit] at hf
    exact absurd hf (by decide)
  · exact Nat.eq_of_beq_eq_true he

/-- There is one row per vertex, the row at position `v` has the number `v`, and every row
satisfies the conditions. -/
def Valid (c : Certificate) : Prop :=
  c.rows.length = c.n ∧ (∀ p ∈ c.rows.zipIdx, p.1.v = p.2) ∧ ∀ x ∈ c.rows, c.ValidRow x

/-- The conditions of `Valid` as a computation. -/
def check (c : Certificate) : Bool :=
  Nat.beq c.rows.length c.n && c.rows.zipIdx.all (fun p => Nat.beq p.1.v p.2) &&
    c.rows.all c.checkRow

/-- A certificate that passes the computation is valid. -/
theorem valid_of_check {c : Certificate} (h : c.check = true) : c.Valid := by
  simp only [check, Bool.and_eq_true, and_assoc] at h
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨Nat.eq_of_beq_eq_true h1,
    fun p hp => Nat.eq_of_beq_eq_true (List.all_eq_true.mp h2 p hp),
    fun x hx => validRow_of_checkRow (List.all_eq_true.mp h3 x hx)⟩

/-- The row of `v` is the entry at position `v`. -/
theorem rowOf_eq (c : Certificate) {v : ℕ} (hv : v < c.rows.length) : c.rowOf v = c.rows[v] := by
  simp [rowOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv]

/-- The row of `v` is one of the rows. -/
theorem rowOf_mem (c : Certificate) (h : c.Valid) {v : ℕ} (hv : v < c.n) :
    c.rowOf v ∈ c.rows := by
  have hv' : v < c.rows.length := h.1 ▸ hv
  rw [c.rowOf_eq hv']
  exact List.getElem_mem hv'

/-- The row of `v` has the number `v`. -/
theorem rowOf_v (c : Certificate) (h : c.Valid) {v : ℕ} (hv : v < c.n) : (c.rowOf v).v = v := by
  have hv' : v < c.rows.length := h.1 ▸ hv
  refine h.2.1 (c.rowOf v, v) ?_
  rw [List.mem_zipIdx_iff_getElem?]
  simp [rowOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv']

/-- The digraph on `Fin n` described by a valid certificate. -/
def toDigraph (c : Certificate) (h : c.Valid) : Digraph (Fin c.n) where
  Adj u w := (c.rowOf u.val).out.testBit w.val = true
  loopless v hv := by
    have hloop := (h.2.2 _ (c.rowOf_mem h v.isLt)).2.2.1
    rw [c.rowOf_v h v.isLt, hv] at hloop
    exact Bool.false_ne_true hloop.symm

/-- The two kinds of mask describe the same arcs. -/
theorem testBit_inn (c : Certificate) (h : c.Valid) (u v : Fin c.n) :
    (c.rowOf v.val).inn.testBit u.val = (c.rowOf u.val).out.testBit v.val := by
  have hrow := (h.2.2 _ (c.rowOf_mem h u.isLt)).2.2.2.1 _ (c.rowOf_mem h v.isLt)
  rw [c.rowOf_v h u.isLt, c.rowOf_v h v.isLt] at hrow
  exact hrow.symm

/-- The digraph of a valid certificate is `r`-regular. -/
theorem toDigraph_isRegular (c : Certificate) (h : c.Valid) : (c.toDigraph h).IsRegular c.r := by
  intro v
  obtain ⟨hout, hin, -⟩ := h.2.2 _ (c.rowOf_mem h v.isLt)
  refine ⟨?_, ?_⟩
  · show {w : Fin c.n | (c.rowOf v.val).out.testBit w.val = true}.ncard = c.r
    rw [ncard_fin_testBit, hout]
  · have hset : {u : Fin c.n | (c.toDigraph h).Adj u v} =
        {u : Fin c.n | (c.rowOf v.val).inn.testBit u.val = true} := by
      ext u
      show (c.rowOf u.val).out.testBit v.val = true ↔ (c.rowOf v.val).inn.testBit u.val = true
      rw [c.testBit_inn h u v]
    rw [hset, ncard_fin_testBit, hin]

/-- In the digraph of a valid certificate every vertex has a separator of size at most `t`. -/
theorem toDigraph_hasSeparator (c : Certificate) (h : c.Valid) (v : Fin c.n) :
    (c.toDigraph h).HasSeparator v c.t := by
  classical
  obtain ⟨-, -, -, -, hmem, hcard, hclosed, hin⟩ := h.2.2 _ (c.rowOf_mem h v.isLt)
  rw [c.rowOf_v h v.isLt] at hmem
  refine ⟨{w | (c.rowOf v.val).closed.testBit w.val = true},
    Finset.univ.filter fun x : Fin c.n => (c.rowOf v.val).sep.testBit x.val = true, hmem, ?_, ?_, ?_⟩
  · intro w hw x hwx
    have hw' : (c.rowOf v.val).closed.testBit (c.rowOf w.val).v = true := by
      rw [c.rowOf_v h w.isLt]
      exact hw
    have hbit := testBit_of_lor_eq (hclosed _ (c.rowOf_mem h w.isLt) hw') hwx
    rw [Nat.testBit_or, Bool.or_eq_true] at hbit
    rcases hbit with hx | hx
    · exact Or.inl hx
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
  · intro u huv hu
    have hbit : (c.rowOf v.val).inn.testBit u.val = true := by
      rw [c.testBit_inn h u v]
      exact huv
    exact not_testBit_of_land_eq_zero hin hbit hu
  · have hset :
        (↑(Finset.univ.filter fun x : Fin c.n => (c.rowOf v.val).sep.testBit x.val = true) :
          Set (Fin c.n)) = {x : Fin c.n | (c.rowOf v.val).sep.testBit x.val = true} := by
      ext x
      simp
    rw [← Set.ncard_coe_finset, hset, ncard_fin_testBit]
    exact hcard

end Certificate

end TruthMines.Results.OpenlyDisjointCycles
