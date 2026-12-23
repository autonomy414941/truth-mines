module

public import TruthMines.Core.Probability.StatMech.Percolation.Lattice

/-!
# Planar duality for bond percolation on `ℤ²`

Every edge of `ℤ²` is crossed by one edge of the dual lattice `ℤ² + (1/2, 1/2)`. The dual edge is
open if the edge it crosses is closed. We identify the dual lattice with `ℤ²` by the reflection
`(b + 1/2, a - 1/2) ↦ (a, b)`, which maps the vertical dual crossings of the rectangle
`[0, m + 1] × [0, n]` to the horizontal crossings of `[0, n + 1] × [0, m]`.

* `dualConfig ω`: the dual configuration, as a set of edges of `ℤ²`;
* `setBernoulli_dualConfig`: the dual of percolation with parameter `p` has parameter `1 - p`;
* `dualConfig_mem_crossing_iff`: the rectangle `[0, n + 1] × [0, m]` is crossed in the dual
  configuration exactly if `[0, m + 1] × [0, n]` is not crossed in `ω`;
* `measureReal_crossing_half`: at `p = 1 / 2` the rectangle `[0, n + 1] × [0, n]` is crossed with
  probability `1 / 2`.

No planar topology is used. That one of the two crossings exists is a summation by parts for the
indicator functions of the two clusters of the left side. That they exclude each other follows by
counting the signed crossings of a dual path with the rows of the rectangle.

References: H. Duminil-Copin, *Sixty years of percolation* (arXiv:1712.04651), Section 4.1;
G. Grimmett, *Percolation*, 2nd ed., Chapter 11.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open MeasureTheory ProbabilityTheory unitInterval

/-! ## Edges of `ℤ²` and their duals -/

/-- The edges of `ℤ²`: `(false, i, j)` is the horizontal edge from `(i, j)` to `(i + 1, j)`, and
`(true, i, j)` is the vertical edge from `(i, j)` to `(i, j + 1)`. -/
def planarEdge : Bool × ℤ × ℤ → Sym2 (Fin 2 → ℤ)
  | (false, i, j) => s(![i, j], ![i + 1, j])
  | (true, i, j) => s(![i, j], ![i, j + 1])

/-- The dual edge. The dual lattice `ℤ² + (1/2, 1/2)` is identified with `ℤ²` by sending
`(b + 1/2, a - 1/2)` to `(a, b)`. The edge of the dual lattice which crosses `planarEdge k` then
becomes `planarEdge (dualIndex k)`. -/
def dualIndex : Bool × ℤ × ℤ → Bool × ℤ × ℤ
  | (false, i, j) => (false, j, i)
  | (true, i, j) => (true, j + 1, i - 1)

theorem dualIndex_involutive : Function.Involutive dualIndex := by
  rintro ⟨_ | _, i, j⟩ <;> simp [dualIndex]

theorem planarEdge_mem (k : Bool × ℤ × ℤ) :
    planarEdge k ∈ (integerLattice (Fin 2)).edgeSet := by
  obtain ⟨_ | _, i, j⟩ := k <;> simp [planarEdge, integerLattice_adj, Fin.sum_univ_two]

theorem planarEdge_injective : Function.Injective planarEdge := by
  rintro ⟨_ | _, i, j⟩ ⟨_ | _, i', j'⟩ h <;>
    simp only [planarEdge, Sym2.eq_iff, Matrix.vecCons_inj, and_true, Prod.mk.injEq, true_and,
      reduceCtorEq, false_and] at h ⊢ <;> omega

/-- The dual configuration: an edge is open if the edge it crosses is closed. -/
def dualConfig (ω : Set (Sym2 (Fin 2 → ℤ))) : Set (Sym2 (Fin 2 → ℤ)) :=
  planarEdge '' {k | planarEdge (dualIndex k) ∉ ω}

theorem planarEdge_mem_dualConfig {ω : Set (Sym2 (Fin 2 → ℤ))} {k : Bool × ℤ × ℤ} :
    planarEdge k ∈ dualConfig ω ↔ planarEdge (dualIndex k) ∉ ω :=
  planarEdge_injective.mem_set_image

/-- Two neighbours in `ℤ²` differ by a unit step. -/
theorem integerLattice_adj_cases {x y : Fin 2 → ℤ} (h : (integerLattice (Fin 2)).Adj x y) :
    ∃ i j : ℤ, (x = ![i, j] ∧ y = ![i + 1, j]) ∨ (x = ![i + 1, j] ∧ y = ![i, j]) ∨
      (x = ![i, j] ∧ y = ![i, j + 1]) ∨ (x = ![i, j + 1] ∧ y = ![i, j]) := by
  rw [integerLattice_adj, Fin.sum_univ_two] at h
  have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
  have hy : y = ![y 0, y 1] := by ext i; fin_cases i <;> rfl
  rw [hx, hy]
  simp only [Matrix.vecCons_inj, and_true]
  have h' : (y 0 = x 0 + 1 ∧ y 1 = x 1) ∨ (x 0 = y 0 + 1 ∧ y 1 = x 1) ∨
      (y 0 = x 0 ∧ y 1 = x 1 + 1) ∨ (y 0 = x 0 ∧ x 1 = y 1 + 1) := by
    rcases abs_cases (x 0 - y 0) with h₁ | h₁ <;> rcases abs_cases (x 1 - y 1) with h₂ | h₂ <;>
      omega
  rcases h' with h' | h' | h' | h'
  · exact ⟨x 0, x 1, by omega⟩
  · exact ⟨y 0, x 1, by omega⟩
  · exact ⟨x 0, x 1, by omega⟩
  · exact ⟨x 0, y 1, by omega⟩

/-! ## Crossings of rectangles -/

/-- The rectangle `[0, m] × [0, n]` in `ℤ²`. -/
def rectangle (m n : ℕ) : Finset (Fin 2 → ℤ) := Finset.Icc ![0, 0] ![(m : ℤ), (n : ℤ)]

theorem mem_rectangle {m n : ℕ} {i j : ℤ} :
    ![i, j] ∈ rectangle m n ↔ 0 ≤ i ∧ i ≤ m ∧ 0 ≤ j ∧ j ≤ n := by
  simp only [rectangle, Finset.mem_Icc, Pi.le_def, Fin.forall_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  tauto

/-- The event that the rectangle `[0, m] × [0, n]` is crossed by an open path from its left side
to its right side. -/
def crossing (m n : ℕ) : Set (Set (Sym2 (Fin 2 → ℤ))) :=
  {ω | ∃ i j : ℤ, ConnectedIn (integerLattice (Fin 2)) ω (rectangle m n) ![0, i] ![(m : ℤ), j]}

/-- The sum of the increments of `α` over the first `i` edges of the row `j`, where each increment
is weighted by the value of `κ` on the dual vertex below the edge. -/
def flux (α κ : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ :=
  ∑ b ∈ Finset.range i, κ j b * (α (b + 1) j - α b j)

theorem flux_succ_left (α κ : ℕ → ℕ → ℤ) (i j : ℕ) :
    flux α κ (i + 1) j = flux α κ i j + κ j i * (α (i + 1) j - α i j) :=
  Finset.sum_range_succ _ _

/-- **Discrete planar duality** as a summation by parts. Let `α` be a function on the rectangle
`[0, m + 1] × [0, n]` and `κ` a function on its dual. Suppose that for each edge `α` is constant
along the edge or `κ` is constant along the dual edge. Then the increments of `flux α κ` are the
increments of `α`, weighted by the values of `κ`, also along the vertical edges. -/
theorem flux_succ_right {m n : ℕ} {α κ : ℕ → ℕ → ℤ} (h0 : ∀ j < n, α 0 (j + 1) = α 0 j)
    (hh : ∀ i ≤ m, ∀ j ≤ n, (α (i + 1) j - α i j) * (κ (j + 1) i - κ j i) = 0)
    (hv : ∀ i < m, ∀ j < n,
      (α (i + 1) (j + 1) - α (i + 1) j) * (κ (j + 1) (i + 1) - κ (j + 1) i) = 0)
    {i j : ℕ} (hi : i ≤ m + 1) (hj : j < n) :
    flux α κ i (j + 1) = flux α κ i j + κ (j + 1) (i - 1) * (α i (j + 1) - α i j) := by
  induction i with
  | zero => simp [flux, h0 j hj]
  | succ i ih =>
    have ih := ih (by omega)
    have e₁ := hh i (by omega) j hj.le
    have e₂ : κ (j + 1) (i - 1) * (α i (j + 1) - α i j) = κ (j + 1) i * (α i (j + 1) - α i j) := by
      rcases i with _ | i
      · simp
      · have := hv i (by omega) j hj
        simp only [Nat.add_sub_cancel]
        linarith
    rw [flux_succ_left, flux_succ_left, ih, e₂, Nat.add_sub_cancel]
    linarith

/-- If `α` vanishes on the right side, then `κ` does not. -/
private theorem exists_ne_zero_of_dual (m n : ℕ) (α κ : ℕ → ℕ → ℤ)
    (h0 : ∀ j ≤ n, α 0 j = 1) (h1 : ∀ j ≤ n, α (m + 1) j = 0) (k0 : ∀ b ≤ m, κ 0 b = 1)
    (hh : ∀ i ≤ m, ∀ j ≤ n, (α (i + 1) j - α i j) * (κ (j + 1) i - κ j i) = 0)
    (hv : ∀ i < m, ∀ j < n,
      (α (i + 1) (j + 1) - α (i + 1) j) * (κ (j + 1) (i + 1) - κ (j + 1) i) = 0) :
    ∃ b ≤ m, κ (n + 1) b ≠ 0 := by
  have key : ∀ a ≤ n, flux α κ (m + 1) a = -1 := by
    intro a
    induction a with
    | zero =>
      intro _
      rw [flux, Finset.sum_congr rfl fun b hb ↦ by
        rw [k0 b (Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)), one_mul],
        Finset.sum_range_sub (fun b ↦ α b 0), h1 0 n.zero_le, h0 0 n.zero_le]
      rfl
    | succ a ih =>
      intro ha
      rw [flux_succ_right (fun j hj ↦ by rw [h0 _ hj, h0 _ hj.le]) hh hv le_rfl ha,
        ih (a.le_succ.trans ha), h1 _ ha, h1 _ (a.le_succ.trans ha), sub_self, mul_zero, add_zero]
  obtain ⟨b, hb, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show flux α κ (m + 1) n ≠ 0 by rw [key n le_rfl]; decide)
  have hb := Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)
  refine ⟨b, hb, fun h ↦ hne ?_⟩
  have := hh b hb n le_rfl
  rw [h] at this
  linarith

/-- Points joined by an open edge of a rectangle have the same connections in it. -/
theorem connectedIn_congr {ω : Set (Sym2 (Fin 2 → ℤ))} {S : Finset (Fin 2 → ℤ)}
    {x y z : Fin 2 → ℤ} {k : Bool × ℤ × ℤ} (hk : planarEdge k = s(x, y)) (hω : planarEdge k ∈ ω)
    (hx : x ∈ S) (hy : y ∈ S) :
    ConnectedIn (integerLattice (Fin 2)) ω S z x ↔
      ConnectedIn (integerLattice (Fin 2)) ω S z y := by
  have h : (openGraph (integerLattice (Fin 2)) ω).Adj x y :=
    openGraph_adj.2 ⟨by have := planarEdge_mem k; rwa [hk] at this, hk ▸ hω⟩
  exact ⟨fun H ↦ H.trans (.of_adj h hx hy), fun H ↦ H.trans (.of_adj h.symm hy hx)⟩

/-- If the rectangle `[0, m + 1] × [0, n]` has no open crossing, its dual has one. -/
theorem dualConfig_mem_crossing {m n : ℕ} {ω : Set (Sym2 (Fin 2 → ℤ))}
    (h : ω ∉ crossing (m + 1) n) : dualConfig ω ∈ crossing (n + 1) m := by
  classical
  let L (m n : ℕ) (ω : Set (Sym2 (Fin 2 → ℤ))) (i j : ℕ) : Prop :=
    ∃ l : ℤ, ConnectedIn (integerLattice (Fin 2)) ω (rectangle m n) ![0, l] ![(i : ℤ), (j : ℤ)]
  have hmem {m n i j : ℕ} (hi : i ≤ m) (hj : j ≤ n) : ![(i : ℤ), (j : ℤ)] ∈ rectangle m n :=
    mem_rectangle.2 (by omega)
  have h0 {m n : ℕ} (ω : Set (Sym2 (Fin 2 → ℤ))) (j : ℕ) (hj : j ≤ n) : L m n ω 0 j :=
    ⟨j, .refl (hmem (Nat.zero_le _) hj)⟩
  -- Horizontal and vertical edges do not separate the cluster if they are open.
  have hH {m n : ℕ} (ω : Set (Sym2 (Fin 2 → ℤ))) {i j : ℕ} (hi : i < m) (hj : j ≤ n)
      (ho : planarEdge (false, i, j) ∈ ω) : L m n ω i j ↔ L m n ω (i + 1) j :=
    exists_congr fun l ↦ connectedIn_congr (k := (false, i, j)) (by simp [planarEdge]) ho
      (hmem hi.le hj) (hmem (by omega) hj)
  have hV {m n : ℕ} (ω : Set (Sym2 (Fin 2 → ℤ))) {i j : ℕ} (hi : i ≤ m) (hj : j < n)
      (ho : planarEdge (true, i, j) ∈ ω) : L m n ω i j ↔ L m n ω i (j + 1) :=
    exists_congr fun l ↦ connectedIn_congr (k := (true, i, j)) (by simp [planarEdge]) ho
      (hmem hi hj.le) (hmem hi (by omega))
  obtain ⟨b, -, hb⟩ := exists_ne_zero_of_dual m n (fun i j ↦ if L (m + 1) n ω i j then 1 else 0)
    (fun i j ↦ if L (n + 1) m (dualConfig ω) i j then 1 else 0)
    (fun j hj ↦ by simp [h0 ω j hj])
    (fun j _ ↦ ite_eq_right fun ⟨l, hl⟩ ↦ h ⟨l, j, hl⟩)
    (fun j hj ↦ by simp [h0 (dualConfig ω) j hj])
    (fun i hi j hj ↦ by
      by_cases ho : planarEdge (false, i, j) ∈ ω
      · simp [hH ω (Nat.lt_succ_of_le hi) hj ho]
      · simp [hH (dualConfig ω) (Nat.lt_succ_of_le hj) hi (planarEdge_mem_dualConfig.2 ho)])
    (fun i hi j hj ↦ by
      by_cases ho : planarEdge (true, (i + 1 : ℕ), j) ∈ ω
      · simp [hV (m := m + 1) ω (i := i + 1) (by omega) hj ho]
      · have := hV (m := n + 1) (dualConfig ω) (i := j + 1) (j := i) (by omega) hi
          (planarEdge_mem_dualConfig.2 (by simpa [dualIndex] using ho))
        simp [this])
  obtain ⟨l, hl⟩ : L (n + 1) m (dualConfig ω) (n + 1) b := by
    by_contra hn
    exact hb (ite_eq_right hn)
  exact ⟨l, b, hl⟩

/-- A dual path from the left side to `y` has a signed count `g i j` of its crossings with the
row `j` to the left of the point `(i, j)`. This count is constant along open edges, except for
the contribution of the endpoint `y`. -/
private theorem exists_crossing_count {m n : ℕ} {ω : Set (Sym2 (Fin 2 → ℤ))} {l : ℤ}
    {y : Fin 2 → ℤ}
    (h : ConnectedIn (integerLattice (Fin 2)) (dualConfig ω) (rectangle (n + 1) m) ![0, l] y) :
    ∃ g : ℤ → ℤ → ℤ, (∀ j, g 0 j = 0) ∧
      (∀ i j, planarEdge (false, i, j) ∈ ω → g (i + 1) j = g i j) ∧
      (∀ i j, 0 ≤ j → planarEdge (true, i, j) ∈ ω →
        g i (j + 1) = g i j - if y 0 = j + 1 ∧ y 1 < i then 1 else 0) ∧
      ∀ j, 0 ≤ j → g (m + 1) j = if j < y 0 then 1 else 0 := by
  obtain ⟨-, h'⟩ := connectedIn_iff.1 h
  clear h
  induction h' with
  | refl =>
    refine ⟨fun _ _ ↦ 0, fun _ ↦ rfl, fun _ _ _ ↦ rfl, fun i j hj _ ↦ ?_, fun j hj ↦ ?_⟩ <;>
    simp <;> omega
  | @tail y z _ hyz ih =>
    obtain ⟨g, g0, gH, gV, gn⟩ := ih
    obtain ⟨hadj, hz⟩ := hyz
    obtain ⟨hadj, ho⟩ := openGraph_adj.1 hadj
    obtain ⟨a, b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ :=
      integerLattice_adj_cases hadj
    -- A step to the right crosses the horizontal edge from `(b, a)` to `(b + 1, a)`.
    · have hb := mem_rectangle.1 hz
      have hc : planarEdge (false, b, a) ∉ ω :=
        (planarEdge_mem_dualConfig (k := (false, a, b))).1 ho
      refine ⟨fun i j ↦ g i j + if j = a ∧ b < i then 1 else 0, fun j ↦ ?_, fun i j hij ↦ ?_,
        fun i j hj hij ↦ ?_, fun j hj ↦ ?_⟩ <;>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at gV gn ⊢
      · rw [g0]; split_ifs <;> omega
      · have hne : ¬ (i = b ∧ j = a) := by rintro ⟨rfl, rfl⟩; exact hc hij
        rw [gH i j hij]; split_ifs <;> omega
      · rw [gV i j hj hij]; split_ifs <;> omega
      · rw [gn j hj]; split_ifs <;> omega
    -- A step to the left crosses it in the other direction.
    · have hb := mem_rectangle.1 hz
      have hc : planarEdge (false, b, a) ∉ ω :=
        (planarEdge_mem_dualConfig (k := (false, a, b))).1 (by rwa [planarEdge, Sym2.eq_swap])
      refine ⟨fun i j ↦ g i j - if j = a ∧ b < i then 1 else 0, fun j ↦ ?_, fun i j hij ↦ ?_,
        fun i j hj hij ↦ ?_, fun j hj ↦ ?_⟩ <;>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at gV gn ⊢
      · rw [g0]; split_ifs <;> omega
      · have hne : ¬ (i = b ∧ j = a) := by rintro ⟨rfl, rfl⟩; exact hc hij
        rw [gH i j hij]; split_ifs <;> omega
      · rw [gV i j hj hij]; split_ifs <;> omega
      · rw [gn j hj]; split_ifs <;> omega
    -- A vertical step crosses the vertical edge from `(b + 1, a - 1)` to `(b + 1, a)`.
    · have hc : planarEdge (true, b + 1, a - 1) ∉ ω := by
        simpa [dualIndex] using (planarEdge_mem_dualConfig (k := (true, a, b))).1 ho
      refine ⟨g, g0, gH, fun i j hj hij ↦ ?_, gn⟩
      have hne : ¬ (i = b + 1 ∧ j = a - 1) := by rintro ⟨rfl, rfl⟩; exact hc hij
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at gV ⊢
      rw [gV i j hj hij]; split_ifs <;> omega
    · have hc : planarEdge (true, b + 1, a - 1) ∉ ω := by
        simpa [dualIndex] using (planarEdge_mem_dualConfig (k := (true, a, b))).1
          (by rwa [planarEdge, Sym2.eq_swap])
      refine ⟨g, g0, gH, fun i j hj hij ↦ ?_, gn⟩
      have hne : ¬ (i = b + 1 ∧ j = a - 1) := by rintro ⟨rfl, rfl⟩; exact hc hij
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at gV ⊢
      rw [gV i j hj hij]; split_ifs <;> omega

/-- An open crossing of `[0, m + 1] × [0, n]` and a crossing of its dual exclude each other. -/
theorem dualConfig_notMem_crossing {m n : ℕ} {ω : Set (Sym2 (Fin 2 → ℤ))}
    (h : ω ∈ crossing (m + 1) n) : dualConfig ω ∉ crossing (n + 1) m := by
  rintro ⟨l, r, hd⟩
  obtain ⟨i, j, hp⟩ := h
  obtain ⟨g, g0, gH, gV, gn⟩ := exists_crossing_count hd
  have hj := mem_rectangle.1 hp.right_mem
  -- The count vanishes along the open path.
  have key : ∀ x, ConnectedIn (integerLattice (Fin 2)) ω (rectangle (m + 1) n) ![0, i] x →
      g (x 0) (x 1) = 0 := by
    intro x hx
    obtain ⟨hi, hx⟩ := connectedIn_iff.1 hx
    induction hx with
    | refl => exact g0 _
    | @tail y z hy hyz ih =>
      obtain ⟨hadj, hz⟩ := hyz
      have hy : ConnectedIn (integerLattice (Fin 2)) ω (rectangle (m + 1) n) ![0, i] y :=
        connectedIn_iff.2 ⟨hi, hy⟩
      have ih := ih hy
      have hy := hy.right_mem
      obtain ⟨hadj, ho⟩ := openGraph_adj.1 hadj
      obtain ⟨a, b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ :=
        integerLattice_adj_cases hadj <;>
      have hy := mem_rectangle.1 hy <;> have hz := mem_rectangle.1 hz <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ih gV ⊢
      · rw [gH a b ho, ih]
      · rw [← gH a b (by rwa [planarEdge, Sym2.eq_swap]), ih]
      · rw [gV a b hy.2.2.1 ho, ih]
        push_cast at hz ⊢
        split_ifs <;> omega
      · have := gV a b hz.2.2.1 (by rwa [planarEdge, Sym2.eq_swap])
        push_cast at hy this
        split_ifs at this <;> omega
  have h₀ := key _ hp
  have h₁ := gn j hj.2.2.1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h₀ h₁
  push_cast at h₀ h₁
  rw [h₀] at h₁
  split_ifs at h₁ <;> omega

/-- **Planar duality.** The rectangle `[0, m + 1] × [0, n]` is crossed by a dual path from its
bottom to its top exactly if it is not crossed by an open path from its left side to its right
side. -/
theorem dualConfig_mem_crossing_iff {m n : ℕ} {ω : Set (Sym2 (Fin 2 → ℤ))} :
    dualConfig ω ∈ crossing (n + 1) m ↔ ω ∉ crossing (m + 1) n :=
  ⟨fun h h' ↦ dualConfig_notMem_crossing h' h, dualConfig_mem_crossing⟩

/-! ## Self-duality at `p = 1 / 2` -/

theorem range_planarEdge : Set.range planarEdge = (integerLattice (Fin 2)).edgeSet := by
  refine Set.Subset.antisymm (Set.range_subset_iff.2 planarEdge_mem) fun e he ↦ ?_
  induction e with | _ x y
  obtain ⟨a, b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := integerLattice_adj_cases he
  · exact ⟨(false, a, b), rfl⟩
  · exact ⟨(false, a, b), Sym2.eq_swap⟩
  · exact ⟨(true, a, b), rfl⟩
  · exact ⟨(true, a, b), Sym2.eq_swap⟩

/-- The dual of Bernoulli percolation with parameter `p` on `ℤ²` is Bernoulli percolation with
parameter `1 - p`. -/
theorem setBernoulli_dualConfig {A : Set (Set (Sym2 (Fin 2 → ℤ)))} (hA : MeasurableSet A)
    (p : I) : setBer((integerLattice (Fin 2)).edgeSet, p) {ω | dualConfig ω ∈ A} =
      setBer((integerLattice (Fin 2)).edgeSet, σ p) A := by
  have hm : Measurable fun η : Set (Bool × ℤ × ℤ) ↦ planarEdge '' η := by
    refine measurable_set_iff.2 fun e ↦ ?_
    by_cases he : e ∈ Set.range planarEdge
    · obtain ⟨k, rfl⟩ := he
      simpa only [planarEdge_injective.mem_set_image] using measurable_set_mem k
    · have : (fun η : Set (Bool × ℤ × ℤ) ↦ e ∈ planarEdge '' η) = fun _ ↦ False :=
        funext fun η ↦ eq_false fun ⟨k, _, hk⟩ ↦ he ⟨k, hk⟩
      exact this ▸ measurable_const
  have hB : MeasurableSet {η : Set (Bool × ℤ × ℤ) | planarEdge '' η ∈ A} := hm hA
  have hBc : MeasurableSet {η : Set (Bool × ℤ × ℤ) | planarEdge '' ηᶜ ∈ A} := by
    refine hm.comp (measurable_set_iff.2 fun k ↦ ?_) hA
    exact (measurable_set_mem k).not
  have h₁ := setBernoulli_preimage_of_injective (v := Set.univ)
    (planarEdge_injective.comp dualIndex_involutive.injective)
    (fun k ↦ iff_true_intro (planarEdge_mem _) |>.trans (by simp)) hBc p
  have h₂ := setBernoulli_univ_compl hB p
  have h₃ := setBernoulli_preimage_of_injective (v := Set.univ) planarEdge_injective
    (fun k ↦ iff_true_intro (planarEdge_mem _) |>.trans (by simp)) hB (σ p)
  refine (h₁.trans (h₂.trans h₃.symm)).trans (measure_congr ?_)
  filter_upwards [setBernoulli_ae_subset] with ω hω
  refine propext (iff_of_eq (congrArg (· ∈ A) ?_))
  rw [Set.image_preimage_eq_inter_range, range_planarEdge, Set.inter_eq_left.2 hω]

/-- The edges which are crossed by the dual edges in `F`. -/
noncomputable def crossedEdges (F : Finset (Sym2 (Fin 2 → ℤ))) : Finset (Sym2 (Fin 2 → ℤ)) :=
  (F.preimage planarEdge planarEdge_injective.injOn).image fun k ↦ planarEdge (dualIndex k)

/-- An event for the dual edges in `F` is an event for the edges which they cross. -/
theorem dependsOn_dualConfig {A : Set (Set (Sym2 (Fin 2 → ℤ)))} {F : Finset (Sym2 (Fin 2 → ℤ))}
    (hA : DependsOn (coordEvent A) F) :
    DependsOn (coordEvent {ω | dualConfig ω ∈ A}) (crossedEdges F) :=
  dependsOn_coordEvent_iff.2 fun ω ω' H ↦ dependsOn_coordEvent_iff.1 hA fun e he ↦ by
    by_cases hk : e ∈ Set.range planarEdge
    · obtain ⟨k, rfl⟩ := hk
      rw [planarEdge_mem_dualConfig, planarEdge_mem_dualConfig]
      exact not_congr (H _ (Finset.mem_image_of_mem _ (Finset.mem_preimage.2 he)))
    · exact iff_of_false (fun ⟨k, _, h⟩ ↦ hk ⟨k, h⟩) fun ⟨k, _, h⟩ ↦ hk ⟨k, h⟩

theorem dependsOn_crossing (m n : ℕ) : DependsOn (coordEvent (crossing m n))
    (edgesMeeting (integerLattice (Fin 2)) (rectangle m n)) :=
  dependsOn_coordEvent_iff.2 fun _ _ H ↦ exists₂_congr fun _ _ ↦
    dependsOn_coordEvent_iff.1 (dependsOn_connectedIn _ _ _) fun e he ↦ H e he.1

theorem isUpperSet_crossing (m n : ℕ) : IsUpperSet (crossing m n) :=
  fun _ _ h ⟨i, j, hij⟩ ↦ ⟨i, j, hij.mono h subset_rfl⟩

theorem measurableSet_crossing (m n : ℕ) : MeasurableSet (crossing m n) :=
  measurableSet_of_dependsOn (dependsOn_crossing m n)

/-- The crossing probabilities of a rectangle and of its dual add up to `1`. -/
theorem measureReal_crossing_add_dual (m n : ℕ) (p : I) :
    setBer((integerLattice (Fin 2)).edgeSet, p).real (crossing (m + 1) n) +
      setBer((integerLattice (Fin 2)).edgeSet, σ p).real (crossing (n + 1) m) = 1 := by
  have h := congrArg ENNReal.toReal
    (setBernoulli_dualConfig (measurableSet_crossing (n + 1) m) p)
  have hc : {ω | dualConfig ω ∈ crossing (n + 1) m} = (crossing (m + 1) n)ᶜ := by
    ext ω; exact dualConfig_mem_crossing_iff
  rw [hc, ← measureReal_def, ← measureReal_def,
    probReal_compl_eq_one_sub (measurableSet_crossing _ _)] at h
  linarith

/-- At `p = 1 / 2`, the rectangle `[0, n + 1] × [0, n]` is crossed by an open path from left to
right with probability `1 / 2`. -/
theorem measureReal_crossing_half (n : ℕ) {p : I} (hp : (p : ℝ) = 1 / 2) :
    setBer((integerLattice (Fin 2)).edgeSet, p).real (crossing (n + 1) n) = 1 / 2 := by
  have hσ : σ p = p := Subtype.ext (by rw [coe_symm_eq, hp]; norm_num)
  have h := measureReal_crossing_add_dual n n p
  rw [hσ] at h
  linarith

end TruthMines.Core.Probability.StatMech
