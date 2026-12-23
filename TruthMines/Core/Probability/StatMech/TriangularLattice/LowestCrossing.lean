module

public import TruthMines.Core.Probability.StatMech.TriangularLattice.Symmetry

/-!
# The lowest crossing of a rhombus

Let `S` be the rhombus `[0, n]²` in the triangular lattice. The *lower cluster* of a configuration
`ω` is the union of the closed clusters in `S` which touch the bottom, together with an additional
row of sites below `S`. If `S` has an open crossing from left to right, then the sites which bound
the lower cluster from above contain the lowest open crossing:

* `joined_lowerFront`: they are open, and any two of them are joined by an open path in `S`;
* `exists_mem_lowerFront`: every open crossing starts and ends above such a site.

They are determined by the lower cluster, and the sites above them are independent of it
(`dependsOn_lowerCluster_eq`).

References: G. Grimmett, *Percolation*, 2nd ed., Section 11.7; B. Bollobás and O. Riordan,
*Bull. London Math. Soc.* 38 (2006) 470–484.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech.TriangularLattice

variable {n : ℤ} {ω ω' C : Set (ℤ × ℤ)} {x y : ℤ × ℤ}

/-- The rhombus `[0, n]²` with an additional row at the bottom. -/
abbrev lowerBox (n : ℤ) : Set (ℤ × ℤ) := Set.Icc (0, -1) (n, n)

theorem mem_lowerBox : x ∈ lowerBox n ↔ (0 ≤ x.1 ∧ -1 ≤ x.2) ∧ x.1 ≤ n ∧ x.2 ≤ n := mem_box

/-- The sites of `lowerBox n` which are joined to the additional row by a closed path. The sites of
the additional row count as closed. -/
def lowerCluster (n : ℤ) (ω : Set (ℤ × ℤ)) : Set (ℤ × ℤ) :=
  {y | ∃ x, x.2 = -1 ∧ Joined (lowerBox n ∩ {z | z.2 = -1 ∨ z ∉ ω}) x y}

/-- The sites of `lowerBox n` which are joined to the top without using `C`. -/
def upperSide (n : ℤ) (C : Set (ℤ × ℤ)) : Set (ℤ × ℤ) :=
  {y | ∃ z, z.2 = n ∧ Joined (lowerBox n \ C) y z}

/-- The sites of `upperSide n C` with a neighbour in `C`. -/
def lowerFront (n : ℤ) (C : Set (ℤ × ℤ)) : Set (ℤ × ℤ) :=
  {y ∈ upperSide n C | ∃ z ∈ C, triangular.Adj y z}

/-- The sites on or below `lowerFront n C`. -/
def lowerSide (n : ℤ) (C : Set (ℤ × ℤ)) : Set (ℤ × ℤ) :=
  {y ∈ lowerBox n | y ∈ upperSide n C → y ∈ lowerFront n C}

theorem mem_lowerCluster (hx : x ∈ lowerBox n) (hx' : x.2 = -1) : x ∈ lowerCluster n ω :=
  ⟨x, hx', .refl ⟨hx, .inl hx'⟩⟩

theorem lowerCluster_subset : lowerCluster n ω ⊆ lowerBox n := fun _ ⟨_, _, h⟩ ↦ h.right_mem.1

theorem notMem_of_mem_lowerCluster (hx : x ∈ lowerCluster n ω) (hx' : 0 ≤ x.2) : x ∉ ω :=
  let ⟨_, _, h⟩ := hx
  h.right_mem.2.resolve_left (by omega)

theorem mem_lowerCluster_of_adj (hx : x ∈ lowerCluster n ω) (h : triangular.Adj x y)
    (hy : y ∈ lowerBox n) (hy' : y ∉ ω) : y ∈ lowerCluster n ω := by
  obtain ⟨z, hz, h'⟩ := hx
  exact ⟨z, hz, h'.trans (Joined.of_adj h h'.right_mem ⟨hy, .inr hy'⟩)⟩

theorem upperSide_subset : upperSide n C ⊆ lowerBox n \ C := fun _ ⟨_, _, h⟩ ↦ h.left_mem

theorem mem_upperSide_of_adj (hx : x ∈ upperSide n C) (h : triangular.Adj y x)
    (hy : y ∈ lowerBox n) (hy' : y ∉ C) : y ∈ upperSide n C := by
  obtain ⟨z, hz, h'⟩ := hx
  exact ⟨z, hz, (Joined.of_adj (S := lowerBox n \ C) h ⟨hy, hy'⟩ h'.left_mem).trans h'⟩

/-- The sites in `C` and their neighbours are on or below the front. -/
theorem mem_lowerSide_of_mem (hC : C ⊆ lowerBox n) (hx : x ∈ C) : x ∈ lowerSide n C :=
  ⟨hC hx, fun h ↦ absurd hx (upperSide_subset h).2⟩

theorem mem_lowerSide_of_adj (hx : x ∈ C) (h : triangular.Adj x y) (hy : y ∈ lowerBox n) :
    y ∈ lowerSide n C :=
  ⟨hy, fun h' ↦ ⟨h', x, hx, h.symm⟩⟩

/-- A neighbour of a site above the front is above or on the front. -/
theorem mem_upperSide_of_notMem_lowerSide (hx : x ∈ lowerBox n) (hx' : x ∉ lowerSide n C)
    (h : triangular.Adj y x) (hy : y ∈ lowerBox n) : y ∈ upperSide n C := by
  have hxT : x ∈ upperSide n C := by
    by_contra hxT
    exact hx' ⟨hx, fun h ↦ absurd h hxT⟩
  refine mem_upperSide_of_adj hxT h hy fun hyC ↦ hx' (mem_lowerSide_of_adj hyC h hx)

/-- The lower cluster is explored through sites on or below its front. -/
theorem dependsOn_lowerCluster_eq (n : ℤ) (C : Set (ℤ × ℤ)) :
    DependsOn (coordEvent {ω | lowerCluster n ω = C}) (lowerSide n C) := by
  refine dependsOn_coordEvent_of_imp fun ω ω' H h ↦ ?_
  obtain rfl : lowerCluster n ω = C := h
  refine subset_antisymm ?_ ?_
  · rintro y ⟨x, hx, h⟩
    obtain ⟨hxS, h'⟩ := connectedIn_iff.1 h
    clear h
    induction h' with
    | refl => exact mem_lowerCluster hxS.1 hx
    | @tail b c _ hbc ih =>
      obtain ⟨hbc, hcS, hc⟩ := hbc
      have hbc := (openGraph_adj.1 hbc).1
      rcases hc with hc | hc
      · exact mem_lowerCluster hcS hc
      · exact mem_lowerCluster_of_adj ih hbc hcS
          (mt (H _ (mem_lowerSide_of_adj ih hbc hcS)).1 hc)
  · rintro y ⟨x, hx, h⟩
    refine ⟨x, hx, ?_⟩
    have h' : Joined (lowerBox n ∩ {z | z.2 = -1 ∨ z ∉ ω} ∩ lowerCluster n ω) x y := by
      refine (h.symm.of_forall fun z hz ↦ And.intro hz.left_mem ?_).symm
      exact ⟨x, hx, hz.symm⟩
    refine h'.mono subset_rfl fun z ⟨⟨hz, hz'⟩, hzC⟩ ↦ ⟨hz, hz'.imp_right fun hz' ↦ ?_⟩
    exact mt (H _ (mem_lowerSide_of_mem lowerCluster_subset hzC)).2 hz'

/-! ## The front is connected -/

/-- If the lower cluster `C` does not reach the top, then its front consists of open sites. -/
theorem mem_of_mem_lowerFront (hy : y ∈ lowerFront n (lowerCluster n ω)) :
    y ∈ Set.Icc (0, 0) (n, n) ∩ ω := by
  obtain ⟨hy, z, hz, hyz⟩ := hy
  obtain ⟨hyS, hyC⟩ := upperSide_subset hy
  have h := mem_lowerBox.1 hyS
  refine ⟨mem_box.2 ?_, ?_⟩
  · have : y.2 ≠ -1 := fun h' ↦ hyC (mem_lowerCluster hyS h')
    omega
  · by_contra hyω
    exact hyC (mem_lowerCluster_of_adj hz hyz.symm hyS hyω)

/-- If the lower cluster `C` does not reach the top, then its front is connected. -/
theorem joined_lowerFront (hn : 0 < n) (hC : ∀ x ∈ lowerCluster n ω, x.2 ≠ n)
    (hx : x ∈ lowerFront n (lowerCluster n ω)) (hy : y ∈ lowerFront n (lowerCluster n ω)) :
    Joined (Set.Icc (0, 0) (n, n) ∩ ω) x y := by
  classical
  set C := lowerCluster n ω with hCdef
  have hD : IsDisc _ (lowerBox n) :=
    isDisc_box (a₀ := 0) (b₀ := -1) (a₁ := n) (b₁ := n) hn (by omega)
  let c : ℤ × ℤ → ZMod 2 := fun z ↦ if z ∈ upperSide n C then 1 else 0
  have hc₁ {z : ℤ × ℤ} : c z = 1 ↔ z ∈ upperSide n C := by
    by_cases h : z ∈ upperSide n C <;> simp [c, h]
  have hc₀ {z : ℤ × ℤ} : c z = 0 ↔ z ∉ upperSide n C := by
    by_cases h : z ∈ upperSide n C <;> simp [c, h]
  -- The sites above the lower cluster are joined by the top row.
  have htop {z z' : ℤ × ℤ} (hz : z ∈ lowerBox n) (hz' : z' ∈ lowerBox n) (h : z.2 = n)
      (h' : z'.2 = n) (hle : z.1 ≤ z'.1) : Joined {w ∈ lowerBox n | c w = 1} z z' := by
    obtain ⟨a, b⟩ := z
    obtain ⟨a', b'⟩ := z'
    simp only at h h' hle
    subst h h'
    refine Joined.row (fun t ht ht' ↦ ?_) hle
    have hz := mem_lowerBox.1 hz
    have hz' := mem_lowerBox.1 hz'
    have htS : (t, b') ∈ lowerBox b' := mem_lowerBox.2 (by simp only at hz hz' ⊢; omega)
    exact ⟨htS, hc₁.2 ⟨_, rfl, .refl ⟨htS, fun h ↦ hC _ h rfl⟩⟩⟩
  have hup {z : ℤ × ℤ} (hz : z ∈ upperSide n C) : ∃ z' ∈ lowerBox n, z'.2 = n ∧
      Joined {w ∈ lowerBox n | c w = 1} z z' := by
    obtain ⟨z', hz', h⟩ := hz
    exact ⟨z', h.right_mem.1, hz', h.of_forall fun w hw ↦ ⟨hw.left_mem.1, hc₁.2 ⟨z', hz', hw⟩⟩⟩
  have h₁ {z z' : ℤ × ℤ} (hz : z ∈ upperSide n C) (hz' : z' ∈ upperSide n C) :
      Joined {w ∈ lowerBox n | c w = 1} z z' := by
    obtain ⟨w, hw, hwn, h⟩ := hup hz
    obtain ⟨w', hw', hwn', h'⟩ := hup hz'
    rcases le_total w.1 w'.1 with hle | hle
    · exact (h.trans (htop hw hw' hwn hwn' hle)).trans h'.symm
    · exact (h.trans (htop hw' hw hwn' hwn hle).symm).trans h'.symm
  -- The other sites are joined by the bottom row.
  have hbot {z z' : ℤ × ℤ} (hz : z ∈ lowerBox n) (hz' : z' ∈ lowerBox n) (h : z.2 = -1)
      (h' : z'.2 = -1) (hle : z.1 ≤ z'.1) : Joined {w ∈ lowerBox n | c w = 0} z z' := by
    obtain ⟨a, b⟩ := z
    obtain ⟨a', b'⟩ := z'
    simp only at h h' hle
    subst h h'
    refine Joined.row (fun t ht ht' ↦ ?_) hle
    have hz := mem_lowerBox.1 hz
    have hz' := mem_lowerBox.1 hz'
    have htS : (t, -1) ∈ lowerBox n := mem_lowerBox.2 (by simp only at hz hz' ⊢; omega)
    exact ⟨htS, hc₀.2 fun h ↦ (upperSide_subset h).2 (mem_lowerCluster htS rfl)⟩
  have hdown {z : ℤ × ℤ} (hzS : z ∈ lowerBox n) (hz : z ∉ upperSide n C) : ∃ z' ∈ lowerBox n,
      z'.2 = -1 ∧ Joined {w ∈ lowerBox n | c w = 0} z z' := by
    -- A site in `C` is joined to the bottom row in `C`.
    have hCd {z : ℤ × ℤ} (hz : z ∈ C) : ∃ z' ∈ lowerBox n,
        z'.2 = -1 ∧ Joined {w ∈ lowerBox n | c w = 0} z z' := by
      obtain ⟨z', hz', h⟩ := hz
      refine ⟨z', h.left_mem.1, hz', h.symm.of_forall fun w hw ↦ ⟨hw.left_mem.1, hc₀.2 fun h ↦ ?_⟩⟩
      exact (upperSide_subset h).2 ⟨z', hz', hw.symm⟩
    obtain ⟨a, b⟩ := z
    have hz' := mem_lowerBox.1 hzS
    simp only at hz'
    obtain ⟨m, hm⟩ := Int.le.dest hz'.1.2
    induction m generalizing b with
    | zero => exact ⟨_, hzS, by simp only; omega, .refl ⟨hzS, hc₀.2 hz⟩⟩
    | succ m ih =>
      by_cases hzC : (a, b) ∈ C
      · exact hCd hzC
      · have hadj : triangular.Adj (a, b) (a, b - 1) := triangular_adj.2 (by simp)
        have hbS : (a, b - 1) ∈ lowerBox n := mem_lowerBox.2 (by simp only; omega)
        have hb : (a, b - 1) ∉ upperSide n C := fun h ↦ hz (mem_upperSide_of_adj h hadj hzS hzC)
        obtain ⟨z', hz', hz'', h⟩ := ih (b - 1) hbS hb
          (by have := mem_lowerBox.1 hbS; simpa using this) (by omega)
        exact ⟨z', hz', hz'', (Joined.of_adj hadj (And.intro hzS (hc₀.2 hz)) h.left_mem).trans h⟩
  have h₀ {z z' : ℤ × ℤ} (hz : z ∈ lowerBox n) (hz' : z' ∈ lowerBox n) (h : z ∉ upperSide n C)
      (h' : z' ∉ upperSide n C) : Joined {w ∈ lowerBox n | c w = 0} z z' := by
    obtain ⟨w, hw, hwn, h⟩ := hdown hz h
    obtain ⟨w', hw', hwn', h'⟩ := hdown hz' h'
    rcases le_total w.1 w'.1 with hle | hle
    · exact (h.trans (hbot hw hw' hwn hwn' hle)).trans h'.symm
    · exact (h.trans (hbot hw' hw hwn' hwn hle).symm).trans h'.symm
  have hfront {z : ℤ × ℤ} (hz : z ∈ lowerFront n C) : z ∈ boundarySites (lowerBox n) c 1 := by
    obtain ⟨hz, w, hw, hzw⟩ := hz
    refine ⟨(upperSide_subset hz).1, hc₁.2 hz, w, lowerCluster_subset hw, hzw, ?_⟩
    rw [hc₁.2 hz, hc₀.2 fun h ↦ (upperSide_subset h).2 hw]
    decide
  refine (hD.joined_boundarySites_of_connected (fun ε z hz z' hz' h h' ↦ ?_) (hfront hx)
    (hfront hy)).mono subset_rfl fun z ⟨hz, hz', w, hw, hzw, hne⟩ ↦ ?_
  · by_cases hε : ε = 0
    · subst hε
      exact h₀ hz hz' (hc₀.1 h) (hc₀.1 h')
    · obtain rfl := zmod_two_ne_zero.1 hε
      exact h₁ (hc₁.1 h) (hc₁.1 h')
  · refine mem_of_mem_lowerFront ⟨hc₁.1 hz', w, ?_, hzw⟩
    by_contra hwC
    refine hne ?_
    rw [hz', hc₁.2 (mem_upperSide_of_adj (hc₁.1 hz') hzw.symm hw hwC)]

/-! ## The ends of the front -/

private theorem exists_lowest {q : ℤ → Prop} {t : ℤ} (h₀ : q (-1)) (ht : 0 ≤ t) (h : ¬ q t) :
    ∃ s, 0 ≤ s ∧ s ≤ t ∧ q (s - 1) ∧ ∀ r, s ≤ r → r ≤ t → ¬ q r := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le ht
  induction m with
  | zero => exact ⟨0, le_rfl, by simp, by simpa using h₀, fun r hr hr' ↦ by
      obtain rfl : r = 0 := by simp at hr'; omega
      simpa using h⟩
  | succ m ih =>
    by_cases hm : q (m : ℤ)
    · exact ⟨m + 1, by omega, by push_cast; omega, by simpa using hm, fun r hr hr' ↦ by
        obtain rfl : r = ((m + 1 : ℕ) : ℤ) := by push_cast at hr' ⊢; omega
        exact h⟩
    · obtain ⟨s, hs, hs', hq, h'⟩ := ih (by omega) hm
      refine ⟨s, hs, by push_cast; omega, hq, fun r hr hr' ↦ ?_⟩
      by_cases hrm : r ≤ m
      · exact h' r hr hrm
      · obtain rfl : r = ((m + 1 : ℕ) : ℤ) := by push_cast at hr' ⊢; omega
        exact h

/-- If the rhombus has an open crossing from `x` to `y`, then the lower cluster does not reach the
top, and its front has sites on the left and on the right side which are not above `x` and `y`. -/
theorem exists_mem_lowerFront (hx : x.1 = 0) (hy : y.1 = n)
    (h : Joined (Set.Icc (0, 0) (n, n) ∩ ω) x y) :
    (∀ z ∈ lowerCluster n ω, z.2 ≠ n) ∧
      (∃ s ≤ x.2, (0, s) ∈ lowerFront n (lowerCluster n ω)) ∧
      ∃ s ≤ y.2, (n, s) ∈ lowerFront n (lowerCluster n ω) := by
  set C := lowerCluster n ω with hC
  have hxS := mem_box.1 h.left_mem.1
  have hyS := mem_box.1 h.right_mem.1
  -- The crossing, extended to the left and to the right by one site.
  let P : Set (ℤ × ℤ) := Set.Icc (0, 0) (n, n) ∩ ω ∪ {(-1, x.2), (n + 1, y.2)}
  have hP : P ∈ crossingH (-1, -1) (n + 1, n) := by
    refine ⟨(-1, x.2), (n + 1, y.2), rfl, rfl, ?_⟩
    have h' : Joined (Set.Icc (-1, -1) (n + 1, n) ∩ P) x y := h.mono subset_rfl fun z hz ↦
      ⟨mem_box.2 (by have := mem_box.1 hz.1; omega), .inl hz⟩
    have hx₁ : ((-1 : ℤ), x.2) ∈ Set.Icc (-1, -1) (n + 1, n) ∩ P :=
      ⟨mem_box.2 (by simp only at hxS ⊢; omega), by simp [P]⟩
    have hy₁ : (n + 1, y.2) ∈ Set.Icc (-1, -1) (n + 1, n) ∩ P :=
      ⟨mem_box.2 (by simp only at hyS ⊢; omega), by simp [P]⟩
    have hx₂ : triangular.Adj (-1, x.2) x := triangular_adj.2 (.inl ⟨hx, rfl⟩)
    have hy₂ : triangular.Adj y (n + 1, y.2) := triangular_adj.2 (.inl ⟨by simp only [hy], rfl⟩)
    exact ((Joined.of_adj hx₂ hx₁ h'.left_mem).trans h').trans
      (Joined.of_adj hy₂ h'.right_mem hy₁)
  have hCP {z : ℤ × ℤ} (hz : z ∈ C) (hzP : z ∈ P) : False := by
    have hzS := mem_lowerBox.1 (lowerCluster_subset hz)
    rcases hzP with ⟨hzP, hzω⟩ | hzP | hzP
    · exact notMem_of_mem_lowerCluster hz (mem_box.1 hzP).1.2 hzω
    · have := congrArg Prod.fst hzP
      simp only at this; omega
    · have := congrArg Prod.fst hzP
      simp only at this; omega
  have hCj {z : ℤ × ℤ} (hz : z ∈ C) {Q : Set (ℤ × ℤ)} (hQ : C ⊆ Q) :
      ∃ z', z'.2 = -1 ∧ Joined (Set.Icc (-1, -1) (n + 1, n) ∩ Q) z' z := by
    obtain ⟨z', hz', h⟩ := hz
    refine ⟨z', hz', (h.symm.of_forall fun w hw ↦ ?_).symm⟩
    refine ⟨mem_box.2 ?_, hQ ⟨z', hz', hw.symm⟩⟩
    have := mem_lowerBox.1 hw.left_mem.1
    omega
  -- The lower cluster does not reach a column above the crossing.
  have hcol {e : ℤ} {x : ℤ × ℤ} (hx : x.1 = 0 ∧ e = -1 ∨ x.1 = n ∧ e = n + 1)
      (hxP : ∀ s, (e, s) ∈ P → s = x.2) (hxS : 0 ≤ x.2 ∧ x.2 ≤ n) (hxP' : x ∈ P) :
      ∀ t, x.2 ≤ t → t ≤ n → (x.1, t) ∉ C := by
    intro t ht htn htC
    let Q : Set (ℤ × ℤ) := C ∪ {z | z.1 = e ∧ t ≤ z.2}
    have hxt : x.2 ≠ t := by
      rintro rfl
      exact hCP htC hxP'
    have hQ : Q ∈ crossingV (-1, -1) (n + 1, n) := by
      obtain ⟨z', hz', h⟩ := hCj htC (Q := Q) Set.subset_union_left
      have hcol : Joined (Set.Icc (-1, -1) (n + 1, n) ∩ Q) (e, t) (e, n) :=
        Joined.column (fun s hs hs' ↦ ⟨mem_box.2 (by simp only; omega), .inr ⟨rfl, hs⟩⟩) htn
      have hadj : triangular.Adj (x.1, t) (e, t) := triangular_adj.2 (by
        rcases hx with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> simp <;> omega)
      exact ⟨z', (e, n), hz', rfl,
        (h.trans (Joined.of_adj hadj h.right_mem hcol.left_mem)).trans hcol⟩
    obtain ⟨⟨a, b⟩, hzP, hzQ⟩ := exists_mem_of_crossings hP hQ
    rcases hzQ with hzQ | ⟨rfl, hzQ⟩
    · exact hCP hzQ hzP
    · have := hxP _ hzP
      simp only at hzQ
      omega
  have hend {x : ℤ × ℤ} (hx : x.1 = 0 ∨ x.1 = n) (hxS : 0 ≤ x.2 ∧ x.2 ≤ n) (hn : 0 ≤ n)
      (h : ∀ t, x.2 ≤ t → t ≤ n → (x.1, t) ∉ C) : ∃ s ≤ x.2, (x.1, s) ∈ lowerFront n C := by
    obtain ⟨s, hs, hs', hq, h'⟩ := exists_lowest (q := fun t ↦ (x.1, t) ∈ C)
      (mem_lowerCluster (mem_lowerBox.2 (by simp only; omega)) rfl) hxS.1 (h _ le_rfl hxS.2)
    refine ⟨s, hs', ⟨(x.1, n), rfl, Joined.column (fun r hr hr' ↦ ⟨mem_lowerBox.2 ?_, ?_⟩)
      (by omega)⟩, _, hq, triangular_adj.2 (by simp)⟩
    · simp only; omega
    · by_cases hrx : r ≤ x.2
      · exact h' r hr hrx
      · exact h r (by omega) hr'
  refine ⟨fun z hz hzn ↦ ?_, ?_, ?_⟩
  · obtain ⟨z', hz', h⟩ := hCj hz (Q := C) subset_rfl
    obtain ⟨w, hwP, hwC⟩ := exists_mem_of_crossings hP ⟨z', z, hz', hzn, h⟩
    exact hCP hwC hwP
  · have := hend (.inl hx) (by omega) (by omega)
      (hcol (e := -1) (.inl ⟨hx, rfl⟩) (fun s hs ↦ ?_) (by omega) (.inl h.left_mem))
    · rwa [hx] at this
    rcases hs with hs | hs | hs
    · have := mem_box.1 hs.1
      simp only at this; omega
    · exact congrArg Prod.snd hs
    · have := congrArg Prod.fst hs
      simp only at this; omega
  · have := hend (.inr hy) (by omega) (by omega)
      (hcol (e := n + 1) (.inr ⟨hy, rfl⟩) (fun s hs ↦ ?_) (by omega) (.inl h.right_mem))
    · rwa [hy] at this
    rcases hs with hs | hs | hs
    · have := mem_box.1 hs.1
      simp only at this; omega
    · have := congrArg Prod.fst hs
      simp only at this; omega
    · exact congrArg Prod.snd hs

end TruthMines.Core.Probability.StatMech.TriangularLattice
