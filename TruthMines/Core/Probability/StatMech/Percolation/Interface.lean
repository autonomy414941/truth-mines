module

public import TruthMines.Core.Probability.StatMech.Percolation.PlanarDuality

/-!
# Interfaces of explored clusters in a rectangle of `ℤ²`

Let `C` be the union of the open clusters of the left side of a rectangle, and suppose that `C` does
not meet the right side. The boundary of `C` consists of closed edges. So there are dual open paths
from the bottom to the top of the rectangle which separate `C` from the right side.

The complement of `C` can have components which do not meet the right side. The set `filled C` is
the union of `C` and these components. The main result `filled_interface` states that every dual
vertex which is adjacent to `filled C` and to its complement is joined to the bottom and to the top
of the rectangle by dual open paths. No crossing has to be selected, so the lowest or leftmost
crossing of the classical proof is not needed.

The proof is a summation by parts. Let `α` be the indicator function of `filled C`, and let `κ` be
the one of the dual cluster of the vertex. Then `κ dα` has a potential, `flux α κ`. If the dual
cluster does not meet the bottom or the top, then the potential vanishes everywhere, which is not
possible.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

/-! ## Functions with the increments of an interface -/

/-- A dual vertex `(a, b)` is adjacent to a point of `A` and to a point outside `A`. If the boundary
of `A` in the rectangle is closed, and `A` and its complement are connected to the left and to the
right side, then `(a, b)` is joined to the bottom and to the top by dual open paths. -/
private theorem exists_connectedIn_sides {m n : ℕ} {η : Set (Sym2 (Fin 2 → ℤ))}
    {A : Set (Fin 2 → ℤ)}
    (hl : ∀ j : ℕ, j ≤ n → ![((0 : ℕ) : ℤ), (j : ℤ)] ∈ A)
    (hr : ∀ j : ℕ, j ≤ n → ![((m + 1 : ℕ) : ℤ), (j : ℤ)] ∉ A)
    (hA : ∀ x ∈ rectangle (m + 1) n, x ∈ A → ∃ j : ℕ, j ≤ n ∧
      ConnectedIn (integerLattice (Fin 2)) Set.univ (rectangle (m + 1) n ∩ A) x
        ![((0 : ℕ) : ℤ), (j : ℤ)])
    (hAc : ∀ x ∈ rectangle (m + 1) n, x ∉ A → ∃ j : ℕ, j ≤ n ∧
      ConnectedIn (integerLattice (Fin 2)) Set.univ (rectangle (m + 1) n \ A) x
        ![((m + 1 : ℕ) : ℤ), (j : ℤ)])
    (hη : ∀ x ∈ rectangle (m + 1) n, ∀ y ∈ rectangle (m + 1) n, x ∈ A → y ∉ A →
      ¬ (openGraph (integerLattice (Fin 2)) η).Adj x y)
    {a b i j i' j' : ℕ} (hb : b ≤ m) (ha : a ≤ n + 1) (hi : i = b ∨ i = b + 1)
    (hj : j = a ∨ j + 1 = a) (hjn : j ≤ n) (hij : ![(i : ℤ), (j : ℤ)] ∈ A)
    (hi' : i' = b ∨ i' = b + 1) (hj' : j' = a ∨ j' + 1 = a) (hjn' : j' ≤ n)
    (hij' : ![(i' : ℤ), (j' : ℤ)] ∉ A) :
    (∃ l : ℤ, ConnectedIn (integerLattice (Fin 2)) (dualConfig η) (rectangle (n + 1) m)
      ![(a : ℤ), (b : ℤ)] ![0, l]) ∧
    ∃ l : ℤ, ConnectedIn (integerLattice (Fin 2)) (dualConfig η) (rectangle (n + 1) m)
      ![(a : ℤ), (b : ℤ)] ![((n + 1 : ℕ) : ℤ), l] := by
  classical
  set G := integerLattice (Fin 2)
  let α (i j : ℕ) : ℤ := if ![(i : ℤ), (j : ℤ)] ∈ A then 1 else 0
  let κ (a' b' : ℕ) : ℤ := if ConnectedIn G (dualConfig η) (rectangle (n + 1) m)
    ![(a : ℤ), (b : ℤ)] ![(a' : ℤ), (b' : ℤ)] then 1 else 0
  have hmem {m n i j : ℕ} (hi : i ≤ m) (hj : j ≤ n) : ![(i : ℤ), (j : ℤ)] ∈ rectangle m n :=
    mem_rectangle.2 (by omega)
  have hα {k : Bool × ℤ × ℤ} {i j i' j' : ℕ} (hk : planarEdge k ∈ η)
      (he : planarEdge k = s(![(i : ℤ), (j : ℤ)], ![(i' : ℤ), (j' : ℤ)]))
      (hi : i ≤ m + 1) (hj : j ≤ n) (hi' : i' ≤ m + 1) (hj' : j' ≤ n) : α i' j' = α i j := by
    have h : (openGraph G η).Adj ![(i : ℤ), (j : ℤ)] ![(i' : ℤ), (j' : ℤ)] :=
      openGraph_adj.2 ⟨by have := planarEdge_mem k; rwa [he] at this, he ▸ hk⟩
    by_cases h₁ : ![(i : ℤ), (j : ℤ)] ∈ A <;> by_cases h₂ : ![(i' : ℤ), (j' : ℤ)] ∈ A
    · simp [α, h₁, h₂]
    · exact absurd h (hη _ (hmem hi hj) _ (hmem hi' hj') h₁ h₂)
    · exact absurd h.symm (hη _ (hmem hi' hj') _ (hmem hi hj) h₂ h₁)
    · simp [α, h₁, h₂]
  have hκ {k : Bool × ℤ × ℤ} {a₁ b₁ a₂ b₂ : ℕ} (hk : planarEdge (dualIndex k) ∉ η)
      (he : planarEdge k = s(![(a₁ : ℤ), (b₁ : ℤ)], ![(a₂ : ℤ), (b₂ : ℤ)]))
      (ha₁ : a₁ ≤ n + 1) (hb₁ : b₁ ≤ m) (ha₂ : a₂ ≤ n + 1) (hb₂ : b₂ ≤ m) : κ a₂ b₂ = κ a₁ b₁ := by
    have := connectedIn_congr (z := ![(a : ℤ), (b : ℤ)]) he (planarEdge_mem_dualConfig.2 hk)
      (hmem ha₁ hb₁) (hmem ha₂ hb₂)
    simp only [κ]
    exact if_congr this.symm rfl rfl
  have hh : ∀ i ≤ m, ∀ j ≤ n, (α (i + 1) j - α i j) * (κ (j + 1) i - κ j i) = 0 := by
    intro i hi j hj
    by_cases ho : planarEdge (false, i, j) ∈ η
    · rw [hα (i := i) (i' := i + 1) (j := j) (j' := j) ho (by simp [planarEdge]) (by omega) hj
        (by omega) hj, sub_self, zero_mul]
    · rw [hκ (k := (false, j, i)) (a₁ := j) (b₁ := i) (a₂ := j + 1) (b₂ := i) ho
        (by simp [planarEdge]) (by omega) hi (by omega) hi, sub_self, mul_zero]
  have hv : ∀ i < m, ∀ j < n,
      (α (i + 1) (j + 1) - α (i + 1) j) * (κ (j + 1) (i + 1) - κ (j + 1) i) = 0 := by
    intro i hi j hj
    by_cases ho : planarEdge (true, i + 1, j) ∈ η
    · rw [hα (i := i + 1) (i' := i + 1) (j := j) (j' := j + 1) ho (by simp [planarEdge])
        (by omega) hj.le (by omega) hj, sub_self, zero_mul]
    · rw [hκ (k := (true, j + 1, i)) (a₁ := j + 1) (b₁ := i) (a₂ := j + 1) (b₂ := i + 1)
        (by simpa [dualIndex] using ho) (by simp [planarEdge]) (by omega) hi.le (by omega) hi,
        sub_self, mul_zero]
  have h0 : ∀ j < n, α 0 (j + 1) = α 0 j := fun j hj ↦ by
    simp only [α, ite_eq_left (hl j hj.le), ite_eq_left (hl (j + 1) hj)]
  have hκq : κ a b = 1 := ite_eq_left (.refl (hmem ha hb))
  -- The potential is constant on `A` and on its complement.
  have hFh {i j : ℕ} (h : α (i + 1) j = α i j) : flux α κ (i + 1) j = flux α κ i j := by
    rw [flux_succ_left, h, sub_self, mul_zero, add_zero]
  have hFv {i j : ℕ} (hi : i ≤ m + 1) (hj : j < n) (h : α i (j + 1) = α i j) :
      flux α κ i (j + 1) = flux α κ i j := by
    rw [flux_succ_right h0 hh hv hi hj, h, sub_self, mul_zero, add_zero]
  let F (x : Fin 2 → ℤ) : ℤ := flux α κ (x 0).toNat (x 1).toNat
  have hF {x y : Fin 2 → ℤ} (hx : x ∈ rectangle (m + 1) n) (hy : y ∈ rectangle (m + 1) n)
      (hxy : G.Adj x y) (h : x ∈ A ↔ y ∈ A) : F y = F x := by
    obtain ⟨p, q, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ :=
      integerLattice_adj_cases hxy <;>
    have hx := mem_rectangle.1 hx <;> have hy := mem_rectangle.1 hy <;>
    obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ p by omega) <;>
    obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ q by omega)
    · exact hFh (i := i) (j := j) (ite_congr (propext h.symm) (fun _ ↦ rfl) fun _ ↦ rfl)
    · exact (hFh (i := i) (j := j) (ite_congr (propext h) (fun _ ↦ rfl) fun _ ↦ rfl)).symm
    · exact hFv (i := i) (j := j) (by omega) (by omega)
        (ite_congr (propext h.symm) (fun _ ↦ rfl) fun _ ↦ rfl)
    · exact (hFv (i := i) (j := j) (by omega) (by omega)
        (ite_congr (propext h) (fun _ ↦ rfl) fun _ ↦ rfl)).symm
  have hpath {S : Set (Fin 2 → ℤ)} {x y : Fin 2 → ℤ} (hS : ∀ z ∈ S, z ∈ rectangle (m + 1) n)
      (hSA : ∀ z ∈ S, ∀ w ∈ S, z ∈ A ↔ w ∈ A) (h : ConnectedIn G Set.univ S x y) : F y = F x := by
    obtain ⟨hx, h'⟩ := connectedIn_iff.1 h
    clear h
    induction h' with
    | refl => rfl
    | @tail y z hy hyz ih =>
      have hyS : y ∈ S := (connectedIn_iff.2 ⟨hx, hy⟩ : ConnectedIn G Set.univ S x y).right_mem
      rw [← ih]
      exact hF (hS y hyS) (hS z hyz.2) (openGraph_adj.1 hyz.1).1 (hSA y hyS z hyz.2)
  -- It does not vanish on the right side, since it is not constant near the dual vertex `(a, b)`.
  have hright : ∀ j ≤ n, flux α κ (m + 1) j = flux α κ (m + 1) 0 := by
    intro j
    induction j with
    | zero => exact fun _ ↦ rfl
    | succ j ih =>
      intro hj
      have e (j : ℕ) (hj : j ≤ n) : α (m + 1) j = 0 := ite_eq_right (hr j hj)
      rw [hFv le_rfl hj (by rw [e _ hj, e _ (j.le_succ.trans hj)]), ih (j.le_succ.trans hj)]
  have key (h : flux α κ (m + 1) 0 = 0) : False := by
    have hzero (i j : ℕ) (hi : i ≤ m + 1) (hj : j ≤ n) : flux α κ i j = 0 := by
      change F ![(i : ℤ), (j : ℤ)] = 0
      by_cases hx : ![(i : ℤ), (j : ℤ)] ∈ A
      · obtain ⟨l, -, hl⟩ := hA _ (hmem hi hj) hx
        rw [← hpath (fun z hz ↦ hz.1) (fun z hz w hw ↦ iff_of_true hz.2 hw.2) hl]
        rfl
      · obtain ⟨l, hl, hx'⟩ := hAc _ (hmem hi hj) hx
        rw [← hpath (fun z hz ↦ hz.1) (fun z hz w hw ↦ iff_of_false hz.2 hw.2) hx']
        exact (hright l hl).trans h
    have c₁ (h : a ≤ n) : α (b + 1) a = α b a := by
      have := flux_succ_left α κ b a
      rw [hzero _ _ (by omega) h, hzero _ _ (by omega) h, hκq] at this
      linarith
    have c₂ (a' : ℕ) (h : a' + 1 = a) : α (b + 1) a' = α b a' := by
      have h₁ := flux_succ_left α κ b a'
      have h₂ := hh b hb a' (by omega)
      rw [hzero _ _ (by omega) (by omega), hzero _ _ (by omega) (by omega)] at h₁
      rw [h, hκq] at h₂
      linarith
    have c₃ (a' : ℕ) (h : a' + 1 = a) (h' : a ≤ n) : α (b + 1) a = α (b + 1) a' := by
      subst h
      have := flux_succ_right h0 hh hv (i := b + 1) (by omega) h'
      rw [hzero _ _ (by omega) h', hzero _ _ (by omega) (by omega), Nat.add_sub_cancel, hκq] at this
      linarith
    have h₁ : α i j = 1 := ite_eq_left hij
    have h₂ : α i' j' = 0 := ite_eq_right hij'
    have hrow {i j : ℕ} (hi : i = b ∨ i = b + 1) (hj : j = a ∨ j + 1 = a) (hjn : j ≤ n) :
        α i j = α (b + 1) j := by
      rcases hi with rfl | rfl
      · exact hj.elim (fun h ↦ h ▸ (c₁ (h ▸ hjn)).symm) fun h ↦ (c₂ j h).symm
      · rfl
    have hcol : α (b + 1) j = α (b + 1) j' := by
      rcases hj with rfl | hj <;> rcases hj' with rfl | hj'
      · rfl
      · exact c₃ j' hj' hjn
      · exact (c₃ j hj hjn').symm
      · rw [show j = j' by omega]
    have h₃ := (hrow hi hj hjn).trans (hcol.trans (hrow hi' hj' hjn').symm)
    rw [h₁, h₂] at h₃
    exact one_ne_zero h₃
  constructor
  · by_contra hn
    refine key (Finset.sum_eq_zero fun b' _ ↦ ?_)
    have : κ 0 b' = 0 := ite_eq_right fun h ↦ hn ⟨b', h⟩
    rw [this, zero_mul]
  · by_contra hn
    have hn' : flux α κ (m + 1) n = 0 := Finset.sum_eq_zero fun b' hb' ↦ by
      have h₁ : κ (n + 1) b' = 0 := ite_eq_right fun h ↦ hn ⟨b', h⟩
      have h₂ := hh b' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hb')) n le_rfl
      rw [h₁] at h₂
      linarith
    exact key (hright n le_rfl ▸ hn')

/-! ## The filled cluster of the left side -/

/-- The union of the open clusters of the left side of the rectangle `[0, m] × [0, n]`. -/
def leftCluster (m n : ℕ) (ω : Set (Sym2 (Fin 2 → ℤ))) : Set (Fin 2 → ℤ) :=
  {x | ∃ j : ℤ, ConnectedIn (integerLattice (Fin 2)) ω (rectangle m n) ![0, j] x}

/-- The points of the rectangle `[0, m] × [0, n]` which every path from the right side can reach
only through `C`. -/
def filled (m n : ℕ) (C : Set (Fin 2 → ℤ)) : Set (Fin 2 → ℤ) :=
  {x | x ∈ rectangle m n ∧ ¬ ∃ j : ℤ,
    ConnectedIn (integerLattice (Fin 2)) Set.univ (rectangle m n \ C) x ![(m : ℤ), j]}

theorem subset_filled {m n : ℕ} {C : Set (Fin 2 → ℤ)} (hC : C ⊆ rectangle m n) :
    C ⊆ filled m n C := fun _ hx ↦ ⟨hC hx, fun ⟨_, h⟩ ↦ h.left_mem.2 hx⟩

theorem leftCluster_subset (m n : ℕ) (ω : Set (Sym2 (Fin 2 → ℤ))) :
    leftCluster m n ω ⊆ rectangle m n := fun _ ⟨_, h⟩ ↦ h.right_mem

theorem mem_leftCluster {m n : ℕ} {ω : Set (Sym2 (Fin 2 → ℤ))} {j : ℕ} (hj : j ≤ n) :
    ![((0 : ℕ) : ℤ), (j : ℤ)] ∈ leftCluster m n ω :=
  ⟨j, .refl (mem_rectangle.2 (by omega))⟩

theorem ne_of_mem_leftCluster {m n : ℕ} {ω : Set (Sym2 (Fin 2 → ℤ))} (hω : ω ∉ crossing m n)
    {x : Fin 2 → ℤ} (hx : x ∈ leftCluster m n ω) : x 0 ≠ m := fun h ↦ by
  obtain ⟨j, hj⟩ := hx
  have hx' : x = ![(m : ℤ), x 1] := by ext l; fin_cases l <;> simp [h]
  exact hω ⟨j, x 1, hx' ▸ hj⟩

theorem ne_of_mem_filled {m n : ℕ} {C : Set (Fin 2 → ℤ)} (hC : ∀ x ∈ C, x 0 ≠ m) {x : Fin 2 → ℤ}
    (hx : x ∈ filled m n C) : x 0 ≠ m := fun h ↦ by
  have hx' : x = ![(m : ℤ), x 1] := by ext l; fin_cases l <;> simp [h]
  refine hx.2 ⟨x 1, ?_⟩
  rw [← hx']
  exact .refl ⟨hx.1, fun h' ↦ hC x h' h⟩

/-- The point `u` is one of the four corners of the square of `ℤ²` whose center is the dual vertex
`q`. With the coordinates of `dualIndex`, this center is `(q 1 + 1/2, q 0 - 1/2)`. -/
def IsCorner (q u : Fin 2 → ℤ) : Prop :=
  (u 0 = q 1 ∨ u 0 = q 1 + 1) ∧ (u 1 = q 0 ∨ u 1 + 1 = q 0)

/-- Let `C` be the cluster of the left side of the rectangle `[0, m + 1] × [0, n]`, and suppose that
it does not meet the right side. If a dual vertex `q` has a corner in `filled C` and a corner in the
rectangle which is not in `filled C`, then it is joined to the bottom and to the top of the
rectangle by dual open paths. -/
theorem filled_interface {m n : ℕ} {η : Set (Sym2 (Fin 2 → ℤ))} (hη : η ∉ crossing (m + 1) n)
    {q u u' : Fin 2 → ℤ} (hq : q ∈ rectangle (n + 1) m) (hqu : IsCorner q u)
    (hu : u ∈ filled (m + 1) n (leftCluster (m + 1) n η)) (hqu' : IsCorner q u')
    (huR : u' ∈ rectangle (m + 1) n) (hu' : u' ∉ filled (m + 1) n (leftCluster (m + 1) n η)) :
    (∃ x : Fin 2 → ℤ, x 0 = 0 ∧
      ConnectedIn (integerLattice (Fin 2)) (dualConfig η) (rectangle (n + 1) m) q x) ∧
    ∃ x : Fin 2 → ℤ, x 0 = ((n + 1 : ℕ) : ℤ) ∧
      ConnectedIn (integerLattice (Fin 2)) (dualConfig η) (rectangle (n + 1) m) q x := by
  set G := integerLattice (Fin 2)
  set R := rectangle (m + 1) n
  set C := leftCluster (m + 1) n η with hCdef
  set A := filled (m + 1) n C with hAdef
  have hmem {i j : ℕ} (hi : i ≤ m + 1) (hj : j ≤ n) : ![(i : ℤ), (j : ℤ)] ∈ R :=
    mem_rectangle.2 (by omega)
  have hCA : C ⊆ A := subset_filled (leftCluster_subset _ _ _)
  have hr (j : ℕ) (_ : j ≤ n) : ![((m + 1 : ℕ) : ℤ), (j : ℤ)] ∉ A := fun h ↦
    ne_of_mem_filled (fun _ ↦ ne_of_mem_leftCluster hη) h rfl
  -- Natural coordinates.
  have hvec {m n : ℕ} {x : Fin 2 → ℤ} (hx : x ∈ rectangle m n) :
      ∃ i j : ℕ, i ≤ m ∧ j ≤ n ∧ x = ![(i : ℤ), (j : ℤ)] := by
    have hx' : x = ![x 0, x 1] := by ext l; fin_cases l <;> rfl
    rw [hx'] at hx ⊢
    have := mem_rectangle.1 hx
    obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ x 0 by omega)
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ x 1 by omega)
    exact ⟨i, j, by omega, by omega, by rw [hi, hj]⟩
  obtain ⟨a, b, ha, hb, rfl⟩ := hvec hq
  obtain ⟨i, j, -, hj, rfl⟩ := hvec hu.1
  obtain ⟨i', j', -, hj', rfl⟩ := hvec huR
  simp only [IsCorner, Matrix.cons_val_zero, Matrix.cons_val_one] at hqu hqu'
  refine And.imp (fun ⟨l, hl⟩ ↦ ⟨![0, l], rfl, hl⟩) (fun ⟨l, hl⟩ ↦ ⟨![_, l], rfl, hl⟩)
    (exists_connectedIn_sides (fun j hj ↦ hCA (mem_leftCluster hj)) hr ?_ ?_ ?_ hb ha
      (i := i) (j := j) (by omega) (by omega) hj hu (i' := i') (j' := j') (by omega) (by omega)
      hj' hu')
  · -- Walk to the left until the cluster is reached.
    have key (i : ℕ) : ∀ j : ℕ, i ≤ m + 1 → j ≤ n → ![(i : ℤ), (j : ℤ)] ∈ A → ∃ l : ℕ, l ≤ n ∧
        ConnectedIn G Set.univ (R ∩ A) ![(i : ℤ), (j : ℤ)] ![((0 : ℕ) : ℤ), (l : ℤ)] := by
      have hC (i j : ℕ) (h : ![(i : ℤ), (j : ℤ)] ∈ C) : ∃ l : ℕ, l ≤ n ∧
          ConnectedIn G Set.univ (R ∩ A) ![(i : ℤ), (j : ℤ)] ![((0 : ℕ) : ℤ), (l : ℤ)] := by
        obtain ⟨l, hl⟩ := h
        have := mem_rectangle.1 hl.left_mem
        obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ l by omega)
        have h' : ConnectedIn G η (R ∩ A) ![(i : ℤ), (j : ℤ)] ![0, (k : ℤ)] :=
          hl.symm.of_forall fun z hz ↦ ⟨hz.left_mem, hCA ⟨k, hz.symm⟩⟩
        exact ⟨k, by omega, h'.mono (Set.subset_univ _) subset_rfl⟩
      induction i with
      | zero => exact fun j _ hj _ ↦ hC 0 j (mem_leftCluster hj)
      | succ i ih =>
        intro j hi hj h
        by_cases hx : ![((i + 1 : ℕ) : ℤ), (j : ℤ)] ∈ C
        · exact hC _ _ hx
        have hadj : (openGraph G Set.univ).Adj ![((i + 1 : ℕ) : ℤ), (j : ℤ)] ![(i : ℤ), (j : ℤ)] :=
          openGraph_adj.2 ⟨by simp [G, integerLattice_adj, Fin.sum_univ_two], trivial⟩
        have hiA : ![(i : ℤ), (j : ℤ)] ∈ A := by
          by_contra hiA
          refine h.2 ?_
          obtain ⟨l, hl⟩ : ∃ l : ℤ, ConnectedIn G Set.univ (R \ C) ![(i : ℤ), (j : ℤ)]
              ![((m + 1 : ℕ) : ℤ), l] := by
            by_contra h'
            exact hiA ⟨hmem (by omega) hj, h'⟩
          have hxR : ![((i + 1 : ℕ) : ℤ), (j : ℤ)] ∈ (R : Set (Fin 2 → ℤ)) \ C := ⟨hmem hi hj, hx⟩
          exact ⟨l, (ConnectedIn.of_adj hadj hxR hl.left_mem).trans hl⟩
        obtain ⟨l, hl, hc⟩ := ih j (by omega) hj hiA
        have hxR : ![((i + 1 : ℕ) : ℤ), (j : ℤ)] ∈ (R : Set (Fin 2 → ℤ)) ∩ A := ⟨hmem hi hj, h⟩
        exact ⟨l, hl, (ConnectedIn.of_adj hadj hxR hc.left_mem).trans hc⟩
    intro x hx hxA
    obtain ⟨i, j, hi, hj, rfl⟩ := hvec hx
    exact key i j hi hj hxA
  · intro x hx hxA
    obtain ⟨l, hl⟩ : ∃ l : ℤ, ConnectedIn G Set.univ (R \ C) x ![((m + 1 : ℕ) : ℤ), l] := by
      by_contra h
      exact hxA ⟨hx, h⟩
    have := mem_rectangle.1 hl.right_mem.1
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ l by omega)
    refine ⟨k, by omega, hl.of_forall fun z hz ↦ ⟨hz.left_mem.1, fun h ↦ h.2 ⟨k, hz⟩⟩⟩
  · -- An open edge does not leave the cluster or the filled cluster.
    intro x hx y hy hxA hyA hxy
    have hyC : y ∉ C := fun h ↦ hyA (hCA h)
    have hxC : x ∉ C := fun ⟨l, hl⟩ ↦ hyC ⟨l, hl.trans (.of_adj hxy hx hy)⟩
    obtain ⟨l, hl⟩ : ∃ l : ℤ, ConnectedIn G Set.univ (R \ C) y ![((m + 1 : ℕ) : ℤ), l] := by
      by_contra h
      exact hyA ⟨hy, h⟩
    have hxR : x ∈ (R : Set (Fin 2 → ℤ)) \ C := ⟨hx, hxC⟩
    have hxy' : (openGraph G Set.univ).Adj x y :=
      openGraph_adj.2 ⟨(openGraph_adj.1 hxy).1, trivial⟩
    exact hxA.2 ⟨l, (ConnectedIn.of_adj hxy' hxR hl.left_mem).trans hl⟩

end TruthMines.Core.Probability.StatMech
