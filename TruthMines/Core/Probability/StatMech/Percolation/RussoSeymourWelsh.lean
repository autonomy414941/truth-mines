module

public import TruthMines.Core.Probability.StatMech.Percolation.Interface
public import TruthMines.Core.Probability.StatMech.Percolation.PlanarCrossings

/-!
# The Russo–Seymour–Welsh theorem

For Bernoulli bond percolation on `ℤ²` with any parameter `p`, the crossing probabilities of long
rectangles are bounded from below in terms of the crossing probabilities of squares.

* `measureReal_crossing_mul_crossing_le`: a crossing of the rectangle `[0, n] × [0, k]` from left to
  right can be joined to the top of `[0, 2 n] × [0, m]`, with a probability which is at least half
  the product of two crossing probabilities;
* `sq_mul_measureReal_crossing_le`: a lower bound for the crossing probability of the rectangle
  `[0, 2 m - k] × [0, 2 n]` in the long direction;
* `russo_seymour_welsh`: if the squares of side lengths `n` and `2 n` are crossed with probability
  at least `δ`, then `[0, (j + 2) n] × [0, 2 n]` is crossed with probability at least
  `δ (δ ^ 6 / 4) ^ j`.

The proof follows Bollobás and Riordan. They condition on the leftmost crossing of a square, reflect
it, and use that a crossing of a larger rectangle meets the crossing or its mirror image. Here we
condition on the dual cluster `C` of a side of the square instead. Let `A` be the set `filled C`.
The last point at which a crossing of the larger rectangle is adjacent to `A` or to its mirror image
is adjacent to `A` with probability at least one half, by symmetry. This event depends only on edges
which do not touch `C`, so it is independent of the event that the dual cluster is `C`. Finally, by
`filled_interface` a point which is adjacent to `A` and to its complement is joined to both sides of
the square.

In the proof of `measureReal_crossing_mul_crossing_le` the configuration `η` lives on the dual
lattice of the crossings: `C` is an open cluster of `η`, and the crossings are paths of
`dualConfig η`.

References: L. Russo, *Z. Wahrsch. Verw. Gebiete* 43 (1978) 39–48; P. D. Seymour and D. J. A. Welsh,
*Ann. Discrete Math.* 3 (1978) 227–245; B. Bollobás and O. Riordan, *Bull. London Math. Soc.* 38
(2006) 470–484, Lemma 6; G. Grimmett, *Percolation*, 2nd ed., Section 11.7.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open MeasureTheory ProbabilityTheory unitInterval

/-! ## Reflections -/

/-- The reflection `x 0 ↦ c - x 0` of the lattice `ℤ²`. -/
def reflectZero (c : ℤ) : integerLattice (Fin 2) ≃g integerLattice (Fin 2) :=
  (latticeSignedPerm ![-1, 1] 1).trans (latticeShift ![c, 0])

theorem reflectZero_apply (c : ℤ) (x : Fin 2 → ℤ) :
    reflectZero c x 0 = c - x 0 ∧ reflectZero c x 1 = x 1 := by
  constructor
  · change (((![-1, 1] : Fin 2 → ℤˣ) 0 : ℤˣ) : ℤ) * x 0 + c = c - x 0
    simp; ring
  · change (((![-1, 1] : Fin 2 → ℤˣ) 1 : ℤˣ) : ℤ) * x 1 + 0 = x 1
    simp

/-- The reflection `x 1 ↦ c - x 1` of the lattice `ℤ²`. -/
def reflectOne (c : ℤ) : integerLattice (Fin 2) ≃g integerLattice (Fin 2) :=
  (latticeSignedPerm ![1, -1] 1).trans (latticeShift ![0, c])

theorem reflectOne_apply (c : ℤ) (x : Fin 2 → ℤ) :
    reflectOne c x 0 = x 0 ∧ reflectOne c x 1 = c - x 1 := by
  constructor
  · change (((![1, -1] : Fin 2 → ℤˣ) 0 : ℤˣ) : ℤ) * x 0 + 0 = x 0
    simp
  · change (((![1, -1] : Fin 2 → ℤˣ) 1 : ℤˣ) : ℤ) * x 1 + c = c - x 1
    simp; ring

/-! ## Crossings which are attached to a side of a larger rectangle -/

/-- The event that there is an open path from the left side to the right side of the rectangle
`[0, n] × [0, k]` which is joined to the top of the rectangle `[0, 2 n] × [0, m]`. -/
def attachedCrossing (n k m : ℕ) : Set (Set (Sym2 (Fin 2 → ℤ))) :=
  {ω | ∃ x y z : Fin 2 → ℤ, x 0 = 0 ∧ y 0 = n ∧ z 1 = m ∧
    ConnectedIn (integerLattice (Fin 2)) ω (rectangle n k) x y ∧
    ConnectedIn (integerLattice (Fin 2)) ω (rectangle (2 * n) m) x z}

theorem isUpperSet_attachedCrossing (n k m : ℕ) : IsUpperSet (attachedCrossing n k m) :=
  fun _ _ h ⟨x, y, z, hx, hy, hz, hxy, hxz⟩ ↦
    ⟨x, y, z, hx, hy, hz, hxy.mono h subset_rfl, hxz.mono h subset_rfl⟩

theorem measurableSet_attachedCrossing (n k m : ℕ) : MeasurableSet (attachedCrossing n k m) := by
  have : attachedCrossing n k m = ⋃ x : Fin 2 → ℤ, ⋃ y : Fin 2 → ℤ, ⋃ z : Fin 2 → ℤ,
      ⋃ _ : x 0 = 0 ∧ y 0 = n ∧ z 1 = m,
        {ω | ConnectedIn (integerLattice (Fin 2)) ω (rectangle n k) x y} ∩
        {ω | ConnectedIn (integerLattice (Fin 2)) ω (rectangle (2 * n) m) x z} := by
    ext ω
    simp only [attachedCrossing, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_prop,
      and_assoc]
  rw [this]
  exact .iUnion fun x ↦ .iUnion fun y ↦ .iUnion fun z ↦ .iUnion fun _ ↦
    (measurableSet_connectedIn _ _ _).inter (measurableSet_connectedIn _ _ _)

/-- The dual vertices with a corner in `A`. -/
def cornerSet (A : Set (Fin 2 → ℤ)) : Set (Fin 2 → ℤ) := {q | ∃ u ∈ A, IsCorner q u}

/-- The dual vertices with a corner in `A` and their mirror images in the line `x 0 = n`. -/
def symmetricCornerSet (n : ℕ) (A : Set (Fin 2 → ℤ)) : Set (Fin 2 → ℤ) :=
  {q | q ∈ cornerSet A ∨ reflectZero (2 * n) q ∈ cornerSet A}

/-- The event that an open edge joins a dual vertex with a corner in `A` to an open path to the top
of the rectangle `[0, 2 n] × [0, m]` which avoids `symmetricCornerSet n A`. -/
def arrival (n m : ℕ) (A : Set (Fin 2 → ℤ)) : Set (Set (Sym2 (Fin 2 → ℤ))) :=
  {ξ | ∃ q ∈ rectangle (2 * n) m, q ∈ cornerSet A ∧ ∃ r z : Fin 2 → ℤ, z 1 = m ∧
    (openGraph (integerLattice (Fin 2)) ξ).Adj q r ∧
    ConnectedIn (integerLattice (Fin 2)) ξ (rectangle (2 * n) m \ symmetricCornerSet n A) r z}

/-- A crossing of `[0, 2 n] × [0, m]` from the bottom to the top leaves the symmetric set
`symmetricCornerSet n A` for the last time at a point of `cornerSet A` or at a mirror image of such
a point. -/
theorem boxCrossing_subset_arrival {n m : ℕ} {A : Set (Fin 2 → ℤ)}
    (h0 : ∀ q ∈ rectangle (2 * n) m, q 1 = 0 → q ∈ symmetricCornerSet n A)
    (hm : ∀ q : Fin 2 → ℤ, q 1 = m → q ∉ cornerSet A) :
    boxCrossing 1 ![0, 0] ![((2 * n : ℕ) : ℤ), (m : ℤ)] ⊆
      arrival n m A ∪ {ξ | Sym2.map (reflectZero (2 * n)) ⁻¹' ξ ∈ arrival n m A} := by
  rintro ξ ⟨x, y, hx, hy, h⟩
  set G := integerLattice (Fin 2)
  set ρ := reflectZero (2 * n)
  have hρ : ∀ x, ρ x 0 = 2 * n - x 0 ∧ ρ x 1 = x 1 := reflectZero_apply _
  have hρρ (x : Fin 2 → ℤ) : ρ (ρ x) = x := funext <| Fin.forall_fin_two.2
    ⟨(hρ _).1.trans (by rw [(hρ x).1, sub_sub_cancel]), (hρ _).2.trans (hρ x).2⟩
  have hyT : y ∉ symmetricCornerSet n A := fun h ↦ h.elim (hm y hy)
    (hm _ ((hρ y).2.trans hy))
  obtain ⟨q, ⟨hqR, hq⟩, r, hqr, hry⟩ := ConnectedIn.exists_last_exit h (h0 x h.left_mem hx) hyT
  rcases hq with hq | hq
  · exact .inl ⟨q, hqR, hq, r, y, hy, hqr, hry⟩
  · refine .inr ⟨ρ q, ?_, hq, ρ r, ρ y, (hρ y).2.trans hy, ?_, ?_⟩
    · have := mem_Icc_two.1 hqR
      refine mem_Icc_two.2 ?_
      rw [(hρ q).1, (hρ q).2]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this ⊢
      push_cast at this ⊢
      omega
    · have hadj := openGraph_adj.1 hqr
      refine openGraph_adj.2 ⟨ρ.map_adj_iff.2 hadj.1, ?_⟩
      simpa [hρρ] using hadj.2
    · refine ConnectedIn.comap (T := rectangle (2 * n) m \ symmetricCornerSet n A) ρ
        (by rw [hρρ, hρρ]; exact hry) fun z hz ↦ ⟨?_, fun h ↦ hz.2 ?_⟩
      · have := mem_Icc_two.1 (Finset.mem_coe.1 hz.1)
        refine mem_Icc_two.2 ?_
        rw [(hρ z).1, (hρ z).2] at this
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this ⊢
        push_cast at this ⊢
        omega
      · exact h.elim (fun h ↦ .inr (by change ρ (ρ z) ∈ _; rwa [hρρ])) .inl

open Classical in
/-- The edges with an endpoint in the rectangle `[0, 2 n] × [0, m]` which is not in
`symmetricCornerSet n A`. -/
noncomputable def arrivalEdges (n m : ℕ) (A : Set (Fin 2 → ℤ)) : Finset (Sym2 (Fin 2 → ℤ)) :=
  edgesMeeting (integerLattice (Fin 2))
    ((rectangle (2 * n) m).filter (· ∉ symmetricCornerSet n A))

theorem dependsOn_arrival (n m : ℕ) (A : Set (Fin 2 → ℤ)) :
    DependsOn (coordEvent (arrival n m A)) (arrivalEdges n m A) := by
  classical
  refine dependsOn_coordEvent_of_imp fun ω ω' H ⟨q, hqR, hq, r, z, hz, hqr, hrz⟩ ↦ ?_
  have hS : ((rectangle (2 * n) m).filter (· ∉ symmetricCornerSet n A) : Set (Fin 2 → ℤ)) =
      ↑(rectangle (2 * n) m) \ symmetricCornerSet n A := by ext; simp
  rw [← hS] at hrz
  have hadj := openGraph_adj.1 hqr
  refine ⟨q, hqR, hq, r, z, hz, openGraph_adj.2 ⟨hadj.1, (H _ ?_).1 hadj.2⟩, ?_⟩
  · exact mem_edgesMeeting.2 ⟨hadj.1, r, hrz.left_mem, by simp⟩
  · rw [← hS]
    exact (dependsOn_coordEvent_iff.1 (dependsOn_connectedIn _ r z) fun e he ↦ H e he.1).1 hrz

/-- The edges which are crossed by the edges of `arrivalEdges n m A` have no endpoints in `A`. -/
theorem notMem_of_mem_crossedEdges {n m : ℕ} {A : Set (Fin 2 → ℤ)} {e : Sym2 (Fin 2 → ℤ)}
    (he : e ∈ crossedEdges (arrivalEdges n m A)) {u : Fin 2 → ℤ} (hu : u ∈ e) : u ∉ A := by
  classical
  intro huA
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 he
  obtain ⟨-, r, hr, hrk⟩ := mem_edgesMeeting.1 (Finset.mem_preimage.1 hk)
  refine (Finset.mem_filter.1 hr).2 (.inl ⟨u, huA, ?_⟩)
  obtain ⟨_ | _, a, b⟩ := k <;>
  · simp only [planarEdge, dualIndex, Sym2.mem_iff] at hu hrk
    rcases hu with rfl | rfl <;> rcases hrk with rfl | rfl <;> simp [IsCorner]

/-- If the cluster of the left side of the rectangle `[0, k + 1] × [0, n]` does not meet the right
side, then a dual path which arrives at the filled cluster is joined to a dual crossing. -/
theorem attachedCrossing_of_arrival {n k m : ℕ} (hkm : k < m) {η : Set (Sym2 (Fin 2 → ℤ))}
    (hη : η ∉ crossing (k + 1) n)
    (h : dualConfig η ∈ arrival (n + 1) m (filled (k + 1) n (leftCluster (k + 1) n η))) :
    dualConfig η ∈ attachedCrossing (n + 1) k m := by
  obtain ⟨q, hqR, ⟨u, huA, hqu⟩, r, z, hz, hqr, hrz⟩ := h
  set A := filled (k + 1) n (leftCluster (k + 1) n η)
  have hrT := hrz.left_mem.2
  have hr₁ {u' : Fin 2 → ℤ} (h : IsCorner r u') : u' ∉ A := fun h' ↦ hrT (.inl ⟨u', h', h⟩)
  have hr₂ {u' : Fin 2 → ℤ} (h : IsCorner (reflectZero (2 * (n + 1 : ℕ)) r) u') : u' ∉ A :=
    fun h' ↦ hrT (.inr ⟨u', h', h⟩)
  have huR := mem_Icc_two.1 huA.1
  have hu0 := ne_of_mem_filled (fun _ ↦ ne_of_mem_leftCluster hη) huA
  have hqR' := mem_Icc_two.1 hqR
  have hrR' := mem_Icc_two.1 (Finset.mem_coe.1 hrz.left_mem.1)
  simp only [IsCorner, (reflectZero_apply _ _).1, (reflectZero_apply _ _).2] at hr₁ hr₂ hqu
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at huR hqR' hrR'
  -- The first edge of the path crosses an edge with an endpoint in the rectangle.
  obtain ⟨u', hqu', hu'R, hu'A⟩ : ∃ u', IsCorner q u' ∧ u' ∈ rectangle (k + 1) n ∧ u' ∉ A := by
    obtain ⟨p, b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ :=
      integerLattice_adj_cases (openGraph_adj.1 hqr).1 <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hr₁ hr₂ hqu hqR' hrR'
    · by_cases hp : p ≤ n
      · exact ⟨![b, p], by simp [IsCorner], mem_rectangle.2 (by omega), hr₁ (by simp)⟩
      · exact absurd huA (hr₂ (by omega))
    · exact ⟨![b, p], by simp [IsCorner], mem_rectangle.2 (by omega), hr₁ (by simp)⟩
    · refine ⟨![b + 1, min p n], ?_, mem_rectangle.2 (by omega), hr₁ ?_⟩ <;>
        simp only [IsCorner, Matrix.cons_val_zero, Matrix.cons_val_one, true_or, or_true,
          true_and] <;>
        omega
    · refine ⟨![b + 1, min p n], ?_, mem_rectangle.2 (by omega), hr₁ ?_⟩ <;>
        simp only [IsCorner, Matrix.cons_val_zero, Matrix.cons_val_one, true_or, or_true,
          true_and] <;>
        omega
  have hq : q ∈ rectangle (n + 1) k := mem_Icc_two.2 (by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    omega)
  obtain ⟨⟨x, hx, hqx⟩, y, hy, hqy⟩ := filled_interface hη hq hqu huA hqu' hu'R hu'A
  refine ⟨x, y, z, hx, hy, hz, hqx.symm.trans hqy, (hqx.symm.mono subset_rfl fun a ha ↦ ?_).trans
    ((ConnectedIn.of_adj hqr hqR hrz.left_mem.1).trans (hrz.mono subset_rfl fun _ h ↦ h.1))⟩
  have ha := mem_Icc_two.1 (Finset.mem_coe.1 ha)
  refine mem_Icc_two.2 ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ha ⊢
  omega

/-- **The Russo–Seymour–Welsh lemma** in the form of Bollobás and Riordan. Let `k < m`. The
probability that a crossing of `[0, n] × [0, k]` from left to right is joined to the top of
`[0, 2 n] × [0, m]` is at least half the product of the probabilities that the first rectangle is
crossed from left to right and that the second one is crossed from the bottom to the top. -/
theorem measureReal_crossing_mul_crossing_le {n k m : ℕ} (hn : 0 < n) (hkm : k < m) (p : I) :
    setBer((integerLattice (Fin 2)).edgeSet, p).real (crossing n k) *
        setBer((integerLattice (Fin 2)).edgeSet, p).real (crossing m (2 * n)) ≤
      2 * setBer((integerLattice (Fin 2)).edgeSet, p).real (attachedCrossing n k m) := by
  classical
  obtain ⟨n, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  set P := setBer((integerLattice (Fin 2)).edgeSet, p) with hP
  -- The law of the configuration whose dual has the law `P`.
  set Q := setBer((integerLattice (Fin 2)).edgeSet, σ p) with hQ
  have hdual {A : Set (Set (Sym2 (Fin 2 → ℤ)))} (hA : MeasurableSet A) :
      Q.real {η | dualConfig η ∈ A} = P.real A := by
    rw [measureReal_def, hQ, setBernoulli_dualConfig hA, symm_symm, measureReal_def]
  let D := rectangle (k + 1) n
  let K (C : Finset (Fin 2 → ℤ)) : Set (Set (Sym2 (Fin 2 → ℤ))) :=
    {η | leftCluster (k + 1) n η = C}
  let B (C : Finset (Fin 2 → ℤ)) : Set (Set (Sym2 (Fin 2 → ℤ))) :=
    {η | dualConfig η ∈ arrival (n + 1) m (filled (k + 1) n C)}
  let 𝒞 : Finset (Finset (Fin 2 → ℤ)) := D.powerset.filter fun C ↦
    (∀ x ∈ C, x 0 ≠ ((k + 1 : ℕ) : ℤ)) ∧ ∀ j : ℕ, j ≤ n → ![((0 : ℕ) : ℤ), (j : ℤ)] ∈ C
  have h𝒞 {C : Finset (Fin 2 → ℤ)} (hC : C ∈ 𝒞) : C ⊆ D ∧
      (∀ x ∈ C, x 0 ≠ ((k + 1 : ℕ) : ℤ)) ∧ ∀ j : ℕ, j ≤ n → ![((0 : ℕ) : ℤ), (j : ℤ)] ∈ C :=
    ⟨Finset.mem_powerset.1 (Finset.mem_filter.1 hC).1, (Finset.mem_filter.1 hC).2⟩
  have hKdep (C : Finset (Fin 2 → ℤ)) : DependsOn (coordEvent (K C))
      ((edgesMeeting (integerLattice (Fin 2)) D).filter fun e ↦ ∃ z ∈ e, z ∈ C) := by
    let X : Set (Fin 2 → ℤ) := {x | x ∈ D ∧ ∃ j : ℤ, x = ![0, j]}
    have hX (η : Set (Sym2 (Fin 2 → ℤ))) : leftCluster (k + 1) n η =
        {y | ∃ x ∈ X, ConnectedIn (integerLattice (Fin 2)) η D x y} := by
      ext y
      exact ⟨fun ⟨j, h⟩ ↦ ⟨_, ⟨h.left_mem, j, rfl⟩, h⟩, fun ⟨_, ⟨_, j, hj⟩, h⟩ ↦ ⟨j, hj ▸ h⟩⟩
    have h := dependsOn_clustersIn_eq (G := integerLattice (Fin 2)) D (X := X) C fun _ hx ↦ hx.1
    simp only [← hX] at h
    exact h.mono fun e he ↦ Finset.mem_filter.2 ⟨he.1, he.2.2⟩
  have hKm (C : Finset (Fin 2 → ℤ)) : MeasurableSet (K C) := measurableSet_of_dependsOn (hKdep C)
  have hBdep (C : Finset (Fin 2 → ℤ)) := dependsOn_dualConfig
    (dependsOn_arrival (n + 1) m (filled (k + 1) n C))
  have hBm (C : Finset (Fin 2 → ℤ)) : MeasurableSet (B C) := measurableSet_of_dependsOn (hBdep C)
  -- The two events are independent.
  have hKB {C : Finset (Fin 2 → ℤ)} (hC : C ∈ 𝒞) :
      Q.real (K C ∩ B C) = Q.real (K C) * Q.real (B C) := by
    refine measureReal_inter_of_dependsOn (hKdep C) (hBdep C) ?_ _
    rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨z, hz, hzC⟩ := (Finset.mem_filter.1 he).2
    exact notMem_of_mem_crossedEdges he' hz (subset_filled (h𝒞 hC).1 hzC)
  -- By symmetry, a crossing arrives at the filled cluster with probability at least one half.
  have hB {C : Finset (Fin 2 → ℤ)} (hC : C ∈ 𝒞) :
      P.real (crossing m (2 * (n + 1))) ≤ 2 * Q.real (B C) := by
    obtain ⟨hCD, hC₁, hC₂⟩ := h𝒞 hC
    have hCA := subset_filled (m := k + 1) (n := n) (C := C) (Finset.coe_subset.2 hCD)
    have hE := measurableSet_of_dependsOn
      (dependsOn_arrival (n + 1) m (filled (k + 1) n C))
    rw [hdual hE, ← measureReal_boxCrossing_one (u := ![0, 0])
      (v := ![((2 * (n + 1) : ℕ) : ℤ), (m : ℤ)]) (by simp) (by simp)]
    refine (measureReal_mono (μ := P)
      (boxCrossing_subset_arrival (A := filled (k + 1) n C) (fun q hq hq1 ↦ ?_)
        fun q hq ↦ ?_)).trans
      ((measureReal_union_le _ _).trans_eq ?_)
    · have hq := mem_Icc_two.1 hq
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hq
      obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le hq.1.1
      by_cases han : a ≤ n + 1
      · refine .inl ⟨_, hCA (hC₂ (min a n) (by omega)), ?_⟩
        simp only [IsCorner, Matrix.cons_val_zero, Matrix.cons_val_one]
        omega
      · refine .inr ⟨_, hCA (hC₂ (min (2 * (n + 1) - a) n) (by omega)), ?_⟩
        simp only [IsCorner, Matrix.cons_val_zero, Matrix.cons_val_one, (reflectZero_apply _ _).1,
          (reflectZero_apply _ _).2]
        omega
    · rintro ⟨u, hu, hqu⟩
      have h₁ := ne_of_mem_filled hC₁ hu
      have h₂ := mem_Icc_two.1 hu.1
      simp only [IsCorner] at hqu
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h₂
      omega
    · have h := congrArg ENNReal.toReal (setBernoulli_preimage_automorphism
        (reflectZero (2 * (n + 1 : ℕ))) hE p)
      rw [← measureReal_def, ← measureReal_def] at h
      rw [h, two_mul]
  have hcover : {η | dualConfig η ∈ crossing (n + 1) k} ⊆ ⋃ C ∈ 𝒞, K C := by
    intro η hη
    have hη : η ∉ crossing (k + 1) n := dualConfig_mem_crossing_iff.1 hη
    have hfin : (leftCluster (k + 1) n η).Finite :=
      D.finite_toSet.subset (leftCluster_subset _ _ _)
    refine Set.mem_biUnion (x := hfin.toFinset)
      (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨?_, ?_, ?_⟩))
      hfin.coe_toFinset.symm
    · exact Finset.mem_powerset.2 fun x hx ↦ leftCluster_subset _ _ _ (hfin.mem_toFinset.1 hx)
    · exact fun x hx ↦ ne_of_mem_leftCluster hη (hfin.mem_toFinset.1 hx)
    · exact fun j hj ↦ hfin.mem_toFinset.2 (mem_leftCluster hj)
  have hsub : ⋃ C ∈ 𝒞, K C ∩ B C ⊆ {η | dualConfig η ∈ attachedCrossing (n + 1) k m} := by
    refine Set.iUnion₂_subset fun C hC η ⟨hK, hB⟩ ↦ ?_
    have hK : leftCluster (k + 1) n η = C := hK
    have hη : η ∉ crossing (k + 1) n := fun ⟨i, j, h⟩ ↦ by
      have h' : ![((k + 1 : ℕ) : ℤ), j] ∈ leftCluster (k + 1) n η := ⟨i, h⟩
      rw [hK] at h'
      exact (h𝒞 hC).2.1 _ h' rfl
    exact attachedCrossing_of_arrival hkm hη (hK.symm ▸ hB)
  have hdisj : (𝒞 : Set (Finset (Fin 2 → ℤ))).PairwiseDisjoint K := by
    intro C _ C' _ hne
    refine Set.disjoint_left.2 fun η h h' ↦ hne (Finset.coe_injective ?_)
    exact (show _ = _ from h).symm.trans h'
  calc P.real (crossing (n + 1) k) * P.real (crossing m (2 * (n + 1)))
      ≤ (∑ C ∈ 𝒞, Q.real (K C)) * P.real (crossing m (2 * (n + 1))) := by
        refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
        rw [← hdual (measurableSet_crossing _ _)]
        exact (measureReal_mono hcover (measure_ne_top _ _)).trans
          (measureReal_biUnion_finset_le _ _)
    _ ≤ ∑ C ∈ 𝒞, 2 * Q.real (K C ∩ B C) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun C hC ↦ ?_
        rw [hKB hC]
        linarith [mul_le_mul_of_nonneg_left (hB hC) (measureReal_nonneg (μ := Q) (s := K C))]
    _ = 2 * Q.real (⋃ C ∈ 𝒞, K C ∩ B C) := by
        rw [← Finset.mul_sum, measureReal_biUnion_finset (hdisj.mono fun C ↦ Set.inter_subset_left)
          fun C _ ↦ (hKm C).inter (hBm C)]
    _ ≤ 2 * P.real (attachedCrossing (n + 1) k m) := by
        rw [← hdual (measurableSet_attachedCrossing _ _ _)]
        exact mul_le_mul_of_nonneg_left (measureReal_mono hsub) zero_le_two

/-! ## Longer rectangles -/

/-- **The Russo–Seymour–Welsh inequality.** Let `k < m`. The probability that the rectangle
`[0, 2 m - k] × [0, 2 n]` is crossed from left to right is bounded from below by the crossing
probabilities of the shorter rectangles `[0, m] × [0, 2 n]`, `[0, n] × [0, k]` and
`[0, k] × [0, n]`. -/
theorem sq_mul_measureReal_crossing_le {n k m : ℕ} (hn : 0 < n) (hkm : k < m) (p : I) :
    (setBer((integerLattice (Fin 2)).edgeSet, p).real (crossing n k) *
        setBer((integerLattice (Fin 2)).edgeSet, p).real (crossing m (2 * n)) / 2) ^ 2 *
        setBer((integerLattice (Fin 2)).edgeSet, p).real (crossing k n) ≤
      setBer((integerLattice (Fin 2)).edgeSet, p).real (crossing (2 * m - k) (2 * n)) := by
  set P := setBer((integerLattice (Fin 2)).edgeSet, p) with hP
  set φ := reflectOne k
  have hφ : ∀ x, φ x 0 = x 0 ∧ φ x 1 = k - x 1 := reflectOne_apply _
  let X := attachedCrossing n k m
  let X' : Set (Set (Sym2 (Fin 2 → ℤ))) := {ω | Sym2.map φ ⁻¹' ω ∈ X}
  let H := boxCrossing 1 ![0, 0] ![(n : ℤ), (k : ℤ)]
  have hXm : MeasurableSet X := measurableSet_attachedCrossing n k m
  have hX : P.real (crossing n k) * P.real (crossing m (2 * n)) / 2 ≤ P.real X := by
    linarith [measureReal_crossing_mul_crossing_le hn hkm p]
  have hX' : P.real X' = P.real X :=
    congrArg ENNReal.toReal (setBernoulli_preimage_automorphism φ hXm p)
  have hX'm : MeasurableSet X' := by
    have h : Measurable fun ω : Set (Sym2 (Fin 2 → ℤ)) ↦ Sym2.map φ ⁻¹' ω :=
      measurable_set_iff.2 fun e ↦ measurable_set_mem (Sym2.map φ e)
    exact h hXm
  have hX'u : IsUpperSet X' := fun _ _ h h' ↦
    isUpperSet_attachedCrossing n k m (Set.preimage_mono h) h'
  have hH : P.real H = P.real (crossing k n) :=
    measureReal_boxCrossing_one (by simp) (by simp) p
  rw [← hH, ← measureReal_boxCrossing_one (u := ![0, (k : ℤ) - m]) (v := ![((2 * n : ℕ) : ℤ), m])
    (m := 2 * n) (n := 2 * m - k) (by simp) (by
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      omega)]
  calc (P.real (crossing n k) * P.real (crossing m (2 * n)) / 2) ^ 2 * P.real H
      ≤ P.real X * P.real X' * P.real H := by
        rw [hX', ← sq]
        refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ?_ hX 2) measureReal_nonneg
        exact div_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg) zero_le_two
    _ ≤ P.real (X ∩ X') * P.real H := mul_le_mul_of_nonneg_right
        (harris_fkg hXm hX'm (isUpperSet_attachedCrossing n k m) hX'u p) measureReal_nonneg
    _ ≤ P.real (X ∩ X' ∩ H) := harris_fkg (hXm.inter hX'm) (measurableSet_boxCrossing _ _ _)
        ((isUpperSet_attachedCrossing n k m).inter hX'u) (isUpperSet_boxCrossing _ _ _) p
    _ ≤ _ := measureReal_mono ?_
  rintro ω ⟨⟨⟨x, y, z, hx, hy, hz, hxy, hxz⟩, ⟨x', y', z', hx', hy', hz', hxy', hxz'⟩⟩,
    ⟨w, w', hw, hw', hww⟩⟩
  -- Both crossings of the small rectangle are joined by its vertical crossing.
  have h₁ : ConnectedIn (integerLattice (Fin 2)) ω (Finset.Icc ![0, 0] ![(n : ℤ), (k : ℤ)]) x w :=
    connectedIn_of_boxCrossings hxy hx hy hww hw hw'
  have h₂ : ConnectedIn (integerLattice (Fin 2)) ω (Finset.Icc ![0, 0] ![(n : ℤ), (k : ℤ)])
      (φ x') w := by
    refine connectedIn_of_boxCrossings (hxy'.map φ fun a ha ↦ ?_) ((hφ x').1.trans hx')
      ((hφ y').1.trans hy') hww hw hw'
    have ha := mem_Icc_two.1 (Finset.mem_coe.1 ha)
    refine mem_Icc_two.2 ?_
    rw [(hφ a).1, (hφ a).2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ha ⊢
    omega
  have hsub : (Finset.Icc ![0, 0] ![(n : ℤ), (k : ℤ)] : Set (Fin 2 → ℤ)) ⊆
      Finset.Icc ![0, (k : ℤ) - m] ![((2 * n : ℕ) : ℤ), m] := fun a ha ↦ by
    have ha := mem_Icc_two.1 (Finset.mem_coe.1 ha)
    refine mem_Icc_two.2 ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ha ⊢
    omega
  refine ⟨φ z', z, ?_, hz, ?_⟩
  · rw [(hφ z').2, hz']
    simp
  · refine (ConnectedIn.map φ hxz'.symm fun a ha ↦ ?_).trans
      (((h₂.trans h₁.symm).mono subset_rfl hsub).trans (hxz.mono subset_rfl fun a ha ↦ ?_)) <;>
    have ha := mem_Icc_two.1 (Finset.mem_coe.1 ha) <;>
    refine mem_Icc_two.2 ?_
    · rw [(hφ a).1, (hφ a).2]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ha ⊢
      omega
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ha ⊢
      omega

/-- **The Russo–Seymour–Welsh theorem.** If the squares of side lengths `n` and `2 n` are crossed
with probability at least `δ`, then the rectangle `[0, (j + 2) n] × [0, 2 n]` is crossed in the long
direction with probability at least `δ (δ ^ 6 / 4) ^ j`, a bound which is
uniform in `n` and `p`. -/
theorem russo_seymour_welsh {n : ℕ} (hn : 0 < n) {p : I} {δ : ℝ} (hδ : 0 ≤ δ)
    (h₁ : δ ≤ setBer((integerLattice (Fin 2)).edgeSet, p).real (crossing n n))
    (h₂ : δ ≤ setBer((integerLattice (Fin 2)).edgeSet, p).real (crossing (2 * n) (2 * n))) (j : ℕ) :
    δ * (δ ^ 6 / 4) ^ j ≤
      setBer((integerLattice (Fin 2)).edgeSet, p).real (crossing ((j + 2) * n) (2 * n)) := by
  set P := setBer((integerLattice (Fin 2)).edgeSet, p)
  have h₃ : δ ^ 5 / 4 ≤ P.real (crossing (3 * n) (2 * n)) := by
    have h := sq_mul_measureReal_crossing_le (k := n) (m := 2 * n) hn (by omega) p
    rw [show 2 * (2 * n) - n = 3 * n by omega] at h
    refine le_trans ?_ h
    calc δ ^ 5 / 4 = (δ * δ / 2) ^ 2 * δ := by ring
      _ ≤ _ := by gcongr
  induction j with
  | zero => simpa using h₂
  | succ j ih =>
    have h := measureReal_crossing_mul_le (j * n) (2 * n) n (2 * n) p
    rw [show j * n + 2 * n = (j + 2) * n by ring, show 2 * n + n = 3 * n by ring,
      show (j + 2) * n + n = (j + 1 + 2) * n by ring] at h
    refine le_trans ?_ h
    calc δ * (δ ^ 6 / 4) ^ (j + 1) = δ * (δ ^ 6 / 4) ^ j * (δ ^ 5 / 4) * δ := by ring
      _ ≤ _ := by gcongr

end TruthMines.Core.Probability.StatMech
