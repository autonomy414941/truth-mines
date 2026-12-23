module

public import TruthMines.Core.Probability.StatMech.Percolation.PlanarDuality
public import TruthMines.Core.Probability.StatMech.Percolation.Uniqueness
public import TruthMines.Core.Probability.StatMech.RandomCluster.InfiniteVolume

/-!
# Planar duality for the random-cluster model on `ℤ²`

The dual configuration `dualConfig ω` of `Percolation/PlanarDuality.lean` contains a dual edge if
the edge which it crosses is closed. For two parameters `p` and `p'` with

`p p' = q (1 - p) (1 - p')`,

the dual of the free random-cluster measure with parameter `p` is the wired random-cluster measure
with parameter `p'`: on every finite set of edges (`measureReal_randomCluster_dualConfig`), and in
infinite volume for `q ≥ 1` (`infiniteRandomCluster_dualConfig`). So the crossing probabilities of a
rectangle and its dual add up to `1` (`infiniteRandomCluster_crossing_add_dual`).

The weights contain the number of clusters. Usually it is compared with that of the dual
configuration by Euler's formula. Here a local form is used (`joinsClusters_iff_dual`): a closed edge
joins two clusters of a finite configuration exactly if the dual edge, after it is closed, does not
join two dual clusters. So the two weights change by the same factor if the edge is opened, and no
faces are counted. No planar topology is used:

* if both pairs of endpoints were connected, then counting the signed crossings of the dual path with
  the rows of `ℤ²` would give a function which is constant on the clusters and has different values
  at the endpoints of the edge;
* if none were connected, then a summation by parts for the indicator functions of the two clusters
  would give a contradiction.

References: G. Grimmett, *The Random-Cluster Model*, Springer, 2006, Section 6.1; V. Beffara and
H. Duminil-Copin, *Probab. Theory Related Fields* 153 (2012) 511–542
([arXiv:1006.5073](https://arxiv.org/abs/1006.5073)), Section 2.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open MeasureTheory Measure ProbabilityTheory unitInterval Filter Topology

local notation "𝔾" => integerLattice (Fin 2)

variable {ω : Set (Sym2 (Fin 2 → ℤ))} {x y : Fin 2 → ℤ}

/-! ## Edges between clusters and dual edges -/

/-- A dual path from `x` to `y` has a signed count `g i j` of its crossings with the row `j` to the
left of the point `(i, j)`. It is constant along open edges, except for the contributions of the
endpoints. -/
private theorem exists_crossing_function (h : y ∈ cluster 𝔾 (dualConfig ω) x) :
    ∃ g : ℤ → ℤ → ℤ, (∀ i j, planarEdge (false, i, j) ∈ ω → g (i + 1) j = g i j) ∧
      ∀ i j, planarEdge (true, i, j) ∈ ω → g i (j + 1) = g i j +
        (if x 0 = j + 1 ∧ x 1 < i then 1 else 0) - if y 0 = j + 1 ∧ y 1 < i then 1 else 0 := by
  refine cluster_subset (G := 𝔾) (ω := dualConfig ω) (x := x) (S := {y | ∃ g : ℤ → ℤ → ℤ,
    (∀ i j, planarEdge (false, i, j) ∈ ω → g (i + 1) j = g i j) ∧
      ∀ i j, planarEdge (true, i, j) ∈ ω → g i (j + 1) = g i j +
        (if x 0 = j + 1 ∧ x 1 < i then 1 else 0) - if y 0 = j + 1 ∧ y 1 < i then 1 else 0})
    ⟨fun _ _ ↦ 0, fun _ _ _ ↦ rfl, fun i j _ ↦ by ring⟩ ?_ h
  rintro y - ⟨g, gH, gV⟩ z hadj ho
  obtain ⟨a, b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := integerLattice_adj_cases hadj
  · have hc : planarEdge (false, b, a) ∉ ω :=
      (planarEdge_mem_dualConfig (k := (false, a, b))).1 ho
    refine ⟨fun i j ↦ g i j + if j = a ∧ b < i then 1 else 0, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩ <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at gV ⊢
    · have hne : ¬ (i = b ∧ j = a) := by rintro ⟨rfl, rfl⟩; exact hc hij
      rw [gH i j hij]; split_ifs <;> omega
    · rw [gV i j hij]; split_ifs <;> omega
  · have hc : planarEdge (false, b, a) ∉ ω :=
      (planarEdge_mem_dualConfig (k := (false, a, b))).1 (by rwa [planarEdge, Sym2.eq_swap])
    refine ⟨fun i j ↦ g i j - if j = a ∧ b < i then 1 else 0, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩ <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at gV ⊢
    · have hne : ¬ (i = b ∧ j = a) := by rintro ⟨rfl, rfl⟩; exact hc hij
      rw [gH i j hij]; split_ifs <;> omega
    · rw [gV i j hij]; split_ifs <;> omega
  · have hc : planarEdge (true, b + 1, a - 1) ∉ ω := by
      simpa [dualIndex] using (planarEdge_mem_dualConfig (k := (true, a, b))).1 ho
    refine ⟨g, gH, fun i j hij ↦ ?_⟩
    have hne : ¬ (i = b + 1 ∧ j = a - 1) := by rintro ⟨rfl, rfl⟩; exact hc hij
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at gV ⊢
    rw [gV i j hij]; split_ifs <;> omega
  · have hc : planarEdge (true, b + 1, a - 1) ∉ ω := by
      simpa [dualIndex] using (planarEdge_mem_dualConfig (k := (true, a, b))).1
        (by rwa [planarEdge, Sym2.eq_swap])
    refine ⟨g, gH, fun i j hij ↦ ?_⟩
    have hne : ¬ (i = b + 1 ∧ j = a - 1) := by rintro ⟨rfl, rfl⟩; exact hc hij
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at gV ⊢
    rw [gV i j hij]; split_ifs <;> omega

/-- A function which is constant along open edges is constant on clusters. -/
private theorem eq_of_mem_cluster {g : ℤ → ℤ → ℤ}
    (gH : ∀ i j, planarEdge (false, i, j) ∈ ω → g (i + 1) j = g i j)
    (gV : ∀ i j, planarEdge (true, i, j) ∈ ω → g i (j + 1) = g i j) (h : y ∈ cluster 𝔾 ω x) :
    g (y 0) (y 1) = g (x 0) (x 1) := by
  refine cluster_subset (G := 𝔾) (S := {y | g (y 0) (y 1) = g (x 0) (x 1)}) rfl
    (fun a _ ha b hab ho ↦ ?_) h
  refine Eq.trans ?_ ha
  obtain ⟨i, j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := integerLattice_adj_cases hab
  · exact gH i j ho
  · exact (gH i j (by rwa [planarEdge, Sym2.eq_swap])).symm
  · exact gV i j ho
  · exact (gV i j (by rwa [planarEdge, Sym2.eq_swap])).symm

/-- The endpoints of the edge with index `k`. -/
private def source : Bool × ℤ × ℤ → Fin 2 → ℤ := fun k ↦ ![k.2.1, k.2.2]

private def target : Bool × ℤ × ℤ → Fin 2 → ℤ
  | (false, i, j) => ![i + 1, j]
  | (true, i, j) => ![i, j + 1]

private theorem planarEdge_eq (k : Bool × ℤ × ℤ) : planarEdge k = s(source k, target k) := by
  obtain ⟨_ | _, i, j⟩ := k <;> rfl

private theorem joinsClusters_planarEdge {k : Bool × ℤ × ℤ} :
    JoinsClusters 𝔾 ω (planarEdge k) ↔ target k ∉ cluster 𝔾 ω (source k) := by
  have hk := planarEdge_mem k
  rw [planarEdge_eq] at hk ⊢
  refine ⟨fun ⟨x, y, hxy, _, h⟩ ↦ ?_, fun h ↦ ⟨_, _, rfl, hk, h⟩⟩
  rcases Sym2.eq_iff.1 hxy with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rwa [h₁, h₂]
  · rw [h₁, h₂]
    exact fun h' ↦ h (mem_cluster_comm.1 h')

/-- A cycle through an edge separates the endpoints of the dual edge. -/
private theorem not_connected_of_dual_connected {k : Bool × ℤ × ℤ} (hk : planarEdge k ∉ ω)
    (h : target (dualIndex k) ∈ cluster 𝔾 (dualConfig (insert (planarEdge k) ω))
      (source (dualIndex k))) : target k ∉ cluster 𝔾 ω (source k) := by
  intro h'
  obtain ⟨g, gH, gV⟩ := exists_crossing_function h
  have hH (i j : ℤ) (hij : planarEdge (false, i, j) ∈ ω) := gH i j (.inr hij)
  have hV (i j : ℤ) (hij : planarEdge (true, i, j) ∈ ω) := gV i j (.inr hij)
  obtain ⟨_ | _, i, j⟩ := k
  · have he := gH i j (.inl rfl)
    simp only [dualIndex, source, target, Matrix.cons_val_zero, Matrix.cons_val_one] at gV hV h'
    have key := eq_of_mem_cluster (g := fun i' j' ↦ g i' j' - if j' = j ∧ i < i' then 1 else 0)
      (fun i' j' hij ↦ ?_) (fun i' j' hij ↦ ?_) h'
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, he] at key
      simp at key
    · have hne : ¬ (i' = i ∧ j' = j) := by rintro ⟨rfl, rfl⟩; exact hk hij
      simp only [hH i' j' hij]
      split_ifs <;> omega
    · simp only [hV i' j' hij]
      split_ifs <;> omega
  · have he := gV i j (.inl rfl)
    simp only [dualIndex, source, target, Matrix.cons_val_zero, Matrix.cons_val_one] at he hV h'
    have key := eq_of_mem_cluster (g := g) hH (fun i' j' hij ↦ ?_) h'
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at key
      rw [he] at key
      simp at key
    · have hne : ¬ (i' = i ∧ j' = j) := by rintro ⟨rfl, rfl⟩; exact hk hij
      rw [hV i' j' hij]
      split_ifs <;> omega

/-- The increments of a function along the four edges around a vertex have sum `0`. Hence so does the
sum over a finite set of vertices, in which every edge inside the set occurs twice with different
signs. -/
private theorem finsum_boundary_eq_zero {α : ℤ → ℤ → ℤ} (hα : {v : ℤ × ℤ | α v.1 v.2 ≠ 0}.Finite)
    (κ : ℤ → ℤ → ℤ) :
    ∑ᶠ v : ℤ × ℤ, ((α v.1 v.2 - α (v.1 + 1) v.2) * (κ (v.2 + 1) v.1 - κ v.2 v.1) +
      (α v.1 v.2 - α v.1 (v.2 + 1)) * (κ (v.2 + 1) (v.1 - 1) - κ (v.2 + 1) v.1)) = 0 := by
  have hfin {f g : ℤ × ℤ → ℤ} (hf : ∀ v, f v = α v.1 v.2 * g v) : f.support.Finite :=
    hα.subset fun v hv h ↦ hv (by rw [hf, h, zero_mul])
  let a (v : ℤ × ℤ) := α v.1 v.2 * (κ (v.2 + 1) v.1 - κ v.2 v.1)
  let b (v : ℤ × ℤ) := α v.1 v.2 * (κ (v.2 + 1) (v.1 - 1) - κ v.2 (v.1 - 1))
  let c (v : ℤ × ℤ) := α v.1 v.2 * (κ (v.2 + 1) (v.1 - 1) - κ (v.2 + 1) v.1)
  let d (v : ℤ × ℤ) := α v.1 v.2 * (κ v.2 (v.1 - 1) - κ v.2 v.1)
  have ha : a.support.Finite := hfin fun _ ↦ rfl
  have hb : b.support.Finite := hfin fun _ ↦ rfl
  have hc : c.support.Finite := hfin fun _ ↦ rfl
  have hd : d.support.Finite := hfin fun _ ↦ rfl
  let e₁ : ℤ × ℤ ≃ ℤ × ℤ := Equiv.addRight (1, 0)
  let e₂ : ℤ × ℤ ≃ ℤ × ℤ := Equiv.addRight (0, 1)
  have hb' : (b ∘ e₁).support.Finite := by
    rw [Function.support_comp_eq_preimage]
    exact hb.preimage e₁.injective.injOn
  have hd' : (d ∘ e₂).support.Finite := by
    rw [Function.support_comp_eq_preimage]
    exact hd.preimage e₂.injective.injOn
  have h₁ : ∑ᶠ v, (b ∘ e₁) v = ∑ᶠ v, b v := finsum_comp_equiv e₁
  have h₂ : ∑ᶠ v, (d ∘ e₂) v = ∑ᶠ v, d v := finsum_comp_equiv e₂
  have h₀ : ∑ᶠ v, ((a v - (b ∘ e₁) v) + (c v - (d ∘ e₂) v)) = 0 := by
    rw [finsum_add_distrib ((ha.union hb').subset (Function.support_sub _ _))
      ((hc.union hd').subset (Function.support_sub _ _)), finsum_sub_distrib ha hb',
      finsum_sub_distrib hc hd', h₁, h₂, ← finsum_sub_distrib ha hb, ← finsum_sub_distrib hc hd,
      ← finsum_add_distrib ((ha.union hb).subset (Function.support_sub _ _))
        ((hc.union hd).subset (Function.support_sub _ _))]
    refine finsum_eq_zero_of_forall_eq_zero fun v ↦ ?_
    simp only [a, b, c, d]
    ring
  rw [← h₀]
  refine finsum_congr fun v ↦ ?_
  simp only [a, b, c, d, e₁, e₂, Function.comp_apply, Equiv.coe_addRight, Prod.fst_add,
    Prod.snd_add, add_zero, add_sub_cancel_right]
  ring

/-- If the endpoints of the dual edge are not connected by dual edges, then the boundary of a dual
cluster contains a path between the endpoints of the edge. -/
private theorem connected_of_dual_not_connected (hω : ω.Finite) {k : Bool × ℤ × ℤ}
    (h : target (dualIndex k) ∉ cluster 𝔾 (dualConfig (insert (planarEdge k) ω))
      (source (dualIndex k))) : target k ∈ cluster 𝔾 ω (source k) := by
  classical
  by_contra h'
  set η := insert (planarEdge k) ω
  let α (i j : ℤ) : ℤ := if ![i, j] ∈ cluster 𝔾 ω (source k) then 1 else 0
  let κ (i j : ℤ) : ℤ := if ![i, j] ∈ cluster 𝔾 (dualConfig η) (source (dualIndex k)) then 1 else 0
  have hfin : (cluster 𝔾 ω (source k)).Finite := by
    have := finite_cluster_union (G := 𝔾) (ω := ∅) hω (fun x ↦ (Set.finite_singleton x).subset
      (cluster_subset rfl fun a _ _ b _ h ↦ absurd h (Set.notMem_empty _))) (source k)
    rwa [Set.union_empty] at this
  have hα : {v : ℤ × ℤ | α v.1 v.2 ≠ 0}.Finite := by
    refine (hfin.preimage (f := fun v : ℤ × ℤ ↦ ![v.1, v.2]) fun v _ w _ hvw ↦ ?_).subset
      fun v hv ↦ ?_
    · simpa [Prod.ext_iff] using hvw
    · by_contra hv'
      exact hv (ite_eq_right hv')
  -- Open edges do not leave the cluster, and closed edges are crossed by open dual edges.
  have hαH (i j : ℤ) (ho : planarEdge (false, i, j) ∈ ω) : α i j = α (i + 1) j := by
    have hadj : (𝔾).Adj ![i, j] ![i + 1, j] := planarEdge_mem (false, i, j)
    have : ![i, j] ∈ cluster 𝔾 ω (source k) ↔ ![i + 1, j] ∈ cluster 𝔾 ω (source k) :=
      ⟨fun h ↦ mem_cluster_of_adj h hadj ho,
        fun h ↦ mem_cluster_of_adj h hadj.symm (by rwa [Sym2.eq_swap])⟩
    simp only [α, this]
  have hαV (i j : ℤ) (ho : planarEdge (true, i, j) ∈ ω) : α i j = α i (j + 1) := by
    have hadj : (𝔾).Adj ![i, j] ![i, j + 1] := planarEdge_mem (true, i, j)
    have : ![i, j] ∈ cluster 𝔾 ω (source k) ↔ ![i, j + 1] ∈ cluster 𝔾 ω (source k) :=
      ⟨fun h ↦ mem_cluster_of_adj h hadj ho,
        fun h ↦ mem_cluster_of_adj h hadj.symm (by rwa [Sym2.eq_swap])⟩
    simp only [α, this]
  have hκH (i j : ℤ) (ho : planarEdge (false, i, j) ∉ η) : κ (j + 1) i = κ j i := by
    have hadj : (𝔾).Adj ![j, i] ![j + 1, i] := planarEdge_mem (false, j, i)
    have ho : s(![j, i], ![j + 1, i]) ∈ dualConfig η :=
      (planarEdge_mem_dualConfig (k := (false, j, i))).2 ho
    have : ![j, i] ∈ cluster 𝔾 (dualConfig η) (source (dualIndex k)) ↔
        ![j + 1, i] ∈ cluster 𝔾 (dualConfig η) (source (dualIndex k)) :=
      ⟨fun h ↦ mem_cluster_of_adj h hadj ho,
        fun h ↦ mem_cluster_of_adj h hadj.symm (by rwa [Sym2.eq_swap])⟩
    simp only [κ, this]
  have hκV (i j : ℤ) (ho : planarEdge (true, i, j) ∉ η) : κ (j + 1) (i - 1) = κ (j + 1) i := by
    have hadj := planarEdge_mem (true, j + 1, i - 1)
    have ho : planarEdge (true, j + 1, i - 1) ∈ dualConfig η :=
      planarEdge_mem_dualConfig.2 (by simpa [dualIndex] using ho)
    simp only [planarEdge, sub_add_cancel] at hadj ho
    have : ![j + 1, i - 1] ∈ cluster 𝔾 (dualConfig η) (source (dualIndex k)) ↔
        ![j + 1, i] ∈ cluster 𝔾 (dualConfig η) (source (dualIndex k)) :=
      ⟨fun h ↦ mem_cluster_of_adj h hadj ho,
        fun h ↦ mem_cluster_of_adj h ((𝔾).symm.symm _ _ hadj) (by rwa [Sym2.eq_swap])⟩
    simp only [κ, this]
  have hsum := finsum_boundary_eq_zero hα κ
  have hself (ω : Set (Sym2 (Fin 2 → ℤ))) (x : Fin 2 → ℤ) := self_mem_cluster (G := 𝔾) ω x
  obtain ⟨_ | _, i, j⟩ := k
  · rw [finsum_eq_single _ (i, j) fun v hv ↦ ?_] at hsum
    · have h₁ : α i j = 1 := ite_eq_left (hself _ _)
      have h₂ : α (i + 1) j = 0 := ite_eq_right h'
      have h₃ : κ j i = 1 := ite_eq_left (hself _ _)
      have h₄ : κ (j + 1) i = 0 := ite_eq_right h
      have h₅ : (α i j - α i (j + 1)) * (κ (j + 1) (i - 1) - κ (j + 1) i) = 0 := by
        by_cases ho : planarEdge (true, i, j) ∈ ω
        · rw [hαV i j ho, sub_self, zero_mul]
        · rw [hκV i j fun ho' ↦ ho (ho'.resolve_left fun h ↦ by
            simpa using planarEdge_injective h), sub_self, mul_zero]
      dsimp only at hsum
      rw [h₅, h₁, h₂, h₃, h₄] at hsum
      omega
    · obtain ⟨i', j'⟩ := v
      have h₁ : (α i' j' - α (i' + 1) j') * (κ (j' + 1) i' - κ j' i') = 0 := by
        by_cases ho : planarEdge (false, i', j') ∈ ω
        · rw [hαH i' j' ho, sub_self, zero_mul]
        · rw [hκH i' j' fun ho' ↦ ho (ho'.resolve_left fun h ↦ hv (by
            simpa using planarEdge_injective h)), sub_self, mul_zero]
      have h₂ : (α i' j' - α i' (j' + 1)) * (κ (j' + 1) (i' - 1) - κ (j' + 1) i') = 0 := by
        by_cases ho : planarEdge (true, i', j') ∈ ω
        · rw [hαV i' j' ho, sub_self, zero_mul]
        · rw [hκV i' j' fun ho' ↦ ho (ho'.resolve_left fun h ↦ by
            simpa using planarEdge_injective h), sub_self, mul_zero]
      rw [h₁, h₂, add_zero]
  · rw [finsum_eq_single _ (i, j) fun v hv ↦ ?_] at hsum
    · have h₁ : α i j = 1 := ite_eq_left (hself _ _)
      have h₂ : α i (j + 1) = 0 := ite_eq_right h'
      have h₃ : κ (j + 1) (i - 1) = 1 := ite_eq_left (hself _ _)
      have h₄ : κ (j + 1) i = 0 := ite_eq_right (by simpa [target, dualIndex] using h)
      have h₅ : (α i j - α (i + 1) j) * (κ (j + 1) i - κ j i) = 0 := by
        by_cases ho : planarEdge (false, i, j) ∈ ω
        · rw [hαH i j ho, sub_self, zero_mul]
        · rw [hκH i j fun ho' ↦ ho (ho'.resolve_left fun h ↦ by
            simpa using planarEdge_injective h), sub_self, mul_zero]
      dsimp only at hsum
      rw [h₅, h₁, h₂, h₃, h₄] at hsum
      omega
    · obtain ⟨i', j'⟩ := v
      have h₁ : (α i' j' - α (i' + 1) j') * (κ (j' + 1) i' - κ j' i') = 0 := by
        by_cases ho : planarEdge (false, i', j') ∈ ω
        · rw [hαH i' j' ho, sub_self, zero_mul]
        · rw [hκH i' j' fun ho' ↦ ho (ho'.resolve_left fun h ↦ by
            simpa using planarEdge_injective h), sub_self, mul_zero]
      have h₂ : (α i' j' - α i' (j' + 1)) * (κ (j' + 1) (i' - 1) - κ (j' + 1) i') = 0 := by
        by_cases ho : planarEdge (true, i', j') ∈ ω
        · rw [hαV i' j' ho, sub_self, zero_mul]
        · rw [hκV i' j' fun ho' ↦ ho (ho'.resolve_left fun h ↦ hv (by
            simpa using planarEdge_injective h)), sub_self, mul_zero]
      rw [h₁, h₂, add_zero]

/-- **Euler's formula, local form.** A closed edge joins two clusters of a finite configuration
exactly if the dual edge does not join two clusters of the dual configuration after it is closed. -/
theorem joinsClusters_iff_dual (hω : ω.Finite) {k : Bool × ℤ × ℤ} (hk : planarEdge k ∉ ω) :
    JoinsClusters 𝔾 ω (planarEdge k) ↔
      ¬ JoinsClusters 𝔾 (dualConfig (insert (planarEdge k) ω)) (planarEdge (dualIndex k)) := by
  rw [joinsClusters_planarEdge, joinsClusters_planarEdge, not_not]
  exact ⟨fun h ↦ by_contra fun h' ↦ h (connected_of_dual_not_connected hω h'),
    not_connected_of_dual_connected hk⟩

/-! ## Dual sets of edges -/

section DualEdges

variable {E F s : Finset (Sym2 (Fin 2 → ℤ))} {k : Bool × ℤ × ℤ}

theorem planarEdge_mem_crossedEdges :
    planarEdge k ∈ crossedEdges F ↔ planarEdge (dualIndex k) ∈ F := by
  simp only [crossedEdges, Finset.mem_image, Finset.mem_preimage]
  constructor
  · rintro ⟨l, hl, h⟩
    rwa [← planarEdge_injective h, dualIndex_involutive]
  · exact fun h ↦ ⟨dualIndex k, h, by rw [dualIndex_involutive]⟩

theorem crossedEdges_subset (F : Finset (Sym2 (Fin 2 → ℤ))) :
    ↑(crossedEdges F) ⊆ (𝔾).edgeSet := fun e he ↦ by
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 he
  exact planarEdge_mem _

/-- Two sets of edges are equal if they contain the same edges `planarEdge k`. -/
private theorem finset_ext (hE : ↑E ⊆ (𝔾).edgeSet) (hF : ↑F ⊆ (𝔾).edgeSet)
    (h : ∀ k, planarEdge k ∈ E ↔ planarEdge k ∈ F) : E = F := by
  ext e
  by_cases he : e ∈ (𝔾).edgeSet
  · rw [← range_planarEdge] at he
    obtain ⟨k, rfl⟩ := he
    exact h k
  · exact iff_of_false (fun h ↦ he (hE h)) fun h ↦ he (hF h)

theorem crossedEdges_crossedEdges (hE : ↑E ⊆ (𝔾).edgeSet) : crossedEdges (crossedEdges E) = E :=
  finset_ext (crossedEdges_subset _) hE fun k ↦ by
    rw [planarEdge_mem_crossedEdges, planarEdge_mem_crossedEdges, dualIndex_involutive]

/-- The dual of a configuration in `E` is closed exactly at the edges which cross open edges. It
satisfies the wired boundary condition off the dual of `E`. -/
theorem merge_crossedEdges_sdiff [DecidableEq (Sym2 (Fin 2 → ℤ))] (hs : s ⊆ E) :
    merge (crossedEdges E) (crossedEdges (E \ s) : Finset (Sym2 (Fin 2 → ℤ))) (𝔾).edgeSet =
      dualConfig s := by
  ext e
  by_cases he : e ∈ (𝔾).edgeSet
  · rw [← range_planarEdge] at he
    obtain ⟨k, rfl⟩ := he
    have h := @hs (planarEdge (dualIndex k))
    simp only [merge, Set.mem_ofPred_eq, SetLike.mem_coe, planarEdge_mem_crossedEdges,
      planarEdge_mem_dualConfig, Finset.mem_sdiff, planarEdge_mem, and_true]
    tauto
  · refine iff_of_false ?_ ?_
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      exacts [he (crossedEdges_subset _ h), he h]
    · rintro ⟨k, -, rfl⟩
      exact he (planarEdge_mem k)

theorem merge_empty (hs : s ⊆ E) : merge E (s : Set (Sym2 (Fin 2 → ℤ))) ∅ = s := by
  ext e
  simpa [merge] using fun h ↦ hs h

end DualEdges

/-! ## Duality of random-cluster measures -/

section Duality

variable {E s : Finset (Sym2 (Fin 2 → ℤ))} {p p' : I} {q : ℝ}
  {A : Set (Set (Sym2 (Fin 2 → ℤ)))}

private theorem dual_pos (hq : 0 < q) (hp₁ : (p : ℝ) < 1)
    (hpp : (p : ℝ) * p' = q * (1 - p) * (1 - p')) : 0 < (p' : ℝ) := by
  refine p'.2.1.lt_of_ne fun h ↦ ?_
  rw [← h, mul_zero, sub_zero, mul_one] at hpp
  exact (mul_pos hq (sub_pos.2 hp₁)).ne hpp

/-- The weight of a configuration with the free boundary condition is proportional to the weight of
the dual configuration with the wired one. -/
private theorem clusterWeight_dual [DecidableEq (Sym2 (Fin 2 → ℤ))] (hq : 0 < q)
    (hp₁ : (p : ℝ) < 1) (hpp : (p : ℝ) * p' = q * (1 - p) * (1 - p'))
    (hE : ↑E ⊆ (𝔾).edgeSet) (hs : s ⊆ E) :
    clusterWeight 𝔾 E p q ∅ s * clusterWeight 𝔾 (crossedEdges E) p' q (𝔾).edgeSet (crossedEdges E) =
      clusterWeight 𝔾 (crossedEdges E) p' q (𝔾).edgeSet (crossedEdges (E \ s)) *
        clusterWeight 𝔾 E p q ∅ ∅ := by
  classical
  have hp' := dual_pos hq hp₁ hpp
  induction s using Finset.induction_on with
  | empty => rw [Finset.sdiff_empty, mul_comm]
  | insert e s hes ih =>
    have ih := ih ((Finset.subset_insert e s).trans hs)
    have heE : e ∈ E := hs (Finset.mem_insert_self e s)
    obtain ⟨k, rfl⟩ : e ∈ Set.range planarEdge := range_planarEdge ▸ hE heE
    have hsE := (Finset.subset_insert _ s).trans hs
    -- The dual configuration before opening the edge has one more open edge.
    have hdual : crossedEdges (E \ s) =
        insert (planarEdge (dualIndex k)) (crossedEdges (E \ insert (planarEdge k) s)) := by
      refine finset_ext (crossedEdges_subset _) ?_ fun l ↦ ?_
      · rw [Finset.coe_insert, Set.insert_subset_iff]
        exact ⟨planarEdge_mem _, crossedEdges_subset _⟩
      · have : planarEdge (dualIndex l) = planarEdge k ↔ planarEdge l = planarEdge (dualIndex k) := by
          rw [planarEdge_injective.eq_iff, planarEdge_injective.eq_iff,
            dualIndex_involutive.eq_iff]
        rw [Finset.mem_insert, planarEdge_mem_crossedEdges, planarEdge_mem_crossedEdges,
          Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_insert, ← this]
        by_cases h : planarEdge (dualIndex l) = planarEdge k
        · simp [h, heE, hes]
        · simp [h]
    have hmem : planarEdge (dualIndex k) ∈ crossedEdges E :=
      planarEdge_mem_crossedEdges.2 (by rwa [dualIndex_involutive])
    have hnot : planarEdge (dualIndex k) ∉ crossedEdges (E \ insert (planarEdge k) s) := fun h ↦ by
      rw [planarEdge_mem_crossedEdges, dualIndex_involutive] at h
      simp at h
    have h₁ := mul_clusterWeight_eq_insert (G := 𝔾) (p := p) (q := q) (ξ := ∅) heE hes
    have h₂ := mul_clusterWeight_eq_insert (G := 𝔾) (p := p') (q := q) (ξ := (𝔾).edgeSet) hmem hnot
    rw [← hdual, merge_crossedEdges_sdiff hs, Finset.coe_insert] at h₂
    rw [merge_empty hsE] at h₁
    have hJ := joinsClusters_iff_dual s.finite_toSet (k := k) hes
    have hp₁' : 0 < 1 - (p : ℝ) := sub_pos.2 hp₁
    set W := clusterWeight 𝔾 E p q ∅ (insert (planarEdge k) s)
    set W' := clusterWeight 𝔾 (crossedEdges E) p' q (𝔾).edgeSet
      (crossedEdges (E \ insert (planarEdge k) s))
    set U := clusterWeight 𝔾 E p q ∅ s
    set U' := clusterWeight 𝔾 (crossedEdges E) p' q (𝔾).edgeSet (crossedEdges (E \ s))
    set c := clusterWeight 𝔾 E p q ∅ ∅
    set c' := clusterWeight 𝔾 (crossedEdges E) p' q (𝔾).edgeSet (crossedEdges E)
    have key : p' * (1 - p) * (W * c') = p' * (1 - p) * (W' * c) := by
      by_cases h : JoinsClusters 𝔾 ↑s (planarEdge k)
      · rw [ite_eq_left h, pow_one] at h₁
        rw [ite_eq_right (hJ.1 h), pow_zero, mul_one] at h₂
        refine mul_left_cancel₀ hq.ne' ?_
        calc q * (p' * (1 - p) * (W * c')) = p' * ((1 - p) * q * W) * c' := by ring
          _ = p' * p * (U * c') := by rw [← h₁]; ring
          _ = p * p' * U' * c := by rw [ih]; ring
          _ = q * (1 - p) * ((1 - p') * U') * c := by rw [hpp]; ring
          _ = q * (p' * (1 - p) * (W' * c)) := by rw [← h₂]; ring
      · rw [ite_eq_right h, pow_zero, mul_one] at h₁
        rw [ite_eq_left (by_contra fun h' ↦ h (hJ.2 h')), pow_one] at h₂
        calc p' * (1 - p) * (W * c') = p' * ((1 - p) * W) * c' := by ring
          _ = p' * p * (U * c') := by rw [← h₁]; ring
          _ = p * p' * U' * c := by rw [ih]; ring
          _ = (1 - p) * ((1 - p') * q * U') * c := by rw [hpp]; ring
          _ = p' * (1 - p) * (W' * c) := by rw [← h₂]; ring
    exact mul_left_cancel₀ (mul_pos hp' hp₁').ne' key

theorem measurable_dualConfig : Measurable dualConfig := measurable_set_iff.2 fun e ↦ by
  by_cases he : e ∈ Set.range planarEdge
  · obtain ⟨k, rfl⟩ := he
    simp only [planarEdge_mem_dualConfig]
    exact (measurable_set_mem _).not
  · have : (fun ω ↦ e ∈ dualConfig ω) = fun _ ↦ False :=
      funext fun ω ↦ eq_false fun ⟨k, _, hk⟩ ↦ he ⟨k, hk⟩
    exact this ▸ measurable_const

/-- **Planar duality in finite volume.** Let `E` be a finite set of edges of `ℤ²`. The dual of the
random-cluster measure on `E` with the free boundary condition is the random-cluster measure on the
dual edges with the wired boundary condition and with the parameter `p'` for which
`p p' = q (1 - p) (1 - p')`. -/
theorem measureReal_randomCluster_dualConfig (hq : 0 < q) (hp₁ : (p : ℝ) < 1)
    (hpp : (p : ℝ) * p' = q * (1 - p) * (1 - p')) (hE : ↑E ⊆ (𝔾).edgeSet) (hA : MeasurableSet A) :
    (randomCluster 𝔾 E p q ∅).real {ω | dualConfig ω ∈ A} =
      (randomCluster 𝔾 (crossedEdges E) p' q (𝔾).edgeSet).real A := by
  classical
  have hp' := dual_pos hq hp₁ hpp
  set c := clusterWeight 𝔾 E p q ∅ ∅
  set c' := clusterWeight 𝔾 (crossedEdges E) p' q (𝔾).edgeSet (crossedEdges E)
  have hc : 0 < c := by
    refine mul_pos (Finset.prod_pos fun e _ ↦ ?_) (pow_pos hq _)
    simpa using hp₁
  have hc' : 0 < c' := by
    refine mul_pos (Finset.prod_pos fun e he ↦ ?_) (pow_pos hq _)
    rwa [ite_eq_left he]
  have hw {s : Finset (Sym2 (Fin 2 → ℤ))} (hs : s ∈ E.powerset) :
      clusterWeight 𝔾 (crossedEdges E) p' q (𝔾).edgeSet (crossedEdges (E \ s)) =
        c' / c * clusterWeight 𝔾 E p q ∅ s := by
    have := clusterWeight_dual hq hp₁ hpp hE (Finset.mem_powerset.1 hs)
    field_simp
    linarith
  -- The map `s ↦ crossedEdges (E \ s)` is a bijection between the configurations.
  have hsum (f : Finset (Sym2 (Fin 2 → ℤ)) → ℝ) : ∑ t ∈ (crossedEdges E).powerset, f t =
      ∑ s ∈ E.powerset, f (crossedEdges (E \ s)) := by
    have hsub {s : Finset (Sym2 (Fin 2 → ℤ))} (hs : s ⊆ E) : ↑s ⊆ (𝔾).edgeSet :=
      (Finset.coe_subset.2 hs).trans hE
    refine (Finset.sum_nbij' (fun s ↦ crossedEdges (E \ s))
      (fun t ↦ crossedEdges (crossedEdges E \ t)) (fun s hs ↦ ?_) (fun t ht ↦ ?_) (fun s hs ↦ ?_)
      (fun t ht ↦ ?_) fun s _ ↦ rfl).symm
    · exact Finset.mem_powerset.2 (Finset.image_subset_image fun k hk ↦ by
        simp only [Finset.mem_preimage, Finset.mem_sdiff] at hk ⊢
        exact hk.1)
    · refine Finset.mem_powerset.2 fun e he ↦ ?_
      obtain ⟨k, rfl⟩ : e ∈ Set.range planarEdge := range_planarEdge ▸ crossedEdges_subset _ he
      have := (Finset.mem_sdiff.1 (planarEdge_mem_crossedEdges.1 he)).1
      rwa [planarEdge_mem_crossedEdges, dualIndex_involutive] at this
    · have hs := Finset.mem_powerset.1 hs
      refine finset_ext (crossedEdges_subset _) (hsub hs) fun k ↦ ?_
      have := @hs (planarEdge k)
      simp only [planarEdge_mem_crossedEdges, Finset.mem_sdiff, dualIndex_involutive k]
      tauto
    · have ht := Finset.mem_powerset.1 ht
      refine finset_ext (crossedEdges_subset _) ((Finset.coe_subset.2 ht).trans
        (crossedEdges_subset _)) fun k ↦ ?_
      have := @ht (planarEdge k)
      rw [planarEdge_mem_crossedEdges] at this
      simp only [planarEdge_mem_crossedEdges, Finset.mem_sdiff, dualIndex_involutive k]
      tauto
  have hZ : partitionFunction 𝔾 (crossedEdges E) p' q (𝔾).edgeSet =
      c' / c * partitionFunction 𝔾 E p q ∅ := by
    rw [partitionFunction, partitionFunction, hsum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s hs ↦ hw hs
  have hnum : ∑ s ∈ E.powerset, (boundaryEvent (crossedEdges E) (𝔾).edgeSet A).indicator
        (clusterWeight 𝔾 (crossedEdges E) p' q (𝔾).edgeSet) (crossedEdges (E \ s)) =
      c' / c * ∑ s ∈ E.powerset, (boundaryEvent E ∅ {ω | dualConfig ω ∈ A}).indicator
        (clusterWeight 𝔾 E p q ∅) s := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs' := Finset.mem_powerset.1 hs
    have hiff : crossedEdges (E \ s) ∈ boundaryEvent (crossedEdges E) (𝔾).edgeSet A ↔
        s ∈ boundaryEvent E ∅ {ω | dualConfig ω ∈ A} := by
      rw [boundaryEvent, boundaryEvent, Set.mem_ofPred_eq, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
        merge_crossedEdges_sdiff hs', merge_empty hs']
    by_cases h : s ∈ boundaryEvent E ∅ {ω | dualConfig ω ∈ A}
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.2 h), hw hs]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hiff.1 h), mul_zero]
  have hAm : MeasurableSet {ω | dualConfig ω ∈ A} := measurable_dualConfig hA
  rw [measureReal_randomCluster hq hAm, measureReal_randomCluster hq hA, hZ, hsum, hnum,
    mul_div_mul_left _ _ (div_pos hc' hc).ne']

/-- The indices of the edges of `ℤ²`. -/
private noncomputable def indexEquiv : Bool × ℤ × ℤ ≃ (𝔾).edgeSet :=
  Equiv.ofBijective (fun k ↦ ⟨planarEdge k, planarEdge_mem k⟩)
    ⟨fun _ _ h ↦ planarEdge_injective (congrArg Subtype.val h), fun ⟨e, he⟩ ↦ by
      obtain ⟨k, rfl⟩ : e ∈ Set.range planarEdge := range_planarEdge ▸ he
      exact ⟨k, rfl⟩⟩

/-- The bijection between the edges of `ℤ²` and their dual edges. -/
private noncomputable def dualEquiv : (𝔾).edgeSet ≃ (𝔾).edgeSet :=
  (indexEquiv.symm.trans dualIndex_involutive.toPerm).trans indexEquiv

private theorem dualEquiv_apply (k : Bool × ℤ × ℤ) :
    dualEquiv ⟨planarEdge k, planarEdge_mem k⟩ = ⟨planarEdge (dualIndex k), planarEdge_mem _⟩ := by
  change indexEquiv (dualIndex (indexEquiv.symm (indexEquiv k))) = _
  rw [Equiv.symm_apply_apply]
  rfl

private theorem edgePairs_map_dualEquiv (E : Finset (𝔾).edgeSet) :
    edgePairs (E.map dualEquiv.toEmbedding) = crossedEdges (edgePairs E) := by
  refine finset_ext (edgePairs_subset _) (crossedEdges_subset _) fun k ↦ ?_
  rw [planarEdge_mem_crossedEdges, mem_edgePairs (planarEdge_mem _), mem_edgePairs (planarEdge_mem _)]
  have h := dualEquiv_apply (dualIndex k)
  simp only [dualIndex_involutive k] at h
  rw [← h]
  exact Finset.mem_map' dualEquiv.toEmbedding

/-- **Planar duality in infinite volume.** For `q ≥ 1`, the dual of the free random-cluster measure
on `ℤ²` with parameter `p` is the wired random-cluster measure with the parameter `p'` for which
`p p' = q (1 - p) (1 - p')`. -/
theorem infiniteRandomCluster_dualConfig (hq : 1 ≤ q) (hp₁ : (p : ℝ) < 1)
    (hpp : (p : ℝ) * p' = q * (1 - p) * (1 - p')) (hA : MeasurableSet A) :
    (infiniteRandomCluster 𝔾 p q ∅).real {ω | dualConfig ω ∈ A} =
      (infiniteRandomCluster 𝔾 p' q (𝔾).edgeSet).real A := by
  have h := isInfiniteVolumeLimit (G := 𝔾) hq p (.inl rfl)
  have hprob := h.isProbabilityMeasure
  have hf : Tendsto (fun E : Finset (𝔾).edgeSet ↦ E.map dualEquiv.symm.toEmbedding) atTop atTop :=
    tendsto_atTop_atTop.2 fun B ↦ ⟨B.map dualEquiv.toEmbedding, fun E hE b hb ↦
      Finset.mem_map.2 ⟨dualEquiv b, hE (Finset.mem_map_of_mem _ hb), by simp⟩⟩
  have key : IsInfiniteVolumeLimit 𝔾 p' q (𝔾).edgeSet
      ((infiniteRandomCluster 𝔾 p q ∅).map dualConfig) := by
    refine ⟨(isProbabilityMeasure_map_iff measurable_dualConfig.aemeasurable).2 hprob,
      fun F A hAF ↦ ?_⟩
    have hAm := measurableSet_of_dependsOn hAF
    rw [map_measureReal_apply measurable_dualConfig hAm]
    refine ((h.tendsto _ _ (dependsOn_dualConfig hAF)).comp hf).congr fun E ↦ ?_
    rw [Function.comp_apply, measureReal_randomCluster_dualConfig (one_pos.trans_le hq) hp₁ hpp
      (edgePairs_subset _) hAm, ← edgePairs_map_dualEquiv, Finset.map_map]
    congr 3
    convert Finset.map_refl
    ext e
    simp
  rw [← key.eq (isInfiniteVolumeLimit hq p' (.inr rfl)), map_measureReal_apply
    measurable_dualConfig hA]
  rfl

/-- The crossing probabilities of a rectangle for the free measure and of the dual rectangle for the
wired measure add up to `1`. -/
theorem infiniteRandomCluster_crossing_add_dual (hq : 1 ≤ q)
    (hp₁ : (p : ℝ) < 1) (hpp : (p : ℝ) * p' = q * (1 - p) * (1 - p')) (m n : ℕ) :
    (infiniteRandomCluster 𝔾 p q ∅).real (crossing (m + 1) n) +
      (infiniteRandomCluster 𝔾 p' q (𝔾).edgeSet).real (crossing (n + 1) m) = 1 := by
  have := (isInfiniteVolumeLimit (G := 𝔾) hq p (.inl rfl)).isProbabilityMeasure
  have hc : {ω | dualConfig ω ∈ crossing (n + 1) m} = (crossing (m + 1) n)ᶜ := by
    ext ω; exact dualConfig_mem_crossing_iff
  rw [← infiniteRandomCluster_dualConfig hq hp₁ hpp (measurableSet_crossing _ _), hc,
    probReal_compl_eq_one_sub (measurableSet_crossing _ _)]
  ring

end Duality

end TruthMines.Core.Probability.StatMech
