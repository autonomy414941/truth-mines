module

public import TruthMines.Core.Probability.StatMech.TriangularLattice.LowestCrossing

/-!
# The Russo–Seymour–Welsh theorem on the triangular lattice

For critical site percolation on the triangular lattice, parallelograms of a given shape are crossed
in the long direction with a probability which is bounded from below.

* `le_measureReal_attached`: a crossing of the rhombus `[0, n]²` is joined to the top of a tower
  over the rhombus and its mirror image, with a probability which is at least half the product of
  the two crossing probabilities. The crossing may be required to have low ends;
* `sq_le_measureReal_climb`: hence, for `M ≥ 2 m`, the tower of height `2 M - m` over the rhombus
  `[0, 2 m]²` is climbed with probability at least `(q / 8) ^ 2` if the tower of height `M` is
  climbed with probability `q`;
* `russo_seymour_welsh_triangular`: the parallelograms `[0, 4 m] × [0, K m]` are crossed from the
  bottom to the top with a probability which is bounded from below in terms of `K`.

As in Bollobás and Riordan's proof, one conditions on the lowest crossing of the rhombus and uses
the reflection in one of its sides. The mirror image of the rhombus is another rhombus, and the
tower over both is a hexagon.

References: L. Russo, *Z. Wahrsch. Verw. Gebiete* 43 (1978) 39–48; P. D. Seymour and D. J. A. Welsh,
*Ann. Discrete Math.* 3 (1978) 227–245; B. Bollobás and O. Riordan, *Bull. London Math. Soc.* 38
(2006) 470–484; G. Grimmett, *Percolation*, 2nd ed., Section 11.7.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech.TriangularLattice

open MeasureTheory ProbabilityTheory unitInterval

variable {n M : ℤ} {ω C : Set (ℤ × ℤ)} {x y : ℤ × ℤ} {p : I}

/-! ## Towers -/

/-- The tower of height `M` over the rhombus `[0, n]²` and its mirror image in the line `a = n`. -/
def tower (n M : ℤ) : Set (ℤ × ℤ) :=
  {x | (0 ≤ x.1 ∧ x.1 ≤ 2 * n) ∧ (0 ≤ x.2 ∧ x.1 - n ≤ x.2) ∧ x.2 ≤ M + x.1 ∧ x.2 ≤ M + n}

/-- The upper boundary of the tower. -/
def towerTop (n M : ℤ) : Set (ℤ × ℤ) := {x | M + x.1 ≤ x.2 ∨ M + n ≤ x.2}

/-- There is an open path from the lower to the upper boundary of the tower. -/
def climb (n M : ℤ) : Set (Set (ℤ × ℤ)) :=
  {ω | ∃ x y, (x.2 ≤ 0 ∨ x.2 ≤ x.1 - n) ∧ y ∈ towerTop n M ∧ Joined (tower n M ∩ ω) x y}

theorem mem_tower : x ∈ tower n M ↔
    (0 ≤ x.1 ∧ x.1 ≤ 2 * n) ∧ (0 ≤ x.2 ∧ x.1 - n ≤ x.2) ∧ x.2 ≤ M + x.1 ∧ x.2 ≤ M + n := .rfl

theorem finite_tower (n M : ℤ) : (tower n M).Finite :=
  (finite_box (0, 0) (2 * n, M + n)).subset fun x hx ↦ mem_box.2 (by
    have := mem_tower.1 hx
    omega)

theorem columnReflection_mem_tower : columnReflection n x ∈ tower n M ↔ x ∈ tower n M := by
  simp only [mem_tower, columnReflection_apply]; omega

theorem columnReflection_mem_towerTop :
    columnReflection n x ∈ towerTop n M ↔ x ∈ towerTop n M := by
  simp only [towerTop, Set.mem_ofPred_eq, columnReflection_apply]; omega

theorem columnReflection_columnReflection (n : ℤ) (x : ℤ × ℤ) :
    columnReflection n (columnReflection n x) = x := (columnReflection n).left_inv x

theorem dependsOn_climb (n M : ℤ) : DependsOn (coordEvent (climb n M)) (tower n M) :=
  dependsOn_of_inter fun ω ↦ by simp only [climb, Set.mem_ofPred_eq, ← Set.inter_assoc,
    Set.inter_self]

theorem measurableSet_climb (n M : ℤ) : MeasurableSet (climb n M) :=
  measurableSet_of_finite (finite_tower n M) (dependsOn_climb n M)

/-- The vertical crossings of the rhombus `[0, 2 n]²` climb the tower of height `n`. -/
theorem crossingV_subset_climb (hn : 0 ≤ n) : crossingV (0, 0) (2 * n, 2 * n) ⊆ climb n n := by
  rintro ω ⟨x, y, hx, hy, h⟩
  simp only at hx hy
  -- The height above the lower boundary and the depth below the upper boundary.
  let φ : ℤ × ℤ → ℤ := fun z ↦ z.2 - max 0 (z.1 - n)
  let ψ : ℤ × ℤ → ℤ := fun z ↦ z.2 - (n + min z.1 n)
  have hxS := mem_box.1 h.left_mem.1
  have hyS := mem_box.1 h.right_mem.1
  obtain ⟨x', hx', -, h'⟩ := ConnectedIn.exists_level (φ := φ) (c := 0) (fun a b hab ↦ by
    have := triangular_adj.1 hab
    simp only [φ]; omega) h (by simp only [φ]; omega) (by simp only [φ]; omega)
  obtain ⟨y', hy', -, h''⟩ := ConnectedIn.exists_level (φ := fun z ↦ -ψ z) (c := 0)
    (fun a b hab ↦ by
      have := triangular_adj.1 hab
      simp only [ψ]; omega) h'.symm (by simp only [ψ]; omega) (by
      have := mem_box.1 h'.left_mem.1.1
      simp only [ψ, φ] at hx' this ⊢; omega)
  refine ⟨x', y', by simp only [φ] at hx'; omega, ?_, h''.symm.mono subset_rfl fun z hz ↦ ?_⟩
  · simp only [ψ] at hy'
    simp only [towerTop, Set.mem_ofPred_eq]; omega
  · obtain ⟨⟨⟨hz₁, hzω⟩, hz₂⟩, hz₃⟩ := hz
    have hz₁ := mem_box.1 hz₁
    simp only [Set.mem_ofPred_eq, φ, ψ] at hz₁ hz₂ hz₃
    exact ⟨mem_tower.2 (by omega), hzω⟩

/-! ## Climbing from the lowest crossing -/

/-- The set `lowerSide n C` and its mirror image. -/
def symmetricLowerSide (n : ℤ) (C : Set (ℤ × ℤ)) : Set (ℤ × ℤ) :=
  {x | x ∈ lowerSide n C ∨ columnReflection n x ∈ lowerSide n C}

/-- A site of `lowerSide n C` lies on the upper boundary of the tower, or it has a neighbour which
is joined to the upper boundary outside `symmetricLowerSide n C`. -/
def arrival (n M : ℤ) (C : Set (ℤ × ℤ)) : Set (Set (ℤ × ℤ)) :=
  {ω | ∃ q ∈ lowerSide n C, q ∈ towerTop n M ∨ ∃ r, triangular.Adj q r ∧ ∃ z ∈ towerTop n M,
    Joined ((tower n M \ symmetricLowerSide n C) ∩ ω) r z}

theorem dependsOn_arrival (n M : ℤ) (C : Set (ℤ × ℤ)) :
    DependsOn (coordEvent (arrival n M C)) (tower n M \ symmetricLowerSide n C) :=
  dependsOn_of_inter fun ω ↦ by simp only [arrival, Set.mem_ofPred_eq, ← Set.inter_assoc,
    Set.inter_self]

theorem climb_subset_arrival (hn : 0 ≤ n) (hC : ∀ x ∈ lowerBox n, x.2 = -1 → x ∈ C) :
    climb n M ⊆ arrival n M C ∪ {ω | columnReflection n ⁻¹' ω ∈ arrival n M C} := by
  rintro ω ⟨x, y, hx, hy, h⟩
  set ρ := columnReflection n
  have hρ : ∀ x, ρ (ρ x) = x := columnReflection_columnReflection n
  have hbot {x : ℤ × ℤ} (h₁ : 0 ≤ x.1 ∧ x.1 ≤ n) (h₂ : x.2 = 0) : x ∈ lowerSide n C := by
    refine mem_lowerSide_of_adj (x := (x.1, -1)) (hC _ (mem_lowerBox.2 ?_) rfl)
      (triangular_adj.2 ?_) (mem_lowerBox.2 ?_) <;> omega
  have hxT := mem_tower.1 h.left_mem.1
  have hxC : x ∈ symmetricLowerSide n C := by
    by_cases hxn : x.1 ≤ n
    · exact .inl (hbot (by omega) (by omega))
    · exact .inr (hbot (by simp only [columnReflection_apply]; omega)
        (by simp only [columnReflection_apply]; omega))
  -- The mirror image of a path from the mirror image of the lower side.
  have key {q r z : ℤ × ℤ} (hq : q ∈ symmetricLowerSide n C) (hqr : triangular.Adj q r)
      (hz : z ∈ towerTop n M) (h : Joined ((tower n M \ symmetricLowerSide n C) ∩ ω) r z) :
      ω ∈ arrival n M C ∪ {ω | ρ ⁻¹' ω ∈ arrival n M C} := by
    rcases hq with hq | hq
    · exact .inl ⟨q, hq, .inr ⟨r, hqr, z, hz, h⟩⟩
    · refine .inr ⟨ρ q, hq, .inr ⟨ρ r, ρ.map_adj_iff.2 hqr, ρ z,
        columnReflection_mem_towerTop.2 hz, Joined.map ρ h fun w ⟨⟨hw, hw'⟩, hwω⟩ ↦
          ⟨⟨columnReflection_mem_tower.2 hw, fun h ↦ hw' ?_⟩, ?_⟩⟩⟩
      · exact h.symm.imp (fun h ↦ hρ w ▸ h) id
      · simpa only [Set.mem_preimage, hρ] using hwω
  by_cases hyC : y ∈ symmetricLowerSide n C
  · rcases hyC with hyC | hyC
    · exact .inl ⟨y, hyC, .inl hy⟩
    · exact .inr ⟨ρ y, hyC, .inl (columnReflection_mem_towerTop.2 hy)⟩
  · obtain ⟨a, ⟨-, ha⟩, b, hab, hb⟩ := ConnectedIn.exists_last_exit h hxC hyC
    exact key ha (openGraph_adj.1 hab).1 hy (hb.mono subset_rfl fun z hz ↦
      ⟨⟨hz.1.1, hz.2⟩, hz.1.2⟩)

/-- An open crossing of the rhombus `[0, n]²` from left to right which starts at height at most `α`
and ends at height at most `β`. -/
def lowCrossing (n α β : ℤ) : Set (Set (ℤ × ℤ)) :=
  {ω | ∃ x y, (x.1 = 0 ∧ x.2 ≤ α) ∧ (y.1 = n ∧ y.2 ≤ β) ∧
    Joined (Set.Icc (0, 0) (n, n) ∩ ω) x y}

/-- Such a crossing which is joined to the upper boundary of the tower. -/
def attachedLow (n M α β : ℤ) : Set (Set (ℤ × ℤ)) :=
  {ω | ∃ x y z, (x.1 = 0 ∧ x.2 ≤ α) ∧ (y.1 = n ∧ y.2 ≤ β) ∧ z ∈ towerTop n M ∧
    Joined (Set.Icc (0, 0) (n, n) ∩ ω) x y ∧ Joined (tower n M ∩ ω) x z}

theorem box_subset_tower (hM : n ≤ M) : Set.Icc (0, 0) (n, n) ⊆ tower n M := fun x hx ↦ by
  have := mem_box.1 hx
  exact mem_tower.2 (by omega)

theorem dependsOn_lowCrossing (n α β : ℤ) :
    DependsOn (coordEvent (lowCrossing n α β)) (Set.Icc (0, 0) (n, n)) :=
  dependsOn_of_inter fun ω ↦ by simp only [lowCrossing, Set.mem_ofPred_eq, ← Set.inter_assoc,
    Set.inter_self]

theorem dependsOn_attachedLow (hM : n ≤ M) (α β : ℤ) :
    DependsOn (coordEvent (attachedLow n M α β)) (tower n M) :=
  dependsOn_of_inter fun ω ↦ by
    simp only [attachedLow, Set.mem_ofPred_eq, ← Set.inter_assoc, Set.inter_self,
      Set.inter_eq_left.2 (box_subset_tower hM)]

/-- If the lower cluster is `C`, then a path which arrives at `lowerSide n C` arrives at the lowest
crossing. -/
theorem attachedLow_of_arrival {α β : ℤ} (hn : 0 < n) (hM : n ≤ M)
    (hC : ∀ x ∈ lowerCluster n ω, x.2 ≠ n)
    (h₀ : ∃ s ≤ α, (0, s) ∈ lowerFront n (lowerCluster n ω))
    (h₁ : ∃ s ≤ β, (n, s) ∈ lowerFront n (lowerCluster n ω))
    (h : ω ∈ arrival n M (lowerCluster n ω)) : ω ∈ attachedLow n M α β := by
  set C := lowerCluster n ω with hCdef
  obtain ⟨s, hs, hsC⟩ := h₀
  obtain ⟨t, ht, htC⟩ := h₁
  obtain ⟨q, hq, hq'⟩ := h
  have htop {z : ℤ × ℤ} (hz : z ∈ lowerBox n) (hzn : z.2 = n) : z ∈ upperSide n C :=
    ⟨z, hzn, .refl ⟨hz, fun h ↦ hC z h hzn⟩⟩
  have hqS := mem_lowerBox.1 hq.1
  -- It suffices to show that the path arrives at the front.
  suffices hqT : q ∈ upperSide n C ∧ ∃ z ∈ towerTop n M, Joined (tower n M ∩ ω) q z by
    obtain ⟨hqT, z, hz, hqz⟩ := hqT
    exact ⟨(0, s), (n, t), z, ⟨rfl, hs⟩, ⟨rfl, ht⟩, hz, joined_lowerFront hn hC hsC htC,
      ((joined_lowerFront hn hC hsC (hq.2 hqT)).mono subset_rfl
        (Set.inter_subset_inter_left _ (box_subset_tower hM))).trans hqz⟩
  have hqω (hqT : q ∈ upperSide n C) : q ∈ tower n M ∩ ω :=
    Set.inter_subset_inter_left _ (box_subset_tower hM) (mem_of_mem_lowerFront (hq.2 hqT))
  rcases hq' with hq' | ⟨r, hqr, z, hz, hrz⟩
  · have hqT : q ∈ upperSide n C := htop hq.1 (by
      simp only [towerTop, Set.mem_ofPred_eq] at hq'; omega)
    exact ⟨hqT, q, hq', .refl (hqω hqT)⟩
  · obtain ⟨⟨hrR, hrC⟩, hrω⟩ := hrz.left_mem
    have hrR := mem_tower.1 hrR
    have hqr' := triangular_adj.1 hqr
    have hqT : q ∈ upperSide n C := by
      by_cases hr₁ : r.1 ≤ n
      · by_cases hr₂ : r.2 ≤ n
        · exact mem_upperSide_of_notMem_lowerSide (mem_lowerBox.2 (by omega))
            (fun h ↦ hrC (.inl h)) hqr hq.1
        · exact htop hq.1 (by omega)
      · -- The mirror image of `r` is a neighbour of `q`, too.
        refine mem_upperSide_of_notMem_lowerSide (x := columnReflection n r) (mem_lowerBox.2 ?_)
          (fun h ↦ hrC (.inr h)) (triangular_adj.2 ?_) hq.1 <;>
        simp only [columnReflection_apply] <;> omega
    exact ⟨hqT, z, hz, (Joined.of_adj hqr (hqω hqT) ⟨hrz.left_mem.1.1, hrω⟩).trans
      (hrz.mono subset_rfl fun w hw ↦ ⟨hw.1.1, hw.2⟩)⟩

/-- **The Russo–Seymour–Welsh lemma.** A crossing of the rhombus `[0, n]²` with low ends is joined
to the upper boundary of the tower of height `M` with a probability which is at least half the
product of the probabilities that there is such a crossing and that the tower is climbed. -/
theorem le_measureReal_attached (hn : 0 < n) (hM : n ≤ M) (α β : ℤ) (p : I) :
    setBer(Set.univ, p).real (lowCrossing n α β) * setBer(Set.univ, p).real (climb n M) ≤
      2 * setBer(Set.univ, p).real (attachedLow n M α β) := by
  classical
  set P := setBer((Set.univ : Set (ℤ × ℤ)), p) with hP
  let K (C : Set (ℤ × ℤ)) : Set (Set (ℤ × ℤ)) := {ω | lowerCluster n ω = C}
  have hfin : (lowerBox n).Finite := finite_box _ _
  let 𝒞 : Finset (Set (ℤ × ℤ)) := hfin.finite_subsets.toFinset.filter fun C ↦
    (∀ x ∈ lowerBox n, x.2 = -1 → x ∈ C) ∧ (∀ x ∈ C, x.2 ≠ n) ∧
      (∃ s ≤ α, (0, s) ∈ lowerFront n C) ∧ ∃ s ≤ β, (n, s) ∈ lowerFront n C
  have h𝒞 {C : Set (ℤ × ℤ)} (hC : C ∈ 𝒞) := (Finset.mem_filter.1 hC).2
  have hKf (C : Set (ℤ × ℤ)) : (lowerSide n C).Finite := hfin.subset fun _ h ↦ h.1
  have hKm (C : Set (ℤ × ℤ)) : MeasurableSet (K C) :=
    measurableSet_of_finite (hKf C) (dependsOn_lowerCluster_eq n C)
  have hAf (C : Set (ℤ × ℤ)) : (tower n M \ symmetricLowerSide n C).Finite :=
    (finite_tower n M).subset Set.sdiff_subset
  have hAm (C : Set (ℤ × ℤ)) : MeasurableSet (arrival n M C) :=
    measurableSet_of_finite (hAf C) (dependsOn_arrival n M C)
  -- The two events are independent.
  have hKA (C : Set (ℤ × ℤ)) :
      P.real (K C ∩ arrival n M C) = P.real (K C) * P.real (arrival n M C) :=
    measureReal_inter_of_disjoint (hKf C) (hAf C) (dependsOn_lowerCluster_eq n C)
      (dependsOn_arrival n M C) (Set.disjoint_left.2 fun x hx hx' ↦ hx'.2 (.inl hx))
  -- By symmetry, a path arrives from above with probability at least one half.
  have hA {C : Set (ℤ × ℤ)} (hC : C ∈ 𝒞) :
      P.real (climb n M) ≤ 2 * P.real (arrival n M C) := by
    refine (measureReal_mono (μ := P) (climb_subset_arrival hn.le (h𝒞 hC).1)).trans
      ((measureReal_union_le _ _).trans_eq ?_)
    rw [measureReal_preimage _ (hAm C), two_mul]
  have hcover : lowCrossing n α β ⊆ ⋃ C ∈ 𝒞, K C := by
    rintro ω ⟨x, y, ⟨hx, hxα⟩, ⟨hy, hyβ⟩, h⟩
    obtain ⟨h₁, ⟨s, hs, hs'⟩, t, ht, ht'⟩ := exists_mem_lowerFront hx hy h
    refine Set.mem_biUnion (x := lowerCluster n ω) (Finset.mem_coe.2 (Finset.mem_filter.2
      ⟨?_, fun x hx hx' ↦ mem_lowerCluster hx hx', h₁, ⟨s, hs.trans hxα, hs'⟩,
        t, ht.trans hyβ, ht'⟩)) rfl
    simpa using lowerCluster_subset
  have hsub : ⋃ C ∈ 𝒞, K C ∩ arrival n M C ⊆ attachedLow n M α β := by
    refine Set.iUnion₂_subset fun C hC ω ⟨hK, hA⟩ ↦ ?_
    obtain rfl : lowerCluster n ω = C := hK
    exact attachedLow_of_arrival hn hM (h𝒞 hC).2.1 (h𝒞 hC).2.2.1 (h𝒞 hC).2.2.2 hA
  have hdisj : (𝒞 : Set (Set (ℤ × ℤ))).PairwiseDisjoint K := fun C _ C' _ hne ↦
    Set.disjoint_left.2 fun ω h h' ↦ hne ((show _ = _ from h).symm.trans h')
  calc P.real (lowCrossing n α β) * P.real (climb n M)
      ≤ (∑ C ∈ 𝒞, P.real (K C)) * P.real (climb n M) :=
        mul_le_mul_of_nonneg_right ((measureReal_mono hcover (measure_ne_top _ _)).trans
          (measureReal_biUnion_finset_le _ _)) measureReal_nonneg
    _ ≤ ∑ C ∈ 𝒞, 2 * P.real (K C ∩ arrival n M C) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun C hC ↦ ?_
        rw [hKA]
        linarith [mul_le_mul_of_nonneg_left (hA hC) (measureReal_nonneg (μ := P) (s := K C))]
    _ = 2 * P.real (⋃ C ∈ 𝒞, K C ∩ arrival n M C) := by
        rw [← Finset.mul_sum, measureReal_biUnion_finset (hdisj.mono fun C ↦ Set.inter_subset_left)
          fun C _ ↦ (hKm C).inter (hAm C)]
    _ ≤ 2 * P.real (attachedLow n M α β) :=
        mul_le_mul_of_nonneg_left (measureReal_mono hsub) zero_le_two

/-! ## Two crossings which meet -/

section Meeting

variable {S : Set (ℤ × ℤ)} {X Y z Z : ℤ × ℤ} {w lo hi : ℤ}

/-- Two paths in a slab which start on its left side meet if the lower one ends at the top and the
upper one ends at the bottom. -/
theorem joined_of_interlaced (hS : ∀ v ∈ S, (0 ≤ v.1 ∧ v.1 ≤ w) ∧ lo ≤ v.2 ∧ v.2 ≤ hi)
    (hx : x.1 = 0) (hX : X.1 = 0) (hxX : x.2 < X.2) (h : Joined S x z) (h' : Joined S X Z)
    (hz : ∀ t, z.2 < t → (z.1, t) ∉ S) (hZ : ∀ t, t < Z.2 → (Z.1, t) ∉ S) : Joined S x X := by
  by_contra hne
  have hxS := hS _ h.left_mem
  have hXS := hS _ h'.left_mem
  have hzS := hS _ h.right_mem
  have hZS := hS _ h'.right_mem
  let P : Set (ℤ × ℤ) := {v | Joined S X v ∨ v = (-1, X.2) ∨ (v.1 = Z.1 ∧ v.2 < Z.2) ∨
    (Z.1 ≤ v.1 ∧ v.2 = lo - 1)}
  let Q : Set (ℤ × ℤ) := {v | Joined S x v ∨ (v.1 = -1 ∧ v.2 ≤ x.2) ∨ (v.1 = z.1 ∧ z.2 < v.2)}
  have hsub {T : Set (ℤ × ℤ)} {u v : ℤ × ℤ} (h : Joined S u v) (hT : ∀ v, Joined S u v → v ∈ T) :
      Joined (Set.Icc (-1, lo - 1) (w, hi) ∩ T) u v :=
    (h.symm.of_forall fun a ha ↦ And.intro
      (mem_box.2 (by have := hS _ ha.left_mem; omega)) (hT a ha.symm)).symm
  have hP : P ∈ crossingH (-1, lo - 1) (w, hi) := by
    have h₁ : Joined (Set.Icc (-1, lo - 1) (w, hi) ∩ P) X Z := hsub h' fun v hv ↦ .inl hv
    have h₂ : Joined (Set.Icc (-1, lo - 1) (w, hi) ∩ P) (Z.1, lo - 1) (Z.1, Z.2) :=
      Joined.column (fun t ht ht' ↦ ⟨mem_box.2 (by simp only; omega), by
        rcases ht'.lt_or_eq with ht' | rfl
        · exact .inr (.inr (.inl ⟨rfl, ht'⟩))
        · exact .inl h'⟩) (by omega)
    have h₃ : Joined (Set.Icc (-1, lo - 1) (w, hi) ∩ P) (Z.1, lo - 1) (w, lo - 1) :=
      Joined.row (fun t ht ht' ↦ ⟨mem_box.2 (by simp only; omega),
        .inr (.inr (.inr ⟨ht, rfl⟩))⟩) (by omega)
    have h₄ : (-1, X.2) ∈ Set.Icc (-1, lo - 1) (w, hi) ∩ P :=
      ⟨mem_box.2 (by simp only; omega), .inr (.inl rfl)⟩
    exact ⟨(-1, X.2), (w, lo - 1), rfl, rfl, (((Joined.step h₄ h₁.left_mem
      (by simp only; omega) rfl).trans h₁).trans h₂.symm).trans h₃⟩
  have hQ : Q ∈ crossingV (-1, lo - 1) (w, hi) := by
    have h₁ : Joined (Set.Icc (-1, lo - 1) (w, hi) ∩ Q) x z := hsub h fun v hv ↦ .inl hv
    have h₂ : Joined (Set.Icc (-1, lo - 1) (w, hi) ∩ Q) (-1, lo - 1) (-1, x.2) :=
      Joined.column (fun t ht ht' ↦ ⟨mem_box.2 (by simp only; omega), .inr (.inl ⟨rfl, ht'⟩)⟩)
        (by omega)
    have h₃ : Joined (Set.Icc (-1, lo - 1) (w, hi) ∩ Q) (z.1, z.2) (z.1, hi) :=
      Joined.column (fun t ht ht' ↦ ⟨mem_box.2 (by simp only; omega), by
        rcases ht.lt_or_eq with ht | rfl
        · exact .inr (.inr ⟨rfl, ht⟩)
        · exact .inl h⟩) (by omega)
    exact ⟨(-1, lo - 1), (z.1, hi), rfl, rfl, ((h₂.trans (Joined.step h₂.right_mem h₁.left_mem
      (by simp only; omega) rfl)).trans h₁).trans h₃⟩
  obtain ⟨⟨a, b⟩, hvP, hvQ⟩ := exists_mem_of_crossings hP hQ
  simp only [P, Q, Set.mem_ofPred_eq, Prod.mk.injEq] at hvP hvQ
  rcases hvP with hvP | hvP | hvP | hvP <;> rcases hvQ with hvQ | hvQ | hvQ
  · exact hne (hvQ.trans hvP.symm)
  · have := hS _ hvP.right_mem
    simp only at this; omega
  · obtain ⟨rfl, hvQ⟩ := hvQ
    exact hz _ hvQ hvP.right_mem
  · have := hS _ hvQ.right_mem
    simp only at this; omega
  · omega
  · omega
  · obtain ⟨rfl, hvP⟩ := hvP
    exact hZ _ hvP hvQ.right_mem
  · omega
  · refine hz Z.2 ?_ (by rw [← hvQ.1, hvP.1]; exact h'.right_mem)
    omega
  · have := hS _ hvQ.right_mem
    simp only at this; omega
  · omega
  · omega

/-- Two paths which cross a slab from left to right meet if their ends are in different orders. -/
theorem joined_of_reversed (hS : ∀ v ∈ S, (0 ≤ v.1 ∧ v.1 ≤ w) ∧ lo ≤ v.2 ∧ v.2 ≤ hi)
    (hx : x.1 = 0) (hX : X.1 = 0) (hy : y.1 = w) (hY : Y.1 = w) (hxX : X.2 < x.2) (hyY : y.2 < Y.2)
    (h : Joined S x y) (h' : Joined S X Y) : Joined S x X := by
  by_contra hne
  have hxS := hS _ h.left_mem
  have hXS := hS _ h'.left_mem
  have hyS := hS _ h.right_mem
  have hYS := hS _ h'.right_mem
  let P : Set (ℤ × ℤ) := {v | Joined S x v ∨ v = (-1, x.2) ∨ v = (w + 1, y.2)}
  let Q : Set (ℤ × ℤ) := {v | Joined S X v ∨ (v.1 = -1 ∧ v.2 ≤ X.2) ∨ (v.1 = w + 1 ∧ Y.2 ≤ v.2)}
  have hsub {T : Set (ℤ × ℤ)} {u v : ℤ × ℤ} (h : Joined S u v) (hT : ∀ v, Joined S u v → v ∈ T) :
      Joined (Set.Icc (-1, lo) (w + 1, hi) ∩ T) u v :=
    (h.symm.of_forall fun a ha ↦ And.intro
      (mem_box.2 (by have := hS _ ha.left_mem; omega)) (hT a ha.symm)).symm
  have hP : P ∈ crossingH (-1, lo) (w + 1, hi) := by
    have h₁ : Joined (Set.Icc (-1, lo) (w + 1, hi) ∩ P) x y := hsub h fun v hv ↦ .inl hv
    have h₂ : (-1, x.2) ∈ Set.Icc (-1, lo) (w + 1, hi) ∩ P :=
      ⟨mem_box.2 (by simp only; omega), .inr (.inl rfl)⟩
    have h₃ : (w + 1, y.2) ∈ Set.Icc (-1, lo) (w + 1, hi) ∩ P :=
      ⟨mem_box.2 (by simp only; omega), .inr (.inr rfl)⟩
    exact ⟨(-1, x.2), (w + 1, y.2), rfl, rfl, ((Joined.step h₂ h₁.left_mem
      (by simp only; omega) rfl).trans h₁).trans (Joined.step h₁.right_mem h₃
        (by simp only; omega) rfl)⟩
  have hQ : Q ∈ crossingV (-1, lo) (w + 1, hi) := by
    have h₁ : Joined (Set.Icc (-1, lo) (w + 1, hi) ∩ Q) X Y := hsub h' fun v hv ↦ .inl hv
    have h₂ : Joined (Set.Icc (-1, lo) (w + 1, hi) ∩ Q) (-1, lo) (-1, X.2) :=
      Joined.column (fun t ht ht' ↦ ⟨mem_box.2 (by simp only; omega), .inr (.inl ⟨rfl, ht'⟩)⟩)
        (by omega)
    have h₃ : Joined (Set.Icc (-1, lo) (w + 1, hi) ∩ Q) (w + 1, Y.2) (w + 1, hi) :=
      Joined.column (fun t ht ht' ↦ ⟨mem_box.2 (by simp only; omega), .inr (.inr ⟨rfl, ht⟩)⟩)
        (by omega)
    exact ⟨(-1, lo), (w + 1, hi), rfl, rfl, ((h₂.trans (Joined.step h₂.right_mem h₁.left_mem
      (by simp only; omega) rfl)).trans h₁).trans ((Joined.step h₁.right_mem h₃.left_mem
        (by simp only; omega) rfl).trans h₃)⟩
  obtain ⟨⟨a, b⟩, hvP, hvQ⟩ := exists_mem_of_crossings hP hQ
  simp only [P, Q, Set.mem_ofPred_eq, Prod.mk.injEq] at hvP hvQ
  rcases hvP with hvP | hvP
  · rcases hvQ with hvQ | hvQ
    · exact hne (hvP.trans hvQ.symm)
    · have := hS _ hvP.right_mem
      simp only at this; omega
  · rcases hvQ with hvQ | hvQ
    · have := hS _ hvQ.right_mem
      simp only at this; omega
    · omega

end Meeting

/-! ## Higher towers -/

theorem isUpperSet_attachedLow (n M α β : ℤ) : IsUpperSet (attachedLow n M α β) :=
  fun _ _ h ⟨x, y, z, hx, hy, hz, hxy, hxz⟩ ↦ ⟨x, y, z, hx, hy, hz,
    hxy.mono subset_rfl (Set.inter_subset_inter_right _ h),
    hxz.mono subset_rfl (Set.inter_subset_inter_right _ h)⟩

/-- A crossing of the rhombus with a low end which is joined to the top of the tower meets a mirror
image of such a crossing. -/
theorem climb_of_attachedLow {m α β : ℤ} (hM : 2 * m ≤ M)
    (hαβ : 2 * α ≤ m ∨ 2 * β ≤ 3 * m) (h₁ : ω ∈ attachedLow (2 * m) M α β)
    (h₂ : verticalReflection m ⁻¹' ω ∈ attachedLow (2 * m) M α β) :
    translation (0, m - M) ⁻¹' ω ∈ climb (2 * m) (2 * M - m) := by
  obtain ⟨x, y, z, ⟨hx, hxα⟩, ⟨hy, hyβ⟩, hz, hxy, hxz⟩ := h₁
  obtain ⟨x', y', z', ⟨hx', hxα'⟩, ⟨hy', hyβ'⟩, hz', hxy', hxz'⟩ := h₂
  set κ := verticalReflection m
  -- The union of the tower and its mirror image.
  let U : Set (ℤ × ℤ) := {v | (0 ≤ v.1 ∧ v.1 ≤ 4 * m) ∧
    (m - M ≤ v.2 ∧ v.1 - m - M ≤ v.2) ∧ v.2 ≤ M + v.1 ∧ v.2 ≤ M + 2 * m}
  let V : Set (ℤ × ℤ) := {v | (0 ≤ v.1 ∧ v.1 ≤ 2 * m) ∧ -m ≤ v.2 ∧ v.2 ≤ 3 * m}
  simp only [towerTop, Set.mem_ofPred_eq] at hz hz'
  have hxS := mem_box.1 hxy.left_mem.1
  have hyS := mem_box.1 hxy.right_mem.1
  have hxS' := mem_box.1 hxy'.left_mem.1
  have hyS' := mem_box.1 hxy'.right_mem.1
  have hzU := mem_tower.1 hxz.right_mem.1
  have hzU' := mem_tower.1 hxz'.right_mem.1
  have hVU : V ∩ U ∩ ω ⊆ U ∩ ω := fun v hv ↦ ⟨hv.1.2, hv.2⟩
  have hxyU : Joined (V ∩ U ∩ ω) x y := hxy.mono subset_rfl fun v hv ↦ by
    have := mem_box.1 hv.1
    exact ⟨⟨by simp only [V, Set.mem_ofPred_eq]; omega,
      by simp only [U, Set.mem_ofPred_eq]; omega⟩, hv.2⟩
  have hxyU' : Joined (V ∩ U ∩ ω) (κ x') (κ y') := hxy'.map κ fun v hv ↦ by
    have := mem_box.1 hv.1
    exact ⟨⟨by simp only [V, κ, verticalReflection_apply, Set.mem_ofPred_eq]; omega,
      by simp only [U, κ, verticalReflection_apply, Set.mem_ofPred_eq]; omega⟩, hv.2⟩
  have hxzU : Joined (U ∩ ω) x z := hxz.mono subset_rfl fun v hv ↦ by
    have := mem_tower.1 hv.1
    exact ⟨by simp only [U, Set.mem_ofPred_eq]; omega, hv.2⟩
  have hxzU' : Joined (U ∩ ω) (κ x') (κ z') := hxz'.map κ fun v hv ↦ by
    have := mem_tower.1 hv.1
    exact ⟨by simp only [U, κ, verticalReflection_apply, Set.mem_ofPred_eq]; omega, hv.2⟩
  -- The two crossings meet.
  have key : Joined (U ∩ ω) x (κ x') := by
    have hκx : κ x' = (0, m - x'.2) := by simp [κ, hx']; ring
    have hκy : κ y' = (2 * m, 3 * m - y'.2) := by simp [κ, hy']; ring
    rw [hκx] at hxzU' hxyU' ⊢
    rw [hκy] at hxyU'
    rcases lt_trichotomy x.2 (m - x'.2) with h | h | h
    · refine joined_of_interlaced (w := 4 * m) (lo := m - M) (hi := M + 2 * m) (fun v hv ↦ ?_) hx
        rfl h hxzU hxzU' (fun t ht h ↦ ?_) fun t ht h ↦ ?_
      · have := hv.1
        simp only [U, Set.mem_ofPred_eq] at this; omega
      · have := h.1
        simp only [U, Set.mem_ofPred_eq] at this; omega
      · have := h.1
        simp only [U, κ, verticalReflection_apply, Set.mem_ofPred_eq] at this ht; omega
    · rw [← h, ← hx]
      exact .refl hxzU.left_mem
    · rcases (show y.2 ≤ 3 * m - y'.2 by omega).lt_or_eq with h' | h'
      · refine (joined_of_reversed (w := 2 * m) (lo := -m) (hi := 3 * m) (fun v hv ↦ ?_) hx rfl hy
          rfl h h' hxyU hxyU').mono subset_rfl hVU
        have := hv.1.1
        simpa only [V, Set.mem_ofPred_eq] using this
      · rw [← h', ← hy] at hxyU'
        exact (hxyU.trans hxyU'.symm).mono subset_rfl hVU
  have h := (hxzU'.symm.trans key.symm).trans hxzU
  refine ⟨_, _, ?_, ?_, Joined.map (translation (0, M - m)) h fun v ⟨hv, hvω⟩ ↦ ⟨?_, ?_⟩⟩
  · simp only [κ, verticalReflection_apply, translation_apply]; omega
  · simp only [towerTop, translation_apply, Set.mem_ofPred_eq]; omega
  · simp only [U, Set.mem_ofPred_eq] at hv
    simp only [mem_tower, translation_apply]; omega
  · have : translation (0, m - M) (translation (0, M - m) v) = v :=
      Prod.ext (by simp) (by simp only [translation_apply]; ring)
    rwa [Set.mem_preimage, this]

/-- A crossing of a rhombus has a low left end, or a low right end, or its image under the point
reflection of the rhombus has a low left end. -/
theorem quarter_le_lowCrossing {m : ℤ} (hm : 0 < m) (hp : (p : ℝ) = 1 / 2) : ∃ α β : ℤ,
    (2 * α ≤ m ∨ 2 * β ≤ 3 * m) ∧ 1 / 4 ≤ setBer(Set.univ, p).real (lowCrossing (2 * m) α β) := by
  set P := setBer((Set.univ : Set (ℤ × ℤ)), p)
  have hm₁ (α β : ℤ) : MeasurableSet (lowCrossing (2 * m) α β) :=
    measurableSet_of_finite (finite_box _ _) (dependsOn_lowCrossing _ α β)
  have h : crossingH (0, 0) (2 * m, 2 * m) ⊆ lowCrossing (2 * m) (2 * m) (3 * m / 2) ∪
      {ω | pointReflection (2 * m, 2 * m) ⁻¹' ω ∈ lowCrossing (2 * m) (m / 2) (2 * m)} := by
    rintro ω ⟨x, y, hx, hy, h⟩
    have hxS := mem_box.1 h.left_mem.1
    have hyS := mem_box.1 h.right_mem.1
    by_cases hy' : y.2 ≤ 3 * m / 2
    · exact .inl ⟨x, y, ⟨hx, by omega⟩, ⟨hy, hy'⟩, h⟩
    · refine .inr ⟨_, _, ⟨?_, ?_⟩, ⟨?_, ?_⟩, Joined.map
        (pointReflection (2 * m, 2 * m)) h.symm fun v hv ↦ ⟨mem_box.2 ?_, by simpa using hv.2⟩⟩
      · simp [hy]
      · simp only [pointReflection_apply]; omega
      · simp [hx]
      · simp only [pointReflection_apply]; omega
      · have := mem_box.1 hv.1
        simp only [pointReflection_apply]; omega
  have h' := (measureReal_mono (μ := P) h).trans (measureReal_union_le _ _)
  rw [measureReal_crossingH_rhombus hp (by omega), measureReal_preimage _ (hm₁ _ _)] at h'
  change _ ≤ P.real _ + P.real _ at h'
  by_cases h₁ : 1 / 4 ≤ P.real (lowCrossing (2 * m) (2 * m) (3 * m / 2))
  · exact ⟨_, _, .inr (by omega), h₁⟩
  · exact ⟨m / 2, 2 * m, .inl (by omega), by linarith⟩

/-- Let `p = 1 / 2` and `M ≥ 2 m`. If the tower of height `M` over the rhombus `[0, 2 m]²` is
climbed with probability `q`, then the tower of height `2 M - m` is climbed with probability at
least `(q / 8) ^ 2`. -/
theorem sq_le_measureReal_climb {m : ℤ} (hm : 0 < m) (hM : 2 * m ≤ M) (hp : (p : ℝ) = 1 / 2) :
    (setBer(Set.univ, p).real (climb (2 * m) M) / 8) ^ 2 ≤
      setBer(Set.univ, p).real (climb (2 * m) (2 * M - m)) := by
  set P := setBer((Set.univ : Set (ℤ × ℤ)), p)
  obtain ⟨α, β, hαβ, h⟩ := quarter_le_lowCrossing hm hp
  have hAm : MeasurableSet (attachedLow (2 * m) M α β) :=
    measurableSet_of_finite (finite_tower _ _) (dependsOn_attachedLow hM α β)
  have hA := le_measureReal_attached (by omega) hM α β p
  have h₁ : P.real (climb (2 * m) M) / 8 ≤ P.real (attachedLow (2 * m) M α β) := by
    have := mul_le_mul_of_nonneg_right h (measureReal_nonneg (μ := P) (s := climb (2 * m) M))
    linarith
  calc (P.real (climb (2 * m) M) / 8) ^ 2 ≤ P.real (attachedLow (2 * m) M α β) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h₁ 2
    _ = P.real (attachedLow (2 * m) M α β) *
          P.real {ω | verticalReflection m ⁻¹' ω ∈ attachedLow (2 * m) M α β} := by
        rw [measureReal_preimage _ hAm, sq]
    _ ≤ P.real (attachedLow (2 * m) M α β ∩
          {ω | verticalReflection m ⁻¹' ω ∈ attachedLow (2 * m) M α β}) :=
        harris_fkg hAm (measurableSet_preimage _ hAm) (isUpperSet_attachedLow _ _ _ _)
          (fun _ _ h h' ↦ isUpperSet_attachedLow _ _ _ _ (Set.preimage_mono h) h') p
    _ ≤ P.real {ω | translation (0, m - M) ⁻¹' ω ∈ climb (2 * m) (2 * M - m)} :=
        measureReal_mono fun ω h ↦ climb_of_attachedLow hM hαβ h.1 h.2
    _ = _ := measureReal_preimage _ (measurableSet_climb _ _)

/-! ## Long parallelograms -/

/-- A path in a vertical strip contains a crossing of each parallelogram in the strip between its
ends. -/
theorem crossingV_of_joined {S : Set (ℤ × ℤ)} {a₀ b₀ a₁ b₁ : ℤ} (hS : ∀ v ∈ S, a₀ ≤ v.1 ∧ v.1 ≤ a₁)
    (hx : x.2 ≤ b₀) (hb : b₀ ≤ b₁) (hy : b₁ ≤ y.2) (h : Joined (S ∩ ω) x y) :
    ω ∈ crossingV (a₀, b₀) (a₁, b₁) := by
  obtain ⟨z, z', hz, hz', h'⟩ := Joined.exists_slab h (φ := Prod.snd) (fun _ _ ↦ snd_le_of_adj) hx
    hb hy
  exact ⟨z, z', hz, hz', h'.mono subset_rfl fun v ⟨hv, hv'⟩ ↦
    ⟨mem_box.2 (by have := hS v hv.1; simp only [Set.mem_ofPred_eq] at hv'; omega), hv.2⟩⟩

/-- **The Russo–Seymour–Welsh theorem** for critical site percolation on the triangular lattice:
parallelograms of a fixed shape are crossed in the long direction with a probability which is
bounded from below. -/
theorem russo_seymour_welsh_triangular (K : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ (p : I), (p : ℝ) = 1 / 2 →
    ∀ m : ℤ, 0 < m → c ≤ setBer(Set.univ, p).real (crossingV (0, 0) (4 * m, K * m)) := by
  have key (j : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ (p : I), (p : ℝ) = 1 / 2 → ∀ m : ℤ, 0 < m →
      c ≤ setBer(Set.univ, p).real (climb (2 * m) ((2 ^ j + 1) * m)) := by
    induction j with
    | zero =>
      refine ⟨1 / 2, by norm_num, fun p hp m hm ↦ ?_⟩
      have h := measureReal_crossingH_rhombus hp (n := 2 * (2 * m)) (by omega)
      rw [← measureReal_crossingV (u := (0, 0)) (v := (2 * (2 * m), 2 * (2 * m)))] at h
      rw [show ((2 : ℤ) ^ 0 + 1) * m = 2 * m by ring, ← h]
      exact measureReal_mono (crossingV_subset_climb (by omega))
    | succ j ih =>
      obtain ⟨c, hc, h⟩ := ih
      refine ⟨(c / 8) ^ 2, by positivity, fun p hp m hm ↦ ?_⟩
      have h₂ : (1 : ℤ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      have := sq_le_measureReal_climb (M := (2 ^ j + 1) * m) hm (by nlinarith) hp
      rw [show 2 * ((2 ^ j + 1) * m) - m = (2 ^ (j + 1) + 1) * m by ring] at this
      exact (pow_le_pow_left₀ (by positivity) (by linarith [h p hp m hm]) 2).trans this
  obtain ⟨c, hc, h⟩ := key K
  refine ⟨c, hc, fun p hp m hm ↦ (h p hp m hm).trans ?_⟩
  rw [← measureReal_crossingV_translation (0, 0) (4 * m, K * m) (0, 2 * m)]
  refine measureReal_mono fun ω ⟨x, y, hx, hy, hxy⟩ ↦ ?_
  have hxS := mem_tower.1 hxy.left_mem.1
  have hyS := mem_tower.1 hxy.right_mem.1
  have hK : (K : ℤ) + 1 ≤ 2 ^ K := by exact_mod_cast Nat.lt_two_pow_self (n := K)
  have hK' : K * m + 2 * m ≤ (2 ^ K + 1) * m := by nlinarith
  simp only [towerTop, Set.mem_ofPred_eq] at hy
  simp only [translation_apply, zero_add, add_zero]
  exact crossingV_of_joined (S := tower (2 * m) ((2 ^ K + 1) * m))
    (fun v hv ↦ by have := mem_tower.1 hv; omega) (by omega) (by
      have : 0 ≤ K * m := by positivity
      omega) (by omega) hxy

end TruthMines.Core.Probability.StatMech.TriangularLattice
