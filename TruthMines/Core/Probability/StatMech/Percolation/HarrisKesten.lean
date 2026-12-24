module

public import TruthMines.Core.Probability.StatMech.Percolation.PhaseTransition
public import TruthMines.Core.Probability.StatMech.Percolation.Uniqueness

/-!
# The Harris–Kesten theorem

The critical probability of bond percolation on `ℤ²` is `1 / 2` (`latticeCriticalProbability_two`),
and there is no percolation at the critical point (`theta_integerLattice_two_eq_zero_iff`).

The proof uses the uniqueness of the infinite cluster instead of the Russo–Seymour–Welsh theorem.
Suppose that `θ(p) > 0`. Then the rectangles `[0, 2 n + 1] × [0, 2 n]` are crossed with probability
tending to `1` (`tendsto_measureReal_crossing`). This part does not need independent edges, and it
is also used for the random-cluster model (`tendsto_measureReal_crossing_of_invariant`):

* a large box around the center meets the infinite cluster with probability close to `1`, so it is
  connected to the boundary of a much larger square. By symmetry and the square-root trick, it is
  connected to any given side of this square with probability close to `1`;
* the rectangle is the union of a square and its translate by one unit. So the central box is
  connected to the left side and to the right side of the rectangle inside the rectangle;
* by uniqueness, these two connections are joined to each other inside the square.

But for `p ≤ 1 / 2` the crossing probability is at most `1 / 2` by planar duality.

References: T. E. Harris, *Proc. Cambridge Philos. Soc.* 56 (1960) 13–20; H. Kesten, *Comm. Math.
Phys.* 74 (1980) 41–59; G. Grimmett, *Percolation*, 2nd ed., Section 11.3, for the argument of
Y. Zhang, which also deduces `θ(1 / 2) = 0` from uniqueness and the square-root trick.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open MeasureTheory ProbabilityTheory unitInterval Filter Topology

/-! ## Connections of a cube to the faces of a larger cube -/

section Cube

variable {ι : Type*} [Fintype ι] {μ : Measure (Set (Sym2 (ι → ℤ)))} [IsProbabilityMeasure μ]

/-- The cube `[-m, m]^d` is connected inside `[-n, n]^d` to the face `{x | x i = s n}`. -/
def faceEvent (m n : ℕ) (i : ι) (s : ℤˣ) : Set (Set (Sym2 (ι → ℤ))) :=
  {ω | ∃ x ∈ cube ι m, ∃ y, y i = (s : ℤ) * n ∧ ConnectedIn (integerLattice ι) ω (cube ι n) x y}

theorem isUpperSet_faceEvent (m n : ℕ) (i : ι) (s : ℤˣ) : IsUpperSet (faceEvent m n i s) :=
  fun _ _ h ⟨x, hx, y, hy, hxy⟩ ↦ ⟨x, hx, y, hy, hxy.mono h subset_rfl⟩

theorem measurableSet_faceEvent (m n : ℕ) (i : ι) (s : ℤˣ) :
    MeasurableSet (faceEvent m n i s) := by
  have : faceEvent m n i s = ⋃ x ∈ cube ι m, ⋃ y ∈ {y : ι → ℤ | y i = (s : ℤ) * n},
      {ω | ConnectedIn (integerLattice ι) ω (cube ι n) x y} := by
    ext; simp [faceEvent]
  rw [this]
  exact Finset.measurableSet_biUnion _ fun x _ ↦ .biUnion (Set.to_countable _) fun y _ ↦
    measurableSet_connectedIn _ _ _

/-- An infinite cluster which meets a cube reaches one of the faces of the next cube. -/
theorem exists_mem_faceEvent {m n : ℕ} (hmn : m ≤ n) {ω : Set (Sym2 (ι → ℤ))} {x : ι → ℤ}
    (hx : x ∈ cube ι m) (hinf : (cluster (integerLattice ι) ω x).Infinite) :
    ∃ i s, ω ∈ faceEvent m (n + 1) i s := by
  have hxn : x ∈ cube ι n := cube_mono hmn hx
  obtain ⟨a, ha, hxa⟩ := exists_mem_outerBoundary hxn hinf
  obtain ⟨han, b, hb, hba⟩ := mem_outerBoundary.1 ha
  have hconn : ConnectedIn (integerLattice ι) ω (cube ι (n + 1)) x a := by
    refine cluster_subset (S := {y | ConnectedIn (integerLattice ι) ω (cube ι (n + 1)) x y})
      (.refl (cube_mono n.le_succ hxn)) (fun c _ hc z hcz ho ↦ hc.trans (.of_adj
        (openGraph_adj.2 ⟨hcz, ho.1⟩) hc.right_mem ?_)) hxa
    obtain ⟨-, v, hv, hvz⟩ := mem_edgesMeeting.1 ho.2
    rcases Sym2.mem_iff.1 hvz with rfl | rfl
    · exact mem_cube_succ_of_adj hcz hv
    · exact cube_mono n.le_succ hv
  obtain ⟨i, hi⟩ : ∃ i, (n : ℤ) < |a i| := by simpa using han
  have h₁ := mem_cube.1 (mem_cube_succ_of_adj hba hb) i
  push_cast at h₁
  have h₂ : |a i| = n + 1 := by omega
  rcases abs_choice (a i) with h | h
  · exact ⟨i, 1, x, hx, a, by push_cast; omega, hconn⟩
  · exact ⟨i, -1, x, hx, a, by push_cast; omega, hconn⟩

/-- By symmetry, all faces have the same probability. -/
theorem measureReal_faceEvent_le
    (hinv : ∀ (φ : integerLattice ι ≃g integerLattice ι) (A : Set (Set (Sym2 (ι → ℤ)))),
      MeasurableSet A → μ.real {ω | Sym2.map φ ⁻¹' ω ∈ A} = μ.real A)
    (m n : ℕ) (i j : ι) (s t : ℤˣ) :
    μ.real (faceEvent m n i s) ≤ μ.real (faceEvent m n j t) := by
  classical
  let φ := latticeSignedPerm (fun _ ↦ t * s) (Equiv.swap i j)
  have hφ {k : ℕ} (z : ι → ℤ) (hz : z ∈ (cube ι k : Set (ι → ℤ))) : φ z ∈ cube ι k :=
    mem_cube.2 fun l ↦ by
      rw [latticeSignedPerm_apply]
      rcases Int.units_eq_one_or (t * s) with h | h <;> simpa [h] using mem_cube.1 hz _
  rw [← hinv φ _ (measurableSet_faceEvent m n i s)]
  refine measureReal_mono ?_
  rintro ω ⟨x, hx, y, hy, hxy⟩
  refine ⟨φ x, hφ x hx, φ y, ?_, hxy.map φ hφ⟩
  rw [latticeSignedPerm_apply, Equiv.swap_apply_right, hy, ← mul_assoc, ← Units.val_mul, mul_assoc,
    Int.units_mul_self, mul_one]

/-- If there is an infinite cluster, then a large cube is likely to be connected to every face of
all larger cubes. -/
theorem exists_forall_faceEvent [Nonempty ι]
    (hinv : ∀ (φ : integerLattice ι ≃g integerLattice ι) (A : Set (Set (Sym2 (ι → ℤ)))),
      MeasurableSet A → μ.real {ω | Sym2.map φ ⁻¹' ω ∈ A} = μ.real A)
    (hfkg : ∀ A B : Set (Set (Sym2 (ι → ℤ))), MeasurableSet A → MeasurableSet B → IsUpperSet A →
      IsUpperSet B → μ.real A * μ.real B ≤ μ.real (A ∩ B))
    (hinf : ∀ᵐ ω ∂μ, ∃ y, (cluster (integerLattice ι) ω y).Infinite) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∀ n, m < n → ∀ (i : ι) (s : ℤˣ), μ.real (faceEvent m n i s)ᶜ ≤ ε := by
  classical
  let k := (Finset.univ : Finset (ι × ℤˣ)).card
  have hk : k ≠ 0 := (Finset.card_pos.2 Finset.univ_nonempty).ne'
  -- A large cube meets the infinite cluster.
  let A (m : ℕ) : Set (Set (Sym2 (ι → ℤ))) :=
    {ω | ∃ x ∈ cube ι m, (cluster (integerLattice ι) ω x).Infinite}
  have hAm (m : ℕ) : MeasurableSet (A m) := by
    have : A m = ⋃ x ∈ cube ι m, {ω | (cluster (integerLattice ι) ω x).Infinite} := by
      ext; simp [A]
    exact this ▸ Finset.measurableSet_biUnion _ fun x _ ↦ measurableSet_infinite_cluster x
  have hanti : Antitone fun m ↦ (A m)ᶜ := fun m n hmn ↦ Set.compl_subset_compl.2
    fun ω ⟨x, hx, hinf⟩ ↦ ⟨x, cube_mono hmn hx, hinf⟩
  have h0 : μ (⋂ m, (A m)ᶜ) = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hinf)
    rintro ⟨y, hy⟩
    obtain ⟨m, hm⟩ := exists_mem_cube y
    exact Set.mem_iInter.1 hω m ⟨y, hm, hy⟩
  have hlim := tendsto_measure_iInter_atTop (μ := μ) (fun m ↦ (hAm m).compl.nullMeasurableSet)
    hanti ⟨0, measure_ne_top _ _⟩
  rw [h0] at hlim
  obtain ⟨m, hm⟩ := (hlim.eventually_lt_const
    (ENNReal.ofReal_pos.2 (pow_pos hε k))).exists
  have hm : μ.real (A m)ᶜ ≤ ε ^ k := ENNReal.toReal_le_of_le_ofReal (by positivity) hm.le
  refine ⟨m, fun n hn i s ↦ ?_⟩
  obtain ⟨n, rfl⟩ : ∃ l, n = l + 1 := ⟨n - 1, by omega⟩
  -- The square-root trick for the faces.
  have h₁ : μ.real (faceEvent m (n + 1) i s)ᶜ ^ k ≤ ε ^ k := by
    calc μ.real (faceEvent m (n + 1) i s)ᶜ ^ k
        = ∏ _q : ι × ℤˣ, μ.real (faceEvent m (n + 1) i s)ᶜ := by rw [Finset.prod_const]
      _ ≤ ∏ q : ι × ℤˣ, μ.real (faceEvent m (n + 1) q.1 q.2)ᶜ := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) fun q _ ↦ ?_
          rw [probReal_compl_eq_one_sub (measurableSet_faceEvent _ _ _ _),
            probReal_compl_eq_one_sub (measurableSet_faceEvent _ _ _ _)]
          exact sub_le_sub_left (measureReal_faceEvent_le hinv _ _ _ _ _ _) 1
      _ ≤ μ.real (⋃ q ∈ (Finset.univ : Finset (ι × ℤˣ)), faceEvent m (n + 1) q.1 q.2)ᶜ :=
          prod_measureReal_compl_le_of_fkg hfkg _ (fun q ↦ measurableSet_faceEvent _ _ _ _)
            fun q ↦ isUpperSet_faceEvent _ _ _ _
      _ ≤ μ.real (A m)ᶜ := by
          refine measureReal_mono (Set.compl_subset_compl.2 fun ω ⟨x, hx, hinf⟩ ↦ ?_)
          obtain ⟨j, t, hj⟩ := exists_mem_faceEvent (by omega : m ≤ n) hx hinf
          exact Set.mem_biUnion (x := (j, t)) (Finset.mem_univ _) hj
      _ ≤ ε ^ k := hm
  exact (pow_le_pow_iff_left₀ measureReal_nonneg hε.le hk).1 h₁

/-- Two points of `[-m, m]^d` are connected to the complement of `[-n, n]^d`, but not to each other
inside `[-n, n]^d`. -/
def splitEvent (m n : ℕ) : Set (Set (Sym2 (ι → ℤ))) :=
  ⋃ x ∈ cube ι m, ⋃ y ∈ cube ι m,
    {ω | Escapes (integerLattice ι) ω Set.univ (cube ι n) x ∧
      Escapes (integerLattice ι) ω Set.univ (cube ι n) y ∧
      ¬ ConnectedIn (integerLattice ι) ω (cube ι n) x y}

private theorem measurableSet_split (n : ℕ) (x y : ι → ℤ) :
    MeasurableSet {ω | Escapes (integerLattice ι) ω Set.univ (cube ι n) x ∧
      Escapes (integerLattice ι) ω Set.univ (cube ι n) y ∧
      ¬ ConnectedIn (integerLattice ι) ω (cube ι n) x y} :=
  (measurableSet_escapes _ _ x).inter
    ((measurableSet_escapes _ _ y).inter (measurableSet_connectedIn _ x y).compl)

theorem measurableSet_splitEvent (m n : ℕ) : MeasurableSet (splitEvent (ι := ι) m n) :=
  Finset.measurableSet_biUnion _ fun x _ ↦ Finset.measurableSet_biUnion _ fun y _ ↦
    measurableSet_split n x y

/-- A finite cluster does not leave all cubes. -/
private theorem infinite_of_forall_escapes {ω : Set (Sym2 (ι → ℤ))} {x : ι → ℤ}
    (h : ∀ n, Escapes (integerLattice ι) ω Set.univ (cube ι n) x) :
    (cluster (integerLattice ι) ω x).Infinite := fun hfin ↦ by
  choose f hf using exists_mem_cube (ι := ι)
  obtain ⟨y, hy, hxy⟩ := h (hfin.toFinset.sup f)
  exact hy (cube_mono (Finset.le_sup (hfin.mem_toFinset.2 (mem_cluster_iff.2 hxy))) (hf y))

/-- By uniqueness, long connections from a fixed cube are likely to be joined to each other. -/
theorem tendsto_splitEvent (huniq : ∀ᵐ ω ∂μ, ∀ x y, (cluster (integerLattice ι) ω x).Infinite →
      (cluster (integerLattice ι) ω y).Infinite →
        cluster (integerLattice ι) ω x = cluster (integerLattice ι) ω y) (m : ℕ) :
    Tendsto (fun n ↦ μ.real (splitEvent (ι := ι) m n)) atTop (𝓝 0) := by
  let S (x y : ι → ℤ) (n : ℕ) : Set (Set (Sym2 (ι → ℤ))) :=
    {ω | Escapes (integerLattice ι) ω Set.univ (cube ι n) x ∧
      Escapes (integerLattice ι) ω Set.univ (cube ι n) y ∧
      ¬ ConnectedIn (integerLattice ι) ω (cube ι n) x y}
  have hS (x y : ι → ℤ) : Tendsto (fun n ↦ μ.real (S x y n)) atTop (𝓝 0) := by
    have hmeas (n : ℕ) : MeasurableSet (S x y n) := measurableSet_split n x y
    have hanti : Antitone (S x y) := fun k n hkn ω ⟨⟨a, ha, hxa⟩, ⟨b, hb, hyb⟩, hxy⟩ ↦
      ⟨⟨a, fun h ↦ ha (cube_mono hkn h), hxa⟩, ⟨b, fun h ↦ hb (cube_mono hkn h), hyb⟩,
        fun h ↦ hxy (h.mono subset_rfl (cube_mono hkn))⟩
    have h0 : μ (⋂ n, S x y n) = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 huniq)
      have hω := Set.mem_iInter.1 hω
      intro h
      have hxy := h x y (infinite_of_forall_escapes fun n ↦ (hω n).1)
        (infinite_of_forall_escapes fun n ↦ (hω n).2.1)
      obtain ⟨n, hn⟩ := exists_connectedIn_of_mem_cluster cube_mono
        (fun z _ ↦ exists_mem_cube z) (hxy ▸ self_mem_cluster ω y)
      exact (hω n).2.2 hn
    have := tendsto_measure_iInter_atTop (μ := μ) (fun n ↦ (hmeas n).nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
    rw [h0] at this
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp this
  have hsum : Tendsto (fun n ↦ ∑ x ∈ cube ι m, ∑ y ∈ cube ι m, μ.real (S x y n)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (cube ι m) fun x _ ↦ tendsto_finsetSum (cube ι m) fun y _ ↦ hS x y
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum
  exact (measureReal_biUnion_finset_le _ _).trans
    (Finset.sum_le_sum fun x _ ↦ measureReal_biUnion_finset_le _ _)

end Cube

/-! ## Crossings of rectangles in `ℤ²` -/

/-- The rectangle `[0, 2 n + 3] × [0, 2 n + 2]` is the union of two translates of the square
`[-n - 1, n + 1]²`. It is crossed if the central boxes are connected to its left and right sides and
if these connections are joined to each other. -/
private theorem compl_crossing_subset (m n : ℕ) :
    (crossing (2 * (n + 1) + 1) (2 * (n + 1)))ᶜ ⊆
      {ω | Sym2.map (latticeShift ![(n : ℤ) + 1, n + 1]) ⁻¹' ω ∈
        (faceEvent m (n + 1) (0 : Fin 2) (-1))ᶜ} ∪
      ({ω | Sym2.map (latticeShift ![(n : ℤ) + 2, n + 1]) ⁻¹' ω ∈
        (faceEvent m (n + 1) (0 : Fin 2) 1)ᶜ} ∪
      {ω | Sym2.map (latticeShift ![(n : ℤ) + 1, n + 1]) ⁻¹' ω ∈ splitEvent (m + 1) n}) := by
  intro ω hω
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_compl_iff, not_or, not_not] at h
  obtain ⟨⟨a, ha, y, hy, hay⟩, ⟨b, hb, z, hz, hbz⟩, hsplit⟩ := h
  set G := integerLattice (Fin 2)
  let τ := latticeShift ![(n : ℤ) + 1, n + 1]
  let e := latticeShift ![(1 : ℤ), 0]
  set η := Sym2.map τ ⁻¹' ω
  have hη : Sym2.map (latticeShift ![(n : ℤ) + 2, n + 1]) ⁻¹' ω = Sym2.map e ⁻¹' η := by
    have hv : ![(n : ℤ) + 2, n + 1] = ![(1 : ℤ), 0] + ![(n : ℤ) + 1, n + 1] := by
      ext i
      fin_cases i
      · simp; ring
      · simp
    ext q
    induction q
    simp only [η, τ, e, hv, Set.mem_preimage, Sym2.map_mk, latticeShift_apply, add_assoc]
  rw [hη] at hbz
  -- Both connections in the coordinates of the first square.
  let R : Set (Fin 2 → ℤ) := {v | -((n : ℤ) + 1) ≤ v 0 ∧ v 0 ≤ n + 2 ∧ |v 1| ≤ n + 1}
  have hcR : (cube (Fin 2) (n + 1) : Set (Fin 2 → ℤ)) ⊆ R := fun v hv ↦ by
    have h0 := abs_le.1 (mem_cube.1 hv 0)
    have h1 := mem_cube.1 hv 1
    push_cast at h0 h1
    exact ⟨by omega, by omega, h1⟩
  have hbz : ConnectedIn G η R (e b) (e z) := hbz.map e fun v hv ↦ by
    have h0 := abs_le.1 (mem_cube.1 hv 0)
    have h1 := mem_cube.1 hv 1
    push_cast at h0 h1
    refine ⟨?_, ?_, ?_⟩ <;> simp only [e, latticeShift_apply, Pi.add_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, add_zero] <;> omega
  have hay : ConnectedIn G η R a y := hay.mono subset_rfl hcR
  have hy0 : y 0 = -((n : ℤ) + 1) := by rw [hy]; push_cast; simp
  have hz0 : z 0 = (n : ℤ) + 1 := by rw [hz]; push_cast; simp
  -- They are joined to each other.
  have hab : ConnectedIn G η (cube (Fin 2) n) a (e b) := by
    by_contra hab
    refine hsplit (Set.mem_biUnion (x := a) (cube_mono m.le_succ ha)
      (Set.mem_biUnion (x := e b) ?_ ⟨⟨y, ?_, hay.mono subset_rfl (Set.subset_univ _)⟩,
        ⟨e z, ?_, hbz.mono subset_rfl (Set.subset_univ _)⟩, hab⟩))
    · refine mem_cube.2 fun i ↦ ?_
      have hbi := abs_le.1 (mem_cube.1 hb i)
      refine abs_le.2 ?_
      fin_cases i <;> simp [e] at hbi ⊢ <;> omega
    · intro h
      have := abs_le.1 (mem_cube.1 h 0)
      omega
    · intro h
      have := abs_le.1 (mem_cube.1 h 0)
      simp only [e, latticeShift_apply, Pi.add_apply, Matrix.cons_val_zero] at this
      omega
  have hyz : ConnectedIn G η R y (e z) :=
    hay.symm.trans ((hab.mono subset_rfl ((cube_mono n.le_succ).trans hcR)).trans hbz)
  have hfin := hyz.map (T := (rectangle (2 * (n + 1) + 1) (2 * (n + 1)) : Set (Fin 2 → ℤ))) τ
    fun v hv ↦ by
      have h1 := abs_le.1 hv.2.2
      have hv0 := hv.1
      have hv1 := hv.2.1
      have : τ v = ![v 0 + (n + 1), v 1 + (n + 1)] := by
        ext i; fin_cases i <;> simp [τ]
      rw [this, SetLike.mem_coe, mem_rectangle]
      push_cast
      omega
  refine hω ⟨y 1 + (n + 1), z 1 + (n + 1), ?_⟩
  have e₁ : τ y = ![0, y 1 + (n + 1)] := by
    ext i; fin_cases i <;> simp [τ, hy0]
  have e₂ : τ (e z) = ![((2 * (n + 1) + 1 : ℕ) : ℤ), z 1 + (n + 1)] := by
    ext i
    fin_cases i
    · change z 0 + 1 + ((n : ℤ) + 1) = ((2 * (n + 1) + 1 : ℕ) : ℤ)
      rw [hz0]
      push_cast
      ring
    · change z 1 + 0 + ((n : ℤ) + 1) = z 1 + (n + 1)
      rw [add_zero]
  rwa [e₁, e₂] at hfin

/-- Let the law of a random set of open edges of `ℤ²` be invariant under the automorphisms of `ℤ²`
and positively associated, and suppose that there is almost surely exactly one infinite cluster.
Then the crossing probabilities of the rectangles `[0, 2 n + 1] × [0, 2 n]` tend to `1`. -/
theorem tendsto_measureReal_crossing_of_invariant {μ : Measure (Set (Sym2 (Fin 2 → ℤ)))}
    [IsProbabilityMeasure μ] (hinv : ∀ (φ : integerLattice (Fin 2) ≃g integerLattice (Fin 2))
      (A : Set (Set (Sym2 (Fin 2 → ℤ)))), MeasurableSet A →
        μ.real {ω | Sym2.map φ ⁻¹' ω ∈ A} = μ.real A)
    (hfkg : ∀ A B : Set (Set (Sym2 (Fin 2 → ℤ))), MeasurableSet A → MeasurableSet B →
      IsUpperSet A → IsUpperSet B → μ.real A * μ.real B ≤ μ.real (A ∩ B))
    (hinf : ∀ᵐ ω ∂μ, ∃ y, (cluster (integerLattice (Fin 2)) ω y).Infinite)
    (huniq : ∀ᵐ ω ∂μ, ∀ x y, (cluster (integerLattice (Fin 2)) ω x).Infinite →
      (cluster (integerLattice (Fin 2)) ω y).Infinite →
        cluster (integerLattice (Fin 2)) ω x = cluster (integerLattice (Fin 2)) ω y) :
    Tendsto (fun n ↦ μ.real (crossing (2 * n + 1) (2 * n))) atTop (𝓝 1) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ .of_forall fun n ↦
    measureReal_le_one.trans_lt hc⟩
  obtain ⟨m, hm⟩ := exists_forall_faceEvent hinv hfkg hinf (ε := (1 - c) / 4) (by linarith)
  have hsplit := (tendsto_splitEvent huniq (m + 1)).eventually_lt_const
    (by linarith : (0 : ℝ) < (1 - c) / 4)
  filter_upwards [hsplit, eventually_ge_atTop m] with n hn hmn
  have h₁ : μ.real (crossing (2 * (n + 1) + 1) (2 * (n + 1)))ᶜ ≤ 3 * ((1 - c) / 4) := by
    refine (measureReal_mono (compl_crossing_subset m n)).trans
      ((measureReal_union_le _ _).trans ?_)
    refine (add_le_add_right (measureReal_union_le _ _) _).trans ?_
    rw [hinv _ _ (measurableSet_faceEvent _ _ _ _).compl,
      hinv _ _ (measurableSet_faceEvent _ _ _ _).compl, hinv _ _ (measurableSet_splitEvent _ _)]
    have := hm (n + 1) (by omega) 0 (-1)
    have := hm (n + 1) (by omega) 0 1
    linarith
  rw [probReal_compl_eq_one_sub (measurableSet_crossing _ _)] at h₁
  linarith

/-- If `θ(p) > 0`, then the crossing probabilities of the rectangles `[0, 2 n + 1] × [0, 2 n]` tend
to `1`. -/
theorem tendsto_measureReal_crossing {p : I} (h : 0 < theta (integerLattice (Fin 2)) 0 p) :
    Tendsto (fun n ↦ setBer((integerLattice (Fin 2)).edgeSet, p).real
      (crossing (2 * n + 1) (2 * n))) atTop (𝓝 1) :=
  tendsto_measureReal_crossing_of_invariant
    (fun φ _ hA ↦ congrArg ENNReal.toReal (setBernoulli_preimage_automorphism φ hA p))
    (fun _ _ hAm hBm hA hB ↦ harris_fkg hAm hBm hA hB p) (ae_exists_infinite_cluster h)
    (integerLattice_ae_cluster_eq_of_infinite p)

/-! ## The critical probability of `ℤ²` -/

/-- **Harris' theorem.** There is no percolation on `ℤ²` for `p ≤ 1 / 2`. -/
theorem theta_integerLattice_two_eq_zero {p : I} (hp : (p : ℝ) ≤ 1 / 2) :
    theta (integerLattice (Fin 2)) 0 p = 0 := by
  by_contra h
  have h := tendsto_measureReal_crossing (lt_of_le_of_ne measureReal_nonneg (Ne.symm h))
  obtain ⟨n, hn⟩ := (h.eventually_const_lt (by norm_num : (1 / 2 : ℝ) < 1)).exists
  let q : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have h₁ := measureReal_mono_parameter (dependsOn_crossing (2 * n + 1) (2 * n))
    (edgesMeeting_subset _) (isUpperSet_crossing _ _) (p := p) (q := q) hp
  rw [measureReal_crossing_half (2 * n) (p := q) rfl] at h₁
  exact absurd h₁ (not_le.2 hn)

/-- Bond percolation on `ℤ²` has an infinite cluster exactly for `p > 1 / 2`. In particular, there
is none at the critical point. -/
theorem theta_integerLattice_two_eq_zero_iff {p : I} :
    theta (integerLattice (Fin 2)) 0 p = 0 ↔ (p : ℝ) ≤ 1 / 2 := by
  refine ⟨fun h ↦ not_lt.1 fun hp ↦ ?_, theta_integerLattice_two_eq_zero⟩
  have h₁ := le_theta_of_half_lt (ι := Fin 2) hp
  rw [h] at h₁
  exact absurd h₁ (not_le.2 (div_pos (by linarith) (by linarith)))

/-- **The Harris–Kesten theorem.** The critical probability of bond percolation on `ℤ²` is
`1 / 2`. -/
theorem latticeCriticalProbability_two : latticeCriticalProbability (Fin 2) = 1 / 2 := by
  refine latticeCriticalProbability_two_le_half.antisymm (le_csSup ⟨1, ?_⟩ ?_)
  · rintro _ ⟨p, -, rfl⟩
    exact p.2.2
  · exact ⟨⟨1 / 2, by norm_num, by norm_num⟩, theta_integerLattice_two_eq_zero le_rfl, rfl⟩

end TruthMines.Core.Probability.StatMech
