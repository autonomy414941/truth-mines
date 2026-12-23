module

public import TruthMines.Core.Combinatorics.Menger
public import TruthMines.Core.Probability.StatMech.TriangularLattice.OneArm

/-!
# Many arms on the triangular lattice

* `measureReal_disjointSubsets_le_pow`: the iterated form of the van den Berg–Kesten inequality for
  `k` disjoint occurrences of an increasing event;
* `overlappingArms_subset`: if `6 j` connected sets of sites cross an annulus and each site belongs
  to at most `6` of them, then `j` disjoint paths in their union cross the annulus, by Menger's
  theorem;
* `measureReal_overlappingArms_le_pow`: so the probability of `6 j` crossings by open paths which
  use each site at most `6` times is at most the `j`-th power of the one-arm probability.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open MeasureTheory ProbabilityTheory unitInterval

/-! ## The iterated van den Berg–Kesten inequality -/

section

variable {ι : Type*} {A : Set (Set ι)}

/-- There are `k` pairwise disjoint finite subsets of the configuration which belong to `A`. -/
def disjointSubsets (A : Set (Set ι)) (k : ℕ) : Set (Set ι) :=
  {ω | ∃ K : Fin k → Finset ι, Pairwise (Function.onFun Disjoint K) ∧
    ∀ i, ↑(K i) ⊆ ω ∧ (K i : Set ι) ∈ A}

theorem isUpperSet_disjointSubsets (A : Set (Set ι)) (k : ℕ) : IsUpperSet (disjointSubsets A k) :=
  fun _ _ h ⟨K, hK, hK'⟩ ↦ ⟨K, hK, fun i ↦ ⟨(hK' i).1.trans h, (hK' i).2⟩⟩

theorem measurableSet_disjointSubsets [Countable ι] (A : Set (Set ι)) (k : ℕ) :
    MeasurableSet (disjointSubsets A k) := by
  have h (K : Finset ι) : MeasurableSet {ω : Set ι | ↑K ⊆ ω} := by
    have : {ω : Set ι | ↑K ⊆ ω} = ⋂ x ∈ K, {ω | x ∈ ω} := by ext; simp [Set.subset_def]
    rw [this]
    exact Finset.measurableSet_biInter K fun x _ ↦ measurableSet_setOfPred.2 (measurable_set_mem x)
  have : disjointSubsets A k = ⋃ K ∈ {K : Fin k → Finset ι | Pairwise (Function.onFun Disjoint K) ∧
      ∀ i, (K i : Set ι) ∈ A}, ⋂ i, {ω | ↑(K i) ⊆ ω} := by
    ext ω
    simp only [disjointSubsets, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, exists_prop]
    exact exists_congr fun K ↦ ⟨fun h ↦ ⟨⟨h.1, fun i ↦ (h.2 i).2⟩, fun i ↦ (h.2 i).1⟩,
      fun h ↦ ⟨h.1.1, fun i ↦ ⟨h.2 i, h.1.2 i⟩⟩⟩
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable _) fun K _ ↦ MeasurableSet.iInter fun i ↦ h _

/-- An increasing event occurs `k` times disjointly with probability at most the `k`-th power of its
probability. -/
theorem measureReal_disjointSubsets_le_pow [Countable ι] {u : Set ι} (hA : IsUpperSet A) (p : I)
    (k : ℕ) : setBer(u, p).real (disjointSubsets A k) ≤ setBer(u, p).real A ^ k := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    refine (measureReal_mono (s₂ := disjointOccurrence A (disjointSubsets A k)) ?_).trans <|
      (bk_inequality hA (isUpperSet_disjointSubsets A k) p).trans ?_
    · rintro ω ⟨K, hK, hK'⟩
      refine (mem_disjointOccurrence_iff hA (isUpperSet_disjointSubsets A k)).2
        ⟨K 0, Finset.univ.biUnion fun i : Fin k ↦ K i.succ, ?_, (hK' 0).1, ?_, (hK' 0).2,
          fun i ↦ K i.succ, fun i j hij ↦ hK (by simpa using hij), fun i ↦ ⟨?_, (hK' _).2⟩⟩
      · exact (Finset.disjoint_biUnion_right _ _ _).2 fun i _ ↦ hK (Fin.succ_ne_zero i).symm
      · simpa using fun i : Fin k ↦ (hK' i.succ).1
      · exact_mod_cast Finset.subset_biUnion_of_mem (fun i : Fin k ↦ K i.succ) (Finset.mem_univ i)
    · rw [pow_succ']
      exact mul_le_mul_of_nonneg_left ih measureReal_nonneg

end

namespace TriangularLattice

/-! ## Arms about a site -/

variable {ω : Set (ℤ × ℤ)} {c x y z : ℤ × ℤ} {p : I} {r R : ℤ} {j k : ℕ}

theorem hexNorm_sub_le_of_adj (h : triangular.Adj x y) : hexNorm (y - c) ≤ hexNorm (x - c) + 1 :=
  hexNorm_le_of_adj <| by
    rw [triangular_adj] at h ⊢
    simp only [Prod.fst_sub, Prod.snd_sub]
    omega

/-- An open path crosses the annulus with the radii `r` and `R` about `c`. -/
def armAt (c : ℤ × ℤ) (r R : ℤ) : Set (Set (ℤ × ℤ)) :=
  {ω | ∃ y z, hexNorm (y - c) ≤ r ∧ R ≤ hexNorm (z - c) ∧ Joined ω y z}

theorem isUpperSet_armAt (c : ℤ × ℤ) (r R : ℤ) : IsUpperSet (armAt c r R) :=
  fun _ _ h ⟨y, z, hy, hz, h'⟩ ↦ ⟨y, z, hy, hz, h'.mono subset_rfl h⟩

theorem measureReal_armAt_le (c : ℤ × ℤ) (hrR : r ≤ R) :
    setBer(Set.univ, p).real (armAt c r R) ≤ setBer(Set.univ, p).real (arm r R) := by
  rw [← measureReal_preimage (translation c) (measurableSet_arm r R)]
  refine measureReal_mono fun ω ⟨y, z, hy, hz, h⟩ ↦ mem_arm (y := y - c) (z := z - c) ?_ hy hrR hz
  have h' (v : ℤ × ℤ) : translation (-c) v = v - c := Prod.ext (by simp [sub_eq_add_neg])
    (by simp [sub_eq_add_neg])
  rw [← h', ← h']
  exact h.map (translation (-c)) fun v hv ↦ by simpa using hv

/-- There are `k` sets of open sites which join the inner to the outer boundary of an annulus about
`c`, such that each site belongs to at most `6` of them. -/
def overlappingArms (c : ℤ × ℤ) (r R : ℤ) (k : ℕ) : Set (Set (ℤ × ℤ)) :=
  {ω | ∃ T : Fin k → Set (ℤ × ℤ), (∀ x, {i | x ∈ T i}.ncard ≤ 6) ∧ ∀ i, T i ⊆ ω ∧ (T i).Finite ∧
    ∃ y z, hexNorm (y - c) ≤ r ∧ R ≤ hexNorm (z - c) ∧ Joined (T i) y z}

private theorem reachesIn_of_joined {T : Set (ℤ × ℤ)} {E : Finset ((ℤ × ℤ) × (ℤ × ℤ))}
    (h : Joined T y z) (hE : ∀ u ∈ T, ∀ v ∈ T, triangular.Adj u v → (u, v) ∈ E) :
    Combinatorics.Menger.ReachesIn E T y z := by
  obtain ⟨hy, h'⟩ := connectedIn_iff.1 h
  clear h
  induction h' with
  | refl => exact .refl hy
  | tail _ hb ih => exact ih.tail (hE _ ih.right_mem _ hb.2 (openGraph_adj.1 hb.1).1) hb.2

/-- Among `6 j` arms which use each site at most `6` times there are enough sites for `j` disjoint
arms. -/
theorem overlappingArms_subset (c : ℤ × ℤ) (r R : ℤ) (j : ℕ) :
    overlappingArms c r R (6 * j) ⊆ disjointSubsets (armAt c r R) j := by
  classical
  rintro ω ⟨T, hT, h⟩
  choose hTω hTfin y z hy hz hyz using h
  let W : Finset (ℤ × ℤ) := Finset.univ.biUnion fun i ↦ (hTfin i).toFinset
  have hTW (i) : T i ⊆ W := fun x hx ↦ by simpa [W] using ⟨i, hx⟩
  have hWω : (W : Set (ℤ × ℤ)) ⊆ ω := fun x hx ↦ by
    obtain ⟨i, hi⟩ : ∃ i, x ∈ T i := by simpa [W] using hx
    exact hTω i hi
  let E : Finset ((ℤ × ℤ) × (ℤ × ℤ)) := (W ×ˢ W).filter fun e ↦ triangular.Adj e.1 e.2
  have hE {u v : ℤ × ℤ} : (u, v) ∈ E ↔ (u ∈ W ∧ v ∈ W) ∧ triangular.Adj u v := by simp [E]
  let A := W.filter fun v ↦ hexNorm (v - c) ≤ r
  let B := W.filter fun v ↦ R ≤ hexNorm (v - c)
  obtain ⟨C, hC, hC'⟩ := (Combinatorics.Menger.menger (E := E) (A := A) (B := B) (k := j)
    fun v hv ↦ (hE.1 hv).2.ne rfl).2 fun S hS ↦ by
      -- Each arm contains a point of `S`, and a point belongs to at most `6` arms.
      have key (i) : ∃ v ∈ S, v ∈ T i := by
        by_contra! hv
        have hreach : Combinatorics.Menger.ReachesIn E (T i) (y i) (z i) :=
          reachesIn_of_joined (hyz i) fun u hu v hv h ↦ hE.2 ⟨⟨hTW i hu, hTW i hv⟩, h⟩
        exact hS _ (Finset.mem_filter.2 ⟨hTW i (hyz i).left_mem, hy i⟩) _
          (Finset.mem_filter.2 ⟨hTW i (hyz i).right_mem, hz i⟩)
          (hreach.mono subset_rfl fun v hv' hvS ↦ hv v hvS hv')
      choose v hv hvT using key
      have h₁ := Finset.card_le_mul_card_image_of_maps_to (s := Finset.univ) (f := v) (t := S)
        (fun i _ ↦ hv i) 6 fun x _ ↦ by
          refine le_trans ?_ (hT x)
          rw [← Set.ncard_coe_finset]
          refine Set.ncard_le_ncard (fun i hi ↦ ?_) (Set.toFinite _)
          have : v i = x := by simpa using hi
          exact this ▸ hvT i
      simp only [Finset.card_univ, Fintype.card_fin] at h₁
      omega
  -- The disjoint paths consist of sites of `W`.
  refine ⟨fun i ↦ W.filter (· ∈ C i), fun i i' hii ↦ Finset.disjoint_left.2 fun v hv hv' ↦
    Set.disjoint_left.1 (hC hii) (Finset.mem_filter.1 hv).2 (Finset.mem_filter.1 hv').2,
    fun i ↦ ⟨fun v hv ↦ hWω (Finset.mem_filter.1 hv).1, ?_⟩⟩
  obtain ⟨a, ha, b, hb, hab⟩ := hC' i
  refine ⟨a, b, (Finset.mem_filter.1 ha).2, (Finset.mem_filter.1 hb).2, connectedIn_iff.2
    ⟨by simpa using ⟨(Finset.mem_filter.1 ha).1, hab.1⟩, hab.2.lift id fun u v huv ↦ ?_⟩⟩
  have := hE.1 huv.1
  exact ⟨openGraph_adj.2 ⟨this.2, trivial⟩, by simpa using ⟨this.1.2, huv.2⟩⟩

/-- **Many arms.** The probability of `6 j` crossings of an annulus by open paths which use each
site at most `6` times is at most the `j`-th power of the probability of one arm. -/
theorem measureReal_overlappingArms_le_pow (c : ℤ × ℤ) (hrR : r ≤ R) (j : ℕ) :
    setBer(Set.univ, p).real (overlappingArms c r R (6 * j)) ≤
      setBer(Set.univ, p).real (arm r R) ^ j :=
  ((measureReal_mono (overlappingArms_subset c r R j)).trans
    (measureReal_disjointSubsets_le_pow (isUpperSet_armAt c r R) p j)).trans
      (pow_le_pow_left₀ measureReal_nonneg (measureReal_armAt_le c hrR) j)

/-- At `p = 1 / 2` the same estimate holds for closed paths. -/
theorem measureReal_overlappingArms_compl_le_pow (hp : (p : ℝ) = 1 / 2) (c : ℤ × ℤ) (hrR : r ≤ R)
    (j : ℕ) : setBer(Set.univ, p).real {ω | ωᶜ ∈ overlappingArms c r R (6 * j)} ≤
      setBer(Set.univ, p).real (arm r R) ^ j := by
  have h : {ω | ωᶜ ∈ overlappingArms c r R (6 * j)} ⊆
      {ω | ωᶜ ∈ disjointSubsets (armAt c r R) j} := fun ω hω ↦ overlappingArms_subset c r R j hω
  refine ((measureReal_mono h).trans_eq
    (measureReal_compl_mem hp (measurableSet_disjointSubsets _ j))).trans ?_
  exact (measureReal_disjointSubsets_le_pow (isUpperSet_armAt c r R) p j).trans
    (pow_le_pow_left₀ measureReal_nonneg (measureReal_armAt_le c hrR) j)

end TriangularLattice

end TruthMines.Core.Probability.StatMech
