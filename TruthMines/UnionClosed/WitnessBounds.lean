import TruthMines.UnionClosed.Antimatroid

/-!
# Multiplicity-Witness Collapse Criteria, Pair-Deletion Core Bounds, and Universal-Removable Closure

This leaf module advances the structural analysis of minimum-filter join-irreducibles
`J* ∈ argmin_{Q ∈ J(L)} |↑Q|` for Frankl's Union-Closed Sets Conjecture on finite lattices and
join-distributive (antimatroid) lattices:

1. **Positive-Witness Collapse & Test-Family Obstruction Theorems
   (`exists_partial_witness_of_multiplicity_cover_of_sup_pos_mem_nonBoundaryCompl` &
   `mul_card_deficit_le_of_multiplicity_witness_cover`)**:
   In any finite lattice `L` with `⊥`, whenever the join `⨆_{q ∈ 𝒞_+} q` of the positive-contribution
   witnesses `𝒞_+ = {q ∈ 𝒞 : 2 |↑(j ⊔ q)| < |↑j| + |deficit(j) ∩ ↑q|}` lies in `nonBoundaryCompl j`,
   any multiplicity-bounded witness cover `(𝒞, μ)` (`1 ≤ μ`) with `deficit(j) ≠ ∅` collapses to a
   single witness `q ∈ J(L)` satisfying `2 |↑(j ⊔ q)| + |deficit(j) \ ↑q| ≤ |↑j|`; more generally,
   any test family `𝒴 ⊆ nonBoundaryCompl j` covering every `q ∈ 𝒞_+` at least `r` times forces
   `r |deficit(j)| ≤ |𝒴| M` (`M` an upper bound on per-witness net gain), yielding the lattice
   obstruction inequality that rules out multiplicity-bounded witness covers on `AsympRefuter(k, t)`
   at `(7, 3)` and `(13, 4)`.
2. **Antimatroid Multi-Missing & Unconditional Rank-2 Collapse
   (`antimatroid_exists_partial_witness_of_two_le_sdiff_biUnion_posWitnesses` &
   `rank_two_multiplicity_cover_imp_exists_partial_witness`)**:
   In any finite antimatroid `𝒜`, whenever `⋃_{Q ∈ 𝒞_+} Q` misses at least two elements of `J`,
   multiplicity-bounded witness covers collapse to a single witness. For rank-2 minimum-filter
   elements (`|J*| = 2`), `card_upperFilter_add_deficit_inter_le_two_mul_sup_of_sdiff_singleton`
   rules out `|J* \ Q| = 1` from `𝒞_+`, proving unconditionally that multiplicity-bounded witness
   covers cannot go beyond single witnesses at rank `2`.
3. **Hereditarily-Removable Sink Closure & Beyond-`D(𝒜)` Cyclic-Locking Necessity
   (`exists_supIrred_mem_dl_of_forall_mem_erase_mem`,
   `two_mul_card_min_upperFilter_le_of_exists_universal_removable`, &
   `forall_ground_exists_locked_of_no_supIrred_in_dl`)**:
   Every ground element `u ∈ ⋃ 𝒜` that is removable whenever present (`∀ X ∈ 𝒜, u ∈ X → X \ {u} ∈ 𝒜`)
   induces a join-irreducible `Q_u ∈ J(𝒜) ∩ D(𝒜)` with `2 |↑Q_u| ≤ |𝒜|`, certifying `2 |↑J*| ≤ |𝒜|`
   for every minimum-filter `J*` even on large block-product antimatroids (`AsympRefuter(k, t)`)
   where `|deficit(J*)| > 1 + |nonBoundaryCompl(J*)|`, first-moment avoidance, and witness covers
   all fail on `J*`. Conversely, `J(𝒜) ∩ D(𝒜) = ∅` forces every ground element `u ∈ ⋃ 𝒜` to be
   locked in at least one feasible set.
4. **Pair-Deletion Feasible-Core Bounds & Atom-Contraction Dependent-Witness Lifting
   (`pairFeasibleCore_mem_nonBoundaryCompl`, `card_image_pairFeasibleCore_le_nonBoundaryCompl`,
   `isAntimatroid_contract_of_singleton_mem`, & `exists_supIrred_two_mul_lt_of_contract_notMem`)**:
   Maps deficit-and-pair witnesses `(X, e₁, e₂)` (`e₁ ≠ e₂ ∈ J`) directly into `nonBoundaryCompl J`,
   proves that contracting any atom `{a} ∈ 𝒜` yields a smaller antimatroid `𝒜 / a` containing
   `antimatroidAvoid 𝒜 a`, and proves that any half-frequent join-irreducible `Q' ∈ J(𝒜 / a)`
   depending on `a` (`Q' ∉ 𝒜`) lifts directly to `insert a Q' ∈ J(𝒜)` with strict half-size bound
   `2 |↑_𝒜 (insert a Q')| < |𝒜|`.
-/

namespace TruthMines.UnionClosed

open scoped Classical

/-! ### Positive-Witness Collapse Criterion for Multiplicity-Bounded Covers -/

section MultiplicityCollapse

variable {L : Type*} [Lattice L] [OrderBot L] [Fintype L]

/-- The subset `𝒞_+ ⊆ 𝒞` of witnesses making a strictly positive net contribution
`2 * |↑(j ⊔ q)| < |↑j| + |{x ∈ deficit(j) : q ≤ x}|` in the cross-filter cover inequality. -/
noncomputable def posWitnesses (j : L) (𝒞 : Finset L) : Finset L :=
  𝒞.filter (fun q =>
    2 * (upperFilter (j ⊔ q)).card <
      (upperFilter j).card + ((deficitUpperFilter j).filter (fun x => q ≤ x)).card)

lemma card_posWitnesses_le_of_sup_mem_nonBoundaryCompl
    {j : L} {𝒞 : Finset L} {μ : ℕ}
    (hμ_nbc : ∀ y ∈ nonBoundaryCompl j, (𝒞.filter (fun q => q ≤ y)).card ≤ μ)
    (hsup : (posWitnesses j 𝒞).sup id ∈ nonBoundaryCompl j) :
    (posWitnesses j 𝒞).card ≤ μ := by
  have hsub : posWitnesses j 𝒞 ⊆ 𝒞.filter (fun q => q ≤ (posWitnesses j 𝒞).sup id) := by
    intro q hq
    have hq𝒞 : q ∈ 𝒞 := (Finset.mem_filter.mp hq).1
    exact Finset.mem_filter.mpr ⟨hq𝒞, Finset.le_sup (f := id) hq⟩
  exact le_trans (Finset.card_le_card hsub) (hμ_nbc _ hsup)

/-- **Positive-Witness Join Collapse Theorem**:
Suppose `(deficitUpperFilter j).Nonempty` and `(𝒞, μ)` (`1 ≤ μ`, `𝒞 ⊆ J(L)`) satisfies the
multiplicity-bounded witness-cover inequality. Whenever the join `(posWitnesses j 𝒞).sup id` of the
positive-contribution witnesses lies in `nonBoundaryCompl j`, at most `μ` witnesses contribute
positively, forcing at least one single witness `q ∈ posWitnesses j 𝒞 ⊆ J(L)` to satisfy the
single-witness partial-deficit inequality `2 * |↑(j ⊔ q)| + |deficit(j) \ ↑q| ≤ |↑j|`. -/
theorem exists_partial_witness_of_multiplicity_cover_of_sup_pos_mem_nonBoundaryCompl
    {j : L} (hdef_ne : (deficitUpperFilter j).Nonempty)
    (𝒞 : Finset L) (h𝒞_sub : 𝒞 ⊆ supIrredFinset L)
    (μ : ℕ) (hμ_pos : 1 ≤ μ)
    (hμ_nbc : ∀ y ∈ nonBoundaryCompl j, (𝒞.filter (fun q => q ≤ y)).card ≤ μ)
    (hcover :
      μ * (deficitUpperFilter j).card +
          2 * (∑ q ∈ 𝒞, (upperFilter (j ⊔ q)).card) ≤
        𝒞.card * (upperFilter j).card +
          ∑ q ∈ 𝒞, ((deficitUpperFilter j).filter (fun x => q ≤ x)).card)
    (hsup_nbc : (posWitnesses j 𝒞).sup id ∈ nonBoundaryCompl j) :
    ∃ q ∈ supIrredFinset L,
      2 * (upperFilter (j ⊔ q)).card +
          ((deficitUpperFilter j).filter (fun x => ¬ q ≤ x)).card ≤
        (upperFilter j).card := by
  have hP_le_μ : (posWitnesses j 𝒞).card ≤ μ :=
    card_posWitnesses_le_of_sup_mem_nonBoundaryCompl hμ_nbc hsup_nbc
  have hD_pos : 0 < (deficitUpperFilter j).card := Finset.card_pos.mpr hdef_ne
  let P := posWitnesses j 𝒞
  let N := 𝒞.filter (fun q => q ∉ P)
  have hP_eq : 𝒞.filter (fun q => q ∈ P) = P := by
    ext q
    simp only [P, posWitnesses, Finset.mem_filter]
    tauto
  have hnonpos :
      ∀ q ∈ N,
        (upperFilter j).card + ((deficitUpperFilter j).filter (fun x => q ≤ x)).card ≤
          2 * (upperFilter (j ⊔ q)).card := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hq𝒞, hqnotP⟩
    have hnot_lt :
        ¬ (2 * (upperFilter (j ⊔ q)).card <
          (upperFilter j).card + ((deficitUpperFilter j).filter (fun x => q ≤ x)).card) := by
      intro hlt
      exact hqnotP (Finset.mem_filter.mpr ⟨hq𝒞, hlt⟩)
    omega
  have hsumN := Finset.sum_le_sum hnonpos
  by_contra hnone
  push Not at hnone
  have hP_fail :
      ∀ q ∈ P,
        (upperFilter j).card + ((deficitUpperFilter j).filter (fun x => q ≤ x)).card + 1 ≤
          (deficitUpperFilter j).card + 2 * (upperFilter (j ⊔ q)).card := by
    intro q hqP
    have hq𝒞 : q ∈ 𝒞 := (Finset.mem_filter.mp hqP).1
    have hfail := hnone q (h𝒞_sub hq𝒞)
    have hsplit :=
      Finset.card_filter_add_card_filter_not (s := deficitUpperFilter j) (p := fun x => q ≤ x)
    omega
  have hsumP := Finset.sum_le_sum hP_fail
  have hsplit_lhs :
      (∑ q ∈ P, ((upperFilter j).card + ((deficitUpperFilter j).filter (fun x => q ≤ x)).card)) +
          (∑ q ∈ N, ((upperFilter j).card + ((deficitUpperFilter j).filter (fun x => q ≤ x)).card)) =
        𝒞.card * (upperFilter j).card +
          ∑ q ∈ 𝒞, ((deficitUpperFilter j).filter (fun x => q ≤ x)).card := by
    have hcomm := Finset.sum_filter_add_sum_filter_not 𝒞 (fun q => q ∈ P)
      (fun q => (upperFilter j).card + ((deficitUpperFilter j).filter (fun x => q ≤ x)).card)
    rw [hP_eq] at hcomm
    dsimp only [N]
    rw [hcomm, Finset.sum_add_distrib]
    simp
  have hsplit_rhs :
      (∑ q ∈ P, 2 * (upperFilter (j ⊔ q)).card) + (∑ q ∈ N, 2 * (upperFilter (j ⊔ q)).card) =
        2 * ∑ q ∈ 𝒞, (upperFilter (j ⊔ q)).card := by
    have hcomm := Finset.sum_filter_add_sum_filter_not 𝒞 (fun q => q ∈ P)
      (fun q => 2 * (upperFilter (j ⊔ q)).card)
    rw [hP_eq] at hcomm
    dsimp only [N]
    rw [hcomm]
    simp only [Nat.two_mul, Finset.sum_add_distrib]
  have hsumP :
      (∑ q ∈ P, ((upperFilter j).card + ((deficitUpperFilter j).filter (fun x => q ≤ x)).card)) +
          P.card ≤
        P.card * (deficitUpperFilter j).card + ∑ q ∈ P, 2 * (upperFilter (j ⊔ q)).card := by
    have hraw := Finset.sum_le_sum hP_fail
    simpa [Finset.sum_add_distrib] using hraw
  by_cases hP0 : P.card = 0
  · have hP_emp : P = ∅ := Finset.card_eq_zero.mp hP0
    have hsumP0 :
        ∑ q ∈ P, ((upperFilter j).card + ((deficitUpperFilter j).filter (fun x => q ≤ x)).card) = 0 := by
      rw [hP_emp]; simp
    have hsumP_rhs0 : ∑ q ∈ P, 2 * (upperFilter (j ⊔ q)).card = 0 := by
      rw [hP_emp]; simp
    have hmul_pos : 0 < μ * (deficitUpperFilter j).card := Nat.mul_pos (by omega) hD_pos
    omega
  · have hP_mul_le : P.card * (deficitUpperFilter j).card ≤ μ * (deficitUpperFilter j).card :=
      Nat.mul_le_mul_right _ hP_le_μ
    omega

omit [OrderBot L] in
/-- **Multiplicity-Cover Test-Family Obstruction Theorem**:
Suppose `(𝒞, μ)` (`1 ≤ μ`) satisfies the multiplicity-bounded witness-cover inequality on `j : L`,
and `𝒴 ⊆ nonBoundaryCompl j` is a test family such that every positive-contribution witness
`q ∈ posWitnesses j 𝒞` lies below at least `r` elements of `𝒴`
(`r ≤ (𝒴.filter (fun y => q ≤ y)).card`) and has net gain at most `M`
(`|↑j| + |{x ∈ deficit(j) : q ≤ x}| ≤ 2 * |↑(j ⊔ q)| + M`). Then
`r * |deficit(j)| ≤ |𝒴| * M` independently of `𝒞` and `μ`.

On `AsympRefuter(k, t)` (`J* = {0, a₁..aₖ}`, `|↑J*| = 1 + 2^{kt}`, `|deficit(J*)| = (2^t - 1)^k`),
symbolic evaluation across all 5 types of `J(L)` (`1 + 2k + kt` elements) gives for every `k ≥ 3, t ≥ 1`:
- Types 1 & 3 (`Q ⊆ J*`): `|↑(J* ⊔ Q)| = 1 + 2^{kt}`, so `(1 + 2^{kt}) + (2^t - 1)^k ≤ 2(1 + 2^{kt})`;
- Types 2 & 4 (`J* ⊔ Q = {0, c₀, a₁..aₖ}`): `|↑(J* ⊔ Q)| = 2^{kt}`, so `(1 + 2^{kt}) + (2^t - 1)^k ≤ 2 · 2^{kt}`;
- Type 5 (`Q_{i,s} = {0, c₀, aᵢ, u_{i,s}}`): `|↑(J* ⊔ Q_{i,s})| = 2^{kt - 1}` and
  `|deficit(J*) ∩ ↑Q_{i,s}| = 2^{t - 1}(2^t - 1)^{k - 1}`, yielding exact net gain
  `(1 + 2^{kt}) + 2^{t - 1}(2^t - 1)^{k - 1} - 2 · 2^{kt - 1} = 1 + 2^{t - 1}(2^t - 1)^{k - 1} = M`;
- Cyclic-pair test family `𝒴 = {pairFeasibleCore(E, a_j, a_{j+1}) : j ∈ ℤ_k} ⊆ nonBoundaryCompl(J*)`
  (`|𝒴| = k`): each `y_j` omits only blocks `j` and `j + 1`, so every Type-5 `Q_{i,s}` satisfies
  `Q_{i,s} ⊆ y_j` for all `j ∉ {i - 1, i} (mod k)`, i.e. `r = k - 2` covers—refuting all
  multiplicity covers whenever `(k - 2)(2^t - 1)^k > k · M` (e.g. `(7, 3)` and `(13, 4)`). -/
theorem mul_card_deficit_le_of_multiplicity_witness_cover
    {j : L} (𝒞 : Finset L) (μ : ℕ) (hμ_pos : 1 ≤ μ)
    (hμ_nbc : ∀ y ∈ nonBoundaryCompl j, (𝒞.filter (fun q => q ≤ y)).card ≤ μ)
    (hcover :
      μ * (deficitUpperFilter j).card +
          2 * (∑ q ∈ 𝒞, (upperFilter (j ⊔ q)).card) ≤
        𝒞.card * (upperFilter j).card +
          ∑ q ∈ 𝒞, ((deficitUpperFilter j).filter (fun x => q ≤ x)).card)
    (𝒴 : Finset L) (h𝒴_sub : 𝒴 ⊆ nonBoundaryCompl j)
    (r M : ℕ)
    (hr : ∀ q ∈ posWitnesses j 𝒞, r ≤ (𝒴.filter (fun y => q ≤ y)).card)
    (hM : ∀ q ∈ posWitnesses j 𝒞,
      (upperFilter j).card + ((deficitUpperFilter j).filter (fun x => q ≤ x)).card ≤
        2 * (upperFilter (j ⊔ q)).card + M) :
    r * (deficitUpperFilter j).card ≤ 𝒴.card * M := by
  let P := posWitnesses j 𝒞
  let N := 𝒞.filter (fun q => q ∉ P)
  have hP_sub : P ⊆ 𝒞 := Finset.filter_subset _ _
  have hP_eq : 𝒞.filter (fun q => q ∈ P) = P := by
    ext q
    simp only [P, posWitnesses, Finset.mem_filter]
    tauto
  have hrP : r * P.card ≤ 𝒴.card * μ := by
    have h1 : P.card * r ≤ ∑ q ∈ P, (𝒴.filter (fun y => q ≤ y)).card := by
      simpa using Finset.sum_le_sum hr
    have hswap :
        ∑ q ∈ P, (𝒴.filter (fun y => q ≤ y)).card =
          ∑ y ∈ 𝒴, (P.filter (fun q => q ≤ y)).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      exact Finset.sum_comm
    have h2 : ∑ y ∈ 𝒴, (P.filter (fun q => q ≤ y)).card ≤ 𝒴.card * μ := by
      have hle_y : ∀ y ∈ 𝒴, (P.filter (fun q => q ≤ y)).card ≤ μ := by
        intro y hy
        have hsub_y : P.filter (fun q => q ≤ y) ⊆ 𝒞.filter (fun q => q ≤ y) :=
          fun q hq => Finset.mem_filter.mpr
            ⟨hP_sub (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩
        exact le_trans (Finset.card_le_card hsub_y) (hμ_nbc y (h𝒴_sub hy))
      simpa using Finset.sum_le_sum hle_y
    rw [Nat.mul_comm] at h1
    exact le_trans h1 (hswap ▸ h2)
  have hnonpos :
      ∀ q ∈ N,
        (upperFilter j).card + ((deficitUpperFilter j).filter (fun x => q ≤ x)).card ≤
          2 * (upperFilter (j ⊔ q)).card := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hq𝒞, hqnotP⟩
    have hnot_lt :
        ¬ (2 * (upperFilter (j ⊔ q)).card <
          (upperFilter j).card + ((deficitUpperFilter j).filter (fun x => q ≤ x)).card) :=
      fun hlt => hqnotP (Finset.mem_filter.mpr ⟨hq𝒞, hlt⟩)
    omega
  have hsumN := Finset.sum_le_sum hnonpos
  have hsumP :
      ∑ q ∈ P, ((upperFilter j).card + ((deficitUpperFilter j).filter (fun x => q ≤ x)).card) ≤
        (∑ q ∈ P, 2 * (upperFilter (j ⊔ q)).card) + P.card * M := by
    have hraw := Finset.sum_le_sum hM
    simpa [Finset.sum_add_distrib] using hraw
  have hsplit_lhs :
      (∑ q ∈ P, ((upperFilter j).card + ((deficitUpperFilter j).filter (fun x => q ≤ x)).card)) +
          (∑ q ∈ N, ((upperFilter j).card + ((deficitUpperFilter j).filter (fun x => q ≤ x)).card)) =
        𝒞.card * (upperFilter j).card +
          ∑ q ∈ 𝒞, ((deficitUpperFilter j).filter (fun x => q ≤ x)).card := by
    have hcomm := Finset.sum_filter_add_sum_filter_not 𝒞 (fun q => q ∈ P)
      (fun q => (upperFilter j).card + ((deficitUpperFilter j).filter (fun x => q ≤ x)).card)
    rw [hP_eq] at hcomm
    dsimp only [N]
    rw [hcomm, Finset.sum_add_distrib]
    simp
  have hsplit_rhs :
      (∑ q ∈ P, 2 * (upperFilter (j ⊔ q)).card) + (∑ q ∈ N, 2 * (upperFilter (j ⊔ q)).card) =
        2 * ∑ q ∈ 𝒞, (upperFilter (j ⊔ q)).card := by
    have hcomm := Finset.sum_filter_add_sum_filter_not 𝒞 (fun q => q ∈ P)
      (fun q => 2 * (upperFilter (j ⊔ q)).card)
    rw [hP_eq] at hcomm
    dsimp only [N]
    rw [hcomm]
    simp only [Nat.two_mul, Finset.sum_add_distrib]
  have hμD : μ * (deficitUpperFilter j).card ≤ P.card * M := by omega
  have hmul :
      μ * (r * (deficitUpperFilter j).card) ≤ μ * (𝒴.card * M) := by
    calc
      μ * (r * (deficitUpperFilter j).card)
          = r * (μ * (deficitUpperFilter j).card) := Nat.mul_left_comm μ r _
      _ ≤ r * (P.card * M) := Nat.mul_le_mul_left r hμD
      _ = (r * P.card) * M := (Nat.mul_assoc r P.card M).symm
      _ ≤ (𝒴.card * μ) * M := Nat.mul_le_mul_right M hrP
      _ = μ * (𝒴.card * M) := by rw [Nat.mul_comm 𝒴.card μ, Nat.mul_assoc]
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

end MultiplicityCollapse

/-! ### Antimatroid Rank-2 Collapse, Sink Closure, and Pair-Deletion Core Bounds -/

section AntimatroidWitnessStructure

variable {α : Type*} {𝒜 : Finset (Finset α)}

lemma sup_antimatroidLattice_val [IsAntimatroid 𝒜] {ι : Type*} (s : Finset ι)
    (f : ι → AntimatroidLattice 𝒜) :
    (s.sup f).val = s.biUnion (fun i => (f i).val) := by
  induction s using Finset.induction_on with
  | empty =>
    simp [antimatroid_bot_val]
  | @insert a s ha ih =>
    rw [Finset.sup_insert, Finset.biUnion_insert, antimatroid_sup_val, ih]

/-- **Antimatroid Multi-Missing Positive-Witness Collapse Theorem**:
In any finite antimatroid `𝒜`, whenever the union `⋃_{Q ∈ posWitnesses J 𝒞} Q` of all
positive-contribution witnesses misses at least two elements of `J` (`2 ≤ |J \ ⋃_{Q ∈ 𝒞_+} Q|`),
any multiplicity-bounded witness cover `(𝒞, μ)` on `J` with `deficit(J) ≠ ∅` collapses to a single
witness `Q ∈ J(𝒜)` satisfying `2 * |↑(J ⊔ Q)| + |deficit(J) \ ↑Q| ≤ |↑J|`. -/
theorem antimatroid_exists_partial_witness_of_two_le_sdiff_biUnion_posWitnesses
    [IsAntimatroid 𝒜] (J : AntimatroidLattice 𝒜)
    (hdef_ne : (deficitUpperFilter J).Nonempty)
    (𝒞 : Finset (AntimatroidLattice 𝒜))
    (h𝒞_sub : 𝒞 ⊆ supIrredFinset (AntimatroidLattice 𝒜))
    (μ : ℕ) (hμ_pos : 1 ≤ μ)
    (hμ_nbc : ∀ y ∈ nonBoundaryCompl J, (𝒞.filter (fun Q => Q ≤ y)).card ≤ μ)
    (hcover :
      μ * (deficitUpperFilter J).card +
          2 * (∑ Q ∈ 𝒞, (upperFilter (J ⊔ Q)).card) ≤
        𝒞.card * (upperFilter J).card +
          ∑ Q ∈ 𝒞, ((deficitUpperFilter J).filter (fun X => Q ≤ X)).card)
    (hmiss2 :
      2 ≤ (J.val \ (posWitnesses J 𝒞).biUnion AntimatroidLattice.val).card) :
    ∃ Q ∈ supIrredFinset (AntimatroidLattice 𝒜),
      2 * (upperFilter (J ⊔ Q)).card +
          ((deficitUpperFilter J).filter (fun X => ¬ Q ≤ X)).card ≤
        (upperFilter J).card := by
  apply exists_partial_witness_of_multiplicity_cover_of_sup_pos_mem_nonBoundaryCompl
    hdef_ne 𝒞 h𝒞_sub μ hμ_pos hμ_nbc hcover
  rw [mem_nonBoundaryCompl_antimatroid_iff, sup_antimatroidLattice_val]
  simpa using hmiss2

/-- **Unconditional Rank-2 Multiplicity-Witness Collapse Theorem**:
For any rank-2 minimum-filter join-irreducible `J*` (`|J*| = 2`) in a finite antimatroid `𝒜` with
`deficit(J*) ≠ ∅`, every witness `Q ∈ posWitnesses J* 𝒞` is disjoint from `J*` (since `|J* \ Q| = 0`
and `|J* \ Q| = 1` both give non-positive contributions by maximality and
`card_upperFilter_add_deficit_inter_le_two_mul_sup_of_sdiff_singleton`); hence *every*
multiplicity-bounded witness cover `(𝒞, μ)` on `J*` collapses to a single witness `Q ∈ J(𝒜)`. -/
theorem rank_two_multiplicity_cover_imp_exists_partial_witness
    [IsAntimatroid 𝒜] (J : AntimatroidLattice 𝒜)
    (hJ_card : J.val.card = 2)
    (hmin : ∀ W ∈ supIrredFinset (AntimatroidLattice 𝒜),
      (upperFilter J).card ≤ (upperFilter W).card)
    (hdef_ne : (deficitUpperFilter J).Nonempty)
    (𝒞 : Finset (AntimatroidLattice 𝒜))
    (h𝒞_sub : 𝒞 ⊆ supIrredFinset (AntimatroidLattice 𝒜))
    (μ : ℕ) (hμ_pos : 1 ≤ μ)
    (hμ_nbc : ∀ y ∈ nonBoundaryCompl J, (𝒞.filter (fun Q => Q ≤ y)).card ≤ μ)
    (hcover :
      μ * (deficitUpperFilter J).card +
          2 * (∑ Q ∈ 𝒞, (upperFilter (J ⊔ Q)).card) ≤
        𝒞.card * (upperFilter J).card +
          ∑ Q ∈ 𝒞, ((deficitUpperFilter J).filter (fun X => Q ≤ X)).card) :
    ∃ Q ∈ supIrredFinset (AntimatroidLattice 𝒜),
      2 * (upperFilter (J ⊔ Q)).card +
          ((deficitUpperFilter J).filter (fun X => ¬ Q ≤ X)).card ≤
        (upperFilter J).card := by
  apply antimatroid_exists_partial_witness_of_two_le_sdiff_biUnion_posWitnesses
    J hdef_ne 𝒞 h𝒞_sub μ hμ_pos hμ_nbc hcover
  have hdisj : ∀ Q ∈ posWitnesses J 𝒞, J.val \ Q.val = J.val := by
    intro Q hQpos
    rcases Finset.mem_filter.mp hQpos with ⟨hQ𝒞, hQlt⟩
    have hQ_mem : Q ∈ supIrredFinset (AntimatroidLattice 𝒜) := h𝒞_sub hQ𝒞
    have hQ_irr : SupIrred Q := mem_supIrredFinset.mp hQ_mem
    have hminQ : (upperFilter J).card ≤ (upperFilter Q).card := hmin Q hQ_mem
    have hle2 : (J.val \ Q.val).card ≤ 2 :=
      hJ_card ▸ Finset.card_le_card Finset.sdiff_subset
    by_cases hc0 : (J.val \ Q.val).card = 0
    · have hJQ : J ≤ Q := by
        change J.val ⊆ Q.val
        exact Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hc0)
      have hQ_eq_J : Q = J := maximal_supIrred_of_min_upperFilter hmin Q hQ_irr hJQ
      rw [hQ_eq_J] at hQlt
      have hsup_self : J ⊔ J = J := sup_idem J
      have hsub_up :
          (deficitUpperFilter J).filter (fun X => J ≤ X) ⊆ upperFilter J := by
        intro X hX
        exact mem_upperFilter.mpr (Finset.mem_filter.mp hX).2
      have hcard_le :
          ((deficitUpperFilter J).filter (fun X => J ≤ X)).card ≤ (upperFilter J).card :=
        Finset.card_le_card hsub_up
      rw [hsup_self] at hQlt
      omega
    · by_cases hc1 : (J.val \ Q.val).card = 1
      · have hhalf := card_upperFilter_add_deficit_inter_le_two_mul_sup_of_sdiff_singleton J Q hc1
        omega
      · have hc2 : (J.val \ Q.val).card = J.val.card := by omega
        exact Finset.eq_of_subset_of_card_le Finset.sdiff_subset (by omega)
  have hsdiff_eq : J.val \ (posWitnesses J 𝒞).biUnion AntimatroidLattice.val = J.val := by
    ext e
    simp only [Finset.mem_sdiff, Finset.mem_biUnion]
    constructor
    · exact fun h => h.1
    · intro heJ
      refine ⟨heJ, ?_⟩
      rintro ⟨Q, hQpos, heQ⟩
      have he_in : e ∈ J.val \ Q.val := by rw [hdisj Q hQpos]; exact heJ
      exact (Finset.mem_sdiff.mp he_in).2 heQ
  rw [hsdiff_eq, hJ_card]

/-- **Hereditarily-Removable Sink Element `D(𝒜)` & Exact `1/2` Theorem**:
If a ground element `u ∈ ⋃ 𝒜` of a finite antimatroid `𝒜` is removable whenever present
(`∀ X ∈ 𝒜, u ∈ X → X.erase u ∈ 𝒜`), then a minimal feasible set containing `u` forms a
join-irreducible `Q_u ∈ J(𝒜) ∩ D(𝒜)` satisfying `2 * |↑Q_u| ≤ |𝒜|`. -/
theorem exists_supIrred_mem_dl_of_forall_mem_erase_mem
    [IsAntimatroid 𝒜] {u : α} (hu_ground : u ∈ 𝒜.biUnion id)
    (hu_rem : ∀ X ∈ 𝒜, u ∈ X → X.erase u ∈ 𝒜) :
    ∃ Qu : AntimatroidLattice 𝒜,
      SupIrred Qu ∧ u ∈ Qu.val ∧
        (∀ X : AntimatroidLattice 𝒜, Qu ≤ X →
          ∃ Y : AntimatroidLattice 𝒜, Y ⋖ X ∧ ¬ Qu ≤ Y) ∧
        2 * (upperFilter Qu).card ≤ 𝒜.card := by
  let Su : Finset (Finset α) := 𝒜.filter (fun X => u ∈ X)
  have hSu_ne : Su.Nonempty := by
    rcases Finset.mem_biUnion.mp hu_ground with ⟨X, hX, huX⟩
    exact ⟨X, Finset.mem_filter.mpr ⟨hX, huX⟩⟩
  rcases Finset.exists_min_image Su Finset.card hSu_ne with ⟨M, hMSu, hMmin⟩
  rcases Finset.mem_filter.mp hMSu with ⟨hM, huM⟩
  have hmin_u : ∀ Y ∈ 𝒜, Y ⊂ M → u ∉ Y := by
    intro Y hY hYM huY
    have hcard_lt : Y.card < M.card := Finset.card_lt_card hYM
    exact not_lt_of_ge (hMmin Y (Finset.mem_filter.mpr ⟨hY, huY⟩)) hcard_lt
  have hQu_irr : SupIrred (⟨M, hM⟩ : AntimatroidLattice 𝒜) :=
    (supIrred_of_minimal_containing hM huM hmin_u).2
  let Qu : AntimatroidLattice 𝒜 := ⟨M, hM⟩
  have hdl : ∀ X : AntimatroidLattice 𝒜, Qu ≤ X →
      ∃ Y : AntimatroidLattice 𝒜, Y ⋖ X ∧ ¬ Qu ≤ Y := by
    intro X hQuX
    have huX : u ∈ X.val := hQuX huM
    let Y : AntimatroidLattice 𝒜 := ⟨X.val.erase u, hu_rem X.val X.property huX⟩
    refine ⟨Y, ?_, ?_⟩
    · exact (antimatroid_covBy_iff Y X).mpr
        ⟨u, Finset.notMem_erase u X.val, (Finset.insert_erase huX).symm⟩
    · intro hQuY
      exact Finset.notMem_erase u X.val (hQuY huM)
  have hhalf : 2 * (upperFilter Qu).card ≤ 𝒜.card := by
    have hle := two_mul_card_upperFilter_le_of_forall_exists_covBy hdl
    rwa [card_antimatroidLattice] at hle
  exact ⟨Qu, hQu_irr, huM, hdl, hhalf⟩

/-- **Unconditional Minimum-Filter `1/2` Closure on Sink-Bearing Antimatroids**:
Whenever a finite antimatroid `𝒜` possesses at least one hereditarily-removable ground element
`u ∈ ⋃ 𝒜` (`∀ X ∈ 𝒜, u ∈ X → X.erase u ∈ 𝒜`), *every* minimum-filter join-irreducible
`J*` (`∀ W ∈ J(𝒜), |↑J*| ≤ |↑W|`) satisfies `2 * |↑J*| ≤ |𝒜|` unconditionally—including on
block-product antimatroids (`AsympRefuter(k, t)` and `SingleWitnessRefuter-239`) where `J*` itself
violates `|↑J*| ≤ |∂(↑J*)|`, `|deficit(J*)| ≤ 1 + |nonBoundaryCompl(J*)|`, first-moment avoidance,
and witness-cover bounds. -/
theorem two_mul_card_min_upperFilter_le_of_exists_universal_removable
    [IsAntimatroid 𝒜] (J : AntimatroidLattice 𝒜)
    (hmin : ∀ W ∈ supIrredFinset (AntimatroidLattice 𝒜),
      (upperFilter J).card ≤ (upperFilter W).card)
    {u : α} (hu_ground : u ∈ 𝒜.biUnion id)
    (hu_rem : ∀ X ∈ 𝒜, u ∈ X → X.erase u ∈ 𝒜) :
    2 * (upperFilter J).card ≤ 𝒜.card := by
  rcases exists_supIrred_mem_dl_of_forall_mem_erase_mem hu_ground hu_rem with
    ⟨Qu, hQu_irr, _, _, hhalf_Qu⟩
  have hle_Qu : (upperFilter J).card ≤ (upperFilter Qu).card :=
    hmin Qu (mem_supIrredFinset.mpr hQu_irr)
  omega

/-- **Beyond-`D(𝒜)` Universal Cyclic-Locking Necessity Theorem**:
In any finite antimatroid `𝒜` satisfying `J(𝒜) ∩ D(𝒜) = ∅` (no join-irreducible belongs to `D(𝒜)`,
as in `Z3-109`, `TwinZ3-1513`, `TopLockZ3-729`, and `TopLockZ3-5473`), no sink element can exist:
*every* ground element `u ∈ ⋃ 𝒜` is locked inside at least one feasible set `X ∈ 𝒜`
(`u ∈ X ∧ X.erase u ∉ 𝒜`). -/
theorem forall_ground_exists_locked_of_no_supIrred_in_dl
    [IsAntimatroid 𝒜]
    (hno_dl : ∀ Q : AntimatroidLattice 𝒜, SupIrred Q →
      ¬ (∀ X : AntimatroidLattice 𝒜, Q ≤ X →
        ∃ Y : AntimatroidLattice 𝒜, Y ⋖ X ∧ ¬ Q ≤ Y)) :
    ∀ u ∈ 𝒜.biUnion id, ∃ X ∈ 𝒜, u ∈ X ∧ X.erase u ∉ 𝒜 := by
  intro u hu
  by_contra hall_rem
  push Not at hall_rem
  rcases exists_supIrred_mem_dl_of_forall_mem_erase_mem hu hall_rem with
    ⟨Qu, hQu_irr, _, hdl, _⟩
  exact hno_dl Qu hQu_irr hdl

/-- Pair-deletion feasible core `feasibleCore 𝒜 ((X \ {e₁}) \ {e₂})` as an element of
`AntimatroidLattice 𝒜`. -/
noncomputable def pairFeasibleCore [IsAntimatroid 𝒜] (X : Finset α) (e₁ e₂ : α) :
    AntimatroidLattice 𝒜 :=
  ⟨feasibleCore 𝒜 ((X.erase e₁).erase e₂), feasibleCore_mem ((X.erase e₁).erase e₂)⟩

/-- For any `J : AntimatroidLattice 𝒜`, any `X : Finset α`, and any distinct `e₁ ≠ e₂` in `J`,
`pairFeasibleCore X e₁ e₂` misses both `e₁` and `e₂` and hence lies in `nonBoundaryCompl J`. -/
theorem pairFeasibleCore_mem_nonBoundaryCompl
    [IsAntimatroid 𝒜] (J : AntimatroidLattice 𝒜) (X : Finset α)
    {e₁ e₂ : α} (he₁ : e₁ ∈ J.val) (he₂ : e₂ ∈ J.val) (hne : e₁ ≠ e₂) :
    pairFeasibleCore (𝒜 := 𝒜) X e₁ e₂ ∈ nonBoundaryCompl J := by
  rw [mem_nonBoundaryCompl_antimatroid_iff]
  have hsub_core : (pairFeasibleCore (𝒜 := 𝒜) X e₁ e₂).val ⊆ (X.erase e₁).erase e₂ :=
    feasibleCore_subset 𝒜 ((X.erase e₁).erase e₂)
  have he₁_not : e₁ ∉ (pairFeasibleCore (𝒜 := 𝒜) X e₁ e₂).val := by
    intro h
    have h' := hsub_core h
    exact Finset.notMem_erase e₁ X (Finset.erase_subset e₂ (X.erase e₁) h')
  have he₂_not : e₂ ∉ (pairFeasibleCore (𝒜 := 𝒜) X e₁ e₂).val :=
    fun h => Finset.notMem_erase e₂ (X.erase e₁) (hsub_core h)
  have hpair_sub :
      ({e₁, e₂} : Finset α) ⊆ J.val \ (pairFeasibleCore (𝒜 := 𝒜) X e₁ e₂).val := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact Finset.mem_sdiff.mpr ⟨he₁, he₁_not⟩
    · rcases Finset.mem_singleton.mp hu' with rfl
      exact Finset.mem_sdiff.mpr ⟨he₂, he₂_not⟩
  have h2 : ({e₁, e₂} : Finset α).card = 2 := Finset.card_pair hne
  exact h2 ▸ Finset.card_le_card hpair_sub

/-- Any finite collection `S` of `(X, e₁, e₂)` triples with `e₁ ≠ e₂ ∈ J` generates an explicit
subset of `nonBoundaryCompl J` via `pairFeasibleCore`, bounding `|nonBoundaryCompl J|` from below
by the number of distinct pair-deletion feasible cores. -/
theorem card_image_pairFeasibleCore_le_nonBoundaryCompl
    [IsAntimatroid 𝒜] (J : AntimatroidLattice 𝒜)
    (S : Finset (Finset α × α × α))
    (hS : ∀ p ∈ S, p.2.1 ∈ J.val ∧ p.2.2 ∈ J.val ∧ p.2.1 ≠ p.2.2) :
    (S.image (fun p => pairFeasibleCore (𝒜 := 𝒜) p.1 p.2.1 p.2.2)).card ≤
      (nonBoundaryCompl J).card := by
  apply Finset.card_le_card
  intro Y hY
  rcases Finset.mem_image.mp hY with ⟨p, hpS, rfl⟩
  rcases hS p hpS with ⟨h₁, h₂, hne⟩
  exact pairFeasibleCore_mem_nonBoundaryCompl J p.1 h₁ h₂ hne

/-! ### Atom-Contraction Sub-Antimatroid and Dependent-Witness Half-Size Lifting -/

/-- The atom-contracted family `𝒜 / a = {X \ {a} : X ∈ 𝒜, a ∈ X}`. -/
noncomputable def antimatroidContract (𝒜 : Finset (Finset α)) (a : α) : Finset (Finset α) :=
  (𝒜.filter (fun X => a ∈ X)).image (fun X => X.erase a)

lemma mem_antimatroidContract_iff {a : α} {Y : Finset α} :
    Y ∈ antimatroidContract 𝒜 a ↔ a ∉ Y ∧ insert a Y ∈ 𝒜 := by
  unfold antimatroidContract
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨X, ⟨hX𝒜, haX⟩, rfl⟩
    exact ⟨Finset.notMem_erase a X, (Finset.insert_erase haX).symm ▸ hX𝒜⟩
  · rintro ⟨haY, hins⟩
    exact ⟨insert a Y, ⟨hins, Finset.mem_insert_self a Y⟩, Finset.erase_insert haY⟩

lemma card_antimatroidContract_add_avoid (𝒜 : Finset (Finset α)) (a : α) :
    (antimatroidContract 𝒜 a).card + (antimatroidAvoid 𝒜 a).card = 𝒜.card := by
  have hinj :
      Set.InjOn (fun X : Finset α => X.erase a)
        ((𝒜.filter (fun X => a ∈ X)) : Set (Finset α)) := by
    intro X₁ hX₁ X₂ hX₂ heq
    dsimp only at heq
    rw [Finset.mem_coe, Finset.mem_filter] at hX₁ hX₂
    rw [← Finset.insert_erase hX₁.2, heq, Finset.insert_erase hX₂.2]
  have hcard :
      (antimatroidContract 𝒜 a).card = (𝒜.filter (fun X => a ∈ X)).card :=
    Finset.card_image_of_injOn hinj
  rw [hcard]
  exact Finset.card_filter_add_card_filter_not (s := 𝒜) (p := fun X => a ∈ X)

/-- Whenever `{a} ∈ 𝒜` is an atom of a finite antimatroid `𝒜`, the contracted family
`antimatroidContract 𝒜 a` is again a finite antimatroid containing `antimatroidAvoid 𝒜 a`. -/
theorem isAntimatroid_contract_of_singleton_mem [h𝒜 : IsAntimatroid 𝒜]
    {a : α} (ha : ({a} : Finset α) ∈ 𝒜) :
    IsAntimatroid (antimatroidContract 𝒜 a) where
  empty_mem := mem_antimatroidContract_iff.mpr ⟨by simp, by simpa using ha⟩
  union_mem := by
    intro X Y hX hY
    rcases mem_antimatroidContract_iff.mp hX with ⟨haX, hinsX⟩
    rcases mem_antimatroidContract_iff.mp hY with ⟨haY, hinsY⟩
    rw [mem_antimatroidContract_iff]
    refine ⟨by simp [haX, haY], ?_⟩
    have hu : insert a (X ∪ Y) = insert a X ∪ insert a Y := by
      ext z; simp
    rw [hu]
    exact h𝒜.union_mem hinsX hinsY
  accessible := by
    intro Y hY hYne
    rcases mem_antimatroidContract_iff.mp hY with ⟨haY, hinsY⟩
    let T : Finset (Finset α) :=
      𝒜.filter (fun W => ({a} : Finset α) ⊆ W ∧ W ⊂ insert a Y)
    have hT_ne : T.Nonempty := by
      refine ⟨{a}, Finset.mem_filter.mpr ⟨ha, subset_rfl, ?_⟩⟩
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.singleton_subset_iff.mpr (Finset.mem_insert_self a Y), ?_⟩
      intro heq
      rcases hYne with ⟨u, huY⟩
      have hu_in : u ∈ ({a} : Finset α) := heq ▸ Finset.mem_insert_of_mem huY
      rw [Finset.mem_singleton] at hu_in
      exact haY (hu_in ▸ huY)
    rcases Finset.exists_max_image T Finset.card hT_ne with ⟨W, hWT, hWmax⟩
    rcases Finset.mem_filter.mp hWT with ⟨hW𝒜, haW_sub, hWss⟩
    have haW : a ∈ W := haW_sub (Finset.mem_singleton_self a)
    rcases exists_insert_mem_of_not_subset hW𝒜 hinsY hWss.not_subset with
      ⟨e, he_sdiff, hinsW⟩
    rcases Finset.mem_sdiff.mp he_sdiff with ⟨he_insY, he_notW⟩
    have he_ne_a : e ≠ a := fun h => he_notW (h ▸ haW)
    have heY : e ∈ Y := (Finset.mem_insert.mp he_insY).resolve_left he_ne_a
    have hins_sub : insert e W ⊆ insert a Y :=
      Finset.insert_subset_iff.mpr ⟨he_insY, hWss.subset⟩
    have hins_eq : insert e W = insert a Y := by
      by_contra hne
      have hss' : insert e W ⊂ insert a Y := lt_of_le_of_ne hins_sub hne
      have hinT' : insert e W ∈ T :=
        Finset.mem_filter.mpr
          ⟨hinsW, le_trans haW_sub (Finset.subset_insert e W), hss'⟩
      have hlt_card : W.card < (insert e W).card := by simp [he_notW]
      exact not_lt_of_ge (hWmax (insert e W) hinT') hlt_card
    refine ⟨e, heY, mem_antimatroidContract_iff.mpr ⟨?_, ?_⟩⟩
    · intro ha_er
      exact haY (Finset.erase_subset e Y ha_er)
    · have heqW : insert a (Y.erase e) = W := by
        ext z
        by_cases hze : z = e
        · subst hze
          simp [he_notW, he_ne_a]
        · have hz : z ∈ insert e W ↔ z ∈ insert a Y := by rw [hins_eq]
          simp [Finset.mem_insert, Finset.mem_erase, hze] at hz ⊢
          tauto
      rw [heqW]
      exact hW𝒜

lemma antimatroidAvoid_subset_contract [h𝒜 : IsAntimatroid 𝒜]
    {a : α} (ha : ({a} : Finset α) ∈ 𝒜) :
    antimatroidAvoid 𝒜 a ⊆ antimatroidContract 𝒜 a := by
  intro Y hY
  rcases mem_antimatroidAvoid.mp hY with ⟨hY𝒜, haY⟩
  rw [mem_antimatroidContract_iff]
  refine ⟨haY, ?_⟩
  have hu : insert a Y = ({a} : Finset α) ∪ Y := by ext z; simp
  rw [hu]
  exact h𝒜.union_mem ha hY𝒜

/-- **Atom-Contraction Dependent-Witness Half-Size Lifting Theorem**:
Let `{a} ∈ 𝒜` be an atom of a finite antimatroid `𝒜`, and let
`Q' ∈ antimatroidContract 𝒜 a` be any join-irreducible of the contracted antimatroid `𝒜 / a`
(`(removableElems (antimatroidContract 𝒜 a) Q').card = 1`) satisfying
`2 * |{Z' ∈ 𝒜 / a : Q' ⊆ Z'}| ≤ |𝒜 / a|`. Whenever `Q'` genuinely depends on `a` (`Q' ∉ 𝒜`),
`Q := insert a Q'` is join-irreducible in `𝒜` with `|↑_𝒜 Q| = |{Z' ∈ 𝒜 / a : Q' ⊆ Z'}|`, certifying
the strict half-size bound `2 * |↑_𝒜 Q| < |𝒜|`—so in any minimal counterexample to the antimatroid
`1/2` conjecture, every half-frequent join-irreducible of `𝒜 / a` must already belong to
`antimatroidAvoid 𝒜 a`. -/
theorem exists_supIrred_two_mul_lt_of_contract_notMem [h𝒜 : IsAntimatroid 𝒜]
    {a : α} (ha : ({a} : Finset α) ∈ 𝒜)
    {Q' : Finset α} (hQ'_mem : Q' ∈ antimatroidContract 𝒜 a)
    (hQ'_irr : (removableElems (antimatroidContract 𝒜 a) Q').card = 1)
    (hQ'_notMem : Q' ∉ 𝒜)
    (hQ'_half :
      2 * ((antimatroidContract 𝒜 a).filter (fun Z' => Q' ⊆ Z')).card ≤
        (antimatroidContract 𝒜 a).card) :
    ∃ Q : AntimatroidLattice 𝒜,
      SupIrred Q ∧ Q.val = insert a Q' ∧ 2 * (upperFilter Q).card < 𝒜.card := by
  rcases mem_antimatroidContract_iff.mp hQ'_mem with ⟨haQ', hinsQ'⟩
  let Q : AntimatroidLattice 𝒜 := ⟨insert a Q', hinsQ'⟩
  have hrem_eq :
      removableElems 𝒜 Q.val = removableElems (antimatroidContract 𝒜 a) Q' := by
    ext e
    simp only [Q, removableElems, Finset.mem_filter, mem_antimatroidContract_iff]
    by_cases hea : e = a
    · subst hea
      rw [Finset.erase_insert haQ']
      simp [haQ', hQ'_notMem]
    · have her_eq : (insert a Q').erase e = insert a (Q'.erase e) := by
        ext z
        by_cases hza : z = a
        · subst hza
          simp [Ne.symm hea]
        · simp [Finset.mem_erase, Finset.mem_insert, hza]
      have ha_not_er : a ∉ Q'.erase e :=
        fun h => haQ' (Finset.erase_subset e Q' h)
      simp [hea, her_eq, ha_not_er]
  have hQ_irr : SupIrred Q := by
    rw [antimatroid_supIrred_iff, hrem_eq]
    exact hQ'_irr
  have hcard_up :
      (upperFilter Q).card =
        ((antimatroidContract 𝒜 a).filter (fun Z' => Q' ⊆ Z')).card := by
    let S' := (antimatroidContract 𝒜 a).filter (fun Z' => Q' ⊆ Z')
    let f : Finset α → AntimatroidLattice 𝒜 := fun Z' =>
      if h : insert a Z' ∈ 𝒜 then ⟨insert a Z', h⟩ else Q
    have hf_inj : Set.InjOn f (S' : Set (Finset α)) := by
      intro Z₁ hZ₁ Z₂ hZ₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at hZ₁ hZ₂
      rcases mem_antimatroidContract_iff.mp hZ₁.1 with ⟨ha₁, hins₁⟩
      rcases mem_antimatroidContract_iff.mp hZ₂.1 with ⟨ha₂, hins₂⟩
      have hv : insert a Z₁ = insert a Z₂ := by
        have := congrArg AntimatroidLattice.val heq
        simpa [f, hins₁, hins₂] using this
      rw [← Finset.erase_insert ha₁, hv, Finset.erase_insert ha₂]
    have hf_img : S'.image f = upperFilter Q := by
      ext Z
      simp only [S', Finset.mem_image, Finset.mem_filter, mem_upperFilter]
      constructor
      · rintro ⟨Z', ⟨hZ'c, hQ'Z'⟩, rfl⟩
        rcases mem_antimatroidContract_iff.mp hZ'c with ⟨_, hinsZ'⟩
        simp only [f, hinsZ', ↓reduceDIte]
        exact Finset.insert_subset_insert a hQ'Z'
      · intro hQZ
        have haZ : a ∈ Z.val := hQZ (Finset.mem_insert_self a Q')
        have hZ'_mem : Z.val.erase a ∈ antimatroidContract 𝒜 a :=
          mem_antimatroidContract_iff.mpr
            ⟨Finset.notMem_erase a Z.val, (Finset.insert_erase haZ).symm ▸ Z.property⟩
        have hQ'_sub : Q' ⊆ Z.val.erase a := by
          intro u huQ'
          have huZ : u ∈ Z.val := hQZ (Finset.mem_insert_of_mem huQ')
          have hne_a : u ≠ a := fun h => haQ' (h ▸ huQ')
          exact Finset.mem_erase.mpr ⟨hne_a, huZ⟩
        have hins_er : insert a (Z.val.erase a) ∈ 𝒜 :=
          (Finset.insert_erase haZ).symm ▸ Z.property
        refine ⟨Z.val.erase a, ⟨hZ'_mem, hQ'_sub⟩, ?_⟩
        simp only [f, hins_er, ↓reduceDIte]
        exact AntimatroidLattice.ext (Finset.insert_erase haZ)
    change _ = S'.card
    rw [← hf_img, Finset.card_image_of_injOn hf_inj]
  have havoid_pos : 0 < (antimatroidAvoid 𝒜 a).card :=
    Finset.card_pos.mpr ⟨∅, mem_antimatroidAvoid.mpr ⟨h𝒜.empty_mem, by simp⟩⟩
  have hpart := card_antimatroidContract_add_avoid 𝒜 a
  refine ⟨Q, hQ_irr, rfl, ?_⟩
  omega

end AntimatroidWitnessStructure

end TruthMines.UnionClosed
