module

public import TruthMines.Core.Probability.StatMech.TriangularLattice.RussoSeymourWelsh

/-!
# The one-arm estimate on the triangular lattice

For critical site percolation on the triangular lattice, the probability that a hexagon of radius
`r` is joined to distance `R` by an open path is small if `R / r` is large.

* `hexNorm`: the graph distance to the origin;
* `measureReal_arm_le_pow`: the probability of an arm decays geometrically in the number of scales;
* `one_arm_triangular`: it is at most `ε` if `R ≥ Λ r`, where `Λ` depends only on `ε`.

An arm which crosses the annulus between two hexagons crosses one of six parallelograms of
sidelengths `4 m` and `16 m` in the short direction. By the Russo–Seymour–Welsh theorem and the
Harris inequality all six are blocked by closed paths with a probability which is bounded from
below, and disjoint annuli are independent.

Reference: G. Grimmett, *Percolation*, 2nd ed., Section 11.7.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech.TriangularLattice

open MeasureTheory ProbabilityTheory unitInterval

variable {ω : Set (ℤ × ℤ)} {x y z : ℤ × ℤ} {p : I} {r R : ℤ}

/-- The graph distance of `x` to the origin in the triangular lattice. -/
def hexNorm (x : ℤ × ℤ) : ℤ := max |x.1| (max |x.2| |x.1 - x.2|)

theorem hexNorm_le_iff : hexNorm x ≤ r ↔
    (-r ≤ x.1 ∧ x.1 ≤ r) ∧ (-r ≤ x.2 ∧ x.2 ≤ r) ∧ -r ≤ x.1 - x.2 ∧ x.1 - x.2 ≤ r := by
  simp only [hexNorm, max_le_iff, abs_le]

theorem hexNorm_le_of_adj (h : triangular.Adj x y) : hexNorm y ≤ hexNorm x + 1 := by
  have h₁ := hexNorm_le_iff.1 (le_refl (hexNorm x))
  have h₂ := triangular_adj.1 h
  rw [hexNorm_le_iff]
  omega

/-- A site at distance `r` lies on one of the six sides of the hexagon of radius `r`. -/
theorem hexNorm_eq (h : hexNorm x = r) : x.1 = r ∨ x.1 - x.2 = r ∨ x.2 = -r ∨ x.1 = -r ∨
    x.1 - x.2 = -r ∨ x.2 = r := by
  have h₁ := hexNorm_le_iff.1 h.le
  by_contra! h'
  have h₂ : hexNorm x ≤ r - 1 := hexNorm_le_iff.2 (by omega)
  omega

/-- The rotation by a sixth of a full turn about the origin. -/
def sixthTurn : triangular ≃g triangular where
  toFun x := (x.1 - x.2, x.1)
  invFun x := (x.2, x.2 - x.1)
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  map_rel_iff' := by
    intro x y
    simp only [Equiv.coe_fn_mk, triangular_adj]
    constructor <;> rintro (h | h | h | h | h | h) <;> omega

@[simp] theorem sixthTurn_apply (x : ℤ × ℤ) : sixthTurn x = (x.1 - x.2, x.1) := rfl

theorem hexNorm_sixthTurn (x : ℤ × ℤ) : hexNorm (sixthTurn x) = hexNorm x := by
  refine le_antisymm (hexNorm_le_iff.2 ?_) (hexNorm_le_iff.2 ?_)
  · have := hexNorm_le_iff.1 (le_refl (hexNorm x))
    simp only [sixthTurn_apply]; omega
  · have := hexNorm_le_iff.1 (le_refl (hexNorm (sixthTurn x)))
    simp only [sixthTurn_apply] at this ⊢; omega

/-- The powers of `sixthTurn`. -/
def turn : ℕ → (triangular ≃g triangular)
  | 0 => RelIso.refl _
  | k + 1 => sixthTurn.trans (turn k)

theorem turn_succ (k : ℕ) (x : ℤ × ℤ) : turn (k + 1) x = turn k (sixthTurn x) := rfl

theorem hexNorm_turn (k : ℕ) (x : ℤ × ℤ) : hexNorm (turn k x) = hexNorm x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [turn_succ, ih, hexNorm_sixthTurn]

theorem exists_turn (h : hexNorm x = r) : ∃ k < 6, (turn k x).1 = r := by
  rcases hexNorm_eq h with h | h | h | h | h | h
  exacts [⟨0, by norm_num, h⟩, ⟨1, by norm_num, h⟩,
    ⟨2, by norm_num, by change x.1 - x.2 - x.1 = r; omega⟩,
    ⟨3, by norm_num, by change x.1 - x.2 - x.1 - (x.1 - x.2) = r; omega⟩,
    ⟨4, by norm_num, by
      change x.1 - x.2 - x.1 - (x.1 - x.2) - (x.1 - x.2 - x.1) = r; omega⟩,
    ⟨5, by norm_num, by
      change x.1 - x.2 - x.1 - (x.1 - x.2) - (x.1 - x.2 - x.1) -
        (x.1 - x.2 - x.1 - (x.1 - x.2)) = r; omega⟩]

/-! ## Arms -/

/-- The hexagonal annulus with the radii `r` and `R` about the origin. -/
def annulus (r R : ℤ) : Set (ℤ × ℤ) := {v | r ≤ hexNorm v ∧ hexNorm v ≤ R}

/-- There is an open path which crosses the annulus. -/
def arm (r R : ℤ) : Set (Set (ℤ × ℤ)) :=
  {ω | ∃ y z, hexNorm y = r ∧ hexNorm z = R ∧ Joined (annulus r R ∩ ω) y z}

theorem finite_annulus (r R : ℤ) : (annulus r R).Finite :=
  (finite_box (-R, -R) (R, R)).subset fun v hv ↦ mem_box.2 (by
    have := hexNorm_le_iff.1 hv.2
    omega)

theorem dependsOn_arm (r R : ℤ) : DependsOn (coordEvent (arm r R)) (annulus r R) :=
  dependsOn_of_inter fun ω ↦ by simp only [arm, Set.mem_ofPred_eq, ← Set.inter_assoc,
    Set.inter_self]

theorem measurableSet_arm (r R : ℤ) : MeasurableSet (arm r R) :=
  measurableSet_of_finite (finite_annulus r R) (dependsOn_arm r R)

/-- A path from the inner to the outer boundary crosses the annulus. -/
theorem mem_arm (h : Joined ω y z) (hy : hexNorm y ≤ r) (hrR : r ≤ R) (hz : R ≤ hexNorm z) :
    ω ∈ arm r R := by
  obtain ⟨y', z', hy', hz', h'⟩ := Joined.exists_slab h (fun _ _ ↦ hexNorm_le_of_adj) hy hrR hz
  exact ⟨y', z', hy', hz', h'.mono subset_rfl fun v hv ↦ ⟨hv.2, hv.1⟩⟩

theorem arm_subset {r' R' : ℤ} (hr : r ≤ r') (hr' : r' ≤ R') (hR : R' ≤ R) :
    arm r R ⊆ arm r' R' := fun _ ⟨_, _, hy, hz, h⟩ ↦
  mem_arm (h.mono subset_rfl Set.inter_subset_right) (hy.trans_le hr) hr' (hR.trans hz.ge)

/-- An arm crosses one of six parallelograms in the short direction. -/
theorem arm_subset_iUnion {m : ℤ} (hm : 0 < m) : arm (4 * m) (8 * m) ⊆ ⋃ k ∈ Finset.range 6,
    {ω | (turn k).symm ⁻¹' ω ∈ crossingH (4 * m, -(8 * m)) (8 * m, 8 * m)} := by
  rintro ω ⟨y, z, hy, hz, h⟩
  obtain ⟨k, hk, hkz⟩ := exists_turn hz
  have hky := hexNorm_le_iff.1 ((hexNorm_turn k y).trans hy).le
  have h' : Joined (annulus (4 * m) (8 * m) ∩ (turn k).symm ⁻¹' ω) (turn k y) (turn k z) :=
    Joined.map (turn k) h fun v hv ↦ ⟨by
      simpa only [annulus, Set.mem_ofPred_eq, hexNorm_turn] using hv.1, by simpa using hv.2⟩
  obtain ⟨y', z', hy', hz', h''⟩ := Joined.exists_slab h' (φ := Prod.fst)
    (fun _ _ ↦ fst_le_of_adj) (p := 4 * m) (q := 8 * m) hky.1.2 (by omega) hkz.ge
  refine Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hk)) ⟨y', z', hy', hz',
    h''.mono subset_rfl fun v ⟨⟨hv, hvω⟩, hv'⟩ ↦ ⟨mem_box.2 ?_, hvω⟩⟩
  have := hexNorm_le_iff.1 hv.2
  simp only [Set.mem_ofPred_eq] at hv'
  omega

/-- The probability of an arm which crosses an annulus of a fixed shape is bounded away from
one. -/
theorem exists_measureReal_arm_le : ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ (p : I), (p : ℝ) = 1 / 2 →
    ∀ m : ℤ, 0 < m → setBer(Set.univ, p).real (arm (4 * m) (8 * m)) ≤ q := by
  obtain ⟨c, hc, h⟩ := russo_seymour_welsh_triangular 16
  have hc₁ : c ≤ 1 := (h ⟨1 / 2, by norm_num, by norm_num⟩ rfl 1 one_pos).trans measureReal_le_one
  refine ⟨1 - c ^ 6, by linarith [pow_le_one₀ (n := 6) hc.le hc₁], by linarith [pow_pos hc 6],
    fun p hp m hm ↦ ?_⟩
  set P := setBer((Set.univ : Set (ℤ × ℤ)), p)
  let H := crossingH (4 * m, -(8 * m)) (8 * m, 8 * m)
  let A : ℕ → Set (Set (ℤ × ℤ)) := fun k ↦ {ω | (turn k).symm ⁻¹' ω ∈ H}
  have hHm : MeasurableSet H := measurableSet_crossingH _ _
  have hAm (k : ℕ) : MeasurableSet (A k) := measurableSet_preimage _ hHm
  have hA (k : ℕ) : c ≤ P.real (A k)ᶜ := by
    rw [probReal_compl_eq_one_sub (hAm k), measureReal_preimage _ hHm]
    have h₁ := measureReal_crossingH_add_crossingV (u := (4 * m, -(8 * m))) (v := (8 * m, 8 * m))
      hp ⟨by simp only; omega, by simp only; omega⟩
    have h₂ := measureReal_crossingV_translation (p := p) (0, 0) (4 * m, 16 * m) (4 * m, -(8 * m))
    simp only [translation_apply, zero_add] at h₂
    rw [show 4 * m + 4 * m = 8 * m by ring, show 16 * m + -(8 * m) = 8 * m by ring] at h₂
    have h₃ := h p hp m hm
    push_cast at h₃
    linarith
  have h₁ := prod_measureReal_compl_le (u := Set.univ) (Finset.range 6) hAm (fun k ω ω' hω h ↦
    isUpperSet_crossingH _ _ (Set.preimage_mono hω) h) p
  have h₂ : c ^ 6 ≤ ∏ k ∈ Finset.range 6, P.real (A k)ᶜ := by
    calc c ^ 6 = ∏ k ∈ Finset.range 6, c := by simp
      _ ≤ _ := by gcongr with k; exact hA k
  have h₃ := probReal_compl_eq_one_sub (μ := P)
    (Finset.measurableSet_biUnion (Finset.range 6) fun k _ ↦ hAm k)
  have h₄ := measureReal_mono (μ := P) (arm_subset_iUnion hm) (measure_ne_top _ _)
  change _ ≤ P.real (⋃ k ∈ Finset.range 6, A k) at h₄
  linarith [h₂.trans h₁]

/-- The probability of an arm decays geometrically in the number of scales. -/
theorem measureReal_arm_le_pow : ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ (p : I), (p : ℝ) = 1 / 2 →
    ∀ (k : ℕ) (r R : ℤ), 0 < r → 3 ^ (k + 1) * r ≤ R →
      setBer(Set.univ, p).real (arm r R) ≤ q ^ k := by
  obtain ⟨q, hq, hq₁, h⟩ := exists_measureReal_arm_le
  refine ⟨q, hq, hq₁, fun p hp k r R hr hR ↦ ?_⟩
  set P := setBer((Set.univ : Set (ℤ × ℤ)), p)
  induction k generalizing R with
  | zero => simp
  | succ k ih =>
    have h₁ : (0 : ℤ) < 3 ^ k * r := by positivity
    have h₂ : (3 : ℤ) ^ (k + 1 + 1) * r = 9 * (3 ^ k * r) := by ring
    have h₃ : (3 : ℤ) ^ (k + 1) * r = 3 * (3 ^ k * r) := by ring
    have h₄ : (1 : ℤ) ≤ 3 ^ k := one_le_pow₀ (by norm_num)
    have h₅ : r ≤ 3 ^ k * r := le_mul_of_one_le_left hr.le h₄
    set s := 3 ^ k * r
    calc P.real (arm r R) ≤ P.real (arm r (3 * s) ∩ arm (4 * s) (8 * s)) :=
          measureReal_mono (Set.subset_inter (arm_subset le_rfl (by omega) (by omega))
            (arm_subset (by omega) (by omega) (by omega)))
      _ = P.real (arm r (3 * s)) * P.real (arm (4 * s) (8 * s)) :=
          measureReal_inter_of_disjoint (finite_annulus _ _) (finite_annulus _ _)
            (dependsOn_arm _ _) (dependsOn_arm _ _) (Set.disjoint_left.2 fun v hv hv' ↦ by
              have h₁ := hv.2
              have h₂ := hv'.1
              omega)
      _ ≤ q ^ k * q := mul_le_mul (ih _ (by omega)) (h p hp s h₁) measureReal_nonneg (by positivity)
      _ = q ^ (k + 1) := (pow_succ q k).symm

/-- **The one-arm estimate.** At `p = 1 / 2`, the probability that there is an open path from
distance `r` to distance `R` is at most `ε` if `R ≥ Λ r`, where `Λ` depends only on `ε`. -/
theorem one_arm_triangular {ε : ℝ} (hε : 0 < ε) : ∃ Λ : ℤ, 1 ≤ Λ ∧ ∀ (p : I), (p : ℝ) = 1 / 2 →
    ∀ r R : ℤ, 0 < r → Λ * r ≤ R → setBer(Set.univ, p).real (arm r R) ≤ ε := by
  obtain ⟨q, hq, hq₁, h⟩ := measureReal_arm_le_pow
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hq₁
  exact ⟨3 ^ (k + 1), one_le_pow₀ (by norm_num), fun p hp r R hr hR ↦
    (h p hp k r R hr hR).trans hk.le⟩

end TruthMines.Core.Probability.StatMech.TriangularLattice
