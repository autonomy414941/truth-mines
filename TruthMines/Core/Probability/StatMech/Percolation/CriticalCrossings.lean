module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TruthMines.Core.Probability.StatMech.Percolation.RussoSeymourWelsh

/-!
# Critical bond percolation on `ℤ²`: crossings and the one-arm probability

At `p = 1 / 2` the squares are crossed with probability at least `1 / 2` by planar duality. So the
Russo–Seymour–Welsh theorem applies on all scales.

* `le_measureReal_crossing_half`, `measureReal_crossing_half_le`: the crossing probabilities of
  rectangles with a given aspect ratio are bounded away from `0` and `1`, uniformly in the size;
* `one_arm_half`: the probability that the cluster of the origin leaves the box `(-n, n)²` is
  between `n ^ (-1 / 2) / 2` and `C n ^ (-α)` for some constants `C` and `α > 0`.

For the lower bound, a crossing of `[0, 2 n] × [0, 2 n - 1]` contains two disjoint arms of length
`n` from a point on the vertical line in the middle, and the van den Berg–Kesten inequality applies.
For the upper bound, consider the annuli between the cubes with radii `m` and `2 m + 2`. An open
path which crosses the annulus crosses one of four rectangles in the short direction. By the first
item and the Harris–FKG inequality, the probability that none of them is crossed is bounded from
below. The crossing events of disjoint annuli are independent.

References: L. Russo, *Z. Wahrsch. Verw. Gebiete* 43 (1978) 39–48; P. D. Seymour and D. J. A. Welsh,
*Ann. Discrete Math.* 3 (1978) 227–245; G. Grimmett, *Percolation*, 2nd ed., Theorem 11.89.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open MeasureTheory ProbabilityTheory unitInterval

/-! ## Crossing probabilities at `p = 1 / 2` -/

section Crossings

variable {p : I} (hp : (p : ℝ) = 1 / 2)

include hp

theorem half_le_measureReal_crossing (n : ℕ) :
    1 / 2 ≤ setBer((integerLattice (Fin 2)).edgeSet, p).real (crossing n n) :=
  (measureReal_crossing_half n hp).ge.trans
    (measureReal_mono (crossing_antitone_left n.le_succ n) (measure_ne_top _ _))

/-- At `p = 1 / 2`, the rectangle `[0, K (n + 1)] × [0, n]` is crossed in the long direction with a
probability which is bounded from below uniformly in `n`. -/
theorem le_measureReal_crossing_half (K n : ℕ) : (1 / 256 : ℝ) ^ (4 * K + 1) ≤
    setBer((integerLattice (Fin 2)).edgeSet, p).real (crossing (K * (n + 1)) n) := by
  set P := setBer((integerLattice (Fin 2)).edgeSet, p)
  by_cases hn : n ≤ 1
  · -- For small `n` extend the crossing step by step.
    have key (j : ℕ) : (1 / 4 : ℝ) ^ (j + 1) ≤ P.real (crossing (n + j) n) := by
      induction j with
      | zero => exact le_trans (by norm_num) (half_le_measureReal_crossing hp n)
      | succ j ih =>
        have h := measureReal_crossing_mul_le j n 1 n p
        rw [measureReal_crossing_half n hp, add_comm j n, add_assoc n j 1] at h
        refine le_trans ?_ h
        calc (1 / 4 : ℝ) ^ (j + 1 + 1) = (1 / 4) ^ (j + 1) * (1 / 2) * (1 / 2) := by ring
          _ ≤ _ := by
            gcongr
            exact half_le_measureReal_crossing hp n
    have hsub := crossing_antitone_left (show K * (n + 1) ≤ n + 2 * K by nlinarith) n
    calc (1 / 256 : ℝ) ^ (4 * K + 1) ≤ (1 / 4) ^ (2 * K + 1) := by
          rw [show (1 / 256 : ℝ) = (1 / 4) ^ 4 by norm_num, ← pow_mul]
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ ≤ P.real (crossing (n + 2 * K) n) := key (2 * K)
      _ ≤ _ := measureReal_mono hsub (measure_ne_top _ _)
  · obtain ⟨r, hr⟩ : ∃ r, r = n / 2 := ⟨_, rfl⟩
    have h := russo_seymour_welsh (n := r) (by omega) (p := p) (δ := 1 / 2) (by norm_num)
      (half_le_measureReal_crossing hp r) (half_le_measureReal_crossing hp (2 * r)) (4 * K)
    calc (1 / 256 : ℝ) ^ (4 * K + 1) ≤ 1 / 2 * ((1 / 2) ^ 6 / 4) ^ (4 * K) := by
          rw [pow_succ, mul_comm, show ((1 / 2 : ℝ) ^ 6 / 4) = 1 / 256 by norm_num]
          gcongr
          norm_num
      _ ≤ P.real (crossing ((4 * K + 2) * r) (2 * r)) := h
      _ ≤ P.real (crossing (K * (n + 1)) (2 * r)) :=
          measureReal_mono (crossing_antitone_left (by nlinarith [show n + 1 ≤ 4 * r by omega]) _)
            (measure_ne_top _ _)
      _ ≤ _ := measureReal_mono (crossing_mono_right _ (by omega)) (measure_ne_top _ _)

/-- At `p = 1 / 2`, the rectangle `[0, n + 1] × [0, K (n + 1)]` is crossed in the short direction
with a probability which is bounded away from `1` uniformly in `n`. -/
theorem measureReal_crossing_half_le (K n : ℕ) :
    setBer((integerLattice (Fin 2)).edgeSet, p).real (crossing (n + 1) (K * (n + 1))) ≤
      1 - (1 / 256 : ℝ) ^ (4 * K + 5) := by
  have hσ : σ p = p := Subtype.ext (by rw [coe_symm_eq, hp]; norm_num)
  have h := measureReal_crossing_add_dual n (K * (n + 1)) p
  rw [hσ] at h
  have h₁ := le_measureReal_crossing_half hp (K + 1) n
  have h₂ : setBer((integerLattice (Fin 2)).edgeSet, p).real (crossing ((K + 1) * (n + 1)) n) ≤
      setBer((integerLattice (Fin 2)).edgeSet, p).real (crossing (K * (n + 1) + 1) n) :=
    measureReal_mono (crossing_antitone_left (by nlinarith) n) (measure_ne_top _ _)
  rw [show 4 * (K + 1) + 1 = 4 * K + 5 by ring] at h₁
  linarith

/-- **The box-crossing property** of critical bond percolation on `ℤ²`: for every aspect ratio `K`,
the crossing probabilities of the rectangles of size `K n × n` in the two directions are bounded
away from `0` and `1`, uniformly in `n`. -/
theorem box_crossing_property_half (K : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n →
    c ≤ setBer((integerLattice (Fin 2)).edgeSet, p).real (crossing (K * n) n) ∧
      setBer((integerLattice (Fin 2)).edgeSet, p).real (crossing n (K * n)) ≤ 1 - c := by
  refine ⟨(1 / 256) ^ (4 * K + 5), by positivity, fun n hn ↦ ⟨?_, ?_⟩⟩
  · refine (le_trans ?_ (le_measureReal_crossing_half hp K n)).trans
      (measureReal_mono (crossing_antitone_left (by nlinarith) n) (measure_ne_top _ _))
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  · obtain ⟨n, rfl⟩ : ∃ l, n = l + 1 := ⟨n - 1, by omega⟩
    exact measureReal_crossing_half_le hp K n

end Crossings

/-! ## Arms and annuli -/

/-- The largest absolute value of a coordinate. -/
def radius (x : Fin 2 → ℤ) : ℤ := max |x 0| |x 1|

theorem mem_cube_iff_radius {n : ℕ} {x : Fin 2 → ℤ} : x ∈ cube (Fin 2) n ↔ radius x ≤ n := by
  rw [mem_cube, Fin.forall_fin_two, radius, max_le_iff]

theorem radius_le_add_one {x y : Fin 2 → ℤ} (h : (integerLattice (Fin 2)).Adj x y) :
    radius y ≤ radius x + 1 := by
  have h₀ := abs_sub_le_one_of_adj h 0
  have h₁ := abs_sub_le_one_of_adj h 1
  simp only [radius, max_def, abs_eq_max_neg] at h₀ h₁ ⊢
  split_ifs at h₀ h₁ ⊢ <;> omega

/-- The annulus `{x | m < |x| ≤ n}` for the norm `radius`. -/
noncomputable def annulus (m n : ℕ) : Finset (Fin 2 → ℤ) :=
  (cube (Fin 2) n).filter fun x ↦ (m : ℤ) < radius x

theorem mem_annulus {m n : ℕ} {x : Fin 2 → ℤ} :
    x ∈ annulus m n ↔ (m : ℤ) < radius x ∧ radius x ≤ n := by
  rw [annulus, Finset.mem_filter, mem_cube_iff_radius, and_comm]

/-- The event that the cluster of the origin contains a point outside the box `(-n, n)²`. -/
def armEvent (n : ℕ) : Set (Set (Sym2 (Fin 2 → ℤ))) :=
  {ω | ∃ y ∈ cluster (integerLattice (Fin 2)) ω 0, ∃ i, (n : ℤ) ≤ |y i|}

/-- The event that an open path crosses the annulus. -/
def annulusCrossing (m n : ℕ) : Set (Set (Sym2 (Fin 2 → ℤ))) :=
  {ω | ∃ x y, radius x = m + 1 ∧ radius y = n ∧
    ConnectedIn (integerLattice (Fin 2)) ω (annulus m n) x y}

theorem mem_armEvent_iff {n : ℕ} {ω : Set (Sym2 (Fin 2 → ℤ))} : ω ∈ armEvent n ↔
    ∃ y, radius y = n ∧ ConnectedIn (integerLattice (Fin 2)) ω (cube (Fin 2) n) 0 y := by
  constructor
  · rintro ⟨y, hy, i, hi⟩
    have hy' : (n : ℤ) ≤ radius y := hi.trans (by fin_cases i <;> simp [radius])
    obtain ⟨z, hz, -, h⟩ := (mem_cluster_iff.1 hy).symm.exists_level (φ := fun x ↦ -radius x)
      (c := -n) (fun a b h ↦ by have := radius_le_add_one h.symm; omega) (by omega)
      (by simp [radius])
    refine ⟨z, by omega, h.symm.mono subset_rfl fun a ha ↦ Finset.mem_coe.2 ?_⟩
    have ha : -(n : ℤ) ≤ -radius a := ha.2
    exact mem_cube_iff_radius.2 (by omega)
  · rintro ⟨y, hy, h⟩
    refine ⟨y, mem_cluster_iff.2 (h.mono subset_rfl (Set.subset_univ _)), ?_⟩
    rcases max_choice |y 0| |y 1| with h' | h'
    · exact ⟨0, (hy.symm.trans h').le⟩
    · exact ⟨1, (hy.symm.trans h').le⟩

theorem armEvent_subset {m n : ℕ} (h : m < n) : armEvent n ⊆ armEvent m ∩ annulusCrossing m n := by
  intro ω hω
  refine ⟨?_, ?_⟩
  · obtain ⟨y, hy, i, hi⟩ := hω
    exact ⟨y, hy, i, le_trans (by exact_mod_cast h.le) hi⟩
  · obtain ⟨y, hy, hy'⟩ := mem_armEvent_iff.1 hω
    obtain ⟨x, hx, -, hxy⟩ := hy'.exists_level (φ := radius) (c := m + 1)
      (fun a b h ↦ radius_le_add_one h) (by simp [radius]; omega) (by omega)
    refine ⟨x, y, hx, hy, hxy.mono subset_rfl fun a ha ↦ Finset.mem_coe.2 (mem_annulus.2 ?_)⟩
    have h₁ := mem_cube_iff_radius.1 (Finset.mem_coe.1 ha.1)
    have h₂ : (m : ℤ) + 1 ≤ radius a := ha.2
    omega

theorem dependsOn_armEvent (n : ℕ) : DependsOn (coordEvent (armEvent n))
    {e ∈ edgesMeeting (integerLattice (Fin 2)) (cube (Fin 2) n) | ∀ z ∈ e, z ∈ cube (Fin 2) n} :=
  dependsOn_coordEvent_iff.2 fun _ _ H ↦ by
    rw [mem_armEvent_iff, mem_armEvent_iff]
    exact exists_congr fun y ↦ and_congr_right fun _ ↦
      dependsOn_coordEvent_iff.1 (dependsOn_connectedIn _ 0 y) H

theorem dependsOn_annulusCrossing (m n : ℕ) : DependsOn (coordEvent (annulusCrossing m n))
    {e ∈ edgesMeeting (integerLattice (Fin 2)) (annulus m n) | ∀ z ∈ e, z ∈ annulus m n} :=
  dependsOn_coordEvent_iff.2 fun _ _ H ↦ exists₂_congr fun x y ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ dependsOn_coordEvent_iff.1 (dependsOn_connectedIn _ x y) H

theorem measurableSet_armEvent (n : ℕ) : MeasurableSet (armEvent n) :=
  measurableSet_of_dependsOn (F := edgesMeeting _ (cube (Fin 2) n))
    ((dependsOn_armEvent n).mono fun _ h ↦ h.1)

/-- An arm to distance `n` contains an arm to distance `m < n` and a crossing of the annulus between
these distances, and the last two events are independent. -/
theorem measureReal_armEvent_le {m n : ℕ} (h : m < n) (p : I) :
    setBer((integerLattice (Fin 2)).edgeSet, p).real (armEvent n) ≤
      setBer((integerLattice (Fin 2)).edgeSet, p).real (armEvent m) *
        setBer((integerLattice (Fin 2)).edgeSet, p).real (annulusCrossing m n) := by
  classical
  rw [← measureReal_inter_of_dependsOn
    (E := (edgesMeeting _ (cube (Fin 2) m)).filter fun e ↦ ∀ z ∈ e, z ∈ cube (Fin 2) m)
    (F := (edgesMeeting _ (annulus m n)).filter fun e ↦ ∀ z ∈ e, z ∈ annulus m n)
    ((dependsOn_armEvent m).mono fun e he ↦ by simpa using he)
    ((dependsOn_annulusCrossing m n).mono fun e he ↦ by simpa using he)]
  · exact measureReal_mono (armEvent_subset h) (measure_ne_top _ _)
  · refine Finset.disjoint_left.2 fun e he he' ↦ ?_
    induction e with | _ x y
    have h₁ := mem_cube_iff_radius.1 ((Finset.mem_filter.1 he).2 x (by simp))
    have h₂ := (mem_annulus.1 ((Finset.mem_filter.1 he').2 x (by simp))).1
    omega

/-- The crossings in the short direction of the four rectangles which cover the annulus. -/
private def side (m n : ℕ) : Fin 2 × Bool → Set (Set (Sym2 (Fin 2 → ℤ)))
  | (0, true) => boxCrossing 0 ![(m : ℤ) + 1, -n] ![(n : ℤ), n]
  | (0, false) => boxCrossing 0 ![-(n : ℤ), -n] ![-((m : ℤ) + 1), n]
  | (1, true) => boxCrossing 1 ![-(n : ℤ), m + 1] ![(n : ℤ), n]
  | (1, false) => boxCrossing 1 ![-(n : ℤ), -n] ![(n : ℤ), -(m + 1)]

private theorem measurableSet_side (m n : ℕ) :
    ∀ q, MeasurableSet (side m n q) ∧ IsUpperSet (side m n q)
  | (0, true) => ⟨measurableSet_boxCrossing _ _ _, isUpperSet_boxCrossing _ _ _⟩
  | (0, false) => ⟨measurableSet_boxCrossing _ _ _, isUpperSet_boxCrossing _ _ _⟩
  | (1, true) => ⟨measurableSet_boxCrossing _ _ _, isUpperSet_boxCrossing _ _ _⟩
  | (1, false) => ⟨measurableSet_boxCrossing _ _ _, isUpperSet_boxCrossing _ _ _⟩

private theorem measureReal_side {m n k : ℕ} (h : n = m + 1 + k) (p : I) :
    ∀ q, setBer((integerLattice (Fin 2)).edgeSet, p).real (side m n q) =
      setBer((integerLattice (Fin 2)).edgeSet, p).real (crossing k (2 * n))
  | (0, true) => measureReal_boxCrossing_zero (by simp; omega) (by simp; omega) p
  | (0, false) => measureReal_boxCrossing_zero (by simp; omega) (by simp; omega) p
  | (1, true) => measureReal_boxCrossing_one (by simp; omega) (by simp; omega) p
  | (1, false) => measureReal_boxCrossing_one (by simp; omega) (by simp; omega) p

/-- A path which crosses an annulus crosses one of four rectangles in the short direction. -/
private theorem annulusCrossing_subset {m n : ℕ} (h : m < n) :
    annulusCrossing m n ⊆ ⋃ q ∈ (Finset.univ : Finset (Fin 2 × Bool)), side m n q := by
  rintro ω ⟨x, y, hx, hy, hxy⟩
  have hx₀ := abs_le.1 ((le_max_left |x 0| |x 1|).trans_eq hx)
  have hx₁ := abs_le.1 ((le_max_right |x 0| |x 1|).trans_eq hx)
  have hmem {a : Fin 2 → ℤ} (ha : a ∈ (annulus m n : Set (Fin 2 → ℤ))) :
      (-(n : ℤ) ≤ a 0 ∧ a 0 ≤ n) ∧ -(n : ℤ) ≤ a 1 ∧ a 1 ≤ n := by
    have := (mem_annulus.1 (Finset.mem_coe.1 ha)).2
    exact ⟨abs_le.1 ((le_max_left _ _).trans this), abs_le.1 ((le_max_right _ _).trans this)⟩
  suffices H : ∃ q, ω ∈ side m n q by
    obtain ⟨q, hq⟩ := H
    exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_univ q)) hq
  have hy' : y 0 = n ∨ y 0 = -n ∨ y 1 = n ∨ y 1 = -n := by
    rcases max_choice |y 0| |y 1| with h' | h' <;>
    · have h' := h'.symm.trans hy
      rcases abs_choice (y 0) with h₀ | h₀ <;> rcases abs_choice (y 1) with h₁ | h₁ <;> omega
  rcases hy' with hy' | hy' | hy' | hy'
  · obtain ⟨z, hz, -, hzy⟩ := hxy.exists_ge 0 (c := m + 1) hx₀.2 (by omega)
    refine ⟨(0, true), z, y, hz, hy', hzy.mono subset_rfl fun a ha ↦ mem_Icc_two.2 ?_⟩
    have h₁ := hmem ha.1
    have h₂ : (m : ℤ) + 1 ≤ a 0 := ha.2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  · obtain ⟨z, hz, -, hzy⟩ := hxy.exists_le 0 (c := -(m + 1)) hx₀.1 (by omega)
    refine ⟨(0, false), y, z, hy', hz, hzy.symm.mono subset_rfl fun a ha ↦ mem_Icc_two.2 ?_⟩
    have h₁ := hmem ha.1
    have h₂ : a 0 ≤ -((m : ℤ) + 1) := ha.2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  · obtain ⟨z, hz, -, hzy⟩ := hxy.exists_ge 1 (c := m + 1) hx₁.2 (by omega)
    refine ⟨(1, true), z, y, hz, hy', hzy.mono subset_rfl fun a ha ↦ mem_Icc_two.2 ?_⟩
    have h₁ := hmem ha.1
    have h₂ : (m : ℤ) + 1 ≤ a 1 := ha.2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  · obtain ⟨z, hz, -, hzy⟩ := hxy.exists_le 1 (c := -(m + 1)) hx₁.1 (by omega)
    refine ⟨(1, false), y, z, hy', hz, hzy.symm.mono subset_rfl fun a ha ↦ mem_Icc_two.2 ?_⟩
    have h₁ := hmem ha.1
    have h₂ : a 1 ≤ -((m : ℤ) + 1) := ha.2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    omega

/-! ## The one-arm probability at `p = 1 / 2` -/

/-- At `p = 1 / 2`, an annulus of aspect ratio about `2` is crossed with a probability which is
bounded away from `1`. -/
theorem measureReal_annulusCrossing_le {p : I} (hp : (p : ℝ) = 1 / 2) (m : ℕ) :
    setBer((integerLattice (Fin 2)).edgeSet, p).real (annulusCrossing m (2 * m + 2)) ≤
      1 - (1 / 256 : ℝ) ^ 84 := by
  set P := setBer((integerLattice (Fin 2)).edgeSet, p)
  have h₁ := prod_measureReal_compl_le (u := (integerLattice (Fin 2)).edgeSet)
    (Finset.univ : Finset (Fin 2 × Bool)) (fun q ↦ (measurableSet_side m (2 * m + 2) q).1)
    (fun q ↦ (measurableSet_side m (2 * m + 2) q).2) p
  have h₂ (q : Fin 2 × Bool) : (1 / 256 : ℝ) ^ 21 ≤ P.real (side m (2 * m + 2) q)ᶜ := by
    rw [probReal_compl_eq_one_sub (measurableSet_side _ _ q).1,
      measureReal_side (k := m + 1) (by ring) p q, show 2 * (2 * m + 2) = 4 * (m + 1) by ring]
    linarith [measureReal_crossing_half_le hp 4 m]
  have h₃ : ((1 / 256 : ℝ) ^ 21) ^ 4 ≤ ∏ q : Fin 2 × Bool, P.real (side m (2 * m + 2) q)ᶜ := by
    refine le_trans (le_of_eq ?_)
      (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun q _ ↦ h₂ q)
    rw [Finset.prod_const]
    rfl
  have h₄ : MeasurableSet (⋃ q ∈ (Finset.univ : Finset (Fin 2 × Bool)), side m (2 * m + 2) q) :=
    Finset.measurableSet_biUnion _ fun q _ ↦ (measurableSet_side _ _ q).1
  have h₅ : P.real (annulusCrossing m (2 * m + 2)) ≤ _ :=
    measureReal_mono (annulusCrossing_subset (by omega)) (measure_ne_top _ _)
  rw [probReal_compl_eq_one_sub h₄] at h₁
  rw [← pow_mul] at h₃
  linarith [h₃.trans h₁]

/-- A walk of open edges is a path in the configuration which consists of its edges. -/
private theorem mem_cluster_edges {ω : Set (Sym2 (Fin 2 → ℤ))} {x y : Fin 2 → ℤ}
    (w : (openGraph (integerLattice (Fin 2)) ω).Walk x y) :
    y ∈ cluster (integerLattice (Fin 2)) (w.edges.toFinset : Set (Sym2 (Fin 2 → ℤ))) x := by
  refine ⟨w.transfer _ fun e he ↦ ?_⟩
  have h := w.edges_subset_edgeSet he
  induction e
  exact openGraph_adj.2 ⟨(openGraph_adj.1 h).1, by simpa using he⟩

/-- A crossing of `[0, 2 n] × [0, N]` contains two disjoint arms of length `n` from one of the
`N + 1` points on the vertical line in the middle. So the van den Berg–Kesten inequality gives an
upper bound for the crossing probability. -/
theorem measureReal_crossing_le_armEvent_sq (n N : ℕ) (p : I) :
    setBer((integerLattice (Fin 2)).edgeSet, p).real (crossing (2 * n) N) ≤
      (N + 1) * setBer((integerLattice (Fin 2)).edgeSet, p).real (armEvent n) ^ 2 := by
  set P := setBer((integerLattice (Fin 2)).edgeSet, p) with hP
  let A (j : ℕ) : Set (Set (Sym2 (Fin 2 → ℤ))) :=
    {ω | Sym2.map (latticeShift ![(n : ℤ), j]) ⁻¹' ω ∈ armEvent n}
  have hup : IsUpperSet (armEvent n) := fun ω ω' h ⟨y, hy, hi⟩ ↦ ⟨y, cluster_mono h 0 hy, hi⟩
  have hA (j : ℕ) : IsUpperSet (A j) := fun ω ω' h h' ↦ hup (Set.preimage_mono h) h'
  have hPA (j : ℕ) : P.real (A j) = P.real (armEvent n) :=
    congrArg ENNReal.toReal (setBernoulli_preimage_automorphism _ (measurableSet_armEvent n) p)
  have harm {j : ℕ} {y : Fin 2 → ℤ} {η : Set (Sym2 (Fin 2 → ℤ))} (hy : (n : ℤ) ≤ |y 0 - n|)
      (h : y ∈ cluster (integerLattice (Fin 2)) η ![(n : ℤ), j]) : η ∈ A j := by
    refine ⟨y - ![(n : ℤ), j], (mem_cluster_map _).1 ?_, 0, by simpa using hy⟩
    rwa [latticeShift_apply, latticeShift_apply, zero_add, sub_add_cancel]
  have hsub : crossing (2 * n) N ⊆ ⋃ j ∈ Finset.range (N + 1), disjointOccurrence (A j) (A j) := by
    classical
    rintro ω ⟨i, i', w, hw⟩
    let q := w.toPath
    obtain ⟨z, hz, hxz, -⟩ := ConnectedIn.exists_ge 0 (c := n) (S := {v | v ∈ q.1.support})
      ⟨q.1, fun _ h ↦ h⟩ (by simp) (by simp; omega)
    have hzq : z ∈ q.1.support := hxz.right_mem
    have hzR := mem_Icc_two.1 (Finset.mem_coe.1 (hw z (w.support_toPath_subset_support hzq)))
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hzR
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le hzR.1.2
    obtain rfl : z = ![(n : ℤ), j] := by ext l; fin_cases l <;> simp [hz, hj]
    have hnd : (q.1.takeUntil _ hzq).edges.Disjoint (q.1.dropUntil _ hzq).edges := by
      have h := q.2.isTrail.edges_nodup
      rw [← q.1.take_spec hzq, SimpleGraph.Walk.edges_append] at h
      exact List.disjoint_of_nodup_append h
    have hω {x y : Fin 2 → ℤ} (r : (openGraph (integerLattice (Fin 2)) ω).Walk x y) :
        (r.edges.toFinset : Set (Sym2 (Fin 2 → ℤ))) ⊆ ω := fun e he ↦ by
      have h := r.edges_subset_edgeSet (by simpa using he)
      induction e
      exact (openGraph_adj.1 h).2
    refine Set.mem_biUnion (x := j) (by simp at hzR ⊢; omega)
      ((mem_disjointOccurrence_iff (hA j) (hA j)).2 ⟨_, _, ?_, hω (q.1.takeUntil _ hzq),
        hω (q.1.dropUntil _ hzq), ?_, ?_⟩)
    · exact Finset.disjoint_left.2 fun e he he' ↦
        hnd (List.mem_toFinset.1 he) (List.mem_toFinset.1 he')
    · exact harm (by simp) (mem_cluster_comm.1 (mem_cluster_edges _))
    · exact harm (by simp; rw [show (2 * n - n : ℤ) = n by ring, Nat.abs_cast])
        (mem_cluster_edges _)
  calc P.real (crossing (2 * n) N) ≤ ∑ j ∈ Finset.range (N + 1),
        P.real (disjointOccurrence (A j) (A j)) :=
        (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
    _ ≤ ∑ _j ∈ Finset.range (N + 1), P.real (armEvent n) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
        rw [sq, ← hPA j]
        exact bk_inequality (hA j) (hA j) p
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        rfl

/-- **Power-law bounds for the one-arm probability** at `p = 1 / 2` on `ℤ²`. The probability that
the cluster of the origin contains a point outside the box `(-n, n)²` is at least `n ^ (-1 / 2) / 2`
and at most `C n ^ (-α)`, where `α > 0` and `C` do not depend on `n`. -/
theorem one_arm_half {p : I} (hp : (p : ℝ) = 1 / 2) : ∃ α C : ℝ, 0 < α ∧ ∀ n : ℕ, 1 ≤ n →
    1 / 2 * (n : ℝ) ^ (-(1 / 2) : ℝ) ≤ setBer((integerLattice (Fin 2)).edgeSet, p).real
        {ω | ∃ y ∈ cluster (integerLattice (Fin 2)) ω 0, ∃ i, (n : ℤ) ≤ |y i|} ∧
      setBer((integerLattice (Fin 2)).edgeSet, p).real
        {ω | ∃ y ∈ cluster (integerLattice (Fin 2)) ω 0, ∃ i, (n : ℤ) ≤ |y i|} ≤
          C * (n : ℝ) ^ (-α) := by
  set P := setBer((integerLattice (Fin 2)).edgeSet, p)
  set ρ : ℝ := 1 - (1 / 256 : ℝ) ^ 84 with hρ
  have hρ₀ : 0 < ρ := sub_pos.2 (pow_lt_one₀ (by norm_num) (by norm_num) (by norm_num))
  have hρ₁ : ρ < 1 := sub_lt_self _ (by positivity)
  -- The radii `0, 2, 6, 14, …`.
  have key (k : ℕ) : P.real (armEvent (2 ^ (k + 1) - 2)) ≤ ρ ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h2 : 2 ≤ 2 ^ (k + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := k); omega
      have e : 2 ^ (k + 1 + 1) - 2 = 2 * (2 ^ (k + 1) - 2) + 2 := by rw [pow_succ]; omega
      rw [e, pow_succ]
      exact (measureReal_armEvent_le (by omega) p).trans (mul_le_mul ih
        (measureReal_annulusCrossing_le hp _) measureReal_nonneg (pow_nonneg hρ₀.le k))
  refine ⟨-Real.logb 2 ρ, 4 ^ (-Real.logb 2 ρ), neg_pos.2 (Real.logb_neg one_lt_two hρ₀ hρ₁),
    fun n hn ↦ ⟨?_, ?_⟩⟩
  · have h := measureReal_crossing_le_armEvent_sq n (2 * n - 1) p
    have h' := measureReal_crossing_half (2 * n - 1) hp
    rw [show 2 * n - 1 + 1 = 2 * n by omega] at h'
    have hN : ((2 * n - 1 : ℕ) : ℝ) + 1 = 2 * n := by
      exact_mod_cast (by omega : 2 * n - 1 + 1 = 2 * n)
    rw [h', hN] at h
    have hn₀ : (0 : ℝ) < n := by exact_mod_cast hn
    refine (sq_le_sq₀ (by positivity) measureReal_nonneg).1 ?_
    change _ ≤ P.real (armEvent n) ^ 2
    have e : ((n : ℝ) ^ (-(1 / 2) : ℝ)) ^ 2 = (n : ℝ)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn₀.le, ← Real.rpow_neg_one]
      norm_num
    rw [mul_pow, e, ← div_eq_mul_inv, div_le_iff₀ hn₀]
    linarith
  · obtain ⟨k, hk⟩ : ∃ k, Nat.log 2 (n + 2) = k + 1 :=
      Nat.exists_eq_succ_of_ne_zero (Nat.log_pos one_lt_two (by omega)).ne'
    have hk₁ : 2 ^ (k + 1) ≤ n + 2 := hk ▸ Nat.pow_log_le_self 2 (by omega)
    have hk₂ : n + 2 < 2 ^ (k + 2) := by
      have := Nat.lt_pow_succ_log_self one_lt_two (n + 2)
      rwa [hk] at this
    have hsub : armEvent n ⊆ armEvent (2 ^ (k + 1) - 2) := fun ω ⟨y, hy, i, hi⟩ ↦
      ⟨y, hy, i, le_trans (by exact_mod_cast (by omega : 2 ^ (k + 1) - 2 ≤ n)) hi⟩
    have hn₀ : (0 : ℝ) < n := by exact_mod_cast hn
    have hk₃ : (n : ℝ) / 4 ≤ 2 ^ k := by
      have : (n : ℝ) + 2 < 2 ^ (k + 2) := by exact_mod_cast hk₂
      rw [pow_add] at this
      linarith
    change P.real (armEvent n) ≤ _
    calc P.real (armEvent n) ≤ ρ ^ k :=
          (measureReal_mono hsub (measure_ne_top _ _)).trans (key k)
      _ = ((2 : ℝ) ^ k) ^ Real.logb 2 ρ := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_comm,
            Real.rpow_mul zero_le_two, Real.rpow_logb zero_lt_two (by norm_num) hρ₀]
      _ ≤ ((n : ℝ) / 4) ^ Real.logb 2 ρ := Real.rpow_le_rpow_of_nonpos (by positivity) hk₃
          (Real.logb_neg one_lt_two hρ₀ hρ₁).le
      _ = _ := by
          rw [Real.div_rpow hn₀.le (by norm_num), neg_neg, Real.rpow_neg (by norm_num),
            div_eq_inv_mul]

end TruthMines.Core.Probability.StatMech
