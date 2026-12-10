import TruthMines.RadoBallCovering.QuaternionRotation

/-!
# The two contact triangles at equality in the planar Jung bound

The sign of the difference of the two squared projection lengths and the
nearest triangle vertex in each plane give 18 open cells. Even on a single
compact convex set of diameter one, assigning one colour to each open cell
can require at least six colours. Points on cell boundaries may be coloured freely.

Write `uᵢ` and `vⱼ` for the two triples of contact points. Take their convex
hull together with one mixed point for each pair `(i,j)`. When `i = j+1`
modulo three, take `(√3 uᵢ - vⱼ)/2`. Otherwise take `(√3 vⱼ - uᵢ)/2`.
Each mixed point is at distance one from the contact with negative coefficient.
Including both choices for one pair would violate the diameter bound.

Select the three first-plane cells with angular labels `(i,i)` and the three
second-plane cells with labels `(j,j+1)` in dominant-plane-first order.
In each plane the three cell closures contain the three contacts. Across planes
the mixed point for each pair lies in one closure and its unit-distance contact
in the other. A shared colour with a uniform diameter bound below one is
therefore impossible for any two of the six cells.
-/

set_option autoImplicit false

namespace TruthMines.BorsukLowDimension.DoubleTriangleSectors

open Set
open TruthMines.RadoBallCovering (mk4 mk4_0 mk4_1 mk4_2 mk4_3)

private abbrev E := EuclideanSpace ℝ (Fin 4)

noncomputable section

/-- The two centred unit equilateral triangles in orthogonal coordinate planes. -/
def contact (b : Bool) (i : Fin 3) : E :=
  let a : ℝ := ![Real.sqrt 3 / 3, -Real.sqrt 3 / 6, -Real.sqrt 3 / 6] i
  let c : ℝ := ![0, 1 / 2, -1 / 2] i
  if b then mk4 0 0 a c else mk4 a c 0 0

/-- Squared length of the projection onto the indicated contact plane. -/
def energy (b : Bool) (x : E) : ℝ :=
  if b then x 2 ^ 2 + x 3 ^ 2 else x 0 ^ 2 + x 1 ^ 2

private def sector (b : Bool) (i : Fin 3) (x : E) : Prop :=
  ∀ k, k ≠ i → inner ℝ (contact b k) x < inner ℝ (contact b i) x

/-- The first angular index is in the plane with the larger projection. -/
def cell (b : Bool) (i j : Fin 3) : Set E :=
  {x | energy (!b) x < energy b x ∧ sector b i x ∧ sector (!b) j x}

/-- The colour table may depend on the body. It constrains only open cells. -/
def Statement : Prop :=
  ∀ K : Set E, IsCompact K → Convex ℝ K →
    (∀ x ∈ K, ‖x‖ ^ 2 ≤ 1 / 3) →
    (∀ b i, contact b i ∈ K) →
    (∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 1) →
    ∃ (colour : E → Fin 5) (table : Bool → Fin 3 → Fin 3 → Fin 5) (d : ℝ),
      d < 1 ∧ (∀ b i j, ∀ x ∈ K, x ∈ cell b i j → colour x = table b i j) ∧
      ∀ x ∈ K, ∀ y ∈ K, colour x = colour y → dist x y ≤ d

private def gram (i j : Fin 3) : ℝ := if i = j then 1 / 3 else -1 / 6

private lemma root_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private lemma inner_four (x y : E) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
  simp [mul_comm, add_assoc]

private lemma contact_inner (b c : Bool) (i j : Fin 3) :
    inner ℝ (contact b i) (contact c j) = if b = c then gram i j else 0 := by
  rw [inner_four]
  cases b <;> cases c <;> fin_cases i <;> fin_cases j <;>
    norm_num [contact, gram, Matrix.cons_val_succ] <;> nlinarith only [root_sq]

private def h : ℝ := Real.sqrt 3 / 2
private lemma h_sq : h ^ 2 = 3 / 4 := by dsimp [h]; nlinarith only [root_sq]
private lemma h_pos : 0 < h := by unfold h; positivity
private lemma h_le : h ≤ 1 := by nlinarith only [h_sq, h_pos]

/-- The three cyclic pairs use a mixed vertex dominated by the first plane.
The six complementary pairs use the second plane. -/
private def owns (b : Bool) (i j : Fin 3) : Prop :=
  if b then j ≠ i + 1 else i = j + 1

private def secondary (b : Bool) (i : Fin 3) : Fin 3 := if b then i + 1 else i

private lemma owns_disjoint {b : Bool} {i j : Fin 3} (ho : owns b i j) :
    ¬ owns (!b) j i := by cases b <;> simpa [owns] using ho

private lemma secondary_ne {b : Bool} {i j : Fin 3} (ho : owns b i j) :
    secondary b i ≠ j := by
  revert ho
  unfold owns secondary
  cases b <;> fin_cases i <;> fin_cases j <;> decide

private def mix (b : Bool) (i j : Fin 3) : E :=
  h • contact b i + (-(1 / 2 : ℝ)) • contact (!b) j

private def vertices : Set E :=
  {x | (∃ b i, x = contact b i) ∨ (∃ b i j, owns b i j ∧ x = mix b i j)}

private def body : Set E := convexHull ℝ vertices

private lemma finite_vertices : vertices.Finite := by
  apply ((finite_range (fun p : Bool × Fin 3 => contact p.1 p.2)).union
    (finite_range (fun p : Bool × Fin 3 × Fin 3 => mix p.1 p.2.1 p.2.2))).subset
  rintro x (⟨b, i, rfl⟩ | ⟨b, i, j, _, rfl⟩)
  · exact Or.inl ⟨(b, i), rfl⟩
  · exact Or.inr ⟨(b, i, j), rfl⟩

private lemma contact_mem (b : Bool) (i : Fin 3) : contact b i ∈ body :=
  subset_convexHull ℝ vertices (Or.inl ⟨b, i, rfl⟩)

private lemma mix_mem {b : Bool} {i j : Fin 3} (ho : owns b i j) : mix b i j ∈ body :=
  subset_convexHull ℝ vertices (Or.inr ⟨b, i, j, ho, rfl⟩)

@[local simp] private lemma contact_sq (b : Bool) (i : Fin 3) : ‖contact b i‖ ^ 2 = 1 / 3 := by
  rw [← real_inner_self_eq_norm_sq, contact_inner]; simp [gram]

private lemma inner_mix_same (b : Bool) (i j k l : Fin 3) :
    inner ℝ (mix b i j) (mix b k l) = h ^ 2 * gram i k + (1 / 4) * gram j l := by
  cases b <;> simp [mix, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, contact_inner] <;> ring

private lemma inner_mix_swap (b : Bool) (i j k l : Fin 3) :
    inner ℝ (mix b i j) (mix (!b) k l) = -h / 2 * (gram i l + gram j k) := by
  cases b <;> simp [mix, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, contact_inner] <;> ring

private lemma mix_sq (b : Bool) (i j : Fin 3) : ‖mix b i j‖ ^ 2 = 1 / 3 := by
  rw [← real_inner_self_eq_norm_sq, inner_mix_same, h_sq]; norm_num [gram]

private lemma vertex_sq {x : E} (hx : x ∈ vertices) : ‖x‖ ^ 2 = 1 / 3 := by
  rcases hx with ⟨b, i, rfl⟩ | ⟨b, i, j, _, rfl⟩
  · exact contact_sq b i
  · exact mix_sq b i j

private lemma body_radius : ∀ x ∈ body, ‖x‖ ^ 2 ≤ 1 / 3 := by
  have hc : body ⊆ Metric.closedBall 0 (Real.sqrt (1 / 3)) := by
    apply convexHull_min _ (convex_closedBall ..)
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, Real.le_sqrt (norm_nonneg _) (by norm_num)]
    exact (vertex_sq hx).le
  intro x hx
  have hn := hc hx
  rw [Metric.mem_closedBall, dist_zero_right, Real.le_sqrt (norm_nonneg _) (by norm_num)] at hn
  exact hn

private lemma contact_mix_bound (b c : Bool) (i k l : Fin 3) :
    -(1 / 6 : ℝ) ≤ inner ℝ (contact b i) (mix c k l) := by
  cases b <;> cases c <;> simp [mix, inner_add_right, real_inner_smul_right, contact_inner, gram]
    <;> split <;> nlinarith only [h_pos, h_le]

private lemma mix_mix_bound {b c : Bool} {i j k l : Fin 3}
    (hw : owns b i j) (hz : owns c k l) :
    -(1 / 6 : ℝ) ≤ inner ℝ (mix b i j) (mix c k l) := by
  by_cases hb : c = b
  · subst c
    rw [inner_mix_same, h_sq]
    unfold gram
    split <;> split <;> norm_num
  · have hc : c = !b := by cases b <;> cases c <;> simp_all
    subst c
    have hn : ¬ (i = l ∧ j = k) := by
      rintro ⟨rfl, rfl⟩
      exact owns_disjoint hw hz
    rw [inner_mix_swap]
    unfold gram
    split <;> split <;> first | tauto | nlinarith only [h_pos, h_le]

private lemma body_diameter {x y : E} (hx : x ∈ body) (hy : y ∈ body) : dist x y ≤ 1 := by
  obtain ⟨u, hu, v, hv, huv⟩ := convexHull_exists_dist_ge2 hx hy
  apply huv.trans
  have hg : -(1 / 6 : ℝ) ≤ inner ℝ u v := by
    rcases hu with ⟨b, i, rfl⟩ | ⟨b, i, j, hw, rfl⟩ <;>
      rcases hv with ⟨c, k, rfl⟩ | ⟨c, k, l, hz, rfl⟩
    · rw [contact_inner]; unfold gram; split <;> (try split) <;> norm_num
    · exact contact_mix_bound ..
    · rw [real_inner_comm]; exact contact_mix_bound ..
    · exact mix_mix_bound hw hz
  have he := norm_sub_sq_real u v
  rw [vertex_sq hu, vertex_sq hv, ← dist_eq_norm_sub] at he
  nlinarith only [hg, he, dist_nonneg (x := u) (y := v)]

private lemma dist_one {x y : E} (hx : ‖x‖ ^ 2 = 1 / 3) (hy : ‖y‖ ^ 2 = 1 / 3)
    (hg : inner ℝ x y = -1 / 6) : dist x y = 1 := by
  have he := norm_sub_sq_real x y
  rw [hx, hy, hg, ← dist_eq_norm_sub] at he
  nlinarith only [he, dist_nonneg (x := x) (y := y)]

private lemma tip_chord (b : Bool) {i j : Fin 3} (hn : i ≠ j) :
    dist (contact b i) (contact b j) = 1 := by
  apply dist_one (contact_sq ..) (contact_sq ..)
  simp [contact_inner, gram, hn]

private lemma mixed_chord (b : Bool) (i j : Fin 3) :
    dist (mix b i j) (contact (!b) j) = 1 := by
  apply dist_one (mix_sq ..) (contact_sq ..)
  cases b <;> norm_num [mix, inner_add_left, real_inner_smul_left, contact_inner, gram]

private def weakSector (b : Bool) (i : Fin 3) (x : E) : Prop :=
  ∀ k, inner ℝ (contact b k) x ≤ inner ℝ (contact b i) x

private lemma segment_sector {b : Bool} {i : Fin 3} {x y : E}
    (hx : weakSector b i x) (hy : sector b i y) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    sector b i (a • x + c • y) := by
  intro k hk
  simp only [inner_add_right, real_inner_smul_right]
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hx k) ha.le)
    (mul_lt_mul_of_pos_left (hy k hk) hc)

private def seed (b : Bool) (i j : Fin 3) : E :=
  (1 / 2 : ℝ) • contact b i + (1 / 2 : ℝ) • contact (!b) j

private lemma seed_mem (b : Bool) (i j : Fin 3) : seed b i j ∈ body :=
  convex_convexHull ℝ vertices (contact_mem b i) (contact_mem (!b) j)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (by norm_num)

private lemma seed_sectors (b : Bool) (i j : Fin 3) :
    sector b i (seed b i j) ∧ sector (!b) j (seed b i j) := by
  cases b <;> constructor <;> intro k hk <;>
    norm_num [seed, inner_add_right, real_inner_smul_right, contact_inner, gram, hk]

private lemma continuous_energy (b : Bool) : Continuous (energy b) := by
  cases b <;> unfold energy <;> dsimp <;> fun_prop

/-- Moving toward the midpoint of the two sector contacts breaks every angular
tie. Strict dominance at the endpoint persists on a neighbourhood. -/
private lemma approach_cell {b : Bool} {i j : Fin 3} {x : E} (hx : x ∈ body)
    (he : energy (!b) x < energy b x) (hi : weakSector b i x) (hj : weakSector (!b) j x) :
    x ∈ closure (body ∩ cell b i j) := by
  have hseg : x ∈ closure (openSegment ℝ x (seed b i j)) :=
    segment_subset_closure_openSegment (left_mem_segment ..)
  have hopen : IsOpen {y : E | energy (!b) y < energy b y} :=
    isOpen_lt (continuous_energy _) (continuous_energy _)
  refine closure_mono ?_ (hopen.inter_closure ⟨he, hseg⟩)
  rintro y ⟨hey, hy⟩
  have hym := (convex_convexHull ℝ vertices).openSegment_subset hx (seed_mem b i j) hy
  obtain ⟨a, c, ha, hc, _, rfl⟩ := hy
  exact ⟨hym, hey, segment_sector hi (seed_sectors b i j).1 ha hc,
    segment_sector hj (seed_sectors b i j).2 ha hc⟩

private def selectedCell (b : Bool) (i : Fin 3) : Set E := body ∩ cell b i (secondary b i)

private lemma tip_limit (b : Bool) (i : Fin 3) : contact b i ∈ closure (selectedCell b i) := by
  apply approach_cell (contact_mem b i)
  · cases b <;> fin_cases i <;> norm_num [energy, contact, Matrix.cons_val_succ, div_pow, root_sq]
  · intro k
    simp only [contact_inner, ite_true, gram]
    split <;> norm_num
  · intro k
    cases b <;> simp [contact_inner]

private lemma mixed_limit {b : Bool} {i j : Fin 3} (ho : owns b i j) :
    mix b i j ∈ closure (selectedCell b i) := by
  apply approach_cell (mix_mem ho)
  · cases b <;> fin_cases i <;> fin_cases j <;>
      norm_num [energy, mix, contact, Matrix.cons_val_succ, PiLp.add_apply, PiLp.smul_apply,
        h, mul_pow, div_pow, root_sq]
  · intro k
    cases b <;> simp [mix, inner_add_right, real_inner_smul_right, contact_inner, gram]
      <;> split <;> nlinarith only [h_pos]
  · have hn := secondary_ne ho
    intro k
    cases b <;> simp [mix, inner_add_right, real_inner_smul_right, contact_inner, gram, hn]
      <;> split <;> norm_num

/-- The six selected open-cell closures are pairwise joined by unit chords. -/
private lemma unit_chord_between_cells {p q : Bool × Fin 3} (hpq : p ≠ q) :
    ∃ x ∈ closure (selectedCell p.1 p.2), ∃ y ∈ closure (selectedCell q.1 q.2), dist x y = 1 := by
  obtain ⟨b, i⟩ := p
  obtain ⟨c, j⟩ := q
  by_cases hh : c = b
  · subst c
    have hn : i ≠ j := by rintro rfl; exact hpq rfl
    exact ⟨_, tip_limit b i, _, tip_limit b j, tip_chord b hn⟩
  · have hc : c = !b := by cases b <;> cases c <;> simp_all
    subst c
    by_cases ho : owns b i j
    · exact ⟨_, mixed_limit ho, _, tip_limit (!b) j, mixed_chord b i j⟩
    · have hm : owns (!b) j i := by cases b <;> simpa [owns] using ho
      exact ⟨_, tip_limit b i, _, mixed_limit hm, by simpa [dist_comm] using mixed_chord (!b) j i⟩

private lemma bound_on_closures {s t : Set E} {d : ℝ}
    (hd : ∀ x ∈ s, ∀ y ∈ t, dist x y ≤ d) {u v : E}
    (hu : u ∈ closure s) (hv : v ∈ closure t) : dist u v ≤ d := by
  have hclosed (v : E) : IsClosed {x : E | dist x v ≤ d} :=
    isClosed_le (continuous_id.dist continuous_const) continuous_const
  refine closure_minimal (t := {x : E | dist x v ≤ d}) ?_ (hclosed v) hu
  intro x hx
  change dist x v ≤ d
  rw [dist_comm]
  apply closure_minimal (t := {y : E | dist y x ≤ d}) _ (hclosed x) hv
  intro y hy
  change dist y x ≤ d
  simpa only [dist_comm y x] using hd x hx y hy

/-- A single compact diameter-one polytope at the centred endpoint defeats all
five-colour tables, including tables chosen after the polytope is known. -/
theorem counterexample : ¬ Statement := by
  intro H
  obtain ⟨colour, table, d, hd, ht, hb⟩ := H body (finite_vertices.isCompact_convexHull ℝ)
    (convex_convexHull ..) body_radius contact_mem (fun _ hx _ hy => body_diameter hx hy)
  let label (p : Bool × Fin 3) := table p.1 p.2 (secondary p.1 p.2)
  have hinj : Function.Injective label := by
    intro p q heq
    by_contra hpq
    obtain ⟨u, hu, v, hv, huv⟩ := unit_chord_between_cells hpq
    have hbound : ∀ x ∈ selectedCell p.1 p.2, ∀ y ∈ selectedCell q.1 q.2, dist x y ≤ d := by
      intro x hx y hy
      apply hb x hx.1 y hy.1
      exact (ht _ _ _ x hx.1 hx.2).trans (heq.trans (ht _ _ _ y hy.1 hy.2).symm)
    have hle := bound_on_closures hbound hu hv
    linarith
  have hc := Fintype.card_le_of_injective label hinj
  norm_num at hc

end
end TruthMines.BorsukLowDimension.DoubleTriangleSectors
