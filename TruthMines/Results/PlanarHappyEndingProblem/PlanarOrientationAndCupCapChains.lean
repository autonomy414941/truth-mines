module

public import TruthMines.Results.PlanarHappyEndingProblem.Statement
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Convex.Independent
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Pairwise
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Planar Orientation Algebra, Ordered Configurations, and Cup–Cap Chain Gluing

This supporting module establishes the planar orientation and cup/cap chain foundation over
`ℝ × ℝ` and Mathlib's `ConvexIndependent` used by the projective residual reduction and block
compression bounds:

1. **Orientation Identities, Linear Separation, and the Signotope Packet Law**:
   - Signed twice-area orientation determinants (`orient`), strict linear-functional separation
     from finite convex hulls (`notMem_convexHull_of_linear_sep`), convex position of general-
     position sets of cardinality at most three (`inConvexPosition_of_card_le_three`), and the
     rank-three signotope single-sign-change packet law for abscissa-ordered quadruples
     (`signotope_packet_of_x_ordered`).
2. **Abscissa-Separating Shears and One-Way Cup–Cap Convex Polygon Construction**:
   - Area-preserving horizontal shears `(x, y) ↦ (x + t y, y)` separating all first coordinates
     while preserving `GeneralPosition` and `InConvexPosition`
     (`exists_orderedPlanarConfig_of_generalPosition`).
   - Ordered planar point configurations (`OrderedPlanarConfig`), cup/cap chain transitivity and
     shared-edge gluing, and the one-way convex polygon extraction theorem
     (`common_endpoints_cup_cap_disjoint_and_convex`) showing that a cup chain and a cap chain
     sharing common leftmost and rightmost endpoints have disjoint interiors and form a convex
     polygon of cardinality `U.length + A.length - 2`.
-/

@[expose] public section

namespace TruthMines.Results.PlanarHappyEndingProblem

open scoped Classical

/-! ## Section A: Orientation Identities and Supporting Linear Separation -/

lemma orient_swap_left (p q r : Point) : orient q p r = -orient p q r := by
  unfold orient; ring

lemma orient_swap_right (p q r : Point) : orient p r q = -orient p q r := by
  unfold orient; ring

lemma orient_cyclic (p q r : Point) : orient q r p = orient p q r := by
  unfold orient; ring

lemma orient_translate (o p q r : Point) :
    orient (p - o) (q - o) (r - o) = orient p q r := by
  unfold orient; dsimp; ring

lemma orient_reflect_vertical (p q r : Point) :
    orient (p.1, -p.2) (q.1, -q.2) (r.1, -r.2) = -orient p q r := by
  unfold orient; ring

lemma orient_syzygy_sum (a b c d : Point) :
    orient b c d - orient a c d + orient a b d - orient a b c = 0 := by
  unfold orient; ring

lemma orient_x_elim_mid (a b c d : Point) :
    orient b c d * (b.1 - a.1) =
      orient a b d * (c.1 - b.1) - orient a b c * (d.1 - b.1) := by
  unfold orient; ring

lemma orient_x_elim_right (a b c d : Point) :
    orient a c d * (d.1 - b.1) =
      orient a b d * (d.1 - c.1) + orient b c d * (d.1 - a.1) := by
  unfold orient; ring

lemma generalPosition_subset {S T : Finset Point} (hSub : T ⊆ S) (hGP : GeneralPosition S) :
    GeneralPosition T :=
  fun p hp q hq r hr hpq hqr hpr => hGP p (hSub hp) q (hSub hq) r (hSub hr) hpq hqr hpr

theorem inConvexPosition_iff_notMem_convexHull_erase (T : Finset Point) :
    InConvexPosition T ↔
      ∀ p ∈ T, p ∉ convexHull ℝ ((T.erase p : Finset Point) : Set Point) := by
  unfold InConvexPosition
  rw [convexIndependent_set_iff_notMem_convexHull_sdiff]
  constructor
  · intro h p hp
    have hEq : ((T.erase p : Finset Point) : Set Point) = (T : Set Point) \ {p} := by
      rw [Finset.coe_erase]
    rw [hEq]
    exact h p hp
  · intro h p hp
    have hpT : p ∈ T := hp
    have hEq : ((T : Set Point) \ {p}) = ((T.erase p : Finset Point) : Set Point) := by
      rw [Finset.coe_erase]
    rw [hEq]
    exact h p hpT

lemma finset_sum_smul_fst (S : Finset Point) (w : Point → ℝ) :
    (∑ y ∈ S, w y • y).1 = ∑ y ∈ S, w y * y.1 := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, Prod.fst_add, ih]
    simp [smul_eq_mul]

lemma finset_sum_smul_snd (S : Finset Point) (w : Point → ℝ) :
    (∑ y ∈ S, w y • y).2 = ∑ y ∈ S, w y * y.2 := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, Prod.snd_add, ih]
    simp [smul_eq_mul]

/-- Strict linear separation excludes a point from the convex hull of a finite set. -/
lemma notMem_convexHull_of_linear_sep {S : Finset Point} {v : Point}
    (alpha beta : ℝ)
    (hSep : ∀ z ∈ S, alpha * v.1 + beta * v.2 < alpha * z.1 + beta * z.2) :
    v ∉ convexHull ℝ (S : Set Point) := by
  rw [Finset.mem_convexHull']
  rintro ⟨w, hwNonneg, hwSum, hwComb⟩
  have hv1 : ∑ y ∈ S, w y * y.1 = v.1 := by rw [← finset_sum_smul_fst, hwComb]
  have hv2 : ∑ y ∈ S, w y * y.2 = v.2 := by rw [← finset_sum_smul_snd, hwComb]
  have hVal : ∑ y ∈ S, w y * (alpha * y.1 + beta * y.2) = alpha * v.1 + beta * v.2 := by
    have hLin : ∑ y ∈ S, w y * (alpha * y.1 + beta * y.2) =
        alpha * (∑ y ∈ S, w y * y.1) + beta * (∑ y ∈ S, w y * y.2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro y _
      ring
    rw [hLin, hv1, hv2]
  have hExistsPos : ∃ y₀ ∈ S, 0 < w y₀ := by
    by_contra hNo
    have hAllZero : ∀ y ∈ S, w y = 0 := by
      intro y hy
      have hle : w y ≤ 0 := by
        by_contra hgt
        exact hNo ⟨y, hy, lt_of_not_ge hgt⟩
      linarith [hwNonneg y hy]
    have hZeroSum : ∑ y ∈ S, w y = 0 := Finset.sum_eq_zero hAllZero
    linarith [hwSum]
  rcases hExistsPos with ⟨y₀, hy₀, hwy₀⟩
  have hStrictSum :
      ∑ y ∈ S, w y * (alpha * v.1 + beta * v.2) <
        ∑ y ∈ S, w y * (alpha * y.1 + beta * y.2) := by
    refine Finset.sum_lt_sum ?_ ⟨y₀, hy₀, mul_lt_mul_of_pos_left (hSep y₀ hy₀) hwy₀⟩
    intro y hy
    exact mul_le_mul_of_nonneg_left (le_of_lt (hSep y hy)) (hwNonneg y hy)
  have hLhs : ∑ y ∈ S, w y * (alpha * v.1 + beta * v.2) = alpha * v.1 + beta * v.2 := by
    rw [← Finset.sum_mul, hwSum, one_mul]
  linarith [hStrictSum, hLhs, hVal]

/-! ## Section B: Small-Set Convex Position and the Signotope Single-Sign-Change Law -/

lemma le_two_cases (n : ℕ) (h : n ≤ 2) : n = 0 ∨ n = 1 ∨ n = 2 := by omega

/-- Every general-position planar set of at most three points is in convex position. -/
theorem inConvexPosition_of_card_le_three {T : Finset Point}
    (hGP : GeneralPosition T) (hCard : T.card ≤ 3) : InConvexPosition T := by
  classical
  rw [inConvexPosition_iff_notMem_convexHull_erase]
  intro p hp hMem
  have hEraseCard : (T.erase p).card ≤ 2 := by
    have hc := Finset.card_erase_of_mem hp
    omega
  rw [Finset.mem_convexHull'] at hMem
  rcases hMem with ⟨w, hwNonneg, hwSum, hwComb⟩
  rcases le_two_cases (T.erase p).card hEraseCard with h0 | h1 | h2
  · have hEmpty : T.erase p = ∅ := Finset.card_eq_zero.mp h0
    rw [hEmpty, Finset.sum_empty] at hwSum
    linarith
  · obtain ⟨a, haEq⟩ := Finset.card_eq_one.mp h1
    rw [haEq, Finset.sum_singleton] at hwSum hwComb
    rw [hwSum, one_smul] at hwComb
    have haMem : a ∈ T.erase p := by rw [haEq]; exact Finset.mem_singleton_self a
    exact (Finset.ne_of_mem_erase haMem) hwComb
  · obtain ⟨a, b, hab, habEq⟩ := Finset.card_eq_two.mp h2
    have haMem : a ∈ T.erase p := by rw [habEq]; simp
    have hbMem : b ∈ T.erase p := by rw [habEq]; simp
    have hap : a ≠ p := Finset.ne_of_mem_erase haMem
    have hbp : b ≠ p := Finset.ne_of_mem_erase hbMem
    have haT : a ∈ T := Finset.mem_of_mem_erase haMem
    have hbT : b ∈ T := Finset.mem_of_mem_erase hbMem
    rw [habEq, Finset.sum_pair hab] at hwSum hwComb
    have hp1 : p.1 = w a * a.1 + w b * b.1 := by
      have h1 := congrArg Prod.fst hwComb
      simp [smul_eq_mul] at h1
      linarith
    have hp2 : p.2 = w a * a.2 + w b * b.2 := by
      have h2' := congrArg Prod.snd hwComb
      simp [smul_eq_mul] at h2'
      linarith
    have hwb : w b = 1 - w a := by linarith
    have hCol : orient a b p = 0 := by
      unfold orient
      rw [hp1, hp2, hwb]
      ring
    exact hGP a haT b hbT p hp hab hbp hap hCol

/-- Rank-three signotope single-sign-change packet law for abscissa-ordered quadruples
`a.1 < b.1 < c.1 < d.1`: the four triple orientations `(abc, abd, acd, bcd)` change sign at
most once. -/
theorem signotope_packet_of_x_ordered {a b c d : Point}
    (hab : a.1 < b.1) (hbc : b.1 < c.1) (hcd : c.1 < d.1) :
    (0 < orient a b c ∧ 0 < orient a c d → 0 < orient a b d) ∧
    (0 < orient a b c ∧ 0 < orient b c d → 0 < orient a b d ∧ 0 < orient a c d) ∧
    (0 < orient a b d ∧ 0 < orient b c d → 0 < orient a c d) ∧
    (orient a b c < 0 ∧ orient a c d < 0 → orient a b d < 0) ∧
    (orient a b c < 0 ∧ orient b c d < 0 → orient a b d < 0 ∧ orient a c d < 0) ∧
    (orient a b d < 0 ∧ orient b c d < 0 → orient a c d < 0) := by
  have hba : 0 < b.1 - a.1 := by linarith
  have hcb : 0 < c.1 - b.1 := by linarith
  have hca : 0 < c.1 - a.1 := by linarith
  have hdb : 0 < d.1 - b.1 := by linarith
  have hdc : 0 < d.1 - c.1 := by linarith
  have hda : 0 < d.1 - a.1 := by linarith
  have hMid := orient_x_elim_mid a b c d
  have hRight := orient_x_elim_right a b c d
  have hSum := orient_syzygy_sum a b c d
  -- Note also: orient a b d * (c.1 - a.1) = orient a b c * (d.1 - a.1) + orient a c d * (b.1 - a.1)?
  -- Check: (c.1 - a.1)*orient a b d = (c.1 - b.1 + b.1 - a.1)*orient a b d; eliminate orient b c d via hMid & hRight!
  have hLeft :
      orient a b d * (c.1 - a.1) =
        orient a b c * (d.1 - a.1) + orient a c d * (b.1 - a.1) := by
    unfold orient; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨h1, h3⟩
    have hProd : 0 < orient a b d * (c.1 - a.1) := by
      rw [hLeft]; nlinarith
    nlinarith
  · rintro ⟨h1, h4⟩
    have h2Prod : 0 < orient a b d * (c.1 - b.1) := by
      have := hMid; nlinarith
    have h2 : 0 < orient a b d := by nlinarith
    have h3Prod : 0 < orient a c d * (d.1 - b.1) := by
      rw [hRight]; nlinarith
    exact ⟨h2, by nlinarith⟩
  · rintro ⟨h2, h4⟩
    have h3Prod : 0 < orient a c d * (d.1 - b.1) := by
      rw [hRight]; nlinarith
    nlinarith
  · rintro ⟨h1, h3⟩
    have hProd : orient a b d * (c.1 - a.1) < 0 := by
      rw [hLeft]; nlinarith
    nlinarith
  · rintro ⟨h1, h4⟩
    have h2Prod : orient a b d * (c.1 - b.1) < 0 := by
      have := hMid; nlinarith
    have h2 : orient a b d < 0 := by nlinarith
    have h3Prod : orient a c d * (d.1 - b.1) < 0 := by
      rw [hRight]; nlinarith
    exact ⟨h2, by nlinarith⟩
  · rintro ⟨h2, h4⟩
    have h3Prod : orient a c d * (d.1 - b.1) < 0 := by
      rw [hRight]; nlinarith
    nlinarith

/-! ## Section C: Abscissa-Separating Shear and Ordered Planar Configurations -/

/-- Area-preserving horizontal shear `(x, y) ↦ (x + t y, y)`. -/
def shearPoint (t : ℝ) (p : Point) : Point :=
  (p.1 + t * p.2, p.2)

lemma shearPoint_inv (t : ℝ) (p : Point) :
    shearPoint (-t) (shearPoint t p) = p := by
  ext <;> simp [shearPoint]

lemma shearPoint_injective (t : ℝ) : Function.Injective (shearPoint t) := by
  intro p q h
  have hInv := congrArg (shearPoint (-t)) h
  rwa [shearPoint_inv, shearPoint_inv] at hInv

lemma orient_shearPoint (t : ℝ) (p q r : Point) :
    orient (shearPoint t p) (shearPoint t q) (shearPoint t r) = orient p q r := by
  unfold orient shearPoint; simp; ring

lemma generalPosition_image_shearPoint {S : Finset Point} (t : ℝ) (hGP : GeneralPosition S) :
    GeneralPosition (S.image (shearPoint t)) := by
  classical
  intro p' hp' q' hq' r' hr' hpq' hqr' hpr'
  rcases Finset.mem_image.mp hp' with ⟨p, hp, rfl⟩
  rcases Finset.mem_image.mp hq' with ⟨q, hq, rfl⟩
  rcases Finset.mem_image.mp hr' with ⟨r, hr, rfl⟩
  rw [orient_shearPoint]
  exact hGP p hp q hq r hr
    (fun h => hpq' (congrArg _ h))
    (fun h => hqr' (congrArg _ h))
    (fun h => hpr' (congrArg _ h))

lemma mem_convexHull_image_shearPoint_iff {T : Finset Point} {p : Point} (t : ℝ) :
    shearPoint t p ∈ convexHull ℝ ((T.image (shearPoint t) : Finset Point) : Set Point) ↔
      p ∈ convexHull ℝ (T : Set Point) := by
  classical
  have hInj : ∀ x ∈ T, ∀ y ∈ T, shearPoint t x = shearPoint t y → x = y :=
    fun _ _ _ _ h => shearPoint_injective t h
  constructor
  · intro hMem
    rw [Finset.mem_convexHull'] at hMem ⊢
    rcases hMem with ⟨w', hw'Nonneg, hw'Sum, hw'Comb⟩
    refine ⟨fun y => w' (shearPoint t y), ?_, ?_, ?_⟩
    · intro y hy
      exact hw'Nonneg (shearPoint t y) (Finset.mem_image_of_mem _ hy)
    · rw [← Finset.sum_image hInj]
      exact hw'Sum
    · have hSnd : ∑ y ∈ T, w' (shearPoint t y) * y.2 = p.2 := by
        have h2 := congrArg Prod.snd hw'Comb
        rw [finset_sum_smul_snd, Finset.sum_image hInj] at h2
        simpa [shearPoint] using h2
      have hFst : ∑ y ∈ T, w' (shearPoint t y) * (y.1 + t * y.2) = p.1 + t * p.2 := by
        have h1 := congrArg Prod.fst hw'Comb
        rw [finset_sum_smul_fst, Finset.sum_image hInj] at h1
        simpa [shearPoint] using h1
      have hFstClean : ∑ y ∈ T, w' (shearPoint t y) * y.1 = p.1 := by
        have hSplit :
            ∑ y ∈ T, w' (shearPoint t y) * (y.1 + t * y.2) =
              (∑ y ∈ T, w' (shearPoint t y) * y.1) +
                t * (∑ y ∈ T, w' (shearPoint t y) * y.2) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl ?_
          intro y _; ring
        rw [hSplit, hSnd] at hFst
        linarith
      ext
      · rw [finset_sum_smul_fst, hFstClean]
      · rw [finset_sum_smul_snd, hSnd]
  · intro hMem
    rw [Finset.mem_convexHull'] at hMem ⊢
    rcases hMem with ⟨w, hwNonneg, hwSum, hwComb⟩
    refine ⟨fun z => w (shearPoint (-t) z), ?_, ?_, ?_⟩
    · intro z hz
      rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
      dsimp
      rw [shearPoint_inv]
      exact hwNonneg y hy
    · rw [Finset.sum_image hInj]
      simp_rw [shearPoint_inv]
      exact hwSum
    · have hp1 : ∑ y ∈ T, w y * y.1 = p.1 := by rw [← finset_sum_smul_fst, hwComb]
      have hp2 : ∑ y ∈ T, w y * y.2 = p.2 := by rw [← finset_sum_smul_snd, hwComb]
      ext
      · rw [finset_sum_smul_fst, Finset.sum_image hInj]
        simp_rw [shearPoint_inv, shearPoint]
        have hSplit :
            ∑ y ∈ T, w y * (y.1 + t * y.2) =
              (∑ y ∈ T, w y * y.1) + t * (∑ y ∈ T, w y * y.2) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl ?_
          intro y _; ring
        rw [hSplit, hp1, hp2]
      · rw [finset_sum_smul_snd, Finset.sum_image hInj]
        simp_rw [shearPoint_inv, shearPoint]
        exact hp2

lemma inConvexPosition_image_shearPoint_iff {T : Finset Point} (t : ℝ) :
    InConvexPosition (T.image (shearPoint t)) ↔ InConvexPosition T := by
  classical
  rw [inConvexPosition_iff_notMem_convexHull_erase, inConvexPosition_iff_notMem_convexHull_erase]
  constructor
  · intro h p hp
    have hp' : shearPoint t p ∈ T.image (shearPoint t) := Finset.mem_image_of_mem _ hp
    have hEraseEq :
        (T.image (shearPoint t)).erase (shearPoint t p) = (T.erase p).image (shearPoint t) := by
      ext z
      simp only [Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro ⟨hne, y, hy, rfl⟩
        exact ⟨y, ⟨fun hEq => hne (congrArg _ hEq), hy⟩, rfl⟩
      · rintro ⟨y, ⟨hyne, hy⟩, rfl⟩
        exact ⟨fun hEq => hyne (shearPoint_injective t hEq), y, hy, rfl⟩
    have hNot := h (shearPoint t p) hp'
    rw [hEraseEq, mem_convexHull_image_shearPoint_iff] at hNot
    exact hNot
  · intro h z hz
    rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
    have hEraseEq :
        (T.image (shearPoint t)).erase (shearPoint t p) = (T.erase p).image (shearPoint t) := by
      ext z'
      simp only [Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro ⟨hne, y, hy, rfl⟩
        exact ⟨y, ⟨fun hEq => hne (congrArg _ hEq), hy⟩, rfl⟩
      · rintro ⟨y, ⟨hyne, hy⟩, rfl⟩
        exact ⟨fun hEq => hyne (shearPoint_injective t hEq), y, hy, rfl⟩
    rw [hEraseEq, mem_convexHull_image_shearPoint_iff]
    exact h p hp

/-- Every finite set of real numbers omits a strictly larger real number `t` than all its
elements, hence every finite planar set admits a horizontal shear separating all abscissae. -/
lemma exists_real_not_mem_finset (B : Finset ℝ) : ∃ t : ℝ, t ∉ B := by
  by_cases hne : B.Nonempty
  · obtain ⟨m, hm, hMax⟩ := B.exists_max_image id hne
    refine ⟨m + 1, fun hIn => ?_⟩
    have hLe : m + 1 ≤ m := hMax (m + 1) hIn
    linarith
  · refine ⟨0, fun hIn => hne ⟨0, hIn⟩⟩

lemma exists_shear_separating_abscissae (S : Finset Point) :
    ∃ t : ℝ, ∀ p ∈ S, ∀ q ∈ S, p ≠ q → (shearPoint t p).1 ≠ (shearPoint t q).1 := by
  classical
  let Bad : Finset ℝ :=
    (S ×ˢ S).biUnion (fun pq =>
      if pq.1.2 = pq.2.2 then ∅ else {-(pq.1.1 - pq.2.1) / (pq.1.2 - pq.2.2)})
  obtain ⟨t, htNotMem⟩ := exists_real_not_mem_finset Bad
  refine ⟨t, fun p hp q hq hpq hEq => ?_⟩
  simp only [shearPoint] at hEq
  by_cases hy : p.2 = q.2
  · have hx : p.1 = q.1 := by rw [hy] at hEq; linarith
    exact hpq (Prod.ext hx hy)
  · have hDenNe : p.2 - q.2 ≠ 0 := sub_ne_zero.mpr hy
    have htVal : t = -(p.1 - q.1) / (p.2 - q.2) := by
      rw [eq_div_iff hDenNe]
      linarith
    have htIn : t ∈ Bad := by
      rw [Finset.mem_biUnion]
      refine ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, ?_⟩
      simp [hy, htVal]
    exact htNotMem htIn

/-- An abscissa-ordered planar point configuration in general position. -/
structure OrderedPlanarConfig (N : ℕ) where
  pts : Fin N → Point
  xStrictMono : StrictMono (fun i => (pts i).1)
  genPos : ∀ i j k : Fin N, i < j → j < k → orient (pts i) (pts j) (pts k) ≠ 0

namespace OrderedPlanarConfig

lemma pts_injective {N : ℕ} (cfg : OrderedPlanarConfig N) : Function.Injective cfg.pts := by
  intro i j hEq
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hx : (cfg.pts i).1 < (cfg.pts j).1 := cfg.xStrictMono hij
    rw [hEq] at hx
    exact absurd hx (lt_irrefl _)
  · rfl
  · have hx : (cfg.pts j).1 < (cfg.pts i).1 := cfg.xStrictMono hji
    rw [hEq] at hx
    exact absurd hx (lt_irrefl _)

/-- The underlying `Finset Point` of an `OrderedPlanarConfig N`. -/
noncomputable def pointFinset {N : ℕ} (cfg : OrderedPlanarConfig N) : Finset Point :=
  Finset.univ.image cfg.pts

lemma card_pointFinset {N : ℕ} (cfg : OrderedPlanarConfig N) :
    cfg.pointFinset.card = N := by
  classical
  unfold pointFinset
  rw [Finset.card_image_of_injective _ cfg.pts_injective, Finset.card_fin]

lemma generalPosition_pointFinset {N : ℕ} (cfg : OrderedPlanarConfig N) :
    GeneralPosition cfg.pointFinset := by
  classical
  intro p hp q hq r hr hpq hqr hpr
  rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
  rcases Finset.mem_image.mp hq with ⟨j, _, rfl⟩
  rcases Finset.mem_image.mp hr with ⟨k, _, rfl⟩
  have hij : i ≠ j := fun h => hpq (congrArg _ h)
  have hjk : j ≠ k := fun h => hqr (congrArg _ h)
  have hik : i ≠ k := fun h => hpr (congrArg _ h)
  rcases lt_or_gt_of_ne hij with hijlt | hjilt
  · rcases lt_or_gt_of_ne hjk with hjklt | hkjlt
    · exact cfg.genPos i j k hijlt hjklt
    · rcases lt_or_gt_of_ne hik with hiklt | hkilt
      · have h0 := cfg.genPos i k j hiklt hkjlt
        intro hCol
        rw [orient_swap_right] at hCol
        exact h0 (neg_eq_zero.mp hCol)
      · have h0 := cfg.genPos k i j hkilt hijlt
        intro hCol
        rw [← orient_cyclic] at h0
        exact h0 hCol
  · rcases lt_or_gt_of_ne hjk with hjklt | hkjlt
    · rcases lt_or_gt_of_ne hik with hiklt | hkilt
      · have h0 := cfg.genPos j i k hjilt hiklt
        intro hCol
        rw [orient_swap_left] at hCol
        exact h0 (neg_eq_zero.mp hCol)
      · have h0 := cfg.genPos j k i hjklt hkilt
        intro hCol
        rw [orient_cyclic] at h0
        exact h0 hCol
    · have h0 := cfg.genPos k j i hkjlt hjilt
      intro hCol
      have hRel : orient (cfg.pts k) (cfg.pts j) (cfg.pts i) =
          -orient (cfg.pts i) (cfg.pts j) (cfg.pts k) := by
        unfold orient; ring
      rw [hRel, hCol, neg_zero] at h0
      exact h0 rfl

/-- Vertical reflection `(x, y) ↦ (x, -y)` negates all orientations while preserving abscissa order
and convex independence. -/
def reflectVertical {N : ℕ} (cfg : OrderedPlanarConfig N) : OrderedPlanarConfig N where
  pts := fun i => ((cfg.pts i).1, -(cfg.pts i).2)
  xStrictMono := cfg.xStrictMono
  genPos := by
    intro i j k hij hjk
    rw [orient_reflect_vertical]
    exact neg_ne_zero.mpr (cfg.genPos i j k hij hjk)

lemma inConvexPosition_reflectVertical_iff {N : ℕ} (cfg : OrderedPlanarConfig N)
    (I : Finset (Fin N)) :
    InConvexPosition (I.image cfg.reflectVertical.pts) ↔
      InConvexPosition (I.image cfg.pts) := by
  classical
  have hReflMap : I.image cfg.reflectVertical.pts =
      (I.image cfg.pts).image (fun p : Point => (p.1, -p.2)) := by
    rw [Finset.image_image]; rfl
  rw [hReflMap]
  let ref : Point → Point := fun p => (p.1, -p.2)
  have hRefInv : ∀ p : Point, ref (ref p) = p := fun p => by ext <;> simp [ref]
  have hRefInj : Function.Injective ref := fun p q h => by
    have := congrArg ref h; simpa [hRefInv] using this
  have hMemHull : ∀ (U : Finset Point) (p : Point),
      ref p ∈ convexHull ℝ ((U.image ref : Finset Point) : Set Point) ↔
        p ∈ convexHull ℝ (U : Set Point) := by
    intro U p
    have hInjU : ∀ x ∈ U, ∀ y ∈ U, ref x = ref y → x = y := fun _ _ _ _ h => hRefInj h
    constructor
    · intro hMem
      rw [Finset.mem_convexHull'] at hMem ⊢
      rcases hMem with ⟨w, hwNonneg, hwSum, hwComb⟩
      refine ⟨fun y => w (ref y),
        fun y hy => hwNonneg (ref y) (Finset.mem_image_of_mem _ hy), ?_, ?_⟩
      · rw [← Finset.sum_image hInjU]; exact hwSum
      · have h1 := congrArg Prod.fst hwComb
        have h2 := congrArg Prod.snd hwComb
        rw [finset_sum_smul_fst, Finset.sum_image hInjU] at h1
        rw [finset_sum_smul_snd, Finset.sum_image hInjU] at h2
        simp only [ref] at h1 h2
        have h2' : ∑ y ∈ U, w (ref y) * y.2 = p.2 := by
          have hNeg : ∑ x ∈ U, w (x.1, -x.2) * (-x.2) = -(∑ x ∈ U, w (x.1, -x.2) * x.2) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl ?_
            intro x _; ring
          rw [hNeg] at h2
          linarith
        ext
        · rw [finset_sum_smul_fst]; exact h1
        · rw [finset_sum_smul_snd]; exact h2'
    · intro hMem
      rw [Finset.mem_convexHull'] at hMem ⊢
      rcases hMem with ⟨w, hwNonneg, hwSum, hwComb⟩
      refine ⟨fun z => w (ref z), ?_, ?_, ?_⟩
      · intro z hz
        rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
        dsimp; rw [hRefInv]; exact hwNonneg y hy
      · rw [Finset.sum_image hInjU]; simp_rw [hRefInv]; exact hwSum
      · have hp1 : ∑ y ∈ U, w y * y.1 = p.1 := by rw [← finset_sum_smul_fst, hwComb]
        have hp2 : ∑ y ∈ U, w y * y.2 = p.2 := by rw [← finset_sum_smul_snd, hwComb]
        ext
        · rw [finset_sum_smul_fst, Finset.sum_image hInjU]
          simp_rw [hRefInv, ref]; exact hp1
        · rw [finset_sum_smul_snd, Finset.sum_image hInjU]
          simp_rw [hRefInv, ref]
          have hNeg : ∑ y ∈ U, w y * (-y.2) = -(∑ y ∈ U, w y * y.2) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl ?_
            intro y _; ring
          rw [hNeg, hp2]
  let V := I.image cfg.pts
  rw [inConvexPosition_iff_notMem_convexHull_erase, inConvexPosition_iff_notMem_convexHull_erase]
  constructor
  · intro h p hp
    have hErase : (V.image ref).erase (ref p) = (V.erase p).image ref := by
      ext z; simp only [Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro ⟨hne, y, hy, rfl⟩
        exact ⟨y, ⟨fun hEq => hne (congrArg _ hEq), hy⟩, rfl⟩
      · rintro ⟨y, ⟨hyne, hy⟩, rfl⟩
        exact ⟨fun hEq => hyne (hRefInj hEq), y, hy, rfl⟩
    have hNot := h (ref p) (Finset.mem_image_of_mem _ hp)
    rw [hErase, hMemHull] at hNot
    exact hNot
  · intro h z hz
    rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
    have hErase : (V.image ref).erase (ref p) = (V.erase p).image ref := by
      ext z'; simp only [Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro ⟨hne, y, hy, rfl⟩
        exact ⟨y, ⟨fun hEq => hne (congrArg _ hEq), hy⟩, rfl⟩
      · rintro ⟨y, ⟨hyne, hy⟩, rfl⟩
        exact ⟨fun hEq => hyne (hRefInj hEq), y, hy, rfl⟩
    rw [hErase, hMemHull]
    exact h p hp

/-- Induced subconfiguration on a subset `I : Finset (Fin N)` via `I.orderEmbOfFin rfl`. -/
noncomputable def restrictFinset {N : ℕ} (cfg : OrderedPlanarConfig N)
    (I : Finset (Fin N)) : OrderedPlanarConfig I.card where
  pts := fun r => cfg.pts (I.orderEmbOfFin rfl r)
  xStrictMono := fun _ _ hlt => cfg.xStrictMono ((I.orderEmbOfFin rfl).strictMono hlt)
  genPos := fun _ _ _ h12 h23 =>
    cfg.genPos _ _ _ ((I.orderEmbOfFin rfl).strictMono h12) ((I.orderEmbOfFin rfl).strictMono h23)

end OrderedPlanarConfig

/-- Build an `OrderedPlanarConfig S.card` from any general-position planar `Finset` by shearing to
distinct abscissae and sorting by first coordinate, preserving `HasConvexNGon n`. -/
theorem exists_orderedPlanarConfig_of_generalPosition (S : Finset Point)
    (hGP : GeneralPosition S) :
    ∃ cfg : OrderedPlanarConfig S.card,
      ∀ n : ℕ, HasConvexNGon n cfg.pointFinset ↔ HasConvexNGon n S := by
  classical
  obtain ⟨t, htSep⟩ := exists_shear_separating_abscissae S
  let S' : Finset Point := S.image (shearPoint t)
  have hCardS' : S'.card = S.card :=
    Finset.card_image_of_injective S (shearPoint_injective t)
  have hGPS' : GeneralPosition S' := generalPosition_image_shearPoint t hGP
  have hDistinctX : ∀ p ∈ S', ∀ q ∈ S', p ≠ q → p.1 ≠ q.1 := by
    intro p' hp' q' hq' hpq'
    rcases Finset.mem_image.mp hp' with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hq' with ⟨q, hq, rfl⟩
    exact htSep p hp q hq (fun h => hpq' (congrArg _ h))
  -- Sort `S'` by lexicographic order `(p.1 < q.1) ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)`, which is a linear order on `Point`!
  let lePt : Point → Point → Prop := fun p q => p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)
  let _ : DecidableRel lePt := fun p q => by dsimp [lePt]; infer_instance
  have _ : IsTrans Point lePt := ⟨fun a b c hab hbc => by
    dsimp [lePt] at hab hbc ⊢
    rcases hab with h1 | ⟨h1e, h1y⟩ <;> rcases hbc with h2 | ⟨h2e, h2y⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by linarith, le_trans h1y h2y⟩⟩
  have _ : Std.Antisymm lePt := ⟨fun a b hab hba => by
    dsimp [lePt] at hab hba
    rcases hab with h1 | ⟨h1e, h1y⟩ <;> rcases hba with h2 | ⟨h2e, h2y⟩
    · exfalso; linarith
    · exfalso; linarith
    · exfalso; linarith
    · exact Prod.ext h1e (le_antisymm h1y h2y)⟩
  have _ : Std.Total lePt := ⟨fun a b => by
    dsimp [lePt]
    rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases le_total a.2 b.2 with hyle | hyge
      · exact Or.inl (Or.inr ⟨heq, hyle⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, hyge⟩)
    · exact Or.inr (Or.inl hgt)⟩
  let L : List Point := S'.sort lePt
  have hLenL : L.length = S.card := by
    change (S'.sort lePt).length = S.card
    rw [Finset.length_sort, hCardS']
  have hNodupL : L.Nodup := S'.sort_nodup lePt
  have hSortedL : L.Pairwise lePt := Finset.pairwise_sort S' lePt
  let ptsFn : Fin S.card → Point := fun i => L.get (i.cast hLenL.symm)
  have hMemS' : ∀ i : Fin S.card, ptsFn i ∈ S' := by
    intro i
    exact (S'.mem_sort lePt).mp (List.get_mem L (i.cast hLenL.symm))
  have hPtsInj : Function.Injective ptsFn := by
    intro i j hEq
    have hIdxEq := (List.Nodup.get_inj_iff hNodupL).mp hEq
    exact Fin.ext (by simpa using congrArg Fin.val hIdxEq)
  have hxStrict : StrictMono (fun i : Fin S.card => (ptsFn i).1) := by
    intro i j hij
    have hCastLt : i.cast hLenL.symm < j.cast hLenL.symm := hij
    have hRel : lePt (ptsFn i) (ptsFn j) :=
      List.Pairwise.rel_get_of_lt hSortedL hCastLt
    have hNe : ptsFn i ≠ ptsFn j := fun h => (ne_of_lt hij) (hPtsInj h)
    have hxNe : (ptsFn i).1 ≠ (ptsFn j).1 :=
      hDistinctX (ptsFn i) (hMemS' i) (ptsFn j) (hMemS' j) hNe
    rcases hRel with hlt | ⟨heq, _⟩
    · exact hlt
    · exact absurd heq hxNe
  let cfg : OrderedPlanarConfig S.card :=
    { pts := ptsFn
      xStrictMono := hxStrict
      genPos := fun i j k hij hjk =>
        hGPS' (ptsFn i) (hMemS' i) (ptsFn j) (hMemS' j) (ptsFn k) (hMemS' k)
          (fun h => (ne_of_lt hij) (hPtsInj h))
          (fun h => (ne_of_lt hjk) (hPtsInj h))
          (fun h => (ne_of_lt (lt_trans hij hjk)) (hPtsInj h)) }
  have hFinsetEq : cfg.pointFinset = S' := by
    apply Finset.eq_of_subset_of_card_le
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
      exact hMemS' i
    · rw [cfg.card_pointFinset, hCardS']
  refine ⟨cfg, fun n => ?_⟩
  rw [hFinsetEq]
  constructor
  · rintro ⟨T', hT'Sub, hT'Card, hT'Conv⟩
    let T : Finset Point := T'.image (shearPoint (-t))
    have hTImage : T.image (shearPoint t) = T' := by
      ext z
      simp only [T, Finset.mem_image]
      constructor
      · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
        have hInv2 : shearPoint t (shearPoint (-t) x) = x := by
          have := shearPoint_inv (-t) x; simpa using this
        rwa [hInv2]
      · intro hz
        refine ⟨shearPoint (-t) z, ⟨z, hz, rfl⟩, ?_⟩
        have := shearPoint_inv (-t) z; simpa using this
    refine ⟨T, ?_, ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
      rcases Finset.mem_image.mp (hT'Sub hz) with ⟨x, hx, rfl⟩
      rwa [shearPoint_inv]
    · rw [← hT'Card, ← hTImage]
      exact (Finset.card_image_of_injective T (shearPoint_injective t)).symm
    · rw [← inConvexPosition_image_shearPoint_iff t, hTImage]
      exact hT'Conv
  · rintro ⟨T, hTSub, hTCard, hTConv⟩
    refine ⟨T.image (shearPoint t), Finset.image_subset_image hTSub,
      Finset.card_image_of_injective T (shearPoint_injective t) ▸ hTCard,
      (inConvexPosition_image_shearPoint_iff t).mpr hTConv⟩

/-! ## Section D: Monotone Cup and Cap Chains and Convex Polygon Equivalence -/

namespace OrderedPlanarConfig

/-- `(i, j, k)` is a cup triple in `cfg` when `i < j < k` and `(pts i, pts j, pts k)` turns
counterclockwise (`orient > 0`). -/
def CupTriple {N : ℕ} (cfg : OrderedPlanarConfig N) (i j k : Fin N) : Prop :=
  i < j ∧ j < k ∧ 0 < orient (cfg.pts i) (cfg.pts j) (cfg.pts k)

/-- `(i, j, k)` is a cap triple in `cfg` when `i < j < k` and `(pts i, pts j, pts k)` turns
clockwise (`orient < 0`). -/
def CapTriple {N : ℕ} (cfg : OrderedPlanarConfig N) (i j k : Fin N) : Prop :=
  i < j ∧ j < k ∧ orient (cfg.pts i) (cfg.pts j) (cfg.pts k) < 0

lemma cupTriple_or_capTriple {N : ℕ} (cfg : OrderedPlanarConfig N) {i j k : Fin N}
    (hij : i < j) (hjk : j < k) :
    cfg.CupTriple i j k ∨ cfg.CapTriple i j k := by
  rcases lt_or_gt_of_ne (cfg.genPos i j k hij hjk) with hNeg | hPos
  · exact Or.inr ⟨hij, hjk, hNeg⟩
  · exact Or.inl ⟨hij, hjk, hPos⟩

lemma not_cupTriple_and_capTriple {N : ℕ} (cfg : OrderedPlanarConfig N) {i j k : Fin N} :
    ¬ (cfg.CupTriple i j k ∧ cfg.CapTriple i j k) := by
  rintro ⟨⟨_, _, hPos⟩, ⟨_, _, hNeg⟩⟩
  linarith

/-- Unoriented chord slope between vertices `i` and `j`. -/
noncomputable def slope {N : ℕ} (cfg : OrderedPlanarConfig N) (i j : Fin N) : ℝ :=
  ((cfg.pts j).2 - (cfg.pts i).2) / ((cfg.pts j).1 - (cfg.pts i).1)

lemma slope_symm {N : ℕ} (cfg : OrderedPlanarConfig N) (i j : Fin N) :
    cfg.slope j i = cfg.slope i j := by
  unfold slope
  by_cases h : (cfg.pts j).1 = (cfg.pts i).1
  · simp [h]
  · have hDen1 : (cfg.pts i).1 - (cfg.pts j).1 ≠ 0 := fun h0 => h (by linarith)
    have hDen2 : (cfg.pts j).1 - (cfg.pts i).1 ≠ 0 := sub_ne_zero.mpr h
    rw [div_eq_div_iff hDen1 hDen2]
    ring

lemma slope_lt_iff_cupTriple {N : ℕ} (cfg : OrderedPlanarConfig N) {i j k : Fin N}
    (hij : i < j) (hjk : j < k) :
    cfg.slope i j < cfg.slope j k ↔ cfg.CupTriple i j k := by
  unfold slope CupTriple orient
  have h1 : 0 < (cfg.pts j).1 - (cfg.pts i).1 := sub_pos.mpr (cfg.xStrictMono hij)
  have h2 : 0 < (cfg.pts k).1 - (cfg.pts j).1 := sub_pos.mpr (cfg.xStrictMono hjk)
  rw [div_lt_div_iff₀ h1 h2]
  constructor
  · intro h; exact ⟨hij, hjk, by linarith⟩
  · rintro ⟨_, _, h⟩; linarith

lemma slope_gt_iff_capTriple {N : ℕ} (cfg : OrderedPlanarConfig N) {i j k : Fin N}
    (hij : i < j) (hjk : j < k) :
    cfg.slope j k < cfg.slope i j ↔ cfg.CapTriple i j k := by
  unfold slope CapTriple orient
  have h1 : 0 < (cfg.pts j).1 - (cfg.pts i).1 := sub_pos.mpr (cfg.xStrictMono hij)
  have h2 : 0 < (cfg.pts k).1 - (cfg.pts j).1 := sub_pos.mpr (cfg.xStrictMono hjk)
  rw [div_lt_div_iff₀ h2 h1]
  constructor
  · intro h; exact ⟨hij, hjk, by linarith⟩
  · rintro ⟨_, _, h⟩; linarith

lemma slope_mid_bounds_of_cupTriple {N : ℕ} (cfg : OrderedPlanarConfig N) {i j k : Fin N}
    (hCup : cfg.CupTriple i j k) :
    cfg.slope i j < cfg.slope i k ∧ cfg.slope i k < cfg.slope j k := by
  rcases hCup with ⟨hij, hjk, hPos⟩
  unfold slope
  unfold orient at hPos
  have h1 : 0 < (cfg.pts j).1 - (cfg.pts i).1 := sub_pos.mpr (cfg.xStrictMono hij)
  have h2 : 0 < (cfg.pts k).1 - (cfg.pts j).1 := sub_pos.mpr (cfg.xStrictMono hjk)
  have h3 : 0 < (cfg.pts k).1 - (cfg.pts i).1 := by linarith
  constructor
  · rw [div_lt_div_iff₀ h1 h3]; nlinarith
  · rw [div_lt_div_iff₀ h3 h2]; nlinarith

lemma slope_mid_bounds_of_capTriple {N : ℕ} (cfg : OrderedPlanarConfig N) {i j k : Fin N}
    (hCap : cfg.CapTriple i j k) :
    cfg.slope j k < cfg.slope i k ∧ cfg.slope i k < cfg.slope i j := by
  rcases hCap with ⟨hij, hjk, hNeg⟩
  unfold slope
  unfold orient at hNeg
  have h1 : 0 < (cfg.pts j).1 - (cfg.pts i).1 := sub_pos.mpr (cfg.xStrictMono hij)
  have h2 : 0 < (cfg.pts k).1 - (cfg.pts j).1 := sub_pos.mpr (cfg.xStrictMono hjk)
  have h3 : 0 < (cfg.pts k).1 - (cfg.pts i).1 := by linarith
  constructor
  · rw [div_lt_div_iff₀ h2 h3]; nlinarith
  · rw [div_lt_div_iff₀ h3 h1]; nlinarith

end OrderedPlanarConfig

/-- Inductive definition of an abscissa-increasing cup chain in `cfg`. -/
inductive IsCupChain {N : ℕ} (cfg : OrderedPlanarConfig N) : List (Fin N) → Prop
  | nil : IsCupChain cfg []
  | single (a : Fin N) : IsCupChain cfg [a]
  | pair (a b : Fin N) (hab : a < b) : IsCupChain cfg [a, b]
  | cons (a b c : Fin N) (rest : List (Fin N))
      (hTurn : cfg.CupTriple a b c)
      (hTail : IsCupChain cfg (b :: c :: rest)) :
      IsCupChain cfg (a :: b :: c :: rest)

/-- Inductive definition of an abscissa-increasing cap chain in `cfg`. -/
inductive IsCapChain {N : ℕ} (cfg : OrderedPlanarConfig N) : List (Fin N) → Prop
  | nil : IsCapChain cfg []
  | single (a : Fin N) : IsCapChain cfg [a]
  | pair (a b : Fin N) (hab : a < b) : IsCapChain cfg [a, b]
  | cons (a b c : Fin N) (rest : List (Fin N))
      (hTurn : cfg.CapTriple a b c)
      (hTail : IsCapChain cfg (b :: c :: rest)) :
      IsCapChain cfg (a :: b :: c :: rest)

lemma IsCupChain.pairwise_lt {N : ℕ} {cfg : OrderedPlanarConfig N} {l : List (Fin N)}
    (h : IsCupChain cfg l) : l.Pairwise (· < ·) := by
  induction h with
  | nil => exact List.Pairwise.nil
  | single _ => exact List.pairwise_singleton _ _
  | pair _ _ hab =>
    exact List.Pairwise.cons (fun _ hy => by simp at hy; subst hy; exact hab)
      (List.pairwise_singleton _ _)
  | cons a b c rest hTurn _ ih =>
    refine List.Pairwise.cons ?_ ih
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hzTail
    · exact hTurn.1
    · have hbz : b < z := (List.pairwise_cons.mp ih).1 z hzTail
      exact lt_trans hTurn.1 hbz

lemma IsCapChain.pairwise_lt {N : ℕ} {cfg : OrderedPlanarConfig N} {l : List (Fin N)}
    (h : IsCapChain cfg l) : l.Pairwise (· < ·) := by
  induction h with
  | nil => exact List.Pairwise.nil
  | single _ => exact List.pairwise_singleton _ _
  | pair _ _ hab =>
    exact List.Pairwise.cons (fun _ hy => by simp at hy; subst hy; exact hab)
      (List.pairwise_singleton _ _)
  | cons a b c rest hTurn _ ih =>
    refine List.Pairwise.cons ?_ ih
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hzTail
    · exact hTurn.1
    · have hbz : b < z := (List.pairwise_cons.mp ih).1 z hzTail
      exact lt_trans hTurn.1 hbz

lemma IsCupChain.nodup {N : ℕ} {cfg : OrderedPlanarConfig N} {l : List (Fin N)}
    (h : IsCupChain cfg l) : l.Nodup :=
  h.pairwise_lt.imp (fun hlt => ne_of_lt hlt)

lemma IsCapChain.nodup {N : ℕ} {cfg : OrderedPlanarConfig N} {l : List (Fin N)}
    (h : IsCapChain cfg l) : l.Nodup :=
  h.pairwise_lt.imp (fun hlt => ne_of_lt hlt)

lemma cupTriple_reflectVertical_iff {N : ℕ} (cfg : OrderedPlanarConfig N) (i j k : Fin N) :
    cfg.reflectVertical.CupTriple i j k ↔ cfg.CapTriple i j k := by
  unfold OrderedPlanarConfig.CupTriple OrderedPlanarConfig.CapTriple
    OrderedPlanarConfig.reflectVertical
  simp only
  rw [orient_reflect_vertical]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by linarith⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by linarith⟩

lemma isCupChain_reflectVertical_iff {N : ℕ} (cfg : OrderedPlanarConfig N) (l : List (Fin N)) :
    IsCupChain cfg.reflectVertical l ↔ IsCapChain cfg l := by
  constructor
  · intro h
    induction h with
    | nil => exact IsCapChain.nil
    | single a => exact IsCapChain.single a
    | pair a b hab => exact IsCapChain.pair a b hab
    | cons a b c rest hTurn _ ih =>
      exact IsCapChain.cons a b c rest ((cupTriple_reflectVertical_iff cfg a b c).mp hTurn) ih
  · intro h
    induction h with
    | nil => exact IsCupChain.nil
    | single a => exact IsCupChain.single a
    | pair a b hab => exact IsCupChain.pair a b hab
    | cons a b c rest hTurn _ ih =>
      exact IsCupChain.cons a b c rest ((cupTriple_reflectVertical_iff cfg a b c).mpr hTurn) ih

lemma isCapChain_reflectVertical_iff {N : ℕ} (cfg : OrderedPlanarConfig N) (l : List (Fin N)) :
    IsCapChain cfg.reflectVertical l ↔ IsCupChain cfg l := by
  have h := isCupChain_reflectVertical_iff cfg.reflectVertical l
  have hInv : cfg.reflectVertical.reflectVertical = cfg := by
    cases cfg
    simp [OrderedPlanarConfig.reflectVertical]
  rw [hInv] at h
  exact h.symm

/-- Every ordered triple `u < v < w` of vertices appearing in a cup chain is a cup triple. -/
theorem IsCupChain.all_triples {N : ℕ} {cfg : OrderedPlanarConfig N} {l : List (Fin N)}
    (h : IsCupChain cfg l) :
    ∀ u ∈ l, ∀ v ∈ l, ∀ w ∈ l, u < v → v < w → cfg.CupTriple u v w := by
  induction h with
  | nil => intro u hu; simp at hu
  | single a =>
    intro u hu v hv _ _ huv
    simp at hu hv; subst hu; subst hv; exact absurd huv (lt_irrefl _)
  | pair a b _ =>
    intro u hu v hv w hw huv hvw
    simp at hu hv hw
    rcases hu with hu1 | hu2 <;> rcases hv with hv1 | hv2 <;> rcases hw with hw1 | hw2 <;>
      subst_vars <;> omega
  | cons a b c rest hTurn hTail ih =>
    intro u hu v hv w hw huv hvw
    have hPw := hTail.pairwise_lt
    have hbMin : ∀ z ∈ c :: rest, b < z := (List.pairwise_cons.mp hPw).1
    have haMin : ∀ z ∈ b :: c :: rest, a < z := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hzc
      · exact hTurn.1
      · exact lt_trans hTurn.1 (hbMin z hzc)
    rcases List.mem_cons.mp hu with rfl | huTail
    · have hvTail : v ∈ b :: c :: rest := by
        rcases List.mem_cons.mp hv with rfl | hvt
        · exact absurd huv (lt_irrefl _)
        · exact hvt
      have hwTail : w ∈ b :: c :: rest := by
        rcases List.mem_cons.mp hw with rfl | hwt
        · exact absurd (lt_trans huv hvw) (lt_irrefl _)
        · exact hwt
      -- First show that for every z ∈ c :: rest, cfg.CupTriple u b z holds (here u = a)!
      have hubz : ∀ z ∈ c :: rest, cfg.CupTriple u b z := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hzRest
        · exact hTurn
        · have hbcz : cfg.CupTriple b c z :=
            ih b (by simp) c (by simp) z (by simp [hzRest]) hTurn.2.1
              ((List.pairwise_cons.mp (List.pairwise_cons.mp hPw).2).1 z hzRest)
          have hPkt := signotope_packet_of_x_ordered
            (cfg.xStrictMono hTurn.1) (cfg.xStrictMono hTurn.2.1) (cfg.xStrictMono hbcz.2.1)
          exact ⟨hTurn.1, lt_trans hTurn.2.1 hbcz.2.1, (hPkt.2.1 ⟨hTurn.2.2, hbcz.2.2⟩).1⟩
      rcases List.mem_cons.mp hvTail with rfl | hvCRest
      · have hwCRest : w ∈ c :: rest := by
          rcases List.mem_cons.mp hwTail with rfl | hwc
          · exact absurd hvw (lt_irrefl _)
          · exact hwc
        exact hubz w hwCRest
      · have hwCRest : w ∈ c :: rest := by
          rcases List.mem_cons.mp hwTail with rfl | hwc
          · exfalso; exact absurd (lt_trans (hbMin v hvCRest) hvw) (lt_irrefl _)
          · exact hwc
        have hbvw : cfg.CupTriple b v w :=
          ih b (by simp) v (List.mem_cons_of_mem b hvCRest) w (List.mem_cons_of_mem b hwCRest)
            (hbMin v hvCRest) hvw
        have hubv : cfg.CupTriple u b v := hubz v hvCRest
        have hPkt := signotope_packet_of_x_ordered
          (cfg.xStrictMono hubv.1) (cfg.xStrictMono hubv.2.1) (cfg.xStrictMono hbvw.2.1)
        exact ⟨lt_trans hubv.1 hubv.2.1, hvw, (hPkt.2.1 ⟨hubv.2.2, hbvw.2.2⟩).2⟩
    · have hvTail : v ∈ b :: c :: rest := by
        rcases List.mem_cons.mp hv with rfl | hvt
        · exfalso; exact absurd (lt_trans (haMin u huTail) huv) (lt_irrefl _)
        · exact hvt
      have hwTail : w ∈ b :: c :: rest := by
        rcases List.mem_cons.mp hw with rfl | hwt
        · exfalso; exact absurd (lt_trans (haMin u huTail) (lt_trans huv hvw)) (lt_irrefl _)
        · exact hwt
      exact ih u huTail v hvTail w hwTail huv hvw

/-- Every ordered triple `u < v < w` of vertices appearing in a cap chain is a cap triple. -/
theorem IsCapChain.all_triples {N : ℕ} {cfg : OrderedPlanarConfig N} {l : List (Fin N)}
    (h : IsCapChain cfg l) :
    ∀ u ∈ l, ∀ v ∈ l, ∀ w ∈ l, u < v → v < w → cfg.CapTriple u v w := by
  have hCup : IsCupChain cfg.reflectVertical l :=
    (isCupChain_reflectVertical_iff cfg l).mpr h
  intro u hu v hv w hw huv hvw
  exact (cupTriple_reflectVertical_iff cfg u v w).mp (hCup.all_triples u hu v hv w hw huv hvw)

lemma isCupChain_of_pairwise_all_triples {N : ℕ} {cfg : OrderedPlanarConfig N}
    (l : List (Fin N)) (hPw : l.Pairwise (· < ·))
    (hAll : ∀ u ∈ l, ∀ v ∈ l, ∀ w ∈ l, u < v → v < w → cfg.CupTriple u v w) :
    IsCupChain cfg l := by
  match l with
  | [] => exact IsCupChain.nil
  | [a] => exact IsCupChain.single a
  | [a, b] =>
    have hab : a < b := (List.pairwise_cons.mp hPw).1 b (by simp)
    exact IsCupChain.pair a b hab
  | a :: b :: c :: rest =>
    have hPwCons := List.pairwise_cons.mp hPw
    have hab : a < b := hPwCons.1 b (by simp)
    have hbc : b < c := (List.pairwise_cons.mp hPwCons.2).1 c (by simp)
    have hTurn : cfg.CupTriple a b c :=
      hAll a (by simp) b (by simp) c (by simp) hab hbc
    have hTail : IsCupChain cfg (b :: c :: rest) :=
      isCupChain_of_pairwise_all_triples (b :: c :: rest) hPwCons.2
        (fun u hu v hv w hw => hAll u (List.mem_cons_of_mem a hu)
          v (List.mem_cons_of_mem a hv) w (List.mem_cons_of_mem a hw))
    exact IsCupChain.cons a b c rest hTurn hTail

lemma isCapChain_of_pairwise_all_triples {N : ℕ} {cfg : OrderedPlanarConfig N}
    (l : List (Fin N)) (hPw : l.Pairwise (· < ·))
    (hAll : ∀ u ∈ l, ∀ v ∈ l, ∀ w ∈ l, u < v → v < w → cfg.CapTriple u v w) :
    IsCapChain cfg l := by
  rw [← isCupChain_reflectVertical_iff]
  refine isCupChain_of_pairwise_all_triples l hPw ?_
  intro u hu v hv w hw huv hvw
  exact (cupTriple_reflectVertical_iff cfg u v w).mpr (hAll u hu v hv w hw huv hvw)

lemma IsCupChain.sublist {N : ℕ} {cfg : OrderedPlanarConfig N} {l l' : List (Fin N)}
    (hSub : l'.Sublist l) (h : IsCupChain cfg l) : IsCupChain cfg l' :=
  isCupChain_of_pairwise_all_triples l' (h.pairwise_lt.sublist hSub)
    (fun u hu v hv w hw => h.all_triples u (hSub.subset hu) v (hSub.subset hv) w (hSub.subset hw))

lemma IsCapChain.sublist {N : ℕ} {cfg : OrderedPlanarConfig N} {l l' : List (Fin N)}
    (hSub : l'.Sublist l) (h : IsCapChain cfg l) : IsCapChain cfg l' :=
  isCapChain_of_pairwise_all_triples l' (h.pairwise_lt.sublist hSub)
    (fun u hu v hv w hw => h.all_triples u (hSub.subset hu) v (hSub.subset hv) w (hSub.subset hw))

lemma IsCupChain.snoc {N : ℕ} {cfg : OrderedPlanarConfig N} {init : List (Fin N)}
    {u t z : Fin N} (hChain : IsCupChain cfg (init ++ [u, t])) (hTurn : cfg.CupTriple u t z) :
    IsCupChain cfg (init ++ [u, t, z]) := by
  have hPwOld : (init ++ [u, t]).Pairwise (· < ·) := hChain.pairwise_lt
  have hInitLt : ∀ x ∈ init, x < u := by
    intro x hx
    exact (List.pairwise_append.mp hPwOld).2.2 x hx u (by simp)
  have hut : u < t := hTurn.1
  have htz : t < z := hTurn.2.1
  have hEqAppend : init ++ [u, t, z] = (init ++ [u, t]) ++ [z] := by simp
  have hPwNew : (init ++ [u, t, z]).Pairwise (· < ·) := by
    rw [hEqAppend, List.pairwise_append]
    refine ⟨hPwOld, List.pairwise_singleton _ _, ?_⟩
    intro x hx y hy
    simp at hy; subst hy
    rcases List.mem_append.mp hx with hxInit | hxUT
    · exact lt_trans (hInitLt x hxInit) (lt_trans hut htz)
    · simp at hxUT
      rcases hxUT with rfl | rfl
      · exact lt_trans hut htz
      · exact htz
  refine isCupChain_of_pairwise_all_triples (init ++ [u, t, z]) hPwNew ?_
  intro x hx y hy w hw hxy hyw
  rw [hEqAppend] at hx hy hw
  rcases List.mem_append.mp hw with hwOld | hwZ
  · have hxOld : x ∈ init ++ [u, t] := by
      rcases List.mem_append.mp hx with h1 | h2
      · exact h1
      · simp at h2; subst h2
        exfalso
        have hwLtZ : w < x := by
          rcases List.mem_append.mp hwOld with hwI | hwUT
          · exact lt_trans (hInitLt w hwI) (lt_trans hut htz)
          · simp at hwUT; rcases hwUT with rfl | rfl
            · exact lt_trans hut htz
            · exact htz
        exact absurd (lt_trans (lt_trans hxy hyw) hwLtZ) (lt_irrefl _)
    have hyOld : y ∈ init ++ [u, t] := by
      rcases List.mem_append.mp hy with h1 | h2
      · exact h1
      · simp at h2; subst h2
        exfalso
        have hwLtZ : w < y := by
          rcases List.mem_append.mp hwOld with hwI | hwUT
          · exact lt_trans (hInitLt w hwI) (lt_trans hut htz)
          · simp at hwUT; rcases hwUT with rfl | rfl
            · exact lt_trans hut htz
            · exact htz
        exact absurd (lt_trans hyw hwLtZ) (lt_irrefl _)
    exact hChain.all_triples x hxOld y hyOld w hwOld hxy hyw
  · simp at hwZ; subst hwZ
    have hxOld : x ∈ init ++ [u, t] := by
      rcases List.mem_append.mp hx with h1 | h2
      · exact h1
      · simp at h2; subst h2; exact absurd (lt_trans hxy hyw) (lt_irrefl _)
    have hyOld : y ∈ init ++ [u, t] := by
      rcases List.mem_append.mp hy with h1 | h2
      · exact h1
      · simp at h2; subst h2; exact absurd hyw (lt_irrefl _)
    -- First establish `CupTriple q t w` for every `q ∈ init ++ [u]`!
    have hToTZ : ∀ q ∈ init ++ [u, t], q < t → cfg.CupTriple q t w := by
      intro q hq hqt
      rcases List.mem_append.mp hq with hqInit | hqUT
      · have hqu : q < u := hInitLt q hqInit
        have hqut : cfg.CupTriple q u t :=
          hChain.all_triples q (List.mem_append_left _ hqInit) u (by simp) t (by simp) hqu hut
        have hPkt := signotope_packet_of_x_ordered
          (cfg.xStrictMono hqu) (cfg.xStrictMono hut) (cfg.xStrictMono htz)
        exact ⟨hqt, htz, (hPkt.2.1 ⟨hqut.2.2, hTurn.2.2⟩).2⟩
      · simp at hqUT
        rcases hqUT with rfl | rfl
        · exact hTurn
        · exact absurd hqt (lt_irrefl _)
    have hytLe : y ≤ t := by
      rcases List.mem_append.mp hyOld with hyInit | hyUT
      · exact le_of_lt (lt_trans (hInitLt y hyInit) hut)
      · simp at hyUT; rcases hyUT with rfl | rfl
        · exact le_of_lt hut
        · exact le_refl _
    rcases eq_or_lt_of_le hytLe with rfl | hytLt
    · exact hToTZ x hxOld hxy
    · have hxyt : cfg.CupTriple x y t := hChain.all_triples x hxOld y hyOld t (by simp) hxy hytLt
      have hytw : cfg.CupTriple y t w := hToTZ y hyOld hytLt
      have hPkt := signotope_packet_of_x_ordered
        (cfg.xStrictMono hxy) (cfg.xStrictMono hytLt) (cfg.xStrictMono htz)
      exact ⟨hxy, hyw, (hPkt.2.1 ⟨hxyt.2.2, hytw.2.2⟩).1⟩

lemma IsCapChain.snoc {N : ℕ} {cfg : OrderedPlanarConfig N} {init : List (Fin N)}
    {u t z : Fin N} (hChain : IsCapChain cfg (init ++ [u, t])) (hTurn : cfg.CapTriple u t z) :
    IsCapChain cfg (init ++ [u, t, z]) := by
  rw [← isCupChain_reflectVertical_iff] at hChain ⊢
  exact hChain.snoc ((cupTriple_reflectVertical_iff cfg u t z).mpr hTurn)

/-- Supporting-line lemma for an interior cup vertex across a common-endpoint cup/cap pair. -/
lemma common_endpoints_interior_cup_notMem_hull {N : ℕ} {cfg : OrderedPlanarConfig N}
    {U A : List (Fin N)} {a b v : Fin N}
    (hCup : IsCupChain cfg U) (hCap : IsCapChain cfg A)
    (haU : a ∈ U) (hbU : b ∈ U) (haA : a ∈ A) (hbA : b ∈ A)
    (_hMinU : ∀ z ∈ U, a ≤ z) (_hMaxU : ∀ z ∈ U, z ≤ b)
    (hMinA : ∀ z ∈ A, a ≤ z) (hMaxA : ∀ z ∈ A, z ≤ b)
    (hvU : v ∈ U) (hav : a < v) (hvb : v < b) :
    cfg.pts v ∉ convexHull ℝ
      ((((U.toFinset ∪ A.toFinset).erase v).image cfg.pts : Finset Point) : Set Point) := by
  classical
  let ULeft : Finset (Fin N) := U.toFinset.filter (· < v)
  let URight : Finset (Fin N) := U.toFinset.filter (v < ·)
  have haLeft : a ∈ ULeft := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr haU, hav⟩
  have hbRight : b ∈ URight := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hbU, hvb⟩
  let u : Fin N := ULeft.max' ⟨a, haLeft⟩
  let w : Fin N := URight.min' ⟨b, hbRight⟩
  have huMem : u ∈ ULeft := Finset.max'_mem ULeft ⟨a, haLeft⟩
  have hwMem : w ∈ URight := Finset.min'_mem URight ⟨b, hbRight⟩
  have huU : u ∈ U := List.mem_toFinset.mp (Finset.mem_filter.mp huMem).1
  have huv : u < v := (Finset.mem_filter.mp huMem).2
  have hwU : w ∈ U := List.mem_toFinset.mp (Finset.mem_filter.mp hwMem).1
  have hvw : v < w := (Finset.mem_filter.mp hwMem).2
  have hTurnUVW : cfg.CupTriple u v w := hCup.all_triples u huU v hvU w hwU huv hvw
  have hSlopeLt : cfg.slope u v < cfg.slope v w :=
    (cfg.slope_lt_iff_cupTriple huv hvw).mpr hTurnUVW
  let m : ℝ := (cfg.slope u v + cfg.slope v w) / 2
  have hm1 : cfg.slope u v < m := by dsimp [m]; linarith
  have hm2 : m < cfg.slope v w := by dsimp [m]; linarith
  -- Every vertex z ∈ (U ∪ A) \ {v} satisfies `-m * (pts v).1 + (pts v).2 < -m * (pts z).1 + (pts z).2`!
  have hSepU : ∀ z ∈ U, z ≠ v →
      -m * (cfg.pts v).1 + (cfg.pts v).2 < -m * (cfg.pts z).1 + (cfg.pts z).2 := by
    intro z hzU hzv
    rcases lt_or_gt_of_ne hzv with hzvLt | hvzLt
    · have hzLeft : z ∈ ULeft := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hzU, hzvLt⟩
      have hzu : z ≤ u := Finset.le_max' ULeft z hzLeft
      have hSlopeZV : cfg.slope z v < m := by
        rcases eq_or_lt_of_le hzu with rfl | hzuLt
        · exact hm1
        · have hTurnZUV : cfg.CupTriple z u v := hCup.all_triples z hzU u huU v hvU hzuLt huv
          exact lt_trans (cfg.slope_mid_bounds_of_cupTriple hTurnZUV).2 hm1
      have hdx : 0 < (cfg.pts v).1 - (cfg.pts z).1 := sub_pos.mpr (cfg.xStrictMono hzvLt)
      unfold OrderedPlanarConfig.slope at hSlopeZV
      have hMul : (cfg.pts v).2 - (cfg.pts z).2 < m * ((cfg.pts v).1 - (cfg.pts z).1) :=
        (div_lt_iff₀ hdx).mp hSlopeZV
      linarith
    · have hzRight : z ∈ URight := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hzU, hvzLt⟩
      have hwz : w ≤ z := Finset.min'_le URight z hzRight
      have hSlopeVZ : m < cfg.slope v z := by
        rcases eq_or_lt_of_le hwz with rfl | hwzLt
        · exact hm2
        · have hTurnVWZ : cfg.CupTriple v w z := hCup.all_triples v hvU w hwU z hzU hvw hwzLt
          exact lt_trans hm2 (cfg.slope_mid_bounds_of_cupTriple hTurnVWZ).1
      have hdx : 0 < (cfg.pts z).1 - (cfg.pts v).1 := sub_pos.mpr (cfg.xStrictMono hvzLt)
      unfold OrderedPlanarConfig.slope at hSlopeVZ
      have hMul : m * ((cfg.pts z).1 - (cfg.pts v).1) < (cfg.pts z).2 - (cfg.pts v).2 :=
        (lt_div_iff₀ hdx).mp hSlopeVZ
      linarith
  have hSepA : ∀ z ∈ A,
      -m * (cfg.pts v).1 + (cfg.pts v).2 < -m * (cfg.pts z).1 + (cfg.pts z).2 := by
    intro z hzA
    have haz : a ≤ z := hMinA z hzA
    have hzb : z ≤ b := hMaxA z hzA
    rcases eq_or_lt_of_le haz with hazEq | hazLt
    · rw [← hazEq]; exact hSepU a haU (ne_of_lt hav)
    · rcases eq_or_lt_of_le hzb with hzbEq | hzbLt
      · rw [hzbEq]; exact hSepU b hbU (ne_of_gt hvb)
      · -- `a < z < b` in `A`, so `(a, z, b)` is a cap triple (`orient a z b < 0`)!
        have hCapAZB : cfg.CapTriple a z b := hCap.all_triples a haA z hzA b hbA hazLt hzbLt
        have hLa : -m * (cfg.pts v).1 + (cfg.pts v).2 < -m * (cfg.pts a).1 + (cfg.pts a).2 :=
          hSepU a haU (ne_of_lt hav)
        have hLb : -m * (cfg.pts v).1 + (cfg.pts v).2 < -m * (cfg.pts b).1 + (cfg.pts b).2 :=
          hSepU b hbU (ne_of_gt hvb)
        have hdxa : 0 < (cfg.pts z).1 - (cfg.pts a).1 := sub_pos.mpr (cfg.xStrictMono hazLt)
        have hdxb : 0 < (cfg.pts b).1 - (cfg.pts z).1 := sub_pos.mpr (cfg.xStrictMono hzbLt)
        have hdxab : 0 < (cfg.pts b).1 - (cfg.pts a).1 := by linarith
        have hOrientNeg : orient (cfg.pts a) (cfg.pts z) (cfg.pts b) < 0 := hCapAZB.2.2
        unfold orient at hOrientNeg
        -- Algebraic identity:
        -- ((pts b).1 - (pts a).1) * (-m * (pts z).1 + (pts z).2)
        --   = ((pts b).1 - (pts z).1) * (-m * (pts a).1 + (pts a).2)
        --   + ((pts z).1 - (pts a).1) * (-m * (pts b).1 + (pts b).2)
        --   - orient (pts a) (pts z) (pts b) !!
        have hId :
            ((cfg.pts b).1 - (cfg.pts a).1) * (-m * (cfg.pts z).1 + (cfg.pts z).2) =
              ((cfg.pts b).1 - (cfg.pts z).1) * (-m * (cfg.pts a).1 + (cfg.pts a).2) +
              ((cfg.pts z).1 - (cfg.pts a).1) * (-m * (cfg.pts b).1 + (cfg.pts b).2) -
              ((cfg.pts z).1 - (cfg.pts a).1) * ((cfg.pts b).2 - (cfg.pts a).2) +
              ((cfg.pts z).2 - (cfg.pts a).2) * ((cfg.pts b).1 - (cfg.pts a).1) := by
          ring
        have hProdGt :
            ((cfg.pts b).1 - (cfg.pts a).1) * (-m * (cfg.pts v).1 + (cfg.pts v).2) <
              ((cfg.pts b).1 - (cfg.pts a).1) * (-m * (cfg.pts z).1 + (cfg.pts z).2) := by
          nlinarith
        nlinarith
  refine notMem_convexHull_of_linear_sep (-m) 1 ?_
  intro p hp
  rcases Finset.mem_image.mp hp with ⟨z, hz, rfl⟩
  simp only [Finset.mem_erase, Finset.mem_union, List.mem_toFinset] at hz
  rcases hz with ⟨hzv, hzU | hzA⟩
  · simpa using hSepU z hzU hzv
  · simpa using hSepA z hzA

/-- A cup chain `U` and a cap chain `A` sharing common leftmost endpoint `a` and rightmost
endpoint `b` (`a < b`) have disjoint interiors and form a convex polygon of cardinality
`U.length + A.length - 2`. -/
theorem common_endpoints_cup_cap_disjoint_and_convex {N : ℕ} {cfg : OrderedPlanarConfig N}
    {U A : List (Fin N)} {a b : Fin N}
    (hab : a < b)
    (hCup : IsCupChain cfg U) (hCap : IsCapChain cfg A)
    (haU : a ∈ U) (hbU : b ∈ U) (haA : a ∈ A) (hbA : b ∈ A)
    (hMinU : ∀ z ∈ U, a ≤ z) (hMaxU : ∀ z ∈ U, z ≤ b)
    (hMinA : ∀ z ∈ A, a ≤ z) (hMaxA : ∀ z ∈ A, z ≤ b) :
    (U.toFinset ∩ A.toFinset) = ({a, b} : Finset (Fin N)) ∧
    ((U.toFinset ∪ A.toFinset).image cfg.pts).card + 2 = U.length + A.length ∧
    InConvexPosition ((U.toFinset ∪ A.toFinset).image cfg.pts) := by
  classical
  have hInter : U.toFinset ∩ A.toFinset = ({a, b} : Finset (Fin N)) := by
    ext z
    simp only [Finset.mem_inter, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hzU, hzA⟩
      rcases eq_or_lt_of_le (hMinU z hzU) with rfl | haz
      · exact Or.inl rfl
      · rcases eq_or_lt_of_le (hMaxU z hzU) with rfl | hzb
        · exact Or.inr rfl
        · exfalso
          have h1 := hCup.all_triples a haU z hzU b hbU haz hzb
          have h2 := hCap.all_triples a haA z hzA b hbA haz hzb
          exact cfg.not_cupTriple_and_capTriple ⟨h1, h2⟩
    · rintro (rfl | rfl)
      · exact ⟨haU, haA⟩
      · exact ⟨hbU, hbA⟩
  have hCardU : U.toFinset.card = U.length := List.toFinset_card_of_nodup hCup.nodup
  have hCardA : A.toFinset.card = A.length := List.toFinset_card_of_nodup hCap.nodup
  have hCardInter : (U.toFinset ∩ A.toFinset).card = 2 := by
    rw [hInter, Finset.card_pair (ne_of_lt hab)]
  have hCardUnion : (U.toFinset ∪ A.toFinset).card + 2 = U.length + A.length := by
    have hIU := Finset.card_union_add_card_inter U.toFinset A.toFinset
    omega
  have hCardImg :
      ((U.toFinset ∪ A.toFinset).image cfg.pts).card = (U.toFinset ∪ A.toFinset).card :=
    Finset.card_image_of_injective _ cfg.pts_injective
  refine ⟨hInter, by omega, ?_⟩
  let I : Finset (Fin N) := U.toFinset ∪ A.toFinset
  rw [inConvexPosition_iff_notMem_convexHull_erase]
  intro p hp
  rcases Finset.mem_image.mp hp with ⟨v, hvI, rfl⟩
  have hEraseImg :
      (I.image cfg.pts).erase (cfg.pts v) = (I.erase v).image cfg.pts := by
    ext q
    simp only [Finset.mem_erase, Finset.mem_image]
    constructor
    · rintro ⟨hne, z, hz, rfl⟩
      exact ⟨z, ⟨fun hEq => hne (congrArg _ hEq), hz⟩, rfl⟩
    · rintro ⟨z, ⟨hzne, hz⟩, rfl⟩
      exact ⟨fun hEq => hzne (cfg.pts_injective hEq), z, hz, rfl⟩
  rw [hEraseImg]
  have havLe : a ≤ v := by
    rcases Finset.mem_union.mp hvI with hvU | hvA
    · exact hMinU v (List.mem_toFinset.mp hvU)
    · exact hMinA v (List.mem_toFinset.mp hvA)
  have hvbLe : v ≤ b := by
    rcases Finset.mem_union.mp hvI with hvU | hvA
    · exact hMaxU v (List.mem_toFinset.mp hvU)
    · exact hMaxA v (List.mem_toFinset.mp hvA)
  rcases eq_or_lt_of_le havLe with rfl | havLt
  · -- Leftmost vertex `a`: separated by `alpha = 1, beta = 0`!
    refine notMem_convexHull_of_linear_sep 1 0 ?_
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨z, hz, rfl⟩
    have hza : z ≠ a := (Finset.mem_erase.mp hz).1
    have hzLe : a ≤ z := by
      rcases Finset.mem_union.mp (Finset.mem_erase.mp hz).2 with hzU | hzA
      · exact hMinU z (List.mem_toFinset.mp hzU)
      · exact hMinA z (List.mem_toFinset.mp hzA)
    have hlt : a < z := lt_of_le_of_ne hzLe hza.symm
    have hxlt : (cfg.pts a).1 < (cfg.pts z).1 := cfg.xStrictMono hlt
    linarith
  · rcases eq_or_lt_of_le hvbLe with hvbEq | hvbLt
    · rw [hvbEq]
      refine notMem_convexHull_of_linear_sep (-1) 0 ?_
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨z, hz, rfl⟩
      have hzb : z ≠ b := (Finset.mem_erase.mp hz).1
      have hzLe : z ≤ b := by
        rcases Finset.mem_union.mp (Finset.mem_erase.mp hz).2 with hzU | hzA
        · exact hMaxU z (List.mem_toFinset.mp hzU)
        · exact hMaxA z (List.mem_toFinset.mp hzA)
      have hlt : z < b := lt_of_le_of_ne hzLe hzb
      have hxlt : (cfg.pts z).1 < (cfg.pts b).1 := cfg.xStrictMono hlt
      linarith
    · rcases Finset.mem_union.mp hvI with hvU | hvA
      · exact common_endpoints_interior_cup_notMem_hull hCup hCap
          haU hbU haA hbA hMinU hMaxU hMinA hMaxA
          (List.mem_toFinset.mp hvU) havLt hvbLt
      · -- Use vertical reflection symmetry to reuse `common_endpoints_interior_cup_notMem_hull`!
        have hCupRef : IsCupChain cfg.reflectVertical A :=
          (isCupChain_reflectVertical_iff cfg A).mpr hCap
        have hCapRef : IsCapChain cfg.reflectVertical U :=
          (isCapChain_reflectVertical_iff cfg U).mpr hCup
        have hNotRef := common_endpoints_interior_cup_notMem_hull hCupRef hCapRef
          haA hbA haU hbU hMinA hMaxA hMinU hMaxU
          (List.mem_toFinset.mp hvA) havLt hvbLt
        have hUnionComm : A.toFinset ∪ U.toFinset = I := Finset.union_comm _ _
        rw [hUnionComm] at hNotRef
        intro hIn
        -- If `cfg.pts v ∈ convexHull ((I.erase v).image cfg.pts)`, vertical reflection sends it to
        -- `cfg.reflectVertical.pts v ∈ convexHull ((I.erase v).image cfg.reflectVertical.pts)`!
        rw [Finset.mem_convexHull'] at hIn hNotRef
        rcases hIn with ⟨w, hwNonneg, hwSum, hwComb⟩
        apply hNotRef
        let ref : Point → Point := fun q => (q.1, -q.2)
        have hRefInv : ∀ q : Point, ref (ref q) = q := fun q => by ext <;> simp [ref]
        have hRefInj : Function.Injective ref := fun q1 q2 h => by
          have := congrArg ref h; simpa [hRefInv] using this
        have hImgEq :
            (I.erase v).image cfg.reflectVertical.pts =
              ((I.erase v).image cfg.pts).image ref := by
          rw [Finset.image_image]; rfl
        rw [hImgEq]
        have hInjSub : ∀ x ∈ (I.erase v).image cfg.pts, ∀ y ∈ (I.erase v).image cfg.pts,
            ref x = ref y → x = y := fun _ _ _ _ h => hRefInj h
        refine ⟨fun q => w (ref q), ?_, ?_, ?_⟩
        · intro q hq
          rcases Finset.mem_image.mp hq with ⟨y, hy, rfl⟩
          dsimp; rw [hRefInv]; exact hwNonneg y hy
        · rw [Finset.sum_image hInjSub]; simp_rw [hRefInv]; exact hwSum
        · have hv1 : ∑ y ∈ (I.erase v).image cfg.pts, w y * y.1 = (cfg.pts v).1 := by
            rw [← finset_sum_smul_fst, hwComb]
          have hv2 : ∑ y ∈ (I.erase v).image cfg.pts, w y * y.2 = (cfg.pts v).2 := by
            rw [← finset_sum_smul_snd, hwComb]
          ext
          · rw [finset_sum_smul_fst, Finset.sum_image hInjSub]
            simp_rw [hRefInv, ref]
            exact hv1
          · rw [finset_sum_smul_snd, Finset.sum_image hInjSub]
            simp_rw [hRefInv, ref]
            have hNeg :
                ∑ y ∈ (I.erase v).image cfg.pts, w y * (-y.2) =
                  -(∑ y ∈ (I.erase v).image cfg.pts, w y * y.2) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl ?_
              intro y _; ring
            rw [hNeg, hv2]
            rfl

lemma finset_sort_pairwise_lt {α : Type*} [LinearOrder α] (F : Finset α) :
    (F.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hLe : (F.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort F (· ≤ ·)
  have hNd : (F.sort (· ≤ ·)).Nodup := F.sort_nodup (· ≤ ·)
  exact (List.pairwise_and_iff.mpr ⟨hLe, hNd⟩).imp (fun h => lt_of_le_of_ne h.1 h.2)

end TruthMines.Results.PlanarHappyEndingProblem
