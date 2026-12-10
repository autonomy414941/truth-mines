import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.MeanInequalities
import Mathlib.Topology.Compactness.Compact
import TruthMines.HeilbronnTriangle.FiveAndSixPointPlanarBounds

/-!
# Exact Heilbronn numbers on the closed unit disk (Erdős Problem #507)

This file establishes the convex-position theory and unconditional small-`n` exact values for the
Heilbronn triangle problem on the closed unit disk `unitDisk = {p : Plane | ‖p‖ ≤ 1}`:

1. **Turning-angle, perimeter, and geometric-mean ear inequalities (`n ≥ 3`)**:
   Every counterclockwise convex `n`-gon `v` in `unitDisk` has perimeter at most `2 n sin(π / n)`
   and satisfies
   `∏ i, earArea v i ≤ (2 * sin(2π / n) * sin(π / n)^2)^n`,
   with equality on all `n.choose 3` minimum-area triples for the inscribed regular `n`-gon.
   Consequently, `diskConvexHeilbronnNumber n = 2 * sin(2π / n) * sin(π / n)^2` for all `n ≥ 3`.
2. **Sharp unit-disk convex polygon area bound (`h ≥ 3`)**:
   Every counterclockwise convex `h`-gon `v` in `unitDisk` satisfies
   `polygonArea v ≤ (h / 2) * sin(2π / h)` via closest-point translation and diagonal induction.
3. **Unconditional exact unit-disk Heilbronn numbers for `n = 3, 4, 5, 6`**:
   - `diskHeilbronnNumber 3 = 3 * √3 / 4`
   - `diskHeilbronnNumber 4 = 1`
   - `diskHeilbronnNumber 5 = √(50 - 10 * √5) / 8`
   - `diskHeilbronnNumber 6 = √3 / 4`
4. **Convex-position phase transition at `n = 8`**:
   `diskConvexHeilbronnNumber 8 = (√2 - 1) / 2 < sin(π / 7) / 2 ≤ diskHeilbronnNumber 8`,
   witnessed by the centered regular heptagon.
-/

set_option autoImplicit false

namespace TruthMines.HeilbronnTriangle

/-- The closed Euclidean unit disk `{p ∈ ℝ² | ‖p‖ ≤ 1}`. -/
def unitDisk : Set Plane := {p | ‖p‖ ≤ 1}

/-- Construct a planar point from explicit Cartesian coordinates. -/
def mkPlane (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

@[simp] theorem mkPlane_zero (x y : ℝ) : mkPlane x y 0 = x := rfl
@[simp] theorem mkPlane_one (x y : ℝ) : mkPlane x y 1 = y := rfl

/-- Explicit Cartesian dot product on `Plane`. -/
def dot2 (a b : Plane) : ℝ := a 0 * b 0 + a 1 * b 1

/-- Explicit 2D determinant (cross product) on `Plane`. -/
def cross2 (a b : Plane) : ℝ := a 0 * b 1 - a 1 * b 0

theorem plane_norm_sq (p : Plane) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
    Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

theorem mem_unitDisk_iff (p : Plane) : p ∈ unitDisk ↔ p 0 ^ 2 + p 1 ^ 2 ≤ 1 := by
  change ‖p‖ ≤ 1 ↔ p 0 ^ 2 + p 1 ^ 2 ≤ 1
  rw [← plane_norm_sq]
  exact ⟨fun h => by nlinarith [norm_nonneg p],
    fun h => by nlinarith [norm_nonneg p]⟩

theorem circlePoint_mem_unitDisk (θ : ℝ) : mkPlane (Real.cos θ) (Real.sin θ) ∈ unitDisk := by
  rw [mem_unitDisk_iff]
  simp [Real.cos_sq_add_sin_sq]

theorem origin_mem_unitDisk : mkPlane 0 0 ∈ unitDisk := by
  rw [mem_unitDisk_iff]; norm_num

theorem dot2_comm (a b : Plane) : dot2 a b = dot2 b a := by unfold dot2; ring

theorem cross2_anticomm (a b : Plane) : cross2 a b = -cross2 b a := by unfold cross2; ring

theorem dot2_sq_add_cross2_sq (a b : Plane) :
    dot2 a b ^ 2 + cross2 a b ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
  rw [plane_norm_sq, plane_norm_sq]
  unfold dot2 cross2
  ring

theorem abs_dot2_le (a b : Plane) : |dot2 a b| ≤ ‖a‖ * ‖b‖ := by
  have hsq : dot2 a b ^ 2 ≤ (‖a‖ * ‖b‖) ^ 2 := by
    have hid := dot2_sq_add_cross2_sq a b
    nlinarith [sq_nonneg (cross2 a b)]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (mul_nonneg (norm_nonneg a) (norm_nonneg b)))

theorem abs_cross2_le (a b : Plane) : |cross2 a b| ≤ ‖a‖ * ‖b‖ := by
  have hsq : cross2 a b ^ 2 ≤ (‖a‖ * ‖b‖) ^ 2 := by
    have hid := dot2_sq_add_cross2_sq a b
    nlinarith [sq_nonneg (dot2 a b)]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (mul_nonneg (norm_nonneg a) (norm_nonneg b)))

theorem norm_sub_sq_eq (a b : Plane) :
    ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * dot2 a b := by
  rw [plane_norm_sq, plane_norm_sq, plane_norm_sq]
  unfold dot2
  change (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 =
    a 0 ^ 2 + a 1 ^ 2 + (b 0 ^ 2 + b 1 ^ 2) - 2 * (a 0 * b 0 + a 1 * b 1)
  ring

theorem signedArea_eq_cross2 (p q r : Plane) :
    signedArea p q r = cross2 (q - p) (r - p) / 2 := by
  unfold signedArea cross2
  change ((q 0 - p 0) * (r 1 - p 1) - (r 0 - p 0) * (q 1 - p 1)) / 2 =
    ((q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)) / 2
  ring

theorem signedArea_zero_eq_cross2 (q r : Plane) :
    signedArea 0 q r = cross2 q r / 2 := by
  rw [signedArea_eq_cross2, sub_zero, sub_zero]

theorem triangleArea_le_two_of_unitDisk {p q r : Plane}
    (hp : p ∈ unitDisk) (hq : q ∈ unitDisk) (hr : r ∈ unitDisk) :
    triangleArea p q r ≤ 2 := by
  rw [triangleArea_eq_abs_signedArea, signedArea_eq_cross2, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1 : |cross2 (q - p) (r - p)| ≤ ‖q - p‖ * ‖r - p‖ := abs_cross2_le _ _
  have hqp : ‖q - p‖ ≤ 2 := by
    have := norm_sub_le q p
    have hq1 : ‖q‖ ≤ 1 := hq
    have hp1 : ‖p‖ ≤ 1 := hp
    linarith
  have hrp : ‖r - p‖ ≤ 2 := by
    have := norm_sub_le r p
    have hr1 : ‖r‖ ≤ 1 := hr
    have hp1 : ‖p‖ ≤ 1 := hp
    linarith
  have hmul : ‖q - p‖ * ‖r - p‖ ≤ 2 * 2 :=
    mul_le_mul hqp hrp (norm_nonneg _) (by norm_num)
  linarith

/-- The Heilbronn number of the closed unit disk for `n`-point configurations. -/
noncomputable def diskHeilbronnNumber (n : ℕ) : ℝ :=
  sSup {v | ∃ S : Finset Plane, S.card = n ∧ ↑S ⊆ unitDisk ∧ IsLeast (triangleAreas S) v}

/-- The convex-position Heilbronn number of the closed unit disk for `n` vertices in
counterclockwise convex position. -/
noncomputable def diskConvexHeilbronnNumber (n : ℕ) : ℝ :=
  sSup {v | ∃ f : Fin n → Plane, IsCCWConvexPolygon f ∧ (∀ i, f i ∈ unitDisk) ∧
    IsLeast (triangleAreas (Finset.univ.image f)) v}

/-- The minimum triangle area of an inscribed regular `n`-gon in the unit circle:
`2 sin(2π / n) sin²(π / n)`. -/
noncomputable def diskConvexPositionValue (n : ℕ) : ℝ :=
  2 * Real.sin (2 * Real.pi / n) * Real.sin (Real.pi / n) ^ 2

theorem minimum_le_diskHeilbronnNumber {S : Finset Plane} {v : ℝ} (hs : ↑S ⊆ unitDisk)
    (hv : IsLeast (triangleAreas S) v) : v ≤ diskHeilbronnNumber S.card := by
  unfold diskHeilbronnNumber
  apply le_csSup
  · refine ⟨2, ?_⟩
    rintro t ⟨T, _, hT, hmin⟩
    obtain ⟨p, hp, q, hq, r, hr, _, _, _, rfl⟩ := hmin.1
    exact triangleArea_le_two_of_unitDisk (hT hp) (hT hq) (hT hr)
  · exact ⟨S, rfl, hs, hv⟩

theorem minimum_le_diskConvexHeilbronnNumber {n : ℕ} {f : Fin n → Plane} {v : ℝ}
    (hconv : IsCCWConvexPolygon f) (hf : ∀ i, f i ∈ unitDisk)
    (hv : IsLeast (triangleAreas (Finset.univ.image f)) v) :
    v ≤ diskConvexHeilbronnNumber n := by
  unfold diskConvexHeilbronnNumber
  apply le_csSup
  · refine ⟨2, ?_⟩
    rintro t ⟨g, _, hg, hmin⟩
    obtain ⟨p, hp, q, hq, r, hr, _, _, _, rfl⟩ := hmin.1
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hr
    exact triangleArea_le_two_of_unitDisk (hg i) (hg j) (hg k)
  · exact ⟨f, hconv, hf, hv⟩

private theorem triangleArea_swap (p q r : Plane) : triangleArea p q r = triangleArea q p r := by
  simp only [triangleArea_eq_det]
  congr 1
  rw [abs_eq_abs]
  right
  ring

private theorem triangleArea_cycle (p q r : Plane) : triangleArea p q r = triangleArea q r p := by
  simp only [triangleArea_eq_det]
  congr 2
  ring

/-- Disk analogue of `realizes_minimum_of_ordered_triples`: certify an exact minimum triangle area
over all distinct triples of `f : Fin n → Plane` from ordered triples `i < j < k`. -/
theorem realizes_disk_minimum_of_ordered_triples {n : ℕ} (hn : 2 < n) (f : Fin n → Plane)
    (hf : ∀ i, f i ∈ unitDisk) {v : ℝ} (hv : 0 < v)
    (hl : ∀ i j k, i < j → j < k → v ≤ triangleArea (f i) (f j) (f k))
    (he : ∃ i j k, i < j ∧ j < k ∧ triangleArea (f i) (f j) (f k) = v) :
    Function.Injective f ∧ IsLeast (triangleAreas (Finset.univ.image f)) v ∧
      ∃ S : Finset Plane, S.card = n ∧ ↑S ⊆ unitDisk ∧ IsLeast (triangleAreas S) v := by
  classical
  have lower (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
      v ≤ triangleArea (f i) (f j) (f k) := by
    rcases lt_or_gt_of_ne hij with hij | hji
    · rcases lt_or_gt_of_ne hjk with hjk | hkj
      · exact hl i j k hij hjk
      · rcases lt_or_gt_of_ne hik with hik | hki
        · rw [triangleArea_swap, triangleArea_cycle]; exact hl i k j hik hkj
        · rw [← triangleArea_cycle]; exact hl k i j hki hij
    · rcases lt_or_gt_of_ne hik with hik | hki
      · rw [triangleArea_swap]; exact hl j i k hji hik
      · rcases lt_or_gt_of_ne hjk with hjk | hkj
        · rw [triangleArea_cycle]; exact hl j k i hjk hki
        · rw [triangleArea_cycle, triangleArea_swap]; exact hl k j i hkj hji
  have inj : Function.Injective f := by
    intro i j h
    by_contra hne
    obtain ⟨k, hki, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j hn
    have harea := lower i j k hne hkj.symm hki.symm
    simp [h, triangleArea_eq_det] at harea
    exact hv.not_ge harea
  let S := Finset.univ.image f
  have mem (i : Fin n) : f i ∈ S := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hleast : IsLeast (triangleAreas S) v := by
    refine ⟨?_, ?_⟩
    · obtain ⟨i, j, k, hij, hjk, heq⟩ := he
      exact ⟨_, mem i, _, mem j, _, mem k, inj.ne hij.ne, inj.ne hjk.ne,
        inj.ne (hij.trans hjk).ne, heq⟩
    · rintro z ⟨p, hp, q, hq, r, hr, hpq, hqr, hpr, rfl⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hr
      exact lower _ _ _ (fun h => hpq (congrArg f h)) (fun h => hqr (congrArg f h))
        (fun h => hpr (congrArg f h))
  refine ⟨inj, hleast, S, (Finset.card_image_of_injective _ inj).trans (Finset.card_fin n), ?_, hleast⟩
  intro p hp
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
  exact hf i

/-! ## Turning angles on the unit circle -/

/-- Normalization of a planar vector to unit length. -/
noncomputable def unitVec (p : Plane) : Plane := ‖p‖⁻¹ • p

theorem unitVec_norm {p : Plane} (hp : p ≠ 0) : ‖unitVec p‖ = 1 := by
  have hpos : 0 < ‖p‖ := norm_pos_iff.mpr hp
  unfold unitVec
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']

theorem norm_smul_unitVec (p : Plane) : ‖p‖ • unitVec p = p := by
  by_cases hp : p = 0
  · simp [hp, unitVec]
  · unfold unitVec
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hp), one_smul]

theorem cross2_smul_left (c : ℝ) (a b : Plane) : cross2 (c • a) b = c * cross2 a b := by
  unfold cross2
  change (c * a 0) * b 1 - (c * a 1) * b 0 = c * (a 0 * b 1 - a 1 * b 0)
  ring

theorem cross2_smul_right (c : ℝ) (a b : Plane) : cross2 a (c • b) = c * cross2 a b := by
  unfold cross2
  change a 0 * (c * b 1) - a 1 * (c * b 0) = c * (a 0 * b 1 - a 1 * b 0)
  ring

theorem dot2_smul_right (c : ℝ) (a b : Plane) : dot2 a (c • b) = c * dot2 a b := by
  unfold dot2
  change a 0 * (c * b 0) + a 1 * (c * b 1) = c * (a 0 * b 0 + a 1 * b 1)
  ring

theorem cross2_add_left (a b c : Plane) : cross2 (a + b) c = cross2 a c + cross2 b c := by
  unfold cross2
  change (a 0 + b 0) * c 1 - (a 1 + b 1) * c 0 = (a 0 * c 1 - a 1 * c 0) + (b 0 * c 1 - b 1 * c 0)
  ring

theorem cross2_add_right (a b c : Plane) : cross2 a (b + c) = cross2 a b + cross2 a c := by
  unfold cross2
  change a 0 * (b 1 + c 1) - a 1 * (b 0 + c 0) = (a 0 * b 1 - a 1 * b 0) + (a 0 * c 1 - a 1 * c 0)
  ring

theorem dot2_sub_right (a b c : Plane) : dot2 a (b - c) = dot2 a b - dot2 a c := by
  unfold dot2
  change a 0 * (b 0 - c 0) + a 1 * (b 1 - c 1) = (a 0 * b 0 + a 1 * b 1) - (a 0 * c 0 + a 1 * c 1)
  ring

theorem dot2_sub_left (a b c : Plane) : dot2 (a - b) c = dot2 a c - dot2 b c := by
  unfold dot2
  change (a 0 - b 0) * c 0 + (a 1 - b 1) * c 1 = (a 0 * c 0 + a 1 * c 1) - (b 0 * c 0 + b 1 * c 1)
  ring

@[simp] theorem cross2_self (a : Plane) : cross2 a a = 0 := by unfold cross2; ring

/-- The angle in `[0, π]` between unit vectors `a` and `b`, defined as `arccos(a · b)`. -/
noncomputable def unitTurnAngle (a b : Plane) : ℝ := Real.arccos (dot2 a b)

theorem unitTurnAngle_mem_Icc (a b : Plane) : unitTurnAngle a b ∈ Set.Icc 0 Real.pi :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

theorem cos_unitTurnAngle {a b : Plane} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    Real.cos (unitTurnAngle a b) = dot2 a b := by
  have habs : |dot2 a b| ≤ 1 := by simpa [ha, hb] using abs_dot2_le a b
  exact Real.cos_arccos (abs_le.mp habs).1 (abs_le.mp habs).2

theorem sin_unitTurnAngle {a b : Plane} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hcross : 0 ≤ cross2 a b) :
    Real.sin (unitTurnAngle a b) = cross2 a b := by
  rw [unitTurnAngle, Real.sin_arccos]
  have hid : 1 - dot2 a b ^ 2 = cross2 a b ^ 2 := by
    have h := dot2_sq_add_cross2_sq a b
    rw [ha, hb] at h
    linarith
  rw [hid, Real.sqrt_sq hcross]

theorem norm_sub_eq_two_sin_half_unitTurnAngle {a b : Plane} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ‖a - b‖ = 2 * Real.sin (unitTurnAngle a b / 2) := by
  have hθ := unitTurnAngle_mem_Icc a b
  have hhalf_nn : 0 ≤ Real.sin (unitTurnAngle a b / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.1, hθ.2])
  have hsq : ‖a - b‖ ^ 2 = (2 * Real.sin (unitTurnAngle a b / 2)) ^ 2 := by
    rw [norm_sub_sq_eq, ha, hb, ← cos_unitTurnAngle ha hb]
    have hdouble : unitTurnAngle a b = 2 * (unitTurnAngle a b / 2) := by ring
    have hcos : Real.cos (unitTurnAngle a b) =
        1 - 2 * Real.sin (unitTurnAngle a b / 2) ^ 2 := by
      conv_lhs => rw [hdouble]
      rw [Real.cos_two_mul']
      have hsc := Real.sin_sq_add_cos_sq (unitTurnAngle a b / 2)
      linarith
    rw [hcos]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

theorem unitTurnAngle_neg_left (a b : Plane) :
    unitTurnAngle (-a) b = Real.pi - unitTurnAngle a b := by
  unfold unitTurnAngle
  have hneg : dot2 (-a) b = -dot2 a b := by
    unfold dot2; change (-a 0) * b 0 + (-a 1) * b 1 = -(a 0 * b 0 + a 1 * b 1); ring
  rw [hneg, Real.arccos_neg]

theorem unitTurnAngle_neg_right (a b : Plane) :
    unitTurnAngle a (-b) = Real.pi - unitTurnAngle a b := by
  unfold unitTurnAngle
  have hneg : dot2 a (-b) = -dot2 a b := by
    unfold dot2; change a 0 * (-b 0) + a 1 * (-b 1) = -(a 0 * b 0 + a 1 * b 1); ring
  rw [hneg, Real.arccos_neg]

/-- Sub-arc angle addition on the unit circle: if unit vectors `a, b, c` satisfy
`a × b > 0`, `b × c > 0`, and `a × c > 0`, then `arccos(a · b) + arccos(b · c) = arccos(a · c)`. -/
theorem unitTurnAngle_add {a b c : Plane} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hab : 0 < cross2 a b) (hbc : 0 < cross2 b c) (hac : 0 < cross2 a c) :
    unitTurnAngle a b + unitTurnAngle b c = unitTurnAngle a c := by
  let θ₁ := unitTurnAngle a b
  let θ₂ := unitTurnAngle b c
  have hθ₁ := unitTurnAngle_mem_Icc a b
  have hθ₂ := unitTurnAngle_mem_Icc b c
  have hb_sq : b 0 ^ 2 + b 1 ^ 2 = 1 := by rw [← plane_norm_sq, hb]; norm_num
  have hcos_sum : Real.cos (θ₁ + θ₂) = dot2 a c := by
    rw [Real.cos_add, cos_unitTurnAngle ha hb, cos_unitTurnAngle hb hc,
      sin_unitTurnAngle ha hb hab.le, sin_unitTurnAngle hb hc hbc.le]
    have hid : dot2 a b * dot2 b c - cross2 a b * cross2 b c =
        (b 0 ^ 2 + b 1 ^ 2) * dot2 a c := by unfold dot2 cross2; ring
    rw [hid, hb_sq, one_mul]
  have hsin_sum : Real.sin (θ₁ + θ₂) = cross2 a c := by
    rw [Real.sin_add, sin_unitTurnAngle ha hb hab.le, cos_unitTurnAngle hb hc,
      cos_unitTurnAngle ha hb, sin_unitTurnAngle hb hc hbc.le]
    have hid : cross2 a b * dot2 b c + dot2 a b * cross2 b c =
        (b 0 ^ 2 + b 1 ^ 2) * cross2 a c := by unfold dot2 cross2; ring
    rw [hid, hb_sq, one_mul]
  have hsum_le_pi : θ₁ + θ₂ ≤ Real.pi := by
    by_contra hgt
    push Not at hgt
    by_cases hlt2 : θ₁ + θ₂ < 2 * Real.pi
    · have hsub_pos : 0 < θ₁ + θ₂ - Real.pi := by linarith
      have hsub_lt : θ₁ + θ₂ - Real.pi < Real.pi := by linarith
      have hsin_neg : Real.sin (θ₁ + θ₂) < 0 := by
        have h1 : Real.sin (θ₁ + θ₂) = -Real.sin (θ₁ + θ₂ - Real.pi) := by
          have hsp : θ₁ + θ₂ = (θ₁ + θ₂ - Real.pi) + Real.pi := by ring
          conv_lhs => rw [hsp]
          rw [Real.sin_add_pi]
        linarith [Real.sin_pos_of_pos_of_lt_pi hsub_pos hsub_lt]
      linarith
    · have hge2 : θ₁ + θ₂ = 2 * Real.pi := by linarith [hθ₁.2, hθ₂.2]
      rw [hge2, Real.sin_two_pi] at hsin_sum
      linarith
  have harc := Real.arccos_cos (by linarith [hθ₁.1, hθ₂.1]) hsum_le_pi
  rw [hcos_sum] at harc
  exact harc.symm

/-- Any three unit vectors surrounding the origin in counterclockwise order (`u₀ × u₁ > 0`,
`u₁ × u₂ > 0`, `u₂ × u₀ > 0`) have turning angles summing to `2π`. -/
theorem triangle_unitTurnAngle_sum {u₀ u₁ u₂ : Plane}
    (h₀ : ‖u₀‖ = 1) (h₁ : ‖u₁‖ = 1) (h₂ : ‖u₂‖ = 1)
    (hc₀ : 0 < cross2 u₀ u₁) (hc₁ : 0 < cross2 u₁ u₂) (hc₂ : 0 < cross2 u₂ u₀) :
    unitTurnAngle u₀ u₁ + unitTurnAngle u₁ u₂ + unitTurnAngle u₂ u₀ = 2 * Real.pi := by
  have hneg₀ : ‖-u₀‖ = 1 := by rw [norm_neg, h₀]
  have h10 : 0 < cross2 u₁ (-u₀) := by
    have : cross2 u₁ (-u₀) = cross2 u₀ u₁ := by
      unfold cross2; change u₁ 0 * (-u₀ 1) - u₁ 1 * (-u₀ 0) = u₀ 0 * u₁ 1 - u₀ 1 * u₁ 0; ring
    linarith
  have h02 : 0 < cross2 (-u₀) u₂ := by
    have : cross2 (-u₀) u₂ = cross2 u₂ u₀ := by
      unfold cross2; change (-u₀ 0) * u₂ 1 - (-u₀ 1) * u₂ 0 = u₂ 0 * u₀ 1 - u₂ 1 * u₀ 0; ring
    linarith
  have hadd := unitTurnAngle_add h₁ hneg₀ h₂ h10 h02 hc₁
  rw [unitTurnAngle_neg_right, unitTurnAngle_neg_left,
    show unitTurnAngle u₁ u₀ = unitTurnAngle u₀ u₁ by unfold unitTurnAngle; rw [dot2_comm],
    show unitTurnAngle u₀ u₂ = unitTurnAngle u₂ u₀ by unfold unitTurnAngle; rw [dot2_comm]] at hadd
  linarith

/-- Edge direction unit vector `u_i = (v_{i+1} - v_i) / ‖v_{i+1} - v_i‖` of an `n`-gon. -/
noncomputable def edgeUnit {n : ℕ} (hn : 0 < n) (v : Fin n → Plane) (i : Fin n) : Plane :=
  unitVec (v (nextIdx hn i) - v i)

/-- Exterior turning angle at vertex `i` of an `n`-gon. -/
noncomputable def exteriorTurnAngle {n : ℕ} (hn : 3 ≤ n) (v : Fin n → Plane) (i : Fin n) : ℝ :=
  unitTurnAngle (edgeUnit (by omega) v (prevIdx (by omega) i)) (edgeUnit (by omega) v i)

theorem edge_ne_zero {n : ℕ} (hn : 3 ≤ n) {v : Fin n → Plane} (hv : IsCCWConvexPolygon v)
    (i : Fin n) : v (nextIdx (by omega) i) - v i ≠ 0 := by
  intro h
  have hinj := hv.injective hn
  have hidx : nextIdx (by omega) i ≠ i := by
    intro heq
    have hv_eq : (i.1 + 1) % n = i.1 := congrArg Fin.val heq
    by_cases hlast : i.1 + 1 < n
    · rw [Nat.mod_eq_of_lt hlast] at hv_eq; omega
    · have : i.1 + 1 = n := by omega
      rw [this, Nat.mod_self] at hv_eq; omega
  exact hidx (hinj (sub_eq_zero.mp h))

theorem edgeUnit_norm {n : ℕ} (hn : 3 ≤ n) {v : Fin n → Plane} (hv : IsCCWConvexPolygon v)
    (i : Fin n) : ‖edgeUnit (by omega) v i‖ = 1 :=
  unitVec_norm (edge_ne_zero hn hv i)

theorem two_mul_earArea_eq_cross2_edges {n : ℕ} (hn : 3 ≤ n) (v : Fin n → Plane) (i : Fin n) :
    2 * earArea hn v i =
      ‖v i - v (prevIdx (by omega) i)‖ * ‖v (nextIdx (by omega) i) - v i‖ *
        cross2 (edgeUnit (by omega) v (prevIdx (by omega) i)) (edgeUnit (by omega) v i) := by
  have hnp : nextIdx (by omega) (prevIdx (by omega) i) = i := nextIdx_prevIdx (by omega) i
  have harea : 2 * earArea hn v i =
      cross2 (v i - v (prevIdx (by omega) i)) (v (nextIdx (by omega) i) - v i) := by
    unfold earArea
    rw [signedArea_eq_cross2]
    have hsplit : v (nextIdx (by omega) i) - v (prevIdx (by omega) i) =
        (v i - v (prevIdx (by omega) i)) + (v (nextIdx (by omega) i) - v i) := by abel
    rw [hsplit, cross2_add_right, cross2_self, zero_add]
    ring
  rw [harea]
  let e_prev := v (nextIdx (by omega) (prevIdx (by omega) i)) - v (prevIdx (by omega) i)
  let e_curr := v (nextIdx (by omega) i) - v i
  have he_prev : v i - v (prevIdx (by omega) i) = e_prev := by simp [e_prev, hnp]
  have he_curr : v (nextIdx (by omega) i) - v i = e_curr := rfl
  rw [he_prev, he_curr]
  conv_lhs => rw [← norm_smul_unitVec e_prev, ← norm_smul_unitVec e_curr]
  rw [cross2_smul_left, cross2_smul_right]
  dsimp only [e_prev, e_curr, edgeUnit]
  rw [hnp]
  ring

theorem edgeUnit_cross2_pos {n : ℕ} (hn : 3 ≤ n) {v : Fin n → Plane} (hv : IsCCWConvexPolygon v)
    (i : Fin n) :
    0 < cross2 (edgeUnit (by omega) v (prevIdx (by omega) i)) (edgeUnit (by omega) v i) := by
  have hear : 0 < 2 * earArea hn v i := by linarith [earArea_pos hn hv i]
  rw [two_mul_earArea_eq_cross2_edges hn v i] at hear
  have hnp : nextIdx (by omega) (prevIdx (by omega) i) = i := nextIdx_prevIdx (by omega) i
  have h1 : 0 < ‖v i - v (prevIdx (by omega) i)‖ := by
    have hne := edge_ne_zero hn hv (prevIdx (by omega) i)
    rw [hnp] at hne
    exact norm_pos_iff.mpr hne
  have h2 : 0 < ‖v (nextIdx (by omega) i) - v i‖ :=
    norm_pos_iff.mpr (edge_ne_zero hn hv i)
  exact pos_of_mul_pos_right hear (mul_nonneg h1.le h2.le)

/-- The exterior turning angles of any counterclockwise convex `n`-gon (`n ≥ 3`) sum to `2π`. -/
theorem sum_exteriorTurnAngle_eq_two_pi {n : ℕ} (hn : 3 ≤ n) {v : Fin n → Plane}
    (hv : IsCCWConvexPolygon v) :
    ∑ i : Fin n, exteriorTurnAngle hn v i = 2 * Real.pi := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [Fin.sum_univ_three]
    have h0 : prevIdx (by omega) (0 : Fin 3) = 2 := by decide
    have h1 : prevIdx (by omega) (1 : Fin 3) = 0 := by decide
    have h2 : prevIdx (by omega) (2 : Fin 3) = 1 := by decide
    simp only [exteriorTurnAngle, h0, h1, h2]
    have := triangle_unitTurnAngle_sum
      (edgeUnit_norm (by omega) hv (0 : Fin 3))
      (edgeUnit_norm (by omega) hv (1 : Fin 3))
      (edgeUnit_norm (by omega) hv (2 : Fin 3))
      (by simpa [h1] using edgeUnit_cross2_pos (by omega) hv (1 : Fin 3))
      (by simpa [h2] using edgeUnit_cross2_pos (by omega) hv (2 : Fin 3))
      (by simpa [h0] using edgeUnit_cross2_pos (by omega) hv (0 : Fin 3))
    linarith
  | succ m hm ih =>
    let v' : Fin m → Plane := fun i => v i.castSucc
    have hv' : IsCCWConvexPolygon v' := by
      intro i j k hij hjk
      exact hv i.castSucc j.castSucc k.castSucc hij hjk
    have hih := ih hv'
    -- Compare edgeUnit of v' (m edges) and v (m + 1 edges)
    have hedge_eq (j : Fin m) (hj : j.1 < m - 1) :
        edgeUnit (by omega) v' j = edgeUnit (by omega) v j.castSucc := by
      unfold edgeUnit
      have hn1 : nextIdx (by omega) j = ⟨j.1 + 1, by omega⟩ := by
        ext; simp only [nextIdx]; exact Nat.mod_eq_of_lt (by omega)
      have hn2 : nextIdx (by omega) (j.castSucc : Fin (m + 1)) = ⟨j.1 + 1, by omega⟩ := by
        ext; change (j.1 + 1) % (m + 1) = j.1 + 1; exact Nat.mod_eq_of_lt (by omega)
      rw [hn1, hn2]; rfl
    -- Turning angles at interior vertices 1 ≤ j.1 ≤ m - 2 agree
    have hturn_eq (j : Fin m) (hj1 : 1 ≤ j.1) (hj2 : j.1 < m - 1) :
        exteriorTurnAngle hm v' j = exteriorTurnAngle (by omega) v j.castSucc := by
      unfold exteriorTurnAngle
      have hp1 : prevIdx (by omega) j = ⟨j.1 - 1, by omega⟩ := by
        ext; simp only [prevIdx]
        have : (j.1 + m - 1) % m = ((j.1 - 1) + m) % m := by congr 1; omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hp2 : prevIdx (by omega) (j.castSucc : Fin (m + 1)) =
          (⟨j.1 - 1, by omega⟩ : Fin m).castSucc := by
        ext; change (j.1 + (m + 1) - 1) % (m + 1) = j.1 - 1
        have : (j.1 + (m + 1) - 1) % (m + 1) = ((j.1 - 1) + (m + 1)) % (m + 1) := by congr 1; omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hp1, hp2]
      have hprev_eq := hedge_eq ⟨j.1 - 1, by omega⟩ (by dsimp; omega)
      have hcurr_eq := hedge_eq j hj2
      simpa using congrArg₂ unitTurnAngle hprev_eq hcurr_eq
    -- At the clipped ear (vertices m - 1, m, 0 of v vs m - 1, 0 of v')
    let idx_m2 : Fin (m + 1) := ⟨m - 2, by omega⟩
    let idx_m1 : Fin (m + 1) := ⟨m - 1, by omega⟩
    let idx_m : Fin (m + 1) := ⟨m, by omega⟩
    let idx_0 : Fin (m + 1) := ⟨0, by omega⟩
    let idx'_m2 : Fin m := ⟨m - 2, by omega⟩
    let idx'_m1 : Fin m := ⟨m - 1, by omega⟩
    let idx'_0 : Fin m := ⟨0, by omega⟩
    let a := edgeUnit (by omega) v idx_m2
    let p := edgeUnit (by omega) v idx_m1
    let q := edgeUnit (by omega) v idx_m
    let b := edgeUnit (by omega) v idx_0
    let c := edgeUnit (by omega) v' idx'_m1
    have ha_norm : ‖a‖ = 1 := edgeUnit_norm (by omega) hv idx_m2
    have hp_norm : ‖p‖ = 1 := edgeUnit_norm (by omega) hv idx_m1
    have hq_norm : ‖q‖ = 1 := edgeUnit_norm (by omega) hv idx_m
    have hb_norm : ‖b‖ = 1 := edgeUnit_norm (by omega) hv idx_0
    have hc_norm : ‖c‖ = 1 := edgeUnit_norm hm hv' idx'_m1
    have ha_eq : edgeUnit (by omega) v' idx'_m2 = a := hedge_eq idx'_m2 (by dsimp [idx'_m2]; omega)
    have hb_eq : edgeUnit (by omega) v' idx'_0 = b := hedge_eq idx'_0 (by dsimp [idx'_0]; omega)
    -- Index predecessors
    have hprev_m1 : prevIdx (by omega) idx_m1 = idx_m2 := by
      ext; simp only [prevIdx, idx_m1, idx_m2]
      have : (m - 1 + (m + 1) - 1) % (m + 1) = ((m - 2) + (m + 1)) % (m + 1) := by congr 1; omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hprev_m : prevIdx (by omega) idx_m = idx_m1 := by
      ext; simp only [prevIdx, idx_m, idx_m1]
      have : (m + (m + 1) - 1) % (m + 1) = ((m - 1) + (m + 1)) % (m + 1) := by congr 1; omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hprev_0 : prevIdx (by omega) idx_0 = idx_m := by
      ext; simp only [prevIdx, idx_0, idx_m]
      have : (0 + (m + 1) - 1) % (m + 1) = m % (m + 1) := by congr 1; omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    have hprev'_m1 : prevIdx (by omega) idx'_m1 = idx'_m2 := by
      ext; simp only [prevIdx, idx'_m1, idx'_m2]
      have : (m - 1 + m - 1) % m = ((m - 2) + m) % m := by congr 1; omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hprev'_0 : prevIdx (by omega) idx'_0 = idx'_m1 := by
      ext; simp only [prevIdx, idx'_0, idx'_m1]
      have : (0 + m - 1) % m = (m - 1) % m := by congr 1; omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    -- Cross-product positivity at the ear
    have hap : 0 < cross2 a p := by
      simpa [a, p, hprev_m1] using edgeUnit_cross2_pos (by omega) hv idx_m1
    have hpq : 0 < cross2 p q := by
      simpa [p, q, hprev_m] using edgeUnit_cross2_pos (by omega) hv idx_m
    have hqb : 0 < cross2 q b := by
      simpa [q, b, hprev_0] using edgeUnit_cross2_pos (by omega) hv idx_0
    have hac : 0 < cross2 a c := by
      simpa [c, ← ha_eq, hprev'_m1] using edgeUnit_cross2_pos hm hv' idx'_m1
    have hcb : 0 < cross2 c b := by
      simpa [c, ← hb_eq, hprev'_0] using edgeUnit_cross2_pos hm hv' idx'_0
    -- Chord decomposition: ‖c_vec‖ • c = ‖e_{m-1}‖ • p + ‖e_m‖ • q
    have hchord : ‖v idx_0 - v idx_m1‖ • c =
        ‖v idx_m - v idx_m1‖ • p + ‖v idx_0 - v idx_m‖ • q := by
      have hnext_m1 : nextIdx (by omega) idx_m1 = idx_m := by
        ext; simp only [nextIdx, idx_m1, idx_m]
        have : m - 1 + 1 = m := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      have hnext_m : nextIdx (by omega) idx_m = idx_0 := by
        ext; simp only [nextIdx, idx_m, idx_0]; exact Nat.mod_self (m + 1)
      have hnext'_m1 : nextIdx (by omega) idx'_m1 = idx'_0 := by
        ext; simp only [nextIdx, idx'_m1, idx'_0]
        have : m - 1 + 1 = m := by omega
        rw [this, Nat.mod_self m]
      have hc_smul : ‖v idx_0 - v idx_m1‖ • c = v idx_0 - v idx_m1 := by
        dsimp only [c, edgeUnit]
        rw [hnext'_m1]
        exact norm_smul_unitVec (v idx_0 - v idx_m1)
      have hp_smul : ‖v idx_m - v idx_m1‖ • p = v idx_m - v idx_m1 := by
        dsimp only [p, edgeUnit]
        rw [hnext_m1]
        exact norm_smul_unitVec (v idx_m - v idx_m1)
      have hq_smul : ‖v idx_0 - v idx_m‖ • q = v idx_0 - v idx_m := by
        dsimp only [q, edgeUnit]
        rw [hnext_m]
        exact norm_smul_unitVec (v idx_0 - v idx_m)
      rw [hc_smul, hp_smul, hq_smul]
      abel
    have hlen_c : 0 < ‖v idx_0 - v idx_m1‖ := by
      have hnext'_m1 : nextIdx (by omega) idx'_m1 = idx'_0 := by
        ext; simp only [nextIdx, idx'_m1, idx'_0]
        have : m - 1 + 1 = m := by omega
        rw [this, Nat.mod_self m]
      have := edge_ne_zero hm hv' idx'_m1
      rw [hnext'_m1] at this
      exact norm_pos_iff.mpr this
    have hlen_p : 0 < ‖v idx_m - v idx_m1‖ := by
      have hnext_m1 : nextIdx (by omega) idx_m1 = idx_m := by
        ext; simp only [nextIdx, idx_m1, idx_m]
        have : m - 1 + 1 = m := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      have := edge_ne_zero (by omega) hv idx_m1
      rw [hnext_m1] at this
      exact norm_pos_iff.mpr this
    have hlen_q : 0 < ‖v idx_0 - v idx_m‖ := by
      have hnext_m : nextIdx (by omega) idx_m = idx_0 := by
        ext; simp only [nextIdx, idx_m, idx_0]; exact Nat.mod_self (m + 1)
      have := edge_ne_zero (by omega) hv idx_m
      rw [hnext_m] at this
      exact norm_pos_iff.mpr this
    have hpc : 0 < cross2 p c := by
      have h1 : ‖v idx_0 - v idx_m1‖ * cross2 p c = ‖v idx_0 - v idx_m‖ * cross2 p q := by
        rw [← cross2_smul_right, hchord, cross2_add_right, cross2_smul_right, cross2_smul_right,
          cross2_self, mul_zero, zero_add]
      exact pos_of_mul_pos_right (by rw [h1]; exact mul_pos hlen_q hpq) hlen_c.le
    have hcq : 0 < cross2 c q := by
      have h1 : ‖v idx_0 - v idx_m1‖ * cross2 c q = ‖v idx_m - v idx_m1‖ * cross2 p q := by
        rw [← cross2_smul_left, hchord, cross2_add_left, cross2_smul_left, cross2_smul_left,
          cross2_self, mul_zero, add_zero]
      exact pos_of_mul_pos_right (by rw [h1]; exact mul_pos hlen_p hpq) hlen_c.le
    have eq_pcq := unitTurnAngle_add hp_norm hc_norm hq_norm hpc hcq hpq
    have eq_apc := unitTurnAngle_add ha_norm hp_norm hc_norm hap hpc hac
    have eq_cqb := unitTurnAngle_add hc_norm hq_norm hb_norm hcq hqb hcb
    -- Relate sums over Fin (m + 1) and Fin m
    rw [Fin.sum_univ_castSucc]
    have hlast_eq : (Fin.last m : Fin (m + 1)) = idx_m := rfl
    rw [hlast_eq]
    have hdiff :
        (∑ i : Fin m, exteriorTurnAngle (by omega) v i.castSucc) -
          (∑ i : Fin m, exteriorTurnAngle hm v' i) =
          (exteriorTurnAngle (by omega) v idx_0 + exteriorTurnAngle (by omega) v idx_m1) -
            (exteriorTurnAngle hm v' idx'_0 + exteriorTurnAngle hm v' idx'_m1) := by
      rw [← Finset.sum_sub_distrib]
      have hpair : ({idx'_0, idx'_m1} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hpair]
      · have hne01 : idx'_0 ≠ idx'_m1 := by
          intro h; have := congrArg Fin.val h; dsimp [idx'_0, idx'_m1] at this; omega
        rw [Finset.sum_pair hne01]
        have hc0 : idx'_0.castSucc = idx_0 := rfl
        have hcm1 : idx'_m1.castSucc = idx_m1 := rfl
        rw [hc0, hcm1]; ring
      · intro j _ hjnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hjnot
        have hj1 : 1 ≤ j.1 := by
          by_contra h0; apply hjnot.1; ext; dsimp [idx'_0]; omega
        have hj2 : j.1 < m - 1 := by
          by_contra h1; apply hjnot.2; ext; dsimp [idx'_m1]; omega
        rw [hturn_eq j hj1 hj2, sub_self]
    have ht_0 : exteriorTurnAngle (by omega) v idx_0 = unitTurnAngle q b := by
      unfold exteriorTurnAngle; rw [hprev_0]
    have ht_m1 : exteriorTurnAngle (by omega) v idx_m1 = unitTurnAngle a p := by
      unfold exteriorTurnAngle; rw [hprev_m1]
    have ht_m : exteriorTurnAngle (by omega) v idx_m = unitTurnAngle p q := by
      unfold exteriorTurnAngle; rw [hprev_m]
    have ht'_0 : exteriorTurnAngle hm v' idx'_0 = unitTurnAngle c b := by
      unfold exteriorTurnAngle; rw [hprev'_0, hb_eq]
    have ht'_m1 : exteriorTurnAngle hm v' idx'_m1 = unitTurnAngle a c := by
      unfold exteriorTurnAngle; rw [hprev'_m1, ha_eq]
    linarith

/-! ## All-`n` perimeter bound, geometric-mean ear inequality, and regular `n`-gon attainment -/

theorem sum_sin_le_mul_sin_mean {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ)
    (hmem : ∀ i : Fin n, θ i ∈ Set.Icc 0 Real.pi) :
    ∑ i : Fin n, Real.sin (θ i) ≤ (n : ℝ) * Real.sin ((∑ i : Fin n, θ i) / n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let w : Fin n → ℝ := fun _ => (n : ℝ)⁻¹
  have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ w i := fun _ _ => inv_nonneg.mpr hn_pos.le
  have hw1 : ∑ i ∈ (Finset.univ : Finset (Fin n)), w i = 1 := by
    simp [w, mul_inv_cancel₀ hn_pos.ne']
  have hjensen := strictConcaveOn_sin_Icc.concaveOn.le_map_sum hw0 hw1 (fun i _ => hmem i)
  simp only [w, smul_eq_mul, ← Finset.mul_sum] at hjensen
  have harg : (n : ℝ)⁻¹ * ∑ i : Fin n, θ i = (∑ i : Fin n, θ i) / n := by ring
  rw [harg] at hjensen
  have hmul := mul_le_mul_of_nonneg_left hjensen hn_pos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at hmul

theorem prod_le_mean_pow {n : ℕ} (hn : 0 < n) (z : Fin n → ℝ) (hz : ∀ i, 0 ≤ z i) :
    ∏ i : Fin n, z i ≤ ((∑ i : Fin n, z i) / n) ^ n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  by_cases hzero : ∃ i : Fin n, z i = 0
  · obtain ⟨i, hi⟩ := hzero
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi]
    exact pow_nonneg (div_nonneg (Finset.sum_nonneg fun j _ => hz j) hn_pos.le) n
  · push Not at hzero
    let w : Fin n → ℝ := fun _ => (n : ℝ)⁻¹
    have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ w i := fun _ _ => inv_nonneg.mpr hn_pos.le
    have hw1 : ∑ i ∈ (Finset.univ : Finset (Fin n)), w i = 1 := by
      simp [w, mul_inv_cancel₀ hn_pos.ne']
    have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ w z hw0 hw1 (fun i _ => hz i)
    have hrhs : ∑ i : Fin n, w i * z i = (∑ i : Fin n, z i) / n := by
      simp only [w, ← Finset.mul_sum]; ring
    rw [hrhs] at hamgm
    have hprod_nn : 0 ≤ ∏ i : Fin n, z i ^ w i :=
      Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hz i) _
    have hpow := pow_le_pow_left₀ hprod_nn hamgm n
    rw [← Finset.prod_pow] at hpow
    have hterm (i : Fin n) : (z i ^ w i) ^ n = z i := by
      rw [← Real.rpow_natCast (z i ^ w i) n, ← Real.rpow_mul (hz i)]
      simp [w, inv_mul_cancel₀ hn_pos.ne']
    simpa [hterm] using hpow

/-- Sharp perimeter upper bound for a counterclockwise convex `n`-gon inscribed in `unitDisk`:
`∑ i, ‖v_{i+1} - v_i‖ ≤ 2 n sin(π / n)`. -/
theorem unitDisk_convex_perimeter_le {n : ℕ} (hn : 3 ≤ n) {v : Fin n → Plane}
    (hv : IsCCWConvexPolygon v) (hdisk : ∀ i, v i ∈ unitDisk) :
    ∑ i : Fin n, ‖v (nextIdx (by omega) i) - v i‖ ≤
      2 * (n : ℝ) * Real.sin (Real.pi / n) := by
  let u : Fin n → Plane := edgeUnit (by omega) v
  have hu_norm : ∀ i, ‖u i‖ = 1 := edgeUnit_norm hn hv
  have hnorm_eq (i : Fin n) :
      ‖v (nextIdx (by omega) i) - v i‖ = dot2 (v (nextIdx (by omega) i) - v i) (u i) := by
    have h1 : v (nextIdx (by omega) i) - v i = ‖v (nextIdx (by omega) i) - v i‖ • u i :=
      (norm_smul_unitVec _).symm
    conv_rhs => rw [h1, dot2_comm, dot2_smul_right]
    have hu_sq : dot2 (u i) (u i) = 1 := by
      unfold dot2; simp only [← sq]; rw [← plane_norm_sq, hu_norm i]; norm_num
    rw [hu_sq, mul_one]
  have hsum_parts :
      ∑ i : Fin n, dot2 (v (nextIdx (by omega) i) - v i) (u i) =
        ∑ i : Fin n, dot2 (v i) (u (prevIdx (by omega) i) - u i) := by
    simp only [dot2_sub_left, dot2_sub_right, Finset.sum_sub_distrib]
    have hshift : ∑ i : Fin n, dot2 (v (nextIdx (by omega) i)) (u i) =
        ∑ i : Fin n, dot2 (v i) (u (prevIdx (by omega) i)) := by
      refine Fintype.sum_equiv (Equiv.ofBijective (nextIdx (by omega)) (nextIdx_bijective (by omega))) _ _ fun i => ?_
      change dot2 (v (nextIdx (by omega) i)) (u i) =
        dot2 (v (nextIdx (by omega) i)) (u (prevIdx (by omega) (nextIdx (by omega) i)))
      rw [prevIdx_nextIdx (by omega) i]
    linarith
  have hterm_le (i : Fin n) :
      dot2 (v i) (u (prevIdx (by omega) i) - u i) ≤
        2 * Real.sin (exteriorTurnAngle hn v i / 2) := by
    have hcs := le_trans (le_abs_self _) (abs_dot2_le (v i) (u (prevIdx (by omega) i) - u i))
    have hv1 : ‖v i‖ ≤ 1 := hdisk i
    have hmul : ‖v i‖ * ‖u (prevIdx (by omega) i) - u i‖ ≤
        1 * ‖u (prevIdx (by omega) i) - u i‖ :=
      mul_le_mul_of_nonneg_right hv1 (norm_nonneg _)
    have hchord := norm_sub_eq_two_sin_half_unitTurnAngle (hu_norm (prevIdx (by omega) i)) (hu_norm i)
    unfold exteriorTurnAngle
    linarith
  calc ∑ i : Fin n, ‖v (nextIdx (by omega) i) - v i‖
      = ∑ i : Fin n, dot2 (v (nextIdx (by omega) i) - v i) (u i) :=
        Finset.sum_congr rfl fun i _ => hnorm_eq i
    _ = ∑ i : Fin n, dot2 (v i) (u (prevIdx (by omega) i) - u i) := hsum_parts
    _ ≤ ∑ i : Fin n, 2 * Real.sin (exteriorTurnAngle hn v i / 2) :=
        Finset.sum_le_sum fun i _ => hterm_le i
    _ = 2 * ∑ i : Fin n, Real.sin (exteriorTurnAngle hn v i / 2) := by
        rw [← Finset.mul_sum]
    _ ≤ 2 * ((n : ℝ) * Real.sin ((∑ i : Fin n, exteriorTurnAngle hn v i / 2) / n)) := by
        refine mul_le_mul_of_nonneg_left (sum_sin_le_mul_sin_mean (by omega) _ fun i => ?_)
          (by norm_num)
        have h := unitTurnAngle_mem_Icc (u (prevIdx (by omega) i)) (u i)
        exact ⟨by unfold exteriorTurnAngle; linarith [h.1],
          by unfold exteriorTurnAngle; linarith [h.1, h.2]⟩
    _ = 2 * (n : ℝ) * Real.sin (Real.pi / n) := by
        have hhalf : (∑ i : Fin n, exteriorTurnAngle hn v i / 2) / n = Real.pi / n := by
          rw [← Finset.sum_div, sum_exteriorTurnAngle_eq_two_pi hn hv]
          ring
        rw [hhalf]; ring

/-- Geometric-mean ear inequality for a counterclockwise convex `n`-gon in `unitDisk`:
`∏ i, earArea v i ≤ (diskConvexPositionValue n)^n`. -/
theorem unitDisk_convex_prod_earArea_le {n : ℕ} (hn : 3 ≤ n) {v : Fin n → Plane}
    (hv : IsCCWConvexPolygon v) (hdisk : ∀ i, v i ∈ unitDisk) :
    ∏ i : Fin n, earArea hn v i ≤ diskConvexPositionValue n ^ n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let ℓ : Fin n → ℝ := fun i => ‖v (nextIdx (by omega) i) - v i‖
  let α : Fin n → ℝ := exteriorTurnAngle hn v
  have hℓ_nn : ∀ i, 0 ≤ ℓ i := fun i => norm_nonneg _
  have hsin_eq (i : Fin n) :
      Real.sin (α i) =
        cross2 (edgeUnit (by omega) v (prevIdx (by omega) i)) (edgeUnit (by omega) v i) :=
    sin_unitTurnAngle (edgeUnit_norm hn hv _) (edgeUnit_norm hn hv _)
      (edgeUnit_cross2_pos hn hv i).le
  have hsin_nn : ∀ i, 0 ≤ Real.sin (α i) := fun i => by
    rw [hsin_eq i]; exact (edgeUnit_cross2_pos hn hv i).le
  have hear_eq (i : Fin n) :
      2 * earArea hn v i = ℓ (prevIdx (by omega) i) * ℓ i * Real.sin (α i) := by
    rw [hsin_eq i]
    have h := two_mul_earArea_eq_cross2_edges hn v i
    have hnp : nextIdx (by omega) (prevIdx (by omega) i) = i := nextIdx_prevIdx (by omega) i
    have hprev_len : ‖v i - v (prevIdx (by omega) i)‖ = ℓ (prevIdx (by omega) i) := by
      dsimp only [ℓ]; rw [hnp]
    rwa [hprev_len] at h
  have hprod_prev : ∏ i : Fin n, ℓ (prevIdx (by omega) i) = ∏ i : Fin n, ℓ i := by
    symm
    refine Fintype.prod_equiv (Equiv.ofBijective (nextIdx (by omega)) (nextIdx_bijective (by omega))) _ _ fun i => ?_
    change ℓ i = ℓ (prevIdx (by omega) (nextIdx (by omega) i))
    rw [prevIdx_nextIdx (by omega) i]
  have hprod_2ear :
      (2 : ℝ) ^ n * ∏ i : Fin n, earArea hn v i =
        (∏ i : Fin n, ℓ i) ^ 2 * ∏ i : Fin n, Real.sin (α i) := by
    have h1 : (2 : ℝ) ^ n * ∏ i : Fin n, earArea hn v i =
        ∏ i : Fin n, (2 * earArea hn v i) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [h1]
    simp only [hear_eq, Finset.prod_mul_distrib, hprod_prev, sq]
  have hprod_ℓ : ∏ i : Fin n, ℓ i ≤ (2 * Real.sin (Real.pi / n)) ^ n := by
    have h1 := prod_le_mean_pow (by omega) ℓ hℓ_nn
    have h2 : (∑ i : Fin n, ℓ i) / n ≤ 2 * Real.sin (Real.pi / n) := by
      rw [div_le_iff₀ hn_pos]
      have hperim := unitDisk_convex_perimeter_le hn hv hdisk
      linarith
    exact h1.trans (pow_le_pow_left₀
      (div_nonneg (Finset.sum_nonneg fun i _ => hℓ_nn i) hn_pos.le) h2 n)
  have hprod_sin : ∏ i : Fin n, Real.sin (α i) ≤ Real.sin (2 * Real.pi / n) ^ n := by
    have h1 := prod_le_mean_pow (by omega) (fun i => Real.sin (α i)) hsin_nn
    have h2 : (∑ i : Fin n, Real.sin (α i)) / n ≤ Real.sin (2 * Real.pi / n) := by
      rw [div_le_iff₀ hn_pos]
      have hj := sum_sin_le_mul_sin_mean (by omega) α fun i =>
        unitTurnAngle_mem_Icc _ _
      rw [sum_exteriorTurnAngle_eq_two_pi hn hv] at hj
      linarith
    exact h1.trans (pow_le_pow_left₀
      (div_nonneg (Finset.sum_nonneg fun i _ => hsin_nn i) hn_pos.le) h2 n)
  have hℓ_prod_nn : 0 ≤ ∏ i : Fin n, ℓ i := Finset.prod_nonneg fun i _ => hℓ_nn i
  have hsin_prod_nn : 0 ≤ ∏ i : Fin n, Real.sin (α i) := Finset.prod_nonneg fun i _ => hsin_nn i
  have hℓ_sq : (∏ i : Fin n, ℓ i) ^ 2 ≤ ((2 * Real.sin (Real.pi / n)) ^ n) ^ 2 :=
    pow_le_pow_left₀ hℓ_prod_nn hprod_ℓ 2
  have hsin_pi_nn : 0 ≤ 2 * Real.sin (Real.pi / n) := by
    have hpos := Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hn_pos)
      (div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < n)))
    linarith
  have hmul_all :
      (∏ i : Fin n, ℓ i) ^ 2 * ∏ i : Fin n, Real.sin (α i) ≤
        ((2 * Real.sin (Real.pi / n)) ^ n) ^ 2 * Real.sin (2 * Real.pi / n) ^ n :=
    mul_le_mul hℓ_sq hprod_sin hsin_prod_nn (pow_nonneg (pow_nonneg hsin_pi_nn n) 2)
  rw [← hprod_2ear] at hmul_all
  have hrhs_eq :
      ((2 * Real.sin (Real.pi / n)) ^ n) ^ 2 * Real.sin (2 * Real.pi / n) ^ n =
        (2 : ℝ) ^ n * diskConvexPositionValue n ^ n := by
    unfold diskConvexPositionValue
    rw [← pow_mul, mul_comm n 2, pow_mul, ← mul_pow, ← mul_pow]
    ring
  rw [hrhs_eq] at hmul_all
  exact le_of_mul_le_mul_left hmul_all (pow_pos (by norm_num : (0 : ℝ) < 2) n)

/-- Every counterclockwise convex `n`-gon (`n ≥ 3`) in `unitDisk` has an ear of area at most
`diskConvexPositionValue n = 2 * sin(2π / n) * sin(π / n)^2`. -/
theorem unitDisk_convex_exists_earArea_le {n : ℕ} (hn : 3 ≤ n) {v : Fin n → Plane}
    (hv : IsCCWConvexPolygon v) (hdisk : ∀ i, v i ∈ unitDisk) :
    ∃ i : Fin n, earArea hn v i ≤ diskConvexPositionValue n := by
  by_contra hnone
  push Not at hnone
  have hc_nn : 0 ≤ diskConvexPositionValue n := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    unfold diskConvexPositionValue
    have h1 : 0 < Real.sin (Real.pi / n) := Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hn_pos)
      (div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < n)))
    have h2 : 0 < Real.sin (2 * Real.pi / n) := Real.sin_pos_of_pos_of_lt_pi (div_pos (by positivity) hn_pos)
      (by rw [div_lt_iff₀ hn_pos]
          have : (2 : ℝ) < n := by exact_mod_cast (by omega : 2 < n)
          nlinarith [Real.pi_pos])
    positivity
  have hpow_lt : ∀ {k : ℕ} (hk : 0 < k) (g : Fin k → ℝ), (∀ j, diskConvexPositionValue n < g j) →
      diskConvexPositionValue n ^ k < ∏ j : Fin k, g j := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      intro g hg
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · rw [Fin.prod_univ_one]; simpa using hg 0
      · rw [Fin.prod_univ_castSucc, pow_succ]
        exact mul_lt_mul'' (ih hk_pos _ fun j => hg j.castSucc) (hg (Fin.last k))
          (pow_nonneg hc_nn k) hc_nn
  have hstrict : diskConvexPositionValue n ^ n < ∏ i : Fin n, earArea hn v i :=
    hpow_lt (by omega) _ hnone
  exact not_le_of_gt hstrict (unitDisk_convex_prod_earArea_le hn hv hdisk)

/-- Vertices of the inscribed regular `n`-gon on the unit circle. -/
noncomputable def regularNGon (n : ℕ) (i : Fin n) : Plane :=
  mkPlane (Real.cos (2 * Real.pi * (i.1 : ℝ) / n)) (Real.sin (2 * Real.pi * (i.1 : ℝ) / n))

theorem regularNGon_mem_unitDisk (n : ℕ) (i : Fin n) : regularNGon n i ∈ unitDisk :=
  circlePoint_mem_unitDisk _

theorem regularNGon_signedArea_eq {n : ℕ} (i j k : Fin n) :
    signedArea (regularNGon n i) (regularNGon n j) (regularNGon n k) =
      2 * Real.sin (Real.pi * ((j.1 : ℝ) - i.1) / n) *
        Real.sin (Real.pi * ((k.1 : ℝ) - j.1) / n) *
        Real.sin (Real.pi * ((k.1 : ℝ) - i.1) / n) := by
  let θi := 2 * Real.pi * (i.1 : ℝ) / n
  let θj := 2 * Real.pi * (j.1 : ℝ) / n
  let θk := 2 * Real.pi * (k.1 : ℝ) / n
  let a := Real.pi * ((j.1 : ℝ) - i.1) / n
  let b := Real.pi * ((k.1 : ℝ) - j.1) / n
  have hja : θj = θi + 2 * a := by dsimp [θi, θj, a]; ring
  have hkb : θk = θi + 2 * (a + b) := by dsimp [θi, θk, a, b]; ring
  have hab : a + b = Real.pi * ((k.1 : ℝ) - i.1) / n := by dsimp [a, b]; ring
  change ((Real.cos θj - Real.cos θi) * (Real.sin θk - Real.sin θi) -
      (Real.cos θk - Real.cos θi) * (Real.sin θj - Real.sin θi)) / 2 =
    2 * Real.sin a * Real.sin b * Real.sin (Real.pi * ((k.1 : ℝ) - i.1) / n)
  rw [← hab]
  have hdet :
      (Real.cos θj - Real.cos θi) * (Real.sin θk - Real.sin θi) -
        (Real.cos θk - Real.cos θi) * (Real.sin θj - Real.sin θi) =
        Real.sin (θk - θj) - Real.sin (θk - θi) + Real.sin (θj - θi) := by
    rw [Real.sin_sub θk θj, Real.sin_sub θk θi, Real.sin_sub θj θi]
    ring
  rw [hdet]
  have h1 : θk - θj = 2 * b := by rw [hja, hkb]; ring
  have h2 : θk - θi = 2 * a + 2 * b := by rw [hkb]; ring
  have h3 : θj - θi = 2 * a := by rw [hja]; ring
  rw [h1, h2, h3, Real.sin_add (2 * a) (2 * b), Real.sin_add a b,
    Real.sin_two_mul a, Real.sin_two_mul b, Real.cos_two_mul' a, Real.cos_two_mul' b]
  have hca : Real.cos a ^ 2 = 1 - Real.sin a ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq a]
  have hcb : Real.cos b ^ 2 = 1 - Real.sin b ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq b]
  rw [hca, hcb]
  ring

theorem regularNGon_isCCWConvexPolygon {n : ℕ} (hn : 3 ≤ n) :
    IsCCWConvexPolygon (regularNGon n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  intro i j k hij hjk
  rw [regularNGon_signedArea_eq]
  have h1 : 0 < Real.sin (Real.pi * ((j.1 : ℝ) - i.1) / n) := by
    refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_
    · have : (0 : ℝ) < (j.1 : ℝ) - i.1 := sub_pos.mpr (Nat.cast_lt.mpr hij)
      positivity
    · rw [div_lt_iff₀ hn_pos]
      have : (j.1 : ℝ) - i.1 < n := by
        have hjlt : (j.1 : ℝ) < n := Nat.cast_lt.mpr j.2
        have hinn : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg _
        linarith
      nlinarith [Real.pi_pos]
  have h2 : 0 < Real.sin (Real.pi * ((k.1 : ℝ) - j.1) / n) := by
    refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_
    · have : (0 : ℝ) < (k.1 : ℝ) - j.1 := sub_pos.mpr (Nat.cast_lt.mpr hjk)
      positivity
    · rw [div_lt_iff₀ hn_pos]
      have : (k.1 : ℝ) - j.1 < n := by
        have hklt : (k.1 : ℝ) < n := Nat.cast_lt.mpr k.2
        have hjnn : (0 : ℝ) ≤ j.1 := Nat.cast_nonneg _
        linarith
      nlinarith [Real.pi_pos]
  have h3 : 0 < Real.sin (Real.pi * ((k.1 : ℝ) - i.1) / n) := by
    refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_
    · have : (0 : ℝ) < (k.1 : ℝ) - i.1 := sub_pos.mpr (Nat.cast_lt.mpr (hij.trans hjk))
      positivity
    · rw [div_lt_iff₀ hn_pos]
      have : (k.1 : ℝ) - i.1 < n := by
        have hklt : (k.1 : ℝ) < n := Nat.cast_lt.mpr k.2
        have hinn : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg _
        linarith
      nlinarith [Real.pi_pos]
  positivity

/-- Fixed-sum sine product inequality: for integers `1 ≤ a ≤ b` with `a + b < n`,
`sin(π / n) * sin(π (a + b - 1) / n) ≤ sin(π a / n) * sin(π b / n)`. -/
private theorem sin_mul_sin_ge_of_add_lt {n a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hsum : a + b < n) :
    Real.sin (Real.pi / n) * Real.sin (Real.pi * ((a + b - 1 : ℕ) : ℝ) / n) ≤
      Real.sin (Real.pi * (a : ℝ) / n) * Real.sin (Real.pi * (b : ℝ) / n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hprod_to_sum (x y : ℝ) :
      2 * (Real.sin x * Real.sin y) = Real.cos (y - x) - Real.cos (x + y) := by
    rw [Real.cos_sub, Real.cos_add]; ring
  have hsum_eq :
      Real.pi / n + Real.pi * ((a + b - 1 : ℕ) : ℝ) / n =
        Real.pi * (a : ℝ) / n + Real.pi * (b : ℝ) / n := by
    have hcast : ((a + b - 1 : ℕ) : ℝ) = (a : ℝ) + b - 1 := by
      have : 1 ≤ a + b := by omega
      rw [Nat.cast_sub this, Nat.cast_add, Nat.cast_one]
    rw [hcast]; ring
  have hdiff_le :
      Real.pi * (b : ℝ) / n - Real.pi * (a : ℝ) / n ≤
        Real.pi * ((a + b - 1 : ℕ) : ℝ) / n - Real.pi / n := by
    have hcast : ((a + b - 1 : ℕ) : ℝ) = (a : ℝ) + b - 1 := by
      have : 1 ≤ a + b := by omega
      rw [Nat.cast_sub this, Nat.cast_add, Nat.cast_one]
    rw [hcast]
    have : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have h1 : (Real.pi * ((a : ℝ) + b - 1) / n - Real.pi / n) -
        (Real.pi * (b : ℝ) / n - Real.pi * (a : ℝ) / n) =
        2 * Real.pi * ((a : ℝ) - 1) / n := by ring
    have hnn : 0 ≤ 2 * Real.pi * ((a : ℝ) - 1) / n :=
      div_nonneg (mul_nonneg (by positivity) (by linarith)) hn_pos.le
    linarith
  have hmem1 : Real.pi * (b : ℝ) / n - Real.pi * (a : ℝ) / n ∈ Set.Icc 0 Real.pi := by
    refine ⟨?_, ?_⟩
    · have : (a : ℝ) ≤ b := by exact_mod_cast hab
      have hsub : Real.pi * (b : ℝ) / n - Real.pi * (a : ℝ) / n =
          Real.pi * ((b : ℝ) - a) / n := by ring
      rw [hsub]
      exact div_nonneg (mul_nonneg Real.pi_pos.le (by linarith)) hn_pos.le
    · have : (b : ℝ) - a ≤ n := by
        have hbn : (b : ℝ) < n := by exact_mod_cast (by omega : b < n)
        have hann : (0 : ℝ) ≤ a := Nat.cast_nonneg _
        linarith
      have hsub : Real.pi * (b : ℝ) / n - Real.pi * (a : ℝ) / n =
          Real.pi * ((b : ℝ) - a) / n := by ring
      rw [hsub, div_le_iff₀ hn_pos]
      nlinarith [Real.pi_pos]
  have hmem2 : Real.pi * ((a + b - 1 : ℕ) : ℝ) / n - Real.pi / n ∈ Set.Icc 0 Real.pi := by
    refine ⟨by linarith [hmem1.1, hdiff_le], ?_⟩
    have hlt : ((a + b - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : a + b - 1 ≤ n)
    have hsub : Real.pi * ((a + b - 1 : ℕ) : ℝ) / n - Real.pi / n ≤
        Real.pi * ((a + b - 1 : ℕ) : ℝ) / n := by
      have : 0 ≤ Real.pi / n := div_nonneg Real.pi_pos.le hn_pos.le
      linarith
    refine hsub.trans ?_
    rw [div_le_iff₀ hn_pos]
    nlinarith [Real.pi_pos]
  have hcos := Real.antitoneOn_cos hmem1 hmem2 hdiff_le
  have hlhs := hprod_to_sum (Real.pi / n) (Real.pi * ((a + b - 1 : ℕ) : ℝ) / n)
  have hrhs := hprod_to_sum (Real.pi * (a : ℝ) / n) (Real.pi * (b : ℝ) / n)
  rw [hsum_eq] at hlhs
  linarith

private theorem three_chord_sin_prod_ge {n d₁ d₂ d₃ : ℕ} (hn : 3 ≤ n)
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hd₃ : 1 ≤ d₃) (hsum : d₁ + d₂ + d₃ = n) :
    diskConvexPositionValue n ≤
      2 * Real.sin (Real.pi * (d₁ : ℝ) / n) * Real.sin (Real.pi * (d₂ : ℝ) / n) *
        Real.sin (Real.pi * (d₃ : ℝ) / n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have ordered {u v w : ℕ} (hu : 1 ≤ u) (huv : u ≤ v) (hvw : v ≤ w) (huvw : u + v + w = n) :
      diskConvexPositionValue n ≤
        2 * Real.sin (Real.pi * (u : ℝ) / n) * Real.sin (Real.pi * (v : ℝ) / n) *
          Real.sin (Real.pi * (w : ℝ) / n) := by
    have hsu_pos : 0 < Real.sin (Real.pi * (u : ℝ) / n) :=
      Real.sin_pos_of_pos_of_lt_pi
        (div_pos (mul_pos Real.pi_pos (by exact_mod_cast (by omega : 0 < u))) hn_pos)
        (by rw [div_lt_iff₀ hn_pos]; have : (u : ℝ) < n := by exact_mod_cast (by omega : u < n)
            nlinarith [Real.pi_pos])
    have hs1_pos : 0 < Real.sin (Real.pi / n) :=
      Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hn_pos)
        (div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < n)))
    have step1 := sin_mul_sin_ge_of_add_lt (n := n) (a := v) (b := w) (by omega) hvw (by omega)
    have hule : u ≤ v + w - 1 := by omega
    have step2 := sin_mul_sin_ge_of_add_lt (n := n) (a := u) (b := v + w - 1) hu hule (by omega)
    have hsub_n2 : u + (v + w - 1) - 1 = n - 2 := by omega
    rw [hsub_n2] at step2
    have hsin_n2 : Real.sin (Real.pi * ((n - 2 : ℕ) : ℝ) / n) = Real.sin (2 * Real.pi / n) := by
      have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
      have harg : Real.pi * ((n - 2 : ℕ) : ℝ) / n = Real.pi - 2 * Real.pi / n := by
        rw [hcast]
        field_simp [hn_pos.ne']
      rw [harg, Real.sin_pi_sub]
    rw [hsin_n2] at step2
    unfold diskConvexPositionValue
    have hm1 := mul_le_mul_of_nonneg_left step1 (by positivity : 0 ≤ 2 * Real.sin (Real.pi * (u : ℝ) / n))
    have hm2 := mul_le_mul_of_nonneg_left step2 (by positivity : 0 ≤ 2 * Real.sin (Real.pi / n))
    nlinarith
  -- Sort (d₁, d₂, d₃) into u ≤ v ≤ w
  rcases le_total d₁ d₂ with h12 | h21
  · rcases le_total d₂ d₃ with h23 | h32
    · exact ordered hd₁ h12 h23 hsum
    · rcases le_total d₁ d₃ with h13 | h31
      · have h := ordered hd₁ h13 h32 (by omega : d₁ + d₃ + d₂ = n); linarith
      · have h := ordered hd₃ h31 h12 (by omega : d₃ + d₁ + d₂ = n); linarith
  · rcases le_total d₁ d₃ with h13 | h31
    · have h := ordered hd₂ h21 h13 (by omega : d₂ + d₁ + d₃ = n); linarith
    · rcases le_total d₂ d₃ with h23 | h32
      · have h := ordered hd₂ h23 h31 (by omega : d₂ + d₃ + d₁ = n); linarith
      · have h := ordered hd₃ h32 h21 (by omega : d₃ + d₂ + d₁ = n); linarith

theorem regularNGon_triangleArea_ge {n : ℕ} (hn : 3 ≤ n) {i j k : Fin n}
    (hij : i < j) (hjk : j < k) :
    diskConvexPositionValue n ≤
      triangleArea (regularNGon n i) (regularNGon n j) (regularNGon n k) := by
  have hpos := regularNGon_isCCWConvexPolygon hn i j k hij hjk
  rw [triangleArea_eq_abs_signedArea, abs_of_pos hpos, regularNGon_signedArea_eq]
  let d₁ : ℕ := j.1 - i.1
  let d₂ : ℕ := k.1 - j.1
  let d₃ : ℕ := n - (k.1 - i.1)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hc1 : (d₁ : ℝ) = (j.1 : ℝ) - i.1 := by
    dsimp [d₁]; rw [Nat.cast_sub (le_of_lt hij)]
  have hc2 : (d₂ : ℝ) = (k.1 : ℝ) - j.1 := by
    dsimp [d₂]; rw [Nat.cast_sub (le_of_lt hjk)]
  have hc3 : Real.sin (Real.pi * ((k.1 : ℝ) - i.1) / n) = Real.sin (Real.pi * (d₃ : ℝ) / n) := by
    have hcast : (d₃ : ℝ) = (n : ℝ) - ((k.1 : ℝ) - i.1) := by
      dsimp [d₃]
      rw [Nat.cast_sub (by omega : k.1 - i.1 ≤ n), Nat.cast_sub (le_of_lt (hij.trans hjk))]
    have harg : Real.pi * (d₃ : ℝ) / n = Real.pi - Real.pi * ((k.1 : ℝ) - i.1) / n := by
      rw [hcast]; field_simp [hn_pos.ne']
    rw [harg, Real.sin_pi_sub]
  rw [← hc1, ← hc2, hc3]
  exact three_chord_sin_prod_ge hn (by dsimp [d₁]; omega) (by dsimp [d₂]; omega)
    (by dsimp [d₃]; omega) (by dsimp [d₁, d₂, d₃]; omega)

theorem regularNGon_first_ear_eq {n : ℕ} (hn : 3 ≤ n) :
    triangleArea (regularNGon n ⟨0, by omega⟩) (regularNGon n ⟨1, by omega⟩)
      (regularNGon n ⟨2, by omega⟩) = diskConvexPositionValue n := by
  have hij : (⟨0, by omega⟩ : Fin n) < ⟨1, by omega⟩ := by simp [Fin.lt_def]
  have hjk : (⟨1, by omega⟩ : Fin n) < ⟨2, by omega⟩ := by simp [Fin.lt_def]
  have hpos := regularNGon_isCCWConvexPolygon hn _ _ _ hij hjk
  rw [triangleArea_eq_abs_signedArea, abs_of_pos hpos, regularNGon_signedArea_eq]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero]
  unfold diskConvexPositionValue
  have h12 : ((2 : ℝ) - 1) = 1 := by norm_num
  have harg1 : Real.pi * 1 / (n : ℝ) = Real.pi / n := by ring
  have harg2 : Real.pi * 2 / (n : ℝ) = 2 * Real.pi / n := by ring
  rw [h12, harg1, harg2]
  ring

theorem diskConvexPositionValue_pos {n : ℕ} (hn : 3 ≤ n) : 0 < diskConvexPositionValue n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  unfold diskConvexPositionValue
  have h1 : 0 < Real.sin (Real.pi / n) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hn_pos)
      (div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < n)))
  have h2 : 0 < Real.sin (2 * Real.pi / n) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos (by positivity) hn_pos)
      (by rw [div_lt_iff₀ hn_pos]
          have : (2 : ℝ) < n := by exact_mod_cast (by omega : 2 < n)
          nlinarith [Real.pi_pos])
  positivity

theorem regularNGon_realizes_minimum {n : ℕ} (hn : 3 ≤ n) :
    IsLeast (triangleAreas (Finset.univ.image (regularNGon n))) (diskConvexPositionValue n) ∧
      ∃ S : Finset Plane, S.card = n ∧ ↑S ⊆ unitDisk ∧
        IsLeast (triangleAreas S) (diskConvexPositionValue n) := by
  have h := realizes_disk_minimum_of_ordered_triples (by omega : 2 < n) (regularNGon n)
    (regularNGon_mem_unitDisk n) (diskConvexPositionValue_pos hn)
    (fun i j k hij hjk => regularNGon_triangleArea_ge hn hij hjk)
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩,
      by simp [Fin.lt_def], by simp [Fin.lt_def], regularNGon_first_ear_eq hn⟩
  exact ⟨h.2.1, h.2.2⟩

/-- Exact convex-position Heilbronn value on the unit disk for every `n ≥ 3`:
`diskConvexHeilbronnNumber n = 2 * sin(2π / n) * sin(π / n)^2`. -/
theorem diskConvexHeilbronnNumber_eq {n : ℕ} (hn : 3 ≤ n) :
    diskConvexHeilbronnNumber n = diskConvexPositionValue n := by
  apply le_antisymm
  · unfold diskConvexHeilbronnNumber
    apply csSup_le
    · exact ⟨diskConvexPositionValue n, regularNGon n, regularNGon_isCCWConvexPolygon hn,
        regularNGon_mem_unitDisk n, (regularNGon_realizes_minimum hn).1⟩
    · rintro m ⟨f, hf_conv, hf_disk, hleast⟩
      obtain ⟨i, hi_le⟩ := unitDisk_convex_exists_earArea_le hn hf_conv hf_disk
      rw [earArea_eq_triangleArea hn hf_conv i] at hi_le
      have hinj := hf_conv.injective hn
      have hp_ne_i : prevIdx (by omega) i ≠ i := by
        intro heq
        have hv_eq : (i.1 + n - 1) % n = i.1 := congrArg Fin.val heq
        by_cases h0 : i.1 = 0
        · simp [h0, Nat.mod_eq_of_lt (by omega : n - 1 < n)] at hv_eq; omega
        · have : (i.1 + n - 1) % n = ((i.1 - 1) + n) % n := by congr 1; omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv_eq; omega
      have hi_ne_n : i ≠ nextIdx (by omega) i := by
        intro heq
        have hv_eq : (i.1 + 1) % n = i.1 := congrArg Fin.val heq.symm
        by_cases hlast : i.1 + 1 < n
        · rw [Nat.mod_eq_of_lt hlast] at hv_eq; omega
        · have : i.1 + 1 = n := by omega
          rw [this, Nat.mod_self] at hv_eq; omega
      have hp_ne_n : prevIdx (by omega) i ≠ nextIdx (by omega) i := by
        intro heq
        have h1 : nextIdx (by omega) (prevIdx (by omega) i) =
            nextIdx (by omega) (nextIdx (by omega) i) := congrArg (nextIdx (by omega)) heq
        rw [nextIdx_prevIdx (by omega) i] at h1
        have hv_eq : ((i.1 + 1) % n + 1) % n = i.1 := congrArg Fin.val h1.symm
        rw [Nat.mod_add_mod] at hv_eq
        by_cases hlt : i.1 + 2 < n
        · rw [Nat.mod_eq_of_lt hlt] at hv_eq; omega
        · have : (i.1 + 2) % n = ((i.1 + 2 - n) + n) % n := by congr 1; omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv_eq; omega
      have hmem (j : Fin n) : f j ∈ Finset.univ.image f :=
        Finset.mem_image_of_mem f (Finset.mem_univ j)
      have hmem_area : triangleArea (f (prevIdx (by omega) i)) (f i) (f (nextIdx (by omega) i)) ∈
          triangleAreas (Finset.univ.image f) :=
        ⟨_, hmem _, _, hmem _, _, hmem _, hinj.ne hp_ne_i, hinj.ne hi_ne_n, hinj.ne hp_ne_n, rfl⟩
      exact (hleast.2 hmem_area).trans hi_le
  · exact minimum_le_diskConvexHeilbronnNumber (regularNGon_isCCWConvexPolygon hn)
      (regularNGon_mem_unitDisk n) (regularNGon_realizes_minimum hn).1

theorem diskConvexPositionValue_le_diskHeilbronnNumber {n : ℕ} (hn : 3 ≤ n) :
    diskConvexPositionValue n ≤ diskHeilbronnNumber n := by
  obtain ⟨S, hcard, hs, hleast⟩ := (regularNGon_realizes_minimum hn).2
  simpa only [hcard] using minimum_le_diskHeilbronnNumber hs hleast

theorem diskConvexHeilbronnNumber_le_diskHeilbronnNumber {n : ℕ} (hn : 3 ≤ n) :
    diskConvexHeilbronnNumber n ≤ diskHeilbronnNumber n := by
  rw [diskConvexHeilbronnNumber_eq hn]
  exact diskConvexPositionValue_le_diskHeilbronnNumber hn

/-! ## Sharp unit-disk convex polygon area bound (`h ≥ 3`) -/

private theorem plane_ext {x y : Plane} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private theorem plane_sum_apply {ι : Type*} (s : Finset ι) (g : ι → Plane) (c : Fin 2) :
    (∑ i ∈ s, g i) c = ∑ i ∈ s, g i c := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (g a) c + (∑ i ∈ s, g i) c = (g a) c + ∑ i ∈ s, (g i) c
    rw [ih]

private theorem signedArea_edge_nonneg {h : ℕ} (hh : 3 ≤ h) {u : Fin h → Plane}
    (hu : IsCCWConvexPolygon u) (i m : Fin h) :
    0 ≤ signedArea (u i) (u (nextIdx (by omega) i)) (u m) := by
  let w : Fin h → Plane := fun t => u ⟨(t.1 + i.1) % h, Nat.mod_lt _ (by omega)⟩
  have hw : IsCCWConvexPolygon w := hu.shiftIter (by omega) i.1
  have hw0 : w ⟨0, by omega⟩ = u i := by
    dsimp [w]; congr 1; ext; simp [Nat.mod_eq_of_lt i.2]
  have hw1 : w ⟨1, by omega⟩ = u (nextIdx (by omega) i) := by
    dsimp [w]; congr 1; ext; simp only [nextIdx]; congr 1; omega
  let r : ℕ := (m.1 + h - i.1) % h
  have hr_lt : r < h := Nat.mod_lt _ (by omega)
  have hwr : w ⟨r, hr_lt⟩ = u m := by
    dsimp [w, r]; congr 1; ext; dsimp
    rw [Nat.mod_add_mod]
    have : m.1 + h - i.1 + i.1 = m.1 + h := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt m.2]
  rw [← hw0, ← hw1, ← hwr]
  by_cases hr0 : r = 0
  · have : (⟨r, hr_lt⟩ : Fin h) = ⟨0, by omega⟩ := by ext; exact hr0
    rw [this, signedArea_self_outer]
  · by_cases hr1 : r = 1
    · have : (⟨r, hr_lt⟩ : Fin h) = ⟨1, by omega⟩ := by ext; exact hr1
      rw [this, signedArea_self_mid]
    · exact (hw ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨r, hr_lt⟩
        (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega))).le

/-- Closest-point translation on the convex hull: every counterclockwise convex `h`-gon in
`unitDisk` admits a translate `v' i = v i - z` still inside `unitDisk`, with identical area, such
that the origin lies in the nonnegative side of every directed edge of `v'`. -/
private theorem exists_origin_in_hull_translate {h : ℕ} (hh : 3 ≤ h) {v : Fin h → Plane}
    (hv : IsCCWConvexPolygon v) (hdisk : ∀ i, v i ∈ unitDisk) :
    ∃ v' : Fin h → Plane,
      IsCCWConvexPolygon v' ∧
        polygonArea (by omega) v' = polygonArea (by omega) v ∧
        (∀ i, ‖v' i‖ ≤ 1) ∧
        (∀ i, 0 ≤ signedArea 0 (v' i) (v' (nextIdx (by omega) i))) := by
  let Φ : (Fin h → ℝ) → Plane := fun w => ∑ i : Fin h, w i • v i
  let f : (Fin h → ℝ) → ℝ := fun w => ‖Φ w‖ ^ 2
  have hf_eq (w : Fin h → ℝ) :
      f w = (∑ i : Fin h, w i * v i 0) ^ 2 + (∑ i : Fin h, w i * v i 1) ^ 2 := by
    dsimp [f, Φ]
    rw [plane_norm_sq, plane_sum_apply, plane_sum_apply]
    rfl
  have hf_cont : Continuous f := by
    have : f = fun w : Fin h → ℝ =>
        (∑ i : Fin h, w i * v i 0) ^ 2 + (∑ i : Fin h, w i * v i 1) ^ 2 :=
      funext hf_eq
    rw [this]
    fun_prop
  let S_simplex : Set (Fin h → ℝ) :=
    (Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1) ∩ {w | ∑ i : Fin h, w i = 1}
  have hS_compact : IsCompact S_simplex :=
    (isCompact_univ_pi fun _ => isCompact_Icc).inter_right
      (isClosed_eq (by fun_prop) continuous_const)
  let w₀ : Fin h → ℝ := fun i => if i = ⟨0, by omega⟩ then 1 else 0
  have hw₀ : w₀ ∈ S_simplex := by
    refine ⟨fun i _ => by dsimp [w₀]; split_ifs <;> norm_num, ?_⟩
    change ∑ i : Fin h, w₀ i = 1
    simp [w₀]
  obtain ⟨w, hw_mem, hw_min⟩ :=
    hS_compact.exists_isMinOn ⟨w₀, hw₀⟩ hf_cont.continuousOn
  have hw_nn : ∀ i : Fin h, 0 ≤ w i := fun i => (hw_mem.1 i trivial).1
  have hw_le1 : ∀ i : Fin h, w i ≤ 1 := fun i => (hw_mem.1 i trivial).2
  have hw_sum : ∑ i : Fin h, w i = 1 := hw_mem.2
  let z : Plane := Φ w
  have hdot_nn (i : Fin h) : 0 ≤ dot2 z (v i - z) := by
    by_contra hneg
    push Not at hneg
    have hnz : v i - z ≠ 0 := by
      intro heq
      rw [heq] at hneg
      have : dot2 z 0 = 0 := by unfold dot2; change z 0 * 0 + z 1 * 0 = 0; ring
      linarith
    have hsq_pos : 0 < ‖v i - z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hnz)
    let t : ℝ := min 1 (-dot2 z (v i - z) / ‖v i - z‖ ^ 2)
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (by linarith) hsq_pos)
    have ht_le1 : t ≤ 1 := min_le_left _ _
    have ht_mul : t * ‖v i - z‖ ^ 2 ≤ -dot2 z (v i - z) := by
      have hle : t ≤ -dot2 z (v i - z) / ‖v i - z‖ ^ 2 := min_le_right _ _
      exact (le_div_iff₀ hsq_pos).mp hle
    let w' : Fin h → ℝ := fun j => (1 - t) * w j + t * (if j = i then 1 else 0)
    have hw'_mem : w' ∈ S_simplex := by
      refine ⟨fun j _ => ⟨?_, ?_⟩, ?_⟩
      · dsimp [w']
        have h1 : 0 ≤ (1 - t) * w j := mul_nonneg (by linarith) (hw_nn j)
        have h2 : 0 ≤ t * (if j = i then (1 : ℝ) else 0) := by
          split_ifs <;> [linarith; simp]
        linarith
      · dsimp [w']
        have h1 : (1 - t) * w j ≤ (1 - t) * 1 :=
          mul_le_mul_of_nonneg_left (hw_le1 j) (by linarith)
        have h2 : t * (if j = i then (1 : ℝ) else 0) ≤ t * 1 := by
          split_ifs <;> [linarith; linarith]
        linarith
      · change ∑ j : Fin h, w' j = 1
        simp only [w', Finset.sum_add_distrib, ← Finset.mul_sum]
        simp [hw_sum]
    have hΦ_eq : Φ w' = z + t • (v i - z) := by
      apply plane_ext
      · dsimp [Φ, z, w']
        rw [plane_sum_apply]
        change ∑ j : Fin h, ((1 - t) * w j + t * if j = i then 1 else 0) * v j 0 =
          (∑ j : Fin h, w j • v j) 0 + t * (v i 0 - (∑ j : Fin h, w j • v j) 0)
        rw [plane_sum_apply]
        have hsum1 :
            ∑ j : Fin h, ((1 - t) * w j + t * if j = i then 1 else 0) * v j 0 =
              (1 - t) * (∑ j : Fin h, w j * v j 0) +
                t * ∑ j : Fin h, (if j = i then (1 : ℝ) else 0) * v j 0 := by
          simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        rw [hsum1]
        have hite : (∑ j : Fin h, (if j = i then (1 : ℝ) else 0) * v j 0) = v i 0 := by simp
        rw [hite]
        change (1 - t) * ∑ j : Fin h, w j * v j 0 + t * v i 0 =
          (∑ j : Fin h, w j * v j 0) + t * (v i 0 - ∑ j : Fin h, w j * v j 0)
        ring
      · dsimp [Φ, z, w']
        rw [plane_sum_apply]
        change ∑ j : Fin h, ((1 - t) * w j + t * if j = i then 1 else 0) * v j 1 =
          (∑ j : Fin h, w j • v j) 1 + t * (v i 1 - (∑ j : Fin h, w j • v j) 1)
        rw [plane_sum_apply]
        have hsum1 :
            ∑ j : Fin h, ((1 - t) * w j + t * if j = i then 1 else 0) * v j 1 =
              (1 - t) * (∑ j : Fin h, w j * v j 1) +
                t * ∑ j : Fin h, (if j = i then (1 : ℝ) else 0) * v j 1 := by
          simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        rw [hsum1]
        have hite : (∑ j : Fin h, (if j = i then (1 : ℝ) else 0) * v j 1) = v i 1 := by simp
        rw [hite]
        change (1 - t) * ∑ j : Fin h, w j * v j 1 + t * v i 1 =
          (∑ j : Fin h, w j * v j 1) + t * (v i 1 - ∑ j : Fin h, w j * v j 1)
        ring
    have hfw'_lt : f w' < f w := by
      dsimp [f]
      change ‖Φ w'‖ ^ 2 < ‖z‖ ^ 2
      rw [hΦ_eq, plane_norm_sq, plane_norm_sq]
      have hexp :
          (z + t • (v i - z)) 0 ^ 2 + (z + t • (v i - z)) 1 ^ 2 =
            (z 0 ^ 2 + z 1 ^ 2) + 2 * t * dot2 z (v i - z) + t ^ 2 * ‖v i - z‖ ^ 2 := by
        rw [plane_norm_sq]
        unfold dot2
        change (z 0 + t * (v i 0 - z 0)) ^ 2 + (z 1 + t * (v i 1 - z 1)) ^ 2 =
          z 0 ^ 2 + z 1 ^ 2 + 2 * t * (z 0 * (v i 0 - z 0) + z 1 * (v i 1 - z 1)) +
            t ^ 2 * ((v i 0 - z 0) ^ 2 + (v i 1 - z 1) ^ 2)
        ring
      rw [hexp]
      have hmul_t := mul_le_mul_of_nonneg_left ht_mul ht_pos.le
      nlinarith
    exact not_le_of_gt hfw'_lt (hw_min hw'_mem)
  let v' : Fin h → Plane := fun i => v i - z
  refine ⟨v', ?_, ?_, ?_, ?_⟩
  · intro i j k hij hjk
    dsimp [v']
    rw [signedArea_sub]
    exact hv i j k hij hjk
  · rw [← sum_signedArea_eq_polygonArea (by omega) v' 0,
      ← sum_signedArea_eq_polygonArea (by omega) v z]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [v']
    have h0z : (0 : Plane) = z - z := (sub_self z).symm
    conv_lhs => rw [h0z]
    exact signedArea_sub z z (v i) (v (nextIdx (by omega) i))
  · intro i
    have hvi_sq : ‖v i‖ ^ 2 ≤ 1 := by
      rw [plane_norm_sq]; exact (mem_unitDisk_iff (v i)).mp (hdisk i)
    have hdecomp : ‖v i‖ ^ 2 = ‖z‖ ^ 2 + ‖v' i‖ ^ 2 + 2 * dot2 z (v' i) := by
      rw [plane_norm_sq, plane_norm_sq, plane_norm_sq]
      dsimp [v']
      unfold dot2
      change v i 0 ^ 2 + v i 1 ^ 2 =
        z 0 ^ 2 + z 1 ^ 2 + ((v i 0 - z 0) ^ 2 + (v i 1 - z 1) ^ 2) +
          2 * (z 0 * (v i 0 - z 0) + z 1 * (v i 1 - z 1))
      ring
    have hv'_sq : ‖v' i‖ ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg ‖z‖, hdot_nn i]
    nlinarith [norm_nonneg (v' i)]
  · intro i
    have hlin :
        signedArea (v' i) (v' (nextIdx (by omega) i)) 0 =
          ∑ m : Fin h, w m * signedArea (v' i) (v' (nextIdx (by omega) i)) (v' m) := by
      have hz0 : z 0 = ∑ m : Fin h, w m * v m 0 := by
        dsimp [z, Φ]; rw [plane_sum_apply]; rfl
      have hz1 : z 1 = ∑ m : Fin h, w m * v m 1 := by
        dsimp [z, Φ]; rw [plane_sum_apply]; rfl
      have hsum0 : ∑ m : Fin h, w m * v' m 0 = 0 := by
        have : ∑ m : Fin h, w m * (v m 0 - z 0) =
            (∑ m : Fin h, w m * v m 0) - (∑ m : Fin h, w m) * z 0 := by
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        change ∑ m : Fin h, w m * (v m 0 - z 0) = 0
        rw [this, hw_sum, one_mul, hz0, sub_self]
      have hsum1 : ∑ m : Fin h, w m * v' m 1 = 0 := by
        have : ∑ m : Fin h, w m * (v m 1 - z 1) =
            (∑ m : Fin h, w m * v m 1) - (∑ m : Fin h, w m) * z 1 := by
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        change ∑ m : Fin h, w m * (v m 1 - z 1) = 0
        rw [this, hw_sum, one_mul, hz1, sub_self]
      let a := v' i
      let b := v' (nextIdx (by omega) i)
      change ((b 0 - a 0) * (0 - a 1) - (0 - a 0) * (b 1 - a 1)) / 2 =
        ∑ m : Fin h, w m * (((b 0 - a 0) * (v' m 1 - a 1) - (v' m 0 - a 0) * (b 1 - a 1)) / 2)
      have hrhs :
          (∑ m : Fin h, w m * (((b 0 - a 0) * (v' m 1 - a 1) - (v' m 0 - a 0) * (b 1 - a 1)) / 2)) =
            ((b 0 - a 0) * ((∑ m : Fin h, w m * v' m 1) - (∑ m : Fin h, w m) * a 1) -
              ((∑ m : Fin h, w m * v' m 0) - (∑ m : Fin h, w m) * a 0) * (b 1 - a 1)) / 2 := by
        have hterm (m : Fin h) :
            w m * (((b 0 - a 0) * (v' m 1 - a 1) - (v' m 0 - a 0) * (b 1 - a 1)) / 2) =
              ((b 0 - a 0) * (w m * v' m 1) - (b 0 - a 0) * (w m * a 1) -
                (w m * v' m 0) * (b 1 - a 1) + (w m * a 0) * (b 1 - a 1)) / 2 := by ring
        simp only [hterm, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.sum_mul]
        ring
      rw [hrhs, hsum0, hsum1, hw_sum]
      ring
    have hv'_conv : IsCCWConvexPolygon v' := fun a b c hab hbc => by
      dsimp [v']; rw [signedArea_sub]; exact hv a b c hab hbc
    rw [signedArea_cycle, hlin]
    exact Finset.sum_nonneg fun m _ =>
      mul_nonneg (hw_nn m) (signedArea_edge_nonneg hh hv'_conv i m)

private theorem unit_eq_or_neg_of_cross2_eq_zero {a b : Plane}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : cross2 a b = 0) :
    b = a ∨ b = -a := by
  have hsq : dot2 a b ^ 2 = 1 := by
    have h := dot2_sq_add_cross2_sq a b
    rw [ha, hb, hc] at h
    linarith
  rcases sq_eq_one_iff.mp hsq with hpos | hneg
  · left
    have hnorm : ‖b - a‖ ^ 2 = 0 := by
      rw [norm_sub_sq_eq, ha, hb, dot2_comm b a, hpos]; norm_num
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))
  · right
    have hnorm : ‖b - (-a)‖ ^ 2 = 0 := by
      rw [norm_sub_sq_eq, hb, norm_neg, ha]
      have hdot : dot2 b (-a) = -dot2 a b := by
        unfold dot2; change b 0 * (-a 0) + b 1 * (-a 1) = -(a 0 * b 0 + a 1 * b 1); ring
      rw [hdot, hneg]; norm_num
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))

private theorem unitTurnAngle_self_neg {a : Plane} (ha : ‖a‖ = 1) :
    unitTurnAngle a (-a) = Real.pi := by
  rw [unitTurnAngle_neg_right]
  unfold unitTurnAngle
  have hdot : dot2 a a = 1 := by
    unfold dot2; simp only [← sq]; rw [← plane_norm_sq, ha]; norm_num
  rw [hdot, Real.arccos_one, sub_zero]

private theorem unitTurnAngle_add_of_nonneg {a b c : Plane}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hab_ne : b ≠ a) (hbc_ne : c ≠ b) (hac_ne : c ≠ a)
    (hab : 0 ≤ cross2 a b) (hbc : 0 ≤ cross2 b c) (hac : 0 ≤ cross2 a c) :
    unitTurnAngle a b + unitTurnAngle b c = unitTurnAngle a c := by
  rcases lt_or_eq_of_le hac with hac_pos | hac_zero
  · have hab_pos : 0 < cross2 a b := by
      rcases lt_or_eq_of_le hab with h | h
      · exact h
      · rcases unit_eq_or_neg_of_cross2_eq_zero ha hb h.symm with rfl | rfl
        · exact (hab_ne rfl).elim
        · have : cross2 (-a) c = -cross2 a c := by
            unfold cross2; change (-a 0) * c 1 - (-a 1) * c 0 = -(a 0 * c 1 - a 1 * c 0); ring
          linarith
    have hbc_pos : 0 < cross2 b c := by
      rcases lt_or_eq_of_le hbc with h | h
      · exact h
      · rcases unit_eq_or_neg_of_cross2_eq_zero hb hc h.symm with rfl | rfl
        · exact (hbc_ne rfl).elim
        · have : cross2 a (-b) = -cross2 a b := by
            unfold cross2; change a 0 * (-b 1) - a 1 * (-b 0) = -(a 0 * b 1 - a 1 * b 0); ring
          linarith
    exact unitTurnAngle_add ha hb hc hab_pos hbc_pos hac_pos
  · rcases unit_eq_or_neg_of_cross2_eq_zero ha hc hac_zero.symm with rfl | rfl
    · exact (hac_ne rfl).elim
    · rw [unitTurnAngle_self_neg ha, unitTurnAngle_neg_right,
        show unitTurnAngle b a = unitTurnAngle a b by unfold unitTurnAngle; rw [dot2_comm]]
      ring

private theorem triangle_unitTurnAngle_sum_of_nonneg {a b c : Plane}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hab_ne : b ≠ a) (hbc_ne : c ≠ b) (hca_ne : a ≠ c)
    (hab : 0 ≤ cross2 a b) (hbc : 0 ≤ cross2 b c) (hca : 0 ≤ cross2 c a) :
    unitTurnAngle a b + unitTurnAngle b c + unitTurnAngle c a = 2 * Real.pi := by
  rcases lt_or_eq_of_le hab with hab_pos | hab_zero
  · rcases lt_or_eq_of_le hbc with hbc_pos | hbc_zero
    · rcases lt_or_eq_of_le hca with hca_pos | hca_zero
      · exact triangle_unitTurnAngle_sum ha hb hc hab_pos hbc_pos hca_pos
      · rcases unit_eq_or_neg_of_cross2_eq_zero hc ha hca_zero.symm with rfl | rfl
        · exact (hca_ne rfl).elim
        · rw [unitTurnAngle_self_neg hc, unitTurnAngle_neg_left,
            show unitTurnAngle c b = unitTurnAngle b c by unfold unitTurnAngle; rw [dot2_comm]]
          ring
    · rcases unit_eq_or_neg_of_cross2_eq_zero hb hc hbc_zero.symm with rfl | rfl
      · exact (hbc_ne rfl).elim
      · rw [unitTurnAngle_self_neg hb, unitTurnAngle_neg_left,
          show unitTurnAngle b a = unitTurnAngle a b by unfold unitTurnAngle; rw [dot2_comm]]
        ring
  · rcases unit_eq_or_neg_of_cross2_eq_zero ha hb hab_zero.symm with rfl | rfl
    · exact (hab_ne rfl).elim
    · rw [unitTurnAngle_self_neg ha, unitTurnAngle_neg_left,
        show unitTurnAngle a c = unitTurnAngle c a by unfold unitTurnAngle; rw [dot2_comm]]
      ring

private theorem star_unitVec_next_ne {h : ℕ} (hh : 3 ≤ h) {v' : Fin h → Plane}
    (hv' : IsCCWConvexPolygon v') (hnz : ∀ i, v' i ≠ 0)
    (hstar : ∀ i, 0 ≤ signedArea 0 (v' i) (v' (nextIdx (by omega) i))) (i : Fin h) :
    unitVec (v' (nextIdx (by omega) i)) ≠ unitVec (v' i) := by
  intro heq
  let a := v' i
  let b := v' (nextIdx (by omega) i)
  let p := v' (prevIdx (by omega) i)
  let q := v' (nextIdx (by omega) (nextIdx (by omega) i))
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr (hnz i)
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr (hnz (nextIdx (by omega) i))
  let lam : ℝ := ‖b‖ / ‖a‖
  have hlam_pos : 0 < lam := div_pos hb_pos ha_pos
  have hb_eq : b = lam • a := by
    calc b = ‖b‖ • unitVec b := (norm_smul_unitVec b).symm
      _ = ‖b‖ • unitVec a := by rw [heq]
      _ = (lam * ‖a‖) • unitVec a := by congr 1; dsimp [lam]; exact (div_mul_cancel₀ _ ha_pos.ne').symm
      _ = lam • a := by rw [mul_smul, norm_smul_unitVec]
  have hear1 : 0 < signedArea p a b := earArea_pos hh hv' i
  have hid1 : signedArea p a (lam • a) = (1 - lam) * signedArea 0 p a := by
    unfold signedArea
    change ((a 0 - p 0) * (lam * a 1 - p 1) - (lam * a 0 - p 0) * (a 1 - p 1)) / 2 =
      (1 - lam) * (((p 0 - 0) * (a 1 - 0) - (a 0 - 0) * (p 1 - 0)) / 2)
    ring
  rw [hb_eq, hid1] at hear1
  have hpa_nn : 0 ≤ signedArea 0 p a := by
    have hnp : nextIdx (by omega) (prevIdx (by omega) i) = i := nextIdx_prevIdx (by omega) i
    simpa [p, a, hnp] using hstar (prevIdx (by omega) i)
  have hlam_lt1 : lam < 1 := by nlinarith
  have hear2 : 0 < signedArea a b q := by
    have hp_next : prevIdx (by omega) (nextIdx (by omega) i) = i := prevIdx_nextIdx (by omega) i
    have := earArea_pos hh hv' (nextIdx (by omega) i)
    unfold earArea at this
    simpa [a, b, q, hp_next] using this
  have hid2 : lam * signedArea a (lam • a) q = (lam - 1) * signedArea 0 (lam • a) q := by
    unfold signedArea
    change lam * ((((lam * a 0) - a 0) * (q 1 - a 1) - (q 0 - a 0) * ((lam * a 1) - a 1)) / 2) =
      (lam - 1) * ((((lam * a 0) - 0) * (q 1 - 0) - (q 0 - 0) * ((lam * a 1) - 0)) / 2)
    ring
  have hmul2 : 0 < lam * signedArea a (lam • a) q := by
    rw [← hb_eq]; exact mul_pos hlam_pos hear2
  rw [hid2, ← hb_eq] at hmul2
  have hbq_nn : 0 ≤ signedArea 0 b q := hstar (nextIdx (by omega) i)
  have h1_lt_lam : 1 < lam := by nlinarith
  linarith

private theorem star_cross2_unitVec_nonneg {a b : Plane}
    (h : 0 ≤ signedArea 0 a b) :
    0 ≤ cross2 (unitVec a) (unitVec b) := by
  by_cases ha : a = 0
  · simp [ha, unitVec, cross2]
  · by_cases hb : b = 0
    · simp [hb, unitVec, cross2]
    · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
      have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
      rw [signedArea_zero_eq_cross2] at h
      have h1 : 0 ≤ cross2 a b := by linarith
      unfold unitVec
      rw [cross2_smul_left, cross2_smul_right]
      positivity

private theorem star_cross2_unitVec_pos {a b : Plane}
    (h : 0 < signedArea 0 a b) :
    0 < cross2 (unitVec a) (unitVec b) := by
  have ha : a ≠ 0 := by
    intro rfl; rw [signedArea_self_left] at h; linarith
  have hb : b ≠ 0 := by
    intro rfl; rw [signedArea_self_outer] at h; linarith
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  rw [signedArea_zero_eq_cross2] at h
  have h1 : 0 < cross2 a b := by linarith
  unfold unitVec
  rw [cross2_smul_left, cross2_smul_right]
  positivity

/-- Central angles around `0` of any counterclockwise convex `h`-gon `v'` (`h ≥ 3`) with
`∀ i, v' i ≠ 0` and `∀ i, 0 ≤ signedArea 0 (v' i) (v' (nextIdx i))` sum to `2π`. -/
private theorem star_centralAngle_sum_eq_two_pi {h : ℕ} (hh : 3 ≤ h) {v' : Fin h → Plane}
    (hv' : IsCCWConvexPolygon v') (hnz : ∀ i, v' i ≠ 0)
    (hstar : ∀ i, 0 ≤ signedArea 0 (v' i) (v' (nextIdx (by omega) i))) :
    ∑ i : Fin h,
      unitTurnAngle (unitVec (v' i)) (unitVec (v' (nextIdx (by omega) i))) = 2 * Real.pi := by
  induction h, hh using Nat.le_induction with
  | base =>
    rw [Fin.sum_univ_three]
    have hn0 : nextIdx (by omega) (0 : Fin 3) = 1 := by decide
    have hn1 : nextIdx (by omega) (1 : Fin 3) = 2 := by decide
    have hn2 : nextIdx (by omega) (2 : Fin 3) = 0 := by decide
    rw [hn0, hn1, hn2]
    exact triangle_unitTurnAngle_sum_of_nonneg
      (unitVec_norm (hnz 0)) (unitVec_norm (hnz 1)) (unitVec_norm (hnz 2))
      (by simpa [hn0] using star_unitVec_next_ne (by omega) hv' hnz hstar 0)
      (by simpa [hn1] using star_unitVec_next_ne (by omega) hv' hnz hstar 1)
      (by simpa [hn2] using star_unitVec_next_ne (by omega) hv' hnz hstar 2)
      (star_cross2_unitVec_nonneg (by simpa [hn0] using hstar 0))
      (star_cross2_unitVec_nonneg (by simpa [hn1] using hstar 1))
      (star_cross2_unitVec_nonneg (by simpa [hn2] using hstar 2))
  | succ m hm ih =>
    let w : Fin (m + 1) → Plane := fun i => unitVec (v' i)
    have hw_norm (i : Fin (m + 1)) : ‖w i‖ = 1 := unitVec_norm (hnz i)
    have hw_ne (i : Fin (m + 1)) : w (nextIdx (by omega) i) ≠ w i :=
      star_unitVec_next_ne (by omega) hv' hnz hstar i
    let idx0 : Fin (m + 1) := ⟨0, by omega⟩
    let idx1 : Fin (m + 1) := ⟨1, by omega⟩
    let idx2 : Fin (m + 1) := ⟨2, by omega⟩
    have hn_idx0 : nextIdx (by omega) idx0 = idx1 := by
      ext; simp [nextIdx, idx0, idx1, Nat.mod_eq_of_lt (by omega : 1 < m + 1)]
    have hn_idx1 : nextIdx (by omega) idx1 = idx2 := by
      ext; simp [nextIdx, idx1, idx2, Nat.mod_eq_of_lt (by omega : 2 < m + 1)]
    by_cases hD : 0 ≤ signedArea 0 (v' idx0) (v' idx2)
    · -- Drop vertex 1 via (1 : Fin (m + 1)).succAbove
      let v'' : Fin m → Plane := fun j => v' (idx1.succAbove j)
      have hv'' : IsCCWConvexPolygon v'' := fun a b c hab hjk =>
        hv' _ _ _ (Fin.strictMono_succAbove idx1 hab) (Fin.strictMono_succAbove idx1 hjk)
      have hnz'' : ∀ j, v'' j ≠ 0 := fun j => hnz _
      have hsucc0 : idx1.succAbove ⟨0, by omega⟩ = idx0 := by
        ext; simp [Fin.succAbove, idx1, idx0]
      have hsucc_ge1 (j : Fin m) (hj : 1 ≤ j.1) :
          idx1.succAbove j = ⟨j.1 + 1, by omega⟩ := by
        ext
        have hnot : ¬ j.castSucc < idx1 := by
          simp [Fin.lt_def, idx1]; omega
        simp [Fin.succAbove, hnot]
      have hsucc1 : idx1.succAbove ⟨1, by omega⟩ = idx2 := hsucc_ge1 ⟨1, by omega⟩ (by dsimp; omega)
      have hedge_succ (j : Fin m) (hj : 1 ≤ j.1) :
          idx1.succAbove (nextIdx (by omega) j) = nextIdx (by omega) (idx1.succAbove j) := by
        rw [hsucc_ge1 j hj]
        by_cases hlast : j.1 + 1 = m
        · have hnj : nextIdx (by omega) j = ⟨0, by omega⟩ := by
            ext; simp only [nextIdx]; rw [hlast, Nat.mod_self]
          have hnj' : nextIdx (by omega) (⟨j.1 + 1, by omega⟩ : Fin (m + 1)) = idx0 := by
            ext; simp only [nextIdx, idx0]
            have : j.1 + 1 + 1 = m + 1 := by omega
            rw [this, Nat.mod_self]
          rw [hnj, hsucc0, hnj']
        · have hlt : j.1 + 1 < m := by omega
          have hnj : nextIdx (by omega) j = ⟨j.1 + 1, hlt⟩ := by
            ext; simp only [nextIdx]; exact Nat.mod_eq_of_lt hlt
          have hnj' : nextIdx (by omega) (⟨j.1 + 1, by omega⟩ : Fin (m + 1)) =
              ⟨j.1 + 2, by omega⟩ := by
            ext; simp only [nextIdx]; exact Nat.mod_eq_of_lt (by omega)
          rw [hnj, hsucc_ge1 ⟨j.1 + 1, hlt⟩ (by dsimp; omega), hnj']
      have hstar'' (j : Fin m) : 0 ≤ signedArea 0 (v'' j) (v'' (nextIdx (by omega) j)) := by
        by_cases hj0 : j.1 = 0
        · have hj_eq : j = ⟨0, by omega⟩ := by ext; exact hj0
          have hnj : nextIdx (by omega) (⟨0, by omega⟩ : Fin m) = ⟨1, by omega⟩ := by
            ext; simp [nextIdx, Nat.mod_eq_of_lt (by omega : 1 < m)]
          dsimp [v'']
          rw [hj_eq, hnj, hsucc0, hsucc1]
          exact hD
        · dsimp [v'']
          rw [hedge_succ j (by omega)]
          exact hstar _
      have hih := ih hv'' hnz'' hstar''
      have hw02_ne : w idx2 ≠ w idx0 := by
        have hne0 := star_unitVec_next_ne hm hv'' hnz'' hstar'' ⟨0, by omega⟩
        have hnj : nextIdx (by omega) (⟨0, by omega⟩ : Fin m) = ⟨1, by omega⟩ := by
          ext; simp [nextIdx, Nat.mod_eq_of_lt (by omega : 1 < m)]
        dsimp [v''] at hne0
        rw [hnj, hsucc0, hsucc1] at hne0
        exact hne0
      have hadd012 :
          unitTurnAngle (w idx0) (w idx1) + unitTurnAngle (w idx1) (w idx2) =
            unitTurnAngle (w idx0) (w idx2) :=
        unitTurnAngle_add_of_nonneg (hw_norm idx0) (hw_norm idx1) (hw_norm idx2)
          (by simpa [hn_idx0] using hw_ne idx0)
          (by simpa [hn_idx1] using hw_ne idx1)
          hw02_ne
          (star_cross2_unitVec_nonneg (by simpa [hn_idx0] using hstar idx0))
          (star_cross2_unitVec_nonneg (by simpa [hn_idx1] using hstar idx1))
          (star_cross2_unitVec_nonneg hD)
      -- Split both sums at j = 0 and i ∈ {0, 1}
      have hsum_m :
          (∑ j : Fin m, unitTurnAngle (unitVec (v'' j)) (unitVec (v'' (nextIdx (by omega) j)))) =
            unitTurnAngle (w idx0) (w idx2) +
              ∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m),
                unitTurnAngle (unitVec (v'' j)) (unitVec (v'' (nextIdx (by omega) j))) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin m))]
        have hnj : nextIdx (by omega) (⟨0, by omega⟩ : Fin m) = ⟨1, by omega⟩ := by
          ext; simp [nextIdx, Nat.mod_eq_of_lt (by omega : 1 < m)]
        dsimp [v'', w]
        rw [hnj, hsucc0, hsucc1]
      have hsum_m1 :
          (∑ i : Fin (m + 1), unitTurnAngle (w i) (w (nextIdx (by omega) i))) =
            unitTurnAngle (w idx0) (w idx1) + unitTurnAngle (w idx1) (w idx2) +
              ∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m),
                unitTurnAngle (unitVec (v'' j)) (unitVec (v'' (nextIdx (by omega) j))) := by
        rw [Fin.sum_univ_succ]
        have h0_eq : (0 : Fin (m + 1)) = idx0 := rfl
        rw [h0_eq, hn_idx0]
        have htail :
            (∑ j : Fin m, unitTurnAngle (w j.succ) (w (nextIdx (by omega) j.succ))) =
              unitTurnAngle (w idx1) (w idx2) +
                ∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m),
                  unitTurnAngle (unitVec (v'' j)) (unitVec (v'' (nextIdx (by omega) j))) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin m))]
          have hs0 : (⟨0, by omega⟩ : Fin m).succ = idx1 := rfl
          rw [hs0, hn_idx1]
          congr 1
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj_ne : j ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hj).1
          have hj1 : 1 ≤ j.1 := by
            by_contra h0; apply hj_ne; ext; dsimp; omega
          have hsucc_eq : idx1.succAbove j = j.succ := by
            rw [hsucc_ge1 j hj1]; rfl
          dsimp [v'', w]
          rw [hedge_succ j hj1, hsucc_eq]
        rw [htail]; ring
      change ∑ i : Fin (m + 1), unitTurnAngle (w i) (w (nextIdx (by omega) i)) = 2 * Real.pi
      rw [hsum_m1, hadd012, ← hsum_m, hih]
    · -- D < 0: origin lies in triangle (v' 0, v' 1, v' 2)
      push Not at hD
      have hD_pos : 0 < signedArea 0 (v' idx2) (v' idx0) := by
        have := signedArea_swap_right 0 (v' idx0) (v' idx2)
        linarith
      have hcross20 : 0 < cross2 (w idx2) (w idx0) := star_cross2_unitVec_pos hD_pos
      have hw02_ne : w idx0 ≠ w idx2 := by
        intro heq; rw [heq, cross2_self] at hcross20; linarith
      have htri :
          unitTurnAngle (w idx0) (w idx1) + unitTurnAngle (w idx1) (w idx2) +
            unitTurnAngle (w idx2) (w idx0) = 2 * Real.pi :=
        triangle_unitTurnAngle_sum_of_nonneg (hw_norm idx0) (hw_norm idx1) (hw_norm idx2)
          (by simpa [hn_idx0] using hw_ne idx0)
          (by simpa [hn_idx1] using hw_ne idx1)
          hw02_ne
          (star_cross2_unitVec_nonneg (by simpa [hn_idx0] using hstar idx0))
          (star_cross2_unitVec_nonneg (by simpa [hn_idx1] using hstar idx1))
          hcross20.le
      -- Every ray w k (2 ≤ k ≤ m) satisfies cross2 (w k) (w 0) > 0
      have hray_pos (k : ℕ) (hk2 : 2 ≤ k) (hkm : k ≤ m) :
          0 < cross2 (w ⟨k, by omega⟩) (w idx0) := by
        let ik : Fin (m + 1) := ⟨k, by omega⟩
        have hbary := signedArea_barycentric_eval (v' ik) (v' idx0) (v' idx0) (v' idx1) (v' idx2) 0
        have hS012 : 0 < signedArea (v' idx0) (v' idx1) (v' idx2) :=
          hv' idx0 idx1 idx2 (by simp [Fin.lt_def, idx0, idx1]) (by simp [Fin.lt_def, idx1, idx2])
        have ha0 : 0 ≤ signedArea 0 (v' idx1) (v' idx2) := by simpa [hn_idx1] using hstar idx1
        have ha2 : 0 ≤ signedArea 0 (v' idx0) (v' idx1) := by simpa [hn_idx0] using hstar idx0
        have ht0 : signedArea (v' ik) (v' idx0) (v' idx0) = 0 := signedArea_self_mid _ _
        have ht1 : 0 < signedArea (v' ik) (v' idx0) (v' idx1) := by
          rw [signedArea_cycle]
          exact hv' idx0 idx1 ik (by simp [Fin.lt_def, idx0, idx1])
            (by simp [Fin.lt_def, idx1, ik]; omega)
        have ht2 : 0 ≤ signedArea (v' ik) (v' idx0) (v' idx2) := by
          rw [signedArea_cycle]
          by_cases hk_eq2 : k = 2
          · have : ik = idx2 := by ext; exact hk_eq2
            rw [this, signedArea_self_mid]
          · exact (hv' idx0 idx2 ik (by simp [Fin.lt_def, idx0, idx2])
              (by simp [Fin.lt_def, idx2, ik]; omega)).le
        rw [ht0, mul_zero, zero_add] at hbary
        have hrhs_pos : 0 < signedArea 0 (v' idx2) (v' idx0) * signedArea (v' ik) (v' idx0) (v' idx1) +
            signedArea 0 (v' idx0) (v' idx1) * signedArea (v' ik) (v' idx0) (v' idx2) :=
          add_pos_of_pos_of_nonneg (mul_pos hD_pos ht1) (mul_nonneg ha2 ht2)
        rw [← hbary] at hrhs_pos
        have hpos_area : 0 < signedArea 0 (v' ik) (v' idx0) := by
          have hcyc_ik : signedArea (v' ik) (v' idx0) 0 = signedArea 0 (v' ik) (v' idx0) :=
            (signedArea_cycle 0 (v' ik) (v' idx0)).symm
          rw [hcyc_ik] at hrhs_pos
          exact pos_of_mul_pos_right hrhs_pos hS012.le
        exact star_cross2_unitVec_pos hpos_area
      -- Telescope β_k from k = m down to 2
      have htele : ∀ (r : ℕ) (hr : r ≤ m - 2),
          (∑ t ∈ Finset.range (r + 1),
            unitTurnAngle (w ⟨m - t, by omega⟩) (w (nextIdx (by omega) ⟨m - t, by omega⟩))) =
            unitTurnAngle (w ⟨m - r, by omega⟩) (w idx0) := by
        intro r
        induction r with
        | zero =>
          intro _
          simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero]
          have hnm : nextIdx (by omega) (⟨m, by omega⟩ : Fin (m + 1)) = idx0 := by
            ext; simp [nextIdx, idx0]
          rw [hnm]
        | succ r ihr =>
          intro hr
          rw [Finset.sum_range_succ, ihr (by omega)]
          let cur : Fin (m + 1) := ⟨m - (r + 1), by omega⟩
          let nxt : Fin (m + 1) := ⟨m - r, by omega⟩
          have hcur_nxt : nextIdx (by omega) cur = nxt := by
            ext; simp only [nextIdx, cur, nxt]
            have h1 : m - (r + 1) + 1 = m - r := by omega
            rw [h1, Nat.mod_eq_of_lt (by omega)]
          change unitTurnAngle (w nxt) (w idx0) + unitTurnAngle (w cur) (w (nextIdx (by omega) cur)) =
            unitTurnAngle (w cur) (w idx0)
          rw [hcur_nxt, add_comm]
          have hc_pos := hray_pos (m - (r + 1)) (by omega) (by omega)
          have hn_pos := hray_pos (m - r) (by omega) (by omega)
          have hcur0_ne : w idx0 ≠ w cur := by
            intro heq; dsimp [cur] at heq; rw [heq, cross2_self] at hc_pos; linarith
          have hnxt0_ne : w idx0 ≠ w nxt := by
            intro heq; dsimp [nxt] at heq; rw [heq, cross2_self] at hn_pos; linarith
          exact unitTurnAngle_add_of_nonneg (hw_norm cur) (hw_norm nxt) (hw_norm idx0)
            (by simpa [hcur_nxt] using hw_ne cur)
            hnxt0_ne hcur0_ne
            (star_cross2_unitVec_nonneg (by simpa [hcur_nxt] using hstar cur))
            hn_pos.le hc_pos.le
      have htop := htele (m - 2) (le_refl _)
      have hm_sub : m - (m - 2) = 2 := by omega
      have hidx_top : (⟨m - (m - 2), by omega⟩ : Fin (m + 1)) = idx2 := by
        ext; dsimp [idx2]; exact hm_sub
      rw [hidx_top] at htop
      -- Match Finset.univ sum on Fin (m + 1) with β_0 + β_1 + range (m - 1) sum
      let β : Fin (m + 1) → ℝ := fun i => unitTurnAngle (w i) (w (nextIdx (by omega) i))
      have huniv_split :
          (∑ i : Fin (m + 1), β i) =
            β idx0 + β idx1 + ∑ t ∈ Finset.range (m - 2 + 1), β ⟨m - t, by omega⟩ := by
        have hbij :
            (∑ t ∈ Finset.range (m - 2 + 1), β ⟨m - t, by omega⟩) =
              ∑ i ∈ (Finset.univ.erase idx0).erase idx1, β i := by
          refine Finset.sum_bij (fun t ht => (⟨m - t, by omega⟩ : Fin (m + 1))) ?_ ?_ ?_ ?_
          · intro t ht
            rw [Finset.mem_range] at ht
            rw [Finset.mem_erase, Finset.mem_erase]
            refine ⟨?_, ?_, Finset.mem_univ _⟩
            · intro heq; have := congrArg Fin.val heq; dsimp [idx1] at this; omega
            · intro heq; have := congrArg Fin.val heq; dsimp [idx0] at this; omega
          · intro t₁ ht₁ t₂ ht₂ heq
            rw [Finset.mem_range] at ht₁ ht₂
            have := congrArg Fin.val heq; dsimp at this; omega
          · intro i hi
            rw [Finset.mem_erase, Finset.mem_erase] at hi
            have hi0 : i.1 ≠ 0 := fun h => hi.2.1 (by ext; exact h)
            have hi1 : i.1 ≠ 1 := fun h => hi.1 (by ext; exact h)
            have hi_lt : i.1 ≤ m := by omega
            refine ⟨m - i.1, Finset.mem_range.mpr (by omega), ?_⟩
            ext; dsimp; omega
          · intro _ _; rfl
        rw [hbij]
        have h1_mem : idx1 ∈ (Finset.univ : Finset (Fin (m + 1))).erase idx0 :=
          Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp [idx1, idx0] at this; omega,
            Finset.mem_univ _⟩
        have h2 := Finset.add_sum_erase ((Finset.univ : Finset (Fin (m + 1))).erase idx0) β h1_mem
        have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin (m + 1))) β (Finset.mem_univ idx0)
        linarith
      change ∑ i : Fin (m + 1), β i = 2 * Real.pi
      rw [huniv_split]
      dsimp [β] at htop ⊢
      rw [hn_idx0, hn_idx1, htop]
      linarith

/-- Sharp polygon area bound in `unitDisk`: every counterclockwise convex `h`-gon (`h ≥ 3`) in
`unitDisk` has area at most `(h / 2) * sin(2π / h)`. -/
theorem unitDisk_polygonArea_le {h : ℕ} (hh : 3 ≤ h) {v : Fin h → Plane}
    (hv : IsCCWConvexPolygon v) (hdisk : ∀ i, v i ∈ unitDisk) :
    polygonArea (by omega) v ≤ (h : ℝ) / 2 * Real.sin (2 * Real.pi / h) := by
  obtain ⟨v', hv', harea_eq, hnorm', hstar'⟩ := exists_origin_in_hull_translate hh hv hdisk
  rw [← harea_eq]
  by_cases hex_zero : ∃ i₀ : Fin h, v' i₀ = 0
  · obtain ⟨i₀, hi₀⟩ := hex_zero
    let u : Fin h → Plane := fun t => v' ⟨(t.1 + i₀.1) % h, Nat.mod_lt _ (by omega)⟩
    have hu_conv : IsCCWConvexPolygon u := hv'.shiftIter (by omega) i₀.1
    have hu_area : polygonArea (by omega) u = polygonArea (by omega) v' :=
      polygonArea_shiftIter (by omega) v' i₀.1
    have hu_norm (t : Fin h) : ‖u t‖ ≤ 1 := hnorm' _
    have hu0 : u ⟨0, by omega⟩ = 0 := by
      dsimp [u]
      have : (⟨(0 + i₀.1) % h, Nat.mod_lt _ (by omega)⟩ : Fin h) = i₀ := by
        ext; simp [Nat.mod_eq_of_lt i₀.2]
      rw [this, hi₀]
    have hinj := hu_conv.injective hh
    have hu_nz (t : Fin h) (ht : 1 ≤ t.1) : u t ≠ 0 := by
      intro h0
      have heq : t = ⟨0, by omega⟩ := hinj (h0.trans hu0.symm)
      have := congrArg Fin.val heq; dsimp at this; omega
    let w : Fin h → Plane := fun t => unitVec (u t)
    have hw_norm (t : Fin h) (ht : 1 ≤ t.1) : ‖w t‖ = 1 := unitVec_norm (hu_nz t ht)
    -- Every ray u k (2 ≤ k < h) has signedArea 0 (u 1) (u k) > 0
    have hray1_pos (k : ℕ) (hk2 : 2 ≤ k) (hkh : k < h) :
        0 < cross2 (w ⟨1, by omega⟩) (w ⟨k, hkh⟩) := by
      have hp := hu_conv ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨k, hkh⟩
        (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega))
      rw [hu0] at hp
      exact star_cross2_unitVec_pos hp
    have hedge_pos (k : ℕ) (hk1 : 1 ≤ k) (hkh2 : k ≤ h - 2) :
        0 < cross2 (w ⟨k, by omega⟩) (w ⟨k + 1, by omega⟩) := by
      have hp := hu_conv ⟨0, by omega⟩ ⟨k, by omega⟩ ⟨k + 1, by omega⟩
        (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega))
      rw [hu0] at hp
      exact star_cross2_unitVec_pos hp
    -- Telescope central angles from 1 to h - 1
    have htele : ∀ (r : ℕ) (hr : r ≤ h - 3),
        (∑ t : Fin (r + 1),
          unitTurnAngle (w ⟨t.1 + 1, by omega⟩) (w ⟨t.1 + 2, by omega⟩)) =
          unitTurnAngle (w ⟨1, by omega⟩) (w ⟨r + 2, by omega⟩) := by
      intro r
      induction r with
      | zero =>
        intro _
        rw [Fin.sum_univ_one]
        rfl
      | succ r ihr =>
        intro hr
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc]
        rw [ihr (by omega)]
        have hlast1 : (Fin.last (r + 1)).1 + 1 = r + 2 := rfl
        have hlast2 : (Fin.last (r + 1)).1 + 2 = r + 3 := rfl
        have hl1 : (⟨(Fin.last (r + 1)).1 + 1, by omega⟩ : Fin h) = ⟨r + 2, by omega⟩ := by
          ext; exact hlast1
        have hl2 : (⟨(Fin.last (r + 1)).1 + 2, by omega⟩ : Fin h) = ⟨r + 3, by omega⟩ := by
          ext; exact hlast2
        have hr3 : (⟨r + 1 + 2, by omega⟩ : Fin h) = ⟨r + 3, by omega⟩ := by
          ext; rfl
        rw [hl1, hl2, hr3]
        exact unitTurnAngle_add
          (hw_norm ⟨1, by omega⟩ (by dsimp; omega))
          (hw_norm ⟨r + 2, by omega⟩ (by dsimp; omega))
          (hw_norm ⟨r + 3, by omega⟩ (by dsimp; omega))
          (hray1_pos (r + 2) (by omega) (by omega))
          (hedge_pos (r + 2) (by omega) (by omega))
          (hray1_pos (r + 3) (by omega) (by omega))
    let γ : ℝ := unitTurnAngle (w ⟨1, by omega⟩) (w ⟨h - 1, by omega⟩)
    have hγ_mem : γ ∈ Set.Icc 0 Real.pi := unitTurnAngle_mem_Icc _ _
    let β : Fin h → ℝ := fun i =>
      if i.1 = 0 ∨ i.1 = h - 1 then (2 * Real.pi - γ) / 2
      else unitTurnAngle (w i) (w (nextIdx (by omega) i))
    have hβ_mem (i : Fin h) : β i ∈ Set.Icc 0 Real.pi := by
      dsimp [β]
      split_ifs
      · exact ⟨by linarith [hγ_mem.2, Real.pi_pos], by linarith [hγ_mem.1, Real.pi_pos]⟩
      · exact unitTurnAngle_mem_Icc _ _
    have hterm_le (i : Fin h) :
        signedArea 0 (u i) (u (nextIdx (by omega) i)) ≤ Real.sin (β i) / 2 := by
      by_cases hi0 : i.1 = 0
      · have hieq : i = ⟨0, by omega⟩ := by ext; exact hi0
        rw [hieq, hu0, signedArea_self_left]
        exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (hβ_mem _).1 (hβ_mem _).2) (by norm_num)
      · by_cases hih1 : i.1 = h - 1
        · have hni : nextIdx (by omega) i = ⟨0, by omega⟩ := by
            ext; simp only [nextIdx]; rw [hih1]
            have : h - 1 + 1 = h := by omega
            rw [this, Nat.mod_self]
          rw [hni, hu0, signedArea_self_outer]
          exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (hβ_mem _).1 (hβ_mem _).2) (by norm_num)
        · have h1 : 1 ≤ i.1 := by omega
          have h2 : i.1 ≤ h - 2 := by omega
          have hni : nextIdx (by omega) i = ⟨i.1 + 1, by omega⟩ := by
            ext; simp only [nextIdx]; exact Nat.mod_eq_of_lt (by omega)
          have hβi : β i = unitTurnAngle (w i) (w (nextIdx (by omega) i)) := by
            have hcond : ¬ (i.1 = 0 ∨ i.1 = h - 1) := by omega
            simp [β, hcond]
          rw [hβi, signedArea_zero_eq_cross2]
          have hdecomp : cross2 (u i) (u (nextIdx (by omega) i)) =
              ‖u i‖ * ‖u (nextIdx (by omega) i)‖ * cross2 (w i) (w (nextIdx (by omega) i)) := by
            conv_lhs => rw [← norm_smul_unitVec (u i), ← norm_smul_unitVec (u (nextIdx (by omega) i))]
            rw [cross2_smul_left, cross2_smul_right]
            dsimp [w]; ring
          have hc_pos : 0 < cross2 (w i) (w (nextIdx (by omega) i)) := by
            rw [hni]
            have hi_mk : i = ⟨i.1, i.2⟩ := rfl
            exact hedge_pos i.1 h1 h2
          have hsin_eq := sin_unitTurnAngle (hw_norm i h1)
            (hw_norm (nextIdx (by omega) i) (by rw [hni]; dsimp; omega)) hc_pos.le
          rw [hdecomp, ← hsin_eq]
          have hprod1 : ‖u i‖ * ‖u (nextIdx (by omega) i)‖ ≤ 1 := by
            have := mul_le_mul (hu_norm i) (hu_norm (nextIdx (by omega) i))
              (norm_nonneg _) zero_le_one
            linarith
          have hsin_nn : 0 ≤ Real.sin (unitTurnAngle (w i) (w (nextIdx (by omega) i))) := by
            rw [hsin_eq]; exact hc_pos.le
          have := mul_le_mul_of_nonneg_right hprod1 hsin_nn
          linarith
    have hβ_sum : ∑ i : Fin h, β i = 2 * Real.pi := by
      let i_first : Fin h := ⟨0, by omega⟩
      let i_last : Fin h := ⟨h - 1, by omega⟩
      have hne_fl : i_last ≠ i_first := by
        intro heq; have := congrArg Fin.val heq; dsimp [i_first, i_last] at this; omega
      have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin h)) β (Finset.mem_univ i_first)
      have h2 := Finset.add_sum_erase ((Finset.univ : Finset (Fin h)).erase i_first) β
        (Finset.mem_erase.mpr ⟨hne_fl, Finset.mem_univ _⟩)
      have hmid :
          (∑ i ∈ ((Finset.univ : Finset (Fin h)).erase i_first).erase i_last, β i) = γ := by
        have hbij :
            (∑ t : Fin (h - 3 + 1),
              unitTurnAngle (w ⟨t.1 + 1, by omega⟩) (w ⟨t.1 + 2, by omega⟩)) =
              ∑ i ∈ ((Finset.univ : Finset (Fin h)).erase i_first).erase i_last, β i := by
          refine Finset.sum_bij (fun t _ => (⟨t.1 + 1, by omega⟩ : Fin h)) ?_ ?_ ?_ ?_
          · intro t _
            have ht := t.2
            rw [Finset.mem_erase, Finset.mem_erase]
            refine ⟨?_, ?_, Finset.mem_univ _⟩
            · intro heq; have := congrArg Fin.val heq; dsimp [i_last] at this; omega
            · intro heq; have := congrArg Fin.val heq; dsimp [i_first] at this; omega
          · intro t₁ _ t₂ _ heq
            have := congrArg Fin.val heq; dsimp at this; ext; omega
          · intro i hi
            rw [Finset.mem_erase, Finset.mem_erase] at hi
            have hi0 : i.1 ≠ 0 := fun h0 => hi.2.1 (by ext; exact h0)
            have hih : i.1 ≠ h - 1 := fun hh1 => hi.1 (by ext; exact hh1)
            refine ⟨⟨i.1 - 1, by omega⟩, Finset.mem_univ _, ?_⟩
            ext; dsimp; omega
          · intro t _
            have ht := t.2
            have hcond1 : t.1 + 1 ≠ h - 1 := by omega
            have hβt : β ⟨t.1 + 1, by omega⟩ =
                unitTurnAngle (w ⟨t.1 + 1, by omega⟩) (w (nextIdx (by omega) ⟨t.1 + 1, by omega⟩)) := by
              simp [β, hcond1]
            have hnt : nextIdx (by omega) (⟨t.1 + 1, by omega⟩ : Fin h) = ⟨t.1 + 2, by omega⟩ := by
              ext; simp only [nextIdx]; exact Nat.mod_eq_of_lt (by omega)
            rw [hβt, hnt]
        rw [← hbij, htele (h - 3) (le_refl _)]
        have hidx_last : (⟨h - 3 + 2, by omega⟩ : Fin h) = ⟨h - 1, by omega⟩ := by
          ext; dsimp; omega
        dsimp [γ]
        rw [hidx_last]
      have hb_first : β i_first = (2 * Real.pi - γ) / 2 := by simp [β, i_first]
      have hb_last : β i_last = (2 * Real.pi - γ) / 2 := by simp [β, i_last]
      linarith
    rw [← hu_area, ← sum_signedArea_eq_polygonArea (by omega) u 0]
    have hsum_le : ∑ i : Fin h, signedArea 0 (u i) (u (nextIdx (by omega) i)) ≤
        (∑ i : Fin h, Real.sin (β i)) / 2 := by
      rw [Finset.sum_div]
      exact Finset.sum_le_sum fun i _ => hterm_le i
    have hj := sum_sin_le_mul_sin_mean (by omega) β hβ_mem
    rw [hβ_sum] at hj
    linarith
  · push Not at hex_zero
    let β : Fin h → ℝ := fun i =>
      unitTurnAngle (unitVec (v' i)) (unitVec (v' (nextIdx (by omega) i)))
    have hβ_mem (i : Fin h) : β i ∈ Set.Icc 0 Real.pi := unitTurnAngle_mem_Icc _ _
    have hβ_sum : ∑ i : Fin h, β i = 2 * Real.pi :=
      star_centralAngle_sum_eq_two_pi hh hv' hex_zero hstar'
    have hterm_le (i : Fin h) :
        signedArea 0 (v' i) (v' (nextIdx (by omega) i)) ≤ Real.sin (β i) / 2 := by
      rw [signedArea_zero_eq_cross2]
      have hdecomp : cross2 (v' i) (v' (nextIdx (by omega) i)) =
          ‖v' i‖ * ‖v' (nextIdx (by omega) i)‖ *
            cross2 (unitVec (v' i)) (unitVec (v' (nextIdx (by omega) i))) := by
        conv_lhs => rw [← norm_smul_unitVec (v' i), ← norm_smul_unitVec (v' (nextIdx (by omega) i))]
        rw [cross2_smul_left, cross2_smul_right]
        ring
      have hc_nn := star_cross2_unitVec_nonneg (hstar' i)
      have hsin_eq := sin_unitTurnAngle (unitVec_norm (hex_zero i))
        (unitVec_norm (hex_zero (nextIdx (by omega) i))) hc_nn
      dsimp [β]
      rw [hdecomp, ← hsin_eq]
      have hprod1 : ‖v' i‖ * ‖v' (nextIdx (by omega) i)‖ ≤ 1 := by
        have := mul_le_mul (hnorm' i) (hnorm' (nextIdx (by omega) i)) (norm_nonneg _) zero_le_one
        linarith
      have hsin_nn : 0 ≤ Real.sin (β i) := by dsimp [β]; rw [hsin_eq]; exact hc_nn
      have := mul_le_mul_of_nonneg_right hprod1 hsin_nn
      linarith
    rw [← sum_signedArea_eq_polygonArea (by omega) v' 0]
    have hsum_le : ∑ i : Fin h, signedArea 0 (v' i) (v' (nextIdx (by omega) i)) ≤
        (∑ i : Fin h, Real.sin (β i)) / 2 := by
      rw [Finset.sum_div]
      exact Finset.sum_le_sum fun i _ => hterm_le i
    have hj := sum_sin_le_mul_sin_mean (by omega) β hβ_mem
    rw [hβ_sum] at hj
    linarith

/-! ## Exact trigonometric evaluations, `n = 3, 4, 5, 6`, and the `n = 8` phase transition -/

theorem three_lt_pi : (3 : ℝ) < Real.pi := by
  have h1 : Real.sin (Real.pi / 6) < Real.pi / 6 := Real.sin_lt (by positivity)
  rw [Real.sin_pi_div_six] at h1
  linarith

theorem pi_lt_four : Real.pi < 4 := by
  have hs1 : (5 / 6 : ℝ) < Real.sin 1 := by
    have h := Real.sin_gt_sub_cube zero_lt_one
    linarith
  have hc2 : Real.cos 2 < 0 := by
    have h2 : (2 : ℝ) = 2 * 1 := by ring
    rw [h2, Real.cos_two_mul']
    have hsc := Real.sin_sq_add_cos_sq 1
    have hsq : (5 / 6 : ℝ) ^ 2 < Real.sin 1 ^ 2 := by nlinarith
    linarith
  by_contra hge
  push Not at hge
  have hcos_ge : Real.cos (Real.pi / 2) ≤ Real.cos 2 :=
    Real.antitoneOn_cos ⟨by norm_num, by linarith⟩ ⟨by positivity, by linarith⟩ (by linarith)
  rw [Real.cos_pi_div_two] at hcos_ge
  linarith

theorem cos_pi_div_five : Real.cos (Real.pi / 5) = (1 + Real.sqrt 5) / 4 := by
  let θ : ℝ := Real.pi / 5
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hθ_lt : θ < Real.pi := by dsimp [θ]; linarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
  have h23 : Real.sin (2 * θ) = Real.sin (3 * θ) := by
    have : 3 * θ = Real.pi - 2 * θ := by dsimp [θ]; ring
    rw [this, Real.sin_pi_sub]
  have h3_exp : Real.sin (3 * θ) = Real.sin θ * (4 * Real.cos θ ^ 2 - 1) := by
    have hsplit : 3 * θ = 2 * θ + θ := by ring
    rw [hsplit, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]
    have hsc := Real.sin_sq_add_cos_sq θ
    nlinarith
  rw [Real.sin_two_mul, h3_exp] at h23
  have hquad : 4 * Real.cos θ ^ 2 - 2 * Real.cos θ - 1 = 0 := by
    have hmul : Real.sin θ * (4 * Real.cos θ ^ 2 - 2 * Real.cos θ - 1) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hsin_pos.ne'
  have hsq : (4 * Real.cos θ - 1) ^ 2 = (Real.sqrt 5) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    linarith
  have hcos_gt : 1 / 2 < Real.cos θ := by
    have hlt : θ < Real.pi / 3 := by dsimp [θ]; linarith [Real.pi_pos]
    have hle := Real.antitoneOn_cos ⟨hθ_pos.le, hθ_lt.le⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ hlt.le
    rw [Real.cos_pi_div_three] at hle
    have hne : Real.cos θ ≠ 1 / 2 := by
      intro heq; rw [heq] at hquad; norm_num at hquad
    exact lt_of_le_of_ne hle hne.symm
  have heq := (sq_eq_sq₀ (by linarith) (Real.sqrt_nonneg 5)).mp hsq
  dsimp [θ] at heq
  linarith

theorem diskConvexPositionValue_three :
    diskConvexPositionValue 3 = 3 * Real.sqrt 3 / 4 := by
  unfold diskConvexPositionValue
  simp only [Nat.cast_ofNat]
  have h23 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h23, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hsq : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  rw [hsq]
  ring

theorem diskConvexPositionValue_four :
    diskConvexPositionValue 4 = 1 := by
  unfold diskConvexPositionValue
  simp only [Nat.cast_ofNat]
  have h24 : 2 * Real.pi / 4 = Real.pi / 2 := by ring
  rw [h24, Real.sin_pi_div_two, Real.sin_pi_div_four]
  have hsq : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  rw [hsq]
  ring

theorem diskConvexPositionValue_five :
    diskConvexPositionValue 5 = Real.sqrt (50 - 10 * Real.sqrt 5) / 8 := by
  have hc := cos_pi_div_five
  let s := Real.sin (Real.pi / 5)
  have hs_pos : 0 < s :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hs_sq : s ^ 2 = (5 - Real.sqrt 5) / 8 := by
    have hsc := Real.sin_sq_add_cos_sq (Real.pi / 5)
    dsimp [s]
    rw [hc] at hsc
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  have h25 : Real.sin (2 * Real.pi / 5) = 2 * s * Real.cos (Real.pi / 5) := by
    have : 2 * Real.pi / 5 = 2 * (Real.pi / 5) := by ring
    rw [this, Real.sin_two_mul]
  have hval : diskConvexPositionValue 5 = 4 * Real.cos (Real.pi / 5) * s ^ 3 := by
    unfold diskConvexPositionValue
    simp only [Nat.cast_ofNat]
    rw [h25]; dsimp [s]; ring
  have h5_lt : Real.sqrt 5 < 5 := by
    have : Real.sqrt 5 ^ 2 < 5 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 5]
  have hrad_nn : 0 ≤ 50 - 10 * Real.sqrt 5 := by linarith
  have hlhs_nn : 0 ≤ diskConvexPositionValue 5 := (diskConvexPositionValue_pos (by omega)).le
  have hrhs_nn : 0 ≤ Real.sqrt (50 - 10 * Real.sqrt 5) / 8 := by positivity
  have hsq_eq : diskConvexPositionValue 5 ^ 2 = (Real.sqrt (50 - 10 * Real.sqrt 5) / 8) ^ 2 := by
    rw [hval, div_pow, Real.sq_sqrt hrad_nn]
    have hs6 : (s ^ 3) ^ 2 = (s ^ 2) ^ 3 := by ring
    have h1 : (4 * Real.cos (Real.pi / 5) * s ^ 3) ^ 2 =
        16 * Real.cos (Real.pi / 5) ^ 2 * (s ^ 2) ^ 3 := by ring
    rw [h1, hc, hs_sq]
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have h5_cube : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by
      calc Real.sqrt 5 ^ 3 = Real.sqrt 5 ^ 2 * Real.sqrt 5 := by ring
        _ = 5 * Real.sqrt 5 := by rw [h5]
    have h5_fourth : Real.sqrt 5 ^ 4 = 25 := by
      calc Real.sqrt 5 ^ 4 = (Real.sqrt 5 ^ 2) ^ 2 := by ring
        _ = 25 := by rw [h5]; norm_num
    have h5_fifth : Real.sqrt 5 ^ 5 = 25 * Real.sqrt 5 := by
      calc Real.sqrt 5 ^ 5 = Real.sqrt 5 ^ 4 * Real.sqrt 5 := by ring
        _ = 25 * Real.sqrt 5 := by rw [h5_fourth]
    ring_nf
    rw [h5, h5_cube, h5_fourth, h5_fifth]
    ring
  exact (sq_eq_sq₀ hlhs_nn hrhs_nn).mp hsq_eq

theorem diskConvexPositionValue_six :
    diskConvexPositionValue 6 = Real.sqrt 3 / 4 := by
  unfold diskConvexPositionValue
  simp only [Nat.cast_ofNat]
  have h26 : 2 * Real.pi / 6 = Real.pi / 3 := by ring
  rw [h26, Real.sin_pi_div_three, Real.sin_pi_div_six]
  ring

theorem diskConvexPositionValue_eight :
    diskConvexPositionValue 8 = (Real.sqrt 2 - 1) / 2 := by
  unfold diskConvexPositionValue
  simp only [Nat.cast_ofNat]
  have h28 : 2 * Real.pi / 8 = Real.pi / 4 := by ring
  have hsin_sq : 2 * Real.sin (Real.pi / 8) ^ 2 = 1 - Real.cos (Real.pi / 4) := by
    have hdouble : Real.pi / 4 = 2 * (Real.pi / 8) := by ring
    conv_rhs => rw [hdouble, Real.cos_two_mul']
    have hsc := Real.sin_sq_add_cos_sq (Real.pi / 8)
    linarith
  have hrew : 2 * Real.sin (2 * Real.pi / 8) * Real.sin (Real.pi / 8) ^ 2 =
      Real.sin (Real.pi / 4) * (2 * Real.sin (Real.pi / 8) ^ 2) := by rw [h28]; ring
  rw [hrew, hsin_sq, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- Unconditional exact unit-disk Heilbronn number for `n = 3`:
`diskHeilbronnNumber 3 = 3 * √3 / 4`. -/
theorem diskHeilbronnNumber_three :
    diskHeilbronnNumber 3 = 3 * Real.sqrt 3 / 4 := by
  rw [← diskConvexPositionValue_three]
  apply le_antisymm
  · unfold diskHeilbronnNumber
    apply csSup_le
    · obtain ⟨S, hcard, hs, hleast⟩ := (regularNGon_realizes_minimum (by omega : 3 ≤ 3)).2
      exact ⟨_, S, hcard, hs, hleast⟩
    · rintro m ⟨S, hcard, hS_disk, hleast⟩
      obtain ⟨p, hp, q, hq, r, hr, _, _, _, harea_m⟩ := hleast.1
      have hm_nn : 0 ≤ m := by
        rw [← harea_m, triangleArea_eq_abs_signedArea]; exact abs_nonneg _
      rcases eq_or_lt_of_le hm_nn with rfl | hm_pos
      · exact (diskConvexPositionValue_pos (by omega)).le
      · have hmin : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
            a ≠ b → b ≠ c → a ≠ c → m ≤ triangleArea a b c := fun a ha b hb c hc hab hbc hac =>
          hleast.2 ⟨a, ha, b, hb, c, hc, hab, hbc, hac, rfl⟩
        obtain ⟨h, hh, v, hle, hv, hvS, htri, _⟩ :=
          planar_hull_decomposition (by omega : 3 ≤ S.card) hm_pos hmin
        rw [hcard] at hle htri
        have hh_eq : h = 3 := by omega
        subst hh_eq
        norm_num at htri
        have hv_disk (i : Fin 3) : v i ∈ unitDisk :=
          hS_disk (hvS (Finset.mem_image_of_mem v (Finset.mem_univ i)))
        have hpoly := unitDisk_polygonArea_le (by omega) hv hv_disk
        rw [diskConvexPositionValue_three]
        simp only [Nat.cast_ofNat] at hpoly
        have h23 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
        rw [h23, Real.sin_pi_sub, Real.sin_pi_div_three] at hpoly
        linarith
  · exact diskConvexPositionValue_le_diskHeilbronnNumber (by omega)

/-- Unconditional exact unit-disk Heilbronn number for `n = 4`:
`diskHeilbronnNumber 4 = 1`. -/
theorem diskHeilbronnNumber_four :
    diskHeilbronnNumber 4 = 1 := by
  rw [← diskConvexPositionValue_four]
  apply le_antisymm
  · unfold diskHeilbronnNumber
    apply csSup_le
    · obtain ⟨S, hcard, hs, hleast⟩ := (regularNGon_realizes_minimum (by omega : 3 ≤ 4)).2
      exact ⟨_, S, hcard, hs, hleast⟩
    · rintro m ⟨S, hcard, hS_disk, hleast⟩
      obtain ⟨p, hp, q, hq, r, hr, _, _, _, harea_m⟩ := hleast.1
      have hm_nn : 0 ≤ m := by
        rw [← harea_m, triangleArea_eq_abs_signedArea]; exact abs_nonneg _
      rcases eq_or_lt_of_le hm_nn with rfl | hm_pos
      · exact (diskConvexPositionValue_pos (by omega)).le
      · have hmin : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
            a ≠ b → b ≠ c → a ≠ c → m ≤ triangleArea a b c := fun a ha b hb c hc hab hbc hac =>
          hleast.2 ⟨a, ha, b, hb, c, hc, hab, hbc, hac, rfl⟩
        obtain ⟨h, hh, v, hle, hv, hvS, htri, _⟩ :=
          planar_hull_decomposition (by omega : 3 ≤ S.card) hm_pos hmin
        rw [hcard] at hle htri
        have hv_disk (i : Fin h) : v i ∈ unitDisk :=
          hS_disk (hvS (Finset.mem_image_of_mem v (Finset.mem_univ i)))
        have hpoly := unitDisk_polygonArea_le hh hv hv_disk
        rw [diskConvexPositionValue_four]
        have hcases : h = 3 ∨ h = 4 := by omega
        rcases hcases with rfl | rfl
        · norm_num at htri hpoly
          have h23 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
          rw [h23, Real.sin_pi_sub, Real.sin_pi_div_three] at hpoly
          have h3_lt : Real.sqrt 3 < 2 := by
            have : Real.sqrt 3 ^ 2 < 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
            nlinarith [Real.sqrt_nonneg 3]
          linarith
        · norm_num at htri hpoly
          have h24 : 2 * Real.pi / 4 = Real.pi / 2 := by ring
          rw [h24, Real.sin_pi_div_two] at hpoly
          linarith
  · exact diskConvexPositionValue_le_diskHeilbronnNumber (by omega)

/-- Unconditional exact unit-disk Heilbronn number for `n = 5`:
`diskHeilbronnNumber 5 = √(50 - 10 * √5) / 8`. -/
theorem diskHeilbronnNumber_five :
    diskHeilbronnNumber 5 = Real.sqrt (50 - 10 * Real.sqrt 5) / 8 := by
  rw [← diskConvexPositionValue_five]
  apply le_antisymm
  · unfold diskHeilbronnNumber
    apply csSup_le
    · obtain ⟨S, hcard, hs, hleast⟩ := (regularNGon_realizes_minimum (by omega : 3 ≤ 5)).2
      exact ⟨_, S, hcard, hs, hleast⟩
    · rintro m ⟨S, hcard, hS_disk, hleast⟩
      obtain ⟨p, hp, q, hq, r, hr, _, _, _, harea_m⟩ := hleast.1
      have hm_nn : 0 ≤ m := by
        rw [← harea_m, triangleArea_eq_abs_signedArea]; exact abs_nonneg _
      rcases eq_or_lt_of_le hm_nn with rfl | hm_pos
      · exact (diskConvexPositionValue_pos (by omega)).le
      · have hmin : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
            a ≠ b → b ≠ c → a ≠ c → m ≤ triangleArea a b c := fun a ha b hb c hc hab hbc hac =>
          hleast.2 ⟨a, ha, b, hb, c, hc, hab, hbc, hac, rfl⟩
        obtain ⟨h, hh, v, hle, hv, hvS, htri, _⟩ :=
          planar_hull_decomposition (by omega : 3 ≤ S.card) hm_pos hmin
        rw [hcard] at hle htri
        have hv_disk (i : Fin h) : v i ∈ unitDisk :=
          hS_disk (hvS (Finset.mem_image_of_mem v (Finset.mem_univ i)))
        have hpoly := unitDisk_polygonArea_le hh hv hv_disk
        have hc5_gt_half : (1 / 2 : ℝ) < diskConvexPositionValue 5 := by
          rw [diskConvexPositionValue_five]
          have h5_lt : Real.sqrt 5 < 5 / 2 := by
            have : Real.sqrt 5 ^ 2 < (5 / 2 : ℝ) ^ 2 := by
              rw [Real.sq_sqrt (by norm_num)]; norm_num
            nlinarith [Real.sqrt_nonneg 5]
          have hrad : (16 : ℝ) < 50 - 10 * Real.sqrt 5 := by linarith
          have hsq : (4 : ℝ) ^ 2 < Real.sqrt (50 - 10 * Real.sqrt 5) ^ 2 := by
            rw [Real.sq_sqrt (by linarith)]; linarith
          have : (4 : ℝ) < Real.sqrt (50 - 10 * Real.sqrt 5) := by
            nlinarith [Real.sqrt_nonneg (50 - 10 * Real.sqrt 5)]
          linarith
        have hcases : h = 3 ∨ h = 4 ∨ h = 5 := by omega
        rcases hcases with rfl | rfl | rfl
        · norm_num at htri hpoly
          have h23 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
          rw [h23, Real.sin_pi_sub, Real.sin_pi_div_three] at hpoly
          have h3_lt : Real.sqrt 3 < 2 := by
            have : Real.sqrt 3 ^ 2 < 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
            nlinarith [Real.sqrt_nonneg 3]
          linarith
        · norm_num at htri hpoly
          have h24 : 2 * Real.pi / 4 = Real.pi / 2 := by ring
          rw [h24, Real.sin_pi_div_two] at hpoly
          linarith
        · obtain ⟨i, hi_le⟩ := unitDisk_convex_exists_earArea_le (by omega : 3 ≤ 5) hv hv_disk
          rw [earArea_eq_triangleArea (by omega) hv i] at hi_le
          have hinj := hv.injective (by omega)
          have hp_ne_i : prevIdx (by omega) i ≠ i := by fin_cases i <;> simp [prevIdx]
          have hi_ne_n : i ≠ nextIdx (by omega) i := by fin_cases i <;> simp [nextIdx]
          have hp_ne_n : prevIdx (by omega) i ≠ nextIdx (by omega) i := by
            fin_cases i <;> simp [prevIdx, nextIdx]
          have hmemS (j : Fin 5) : v j ∈ S :=
            hvS (Finset.mem_image_of_mem v (Finset.mem_univ j))
          exact (hmin _ (hmemS _) _ (hmemS _) _ (hmemS _)
            (hinj.ne hp_ne_i) (hinj.ne hi_ne_n) (hinj.ne hp_ne_n)).trans hi_le
  · exact diskConvexPositionValue_le_diskHeilbronnNumber (by omega)

/-- Unconditional exact unit-disk Heilbronn number for `n = 6` using the Dress-Yang-Zeng
six-point convex-hull bound and the sharp unit-disk polygon area inequality:
`diskHeilbronnNumber 6 = √3 / 4`. -/
theorem diskHeilbronnNumber_six :
    diskHeilbronnNumber 6 = Real.sqrt 3 / 4 := by
  rw [← diskConvexPositionValue_six]
  apply le_antisymm
  · unfold diskHeilbronnNumber
    apply csSup_le
    · obtain ⟨S, hcard, hs, hleast⟩ := (regularNGon_realizes_minimum (by omega : 3 ≤ 6)).2
      exact ⟨_, S, hcard, hs, hleast⟩
    · rintro m ⟨S, hcard, hS_disk, hleast⟩
      obtain ⟨p, hp, q, hq, r, hr, _, _, _, harea_m⟩ := hleast.1
      have hm_nn : 0 ≤ m := by
        rw [← harea_m, triangleArea_eq_abs_signedArea]; exact abs_nonneg _
      rcases eq_or_lt_of_le hm_nn with rfl | hm_pos
      · exact (diskConvexPositionValue_pos (by omega)).le
      · have hmin : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
            a ≠ b → b ≠ c → a ≠ c → m ≤ triangleArea a b c := fun a ha b hb c hc hab hbc hac =>
          hleast.2 ⟨a, ha, b, hb, c, hc, hab, hbc, hac, rfl⟩
        obtain ⟨h, hh, v, hle, hv, hvS, h6m⟩ :=
          dress_yang_zeng_six_point_bound hcard hm_pos hmin
        have hv_disk (i : Fin h) : v i ∈ unitDisk :=
          hS_disk (hvS (Finset.mem_image_of_mem v (Finset.mem_univ i)))
        have hpoly := unitDisk_polygonArea_le hh hv hv_disk
        rw [diskConvexPositionValue_six]
        have h3_gt : (5 / 3 : ℝ) < Real.sqrt 3 := by
          have : (5 / 3 : ℝ) ^ 2 < Real.sqrt 3 ^ 2 := by
            rw [Real.sq_sqrt (by norm_num)]; norm_num
          nlinarith [Real.sqrt_nonneg 3]
        have hcases : h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 := by omega
        rcases hcases with rfl | rfl | rfl | rfl
        · norm_num at hpoly
          have h23 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
          rw [h23, Real.sin_pi_sub, Real.sin_pi_div_three] at hpoly
          linarith
        · norm_num at hpoly
          have h24 : 2 * Real.pi / 4 = Real.pi / 2 := by ring
          rw [h24, Real.sin_pi_div_two] at hpoly
          linarith
        · -- h = 5: 6 * m ≤ polygonArea v ≤ (5 / 2) * sin(2π / 5) ≤ 5 / 2 < 3 * √3 / 2
          have hsin_le1 : Real.sin (2 * Real.pi / 5) ≤ 1 := Real.sin_le_one _
          linarith
        · norm_num at hpoly
          have h26 : 2 * Real.pi / 6 = Real.pi / 3 := by ring
          rw [h26, Real.sin_pi_div_three] at hpoly
          linarith
  · exact diskConvexPositionValue_le_diskHeilbronnNumber (by omega)

/-- Eight-point centered regular heptagon in `unitDisk`: seven vertices of `regularNGon 7` together
with the origin. -/
noncomputable def centeredRegularHeptagon (i : Fin 8) : Plane :=
  if h : i.1 < 7 then regularNGon 7 ⟨i.1, h⟩ else mkPlane 0 0

theorem centeredRegularHeptagon_mem_unitDisk (i : Fin 8) :
    centeredRegularHeptagon i ∈ unitDisk := by
  unfold centeredRegularHeptagon
  split_ifs with h
  · exact regularNGon_mem_unitDisk 7 ⟨i.1, h⟩
  · exact origin_mem_unitDisk

private theorem centeredRegularHeptagon_of_lt {i : Fin 8} (hi : i.1 < 7) :
    centeredRegularHeptagon i = regularNGon 7 ⟨i.1, hi⟩ := by
  unfold centeredRegularHeptagon; simp [hi]

private theorem centeredRegularHeptagon_of_not_lt {i : Fin 8} (hi : ¬ i.1 < 7) :
    centeredRegularHeptagon i = mkPlane 0 0 := by
  unfold centeredRegularHeptagon; simp [hi]

private theorem regularNGon_seven_origin_signedArea (i j : Fin 7) :
    signedArea (regularNGon 7 i) (regularNGon 7 j) (mkPlane 0 0) =
      Real.sin (2 * Real.pi * ((j.1 : ℝ) - i.1) / 7) / 2 := by
  let θi := 2 * Real.pi * (i.1 : ℝ) / 7
  let θj := 2 * Real.pi * (j.1 : ℝ) / 7
  change ((Real.cos θj - Real.cos θi) * (0 - Real.sin θi) -
      (0 - Real.cos θi) * (Real.sin θj - Real.sin θi)) / 2 =
    Real.sin (2 * Real.pi * ((j.1 : ℝ) - i.1) / 7) / 2
  have hsub : θj - θi = 2 * Real.pi * ((j.1 : ℝ) - i.1) / 7 := by
    dsimp [θi, θj]; ring
  rw [← hsub, Real.sin_sub]
  ring

/-- The eight-point centered regular heptagon achieves minimum triangle area `sin(π / 7) / 2` on
`unitDisk`, establishing `sin(π / 7) / 2 ≤ diskHeilbronnNumber 8`. -/
theorem half_sin_pi_div_seven_le_diskHeilbronnNumber_eight :
    Real.sin (Real.pi / 7) / 2 ≤ diskHeilbronnNumber 8 := by
  have hs1_gt : (285 / 686 : ℝ) < Real.sin (Real.pi / 7) := by
    have hlt : (3 / 7 : ℝ) < Real.pi / 7 := by linarith [three_lt_pi]
    have hmono := Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos], by linarith [three_lt_pi]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hlt
    have hcube := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 3 / 7)
    linarith
  have hs2_gt : (258 / 343 : ℝ) < Real.sin (2 * Real.pi / 7) := by
    have hlt : (6 / 7 : ℝ) < 2 * Real.pi / 7 := by linarith [three_lt_pi]
    have hmono := Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos], by linarith [three_lt_pi]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hlt
    have hcube := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 6 / 7)
    linarith
  have hv_pos : 0 < Real.sin (Real.pi / 7) / 2 := by linarith
  have hrealize := realizes_disk_minimum_of_ordered_triples (by decide : 2 < 8)
    centeredRegularHeptagon centeredRegularHeptagon_mem_unitDisk hv_pos
    (fun i j k hij hjk => by
      by_cases hk7 : k.1 < 7
      · have hi7 : i.1 < 7 := lt_trans (lt_trans hij hjk) hk7
        have hj7 : j.1 < 7 := lt_trans hjk hk7
        rw [centeredRegularHeptagon_of_lt hi7, centeredRegularHeptagon_of_lt hj7,
          centeredRegularHeptagon_of_lt hk7]
        have hreg := @regularNGon_triangleArea_ge 7 (by omega)
          ⟨i.1, hi7⟩ ⟨j.1, hj7⟩ ⟨k.1, hk7⟩ (Fin.mk_lt_mk.mpr hij) (Fin.mk_lt_mk.mpr hjk)
        have h4 : 1 ≤ 4 * Real.sin (2 * Real.pi / 7) * Real.sin (Real.pi / 7) := by
          have := mul_lt_mul'' hs2_gt hs1_gt (by norm_num) (by norm_num)
          linarith
        have hcmp : Real.sin (Real.pi / 7) / 2 ≤ diskConvexPositionValue 7 := by
          unfold diskConvexPositionValue
          simp only [Nat.cast_ofNat]
          have := mul_le_mul_of_nonneg_right h4 (by linarith : 0 ≤ Real.sin (Real.pi / 7) / 2)
          linarith
        exact hcmp.trans hreg
      · have hi7 : i.1 < 7 := by omega
        have hj7 : j.1 < 7 := by omega
        rw [centeredRegularHeptagon_of_lt hi7, centeredRegularHeptagon_of_lt hj7,
          centeredRegularHeptagon_of_not_lt hk7, triangleArea_eq_abs_signedArea,
          regularNGon_seven_origin_signedArea, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        dsimp only
        have hd_cast : ((j.1 : ℝ) - i.1) = ((j.1 - i.1 : ℕ) : ℝ) :=
          (Nat.cast_sub (le_of_lt hij)).symm
        rw [hd_cast]
        generalize hd_def : j.1 - i.1 = d
        have hd_cases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by omega
        have hsin_ge : Real.sin (Real.pi / 7) ≤ |Real.sin (2 * Real.pi * (d : ℝ) / 7)| := by
          rcases hd_cases with rfl | rfl | rfl | rfl | rfl | rfl
          · simp only [Nat.cast_one, mul_one]
            refine (Real.strictMonoOn_sin
              ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
              ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
              (by linarith [Real.pi_pos] : Real.pi / 7 < 2 * Real.pi / 7)).le.trans (le_abs_self _)
          · simp only [Nat.cast_ofNat]
            have harg : 2 * Real.pi * 2 / 7 = Real.pi - 3 * Real.pi / 7 := by ring
            rw [harg, Real.sin_pi_sub]
            refine (Real.strictMonoOn_sin
              ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
              ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
              (by linarith [Real.pi_pos] : Real.pi / 7 < 3 * Real.pi / 7)).le.trans (le_abs_self _)
          · simp only [Nat.cast_ofNat]
            have harg : 2 * Real.pi * 3 / 7 = Real.pi - Real.pi / 7 := by ring
            rw [harg, Real.sin_pi_sub]
            exact le_abs_self _
          · simp only [Nat.cast_ofNat]
            have harg : 2 * Real.pi * 4 / 7 = Real.pi / 7 + Real.pi := by ring
            rw [harg, Real.sin_add_pi, abs_neg]
            exact le_abs_self _
          · simp only [Nat.cast_ofNat]
            have harg : 2 * Real.pi * 5 / 7 = 3 * Real.pi / 7 + Real.pi := by ring
            rw [harg, Real.sin_add_pi, abs_neg]
            refine (Real.strictMonoOn_sin
              ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
              ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
              (by linarith [Real.pi_pos] : Real.pi / 7 < 3 * Real.pi / 7)).le.trans (le_abs_self _)
          · simp only [Nat.cast_ofNat]
            have harg : 2 * Real.pi * 6 / 7 = (Real.pi - 2 * Real.pi / 7) + Real.pi := by ring
            rw [harg, Real.sin_add_pi, abs_neg, Real.sin_pi_sub]
            refine (Real.strictMonoOn_sin
              ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
              ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
              (by linarith [Real.pi_pos] : Real.pi / 7 < 2 * Real.pi / 7)).le.trans (le_abs_self _)
        linarith)
    ⟨0, 3, 7, by decide, by decide, by
      have h0 : (0 : Fin 8).1 < 7 := by decide
      have h3 : (3 : Fin 8).1 < 7 := by decide
      have h7 : ¬ (7 : Fin 8).1 < 7 := by decide
      rw [centeredRegularHeptagon_of_lt h0, centeredRegularHeptagon_of_lt h3,
        centeredRegularHeptagon_of_not_lt h7, triangleArea_eq_abs_signedArea,
        regularNGon_seven_origin_signedArea]
      have hval3 : (((3 : Fin 8).1 : ℕ) : ℝ) = 3 := by norm_num
      have hval0 : (((0 : Fin 8).1 : ℕ) : ℝ) = 0 := by norm_num
      dsimp only
      rw [hval3, hval0]
      have harg : 2 * Real.pi * ((3 : ℝ) - 0) / 7 = Real.pi - Real.pi / 7 := by ring
      rw [harg, Real.sin_pi_sub, abs_of_pos hv_pos]⟩
  obtain ⟨S, hcard, hs, hleast⟩ := hrealize.2.2
  simpa only [hcard] using minimum_le_diskHeilbronnNumber hs hleast

/-- Phase transition at `n = 8` on the closed unit disk: convex-position configurations are strictly
suboptimal (`diskConvexHeilbronnNumber 8 < diskHeilbronnNumber 8`). -/
theorem diskConvexHeilbronnNumber_eight_lt_diskHeilbronnNumber_eight :
    diskConvexHeilbronnNumber 8 < diskHeilbronnNumber 8 := by
  rw [diskConvexHeilbronnNumber_eq (by omega : 3 ≤ 8), diskConvexPositionValue_eight]
  have hs1_gt : (285 / 686 : ℝ) < Real.sin (Real.pi / 7) := by
    have hlt : (3 / 7 : ℝ) < Real.pi / 7 := by linarith [three_lt_pi]
    have hmono := Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos], by linarith [three_lt_pi]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hlt
    have hcube := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 3 / 7)
    linarith
  have hsqrt2_lt : Real.sqrt 2 < 971 / 686 := by
    have hsq : Real.sqrt 2 ^ 2 < (971 / 686 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hstrict : (Real.sqrt 2 - 1) / 2 < Real.sin (Real.pi / 7) / 2 := by linarith
  exact lt_of_lt_of_le hstrict half_sin_pi_div_seven_le_diskHeilbronnNumber_eight

end TruthMines.HeilbronnTriangle
