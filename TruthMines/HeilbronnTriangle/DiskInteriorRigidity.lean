import TruthMines.HeilbronnTriangle.AlternatingTriangles
import TruthMines.HeilbronnTriangle.UnitDiskExactValues

/-!
# Rigidity of the alternating orientation in the unit disk

The orientation certificate in `experiments/heilbronn-disk-interior` reduces
the nonconvex seven-point problem at area ≥ 25/101 to the hypotheses of
`disk_alternating_bound`. At equality the two alternating triangles have
centroid zero and one is the quarter-turn of the other on the unit circle.
-/

set_option autoImplicit false

namespace TruthMines.HeilbronnTriangle

/-- Three times the radial deficit plus nine times the squared centroid distance. -/
noncomputable def triangleDeficit (a b c : Plane) : ℝ :=
  3*(3 - (‖a‖^2 + ‖b‖^2 + ‖c‖^2)) + ‖a+b+c‖^2

private theorem triangle_spread (a b c : Plane) :
    0 ≤ 9 - triangleDeficit a b c ∧
    48 * signedArea a b c ^ 2 ≤ (9 - triangleDeficit a b c)^2 := by
  let u (i : Fin 2) := a i - c i
  let v (i : Fin 2) := 2*b i - a i - c i
  let z (i : Fin 2) := a i + b i + c i
  let x := u 0 ^ 2 + u 1 ^ 2
  let y := v 0 ^ 2 + v 1 ^ 2
  have hid : x*y = 16*signedArea a b c ^ 2 + (u 0 * v 0 + u 1 * v 1)^2 := by
    unfold x y u v signedArea
    ring
  have hsum : 3*x+y+2*(z 0 ^ 2 + z 1 ^ 2) = 6*(‖a‖^2 + ‖b‖^2 + ‖c‖^2) := by
    simp only [plane_norm_sq, x, y, z, u, v]
    ring
  have ht : 2*(9 - triangleDeficit a b c) = 3*x+y := by
    unfold triangleDeficit
    rw [plane_norm_sq (a+b+c)]
    change 2*(9 - (3*(3 - (‖a‖^2 + ‖b‖^2 + ‖c‖^2)) + (z 0 ^ 2 + z 1 ^ 2))) = _
    linarith only [hsum]
  have h₀ : 0 ≤ 3*x+y := by unfold x y; positivity
  have hs : 192*signedArea a b c ^ 2 ≤ (3*x+y)^2 := by
    nlinarith only [hid, sq_nonneg (3*x-y), sq_nonneg (u 0 * v 0 + u 1 * v 1)]
  rw [← ht] at hs
  exact ⟨by linarith only [ht, h₀], by linarith only [hs]⟩

/-- A triangle of maximal area in the closed unit disk has centroid zero. -/
theorem disk_triangle_sq_bound {a b c : Plane}
    (ha : a ∈ unitDisk) (hb : b ∈ unitDisk) (hc : c ∈ unitDisk) :
    signedArea a b c ^ 2 ≤ 27/16 ∧
    (signedArea a b c ^ 2 = 27/16 → ∀ i, a i + b i + c i = 0) := by
  obtain ⟨h₀, hs⟩ := triangle_spread a b c
  have radial {v : Plane} (h : v ∈ unitDisk) : ‖v‖^2 ≤ 1 := by
    rw [plane_norm_sq]
    exact (mem_unitDisk_iff v).mp h
  have hd : ‖a+b+c‖^2 ≤ triangleDeficit a b c := by
    unfold triangleDeficit
    linarith only [radial ha, radial hb, radial hc]
  have ht : 9 - triangleDeficit a b c ≤ 9 := by linarith only [hd, sq_nonneg ‖a+b+c‖]
  refine ⟨by linarith only [hs.trans (pow_le_pow_left₀ h₀ ht 2)], ?_⟩
  intro heq
  have ht' : 9 ≤ 9 - triangleDeficit a b c := by
    by_contra! h
    linarith only [hs, heq, pow_lt_pow_left₀ h h₀ (by decide : 2 ≠ 0)]
  have hz : a+b+c = 0 := norm_eq_zero.mp (by nlinarith only [hd, ht'])
  intro i
  exact congrArg (fun v : Plane => v i) hz

/-- Stability in terms of the two centroids and all six radial deficits. -/
theorem alternating_triangle_deficit {a b c d e f : Plane} {m : ℝ}
    (h : 27 * m^2 ≤ signedArea a c e * signedArea b d f) :
    triangleDeficit a c e + triangleDeficit b d f ≤ 18 * (1 - 4*m) := by
  obtain ⟨hu, h₁⟩ := triangle_spread a c e
  obtain ⟨hv, h₂⟩ := triangle_spread b d f
  have hprod : 48 * (signedArea a c e * signedArea b d f) ≤
      (9 - triangleDeficit a c e) * (9 - triangleDeficit b d f) := by
    apply le_of_sq_le_sq _ (mul_nonneg hu hv)
    rw [mul_pow, mul_pow, mul_pow]
    have hm := mul_le_mul h₁ h₂ (by positivity) (sq_nonneg _)
    linarith only [hm]
  have hsum : 72*m ≤ (9 - triangleDeficit a c e) + (9 - triangleDeficit b d f) := by
    apply le_of_sq_le_sq _ (add_nonneg hu hv)
    nlinarith only [h, hprod,
      sq_nonneg ((9 - triangleDeficit a c e) - (9 - triangleDeficit b d f))]
  linarith only [hsum]

/-- An ordered pair of unit vectors at a positive right angle. -/
def UnitQuarterTurn (x y : Plane) : Prop :=
  ‖x‖ = 1 ∧ y 0 = -x 1 ∧ y 1 = x 0

private theorem disk_turn {x y : Plane} (hx : x ∈ unitDisk) (hy : y ∈ unitDisk) :
    cross2 x y ≤ 1 ∧ (cross2 x y = 1 → UnitQuarterTurn x y) := by
  have h := (mem_unitDisk_iff x).mp hx
  have g := (mem_unitDisk_iff y).mp hy
  unfold cross2
  have h₀ := sq_nonneg (y 0 + x 1)
  have h₁ := sq_nonneg (y 1 - x 0)
  refine ⟨by nlinarith, fun heq => ⟨?_, ?_, ?_⟩⟩
  · nlinarith [plane_norm_sq x, norm_nonneg x]
  · nlinarith
  · nlinarith

private theorem rigid_center {p a b c d e f : Plane}
    (ha : a ∈ unitDisk) (hb : b ∈ unitDisk) (hc : c ∈ unitDisk)
    (hd : d ∈ unitDisk) (he : e ∈ unitDisk) (hf : f ∈ unitDisk)
    (hace : ∀ i, a i + c i + e i = 0) (hbdf : ∀ i, b i + d i + f i = 0)
    (hne : signedArea b d f ^ 2 = 27/16)
    (hab : 1/4 ≤ signedArea p a b) (heb : 1/4 ≤ signedArea p e b)
    (hef : 1/4 ≤ signedArea p e f) (hcf : 1/4 ≤ signedArea p c f)
    (hcd : 1/4 ≤ signedArea p c d) (had : 1/4 ≤ signedArea p a d) :
    p = 0 ∧ UnitQuarterTurn b c ∧ UnitQuarterTurn d e ∧ UnitQuarterTurn f a := by
  let L (x y : Plane) := (2*x 1 + y 1)*p 0 - (2*x 0 + y 0)*p 1
  have pair {u v w x : Plane} (h : ∀ i, u i + v i + w i = 0)
      (hu : 1/4 ≤ signedArea p u x) (hw : 1/4 ≤ signedArea p w x) :
      1 + L x v ≤ cross2 x v := by
    have hid : 2*(signedArea p u x + signedArea p w x) = cross2 x v - L x v := by
      unfold signedArea cross2 L
      rw [show w 0 = -u 0 - v 0 by linarith only [h 0],
          show w 1 = -u 1 - v 1 by linarith only [h 1]]
      ring
    linarith only [hu, hw, hid]
  have ef (i) : e i = -a i - c i := by linarith only [hace i]
  have ff (i) : f i = -b i - d i := by linarith only [hbdf i]
  have hsum : L b c + L d e + L f a = 0 := by
    unfold L
    rw [ef 0, ef 1, ff 0, ff 1]
    ring
  have hbc := pair hace hab heb
  have hde := pair (v := e) (fun i => by linarith only [hace i]) hcd had
  have hfa := pair (v := a) (fun i => by linarith only [hace i]) hef hcf
  obtain ⟨bc, qbc⟩ := disk_turn hb hc
  obtain ⟨de, qde⟩ := disk_turn hd he
  obtain ⟨fa, qfa⟩ := disk_turn hf ha
  have lb : L b c = 0 := by linarith only [hsum, hbc, hde, hfa, bc, de, fa]
  have ld : L d e = 0 := by linarith only [hsum, hbc, hde, hfa, bc, de, fa]
  have tbc := qbc (by linarith only [hbc, lb, bc])
  have tde := qde (by linarith only [hde, ld, de])
  refine ⟨?_, tbc, tde, qfa (by linarith only [hfa, lb, ld, hsum, fa])⟩
  have hdeter : 5 * cross2 b d ≠ 0 := by
    have h : signedArea b d f = 3/2 * cross2 b d := by
      unfold cross2 signedArea
      rw [ff 0, ff 1]
      ring
    intro heq
    have : signedArea b d f = 0 := by linarith only [h, heq]
    rw [this] at hne
    norm_num at hne
  have hid (i : Fin 2) : 5 * cross2 b d * p i =
      (2*b i+c i)*L d e - (2*d i+e i)*L b c := by
    unfold L cross2
    fin_cases i <;> simp [tbc.2.1, tbc.2.2, tde.2.1, tde.2.2] <;> ring
  ext i
  simpa [hdeter, lb, ld] using hid i

/-- The area bound and the entire equality configuration for the alternating
case. The bounds on the fifteen incident triangles suffice. -/
theorem disk_alternating_bound {p a b c d e f : Plane} {m : ℝ} (hm : 0 < m)
    (ha : a ∈ unitDisk) (hb : b ∈ unitDisk) (hc : c ∈ unitDisk)
    (hd : d ∈ unitDisk) (he : e ∈ unitDisk) (hf : f ∈ unitDisk)
    (hab : m ≤ signedArea p a b) (heb : m ≤ signedArea p e b)
    (hef : m ≤ signedArea p e f) (hcf : m ≤ signedArea p c f)
    (hcd : m ≤ signedArea p c d) (had : m ≤ signedArea p a d)
    (hea : m ≤ signedArea p e a) (hfb : m ≤ signedArea p f b)
    (hce : m ≤ signedArea p c e) (hdf : m ≤ signedArea p d f)
    (hac : m ≤ signedArea p a c) (hbd : m ≤ signedArea p b d)
    (hfa : m ≤ signedArea p f a) (hbc : m ≤ signedArea p b c)
    (hde : m ≤ signedArea p d e) :
    m ≤ 1/4 ∧ (m = 1/4 →
      (∀ i, a i + c i + e i = 0) ∧ (∀ i, b i + d i + f i = 0) ∧
      p = 0 ∧ UnitQuarterTurn b c ∧ UnitQuarterTurn d e ∧ UnitQuarterTurn f a) := by
  have h := alternating_triangle_product p a b c d e f hm hab heb hef hcf hcd had
    hea hfb hce hdf hac hbd hfa hbc hde
  obtain ⟨hu, eu⟩ := disk_triangle_sq_bound ha hc he
  obtain ⟨hv, ev⟩ := disk_triangle_sq_bound hb hd hf
  have hsum : 54*m^2 ≤ signedArea a c e ^ 2 + signedArea b d f ^ 2 := by
    nlinarith only [h, sq_nonneg (signedArea a c e - signedArea b d f)]
  refine ⟨by nlinarith only [hsum, hu, hv], ?_⟩
  rintro rfl
  have u := eu (by linarith only [hsum, hu, hv])
  have v : signedArea b d f ^ 2 = 27/16 := by linarith only [hsum, hu, hv]
  exact ⟨u, ev v, rigid_center ha hb hc hd he hf u (ev v) v hab heb hef hcf hcd had⟩

/-- Two inscribed equilateral triangles differing by 30 degrees, plus the center. -/
noncomputable def centeredTrianglePair : Fin 7 → Plane :=
  ![mkPlane 1 0, mkPlane (Real.sqrt 3 / 2) (1/2), mkPlane (-1/2) (Real.sqrt 3 / 2),
    mkPlane (-Real.sqrt 3 / 2) (1/2), mkPlane (-1/2) (-Real.sqrt 3 / 2),
    mkPlane 0 (-1), mkPlane 0 0]

/-- Aligning the first hull vertex with the horizontal axis takes the rigid
configuration to the listed witness. The sign of [pac] fixes the orientation. -/
theorem centeredTrianglePair_unique {p a b c d e f : Plane}
    (hace : ∀ i, a i + c i + e i = 0) (hp : p = 0)
    (hbc : UnitQuarterTurn b c) (hde : UnitQuarterTurn d e) (hfa : UnitQuarterTurn f a)
    (hac : 0 < signedArea p a c) :
    ∃ R : Plane → Plane, Isometry R ∧ Function.Surjective R ∧ R 0 = 0 ∧
      ∀ i : Fin 7, R (![a,b,c,d,e,f,p] i) = centeredTrianglePair i := by
  subst p
  rw [signedArea_zero_eq_cross2] at hac
  have unit {u v : Plane} (h : UnitQuarterTurn u v) : ‖v‖^2 = 1 := by
    rw [plane_norm_sq, h.2.1, h.2.2, neg_sq, add_comm, ← plane_norm_sq, h.1, one_pow]
  have ha := unit hfa
  have hc := unit hbc
  have he := unit hde
  have he' (i) : e i = -a i - c i := by linarith only [hace i]
  have dot : dot2 a c = -1/2 := by
    rw [plane_norm_sq] at ha hc he
    rw [he' 0, he' 1] at he
    unfold dot2
    nlinarith only [ha, hc, he]
  have det : cross2 a c = Real.sqrt 3/2 := by
    have h := dot2_sq_add_cross2_sq a c
    rw [dot, ha, hc] at h
    apply (sq_eq_sq₀ (by linarith only [hac]) (by positivity)).mp
    linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  let R (x : Plane) := mkPlane (dot2 a x) (cross2 a x)
  have iso : Isometry R := by
    apply Isometry.of_dist_eq
    intro x y
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : R x - R y = R (x-y) := by
      ext i
      fin_cases i <;> simp [R, dot2, cross2] <;> ring
    rw [hsub]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [plane_norm_sq (R _)]
    change dot2 a (x-y)^2 + cross2 a (x-y)^2 = _
    rw [dot2_sq_add_cross2_sq, ha, one_mul]
  have surj : Function.Surjective R := by
    intro y
    refine ⟨mkPlane (a 0 * y 0 - a 1 * y 1) (a 1 * y 0 + a 0 * y 1), ?_⟩
    rw [plane_norm_sq] at ha
    ext i
    fin_cases i <;> simp [R, dot2, cross2] <;>
      linarith only [congrArg (· * y 0) ha, congrArg (· * y 1) ha]
  have zero : R 0 = 0 := by ext i; fin_cases i <;> simp [R, dot2, cross2]
  have aa : dot2 a a = 1 := by
    rw [plane_norm_sq] at ha
    simpa only [dot2, sq] using ha
  have ax : cross2 a a = 0 := by unfold cross2; ring
  have ae : dot2 a e = -1/2 ∧ cross2 a e = -Real.sqrt 3/2 := by
    simp only [dot2, cross2] at aa ax dot det ⊢
    rw [he' 0, he' 1]
    constructor <;> linarith only [aa, ax, dot, det]
  have turn {u v : Plane} (h : UnitQuarterTurn u v) :
      dot2 a u = cross2 a v ∧ cross2 a u = -dot2 a v := by
    unfold dot2 cross2
    rw [h.2.1, h.2.2]
    constructor <;> ring
  refine ⟨R, iso, surj, zero, ?_⟩
  intro i
  fin_cases i <;>
    norm_num [centeredTrianglePair, R, (turn hbc).1, (turn hbc).2, (turn hde).1, (turn hde).2,
      (turn hfa).1, (turn hfa).2, aa, ax, dot, det, ae.1, ae.2]
  all_goals apply congrArg₂ mkPlane <;> simp [dot2, cross2]

theorem centeredTrianglePair_mem (i : Fin 7) : centeredTrianglePair i ∈ unitDisk := by
  rw [mem_unitDisk_iff]
  fin_cases i <;> norm_num [centeredTrianglePair] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- The last point is the centroid of the triangle at 0, 2, 4. -/
theorem centeredTrianglePair_centroid :
    centeredTrianglePair 0 + centeredTrianglePair 2 + centeredTrianglePair 4 =
      (3 : ℝ) • centeredTrianglePair 6 := by
  ext i
  fin_cases i <;> norm_num [centeredTrianglePair]
  ring

set_option maxHeartbeats 1600000 in
/-- Check attainment over all 35 triples, including the 20 outer triples. -/
theorem centeredTrianglePair_minimum :
    Function.Injective centeredTrianglePair ∧
    IsLeast (triangleAreas (Finset.univ.image centeredTrianglePair)) (1/4) := by
  suffices lower : ∀ i j k, i < j → j < k →
      1/4 ≤ triangleArea (centeredTrianglePair i) (centeredTrianglePair j)
        (centeredTrianglePair k) by
    have h := realizes_disk_minimum_of_ordered_triples (by decide : 2 < 7)
      centeredTrianglePair centeredTrianglePair_mem (by norm_num : (0 : ℝ) < 1/4)
      lower ⟨0, 1, 6, by decide, by decide, by
        norm_num [triangleArea_eq_abs_signedArea, signedArea, centeredTrianglePair]⟩
    exact ⟨h.1, h.2.1⟩
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hlo : (17 : ℝ)/10 < Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
  have hhi : Real.sqrt 3 < 7/4 := by nlinarith
  intro i j k hij hjk
  rw [triangleArea_eq_abs_signedArea, le_abs]
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals fin_cases k <;> try contradiction
  all_goals norm_num [signedArea, centeredTrianglePair]
  all_goals first | left; linarith only [hsq, hlo, hhi] | right; linarith only [hsq, hlo, hhi]

/-- There is a strict gap between the alternating bound and the convex optimum. -/
theorem quarter_lt_diskConvexPositionValue_seven : 1/4 < diskConvexPositionValue 7 := by
  have sine {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y ≤ Real.pi / 2) :
      x - x^3 / 6 < Real.sin y :=
    (Real.sin_gt_sub_cube hx).trans (Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos], by linarith⟩ ⟨by linarith [Real.pi_pos], hy⟩ hxy)
  have h₁ := sine (by norm_num : (0 : ℝ) < 3/7)
    (show (3 : ℝ)/7 < Real.pi/7 by linarith [three_lt_pi]) (by linarith [Real.pi_pos])
  have h₂ := sine (by norm_num : (0 : ℝ) < 6/7)
    (show (6 : ℝ)/7 < 2*Real.pi/7 by linarith [three_lt_pi]) (by linarith [Real.pi_pos])
  unfold diskConvexPositionValue
  push_cast
  have hp : 0 < Real.sin (2*Real.pi/7) := by linarith
  exact lt_of_lt_of_le (by norm_num : (1 : ℝ)/4 <
      2 * (6/7 - (6/7)^3/6) * (3/7 - (3/7)^3/6)^2)
    (mul_le_mul (by linarith) (pow_le_pow_left₀ (by norm_num) h₁.le 2)
      (sq_nonneg _) (by positivity))

end TruthMines.HeilbronnTriangle
