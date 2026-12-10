import TruthMines.BorsukLowDimension.ThreeContactAdaptiveFrames

/-!
# Fifty-five-vertex rational polytope refuting the twenty-seven-frame Weierstrass reduction

In scaled frame coordinates `(a, b, c, e) = (2√3 x₀, 2 x₁, 2√3 x₂, 2 x₃)`, every
rational slope parameter `t ∈ ℚ` defines a pure-rational Weierstrass point
`(C(t), σ(t)) = ((3 - t²) / (3 + t²), 6 t / (3 + t²))` on the trigonometric
ellipse `C² + σ² / 3 = 1` via the angle `weierstrassAngle t = 2 * arctan (t / √3)`.
The nine-slope grid `t ∈ {0, ±5/8, ±13/9, ±3, ±10}` produces twenty-seven
pure-rational adaptive frames (`Fin 3 × Fin 9`) with roughly `40°` angular
spacing in the second coordinate plane, proposed as a finite-frame proof target
for `ThreeContactAdaptiveFrames.Statement`.

This module constructs an exact-rational fifty-five-vertex polytope
`blockerBody` in `H₃(1/3)` (three equilateral contacts plus twenty-six exact
unit chords obtained by rational stereographic projection onto
`Δa² + Δc² + 3 Δb² + 3 Δe² = 12`) and verifies via pure kernel `decide`
(`checkWeierstrassBlocker_holds`) that every one of the twenty-seven
Weierstrass frames has a unit chord of `blockerBody` contained in a single
closed cell (using narrow cell-`3` windows at `(0, 5/8)`, `(1, 10)`, and
`(2, -13/9)` together with dedicated cell-`0` and cell-`1` chords on the
remaining twenty-four frames). Thus `¬ WeierstrassNineStatement` holds
unconditionally.
-/

set_option autoImplicit false

namespace TruthMines.BorsukLowDimension.WeierstrassNineFrameBlocker

open Set
open ThreeContactAdaptiveFrames
open DoubleTriangleSectors (contact)
open TruthMines.RadoBallCovering (mk4 mk4_0 mk4_1 mk4_2 mk4_3 norm_sq_eq_four)

private abbrev E := EuclideanSpace ℝ (Fin 4)

noncomputable section

private lemma root_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private lemma root_ne_zero : Real.sqrt 3 ≠ 0 :=
  ne_of_gt (Real.sqrt_pos.mpr (by norm_num))

/-- Second-plane angle realizing the rational Weierstrass parameterization
`cos θ = (3 - t²) / (3 + t²)` and `√3 sin θ = 6 t / (3 + t²)`. -/
def weierstrassAngle (t : ℝ) : ℝ :=
  2 * Real.arctan (t / Real.sqrt 3)

/-- Exact cosine formula for `weierstrassAngle`. -/
theorem cos_weierstrassAngle (t : ℝ) :
    Real.cos (weierstrassAngle t) = (3 - t ^ 2) / (3 + t ^ 2) := by
  unfold weierstrassAngle
  rw [Real.cos_two_mul, Real.cos_arctan]
  have hpos : 0 ≤ 1 + (t / Real.sqrt 3) ^ 2 := by positivity
  have hsq : Real.sqrt (1 + (t / Real.sqrt 3) ^ 2) ^ 2 = (3 + t ^ 2) / 3 := by
    rw [Real.sq_sqrt hpos, div_pow, root_sq]
    ring
  have hden : (3 : ℝ) + t ^ 2 ≠ 0 := by positivity
  rw [div_pow, one_pow, hsq]
  field_simp [hden]
  ring

/-- Exact scaled sine formula for `weierstrassAngle`. -/
theorem sqrt_three_mul_sin_weierstrassAngle (t : ℝ) :
    Real.sqrt 3 * Real.sin (weierstrassAngle t) = 6 * t / (3 + t ^ 2) := by
  unfold weierstrassAngle
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have hpos : 0 ≤ 1 + (t / Real.sqrt 3) ^ 2 := by positivity
  have hsq : Real.sqrt (1 + (t / Real.sqrt 3) ^ 2) *
      Real.sqrt (1 + (t / Real.sqrt 3) ^ 2) = (3 + t ^ 2) / 3 := by
    rw [← sq, Real.sq_sqrt hpos, div_pow, root_sq]
    ring
  have hden : (3 : ℝ) + t ^ 2 ≠ 0 := by positivity
  have hr : Real.sqrt 3 ≠ 0 := root_ne_zero
  calc
    Real.sqrt 3 * (2 * (t / Real.sqrt 3 / Real.sqrt (1 + (t / Real.sqrt 3) ^ 2)) *
        (1 / Real.sqrt (1 + (t / Real.sqrt 3) ^ 2)))
      = (2 * (Real.sqrt 3 * (t / Real.sqrt 3))) /
          (Real.sqrt (1 + (t / Real.sqrt 3) ^ 2) *
            Real.sqrt (1 + (t / Real.sqrt 3) ^ 2)) := by ring
    _ = (2 * t) / ((3 + t ^ 2) / 3) := by
        rw [mul_div_cancel₀ t hr, hsq]
    _ = 6 * t / (3 + t ^ 2) := by
        field_simp [hden]
        ring

/-- The nine rational Weierstrass slopes `{0, ±5/8, ±13/9, ±3, ±10}`. -/
def weierstrassSlopeGrid : Fin 9 → ℝ :=
  ![0, (5 : ℝ) / 8, (-5 : ℝ) / 8, (13 : ℝ) / 9, (-13 : ℝ) / 9, 3, -3, 10, -10]

/-- Twenty-seven-frame pure-rational Weierstrass restriction of
`ThreeContactAdaptiveFrames.Statement`. Refuted below (`weierstrass_nine_false`). -/
def WeierstrassNineStatement : Prop :=
  ∀ K : Set E, Admissible K →
    ∃ (k : Fin 3) (m : Fin 9), FrameSplits K k (weierstrassAngle (weierstrassSlopeGrid m))

/-- The full three-contact statement is weaker than the twenty-seven-frame Weierstrass statement. -/
theorem statement_of_weierstrass_nine (h : WeierstrassNineStatement) : Statement := by
  intro K hK
  obtain ⟨k, m, hm⟩ := h K hK
  exact ⟨k, weierstrassAngle (weierstrassSlopeGrid m), hm⟩

end

/-! ## Pure-integer certificate data and kernel checker -/

private structure ScaledVertexRat where
  na : ℤ
  nb : ℤ
  nc : ℤ
  ne : ℤ
  den : ℤ

private def quadFormCheck (v : ScaledVertexRat) : Bool :=
  decide (0 < v.den) &&
  decide (v.na ^ 2 + v.nc ^ 2 + 3 * v.nb ^ 2 + 3 * v.ne ^ 2 ≤ 4 * v.den ^ 2)

private def quadDiffScaled (u v : ScaledVertexRat) : ℤ :=
  (u.na * v.den - v.na * u.den) ^ 2 + (u.nc * v.den - v.nc * u.den) ^ 2 +
    3 * (u.nb * v.den - v.nb * u.den) ^ 2 + 3 * (u.ne * v.den - v.ne * u.den) ^ 2

private def pairBoundCheck (u v : ScaledVertexRat) : Bool :=
  decide (quadDiffScaled u v ≤ 12 * (u.den * v.den) ^ 2)

private def allPairsCheck : List ScaledVertexRat → Bool
  | [] => true
  | u :: rest => rest.all (pairBoundCheck u) && allPairsCheck rest

private def planeOneDoubled (k : Fin 3) (v : ScaledVertexRat) : ℤ × ℤ :=
  match k.val with
  | 0 => (2 * v.na, 2 * v.nb)
  | 1 => (-v.na + 3 * v.nb, -v.na - v.nb)
  | _ => (-v.na - 3 * v.nb, v.na - v.nb)

private def slopePairZ : Fin 9 → ℤ × ℤ := ![
  (.ofNat 0, .ofNat 1),
  (.ofNat 5, .ofNat 8),
  (.negSucc 4, .ofNat 8),
  (.ofNat 13, .ofNat 9),
  (.negSucc 12, .ofNat 9),
  (.ofNat 3, .ofNat 1),
  (.negSucc 2, .ofNat 1),
  (.ofNat 10, .ofNat 1),
  (.negSucc 9, .ofNat 1)]

private def scoreScaledInt (k : Fin 3) (m : Fin 9) (v : ScaledVertexRat) (j : Fin 5) : ℤ :=
  let (p, q) := slopePairZ m
  let wDen : ℤ := 3 * q ^ 2 + p ^ 2
  let cNum : ℤ := 3 * q ^ 2 - p ^ 2
  let sNum : ℤ := 6 * p * q
  let sThird : ℤ := 2 * p * q
  let (a2, b2) := planeOneDoubled k v
  let y2Scaled : ℤ := cNum * v.nc + sNum * v.ne
  let y3Scaled : ℤ := -sThird * v.nc + cNum * v.ne
  match j.val with
  | 0 => -10 * wDen * a2 + 20 * wDen * b2 + 10 * y2Scaled
  | 1 => -10 * wDen * a2 - 20 * wDen * b2 + 10 * y2Scaled
  | 2 => 5 * wDen * a2 - 20 * y2Scaled + 40 * y3Scaled
  | 3 => 5 * wDen * a2 - 20 * y2Scaled - 40 * y3Scaled
  | _ => 10 * wDen * a2 + 20 * y2Scaled - 3 * wDen * v.den

private def blockerVertices : Fin 55 → ScaledVertexRat := ![
  ⟨.ofNat 2, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1⟩,
  ⟨.negSucc 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 1⟩,
  ⟨.negSucc 0, .negSucc 0, .ofNat 0, .ofNat 0, .ofNat 1⟩,
  ⟨.negSucc 12950196057, .negSucc 789543632, .ofNat 51063842506, .negSucc 47014425235, .ofNat 52589314000⟩,
  ⟨.negSucc 39217273038, .ofNat 11092786, .ofNat 48161557568, .negSucc 25500944715, .ofNat 38507062000⟩,
  ⟨.negSucc 102600758660, .negSucc 3602413654, .ofNat 281268020155, .negSucc 206871165380, .ofNat 245315486000⟩,
  ⟨.ofNat 119775649602, .ofNat 151137805186, .ofNat 338353237951, .ofNat 64270948981, .ofNat 248872126000⟩,
  ⟨.negSucc 92635462364, .negSucc 3887611922, .ofNat 291301351569, .negSucc 223416402805, .ofNat 261858478000⟩,
  ⟨.negSucc 39952733775, .ofNat 35198544526, .ofNat 70079119346, .negSucc 3377144648, .ofNat 50976602000⟩,
  ⟨.negSucc 10446304503, .negSucc 29425051023, .ofNat 167556532313, .negSucc 185405048722, .ofNat 193527146000⟩,
  ⟨.negSucc 194643728399, .ofNat 130778983278, .ofNat 337179658455, .negSucc 69507896234, .ofNat 242394214000⟩,
  ⟨.negSucc 1465264482, .ofNat 1627829240, .ofNat 2990407951, .ofNat 80836570, .ofNat 2184553000⟩,
  ⟨.ofNat 58854943660, .ofNat 10127096041, .ofNat 237217630702, .ofNat 215006109155, .ofNat 236382334000⟩,
  ⟨.ofNat 10390632926, .negSucc 8836386846, .ofNat 38806582450, .ofNat 51063415624, .ofNat 52212538000⟩,
  ⟨.negSucc 35751886118, .negSucc 35448628248, .negSucc 33579841708, .ofNat 33384846839, .ofNat 48823322000⟩,
  ⟨.ofNat 43478308983, .negSucc 37690269491, .ofNat 142845870204, .ofNat 196130582538, .ofNat 198798698000⟩,
  ⟨.negSucc 18711195117, .negSucc 32236380683, .negSucc 11980282544, .ofNat 39999706393, .ofNat 47488102000⟩,
  ⟨.ofNat 3842162019, .negSucc 3067625141, .ofNat 22827426981, .ofNat 24965763436, .ofNat 26729642000⟩,
  ⟨.negSucc 15380257720, .negSucc 18927294500, .negSucc 13875976155, .ofNat 18522376774, .ofNat 25285654000⟩,
  ⟨.ofNat 34041043316, .negSucc 34042416332, .ofNat 23311595385, .ofNat 64103548901, .ofNat 66843418000⟩,
  ⟨.negSucc 271905158852, .negSucc 14798294241, .negSucc 251034749000, .ofNat 129585234290, .ofNat 235824262000⟩,
  ⟨.ofNat 56369798101, .ofNat 2531480366, .negSucc 32458673777, .negSucc 25213853373, .ofNat 39425626000⟩,
  ⟨.ofNat 239451663544, .ofNat 26233828291, .negSucc 224826993957, .negSucc 107745542303, .ofNat 197531234000⟩,
  ⟨.ofNat 39286994255, .negSucc 31925132570, .negSucc 16130905544, .negSucc 47367226793, .ofNat 58549862000⟩,
  ⟨.ofNat 30575557852, .negSucc 450188902, .negSucc 13828130923, .negSucc 14590527498, .ofNat 21025702000⟩,
  ⟨.ofNat 10660754362, .ofNat 10666497910, .negSucc 33755641104, .negSucc 6390087560, .ofNat 20933494000⟩,
  ⟨.negSucc 11615892679, .ofNat 6335132836, .negSucc 114995046198, .ofNat 2884560448, .ofNat 61378298000⟩,
  ⟨.ofNat 4793207066, .ofNat 5495828650, .negSucc 44088273238, .negSucc 3735908423, .ofNat 23910686000⟩,
  ⟨.ofNat 2134295386, .ofNat 2487539007, .negSucc 22044279398, .negSucc 1852541271, .ofNat 11990078000⟩,
  ⟨.negSucc 28805719257, .negSucc 39651638832, .negSucc 26977936693, .ofNat 39231206764, .ofNat 52589314000⟩,
  ⟨.ofNat 75067347761, .ofNat 219949586, .negSucc 12427004031, .negSucc 6690959115, .ofNat 38507062000⟩,
  ⟨.negSucc 198401342660, .negSucc 139907145654, .negSucc 260416203844, .ofNat 141371930619, .ofNat 245315486000⟩,
  ⟨.negSucc 255659830397, .ofNat 3660657186, .negSucc 393851722048, .ofNat 81816988981, .ofNat 248872126000⟩,
  ⟨.negSucc 178388062364, .negSucc 194339255922, .negSucc 167966008430, .ofNat 183090197194, .ofNat 261858478000⟩,
  ⟨.negSucc 9800429775, .ofNat 1810468526, .negSucc 93222496653, .ofNat 5976951351, .ofNat 50976602000⟩,
  ⟨.negSucc 192370144503, .negSucc 26310767023, .negSucc 287349835686, .ofNat 78771591277, .ofNat 193527146000⟩,
  ⟨.negSucc 96229328399, .ofNat 3507411278, .negSucc 442621141544, .ofNat 44056503765, .ofNat 242394214000⟩,
  ⟨.negSucc 767348682, .ofNat 32431040, .negSucc 4008409648, .ofNat 312382970, .ofNat 2184553000⟩,
  ⟨.ofNat 172799743660, .negSucc 99243235958, .ofNat 24221230702, .negSucc 223279490844, .ofNat 236382334000⟩,
  ⟨.ofNat 75968904926, .ofNat 325743153, .negSucc 36195955549, .negSucc 35608504375, .ofNat 52212538000⟩,
  ⟨.ofNat 7483182681, .negSucc 8931771448, .ofNat 35093364691, .negSucc 48080666760, .ofNat 48823322000⟩,
  ⟨.ofNat 248159380983, .negSucc 23539729491, .negSucc 64121585795, .negSucc 163925193461, .ofNat 198798698000⟩,
  ⟨.ofNat 8358788882, .negSucc 9743101483, .ofNat 31212963855, .negSucc 47455338406, .ofNat 47488102000⟩,
  ⟨.ofNat 37294757019, .ofNat 3014165858, .negSucc 23869883018, .negSucc 16519196563, .ofNat 26729642000⟩,
  ⟨.ofNat 2155860679, .negSucc 2894224900, .ofNat 18225108644, .negSucc 24540362425, .ofNat 25285654000⟩,
  ⟨.negSucc 65858510283, .ofNat 64990918867, .ofNat 27823619385, .negSucc 4679750298, .ofNat 66843418000⟩,
  ⟨.ofNat 115553673147, .negSucc 122451426241, .ofNat 69214242999, .negSucc 226273181709, .ofNat 235824262000⟩,
  ⟨.ofNat 5804414101, .ofNat 4643983566, .ofNat 44049807822, .ofNat 33177829826, .ofNat 39425626000⟩,
  ⟨.ofNat 43413063544, .ofNat 37568760291, .ofNat 229962806042, .ofNat 164634537696, .ofNat 197531234000⟩,
  ⟨.ofNat 31265589455, .ofNat 29524588229, .ofNat 74973516855, .ofNat 37179550806, .ofNat 58549862000⟩,
  ⟨.ofNat 4158901852, .ofNat 3540967097, .ofNat 23836365076, .ofNat 17765408501, .ofNat 21025702000⟩,
  ⟨.negSucc 20164560637, .negSucc 20505240089, .negSucc 2145301104, .ofNat 5071277439, .ofNat 20933494000⟩,
  ⟨.negSucc 8025162679, .ofNat 40557886836, .ofNat 87313433801, .ofNat 18720600448, .ofNat 61378298000⟩,
  ⟨.negSucc 17657156133, .ofNat 17219323050, .ofNat 32778518761, .negSucc 281086823, .ofNat 23910686000⟩,
  ⟨.negSucc 2446037413, .ofNat 8459402207, .ofNat 16756655001, .ofNat 3675033128, .ofNat 11990078000⟩]

private def blockerVertexList : List ScaledVertexRat :=
  (List.finRange 55).map blockerVertices

private def frameChordCellWitness : Fin 3 → Fin 9 → Fin 55 × Fin 55 × Fin 5 := ![
  ![(3, 29, 1), (4, 30, 3), (5, 31, 1), (6, 32, 0), (7, 33, 1), (8, 34, 0), (9, 35, 1), (10, 36, 0), (11, 37, 0)],
  ![(12, 38, 1), (13, 39, 1), (14, 40, 0), (15, 41, 1), (16, 42, 0), (17, 43, 1), (18, 44, 0), (19, 45, 3), (20, 46, 0)],
  ![(21, 47, 0), (22, 48, 0), (23, 49, 0), (24, 50, 0), (25, 51, 3), (26, 52, 1), (27, 53, 1), (27, 53, 1), (28, 54, 1)]]

private def checkContactVertex (i : Fin 3) : Bool :=
  let v := blockerVertices ⟨i.val, by omega⟩
  match i.val with
  | 0 => decide (v.na = 2 * v.den ∧ v.nb = 0 ∧ v.nc = 0 ∧ v.ne = 0)
  | 1 => decide (v.na = -v.den ∧ v.nb = v.den ∧ v.nc = 0 ∧ v.ne = 0)
  | _ => decide (v.na = -v.den ∧ v.nb = -v.den ∧ v.nc = 0 ∧ v.ne = 0)

private def checkWeierstrassBlocker : Bool :=
  (List.finRange 3).all checkContactVertex &&
  blockerVertexList.all quadFormCheck &&
  allPairsCheck blockerVertexList &&
  (List.finRange 3).all (fun k =>
    (List.finRange 9).all (fun m =>
      let w := frameChordCellWitness k m
      let u := blockerVertices w.1
      let v := blockerVertices w.2.1
      decide (quadDiffScaled u v = 12 * (u.den * v.den) ^ 2) &&
      (List.finRange 5).all (fun l =>
        decide (scoreScaledInt k m u l ≤ scoreScaledInt k m u w.2.2) &&
        decide (scoreScaledInt k m v l ≤ scoreScaledInt k m v w.2.2))))

private theorem checkWeierstrassBlocker_holds : checkWeierstrassBlocker = true := by
  decide

/-! ## Geometric realization in `EuclideanSpace ℝ (Fin 4)` -/

noncomputable section

private def scaledPoint (a b c e : ℝ) : E :=
  mk4 (a * Real.sqrt 3 / 6) (b / 2) (c * Real.sqrt 3 / 6) (e / 2)

private def vertexToPoint (v : ScaledVertexRat) : E :=
  scaledPoint ((v.na : ℝ) / v.den) ((v.nb : ℝ) / v.den)
    ((v.nc : ℝ) / v.den) ((v.ne : ℝ) / v.den)

/-- The fifty-five-vertex blocking polytope in `H₃(1/3)`. -/
def blockerBody : Set E :=
  convexHull ℝ (Set.range fun i : Fin 55 => vertexToPoint (blockerVertices i))

private lemma dist_scaledPoint_sq (a b c e a' b' c' e' : ℝ) :
    dist (scaledPoint a b c e) (scaledPoint a' b' c' e') ^ 2 =
      ((a - a') ^ 2 + (c - c') ^ 2 + 3 * (b - b') ^ 2 + 3 * (e - e') ^ 2) / 12 := by
  rw [dist_eq_norm_sub, norm_sq_eq_four]
  simp only [scaledPoint, PiLp.sub_apply, mk4_0, mk4_1, mk4_2, mk4_3]
  linear_combination ((a - a') ^ 2 + (c - c') ^ 2) / 36 * root_sq

private lemma norm_scaledPoint_sq (a b c e : ℝ) :
    ‖scaledPoint a b c e‖ ^ 2 = (a ^ 2 + c ^ 2 + 3 * b ^ 2 + 3 * e ^ 2) / 12 := by
  rw [norm_sq_eq_four]
  simp only [scaledPoint, mk4_0, mk4_1, mk4_2, mk4_3]
  linear_combination (a ^ 2 + c ^ 2) / 36 * root_sq

private lemma vertex_den_pos (i : Fin 55) : 0 < (blockerVertices i).den := by
  have h := checkWeierstrassBlocker_holds
  unfold checkWeierstrassBlocker blockerVertexList at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_map] at h
  have hi := h.1.1.2 (blockerVertices i) ⟨i, List.mem_finRange i, rfl⟩
  unfold quadFormCheck at hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
  exact hi.1

private lemma vertex_norm_sq_le (i : Fin 55) :
    ‖vertexToPoint (blockerVertices i)‖ ^ 2 ≤ 1 / 3 := by
  have h := checkWeierstrassBlocker_holds
  unfold checkWeierstrassBlocker blockerVertexList at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_map] at h
  have hi := h.1.1.2 (blockerVertices i) ⟨i, List.mem_finRange i, rfl⟩
  unfold quadFormCheck at hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
  have hden : (0 : ℝ) < ((blockerVertices i).den : ℝ) := Int.cast_pos.mpr hi.1
  have hq : (((blockerVertices i).na : ℝ) ^ 2 + ((blockerVertices i).nc : ℝ) ^ 2 +
      3 * ((blockerVertices i).nb : ℝ) ^ 2 + 3 * ((blockerVertices i).ne : ℝ) ^ 2) ≤
      4 * ((blockerVertices i).den : ℝ) ^ 2 := by
    exact_mod_cast hi.2
  rw [vertexToPoint, norm_scaledPoint_sq]
  have hden2 : (0 : ℝ) < ((blockerVertices i).den : ℝ) ^ 2 := sq_pos_of_pos hden
  rw [div_pow, div_pow, div_pow, div_pow]
  have hsum : (((blockerVertices i).na : ℝ) ^ 2 / ((blockerVertices i).den : ℝ) ^ 2 +
      ((blockerVertices i).nc : ℝ) ^ 2 / ((blockerVertices i).den : ℝ) ^ 2 +
      3 * (((blockerVertices i).nb : ℝ) ^ 2 / ((blockerVertices i).den : ℝ) ^ 2) +
      3 * (((blockerVertices i).ne : ℝ) ^ 2 / ((blockerVertices i).den : ℝ) ^ 2)) / 12 =
      (((blockerVertices i).na : ℝ) ^ 2 + ((blockerVertices i).nc : ℝ) ^ 2 +
        3 * ((blockerVertices i).nb : ℝ) ^ 2 + 3 * ((blockerVertices i).ne : ℝ) ^ 2) /
        (12 * ((blockerVertices i).den : ℝ) ^ 2) := by
    field_simp [ne_of_gt hden]
  rw [hsum, div_le_iff₀ (by positivity)]
  linarith

private lemma allPairsCheck_mem :
    ∀ {L : List ScaledVertexRat}, allPairsCheck L = true →
      ∀ {n m : ℕ} (hn : n < L.length) (hm : m < L.length), n < m →
        pairBoundCheck (L[n]) (L[m]) = true
  | [], _, _, _, hn, _, _ => by simp at hn
  | u :: rest, h, 0, m + 1, _, hm, _ => by
    simp only [allPairsCheck, Bool.and_eq_true, List.all_eq_true] at h
    have hm' : m < rest.length := Nat.lt_of_succ_lt_succ hm
    exact h.1 rest[m] (List.getElem_mem hm')
  | u :: rest, h, n + 1, m + 1, hn, hm, hlt => by
    simp only [allPairsCheck, Bool.and_eq_true] at h
    exact allPairsCheck_mem h.2 (Nat.lt_of_succ_lt_succ hn)
      (Nat.lt_of_succ_lt_succ hm) (Nat.lt_of_succ_lt_succ hlt)

private lemma vertex_quadDiff_eq {u v : ScaledVertexRat}
    (hu : (u.den : ℝ) ≠ 0) (hv : (v.den : ℝ) ≠ 0) :
    dist (vertexToPoint u) (vertexToPoint v) ^ 2 * (12 * ((u.den : ℝ) * (v.den : ℝ)) ^ 2) =
      (quadDiffScaled u v : ℝ) := by
  rw [vertexToPoint, vertexToPoint, dist_scaledPoint_sq]
  unfold quadDiffScaled
  push_cast
  field_simp [hu, hv]

private lemma vertex_dist_le_one (i j : Fin 55) :
    dist (vertexToPoint (blockerVertices i)) (vertexToPoint (blockerVertices j)) ≤ 1 := by
  rcases lt_trichotomy i.val j.val with hlt | heq | hgt
  · have h := checkWeierstrassBlocker_holds
    unfold checkWeierstrassBlocker at h
    simp only [Bool.and_eq_true] at h
    have hlen : blockerVertexList.length = 55 := by
      simp [blockerVertexList]
    have hp := allPairsCheck_mem h.1.2 (n := i.val) (m := j.val)
      (by rw [hlen]; exact i.isLt) (by rw [hlen]; exact j.isLt) hlt
    have hget_i : blockerVertexList[i.val]'(by rw [hlen]; exact i.isLt) = blockerVertices i := by
      simp [blockerVertexList]
    have hget_j : blockerVertexList[j.val]'(by rw [hlen]; exact j.isLt) = blockerVertices j := by
      simp [blockerVertexList]
    rw [hget_i, hget_j] at hp
    unfold pairBoundCheck at hp
    rw [decide_eq_true_eq] at hp
    have hq : (quadDiffScaled (blockerVertices i) (blockerVertices j) : ℝ) ≤
        12 * (((blockerVertices i).den : ℝ) * ((blockerVertices j).den : ℝ)) ^ 2 := by
      exact_mod_cast hp
    have hdi : (0 : ℝ) < ((blockerVertices i).den : ℝ) := Int.cast_pos.mpr (vertex_den_pos i)
    have hdj : (0 : ℝ) < ((blockerVertices j).den : ℝ) := Int.cast_pos.mpr (vertex_den_pos j)
    have hprod : (0 : ℝ) < 12 * (((blockerVertices i).den : ℝ) * ((blockerVertices j).den : ℝ)) ^ 2 := by
      positivity
    have heq2 := vertex_quadDiff_eq (u := blockerVertices i) (v := blockerVertices j)
      (ne_of_gt hdi) (ne_of_gt hdj)
    have hd2 : dist (vertexToPoint (blockerVertices i)) (vertexToPoint (blockerVertices j)) ^ 2 ≤ 1 := by
      nlinarith
    nlinarith [dist_nonneg (x := vertexToPoint (blockerVertices i))
      (y := vertexToPoint (blockerVertices j))]
  · have hij : i = j := Fin.ext heq
    subst hij
    simp
  · rw [dist_comm]
    -- symmetric case j.val < i.val
    have h := checkWeierstrassBlocker_holds
    unfold checkWeierstrassBlocker at h
    simp only [Bool.and_eq_true] at h
    have hlen : blockerVertexList.length = 55 := by simp [blockerVertexList]
    have hp := allPairsCheck_mem h.1.2 (n := j.val) (m := i.val)
      (by rw [hlen]; exact j.isLt) (by rw [hlen]; exact i.isLt) hgt
    have hget_j : blockerVertexList[j.val]'(by rw [hlen]; exact j.isLt) = blockerVertices j := by
      simp [blockerVertexList]
    have hget_i : blockerVertexList[i.val]'(by rw [hlen]; exact i.isLt) = blockerVertices i := by
      simp [blockerVertexList]
    rw [hget_j, hget_i] at hp
    unfold pairBoundCheck at hp
    rw [decide_eq_true_eq] at hp
    have hq : (quadDiffScaled (blockerVertices j) (blockerVertices i) : ℝ) ≤
        12 * (((blockerVertices j).den : ℝ) * ((blockerVertices i).den : ℝ)) ^ 2 := by
      exact_mod_cast hp
    have hdi : (0 : ℝ) < ((blockerVertices i).den : ℝ) := Int.cast_pos.mpr (vertex_den_pos i)
    have hdj : (0 : ℝ) < ((blockerVertices j).den : ℝ) := Int.cast_pos.mpr (vertex_den_pos j)
    have hprod : (0 : ℝ) < 12 * (((blockerVertices j).den : ℝ) * ((blockerVertices i).den : ℝ)) ^ 2 := by
      positivity
    have heq2 := vertex_quadDiff_eq (u := blockerVertices j) (v := blockerVertices i)
      (ne_of_gt hdj) (ne_of_gt hdi)
    have hd2 : dist (vertexToPoint (blockerVertices j)) (vertexToPoint (blockerVertices i)) ^ 2 ≤ 1 := by
      nlinarith
    nlinarith [dist_nonneg (x := vertexToPoint (blockerVertices j))
      (y := vertexToPoint (blockerVertices i))]

private lemma hull_dist {S : Set E} (h : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1) :
    ∀ x ∈ convexHull ℝ S, ∀ y ∈ convexHull ℝ S, dist x y ≤ 1 := by
  have h1 : ∀ x ∈ convexHull ℝ S, ∀ y ∈ S, dist x y ≤ 1 := by
    intro x hx y hy
    have hsub : convexHull ℝ S ⊆ Metric.closedBall y 1 :=
      convexHull_min (fun z hz => Metric.mem_closedBall.2 (h z hz y hy)) (convex_closedBall y 1)
    exact Metric.mem_closedBall.1 (hsub hx)
  intro x hx y hy
  have hsub : convexHull ℝ S ⊆ Metric.closedBall x 1 :=
    convexHull_min (fun z hz => Metric.mem_closedBall.2 (by rw [dist_comm]; exact h1 x hx z hz))
      (convex_closedBall x 1)
  have := Metric.mem_closedBall.1 (hsub hy)
  rwa [dist_comm] at this

private lemma contact_mem_blockerBody (i : Fin 3) : contact false i ∈ blockerBody := by
  have h := checkWeierstrassBlocker_holds
  unfold checkWeierstrassBlocker at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have hc := h.1.1.1 i (List.mem_finRange i)
  let idx : Fin 55 := ⟨i.val, by omega⟩
  have hden : (0 : ℝ) < ((blockerVertices idx).den : ℝ) := Int.cast_pos.mpr (vertex_den_pos idx)
  have hne : ((blockerVertices idx).den : ℝ) ≠ 0 := ne_of_gt hden
  have heq : contact false i = vertexToPoint (blockerVertices idx) := by
    fin_cases i
    · unfold checkContactVertex at hc
      simp only [decide_eq_true_eq] at hc
      rcases hc with ⟨ha, hb, hcc, he⟩
      have haR : ((blockerVertices 0).na : ℝ) = 2 * ((blockerVertices 0).den : ℝ) := by
        exact_mod_cast ha
      have hbR : ((blockerVertices 0).nb : ℝ) = 0 := by exact_mod_cast hb
      have hcR : ((blockerVertices 0).nc : ℝ) = 0 := by exact_mod_cast hcc
      have heR : ((blockerVertices 0).ne : ℝ) = 0 := by exact_mod_cast he
      have hne0 : ((blockerVertices 0).den : ℝ) ≠ 0 := hne
      ext j; fin_cases j <;> simp [contact, vertexToPoint, scaledPoint, idx]
      · rw [haR]; field_simp [hne0]; ring
      · rw [hbR]; ring
      · rw [hcR]; ring
      · rw [heR]; ring
    · unfold checkContactVertex at hc
      simp only [decide_eq_true_eq] at hc
      rcases hc with ⟨ha, hb, hcc, he⟩
      have haR : ((blockerVertices 1).na : ℝ) = -((blockerVertices 1).den : ℝ) := by
        exact_mod_cast ha
      have hbR : ((blockerVertices 1).nb : ℝ) = ((blockerVertices 1).den : ℝ) := by
        exact_mod_cast hb
      have hcR : ((blockerVertices 1).nc : ℝ) = 0 := by exact_mod_cast hcc
      have heR : ((blockerVertices 1).ne : ℝ) = 0 := by exact_mod_cast he
      have hne1 : ((blockerVertices 1).den : ℝ) ≠ 0 := hne
      ext j; fin_cases j <;> simp [contact, vertexToPoint, scaledPoint, idx]
      · rw [haR]; field_simp [hne1]
      · rw [hbR]; field_simp [hne1]
      · rw [hcR]; ring
      · rw [heR]; ring
    · unfold checkContactVertex at hc
      simp only [decide_eq_true_eq] at hc
      rcases hc with ⟨ha, hb, hcc, he⟩
      have haR : ((blockerVertices 2).na : ℝ) = -((blockerVertices 2).den : ℝ) := by
        exact_mod_cast ha
      have hbR : ((blockerVertices 2).nb : ℝ) = -((blockerVertices 2).den : ℝ) := by
        exact_mod_cast hb
      have hcR : ((blockerVertices 2).nc : ℝ) = 0 := by exact_mod_cast hcc
      have heR : ((blockerVertices 2).ne : ℝ) = 0 := by exact_mod_cast he
      have hne2 : ((blockerVertices 2).den : ℝ) ≠ 0 := hne
      ext j; fin_cases j <;> simp [contact, vertexToPoint, scaledPoint, idx]
      · rw [haR]; field_simp [hne2]
      · rw [hbR]; field_simp [hne2]
      · rw [hcR]; ring
      · rw [heR]; ring
  rw [heq]
  exact subset_convexHull ℝ _ ⟨idx, rfl⟩

/-- `blockerBody` is a compact convex body of diameter at most one in `H₃(1/3)` containing
all three unit-equilateral contacts. -/
theorem blockerBody_admissible : Admissible blockerBody := by
  let S : Set E := Set.range fun i : Fin 55 => vertexToPoint (blockerVertices i)
  refine ⟨(Set.finite_range _).isCompact_convexHull (𝕜 := ℝ), convex_convexHull ℝ S, ?_,
    contact_mem_blockerBody, ?_⟩
  · intro x hx
    have hsub : blockerBody ⊆ Metric.closedBall 0 (Real.sqrt (1 / 3)) :=
      convexHull_min (by
        rintro _ ⟨i, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        exact Real.le_sqrt_of_sq_le (vertex_norm_sq_le i))
        (convex_closedBall 0 _)
    have hb := hsub hx
    rw [Metric.mem_closedBall, dist_zero_right] at hb
    have h13 : Real.sqrt (1 / 3) ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
    nlinarith [norm_nonneg x, Real.sqrt_nonneg (1 / 3)]
  · apply hull_dist
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact vertex_dist_le_one i j

private lemma slopeGrid_eq_rat (m : Fin 9) :
    weierstrassSlopeGrid m = ((slopePairZ m).1 : ℝ) / ((slopePairZ m).2 : ℝ) := by
  fin_cases m <;>
    norm_num [weierstrassSlopeGrid, slopePairZ, Int.ofNat_eq_natCast, Int.negSucc_eq]

private lemma slopePairZ_den_pos (m : Fin 9) : (0 : ℝ) < ((slopePairZ m).2 : ℝ) := by
  fin_cases m <;> norm_num [slopePairZ, Int.ofNat_eq_natCast]

private lemma scoreScaledInt_eq_mul_score (k : Fin 3) (m : Fin 9) (i : Fin 55) (j : Fin 5) :
    (scoreScaledInt k m (blockerVertices i) j : ℝ) =
      (10 * (3 * ((slopePairZ m).2 : ℝ) ^ 2 + ((slopePairZ m).1 : ℝ) ^ 2) *
        ((blockerVertices i).den : ℝ)) *
      score k (weierstrassAngle (weierstrassSlopeGrid m))
        (vertexToPoint (blockerVertices i)) j := by
  have hcos1 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  have hsin1 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]
  have hcos2 : Real.cos (2 * Real.pi * 2 / 3) = -1 / 2 := by
    rw [show 2 * Real.pi * 2 / 3 = Real.pi / 3 + Real.pi by ring,
      Real.cos_add_pi, Real.cos_pi_div_three]; ring
  have hsin2 : Real.sin (2 * Real.pi * 2 / 3) = -Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi * 2 / 3 = Real.pi / 3 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_three]; ring
  let p : ℝ := ((slopePairZ m).1 : ℝ)
  let q : ℝ := ((slopePairZ m).2 : ℝ)
  have hq : q ≠ 0 := ne_of_gt (slopePairZ_den_pos m)
  have hwpos : (0 : ℝ) < 3 * q ^ 2 + p ^ 2 := by
    have hqpos := slopePairZ_den_pos m
    nlinarith [sq_nonneg p]
  have hwne : 3 * q ^ 2 + p ^ 2 ≠ 0 := ne_of_gt hwpos
  have hden : ((blockerVertices i).den : ℝ) ≠ 0 :=
    ne_of_gt (Int.cast_pos.mpr (vertex_den_pos i))
  have ht : weierstrassSlopeGrid m = p / q := slopeGrid_eq_rat m
  have hC : Real.cos (weierstrassAngle (weierstrassSlopeGrid m)) =
      (3 * q ^ 2 - p ^ 2) / (3 * q ^ 2 + p ^ 2) := by
    rw [cos_weierstrassAngle, ht]; field_simp [hq, hwne]
  have hSin : Real.sin (weierstrassAngle (weierstrassSlopeGrid m)) =
      (6 * p * q) / (Real.sqrt 3 * (3 * q ^ 2 + p ^ 2)) := by
    have hr := root_ne_zero
    apply mul_left_cancel₀ hr
    rw [sqrt_three_mul_sin_weierstrassAngle, ht]
    field_simp [hq, hwne, hr]
  have hwne_unfold : 3 * ((slopePairZ m).2 : ℝ) ^ 2 + ((slopePairZ m).1 : ℝ) ^ 2 ≠ 0 := hwne
  fin_cases k <;> fin_cases j <;>
    simp [scoreScaledInt, planeOneDoubled, score, frameCoords, vertexToPoint, scaledPoint,
      hcos1, hsin1, hcos2, hsin2, hC, hSin] <;>
    (dsimp only [p, q] at *;
     field_simp [hwne_unfold, hden, root_ne_zero];
     ring_nf;
     try (rw [root_sq]; ring))

/-- At every frame `(k, weierstrassAngle (weierstrassSlopeGrid m))` of the twenty-seven-frame
Weierstrass grid, `blockerBody` has an exact unit chord inside a single closed cell. -/
theorem blockerBody_blocks_all_weierstrass_frames (k : Fin 3) (m : Fin 9) :
    ¬ FrameSplits blockerBody k (weierstrassAngle (weierstrassSlopeGrid m)) := by
  have h := checkWeierstrassBlocker_holds
  unfold checkWeierstrassBlocker at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have hkm := h.2 k (List.mem_finRange k) m (List.mem_finRange m)
  simp only [decide_eq_true_eq] at hkm
  let w := frameChordCellWitness k m
  let iu := w.1
  let iv := w.2.1
  let jc := w.2.2
  have hdu : (0 : ℝ) < ((blockerVertices iu).den : ℝ) := Int.cast_pos.mpr (vertex_den_pos iu)
  have hdv : (0 : ℝ) < ((blockerVertices iv).den : ℝ) := Int.cast_pos.mpr (vertex_den_pos iv)
  have hqR : (quadDiffScaled (blockerVertices iu) (blockerVertices iv) : ℝ) =
      12 * (((blockerVertices iu).den : ℝ) * ((blockerVertices iv).den : ℝ)) ^ 2 := by
    exact_mod_cast hkm.1
  have heq2 := vertex_quadDiff_eq (u := blockerVertices iu) (v := blockerVertices iv)
    (ne_of_gt hdu) (ne_of_gt hdv)
  have hprod : (0 : ℝ) < 12 * (((blockerVertices iu).den : ℝ) * ((blockerVertices iv).den : ℝ)) ^ 2 := by
    positivity
  have hdist2 : dist (vertexToPoint (blockerVertices iu))
      (vertexToPoint (blockerVertices iv)) ^ 2 = 1 := by
    nlinarith
  have hdist : dist (vertexToPoint (blockerVertices iu))
      (vertexToPoint (blockerVertices iv)) = 1 := by
    have h0 := dist_nonneg (x := vertexToPoint (blockerVertices iu))
      (y := vertexToPoint (blockerVertices iv))
    nlinarith
  have hwpos : (0 : ℝ) < 3 * ((slopePairZ m).2 : ℝ) ^ 2 + ((slopePairZ m).1 : ℝ) ^ 2 := by
    have hqp := slopePairZ_den_pos m
    nlinarith [sq_nonneg ((slopePairZ m).1 : ℝ)]
  have hcell_u : vertexToPoint (blockerVertices iu) ∈
      cell k (weierstrassAngle (weierstrassSlopeGrid m)) jc := by
    intro l
    have hle : (scoreScaledInt k m (blockerVertices iu) l : ℝ) ≤
        (scoreScaledInt k m (blockerVertices iu) jc : ℝ) := by
      exact_mod_cast (hkm.2 l (List.mem_finRange l)).1
    rw [scoreScaledInt_eq_mul_score, scoreScaledInt_eq_mul_score] at hle
    have hfac : (0 : ℝ) < 10 * (3 * ((slopePairZ m).2 : ℝ) ^ 2 + ((slopePairZ m).1 : ℝ) ^ 2) *
        ((blockerVertices iu).den : ℝ) := by positivity
    exact le_of_mul_le_mul_left hle hfac
  have hcell_v : vertexToPoint (blockerVertices iv) ∈
      cell k (weierstrassAngle (weierstrassSlopeGrid m)) jc := by
    intro l
    have hle : (scoreScaledInt k m (blockerVertices iv) l : ℝ) ≤
        (scoreScaledInt k m (blockerVertices iv) jc : ℝ) := by
      exact_mod_cast (hkm.2 l (List.mem_finRange l)).2
    rw [scoreScaledInt_eq_mul_score, scoreScaledInt_eq_mul_score] at hle
    have hfac : (0 : ℝ) < 10 * (3 * ((slopePairZ m).2 : ℝ) ^ 2 + ((slopePairZ m).1 : ℝ) ^ 2) *
        ((blockerVertices iv).den : ℝ) := by positivity
    exact le_of_mul_le_mul_left hle hfac
  rintro ⟨d, hd, hsplit⟩
  have hmem_u : vertexToPoint (blockerVertices iu) ∈ blockerBody :=
    subset_convexHull ℝ _ ⟨iu, rfl⟩
  have hmem_v : vertexToPoint (blockerVertices iv) ∈ blockerBody :=
    subset_convexHull ℝ _ ⟨iv, rfl⟩
  have hle := hsplit jc _ hmem_u _ hmem_v hcell_u hcell_v
  linarith

/-- The twenty-seven-frame pure-rational Weierstrass adaptive-frame reduction is false. -/
theorem weierstrass_nine_false : ¬ WeierstrassNineStatement := by
  intro h
  obtain ⟨k, m, hm⟩ := h blockerBody blockerBody_admissible
  exact blockerBody_blocks_all_weierstrass_frames k m hm

end

end TruthMines.BorsukLowDimension.WeierstrassNineFrameBlocker
