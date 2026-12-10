import TruthMines.BorsukLowDimension.ThreeContactAdaptiveFrames

/-!
# Twenty-one-vertex diagonal-`C₃` polytope refuting the eighteen-frame reduction

`EighteenFrameStatement` restricts `ThreeContactAdaptiveFrames.Statement` to the
eighteen rational `60°`-grid frames `(k, m * π / 3)` (`k : Fin 3`, `m : Fin 6`),
where every scaled score coefficient is rational. That eighteen-frame reduction
was proposed as a finite-frame proof target for `ThreeContactAdaptiveFrames.Statement`.

This module constructs an exact-rational twenty-one-vertex diagonal-`C₃` polytope
`polytopeBody` in `H₃(1/3)` (three equilateral contacts plus nine exact unit chords)
and verifies via pure kernel `decide` (`checkEighteenBlocker_holds`) that every
one of the eighteen frames `(k, m * π / 3)` has a unit chord of `polytopeBody`
contained in a single closed cell (using cells `0` and `1` on fifteen frames and
narrow cell-`3` windows at `(0, 0)`, `(1, 2π/3)`, and `(2, 4π/3)`). Thus
`¬ EighteenFrameStatement` holds unconditionally.
-/

set_option autoImplicit false

namespace TruthMines.BorsukLowDimension.EighteenFrameBlocker

open Set
open ThreeContactAdaptiveFrames
open DoubleTriangleSectors (contact)
open TruthMines.RadoBallCovering (mk4 mk4_0 mk4_1 mk4_2 mk4_3 norm_sq_eq_four)

private abbrev E := EuclideanSpace ℝ (Fin 4)

/-- Eighteen-frame `60°`-grid restriction of `ThreeContactAdaptiveFrames.Statement`.
Refuted below (`counterexample`). -/
def EighteenFrameStatement : Prop :=
  ∀ K : Set E, Admissible K →
    ∃ (k : Fin 3) (m : Fin 6), FrameSplits K k ((m : ℕ) * Real.pi / 3)

/-- The full three-contact statement is weaker than the eighteen-frame grid statement. -/
theorem statement_of_eighteen_frame (h : EighteenFrameStatement) : Statement := by
  intro K hK
  obtain ⟨k, m, hm⟩ := h K hK
  exact ⟨k, (m : ℕ) * Real.pi / 3, hm⟩

private structure CoordZ where
  a : ℤ
  b : ℤ
  c : ℤ
  e : ℤ
  deriving DecidableEq

private def quadFormZ (v : CoordZ) : ℤ :=
  v.a ^ 2 + v.c ^ 2 + 3 * v.b ^ 2 + 3 * v.e ^ 2

private def quadDiffZ (u v : CoordZ) : ℤ :=
  (u.a - v.a) ^ 2 + (u.c - v.c) ^ 2 + 3 * (u.b - v.b) ^ 2 + 3 * (u.e - v.e) ^ 2

private def planeOneDoubledZ (k : Fin 3) (v : CoordZ) : ℤ × ℤ :=
  match k.val with
  | 0 => (2 * v.a, 2 * v.b)
  | 1 => (-v.a + 3 * v.b, -v.a - v.b)
  | _ => (-v.a - 3 * v.b, v.a - v.b)

private def sixtyTrigDoubledZ (m : Fin 6) : ℤ × ℤ :=
  ![(2, 0), (1, 3), (-1, 3), (-2, 0), (-1, -3), (1, -3)] m

private def scoreScaledZ (D : ℤ) (k : Fin 3) (m : Fin 6) (v : CoordZ) (j : Fin 5) : ℤ :=
  let (a2, b2) := planeOneDoubledZ k v
  let (c2, s2) := sixtyTrigDoubledZ m
  let y2_6 : ℤ := 3 * (c2 * v.c + s2 * v.e)
  let y3_6 : ℤ := -s2 * v.c + 3 * c2 * v.e
  ![-30 * a2 + 60 * b2 + 5 * y2_6,
    -30 * a2 - 60 * b2 + 5 * y2_6,
    15 * a2 - 10 * y2_6 + 20 * y3_6,
    15 * a2 - 10 * y2_6 - 20 * y3_6,
    30 * a2 + 10 * y2_6 - 9 * D] j

private def denomZ : ℤ := 169371490805376163733870000

private def polytopeVertZ : Fin 21 → CoordZ := ![
  ⟨338742981610752327467740000, 0, 0, 0⟩,
  ⟨-169371490805376163733870000, 169371490805376163733870000, 0, 0⟩,
  ⟨-169371490805376163733870000, -169371490805376163733870000, 0, 0⟩,
  ⟨-12480907458407024165683056, -56023452784698949932615352, -138853310625910044886268848, -169053293348353131655876666⟩,
  ⟨90275632906251936981764556, 21771272663145962883466148, 323006595335484719926949423, 15099991361221543384803909⟩,
  ⟨-77794725447844912816081500, 34252180121552987049149204, -184153284709574675040680575, 153953301987131588271072757⟩,
  ⟨-138511910438888832568997064, -111852675930380387550312800, 102791387777099501368451808, 124453999874180551556009756⟩,
  ⟨237034969115014997609967732, -13329617254254222509342132, -238076693699820578018240538, -10831306048540525093778974⟩,
  ⟨-98523058676126165040970668, 125182293184634610059654932, 135285305922721076649788730, -113622693825640026462230782⟩,
  ⟨-182235105274685109258400022, -11406426081955548559912, 23832094302640303117400536, -155028233710178720429168508⟩,
  ⟨91134662276465487952039879, -91111849424301576854920055, 220626303413947929085052494, 89430164006409511773284522⟩,
  ⟨91100442998219621306360143, 91123255850383532403479967, -244458397716588232202453030, 65598069703769208655883986⟩,
  ⟨-159871521585143760049903056, -103050251379710343046235352, 74356646927222801736411152, 131181828004271021444983334⟩,
  ⟨234511137862137394594304556, -28410635102716708501833852, -233951065470017933035680577, -28412590538524109854286091⟩,
  ⟨-74639616276993634544401500, 131460886482427051548069204, 159594418542795131299269425, -102769237465746911590697243⟩,
  ⟨14125487591420577922842936, -37194235978350636535492800, -171081972869827170585948192, -151959929980973640546390244⟩,
  ⟨48728610171815665841817732, 25659861784885607229167868, 313480881406374046112559462, -9561021444426765019778974⟩,
  ⟨-62854097763236243764660668, 11534374193465029306324932, -142398908536546875526611270, 161520951425400405566169218⟩,
  ⟨331078771394449681947724978, -2563040234159762140194912, -70307631379635522445974464, -251549060190146482043508⟩,
  ⟨-161694825345985197763570121, 166820905814304722043959945, 35531139280102980946052494, -35028041159722687981965478⟩,
  ⟨-169383946048464484184154857, -164257865580144959903765033, 34776492099532541499921970, 35279590219912834464008986⟩]

private def frameWitness : Fin 3 → Fin 6 → Fin 21 × Fin 21 × Fin 5 := ![
  ![(9, 18, 3), (5, 14, 0), (8, 17, 0), (3, 12, 1), (3, 12, 1), (3, 12, 1)],
  ![(4, 13, 1), (4, 13, 1), (10, 19, 3), (3, 12, 0), (6, 15, 0), (4, 13, 1)],
  ![(7, 16, 0), (5, 14, 1), (5, 14, 1), (5, 14, 1), (11, 20, 3), (4, 13, 0)]]

private def checkEighteenBlocker : Bool :=
  decide (0 < denomZ) &&
  decide (polytopeVertZ 0 = ⟨2 * denomZ, 0, 0, 0⟩) &&
  decide (polytopeVertZ 1 = ⟨-denomZ, denomZ, 0, 0⟩) &&
  decide (polytopeVertZ 2 = ⟨-denomZ, -denomZ, 0, 0⟩) &&
  (List.finRange 21).all (fun i => decide (quadFormZ (polytopeVertZ i) ≤ 4 * denomZ ^ 2)) &&
  (List.finRange 21).all (fun i =>
    (List.finRange 21).all (fun j =>
      decide (quadDiffZ (polytopeVertZ i) (polytopeVertZ j) ≤ 12 * denomZ ^ 2))) &&
  (List.finRange 3).all (fun k =>
    (List.finRange 6).all (fun m =>
      let w := frameWitness k m
      decide (quadDiffZ (polytopeVertZ w.1) (polytopeVertZ w.2.1) = 12 * denomZ ^ 2) &&
      (List.finRange 5).all (fun l =>
        decide (scoreScaledZ denomZ k m (polytopeVertZ w.1) l ≤
          scoreScaledZ denomZ k m (polytopeVertZ w.1) w.2.2) &&
        decide (scoreScaledZ denomZ k m (polytopeVertZ w.2.1) l ≤
          scoreScaledZ denomZ k m (polytopeVertZ w.2.1) w.2.2))))

private theorem checkEighteenBlocker_holds : checkEighteenBlocker = true := by
  decide +kernel

noncomputable section

private lemma root_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private def scaledPt (a b c e : ℝ) : E :=
  mk4 (a * Real.sqrt 3 / 6) (b / 2) (c * Real.sqrt 3 / 6) (e / 2)

private lemma dist_scaledPt_sq (a b c e a' b' c' e' : ℝ) :
    dist (scaledPt a b c e) (scaledPt a' b' c' e') ^ 2 =
      ((a - a') ^ 2 + (c - c') ^ 2 + 3 * (b - b') ^ 2 + 3 * (e - e') ^ 2) / 12 := by
  rw [dist_eq_norm_sub, norm_sq_eq_four]
  simp only [scaledPt, PiLp.sub_apply, mk4_0, mk4_1, mk4_2, mk4_3]
  linear_combination ((a - a') ^ 2 + (c - c') ^ 2) / 36 * root_sq

private lemma norm_scaledPt_sq (a b c e : ℝ) :
    ‖scaledPt a b c e‖ ^ 2 = (a ^ 2 + c ^ 2 + 3 * b ^ 2 + 3 * e ^ 2) / 12 := by
  rw [norm_sq_eq_four]
  simp only [scaledPt, mk4_0, mk4_1, mk4_2, mk4_3]
  linear_combination (a ^ 2 + c ^ 2) / 36 * root_sq

private lemma contact_eq_scaledPt (i : Fin 3) :
    contact false i = ![scaledPt 2 0 0 0, scaledPt (-1) 1 0 0, scaledPt (-1) (-1) 0 0] i := by
  fin_cases i <;> ext j <;> fin_cases j <;> (simp [contact, scaledPt]; try ring)

private def coordToPt (D : ℤ) (v : CoordZ) : E :=
  scaledPt ((v.a : ℝ) / (D : ℝ)) ((v.b : ℝ) / (D : ℝ))
     ((v.c : ℝ) / (D : ℝ)) ((v.e : ℝ) / (D : ℝ))

private lemma norm_coordToPt_sq_le {D : ℤ} (hD : 0 < D) {v : CoordZ}
    (hq : quadFormZ v ≤ 4 * D ^ 2) :
    ‖coordToPt D v‖ ^ 2 ≤ 1 / 3 := by
  have hDr : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hDne : (D : ℝ) ≠ 0 := ne_of_gt hDr
  have hqr : (quadFormZ v : ℝ) ≤ 4 * (D : ℝ) ^ 2 := by
    unfold quadFormZ at hq
    exact_mod_cast hq
  rw [coordToPt, norm_scaledPt_sq]
  have hEq :
      (((v.a : ℝ) / (D : ℝ)) ^ 2 + ((v.c : ℝ) / (D : ℝ)) ^ 2 +
        3 * ((v.b : ℝ) / (D : ℝ)) ^ 2 + 3 * ((v.e : ℝ) / (D : ℝ)) ^ 2) / 12 =
      (quadFormZ v : ℝ) / (12 * (D : ℝ) ^ 2) := by
    unfold quadFormZ
    push_cast
    field_simp
  rw [hEq, div_le_iff₀ (by positivity)]
  linarith

private lemma dist_coordToPt_le_one {D : ℤ} (hD : 0 < D) {u v : CoordZ}
    (hq : quadDiffZ u v ≤ 12 * D ^ 2) :
    dist (coordToPt D u) (coordToPt D v) ≤ 1 := by
  have hDr : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hDne : (D : ℝ) ≠ 0 := ne_of_gt hDr
  have hqr : (quadDiffZ u v : ℝ) ≤ 12 * (D : ℝ) ^ 2 := by
    unfold quadDiffZ at hq
    exact_mod_cast hq
  have hsq : dist (coordToPt D u) (coordToPt D v) ^ 2 ≤ 1 := by
    rw [coordToPt, coordToPt, dist_scaledPt_sq]
    have hEq :
        (((u.a : ℝ) / (D : ℝ) - (v.a : ℝ) / (D : ℝ)) ^ 2 +
          ((u.c : ℝ) / (D : ℝ) - (v.c : ℝ) / (D : ℝ)) ^ 2 +
          3 * ((u.b : ℝ) / (D : ℝ) - (v.b : ℝ) / (D : ℝ)) ^ 2 +
          3 * ((u.e : ℝ) / (D : ℝ) - (v.e : ℝ) / (D : ℝ)) ^ 2) / 12 =
        (quadDiffZ u v : ℝ) / (12 * (D : ℝ) ^ 2) := by
      unfold quadDiffZ
      push_cast
      field_simp
    rw [hEq, div_le_iff₀ (by positivity)]
    linarith
  nlinarith [dist_nonneg (x := coordToPt D u) (y := coordToPt D v)]

private lemma dist_coordToPt_eq_one {D : ℤ} (hD : 0 < D) {u v : CoordZ}
    (hq : quadDiffZ u v = 12 * D ^ 2) :
    dist (coordToPt D u) (coordToPt D v) = 1 := by
  have hDr : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hDne : (D : ℝ) ≠ 0 := ne_of_gt hDr
  have hqr : (quadDiffZ u v : ℝ) = 12 * (D : ℝ) ^ 2 := by
    unfold quadDiffZ at hq
    exact_mod_cast hq
  have hsq : dist (coordToPt D u) (coordToPt D v) ^ 2 = 1 := by
    rw [coordToPt, coordToPt, dist_scaledPt_sq]
    have hEq :
        (((u.a : ℝ) / (D : ℝ) - (v.a : ℝ) / (D : ℝ)) ^ 2 +
          ((u.c : ℝ) / (D : ℝ) - (v.c : ℝ) / (D : ℝ)) ^ 2 +
          3 * ((u.b : ℝ) / (D : ℝ) - (v.b : ℝ) / (D : ℝ)) ^ 2 +
          3 * ((u.e : ℝ) / (D : ℝ) - (v.e : ℝ) / (D : ℝ)) ^ 2) / 12 =
        (quadDiffZ u v : ℝ) / (12 * (D : ℝ) ^ 2) := by
      unfold quadDiffZ
      push_cast
      field_simp
    rw [hEq, hqr]
    field_simp
  nlinarith [dist_nonneg (x := coordToPt D u) (y := coordToPt D v)]

private lemma sixty_cos_sin (m : Fin 6) :
    2 * Real.cos ((m : ℕ) * Real.pi / 3) = ((sixtyTrigDoubledZ m).1 : ℝ) ∧
    2 * Real.sqrt 3 * Real.sin ((m : ℕ) * Real.pi / 3) = ((sixtyTrigDoubledZ m).2 : ℝ) := by
  have hcos1 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  have hsin1 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]
  have hcos2 : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring,
      Real.cos_add_pi, Real.cos_pi_div_three]; ring
  have hsin2 : Real.sin (4 * Real.pi / 3) = -Real.sqrt 3 / 2 := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_three]; ring
  have hcos5 : Real.cos (5 * Real.pi / 3) = 1 / 2 := by
    rw [show 5 * Real.pi / 3 = 2 * Real.pi / 3 + Real.pi by ring,
      Real.cos_add_pi, hcos1]; ring
  have hsin5 : Real.sin (5 * Real.pi / 3) = -Real.sqrt 3 / 2 := by
    rw [show 5 * Real.pi / 3 = 2 * Real.pi / 3 + Real.pi by ring,
      Real.sin_add_pi, hsin1]; ring
  fin_cases m
  · simp [sixtyTrigDoubledZ]
  · simp [sixtyTrigDoubledZ, Real.cos_pi_div_three, Real.sin_pi_div_three]
    nlinarith [root_sq]
  · simp [sixtyTrigDoubledZ]
    rw [hcos1, hsin1]
    constructor <;> nlinarith [root_sq]
  · rw [show ((3 : ℕ) : ℝ) * Real.pi / 3 = Real.pi by norm_num, Real.cos_pi, Real.sin_pi]
    simp [sixtyTrigDoubledZ]
  · simp [sixtyTrigDoubledZ]
    rw [hcos2, hsin2]
    constructor <;> nlinarith [root_sq]
  · simp [sixtyTrigDoubledZ]
    rw [hcos5, hsin5]
    constructor <;> nlinarith [root_sq]

private lemma frameCoords_firstPlane_coordToPt {D : ℤ} (hD : 0 < D) (k : Fin 3) (θ : ℝ) (v : CoordZ) :
    2 * (D : ℝ) * frameCoords k θ (coordToPt D v) 0 = ((planeOneDoubledZ k v).1 : ℝ) ∧
    2 * (D : ℝ) * frameCoords k θ (coordToPt D v) 1 = ((planeOneDoubledZ k v).2 : ℝ) := by
  have hDne : (D : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hD)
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
  fin_cases k
  · simp [frameCoords, coordToPt, scaledPt, planeOneDoubledZ]
    refine ⟨?_, ?_⟩
    · field_simp; ring_nf; rw [root_sq]; ring
    · field_simp
  · simp [frameCoords, coordToPt, scaledPt, planeOneDoubledZ, hcos1, hsin1]
    refine ⟨?_, ?_⟩
    · field_simp; ring_nf; rw [root_sq]; ring
    · field_simp; ring_nf; rw [root_sq]; ring
  · simp [frameCoords, coordToPt, scaledPt, planeOneDoubledZ, hcos2, hsin2]
    refine ⟨?_, ?_⟩
    · field_simp; ring_nf; rw [root_sq]; ring
    · field_simp; ring_nf; rw [root_sq]; ring

private lemma frameCoords_secondPlane_coordToPt {D : ℤ} (hD : 0 < D) (k : Fin 3) (m : Fin 6) (v : CoordZ) :
    6 * (D : ℝ) * frameCoords k ((m : ℕ) * Real.pi / 3) (coordToPt D v) 2 =
      3 * (((sixtyTrigDoubledZ m).1 : ℝ) * (v.c : ℝ) +
        ((sixtyTrigDoubledZ m).2 : ℝ) * (v.e : ℝ)) ∧
    6 * (D : ℝ) * frameCoords k ((m : ℕ) * Real.pi / 3) (coordToPt D v) 3 =
      -(((sixtyTrigDoubledZ m).2 : ℝ) * (v.c : ℝ)) +
        3 * (((sixtyTrigDoubledZ m).1 : ℝ) * (v.e : ℝ)) := by
  have hDne : (D : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hD)
  obtain ⟨hc, hs⟩ := sixty_cos_sin m
  simp [frameCoords, coordToPt, scaledPt]
  constructor
  · calc
      _ = (2 * Real.cos ((m : ℕ) * Real.pi / 3)) * (Real.sqrt 3 ^ 2) * (v.c : ℝ) +
            3 * (2 * Real.sqrt 3 * Real.sin ((m : ℕ) * Real.pi / 3)) * (v.e : ℝ) := by
        field_simp; ring
      _ = _ := by rw [root_sq, hc, hs]; ring
  · calc
      _ = -(2 * Real.sqrt 3 * Real.sin ((m : ℕ) * Real.pi / 3)) * (v.c : ℝ) +
            3 * (2 * Real.cos ((m : ℕ) * Real.pi / 3)) * (v.e : ℝ) := by
        field_simp; ring
      _ = _ := by rw [hc, hs]; ring

private lemma scoreScaledZ_eq {D : ℤ} (hD : 0 < D) (k : Fin 3) (m : Fin 6)
    (v : CoordZ) (j : Fin 5) :
    (scoreScaledZ D k m v j : ℝ) =
      30 * (D : ℝ) * score k ((m : ℕ) * Real.pi / 3) (coordToPt D v) j := by
  obtain ⟨hy0, hy1⟩ := frameCoords_firstPlane_coordToPt hD k ((m : ℕ) * Real.pi / 3) v
  obtain ⟨hy2, hy3⟩ := frameCoords_secondPlane_coordToPt hD k m v
  fin_cases j <;> simp [scoreScaledZ, score] <;> linarith

private lemma mem_cell_of_scoreScaledZ {D : ℤ} (hD : 0 < D) {k : Fin 3} {m : Fin 6}
    {v : CoordZ} {j : Fin 5}
    (hle : ∀ l : Fin 5, scoreScaledZ D k m v l ≤ scoreScaledZ D k m v j) :
    coordToPt D v ∈ cell k ((m : ℕ) * Real.pi / 3) j := by
  have hDr : (0 : ℝ) < 30 * (D : ℝ) := by
    have : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
    linarith
  intro l
  have hZ : (scoreScaledZ D k m v l : ℝ) ≤ (scoreScaledZ D k m v j : ℝ) := by
    exact_mod_cast hle l
  rw [scoreScaledZ_eq hD, scoreScaledZ_eq hD] at hZ
  exact le_of_mul_le_mul_left hZ hDr

/-- Vertex `i` of the twenty-one-vertex eighteen-frame counterexample polytope. -/
def polytopeVertPt (i : Fin 21) : E :=
  coordToPt denomZ (polytopeVertZ i)

/-- The twenty-one-vertex diagonal-`C₃` counterexample polytope in `H₃(1/3)`. -/
def polytopeBody : Set E :=
  convexHull ℝ (Set.range polytopeVertPt)

private lemma hull_dist_le_one {S : Set E} (h : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1) :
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
  have hb := Metric.mem_closedBall.1 (hsub hy)
  rwa [dist_comm] at hb

theorem polytopeBody_admissible : Admissible polytopeBody := by
  have hchk := checkEighteenBlocker_holds
  unfold checkEighteenBlocker at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, decide_eq_true_eq,
    true_implies] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨hD, hc0⟩, hc1⟩, hc2⟩, hball⟩, hpair⟩, _⟩
  have hDr : (denomZ : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (denomZ : ℝ) := by exact_mod_cast hD
    exact ne_of_gt this
  refine ⟨(Set.finite_range polytopeVertPt).isCompact_convexHull (𝕜 := ℝ),
    convex_convexHull ℝ _, ?_, ?_, ?_⟩
  · intro x hx
    have hsub : polytopeBody ⊆ Metric.closedBall 0 (Real.sqrt (1 / 3)) := by
      refine convexHull_min ?_ (convex_closedBall 0 _)
      rintro _ ⟨i, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact Real.le_sqrt_of_sq_le (norm_coordToPt_sq_le hD (hball i))
    have hb := hsub hx
    rw [Metric.mem_closedBall, dist_zero_right] at hb
    have h13 : Real.sqrt (1 / 3) ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
    nlinarith [norm_nonneg x, Real.sqrt_nonneg (1 / 3)]
  · intro i
    apply subset_convexHull ℝ (Set.range polytopeVertPt)
    rw [contact_eq_scaledPt]
    fin_cases i
    · refine ⟨0, ?_⟩
      simp only [polytopeVertPt, coordToPt, hc0, Int.cast_mul, Int.cast_ofNat, Int.cast_zero,
        zero_div]
      rw [mul_div_cancel_right₀ _ hDr]
      rfl
    · refine ⟨1, ?_⟩
      simp only [polytopeVertPt, coordToPt, hc1, Int.cast_neg, Int.cast_zero, zero_div]
      rw [neg_div, div_self hDr]
      rfl
    · refine ⟨2, ?_⟩
      simp only [polytopeVertPt, coordToPt, hc2, Int.cast_neg, Int.cast_zero, zero_div]
      rw [neg_div, div_self hDr]
      rfl
  · refine hull_dist_le_one ?_
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact dist_coordToPt_le_one hD (hpair i j)

/-- Every frame `(k, m * π / 3)` on the eighteen-frame `60°` grid has a unit chord of
`polytopeBody` contained in a single closed cell. -/
theorem polytopeBody_blocks_eighteen_frames (k : Fin 3) (m : Fin 6) :
    ¬ FrameSplits polytopeBody k ((m : ℕ) * Real.pi / 3) := by
  have hchk := checkEighteenBlocker_holds
  unfold checkEighteenBlocker at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, decide_eq_true_eq,
    true_implies] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨hD, _⟩, _⟩, _⟩, _⟩, _⟩, hwit⟩
  rcases hwit k m with ⟨hunit, hscores⟩
  let w := frameWitness k m
  have hp_mem : polytopeVertPt w.1 ∈ polytopeBody :=
    subset_convexHull ℝ _ ⟨w.1, rfl⟩
  have hq_mem : polytopeVertPt w.2.1 ∈ polytopeBody :=
    subset_convexHull ℝ _ ⟨w.2.1, rfl⟩
  have hp_cell : polytopeVertPt w.1 ∈ cell k ((m : ℕ) * Real.pi / 3) w.2.2 :=
    mem_cell_of_scoreScaledZ hD fun l => (hscores l).1
  have hq_cell : polytopeVertPt w.2.1 ∈ cell k ((m : ℕ) * Real.pi / 3) w.2.2 :=
    mem_cell_of_scoreScaledZ hD fun l => (hscores l).2
  have hdist : dist (polytopeVertPt w.1) (polytopeVertPt w.2.1) = 1 :=
    dist_coordToPt_eq_one hD hunit
  rintro ⟨d, hd, hsplit⟩
  have hle := hsplit w.2.2 _ hp_mem _ hq_mem hp_cell hq_cell
  linarith

/-- The eighteen-frame `60°`-grid reduction of `ThreeContactAdaptiveFrames.Statement` is false. -/
theorem counterexample : ¬ EighteenFrameStatement := by
  intro h
  obtain ⟨k, m, hsplit⟩ := h polytopeBody polytopeBody_admissible
  exact polytopeBody_blocks_eighteen_frames k m hsplit

end

end TruthMines.BorsukLowDimension.EighteenFrameBlocker
