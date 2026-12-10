import TruthMines.LebesgueUniversalCovering.GentleSingleCutCheckpoints
import TruthMines.LebesgueUniversalCovering.WarpTreeCert

/-!
# Fixed-Coordinate Union-Hull Obstruction for Disjunctive Stage-Five Single-Cut Covers

Proves in pure Lean 4 (`0` `sorry`, `0` `native_decide`) that although each individual Stage 5
single-cut `196`-gon (`gentleLeftCutUniversalCoverPolygon` of area `< 0.844087651` and
`gentleRightCutUniversalCoverPolygon` of area `< 0.844087803`) improves on Ali Uyar's `2026`
universal cover bound `168817577271531 / 200000000000000 = 0.844087886357655`, any convex planar
set `C ⊆ Plane` containing **both** single-cut polygons in their canonical hexagon-inscribed
coordinates has two-dimensional Lebesgue measure strictly greater than
`8440880122 / 10000000000 = 0.8440880122` (the `197`-vertex convex hull of their union has exact
rational shoelace area `0.844088012277328442914064544671…`, picking up a bridging edge between
left vertex `146` and right vertex `146`).

Consequently, a disjunctive fixed-coordinate placement statement ("each constant-width-`1` body
fits into either the entry-`0` polygon or the entry-`1` polygon without cross-polygon rigid
realignment") cannot improve Uyar's bound via a convex superset in those coordinates; breaking the
record at Stage 5 requires either uniform placement into a single fixed cut (such as entry `1`
alone, `< 0.844087651`) or simultaneous conjunctive two-cut placement (`StageGentlePositiveKnot`,
placing every body into `gentleUniversalCoverPolygon = gentleLeftCut ∩ gentleRightCut` of area
`< 8440875 / 10000000 = 0.8440875`).
-/

set_option autoImplicit false

namespace TruthMines.LebesgueUniversalCovering

open MeasureTheory Set Finset

/-! ## Zero-`gcd` Integer Half-Plane Membership & Determinant Checkers -/

/-- Scale `10^20` used for integer determinant lower-bound accumulation without `ℚ` `Nat.gcd`. -/
def uzDetScale : ℤ := Int.ofNat (nat_lit 100000000000000000000)

/-- Zero-`gcd` check of `(h.nx : ℝ) * (pt.1 : ℝ) + (h.ny : ℝ) * (pt.2 : ℝ) ≤ (h.rhs : ℝ)` via
cross-multiplication by the five positive `ℚ` denominators using `WarpTreeCert` primitives. -/
def ratInHalfPlaneFast (pt : ℚ × ℚ) (h : RatHalfPlane) : Bool :=
  let xN := pt.1.num
  let xD : ℤ := .ofNat pt.1.den
  let yN := pt.2.num
  let yD : ℤ := .ofNat pt.2.den
  let aN := h.nx.num
  let aD : ℤ := .ofNat h.nx.den
  let bN := h.ny.num
  let bD : ℤ := .ofNat h.ny.den
  let cN := h.rhs.num
  let cD : ℤ := .ofNat h.rhs.den
  let axD := imulW aD xD
  let byD := imulW bD yD
  let lhs := imulW (iaddW (imulW (imulW aN xN) byD) (imulW (imulW bN yN) axD)) cD
  let rhs := imulW cN (imulW axD byD)
  ile lhs rhs

private lemma negOfNatW_eq_u (x : Nat) : negOfNatW x = negOfNatU x := by
  cases x with
  | zero => rfl
  | succ k =>
    unfold negOfNatW negOfNatU
    have h0 : Nat.beq (Nat.succ k) (nat_lit 0) = false := rfl
    have h1 : Nat.sub (Nat.succ k) (nat_lit 1) = k := Nat.succ_sub_one k
    rw [h0, h1]; rfl

private lemma subNNW_eq_u (m n : Nat) : subNNW m n = subNN m n := by
  unfold subNNW subNN
  have hsub_def : Nat.sub n m = n - m := rfl
  cases h : Nat.sub n m with
  | zero =>
    have h0 : n - m = 0 := hsub_def ▸ h
    have hle : Nat.ble n m = true := Nat.ble_eq.mpr (Nat.le_of_sub_eq_zero h0)
    rw [hle]; rfl
  | succ k =>
    have hk : n - m = k + 1 := hsub_def ▸ h
    have hgt : ¬ n ≤ m := by omega
    have hble : Nat.ble n m = false := Bool.eq_false_iff.mpr (fun ht => hgt (Nat.ble_eq.mp ht))
    rw [hble]; rfl

private lemma imulW_eq_mul (a b : ℤ) : imulW a b = a * b := by
  have h1 : imulW a b = imul a b := by
    cases a <;> cases b <;> dsimp only [imulW, imul] <;>
      simp only [show ∀ x : Nat, Nat.add x (nat_lit 1) = Nat.succ x from fun _ => rfl, negOfNatW_eq_u]
  have h2 : imul a b = a * b := by cases a <;> cases b <;> rfl
  exact h1.trans h2

private lemma iaddW_eq_add (a b : ℤ) : iaddW a b = a + b := by
  have h1 : iaddW a b = iadd a b := by
    cases a <;> cases b <;> dsimp only [iaddW, iadd] <;>
      simp only [show ∀ x : Nat, Nat.add x (nat_lit 1) = Nat.succ x from fun _ => rfl, subNNW_eq_u]
  have h2 : iadd a b = a + b := by cases a <;> cases b <;> rfl
  exact h1.trans h2

private lemma ile_iff_le (a b : ℤ) : ile a b = true ↔ a ≤ b := by
  cases a <;> cases b <;> simp [ile, Nat.ble_eq] <;> omega

private lemma ilt_iff_lt (a b : ℤ) : ilt a b = true ↔ a < b := by
  unfold ilt
  cases h : ile b a
  · simp only [Bool.not_false, true_iff]
    have hnot : ¬ (b ≤ a) := fun hle => by rw [(ile_iff_le b a).mpr hle] at h; cases h
    omega
  · simp only [Bool.not_true, Bool.false_eq_true, false_iff]
    have hle : b ≤ a := (ile_iff_le b a).mp h
    omega

lemma evalHalfPlane_le_of_ratInHalfPlaneFast {pt : ℚ × ℚ} {h : RatHalfPlane}
    (hok : ratInHalfPlaneFast pt h = true) :
    evalHalfPlane h (mkPt (pt.1 : ℝ) (pt.2 : ℝ)) ≤ (h.rhs : ℝ) := by
  unfold ratInHalfPlaneFast at hok
  dsimp only at hok
  rw [ile_iff_le] at hok
  simp only [imulW_eq_mul, iaddW_eq_add] at hok
  have hokR : (((h.nx.num * pt.1.num * ((h.ny.den : ℤ) * (pt.2.den : ℤ)) +
      h.ny.num * pt.2.num * ((h.nx.den : ℤ) * (pt.1.den : ℤ))) * (h.rhs.den : ℤ) : ℤ) : ℝ) ≤
      ((h.rhs.num * (((h.nx.den : ℤ) * (pt.1.den : ℤ)) * ((h.ny.den : ℤ) * (pt.2.den : ℤ))) : ℤ) : ℝ) := by
    exact_mod_cast hok
  push_cast at hokR
  have hxD : (0 : ℝ) < (pt.1.den : ℝ) := Nat.cast_pos.mpr pt.1.pos
  have hyD : (0 : ℝ) < (pt.2.den : ℝ) := Nat.cast_pos.mpr pt.2.pos
  have haD : (0 : ℝ) < (h.nx.den : ℝ) := Nat.cast_pos.mpr h.nx.pos
  have hbD : (0 : ℝ) < (h.ny.den : ℝ) := Nat.cast_pos.mpr h.ny.pos
  have hcD : (0 : ℝ) < (h.rhs.den : ℝ) := Nat.cast_pos.mpr h.rhs.pos
  have hprod_pos : (0 : ℝ) < (h.nx.den : ℝ) * (pt.1.den : ℝ) * (h.ny.den : ℝ) * (pt.2.den : ℝ) * (h.rhs.den : ℝ) :=
    mul_pos (mul_pos (mul_pos (mul_pos haD hxD) hbD) hyD) hcD
  unfold evalHalfPlane
  rw [mkPt_zero, mkPt_one, Rat.cast_def h.nx, Rat.cast_def pt.1, Rat.cast_def h.ny,
      Rat.cast_def pt.2, Rat.cast_def h.rhs]
  have hneX : (pt.1.den : ℝ) ≠ 0 := ne_of_gt hxD
  have hneY : (pt.2.den : ℝ) ≠ 0 := ne_of_gt hyD
  have hneA : (h.nx.den : ℝ) ≠ 0 := ne_of_gt haD
  have hneB : (h.ny.den : ℝ) ≠ 0 := ne_of_gt hbD
  have hneC : (h.rhs.den : ℝ) ≠ 0 := ne_of_gt hcD
  rw [div_mul_div_comm, div_mul_div_comm, div_add_div _ _ (mul_ne_zero hneA hneX) (mul_ne_zero hneB hneY),
      div_le_div_iff₀ (mul_pos (mul_pos haD hxD) (mul_pos hbD hyD)) hcD]
  linarith

def ratInHalfPlanesFast (pt : ℚ × ℚ) : List RatHalfPlane → Bool
  | [] => true
  | h :: hs => ratInHalfPlaneFast pt h && ratInHalfPlanesFast pt hs

lemma mem_polyOfHalfPlanes_of_fast {pt : ℚ × ℚ} :
    ∀ {hs : List RatHalfPlane},
      ratInHalfPlanesFast pt hs = true →
      mkPt (pt.1 : ℝ) (pt.2 : ℝ) ∈ polyOfHalfPlanes hs
  | [], _ => by intro _ hh; cases hh
  | h :: hs, hok => by
    unfold ratInHalfPlanesFast at hok
    rw [Bool.and_eq_true] at hok
    intro h' hh'
    simp only [List.mem_cons] at hh'
    rcases hh' with rfl | htl
    · exact evalHalfPlane_le_of_ratInHalfPlaneFast hok.1
    · exact mem_polyOfHalfPlanes_of_fast hok.2 h' htl

def ratInTaggedPolyFast (hs₁ hs₂ : List RatHalfPlane) (tagPt : Bool × (ℚ × ℚ)) : Bool :=
  if tagPt.1 then ratInHalfPlanesFast tagPt.2 hs₂ else ratInHalfPlanesFast tagPt.2 hs₁

lemma mem_superset_of_taggedFast {hs₁ hs₂ : List RatHalfPlane} {C : Set Plane}
    (h₁ : polyOfHalfPlanes hs₁ ⊆ C) (h₂ : polyOfHalfPlanes hs₂ ⊆ C)
    {tagPt : Bool × (ℚ × ℚ)} (hok : ratInTaggedPolyFast hs₁ hs₂ tagPt = true) :
    mkPt (tagPt.2.1 : ℝ) (tagPt.2.2 : ℝ) ∈ C := by
  rcases tagPt with ⟨isR, pt⟩
  unfold ratInTaggedPolyFast at hok
  cases isR
  · exact h₁ (mem_polyOfHalfPlanes_of_fast hok)
  · exact h₂ (mem_polyOfHalfPlanes_of_fast hok)

/-- Zero-`gcd` check of `0 < dLo` and `(dLo : ℝ) / 10^20 < det2 u v`. -/
def det2GtScaledFast (u v : ℚ × ℚ) (dLo : ℤ) : Bool :=
  ilt uz0 dLo &&
  let u1N := u.1.num; let u1D : ℤ := .ofNat u.1.den
  let u2N := u.2.num; let u2D : ℤ := .ofNat u.2.den
  let v1N := v.1.num; let v1D : ℤ := .ofNat v.1.den
  let v2N := v.2.num; let v2D : ℤ := .ofNat v.2.den
  let dA := imulW u1D v2D
  let dB := imulW u2D v1D
  let detNum := iaddW (imulW (imulW u1N v2N) dB) (inegW (imulW (imulW u2N v1N) dA))
  ilt (imulW dLo (imulW dA dB)) (imulW uzDetScale detNum)

lemma det2_gt_of_det2GtScaledFast {u v : ℚ × ℚ} {dLo : ℤ}
    (hok : det2GtScaledFast u v dLo = true) :
    0 < dLo ∧ (dLo : ℝ) / (100000000000000000000 : ℝ) < det2 ((u.1 : ℝ), (u.2 : ℝ)) ((v.1 : ℝ), (v.2 : ℝ)) := by
  unfold det2GtScaledFast at hok
  dsimp only at hok
  rw [Bool.and_eq_true, ilt_iff_lt, ilt_iff_lt] at hok
  rcases hok with ⟨hd0, hlt⟩
  have hneg : ∀ z : ℤ, inegW z = -z := by
    intro z; cases z with
    | ofNat m => cases m <;> rfl
    | negSucc k => change ((k + 1 : ℕ) : ℤ) = -Int.negSucc k; omega
  simp only [imulW_eq_mul, iaddW_eq_add, hneg] at hlt
  have h0z : (uz0 : ℤ) = 0 := rfl
  rw [h0z] at hd0
  refine ⟨hd0, ?_⟩
  have hltR : ((dLo * (((u.1.den : ℤ) * (v.2.den : ℤ)) * ((u.2.den : ℤ) * (v.1.den : ℤ))) : ℤ) : ℝ) <
      ((uzDetScale * (u.1.num * v.2.num * ((u.2.den : ℤ) * (v.1.den : ℤ)) +
        -(u.2.num * v.1.num * ((u.1.den : ℤ) * (v.2.den : ℤ)))) : ℤ) : ℝ) := by
    exact_mod_cast hlt
  have hscale : ((uzDetScale : ℤ) : ℝ) = (100000000000000000000 : ℝ) := by
    unfold uzDetScale; norm_num
  push_cast at hltR
  rw [hscale] at hltR
  have hu1 : (0 : ℝ) < (u.1.den : ℝ) := Nat.cast_pos.mpr u.1.pos
  have hu2 : (0 : ℝ) < (u.2.den : ℝ) := Nat.cast_pos.mpr u.2.pos
  have hv1 : (0 : ℝ) < (v.1.den : ℝ) := Nat.cast_pos.mpr v.1.pos
  have hv2 : (0 : ℝ) < (v.2.den : ℝ) := Nat.cast_pos.mpr v.2.pos
  have hDpos : (0 : ℝ) < ((u.1.den : ℝ) * (v.2.den : ℝ)) * ((u.2.den : ℝ) * (v.1.den : ℝ)) :=
    mul_pos (mul_pos hu1 hv2) (mul_pos hu2 hv1)
  unfold det2
  dsimp only
  rw [Rat.cast_def u.1, Rat.cast_def u.2, Rat.cast_def v.1, Rat.cast_def v.2]
  rw [div_mul_div_comm, div_mul_div_comm,
      div_sub_div _ _ (ne_of_gt (mul_pos hu1 hv2)) (ne_of_gt (mul_pos hu2 hv1)),
      div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 100000000000000000000) hDpos]
  linarith

/-! ## Open Standard Triangle and Linear Sector Measure -/

/-- The open standard right triangle `{(x, y) | 0 < x ∧ 0 < y ∧ x + y < 1}` in `ℝ × ℝ`. -/
def openStdTri : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2 ∧ q.1 + q.2 < 1}

lemma isOpen_openStdTri : IsOpen openStdTri := by
  have h1 : IsOpen {q : ℝ × ℝ | 0 < q.1} := isOpen_lt continuous_const continuous_fst
  have h2 : IsOpen {q : ℝ × ℝ | 0 < q.2} := isOpen_lt continuous_const continuous_snd
  have h3 : IsOpen {q : ℝ × ℝ | q.1 + q.2 < 1} :=
    isOpen_lt (continuous_fst.add continuous_snd) continuous_const
  have hEq : openStdTri =
      {q : ℝ × ℝ | 0 < q.1} ∩ ({q : ℝ × ℝ | 0 < q.2} ∩ {q : ℝ × ℝ | q.1 + q.2 < 1}) := by
    ext q; rfl
  rw [hEq]
  exact h1.inter (h2.inter h3)

lemma measurableSet_openStdTri : MeasurableSet openStdTri :=
  isOpen_openStdTri.measurableSet

theorem volume_openStdTri : volume openStdTri = ENNReal.ofReal (1 / 2) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply measurableSet_openStdTri]
  have hfiber : ∀ x : ℝ, volume (Prod.mk x ⁻¹' openStdTri) =
      Set.indicator (Set.Ioo (0 : ℝ) 1) (fun x => ENNReal.ofReal (1 - x)) x := by
    intro x
    by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx]
      have hset : Prod.mk x ⁻¹' openStdTri = Set.Ioo 0 (1 - x) := by
        ext y
        simp only [Set.mem_preimage, openStdTri, Set.mem_ofPred, Set.mem_Ioo]
        exact ⟨fun ⟨_, hy, hxy⟩ => ⟨hy, by linarith⟩, fun ⟨hy, hyx⟩ => ⟨hx.1, hy, by linarith⟩⟩
      rw [hset, Real.volume_Ioo, sub_zero]
    · rw [Set.indicator_of_notMem hx]
      have hset : Prod.mk x ⁻¹' openStdTri = ∅ := by
        ext y
        simp only [Set.mem_preimage, openStdTri, Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hx0, hy0, hxy⟩
        exact hx ⟨hx0, by linarith⟩
      rw [hset, measure_empty]
  simp_rw [hfiber]
  rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Icc]
  have hint : IntegrableOn (fun x : ℝ => 1 - x) (Set.Icc 0 1) volume :=
    (continuous_const.sub continuous_id).continuousOn.integrableOn_Icc
  have hnonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ 1 - x := fun x hx => by linarith [hx.2]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Icc hnonneg)]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  congr 1
  have hsub : ∫ x in (0 : ℝ)..1, (1 - x) = (∫ _x in (0 : ℝ)..1, (1 : ℝ)) - ∫ x in (0 : ℝ)..1, x :=
    intervalIntegral.integral_sub intervalIntegrable_const (continuous_id.intervalIntegrable 0 1)
  rw [hsub, intervalIntegral.integral_const, integral_id]
  norm_num

lemma measurableSet_sector_openStdTri (u v : ℝ × ℝ) (hdet : 0 < det2 u v) :
    MeasurableSet (mkLin2 u v '' openStdTri) := by
  have hd : u.1 * v.2 - u.2 * v.1 ≠ 0 := ne_of_gt hdet
  let invF : ℝ × ℝ → ℝ × ℝ := fun p =>
    ((p.1 * v.2 - p.2 * v.1) / (u.1 * v.2 - u.2 * v.1),
     (u.1 * p.2 - u.2 * p.1) / (u.1 * v.2 - u.2 * v.1))
  have hcont : Continuous invF :=
    Continuous.prodMk
      (((continuous_fst.mul continuous_const).sub (continuous_snd.mul continuous_const)).div_const _)
      (((continuous_const.mul continuous_snd).sub (continuous_const.mul continuous_fst)).div_const _)
  have hEq : mkLin2 u v '' openStdTri = invF ⁻¹' openStdTri := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hleft : invF (mkLin2 u v q) = q := by
        ext
        · dsimp [invF, mkLin2]; rw [div_eq_iff hd]; ring
        · dsimp [invF, mkLin2]; rw [div_eq_iff hd]; ring
      simpa [Set.mem_preimage, hleft] using hq
    · intro hp
      refine ⟨invF p, hp, ?_⟩
      ext
      · dsimp [invF, mkLin2]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd]; ring
      · dsimp [invF, mkLin2]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd]; ring
  rw [hEq]
  exact (isOpen_openStdTri.preimage hcont).measurableSet

theorem volume_sector_openStdTri (u v : ℝ × ℝ) (hdet : 0 < det2 u v) :
    volume (mkLin2 u v '' openStdTri) = ENNReal.ofReal (det2 u v / 2) := by
  rw [Measure.addHaar_image_linearMap volume (mkLin2 u v) openStdTri, det_mkLin2,
    abs_of_pos hdet, volume_openStdTri, ← ENNReal.ofReal_mul hdet.le]
  congr 1; ring

lemma sector_openStdTri_subset_image_convex {C : Set Plane} (hC : Convex ℝ C)
    (h0 : (0 : Plane) ∈ C) {u v : ℝ × ℝ}
    (hu : mkPt u.1 u.2 ∈ C) (hv : mkPt v.1 v.2 ∈ C) :
    mkLin2 u v '' openStdTri ⊆ euc2EquivProd '' C := by
  rintro _ ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, rfl⟩
  let s : ℝ := a + b
  have hs_pos : 0 < s := by dsimp [s]; linarith
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  let w : Plane := (a / s) • mkPt u.1 u.2 + (b / s) • mkPt v.1 v.2
  have hw : w ∈ C := hC hu hv (div_nonneg ha.le hs_pos.le) (div_nonneg hb.le hs_pos.le)
    (by dsimp [s]; field_simp [hs_ne])
  let p : Plane := (1 - s) • (0 : Plane) + s • w
  have hp : p ∈ C := hC h0 hw (by dsimp [s]; linarith) hs_pos.le (by ring)
  refine ⟨p, hp, ?_⟩
  ext <;> dsimp [euc2EquivProd_apply, p, w, mkLin2] <;> field_simp [hs_ne] <;> ring

/-! ## Upper/Lower Half-Plane Ray Ordering and Open-Sector Disjointness -/

private lemma det2_trans_pos_upper {a b c : ℝ × ℝ}
    (ha : 0 < a.2) (hb : 0 < b.2) (hc : 0 < c.2)
    (hab : 0 < det2 a b) (hbc : 0 < det2 b c) : 0 < det2 a c := by
  have hid : b.2 * det2 a c = c.2 * det2 a b + a.2 * det2 b c := by unfold det2; ring
  by_contra hle
  push Not at hle
  nlinarith

private lemma upper_sector_mem_props {u v p : ℝ × ℝ}
    (hu : 0 ≤ u.2) (hv : 0 ≤ v.2) (hdet : 0 < det2 u v)
    (hp : p ∈ mkLin2 u v '' openStdTri) :
    0 < p.2 ∧ 0 < det2 u p ∧ 0 < det2 p v := by
  rcases hp with ⟨⟨a, b⟩, ⟨ha, hb, _⟩, rfl⟩
  have ha' : 0 < a := ha
  have hb' : 0 < b := hb
  refine ⟨?_, ?_, ?_⟩
  · dsimp [mkLin2]
    by_contra hle
    push Not at hle
    have hu0 : u.2 = 0 := by nlinarith
    have hv0 : v.2 = 0 := by nlinarith
    unfold det2 at hdet
    rw [hu0, hv0] at hdet
    linarith
  · have hid : det2 u (mkLin2 u v (a, b)) = b * det2 u v := by dsimp [det2, mkLin2]; ring
    rw [hid]; nlinarith
  · have hid : det2 (mkLin2 u v (a, b)) v = a * det2 u v := by dsimp [det2, mkLin2]; ring
    rw [hid]; nlinarith

private lemma upper_chain_det2_pos {uR : ℕ → ℝ × ℝ} {K : ℕ}
    (hpos_int : ∀ k, 0 < k → k < K → 0 < (uR k).2)
    (hdet : ∀ i < K, 0 < det2 (uR i) (uR (i + 1)))
    {p : ℝ × ℝ} (hp : 0 < p.2) {a : ℕ} (ha0 : 0 < a) :
    ∀ d : ℕ, a + d < K → 0 < det2 p (uR a) → 0 < det2 p (uR (a + d))
  | 0, _, hpa => by simpa using hpa
  | d + 1, hlt, hpa => by
    have had : a + d < K := by omega
    have hprev := upper_chain_det2_pos hpos_int hdet hp ha0 d had hpa
    exact det2_trans_pos_upper hp (hpos_int (a + d) (by omega) had)
      (hpos_int (a + d + 1) (by omega) hlt) hprev (hdet (a + d) had)

private lemma upper_sectors_disjoint_lt {uR : ℕ → ℝ × ℝ} {K : ℕ}
    (hnonneg : ∀ k ≤ K, 0 ≤ (uR k).2)
    (hpos_int : ∀ k, 0 < k → k < K → 0 < (uR k).2)
    (hdet : ∀ i < K, 0 < det2 (uR i) (uR (i + 1)))
    {i j : ℕ} (hij : i < j) (hjK : j < K) :
    Disjoint (mkLin2 (uR i) (uR (i + 1)) '' openStdTri)
             (mkLin2 (uR j) (uR (j + 1)) '' openStdTri) := by
  rw [Set.disjoint_left]
  intro p hpi hpj
  rcases upper_sector_mem_props (hnonneg i (by omega)) (hnonneg (i + 1) (by omega))
    (hdet i (by omega)) hpi with ⟨hp2, _, hp_next⟩
  rcases upper_sector_mem_props (hnonneg j (by omega)) (hnonneg (j + 1) (by omega))
    (hdet j hjK) hpj with ⟨hq2, hprev_q, _⟩
  have hchain := upper_chain_det2_pos hpos_int hdet hp2 (a := i + 1) (by omega)
    (j - (i + 1)) (by omega) hp_next
  have hidx : i + 1 + (j - (i + 1)) = j := by omega
  rw [hidx] at hchain
  have hpp : 0 < det2 p p :=
    det2_trans_pos_upper hp2 (hpos_int j (by omega) hjK) hq2 hchain hprev_q
  have hzero : det2 p p = 0 := by unfold det2; ring
  linarith

private lemma upper_sectors_pairwiseDisjoint {uR : ℕ → ℝ × ℝ} {K : ℕ}
    (hnonneg : ∀ k ≤ K, 0 ≤ (uR k).2)
    (hpos_int : ∀ k, 0 < k → k < K → 0 < (uR k).2)
    (hdet : ∀ i < K, 0 < det2 (uR i) (uR (i + 1))) :
    ((Finset.range K : Set ℕ)).PairwiseDisjoint
      (fun i => mkLin2 (uR i) (uR (i + 1)) '' openStdTri) := by
  intro i hi j hj hij
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact upper_sectors_disjoint_lt hnonneg hpos_int hdet hlt hj
  · exact (upper_sectors_disjoint_lt hnonneg hpos_int hdet hgt hi).symm

/-! ## Single-Pass Zero-`gcd` Upper/Lower Chain Verifier -/

def checkSignY (isLower interior : Bool) (pt : ℚ × ℚ) : Bool :=
  if isLower then
    if interior then ilt pt.2.num uz0 else ile pt.2.num uz0
  else
    if interior then ilt uz0 pt.2.num else ile uz0 pt.2.num

lemma checkSignY_upper_nonneg {interior : Bool} {pt : ℚ × ℚ}
    (hok : checkSignY false interior pt = true) : (0 : ℝ) ≤ (pt.2 : ℝ) := by
  have hden : (0 : ℝ) < (pt.2.den : ℝ) := Nat.cast_pos.mpr pt.2.pos
  rw [Rat.cast_def]
  cases interior
  · change ile uz0 pt.2.num = true at hok
    rw [ile_iff_le] at hok
    have h0 : (uz0 : ℤ) = 0 := rfl; rw [h0] at hok
    exact div_nonneg (by exact_mod_cast hok) hden.le
  · change ilt uz0 pt.2.num = true at hok
    rw [ilt_iff_lt] at hok
    have h0 : (uz0 : ℤ) = 0 := rfl; rw [h0] at hok
    exact div_nonneg (le_of_lt (by exact_mod_cast hok)) hden.le

lemma checkSignY_upper_pos {pt : ℚ × ℚ}
    (hok : checkSignY false true pt = true) : (0 : ℝ) < (pt.2 : ℝ) := by
  change ilt uz0 pt.2.num = true at hok
  rw [ilt_iff_lt] at hok
  have h0 : (uz0 : ℤ) = 0 := rfl; rw [h0] at hok
  rw [Rat.cast_def]
  exact div_pos (by exact_mod_cast hok) (Nat.cast_pos.mpr pt.2.pos)

lemma checkSignY_lower_nonpos {interior : Bool} {pt : ℚ × ℚ}
    (hok : checkSignY true interior pt = true) : (pt.2 : ℝ) ≤ 0 := by
  have hden : (0 : ℝ) < (pt.2.den : ℝ) := Nat.cast_pos.mpr pt.2.pos
  rw [Rat.cast_def]
  cases interior
  · change ile pt.2.num uz0 = true at hok
    rw [ile_iff_le] at hok
    have h0 : (uz0 : ℤ) = 0 := rfl; rw [h0] at hok
    exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hok) hden.le
  · change ilt pt.2.num uz0 = true at hok
    rw [ilt_iff_lt] at hok
    have h0 : (uz0 : ℤ) = 0 := rfl; rw [h0] at hok
    exact div_nonpos_of_nonpos_of_nonneg (le_of_lt (by exact_mod_cast hok)) hden.le

lemma checkSignY_lower_neg {pt : ℚ × ℚ}
    (hok : checkSignY true true pt = true) : (pt.2 : ℝ) < 0 := by
  change ilt pt.2.num uz0 = true at hok
  rw [ilt_iff_lt] at hok
  have h0 : (uz0 : ℤ) = 0 := rfl; rw [h0] at hok
  rw [Rat.cast_def]
  exact div_neg_of_neg_of_pos (by exact_mod_cast hok) (Nat.cast_pos.mpr pt.2.pos)

def checkTaggedEdgesFast (hs₁ hs₂ : List RatHalfPlane) (isLower isFirst : Bool) :
    List (Bool × (ℚ × ℚ)) → List ℤ → Option ℤ
  | [u, v], [dLo] =>
    if ratInTaggedPolyFast hs₁ hs₂ u &&
       ratInTaggedPolyFast hs₁ hs₂ v &&
       checkSignY isLower (!isFirst) u.2 &&
       checkSignY isLower false v.2 &&
       det2GtScaledFast u.2 v.2 dLo then
      some dLo
    else none
  | u :: v :: rest, dLo :: dLos =>
    if ratInTaggedPolyFast hs₁ hs₂ u &&
       checkSignY isLower (!isFirst) u.2 &&
       det2GtScaledFast u.2 v.2 dLo then
      match checkTaggedEdgesFast hs₁ hs₂ isLower false (v :: rest) dLos with
      | none => none
      | some sRest => some (iaddW dLo sRest)
    else none
  | _, _ => none

def verifyConvexUnionFast (hs₁ hs₂ : List RatHalfPlane)
    (upperChain lowerChain : List (Bool × (ℚ × ℚ)))
    (upperDLos lowerDLos : List ℤ) (twoAreaScaled : ℤ) : Bool :=
  ratInHalfPlanesFast (0, 0) hs₁ &&
  match checkTaggedEdgesFast hs₁ hs₂ false true upperChain upperDLos,
        checkTaggedEdgesFast hs₁ hs₂ true true lowerChain lowerDLos with
  | some sU, some sL => ilt twoAreaScaled (iaddW sU sL)
  | _, _ => false

private lemma checkTaggedEdgesFast_props (hs₁ hs₂ : List RatHalfPlane) (isLower : Bool) :
    ∀ (isFirst : Bool) (chain : List (Bool × (ℚ × ℚ))) (dLos : List ℤ) (sumD : ℤ),
      checkTaggedEdgesFast hs₁ hs₂ isLower isFirst chain dLos = some sumD →
      chain.length = dLos.length + 1 ∧
      1 ≤ dLos.length ∧
      sumD = dLos.sum ∧
      (∀ x ∈ chain, ratInTaggedPolyFast hs₁ hs₂ x = true) ∧
      (∀ k < chain.length,
        let pt := (chain[k]?.getD (false, (0, 0))).2
        checkSignY isLower ((if isFirst then 0 < k else true) && decide (k + 1 < chain.length)) pt = true) ∧
      (∀ i < dLos.length,
        let u := (chain[i]?.getD (false, (0, 0))).2
        let v := (chain[i + 1]?.getD (false, (0, 0))).2
        let d := dLos[i]?.getD 0
        det2GtScaledFast u v d = true)
  | _, [], _, _, h => by simp [checkTaggedEdgesFast] at h
  | _, [_], [], _, h => by simp [checkTaggedEdgesFast] at h
  | _, [_], _ :: _, _, h => by simp [checkTaggedEdgesFast] at h
  | _, [_, _], [], _, h => by simp [checkTaggedEdgesFast] at h
  | isFirst, [u, v], [dLo], sumD, h => by
    unfold checkTaggedEdgesFast at h
    split_ifs at h with hc
    simp only [Option.some.injEq] at h
    simp only [Bool.and_eq_true] at hc
    rcases hc with ⟨⟨⟨⟨huIn, hvIn⟩, huS⟩, hvS⟩, hdet⟩
    refine ⟨rfl, le_rfl, by subst h; simp, ?_, ?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> assumption
    · intro k hk
      have hk2 : k = 0 ∨ k = 1 := by simp at hk; omega
      rcases hk2 with rfl | rfl
      · cases isFirst <;> simpa using huS
      · simpa using hvS
    · intro i hi
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      simpa using hdet
  | _, [_, _], _ :: _ :: _, _, h => by simp [checkTaggedEdgesFast] at h
  | _, _ :: _ :: _ :: _, [], _, h => by simp [checkTaggedEdgesFast] at h
  | _, _ :: _ :: _ :: _, [_], _, h => by simp [checkTaggedEdgesFast] at h
  | isFirst, u :: v :: w :: tl, dLo :: d2 :: dtl, sumD, h => by
    unfold checkTaggedEdgesFast at h
    split_ifs at h with hc
    cases hrec : checkTaggedEdgesFast hs₁ hs₂ isLower false (v :: w :: tl) (d2 :: dtl) with
    | none => simp [hrec] at h
    | some sRest =>
      simp only [hrec, Option.some.injEq] at h
      simp only [Bool.and_eq_true] at hc
      rcases hc with ⟨⟨huIn, huS⟩, hdet0⟩
      rcases checkTaggedEdgesFast_props hs₁ hs₂ isLower false (v :: w :: tl) (d2 :: dtl) sRest hrec
        with ⟨hlen, _, hsumR, hmemR, hsignR, hdetR⟩
      refine ⟨by simp at hlen ⊢; omega, by simp, ?_, ?_, ?_, ?_⟩
      · rw [← h, iaddW_eq_add, hsumR]; simp
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hxtl
        · exact huIn
        · exact hmemR x hxtl
      · intro k hk
        cases k with
        | zero =>
          have hlt0 : 0 + 1 < (u :: v :: w :: tl).length := by simp
          cases isFirst <;> simpa [hlt0] using huS
        | succ k' =>
          have hk' : k' < (v :: w :: tl).length := by simp at hk ⊢; omega
          have hs' := hsignR k' hk'
          have hltEq : decide (k' + 1 + 1 < (u :: v :: w :: tl).length) =
              decide (k' + 1 < (v :: w :: tl).length) := rfl
          simpa [hltEq] using hs'
      · intro i hi
        cases i with
        | zero => simpa using hdet0
        | succ i' =>
          have hi' : i' < (d2 :: dtl).length := by simp at hi ⊢; omega
          exact hdetR i' hi'

private lemma sum_div_const_int_cast (l : List ℤ) (S : ℝ) :
    (∑ i ∈ Finset.range l.length, ((l[i]?.getD 0 : ℤ) : ℝ) / S) = ((l.sum : ℤ) : ℝ) / S := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getElem?_cons_zero, Option.getD_some, List.getElem?_cons_succ, List.sum_cons,
      Int.cast_add]
    rw [ih]; ring

/-- **Soundness of `verifyConvexUnionFast`**:
Every convex set `C ⊆ Plane` containing both `polyOfHalfPlanes hs₁` and `polyOfHalfPlanes hs₂` has
planar Lebesgue measure strictly greater than
`ENNReal.ofReal ((twoAreaScaled : ℝ) / (2 * 10^20))`. -/
theorem volume_gt_of_verifyConvexUnionFast
    {hs₁ hs₂ : List RatHalfPlane}
    {upperChain lowerChain : List (Bool × (ℚ × ℚ))}
    {upperDLos lowerDLos : List ℤ} {twoAreaScaled : ℤ}
    (hok : verifyConvexUnionFast hs₁ hs₂ upperChain lowerChain upperDLos lowerDLos twoAreaScaled = true)
    {C : Set Plane} (hC : Convex ℝ C)
    (hsub₁ : polyOfHalfPlanes hs₁ ⊆ C) (hsub₂ : polyOfHalfPlanes hs₂ ⊆ C) :
    ENNReal.ofReal ((twoAreaScaled : ℝ) / (200000000000000000000 : ℝ)) < volume C := by
  unfold verifyConvexUnionFast at hok
  rw [Bool.and_eq_true] at hok
  rcases hok with ⟨h0_in, hm⟩
  cases hU : checkTaggedEdgesFast hs₁ hs₂ false true upperChain upperDLos with
  | none => simp [hU] at hm
  | some sU =>
    cases hL : checkTaggedEdgesFast hs₁ hs₂ true true lowerChain lowerDLos with
    | none => simp [hU, hL] at hm
    | some sL =>
      simp only [hU, hL, ilt_iff_lt, iaddW_eq_add] at hm
      rcases checkTaggedEdgesFast_props hs₁ hs₂ false true upperChain upperDLos sU hU
        with ⟨hlenU, hKU1, hsumU, hmemU, hsignU, hdetU⟩
      rcases checkTaggedEdgesFast_props hs₁ hs₂ true true lowerChain lowerDLos sL hL
        with ⟨hlenL, hKL1, hsumL, hmemL, hsignL, hdetL⟩
      set KU := upperDLos.length
      set KL := lowerDLos.length
      let uQ (k : ℕ) : ℚ × ℚ := (upperChain[k]?.getD (false, (0, 0))).2
      let lQ (k : ℕ) : ℚ × ℚ := (lowerChain[k]?.getD (false, (0, 0))).2
      let uR (k : ℕ) : ℝ × ℝ := ((uQ k).1, (uQ k).2)
      let lR (k : ℕ) : ℝ × ℝ := ((lQ k).1, (lQ k).2)
      let nlR (k : ℕ) : ℝ × ℝ := (-(lR k).1, -(lR k).2)
      have h0C : (0 : Plane) ∈ C := by
        have h0' := hsub₁ (mem_polyOfHalfPlanes_of_fast h0_in)
        simpa using h0'
      have huC : ∀ k ≤ KU, mkPt (uR k).1 (uR k).2 ∈ C := by
        intro k hk
        have hlt : k < upperChain.length := by omega
        have hget : upperChain[k]? = some (upperChain[k]'hlt) := List.getElem?_eq_getElem hlt
        have hin := hmemU _ (List.getElem_mem hlt)
        dsimp [uR, uQ]; rw [hget]; dsimp
        exact mem_superset_of_taggedFast hsub₁ hsub₂ hin
      have hlC : ∀ k ≤ KL, mkPt (lR k).1 (lR k).2 ∈ C := by
        intro k hk
        have hlt : k < lowerChain.length := by omega
        have hget : lowerChain[k]? = some (lowerChain[k]'hlt) := List.getElem?_eq_getElem hlt
        have hin := hmemL _ (List.getElem_mem hlt)
        dsimp [lR, lQ]; rw [hget]; dsimp
        exact mem_superset_of_taggedFast hsub₁ hsub₂ hin
      have hu_nn : ∀ k ≤ KU, 0 ≤ (uR k).2 := by
        intro k hk
        exact checkSignY_upper_nonneg (hsignU k (by omega))
      have hu_pos : ∀ k, 0 < k → k < KU → 0 < (uR k).2 := by
        intro k hk0 hkK
        have hs := hsignU k (by omega)
        dsimp only at hs
        have htrue : ((if true = true then decide (0 < k) else true) && decide (k + 1 < upperChain.length)) = true := by
          simp [hk0]; omega
        rw [htrue] at hs
        exact checkSignY_upper_pos hs
      have hu_det_pair : ∀ i < KU,
          (upperDLos[i]?.getD 0 : ℝ) / (100000000000000000000 : ℝ) < det2 (uR i) (uR (i + 1)) ∧
          0 < det2 (uR i) (uR (i + 1)) := by
        intro i hi
        rcases det2_gt_of_det2GtScaledFast (hdetU i hi) with ⟨hd0, hgt⟩
        have hd0R : (0 : ℝ) < (upperDLos[i]?.getD 0 : ℝ) / (100000000000000000000 : ℝ) :=
          div_pos (by exact_mod_cast hd0) (by norm_num)
        exact ⟨hgt, lt_trans hd0R hgt⟩
      have hu_det : ∀ i < KU, 0 < det2 (uR i) (uR (i + 1)) := fun i hi => (hu_det_pair i hi).2
      have hnl_nn : ∀ k ≤ KL, 0 ≤ (nlR k).2 := by
        intro k hk
        have h1 := checkSignY_lower_nonpos (hsignL k (by omega))
        dsimp [nlR, lR]; linarith
      have hnl_pos : ∀ k, 0 < k → k < KL → 0 < (nlR k).2 := by
        intro k hk0 hkK
        have hs := hsignL k (by omega)
        dsimp only at hs
        have htrue : ((if true = true then decide (0 < k) else true) && decide (k + 1 < lowerChain.length)) = true := by
          simp [hk0]; omega
        rw [htrue] at hs
        have h1 := checkSignY_lower_neg hs
        dsimp [nlR, lR]; linarith
      have hl_det_pair : ∀ i < KL,
          (lowerDLos[i]?.getD 0 : ℝ) / (100000000000000000000 : ℝ) < det2 (lR i) (lR (i + 1)) ∧
          0 < det2 (lR i) (lR (i + 1)) := by
        intro i hi
        rcases det2_gt_of_det2GtScaledFast (hdetL i hi) with ⟨hd0, hgt⟩
        have hd0R : (0 : ℝ) < (lowerDLos[i]?.getD 0 : ℝ) / (100000000000000000000 : ℝ) :=
          div_pos (by exact_mod_cast hd0) (by norm_num)
        exact ⟨hgt, lt_trans hd0R hgt⟩
      have hl_det : ∀ i < KL, 0 < det2 (lR i) (lR (i + 1)) := fun i hi => (hl_det_pair i hi).2
      have hnl_det : ∀ i < KL, 0 < det2 (nlR i) (nlR (i + 1)) := by
        intro i hi
        have hid : det2 (nlR i) (nlR (i + 1)) = det2 (lR i) (lR (i + 1)) := by
          dsimp [nlR]; unfold det2; ring
        rw [hid]; exact hl_det i hi
      let TU (i : ℕ) : Set (ℝ × ℝ) := mkLin2 (uR i) (uR (i + 1)) '' openStdTri
      let TL (i : ℕ) : Set (ℝ × ℝ) := mkLin2 (lR i) (lR (i + 1)) '' openStdTri
      let SU : Set (ℝ × ℝ) := ⋃ i ∈ Finset.range KU, TU i
      let SL : Set (ℝ × ℝ) := ⋃ i ∈ Finset.range KL, TL i
      have hpdU : ((Finset.range KU : Set ℕ)).PairwiseDisjoint TU :=
        upper_sectors_pairwiseDisjoint hu_nn hu_pos hu_det
      have hpdNL := upper_sectors_pairwiseDisjoint hnl_nn hnl_pos hnl_det
      have hpdL : ((Finset.range KL : Set ℕ)).PairwiseDisjoint TL := by
        intro i hi j hj hij
        have hd : Disjoint (mkLin2 (nlR i) (nlR (i + 1)) '' openStdTri)
                           (mkLin2 (nlR j) (nlR (j + 1)) '' openStdTri) := hpdNL hi hj hij
        change Disjoint (TL i) (TL j)
        rw [Set.disjoint_left] at hd ⊢
        intro p hpi hpj
        have hneg_mem : ∀ {k : ℕ} {q : ℝ × ℝ}, q ∈ TL k →
            (-q.1, -q.2) ∈ mkLin2 (nlR k) (nlR (k + 1)) '' openStdTri := by
          rintro k _ ⟨ab, hab, rfl⟩
          refine ⟨ab, hab, ?_⟩
          ext <;> dsimp [mkLin2, nlR] <;> ring
        exact hd (hneg_mem hpi) (hneg_mem hpj)
      have hmeasTU : ∀ i ∈ Finset.range KU, MeasurableSet (TU i) :=
        fun i hi => measurableSet_sector_openStdTri _ _ (hu_det i (Finset.mem_range.mp hi))
      have hmeasTL : ∀ i ∈ Finset.range KL, MeasurableSet (TL i) :=
        fun i hi => measurableSet_sector_openStdTri _ _ (hl_det i (Finset.mem_range.mp hi))
      have hmeasSL : MeasurableSet SL :=
        Finset.measurableSet_biUnion (Finset.range KL) hmeasTL
      have hdisjUL : Disjoint SU SL := by
        rw [Set.disjoint_left]
        intro p hpU hpL
        simp only [SU, SL, Set.mem_iUnion, Finset.mem_range] at hpU hpL
        rcases hpU with ⟨i, hi, hpi⟩
        rcases hpL with ⟨j, hj, hpj⟩
        have hp_pos : 0 < p.2 :=
          (upper_sector_mem_props (hu_nn i (by omega)) (hu_nn (i + 1) (by omega)) (hu_det i hi) hpi).1
        have hneg_p : (-p.1, -p.2) ∈ mkLin2 (nlR j) (nlR (j + 1)) '' openStdTri := by
          rcases hpj with ⟨ab, hab, rfl⟩
          refine ⟨ab, hab, ?_⟩
          ext <;> dsimp [mkLin2, nlR] <;> ring
        have hp_neg : 0 < (-p.1, -p.2).2 :=
          (upper_sector_mem_props (hnl_nn j (by omega)) (hnl_nn (j + 1) (by omega)) (hnl_det j hj) hneg_p).1
        dsimp at hp_neg; linarith
      have hsubC : SU ∪ SL ⊆ euc2EquivProd '' C := by
        rintro p (hpU | hpL)
        · simp only [SU, Set.mem_iUnion, Finset.mem_range] at hpU
          rcases hpU with ⟨i, hi, hpi⟩
          exact sector_openStdTri_subset_image_convex hC h0C (huC i (by omega)) (huC (i + 1) (by omega)) hpi
        · simp only [SL, Set.mem_iUnion, Finset.mem_range] at hpL
          rcases hpL with ⟨j, hj, hpj⟩
          exact sector_openStdTri_subset_image_convex hC h0C (hlC j (by omega)) (hlC (j + 1) (by omega)) hpj
      have hvolU : volume SU = ENNReal.ofReal (∑ i ∈ Finset.range KU, det2 (uR i) (uR (i + 1)) / 2) := by
        rw [measure_biUnion_finset hpdU hmeasTU]
        calc ∑ i ∈ Finset.range KU, volume (TU i)
          _ = ∑ i ∈ Finset.range KU, ENNReal.ofReal (det2 (uR i) (uR (i + 1)) / 2) :=
            Finset.sum_congr rfl fun i hi => volume_sector_openStdTri _ _ (hu_det i (Finset.mem_range.mp hi))
          _ = ENNReal.ofReal (∑ i ∈ Finset.range KU, det2 (uR i) (uR (i + 1)) / 2) := by
            rw [ENNReal.ofReal_sum_of_nonneg]
            intro i hi; linarith [hu_det i (Finset.mem_range.mp hi)]
      have hvolL : volume SL = ENNReal.ofReal (∑ i ∈ Finset.range KL, det2 (lR i) (lR (i + 1)) / 2) := by
        rw [measure_biUnion_finset hpdL hmeasTL]
        calc ∑ i ∈ Finset.range KL, volume (TL i)
          _ = ∑ i ∈ Finset.range KL, ENNReal.ofReal (det2 (lR i) (lR (i + 1)) / 2) :=
            Finset.sum_congr rfl fun i hi => volume_sector_openStdTri _ _ (hl_det i (Finset.mem_range.mp hi))
          _ = ENNReal.ofReal (∑ i ∈ Finset.range KL, det2 (lR i) (lR (i + 1)) / 2) := by
            rw [ENNReal.ofReal_sum_of_nonneg]
            intro i hi; linarith [hl_det i (Finset.mem_range.mp hi)]
      have hsumU_nn : 0 ≤ ∑ i ∈ Finset.range KU, det2 (uR i) (uR (i + 1)) / 2 :=
        Finset.sum_nonneg fun i hi => by linarith [hu_det i (Finset.mem_range.mp hi)]
      have hsumL_nn : 0 ≤ ∑ i ∈ Finset.range KL, det2 (lR i) (lR (i + 1)) / 2 :=
        Finset.sum_nonneg fun i hi => by linarith [hl_det i (Finset.mem_range.mp hi)]
      have hU_lb : ((sU : ℤ) : ℝ) / (200000000000000000000 : ℝ) ≤
          ∑ i ∈ Finset.range KU, det2 (uR i) (uR (i + 1)) / 2 := by
        rw [hsumU, ← sum_div_const_int_cast upperDLos 200000000000000000000]
        refine Finset.sum_le_sum fun i hi => ?_
        have h1 := (hu_det_pair i (Finset.mem_range.mp hi)).1
        linarith
      have hL_lb : ((sL : ℤ) : ℝ) / (200000000000000000000 : ℝ) ≤
          ∑ i ∈ Finset.range KL, det2 (lR i) (lR (i + 1)) / 2 := by
        rw [hsumL, ← sum_div_const_int_cast lowerDLos 200000000000000000000]
        refine Finset.sum_le_sum fun i hi => ?_
        have h1 := (hl_det_pair i (Finset.mem_range.mp hi)).1
        linarith
      have hmR : (twoAreaScaled : ℝ) < (sU : ℝ) + (sL : ℝ) := by exact_mod_cast hm
      have htot_gt : (twoAreaScaled : ℝ) / (200000000000000000000 : ℝ) <
          (∑ i ∈ Finset.range KU, det2 (uR i) (uR (i + 1)) / 2) +
          (∑ i ∈ Finset.range KL, det2 (lR i) (lR (i + 1)) / 2) := by
        linarith
      have htot_pos : 0 < (∑ i ∈ Finset.range KU, det2 (uR i) (uR (i + 1)) / 2) +
          (∑ i ∈ Finset.range KL, det2 (lR i) (lR (i + 1)) / 2) := by
        have h0_mem : 0 ∈ Finset.range KU := Finset.mem_range.mpr (by omega)
        have hle0 := Finset.single_le_sum
          (f := fun i => det2 (uR i) (uR (i + 1)) / 2)
          (fun i hi => by linarith [hu_det i (Finset.mem_range.mp hi)]) h0_mem
        have h0pos : 0 < det2 (uR 0) (uR 1) / 2 := by linarith [hu_det 0 (by omega)]
        linarith
      rw [← volume_image_euc2EquivProd C]
      refine lt_of_lt_of_le ?_ (measure_mono hsubC)
      rw [measure_union hdisjUL hmeasSL, hvolU, hvolL, ← ENNReal.ofReal_add hsumU_nn hsumL_nn]
      exact (ENNReal.ofReal_lt_ofReal_iff htot_pos).mpr htot_gt

/-! ## Explicit `197`-Vertex Convex Hull of `gentleLeftCut ∪ gentleRightCut` (`> 0.8440880122`) -/

/-- Tagged upper-half-plane boundary chain (`y ≥ 0`, `97` vertices; `false` = left-cut polygon,
`true` = right-cut polygon, including the bridging hull edge `left[146] -> right[146]`). -/
def gentleUnionHullUpperChain : List (Bool × (ℚ × ℚ)) := [
  (false, ((qmk 1000000000000041 2000000000000000), (qmk 0 1))),
  (false, ((qmk 1000000000000041 2000000000000000), (qmk 5000000000000205 17320508075688772))),
  (false, ((qmk 16807018275418774048528005311 121610957343871434665225278027), (qmk 121017164866614324108934070495 243221914687742869330450556054))),
  (false, ((qmk 65173074767872630970868362433 486443829375486047079467750416), (qmk 243207492195694169398098174383 486443829375486047079467750416))),
  (false, ((qmk 31556196985632344678576547131 243221914687743187444549926545), (qmk 122185322182681409900553485716 243221914687743187444549926545))),
  (false, ((qmk 6782897719281496928441902121 54049314375053254313879685110), (qmk 245523758718677540911104382363 486443829375479288824917165990))),
  (false, ((qmk 6552686685521360442587920817 54049314375054450839982486622), (qmk 82222269323204033549603913791 162147943125163352519947459866))),
  (false, ((qmk 56896745086861652242729668814 486443829375479956920508081595), (qmk 49559953014059627751553125501 97288765875095991384101616319))),
  (false, ((qmk 3654254892213526717181717622 32429588625032723156690156389), (qmk 16594840214113114584888121215 32429588625032723156690156389))),
  (false, ((qmk 941526149047956220824436186 8686496953133572666645436909), (qmk 31254411978022003755791287200 60805478671935008666518058363))),
  (false, ((qmk 25315858696957160654429248646 243221914687740953466490358371), (qmk 125568908289117824403554006748 243221914687740953466490358371))),
  (false, ((qmk 48532632069047125522484573402 486443829375484272914881190903), (qmk 252230139385012872031669524736 486443829375484272914881190903))),
  (false, ((qmk 23214129021239741530039788210 243221914687744358323138010327), (qmk 126656119198504739680773334096 243221914687744358323138010327))),
  (false, ((qmk 22159322554938116832977364614 243221914687743135792640109973), (qmk 127192044004291159734282162614 243221914687743135792640109973))),
  (false, ((qmk 14067947730242906045335308241 162147943125160503143230200513), (qmk 85148554285566237461886428998 162147943125160503143230200513))),
  (false, ((qmk 20041951163709729594615070991 243221914687737809977368100839), (qmk 128248468910700786320816647676 243221914687737809977368100839))),
  (false, ((qmk 18979436341951361367462651511 243221914687743243882999640036), (qmk 32192236003310505185976369464 60805478671935810970749910009))),
  (false, ((qmk 35828804544513741767596926619 486443829375486180328969515284), (qmk 64642122210010928900542358054 121610957343871545082242378821))),
  (false, ((qmk 33693748312855085530685152474 486443829375487271086026704525), (qmk 259588715875077261236426257081 486443829375487271086026704525))),
  (false, ((qmk 1856103206503724929778151385 28614342904440281547516669784), (qmk 15329326175884983179520559763 28614342904440281547516669784))),
  (false, ((qmk 29408873776071150377385406727 486443829375483884813854986530), (qmk 261597952289476211116407894937 486443829375483884813854986530))),
  (false, ((qmk 556309323744884141358792469 9927425089295525338149826894), (qmk 18756208151748866679975400660 34745987812534338683524394129))),
  (false, ((qmk 2092054553444825838684264101 40536985781290533095349166679), (qmk 21963783924449236981357506079 40536985781290533095349166679))),
  (false, ((qmk 5736354522862705445735192698 121610957343871690596606981697), (qmk 66133352010541215360527669420 121610957343871690596606981697))),
  (false, ((qmk 20781498307554695830799564597 486443829375483938238482479505), (qmk 265490894065134640779068662268 486443829375483938238482479505))),
  (false, ((qmk 4653236623570630120065431681 121610957343869860429956459057), (qmk 133218921252698979618912876785 243221914687739720859912918114))),
  (false, ((qmk 8219906982934888305959747055 243221914687740563591642893306), (qmk 66843557738852064309638479998 121610957343870281795821446653))),
  (false, ((qmk 14262152144941995804070395619 486443829375486439428490340255), (qmk 268300037257494537592087762264 486443829375486439428490340255))),
  (false, ((qmk 12080012561285593855978124629 486443829375486399192582826319), (qmk 269215239504393049492204945402 486443829375486399192582826319))),
  (false, ((qmk 9893446850611054037281511014 486443829375481578244500157257), (qmk 270119816039781564170860103582 486443829375481578244500157257))),
  (false, ((qmk 7702506753499475296786452865 486443829375483406543749712163), (qmk 271013745458723103871163758931 486443829375483406543749712163))),
  (false, ((qmk 5507244113847832510996446933 486443829375489592284740921935), (qmk 54379401321658921272422298304 97288765875097918456948184387))),
  (false, ((qmk 254439298305747685714881731 37418756105806291853598956770), (qmk 2098227527599614128840052569 3741875610580629185359895677))),
  (false, ((qmk 4717773902773505967770190 2078819783655904882001464789), (qmk 10524286182696318392510494469 18709378052903143938013183101))),
  (false, ((qmk (-29999801) 7193809332057749), (qmk 37816570903656133713755679582565 67123397907384757796059527363399))),
  (false, ((qmk (-61396058351701625279122427) 114716853872147787457419604830), (qmk 12921304747559131879112720785 22943370774429557491483920966))),
  (false, ((qmk (-184133545321534776726787999) 114716853872147577738031443446), (qmk 64559047781092711336110256533 114716853872147577738031443446))),
  (false, ((qmk (-34090720955499803329326829) 12746317096905472367740891995), (qmk 21503810351683013987843203591 38238951290716417103222675985))),
  (false, ((qmk (-143148242248408912581233799) 38238951290717776688248676779), (qmk 64463673622324530195423924427 114716853872153330064746030337))),
  (false, ((qmk (-50183463489457379994537883) 10428804897467443591712650021), (qmk 5855979595068750433340172145 10428804897467443591712650021))),
  (false, ((qmk (-674536442197599862763552917) 114716853872152961798976359199), (qmk 21455912296134706995474935652 38238951290717653932992119733))),
  (false, ((qmk (-132833266157499794104270367) 19119475645357704458486831929), (qmk 32159778856733478412535985128 57358426936073113375460495787))),
  (false, ((qmk (-459703700756026155277658132) 57358426936075149730476804581), (qmk 32135619042173016842622611833 57358426936075149730476804581))),
  (false, ((qmk (-19447144938299228528992387867) 661874060965390144601973765617), (qmk 365219993933380509214104942725 661874060965390144601973765617))),
  (false, ((qmk (-2969284857618361131002633899) 71986654147015243818765039219), (qmk 39370541339810546663151424942 71986654147015243818765039219))),
  (true, ((qmk (-6203112206014537318307268923) 129028438317210673410201465314), (qmk 245701687033144495466452207262 451599534110237356935705128599))),
  (true, ((qmk (-226134912191025373092784344747) 3618851403159417084867282286615), (qmk 389359108406405068109162757611 723770280631883416973456457323))),
  (false, ((qmk (-5866186176641222600150627662) 92567273007172550408049992605), (qmk 39807358263860356661487418007 74053818405738040326439994084))),
  (false, ((qmk (-5858529764740576008843557258) 89877293950829958564971299271), (qmk 192945532916616477021912627545 359509175803319834259885197084))),
  (false, ((qmk (-2938281112305492280126448323) 43818648185162797123074732829), (qmk 93912132777489728401484575309 175274592740651188492298931316))),
  (false, ((qmk (-370087277812393288373728975) 5364231567987288959073328351), (qmk 22953313096092057638707530777 42913852543898311672586626808))),
  (false, ((qmk (-2997223358903129456935574685) 42216513462477665969676345949), (qmk 180314362626805660429927193907 337732107699821327757410767592))),
  (false, ((qmk (-12194935940833685426269848210) 166883456833175659805790246319), (qmk 177858192405527635481070747273 333766913666351319611580492638))),
  (false, ((qmk (-4155069752205637993877964794) 55230793808083456147541777501), (qmk 58745462071497575933751349859 110461587616166912295083555002))),
  (false, ((qmk (-55673491187600374293935326) 718632579735590206737916523), (qmk 12531095131913536135188276913 23612213334169392507102971470))),
  (false, ((qmk (-6610129696305708920221438006) 82831808706206914670334215675), (qmk 87724770762345330840692889277 165663617412413829340668431350))),
  (false, ((qmk (-1247160356841177389032050185) 15166927359064175012879948202), (qmk 176281973164072043749324706815 333672401899411850283358860444))),
  (false, ((qmk (-9539589883081739534408595037) 112548015087648747560397652304), (qmk 44486143753561433165936812553 84411011315736560670298239228))),
  (false, ((qmk (-30005753927770584972949133087) 343300401271187138859045521399), (qmk 180459098101806192073017343234 343300401271187138859045521399))),
  (false, ((qmk (-1664438913985317729200807423) 18459113189379413591265454303), (qmk 9676749441328496356916079598 18459113189379413591265454303))),
  (false, ((qmk (-11168577561106820181981006182) 120007048000837955008844155175), (qmk 62729068091417875121391108999 120007048000837955008844155175))),
  (false, ((qmk (-11895929492538455058169416640) 123778462263635963275063695829), (qmk 64501937940661179849177693873 123778462263635963275063695829))),
  (false, ((qmk (-38216454751486161448574124978) 384845707052228044622561484131), (qmk 199891476104884415460958496656 384845707052228044622561484131))),
  (false, ((qmk (-3243036317007723957317839458) 31992435957670502757269020633), (qmk 16581596336854937258873263264 31992435957670502757269020633))),
  (false, ((qmk (-3270073000926268482381411023) 31992435957674593644515774217), (qmk 16567041455108290532280586663 31992435957674593644515774217))),
  (false, ((qmk (-1978257421802000198433858169) 19195461574604094331778888003), (qmk 49657381892951486358397494339 95977307873020471658894440015))),
  (false, ((qmk (-997231319506008793624471741) 9597730787301425875604424503), (qmk 24806780816867470935699826671 47988653936507129378022122515))),
  (false, ((qmk (-10053297186278878796055771721) 95977307873016952639291215968), (qmk 49569663628054077369830706765 95977307873016952639291215968))),
  (false, ((qmk (-5067119504047160769584570692) 47988653936506951628401726239), (qmk 24762843958161421119667316593 47988653936506951628401726239))),
  (false, ((qmk (-340504619530691017641298645) 3199243595767442559756354817), (qmk 8246939089845675818674124193 15996217978837212798781774085))),
  (false, ((qmk (-1715999307535903858753867079) 15996217978835075275058766824), (qmk 8239583922813277240169052377 15996217978835075275058766824))),
  (false, ((qmk (-109229586437396268521729272) 1010287451294987280104183595), (qmk 9878658990077632250984837848 19195461574604758321979488305))),
  (false, ((qmk (-1045758311044545143586101668) 9597730787301745616283865545), (qmk 4934900882032021203867338182 9597730787301745616283865545))),
  (false, ((qmk (-5269156483746874235282373247) 47988653936507886846829004866), (qmk 24652322593741050912538507619 47988653936507886846829004866))),
  (false, ((qmk (-10619000208347870731061721600) 95977307873024702676326573611), (qmk 49260204092734764508157016929 95977307873024702676326573611))),
  (false, ((qmk (-3566548252886584805234797203) 31992435957672762100267158272), (qmk 8202614262835481503393274273 15996217978836381050133579136))),
  (false, ((qmk (-399268390524371835157579925) 3554715106407908168203431661), (qmk 1821151469678760987349947308 3554715106407908168203431661))),
  (false, ((qmk (-1810134248433424033001100148) 15996217978835649693608530013), (qmk 8187736074459157152519680533 15996217978835649693608530013))),
  (false, ((qmk (-10941321523772984695854617099) 95977307873017249006486409427), (qmk 16360555304817226255645454590 31992435957672416335495469809))),
  (false, ((qmk (-5510897284751376963382592125) 47988653936510288416777841721), (qmk 1485964791686057913255052091 2908403268879411419198657074))),
  (false, ((qmk (-396508019773844585774030980) 3427760995465002249944183299), (qmk 24495966560803735758067558189 47988653936510031499218566186))),
  (false, ((qmk (-99844744662151238891425556) 856940248866248183049140543), (qmk 6118368867966422267528163569 11997163484127474562687967602))),
  (false, ((qmk (-5631477520476237827215880791) 47988653936507157202427759563), (qmk 24450945816716823790890180011 47988653936507157202427759563))),
  (false, ((qmk (-3781085132009196634706353892) 31992435957674497481439742185), (qmk 48856755232235526063314342339 95977307873023492444319226555))),
  (false, ((qmk (-11423512393418297814291082879) 95977307873018986354932568830), (qmk 48811541781697705379830332731 95977307873018986354932568830))),
  (false, ((qmk (-5751862979589771340310916691) 47988653936507062341303605505), (qmk 48766251323485432590300849793 95977307873014124682607211010))),
  (false, ((qmk (-11583896019425355369354194407) 95977307873012658828967539845), (qmk 48720883899318642205180223356 95977307873012658828967539845))),
  (false, ((qmk (-3888007500120855425425451519) 31992435957674917301257906645), (qmk 16225146516987314949198931252 31992435957674917301257906645))),
  (false, ((qmk (-11744105328059087553082728209) 95977307873010446583257863687), (qmk 48629918320323502450012881674 95977307873010446583257863687))),
  (false, ((qmk (-11824144428893297679153101391) 95977307873022988981406611400), (qmk 48584320249282504374032833677 95977307873022988981406611400))),
  (false, ((qmk (-11904139729022849238142701960) 95977307873018186195398596791), (qmk 48538645379881231596890197200 95977307873018186195398596791))),
  (false, ((qmk (-521047441512496802905787260) 4172926429261435096461566741), (qmk 2108386684964665868534850392 4172926429261435096461566741))),
  (false, ((qmk (-12063998632570985229932824078) 95977307873017413988840272775), (qmk 48447065414332736000134975689 95977307873017413988840272775))),
  (false, ((qmk (-934143237595723450144259752) 7382869836386207246949503575), (qmk 3723166184810683054439546451 7382869836386207246949503575))),
  (false, ((qmk (-12223681449742580734752446524) 95977307873024951183780817087), (qmk 16118392920363904692754032281 31992435957674983727926939029))),
  (false, ((qmk (-5000000000000206) 10000000000000001), (qmk 12500000000000515000000000000000 43301270189221934330127018922193))),
  (false, ((qmk (-5000000000000206) 10000000000000001), (qmk 0 1)))
]

/-- Tagged lower-half-plane boundary chain (`y ≤ 0`, `104` vertices). -/
def gentleUnionHullLowerChain : List (Bool × (ℚ × ℚ)) := [
  (false, ((qmk (-5000000000000206) 10000000000000001), (qmk 0 1))),
  (false, ((qmk (-5000000000000206) 10000000000000001), (qmk (-2916593471855000346043034257) 23006121321450002300612132145))),
  (false, ((qmk (-479294143460608706303629285) 958588388393822088040848856), (qmk (-30436315499686085025743501) 239647097098455522010212214))),
  (false, ((qmk (-11503057007707915359646844621) 23006121321445121385431110391), (qmk (-2927179103654583536156078371) 23006121321445121385431110391))),
  (false, ((qmk (-11503053354690448756999623981) 23006121321440047411028018183), (qmk (-2932471918649142162585104475) 23006121321440047411028018183))),
  (false, ((qmk (-11503048484007320808101495421) 23006121321446324328019181825), (qmk (-2937764732658516761954018563) 23006121321446324328019181825))),
  (false, ((qmk (-5751521197826809048288395863) 11503060660726832408813507235), (qmk (-1471528772713835456190804473) 11503060660726832408813507235))),
  (false, ((qmk (-5751517544809797394222114321) 11503060660720896572378193799), (qmk (-1474175178308284880616874534) 11503060660720896572378193799))),
  (false, ((qmk (-11503026565925329187495201737) 23006121321450284040376246363), (qmk (-2953643166020159351224711273) 23006121321450284040376246363))),
  (false, ((qmk (-3834338941517049645728788384) 7668707107146227494580156005), (qmk (-2958935973288382128363827567) 23006121321438682483740468015))),
  (false, ((qmk (-319527940708811403980441311) 639058925595736399735887436), (qmk (-988076259403725820555219073) 7668707107148836796830649232))),
  (false, ((qmk (-1917165614802309048944602039) 3834353553575524534243766803), (qmk (-2969521580468466776993836111) 23006121321453147205462600818))),
  (false, ((qmk (-1045725481311954263741025716) 2091465574676181406751386771), (qmk (-2974814379750174548069320623) 23006121321437995474265254481))),
  (false, ((qmk (-5751482841197667013023121903) 11503060660725162070253690030), (qmk (-745026793960301991934159734) 5751530330362581035126845015))),
  (false, ((qmk (-11502949852685814394972113152) 23006121321449301293893316227), (qmk (-2985399968421461700495683067) 23006121321449301293893316227))),
  (false, ((qmk (-11502932805308359980757081466) 23006121321444177732178100721), (qmk (-996897585741946974005901910) 7668707107148059244059366907))),
  (false, ((qmk (-11502914540268494835251189351) 23006121321444022548838057851), (qmk (-332887282438803092090112850) 2556235702382669172093117539))),
  (false, ((qmk (-11502895057566527511732556033) 23006121321447833627662604289), (qmk (-333475369150721683879370855) 2556235702383092625295844921))),
  (false, ((qmk (-11502874357198150341837523373) 23006121321444655005696579216), (qmk (-3006571098127522211069943077) 23006121321444655005696579216))),
  (false, ((qmk (-250062009547148742477894248) 500133072205289443122575423), (qmk (-65475301499829572033195327) 500133072205289443122575423))),
  (false, ((qmk (-5751414651742050518496662698) 11503060660726324351015669073), (qmk (-1508578317345130982092737777) 11503060660726324351015669073))),
  (false, ((qmk (-11502804950129742902647323375) 23006121321441522967086606799), (qmk (-3022449394901683955581119684) 23006121321441522967086606799))),
  (false, ((qmk (-11502779379126159481086474123) 23006121321448557664772189483), (qmk (-3027742149396250873314913640) 23006121321448557664772189483))),
  (false, ((qmk (-11502752590459298866297947423) 23006121321442447730753262442), (qmk (-3033034897838798133727413031) 23006121321442447730753262442))),
  (false, ((qmk (-11502724584144585730015155153) 23006121321451777001654677723), (qmk (-3038327640009145649993110069) 23006121321451777001654677723))),
  (false, ((qmk (-11502695360167947911921301573) 23006121321445010554899628643), (qmk (-3043620375582099422038414379) 23006121321445010554899628643))),
  (false, ((qmk (-5751332459270088566080628605) 11503060660720328266228516352), (qmk (-381114138035308828733112317) 2875765165180082066557129088))),
  (false, ((qmk (-11502633259266911960945471329) 23006121321447046097648328280), (qmk (-763551456463761832461626603) 5751530330361761524412082070))),
  (false, ((qmk (-11502600382344160101882238841) 23006121321452625854844059972), (qmk (-3059498539999633459334539933) 23006121321452625854844059972))),
  (false, ((qmk (-11502566287767787993144167705) 23006121321445534237643989862), (qmk (-3064791246425993050367283781) 23006121321445534237643989862))),
  (false, ((qmk (-11502530975548452166841989979) 23006121321443964338792066970), (qmk (-1535041972446948213239026456) 11503060660721982169396033485))),
  (false, ((qmk (-11502494445687418955366529392) 23006121321446114305100676375), (qmk (-615075327015623316173508299) 4601224264289222861020135275))),
  (false, ((qmk (-11502456698185379508681731292) 23006121321449982199209363229), (qmk (-3080669316733398881142273652) 23006121321449982199209363229))),
  (false, ((qmk (-2795901731068849312410960747387) 5592106603110433639259961361522), (qmk (-374733350407272883023244897544) 2796053301555216819629980680761))),
  (false, ((qmk (-22792120112785946190444398583360) 45633055697331920920758650799061), (qmk (-6481333668665730938478574101563) 45633055697331920920758650799061))),
  (false, ((qmk (-21562570457136200625600625049) 43180878438546951664515199556), (qmk (-6141060238869324543482679169) 43180878438546951664515199556))),
  (false, ((qmk (-10776511085741136543873161891) 21590439219269207072796919804), (qmk (-3078537915823723029084842971) 21590439219269207072796919804))),
  (false, ((qmk (-7181155657012828338706368811) 14393626146178771057034817498), (qmk (-685898588879537407254722109) 4797875382059590352344939166))),
  (false, ((qmk (-10766952428799876403090696547) 21590439219271022259913408549), (qmk (-3094547320334072253318649498) 21590439219271022259913408549))),
  (false, ((qmk (-21524335832941035811453028867) 43180878438540113963148139717), (qmk (-6205097850917873823309437978) 43180878438540113963148139717))),
  (false, ((qmk (-5378689974710708718192657468) 10795219609635655765279895221), (qmk (-222182033132112149506119070) 1542174229947950823611413603))),
  (false, ((qmk (-5376294264275460841762857806) 10795219609634471960243313155), (qmk (-1559272966999674326213435056) 10795219609634471960243313155))),
  (false, ((qmk (-826753358057866755607003778) 1660803016867193888960688683), (qmk (-3126541334427667100898692338) 21590439219273520556488952879))),
  (false, ((qmk (-10742995328903774518790989398) 21590439219269982971804598767), (qmk (-6269069327310486440526185477) 43180878438539965943609197534))),
  (false, ((qmk (-21476387103855298736525673299) 43180878438543371853454445479), (qmk (-6285051840317648967695235741) 43180878438543371853454445479))),
  (false, ((qmk (-21466776649389632006144946741) 43180878438534396375195982111), (qmk (-6301030204955756103430291419) 43180878438534396375195982111))),
  (false, ((qmk (-21457159296230333829208881043) 43180878438541930628906265627), (qmk (-6317004418227303856591676848) 43180878438541930628906265627))),
  (false, ((qmk (-2144753504616166040870098345) 4318087843854181564637420733), (qmk (-633297447714521372362814308) 4318087843854181564637420733))),
  (false, ((qmk (-21437903900973403201691350597) 43180878438542736509191440415), (qmk (-6348940378748012485693591674) 43180878438542736509191440415))),
  (false, ((qmk (-21428265862471701629679678372) 43180878438539930041849148461), (qmk (-6364902120036978587531719078) 43180878438539930041849148461))),
  (false, ((qmk (-3569770155407878189382535798) 7196813073089552976819106421), (qmk (-1063476616341714556008162739) 7196813073089552976819106421))),
  (false, ((qmk (-10704484556348252891116842951) 21590439219271236381698340007), (qmk (-3198406554911553786757174897) 21590439219271236381698340007))),
  (false, ((qmk (-21399310405022028339075745989) 43180878438540972219672857957), (qmk (-6412762352361947064728832659) 43180878438540972219672857957))),
  (false, ((qmk (-21389644811231856023543687263) 43180878438539197603100879743), (qmk (-6428707422687443650380433321) 43180878438539197603100879743))),
  (false, ((qmk (-1068998616655672696338843948) 2159043921927179061132759401), (qmk (-35410155592621273289028141) 237257573838151545179424110))),
  (false, ((qmk (-2671286621561481217041157563) 5397609804817551093586119845), (qmk (-23073517981606554668810943) 154217422994787174102460567))),
  (false, ((qmk (-10680303365569896920133090541) 21590439219268219340001183679), (qmk (-3238258785376741061453294557) 21590439219268219340001183679))),
  (false, ((qmk (-10675456805444120023876707545) 21590439219273820920632744099), (qmk (-3246222961285852311109482191) 21590439219273820920632744099))),
  (false, ((qmk (-10670606806771563051986544593) 21590439219267520420267486417), (qmk (-3254185043649682919906988299) 21590439219267520420267486417))),
  (false, ((qmk (-21331506740909549872047496819) 43180878438543938233188199535), (qmk (-1304858012403338633934026648) 8636175687708787646637639907))),
  (false, ((qmk (-292079356093004402145124820) 591518882719763687404488043), (qmk (-89591860873126135935361784) 591518882719763687404488043))),
  (false, ((qmk (-5328018094249902505987597903) 10795219609634435626826125308), (qmk (-1092686238248755681031760707) 7196813073089623751217416872))),
  (false, ((qmk (-10651172444679063591830074955) 21590439219272055578528057147), (qmk (-6572024816318858540568213471) 43180878438544111157056114294))),
  (false, ((qmk (-21292610533673121600273546553) 43180878438537619662019131202), (qmk (-6587928001236913484136483635) 43180878438537619662019131202))),
  (false, ((qmk (-21282869311763167794823449893) 43180878438538991894402167069), (qmk (-6603826981295525210673220197) 43180878438538991894402167069))),
  (false, ((qmk (-21273121225437367247207592584) 43180878438545180134297115397), (qmk (-2206573917846355419028536503) 14393626146181726711432371799))),
  (false, ((qmk (-21263366277567387035197427864) 43180878438541181280350373937), (qmk (-6635612313272432311803609089) 43180878438541181280350373937))),
  (false, ((qmk (-2854070128150653341740659370925) 7934795033925189220138806242311), (qmk (-8800073676082655803020719353595) 23804385101775567660416418726933))),
  (false, ((qmk 0 1), (qmk (-1666666666666735) 2886751345948129))),
  (false, ((qmk 19013787156068350753870484696001 51081533026340317669247120055656), (qmk (-2314290213813404757473275222755) 6385191628292539708655890006957))),
  (false, ((qmk 8647627523224347516468070801 23225215438493077215308474721), (qmk (-8413192653985134019906054598) 23225215438493077215308474721))),
  (false, ((qmk 8652899732884057163443108221 23225215438491726505332080801), (qmk (-8403780462427029126778418398) 23225215438491726505332080801))),
  (false, ((qmk 17316335139939325270198712181 46450430876984552673535945946), (qmk (-8394365822925386063518443512) 23225215438492276336767972973))),
  (false, ((qmk 17326862066695385155378985933 46450430876985031466283388224), (qmk (-16769897475007332595546465075) 46450430876985031466283388224))),
  (false, ((qmk 4334345060941282486118413799 11612607719244133501733423163), (qmk (-4187764604094641228480641811) 11612607719244133501733423163))),
  (false, ((qmk 4336972417218578286662992821 11612607719246826773382480743), (qmk (-4183053618516734281406715529) 11612607719246826773382480743))),
  (false, ((qmk 5786130113252884271414594229 15483476958995388979678709512), (qmk (-5571121884033438360084581211) 15483476958995388979678709512))),
  (false, ((qmk 1085555140884425284809453555 2903151929811465181782407726), (qmk (-16694511954559240985275949675) 46450430876983442908518523616))),
  (false, ((qmk 17379365409779355915143165668 46450430876979557445393872807), (qmk (-16675653385525833994188205903) 46450430876979557445393872807))),
  (false, ((qmk 3477967960880718648446996221 9290086175397854075960178953), (qmk (-16656789949046235751841596571) 46450430876989270379800894765))),
  (false, ((qmk 8700152717869611908436427327 23225215438491218318473731864), (qmk (-8318960824601555132635356293) 23225215438491218318473731864))),
  (false, ((qmk 4352690575387000323807713608 11612607719246748404870657883), (qmk (-8309524245030313602074024779) 23225215438493496809741315766))),
  (false, ((qmk 17421210399562679776636511512 46450430876981101690167993795), (qmk (-16600170475688243097722894159) 46450430876981101690167993795))),
  (false, ((qmk 8715824863761227102566567108 23225215438488338392325941493), (qmk (-8290643805091606750890503461) 23225215438488338392325941493))),
  (false, ((qmk 8721040141596072997553634308 23225215438495647032313057427), (qmk (-8281199948803396860857957075) 23225215438495647032313057427))),
  (false, ((qmk 831071526872249426370902858 2211925279856104262964744713), (qmk (-16543507341992972833182228007) 46450430876978189522259638973))),
  (false, ((qmk 3492583013726250137606468907 9290086175397492883927014992), (qmk (-1652460994750239558898830439) 4645043087698746441963507496))),
  (false, ((qmk 436832982347774073045237513 1161260771924540203763663392), (qmk (-1650570771813081209941415323) 4645043087698160815054653568))),
  (false, ((qmk 4370928684474136795436742682 11612607719244803643084751623), (qmk (-1373900054833594617533402020) 3870869239748267881028250541))),
  (false, ((qmk 8747050699176787282211445576 23225215438493110212432980359), (qmk (-8233944385594745166670152420) 23225215438493110212432980359))),
  (false, ((qmk 8752239636516445055278067876 23225215438491779409536590923), (qmk (-8224486030882636461686275600) 23225215438491779409536590923))),
  (false, ((qmk 1751484835970281238561999498 4645043087698954503606482487), (qmk (-8215025266908721366033099658) 23225215438494772518032412435))),
  (false, ((qmk 17525208656121334128274810763 46450430876979895296357255985), (qmk (-16411124191411911462840092751) 46450430876979895296357255985))),
  (false, ((qmk 8767780080026873196592789161 23225215438489962027494260013), (qmk (-16392193038657469897751249571) 46450430876979924054988520026))),
  (false, ((qmk 2193237858658253137776566631 5806303859623206623675251358), (qmk (-2046657134954454549175221367) 5806303859623206623675251358))),
  (false, ((qmk 17556236781534596819122025489 46450430876986972568698548058), (qmk (-16354316318406877807768729021) 46450430876986972568698548058))),
  (false, ((qmk 17566561894617579995334862666 46450430876977187586814289489), (qmk (-16335370759073271564347715062) 46450430876977187586814289489))),
  (false, ((qmk 17576878206294859917689770715 46450430876984972209244067776), (qmk (-8158210202869250782605633025) 23225215438492486104622033888))),
  (false, ((qmk 5862395238111951776915366705 15483476958995500390241133764), (qmk (-1358122105206255960413451370) 3870869239748875097560283441))),
  (false, ((qmk 5865828138840649229738417389 15483476958993268146485871381), (qmk (-5426168444453622678276310450) 15483476958993268146485871381))),
  (false, ((qmk 8803887155315416148035699573 23225215438492320298181176760), (qmk (-16259540622507854584709824981) 46450430876984640596362353520))),
  (false, ((qmk 191500602103022505754488967 504895987793290056002814420), (qmk (-2706761855961305679318415339) 7741738479497114192043154440))),
  (false, ((qmk 1000000000000041 2000000000000000), (qmk (-1206021946976400446899826046709) 9521754040710228000000000000000))),
  (false, ((qmk 1000000000000041 2000000000000000), (qmk 0 1)))
]

/-- Scaled (`10^20`) strict integer lower bounds on `ratDet2 u_i u_{i+1}` along the upper chain. -/
def gentleUnionHullUpperDLos : List ℤ := [
  (Int.ofNat (nat_lit 14433756729741828460)),
  (Int.ofNat (nat_lit 20888350448579692877)),
  (Int.ofNat (nat_lit 243525944653961711)),
  (Int.ofNat (nat_lit 243834283989768345)),
  (Int.ofNat (nat_lit 244148364239085540)),
  (Int.ofNat (nat_lit 244468177967826613)),
  (Int.ofNat (nat_lit 244793717612687407)),
  (Int.ofNat (nat_lit 245124975465947617)),
  (Int.ofNat (nat_lit 245461943690401452)),
  (Int.ofNat (nat_lit 245804614316707377)),
  (Int.ofNat (nat_lit 246152979228688547)),
  (Int.ofNat (nat_lit 246507030193021501)),
  (Int.ofNat (nat_lit 246866758817271646)),
  (Int.ofNat (nat_lit 247232156605905771)),
  (Int.ofNat (nat_lit 247603214900257678)),
  (Int.ofNat (nat_lit 247979924923741616)),
  (Int.ofNat (nat_lit 248362277765879847)),
  (Int.ofNat (nat_lit 248750264374588803)),
  (Int.ofNat (nat_lit 249143875568677262)),
  (Int.ofNat (nat_lit 249543102039031463)),
  (Int.ofNat (nat_lit 249947934333014096)),
  (Int.ofNat (nat_lit 250358362879202528)),
  (Int.ofNat (nat_lit 250774377949291903)),
  (Int.ofNat (nat_lit 251195969719622228)),
  (Int.ofNat (nat_lit 251623128202781652)),
  (Int.ofNat (nat_lit 252055843291537554)),
  (Int.ofNat (nat_lit 252494104746888246)),
  (Int.ofNat (nat_lit 252937902200059090)),
  (Int.ofNat (nat_lit 253387225153354879)),
  (Int.ofNat (nat_lit 253842062958795240)),
  (Int.ofNat (nat_lit 254302404876127440)),
  (Int.ofNat (nat_lit 254768239996361475)),
  (Int.ofNat (nat_lit 255239557297050281)),
  (Int.ofNat (nat_lit 127858407764963072)),
  (Int.ofNat (nat_lit 30152136610215644)),
  (Int.ofNat (nat_lit 60277989250758420)),
  (Int.ofNat (nat_lit 60251428612542472)),
  (Int.ofNat (nat_lit 60224939655525920)),
  (Int.ofNat (nat_lit 60198522411509019)),
  (Int.ofNat (nat_lit 60172176907359837)),
  (Int.ofNat (nat_lit 60145903180373082)),
  (Int.ofNat (nat_lit 60119701291523258)),
  (Int.ofNat (nat_lit 1203910011177515450)),
  (Int.ofNat (nat_lit 669094804965695677)),
  (Int.ofNat (nat_lit 385157228464991952)),
  (Int.ofNat (nat_lit 813515953961605695)),
  (Int.ofNat (nat_lit 50143188324492664)),
  (Int.ofNat (nat_lit 102793864573254606)),
  (Int.ofNat (nat_lit 106271636552387549)),
  (Int.ofNat (nat_lit 109979531441214854)),
  (Int.ofNat (nat_lit 113936361285117277)),
  (Int.ofNat (nat_lit 118163483018668285)),
  (Int.ofNat (nat_lit 122685196276551779)),
  (Int.ofNat (nat_lit 127529226894916749)),
  (Int.ofNat (nat_lit 132727317102443918)),
  (Int.ofNat (nat_lit 138315950342204813)),
  (Int.ofNat (nat_lit 144337247192246978)),
  (Int.ofNat (nat_lit 150840081621622234)),
  (Int.ofNat (nat_lit 157881483450443893)),
  (Int.ofNat (nat_lit 165528417483712288)),
  (Int.ofNat (nat_lit 173860064215194224)),
  (Int.ofNat (nat_lit 182931397550113359)),
  (Int.ofNat (nat_lit 118301745979736670)),
  (Int.ofNat (nat_lit 48412864010637002)),
  (Int.ofNat (nat_lit 48398520875392204)),
  (Int.ofNat (nat_lit 48384221579474046)),
  (Int.ofNat (nat_lit 48369966116843971)),
  (Int.ofNat (nat_lit 48355754525787364)),
  (Int.ofNat (nat_lit 48341586785991215)),
  (Int.ofNat (nat_lit 48327462916287460)),
  (Int.ofNat (nat_lit 48313382970983730)),
  (Int.ofNat (nat_lit 48299346909169960)),
  (Int.ofNat (nat_lit 48285354767793943)),
  (Int.ofNat (nat_lit 48271406567635988)),
  (Int.ofNat (nat_lit 48257502301135981)),
  (Int.ofNat (nat_lit 48243642000631144)),
  (Int.ofNat (nat_lit 48229825673659854)),
  (Int.ofNat (nat_lit 48216053326406308)),
  (Int.ofNat (nat_lit 48202324972901283)),
  (Int.ofNat (nat_lit 48188640632325935)),
  (Int.ofNat (nat_lit 48175000302246153)),
  (Int.ofNat (nat_lit 48161404017968854)),
  (Int.ofNat (nat_lit 48147851775658968)),
  (Int.ofNat (nat_lit 48134343595285997)),
  (Int.ofNat (nat_lit 48120879476150050)),
  (Int.ofNat (nat_lit 48107459442761971)),
  (Int.ofNat (nat_lit 48094083538656452)),
  (Int.ofNat (nat_lit 48080751672336783)),
  (Int.ofNat (nat_lit 48067464011512373)),
  (Int.ofNat (nat_lit 48054220418856157)),
  (Int.ofNat (nat_lit 48041020987149123)),
  (Int.ofNat (nat_lit 48027865731376198)),
  (Int.ofNat (nat_lit 48014754633023129)),
  (Int.ofNat (nat_lit 48001687717308641)),
  (Int.ofNat (nat_lit 21514373501824029927)),
  (Int.ofNat (nat_lit 14433756729741831346))
]

/-- Scaled (`10^20`) strict integer lower bounds on `ratDet2 l_i l_{i+1}` along the lower chain. -/
def gentleUnionHullLowerDLos : List ℤ := [
  (Int.ofNat (nat_lit 6338733572477085096)),
  (Int.ofNat (nat_lit 11503731508136090)),
  (Int.ofNat (nat_lit 11504402788267516)),
  (Int.ofNat (nat_lit 11505074718180008)),
  (Int.ofNat (nat_lit 11505747221741026)),
  (Int.ofNat (nat_lit 11506420391410183)),
  (Int.ofNat (nat_lit 11507094045170436)),
  (Int.ofNat (nat_lit 11507768459777022)),
  (Int.ofNat (nat_lit 11508443342233195)),
  (Int.ofNat (nat_lit 11509118974572745)),
  (Int.ofNat (nat_lit 11509795134340560)),
  (Int.ofNat (nat_lit 11510471843274945)),
  (Int.ofNat (nat_lit 11511149288262587)),
  (Int.ofNat (nat_lit 11511827266219183)),
  (Int.ofNat (nat_lit 11512505882670479)),
  (Int.ofNat (nat_lit 11513185050558070)),
  (Int.ofNat (nat_lit 11513864924932054)),
  (Int.ofNat (nat_lit 11514545323700602)),
  (Int.ofNat (nat_lit 11515226349920760)),
  (Int.ofNat (nat_lit 11515908025299474)),
  (Int.ofNat (nat_lit 11516590230670769)),
  (Int.ofNat (nat_lit 11517273141843478)),
  (Int.ofNat (nat_lit 11517956550307704)),
  (Int.ofNat (nat_lit 11518640689097847)),
  (Int.ofNat (nat_lit 11519325346895689)),
  (Int.ofNat (nat_lit 11520010618116041)),
  (Int.ofNat (nat_lit 11520696549110386)),
  (Int.ofNat (nat_lit 11521383047667609)),
  (Int.ofNat (nat_lit 11522070135538491)),
  (Int.ofNat (nat_lit 11522757912843371)),
  (Int.ofNat (nat_lit 11523446200283502)),
  (Int.ofNat (nat_lit 11524135171995055)),
  (Int.ofNat (nat_lit 5798244680414994)),
  (Int.ofNat (nat_lit 407248590783455252)),
  (Int.ofNat (nat_lit 10838434928266775)),
  (Int.ofNat (nat_lit 21665584469545770)),
  (Int.ofNat (nat_lit 21663100234019245)),
  (Int.ofNat (nat_lit 21660619982155284)),
  (Int.ofNat (nat_lit 21658143743516958)),
  (Int.ofNat (nat_lit 21655671540072071)),
  (Int.ofNat (nat_lit 21653203311758209)),
  (Int.ofNat (nat_lit 21650739122016938)),
  (Int.ofNat (nat_lit 21648278983890207)),
  (Int.ofNat (nat_lit 21645822766563424)),
  (Int.ofNat (nat_lit 21643370649063911)),
  (Int.ofNat (nat_lit 21640922517072917)),
  (Int.ofNat (nat_lit 21638478394594734)),
  (Int.ofNat (nat_lit 21636038309235437)),
  (Int.ofNat (nat_lit 21633602212593480)),
  (Int.ofNat (nat_lit 21631170152344032)),
  (Int.ofNat (nat_lit 21628742123079316)),
  (Int.ofNat (nat_lit 21626318089755640)),
  (Int.ofNat (nat_lit 21623898066751622)),
  (Int.ofNat (nat_lit 21621482103399679)),
  (Int.ofNat (nat_lit 21619070096738870)),
  (Int.ofNat (nat_lit 21616662189534106)),
  (Int.ofNat (nat_lit 21614258265258901)),
  (Int.ofNat (nat_lit 21611858322510537)),
  (Int.ofNat (nat_lit 21609462459323609)),
  (Int.ofNat (nat_lit 21607070601627881)),
  (Int.ofNat (nat_lit 21604682760208272)),
  (Int.ofNat (nat_lit 21602298946932049)),
  (Int.ofNat (nat_lit 21599919142898875)),
  (Int.ofNat (nat_lit 21597543377711894)),
  (Int.ofNat (nat_lit 21595171649614469)),
  (Int.ofNat (nat_lit 21592801596812418)),
  (Int.ofNat (nat_lit 12676759306576516033)),
  (Int.ofNat (nat_lit 20766738771811514281)),
  (Int.ofNat (nat_lit 21490379169337236769)),
  (Int.ofNat (nat_lit 11657615373520239)),
  (Int.ofNat (nat_lit 23312340330871382)),
  (Int.ofNat (nat_lit 23309454895934208)),
  (Int.ofNat (nat_lit 23306574471526077)),
  (Int.ofNat (nat_lit 23303699048033105)),
  (Int.ofNat (nat_lit 23300828584780208)),
  (Int.ofNat (nat_lit 23297963149451752)),
  (Int.ofNat (nat_lit 23295102697340906)),
  (Int.ofNat (nat_lit 23292247224017041)),
  (Int.ofNat (nat_lit 23289396782179439)),
  (Int.ofNat (nat_lit 23286551308744804)),
  (Int.ofNat (nat_lit 23283710854168493)),
  (Int.ofNat (nat_lit 23280875391818794)),
  (Int.ofNat (nat_lit 23278044904234661)),
  (Int.ofNat (nat_lit 23275219440169938)),
  (Int.ofNat (nat_lit 23272399006820796)),
  (Int.ofNat (nat_lit 23269583492614856)),
  (Int.ofNat (nat_lit 23266773064085381)),
  (Int.ofNat (nat_lit 23263967588677724)),
  (Int.ofNat (nat_lit 23261167130166283)),
  (Int.ofNat (nat_lit 23258371673040481)),
  (Int.ofNat (nat_lit 23255581221261832)),
  (Int.ofNat (nat_lit 23252795784039989)),
  (Int.ofNat (nat_lit 23250015332123997)),
  (Int.ofNat (nat_lit 23247239888165122)),
  (Int.ofNat (nat_lit 23244469477226041)),
  (Int.ofNat (nat_lit 23241704051592863)),
  (Int.ofNat (nat_lit 23238943626435079)),
  (Int.ofNat (nat_lit 23236188219209193)),
  (Int.ofNat (nat_lit 23233437834602327)),
  (Int.ofNat (nat_lit 23230692442035947)),
  (Int.ofNat (nat_lit 23227949896625086)),
  (Int.ofNat (nat_lit 12677576694645176461)),
  (Int.ofNat (nat_lit 6332982042069701846))
]

/-- Kernel-checked zero-`gcd` certificate proving that every vertex of the `197`-gon convex hull
of `gentleLeftCutUniversalCoverPolygon ∪ gentleRightCutUniversalCoverPolygon` lies in one of the
two polygons and that twice its area exceeds `2 * 0.8440880122 = 168817602440000000000 / 10^20`. -/
theorem gentleUnionHullFast_valid :
    verifyConvexUnionFast
      gentleLeftCutBoundingPlanes gentleRightCutBoundingPlanes
      gentleUnionHullUpperChain gentleUnionHullLowerChain
      gentleUnionHullUpperDLos gentleUnionHullLowerDLos
      (Int.ofNat (nat_lit 168817602440000000000)) = true := by
  decide +kernel

/-- **Fixed-Coordinate Disjunctive Stage-Five Union-Hull Lower Bound (`> 0.8440880122`)**:
Every convex planar set `C ⊆ Plane` containing both `gentleLeftCutUniversalCoverPolygon` and
`gentleRightCutUniversalCoverPolygon` in their canonical hexagon-inscribed coordinates has
two-dimensional Lebesgue measure strictly greater than `8440880122 / 10000000000`. -/
theorem volume_gt_of_convex_superset_gentleSingleCutPolygons
    {C : Set Plane} (hC : Convex ℝ C)
    (hLeft : gentleLeftCutUniversalCoverPolygon ⊆ C)
    (hRight : gentleRightCutUniversalCoverPolygon ⊆ C) :
    ENNReal.ofReal (8440880122 / 10000000000 : ℝ) < volume C := by
  have hgt := volume_gt_of_verifyConvexUnionFast
    gentleUnionHullFast_valid hC hLeft hRight
  have hnum : ((Int.ofNat (nat_lit 168817602440000000000) : ℤ) : ℝ) / (200000000000000000000 : ℝ) =
      (8440880122 / 10000000000 : ℝ) := by norm_num
  rwa [hnum] at hgt

/-- **Obstruction Relative to Ali Uyar's `2026` Bound (`0.844087886357655`)**:
Every convex planar set `C ⊆ Plane` containing both `gentleLeftCutUniversalCoverPolygon` and
`gentleRightCutUniversalCoverPolygon` in their current coordinates has area strictly larger than
Uyar's `196`-gon bound `168817577271531 / 200000000000000`. -/
theorem volume_gt_uyar_of_convex_superset_gentleSingleCutPolygons
    {C : Set Plane} (hC : Convex ℝ C)
    (hLeft : gentleLeftCutUniversalCoverPolygon ⊆ C)
    (hRight : gentleRightCutUniversalCoverPolygon ⊆ C) :
    ENNReal.ofReal (168817577271531 / 200000000000000 : ℝ) < volume C := by
  refine lt_trans ?_ (volume_gt_of_convex_superset_gentleSingleCutPolygons hC hLeft hRight)
  exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)

end TruthMines.LebesgueUniversalCovering
