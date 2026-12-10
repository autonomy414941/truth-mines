import TruthMines.UnitEquilateralTriangleDensity.AlgebraicProbe
import TruthMines.UnitEquilateralTriangleDensity.SpectralDualBound
import TruthMines.UnitEquilateralTriangleDensity.SpectralFloorChecker
import TruthMines.UnitEquilateralTriangleDensity.DiscreteMaskChecker

/-!
# Soundness Bridge for Planar Isometry Orbits, Polynomial Bijection, and SWAR Fast Zeta

Connects the pure-`Nat` decision procedures of `DiscreteMaskChecker` to the measure-theoretic
hypotheses of `volume_torus_le_of_spectral_certificate` for the `23`-point coupled Moser-spindle
configuration:

1. **Equilateral Triangle Geometry (`coupledSpindleFinTriangles_equilateral`)**:
   Certifies all `24` unit equilateral triangles in `Plane = ℝ²`.
2. **Planar Isometry Orbit Decomposition (`coupledSpindle_torus_decomp`)**:
   Proves that the `110,655` certificate monomials `coupledSpindleMons` decompose into `23`
   singletons summing to `K = 100000000`, `253` pairs grouped across the `20` radii of
   `coupledSpindleRwList`, and `45,179` zero-sum planar-isometry congruence classes contributing
   `0` to the torus subprobability sum.
3. **Bijective `PolyBucketTree` & `40`-Bit-Lane SWAR Fast Zeta Bound (`coupledSpindle_mask_bound`)**:
   Bridges the `110,655`-monomial sequential index bijection (`checkBaseRawEquiv` and
   `checkEquivTreeOf`) and the `16` four-vertex base slices (`checkBaseSliceList`) to prove
   `≤ 146680780` on every triangle-avoiding Boolean mask.
-/

set_option autoImplicit false

namespace TruthMines.UnitEquilateralTriangleDensity

open MeasureTheory

noncomputable section

@[simp] private lemma nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
@[simp] private lemma nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
@[simp] private lemma nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
@[simp] private lemma nat_div_eq (a b : Nat) : Nat.div a b = a / b := rfl
@[simp] private lemma nat_mod_eq (a b : Nat) : Nat.mod a b = a % b := rfl
@[simp] private lemma nat_pow_eq (a b : Nat) : Nat.pow a b = a ^ b := rfl

private lemma dite_of_true {P : Prop} [inst : Decidable P] {α : Type*} (h : P)
    (t : P → α) (e : ¬ P → α) : (if hp : P then t hp else e hp) = t h := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hnp => exact False.elim (hnp h)

private lemma dite_of_false {P : Prop} [inst : Decidable P] {α : Type*} (h : ¬ P)
    (t : P → α) (e : ¬ P → α) : (if hp : P then t hp else e hp) = e h := by
  cases inst with
  | isFalse _ => rfl
  | isTrue hp => exact False.elim (h hp)

private lemma nat_beq_eq_false_of_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hbeq : Nat.beq a b
  · rfl
  · exact False.elim (h (Nat.beq_eq.mp hbeq))

private lemma nat_mod2_beq1_of_beq0_false {k : Nat}
    (h : Nat.beq (Nat.mod k 2) 0 = false) : Nat.beq (Nat.mod k 2) 1 = true := by
  rw [nat_mod_eq] at h ⊢
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · rw [hk] at h; cases h
  · rw [hk]; rfl

private lemma nat_mod2_beq1_of_beq0_true {k : Nat}
    (h : Nat.beq (Nat.mod k 2) 0 = true) : Nat.beq (Nat.mod k 2) 1 = false := by
  have hk : k % 2 = 0 := by simpa [Nat.beq_eq, nat_mod_eq] using h
  rw [nat_mod_eq, hk]
  rfl

private lemma plane_ext {p q : Plane} (hZero : p 0 = q 0) (hOne : p 1 = q 1) : p = q := by
  ext i
  match i with
  | ⟨0, _⟩ => exact hZero
  | ⟨1, _⟩ => exact hOne
  | ⟨n + 2, hi⟩ => omega

/-! ### Signed Pair Interpretation (`(neg, pos)` representing `pos - neg`) -/

def sToInt (x : Nat × Nat) : ℤ := (x.2 : ℤ) - (x.1 : ℤ)

private lemma sToInt_sZero : sToInt sZero = 0 := by
  simp [sToInt, sZero]

private lemma sToInt_sAdd (x y : Nat × Nat) : sToInt (sAdd x y) = sToInt x + sToInt y := by
  unfold sToInt sAdd; simp only [nat_add_eq]; push_cast; ring

private lemma sToInt_sSub (x y : Nat × Nat) : sToInt (sSub x y) = sToInt x - sToInt y := by
  unfold sToInt sSub; simp only [nat_add_eq]; push_cast; ring

private lemma sToInt_sMul (x y : Nat × Nat) : sToInt (sMul x y) = sToInt x * sToInt y := by
  unfold sToInt sMul; simp only [nat_add_eq, nat_mul_eq]; push_cast; ring

private lemma sToInt_sScaleNat (c : Nat) (x : Nat × Nat) :
    sToInt (sScaleNat c x) = (c : ℤ) * sToInt x := by
  unfold sToInt sScaleNat; simp only [nat_mul_eq]; push_cast; ring

private lemma sEq_iff (x y : Nat × Nat) : sEq x y = true ↔ sToInt x = sToInt y := by
  simp only [sEq, Nat.beq_eq, nat_add_eq, sToInt]
  omega

/-! ### `SZOmegaEta` Bridge to `ZOmegaEta` and `Plane` -/

def SZOmegaEta.toZOmegaEta (p : SZOmegaEta) : ZOmegaEta :=
  ⟨sToInt p.a, sToInt p.b, sToInt p.c, sToInt p.e⟩

private lemma sZOmegaEtaEq_iff (x y : SZOmegaEta) :
    sZOmegaEtaEq x y = true ↔ x.toZOmegaEta = y.toZOmegaEta := by
  simp only [sZOmegaEtaEq, Bool.and_eq_true, sEq_iff, SZOmegaEta.toZOmegaEta]
  constructor
  · rintro ⟨ha, hb, hc, he⟩
    rw [ha, hb, hc, he]
  · intro h
    exact ⟨congrArg ZOmegaEta.a h, congrArg ZOmegaEta.b h,
      congrArg ZOmegaEta.c h, congrArg ZOmegaEta.e h⟩

private lemma sSqDist144_eq_sqDist144 (p q : SZOmegaEta) :
    (⟨sToInt (sSqDist144 p q).1, sToInt (sSqDist144 p q).2⟩ : ZSqrt33) =
      sqDist144 p.toZOmegaEta q.toZOmegaEta := by
  unfold sSqDist144 sqDist144 SZOmegaEta.toZOmegaEta
  congr 1 <;> simp only [sToInt_sAdd, sToInt_sSub, sToInt_sMul, sToInt_sScaleNat] <;> ring

def coupledSpindlePointAlg (i : Fin 23) : ZOmegaEta :=
  (coupledSpindlePointsS i.1).toZOmegaEta

noncomputable def coupledSpindlePoint (i : Fin 23) : Plane :=
  (coupledSpindlePointAlg i).toPlane

def coupledSpindleFinTriangles : List (Fin 23 × Fin 23 × Fin 23) := [
  (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨6, by decide⟩),
  (⟨0, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩),
  (⟨0, by decide⟩, ⟨2, by decide⟩, ⟨14, by decide⟩),
  (⟨1, by decide⟩, ⟨4, by decide⟩, ⟨8, by decide⟩),
  (⟨1, by decide⟩, ⟨4, by decide⟩, ⟨21, by decide⟩),
  (⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩),
  (⟨2, by decide⟩, ⟨5, by decide⟩, ⟨9, by decide⟩),
  (⟨2, by decide⟩, ⟨9, by decide⟩, ⟨13, by decide⟩),
  (⟨2, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩),
  (⟨2, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩),
  (⟨3, by decide⟩, ⟨4, by decide⟩, ⟨12, by decide⟩),
  (⟨3, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩),
  (⟨3, by decide⟩, ⟨6, by decide⟩, ⟨20, by decide⟩),
  (⟨3, by decide⟩, ⟨7, by decide⟩, ⟨10, by decide⟩),
  (⟨3, by decide⟩, ⟨10, by decide⟩, ⟨22, by decide⟩),
  (⟨3, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩),
  (⟨3, by decide⟩, ⟨18, by decide⟩, ⟨22, by decide⟩),
  (⟨4, by decide⟩, ⟨11, by decide⟩, ⟨19, by decide⟩),
  (⟨4, by decide⟩, ⟨12, by decide⟩, ⟨19, by decide⟩),
  (⟨4, by decide⟩, ⟨16, by decide⟩, ⟨21, by decide⟩),
  (⟨5, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩),
  (⟨14, by decide⟩, ⟨20, by decide⟩, ⟨21, by decide⟩),
  (⟨15, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩),
  (⟨16, by decide⟩, ⟨17, by decide⟩, ⟨18, by decide⟩)
]

def checkUnitEdgeS (i j : Fin 23) : Bool :=
  let d := sSqDist144 (coupledSpindlePointsS i.1) (coupledSpindlePointsS j.1)
  Bool.and (sEq d.1 (0, 144)) (sEq d.2 sZero)

private lemma dist_eq_one_of_checkUnitEdgeS {i j : Fin 23}
    (h : checkUnitEdgeS i j = true) :
    dist (coupledSpindlePoint i) (coupledSpindlePoint j) = 1 := by
  unfold checkUnitEdgeS at h
  simp only [Bool.and_eq_true, sEq_iff] at h
  have hsd := (sSqDist144_eq_sqDist144 (coupledSpindlePointsS i.1) (coupledSpindlePointsS j.1)).symm
  rw [h.1, h.2] at hsd
  exact dist_toPlane_eq_one_of_sqDist144 hsd

def checkAllFinTrianglesEquilateral : Bool :=
  coupledSpindleFinTriangles.all fun t =>
    Bool.and (checkUnitEdgeS t.1 t.2.1)
      (Bool.and (checkUnitEdgeS t.2.1 t.2.2) (checkUnitEdgeS t.2.2 t.1))

private lemma checkAllFinTrianglesEquilateral_ok :
    checkAllFinTrianglesEquilateral = true := by decide +kernel

theorem coupledSpindleFinTriangles_equilateral :
    ∀ t ∈ coupledSpindleFinTriangles,
      IsUnitEquilateralTriangle (coupledSpindlePoint t.1)
        (coupledSpindlePoint t.2.1) (coupledSpindlePoint t.2.2) := by
  intro t ht
  have hall := List.all_eq_true.mp checkAllFinTrianglesEquilateral_ok t ht
  simp only [Bool.and_eq_true] at hall
  exact ⟨dist_eq_one_of_checkUnitEdgeS hall.1,
    dist_eq_one_of_checkUnitEdgeS hall.2.1,
    dist_eq_one_of_checkUnitEdgeS hall.2.2⟩

/-! ### Planar Isometries in `(1 / 3) ℤ[ω, η]` -/

noncomputable def planarIsoOf (conj : Bool) (uScaled trScaled : ZOmegaEta) (p : Plane) : Plane :=
  let c := uScaled.toPlane 0 / 3
  let s := uScaled.toPlane 1 / 3
  mkPlane
    (c * p 0 - s * (if conj then -p 1 else p 1))
    (s * p 0 + c * (if conj then -p 1 else p 1)) +
    (1 / 3 : ℝ) • trScaled.toPlane

private lemma isPlanarIsometry_planarIsoOf (conj : Bool) (uScaled trScaled : ZOmegaEta)
    (hu : sqDist144 uScaled ⟨0, 0, 0, 0⟩ = ⟨1296, 0⟩) :
    IsPlanarIsometry (planarIsoOf conj uScaled trScaled) := by
  have hd := dist_sq_toPlane_mul_144 uScaled ⟨0, 0, 0, 0⟩
  rw [hu] at hd
  have hsq : dist uScaled.toPlane (⟨0, 0, 0, 0⟩ : ZOmegaEta).toPlane ^ 2 =
      uScaled.toPlane 0 ^ 2 + uScaled.toPlane 1 ^ 2 := by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    have hzZero : (⟨0, 0, 0, 0⟩ : ZOmegaEta).toPlane 0 = 0 := by
      unfold ZOmegaEta.toPlane; simp [mkPlane_zero]
    have hzOne : (⟨0, 0, 0, 0⟩ : ZOmegaEta).toPlane 1 = 0 := by
      unfold ZOmegaEta.toPlane; simp [mkPlane_one]
    rw [Real.dist_eq, Real.dist_eq, hzZero, hzOne, sub_zero, sub_zero, sq_abs, sq_abs]
  rw [hsq] at hd
  have hcs : (uScaled.toPlane 0 / 3) ^ 2 + (uScaled.toPlane 1 / 3) ^ 2 = 1 := by
    push_cast at hd; linarith
  exact isPlanarIsometry_of_unit_linear (conj := conj) hcs ((1 / 3 : ℝ) • trScaled.toPlane)

def checkAllUnitMultipliers : Bool :=
  (List.range 37).all fun idx =>
    let d := sSqDist144 (unitMultipliersS idx).2 ⟨sZero, sZero, sZero, sZero⟩
    Bool.and (sEq d.1 (0, 1296)) (sEq d.2 sZero)

private lemma checkAllUnitMultipliers_ok : checkAllUnitMultipliers = true := by decide +kernel

private lemma unitMultipliersS_sqDist (idx : Nat) :
    sqDist144 (unitMultipliersS idx).2.toZOmegaEta ⟨0, 0, 0, 0⟩ = ⟨1296, 0⟩ := by
  have hidx : (let d := sSqDist144 (unitMultipliersS idx).2 ⟨sZero, sZero, sZero, sZero⟩
      Bool.and (sEq d.1 (0, 1296)) (sEq d.2 sZero)) = true := by
    by_cases hlt : idx < 37
    · exact List.all_eq_true.mp checkAllUnitMultipliers_ok idx (List.mem_range.mpr hlt)
    · have heq : unitMultipliersS idx = unitMultipliersS 36 := by
        unfold unitMultipliersS
        split <;> first | omega | rfl
      rw [heq]
      exact List.all_eq_true.mp checkAllUnitMultipliers_ok 36
        (List.mem_range.mpr (by decide))
  dsimp only at hidx
  simp only [Bool.and_eq_true, sEq_iff] at hidx
  have hOrigin : (⟨sZero, sZero, sZero, sZero⟩ : SZOmegaEta).toZOmegaEta = ⟨0, 0, 0, 0⟩ := by
    simp [SZOmegaEta.toZOmegaEta, sToInt_sZero]
  have hsd := (sSqDist144_eq_sqDist144 (unitMultipliersS idx).2 ⟨sZero, sZero, sZero, sZero⟩).symm
  rw [hOrigin, hidx.1, hidx.2, sToInt_sZero] at hsd
  simpa [sToInt] using hsd

private lemma planarIsoOf_eq_of_sIsoImageScaled (conj : Bool)
    (uScaled trScaled p q : SZOmegaEta)
    (h : sZOmegaEtaEq (sIsoImageScaled conj uScaled trScaled p) (sScaleTwentySeven q) = true) :
    planarIsoOf conj uScaled.toZOmegaEta trScaled.toZOmegaEta p.toZOmegaEta.toPlane =
      q.toZOmegaEta.toPlane := by
  have heq := (sZOmegaEtaEq_iff _ _).mp h
  have hpl := congrArg ZOmegaEta.toPlane heq
  have hZero : (sIsoImageScaled conj uScaled trScaled p).toZOmegaEta.toPlane 0 =
      (sScaleTwentySeven q).toZOmegaEta.toPlane 0 := by rw [hpl]
  have hOne : (sIsoImageScaled conj uScaled trScaled p).toZOmegaEta.toPlane 1 =
      (sScaleTwentySeven q).toZOmegaEta.toPlane 1 := by rw [hpl]
  have hThree : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hEleven : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  have hmul : Real.sqrt 3 * Real.sqrt 11 = Real.sqrt 33 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hqZero : (sScaleTwentySeven q).toZOmegaEta.toPlane 0 = 27 * q.toZOmegaEta.toPlane 0 := by
    unfold sScaleTwentySeven SZOmegaEta.toZOmegaEta ZOmegaEta.toPlane
    simp only [mkPlane_zero, sToInt_sScaleNat]; push_cast; ring
  have hqOne : (sScaleTwentySeven q).toZOmegaEta.toPlane 1 = 27 * q.toZOmegaEta.toPlane 1 := by
    unfold sScaleTwentySeven SZOmegaEta.toZOmegaEta ZOmegaEta.toPlane
    simp only [mkPlane_one, sToInt_sScaleNat]; push_cast; ring
  rw [hqZero] at hZero
  rw [hqOne] at hOne
  refine plane_ext ?_ ?_
  · have lhsZero : (sIsoImageScaled conj uScaled trScaled p).toZOmegaEta.toPlane 0 =
        27 * planarIsoOf conj uScaled.toZOmegaEta trScaled.toZOmegaEta p.toZOmegaEta.toPlane 0 := by
      cases conj <;> {
        unfold planarIsoOf sIsoImageScaled sMulTriple sCondConjTriple
          SZOmegaEta.toZOmegaEta ZOmegaEta.toPlane
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPlane_zero, mkPlane_one,
          sToInt_sAdd, sToInt_sSub, sToInt_sMul, sToInt_sScaleNat, sToInt_sZero,
          Bool.false_eq_true, ↓reduceIte]
        push_cast
        rw [← hmul]
        ring_nf
        rw [hThree, hEleven]
        ring
      }
    linarith
  · have lhsOne : (sIsoImageScaled conj uScaled trScaled p).toZOmegaEta.toPlane 1 =
        27 * planarIsoOf conj uScaled.toZOmegaEta trScaled.toZOmegaEta p.toZOmegaEta.toPlane 1 := by
      cases conj <;> {
        unfold planarIsoOf sIsoImageScaled sMulTriple sCondConjTriple
          SZOmegaEta.toZOmegaEta ZOmegaEta.toPlane
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPlane_zero, mkPlane_one,
          sToInt_sAdd, sToInt_sSub, sToInt_sMul, sToInt_sScaleNat, sToInt_sZero,
          Bool.false_eq_true, ↓reduceIte]
        push_cast
        rw [← hmul]
        ring_nf
        rw [hThree, hEleven]
        ring
      }
    linarith

/-! ### Soundness of `checkIsoTree` (`64`-Bit Packed `ℤ⁴` Planar Isometry Matching) -/

private lemma ite_pos {P : Prop} [inst : Decidable P] {α : Type*} (h : P) (a b : α) :
    (if P then a else b) = a := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn h)

private lemma ite_neg {P : Prop} [inst : Decidable P] {α : Type*} (h : ¬ P) (a b : α) :
    (if P then a else b) = b := by
  cases inst with
  | isFalse _ => rfl
  | isTrue hp => exact False.elim (h hp)

private lemma bool_beq_iff (a b : Bool) : Bool.beq a b = true ↔ a = b := by
  cases a <;> cases b <;> decide

def rawTermToMon (t : Bool × Nat × Nat) : ℤ × List (Fin 23) :=
  (sToInt (sOfSignMag t.1 t.2.1), maskToFinList t.2.2)

noncomputable def monsOf (it : IsoChunkTree) : List (ℤ × List (Fin 23)) :=
  (rawTermsOf it).map rawTermToMon

noncomputable def coupledSpindleMons : List (ℤ × List (Fin 23)) :=
  monsOf coupledSpindleIsoTree

private noncomputable def rawTermTorusVal (L : ℝ) (S : Set Torus2) (t : Bool × Nat × Nat) : ℝ :=
  ((rawTermToMon t).1 : ℝ) * torusSubprob L S ((rawTermToMon t).2.map coupledSpindlePoint)

private lemma rawTermTorusVal_mk (L : ℝ) (S : Set Torus2) (isNeg : Bool) (mag mask : Nat) :
    rawTermTorusVal L S (isNeg, mag, mask) =
      (sToInt (sOfSignMag isNeg mag) : ℝ) *
        torusSubprob L S ((maskToFinList mask).map coupledSpindlePoint) := rfl

private lemma sToInt_sOfSignMag_false (mag : Nat) :
    sToInt (sOfSignMag false mag) = (mag : ℤ) := by
  simp [sOfSignMag, sToInt]

private lemma sToInt_sOfSignMag_true (mag : Nat) :
    sToInt (sOfSignMag true mag) = -(mag : ℤ) := by
  simp [sOfSignMag, sToInt]

private lemma land_63_lt (x : Nat) : Nat.land x 63 < 64 := by
  change x &&& (2 ^ 6 - 1) < 2 ^ 6
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

private lemma land_255_lt (x : Nat) : Nat.land x 255 < 256 := by
  change x &&& (2 ^ 8 - 1) < 2 ^ 8
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

private lemma land_mask23_le (x : Nat) : Nat.ble (Nat.land x 0x7FFFFF) 0x7FFFFF = true := by
  change Nat.ble (x &&& (2 ^ 23 - 1)) (2 ^ 23 - 1) = true
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.ble_eq.mpr (Nat.le_sub_one_of_lt (Nat.mod_lt _ (by decide)))

private def sLinTripleAt (midx off : Nat) : SZOmegaEta :=
  sMulTriple (unitMultipliersS midx).2
    (sCondConjTriple (unitMultipliersS midx).1 (coupledSpindlePointsS off))

private def coordLaneSpec (x : Nat × Nat) : Bool :=
  decide (-1000 ≤ sToInt x ∧ sToInt x ≤ 1000 ∧
    (packCoordLane x : ℤ) = 32768 + sToInt x)

private def quadLaneSpec (q : SZOmegaEta) : Bool :=
  Bool.and (coordLaneSpec q.a)
    (Bool.and (coordLaneSpec q.b) (Bool.and (coordLaneSpec q.c) (coordLaneSpec q.e)))

private def checkActionTablesSpec : Bool :=
  let ptsOk := (List.range 23).all fun w =>
    let q := sScaleTwentySeven (coupledSpindlePointsS w)
    Bool.and (quadLaneSpec q) (Nat.beq (getRowSlot ptScaledRow w) (packSZQuad q))
  let multsOk := (List.range 64).all fun midx =>
    (List.range 23).all fun off =>
      let q := sLinTripleAt midx off
      Bool.and (quadLaneSpec q) (Nat.beq (getRowSlot (multActionRow midx) off) (packSZQuad q))
  Bool.and ptsOk multsOk

private lemma checkActionTablesSpec_ok : checkActionTablesSpec = true := by decide +kernel

private lemma quad_lanes_eq_of_packed
    {la lb lc le pa pb pc pe qa qb qc qe : Nat}
    (hla : 30000 ≤ la ∧ la ≤ 35000) (hlb : 30000 ≤ lb ∧ lb ≤ 35000)
    (hlc : 30000 ≤ lc ∧ lc ≤ 35000) (hle : 30000 ≤ le ∧ le ≤ 35000)
    (hpa : 30000 ≤ pa ∧ pa ≤ 35000) (hpb : 30000 ≤ pb ∧ pb ≤ 35000)
    (hpc : 30000 ≤ pc ∧ pc ≤ 35000) (hpe : 30000 ≤ pe ∧ pe ≤ 35000)
    (hqa : qa < 65536) (hqb : qb < 65536) (hqc : qc < 65536)
    (h : ((la + 65536 * (lb + 65536 * (lc + 65536 * le))) +
          (pa + 65536 * (pb + 65536 * (pc + 65536 * pe)))) -
          0x8000800080008000 =
         qa + 65536 * (qb + 65536 * (qc + 65536 * qe))) :
    la + pa - 32768 = qa ∧ lb + pb - 32768 = qb ∧
      lc + pc - 32768 = qc ∧ le + pe - 32768 = qe := by
  omega

private lemma coordLaneSpec_bounds {x : Nat × Nat} (h : coordLaneSpec x = true) :
    (30000 ≤ packCoordLane x ∧ packCoordLane x ≤ 35000) ∧
      packCoordLane x < 65536 ∧
      (packCoordLane x : ℤ) = 32768 + sToInt x := by
  have hd : -1000 ≤ sToInt x ∧ sToInt x ≤ 1000 ∧ (packCoordLane x : ℤ) = 32768 + sToInt x :=
    of_decide_eq_true h
  refine ⟨⟨by omega, by omega⟩, by omega, hd.2.2⟩

private lemma planarIsoOf_eq_of_packed_match
    {midx off w ta tb tc te : Nat}
    (hmidx : midx < 64) (hoff : off < 23) (hw : w < 23)
    (hta : ta < 256) (htb : tb < 256) (htc : tc < 256) (hte : te < 256)
    (hmatch : Nat.sub
      (Nat.add (getRowSlot (multActionRow midx) off) (packTranslationScaled ta tb tc te))
      packedQuadBias = getRowSlot ptScaledRow w) :
    planarIsoOf (unitMultipliersS midx).1 (unitMultipliersS midx).2.toZOmegaEta
      (⟨(128, ta), (128, tb), (128, tc), (128, te)⟩ : SZOmegaEta).toZOmegaEta
      (coupledSpindlePoint ⟨off, hoff⟩) = coupledSpindlePoint ⟨w, hw⟩ := by
  have htab := checkActionTablesSpec_ok
  unfold checkActionTablesSpec at htab
  simp only [Bool.and_eq_true] at htab
  have hpt := List.all_eq_true.mp htab.1 w (List.mem_range.mpr hw)
  have hmu := List.all_eq_true.mp
    (List.all_eq_true.mp htab.2 midx (List.mem_range.mpr hmidx))
    off (List.mem_range.mpr hoff)
  simp only [Bool.and_eq_true, Nat.beq_eq, quadLaneSpec] at hpt hmu
  set Q := sScaleTwentySeven (coupledSpindlePointsS w)
  set L := sLinTripleAt midx off
  rw [hmu.2, hpt.2] at hmatch
  unfold packSZQuad packTranslationScaled packedQuadBias at hmatch
  simp only [nat_add_eq, nat_sub_eq, nat_mul_eq] at hmatch
  obtain ⟨bLa, _, eLa⟩ := coordLaneSpec_bounds hmu.1.1
  obtain ⟨bLb, _, eLb⟩ := coordLaneSpec_bounds hmu.1.2.1
  obtain ⟨bLc, _, eLc⟩ := coordLaneSpec_bounds hmu.1.2.2.1
  obtain ⟨bLe, _, eLe⟩ := coordLaneSpec_bounds hmu.1.2.2.2
  obtain ⟨_, ltQa, eQa⟩ := coordLaneSpec_bounds hpt.1.1
  obtain ⟨_, ltQb, eQb⟩ := coordLaneSpec_bounds hpt.1.2.1
  obtain ⟨_, ltQc, eQc⟩ := coordLaneSpec_bounds hpt.1.2.2.1
  obtain ⟨_, _, eQe⟩ := coordLaneSpec_bounds hpt.1.2.2.2
  obtain ⟨ha, hb, hc, he⟩ := quad_lanes_eq_of_packed
    bLa bLb bLc bLe
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    ltQa ltQb ltQc hmatch
  have hszEq : sZOmegaEtaEq
      (sIsoImageScaled (unitMultipliersS midx).1 (unitMultipliersS midx).2
        ⟨(128, ta), (128, tb), (128, tc), (128, te)⟩ (coupledSpindlePointsS off)) Q = true := by
    rw [sZOmegaEtaEq_iff]
    have hL_def : sMulTriple (unitMultipliersS midx).2
        (sCondConjTriple (unitMultipliersS midx).1 (coupledSpindlePointsS off)) = L := rfl
    unfold sIsoImageScaled
    rw [hL_def]
    unfold SZOmegaEta.toZOmegaEta
    rw [ZOmegaEta.mk.injEq]
    simp only [sToInt_sAdd, sToInt_sScaleNat]
    have htr : ∀ t : Nat, sToInt (128, t) = (t : ℤ) - 128 := fun _ => rfl
    rw [htr, htr, htr, htr]
    refine ⟨by omega, by omega, by omega, by omega⟩
  exact planarIsoOf_eq_of_sIsoImageScaled (unitMultipliersS midx).1
    (unitMultipliersS midx).2 ⟨(128, ta), (128, tb), (128, tc), (128, te)⟩
    (coupledSpindlePointsS off) (coupledSpindlePointsS w) hszEq

private def PackedAnchorValid (pairs : List (Nat × Nat)) : Prop :=
  ∀ p ∈ pairs, p.1 < 23 ∧ p.2 = getRowSlot ptScaledRow p.1

private def packedPairsToFin : List (Nat × Nat) → List (Fin 23)
  | [] => []
  | p :: ps =>
      if h : p.1 < 23 then ⟨p.1, h⟩ :: packedPairsToFin ps
      else packedPairsToFin ps

private lemma packedPairsToFin_cons (p : Nat × Nat) (ps : List (Nat × Nat)) :
    packedPairsToFin (p :: ps) =
      if h : p.1 < 23 then ⟨p.1, h⟩ :: packedPairsToFin ps else packedPairsToFin ps := rfl

private lemma buildPackedAnchorPairs_spec :
    ∀ (d off : Nat) (hv : off + d ≤ 23) (mask : Nat),
      PackedAnchorValid (buildPackedAnchorPairs d off mask) ∧
        packedPairsToFin (buildPackedAnchorPairs d off mask) = maskToFinListAux d off hv mask
  | 0, _, _, _ => ⟨fun _ hp => False.elim (List.not_mem_nil hp), rfl⟩
  | d + 1, off, hv, mask => by
      have hoff : off < 23 := by omega
      unfold buildPackedAnchorPairs maskToFinListAux
      obtain ⟨hval_rest, hfin_rest⟩ :=
        buildPackedAnchorPairs_spec d (Nat.succ off) (by omega) (Nat.div mask 2)
      cases hbit : Nat.beq (Nat.mod mask 2) 1
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨hval_rest, hfin_rest⟩
      · simp only [↓reduceIte]
        refine ⟨?_, ?_⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | htl
          · exact ⟨hoff, rfl⟩
          · exact hval_rest p htl
        · rw [packedPairsToFin_cons, dite_of_true hoff, hfin_rest]

private lemma extractPackedPair_sound (target : Nat) :
    ∀ (rem : List (Nat × Nat)) {w : Nat} {rem' : List (Nat × Nat)},
      PackedAnchorValid rem →
      extractPackedPair target rem = .some (w, rem') →
      ∃ hw : w < 23,
        target = getRowSlot ptScaledRow w ∧
          PackedAnchorValid rem' ∧
          (packedPairsToFin rem).Perm (⟨w, hw⟩ :: packedPairsToFin rem')
  | [], _, _, _, hext => by simp [extractPackedPair] at hext
  | hd :: tl, w, rem', hval, hext => by
      obtain ⟨hhd_lt, hhd_slot⟩ := hval hd List.mem_cons_self
      have hval_tl : PackedAnchorValid tl := fun p hp => hval p (List.mem_cons_of_mem _ hp)
      unfold extractPackedPair at hext
      revert hext
      cases hbeq : Nat.beq target hd.2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hrec : extractPackedPair target tl with
        | none => intro hext; cases hext
        | some res =>
            rcases res with ⟨wFound, tailRem⟩
            intro hext
            injection hext with hpair
            injection hpair with hw_eq hrem_eq
            subst hw_eq; subst hrem_eq
            obtain ⟨hw, htarg, hval_tail, hperm_tl⟩ :=
              extractPackedPair_sound target tl hval_tl hrec
            refine ⟨hw, htarg, ?_, ?_⟩
            · intro p hp
              rcases List.mem_cons.mp hp with rfl | hmem
              · exact ⟨hhd_lt, hhd_slot⟩
              · exact hval_tail p hmem
            · rw [packedPairsToFin_cons, dite_of_true hhd_lt,
                  packedPairsToFin_cons, dite_of_true hhd_lt]
              exact (hperm_tl.cons (⟨hd.1, hhd_lt⟩ : Fin 23)).trans
                (List.Perm.swap (⟨wFound, hw⟩ : Fin 23) (⟨hd.1, hhd_lt⟩ : Fin 23) _)
      · simp only [↓reduceIte]
        intro hext
        injection hext with hpair
        injection hpair with hw_eq hrem_eq
        subst hw_eq; subst hrem_eq
        have htarg : target = getRowSlot ptScaledRow hd.1 :=
          (Nat.beq_eq.mp hbeq).trans hhd_slot
        refine ⟨hhd_lt, htarg, hval_tl, ?_⟩
        rw [packedPairsToFin_cons, dite_of_true hhd_lt]

private lemma checkMaskPacked_perm
    {midx ta tb tc te : Nat}
    (hmidx : midx < 64) (hta : ta < 256) (htb : tb < 256) (htc : tc < 256) (hte : te < 256) :
    ∀ (d off : Nat) (hv : off + d ≤ 23) (mask : Nat) (rem : List (Nat × Nat)),
      PackedAnchorValid rem →
      checkMaskPacked (multActionRow midx) (packTranslationScaled ta tb tc te) d off mask rem =
        true →
      (((maskToFinListAux d off hv mask).map coupledSpindlePoint).map
        (planarIsoOf (unitMultipliersS midx).1 (unitMultipliersS midx).2.toZOmegaEta
          (⟨(128, ta), (128, tb), (128, tc), (128, te)⟩ : SZOmegaEta).toZOmegaEta)).Perm
        ((packedPairsToFin rem).map coupledSpindlePoint)
  | 0, _, _, _, [], _, _ => List.Perm.refl []
  | 0, _, _, _, _ :: _, _, hok => by simp [checkMaskPacked] at hok
  | d + 1, off, hv, mask, rem, hval, hok => by
      have hoff : off < 23 := by omega
      unfold checkMaskPacked at hok
      revert hok
      cases hbit : Nat.beq (Nat.mod mask 2) 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hbitOne : Nat.beq (Nat.mod mask 2) 1 = true := nat_mod2_beq1_of_beq0_false hbit
        set img := Nat.sub
          (Nat.add (getRowSlot (multActionRow midx) off) (packTranslationScaled ta tb tc te))
          packedQuadBias
        cases hext : extractPackedPair img rem with
        | none => intro hok; cases hok
        | some res =>
            rcases res with ⟨w, rem'⟩
            intro hok
            obtain ⟨hw, himg, hval', hperm_rem⟩ := extractPackedPair_sound img rem hval hext
            have hpt_eq := planarIsoOf_eq_of_packed_match hmidx hoff hw hta htb htc hte himg
            have hih := checkMaskPacked_perm hmidx hta htb htc hte d (Nat.succ off)
              (by omega) (Nat.div mask 2) rem' hval' hok
            unfold maskToFinListAux
            simp only [hbitOne, ↓reduceIte, List.map_cons, hpt_eq]
            exact (hih.cons (coupledSpindlePoint ⟨w, hw⟩)).trans
              ((hperm_rem.map coupledSpindlePoint).symm)
      · simp only [↓reduceIte]
        intro hok
        have hbitOne : Nat.beq (Nat.mod mask 2) 1 = false := nat_mod2_beq1_of_beq0_true hbit
        unfold maskToFinListAux
        simp only [hbitOne, Bool.false_eq_true, ↓reduceIte]
        exact checkMaskPacked_perm hmidx hta htb htc hte d (Nat.succ off)
          (by omega) (Nat.div mask 2) rem hval hok

private lemma checkMaskPacked_torus_eq (L : ℝ) (S : Set Torus2)
    {midx ta tb tc te mask : Nat} {rem : List (Nat × Nat)}
    (hmidx : midx < 64) (hta : ta < 256) (htb : tb < 256) (htc : tc < 256) (hte : te < 256)
    (hval : PackedAnchorValid rem)
    (hok : checkMaskPacked (multActionRow midx) (packTranslationScaled ta tb tc te)
      23 0 mask rem = true) :
    torusSubprob L S ((maskToFinList mask).map coupledSpindlePoint) =
      torusSubprob L S ((packedPairsToFin rem).map coupledSpindlePoint) := by
  have hiso : IsPlanarIsometry
      (planarIsoOf (unitMultipliersS midx).1 (unitMultipliersS midx).2.toZOmegaEta
        (⟨(128, ta), (128, tb), (128, tc), (128, te)⟩ : SZOmegaEta).toZOmegaEta) :=
    isPlanarIsometry_planarIsoOf _ _ _ (unitMultipliersS_sqDist midx)
  have hperm := checkMaskPacked_perm hmidx hta htb htc hte 23 0 (by decide) mask rem hval hok
  unfold maskToFinList
  rw [← torusSubprob_map_isometry L S _ hiso]
  exact torusSubprob_perm L S hperm

private lemma stepIsoChunk_sound (L : ℝ) (S : Set Torus2) :
    ∀ (k blob : Nat) (hasA : Bool) (anc : List (Nat × Nat)) (nS pS : Nat)
      {hasA' : Bool} {anc' : List (Nat × Nat)} {nS' pS' : Nat},
      PackedAnchorValid anc →
      stepIsoChunk k blob hasA anc nS pS = .some (hasA', anc', nS', pS') →
      PackedAnchorValid anc' ∧
        (((pS : ℤ) - (nS : ℤ) : ℝ) *
          torusSubprob L S ((packedPairsToFin anc).map coupledSpindlePoint)) +
          ((isoChunkRawTerms k blob).map (rawTermTorusVal L S)).sum =
        (((pS' : ℤ) - (nS' : ℤ) : ℝ) *
          torusSubprob L S ((packedPairsToFin anc').map coupledSpindlePoint))
  | 0, _, _, anc, _, _, _, _, _, _, hval, hstep => by
      unfold stepIsoChunk at hstep
      injection hstep with htuple
      simp only [Prod.mk.injEq] at htuple
      rcases htuple with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨hval, by simp [isoChunkRawTerms]⟩
  | k + 1, blob, hasA, anc, nS, pS, hasA', anc', nS', pS', hval, hstep => by
      unfold stepIsoChunk at hstep
      dsimp only at hstep
      unfold isoChunkRawTerms
      dsimp only
      rw [List.map_cons, List.sum_cons]
      revert hstep
      cases Nat.beq (Nat.land (Nat.land blob isoWordMask) 1) 1
      · cases hasA
        · intro hstep; cases hstep
        · cases hchk : checkMaskPacked
              (multActionRow (Nat.land (Nat.shiftRight (Nat.land blob isoWordMask) 53) 63))
              (packTranslationScaled
                (Nat.land (Nat.shiftRight (Nat.land blob isoWordMask) 59) 255)
                (Nat.land (Nat.shiftRight (Nat.land blob isoWordMask) 67) 255)
                (Nat.land (Nat.shiftRight (Nat.land blob isoWordMask) 75) 255)
                (Nat.land (Nat.shiftRight (Nat.land blob isoWordMask) 83) 255))
              23 0 (Nat.land (Nat.shiftRight (Nat.land blob isoWordMask) 1) 0x7FFFFF) anc
          · intro hstep; cases hstep
          · have htor := checkMaskPacked_torus_eq L S
              (land_63_lt _) (land_255_lt _) (land_255_lt _) (land_255_lt _) (land_255_lt _)
              hval hchk
            cases Nat.beq (Nat.land (Nat.shiftRight (Nat.land blob isoWordMask) 24) 1) 1
            · intro hstep
              obtain ⟨hval', heq⟩ := stepIsoChunk_sound L S k (Nat.shiftRight blob 96)
                true anc nS
                (Nat.add pS (Nat.land (Nat.shiftRight (Nat.land blob isoWordMask) 25) 0xFFFFFFF))
                hval hstep
              refine ⟨hval', ?_⟩
              rw [rawTermTorusVal_mk, sToInt_sOfSignMag_false, htor]
              simp only [nat_add_eq] at heq
              push_cast at heq ⊢
              linarith
            · intro hstep
              obtain ⟨hval', heq⟩ := stepIsoChunk_sound L S k (Nat.shiftRight blob 96)
                true anc
                (Nat.add nS (Nat.land (Nat.shiftRight (Nat.land blob isoWordMask) 25) 0xFFFFFFF))
                pS hval hstep
              refine ⟨hval', ?_⟩
              rw [rawTermTorusVal_mk, sToInt_sOfSignMag_true, htor]
              simp only [nat_add_eq] at heq
              push_cast at heq ⊢
              linarith
      · cases hnp : Nat.beq nS pS
        · intro hstep; cases hstep
        · have hnp_eq : nS = pS := Nat.beq_eq.mp hnp
          obtain ⟨hval_new, hfin_new⟩ := buildPackedAnchorPairs_spec 23 0 (by decide)
            (Nat.land (Nat.shiftRight (Nat.land blob isoWordMask) 1) 0x7FFFFF)
          cases checkMaskPacked
              (multActionRow (Nat.land (Nat.shiftRight (Nat.land blob isoWordMask) 53) 63))
              (packTranslationScaled
                (Nat.land (Nat.shiftRight (Nat.land blob isoWordMask) 59) 255)
                (Nat.land (Nat.shiftRight (Nat.land blob isoWordMask) 67) 255)
                (Nat.land (Nat.shiftRight (Nat.land blob isoWordMask) 75) 255)
                (Nat.land (Nat.shiftRight (Nat.land blob isoWordMask) 83) 255))
              23 0 (Nat.land (Nat.shiftRight (Nat.land blob isoWordMask) 1) 0x7FFFFF)
              (buildPackedAnchorPairs 23 0
                (Nat.land (Nat.shiftRight (Nat.land blob isoWordMask) 1) 0x7FFFFF))
          · intro hstep; cases hstep
          · cases Nat.beq (Nat.land (Nat.shiftRight (Nat.land blob isoWordMask) 24) 1) 1
            · intro hstep
              obtain ⟨hval', heq⟩ := stepIsoChunk_sound L S k (Nat.shiftRight blob 96)
                true
                (buildPackedAnchorPairs 23 0
                  (Nat.land (Nat.shiftRight (Nat.land blob isoWordMask) 1) 0x7FFFFF))
                0 (Nat.land (Nat.shiftRight (Nat.land blob isoWordMask) 25) 0xFFFFFFF)
                hval_new hstep
              refine ⟨hval', ?_⟩
              rw [rawTermTorusVal_mk, sToInt_sOfSignMag_false]
              unfold maskToFinList
              rw [hnp_eq, ← hfin_new]
              push_cast at heq ⊢
              linarith
            · intro hstep
              obtain ⟨hval', heq⟩ := stepIsoChunk_sound L S k (Nat.shiftRight blob 96)
                true
                (buildPackedAnchorPairs 23 0
                  (Nat.land (Nat.shiftRight (Nat.land blob isoWordMask) 1) 0x7FFFFF))
                (Nat.land (Nat.shiftRight (Nat.land blob isoWordMask) 25) 0xFFFFFFF) 0
                hval_new hstep
              refine ⟨hval', ?_⟩
              rw [rawTermTorusVal_mk, sToInt_sOfSignMag_true]
              unfold maskToFinList
              rw [hnp_eq, ← hfin_new]
              push_cast at heq ⊢
              linarith

private lemma checkIsoChunks_sound (L : ℝ) (S : Set Torus2) :
    ∀ (cs : List (Nat × Nat)) (hasA : Bool) (anc : List (Nat × Nat)) (nS pS : Nat),
      PackedAnchorValid anc →
      checkIsoChunks cs hasA anc nS pS = true →
      (((pS : ℤ) - (nS : ℤ) : ℝ) *
        torusSubprob L S ((packedPairsToFin anc).map coupledSpindlePoint)) +
        ((isoChunksRawTerms cs).map (rawTermTorusVal L S)).sum = 0
  | [], _, _, nS, pS, _, hok => by
      unfold checkIsoChunks at hok
      have hnp : nS = pS := Nat.beq_eq.mp hok
      simp [isoChunksRawTerms, hnp]
  | (cnt, blob) :: cs, hasA, anc, nS, pS, hval, hok => by
      unfold checkIsoChunks at hok
      revert hok
      cases hstep : stepIsoChunk cnt blob hasA anc nS pS with
      | none => intro hok; cases hok
      | some st =>
          rcases st with ⟨hasA', anc', nS', pS'⟩
          intro hok
          obtain ⟨hval', heq⟩ := stepIsoChunk_sound L S cnt blob hasA anc nS pS hval hstep
          have hih := checkIsoChunks_sound L S cs hasA' anc' nS' pS' hval' hok
          unfold isoChunksRawTerms
          rw [List.map_append, List.sum_append]
          linarith

private lemma checkIsoTree_sound (L : ℝ) (S : Set Torus2) :
    ∀ (it : IsoChunkTree), checkIsoTree it = true →
      ((isoTreeRawTerms it).map (rawTermTorusVal L S)).sum = 0
  | .leaf cs, hok => by
      unfold checkIsoTree at hok
      unfold isoTreeRawTerms
      have h := checkIsoChunks_sound L S cs false [] 0 0
        (fun _ hp => False.elim (List.not_mem_nil hp)) hok
      simpa using h
  | .branch l r, hok => by
      unfold checkIsoTree at hok
      cases hl : checkIsoTree l
      · simp [hl] at hok
      · simp only [hl, ↓reduceIte] at hok
        unfold isoTreeRawTerms
        rw [List.map_append, List.sum_append,
          checkIsoTree_sound L S l hl, checkIsoTree_sound L S r hok, add_zero]

/-! ### Singleton & Pair Distance Group Soundness (`coupledSpindle_torus_decomp`) -/

private lemma list_sum_map_mul_const {α : Type*} (xs : List α) (f : α → ℤ) (C : ℝ) :
    (xs.map fun x => (f x : ℝ) * C).sum = ((xs.map f).sum : ℝ) * C := by
  induction xs with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, ih, Int.cast_add]
      ring

def checkSingletonsSpec : Bool :=
  let vertsOk := singletonWeightsS.all fun (i, _, _) =>
    if hi : i < 23 then decide (maskToFinList (Nat.pow 2 i) = [⟨i, hi⟩]) else false
  let sumS := singletonWeightsS.foldl
    (fun acc (_, neg, mag) => sAdd acc (sOfSignMag neg mag)) sZero
  Bool.and vertsOk (sEq sumS (0, 100000000))

private lemma checkSingletonsSpec_ok : checkSingletonsSpec = true := by decide +kernel

private lemma foldl_sAdd_eq_sum {α : Type*} (xs : List α) (g : α → Nat × Nat)
    (acc : Nat × Nat) :
    sToInt (xs.foldl (fun a x => sAdd a (g x)) acc) =
      sToInt acc + (xs.map fun x => sToInt (g x)).sum := by
  induction xs generalizing acc with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, sToInt_sAdd]
      ring

private lemma singletonRawTerms_torus_sum (L : ℝ) {S : Set Torus2} (hS : MeasurableSet S) :
    ((singletonRawTerms.map (rawTermTorusVal L S)).sum) =
      (100000000 : ℝ) * (volume S).toReal := by
  have hspec := checkSingletonsSpec_ok
  unfold checkSingletonsSpec at hspec
  simp only [Bool.and_eq_true] at hspec
  obtain ⟨hverts, hsum⟩ := hspec
  have hsum_int : (singletonWeightsS.map fun (_, neg, mag) =>
      sToInt (sOfSignMag neg mag)).sum = 100000000 := by
    have hf := foldl_sAdd_eq_sum singletonWeightsS (fun (_, neg, mag) => sOfSignMag neg mag) sZero
    have heq := (sEq_iff _ _).mp hsum
    rw [sToInt_sZero, zero_add] at hf
    rw [← hf, heq]
    simp [sToInt]
  unfold singletonRawTerms
  rw [List.map_map]
  have hcongr : List.map (rawTermTorusVal L S ∘ fun (i, isNeg, mag) =>
      (isNeg, mag, Nat.pow 2 i)) singletonWeightsS =
      singletonWeightsS.map (fun (_, isNeg, mag) =>
        (sToInt (sOfSignMag isNeg mag) : ℝ) * (volume S).toReal) := by
    refine List.map_congr_left fun entry hentry => ?_
    rcases entry with ⟨i, isNeg, mag⟩
    have hv := List.all_eq_true.mp hverts (i, isNeg, mag) hentry
    dsimp only at hv
    split_ifs at hv with hi
    have hmask : maskToFinList (Nat.pow 2 i) = [⟨i, hi⟩] := of_decide_eq_true hv
    simp only [Function.comp_apply, rawTermTorusVal, rawTermToMon, hmask, List.map_cons,
      List.map_nil, torusSubprob_singleton L hS]
  rw [hcongr, list_sum_map_mul_const, hsum_int]
  norm_num

def checkSinglePairEntry (As Bs : Nat × Nat) (entry : Nat × Nat × Bool × Nat) : Bool :=
  let (i, j, _, _) := entry
  if hi : i < 23 then
    if hj : j < 23 then
      let d := sSqDist144 (coupledSpindlePointsS i) (coupledSpindlePointsS j)
      Bool.and (decide (maskToFinList (Nat.add (Nat.pow 2 i) (Nat.pow 2 j)) = [⟨i, hi⟩, ⟨j, hj⟩]))
        (Bool.and (sEq d.1 As) (sEq d.2 Bs))
    else false
  else false

def checkPairGroupsSpec : Bool :=
  let specMatch := decide ((pairDistanceGroupsS.map fun (As, Bs, ws, _) =>
    (sToInt As, sToInt Bs, sToInt ws)) = coupledSpindlePairSpec)
  let groupsOk := pairDistanceGroupsS.all fun (As, Bs, ws, pairs) =>
    let sumS := pairs.foldl (fun acc (_, _, neg, mag) => sAdd acc (sOfSignMag neg mag)) sZero
    Bool.and (sEq sumS ws) (pairs.all (checkSinglePairEntry As Bs))
  Bool.and specMatch groupsOk

private lemma checkPairGroupsSpec_ok : checkPairGroupsSpec = true := by decide +kernel

private lemma dist_eq_pairRadius_of_sqDist144 {i j : Fin 23} {A B : ℤ}
    (h : sqDist144 (coupledSpindlePointAlg i) (coupledSpindlePointAlg j) = ⟨A, B⟩) :
    dist (coupledSpindlePoint i) (coupledSpindlePoint j) = pairRadius A B := by
  have hd := dist_sq_toPlane_mul_144 (coupledSpindlePointAlg i) (coupledSpindlePointAlg j)
  rw [h] at hd
  have hsq : dist (coupledSpindlePoint i) (coupledSpindlePoint j) ^ 2 =
      ((A : ℝ) + (B : ℝ) * Real.sqrt 33) / 144 := by
    unfold coupledSpindlePoint; linarith
  unfold pairRadius
  rw [← hsq, Real.sqrt_sq dist_nonneg]

private lemma list_sum_flatMap {α : Type*} (xs : List α) (f : α → List ℝ) :
    (xs.flatMap f).sum = (xs.map fun x => (f x).sum).sum := by
  induction xs with
  | nil => simp
  | cons hd tl ih => simp only [List.flatMap_cons, List.map_cons, List.sum_append, List.sum_cons, ih]

private lemma pairGroupRawTerms_torus_sum {L : ℝ} (hL : 0 < L)
    {S : Set Torus2} (hS : MeasurableSet S) :
    ((pairGroupRawTerms.map (rawTermTorusVal L S)).sum) =
      (coupledSpindleRwList.map fun rw => rw.2 * torusRadialCorr L S rw.1).sum := by
  have hspec := checkPairGroupsSpec_ok
  unfold checkPairGroupsSpec at hspec
  simp only [Bool.and_eq_true] at hspec
  obtain ⟨hmatch_b, hgroups⟩ := hspec
  have hmatch : (pairDistanceGroupsS.map fun (As, Bs, ws, _) =>
      (sToInt As, sToInt Bs, sToInt ws)) = coupledSpindlePairSpec :=
    of_decide_eq_true hmatch_b
  unfold pairGroupRawTerms
  rw [List.map_flatMap, list_sum_flatMap]
  have hgroup_eq : List.map (fun (As, Bs, ws, pairs) =>
      ((pairs.map fun (i, j, isNeg, mag) =>
        (isNeg, mag, Nat.add (Nat.pow 2 i) (Nat.pow 2 j))).map (rawTermTorusVal L S)).sum)
      pairDistanceGroupsS =
      pairDistanceGroupsS.map (fun (As, Bs, ws, _) =>
        (sToInt ws : ℝ) * torusRadialCorr L S (pairRadius (sToInt As) (sToInt Bs))) := by
    refine List.map_congr_left fun grp hgrp => ?_
    rcases grp with ⟨As, Bs, ws, pairs⟩
    have hg := List.all_eq_true.mp hgroups (As, Bs, ws, pairs) hgrp
    dsimp only at hg
    simp only [Bool.and_eq_true] at hg
    obtain ⟨hw_sum, hpairs⟩ := hg
    dsimp only
    rw [List.map_map]
    have hp_congr : List.map (rawTermTorusVal L S ∘ fun (i, j, isNeg, mag) =>
        (isNeg, mag, Nat.add (Nat.pow 2 i) (Nat.pow 2 j))) pairs =
        pairs.map (fun (_, _, isNeg, mag) =>
          (sToInt (sOfSignMag isNeg mag) : ℝ) *
            torusRadialCorr L S (pairRadius (sToInt As) (sToInt Bs))) := by
      refine List.map_congr_left fun pe hpe => ?_
      rcases pe with ⟨i, j, isNeg, mag⟩
      have hp := List.all_eq_true.mp hpairs (i, j, isNeg, mag) hpe
      unfold checkSinglePairEntry at hp
      dsimp only at hp
      split_ifs at hp with hi hj
      simp only [Bool.and_eq_true, sEq_iff] at hp
      have hmask : maskToFinList (Nat.add (Nat.pow 2 i) (Nat.pow 2 j)) = [⟨i, hi⟩, ⟨j, hj⟩] :=
        of_decide_eq_true hp.1
      have hsd := (sSqDist144_eq_sqDist144 (coupledSpindlePointsS i) (coupledSpindlePointsS j)).symm
      rw [hp.2.1, hp.2.2] at hsd
      have hrad := dist_eq_pairRadius_of_sqDist144 (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) hsd
      simp only [Function.comp_apply, rawTermTorusVal, rawTermToMon, hmask, List.map_cons,
        List.map_nil, torusSubprob_pair_eq_radialCorr hL hS, hrad]
    rw [hp_congr, list_sum_map_mul_const]
    have hf := foldl_sAdd_eq_sum pairs (fun (_, _, neg, mag) => sOfSignMag neg mag) sZero
    rw [sToInt_sZero, zero_add] at hf
    have hws := (sEq_iff _ _).mp hw_sum
    rw [← hf, hws]
  rw [hgroup_eq]
  unfold coupledSpindleRwList
  rw [← hmatch, List.map_map, List.map_map]
  rfl

theorem coupledSpindle_torus_decomp
    (hiso : checkIsoTree coupledSpindleIsoTree = true) :
    ∀ {L : ℝ}, 0 < L → ∀ {S : Set Torus2}, MeasurableSet S →
      (100000000 : ℝ) * (volume S).toReal +
        (coupledSpindleRwList.map fun rw => rw.2 * torusRadialCorr L S rw.1).sum =
      (coupledSpindleMons.map fun term =>
        (term.1 : ℝ) * torusSubprob L S (term.2.map coupledSpindlePoint)).sum := by
  intro L hL S hS
  symm
  unfold coupledSpindleMons monsOf rawTermsOf
  rw [List.map_map]
  change (List.map (rawTermTorusVal L S)
    (singletonRawTerms ++ pairGroupRawTerms ++ isoTreeRawTerms coupledSpindleIsoTree)).sum = _
  rw [List.map_append, List.map_append, List.sum_append, List.sum_append,
    singletonRawTerms_torus_sum L hS, pairGroupRawTerms_torus_sum hL hS,
    checkIsoTree_sound L S coupledSpindleIsoTree hiso, add_zero]

/-! ### `PolyBucketTree` Bijection Soundness (`110,655` Monomials) -/

def maskBitsAll (m : Fin 23 → Bool) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | d + 1, v, mask =>
      let rest := maskBitsAll m d (Nat.succ v) (Nat.div mask 2)
      match Nat.beq (Nat.mod mask 2) 1 with
      | true => if hv : v < 23 then Bool.and (m ⟨v, hv⟩) rest else false
      | false => rest

private lemma maskToFinListAux_all_eq_maskBitsAll (m : Fin 23 → Bool) :
    ∀ (d v : Nat) (hv : v + d ≤ 23) (mask : Nat),
      (maskToFinListAux d v hv mask).all m = maskBitsAll m d v mask
  | 0, _, _, _ => rfl
  | d + 1, v, hv, mask => by
      have hv_lt : v < 23 := by omega
      unfold maskToFinListAux maskBitsAll
      cases hbit : Nat.beq (Nat.mod mask 2) 1
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact maskToFinListAux_all_eq_maskBitsAll m d (Nat.succ v) (by omega) (Nat.div mask 2)
      · simp only [↓reduceIte, dite_of_true hv_lt, List.all_cons]
        rw [maskToFinListAux_all_eq_maskBitsAll m d (Nat.succ v) (by omega) (Nat.div mask 2)]

private lemma maskBitsAll_succ_eq (m : Fin 23 → Bool) (d v mask : Nat) :
    maskBitsAll m (d + 1) v mask =
      Bool.and (maskBitsAll m 1 v (Nat.mod mask 2))
        (maskBitsAll m d (v + 1) (Nat.div mask 2)) := by
  have hm : Nat.mod (Nat.mod mask 2) 2 = Nat.mod mask 2 := by simp only [nat_mod_eq]; omega
  have hz : ∀ x y, maskBitsAll m 0 x y = true := fun _ _ => rfl
  conv_lhs => unfold maskBitsAll
  conv_rhs => enter [1]; unfold maskBitsAll
  rw [hm, hz]
  cases Nat.beq (Nat.mod mask 2) 1
  · simp
  · by_cases hv : v < 23
    · simp only [dite_of_true hv]; cases m ⟨v, hv⟩ <;> rfl
    · simp only [dite_of_false hv]; rfl

private lemma maskBitsAll_split (m : Fin 23 → Bool) :
    ∀ (v d base lo hi : Nat), lo < 2 ^ v →
      maskBitsAll m (v + d) base (lo + 2 ^ v * hi) =
        Bool.and (maskBitsAll m v base lo) (maskBitsAll m d (base + v) hi)
  | 0, _, _, lo, _, hlo => by
      have hloZero : lo = 0 := by simp at hlo; exact hlo
      subst hloZero
      simp [maskBitsAll]
  | u + 1, d, base, lo, hi, hlo => by
      have hpow_hi : 2 ^ (u + 1) * hi = 2 * (2 ^ u * hi) := by rw [Nat.pow_succ]; ring
      have hmod : Nat.mod (lo + 2 ^ (u + 1) * hi) 2 = Nat.mod lo 2 := by
        rw [hpow_hi]; simp only [nat_mod_eq, Nat.add_mul_mod_self_left]
      have hdiv : Nat.div (lo + 2 ^ (u + 1) * hi) 2 = Nat.div lo 2 + 2 ^ u * hi := by
        rw [hpow_hi]; simp only [nat_div_eq, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
      have hlo_div : Nat.div lo 2 < 2 ^ u := by
        rw [Nat.pow_succ] at hlo; simp only [nat_div_eq]; omega
      rw [show u + 1 + d = (u + d) + 1 by omega,
        maskBitsAll_succ_eq m (u + d) base (lo + 2 ^ (u + 1) * hi),
        maskBitsAll_succ_eq m u base lo, hmod, hdiv,
        maskBitsAll_split m u d (base + 1) (Nat.div lo 2) hi hlo_div,
        show base + 1 + u = base + (u + 1) by omega, Bool.and_assoc]

def evalRawTerms (m : Fin 23 → Bool) (xs : List (Bool × Nat × Nat)) : ℤ :=
  (xs.map fun (isNeg, mag, mask) =>
    if (maskToFinList mask).all m then sToInt (sOfSignMag isNeg mag) else 0).sum

private lemma monsOf_map_sum_eq (m : Fin 23 → Bool) (it : IsoChunkTree) :
    (((monsOf it).map fun term => if term.2.all m then (term.1 : ℝ) else 0).sum) =
      (evalRawTerms m (rawTermsOf it) : ℝ) := by
  unfold monsOf evalRawTerms
  suffices h : ∀ xs : List (Bool × Nat × Nat),
      (((xs.map rawTermToMon).map fun term => if term.2.all m then (term.1 : ℝ) else 0).sum) =
      (((xs.map fun (isNeg, mag, mask) =>
        if (maskToFinList mask).all m then sToInt (sOfSignMag isNeg mag) else 0).sum : ℤ) : ℝ) by
    exact h (rawTermsOf it)
  intro xs
  induction xs with
  | nil => simp
  | cons hd tl ih =>
      rcases hd with ⟨isNeg, mag, mask⟩
      have hhead :
          (if (rawTermToMon (isNeg, mag, mask)).2.all m then
            ((rawTermToMon (isNeg, mag, mask)).1 : ℝ) else 0) =
          ((if (maskToFinList mask).all m then sToInt (sOfSignMag isNeg mag) else 0 : ℤ) : ℝ) := by
        change (if (maskToFinList mask).all m then (sToInt (sOfSignMag isNeg mag) : ℝ) else 0) = _
        split_ifs
        · rfl
        · exact Int.cast_zero.symm
      rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
        Int.cast_add, ih, hhead]

def evalBucketWords (m : Fin 23 → Bool) : Nat → Nat → ℤ
  | 0, _ => 0
  | k + 1, blob =>
      let w := Nat.land blob lowWordMask
      let rest := Nat.shiftRight blob 64
      let tailIdx := Nat.land w 1023
      let isNeg := Nat.beq (Nat.land (Nat.shiftRight w 10) 1) 1
      let mag := Nat.land (Nat.shiftRight w 11) 0x1FFFFFFF
      (if maskBitsAll m 10 13 tailIdx then sToInt (sOfSignMag isNeg mag) else 0) +
        evalBucketWords m k rest

def evalPolyTree (m : Fin 23 → Bool) : Nat → Nat → PolyBucketTree → ℤ
  | _, _, .zero => 0
  | 0, _, .leaf cnt blob => evalBucketWords m cnt blob
  | d + 1, v, .branch l r =>
      evalPolyTree m d (v + 1) l +
        (if hv : v < 23 then if m ⟨v, hv⟩ then evalPolyTree m d (v + 1) r else 0 else 0)
  | _, _, _ => 0

def polyBucketEntries (corePref stride : Nat) : Nat → Nat → List (Nat × (Bool × Nat × Nat))
  | 0, _ => []
  | k + 1, blob =>
      let w := Nat.land blob lowWordMask
      let rest := Nat.shiftRight blob 64
      let tailIdx := Nat.land w 1023
      let isNeg := Nat.beq (Nat.land (Nat.shiftRight w 10) 1) 1
      let mag := Nat.land (Nat.shiftRight w 11) 0x1FFFFFFF
      let seqIdx := Nat.shiftRight w 40
      (seqIdx, (isNeg, mag, corePref + stride * tailIdx)) ::
        polyBucketEntries corePref stride k rest

def polyTreeEntries : Nat → Nat → Nat → PolyBucketTree → List (Nat × (Bool × Nat × Nat))
  | _, _, _, .zero => []
  | 0, corePref, stride, .leaf cnt blob => polyBucketEntries corePref stride cnt blob
  | d + 1, corePref, stride, .branch l r =>
      polyTreeEntries d corePref (2 * stride) l ++
        polyTreeEntries d (corePref + stride) (2 * stride) r
  | _, _, _, _ => []

private lemma checkBucketWordsWF_length :
    ∀ (k blob minTail cntAcc absAcc cntOut absOut corePref stride : Nat),
      checkBucketWordsWF k blob minTail cntAcc absAcc = .some (cntOut, absOut) →
      cntAcc + (polyBucketEntries corePref stride k blob).length = cntOut
  | 0, _, _, cntAcc, _, cntOut, _, _, _, h => by
      simp only [checkBucketWordsWF, Option.some.injEq, Prod.mk.injEq] at h
      simp [polyBucketEntries, h.1]
  | k + 1, blob, minTail, cntAcc, absAcc, cntOut, absOut, corePref, stride, h => by
      unfold checkBucketWordsWF at h
      dsimp only at h
      split_ifs at h with hcond
      have hih := checkBucketWordsWF_length k (Nat.shiftRight blob 64)
        (Nat.succ (Nat.land (Nat.land blob lowWordMask) 1023))
        (Nat.succ cntAcc)
        (Nat.add absAcc (Nat.land (Nat.shiftRight (Nat.land blob lowWordMask) 11) 0x1FFFFFFF))
        cntOut absOut corePref stride h
      unfold polyBucketEntries
      simp only [List.length_cons]
      omega

private lemma checkPolyTreeWF_length :
    ∀ (d : Nat) (pt : PolyBucketTree) (cnt absSum corePref stride : Nat),
      checkPolyTreeWF d pt = .some (cnt, absSum) →
      (polyTreeEntries d corePref stride pt).length = cnt
  | d, .zero, cnt, _, corePref, stride, h => by
      simp only [checkPolyTreeWF, Option.some.injEq, Prod.mk.injEq] at h
      have hz : polyTreeEntries d corePref stride .zero = [] := by cases d <;> rfl
      rw [hz, List.length_nil]
      exact h.1
  | 0, .leaf cntB blob, cnt, absSum, corePref, stride, h => by
      unfold checkPolyTreeWF at h
      have hlen := checkBucketWordsWF_length cntB blob 0 0 0 cnt absSum corePref stride h
      change (polyBucketEntries corePref stride cntB blob).length = cnt
      omega
  | 0, .branch _ _, _, _, _, _, h => by simp [checkPolyTreeWF] at h
  | _ + 1, .leaf _ _, _, _, _, _, h => by simp [checkPolyTreeWF] at h
  | d + 1, .branch l r, cnt, absSum, corePref, stride, h => by
      unfold checkPolyTreeWF at h
      revert h
      cases hl : checkPolyTreeWF d l with
      | none => intro h; cases h
      | some pL =>
          rcases pL with ⟨cL, aL⟩
          cases hr : checkPolyTreeWF d r with
          | none => intro h; cases h
          | some pR =>
              rcases pR with ⟨cR, aR⟩
              intro h
              simp only [Option.some.injEq, Prod.mk.injEq, nat_add_eq] at h
              change (polyTreeEntries d corePref (2 * stride) l ++
                polyTreeEntries d (corePref + stride) (2 * stride) r).length = cnt
              rw [List.length_append,
                checkPolyTreeWF_length d l cL aL corePref (2 * stride) hl,
                checkPolyTreeWF_length d r cR aR (corePref + stride) (2 * stride) hr, h.1]

private lemma mem_polyBucketEntries_of_lookup :
    ∀ (k blob targetTail corePref stride : Nat) (fNeg : Bool) (fMag fIdx : Nat),
      lookupBucketWord targetTail k blob = .some (fNeg, fMag, fIdx) →
      (fIdx, (fNeg, fMag, corePref + stride * targetTail)) ∈
        polyBucketEntries corePref stride k blob
  | 0, _, _, _, _, _, _, _, h => by simp [lookupBucketWord] at h
  | k + 1, blob, targetTail, corePref, stride, fNeg, fMag, fIdx, h => by
      unfold lookupBucketWord at h
      dsimp only at h
      revert h
      cases hbeq : Nat.beq (Nat.land (Nat.land blob lowWordMask) 1023) targetTail
      · intro h
        unfold polyBucketEntries
        exact List.mem_cons_of_mem _
          (mem_polyBucketEntries_of_lookup k (Nat.shiftRight blob 64)
            targetTail corePref stride fNeg fMag fIdx h)
      · intro h
        injection h with htuple
        simp only [Prod.mk.injEq] at htuple
        rcases htuple with ⟨rfl, rfl, rfl⟩
        have hteq : Nat.land (Nat.land blob lowWordMask) 1023 = targetTail :=
          Nat.beq_eq.mp hbeq
        unfold polyBucketEntries
        dsimp only
        rw [hteq]
        exact List.mem_cons_self

private lemma mem_polyTreeEntries_of_lookup :
    ∀ (d mask corePref stride : Nat) (pt : PolyBucketTree) (fNeg : Bool) (fMag fIdx : Nat),
      lookupPolyTree d mask pt = .some (fNeg, fMag, fIdx) →
      (fIdx, (fNeg, fMag, corePref + stride * mask)) ∈ polyTreeEntries d corePref stride pt
  | _, _, _, _, .zero, _, _, _, h => by simp [lookupPolyTree] at h
  | 0, hi, corePref, stride, .leaf cnt blob, fNeg, fMag, fIdx, h =>
      mem_polyBucketEntries_of_lookup cnt blob hi corePref stride fNeg fMag fIdx h
  | 0, _, _, _, .branch _ _, _, _, _, h => by simp [lookupPolyTree] at h
  | _ + 1, _, _, _, .leaf _ _, _, _, _, h => by simp [lookupPolyTree] at h
  | d + 1, mask, corePref, stride, .branch l r, fNeg, fMag, fIdx, h => by
      unfold lookupPolyTree at h
      change (fIdx, (fNeg, fMag, corePref + stride * mask)) ∈
        polyTreeEntries d corePref (2 * stride) l ++
          polyTreeEntries d (corePref + stride) (2 * stride) r
      cases hmod : Nat.beq (Nat.mod mask 2) 0
      · simp only [hmod, Bool.false_eq_true, ↓reduceIte] at h
        have hm1 : mask = 1 + 2 * (Nat.div mask 2) := by
          have hb := nat_mod2_beq1_of_beq0_false hmod
          have hrem : mask % 2 = 1 := by simpa [Nat.beq_eq, nat_mod_eq] using hb
          simp only [nat_div_eq]; omega
        have hmem := mem_polyTreeEntries_of_lookup d (Nat.div mask 2)
          (corePref + stride) (2 * stride) r fNeg fMag fIdx h
        have harith : (corePref + stride) + (2 * stride) * (Nat.div mask 2) =
            corePref + stride * mask := by
          conv_rhs => rw [hm1]
          ring
        rw [harith] at hmem
        exact List.mem_append_right _ hmem
      · simp only [hmod, ↓reduceIte] at h
        have hm0 : mask = 2 * (Nat.div mask 2) := by
          have hrem : mask % 2 = 0 := by simpa [Nat.beq_eq, nat_mod_eq] using hmod
          simp only [nat_div_eq]; omega
        have hmem := mem_polyTreeEntries_of_lookup d (Nat.div mask 2)
          corePref (2 * stride) l fNeg fMag fIdx h
        have harith : corePref + (2 * stride) * (Nat.div mask 2) =
            corePref + stride * mask := by
          conv_rhs => rw [hm0]
          ring
        rw [harith] at hmem
        exact List.mem_append_left _ hmem

private lemma evalRawTerms_polyBucketEntries (m : Fin 23 → Bool)
    {corePref : Nat} (hcore : corePref < 2 ^ 13) :
    ∀ (k blob : Nat),
      evalRawTerms m ((polyBucketEntries corePref (2 ^ 13) k blob).map Prod.snd) =
        if maskBitsAll m 13 0 corePref then evalBucketWords m k blob else 0
  | 0, _ => by simp [polyBucketEntries, evalRawTerms, evalBucketWords]
  | k + 1, blob => by
      unfold polyBucketEntries evalBucketWords
      unfold evalRawTerms
      simp only [List.map_cons, List.sum_cons]
      have hih := evalRawTerms_polyBucketEntries m hcore k (Nat.shiftRight blob 64)
      unfold evalRawTerms at hih
      rw [hih]
      set tailIdx := Nat.land (Nat.land blob lowWordMask) 1023
      have hsplit : (maskToFinList (corePref + 2 ^ 13 * tailIdx)).all m =
          Bool.and (maskBitsAll m 13 0 corePref) (maskBitsAll m 10 13 tailIdx) := by
        unfold maskToFinList
        rw [maskToFinListAux_all_eq_maskBitsAll]
        exact maskBitsAll_split m 13 10 0 corePref tailIdx hcore
      rw [hsplit]
      cases maskBitsAll m 13 0 corePref <;> cases maskBitsAll m 10 13 tailIdx <;> simp

private lemma evalRawTerms_append (m : Fin 23 → Bool) (xs ys : List (Bool × Nat × Nat)) :
    evalRawTerms m (xs ++ ys) = evalRawTerms m xs + evalRawTerms m ys := by
  unfold evalRawTerms
  rw [List.map_append, List.sum_append]

private lemma evalRawTerms_polyTreeEntries (m : Fin 23 → Bool) :
    ∀ (d v : Nat) (_ : v + d = 13) (corePref : Nat) (_ : corePref < 2 ^ v)
      (pt : PolyBucketTree) {cnt absSum : Nat},
      checkPolyTreeWF d pt = .some (cnt, absSum) →
      evalRawTerms m ((polyTreeEntries d corePref (2 ^ v) pt).map Prod.snd) =
        if maskBitsAll m v 0 corePref then evalPolyTree m d v pt else 0
  | d, v, _, corePref, _, .zero, _, _, _ => by
      have hp : polyTreeEntries d corePref (2 ^ v) .zero = [] := by cases d <;> rfl
      have he : evalPolyTree m d v .zero = 0 := by cases d <;> rfl
      rw [hp, he]
      simp [evalRawTerms]
  | 0, v, hvd, corePref, hcore, .leaf cntB blob, _, _, _ => by
      have hv13 : v = 13 := by omega
      subst hv13
      exact evalRawTerms_polyBucketEntries m hcore cntB blob
  | 0, _, _, _, _, .branch _ _, _, _, hwf => by simp [checkPolyTreeWF] at hwf
  | _ + 1, _, _, _, _, .leaf _ _, _, _, hwf => by simp [checkPolyTreeWF] at hwf
  | d + 1, v, hvd, corePref, hcore, .branch l r, _, _, hwf => by
      have hv_lt : v < 23 := by omega
      unfold checkPolyTreeWF at hwf
      revert hwf
      cases hl : checkPolyTreeWF d l with
      | none => intro h; cases h
      | some pL =>
          rcases pL with ⟨cL, aL⟩
          cases hr : checkPolyTreeWF d r with
          | none => intro h; cases h
          | some pR =>
              rcases pR with ⟨cR, aR⟩
              intro _
              change evalRawTerms m
                  (((polyTreeEntries d corePref (2 * 2 ^ v) l) ++
                    (polyTreeEntries d (corePref + 2 ^ v) (2 * 2 ^ v) r)).map Prod.snd) =
                if maskBitsAll m v 0 corePref then
                  evalPolyTree m d (v + 1) l +
                    (if hv : v < 23 then if m ⟨v, hv⟩ then evalPolyTree m d (v + 1) r else 0 else 0)
                else 0
              rw [List.map_append, evalRawTerms_append,
                show 2 * 2 ^ v = 2 ^ (v + 1) by rw [Nat.pow_succ]; ring]
              have hcoreL : corePref < 2 ^ (v + 1) := by
                rw [Nat.pow_succ]; omega
              have hcoreR : corePref + 2 ^ v < 2 ^ (v + 1) := by
                rw [Nat.pow_succ]; omega
              rw [evalRawTerms_polyTreeEntries m d (v + 1) (by omega) corePref hcoreL l hl,
                  evalRawTerms_polyTreeEntries m d (v + 1) (by omega) (corePref + 2 ^ v) hcoreR r hr]
              have hmaskL : maskBitsAll m (v + 1) 0 corePref = maskBitsAll m v 0 corePref := by
                have hsp := maskBitsAll_split m v 1 0 corePref 0 hcore
                have hm0 : maskBitsAll m 1 (0 + v) 0 = true := rfl
                rw [hm0, Bool.and_true, Nat.mul_zero, Nat.add_zero] at hsp
                exact hsp
              have hmaskR : maskBitsAll m (v + 1) 0 (corePref + 2 ^ v) =
                  Bool.and (maskBitsAll m v 0 corePref) (m ⟨v, hv_lt⟩) := by
                have hsp := maskBitsAll_split m v 1 0 corePref 1 hcore
                rw [Nat.zero_add, Nat.mul_one] at hsp
                have hm1 : maskBitsAll m 1 v 1 = m ⟨v, hv_lt⟩ := by
                  unfold maskBitsAll
                  have hz : maskBitsAll m 0 (Nat.succ v) (Nat.div 1 2) = true := rfl
                  have h1 : Nat.beq (Nat.mod 1 2) 1 = true := rfl
                  rw [h1, hz]
                  dsimp only
                  rw [dite_of_true hv_lt, Bool.and_true]
                rw [hm1] at hsp
                exact hsp
              rw [hmaskL, hmaskR, dite_of_true hv_lt]
              cases maskBitsAll m v 0 corePref <;> cases m ⟨v, hv_lt⟩ <;> simp

private lemma checkRawListEquivOf_cons (pt : PolyBucketTree)
    (isNeg : Bool) (mag mask : Nat) (rest : List (Bool × Nat × Nat)) (idx : Nat) :
    checkRawListEquivOf pt ((isNeg, mag, mask) :: rest) idx =
      if !(Nat.ble mask 0x7FFFFF) then .none
      else
        match lookupPolyTree 13 mask pt with
        | .none => .none
        | .some (fNeg, fMag, fIdx) =>
            if Bool.and (Bool.beq isNeg fNeg) (Bool.and (Nat.beq mag fMag) (Nat.beq idx fIdx)) then
              checkRawListEquivOf pt rest (Nat.succ idx)
            else .none := rfl

private lemma checkRawListEquivOf_append (pt : PolyBucketTree)
    (xs ys : List (Bool × Nat × Nat)) (idx : Nat) :
    checkRawListEquivOf pt (xs ++ ys) idx =
      match checkRawListEquivOf pt xs idx with
      | .none => .none
      | .some idx' => checkRawListEquivOf pt ys idx' := by
  induction xs generalizing idx with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨isNeg, mag, mask⟩
      rw [List.cons_append, checkRawListEquivOf_cons, checkRawListEquivOf_cons]
      cases Nat.ble mask 0x7FFFFF
      · rfl
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases lookupPolyTree 13 mask pt with
        | none => rfl
        | some res =>
            rcases res with ⟨fNeg, fMag, fIdx⟩
            dsimp only
            split_ifs
            · exact ih (Nat.succ idx)
            · rfl

private lemma checkEquivChunkOf_eq_raw (pt : PolyBucketTree) :
    ∀ (k blob idx : Nat),
      checkEquivChunkOf pt k blob idx =
        checkRawListEquivOf pt (isoChunkRawTerms k blob) idx
  | 0, _, _ => rfl
  | k + 1, blob, idx => by
      unfold checkEquivChunkOf isoChunkRawTerms
      rw [checkRawListEquivOf_cons, land_mask23_le]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases lookupPolyTree 13
          (Nat.land (Nat.shiftRight (Nat.land blob isoWordMask) 1) 0x7FFFFF) pt with
      | none => rfl
      | some res =>
          rcases res with ⟨fNeg, fMag, fIdx⟩
          dsimp only
          split_ifs
          · exact checkEquivChunkOf_eq_raw pt k (Nat.shiftRight blob 96) (Nat.succ idx)
          · rfl

private lemma checkEquivChunksOf_eq_raw (pt : PolyBucketTree) :
    ∀ (cs : List (Nat × Nat)) (idx : Nat),
      checkEquivChunksOf pt cs idx =
        checkRawListEquivOf pt (isoChunksRawTerms cs) idx
  | [], _ => rfl
  | (cnt, blob) :: cs, idx => by
      unfold checkEquivChunksOf isoChunksRawTerms
      rw [checkRawListEquivOf_append, checkEquivChunkOf_eq_raw]
      cases checkRawListEquivOf pt (isoChunkRawTerms cnt blob) idx with
      | none => rfl
      | some idx' => exact checkEquivChunksOf_eq_raw pt cs idx'

private lemma checkEquivTreeOf_eq_raw (pt : PolyBucketTree) :
    ∀ (it : IsoChunkTree) (idx : Nat),
      checkEquivTreeOf pt it idx =
        checkRawListEquivOf pt (isoTreeRawTerms it) idx
  | .leaf cs, idx => checkEquivChunksOf_eq_raw pt cs idx
  | .branch l r, idx => by
      unfold checkEquivTreeOf isoTreeRawTerms
      rw [checkRawListEquivOf_append, checkEquivTreeOf_eq_raw pt l idx]
      cases checkRawListEquivOf pt (isoTreeRawTerms l) idx with
      | none => rfl
      | some idx' => exact checkEquivTreeOf_eq_raw pt r idx'

private def zipIdxFrom {α : Type*} : Nat → List α → List (Nat × α)
  | _, [] => []
  | i, x :: xs => (i, x) :: zipIdxFrom (i + 1) xs

private lemma zipIdxFrom_map_snd {α : Type*} :
    ∀ (i : Nat) (xs : List α), (zipIdxFrom i xs).map Prod.snd = xs
  | _, [] => rfl
  | i, _ :: xs => by simp [zipIdxFrom, zipIdxFrom_map_snd (i + 1) xs]

private lemma zipIdxFrom_length {α : Type*} :
    ∀ (i : Nat) (xs : List α), (zipIdxFrom i xs).length = xs.length
  | _, [] => rfl
  | i, _ :: xs => by simp [zipIdxFrom, zipIdxFrom_length (i + 1) xs]

private lemma zipIdxFrom_fst_ge {α : Type*} :
    ∀ (i : Nat) (xs : List α) {p : Nat × α}, p ∈ zipIdxFrom i xs → i ≤ p.1
  | _, [], _, hp => False.elim (List.not_mem_nil hp)
  | i, _ :: xs, _, hp => by
      rcases List.mem_cons.mp hp with rfl | htl
      · exact Nat.le_refl i
      · exact Nat.le_of_succ_le (zipIdxFrom_fst_ge (i + 1) xs htl)

private lemma zipIdxFrom_nodup {α : Type*} :
    ∀ (i : Nat) (xs : List α), (zipIdxFrom i xs).Nodup
  | _, [] => List.nodup_nil
  | i, _ :: xs =>
      List.nodup_cons.mpr
        ⟨fun hmem => Nat.not_succ_le_self i (zipIdxFrom_fst_ge (i + 1) xs hmem),
         zipIdxFrom_nodup (i + 1) xs⟩

private lemma checkRawListEquivOf_sound (pt : PolyBucketTree) :
    ∀ (xs : List (Bool × Nat × Nat)) (i j : Nat),
      checkRawListEquivOf pt xs i = .some j →
      j = i + xs.length ∧ ∀ p ∈ zipIdxFrom i xs, p ∈ polyTreeEntries 13 0 1 pt
  | [], i, j, h => by
      simp only [checkRawListEquivOf, Option.some.injEq] at h
      simp only [List.length_nil, Nat.add_zero]
      exact ⟨h.symm, fun _ hp => False.elim (List.not_mem_nil hp)⟩
  | (isNeg, mag, mask) :: tl, i, j, h => by
      rw [checkRawListEquivOf_cons] at h
      cases hble : Nat.ble mask 0x7FFFFF
      · simp [hble] at h
      · simp only [hble, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        revert h
        cases hlkp : lookupPolyTree 13 mask pt with
        | none => intro h; cases h
        | some res =>
            rcases res with ⟨fNeg, fMag, fIdx⟩
            intro h
            dsimp only at h
            split_ifs at h with hmatch
            simp only [Bool.and_eq_true, bool_beq_iff, Nat.beq_eq] at hmatch
            obtain ⟨rfl, rfl, rfl⟩ := hmatch
            obtain ⟨hj, hsub_tl⟩ := checkRawListEquivOf_sound pt tl (Nat.succ i) j h
            refine ⟨by simp only [List.length_cons]; omega, ?_⟩
            intro p hp
            rcases List.mem_cons.mp hp with rfl | htl
            · have hmem := mem_polyTreeEntries_of_lookup 13 mask 0 1 pt isNeg mag i hlkp
              simpa using hmem
            · exact hsub_tl p htl

private lemma perm_of_nodup_subset_eq_length {α : Type*} [DecidableEq α] :
    ∀ {xs ys : List α}, xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length = ys.length → xs.Perm ys
  | [], [], _, _, _ => List.Perm.nil
  | [], _ :: _, _, _, hlen => by simp at hlen
  | a :: xs, ys, hnodup, hsub, hlen => by
      have ha : a ∈ ys := hsub a List.mem_cons_self
      have hperm_ys : ys.Perm (a :: ys.erase a) := List.perm_cons_erase ha
      have hlen_er : xs.length = (ys.erase a).length := by
        have h := hperm_ys.length_eq
        simp only [List.length_cons] at h hlen
        omega
      obtain ⟨ha_not_mem, hnodup_xs⟩ := List.nodup_cons.mp hnodup
      have hsub_xs : ∀ x ∈ xs, x ∈ ys.erase a := by
        intro x hx
        have hne : x ≠ a := fun heq => ha_not_mem (heq ▸ hx)
        exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
      exact ((perm_of_nodup_subset_eq_length hnodup_xs hsub_xs hlen_er).cons a).trans
        hperm_ys.symm

private lemma evalRawTerms_eq_evalPolyTree_of (m : Fin 23 → Bool)
    (pt : PolyBucketTree) (it : IsoChunkTree)
    (hBaseEq : checkRawListEquivOf pt (singletonRawTerms ++ pairGroupRawTerms) 0 = Option.some 276)
    (hIsoEq : checkEquivTreeOf pt it 276 = Option.some 110655)
    (hPolyWF : checkPolyTreeWF 13 pt = Option.some (110655, 32136943955)) :
    evalRawTerms m (rawTermsOf it) = evalPolyTree m 13 0 pt := by
  have hFullEq : checkRawListEquivOf pt (rawTermsOf it) 0 = Option.some 110655 := by
    unfold rawTermsOf
    rw [checkRawListEquivOf_append, hBaseEq]
    dsimp only
    rw [← checkEquivTreeOf_eq_raw]
    exact hIsoEq
  obtain ⟨hlen_raw, hsub⟩ := checkRawListEquivOf_sound pt (rawTermsOf it) 0 110655 hFullEq
  have hlen_poly := checkPolyTreeWF_length 13 pt 110655 32136943955 0 1 hPolyWF
  have hperm_idx : (zipIdxFrom 0 (rawTermsOf it)).Perm (polyTreeEntries 13 0 1 pt) :=
    perm_of_nodup_subset_eq_length (zipIdxFrom_nodup 0 _) hsub
      (by rw [zipIdxFrom_length]; omega)
  have hperm_raw : (rawTermsOf it).Perm ((polyTreeEntries 13 0 1 pt).map Prod.snd) := by
    have hm := hperm_idx.map Prod.snd
    rwa [zipIdxFrom_map_snd] at hm
  have hev_perm : evalRawTerms m (rawTermsOf it) =
      evalRawTerms m ((polyTreeEntries 13 0 1 pt).map Prod.snd) := by
    unfold evalRawTerms
    exact (hperm_raw.map _).sum_eq
  rw [hev_perm]
  have hev_tree := evalRawTerms_polyTreeEntries m 13 0 rfl 0 (by decide) pt hPolyWF
  simpa [maskBitsAll] using hev_tree

/-! ### `40`-Bit-Lane SWAR GMP Fast Zeta Soundness (`evalPolyTree ≤ 146,680,780`) -/

def lane40 (w t : Nat) : Nat := (w / (2 ^ (40 * t))) % (2 ^ 40)

private lemma lane40_zero (w : Nat) : lane40 w 0 = w % (2 ^ 40) := by
  simp [lane40]

private lemma lane40_succ (w t : Nat) : lane40 w (t + 1) = lane40 (w / (2 ^ 40)) t := by
  unfold lane40
  rw [Nat.div_div_eq_div_mul, show (2 ^ 40) * (2 ^ (40 * t)) = 2 ^ (40 * (t + 1)) by
    rw [← Nat.pow_add]; congr 1; omega]

private lemma lane40_of_zero (t : Nat) : lane40 0 t = 0 := by
  simp [lane40]

private lemma lane40_lt (w t : Nat) : lane40 w t < 2 ^ 40 := by
  unfold lane40
  exact Nat.mod_lt _ (by decide)

private lemma lane40_testBit (w t j : Nat) :
    (lane40 w t).testBit j = (decide (j < 40) && w.testBit (40 * t + j)) := by
  unfold lane40
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hj : j < 40
  · simp only [hj, decide_true, Bool.true_and]; congr 1; omega
  · simp only [hj, decide_false, Bool.false_and]

private lemma lane40_land (a b t : Nat) :
    lane40 (Nat.land a b) t = Nat.land (lane40 a t) (lane40 b t) := by
  apply Nat.eq_of_testBit_eq
  intro j
  change (lane40 (a &&& b) t).testBit j = ((lane40 a t) &&& (lane40 b t)).testBit j
  simp only [lane40_testBit, Nat.testBit_and]
  cases decide (j < 40) <;> simp

private lemma lane40_shiftLeft_mul40 (a s t : Nat) :
    lane40 (Nat.shiftLeft a (40 * s)) t = if s ≤ t then lane40 a (t - s) else 0 := by
  have hsh : Nat.shiftLeft a (40 * s) = a * 2 ^ (40 * s) := by
    change a <<< (40 * s) = a * 2 ^ (40 * s)
    exact Nat.shiftLeft_eq a (40 * s)
  rw [hsh]
  by_cases hst : s ≤ t
  · simp only [hst, ↓reduceIte, lane40]
    have hpow : 2 ^ (40 * t) = 2 ^ (40 * (t - s)) * 2 ^ (40 * s) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hpow, Nat.mul_div_mul_right _ _ (by positivity)]
  · simp only [hst, ↓reduceIte, lane40]
    have hpow : 2 ^ (40 * s) = (2 ^ (40 * (s - t - 1)) * 2 ^ 40) * 2 ^ (40 * t) := by
      rw [Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    rw [hpow, ← Nat.mul_assoc, ← Nat.mul_assoc,
      Nat.mul_div_cancel _ (by positivity), Nat.mul_mod_left]

private lemma lane40_add_of_no_carry :
    ∀ (t x y : Nat), (∀ s : Nat, lane40 x s + lane40 y s < 2 ^ 40) →
      lane40 (x + y) t = lane40 x t + lane40 y t
  | 0, x, y, h => by
      have h0 := h 0
      simp only [lane40_zero] at h0 ⊢
      have hx := Nat.div_add_mod x (2 ^ 40)
      have hy := Nat.div_add_mod y (2 ^ 40)
      omega
  | t + 1, x, y, h => by
      have h0 := h 0
      simp only [lane40_zero] at h0
      have hx := Nat.div_add_mod x (2 ^ 40)
      have hy := Nat.div_add_mod y (2 ^ 40)
      have hdiv : (x + y) / (2 ^ 40) = x / (2 ^ 40) + y / (2 ^ 40) := by omega
      rw [lane40_succ, lane40_succ, lane40_succ, hdiv]
      exact lane40_add_of_no_carry t (x / (2 ^ 40)) (y / (2 ^ 40)) (fun s => by
        rw [← lane40_succ, ← lane40_succ]; exact h (s + 1))

private lemma le_of_all_lane40_le :
    ∀ (y x : Nat), (∀ s : Nat, lane40 y s ≤ lane40 x s) → y ≤ x := by
  intro y
  induction y using Nat.strong_induction_on with
  | h y ih =>
      intro x hle
      by_cases hy : y = 0
      · subst hy; exact Nat.zero_le x
      · have h0 := hle 0
        simp only [lane40_zero] at h0
        have hy_div_lt : y / (2 ^ 40) < y := Nat.div_lt_self (Nat.pos_of_ne_zero hy) (by decide)
        have hdiv_le : y / (2 ^ 40) ≤ x / (2 ^ 40) :=
          ih (y / (2 ^ 40)) hy_div_lt (x / (2 ^ 40)) (fun s => by
            rw [← lane40_succ, ← lane40_succ]; exact hle (s + 1))
        have hx := Nat.div_add_mod x (2 ^ 40)
        have hy_dm := Nat.div_add_mod y (2 ^ 40)
        omega

private lemma lane40_sub_of_no_borrow :
    ∀ (t x y : Nat), (∀ s : Nat, lane40 y s ≤ lane40 x s) →
      lane40 (x - y) t = lane40 x t - lane40 y t
  | 0, x, y, h => by
      have hxy : y ≤ x := le_of_all_lane40_le y x h
      have h0 := h 0
      simp only [lane40_zero] at h0 ⊢
      have hx := Nat.div_add_mod x (2 ^ 40)
      have hy := Nat.div_add_mod y (2 ^ 40)
      have hdiv_le : y / (2 ^ 40) ≤ x / (2 ^ 40) := Nat.div_le_div_right hxy
      omega
  | t + 1, x, y, h => by
      have hxy : y ≤ x := le_of_all_lane40_le y x h
      have h0 := h 0
      simp only [lane40_zero] at h0
      have hx := Nat.div_add_mod x (2 ^ 40)
      have hy := Nat.div_add_mod y (2 ^ 40)
      have hdiv_le : y / (2 ^ 40) ≤ x / (2 ^ 40) := Nat.div_le_div_right hxy
      have hdiv : (x - y) / (2 ^ 40) = x / (2 ^ 40) - y / (2 ^ 40) := by omega
      rw [lane40_succ, lane40_succ, lane40_succ, hdiv]
      exact lane40_sub_of_no_borrow t (x / (2 ^ 40)) (y / (2 ^ 40)) (fun s => by
        rw [← lane40_succ, ← lane40_succ]; exact h (s + 1))

/-! #### Certified `1024`-Lane Constant SWAR Vectors -/

private def checkAllLanesEq : Nat → Nat → (Nat → Nat) → Nat → Bool
  | 0, _, _, cur => Nat.beq cur 0
  | rem + 1, base, f, cur =>
      Bool.and (Nat.beq (Nat.land cur 0xFFFFFFFFFF) (f base))
        (checkAllLanesEq rem (base + 1) f (Nat.shiftRight cur 40))

private lemma checkAllLanesEq_sound :
    ∀ (rem base : Nat) (f : Nat → Nat) (cur : Nat),
      checkAllLanesEq rem base f cur = true →
      (∀ i < rem, lane40 cur i = f (base + i)) ∧
        (∀ i, rem ≤ i → lane40 cur i = 0)
  | 0, _, _, cur, h => by
      unfold checkAllLanesEq at h
      have hcur : cur = 0 := Nat.beq_eq.mp h
      subst hcur
      exact ⟨fun _ hi => False.elim (Nat.not_lt_zero _ hi), fun i _ => lane40_of_zero i⟩
  | rem + 1, base, f, cur, h => by
      unfold checkAllLanesEq at h
      simp only [Bool.and_eq_true, Nat.beq_eq] at h
      have hland : Nat.land cur 0xFFFFFFFFFF = lane40 cur 0 := by
        rw [lane40_zero]
        exact Nat.and_two_pow_sub_one_eq_mod cur 40
      have hsh : Nat.shiftRight cur 40 = cur / (2 ^ 40) :=
        Nat.shiftRight_eq_div_pow cur 40
      rw [hland] at h
      rw [hsh] at h
      obtain ⟨ih_lt, ih_ge⟩ := checkAllLanesEq_sound rem (base + 1) f (cur / (2 ^ 40)) h.2
      refine ⟨?_, ?_⟩
      · intro i hi
        cases i with
        | zero => simpa using h.1
        | succ j =>
            rw [lane40_succ, ih_lt j (by omega)]
            congr 1; omega
      · intro i hi
        cases i with
        | zero => omega
        | succ j =>
            rw [lane40_succ]
            exact ih_ge j (by omega)

private lemma zeroVecSwar_lanes_ok :
    checkAllLanesEq 1024 0 (fun _ => 2 ^ 38) zeroVecSwar = true := by decide +kernel

private lemma lane40_zeroVecSwar_lt {t : Nat} (ht : t < 1024) :
    lane40 zeroVecSwar t = 2 ^ 38 :=
  (checkAllLanesEq_sound 1024 0 _ zeroVecSwar zeroVecSwar_lanes_ok).1 t ht

private lemma lane40_zeroVecSwar_ge {t : Nat} (ht : 1024 ≤ t) :
    lane40 zeroVecSwar t = 0 :=
  (checkAllLanesEq_sound 1024 0 _ zeroVecSwar zeroVecSwar_lanes_ok).2 t ht

private lemma deltaVecSwar_lanes_ok :
    checkAllLanesEq 1024 0 (fun _ => 2 ^ 38 - 1 - 146680780) (deltaVecSwar 146680780) = true := by
  decide +kernel

private lemma lane40_deltaVecSwar_lt {t : Nat} (ht : t < 1024) :
    lane40 (deltaVecSwar 146680780) t = 2 ^ 38 - 1 - 146680780 :=
  (checkAllLanesEq_sound 1024 0 _ _ deltaVecSwar_lanes_ok).1 t ht

private lemma lane40_deltaVecSwar_ge {t : Nat} (ht : 1024 ≤ t) :
    lane40 (deltaVecSwar 146680780) t = 0 :=
  (checkAllLanesEq_sound 1024 0 _ _ deltaVecSwar_lanes_ok).2 t ht

private lemma stepMaskSwar_lanes_ok :
    (List.range 10).all (fun k =>
      checkAllLanesEq 1024 0 (fun t => if t.testBit k then 0 else 2 ^ 40 - 1)
        (stepMaskSwar k)) = true := by
  decide +kernel

private lemma lane40_stepMaskSwar_lt {k t : Nat} (hk : k < 10) (ht : t < 1024) :
    lane40 (stepMaskSwar k) t = if t.testBit k then 0 else 2 ^ 40 - 1 := by
  have hk_ok := List.all_eq_true.mp stepMaskSwar_lanes_ok k (List.mem_range.mpr hk)
  simpa using (checkAllLanesEq_sound 1024 0 _ _ hk_ok).1 t ht

private lemma tailBitOneHiMask_lanes_ok :
    (List.range 10).all (fun b =>
      checkAllLanesEq 1024 0 (fun t => if t.testBit b then 2 ^ 39 else 0)
        (tailBitOneHiMask hiBitVecSwar b)) = true := by
  decide +kernel

private lemma lane40_tailBitOneHiMask_lt {b t : Nat} (hb : b < 10) (ht : t < 1024) :
    lane40 (tailBitOneHiMask hiBitVecSwar b) t = if t.testBit b then 2 ^ 39 else 0 := by
  have hb_ok := List.all_eq_true.mp tailBitOneHiMask_lanes_ok b (List.mem_range.mpr hb)
  simpa using (checkAllLanesEq_sound 1024 0 _ _ hb_ok).1 t ht

private lemma lane40_tailBitOneHiMask_ge {b t : Nat} (hb : b < 10) (ht : 1024 ≤ t) :
    lane40 (tailBitOneHiMask hiBitVecSwar b) t = 0 := by
  have hb_ok := List.all_eq_true.mp tailBitOneHiMask_lanes_ok b (List.mem_range.mpr hb)
  exact (checkAllLanesEq_sound 1024 0 _ _ hb_ok).2 t ht

private def tailValidPred (t : Nat) : Bool :=
  tailOnlyTris.all fun (a, b, c) => !(t.testBit a && t.testBit b && t.testBit c)

private lemma baseValidTailHiMask_lanes_ok :
    checkAllLanesEq 1024 0 (fun t => if tailValidPred t then 2 ^ 39 else 0)
      (baseValidTailHiMask hiBitVecSwar) = true := by
  decide +kernel

private lemma lane40_baseValidTailHiMask_lt {t : Nat} (ht : t < 1024) :
    lane40 (baseValidTailHiMask hiBitVecSwar) t =
      if tailValidPred t then 2 ^ 39 else 0 := by
  simpa using (checkAllLanesEq_sound 1024 0 _ _ baseValidTailHiMask_lanes_ok).1 t ht

private lemma lane40_baseValidTailHiMask_ge {t : Nat} (ht : 1024 ≤ t) :
    lane40 (baseValidTailHiMask hiBitVecSwar) t = 0 :=
  (checkAllLanesEq_sound 1024 0 _ _ baseValidTailHiMask_lanes_ok).2 t ht

/-! #### `SwarCoeffVec` & `SwarTreeValid` Representation Soundness -/

def SwarCoeffVec (A : Nat) (c : Nat → ℤ) (w : Nat) : Prop :=
  (∑ s ∈ Finset.range 1024, |c s|) ≤ (A : ℤ) ∧
  (∀ t < 1024, (lane40 w t : ℤ) = (2 ^ 38 : ℤ) + c t) ∧
  (∀ t, 1024 ≤ t → lane40 w t = 0)

private lemma swarCoeffVec_abs_le {A : Nat} {c : Nat → ℤ} {w : Nat}
    (hw : SwarCoeffVec A c w) {t : Nat} (ht : t < 1024) :
    |c t| ≤ (A : ℤ) :=
  le_trans (Finset.single_le_sum (fun s _ => abs_nonneg (c s)) (Finset.mem_range.mpr ht)) hw.1

private lemma swarCoeffVec_subset_abs_le {A : Nat} {c : Nat → ℤ} (P : Nat → Bool)
    (hsum : (∑ s ∈ Finset.range 1024, |c s|) ≤ (A : ℤ)) :
    |(∑ s ∈ Finset.range 1024, if P s then c s else 0)| ≤ (A : ℤ) := by
  calc |(∑ s ∈ Finset.range 1024, if P s then c s else 0)|
      ≤ ∑ s ∈ Finset.range 1024, |if P s then c s else 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s ∈ Finset.range 1024, |c s| := by
        refine Finset.sum_le_sum fun s _ => ?_
        cases P s <;> simp
    _ ≤ (A : ℤ) := hsum

private lemma swarCoeffVec_mono {A A' : Nat} {c : Nat → ℤ} {w : Nat}
    (h : SwarCoeffVec A c w) (hle : A ≤ A') : SwarCoeffVec A' c w :=
  ⟨le_trans h.1 (by exact_mod_cast hle), h.2.1, h.2.2⟩

private lemma swarCoeffVec_add {A1 A2 : Nat} {c1 c2 : Nat → ℤ} {w1 w2 : Nat}
    (h1 : SwarCoeffVec A1 c1 w1) (h2 : SwarCoeffVec A2 c2 w2)
    (hbound : A1 + A2 ≤ 2 ^ 36) :
    SwarCoeffVec (A1 + A2) (fun s => c1 s + c2 s)
      (Nat.sub (Nat.add w1 w2) zeroVecSwar) := by
  have hno_carry : ∀ t : Nat, lane40 w1 t + lane40 w2 t < 2 ^ 40 := by
    intro t
    by_cases ht : t < 1024
    · have hc1 := swarCoeffVec_abs_le h1 ht
      have hc2 := swarCoeffVec_abs_le h2 ht
      have hl1 := h1.2.1 t ht
      have hl2 := h2.2.1 t ht
      rw [abs_le] at hc1 hc2
      omega
    · rw [h1.2.2 t (by omega), h2.2.2 t (by omega)]
      decide
  have hno_borrow : ∀ t : Nat, lane40 zeroVecSwar t ≤ lane40 (w1 + w2) t := by
    intro t
    rw [lane40_add_of_no_carry t w1 w2 hno_carry]
    by_cases ht : t < 1024
    · rw [lane40_zeroVecSwar_lt ht]
      have hc1 := swarCoeffVec_abs_le h1 ht
      have hc2 := swarCoeffVec_abs_le h2 ht
      have hl1 := h1.2.1 t ht
      have hl2 := h2.2.1 t ht
      rw [abs_le] at hc1 hc2
      omega
    · rw [lane40_zeroVecSwar_ge (by omega)]
      exact Nat.zero_le _
  refine ⟨?_, ?_, ?_⟩
  · calc (∑ s ∈ Finset.range 1024, |c1 s + c2 s|)
        ≤ ∑ s ∈ Finset.range 1024, (|c1 s| + |c2 s|) :=
          Finset.sum_le_sum fun s _ => abs_add_le (c1 s) (c2 s)
      _ = (∑ s ∈ Finset.range 1024, |c1 s|) + (∑ s ∈ Finset.range 1024, |c2 s|) :=
          Finset.sum_add_distrib
      _ ≤ (A1 : ℤ) + (A2 : ℤ) := add_le_add h1.1 h2.1
      _ = ((A1 + A2 : Nat) : ℤ) := by push_cast; ring
  · intro t ht
    simp only [nat_add_eq, nat_sub_eq]
    rw [lane40_sub_of_no_borrow t (w1 + w2) zeroVecSwar hno_borrow,
      lane40_add_of_no_carry t w1 w2 hno_carry, lane40_zeroVecSwar_lt ht]
    have hl1 := h1.2.1 t ht
    have hl2 := h2.2.1 t ht
    have hc1 := swarCoeffVec_abs_le h1 ht
    have hc2 := swarCoeffVec_abs_le h2 ht
    rw [abs_le] at hc1 hc2
    omega
  · intro t ht
    simp only [nat_add_eq, nat_sub_eq]
    rw [lane40_sub_of_no_borrow t (w1 + w2) zeroVecSwar hno_borrow,
      lane40_add_of_no_carry t w1 w2 hno_carry,
      h1.2.2 t ht, h2.2.2 t ht, lane40_zeroVecSwar_ge ht]

private lemma lane40_single_shift {mag idx : Nat} (hmag : mag < 2 ^ 40) (t : Nat) :
    lane40 (Nat.shiftLeft mag (40 * idx)) t = if t = idx then mag else 0 := by
  rw [lane40_shiftLeft_mul40]
  by_cases hti : t = idx
  · subst hti
    rw [ite_pos (Nat.le_refl _), ite_pos rfl, Nat.sub_self, lane40_zero]
    exact Nat.mod_eq_of_lt hmag
  · by_cases hle : idx ≤ t
    · have hdiv : mag / (2 ^ (40 * (t - idx))) = 0 := by
        apply Nat.div_eq_of_lt
        calc mag < 2 ^ 40 := hmag
          _ = 2 ^ (40 * 1) := by ring
          _ ≤ 2 ^ (40 * (t - idx)) :=
            Nat.pow_le_pow_right (by decide) (by omega)
      rw [ite_pos hle, ite_neg hti]
      simp [lane40, hdiv]
    · rw [ite_neg hle, ite_neg hti]

private lemma finset_sum_update_at_zero {f g : Nat → ℤ} {idx : Nat}
    (hidx : idx < 1024) (h0 : f idx = 0)
    (heq : ∀ s < 1024, s ≠ idx → g s = f s) :
    (∑ s ∈ Finset.range 1024, g s) = (∑ s ∈ Finset.range 1024, f s) + g idx := by
  have hmem : idx ∈ Finset.range 1024 := Finset.mem_range.mpr hidx
  rw [← Finset.add_sum_erase _ g hmem, ← Finset.add_sum_erase _ f hmem, h0, zero_add]
  have her : ∑ x ∈ (Finset.range 1024).erase idx, g x =
      ∑ x ∈ (Finset.range 1024).erase idx, f x := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hne : x ≠ idx := (Finset.mem_erase.mp hx).1
    have hlt : x < 1024 := Finset.mem_range.mp (Finset.mem_erase.mp hx).2
    exact heq x hlt hne
  rw [her, add_comm]

private lemma unpackBucketSwar_spec (m : Fin 23 → Bool) :
    ∀ (k blob minTail cntAcc absAcc cntOut absOut pAcc nAcc posV negV : Nat),
      minTail ≤ 1024 →
      (∀ t, minTail ≤ t → lane40 pAcc t = 0 ∧ lane40 nAcc t = 0) →
      (∀ t < minTail, lane40 pAcc t < 2 ^ 29 ∧ lane40 nAcc t < 2 ^ 29) →
      (∑ s ∈ Finset.range 1024, |(lane40 pAcc s : ℤ) - (lane40 nAcc s : ℤ)|) ≤ (absAcc : ℤ) →
      checkBucketWordsWF k blob minTail cntAcc absAcc = Option.some (cntOut, absOut) →
      unpackBucketSwar k blob pAcc nAcc = (posV, negV) →
      (∀ t, 1024 ≤ t → lane40 posV t = 0 ∧ lane40 negV t = 0) ∧
      (∀ t < 1024, lane40 posV t < 2 ^ 29 ∧ lane40 negV t < 2 ^ 29) ∧
      (∑ s ∈ Finset.range 1024, |(lane40 posV s : ℤ) - (lane40 negV s : ℤ)|) ≤ (absOut : ℤ) ∧
      (∑ s ∈ Finset.range 1024,
        if maskBitsAll m 10 13 s then (lane40 posV s : ℤ) - (lane40 negV s : ℤ) else 0) =
        (∑ s ∈ Finset.range 1024,
          if maskBitsAll m 10 13 s then (lane40 pAcc s : ℤ) - (lane40 nAcc s : ℤ) else 0) +
        evalBucketWords m k blob
  | 0, _, minTail, _, absAcc, _, absOut, pAcc, nAcc, posV, negV, hmt_le, hzero, hlt, hsum, hwf, hunp => by
      simp only [checkBucketWordsWF, Option.some.injEq, Prod.mk.injEq] at hwf
      obtain ⟨_, rfl⟩ := hwf
      unfold unpackBucketSwar at hunp
      injection hunp with hp_eq hn_eq
      subst hp_eq; subst hn_eq
      refine ⟨?_, ?_, hsum, by simp [evalBucketWords]⟩
      · intro t ht
        exact hzero t (by omega)
      · intro t ht
        by_cases hmt : minTail ≤ t
        · rw [(hzero t hmt).1, (hzero t hmt).2]; exact ⟨by decide, by decide⟩
        · exact hlt t (by omega)
  | k + 1, blob, minTail, cntAcc, absAcc, cntOut, absOut, pAcc, nAcc, posV, negV,
      _, hzero, hlt, hsum, hwf, hunp => by
      unfold checkBucketWordsWF at hwf
      dsimp only at hwf
      unfold unpackBucketSwar at hunp
      dsimp only at hunp
      unfold evalBucketWords
      dsimp only
      split_ifs at hwf with hcond
      simp only [Bool.and_eq_true, Nat.ble_eq] at hcond
      obtain ⟨hmin_le, htail_le, _, hmag_le⟩ := hcond
      set w := Nat.land blob lowWordMask
      set rest := Nat.shiftRight blob 64
      set tailIdx := Nat.land w 1023
      set mag := Nat.land (Nat.shiftRight w 11) 0x1FFFFFFF
      have htail_lt : tailIdx < 1024 := by omega
      have hmag_29 : mag < 2 ^ 29 := by omega
      have hmag_40 : mag < 2 ^ 40 := by omega
      have hmag_abs : |(mag : ℤ)| = (mag : ℤ) := abs_of_nonneg (Nat.cast_nonneg mag)
      set sh := Nat.shiftLeft mag (Nat.mul 40 tailIdx)
      have hsh_lane : ∀ t, lane40 sh t = if t = tailIdx then mag else 0 := by
        dsimp only [sh]; rw [nat_mul_eq]; exact lane40_single_shift hmag_40
      have hzero_at := hzero tailIdx hmin_le
      revert hunp
      cases Nat.beq (Nat.land (Nat.shiftRight w 10) 1) 1
      · simp only [Bool.false_eq_true, ↓reduceIte, nat_add_eq]
        intro hunp
        have hnc : ∀ t : Nat, lane40 pAcc t + lane40 sh t < 2 ^ 40 := by
          intro t
          rw [hsh_lane t]
          by_cases ht : t = tailIdx
          · subst ht; rw [ite_pos rfl, hzero_at.1]; omega
          · rw [ite_neg ht, add_zero]; exact lane40_lt pAcc t
        have hp_lane : ∀ t : Nat, lane40 (pAcc + sh) t =
            if t = tailIdx then mag else lane40 pAcc t := by
          intro t
          rw [lane40_add_of_no_carry t pAcc sh hnc, hsh_lane t]
          by_cases ht : t = tailIdx
          · subst ht; rw [hzero_at.1, ite_pos rfl, zero_add]
          · rw [ite_neg ht, ite_neg ht, add_zero]
        have hzero' : ∀ t, Nat.succ tailIdx ≤ t → lane40 (pAcc + sh) t = 0 ∧ lane40 nAcc t = 0 := by
          intro t ht
          have hne : t ≠ tailIdx := by omega
          rw [hp_lane t, ite_neg hne]
          exact hzero t (by omega)
        have hlt' : ∀ t < Nat.succ tailIdx, lane40 (pAcc + sh) t < 2 ^ 29 ∧ lane40 nAcc t < 2 ^ 29 := by
          intro t ht
          rw [hp_lane t]
          by_cases hte : t = tailIdx
          · subst hte; rw [ite_pos rfl, hzero_at.2]; exact ⟨hmag_29, by decide⟩
          · rw [ite_neg hte]
            by_cases hmt : minTail ≤ t
            · rw [(hzero t hmt).1, (hzero t hmt).2]; exact ⟨by decide, by decide⟩
            · exact hlt t (by omega)
        have hsum' : (∑ s ∈ Finset.range 1024,
            |(lane40 (pAcc + sh) s : ℤ) - (lane40 nAcc s : ℤ)|) ≤ (Nat.add absAcc mag : ℤ) := by
          rw [finset_sum_update_at_zero (f := fun s => |(lane40 pAcc s : ℤ) - (lane40 nAcc s : ℤ)|)
            htail_lt (by rw [hzero_at.1, hzero_at.2]; simp)
            (fun s _ hne => by rw [hp_lane s, ite_neg hne])]
          rw [hp_lane tailIdx, ite_pos rfl, hzero_at.2]
          simp only [Nat.cast_zero, sub_zero, nat_add_eq, Nat.cast_add, hmag_abs]
          linarith
        obtain ⟨hz_out, hlt_out, hsum_out, hev_out⟩ := unpackBucketSwar_spec m k rest
          (Nat.succ tailIdx) (Nat.succ cntAcc) (Nat.add absAcc mag) cntOut absOut
          (pAcc + sh) nAcc posV negV (by omega) hzero' hlt' hsum' hwf hunp
        refine ⟨hz_out, hlt_out, hsum_out, ?_⟩
        rw [hev_out,
          finset_sum_update_at_zero
            (f := fun s => if maskBitsAll m 10 13 s then (lane40 pAcc s : ℤ) - (lane40 nAcc s : ℤ) else 0)
            htail_lt (by rw [hzero_at.1, hzero_at.2]; simp)
            (fun s _ hne => by rw [hp_lane s, ite_neg hne])]
        rw [hp_lane tailIdx, ite_pos rfl, hzero_at.2, sToInt_sOfSignMag_false]
        push_cast
        split_ifs <;> ring
      · simp only [↓reduceIte, nat_add_eq]
        intro hunp
        have hnc : ∀ t : Nat, lane40 nAcc t + lane40 sh t < 2 ^ 40 := by
          intro t
          rw [hsh_lane t]
          by_cases ht : t = tailIdx
          · subst ht; rw [ite_pos rfl, hzero_at.2]; omega
          · rw [ite_neg ht, add_zero]; exact lane40_lt nAcc t
        have hn_lane : ∀ t : Nat, lane40 (nAcc + sh) t =
            if t = tailIdx then mag else lane40 nAcc t := by
          intro t
          rw [lane40_add_of_no_carry t nAcc sh hnc, hsh_lane t]
          by_cases ht : t = tailIdx
          · subst ht; rw [hzero_at.2, ite_pos rfl, zero_add]
          · rw [ite_neg ht, ite_neg ht, add_zero]
        have hzero' : ∀ t, Nat.succ tailIdx ≤ t → lane40 pAcc t = 0 ∧ lane40 (nAcc + sh) t = 0 := by
          intro t ht
          have hne : t ≠ tailIdx := by omega
          rw [hn_lane t, ite_neg hne]
          exact hzero t (by omega)
        have hlt' : ∀ t < Nat.succ tailIdx, lane40 pAcc t < 2 ^ 29 ∧ lane40 (nAcc + sh) t < 2 ^ 29 := by
          intro t ht
          rw [hn_lane t]
          by_cases hte : t = tailIdx
          · subst hte; rw [ite_pos rfl, hzero_at.1]; exact ⟨by decide, hmag_29⟩
          · rw [ite_neg hte]
            by_cases hmt : minTail ≤ t
            · rw [(hzero t hmt).1, (hzero t hmt).2]; exact ⟨by decide, by decide⟩
            · exact hlt t (by omega)
        have hsum' : (∑ s ∈ Finset.range 1024,
            |(lane40 pAcc s : ℤ) - (lane40 (nAcc + sh) s : ℤ)|) ≤ (Nat.add absAcc mag : ℤ) := by
          rw [finset_sum_update_at_zero (f := fun s => |(lane40 pAcc s : ℤ) - (lane40 nAcc s : ℤ)|)
            htail_lt (by rw [hzero_at.1, hzero_at.2]; simp)
            (fun s _ hne => by rw [hn_lane s, ite_neg hne])]
          rw [hn_lane tailIdx, ite_pos rfl, hzero_at.1]
          simp only [Nat.cast_zero, zero_sub, abs_neg, nat_add_eq, Nat.cast_add, hmag_abs]
          linarith
        obtain ⟨hz_out, hlt_out, hsum_out, hev_out⟩ := unpackBucketSwar_spec m k rest
          (Nat.succ tailIdx) (Nat.succ cntAcc) (Nat.add absAcc mag) cntOut absOut
          pAcc (nAcc + sh) posV negV (by omega) hzero' hlt' hsum' hwf hunp
        refine ⟨hz_out, hlt_out, hsum_out, ?_⟩
        rw [hev_out,
          finset_sum_update_at_zero
            (f := fun s => if maskBitsAll m 10 13 s then (lane40 pAcc s : ℤ) - (lane40 nAcc s : ℤ) else 0)
            htail_lt (by rw [hzero_at.1, hzero_at.2]; simp)
            (fun s _ hne => by rw [hn_lane s, ite_neg hne])]
        rw [hn_lane tailIdx, ite_pos rfl, hzero_at.1, sToInt_sOfSignMag_true]
        push_cast
        split_ifs <;> ring

def SwarTreeValid (m : Fin 23 → Bool) : Nat → Nat → Nat → ℤ → SwarVecTree → Prop
  | 0, _, _, val, .zero => val = 0
  | 0, _, A, val, .leaf w =>
      ∃ c : Nat → ℤ, SwarCoeffVec A c w ∧
        val = ∑ s ∈ Finset.range 1024, if maskBitsAll m 10 13 s then c s else 0
  | 0, _, _, _, .branch _ _ => False
  | _ + 1, _, _, val, .zero => val = 0
  | _ + 1, _, _, _, .leaf _ => False
  | d + 1, v, A, val, .branch l r =>
      ∃ aL aR valL valR, aL + aR ≤ A ∧
        SwarTreeValid m d (v + 1) aL valL l ∧
        SwarTreeValid m d (v + 1) aR valR r ∧
        val = valL + (if hv : v < 23 then if m ⟨v, hv⟩ then valR else 0 else 0)

private lemma swarTreeValid_zero (m : Fin 23 → Bool) (d v A : Nat) :
    SwarTreeValid m d v A 0 .zero := by
  cases d <;> rfl

private lemma swarTreeValid_mono (m : Fin 23 → Bool) :
    ∀ (d v : Nat) {A A' : Nat} {val : ℤ} {st : SwarVecTree},
      A ≤ A' → SwarTreeValid m d v A val st → SwarTreeValid m d v A' val st
  | 0, _, _, _, _, .zero, _, h => h
  | 0, _, _, _, _, .leaf _, hle, ⟨c, hc, hval⟩ => ⟨c, swarCoeffVec_mono hc hle, hval⟩
  | 0, _, _, _, _, .branch _ _, _, h => False.elim h
  | _ + 1, _, _, _, _, .zero, _, h => h
  | _ + 1, _, _, _, _, .leaf _, _, h => False.elim h
  | _ + 1, _, _, _, _, .branch _ _, hle, ⟨aL, aR, valL, valR, hab, hL, hR, hval⟩ =>
      ⟨aL, aR, valL, valR, le_trans hab hle, hL, hR, hval⟩

private lemma toSwarVecTree_valid (m : Fin 23 → Bool) :
    ∀ (d v : Nat) (pt : PolyBucketTree) {cnt A : Nat},
      checkPolyTreeWF d pt = Option.some (cnt, A) →
      SwarTreeValid m d v A (evalPolyTree m d v pt) (toSwarVecTree zeroVecSwar pt)
  | d, v, .zero, _, A, _ => by
      have hev : evalPolyTree m d v .zero = 0 := by cases d <;> rfl
      rw [hev]
      exact swarTreeValid_zero m d v A
  | 0, _, .leaf cntB blob, cnt, A, hwf => by
      unfold checkPolyTreeWF at hwf
      unfold toSwarVecTree evalPolyTree
      rcases hunp : unpackBucketSwar cntB blob 0 0 with ⟨posV, negV⟩
      obtain ⟨hz_ge, hlt_29, hsum_abs, hev_sum⟩ :=
        unpackBucketSwar_spec m cntB blob 0 0 0 cnt A 0 0 posV negV
          (by decide)
          (fun t _ => ⟨lane40_of_zero t, lane40_of_zero t⟩)
          (fun _ ht => False.elim (Nat.not_lt_zero _ ht))
          (by simp [lane40_of_zero])
          hwf hunp
      simp only [lane40_of_zero, Nat.cast_zero, sub_self, ite_self,
        Finset.sum_const_zero, zero_add] at hev_sum
      have hnc : ∀ t : Nat, lane40 zeroVecSwar t + lane40 posV t < 2 ^ 40 := by
        intro t
        by_cases ht : t < 1024
        · rw [lane40_zeroVecSwar_lt ht]; have := (hlt_29 t ht).1; omega
        · rw [lane40_zeroVecSwar_ge (by omega), (hz_ge t (by omega)).1]; decide
      have hnb : ∀ t : Nat, lane40 negV t ≤ lane40 (zeroVecSwar + posV) t := by
        intro t
        rw [lane40_add_of_no_carry t zeroVecSwar posV hnc]
        by_cases ht : t < 1024
        · rw [lane40_zeroVecSwar_lt ht]; have := (hlt_29 t ht).2; omega
        · rw [(hz_ge t (by omega)).2]; exact Nat.zero_le _
      refine ⟨fun s => (lane40 posV s : ℤ) - (lane40 negV s : ℤ), ⟨hsum_abs, ?_, ?_⟩, hev_sum.symm⟩
      · intro t ht
        simp only [nat_add_eq, nat_sub_eq]
        rw [lane40_sub_of_no_borrow t (zeroVecSwar + posV) negV hnb,
          lane40_add_of_no_carry t zeroVecSwar posV hnc, lane40_zeroVecSwar_lt ht]
        have hp := (hlt_29 t ht).1
        have hn := (hlt_29 t ht).2
        omega
      · intro t ht
        simp only [nat_add_eq, nat_sub_eq]
        rw [lane40_sub_of_no_borrow t (zeroVecSwar + posV) negV hnb,
          lane40_add_of_no_carry t zeroVecSwar posV hnc,
          lane40_zeroVecSwar_ge ht, (hz_ge t ht).1, (hz_ge t ht).2]
  | 0, _, .branch _ _, _, _, hwf => by simp [checkPolyTreeWF] at hwf
  | _ + 1, _, .leaf _ _, _, _, hwf => by simp [checkPolyTreeWF] at hwf
  | d + 1, v, .branch l r, _, _, hwf => by
      unfold checkPolyTreeWF at hwf
      revert hwf
      cases hl : checkPolyTreeWF d l with
      | none => intro h; cases h
      | some pL =>
          rcases pL with ⟨cL, aL⟩
          cases hr : checkPolyTreeWF d r with
          | none => intro h; cases h
          | some pR =>
              rcases pR with ⟨cR, aR⟩
              intro h
              simp only [Option.some.injEq, Prod.mk.injEq, nat_add_eq] at h
              unfold toSwarVecTree evalPolyTree SwarTreeValid
              exact ⟨aL, aR, evalPolyTree m d (v + 1) l, evalPolyTree m d (v + 1) r,
                by omega, toSwarVecTree_valid m d (v + 1) l hl,
                toSwarVecTree_valid m d (v + 1) r hr, rfl⟩

private lemma addSwarVecTree_valid (m : Fin 23 → Bool) :
    ∀ (d v : Nat) {a1 a2 : Nat} {val1 val2 : ℤ} {st1 st2 : SwarVecTree},
      a1 + a2 ≤ 2 ^ 36 →
      SwarTreeValid m d v a1 val1 st1 →
      SwarTreeValid m d v a2 val2 st2 →
      SwarTreeValid m d v (a1 + a2) (val1 + val2) (addSwarVecTree zeroVecSwar st1 st2)
  | 0, v, _, _, val1, val2, st1, st2, hbound, h1, h2 => by
      cases st1 with
      | zero =>
          cases st2 with
          | zero =>
              change val1 = 0 at h1; change val2 = 0 at h2
              subst h1; subst h2; simp [addSwarVecTree, SwarTreeValid]
          | leaf _ =>
              change val1 = 0 at h1; subst h1; rw [zero_add]
              exact swarTreeValid_mono m 0 v (by omega) h2
          | branch _ _ => exact False.elim h2
      | leaf _ =>
          cases st2 with
          | zero =>
              change val2 = 0 at h2; subst h2; rw [add_zero]
              exact swarTreeValid_mono m 0 v (by omega) h1
          | leaf _ =>
              rcases h1 with ⟨c1, hc1, hval1⟩
              rcases h2 with ⟨c2, hc2, hval2⟩
              refine ⟨fun s => c1 s + c2 s, swarCoeffVec_add hc1 hc2 hbound, ?_⟩
              rw [hval1, hval2, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun s _ => ?_
              cases maskBitsAll m 10 13 s <;> simp
          | branch _ _ => exact False.elim h2
      | branch _ _ => exact False.elim h1
  | d + 1, v, _, _, val1, val2, st1, st2, _, h1, h2 => by
      cases st1 with
      | zero =>
          cases st2 with
          | zero =>
              change val1 = 0 at h1; change val2 = 0 at h2
              subst h1; subst h2; simp [addSwarVecTree, SwarTreeValid]
          | leaf _ => exact False.elim h2
          | branch _ _ =>
              change val1 = 0 at h1; subst h1; rw [zero_add]
              exact swarTreeValid_mono m (d + 1) v (by omega) h2
      | leaf _ => exact False.elim h1
      | branch _ _ =>
          cases st2 with
          | zero =>
              change val2 = 0 at h2; subst h2; rw [add_zero]
              exact swarTreeValid_mono m (d + 1) v (by omega) h1
          | leaf _ => exact False.elim h2
          | branch _ _ =>
              rcases h1 with ⟨aL1, aR1, vL1, vR1, hab1, hL1, hR1, hv1⟩
              rcases h2 with ⟨aL2, aR2, vL2, vR2, hab2, hL2, hR2, hv2⟩
              refine ⟨aL1 + aL2, aR1 + aR2, vL1 + vL2, vR1 + vR2, by omega,
                addSwarVecTree_valid m d (v + 1) (by omega) hL1 hL2,
                addSwarVecTree_valid m d (v + 1) (by omega) hR1 hR2, ?_⟩
              rw [hv1, hv2]
              split_ifs <;> ring

def prefixMask (m : Fin 23 → Bool) : Nat → Nat → Nat
  | 0, _ => 0
  | d + 1, v =>
      (if hv : v < 23 then if m ⟨v, hv⟩ then 1 else 0 else 0) +
        2 * prefixMask m d (v + 1)

private lemma prefixMask_lt (m : Fin 23 → Bool) :
    ∀ (d v : Nat), prefixMask m d v < 2 ^ d
  | 0, _ => by simp [prefixMask]
  | d + 1, v => by
      unfold prefixMask
      have hih := prefixMask_lt m d (v + 1)
      rw [Nat.pow_succ]
      split_ifs <;> omega

private lemma sliceSwarSubtree_valid (m : Fin 23 → Bool) :
    ∀ (d v : Nat) (_ : v + d = 4) (pt : PolyBucketTree) {cnt A : Nat},
      A ≤ 2 ^ 36 →
      checkPolyTreeWF (d + 9) pt = Option.some (cnt, A) →
      SwarTreeValid m 9 4 A (evalPolyTree m (d + 9) v pt)
        (sliceSwarSubtree zeroVecSwar d (prefixMask m d v) pt)
  | d, v, _, .zero, _, A, _, _ => by
      have hev : evalPolyTree m (d + 9) v .zero = 0 := by cases d <;> rfl
      have hsl : sliceSwarSubtree zeroVecSwar d (prefixMask m d v) .zero = .zero := by
        cases d <;> rfl
      rw [hev, hsl]
      exact swarTreeValid_zero m 9 4 A
  | 0, v, hvd, pt, _, _, _, hwf => by
      have hv4 : v = 4 := by omega
      subst hv4
      cases pt <;> exact toSwarVecTree_valid m 9 4 _ hwf
  | d + 1, _, _, .leaf _ _, _, _, _, hwf => by
      rw [show d + 1 + 9 = (d + 9) + 1 by omega] at hwf
      simp [checkPolyTreeWF] at hwf
  | d + 1, v, hvd, .branch l r, _, A, hA, hwf => by
      have hv_lt : v < 23 := by omega
      rw [show d + 1 + 9 = (d + 9) + 1 by omega] at hwf ⊢
      unfold checkPolyTreeWF at hwf
      revert hwf
      cases hl : checkPolyTreeWF (d + 9) l with
      | none => intro h; cases h
      | some pL =>
          rcases pL with ⟨cL, aL⟩
          cases hr : checkPolyTreeWF (d + 9) r with
          | none => intro h; cases h
          | some pR =>
              rcases pR with ⟨cR, aR⟩
              intro h
              simp only [Option.some.injEq, Prod.mk.injEq, nat_add_eq] at h
              obtain ⟨_, rfl⟩ := h
              unfold sliceSwarSubtree evalPolyTree
              rw [dite_of_true hv_lt]
              set pNext := prefixMask m d (v + 1)
              have hp_eq : prefixMask m (d + 1) v =
                  (if m ⟨v, hv_lt⟩ = true then 1 else 0) + 2 * pNext := by
                change (if hv : v < 23 then if m ⟨v, hv⟩ = true then 1 else 0 else 0) +
                    2 * pNext = _
                rw [dite_of_true hv_lt]
              have hdiv : Nat.div (prefixMask m (d + 1) v) 2 = pNext := by
                rw [hp_eq, nat_div_eq]
                split_ifs <;> omega
              rw [hdiv]
              have hvl := sliceSwarSubtree_valid m d (v + 1) (by omega) l (by omega) hl
              have hvr := sliceSwarSubtree_valid m d (v + 1) (by omega) r (by omega) hr
              by_cases hmv : m ⟨v, hv_lt⟩ = true
              · have hmod : Nat.beq (Nat.mod (prefixMask m (d + 1) v) 2) 0 = false := by
                  rw [hp_eq, ite_pos hmv]
                  apply nat_beq_eq_false_of_ne
                  simp only [nat_mod_eq]; omega
                simp only [hmod, Bool.false_eq_true, ↓reduceIte, hmv]
                exact addSwarVecTree_valid m 9 4 hA hvl hvr
              · have hmod : Nat.beq (Nat.mod (prefixMask m (d + 1) v) 2) 0 = true := by
                  rw [hp_eq, ite_neg hmv]
                  simp only [Nat.beq_eq, nat_mod_eq]; omega
                simp only [hmod, ↓reduceIte, hmv, Bool.false_eq_true, add_zero]
                exact swarTreeValid_mono m 9 4 (by omega) hvl

/-! #### `10`-Step SWAR Fast Zeta Transform Soundness (`runZetaSwar`) -/

def sosMatch (k s t : Nat) : Bool :=
  (List.range 10).all fun b =>
    if b < k then (!s.testBit b || t.testBit b)
    else decide (s.testBit b = t.testBit b)

def sosPartialSum (c : Nat → ℤ) (k t : Nat) : ℤ :=
  ∑ s ∈ Finset.range 1024, if sosMatch k s t then c s else 0

def SwarSosStage (A : Nat) (c : Nat → ℤ) (k : Nat) (w : Nat) : Prop :=
  (∑ s ∈ Finset.range 1024, |c s|) ≤ (A : ℤ) ∧
  (∀ t < 1024, (lane40 w t : ℤ) = (2 ^ 38 : ℤ) + sosPartialSum c k t) ∧
  (∀ t, 1024 ≤ t → lane40 w t = 0)

private lemma testBit_eq_false_of_lt_pow {x n b : Nat} (hx : x < 2 ^ n) (hb : n ≤ b) :
    x.testBit b = false := by
  have hle : 2 ^ n ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb
  have hdiv : x / 2 ^ b = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hx hle)
  have htb : (x / 2 ^ b).testBit 0 = x.testBit b := by
    rw [Nat.testBit_div_two_pow]; congr 1; omega
  rw [← htb, hdiv]
  rfl

private lemma sosMatch_zero_iff {s t : Nat} (hs : s < 1024) (ht : t < 1024) :
    sosMatch 0 s t = true ↔ s = t := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro b
    by_cases hb : b < 10
    · have hb_ok := List.all_eq_true.mp h b (List.mem_range.mpr hb)
      simpa using hb_ok
    · rw [testBit_eq_false_of_lt_pow (n := 10) hs (by omega),
          testBit_eq_false_of_lt_pow (n := 10) ht (by omega)]
  · rintro rfl
    unfold sosMatch
    rw [List.all_eq_true]
    intro b _
    simp

private lemma swarSosStage_zero {A : Nat} {c : Nat → ℤ} {w : Nat}
    (hw : SwarCoeffVec A c w) : SwarSosStage A c 0 w := by
  refine ⟨hw.1, ?_, hw.2.2⟩
  intro t ht
  rw [hw.2.1 t ht]
  suffices h : c t = sosPartialSum c 0 t by rw [h]
  unfold sosPartialSum
  symm
  have ht_mem : t ∈ Finset.range 1024 := Finset.mem_range.mpr ht
  rw [Finset.sum_eq_single_of_mem t ht_mem]
  · rw [ite_pos ((sosMatch_zero_iff ht ht).mpr rfl)]
  · intro s hs hne
    have hs_lt : s < 1024 := Finset.mem_range.mp hs
    have hnot : ¬ (sosMatch 0 s t = true) :=
      fun h => hne ((sosMatch_zero_iff hs_lt ht).mp h)
    exact ite_neg hnot (c s) 0

private def checkSosStepBits : Bool :=
  (List.range 10).all fun k =>
    let pk := 2 ^ k
    (List.range 1024).all fun t =>
      if t.testBit k then
        decide (pk ≤ t ∧ t - pk < 1024) &&
          !(t - pk).testBit k &&
          ((List.range 10).all fun b =>
            decide ((t - pk).testBit b = (if b = k then false else t.testBit b)))
      else
        decide (t + pk < 1024) &&
          (if pk ≤ t then (t - pk).testBit k else true)

private lemma checkSosStepBits_ok : checkSosStepBits = true := by decide +kernel

private lemma sosMatch_succ_of_testBit_false {k s t : Nat}
    (htk : t.testBit k = false) :
    sosMatch (k + 1) s t = sosMatch k s t := by
  unfold sosMatch
  congr 1
  ext b
  by_cases hbk : b = k
  · subst hbk
    rw [ite_pos (Nat.lt_succ_self b), ite_neg (Nat.lt_irrefl b), htk]
    cases s.testBit b <;> rfl
  · by_cases h : b < k
    · have h1 : b < k + 1 := by omega
      rw [ite_pos h1, ite_pos h]
    · have h1 : ¬ (b < k + 1) := by omega
      rw [ite_neg h1, ite_neg h]

private lemma sosPartialSum_succ_of_testBit_true (c : Nat → ℤ) {k t : Nat}
    (hk : k < 10) (htk : t.testBit k = true)
    (hbits : ∀ b < 10, (t - 2 ^ k).testBit b = if b = k then false else t.testBit b) :
    sosPartialSum c (k + 1) t = sosPartialSum c k t + sosPartialSum c k (t - 2 ^ k) := by
  unfold sosPartialSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hsk : s.testBit k = true
  · have hA : sosMatch (k + 1) s t = sosMatch k s t := by
      unfold sosMatch
      congr 1; ext b
      by_cases hbk : b = k
      · subst hbk
        rw [ite_pos (Nat.lt_succ_self b), ite_neg (Nat.lt_irrefl b), htk, hsk]
        rfl
      · by_cases h : b < k
        · have h1 : b < k + 1 := by omega
          rw [ite_pos h1, ite_pos h]
        · have h1 : ¬ (b < k + 1) := by omega
          rw [ite_neg h1, ite_neg h]
    have hB : sosMatch k s (t - 2 ^ k) = false := by
      unfold sosMatch
      apply Bool.eq_false_iff.mpr
      intro hall
      have h_at_k := List.all_eq_true.mp hall k (List.mem_range.mpr hk)
      rw [ite_neg (Nat.lt_irrefl k), hbits k hk, ite_pos rfl, hsk] at h_at_k
      cases h_at_k
    rw [hA, hB]
    simp
  · have hsk_f : s.testBit k = false := Bool.eq_false_iff.mpr hsk
    have hA : sosMatch k s t = false := by
      unfold sosMatch
      apply Bool.eq_false_iff.mpr
      intro hall
      have h_at_k := List.all_eq_true.mp hall k (List.mem_range.mpr hk)
      rw [ite_neg (Nat.lt_irrefl k), htk, hsk_f] at h_at_k
      cases h_at_k
    have hB : sosMatch (k + 1) s t = sosMatch k s (t - 2 ^ k) := by
      unfold sosMatch
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      constructor <;> intro hall b hb <;> {
        have hb_lt : b < 10 := List.mem_range.mp hb
        have h_at := hall b hb
        by_cases hbk : b = k
        · subst hbk
          simp [hbits b hb_lt, hsk_f]
        · have htb_ne : (t - 2 ^ k).testBit b = t.testBit b := by
            rw [hbits b hb_lt, ite_neg hbk]
          by_cases h : b < k
          · have h1 : b < k + 1 := by omega
            simpa [h, h1, htb_ne] using h_at
          · have h1 : ¬ (b < k + 1) := by omega
            simpa [h, h1, htb_ne] using h_at
      }
    rw [hA, hB]
    simp

private lemma land_all_ones_40 {x : Nat} (hx : x < 2 ^ 40) :
    Nat.land x (2 ^ 40 - 1) = x := by
  have h : x &&& (2 ^ 40 - 1) = x % 2 ^ 40 := Nat.and_two_pow_sub_one_eq_mod x 40
  change x &&& (2 ^ 40 - 1) = x
  rw [h, Nat.mod_eq_of_lt hx]

private lemma zetaSwarStep_sound {A : Nat} {c : Nat → ℤ} {k w : Nat}
    (hA : A ≤ 2 ^ 36) (hk : k < 10) (hst : SwarSosStage A c k w) :
    SwarSosStage A c (k + 1) (zetaSwarStep zeroVecSwar w k) := by
  have hbits_all := List.all_eq_true.mp checkSosStepBits_ok k (List.mem_range.mpr hk)
  set m := stepMaskSwar k
  set pk := 2 ^ k
  have hsh_eq : Nat.mul 40 (Nat.shiftLeft 1 k) = 40 * pk := by
    simp only [nat_mul_eq]
    have h1 : Nat.shiftLeft 1 k = 1 * 2 ^ k := Nat.shiftLeft_eq 1 k
    omega
  set wShift := Nat.shiftLeft (Nat.land w m) (Nat.mul 40 (Nat.shiftLeft 1 k))
  set zShift := Nat.shiftLeft (Nat.land zeroVecSwar m) (Nat.mul 40 (Nat.shiftLeft 1 k))
  have h_shifted_lanes : ∀ t : Nat,
      (if t < 1024 then
        if t.testBit k then
          lane40 wShift t = lane40 w (t - pk) ∧ lane40 zShift t = 2 ^ 38
        else
          lane40 wShift t = 0 ∧ lane40 zShift t = 0
      else
        lane40 wShift t = 0 ∧ lane40 zShift t = 0) := by
    intro t
    have hwS : lane40 wShift t =
        if pk ≤ t then Nat.land (lane40 w (t - pk)) (lane40 m (t - pk)) else 0 := by
      change lane40 (Nat.shiftLeft (Nat.land w m) (Nat.mul 40 (Nat.shiftLeft 1 k))) t = _
      rw [hsh_eq, lane40_shiftLeft_mul40]
      split_ifs with hle
      · exact lane40_land w m (t - pk)
      · rfl
    have hzS : lane40 zShift t =
        if pk ≤ t then Nat.land (lane40 zeroVecSwar (t - pk)) (lane40 m (t - pk)) else 0 := by
      change lane40 (Nat.shiftLeft (Nat.land zeroVecSwar m) (Nat.mul 40 (Nat.shiftLeft 1 k))) t = _
      rw [hsh_eq, lane40_shiftLeft_mul40]
      split_ifs with hle
      · exact lane40_land zeroVecSwar m (t - pk)
      · rfl
    by_cases ht : t < 1024
    · rw [ite_pos ht]
      have ht_ok := List.all_eq_true.mp hbits_all t (List.mem_range.mpr ht)
      cases htk : t.testBit k
      · simp only [htk, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at ht_ok ⊢
        by_cases hle : pk ≤ t
        · simp only [hle, ↓reduceIte] at ht_ok hwS hzS
          have hsub_lt : t - pk < 1024 := by omega
          have hm_zero : lane40 m (t - pk) = 0 := by
            rw [lane40_stepMaskSwar_lt hk hsub_lt, ite_pos ht_ok.2]
          rw [hwS, hzS, hm_zero]
          exact ⟨Nat.and_zero _, Nat.and_zero _⟩
        · simp only [hle, ↓reduceIte] at hwS hzS
          exact ⟨hwS, hzS⟩
      · simp only [htk, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ht_ok ⊢
        obtain ⟨⟨⟨hle, hsub_lt⟩, hsub_k⟩, _⟩ := ht_ok
        have hnot_sub : ¬ ((t - pk).testBit k = true) := by rw [hsub_k]; decide
        have hm_ones : lane40 m (t - pk) = 2 ^ 40 - 1 := by
          rw [lane40_stepMaskSwar_lt hk hsub_lt, ite_neg hnot_sub]
        rw [hwS, hzS, ite_pos hle, ite_pos hle, hm_ones,
          land_all_ones_40 (lane40_lt w (t - pk)),
          lane40_zeroVecSwar_lt hsub_lt, land_all_ones_40 (by decide)]
        exact ⟨rfl, rfl⟩
    · rw [ite_neg ht]
      by_cases hle : pk ≤ t
      · by_cases hsub_lt : t - pk < 1024
        · have hs_ok := List.all_eq_true.mp hbits_all (t - pk) (List.mem_range.mpr hsub_lt)
          cases hsk : (t - pk).testBit k
          · simp only [hsk, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
              decide_eq_true_eq] at hs_ok
            omega
          · have hm_zero : lane40 m (t - pk) = 0 := by
              rw [lane40_stepMaskSwar_lt hk hsub_lt, ite_pos hsk]
            rw [hwS, hzS, ite_pos hle, ite_pos hle, hm_zero]
            exact ⟨Nat.and_zero _, Nat.and_zero _⟩
        · rw [hwS, hzS, ite_pos hle, ite_pos hle,
            hst.2.2 (t - pk) (by omega), lane40_zeroVecSwar_ge (by omega)]
          exact ⟨Nat.zero_and _, Nat.zero_and _⟩
      · rw [hwS, hzS, ite_neg hle, ite_neg hle]
        exact ⟨rfl, rfl⟩
  have hnc : ∀ t : Nat, lane40 w t + lane40 wShift t < 2 ^ 40 := by
    intro t
    have hsl := h_shifted_lanes t
    by_cases ht : t < 1024
    · rw [ite_pos ht] at hsl
      have habs_t : |sosPartialSum c k t| ≤ (A : ℤ) :=
        swarCoeffVec_subset_abs_le (fun s => sosMatch k s t) hst.1
      have hwt := hst.2.1 t ht
      rw [abs_le] at habs_t
      cases htk : t.testBit k
      · simp only [htk, Bool.false_eq_true, ↓reduceIte] at hsl
        rw [hsl.1]; omega
      · simp only [htk, ↓reduceIte] at hsl
        have hsub_lt : t - pk < 1024 := by omega
        have habs_s : |sosPartialSum c k (t - pk)| ≤ (A : ℤ) :=
          swarCoeffVec_subset_abs_le (fun s => sosMatch k s (t - pk)) hst.1
        have hws := hst.2.1 (t - pk) hsub_lt
        rw [abs_le] at habs_s
        rw [hsl.1]; omega
    · rw [ite_neg ht] at hsl
      rw [hst.2.2 t (by omega), hsl.1]; decide
  have hnb : ∀ t : Nat, lane40 zShift t ≤ lane40 (w + wShift) t := by
    intro t
    rw [lane40_add_of_no_carry t w wShift hnc]
    have hsl := h_shifted_lanes t
    by_cases ht : t < 1024
    · rw [ite_pos ht] at hsl
      cases htk : t.testBit k
      · simp only [htk, Bool.false_eq_true, ↓reduceIte] at hsl
        rw [hsl.2]; exact Nat.zero_le _
      · simp only [htk, ↓reduceIte] at hsl
        have habs_t : |sosPartialSum c k t| ≤ (A : ℤ) :=
          swarCoeffVec_subset_abs_le (fun s => sosMatch k s t) hst.1
        have hsub_lt : t - pk < 1024 := by omega
        have habs_s : |sosPartialSum c k (t - pk)| ≤ (A : ℤ) :=
          swarCoeffVec_subset_abs_le (fun s => sosMatch k s (t - pk)) hst.1
        have hwt := hst.2.1 t ht
        have hws := hst.2.1 (t - pk) hsub_lt
        rw [abs_le] at habs_t habs_s
        rw [hsl.1, hsl.2]; omega
    · rw [ite_neg ht] at hsl
      rw [hsl.2]; exact Nat.zero_le _
  refine ⟨hst.1, ?_, ?_⟩
  · intro t ht
    unfold zetaSwarStep
    change (lane40 ((w + wShift) - zShift) t : ℤ) = _
    rw [lane40_sub_of_no_borrow t (w + wShift) zShift hnb,
      lane40_add_of_no_carry t w wShift hnc]
    have hsl := h_shifted_lanes t
    rw [ite_pos ht] at hsl
    have hwt := hst.2.1 t ht
    have habs_t : |sosPartialSum c k t| ≤ (A : ℤ) :=
      swarCoeffVec_subset_abs_le (fun s => sosMatch k s t) hst.1
    rw [abs_le] at habs_t
    cases htk : t.testBit k
    · simp only [htk, Bool.false_eq_true, ↓reduceIte] at hsl
      rw [hsl.1, hsl.2]
      have heq_sos : sosPartialSum c (k + 1) t = sosPartialSum c k t := by
        unfold sosPartialSum
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [sosMatch_succ_of_testBit_false htk]
      rw [heq_sos]
      omega
    · simp only [htk, ↓reduceIte] at hsl
      have ht_ok := List.all_eq_true.mp hbits_all t (List.mem_range.mpr ht)
      simp only [htk, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at ht_ok
      have hsub_lt : t - pk < 1024 := ht_ok.1.1.2
      have hws := hst.2.1 (t - pk) hsub_lt
      have habs_s : |sosPartialSum c k (t - pk)| ≤ (A : ℤ) :=
        swarCoeffVec_subset_abs_le (fun s => sosMatch k s (t - pk)) hst.1
      rw [abs_le] at habs_s
      have hbits_fn : ∀ b < 10, (t - pk).testBit b = if b = k then false else t.testBit b := by
        intro b hb
        have hb_eq := List.all_eq_true.mp ht_ok.2 b (List.mem_range.mpr hb)
        exact of_decide_eq_true hb_eq
      rw [hsl.1, hsl.2, sosPartialSum_succ_of_testBit_true c hk htk hbits_fn,
        show (2 ^ k : Nat) = pk from rfl]
      omega
  · intro t ht
    unfold zetaSwarStep
    change lane40 ((w + wShift) - zShift) t = 0
    rw [lane40_sub_of_no_borrow t (w + wShift) zShift hnb,
      lane40_add_of_no_carry t w wShift hnc]
    have hsl := h_shifted_lanes t
    have hnot : ¬ (t < 1024) := by omega
    rw [ite_neg hnot] at hsl
    rw [hst.2.2 t ht, hsl.1, hsl.2]

private lemma runZetaSwar_sound {A : Nat} {c : Nat → ℤ} {w : Nat}
    (hA : A ≤ 2 ^ 36) (hw : SwarCoeffVec A c w) :
    SwarSosStage A c 10 (runZetaSwar zeroVecSwar w) := by
  unfold runZetaSwar
  have s0 := swarSosStage_zero hw
  have s1 := zetaSwarStep_sound hA (by decide) s0
  have s2 := zetaSwarStep_sound hA (by decide) s1
  have s3 := zetaSwarStep_sound hA (by decide) s2
  have s4 := zetaSwarStep_sound hA (by decide) s3
  have s5 := zetaSwarStep_sound hA (by decide) s4
  have s6 := zetaSwarStep_sound hA (by decide) s5
  have s7 := zetaSwarStep_sound hA (by decide) s6
  have s8 := zetaSwarStep_sound hA (by decide) s7
  have s9 := zetaSwarStep_sound hA (by decide) s8
  exact zetaSwarStep_sound hA (by decide) s9

private lemma prefixMask_testBit (m : Fin 23 → Bool) :
    ∀ (d v b : Nat) (hv : v + d ≤ 23) (_ : b < d),
      (prefixMask m d v).testBit b = m ⟨v + b, by omega⟩
  | 0, _, _, _, hb => False.elim (Nat.not_lt_zero _ hb)
  | d + 1, v, 0, hv, _ => by
      have hv_lt : v < 23 := by omega
      unfold prefixMask
      rw [dite_of_true hv_lt, Nat.testBit_zero]
      cases m ⟨v, hv_lt⟩ <;> simp [Nat.add_mul_mod_self_left]
  | d + 1, v, b + 1, hv, hb => by
      have hv_lt : v < 23 := by omega
      unfold prefixMask
      rw [dite_of_true hv_lt, Nat.testBit_succ]
      have hdiv : ((if m ⟨v, hv_lt⟩ = true then 1 else 0) + 2 * prefixMask m d (v + 1)) / 2 =
          prefixMask m d (v + 1) := by
        split_ifs <;> omega
      rw [hdiv, prefixMask_testBit m d (v + 1) b (by omega) (by omega)]
      congr 1; ext; simp only; omega

private lemma maskBitsAll_eq_all_testBit (m : Fin 23 → Bool) :
    ∀ (d v : Nat) (_ : v + d ≤ 23) (s : Nat),
      maskBitsAll m d v s =
        (List.range d).all (fun b => !s.testBit b || (prefixMask m d v).testBit b)
  | 0, _, _, _ => rfl
  | d + 1, v, hv, s => by
      have hv_lt : v < 23 := by omega
      rw [List.range_succ_eq_map, List.all_cons, List.all_map]
      unfold maskBitsAll
      rw [maskBitsAll_eq_all_testBit m d (Nat.succ v) (by omega) (Nat.div s 2)]
      have htail : ((List.range d).all
          ((fun b => !s.testBit b || (prefixMask m (d + 1) v).testBit b) ∘ Nat.succ)) =
          ((List.range d).all fun b =>
            !(Nat.div s 2).testBit b || (prefixMask m d (Nat.succ v)).testBit b) := by
        rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
        constructor <;> intro hall b hb <;> {
          have hb_lt : b < d := List.mem_range.mp hb
          have h_at := hall b hb
          simp only [Function.comp_apply] at h_at ⊢
          have hs_tb : s.testBit (b + 1) = (Nat.div s 2).testBit b := by
            rw [Nat.testBit_succ]; rfl
          have hp_tb : (prefixMask m (d + 1) v).testBit (b + 1) =
              (prefixMask m d (Nat.succ v)).testBit b := by
            rw [prefixMask_testBit m (d + 1) v (b + 1) hv (by omega),
                prefixMask_testBit m d (Nat.succ v) b (by omega) hb_lt]
            congr 1; ext; simp only; omega
          simpa [hs_tb, hp_tb] using h_at
        }
      rw [htail]
      have hs0 : s.testBit 0 = Nat.beq (Nat.mod s 2) 1 := by
        rw [Nat.testBit_zero, nat_mod_eq]
        rcases Nat.mod_two_eq_zero_or_one s with hs_m | hs_m <;> (rw [hs_m]; rfl)
      have hp0 : (prefixMask m (d + 1) v).testBit 0 = m ⟨v, hv_lt⟩ :=
        prefixMask_testBit m (d + 1) v 0 hv (Nat.zero_lt_succ d)
      rw [hs0, hp0]
      cases Nat.beq (Nat.mod s 2) 1
      · simp
      · simp only [dite_of_true hv_lt, Bool.not_true, Bool.false_or]

private lemma sosPartialSum_ten_eq (m : Fin 23 → Bool) (c : Nat → ℤ) :
    sosPartialSum c 10 (prefixMask m 10 13) =
      ∑ s ∈ Finset.range 1024, if maskBitsAll m 10 13 s then c s else 0 := by
  unfold sosPartialSum
  refine Finset.sum_congr rfl fun s _ => ?_
  have heq : sosMatch 10 s (prefixMask m 10 13) = maskBitsAll m 10 13 s := by
    rw [maskBitsAll_eq_all_testBit m 10 13 (by decide) s]
    unfold sosMatch
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    constructor <;> intro hall b hb <;> {
      have hb_lt : b < 10 := List.mem_range.mp hb
      have h_at := hall b hb
      simpa [hb_lt] using h_at
    }
  rw [heq]

/-! #### Forbidden-Triangle Tail Mask & `checkSwarHybrid` Soundness -/

private def checkCoreTrisSpec : Bool :=
  (List.range 13).all fun v =>
    if hv : v < 23 then
      (coreTrisAt v).all fun (a, b) =>
        if ha : a < 23 then
          if hb : b < 23 then
            decide ((⟨v, hv⟩, ⟨a, ha⟩, ⟨b, hb⟩) ∈ coupledSpindleFinTriangles)
          else false
        else false
    else false

private lemma checkCoreTrisSpec_ok : checkCoreTrisSpec = true := by decide +kernel

private def checkTailTrisSpec : Bool :=
  tailOnlyTris.all fun (a, b, c) =>
    if ha : 13 + a < 23 then
      if hb : 13 + b < 23 then
        if hc : 13 + c < 23 then
          decide (a < 10 ∧ b < 10 ∧ c < 10 ∧
            (⟨13 + a, ha⟩, ⟨13 + b, hb⟩, ⟨13 + c, hc⟩) ∈ coupledSpindleFinTriangles)
        else false
      else false
    else false

private lemma checkTailTrisSpec_ok : checkTailTrisSpec = true := by decide +kernel

private def MaskAvoidsSpindle (m : Fin 23 → Bool) : Prop :=
  ∀ t ∈ coupledSpindleFinTriangles, !(m t.1 && m t.2.1 && m t.2.2) = true

private def StateSound13 (m : Fin 23 → Bool)
    (forbidVerts : List Nat) (forbidPairs : List (Nat × Nat)) : Prop :=
  (∀ w ∈ forbidVerts, ∃ hw : w < 23, m ⟨w, hw⟩ = false) ∧
  (∀ p ∈ forbidPairs, ∃ ha : p.1 < 23, ∃ hb : p.2 < 23,
    !(m ⟨p.1, ha⟩ && m ⟨p.2, hb⟩) = true)

private lemma memNatList_eq_true {x : Nat} {xs : List Nat} (h : memNatList x xs = true) :
    x ∈ xs := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
      unfold memNatList at h
      cases hxy : Nat.beq x y
      · simp only [hxy, Bool.false_eq_true, ↓reduceIte] at h
        exact List.mem_cons_of_mem y (ih h)
      · rw [Nat.beq_eq.mp hxy]; exact List.mem_cons_self

private lemma mem_of_mem_filterPairsAfter {v : Nat} {p : Nat × Nat} {xs : List (Nat × Nat)}
    (h : p ∈ filterPairsAfter v xs) : p ∈ xs := by
  induction xs with
  | nil => cases h
  | cons hd tl ih =>
      rcases hd with ⟨a, b⟩
      unfold filterPairsAfter at h
      cases hble : Nat.ble a v
      · simp only [hble, Bool.false_eq_true, ↓reduceIte] at h
        rcases List.mem_cons.mp h with rfl | htl
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih htl)
      · simp only [hble, ↓reduceIte] at h
        exact List.mem_cons_of_mem _ (ih h)

private lemma stateSound13_step_true {m : Fin 23 → Bool} (havoid : MaskAvoidsSpindle m)
    {v : Nat} (hv13 : v < 13) (hmv : m ⟨v, by omega⟩ = true)
    {fv : List Nat} {fp : List (Nat × Nat)} (hst : StateSound13 m fv fp) :
    StateSound13 m (advanceForbidPairs v fp fv)
      (List.append (coreTrisAt v) (filterPairsAfter v fp)) := by
  have hv23 : v < 23 := by omega
  have hfp_clean : ∀ p ∈ filterPairsAfter v fp,
      ∃ ha : p.1 < 23, ∃ hb : p.2 < 23, !(m ⟨p.1, ha⟩ && m ⟨p.2, hb⟩) = true :=
    fun p hp => hst.2 p (mem_of_mem_filterPairsAfter hp)
  refine ⟨?_, ?_⟩
  · have hadv : ∀ (ps : List (Nat × Nat)) (acc : List Nat),
        (∀ p ∈ ps, ∃ ha : p.1 < 23, ∃ hb : p.2 < 23, !(m ⟨p.1, ha⟩ && m ⟨p.2, hb⟩) = true) →
        (∀ w ∈ acc, ∃ hw : w < 23, m ⟨w, hw⟩ = false) →
        ∀ w ∈ advanceForbidPairs v ps acc, ∃ hw : w < 23, m ⟨w, hw⟩ = false := by
      intro ps
      induction ps with
      | nil => intro acc _ hacc; exact hacc
      | cons hd tl ih =>
          rcases hd with ⟨a, b⟩
          intro acc hps hacc
          unfold advanceForbidPairs
          cases hva : Nat.beq v a
          · exact ih acc (fun p hp => hps p (List.mem_cons_of_mem _ hp)) hacc
          · refine ih (b :: acc) (fun p hp => hps p (List.mem_cons_of_mem _ hp)) ?_
            intro w hw_mem
            rcases List.mem_cons.mp hw_mem with rfl | hacc_mem
            · have hva_eq : v = a := Nat.beq_eq.mp hva
              subst hva_eq
              obtain ⟨_, hb, hnot⟩ := hps (v, w) List.mem_cons_self
              exact ⟨hb, by simpa [hmv] using hnot⟩
            · exact hacc w hacc_mem
    exact hadv fp fv hst.2 hst.1
  · intro p hp
    rw [List.append_eq] at hp
    rcases List.mem_append.mp hp with htri | hclean
    · rcases p with ⟨a, b⟩
      have hv_ok := List.all_eq_true.mp checkCoreTrisSpec_ok v (List.mem_range.mpr hv13)
      dsimp only at hv_ok
      rw [dite_of_true hv23] at hv_ok
      have hp_ok := List.all_eq_true.mp hv_ok (a, b) htri
      dsimp only at hp_ok
      by_cases ha : a < 23
      · rw [dite_of_true ha] at hp_ok
        by_cases hb : b < 23
        · rw [dite_of_true hb] at hp_ok
          have hmem : (⟨v, hv23⟩, ⟨a, ha⟩, ⟨b, hb⟩) ∈ coupledSpindleFinTriangles :=
            of_decide_eq_true hp_ok
          exact ⟨ha, hb, by simpa [hmv] using havoid _ hmem⟩
        · rw [dite_of_false hb] at hp_ok; cases hp_ok
      · rw [dite_of_false ha] at hp_ok; cases hp_ok
    · exact hfp_clean p hclean

private lemma initBasePrefixState_sound (m : Fin 23 → Bool) (havoid : MaskAvoidsSpindle m) :
    ∀ (d v : Nat) (_ : v + d ≤ 4) (fv : List Nat) (fp : List (Nat × Nat)),
      StateSound13 m fv fp →
      ∃ fv' fp',
        initBasePrefixState d v (prefixMask m d v) fv fp = Option.some (fv', fp') ∧
        StateSound13 m fv' fp'
  | 0, _, _, fv, fp, hst => ⟨fv, fp, rfl, hst⟩
  | d + 1, v, hv4, fv, fp, hst => by
      have hv13 : v < 13 := by omega
      have hv23 : v < 23 := by omega
      unfold initBasePrefixState
      set pNext := prefixMask m d (Nat.succ v)
      have hp_eq : prefixMask m (d + 1) v =
          (if m ⟨v, hv23⟩ = true then 1 else 0) + 2 * pNext := by
        change (if hv : v < 23 then if m ⟨v, hv⟩ = true then 1 else 0 else 0) + 2 * pNext = _
        rw [dite_of_true hv23]
      have hdiv : Nat.div (prefixMask m (d + 1) v) 2 = pNext := by
        rw [hp_eq, nat_div_eq]; split_ifs <;> omega
      rw [hdiv]
      by_cases hmv : m ⟨v, hv23⟩ = true
      · have hmod : Nat.beq (Nat.mod (prefixMask m (d + 1) v) 2) 0 = false := by
          rw [hp_eq, ite_pos hmv]
          apply nat_beq_eq_false_of_ne
          simp only [nat_mod_eq]; omega
        simp only [hmod, Bool.false_eq_true, ↓reduceIte]
        cases hmem : memNatList v fv
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact initBasePrefixState_sound m havoid d (Nat.succ v) (by omega) _ _
            (stateSound13_step_true havoid hv13 hmv hst)
        · exfalso
          obtain ⟨hw, hfalse⟩ := hst.1 v (memNatList_eq_true hmem)
          have hweq : (⟨v, hw⟩ : Fin 23) = ⟨v, hv23⟩ := rfl
          rw [hweq, hmv] at hfalse; cases hfalse
      · have hmod : Nat.beq (Nat.mod (prefixMask m (d + 1) v) 2) 0 = true := by
          rw [hp_eq, ite_neg hmv]
          simp only [Nat.beq_eq, nat_mod_eq]; omega
        simp only [hmod, ↓reduceIte]
        exact initBasePrefixState_sound m havoid d (Nat.succ v) (by omega)
          fv (filterPairsAfter v fp)
          ⟨hst.1, fun p hp => hst.2 p (mem_of_mem_filterPairsAfter hp)⟩

private def IsHiBitMask (v : Nat) : Prop :=
  ∀ t : Nat, lane40 v t = 0 ∨ lane40 v t = 2 ^ 39

private lemma isHiBitMask_tailBitOne {b : Nat} (hb : b < 10) :
    IsHiBitMask (tailBitOneHiMask hiBitVecSwar b) := by
  intro t
  by_cases ht : t < 1024
  · rw [lane40_tailBitOneHiMask_lt hb ht]
    cases t.testBit b <;> simp
  · exact Or.inl (lane40_tailBitOneHiMask_ge hb (by omega))

private lemma isHiBitMask_land {x y : Nat} (hx : IsHiBitMask x) (hy : IsHiBitMask y) :
    IsHiBitMask (Nat.land x y) := by
  intro t
  rw [lane40_land]
  rcases hx t with hxt | hxt <;> rcases hy t with hyt | hyt <;>
    rw [hxt, hyt] <;> decide

private lemma clearHiBit_preserve {acc bad t0 : Nat}
    (hacc : IsHiBitMask acc) (hbad : IsHiBitMask bad)
    (ht0 : lane40 acc t0 = 2 ^ 39) (hbad0 : lane40 bad t0 = 0) :
    IsHiBitMask (Nat.sub acc (Nat.land acc bad)) ∧
      lane40 (Nat.sub acc (Nat.land acc bad)) t0 = 2 ^ 39 := by
  have hnb : ∀ t : Nat, lane40 (Nat.land acc bad) t ≤ lane40 acc t := by
    intro t
    rw [lane40_land]
    rcases hacc t with ha | ha <;> rcases hbad t with hb | hb <;>
      rw [ha, hb] <;> decide
  simp only [nat_sub_eq]
  refine ⟨?_, ?_⟩
  · intro t
    rw [lane40_sub_of_no_borrow t acc (Nat.land acc bad) hnb, lane40_land]
    rcases hacc t with ha | ha <;> rcases hbad t with hb | hb <;>
      rw [ha, hb] <;> decide
  · rw [lane40_sub_of_no_borrow t0 acc (Nat.land acc bad) hnb, lane40_land, ht0, hbad0]
    decide

private lemma applyForbidHiMask_at_tail (m : Fin 23 → Bool)
    (havoid : MaskAvoidsSpindle m) {fv : List Nat} {fp : List (Nat × Nat)}
    (hst : StateSound13 m fv fp) :
    lane40 (applyForbidHiMask hiBitVecSwar fv fp (baseValidTailHiMask hiBitVecSwar))
      (prefixMask m 10 13) = 2 ^ 39 := by
  set t0 := prefixMask m 10 13
  have ht0_lt : t0 < 1024 := prefixMask_lt m 10 13
  have hbase_hi : IsHiBitMask (baseValidTailHiMask hiBitVecSwar) := by
    intro t
    by_cases ht : t < 1024
    · rw [lane40_baseValidTailHiMask_lt ht]
      cases tailValidPred t <;> simp
    · exact Or.inl (lane40_baseValidTailHiMask_ge (by omega))
  have hbase_t0 : lane40 (baseValidTailHiMask hiBitVecSwar) t0 = 2 ^ 39 := by
    rw [lane40_baseValidTailHiMask_lt ht0_lt]
    have htv : tailValidPred t0 = true := by
      unfold tailValidPred
      rw [List.all_eq_true]
      intro tri htri
      rcases tri with ⟨a, b, c⟩
      have hspec := List.all_eq_true.mp checkTailTrisSpec_ok (a, b, c) htri
      dsimp only at hspec
      by_cases ha : 13 + a < 23
      · rw [dite_of_true ha] at hspec
        by_cases hb : 13 + b < 23
        · rw [dite_of_true hb] at hspec
          by_cases hc : 13 + c < 23
          · rw [dite_of_true hc] at hspec
            obtain ⟨ha10, hb10, hc10, hmem⟩ := of_decide_eq_true hspec
            change !((prefixMask m 10 13).testBit a &&
              (prefixMask m 10 13).testBit b && (prefixMask m 10 13).testBit c) = true
            rw [prefixMask_testBit m 10 13 a (by decide) ha10,
                prefixMask_testBit m 10 13 b (by decide) hb10,
                prefixMask_testBit m 10 13 c (by decide) hc10]
            exact havoid _ hmem
          · rw [dite_of_false hc] at hspec; cases hspec
        · rw [dite_of_false hb] at hspec; cases hspec
      · rw [dite_of_false ha] at hspec; cases hspec
    rw [ite_pos htv]
  unfold applyForbidHiMask
  have hfold_fv : ∀ (xs : List Nat) (acc : Nat),
      (∀ w ∈ xs, ∃ hw : w < 23, m ⟨w, hw⟩ = false) →
      IsHiBitMask acc → lane40 acc t0 = 2 ^ 39 →
      let out := xs.foldl (fun cur u =>
        if Nat.ble 13 u then
          Nat.sub cur (Nat.land cur (tailBitOneHiMask hiBitVecSwar (Nat.sub u 13)))
        else cur) acc
      IsHiBitMask out ∧ lane40 out t0 = 2 ^ 39 := by
    intro xs
    induction xs with
    | nil => intro acc _ hhi h239; exact ⟨hhi, h239⟩
    | cons u us ih =>
        intro acc hxs hhi h239
        simp only [List.foldl_cons]
        cases hble : Nat.ble 13 u
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ih acc (fun w hw => hxs w (List.mem_cons_of_mem _ hw)) hhi h239
        · simp only [↓reduceIte]
          obtain ⟨hu23, hmu⟩ := hxs u List.mem_cons_self
          have hu13 : 13 ≤ u := Nat.ble_eq.mp hble
          have hb10 : Nat.sub u 13 < 10 := by simp only [nat_sub_eq]; omega
          have hbad0 : lane40 (tailBitOneHiMask hiBitVecSwar (Nat.sub u 13)) t0 = 0 := by
            rw [lane40_tailBitOneHiMask_lt hb10 ht0_lt]
            have hnot_tb : ¬ (t0.testBit (Nat.sub u 13) = true) := by
              rw [prefixMask_testBit m 10 13 (Nat.sub u 13) (by decide) hb10]
              have heq : (⟨13 + Nat.sub u 13, by omega⟩ : Fin 23) = ⟨u, hu23⟩ := by
                ext; simp only [nat_sub_eq]; omega
              rw [heq, hmu]
              decide
            exact ite_neg hnot_tb (2 ^ 39) 0
          obtain ⟨hhi', h239'⟩ := clearHiBit_preserve hhi (isHiBitMask_tailBitOne hb10) h239 hbad0
          exact ih _ (fun w hw => hxs w (List.mem_cons_of_mem _ hw)) hhi' h239'
  obtain ⟨hafter_hi, hafter_t0⟩ := hfold_fv fv (baseValidTailHiMask hiBitVecSwar)
    hst.1 hbase_hi hbase_t0
  have hfold_fp : ∀ (ps : List (Nat × Nat)) (acc : Nat),
      (∀ p ∈ ps, ∃ ha : p.1 < 23, ∃ hb : p.2 < 23, !(m ⟨p.1, ha⟩ && m ⟨p.2, hb⟩) = true) →
      IsHiBitMask acc → lane40 acc t0 = 2 ^ 39 →
      lane40 (ps.foldl (fun cur (a, b) =>
        if Bool.and (Nat.ble 13 a) (Nat.ble 13 b) then
          let bad := Nat.land (tailBitOneHiMask hiBitVecSwar (Nat.sub a 13))
                       (tailBitOneHiMask hiBitVecSwar (Nat.sub b 13))
          Nat.sub cur (Nat.land cur bad)
        else cur) acc) t0 = 2 ^ 39 := by
    intro ps
    induction ps with
    | nil => intro acc _ _ h239; exact h239
    | cons hd tl ih =>
        rcases hd with ⟨a, b⟩
        intro acc hps hhi h239
        simp only [List.foldl_cons]
        cases hcond : Bool.and (Nat.ble 13 a) (Nat.ble 13 b)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ih acc (fun p hp => hps p (List.mem_cons_of_mem _ hp)) hhi h239
        · simp only [↓reduceIte]
          simp only [Bool.and_eq_true, Nat.ble_eq] at hcond
          obtain ⟨ha23, hb23, hnot⟩ := hps (a, b) List.mem_cons_self
          have ha10 : Nat.sub a 13 < 10 := by simp only [nat_sub_eq]; omega
          have hb10 : Nat.sub b 13 < 10 := by simp only [nat_sub_eq]; omega
          set bad := Nat.land (tailBitOneHiMask hiBitVecSwar (Nat.sub a 13))
                       (tailBitOneHiMask hiBitVecSwar (Nat.sub b 13))
          have hbad_hi : IsHiBitMask bad :=
            isHiBitMask_land (isHiBitMask_tailBitOne ha10) (isHiBitMask_tailBitOne hb10)
          have hbad0 : lane40 bad t0 = 0 := by
            change lane40 (Nat.land (tailBitOneHiMask hiBitVecSwar (Nat.sub a 13))
              (tailBitOneHiMask hiBitVecSwar (Nat.sub b 13))) t0 = 0
            rw [lane40_land, lane40_tailBitOneHiMask_lt ha10 ht0_lt,
                lane40_tailBitOneHiMask_lt hb10 ht0_lt,
                prefixMask_testBit m 10 13 (Nat.sub a 13) (by decide) ha10,
                prefixMask_testBit m 10 13 (Nat.sub b 13) (by decide) hb10]
            have hea : (⟨13 + Nat.sub a 13, by omega⟩ : Fin 23) = ⟨a, ha23⟩ := by
              ext; simp only [nat_sub_eq]; omega
            have heb : (⟨13 + Nat.sub b 13, by omega⟩ : Fin 23) = ⟨b, hb23⟩ := by
              ext; simp only [nat_sub_eq]; omega
            rw [hea, heb]
            cases hma : m ⟨a, ha23⟩
            · simp
            · have hmb : m ⟨b, hb23⟩ = false := by simpa [hma] using hnot
              simp [hmb]
          obtain ⟨hhi', h239'⟩ := clearHiBit_preserve hhi hbad_hi h239 hbad0
          exact ih _ (fun p hp => hps p (List.mem_cons_of_mem _ hp)) hhi' h239'
  exact hfold_fp fp _ hst.2 hafter_hi hafter_t0

private lemma lt_two_pow_39_of_land_zero {x : Nat} (hlt : x < 2 ^ 40)
    (hland : Nat.land x (2 ^ 39) = 0) : x < 2 ^ 39 := by
  by_contra hge
  have hdiv : x / (2 ^ 39) = 1 := by omega
  have htb : x.testBit 39 = true := by
    have h : (x / (2 ^ 39)).testBit 0 = x.testBit 39 := by
      rw [Nat.testBit_div_two_pow]
    rw [← h, hdiv]; rfl
  have hl : (Nat.land x (2 ^ 39)).testBit 39 = true := by
    change (x &&& (2 ^ 39)).testBit 39 = true
    rw [Nat.testBit_and, htb]
    decide
  rw [hland] at hl
  cases hl

private lemma checkSwarHybrid_sound (m : Fin 23 → Bool) (havoid : MaskAvoidsSpindle m) :
    ∀ (d v : Nat) (_ : v + d = 13) {A : Nat} {val : ℤ}
      (fv : List Nat) (fp : List (Nat × Nat)) (st : SwarVecTree),
      A ≤ 2 ^ 36 →
      SwarTreeValid m d v A val st →
      StateSound13 m fv fp →
      checkSwarHybrid zeroVecSwar hiBitVecSwar (deltaVecSwar 146680780)
        (baseValidTailHiMask hiBitVecSwar) d v fv fp st = true →
      val ≤ 146680780
  | 0, _, _, _, val, _, _, .zero, _, hval, _, _ => by
      change val = 0 at hval; omega
  | 0, _, _, _, _, _, _, .branch _ _, _, hval, _, _ => False.elim hval
  | 0, _, _, A, val, fv, fp, .leaf w, hA, hval, hst, hok => by
      rcases hval with ⟨c, hcw, hval_eq⟩
      rw [hval_eq]
      unfold checkSwarHybrid at hok
      have hland_zero : Nat.land
          (Nat.add (runZetaSwar zeroVecSwar w) (deltaVecSwar 146680780))
          (applyForbidHiMask hiBitVecSwar fv fp (baseValidTailHiMask hiBitVecSwar)) = 0 :=
        Nat.beq_eq.mp hok
      have hsos := runZetaSwar_sound hA hcw
      set zOut := runZetaSwar zeroVecSwar w
      set dV := deltaVecSwar 146680780
      have hnc : ∀ t : Nat, lane40 zOut t + lane40 dV t < 2 ^ 40 := by
        intro t
        by_cases ht : t < 1024
        · rw [lane40_deltaVecSwar_lt ht]
          have hz_t := hsos.2.1 t ht
          have habs_t : |sosPartialSum c 10 t| ≤ (A : ℤ) :=
            swarCoeffVec_subset_abs_le (fun s => sosMatch 10 s t) hsos.1
          rw [abs_le] at habs_t
          omega
        · rw [hsos.2.2 t (by omega), lane40_deltaVecSwar_ge (by omega)]; decide
      set t0 := prefixMask m 10 13
      have ht0_lt : t0 < 1024 := prefixMask_lt m 10 13
      have hvalid_t0 := applyForbidHiMask_at_tail m havoid hst
      have hlane_and : Nat.land (lane40 (zOut + dV) t0) (2 ^ 39) = 0 := by
        rw [← hvalid_t0, ← lane40_land]
        simp only [nat_add_eq] at hland_zero
        rw [hland_zero, lane40_of_zero]
      have hsum_lt : lane40 (zOut + dV) t0 < 2 ^ 39 :=
        lt_two_pow_39_of_land_zero (lane40_lt (zOut + dV) t0) hlane_and
      rw [lane40_add_of_no_carry t0 zOut dV hnc, lane40_deltaVecSwar_lt ht0_lt] at hsum_lt
      have hz_t0 := hsos.2.1 t0 ht0_lt
      have habs_t0 : |sosPartialSum c 10 t0| ≤ (A : ℤ) :=
        swarCoeffVec_subset_abs_le (fun s => sosMatch 10 s t0) hsos.1
      rw [abs_le] at habs_t0
      rw [← sosPartialSum_ten_eq m c, show prefixMask m 10 13 = t0 from rfl]
      omega
  | _ + 1, _, _, _, val, _, _, .zero, _, hval, _, _ => by
      change val = 0 at hval; omega
  | _ + 1, _, _, _, _, _, _, .leaf _, _, hval, _, _ => False.elim hval
  | d + 1, v, hvd, A, val, fv, fp, .branch l r, hA, hval, hst, hok => by
      have hv13 : v < 13 := by omega
      have hv23 : v < 23 := by omega
      rcases hval with ⟨aL, aR, valL, valR, hab, hL, hR, hval_eq⟩
      rw [dite_of_true hv23] at hval_eq
      unfold checkSwarHybrid at hok
      cases hl_chk : checkSwarHybrid zeroVecSwar hiBitVecSwar (deltaVecSwar 146680780)
          (baseValidTailHiMask hiBitVecSwar) d (Nat.succ v) fv (filterPairsAfter v fp) l
      · simp [hl_chk] at hok
      · simp only [hl_chk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
        by_cases hmv : m ⟨v, hv23⟩ = true
        · cases hmem : memNatList v fv
          · simp only [hmem, Bool.false_eq_true, ↓reduceIte] at hok
            have hadd := addSwarVecTree_valid m d (v + 1) (by omega) hR hL
            have hrl := checkSwarHybrid_sound m havoid d (v + 1) (by omega)
              (advanceForbidPairs v fp fv)
              (List.append (coreTrisAt v) (filterPairsAfter v fp))
              (addSwarVecTree zeroVecSwar r l)
              (by omega) hadd (stateSound13_step_true havoid hv13 hmv hst) hok
            rw [hval_eq, ite_pos hmv]
            linarith
          · exfalso
            obtain ⟨hw, hfalse⟩ := hst.1 v (memNatList_eq_true hmem)
            have hweq : (⟨v, hw⟩ : Fin 23) = ⟨v, hv23⟩ := rfl
            rw [hweq, hmv] at hfalse; cases hfalse
        · rw [hval_eq, ite_neg hmv, add_zero]
          exact checkSwarHybrid_sound m havoid d (v + 1) (by omega)
            fv (filterPairsAfter v fp) l (by omega) hL
            ⟨hst.1, fun p hp => hst.2 p (mem_of_mem_filterPairsAfter hp)⟩ hl_chk

private lemma checkBaseSliceOf_of_mem (pt : PolyBucketTree) (B : Nat)
    (ps : List Nat) (hok : checkBaseSliceListOf pt B ps = true)
    {p : Nat} (hmem : p ∈ ps) :
    checkBaseSliceOf pt B p = true := by
  induction ps with
  | nil => cases hmem
  | cons q qs ih =>
      unfold checkBaseSliceListOf at hok
      revert hok
      cases hq : checkBaseSliceOf pt B q
      · intro hok; cases hok
      · intro hok
        rcases List.mem_cons.mp hmem with rfl | htl
        · exact hq
        · exact ih hok htl

private lemma mask_bound_of (pt : PolyBucketTree) (it : IsoChunkTree)
    (hBaseEq : checkRawListEquivOf pt (singletonRawTerms ++ pairGroupRawTerms) 0 = Option.some 276)
    (hIsoEq : checkEquivTreeOf pt it 276 = Option.some 110655)
    (hPolyWF : checkPolyTreeWF 13 pt = Option.some (110655, 32136943955))
    (hSlices : checkBaseSliceListOf pt 146680780
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] = true) :
    ∀ m : Fin 23 → Bool,
      (∀ t ∈ coupledSpindleFinTriangles, !(m t.1 && m t.2.1 && m t.2.2) = true) →
      (((monsOf it).map fun term => if term.2.all m then (term.1 : ℝ) else 0).sum) ≤
        (146680780 : ℝ) := by
  intro m havoid
  rw [monsOf_map_sum_eq m it]
  suffices hint : evalRawTerms m (rawTermsOf it) ≤ 146680780 by
    exact_mod_cast hint
  rw [evalRawTerms_eq_evalPolyTree_of m pt it hBaseEq hIsoEq hPolyWF]
  set basePref := prefixMask m 4 0
  have hbp_lt : basePref < 16 := prefixMask_lt m 4 0
  have hbp_mem : basePref ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List Nat) := by
    have hfin : ∀ x : Fin 16,
        x.1 ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List Nat) := by decide
    exact hfin ⟨basePref, hbp_lt⟩
  have hslice_ok : checkBaseSliceOf pt 146680780 basePref = true :=
    checkBaseSliceOf_of_mem pt 146680780 _ hSlices hbp_mem
  have hstEmpty : StateSound13 m [] [] :=
    ⟨fun _ h => False.elim (List.not_mem_nil h), fun _ h => False.elim (List.not_mem_nil h)⟩
  obtain ⟨fv, fp, hinit, hst⟩ := initBasePrefixState_sound m havoid 4 0 (by decide) [] [] hstEmpty
  unfold checkBaseSliceOf at hslice_ok
  rw [hinit] at hslice_ok
  have htree_valid := sliceSwarSubtree_valid m 4 0 rfl pt
    (cnt := 110655) (A := 32136943955) (by decide) hPolyWF
  exact checkSwarHybrid_sound m havoid 9 4 rfl fv fp
    (sliceSwarSubtree zeroVecSwar 4 basePref pt)
    (by decide) htree_valid hst hslice_ok

theorem coupledSpindle_mask_bound
    (hBaseEq : checkBaseRawEquiv = .some 276)
    (hIsoEq : checkEquivTreeOf coupledSpindlePolyTree coupledSpindleIsoTree 276 = .some 110655)
    (hPolyWF : checkPolyTreeWF 13 coupledSpindlePolyTree = .some (110655, 32136943955))
    (hSlices : checkBaseSliceList 146680780
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] = true) :
    ∀ m : Fin 23 → Bool,
      (∀ t ∈ coupledSpindleFinTriangles, !(m t.1 && m t.2.1 && m t.2.2) = true) →
      ((coupledSpindleMons.map fun term => if term.2.all m then (term.1 : ℝ) else 0).sum) ≤
        (146680780 : ℝ) :=
  mask_bound_of coupledSpindlePolyTree coupledSpindleIsoTree hBaseEq hIsoEq hPolyWF hSlices

end

end TruthMines.UnitEquilateralTriangleDensity
