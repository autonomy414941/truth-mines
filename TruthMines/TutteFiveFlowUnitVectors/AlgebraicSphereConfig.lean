import Mathlib.Data.Fintype.Prod
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TruthMines.TutteFiveFlowUnitVectors.Defs
import TruthMines.TutteFiveFlowUnitVectors.SphereConfigData
import TruthMines.TutteFiveFlowUnitVectors.SphereConfigWitnessOpeningCert
import TruthMines.TutteFiveFlowUnitVectors.SphereConfigWitnessMidCert
import TruthMines.TutteFiveFlowUnitVectors.SphereConfigWitnessLateCert
import TruthMines.TutteFiveFlowUnitVectors.SphereConfigWitnessPenultimateCert
import TruthMines.TutteFiveFlowUnitVectors.SphereConfigWitnessClosingCert

/-!
# Exact Real Embedding & Witness Flows for the 238-Point Configuration `X_238 ⊂ S^2`

Connects the pure-kernel `ℤ[√2, √3]` and interval certificates in `SphereConfigData` and
`SphereConfigWitness*Cert` to `ℝ^3`, establishing:
1. `configSphereSet` (`X_238`) is finite, antipodally symmetric, and lies on the unit sphere `S^2`
   with `238` pairwise distinct points (`signedConfigVec_injective`).
2. All `109` triples in `configTripleTrie` sum exactly to `0 ∈ ℝ^3` (`configTriple_sum_eq_zero`).
3. `X_238` admits a nowhere-zero modular `6`-flow (`hasSubsetSphereModFlow_six_configSphereSet`)
   and a nowhere-zero integer `7`-flow (`hasSubsetSphereIntFlow_seven_configSphereSet`).
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowUnitVectors

noncomputable def Z23.toReal (z : Z23) : ℝ :=
  (z.a : ℝ) + (z.b : ℝ) * Real.sqrt 2 + (z.c : ℝ) * Real.sqrt 3 + (z.d : ℝ) * Real.sqrt 6

lemma Z23.toReal_zero : Z23.zero.toReal = 0 := by
  unfold Z23.toReal Z23.zero; norm_num

lemma Z23.toReal_sixteen : Z23.sixteen.toReal = 16 := by
  unfold Z23.toReal Z23.sixteen; norm_num

lemma Z23.toReal_add (x y : Z23) : (x.add y).toReal = x.toReal + y.toReal := by
  unfold Z23.toReal Z23.add; push_cast; ring

lemma Z23.toReal_neg (x : Z23) : x.neg.toReal = -x.toReal := by
  unfold Z23.toReal Z23.neg; push_cast; ring

lemma Z23.toReal_smulBool (pos : Bool) (x : Z23) :
    (x.smulBool pos).toReal = if pos then x.toReal else -x.toReal := by
  cases pos <;> simp [Z23.smulBool, Z23.toReal_neg]

lemma Z23.toReal_mul (x y : Z23) : (x.mul y).toReal = x.toReal * y.toReal := by
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs6_decomp : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  unfold Z23.toReal Z23.mul
  push_cast
  rw [hs6_decomp]
  calc
    (x.a : ℝ) * y.a + 2 * x.b * y.b + 3 * x.c * y.c + 6 * x.d * y.d +
      ((x.a : ℝ) * y.b + x.b * y.a + 3 * x.c * y.d + 3 * x.d * y.c) * Real.sqrt 2 +
      ((x.a : ℝ) * y.c + 2 * x.b * y.d + x.c * y.a + 2 * x.d * y.b) * Real.sqrt 3 +
      ((x.a : ℝ) * y.d + x.b * y.c + x.c * y.b + x.d * y.a) * (Real.sqrt 2 * Real.sqrt 3)
    = (x.a : ℝ) * y.a + (Real.sqrt 2 * Real.sqrt 2) * x.b * y.b +
        (Real.sqrt 3 * Real.sqrt 3) * x.c * y.c +
        (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt 3 * Real.sqrt 3) * x.d * y.d +
      ((x.a : ℝ) * y.b + x.b * y.a + (Real.sqrt 3 * Real.sqrt 3) * x.c * y.d +
        (Real.sqrt 3 * Real.sqrt 3) * x.d * y.c) * Real.sqrt 2 +
      ((x.a : ℝ) * y.c + (Real.sqrt 2 * Real.sqrt 2) * x.b * y.d + x.c * y.a +
        (Real.sqrt 2 * Real.sqrt 2) * x.d * y.b) * Real.sqrt 3 +
      ((x.a : ℝ) * y.d + x.b * y.c + x.c * y.b + x.d * y.a) * (Real.sqrt 2 * Real.sqrt 3) := by
      rw [hs2, hs3]; ring
    _ = ((x.a : ℝ) + x.b * Real.sqrt 2 + x.c * Real.sqrt 3 +
          x.d * (Real.sqrt 2 * Real.sqrt 3)) *
        ((y.a : ℝ) + y.b * Real.sqrt 2 + y.c * Real.sqrt 3 +
          y.d * (Real.sqrt 2 * Real.sqrt 3)) := by
      ring


lemma dotZ23Triple_toReal (a0 a1 a2 b0 b1 b2 : Z23) :
    (dotZ23Triple a0 a1 a2 b0 b1 b2).toReal =
      a0.toReal * b0.toReal + a1.toReal * b1.toReal + a2.toReal * b2.toReal := by
  simp only [dotZ23Triple, Z23.toReal_add, Z23.toReal_mul]


private lemma sqrt_two_scaled_bounds :
    (46340 : ℝ) ≤ 32768 * Real.sqrt 2 ∧ 32768 * Real.sqrt 2 ≤ (46341 : ℝ) := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  constructor <;> nlinarith

private lemma sqrt_three_scaled_bounds :
    (56755 : ℝ) ≤ 32768 * Real.sqrt 3 ∧ 32768 * Real.sqrt 3 ≤ (56756 : ℝ) := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  constructor <;> nlinarith

private lemma sqrt_six_scaled_bounds :
    (80264 : ℝ) ≤ 32768 * Real.sqrt 6 ∧ 32768 * Real.sqrt 6 ≤ (80265 : ℝ) := by
  have hs : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 6 := Real.sqrt_nonneg 6
  constructor <;> nlinarith

private lemma coeff_interval_bounds (k lo hi : Int) {x : ℝ}
    (hlo : (lo : ℝ) ≤ x) (hhi : x ≤ (hi : ℝ)) :
    ((if 0 ≤ k then k * lo else k * hi : Int) : ℝ) ≤ (k : ℝ) * x ∧
    (k : ℝ) * x ≤ ((if 0 ≤ k then k * hi else k * lo : Int) : ℝ) := by
  by_cases hk : 0 ≤ k
  · simp only [hk, ↓reduceIte, Int.cast_mul]
    have hkr : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    exact ⟨mul_le_mul_of_nonneg_left hlo hkr, mul_le_mul_of_nonneg_left hhi hkr⟩
  · simp only [hk, ↓reduceIte, Int.cast_mul]
    have hkr : (k : ℝ) ≤ 0 := by
      have : k ≤ 0 := by omega
      exact_mod_cast this
    exact ⟨mul_le_mul_of_nonpos_left hhi hkr, mul_le_mul_of_nonpos_left hlo hkr⟩

lemma z23ScaledBox_sound (z : Z23) :
    ((z23ScaledBox z).1 : ℝ) ≤ 32768 * z.toReal ∧
    32768 * z.toReal ≤ ((z23ScaledBox z).2 : ℝ) := by
  have hb := coeff_interval_bounds z.b 46340 46341
    sqrt_two_scaled_bounds.1 sqrt_two_scaled_bounds.2
  have hc := coeff_interval_bounds z.c 56755 56756
    sqrt_three_scaled_bounds.1 sqrt_three_scaled_bounds.2
  have hd := coeff_interval_bounds z.d 80264 80265
    sqrt_six_scaled_bounds.1 sqrt_six_scaled_bounds.2
  unfold z23ScaledBox Z23.toReal
  simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  constructor <;> linarith


private lemma radicand_case_helper {r : Nat}
    (hlo_val : (0 : ℝ) ≤ ((z23ScaledBox (radicandZ23 r)).1 : ℝ))
    (hs_nn : 0 ≤ (radSqrtBox r).1)
    (hhi_nn : (0 : ℝ) ≤ ((radSqrtBox r).2 : ℝ))
    (hsq_lo : ((radSqrtBox r).1 : ℝ) ^ 2 ≤ 32768 * ((z23ScaledBox (radicandZ23 r)).1 : ℝ))
    (hsq_hi : 32768 * ((z23ScaledBox (radicandZ23 r)).2 : ℝ) ≤ ((radSqrtBox r).2 : ℝ) ^ 2) :
    0 ≤ (radicandZ23 r).toReal ∧
    0 ≤ (radSqrtBox r).1 ∧
    ((radSqrtBox r).1 : ℝ) ≤ 32768 * Real.sqrt (radicandZ23 r).toReal ∧
    32768 * Real.sqrt (radicandZ23 r).toReal ≤ ((radSqrtBox r).2 : ℝ) := by
  have hbox := z23ScaledBox_sound (radicandZ23 r)
  have hrad_nn : 0 ≤ (radicandZ23 r).toReal := by linarith [hbox.1, hlo_val]
  have hsq : Real.sqrt (radicandZ23 r).toReal ^ 2 = (radicandZ23 r).toReal :=
    Real.sq_sqrt hrad_nn
  have hsnn : 0 ≤ Real.sqrt (radicandZ23 r).toReal := Real.sqrt_nonneg _
  refine ⟨hrad_nn, hs_nn, ?_, ?_⟩
  · nlinarith [hbox.1, hsq, hsnn, hsq_lo]
  · nlinarith [hbox.2, hsq, hsnn, hsq_hi, hhi_nn]

lemma radicand_nonneg_and_sqrt_box (r : Nat) :
    0 ≤ (radicandZ23 r).toReal ∧
    0 ≤ (radSqrtBox r).1 ∧
    ((radSqrtBox r).1 : ℝ) ≤ 32768 * Real.sqrt (radicandZ23 r).toReal ∧
    32768 * Real.sqrt (radicandZ23 r).toReal ≤ ((radSqrtBox r).2 : ℝ) := by
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ 6 ≤ r := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | hr6
  · simp [radicandZ23, radSqrtBox, Z23.toReal_zero]
  · exact radicand_case_helper (by dsimp [radicandZ23, z23ScaledBox]; norm_num) (by decide)
      (by dsimp [radSqrtBox]; norm_num)
      (by dsimp [radSqrtBox, radicandZ23, z23ScaledBox]; norm_num)
      (by dsimp [radSqrtBox, radicandZ23, z23ScaledBox]; norm_num)
  · exact radicand_case_helper (by dsimp [radicandZ23, z23ScaledBox]; norm_num) (by decide)
      (by dsimp [radSqrtBox]; norm_num)
      (by dsimp [radSqrtBox, radicandZ23, z23ScaledBox]; norm_num)
      (by dsimp [radSqrtBox, radicandZ23, z23ScaledBox]; norm_num)
  · exact radicand_case_helper (by dsimp [radicandZ23, z23ScaledBox]; norm_num) (by decide)
      (by dsimp [radSqrtBox]; norm_num)
      (by dsimp [radSqrtBox, radicandZ23, z23ScaledBox]; norm_num)
      (by dsimp [radSqrtBox, radicandZ23, z23ScaledBox]; norm_num)
  · exact radicand_case_helper (by dsimp [radicandZ23, z23ScaledBox]; norm_num) (by decide)
      (by dsimp [radSqrtBox]; norm_num)
      (by dsimp [radSqrtBox, radicandZ23, z23ScaledBox]; norm_num)
      (by dsimp [radSqrtBox, radicandZ23, z23ScaledBox]; norm_num)
  · exact radicand_case_helper (by dsimp [radicandZ23, z23ScaledBox]; norm_num) (by decide)
      (by dsimp [radSqrtBox]; norm_num)
      (by dsimp [radSqrtBox, radicandZ23, z23ScaledBox]; norm_num)
      (by dsimp [radSqrtBox, radicandZ23, z23ScaledBox]; norm_num)
  · obtain ⟨k, rfl⟩ : ∃ k, r = k + 6 := ⟨r - 6, by omega⟩
    simp [radicandZ23, radSqrtBox, Z23.toReal_zero]

noncomputable def ScaledPointCode.toVec (p : ScaledPointCode) : Fin 3 → ℝ
  | 0 => (p.u0.toReal + Real.sqrt (radicandZ23 p.rad).toReal * p.w0.toReal) / 4
  | 1 => (p.u1.toReal + Real.sqrt (radicandZ23 p.rad).toReal * p.w1.toReal) / 4
  | 2 => (p.u2.toReal + Real.sqrt (radicandZ23 p.rad).toReal * p.w2.toReal) / 4


/-- Signed point `(± v_h) ∈ ℝ^3` (`h ∈ Fin 119`, `pos ∈ Bool`). -/
noncomputable def signedConfigVec (h : Fin 119) (pos : Bool) : Fin 3 → ℝ :=
  if pos then (configPointCode h.val).toVec else -(configPointCode h.val).toVec

/-- The `238`-point (`119`-antipodal-pair) configuration `X_238 ⊂ S^2`. -/
def configSphereSet : Set (Fin 3 → ℝ) :=
  { x | ∃ (h : Fin 119) (pos : Bool), x = signedConfigVec h pos }

lemma configSphereSet_neg_mem {x : Fin 3 → ℝ} (hx : x ∈ configSphereSet) :
    -x ∈ configSphereSet := by
  rcases hx with ⟨h, pos, rfl⟩
  refine ⟨h, !pos, ?_⟩
  cases pos <;> simp [signedConfigVec]

lemma configSphereSet_finite : configSphereSet.Finite := by
  refine Set.Finite.subset (Set.finite_range (fun hp : Fin 119 × Bool => signedConfigVec hp.1 hp.2)) ?_
  rintro x ⟨h, pos, rfl⟩
  exact ⟨(h, pos), rfl⟩

private lemma onUnitSphere_of_checkPointUnit {p : ScaledPointCode}
    (hchk : checkPointUnit p = true) :
    OnUnitSphere p.toVec := by
  unfold checkPointUnit at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  have huw : (dotZ23Triple p.u0 p.u1 p.u2 p.w0 p.w1 p.w2).toReal = 0 := by
    rw [hchk.1, Z23.toReal_zero]
  have huu : ((dotZ23Triple p.u0 p.u1 p.u2 p.u0 p.u1 p.u2).add
      ((radicandZ23 p.rad).mul (dotZ23Triple p.w0 p.w1 p.w2 p.w0 p.w1 p.w2))).toReal = 16 := by
    rw [hchk.2, Z23.toReal_sixteen]
  rw [dotZ23Triple_toReal] at huw
  rw [Z23.toReal_add, Z23.toReal_mul, dotZ23Triple_toReal, dotZ23Triple_toReal] at huu
  have hsq : Real.sqrt (radicandZ23 p.rad).toReal ^ 2 = (radicandZ23 p.rad).toReal :=
    Real.sq_sqrt (radicand_nonneg_and_sqrt_box p.rad).1
  unfold OnUnitSphere ScaledPointCode.toVec
  calc
    ((p.u0.toReal + Real.sqrt (radicandZ23 p.rad).toReal * p.w0.toReal) / 4) ^ 2 +
      ((p.u1.toReal + Real.sqrt (radicandZ23 p.rad).toReal * p.w1.toReal) / 4) ^ 2 +
      ((p.u2.toReal + Real.sqrt (radicandZ23 p.rad).toReal * p.w2.toReal) / 4) ^ 2
    = ((p.u0.toReal * p.u0.toReal + p.u1.toReal * p.u1.toReal + p.u2.toReal * p.u2.toReal) +
        2 * Real.sqrt (radicandZ23 p.rad).toReal *
          (p.u0.toReal * p.w0.toReal + p.u1.toReal * p.w1.toReal + p.u2.toReal * p.w2.toReal) +
        Real.sqrt (radicandZ23 p.rad).toReal ^ 2 *
          (p.w0.toReal * p.w0.toReal + p.w1.toReal * p.w1.toReal + p.w2.toReal * p.w2.toReal)) /
        16 := by ring
    _ = 16 / 16 := by rw [huw, hsq]; linarith
    _ = 1 := by norm_num


lemma signedConfigVec_onUnitSphere (h : Fin 119) (pos : Bool) :
    OnUnitSphere (signedConfigVec h pos) := by
  have hall := List.all_eq_true.mp allConfigPoints_checkUnit h.val (List.mem_range.mpr h.isLt)
  have hu := onUnitSphere_of_checkPointUnit hall
  cases pos
  · exact onUnitSphere_neg hu
  · exact hu

lemma configSphereSet_subset_unitSphere {x : Fin 3 → ℝ} (hx : x ∈ configSphereSet) :
    OnUnitSphere x := by
  rcases hx with ⟨h, pos, rfl⟩
  exact signedConfigVec_onUnitSphere h pos

private lemma radCompat_term_eq {p : ScaledPointCode} {rCommon : Nat}
    (hc : ((p.rad == 0 && p.w0 == Z23.zero && p.w1 == Z23.zero && p.w2 == Z23.zero) ||
            (p.rad == rCommon)) = true) :
    Real.sqrt (radicandZ23 p.rad).toReal * p.w0.toReal =
      Real.sqrt (radicandZ23 rCommon).toReal * p.w0.toReal ∧
    Real.sqrt (radicandZ23 p.rad).toReal * p.w1.toReal =
      Real.sqrt (radicandZ23 rCommon).toReal * p.w1.toReal ∧
    Real.sqrt (radicandZ23 p.rad).toReal * p.w2.toReal =
      Real.sqrt (radicandZ23 rCommon).toReal * p.w2.toReal := by
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
  rcases hc with ⟨⟨⟨_, hw0⟩, hw1⟩, hw2⟩ | hrad
  · simp [hw0, hw1, hw2, Z23.toReal_zero]
  · simp [hrad]


private lemma signed_triple_coord_zero {S u1 u2 u3 w1 w2 w3 : ℝ} {s1 s2 s3 : Bool}
    (hu : (if s1 then u1 else -u1) + (if s2 then u2 else -u2) + (if s3 then u3 else -u3) = 0)
    (hw : (if s1 then w1 else -w1) + (if s2 then w2 else -w2) + (if s3 then w3 else -w3) = 0) :
    (if s1 then (u1 + S * w1) / 4 else -((u1 + S * w1) / 4)) +
    (if s2 then (u2 + S * w2) / 4 else -((u2 + S * w2) / 4)) +
    (if s3 then (u3 + S * w3) / 4 else -((u3 + S * w3) / 4)) = 0 := by
  have hring :
      (if s1 then (u1 + S * w1) / 4 else -((u1 + S * w1) / 4)) +
      (if s2 then (u2 + S * w2) / 4 else -((u2 + S * w2) / 4)) +
      (if s3 then (u3 + S * w3) / 4 else -((u3 + S * w3) / 4)) =
      (((if s1 then u1 else -u1) + (if s2 then u2 else -u2) + (if s3 then u3 else -u3)) +
       S * ((if s1 then w1 else -w1) + (if s2 then w2 else -w2) + (if s3 then w3 else -w3))) / 4 := by
    cases s1 <;> cases s2 <;> cases s3 <;> simp <;> ring
  rw [hring, hu, hw]
  ring

/-- Every one of the `109` triples in `configTripleTrie` sums to `0 ∈ ℝ^3`. -/
theorem configTriple_sum_eq_zero {tid : Nat} (htid : tid < 109)
    {i1 : Nat} {s1 : Bool} {i2 : Nat} {s2 : Bool} {i3 : Nat} {s3 : Bool}
    (hlook : configTripleTrie.lookup 7 tid = some ((i1, s1), (i2, s2), (i3, s3)))
    (h1 : i1 < 119) (h2 : i2 < 119) (h3 : i3 < 119) :
    signedConfigVec ⟨i1, h1⟩ s1 + signedConfigVec ⟨i2, h2⟩ s2 + signedConfigVec ⟨i3, h3⟩ s3 = 0 := by
  have hall := List.all_eq_true.mp allConfigTriples_checkZeroSum tid (List.mem_range.mpr htid)
  rw [hlook] at hall
  unfold checkTripleZeroSum at hall
  simp only [Bool.and_eq_true, beq_iff_eq] at hall
  rcases hall with ⟨⟨⟨⟨⟨⟨⟨⟨hc1, hc2⟩, hc3⟩, hu0⟩, hu1⟩, hu2⟩, hw0⟩, hw1⟩, hw2⟩
  rcases radCompat_term_eq hc1 with ⟨hr10, hr11, hr12⟩
  rcases radCompat_term_eq hc2 with ⟨hr20, hr21, hr22⟩
  rcases radCompat_term_eq hc3 with ⟨hr30, hr31, hr32⟩
  have hru0 := congrArg Z23.toReal hu0
  have hru1 := congrArg Z23.toReal hu1
  have hru2 := congrArg Z23.toReal hu2
  have hrw0 := congrArg Z23.toReal hw0
  have hrw1 := congrArg Z23.toReal hw1
  have hrw2 := congrArg Z23.toReal hw2
  simp only [Z23.toReal_add, Z23.toReal_smulBool, Z23.toReal_zero] at hru0 hru1 hru2 hrw0 hrw1 hrw2
  have happly (pos : Bool) (p : ScaledPointCode) (k : Fin 3) :
      (if pos then p.toVec else -p.toVec) k = if pos then p.toVec k else -(p.toVec k) := by
    cases pos <;> rfl
  funext k
  fin_cases k
  · change (signedConfigVec ⟨i1, h1⟩ s1 0 + signedConfigVec ⟨i2, h2⟩ s2 0 +
      signedConfigVec ⟨i3, h3⟩ s3 0) = 0
    simp only [signedConfigVec, happly, ScaledPointCode.toVec, hr10, hr20, hr30]
    exact signed_triple_coord_zero hru0 hrw0
  · change (signedConfigVec ⟨i1, h1⟩ s1 1 + signedConfigVec ⟨i2, h2⟩ s2 1 +
      signedConfigVec ⟨i3, h3⟩ s3 1) = 0
    simp only [signedConfigVec, happly, ScaledPointCode.toVec, hr11, hr21, hr31]
    exact signed_triple_coord_zero hru1 hrw1
  · change (signedConfigVec ⟨i1, h1⟩ s1 2 + signedConfigVec ⟨i2, h2⟩ s2 2 +
      signedConfigVec ⟨i3, h3⟩ s3 2) = 0
    simp only [signedConfigVec, happly, ScaledPointCode.toVec, hr12, hr22, hr32]
    exact signed_triple_coord_zero hru2 hrw2

private lemma coordBiasedBoxPos_sound (u : Z23) (rad : Nat) (w : Z23)
    (hlo_pos : 0 < 32768 * (z23ScaledBox u).1 +
      (if 0 ≤ (z23ScaledBox w).1 then (radSqrtBox rad).1 * (z23ScaledBox w).1
       else (radSqrtBox rad).2 * (z23ScaledBox w).1) + (boxBias33 : Int)) :
    let (lN, uN) := coordBiasedBoxPos u rad w
    (lN : ℝ) ≤ (boxScale32 : ℝ) *
        ((u.toReal + Real.sqrt (radicandZ23 rad).toReal * w.toReal) / 4) + (boxBias33 : ℝ) ∧
    (boxScale32 : ℝ) *
        ((u.toReal + Real.sqrt (radicandZ23 rad).toReal * w.toReal) / 4) + (boxBias33 : ℝ) ≤
      (uN : ℝ) := by
  have hu := z23ScaledBox_sound u
  have hw := z23ScaledBox_sound w
  rcases radicand_nonneg_and_sqrt_box rad with ⟨_, hs_nn, hs_lo, hs_hi⟩
  set sr : ℝ := 32768 * Real.sqrt (radicandZ23 rad).toReal
  set wr : ℝ := 32768 * w.toReal
  have hsr_nn : 0 ≤ sr := by positivity
  have hslo_r : (0 : ℝ) ≤ ((radSqrtBox rad).1 : ℝ) := by exact_mod_cast hs_nn
  have hshi_r : (0 : ℝ) ≤ ((radSqrtBox rad).2 : ℝ) := le_trans hslo_r (le_trans hs_lo hs_hi)
  have hpw_lo :
      ((if 0 ≤ (z23ScaledBox w).1 then (radSqrtBox rad).1 * (z23ScaledBox w).1
        else (radSqrtBox rad).2 * (z23ScaledBox w).1 : Int) : ℝ) ≤ sr * wr := by
    by_cases h1 : 0 ≤ (z23ScaledBox w).1
    · simp only [h1, ↓reduceIte, Int.cast_mul]
      have hw1_nn : (0 : ℝ) ≤ ((z23ScaledBox w).1 : ℝ) := by exact_mod_cast h1
      exact mul_le_mul hs_lo hw.1 hw1_nn hsr_nn
    · simp only [h1, ↓reduceIte, Int.cast_mul]
      have hw1_np : ((z23ScaledBox w).1 : ℝ) ≤ 0 := by
        have : (z23ScaledBox w).1 ≤ 0 := by omega
        exact_mod_cast this
      calc
        ((radSqrtBox rad).2 : ℝ) * ((z23ScaledBox w).1 : ℝ)
          ≤ sr * ((z23ScaledBox w).1 : ℝ) := mul_le_mul_of_nonpos_right hs_hi hw1_np
        _ ≤ sr * wr := mul_le_mul_of_nonneg_left hw.1 hsr_nn
  have hpw_hi :
      sr * wr ≤
      ((if 0 ≤ (z23ScaledBox w).2 then (radSqrtBox rad).2 * (z23ScaledBox w).2
        else (radSqrtBox rad).1 * (z23ScaledBox w).2 : Int) : ℝ) := by
    by_cases h2 : 0 ≤ (z23ScaledBox w).2
    · simp only [h2, ↓reduceIte, Int.cast_mul]
      have hwr_le : (0 : ℝ) ≤ ((z23ScaledBox w).2 : ℝ) := by exact_mod_cast h2
      by_cases hwr_nn : 0 ≤ wr
      · exact mul_le_mul hs_hi hw.2 hwr_nn hshi_r
      · have : sr * wr ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hsr_nn (by linarith)
        have : (0 : ℝ) ≤ ((radSqrtBox rad).2 : ℝ) * ((z23ScaledBox w).2 : ℝ) :=
          mul_nonneg hshi_r hwr_le
        linarith
    · simp only [h2, ↓reduceIte, Int.cast_mul]
      have hw2_np : ((z23ScaledBox w).2 : ℝ) ≤ 0 := by
        have : (z23ScaledBox w).2 ≤ 0 := by omega
        exact_mod_cast this
      calc
        sr * wr ≤ sr * ((z23ScaledBox w).2 : ℝ) := mul_le_mul_of_nonneg_left hw.2 hsr_nn
        _ ≤ ((radSqrtBox rad).1 : ℝ) * ((z23ScaledBox w).2 : ℝ) :=
          mul_le_mul_of_nonpos_right hs_lo hw2_np
  have hexpand :
      (boxScale32 : ℝ) * ((u.toReal + Real.sqrt (radicandZ23 rad).toReal * w.toReal) / 4) =
      32768 * (32768 * u.toReal) + sr * wr := by
    dsimp [boxScale32, sr, wr]; ring
  set LoI : Int := 32768 * (z23ScaledBox u).1 +
    (if 0 ≤ (z23ScaledBox w).1 then (radSqrtBox rad).1 * (z23ScaledBox w).1
     else (radSqrtBox rad).2 * (z23ScaledBox w).1) + (boxBias33 : Int)
  set HiI : Int := 32768 * (z23ScaledBox u).2 +
    (if 0 ≤ (z23ScaledBox w).2 then (radSqrtBox rad).2 * (z23ScaledBox w).2
     else (radSqrtBox rad).1 * (z23ScaledBox w).2) + (boxBias33 : Int)
  have hLo_le_Hi_r : (LoI : ℝ) ≤ (HiI : ℝ) := by
    dsimp [LoI, HiI]; simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]; linarith [hu.1, hu.2, hpw_lo, hpw_hi]
  have hHi_pos : 0 ≤ HiI := by
    have : LoI ≤ HiI := by exact_mod_cast hLo_le_Hi_r
    omega
  have hLo_cast : ((LoI.toNat : Nat) : ℝ) = (LoI : ℝ) := by
    have hnn : 0 ≤ LoI := le_of_lt hlo_pos
    exact_mod_cast Int.toNat_of_nonneg hnn
  have hHi_cast : ((HiI.toNat : Nat) : ℝ) = (HiI : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hHi_pos
  change ((LoI.toNat : Nat) : ℝ) ≤ _ ∧ _ ≤ ((HiI.toNat : Nat) : ℝ)
  rw [hLo_cast, hHi_cast, hexpand]
  dsimp [LoI, HiI]; simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
  constructor <;> linarith

lemma pointBiasedBox_sound (h : Fin 119) (pos : Bool) :
    let ((l0, u0), (l1, u1), (l2, u2)) := pointBiasedBox h.val pos
    (l0 : ℝ) ≤ (boxScale32 : ℝ) * signedConfigVec h pos 0 + (boxBias33 : ℝ) ∧
    (boxScale32 : ℝ) * signedConfigVec h pos 0 + (boxBias33 : ℝ) ≤ (u0 : ℝ) ∧
    (l1 : ℝ) ≤ (boxScale32 : ℝ) * signedConfigVec h pos 1 + (boxBias33 : ℝ) ∧
    (boxScale32 : ℝ) * signedConfigVec h pos 1 + (boxBias33 : ℝ) ≤ (u1 : ℝ) ∧
    (l2 : ℝ) ≤ (boxScale32 : ℝ) * signedConfigVec h pos 2 + (boxBias33 : ℝ) ∧
    (boxScale32 : ℝ) * signedConfigVec h pos 2 + (boxBias33 : ℝ) ≤ (u2 : ℝ) := by
  have hrng := List.all_eq_true.mp allPointBoxes_inRange h.val (List.mem_range.mpr h.isLt)
  unfold checkPointBoxInRange pointBiasedBox at hrng
  simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hrng
  rcases hrng with ⟨⟨⟨⟨hl0_pos, _⟩, hu0_ub⟩, ⟨⟨hl1_pos, _⟩, hu1_ub⟩⟩, ⟨⟨hl2_pos, _⟩, hu2_ub⟩⟩
  set p := configPointCode h.val
  have hpos0 : 0 < 32768 * (z23ScaledBox p.u0).1 +
      (if 0 ≤ (z23ScaledBox p.w0).1 then (radSqrtBox p.rad).1 * (z23ScaledBox p.w0).1
       else (radSqrtBox p.rad).2 * (z23ScaledBox p.w0).1) + (boxBias33 : Int) := by
    have : 0 < (coordBiasedBoxPos p.u0 p.rad p.w0).1 := hl0_pos
    unfold coordBiasedBoxPos at this; simp only at this; omega
  have hpos1 : 0 < 32768 * (z23ScaledBox p.u1).1 +
      (if 0 ≤ (z23ScaledBox p.w1).1 then (radSqrtBox p.rad).1 * (z23ScaledBox p.w1).1
       else (radSqrtBox p.rad).2 * (z23ScaledBox p.w1).1) + (boxBias33 : Int) := by
    have : 0 < (coordBiasedBoxPos p.u1 p.rad p.w1).1 := hl1_pos
    unfold coordBiasedBoxPos at this; simp only at this; omega
  have hpos2 : 0 < 32768 * (z23ScaledBox p.u2).1 +
      (if 0 ≤ (z23ScaledBox p.w2).1 then (radSqrtBox p.rad).1 * (z23ScaledBox p.w2).1
       else (radSqrtBox p.rad).2 * (z23ScaledBox p.w2).1) + (boxBias33 : Int) := by
    have : 0 < (coordBiasedBoxPos p.u2 p.rad p.w2).1 := hl2_pos
    unfold coordBiasedBoxPos at this; simp only at this; omega
  have hs0 : ((coordBiasedBoxPos p.u0 p.rad p.w0).1 : ℝ) ≤
        (boxScale32 : ℝ) * ((p.u0.toReal + Real.sqrt (radicandZ23 p.rad).toReal * p.w0.toReal) / 4) +
          (boxBias33 : ℝ) ∧
      (boxScale32 : ℝ) * ((p.u0.toReal + Real.sqrt (radicandZ23 p.rad).toReal * p.w0.toReal) / 4) +
          (boxBias33 : ℝ) ≤
        ((coordBiasedBoxPos p.u0 p.rad p.w0).2 : ℝ) := by
    rcases hcb : coordBiasedBoxPos p.u0 p.rad p.w0 with ⟨lN, uN⟩
    have h := coordBiasedBoxPos_sound p.u0 p.rad p.w0 hpos0
    rw [hcb] at h; exact h
  have hs1 : ((coordBiasedBoxPos p.u1 p.rad p.w1).1 : ℝ) ≤
        (boxScale32 : ℝ) * ((p.u1.toReal + Real.sqrt (radicandZ23 p.rad).toReal * p.w1.toReal) / 4) +
          (boxBias33 : ℝ) ∧
      (boxScale32 : ℝ) * ((p.u1.toReal + Real.sqrt (radicandZ23 p.rad).toReal * p.w1.toReal) / 4) +
          (boxBias33 : ℝ) ≤
        ((coordBiasedBoxPos p.u1 p.rad p.w1).2 : ℝ) := by
    rcases hcb : coordBiasedBoxPos p.u1 p.rad p.w1 with ⟨lN, uN⟩
    have h := coordBiasedBoxPos_sound p.u1 p.rad p.w1 hpos1
    rw [hcb] at h; exact h
  have hs2 : ((coordBiasedBoxPos p.u2 p.rad p.w2).1 : ℝ) ≤
        (boxScale32 : ℝ) * ((p.u2.toReal + Real.sqrt (radicandZ23 p.rad).toReal * p.w2.toReal) / 4) +
          (boxBias33 : ℝ) ∧
      (boxScale32 : ℝ) * ((p.u2.toReal + Real.sqrt (radicandZ23 p.rad).toReal * p.w2.toReal) / 4) +
          (boxBias33 : ℝ) ≤
        ((coordBiasedBoxPos p.u2 p.rad p.w2).2 : ℝ) := by
    rcases hcb : coordBiasedBoxPos p.u2 p.rad p.w2 with ⟨lN, uN⟩
    have h := coordBiasedBoxPos_sound p.u2 p.rad p.w2 hpos2
    rw [hcb] at h; exact h
  rcases hs0 with ⟨hs0_l, hs0_u⟩
  rcases hs1 with ⟨hs1_l, hs1_u⟩
  rcases hs2 with ⟨hs2_l, hs2_u⟩
  cases pos
  · unfold pointBiasedBox signedConfigVec
    simp only [Bool.false_eq_true, ↓reduceIte, ScaledPointCode.toVec, Pi.neg_apply]
    have h0sub_u : ((2 * boxBias33 - (coordBiasedBoxPos p.u0 p.rad p.w0).2 : Nat) : ℝ) =
        2 * (boxBias33 : ℝ) - ((coordBiasedBoxPos p.u0 p.rad p.w0).2 : ℝ) := by
      rw [Nat.cast_sub (le_of_lt hu0_ub)]; push_cast; rfl
    have h0sub_l : ((2 * boxBias33 - (coordBiasedBoxPos p.u0 p.rad p.w0).1 : Nat) : ℝ) =
        2 * (boxBias33 : ℝ) - ((coordBiasedBoxPos p.u0 p.rad p.w0).1 : ℝ) := by
      have : (coordBiasedBoxPos p.u0 p.rad p.w0).1 ≤ 2 * boxBias33 := by omega
      rw [Nat.cast_sub this]; push_cast; rfl
    have h1sub_u : ((2 * boxBias33 - (coordBiasedBoxPos p.u1 p.rad p.w1).2 : Nat) : ℝ) =
        2 * (boxBias33 : ℝ) - ((coordBiasedBoxPos p.u1 p.rad p.w1).2 : ℝ) := by
      rw [Nat.cast_sub (le_of_lt hu1_ub)]; push_cast; rfl
    have h1sub_l : ((2 * boxBias33 - (coordBiasedBoxPos p.u1 p.rad p.w1).1 : Nat) : ℝ) =
        2 * (boxBias33 : ℝ) - ((coordBiasedBoxPos p.u1 p.rad p.w1).1 : ℝ) := by
      have : (coordBiasedBoxPos p.u1 p.rad p.w1).1 ≤ 2 * boxBias33 := by omega
      rw [Nat.cast_sub this]; push_cast; rfl
    have h2sub_u : ((2 * boxBias33 - (coordBiasedBoxPos p.u2 p.rad p.w2).2 : Nat) : ℝ) =
        2 * (boxBias33 : ℝ) - ((coordBiasedBoxPos p.u2 p.rad p.w2).2 : ℝ) := by
      rw [Nat.cast_sub (le_of_lt hu2_ub)]; push_cast; rfl
    have h2sub_l : ((2 * boxBias33 - (coordBiasedBoxPos p.u2 p.rad p.w2).1 : Nat) : ℝ) =
        2 * (boxBias33 : ℝ) - ((coordBiasedBoxPos p.u2 p.rad p.w2).1 : ℝ) := by
      have : (coordBiasedBoxPos p.u2 p.rad p.w2).1 ≤ 2 * boxBias33 := by omega
      rw [Nat.cast_sub this]; push_cast; rfl
    rw [h0sub_u, h0sub_l, h1sub_u, h1sub_l, h2sub_u, h2sub_l]
    change _ ≤ (boxScale32 : ℝ) * -((p.u0.toReal + Real.sqrt (radicandZ23 p.rad).toReal * p.w0.toReal) / 4) + (boxBias33 : ℝ) ∧
      (boxScale32 : ℝ) * -((p.u0.toReal + Real.sqrt (radicandZ23 p.rad).toReal * p.w0.toReal) / 4) + (boxBias33 : ℝ) ≤ _ ∧
      _ ≤ (boxScale32 : ℝ) * -((p.u1.toReal + Real.sqrt (radicandZ23 p.rad).toReal * p.w1.toReal) / 4) + (boxBias33 : ℝ) ∧
      (boxScale32 : ℝ) * -((p.u1.toReal + Real.sqrt (radicandZ23 p.rad).toReal * p.w1.toReal) / 4) + (boxBias33 : ℝ) ≤ _ ∧
      _ ≤ (boxScale32 : ℝ) * -((p.u2.toReal + Real.sqrt (radicandZ23 p.rad).toReal * p.w2.toReal) / 4) + (boxBias33 : ℝ) ∧
      (boxScale32 : ℝ) * -((p.u2.toReal + Real.sqrt (radicandZ23 p.rad).toReal * p.w2.toReal) / 4) + (boxBias33 : ℝ) ≤ _
    dsimp only [boxScale32, boxBias33] at hs0_l hs0_u hs1_l hs1_u hs2_l hs2_u ⊢
    push_cast at hs0_l hs0_u hs1_l hs1_u hs2_l hs2_u ⊢
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · unfold pointBiasedBox signedConfigVec
    simp only [↓reduceIte, ScaledPointCode.toVec]
    exact ⟨hs0_l, hs0_u, hs1_l, hs1_u, hs2_l, hs2_u⟩


private lemma fastPointBox_eq (h : Fin 119) (pos : Bool) :
    fastPointBox h.val pos = pointBiasedBox h.val pos := by
  have hi := List.all_eq_true.mp fastPointBox_eq_check h.val (List.mem_range.mpr h.isLt)
  simp only [Bool.and_eq_true, beq_iff_eq] at hi
  cases pos
  · exact hi.2
  · exact hi.1


private lemma ne_of_boxesDisjoint {h1 h2 : Fin 119} {p1 p2 : Bool}
    (hdisj : boxesDisjoint (fastPointBox h1.val p1) (fastPointBox h2.val p2) = true) :
    signedConfigVec h1 p1 ≠ signedConfigVec h2 p2 := by
  rw [fastPointBox_eq h1 p1, fastPointBox_eq h2 p2] at hdisj
  intro heq
  have hb1 := pointBiasedBox_sound h1 p1
  have hb2 := pointBiasedBox_sound h2 p2
  unfold boxesDisjoint at hdisj
  rcases h1b : pointBiasedBox h1.val p1 with ⟨⟨l10, u10⟩, ⟨l11, u11⟩, ⟨l12, u12⟩⟩
  rcases h2b : pointBiasedBox h2.val p2 with ⟨⟨l20, u20⟩, ⟨l21, u21⟩, ⟨l22, u22⟩⟩
  rw [h1b] at hb1 hdisj
  rw [h2b] at hb2 hdisj
  rw [heq] at hb1
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hdisj
  rcases hdisj with ((h0a | h0b) | (h1a | h1b)) | (h2a | h2b)
  · have : (u10 : ℝ) < (l20 : ℝ) := by exact_mod_cast h0a
    linarith [hb1.1, hb1.2.1, hb2.1, hb2.2.1]
  · have : (u20 : ℝ) < (l10 : ℝ) := by exact_mod_cast h0b
    linarith [hb1.1, hb1.2.1, hb2.1, hb2.2.1]
  · have : (u11 : ℝ) < (l21 : ℝ) := by exact_mod_cast h1a
    linarith [hb1.2.2.1, hb1.2.2.2.1, hb2.2.2.1, hb2.2.2.2.1]
  · have : (u21 : ℝ) < (l11 : ℝ) := by exact_mod_cast h1b
    linarith [hb1.2.2.1, hb1.2.2.2.1, hb2.2.2.1, hb2.2.2.2.1]
  · have : (u12 : ℝ) < (l22 : ℝ) := by exact_mod_cast h2a
    linarith [hb1.2.2.2.2.1, hb1.2.2.2.2.2, hb2.2.2.2.2.1, hb2.2.2.2.2.2]
  · have : (u22 : ℝ) < (l12 : ℝ) := by exact_mod_cast h2b
    linarith [hb1.2.2.2.2.1, hb1.2.2.2.2.2, hb2.2.2.2.2.1, hb2.2.2.2.2.2]

/-- All `238` signed vectors `± v_h` (`h ∈ Fin 119`, `pos ∈ Bool`) are pairwise distinct. -/
theorem signedConfigVec_injective {h1 h2 : Fin 119} {p1 p2 : Bool}
    (heq : signedConfigVec h1 p1 = signedConfigVec h2 p2) :
    h1 = h2 ∧ p1 = p2 := by
  have hall := List.all_eq_true.mp allSignedPoints_disjoint
  by_cases hh : h1 = h2
  · subst hh
    by_cases hp : p1 = p2
    · exact ⟨rfl, hp⟩
    · have hrow := hall h1.val (List.mem_range.mpr h1.isLt)
      simp only [Bool.and_eq_true] at hrow
      cases p1 <;> cases p2
      · exact ⟨rfl, rfl⟩
      · exact False.elim (ne_of_boxesDisjoint hrow.1 heq.symm)
      · exact False.elim (ne_of_boxesDisjoint hrow.1 heq)
      · exact ⟨rfl, rfl⟩
  · have hval_ne : (h1.val == h2.val) = false :=
      beq_false_of_ne (fun hv => hh (Fin.ext hv))
    cases p1
    · have heq_neg : signedConfigVec h1 true = signedConfigVec h2 (!p2) := by
        have hneg := congrArg Neg.neg heq
        cases p2 <;> simpa [signedConfigVec] using hneg
      have hrow := hall h1.val (List.mem_range.mpr h1.isLt)
      simp only [Bool.and_eq_true] at hrow
      have hcol := List.all_eq_true.mp hrow.2 h2.val (List.mem_range.mpr h2.isLt)
      simp only [hval_ne, Bool.false_or, Bool.and_eq_true] at hcol
      cases p2
      · exact False.elim (ne_of_boxesDisjoint hcol.1 heq_neg)
      · exact False.elim (ne_of_boxesDisjoint hcol.2 heq_neg)
    · have hrow := hall h1.val (List.mem_range.mpr h1.isLt)
      simp only [Bool.and_eq_true] at hrow
      have hcol := List.all_eq_true.mp hrow.2 h2.val (List.mem_range.mpr h2.isLt)
      simp only [hval_ne, Bool.false_or, Bool.and_eq_true] at hcol
      cases p2
      · exact False.elim (ne_of_boxesDisjoint hcol.2 heq)
      · exact False.elim (ne_of_boxesDisjoint hcol.1 heq)


def signedMod6ZMod (i : Nat) (pos : Bool) : ZMod 6 :=
  if pos then (configMod6Val i : ZMod 6) else -(configMod6Val i : ZMod 6)

def signedInt7 (i : Nat) (pos : Bool) : Int :=
  let v : Int := (configInt7BiasedNat i : Int) - 6
  if pos then v else -v


private lemma mem_buildAllFastEntriesAux (i : Nat) (p : Bool) :
    ∀ (xs : List Nat) (acc : List FastEntry),
      (i ∈ xs ∨ mkFastEntry i p ∈ acc) →
      mkFastEntry i p ∈ buildAllFastEntriesAux xs acc
  | [], acc, h => by
    rcases h with hmem | hacc
    · cases hmem
    · exact hacc
  | x :: xs, acc, h => by
    apply mem_buildAllFastEntriesAux i p xs
    rcases h with hmem | hacc
    · rcases List.mem_cons.mp hmem with rfl | htail
      · right; cases p <;> simp
      · exact Or.inl htail
    · right; simp [hacc]

private lemma mkFastEntry_mem_all (h : Fin 119) (p : Bool) :
    mkFastEntry h.val p ∈ buildAllFastEntriesAux (List.range 119) [] :=
  mem_buildAllFastEntriesAux h.val p (List.range 119) [] (Or.inl (List.mem_range.mpr h.isLt))

private lemma checkThirdEntries_mem {b1 b2 : BiasedBox3} {m12 v12 : Nat} :
    ∀ {es : List FastEntry} {e : FastEntry},
      checkThirdEntries b1 b2 m12 v12 es = true →
      e ∈ es →
      zeroInTripleSumNat b1 b2 e.2.2.1 = true →
      (m12 + e.2.2.2.1) % 6 = 0 ∧ v12 + e.2.2.2.2 = 18
  | [], _, _, hmem, _ => nomatch hmem
  | e0 :: rest, e, hchk, hmem, hz => by
    rcases e0 with ⟨_, _, b3, m3, v3⟩
    simp only [checkThirdEntries, Bool.and_eq_true] at hchk
    rcases List.mem_cons.mp hmem with rfl | htail
    · dsimp only at hz ⊢
      rw [hz] at hchk
      simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hchk
      exact hchk.1
    · exact checkThirdEntries_mem hchk.2 htail hz

private lemma checkSecondEntries_mem {allE : List FastEntry} {b1 : BiasedBox3} {m1 v1 : Nat} :
    ∀ {es : List FastEntry} {e2 : FastEntry},
      checkSecondEntries allE b1 m1 v1 es = true →
      e2 ∈ es →
      dotHalfOverlapNat b1 e2.2.2.1 = true →
      checkThirdEntries b1 e2.2.2.1 (m1 + e2.2.2.2.1) (v1 + e2.2.2.2.2) allE = true
  | [], _, _, hmem, _ => nomatch hmem
  | e0 :: rest, e2, hchk, hmem, hd => by
    rcases e0 with ⟨_, _, b2, m2, v2⟩
    simp only [checkSecondEntries, Bool.and_eq_true] at hchk
    rcases List.mem_cons.mp hmem with rfl | htail
    · dsimp only at hd ⊢
      rw [hd] at hchk
      simpa using hchk.1
    · exact checkSecondEntries_mem hchk.2 htail hd


private lemma fastEntryEq_sound {a b : FastEntry} (h : fastEntryEq a b = true) : a = b := by
  rcases a with ⟨i1, p1, ⟨⟨l10, u10⟩, ⟨l11, u11⟩, ⟨l12, u12⟩⟩, m1, v1⟩
  rcases b with ⟨i2, p2, ⟨⟨l20, u20⟩, ⟨l21, u21⟩, ⟨l22, u22⟩⟩, m2, v2⟩
  unfold fastEntryEq at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  rfl

private lemma fastEntryListEq_sound :
    ∀ {xs ys : List FastEntry}, fastEntryListEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | _ :: _, [], h => by simp [fastEntryListEq] at h
  | [], _ :: _, h => by simp [fastEntryListEq] at h
  | a :: xs, b :: ys, h => by
    simp only [fastEntryListEq, Bool.and_eq_true] at h
    rw [fastEntryEq_sound h.1, fastEntryListEq_sound h.2]

private lemma allFastEntriesLiteral_eq :
    allFastEntriesLiteral = buildAllFastEntriesAux (List.range 119) [] :=
  fastEntryListEq_sound allFastEntriesLiteral_eq_check

private lemma checkOuterEntriesLiteral_append :
    ∀ (xs ys : List FastEntry),
      checkOuterEntriesLiteral xs = true →
      checkOuterEntriesLiteral ys = true →
      checkOuterEntriesLiteral (xs ++ ys) = true
  | [], ys, _, hy => hy
  | (_, _, b1, m1, v1) :: xs, ys, hx, hy => by
    simp only [List.cons_append, checkOuterEntriesLiteral, Bool.and_eq_true] at hx ⊢
    exact ⟨⟨⟨hx.1.1.1, hx.1.1.2⟩, hx.1.2⟩, checkOuterEntriesLiteral_append xs ys hx.2 hy⟩

private lemma checkOuterEntriesLiteral_mem :
    ∀ {es : List FastEntry} {e : FastEntry},
      checkOuterEntriesLiteral es = true →
      e ∈ es →
      (1 ≤ e.2.2.2.1 && e.2.2.2.1 ≤ 5) = true ∧
      (e.2.2.2.2 != 6 && e.2.2.2.2 ≤ 12) = true ∧
      checkSecondEntries allFastEntriesLiteral e.2.2.1 e.2.2.2.1 e.2.2.2.2 allFastEntriesLiteral = true
  | [], _, _, hmem => nomatch hmem
  | (_, _, b1, m1, v1) :: rest, e, hchk, hmem => by
    unfold checkOuterEntriesLiteral at hchk
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hchk
    rcases List.mem_cons.mp hmem with rfl | htail
    · exact ⟨hchk.1.1.1, hchk.1.1.2, hchk.1.2⟩
    · exact checkOuterEntriesLiteral_mem hchk.2 htail

private lemma mem_some_slice_of_mem_drop :
    ∀ (n : Nat) {l : List FastEntry} {e : FastEntry},
      e ∈ l → e ∈ l.take n ∨ e ∈ l.drop n
  | 0, l, _, h => Or.inr (by simpa using h)
  | _ + 1, [], _, h => nomatch h
  | n + 1, x :: xs, e, h => by
    rcases List.mem_cons.mp h with rfl | htail
    · exact Or.inl (by simp)
    · rcases mem_some_slice_of_mem_drop n htail with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem x h1)
      · exact Or.inr h2

private lemma allFastEntriesLiteral_len_le : allFastEntriesLiteral.drop 238 = [] := by
  decide

private lemma checkOuterEntriesLiteral_for_mem {e : FastEntry}
    (hmem : e ∈ allFastEntriesLiteral) :
    (1 ≤ e.2.2.2.1 && e.2.2.2.1 ≤ 5) = true ∧
    (e.2.2.2.2 != 6 && e.2.2.2.2 ≤ 12) = true ∧
    checkSecondEntries allFastEntriesLiteral e.2.2.1 e.2.2.2.1 e.2.2.2.2 allFastEntriesLiteral = true := by
  have h0 : e ∈ allFastEntriesLiteral.drop 0 := by simpa using hmem
  rcases mem_some_slice_of_mem_drop 27 h0 with h | h1
  · exact checkOuterEntriesLiteral_mem witnesses_outer_alpha h
  rcases mem_some_slice_of_mem_drop 27 (by simpa [List.drop_drop] using h1 : e ∈ allFastEntriesLiteral.drop 27) with h | h2
  · exact checkOuterEntriesLiteral_mem witnesses_outer_beta h
  rcases mem_some_slice_of_mem_drop 27 (by simpa [List.drop_drop] using h2 : e ∈ allFastEntriesLiteral.drop 54) with h | h3
  · exact checkOuterEntriesLiteral_mem witnesses_outer_gamma h
  rcases mem_some_slice_of_mem_drop 27 (by simpa [List.drop_drop] using h3 : e ∈ allFastEntriesLiteral.drop 81) with h | h4
  · exact checkOuterEntriesLiteral_mem witnesses_outer_delta h
  rcases mem_some_slice_of_mem_drop 27 (by simpa [List.drop_drop] using h4 : e ∈ allFastEntriesLiteral.drop 108) with h | h5
  · exact checkOuterEntriesLiteral_mem witnesses_outer_epsilon h
  rcases mem_some_slice_of_mem_drop 27 (by simpa [List.drop_drop] using h5 : e ∈ allFastEntriesLiteral.drop 135) with h | h6
  · exact checkOuterEntriesLiteral_mem witnesses_outer_zeta h
  rcases mem_some_slice_of_mem_drop 19 (by simpa [List.drop_drop] using h6 : e ∈ allFastEntriesLiteral.drop 162) with h | h7
  · exact checkOuterEntriesLiteral_mem witnesses_outer_eta h
  rcases mem_some_slice_of_mem_drop 19 (by simpa [List.drop_drop] using h7 : e ∈ allFastEntriesLiteral.drop 181) with h | h8
  · exact checkOuterEntriesLiteral_mem witnesses_outer_theta h
  rcases mem_some_slice_of_mem_drop 19 (by simpa [List.drop_drop] using h8 : e ∈ allFastEntriesLiteral.drop 200) with h | h9
  · exact checkOuterEntriesLiteral_mem witnesses_outer_iota h
  rcases mem_some_slice_of_mem_drop 10 (by simpa [List.drop_drop] using h9 : e ∈ allFastEntriesLiteral.drop 219) with h | h10
  · exact checkOuterEntriesLiteral_mem witnesses_outer_kappa h
  rcases mem_some_slice_of_mem_drop 9 (by simpa [List.drop_drop] using h10 : e ∈ allFastEntriesLiteral.drop 229) with h | h11
  · exact checkOuterEntriesLiteral_mem witnesses_outer_lambda h
  · have hemp : e ∈ ([] : List FastEntry) := by
      have hd : (allFastEntriesLiteral.drop 229).drop 9 = allFastEntriesLiteral.drop 238 := by
        simp [List.drop_drop]
      rw [hd, allFastEntriesLiteral_len_le] at h11
      exact h11
    nomatch hemp

private lemma witness_outer_holds (h1 : Fin 119) :
    let allE := buildAllFastEntriesAux (List.range 119) []
    ((1 ≤ configMod6Val h1.val && configMod6Val h1.val ≤ 5) &&
     (configInt7BiasedNat h1.val != 6 && configInt7BiasedNat h1.val ≤ 12) &&
     (let (_, _, b1t, m1t, v1t) := mkFastEntry h1.val true
      let (_, _, b1f, m1f, v1f) := mkFastEntry h1.val false
      checkSecondEntries allE b1t m1t v1t allE &&
      checkSecondEntries allE b1f m1f v1f allE)) = true := by
  dsimp only
  rw [← allFastEntriesLiteral_eq]
  have hmt : mkFastEntry h1.val true ∈ allFastEntriesLiteral := by
    rw [allFastEntriesLiteral_eq]; exact mkFastEntry_mem_all h1 true
  have hmf : mkFastEntry h1.val false ∈ allFastEntriesLiteral := by
    rw [allFastEntriesLiteral_eq]; exact mkFastEntry_mem_all h1 false
  have ht := checkOuterEntriesLiteral_for_mem hmt
  have hf := checkOuterEntriesLiteral_for_mem hmf
  simp only [mkFastEntry, ↓reduceIte, Bool.and_eq_true] at ht hf ⊢
  exact ⟨⟨ht.1, ht.2.1⟩, ht.2.2, hf.2.2⟩

private lemma dotHalf_and_zeroSum_of_vec_zero_sum
    (h1 h2 h3 : Fin 119) (p1 p2 p3 : Bool)
    (hsum : signedConfigVec h1 p1 + signedConfigVec h2 p2 + signedConfigVec h3 p3 = 0) :
    dotHalfOverlapNat (fastPointBox h1.val p1) (fastPointBox h2.val p2) = true ∧
    zeroInTripleSumNat (fastPointBox h1.val p1) (fastPointBox h2.val p2)
      (fastPointBox h3.val p3) = true := by
  rw [fastPointBox_eq h1 p1, fastPointBox_eq h2 p2, fastPointBox_eq h3 p3]
  set x := signedConfigVec h1 p1
  set y := signedConfigVec h2 p2
  set z := signedConfigVec h3 p3
  have hx := signedConfigVec_onUnitSphere h1 p1
  have hy := signedConfigVec_onUnitSphere h2 p2
  have hz := signedConfigVec_onUnitSphere h3 p3
  unfold OnUnitSphere at hx hy hz
  have hs0 : x 0 + y 0 + z 0 = 0 := congrFun hsum 0
  have hs1 : x 1 + y 1 + z 1 = 0 := congrFun hsum 1
  have hs2 : x 2 + y 2 + z 2 = 0 := congrFun hsum 2
  have hdot : 2 * (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) = -1 := by
    have hz_eq : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 =
        (x 0 + y 0) ^ 2 + (x 1 + y 1) ^ 2 + (x 2 + y 2) ^ 2 := by
      have h0 : z 0 = -(x 0 + y 0) := by linarith
      have h1 : z 1 = -(x 1 + y 1) := by linarith
      have h2 : z 2 = -(x 2 + y 2) := by linarith
      rw [h0, h1, h2]; ring
    linarith
  have hb1 := pointBiasedBox_sound h1 p1
  have hb2 := pointBiasedBox_sound h2 p2
  have hb3 := pointBiasedBox_sound h3 p3
  rcases h1b : pointBiasedBox h1.val p1 with ⟨⟨l10, u10⟩, ⟨l11, u11⟩, ⟨l12, u12⟩⟩
  rcases h2b : pointBiasedBox h2.val p2 with ⟨⟨l20, u20⟩, ⟨l21, u21⟩, ⟨l22, u22⟩⟩
  rcases h3b : pointBiasedBox h3.val p3 with ⟨⟨l30, u30⟩, ⟨l31, u31⟩, ⟨l32, u32⟩⟩
  rw [h1b] at hb1; rw [h2b] at hb2; rw [h3b] at hb3
  set S : ℝ := (boxScale32 : ℝ)
  set B : ℝ := (boxBias33 : ℝ)
  set X0 : ℝ := S * x 0 + B; set X1 : ℝ := S * x 1 + B; set X2 : ℝ := S * x 2 + B
  set Y0 : ℝ := S * y 0 + B; set Y1 : ℝ := S * y 1 + B; set Y2 : ℝ := S * y 2 + B
  set Z0 : ℝ := S * z 0 + B; set Z1 : ℝ := S * z 1 + B; set Z2 : ℝ := S * z 2 + B
  have hX0_nn : 0 ≤ X0 := by linarith [hb1.1, (Nat.cast_nonneg l10 : (0 : ℝ) ≤ l10)]
  have hX1_nn : 0 ≤ X1 := by linarith [hb1.2.2.1, (Nat.cast_nonneg l11 : (0 : ℝ) ≤ l11)]
  have hX2_nn : 0 ≤ X2 := by linarith [hb1.2.2.2.2.1, (Nat.cast_nonneg l12 : (0 : ℝ) ≤ l12)]
  have hY0_nn : 0 ≤ Y0 := by linarith [hb2.1, (Nat.cast_nonneg l20 : (0 : ℝ) ≤ l20)]
  have hY1_nn : 0 ≤ Y1 := by linarith [hb2.2.2.1, (Nat.cast_nonneg l21 : (0 : ℝ) ≤ l21)]
  have hY2_nn : 0 ≤ Y2 := by linarith [hb2.2.2.2.2.1, (Nat.cast_nonneg l22 : (0 : ℝ) ≤ l22)]
  have hident :
      2 * (X0 * Y0 + X1 * Y1 + X2 * Y2 + 3 * B * B) + S * S =
      2 * B * (X0 + Y0 + X1 + Y1 + X2 + Y2) := by
    have hpull : (X0 - B) * (Y0 - B) + (X1 - B) * (Y1 - B) + (X2 - B) * (Y2 - B) =
        S * S * (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) := by
      dsimp [X0, X1, X2, Y0, Y1, Y2]; ring
    nlinarith
  dsimp only at hb1 hb2 hb3
  have hm0_lo : (l10 : ℝ) * l20 ≤ X0 * Y0 :=
    mul_le_mul hb1.1 hb2.1 (Nat.cast_nonneg _) hX0_nn
  have hm1_lo : (l11 : ℝ) * l21 ≤ X1 * Y1 :=
    mul_le_mul hb1.2.2.1 hb2.2.2.1 (Nat.cast_nonneg _) hX1_nn
  have hm2_lo : (l12 : ℝ) * l22 ≤ X2 * Y2 :=
    mul_le_mul hb1.2.2.2.2.1 hb2.2.2.2.2.1 (Nat.cast_nonneg _) hX2_nn
  have hm0_hi : X0 * Y0 ≤ (u10 : ℝ) * u20 :=
    mul_le_mul hb1.2.1 hb2.2.1 hY0_nn (Nat.cast_nonneg _)
  have hm1_hi : X1 * Y1 ≤ (u11 : ℝ) * u21 :=
    mul_le_mul hb1.2.2.2.1 hb2.2.2.2.1 hY1_nn (Nat.cast_nonneg _)
  have hm2_hi : X2 * Y2 ≤ (u12 : ℝ) * u22 :=
    mul_le_mul hb1.2.2.2.2.2 hb2.2.2.2.2.2 hY2_nn (Nat.cast_nonneg _)
  constructor
  · unfold dotHalfOverlapNat
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · have hr : ((2 * (l10 * l20 + l11 * l21 + l12 * l22 + 3 * boxBias33 * boxBias33) +
          boxScale32 * boxScale32 : Nat) : ℝ) ≤
          ((2 * boxBias33 * (u10 + u20 + u11 + u21 + u12 + u22) : Nat) : ℝ) := by
        dsimp [S, B, boxBias33, boxScale32] at hident ⊢; push_cast at hident ⊢; linarith
      exact_mod_cast hr
    · have hr : ((2 * boxBias33 * (l10 + l20 + l11 + l21 + l12 + l22) : Nat) : ℝ) ≤
          ((2 * (u10 * u20 + u11 * u21 + u12 * u22 + 3 * boxBias33 * boxBias33) +
            boxScale32 * boxScale32 : Nat) : ℝ) := by
        dsimp [S, B, boxBias33, boxScale32] at hident ⊢; push_cast at hident ⊢; linarith
      exact_mod_cast hr
  · unfold zeroInTripleSumNat
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    have hsumX0 : X0 + Y0 + Z0 = 3 * (boxBias33 : ℝ) := by
      calc X0 + Y0 + Z0 = S * (x 0 + y 0 + z 0) + 3 * (boxBias33 : ℝ) := by dsimp [X0, Y0, Z0, B]; ring
        _ = 3 * (boxBias33 : ℝ) := by rw [hs0]; ring
    have hsumX1 : X1 + Y1 + Z1 = 3 * (boxBias33 : ℝ) := by
      calc X1 + Y1 + Z1 = S * (x 1 + y 1 + z 1) + 3 * (boxBias33 : ℝ) := by dsimp [X1, Y1, Z1, B]; ring
        _ = 3 * (boxBias33 : ℝ) := by rw [hs1]; ring
    have hsumX2 : X2 + Y2 + Z2 = 3 * (boxBias33 : ℝ) := by
      calc X2 + Y2 + Z2 = S * (x 2 + y 2 + z 2) + 3 * (boxBias33 : ℝ) := by dsimp [X2, Y2, Z2, B]; ring
        _ = 3 * (boxBias33 : ℝ) := by rw [hs2]; ring
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨?_, ?_⟩⟩
    · exact_mod_cast (show ((l10 + l20 + l30 : Nat) : ℝ) ≤ ((3 * boxBias33 : Nat) : ℝ) by
        push_cast; linarith [hb1.1, hb2.1, hb3.1, hsumX0])
    · exact_mod_cast (show ((3 * boxBias33 : Nat) : ℝ) ≤ ((u10 + u20 + u30 : Nat) : ℝ) by
        push_cast; linarith [hb1.2.1, hb2.2.1, hb3.2.1, hsumX0])
    · exact_mod_cast (show ((l11 + l21 + l31 : Nat) : ℝ) ≤ ((3 * boxBias33 : Nat) : ℝ) by
        push_cast; linarith [hb1.2.2.1, hb2.2.2.1, hb3.2.2.1, hsumX1])
    · exact_mod_cast (show ((3 * boxBias33 : Nat) : ℝ) ≤ ((u11 + u21 + u31 : Nat) : ℝ) by
        push_cast; linarith [hb1.2.2.2.1, hb2.2.2.2.1, hb3.2.2.2.1, hsumX1])
    · exact_mod_cast (show ((l12 + l22 + l32 : Nat) : ℝ) ≤ ((3 * boxBias33 : Nat) : ℝ) by
        push_cast; linarith [hb1.2.2.2.2.1, hb2.2.2.2.2.1, hb3.2.2.2.2.1, hsumX2])
    · exact_mod_cast (show ((3 * boxBias33 : Nat) : ℝ) ≤ ((u12 + u22 + u32 : Nat) : ℝ) by
        push_cast; linarith [hb1.2.2.2.2.2, hb2.2.2.2.2.2, hb3.2.2.2.2.2, hsumX2])

private noncomputable def liftConfigMap {A : Type} [Zero A]
    (f : Fin 119 → Bool → A) (x : Fin 3 → ℝ) : A :=
  by
    classical
    exact if hx : x ∈ configSphereSet then f hx.choose hx.choose_spec.choose else 0

private lemma liftConfigMap_eq {A : Type} [Zero A]
    (f : Fin 119 → Bool → A) (h : Fin 119) (pos : Bool) :
    liftConfigMap f (signedConfigVec h pos) = f h pos := by
  classical
  unfold liftConfigMap
  split_ifs with hx
  · let h' : Fin 119 := hx.choose
    let p' : Bool := hx.choose_spec.choose
    change f h' p' = f h pos
    have heq : signedConfigVec h pos = signedConfigVec h' p' := hx.choose_spec.choose_spec
    rcases signedConfigVec_injective heq with ⟨hh, hp⟩
    rw [← hh, ← hp]
  · exact False.elim (hx ⟨h, pos, rfl⟩)

private lemma signedMod6ZMod_eq_nat_cast (i : Nat) (pos : Bool) (hle : configMod6Val i ≤ 6) :
    signedMod6ZMod i pos =
      ((if pos then configMod6Val i else 6 - configMod6Val i : Nat) : ZMod 6) := by
  cases pos
  · unfold signedMod6ZMod
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_sub hle]
    have h6 : ((6 : Nat) : ZMod 6) = 0 := rfl
    rw [h6, zero_sub]
  · simp [signedMod6ZMod]

private lemma witness_triple_pair_eq
    (h1 h2 h3 : Fin 119) (p1 p2 p3 : Bool)
    (hsum : signedConfigVec h1 p1 + signedConfigVec h2 p2 + signedConfigVec h3 p3 = 0) :
    ((if p1 then configMod6Val h1.val else 6 - configMod6Val h1.val) +
      (if p2 then configMod6Val h2.val else 6 - configMod6Val h2.val) +
      (if p3 then configMod6Val h3.val else 6 - configMod6Val h3.val)) % 6 = 0 ∧
    (if p1 then configInt7BiasedNat h1.val else 12 - configInt7BiasedNat h1.val) +
      (if p2 then configInt7BiasedNat h2.val else 12 - configInt7BiasedNat h2.val) +
      (if p3 then configInt7BiasedNat h3.val else 12 - configInt7BiasedNat h3.val) = 18 := by
  rcases dotHalf_and_zeroSum_of_vec_zero_sum h1 h2 h3 p1 p2 p3 hsum with ⟨hdot, hzero⟩
  have hw1 := witness_outer_holds h1
  dsimp only at hw1
  simp only [Bool.and_eq_true] at hw1
  have hsec :
      checkSecondEntries (buildAllFastEntriesAux (List.range 119) [])
        (mkFastEntry h1.val p1).2.2.1 (mkFastEntry h1.val p1).2.2.2.1
        (mkFastEntry h1.val p1).2.2.2.2
        (buildAllFastEntriesAux (List.range 119) []) = true := by
    cases p1
    · exact hw1.2.2
    · exact hw1.2.1
  have hth := checkSecondEntries_mem hsec (mkFastEntry_mem_all h2 p2) (by simpa [mkFastEntry] using hdot)
  have hres := checkThirdEntries_mem hth (mkFastEntry_mem_all h3 p3) (by simpa [mkFastEntry] using hzero)
  simpa [mkFastEntry] using hres

/-- **Explicit Nowhere-Zero `ℤ/6ℤ`-Flow on `X_238 ⊂ S^2`**: `configSphereSet` admits a nowhere-zero
`ZMod 6`-flow coloring. -/
theorem hasSubsetSphereModFlow_six_configSphereSet :
    HasSubsetSphereModFlow configSphereSet 6 := by
  refine ⟨liftConfigMap (fun h pos => signedMod6ZMod h.val pos), ?_⟩
  refine
    { nowhere_zero := ?_
      map_neg := ?_
      map_triple := ?_ }
  · rintro _ ⟨h, pos, rfl⟩ _
    rw [liftConfigMap_eq]
    have hw := witness_outer_holds h
    dsimp only at hw
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
    rcases hw with ⟨⟨⟨hm_lo, hm_hi⟩, _⟩, _⟩
    unfold signedMod6ZMod
    have hne : (configMod6Val h.val : ZMod 6) ≠ 0 := by
      intro hz
      have hdvd := (ZMod.natCast_eq_zero_iff (configMod6Val h.val) 6).mp hz
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    cases pos <;> simp [hne]
  · rintro _ ⟨h, pos, rfl⟩ _
    have hneg_eq : -signedConfigVec h pos = signedConfigVec h (!pos) := by
      cases pos <;> simp [signedConfigVec]
    rw [hneg_eq, liftConfigMap_eq, liftConfigMap_eq]
    cases pos <;> simp [signedMod6ZMod]
  · rintro _ ⟨h1, p1, rfl⟩ _ ⟨h2, p2, rfl⟩ _ ⟨h3, p3, rfl⟩ _ _ _ hsum
    rw [liftConfigMap_eq, liftConfigMap_eq, liftConfigMap_eq]
    have hw1 := witness_outer_holds h1
    have hw2 := witness_outer_holds h2
    have hw3 := witness_outer_holds h3
    dsimp only at hw1 hw2 hw3
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hw1 hw2 hw3
    have hle1 : configMod6Val h1.val ≤ 6 := by omega
    have hle2 : configMod6Val h2.val ≤ 6 := by omega
    have hle3 : configMod6Val h3.val ≤ 6 := by omega
    have hmod0 := (witness_triple_pair_eq h1 h2 h3 p1 p2 p3 hsum).1
    rw [signedMod6ZMod_eq_nat_cast h1.val p1 hle1,
        signedMod6ZMod_eq_nat_cast h2.val p2 hle2,
        signedMod6ZMod_eq_nat_cast h3.val p3 hle3]
    have hcast :
        (((if p1 then configMod6Val h1.val else 6 - configMod6Val h1.val) +
          (if p2 then configMod6Val h2.val else 6 - configMod6Val h2.val) +
          (if p3 then configMod6Val h3.val else 6 - configMod6Val h3.val) : Nat) : ZMod 6) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      exact Nat.dvd_of_mod_eq_zero hmod0
    simpa only [Nat.cast_add] using hcast

/-- **Sharp Nowhere-Zero Integer `7`-Flow on `X_238 ⊂ S^2`**: `configSphereSet` admits a
nowhere-zero integer `7`-flow coloring (`q(x) ∈ {±1, ..., ±6}`). -/
theorem hasSubsetSphereIntFlow_seven_configSphereSet :
    HasSubsetSphereIntFlow configSphereSet 7 := by
  refine ⟨liftConfigMap (fun h pos => signedInt7 h.val pos), ?_, ?_⟩
  · refine
      { nowhere_zero := ?_
        map_neg := ?_
        map_triple := ?_ }
    · rintro _ ⟨h, pos, rfl⟩ _
      rw [liftConfigMap_eq]
      have hw := witness_outer_holds h
      dsimp only at hw
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hw
      rcases hw with ⟨⟨_, ⟨hnz, hle12⟩⟩, _⟩
      unfold signedInt7
      cases pos <;> simp <;> omega
    · rintro _ ⟨h, pos, rfl⟩ _
      have hneg_eq : -signedConfigVec h pos = signedConfigVec h (!pos) := by
        cases pos <;> simp [signedConfigVec]
      rw [hneg_eq, liftConfigMap_eq, liftConfigMap_eq]
      cases pos <;> simp [signedInt7]
    · rintro _ ⟨h1, p1, rfl⟩ _ ⟨h2, p2, rfl⟩ _ ⟨h3, p3, rfl⟩ _ _ _ hsum
      rw [liftConfigMap_eq, liftConfigMap_eq, liftConfigMap_eq]
      have hw1 := witness_outer_holds h1
      have hw2 := witness_outer_holds h2
      have hw3 := witness_outer_holds h3
      dsimp only at hw1 hw2 hw3
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hw1 hw2 hw3
      have h18 := (witness_triple_pair_eq h1 h2 h3 p1 p2 p3 hsum).2
      have hle1 : configInt7BiasedNat h1.val ≤ 12 := hw1.1.2.2
      have hle2 : configInt7BiasedNat h2.val ≤ 12 := hw2.1.2.2
      have hle3 : configInt7BiasedNat h3.val ≤ 12 := hw3.1.2.2
      unfold signedInt7
      cases p1 <;> cases p2 <;> cases p3 <;> simp at h18 ⊢ <;> omega
  · rintro _ ⟨h, pos, rfl⟩ _
    rw [liftConfigMap_eq]
    have hw := witness_outer_holds h
    dsimp only at hw
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hw
    rcases hw with ⟨⟨_, ⟨_, hle12⟩⟩, _⟩
    rw [abs_lt]
    unfold signedInt7
    cases pos <;> simp <;> omega

end TruthMines.TutteFiveFlowUnitVectors
