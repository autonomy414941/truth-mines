import Mathlib.LinearAlgebra.Matrix.Rank
import TruthMines.FanSubfieldObstruction.NrcReciprocalLift

/-!
# The projective syndrome of full normal 10-arc lifts

The extended quartic evaluation code on the projective line over the field
of nine elements is self-dual. Its five syndromes therefore determine the
height modulo coordinate functions, over every extension. A reciprocal
height has projective syndrome on the rational normal quartic.
-/

namespace TruthMines.FanSubfieldObstruction.NrcSecant

open Finset Matrix TruthMines.ArcMatrixKernelRigidity
open TruthMines.Core.Combinatorics.VanDerWaerden (allBelow allBelow_spec)

variable {K : Type*} [Field K]

private def G : Matrix (Fin 10) (Fin 5) F9 := base
private def inverseBlock (d : Fin 252) (i j : Fin 5) : F9 :=
  node (Fin.ofNat 9 (Data.inverse (25*d.val+5*i.val+j.val)))
private def leftBlock : Matrix (Fin 5) (Fin 10) F9 := fun j u =>
  if h : u.val < 5 then inverseBlock 0 j ⟨u.val,h⟩ else 0
private def rightBlock : Matrix (Fin 10) (Fin 5) F9 := fun u j =>
  if 5 ≤ u.val then inverseBlock 251 j ⟨u.val-5,by omega⟩ else 0

private def f9PowHS (a : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => f9Mul (f9PowHS a n) a

private theorem f9OfNat_powHS (a n : Nat) : f9OfNat a ^ n = f9OfNat (f9PowHS a n) := by
  induction n with
  | zero => exact f9OfNat_one.symm
  | succ n ih => rw [pow_succ, ih, f9OfNat_mul]; rfl

private def gCode (u j : Nat) : Nat :=
  if u < 9 then f9PowHS u j else if j == 4 then 1 else 0

private def leftBlockCode (j u : Nat) : Nat :=
  if u < 5 then Data.inverse (5 * j + u) % 9 else 0

private def rightBlockCode (u j : Nat) : Nat :=
  if 5 ≤ u then Data.inverse (25 * 251 + 5 * j + (u - 5)) % 9 else 0

private theorem base_eq_gCode (u : Fin 10) (j : Fin 5) :
    base u j = f9OfNat (gCode u.val j.val) := by
  by_cases hu : u.val < 9
  · have h1 : base u j = node ⟨u.val, hu⟩ ^ j.val := by
      simp only [base, hu, ↓reduceDIte]
      fin_cases j <;> simp [pow_zero, pow_one, sq]
    rw [h1]
    simp only [gCode, hu, ↓reduceIte, node, fin9ToF9_eq_f9OfNat, f9OfNat_powHS]
  · simp only [base, gCode, hu, ↓reduceDIte, ↓reduceIte]
    fin_cases j <;> rfl

private theorem leftBlock_eq_code (j : Fin 5) (u : Fin 10) :
    leftBlock j u = f9OfNat (leftBlockCode j.val u.val) := by
  by_cases hu : u.val < 5
  · simp only [leftBlock, leftBlockCode, inverseBlock, hu, ↓reduceDIte, ↓reduceIte,
      node, fin9ToF9_eq_f9OfNat, Fin.val_ofNat, Fin.val_zero, Nat.mul_zero, Nat.zero_add]
  · simp only [leftBlock, leftBlockCode, hu, ↓reduceDIte, ↓reduceIte, f9OfNat_zero]

private theorem rightBlock_eq_code (u : Fin 10) (j : Fin 5) :
    rightBlock u j = f9OfNat (rightBlockCode u.val j.val) := by
  by_cases hu : 5 ≤ u.val
  · simp only [rightBlock, rightBlockCode, inverseBlock, hu, ↓reduceIte,
      node, fin9ToF9_eq_f9OfNat, Fin.val_ofNat]
    rfl
  · simp only [rightBlock, rightBlockCode, hu, ↓reduceIte, f9OfNat_zero]

private def checkSelfDual : Bool :=
  allBelow (fun i => allBelow (fun j =>
    f9SumAux (fun u => f9Mul (gCode u i) (gCode u j)) 10 == 0) 5) 5

private theorem checkSelfDual_ok : checkSelfDual = true := rfl

private theorem self_dual : Gᵀ * G = 0 := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply]
  have hsum : (∑ u : Fin 10, Gᵀ i u * G u j) =
      f9OfNat (f9SumAux (fun u => f9Mul (gCode u i.val) (gCode u j.val)) 10) := by
    refine f9OfNat_sum_fin _ _ fun u => ?_
    rw [Matrix.transpose_apply]
    simp only [G, base_eq_gCode, f9OfNat_mul]
  have hSelfDualI := allBelow_spec checkSelfDual_ok i.isLt
  have hcB := allBelow_spec hSelfDualI j.isLt
  have hc := beq_iff_eq.mp hcB
  rw [hsum, hc, f9OfNat_zero]; rfl

private def checkBlockId : Bool :=
  allBelow (fun i => allBelow (fun j =>
    f9Add
      (f9SumAux (fun k => f9Mul (gCode i k) (leftBlockCode k j)) 5)
      (f9SumAux (fun k => f9Mul (rightBlockCode i k) (gCode j k)) 5) ==
    (if i == j then 1 else 0)) 10) 10

private theorem checkBlockId_ok : checkBlockId = true := rfl

private theorem block_identity : G * leftBlock + rightBlock * Gᵀ = 1 := by
  apply Matrix.ext
  intro i j
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.one_apply]
  have h1 : (∑ k : Fin 5, G i k * leftBlock k j) =
      f9OfNat (f9SumAux (fun k => f9Mul (gCode i.val k) (leftBlockCode k j.val)) 5) := by
    refine f9OfNat_sum_fin _ _ fun k => ?_
    simp only [G, base_eq_gCode, leftBlock_eq_code, f9OfNat_mul]
  have h2 : (∑ k : Fin 5, rightBlock i k * Gᵀ k j) =
      f9OfNat (f9SumAux (fun k => f9Mul (rightBlockCode i.val k) (gCode j.val k)) 5) := by
    refine f9OfNat_sum_fin _ _ fun k => ?_
    rw [Matrix.transpose_apply]
    simp only [G, rightBlock_eq_code, base_eq_gCode, f9OfNat_mul]
  have hBlockIdI := allBelow_spec checkBlockId_ok i.isLt
  have hcB := allBelow_spec hBlockIdI j.isLt
  have hc := beq_iff_eq.mp hcB
  rw [h1, h2, f9OfNat_add, hc]
  by_cases hij : i = j
  · have hb : (i.val == j.val) = true := beq_iff_eq.mpr (congrArg Fin.val hij)
    rw [ite_eq_left hij, ite_eq_left hb, f9OfNat_one]
  · have hb : (i.val == j.val) = false := beq_false_of_ne (fun h => hij (Fin.ext h))
    rw [ite_eq_right hij, hb, ite_eq_right (by simp), f9OfNat_zero]

private def generator (φ : F9 →+* K) := G.map φ

/-- The parity-check coordinates of an arbitrary height on the ten labels. -/
def syndrome (φ : F9 →+* K) (h : Fin 10 → K) : Fin 5 → K :=
  (generator φ)ᵀ.mulVec h

private theorem transpose_map (φ : F9 →+* K) : Gᵀ.map φ = (generator φ)ᵀ := rfl

private theorem self_dual_map (φ : F9 →+* K) : (generator φ)ᵀ * generator φ = 0 := by
  have he := congrArg (fun M : Matrix (Fin 5) (Fin 5) F9 => M.map φ) self_dual
  simpa only [Matrix.map_mul, transpose_map, Matrix.map_zero, map_zero, generator] using he

private theorem reconstruction (φ : F9 →+* K) (h : Fin 10 → K) :
    (generator φ).mulVec ((leftBlock.map φ).mulVec h) +
      (rightBlock.map φ).mulVec (syndrome φ h) = h := by
  have he := congrArg (fun M : Matrix (Fin 10) (Fin 10) F9 => M.map φ) block_identity
  have hm : generator φ * leftBlock.map φ + rightBlock.map φ * (generator φ)ᵀ = 1 := by
    change ((G * leftBlock + rightBlock * Gᵀ).map φ) = (1 : Matrix _ _ F9).map φ at he
    have hAdd (A B : Matrix (Fin 10) (Fin 10) F9) :
        (A + B).map φ = A.map φ + B.map φ := by
      apply Matrix.ext; intro i j; exact map_add φ (A i j) (B i j)
    rw [hAdd, Matrix.map_mul, Matrix.map_mul, transpose_map] at he
    simpa [generator] using he
  rw [syndrome, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec, hm, Matrix.one_mulVec]

private theorem zero_syndrome (φ : F9 →+* K) (h : Fin 10 → K) :
    syndrome φ h = 0 ↔ ∃ c, h = (generator φ).mulVec c := by
  constructor
  · intro hz
    refine ⟨(leftBlock.map φ).mulVec h, ?_⟩
    simpa only [hz, Matrix.mulVec_zero, add_zero] using (reconstruction φ h).symm
  · rintro ⟨c,rfl⟩
    rw [syndrome, Matrix.mulVec_mulVec, self_dual_map, Matrix.zero_mulVec]

private def pole (φ : F9 →+* K) (s : K) (u : Fin 10) : K :=
  if hu : u.val < 9 then (φ (node ⟨u.val,hu⟩) - s)⁻¹ else 0

private theorem generator_apply (φ : F9 →+* K) (c : Fin 5 → K) (u : Fin 10) :
    (generator φ).mulVec c u = ∑ j, c j * φ (base u j) := by
  change (∑ j, φ (base u j) * c j) = _
  simp only [mul_comm]

private theorem proportional (φ : F9 →+* K) (h g : Fin 10 → K) (a : K) :
    syndrome φ h = a • syndrome φ g ↔
      ∃ c : Fin 5 → K, ∀ u, h u = (∑ j, c j * φ (base u j)) + a * g u := by
  have he : syndrome φ (h - a • g) = syndrome φ h - a • syndrome φ g := by
    simp [syndrome, Matrix.mulVec_sub, Matrix.mulVec_smul]
  rw [← sub_eq_zero, ← he, zero_syndrome]
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨c,fun u => ?_⟩
    have e := congrFun hc u
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,generator_apply] at e
    exact sub_eq_iff_eq_add.mp e
  · rintro ⟨c,hc⟩
    refine ⟨c,funext fun u => ?_⟩
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,generator_apply]
    exact sub_eq_iff_eq_add.mpr (hc u)

private def powerSum (n : ℕ) : F9 := ∑ i : Fin 9, node i ^ n

private def checkPowerSumBase : Bool :=
  allBelow (fun j =>
    f9SumAux (fun i => f9PowHS i j) 9 == if j == 8 then f9Neg 1 else 0) 9

private theorem checkPowerSumBase_ok : checkPowerSumBase = true := rfl

private theorem powerSum_base : ∀ j : Fin 9,
    powerSum j.val = if j.val = 8 then -1 else 0 := by
  intro j
  have hsum : powerSum j.val = f9OfNat (f9SumAux (fun i => f9PowHS i j.val) 9) := by
    unfold powerSum
    refine f9OfNat_sum_fin _ _ fun i => ?_
    simp only [node, fin9ToF9_eq_f9OfNat, f9OfNat_powHS]
  have hcB := allBelow_spec checkPowerSumBase_ok j.isLt
  have hc := beq_iff_eq.mp hcB
  rw [hsum, hc]
  by_cases hj : j.val = 8
  · have hb : (j.val == 8) = true := beq_iff_eq.mpr hj
    rw [ite_eq_left hj, ite_eq_left hb, ← f9OfNat_neg, f9OfNat_one]
  · have hb : (j.val == 8) = false := beq_false_of_ne hj
    rw [ite_eq_right hj, hb, ite_eq_right (by simp), f9OfNat_zero]

private def raw (φ : F9 →+* K) (s : K) (j : ℕ) : K :=
  ∑ i : Fin 9, φ (node i) ^ j * (φ (node i) - s)⁻¹

private theorem raw_step (φ : F9 →+* K) {s : K} (hs : ∀ x, s ≠ φ x) (j : ℕ) :
    raw φ s (j+1) = φ (powerSum j) + s * raw φ s j := by
  simp only [raw, powerSum, map_sum, map_pow, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  field_simp [sub_ne_zero.mpr (hs _).symm]
  ring

private theorem raw_geometric (φ : F9 →+* K) {s : K} (hs : ∀ x, s ≠ φ x) (j : ℕ) (hj : j ≤ 8) :
    raw φ s j = raw φ s 0 * s ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hp := powerSum_base ⟨j,by omega⟩
    change powerSum j = _ at hp
    simp [show j ≠ 8 by omega] at hp
    rw [raw_step φ hs, hp, map_zero, zero_add, ih (by omega), pow_succ]
    ring

private theorem raw_nonzero (φ : F9 →+* K) {s : K} (hs : ∀ x, s ≠ φ x) : raw φ s 0 ≠ 0 := by
  have he : raw φ s 9 = raw φ s 1 := by
    apply sum_congr rfl
    intro i _
    rw [← map_pow, (show ∀ x : F9, x ^ 9 = x by decide) (node i), pow_one]
  have h8 := powerSum_base 8
  change powerSum 8 = -1 at h8
  rw [raw_step φ hs 8, h8, raw_geometric φ hs 8 (by omega),
    raw_geometric φ hs 1 (by omega)] at he
  intro hz
  simp [hz] at he

private theorem base_affine : ∀ (i : Fin 9) (j : Fin 5), base i.castSucc j = node i ^ j.val := by
  intro i j
  simp only [base, Fin.val_castSucc, i.isLt, ↓reduceDIte]
  fin_cases j <;> simp [pow_zero, pow_one, sq]

private theorem pole_syndrome (φ : F9 →+* K) {s : K} (hs : ∀ x, s ≠ φ x) (j : Fin 5) :
    syndrome φ (pole φ s) j = raw φ s 0 * s ^ j.val := by
  rw [← raw_geometric φ hs j.val (by omega)]
  change (∑ i : Fin 10, φ (base i j) * pole φ s i) = _
  rw [Fin.sum_univ_castSucc]
  simp only [pole, Fin.val_last, lt_self_iff_false, ↓reduceDIte, mul_zero, add_zero,
    Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, base_affine, map_pow, raw]

/-- A reciprocal class is exactly a projective syndrome at a quartic point
with parameter outside the subfield. This also holds for arbitrary heights
before imposing the arc condition. -/
theorem reciprocalClass_iff_syndrome (φ : F9 →+* K) (h : Fin 10 → K) :
    ReciprocalClass φ h ↔ ∃ s : K, (∀ x : F9, s ≠ φ x) ∧
      ∃ b : K, b ≠ 0 ∧ ∀ j : Fin 5, syndrome φ h j = b * s ^ j.val := by
  constructor
  · rintro ⟨s,hs,a,ha,c,hc⟩
    have he := (proportional φ h (pole φ s) a).mpr ⟨c,hc⟩
    refine ⟨s,hs,a * raw φ s 0,mul_ne_zero ha (raw_nonzero φ hs),fun j => ?_⟩
    rw [he,Pi.smul_apply,smul_eq_mul,pole_syndrome φ hs,mul_assoc]
  · rintro ⟨s,hs,b,hb,hv⟩
    let a := b / raw φ s 0
    have ha : a ≠ 0 := div_ne_zero hb (raw_nonzero φ hs)
    have he : syndrome φ h = a • syndrome φ (pole φ s) := by
      funext j
      rw [Pi.smul_apply,smul_eq_mul,pole_syndrome φ hs,hv, ← mul_assoc]
      simp [a, raw_nonzero φ hs]
    obtain ⟨c,hc⟩ := (proportional φ h _ a).mp he
    exact ⟨s,hs,a,ha,c,hc⟩

/-- Homogeneous catalecticant of the syndromes, including the coordinate at infinity. -/
def hankel (φ : F9 →+* K) (h : Fin 10 → K) : Matrix (Fin 3) (Fin 3) K :=
  fun i j => syndrome φ h ⟨i.val+j.val, by omega⟩

private theorem rational_syndrome_excluded (φ : F9 →+* K) (h : Fin 10 → K)
    (ha : IsArc (normalLift φ h)) (u : Fin 10) (a : K) :
    syndrome φ h ≠ fun j => a * φ (base u j) := by
  classical
  intro he
  have hs : syndrome φ (Pi.single u 1) = fun j => φ (base u j) := by
    funext j
    change (∑ i : Fin 10, φ (base i j) * (Pi.single u 1 : Fin 10 → K) i) = _
    simp [Pi.single_apply]
  have he' : syndrome φ h = a • syndrome φ (Pi.single u 1) := by
    rw [he,hs]; rfl
  obtain ⟨c,hc⟩ := (proportional φ h _ a).mp he'
  let idx (i : Fin 6) := u.succAbove (i.castLE (by decide : 6 ≤ 9))
  have hidx : Function.Injective idx := by
    intro i j hij
    have hh : i.castLE (by decide : 6 ≤ 9) = j.castLE (by decide : 6 ≤ 9) := u.succAbove_right_injective hij
    exact Fin.ext (congrArg (Fin.val (n := 9)) hh)
  let M : Matrix (Fin 6) (Fin 6) K := Matrix.of (fun r => normalLift φ h (idx r).succ)
  have hd : M.det ≠ 0 := ha _ ((Fin.succ_injective 10).comp hidx)
  let v : Fin 6 → K := Fin.cons 1 (-c)
  have hv : M.mulVec v = 0 := by
    funext r
    change (∑ j : Fin 6, normalLift φ h (idx r).succ j * v j) = 0
    rw [Fin.sum_univ_succ]
    simp only [normalLift, Fin.cons_succ, Fin.cons_zero, v, Pi.neg_apply, mul_one,
      mul_neg, sum_neg_distrib]
    have hn := Fin.succAbove_ne u ((r : Fin 6).castLE (by decide : 6 ≤ 9))
    have he := hc (idx r)
    simp only [Pi.single_eq_of_ne (show idx r ≠ u from hn), mul_zero, add_zero] at he
    rw [he]
    simp [mul_comm]
  have he := congrFun (Matrix.eq_zero_of_mulVec_eq_zero hd hv) (0 : Fin 6)
  exact one_ne_zero (show (1 : K) = 0 from he)

private theorem hankel_minors {M : Matrix (Fin 3) (Fin 3) K} (hr : M.rank ≤ 1)
    (i k j l : Fin 3) : M i j * M k l = M i l * M k j := by
  let A := M.submatrix ![i,k] ![j,l]
  have hle := M.rank_submatrix_le ![i,k] ![j,l]
  have hz : A.det = 0 := by
    by_contra hc
    have he := Matrix.rank_of_det_ne_zero hc
    change A.rank ≤ M.rank at hle
    exact (by omega : ¬ 2 ≤ 1) (calc 2 = A.rank := he.symm
                                     _ ≤ M.rank := hle
                                     _ ≤ 1 := hr)
  rw [Matrix.det_fin_two] at hz
  exact sub_eq_zero.mp hz

/-- Four explicit catalecticant relations characterize the quartic on admissible heights. -/
theorem reciprocalClass_of_syndrome_minors (φ : F9 →+* K) (h : Fin 10 → K)
    (ha : IsArc (normalLift φ h)) :
    let z := syndrome φ h
    z 0 * z 2 = z 1 * z 1 → z 0 * z 3 = z 2 * z 1 →
      z 0 * z 4 = z 2 * z 2 → z 2 * z 4 = z 3 * z 3 → ReciprocalClass φ h := by
  intro z e2 e3 e4 e24
  apply (reciprocalClass_iff_syndrome φ h).mpr
  have h0 : z 0 ≠ 0 := by
    intro hz
    have z1 : z 1 = 0 := by simpa [hz] using e2.symm
    have z2 : z 2 = 0 := by simpa [hz] using e4.symm
    have z3 : z 3 = 0 := by simpa [z2] using e24.symm
    apply rational_syndrome_excluded φ h ha 9 (z 4)
    funext j
    change z j = _
    fin_cases j <;> simp [base,hz,z1,z2,z3]
  let s := z 1 / z 0
  have hs1 : z 1 = z 0 * s := by dsimp [s]; field_simp
  have hs2 : z 2 = z 0 * s^2 := by
    apply mul_left_cancel₀ h0
    rw [e2, hs1]; ring
  have hs3 : z 3 = z 0 * s^3 := by
    apply mul_left_cancel₀ h0
    rw [e3, hs2, hs1]; ring
  have hs4 : z 4 = z 0 * s^4 := by
    apply mul_left_cancel₀ h0
    rw [e4, hs2]; ring
  have hv (j : Fin 5) : z j = z 0 * s^j.val := by
    fin_cases j
    · simp
    · simpa using hs1
    · exact hs2
    · exact hs3
    · exact hs4
  refine ⟨s,?_,z 0,h0,hv⟩
  intro x hx
  obtain ⟨u,hu⟩ : ∃ u : Fin 9, node u = x :=
    ⟨⟨f9ToNat x, f9ToNat_lt x⟩, by rw [node, fin9ToF9_eq_f9OfNat, f9OfNat_toNat]⟩
  apply rational_syndrome_excluded φ h ha u.castSucc (z 0)
  funext j
  rw [base_affine,hu,map_pow,← hx]
  exact hv j

private theorem reciprocal_of_rank_le_one (φ : F9 →+* K) (h : Fin 10 → K)
    (ha : IsArc (normalLift φ h)) (hr : (hankel φ h).rank ≤ 1) : ReciprocalClass φ h :=
  reciprocalClass_of_syndrome_minors φ h ha (hankel_minors hr 0 1 0 1)
    (hankel_minors hr 0 1 0 2) (hankel_minors hr 0 2 0 2) (hankel_minors hr 1 2 1 2)

/-- For an admissible full normal lift, reciprocal classes are exactly the heights
whose catalecticant has matrix rank one, over arbitrary extension fields. -/
theorem reciprocalClass_iff_hankel_rank_one (φ : F9 →+* K) (h : Fin 10 → K)
    (ha : IsArc (normalLift φ h)) : ReciprocalClass φ h ↔ (hankel φ h).rank = 1 := by
  rw [reciprocalClass_iff_syndrome]
  constructor
  · rintro ⟨s,_,b,hb,hv⟩
    let M := hankel φ h
    have he : M = Matrix.vecMulVec (fun i : Fin 3 => b*s^i.val) (fun j : Fin 3 => s^j.val) := by
      apply Matrix.ext; intro i j
      change syndrome φ h _ = _
      rw [hv]
      simp [Matrix.vecMulVec, pow_add,mul_assoc]
    apply le_antisymm
    · change M.rank ≤ 1
      rw [he]
      exact Matrix.rank_vecMulVec_le _ _
    · let p (_ : Fin 1) : Fin 3 := 0
      have hdet : (M.submatrix p p).det ≠ 0 := by
        rw [Matrix.det_fin_one]
        change syndrome φ h 0 ≠ 0
        simpa [hv] using hb
      have hm := Matrix.rank_of_det_ne_zero hdet
      exact calc 1 = (M.submatrix p p).rank := hm.symm
                 _ ≤ M.rank := M.rank_submatrix_le p p
  · exact fun hr => (reciprocalClass_iff_syndrome φ h).mp (reciprocal_of_rank_le_one φ h ha hr.le)

/-- The mixed pencil drops exactly on the secant cubic for admissible GF(81) heights. -/
def FullNormalMixedCubic.Statement : Prop :=
  ∀ (φ : F9 →+* GaloisField 3 4) (h : Fin 10 → GaloisField 3 4),
    IsArc (normalLift φ h) →
      ((∃ x, InHeightPencil (normalLift φ h) 0 pivot x ∧ ∃ C, C.card = 5 ∧ 0 ∉ C ∧ x C ≠ 0) ↔
        (hankel φ h).det = 0)

/-- On the smooth part of the secant cubic, the noncentral four-faces and
two disjoint centered triples already detect every nonzero five-set weight. -/
def FullNormalTwoTriple.Statement : Prop :=
  ∀ (φ : F9 →+* GaloisField 3 4) (h : Fin 10 → GaloisField 3 4),
    IsArc (normalLift φ h) → (hankel φ h).rank = 2 →
      ∀ y : Finset (Fin 11) → GaloisField 3 4,
        (∀ S U : Finset (Fin 11), S.card = 4 → U.card = 2 → Disjoint S U →
          (0 ∉ S ∨ S = {0,1,2,3} ∨ S = {0,4,5,6}) →
          ∑ i ∈ univ \ S, y (insert i S) * ∏ u ∈ U,
            detRow (normalLift φ h) u (insert i S) = 0) →
        ∀ C, C.card = 5 → y C = 0

/-- The two finite certificate targets jointly give necessity of the reciprocal condition. -/
theorem reciprocal_of_compression (hc : FullNormalMixedCubic.Statement)
    (ht : FullNormalTwoTriple.Statement) (φ : F9 →+* GaloisField 3 4)
    (h : Fin 10 → GaloisField 3 4) (ha : IsArc (normalLift φ h))
    (hy : ∃ y, InChowdhuryLeftKernel (normalLift φ h) 2 y ∧ ∃ C, C.card = 5 ∧ y C ≠ 0) :
    ReciprocalClass φ h := by
  classical
  obtain ⟨y,hy,C,hC,hne⟩ := hy
  let x := puncturedWeight (normalLift φ h) 0 y
  have hx : ∃ D, D.card = 5 ∧ 0 ∉ D ∧ x D ≠ 0 := by
    by_contra! hz
    exact hne (puncturedWeight_detects ha (by decide) 0 hy hz C hC)
  have hd := (hc φ h ha).mp ⟨x, puncturedWeight_mem ha (by decide) 0 pivot_ok hy, hx⟩
  let M := hankel φ h
  have hle : M.rank ≤ 3 := M.rank_le_card_width
  have hr3 : M.rank ≠ 3 := by
    intro hr
    have hu := Matrix.mulVec_surjective_iff_isUnit.mp (Matrix.mulVec_surjective_iff_rank_eq_card.mpr hr)
    exact (M.isUnit_iff_isUnit_det.mp hu).ne_zero hd
  have hr2 : M.rank ≠ 2 := by
    intro hr
    exact hne (ht φ h ha hr y (fun S U hs hu hd _ => hy S U hs hu hd) C hC)
  exact reciprocal_of_rank_le_one φ h ha (by change M.rank ≤ 1; omega)

/-- Restricted parent rigidity for every admissible height, quantified before quotienting. -/
def FullNormalHeightRigidity.Statement : Prop :=
  ∀ (φ : F9 →+* GaloisField 3 4) (h : Fin 10 → GaloisField 3 4),
    IsArc (normalLift φ h) →
      ((∃ y, InChowdhuryLeftKernel (normalLift φ h) 2 y ∧ ∃ C, C.card = 5 ∧ y C ≠ 0) ↔
        ReciprocalClass φ h)

/-- The two compressed finite-field problems suffice for full normal height rigidity. -/
theorem fullNormalHeightRigidity_of_compression (hc : FullNormalMixedCubic.Statement)
    (ht : FullNormalTwoTriple.Statement) : FullNormalHeightRigidity.Statement := by
  intro φ h ha
  refine ⟨reciprocal_of_compression hc ht φ h ha, fun hr => ?_⟩
  obtain ⟨y,hn,hy⟩ := (reciprocal_has_kernel φ h hr).2.2
  exact ⟨y,hy,hn⟩

end TruthMines.FanSubfieldObstruction.NrcSecant
