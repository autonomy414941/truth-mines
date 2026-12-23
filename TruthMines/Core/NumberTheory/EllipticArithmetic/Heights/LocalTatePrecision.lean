module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.LocalTateCorrection
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Index

/-!
# Finite precision for local Kummer duplication

The input consists of proper residue classes in the integer ring of the
specified finite completion. Exact division by the uniformizer loses
exactly the number of powers divided out, and is independent of lifts.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

open WeierstrassCurve TateKummer Function
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open scoped Classical BigOperators

set_option autoImplicit false

variable {A : Type*} [Field A] [NumberField A] (v : FinPlace A)

local notation "K" => v.place.Completion
local notation "O" => integers K

/-- The fixed normalized uniformizer, regarded as an integer of the local field. -/
noncomputable def tateUniformizer : O :=
  ⟨(v.uniformizer : K), mem_integers.mpr (by
    have h := v.norm_eq v.uniformizer
    rw [v.ord_uniformizer, zpow_neg_one] at h
    rw [h]
    exact inv_le_one_of_one_le₀ v.one_lt_step.le)⟩

/-- Radius of the n-th power of the fixed uniformizer. -/
theorem norm_tateUniformizer_pow (n : ℕ) :
    ‖((tateUniformizer v : K) ^ n)‖ = v.step ^ (-(n : ℤ)) := by
  have h : ‖(tateUniformizer v : K)‖ = v.step ^ (-1 : ℤ) := by
    change ‖(v.uniformizer : K)‖ = _
    simpa only [v.ord_uniformizer] using v.norm_eq v.uniformizer
  rw [norm_pow, h, ← zpow_natCast, ← zpow_mul]
  congr 1
  ring

/-- The principal ideal of the precision modulus, including precision zero. -/
noncomputable def tatePrecisionIdeal (n : ℕ) : Ideal O :=
  Ideal.span {(tateUniformizer v)^n}

/-- Residue classes of local integers given to precision n. -/
abbrev TateResidue (n : ℕ) := O ⧸ tatePrecisionIdeal v n

/-- The given digit modulus is exactly the corresponding power of the
maximal ideal in the completed field's integer ring. -/
theorem tatePrecisionIdeal_eq_maximalIdeal_pow (n : ℕ) :
    tatePrecisionIdeal v n = (IsLocalRing.maximalIdeal O)^n := by
  have hGen : Ideal.span ({tateUniformizer v} : Set O) = IsLocalRing.maximalIdeal O := by
    ext a
    rw [mem_span_iff_norm_le,mem_maximalIdeal_iff_norm]
    have hc : ‖(tateUniformizer v : K)‖ = v.step ^ (-1 : ℤ) := by
      simpa only [pow_one,Int.natCast_one] using norm_tateUniformizer_pow v 1
    change ‖(a : K)‖ ≤ ‖(tateUniformizer v : K)‖ ↔ ‖(a : K)‖ < 1
    rw [hc]
    constructor
    · intro h
      have hp : v.step ^ (-1 : ℤ) < 1 := by
        rw [zpow_neg_one]
        exact inv_lt_one_of_one_lt₀ v.one_lt_step
      exact h.trans_lt hp
    · intro h
      by_cases ha : (a : K) = 0
      · rw [ha,norm_zero]
        exact zpow_nonneg v.step_pos.le _
      obtain ⟨j,hj⟩ := v.norm_eq_step ha
      rw [hj,← zpow_zero v.step,zpow_lt_zpow_iff_right₀ v.one_lt_step] at h
      rw [hj,zpow_le_zpow_iff_right₀ v.one_lt_step]
      omega
  rw [← hGen,Ideal.span_singleton_pow]
  rfl

/-- All of the residue rings used by the precision loop are finite. -/
theorem finite_tateResidue (n : ℕ) : Finite (TateResidue v n) := by
  change Finite (O ⧸ tatePrecisionIdeal v n)
  rw [tatePrecisionIdeal_eq_maximalIdeal_pow]
  let M := IsLocalRing.maximalIdeal O
  let : Finite (O ⧸ M) := inferInstanceAs (Finite (res K))
  have hM : M.FG := IsNoetherian.noetherian M
  exact Ideal.finite_quotient_pow hM n

/-- Reduce a local integer to the specified precision. -/
noncomputable def tateReduce (n : ℕ) : O →+* TateResidue v n :=
  Ideal.Quotient.mk (tatePrecisionIdeal v n)

/-- Congruence to a fixed number of digits is the matching norm ball. -/
theorem tateReduce_eq_iff_norm_le (n : ℕ) (a b : O) :
    tateReduce v n a = tateReduce v n b ↔ ‖(a : K) - (b : K)‖ ≤ v.step ^ (-(n : ℤ)) := by
  rw [← sub_eq_zero, ← map_sub]
  change Ideal.Quotient.mk (tatePrecisionIdeal v n) (a-b) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, tatePrecisionIdeal, mem_span_iff_norm_le]
  change ‖(a : K) - (b : K)‖ ≤ ‖(tateUniformizer v : K)^n‖ ↔ _
  rw [norm_tateUniformizer_pow]

/-- Increasing precision shrinks the defining principal ideal. -/
theorem tatePrecisionIdeal_antitone {k n : ℕ} (h : k ≤ n) :
    tatePrecisionIdeal v n ≤ tatePrecisionIdeal v k := by
  rw [tatePrecisionIdeal, tatePrecisionIdeal, Ideal.span_singleton_le_iff_mem,
    Ideal.mem_span_singleton]
  exact pow_dvd_pow (tateUniformizer v) h

/-- Forget the upper digits of a local residue class. -/
noncomputable def tateLowerPrecision {k n : ℕ} (h : k ≤ n) :
    TateResidue v n →+* TateResidue v k :=
  Ideal.Quotient.lift (tatePrecisionIdeal v n) (tateReduce v k)
    (fun _ ha ↦ (Ideal.Quotient.eq_zero_iff_mem).mpr (tatePrecisionIdeal_antitone v h ha))

@[simp]
theorem tateLowerPrecision_tateReduce {k n : ℕ} (h : k ≤ n) (a : O) :
    tateLowerPrecision v h (tateReduce v n a) = tateReduce v k a := rfl

/-- Multiplication by π^e from precision n to precision n+e. This is
a well-defined injection of residue *sets*, not a ring homomorphism. -/
noncomputable def tatePrecisionScale (n e : ℕ) (a : TateResidue v n) : TateResidue v (n+e) :=
  tateReduce v (n+e) ((tateUniformizer v)^e * (Ideal.Quotient.mk_surjective a).choose)

private theorem tateScale_iff_congruent (n e : ℕ) (a b : O) :
    tateReduce v (n+e) ((tateUniformizer v)^e*a) =
      tateReduce v (n+e) ((tateUniformizer v)^e*b) ↔
    tateReduce v n a = tateReduce v n b := by
  rw [tateReduce_eq_iff_norm_le, tateReduce_eq_iff_norm_le]
  change ‖(tateUniformizer v : K)^e * (a : K) - (tateUniformizer v : K)^e * (b : K)‖ ≤ _ ↔ _
  rw [← mul_sub, norm_mul, norm_tateUniformizer_pow]
  have he : 0 < v.step ^ (-(e : ℤ)) := zpow_pos v.step_pos _
  rw [Nat.cast_add, neg_add, zpow_add₀ v.step_pos.ne', mul_comm (v.step ^ (-(n : ℤ))),
    mul_le_mul_iff_of_pos_left he]

@[simp]
theorem tatePrecisionScale_tateReduce (n e : ℕ) (a : O) :
    tatePrecisionScale v n e (tateReduce v n a) =
      tateReduce v (n+e) ((tateUniformizer v)^e * a) := by
  apply (tateScale_iff_congruent v n e _ a).mpr
  exact (Ideal.Quotient.mk_surjective (tateReduce v n a)).choose_spec

theorem tatePrecisionScale_injective (n e : ℕ) :
    Injective (tatePrecisionScale v n e) := by
  intro a b hab
  obtain ⟨x, rfl⟩ := (Ideal.Quotient.mk_surjective (I := tatePrecisionIdeal v n)) a
  obtain ⟨y, rfl⟩ := (Ideal.Quotient.mk_surjective (I := tatePrecisionIdeal v n)) b
  change tatePrecisionScale v n e (tateReduce v n x) =
    tatePrecisionScale v n e (tateReduce v n y) at hab
  change tateReduce v n x = tateReduce v n y
  simpa only [tatePrecisionScale_tateReduce, tateScale_iff_congruent] using hab

/-- Exact division on the image of the precision-raising scaling map.
Search the smaller finite ring for the unique quotient. The sum is zero
outside the image, a case which does not occur on genuine input. -/
noncomputable def tatePrecisionDivide (n e : ℕ) (z : TateResidue v (n+e)) : TateResidue v n := by
  letI : Finite (TateResidue v n) := finite_tateResidue v n
  letI : Fintype (TateResidue v n) := Fintype.ofFinite _
  exact ∑ y ∈ Finset.univ.filter (fun y ↦ tatePrecisionScale v n e y = z), y

@[simp]
theorem tatePrecisionDivide_tateReduce (n e : ℕ) (a : O) :
    tatePrecisionDivide v n e (tateReduce v (n+e) ((tateUniformizer v)^e*a)) =
      tateReduce v n a := by
  rw [← tatePrecisionScale_tateReduce]
  let : Finite (TateResidue v n) := finite_tateResidue v n
  let : Fintype (TateResidue v n) := Fintype.ofFinite _
  have h : Finset.univ.filter (fun y ↦
      tatePrecisionScale v n e y = tatePrecisionScale v n e (tateReduce v n a)) =
      {tateReduce v n a} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact (tatePrecisionScale_injective v n e).eq_iff
  change (∑ y ∈ Finset.univ.filter (fun y ↦
      tatePrecisionScale v n e y = tatePrecisionScale v n e (tateReduce v n a)), y) = _
  rw [h,Finset.sum_singleton]

/-- The input is a primitive integral scalar representative of the actual
Kummer point, with either one of its two coordinates a unit. -/
def IsPrimitiveKummerRep {W : WeierstrassCurve K} (P : W.toAffine.Point)
    (X : Fin 2 → O) : Prop :=
  (∃ a : K, a ≠ 0 ∧ (fun i ↦ (X i : K)) = a • P.xRep) ∧
    radius (NormedField.toAbsoluteValue K) (fun i ↦ (X i : K)) = 1

/-- Common divisibility of the two residue coordinates by the specified
power, tested without choosing any lifts. -/
def tateResidueDivisible {n : ℕ} (X : Fin 2 → TateResidue v n) (k : ℕ) : Prop :=
  ∃ hk : k ≤ n, ∀ i, tateLowerPrecision v hk (X i) = 0

private theorem tateResidueDivisible_tateReduce {n : ℕ} (X : Fin 2 → O) (k : ℕ) :
    tateResidueDivisible v (tateReduce v n ∘ X) k ↔
      k ≤ n ∧ radius (NormedField.toAbsoluteValue K) (fun i ↦ (X i : K)) ≤
        v.step ^ (-(k : ℤ)) := by
  unfold tateResidueDivisible
  simp only [Function.comp_apply, tateLowerPrecision_tateReduce]
  rw [radius_fin_two, max_le_iff]
  simp only [← map_zero (tateReduce v k), tateReduce_eq_iff_norm_le, ZeroMemClass.coe_zero,
    sub_zero]
  constructor
  · rintro ⟨h, hx⟩
    exact ⟨h, hx 0, hx 1⟩
  · rintro ⟨h, h0, h1⟩
    refine ⟨h, fun j ↦ ?_⟩
    fin_cases j
    · exact h0
    · exact h1

/-- Primitive Kummer representatives exist for every point, including
the identity: scale a maximal-norm coordinate to size one. -/
theorem exists_isPrimitiveKummerRep {W : WeierstrassCurve K} (P : W.toAffine.Point) :
    ∃ X : Fin 2 → O, IsPrimitiveKummerRep v P X := by
  let w := NormedField.toAbsoluteValue K
  obtain ⟨j, hj⟩ := radius_eq_value w P.xRep
  have hp := radius_pos w P.xRep_ne_zero
  let a := (P.xRep j)⁻¹
  have hj₀ : P.xRep j ≠ 0 := w.pos_iff.mp (hj ▸ hp)
  have hRad : radius w (a • P.xRep) = 1 := by
    rw [radius_smul, hj, map_inv₀, inv_mul_cancel₀ (w.ne_zero_iff.mpr hj₀)]
  let X (i : Fin 2) : O := ⟨(a • P.xRep) i, mem_integers.mpr
    ((Finite.le_ciSup (w ∘ (a • P.xRep)) i).trans_eq hRad)⟩
  exact ⟨X, ⟨a, inv_ne_zero hj₀, rfl⟩, hRad⟩

private theorem logDuplicationRatio_eq_of_kummerRep (W : WeierstrassCurve K)
    (P : W.toAffine.Point) {R : Fin 2 → K} (h : ∃ a : K, a ≠ 0 ∧ R = a • P.xRep) :
    let w := NormedField.toAbsoluteValue K
    logDuplicationRatio w W P = Real.log (radius w (duplicationLift W R)) -
      4 * Real.log (radius w R) := by
  obtain ⟨a,ha,rfl⟩ := h
  let w := NormedField.toAbsoluteValue K
  dsimp only
  rw [logDuplicationRatio_eq_log_radius_duplicationLift, duplicationLift_smul, radius_smul,
    radius_smul, w.map_pow]
  have ha' : w a ≠ 0 := w.ne_zero_iff.mpr ha
  rw [Real.log_mul (pow_ne_zero _ ha') (radius_pos _ (duplicationLift_xRep_ne_zero P)).ne',
    Real.log_mul ha' (radius_pos _ P.xRep_ne_zero).ne', Real.log_pow]
  ring

/-- The duplication loss on a primitive Kummer vector is precisely the
common uniformizer order of its two quartic outputs: their maximum norm
is the norm of that uniformizer power. After division by that power the
outputs are a primitive representative of the doubled point. -/
theorem tateDuplication_primitive_step (W : WeierstrassCurve K) [W.IsElliptic]
    [W.IsIntegral O] (P : W.toAffine.Point) {X : Fin 2 → O} (hX : IsPrimitiveKummerRep v P X) :
    let e := (discreteDuplicationLoss v W P).toNat
    let U := W.integralModel O
    let Z := duplicationLift U X
    radius (NormedField.toAbsoluteValue K) (fun i ↦ (Z i : K)) = v.step ^ (-(e : ℤ)) ∧
      ∃ Y : Fin 2 → O, IsPrimitiveKummerRep v ((2 : ℕ) • P) Y ∧
        Z = (tateUniformizer v)^e • Y := by
  let w := NormedField.toAbsoluteValue K
  let U := W.integralModel O
  let Z := duplicationLift U X
  let R (i : Fin 2) := (X i : K)
  let RK (i : Fin 2) := (Z i : K)
  let e := (discreteDuplicationLoss v W P).toNat
  have he : (e : ℤ) = discreteDuplicationLoss v W P :=
    Int.toNat_of_nonneg (discreteDuplicationLoss_bounds v W P).1
  have hMap : duplicationLift W R = RK := by
    have h := map_duplicationLift (algebraMap O K) U X
    have hU : U.map (algebraMap O K) = W := W.baseChange_integralModel_eq O
    rw [hU] at h
    exact h
  obtain ⟨b,hb,hbRep⟩ := duplicationLift_eq_smul_of_rep W hX.1
  change duplicationLift W R = _ at hbRep
  rw [hMap] at hbRep
  have hRK : RK ≠ 0 := hbRep ▸ smul_ne_zero hb ((2 : ℕ) • P).xRep_ne_zero
  have hlog := logDuplicationRatio_eq_of_kummerRep v W P hX.1
  change logDuplicationRatio w W P =
    Real.log (radius w (duplicationLift W R)) - 4 * Real.log (radius w R) at hlog
  have hRadR : radius w R = 1 := hX.2
  rw [hMap, hRadR, Real.log_one, mul_zero, sub_zero,
    logDuplicationRatio_eq_negative_loss, ← he] at hlog
  have hRadius : radius w RK = v.step ^ (-(e : ℤ)) := by
    apply Real.strictMonoOn_log.injOn (radius_pos _ hRK) (zpow_pos v.step_pos _)
    rw [← hlog, Real.log_zpow, Int.cast_neg]
  refine ⟨hRadius, ?_⟩
  let c : K := (tateUniformizer v : K)^e
  have hcNorm : ‖c‖ = v.step ^ (-(e : ℤ)) := norm_tateUniformizer_pow v e
  have hc₀ : c ≠ 0 := norm_pos_iff.mp (hcNorm ▸ zpow_pos v.step_pos _)
  have hi (i : Fin 2) : ‖RK i‖ ≤ ‖c‖ := by
    change w (RK i) ≤ ‖c‖
    rw [hcNorm, ← hRadius]
    exact Finite.le_ciSup (w ∘ RK) i
  let Y (i : Fin 2) : O := ⟨c⁻¹ * RK i, mem_integers.mpr (by
    have hcPos := norm_pos_iff.mpr hc₀
    rw [norm_mul, norm_inv]
    exact (mul_le_mul_of_nonneg_left (hi i) (inv_nonneg.mpr hcPos.le)).trans_eq
      (inv_mul_cancel₀ hcPos.ne'))⟩
  have hYRoll : (fun i ↦ (Y i : K)) = c⁻¹ • RK := rfl
  refine ⟨Y, ⟨?_, ?_⟩, ?_⟩
  · refine ⟨c⁻¹ * b, mul_ne_zero (inv_ne_zero hc₀) hb, ?_⟩
    rw [hYRoll, hbRep, smul_smul]
  · change radius w (fun i ↦ (Y i : K)) = 1
    rw [hYRoll, radius_smul, hRadius, ← hcNorm]
    change ‖c⁻¹‖ * ‖c‖ = 1
    rw [norm_inv, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc₀)]
  · funext i
    apply Subtype.ext
    change RK i = c * (c⁻¹ * RK i)
    rw [← mul_assoc, mul_inv_cancel₀ hc₀, one_mul]

/-- The largest detectable common power of the uniformizer, bounded by
the discriminant depth (d). On genuine input this recovers the exact
integer duplication loss. -/
noncomputable def tateResidueLoss {n : ℕ} (X : Fin 2 → TateResidue v n) (d : ℕ) : ℕ :=
  ((Finset.range (d+1)).filter (tateResidueDivisible v X)).sup id

private theorem tateResidueLoss_eq {n e d : ℕ} (Z : Fin 2 → O)
    (hd : e ≤ d) (hn : e ≤ n)
    (hZ : radius (NormedField.toAbsoluteValue K) (fun i ↦ (Z i : K)) = v.step ^ (-(e : ℤ))) :
    tateResidueLoss v (tateReduce v n ∘ Z) d = e := by
  have ht (k : ℕ) : tateResidueDivisible v (tateReduce v n ∘ Z) k ↔ k ≤ n ∧ k ≤ e := by
    rw [tateResidueDivisible_tateReduce, hZ, zpow_le_zpow_iff_right₀ v.one_lt_step,
      neg_le_neg_iff]
    norm_cast
  unfold tateResidueLoss
  apply le_antisymm
  · exact Finset.sup_le (fun k hk ↦ ((ht k).mp (Finset.mem_filter.mp hk).2).2)
  · exact Finset.le_sup (f := id) (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hd), (ht e).mpr ⟨hn,le_rfl⟩⟩)

/-- The finite-precision doubling loop. The equation coefficients and
the Kummer vector are given in the same residue ring. Evaluate the
quartics, detect the common power, divide exactly, and lower the
coefficient and vector precisions to the digits needed by the next
step. The fallback branch never occurs on genuine input. -/
noncomputable def finiteTateResiduePartial (d : ℕ) :
    (N : ℕ) → WeierstrassCurve (TateResidue v (N*d+1)) →
      (Fin 2 → TateResidue v (N*d+1)) → ℚ
  | 0, _, _ => 0
  | N+1, U, X =>
    let n := N*d+1
    let Z := duplicationLift U X
    let e := tateResidueLoss v Z d
    if h : e ≤ d then
      let hPrec : n+e ≤ (N+1)*d+1 := by
        dsimp [n]
        rw [Nat.succ_mul]
        omega
      let hCoeff : n ≤ (N+1)*d+1 := (Nat.le_add_right n e).trans hPrec
      let Y := tatePrecisionDivide v n e ∘ tateLowerPrecision v hPrec ∘ Z
      ((e : ℚ) + finiteTateResiduePartial d N (U.map (tateLowerPrecision v hCoeff)) Y)/4
    else 0

private theorem map_tateLowerPrecision_tateReduce (U : WeierstrassCurve O)
    {n m : ℕ} (h : n ≤ m) :
    (U.map (tateReduce v m)).map (tateLowerPrecision v h) = U.map (tateReduce v n) := by
  ext <;> simp

private theorem tateCorrectionPartial_succ (W : WeierstrassCurve K) (P : W.toAffine.Point) (N : ℕ) :
    finiteTateCorrectionPartial v W P (N+1) =
      ((discreteDuplicationLoss v W P : ℚ) + finiteTateCorrectionPartial v W ((2 : ℕ) • P) N)/4 := by
  unfold finiteTateCorrectionPartial
  rw [Finset.sum_range_succ']
  simp only [Nat.zero_add, pow_one, pow_zero, one_nsmul]
  have hShift (n : ℕ) :
      (1 / 4 : ℚ) ^ (n + 1 + 1) * discreteDuplicationLoss v W ((2 ^ (n+1) : ℕ) • P) =
        ((1 / 4 : ℚ) ^ (n + 1) * discreteDuplicationLoss v W ((2 ^ n : ℕ) • ((2 : ℕ) • P)))/4 := by
    rw [pow_succ' (2 : ℕ), mul_nsmul, pow_succ (1/4 : ℚ)]
    ring
  simp_rw [hShift, ← Finset.sum_div]
  ring

/-- Running the quotient-ring loop on the given number of digits of an
actual primitive input produces the true rational partial sum, even in
residue characteristics two and three. -/
theorem finiteTateResiduePartial_eq (W : WeierstrassCurve K) [W.IsElliptic] [W.IsIntegral O]
    {d : ℕ} (hd : completionOrder v W.Δ = d) (N : ℕ) (P : W.toAffine.Point)
    {X : Fin 2 → O} (hX : IsPrimitiveKummerRep v P X) :
    finiteTateResiduePartial v d N ((W.integralModel O).map (tateReduce v (N*d+1)))
      (tateReduce v (N*d+1) ∘ X) =
      finiteTateCorrectionPartial v W P N := by
  induction N generalizing P X with
  | zero => simp [finiteTateResiduePartial, finiteTateCorrectionPartial]
  | succ N ih =>
    let U := W.integralModel O
    let Z := duplicationLift U X
    let n := N*d+1
    let m := (N+1)*d+1
    let e := (discreteDuplicationLoss v W P).toNat
    obtain ⟨he₀, heD⟩ := discreteDuplicationLoss_bounds v W P
    have he : (e : ℤ) = discreteDuplicationLoss v W P := Int.toNat_of_nonneg he₀
    have hed : e ≤ d := by rw [hd, ← he] at heD; exact_mod_cast heD
    have hem : e ≤ m := by dsimp [m]; rw [Nat.succ_mul]; omega
    obtain ⟨hr, Y, hY, hYZ⟩ := tateDuplication_primitive_step v W P hX
    have hLoss := tateResidueLoss_eq v Z hed hem hr
    let step (Q : Fin 2 → TateResidue v m) (f : ℕ) : ℚ :=
      if h : f ≤ d then
        let hPrec : n+f ≤ m := by dsimp [n,m]; rw [Nat.succ_mul]; omega
        let hCoeff : n ≤ m := (Nat.le_add_right n f).trans hPrec
        let U' := (U.map (tateReduce v m)).map (tateLowerPrecision v hCoeff)
        ((f : ℚ) + finiteTateResiduePartial v d N U'
          (tatePrecisionDivide v n f ∘ tateLowerPrecision v hPrec ∘ Q))/4
      else 0
    let Q := duplicationLift (U.map (tateReduce v m)) (tateReduce v m ∘ X)
    rw [finiteTateResiduePartial]
    change step Q (tateResidueLoss v Q d) = _
    have hQ : Q = tateReduce v m ∘ Z := map_duplicationLift _ _ _
    rw [hQ, hLoss]
    dsimp only [step]
    rw [dite_eq_left hed]
    have hYmod (hPrec : n+e ≤ m) :
        tatePrecisionDivide v n e ∘ tateLowerPrecision v hPrec ∘ (tateReduce v m ∘ Z) =
          tateReduce v n ∘ Y := by
      funext i
      simp only [Function.comp_apply, tateLowerPrecision_tateReduce]
      have hh := congrFun hYZ i
      change Z i = (tateUniformizer v)^e * Y i at hh
      change tatePrecisionDivide v n e (tateReduce v (n+e) (Z i)) = tateReduce v n (Y i)
      rw [hh, tatePrecisionDivide_tateReduce]
    rw [map_tateLowerPrecision_tateReduce, hYmod, ih ((2 : ℕ) • P) hY,
      tateCorrectionPartial_succ, ← he, Int.cast_natCast]

end TruthMines.Core.NumberTheory.EllipticArithmetic

end
