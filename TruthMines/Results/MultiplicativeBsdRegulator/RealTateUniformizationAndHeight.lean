module

public import TruthMines.Results.MultiplicativeBsdRegulator.CanonicalHeightFoundations
public import TruthMines.Core.NumberTheory.EllipticArithmetic.ShortRationalDenominators

/-!
# Bad-Prime Formal-Group Multiples

The bad-prime formal-disk and denominator-multiple arguments for the integral short Weierstrass model. The already verified real-q analytic parameter existence theorem now lives in the shared Core TateCurve.RealUniformization module.
-/

@[expose] public section

noncomputable section

open Filter Topology WeierstrassCurve WeierstrassCurve.Affine Matrix
open scoped Real Topology Matrix

open TruthMines.Core.NumberTheory.EllipticArithmetic (shortDen short_point_den_structure)

namespace TruthMines.Results.MultiplicativeBsdRegulator

/-! ## Section 1: Bad-Prime Ultrametric Formal-Disk Subgroup and Pigeonhole Multiple -/

section BadPrimeFormalDisk

def shortCurvePointEquiv {K : Type*} [Field K] [DecidableEq K] {W₁ W₂ : WeierstrassCurve K}
    (h : W₁ = W₂) : W₁.toAffine.Point ≃+ W₂.toAffine.Point :=
  h ▸ AddEquiv.refl _

theorem shortCurvePointEquiv_some {K : Type*} [Field K] [DecidableEq K]
    {W₁ W₂ : WeierstrassCurve K}
    (h : W₁ = W₂) (x y : K) (hns₁ : W₁.toAffine.Nonsingular x y)
    (hns₂ : W₂.toAffine.Nonsingular x y) :
    shortCurvePointEquiv h (Point.some x y hns₁) = Point.some x y hns₂ := by
  subst h; exact rfl

/-- Base-change additive homomorphism `E(ℚ) →+ E(L)` on `shortWeierstrassCurve A B`. -/
def mapShortRatPoint (A B : ℤ) (L : Type*) [Field L] [DecidableEq L] [Algebra ℚ L] :
    (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point →+
      (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point :=
  (shortCurvePointEquiv (by
    ext <;> simp [Affine.baseChange, shortWeierstrassCurve] :
      (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine L) =
        (shortWeierstrassCurve (A : L) (B : L)).toAffine)).toAddMonoidHom.comp
    ((Point.map (W' := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine) (Algebra.ofId ℚ L)).comp
      (shortCurvePointEquiv (by
        ext <;> simp [Affine.baseChange, shortWeierstrassCurve] :
          (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine ℚ) =
            (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine)).symm.toAddMonoidHom)

theorem mapShortRatPoint_some (A B : ℤ) (L : Type*) [Field L] [DecidableEq L] [Algebra ℚ L]
    (x y : ℚ) (hns : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Nonsingular x y) :
    ∃ hnsL : (shortWeierstrassCurve (A : L) (B : L)).toAffine.Nonsingular
        (algebraMap ℚ L x) (algebraMap ℚ L y),
      mapShortRatPoint A B L (Point.some x y hns) =
        Point.some (algebraMap ℚ L x) (algebraMap ℚ L y) hnsL := by
  have heqQ : Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine ℚ =
      (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine := by
    ext <;> simp [Affine.baseChange, shortWeierstrassCurve]
  have heqL : Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine L =
      (shortWeierstrassCurve (A : L) (B : L)).toAffine := by
    ext <;> simp [Affine.baseChange, shortWeierstrassCurve]
  have hnsQ : (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine ℚ).Nonsingular
      x y := heqQ.symm ▸ hns
  have hnsL : (shortWeierstrassCurve (A : L) (B : L)).toAffine.Nonsingular
      (algebraMap ℚ L x) (algebraMap ℚ L y) := by
    rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff] at hns ⊢
    dsimp only [shortWeierstrassCurve] at hns ⊢
    refine ⟨?_, ?_⟩
    · have he := congrArg (algebraMap ℚ L) hns.1
      simpa only [map_sub, map_add, map_mul, map_pow, map_intCast, map_zero] using he
    · rcases hns.2 with hdx | hdy
      · left; intro h0; apply hdx; apply (algebraMap ℚ L).injective
        simpa only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_intCast, map_zero] using h0
      · right; intro h0; apply hdy; apply (algebraMap ℚ L).injective
        simpa only [map_add, map_mul, map_ofNat, map_zero] using h0
  refine ⟨hnsL, ?_⟩
  dsimp [mapShortRatPoint]
  have h1 : (shortCurvePointEquiv heqQ).symm (Point.some x y hns) = Point.some x y hnsQ := by
    apply (shortCurvePointEquiv heqQ).injective
    rw [AddEquiv.apply_symm_apply, shortCurvePointEquiv_some heqQ x y hnsQ hns]
  rw [h1, Point.map_some]
  exact shortCurvePointEquiv_some heqL _ _ _ hnsL

theorem padic_norm_int_eq_one_of_isCoprime_dvd (q : ℕ) [hq : Fact q.Prime]
    {a d : ℤ} (hcop : IsCoprime a d) (hdvd : (q : ℤ) ∣ d) :
    ‖(a : ℚ_[q])‖ = 1 := by
  have hle : ‖(a : ℚ_[q])‖ ≤ 1 := Padic.norm_int_le_one a
  obtain ⟨u, v, huv⟩ := hcop
  obtain ⟨k, rfl⟩ := hdvd
  have h1 : (1 : ℚ_[q]) = (u : ℚ_[q]) * (a : ℚ_[q]) + ((v * k : ℤ) : ℚ_[q]) * (q : ℚ_[q]) := by
    have hcast : ((u * a + v * ((q : ℤ) * k) : ℤ) : ℚ_[q]) = (1 : ℚ_[q]) := by
      exact_mod_cast huv
    push_cast at hcast ⊢
    exact hcast.symm.trans (by ring)
  have hvd_lt : ‖((v * k : ℤ) : ℚ_[q]) * (q : ℚ_[q])‖ < 1 := by
    rw [norm_mul, Padic.norm_p]
    have hvk : ‖((v * k : ℤ) : ℚ_[q])‖ ≤ 1 := Padic.norm_int_le_one _
    have hq_inv : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hq.out.one_lt)
    calc ‖((v * k : ℤ) : ℚ_[q])‖ * (q : ℝ)⁻¹
        ≤ 1 * (q : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hvk (by positivity)
      _ < 1 := by linarith
  have hmax : (1 : ℝ) ≤ max ‖(u : ℚ_[q]) * (a : ℚ_[q])‖
      ‖((v * k : ℤ) : ℚ_[q]) * (q : ℚ_[q])‖ := by
    have hn1 : ‖(1 : ℚ_[q])‖ = 1 := norm_one
    rw [← hn1, h1]
    exact IsUltrametricDist.norm_add_le_max _ _
  have hua : 1 ≤ ‖(u : ℚ_[q]) * (a : ℚ_[q])‖ := by
    rcases le_max_iff.mp hmax with h | h
    · exact h
    · linarith
  have hu_le : ‖(u : ℚ_[q])‖ ≤ 1 := Padic.norm_int_le_one u
  have hge : 1 ≤ ‖(a : ℚ_[q])‖ := by
    rw [norm_mul] at hua
    calc (1 : ℝ) ≤ ‖(u : ℚ_[q])‖ * ‖(a : ℚ_[q])‖ := hua
      _ ≤ 1 * ‖(a : ℚ_[q])‖ := mul_le_mul_of_nonneg_right hu_le (norm_nonneg _)
      _ = ‖(a : ℚ_[q])‖ := one_mul _
  exact le_antisymm hle hge

theorem padic_norm_nat_eq_one_of_not_dvd (q : ℕ) [hq : Fact q.Prime]
    {n : ℕ} (hnd : ¬ q ∣ n) : ‖(n : ℚ_[q])‖ = 1 := by
  have hcop_nat : Nat.Coprime n q := (hq.out.coprime_iff_not_dvd.mpr hnd).symm
  have hcast : (n : ℚ_[q]) = ((n : ℤ) : ℚ_[q]) := by push_cast; rfl
  rw [hcast]
  exact padic_norm_int_eq_one_of_isCoprime_dvd q hcop_nat.isCoprime dvd_rfl

theorem padic_norm_nat_le_inv_of_dvd (q : ℕ) [hq : Fact q.Prime]
    {d : ℕ} (hdvd : q ∣ d) : ‖(d : ℚ_[q])‖ ≤ (q : ℝ)⁻¹ := by
  obtain ⟨k, rfl⟩ := hdvd
  push_cast
  rw [norm_mul, Padic.norm_p]
  have hk : ‖(k : ℚ_[q])‖ ≤ 1 := by
    have hc : (k : ℚ_[q]) = ((k : ℤ) : ℚ_[q]) := by push_cast; rfl
    rw [hc]; exact Padic.norm_int_le_one _
  calc (q : ℝ)⁻¹ * ‖(k : ℚ_[q])‖ ≤ (q : ℝ)⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left hk (by positivity)
    _ = (q : ℝ)⁻¹ := mul_one _

/-- Equivalence between `P = 0 ∨ q ∣ shortDen A B P` and membership of `mapShortRatPoint A B ℚ_[q] P`
in the ultrametric formal disk of radius `q⁻¹` around `∞`. -/
theorem mem_ultrametricFormalDisk_iff_dvd_shortDen (A B : ℤ)
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    (q : ℕ) [hq : Fact q.Prime] [DecidableEq ℚ_[q]]
    (P : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point) :
    (P = 0 ∨ q ∣ shortDen A B P) ↔
      inUltrametricFormalDisk (A : ℚ_[q]) (B : ℚ_[q]) ((q : ℝ)⁻¹)
        (mapShortRatPoint A B ℚ_[q] P) := by
  rcases P with _ | ⟨x, y, hns⟩
  · change ((0 : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point) = 0 ∨ _) ↔
      inUltrametricFormalDisk _ _ _ (mapShortRatPoint A B ℚ_[q] 0)
    rw [map_zero]
    simp [inUltrametricFormalDisk]
  · obtain ⟨hns_q, hmap⟩ := mapShortRatPoint_some A B ℚ_[q] x y hns
    rw [hmap]
    obtain ⟨hd_pos, hxd_eq, hyd_eq, hcop_x, hcop_y, _⟩ :=
      short_point_den_structure A B hns
    set d : ℕ := y.den / x.den
    have hd_short : shortDen A B (Point.some x y hns) = d := rfl
    rw [hd_short]
    have hx_q : algebraMap ℚ ℚ_[q] x = (x.num : ℚ_[q]) / ((d : ℚ_[q]) ^ 2) := by
      have hx_rat : x = (x.num : ℚ) / ((d : ℚ) ^ 2) := by
        calc x = (x.num : ℚ) / (x.den : ℚ) := x.num_div_den.symm
          _ = (x.num : ℚ) / ((d : ℚ) ^ 2) := by rw [hxd_eq]; push_cast; rfl
      conv_lhs => rw [hx_rat]
      simp
    have hy_q : algebraMap ℚ ℚ_[q] y = (y.num : ℚ_[q]) / ((d : ℚ_[q]) ^ 3) := by
      have hy_rat : y = (y.num : ℚ) / ((d : ℚ) ^ 3) := by
        calc y = (y.num : ℚ) / (y.den : ℚ) := y.num_div_den.symm
          _ = (y.num : ℚ) / ((d : ℚ) ^ 3) := by rw [hyd_eq]; push_cast; rfl
      conv_lhs => rw [hy_rat]
      simp
    have hd_q_ne0 : (d : ℚ_[q]) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    have hd_norm_pos : 0 < ‖(d : ℚ_[q])‖ := norm_pos_iff.mpr hd_q_ne0
    constructor
    · rintro (h0 | hdvd)
      · nomatch h0
      · right
        refine ⟨algebraMap ℚ ℚ_[q] x, algebraMap ℚ ℚ_[q] y, hns_q, rfl, ?_, ?_⟩
        · have hxnum1 : ‖(x.num : ℚ_[q])‖ = 1 :=
            padic_norm_int_eq_one_of_isCoprime_dvd q hcop_x (Int.ofNat_dvd.mpr hdvd)
          have hd_le : ‖(d : ℚ_[q])‖ ≤ (q : ℝ)⁻¹ := padic_norm_nat_le_inv_of_dvd q hdvd
          have hq_inv_lt : (q : ℝ)⁻¹ < 1 :=
            inv_lt_one_of_one_lt₀ (by exact_mod_cast hq.out.one_lt)
          have hd2_lt : ‖(d : ℚ_[q])‖ ^ 2 < 1 := by
            have hd_lt1 : ‖(d : ℚ_[q])‖ < 1 := hd_le.trans_lt hq_inv_lt
            nlinarith
          rw [hx_q, norm_div, hxnum1, norm_pow]
          exact (one_lt_div (pow_pos hd_norm_pos 2)).mpr hd2_lt
        · have hxnum1 : ‖(x.num : ℚ_[q])‖ = 1 :=
            padic_norm_int_eq_one_of_isCoprime_dvd q hcop_x (Int.ofNat_dvd.mpr hdvd)
          have hynum1 : ‖(y.num : ℚ_[q])‖ = 1 :=
            padic_norm_int_eq_one_of_isCoprime_dvd q hcop_y (Int.ofNat_dvd.mpr hdvd)
          have hynum_ne0 : (y.num : ℚ_[q]) ≠ 0 := by
            intro h0; rw [h0, norm_zero] at hynum1; norm_num at hynum1
          dsimp [shortPointZ]
          rw [hx_q, hy_q]
          have hsimp : -((x.num : ℚ_[q]) / (d : ℚ_[q]) ^ 2) /
              ((y.num : ℚ_[q]) / (d : ℚ_[q]) ^ 3) =
              -(x.num : ℚ_[q]) * (d : ℚ_[q]) / (y.num : ℚ_[q]) := by
            field_simp [hd_q_ne0, hynum_ne0]
          rw [hsimp, norm_div, norm_mul, norm_neg, hxnum1, hynum1, one_mul, div_one]
          exact padic_norm_nat_le_inv_of_dvd q hdvd
    · rintro (h0 | ⟨x', y', h', hinj, hx_gt, _⟩)
      · nomatch h0
      · right
        have hxeq : algebraMap ℚ ℚ_[q] x = x' := (Point.some.inj hinj).1
        rw [← hxeq, hx_q, norm_div, norm_pow] at hx_gt
        by_contra hnd
        have hd1 : ‖(d : ℚ_[q])‖ = 1 := padic_norm_nat_eq_one_of_not_dvd q hnd
        rw [hd1, one_pow, div_one] at hx_gt
        exact not_lt_of_ge (Padic.norm_int_le_one x.num) hx_gt

/-- For every prime `q`, `{P ∈ E(ℚ) | P = 0 ∨ q ∣ shortDen A B P}` is an additive subgroup of
`E(ℚ)`. -/
def shortDenPrimeSubgroup (A B : ℤ)
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    (q : ℕ) [hq : Fact q.Prime] :
    AddSubgroup (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point where
  carrier := {P | P = 0 ∨ q ∣ shortDen A B P}
  zero_mem' := Or.inl rfl
  add_mem' {P₁ P₂} hP₁ hP₂ := by
    let _ : DecidableEq ℚ_[q] := Classical.decEq _
    rw [Set.mem_ofPred_eq, mem_ultrametricFormalDisk_iff_dvd_shortDen A B q] at hP₁ hP₂ ⊢
    rw [map_add]
    have hA : ‖(A : ℚ_[q])‖ ≤ 1 := Padic.norm_int_le_one A
    have hB : ‖(B : ℚ_[q])‖ ≤ 1 := Padic.norm_int_le_one B
    have hr0 : (0 : ℝ) ≤ (q : ℝ)⁻¹ := by positivity
    have hr1 : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hq.out.one_lt)
    exact (ultrametricFormalDisk_add hA hB hr0 hr1 hP₁ hP₂).1
  neg_mem' {P} hP := by
    rcases hP with rfl | hdvd
    · exact Or.inl neg_zero
    · rcases P with _ | ⟨x, y, hns⟩
      · exact Or.inl neg_zero
      · right
        change q ∣ shortDen A B (- Point.some x y hns)
        rw [Point.neg_some]
        dsimp [shortDen] at hdvd ⊢
        simp [shortWeierstrassCurve, hdvd]

/-- Reduction of a `q`-integral rational number modulo `q^K` in `ZMod (q^K)`. -/
def ratModPrimePow (q K : ℕ) (r : ℚ) (hnd : ¬ q ∣ r.den) [hq : Fact q.Prime] :
    ZMod (q ^ K) :=
  have hcop : Nat.Coprime r.den (q ^ K) :=
    ((hq.out.coprime_iff_not_dvd.mpr hnd).symm).pow_right K
  (r.num : ZMod (q ^ K)) * ((ZMod.unitOfCoprime r.den hcop)⁻¹ : (ZMod (q ^ K))ˣ).val

theorem padic_norm_sub_le_of_ratModPrimePow_eq (q K : ℕ) [hq : Fact q.Prime]
    {r₁ r₂ : ℚ} (h₁ : ¬ q ∣ r₁.den) (h₂ : ¬ q ∣ r₂.den)
    (heq : ratModPrimePow q K r₁ h₁ = ratModPrimePow q K r₂ h₂) :
    ‖(algebraMap ℚ ℚ_[q] (r₁ - r₂))‖ ≤ ((q : ℝ)⁻¹) ^ K := by
  set M := q ^ K
  have hcop₁ : Nat.Coprime r₁.den M := ((hq.out.coprime_iff_not_dvd.mpr h₁).symm).pow_right K
  have hcop₂ : Nat.Coprime r₂.den M := ((hq.out.coprime_iff_not_dvd.mpr h₂).symm).pow_right K
  set u₁ := ZMod.unitOfCoprime r₁.den hcop₁
  set u₂ := ZMod.unitOfCoprime r₂.den hcop₂
  have hu₁ : (u₁ : ZMod M) = (r₁.den : ZMod M) := ZMod.coe_unitOfCoprime r₁.den hcop₁
  have hu₂ : (u₂ : ZMod M) = (r₂.den : ZMod M) := ZMod.coe_unitOfCoprime r₂.den hcop₂
  have hcross_mod : ((r₁.num * (r₂.den : ℤ) - r₂.num * (r₁.den : ℤ) : ℤ) : ZMod M) = 0 := by
    have hm := congrArg (fun z : ZMod M ↦ z * (u₁ : ZMod M) * (u₂ : ZMod M)) heq
    dsimp [ratModPrimePow] at hm
    have hmul₁ : (r₁.num : ZMod M) * ((u₁⁻¹ : (ZMod M)ˣ) : ZMod M) * (u₁ : ZMod M) * (u₂ : ZMod M) =
        (r₁.num : ZMod M) * (r₂.den : ZMod M) := by
      rw [mul_assoc (r₁.num : ZMod M), Units.inv_mul, mul_one, hu₂]
    have hmul₂ : (r₂.num : ZMod M) * ((u₂⁻¹ : (ZMod M)ˣ) : ZMod M) * (u₁ : ZMod M) * (u₂ : ZMod M) =
        (r₂.num : ZMod M) * (r₁.den : ZMod M) := by
      have hrw : (r₂.num : ZMod M) * ((u₂⁻¹ : (ZMod M)ˣ) : ZMod M) * (u₁ : ZMod M) * (u₂ : ZMod M) =
          (r₂.num : ZMod M) * (((u₂⁻¹ : (ZMod M)ˣ) : ZMod M) * (u₂ : ZMod M)) * (u₁ : ZMod M) := by
        ring
      rw [hrw, Units.inv_mul, mul_one, hu₁]
    rw [hmul₁, hmul₂] at hm
    push_cast
    exact sub_eq_zero.mpr hm
  have hdvdM : ((M : ℕ) : ℤ) ∣ (r₁.num * (r₂.den : ℤ) - r₂.num * (r₁.den : ℤ)) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp hcross_mod
  obtain ⟨t, ht⟩ := hdvdM
  have hd₁_norm : ‖(r₁.den : ℚ_[q])‖ = 1 := padic_norm_nat_eq_one_of_not_dvd q h₁
  have hd₂_norm : ‖(r₂.den : ℚ_[q])‖ = 1 := padic_norm_nat_eq_one_of_not_dvd q h₂
  have hd₁_ne : (r₁.den : ℚ_[q]) ≠ 0 := Nat.cast_ne_zero.mpr r₁.den_nz
  have hd₂_ne : (r₂.den : ℚ_[q]) ≠ 0 := Nat.cast_ne_zero.mpr r₂.den_nz
  have hsub_eq : algebraMap ℚ ℚ_[q] (r₁ - r₂) =
      (((r₁.num * (r₂.den : ℤ) - r₂.num * (r₁.den : ℤ)) : ℤ) : ℚ_[q]) /
        ((r₁.den : ℚ_[q]) * (r₂.den : ℚ_[q])) := by
    have hr₁ : (r₁ : ℚ) = (r₁.num : ℚ) / (r₁.den : ℚ) := r₁.num_div_den.symm
    have hr₂ : (r₂ : ℚ) = (r₂.num : ℚ) / (r₂.den : ℚ) := r₂.num_div_den.symm
    conv_lhs => rw [hr₁, hr₂]
    simp only [map_sub, map_div₀, map_intCast, map_natCast]
    field_simp [hd₁_ne, hd₂_ne]
    push_cast
    ring
  rw [hsub_eq, norm_div, norm_mul, hd₁_norm, hd₂_norm, mul_one, div_one, ht]
  push_cast [M]
  rw [norm_mul, norm_pow, Padic.norm_p]
  have ht_le : ‖(t : ℚ_[q])‖ ≤ 1 := Padic.norm_int_le_one t
  calc ((q : ℝ)⁻¹) ^ K * ‖(t : ℚ_[q])‖
      ≤ ((q : ℝ)⁻¹) ^ K * 1 := mul_le_mul_of_nonneg_left ht_le (by positivity)
    _ = ((q : ℝ)⁻¹) ^ K := mul_one _

/-- Pure-`ℚ` chord-and-tangent `x`-coordinate formula for `P_b - P_a = P_m` on
`shortWeierstrassCurve (A : ℚ) (B : ℚ)`: either `x_b = xₐ`, `y_b = -yₐ ≠ 0`, and
`xₘ = ((3 * x_b ^ 2 + A) / (2 * y_b)) ^ 2 - 2 * x_b`, or `x_b ≠ xₐ` and
`xₘ = ((-yₐ - y_b) / (x_b - xₐ)) ^ 2 - x_b - xₐ`. -/
private theorem short_point_sub_x_formula (A B : ℤ)
    {xₐ yₐ x_b y_b xₘ yₘ : ℚ}
    (hnsₐ : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Nonsingular xₐ yₐ)
    (hns_b : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Nonsingular x_b y_b)
    (hnsₘ : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Nonsingular xₘ yₘ)
    (hdiff_pt : Point.some x_b y_b hns_b + (- Point.some xₐ yₐ hnsₐ) = Point.some xₘ yₘ hnsₘ) :
    (x_b = xₐ ∧ y_b = -yₐ ∧ y_b ≠ 0 ∧
      xₘ = ((3 * x_b ^ 2 + (A : ℚ)) / (2 * y_b)) ^ 2 - 2 * x_b) ∨
    (x_b ≠ xₐ ∧ xₘ = ((-yₐ - y_b) / (x_b - xₐ)) ^ 2 - x_b - xₐ) := by
  set W := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine
  have hpt_ne : (Point.some x_b y_b hns_b : W.Point) ≠ Point.some xₐ yₐ hnsₐ := by
    intro heq
    rw [heq, add_neg_cancel] at hdiff_pt
    nomatch hdiff_pt
  rw [Point.neg_some] at hdiff_pt
  have hnegYa : W.negY xₐ yₐ = -yₐ := by
    simp [W, WeierstrassCurve.Affine.negY, shortWeierstrassCurve]
  by_cases hx_eq : x_b = xₐ
  · left
    have hy_ne_eq : y_b ≠ yₐ := fun hyeq ↦ hpt_ne (by congr 1)
    have hy_sum0 : y_b = -yₐ := by
      have he1 : yₐ ^ 2 = xₐ ^ 3 + (A : ℚ) * xₐ + (B : ℚ) := by
        have h1 := hnsₐ.1
        simp only [WeierstrassCurve.Affine.equation_iff, W, shortWeierstrassCurve] at h1; linarith
      have he2 : y_b ^ 2 = xₐ ^ 3 + (A : ℚ) * xₐ + (B : ℚ) := by
        have h1 := hns_b.1
        simp only [WeierstrassCurve.Affine.equation_iff, W, shortWeierstrassCurve] at h1
        rw [hx_eq] at h1; linarith
      exact (sq_eq_sq_iff_eq_or_eq_neg.mp (he2.trans he1.symm)).resolve_left hy_ne_eq
    have hy_ne0_rat : y_b ≠ 0 := fun hy0 ↦ hy_ne_eq (by linarith)
    have hns_neg : W.Nonsingular xₐ (W.negY xₐ yₐ) := (W.nonsingular_neg xₐ yₐ).mpr hnsₐ
    have hsame_pt : (Point.some xₐ (W.negY xₐ yₐ) hns_neg : W.Point) =
        Point.some x_b y_b hns_b := by
      congr 1
      · exact hx_eq.symm
      · rw [hnegYa, hy_sum0]
    have hY_ne_b : y_b ≠ W.negY x_b y_b := by
      simp [W, WeierstrassCurve.Affine.negY, shortWeierstrassCurve]
      intro h; apply hy_ne0_rat; linarith
    rw [hsame_pt, Point.add_self_of_Y_ne hY_ne_b] at hdiff_pt
    refine ⟨hx_eq, hy_sum0, hy_ne0_rat, ?_⟩
    have hinj := (Point.some.inj hdiff_pt).1
    rw [← hinj, WeierstrassCurve.Affine.addX,
      WeierstrassCurve.Affine.slope_of_Y_ne rfl hY_ne_b]
    simp [W, WeierstrassCurve.Affine.negY, shortWeierstrassCurve]
    ring
  · right
    refine ⟨hx_eq, ?_⟩
    rw [Point.add_of_X_ne hx_eq] at hdiff_pt
    have hinj := (Point.some.inj hdiff_pt).1
    rw [← hinj, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_X_ne hx_eq,
      hnegYa]
    simp [shortWeierstrassCurve]; ring

/-- Ultrametric slope-explosion lemma on `shortWeierstrassCurve A B`: if two distinct `q`-integral
points `(xₐ, yₐ)` and `(x_b, y_b)` are congruent modulo a high power of `q` (distance
`< (1/8) * ‖4 A³ + 27 B²‖_q²`) and their difference `(x_b, y_b) - (xₐ, yₐ) = (xₘ, yₘ)` is
non-zero, then `1 < ‖xₘ‖_q`. -/
theorem padic_short_sub_x_norm_gt_one (A B : ℤ)
    [hEll : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    (q : ℕ) [hq : Fact q.Prime]
    {xₐ yₐ x_b y_b xₘ yₘ : ℚ}
    (hnsₐ : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Nonsingular xₐ yₐ)
    (hns_b : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Nonsingular x_b y_b)
    (hnsₘ : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Nonsingular xₘ yₘ)
    (hdiff_pt : Point.some x_b y_b hns_b + (- Point.some xₐ yₐ hnsₐ) = Point.some xₘ yₘ hnsₘ)
    (hqxₐ : ¬ q ∣ xₐ.den) (hqyₐ : ¬ q ∣ yₐ.den)
    (hqx_b : ¬ q ∣ x_b.den) (_hqy_b : ¬ q ∣ y_b.den)
    (hx_close : ‖algebraMap ℚ ℚ_[q] (x_b - xₐ)‖ <
      (1 / 8 : ℝ) * ‖((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : ℚ_[q])‖ ^ 2)
    (hy_close : ‖algebraMap ℚ ℚ_[q] (y_b - yₐ)‖ <
      (1 / 8 : ℝ) * ‖((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : ℚ_[q])‖ ^ 2) :
    1 < ‖algebraMap ℚ ℚ_[q] xₘ‖ := by
  set Δ_short : ℤ := 4 * A ^ 3 + 27 * B ^ 2
  have hΔ_ne0 : Δ_short ≠ 0 := by
    have hΔW : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).Δ ≠ 0 := hEll.1.ne_zero
    have hΔ_eq : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).Δ = -16 * (Δ_short : ℚ) := by
      simp only [Δ_short, shortWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      push_cast; ring
    intro h0; rw [h0] at hΔ_eq; simp at hΔ_eq; exact hΔW hΔ_eq
  set δ : ℝ := ‖(Δ_short : ℚ_[q])‖
  have hδ_pos : 0 < δ := norm_pos_iff.mpr (Int.cast_ne_zero.mpr hΔ_ne0)
  have hδ_le1 : δ ≤ 1 := Padic.norm_int_le_one Δ_short
  set x₁ : ℚ_[q] := algebraMap ℚ ℚ_[q] xₐ
  set y₁ : ℚ_[q] := algebraMap ℚ ℚ_[q] yₐ
  set x₂ : ℚ_[q] := algebraMap ℚ ℚ_[q] x_b
  set y₂ : ℚ_[q] := algebraMap ℚ ℚ_[q] y_b
  have hx_diff : ‖x₂ - x₁‖ < (1 / 8 : ℝ) * δ ^ 2 := by simpa [x₁, x₂, δ, Δ_short] using hx_close
  have hy_diff : ‖y₂ - y₁‖ < (1 / 8 : ℝ) * δ ^ 2 := by simpa [y₁, y₂, δ, Δ_short] using hy_close
  have hnorm_rat_le1 : ∀ {r : ℚ}, ¬ q ∣ r.den → ‖algebraMap ℚ ℚ_[q] r‖ ≤ 1 := by
    intro r hr
    have hrr : r = (r.num : ℚ) / (r.den : ℚ) := r.num_div_den.symm
    conv_lhs => rw [hrr]
    simp only [map_div₀, map_intCast, map_natCast, norm_div]
    rw [padic_norm_nat_eq_one_of_not_dvd q hr, div_one]
    exact Padic.norm_int_le_one r.num
  have hx₁_le1 : ‖x₁‖ ≤ 1 := hnorm_rat_le1 hqxₐ
  have hy₁_le1 : ‖y₁‖ ≤ 1 := hnorm_rat_le1 hqyₐ
  have hx₂_le1 : ‖x₂‖ ≤ 1 := hnorm_rat_le1 hqx_b
  have hA_le1 : ‖(A : ℚ_[q])‖ ≤ 1 := Padic.norm_int_le_one A
  have hcurve₁ : y₁ ^ 2 = x₁ ^ 3 + (A : ℚ_[q]) * x₁ + (B : ℚ_[q]) := by
    have heq_rat : yₐ ^ 2 = xₐ ^ 3 + (A : ℚ) * xₐ + (B : ℚ) := by
      have h1 := hnsₐ.1
      simp only [WeierstrassCurve.Affine.equation_iff, shortWeierstrassCurve] at h1; linarith
    simpa [x₁, y₁] using congrArg (algebraMap ℚ ℚ_[q]) heq_rat
  have hcurve₂ : y₂ ^ 2 = x₂ ^ 3 + (A : ℚ_[q]) * x₂ + (B : ℚ_[q]) := by
    have heq_rat : y_b ^ 2 = x_b ^ 3 + (A : ℚ) * x_b + (B : ℚ) := by
      have h1 := hns_b.1
      simp only [WeierstrassCurve.Affine.equation_iff, shortWeierstrassCurve] at h1; linarith
    simpa [x₂, y₂] using congrArg (algebraMap ℚ ℚ_[q]) heq_rat
  have hsyz_id : (3 * x₁ ^ 2 + 4 * (A : ℚ_[q])) * (3 * x₁ ^ 2 + (A : ℚ_[q])) ^ 2 +
      (54 * (B : ℚ_[q]) - 27 * y₁ ^ 2) * y₁ ^ 2 = (Δ_short : ℚ_[q]) := by
    calc (3 * x₁ ^ 2 + 4 * (A : ℚ_[q])) * (3 * x₁ ^ 2 + (A : ℚ_[q])) ^ 2 +
          (54 * (B : ℚ_[q]) - 27 * y₁ ^ 2) * y₁ ^ 2
        = (3 * x₁ ^ 2 + 4 * (A : ℚ_[q])) * (3 * x₁ ^ 2 + (A : ℚ_[q])) ^ 2 +
          (54 * (B : ℚ_[q]) - 27 * (x₁ ^ 3 + (A : ℚ_[q]) * x₁ + (B : ℚ_[q]))) *
            (x₁ ^ 3 + (A : ℚ_[q]) * x₁ + (B : ℚ_[q])) := by rw [hcurve₁]
      _ = (Δ_short : ℚ_[q]) := by push_cast [Δ_short]; ring
  have hc1_le1 : ‖3 * x₁ ^ 2 + 4 * (A : ℚ_[q])‖ ≤ 1 := by
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, norm_pow]
      have h3 : ‖(3 : ℚ_[q])‖ ≤ 1 := Padic.norm_int_le_one 3
      nlinarith [norm_nonneg x₁]
    · rw [norm_mul]
      have h4 : ‖(4 : ℚ_[q])‖ ≤ 1 := Padic.norm_int_le_one 4
      nlinarith [norm_nonneg (A : ℚ_[q])]
  have hc2_le1 : ‖54 * (B : ℚ_[q]) - 27 * y₁ ^ 2‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      have h54 : ‖(54 : ℚ_[q])‖ ≤ 1 := Padic.norm_int_le_one 54
      have hB : ‖(B : ℚ_[q])‖ ≤ 1 := Padic.norm_int_le_one B
      nlinarith [norm_nonneg (B : ℚ_[q])]
    · rw [norm_neg, norm_mul, norm_pow]
      have h27 : ‖(27 : ℚ_[q])‖ ≤ 1 := Padic.norm_int_le_one 27
      nlinarith [norm_nonneg y₁]
  have hsyz_bound : δ ≤ max (‖3 * x₁ ^ 2 + (A : ℚ_[q])‖ ^ 2) (‖y₁‖ ^ 2) := by
    have hn := congrArg norm hsyz_id
    change _ = δ at hn
    rw [← hn]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ ?_)
    · rw [norm_mul, norm_pow]; nlinarith [pow_nonneg (norm_nonneg (3 * x₁ ^ 2 + (A : ℚ_[q]))) 2]
    · rw [norm_mul, norm_pow]; nlinarith [pow_nonneg (norm_nonneg y₁) 2]
  have hmax_syz : δ ≤ max ‖3 * x₁ ^ 2 + (A : ℚ_[q])‖ ‖y₁‖ := by
    rw [le_max_iff]
    rcases le_max_iff.mp hsyz_bound with h1 | h2
    · left
      have hle1 : ‖3 * x₁ ^ 2 + (A : ℚ_[q])‖ ≤ 1 := by
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hA_le1)
        rw [norm_mul, norm_pow]
        have h3 : ‖(3 : ℚ_[q])‖ ≤ 1 := Padic.norm_int_le_one 3
        nlinarith [norm_nonneg x₁]
      nlinarith [norm_nonneg (3 * x₁ ^ 2 + (A : ℚ_[q]))]
    · right
      nlinarith [norm_nonneg y₁]
  have h2_norm_ge : (1 / 2 : ℝ) ≤ ‖(2 : ℚ_[q])‖ := by
    have h2c : (2 : ℚ_[q]) = ((2 : ℕ) : ℚ_[q]) := by norm_num
    rw [h2c]
    by_cases hq2 : q = 2
    · subst hq2; rw [Padic.norm_p]; norm_num
    · have hnd2 : ¬ q ∣ 2 := fun hd ↦ hq2 ((Nat.prime_dvd_prime_iff_eq hq.out Nat.prime_two).mp hd)
      rw [padic_norm_nat_eq_one_of_not_dvd q hnd2]; norm_num
  rcases short_point_sub_x_formula A B hnsₐ hns_b hnsₘ hdiff_pt with
    ⟨hx_eq, hy_sum0, hy_ne0_rat, hxm_formula⟩ | ⟨hx_eq, hxm_formula⟩
  · have hyeq_q : y₂ = -y₁ := by simpa [y₁, y₂] using congrArg (algebraMap ℚ ℚ_[q]) hy_sum0
    have hxeq_q : x₂ = x₁ := congrArg (algebraMap ℚ ℚ_[q]) hx_eq
    have h2y₁_small : ‖2 * y₁‖ < (1 / 8 : ℝ) * δ ^ 2 := by
      have h2y : 2 * y₁ = y₁ - y₂ := by rw [hyeq_q]; ring
      rw [h2y, norm_sub_rev]; exact hy_diff
    have hy₁_lt_δ : ‖y₁‖ < δ := by
      rw [norm_mul] at h2y₁_small
      have h1 : (1 / 2 : ℝ) * ‖y₁‖ ≤ ‖(2 : ℚ_[q])‖ * ‖y₁‖ :=
        mul_le_mul_of_nonneg_right h2_norm_ge (norm_nonneg y₁)
      nlinarith
    have h3x_ge_δ : δ ≤ ‖3 * x₁ ^ 2 + (A : ℚ_[q])‖ :=
      (le_max_iff.mp hmax_syz).resolve_right (not_le_of_gt hy₁_lt_δ)
    set lam : ℚ_[q] := (3 * x₂ ^ 2 + (A : ℚ_[q])) / (2 * y₂)
    have hlam_gt : 4 < ‖lam‖ := by
      dsimp [lam]
      rw [hxeq_q, hyeq_q, mul_neg, norm_div, norm_neg]
      have hden_pos : 0 < ‖2 * y₁‖ :=
        norm_pos_iff.mpr (mul_ne_zero (by norm_num) (by
          intro hy0
          have hyb0 : y₂ = 0 := by rw [hyeq_q, hy0, neg_zero]
          exact hy_ne0_rat ((Algebra.ofId ℚ ℚ_[q]).injective (by simpa [y₂] using hyb0))))
      have h4 : 4 * ‖2 * y₁‖ < ‖3 * x₁ ^ 2 + (A : ℚ_[q])‖ := by nlinarith
      exact (lt_div_iff₀ hden_pos).mpr h4
    have hxm_q_eq : algebraMap ℚ ℚ_[q] xₘ = lam ^ 2 - 2 * x₂ := by
      rw [hxm_formula]; simp [lam, x₂, y₂]
    rw [hxm_q_eq]
    have h2x₂_le1 : ‖2 * x₂‖ ≤ 1 := by
      rw [norm_mul]
      have h2le : ‖(2 : ℚ_[q])‖ ≤ 1 := Padic.norm_int_le_one 2
      nlinarith only [h2le, hx₂_le1, norm_nonneg x₂]
    have hlam2_gt : 16 < ‖lam ^ 2‖ := by rw [norm_pow]; nlinarith only [hlam_gt]
    have hrev := norm_sub_norm_le (lam ^ 2) (2 * x₂)
    linarith only [hrev, hlam2_gt, h2x₂_le1]
  · set lam : ℚ_[q] := (-(y₁ + y₂)) / (x₂ - x₁)
    have hx_diff_ne0 : x₂ - x₁ ≠ 0 :=
      sub_ne_zero.mpr (fun h ↦ hx_eq ((Algebra.ofId ℚ ℚ_[q]).injective h))
    have hx_diff_pos : 0 < ‖x₂ - x₁‖ := norm_pos_iff.mpr hx_diff_ne0
    have hlam_gt : 2 < ‖lam‖ := by
      by_cases hy_big : (1 / 2 : ℝ) * δ ≤ ‖2 * y₁‖
      · have hsum_ge : (3 / 8 : ℝ) * δ ≤ ‖y₁ + y₂‖ := by
          have hrw : y₁ + y₂ = 2 * y₁ - (y₁ - y₂) := by ring
          have hrev := norm_sub_norm_le (2 * y₁) (y₁ - y₂)
          rw [← hrw, norm_sub_rev y₁ y₂] at hrev
          nlinarith only [hrev, hy_big, hy_diff, hδ_pos, hδ_le1]
        dsimp [lam]; rw [norm_div, norm_neg]
        exact (lt_div_iff₀ hx_diff_pos).mpr
          (by nlinarith only [hsum_ge, hx_diff, hδ_pos, hδ_le1])
      · have hy_small : ‖2 * y₁‖ < (1 / 2 : ℝ) * δ := lt_of_not_ge hy_big
        have hy₁_lt_δ : ‖y₁‖ < δ := by
          rw [norm_mul] at hy_small
          have h1 : (1 / 2 : ℝ) * ‖y₁‖ ≤ ‖(2 : ℚ_[q])‖ * ‖y₁‖ :=
            mul_le_mul_of_nonneg_right h2_norm_ge (norm_nonneg y₁)
          linarith only [h1, hy_small]
        have h3x_ge_δ : δ ≤ ‖3 * x₁ ^ 2 + (A : ℚ_[q])‖ :=
          (le_max_iff.mp hmax_syz).resolve_right (not_le_of_gt hy₁_lt_δ)
        have hrem_lt : ‖(x₂ - x₁) * (x₂ + 2 * x₁)‖ < (1 / 8 : ℝ) * δ ^ 2 := by
          rw [norm_mul]
          have hfactor : ‖x₂ + 2 * x₁‖ ≤ 1 := by
            refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx₂_le1 ?_)
            rw [norm_mul]
            have h2le : ‖(2 : ℚ_[q])‖ ≤ 1 := Padic.norm_int_le_one 2
            nlinarith only [h2le, hx₁_le1, norm_nonneg x₁]
          have hnn : 0 ≤ ‖x₂ - x₁‖ := norm_nonneg (x₂ - x₁)
          nlinarith only [hx_diff, hfactor, hnn]
        have hquad_ge : (7 / 8 : ℝ) * δ ≤ ‖x₂ ^ 2 + x₁ * x₂ + x₁ ^ 2 + (A : ℚ_[q])‖ := by
          have hrw : x₂ ^ 2 + x₁ * x₂ + x₁ ^ 2 + (A : ℚ_[q]) =
              (3 * x₁ ^ 2 + (A : ℚ_[q])) - (-((x₂ - x₁) * (x₂ + 2 * x₁))) := by ring
          have hrev := norm_sub_norm_le (3 * x₁ ^ 2 + (A : ℚ_[q]))
            (-((x₂ - x₁) * (x₂ + 2 * x₁)))
          rw [← hrw, norm_neg] at hrev
          nlinarith only [hrev, h3x_ge_δ, hrem_lt, hδ_pos, hδ_le1]
        have hdiff_curve : (y₂ - y₁) * (y₁ + y₂) =
            (x₂ - x₁) * (x₂ ^ 2 + x₁ * x₂ + x₁ ^ 2 + (A : ℚ_[q])) := by
          linear_combination hcurve₂ - hcurve₁
        have hy_diff_ne0 : y₂ - y₁ ≠ 0 := by
          intro hy0; rw [hy0, zero_mul] at hdiff_curve
          exact mul_ne_zero hx_diff_ne0
            (norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hquad_ge)) hdiff_curve.symm
        have hlam_alt : lam = -(x₂ ^ 2 + x₁ * x₂ + x₁ ^ 2 + (A : ℚ_[q])) / (y₂ - y₁) := by
          dsimp [lam]; field_simp [hx_diff_ne0, hy_diff_ne0]; linear_combination -hdiff_curve
        rw [hlam_alt, norm_div, norm_neg]
        exact (lt_div_iff₀ (norm_pos_iff.mpr hy_diff_ne0)).mpr
          (by nlinarith only [hquad_ge, hy_diff, hδ_pos, hδ_le1])
    have hxm_q_eq : algebraMap ℚ ℚ_[q] xₘ = lam ^ 2 - (x₂ + x₁) := by
      rw [hxm_formula]; simp only [map_sub, map_pow, map_div₀, map_neg]
      dsimp [lam, x₁, x₂, y₁, y₂]; ring
    rw [hxm_q_eq]
    have hx12_le1 : ‖x₂ + x₁‖ ≤ 1 :=
      (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx₂_le1 hx₁_le1)
    have hlam2_gt : 4 < ‖lam ^ 2‖ := by rw [norm_pow]; nlinarith only [hlam_gt]
    have hrev := norm_sub_norm_le (lam ^ 2) (x₂ + x₁)
    linarith only [hrev, hlam2_gt, hx12_le1]

/-- For every prime `q` and every non-torsion rational point `Q` on `shortWeierstrassCurve A B`
(`A, B ∈ ℤ`), some positive multiple `m • Q` (`1 ≤ m`) lies in `shortDenPrimeSubgroup A B q`. -/
theorem exists_nsmul_mem_shortDenPrimeSubgroup (A B : ℤ)
    [hEll : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    (q : ℕ) [hq : Fact q.Prime]
    {Q : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point}
    (hQ : ¬ IsOfFinAddOrder Q) :
    ∃ m : ℕ, 1 ≤ m ∧ m • Q ∈ shortDenPrimeSubgroup A B q := by
  set Δ_short : ℤ := 4 * A ^ 3 + 27 * B ^ 2
  have hΔ_ne0 : Δ_short ≠ 0 := by
    have hΔW : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).Δ ≠ 0 := hEll.1.ne_zero
    have hΔ_eq : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).Δ = -16 * (Δ_short : ℚ) := by
      simp only [Δ_short, shortWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      push_cast; ring
    intro h0; rw [h0] at hΔ_eq; simp at hΔ_eq; exact hΔW hΔ_eq
  set δ : ℝ := ‖(Δ_short : ℚ_[q])‖
  have hδ_pos : 0 < δ := norm_pos_iff.mpr (Int.cast_ne_zero.mpr hΔ_ne0)
  have hq_inv1 : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hq.out.one_lt)
  obtain ⟨K, hK_pow⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < (1 / 8 : ℝ) * δ ^ 2) hq_inv1
  set M : ℕ := q ^ K
  have hM_pos : 0 < M := pow_pos hq.out.pos K
  have : NeZero M := ⟨hM_pos.ne'⟩
  by_cases hex : ∃ j : Fin (M ^ 2 + 1), q ∣ shortDen A B ((j.val + 1) • Q)
  · obtain ⟨j, hj⟩ := hex
    exact ⟨j.val + 1, Nat.succ_le_succ (Nat.zero_le _), Or.inr hj⟩
  · have hex' : ∀ j : Fin (M ^ 2 + 1), ¬ q ∣ shortDen A B ((j.val + 1) • Q) :=
      fun j hj ↦ hex ⟨j, hj⟩
    have hpt_ne0 : ∀ j : Fin (M ^ 2 + 1), (j.val + 1) • Q ≠ 0 :=
      fun j h0 ↦ hQ (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨j.val + 1, Nat.succ_pos _, h0⟩)
    have hsome : ∀ j : Fin (M ^ 2 + 1),
        ∃ (x y : ℚ) (hns : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Nonsingular x y),
          (j.val + 1) • Q = Point.some x y hns ∧ ¬ q ∣ x.den ∧ ¬ q ∣ y.den := by
      intro j
      rcases hP : (j.val + 1) • Q with _ | ⟨x, y, hns⟩
      · exact (hpt_ne0 j hP).elim
      · obtain ⟨_, hxd, hyd, _, _, _⟩ := short_point_den_structure A B hns
        have hnd : ¬ q ∣ shortDen A B (Point.some x y hns) := by rw [← hP]; exact hex' j
        have hd_eq : shortDen A B (Point.some x y hns) = y.den / x.den := rfl
        rw [hd_eq] at hnd
        refine ⟨x, y, hns, rfl, ?_, ?_⟩
        · intro hqx; rw [hxd] at hqx; exact hnd (hq.out.dvd_of_dvd_pow hqx)
        · intro hqy; rw [hyd] at hqy; exact hnd (hq.out.dvd_of_dvd_pow hqy)
    choose xF yF hnsF hPF hqxF hqyF using hsome
    let f : Fin (M ^ 2 + 1) → ZMod M × ZMod M :=
      fun j ↦ (ratModPrimePow q K (xF j) (hqxF j), ratModPrimePow q K (yF j) (hqyF j))
    have hcard_lt : Fintype.card (ZMod M × ZMod M) < Fintype.card (Fin (M ^ 2 + 1)) := by
      simp [Fintype.card_prod, ZMod.card M, sq]
    obtain ⟨a, b, hab_ne, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard_lt
    wlog hab_lt : a.val < b.val generalizing a b
    · exact this b a hab_ne.symm hfab.symm
        (lt_of_le_of_ne (not_lt.mp hab_lt) (fun hv ↦ hab_ne (Fin.ext hv.symm)))
    set m : ℕ := b.val - a.val
    have hm_ge1 : 1 ≤ m := by omega
    refine ⟨m, hm_ge1, ?_⟩
    have hm_add : (a.val + 1) + m = b.val + 1 := by omega
    have hmQ_eq : m • Q = (b.val + 1) • Q + (- ((a.val + 1) • Q)) := by
      have h1 : (b.val + 1) • Q = (a.val + 1) • Q + m • Q := by rw [← hm_add, add_nsmul]
      rw [h1, add_comm ((a.val + 1) • Q), add_neg_cancel_right]
    have hmQ_ne0 : m • Q ≠ 0 :=
      fun h0 ↦ hQ (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m, by omega, h0⟩)
    rcases hmQ_pt : m • Q with _ | ⟨xm, ym, hnsm⟩
    · exact (hmQ_ne0 hmQ_pt).elim
    · right
      have hdiff_pt : Point.some (xF b) (yF b) (hnsF b) + (- Point.some (xF a) (yF a) (hnsF a)) =
          Point.some xm ym hnsm := by
        rw [← hPF b, ← hPF a, ← hmQ_eq, hmQ_pt]
      have hx_cl : ‖algebraMap ℚ ℚ_[q] (xF b - xF a)‖ < (1 / 8 : ℝ) * δ ^ 2 := by
        have he : algebraMap ℚ ℚ_[q] (xF b - xF a) = -(algebraMap ℚ ℚ_[q] (xF a - xF b)) := by
          simp
        rw [he, norm_neg]
        exact (padic_norm_sub_le_of_ratModPrimePow_eq q K (hqxF a) (hqxF b)
          (Prod.mk.inj hfab).1).trans_lt hK_pow
      have hy_cl : ‖algebraMap ℚ ℚ_[q] (yF b - yF a)‖ < (1 / 8 : ℝ) * δ ^ 2 := by
        have he : algebraMap ℚ ℚ_[q] (yF b - yF a) = -(algebraMap ℚ ℚ_[q] (yF a - yF b)) := by
          simp
        rw [he, norm_neg]
        exact (padic_norm_sub_le_of_ratModPrimePow_eq q K (hqyF a) (hqyF b)
          (Prod.mk.inj hfab).2).trans_lt hK_pow
      have hxm_gt := padic_short_sub_x_norm_gt_one A B q (hnsF a) (hnsF b) hnsm hdiff_pt
        (hqxF a) (hqyF a) (hqxF b) (hqyF b) hx_cl hy_cl
      obtain ⟨_, hxdm, _, _, _, _⟩ := short_point_den_structure A B hnsm
      set dm : ℕ := ym.den / xm.den
      change q ∣ dm
      by_contra hnd
      have hxm_q : algebraMap ℚ ℚ_[q] xm = (xm.num : ℚ_[q]) / ((dm : ℚ_[q]) ^ 2) := by
        have hr : xm = (xm.num : ℚ) / ((dm : ℚ) ^ 2) := by
          calc xm = (xm.num : ℚ) / (xm.den : ℚ) := xm.num_div_den.symm
            _ = (xm.num : ℚ) / ((dm : ℚ) ^ 2) := by rw [hxdm]; push_cast; rfl
        conv_lhs => rw [hr]; simp
      rw [hxm_q, norm_div, norm_pow, padic_norm_nat_eq_one_of_not_dvd q hnd, one_pow,
        div_one] at hxm_gt
      exact not_lt_of_ge (Padic.norm_int_le_one xm.num) hxm_gt

end BadPrimeFormalDisk





end TruthMines.Results.MultiplicativeBsdRegulator

end
