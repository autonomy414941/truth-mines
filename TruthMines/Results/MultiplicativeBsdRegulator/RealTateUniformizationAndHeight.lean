module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.TateCurve.ZetaAddition

public import TruthMines.Results.MultiplicativeBsdRegulator.CanonicalHeightFoundations
public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing

/-!
# Bad-Prime Formal-Group Multiples, Real-`q` Tate Uniformization, and Theta Canonical Height

Establishes the analytic-arithmetic bridge theorems for integral short Weierstrass models
`E = shortWeierstrassCurve (A : ℚ) (B : ℚ)` (`A, B ∈ ℤ`, `j(E) ∉ {0, 1728}`).
-/

@[expose] public section

noncomputable section

open Filter Topology WeierstrassCurve WeierstrassCurve.Affine Matrix Complex
open scoped Real Topology Matrix

open TruthMines.Core.NumberTheory.EllipticArithmetic.TateCurve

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

/-! ## Section 2A: Complex Eisenstein Identification and Real-`q` Period Existence -/

section ComplexEisensteinAndRealPeriodExistence

open UpperHalfPlane hiding I
open ModularForm EisensteinSeries SlashInvariantForm SlashInvariantFormClass
open scoped MatrixGroups ModularForm ArithmeticFunction.sigma

/-- Complex summability of `lambertTerm (fun n ↦ (n : ℤ) ^ k) q` for `‖q‖ < 1` and `1 ≤ k`. -/
theorem complex_summable_tateS_term {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    Summable (lambertTerm (fun n : ℕ ↦ (n : ℤ) ^ k) q) := by
  have hbase : Summable (fun n : ℕ ↦ (n : ℂ) ^ k * q ^ n / (1 - q ^ n)) :=
    summable_norm_pow_mul_geometric_div_one_sub k hq
  refine hbase.congr fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [lambertTerm, zero_pow (by omega : k ≠ 0)]
  · simp [lambertTerm, hn.ne']

/-- Over `ℂ` (`‖q‖ < 1`, `1 ≤ k`), `tateS k q` agrees with the divisor-sum `q`-series
`∑' n : ℕ+, σ k n * q ^ (n : ℕ)`. -/
theorem complex_tateS_eq_tsum_sigma {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    tateS k q = ∑' n : ℕ+, (σ k n : ℂ) * q ^ (n : ℕ) := by
  rw [← tsum_pow_div_one_sub_eq_tsum_sigma hq k]
  unfold tateS lambertSeries
  rw [← tsum_zero_pnat_eq_tsum_nat (complex_summable_tateS_term hq hk)]
  have h0 : lambertTerm (fun n : ℕ ↦ (n : ℤ) ^ k) q 0 = 0 := by simp [lambertTerm]
  rw [h0, zero_add]
  refine tsum_congr fun n ↦ ?_
  simp [lambertTerm, n.ne_zero]

/-- Over `ℂ` (`‖q‖ < 1`), `12 * tateA6 q = -(5 * tateS 3 q + 7 * tateS 5 q)`. -/
theorem complex_twelve_mul_tateA6_eq {q : ℂ} (hq : ‖q‖ < 1) :
    (12 : ℂ) * tateA6 q = -(5 * tateS 3 q + 7 * tateS 5 q) := by
  have hs3 := complex_summable_tateS_term hq (by norm_num : 1 ≤ 3)
  have hs5 := complex_summable_tateS_term hq (by norm_num : 1 ≤ 5)
  have hterm : ∀ n : ℕ, (12 : ℂ) * lambertTerm (fun m ↦ -(tateA6Coeff m : ℤ)) q n =
      -(5 * lambertTerm (fun m ↦ (m : ℤ) ^ 3) q n +
        7 * lambertTerm (fun m ↦ (m : ℤ) ^ 5) q n) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [lambertTerm]
    · simp only [lambertTerm, hn.ne', ↓reduceIte, Int.cast_neg]
      have h12 : (12 : ℂ) * ((tateA6Coeff n : ℤ) : ℂ) =
          5 * (n : ℂ) ^ 3 + 7 * (n : ℂ) ^ 5 := by
        exact_mod_cast twelve_mul_tateA6Coeff n
      calc (12 : ℂ) * (-((tateA6Coeff n : ℤ) : ℂ) * q ^ n / (1 - q ^ n))
          = -(((12 : ℂ) * ((tateA6Coeff n : ℤ) : ℂ)) * q ^ n / (1 - q ^ n)) := by ring
        _ = -((5 * (n : ℂ) ^ 3 + 7 * (n : ℂ) ^ 5) * q ^ n / (1 - q ^ n)) := by rw [h12]
        _ = -(5 * (((n : ℤ) ^ 3 : ℤ) * q ^ n / (1 - q ^ n)) +
              7 * (((n : ℤ) ^ 5 : ℤ) * q ^ n / (1 - q ^ n))) := by push_cast; ring
  unfold tateA6 tateS lambertSeries
  rw [← tsum_mul_left, tsum_congr hterm, tsum_neg,
    (hs3.mul_left (5 : ℂ)).tsum_add (hs5.mul_left (7 : ℂ)), tsum_mul_left, tsum_mul_left]

/-- Identification of `E₄ τ` with `tateE4 (cexp (2 * π * I * τ))` and `-48 * tateShortA`. -/
theorem E4_eq_tateE4_and_tateShortA (τ : ℍ) :
    E₄ τ = tateE4 (cexp (2 * Real.pi * I * τ)) ∧
      tateShortA (cexp (2 * Real.pi * I * τ)) = -E₄ τ / 48 := by
  set q : ℂ := cexp (2 * Real.pi * I * τ)
  have hq : ‖q‖ < 1 := by simpa [q] using UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  have hE4 : E₄ τ = tateE4 q := by
    have hqexp := EisensteinSeries.q_expansion_bernoulli (by norm_num : 3 ≤ 4) ⟨2, rfl⟩ τ
    simp_rw [zpow_natCast] at hqexp
    have hb4 : (bernoulli 4 : ℂ) = -1 / 30 := by
      rw [show bernoulli 4 = -1 / 30 by decide +kernel]; norm_num
    rw [hqexp]
    push_cast
    rw [hb4, ← complex_tateS_eq_tsum_sigma hq (by norm_num : 1 ≤ 3)]
    unfold tateE4
    ring
  refine ⟨hE4, ?_⟩
  rw [hE4, tateShortA, tateA4_eq_neg_five_mul_tateS, tateE4]
  ring

/-- Identification of `E₆ τ` with `tateE6 (cexp (2 * π * I * τ))` and `864 * tateShortB`. -/
theorem E6_eq_tateE6_and_tateShortB (τ : ℍ) :
    E₆ τ = tateE6 (cexp (2 * Real.pi * I * τ)) ∧
      tateShortB (cexp (2 * Real.pi * I * τ)) = E₆ τ / 864 := by
  set q : ℂ := cexp (2 * Real.pi * I * τ)
  have hq : ‖q‖ < 1 := by simpa [q] using UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  have hE6 : E₆ τ = tateE6 q := by
    have hqexp := EisensteinSeries.q_expansion_bernoulli (by norm_num : 3 ≤ 6) ⟨3, rfl⟩ τ
    simp_rw [zpow_natCast] at hqexp
    have hb6 : (bernoulli 6 : ℂ) = 1 / 42 := by
      rw [show bernoulli 6 = 1 / 42 by decide +kernel]; norm_num
    rw [hqexp]
    push_cast
    rw [hb6, ← complex_tateS_eq_tsum_sigma hq (by norm_num : 1 ≤ 5)]
    unfold tateE6
    ring
  refine ⟨hE6, ?_⟩
  have h12 := complex_twelve_mul_tateA6_eq hq
  have ha6 : tateA6 q = -(5 * tateS 3 q + 7 * tateS 5 q) / 12 := by
    linear_combination (1 / 12 : ℂ) * h12
  rw [hE6, tateShortB, ha6, tateA4_eq_neg_five_mul_tateS, tateE6]
  ring

/-- When `q_r ∈ ℝ` satisfies `|q_r| < 1`, `tateS k (q_r : ℂ)` is real (`im = 0`). -/
theorem im_tateS_ofReal {q_r : ℝ} (_hq : |q_r| < 1) (k : ℕ) :
    (tateS k (q_r : ℂ)).im = 0 := by
  have hcast : tateS k (q_r : ℂ) = ((tateS k q_r : ℝ) : ℂ) := by
    unfold tateS lambertSeries
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [lambertTerm]
    · simp [lambertTerm, hn.ne']
  rw [hcast, Complex.ofReal_im]

/-- Positive-`q` imaginary ray `τ_pos t = i t` (`t > 0`), with `q = exp(-2 π t) ∈ (0, 1)`. -/
def tauPosRay (t : ℝ) (ht : 0 < t) : ℍ :=
  ⟨I * (t : ℂ), by simp [ht]⟩

/-- Negative-`q` half-integer ray `τ_neg t = 1/2 + i t` (`t > 0`), with `q = -exp(-2 π t) ∈ (-1, 0)`. -/
def tauNegRay (t : ℝ) (ht : 0 < t) : ℍ :=
  ⟨(1 / 2 : ℂ) + I * (t : ℂ), by simp [ht]⟩

theorem cexp_tauPosRay (t : ℝ) (ht : 0 < t) :
    cexp (2 * Real.pi * I * (tauPosRay t ht : ℂ)) = (Real.exp (-2 * Real.pi * t) : ℂ) := by
  have harg : 2 * (Real.pi : ℂ) * I * (tauPosRay t ht : ℂ) = ((-2 * Real.pi * t : ℝ) : ℂ) := by
    change 2 * (Real.pi : ℂ) * I * (I * (t : ℂ)) = ((-2 * Real.pi * t : ℝ) : ℂ)
    calc 2 * (Real.pi : ℂ) * I * (I * (t : ℂ))
        = 2 * (Real.pi : ℂ) * (I ^ 2) * (t : ℂ) := by ring
      _ = ((-2 * Real.pi * t : ℝ) : ℂ) := by rw [Complex.I_sq]; push_cast; ring
  rw [harg, Complex.ofReal_exp]

theorem cexp_tauNegRay (t : ℝ) (ht : 0 < t) :
    cexp (2 * Real.pi * I * (tauNegRay t ht : ℂ)) = ((-Real.exp (-2 * Real.pi * t) : ℝ) : ℂ) := by
  have hsplit : 2 * (Real.pi : ℂ) * I * (tauNegRay t ht : ℂ) =
      (Real.pi : ℂ) * I + ((-2 * Real.pi * t : ℝ) : ℂ) := by
    change 2 * (Real.pi : ℂ) * I * ((1 / 2 : ℂ) + I * (t : ℂ)) = _
    calc 2 * (Real.pi : ℂ) * I * ((1 / 2 : ℂ) + I * (t : ℂ))
        = (Real.pi : ℂ) * I + 2 * (Real.pi : ℂ) * (I ^ 2) * (t : ℂ) := by ring
      _ = (Real.pi : ℂ) * I + ((-2 * Real.pi * t : ℝ) : ℂ) := by
          rw [Complex.I_sq]; push_cast; ring
  rw [hsplit, Complex.exp_add, Complex.exp_pi_mul_I, Complex.ofReal_neg, Complex.ofReal_exp]
  ring

/-- Reality and sign of `E₄`, `E₆`, and `discriminant` when `cexp (2 π i τ) = (q_r : ℂ)` with
`q_r ∈ (-1, 0) ∪ (0, 1)`. -/
theorem real_E4_E6_discriminant_of_real_q (τ : ℍ) {q_r : ℝ}
    (hq_eq : cexp (2 * Real.pi * I * (τ : ℂ)) = (q_r : ℂ)) (hq_abs : |q_r| < 1)
    (_hq_ne0 : q_r ≠ 0) :
    E₄ τ = ((E₄ τ).re : ℂ) ∧
      E₆ τ = ((E₆ τ).re : ℂ) ∧
      ModularForm.discriminant τ = ((ModularForm.discriminant τ).re : ℂ) ∧
      (ModularForm.discriminant τ).re = ((E₄ τ).re ^ 3 - (E₆ τ).re ^ 2) / 1728 ∧
      (0 < q_r → 0 < (ModularForm.discriminant τ).re) ∧
      (q_r < 0 → (ModularForm.discriminant τ).re < 0) := by
  have hE4_im : (E₄ τ).im = 0 := by
    rw [(E4_eq_tateE4_and_tateShortA τ).1, hq_eq, tateE4]
    simp [im_tateS_ofReal hq_abs 3]
  have hE6_im : (E₆ τ).im = 0 := by
    rw [(E6_eq_tateE6_and_tateShortB τ).1, hq_eq, tateE6]
    simp [im_tateS_ofReal hq_abs 5]
  have hE4_eq : E₄ τ = ((E₄ τ).re : ℂ) := Complex.ext rfl (by simp [hE4_im])
  have hE6_eq : E₆ τ = ((E₆ τ).re : ℂ) := Complex.ext rfl (by simp [hE6_im])
  set e4r : ℝ := (E₄ τ).re
  set e6r : ℝ := (E₆ τ).re
  have hΔ_eq_real : ModularForm.discriminant τ = ((((e4r ^ 3 - e6r ^ 2) / 1728 : ℝ)) : ℂ) := by
    calc ModularForm.discriminant τ
        = (E₄ τ ^ 3 - E₆ τ ^ 2) / 1728 := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq τ
      _ = ((e4r : ℂ) ^ 3 - (e6r : ℂ) ^ 2) / 1728 := by rw [← hE4_eq, ← hE6_eq]
      _ = ((((e4r ^ 3 - e6r ^ 2) / 1728 : ℝ)) : ℂ) := by push_cast; ring
  have hΔ_im : (ModularForm.discriminant τ).im = 0 := by
    rw [hΔ_eq_real, Complex.ofReal_im]
  have hΔ_eq : ModularForm.discriminant τ = ((ModularForm.discriminant τ).re : ℂ) :=
    Complex.ext rfl (by simp [hΔ_im])
  have hΔ_rel : (ModularForm.discriminant τ).re = (e4r ^ 3 - e6r ^ 2) / 1728 :=
    Complex.ofReal_injective (hΔ_eq.symm.trans hΔ_eq_real)
  -- Sign of `discriminant τ` from `discriminant_eq_q_prod`: `∏' n, (1 - q_r^(n+1))^24 > 0`.
  have hprod_real : ∃ P : ℝ, 0 < P ∧ ModularForm.discriminant τ = ((q_r * P : ℝ) : ℂ) := by
    have hmult_r : Multipliable (fun n : ℕ ↦ (1 - q_r ^ (n + 1)) ^ 24) := by
      have hm1 : Multipliable (fun n : ℕ ↦ 1 + (-q_r ^ (n + 1))) := by
        apply multipliable_one_add_of_summable
        simpa using (summable_nat_add_iff 1).mpr
          (summable_geometric_of_lt_one (abs_nonneg q_r) hq_abs)
      simpa only [sub_eq_add_neg] using hm1.pow 24
    set P : ℝ := ∏' n : ℕ, (1 - q_r ^ (n + 1)) ^ 24
    have hP_cast : ((P : ℝ) : ℂ) = ∏' n : ℕ, (1 - eta_q n τ) ^ 24 := by
      have hmap := (hmult_r.hasProd.map Complex.ofRealHom Complex.continuous_ofReal).tprod_eq
      change Complex.ofRealHom P = _
      rw [← hmap]
      refine tprod_congr fun n ↦ ?_
      rw [eta_q_eq_pow, hq_eq]
      simp
    have hΔ_prod : ModularForm.discriminant τ = ((q_r * P : ℝ) : ℂ) := by
      rw [ModularForm.discriminant_eq_q_prod τ]
      have hq1 : Function.Periodic.qParam 1 (τ : ℂ) = (q_r : ℂ) := by
        simpa [Function.Periodic.qParam] using hq_eq
      rw [hq1, ← hP_cast]
      push_cast; rfl
    have hP_nonneg : 0 ≤ P := by
      refine ge_of_tendsto (hmult_r.hasProd.tendsto_prod_nat) ?_
      exact Filter.Eventually.of_forall fun N ↦
        Finset.prod_nonneg fun n _ ↦ by positivity
    have hP_ne0 : P ≠ 0 := by
      intro h0
      apply ModularForm.discriminant_ne_zero τ
      rw [hΔ_prod, h0, mul_zero, Complex.ofReal_zero]
    exact ⟨P, lt_of_le_of_ne hP_nonneg hP_ne0.symm, hΔ_prod⟩
  obtain ⟨P, hP_pos, hΔ_prod⟩ := hprod_real
  have hΔ_re_eq : (ModularForm.discriminant τ).re = q_r * P := by
    have h := congrArg Complex.re hΔ_prod
    simpa using h
  refine ⟨hE4_eq, hE6_eq, hΔ_eq, hΔ_rel, ?_, ?_⟩
  · intro hpos; rw [hΔ_re_eq]; exact mul_pos hpos hP_pos
  · intro hneg; rw [hΔ_re_eq]; exact mul_neg_of_neg_of_pos hneg hP_pos

/-- Elementary intermediate-value + supremum-of-zeros lemma: if `f, g : ℝ → ℝ` are continuous on
`[a, T]` (`a < T`) with `g a = 0`, `0 < g T`, `∀ t ∈ [a, T], g t = 0 → f t = c₀`, and
`c₀ < y < f T`, then there exists `t ∈ (a, T)` with `f t = y` and `0 < g t`. -/
private theorem exists_Ioo_eq_and_pos_of_zero_implies_eq {f g : ℝ → ℝ} {a T c₀ y : ℝ}
    (haT : a < T) (hf : ContinuousOn f (Set.Icc a T)) (hg : ContinuousOn g (Set.Icc a T))
    (hga : g a = 0) (hgT : 0 < g T)
    (hfg : ∀ t ∈ Set.Icc a T, g t = 0 → f t = c₀)
    (hy_lo : c₀ < y) (hy_hi : y < f T) :
    ∃ t ∈ Set.Ioo a T, f t = y ∧ 0 < g t := by
  let Z : Set ℝ := {t ∈ Set.Icc a T | g t ≤ 0}
  have haZ : a ∈ Z := ⟨Set.left_mem_Icc.mpr haT.le, hga.le⟩
  have hZ_ne : Z.Nonempty := ⟨a, haZ⟩
  have hZ_bdd : BddAbove Z := ⟨T, fun t ht ↦ ht.1.2⟩
  set t₀ : ℝ := sSup Z
  have ha_le_t₀ : a ≤ t₀ := le_csSup hZ_bdd haZ
  have ht₀_le_T : t₀ ≤ T := csSup_le hZ_ne fun t ht ↦ ht.1.2
  have ht₀_Icc : t₀ ∈ Set.Icc a T := ⟨ha_le_t₀, ht₀_le_T⟩
  have hgt₀_le : g t₀ ≤ 0 := by
    by_contra hnot
    have hpos : 0 < g t₀ := lt_of_not_ge hnot
    have hcont : ContinuousWithinAt g (Set.Icc a T) t₀ := hg t₀ ht₀_Icc
    have hev := hcont.eventually (Ioi_mem_nhds hpos)
    rw [eventually_nhdsWithin_iff] at hev
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp hev
    have hlb : t₀ - δ / 2 < t₀ := by linarith
    obtain ⟨z, hzZ, hzt₀⟩ := exists_lt_of_lt_csSup hZ_ne hlb
    have hz_le : z ≤ t₀ := le_csSup hZ_bdd hzZ
    have hz_dist : dist z t₀ < δ := by
      have hsub : t₀ - z < δ / 2 := sub_lt_comm.mp hzt₀
      have hhalf : δ / 2 < δ := half_lt_self hδ_pos
      calc dist z t₀ = |z - t₀| := Real.dist_eq z t₀
        _ = -(z - t₀) := abs_of_nonpos (sub_nonpos.mpr hz_le)
        _ = t₀ - z := neg_sub z t₀
        _ < δ := hsub.trans hhalf
    have hgz_pos : 0 < g z := hball hz_dist hzZ.1
    exact not_lt_of_ge hzZ.2 hgz_pos
  have ht₀_lt_T : t₀ < T :=
    lt_of_le_of_ne ht₀_le_T fun heq ↦ not_lt_of_ge hgt₀_le (heq ▸ hgT)
  have hgt₀_eq0 : g t₀ = 0 := by
    refine le_antisymm hgt₀_le ?_
    by_contra hnot
    have hneg : g t₀ < 0 := lt_of_not_ge hnot
    have hcont : ContinuousWithinAt g (Set.Icc a T) t₀ := hg t₀ ht₀_Icc
    have hev := hcont.eventually (Iio_mem_nhds hneg)
    rw [eventually_nhdsWithin_iff] at hev
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp hev
    set t₁ : ℝ := min T (t₀ + δ / 2)
    have ht₀_lt_t₁ : t₀ < t₁ := lt_min ht₀_lt_T (by linarith)
    have ht₁_Icc : t₁ ∈ Set.Icc a T := ⟨ha_le_t₀.trans ht₀_lt_t₁.le, min_le_left _ _⟩
    have ht₁_dist : dist t₁ t₀ < δ := by
      have hle : t₁ ≤ t₀ + δ / 2 := min_le_right _ _
      have hsub : t₁ - t₀ ≤ δ / 2 := sub_le_iff_le_add'.mpr hle
      have hhalf : δ / 2 < δ := half_lt_self hδ_pos
      calc dist t₁ t₀ = |t₁ - t₀| := Real.dist_eq t₁ t₀
        _ = t₁ - t₀ := abs_of_pos (sub_pos.mpr ht₀_lt_t₁)
        _ < δ := lt_of_le_of_lt hsub hhalf
    have hgt₁_lt : g t₁ < 0 := hball ht₁_dist ht₁_Icc
    have ht₁_Z : t₁ ∈ Z := ⟨ht₁_Icc, hgt₁_lt.le⟩
    exact not_le_of_gt ht₀_lt_t₁ (le_csSup hZ_bdd ht₁_Z)
  have hft₀ : f t₀ = c₀ := hfg t₀ ht₀_Icc hgt₀_eq0
  have hf_sub : ContinuousOn f (Set.Icc t₀ T) :=
    hf.mono (Set.Icc_subset_Icc ha_le_t₀ le_rfl)
  have hy_mem : y ∈ Set.Icc (f t₀) (f T) := ⟨by linarith, hy_hi.le⟩
  obtain ⟨t, ht_sub, hft⟩ := intermediate_value_Icc ht₀_lt_T.le hf_sub hy_mem
  have ht_gt_t₀ : t₀ < t :=
    lt_of_le_of_ne ht_sub.1 fun heq ↦ hy_lo.ne (by rw [← hft₀, heq, hft])
  have ht_lt_T : t < T :=
    lt_of_le_of_ne ht_sub.2 fun heq ↦ hy_hi.ne (by rw [← hft, heq])
  have ht_Icc : t ∈ Set.Icc a T := ⟨ha_le_t₀.trans ht_gt_t₀.le, ht_lt_T.le⟩
  have hgt_pos : 0 < g t := by
    by_contra hnot
    have hle : g t ≤ 0 := le_of_not_gt hnot
    have htZ : t ∈ Z := ⟨ht_Icc, hle⟩
    exact not_le_of_gt ht_gt_t₀ (le_csSup hZ_bdd htZ)
  exact ⟨t, ⟨ha_le_t₀.trans_lt ht_gt_t₀, ht_lt_T⟩, hft, hgt_pos⟩

/-- The auxiliary involution-like matrix `M₂ = !![1, -1; 2, -1] ∈ SL(2, ℤ)` preserving the
vertical line `Re(τ) = 1/2` via `1/2 + i t ↦ 1/2 + i / (4 t)`. -/
def halfLineSL2 : SL(2, ℤ) :=
  ⟨!![1, -1; 2, -1], by decide⟩

theorem modular_S_tauPosRay (t : ℝ) (ht : 0 < t) :
    ModularGroup.S • tauPosRay t ht = tauPosRay t⁻¹ (inv_pos.mpr ht) := by
  ext
  rw [UpperHalfPlane.modular_S_smul]
  simp only [tauPosRay, UpperHalfPlane.coe_mk]
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  push_cast
  field_simp [ht0, Complex.I_ne_zero]
  exact Complex.I_sq.symm

theorem halfLineSL2_tauNegRay (t : ℝ) (ht : 0 < t) :
    halfLineSL2 • tauNegRay t ht = tauNegRay ((4 * t)⁻¹) (inv_pos.mpr (by positivity)) := by
  ext
  rw [UpperHalfPlane.specialLinearGroup_apply]
  have ha : (halfLineSL2.1 0 0 : ℝ) = 1 := by simp [halfLineSL2]
  have hb : (halfLineSL2.1 0 1 : ℝ) = -1 := by simp [halfLineSL2]
  have hc : (halfLineSL2.1 1 0 : ℝ) = 2 := by simp [halfLineSL2]
  have hd : (halfLineSL2.1 1 1 : ℝ) = -1 := by simp [halfLineSL2]
  change (((halfLineSL2.1 0 0 : ℝ) : ℂ) * ((1 / 2 : ℂ) + I * (t : ℂ)) +
      ((halfLineSL2.1 0 1 : ℝ) : ℂ)) /
    (((halfLineSL2.1 1 0 : ℝ) : ℂ) * ((1 / 2 : ℂ) + I * (t : ℂ)) +
      ((halfLineSL2.1 1 1 : ℝ) : ℂ)) =
    (1 / 2 : ℂ) + I * (((4 * t)⁻¹ : ℝ) : ℂ)
  rw [ha, hb, hc, hd]
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hden : ((2 : ℝ) : ℂ) * ((1 / 2 : ℂ) + I * (t : ℂ)) + ((-1 : ℝ) : ℂ) =
      2 * I * (t : ℂ) := by push_cast; ring
  rw [hden]
  push_cast
  field_simp [ht0, Complex.I_ne_zero]
  linear_combination -(4 : ℂ) * Complex.I_sq

/-- **Real-`q` Tate Period Existence for Every Integral Short Weierstrass Curve (`j ∉ {0, 1728}`)**:
For any `A, B : ℤ` with `4 A³ + 27 B² ≠ 0`, `A ≠ 0`, and `B ≠ 0`, there exist `τ : ℍ`,
`q_r : ℝ` (`0 < |q_r| < 1`, with `cexp (2 π i τ) = q_r`), and `ω₁ : ℝ` (`0 < ω₁`) such that
for `λ = 2 π i / ω₁`,
`λ ^ 4 * tateShortA (q_r : ℂ) = (A : ℂ)` and `λ ^ 6 * tateShortB (q_r : ℂ) = (B : ℂ)`. -/
theorem exists_real_tate_uniformization_params (A B : ℤ)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0) :
    ∃ (τ : ℍ) (q_r ω₁ : ℝ),
      0 < |q_r| ∧ |q_r| < 1 ∧ 0 < ω₁ ∧
      cexp (2 * Real.pi * I * (τ : ℂ)) = (q_r : ℂ) ∧
      ((2 * Real.pi * I / (ω₁ : ℂ)) ^ 4) * tateShortA (q_r : ℂ) = (A : ℂ) ∧
      ((2 * Real.pi * I / (ω₁ : ℂ)) ^ 6) * tateShortB (q_r : ℂ) = (B : ℂ) := by
  set Δ_r : ℝ := 4 * (A : ℝ) ^ 3 + 27 * (B : ℝ) ^ 2
  have hΔ_r_ne0 : Δ_r ≠ 0 := by
    have hcast : (((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : ℝ)) ≠ 0 := Int.cast_ne_zero.mpr hΔ
    simpa [Δ_r] using hcast
  have hA_r_ne0 : (A : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hA
  have hB_r_ne0 : (B : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hB
  set J : ℝ := 1728 * (4 * (A : ℝ) ^ 3) / Δ_r
  have hJ_sub : J - 1728 = -1728 * (27 * (B : ℝ) ^ 2) / Δ_r := by
    change 1728 * (4 * (A : ℝ) ^ 3) / (4 * (A : ℝ) ^ 3 + 27 * (B : ℝ) ^ 2) - 1728 =
      -1728 * (27 * (B : ℝ) ^ 2) / (4 * (A : ℝ) ^ 3 + 27 * (B : ℝ) ^ 2)
    have hd : 4 * (A : ℝ) ^ 3 + 27 * (B : ℝ) ^ 2 ≠ 0 := hΔ_r_ne0
    field_simp [hd]; ring
  have hJ_ne1728 : J ≠ 1728 := by
    intro heq
    have h0 : J - 1728 = 0 := sub_eq_zero.mpr heq
    rw [hJ_sub] at h0
    have hnum : (-1728 : ℝ) * (27 * (B : ℝ) ^ 2) ≠ 0 :=
      mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hB_r_ne0))
    exact div_ne_zero hnum hΔ_r_ne0 h0
  suffices hτ_ex : ∃ (τ : ℍ) (q_r : ℝ),
      0 < |q_r| ∧ |q_r| < 1 ∧
      cexp (2 * Real.pi * I * (τ : ℂ)) = (q_r : ℂ) ∧
      (E₄ τ).re ^ 3 / (ModularForm.discriminant τ).re = J ∧
      0 < -(E₆ τ).re * (B : ℝ) by
    obtain ⟨τ, q_r, hq_pos, hq_lt1, hq_cexp, hJ_eq, hE6B_pos⟩ := hτ_ex
    have hq_ne0 : q_r ≠ 0 := abs_pos.mp hq_pos
    obtain ⟨hE4_re, hE6_re, hΔ_re, hΔ_rel_div, _, _⟩ :=
      real_E4_E6_discriminant_of_real_q τ hq_cexp hq_lt1 hq_ne0
    have hΔ_mod_ne0 : (ModularForm.discriminant τ).re ≠ 0 := by
      intro h0
      apply ModularForm.discriminant_ne_zero τ
      rw [hΔ_re, h0, Complex.ofReal_zero]
    have hΔ_rel : 1728 * (ModularForm.discriminant τ).re = (E₄ τ).re ^ 3 - (E₆ τ).re ^ 2 := by
      rw [hΔ_rel_div]; ring
    have hratio_pos : 0 < -(E₆ τ).re / (864 * (B : ℝ)) := by
      have h1 : 0 < (-(E₆ τ).re * (B : ℝ)) / (864 * (B : ℝ) ^ 2) :=
        div_pos hE6B_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hB_r_ne0))
      convert h1 using 1
      field_simp [hB_r_ne0]
    set r₀ : ℝ := (-(E₆ τ).re / (864 * (B : ℝ))) ^ ((1 / 6 : ℝ))
    have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos hratio_pos _
    have hr₀_pow6 : r₀ ^ 6 = -(E₆ τ).re / (864 * (B : ℝ)) := by
      dsimp [r₀]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hratio_pos.le]
      norm_num
    set ω₁ : ℝ := 2 * Real.pi * r₀
    have hω₁_pos : 0 < ω₁ := mul_pos (mul_pos two_pos Real.pi_pos) hr₀_pos
    have hlam_base : 2 * (Real.pi : ℂ) * I / (ω₁ : ℂ) = I / (r₀ : ℂ) := by
      dsimp [ω₁]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hr0c : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀_pos.ne'
      push_cast
      field_simp [hpi, hr0c]
    refine ⟨τ, q_r, ω₁, hq_pos, hq_lt1, hω₁_pos, hq_cexp, ?_, ?_⟩
    · rw [← hq_cexp, (E4_eq_tateE4_and_tateShortA τ).2, hE4_re]
      have hlam4 : (2 * (Real.pi : ℂ) * I / (ω₁ : ℂ)) ^ 4 = (((r₀ ^ 4)⁻¹ : ℝ) : ℂ) := by
        rw [hlam_base, div_pow, Complex.I_pow_four]; push_cast; ring
      rw [hlam4]
      set A' : ℝ := -(E₄ τ).re / (48 * r₀ ^ 4)
      suffices hA'_eq : A' = (A : ℝ) by
        have hc : (((r₀ ^ 4)⁻¹ : ℝ) : ℂ) * (-((E₄ τ).re : ℂ) / 48) = (A' : ℂ) := by
          dsimp [A']; push_cast; ring
        rw [hc, hA'_eq]; norm_cast
      have hE4_from_A' : (E₄ τ).re = -48 * r₀ ^ 4 * A' := by
        dsimp [A']; field_simp [hr₀_pos.ne']
      have hE6_from_B : (E₆ τ).re = -864 * r₀ ^ 6 * (B : ℝ) := by
        have h := hr₀_pow6
        field_simp [hB_r_ne0] at h
        linarith
      have hΔ_from_A'B : (ModularForm.discriminant τ).re =
          -16 * r₀ ^ 12 * (4 * A' ^ 3 + 27 * (B : ℝ) ^ 2) := by
        rw [hΔ_rel_div, hE4_from_A', hE6_from_B]; ring
      have h4A' : 4 * A' ^ 3 + 27 * (B : ℝ) ^ 2 ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hΔ_from_A'B; exact hΔ_mod_ne0 hΔ_from_A'B
      have hJ_A' : (E₄ τ).re ^ 3 / (ModularForm.discriminant τ).re =
          1728 * (4 * A' ^ 3) / (4 * A' ^ 3 + 27 * (B : ℝ) ^ 2) := by
        rw [hE4_from_A', hΔ_from_A'B]
        have hr12 : r₀ ^ 12 ≠ 0 := pow_ne_zero 12 hr₀_pos.ne'
        have h16r : -16 * r₀ ^ 12 ≠ 0 := mul_ne_zero (by norm_num) hr12
        calc (-48 * r₀ ^ 4 * A') ^ 3 / (-16 * r₀ ^ 12 * (4 * A' ^ 3 + 27 * (B : ℝ) ^ 2))
            = (-16 * r₀ ^ 12 * (1728 * (4 * A' ^ 3))) /
                (-16 * r₀ ^ 12 * (4 * A' ^ 3 + 27 * (B : ℝ) ^ 2)) := by ring
          _ = 1728 * (4 * A' ^ 3) / (4 * A' ^ 3 + 27 * (B : ℝ) ^ 2) :=
              mul_div_mul_left _ _ h16r
      rw [hJ_A'] at hJ_eq
      dsimp [J, Δ_r] at hJ_eq
      have hcross : 1728 * (4 * A' ^ 3) * (4 * (A : ℝ) ^ 3 + 27 * (B : ℝ) ^ 2) =
          1728 * (4 * (A : ℝ) ^ 3) * (4 * A' ^ 3 + 27 * (B : ℝ) ^ 2) :=
        (div_eq_div_iff h4A' hΔ_r_ne0).mp hJ_eq
      have hdiff0 : 1728 * 4 * 27 * (B : ℝ) ^ 2 * (A' ^ 3 - (A : ℝ) ^ 3) = 0 := by linarith
      have hB2_ne : 1728 * 4 * 27 * (B : ℝ) ^ 2 ≠ 0 :=
        mul_ne_zero (by norm_num) (pow_ne_zero 2 hB_r_ne0)
      have hcube_eq : A' ^ 3 = (A : ℝ) ^ 3 :=
        sub_eq_zero.mp ((mul_eq_zero.mp hdiff0).resolve_left hB2_ne)
      exact (Odd.strictMono_pow (by decide : Odd 3)).injective hcube_eq
    · rw [← hq_cexp, (E6_eq_tateE6_and_tateShortB τ).2, hE6_re]
      have hlam6 : (2 * (Real.pi : ℂ) * I / (ω₁ : ℂ)) ^ 6 = ((-(r₀ ^ 6)⁻¹ : ℝ) : ℂ) := by
        rw [hlam_base, div_pow]
        have hI6 : I ^ 6 = -1 := by
          calc I ^ 6 = I ^ 4 * I ^ 2 := by ring
            _ = -1 := by rw [Complex.I_pow_four, Complex.I_sq]; ring
        rw [hI6]; push_cast; ring
      rw [hlam6]
      have hB_calc : (-(r₀ ^ 6)⁻¹ : ℝ) * ((E₆ τ).re / 864) = (B : ℝ) := by
        rw [hr₀_pow6]
        have hE6_ne0 : (E₆ τ).re ≠ 0 := fun h0 ↦ by simp [h0] at hE6B_pos
        field_simp [hB_r_ne0, hE6_ne0]
      have hc : ((-(r₀ ^ 6)⁻¹ : ℝ) : ℂ) * (((E₆ τ).re : ℂ) / 864) =
          (((-(r₀ ^ 6)⁻¹ : ℝ) * ((E₆ τ).re / 864) : ℝ) : ℂ) := by push_cast; ring
      rw [hc, hB_calc]; norm_cast
  have hslash : ∀ {k : ℤ} (F : ModularForm 𝒮ℒ k) (γ : SL(2, ℤ)) (z : ℍ),
      F (γ • z) = ((γ 1 0 : ℂ) * (z : ℂ) + (γ 1 1 : ℂ)) ^ k * F z := by
    intro k F γ z
    exact (slash_action_eq'_iff k (⇑F) γ z).mp (congrFun (F.slash_action_eq' _ ⟨γ, rfl⟩) z)
  have hslash_Δ : ∀ (γ : SL(2, ℤ)) (z : ℍ),
      ModularForm.discriminant (γ • z) =
        ((γ 1 0 : ℂ) * (z : ℂ) + (γ 1 1 : ℂ)) ^ (12 : ℤ) * ModularForm.discriminant z := by
    intro γ z
    exact (slash_action_eq'_iff 12 (⇑CuspForm.discriminant) γ z).mp
      (congrFun (CuspForm.discriminant.slash_action_eq' _ ⟨γ, rfl⟩) z)
  rcases lt_or_gt_of_ne hJ_ne1728 with hJ_lt | hJ_gt
  · -- Case 2: `J < 1728`, using `tauNegRay` (`q_r = -exp(-2 π t) ∈ (-1, 0)`).
    let qNeg : ℝ → ℝ := fun t ↦ -Real.exp (-2 * Real.pi * t)
    have hqNeg_abs : ∀ {t : ℝ}, 0 < t → 0 < |qNeg t| ∧ |qNeg t| < 1 ∧ qNeg t < 0 := by
      intro t ht
      have hexp_pos : 0 < Real.exp (-2 * Real.pi * t) := Real.exp_pos _
      have hexp_lt1 : Real.exp (-2 * Real.pi * t) < 1 :=
        Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
      dsimp [qNeg]
      rw [abs_neg, abs_of_pos hexp_pos]
      exact ⟨hexp_pos, hexp_lt1, neg_lt_zero.mpr hexp_pos⟩
    let rayNeg : ℝ → ℍ := fun t ↦ tauNegRay (max t (1 / 4)) (by positivity)
    have hrayNeg_eq : ∀ {t : ℝ} (ht : 1 / 4 ≤ t), rayNeg t = tauNegRay t (by linarith) := by
      intro t ht; dsimp [rayNeg]; congr 1; exact max_eq_left ht
    let E4Neg : ℝ → ℝ := fun t ↦ (E₄ (rayNeg t)).re
    let E6Neg : ℝ → ℝ := fun t ↦ (E₆ (rayNeg t)).re
    let ΔNeg : ℝ → ℝ := fun t ↦ (ModularForm.discriminant (rayNeg t)).re
    let jNeg : ℝ → ℝ := fun t ↦ (E4Neg t) ^ 3 / (ΔNeg t)
    have hM2_tau : ∀ {t : ℝ} (ht : 0 < t),
        (E₆ (tauNegRay ((4 * t)⁻¹) (inv_pos.mpr (by positivity)))).re =
            -64 * t ^ 6 * (E₆ (tauNegRay t ht)).re ∧
          (E₄ (tauNegRay ((4 * t)⁻¹) (inv_pos.mpr (by positivity)))).re ^ 3 /
              (ModularForm.discriminant
                (tauNegRay ((4 * t)⁻¹) (inv_pos.mpr (by positivity)))).re =
            (E₄ (tauNegRay t ht)).re ^ 3 / (ModularForm.discriminant (tauNegRay t ht)).re := by
      intro t ht
      have hsmul := halfLineSL2_tauNegRay t ht
      have hc0 : (halfLineSL2 1 0 : ℂ) = 2 := by simp [halfLineSL2]
      have hd0 : (halfLineSL2 1 1 : ℂ) = -1 := by simp [halfLineSL2]
      have hlin : ((halfLineSL2 1 0 : ℂ) * (tauNegRay t ht : ℂ) + (halfLineSL2 1 1 : ℂ)) =
          2 * I * (t : ℂ) := by
        rw [hc0, hd0]
        change (2 : ℂ) * ((1 / 2 : ℂ) + I * (t : ℂ)) + (-1 : ℂ) = 2 * I * (t : ℂ)
        ring
      have he4 := hslash E₄ halfLineSL2 (tauNegRay t ht)
      have he6 := hslash E₆ halfLineSL2 (tauNegRay t ht)
      have hd := hslash_Δ halfLineSL2 (tauNegRay t ht)
      rw [hsmul, hlin] at he4 he6 hd
      have hp4 : (2 * I * (t : ℂ)) ^ (4 : ℤ) = ((16 * t ^ 4 : ℝ) : ℂ) := by
        rw [zpow_ofNat]; push_cast
        have hI4 : I ^ 4 = 1 := Complex.I_pow_four
        linear_combination (16 : ℂ) * (t : ℂ) ^ 4 * hI4
      have hp6 : (2 * I * (t : ℂ)) ^ (6 : ℤ) = ((-64 * t ^ 6 : ℝ) : ℂ) := by
        rw [zpow_ofNat]; push_cast
        have hI6 : I ^ 6 = -1 := by
          calc I ^ 6 = I ^ 4 * I ^ 2 := by ring
            _ = -1 := by rw [Complex.I_pow_four, Complex.I_sq]; ring
        linear_combination (64 : ℂ) * (t : ℂ) ^ 6 * hI6
      have hp12 : (2 * I * (t : ℂ)) ^ (12 : ℤ) = ((4096 * t ^ 12 : ℝ) : ℂ) := by
        rw [zpow_ofNat]; push_cast
        have hI12 : I ^ 12 = 1 := by
          calc I ^ 12 = (I ^ 4) ^ 3 := by ring
            _ = 1 := by rw [Complex.I_pow_four]; ring
        linear_combination (4096 : ℂ) * (t : ℂ) ^ 12 * hI12
      rw [hp4] at he4; rw [hp6] at he6; rw [hp12] at hd
      obtain ⟨h1, h2, h3, _, _, hΔ_neg⟩ := real_E4_E6_discriminant_of_real_q (tauNegRay t ht)
        (cexp_tauNegRay t ht) (hqNeg_abs ht).2.1 (hqNeg_abs ht).2.2.ne
      rw [h1] at he4; rw [h2] at he6; rw [h3] at hd
      have hre4 : (E₄ (tauNegRay ((4 * t)⁻¹) (inv_pos.mpr (by positivity)))).re =
          16 * t ^ 4 * (E₄ (tauNegRay t ht)).re := by
        rw [he4]; norm_cast
      have hre6 : (E₆ (tauNegRay ((4 * t)⁻¹) (inv_pos.mpr (by positivity)))).re =
          -64 * t ^ 6 * (E₆ (tauNegRay t ht)).re := by
        rw [he6]; norm_cast
      have hrd : (ModularForm.discriminant
          (tauNegRay ((4 * t)⁻¹) (inv_pos.mpr (by positivity)))).re =
          4096 * t ^ 12 * (ModularForm.discriminant (tauNegRay t ht)).re := by
        rw [hd]; norm_cast
      refine ⟨hre6, ?_⟩
      rw [hre4, hrd]
      have hΔt_ne : (ModularForm.discriminant (tauNegRay t ht)).re ≠ 0 :=
        (hΔ_neg (hqNeg_abs ht).2.2).ne
      have ht12_ne : (4096 : ℝ) * t ^ 12 ≠ 0 := by positivity
      field_simp [hΔt_ne, ht12_ne]; ring
    have hE6_half : E6Neg (1 / 2) = 0 := by
      dsimp [E6Neg]
      rw [hrayNeg_eq (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)]
      have h := (hM2_tau (by norm_num : (0 : ℝ) < 1 / 2)).1
      have hsame : tauNegRay ((4 * (1 / 2 : ℝ))⁻¹) (by positivity) =
          tauNegRay (1 / 2) (by norm_num) := by
        ext; change (1 / 2 : ℂ) + I * ((((4 * (1 / 2 : ℝ))⁻¹) : ℝ) : ℂ) =
          (1 / 2 : ℂ) + I * (((1 / 2 : ℝ) : ℝ) : ℂ)
        norm_num
      rw [hsame] at h; norm_num at h; linarith
    have hatIm : Tendsto rayNeg atTop atImInfty := by
      rw [UpperHalfPlane.atImInfty, tendsto_comap_iff]
      refine Filter.tendsto_atTop_mono (fun t ↦ ?_) Filter.tendsto_id
      change t ≤ (rayNeg t).im
      simp [rayNeg, tauNegRay]
    have hE4_lim : Tendsto E4Neg atTop (𝓝 1) :=
      (Complex.continuous_re.tendsto 1).comp
        (EisensteinSeries.tendsto_E_atImInfty (k := 4) (by norm_num) ⟨2, rfl⟩ |>.comp hatIm)
    have hE6_lim : Tendsto E6Neg atTop (𝓝 1) :=
      (Complex.continuous_re.tendsto 1).comp
        (EisensteinSeries.tendsto_E_atImInfty (k := 6) (by norm_num) ⟨3, rfl⟩ |>.comp hatIm)
    have hΔ_lim : Tendsto ΔNeg atTop (𝓝 0) :=
      (Complex.continuous_re.tendsto 0).comp
        (ModularForm.discriminant_isZeroAtImInfty.comp hatIm)
    have hev_T : ∀ᶠ t : ℝ in atTop, 1 < t ∧ 0 < E6Neg t ∧ jNeg t < J := by
      have h1 : ∀ᶠ t : ℝ in atTop, (1 / 2 : ℝ) < E4Neg t :=
        hE4_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
      have h2 : ∀ᶠ t : ℝ in atTop, (0 : ℝ) < E6Neg t :=
        hE6_lim.eventually (Ioi_mem_nhds zero_lt_one)
      set ε : ℝ := (1 / 16 : ℝ) / (|J| + 1)
      have hε_pos : 0 < ε := by positivity
      have h3 : ∀ᶠ t : ℝ in atTop, |ΔNeg t| < ε := by
        have hdist := hΔ_lim.eventually (Metric.ball_mem_nhds (0 : ℝ) hε_pos)
        filter_upwards [hdist] with t ht
        simpa [Real.dist_eq] using ht
      filter_upwards [Filter.eventually_gt_atTop (1 : ℝ), h1, h2, h3] with t ht1 he4 he6 hδ
      have ht_pos : 0 < t := zero_lt_one.trans ht1
      have hray_t : rayNeg t = tauNegRay t ht_pos := hrayNeg_eq (by linarith)
      have hΔ_neg : ΔNeg t < 0 := by
        dsimp [ΔNeg]; rw [hray_t]
        exact (real_E4_E6_discriminant_of_real_q (tauNegRay t ht_pos) (cexp_tauNegRay t ht_pos)
          (hqNeg_abs ht_pos).2.1 (hqNeg_abs ht_pos).2.2.ne).2.2.2.2.2 (hqNeg_abs ht_pos).2.2
      have habs_Δ : -ΔNeg t < ε := by rwa [abs_of_neg hΔ_neg] at hδ
      have hj_lt : jNeg t < -(|J| + 1) := by
        dsimp [jNeg]
        have he4_3 : (1 / 8 : ℝ) < (E4Neg t) ^ 3 :=
          calc (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ 3 := by norm_num
            _ < (E4Neg t) ^ 3 := pow_lt_pow_left₀ he4 (by norm_num) (by decide : 3 ≠ 0)
        have hneg_Δ_pos : 0 < -ΔNeg t := neg_pos.mpr hΔ_neg
        have hbound : (|J| + 1) * (-ΔNeg t) < (E4Neg t) ^ 3 := by
          have hmul : (|J| + 1) * (-ΔNeg t) < (|J| + 1) * ε :=
            mul_lt_mul_of_pos_left habs_Δ (by positivity)
          have hε_val : (|J| + 1) * ε = 1 / 16 := by
            dsimp [ε]; field_simp [show |J| + 1 ≠ 0 by positivity]
          linarith
        have hdiv : |J| + 1 < (E4Neg t) ^ 3 / (-ΔNeg t) := (lt_div_iff₀ hneg_Δ_pos).mpr hbound
        have hsign : (E4Neg t) ^ 3 / ΔNeg t = -((E4Neg t) ^ 3 / (-ΔNeg t)) := by
          rw [div_neg, neg_neg]
        linarith
      exact ⟨ht1, he6, lt_of_lt_of_le hj_lt (by linarith [neg_abs_le J])⟩
    obtain ⟨T, hT1, hE6_T, hj_T⟩ := hev_T.exists
    have haT : (1 / 2 : ℝ) < T := by linarith
    have hcont_ray : ContinuousOn (fun t : ℝ ↦ (1 / 2 : ℂ) + I * (t : ℂ)) (Set.Icc (1 / 2) T) := by
      fun_prop
    have him_ray : ∀ t ∈ Set.Icc (1 / 2 : ℝ) T,
        ((1 / 2 : ℂ) + I * (t : ℂ)) ∈ upperHalfPlaneSet := by
      intro t ht; change 0 < ((1 / 2 : ℂ) + I * (t : ℂ)).im; simp; linarith [ht.1]
    have hE4_cont : ContinuousOn E4Neg (Set.Icc (1 / 2) T) := by
      have hmd : DifferentiableOn ℂ (E₄ ∘ ofComplex) upperHalfPlaneSet := by
        rw [← UpperHalfPlane.mdifferentiable_iff]; exact E₄.holo'
      have hc : ContinuousOn (fun t : ℝ ↦ ((E₄ ∘ ofComplex) ((1 / 2 : ℂ) + I * (t : ℂ))).re)
          (Set.Icc (1 / 2) T) :=
        Complex.continuous_re.comp_continuousOn (hmd.continuousOn.comp hcont_ray him_ray)
      refine hc.congr fun t ht ↦ ?_
      dsimp [E4Neg, Function.comp]
      rw [hrayNeg_eq (by linarith [ht.1] : (1 / 4 : ℝ) ≤ t),
        ofComplex_apply_of_im_pos (him_ray t ht)]
      rfl
    have hE6_cont : ContinuousOn E6Neg (Set.Icc (1 / 2) T) := by
      have hmd : DifferentiableOn ℂ (E₆ ∘ ofComplex) upperHalfPlaneSet := by
        rw [← UpperHalfPlane.mdifferentiable_iff]; exact E₆.holo'
      have hc : ContinuousOn (fun t : ℝ ↦ ((E₆ ∘ ofComplex) ((1 / 2 : ℂ) + I * (t : ℂ))).re)
          (Set.Icc (1 / 2) T) :=
        Complex.continuous_re.comp_continuousOn (hmd.continuousOn.comp hcont_ray him_ray)
      refine hc.congr fun t ht ↦ ?_
      dsimp [E6Neg, Function.comp]
      rw [hrayNeg_eq (by linarith [ht.1] : (1 / 4 : ℝ) ≤ t),
        ofComplex_apply_of_im_pos (him_ray t ht)]
      rfl
    have hΔ_cont : ContinuousOn ΔNeg (Set.Icc (1 / 2) T) := by
      have hmd : DifferentiableOn ℂ (CuspForm.discriminant ∘ ofComplex) upperHalfPlaneSet := by
        rw [← UpperHalfPlane.mdifferentiable_iff]; exact CuspForm.discriminant.holo'
      have hc : ContinuousOn
          (fun t : ℝ ↦ ((CuspForm.discriminant ∘ ofComplex) ((1 / 2 : ℂ) + I * (t : ℂ))).re)
          (Set.Icc (1 / 2) T) :=
        Complex.continuous_re.comp_continuousOn (hmd.continuousOn.comp hcont_ray him_ray)
      refine hc.congr fun t ht ↦ ?_
      dsimp [ΔNeg, Function.comp]
      rw [hrayNeg_eq (by linarith [ht.1] : (1 / 4 : ℝ) ≤ t),
        ofComplex_apply_of_im_pos (him_ray t ht)]
      rfl
    have hΔ_ne_on : ∀ t ∈ Set.Icc (1 / 2 : ℝ) T, ΔNeg t ≠ 0 := by
      intro t ht
      have ht_pos : 0 < t := by linarith [ht.1]
      dsimp [ΔNeg]; rw [hrayNeg_eq (by linarith [ht.1])]
      exact ((real_E4_E6_discriminant_of_real_q (tauNegRay t ht_pos) (cexp_tauNegRay t ht_pos)
        (hqNeg_abs ht_pos).2.1 (hqNeg_abs ht_pos).2.2.ne).2.2.2.2.2 (hqNeg_abs ht_pos).2.2).ne
    have hj_cont : ContinuousOn jNeg (Set.Icc (1 / 2) T) :=
      (hE4_cont.pow 3).div hΔ_cont hΔ_ne_on
    have hzero_imp : ∀ t ∈ Set.Icc (1 / 2 : ℝ) T, E6Neg t = 0 → -jNeg t = -1728 := by
      intro t ht hg0
      have ht_pos : 0 < t := by linarith [ht.1]
      have hray_t : rayNeg t = tauNegRay t ht_pos := hrayNeg_eq (by linarith [ht.1])
      obtain ⟨_, _, _, hr_div, _, _⟩ := real_E4_E6_discriminant_of_real_q (tauNegRay t ht_pos)
        (cexp_tauNegRay t ht_pos) (hqNeg_abs ht_pos).2.1 (hqNeg_abs ht_pos).2.2.ne
      have hr : ΔNeg t = ((E4Neg t) ^ 3 - (E6Neg t) ^ 2) / 1728 := by
        dsimp [ΔNeg, E4Neg, E6Neg]; rwa [hray_t]
      have hΔn := hΔ_ne_on t ht
      have he4_eq : (E4Neg t) ^ 3 = 1728 * ΔNeg t := by rw [hr, hg0]; ring
      dsimp [jNeg]; rw [he4_eq, mul_div_cancel_right₀ _ hΔn]
    obtain ⟨t, ht_Ioo, hjt_neg, hE6t_pos⟩ :=
      exists_Ioo_eq_and_pos_of_zero_implies_eq haT hj_cont.neg hE6_cont hE6_half hE6_T hzero_imp
        (neg_lt_neg hJ_lt) (neg_lt_neg hj_T)
    have ht_pos : 0 < t := by linarith [ht_Ioo.1]
    have hray_t : rayNeg t = tauNegRay t ht_pos := hrayNeg_eq (by linarith [ht_Ioo.1])
    have hjt : (E₄ (tauNegRay t ht_pos)).re ^ 3 /
        (ModularForm.discriminant (tauNegRay t ht_pos)).re = J := by
      have h1 : jNeg t = J := neg_inj.mp hjt_neg
      dsimp [jNeg, E4Neg, ΔNeg] at h1; rwa [hray_t] at h1
    have hE6_raw : 0 < (E₆ (tauNegRay t ht_pos)).re := by
      dsimp [E6Neg] at hE6t_pos; rwa [hray_t] at hE6t_pos
    rcases lt_or_gt_of_ne hB_r_ne0 with hB_neg | hB_pos
    · exact ⟨tauNegRay t ht_pos, qNeg t, (hqNeg_abs ht_pos).1, (hqNeg_abs ht_pos).2.1,
        cexp_tauNegRay t ht_pos, hjt, by nlinarith⟩
    · set t' : ℝ := (4 * t)⁻¹
      have ht'_pos : 0 < t' := inv_pos.mpr (by positivity)
      obtain ⟨hE6_t', hj_t'⟩ := hM2_tau ht_pos
      refine ⟨tauNegRay t' ht'_pos, qNeg t', (hqNeg_abs ht'_pos).1, (hqNeg_abs ht'_pos).2.1,
        cexp_tauNegRay t' ht'_pos, hj_t'.trans hjt, ?_⟩
      rw [hE6_t']
      have ht6 : 0 < 64 * t ^ 6 := by positivity
      exact mul_pos (by nlinarith) hB_pos
  · -- Case 1: `1728 < J`, using `tauPosRay` (`q_r = exp(-2 π t) ∈ (0, 1)`).
    let qPos : ℝ → ℝ := fun t ↦ Real.exp (-2 * Real.pi * t)
    have hqPos_abs : ∀ {t : ℝ}, 0 < t → 0 < |qPos t| ∧ |qPos t| < 1 ∧ 0 < qPos t := by
      intro t ht
      have hexp_pos : 0 < Real.exp (-2 * Real.pi * t) := Real.exp_pos _
      have hexp_lt1 : Real.exp (-2 * Real.pi * t) < 1 :=
        Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
      dsimp [qPos]
      rw [abs_of_pos hexp_pos]
      exact ⟨hexp_pos, hexp_lt1, hexp_pos⟩
    let rayPos : ℝ → ℍ := fun t ↦ tauPosRay (max t (1 / 2)) (by positivity)
    have hrayPos_eq : ∀ {t : ℝ} (ht : 1 / 2 ≤ t), rayPos t = tauPosRay t (by linarith) := by
      intro t ht; dsimp [rayPos]; congr 1; exact max_eq_left ht
    let E4Pos : ℝ → ℝ := fun t ↦ (E₄ (rayPos t)).re
    let E6Pos : ℝ → ℝ := fun t ↦ (E₆ (rayPos t)).re
    let ΔPos : ℝ → ℝ := fun t ↦ (ModularForm.discriminant (rayPos t)).re
    let jPos : ℝ → ℝ := fun t ↦ (E4Pos t) ^ 3 / (ΔPos t)
    have hS_tau : ∀ {t : ℝ} (ht : 0 < t),
        (E₆ (tauPosRay t⁻¹ (inv_pos.mpr ht))).re = -t ^ 6 * (E₆ (tauPosRay t ht)).re ∧
          (E₄ (tauPosRay t⁻¹ (inv_pos.mpr ht))).re ^ 3 /
              (ModularForm.discriminant (tauPosRay t⁻¹ (inv_pos.mpr ht))).re =
            (E₄ (tauPosRay t ht)).re ^ 3 / (ModularForm.discriminant (tauPosRay t ht)).re := by
      intro t ht
      have hsmul := modular_S_tauPosRay t ht
      have hlin : ((ModularGroup.S 1 0 : ℂ) * (tauPosRay t ht : ℂ) + (ModularGroup.S 1 1 : ℂ)) =
          I * (t : ℂ) := by
        simp [ModularGroup.S, tauPosRay]
      have he4 := hslash E₄ ModularGroup.S (tauPosRay t ht)
      have he6 := hslash E₆ ModularGroup.S (tauPosRay t ht)
      have hd := hslash_Δ ModularGroup.S (tauPosRay t ht)
      rw [hsmul, hlin] at he4 he6 hd
      have hp4 : (I * (t : ℂ)) ^ (4 : ℤ) = ((t ^ 4 : ℝ) : ℂ) := by
        rw [zpow_ofNat]; push_cast
        have hI4 : I ^ 4 = 1 := Complex.I_pow_four
        linear_combination (t : ℂ) ^ 4 * hI4
      have hp6 : (I * (t : ℂ)) ^ (6 : ℤ) = ((-t ^ 6 : ℝ) : ℂ) := by
        rw [zpow_ofNat]; push_cast
        have hI6 : I ^ 6 = -1 := by
          calc I ^ 6 = I ^ 4 * I ^ 2 := by ring
            _ = -1 := by rw [Complex.I_pow_four, Complex.I_sq]; ring
        linear_combination (t : ℂ) ^ 6 * hI6
      have hp12 : (I * (t : ℂ)) ^ (12 : ℤ) = ((t ^ 12 : ℝ) : ℂ) := by
        rw [zpow_ofNat]; push_cast
        have hI12 : I ^ 12 = 1 := by
          calc I ^ 12 = (I ^ 4) ^ 3 := by ring
            _ = 1 := by rw [Complex.I_pow_four]; ring
        linear_combination (t : ℂ) ^ 12 * hI12
      rw [hp4] at he4; rw [hp6] at he6; rw [hp12] at hd
      obtain ⟨h1, h2, h3, _, hΔ_pos, _⟩ := real_E4_E6_discriminant_of_real_q (tauPosRay t ht)
        (cexp_tauPosRay t ht) (hqPos_abs ht).2.1 (hqPos_abs ht).2.2.ne'
      rw [h1] at he4; rw [h2] at he6; rw [h3] at hd
      have hre4 : (E₄ (tauPosRay t⁻¹ (inv_pos.mpr ht))).re = t ^ 4 * (E₄ (tauPosRay t ht)).re := by
        rw [he4]; norm_cast
      have hre6 : (E₆ (tauPosRay t⁻¹ (inv_pos.mpr ht))).re =
          -t ^ 6 * (E₆ (tauPosRay t ht)).re := by
        rw [he6]; norm_cast
      have hrd : (ModularForm.discriminant (tauPosRay t⁻¹ (inv_pos.mpr ht))).re =
          t ^ 12 * (ModularForm.discriminant (tauPosRay t ht)).re := by
        rw [hd]; norm_cast
      refine ⟨hre6, ?_⟩
      rw [hre4, hrd]
      have hΔt_ne : (ModularForm.discriminant (tauPosRay t ht)).re ≠ 0 :=
        (hΔ_pos (hqPos_abs ht).2.2).ne'
      have ht12_ne : t ^ 12 ≠ 0 := pow_ne_zero 12 ht.ne'
      field_simp [hΔt_ne, ht12_ne]
    have hE6_one : E6Pos 1 = 0 := by
      dsimp [E6Pos]; rw [hrayPos_eq (by norm_num : (1 / 2 : ℝ) ≤ 1)]
      have h := (hS_tau zero_lt_one).1
      have hsame : tauPosRay (1 : ℝ)⁻¹ (inv_pos.mpr zero_lt_one) = tauPosRay 1 zero_lt_one := by
        ext; change I * (((1 : ℝ)⁻¹ : ℝ) : ℂ) = I * ((1 : ℝ) : ℂ); norm_num
      rw [hsame] at h; norm_num at h; linarith
    have hatIm : Tendsto rayPos atTop atImInfty := by
      rw [UpperHalfPlane.atImInfty, tendsto_comap_iff]
      refine Filter.tendsto_atTop_mono (fun t ↦ ?_) Filter.tendsto_id
      change t ≤ (rayPos t).im
      simp [rayPos, tauPosRay]
    have hE4_lim : Tendsto E4Pos atTop (𝓝 1) :=
      (Complex.continuous_re.tendsto 1).comp
        (EisensteinSeries.tendsto_E_atImInfty (k := 4) (by norm_num) ⟨2, rfl⟩ |>.comp hatIm)
    have hE6_lim : Tendsto E6Pos atTop (𝓝 1) :=
      (Complex.continuous_re.tendsto 1).comp
        (EisensteinSeries.tendsto_E_atImInfty (k := 6) (by norm_num) ⟨3, rfl⟩ |>.comp hatIm)
    have hΔ_lim : Tendsto ΔPos atTop (𝓝 0) :=
      (Complex.continuous_re.tendsto 0).comp
        (ModularForm.discriminant_isZeroAtImInfty.comp hatIm)
    have hev_T : ∀ᶠ t : ℝ in atTop, 1 < t ∧ 0 < E6Pos t ∧ J < jPos t := by
      have h1 : ∀ᶠ t : ℝ in atTop, (1 / 2 : ℝ) < E4Pos t :=
        hE4_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
      have h2 : ∀ᶠ t : ℝ in atTop, (0 : ℝ) < E6Pos t :=
        hE6_lim.eventually (Ioi_mem_nhds zero_lt_one)
      set ε : ℝ := (1 / 16 : ℝ) / (|J| + 1)
      have hε_pos : 0 < ε := by positivity
      have h3 : ∀ᶠ t : ℝ in atTop, |ΔPos t| < ε := by
        have hdist := hΔ_lim.eventually (Metric.ball_mem_nhds (0 : ℝ) hε_pos)
        filter_upwards [hdist] with t ht
        simpa [Real.dist_eq] using ht
      filter_upwards [Filter.eventually_gt_atTop (1 : ℝ), h1, h2, h3] with t ht1 he4 he6 hδ
      have ht_pos : 0 < t := zero_lt_one.trans ht1
      have hray_t : rayPos t = tauPosRay t ht_pos := hrayPos_eq (by linarith)
      have hΔ_pos : 0 < ΔPos t := by
        dsimp [ΔPos]; rw [hray_t]
        exact (real_E4_E6_discriminant_of_real_q (tauPosRay t ht_pos) (cexp_tauPosRay t ht_pos)
          (hqPos_abs ht_pos).2.1 (hqPos_abs ht_pos).2.2.ne').2.2.2.2.1 (hqPos_abs ht_pos).2.2
      have habs_Δ : ΔPos t < ε := by rwa [abs_of_pos hΔ_pos] at hδ
      have hj_gt : |J| + 1 < jPos t := by
        dsimp [jPos]
        have he4_3 : (1 / 8 : ℝ) < (E4Pos t) ^ 3 :=
          calc (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ 3 := by norm_num
            _ < (E4Pos t) ^ 3 := pow_lt_pow_left₀ he4 (by norm_num) (by decide : 3 ≠ 0)
        have hbound : (|J| + 1) * (ΔPos t) < (E4Pos t) ^ 3 := by
          have hmul : (|J| + 1) * (ΔPos t) < (|J| + 1) * ε :=
            mul_lt_mul_of_pos_left habs_Δ (by positivity)
          have hε_val : (|J| + 1) * ε = 1 / 16 := by
            dsimp [ε]; field_simp [show |J| + 1 ≠ 0 by positivity]
          linarith
        exact (lt_div_iff₀ hΔ_pos).mpr hbound
      exact ⟨ht1, he6, lt_of_le_of_lt (by linarith [le_abs_self J]) hj_gt⟩
    obtain ⟨T, hT1, hE6_T, hj_T⟩ := hev_T.exists
    have hcont_ray : ContinuousOn (fun t : ℝ ↦ I * (t : ℂ)) (Set.Icc 1 T) := by fun_prop
    have him_ray : ∀ t ∈ Set.Icc (1 : ℝ) T, (I * (t : ℂ)) ∈ upperHalfPlaneSet := by
      intro t ht; change 0 < (I * (t : ℂ)).im; simp; linarith [ht.1]
    have hE4_cont : ContinuousOn E4Pos (Set.Icc 1 T) := by
      have hmd : DifferentiableOn ℂ (E₄ ∘ ofComplex) upperHalfPlaneSet := by
        rw [← UpperHalfPlane.mdifferentiable_iff]; exact E₄.holo'
      have hc : ContinuousOn (fun t : ℝ ↦ ((E₄ ∘ ofComplex) (I * (t : ℂ))).re) (Set.Icc 1 T) :=
        Complex.continuous_re.comp_continuousOn (hmd.continuousOn.comp hcont_ray him_ray)
      refine hc.congr fun t ht ↦ ?_
      dsimp [E4Pos, Function.comp]
      rw [hrayPos_eq (by linarith [ht.1] : (1 / 2 : ℝ) ≤ t),
        ofComplex_apply_of_im_pos (him_ray t ht)]
      rfl
    have hE6_cont : ContinuousOn E6Pos (Set.Icc 1 T) := by
      have hmd : DifferentiableOn ℂ (E₆ ∘ ofComplex) upperHalfPlaneSet := by
        rw [← UpperHalfPlane.mdifferentiable_iff]; exact E₆.holo'
      have hc : ContinuousOn (fun t : ℝ ↦ ((E₆ ∘ ofComplex) (I * (t : ℂ))).re) (Set.Icc 1 T) :=
        Complex.continuous_re.comp_continuousOn (hmd.continuousOn.comp hcont_ray him_ray)
      refine hc.congr fun t ht ↦ ?_
      dsimp [E6Pos, Function.comp]
      rw [hrayPos_eq (by linarith [ht.1] : (1 / 2 : ℝ) ≤ t),
        ofComplex_apply_of_im_pos (him_ray t ht)]
      rfl
    have hΔ_cont : ContinuousOn ΔPos (Set.Icc 1 T) := by
      have hmd : DifferentiableOn ℂ (CuspForm.discriminant ∘ ofComplex) upperHalfPlaneSet := by
        rw [← UpperHalfPlane.mdifferentiable_iff]; exact CuspForm.discriminant.holo'
      have hc : ContinuousOn (fun t : ℝ ↦ ((CuspForm.discriminant ∘ ofComplex) (I * (t : ℂ))).re)
          (Set.Icc 1 T) :=
        Complex.continuous_re.comp_continuousOn (hmd.continuousOn.comp hcont_ray him_ray)
      refine hc.congr fun t ht ↦ ?_
      dsimp [ΔPos, Function.comp]
      rw [hrayPos_eq (by linarith [ht.1] : (1 / 2 : ℝ) ≤ t),
        ofComplex_apply_of_im_pos (him_ray t ht)]
      rfl
    have hΔ_ne_on : ∀ t ∈ Set.Icc (1 : ℝ) T, ΔPos t ≠ 0 := by
      intro t ht
      have ht_pos : 0 < t := by linarith [ht.1]
      dsimp [ΔPos]; rw [hrayPos_eq (by linarith [ht.1])]
      exact ((real_E4_E6_discriminant_of_real_q (tauPosRay t ht_pos) (cexp_tauPosRay t ht_pos)
        (hqPos_abs ht_pos).2.1 (hqPos_abs ht_pos).2.2.ne').2.2.2.2.1 (hqPos_abs ht_pos).2.2).ne'
    have hj_cont : ContinuousOn jPos (Set.Icc 1 T) :=
      (hE4_cont.pow 3).div hΔ_cont hΔ_ne_on
    have hzero_imp : ∀ t ∈ Set.Icc (1 : ℝ) T, E6Pos t = 0 → jPos t = 1728 := by
      intro t ht hg0
      have ht_pos : 0 < t := by linarith [ht.1]
      have hray_t : rayPos t = tauPosRay t ht_pos := hrayPos_eq (by linarith [ht.1])
      obtain ⟨_, _, _, hr_div, _, _⟩ := real_E4_E6_discriminant_of_real_q (tauPosRay t ht_pos)
        (cexp_tauPosRay t ht_pos) (hqPos_abs ht_pos).2.1 (hqPos_abs ht_pos).2.2.ne'
      have hr : ΔPos t = ((E4Pos t) ^ 3 - (E6Pos t) ^ 2) / 1728 := by
        dsimp [ΔPos, E4Pos, E6Pos]; rwa [hray_t]
      have hΔn := hΔ_ne_on t ht
      have he4_eq : (E4Pos t) ^ 3 = 1728 * ΔPos t := by rw [hr, hg0]; ring
      dsimp [jPos]; rw [he4_eq, mul_div_cancel_right₀ _ hΔn]
    obtain ⟨t, ht_Ioo, hjt_pos, hE6t_pos⟩ :=
      exists_Ioo_eq_and_pos_of_zero_implies_eq hT1 hj_cont hE6_cont hE6_one hE6_T hzero_imp
        hJ_gt hj_T
    have ht_pos : 0 < t := by linarith [ht_Ioo.1]
    have hray_t : rayPos t = tauPosRay t ht_pos := hrayPos_eq (by linarith [ht_Ioo.1])
    have hjt : (E₄ (tauPosRay t ht_pos)).re ^ 3 /
        (ModularForm.discriminant (tauPosRay t ht_pos)).re = J := by
      dsimp [jPos, E4Pos, ΔPos] at hjt_pos; rwa [hray_t] at hjt_pos
    have hE6_raw : 0 < (E₆ (tauPosRay t ht_pos)).re := by
      dsimp [E6Pos] at hE6t_pos; rwa [hray_t] at hE6t_pos
    rcases lt_or_gt_of_ne hB_r_ne0 with hB_neg | hB_pos
    · exact ⟨tauPosRay t ht_pos, qPos t, (hqPos_abs ht_pos).1, (hqPos_abs ht_pos).2.1,
        cexp_tauPosRay t ht_pos, hjt, by nlinarith⟩
    · set t' : ℝ := t⁻¹
      have ht'_pos : 0 < t' := inv_pos.mpr ht_pos
      obtain ⟨hE6_t', hj_t'⟩ := hS_tau ht_pos
      refine ⟨tauPosRay t' ht'_pos, qPos t', (hqPos_abs ht'_pos).1, (hqPos_abs ht'_pos).2.1,
        cexp_tauPosRay t' ht'_pos, hj_t'.trans hjt, ?_⟩
      rw [hE6_t']
      have ht6 : 0 < t ^ 6 := pow_pos ht_pos 6
      exact mul_pos (by nlinarith) hB_pos

end ComplexEisensteinAndRealPeriodExistence

/-! ## Section 2B: Complex Roquette–Tate Identity, Holomorphic Derivatives, and Addition Law -/

section ComplexTateUniformization

theorem complex_summable_tateZetaKernel_shift {q : ℂ} (hq1 : ‖q‖ < 1) (w : ℂ) :
    Summable (fun n : ℕ ↦ tateZetaKernel (q ^ (n + 1) * w)) := by
  have hpow0 : Tendsto (fun n : ℕ ↦ ‖q‖ ^ (n + 1) * ‖w‖) atTop (𝓝 0) := by
    simpa only [zero_mul, Function.comp_def] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1).comp
        (tendsto_add_atTop_nat 1)).mul_const ‖w‖
  have hev : ∀ᶠ n : ℕ in atTop, ‖q ^ (n + 1) * w‖ ≤ 1 / 2 := by
    filter_upwards [hpow0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
    rw [norm_mul, norm_pow]
    exact le_of_lt hn
  refine Summable.of_norm_bounded_eventually_nat
    (g := fun n : ℕ ↦ (2 * ‖w‖) * ‖q‖ ^ (n + 1))
    (((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg q) hq1)).mul_left _)
    ?_
  filter_upwards [hev] with n hn
  unfold tateZetaKernel
  rw [norm_div, norm_mul, norm_pow]
  have hden : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - q ^ (n + 1) * w‖ := by
    have hrev := norm_sub_norm_le (1 : ℂ) (q ^ (n + 1) * w)
    rw [norm_one] at hrev; linarith
  rw [div_le_iff₀ (by linarith)]
  calc ‖q‖ ^ (n + 1) * ‖w‖ = (2 * ‖w‖ * ‖q‖ ^ (n + 1)) * (1 / 2) := by ring
    _ ≤ (2 * ‖w‖ * ‖q‖ ^ (n + 1)) * ‖(1 : ℂ) - q ^ (n + 1) * w‖ :=
        mul_le_mul_of_nonneg_left hden (by positivity)

theorem complex_summable_tateXKernel_shift {q : ℂ} (hq1 : ‖q‖ < 1) (w : ℂ) :
    Summable (fun n : ℕ ↦ tateXKernel (q ^ (n + 1) * w)) := by
  have hpow0 : Tendsto (fun n : ℕ ↦ ‖q‖ ^ (n + 1) * ‖w‖) atTop (𝓝 0) := by
    simpa only [zero_mul, Function.comp_def] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1).comp
        (tendsto_add_atTop_nat 1)).mul_const ‖w‖
  have hev : ∀ᶠ n : ℕ in atTop, ‖q ^ (n + 1) * w‖ ≤ 1 / 2 := by
    filter_upwards [hpow0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
    rw [norm_mul, norm_pow]; exact le_of_lt hn
  refine Summable.of_norm_bounded_eventually_nat
    (g := fun n : ℕ ↦ (4 * ‖w‖) * ‖q‖ ^ (n + 1))
    (((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg q) hq1)).mul_left _)
    ?_
  filter_upwards [hev] with n hn
  unfold tateXKernel
  rw [norm_div, norm_mul, norm_pow, norm_pow]
  have hden1 : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - q ^ (n + 1) * w‖ := by
    have hrev := norm_sub_norm_le (1 : ℂ) (q ^ (n + 1) * w)
    rw [norm_one] at hrev; linarith
  have hden : (1 / 4 : ℝ) ≤ ‖(1 : ℂ) - q ^ (n + 1) * w‖ ^ 2 := by nlinarith
  rw [div_le_iff₀ (by linarith)]
  calc ‖q‖ ^ (n + 1) * ‖w‖ = (4 * ‖w‖ * ‖q‖ ^ (n + 1)) * (1 / 4) := by ring
    _ ≤ (4 * ‖w‖ * ‖q‖ ^ (n + 1)) * ‖(1 : ℂ) - q ^ (n + 1) * w‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hden (by positivity)

theorem complex_summable_tateXKernel_inv_shift {q : ℂ} (hq1 : ‖q‖ < 1) (w : ℂ) :
    Summable (fun n : ℕ ↦ tateXKernel (q ^ (n + 1) * w)⁻¹) := by
  simpa only [tateXKernel_inv] using complex_summable_tateXKernel_shift hq1 w

theorem complex_summable_tateYKernel_shift {q : ℂ} (hq1 : ‖q‖ < 1) (w : ℂ) :
    Summable (fun n : ℕ ↦ tateYKernel (q ^ (n + 1) * w)) := by
  have hpow0 : Tendsto (fun n : ℕ ↦ ‖q‖ ^ (n + 1) * ‖w‖) atTop (𝓝 0) := by
    simpa only [zero_mul, Function.comp_def] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1).comp
        (tendsto_add_atTop_nat 1)).mul_const ‖w‖
  have hev : ∀ᶠ n : ℕ in atTop, ‖q ^ (n + 1) * w‖ ≤ 1 / 2 := by
    filter_upwards [hpow0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
    rw [norm_mul, norm_pow]; exact le_of_lt hn
  refine Summable.of_norm_bounded_eventually_nat
    (g := fun n : ℕ ↦ (8 * ‖w‖) * ‖q‖ ^ (n + 1))
    (((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg q) hq1)).mul_left _)
    ?_
  filter_upwards [hev] with n hn
  unfold tateYKernel
  rw [norm_div, norm_pow, norm_pow]
  have hden1 : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - q ^ (n + 1) * w‖ := by
    have hrev := norm_sub_norm_le (1 : ℂ) (q ^ (n + 1) * w)
    rw [norm_one] at hrev; linarith
  have hden : (1 / 8 : ℝ) ≤ ‖(1 : ℂ) - q ^ (n + 1) * w‖ ^ 3 :=
    calc (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ 3 := by norm_num
      _ ≤ ‖(1 : ℂ) - q ^ (n + 1) * w‖ ^ 3 := pow_le_pow_left₀ (by norm_num) hden1 3
  have hnum : ‖q ^ (n + 1) * w‖ ^ 2 ≤ ‖q‖ ^ (n + 1) * ‖w‖ := by
    have hle1 : ‖q ^ (n + 1) * w‖ ≤ 1 := hn.trans (by norm_num)
    calc ‖q ^ (n + 1) * w‖ ^ 2 = ‖q ^ (n + 1) * w‖ * ‖q ^ (n + 1) * w‖ := sq _
      _ ≤ ‖q ^ (n + 1) * w‖ * 1 := mul_le_mul_of_nonneg_left hle1 (norm_nonneg _)
      _ = ‖q‖ ^ (n + 1) * ‖w‖ := by rw [mul_one, norm_mul, norm_pow]
  rw [div_le_iff₀ (by linarith)]
  calc ‖q ^ (n + 1) * w‖ ^ 2 ≤ ‖q‖ ^ (n + 1) * ‖w‖ := hnum
    _ = (8 * ‖w‖ * ‖q‖ ^ (n + 1)) * (1 / 8) := by ring
    _ ≤ (8 * ‖w‖ * ‖q‖ ^ (n + 1)) * ‖(1 : ℂ) - q ^ (n + 1) * w‖ ^ 3 :=
        mul_le_mul_of_nonneg_left hden (by positivity)

theorem complex_summable_tateYKernel_inv_shift {q : ℂ} (hq1 : ‖q‖ < 1) (w : ℂ) :
    Summable (fun n : ℕ ↦ tateYKernel (q ^ (n + 1) * w)⁻¹) := by
  have hs := (complex_summable_tateYKernel_shift hq1 w).add
    (complex_summable_tateXKernel_shift hq1 w)
  have hneg := hs.neg
  refine hneg.congr fun n ↦ ?_
  have hid := tateYKernel_inv_add_tateYKernel_add_tateXKernel (q ^ (n + 1) * w)
  linear_combination -hid

theorem complex_tateShortX_zpow_mul {u q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (m : ℤ) :
    tateShortX (q ^ m * u) q = tateShortX u q := by
  simp only [tateShortX, tateX,
    bilateralTateSum_zpow_mul hq0 (complex_summable_tateXKernel_shift hq1)
      (complex_summable_tateXKernel_inv_shift hq1) m]

theorem complex_tateShortY_zpow_mul {u q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (m : ℤ) :
    tateShortY (q ^ m * u) q = tateShortY u q := by
  simp only [tateShortY, tateY, tateX,
    bilateralTateSum_zpow_mul hq0 (complex_summable_tateYKernel_shift hq1)
      (complex_summable_tateYKernel_inv_shift hq1) m,
    bilateralTateSum_zpow_mul hq0 (complex_summable_tateXKernel_shift hq1)
      (complex_summable_tateXKernel_inv_shift hq1) m]

theorem complex_tateShortY_inv {u q : ℂ} (hq1 : ‖q‖ < 1) :
    tateShortY u⁻¹ q = -tateShortY u q := by
  have hsum : (tateY u⁻¹ q) + (tateY u q) + (tateX u q) = 0 := by
    unfold tateY tateX bilateralTateSum
    rw [inv_inv]
    have hs1 := (complex_summable_tateYKernel_shift hq1 u⁻¹).add
      (complex_summable_tateYKernel_inv_shift hq1 u)
    have hs2 := (complex_summable_tateYKernel_shift hq1 u).add
      (complex_summable_tateYKernel_inv_shift hq1 u⁻¹)
    have hs3 := (complex_summable_tateXKernel_shift hq1 u).add
      (complex_summable_tateXKernel_inv_shift hq1 u⁻¹)
    have htsum : (∑' n : ℕ, (tateYKernel (q ^ (n + 1) * u⁻¹) + tateYKernel (q ^ (n + 1) * u)⁻¹)) +
        (∑' n : ℕ, (tateYKernel (q ^ (n + 1) * u) + tateYKernel (q ^ (n + 1) * u⁻¹)⁻¹)) +
        (∑' n : ℕ, (tateXKernel (q ^ (n + 1) * u) + tateXKernel (q ^ (n + 1) * u⁻¹)⁻¹)) = 0 := by
      rw [← hs1.tsum_add hs2, ← (hs1.add hs2).tsum_add hs3]
      convert tsum_zero with n
      have hv := tateYKernel_inv_add_tateYKernel_add_tateXKernel (q ^ (n + 1) * u)
      have hw := tateYKernel_inv_add_tateYKernel_add_tateXKernel (q ^ (n + 1) * u⁻¹)
      rw [tateXKernel_inv]
      linear_combination hv + hw
    have hlead := tateYKernel_inv_add_tateYKernel_add_tateXKernel u
    linear_combination hlead + htsum
  unfold tateShortY
  rw [tateX_inv]
  linear_combination hsum

theorem complex_tateZeta_inv {u q : ℂ} (hu0 : u ≠ 0) (hu1 : u ≠ 1) :
    tateZeta u⁻¹ q = -tateZeta u q := by
  unfold tateZeta
  rw [inv_inv]
  have htsum : (∑' n : ℕ, (tateZetaKernel (q ^ (n + 1) * u⁻¹) -
      tateZetaKernel (q ^ (n + 1) * u))) =
      -(∑' n : ℕ, (tateZetaKernel (q ^ (n + 1) * u) -
        tateZetaKernel (q ^ (n + 1) * u⁻¹))) := by
    rw [← tsum_neg]
    refine tsum_congr fun n ↦ by ring
  rw [htsum]
  have hlead := tateZetaKernel_add_inv hu0 hu1
  linear_combination hlead

theorem complex_tendsto_tateZetaPartial {u q : ℂ} (hq1 : ‖q‖ < 1) :
    Tendsto (fun N : ℕ ↦ tateZetaPartial N u q) atTop (𝓝 (tateZeta u q)) := by
  unfold tateZetaPartial tateZeta
  have hs := ((complex_summable_tateZetaKernel_shift hq1 u).sub
    (complex_summable_tateZetaKernel_shift hq1 u⁻¹)).hasSum
  exact tendsto_const_nhds.add hs.tendsto_sum_nat

theorem complex_tendsto_tateXPartial {u q : ℂ} (hq1 : ‖q‖ < 1) :
    Tendsto (fun N : ℕ ↦ tateXPartial N u q - 2 * tateS 1 q + 1 / 12) atTop
      (𝓝 (tateShortX u q)) := by
  unfold tateXPartial tateShortX
  rw [tateX_eq_series]
  have hs := ((complex_summable_tateXKernel_shift hq1 u).add
    (complex_summable_tateXKernel_shift hq1 u⁻¹)).hasSum
  exact ((tendsto_const_nhds.add hs.tendsto_sum_nat).sub tendsto_const_nhds).add tendsto_const_nhds

theorem complex_tendsto_tateS1Triangular {q : ℂ} (hq1 : ‖q‖ < 1) :
    Tendsto (fun N : ℕ ↦ tateS1Triangular N q) atTop (𝓝 (tateS 1 q)) := by
  have hs_lam := complex_summable_tateS_term hq1 (by norm_num : 1 ≤ 1)
  have hmain : Tendsto
      (fun N : ℕ ↦ ∑ i ∈ Finset.range N, ((i + 1 : ℕ) : ℂ) * tateZetaKernel (q ^ (i + 1)))
      atTop (𝓝 (tateS 1 q)) := by
    unfold tateS lambertSeries
    have hs1 : Summable (fun i : ℕ ↦ lambertTerm (fun n ↦ (n : ℤ) ^ 1) q (i + 1)) :=
      (summable_nat_add_iff 1).mpr hs_lam
    have hshift : (∑' n : ℕ, lambertTerm (fun n ↦ (n : ℤ) ^ 1) q n) =
        ∑' i : ℕ, ((i + 1 : ℕ) : ℂ) * tateZetaKernel (q ^ (i + 1)) := by
      rw [← hs_lam.sum_add_tsum_nat_add 1]
      simp only [Finset.sum_range_one, lambertTerm, ↓reduceIte, zero_add]
      refine tsum_congr fun i ↦ ?_
      simp [tateZetaKernel, mul_div_assoc]
    rw [hshift]
    have hs' : Summable (fun i : ℕ ↦ ((i + 1 : ℕ) : ℂ) * tateZetaKernel (q ^ (i + 1))) :=
      hs1.congr fun i ↦ by simp [lambertTerm, tateZetaKernel, mul_div_assoc]
    exact hs'.hasSum.tendsto_sum_nat
  have hrem : Tendsto
      (fun N : ℕ ↦ ∑ i ∈ Finset.range N,
        ((N - i : ℕ) : ℂ) * tateZetaKernel (q ^ (N + 1 + i))) atTop (𝓝 0) := by
    set c_den : ℝ := 1 - ‖q‖
    have hc_pos : 0 < c_den := sub_pos.mpr hq1
    have hlim0 : Tendsto (fun N : ℕ ↦ (c_den⁻¹) * ((N : ℝ) ^ 2 * ‖q‖ ^ N)) atTop (𝓝 0) := by
      have hs := summable_norm_pow_mul_geometric_of_norm_lt_one (R := ℂ) 2 hq1
      have ht := hs.tendsto_atTop_zero
      simpa only [mul_zero, norm_mul, norm_pow, Complex.norm_natCast] using
        ht.const_mul (c_den⁻¹)
    refine squeeze_zero_norm (fun N ↦ ?_) hlim0
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ i ∈ Finset.range N,
        ‖((N - i : ℕ) : ℂ) * tateZetaKernel (q ^ (N + 1 + i))‖ ≤
          c_den⁻¹ * ((N : ℝ) * ‖q‖ ^ N) := by
      intro i hi
      have hlt : i < N := Finset.mem_range.mp hi
      unfold tateZetaKernel
      rw [norm_mul, norm_div, Complex.norm_natCast, norm_pow]
      have hden_ge : c_den ≤ ‖(1 : ℂ) - q ^ (N + 1 + i)‖ := by
        have hrev := norm_sub_norm_le (1 : ℂ) (q ^ (N + 1 + i))
        have hpow_le : ‖q ^ (N + 1 + i)‖ ≤ ‖q‖ := by
          rw [norm_pow]
          simpa using pow_le_pow_of_le_one (norm_nonneg q) hq1.le (by omega : 1 ≤ N + 1 + i)
        rw [norm_one] at hrev; dsimp [c_den]; linarith
      have h1 : ‖q‖ ^ (N + 1 + i) / ‖(1 : ℂ) - q ^ (N + 1 + i)‖ ≤ c_den⁻¹ * ‖q‖ ^ N := by
        rw [div_le_iff₀ (lt_of_lt_of_le hc_pos hden_ge)]
        have hp : ‖q‖ ^ (N + 1 + i) ≤ ‖q‖ ^ N :=
          pow_le_pow_of_le_one (norm_nonneg q) hq1.le (by omega)
        calc ‖q‖ ^ (N + 1 + i) ≤ ‖q‖ ^ N := hp
          _ = (c_den⁻¹ * ‖q‖ ^ N) * c_den := by field_simp [hc_pos.ne']
          _ ≤ (c_den⁻¹ * ‖q‖ ^ N) * ‖(1 : ℂ) - q ^ (N + 1 + i)‖ :=
              mul_le_mul_of_nonneg_left hden_ge (by positivity)
      have hni : ((N - i : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N i
      calc ((N - i : ℕ) : ℝ) * (‖q‖ ^ (N + 1 + i) / ‖(1 : ℂ) - q ^ (N + 1 + i)‖)
          ≤ (N : ℝ) * (c_den⁻¹ * ‖q‖ ^ N) :=
            mul_le_mul hni h1 (by positivity) (Nat.cast_nonneg N)
        _ = c_den⁻¹ * ((N : ℝ) * ‖q‖ ^ N) := by ring
    calc ∑ i ∈ Finset.range N, ‖((N - i : ℕ) : ℂ) * tateZetaKernel (q ^ (N + 1 + i))‖
        ≤ ∑ _i ∈ Finset.range N, c_den⁻¹ * ((N : ℝ) * ‖q‖ ^ N) := Finset.sum_le_sum hterm
      _ = (N : ℝ) * (c_den⁻¹ * ((N : ℝ) * ‖q‖ ^ N)) := by simp
      _ = c_den⁻¹ * ((N : ℝ) ^ 2 * ‖q‖ ^ N) := by ring
  simpa only [tateS1Triangular, Finset.sum_add_distrib, add_zero] using hmain.add hrem

theorem complex_eventually_norm_tateZetaKernel_shift_le {w q : ℂ} (hq1 : ‖q‖ < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      ‖tateZetaKernel (q ^ n * w)‖ ≤ C * ‖q‖ ^ n := by
  have hpow0 : Tendsto (fun n : ℕ ↦ ‖q‖ ^ n * ‖w‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1).mul_const ‖w‖
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
    (hpow0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let B : ℝ := (Finset.range (K₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩
    (fun k ↦ if ‖q‖ = 0 then (1 : ℝ) else ‖tateZetaKernel (q ^ (k + 1) * w)‖ / ‖q‖ ^ (k + 1))
  let C : ℝ := max (max 1 (2 * ‖w‖)) B
  refine ⟨C, (le_max_left 1 _).trans (le_max_left _ _), fun n hn ↦ ?_⟩
  by_cases hge : K₀ ≤ n
  · have hlt_half : ‖q ^ n * w‖ < 1 / 2 := by rw [norm_mul, norm_pow]; exact hK₀ n hge
    have hden : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - q ^ n * w‖ := by
      have hrev := norm_sub_norm_le (1 : ℂ) (q ^ n * w)
      rw [norm_one] at hrev; linarith
    unfold tateZetaKernel
    rw [norm_div, norm_mul, norm_pow, div_le_iff₀ (by linarith)]
    have h2w : 2 * ‖w‖ ≤ C := (le_max_right 1 _).trans (le_max_left _ _)
    calc ‖q‖ ^ n * ‖w‖ = (2 * ‖w‖) * ‖q‖ ^ n * (1 / 2) := by ring
      _ ≤ C * ‖q‖ ^ n * ‖(1 : ℂ) - q ^ n * w‖ :=
          mul_le_mul (mul_le_mul_of_nonneg_right h2w (pow_nonneg (norm_nonneg q) n)) hden
            (by norm_num) (mul_nonneg (zero_le_one.trans ((le_max_left 1 _).trans (le_max_left _ _)))
              (pow_nonneg (norm_nonneg q) n))
  · by_cases hq0 : ‖q‖ = 0
    · have hqn : q ^ n = 0 := norm_eq_zero.mp (by rw [norm_pow, hq0, zero_pow (by omega)])
      have hC0 : 0 ≤ C := zero_le_one.trans ((le_max_left 1 _).trans (le_max_left _ _))
      simp [hqn, tateZetaKernel, mul_nonneg hC0 (pow_nonneg (norm_nonneg q) n)]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have hk : k ∈ Finset.range (K₀ + 1) := Finset.mem_range.mpr (by omega)
      have hpos : 0 < ‖q‖ ^ (k + 1) := pow_pos (lt_of_le_of_ne (norm_nonneg q) (Ne.symm hq0)) _
      have hle_B : ‖tateZetaKernel (q ^ (k + 1) * w)‖ / ‖q‖ ^ (k + 1) ≤ B := by
        dsimp only [B]
        have hs := Finset.le_sup'
          (f := fun j ↦ if ‖q‖ = 0 then (1 : ℝ) else
            ‖tateZetaKernel (q ^ (j + 1) * w)‖ / ‖q‖ ^ (j + 1)) hk
        simpa [hq0] using hs
      exact (div_le_iff₀ hpos).mp (hle_B.trans (le_max_right _ _))

theorem complex_tendsto_tateZetaSelfRem_zero {u q : ℂ} (hq1 : ‖q‖ < 1) :
    Tendsto (fun N : ℕ ↦ tateZetaSelfRem N u q) atTop (𝓝 0) := by
  obtain ⟨C₁, hC₁, hb₁⟩ := complex_eventually_norm_tateZetaKernel_shift_le (w := u) hq1
  obtain ⟨C₂, _, hb₂⟩ := complex_eventually_norm_tateZetaKernel_shift_le (w := u⁻¹) hq1
  obtain ⟨C₀, _, hb₀⟩ := complex_eventually_norm_tateZetaKernel_shift_le (w := 1) hq1
  let C : ℝ := max (max C₁ C₂) C₀
  have hC1 : 1 ≤ C := hC₁.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  have hlim0 : Tendsto (fun N : ℕ ↦ (8 * C ^ 2) * ((N : ℝ) ^ 2 * ‖q‖ ^ N)) atTop (𝓝 0) := by
    have hs := summable_norm_pow_mul_geometric_of_norm_lt_one (R := ℂ) 2 hq1
    simpa only [mul_zero, norm_mul, norm_pow, Complex.norm_natCast] using
      hs.tendsto_atTop_zero.const_mul (8 * C ^ 2)
  refine squeeze_zero_norm (fun N ↦ ?_) hlim0
  unfold tateZetaSelfRem
  rw [norm_mul, norm_neg, Complex.norm_two]
  have hsum_le : ‖∑ i ∈ Finset.range N,
      (tateZetaKernel (q ^ (i + 1) * u) + tateZetaKernel (q ^ (i + 1) * u⁻¹)) *
        ∑ j ∈ Finset.range (2 * (i + 1)), tateZetaKernel (q ^ (N - i + j))‖ ≤
      4 * C ^ 2 * ((N : ℝ) ^ 2 * ‖q‖ ^ N) := by
    refine (norm_sum_le _ _).trans ?_
    have hterm_i : ∀ i ∈ Finset.range N,
        ‖(tateZetaKernel (q ^ (i + 1) * u) + tateZetaKernel (q ^ (i + 1) * u⁻¹)) *
          ∑ j ∈ Finset.range (2 * (i + 1)), tateZetaKernel (q ^ (N - i + j))‖ ≤
        4 * C ^ 2 * ((N : ℝ) * ‖q‖ ^ N) := by
      intro i hi
      have hlt : i < N := Finset.mem_range.mp hi
      rw [norm_mul]
      have hp : ‖tateZetaKernel (q ^ (i + 1) * u) + tateZetaKernel (q ^ (i + 1) * u⁻¹)‖ ≤
          2 * C * ‖q‖ ^ (i + 1) := by
        have h1 : ‖tateZetaKernel (q ^ (i + 1) * u)‖ ≤ C * ‖q‖ ^ (i + 1) :=
          (hb₁ (i + 1) (by omega)).trans
            (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _))
              (pow_nonneg (norm_nonneg q) _))
        have h2 : ‖tateZetaKernel (q ^ (i + 1) * u⁻¹)‖ ≤ C * ‖q‖ ^ (i + 1) :=
          (hb₂ (i + 1) (by omega)).trans
            (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _))
              (pow_nonneg (norm_nonneg q) _))
        linarith [norm_add_le (tateZetaKernel (q ^ (i + 1) * u))
          (tateZetaKernel (q ^ (i + 1) * u⁻¹))]
      have hinner : ‖∑ j ∈ Finset.range (2 * (i + 1)), tateZetaKernel (q ^ (N - i + j))‖ ≤
          (2 * (N : ℝ)) * (C * ‖q‖ ^ (N - i)) := by
        refine (norm_sum_le _ _).trans ?_
        have hterm_j : ∀ j ∈ Finset.range (2 * (i + 1)),
            ‖tateZetaKernel (q ^ (N - i + j))‖ ≤ C * ‖q‖ ^ (N - i) := by
          intro j _
          have hj1 : ‖tateZetaKernel (q ^ (N - i + j) * 1)‖ ≤ C * ‖q‖ ^ (N - i + j) :=
            (hb₀ (N - i + j) (by omega)).trans
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (norm_nonneg q) _))
          rw [mul_one] at hj1
          exact hj1.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (norm_nonneg q) hq1.le (by omega)) hC0)
        calc ∑ j ∈ Finset.range (2 * (i + 1)), ‖tateZetaKernel (q ^ (N - i + j))‖
            ≤ ∑ _j ∈ Finset.range (2 * (i + 1)), C * ‖q‖ ^ (N - i) := Finset.sum_le_sum hterm_j
          _ = ((2 * (i + 1) : ℕ) : ℝ) * (C * ‖q‖ ^ (N - i)) := by simp
          _ ≤ (2 * (N : ℝ)) * (C * ‖q‖ ^ (N - i)) := by
              refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hC0 (pow_nonneg (norm_nonneg q) _))
              exact_mod_cast (by omega : 2 * (i + 1) ≤ 2 * N)
      have hpow_prod : ‖q‖ ^ (i + 1) * ‖q‖ ^ (N - i) ≤ ‖q‖ ^ N := by
        rw [← pow_add]
        exact pow_le_pow_of_le_one (norm_nonneg q) hq1.le (by omega)
      calc ‖tateZetaKernel (q ^ (i + 1) * u) + tateZetaKernel (q ^ (i + 1) * u⁻¹)‖ *
              ‖∑ j ∈ Finset.range (2 * (i + 1)), tateZetaKernel (q ^ (N - i + j))‖
          ≤ (2 * C * ‖q‖ ^ (i + 1)) * ((2 * (N : ℝ)) * (C * ‖q‖ ^ (N - i))) :=
            mul_le_mul hp hinner (norm_nonneg _) (by positivity)
        _ = 4 * C ^ 2 * (N : ℝ) * (‖q‖ ^ (i + 1) * ‖q‖ ^ (N - i)) := by ring
        _ ≤ 4 * C ^ 2 * (N : ℝ) * ‖q‖ ^ N :=
            mul_le_mul_of_nonneg_left hpow_prod (by positivity)
        _ = 4 * C ^ 2 * ((N : ℝ) * ‖q‖ ^ N) := by ring
    calc ∑ i ∈ Finset.range N, _
        ≤ ∑ _i ∈ Finset.range N, 4 * C ^ 2 * ((N : ℝ) * ‖q‖ ^ N) := Finset.sum_le_sum hterm_i
      _ = (N : ℝ) * (4 * C ^ 2 * ((N : ℝ) * ‖q‖ ^ N)) := by simp
      _ = 4 * C ^ 2 * ((N : ℝ) ^ 2 * ‖q‖ ^ N) := by ring
  linarith

theorem complex_tendsto_tateZetaCrossRem_zero {u₁ u₂ u₃ q : ℂ} (hq1 : ‖q‖ < 1) :
    Tendsto (fun N : ℕ ↦ tateZetaCrossRem N u₁ u₂ u₃ q) atTop (𝓝 0) := by
  obtain ⟨C₁, hC₁, hb₁⟩ := complex_eventually_norm_tateZetaKernel_shift_le (w := u₁) hq1
  obtain ⟨C₁', _, hb₁'⟩ := complex_eventually_norm_tateZetaKernel_shift_le (w := u₁⁻¹) hq1
  obtain ⟨C₂, _, hb₂⟩ := complex_eventually_norm_tateZetaKernel_shift_le (w := u₂) hq1
  obtain ⟨C₂', _, hb₂'⟩ := complex_eventually_norm_tateZetaKernel_shift_le (w := u₂⁻¹) hq1
  obtain ⟨C₃, _, hb₃⟩ := complex_eventually_norm_tateZetaKernel_shift_le (w := u₃) hq1
  obtain ⟨C₃', _, hb₃'⟩ := complex_eventually_norm_tateZetaKernel_shift_le (w := u₃⁻¹) hq1
  let C : ℝ := max (max (max C₁ C₁') (max C₂ C₂')) (max C₃ C₃')
  have hC1 : 1 ≤ C := hC₁.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  have hlim0 : Tendsto (fun N : ℕ ↦ (6 * C ^ 2) * ((N : ℝ) ^ 2 * ‖q‖ ^ N)) atTop (𝓝 0) := by
    have hs := summable_norm_pow_mul_geometric_of_norm_lt_one (R := ℂ) 2 hq1
    simpa only [mul_zero, norm_mul, norm_pow, Complex.norm_natCast] using
      hs.tendsto_atTop_zero.const_mul (6 * C ^ 2)
  refine squeeze_zero_norm (fun N ↦ ?_) hlim0
  unfold tateZetaCrossRem
  refine (norm_sum_le _ _).trans ?_
  have hterm_i : ∀ i ∈ Finset.range N,
      ‖∑ j ∈ Finset.range (i + 1),
        tateZetaCrossPair (i + 1) (N - i + j) u₁ u₂ u₃ q‖ ≤
      6 * C ^ 2 * ((N : ℝ) * ‖q‖ ^ N) := by
    intro i hi
    have hlt : i < N := Finset.mem_range.mp hi
    refine (norm_sum_le _ _).trans ?_
    have hterm_j : ∀ j ∈ Finset.range (i + 1),
        ‖tateZetaCrossPair (i + 1) (N - i + j) u₁ u₂ u₃ q‖ ≤ 6 * C ^ 2 * ‖q‖ ^ N := by
      intro j _
      set a := i + 1
      set b := N - i + j
      have ha : 1 ≤ a := by omega
      have hb : 1 ≤ b := by omega
      have hab : N ≤ a + b := by omega
      have hpair : ∀ {w₁ w₂ : ℂ},
          ‖tateZetaKernel (q ^ a * w₁)‖ ≤ C * ‖q‖ ^ a →
          ‖tateZetaKernel (q ^ b * w₂)‖ ≤ C * ‖q‖ ^ b →
          ‖tateZetaKernel (q ^ a * w₁) * tateZetaKernel (q ^ b * w₂)‖ ≤ C ^ 2 * ‖q‖ ^ N := by
        intro w₁ w₂ h₁ h₂
        rw [norm_mul]
        calc ‖tateZetaKernel (q ^ a * w₁)‖ * ‖tateZetaKernel (q ^ b * w₂)‖
            ≤ (C * ‖q‖ ^ a) * (C * ‖q‖ ^ b) :=
              mul_le_mul h₁ h₂ (norm_nonneg _) (mul_nonneg hC0 (pow_nonneg (norm_nonneg q) _))
          _ = C ^ 2 * ‖q‖ ^ (a + b) := by rw [pow_add]; ring
          _ ≤ C ^ 2 * ‖q‖ ^ N :=
              mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg q) hq1.le hab)
                (sq_nonneg C)
      have hleC : ∀ {x : ℝ}, x ≤ C → ∀ {r : ℝ}, 0 ≤ r → x * r ≤ C * r :=
        fun {_} hx {_} hr ↦ mul_le_mul_of_nonneg_right hx hr
      have hqa0 : 0 ≤ ‖q‖ ^ a := pow_nonneg (norm_nonneg q) a
      have hqb0 : 0 ≤ ‖q‖ ^ b := pow_nonneg (norm_nonneg q) b
      have t1 := hpair ((hb₁ a ha).trans (hleC ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))) hqa0))
        ((hb₂ b hb).trans (hleC ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))) hqb0))
      have t2 := hpair ((hb₁' a ha).trans (hleC ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))) hqa0))
        ((hb₂' b hb).trans (hleC ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))) hqb0))
      have t3 := hpair ((hb₂ a ha).trans (hleC ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))) hqa0))
        ((hb₃ b hb).trans (hleC ((le_max_left _ _).trans (le_max_right _ _)) hqb0))
      have t4 := hpair ((hb₂' a ha).trans (hleC ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))) hqa0))
        ((hb₃' b hb).trans (hleC ((le_max_right _ _).trans (le_max_right _ _)) hqb0))
      have t5 := hpair ((hb₃ a ha).trans (hleC ((le_max_left _ _).trans (le_max_right _ _)) hqa0))
        ((hb₁ b hb).trans (hleC ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))) hqb0))
      have t6 := hpair ((hb₃' a ha).trans (hleC ((le_max_right _ _).trans (le_max_right _ _)) hqa0))
        ((hb₁' b hb).trans (hleC ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))) hqb0))
      unfold tateZetaCrossPair
      have na1 := norm_add_le
        (tateZetaKernel (q ^ a * u₁) * tateZetaKernel (q ^ b * u₂) +
          tateZetaKernel (q ^ a * u₁⁻¹) * tateZetaKernel (q ^ b * u₂⁻¹) +
          tateZetaKernel (q ^ a * u₂) * tateZetaKernel (q ^ b * u₃) +
          tateZetaKernel (q ^ a * u₂⁻¹) * tateZetaKernel (q ^ b * u₃⁻¹) +
          tateZetaKernel (q ^ a * u₃) * tateZetaKernel (q ^ b * u₁))
        (tateZetaKernel (q ^ a * u₃⁻¹) * tateZetaKernel (q ^ b * u₁⁻¹))
      have na2 := norm_add_le
        (tateZetaKernel (q ^ a * u₁) * tateZetaKernel (q ^ b * u₂) +
          tateZetaKernel (q ^ a * u₁⁻¹) * tateZetaKernel (q ^ b * u₂⁻¹) +
          tateZetaKernel (q ^ a * u₂) * tateZetaKernel (q ^ b * u₃) +
          tateZetaKernel (q ^ a * u₂⁻¹) * tateZetaKernel (q ^ b * u₃⁻¹))
        (tateZetaKernel (q ^ a * u₃) * tateZetaKernel (q ^ b * u₁))
      have na3 := norm_add_le
        (tateZetaKernel (q ^ a * u₁) * tateZetaKernel (q ^ b * u₂) +
          tateZetaKernel (q ^ a * u₁⁻¹) * tateZetaKernel (q ^ b * u₂⁻¹) +
          tateZetaKernel (q ^ a * u₂) * tateZetaKernel (q ^ b * u₃))
        (tateZetaKernel (q ^ a * u₂⁻¹) * tateZetaKernel (q ^ b * u₃⁻¹))
      have na4 := norm_add_le
        (tateZetaKernel (q ^ a * u₁) * tateZetaKernel (q ^ b * u₂) +
          tateZetaKernel (q ^ a * u₁⁻¹) * tateZetaKernel (q ^ b * u₂⁻¹))
        (tateZetaKernel (q ^ a * u₂) * tateZetaKernel (q ^ b * u₃))
      have na5 := norm_add_le
        (tateZetaKernel (q ^ a * u₁) * tateZetaKernel (q ^ b * u₂))
        (tateZetaKernel (q ^ a * u₁⁻¹) * tateZetaKernel (q ^ b * u₂⁻¹))
      linarith
    calc ∑ j ∈ Finset.range (i + 1), _
        ≤ ∑ _j ∈ Finset.range (i + 1), 6 * C ^ 2 * ‖q‖ ^ N := Finset.sum_le_sum hterm_j
      _ = ((i + 1 : ℕ) : ℝ) * (6 * C ^ 2 * ‖q‖ ^ N) := by simp
      _ ≤ (N : ℝ) * (6 * C ^ 2 * ‖q‖ ^ N) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (by omega : i + 1 ≤ N)
      _ = 6 * C ^ 2 * ((N : ℝ) * ‖q‖ ^ N) := by ring
  calc ∑ i ∈ Finset.range N, _
      ≤ ∑ _i ∈ Finset.range N, 6 * C ^ 2 * ((N : ℝ) * ‖q‖ ^ N) := Finset.sum_le_sum hterm_i
    _ = (N : ℝ) * (6 * C ^ 2 * ((N : ℝ) * ‖q‖ ^ N)) := by simp
    _ = (6 * C ^ 2) * ((N : ℝ) ^ 2 * ‖q‖ ^ N) := by ring

/-- **Complex Roquette–Tate Quasi-Period Quadratic Identity**:
For `0 < ‖q‖ < 1` in `ℂ` and any `u₁, u₂, u₃ ∈ ℂˣ \ q^ℤ` with `u₁ * u₂ * u₃ = 1`,
`(tateZeta u₁ q + tateZeta u₂ q + tateZeta u₃ q)² = tateShortX u₁ q + tateShortX u₂ q + tateShortX u₃ q`. -/
theorem complex_tateZeta_sum_three_sq {u₁ u₂ u₃ q : ℂ} (hprod : u₁ * u₂ * u₃ = 1)
    (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hu₁ : ∀ m : ℤ, q ^ m * u₁ ≠ 1) (hu₂ : ∀ m : ℤ, q ^ m * u₂ ≠ 1)
    (hu₃ : ∀ m : ℤ, q ^ m * u₃ ≠ 1) :
    (tateZeta u₁ q + tateZeta u₂ q + tateZeta u₃ q) ^ 2 =
      tateShortX u₁ q + tateShortX u₂ q + tateShortX u₃ q := by
  have hq_ne0 : q ≠ 0 := norm_pos_iff.mp hq0
  have hq_pow1 : ∀ d : ℕ, 1 ≤ d → q ^ d ≠ 1 := by
    intro d hd h1
    have hn : ‖q ^ d‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
    rw [h1, norm_one] at hn; exact lt_irrefl 1 hn
  have hlim_lhs : Tendsto
      (fun N : ℕ ↦ (tateZetaPartial N u₁ q + tateZetaPartial N u₂ q + tateZetaPartial N u₃ q) ^ 2)
      atTop (𝓝 ((tateZeta u₁ q + tateZeta u₂ q + tateZeta u₃ q) ^ 2)) :=
    (((complex_tendsto_tateZetaPartial hq1).add (complex_tendsto_tateZetaPartial hq1)).add
      (complex_tendsto_tateZetaPartial hq1)).pow 2
  have hlim_rhs : Tendsto
      (fun N : ℕ ↦
        ((tateXPartial N u₁ q - 2 * tateS 1 q + 1 / 12) +
          (tateXPartial N u₂ q - 2 * tateS 1 q + 1 / 12) +
          (tateXPartial N u₃ q - 2 * tateS 1 q + 1 / 12)) +
        (6 * tateS 1 q - 6 * tateS1Triangular N q) +
        (tateZetaSelfRem N u₁ q + tateZetaSelfRem N u₂ q + tateZetaSelfRem N u₃ q +
          2 * tateZetaCrossRem N u₁ u₂ u₃ q))
      atTop (𝓝 (tateShortX u₁ q + tateShortX u₂ q + tateShortX u₃ q)) := by
    have hx := ((complex_tendsto_tateXPartial (u := u₁) hq1).add
      (complex_tendsto_tateXPartial (u := u₂) hq1)).add
      (complex_tendsto_tateXPartial (u := u₃) hq1)
    have hs : Tendsto (fun N : ℕ ↦ 6 * tateS 1 q - 6 * tateS1Triangular N q) atTop (𝓝 0) := by
      simpa only [sub_self] using
        (tendsto_const_nhds (x := 6 * tateS 1 q)).sub
          ((complex_tendsto_tateS1Triangular hq1).const_mul (6 : ℂ))
    have hr : Tendsto (fun N : ℕ ↦
        tateZetaSelfRem N u₁ q + tateZetaSelfRem N u₂ q + tateZetaSelfRem N u₃ q +
          2 * tateZetaCrossRem N u₁ u₂ u₃ q) atTop (𝓝 0) := by
      have h12 := (complex_tendsto_tateZetaSelfRem_zero (u := u₁) hq1).add
        (complex_tendsto_tateZetaSelfRem_zero (u := u₂) hq1)
      have h123 := h12.add (complex_tendsto_tateZetaSelfRem_zero (u := u₃) hq1)
      have hc2 : Tendsto (fun N : ℕ ↦ 2 * tateZetaCrossRem N u₁ u₂ u₃ q) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (complex_tendsto_tateZetaCrossRem_zero (u₁ := u₁) (u₂ := u₂) (u₃ := u₃) hq1).const_mul 2
      simpa only [add_zero] using h123.add hc2
    simpa only [add_zero] using (hx.add hs).add hr
  have heq : (fun N : ℕ ↦
      (tateZetaPartial N u₁ q + tateZetaPartial N u₂ q + tateZetaPartial N u₃ q) ^ 2) =
      (fun N : ℕ ↦
        ((tateXPartial N u₁ q - 2 * tateS 1 q + 1 / 12) +
          (tateXPartial N u₂ q - 2 * tateS 1 q + 1 / 12) +
          (tateXPartial N u₃ q - 2 * tateS 1 q + 1 / 12)) +
        (6 * tateS 1 q - 6 * tateS1Triangular N q) +
        (tateZetaSelfRem N u₁ q + tateZetaSelfRem N u₂ q + tateZetaSelfRem N u₃ q +
          2 * tateZetaCrossRem N u₁ u₂ u₃ q)) := by
    ext N
    rw [tateZetaPartial_sum_three_sq hprod hq_ne0 hq_pow1 hu₁ hu₂ hu₃ N]
    ring
  rw [heq] at hlim_lhs
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

/-- Two-variable form `(Z(u₁) + Z(u₂) - Z(u₁ u₂))² = x_s(u₁) + x_s(u₂) + x_s(u₁ u₂)` over `ℂ`. -/
theorem complex_tateZeta_add_sub_sq {u₁ u₂ q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hu₁0 : u₁ ≠ 0) (hu₂0 : u₂ ≠ 0)
    (hu₁ : ∀ m : ℤ, q ^ m * u₁ ≠ 1) (hu₂ : ∀ m : ℤ, q ^ m * u₂ ≠ 1)
    (hu₁₂ : ∀ m : ℤ, q ^ m * (u₁ * u₂) ≠ 1) :
    (tateZeta u₁ q + tateZeta u₂ q - tateZeta (u₁ * u₂) q) ^ 2 =
      tateShortX u₁ q + tateShortX u₂ q + tateShortX (u₁ * u₂) q := by
  have h12_ne0 : u₁ * u₂ ≠ 0 := mul_ne_zero hu₁0 hu₂0
  have h12_ne1 : u₁ * u₂ ≠ 1 := by simpa using hu₁₂ 0
  have hu₃ : ∀ m : ℤ, q ^ m * (u₁ * u₂)⁻¹ ≠ 1 := by
    intro m hm
    apply hu₁₂ (-m)
    rw [_root_.zpow_neg]
    have h1 : q ^ m = u₁ * u₂ := (mul_inv_eq_one₀ h12_ne0).mp hm
    rw [h1, inv_mul_cancel₀ h12_ne0]
  have hprod : u₁ * u₂ * (u₁ * u₂)⁻¹ = 1 := mul_inv_cancel₀ h12_ne0
  have hmain := complex_tateZeta_sum_three_sq hprod hq0 hq1 hu₁ hu₂ hu₃
  rw [complex_tateZeta_inv h12_ne0 h12_ne1, tateShortX_inv] at hmain
  simpa only [sub_eq_add_neg] using hmain

end ComplexTateUniformization

end TruthMines.Results.MultiplicativeBsdRegulator

end
