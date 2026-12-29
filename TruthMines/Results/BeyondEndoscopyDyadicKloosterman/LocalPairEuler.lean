-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.BeyondEndoscopyDyadicKloosterman.LocalKloostermanEstimates
public import TruthMines.Results.BeyondEndoscopyDyadicKloosterman.LocalKloostermanGrouping
public import TruthMines.Results.HigherRankBeyondEndoscopy.GlobalConvergence
import Mathlib.Data.Nat.Pairing
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp

/-! The genuinely ungrouped local double series. At a good prime the
first coefficient uses the already proved rank-two ideal average; the
higher even-index masses use the simple-root support of the literal sum. -/
@[expose] public noncomputable section

open NumberField IsDedekindDomain IsLocalRing IsDiscreteValuationRing
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Results.HigherRankBeyondEndoscopy TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta TruthMines.Core.NumberTheory.Arith.Local
open scoped Classical
namespace TruthMines.Results.BeyondEndoscopyDyadicKloosterman

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

def localPairWeight (p : LocalIntegers v) (c : 𝓞 K) (z : ℂ) (r ν : ℕ) : ℂ :=
    (localKloostermanSum v p (algebraMap (𝓞 K) (LocalIntegers v) c) r ν:ℂ) *
      (v.asIdeal.absNorm:ℂ)^r *
      ((v.asIdeal.absNorm:ℂ)^(-z))^(ν+2*r) /
      (v.asIdeal.absNorm:ℂ)^(fourExponent v+ν+2*r)

def localPairIndexWeight (p : LocalIntegers v) (c : 𝓞 K) (z : ℂ) (n : ℕ) : ℂ :=
  localPairWeight v p c z (Nat.unpair n).1 (Nat.unpair n).2

theorem localPairWeight_zero (p : LocalIntegers v) (c : 𝓞 K) (z : ℂ) :
    localPairWeight v p c z 0 0 = 1 := by
  have hq : (v.asIdeal.absNorm:ℂ)≠0 := by exact_mod_cast (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)).ne'
  unfold localPairWeight
  rw [localKloostermanSum_zero]
  simp [hq]

theorem localPairIndexWeight_zero (p : LocalIntegers v) (c : 𝓞 K) (z : ℂ) :
    localPairIndexWeight v p c z 0 = 1 := by
  simp [localPairIndexWeight,localPairWeight_zero]

theorem localPairWeight_norm (p : LocalIntegers v) (c : 𝓞 K) (z : ℂ) (r ν : ℕ) :
    ‖localPairWeight v p c z r ν‖ =
      ‖(localKloostermanSum v p (algebraMap (𝓞 K) (LocalIntegers v) c) r ν:ℂ)‖ *
      (v.asIdeal.absNorm:ℝ)^r *
      ‖(v.asIdeal.absNorm:ℂ)^(-z)‖^(ν+2*r) /
      (v.asIdeal.absNorm:ℝ)^(fourExponent v+ν+2*r) := by
  simp only [localPairWeight,norm_div,norm_mul,norm_pow,Complex.norm_natCast]

theorem localPairWeight_norm_crude (p : LocalIntegers v) (c : 𝓞 K) (z : ℂ) (r ν : ℕ) :
    ‖localPairWeight v p c z r ν‖ ≤
      ((v.asIdeal.absNorm:ℝ)*‖(v.asIdeal.absNorm:ℂ)^(-z)‖^2)^r *
      ‖(v.asIdeal.absNorm:ℂ)^(-z)‖^ν := by
  let q := (v.asIdeal.absNorm:ℝ)
  let X := ‖(v.asIdeal.absNorm:ℂ)^(-z)‖
  have hq : 0 < q := by dsimp [q];exact_mod_cast (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v))
  rw [localPairWeight_norm]
  calc
    _ ≤ q^(fourExponent v+ν+2*r)*q^r*X^(ν+2*r)/q^(fourExponent v+ν+2*r) := by
      gcongr
      exact localKloostermanSum_norm_crude v p _ r ν
    _ = _ := by
      rw [pow_add X,pow_mul X,mul_pow]
      field_simp [pow_ne_zero _ hq.ne']
      ring

theorem localPairWeight_norm_good_positive (p : LocalIntegers v) (hp : Irreducible p)
    (c : 𝓞 K) (z : ℂ) (r ν : ℕ) (hr : 0<r) (h4 : fourExponent v=0)
    (hc : IsUnit (algebraMap (𝓞 K) (LocalIntegers v) c)) :
    ‖localPairWeight v p c z r ν‖ ≤
      2*((v.asIdeal.absNorm:ℝ)⁻¹*‖(v.asIdeal.absNorm:ℂ)^(-z)‖^2)^r *
        ‖(v.asIdeal.absNorm:ℂ)^(-z)‖^ν := by
  let q := (v.asIdeal.absNorm:ℝ)
  let X := ‖(v.asIdeal.absNorm:ℂ)^(-z)‖
  have hq : 0 < q := by dsimp [q];exact_mod_cast (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v))
  have hX : 0≤X := norm_nonneg _
  rw [localPairWeight_norm]
  calc
    _ ≤ (2*q^ν)*q^r*X^(ν+2*r)/q^(fourExponent v+ν+2*r) := by
      gcongr
      exact localKloostermanSum_norm_positive_index v p _ hp hc h4 r ν hr
    _ = _ := by
      rw [h4,zero_add,pow_add q,pow_mul q,show (q^2)^r=(q^r)^2 by rw [←pow_mul,←pow_mul];congr 1;omega,pow_two (q^r),pow_add X,pow_mul X,mul_pow,inv_pow]
      field_simp [pow_ne_zero _ hq.ne']
      change X^ν*(X^2)^r=q^r*(X^2)^r*X^ν/q^r
      field_simp [pow_ne_zero _ hq.ne']

theorem localPairWeight_group (p : LocalIntegers v) (hp : Irreducible p)
    (c : 𝓞 K) (z : ℂ) (k : ℕ) :
    ∑ r ∈ Finset.range (k/2+1),localPairWeight v p c z r (k-2*r) =
      primeSeriesTerm 2 c z v k := by
  let q := (v.asIdeal.absNorm:ℂ)
  let X := q^(-z)
  have H (r : ℕ) (hr : r∈Finset.range (k/2+1)) :
      localPairWeight v p c z r (k-2*r) =
        ((q^(fourExponent v+k))⁻¹ * (q^r *
          (localKloostermanSum v p (algebraMap (𝓞 K) (LocalIntegers v) c) r (k-2*r):ℂ)))*X^k := by
    unfold localPairWeight
    rw [show k-2*r+2*r=k by have := Finset.mem_range.mp hr;omega,show fourExponent v+(k-2*r)+2*r=fourExponent v+k by have := Finset.mem_range.mp hr;omega]
    simp only [div_eq_mul_inv]
    ring
  rw [Finset.sum_congr rfl H,←Finset.sum_mul,←Finset.mul_sum]
  change (((q^(fourExponent v+k))⁻¹ *
      ∑ r ∈ Finset.range (k/2+1),q^r*(localKloostermanSum v p (algebraMap (𝓞 K) (LocalIntegers v) c) r (k-2*r):ℂ))*X^k)=_
  rw [localKloosterman_grouped v p hp c k,primeSeriesTerm]
  congr 1
  rw [←Complex.cpow_nat_mul]
  congr 1
  ring

theorem localPairWeight_good_first (p : LocalIntegers v) (hp : Irreducible p)
    {c : 𝓞 K} (hc : c≠0) (hval : multiplicity v.asIdeal (Ideal.span {c})=0) (z : ℂ) :
    ‖localPairWeight v p c z 0 1‖ =
      (v.asIdeal.absNorm:ℝ)⁻¹*‖(v.asIdeal.absNorm:ℂ)^(-z)‖ := by
  have E := localPairWeight_group v p hp c z 1
  norm_num at E
  rw [E,primeSeriesTerm,averagedPrimeCoeff]
  have hc' : algebraMap (𝓞 K) (PrimeDVR v) c ≠ 0 :=
    by simpa only [map_zero] using (IsLocalization.injective (PrimeDVR v) v.asIdeal.primeCompl_le_nonZeroDivisors).ne hc
  have hval' : multiplicity (maximalIdeal (PrimeDVR v))
      (Ideal.span {algebraMap (𝓞 K) (PrimeDVR v) c})=0 := by
    rw [primeDVR_det_multiplicity v hc,hval]
  rw [(averagedLocalReducedIdealCoeff_unramified_props (by decide : 2≤2) hc' hval' _
    (primeRep_mk v)).1,primeDVR_residueCard,norm_mul,norm_neg,norm_inv,Complex.norm_natCast]
  simp

private theorem geom_product_summable {x y : ℝ} (hx : 0≤x) (hx1:x<1) (hy:0≤y)(hy1:y<1) :
    Summable (fun p:ℕ×ℕ=>y^p.1*x^p.2) := by
  apply (summable_prod_of_nonneg (f:=fun p:ℕ×ℕ=>y^p.1*x^p.2) (fun p=>by positivity)).2
  constructor
  · intro r
    exact (summable_geometric_of_lt_one hx hx1).mul_left (y^r)
  · simp_rw [tsum_mul_left]
    exact (summable_geometric_of_lt_one hy hy1).mul_right (∑' n:ℕ,x^n)

private theorem prime_norm_expr (z:ℂ) :
    ‖(v.asIdeal.absNorm:ℂ)^(-z)‖=(v.asIdeal.absNorm:ℝ)^(-z.re) := by
  rw [Complex.norm_natCast_cpow_of_pos (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)),Complex.neg_re]

theorem localPairWeight_abs_summable (p : LocalIntegers v) (c : 𝓞 K) {z : ℂ} (hz : 1/2<z.re) :
    Summable (fun i:ℕ×ℕ=>‖localPairWeight v p c z i.1 i.2‖) := by
  let X := ‖(v.asIdeal.absNorm:ℂ)^(-z)‖
  let q := (v.asIdeal.absNorm:ℝ)
  have hq : 1<q := by dsimp [q];exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hX0 : 0≤X := norm_nonneg _
  have hX1 : X<1 := by
    dsimp [X]
    rw [prime_norm_expr]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
  have hY : q*X^2<1 := by
    have E : q*X^2=q^(1-2*z.re) := by
      dsimp [X]
      rw [prime_norm_expr,←Real.rpow_mul_natCast (by positivity)]
      calc
        _ = q^(1:ℝ)*q^(-z.re*(2:ℕ):ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [←Real.rpow_add (by linarith : 0<q)]; congr 1; ring
    rw [E]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
  exact (geom_product_summable hX0 hX1 (by positivity) hY).of_nonneg_of_le
    (fun _=>norm_nonneg _) (fun i=>localPairWeight_norm_crude v p c z i.1 i.2)

theorem localPairIndexWeight_abs_summable (p : LocalIntegers v) (c : 𝓞 K) {z : ℂ} (hz : 1/2<z.re) :
    Summable (fun n:ℕ=>‖localPairIndexWeight v p c z n‖) := by
  have H : Summable ((fun i:ℕ×ℕ=>‖localPairWeight v p c z i.1 i.2‖) ∘ Nat.pairEquiv.symm) :=
    Nat.pairEquiv.symm.summable_iff.mpr (localPairWeight_abs_summable v p c hz)
  exact H

private def pairDegreeEquiv : (Σ k:ℕ,Fin (k/2+1))≃ℕ×ℕ where
  toFun x := (x.2.1,x.1-2*x.2.1)
  invFun p := ⟨p.2+2*p.1,⟨p.1,by omega⟩⟩
  left_inv x := by
    rcases x with ⟨k,r⟩
    have E : k-2*r.1+2*r.1=k := by have := r.2;omega
    apply Sigma.ext E
    exact (Fin.heq_ext_iff (congrArg (fun n:ℕ=>n/2+1) E)).2 rfl
  right_inv p := by ext <;> simp

theorem localPairWeight_hasSum (p : LocalIntegers v) (hp : Irreducible p)
    {c : 𝓞 K} (hc : c≠0) {z : ℂ} (hz : 1/2<z.re) :
    HasSum (fun i:ℕ×ℕ=>localPairWeight v p c z i.1 i.2) (primeFactorValue 2 c z v) := by
  have hs := (localPairWeight_abs_summable v p c hz).of_norm
  have hS := pairDegreeEquiv.summable_iff.mpr hs
  rw [←pairDegreeEquiv.hasSum_iff]
  refine hS.hasSum_iff.mpr ?_
  rw [hS.tsum_sigma' (fun _=>(hasSum_fintype _).summable)]
  have H (k : ℕ) : (∑' r : Fin (k/2+1), localPairWeight v p c z r.1 (k-2*r.1)) =
      primeSeriesTerm 2 c z v k := by
    rw [tsum_fintype,Fin.sum_univ_eq_sum_range (fun r:ℕ=>localPairWeight v p c z r (k-2*r))]
    exact localPairWeight_group v p hp c z k
  change (∑' k:ℕ,∑' r:Fin (k/2+1),localPairWeight v p c z r.1 (k-2*r.1))=_
  simp_rw [H]
  exact (primeSeries_hasSum (by decide : 2≤2) hc (by linarith) v).tsum_eq

theorem localPairIndexWeight_hasSum (p : LocalIntegers v) (hp : Irreducible p)
    {c : 𝓞 K} (hc : c≠0) {z : ℂ} (hz : 1/2<z.re) :
    HasSum (localPairIndexWeight v p c z) (primeFactorValue 2 c z v) := by
  have H : HasSum ((fun i:ℕ×ℕ=>localPairWeight v p c z i.1 i.2) ∘ Nat.pairEquiv.symm)
      (primeFactorValue 2 c z v) :=
    Nat.pairEquiv.symm.hasSum_iff.mpr (localPairWeight_hasSum v p hp hc hz)
  exact H

end TruthMines.Results.BeyondEndoscopyDyadicKloosterman
