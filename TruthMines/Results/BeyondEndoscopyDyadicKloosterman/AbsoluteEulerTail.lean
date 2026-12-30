-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.BeyondEndoscopyDyadicKloosterman.LocalPairEuler
import TruthMines.Core.NumberTheory.Arith.Prime.Summable
import Mathlib.Analysis.SpecificLimits.Basic

/-! The exact estimate on the total absolute mass away from (0,0).
The bad primes are finite. At good primes the positive-index root
bound and first-coefficient cancellation give a summable prime tail
for every Re(z)>1/2, before any grouping of the global double series. -/
@[expose] public noncomputable section

open IsLocalRing IsDiscreteValuationRing NumberField IsDedekindDomain
open WithZeroMulInt WithZero
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta TruthMines.Core.NumberTheory.Arith.Local
open scoped Classical WithZero
namespace TruthMines.Results.BeyondEndoscopyDyadicKloosterman

variable {K:Type} [Field K] [NumberField K] (v:FinPlace K)

def localPairTail (p : LocalIntegers v) (c : 𝓞 K) (z : ℂ) : ℝ :=
  ∑' n:ℕ, ‖localPairIndexWeight v p c z (n+1)‖

theorem localPairTail_nonneg (p : LocalIntegers v) (c : 𝓞 K) (z : ℂ) :
    0≤localPairTail v p c z := tsum_nonneg (fun _=>norm_nonneg _)

theorem localPairTail_good_bound (p : LocalIntegers v) (hp : Irreducible p)
    {c : 𝓞 K} (hc : c≠0) (h4 : fourExponent v=0)
    (hd : multiplicity v.asIdeal (Ideal.span {c})=0)
    {z : ℂ} (hz : 1/2<z.re) :
    let ρ := (2:ℝ)^(-z.re)
    let A := (1-ρ)⁻¹
    localPairTail v p c z ≤
      (v.asIdeal.absNorm:ℝ)^(-(1+z.re)) + (A+2*A^2)*(v.asIdeal.absNorm:ℝ)^(-2*z.re) := by
  let q := (v.asIdeal.absNorm:ℝ)
  let x := ‖(v.asIdeal.absNorm:ℂ)^(-z)‖
  let y := q⁻¹*x^2
  let ρ := (2:ℝ)^(-z.re)
  let A := (1-ρ)⁻¹
  have hρ0 : 0≤ρ := by positivity
  have hρ1 : ρ<1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hq : 2≤q := by dsimp [q];exact_mod_cast (show 2≤v.asIdeal.absNorm from NumberField.HeightOneSpectrum.one_lt_absNorm v)
  have hq0 : 0<q := by linarith
  have hx0 : 0≤x := norm_nonneg _
  have hx : x≤ρ := by
    dsimp [x,ρ,q]
    rw [Complex.norm_natCast_cpow_of_pos (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)),Complex.neg_re]
    exact Real.rpow_le_rpow_of_nonpos (by norm_num) hq (by linarith)
  have hy0 : 0≤y := by positivity
  have hy : y≤x^2 := by
    unfold y
    have H : q⁻¹≤1 := inv_le_one_of_one_le₀ (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right H (sq_nonneg x)]
  have hxx : x^2≤x := by nlinarith [mul_nonneg hx0 (sub_nonneg.mpr (hx.trans hρ1.le))]
  have hyρ : y≤ρ := hy.trans (hxx.trans hx)
  have hunit : IsUnit (algebraMap (𝓞 K) (LocalIntegers v) c) := by
    let hV:=HeightOneSpectrum.adicCompletionIntegers.integers K v
    apply hV.isUnit_iff_valuation_eq_one.2
    rw [adic_integer_global_value,v.intValuation_eq_exp_neg_multiplicity hc,hd]
    simp
  let W (r n:ℕ) := ‖localPairWeight v p c z r n‖
  have hs := localPairWeight_abs_summable v p c hz
  obtain ⟨hrows,hsrows⟩ := (summable_prod_of_nonneg (f:=fun i:ℕ×ℕ=>W i.1 i.2)
    (fun _=>norm_nonneg _)).1 hs
  have hindex := localPairIndexWeight_abs_summable v p c hz
  have H : 1+localPairTail v p c z = ∑' r:ℕ, ∑' n:ℕ,W r n := by
    have E := Nat.pairEquiv.symm.tsum_eq (fun i:ℕ×ℕ=>W i.1 i.2)
    change (∑' n:ℕ,‖localPairIndexWeight v p c z n‖)=_ at E
    rw [hindex.tsum_eq_zero_add,localPairIndexWeight_zero,norm_one,hs.tsum_prod' hrows] at E
    exact E
  have hrow0 : (∑' n:ℕ,W 0 n)≤1+q⁻¹*x+x^2*A := by
    have H0 := hrows 0
    have H1 : Summable (fun n:ℕ=>W 0 (n+1)) :=
      H0.comp_injective (fun _ _ h=>by omega)
    have H2 : Summable (fun n:ℕ=>W 0 (n+2)) :=
      H0.comp_injective (fun _ _ h=>by omega)
    rw [H0.tsum_eq_zero_add,H1.tsum_eq_zero_add]
    have E0 : W 0 0=1 := by simp [W,localPairWeight_zero]
    have E1 : W 0 (0+1)=q⁻¹*x := localPairWeight_good_first v p hp hc hd z
    rw [E0,E1]
    have Hbound (n:ℕ) : W 0 (n+1+1) ≤ x^2*ρ^n := by
      have E := localPairWeight_norm_crude v p c z 0 (n+2)
      simp only [pow_zero,one_mul] at E
      change W 0 (n+2)≤x^(n+2) at E
      calc
        _ ≤ x^(n+2) := E
        _ = x^2*x^n := by rw [pow_add];ring
        _ ≤ _ := by gcongr
    have E := H2.tsum_le_tsum Hbound ((summable_geometric_of_lt_one hρ0 hρ1).mul_left (x^2))
    rw [tsum_mul_left,tsum_geometric_of_lt_one hρ0 hρ1] at E
    change (∑' n:ℕ,W 0 (n+1+1)) ≤ x^2*A at E
    linarith
  have hrowpos (r:ℕ) : (∑' n:ℕ,W (r+1) n) ≤ (2*x^2*A)*ρ^r := by
    have hb (n:ℕ) : W (r+1) n≤(2*x^2*ρ^r)*ρ^n := by
      have E:=localPairWeight_norm_good_positive v p hp c z (r+1) n (by omega) h4 hunit
      change W (r+1) n ≤ 2*y^(r+1)*x^n at E
      refine E.trans ?_
      rw [pow_succ']
      calc
        _ ≤ 2*(x^2*ρ^r)*ρ^n := by
          apply mul_le_mul
          · apply mul_le_mul_of_nonneg_left
            · exact mul_le_mul hy (pow_le_pow_left₀ hy0 hyρ _) (pow_nonneg hy0 _) (sq_nonneg x)
            · norm_num
          · exact pow_le_pow_left₀ hx0 hx _
          · positivity
          · positivity
        _ = _ := by ring
    have E := (hrows (r+1)).tsum_le_tsum hb
      ((summable_geometric_of_lt_one hρ0 hρ1).mul_left (2*x^2*ρ^r))
    rw [tsum_mul_left,tsum_geometric_of_lt_one hρ0 hρ1] at E
    calc
      _ ≤ (2*x^2*ρ^r)*A := E
      _ = _ := by ring
  have hpRows : Summable (fun r:ℕ => ∑' n:ℕ,W (r+1) n) :=
    hsrows.comp_injective (fun _ _ h=>by omega)
  have hpos := hpRows.tsum_le_tsum hrowpos
    ((summable_geometric_of_lt_one hρ0 hρ1).mul_left (2*x^2*A))
  rw [tsum_mul_left,tsum_geometric_of_lt_one hρ0 hρ1] at hpos
  rw [hsrows.tsum_eq_zero_add] at H
  have E : localPairTail v p c z≤q⁻¹*x+(A+2*A^2)*x^2 := by
    nlinarith [hrow0,hpos,H]
  change _≤q^(-(1+z.re))+(A+2*A^2)*q^(-2*z.re)
  convert E using 1
  have hX : x=q^(-z.re) := by
    dsimp [x,q]
    rw [Complex.norm_natCast_cpow_of_pos (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)),Complex.neg_re]
  rw [hX,←Real.rpow_neg_one,←Real.rpow_add hq0,←Real.rpow_mul_natCast hq0.le]
  congr 2 <;> ring_nf

theorem localPairTail_summable (p : ∀ v:FinPlace K,LocalIntegers v)
    (hp : IsUniformizerFamily p) {c : 𝓞 K} (hc : c≠0) {z : ℂ} (hz : 1/2<z.re) :
    Summable (fun v:FinPlace K=>localPairTail v (p v) c z) := by
  let ρ := (2:ℝ)^(-z.re)
  let A := (1-ρ)⁻¹
  let B := A+2*A^2
  let bad := (idealExponents (Ideal.span {(4:𝓞 K)})).support ∪
    (idealExponents (Ideal.span {c})).support
  have hρ : ρ<1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hA : 0≤A := by dsimp [A]; positivity
  have hB : 0≤B := by dsimp [B];positivity
  have h₁ := FinPlace.summable_absNorm K (s:=1+z.re) (by linarith)
  have h₂ := (FinPlace.summable_absNorm K (s:=2*z.re) (by linarith)).mul_left B
  have hbad : Summable (fun v:FinPlace K=>if v∈bad then localPairTail v (p v) c z else 0) :=
    summable_of_ne_finset_zero (s:=bad) (fun v hv=>by simp [hv])
  refine (h₁.add (h₂.add hbad)).of_nonneg_of_le (fun v=>localPairTail_nonneg v _ _ _) ?_
  intro v
  by_cases hv : v∈bad
  · simp only [hv,ite_eq_left]
    have h₁' : 0 ≤ (v.asIdeal.absNorm:ℝ)^(-(1+z.re)) := Real.rpow_nonneg (by positivity) _
    have h₂' : 0 ≤ B*(v.asIdeal.absNorm:ℝ)^(-(2*z.re)) := by positivity
    linarith
  · have H₄ : fourExponent v=0 := by
      have E : v∉(idealExponents (Ideal.span {(4:𝓞 K)})).support :=
        fun h=>hv (Finset.mem_union_left _ h)
      have H := Finsupp.notMem_support_iff.mp E
      rw [idealExponents_apply (fourIdeal_ne_bot K)] at H
      exact H
    have Hc : multiplicity v.asIdeal (Ideal.span {c})=0 := by
      have E : v∉(idealExponents (Ideal.span {c})).support :=
        fun h=>hv (Finset.mem_union_right _ h)
      have H:=Finsupp.notMem_support_iff.mp E
      rw [idealExponents_apply (Ideal.span_singleton_eq_bot.not.mpr hc)] at H
      exact H
    simpa [hv,B,A,ρ] using localPairTail_good_bound v (p v) (uniformizer_irreducible (hp v)) hc H₄ Hc hz

end TruthMines.Results.BeyondEndoscopyDyadicKloosterman
