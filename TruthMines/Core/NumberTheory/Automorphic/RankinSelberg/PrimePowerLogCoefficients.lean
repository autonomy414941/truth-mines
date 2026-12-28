/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Arith.Prime.Density
public import TruthMines.Core.NumberTheory.Arith.Thesis.LTheory
public import Mathlib.NumberTheory.LSeries.Convergence
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

/-! # Prime-power log Euler coefficients over a number field

Grouping all actual prime powers by their positive integral norm
preserves the nonnegative series, including its abscissa.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Matrix NumberField Filter Topology Set IsDedekindDomain
open TruthMines.Core.NumberTheory.Arith
open scoped Classical
namespace TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

variable {K : Type*} [Field K] [NumberField K]
variable (F : Finset (FinPlace K))
abbrev PrimePowerIndex := {v : FinPlace K//v∉F}×ℕ

def primePowerNorm (x : PrimePowerIndex F) : ℕ :=
  x.1.val.asIdeal.absNorm^(x.2+1)

theorem primePowerNorm_pos (x : PrimePowerIndex F) : 0<primePowerNorm F x :=
  pow_pos (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm x.1.val)) _

theorem primePowerFiber_finite (m : ℕ) : Finite {x : PrimePowerIndex F//primePowerNorm F x=m} := by
  let A : Set (FinPlace K) := {v|v.asIdeal.absNorm≤m}
  have hA : A.Finite := (Ideal.finite_setOfPred_absNorm_le m).preimage
    HeightOneSpectrum.asIdeal_injective.injOn
  letI : Finite A := hA.to_subtype
  let B := {x : PrimePowerIndex F//primePowerNorm F x=m}
  have hq (x : B) : x.val.1.val.asIdeal.absNorm≤m := by
    calc _ ≤ primePowerNorm F x.val := Nat.le_self_pow (Nat.succ_ne_zero _) _
         _ = m := x.property
  have hk (x : B) : x.val.2<m+1 := by
    have h₁ : 2≤x.val.1.val.asIdeal.absNorm := HeightOneSpectrum.one_lt_absNorm _
    have h₂ : x.val.2+1≤m := by
      calc _ ≤ primePowerNorm F x.val :=
            Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h₁ _)
           _=m := x.property
    omega
  let e (x : B) : A×Fin (m+1) := (⟨x.val.1.val,hq x⟩,⟨x.val.2,hk x⟩)
  apply Finite.of_injective e
  intro x y h
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg (fun p : A×Fin (m+1)=>p.1.val) h
  · exact congrArg (fun p : A×Fin (m+1)=>p.2.val) h

variable (c : PrimePowerIndex F→ℝ)

/-- Coefficients of the actual prime-power series, grouped by integer
norm. Repetitions of a rational prime below different places are
retained. -/
def primePowerCoefficient (m : ℕ) : ℝ :=
  ∑' x : {x : PrimePowerIndex F//primePowerNorm F x=m},c x.val

theorem primePowerCoefficient_nonneg (hc : ∀ x,0≤c x) (m : ℕ) :
    0≤primePowerCoefficient F c m := tsum_nonneg fun x=>hc x.val

@[simp] theorem primePowerCoefficient_zero : primePowerCoefficient F c 0=0 := by
  letI : IsEmpty {x : PrimePowerIndex F//primePowerNorm F x=0} :=
    ⟨fun x=>(primePowerNorm_pos F x.val).ne' x.property⟩
  simp [primePowerCoefficient]

private theorem summable_real_grouping (hc : ∀ x,0≤c x) (s : ℝ) :
    Summable (fun m=>primePowerCoefficient F c m/(m:ℝ)^s) ↔
      Summable (fun x=>c x/(primePowerNorm F x:ℝ)^s) := by
  let e := Equiv.sigmaFiberEquiv (primePowerNorm F)
  let b (m : ℕ) (x : {x : PrimePowerIndex F//primePowerNorm F x=m}) :=
    c x.val/(m:ℝ)^s
  have hb (m : ℕ) (x : {x : PrimePowerIndex F//primePowerNorm F x=m}) : 0≤b m x :=
    div_nonneg (hc _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hfin (m : ℕ) : Summable (b m) := by
    letI : Finite {x : PrimePowerIndex F//primePowerNorm F x=m} := primePowerFiber_finite F m
    letI := Fintype.ofFinite (α:={x : PrimePowerIndex F//primePowerNorm F x=m})
    exact (hasSum_fintype _).summable
  have hsum (m : ℕ) : (∑' x,b m x)=primePowerCoefficient F c m/(m:ℝ)^s := by
    simp [b,primePowerCoefficient,div_eq_mul_inv,tsum_mul_right]
  have heq (x : Σ m,{x : PrimePowerIndex F//primePowerNorm F x=m}) :
      c (e x)/(primePowerNorm F (e x):ℝ)^s=b x.1 x.2 := by
    change c x.2.val/(primePowerNorm F x.2.val:ℝ)^s=c x.2.val/(x.1:ℝ)^s
    rw [x.2.property]
  have hg := summable_sigma_of_nonneg (fun x : Σ m,{x : PrimePowerIndex F//primePowerNorm F x=m}=>hb x.1 x.2)
  rw [←e.summable_iff]
  change Summable (fun m=>primePowerCoefficient F c m/(m:ℝ)^s) ↔
    Summable (fun x=>c (e x)/(primePowerNorm F (e x):ℝ)^s)
  rw [show (fun x=>c (e x)/(primePowerNorm F (e x):ℝ)^s)=
    (fun x=>b x.1 x.2) from funext heq,hg]
  simp only [hfin,hsum]
  exact ⟨fun h=>⟨fun _=>trivial,h⟩,And.right⟩

/-- Absolute convergence at each real parameter is exactly that of the
nonnegative prime-power series itself. -/
theorem primePower_LSeriesSummable_iff (hc : ∀ x,0≤c x) (s : ℝ) :
    LSeriesSummable (fun m=>(primePowerCoefficient F c m:ℂ)) (s:ℂ) ↔
      Summable (fun x=>c x/(primePowerNorm F x:ℝ)^s) := by
  have he (m : ℕ) :
      LSeries.term (fun m=>(primePowerCoefficient F c m:ℂ)) (s:ℂ) m =
        ((primePowerCoefficient F c m/(m:ℝ)^s:ℝ):ℂ) := by
    by_cases hm : m=0
    · subst m; simp [LSeries.term_def]
    · rw [LSeries.term_of_ne_zero hm,←Complex.ofReal_natCast,
        ←Complex.ofReal_cpow (Nat.cast_nonneg m),←Complex.ofReal_div]
  unfold LSeriesSummable
  rw [show LSeries.term (fun m=>(primePowerCoefficient F c m:ℂ)) (s:ℂ) =
    fun m=>((primePowerCoefficient F c m/(m:ℝ)^s:ℝ):ℂ) from funext he]
  rw [Complex.summable_ofReal]
  exact summable_real_grouping F c hc s

/-- Absolute convergence permits exact regrouping of the actual
complex Dirichlet series by the norms of the prime powers. -/
theorem primePower_LSeries_summable_and_eq_sum (hc : ∀ x,0≤c x) (s : ℂ)
    (hs : LSeriesSummable (fun m=>(primePowerCoefficient F c m:ℂ)) s) :
    Summable (fun x : PrimePowerIndex F=>(c x:ℂ)/(primePowerNorm F x:ℂ)^s) ∧
    LSeries (fun m=>(primePowerCoefficient F c m:ℂ)) s =
      ∑' x : PrimePowerIndex F,(c x:ℂ)/(primePowerNorm F x:ℂ)^s := by
  let g (x : PrimePowerIndex F) := (c x:ℂ)/(primePowerNorm F x:ℂ)^s
  have hsreal : LSeriesSummable (fun m=>(primePowerCoefficient F c m:ℂ)) (s.re:ℂ) :=
    hs.of_re_le_re (by simp)
  have hreal := (primePower_LSeriesSummable_iff F c hc s.re).mp hsreal
  have hg : Summable g := by
    apply Summable.of_norm
    convert hreal using 1
    funext x
    simp only [g,norm_div,Complex.norm_real,Real.norm_of_nonneg (hc x),←Complex.ofReal_natCast]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast primePowerNorm_pos F x)]
  let e := Equiv.sigmaFiberEquiv (primePowerNorm F)
  have hσ : Summable (g ∘ e) := e.summable_iff.mpr hg
  have he (m : ℕ) : (∑' x : {x : PrimePowerIndex F//primePowerNorm F x=m},g x.val) =
      LSeries.term (fun m=>(primePowerCoefficient F c m:ℂ)) s m := by
    by_cases hm : m=0
    · subst m
      letI : IsEmpty {x : PrimePowerIndex F//primePowerNorm F x=0} :=
        ⟨fun x=>(primePowerNorm_pos F x.val).ne' x.property⟩
      simp [LSeries.term_def]
    · unfold g
      simp_rw [show ∀ x : {x : PrimePowerIndex F//primePowerNorm F x=m},
        primePowerNorm F x.val=m from fun x=>x.property]
      rw [tsum_div_const,←Complex.ofReal_tsum,LSeries.term_of_ne_zero hm]
      rfl
  refine ⟨hg,?_⟩
  unfold LSeries
  rw [←e.tsum_eq g]
  change _ = ∑' p,(g ∘ e) p
  rw [hσ.tsum_sigma]
  exact tsum_congr (fun m=>(he m).symm)

attribute [local instance] Thesis.assemblyStepLTheory

/-- The prime ideal reciprocal series diverges even after deleting
an arbitrary finite set: the genuine Dirichlet mean of the constant
one is one, not zero. -/
theorem not_summable_prime_reciprocal :
    ¬Summable (fun v : {v : FinPlace K//v∉F}=>((v.val.asIdeal.absNorm:ℝ)⁻¹)) := by
  intro h
  let f (v : FinPlace K) : ℂ := if v∈F then 0 else 1
  have hsum : Summable (fun v=>f v*PrimeDensity.weight 1 v) := by
    have h' : Summable (fun v : {v : FinPlace K//v∉F} =>
        (PrimeDensity.weight 1 v.val : ℂ)) := by
      apply Complex.summable_ofReal.mpr
      simpa [PrimeDensity.weight,Real.rpow_neg_one] using h
    have hi := (summable_subtype_iff_indicator
      (s:=(F : Set (FinPlace K))ᶜ)
      (f:=fun v : FinPlace K=>(PrimeDensity.weight 1 v:ℂ))).mp h'
    convert hi using 1
    funext v
    by_cases hv : v∈F <;> simp [f,hv]
  have hz := PrimeDensity.hasMean_zero hsum
  have hone : PrimeDensity.HasMean f 1 :=
    (PrimeDensity.hasMean_one (K:=K)).congr (by
      filter_upwards [F.eventually_cofinite_notMem] with v hv; simp [f,hv])
  exact one_ne_zero (hone.unique hz)

end TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
end
