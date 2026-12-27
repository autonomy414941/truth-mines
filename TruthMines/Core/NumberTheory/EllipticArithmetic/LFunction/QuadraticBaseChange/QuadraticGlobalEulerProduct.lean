module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.QuadraticBaseChange.QuadraticLocalEulerBridge
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.FinitePlaceAnalyticUnit
public import TruthMines.Core.NumberTheory.Arith.Place.RelativeLemmas
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Logic.Equiv.Sum

/-! # Regrouping the genuine elliptic Euler product over finite-place fibers -/

@[expose] public noncomputable section
set_option autoImplicit false
namespace TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction

open NumberField Ideal IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open WeierstrassCurve
open TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction
open TruthMines.Core.NumberTheory.Arith
open scoped Classical

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [FiniteDimensional K L]

/-- The fiber is identified with primes lying over the given prime ideal. -/
def finitePlaceAboveEquivPrimesOver (v : HeightOneSpectrum (𝓞 K)) :
    FinPlace.Above (algebraMap K L) v ≃ v.asIdeal.primesOver (𝓞 L) := by
  letI : v.asIdeal.IsMaximal := Ideal.IsPrime.isMaximal inferInstance v.ne_bot
  let e : FinPlace.Above (algebraMap K L) v ≃
      {w : HeightOneSpectrum (𝓞 L) // w.asIdeal ∣ Ideal.map (algebraMap (𝓞 K) (𝓞 L)) v.asIdeal} :=
    Equiv.subtypeEquivRight (fun w =>
      (FinPlace.liesOver_iff (w:=w) (v:=v)).symm.trans
        (Ideal.liesOver_iff_dvd_map w.isPrime.ne_top))
  exact e.trans (HeightOneSpectrum.equivPrimesOver (𝓞 L) v.ne_bot)

/-- The product of the actual Euler factors above a single finite place. -/
def localFiberEulerProduct (W : WeierstrassCurve K) (v : HeightOneSpectrum (𝓞 K)) (s : ℂ) : ℂ :=
  ∏ w : FinPlace.Above (algebraMap K L) v, numberFieldEulerFactor (W.baseChange L) s w.val

/-- The absolute Euler product regroups along the genuine finite-place fibers. -/
theorem hasProd_localFiberEulerProduct (W : WeierstrassCurve K) {s : ℂ}
    (hs : (3:ℝ)/2 < s.re) :
    HasProd (fun v => localFiberEulerProduct (L := L) W v s) ((W.baseChange L).LSeries s) := by
  let e := Equiv.sigmaFiberEquiv (FinPlace.comap (algebraMap K L))
  have hp := e.hasProd_iff.mpr (hasProd_numberFieldEulerFactor_LSeries (W.baseChange L) hs)
  refine hp.sigma fun v => ?_
  exact hasProd_fintype _

/-- Each actual finite-place fiber product is meromorphic globally and is
an analytic unit on the central half-plane. -/
theorem localFiberEulerProduct_unit (W : WeierstrassCurve K) (v : HeightOneSpectrum (𝓞 K)) :
    Meromorphic (localFiberEulerProduct (L := L) W v) ∧
      ∀ s : ℂ, (1:ℝ)/2 < s.re →
        AnalyticAt ℂ (localFiberEulerProduct (L := L) W v) s ∧
          localFiberEulerProduct (L := L) W v s ≠ 0 := by
  unfold localFiberEulerProduct
  have h (w : FinPlace.Above (algebraMap K L) v) :=
    numberFieldEulerFactor_meromorphic_unit (W.baseChange L) w.val
  constructor
  · intro z
    exact MeromorphicAt.fun_prod (s := Finset.univ) fun w _ => (h w).1 z
  · intro s hs
    exact ⟨Finset.analyticAt_fun_prod Finset.univ fun w _ => ((h w).2 s hs).1,
      Finset.prod_ne_zero_iff.mpr fun w _ => ((h w).2 s hs).2⟩

/-- The correction factors at the excluded finite set. -/
def badFiberProduct (W : WeierstrassCurve K) (S : Finset (HeightOneSpectrum (𝓞 K))) (s : ℂ) : ℂ :=
  ∏ v ∈ S, localFiberEulerProduct (L := L) W v s

def badBaseProduct (W Wt : WeierstrassCurve K) (S : Finset (HeightOneSpectrum (𝓞 K))) (s : ℂ) : ℂ :=
  ∏ v ∈ S, (numberFieldEulerFactor W s v * numberFieldEulerFactor Wt s v)

/-- Products of two complex Euler families agreeing off a finite set
differ only by the respective finite products on that set. -/
theorem hasProd_mul_finset_eq_of_eq_off
    {ι : Type*} {a b : ι → ℂ} {A B : ℂ} (S : Finset ι)
    (ha : HasProd a A) (hb : HasProd b B) (hgood : ∀ v ∉ S, a v = b v) :
    A * (∏ v ∈ S, b v) = B * (∏ v ∈ S, a v) := by
  classical
  have hab : HasProd (fun v => if v ∈ S then b v else 1) (∏ v ∈ S, b v) := by
    convert hasProd_prod_of_ne_finset_one (L := SummationFilter.unconditional _)
      (s := S) (f := fun v => if v∈S then b v else 1)
      (fun v hv => ite_eq_right hv) using 1
    exact Finset.prod_congr rfl fun v hv => by simp [hv]
  have hba : HasProd (fun v => if v ∈ S then a v else 1) (∏ v ∈ S, a v) := by
    convert hasProd_prod_of_ne_finset_one (L := SummationFilter.unconditional _)
      (s := S) (f := fun v => if v∈S then a v else 1)
      (fun v hv => ite_eq_right hv) using 1
    exact Finset.prod_congr rfl fun v hv => by simp [hv]
  refine ((ha.mul hab).congr_fun (g := fun v => b v * (if v∈S then a v else 1)) fun v => ?_).unique
    (hb.mul hba)
  by_cases hv : v∈S
  · simp [hv,mul_comm]
  · simp [hv,hgood v hv]

/-- Local factorization away from a finite set suffices for the exact
global Euler identity with finite corrections on the Hasse half-plane. -/
theorem corrected_globalEuler_product (W Wt : WeierstrassCurve K)
    (S : Finset (HeightOneSpectrum (𝓞 K))) {s : ℂ} (hs : (3:ℝ)/2<s.re)
    (hgood : ∀ v ∉ S, localFiberEulerProduct (L := L) W v s =
      numberFieldEulerFactor W s v * numberFieldEulerFactor Wt s v) :
    (W.baseChange L).LSeries s * badBaseProduct W Wt S s =
      (W.LSeries s * Wt.LSeries s) * badFiberProduct (L := L) W S s := by
  let a := fun v => localFiberEulerProduct (L := L) W v s
  let b := fun v => numberFieldEulerFactor W s v * numberFieldEulerFactor Wt s v
  have ha := hasProd_localFiberEulerProduct (L := L) W hs
  have hb := (hasProd_numberFieldEulerFactor_LSeries W hs).mul (hasProd_numberFieldEulerFactor_LSeries Wt hs)
  exact hasProd_mul_finset_eq_of_eq_off S ha hb hgood

end TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction
