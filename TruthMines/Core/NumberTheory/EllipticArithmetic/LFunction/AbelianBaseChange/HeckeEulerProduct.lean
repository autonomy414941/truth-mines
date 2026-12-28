module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.AbelianBaseChange.GoodEulerProjection
public import TruthMines.Core.NumberTheory.Arith.CFT.HeckeFinite
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.CauchyIntegral

/-! # True imprimitive elliptic Hecke twists and abelian Euler products -/

@[expose] public noncomputable section
set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction

open NumberField WeierstrassCurve Polynomial
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Thesis
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.EllipticArithmetic.BSD
open TruthMines.Core.NumberTheory.EllipticArithmetic.RationalEuler
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

/-- A finite-order Hecke scalar inserted in the true elliptic
local inverse polynomial, with explicitly omitted places. This is
the genuine Artin-twisted local factor at every good place, including
ramified Hecke characters; at a bad place we do not identify this
scaled polynomial with the full Artin tensor local polynomial.

The native CFT character uses arithmetic Frobenius (as in
`CFT.GalLocal` and `CFT.GalMatch`). For literature using inverse
Frobenius on the character representation, including the
Dokchitser–Evans–Wiersema convention, replace the character label by
its inverse. Inversion permutes the norm-kernel characters and
therefore does not change the aggregate projection. -/
def ellipticHeckeScaledEulerFactor (W : WeierstrassCurve K)
    (S : Finset (FinPlace K)) (χ : CFT.Hecke K) (z : ℂ) (v : FinPlace K) : ℂ :=
  if v ∈ S then 1 else scaledNumberFieldEulerFactor W z v (χ.euler v : ℂ)

/-- The topological Euler product of the scaled elliptic factors.
When the omitted finite set contains every non-good place of the
chosen integral model, this is the usual imprimitive elliptic
Hecke twist. For arbitrary omission sets it is just the indicated
scaled Euler product; no bad-place tensor identity is assumed. -/
def ellipticHeckeScaledEulerProduct (W : WeierstrassCurve K)
    (S : Finset (FinPlace K)) (χ : CFT.Hecke K) (z : ℂ) : ℂ :=
  ∏' v, ellipticHeckeScaledEulerFactor W S χ z v

/-- Actual imprimitive character twists use the same canonical local
polynomials, so they are independent of rational Weierstrass model. -/
theorem ellipticHeckeScaledEulerProduct_variableChange (W : WeierstrassCurve K)
    [W.IsElliptic] (C : VariableChange K) (S : Finset (FinPlace K)) (χ : CFT.Hecke K) :
    ellipticHeckeScaledEulerProduct (C • W) S χ =
      ellipticHeckeScaledEulerProduct W S χ := by
  funext z
  unfold ellipticHeckeScaledEulerProduct
  congr 1
  funext v
  unfold ellipticHeckeScaledEulerFactor scaledNumberFieldEulerFactor
  rw [numberField_localPolynomial_variableChange]

theorem summable_ellipticHeckeScaledEulerFactor (W : WeierstrassCurve K)
    (S : Finset (FinPlace K)) (χ : CFT.Hecke K) {z : ℂ} (hz : (3:ℝ)/2<z.re) :
    Summable (fun v : FinPlace K => ‖ellipticHeckeScaledEulerFactor W S χ z v-1‖) := by
  have h := summable_norm_scaledNumberFieldEulerFactor_sub_one W hz
    (fun v => (χ.euler v : ℂ)) (fun v => χ.norm_euler_le v)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun v => ?_) h
  by_cases hv : v∈S
  · simp [ellipticHeckeScaledEulerFactor,hv]
  · simp [ellipticHeckeScaledEulerFactor,hv]

theorem ellipticHeckeScaledEulerFactor_ne_zero (W : WeierstrassCurve K)
    (S : Finset (FinPlace K)) (χ : CFT.Hecke K) {z : ℂ} (hz : (1:ℝ)/2<z.re) (v : FinPlace K) :
    ellipticHeckeScaledEulerFactor W S χ z v ≠ 0 := by
  by_cases hv : v∈S
  · simp [ellipticHeckeScaledEulerFactor,hv]
  · simpa [ellipticHeckeScaledEulerFactor,hv] using
      scaledNumberFieldEulerFactor_ne_zero W hz v (χ.euler v : ℂ) (χ.norm_euler_le v)

theorem hasProd_ellipticHeckeScaledEulerProduct (W : WeierstrassCurve K)
    (S : Finset (FinPlace K)) (χ : CFT.Hecke K) {z : ℂ} (hz : (3:ℝ)/2<z.re) :
    HasProd (fun v => ellipticHeckeScaledEulerFactor W S χ z v)
      (ellipticHeckeScaledEulerProduct W S χ z) := by
  have h := multipliable_one_add_of_summable (summable_ellipticHeckeScaledEulerFactor W S χ hz)
  have hm : Multipliable (fun v => ellipticHeckeScaledEulerFactor W S χ z v) := by
    simpa only [add_sub_cancel] using h
  exact hm.hasProd

theorem ellipticHeckeScaledEulerProduct_ne_zero (W : WeierstrassCurve K)
    (S : Finset (FinPlace K)) (χ : CFT.Hecke K) {z : ℂ} (hz : (3:ℝ)/2<z.re) :
    ellipticHeckeScaledEulerProduct W S χ z ≠ 0 := by
  have hne := tprod_one_add_ne_zero_of_summable
    (f:=fun v => ellipticHeckeScaledEulerFactor W S χ z v-1)
    (fun v => by simpa only [add_sub_cancel] using
      ellipticHeckeScaledEulerFactor_ne_zero W S χ (z:=z) (by linarith) v)
    (summable_ellipticHeckeScaledEulerFactor W S χ hz)
  simpa only [ellipticHeckeScaledEulerProduct,add_sub_cancel] using hne

/-- Normal convergence on the actual convergence half-plane, and
hence holomorphy there, of the scaled elliptic Hecke Euler product. -/
theorem ellipticHeckeScaledEulerProduct_analyticAt (W : WeierstrassCurve K)
    (S : Finset (FinPlace K)) (χ : CFT.Hecke K) {s : ℂ} (hs : (3:ℝ)/2<s.re) :
    AnalyticAt ℂ (ellipticHeckeScaledEulerProduct W S χ) s := by
  obtain ⟨r,hr,hrs⟩ := exists_between hs
  let H := {z : ℂ | r<z.re}
  have hH : IsOpen H := isOpen_lt continuous_const Complex.continuous_re
  let g : FinPlace K→ℂ→ℂ := fun v z=>ellipticHeckeScaledEulerFactor W S χ z v - 1
  obtain ⟨C,hC,hmajor⟩ := exists_norm_scaledNumberFieldEulerFactor_bound W
  let a : FinPlace K→ℝ := fun v=>C*(v.asIdeal.absNorm:ℝ)^(-(r-(1:ℝ)/2))
  have ha : Summable a :=
    (FinPlace.summable_absNorm K (by linarith : (1:ℝ)<r-(1:ℝ)/2)).mul_left C
  have hbound : ∀ (v : FinPlace K) (z : ℂ), z∈H → ‖g v z‖≤a v := by
    intro v z hz
    have hz' : r<z.re := hz
    by_cases hv : v∈S
    · simp [g,ellipticHeckeScaledEulerFactor,hv,a] <;> positivity
    · dsimp only [g,a]
      rw [ellipticHeckeScaledEulerFactor,if_neg hv]
      refine (hmajor z (hr.trans hz') v (χ.euler v:ℂ) (χ.norm_euler_le v)).trans ?_
      apply mul_le_mul_of_nonneg_left _ hC
      apply Real.rpow_le_rpow_of_exponent_le
      · exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).le
      · linarith
  have hlocal (v : FinPlace K) :
      DifferentiableOn ℂ (fun z=>ellipticHeckeScaledEulerFactor W S χ z v) H := by
    intro z hz
    by_cases hv : v∈S
    · simpa [ellipticHeckeScaledEulerFactor,hv] using
        (differentiableWithinAt_const (c:= (1:ℂ)) : DifferentiableWithinAt ℂ (fun _ : ℂ=>(1:ℂ)) H z)
    · rw [show (fun w=>ellipticHeckeScaledEulerFactor W S χ w v)=
        (fun w=>scaledNumberFieldEulerFactor W w v (χ.euler v:ℂ)) from
          funext fun w=>if_neg hv]
      have hz' : r<z.re := hz
      exact ((scaledNumberFieldEulerFactor_meromorphic_unit W v (χ.euler v:ℂ)
        (χ.norm_euler_le v)).2 z (by linarith)).1.differentiableAt.differentiableWithinAt
  have hcont (v : FinPlace K) : ContinuousOn (g v) H :=
    ((hlocal v).sub (differentiableOn_const (1:ℂ))).continuousOn
  have hprod : MultipliableLocallyUniformlyOn (fun v z=>1+g v z) H :=
    Summable.multipliableLocallyUniformlyOn_one_add hH ha
      (Filter.Eventually.of_forall hbound) hcont
  have hdiff : DifferentiableOn ℂ (fun z=>∏' v, (1+g v z)) H :=
    hprod.hasProdLocallyUniformlyOn.differentiableOn
      (Filter.Eventually.of_forall fun F =>
        DifferentiableOn.fun_finsetProd fun v _=>by
          simpa [g,add_sub_cancel] using hlocal v)
      hH
  have hEq : (fun z=>∏' v, (1+g v z))=ellipticHeckeScaledEulerProduct W S χ := by
    funext z
    unfold ellipticHeckeScaledEulerProduct
    apply congrArg tprod
    funext v
    simp [g]
  rw [← hEq]
  exact hdiff.analyticAt (hH.mem_nhds hrs)

theorem ellipticHeckeScaledEulerProduct_one (W : WeierstrassCurve K)
    (S : Finset (FinPlace K)) {z : ℂ} (hz : (3:ℝ)/2<z.re) :
    W.LSeries z =
      ellipticHeckeScaledEulerProduct W S 1 z*(∏ v∈S,numberFieldEulerFactor W z v) := by
  have hh := hasProd_mul_finset_eq_of_eq_off S
    (hasProd_numberFieldEulerFactor_LSeries W hz)
    (hasProd_ellipticHeckeScaledEulerProduct W S 1 hz) (by
      intro v hv
      simp [ellipticHeckeScaledEulerFactor,hv,CFT.Hecke.euler_one])
  have hone : (∏ v∈S,ellipticHeckeScaledEulerFactor W S 1 z v)=1 := by
    apply Finset.prod_eq_one
    intro v hv
    simp [ellipticHeckeScaledEulerFactor,hv]
  rwa [hone,mul_one] at hh

private theorem hasProd_ellipticHeckeScaledEulerProductFamily {ι : Type*}
    (s : Finset ι) (χ : ι→CFT.Hecke K) (W : WeierstrassCurve K)
    (S : Finset (FinPlace K)) {z : ℂ} (hz : (3:ℝ)/2<z.re) :
    HasProd (fun v => ∏ i∈s,ellipticHeckeScaledEulerFactor W S (χ i) z v)
      (∏ i∈s,ellipticHeckeScaledEulerProduct W S (χ i) z) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hasProd_ellipticHeckeScaledEulerProduct W S (χ i) hz).mul ih

variable {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]

/-- The actual bad-place unit in the abelian relation between the
ordinary base and extension Hasse–Weil functions. -/
def ellipticAbelianCorrection (e : F≤L) (W : WeierstrassCurve F)
    (S : Finset (FinPlace F)) (z : ℂ) : ℂ :=
  (∏ v∈S,fieldFiber e W v z)/(∏ v∈S,numberFieldEulerFactor W z v)

theorem ellipticAbelianCorrection_unit (e : F≤L) (W : WeierstrassCurve F)
    (S : Finset (FinPlace F)) :
    Meromorphic (ellipticAbelianCorrection e W S) ∧
      ∀ z : ℂ, (1:ℝ)/2<z.re →
        AnalyticAt ℂ (ellipticAbelianCorrection e W S) z ∧
        ellipticAbelianCorrection e W S z≠0 := by
  let A : ℂ→ℂ := fun z => ∏ v∈S,fieldFiber e W v z
  let B : ℂ→ℂ := fun z => ∏ v∈S,numberFieldEulerFactor W z v
  have ha := meromorphic_unit_finset S (fun v z => fieldFiber e W v z)
    (fun v _ => fieldFiber_unit e W v)
  have hb := finiteEulerFactors_meromorphic_unit W S
  change Meromorphic (A/B) ∧ _
  refine ⟨ha.1.div hb.1,?_⟩
  intro z hz
  exact ⟨(ha.2 z hz).1.div (hb.2 z hz).1 (hb.2 z hz).2,
    div_ne_zero (ha.2 z hz).2 (hb.2 z hz).2⟩

/-- Exact global abelian Euler product for the actual elliptic curve,
with only its bad integral-model primes omitted from the nontrivial
twists and their base/extension factors restored by a central unit.
The extension need not be unramified at good places. -/
theorem ellipticAbelianEulerProjection
    (e : F≤L) [letI := incAlg e; IsGalois F L]
    [letI := incAlg e; IsMulCommutative Gal(L/F)]
    (I : WeierstrassCurve (𝓞 F)) (hΔ : I.Δ≠0) {z : ℂ} (hz : (3:ℝ)/2<z.re) :
    let W := I.baseChange F
    let S := finitePlaceDivisors I.Δ hΔ
    fieldLSeries e W z =
      ellipticAbelianCorrection e W S z*W.LSeries z*
        ∏ χ ∈ (Finset.univ : Finset (heckeBaseChangeKer e)).erase 1,
          ellipticHeckeScaledEulerProduct W S χ.1 z := by
  let W := I.baseChange F
  let S := finitePlaceDivisors I.Δ hΔ
  let a := fun v => fieldFiber e W v z
  let b := fun v => ∏ χ : heckeBaseChangeKer e,ellipticHeckeScaledEulerFactor W S χ.1 z v
  let A := ∏ v∈S,fieldFiber e W v z
  let B := ∏ v∈S,numberFieldEulerFactor W z v
  have hgood (v : FinPlace F) (hv : v∉S) : a v=b v := by
    have hlocal := ellipticGoodProjection e I v
      (fun h => hv ((mem_finitePlaceDivisors_iff _ _ v).mpr h)) z
    simpa [a,b,W,ellipticHeckeScaledEulerFactor,hv] using hlocal
  have ha := fieldFiber_hasProd e W hz
  have hb := hasProd_ellipticHeckeScaledEulerProductFamily
    (Finset.univ : Finset (heckeBaseChangeKer e)) (fun χ => χ.1) W S hz
  have hprod := hasProd_mul_finset_eq_of_eq_off S ha hb hgood
  have hbadOne : (∏ v∈S,b v)=1 := by
    apply Finset.prod_eq_one
    intro v hv
    simp [b,ellipticHeckeScaledEulerFactor,hv]
  change fieldLSeries e W z*(∏ v∈S,b v)=
    (∏ χ : heckeBaseChangeKer e,ellipticHeckeScaledEulerProduct W S χ.1 z)*A at hprod
  rw [hbadOne,mul_one,← Finset.mul_prod_erase _ _ (Finset.mem_univ (1:heckeBaseChangeKer e))] at hprod
  have hbase := ellipticHeckeScaledEulerProduct_one W S hz
  have hB : B≠0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ => numberFieldEulerFactor_ne_zero W (by linarith) v
  change fieldLSeries e W z=A/B*W.LSeries z*
    (∏ χ ∈ (Finset.univ : Finset (heckeBaseChangeKer e)).erase 1,ellipticHeckeScaledEulerProduct W S χ.1 z)
  change W.LSeries z = ellipticHeckeScaledEulerProduct W S 1 z * B at hbase
  change fieldLSeries e W z =
    (ellipticHeckeScaledEulerProduct W S 1 z *
      ∏ χ ∈ (Finset.univ : Finset (heckeBaseChangeKer e)).erase 1,
        ellipticHeckeScaledEulerProduct W S χ.1 z) * A at hprod
  rw [hbase,hprod]
  field_simp [hB]

/-- The genuine abelian projection for an arbitrary elliptic equation,
with the actual integral representative and its omitted discriminant
primes exposed in the conclusion. These omissions need not contain
all ramified extension primes. The central unit is the ratio of the
omitted actual ordinary factors. -/
theorem ellipticAbelianEulerProjection_general
    (e : F≤L) [letI := incAlg e; IsGalois F L]
    [letI := incAlg e; IsMulCommutative Gal(L/F)]
    (W : WeierstrassCurve F) [W.IsElliptic] :
    ∃ (I : WeierstrassCurve (𝓞 F)) (C : VariableChange F)
        (hΔ : I.Δ≠0) (Q : ℂ→ℂ),
      C • W=I.baseChange F ∧
      Q=ellipticAbelianCorrection e (I.baseChange F) (finitePlaceDivisors I.Δ hΔ) ∧
      Meromorphic Q ∧
      (∀ z, (1:ℝ)/2<z.re → AnalyticAt ℂ Q z ∧ Q z≠0) ∧
      (∀ z, (3:ℝ)/2<z.re → fieldLSeries e W z =
        Q z*W.LSeries z*
          ∏ χ∈(Finset.univ : Finset (heckeBaseChangeKer e)).erase 1,
            ellipticHeckeScaledEulerProduct W (finitePlaceDivisors I.Δ hΔ) χ.1 z) := by
  obtain ⟨I,C,hWI,hΔ⟩ := exists_integral_elliptic_model W
  let S := finitePlaceDivisors I.Δ hΔ
  let Q := ellipticAbelianCorrection e (I.baseChange F) S
  obtain ⟨hm,ha⟩ := ellipticAbelianCorrection_unit e (I.baseChange F) S
  refine ⟨I,C,hΔ,Q,hWI,rfl,hm,ha,?_⟩
  intro z hz
  have h := ellipticAbelianEulerProjection e I hΔ hz
  dsimp only at h
  rw [← hWI,fieldLSeries_variableChange,LSeries_variableChange] at h
  simpa only [ellipticHeckeScaledEulerProduct_variableChange,Q,S,← hWI] using h

/-- The exact finite quotient relating two omission sets. Its
orientation is the T-omitted factors divided by the S-omitted factors
over their union. -/
def ellipticHeckeScaledOmissionCorrection (W : WeierstrassCurve K)
    (S T : Finset (FinPlace K)) (χ : CFT.Hecke K) (z : ℂ) : ℂ :=
  (∏ v∈S∪T,ellipticHeckeScaledEulerFactor W T χ z v) /
    (∏ v∈S∪T,ellipticHeckeScaledEulerFactor W S χ z v)

/-- Any two finite omission sets for the indicated scaled Hecke Euler
product differ by the explicitly defined central analytic unit. -/
theorem ellipticHeckeScaledEulerOmissions
    (W : WeierstrassCurve K) (S T : Finset (FinPlace K)) (χ : CFT.Hecke K) :
    Meromorphic (ellipticHeckeScaledOmissionCorrection W S T χ) ∧
      (∀ z, (1:ℝ)/2 < z.re →
        AnalyticAt ℂ (ellipticHeckeScaledOmissionCorrection W S T χ) z ∧
          ellipticHeckeScaledOmissionCorrection W S T χ z≠0) ∧
      ∀ z, (3:ℝ)/2 < z.re →
        ellipticHeckeScaledEulerProduct W T χ z =
          ellipticHeckeScaledOmissionCorrection W S T χ z *
            ellipticHeckeScaledEulerProduct W S χ z := by
  let U := S∪T
  let a := fun v z => ellipticHeckeScaledEulerFactor W S χ z v
  let b := fun v z => ellipticHeckeScaledEulerFactor W T χ z v
  have hunit (V : Finset (FinPlace K)) (v : FinPlace K) :
      Meromorphic (fun z => ellipticHeckeScaledEulerFactor W V χ z v) ∧
      ∀ z, (1:ℝ)/2<z.re → AnalyticAt ℂ (fun t =>
        ellipticHeckeScaledEulerFactor W V χ t v) z ∧
          ellipticHeckeScaledEulerFactor W V χ z v≠0 := by
    by_cases hv : v∈V
    · simpa [ellipticHeckeScaledEulerFactor,hv] using
        (show Meromorphic (fun _ : ℂ => (1:ℂ)) ∧
        ∀ z : ℂ, (1:ℝ)/2<z.re → AnalyticAt ℂ (fun _ : ℂ => (1:ℂ)) z ∧ (1:ℂ)≠0
         from ⟨fun _=>analyticAt_const.meromorphicAt,fun _ _=>⟨analyticAt_const,one_ne_zero⟩⟩)
    · simpa [ellipticHeckeScaledEulerFactor,hv] using
        scaledNumberFieldEulerFactor_meromorphic_unit W v (χ.euler v:ℂ) (χ.norm_euler_le v)
  let A : ℂ→ℂ := fun z => ∏ v∈U,a v z
  let B : ℂ→ℂ := fun z => ∏ v∈U,b v z
  have ha := meromorphic_unit_finset U a (fun v _=>hunit S v)
  have hb := meromorphic_unit_finset U b (fun v _=>hunit T v)
  change Meromorphic (B/A) ∧ _
  refine ⟨hb.1.div ha.1,fun z hz=>⟨(hb.2 z hz).1.div (ha.2 z hz).1 (ha.2 z hz).2,
    div_ne_zero (hb.2 z hz).2 (ha.2 z hz).2⟩,?_⟩
  intro z hz
  have h := hasProd_mul_finset_eq_of_eq_off U
    (hasProd_ellipticHeckeScaledEulerProduct W S χ hz)
    (hasProd_ellipticHeckeScaledEulerProduct W T χ hz) (by
      intro v hv
      have hS : v∉S := fun he=>hv (Finset.mem_union.mpr (Or.inl he))
      have hT : v∉T := fun he=>hv (Finset.mem_union.mpr (Or.inr he))
      simp [ellipticHeckeScaledEulerFactor,hS,hT])
  change ellipticHeckeScaledEulerProduct W T χ z =
    B z / A z * ellipticHeckeScaledEulerProduct W S χ z
  have hA : A z ≠ 0 := (ha.2 z (by linarith)).2
  change ellipticHeckeScaledEulerProduct W S χ z * B z =
    ellipticHeckeScaledEulerProduct W T χ z * A z at h
  rw [div_mul_eq_mul_div]
  exact (eq_div_iff hA).2 (by rw [mul_comm (B z)]; exact h.symm)


/-- Central-unit-corrected abelian projection for any finite omission
set in the scaled Euler products. The displayed correction is the
actual good-model correction multiplied by the explicit ratios of
finite omitted scaled factors, not by assumed bad-place identities. -/
theorem ellipticAbelianEulerProjection_scaled
    (e : F≤L) [letI := incAlg e; IsGalois F L]
    [letI := incAlg e; IsMulCommutative Gal(L/F)]
    (W : WeierstrassCurve F) [W.IsElliptic] (S : Finset (FinPlace F)) :
    ∃ (I : WeierstrassCurve (𝓞 F)) (C : VariableChange F)
        (hΔ : I.Δ≠0) (Q : ℂ→ℂ),
      C • W=I.baseChange F ∧
      Q=(fun z =>
        ellipticAbelianCorrection e (I.baseChange F) (finitePlaceDivisors I.Δ hΔ) z *
          ∏ χ∈(Finset.univ : Finset (heckeBaseChangeKer e)).erase 1,
            ellipticHeckeScaledOmissionCorrection W S (finitePlaceDivisors I.Δ hΔ) χ.1 z) ∧
      Meromorphic Q ∧
      (∀ z, (1:ℝ)/2<z.re → AnalyticAt ℂ Q z ∧ Q z≠0) ∧
      ∀ z, (3:ℝ)/2<z.re → fieldLSeries e W z =
        Q z*W.LSeries z*
          ∏ χ∈(Finset.univ : Finset (heckeBaseChangeKer e)).erase 1,
            ellipticHeckeScaledEulerProduct W S χ.1 z := by
  obtain ⟨I,C,hΔ,Q,hWI,hQdef,hQm,hQa,hQ⟩ :=
    ellipticAbelianEulerProjection_general e W
  let T := finitePlaceDivisors I.Δ hΔ
  let J := (Finset.univ : Finset (heckeBaseChangeKer e)).erase 1
  let Qχ : heckeBaseChangeKer e→ℂ→ℂ := fun χ =>
    ellipticHeckeScaledOmissionCorrection W S T χ.1
  have hQχ (χ : heckeBaseChangeKer e) := ellipticHeckeScaledEulerOmissions W S T χ.1
  let A : ℂ→ℂ := fun z => ∏ χ∈J,Qχ χ z
  have hA := meromorphic_unit_finset J Qχ (fun χ _=>⟨(hQχ χ).1,(hQχ χ).2.1⟩)
  refine ⟨I,C,hΔ,Q*A,hWI,?_,hQm.mul hA.1,fun z hz=>⟨(hQa z hz).1.mul (hA.2 z hz).1,
    mul_ne_zero (hQa z hz).2 (hA.2 z hz).2⟩,?_⟩
  · rw [hQdef]
    rfl
  intro z hz
  rw [hQ z hz]
  have he : (∏ χ∈J,ellipticHeckeScaledEulerProduct W T χ.1 z)=
      ∏ χ∈J,Qχ χ z*ellipticHeckeScaledEulerProduct W S χ.1 z :=
    Finset.prod_congr rfl fun χ _=>(hQχ χ).2.2 z hz
  change Q z*W.LSeries z*(∏ χ∈J,ellipticHeckeScaledEulerProduct W T χ.1 z)=_
  rw [he,Finset.prod_mul_distrib]
  change _ = (Q z*A z)*W.LSeries z*_
  dsimp [A]
  ring


end TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction
