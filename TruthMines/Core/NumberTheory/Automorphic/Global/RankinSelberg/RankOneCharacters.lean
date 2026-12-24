/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.PeterssonResidue
public import TruthMines.Core.NumberTheory.Automorphic.Global.HeckeDeterminantTwist
import TruthMines.Core.NumberTheory.Arith.CFT.HeckeFinite
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.CentralQuotient

/-! # Recovery of Tate's global integral at rank one
Every number field and every pair of finite-order idele-class characters is allowed.
The normalization compares the actual automorphic quotient volume, including at poles. -/

@[expose] public noncomputable section
set_option autoImplicit false
open NumberField MeasureTheory Matrix Filter Topology
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open TruthMines.Core.MeasureTheory.DiscreteQuotient TruthMines.Core.MeasureTheory.InverseCoset
open scoped ComplexConjugate
namespace TruthMines.Core.NumberTheory.Automorphic.Global
variable {K : Type*} [Field K] [NumberField K]
private theorem norm_heckeDetCharacter {n : ℕ} (η : CFT.Hecke K) (g : AdelicGL n K) :
    ‖(heckeDetCharacter n η g : ℂ)‖ = 1 :=
  η.norm_coe_apply _

/-- The existing determinant twist preserves square-integrable cuspidal functions. -/
def squareCuspDetTwist {n : ℕ} {μ : Measure (normOneGL n K)} [μ.IsHaarMeasure] (η : CFT.Hecke K) (f : squareIntegrableCusp μ) :
    squareIntegrableCusp μ :=
  ⟨heckeDetTwist η f.val, f.property.congr_norm
    (continuous_descentCusp _).aestronglyMeasurable (Filter.Eventually.of_forall fun q => by
      obtain ⟨g,rfl⟩ := inverseCoset_surj (rationalNormOneGL n K).range q
      simp only [descentCusp_inverseCoset]
      change ‖f.val.val g.val‖ = ‖(heckeDetCharacter n η g.val : ℂ) * f.val.val g.val‖
      rw [norm_mul,norm_heckeDetCharacter,one_mul])⟩

variable (μ : Measure (normOneGL 1 K)) [μ.IsHaarMeasure]
variable [CompactSpace (normOneAutomorphicQuotient 1 K)]

/-- The constant cuspidal vector on the genuine rank-one quotient. -/
def rankOneUnitCusp : squareIntegrableCusp μ := by
  let f : cuspidalFunctionSubmodule 1 K := ⟨fun _ => (1 : ℂ),isCuspidalAutomorphicFunction_rankOne_const 1⟩
  refine ⟨f,?_⟩
  change MemLp (fun _ : normOneAutomorphicQuotient 1 K => (1 : ℂ)) 2 (normOneAutomorphicMeasure 1 μ)
  exact memLp_const _

/-- The actual one-dimensional automorphic form corresponding to a finite-order idele class character. -/
def rankOneHeckeCusp (η : CFT.Hecke K) : squareIntegrableCusp μ :=
  squareCuspDetTwist η (rankOneUnitCusp μ)

@[simp] theorem rankOneHeckeCusp_apply (η : CFT.Hecke K) (g : AdelicGL 1 K) :
    (rankOneHeckeCusp μ η).val.val g = (η (ideleDet K 1 g) : ℂ) := by
  change (η (ideleDet K 1 g) : ℂ) * 1 = _
  exact mul_one _

omit [CompactSpace (normOneAutomorphicQuotient 1 K)] in
private theorem scalar_ideleDet_rankOne (g : AdelicGL 1 K) :
    scalarAdelicGL 1 (ideleDet K 1 g) = g := by
  change GeneralLinearGroup.scalar (Fin 1) (Idele.unitsEquiv (Idele.unitsEquiv.symm (GeneralLinearGroup.det g))) = g
  rw [MulEquiv.apply_symm_apply]
  apply Units.ext
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst i; subst j
  simp [GeneralLinearGroup.coe_scalar,GeneralLinearGroup.val_det_apply]

omit [CompactSpace (normOneAutomorphicQuotient 1 K)] in
private theorem star_hecke_apply (η : CFT.Hecke K) (t : Idele K) :
    starRingEnd ℂ (η t : ℂ) = (η t : ℂ)⁻¹ := by
  have hn : (η t : ℂ) ≠ 0 := by exact_mod_cast η.ne_zero t
  apply mul_right_cancel₀ hn
  rw [inv_mul_cancel₀ hn,Complex.conj_mul',η.norm_coe_apply]
  norm_num

/-- On the true group, the rank-one product of the two characters cancels the central
factor of the kernel. What remains is exactly the existing scalar Tate normalization. -/
theorem rankOneHecke_integrand_eq_tate {Φ : (Fin 1 → Adele K) → ℂ}
    (hΦ : Φ ∈ SchwartzBruhat (Fin 1) K) (η ξ : CFT.Hecke K) (g : AdelicGL 1 K) (s : ℂ) :
    ((rankOneHeckeCusp μ η).val.val g * starRingEnd ℂ ((rankOneHeckeCusp μ ξ).val.val g)) *
      mirabolicEisenstein Φ (η / ξ) g s = Thesis.Tate.completed (mirabolicTheta Φ 1) (η / ξ) s := by
  let t := ideleDet K 1 g
  have hE := mirabolicEisenstein_scalarAdelicGL (by decide : 1 ≤ 1) hΦ (η / ξ) t 1 s
  rw [scalar_ideleDet_rankOne, mul_one] at hE
  rw [rankOneHeckeCusp_apply,rankOneHeckeCusp_apply,star_hecke_apply,hE]
  have hr : (((η / ξ) t : _) : ℂ) = (η t : ℂ) * (ξ t : ℂ)⁻¹ := by
    change (((η t) / (ξ t) : _) : ℂ) = _
    push_cast
    rw [div_eq_mul_inv]
  have hn : (((η / ξ) t : _) : ℂ) ≠ 0 := by exact_mod_cast (η/ξ).ne_zero t
  change ((η t : ℂ) * (ξ t : ℂ)⁻¹) * _ = _
  rw [←hr,←mul_assoc,mul_inv_cancel₀ hn,one_mul,mirabolicEisenstein_rankOne_eq_tate hΦ]

/-- The global rank-one pairing is the already normalized Tate continuation multiplied
by the actual Haar mass of the rational norm-one fundamental domain, at each regular
parameter. No equality of arbitrarily chosen Haar normalizations is assumed. -/
private theorem rankOneHecke_pairing_eq_tate_regular {Φ : (Fin 1 → Adele K) → ℂ}
    (hΦ : Φ ∈ SchwartzBruhat (Fin 1) K) (η ξ : CFT.Hecke K) {s : ℂ}
    (hs : η / ξ = 1 → s ≠ 0 ∧ s ≠ 1) :
    globalRankinSelberg Φ (η/ξ) (GlobalRapidInput.ofRankOneCusp μ (rankOneHeckeCusp μ η))
      (GlobalRapidInput.ofRankOneCusp μ (rankOneHeckeCusp μ ξ)) s =
      μ.real (exactDomain (rationalNormOneGL 1 K).range) •
        Thesis.Tate.completed (mirabolicTheta Φ 1) (η / ξ) s := by
  rw [globalRankinSelberg_eq_integral_mirabolicEisenstein (by decide : 1 ≤ 1) hΦ _ _ _ hs]
  calc _ = ∫ _g in exactDomain (rationalNormOneGL 1 K).range,
      Thesis.Tate.completed (mirabolicTheta Φ 1) (η/ξ) s ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun g => rankOneHecke_integrand_eq_tate μ hΦ η ξ g.val s
    _ = _ := by simp

/-- As normalized meromorphic functions on the whole plane, the genuine rank-one
pairing is Tate's continuation times the actual rational norm-one quotient mass. -/
theorem rankOneHecke_pairing_eq_tate {Φ : (Fin 1 → Adele K) → ℂ}
    (hΦ : Φ ∈ SchwartzBruhat (Fin 1) K) (η ξ : CFT.Hecke K) :
    globalRankinSelberg Φ (η/ξ) (GlobalRapidInput.ofRankOneCusp μ (rankOneHeckeCusp μ η))
      (GlobalRapidInput.ofRankOneCusp μ (rankOneHeckeCusp μ ξ)) =
      fun z => (μ.real (exactDomain (rationalNormOneGL 1 K).range) : ℂ) *
        Thesis.Tate.completed (mirabolicTheta Φ 1) (η/ξ) z := by
  let V : ℂ := μ.real (exactDomain (rationalNormOneGL 1 K).range)
  apply Thesis.meroNF_ext (x := (2 : ℂ)) (globalRankinSelberg_meromorphicNFOn _ _ _ _)
    (fun y hy => (Thesis.Tate.completed_nf (mirabolicTheta Φ 1) (η/ξ) hy).smul_const (s := V))
  have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hmem : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by norm_num
  apply eventually_nhdsWithin_of_eventually_nhds
  refine Filter.Eventually.mono (hopen.mem_nhds hmem) fun z hz => ?_
  have hz' : 1 < z.re := hz
  have hs : η/ξ = 1 → z ≠ 0 ∧ z ≠ 1 := by
    intro _
    constructor <;> rintro rfl <;> norm_num at hz'
  simpa only [V,Pi.smul_apply,smul_eq_mul,Complex.real_smul] using rankOneHecke_pairing_eq_tate_regular μ hΦ η ξ hs

/-- For every two genuine idele-class characters the character-normalized rank-one
pairing with the standard test has a simple pole at one exactly for equal characters. -/
theorem rankOneHecke_simplePole_iff (η ξ : CFT.Hecke K) :
    meromorphicOrderAt (globalRankinSelberg (standardVectorTest 1 K).eval (η/ξ)
      (GlobalRapidInput.ofRankOneCusp μ (rankOneHeckeCusp μ η))
      (GlobalRapidInput.ofRankOneCusp μ (rankOneHeckeCusp μ ξ))) 1 = (-1 : ℤ) ↔ η = ξ := by
  have hΦ := standardVectorTest_mem_schwartzBruhat 1 K
  constructor
  · intro hp
    by_contra hne
    have he : η / ξ ≠ 1 := fun h => hne (div_eq_one.mp h)
    have ha := analyticAt_globalRankinSelberg (by decide : 1 ≤ 1) hΦ (η/ξ)
      (GlobalRapidInput.ofRankOneCusp μ (rankOneHeckeCusp μ η))
      (GlobalRapidInput.ofRankOneCusp μ (rankOneHeckeCusp μ ξ))
      (s := (1:ℂ)) (fun h => (he h).elim)
    have hnf := globalRankinSelberg_meromorphicNFOn (standardVectorTest 1 K).eval (η/ξ)
      (GlobalRapidInput.ofRankOneCusp μ (rankOneHeckeCusp μ η))
      (GlobalRapidInput.ofRankOneCusp μ (rankOneHeckeCusp μ ξ)) (Set.mem_univ (1 : ℂ))
    have hnonneg := hnf.meromorphicOrderAt_nonneg_iff_analyticAt.mpr ha
    rw [hp] at hnonneg
    exact (by decide : ¬ (0 : ℤ) ≤ -1) (WithTop.coe_le_coe.mp hnonneg)
  · rintro rfl
    rw [div_self']
    apply cuspPair_self_simplePole_of_central_character (by decide : 1 ≤ 1)
      (rankOneHeckeCusp μ η) _ _ (fun t => (η (ideleDet K 1 (splitCenter 1 t)) : ℂ))
    · intro g t
      simp only [rankOneHeckeCusp_apply,map_mul]
      push_cast
      ring
    · intro hz
      have he := congrArg (fun f : squareIntegrableCusp μ => f.val.val 1) hz
      simp at he

end TruthMines.Core.NumberTheory.Automorphic.Global
