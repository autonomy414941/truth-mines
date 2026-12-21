module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.WeightTwoComplexPeriods
public import TruthMines.Core.NumberTheory.EllipticArithmetic.ModularSymbols.UnramifiedHeckeAlgebra
import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.WeightTwoPrimitiveTransport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The unramified Hecke action and the weight-two period pairing

The cusp-form operator uses the same positive-determinant Hermite
representatives as the existing integral-symbol operator. The normalization
is fixed by the integral of `2 π i f(z) dz`, including rational endpoint
values of the analytically continued additive twists. In weight two the
equivariance is the classical Hecke compatibility of the period pairing,
as in Stein, *Modular Forms: A Computational Approach*, Theorem 1.42.

Injectivity then gives the full unramified product law on native cusp forms
from the integral-symbol product law, not a second double-coset calculation.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter UpperHalfPlane Matrix.SpecialLinearGroup Matrix.GeneralLinearGroup CongruenceSubgroup
open scoped BigOperators MatrixGroups ModularForm Manifold Topology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.HeckePeriods

open HeckeMatrix WeightTwoAdditiveTwist

/-- The same normalized representative in the real upper-half-plane action. -/
def heckeMatrixReal (n : ℕ) (hn : 0 < n) (i : UnramifiedHeckeIndex n) : GL (Fin 2) ℝ :=
  (unramifiedHeckeMatrix n hn i).map (Rat.castHom ℝ)

private theorem heckeMatrixReal_det (n : ℕ) (hn : 0 < n) (i : UnramifiedHeckeIndex n) :
    (heckeMatrixReal n hn i).det.val = (n : ℝ) := by
  rw [heckeMatrixReal, val_det_apply]
  change ((Rat.castHom ℝ).mapMatrix (unramifiedHeckeMatrix n hn i).val).det = n
  rw [← RingHom.map_det, ← val_det_apply, unramifiedHeckeMatrix_det]
  simp

private theorem mapGL_rat_real (γ : SL(2, ℤ)) :
    (mapGL ℚ γ).map (Rat.castHom ℝ) = mapGL ℝ γ := by
  apply Units.ext
  ext i j
  change (((γ i j : ℤ) : ℚ) : ℝ) = (γ i j : ℝ)
  norm_cast

private def heckeSlashSum (N n : ℕ) (hn : 0 < n) (f : CuspForm (Gamma0 N) 2) : ℍ → ℂ :=
  ∑ i, (f : ℍ → ℂ) ∣[(2 : ℤ)] heckeMatrixReal n hn i

private theorem heckeSlashSum_slash (N n : ℕ) (hn : 0 < n) (hcop : Nat.Coprime N n)
    (f : CuspForm (Gamma0 N) 2) (g : GL (Fin 2) ℝ)
    (hg : g ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ))) :
    (heckeSlashSum N n hn f ∣[(2 : ℤ)] g) = heckeSlashSum N n hn f := by
  obtain ⟨a,ha,rfl⟩ := hg
  let aΓ : Gamma0 N := ⟨a,ha⟩
  obtain ⟨σ,hσ⟩ := unramifiedHeckeMatrix_right_perm N n hn hcop aΓ
  rw [heckeSlashSum, SlashAction.sum_slash]
  calc
    _ = ∑ i, (f : ℍ → ℂ) ∣[(2 : ℤ)] heckeMatrixReal n hn (σ i) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      obtain ⟨z,hz⟩ := hσ i
      have he : heckeMatrixReal n hn i * mapGL ℝ a =
          mapGL ℝ z.val * heckeMatrixReal n hn (σ i) := by
        simpa only [map_mul, mapGL_rat_real, heckeMatrixReal] using
          congrArg (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ)) hz
      have hz' : mapGL ℝ z.val ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) := ⟨z.val,z.property,rfl⟩
      rw [← SlashAction.slash_mul, he, SlashAction.slash_mul, SlashInvariantFormClass.slash_action_eq f _ hz']
    _ = _ := Equiv.sum_comp σ (fun i ↦ (f : ℍ → ℂ) ∣[(2 : ℤ)] heckeMatrixReal n hn i)

/-- The usual unramified Hecke sum on native weight-two cusp forms. -/
@[no_expose] def cuspFormHecke (N n : ℕ) [NeZero N] (hn : 0 < n) (hcop : Nat.Coprime N n)
    (f : CuspForm (Gamma0 N) 2) : CuspForm (Gamma0 N) 2 where
  toFun := heckeSlashSum N n hn f
  slash_action_eq' g hg := heckeSlashSum_slash N n hn hcop f g hg
  holo' := by
    change MDiff (∑ i, (f : ℍ → ℂ) ∣[(2 : ℤ)] heckeMatrixReal n hn i)
    exact .sum (fun i _ ↦ (ModularFormClass.holo f).slash _ _)
  zero_at_cusps' hc g hg := by
    rw [heckeSlashSum, SlashAction.sum_slash]
    change Tendsto (∑ i, (((f : ℍ → ℂ) ∣[(2 : ℤ)] heckeMatrixReal n hn i) ∣[(2 : ℤ)] g))
      atImInfty (𝓝 (0 : ℂ))
    have hcert (i : UnramifiedHeckeIndex n) :
        Tendsto (((f : ℍ → ℂ) ∣[(2 : ℤ)] heckeMatrixReal n hn i) ∣[(2 : ℤ)] g)
          atImInfty (𝓝 (0 : ℂ)) := by
      have hcSL : IsCusp _ 𝒮ℒ := (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z
        (Gamma0 N : Subgroup (GL (Fin 2) ℝ))).mp hc
      have hci := (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z
        (rationalLevel (Gamma0 N) (unramifiedHeckeMatrix n hn i))).mpr hcSL
      exact (rationalTranslate f (unramifiedHeckeMatrix n hn i)).zero_at_cusps' hci g hg
    have hsum := tendsto_finsetSum (Finset.univ : Finset (UnramifiedHeckeIndex n)) (fun i _ ↦ hcert i)
    rw [Finset.sum_fn]
    simpa only [Finset.sum_const_zero] using hsum

theorem cuspFormHecke_apply (N n : ℕ) [NeZero N] (hn : 0 < n) (hcop : Nat.Coprime N n)
    (f : CuspForm (Gamma0 N) 2) (z : ℍ) :
    cuspFormHecke N n hn hcop f z =
      ∑ i, ((f : ℍ → ℂ) ∣[(2 : ℤ)] heckeMatrixReal n hn i) z := by
  unfold cuspFormHecke heckeSlashSum
  exact Finset.sum_apply _ _ _

open ComplexPeriodSymbols WeightTwoPrimitiveTransport

local notation "twoPiI" => (2 * (Real.pi : ℂ) * Complex.I)

private theorem heckeMatrixReal_val (n : ℕ) (hn : 0 < n) (i : UnramifiedHeckeIndex n) :
    (heckeMatrixReal n hn i).val =
      !![((n / i.1.val : ℕ) : ℝ), (i.2.val : ℝ); 0, (i.1.val : ℝ)] := by
  change (Rat.castHom ℝ).mapMatrix (unramifiedHeckeMatrix n hn i).val = _
  rw [unramifiedHeckeMatrix_val, unramifiedHeckeRepresentative_eq]
  ext j k
  fin_cases j <;> fin_cases k <;> simp
  rw [← Int.natCast_ediv]
  norm_cast

private theorem heckeMatrixReal_lowerLeft (n : ℕ) (hn : 0 < n) (i : UnramifiedHeckeIndex n) :
    heckeMatrixReal n hn i 1 0 = 0 := by
  simp [heckeMatrixReal_val]

private def heckeAffine (n : ℕ) (i : UnramifiedHeckeIndex n) (r : ℚ) : ℚ :=
  (((n / i.1.val : ℕ) : ℚ) * r + i.2.val) / i.1.val

private def heckeSlope (n : ℕ) (i : UnramifiedHeckeIndex n) : ℝ :=
  ((n / i.1.val : ℕ) : ℝ) / i.1.val

private theorem heckeSlope_pos (n : ℕ) (hn : 0 < n) (i : UnramifiedHeckeIndex n) :
    0 < heckeSlope n i := by
  have hd : 0 < i.1.val := (Nat.zero_le _).trans_lt i.2.isLt
  have hdiv : i.1.val ∣ n := (Nat.mem_divisors.mp i.1.property).1
  have hq : 0 < n / i.1.val := Nat.div_pos (Nat.le_of_dvd hn hdiv) hd
  unfold heckeSlope
  positivity

private theorem heckeMatrixReal_smul (n : ℕ) (hn : 0 < n) (i : UnramifiedHeckeIndex n) (z : ℍ) :
    ((heckeMatrixReal n hn i • z : ℍ) : ℂ) =
      (((n / i.1.val : ℕ) : ℂ) * (z : ℂ) + i.2.val) / i.1.val := by
  have hd : 0 < (heckeMatrixReal n hn i).det.val := by
    rw [heckeMatrixReal_det]
    exact_mod_cast hn
  rw [UpperHalfPlane.coe_smul_of_det_pos hd]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom, heckeMatrixReal_val]

private theorem unramifiedHeckeCusp_infty (n : ℕ) (hn : 0 < n) (i : UnramifiedHeckeIndex n) :
    unramifiedHeckeCusp n hn i (maninCuspAt 1) = maninCuspAt 1 := by
  apply Subtype.ext
  rw [← rationalCuspEquiv_infty, unramifiedHeckeCusp_val]
  simp only [rationalCuspEquiv_val, OnePoint.map_infty]

private theorem unramifiedHeckeCusp_rational (n : ℕ) (hn : 0 < n) (i : UnramifiedHeckeIndex n) (r : ℚ) :
    unramifiedHeckeCusp n hn i (rationalManinCusp r) = rationalManinCusp (heckeAffine n i r) := by
  apply Subtype.ext
  rw [unramifiedHeckeCusp_val, rationalManinCusp_val, rationalManinCusp_val, OnePoint.map_some]
  simp [heckeAffine, Rat.cast_div, Rat.cast_add, Rat.cast_mul]

private theorem tendsto_mul_nhdsGT_zero {u : ℝ} (hu : 0 < u) :
    Tendsto (fun t : ℝ ↦ u * t) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  have ht : Tendsto (fun t : ℝ ↦ u * t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcont : Continuous (fun t : ℝ ↦ u * t) := continuous_const.mul continuous_id
    simpa only [mul_zero] using (hcont.tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  change Filter.map (fun t : ℝ ↦ u * t) (𝓝[>] (0 : ℝ)) ≤ 𝓝 0 ⊓ Filter.principal (Set.Ioi 0)
  refine le_inf ht (le_principal_iff.mpr ?_)
  change ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < u * t
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact mul_pos hu ht

private theorem cuspPeriodValue_translate_hecke (N n : ℕ) [NeZero N] (hn : 0 < n)
    (f : CuspForm (Gamma0 N) 2) (i : UnramifiedHeckeIndex n) (x : ManinCusps) :
    cuspPeriodValue (rationalTranslate f (unramifiedHeckeMatrix n hn i)) x =
      cuspPeriodValue f (unramifiedHeckeCusp n hn i x) := by
  obtain ⟨r,rfl⟩ := rationalCuspEquiv.surjective x
  cases r with
  | infty => simp [unramifiedHeckeCusp_infty]
  | coe r =>
    change cuspPeriodValue (rationalTranslate f (unramifiedHeckeMatrix n hn i)) (rationalManinCusp r) =
      cuspPeriodValue f (unramifiedHeckeCusp n hn i (rationalManinCusp r))
    rw [unramifiedHeckeCusp_rational,cuspPeriodValue_rational,cuspPeriodValue_rational]
    let G := heckeMatrixReal n hn i
    let f' := rationalTranslate f (unramifiedHeckeMatrix n hn i)
    obtain ⟨P,hP,hPi⟩ := exists_normalizedPrimitive f
    obtain ⟨Q,hQ,hQi⟩ := exists_normalizedPrimitive f'
    have hG : 0 < G.det.val := by
      dsimp [G]
      rw [heckeMatrixReal_det]
      exact_mod_cast hn
    obtain ⟨c,hc⟩ := primitive_transport_constant G hG f P Q twoPiI hP hQ
    have hlim0 : Tendsto (fun z : ℍ ↦ P (G • z : ℍ)) atImInfty (𝓝 0) :=
      hPi.comp (tendsto_smul_atImInfty (heckeMatrixReal_lowerLeft n hn i))
    have hlimc : Tendsto (fun z : ℍ ↦ P (G • z : ℍ)) atImInfty (𝓝 c) := by
      simpa only [hc,zero_add] using (hQi.add (tendsto_const_nhds (x := c)))
    have hzero : 0 = c := tendsto_nhds_unique hlim0 hlimc
    have hPQ (z : ℍ) : P (G • z : ℍ) = Q z := by
      simpa only [← hzero,add_zero] using hc z
    have hL := tendsto_normalizedPrimitive_at_rational f' r hQ hQi
    have hR := (tendsto_normalizedPrimitive_at_rational f (heckeAffine n i r) hP hPi).comp
      (tendsto_mul_nhdsGT_zero (heckeSlope_pos n hn i))
    refine tendsto_nhds_unique hL (hR.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    let z : ℍ := ⟨(r : ℂ) + Complex.I * (t : ℂ), by simpa using (show 0 < t from ht)⟩
    change P ((heckeAffine n i r : ℂ) + Complex.I * ((heckeSlope n i * t : ℝ) : ℂ)) = Q z
    rw [← hPQ z]
    congr 1
    change _ = ((heckeMatrixReal n hn i • z : ℍ) : ℂ)
    rw [heckeMatrixReal_smul]
    simp only [z, heckeAffine, heckeSlope, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast,
      Complex.ofReal_mul, Complex.ofReal_natCast, div_eq_mul_inv, Complex.ofReal_inv, Rat.cast_inv]
    ring

private theorem cuspPeriodValue_cuspFormHecke (N n : ℕ) [NeZero N] (hn : 0 < n) (hcop : Nat.Coprime N n)
    (f : CuspForm (Gamma0 N) 2) (x : ManinCusps) :
    cuspPeriodValue (cuspFormHecke N n hn hcop f) x =
      ∑ i, cuspPeriodValue f (unramifiedHeckeCusp n hn i x) := by
  let Q (i : UnramifiedHeckeIndex n) := (exists_normalizedPrimitive
    (rationalTranslate f (unramifiedHeckeMatrix n hn i))).choose
  have hQ (i : UnramifiedHeckeIndex n) := (exists_normalizedPrimitive
    (rationalTranslate f (unramifiedHeckeMatrix n hn i))).choose_spec
  have hD (z : ℍ) : HasDerivAt (fun w : ℂ ↦ ∑ i, Q i w)
      (twoPiI * cuspFormHecke N n hn hcop f z) (z : ℂ) := by
    rw [cuspFormHecke_apply, Finset.mul_sum]
    exact HasDerivAt.fun_sum (fun i _ ↦ (hQ i).1 z)
  have hI : Tendsto (fun z : ℍ ↦ ∑ i, Q i (z : ℂ)) atImInfty (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ ↦ (hQ i).2)
  obtain ⟨p,rfl⟩ := maninCuspAt_surjective x
  obtain ⟨γ,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center (SL(2,ℤ))) p
  have ha := tendsto_smul_normalizedPrimitive_integral (cuspFormHecke N n hn hcop f) γ hD hI
  have hb := tendsto_finsetSum Finset.univ (fun i _ ↦
    tendsto_smul_normalizedPrimitive_integral (rationalTranslate f (unramifiedHeckeMatrix n hn i))
      γ (hQ i).1 (hQ i).2)
  simpa only [cuspPeriodValue_translate_hecke] using tendsto_nhds_unique ha hb

/-- The complex period pairing intertwines the usual Hecke sum on cusp forms
with the existing integral-symbol operator at every positive determinant
prime to the level. -/
theorem complexPeriodMap_cuspFormHecke (N n : ℕ) [NeZero N] (hn : 0 < n) (hcop : Nat.Coprime N n)
    (f : CuspForm (Gamma0 N) 2) :
    complexPeriodMap N (cuspFormHecke N n hn hcop f) =
      (complexPeriodMap N f).comp (weightTwoHecke N n hn hcop) := by
  apply weightTwoCuspEdges_ext N
  intro x y
  change complexPeriodSymbol N (cuspFormHecke N n hn hcop f) (weightTwoCuspEdge N x y) =
    complexPeriodSymbol N f (weightTwoHecke N n hn hcop (weightTwoCuspEdge N x y))
  rw [complexPeriodSymbol_edge, cuspPeriodValue_cuspFormHecke, cuspPeriodValue_cuspFormHecke,
    weightTwoHecke_edge, map_sum]
  simp only [complexPeriodSymbol_edge, Finset.sum_sub_distrib]

/-- The unramified Hecke operator on native complex weight-two cusp forms,
as a complex-linear endomorphism. -/
@[no_expose] def cuspFormHeckeₗ (N n : ℕ) [NeZero N] (hn : 0 < n) (hcop : Nat.Coprime N n) :
    Module.End ℂ (CuspForm (Gamma0 N) 2) where
  toFun := cuspFormHecke N n hn hcop
  map_add' f g := by
    apply complexPeriodMap_injective N
    apply LinearMap.ext
    intro x
    simp only [complexPeriodMap_cuspFormHecke, map_add, LinearMap.comp_apply, LinearMap.add_apply]
  map_smul' a f := by
    apply complexPeriodMap_injective N
    apply LinearMap.ext
    intro x
    simp only [complexPeriodMap_cuspFormHecke, map_smul, LinearMap.comp_apply, LinearMap.smul_apply,
      RingHom.id_apply]

@[simp] theorem cuspFormHeckeₗ_apply (N n : ℕ) [NeZero N] (hn : 0 < n) (hcop : Nat.Coprime N n)
    (f : CuspForm (Gamma0 N) 2) : cuspFormHeckeₗ N n hn hcop f = cuspFormHecke N n hn hcop f := by
  unfold cuspFormHeckeₗ
  rfl

@[simp] theorem cuspFormHeckeₗ_one (N : ℕ) [NeZero N] (hcop : Nat.Coprime N 1) :
    cuspFormHeckeₗ N 1 (by decide) hcop = 1 := by
  apply LinearMap.ext
  intro f
  change cuspFormHecke N 1 (by decide) hcop f = f
  apply complexPeriodMap_injective N
  rw [complexPeriodMap_cuspFormHecke, weightTwoHecke_one]
  rfl

/-- Classical unramified weight-two Hecke multiplication on cusp forms:
`T_m T_n = ∑_{d ∣ gcd(m,n)} d T_{mn/d²}`. -/
theorem cuspFormHeckeₗ_mul (N m n : ℕ) [NeZero N] (hm : 0 < m) (hn : 0 < n)
    (hNm : Nat.Coprime N m) (hNn : Nat.Coprime N n) :
    cuspFormHeckeₗ N m hm hNm * cuspFormHeckeₗ N n hn hNn =
      ∑ d ∈ (m.gcd n).divisors.attach,
        let k := m * n / d.val^2
        have hd : d.val ∣ m.gcd n := (Nat.mem_divisors.mp d.property).1
        have hd₂ : d.val^2 ∣ m * n := by
          simpa only [pow_two] using Nat.mul_dvd_mul (hd.trans (Nat.gcd_dvd_left m n))
            (hd.trans (Nat.gcd_dvd_right m n))
        d.val • cuspFormHeckeₗ N k
          (Nat.div_pos (Nat.le_of_dvd (mul_pos hm hn) hd₂)
            (pow_pos (Nat.pos_of_mem_divisors d.property) _))
          ((hNm.mul_right hNn).coprime_dvd_right (Nat.div_dvd_of_dvd hd₂)) := by
  apply LinearMap.ext
  intro f
  apply complexPeriodMap_injective N
  apply LinearMap.ext
  intro x
  have h := LinearMap.congr_fun
    ((weightTwoHecke_commute N n m hn hm hNn hNm).trans (weightTwoHecke_mul N m n hm hn hNm hNn)) x
  simp only [Module.End.mul_apply, LinearMap.sum_apply, LinearMap.smul_apply] at h
  simp only [Module.End.mul_apply, LinearMap.sum_apply, LinearMap.smul_apply, cuspFormHeckeₗ_apply,
    complexPeriodMap_cuspFormHecke, LinearMap.comp_apply, map_sum, map_nsmul]
  rw [h, map_sum]
  simp only [map_nsmul]

/-- All positive Hecke operators coprime to the level commute on native cusp forms. -/
theorem cuspFormHeckeₗ_commute (N m n : ℕ) [NeZero N] (hm : 0 < m) (hn : 0 < n)
    (hNm : Nat.Coprime N m) (hNn : Nat.Coprime N n) :
    Commute (cuspFormHeckeₗ N m hm hNm) (cuspFormHeckeₗ N n hn hNn) := by
  change cuspFormHeckeₗ N m hm hNm * cuspFormHeckeₗ N n hn hNn =
    cuspFormHeckeₗ N n hn hNn * cuspFormHeckeₗ N m hm hNm
  apply LinearMap.ext
  intro f
  apply complexPeriodMap_injective N
  apply LinearMap.ext
  intro x
  have h := LinearMap.congr_fun (weightTwoHecke_commute N n m hn hm hNn hNm) x
  simpa only [Module.End.mul_apply, cuspFormHeckeₗ_apply, complexPeriodMap_cuspFormHecke,
    LinearMap.comp_apply] using congrArg (complexPeriodMap N f) h

end TruthMines.Core.NumberTheory.EllipticArithmetic.HeckePeriods
