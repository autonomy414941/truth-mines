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

private theorem mapGL_rat_real (γ : SL(2, ℤ)) :
    (mapGL ℚ γ).map (Rat.castHom ℝ) = mapGL ℝ γ := by
  apply Units.ext
  ext i j
  change (((γ i j : ℤ) : ℚ) : ℝ) = (γ i j : ℝ)
  norm_cast

private def matrixSlashSum {ι : Type*} [Fintype ι] (N : ℕ) (A : ι → Gq)
    (f : CuspForm (Gamma0 N) 2) : ℍ → ℂ :=
  ∑ i, (f : ℍ → ℂ) ∣[(2 : ℤ)] (A i).map (Rat.castHom ℝ)

private theorem matrixSlashSum_slash {ι : Type*} [Fintype ι] (N : ℕ) (A : ι → Gq)
    (hA : ∀ a : Gamma0 N, ∃ σ : Equiv.Perm ι, ∀ i, ∃ z : Gamma0 N,
      A i * mapGL ℚ a.val = mapGL ℚ z.val * A (σ i))
    (f : CuspForm (Gamma0 N) 2) (g : GL (Fin 2) ℝ)
    (hg : g ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ))) :
    (matrixSlashSum N A f ∣[(2 : ℤ)] g) = matrixSlashSum N A f := by
  obtain ⟨a,ha,rfl⟩ := hg
  obtain ⟨σ,hσ⟩ := hA ⟨a,ha⟩
  rw [matrixSlashSum, SlashAction.sum_slash]
  calc
    _ = ∑ i, (f : ℍ → ℂ) ∣[(2 : ℤ)] (A (σ i)).map (Rat.castHom ℝ) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      obtain ⟨z,hz⟩ := hσ i
      have he : (A i).map (Rat.castHom ℝ) * mapGL ℝ a =
          mapGL ℝ z.val * (A (σ i)).map (Rat.castHom ℝ) := by
        simpa only [map_mul, mapGL_rat_real] using
          congrArg (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ)) hz
      have hz' : mapGL ℝ z.val ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) := ⟨z.val,z.property,rfl⟩
      rw [← SlashAction.slash_mul, he, SlashAction.slash_mul, SlashInvariantFormClass.slash_action_eq f _ hz']
    _ = _ := Equiv.sum_comp σ (fun i ↦ (f : ℍ → ℂ) ∣[(2 : ℤ)] (A i).map (Rat.castHom ℝ))

/-- A rational slash sum with a right permutation by the level group
preserves holomorphy and vanishes at every cusp of that level. -/
@[no_expose] def cuspFormSlashSum {ι : Type*} [Fintype ι] (N : ℕ) [NeZero N] (A : ι → Gq)
    (hA : ∀ a : Gamma0 N, ∃ σ : Equiv.Perm ι, ∀ i, ∃ z : Gamma0 N,
      A i * mapGL ℚ a.val = mapGL ℚ z.val * A (σ i))
    (f : CuspForm (Gamma0 N) 2) : CuspForm (Gamma0 N) 2 where
  toFun := matrixSlashSum N A f
  slash_action_eq' g hg := matrixSlashSum_slash N A hA f g hg
  holo' := by
    change MDiff (∑ i, (f : ℍ → ℂ) ∣[(2 : ℤ)] (A i).map (Rat.castHom ℝ))
    exact .sum (fun i _ ↦ (ModularFormClass.holo f).slash _ _)
  zero_at_cusps' hc g hg := by
    rw [matrixSlashSum, SlashAction.sum_slash]
    change Tendsto (∑ i, (((f : ℍ → ℂ) ∣[(2 : ℤ)] (A i).map (Rat.castHom ℝ)) ∣[(2 : ℤ)] g))
      atImInfty (𝓝 (0 : ℂ))
    have hcert (i : ι) :
        Tendsto (((f : ℍ → ℂ) ∣[(2 : ℤ)] (A i).map (Rat.castHom ℝ)) ∣[(2 : ℤ)] g)
          atImInfty (𝓝 (0 : ℂ)) := by
      have hcSL : IsCusp _ 𝒮ℒ := (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z
        (Gamma0 N : Subgroup (GL (Fin 2) ℝ))).mp hc
      have hci := (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z
        (rationalLevel (Gamma0 N) (A i))).mpr hcSL
      exact (rationalTranslate f (A i)).zero_at_cusps' hci g hg
    have hsum := tendsto_finsetSum (Finset.univ : Finset ι) (fun i _ ↦ hcert i)
    rw [Finset.sum_fn]
    simpa only [Finset.sum_const_zero] using hsum

theorem cuspFormSlashSum_apply {ι : Type*} [Fintype ι] (N : ℕ) [NeZero N] (A : ι → Gq)
    (hA : ∀ a : Gamma0 N, ∃ σ : Equiv.Perm ι, ∀ i, ∃ z : Gamma0 N,
      A i * mapGL ℚ a.val = mapGL ℚ z.val * A (σ i))
    (f : CuspForm (Gamma0 N) 2) (z : ℍ) :
    cuspFormSlashSum N A hA f z =
      ∑ i, ((f : ℍ → ℂ) ∣[(2 : ℤ)] (A i).map (Rat.castHom ℝ)) z := by
  unfold cuspFormSlashSum matrixSlashSum
  exact Finset.sum_apply _ _ _

/-- The usual unramified Hecke sum on native weight-two cusp forms. -/
@[no_expose] def cuspFormHecke (N n : ℕ) [NeZero N] (hn : 0 < n) (hcop : Nat.Coprime N n)
    (f : CuspForm (Gamma0 N) 2) : CuspForm (Gamma0 N) 2 :=
  cuspFormSlashSum N (unramifiedHeckeMatrix n hn) (unramifiedHeckeMatrix_right_perm N n hn hcop) f

theorem cuspFormHecke_apply (N n : ℕ) [NeZero N] (hn : 0 < n) (hcop : Nat.Coprime N n)
    (f : CuspForm (Gamma0 N) 2) (z : ℍ) :
    cuspFormHecke N n hn hcop f z =
      ∑ i, ((f : ℍ → ℂ) ∣[(2 : ℤ)] heckeMatrixReal n hn i) z :=
  cuspFormSlashSum_apply N _ (unramifiedHeckeMatrix_right_perm N n hn hcop) f z

open ComplexPeriodSymbols WeightTwoPrimitiveTransport

local notation "twoPiI" => (2 * (Real.pi : ℂ) * Complex.I)

theorem heckeMatrixReal_val (n : ℕ) (hn : 0 < n) (i : UnramifiedHeckeIndex n) :
    (heckeMatrixReal n hn i).val =
      !![((n / i.1.val : ℕ) : ℝ), (i.2.val : ℝ); 0, (i.1.val : ℝ)] := by
  change (Rat.castHom ℝ).mapMatrix (unramifiedHeckeMatrix n hn i).val = _
  rw [unramifiedHeckeMatrix_val, unramifiedHeckeRepresentative_eq]
  ext j k
  fin_cases j <;> fin_cases k <;> simp
  rw [← Int.natCast_ediv]
  norm_cast

private def heckeAffine (n : ℕ) (i : UnramifiedHeckeIndex n) (r : ℚ) : ℚ :=
  (((n / i.1.val : ℕ) : ℚ) * r + i.2.val) / i.1.val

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

/-- Positive upper-triangular rational matrices carry the normalized
period at a rational cusp to the period at its affine image. -/
theorem cuspPeriodValue_translate_upper {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (f : CuspForm Γ 2) (g : Gq) (a b d : ℚ) (ha : 0 < a) (hd : 0 < d)
    (hG : (g.map (Rat.castHom ℝ)).val = !![(a : ℝ), (b : ℝ); 0, (d : ℝ)]) (r : ℚ) :
    cuspPeriodValue (rationalTranslate f g) (rationalManinCusp r) =
      cuspPeriodValue f (rationalManinCusp ((a*r+b)/d)) := by
  rw [cuspPeriodValue_rational,cuspPeriodValue_rational]
  let G := g.map (Rat.castHom ℝ)
  let f' := rationalTranslate f g
  obtain ⟨P,hP,hPi⟩ := exists_normalizedPrimitive f
  obtain ⟨Q,hQ,hQi⟩ := exists_normalizedPrimitive f'
  have hGdet : 0 < G.det.val := by
    rw [val_det_apply,hG, Matrix.det_fin_two_of]
    have har : 0 < (a : ℝ) := by exact_mod_cast ha
    have hdr : 0 < (d : ℝ) := by exact_mod_cast hd
    simpa only [mul_zero,sub_zero] using mul_pos har hdr
  have h0 : G 1 0 = 0 := by rw [hG]; rfl
  obtain ⟨c,hc⟩ := primitive_transport_constant G hGdet f P Q twoPiI hP hQ
  have hlim0 : Tendsto (fun z : ℍ ↦ P (G • z : ℍ)) atImInfty (𝓝 0) :=
    hPi.comp (tendsto_smul_atImInfty h0)
  have hlimc : Tendsto (fun z : ℍ ↦ P (G • z : ℍ)) atImInfty (𝓝 c) := by
    simpa only [hc,zero_add] using (hQi.add (tendsto_const_nhds (x := c)))
  have hzero : 0 = c := tendsto_nhds_unique hlim0 hlimc
  have hPQ (z : ℍ) : P (G • z : ℍ) = Q z := by
    simpa only [← hzero,add_zero] using hc z
  have hs : 0 < (a : ℝ)/(d : ℝ) := by
    exact div_pos (by exact_mod_cast ha) (by exact_mod_cast hd)
  have hL := tendsto_normalizedPrimitive_at_rational f' r hQ hQi
  have hR := (tendsto_normalizedPrimitive_at_rational f ((a*r+b)/d) hP hPi).comp
      (tendsto_mul_nhdsGT_zero hs)
  refine tendsto_nhds_unique hL (hR.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  let z : ℍ := ⟨(r : ℂ) + Complex.I * (t : ℂ), by simpa using (show 0 < t from ht)⟩
  change P ((((a*r+b)/d : ℚ) : ℂ) + Complex.I * ((((a : ℝ)/(d : ℝ))*t : ℝ) : ℂ)) = Q z
  rw [← hPQ z]
  congr 1
  rw [coe_smul_of_det_pos hGdet, UpperHalfPlane.num, UpperHalfPlane.denom, hG]
  change ((((a*r+b)/d : ℚ) : ℂ) + Complex.I * ((((a : ℝ)/(d : ℝ))*t : ℝ) : ℂ)) =
    ((((a : ℝ) : ℂ) * (z : ℂ) + ((b : ℝ) : ℂ)) /
      ((0 : ℂ) * (z : ℂ) + ((d : ℝ) : ℂ)))
  simp [z, div_eq_mul_inv]
  ring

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
    rw [unramifiedHeckeCusp_rational]
    have hd : 0 < i.1.val := (Nat.zero_le _).trans_lt i.2.isLt
    have hdiv : i.1.val ∣ n := (Nat.mem_divisors.mp i.1.property).1
    have ha : 0 < n / i.1.val := Nat.div_pos (Nat.le_of_dvd hn hdiv) hd
    exact cuspPeriodValue_translate_upper f _ (n / i.1.val : ℕ) i.2.val i.1.val
      (by exact_mod_cast ha) (by exact_mod_cast hd) (by
        simpa only [Rat.cast_natCast,heckeMatrixReal] using (heckeMatrixReal_val n hn i)) r

/-- Normalized periods commute with a finite slash sum whose level action
permutes the rational representatives. -/
theorem cuspPeriodValue_cuspFormSlashSum {ι : Type*} [Fintype ι] (N : ℕ) [NeZero N]
    (A : ι → Gq)
    (hA : ∀ a : Gamma0 N, ∃ σ : Equiv.Perm ι, ∀ i, ∃ z : Gamma0 N,
      A i * mapGL ℚ a.val = mapGL ℚ z.val * A (σ i))
    (f : CuspForm (Gamma0 N) 2) (x : ManinCusps) :
    cuspPeriodValue (cuspFormSlashSum N A hA f) x =
      ∑ i, cuspPeriodValue (rationalTranslate f (A i)) x := by
  let Q (i : ι) := (exists_normalizedPrimitive (rationalTranslate f (A i))).choose
  have hQ (i : ι) := (exists_normalizedPrimitive (rationalTranslate f (A i))).choose_spec
  have hD (z : ℍ) : HasDerivAt (fun w : ℂ ↦ ∑ i, Q i w)
      (twoPiI * cuspFormSlashSum N A hA f z) (z : ℂ) := by
    rw [cuspFormSlashSum_apply, Finset.mul_sum]
    exact HasDerivAt.fun_sum (fun i _ ↦ (hQ i).1 z)
  have hI : Tendsto (fun z : ℍ ↦ ∑ i, Q i (z : ℂ)) atImInfty (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ ↦ (hQ i).2)
  obtain ⟨p,rfl⟩ := maninCuspAt_surjective x
  obtain ⟨γ,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center (SL(2,ℤ))) p
  have ha := tendsto_smul_normalizedPrimitive_integral (cuspFormSlashSum N A hA f) γ hD hI
  have hb := tendsto_finsetSum Finset.univ (fun i _ ↦
    tendsto_smul_normalizedPrimitive_integral (rationalTranslate f (A i)) γ (hQ i).1 (hQ i).2)
  exact tendsto_nhds_unique ha hb

private theorem cuspPeriodValue_cuspFormHecke (N n : ℕ) [NeZero N] (hn : 0 < n) (hcop : Nat.Coprime N n)
    (f : CuspForm (Gamma0 N) 2) (x : ManinCusps) :
    cuspPeriodValue (cuspFormHecke N n hn hcop f) x =
      ∑ i, cuspPeriodValue f (unramifiedHeckeCusp n hn i x) := by
  unfold cuspFormHecke
  rw [cuspPeriodValue_cuspFormSlashSum]
  simp only [cuspPeriodValue_translate_hecke]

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
