module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.ModularSymbols.WeightTwo
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.WeightTwoAdditiveTwist
import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.WeightTwoPrimitiveTransport
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The complex period symbol and rational additive central values

For every positive level, the primitive of a native weight-two cusp form,
normalized to vanish at infinity, gives a unique functional on the existing
integral modular symbols. It evaluates an oriented edge as the difference
of its endpoint periods. For the edge from infinity to a finite rational
cusp the value is the analytically continued additive twist at one. The
period map is complex-linear and injective.

The construction uses the exact cusp action and positive determinant
weight-two slash factor. A normalized primitive has a finite translated
limit in every rational cusp chart. At level matrices the resulting
additive error is constant in the endpoint and cancels on degree-zero
divisors. Simultaneous vanishing produces a weight-zero modular form,
which is constant by Mathlib.

For the integration pairing and its nondegeneracy, see Stein,
*Modular Forms: A Computational Approach*, Proposition 1.38 and Theorem
1.39, https://www.wstein.org/books/modform/modform/modular_symbols.html.
For additive central values, see Bettin–Drappeau,
*Limit laws for rational continued fractions and value distribution of
quantum modular forms*, §9.1, https://doi.org/10.1112/plms.12485.
This does not assert algebraic periods or a normalized p-adic interpolation.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Complex Filter Set UpperHalfPlane Matrix.SpecialLinearGroup Matrix.GeneralLinearGroup
open CongruenceSubgroup
open scoped MatrixGroups ModularForm Topology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.ComplexPeriodSymbols

open WeightTwoAdditiveTwist WeightTwoPrimitiveTransport

local notation "twoPiI" => (2 * (Real.pi : ℂ) * Complex.I)
local notation "PMod" => PSL(2, ℤ)

private theorem normalizedPrimitive_transport {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (f : CuspForm Γ 2) (g : SL(2,ℚ)) {P : ℂ → ℂ}
    (hP : ∀ z : ℍ, HasDerivAt P (twoPiI * f z) (z : ℂ)) :
    ∃ Q : ℂ → ℂ, ∃ c : ℂ,
      (∀ z : ℍ, P ((g.toGL.map (Rat.castHom ℝ)) • z : ℍ) = Q z + c) ∧
        Tendsto (fun z : ℍ ↦ Q (z : ℂ)) atImInfty (𝓝 0) := by
  obtain ⟨Q,hQ,hQlim⟩ := exists_normalizedPrimitive (rationalTranslate f g.toGL)
  have hg : (g.toGL.map (Rat.castHom ℝ)).det.val = 1 := by
    change ((Rat.castHom ℝ).mapMatrix (g : Matrix (Fin 2) (Fin 2) ℚ)).det = 1
    rw [← RingHom.map_det, Matrix.SpecialLinearGroup.det_coe, map_one]
  obtain ⟨c,hc⟩ := primitive_transport_constant _ (hg ▸ zero_lt_one) (f : ℍ → ℂ) P Q twoPiI hP hQ
  exact ⟨Q,c,hc,hQlim⟩

private theorem preimage_vertical_height (g : SL(2,ℝ)) (hc : g 1 0 ≠ 0) {t : ℝ} (ht : 0 < t) :
    ((g⁻¹).toGL • ofComplex ((((g 0 0 / g 1 0 : ℝ) : ℂ)) + Complex.I * (t : ℂ))).im =
      ((g 1 0)^2)⁻¹ * t⁻¹ := by
  let w : ℂ := ((g 0 0 / g 1 0 : ℝ) : ℂ) + Complex.I * (t : ℂ)
  have hw : w.im = t := by simp [w]
  have hwi : 0 < w.im := hw ▸ ht
  have hcoe : (ofComplex w : ℂ) = w :=
    congrArg UpperHalfPlane.coe (ofComplex_apply_of_im_pos hwi)
  have hi10 : (g⁻¹) 1 0 = -g 1 0 := by
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
    rfl
  have hi11 : (g⁻¹) 1 1 = g 0 0 := by
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
    rfl
  have hden : denom (g⁻¹).toGL (ofComplex w) =
      -((g 1 0 : ℝ) : ℂ) * (Complex.I * (t : ℂ)) := by
    change (((g⁻¹) 1 0 : ℝ) : ℂ) * (ofComplex w : ℂ) + (((g⁻¹) 1 1 : ℝ) : ℂ) = _
    rw [hi10,hi11,hcoe]
    simp only [w,Complex.ofReal_div,Complex.ofReal_neg]
    field_simp [Complex.ofReal_ne_zero.mpr hc]
    ring
  change ((g⁻¹).toGL • ofComplex w).im = _
  rw [UpperHalfPlane.im_smul_eq_div_normSq, show (g⁻¹).toGL.det.val = 1 from (g⁻¹).property,
    abs_one,one_mul,hden]
  have h' : (ofComplex w).im = t := by
    change (↑(ofComplex w) : ℂ).im = t
    rw [hcoe,hw]
  rw [h']
  simp only [Complex.normSq_mul,Complex.normSq_neg,Complex.normSq_ofReal,Complex.normSq_I,one_mul]
  field_simp [hc,ht.ne']

private theorem tendsto_preimage_vertical_atImInfty (g : SL(2,ℝ)) (hc : g 1 0 ≠ 0) :
    Tendsto (fun t : ℝ ↦ (g⁻¹).toGL •
      ofComplex ((((g 0 0 / g 1 0 : ℝ) : ℂ)) + Complex.I * (t : ℂ)))
      (𝓝[>] (0 : ℝ)) atImInfty := by
  rw [atImInfty,tendsto_comap_iff]
  have htop : Tendsto (fun t : ℝ ↦ ((g 1 0)^2)⁻¹ * t⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop (inv_pos.mpr (sq_pos_of_ne_zero hc))
  refine htop.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (preimage_vertical_height g hc ht).symm


/-- The normalized weight-two primitive has the rational central value as
its limit after changing to a determinant-one rational cusp chart. -/
theorem tendsto_smul_normalizedPrimitive_cusp {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (f : CuspForm Γ 2) (g : SL(2,ℚ)) {P : ℂ → ℂ}
    (hP : ∀ z : ℍ, HasDerivAt P (twoPiI * f z) (z : ℂ))
    (hPinf : Tendsto (fun z : ℍ ↦ P (z : ℂ)) atImInfty (𝓝 0)) :
    Tendsto (fun z : ℍ ↦ P ((g.toGL.map (Rat.castHom ℝ)) • z : ℍ)) atImInfty
      (𝓝 (if g 1 0 = 0 then 0 else
        (Γ.strictWidthInfty : ℂ) * additiveL f (g 0 0 / g 1 0) 1)) := by
  let G : SL(2,ℝ) := Matrix.SpecialLinearGroup.map (Rat.castHom ℝ) g
  have hG : G.toGL = g.toGL.map (Rat.castHom ℝ) := by
    apply Units.ext
    rfl
  by_cases hc : g 1 0 = 0
  · rw [ite_eq_left hc, ← hG]
    have hc' : G.toGL 1 0 = 0 := by
      change ((g 1 0 : ℚ) : ℝ) = 0
      simp [hc]
    exact hPinf.comp (tendsto_smul_atImInfty hc')
  rw [ite_eq_right hc, ← hG]
  obtain ⟨Q,c,hQ,hQlim⟩ := normalizedPrimitive_transport f g hP
  have hGc : G 1 0 ≠ 0 := by
    change ((g 1 0 : ℚ) : ℝ) ≠ 0
    exact_mod_cast hc
  have hpos : Tendsto (fun z : ℍ ↦ P (G.toGL • z : ℍ)) atImInfty (𝓝 c) := by
    simpa only [hG, hQ, zero_add] using
      (hQlim.add (tendsto_const_nhds (x := c)))
  let r : ℚ := g 0 0 / g 1 0
  have hr : (((G 0 0 / G 1 0 : ℝ)) : ℂ) = (r : ℂ) := by
    change ((((g 0 0 : ℚ) : ℝ) / ((g 1 0 : ℚ) : ℝ) : ℝ) : ℂ) = (r : ℂ)
    simp [r]
  have hpre := tendsto_preimage_vertical_atImInfty G hGc
  rw [hr] at hpre
  have hlim : Tendsto (fun t : ℝ ↦ P ((r : ℂ) + Complex.I * (t : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 c) := by
    refine (hpos.comp hpre).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    change P (G.toGL • ((G⁻¹).toGL • ofComplex ((r : ℂ) + Complex.I * (t : ℂ))) : ℍ) = _
    have hx : (G⁻¹).toGL = (G.toGL)⁻¹ := map_inv Matrix.SpecialLinearGroup.toGL G
    rw [hx, smul_inv_smul]
    have ht' : 0 < ((r : ℂ) + Complex.I * (t : ℂ)).im := by
      simpa using (show 0 < t from ht)
    rw [congrArg UpperHalfPlane.coe (ofComplex_apply_of_im_pos ht')]
  have he := tendsto_nhds_unique hlim (tendsto_normalizedPrimitive_at_rational f r hP hPinf)
  simpa only [he, r] using hpos


/-- The endpoint period, normalized to be zero at infinity. -/
noncomputable def cuspPeriodValue {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (f : CuspForm Γ 2) (x : ManinCusps) : ℂ :=
  (rationalCuspEquiv.symm x).elim 0
    (fun r ↦ (Γ.strictWidthInfty : ℂ) * additiveL f r 1)

@[simp] theorem cuspPeriodValue_infty {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (f : CuspForm Γ 2) : cuspPeriodValue f (maninCuspAt 1) = 0 := by
  simp only [cuspPeriodValue, ← rationalCuspEquiv_infty, Equiv.symm_apply_apply, OnePoint.elim_infty]

@[simp] theorem cuspPeriodValue_rational {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (f : CuspForm Γ 2) (r : ℚ) :
    cuspPeriodValue f (rationalManinCusp r) = (Γ.strictWidthInfty : ℂ) * additiveL f r 1 := by
  simp [cuspPeriodValue, rationalManinCusp]

theorem tendsto_smul_normalizedPrimitive_integral {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (f : CuspForm Γ 2) (g : SL(2,ℤ)) {P : ℂ → ℂ}
    (hP : ∀ z : ℍ, HasDerivAt P (twoPiI * f z) (z : ℂ))
    (hPinf : Tendsto (fun z : ℍ ↦ P (z : ℂ)) atImInfty (𝓝 0)) :
    Tendsto (fun z : ℍ ↦ P (mapGL ℝ g • z : ℍ)) atImInfty
      (𝓝 (cuspPeriodValue f (maninCuspAt (projectiveModularQuotient g)))) := by
  let gq : SL(2,ℚ) := Matrix.SpecialLinearGroup.map (Int.castRingHom ℚ) g
  have hgr : gq.toGL.map (Rat.castHom ℝ) = mapGL ℝ g := by
    apply Units.ext
    ext i j
    change (((g i j : ℤ) : ℚ) : ℝ) = (g i j : ℝ)
    norm_cast
  have hc : maninCuspAt (projectiveModularQuotient g) =
      rationalCuspEquiv (gq.toGL • (OnePoint.infty : OnePoint ℚ)) := by
    apply Subtype.ext
    rw [maninCuspAt_integral_val, rationalCuspEquiv_val, ← Rat.coe_castHom,
      OnePoint.map_smul, OnePoint.map_infty, hgr]
  have ht := tendsto_smul_normalizedPrimitive_cusp f gq hP hPinf
  rw [hgr] at ht
  rw [hc, OnePoint.smul_infty_eq_ite]
  by_cases h : gq 1 0 = 0
  · simpa only [show gq.toGL 1 0 = gq 1 0 from rfl, ite_eq_left h, rationalCuspEquiv_infty,
      cuspPeriodValue_infty] using ht
  · have he := cuspPeriodValue_rational f (gq 0 0 / gq 1 0)
    unfold rationalManinCusp at he
    rw [show gq.toGL 1 0 = gq 1 0 from rfl, show gq.toGL 0 0 = gq 0 0 from rfl, ite_eq_right h, he]
    simpa only [ite_eq_right h] using ht

private theorem normalizedPrimitive_gamma0_shift (N : ℕ) [NeZero N]
    (f : CuspForm (Gamma0 N) 2) {P : ℂ → ℂ}
    (hP : ∀ z : ℍ, HasDerivAt P (twoPiI * f z) (z : ℂ))
    (hPi : Tendsto (fun z : ℍ ↦ P (z : ℂ)) atImInfty (𝓝 0))
    (γ : SL(2,ℤ)) (hγ : γ ∈ Gamma0 N) :
    ∀ z : ℍ, P (mapGL ℝ γ • z : ℍ) =
      P z + cuspPeriodValue f (maninCuspAt (projectiveModularQuotient γ)) := by
  let M : GL (Fin 2) ℝ := mapGL ℝ γ
  have hM : M.det.val = 1 := congrArg Units.val (Matrix.SpecialLinearGroup.det_mapGL γ)
  have hMin : M ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) := ⟨γ,hγ,rfl⟩
  have hslash : (f : ℍ → ℂ) ∣[(2 : ℤ)] M = f := SlashInvariantFormClass.slash_action_eq f _ hMin
  obtain ⟨c, hc⟩ := primitive_transport_constant M (hM ▸ zero_lt_one) f P P twoPiI hP (by simpa only [hslash] using hP)
  have hleft := tendsto_smul_normalizedPrimitive_integral f γ hP hPi
  have hright : Tendsto (fun z : ℍ ↦ P (M • z : ℍ)) atImInfty (𝓝 c) := by
    simpa only [hc,zero_add] using (hPi.add (tendsto_const_nhds (x := c)))
  have he : cuspPeriodValue f (maninCuspAt (projectiveModularQuotient γ)) = c :=
    tendsto_nhds_unique hleft hright
  intro z
  rw [he]
  exact hc z

/-- The error under a level translation is the period of the translate of infinity. -/
theorem cuspPeriodValue_gamma0 (N : ℕ) [NeZero N] (f : CuspForm (Gamma0 N) 2)
    (a : Gamma0Projective N) (x : PMod) :
    cuspPeriodValue f (maninCuspAt (a.val * x)) - cuspPeriodValue f (maninCuspAt a.val) =
      cuspPeriodValue f (maninCuspAt x) := by
  obtain ⟨γ, hγ, hγa⟩ := Subgroup.mem_map.mp a.property
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center (SL(2,ℤ))) x
  obtain ⟨P, hP, hPi⟩ := exists_normalizedPrimitive f
  have hc := normalizedPrimitive_gamma0_shift N f hP hPi γ hγ
  have hleft := tendsto_smul_normalizedPrimitive_integral f (γ*g) hP hPi
  have hright := (tendsto_smul_normalizedPrimitive_integral f g hP hPi).add
    (tendsto_const_nhds (x := cuspPeriodValue f (maninCuspAt (projectiveModularQuotient γ))))
  have hcalc := tendsto_nhds_unique hleft (hright.congr (fun z : ℍ ↦ by
    simp only [map_mul, mul_smul]
    exact (hc (mapGL ℝ g • z)).symm))
  rw [← hγa, ← map_mul, hcalc]
  abel

/-- The weight-two complex period symbol on the existing integral
coinvariants, oriented from the first cusp to the second. -/
noncomputable def complexPeriodSymbol (N : ℕ) [NeZero N] (f : CuspForm (Gamma0 N) 2) :
    WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] ℂ :=
  weightTwoSymbolFromPotential (Gamma0Projective N) (cuspPeriodValue f)
    (cuspPeriodValue_infty f) (cuspPeriodValue_gamma0 N f)

theorem complexPeriodSymbol_edge (N : ℕ) [NeZero N] (f : CuspForm (Gamma0 N) 2)
    (x y : ManinCusps) :
    complexPeriodSymbol N f (weightTwoCuspEdge N x y) =
      cuspPeriodValue f y - cuspPeriodValue f x := by
  rw [weightTwoCuspEdge_eq_mk,map_sub,map_sub]
  exact congrArg₂ (· - ·) (weightTwoSymbolFromPotential_mk _ _ _ _ _)
    (weightTwoSymbolFromPotential_mk _ _ _ _ _)

theorem complexPeriodSymbol_eq_additiveL (N : ℕ) [NeZero N] (f : CuspForm (Gamma0 N) 2) (r : ℚ) :
    complexPeriodSymbol N f (weightTwoCuspEdge N (maninCuspAt 1) (rationalManinCusp r)) =
      additiveL f r 1 := by
  simp [complexPeriodSymbol_edge]

/-- The central values of all rational additive twists determine a weight-two
cusp form: simultaneous vanishing forces the form to be zero. -/
theorem eq_zero_of_all_additiveL_one_eq_zero (N : ℕ) [NeZero N]
    (f : CuspForm (Gamma0 N) 2) (hf : ∀ r : ℚ, additiveL f r 1 = 0) : f = 0 := by
  obtain ⟨P, hP, hPi⟩ := exists_normalizedPrimitive f
  have hv (x : ManinCusps) : cuspPeriodValue f x = 0 := by
    obtain ⟨r,rfl⟩ := rationalCuspEquiv.surjective x
    cases r with
    | infty => simp
    | coe r =>
      change cuspPeriodValue f (rationalManinCusp r) = _
      simp [hf r]
  have hshift (γ : SL(2,ℤ)) (hγ : γ ∈ Gamma0 N) (z : ℍ) :
      P (mapGL ℝ γ • z : ℍ) = P z := by
    simpa only [hv,add_zero] using normalizedPrimitive_gamma0_shift N f hP hPi γ hγ z
  have hslash (γ : SL(2,ℤ)) :
      ((fun z : ℍ ↦ P (z : ℂ)) ∣[(0 : ℤ)] mapGL ℝ γ) =
        fun z : ℍ ↦ P (mapGL ℝ γ • z : ℍ) := by
    funext z
    simp [ModularForm.slash_apply, UpperHalfPlane.σ]
  let m : ModularForm (Gamma0 N) 0 := {
    toFun := fun z : ℍ ↦ P (z : ℂ)
    slash_action_eq' := by
      intro g hg
      obtain ⟨γ, hγ, rfl⟩ := hg
      change (fun z : ℍ ↦ P (z : ℂ)) ∣[(0 : ℤ)] mapGL ℝ γ = _
      rw [hslash]
      exact funext (hshift γ hγ)
    holo' := by
      rw [UpperHalfPlane.mdifferentiable_iff]
      have hd : DifferentiableOn ℂ P {z : ℂ | 0 < z.im} :=
        fun z hz ↦ (hP ⟨z,hz⟩).differentiableAt.differentiableWithinAt
      refine hd.congr ?_
      intro z hz
      simp [ofComplex_apply_of_im_pos hz]
    bdd_at_cusps' := by
      intro c hc
      have hSL : IsCusp c 𝒮ℒ :=
        (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z
          (Gamma0 N : Subgroup (GL (Fin 2) ℝ))).mp hc
      obtain ⟨γ,hγ⟩ := isCusp_SL2Z_iff'.mp hSL
      apply (OnePoint.isBoundedAt_iff_exists_SL2Z hSL).2
      refine ⟨γ,hγ.symm,?_⟩
      change IsBoundedAtImInfty ((fun z : ℍ ↦ P (z : ℂ)) ∣[(0 : ℤ)] mapGL ℝ γ)
      rw [hslash]
      apply UpperHalfPlane.IsZeroAtImInfty.isBoundedAtImInfty
      change Tendsto (fun z : ℍ ↦ P (mapGL ℝ γ • z : ℍ)) atImInfty (𝓝 0)
      simpa only [hv] using tendsto_smul_normalizedPrimitive_integral f γ hP hPi
  }
  obtain ⟨C,hC⟩ := ModularForm.eq_const_of_weight_zero m
  have hτ : twoPiI ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  apply CuspForm.ext
  intro z
  change f z = 0
  have he : P =ᶠ[𝓝 (z : ℂ)] (fun _ ↦ C) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with x hx
    exact congrFun hC (⟨x,hx⟩ : ℍ)
  have hd : HasDerivAt P 0 (z : ℂ) :=
    (hasDerivAt_const (z : ℂ) C).congr_of_eventuallyEq he
  exact (mul_eq_zero.mp ((hP z).unique hd)).resolve_left hτ

theorem cuspPeriodValue_add (N : ℕ) [NeZero N] (f g : CuspForm (Gamma0 N) 2) (x : ManinCusps) :
    cuspPeriodValue (f + g) x = cuspPeriodValue f x + cuspPeriodValue g x := by
  obtain ⟨a,rfl⟩ := maninCuspAt_surjective x
  obtain ⟨γ,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center (SL(2,ℤ))) a
  obtain ⟨P,hP,hPi⟩ := exists_normalizedPrimitive f
  obtain ⟨Q,hQ,hQi⟩ := exists_normalizedPrimitive g
  have hD (z : ℍ) : HasDerivAt (fun w : ℂ ↦ P w + Q w) (twoPiI * (f+g) z) (z : ℂ) := by
    have he : twoPiI * (f + g) z = twoPiI * f z + twoPiI * g z := by simp [mul_add]
    rw [he]
    exact (hP z).add (hQ z)
  have hI : Tendsto (fun z : ℍ ↦ P (z : ℂ) + Q (z : ℂ)) atImInfty (𝓝 0) := by
    simpa only [add_zero] using hPi.add hQi
  exact tendsto_nhds_unique (tendsto_smul_normalizedPrimitive_integral (f+g) γ hD hI)
    ((tendsto_smul_normalizedPrimitive_integral f γ hP hPi).add
      (tendsto_smul_normalizedPrimitive_integral g γ hQ hQi))

theorem cuspPeriodValue_smul (N : ℕ) [NeZero N] (b : ℂ) (f : CuspForm (Gamma0 N) 2) (x : ManinCusps) :
    cuspPeriodValue (b • f) x = b * cuspPeriodValue f x := by
  obtain ⟨a,rfl⟩ := maninCuspAt_surjective x
  obtain ⟨γ,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center (SL(2,ℤ))) a
  obtain ⟨P,hP,hPi⟩ := exists_normalizedPrimitive f
  have hD (z : ℍ) : HasDerivAt (fun w : ℂ ↦ b * P w) (twoPiI * (b • f) z) (z : ℂ) := by
    simpa [mul_left_comm] using (hP z).const_mul b
  have hI : Tendsto (fun z : ℍ ↦ b * P (z : ℂ)) atImInfty (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := b)).mul hPi
  exact tendsto_nhds_unique (tendsto_smul_normalizedPrimitive_integral (b • f) γ hD hI)
    ((tendsto_const_nhds (x := b)).mul (tendsto_smul_normalizedPrimitive_integral f γ hP hPi))

/-- The complex-linear period map to functionals on the integral modular symbols. -/
noncomputable def complexPeriodMap (N : ℕ) [NeZero N] :
    CuspForm (Gamma0 N) 2 →ₗ[ℂ] (WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] ℂ) where
  toFun := complexPeriodSymbol N
  map_add' f g := by
    apply weightTwoCuspEdges_ext N
    intro x y
    simp only [LinearMap.add_apply, complexPeriodSymbol_edge, cuspPeriodValue_add]
    abel
  map_smul' a f := by
    apply weightTwoCuspEdges_ext N
    intro x y
    simp only [RingHom.id_apply, LinearMap.smul_apply, complexPeriodSymbol_edge,
      cuspPeriodValue_smul, smul_eq_mul]
    ring

/-- The periods on degree-zero cusp divisors recover the given cusp form. -/
theorem complexPeriodMap_injective (N : ℕ) [NeZero N] : Function.Injective (complexPeriodMap N) := by
  intro f g hfg
  have h : complexPeriodMap N (f - g) = 0 := by rw [map_sub, hfg, sub_self]
  apply sub_eq_zero.mp
  apply eq_zero_of_all_additiveL_one_eq_zero N
  intro r
  have hr := LinearMap.congr_fun h
    (weightTwoCuspEdge N (maninCuspAt 1) (rationalManinCusp r))
  change complexPeriodSymbol N (f - g)
    (weightTwoCuspEdge N (maninCuspAt 1) (rationalManinCusp r)) = 0 at hr
  rwa [complexPeriodSymbol_eq_additiveL] at hr

/-- The radial central values determine a unique integral-symbol functional. -/
theorem existsUnique_complexPeriodSymbol (N : ℕ) [NeZero N] (f : CuspForm (Gamma0 N) 2) :
    ∃! Φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] ℂ,
      ∀ r : ℚ, Φ (weightTwoCuspEdge N (maninCuspAt 1) (rationalManinCusp r)) = additiveL f r 1 := by
  refine ⟨complexPeriodSymbol N f, complexPeriodSymbol_eq_additiveL N f, ?_⟩
  intro F hF
  have he (x : ManinCusps) : F (weightTwoCuspEdge N (maninCuspAt 1) x) =
      complexPeriodSymbol N f (weightTwoCuspEdge N (maninCuspAt 1) x) := by
    obtain ⟨r,rfl⟩ := rationalCuspEquiv.surjective x
    cases r with
    | infty => simp [weightTwoCuspEdge_eq_mk]
    | coe r =>
      change F (weightTwoCuspEdge N (maninCuspAt 1) (rationalManinCusp r)) =
        complexPeriodSymbol N f (weightTwoCuspEdge N (maninCuspAt 1) (rationalManinCusp r))
      rw [hF, complexPeriodSymbol_eq_additiveL]
  apply weightTwoCuspEdges_ext N
  intro x y
  have hf : weightTwoCuspEdge N x y = weightTwoCuspEdge N (maninCuspAt 1) y -
      weightTwoCuspEdge N (maninCuspAt 1) x := by
    simp only [weightTwoCuspEdge_eq_mk, map_sub]
    abel
  simp only [hf, map_sub, he]

end TruthMines.Core.NumberTheory.EllipticArithmetic.ComplexPeriodSymbols
