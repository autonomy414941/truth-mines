/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Spherical.CofiniteParameter
public import TruthMines.Core.NumberTheory.Automorphic.Global.HeckeDeterminantTwist
public import TruthMines.Core.NumberTheory.Automorphic.BaseChange
public import TruthMines.Core.NumberTheory.Arith.CFT.HeckeExt

/-! Finite-order determinant twisting acts on actual hyperspecial Hecke operators.
This module uses the existing adelic determinant character and `SatakeParameter.twistHecke`. -/

@[expose] public noncomputable section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Spherical

open CompactOpenHecke Global TruthMines.Core.NumberTheory.Arith
open Filter Matrix
open scoped BigOperators

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Twist the continuous-linear operators themselves. -/
def twistHilbertAction (ρ : G →* (E →L[ℂ] E)) (χ : G →* ℂˣ) :
    G →* (E →L[ℂ] E) where
  toFun g := (χ g : ℂ) • ρ g
  map_one' := by simp
  map_mul' g h := by
    ext x
    simp [map_mul, smul_smul, mul_comm]

theorem span_orbit_twistHilbertAction (ρ : G →* (E →L[ℂ] E)) (χ : G →* ℂˣ) (x : E) :
    Submodule.span ℂ (Set.range fun g => twistHilbertAction ρ χ g x) =
      Submodule.span ℂ (Set.range fun g => ρ g x) := by
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨g,rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self g))
  · rintro _ ⟨g,rfl⟩
    have h := Submodule.smul_mem
      (Submodule.span ℂ (Set.range fun g => twistHilbertAction ρ χ g x))
      ((χ g : ℂ)⁻¹) (Submodule.subset_span (Set.mem_range_self g))
    change (χ g : ℂ)⁻¹ • ((χ g : ℂ) • ρ g x) ∈ _ at h
    simpa [smul_smul] using h

theorem continuous_twistHilbertAction [TopologicalSpace G]
    (ρ : G →* (E →L[ℂ] E)) (χ : G →* ℂˣ)
    (hρ : ∀ x, Continuous fun g => ρ g x) (hχ : Continuous fun g => (χ g : ℂ)) (x : E) :
    Continuous fun g => twistHilbertAction ρ χ g x :=
  hχ.smul (hρ x)

private theorem character_on_coset_support (χ : G →* ℂˣ) (H : Subgroup G)
    (hχ : ∀ u : H, χ u = 1) (g : G) (c : G ⧸ H) (hc : c ∈ doubleCosetSupport H g) :
    χ (Quotient.out c) = χ g := by
  obtain ⟨a,ha,he⟩ := hc
  obtain ⟨u,hu,v,hv,hauv⟩ := DoubleCoset.mem_doubleCoset.mp ha
  have hq : QuotientGroup.mk (s := H) a = QuotientGroup.mk (Quotient.out c) :=
    he.trans (Quotient.out_eq c).symm
  have hmem : a⁻¹ * Quotient.out c ∈ H := QuotientGroup.eq.mp hq
  calc
    χ (Quotient.out c) = χ (a * (a⁻¹ * Quotient.out c)) := by simp
    _ = χ a := by rw [map_mul, hχ ⟨_,hmem⟩, mul_one]
    _ = χ g := by rw [hauv, map_mul, map_mul, hχ ⟨_,hu⟩, hχ ⟨_,hv⟩, one_mul, mul_one]

/-- At a place unramified for the twisting character, the fixed subspaces
are literally the same submodule, not merely equidimensional. -/
theorem hilbertFixed_twist_eq (ρ : G →* (E →L[ℂ] E)) (χ : G →* ℂˣ) (H : Subgroup G)
    (hχ : ∀ h : H, χ h = 1) : hilbertFixed (twistHilbertAction ρ χ) H = hilbertFixed ρ H := by
  ext x
  change (∀ h : H, (χ h.val : ℂ) • ρ h.val x = x) ↔ (∀ h : H, ρ h.val x = x)
  simp only [hχ, Units.val_one, one_smul]

/-- The genuine normalized double-coset operator has exactly the determinant
character of its double coset as twisting multiplier. -/
theorem doubleCosetSum_twist (ρ : G →* (E →L[ℂ] E)) (χ : G →* ℂˣ)
    (H : Subgroup G) (hχ : ∀ h : H, χ h = 1) (g : G)
    (hF : (doubleCosetSupport H g).Finite) (x : E) :
    (∑ c ∈ hF.toFinset, twistHilbertAction ρ χ (Quotient.out c) x) =
      (χ g : ℂ) • ∑ c ∈ hF.toFinset, ρ (Quotient.out c) x := by
  classical
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro c hc
  change (χ (Quotient.out c) : ℂ) • ρ (Quotient.out c) x = _
  rw [character_on_coset_support χ H hχ g c (by simpa using hc)]

/-- Unramified twisting scales the signed elementary Euler coefficient
of degree r by the r-th power of the same local root of unity. -/
theorem minusculeEulerCoefficient_twist {n : ℕ} (α : Fin n → ℂˣ) (u : ℂˣ) (r : ℕ) :
    minusculeEulerCoefficient (fun i => u * α i) r =
      (u : ℂ)^r * minusculeEulerCoefficient α r := by
  classical
  rw [minusculeEulerCoefficient_eq_sum, minusculeEulerCoefficient_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I hI
  rw [show (∏ i ∈ I, (u * α i : ℂˣ).val) =
    (∏ _ ∈ I, (u : ℂ)) * ∏ i ∈ I, (α i : ℂ) by simp only [Units.val_mul, Finset.prod_mul_distrib]]
  rw [Finset.prod_const, Finset.mem_powersetCard.mp hI |>.2]

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

private theorem unramifiedDetCharacter_trivial (η : CFT.Hecke K) (v : FinPlace K)
    (hη : η.Unramified v) (h : Hyperspecial n v) :
    heckeDetCharacter n η (placeGLEmbed n (.fin v) h.val) = 1 := by
  apply Units.ext
  rw [heckeDetCharacter_placeGLEmbed]
  have hz := GodementJacquet.determinant_order_eq_zero_of_integral v h.val h.property
  have hold := (CFT.Hecke.unramified_iff.mp hη) _ hz
  simp [hold]

/-- Signed Euler parameters change under the genuine determinant character by
its local value on the uniformizer, already embodied by the native twist API. -/
theorem finiteOrderDet_twist_hyperspecial_eq
    (ρ : AdelicGL n K →* (E →L[ℂ] E)) (η : CFT.Hecke K) (v : FinPlace K) (hη : η.Unramified v) :
    hilbertFixed ((twistHilbertAction ρ (heckeDetCharacter n η)).comp (placeGLEmbed n (.fin v)))
      (Hyperspecial n v) = hilbertFixed (ρ.comp (placeGLEmbed n (.fin v))) (Hyperspecial n v) := by
  let j := placeGLEmbed n (.fin v)
  exact hilbertFixed_twist_eq (ρ.comp j) ((heckeDetCharacter n η).comp j) (Hyperspecial n v)
    (unramifiedDetCharacter_trivial η v hη)

/-- Reading a native spherical character on the operator itself is the same
as reading the finite right-coset sum, on every actual fixed test vector. -/
theorem IsAdelicSatakeParameter.cosetSum
    {ρ : AdelicGL (n+1) K →* (E →L[ℂ] E)}
    {v : FinPlace K} {a : SatakeParameter (n+1)} (ha : IsAdelicSatakeParameter ρ v a)
    (g : FinitePlaceGL (n+1) v)
    (x : hilbertFixed (ρ.comp (placeGLEmbed (n+1) (.fin v))) (Hyperspecial (n+1) v)) :
    (∑ c ∈ (sphericalCosetSupport_finite v g).toFinset,
      ρ (placeGLEmbed (n+1) (.fin v) (Quotient.out c)) x.val) =
      parameterCharacter a (finitePlaceNormalizedSatake n v
        (trueDoubleCoset ℂ (Hyperspecial (n+1) v) g (sphericalCosetSupport_finite v g))) • x.val := by
  classical
  let j := placeGLEmbed (n+1) (.fin v)
  let H := Hyperspecial (n+1) v
  let F := sphericalCosetSupport_finite v g
  let t := trueDoubleCoset ℂ H g F
  have h := DFunLike.congr_fun (ha.2 t) x
  change fixedAction H (underlyingRepresentation (ρ.comp j)) t x =
    (parameterCharacter a (finitePlaceNormalizedSatake n v t)) • x at h
  rw [show fixedAction H (underlyingRepresentation (ρ.comp j)) t x =
    doubleCosetOperator H g F (underlyingRepresentation (ρ.comp j)) x from
      trueDoubleCoset_acts H g F _ x] at h
  exact congrArg Subtype.val h


/-- The character of every true double-coset operator changes by the
determinant character of that coset. This holds on the entire fixed spaces,
not just on an assumed one-dimensional local model. -/
theorem detTwist_doubleCoset_character {ρ : AdelicGL (n+1) K →* (E →L[ℂ] E)}
    (η : CFT.Hecke K) (v : FinPlace K) (hη : η.Unramified v)
    {a b : SatakeParameter (n+1)} (ha : IsAdelicSatakeParameter ρ v a)
    (hb : IsAdelicSatakeParameter (twistHilbertAction ρ (heckeDetCharacter (n+1) η)) v b)
    (g : FinitePlaceGL (n+1) v) :
    let t := trueDoubleCoset ℂ (Hyperspecial (n+1) v) g (sphericalCosetSupport_finite v g)
    parameterCharacter b (finitePlaceNormalizedSatake n v t) =
      (η.component (.fin v) (GeneralLinearGroup.det g) : ℂ) *
        parameterCharacter a (finitePlaceNormalizedSatake n v t) := by
  classical
  dsimp only
  let j := placeGLEmbed (n+1) (.fin v)
  let H := Hyperspecial (n+1) v
  let χ := heckeDetCharacter (n+1) η
  let W := hilbertFixed (ρ.comp j) H
  let W' := hilbertFixed ((twistHilbertAction ρ χ).comp j) H
  let F := sphericalCosetSupport_finite v g
  let t := trueDoubleCoset ℂ H g F
  let f := finitePlaceNormalizedSatake n v t
  let : Nontrivial W := ha.1
  obtain ⟨x,hx⟩ := exists_ne (0 : W)
  have hx' : x.val ≠ 0 := fun h => hx (Subtype.ext h)
  have hW : W' = W := finiteOrderDet_twist_hyperspecial_eq ρ η v hη
  let x' : W' := ⟨x.val, hW.symm ▸ x.property⟩
  apply smul_left_injective ℂ hx'
  have h₁ := hb.cosetSum g x'
  have h₂ := ha.cosetSum g x
  have h₃ := doubleCosetSum_twist (ρ.comp j) (χ.comp j) H
    (unramifiedDetCharacter_trivial η v hη) g F x.val
  calc
    parameterCharacter b f • x.val =
        ∑ c ∈ F.toFinset, twistHilbertAction (ρ.comp j) (χ.comp j) (Quotient.out c) x.val := h₁.symm
    _ = (χ (j g) : ℂ) • ∑ c ∈ F.toFinset, ρ (j (Quotient.out c)) x.val := h₃
    _ = ((η.component (.fin v) (GeneralLinearGroup.det g) : ℂ) * parameterCharacter a f) • x.val := by
      rw [h₂, smul_smul]
      exact congrArg (fun z : ℂ => (z * parameterCharacter a f) • x.val)
        (heckeDetCharacter_placeGLEmbed η (.fin v) g)


theorem twist_ofInducingValues {n : ℕ} (u : ℂˣ) (α : Fin n → ℂˣ) :
    (SatakeParameter.ofInducingValues α).twist u =
      SatakeParameter.ofInducingValues (fun i => u * α i) := by
  apply Subtype.ext
  simp [SatakeParameter.twist, SatakeParameter.ofInducingValues, SatakeParameter.eigenvalues,
    List.map_ofFn, Function.comp_def]

theorem parameterCharacter_twist_elementary {n : ℕ} (u : ℂˣ) (a : SatakeParameter (n+1)) (r : ℕ) :
    parameterCharacter (a.twist u) (elementaryLaurent (n+1) r) =
      (u : ℂ)^r * parameterCharacter a (elementaryLaurent (n+1) r) := by
  obtain ⟨α,rfl⟩ := exists_inducing_values (n+1) a
  rw [twist_ofInducingValues, parameterCharacter_ofInducingValues, parameterCharacter_ofInducingValues,
    evaluateSymmetricLaurent_elementary, evaluateSymmetricLaurent_elementary,
    minusculeEulerCoefficient_twist]


private theorem order_jump (v : FinPlace K) (i : Fin n) :
    v.ord (GeneralLinearGroup.det (uniformizerDiagonal v (jumpCartanWeight i).val)) =
      (n-i.val : ℕ) := by
  rw [uniformizerDiagonal_det_order, jumpCartanWeight_eq_tail]
  change (∑ j : Fin (n+1), if (n+1)-(n-i.val) ≤ j.val then (1 : ℤ) else 0) = _
  rw [← Finset.sum_filter]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one,
    minusculeTail_card (n := n+1) (r := n-i.val) (by omega)]

private theorem order_central_one (v : FinPlace K) :
    v.ord (GeneralLinearGroup.det (uniformizerDiagonal v (constantCartanWeight (n+1) 1).val)) =
      (n+1 : ℕ) := by
  rw [uniformizerDiagonal_det_order]
  simp [constantCartanWeight]

private theorem localDet_eq_euler_pow (η : CFT.Hecke K) {v : FinPlace K} (hη : η.Unramified v)
    (g : FinitePlaceGL (n+1) v) (r : ℕ) (hg : v.ord (GeneralLinearGroup.det g) = r) :
    (η.component (.fin v) (GeneralLinearGroup.det g) : ℂ) = (η.euler v : ℂ)^r := by
  rw [hη.component_eq, hg, zpow_natCast]
  push_cast
  rfl

/-- The coefficient attached to a genuine unramified determinant-twisted
representation is the existing local character twist of its Satake parameter.
There is no hypothesis about a prescribed correspondence of labels. -/
theorem detTwist_adelicSatakeParameter_eq {ρ : AdelicGL (n+1) K →* (E →L[ℂ] E)}
    (η : CFT.Hecke K) (v : FinPlace K) (hη : η.Unramified v)
    {a b : SatakeParameter (n+1)} (ha : IsAdelicSatakeParameter ρ v a)
    (hb : IsAdelicSatakeParameter (twistHilbertAction ρ (heckeDetCharacter (n+1) η)) v b) :
    b = a.twistHecke η v hη := by
  let u : ℂˣ := Units.mk0 (η.euler v : ℂ) (by exact_mod_cast η.euler_ne_zero.mpr hη)
  change b = a.twist u
  apply (parameterCharacterEquiv n).injective
  apply symmetricLaurent_ext_esymm
  intro i
  change parameterCharacter b (elementaryLaurent (n+1) (i.val+1)) =
    parameterCharacter (a.twist u) (elementaryLaurent (n+1) (i.val+1))
  rw [parameterCharacter_twist_elementary]
  refine Fin.lastCases ?_ (fun j => ?_) i
  · let g := uniformizerDiagonal v (constantCartanWeight (n+1) 1).val
    have h := detTwist_doubleCoset_character η v hη ha hb g
    change parameterCharacter b (finitePlaceNormalizedSatake n v
      (cartanOperator v (constantCartanWeight (n+1) 1))) =
      (η.component (.fin v) (GeneralLinearGroup.det g) : ℂ) *
        parameterCharacter a (finitePlaceNormalizedSatake n v
          (cartanOperator v (constantCartanWeight (n+1) 1))) at h
    rw [finitePlaceNormalizedSatake_central, localDet_eq_euler_pow η hη g (n+1) (order_central_one v)] at h
    change parameterCharacter b (elementaryLaurent (n+1) (n+1)) = (η.euler v : ℂ)^(n+1) *
      parameterCharacter a (elementaryLaurent (n+1) (n+1))
    simpa only [elementaryLaurent_top] using h
  · let g := uniformizerDiagonal v (jumpCartanWeight j.rev).val
    have h := detTwist_doubleCoset_character η v hη ha hb g
    change parameterCharacter b (finitePlaceNormalizedSatake n v
      (cartanOperator v (jumpCartanWeight j.rev))) =
      (η.component (.fin v) (GeneralLinearGroup.det g) : ℂ) *
        parameterCharacter a (finitePlaceNormalizedSatake n v
          (cartanOperator v (jumpCartanWeight j.rev))) at h
    rw [finitePlaceNormalizedSatake_minuscule, map_smul, map_smul,
      localDet_eq_euler_pow η hη g _ (order_jump v j.rev)] at h
    have hj : n-j.rev.val = j.val+1 := by rw [Fin.val_rev]; omega
    rw [hj, smul_eq_mul, smul_eq_mul] at h
    change parameterCharacter b (elementaryLaurent (n+1) (j.val+1)) =
      (η.euler v : ℂ)^(j.val+1) * parameterCharacter a (elementaryLaurent (n+1) (j.val+1))
    apply mul_left_cancel₀ (satakeNormalizationUnit v j.rev).ne_zero
    simpa only [mul_left_comm (↑(satakeNormalizationUnit v j.rev) : ℂ)] using h


private theorem unitary_det_twist (ρ : AdelicGL n K →* (E →L[ℂ] E)) [CompleteSpace E]
    (η : CFT.Hecke K) (hu : ∀ g, (ρ g).adjoint = ρ g⁻¹) (g : AdelicGL n K) :
    ((twistHilbertAction ρ (heckeDetCharacter n η)) g).adjoint =
      (twistHilbertAction ρ (heckeDetCharacter n η)) g⁻¹ := by
  let χ := heckeDetCharacter n η
  change ContinuousLinearMap.adjoint ((χ g : ℂ) • ρ g) = (χ g⁻¹ : ℂ) • ρ g⁻¹
  rw [map_smulₛₗ, hu, map_inv χ g]
  congr 1
  rw [Units.val_inv_eq_inv_val]
  exact (Complex.inv_eq_conj (by
    change ‖(η (Idele.unitsEquiv.symm (GeneralLinearGroup.det g)) : ℂ)‖ = 1
    exact CFT.Hecke.norm_coe_apply η _)).symm

/-- At almost every finite place the unique actual Satake parameter of the
finite-order determinant-twisted representation is the native Hecke twist
of the original parameter. All three unramifiedness statements are conclusions. -/
theorem eventually_detTwist_adelicSatakeParameter [CompleteSpace E] [Nontrivial E]
    (ρ : AdelicGL (n+1) K →* (E →L[ℂ] E)) (η : CFT.Hecke K)
    (hc : ∀ x : E, Continuous fun g => ρ g x)
    (hu : ∀ g, (ρ g).adjoint = ρ g⁻¹)
    (hρ : ∀ x : E, x ≠ 0 →
      (Submodule.span ℂ (Set.range fun g : AdelicGL (n+1) K => ρ g x)).topologicalClosure = ⊤) :
    ∀ᶠ v : FinPlace K in Filter.cofinite, ∃ hη : η.Unramified v,
      ∃! a : SatakeParameter (n+1), IsAdelicSatakeParameter ρ v a ∧
        IsAdelicSatakeParameter (twistHilbertAction ρ (heckeDetCharacter (n+1) η)) v
          (a.twistHecke η v hη) := by
  let χ := heckeDetCharacter (n+1) η
  let ρ' := twistHilbertAction ρ χ
  have hc' (x : E) : Continuous fun g => ρ' g x :=
    continuous_twistHilbertAction ρ χ hc (continuous_detChar_val η) x
  have hirr' (x : E) (hx : x ≠ 0) :
      (Submodule.span ℂ (Set.range fun g : AdelicGL (n+1) K => ρ' g x)).topologicalClosure = ⊤ := by
    change (Submodule.span ℂ (Set.range fun g => twistHilbertAction ρ χ g x)).topologicalClosure = ⊤
    rw [span_orbit_twistHilbertAction, hρ _ hx]
  filter_upwards [η.eventually_unramified, eventually_existsUnique_adelicSatakeParameter ρ hc hu hρ,
    eventually_existsUnique_adelicSatakeParameter ρ' hc' (unitary_det_twist ρ η hu) hirr'] with v hv ha hb
  obtain ⟨a, ha, unique⟩ := ha.2
  obtain ⟨b, hb, _⟩ := hb.2
  have he := detTwist_adelicSatakeParameter_eq η v hv ha hb
  exact ⟨hv, a, ⟨ha, he ▸ hb⟩, fun c h => unique c h.1⟩


end TruthMines.Core.NumberTheory.Automorphic.Spherical

