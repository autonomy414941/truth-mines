/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Spherical.CofiniteParameter
public import TruthMines.Core.NumberTheory.Automorphic.Spherical.LocalParameterCriterion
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

/-- The raw double-coset sum has exactly the determinant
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

/-- The finite-order determinant twist does not change the hyperspecial fixed
submodule at a place where the character is unramified. -/
theorem finiteOrderDet_twist_hyperspecial_eq
    (ρ : AdelicGL n K →* (E →L[ℂ] E)) (η : CFT.Hecke K) (v : FinPlace K) (hη : η.Unramified v) :
    hilbertFixed ((twistHilbertAction ρ (heckeDetCharacter n η)).comp (placeGLEmbed n (.fin v)))
      (Hyperspecial n v) = hilbertFixed (ρ.comp (placeGLEmbed n (.fin v))) (Hyperspecial n v) := by
  let j := placeGLEmbed n (.fin v)
  exact hilbertFixed_twist_eq (ρ.comp j) ((heckeDetCharacter n η).comp j) (Hyperspecial n v)
    (unramifiedDetCharacter_trivial η v hη)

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

/-- If the original representation and the finite-order character are
unramified at v, the actual twisted representation has the predicted
parameter at that same place. No unitarity, irreducibility, completeness,
or prior existence of a parameter on the twist is required. -/
theorem IsAdelicSatakeParameter.detTwist
    {ρ : AdelicGL (n+1) K →* (E →L[ℂ] E)} (η : CFT.Hecke K) {v : FinPlace K}
    (hη : η.Unramified v) {a : SatakeParameter (n+1)} (ha : IsAdelicSatakeParameter ρ v a) :
    IsAdelicSatakeParameter (twistHilbertAction ρ (heckeDetCharacter (n+1) η)) v (a.twistHecke η v hη) := by
  let j := placeGLEmbed (n+1) (.fin v)
  let H := Hyperspecial (n+1) v
  let χ := heckeDetCharacter (n+1) η
  let σ := (twistHilbertAction ρ χ).comp j
  let W := hilbertFixed (ρ.comp j) H
  let W' := hilbertFixed σ H
  let u : ℂˣ := Units.mk0 (η.euler v : ℂ) (by exact_mod_cast η.euler_ne_zero.mpr hη)
  have heq : W' = W := finiteOrderDet_twist_hyperspecial_eq ρ η v hη
  let : Nontrivial W := ha.1
  have hn : Nontrivial W' := heq ▸ (inferInstance : Nontrivial W)
  apply (adelicSatake_iff_local _ v _).mpr
  refine ⟨hn,?_⟩
  let A := localHeckeAction v (underlyingRepresentation σ)
  have gen (h : AscendingWeight (n+1))
      (hz : parameterCharacter (a.twist u) (finitePlaceNormalizedSatake n v (cartanOperator v h)) =
        (η.component (.fin v) (GeneralLinearGroup.det (uniformizerDiagonal v h.val)) : ℂ) *
          parameterCharacter a (finitePlaceNormalizedSatake n v (cartanOperator v h))) :
      A (cartanOperator v h) =
        algebraMap ℂ (Module.End ℂ W') (parameterCharacter (a.twist u) (finitePlaceNormalizedSatake n v (cartanOperator v h))) := by
    let g := uniformizerDiagonal v h.val
    let F := sphericalCosetSupport_finite v g
    apply LinearMap.ext
    intro x
    let y : W := ⟨x.val, heq ▸ x.property⟩
    apply Subtype.ext
    have h₀ := congrArg Subtype.val (trueDoubleCoset_acts H g F (underlyingRepresentation σ) x)
    have h₁ := doubleCosetSum_twist (ρ.comp j) (χ.comp j) H
      (unramifiedDetCharacter_trivial η v hη) g F x.val
    calc
      _ = ∑ c ∈ F.toFinset, twistHilbertAction (ρ.comp j) (χ.comp j) (Quotient.out c) x.val := h₀
      _ = (χ (j g) : ℂ) • ∑ c ∈ F.toFinset, ρ (j (Quotient.out c)) y.val := h₁
      _ = ((η.component (.fin v) (GeneralLinearGroup.det g) : ℂ) *
          parameterCharacter a (finitePlaceNormalizedSatake n v (cartanOperator v h))) • x.val := by
        rw [ha.cosetSum g y, smul_smul]
        exact congrArg (fun z : ℂ => (z * parameterCharacter a
          (finitePlaceNormalizedSatake n v (cartanOperator v h))) • x.val) (heckeDetCharacter_placeGLEmbed η (.fin v) g)
      _ = _ := congrArg (fun z : ℂ => z • x.val) hz.symm
  apply localHeckeHom_ext_generators
  · apply gen
    rw [finitePlaceNormalizedSatake_central, ← elementaryLaurent_top, parameterCharacter_twist_elementary,
      localDet_eq_euler_pow η hη _ (n+1) (order_central_one v)]
    rfl
  · intro i
    apply gen
    rw [finitePlaceNormalizedSatake_minuscule, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      parameterCharacter_twist_elementary, localDet_eq_euler_pow η hη _ _ (order_jump v i)]
    exact mul_left_comm _ _ _

/-- The coefficient attached to a genuine unramified determinant-twisted
representation is the existing local character twist of its Satake parameter.
There is no hypothesis about a prescribed correspondence of labels. -/
theorem detTwist_adelicSatakeParameter_eq {ρ : AdelicGL (n+1) K →* (E →L[ℂ] E)}
    (η : CFT.Hecke K) (v : FinPlace K) (hη : η.Unramified v)
    {a b : SatakeParameter (n+1)} (ha : IsAdelicSatakeParameter ρ v a)
    (hb : IsAdelicSatakeParameter (twistHilbertAction ρ (heckeDetCharacter (n+1) η)) v b) :
    b = a.twistHecke η v hη := by
  let σ := twistHilbertAction ρ (heckeDetCharacter (n+1) η)
  exact ((adelicSatake_iff_local σ v b).mp hb).unique
    ((adelicSatake_iff_local σ v _).mp (ha.detTwist η hη))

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
  filter_upwards [η.eventually_unramified, eventually_existsUnique_adelicSatakeParameter ρ hc hu hρ]
    with v hv ha
  obtain ⟨a,ha,unique⟩ := ha.2
  exact ⟨hv,a,⟨ha,ha.detTwist η hv⟩,fun c h => unique c h.1⟩

end TruthMines.Core.NumberTheory.Automorphic.Spherical

