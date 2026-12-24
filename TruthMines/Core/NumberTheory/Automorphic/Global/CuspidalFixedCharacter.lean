/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalAction

/-! # The fixed split-central realization is faithful and fills the same cusp space -/
@[expose] public noncomputable section
set_option autoImplicit false
open NumberField Matrix MeasureTheory Set Topology
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith
namespace TruthMines.Core.NumberTheory.Automorphic.Global
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

private theorem module_pattern (r : Pattern n) (u : r.grp (Adele K)) :
    determinantModulus n K u.val = 1 := by
  have hu : GeneralLinearGroup.det u.val = 1 := Units.ext ((r.fits u).det)
  simp [determinantModulus, hu]

variable (hn : 0 < n) (χ : Multiplicative ℝ →* Circle)

def centralScalar (g : AdelicGL n K) : ℂ :=
  χ (logDeterminantModule n K g)

private theorem centralScalar_mul (a b : AdelicGL n K) :
    centralScalar χ (a*b) = centralScalar χ a * centralScalar χ b := by
  simp [centralScalar]

private theorem centralScalar_of_normOne {a : AdelicGL n K} (ha : determinantModulus n K a = 1) :
    centralScalar χ a = 1 := by
  change (χ (Multiplicative.ofAdd (Real.log (determinantModulus n K a))) : ℂ) = 1
  rw [ha, Real.log_one]; simp

private theorem projection_mul_normalized {a : AdelicGL n K}
    (ha : determinantModulus n K a = 1) (g : AdelicGL n K) :
    (normOneProjection (K := K) hn (a*g)).val = a * (normOneProjection (K := K) hn g).val := by
  let b : normOneGL n K := ⟨a,ha⟩
  rw [map_mul, ← show b.val = a from rfl, normOneProjection_normOne]
  rfl

/-- Give the restriction of a genuine cusp form an arbitrary continuous
split-central character. All conjugate proper parabolic periods still vanish. -/
def extendCuspCharacter (hχ : Continuous fun t : ℝ => χ (Multiplicative.ofAdd t))
    (f : cuspidalFunctionSubmodule n K) : cuspidalFunctionSubmodule n K :=
  ⟨fun g => centralScalar χ g * f.val (normOneProjection (K := K) hn g).val, by
    constructor
    · exact (continuous_subtype_val.comp (hχ.comp ((continuous_determinantModulus n).log
        (fun g => (determinantModulus_pos g).ne')))).mul
        (f.property.continuous.comp (continuous_subtype_val.comp (continuous_normOneProjection hn)))
    · intro γ g
      change centralScalar χ (rationalGL n K γ * g) * f.val _ = centralScalar χ g * f.val _
      rw [centralScalar_mul, centralScalar_of_normOne χ (determinantModulus_rational n γ),
        one_mul, projection_mul_normalized hn (determinantModulus_rational n γ), f.property.left_invariant]
    · intro p hp γ g
      let c := rationalGL n K γ
      have hu (u : (Pattern.ofLT p).grp (Adele K)) : determinantModulus n K (c*u.val*c⁻¹) = 1 := by
        simp only [map_mul,map_inv,module_pattern,mul_one, c,determinantModulus_rational,inv_one]
      calc
        _ = ∫ u in PatternUnipotent.fundamentalDomain (Pattern.ofLT p) K,
          centralScalar χ g * f.val (c*u.val*c⁻¹*(normOneProjection (K := K) hn g).val)
            ∂(PatternUnipotent.adelicHaar (Pattern.ofLT p) K) := by
          apply setIntegral_congr_fun (PatternUnipotent.measurableSet_fundamentalDomain (Pattern.ofLT p) K)
          intro u _
          change centralScalar χ ((c*u.val*c⁻¹)*g) * f.val _ = _
          rw [centralScalar_mul, centralScalar_of_normOne χ (hu u), one_mul,
            projection_mul_normalized hn (hu u)]
        _ = 0 := by rw [integral_const_mul, f.property.parabolic_constantTerm_zero p hp γ, mul_zero]⟩

theorem extendCuspCharacter_on_normOne (hχ : Continuous fun t : ℝ => χ (Multiplicative.ofAdd t))
    (f : cuspidalFunctionSubmodule n K) (g : normOneGL n K) :
    (extendCuspCharacter hn χ hχ f).val g.val = f.val g.val := by
  change centralScalar χ g.val * f.val _ = _
  rw [centralScalar_of_normOne χ g.property, one_mul, normOneProjection_normOne]

theorem extendCuspCharacter_central (hχ : Continuous fun t : ℝ => χ (Multiplicative.ofAdd t))
    (f : cuspidalFunctionSubmodule n K) (g : AdelicGL n K) (t : ℝ) :
    (extendCuspCharacter hn χ hχ f).val (g * splitCenter (K := K) n t) =
      (χ (Multiplicative.ofAdd t) : ℂ) * (extendCuspCharacter hn χ hχ f).val g := by
  have hs : centralScalar χ (splitCenter (K := K) n t) = (χ (Multiplicative.ofAdd t) : ℂ) := by
    change (χ (Multiplicative.ofAdd (Real.log (determinantModulus n K (splitCenter (K := K) n t)))) : ℂ) = _
    rw [determinantModulus_splitCenter hn, Real.log_exp]
  change centralScalar χ (g * splitCenter (K := K) n t) * f.val _ = _ * (centralScalar χ g * f.val _)
  rw [centralScalar_mul,hs,map_mul,normOneProjection_splitCenter,mul_one]
  ring

variable (μ : Measure (normOneGL n K)) [μ.IsHaarMeasure]

/-- The fixed-character subspace of genuine globally defined functions. -/
def squareCuspWithCharacter : Submodule ℂ (squareIntegrableCusp μ) where
  carrier := {f | ∀ g t, f.val.val (g * splitCenter (K := K) n t) = (χ (Multiplicative.ofAdd t) : ℂ) * f.val.val g}
  zero_mem' := by intro g t; change 0 = _ * 0; simp
  add_mem' := by
    intro a b ha hb g t
    change a.val.val _ + b.val.val _ = _ * (a.val.val g + b.val.val g)
    rw [ha g t,hb g t,mul_add]
  smul_mem' := by
    intro s a ha g t
    change s * a.val.val _ = _ * (s * a.val.val g)
    rw [ha g t]; ring

/-- The fixed-character Petersson map into the actual quotient space. -/
def centralCuspToL2 : squareCuspWithCharacter χ μ →ₗ[ℂ] normOneL2 n μ :=
  (cuspToL2 μ).comp (squareCuspWithCharacter χ μ).subtype

include hn in
theorem centralCuspToL2_injective : Function.Injective (centralCuspToL2 χ μ) := by
  intro f h he
  exact Subtype.ext (cuspToL2_faithful_on_central_character μ hn _ f.val h.val f.property h.property he)

include hn in
/-- Independence of the central character of the image on the norm-one
quotient, at the function level before closure. Thus completing the
fixed-character image gives exactly the closed Petersson cusp subspace. -/
theorem centralCuspToL2_range_eq (hχ : Continuous fun t : ℝ => χ (Multiplicative.ofAdd t)) :
    LinearMap.range (centralCuspToL2 χ μ) = LinearMap.range (cuspToL2 μ) := by
  apply le_antisymm
  · rintro _ ⟨f,rfl⟩
    exact ⟨f.val,rfl⟩
  · rintro _ ⟨f,rfl⟩
    let e := extendCuspCharacter hn χ hχ f.val
    have hd : descentCusp e = descentCusp f.val := funext fun q =>
      extendCuspCharacter_on_normOne hn χ hχ f.val q.out⁻¹
    let h : squareIntegrableCusp μ := ⟨e, by
      change MemLp (descentCusp e) 2 _
      rw [hd]; exact f.property⟩
    refine ⟨⟨h,extendCuspCharacter_central hn χ hχ f.val⟩,?_⟩
    apply (cuspToL2_eq_iff μ h f).mpr
    exact extendCuspCharacter_on_normOne hn χ hχ f.val

omit [μ.IsHaarMeasure] in
/-- Right translation on an actual fixed-character global form can be
computed by a scalar times a norm-one right translation, not just as a
formal twist of the bounded operators. -/
theorem central_right_translate (f : squareCuspWithCharacter χ μ) (g x : AdelicGL n K) :
    f.val.val.val (x*g) = centralScalar χ g * f.val.val.val (x*(normOneProjection (K := K) hn g).val) := by
  let e := normOneCenterHomeomorph (K := K) hn
  let x₀ := (normOneProjection (K := K) hn g).val
  let t := Real.log (determinantModulus n K g)
  have hfac : x₀ * splitCenter (K := K) n t = g := e.symm_apply_apply g
  calc
    _ = f.val.val.val ((x*x₀) * splitCenter (K := K) n t) := by rw [mul_assoc,hfac]
    _ = _ := f.property (x*x₀) t

/-- A genuine fixed-character global cusp form as a vector of its own
closed Petersson representation. -/
def cuspidalPeterssonVector (f : squareCuspWithCharacter χ μ) : cuspHilbert μ :=
  ⟨centralCuspToL2 χ μ f, (Submodule.le_topologicalClosure _) ⟨f.val,rfl⟩⟩

/-- The action on the closed Hilbert space is exactly the extension of right
translation of globally defined fixed-character cusp forms. -/
theorem cuspHilbertAction_intertwines (f : squareCuspWithCharacter χ μ) (g : AdelicGL n K) :
    ∃ h : squareCuspWithCharacter χ μ,
      (∀ x, h.val.val.val x = f.val.val.val (x*g)) ∧
      cuspidalPeterssonVector χ μ h = cuspHilbertAction μ hn χ g (cuspidalPeterssonVector χ μ f) := by
  let a := translateSquareCusp μ (normOneProjection (K := K) hn g) f.val
  let b := centralScalar χ g • a
  have he (x : AdelicGL n K) : b.val.val x = f.val.val.val (x*g) :=
    (central_right_translate hn χ μ f g x).symm
  have hb : b ∈ squareCuspWithCharacter χ μ := by
    intro x t
    rw [he,he]
    have hz : Commute (splitCenter (K := K) n t) g := splitCenter_central _ _ g
    rw [mul_assoc, hz.eq, ← mul_assoc, f.property]
  refine ⟨⟨b,hb⟩,he,Subtype.ext ?_⟩
  refine Eq.trans ?_ (cuspHilbertAction_apply (K := K) (n := n) μ hn χ g (cuspidalPeterssonVector χ μ f)).symm
  change cuspToL2 μ (centralScalar χ g • a) = _ • normOneRightRegular μ _ (cuspToL2 μ f.val)
  rw [map_smul, cuspToL2_intertwines]; rfl


end TruthMines.Core.NumberTheory.Automorphic.Global
