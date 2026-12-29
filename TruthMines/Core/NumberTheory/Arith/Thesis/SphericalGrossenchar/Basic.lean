module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Topology.Algebra.Monoid
public import TruthMines.Core.NumberTheory.Arith.Adele.Ideal
public import TruthMines.Core.NumberTheory.Arith.Place.Unramified
public import TruthMines.Core.NumberTheory.Arith.Thesis.LTheory

/-!
# Core Definitions for Normalized Spherical Grossencharacters and Tate `L`-Function Residues

The normalized spherical unitary idele-class characters, their local components, standard
Tate test tensor, centered meromorphic continuation and residue. These are the existing
shared definitions used by the norm-form, anisotropic toric, vector-group, and quintic del Pezzo
Campana–Manin results; the accompanying proof modules develop their Tate theory.
-/

open Finset Filter MeasureTheory Set NumberField
open scoped Classical Topology

@[expose] public section

noncomputable section

namespace TruthMines.Core.NumberTheory.Arith

open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Arith

/-- Normalized spherical Grossencharacter on a number field `F`: a continuous unitary character
of `Idele F` trivial on principal ideles `Fˣ`, spherical at all archimedean places with normalized
frequency vector `∑_w d_w κ_w = 0`. -/
structure SphericalGrossenchar (F : Type*) [Field F] [NumberField F] where
  toHom : Idele F →* ℂ
  continuous_toHom : Continuous toHom
  norm_eq_one : ∀ t : Idele F, ‖toHom t‖ = 1
  map_diag : ∀ x : Fˣ, toHom (Idele.diag x) = 1
  archFreq : InfinitePlace F → ℝ
  sum_deg_archFreq : ∑ w : InfinitePlace F, ((Place.inf w).deg : ℝ) * archFreq w = 0
  apply_single_inf : ∀ (w : InfinitePlace F) (z : (Place.inf w).Completionˣ),
    toHom (Idele.single (.inf w) z) =
      ((Place.inf w).moduleCharacter z : ℂ) ^ (Complex.I * (archFreq w : ℂ))


namespace SphericalGrossenchar

variable {F : Type*} [Field F] [NumberField F]

/-- The archimedean module character attains every positive real exponential. -/
lemma exists_moduleCharacter_eq_exp (w : InfinitePlace F) (x : ℝ) :
    ∃ z : (Place.inf w).Completionˣ,
      (Place.inf w).moduleCharacter z = Real.exp x := by
  let v := Place.inf w
  let y := Real.exp (x / v.deg / 2)
  let z0 : v.Completionˣ := Units.mk0 (algebraMap ℝ _ y)
    ((map_ne_zero _).mpr (Real.exp_pos _).ne')
  refine ⟨z0 ^ 2, ?_⟩
  rw [Place.moduleCharacter_def, Units.val_pow_eq_pow_val, norm_pow]
  have hnorm : ‖z0.val‖ = y :=
    (norm_algebraMap' _ _).trans (by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)])
  rw [hnorm, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  have hdeg : (v.deg : ℝ) ≠ 0 := by exact_mod_cast v.deg_pos.ne'
  congr 1
  push_cast
  field_simp
  ring

instance : FunLike (SphericalGrossenchar F) (Idele F) ℂ where
  coe ψ := ψ.toHom
  coe_injective ψ₁ ψ₂ h := by
    have hhom : ψ₁.toHom = ψ₂.toHom := DFunLike.coe_injective h
    have haf : ψ₁.archFreq = ψ₂.archFreq := by
      funext w
      have hexp : ∀ x : ℝ,
          Complex.exp (Complex.I * (ψ₁.archFreq w : ℂ) * (x : ℂ)) =
            Complex.exp (Complex.I * (ψ₂.archFreq w : ℂ) * (x : ℂ)) := by
        intro x
        obtain ⟨z, hz⟩ := exists_moduleCharacter_eq_exp w x
        have h1 := ψ₁.apply_single_inf w z
        have h2 := ψ₂.apply_single_inf w z
        rw [hhom] at h1
        have heq := h1.symm.trans h2
        have hmc_ne : ((Place.inf w).moduleCharacter z : ℂ) ≠ 0 := by
          rw [hz]; exact_mod_cast (Real.exp_pos x).ne'
        rw [Complex.cpow_def_of_ne_zero hmc_ne, Complex.cpow_def_of_ne_zero hmc_ne,
          ← Complex.ofReal_log ((Place.inf w).moduleCharacter_pos z).le, hz, Real.log_exp] at heq
        simpa [mul_comm] using heq
      have hd1 : HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (ψ₁.archFreq w : ℂ) * (x : ℂ)))
          (Complex.I * (ψ₁.archFreq w : ℂ)) 0 := by
        simpa using (((hasDerivAt_id' (0 : ℝ)).ofReal_comp.const_mul
          (Complex.I * (ψ₁.archFreq w : ℂ))).cexp)
      have hd2 : HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (ψ₂.archFreq w : ℂ) * (x : ℂ)))
          (Complex.I * (ψ₂.archFreq w : ℂ)) 0 := by
        simpa using (((hasDerivAt_id' (0 : ℝ)).ofReal_comp.const_mul
          (Complex.I * (ψ₂.archFreq w : ℂ))).cexp)
      rw [funext hexp] at hd1
      have hIeq : Complex.I * (ψ₁.archFreq w : ℂ) = Complex.I * (ψ₂.archFreq w : ℂ) :=
        hd1.unique hd2
      exact Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero hIeq)
    cases ψ₁; cases ψ₂; simp only [mk.injEq]; exact ⟨hhom, haf⟩

instance : MonoidHomClass (SphericalGrossenchar F) (Idele F) ℂ where
  map_one ψ := ψ.toHom.map_one
  map_mul ψ := ψ.toHom.map_mul

instance : One (SphericalGrossenchar F) where
  one :=
    { toHom := 1
      continuous_toHom := continuous_const
      norm_eq_one := fun _ => norm_one
      map_diag := fun _ => rfl
      archFreq := 0
      sum_deg_archFreq := by simp
      apply_single_inf := fun _ _ => by simp }

/-- Local component at a finite place `w`. -/
def finComp (ψ : SphericalGrossenchar F) (w : FinPlace F) :
    (Place.fin w).Completionˣ →* ℂ :=
  ψ.toHom.comp (Idele.single (.fin w))


/-- Unramifiedness of `ψ` at a finite place `w`. -/
def Unramified (ψ : SphericalGrossenchar F) (w : FinPlace F) : Prop :=
  ∀ x ∈ (Place.fin w).subgroup, ψ.finComp w x = 1


/-- Ramified unit-sphere test function at a finite place `w`. -/
def unitTestFin (ψ : SphericalGrossenchar F) (w : FinPlace F)
    (x : (Place.fin w).Completion) : ℂ :=
  if ‖x‖ = 1 then (ψ.finComp w (Thesis.unitOf x))⁻¹ else 0

/-- Standard spherical test tensor attached to `ψ`. -/
def standard (ψ : SphericalGrossenchar F) : Thesis.Tests F
  | .inf w => (1 : CFT.Hecke F).standard (.inf w)
  | .fin w => if ψ.Unramified w then (Place.fin w).basic else ψ.unitTestFin w

/-- Complex power twist `t ↦ ψ(t) |t|^u` on `Idele F`. -/
def zetaTwist (ψ : SphericalGrossenchar F) (u : ℂ) : Idele F →* ℂ where
  toFun t := ψ t * (Idele.moduleCharacter t : ℂ) ^ u
  map_one' := by simp
  map_mul' t₁ t₂ := by
    rw [map_mul, map_mul, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (Idele.moduleCharacter_pos _).le
        (Idele.moduleCharacter_pos _).le]
    ring

/-- Shifted archimedean Gamma factor `γ_w(u + i κ_w)` of `ψ`. -/
def gammaFactor (ψ : SphericalGrossenchar F) (w : InfinitePlace F) (u : ℂ) : ℂ :=
  (1 : CFT.Hecke F).gammaFactor w (u + Complex.I * (ψ.archFreq w : ℂ))

/-- Reciprocal archimedean product `∏_{w | ∞} γ_w(u + i κ_w)⁻¹` (entire on `ℂ`). -/
def invArch (ψ : SphericalGrossenchar F) (u : ℂ) : ℂ :=
  ∏ w : InfinitePlace F, (ψ.gammaFactor w u)⁻¹

/-- Difference-operator denominator `(1 - ψ(a⁻¹)|a|^{-u})(1 - ψ(a⁻¹)|a|^{1-u})`. -/
def denom (ψ : SphericalGrossenchar F) (a : Idele F) (u : ℂ) : ℂ :=
  (1 - ψ.zetaTwist u a⁻¹) * (1 - ψ.zetaTwist (u - 1) a⁻¹)

/-- Centered global Tate integral `∫_{classSlice F} centered(θ*_f, a)(t) ψ(t) |t|^u d^× t`. -/
def zetaCentered (f : Thesis.Tests F) (ψ : SphericalGrossenchar F)
    (a : Idele F) (u : ℂ) : ℂ :=
  ∫ t, Thesis.Tate.centered (Thesis.thetaStar f) a t * ψ.zetaTwist u t ∂Idele.classSlice F

/-- Raw meromorphic zeta quotient `zetaCentered(ψ.standard, ψ, a) / denom(ψ, a)`. -/
def rawZ (ψ : SphericalGrossenchar F) (a : Idele F) : ℂ → ℂ :=
  fun u => zetaCentered ψ.standard ψ a u / ψ.denom a u

/-- Completed meromorphic zeta function `Z(ψ)` in normal form on `ℂ`. -/
def completedZ (ψ : SphericalGrossenchar F) : ℂ → ℂ :=
  toMeromorphicNFOn (ψ.rawZ (Thesis.Tate.exists_mc_ne F).choose) univ


/-- Meromorphic `L`-function `L(ψ, u)` in normal form on `ℂ`. -/
def L (ψ : SphericalGrossenchar F) : ℂ → ℂ :=
  toMeromorphicNFOn (fun u => ψ.invArch u * ψ.completedZ u) univ


/-- Entire pole-removed continuation `(u - 1) * L(1, u)` in normal form on `ℂ`. -/
def poleRemovedL1 (F : Type*) [Field F] [NumberField F] : ℂ → ℂ :=
  toMeromorphicNFOn (fun u : ℂ => (u - 1) * (1 : SphericalGrossenchar F).L u) univ


/-- Positive real residue `Res_{u = 1} L(1_F, u) > 0` of the spherical trivial character on `F`. -/
def residueL1 (F : Type*) [Field F] [NumberField F] : ℝ :=
  (poleRemovedL1 F 1).re

end SphericalGrossenchar

end TruthMines.Core.NumberTheory.Arith
