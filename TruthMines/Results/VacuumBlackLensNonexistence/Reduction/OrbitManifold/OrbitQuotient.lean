module

public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold.OrbitTopology
public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold.VacuumCircularity
public import TruthMines.Results.VacuumBlackLensNonexistence.OrbitSpace.TorusQuotient
public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.Interfaces
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic.Ring

/-!
# Smooth Simply Connected 2D Orbit Manifold `BReg S` and Circular Atlas

Completes the orbit-space quotient theory for `S : SmoothVacuumBlackHoleExterior`:

1. **Absence of finite exceptional stabilizers** (`regularSliceChart_m_eq_one`,
   `BFreeSet_eq_BRegSet`): rules out `C.m ≥ 2` on `sliceIntReg S` via `dipole_map`,
   `dipole_cancel`, `EndStripData.stripMonopoleOnBInt`, `gl2_pos_path_to_id`, and a
   `ZMod m`-valued `CechCocycle` on simply connected `S.SliceInt`.
2. **Simple connectedness of `BInt S` and `BReg S`**:
   - Continuous local sections of `qInt S` at regular (`m = 1`), open-axis, and corner points
     yield `SimplyConnectedSpace (BInt S)` via
     `OrbitSpace.fundamentalGroup_subsingleton_of_connected_fiber_quotient`.
   - Finite composition of monotone-displacement local radial push-ins along open-axis half-disks
     and corner quarter-disks yields `SimplyConnectedSpace (BReg S)`.
3. **Smooth 2D manifold `BReg S`, `proj`, `gramOnB`, and `LocalCircularChart` atlas**:
   equips `BReg S` with its smooth `C^∞` 2-manifold structure, proves smoothness and orbit
   properties of `proj : S.M → BReg S` and `gramOnB`, and constructs the connected
   `LocalCircularChart` atlas from `local_circular_splitting`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold

open Filter Matrix Set Topology
open scoped ContDiff Manifold Real
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumLens
open TruthMines.Results.WeylBlackLens
open TruthMines.Results.VacuumBlackLensNonexistence

noncomputable section

/-! ## Section 1: Complex `m`-th Roots, `SimplePuncture`, and Absence of Finite Stabilizers -/

section FiniteStabilizerExclusion

/-- Inverse linear equivalence `ℂ ≃L[ℝ] Plane`, `c ↦ (c.re, c.im)`. -/
def cToPlane : ℂ →L[ℝ] Plane :=
  ({ toFun := fun c => (c.re, c.im)
     map_add' := fun a b => by ext <;> simp
     map_smul' := fun r a => by ext <;> simp } : ℂ →ₗ[ℝ] Plane).toContinuousLinearMap

theorem planeToC_cToPlane (c : ℂ) : planeToC (cToPlane c) = c := by
  apply Complex.ext <;> rfl

theorem cToPlane_planeToC (w : Plane) : cToPlane (planeToC w) = w := by
  ext <;> rfl

/-- Complex conjugation as a continuous linear equivalence on `Plane`. -/
def conjPlaneEquiv : Plane ≃L[ℝ] Plane :=
  { conjPlane with
    invFun := conjPlane
    left_inv := fun z => by ext <;> simp [conjPlane]
    right_inv := fun z => by ext <;> simp [conjPlane]
    continuous_toFun := conjPlane.continuous
    continuous_invFun := conjPlane.continuous }

theorem planeToC_rotPlane (θ : ℝ) (w : Plane) :
    planeToC (rotPlane θ w) = Complex.exp ((θ : ℂ) * Complex.I) * planeToC w := by
  apply Complex.ext
  · simp [planeToC, rotPlane, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  · simp [planeToC, rotPlane, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring

/-- Every `m`-th root of unity in `ℂ` (`m > 0`) equals `exp(k * (2π/m) * I)` for a unique `k : Fin m`. -/
theorem complex_pow_eq_one_iff {m : ℕ} (hm : 0 < m) (z : ℂ) :
    z ^ m = 1 ↔ ∃ k : Fin m, z = Complex.exp (((k.1 : ℝ) * (2 * Real.pi / m) : ℂ) * Complex.I) := by
  constructor
  · intro hz
    have hnorm : ‖z‖ = 1 := by
      have h1 : ‖z‖ ^ m = 1 := by rw [← norm_pow, hz, norm_one]
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : ‖z‖ ^ m < 1 ^ m := pow_lt_pow_left₀ hlt (norm_nonneg z) hm.ne'
        rw [one_pow] at this; linarith
      · have : 1 ^ m < ‖z‖ ^ m := pow_lt_pow_left₀ hgt zero_le_one hm.ne'
        rw [one_pow] at this; linarith
    let θ : ℝ := if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi
    have hθ_nn : 0 ≤ θ := by
      dsimp only [θ]; split_ifs with h
      · exact h
      · linarith [Complex.neg_pi_lt_arg z]
    have hθ_lt : θ < 2 * Real.pi := by
      dsimp only [θ]; split_ifs with h
      · linarith [Complex.arg_le_pi z, Real.pi_pos]
      · push Not at h; linarith
    have hz_exp : z = Complex.exp ((θ : ℂ) * Complex.I) := by
      have h1 := Complex.norm_mul_exp_arg_mul_I z
      rw [hnorm, Complex.ofReal_one, one_mul] at h1
      dsimp only [θ]; split_ifs with h
      · exact h1.symm
      · rw [Complex.ofReal_add, add_mul, Complex.exp_add]
        have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
          simp [Complex.ofReal_mul]
        rw [h2pi, mul_one]; exact h1.symm
    have hexp1 : Complex.exp ((((m : ℝ) * θ : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [← hz, hz_exp, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp1
    have hn_real : (m : ℝ) * θ = (n : ℝ) * (2 * Real.pi) := by
      have him := congrArg Complex.im hn
      simp [Complex.mul_im] at him
      linarith
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hn_nn : 0 ≤ n := by
      by_contra hlt; push Not at hlt
      have h1 : (n : ℝ) * (2 * Real.pi) < 0 := mul_neg_of_neg_of_pos (by exact_mod_cast hlt) h2pi
      have h2 : 0 ≤ (m : ℝ) * θ := mul_nonneg (Nat.cast_nonneg m) hθ_nn
      linarith
    have hn_lt : n < (m : ℤ) := by
      by_contra hge; push Not at hge
      have h1 : (m : ℝ) * (2 * Real.pi) ≤ (n : ℝ) * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hge) h2pi.le
      have h2 : (m : ℝ) * θ < (m : ℝ) * (2 * Real.pi) :=
        mul_lt_mul_of_pos_left hθ_lt (Nat.cast_pos.mpr hm)
      linarith
    let k : Fin m := ⟨n.toNat, by omega⟩
    have hk_eq : (k.1 : ℝ) = (n : ℝ) := by
      have : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn_nn
      exact_mod_cast this
    refine ⟨k, ?_⟩
    rw [hz_exp]
    congr 1
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hθ_eq : θ = (k.1 : ℝ) * (2 * Real.pi / m) := by
      rw [hk_eq]
      field_simp [hm_ne]
      linarith
    rw [hθ_eq]; push_cast; rfl
  · rintro ⟨k, rfl⟩
    rw [← Complex.exp_nat_mul]
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have harg : (m : ℂ) * (((k.1 : ℝ) * (2 * Real.pi / m) : ℂ) * Complex.I) =
        (k.1 : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; field_simp [hm_ne]
    rw [harg]
    exact Complex.exp_nat_mul_two_pi_mul_I k.1

/-- Uniqueness of the residue `k : ZMod m` in `exp(k.val * (2π/m) * I)`. -/
theorem zmod_exp_root_inj {m : ℕ} (hm : 0 < m) {a b : ZMod m}
    (h : Complex.exp (((a.val : ℝ) * (2 * Real.pi / m) : ℂ) * Complex.I) =
         Complex.exp (((b.val : ℝ) * (2 * Real.pi / m) : ℂ) * Complex.I)) :
    a = b := by
  have : NeZero m := ⟨hm.ne'⟩
  have h1 : Complex.exp (((((a.val : ℝ) - (b.val : ℝ)) * (2 * Real.pi / m) : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [Complex.ofReal_mul, Complex.ofReal_sub, sub_mul, sub_mul, Complex.exp_sub, div_eq_one_iff_eq (Complex.exp_ne_zero _)]
    simpa [Complex.ofReal_mul, Complex.ofReal_div] using h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
  have him : ((a.val : ℝ) - (b.val : ℝ)) * (2 * Real.pi / m) = (n : ℝ) * (2 * Real.pi) := by
    have h2 : (((((a.val : ℝ) - (b.val : ℝ)) * (2 * Real.pi / m) : ℝ) : ℂ)) =
        (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      simpa [mul_assoc] using hn
    exact Complex.ofReal_injective h2
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hdiff : ((a.val : ℝ) - (b.val : ℝ)) / m = (n : ℝ) := by
    have : (((a.val : ℝ) - (b.val : ℝ)) / m) * (2 * Real.pi) = (n : ℝ) * (2 * Real.pi) := by
      rw [← him]; ring
    exact mul_right_cancel₀ h2pi_pos.ne' this
  have hint : (a.val : ℤ) - (b.val : ℤ) = n * (m : ℤ) := by
    have hr : (a.val : ℝ) - (b.val : ℝ) = (n : ℝ) * (m : ℝ) := (div_eq_iff hm_pos.ne').mp hdiff
    exact_mod_cast hr
  have ha_lt : (a.val : ℤ) < (m : ℤ) := Int.ofNat_lt.mpr a.val_lt
  have hb_lt : (b.val : ℤ) < (m : ℤ) := Int.ofNat_lt.mpr b.val_lt
  have hn0 : n = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hnm : n * (m : ℤ) ≤ -(m : ℤ) := by nlinarith
      linarith [Int.natCast_nonneg a.val]
    · have hnm : (m : ℤ) ≤ n * (m : ℤ) := by nlinarith
      linarith [Int.natCast_nonneg b.val]
  have hval : a.val = b.val := by
    subst hn0
    exact Int.ofNat.inj (sub_eq_zero.mp (by simpa using hint))
  exact (ZMod.val_injective m) hval

/-- Additive multiplication rule for `m`-th roots of unity indexed by `ZMod m`. -/
theorem zmod_exp_root_add {m : ℕ} (hm : 0 < m) (a b : ZMod m) :
    Complex.exp (((a.val : ℝ) * (2 * Real.pi / m) : ℂ) * Complex.I) *
      Complex.exp (((b.val : ℝ) * (2 * Real.pi / m) : ℂ) * Complex.I) =
    Complex.exp ((((a + b).val : ℝ) * (2 * Real.pi / m) : ℂ) * Complex.I) := by
  have : NeZero m := ⟨hm.ne'⟩
  rw [← Complex.exp_add]
  have hmod : (a + b).val = (a.val + b.val) % m := ZMod.val_add a b
  let q : ℕ := (a.val + b.val) / m
  have hdiv : a.val + b.val = (a + b).val + m * q := by
    rw [hmod]; exact (Nat.mod_add_div (a.val + b.val) m).symm
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have harg : ((a.val : ℝ) * (2 * Real.pi / m) : ℂ) * Complex.I +
      ((b.val : ℝ) * (2 * Real.pi / m) : ℂ) * Complex.I =
      (((a + b).val : ℝ) * (2 * Real.pi / m) : ℂ) * Complex.I +
      (q : ℂ) * (2 * Real.pi * Complex.I) := by
    have hdivC : (a.val : ℂ) + (b.val : ℂ) = ((a + b).val : ℂ) + (m : ℂ) * (q : ℂ) := by
      exact_mod_cast hdiv
    calc ((a.val : ℝ) * (2 * Real.pi / m) : ℂ) * Complex.I +
          ((b.val : ℝ) * (2 * Real.pi / m) : ℂ) * Complex.I
        = ((a.val : ℂ) + (b.val : ℂ)) * (2 * Real.pi / (m : ℂ)) * Complex.I := by push_cast; ring
      _ = (((a + b).val : ℂ) + (m : ℂ) * (q : ℂ)) * (2 * Real.pi / (m : ℂ)) * Complex.I := by
          rw [hdivC]
      _ = (((a + b).val : ℝ) * (2 * Real.pi / m) : ℂ) * Complex.I +
          (q : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp [hm_ne]
  rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- Derivative of `z ↦ z^m` on `Plane` at any nonzero `w₁` is an invertible `ℝ`-linear map. -/
theorem pow_plane_hasFDerivAt_equiv {m : ℕ} (hm : 0 < m) {w₁ : Plane} (hw₁ : w₁ ≠ (0, 0)) :
    ∃ L : Plane ≃L[ℝ] Plane,
      HasFDerivAt (fun w : Plane => cToPlane ((planeToC w) ^ m)) (L : Plane →L[ℝ] Plane) w₁ := by
  let a : ℂ := (m : ℂ) * (planeToC w₁) ^ (m - 1)
  have ha_ne : a ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') (pow_ne_zero _ ((planeToC_eq_zero_iff w₁).not.mpr hw₁))
  let mulA : ℂ →L[ℝ] ℂ :=
    ({ toFun := fun z => a * z
       map_add' := fun x y => mul_add a x y
       map_smul' := fun r x => by simp [Complex.real_smul]; ring } : ℂ →ₗ[ℝ] ℂ).toContinuousLinearMap
  let mulAInv : ℂ →L[ℝ] ℂ :=
    ({ toFun := fun z => a⁻¹ * z
       map_add' := fun x y => mul_add a⁻¹ x y
       map_smul' := fun r x => by simp [Complex.real_smul]; ring } : ℂ →ₗ[ℝ] ℂ).toContinuousLinearMap
  let L : Plane ≃L[ℝ] Plane :=
    { toFun := fun v => cToPlane (mulA (planeToC v))
      invFun := fun v => cToPlane (mulAInv (planeToC v))
      map_add' := fun u v => by simp [map_add]
      map_smul' := fun r u => by rw [map_smul, map_smul, map_smul]; rfl
      left_inv := fun v => by
        change cToPlane (a⁻¹ * (planeToC (cToPlane (a * planeToC v)))) = v
        rw [planeToC_cToPlane, ← mul_assoc, inv_mul_cancel₀ ha_ne, one_mul, cToPlane_planeToC]
      right_inv := fun v => by
        change cToPlane (a * (planeToC (cToPlane (a⁻¹ * planeToC v)))) = v
        rw [planeToC_cToPlane, ← mul_assoc, mul_inv_cancel₀ ha_ne, one_mul, cToPlane_planeToC]
      continuous_toFun := cToPlane.continuous.comp (mulA.continuous.comp planeToC.continuous)
      continuous_invFun := cToPlane.continuous.comp (mulAInv.continuous.comp planeToC.continuous) }
  refine ⟨L, ?_⟩
  have hpowC : HasDerivAt (fun z : ℂ => z ^ m) a (planeToC w₁) := hasDerivAt_pow m (planeToC w₁)
  have hpowR : HasFDerivAt (fun z : ℂ => z ^ m) mulA (planeToC w₁) := by
    have h1 := hpowC.hasFDerivAt.restrictScalars ℝ
    convert h1 using 1
    ext z; change a * z = z * a; ring
  exact cToPlane.hasFDerivAt.comp w₁ (hpowR.comp w₁ planeToC.hasFDerivAt)

/-- Local diffeomorphism lift from a free `RegularSliceChart` `C₁` into a punctured tube of any
`RegularSliceChart` `C₀`: around any `w₁ ∈ D(0, C₀.δ) \ {0}` with
`qInt S (C₀.sliceMap w₁) = qInt S q₁`, there is a smooth local map `wLift : Plane → Plane`
lifting `(C₁.freeChart hm1).symm` into `C₀.sliceMap` with invertible derivative at `0`. -/
theorem regularSliceChart_punctured_lift {S : SmoothVacuumBlackHoleExterior}
    {q₀ q₁ : S.SliceInt} (C₀ : RegularSliceChart S q₀)
    {w₁ : Plane} (_hw₁_ne : w₁ ≠ (0, 0)) (hw₁_lt : w₁.1 ^ 2 + w₁.2 ^ 2 < C₀.δ ^ 2)
    (C₁ : RegularSliceChart S q₁) (hm1 : C₁.m = 1)
    (heq : qInt S (C₀.sliceMap w₁) = qInt S q₁) :
    ∃ (wLift : Plane → Plane) (L : Plane ≃L[ℝ] Plane),
      wLift (0, 0) = w₁ ∧
      HasFDerivAt wLift (L : Plane →L[ℝ] Plane) (0, 0) ∧
      ∀ᶠ z in 𝓝 (0, 0),
        (wLift z).1 ^ 2 + (wLift z).2 ^ 2 < C₀.δ ^ 2 ∧
        (C₁.freeChart hm1).symm z = qInt S (C₀.sliceMap (wLift z)) := by
  obtain ⟨α₁, α₂, hα⟩ := ((sliceIntAction S).proj_eq_iff _ _).mp heq
  change axialSlice S α₁ α₂ (C₀.sliceMap w₁) = q₁ at hα
  let F4 : Coord4 → S.SliceInt := fun x =>
    axialSlice S (α₁ + x 0) (α₂ + x 1) (C₀.sliceMap (x 2, x 3))
  let F4₀ : Coord4 → S.SliceInt := fun x => axialSlice S (x 0) (x 1) (C₀.sliceMap (x 2, x 3))
  have hF4_eq : F4 = axialSlice S α₁ α₂ ∘ F4₀ := by
    funext x; simp only [Function.comp_apply, F4, F4₀, axialSlice_add]
  let x₀ : Coord4 := ![0, 0, w₁.1, w₁.2]
  have hF4_x0 : F4 x₀ = q₁ := by simpa [F4, x₀] using hα
  let D4 : Set Coord4 := {x : Coord4 | x 2 ^ 2 + x 3 ^ 2 < C₀.δ ^ 2}
  have hD4_open : IsOpen D4 :=
    isOpen_lt (((continuous_apply (2 : Fin 4)).pow 2).add ((continuous_apply (3 : Fin 4)).pow 2))
      continuous_const
  have hx₀_mem : x₀ ∈ D4 := by simpa [D4, x₀] using hw₁_lt
  have hF4₀_sm : ContMDiffOn 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞ F4₀ D4 := by
    have h1 : ContMDiffOn 𝓘(ℝ, Coord4) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun x : Coord4 => (x 0, x 1)) D4 :=
      (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 0).contMDiff.contMDiffOn.prodMk
        (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 1).contMDiff.contMDiffOn
    have h2 : ContMDiffOn 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞ (fun x : Coord4 => C₀.sliceMap (x 2, x 3)) D4 :=
      C₀.sliceMap_smooth.comp
        (((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 2).prodMk
          (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 3)).contMDiff.contMDiffOn)
        (fun x hx => hx)
    exact (axialSlice_smooth S).comp_contMDiffOn (h1.prodMk h2)
  have hax_sm : ContMDiff 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞ (axialSlice S α₁ α₂) :=
    (axialSlice_smooth S).comp ((contMDiff_const.prodMk contMDiff_const).prodMk contMDiff_id)
  have hF4_sm : ContMDiffOn 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞ F4 D4 := by
    rw [hF4_eq]; exact hax_sm.comp_contMDiffOn hF4₀_sm
  have hF4_bij : Function.Bijective (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 x₀) := by
    rw [hF4_eq, mfderiv_comp x₀ (hax_sm.mdifferentiable (by simp) _)
      ((hF4₀_sm.contMDiffAt (hD4_open.mem_nhds hx₀_mem)).mdifferentiableAt (by simp))]
    have hax_bij : Function.Bijective (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S α₁ α₂) (F4₀ x₀)) := by
      have hinv : axialSlice S (-α₁) (-α₂) ∘ axialSlice S α₁ α₂ = id := by
        funext q; simp [← axialSlice_add, axialSlice_zero]
      have hinv2 : axialSlice S α₁ α₂ ∘ axialSlice S (-α₁) (-α₂) = id := by
        funext q; simp [← axialSlice_add, axialSlice_zero]
      have hneg_sm : ContMDiff 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞ (axialSlice S (-α₁) (-α₂)) :=
        (axialSlice_smooth S).comp ((contMDiff_const.prodMk contMDiff_const).prodMk contMDiff_id)
      have h1 : (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S (-α₁) (-α₂)) (axialSlice S α₁ α₂ (F4₀ x₀))).comp
          (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S α₁ α₂) (F4₀ x₀)) =
          ContinuousLinearMap.id ℝ _ := by
        rw [← mfderiv_comp (F4₀ x₀) (hneg_sm.mdifferentiable (by simp) _) (hax_sm.mdifferentiable (by simp) _),
          hinv, mfderiv_id]
      have h2 : (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S α₁ α₂) (F4₀ x₀)).comp
          (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S (-α₁) (-α₂)) (axialSlice S α₁ α₂ (F4₀ x₀))) =
          ContinuousLinearMap.id ℝ _ := by
        have heq_pt : axialSlice S (-α₁) (-α₂) (axialSlice S α₁ α₂ (F4₀ x₀)) = F4₀ x₀ := by
          rw [← axialSlice_add, neg_add_cancel, neg_add_cancel, axialSlice_zero]
        have hcomp := mfderiv_comp (axialSlice S α₁ α₂ (F4₀ x₀))
          (hax_sm.mdifferentiable (by simp) _) (hneg_sm.mdifferentiable (by simp) _)
        rw [hinv2, mfderiv_id] at hcomp
        have haux : ∀ {q' : S.SliceInt} (hq' : q' = F4₀ x₀),
            (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S α₁ α₂) q').comp
              (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S (-α₁) (-α₂)) (axialSlice S α₁ α₂ (F4₀ x₀))) =
            ContinuousLinearMap.id ℝ _ →
            (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S α₁ α₂) (F4₀ x₀)).comp
              (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S (-α₁) (-α₂)) (axialSlice S α₁ α₂ (F4₀ x₀))) =
            ContinuousLinearMap.id ℝ _ := by rintro _ rfl h; exact h
        exact haux heq_pt hcomp.symm
      exact ⟨Function.LeftInverse.injective (fun v => congrArg (fun T => T v) h1),
        Function.RightInverse.surjective (fun v => congrArg (fun T => T v) h2)⟩
    exact hax_bij.comp (C₀.F4_diffeo w₁ hw₁_lt)
  obtain ⟨η, V, F4inv, hη_pos, _, hVo, hF0V, _, _, hF4_left, hF4_right, _, hF4inv_sm, _⟩ :=
    local_diffeo_of_bijective_mfderiv rfl hD4_open hx₀_mem hF4_sm hF4_bij
  have hq₁V : q₁ ∈ V := by rw [← hF4_x0]; exact hF0V
  let proj23 : Coord4 →L[ℝ] Plane :=
    ({ toFun := fun x => (x 2, x 3)
       map_add' := fun a b => by ext <;> simp
       map_smul' := fun r a => by ext <;> simp } : Coord4 →ₗ[ℝ] Plane).toContinuousLinearMap
  let wLift : Plane → Plane := fun z => proj23 (F4inv (C₁.sliceMap z))
  have hF4inv_q₁ : F4inv q₁ = x₀ := by rw [← hF4_x0]; exact hF4_left x₀ (Metric.mem_ball_self hη_pos)
  have hwLift0 : wLift (0, 0) = w₁ := by
    simp [wLift, C₁.sliceMap_zero, hF4inv_q₁, proj23, x₀]
  have hC1_at0 : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Coord4) ∞ C₁.sliceMap (0, 0) :=
    C₁.sliceMap_smooth.contMDiffAt
      ((isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).mem_nhds
        (by simp [sq_pos_of_pos C₁.δ_pos]))
  have hF4inv_at : ContMDiffAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞ F4inv q₁ :=
    hF4inv_sm.contMDiffAt (hVo.mem_nhds hq₁V)
  have hF4inv_at' : ContMDiffAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞ F4inv (C₁.sliceMap (0, 0)) := by
    rw [C₁.sliceMap_zero]; exact hF4inv_at
  have hwLift_sm : ContDiffAt ℝ ∞ wLift (0, 0) := by
    have h1 : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Coord4) ∞ (F4inv ∘ C₁.sliceMap) (0, 0) :=
      hF4inv_at'.comp (0, 0) hC1_at0
    have h2 : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ (proj23 ∘ (F4inv ∘ C₁.sliceMap)) (0, 0) :=
      proj23.contDiff.contMDiff.contMDiffAt.comp (0, 0) h1
    exact contMDiffAt_iff_contDiffAt.mp h2
  have hev_lift : ∀ᶠ z in 𝓝 (0, 0),
      (wLift z).1 ^ 2 + (wLift z).2 ^ 2 < C₀.δ ^ 2 ∧
      (C₁.freeChart hm1).symm z = qInt S (C₀.sliceMap (wLift z)) := by
    have h1 : ∀ᶠ z in 𝓝 (0, 0), C₁.sliceMap z ∈ V :=
      hC1_at0.continuousAt.eventually (hVo.mem_nhds (by rw [C₁.sliceMap_zero]; exact hq₁V))
    have h2 : ∀ᶠ z in 𝓝 (0, 0), F4inv (C₁.sliceMap z) ∈ D4 :=
      ((hF4inv_at'.continuousAt.comp hC1_at0.continuousAt).eventually
        (hD4_open.mem_nhds (by rw [Function.comp_apply, C₁.sliceMap_zero, hF4inv_q₁]; exact hx₀_mem)))
    filter_upwards [h1, h2] with z hzV hzD4
    refine ⟨hzD4, ?_⟩
    rw [C₁.freeChart_symm_eq hm1 z]
    have hF4_eq_z : F4 (F4inv (C₁.sliceMap z)) = C₁.sliceMap z := hF4_right _ hzV
    exact ((sliceIntAction S).proj_eq_iff _ _).mpr
      ⟨-(α₁ + F4inv (C₁.sliceMap z) 0), -(α₂ + F4inv (C₁.sliceMap z) 1), by
        set u := F4inv (C₁.sliceMap z)
        change axialSlice S (-(α₁ + u 0)) (-(α₂ + u 1)) (C₁.sliceMap z) = C₀.sliceMap (u 2, u 3)
        rw [← hF4_eq_z]; dsimp only [F4, u]
        rw [← axialSlice_add, neg_add_cancel, neg_add_cancel, axialSlice_zero]⟩
  -- Prove `fderiv ℝ wLift (0, 0)` is bijective by showing its kernel is trivial (via `C₁.F4_diffeo (0, 0)`)!
  let L0 : Plane →L[ℝ] Plane := fderiv ℝ wLift (0, 0)
  have hL0_inj : Function.Injective L0 := by
    intro u v huv
    have hsub : L0 (u - v) = 0 := by rw [map_sub, huv, sub_self]
    suffices hker : ∀ d : Plane, L0 d = 0 → d = (0, 0) by
      exact sub_eq_zero.mp (hker (u - v) hsub)
    intro d hd
    -- If `d ∈ ker(L0)`, then `(F4inv ∘ C₁.sliceMap)'(0)(d)` has last two coords `(0, 0)`,
    -- so `mfderiv C₁.sliceMap 0 d = mfderiv F4 x₀ ![a, b, 0, 0]`, which is a linear combination of `ΦSlice₁, ΦSlice₂`,
    -- contradicting `C₁.F4_diffeo (0, 0)` unless `d = 0`!
    let g : Plane → Coord4 := F4inv ∘ C₁.sliceMap
    have hg_at : MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ, Coord4) g (0, 0) :=
      (hF4inv_at'.comp (0, 0) hC1_at0).mdifferentiableAt (by simp)
    let vec : Coord4 := mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord4) g (0, 0) d
    have hvec23 : vec 2 = 0 ∧ vec 3 = 0 := by
      have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, Plane)) (I' := 𝓘(ℝ, Coord4)) (I'' := 𝓘(ℝ, Plane))
        (0, 0) proj23.hasFDerivAt.hasMFDerivAt.mdifferentiableAt hg_at d
      have hw_fd : HasFDerivAt wLift L0 (0, 0) := (hwLift_sm.differentiableAt (by simp)).hasFDerivAt
      have hL0_eq : mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (proj23 ∘ g) (0, 0) d = L0 d := by
        rw [show proj23 ∘ g = wLift from rfl, hw_fd.hasMFDerivAt.mfderiv]; rfl
      have hd' : mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (proj23 ∘ g) (0, 0) d = 0 := hL0_eq.trans hd
      rw [hcomp, proj23.hasFDerivAt.hasMFDerivAt.mfderiv] at hd'
      exact ⟨congrArg Prod.fst hd', congrArg Prod.snd hd'⟩
    -- Push `vec` forward through `F4`: since `F4 ∘ g = C₁.sliceMap` near `(0, 0)`, `mfderiv F4 x₀ vec = mfderiv C₁.sliceMap 0 d`!
    have hF4g : (F4 ∘ g) =ᶠ[𝓝 (0, 0)] C₁.sliceMap := by
      filter_upwards [hC1_at0.continuousAt.eventually (hVo.mem_nhds (by rw [C₁.sliceMap_zero]; exact hq₁V))] with z hz
      exact hF4_right _ hz
    have hpush : mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 x₀ vec =
        mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord4) C₁.sliceMap (0, 0) d := by
      have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, Plane)) (I' := 𝓘(ℝ, Coord4)) (I'' := 𝓘(ℝ, Coord4))
        (0, 0) (by rw [show g (0, 0) = x₀ by simp [g, C₁.sliceMap_zero, hF4inv_q₁]]
                   exact (hF4_sm.contMDiffAt (hD4_open.mem_nhds hx₀_mem)).mdifferentiableAt (by simp))
        hg_at d
      have hpt : ∀ {y : Coord4} (hy : y = x₀),
          mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 y vec =
            mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 x₀ vec := by rintro _ rfl; rfl
      have h1 : mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord4) (F4 ∘ g) (0, 0) d =
          mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 x₀ vec :=
        hcomp.trans (hpt (by simp [g, C₁.sliceMap_zero, hF4inv_q₁]))
      rw [← h1]
      exact congrArg (fun T => T d) (hF4g.mfderiv_eq (I := 𝓘(ℝ, Plane)) (I' := 𝓘(ℝ, Coord4)))
    -- Now compute `mfderiv F4 x₀ vec` along the orbit curve `t ↦ x₀ + t • vec` (since `vec 2 = vec 3 = 0`)!
    have hF4_vec : mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 x₀ vec =
        vec 0 • ΦSlice₁ S q₁ + vec 1 • ΦSlice₂ S q₁ := by
      let γ : ℝ → Coord4 := fun t => ![t * vec 0, t * vec 1, w₁.1, w₁.2]
      have hγ0 : γ 0 = x₀ := by ext i; fin_cases i <;> simp [γ, x₀]
      have hγ_d : HasDerivAt γ vec 0 := by
        rw [hasDerivAt_pi]; intro i; fin_cases i
        · simpa [γ] using (hasDerivAt_id' (0 : ℝ)).mul_const (vec 0)
        · simpa [γ] using (hasDerivAt_id' (0 : ℝ)).mul_const (vec 1)
        · simpa [γ, hvec23.1] using hasDerivAt_const (0 : ℝ) w₁.1
        · simpa [γ, hvec23.2] using hasDerivAt_const (0 : ℝ) w₁.2
      have hF4γ : F4 ∘ γ = fun t => axialSlice S (vec 0 * t) (vec 1 * t) q₁ := by
        funext t
        simp only [Function.comp_apply, F4, γ, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        rw [show α₁ + t * vec 0 = vec 0 * t + α₁ by ring,
            show α₂ + t * vec 1 = vec 1 * t + α₂ by ring, axialSlice_add, hα]
      have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Coord4)) (I'' := 𝓘(ℝ, Coord4)) (0 : ℝ)
        (by rw [hγ0]; exact (hF4_sm.contMDiffAt (hD4_open.mem_nhds hx₀_mem)).mdifferentiableAt (by simp))
        hγ_d.differentiableAt.mdifferentiableAt (1 : ℝ)
      have hγ1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord4) γ 0 (1 : ℝ) = vec := by
        rw [hγ_d.hasFDerivAt.hasMFDerivAt.mfderiv]; exact one_smul ℝ vec
      rw [hγ1] at hcomp
      have hpt : ∀ {y : Coord4} (hy : y = x₀),
          mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 y vec =
            mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord4) (F4 ∘ γ) (0 : ℝ) (1 : ℝ) →
          mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 x₀ vec =
            mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord4) (F4 ∘ γ) (0 : ℝ) (1 : ℝ) := by rintro _ rfl h; exact h
      rw [hpt hγ0 hcomp.symm, hF4γ]
      exact mfderiv_axialSlice_lincomb S (vec 0) (vec 1) q₁
    -- Now test `C₁.F4_diffeo (0, 0)` on `![-vec 0, -vec 1, d.1, d.2]`!
    let F4₁ : Coord4 → S.SliceInt := fun x => axialSlice S (x 0) (x 1) (C₁.sliceMap (x 2, x 3))
    have hF4₁_sm : ContMDiffAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞ F4₁ ![0, 0, 0, 0] := by
      have h1 : ContMDiffAt 𝓘(ℝ, Coord4) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun x : Coord4 => (x 0, x 1)) ![0, 0, 0, 0] :=
        (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 0).contMDiff.contMDiffAt.prodMk
          (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 1).contMDiff.contMDiffAt
      have h2 : ContMDiffAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞ (fun x : Coord4 => C₁.sliceMap (x 2, x 3)) ![0, 0, 0, 0] :=
        hC1_at0.comp ![0, 0, 0, 0]
          (((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 2).prodMk
            (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 3)).contMDiff.contMDiffAt)
      exact (axialSlice_smooth S).contMDiffAt.comp _ (h1.prodMk h2)
    have hF4₁_eval : mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4₁ ![0, 0, 0, 0] ![-vec 0, -vec 1, d.1, d.2] = 0 := by
      have hdecomp : (![-vec 0, -vec 1, d.1, d.2] : Coord4) =
          ![-vec 0, -vec 1, 0, 0] + ![0, 0, d.1, d.2] := by ext i; fin_cases i <;> simp
      let D₁ : Coord4 →L[ℝ] TangentSpace 𝓘(ℝ, Coord4) (F4₁ ![0, 0, 0, 0]) :=
        mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4₁ ![0, 0, 0, 0]
      change D₁ ![-vec 0, -vec 1, d.1, d.2] = 0
      rw [hdecomp, map_add]
      have hpart1 : D₁ ![-vec 0, -vec 1, 0, 0] = (-vec 0) • ΦSlice₁ S q₁ + (-vec 1) • ΦSlice₂ S q₁ := by
        let γ : ℝ → Coord4 := fun t => ![t * (-vec 0), t * (-vec 1), 0, 0]
        have hγ0 : γ 0 = ![0, 0, 0, 0] := by ext i; fin_cases i <;> simp [γ]
        have hγd : HasDerivAt γ ![-vec 0, -vec 1, 0, 0] 0 := by
          rw [hasDerivAt_pi]; intro i; fin_cases i
          · simpa [γ] using (hasDerivAt_id' (0 : ℝ)).mul_const (-vec 0)
          · simpa [γ] using (hasDerivAt_id' (0 : ℝ)).mul_const (-vec 1)
          · exact hasDerivAt_const (0 : ℝ) 0
          · exact hasDerivAt_const (0 : ℝ) 0
        have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Coord4)) (I'' := 𝓘(ℝ, Coord4)) (0 : ℝ)
          (by rw [hγ0]; exact hF4₁_sm.mdifferentiableAt (by simp))
          hγd.differentiableAt.mdifferentiableAt (1 : ℝ)
        have hγ1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord4) γ 0 (1 : ℝ) = ![-vec 0, -vec 1, 0, 0] := by
          rw [hγd.hasFDerivAt.hasMFDerivAt.mfderiv]; exact one_smul ℝ _
        rw [hγ1] at hcomp
        have hF4₁γ : F4₁ ∘ γ = fun t => axialSlice S ((-vec 0) * t) ((-vec 1) * t) q₁ := by
          funext t
          simp only [Function.comp_apply, F4₁, γ, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
            C₁.sliceMap_zero]
          congr 1 <;> ring
        have hpt : ∀ {y : Coord4} (hy : y = ![0, 0, 0, 0]),
            mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4₁ y ![-vec 0, -vec 1, 0, 0] =
              mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord4) (F4₁ ∘ γ) (0 : ℝ) (1 : ℝ) →
            D₁ ![-vec 0, -vec 1, 0, 0] =
              mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord4) (F4₁ ∘ γ) (0 : ℝ) (1 : ℝ) := by rintro _ rfl h; exact h
        have hbase : F4₁ ![0, 0, 0, 0] = q₁ := by simp [F4₁, C₁.sliceMap_zero, axialSlice_zero]
        have heq := hpt hγ0 hcomp.symm
        rw [hF4₁γ] at heq
        exact heq.trans (mfderiv_axialSlice_lincomb S (-vec 0) (-vec 1) q₁)
      have hpart2 : D₁ ![0, 0, d.1, d.2] = mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord4) C₁.sliceMap (0, 0) d := by
        let emb : Plane →L[ℝ] Coord4 :=
          ({ toFun := fun z => ![0, 0, z.1, z.2]
             map_add' := fun a b => by ext i; fin_cases i <;> simp
             map_smul' := fun r a => by ext i; fin_cases i <;> simp } : Plane →ₗ[ℝ] Coord4).toContinuousLinearMap
        have hemb0 : emb (0, 0) = ![0, 0, 0, 0] := by ext i; fin_cases i <;> simp [emb]
        have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, Plane)) (I' := 𝓘(ℝ, Coord4)) (I'' := 𝓘(ℝ, Coord4)) (0, 0)
          (by rw [hemb0]; exact hF4₁_sm.mdifferentiableAt (by simp))
          emb.hasFDerivAt.hasMFDerivAt.mdifferentiableAt d
        have hembd : mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord4) emb (0, 0) d = ![0, 0, d.1, d.2] := by
          rw [mfderiv_eq_fderiv, emb.hasFDerivAt.fderiv]; rfl
        rw [hembd] at hcomp
        have hF4₁e : F4₁ ∘ emb = C₁.sliceMap := by
          funext z; simp [Function.comp_apply, F4₁, emb, axialSlice_zero]
        have hpt : ∀ {y : Coord4} (hy : y = ![0, 0, 0, 0]),
            mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4₁ y ![0, 0, d.1, d.2] =
              mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord4) (F4₁ ∘ emb) (0, 0) d →
            D₁ ![0, 0, d.1, d.2] =
              mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord4) (F4₁ ∘ emb) (0, 0) d := by rintro _ rfl h; exact h
        exact (hpt hemb0 hcomp.symm).trans (by rw [hF4₁e])
      rw [hpart1, hpart2, ← hpush, hF4_vec]
      simp only [neg_smul]; abel
    have hbij := C₁.F4_diffeo (0, 0) (by simp [sq_pos_of_pos C₁.δ_pos])
    have hzero : (![-vec 0, -vec 1, d.1, d.2] : Coord4) = 0 :=
      hbij.1 (hF4₁_eval.trans (map_zero _).symm)
    exact Prod.ext (congrFun hzero 2) (congrFun hzero 3)
  have hL0_bij : Function.Bijective L0 :=
    ⟨hL0_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L0.toLinearMap) rfl).mp hL0_inj⟩
  exact ⟨wLift, (LinearEquiv.ofBijective L0.toLinearMap hL0_bij).toContinuousLinearEquiv, hwLift0,
    (hwLift_sm.differentiableAt (by simp)).hasFDerivAt, hev_lift⟩

/-- A map `Φ : BInt S → ℂ` has a simple unit-winding puncture at a free orbit `b ∈ BFreeSet S`
if in some (hence every) free slice chart `C` around `b`, `Φ(w) * star (L w / ‖L w‖)` has a
unit-norm limit as `w → 0`. -/
def SimplePuncture (S : SmoothVacuumBlackHoleExterior) (Φ : BInt S → ℂ) (b : BInt S) : Prop :=
  ∃ (q : S.SliceInt) (_ : qInt S q = b) (C : RegularSliceChart S q) (hm1 : C.m = 1)
    (L : Plane ≃L[ℝ] Plane) (c : ℂ), ‖c‖ = 1 ∧
    Tendsto (fun w : Plane =>
      Φ ((C.freeChart hm1).symm w) * star (planeToC (L w) / (‖planeToC (L w)‖ : ℂ)))
      (𝓝[≠] (0, 0)) (𝓝 c)

/-- Transfer `SimplePuncture` along any local diffeomorphism `T` at `(0, 0)` (such as a chart
transition `(C₁.freeChart hm1) ∘ (C₂.freeChart hm2).symm` or `E.openChart`). -/
theorem simplePuncture_transfer {f : Plane → ℂ} {T : Plane → Plane}
    {L L_T : Plane ≃L[ℝ] Plane} {c : ℂ}
    (hf : Tendsto (fun w : Plane =>
      f w * star (planeToC (L w) / (‖planeToC (L w)‖ : ℂ))) (𝓝[≠] (0, 0)) (𝓝 c))
    (hT0 : T (0, 0) = (0, 0))
    (hTd : HasFDerivAt T (L_T : Plane →L[ℝ] Plane) (0, 0)) :
    Tendsto (fun z : Plane =>
      f (T z) * star (planeToC (L (L_T z)) / (‖planeToC (L (L_T z))‖ : ℂ)))
      (𝓝[≠] (0, 0)) (𝓝 c) := by
  have hT_nhds : Tendsto T (𝓝[≠] (0, 0)) (𝓝[≠] (0, 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(hT0 ▸ hTd.continuousAt.tendsto).mono_left nhdsWithin_le_nhds, ?_⟩
    -- Near `0`, `T z ≠ 0` for `z ≠ 0` since `L_T` is invertible (`‖T z - L_T z‖ ≤ c * ‖z‖`)
    have hL_pos : 0 < (‖(L_T.symm : Plane →L[ℝ] Plane)‖ + 1)⁻¹ := by positivity
    have hbound : ∀ z : Plane, (‖(L_T.symm : Plane →L[ℝ] Plane)‖ + 1)⁻¹ * ‖z‖ ≤ ‖L_T z‖ := fun z => by
      have h1 : ‖z‖ = ‖L_T.symm (L_T z)‖ := by rw [L_T.symm_apply_apply]
      have h2 : ‖L_T.symm (L_T z)‖ ≤ ‖(L_T.symm : Plane →L[ℝ] Plane)‖ * ‖L_T z‖ :=
        (L_T.symm : Plane →L[ℝ] Plane).le_opNorm (L_T z)
      have h3 : ‖z‖ ≤ (‖(L_T.symm : Plane →L[ℝ] Plane)‖ + 1) * ‖L_T z‖ := by
        nlinarith [norm_nonneg (L_T z)]
      rwa [inv_mul_le_iff₀ (by positivity : (0 : ℝ) < ‖(L_T.symm : Plane →L[ℝ] Plane)‖ + 1)]
    have hlittle := hTd.isLittleO.bound (show (0 : ℝ) < ((‖(L_T.symm : Plane →L[ℝ] Plane)‖ + 1)⁻¹) / 2 by positivity)
    filter_upwards [nhdsWithin_le_nhds hlittle, self_mem_nhdsWithin] with z hz hz_ne
    intro hTz0
    rw [Set.mem_singleton_iff] at hTz0
    have hz' : ‖L_T z‖ ≤ (‖(L_T.symm : Plane →L[ℝ] Plane)‖ + 1)⁻¹ / 2 * ‖z‖ := by
      have h0 : ((0 : ℝ), (0 : ℝ)) = (0 : Plane) := rfl
      rw [hT0, hTz0, h0, sub_zero, zero_sub, norm_neg, sub_zero] at hz
      exact hz
    have h1 := hbound z
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
    nlinarith
  have h1 : Tendsto (fun z : Plane =>
      f (T z) * star (planeToC (L (T z)) / (‖planeToC (L (T z))‖ : ℂ)))
      (𝓝[≠] (0, 0)) (𝓝 c) := hf.comp hT_nhds
  have hLT_fd : HasFDerivAt (fun z => L (T z)) ((L_T.trans L : Plane ≃L[ℝ] Plane) : Plane →L[ℝ] Plane) (0, 0) :=
    (L : Plane →L[ℝ] Plane).hasFDerivAt.comp (0, 0) hTd
  have hLT0 : L (T (0, 0)) = (0, 0) := by rw [hT0]; exact map_zero L
  have hcancel := dipole_cancel (T := fun z => L (T z)) (L := L_T.trans L) hLT0 hLT_fd
  have hmul := h1.mul hcancel
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [hT_nhds.eventually self_mem_nhdsWithin] with z hz
  have hL_ne : planeToC (L (T z)) ≠ 0 := by
    intro h0
    exact hz (Set.mem_singleton_iff.mpr (L.injective (((planeToC_eq_zero_iff _).mp h0).trans (map_zero L).symm)))
  have hn_pos : 0 < ‖planeToC (L (T z))‖ := norm_pos_iff.mpr hL_ne
  have hunit : star (planeToC (L (T z)) / (‖planeToC (L (T z))‖ : ℂ)) *
      (planeToC (L (T z)) / (‖planeToC (L (T z))‖ : ℂ)) = 1 := by
    have hnorm : ‖planeToC (L (T z)) / (‖planeToC (L (T z))‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hn_pos.le, div_self hn_pos.ne']
    have h := Complex.mul_conj (planeToC (L (T z)) / (‖planeToC (L (T z))‖ : ℂ))
    rw [Complex.normSq_eq_norm_sq, hnorm, mul_comm] at h
    simpa [Complex.star_def] using h
  change f (T z) * star (planeToC (L (T z)) / (‖planeToC (L (T z))‖ : ℂ)) *
      (planeToC (L (T z)) / (‖planeToC (L (T z))‖ : ℂ) *
        star (planeToC (L (L_T z)) / (‖planeToC (L (L_T z))‖ : ℂ))) =
    f (T z) * star (planeToC (L (L_T z)) / (‖planeToC (L (L_T z))‖ : ℂ))
  calc f (T z) * star (planeToC (L (T z)) / (‖planeToC (L (T z))‖ : ℂ)) *
        (planeToC (L (T z)) / (‖planeToC (L (T z))‖ : ℂ) *
          star (planeToC (L (L_T z)) / (‖planeToC (L (L_T z))‖ : ℂ)))
      = f (T z) * (star (planeToC (L (T z)) / (‖planeToC (L (T z))‖ : ℂ)) *
          (planeToC (L (T z)) / (‖planeToC (L (T z))‖ : ℂ))) *
          star (planeToC (L (L_T z)) / (‖planeToC (L (L_T z))‖ : ℂ)) := by ring
    _ = f (T z) * star (planeToC (L (L_T z)) / (‖planeToC (L (L_T z))‖ : ℂ)) := by
        rw [hunit, mul_one]

/-- `SimplePuncture` holds in EVERY free slice chart `C₂` centered at `b`. -/
theorem SimplePuncture.in_chart {S : SmoothVacuumBlackHoleExterior} {Φ : BInt S → ℂ} {b : BInt S}
    (hsp : SimplePuncture S Φ b) {q₂ : S.SliceInt} (hq₂ : qInt S q₂ = b)
    (C₂ : RegularSliceChart S q₂) (hm2 : C₂.m = 1) :
    ∃ (L : Plane ≃L[ℝ] Plane) (c : ℂ), ‖c‖ = 1 ∧
      Tendsto (fun w : Plane =>
        Φ ((C₂.freeChart hm2).symm w) * star (planeToC (L w) / (‖planeToC (L w)‖ : ℂ)))
        (𝓝[≠] (0, 0)) (𝓝 c) := by
  obtain ⟨q₁, hq₁, C₁, hm1, L₁, c, hc, ht⟩ := hsp
  have hmem0 : (0, 0) ∈ (C₂.freeChart hm2).target := by
    change (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 < C₂.δ ^ 2; simp [sq_pos_of_pos C₂.δ_pos]
  have hsym0 : (C₂.freeChart hm2).symm (0, 0) = qInt S q₁ := by
    rw [C₂.freeChart_symm_eq hm2, C₂.sliceMap_zero, hq₂, hq₁]
  have hin0 : (C₂.freeChart hm2).symm (0, 0) ∈ (C₁.freeChart hm1).source := by
    rw [hsym0]
    have h0_tgt : ((0, 0) : Plane) ∈ (C₁.freeChart hm1).target := by
      change (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 < C₁.δ ^ 2; simp [sq_pos_of_pos C₁.δ_pos]
    simpa [C₁.freeChart_symm_eq hm1, C₁.sliceMap_zero] using (C₁.freeChart hm1).map_target h0_tgt
  obtain ⟨L_T, hTd⟩ := freeChart_transition_hasFDerivAt_equiv C₂ hm2 C₁ hm1 hmem0 hin0
  have hT0 : ((C₁.freeChart hm1) ∘ (C₂.freeChart hm2).symm) (0, 0) = (0, 0) := by
    simp only [Function.comp_apply, hsym0, C₁.freeChart_center hm1]
  have ht' := simplePuncture_transfer (f := fun w => Φ ((C₁.freeChart hm1).symm w)) ht hT0 hTd
  refine ⟨L_T.trans L₁, c, hc, ?_⟩
  refine ht'.congr' ?_
  have hopen_pre : IsOpen ((C₂.freeChart hm2).symm ⁻¹' (C₁.freeChart hm1).source ∩ (C₂.freeChart hm2).target) :=
    ((C₂.freeChart hm2).continuousOn_symm.isOpen_inter_preimage (C₂.freeChart hm2).open_target
      (C₁.freeChart hm1).open_source) |> fun h => by rwa [Set.inter_comm] at h
  filter_upwards [nhdsWithin_le_nhds (hopen_pre.mem_nhds ⟨hin0, hmem0⟩)] with w hw
  have hback : (C₁.freeChart hm1).symm (((C₁.freeChart hm1) ∘ (C₂.freeChart hm2).symm) w) =
      (C₂.freeChart hm2).symm w := (C₁.freeChart hm1).left_inv hw.1
  rw [hback]; rfl

/-- Hop a `SimplePuncture` between any two points inside a small disk in a free `RegularSliceChart`
avoiding `b₀`. -/
theorem hop_simple_puncture {S : SmoothVacuumBlackHoleExterior} {b₀ : BInt S}
    {q_c : S.SliceInt} (C : RegularSliceChart S q_c) (hm1 : C.m = 1)
    {r : ℝ} (hr_pos : 0 < r) (hr_lt : r < C.δ)
    (havoid : ∀ w : Plane, ‖planeToC w‖ ≤ r → (C.freeChart hm1).symm w ≠ b₀)
    {w₁ w₂ : Plane} (hw₁ : ‖planeToC w₁‖ < r / 16) (hw₂ : ‖planeToC w₂‖ < r / 16)
    {Φ : BInt S → ℂ} (hΦ_cont : ContinuousOn Φ ({b₀, (C.freeChart hm1).symm w₁}ᶜ))
    (hΦ_norm : ∀ b : BInt S, b ≠ b₀ → b ≠ (C.freeChart hm1).symm w₁ → ‖Φ b‖ = 1)
    (hΦ_sp : SimplePuncture S Φ ((C.freeChart hm1).symm w₁)) :
    ∃ Φ' : BInt S → ℂ,
      ContinuousOn Φ' ({b₀, (C.freeChart hm1).symm w₂}ᶜ) ∧
      (∀ b : BInt S, b ≠ b₀ → b ≠ (C.freeChart hm1).symm w₂ → ‖Φ' b‖ = 1) ∧
      (∀ b : BInt S, b ∉ (C.freeChart hm1).symm '' {w : Plane | ‖planeToC w‖ ≤ r} → Φ' b = Φ b) ∧
      SimplePuncture S Φ' ((C.freeChart hm1).symm w₂) := by
  classical
  by_cases hw_eq : w₁ = w₂
  · subst hw_eq; exact ⟨Φ, hΦ_cont, hΦ_norm, fun _ _ => rfl, hΦ_sp⟩
  -- Chart `C₁` centered at `b₁ = (C.freeChart hm1).symm w₁` to express `SimplePuncture` in `C`'s shifted coords!
  have hw₁_lt : w₁.1 ^ 2 + w₁.2 ^ 2 < C.δ ^ 2 := by
    rw [← planeToC_norm_sq]; exact sq_lt_sq' (by linarith [norm_nonneg (planeToC w₁)]) (by linarith)
  have hw₂_lt : w₂.1 ^ 2 + w₂.2 ^ 2 < C.δ ^ 2 := by
    rw [← planeToC_norm_sq]; exact sq_lt_sq' (by linarith [norm_nonneg (planeToC w₂)]) (by linarith)
  let b₁ : BInt S := (C.freeChart hm1).symm w₁
  let b₂ : BInt S := (C.freeChart hm1).symm w₂
  have hb₂_eq : b₂ = qInt S (C.sliceMap w₂) := C.freeChart_symm_eq hm1 w₂
  have hb₁_mem : b₁ ∈ (C.freeChart hm1).source := (C.freeChart hm1).map_target hw₁_lt
  have hb₂_mem : b₂ ∈ (C.freeChart hm1).source := (C.freeChart hm1).map_target hw₂_lt
  have hb₁_ne_b₂ : b₁ ≠ b₂ := fun h => hw_eq ((C.freeChart hm1).symm.injOn hw₁_lt hw₂_lt h)
  have hb₁_ne_b₀ : b₁ ≠ b₀ := havoid w₁ (by linarith)
  have hb₂_ne_b₀ : b₂ ≠ b₀ := havoid w₂ (by linarith)
  -- Express `SimplePuncture` at `b₁` in shifted `C`-coordinates `z ↦ (C.freeChart hm1).symm (w₁ + z)`!
  obtain ⟨q₁, hq₁, C₁, hm1', L₁, c, hc_norm, ht₁⟩ := hΦ_sp
  have hmem_w1 : w₁ ∈ (C.freeChart hm1).target := hw₁_lt
  have hsym_w1 : (C.freeChart hm1).symm w₁ = qInt S q₁ := hq₁.symm
  have hin_w1 : (C.freeChart hm1).symm w₁ ∈ (C₁.freeChart hm1').source := by
    rw [hsym_w1]
    have h0_tgt : ((0, 0) : Plane) ∈ (C₁.freeChart hm1').target := by
      change (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 < C₁.δ ^ 2; simp [sq_pos_of_pos C₁.δ_pos]
    simpa [C₁.freeChart_symm_eq hm1', C₁.sliceMap_zero] using (C₁.freeChart hm1').map_target h0_tgt
  obtain ⟨L_sh, hTd_sh⟩ := freeChart_transition_hasFDerivAt_equiv C hm1 C₁ hm1' hmem_w1 hin_w1
  have hadd0 : w₁ + (0, 0) = w₁ := add_zero w₁
  let T_sh : Plane → Plane := fun z => (C₁.freeChart hm1') ((C.freeChart hm1).symm (w₁ + z))
  have hTsh0 : T_sh (0, 0) = (0, 0) := by
    dsimp only [T_sh]; rw [hadd0, hsym_w1, C₁.freeChart_center hm1']
  have hTsh_fd : HasFDerivAt T_sh (L_sh : Plane →L[ℝ] Plane) (0, 0) := by
    have hadd : HasFDerivAt (fun z : Plane => w₁ + z) (ContinuousLinearMap.id ℝ Plane) (0, 0) :=
      (hasFDerivAt_id (0, 0)).const_add w₁
    have hTd_sh' : HasFDerivAt ((C₁.freeChart hm1') ∘ (C.freeChart hm1).symm)
        (L_sh : Plane →L[ℝ] Plane) (w₁ + (0, 0)) := by rwa [hadd0]
    simpa [T_sh, Function.comp_def] using hTd_sh'.comp (0, 0) hadd
  have ht_C : Tendsto (fun z : Plane =>
      Φ ((C.freeChart hm1).symm (w₁ + z)) *
        star (planeToC (L₁ (L_sh z)) / (‖planeToC (L₁ (L_sh z))‖ : ℂ)))
      (𝓝[≠] (0, 0)) (𝓝 c) := by
    have h1 := simplePuncture_transfer (f := fun w => Φ ((C₁.freeChart hm1').symm w)) ht₁ hTsh0 hTsh_fd
    refine h1.congr' ?_
    have hopen : IsOpen {z : Plane | w₁ + z ∈ (C.freeChart hm1).target ∧
        (C.freeChart hm1).symm (w₁ + z) ∈ (C₁.freeChart hm1').source} := by
      have hsub : IsOpen ((C.freeChart hm1).symm ⁻¹' (C₁.freeChart hm1').source ∩ (C.freeChart hm1).target) := by
        rw [Set.inter_comm]
        exact (C.freeChart hm1).continuousOn_symm.isOpen_inter_preimage (C.freeChart hm1).open_target
          (C₁.freeChart hm1').open_source
      have hpre := hsub.preimage ((continuous_const : Continuous (fun _ : Plane => w₁)).add continuous_id)
      convert hpre using 1; ext z; simp [and_comm]
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds ⟨hadd0.symm ▸ hmem_w1, hadd0.symm ▸ hin_w1⟩)] with z hz
    have hback : (C₁.freeChart hm1').symm (T_sh z) = (C.freeChart hm1).symm (w₁ + z) :=
      (C₁.freeChart hm1').left_inv hz.2
    rw [hback]
  -- Apply `dipole_map` with radius `r_d := 5 * r / 8`, offset `dw := w₂ - w₁`, and `L := L_sh.trans L₁`!
  let dw : Plane := w₂ - w₁
  have hdw_ne : dw ≠ (0, 0) := sub_ne_zero.mpr (Ne.symm hw_eq)
  have hdw_pos : 0 < ‖planeToC dw‖ := planeToC_norm_pos hdw_ne
  have hdw_lt : ‖planeToC dw‖ < r / 8 := by
    calc ‖planeToC (w₂ - w₁)‖ = ‖planeToC w₂ - planeToC w₁‖ := by rw [map_sub]
      _ ≤ ‖planeToC w₂‖ + ‖planeToC w₁‖ := norm_sub_le _ _
      _ < r / 16 + r / 16 := add_lt_add hw₂ hw₁
      _ = r / 8 := by ring
  let r_d : ℝ := 5 * r / 8
  have hrd_pos : 0 < r_d := by positivity
  have h4dw : 4 * ‖planeToC dw‖ < r_d := by dsimp only [r_d]; linarith
  let L_tot : Plane ≃L[ℝ] Plane := L_sh.trans L₁
  obtain ⟨D, hD_cont, hD_norm, hD_out, hD_zero, u, hu_cont, hu_norm, hD_dw⟩ :=
    dipole_map hrd_pos hdw_pos h4dw L_tot
  -- Define `Φ'` by multiplying by `star (D (w - w₁))` on `(C.freeChart hm1).source` and setting `Φ' b₁ = c`!
  let K_d : Set (BInt S) := (C.freeChart hm1).symm '' {w : Plane | ‖planeToC (w - w₁)‖ ≤ r_d}
  have hKd_sub_r : ∀ w : Plane, ‖planeToC (w - w₁)‖ ≤ r_d → ‖planeToC w‖ ≤ r := fun w hw => by
    calc ‖planeToC w‖ = ‖planeToC (w - w₁) + planeToC w₁‖ := by rw [← map_add, sub_add_cancel]
      _ ≤ ‖planeToC (w - w₁)‖ + ‖planeToC w₁‖ := norm_add_le _ _
      _ ≤ r_d + r / 16 := add_le_add hw hw₁.le
      _ ≤ r := by dsimp only [r_d]; linarith
  have hKd_sub_tgt : {w : Plane | ‖planeToC (w - w₁)‖ ≤ r_d} ⊆ (C.freeChart hm1).target := fun w hw => by
    show w.1 ^ 2 + w.2 ^ 2 < C.δ ^ 2
    rw [← planeToC_norm_sq]
    have hle := hKd_sub_r w hw
    exact sq_lt_sq' (by linarith [norm_nonneg (planeToC w)]) (lt_of_le_of_lt hle hr_lt)
  have hKd_comp : IsCompact K_d := by
    have hball : IsCompact {w : Plane | ‖planeToC (w - w₁)‖ ≤ r_d} := by
      have hsub : {w : Plane | ‖planeToC (w - w₁)‖ ≤ r_d} =
          (fun z => w₁ + z) '' (cToPlane '' Metric.closedBall (0 : ℂ) r_d) := by
        ext w; simp only [Set.mem_ofPred_eq, Set.mem_image, Metric.mem_closedBall, dist_zero_right]
        constructor
        · intro hw
          refine ⟨w - w₁, ⟨planeToC (w - w₁), hw, cToPlane_planeToC _⟩, add_sub_cancel _ _⟩
        · rintro ⟨z, ⟨c₀, hc₀, rfl⟩, rfl⟩
          simpa [add_sub_cancel_left, planeToC_cToPlane] using hc₀
      rw [hsub]
      exact ((isCompact_closedBall (0 : ℂ) r_d).image cToPlane.continuous).image
        (continuous_const.add continuous_id)
    exact hball.image_of_continuousOn ((C.freeChart hm1).continuousOn_symm.mono hKd_sub_tgt)
  have hKd_closed : IsClosed K_d := hKd_comp.isClosed
  let Φ' : BInt S → ℂ := fun b =>
    if b = b₁ then c
    else if b ∈ (C.freeChart hm1).source then Φ b * star (D ((C.freeChart hm1) b - w₁))
    else Φ b
  have hΦ'_out_Kd : ∀ b : BInt S, b ∉ K_d → Φ' b = Φ b := fun b hb => by
    have hne1 : b ≠ b₁ := by
      intro h; apply hb; rw [h]; exact ⟨w₁, by simp [hrd_pos.le], rfl⟩
    dsimp only [Φ']; simp only [hne1, ↓reduceIte]
    split_ifs with hsrc
    · have hge : r_d ≤ ‖planeToC ((C.freeChart hm1) b - w₁)‖ := by
        by_contra hlt; push Not at hlt
        exact hb ⟨(C.freeChart hm1) b, hlt.le, (C.freeChart hm1).left_inv hsrc⟩
      rw [hD_out _ hge, star_one, mul_one]
    · rfl
  have hΦ'_out_r : ∀ b : BInt S, b ∉ (C.freeChart hm1).symm '' {w : Plane | ‖planeToC w‖ ≤ r} →
      Φ' b = Φ b := fun b hb => hΦ'_out_Kd b fun hKd => by
    rcases hKd with ⟨w, hw, rfl⟩
    exact hb ⟨w, hKd_sub_r w hw, rfl⟩
  have hΦ'_norm : ∀ b : BInt S, b ≠ b₀ → b ≠ b₂ → ‖Φ' b‖ = 1 := fun b hb0 hb2 => by
    by_cases h1 : b = b₁
    · subst h1; simpa [Φ'] using hc_norm
    · dsimp only [Φ']; simp only [h1, ↓reduceIte]
      split_ifs with hsrc
      · have hw_ne0 : (C.freeChart hm1) b - w₁ ≠ (0, 0) := by
          intro h0
          have heq : (C.freeChart hm1) b = w₁ := sub_eq_zero.mp h0
          exact h1 (by rw [← (C.freeChart hm1).left_inv hsrc, heq])
        have hw_nedw : (C.freeChart hm1) b - w₁ ≠ dw := by
          intro h0
          have heq : (C.freeChart hm1) b = w₂ := by
            have := eq_add_of_sub_eq h0; simpa [dw] using this
          exact hb2 (by rw [← (C.freeChart hm1).left_inv hsrc, heq])
        rw [norm_mul, norm_star, hΦ_norm b hb0 h1, hD_norm _ hw_ne0 hw_nedw, mul_one]
      · exact hΦ_norm b hb0 h1
  have hΦ'_cont : ContinuousOn Φ' ({b₀, b₂}ᶜ) := by
    intro b hb
    have hb_ne0 : b ≠ b₀ := fun h => hb (Or.inl h)
    have hb_ne2 : b ≠ b₂ := fun h => hb (Or.inr h)
    by_cases h1 : b = b₁
    · -- Continuity of `Φ'` at `b₁`: pull back via `C.freeChart hm1`!
      subst h1
      have hΦ'_at_b1 : Φ' b₁ = c := by simp [Φ']
      refine ContinuousAt.continuousWithinAt ?_
      rw [ContinuousAt, hΦ'_at_b1]
      have hmap : Tendsto (fun x : BInt S => (C.freeChart hm1) x - w₁) (𝓝 b₁) (𝓝 (0, 0)) := by
        have hc : ContinuousAt (fun x : BInt S => (C.freeChart hm1) x - w₁) b₁ :=
          ((C.freeChart hm1).continuousAt hb₁_mem).sub (continuousAt_const (y := w₁))
        have hv : (C.freeChart hm1) b₁ - w₁ = (0, 0) := by
          rw [(C.freeChart hm1).right_inv hw₁_lt, sub_self]; rfl
        rw [ContinuousAt, hv] at hc; exact hc
      have hlim_z : Tendsto (fun z : Plane =>
          if z = (0, 0) then c
          else Φ ((C.freeChart hm1).symm (w₁ + z)) * star (D z)) (𝓝 (0, 0)) (𝓝 c) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hball : ∀ᶠ z in 𝓝 (0, 0), ‖planeToC z‖ < ‖planeToC dw‖ / 4 := by
          have hc : ContinuousAt (fun z : Plane => ‖planeToC z‖) (0, 0) :=
            planeToC.continuous.norm.continuousAt
          exact hc.eventually (Iio_mem_nhds (by
            change ‖planeToC 0‖ < ‖planeToC dw‖ / 4; rw [map_zero, norm_zero]; positivity))
        have ht_eps := Metric.tendsto_nhds.mp ht_C ε hε
        rw [eventually_nhdsWithin_iff] at ht_eps
        filter_upwards [hball, ht_eps] with z hz_ball hz_eps
        by_cases hz0 : z = (0, 0)
        · simp [hz0, hε]
        · simp only [hz0, ↓reduceIte, hD_zero z hz0 hz_ball.le]
          exact hz_eps hz0
      have hcomp := hlim_z.comp hmap
      refine hcomp.congr' ?_
      filter_upwards [(C.freeChart hm1).open_source.mem_nhds hb₁_mem] with x hx
      by_cases hx1 : x = b₁
      · subst hx1
        have h0 : (C.freeChart hm1) b₁ - w₁ = (0, 0) := by
          rw [(C.freeChart hm1).right_inv hw₁_lt, sub_self]; rfl
        simp [Function.comp_apply, h0, Φ']
      · have hne0 : (C.freeChart hm1) x - w₁ ≠ (0, 0) := by
          intro h0; exact hx1 (by rw [← (C.freeChart hm1).left_inv hx, sub_eq_zero.mp h0])
        simp only [Function.comp_apply, hne0, Φ', hx1, hx, ↓reduceIte]
        rw [add_sub_cancel, (C.freeChart hm1).left_inv hx]
    · by_cases hKd : b ∈ K_d
      · -- `b ∈ K_d \ {b₀, b₁, b₂}`: lies in open `(C.freeChart hm1).source \ {b₀, b₁, b₂}`!
        have hb_src : b ∈ (C.freeChart hm1).source := by
          rcases hKd with ⟨w, hw, rfl⟩; exact (C.freeChart hm1).map_target (hKd_sub_tgt hw)
        have hopen : IsOpen ((C.freeChart hm1).source \ {b₀, b₁, b₂}) :=
          (C.freeChart hm1).open_source.sdiff
            (isClosed_singleton.union (isClosed_singleton.union isClosed_singleton))
        have hb_in : b ∈ (C.freeChart hm1).source \ {b₀, b₁, b₂} :=
          ⟨hb_src, fun h => by rcases h with h | h | h; exact hb_ne0 h; exact h1 h; exact hb_ne2 h⟩
        have hΦ_at : ContinuousAt Φ b :=
          hΦ_cont.continuousAt ((isClosed_singleton.union isClosed_singleton).isOpen_compl.mem_nhds
            (fun h => h.elim hb_ne0 h1))
        have hD_at : ContinuousAt (fun x => star (D ((C.freeChart hm1) x - w₁))) b := by
          have hw_ne0 : (C.freeChart hm1) b - w₁ ≠ (0, 0) := by
            intro h0; exact h1 (by rw [← (C.freeChart hm1).left_inv hb_src, sub_eq_zero.mp h0])
          have hw_nedw : (C.freeChart hm1) b - w₁ ≠ dw := by
            intro h0
            have heq : (C.freeChart hm1) b = w₂ := by have := eq_add_of_sub_eq h0; simpa [dw] using this
            exact hb_ne2 (by rw [← (C.freeChart hm1).left_inv hb_src, heq])
          have hDc : ContinuousAt D ((C.freeChart hm1) b - w₁) :=
            hD_cont.continuousAt ((isClosed_singleton.union isClosed_singleton).isOpen_compl.mem_nhds
              (fun h => h.elim hw_ne0 hw_nedw))
          have hsub_at : ContinuousAt (fun x : BInt S => (C.freeChart hm1) x - w₁) b :=
            ((C.freeChart hm1).continuousAt hb_src).sub (continuousAt_const (y := w₁))
          exact continuous_star.continuousAt.comp
            (ContinuousAt.comp (g := D) (f := fun x : BInt S => (C.freeChart hm1) x - w₁) hDc hsub_at)
        refine ((hΦ_at.mul hD_at).congr ?_).continuousWithinAt
        filter_upwards [hopen.mem_nhds hb_in] with x hx
        have hx1 : x ≠ b₁ := fun h => hx.2 (Or.inr (Or.inl h))
        simp [Φ', hx1, hx.1]
      · -- `b ∈ K_dᶜ \ {b₀, b₁, b₂}`: `Φ' = Φ` on the open neighborhood `K_dᶜ`!
        have hΦ_at : ContinuousAt Φ b :=
          hΦ_cont.continuousAt ((isClosed_singleton.union isClosed_singleton).isOpen_compl.mem_nhds
            (fun h => h.elim hb_ne0 h1))
        refine (hΦ_at.congr ?_).continuousWithinAt
        filter_upwards [hKd_closed.isOpen_compl.mem_nhds hKd] with x hx
        exact (hΦ'_out_Kd x hx).symm
  -- Finally prove `SimplePuncture S Φ' b₂`!
  have hΦ'_sp : SimplePuncture S Φ' b₂ := by
    let q₂ : S.SliceInt := C.sliceMap w₂
    have hq₂_reg : q₂ ∈ sliceIntReg S := C.sliceMap_regular w₂ hw₂_lt
    obtain ⟨C₂⟩ := regularSliceChart_exists S hq₂_reg
    have hm2 : C₂.m = 1 := by
      rw [C₂.m_eq_one_iff]
      intro θ₁ θ₂ hfix
      obtain ⟨k, p, q, h1, h2, _⟩ := (C.tube_inj θ₁ θ₂ w₂ w₂ hw₂_lt hw₂_lt).mp hfix
      have hk0 : k.1 = 0 := by omega
      exact ⟨p, q, by simpa [hk0] using h1, by simpa [hk0] using h2⟩
    have hmem0 : (0, 0) ∈ (C₂.freeChart hm2).target := by
      change (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 < C₂.δ ^ 2; simp [sq_pos_of_pos C₂.δ_pos]
    have hsym0_b2 : (C₂.freeChart hm2).symm (0, 0) = b₂ := by
      rw [C₂.freeChart_symm_eq hm2, C₂.sliceMap_zero, ← hb₂_eq]
    have hin0 : (C₂.freeChart hm2).symm (0, 0) ∈ (C.freeChart hm1).source := by
      rw [hsym0_b2]; exact hb₂_mem
    obtain ⟨L_T, hTd⟩ := freeChart_transition_hasFDerivAt_equiv C₂ hm2 C hm1 hmem0 hin0
    let T₂ : Plane → Plane := fun z => ((C.freeChart hm1) ((C₂.freeChart hm2).symm z)) - w₂
    have hT20 : T₂ (0, 0) = (0, 0) := by
      dsimp only [T₂]; rw [hsym0_b2, (C.freeChart hm1).right_inv hw₂_lt, sub_self]; rfl
    have hT2d : HasFDerivAt T₂ (L_T : Plane →L[ℝ] Plane) (0, 0) := hTd.sub_const w₂
    let pos : Bool := !decide (0 < detPlane (L_tot : Plane →L[ℝ] Plane))
    let L_final : Plane ≃L[ℝ] Plane := if pos then L_T.trans conjPlaneEquiv else L_T
    let c₂ : ℂ := Φ b₂ * star (u dw)
    have hc₂_norm : ‖c₂‖ = 1 := by
      rw [norm_mul, norm_star, hΦ_norm b₂ hb₂_ne_b₀ hb₁_ne_b₂.symm, hu_norm, mul_one]
    refine ⟨q₂, hb₂_eq.symm, C₂, hm2, L_final, c₂, hc₂_norm, ?_⟩
    -- Near `0` in `C₂`, `Φ'((C₂.freeChart hm2).symm z) = Φ(...) * star (u (dw + T₂ z)) * star (unitDir pos (T₂ z))`!
    have hΦ_lim : Tendsto (fun z : Plane => Φ ((C₂.freeChart hm2).symm z)) (𝓝[≠] (0, 0)) (𝓝 (Φ b₂)) := by
      have hΦ_at : ContinuousAt Φ b₂ :=
        hΦ_cont.continuousAt ((isClosed_singleton.union isClosed_singleton).isOpen_compl.mem_nhds
          (fun h => h.elim hb₂_ne_b₀ hb₁_ne_b₂.symm))
      have hsym_at : ContinuousAt (C₂.freeChart hm2).symm (0, 0) :=
        (C₂.freeChart hm2).continuousOn_symm.continuousAt ((C₂.freeChart hm2).open_target.mem_nhds hmem0)
      have hcomp : ContinuousAt (fun z : Plane => Φ ((C₂.freeChart hm2).symm z)) (0, 0) :=
        (hsym0_b2 ▸ hΦ_at).comp hsym_at
      simpa [hsym0_b2] using hcomp.tendsto.mono_left (nhdsWithin_le_nhds (s := {((0, 0) : Plane)}ᶜ))
    have hu_lim : Tendsto (fun z : Plane => star (u (dw + T₂ z))) (𝓝[≠] (0, 0)) (𝓝 (star (u dw))) := by
      have h1 : ContinuousAt (fun z : Plane => dw + T₂ z) (0, 0) :=
        continuousAt_const.add hT2d.continuousAt
      have hdw0 : dw + T₂ (0, 0) = dw := by rw [hT20]; exact add_zero dw
      have hu_at : ContinuousAt u (dw + T₂ (0, 0)) := by rwa [hdw0]
      have h2 : ContinuousAt (fun z : Plane => star (u (dw + T₂ z))) (0, 0) :=
        continuous_star.continuousAt.comp
          (ContinuousAt.comp (g := u) (f := fun z : Plane => dw + T₂ z) hu_at h1)
      simpa [hdw0] using h2.tendsto.mono_left (nhdsWithin_le_nhds (s := {((0, 0) : Plane)}ᶜ))
    -- Cancellation of `star (unitDir pos (T₂ z)) * star (planeToC (L_final z) / ‖...‖)`:
    have hdir_lim : Tendsto (fun z : Plane =>
        star (unitDir pos (T₂ z)) * star (planeToC (L_final z) / (‖planeToC (L_final z)‖ : ℂ)))
        (𝓝[≠] (0, 0)) (𝓝 1) := by
      cases hpos : pos
      · have hLf : L_final = L_T := by simp [L_final, hpos]
        rw [hLf]
        have hcan := dipole_cancel hT20 hT2d
        refine hcan.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z _
        simp [unitDir]
      · have hLf : L_final = L_T.trans conjPlaneEquiv := by simp [L_final, hpos]
        rw [hLf]
        have hcan := continuous_star.continuousAt.tendsto.comp (dipole_cancel hT20 hT2d)
        rw [star_one] at hcan
        refine hcan.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z _
        change star ((planeToC (T₂ z) / (‖planeToC (T₂ z)‖ : ℂ)) *
            star (planeToC (L_T z) / (‖planeToC (L_T z)‖ : ℂ))) =
          star (unitDir true (T₂ z)) *
            star (planeToC (conjPlane (L_T z)) / (‖planeToC (conjPlane (L_T z))‖ : ℂ))
        simp only [unitDir, ↓reduceIte, planeToC_conjPlane, norm_star, star_mul', star_div₀,
          star_star]
        simp only [Complex.star_def, Complex.conj_ofReal]
    have hprod := (hΦ_lim.mul hu_lim).mul hdir_lim
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    -- Show on a punctured neighborhood of `(0, 0)` that `Φ'((C₂.freeChart hm2).symm z)` equals the product!
    have hopen : IsOpen {z : Plane | z ∈ (C₂.freeChart hm2).target ∧
        (C₂.freeChart hm2).symm z ∈ (C.freeChart hm1).source ∧
        (C₂.freeChart hm2).symm z ≠ b₁ ∧
        ‖planeToC (T₂ z)‖ < ‖planeToC dw‖ / 4} := by
      have h1 : IsOpen ((C₂.freeChart hm2).target ∩ (C₂.freeChart hm2).symm ⁻¹' (C.freeChart hm1).source) :=
        (C₂.freeChart hm2).continuousOn_symm.isOpen_inter_preimage (C₂.freeChart hm2).open_target
          (C.freeChart hm1).open_source
      have h2 : IsOpen ((C₂.freeChart hm2).target ∩ (C₂.freeChart hm2).symm ⁻¹' {b₁}ᶜ) :=
        (C₂.freeChart hm2).continuousOn_symm.isOpen_inter_preimage (C₂.freeChart hm2).open_target
          isClosed_singleton.isOpen_compl
      have h3 : IsOpen {z : Plane | z ∈ (C₂.freeChart hm2).target ∧
          (C₂.freeChart hm2).symm z ∈ (C.freeChart hm1).source ∧
          ‖planeToC (T₂ z)‖ < ‖planeToC dw‖ / 4} := by
        have hc : ContinuousOn (fun z => ‖planeToC (T₂ z)‖)
            ((C₂.freeChart hm2).target ∩ (C₂.freeChart hm2).symm ⁻¹' (C.freeChart hm1).source) :=
          planeToC.continuous.norm.continuousOn.comp
            ((((C.freeChart hm1).continuousOn.comp
              ((C₂.freeChart hm2).continuousOn_symm.mono Set.inter_subset_left)
              (fun z hz => hz.2)).sub continuousOn_const))
            (fun _ _ => Set.mem_univ _)
        have ho := hc.isOpen_inter_preimage h1 (isOpen_Iio (a := ‖planeToC dw‖ / 4))
        convert ho using 1; ext z
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio, Set.mem_ofPred_eq, and_assoc]
      convert (h1.inter h2).inter h3 using 1; ext z
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff,
        Set.mem_ofPred_eq]
      tauto
    have h0_mem : (0, 0) ∈ {z : Plane | z ∈ (C₂.freeChart hm2).target ∧
        (C₂.freeChart hm2).symm z ∈ (C.freeChart hm1).source ∧
        (C₂.freeChart hm2).symm z ≠ b₁ ∧
        ‖planeToC (T₂ z)‖ < ‖planeToC dw‖ / 4} := by
      refine ⟨hmem0, hin0, ?_, ?_⟩
      · rw [hsym0_b2]; exact hb₁_ne_b₂.symm
      · rw [hT20]; change ‖planeToC 0‖ < ‖planeToC dw‖ / 4; rw [map_zero, norm_zero]; positivity
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds h0_mem), self_mem_nhdsWithin] with z hz hz_ne
    have hT2_ne : T₂ z ≠ (0, 0) := by
      intro h0
      have heq : (C.freeChart hm1) ((C₂.freeChart hm2).symm z) = w₂ := sub_eq_zero.mp h0
      have hbz : (C₂.freeChart hm2).symm z = b₂ := by
        rw [← (C.freeChart hm1).left_inv hz.2.1, heq]
      exact hz_ne ((C₂.freeChart hm2).symm.injOn hz.1 hmem0 (hbz.trans hsym0_b2.symm))
    have harg_eq : (C.freeChart hm1) ((C₂.freeChart hm2).symm z) - w₁ = dw + T₂ z := by
      dsimp only [dw, T₂]; ext <;> simp
    have hD_val : D (dw + T₂ z) = u (dw + T₂ z) * unitDir pos (T₂ z) := by
      have hsub : (dw + T₂ z) - dw = T₂ z := add_sub_cancel_left dw (T₂ z)
      have hne_dw : dw + T₂ z ≠ dw := fun h => hT2_ne (by rw [← hsub, h, sub_self]; rfl)
      have h := hD_dw (dw + T₂ z) hne_dw (by rw [hsub]; exact hz.2.2.2.le)
      rwa [hsub] at h
    dsimp only [Φ']
    simp only [hz.2.2.1, hz.2.1, ↓reduceIte, harg_eq, hD_val, star_mul']
    ring
  exact ⟨Φ', hΦ'_cont, hΦ'_norm, hΦ'_out_r, hΦ'_sp⟩

/-- Removing a point `x₀` from a connected set `A` in a `T2Space` leaves `A \ {x₀}` connected
whenever `x₀` has an open neighborhood `U` with `U \ {x₀} ⊆ A` and `U \ {x₀}` connected. -/
private lemma isConnected_sdiff_singleton_of_punctured_nhds {X : Type*} [TopologicalSpace X] [T2Space X]
    {A U : Set X} {x₀ : X} (hA : IsConnected A) (hUo : IsOpen U) (hxU : x₀ ∈ U)
    (hUsub : U \ {x₀} ⊆ A) (hUpunc : IsConnected (U \ {x₀})) :
    IsConnected (A \ {x₀}) := by
  refine ⟨hUpunc.nonempty.mono (fun x hx => ⟨hUsub hx, hx.2⟩), ?_⟩
  intro V₁ V₂ hV₁o hV₂o hcov hne₁ hne₂
  have hU_cov : U \ {x₀} ⊆ V₁ ∪ V₂ := fun x hx => hcov ⟨hUsub hx, hx.2⟩
  by_cases hU1 : ((U \ {x₀}) ∩ V₁).Nonempty
  · by_cases hU2 : ((U \ {x₀}) ∩ V₂).Nonempty
    · obtain ⟨y, hyU, hy1, hy2⟩ := hUpunc.isPreconnected V₁ V₂ hV₁o hV₂o hU_cov hU1 hU2
      exact ⟨y, ⟨hUsub hyU, hyU.2⟩, hy1, hy2⟩
    · have hdisjU2 : ∀ x ∈ U \ {x₀}, x ∉ V₂ := fun x hx h2 => hU2 ⟨x, hx, h2⟩
      have hV2_open : IsOpen (V₂ \ {x₀}) := hV₂o.inter isClosed_singleton.isOpen_compl
      have hA_cov : A ⊆ (V₁ ∪ U) ∪ (V₂ \ {x₀}) := fun x hx => by
        by_cases hx0 : x = x₀
        · exact Or.inl (Or.inr (hx0 ▸ hxU))
        · rcases hcov ⟨hx, hx0⟩ with h1 | h2
          · exact Or.inl (Or.inl h1)
          · exact Or.inr ⟨h2, hx0⟩
      obtain ⟨z₁, hz₁A, hz₁1⟩ := hne₁
      obtain ⟨z₂, hz₂A, hz₂2⟩ := hne₂
      obtain ⟨y, hyA, hyL, hyR⟩ := hA.isPreconnected (V₁ ∪ U) (V₂ \ {x₀}) (hV₁o.union hUo) hV2_open hA_cov
        ⟨z₁, hz₁A.1, Or.inl hz₁1⟩ ⟨z₂, hz₂A.1, hz₂2, hz₂A.2⟩
      rcases hyL with hy1 | hyU
      · exact ⟨y, ⟨hyA, hyR.2⟩, hy1, hyR.1⟩
      · exact False.elim (hdisjU2 y ⟨hyU, hyR.2⟩ hyR.1)
  · have hdisjU1 : ∀ x ∈ U \ {x₀}, x ∉ V₁ := fun x hx h1 => hU1 ⟨x, hx, h1⟩
    have hV1_open : IsOpen (V₁ \ {x₀}) := hV₁o.inter isClosed_singleton.isOpen_compl
    have hA_cov : A ⊆ (V₁ \ {x₀}) ∪ (V₂ ∪ U) := fun x hx => by
      by_cases hx0 : x = x₀
      · exact Or.inr (Or.inr (hx0 ▸ hxU))
      · rcases hcov ⟨hx, hx0⟩ with h1 | h2
        · exact Or.inl ⟨h1, hx0⟩
        · exact Or.inr (Or.inl h2)
    obtain ⟨z₁, hz₁A, hz₁1⟩ := hne₁
    obtain ⟨z₂, hz₂A, hz₂2⟩ := hne₂
    obtain ⟨y, hyA, hyL, hyR⟩ := hA.isPreconnected (V₁ \ {x₀}) (V₂ ∪ U) hV1_open (hV₂o.union hUo) hA_cov
      ⟨z₁, hz₁A.1, hz₁1, hz₁A.2⟩ ⟨z₂, hz₂A.1, Or.inl hz₂2⟩
    rcases hyR with hy2 | hyU
    · exact ⟨y, ⟨hyA, hyL.2⟩, hyL.1, hy2⟩
    · exact False.elim (hdisjU1 y ⟨hyU, hyL.2⟩ hyL.1)

/-- Adjust `E.stripMonopoleOnBInt` (or its complex conjugate) inside the disk `‖u‖ ≤ 1/4`
to match any prescribed linear direction map `u ↦ planeToC (L_E u) / ‖planeToC (L_E u)‖`
near `E.mapInt (0, 0)`, while remaining identically `1` outside the closed asymptotic strip. -/
private lemma exists_endStrip_monopole_cancel {S : SmoothVacuumBlackHoleExterior} {M_thr : ℝ}
    (E : EndStripData S M_thr) (L_E : Plane ≃L[ℝ] Plane) :
    ∃ M_adj : BInt S → ℂ,
      ContinuousOn M_adj ({E.mapInt (0, 0)}ᶜ) ∧
      (∀ x : BInt S, x ≠ E.mapInt (0, 0) → ‖M_adj x‖ = 1) ∧
      (∀ x : BInt S, x ∉ E.mapInt '' {u : Plane | -1 ≤ u.1 ∧ |u.2| ≤ 1} → M_adj x = 1) ∧
      (∀ u : Plane, u ≠ (0, 0) → ‖planeToC u‖ ≤ 1 / 16 →
        M_adj (E.openChart.symm u) = planeToC (L_E u) / (‖planeToC (L_E u)‖ : ℂ)) := by
  classical
  let b_E : BInt S := E.mapInt (0, 0)
  have hE0_symm : E.openChart.symm (0, 0) = b_E := E.openChart_symm (0, 0) (by norm_num) (by norm_num)
  have hdet_ne : detPlane (L_E : Plane →L[ℝ] Plane) ≠ 0 := detPlane_ne_zero_of_equiv L_E
  have hu_mem_tgt : ∀ u : Plane, ‖planeToC u‖ ≤ 1 / 4 → u ∈ E.openChart.target := fun u hu => by
    rw [E.openChart_target]
    have hsq := planeToC_norm_sq u
    have h1 : |u.1| ≤ 1 / 4 :=
      abs_le_of_sq_le_sq (by nlinarith [sq_nonneg u.2, norm_nonneg (planeToC u), hu]) (by norm_num)
    have h2 : |u.2| ≤ 1 / 4 :=
      abs_le_of_sq_le_sq (by nlinarith [sq_nonneg u.1, norm_nonneg (planeToC u), hu]) (by norm_num)
    exact ⟨by linarith [(abs_le.mp h1).1], by linarith⟩
  have hK14_closed : IsClosed (E.openChart.symm '' {u : Plane | ‖planeToC u‖ ≤ 1 / 4}) := by
    have hball : IsCompact {u : Plane | ‖planeToC u‖ ≤ 1 / 4} := by
      have heq : {u : Plane | ‖planeToC u‖ ≤ 1 / 4} = cToPlane '' Metric.closedBall (0 : ℂ) (1 / 4) := by
        ext u; simp only [Set.mem_ofPred_eq, Set.mem_image, Metric.mem_closedBall, dist_zero_right]
        exact ⟨fun hu => ⟨planeToC u, hu, cToPlane_planeToC u⟩, by rintro ⟨c, hc, rfl⟩; rwa [planeToC_cToPlane]⟩
      rw [heq]; exact (isCompact_closedBall (0 : ℂ) (1 / 4)).image cToPlane.continuous
    exact (hball.image_of_continuousOn (E.openChart.continuousOn_symm.mono hu_mem_tgt)).isClosed
  have hK14_sub_strip : E.openChart.symm '' {u : Plane | ‖planeToC u‖ ≤ 1 / 4} ⊆
      E.mapInt '' {u : Plane | -1 ≤ u.1 ∧ |u.2| ≤ 1} := by
    rintro _ ⟨u, hu, rfl⟩
    have hu' : ‖planeToC u‖ ≤ 1 / 4 := hu
    have hsq := planeToC_norm_sq u
    have h1 : |u.1| ≤ 1 / 4 :=
      abs_le_of_sq_le_sq (by nlinarith [sq_nonneg u.2, norm_nonneg (planeToC u), hu']) (by norm_num)
    have h2 : |u.2| ≤ 1 / 4 :=
      abs_le_of_sq_le_sq (by nlinarith [sq_nonneg u.1, norm_nonneg (planeToC u), hu']) (by norm_num)
    exact ⟨u, ⟨by linarith [(abs_le.mp h1).1], by linarith⟩,
      (E.openChart_symm u (by linarith [(abs_le.mp h1).1]) (by linarith)).symm⟩
  have hΨ_ex : ∃ (useStar : Bool) (Ψ : Plane → ℂ),
      ContinuousOn Ψ ({(0, 0)}ᶜ) ∧
      (∀ u : Plane, u ≠ (0, 0) → ‖Ψ u‖ = 1) ∧
      (∀ u : Plane, u ≠ (0, 0) → ‖planeToC u‖ ≤ 1 / 16 →
        Ψ u = planeToC (L_E u) / (‖planeToC (L_E u)‖ : ℂ)) ∧
      (∀ u : Plane, 3 / 16 ≤ ‖planeToC u‖ → ‖planeToC u‖ ≤ 1 / 4 →
        Ψ u = if useStar then star (stripMonopoleMap u) else stripMonopoleMap u) := by
    rcases lt_or_gt_of_ne hdet_ne with hneg | hpos
    · let L₁ : Plane →L[ℝ] Plane := -(conjPlane.comp (L_E : Plane →L[ℝ] Plane))
      have hdet₁ : 0 < detPlane L₁ := by
        have : detPlane L₁ = -detPlane (L_E : Plane →L[ℝ] Plane) := by
          simp [detPlane, L₁, conjPlane]; ring
        linarith
      obtain ⟨P, hP_cont, hP0, hP1, hP_ne⟩ := gl2_pos_path_to_id L₁ hdet₁
      let s : Plane → ℝ := fun u => clamp01 (8 * (‖planeToC u‖ - 1 / 16))
      let Ψ : Plane → ℂ := fun u => -star (P (s u) u / (‖P (s u) u‖ : ℂ))
      refine ⟨true, Ψ, ?_, ?_, ?_, ?_⟩
      · intro u hu
        have hne : P (s u) u ≠ 0 := hP_ne (s u) (clamp01_mem _) u hu
        have hP_at : ContinuousAt (fun v => P (s v) v) u :=
          hP_cont.continuousAt.comp
            ((continuous_clamp01.comp (continuous_const.mul (planeToC.continuous.norm.sub continuous_const))).continuousAt.prodMk continuousAt_id)
        exact (hP_at.div (Complex.continuous_ofReal.continuousAt.comp hP_at.norm)
          (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne))).star.neg.continuousWithinAt
      · intro u hu
        have hne : P (s u) u ≠ 0 := hP_ne (s u) (clamp01_mem _) u hu
        dsimp only [Ψ]
        rw [norm_neg, norm_star, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr hne)]
      · intro u _ hle
        have hs0 : s u = 0 := clamp01_of_le_zero (by linarith)
        dsimp only [Ψ]; rw [hs0, hP0]
        have hL1 : planeToC (L₁ u) = -star (planeToC (L_E u)) := by
          change planeToC (-(conjPlane (L_E u))) = _
          rw [map_neg, planeToC_conjPlane]
        rw [hL1, norm_neg, norm_star, neg_div, star_neg, neg_neg, star_div₀, star_star,
          Complex.star_def, Complex.conj_ofReal]
      · intro u hge hle
        have hu_ne : u ≠ (0, 0) := fun h => by
          rw [h, show planeToC (0, 0) = 0 from map_zero planeToC, norm_zero] at hge; norm_num at hge
        have hs1 : s u = 1 := clamp01_of_one_le (by linarith)
        dsimp only [Ψ]; simp only [hs1, hP1, ↓reduceIte, stripMonopoleMap_near_zero hu_ne hle]
        rw [neg_div, star_neg]
    · let L₁ : Plane →L[ℝ] Plane := -(L_E : Plane →L[ℝ] Plane)
      have hdet₁ : 0 < detPlane L₁ := by
        have : detPlane L₁ = detPlane (L_E : Plane →L[ℝ] Plane) := by simp [detPlane, L₁]
        linarith
      obtain ⟨P, hP_cont, hP0, hP1, hP_ne⟩ := gl2_pos_path_to_id L₁ hdet₁
      let s : Plane → ℝ := fun u => clamp01 (8 * (‖planeToC u‖ - 1 / 16))
      let Ψ : Plane → ℂ := fun u => -(P (s u) u / (‖P (s u) u‖ : ℂ))
      refine ⟨false, Ψ, ?_, ?_, ?_, ?_⟩
      · intro u hu
        have hne : P (s u) u ≠ 0 := hP_ne (s u) (clamp01_mem _) u hu
        have hP_at : ContinuousAt (fun v => P (s v) v) u :=
          hP_cont.continuousAt.comp
            ((continuous_clamp01.comp (continuous_const.mul (planeToC.continuous.norm.sub continuous_const))).continuousAt.prodMk continuousAt_id)
        exact (hP_at.div (Complex.continuous_ofReal.continuousAt.comp hP_at.norm)
          (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne))).neg.continuousWithinAt
      · intro u hu
        have hne : P (s u) u ≠ 0 := hP_ne (s u) (clamp01_mem _) u hu
        dsimp only [Ψ]
        rw [norm_neg, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr hne)]
      · intro u _ hle
        have hs0 : s u = 0 := clamp01_of_le_zero (by linarith)
        dsimp only [Ψ]; rw [hs0, hP0]
        have hL1 : planeToC (L₁ u) = -planeToC (L_E u) := by
          change planeToC (-(L_E u)) = _; rw [map_neg]
        rw [hL1, norm_neg, neg_div, neg_neg]
      · intro u hge hle
        have hu_ne : u ≠ (0, 0) := fun h => by
          rw [h, show planeToC (0, 0) = 0 from map_zero planeToC, norm_zero] at hge; norm_num at hge
        have hs1 : s u = 1 := clamp01_of_one_le (by linarith)
        dsimp only [Ψ]
        simp only [hs1, hP1, Bool.false_eq_true, ↓reduceIte, stripMonopoleMap_near_zero hu_ne hle, neg_div]
  obtain ⟨useStar, Ψ, hΨ_cont, hΨ_norm, hΨ_zero, hΨ_ann⟩ := hΨ_ex
  let M_base : BInt S → ℂ := fun x =>
    if useStar then star (E.stripMonopoleOnBInt x) else E.stripMonopoleOnBInt x
  let M_adj : BInt S → ℂ := fun x =>
    if x ∈ E.openChart.symm '' {u : Plane | ‖planeToC u‖ ≤ 1 / 4} then Ψ (E.openChart x)
    else M_base x
  have hM_base_cont : ContinuousOn M_base ({b_E}ᶜ) := by
    cases useStar
    · exact E.stripMonopoleOnBInt_continuousOn
    · exact continuous_star.comp_continuousOn E.stripMonopoleOnBInt_continuousOn
  have hM_base_norm : ∀ x : BInt S, ‖M_base x‖ = 1 := fun x => by
    dsimp only [M_base]; split_ifs
    · rw [norm_star]; exact E.stripMonopoleOnBAll_norm _
    · exact E.stripMonopoleOnBAll_norm _
  have hM_agree_ann : ∀ x ∈ E.openChart.source,
      3 / 16 ≤ ‖planeToC (E.openChart x)‖ → ‖planeToC (E.openChart x)‖ ≤ 1 / 4 →
      Ψ (E.openChart x) = M_base x := by
    intro x hx hge hle
    rw [hΨ_ann _ hge hle]
    have hsq := planeToC_norm_sq (E.openChart x)
    have h1 : |(E.openChart x).1| ≤ 1 / 4 :=
      abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (E.openChart x).2, norm_nonneg (planeToC (E.openChart x)), hle]) (by norm_num)
    have h2 : |(E.openChart x).2| ≤ 1 / 4 :=
      abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (E.openChart x).1, norm_nonneg (planeToC (E.openChart x)), hle]) (by norm_num)
    have hxeq : x = E.mapInt (E.openChart x) := by
      change x = qInt S (E.slicePt (E.openChart x))
      rw [← E.openChart_symm _ (by linarith [(abs_le.mp h1).1]) (by linarith), E.openChart.left_inv hx]
    have hst : E.stripMonopoleOnBInt x = stripMonopoleMap (E.openChart x) :=
      calc E.stripMonopoleOnBInt x
          = E.stripMonopoleOnBInt (E.mapInt (E.openChart x)) := congrArg E.stripMonopoleOnBInt hxeq
        _ = E.stripMonopoleOnBAll (E.mapAll (E.openChart x)) := rfl
        _ = stripMonopoleMap (E.openChart x) :=
            E.stripMonopoleOnBAll_on_strip (by linarith [(abs_le.mp h1).1]) (by linarith)
    dsimp only [M_base]; rw [hst]
  refine ⟨M_adj, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hx_ne : x ≠ b_E := hx
    by_cases hK : x ∈ E.openChart.symm '' {u : Plane | ‖planeToC u‖ ≤ 1 / 4}
    · rcases hK with ⟨u, hu, rfl⟩
      have hu_tgt : u ∈ E.openChart.target := hu_mem_tgt u hu
      have hx_src : E.openChart.symm u ∈ E.openChart.source := E.openChart.map_target hu_tgt
      have hu_ne : u ≠ (0, 0) := fun h => hx_ne (by rw [h, hE0_symm])
      by_cases hlt : ‖planeToC u‖ < 1 / 4
      · have hopen : IsOpen (E.openChart.source ∩ E.openChart ⁻¹' {v : Plane | ‖planeToC v‖ < 1 / 4}) :=
          E.openChart.continuousOn.isOpen_inter_preimage E.openChart.open_source
            (isOpen_lt planeToC.continuous.norm continuous_const)
        have hΨ_at : ContinuousAt (fun y => Ψ (E.openChart y)) (E.openChart.symm u) :=
          (hΨ_cont.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds
            (by rwa [E.openChart.right_inv hu_tgt]))).comp (E.openChart.continuousAt hx_src)
        refine (hΨ_at.congr ?_).continuousWithinAt
        filter_upwards [hopen.mem_nhds ⟨hx_src, Set.mem_preimage.mpr (by
          show ‖planeToC (E.openChart (E.openChart.symm u))‖ < 1 / 4
          rwa [E.openChart.right_inv hu_tgt])⟩] with y hy
        have hy2 : ‖planeToC (E.openChart y)‖ < 1 / 4 := hy.2
        have hyK : y ∈ E.openChart.symm '' {v : Plane | ‖planeToC v‖ ≤ 1 / 4} :=
          ⟨E.openChart y, hy2.le, E.openChart.left_inv hy.1⟩
        dsimp only [M_adj]; simp only [hyK, ↓reduceIte]
      · have hu' : ‖planeToC u‖ ≤ 1 / 4 := hu
        have hge : 3 / 16 < ‖planeToC u‖ := by linarith
        have hopen : IsOpen (E.openChart.source ∩ E.openChart ⁻¹' {v : Plane | 3 / 16 < ‖planeToC v‖}) :=
          E.openChart.continuousOn.isOpen_inter_preimage E.openChart.open_source
            (isOpen_lt continuous_const planeToC.continuous.norm)
        have hMb_at : ContinuousAt M_base (E.openChart.symm u) :=
          hM_base_cont.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds hx_ne)
        refine (hMb_at.congr ?_).continuousWithinAt
        filter_upwards [hopen.mem_nhds ⟨hx_src, Set.mem_preimage.mpr (by
          show 3 / 16 < ‖planeToC (E.openChart (E.openChart.symm u))‖
          rwa [E.openChart.right_inv hu_tgt])⟩] with y hy
        dsimp only [M_adj]
        split_ifs with hyK
        · rcases hyK with ⟨v, hv, hvy⟩
          have hv' : ‖planeToC v‖ ≤ 1 / 4 := hv
          have hy2 : 3 / 16 < ‖planeToC (E.openChart y)‖ := hy.2
          exact (hM_agree_ann y hy.1 hy2.le
            (by rw [← hvy, E.openChart.right_inv (hu_mem_tgt v hv')]; exact hv')).symm
        · rfl
    · have hMb_at : ContinuousAt M_base x :=
        hM_base_cont.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds hx_ne)
      refine (hMb_at.congr ?_).continuousWithinAt
      filter_upwards [hK14_closed.isOpen_compl.mem_nhds hK] with y hy
      have hy' : y ∉ E.openChart.symm '' {u : Plane | ‖planeToC u‖ ≤ 1 / 4} := hy
      dsimp only [M_adj]; simp only [hy', ↓reduceIte]
  · intro x hx
    dsimp only [M_adj]
    split_ifs with hK
    · rcases hK with ⟨u, hu, rfl⟩
      rw [E.openChart.right_inv (hu_mem_tgt u hu)]
      exact hΨ_norm u fun h0 => hx (by rw [h0, hE0_symm])
    · exact hM_base_norm x
  · intro x hx
    have hnotK : x ∉ E.openChart.symm '' {u : Plane | ‖planeToC u‖ ≤ 1 / 4} := fun h => hx (hK14_sub_strip h)
    dsimp only [M_adj]; simp only [hnotK, ↓reduceIte]
    have hout_all : inclIntToAll S x ∉ E.mapAll '' {u : Plane | -1 ≤ u.1 ∧ |u.2| ≤ 1} := by
      rintro ⟨u, hu, heq⟩; exact hx ⟨u, hu, (inclIntToAll_isOpenEmbedding S).injective heq⟩
    have hst1 : E.stripMonopoleOnBInt x = 1 := E.stripMonopoleOnBAll_outside hout_all
    dsimp only [M_base]; rw [hst1]; split_ifs <;> simp
  · intro u hu_ne hu_le
    have hu_le14 : ‖planeToC u‖ ≤ 1 / 4 := by linarith
    dsimp only [M_adj]
    have hmem_u : E.openChart.symm u ∈ E.openChart.symm '' {v : Plane | ‖planeToC v‖ ≤ 1 / 4} :=
      ⟨u, hu_le14, rfl⟩
    simp only [hmem_u, ↓reduceIte, E.openChart.right_inv (hu_mem_tgt u hu_le14)]
    exact hΨ_zero u hu_ne hu_le

/-- For any `RegularSliceChart S q₀` (whether `C₀.m = 1` or `C₀.m ≥ 2`), constructs an
asymptotic end strip `E`, a compact subset `K_E ⊆ BRegSet S`, a radius `r_k ∈ (0, C₀.δ / 2)`,
and a continuous unit-norm map `Φ_final : BInt S → ℂ` on `{qInt S q₀}ᶜ` that equals
`(planeToC w / ‖planeToC w‖) ^ C₀.m` near `qInt S q₀` and is identically `1` outside
`K_E ∪ (E.mapInt '' {u | -1 ≤ u.1 ∧ |u.2| ≤ 1})`. -/
private lemma regularSliceChart_exists_monopole_BInt {S : SmoothVacuumBlackHoleExterior}
    {q₀ : S.SliceInt} (C₀ : RegularSliceChart S q₀) :
    ∃ (M_thr : ℝ) (E : EndStripData S M_thr) (Φ_final : BInt S → ℂ) (r_k : ℝ) (K_E : Set (BInt S)),
      0 < r_k ∧ r_k < C₀.δ / 2 ∧
      IsCompact K_E ∧ K_E ⊆ BRegSet S ∧
      ContinuousOn Φ_final ({qInt S q₀}ᶜ) ∧
      (∀ x : BInt S, x ≠ qInt S q₀ → ‖Φ_final x‖ = 1) ∧
      (∀ w : Plane, w ≠ (0, 0) → ‖planeToC w‖ ≤ r_k →
        Φ_final (qInt S (C₀.sliceMap w)) = (planeToC w / (‖planeToC w‖ : ℂ)) ^ C₀.m) ∧
      (∀ x : BInt S, x ∉ K_E ∪ (E.mapInt '' {u : Plane | -1 ≤ u.1 ∧ |u.2| ≤ 1}) →
        Φ_final x = 1) := by
  classical
  let m : ℕ := C₀.m
  have hm_pos : 0 < m := C₀.m_pos
  have hm_ge1 : 1 ≤ m := hm_pos
  let b₀ : BInt S := qInt S q₀
  have hb₀_tube : b₀ ∈ C₀.quotTube :=
    ⟨q₀, ⟨(0, 0), by simp [sq_pos_of_pos C₀.δ_pos], C₀.sliceMap_zero⟩, rfl⟩
  -- Step 1: Build the `EndStripData` avoiding `b₀` (via `g(Φ₁, Φ₁)` coercivity)!
  let M_thr : ℝ := S.g.form (S.sliceMarking.map q₀) (S.Φ₁ (S.sliceMarking.map q₀))
      (S.Φ₁ (S.sliceMarking.map q₀)) + 1
  obtain ⟨E⟩ := exists_endStripData S M_thr
  have hE_avoid_all : ∀ u : Plane, -2 ≤ u.1 → |u.2| ≤ 2 → E.mapInt u ≠ b₀ := by
    intro u hu1 hu2 heq
    obtain ⟨θ₁, θ₂, hax⟩ := ((sliceIntAction S).proj_eq_iff _ _).mp heq
    change axialSlice S θ₁ θ₂ (E.slicePt u) = q₀ at hax
    have h1 := E.gΦ₁_lower u hu1 hu2
    have h2 : (E.R - 2) ^ 2 / 2 ≤ (E.R + u.1) ^ 2 / 2 := by
      have hpos : 0 ≤ E.R - 2 := by linarith [E.R_gt, S.R_end_pos]
      nlinarith
    have h3 : S.g.form (S.sliceMarking.map (E.slicePt u))
        (S.Φ₁ (S.sliceMarking.map (E.slicePt u))) (S.Φ₁ (S.sliceMarking.map (E.slicePt u))) =
        S.g.form (S.sliceMarking.map q₀) (S.Φ₁ (S.sliceMarking.map q₀)) (S.Φ₁ (S.sliceMarking.map q₀)) := by
      rw [← hax, sliceMarking_axialSlice, gΦ₁Φ₁_axial]
    linarith [E.R_thr]
  have hstrip_closed_int : IsClosed (E.mapInt '' {u : Plane | -1 ≤ u.1 ∧ |u.2| ≤ 1}) := by
    have hclosed_all := E.isClosed_image_all {u : Plane | -1 ≤ u.1 ∧ |u.2| ≤ 1}
      ((isClosed_le continuous_const continuous_fst).inter
        (isClosed_le continuous_snd.abs continuous_const))
      (fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    have hpre : inclIntToAll S ⁻¹' (E.mapAll '' {u : Plane | -1 ≤ u.1 ∧ |u.2| ≤ 1}) =
        E.mapInt '' {u : Plane | -1 ≤ u.1 ∧ |u.2| ≤ 1} := by
      ext b; simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · rintro ⟨u, hu, heq⟩; exact ⟨u, hu, (inclIntToAll_isOpenEmbedding S).injective heq⟩
      · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩
    rw [← hpre]
    exact hclosed_all.preimage (inclIntToAll_isOpenEmbedding S).continuous
  have hb₀_not_strip : b₀ ∉ E.mapInt '' {u : Plane | -1 ≤ u.1 ∧ |u.2| ≤ 1} := by
    rintro ⟨u, hu, heq⟩; exact hE_avoid_all u (by linarith [hu.1]) (by linarith [hu.2]) heq
  have hr_avoid_ex : ∃ r_av : ℝ, 0 < r_av ∧ r_av < C₀.δ / 2 ∧
      ∀ w : Plane, ‖planeToC w‖ ≤ r_av →
        qInt S (C₀.sliceMap w) ∉ E.mapInt '' {u : Plane | -1 ≤ u.1 ∧ |u.2| ≤ 1} := by
    have hc : ContinuousAt (fun w : Plane => qInt S (C₀.sliceMap w)) (0, 0) :=
      (sliceIntAction S).continuous_proj.continuousAt.comp
        (C₀.sliceMap_smooth.continuousOn.continuousAt
          ((isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).mem_nhds
            (by simp [sq_pos_of_pos C₀.δ_pos])))
    have hmem : ∀ᶠ w in 𝓝 (0, 0),
        qInt S (C₀.sliceMap w) ∉ E.mapInt '' {u : Plane | -1 ≤ u.1 ∧ |u.2| ≤ 1} :=
      hc.eventually (hstrip_closed_int.isOpen_compl.mem_nhds (by simpa [C₀.sliceMap_zero] using hb₀_not_strip))
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.eventually_nhds_iff.mp hmem
    refine ⟨min (ρ / 2) (C₀.δ / 4), lt_min (half_pos hρ_pos) (by linarith [C₀.δ_pos]),
      lt_of_le_of_lt (min_le_right _ _) (by linarith [C₀.δ_pos]), fun w hw => ?_⟩
    apply hρ_sub
    rw [show ((0 : ℝ), (0 : ℝ)) = (0 : Plane) from rfl, dist_zero_right]
    have h1 : ‖w‖ ≤ ‖planeToC w‖ := by
      rw [Prod.norm_def, max_le_iff]
      have hsq := planeToC_norm_sq w
      exact ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg w.2]) (norm_nonneg _),
             abs_le_of_sq_le_sq (by nlinarith [sq_nonneg w.1]) (norm_nonneg _)⟩
    exact lt_of_le_of_lt (h1.trans (hw.trans (min_le_left _ _))) (half_lt_self hρ_pos)
  obtain ⟨r_av, hr_av_pos, hr_av_lt, hr_av_spec⟩ := hr_avoid_ex
  -- Step 2: Construct `Φ₀` with exact `m`-th power near `b₀`, compact support `K₀ ⊆ BRegSet S`,
  -- and a single `SimplePuncture` at `b₁ ∈ BFreeSet S \ {b₀}`!
  have hφ₀_well : ∀ w w' : Plane, w.1 ^ 2 + w.2 ^ 2 < C₀.δ ^ 2 → w'.1 ^ 2 + w'.2 ^ 2 < C₀.δ ^ 2 →
      qInt S (C₀.sliceMap w) = qInt S (C₀.sliceMap w') →
      (planeToC w) ^ m = (planeToC w') ^ m := by
    intro w w' hw hw' heq
    obtain ⟨θ₁, θ₂, hax⟩ := ((sliceIntAction S).proj_eq_iff _ _).mp heq
    obtain ⟨k, _, _, _, _, hrot⟩ := (C₀.tube_inj θ₁ θ₂ w w' hw hw').mp hax
    rw [← hrot, planeToC_rotPlane, mul_pow, ← Complex.exp_nat_mul]
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    have harg : (m : ℂ) * ((((k.1 : ℝ) * (2 * Real.pi / m) : ℝ) : ℂ) * Complex.I) =
        (k.1 : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; field_simp [hm_ne]
    rw [harg, Complex.exp_nat_mul_two_pi_mul_I, one_mul]
  let φ₀ : BInt S → Plane := fun b =>
    if h : ∃ w : Plane, w.1 ^ 2 + w.2 ^ 2 < C₀.δ ^ 2 ∧ qInt S (C₀.sliceMap w) = b then
      cToPlane ((planeToC h.choose) ^ m)
    else (0, 0)
  have hφ₀_eq : ∀ w : Plane, w.1 ^ 2 + w.2 ^ 2 < C₀.δ ^ 2 →
      φ₀ (qInt S (C₀.sliceMap w)) = cToPlane ((planeToC w) ^ m) := fun w hw => by
    have hex : ∃ w' : Plane, w'.1 ^ 2 + w'.2 ^ 2 < C₀.δ ^ 2 ∧ qInt S (C₀.sliceMap w') = qInt S (C₀.sliceMap w) :=
      ⟨w, hw, rfl⟩
    simp only [φ₀, hex, ↓reduceDIte]
    exact congrArg cToPlane (hφ₀_well _ w hex.choose_spec.1 hw hex.choose_spec.2)
  have hφ₀_cont : ContinuousOn φ₀ C₀.quotTube := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_def]
    intro U hUo
    rw [isOpen_induced_iff]
    let V : Set Plane := {w : Plane | w.1 ^ 2 + w.2 ^ 2 < C₀.δ ^ 2 ∧ cToPlane ((planeToC w) ^ m) ∈ U}
    have hVo : IsOpen V :=
      (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).inter
        (hUo.preimage (cToPlane.continuous.comp (planeToC.continuous.pow m)))
    refine ⟨(fun w => qInt S (C₀.sliceMap w)) '' V,
      C₀.isOpen_image_quot hVo (fun _ hw => hw.1), ?_⟩
    ext ⟨b, hb⟩
    simp only [Set.mem_preimage, Set.mem_image, Set.domRestrict_apply]
    constructor
    · rintro ⟨w, ⟨hw_lt, hwU⟩, rfl⟩
      rwa [hφ₀_eq w hw_lt]
    · intro hbU
      rcases hb with ⟨_, ⟨w, hw_lt, rfl⟩, rfl⟩
      rw [hφ₀_eq w hw_lt] at hbU
      exact ⟨w, ⟨hw_lt, hbU⟩, rfl⟩
  let r₀ : ℝ := r_av
  have hr₀_lt_δ : r₀ < C₀.δ := lt_trans hr_av_lt (half_lt_self C₀.δ_pos)
  let r_dip : ℝ := r₀ ^ m
  have hrdip_pos : 0 < r_dip := pow_pos hr_av_pos m
  let w₁ : Plane := (r₀ / 8, 0)
  have hw₁_norm : ‖planeToC w₁‖ = r₀ / 8 := by
    have h1 : planeToC w₁ = ((r₀ / 8 : ℝ) : ℂ) := by apply Complex.ext <;> simp [planeToC, w₁]
    rw [h1, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hw₁_ne : w₁ ≠ (0, 0) := fun h => by
    have := congrArg Prod.fst h; dsimp only [w₁] at this; linarith
  have hw₁_lt : w₁.1 ^ 2 + w₁.2 ^ 2 < C₀.δ ^ 2 := by
    rw [← planeToC_norm_sq, hw₁_norm]
    exact sq_lt_sq' (by linarith) (by linarith)
  let ζ₁ : Plane := cToPlane ((planeToC w₁) ^ m)
  have hζ₁_norm : ‖planeToC ζ₁‖ = (r₀ / 8) ^ m := by
    rw [planeToC_cToPlane, norm_pow, hw₁_norm]
  have hζ₁_pos : 0 < ‖planeToC ζ₁‖ := by rw [hζ₁_norm]; positivity
  have h4ζ₁_lt : 4 * ‖planeToC ζ₁‖ < r_dip := by
    rw [hζ₁_norm]
    have hdiv : (r₀ / 8) ^ m = r₀ ^ m / 8 ^ m := div_pow r₀ 8 m
    have h8m : (8 : ℝ) ≤ (8 : ℝ) ^ m := by
      calc (8 : ℝ) = (8 : ℝ) ^ 1 := (pow_one 8).symm
        _ ≤ (8 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm_ge1
    rw [hdiv]
    have h1 : 4 * (r₀ ^ m / 8 ^ m) ≤ 4 * (r₀ ^ m / 8) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hrdip_pos.le (by norm_num) h8m) (by norm_num)
    linarith
  obtain ⟨D₀, hD₀_cont, hD₀_norm, hD₀_out, hD₀_zero, u₀, hu₀_cont, hu₀_norm, hD₀_ζ1⟩ :=
    dipole_map hrdip_pos hζ₁_pos h4ζ₁_lt (ContinuousLinearEquiv.refl ℝ Plane)
  let b₁ : BInt S := qInt S (C₀.sliceMap w₁)
  have hb₁_ne_b₀ : b₁ ≠ b₀ := by
    intro h
    obtain ⟨θ₁, θ₂, hax⟩ := ((sliceIntAction S).proj_eq_iff _ _).mp h
    have hax' : axialSlice S θ₁ θ₂ (C₀.sliceMap w₁) = C₀.sliceMap (0, 0) :=
      hax.trans C₀.sliceMap_zero.symm
    obtain ⟨k, _, _, _, _, hrot⟩ :=
      (C₀.tube_inj θ₁ θ₂ w₁ (0, 0) hw₁_lt (by simp [sq_pos_of_pos C₀.δ_pos])).mp hax'
    have hn : ‖planeToC w₁‖ = 0 := by
      have := congrArg (fun p => ‖planeToC p‖) hrot
      rw [planeToC_rotPlane, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
        show planeToC (0, 0) = 0 from map_zero planeToC, norm_zero] at this
      exact this
    linarith [hw₁_norm]
  have hb₁_free : b₁ ∈ BFreeSet S :=
    C₀.quotTube_punctured_subset_BFreeSet ⟨⟨C₀.sliceMap w₁, ⟨w₁, hw₁_lt, rfl⟩, rfl⟩, hb₁_ne_b₀⟩
  let K₀ : Set (BInt S) := (fun w => qInt S (C₀.sliceMap w)) '' {w : Plane | ‖planeToC w‖ ≤ r₀}
  have hK₀_sub : {w : Plane | ‖planeToC w‖ ≤ r₀} ⊆ {w : Plane | w.1 ^ 2 + w.2 ^ 2 < C₀.δ ^ 2} := fun w hw => by
    change w.1 ^ 2 + w.2 ^ 2 < C₀.δ ^ 2
    rw [← planeToC_norm_sq]
    exact sq_lt_sq' (by linarith [norm_nonneg (planeToC w)]) (lt_of_le_of_lt hw hr₀_lt_δ)
  have hK₀_comp : IsCompact K₀ := by
    have hball : IsCompact {w : Plane | ‖planeToC w‖ ≤ r₀} := by
      have heq : {w : Plane | ‖planeToC w‖ ≤ r₀} = cToPlane '' Metric.closedBall (0 : ℂ) r₀ := by
        ext w; simp only [Set.mem_ofPred_eq, Set.mem_image, Metric.mem_closedBall, dist_zero_right]
        exact ⟨fun hw => ⟨planeToC w, hw, cToPlane_planeToC w⟩, by rintro ⟨c, hc, rfl⟩; rwa [planeToC_cToPlane]⟩
      rw [heq]; exact (isCompact_closedBall (0 : ℂ) r₀).image cToPlane.continuous
    exact hball.image_of_continuousOn
      (((sliceIntAction S).continuous_proj.continuousOn.comp C₀.sliceMap_smooth.continuousOn
        (fun _ _ => Set.mem_univ _)).mono hK₀_sub)
  have hK₀_closed : IsClosed K₀ := hK₀_comp.isClosed
  have hK₀_sub_reg : K₀ ⊆ BRegSet S := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨C₀.sliceMap w, C₀.sliceMap_regular w (hK₀_sub hw), rfl⟩
  let Φ₀ : BInt S → ℂ := fun b => if b ∈ C₀.quotTube then D₀ (φ₀ b) else 1
  have hΦ₀_out_K0 : ∀ b : BInt S, b ∉ K₀ → Φ₀ b = 1 := fun b hb => by
    dsimp only [Φ₀]
    split_ifs with htube
    · rcases htube with ⟨_, ⟨w, hw_lt, rfl⟩, rfl⟩
      have hge : r₀ ≤ ‖planeToC w‖ := by
        by_contra hlt; push Not at hlt; exact hb ⟨w, hlt.le, rfl⟩
      rw [hφ₀_eq w hw_lt]
      apply hD₀_out
      rw [planeToC_cToPlane, norm_pow]
      exact pow_le_pow_left₀ hr_av_pos.le hge m
    · rfl
  have hφ₀_eq_zero_iff : ∀ b ∈ C₀.quotTube, φ₀ b = (0, 0) ↔ b = b₀ := by
    rintro b ⟨_, ⟨w, hw_lt, rfl⟩, rfl⟩
    rw [hφ₀_eq w hw_lt]
    constructor
    · intro h0
      have hc0 : (planeToC w) ^ m = 0 := by
        rw [← planeToC_cToPlane ((planeToC w) ^ m), h0, show planeToC (0, 0) = 0 from map_zero planeToC]
      have hw0 : w = (0, 0) := (planeToC_eq_zero_iff w).mp (eq_zero_of_pow_eq_zero hc0)
      rw [hw0, C₀.sliceMap_zero]
    · intro hb
      have h1 := hφ₀_well w (0, 0) hw_lt (by simp [sq_pos_of_pos C₀.δ_pos]) (by rwa [C₀.sliceMap_zero])
      rw [show planeToC (0, 0) = 0 from map_zero planeToC, zero_pow hm_pos.ne'] at h1
      rw [h1]; exact map_zero cToPlane
  have hφ₀_eq_ζ1_iff : ∀ b ∈ C₀.quotTube, φ₀ b = ζ₁ ↔ b = b₁ := by
    rintro b ⟨_, ⟨w, hw_lt, rfl⟩, rfl⟩
    rw [hφ₀_eq w hw_lt]
    constructor
    · intro hζ
      have hpow : (planeToC w) ^ m = (planeToC w₁) ^ m := by
        have := congrArg planeToC hζ; rwa [planeToC_cToPlane, planeToC_cToPlane] at this
      have hw₁_cne : planeToC w₁ ≠ 0 := (planeToC_eq_zero_iff w₁).not.mpr hw₁_ne
      have hdiv1 : (planeToC w / planeToC w₁) ^ m = 1 := by rw [div_pow, hpow, div_self (pow_ne_zero m hw₁_cne)]
      obtain ⟨k, hk⟩ := (complex_pow_eq_one_iff hm_pos _).mp hdiv1
      have hw_rot : w = rotPlane ((k.1 : ℝ) * (2 * Real.pi / m)) w₁ := by
        have h1 : planeToC w =
            Complex.exp ((((k.1 : ℝ) * (2 * Real.pi / m) : ℝ) : ℂ) * Complex.I) * planeToC w₁ := by
          have := (div_eq_iff hw₁_cne).mp hk
          simpa only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast,
            Complex.ofReal_ofNat] using this
        rw [← planeToC_rotPlane] at h1
        exact (congrArg cToPlane h1).trans (cToPlane_planeToC _) |> fun h => by rwa [cToPlane_planeToC] at h
      have hax_eq : axialSlice S ((k.1 : ℝ) * C₀.α₁) ((k.1 : ℝ) * C₀.α₂) (C₀.sliceMap w₁) = C₀.sliceMap w :=
        (C₀.tube_inj _ _ w₁ w hw₁_lt hw_lt).mpr ⟨k, 0, 0, by simp, by simp, hw_rot.symm⟩
      exact (((sliceIntAction S).proj_eq_iff _ _).mpr ⟨(k.1 : ℝ) * C₀.α₁, (k.1 : ℝ) * C₀.α₂, hax_eq⟩).symm
    · intro hb
      rw [hφ₀_well w w₁ hw_lt hw₁_lt hb]
  have hΦ₀_cont : ContinuousOn Φ₀ ({b₀, b₁}ᶜ) := by
    intro b hb
    have hb_ne0 : b ≠ b₀ := fun h => hb (Or.inl h)
    have hb_ne1 : b ≠ b₁ := fun h => hb (Or.inr h)
    by_cases hK : b ∈ K₀
    · have htube : b ∈ C₀.quotTube := by
        rcases hK with ⟨w, hw, rfl⟩; exact ⟨C₀.sliceMap w, ⟨w, hK₀_sub hw, rfl⟩, rfl⟩
      have hφ_ne0 : φ₀ b ≠ (0, 0) := (hφ₀_eq_zero_iff b htube).not.mpr hb_ne0
      have hφ_ne1 : φ₀ b ≠ ζ₁ := (hφ₀_eq_ζ1_iff b htube).not.mpr hb_ne1
      have hD_at : ContinuousAt D₀ (φ₀ b) :=
        hD₀_cont.continuousAt ((isClosed_singleton.union isClosed_singleton).isOpen_compl.mem_nhds
          (fun h => h.elim hφ_ne0 hφ_ne1))
      have hφ_at : ContinuousAt φ₀ b := hφ₀_cont.continuousAt (C₀.isOpen_quotTube.mem_nhds htube)
      refine ((hD_at.comp hφ_at).congr ?_).continuousWithinAt
      filter_upwards [C₀.isOpen_quotTube.mem_nhds htube] with x hx
      simp [Φ₀, hx]
    · refine ((continuousAt_const (y := (1 : ℂ))).congr ?_).continuousWithinAt
      filter_upwards [hK₀_closed.isOpen_compl.mem_nhds hK] with x hx
      exact (hΦ₀_out_K0 x hx).symm
  have hΦ₀_norm : ∀ b : BInt S, b ≠ b₀ → b ≠ b₁ → ‖Φ₀ b‖ = 1 := fun b hb0 hb1 => by
    dsimp only [Φ₀]
    split_ifs with htube
    · exact hD₀_norm _ ((hφ₀_eq_zero_iff b htube).not.mpr hb0) ((hφ₀_eq_ζ1_iff b htube).not.mpr hb1)
    · exact norm_one
  let r_init : ℝ := r₀ / 32
  have hr_init_pos : 0 < r_init := by positivity
  have hr_init_le_av : r_init ≤ r_av := by dsimp only [r_init, r₀]; linarith
  have hΦ₀_near : ∀ w : Plane, w ≠ (0, 0) → ‖planeToC w‖ ≤ r_init →
      Φ₀ (qInt S (C₀.sliceMap w)) = (planeToC w / (‖planeToC w‖ : ℂ)) ^ m := fun w hw_ne hw_le => by
    have hw_lt : w.1 ^ 2 + w.2 ^ 2 < C₀.δ ^ 2 := hK₀_sub (hw_le.trans hr_init_le_av)
    have htube : qInt S (C₀.sliceMap w) ∈ C₀.quotTube := ⟨C₀.sliceMap w, ⟨w, hw_lt, rfl⟩, rfl⟩
    dsimp only [Φ₀]; simp only [htube, ↓reduceIte, hφ₀_eq w hw_lt]
    have hζ_ne : cToPlane ((planeToC w) ^ m) ≠ (0, 0) := by
      intro h0
      have := congrArg planeToC h0
      rw [planeToC_cToPlane, show planeToC (0, 0) = 0 from map_zero planeToC] at this
      exact hw_ne ((planeToC_eq_zero_iff w).mp (eq_zero_of_pow_eq_zero this))
    have hζ_le : ‖planeToC (cToPlane ((planeToC w) ^ m))‖ ≤ ‖planeToC ζ₁‖ / 4 := by
      rw [planeToC_cToPlane, norm_pow, hζ₁_norm]
      have h1 : ‖planeToC w‖ ^ m ≤ (r₀ / 32) ^ m := pow_le_pow_left₀ (norm_nonneg _) hw_le m
      have h2 : (r₀ / 32) ^ m = (r₀ / 8) ^ m / 4 ^ m := by
        rw [div_pow, div_pow, div_div, ← mul_pow]; norm_num
      have h4m : (4 : ℝ) ≤ 4 ^ m := by
        calc (4 : ℝ) = 4 ^ 1 := (pow_one 4).symm
          _ ≤ 4 ^ m := pow_le_pow_right₀ (by norm_num) hm_ge1
      rw [h2] at h1
      exact h1.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) h4m)
    rw [hD₀_zero _ hζ_ne hζ_le]
    simp only [ContinuousLinearEquiv.refl_apply, planeToC_cToPlane, norm_pow, div_pow, Complex.ofReal_pow]
  have hΦ₀_sp : SimplePuncture S Φ₀ b₁ := by
    let q₁ : S.SliceInt := C₀.sliceMap w₁
    obtain ⟨C₁⟩ := regularSliceChart_exists S (C₀.sliceMap_regular w₁ hw₁_lt)
    have hm1 : C₁.m = 1 := C₁.m_eq_one_iff.mpr ((qInt_preimage_BFreeSet S).subset hb₁_free).2
    obtain ⟨wLift, L_w, hwLift0, hwLift_fd, hev_lift⟩ :=
      regularSliceChart_punctured_lift C₀ hw₁_ne hw₁_lt C₁ hm1 rfl
    obtain ⟨L_pow, hpow_fd⟩ := pow_plane_hasFDerivAt_equiv hm_pos hw₁_ne
    let T_p : Plane → Plane := fun z => cToPlane ((planeToC (wLift z)) ^ m) - ζ₁
    have hTp0 : T_p (0, 0) = (0, 0) := by simp [T_p, hwLift0, ζ₁]; rfl
    have hTp_fd : HasFDerivAt T_p ((L_w.trans L_pow : Plane ≃L[ℝ] Plane) : Plane →L[ℝ] Plane) (0, 0) := by
      have h1 := (hwLift0 ▸ hpow_fd).comp (0, 0) hwLift_fd
      exact h1.sub_const ζ₁
    let L_p : Plane ≃L[ℝ] Plane := L_w.trans L_pow
    let L_sp : Plane ≃L[ℝ] Plane := L_p.trans conjPlaneEquiv
    refine ⟨q₁, rfl, C₁, hm1, L_sp, u₀ ζ₁, hu₀_norm, ?_⟩
    have hu_lim : Tendsto (fun z : Plane => u₀ (ζ₁ + T_p z)) (𝓝[≠] (0, 0)) (𝓝 (u₀ ζ₁)) := by
      have hsum0 : ζ₁ + T_p (0, 0) = ζ₁ := by rw [hTp0]; exact add_zero ζ₁
      have hca_add : ContinuousAt (fun z : Plane => ζ₁ + T_p z) (0, 0) :=
        continuousAt_const.add hTp_fd.continuousAt
      have hca : ContinuousAt (fun z : Plane => u₀ (ζ₁ + T_p z)) (0, 0) :=
        ContinuousAt.comp (g := u₀) (f := fun z : Plane => ζ₁ + T_p z) (by rw [hsum0]; exact hu₀_cont) hca_add
      have hval : u₀ (ζ₁ + T_p (0, 0)) = u₀ ζ₁ := by rw [hsum0]
      rw [ContinuousAt, hval] at hca
      exact hca.mono_left (nhdsWithin_le_nhds (s := {((0, 0) : Plane)}ᶜ))
    have hcan : Tendsto (fun z : Plane =>
        star (planeToC (T_p z) / (‖planeToC (T_p z)‖ : ℂ)) *
          star (planeToC (L_sp z) / (‖planeToC (L_sp z)‖ : ℂ)))
        (𝓝[≠] (0, 0)) (𝓝 1) := by
      have h1 := continuous_star.continuousAt.tendsto.comp (dipole_cancel hTp0 hTp_fd)
      rw [star_one] at h1
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z _
      change star ((planeToC (T_p z) / (‖planeToC (T_p z)‖ : ℂ)) *
          star (planeToC (L_p z) / (‖planeToC (L_p z)‖ : ℂ))) =
        star (planeToC (T_p z) / (‖planeToC (T_p z)‖ : ℂ)) *
          star (planeToC (conjPlane (L_p z)) / (‖planeToC (conjPlane (L_p z))‖ : ℂ))
      simp only [planeToC_conjPlane, norm_star, star_mul', star_div₀, star_star]
      simp only [Complex.star_def, Complex.conj_ofReal]
    have hprod := hu_lim.mul hcan
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    have hdet1 : 0 < detPlane ((ContinuousLinearEquiv.refl ℝ Plane : Plane ≃L[ℝ] Plane) : Plane →L[ℝ] Plane) := by
      simp [detPlane]
    have hball : ∀ᶠ z in 𝓝 (0, 0), ‖planeToC (T_p z)‖ < ‖planeToC ζ₁‖ / 4 := by
      have hc : ContinuousAt (fun z : Plane => ‖planeToC (T_p z)‖) (0, 0) :=
        planeToC.continuous.norm.continuousAt.comp hTp_fd.continuousAt
      exact hc.eventually (Iio_mem_nhds (by
        change ‖planeToC (T_p (0, 0))‖ < ‖planeToC ζ₁‖ / 4
        rw [hTp0, show planeToC (0, 0) = 0 from map_zero planeToC, norm_zero]; positivity))
    have hT_ne : ∀ᶠ z in 𝓝[≠] (0, 0), T_p z ≠ (0, 0) := by
      have hL_pos : 0 < (‖(L_p.symm : Plane →L[ℝ] Plane)‖ + 1)⁻¹ := by positivity
      have hlittle := hTp_fd.isLittleO.bound (show (0 : ℝ) < ((‖(L_p.symm : Plane →L[ℝ] Plane)‖ + 1)⁻¹) / 2 by positivity)
      filter_upwards [nhdsWithin_le_nhds hlittle, self_mem_nhdsWithin] with z hz hz_ne h0
      have h00 : ((0 : ℝ), (0 : ℝ)) = (0 : Plane) := rfl
      rw [hTp0, h0, h00, sub_zero, zero_sub, norm_neg, sub_zero] at hz
      have hbound : (‖(L_p.symm : Plane →L[ℝ] Plane)‖ + 1)⁻¹ * ‖z‖ ≤ ‖L_p z‖ := by
        have h1 : ‖z‖ = ‖L_p.symm (L_p z)‖ := by rw [L_p.symm_apply_apply]
        have h2 : ‖L_p.symm (L_p z)‖ ≤ ‖(L_p.symm : Plane →L[ℝ] Plane)‖ * ‖L_p z‖ :=
          (L_p.symm : Plane →L[ℝ] Plane).le_opNorm (L_p z)
        have h3 : ‖z‖ ≤ (‖(L_p.symm : Plane →L[ℝ] Plane)‖ + 1) * ‖L_p z‖ := by
          nlinarith [norm_nonneg (L_p z)]
        rwa [inv_mul_le_iff₀ (by positivity : (0 : ℝ) < ‖(L_p.symm : Plane →L[ℝ] Plane)‖ + 1)]
      have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
      change ‖L_p z‖ ≤ _ at hz
      nlinarith
    filter_upwards [nhdsWithin_le_nhds hev_lift, nhdsWithin_le_nhds hball, hT_ne] with z ⟨hwlt, hsym⟩ hzb hzne
    have htube : (C₁.freeChart hm1).symm z ∈ C₀.quotTube :=
      ⟨C₀.sliceMap (wLift z), ⟨wLift z, hwlt, rfl⟩, hsym.symm⟩
    have hφ_z : φ₀ ((C₁.freeChart hm1).symm z) = ζ₁ + T_p z := by
      rw [hsym, hφ₀_eq _ hwlt]; dsimp only [T_p]; ext <;> simp
    have hne_ζ1 : ζ₁ + T_p z ≠ ζ₁ := fun h => hzne (by
      have h0 : T_p z = 0 := by simpa using congrArg (fun p => p - ζ₁) h
      exact h0)
    have hD_val := hD₀_ζ1 (ζ₁ + T_p z) hne_ζ1 (by rw [add_sub_cancel_left]; exact hzb.le)
    simp only [hdet1, decide_true, Bool.not_true, add_sub_cancel_left, unitDir,
      Bool.false_eq_true, ↓reduceIte] at hD_val
    dsimp only [Φ₀]
    simp only [htube, ↓reduceIte, hφ_z, hD_val]
    rw [← mul_assoc]
  -- Step 3: Connectedness of `BFreeSet S \ {b₀}` + `Reachable` clopen propagation (tracking compact `K ⊆ BRegSet S`)!
  have hBFree_punc_conn : IsConnected (BFreeSet S \ {b₀}) := by
    have hQtube_punc_eq : C₀.quotTube \ {b₀} =
        (fun w => qInt S (C₀.sliceMap w)) '' {w : Plane | w ≠ (0, 0) ∧ w.1 ^ 2 + w.2 ^ 2 < C₀.δ ^ 2} := by
      ext b; simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨_, ⟨w, hw, rfl⟩, rfl⟩, hne⟩
        refine ⟨w, ⟨fun h0 => hne (by rw [h0, C₀.sliceMap_zero]), hw⟩, rfl⟩
      · rintro ⟨w, ⟨hw_ne, hw_lt⟩, rfl⟩
        refine ⟨⟨C₀.sliceMap w, ⟨w, hw_lt, rfl⟩, rfl⟩, fun heq => hw_ne ?_⟩
        obtain ⟨θ₁, θ₂, hax⟩ := ((sliceIntAction S).proj_eq_iff _ _).mp heq
        have hax' : axialSlice S θ₁ θ₂ (C₀.sliceMap w) = C₀.sliceMap (0, 0) :=
          hax.trans C₀.sliceMap_zero.symm
        obtain ⟨_, _, _, _, _, hrot⟩ :=
          (C₀.tube_inj θ₁ θ₂ w (0, 0) hw_lt (by simp [sq_pos_of_pos C₀.δ_pos])).mp hax'
        have hn : ‖planeToC w‖ = 0 := by
          have := congrArg (fun p => ‖planeToC p‖) hrot
          rw [planeToC_rotPlane, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
            show planeToC (0, 0) = 0 from map_zero planeToC, norm_zero] at this
          exact this
        exact (planeToC_eq_zero_iff w).mp (norm_eq_zero.mp hn)
    have hQtube_punc_conn : IsConnected (C₀.quotTube \ {b₀}) := by
      rw [hQtube_punc_eq]
      exact (isConnected_puncturedPlaneDisk C₀.δ_pos).image (fun w => qInt S (C₀.sliceMap w))
        (((sliceIntAction S).continuous_proj.continuousOn.comp C₀.sliceMap_smooth.continuousOn
          (fun _ _ => Set.mem_univ _)).mono (fun _ hw => hw.2))
    exact isConnected_sdiff_singleton_of_punctured_nhds (isConnected_BFreeSet S)
      C₀.isOpen_quotTube hb₀_tube C₀.quotTube_punctured_subset_BFreeSet hQtube_punc_conn
  let Reachable : Set (BInt S) := {b : BInt S | b ∈ BFreeSet S \ {b₀} ∧
    ∃ (Φ : BInt S → ℂ) (r_k : ℝ) (K : Set (BInt S)),
      0 < r_k ∧ r_k ≤ r_av ∧
      IsCompact K ∧ K ⊆ BRegSet S ∧
      (∀ x : BInt S, x ∉ K → Φ x = 1) ∧
      ContinuousOn Φ ({b₀, b}ᶜ) ∧
      (∀ x : BInt S, x ≠ b₀ → x ≠ b → ‖Φ x‖ = 1) ∧
      (∀ w : Plane, w ≠ (0, 0) → ‖planeToC w‖ ≤ r_k →
        Φ (qInt S (C₀.sliceMap w)) = (planeToC w / (‖planeToC w‖ : ℂ)) ^ m) ∧
      SimplePuncture S Φ b}
  have hReach_b1 : b₁ ∈ Reachable :=
    ⟨⟨hb₁_free, hb₁_ne_b₀⟩, Φ₀, r_init, K₀, hr_init_pos, hr_init_le_av,
      hK₀_comp, hK₀_sub_reg, hΦ₀_out_K0, hΦ₀_cont, hΦ₀_norm, hΦ₀_near, hΦ₀_sp⟩
  have hReach_local : ∀ b ∈ BFreeSet S \ {b₀}, ∃ U : Set (BInt S), IsOpen U ∧ b ∈ U ∧
      U ⊆ BFreeSet S \ {b₀} ∧ ∀ b' ∈ U, ∀ b'' ∈ U, b' ∈ Reachable → b'' ∈ Reachable := by
    rintro b ⟨hb_free, hne0⟩
    rcases hb_free with ⟨q, ⟨hq_reg, hq_free⟩, rfl⟩
    obtain ⟨C⟩ := regularSliceChart_exists S hq_reg
    have hm1 : C.m = 1 := C.m_eq_one_iff.mpr hq_free
    have hr_loc_ex : ∃ r_loc : ℝ, 0 < r_loc ∧ r_loc < C.δ ∧
        ∀ w : Plane, ‖planeToC w‖ ≤ r_loc → (C.freeChart hm1).symm w ≠ b₀ := by
      have hc : ContinuousAt (C.freeChart hm1).symm (0, 0) :=
        (C.freeChart hm1).continuousOn_symm.continuousAt
          ((C.freeChart hm1).open_target.mem_nhds (by
            change (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 < C.δ ^ 2; simp [sq_pos_of_pos C.δ_pos]))
      have hmem : ∀ᶠ w in 𝓝 (0, 0), (C.freeChart hm1).symm w ≠ b₀ :=
        hc.eventually (isClosed_singleton.isOpen_compl.mem_nhds (by
          simpa [C.freeChart_symm_eq hm1, C.sliceMap_zero] using hne0))
      obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.eventually_nhds_iff.mp hmem
      refine ⟨min (ρ / 2) (C.δ / 2), lt_min (half_pos hρ_pos) (half_pos C.δ_pos),
        lt_of_le_of_lt (min_le_right _ _) (half_lt_self C.δ_pos), fun w hw => ?_⟩
      apply hρ_sub
      change dist w (0 : Plane) < ρ
      rw [dist_zero_right]
      have h1 : ‖w‖ ≤ ‖planeToC w‖ := by
        rw [Prod.norm_def, max_le_iff]
        have hsq := planeToC_norm_sq w
        exact ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg w.2]) (norm_nonneg _),
               abs_le_of_sq_le_sq (by nlinarith [sq_nonneg w.1]) (norm_nonneg _)⟩
      exact lt_of_le_of_lt (h1.trans (hw.trans (min_le_left _ _))) (half_lt_self hρ_pos)
    obtain ⟨r_loc, hr_loc_pos, hr_loc_lt, hloc_avoid⟩ := hr_loc_ex
    let V : Set Plane := {w : Plane | ‖planeToC w‖ < r_loc / 16}
    have hVo : IsOpen V := isOpen_lt planeToC.continuous.norm continuous_const
    have hVsub : V ⊆ (C.freeChart hm1).target := fun w hw => by
      have hw' : ‖planeToC w‖ < r_loc / 16 := hw
      change w.1 ^ 2 + w.2 ^ 2 < C.δ ^ 2
      rw [← planeToC_norm_sq]; exact sq_lt_sq' (by linarith [norm_nonneg (planeToC w)]) (by linarith)
    let U : Set (BInt S) := (C.freeChart hm1).symm '' V
    have hUo : IsOpen U := C.isOpen_image_quot hVo hVsub
    have hb_in : qInt S q ∈ U := ⟨(0, 0), by
      show ‖planeToC (0, 0)‖ < r_loc / 16
      rw [show planeToC (0, 0) = 0 from map_zero planeToC, norm_zero]; positivity,
      by simp [C.freeChart_symm_eq hm1, C.sliceMap_zero]⟩
    have hU_sub : U ⊆ BFreeSet S \ {b₀} := by
      rintro _ ⟨w, hw, rfl⟩
      have hw' : ‖planeToC w‖ < r_loc / 16 := hw
      have hlt : w.1 ^ 2 + w.2 ^ 2 < C.δ ^ 2 := hVsub hw
      refine ⟨⟨C.sliceMap w, ⟨C.sliceMap_regular w hlt, ?_⟩, rfl⟩, hloc_avoid w (by linarith)⟩
      intro θ₁ θ₂ hfix
      obtain ⟨k, p, q', h1, h2, _⟩ := (C.tube_inj θ₁ θ₂ w w hlt hlt).mp hfix
      have hk0 : k.1 = 0 := by omega
      exact ⟨p, q', by simpa [hk0] using h1, by simpa [hk0] using h2⟩
    refine ⟨U, hUo, hb_in, hU_sub, ?_⟩
    rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ ⟨_, Φ, r_k, K, hrk_pos, hrk_le, hK_comp, hK_sub, hΦ_outK, hΦ_cont, hΦ_norm, hΦ_near, hΦ_sp⟩
    let K_loc : Set (BInt S) := (C.freeChart hm1).symm '' {w : Plane | ‖planeToC w‖ ≤ r_loc}
    have hKloc_sub_tgt : {w : Plane | ‖planeToC w‖ ≤ r_loc} ⊆ (C.freeChart hm1).target := fun w hw => by
      have hw' : ‖planeToC w‖ ≤ r_loc := hw
      change w.1 ^ 2 + w.2 ^ 2 < C.δ ^ 2
      rw [← planeToC_norm_sq]
      exact sq_lt_sq' (by linarith [norm_nonneg (planeToC w)]) (lt_of_le_of_lt hw' hr_loc_lt)
    have hKloc_comp : IsCompact K_loc := by
      have hball : IsCompact {w : Plane | ‖planeToC w‖ ≤ r_loc} := by
        have heq : {w : Plane | ‖planeToC w‖ ≤ r_loc} = cToPlane '' Metric.closedBall (0 : ℂ) r_loc := by
          ext w; simp only [Set.mem_ofPred_eq, Set.mem_image, Metric.mem_closedBall, dist_zero_right]
          exact ⟨fun hw => ⟨planeToC w, hw, cToPlane_planeToC w⟩, by rintro ⟨c, hc, rfl⟩; rwa [planeToC_cToPlane]⟩
        rw [heq]; exact (isCompact_closedBall (0 : ℂ) r_loc).image cToPlane.continuous
      exact hball.image_of_continuousOn ((C.freeChart hm1).continuousOn_symm.mono hKloc_sub_tgt)
    have hKloc_sub_reg : K_loc ⊆ BRegSet S := by
      rintro _ ⟨w, hw, rfl⟩
      rw [C.freeChart_symm_eq hm1]
      exact ⟨C.sliceMap w, C.sliceMap_regular w (hKloc_sub_tgt hw), rfl⟩
    have hb₀_not_Kloc : b₀ ∉ K_loc := by rintro ⟨w, hw, heq⟩; exact hloc_avoid w hw heq
    have hrk'_ex : ∃ r_k' : ℝ, 0 < r_k' ∧ r_k' ≤ r_k ∧
        ∀ w : Plane, ‖planeToC w‖ ≤ r_k' → qInt S (C₀.sliceMap w) ∉ K_loc := by
      have hc : ContinuousAt (fun w : Plane => qInt S (C₀.sliceMap w)) (0, 0) :=
        (sliceIntAction S).continuous_proj.continuousAt.comp
          (C₀.sliceMap_smooth.continuousOn.continuousAt
            ((isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).mem_nhds
              (by simp [sq_pos_of_pos C₀.δ_pos])))
      have hmem : ∀ᶠ w in 𝓝 (0, 0), qInt S (C₀.sliceMap w) ∉ K_loc :=
        hc.eventually (hKloc_comp.isClosed.isOpen_compl.mem_nhds (by simpa [C₀.sliceMap_zero] using hb₀_not_Kloc))
      obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.eventually_nhds_iff.mp hmem
      refine ⟨min (ρ / 2) r_k, lt_min (half_pos hρ_pos) hrk_pos, min_le_right _ _, fun w hw => ?_⟩
      apply hρ_sub
      change dist w (0 : Plane) < ρ
      rw [dist_zero_right]
      have h1 : ‖w‖ ≤ ‖planeToC w‖ := by
        rw [Prod.norm_def, max_le_iff]
        have hsq := planeToC_norm_sq w
        exact ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg w.2]) (norm_nonneg _),
               abs_le_of_sq_le_sq (by nlinarith [sq_nonneg w.1]) (norm_nonneg _)⟩
      exact lt_of_le_of_lt (h1.trans (hw.trans (min_le_left _ _))) (half_lt_self hρ_pos)
    obtain ⟨r_k', hrk'_pos, hrk'_le, hrk'_disj⟩ := hrk'_ex
    obtain ⟨Φ', hΦ'_cont, hΦ'_norm, hΦ'_out, hΦ'_sp⟩ :=
      hop_simple_puncture C hm1 hr_loc_pos hr_loc_lt hloc_avoid hw₁ hw₂ hΦ_cont hΦ_norm hΦ_sp
    refine ⟨hU_sub ⟨w₂, hw₂, rfl⟩, Φ', r_k', K ∪ K_loc, hrk'_pos, hrk'_le.trans hrk_le,
      hK_comp.union hKloc_comp, Set.union_subset hK_sub hKloc_sub_reg,
      fun x hx => by
        rw [hΦ'_out x (fun h => hx (Or.inr h))]
        exact hΦ_outK x (fun h => hx (Or.inl h)),
      hΦ'_cont, hΦ'_norm, fun w hw_ne hw_le => ?_, hΦ'_sp⟩
    rw [hΦ'_out _ (hrk'_disj w hw_le)]
    exact hΦ_near w hw_ne (hw_le.trans hrk'_le)
  have hReach_all : BFreeSet S \ {b₀} ⊆ Reachable := by
    let O₁ : Set (BInt S) := Reachable
    let O₂ : Set (BInt S) := (BFreeSet S \ {b₀}) \ Reachable
    have hO₁_open : IsOpen O₁ := by
      rw [isOpen_iff_forall_mem_open]
      intro b hb
      obtain ⟨U, hUo, hbU, _, hconst⟩ := hReach_local b hb.1
      exact ⟨U, fun x hx => hconst b hbU x hx hb, hUo, hbU⟩
    have hO₂_open : IsOpen O₂ := by
      rw [isOpen_iff_forall_mem_open]
      intro b ⟨hb_free, hb_not⟩
      obtain ⟨U, hUo, hbU, hU_sub, hconst⟩ := hReach_local b hb_free
      exact ⟨U, fun x hx => ⟨hU_sub hx, fun hxR => hb_not (hconst x hx b hbU hxR)⟩, hUo, hbU⟩
    have hcov : BFreeSet S \ {b₀} ⊆ O₁ ∪ O₂ := fun b hb => by
      by_cases h : b ∈ Reachable; exact Or.inl h; exact Or.inr ⟨hb, h⟩
    have hne1 : ((BFreeSet S \ {b₀}) ∩ O₁).Nonempty := ⟨b₁, ⟨hb₁_free, hb₁_ne_b₀⟩, hReach_b1⟩
    exact hBFree_punc_conn.isPreconnected.subset_left_of_subset_union hO₁_open hO₂_open
      (Set.disjoint_iff.mpr fun b ⟨h1, h2⟩ => h2.2 h1) hcov hne1
  let b_E : BInt S := E.mapInt (0, 0)
  have hbE_ne_b0 : b_E ≠ b₀ := hE_avoid_all (0, 0) (by norm_num) (by norm_num)
  have hbE_free : b_E ∈ BFreeSet S \ {b₀} :=
    ⟨⟨E.slicePt (0, 0), ⟨E.slicePt_reg (0, 0) (by norm_num) (by norm_num),
      E.slicePt_free (0, 0) (by norm_num) (by norm_num)⟩, rfl⟩, hbE_ne_b0⟩
  obtain ⟨_, Φ_E, r_k, K_E, hrk_pos, hrk_le, hKE_comp, hKE_sub, hΦE_outK, hΦE_cont, hΦE_norm, hΦE_near, hΦE_sp⟩ :=
    hReach_all hbE_free
  -- Step 4: Cancel the puncture at `b_E` using `exists_endStrip_monopole_cancel`!
  obtain ⟨C_E⟩ := regularSliceChart_exists S (E.slicePt_reg (0, 0) (by norm_num) (by norm_num))
  have hmE : C_E.m = 1 := C_E.m_eq_one_iff.mpr (E.slicePt_free (0, 0) (by norm_num) (by norm_num))
  obtain ⟨L_CE, c_E, hcE_norm, ht_CE⟩ := hΦE_sp.in_chart rfl C_E hmE
  obtain ⟨_, L_tr, htr_fd⟩ := E.transition_smooth C_E hmE
  have hE0_tgt : (0, 0) ∈ E.openChart.target := by rw [E.openChart_target]; norm_num
  have hE0_symm : E.openChart.symm (0, 0) = b_E := E.openChart_symm (0, 0) (by norm_num) (by norm_num)
  have hE0_src : b_E ∈ E.openChart.source := hE0_symm ▸ E.openChart.map_target hE0_tgt
  have hCE0_tgt : (0, 0) ∈ (C_E.freeChart hmE).target := by
    change (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 < C_E.δ ^ 2; simp [sq_pos_of_pos C_E.δ_pos]
  have hCE0_symm : (C_E.freeChart hmE).symm (0, 0) = b_E := by
    rw [C_E.freeChart_symm_eq hmE, C_E.sliceMap_zero]; rfl
  have hCE0_src : b_E ∈ (C_E.freeChart hmE).source := hCE0_symm ▸ (C_E.freeChart hmE).map_target hCE0_tgt
  let T_E : Plane → Plane := (C_E.freeChart hmE) ∘ E.openChart.symm
  have hTE0 : T_E (0, 0) = (0, 0) := by
    dsimp only [T_E]
    rw [Function.comp_apply, hE0_symm, ← hCE0_symm, (C_E.freeChart hmE).right_inv hCE0_tgt]
  have hTE_fd : HasFDerivAt T_E (L_tr.symm : Plane →L[ℝ] Plane) (0, 0) := by
    have hcont_TE : ContinuousAt T_E (0, 0) :=
      ((C_E.freeChart hmE).continuousAt (by rw [hE0_symm]; exact hCE0_src)).comp
        (E.openChart.continuousOn_symm.continuousAt (E.openChart.open_target.mem_nhds hE0_tgt))
    have hrinv : ∀ᶠ u in 𝓝 (0, 0), (E.openChart ∘ (C_E.freeChart hmE).symm) (T_E u) = u := by
      have hopen : IsOpen (E.openChart.target ∩ E.openChart.symm ⁻¹' (C_E.freeChart hmE).source) :=
        E.openChart.continuousOn_symm.isOpen_inter_preimage E.openChart.open_target (C_E.freeChart hmE).open_source
      filter_upwards [hopen.mem_nhds ⟨hE0_tgt, Set.mem_preimage.mpr (by rw [hE0_symm]; exact hCE0_src)⟩] with u hu
      simp only [Function.comp_apply, T_E]
      rw [(C_E.freeChart hmE).left_inv hu.2, E.openChart.right_inv hu.1]
    have htr_fd' : HasFDerivAt (E.openChart ∘ (C_E.freeChart hmE).symm) (L_tr : Plane →L[ℝ] Plane) (T_E (0, 0)) := by
      rw [hTE0]; exact htr_fd
    exact htr_fd'.of_local_left_inverse hcont_TE hrinv
  have ht_E : Tendsto (fun u : Plane =>
      Φ_E (E.openChart.symm u) *
        star (planeToC (L_CE (L_tr.symm u)) / (‖planeToC (L_CE (L_tr.symm u))‖ : ℂ)))
      (𝓝[≠] (0, 0)) (𝓝 c_E) := by
    have h1 := simplePuncture_transfer (f := fun w => Φ_E ((C_E.freeChart hmE).symm w)) ht_CE hTE0 hTE_fd
    refine h1.congr' ?_
    have hopen : IsOpen (E.openChart.target ∩ E.openChart.symm ⁻¹' (C_E.freeChart hmE).source) :=
      E.openChart.continuousOn_symm.isOpen_inter_preimage E.openChart.open_target (C_E.freeChart hmE).open_source
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds ⟨hE0_tgt, Set.mem_preimage.mpr (by rw [hE0_symm]; exact hCE0_src)⟩)] with u hu
    have hback : (C_E.freeChart hmE).symm (T_E u) = E.openChart.symm u :=
      (C_E.freeChart hmE).left_inv hu.2
    rw [hback]
  let L_E : Plane ≃L[ℝ] Plane := L_tr.symm.trans L_CE
  obtain ⟨M_adj, hMadj_cont, hMadj_norm, hMadj_out, hMadj_zero⟩ := exists_endStrip_monopole_cancel E L_E
  let Φ_final : BInt S → ℂ := fun x => if x = b_E then c_E else Φ_E x * star (M_adj x)
  have hΦf_cont : ContinuousOn Φ_final ({b₀}ᶜ) := by
    intro x hx
    have hx_ne0 : x ≠ b₀ := hx
    by_cases hxE : x = b_E
    · subst hxE
      refine ContinuousAt.continuousWithinAt ?_
      rw [ContinuousAt, show Φ_final b_E = c_E by simp [Φ_final]]
      have hmap : Tendsto E.openChart (𝓝 b_E) (𝓝 (0, 0)) := by
        have hc := E.openChart.continuousAt hE0_src
        have hv : E.openChart b_E = (0, 0) := by rw [← hE0_symm, E.openChart.right_inv hE0_tgt]
        rw [ContinuousAt, hv] at hc; exact hc
      have hlim_u : Tendsto (fun u : Plane =>
          if u = (0, 0) then c_E
          else Φ_E (E.openChart.symm u) * star (M_adj (E.openChart.symm u))) (𝓝 (0, 0)) (𝓝 c_E) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hball : ∀ᶠ u in 𝓝 (0, 0), ‖planeToC u‖ < 1 / 16 :=
          planeToC.continuous.norm.continuousAt.eventually
            (Iio_mem_nhds (by change ‖planeToC (0, 0)‖ < 1 / 16; rw [show planeToC (0, 0) = 0 from map_zero planeToC, norm_zero]; norm_num))
        have ht_eps := Metric.tendsto_nhds.mp ht_E ε hε
        rw [eventually_nhdsWithin_iff] at ht_eps
        filter_upwards [hball, ht_eps] with u hu_b hu_e
        by_cases hu0 : u = (0, 0)
        · simp [hu0, hε]
        · simp only [hu0, ↓reduceIte, hMadj_zero u hu0 hu_b.le]
          exact hu_e hu0
      refine (hlim_u.comp hmap).congr' ?_
      filter_upwards [E.openChart.open_source.mem_nhds hE0_src] with y hy
      by_cases hyE : y = b_E
      · subst hyE
        have hv : E.openChart b_E = (0, 0) := by rw [← hE0_symm, E.openChart.right_inv hE0_tgt]
        simp [Function.comp_apply, hv, Φ_final]
      · have hne0 : E.openChart y ≠ (0, 0) := fun h0 => hyE (by rw [← E.openChart.left_inv hy, h0, hE0_symm])
        dsimp only [Function.comp_apply, Φ_final]
        simp only [hne0, hyE, ↓reduceIte, E.openChart.left_inv hy]
    · have h1 : ContinuousAt Φ_E x :=
        hΦE_cont.continuousAt ((isClosed_singleton.union isClosed_singleton).isOpen_compl.mem_nhds
          (fun h => h.elim hx_ne0 hxE))
      have h2 : ContinuousAt (fun y => star (M_adj y)) x :=
        continuous_star.continuousAt.comp
          (hMadj_cont.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds hxE))
      refine ((h1.mul h2).congr ?_).continuousWithinAt
      filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hxE] with y hy
      have hy' : y ≠ b_E := hy
      dsimp only [Φ_final]; simp only [hy', ↓reduceIte]; rfl
  have hΦf_norm : ∀ x : BInt S, x ≠ b₀ → ‖Φ_final x‖ = 1 := fun x hx0 => by
    dsimp only [Φ_final]; split_ifs with hE
    · exact hcE_norm
    · rw [norm_mul, norm_star, hΦE_norm x hx0 hE, hMadj_norm x hE, mul_one]
  have hΦf_near : ∀ w : Plane, w ≠ (0, 0) → ‖planeToC w‖ ≤ r_k →
      Φ_final (qInt S (C₀.sliceMap w)) = (planeToC w / (‖planeToC w‖ : ℂ)) ^ m := fun w hw_ne hw_le => by
    have hout := hr_av_spec w (hw_le.trans hrk_le)
    have hneE : qInt S (C₀.sliceMap w) ≠ b_E := fun h => hout ⟨(0, 0), by norm_num, h.symm⟩
    dsimp only [Φ_final]
    simp only [hneE, ↓reduceIte, hMadj_out _ hout, star_one, mul_one]
    exact hΦE_near w hw_ne hw_le
  have hΦf_out : ∀ x : BInt S, x ∉ K_E ∪ (E.mapInt '' {u : Plane | -1 ≤ u.1 ∧ |u.2| ≤ 1}) →
      Φ_final x = 1 := fun x hx => by
    have hxK : x ∉ K_E := fun h => hx (Or.inl h)
    have hxS : x ∉ E.mapInt '' {u : Plane | -1 ≤ u.1 ∧ |u.2| ≤ 1} := fun h => hx (Or.inr h)
    have hneE : x ≠ b_E := fun h => hxS ⟨(0, 0), by norm_num, h.symm⟩
    dsimp only [Φ_final]
    simp only [hneE, ↓reduceIte, hΦE_outK x hxK, hMadj_out x hxS, star_one, mul_one]
  exact ⟨M_thr, E, Φ_final, r_k, K_E, hrk_pos, lt_of_le_of_lt hrk_le hr_av_lt,
    hKE_comp, hKE_sub, hΦf_cont, hΦf_norm, hΦf_near, hΦf_out⟩

/-- **Absence of finite exceptional stabilizers on `sliceIntReg S`:**
every `RegularSliceChart S q₀` on the regular interior `S.SliceInt` has trivial isotropy (`C₀.m = 1`). -/
theorem regularSliceChart_m_eq_one {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt}
    (C₀ : RegularSliceChart S q₀) : C₀.m = 1 := by
  classical
  by_contra hm_ne
  have hm_ge : 2 ≤ C₀.m := by have := C₀.m_pos; omega
  let m : ℕ := C₀.m
  have hm_pos : 0 < m := C₀.m_pos
  have : NeZero m := ⟨hm_pos.ne'⟩
  have : Nontrivial (ZMod m) := ZMod.nontrivial_iff.mpr (by omega)
  let b₀ : BInt S := qInt S q₀
  obtain ⟨_, _, Φ_final, r_k, _, hrk_pos, _, _, _, hΦf_cont, hΦf_norm, hΦf_near, _⟩ :=
    regularSliceChart_exists_monopole_BInt C₀
  -- Step 5: Build the `ZMod m` `CechCocycle` on `S.SliceInt` and derive `(1 : ZMod m) = 0`!
  let O₀ : Set S.SliceInt := qInt S ⁻¹' {b₀}
  have hO₀_closed : IsClosed O₀ := isClosed_singleton.preimage (sliceIntAction S).continuous_proj
  let Φtilde : S.SliceInt → ℂ := fun q => Φ_final (qInt S q)
  have hΦt_cont : ContinuousOn Φtilde O₀ᶜ :=
    hΦf_cont.comp (sliceIntAction S).continuous_proj.continuousOn (fun _ hq => hq)
  have hΦt_norm : ∀ q : S.SliceInt, q ∉ O₀ → ‖Φtilde q‖ = 1 := fun q hq => hΦf_norm (qInt S q) hq
  -- Local diffeomorphism of `F4₀(θ₁, θ₂, w₁, w₂) = axialSlice S θ₁ θ₂ (C₀.sliceMap (w₁, w₂))` at `0`!
  let F4₀ : Coord4 → S.SliceInt := fun x => axialSlice S (x 0) (x 1) (C₀.sliceMap (x 2, x 3))
  let s₀ : Set Coord4 := {x : Coord4 | x 2 ^ 2 + x 3 ^ 2 < C₀.δ ^ 2}
  have hs₀_o : IsOpen s₀ :=
    isOpen_lt (((continuous_apply (2 : Fin 4)).pow 2).add ((continuous_apply (3 : Fin 4)).pow 2))
      continuous_const
  have h0_s₀ : (0 : Coord4) ∈ s₀ := by simp [s₀, sq_pos_of_pos C₀.δ_pos]
  have hF4₀_sm : ContMDiffOn 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞ F4₀ s₀ := by
    have hax : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord4)) 𝓘(ℝ, Coord4) ∞
        (fun p : (ℝ × ℝ) × S.SliceInt => axialSlice S p.1.1 p.1.2 p.2) := axialSlice_smooth S
    have h1 : ContMDiff 𝓘(ℝ, Coord4) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun x : Coord4 => (x 0, x 1)) :=
      (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 0).contMDiff.prodMk
        (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 1).contMDiff
    have h2 : ContMDiffOn 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞ (fun x : Coord4 => C₀.sliceMap (x 2, x 3)) s₀ :=
      C₀.sliceMap_smooth.comp
        (((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 2).prodMk
          (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 3)).contMDiff.contMDiffOn)
        (fun _ hx => hx)
    exact hax.comp_contMDiffOn (h1.contMDiffOn.prodMk h2)
  have hF4₀_bij0 : Function.Bijective (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4₀ 0) := by
    have haux : ∀ {x : Coord4}, x = ![0, 0, 0, 0] →
        Function.Bijective (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4₀ ![0, 0, 0, 0]) →
        Function.Bijective (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4₀ x) := by
      rintro _ rfl h; exact h
    exact haux (by ext i; fin_cases i <;> rfl) (C₀.F4_diffeo (0, 0) (by simp [sq_pos_of_pos C₀.δ_pos]))
  obtain ⟨ρ₀, V_loc, F4₀_inv, hρ₀_pos, hρ₀_sub, hVloc_o, _, hF4₀_img, hF4₀_inj,
      hF4₀_left, hF4₀_right, _, hF4₀inv_sm, _⟩ :=
    local_diffeo_of_bijective_mfderiv rfl hs₀_o h0_s₀ hF4₀_sm hF4₀_bij0
  let η : ℝ := min (ρ₀ / 8) (min (r_k / 4) (C₀.δ / 4))
  have hδ_pos : 0 < C₀.δ := C₀.δ_pos
  have hη_pos : 0 < η := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hη_lt_rk : η < r_k := lt_of_le_of_lt (min_le_right _ _) (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  have hη_lt_δ : η < C₀.δ := lt_of_le_of_lt (min_le_right _ _) (lt_of_le_of_lt (min_le_right _ _) (by linarith))
  have h4η_lt_ρ0 : 4 * η < ρ₀ := lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)) (by linarith)
  -- Box `B_η = {|x 0| < η ∧ |x 1| < η ∧ x 2 ^ 2 + x 3 ^ 2 < η ^ 2} ⊆ Metric.ball 0 ρ₀`!
  let B_η : Set Coord4 := {x : Coord4 | |x 0| < η ∧ |x 1| < η ∧ x 2 ^ 2 + x 3 ^ 2 < η ^ 2}
  have hBη_open : IsOpen B_η :=
    (isOpen_lt (continuous_apply (0 : Fin 4)).abs continuous_const).inter
      ((isOpen_lt (continuous_apply (1 : Fin 4)).abs continuous_const).inter
        (isOpen_lt (((continuous_apply (2 : Fin 4)).pow 2).add ((continuous_apply (3 : Fin 4)).pow 2))
          continuous_const))
  have hBη_sub_ball : B_η ⊆ Metric.ball (0 : Coord4) ρ₀ := fun x hx => by
    have hx23 : x 2 ^ 2 + x 3 ^ 2 < η ^ 2 := hx.2.2
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hρ₀_pos]
    intro i; fin_cases i
    · exact lt_trans hx.1 (by linarith)
    · exact lt_trans hx.2.1 (by linarith)
    · change |x 2| < ρ₀
      have h2 : |x 2| < η := abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (x 3)]) hη_pos.le
      exact lt_trans h2 (by linarith)
    · change |x 3| < ρ₀
      have h3 : |x 3| < η := abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (x 2)]) hη_pos.le
      exact lt_trans h3 (by linarith)
  -- Stabilizer discreteness inside `(-4η, 4η)²` directly from `hF4₀_inj`!
  have hstab_discr : ∀ s₁ s₂ : ℝ, |s₁| < 4 * η → |s₂| < 4 * η →
      axialSlice S s₁ s₂ q₀ = q₀ → s₁ = 0 ∧ s₂ = 0 := by
    intro s₁ s₂ hs₁ hs₂ hfix
    have hxU : (![s₁, s₂, 0, 0] : Coord4) ∈ Metric.ball (0 : Coord4) ρ₀ := by
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hρ₀_pos]
      intro i; fin_cases i
      · exact lt_trans hs₁ h4η_lt_ρ0
      · exact lt_trans hs₂ h4η_lt_ρ0
      · simpa using hρ₀_pos
      · simpa using hρ₀_pos
    have h0U : (0 : Coord4) ∈ Metric.ball (0 : Coord4) ρ₀ := Metric.mem_ball_self hρ₀_pos
    have hF_eq : F4₀ ![s₁, s₂, 0, 0] = F4₀ 0 := by
      simp [F4₀, C₀.sliceMap_zero, axialSlice_zero, hfix]
    have hx0 := hF4₀_inj hxU h0U hF_eq
    exact ⟨congrFun hx0 0, congrFun hx0 1⟩
  -- Uniqueness of residue `k : Fin m` in `C₀.stab_iff`!
  have hstab_k_uniq : ∀ (k₁ k₂ : Fin m) (p₁ q₁ p₂ q₂ : ℤ),
      (k₁.1 : ℝ) * C₀.α₁ + p₁ * (2 * Real.pi) = (k₂.1 : ℝ) * C₀.α₁ + p₂ * (2 * Real.pi) →
      (k₁.1 : ℝ) * C₀.α₂ + q₁ * (2 * Real.pi) = (k₂.1 : ℝ) * C₀.α₂ + q₂ * (2 * Real.pi) →
      k₁ = k₂ := by
    intro k₁ k₂ p₁ q₁ p₂ q₂ h1 h2
    have hgen_n : ∀ (n : ℕ) (w : Plane), w.1 ^ 2 + w.2 ^ 2 < C₀.δ ^ 2 →
        axialSlice S ((n : ℝ) * C₀.α₁) ((n : ℝ) * C₀.α₂) (C₀.sliceMap w) =
        C₀.sliceMap (rotPlane ((n : ℝ) * (2 * Real.pi / m)) w) := fun n => by
      induction n with
      | zero => intro w _; simp [axialSlice_zero, rotPlane_zero]
      | succ n ih =>
        intro w hw
        have h1' : ((n + 1 : ℕ) : ℝ) * C₀.α₁ = C₀.α₁ + (n : ℝ) * C₀.α₁ := by push_cast; ring
        have h2' : ((n + 1 : ℕ) : ℝ) * C₀.α₂ = C₀.α₂ + (n : ℝ) * C₀.α₂ := by push_cast; ring
        rw [h1', h2', axialSlice_add, ih w hw, C₀.sliceMap_gen_equiv _ (by rw [rotPlane_sq_norm]; exact hw),
          ← rotPlane_add]
        congr 2; push_cast; ring
    have hid : axialSlice S ((k₁.1 : ℝ) * C₀.α₁ - (k₂.1 : ℝ) * C₀.α₁)
        ((k₁.1 : ℝ) * C₀.α₂ - (k₂.1 : ℝ) * C₀.α₂) = id := by
      funext q
      have hd1 : (k₁.1 : ℝ) * C₀.α₁ - (k₂.1 : ℝ) * C₀.α₁ = (p₂ - p₁ : ℤ) * (2 * Real.pi) := by push_cast; linarith
      have hd2 : (k₁.1 : ℝ) * C₀.α₂ - (k₂.1 : ℝ) * C₀.α₂ = (q₂ - q₁ : ℤ) * (2 * Real.pi) := by push_cast; linarith
      rw [hd1, hd2]
      simpa [axialSlice_zero] using axialSlice_period_z S (p₂ - p₁) (q₂ - q₁) 0 0 q
    have hact_k : ∀ n : ℕ,
        mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S ((n : ℝ) * C₀.α₁) ((n : ℝ) * C₀.α₂)) q₀ C₀.e₁ =
        Real.cos ((n : ℝ) * (2 * Real.pi / m)) • C₀.e₁ +
          Real.sin ((n : ℝ) * (2 * Real.pi / m)) • C₀.e₂ ∧
        mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S ((n : ℝ) * C₀.α₁) ((n : ℝ) * C₀.α₂)) q₀ C₀.e₂ =
        (-Real.sin ((n : ℝ) * (2 * Real.pi / m))) • C₀.e₁ +
          Real.cos ((n : ℝ) * (2 * Real.pi / m)) • C₀.e₂ := fun n => by
      induction n with
      | zero =>
        have h0 : axialSlice S ((0 : ℕ) * C₀.α₁) ((0 : ℕ) * C₀.α₂) = id := by
          funext q; simp [axialSlice_zero]
        rw [h0, mfderiv_id]; simp
      | succ n ih =>
        have hfix_n : axialSlice S ((n : ℝ) * C₀.α₁) ((n : ℝ) * C₀.α₂) q₀ = q₀ := by
          have := hgen_n n (0, 0) (by simp [sq_pos_of_pos C₀.δ_pos])
          simpa [C₀.sliceMap_zero, rotPlane] using this
        have h1' : ((n + 1 : ℕ) : ℝ) * C₀.α₁ = C₀.α₁ + (n : ℝ) * C₀.α₁ := by push_cast; ring
        have h2' : ((n + 1 : ℕ) : ℝ) * C₀.α₂ = C₀.α₂ + (n : ℝ) * C₀.α₂ := by push_cast; ring
        have hcomp_f : axialSlice S (((n + 1 : ℕ) : ℝ) * C₀.α₁) (((n + 1 : ℕ) : ℝ) * C₀.α₂) =
            axialSlice S C₀.α₁ C₀.α₂ ∘ axialSlice S ((n : ℝ) * C₀.α₁) ((n : ℝ) * C₀.α₂) := by
          funext q; rw [h1', h2', axialSlice_add]; rfl
        have hsm : ∀ a b : ℝ, MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S a b) q₀ := fun a b =>
          ((axialSlice_smooth S).comp ((contMDiff_const.prodMk contMDiff_const).prodMk contMDiff_id)).mdifferentiable (by simp) q₀
        have hstep : ∀ v : TangentSpace 𝓘(ℝ, Coord4) q₀,
            mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4)
              (axialSlice S (((n + 1 : ℕ) : ℝ) * C₀.α₁) (((n + 1 : ℕ) : ℝ) * C₀.α₂)) q₀ v =
            mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S C₀.α₁ C₀.α₂) q₀
              (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S ((n : ℝ) * C₀.α₁) ((n : ℝ) * C₀.α₂)) q₀ v) := fun v => by
          rw [hcomp_f]
          have hc := mfderiv_comp_apply (I := 𝓘(ℝ, Coord4)) (I' := 𝓘(ℝ, Coord4)) (I'' := 𝓘(ℝ, Coord4))
            q₀ (by rw [hfix_n]; exact hsm C₀.α₁ C₀.α₂) (hsm _ _) v
          have hpt : ∀ {q' : S.SliceInt} (_ : q' = q₀) (u : TangentSpace 𝓘(ℝ, Coord4) q'),
              mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S C₀.α₁ C₀.α₂) q' u =
                mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S C₀.α₁ C₀.α₂) q₀
                  ((tangentSpaceCast 𝓘(ℝ, Coord4) q' q₀).toContinuousLinearMap u) := by
            rintro _ rfl u; rfl
          exact hc.trans (by rw [hpt hfix_n]; rfl)
        have hadd_arg : ((n + 1 : ℕ) : ℝ) * (2 * Real.pi / m) = 2 * Real.pi / m + (n : ℝ) * (2 * Real.pi / m) := by
          push_cast; ring
        have hge1 : mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S C₀.α₁ C₀.α₂) q₀ C₀.e₁ =
            Real.cos (2 * Real.pi / m) • C₀.e₁ + Real.sin (2 * Real.pi / m) • C₀.e₂ := C₀.gen_rot_e₁
        have hge2 : mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S C₀.α₁ C₀.α₂) q₀ C₀.e₂ =
            (-Real.sin (2 * Real.pi / m)) • C₀.e₁ + Real.cos (2 * Real.pi / m) • C₀.e₂ := C₀.gen_rot_e₂
        have hlin : ∀ (a b c d : ℝ) (u v : TangentSpace 𝓘(ℝ, Coord4) q₀),
            a • (c • u + d • v) + b • ((-d) • u + c • v) =
            (c * a - d * b) • u + (d * a + c * b) • v := fun a b c d u v => by
          simp only [smul_add, neg_smul, smul_neg, smul_smul, sub_eq_add_neg, add_smul]
          rw [show a * c = c * a by ring, show a * d = d * a by ring,
              show b * d = d * b by ring, show b * c = c * b by ring]
          abel
        have hlin2 : ∀ (a b c d : ℝ) (u v : TangentSpace 𝓘(ℝ, Coord4) q₀),
            (-b) • (c • u + d • v) + a • ((-d) • u + c • v) =
            (-(d * a + c * b)) • u + (c * a - d * b) • v := fun a b c d u v => by
          rw [hlin (-b) a c d u v]
          congr 1
          · congr 1; ring
          · congr 1; ring
        constructor
        · rw [hstep C₀.e₁, ih.1, map_add, map_smul, map_smul, hge1, hge2,
            hadd_arg, Real.cos_add, Real.sin_add]
          exact hlin _ _ _ _ C₀.e₁ C₀.e₂
        · rw [hstep C₀.e₂, ih.2, map_add, map_smul, map_smul, hge1, hge2,
            hadd_arg, Real.cos_add, Real.sin_add]
          exact hlin2 _ _ _ _ C₀.e₁ C₀.e₂
    have heq_f : axialSlice S ((k₁.1 : ℝ) * C₀.α₁) ((k₁.1 : ℝ) * C₀.α₂) =
        axialSlice S ((k₂.1 : ℝ) * C₀.α₁) ((k₂.1 : ℝ) * C₀.α₂) := by
      funext q
      have h1' : (k₁.1 : ℝ) * C₀.α₁ = ((k₁.1 : ℝ) * C₀.α₁ - (k₂.1 : ℝ) * C₀.α₁) + (k₂.1 : ℝ) * C₀.α₁ := by ring
      have h2' : (k₁.1 : ℝ) * C₀.α₂ = ((k₁.1 : ℝ) * C₀.α₂ - (k₂.1 : ℝ) * C₀.α₂) + (k₂.1 : ℝ) * C₀.α₂ := by ring
      rw [h1', h2', axialSlice_add, hid]; rfl
    have hvec_eq : Real.cos ((k₁.1 : ℝ) * (2 * Real.pi / m)) • C₀.e₁ +
          Real.sin ((k₁.1 : ℝ) * (2 * Real.pi / m)) • C₀.e₂ =
        Real.cos ((k₂.1 : ℝ) * (2 * Real.pi / m)) • C₀.e₁ +
          Real.sin ((k₂.1 : ℝ) * (2 * Real.pi / m)) • C₀.e₂ := by
      rw [← (hact_k k₁.1).1, ← (hact_k k₂.1).1, heq_f]
    have hcos_eq : Real.cos ((k₁.1 : ℝ) * (2 * Real.pi / m)) = Real.cos ((k₂.1 : ℝ) * (2 * Real.pi / m)) := by
      have h := congrArg (fun v => (gSlice S).form q₀ C₀.e₁ v) hvec_eq
      simp only [map_add, map_smul, smul_eq_mul, C₀.e₁_unit, C₀.e₁₂_orth, mul_one, mul_zero, add_zero] at h
      exact h
    have hsin_eq : Real.sin ((k₁.1 : ℝ) * (2 * Real.pi / m)) = Real.sin ((k₂.1 : ℝ) * (2 * Real.pi / m)) := by
      have h := congrArg (fun v => (gSlice S).form q₀ C₀.e₂ v) hvec_eq
      rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, (gSlice S).symmetric q₀ C₀.e₂ C₀.e₁,
        C₀.e₁₂_orth, C₀.e₂_unit] at h
      simpa using h
    have hexp_eq : Complex.exp (((k₁.1 : ℝ) * (2 * Real.pi / m) : ℂ) * Complex.I) =
        Complex.exp (((k₂.1 : ℝ) * (2 * Real.pi / m) : ℂ) * Complex.I) := by
      have hc : ∀ n : ℕ, (((n : ℝ) * (2 * Real.pi / m) : ℝ) : ℂ) = ((n : ℝ) * (2 * Real.pi / m) : ℂ) := by
        intro n; push_cast; rfl
      rw [← hc k₁.1, ← hc k₂.1, Complex.exp_mul_I, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_sin,
        hcos_eq, hsin_eq]
    have hz_eq : (k₁.1 : ZMod m) = (k₂.1 : ZMod m) := by
      apply zmod_exp_root_inj hm_pos
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt k₁.2, Nat.mod_eq_of_lt k₂.2] using hexp_eq
    have hval := congrArg ZMod.val hz_eq
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt k₁.2, Nat.mod_eq_of_lt k₂.2] at hval
    exact Fin.ext hval
  -- Define open cover `W : (ℝ ⊕ (ℝ × ℝ)) → Set S.SliceInt` and local `m`-th roots!
  let W_out : ℝ → Set S.SliceInt := fun θ =>
    {q : S.SliceInt | q ∉ O₀ ∧ Complex.exp ((-((m : ℝ) * θ) : ℂ) * Complex.I) * Φtilde q ∈ Complex.slitPlane}
  let W_in : ℝ × ℝ → Set S.SliceInt := fun a =>
    (axialSliceHomeo S a.1 a.2) '' (F4₀ '' B_η)
  let W : ℝ ⊕ (ℝ × ℝ) → Set S.SliceInt := Sum.elim W_out W_in
  have hF4₀_Bη_open : IsOpen (F4₀ '' B_η) := by
    have hpre : V_loc ∩ F4₀_inv ⁻¹' B_η = F4₀ '' B_η := by
      ext q; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
      constructor
      · rintro ⟨hqV, hinvB⟩
        exact ⟨F4₀_inv q, hinvB, hF4₀_right q hqV⟩
      · rintro ⟨x, hxB, rfl⟩
        have hxU : x ∈ Metric.ball (0 : Coord4) ρ₀ := hBη_sub_ball hxB
        exact ⟨hF4₀_img ▸ ⟨x, hxU, rfl⟩, by rwa [hF4₀_left x hxU]⟩
    exact hpre ▸ (hF4₀inv_sm.continuousOn.isOpen_inter_preimage hVloc_o hBη_open)
  have hW_open : ∀ i, IsOpen (W i) := by
    rintro (θ | a)
    · have hcont : ContinuousOn (fun q => Complex.exp ((-((m : ℝ) * θ) : ℂ) * Complex.I) * Φtilde q) O₀ᶜ :=
        continuousOn_const.mul hΦt_cont
      exact hcont.isOpen_inter_preimage hO₀_closed.isOpen_compl Complex.isOpen_slitPlane
    · exact (axialSliceHomeo S a.1 a.2).isOpenMap _ hF4₀_Bη_open
  have hW_cover : ∀ q : S.SliceInt, ∃ i, q ∈ W i := fun q => by
    by_cases hq : q ∈ O₀
    · obtain ⟨a₁, a₂, ha⟩ := ((sliceIntAction S).proj_eq_iff q₀ q).mp hq.symm
      refine ⟨Sum.inr (a₁, a₂), q₀, ⟨0, ?_, ?_⟩, ha⟩
      · simp [B_η, hη_pos]
      · simp [F4₀, C₀.sliceMap_zero, axialSlice_zero]
    · let θ : ℝ := Complex.arg (Φtilde q) / m
      refine ⟨Sum.inl θ, hq, ?_⟩
      have hnorm : ‖Φtilde q‖ = 1 := hΦt_norm q hq
      have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      have harg : (-((m : ℝ) * θ) : ℂ) = ((-Complex.arg (Φtilde q) : ℝ) : ℂ) := by
        dsimp only [θ]; push_cast; field_simp [hm_ne]
      have hval : Complex.exp ((-((m : ℝ) * θ) : ℂ) * Complex.I) * Φtilde q = 1 := by
        have hdecomp := Complex.norm_mul_exp_arg_mul_I (Φtilde q)
        rw [hnorm, Complex.ofReal_one, one_mul] at hdecomp
        rw [harg]
        calc Complex.exp (((-Complex.arg (Φtilde q) : ℝ) : ℂ) * Complex.I) * Φtilde q
            = Complex.exp (((-Complex.arg (Φtilde q) : ℝ) : ℂ) * Complex.I) *
                Complex.exp ((Complex.arg (Φtilde q) : ℂ) * Complex.I) := by rw [hdecomp]
          _ = Complex.exp (0 : ℂ) := by rw [← Complex.exp_add]; congr 1; push_cast; ring
          _ = 1 := Complex.exp_zero
      change Complex.exp ((-((m : ℝ) * θ) : ℂ) * Complex.I) * Φtilde q ∈ Complex.slitPlane
      rw [hval]
      exact Or.inl (by norm_num)
  -- Helper: coordinates in `B_η` for points of `W_in a`:
  let coordIn : (ℝ × ℝ) → S.SliceInt → Coord4 := fun a q =>
    F4₀_inv (axialSlice S (-a.1) (-a.2) q)
  have hcoordIn_spec : ∀ a q, q ∈ W_in a →
      coordIn a q ∈ B_η ∧
      axialSlice S (a.1 + coordIn a q 0) (a.2 + coordIn a q 1) (C₀.sliceMap (coordIn a q 2, coordIn a q 3)) = q := by
    intro a q hq
    rcases hq with ⟨_, ⟨x, hxB, rfl⟩, rfl⟩
    have hxU : x ∈ Metric.ball (0 : Coord4) ρ₀ := hBη_sub_ball hxB
    have hinv : coordIn a (axialSlice S a.1 a.2 (F4₀ x)) = x := by
      dsimp only [coordIn]
      rw [← axialSlice_add, neg_add_cancel, neg_add_cancel, axialSlice_zero, hF4₀_left x hxU]
    change coordIn a (axialSlice S a.1 a.2 (F4₀ x)) ∈ B_η ∧
      axialSlice S (a.1 + coordIn a (axialSlice S a.1 a.2 (F4₀ x)) 0)
        (a.2 + coordIn a (axialSlice S a.1 a.2 (F4₀ x)) 1)
        (C₀.sliceMap (coordIn a (axialSlice S a.1 a.2 (F4₀ x)) 2,
          coordIn a (axialSlice S a.1 a.2 (F4₀ x)) 3)) = axialSlice S a.1 a.2 (F4₀ x)
    rw [hinv]
    exact ⟨hxB, by dsimp only [F4₀]; rw [axialSlice_add]⟩
  have hcoordIn_cont : ∀ a, ContinuousOn (coordIn a) (W_in a) := fun a => by
    refine hF4₀inv_sm.continuousOn.comp
      ((axialSliceHomeo S (-a.1) (-a.2)).continuous.continuousOn) ?_
    rintro q ⟨_, ⟨x, hxB, rfl⟩, rfl⟩
    change axialSlice S (-a.1) (-a.2) (axialSlice S a.1 a.2 (F4₀ x)) ∈ V_loc
    rw [← axialSlice_add, neg_add_cancel, neg_add_cancel, axialSlice_zero]
    exact hF4₀_img ▸ ⟨x, hBη_sub_ball hxB, rfl⟩
  -- Local `m`-th root sections `s_out`, `s_in`:
  let s_out : ℝ → S.SliceInt → ℂ := fun θ q =>
    Complex.exp (((θ + Complex.arg (Complex.exp ((-((m : ℝ) * θ) : ℂ) * Complex.I) * Φtilde q) / m : ℝ) : ℂ) * Complex.I)
  let s_in : (ℝ × ℝ) → S.SliceInt → ℂ := fun a q =>
    let x := coordIn a q
    planeToC (x 2, x 3) / (‖planeToC (x 2, x 3)‖ : ℂ)
  let s_sec : (ℝ ⊕ (ℝ × ℝ)) → S.SliceInt → ℂ := Sum.elim s_out s_in
  have hs_out_pow : ∀ θ q, q ∈ W_out θ → (s_out θ q) ^ m = Φtilde q := fun θ q hq => by
    dsimp only [s_out]
    rw [← Complex.exp_nat_mul]
    set z : ℂ := Complex.exp ((-((m : ℝ) * θ) : ℂ) * Complex.I) * Φtilde q
    have hz_norm : ‖z‖ = 1 := by
      dsimp only [z]
      rw [norm_mul, hΦt_norm q hq.1, mul_one]
      have hre : (-((m : ℝ) * θ) : ℂ) = (((-((m : ℝ) * θ) : ℝ) : ℂ)) := by push_cast; rfl
      rw [hre, Complex.norm_exp_ofReal_mul_I]
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    have hmul : (m : ℂ) * (((θ + Complex.arg z / m : ℝ) : ℂ) * Complex.I) =
        (((m : ℝ) * θ : ℝ) : ℂ) * Complex.I + (Complex.arg z : ℂ) * Complex.I := by
      push_cast; field_simp [hm_ne]
    have hdecomp := Complex.norm_mul_exp_arg_mul_I z
    rw [hz_norm, Complex.ofReal_one, one_mul] at hdecomp
    rw [hmul, Complex.exp_add, hdecomp]
    dsimp only [z]
    rw [← mul_assoc, ← Complex.exp_add]
    have h0 : (((m : ℝ) * θ : ℝ) : ℂ) * Complex.I + ((-((m : ℝ) * θ) : ℂ) * Complex.I) = 0 := by
      push_cast; ring
    rw [h0, Complex.exp_zero, one_mul]
  have hs_out_ne : ∀ θ q, s_out θ q ≠ 0 := fun _ _ => Complex.exp_ne_zero _
  have hs_out_cont : ∀ θ, ContinuousOn (s_out θ) (W_out θ) := fun θ => by
    intro q hq
    have hmul_c : ContinuousAt (fun y => Complex.exp ((-((m : ℝ) * θ) : ℂ) * Complex.I) * Φtilde y) q :=
      continuousAt_const.mul (hΦt_cont.continuousAt (hO₀_closed.isOpen_compl.mem_nhds hq.1))
    have harg_c : ContinuousAt (fun y => Complex.arg (Complex.exp ((-((m : ℝ) * θ) : ℂ) * Complex.I) * Φtilde y)) q :=
      ContinuousAt.comp (g := Complex.arg)
        (f := fun y => Complex.exp ((-((m : ℝ) * θ) : ℂ) * Complex.I) * Φtilde y)
        (Complex.continuousAt_arg hq.2) hmul_c
    have hre_c : ContinuousAt (fun y => θ + Complex.arg (Complex.exp ((-((m : ℝ) * θ) : ℂ) * Complex.I) * Φtilde y) / m) q :=
      continuousAt_const.add (harg_c.div_const (m : ℝ))
    exact (Complex.continuous_exp.continuousAt.comp
      ((Complex.continuous_ofReal.continuousAt.comp hre_c).mul continuousAt_const)).continuousWithinAt
  have hs_in_w_ne : ∀ a q, q ∈ W_in a → q ∉ O₀ → (coordIn a q 2, coordIn a q 3) ≠ (0, 0) := by
    intro a q hqa hqO h0
    apply hqO
    have hspec := (hcoordIn_spec a q hqa).2
    rw [h0, C₀.sliceMap_zero] at hspec
    exact (((sliceIntAction S).proj_eq_iff q₀ q).mpr ⟨a.1 + coordIn a q 0, a.2 + coordIn a q 1, hspec⟩).symm
  have hs_in_pow : ∀ a q, q ∈ W_in a → q ∉ O₀ → (s_in a q) ^ m = Φtilde q := fun a q hqa hqO => by
    have hspec := hcoordIn_spec a q hqa
    have hw_ne : (coordIn a q 2, coordIn a q 3) ≠ (0, 0) := hs_in_w_ne a q hqa hqO
    have hw_le : ‖planeToC (coordIn a q 2, coordIn a q 3)‖ ≤ r_k := by
      have hsq : ‖planeToC (coordIn a q 2, coordIn a q 3)‖ ^ 2 < η ^ 2 := by
        rw [planeToC_norm_sq]; exact hspec.1.2.2
      have hlt : ‖planeToC (coordIn a q 2, coordIn a q 3)‖ < η :=
        lt_of_pow_lt_pow_left₀ 2 hη_pos.le hsq
      linarith
    have hq_proj : qInt S q = qInt S (C₀.sliceMap (coordIn a q 2, coordIn a q 3)) :=
      calc qInt S q
          = qInt S (axialSlice S (a.1 + coordIn a q 0) (a.2 + coordIn a q 1)
              (C₀.sliceMap (coordIn a q 2, coordIn a q 3))) := congrArg (qInt S) hspec.2.symm
        _ = qInt S (C₀.sliceMap (coordIn a q 2, coordIn a q 3)) :=
            (sliceIntAction S).proj_act _ _ _
    change (planeToC (coordIn a q 2, coordIn a q 3) / (‖planeToC (coordIn a q 2, coordIn a q 3)‖ : ℂ)) ^ m =
      Φ_final (qInt S q)
    rw [hq_proj, hΦf_near _ hw_ne hw_le]
  have hs_in_ne : ∀ a q, q ∈ W_in a → q ∉ O₀ → s_in a q ≠ 0 := fun a q hqa hqO => by
    have hw_ne := hs_in_w_ne a q hqa hqO
    have hcn : planeToC (coordIn a q 2, coordIn a q 3) ≠ 0 := (planeToC_eq_zero_iff _).not.mpr hw_ne
    exact div_ne_zero hcn (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hcn))
  have hs_in_cont : ∀ a, ContinuousOn (s_in a) (W_in a \ O₀) := fun a => by
    intro q ⟨hqa, hqO⟩
    have hcw : ContinuousAt (fun y => planeToC (coordIn a y 2, coordIn a y 3)) q :=
      planeToC.continuous.continuousAt.comp
        (((continuous_apply (2 : Fin 4)).continuousAt.comp ((hcoordIn_cont a).continuousAt ((hW_open (.inr a)).mem_nhds hqa))).prodMk
          ((continuous_apply (3 : Fin 4)).continuousAt.comp ((hcoordIn_cont a).continuousAt ((hW_open (.inr a)).mem_nhds hqa))))
    have hcn : planeToC (coordIn a q 2, coordIn a q 3) ≠ 0 :=
      (planeToC_eq_zero_iff _).not.mpr (hs_in_w_ne a q hqa hqO)
    exact (hcw.div (Complex.continuous_ofReal.continuousAt.comp hcw.norm)
      (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hcn))).continuousWithinAt
  have hs_pow : ∀ i q, q ∈ W i → q ∉ O₀ → (s_sec i q) ^ m = Φtilde q := by
    rintro (θ | a) q hq hqO
    · exact hs_out_pow θ q hq
    · exact hs_in_pow a q hq hqO
  have hs_ne : ∀ i q, q ∈ W i → q ∉ O₀ → s_sec i q ≠ 0 := by
    rintro (θ | a) q hq hqO
    · exact hs_out_ne θ q
    · exact hs_in_ne a q hq hqO
  have hs_cont : ∀ i, ContinuousOn (s_sec i) (W i \ O₀) := by
    rintro (θ | a)
    · exact (hs_out_cont θ).mono Set.sdiff_subset
    · exact hs_in_cont a
  -- Exact transition on inner overlaps `W_in a ∩ W_in b`:
  have hinner_overlap : ∀ (a b : ℝ × ℝ) (q : S.SliceInt), q ∈ W_in a → q ∈ W_in b →
      ∃ (k : Fin m) (p₁ q₁ : ℤ),
        b.1 - a.1 + coordIn b q 0 - coordIn a q 0 = (k.1 : ℝ) * C₀.α₁ + p₁ * (2 * Real.pi) ∧
        b.2 - a.2 + coordIn b q 1 - coordIn a q 1 = (k.1 : ℝ) * C₀.α₂ + q₁ * (2 * Real.pi) ∧
        rotPlane ((k.1 : ℝ) * (2 * Real.pi / m)) (coordIn b q 2, coordIn b q 3) =
          (coordIn a q 2, coordIn a q 3) := by
    intro a b q hqa hqb
    have hsp_a := hcoordIn_spec a q hqa
    have hsp_b := hcoordIn_spec b q hqb
    have hax : axialSlice S (b.1 - a.1 + coordIn b q 0 - coordIn a q 0)
        (b.2 - a.2 + coordIn b q 1 - coordIn a q 1)
        (C₀.sliceMap (coordIn b q 2, coordIn b q 3)) =
        C₀.sliceMap (coordIn a q 2, coordIn a q 3) := by
      have h1 : axialSlice S (b.1 + coordIn b q 0) (b.2 + coordIn b q 1)
          (C₀.sliceMap (coordIn b q 2, coordIn b q 3)) =
          axialSlice S (a.1 + coordIn a q 0) (a.2 + coordIn a q 1)
            (C₀.sliceMap (coordIn a q 2, coordIn a q 3)) := hsp_b.2.trans hsp_a.2.symm
      have h2 := congrArg (axialSlice S (-(a.1 + coordIn a q 0)) (-(a.2 + coordIn a q 1))) h1
      rw [← axialSlice_add, ← axialSlice_add, neg_add_cancel, neg_add_cancel, axialSlice_zero] at h2
      convert h2 using 2 <;> ring
    have hwa : coordIn a q 2 ^ 2 + coordIn a q 3 ^ 2 < C₀.δ ^ 2 :=
      lt_trans hsp_a.1.2.2 (sq_lt_sq' (by linarith) hη_lt_δ)
    have hwb : coordIn b q 2 ^ 2 + coordIn b q 3 ^ 2 < C₀.δ ^ 2 :=
      lt_trans hsp_b.1.2.2 (sq_lt_sq' (by linarith) hη_lt_δ)
    exact (C₀.tube_inj _ _ _ _ hwb hwa).mp hax
  -- Uniqueness & constancy of `k : Fin m` on the ENTIRE intersection `W_in a ∩ W_in b`!
  have hinner_const : ∀ (a b : ℝ × ℝ) (q q' : S.SliceInt),
      q ∈ W_in a → q ∈ W_in b → q' ∈ W_in a → q' ∈ W_in b →
      ∀ (k k' : Fin m) (p₁ q₁ p₁' q₁' : ℤ),
        b.1 - a.1 + coordIn b q 0 - coordIn a q 0 = (k.1 : ℝ) * C₀.α₁ + p₁ * (2 * Real.pi) →
        b.2 - a.2 + coordIn b q 1 - coordIn a q 1 = (k.1 : ℝ) * C₀.α₂ + q₁ * (2 * Real.pi) →
        b.1 - a.1 + coordIn b q' 0 - coordIn a q' 0 = (k'.1 : ℝ) * C₀.α₁ + p₁' * (2 * Real.pi) →
        b.2 - a.2 + coordIn b q' 1 - coordIn a q' 1 = (k'.1 : ℝ) * C₀.α₂ + q₁' * (2 * Real.pi) →
        k = k' := by
    intro a b q q' hqa hqb hq'a hq'b k k' p₁ q₁ p₁' q₁' he1 he2 he1' he2'
    have hsp_a := (hcoordIn_spec a q hqa).1
    have hsp_b := (hcoordIn_spec b q hqb).1
    have hsp_a' := (hcoordIn_spec a q' hq'a).1
    have hsp_b' := (hcoordIn_spec b q' hq'b).1
    let d₁ : ℝ := (coordIn b q 0 - coordIn b q' 0) - (coordIn a q 0 - coordIn a q' 0)
    let d₂ : ℝ := (coordIn b q 1 - coordIn b q' 1) - (coordIn a q 1 - coordIn a q' 1)
    have hd1_lt : |d₁| < 4 * η := by
      have h1 := abs_lt.mp hsp_b.1; have h2 := abs_lt.mp hsp_b'.1
      have h3 := abs_lt.mp hsp_a.1; have h4 := abs_lt.mp hsp_a'.1
      exact abs_lt.mpr ⟨by dsimp only [d₁]; linarith, by dsimp only [d₁]; linarith⟩
    have hd2_lt : |d₂| < 4 * η := by
      have h1 := abs_lt.mp hsp_b.2.1; have h2 := abs_lt.mp hsp_b'.2.1
      have h3 := abs_lt.mp hsp_a.2.1; have h4 := abs_lt.mp hsp_a'.2.1
      exact abs_lt.mpr ⟨by dsimp only [d₂]; linarith, by dsimp only [d₂]; linarith⟩
    have hd1_eq : d₁ = ((k.1 : ℝ) * C₀.α₁ + p₁ * (2 * Real.pi)) - ((k'.1 : ℝ) * C₀.α₁ + p₁' * (2 * Real.pi)) := by
      dsimp only [d₁]; linarith
    have hd2_eq : d₂ = ((k.1 : ℝ) * C₀.α₂ + q₁ * (2 * Real.pi)) - ((k'.1 : ℝ) * C₀.α₂ + q₁' * (2 * Real.pi)) := by
      dsimp only [d₂]; linarith
    have hfix_k : ∀ (j : Fin m) (p q₂ : ℤ),
        axialSlice S ((j.1 : ℝ) * C₀.α₁ + p * (2 * Real.pi))
          ((j.1 : ℝ) * C₀.α₂ + q₂ * (2 * Real.pi)) q₀ = q₀ := fun j p q₂ =>
      (C₀.stab_iff _ _).mpr ⟨j, p, q₂, rfl, rfl⟩
    have hfix_d : axialSlice S d₁ d₂ q₀ = q₀ := by
      rw [hd1_eq, hd2_eq]
      have hinv_k' : axialSlice S (-((k'.1 : ℝ) * C₀.α₁ + p₁' * (2 * Real.pi)))
          (-((k'.1 : ℝ) * C₀.α₂ + q₁' * (2 * Real.pi))) q₀ = q₀ := by
        have h := congrArg (axialSlice S (-((k'.1 : ℝ) * C₀.α₁ + p₁' * (2 * Real.pi)))
          (-((k'.1 : ℝ) * C₀.α₂ + q₁' * (2 * Real.pi)))) (hfix_k k' p₁' q₁')
        rw [← axialSlice_add, neg_add_cancel, neg_add_cancel, axialSlice_zero] at h
        exact h.symm
      rw [sub_eq_add_neg, sub_eq_add_neg, axialSlice_add, hinv_k', hfix_k k p₁ q₁]
    have ⟨hd10, hd20⟩ := hstab_discr d₁ d₂ hd1_lt hd2_lt hfix_d
    exact hstab_k_uniq k k' p₁ q₁ p₁' q₁' (by linarith) (by linarith)
  -- Define transition `g_coc : (ℝ ⊕ (ℝ × ℝ)) → (ℝ ⊕ (ℝ × ℝ)) → S.SliceInt → ZMod m`!
  let g_coc : (ℝ ⊕ (ℝ × ℝ)) → (ℝ ⊕ (ℝ × ℝ)) → S.SliceInt → ZMod m := fun i j q =>
    match i, j with
    | Sum.inr a, Sum.inr b =>
      if h : q ∈ W_in a ∧ q ∈ W_in b then ((hinner_overlap a b q h.1 h.2).choose.1 : ZMod m)
      else 0
    | _, _ =>
      if h : q ∈ W i ∧ q ∈ W j ∧ q ∉ O₀ then
        (((complex_pow_eq_one_iff hm_pos (s_sec i q / s_sec j q)).mp (by
          rw [div_pow, hs_pow i q h.1 h.2.2, hs_pow j q h.2.1 h.2.2,
            div_self (by
              have hn := hΦt_norm q h.2.2
              intro h0; rw [h0, norm_zero] at hn; norm_num at hn)])).choose.1 : ZMod m)
      else 0
  -- Universal characterization on `O₀ᶜ`: `s_sec i q / s_sec j q = exp((g_coc i j q).val * 2π/m * I)`!
  have hg_ratio : ∀ i j q, q ∈ W i → q ∈ W j → q ∉ O₀ →
      s_sec i q / s_sec j q =
        Complex.exp ((((g_coc i j q).val : ℝ) * (2 * Real.pi / m) : ℂ) * Complex.I) := by
    intro i j q hi hj hqO
    have hratio_pow : (s_sec i q / s_sec j q) ^ m = 1 := by
      rw [div_pow, hs_pow i q hi hqO, hs_pow j q hj hqO,
        div_self (by
          have hn := hΦt_norm q hqO
          intro h0; rw [h0, norm_zero] at hn; norm_num at hn)]
    have hex_val : ∀ (k : Fin m),
        Complex.exp ((((k.1 : ZMod m).val : ℝ) * (2 * Real.pi / m) : ℂ) * Complex.I) =
        Complex.exp (((k.1 : ℝ) * (2 * Real.pi / m) : ℂ) * Complex.I) := fun k => by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt k.2]
    cases i with
    | inl θ =>
      cases j with
      | inl θ' =>
        have hcond : q ∈ W (.inl θ) ∧ q ∈ W (.inl θ') ∧ q ∉ O₀ := ⟨hi, hj, hqO⟩
        dsimp only [g_coc]; split_ifs
        rw [hex_val]
        exact ((complex_pow_eq_one_iff hm_pos (s_sec (.inl θ) q / s_sec (.inl θ') q)).mp hratio_pow).choose_spec
      | inr b =>
        have hcond : q ∈ W (.inl θ) ∧ q ∈ W (.inr b) ∧ q ∉ O₀ := ⟨hi, hj, hqO⟩
        dsimp only [g_coc]; split_ifs
        rw [hex_val]
        exact ((complex_pow_eq_one_iff hm_pos (s_sec (.inl θ) q / s_sec (.inr b) q)).mp hratio_pow).choose_spec
    | inr a =>
      cases j with
      | inl θ' =>
        have hcond : q ∈ W (.inr a) ∧ q ∈ W (.inl θ') ∧ q ∉ O₀ := ⟨hi, hj, hqO⟩
        dsimp only [g_coc]; split_ifs
        rw [hex_val]
        exact ((complex_pow_eq_one_iff hm_pos (s_sec (.inr a) q / s_sec (.inl θ') q)).mp hratio_pow).choose_spec
      | inr b =>
        have hcond : q ∈ W_in a ∧ q ∈ W_in b := ⟨hi, hj⟩
        dsimp only [g_coc]; split_ifs
        rw [hex_val]
        set k := (hinner_overlap a b q hi hj).choose
        obtain ⟨_, _, _, _, hrot⟩ := (hinner_overlap a b q hi hj).choose_spec
        have hwa_c : planeToC (coordIn a q 2, coordIn a q 3) =
            Complex.exp (((k.1 : ℝ) * (2 * Real.pi / m) : ℂ) * Complex.I) *
              planeToC (coordIn b q 2, coordIn b q 3) := by
          rw [← hrot, planeToC_rotPlane]; push_cast; rfl
        have hwb_ne : planeToC (coordIn b q 2, coordIn b q 3) ≠ 0 :=
          (planeToC_eq_zero_iff _).not.mpr (hs_in_w_ne b q hj hqO)
        have hnorm1 : ‖Complex.exp (((k.1 : ℝ) * (2 * Real.pi / m) : ℂ) * Complex.I)‖ = 1 := by
          have hre : (((k.1 : ℝ) * (2 * Real.pi / m) : ℝ) : ℂ) = ((k.1 : ℝ) * (2 * Real.pi / m) : ℂ) := by
            push_cast; rfl
          rw [← hre, Complex.norm_exp_ofReal_mul_I]
        have hnorm_eq : ‖planeToC (coordIn a q 2, coordIn a q 3)‖ =
            ‖planeToC (coordIn b q 2, coordIn b q 3)‖ := by
          rw [hwa_c, norm_mul, hnorm1, one_mul]
        change (planeToC (coordIn a q 2, coordIn a q 3) / (‖planeToC (coordIn a q 2, coordIn a q 3)‖ : ℂ)) /
            (planeToC (coordIn b q 2, coordIn b q 3) / (‖planeToC (coordIn b q 2, coordIn b q 3)‖ : ℂ)) = _
        rw [hnorm_eq, hwa_c]
        have hnb_ne : (‖planeToC (coordIn b q 2, coordIn b q 3)‖ : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hwb_ne)
        field_simp [hwb_ne, hnb_ne]
  -- Explicit evaluation of `g_coc (.inr a) (.inr b) q`:
  have hg_in_eq : ∀ (a b : ℝ × ℝ) (q : S.SliceInt), q ∈ W_in a → q ∈ W_in b →
      ∀ (k : Fin m) (p₁ q₁ : ℤ),
        b.1 - a.1 + coordIn b q 0 - coordIn a q 0 = (k.1 : ℝ) * C₀.α₁ + p₁ * (2 * Real.pi) →
        b.2 - a.2 + coordIn b q 1 - coordIn a q 1 = (k.1 : ℝ) * C₀.α₂ + q₁ * (2 * Real.pi) →
        g_coc (.inr a) (.inr b) q = (k.1 : ZMod m) := by
    intro a b q hqa hqb k p₁ q₁ h1 h2
    dsimp only [g_coc]; simp only [hqa, hqb, and_self, ↓reduceDIte]
    obtain ⟨p₀, q₀', h1', h2', _⟩ := (hinner_overlap a b q hqa hqb).choose_spec
    have hk_eq := hinner_const a b q q hqa hqb hqa hqb _ k p₀ q₀' p₁ q₁ h1' h2' h1 h2
    rw [hk_eq]
  -- Global constancy of `g_coc (.inr a) (.inr b)` on `W_in a ∩ W_in b`:
  have hg_in_const : ∀ (a b : ℝ × ℝ) (q q' : S.SliceInt),
      q ∈ W_in a → q ∈ W_in b → q' ∈ W_in a → q' ∈ W_in b →
      g_coc (.inr a) (.inr b) q' = g_coc (.inr a) (.inr b) q := by
    intro a b q q' hqa hqb hq'a hq'b
    dsimp only [g_coc]; simp only [hq'a, hq'b, hqa, hqb, and_self, ↓reduceDIte]
    obtain ⟨p₁, q₁, h1, h2, _⟩ := (hinner_overlap a b q hqa hqb).choose_spec
    obtain ⟨p₁', q₁', h1', h2', _⟩ := (hinner_overlap a b q' hq'a hq'b).choose_spec
    rw [hinner_const a b q' q hq'a hq'b hqa hqb _ _ p₁' q₁' p₁ q₁ h1' h2' h1 h2]
  -- Every nonempty open subset `U ⊆ W_in a` meets `O₀ᶜ`:
  have hex_off_O0 : ∀ (a : ℝ × ℝ) (U : Set S.SliceInt), IsOpen U → ∀ q ∈ U, q ∈ W_in a →
      ∃ q' ∈ U, q' ∉ O₀ := by
    intro a U hUo q hqU hqa
    let x := coordIn a q
    have hxB : x ∈ B_η := (hcoordIn_spec a q hqa).1
    have hq_eq : axialSlice S a.1 a.2 (F4₀ x) = q := by
      have := (hcoordIn_spec a q hqa).2
      dsimp only [F4₀, x] at this ⊢
      rwa [← axialSlice_add]
    let f : ℝ → S.SliceInt := fun t => axialSlice S a.1 a.2 (F4₀ ![x 0, x 1, x 2 + t, x 3])
    have hf0 : f 0 = q := by
      have hx_vec : (![x 0, x 1, x 2 + 0, x 3] : Coord4) = x := by ext i; fin_cases i <;> simp
      dsimp only [f]; rw [hx_vec, hq_eq]
    have hf_cont : ContinuousAt f 0 := by
      have hvec : ContinuousAt (fun t : ℝ => (![x 0, x 1, x 2 + t, x 3] : Coord4)) 0 := by
        rw [continuousAt_pi]; intro i; fin_cases i
        · exact continuousAt_const
        · exact continuousAt_const
        · exact continuousAt_const.add continuousAt_id
        · exact continuousAt_const
      have hF4_at : ContinuousAt F4₀ (![x 0, x 1, x 2 + 0, x 3] : Coord4) := by
        have hx_vec : (![x 0, x 1, x 2 + 0, x 3] : Coord4) = x := by ext i; fin_cases i <;> simp
        rw [hx_vec]
        exact hF4₀_sm.continuousOn.continuousAt (hs₀_o.mem_nhds (hρ₀_sub (hBη_sub_ball hxB)))
      exact (axialSliceHomeo S a.1 a.2).continuous.continuousAt.comp
        (ContinuousAt.comp (g := F4₀) (f := fun t : ℝ => (![x 0, x 1, x 2 + t, x 3] : Coord4)) hF4_at hvec)
    have hmem_U : ∀ᶠ t in 𝓝 (0 : ℝ), f t ∈ U := hf_cont.eventually (hUo.mem_nhds (hf0 ▸ hqU))
    have hmem_B : ∀ᶠ t in 𝓝 (0 : ℝ), (![x 0, x 1, x 2 + t, x 3] : Coord4) ∈ B_η := by
      have hvec : ContinuousAt (fun t : ℝ => (![x 0, x 1, x 2 + t, x 3] : Coord4)) 0 := by
        rw [continuousAt_pi]; intro i; fin_cases i
        · exact continuousAt_const
        · exact continuousAt_const
        · exact continuousAt_const.add continuousAt_id
        · exact continuousAt_const
      have hx_vec : (![x 0, x 1, x 2 + 0, x 3] : Coord4) = x := by ext i; fin_cases i <;> simp
      have hmem0 : (![x 0, x 1, x 2 + 0, x 3] : Coord4) ∈ B_η := by rw [hx_vec]; exact hxB
      exact hvec.eventually (hBη_open.mem_nhds hmem0)
    obtain ⟨δt, hδt_pos, hδt_spec⟩ := Metric.eventually_nhds_iff.mp (hmem_U.and hmem_B)
    let t₀ : ℝ := if x 2 = 0 then δt / 2 else 0
    have ht₀_ball : dist t₀ 0 < δt := by
      dsimp only [t₀]; split_ifs
      · rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδt_pos)]
        exact half_lt_self hδt_pos
      · simpa using hδt_pos
    have ⟨hfU, hftB⟩ := hδt_spec ht₀_ball
    refine ⟨f t₀, hfU, fun hO => ?_⟩
    have hx2_ne : x 2 + t₀ ≠ 0 := by
      dsimp only [t₀]; split_ifs with h0
      · rw [h0, zero_add]; exact (half_pos hδt_pos).ne'
      · simpa using h0
    have hw_lt : (x 2 + t₀) ^ 2 + x 3 ^ 2 < C₀.δ ^ 2 :=
      lt_trans hftB.2.2 (sq_lt_sq' (by linarith) hη_lt_δ)
    have hq_b0 : qInt S (C₀.sliceMap (x 2 + t₀, x 3)) = b₀ := by
      have h1 : qInt S (f t₀) = b₀ := hO
      dsimp only [f, F4₀] at h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons] at h1
      change (sliceIntAction S).proj ((sliceIntAction S).act _ _ ((sliceIntAction S).act _ _ _)) = b₀ at h1
      rw [(sliceIntAction S).proj_act, (sliceIntAction S).proj_act] at h1
      exact h1
    obtain ⟨θ₁, θ₂, hax⟩ := ((sliceIntAction S).proj_eq_iff _ _).mp hq_b0
    have hax' : axialSlice S θ₁ θ₂ (C₀.sliceMap (x 2 + t₀, x 3)) = C₀.sliceMap (0, 0) :=
      hax.trans C₀.sliceMap_zero.symm
    obtain ⟨k, _, _, _, _, hrot⟩ :=
      (C₀.tube_inj θ₁ θ₂ (x 2 + t₀, x 3) (0, 0) hw_lt (by simp [sq_pos_of_pos C₀.δ_pos])).mp hax'
    have hsq0 : (x 2 + t₀) ^ 2 + x 3 ^ 2 = 0 := by
      have h := rotPlane_sq_norm ((k.1 : ℝ) * (2 * Real.pi / m)) (x 2 + t₀, x 3)
      rw [hrot] at h; simpa using h.symm
    exact hx2_ne (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 2 + t₀), sq_nonneg (x 3)]))
  -- Assemble the `CechCocycle S.SliceInt (ℝ ⊕ (ℝ × ℝ)) (ZMod m)`!
  let C_cech : CechCocycle S.SliceInt (ℝ ⊕ (ℝ × ℝ)) (ZMod m) := {
    W := W
    W_open := hW_open
    W_cover := hW_cover
    g := g_coc
    g_locConst := fun i j q ⟨hi, hj⟩ => by
      cases i with
      | inr a =>
        cases j with
        | inr b =>
          exact ⟨W_in a ∩ W_in b, (hW_open (.inr a)).inter (hW_open (.inr b)), ⟨hi, hj⟩,
            Set.Subset.refl _, fun y hy => hg_in_const a b q y hi hj hy.1 hy.2⟩
        | inl θ' =>
          have hqO : q ∉ O₀ := hj.1
          have hopen_ij : IsOpen (W (.inr a) ∩ W (.inl θ')) := (hW_open _).inter (hW_open _)
          -- Discrete finite set of `m`-th roots of unity: separation radius `ε_sep`!
          have hsep : ∃ ε : ℝ, 0 < ε ∧ ∀ z : ZMod m, z ≠ g_coc (.inr a) (.inl θ') q →
              ε ≤ ‖Complex.exp (((z.val : ℝ) * (2 * Real.pi / m) : ℂ) * Complex.I) -
                Complex.exp ((((g_coc (.inr a) (.inl θ') q).val : ℝ) * (2 * Real.pi / m) : ℂ) * Complex.I)‖ := by
            let S_other : Finset (ZMod m) := Finset.univ.erase (g_coc (.inr a) (.inl θ') q)
            have hne_S : S_other.Nonempty := by
              obtain ⟨z, hz⟩ := exists_ne (g_coc (.inr a) (.inl θ') q)
              exact ⟨z, Finset.mem_erase.mpr ⟨hz, Finset.mem_univ z⟩⟩
            let dists : ZMod m → ℝ := fun z =>
              ‖Complex.exp (((z.val : ℝ) * (2 * Real.pi / m) : ℂ) * Complex.I) -
                Complex.exp ((((g_coc (.inr a) (.inl θ') q).val : ℝ) * (2 * Real.pi / m) : ℂ) * Complex.I)‖
            obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := S_other.exists_min_image dists hne_S
            have hpos : 0 < dists z₀ := norm_sub_pos_iff.mpr fun heq =>
              (Finset.mem_erase.mp hz₀_mem).1 (zmod_exp_root_inj hm_pos heq)
            exact ⟨dists z₀, hpos, fun z hz => hz₀_min z (Finset.mem_erase.mpr ⟨hz, Finset.mem_univ z⟩)⟩
          obtain ⟨ε, hε_pos, hε_sep⟩ := hsep
          have hball_o : IsOpen ((W (.inr a) ∩ W (.inl θ')) ∩
              {y | ‖s_sec (.inr a) y / s_sec (.inl θ') y - s_sec (.inr a) q / s_sec (.inl θ') q‖ < ε}) := by
            have hcont_on : ContinuousOn (fun y => ‖s_sec (.inr a) y / s_sec (.inl θ') y -
                s_sec (.inr a) q / s_sec (.inl θ') q‖) (W (.inr a) ∩ W (.inl θ')) :=
              (((hs_cont (.inr a)).mono fun y hy => ⟨hy.1, hy.2.1⟩).div
                ((hs_cont (.inl θ')).mono fun y hy => ⟨hy.2, hy.2.1⟩)
                (fun y hy => hs_ne (.inl θ') y hy.2 hy.2.1)).sub continuousOn_const |>.norm
            exact hcont_on.isOpen_inter_preimage hopen_ij (isOpen_Iio (a := ε))
          refine ⟨_, hball_o, ⟨⟨hi, hj⟩, by simpa using hε_pos⟩, Set.inter_subset_left, fun y hy => ?_⟩
          by_contra hne
          have hle := hε_sep (g_coc (.inr a) (.inl θ') y) hne
          rw [← hg_ratio (.inr a) (.inl θ') y hy.1.1 hy.1.2 hy.1.2.1,
              ← hg_ratio (.inr a) (.inl θ') q hi hj hqO] at hle
          exact not_lt.mpr hle hy.2
      | inl θ =>
        have hqO : q ∉ O₀ := hi.1
        have hopen_ij : IsOpen (W (.inl θ) ∩ W j) := (hW_open _).inter (hW_open _)
        have hsep : ∃ ε : ℝ, 0 < ε ∧ ∀ z : ZMod m, z ≠ g_coc (.inl θ) j q →
            ε ≤ ‖Complex.exp (((z.val : ℝ) * (2 * Real.pi / m) : ℂ) * Complex.I) -
              Complex.exp ((((g_coc (.inl θ) j q).val : ℝ) * (2 * Real.pi / m) : ℂ) * Complex.I)‖ := by
          let S_other : Finset (ZMod m) := Finset.univ.erase (g_coc (.inl θ) j q)
          have hne_S : S_other.Nonempty := by
            obtain ⟨z, hz⟩ := exists_ne (g_coc (.inl θ) j q)
            exact ⟨z, Finset.mem_erase.mpr ⟨hz, Finset.mem_univ z⟩⟩
          let dists : ZMod m → ℝ := fun z =>
            ‖Complex.exp (((z.val : ℝ) * (2 * Real.pi / m) : ℂ) * Complex.I) -
              Complex.exp ((((g_coc (.inl θ) j q).val : ℝ) * (2 * Real.pi / m) : ℂ) * Complex.I)‖
          obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := S_other.exists_min_image dists hne_S
          have hpos : 0 < dists z₀ := norm_sub_pos_iff.mpr fun heq =>
            (Finset.mem_erase.mp hz₀_mem).1 (zmod_exp_root_inj hm_pos heq)
          exact ⟨dists z₀, hpos, fun z hz => hz₀_min z (Finset.mem_erase.mpr ⟨hz, Finset.mem_univ z⟩)⟩
        obtain ⟨ε, hε_pos, hε_sep⟩ := hsep
        have hball_o : IsOpen ((W (.inl θ) ∩ W j) ∩
            {y | ‖s_sec (.inl θ) y / s_sec j y - s_sec (.inl θ) q / s_sec j q‖ < ε}) := by
          have hcont_on : ContinuousOn (fun y => ‖s_sec (.inl θ) y / s_sec j y -
              s_sec (.inl θ) q / s_sec j q‖) (W (.inl θ) ∩ W j) :=
            (((hs_cont (.inl θ)).mono fun y hy => ⟨hy.1, hy.1.1⟩).div
              ((hs_cont j).mono fun y hy => ⟨hy.2, hy.1.1⟩)
              (fun y hy => hs_ne j y hy.2 hy.1.1)).sub continuousOn_const |>.norm
          exact hcont_on.isOpen_inter_preimage hopen_ij (isOpen_Iio (a := ε))
        refine ⟨_, hball_o, ⟨⟨hi, hj⟩, by simpa using hε_pos⟩, Set.inter_subset_left, fun y hy => ?_⟩
        by_contra hne
        have hle := hε_sep (g_coc (.inl θ) j y) hne
        rw [← hg_ratio (.inl θ) j y hy.1.1 hy.1.2 hy.1.1.1,
            ← hg_ratio (.inl θ) j q hi hj hqO] at hle
        exact not_lt.mpr hle hy.2
    g_self := fun i q hi => by
      cases i with
      | inl θ =>
        apply zmod_exp_root_inj hm_pos
        rw [← hg_ratio (.inl θ) (.inl θ) q hi hi hi.1, div_self (hs_ne (.inl θ) q hi hi.1)]
        simp
      | inr a =>
        simpa using hg_in_eq a a q hi hi ⟨0, hm_pos⟩ 0 0 (by simp) (by simp)
    g_cocycle := fun i j k q ⟨⟨hi, hj⟩, hk⟩ => by
      have hoff : ∀ q', q' ∈ W i → q' ∈ W j → q' ∈ W k → q' ∉ O₀ →
          g_coc i j q' + g_coc j k q' = g_coc i k q' := fun q' hi' hj' hk' hq'O => by
        apply zmod_exp_root_inj hm_pos
        rw [← zmod_exp_root_add hm_pos, ← hg_ratio i j q' hi' hj' hq'O,
            ← hg_ratio j k q' hj' hk' hq'O, ← hg_ratio i k q' hi' hk' hq'O]
        exact div_mul_div_cancel₀ (hs_ne j q' hj' hq'O)
      by_cases hqO : q ∈ O₀
      · -- All three `i, j, k` must be `Sum.inr`, since `W (.inl θ) ⊆ O₀ᶜ`!
        cases i with
        | inl θ => exact absurd hqO hi.1
        | inr a =>
          cases j with
          | inl θ => exact absurd hqO hj.1
          | inr b =>
            cases k with
            | inl θ => exact absurd hqO hk.1
            | inr c =>
              obtain ⟨q', ⟨⟨hq'a, hq'b⟩, hq'c⟩, hq'O⟩ :=
                hex_off_O0 a ((W_in a ∩ W_in b) ∩ W_in c)
                  (((hW_open (.inr a)).inter (hW_open (.inr b))).inter (hW_open (.inr c)))
                  q ⟨⟨hi, hj⟩, hk⟩ hi
              rw [← hg_in_const a b q q' hi hj hq'a hq'b,
                  ← hg_in_const b c q q' hj hk hq'b hq'c,
                  ← hg_in_const a c q q' hi hk hq'a hq'c]
              exact hoff q' hq'a hq'b hq'c hq'O
      · exact hoff q hi hj hk hqO
  }
  -- Evaluate `cechLoopSum` along `γ(t) = axialSlice S (-t * C₀.α₁) (-t * C₀.α₂) q₀`!
  have hneg_fix : axialSlice S (-C₀.α₁) (-C₀.α₂) q₀ = q₀ := by
    have h := congrArg (axialSlice S (-C₀.α₁) (-C₀.α₂)) C₀.gen_fix
    rw [← axialSlice_add, neg_add_cancel, neg_add_cancel, axialSlice_zero] at h
    exact h.symm
  let γ : Path q₀ q₀ := {
    toFun := fun t => axialSlice S (-(t : ℝ) * C₀.α₁) (-(t : ℝ) * C₀.α₂) q₀
    continuous_toFun := ((axialSlice_smooth S).continuous.comp
      (((continuous_subtype_val.neg.mul continuous_const).prodMk
        (continuous_subtype_val.neg.mul continuous_const)).prodMk continuous_const))
    source' := by simp [axialSlice_zero]
    target' := by simpa using hneg_fix
  }
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((|C₀.α₁| + |C₀.α₂| + 1) / (η / 2))
  let N : ℕ := N₀ + 2
  have hN_pos : 0 < N := by omega
  have hN_r : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hstep_α₁ : |C₀.α₁| / N < η / 2 := by
    rw [div_lt_iff₀ hN_r]
    have h1 : (|C₀.α₁| + |C₀.α₂| + 1) / (η / 2) < (N : ℝ) :=
      lt_trans hN₀ (by dsimp only [N]; push_cast; linarith)
    have h2 := (div_lt_iff₀ (half_pos hη_pos)).mp h1
    nlinarith [abs_nonneg C₀.α₂]
  have hstep_α₂ : |C₀.α₂| / N < η / 2 := by
    rw [div_lt_iff₀ hN_r]
    have h1 : (|C₀.α₁| + |C₀.α₂| + 1) / (η / 2) < (N : ℝ) :=
      lt_trans hN₀ (by dsimp only [N]; push_cast; linarith)
    have h2 := (div_lt_iff₀ (half_pos hη_pos)).mp h1
    nlinarith [abs_nonneg C₀.α₁]
  let chartIdx : Fin N → ℝ ⊕ (ℝ × ℝ) := fun k =>
    Sum.inr (-((k.1 : ℝ) / N) * C₀.α₁, -((k.1 : ℝ) / N) * C₀.α₂)
  have hgrid_cov : IsGridCover C_cech γ N chartIdx := by
    intro k t hlo hhi
    let dt : ℝ := (t : ℝ) - (k.1 : ℝ) / N
    have hdt_nn : 0 ≤ dt := sub_nonneg.mpr hlo
    have hdt_le : dt ≤ 1 / N := by dsimp only [dt]; linarith [show ((k.1 : ℝ) + 1) / N = (k.1 : ℝ) / N + 1 / N by ring]
    let x : Coord4 := ![-dt * C₀.α₁, -dt * C₀.α₂, 0, 0]
    have hxB : x ∈ B_η := by
      refine ⟨?_, ?_, by simp [x, sq_pos_of_pos hη_pos]⟩
      · change |-dt * C₀.α₁| < η
        rw [abs_mul, abs_neg, abs_of_nonneg hdt_nn]
        calc dt * |C₀.α₁| ≤ (1 / N) * |C₀.α₁| := mul_le_mul_of_nonneg_right hdt_le (abs_nonneg _)
          _ = |C₀.α₁| / N := by ring
          _ < η / 2 := hstep_α₁
          _ < η := half_lt_self hη_pos
      · change |-dt * C₀.α₂| < η
        rw [abs_mul, abs_neg, abs_of_nonneg hdt_nn]
        calc dt * |C₀.α₂| ≤ (1 / N) * |C₀.α₂| := mul_le_mul_of_nonneg_right hdt_le (abs_nonneg _)
          _ = |C₀.α₂| / N := by ring
          _ < η / 2 := hstep_α₂
          _ < η := half_lt_self hη_pos
    refine ⟨F4₀ x, ⟨x, hxB, rfl⟩, ?_⟩
    change axialSlice S (-((k.1 : ℝ) / N) * C₀.α₁) (-((k.1 : ℝ) / N) * C₀.α₂)
      (axialSlice S (-dt * C₀.α₁) (-dt * C₀.α₂) (C₀.sliceMap (0, 0))) =
      axialSlice S (-(t : ℝ) * C₀.α₁) (-(t : ℝ) * C₀.α₂) q₀
    rw [C₀.sliceMap_zero, ← axialSlice_add]
    congr 1 <;> dsimp only [dt] <;> ring
  -- Evaluate each summand of `cechLoopSum C_cech γ N hN_pos chartIdx`!
  let kLast : Fin N := ⟨N - 1, by omega⟩
  have hterm_eq : ∀ k : Fin N,
      C_cech.g (chartIdx k) (chartIdx (finSuccMod hN_pos k)) (γ (gridPt N hN_pos (k.1 + 1) k.2)) =
      if k = kLast then (1 : ZMod m) else 0 := by
    intro k
    let pt := γ (gridPt N hN_pos (k.1 + 1) k.2)
    have hpt_a : pt ∈ W_in (-((k.1 : ℝ) / N) * C₀.α₁, -((k.1 : ℝ) / N) * C₀.α₂) :=
      hgrid_cov.mem_right hN_pos k
    have hpt_b : pt ∈ W_in (-(((finSuccMod hN_pos k).1 : ℝ) / N) * C₀.α₁,
        -(((finSuccMod hN_pos k).1 : ℝ) / N) * C₀.α₂) :=
      hgrid_cov.mem_next hN_pos k
    let x_step : Coord4 := ![-(1 / N : ℝ) * C₀.α₁, -(1 / N : ℝ) * C₀.α₂, 0, 0]
    have hx_step_B : x_step ∈ B_η := by
      refine ⟨?_, ?_, by simp [x_step, sq_pos_of_pos hη_pos]⟩
      · change |-(1 / N : ℝ) * C₀.α₁| < η
        rw [abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr hN_r)]
        calc (1 / (N : ℝ)) * |C₀.α₁| = |C₀.α₁| / N := by ring
          _ < η / 2 := hstep_α₁
          _ < η := half_lt_self hη_pos
      · change |-(1 / N : ℝ) * C₀.α₂| < η
        rw [abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr hN_r)]
        calc (1 / (N : ℝ)) * |C₀.α₂| = |C₀.α₂| / N := by ring
          _ < η / 2 := hstep_α₂
          _ < η := half_lt_self hη_pos
    have hcoord_a : coordIn (-((k.1 : ℝ) / N) * C₀.α₁, -((k.1 : ℝ) / N) * C₀.α₂) pt = x_step := by
      have hpt_eq : pt = axialSlice S (-((k.1 : ℝ) / N) * C₀.α₁) (-((k.1 : ℝ) / N) * C₀.α₂) (F4₀ x_step) := by
        change axialSlice S (-(((k.1 + 1 : ℕ) : ℝ) / N) * C₀.α₁) (-(((k.1 + 1 : ℕ) : ℝ) / N) * C₀.α₂) q₀ =
          axialSlice S (-((k.1 : ℝ) / N) * C₀.α₁) (-((k.1 : ℝ) / N) * C₀.α₂)
            (axialSlice S (x_step 0) (x_step 1) (C₀.sliceMap (x_step 2, x_step 3)))
        simp only [x_step, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, C₀.sliceMap_zero]
        rw [← axialSlice_add]
        congr 1 <;> push_cast <;> ring
      dsimp only [coordIn]
      rw [hpt_eq, ← axialSlice_add, neg_add_cancel, neg_add_cancel, axialSlice_zero,
        hF4₀_left x_step (hBη_sub_ball hx_step_B)]
    split_ifs with hk
    · have hk_val : k.1 = N - 1 := by rw [hk]
      have hsucc0 : (finSuccMod hN_pos k).1 = 0 := by
        dsimp only [finSuccMod]; rw [hk_val, show N - 1 + 1 = N by omega, Nat.mod_self]
      have hpt_q0 : pt = q₀ := by
        have h1 : gridPt N hN_pos (k.1 + 1) k.2 = 1 := by
          ext; dsimp only [gridPt]; rw [hk_val, show N - 1 + 1 = N by omega, div_self hN_r.ne']; rfl
        dsimp only [pt]; rw [h1, γ.target]
      have hcoord_b : coordIn (-(((finSuccMod hN_pos k).1 : ℝ) / N) * C₀.α₁,
          -(((finSuccMod hN_pos k).1 : ℝ) / N) * C₀.α₂) pt = 0 := by
        dsimp only [coordIn]; rw [hsucc0, hpt_q0]
        simp only [Nat.cast_zero, zero_div, neg_zero, zero_mul, axialSlice_zero]
        have h0_eq : q₀ = F4₀ 0 := by simp [F4₀, C₀.sliceMap_zero, axialSlice_zero]
        rw [h0_eq, hF4₀_left 0 (Metric.mem_ball_self hρ₀_pos)]
      have h1_lt : 1 < m := by omega
      have hval_k : (((k.1 : ℝ) / N) + 1 / N) = 1 := by
        rw [hk_val]
        have hN_sub : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
        rw [hN_sub]; field_simp [hN_r.ne']; ring
      have heq := hg_in_eq
        (-((k.1 : ℝ) / N) * C₀.α₁, -((k.1 : ℝ) / N) * C₀.α₂)
        (-(((finSuccMod hN_pos k).1 : ℝ) / N) * C₀.α₁, -(((finSuccMod hN_pos k).1 : ℝ) / N) * C₀.α₂)
        pt hpt_a hpt_b ⟨1, h1_lt⟩ 0 0
        (by
          rw [hcoord_a, hcoord_b, hsucc0]
          simp only [Nat.cast_zero, zero_div, neg_zero, zero_mul, Pi.zero_apply, x_step,
            Matrix.cons_val_zero, Nat.cast_one, one_mul, Int.cast_zero, add_zero]
          have hlin : ((k.1 : ℝ) / N + 1 / N) * C₀.α₁ = C₀.α₁ := by rw [hval_k, one_mul]
          calc 0 - -((k.1 : ℝ) / N) * C₀.α₁ - -(1 / (N : ℝ)) * C₀.α₁
              = ((k.1 : ℝ) / N + 1 / N) * C₀.α₁ := by ring
            _ = C₀.α₁ := hlin)
        (by
          rw [hcoord_a, hcoord_b, hsucc0]
          simp only [Nat.cast_zero, zero_div, neg_zero, zero_mul, Pi.zero_apply, x_step,
            Matrix.cons_val_one, Matrix.cons_val_zero, Nat.cast_one, one_mul, Int.cast_zero, add_zero]
          have hlin : ((k.1 : ℝ) / N + 1 / N) * C₀.α₂ = C₀.α₂ := by rw [hval_k, one_mul]
          calc 0 - -((k.1 : ℝ) / N) * C₀.α₂ - -(1 / (N : ℝ)) * C₀.α₂
              = ((k.1 : ℝ) / N + 1 / N) * C₀.α₂ := by ring
            _ = C₀.α₂ := hlin)
      exact heq.trans Nat.cast_one
    · have hk_lt : k.1 + 1 < N := by
        have hne : k.1 ≠ N - 1 := fun h => hk (Fin.ext h)
        omega
      have hsucc : (finSuccMod hN_pos k).1 = k.1 + 1 := by
        dsimp only [finSuccMod]; exact Nat.mod_eq_of_lt hk_lt
      have hcoord_b : coordIn (-(((finSuccMod hN_pos k).1 : ℝ) / N) * C₀.α₁,
          -(((finSuccMod hN_pos k).1 : ℝ) / N) * C₀.α₂) pt = 0 := by
        have hpt_eq : pt = axialSlice S (-(((finSuccMod hN_pos k).1 : ℝ) / N) * C₀.α₁)
            (-(((finSuccMod hN_pos k).1 : ℝ) / N) * C₀.α₂) (F4₀ 0) := by
          change axialSlice S (-(((k.1 + 1 : ℕ) : ℝ) / N) * C₀.α₁) (-(((k.1 + 1 : ℕ) : ℝ) / N) * C₀.α₂) q₀ =
            axialSlice S (-(((finSuccMod hN_pos k).1 : ℝ) / N) * C₀.α₁)
              (-(((finSuccMod hN_pos k).1 : ℝ) / N) * C₀.α₂)
              (axialSlice S ((0 : Coord4) 0) ((0 : Coord4) 1) (C₀.sliceMap ((0 : Coord4) 2, (0 : Coord4) 3)))
          simp only [hsucc, Pi.zero_apply, C₀.sliceMap_zero, axialSlice_zero]
        dsimp only [coordIn]
        rw [hpt_eq, ← axialSlice_add, neg_add_cancel, neg_add_cancel, axialSlice_zero,
          hF4₀_left 0 (Metric.mem_ball_self hρ₀_pos)]
      have heq := hg_in_eq
        (-((k.1 : ℝ) / N) * C₀.α₁, -((k.1 : ℝ) / N) * C₀.α₂)
        (-(((finSuccMod hN_pos k).1 : ℝ) / N) * C₀.α₁, -(((finSuccMod hN_pos k).1 : ℝ) / N) * C₀.α₂)
        pt hpt_a hpt_b ⟨0, hm_pos⟩ 0 0
        (by
          rw [hcoord_a, hcoord_b, hsucc]
          simp only [Pi.zero_apply, x_step, Matrix.cons_val_zero, Nat.cast_zero, zero_mul,
            Int.cast_zero, add_zero]
          push_cast; ring)
        (by
          rw [hcoord_a, hcoord_b, hsucc]
          simp only [Pi.zero_apply, x_step, Matrix.cons_val_one, Matrix.cons_val_zero,
            Nat.cast_zero, zero_mul, Int.cast_zero, add_zero]
          push_cast; ring)
      exact heq.trans Nat.cast_zero
  have hsum_one : cechLoopSum C_cech γ N hN_pos chartIdx = (1 : ZMod m) := by
    unfold cechLoopSum
    simp_rw [hterm_eq]
    simp
  have : SimplyConnectedSpace S.SliceInt := sliceInt_simplyConnected S
  have hsum_zero : cechLoopSum C_cech γ N hN_pos chartIdx = (0 : ZMod m) :=
    cech_cocycle_loop_zero_of_simplyConnected C_cech γ N hN_pos chartIdx hgrid_cov
  exact one_ne_zero (hsum_one.symm.trans hsum_zero)

/-- Every regular interior slice point `q ∈ sliceIntReg S` has trivial `U(1)²`-stabilizer. -/
theorem isFreeSlice_of_mem_sliceIntReg {S : SmoothVacuumBlackHoleExterior} {q : S.SliceInt}
    (hq : q ∈ sliceIntReg S) : IsFreeSlice S q := by
  obtain ⟨C⟩ := regularSliceChart_exists S hq
  exact C.m_eq_one_iff.mp (regularSliceChart_m_eq_one C)

/-- The free locus `BFreeSet S` equals the entire regular orbit-space interior `BRegSet S`. -/
theorem BFreeSet_eq_BRegSet (S : SmoothVacuumBlackHoleExterior) : BFreeSet S = BRegSet S := by
  refine Set.Subset.antisymm (BFreeSet_subset_BRegSet S) ?_
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨q, ⟨hq, isFreeSlice_of_mem_sliceIntReg hq⟩, rfl⟩

end FiniteStabilizerExclusion


/-! ## Section 2: Boundary Quotient Homeomorphisms & Simple Connectedness of `BInt S` and `BReg S` -/

section BoundaryQuotientHomeos

/-- Any planar vector `w : Plane` can be rotated onto the nonnegative horizontal ray
`(√(w.1² + w.2²), 0)`. -/
theorem exists_rotPlane_eq_pos (w : Plane) :
    ∃ θ : ℝ, rotPlane θ w = (Real.sqrt (w.1 ^ 2 + w.2 ^ 2), 0) := by
  by_cases hw : w = (0, 0)
  · exact ⟨0, by simp [hw, rotPlane]⟩
  · let c : ℂ := planeToC w
    let θ : ℝ := -Complex.arg c
    refine ⟨θ, ?_⟩
    have hnorm : ‖c‖ = Real.sqrt (w.1 ^ 2 + w.2 ^ 2) := by
      have hsq : ‖c‖ ^ 2 = w.1 ^ 2 + w.2 ^ 2 := planeToC_norm_sq w
      rw [← hsq, Real.sqrt_sq (norm_nonneg c)]
    have hc : planeToC (rotPlane θ w) = (‖c‖ : ℂ) := by
      rw [planeToC_rotPlane]
      have hpolar := (Complex.norm_mul_exp_arg_mul_I c).symm
      calc Complex.exp ((θ : ℂ) * Complex.I) * c
          = Complex.exp ((θ : ℂ) * Complex.I) *
              ((‖c‖ : ℂ) * Complex.exp ((Complex.arg c : ℂ) * Complex.I)) := by
            congr 1
        _ = (‖c‖ : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) *
              Complex.exp ((Complex.arg c : ℂ) * Complex.I)) := by ring
        _ = (‖c‖ : ℂ) * Complex.exp (((θ + Complex.arg c : ℝ) : ℂ) * Complex.I) := by
            rw [← Complex.exp_add]; congr 2; push_cast; ring
        _ = (‖c‖ : ℂ) := by
            have h0 : θ + Complex.arg c = 0 := neg_add_cancel (Complex.arg c)
            rw [h0]; simp
    have h := congrArg cToPlane hc
    rw [cToPlane_planeToC] at h
    simpa [cToPlane, hnorm] using h

/-- Open half-disk model `[0, δ) × (-δ, δ) ⊆ Plane` for the orbit quotient around an open axis. -/
def HalfDisk (δ : ℝ) : Set Plane :=
  {p : Plane | 0 ≤ p.1 ∧ p.1 < δ ∧ |p.2| < δ}

/-- Open quarter-disk model `{rL ≥ 0, rR ≥ 0, rL² + rR² < r²} ⊆ Plane` for the orbit quotient
around an axis-axis corner. -/
def QuadDisk (r : ℝ) : Set Plane :=
  {p : Plane | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 ^ 2 + p.2 ^ 2 < r ^ 2}

/-- Quotient neighborhood of an open axis chart `C : OpenAxisSliceChart S q₀ v` inside `BInt S`. -/
def OpenAxisSliceChart.quotTube {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {v : ℤ × ℤ}
    (C : OpenAxisSliceChart S q₀ v) : Set (BInt S) :=
  qInt S '' (C.sliceMap '' {w : ℝ × ℝ × ℝ | w.1 ^ 2 + w.2.1 ^ 2 < C.δ ^ 2 ∧ |w.2.2| < C.δ})

theorem OpenAxisSliceChart.qInt_preimage_quotTube {S : SmoothVacuumBlackHoleExterior}
    {q₀ : S.SliceInt} {v : ℤ × ℤ} (C : OpenAxisSliceChart S q₀ v) :
    qInt S ⁻¹' C.quotTube =
      {q : S.SliceInt | ∃ θ₁ θ₂ : ℝ, ∃ w : ℝ × ℝ × ℝ,
        w.1 ^ 2 + w.2.1 ^ 2 < C.δ ^ 2 ∧ |w.2.2| < C.δ ∧
        axialSlice S θ₁ θ₂ (C.sliceMap w) = q} := by
  ext q
  simp only [Set.mem_preimage, OpenAxisSliceChart.quotTube, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨w, ⟨hw, hz⟩, rfl⟩, heq⟩
    obtain ⟨θ₁, θ₂, hact⟩ := ((sliceIntAction S).proj_eq_iff _ _).mp heq
    exact ⟨θ₁, θ₂, w, hw, hz, hact⟩
  · rintro ⟨θ₁, θ₂, w, hw, hz, rfl⟩
    refine ⟨C.sliceMap w, ⟨w, ⟨hw, hz⟩, rfl⟩, ?_⟩
    exact ((sliceIntAction S).proj_act θ₁ θ₂ (C.sliceMap w)).symm

theorem OpenAxisSliceChart.isOpen_quotTube {S : SmoothVacuumBlackHoleExterior}
    {q₀ : S.SliceInt} {v : ℤ × ℤ} (C : OpenAxisSliceChart S q₀ v) :
    IsOpen C.quotTube := by
  rw [show C.quotTube = qInt S '' (qInt S ⁻¹' C.quotTube) from
    ((sliceIntAction S).proj_surj.image_preimage _).symm]
  rw [C.qInt_preimage_quotTube]
  exact (sliceIntAction S).isOpenMap_proj _ C.tube_open

theorem OpenAxisSliceChart.center_mem_quotTube {S : SmoothVacuumBlackHoleExterior}
    {q₀ : S.SliceInt} {v : ℤ × ℤ} (C : OpenAxisSliceChart S q₀ v) :
    qInt S q₀ ∈ C.quotTube := by
  refine ⟨q₀, ⟨(0, 0, 0), ⟨by simp [sq_pos_of_pos C.δ_pos], by simp [C.δ_pos]⟩, C.sliceMap_zero⟩, rfl⟩

/-- The `F4` map of an `OpenAxisSliceChart` has bijective derivative at all `x 0 ∈ ℝ`. -/
theorem OpenAxisSliceChart.F4_diffeo_all {S : SmoothVacuumBlackHoleExterior}
    {q₀ : S.SliceInt} {v : ℤ × ℤ} (C : OpenAxisSliceChart S q₀ v)
    {x : Coord4} (hw : x 1 ^ 2 + x 2 ^ 2 < C.δ ^ 2) (hz : |x 3| < C.δ) :
    let F4 : Coord4 → S.SliceInt := fun y =>
      axialSlice S ((C.u.1 : ℝ) * y 0) ((C.u.2 : ℝ) * y 0) (C.sliceMap (y 1, y 2, y 3))
    Function.Bijective (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 x) := by
  intro F4
  let t : ℝ := x 0
  let x₀ : Coord4 := ![0, x 1, x 2, x 3]
  let sh : Coord4 → Coord4 := fun y => y - ![t, 0, 0, 0]
  have hsh_x : sh x = x₀ := by
    funext i; fin_cases i
    · change x 0 - x 0 = 0; exact sub_self _
    · change x 1 - 0 = x 1; exact sub_zero _
    · change x 2 - 0 = x 2; exact sub_zero _
    · change x 3 - 0 = x 3; exact sub_zero _
  have hF4_eq : F4 = axialSlice S ((C.u.1 : ℝ) * t) ((C.u.2 : ℝ) * t) ∘ (F4 ∘ sh) := by
    funext y
    dsimp only [Function.comp_apply, F4, sh]
    rw [← axialSlice_add]
    have h1 : (C.u.1 : ℝ) * t + (C.u.1 : ℝ) * (y 0 - t) = (C.u.1 : ℝ) * y 0 := by ring
    have h2 : (C.u.2 : ℝ) * t + (C.u.2 : ℝ) * (y 0 - t) = (C.u.2 : ℝ) * y 0 := by ring
    simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, sub_zero, h1, h2]
  have hsh_fd : HasFDerivAt sh (ContinuousLinearMap.id ℝ Coord4) x :=
    (hasFDerivAt_id x).sub_const ![t, 0, 0, 0]
  have hsh_md : MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) sh x :=
    hsh_fd.differentiableAt.mdifferentiableAt
  let Ω : Set Coord4 := {y : Coord4 | y 1 ^ 2 + y 2 ^ 2 < C.δ ^ 2 ∧ |y 3| < C.δ}
  have hΩ_o : IsOpen Ω :=
    (isOpen_lt (((continuous_apply (1 : Fin 4)).pow 2).add ((continuous_apply (2 : Fin 4)).pow 2))
      continuous_const).inter
      (isOpen_lt (continuous_apply (3 : Fin 4)).abs continuous_const)
  have hF4_sm : ContMDiffOn 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞ F4 Ω := by
    have h123 : ContDiff ℝ ∞ (fun y : Coord4 => (y 1, y 2, y 3)) :=
      (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (1 : Fin 4)).prodMk
        ((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (2 : Fin 4)).prodMk
          (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (3 : Fin 4)))
    have h0 : ContMDiffOn 𝓘(ℝ, Coord4) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
        (fun y : Coord4 => ((C.u.1 : ℝ) * y 0, (C.u.2 : ℝ) * y 0)) Ω :=
      (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (0 : Fin 4))).contMDiff.contMDiffOn.prodMk
        (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (0 : Fin 4))).contMDiff.contMDiffOn
    have hsm_sl : ContMDiffOn 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞
        (fun y : Coord4 => C.sliceMap (y 1, y 2, y 3)) Ω :=
      C.sliceMap_smooth.comp h123.contMDiff.contMDiffOn (fun _ hy => hy)
    exact (axialSlice_smooth S).comp_contMDiffOn (h0.prodMk hsm_sl)
  have hx0_Ω : x₀ ∈ Ω := by simpa [Ω, x₀] using And.intro hw hz
  have hF4_md : MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 (sh x) := by
    rw [hsh_x]; exact (hF4_sm.contMDiffAt (hΩ_o.mem_nhds hx0_Ω)).mdifferentiableAt (by simp)
  have hact_md : MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4)
      (axialSlice S ((C.u.1 : ℝ) * t) ((C.u.2 : ℝ) * t)) (F4 (sh x)) :=
    ((axialSlice_smooth S).comp ((contMDiff_const.prodMk contMDiff_const).prodMk contMDiff_id)).mdifferentiableAt (by simp)
  have hcomp1 : mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (F4 ∘ sh) x =
      (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 (sh x)).comp
        (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) sh x) :=
    mfderiv_comp x hF4_md hsh_md
  have hcomp2 : mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 x =
      (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4)
        (axialSlice S ((C.u.1 : ℝ) * t) ((C.u.2 : ℝ) * t)) (F4 (sh x))).comp
        (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (F4 ∘ sh) x) := by
    conv_lhs => rw [hF4_eq]
    exact mfderiv_comp x hact_md (hF4_md.comp x hsh_md)
  rw [hcomp2, hcomp1, hsh_fd.hasMFDerivAt.mfderiv]
  have hbij_act : Function.Bijective
      (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4)
        (axialSlice S ((C.u.1 : ℝ) * t) ((C.u.2 : ℝ) * t)) (F4 (sh x))) :=
    mfderiv_axialSlice_bijective S ((C.u.1 : ℝ) * t) ((C.u.2 : ℝ) * t) (F4 (sh x))
  have hbij_F4 : Function.Bijective (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 (sh x)) := by
    have haux : ∀ {y : Coord4} (hy : y = x₀),
        Function.Bijective (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 x₀) →
        Function.Bijective (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 y) := by
      rintro _ rfl h; exact h
    exact haux hsh_x (C.F4_diffeo (x 1, x 2, x 3) hw hz)
  exact hbij_act.comp (hbij_F4.comp Function.bijective_id)

theorem OpenAxisSliceChart.isOpen_image_quot {S : SmoothVacuumBlackHoleExterior}
    {q₀ : S.SliceInt} {v : ℤ × ℤ} (C : OpenAxisSliceChart S q₀ v)
    {V : Set (ℝ × ℝ × ℝ)} (hVo : IsOpen V)
    (hVsub : V ⊆ {w : ℝ × ℝ × ℝ | w.1 ^ 2 + w.2.1 ^ 2 < C.δ ^ 2 ∧ |w.2.2| < C.δ}) :
    IsOpen ((fun w => qInt S (C.sliceMap w)) '' V) := by
  let F4 : Coord4 → S.SliceInt := fun y =>
    axialSlice S ((C.u.1 : ℝ) * y 0) ((C.u.2 : ℝ) * y 0) (C.sliceMap (y 1, y 2, y 3))
  let D : Set Coord4 := {y : Coord4 | (y 1, y 2, y 3) ∈ V}
  have hDo : IsOpen D :=
    hVo.preimage ((continuous_apply (1 : Fin 4)).prodMk
      ((continuous_apply (2 : Fin 4)).prodMk (continuous_apply (3 : Fin 4))))
  have hF4_sm : ContMDiffOn 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞ F4 D := by
    have h123 : ContDiff ℝ ∞ (fun y : Coord4 => (y 1, y 2, y 3)) :=
      (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (1 : Fin 4)).prodMk
        ((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (2 : Fin 4)).prodMk
          (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (3 : Fin 4)))
    have h0 : ContMDiffOn 𝓘(ℝ, Coord4) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
        (fun y : Coord4 => ((C.u.1 : ℝ) * y 0, (C.u.2 : ℝ) * y 0)) D :=
      (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (0 : Fin 4))).contMDiff.contMDiffOn.prodMk
        (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (0 : Fin 4))).contMDiff.contMDiffOn
    have hsm_sl : ContMDiffOn 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞
        (fun y : Coord4 => C.sliceMap (y 1, y 2, y 3)) D :=
      C.sliceMap_smooth.comp h123.contMDiff.contMDiffOn (fun _ hy => hVsub hy)
    exact (axialSlice_smooth S).comp_contMDiffOn (h0.prodMk hsm_sl)
  have hFD_open : IsOpen (F4 '' D) :=
    isOpen_image_of_bijective_mfderiv rfl hDo hF4_sm (fun y hy =>
      C.F4_diffeo_all (hVsub hy).1 (hVsub hy).2)
  have himg_eq : qInt S '' (F4 '' D) = (fun w => qInt S (C.sliceMap w)) '' V := by
    ext b; constructor
    · rintro ⟨_, ⟨y, hyD, rfl⟩, rfl⟩
      refine ⟨(y 1, y 2, y 3), hyD, ?_⟩
      exact ((sliceIntAction S).proj_act _ _ (C.sliceMap (y 1, y 2, y 3))).symm
    · rintro ⟨w, hwV, rfl⟩
      refine ⟨C.sliceMap w, ⟨![0, w.1, w.2.1, w.2.2], hwV, ?_⟩, rfl⟩
      simp [F4, axialSlice_zero]
  rw [← himg_eq]
  exact (sliceIntAction S).isOpenMap_proj _ hFD_open

/-- Canonical quotient homeomorphism `C.quotTube ≃ₜ HalfDisk C.δ` for an open axis chart,
sending `qInt S (C.sliceMap (w₁, w₂, z)) ↦ (√(w₁² + w₂²), z)`. -/
def OpenAxisSliceChart.quotHomeo {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {v : ℤ × ℤ}
    (C : OpenAxisSliceChart S q₀ v) : C.quotTube ≃ₜ HalfDisk C.δ := by
  classical
  let Cyl : Set (ℝ × ℝ × ℝ) := {w : ℝ × ℝ × ℝ | w.1 ^ 2 + w.2.1 ^ 2 < C.δ ^ 2 ∧ |w.2.2| < C.δ}
  have hCyl_o : IsOpen Cyl :=
    (isOpen_lt ((continuous_fst.pow 2).add ((continuous_fst.comp continuous_snd).pow 2))
      continuous_const).inter
      (isOpen_lt (continuous_snd.comp continuous_snd).abs continuous_const)
  let invF : HalfDisk C.δ → C.quotTube := fun p =>
    ⟨qInt S (C.sliceMap (p.1.1, 0, p.1.2)),
      ⟨C.sliceMap (p.1.1, 0, p.1.2),
        ⟨(p.1.1, 0, p.1.2),
          ⟨by simp [sq_lt_sq₀ p.2.1 C.δ_pos.le, p.2.2.1], p.2.2.2⟩, rfl⟩, rfl⟩⟩
  have hinv_cont : Continuous invF := by
    refine Continuous.subtype_mk ?_ _
    have hmap : Continuous (fun p : HalfDisk C.δ => (p.1.1, (0 : ℝ), p.1.2)) :=
      (continuous_fst.comp continuous_subtype_val).prodMk
        (continuous_const.prodMk (continuous_snd.comp continuous_subtype_val))
    exact (sliceIntAction S).continuous_proj.comp
      (C.sliceMap_smooth.continuousOn.comp_continuous hmap fun p =>
        ⟨by simp [sq_lt_sq₀ p.2.1 C.δ_pos.le, p.2.2.1], p.2.2.2⟩)
  have hwell : ∀ w w' : ℝ × ℝ × ℝ, w ∈ Cyl → w' ∈ Cyl →
      qInt S (C.sliceMap w) = qInt S (C.sliceMap w') →
      (Real.sqrt (w.1 ^ 2 + w.2.1 ^ 2), w.2.2) = (Real.sqrt (w'.1 ^ 2 + w'.2.1 ^ 2), w'.2.2) := by
    intro w w' hw hw' heq
    obtain ⟨θ₁, θ₂, hact⟩ := ((sliceIntAction S).proj_eq_iff _ _).mp heq
    obtain ⟨θ, _, _, _, _, hrot⟩ := (C.tube_inj θ₁ θ₂ w w' hw.1 hw.2 hw'.1 hw'.2).mp hact
    have h12 : w'.1 ^ 2 + w'.2.1 ^ 2 = w.1 ^ 2 + w.2.1 ^ 2 := by
      rw [← congrArg Prod.fst hrot, ← congrArg (fun z => z.2.1) hrot]
      simpa [rotPlane] using rotPlane_sq_norm θ (w.1, w.2.1)
    have h3 : w'.2.2 = w.2.2 := (congrArg (fun z => z.2.2) hrot).symm
    exact Prod.ext (by rw [h12]) h3.symm
  have hrad_mem : ∀ w ∈ Cyl, (Real.sqrt (w.1 ^ 2 + w.2.1 ^ 2), w.2.2) ∈ HalfDisk C.δ := fun w hw => by
    refine ⟨Real.sqrt_nonneg _, ?_, hw.2⟩
    have hsq : Real.sqrt (w.1 ^ 2 + w.2.1 ^ 2) ^ 2 < C.δ ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; exact hw.1
    exact lt_of_pow_lt_pow_left₀ 2 C.δ_pos.le hsq
  have hex_w : ∀ b : C.quotTube, ∃ w ∈ Cyl, qInt S (C.sliceMap w) = b.1 := by
    intro b
    rcases b.2 with ⟨_, ⟨w, hw, rfl⟩, heq⟩
    exact ⟨w, hw, heq⟩
  let toF : C.quotTube → HalfDisk C.δ := fun b =>
    let w := (hex_w b).choose
    ⟨(Real.sqrt (w.1 ^ 2 + w.2.1 ^ 2), w.2.2), hrad_mem w (hex_w b).choose_spec.1⟩
  have htoF_eq : ∀ w (hw : w ∈ Cyl) (hb : qInt S (C.sliceMap w) ∈ C.quotTube),
      (toF ⟨qInt S (C.sliceMap w), hb⟩).1 = (Real.sqrt (w.1 ^ 2 + w.2.1 ^ 2), w.2.2) := by
    intro w hw hb
    have hspec := (hex_w ⟨qInt S (C.sliceMap w), hb⟩).choose_spec
    exact hwell _ w hspec.1 hw hspec.2
  have hleft : Function.LeftInverse invF toF := by
    intro b
    obtain ⟨w, hw, hwb⟩ := hex_w b
    apply Subtype.ext
    have hto : (toF b).1 = (Real.sqrt (w.1 ^ 2 + w.2.1 ^ 2), w.2.2) := by
      have hb : b = ⟨qInt S (C.sliceMap w), by rw [hwb]; exact b.2⟩ := Subtype.ext hwb.symm
      rw [hb]; exact htoF_eq w hw _
    change qInt S (C.sliceMap ((toF b).1.1, 0, (toF b).1.2)) = b.1
    rw [hto, ← hwb]
    obtain ⟨θ, hθ⟩ := exists_rotPlane_eq_pos (w.1, w.2.1)
    have hrot_eq : (Real.sqrt (w.1 ^ 2 + w.2.1 ^ 2), (0 : ℝ), w.2.2) =
        (Real.cos θ * w.1 - Real.sin θ * w.2.1, Real.sin θ * w.1 + Real.cos θ * w.2.1, w.2.2) :=
      Prod.ext (congrArg Prod.fst hθ).symm (Prod.ext (congrArg Prod.snd hθ).symm rfl)
    rw [hrot_eq, ← C.sliceMap_equiv θ w hw.1 hw.2]
    exact (sliceIntAction S).proj_act _ _ _
  have hright : Function.RightInverse invF toF := by
    intro p
    apply Subtype.ext
    have hw : (p.1.1, (0 : ℝ), p.1.2) ∈ Cyl :=
      ⟨by simp [sq_lt_sq₀ p.2.1 C.δ_pos.le, p.2.2.1], p.2.2.2⟩
    have hinv_eq : invF p = ⟨qInt S (C.sliceMap (p.1.1, 0, p.1.2)), (invF p).2⟩ := rfl
    change (toF (invF p)).1 = p.1
    rw [hinv_eq, htoF_eq _ hw _]
    ext
    · simp [Real.sqrt_sq p.2.1]
    · rfl
  have hto_cont : Continuous toF := by
    rw [continuous_def]
    intro W hWo
    obtain ⟨W', hW'o, rfl⟩ := isOpen_induced_iff.mp hWo
    let V : Set (ℝ × ℝ × ℝ) := {w ∈ Cyl | (Real.sqrt (w.1 ^ 2 + w.2.1 ^ 2), w.2.2) ∈ W'}
    have hVo : IsOpen V :=
      hCyl_o.inter (hW'o.preimage
        ((((continuous_fst.pow 2).add ((continuous_fst.comp continuous_snd).pow 2)).sqrt).prodMk
          (continuous_snd.comp continuous_snd)))
    have himg_o : IsOpen ((fun w => qInt S (C.sliceMap w)) '' V) :=
      C.isOpen_image_quot hVo (fun _ hv => hv.1)
    have hpre_eq : toF ⁻¹' (Subtype.val ⁻¹' W') =
        Subtype.val ⁻¹' ((fun w => qInt S (C.sliceMap w)) '' V) := by
      ext b
      simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · intro hbW
        obtain ⟨w, hw, hwb⟩ := hex_w b
        have hto : (toF b).1 = (Real.sqrt (w.1 ^ 2 + w.2.1 ^ 2), w.2.2) := by
          have hbe : b = ⟨qInt S (C.sliceMap w), by rw [hwb]; exact b.2⟩ := Subtype.ext hwb.symm
          rw [hbe]; exact htoF_eq w hw _
        exact ⟨w, ⟨hw, hto ▸ hbW⟩, hwb⟩
      · rintro ⟨w, ⟨hw, hwW⟩, hwb⟩
        have hto : (toF b).1 = (Real.sqrt (w.1 ^ 2 + w.2.1 ^ 2), w.2.2) := by
          have hbe : b = ⟨qInt S (C.sliceMap w), by rw [hwb]; exact b.2⟩ := Subtype.ext hwb.symm
          rw [hbe]; exact htoF_eq w hw _
        rwa [hto]
    rw [hpre_eq]
    exact himg_o.preimage continuous_subtype_val
  exact
    { toFun := toF
      invFun := invF
      left_inv := hleft
      right_inv := hright
      continuous_toFun := hto_cont
      continuous_invFun := hinv_cont }

theorem OpenAxisSliceChart.quotHomeo_symm_val {S : SmoothVacuumBlackHoleExterior}
    {q₀ : S.SliceInt} {v : ℤ × ℤ} (C : OpenAxisSliceChart S q₀ v) (p : HalfDisk C.δ) :
    (C.quotHomeo.symm p).1 = qInt S (C.sliceMap (p.1.1, 0, p.1.2)) := rfl

theorem OpenAxisSliceChart.quotHomeo_center {S : SmoothVacuumBlackHoleExterior}
    {q₀ : S.SliceInt} {v : ℤ × ℤ} (C : OpenAxisSliceChart S q₀ v) :
    (C.quotHomeo ⟨qInt S q₀, C.center_mem_quotTube⟩).1 = (0, 0) := by
  let p0 : HalfDisk C.δ := ⟨(0, 0), ⟨le_rfl, C.δ_pos, by simp [C.δ_pos]⟩⟩
  have hs : C.quotHomeo.symm p0 = ⟨qInt S q₀, C.center_mem_quotTube⟩ :=
    Subtype.ext (by simp [OpenAxisSliceChart.quotHomeo_symm_val, C.sliceMap_zero, p0])
  rw [← hs, C.quotHomeo.apply_symm_apply]

theorem OpenAxisSliceChart.quotHomeo_mem_BRegSet_iff {S : SmoothVacuumBlackHoleExterior}
    {q₀ : S.SliceInt} {v : ℤ × ℤ} (C : OpenAxisSliceChart S q₀ v) (b : C.quotTube) :
    b.1 ∈ BRegSet S ↔ 0 < (C.quotHomeo b).1.1 := by
  let p := C.quotHomeo b
  have hb : b.1 = qInt S (C.sliceMap (p.1.1, 0, p.1.2)) := by
    have := congrArg Subtype.val (C.quotHomeo.symm_apply_apply b)
    exact this.symm
  rw [hb, show qInt S (C.sliceMap (p.1.1, 0, p.1.2)) ∈ BRegSet S ↔
      C.sliceMap (p.1.1, 0, p.1.2) ∈ sliceIntReg S by
    rw [← Set.mem_preimage, qInt_preimage_BRegSet]]
  have h1 := C.sliceMap_regular_iff (p.1.1, 0, p.1.2)
    (by simp [sq_lt_sq₀ p.2.1 C.δ_pos.le, p.2.2.1]) p.2.2.2
  change S.sliceMarking.map (C.sliceMap (p.1.1, 0, p.1.2)) ∈ regularExterior S ↔ 0 < p.1.1
  rw [h1]
  constructor
  · rintro (hne | h0)
    · exact lt_of_le_of_ne p.2.1 hne.symm
    · exact absurd rfl h0
  · intro hpos; exact Or.inl hpos.ne'

/-- Quotient neighborhood of a `RawAxisCornerChart` inside `BInt S`. -/
def RawAxisCornerChart.quotTube {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt}
    {vL vR : ℤ × ℤ} (C : RawAxisCornerChart S q₀ vL vR) : Set (BInt S) :=
  qInt S '' (C.sliceMap '' {w : Coord4 | ∑ i : Fin 4, w i ^ 2 < C.r_euc ^ 2})

/-- Surjectivity of `(θL, θR) ↦ (vL.1 * θL + vR.1 * θR, vL.2 * θL + vR.2 * θR)` for a unimodular
integer pair `(vL, vR)`. -/
theorem exists_angles_of_unimodular {vL vR : ℤ × ℤ} (hunim : VacuumLens.index vL vR = 1)
    (θ₁ θ₂ : ℝ) :
    ∃ θL θR : ℝ,
      (vL.1 : ℝ) * θL + (vR.1 : ℝ) * θR = θ₁ ∧
      (vL.2 : ℝ) * θL + (vR.2 : ℝ) * θR = θ₂ := by
  let D : ℤ := vL.1 * vR.2 - vL.2 * vR.1
  have hD : D = 1 ∨ D = -1 := Int.natAbs_eq_iff.mp hunim
  have hD_sq : (D : ℝ) * ((vL.1 : ℝ) * (vR.2 : ℝ) - (vL.2 : ℝ) * (vR.1 : ℝ)) = 1 := by
    have : (D : ℝ) = (vL.1 : ℝ) * (vR.2 : ℝ) - (vL.2 : ℝ) * (vR.1 : ℝ) := by dsimp [D]; push_cast; ring
    rw [← this]
    rcases hD with h | h <;> simp [h]
  refine ⟨(D : ℝ) * ((vR.2 : ℝ) * θ₁ - (vR.1 : ℝ) * θ₂),
          (D : ℝ) * (-(vL.2 : ℝ) * θ₁ + (vL.1 : ℝ) * θ₂), ?_, ?_⟩
  · linear_combination θ₁ * hD_sq
  · linear_combination θ₂ * hD_sq

theorem RawAxisCornerChart.isOpen_quotTube {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt}
    {vL vR : ℤ × ℤ} (C : RawAxisCornerChart S q₀ vL vR) :
    IsOpen C.quotTube :=
  (sliceIntAction S).isOpenMap_proj _ C.sliceMap_open

theorem RawAxisCornerChart.center_mem_quotTube {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt}
    {vL vR : ℤ × ℤ} (C : RawAxisCornerChart S q₀ vL vR) :
    qInt S q₀ ∈ C.quotTube :=
  ⟨q₀, ⟨0, by simp [sq_pos_of_pos C.r_euc_pos], C.sliceMap_zero⟩, rfl⟩

/-- Canonical quotient homeomorphism `C.quotTube ≃ₜ QuadDisk C.r_euc` for an axis-axis corner
chart, sending `qInt S (C.sliceMap w) ↦ (√(w 0² + w 1²), √(w 2² + w 3²))`. -/
def RawAxisCornerChart.quotHomeo {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt}
    {vL vR : ℤ × ℤ} (C : RawAxisCornerChart S q₀ vL vR) :
    C.quotTube ≃ₜ QuadDisk C.r_euc := by
  classical
  let Ball : Set Coord4 := {w : Coord4 | ∑ i : Fin 4, w i ^ 2 < C.r_euc ^ 2}
  have hBall_o : IsOpen Ball :=
    isOpen_lt (continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).pow 2) continuous_const
  let toRad : Coord4 → Plane := fun w =>
    (Real.sqrt (w 0 ^ 2 + w 1 ^ 2), Real.sqrt (w 2 ^ 2 + w 3 ^ 2))
  have htoRad_cont : Continuous toRad :=
    ((((continuous_apply (0 : Fin 4)).pow 2).add ((continuous_apply (1 : Fin 4)).pow 2)).sqrt).prodMk
      ((((continuous_apply (2 : Fin 4)).pow 2).add ((continuous_apply (3 : Fin 4)).pow 2)).sqrt)
  have htoRad_mem : ∀ w ∈ Ball, toRad w ∈ QuadDisk C.r_euc := fun w hw => by
    refine ⟨Real.sqrt_nonneg _, Real.sqrt_nonneg _, ?_⟩
    dsimp only [toRad]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have hsum : ∑ i : Fin 4, w i ^ 2 = w 0 ^ 2 + w 1 ^ 2 + (w 2 ^ 2 + w 3 ^ 2) := by
      simp only [Fin.sum_univ_four]; ring
    have hw' : ∑ i : Fin 4, w i ^ 2 < C.r_euc ^ 2 := hw
    linarith [hsum, hw']
  let invF : QuadDisk C.r_euc → C.quotTube := fun p =>
    ⟨qInt S (C.sliceMap ![p.1.1, 0, p.1.2, 0]),
      ⟨C.sliceMap ![p.1.1, 0, p.1.2, 0],
        ⟨![p.1.1, 0, p.1.2, 0], by
          change ∑ i : Fin 4, (![p.1.1, 0, p.1.2, 0] : Coord4) i ^ 2 < C.r_euc ^ 2
          simpa [Fin.sum_univ_four] using p.2.2.2, rfl⟩, rfl⟩⟩
  have hinv_cont : Continuous invF := by
    refine Continuous.subtype_mk ?_ _
    have hmap : Continuous (fun p : QuadDisk C.r_euc => (![p.1.1, 0, p.1.2, 0] : Coord4)) := by
      rw [continuous_pi_iff]; intro i; fin_cases i
      · exact continuous_fst.comp continuous_subtype_val
      · exact continuous_const
      · exact continuous_snd.comp continuous_subtype_val
      · exact continuous_const
    exact (sliceIntAction S).continuous_proj.comp
      (C.sliceMap_smooth.continuousOn.comp_continuous hmap fun p => by
        change ∑ i : Fin 4, (![p.1.1, 0, p.1.2, 0] : Coord4) i ^ 2 < C.r_euc ^ 2
        simpa [Fin.sum_univ_four] using p.2.2.2)
  have hwell : ∀ w w' : Coord4, w ∈ Ball → w' ∈ Ball →
      qInt S (C.sliceMap w) = qInt S (C.sliceMap w') → toRad w = toRad w' := by
    intro w w' hw hw' heq
    obtain ⟨θ₁, θ₂, hact⟩ := ((sliceIntAction S).proj_eq_iff _ _).mp heq
    change axialSlice S θ₁ θ₂ (C.sliceMap w) = C.sliceMap w' at hact
    obtain ⟨θL, θR, h1, h2⟩ := exists_angles_of_unimodular C.unimodular θ₁ θ₂
    rw [← h1, ← h2, C.sliceMap_equiv θL θR w hw] at hact
    have hrot_mem : rotCoord4 θL θR w ∈ Ball := by
      change ∑ i : Fin 4, rotCoord4 θL θR w i ^ 2 < C.r_euc ^ 2
      rw [rotCoord4_sq_sum]; exact hw
    have hrot_eq : rotCoord4 θL θR w = w' := C.sliceMap_inj hrot_mem hw' hact
    rw [← hrot_eq]
    exact Prod.ext (by simp [toRad, rotCoord4_sq_left]) (by simp [toRad, rotCoord4_sq_right])
  have hex_w : ∀ b : C.quotTube, ∃ w ∈ Ball, qInt S (C.sliceMap w) = b.1 := by
    intro b
    rcases b.2 with ⟨_, ⟨w, hw, rfl⟩, heq⟩
    exact ⟨w, hw, heq⟩
  let toF : C.quotTube → QuadDisk C.r_euc := fun b =>
    let w := (hex_w b).choose
    ⟨toRad w, htoRad_mem w (hex_w b).choose_spec.1⟩
  have htoF_eq : ∀ w (hw : w ∈ Ball) (hb : qInt S (C.sliceMap w) ∈ C.quotTube),
      (toF ⟨qInt S (C.sliceMap w), hb⟩).1 = toRad w := by
    intro w hw hb
    have hspec := (hex_w ⟨qInt S (C.sliceMap w), hb⟩).choose_spec
    exact hwell _ w hspec.1 hw hspec.2
  have hleft : Function.LeftInverse invF toF := by
    intro b
    obtain ⟨w, hw, hwb⟩ := hex_w b
    apply Subtype.ext
    have hto : (toF b).1 = toRad w := by
      have hb : b = ⟨qInt S (C.sliceMap w), by rw [hwb]; exact b.2⟩ := Subtype.ext hwb.symm
      rw [hb]; exact htoF_eq w hw _
    change qInt S (C.sliceMap ![(toF b).1.1, 0, (toF b).1.2, 0]) = b.1
    rw [hto, ← hwb]
    obtain ⟨θL, hθL⟩ := exists_rotPlane_eq_pos (w 0, w 1)
    obtain ⟨θR, hθR⟩ := exists_rotPlane_eq_pos (w 2, w 3)
    have hrot_eq : ![(toRad w).1, 0, (toRad w).2, 0] = rotCoord4 θL θR w := by
      ext i; fin_cases i
      · exact (congrArg Prod.fst hθL).symm
      · exact (congrArg Prod.snd hθL).symm
      · exact (congrArg Prod.fst hθR).symm
      · exact (congrArg Prod.snd hθR).symm
    rw [hrot_eq, ← C.sliceMap_equiv θL θR w hw]
    exact (sliceIntAction S).proj_act _ _ _
  have hright : Function.RightInverse invF toF := by
    intro p
    apply Subtype.ext
    have hw : (![p.1.1, 0, p.1.2, 0] : Coord4) ∈ Ball := by
      change ∑ i : Fin 4, (![p.1.1, 0, p.1.2, 0] : Coord4) i ^ 2 < C.r_euc ^ 2
      simpa [Fin.sum_univ_four] using p.2.2.2
    have hinv_eq : invF p = ⟨qInt S (C.sliceMap ![p.1.1, 0, p.1.2, 0]), (invF p).2⟩ := rfl
    change (toF (invF p)).1 = p.1
    rw [hinv_eq, htoF_eq _ hw _]
    ext
    · simp [toRad, Real.sqrt_sq p.2.1]
    · simp [toRad, Real.sqrt_sq p.2.2.1]
  have hto_cont : Continuous toF := by
    rw [continuous_def]
    intro W hWo
    obtain ⟨W', hW'o, rfl⟩ := isOpen_induced_iff.mp hWo
    let V : Set Coord4 := {w ∈ Ball | toRad w ∈ W'}
    have hVo : IsOpen V := hBall_o.inter (hW'o.preimage htoRad_cont)
    have hSV_o : IsOpen (C.sliceMap '' V) :=
      isOpen_image_of_bijective_mfderiv rfl hVo (C.sliceMap_smooth.mono fun _ hv => hv.1)
        (fun w hw => C.sliceMap_diffeo w hw.1)
    have himg_o : IsOpen (qInt S '' (C.sliceMap '' V)) :=
      (sliceIntAction S).isOpenMap_proj _ hSV_o
    have hpre_eq : toF ⁻¹' (Subtype.val ⁻¹' W') =
        Subtype.val ⁻¹' (qInt S '' (C.sliceMap '' V)) := by
      ext b
      simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · intro hbW
        obtain ⟨w, hw, hwb⟩ := hex_w b
        have hto : (toF b).1 = toRad w := by
          have hbe : b = ⟨qInt S (C.sliceMap w), by rw [hwb]; exact b.2⟩ := Subtype.ext hwb.symm
          rw [hbe]; exact htoF_eq w hw _
        exact ⟨C.sliceMap w, ⟨w, ⟨hw, hto ▸ hbW⟩, rfl⟩, hwb⟩
      · rintro ⟨_, ⟨w, ⟨hw, hwW⟩, rfl⟩, hwb⟩
        have hto : (toF b).1 = toRad w := by
          have hbe : b = ⟨qInt S (C.sliceMap w), by rw [hwb]; exact b.2⟩ := Subtype.ext hwb.symm
          rw [hbe]; exact htoF_eq w hw _
        rwa [hto]
    rw [hpre_eq]
    exact himg_o.preimage continuous_subtype_val
  exact
    { toFun := toF
      invFun := invF
      left_inv := hleft
      right_inv := hright
      continuous_toFun := hto_cont
      continuous_invFun := hinv_cont }

theorem RawAxisCornerChart.quotHomeo_symm_val {S : SmoothVacuumBlackHoleExterior}
    {q₀ : S.SliceInt} {vL vR : ℤ × ℤ} (C : RawAxisCornerChart S q₀ vL vR) (p : QuadDisk C.r_euc) :
    (C.quotHomeo.symm p).1 = qInt S (C.sliceMap ![p.1.1, 0, p.1.2, 0]) := rfl

theorem RawAxisCornerChart.quotHomeo_center {S : SmoothVacuumBlackHoleExterior}
    {q₀ : S.SliceInt} {vL vR : ℤ × ℤ} (C : RawAxisCornerChart S q₀ vL vR) :
    (C.quotHomeo ⟨qInt S q₀, C.center_mem_quotTube⟩).1 = (0, 0) := by
  let p0 : QuadDisk C.r_euc := ⟨(0, 0), ⟨le_rfl, le_rfl, by simp [sq_pos_of_pos C.r_euc_pos]⟩⟩
  have h0 : (![(0 : ℝ), 0, 0, 0] : Coord4) = 0 := by ext i; fin_cases i <;> rfl
  have hs : C.quotHomeo.symm p0 = ⟨qInt S q₀, C.center_mem_quotTube⟩ :=
    Subtype.ext (by simp [RawAxisCornerChart.quotHomeo_symm_val, h0, C.sliceMap_zero, p0])
  rw [← hs, C.quotHomeo.apply_symm_apply]

theorem RawAxisCornerChart.quotHomeo_mem_BRegSet_iff {S : SmoothVacuumBlackHoleExterior}
    {q₀ : S.SliceInt} {vL vR : ℤ × ℤ} (C : RawAxisCornerChart S q₀ vL vR) (b : C.quotTube) :
    b.1 ∈ BRegSet S ↔ 0 < (C.quotHomeo b).1.1 ∧ 0 < (C.quotHomeo b).1.2 := by
  let p := C.quotHomeo b
  have hb : b.1 = qInt S (C.sliceMap ![p.1.1, 0, p.1.2, 0]) := by
    have := congrArg Subtype.val (C.quotHomeo.symm_apply_apply b)
    exact this.symm
  rw [hb, show qInt S (C.sliceMap ![p.1.1, 0, p.1.2, 0]) ∈ BRegSet S ↔
      C.sliceMap ![p.1.1, 0, p.1.2, 0] ∈ sliceIntReg S by
    rw [← Set.mem_preimage, qInt_preimage_BRegSet]]
  have h1 := C.sliceMap_regular_iff ![p.1.1, 0, p.1.2, 0] (by
    simpa [Fin.sum_univ_four] using p.2.2.2)
  change S.sliceMarking.map (C.sliceMap ![p.1.1, 0, p.1.2, 0]) ∈ regularExterior S ↔
    0 < p.1.1 ∧ 0 < p.1.2
  rw [h1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, ne_eq, not_true_eq_false, or_false]
  constructor
  · rintro ⟨hL, hR⟩
    exact ⟨lt_of_le_of_ne p.2.1 (Ne.symm hL), lt_of_le_of_ne p.2.2.1 (Ne.symm hR)⟩
  · rintro ⟨hL, hR⟩
    exact ⟨hL.ne', hR.ne'⟩

end BoundaryQuotientHomeos

section SimpleConnectednessBIntAndBReg

theorem RegularSliceChart.center_mem_quotTube {S : SmoothVacuumBlackHoleExterior}
    {q₀ : S.SliceInt} (C : RegularSliceChart S q₀) :
    qInt S q₀ ∈ C.quotTube :=
  ⟨q₀, ⟨(0, 0), by simp [sq_pos_of_pos C.δ_pos], C.sliceMap_zero⟩, rfl⟩

/-- `BInt S` is path-connected as a continuous quotient of simply connected `S.SliceInt`. -/
instance instPathConnectedBInt (S : SmoothVacuumBlackHoleExterior) : PathConnectedSpace (BInt S) := by
  have : SimplyConnectedSpace S.SliceInt := sliceInt_simplyConnected S
  have hpc : IsPathConnected (Set.univ : Set S.SliceInt) := isPathConnected_univ
  have himg : IsPathConnected ((qInt S) '' Set.univ) :=
    hpc.image (sliceIntAction S).continuous_proj
  rw [Set.image_univ, show Set.range (qInt S) = Set.univ from (sliceIntAction S).proj_surj.range_eq] at himg
  exact pathConnectedSpace_iff_univ.mpr himg

/-- `BInt S` is simply connected: `qInt S : S.SliceInt → BInt S` has path-connected fibers
and continuous local sections at every regular (`m = 1`), open-axis, and axis-corner point. -/
instance instSimplyConnectedBInt (S : SmoothVacuumBlackHoleExterior) :
    SimplyConnectedSpace (BInt S) := by
  have hSC : SimplyConnectedSpace S.SliceInt := sliceInt_simplyConnected S
  have hX : ∀ x : S.SliceInt, Subsingleton (FundamentalGroup S.SliceInt x) := fun x =>
    ⟨fun g₁ g₂ => by
      have h1 : g₁.toPath = g₂.toPath := by
        refine Quotient.inductionOn₂ g₁.toPath g₂.toPath fun α₁ α₂ => ?_
        exact Quotient.sound (SimplyConnectedSpace.paths_homotopic α₁ α₂)
      exact congrArg FundamentalGroup.fromPath h1⟩
  have hsec : ∀ b : BInt S, ∃ U : Set (BInt S), IsOpen U ∧ b ∈ U ∧
      ∃ σ : BInt S → S.SliceInt, ContinuousOn σ U ∧ ∀ y ∈ U, qInt S (σ y) = y := by
    intro b
    obtain ⟨q, rfl⟩ := (sliceIntAction S).proj_surj b
    by_cases hreg : q ∈ sliceIntReg S
    · obtain ⟨C⟩ := regularSliceChart_exists S hreg
      have hm1 : C.m = 1 := regularSliceChart_m_eq_one C
      let e := C.freeChart hm1
      refine ⟨e.source, e.open_source, C.center_mem_quotTube, fun y => C.sliceMap (e y), ?_, ?_⟩
      · exact C.sliceMap_smooth.continuousOn.comp e.continuousOn fun y hy => e.map_source hy
      · intro y hy
        change e.symm (e y) = y
        exact e.left_inv hy
    · by_cases hcor : S.sliceMarking.map q ∈ axisCorners S
      · obtain ⟨vL, vR, ⟨C⟩⟩ := rawAxisCornerChart_exists S hcor
        classical
        let σ : BInt S → S.SliceInt := fun y =>
          if hy : y ∈ C.quotTube then
            let p := (C.quotHomeo ⟨y, hy⟩).1
            C.sliceMap ![p.1, 0, p.2, 0]
          else q
        refine ⟨C.quotTube, C.isOpen_quotTube, C.center_mem_quotTube, σ, ?_, ?_⟩
        · rw [continuousOn_iff_continuous_domRestrict]
          have heq : C.quotTube.domRestrict σ =
              fun y : C.quotTube => C.sliceMap ![(C.quotHomeo y).1.1, 0, (C.quotHomeo y).1.2, 0] := by
            funext y; simp [σ, y.2]
          rw [heq]
          have hcoord : Continuous (fun y : C.quotTube =>
              (![(C.quotHomeo y).1.1, 0, (C.quotHomeo y).1.2, 0] : Coord4)) := by
            rw [continuous_pi_iff]; intro i; fin_cases i
            · exact continuous_fst.comp (continuous_subtype_val.comp C.quotHomeo.continuous)
            · exact continuous_const
            · exact continuous_snd.comp (continuous_subtype_val.comp C.quotHomeo.continuous)
            · exact continuous_const
          exact C.sliceMap_smooth.continuousOn.comp_continuous hcoord fun y => by
            change ∑ i : Fin 4, (![(C.quotHomeo y).1.1, 0, (C.quotHomeo y).1.2, 0] : Coord4) i ^ 2 < C.r_euc ^ 2
            simpa [Fin.sum_univ_four] using (C.quotHomeo y).2.2.2
        · intro y hy
          simp only [σ, hy, ↓reduceDIte]
          exact congrArg Subtype.val (C.quotHomeo.symm_apply_apply ⟨y, hy⟩)
      · have hnotreg : S.sliceMarking.map q ∉ regularExterior S := hreg
        obtain ⟨v, ⟨C⟩⟩ := openAxisSliceChart_exists S hnotreg hcor
        classical
        let σ : BInt S → S.SliceInt := fun y =>
          if hy : y ∈ C.quotTube then
            let p := (C.quotHomeo ⟨y, hy⟩).1
            C.sliceMap (p.1, 0, p.2)
          else q
        refine ⟨C.quotTube, C.isOpen_quotTube, C.center_mem_quotTube, σ, ?_, ?_⟩
        · rw [continuousOn_iff_continuous_domRestrict]
          have heq : C.quotTube.domRestrict σ =
              fun y : C.quotTube => C.sliceMap ((C.quotHomeo y).1.1, 0, (C.quotHomeo y).1.2) := by
            funext y; simp [σ, y.2]
          rw [heq]
          have hcoord : Continuous (fun y : C.quotTube =>
              ((C.quotHomeo y).1.1, (0 : ℝ), (C.quotHomeo y).1.2)) :=
            (continuous_fst.comp (continuous_subtype_val.comp C.quotHomeo.continuous)).prodMk
              (continuous_const.prodMk
                (continuous_snd.comp (continuous_subtype_val.comp C.quotHomeo.continuous)))
          exact C.sliceMap_smooth.continuousOn.comp_continuous hcoord fun y =>
            ⟨by simp [sq_lt_sq₀ (C.quotHomeo y).2.1 C.δ_pos.le, (C.quotHomeo y).2.2.1],
             (C.quotHomeo y).2.2.2⟩
        · intro y hy
          simp only [σ, hy, ↓reduceDIte]
          exact congrArg Subtype.val (C.quotHomeo.symm_apply_apply ⟨y, hy⟩)
  have hFG : ∀ b : BInt S, Subsingleton (FundamentalGroup (BInt S) b) :=
    OrbitSpace.fundamentalGroup_subsingleton_of_connected_fiber_quotient
      (qInt S) (sliceIntAction S).continuous_proj (sliceIntAction S).isPathConnected_fiber hsec hX
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨inferInstance, fun b γ => ?_⟩
  have heq : (FundamentalGroup.fromPath ⟦γ⟧ : FundamentalGroup (BInt S) b) =
      FundamentalGroup.fromPath ⟦Path.refl b⟧ := (hFG b).elim _ _
  exact Quotient.exact (congrArg FundamentalGroup.toPath heq)

/-- `BReg S` is path-connected: it is connected and locally path-connected via `freeChart` disks. -/
instance instPathConnectedBReg (S : SmoothVacuumBlackHoleExterior) : PathConnectedSpace (BReg S) := by
  have hne : Nonempty (BReg S) := (isConnected_BRegSet S).nonempty.to_subtype
  obtain ⟨b₀⟩ := hne
  have hloc : ∀ b : BReg S, ∃ W : Set (BReg S), IsOpen W ∧ b ∈ W ∧ IsPathConnected W := by
    intro b
    obtain ⟨q, hq, hqb⟩ := b.2
    obtain ⟨C⟩ := regularSliceChart_exists S hq
    have hm1 : C.m = 1 := regularSliceChart_m_eq_one C
    let e := C.freeChart hm1
    let D : Set Plane := {w : Plane | w.1 ^ 2 + w.2 ^ 2 < C.δ ^ 2}
    have hD_pc : IsPathConnected D := by
      refine ⟨(0, 0), by change (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 < C.δ ^ 2; simp [sq_pos_of_pos C.δ_pos],
        fun w hw => ?_⟩
      refine ⟨{
        toFun := fun t => ((t : ℝ) * w.1, (t : ℝ) * w.2)
        continuous_toFun := (continuous_subtype_val.mul continuous_const).prodMk
          (continuous_subtype_val.mul continuous_const)
        source' := by ext <;> simp
        target' := by ext <;> simp }, fun t => ?_⟩
      change ((t : ℝ) * w.1) ^ 2 + ((t : ℝ) * w.2) ^ 2 < C.δ ^ 2
      have hw' : w.1 ^ 2 + w.2 ^ 2 < C.δ ^ 2 := hw
      have ht1 : (t : ℝ) ^ 2 ≤ 1 := by nlinarith [t.2.1, t.2.2]
      have hsq : ((t : ℝ) * w.1) ^ 2 + ((t : ℝ) * w.2) ^ 2 = (t : ℝ) ^ 2 * (w.1 ^ 2 + w.2 ^ 2) := by ring
      rw [hsq]
      nlinarith [sq_nonneg w.1, sq_nonneg w.2, hw']
    let f : D → BReg S := fun w => ⟨e.symm w.1, C.quotTube_subset_BRegSet (e.map_target w.2)⟩
    have hf_cont : Continuous f :=
      Continuous.subtype_mk (e.continuousOn_invFun.comp_continuous continuous_subtype_val fun w => w.2) _
    have hW_eq : Set.range f = Subtype.val ⁻¹' e.source := by
      ext x; constructor
      · rintro ⟨w, rfl⟩; exact e.map_target w.2
      · intro hx; exact ⟨⟨e x.1, e.map_source hx⟩, Subtype.ext (e.left_inv hx)⟩
    refine ⟨Subtype.val ⁻¹' e.source, e.open_source.preimage continuous_subtype_val,
      by change b.1 ∈ e.source; rw [← hqb]; exact C.center_mem_quotTube, ?_⟩
    rw [← hW_eq, ← Set.image_univ]
    have : PathConnectedSpace D := isPathConnected_iff_pathConnectedSpace.mp hD_pc
    exact isPathConnected_univ.image hf_cont
  let P : Set (BReg S) := {b : BReg S | Joined b₀ b}
  have hP_open : IsOpen P := by
    rw [isOpen_iff_mem_nhds]
    intro b hb
    obtain ⟨W, hWo, hbW, hWpc⟩ := hloc b
    refine Filter.mem_of_superset (hWo.mem_nhds hbW) fun x hx => ?_
    exact hb.trans (hWpc.joinedIn b hbW x hx).joined
  have hPc_open : IsOpen Pᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro b hb
    obtain ⟨W, hWo, hbW, hWpc⟩ := hloc b
    refine Filter.mem_of_superset (hWo.mem_nhds hbW) fun x hx hjoin => ?_
    exact hb (hjoin.trans (hWpc.joinedIn x hx b hbW).joined)
  have hP_clopen : IsClopen P := ⟨isOpen_compl_iff.mp hPc_open, hP_open⟩
  have hP_univ : P = Set.univ :=
    (isClopen_iff.mp hP_clopen).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨b₀, Joined.refl b₀⟩)
  refine ⟨⟨b₀⟩, fun a b => ?_⟩
  have ha : Joined b₀ a := by show a ∈ P; rw [hP_univ]; exact Set.mem_univ a
  have hb : Joined b₀ b := by show b ∈ P; rw [hP_univ]; exact Set.mem_univ b
  exact ha.symm.trans hb

/-- Helper bump `χ_ε(t) = max 0 (1 - t / ε)` for monotone-displacement radial push-ins. -/
private def pushBump (ε t : ℝ) : ℝ := max 0 (1 - t / ε)

private theorem continuous_pushBump (ε : ℝ) : Continuous (pushBump ε) :=
  continuous_const.max (continuous_const.sub (continuous_id.div_const ε))

private theorem pushBump_nonneg (ε t : ℝ) : 0 ≤ pushBump ε t := le_max_left _ _

private theorem pushBump_le_one {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) : pushBump ε t ≤ 1 := by
  unfold pushBump
  have hdiv : 0 ≤ t / ε := div_nonneg ht hε.le
  exact max_le zero_le_one (by linarith)

private theorem pushBump_pos {ε t : ℝ} (hε : 0 < ε) (ht : t < ε) : 0 < pushBump ε t := by
  unfold pushBump
  have hlt : t / ε < 1 := (div_lt_one hε).mpr ht
  exact lt_max_of_lt_right (by linarith)

private theorem pushBump_eq_zero {ε t : ℝ} (hε : 0 < ε) (ht : ε ≤ t) : pushBump ε t = 0 := by
  unfold pushBump
  have hge : 1 ≤ t / ε := (one_le_div hε).mpr ht
  exact max_eq_left (by linarith)

/-- Local monotone-displacement push-in around a boundary point `b ∈ BInt S \ BRegSet S` fixing
a compact subset `K ⊆ BRegSet S` pointwise. -/
private structure LocalPushIn (S : SmoothVacuumBlackHoleExterior) (K : Set (BInt S)) where
  V : Set (BInt S)
  V_open : IsOpen V
  P : BInt S → BInt S
  P_cont : Continuous P
  P_fix_K : ∀ x ∈ K, P x = x
  P_mono : ∀ x : BInt S, P x = x ∨ P x ∈ BRegSet S
  P_push_V : ∀ x ∈ V, P x ∈ BRegSet S

/-- Existence of a `LocalPushIn` around any open-axis point `q₀`. -/
private theorem exists_localPushIn_openAxis {S : SmoothVacuumBlackHoleExterior}
    {K : Set (BInt S)} (hK_comp : IsCompact K) {q₀ : S.SliceInt} {v : ℤ × ℤ}
    (C : OpenAxisSliceChart S q₀ v) (hdisj : qInt S q₀ ∉ K) :
    ∃ pi : LocalPushIn S K, qInt S q₀ ∈ pi.V := by
  classical
  let ψ := C.quotHomeo
  let b₀ : C.quotTube := ⟨qInt S q₀, C.center_mem_quotTube⟩
  have hK_closed : IsClosed K := hK_comp.isClosed
  have hW_open : IsOpen (Subtype.val ⁻¹' Kᶜ : Set C.quotTube) :=
    hK_closed.isOpen_compl.preimage continuous_subtype_val
  have himg_open : IsOpen (ψ '' (Subtype.val ⁻¹' Kᶜ : Set C.quotTube)) :=
    ψ.isOpenMap _ hW_open
  have h0_mem : (⟨(0, 0), ⟨le_rfl, C.δ_pos, by simp [C.δ_pos]⟩⟩ : HalfDisk C.δ) ∈
      ψ '' (Subtype.val ⁻¹' Kᶜ : Set C.quotTube) := by
    refine ⟨b₀, hdisj, Subtype.ext C.quotHomeo_center⟩
  obtain ⟨U, hUo, hUeq⟩ := isOpen_induced_iff.mp himg_open
  have h0U : (0, 0) ∈ U := by
    have : (⟨(0, 0), ⟨le_rfl, C.δ_pos, by simp [C.δ_pos]⟩⟩ : HalfDisk C.δ) ∈ Subtype.val ⁻¹' U := by
      rw [hUeq]; exact h0_mem
    exact this
  obtain ⟨r, hr_pos, hball_sub⟩ := Metric.isOpen_iff.mp hUo (0, 0) h0U
  let ε : ℝ := min (C.δ / 3) (r / 2)
  have hε_pos : 0 < ε := lt_min (by linarith [C.δ_pos]) (half_pos hr_pos)
  have hε_lt_δ : 2 * ε < C.δ := by
    have h1 : ε ≤ C.δ / 3 := min_le_left _ _
    linarith [C.δ_pos]
  have hε_lt_r : ε < r := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr_pos)
  let Box : Set Plane := {p : Plane | 0 ≤ p.1 ∧ p.1 ≤ ε ∧ |p.2| ≤ ε}
  have hBox_sub_half : Box ⊆ HalfDisk C.δ := fun p hp =>
    ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hBox_sub_U : Box ⊆ U := fun p hp => by
    apply hball_sub
    rw [Metric.mem_ball, Prod.dist_eq]
    have h1 : dist p.1 0 ≤ ε := by rw [Real.dist_eq, sub_zero, abs_of_nonneg hp.1]; exact hp.2.1
    have h2 : dist p.2 0 ≤ ε := by rw [Real.dist_eq, sub_zero]; exact hp.2.2
    exact lt_of_le_of_lt (max_le h1 h2) hε_lt_r
  have hBox_comp : IsCompact Box := by
    have heq : Box = Set.Icc 0 ε ×ˢ Set.Icc (-ε) ε := by
      ext p; simp only [Box, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc, abs_le]; tauto
    rw [heq]; exact isCompact_Icc.prod isCompact_Icc
  let fPush : Plane → Plane := fun p =>
    (p.1 + (ε / 2) * pushBump ε p.1 * pushBump ε |p.2|, p.2)
  have hfPush_cont : Continuous fPush :=
    (continuous_fst.add ((continuous_const.mul ((continuous_pushBump ε).comp continuous_fst)).mul
      ((continuous_pushBump ε).comp continuous_snd.abs))).prodMk continuous_snd
  have hfPush_eq_id : ∀ p : Plane, ε ≤ p.1 ∨ ε ≤ |p.2| → fPush p = p := by
    intro p hp
    rcases hp with h1 | h2
    · simp [fPush, pushBump_eq_zero hε_pos h1]
    · simp [fPush, pushBump_eq_zero hε_pos h2]
  have hfPush_mem : ∀ p ∈ HalfDisk C.δ, fPush p ∈ HalfDisk C.δ := by
    intro p hp
    by_cases hbox : p.1 < ε ∧ |p.2| < ε
    · have hb1 : 0 ≤ pushBump ε p.1 := pushBump_nonneg _ _
      have hb1' : pushBump ε p.1 ≤ 1 := pushBump_le_one hε_pos hp.1
      have hb2 : 0 ≤ pushBump ε |p.2| := pushBump_nonneg _ _
      have hb2' : pushBump ε |p.2| ≤ 1 := pushBump_le_one hε_pos (abs_nonneg _)
      have hmul_nn : 0 ≤ (ε / 2) * pushBump ε p.1 * pushBump ε |p.2| := by positivity
      have hmul_le : (ε / 2) * pushBump ε p.1 * pushBump ε |p.2| ≤ ε / 2 := by
        calc (ε / 2) * pushBump ε p.1 * pushBump ε |p.2|
            ≤ (ε / 2) * 1 * 1 := by
              have h1 : (ε / 2) * pushBump ε p.1 ≤ (ε / 2) * 1 :=
                mul_le_mul_of_nonneg_left hb1' (half_pos hε_pos).le
              exact mul_le_mul h1 hb2' hb2 (by linarith)
          _ = ε / 2 := by ring
      exact ⟨by dsimp [fPush]; linarith [hp.1], by dsimp [fPush]; linarith [hbox.1], hp.2.2⟩
    · have hout : ε ≤ p.1 ∨ ε ≤ |p.2| := by
        rw [not_and_or] at hbox; exact hbox.imp le_of_not_gt le_of_not_gt
      rw [hfPush_eq_id p hout]; exact hp
  let P : BInt S → BInt S := fun x =>
    if hx : x ∈ C.quotTube then
      (ψ.symm ⟨fPush (ψ ⟨x, hx⟩).1, hfPush_mem _ (ψ ⟨x, hx⟩).2⟩).1
    else x
  let BoxHalf : Set (HalfDisk C.δ) := Subtype.val ⁻¹' Box
  have hBoxHalf_comp : IsCompact BoxHalf :=
    ((Topology.IsInducing.subtypeVal).isCompact_preimage_iff
      (by rw [Subtype.range_coe]; exact hBox_sub_half)).mpr hBox_comp
  let BoxB : Set (BInt S) := Subtype.val '' (ψ.symm '' BoxHalf)
  have hBoxB_closed : IsClosed BoxB :=
    ((hBoxHalf_comp.image ψ.symm.continuous).image continuous_subtype_val).isClosed
  have hP_id_outside : ∀ x ∉ BoxB, P x = x := by
    intro x hx
    by_cases ht : x ∈ C.quotTube
    · simp only [P, ht, ↓reduceDIte]
      have hnotbox : (ψ ⟨x, ht⟩).1 ∉ Box := by
        intro hmem
        apply hx
        refine ⟨⟨x, ht⟩, ⟨ψ ⟨x, ht⟩, hmem, ψ.symm_apply_apply _⟩, rfl⟩
      have hout : ε ≤ (ψ ⟨x, ht⟩).1.1 ∨ ε ≤ |(ψ ⟨x, ht⟩).1.2| := by
        by_contra hno
        push Not at hno
        exact hnotbox ⟨(ψ ⟨x, ht⟩).2.1, hno.1.le, hno.2.le⟩
      have hfeq : (⟨fPush (ψ ⟨x, ht⟩).1, hfPush_mem _ (ψ ⟨x, ht⟩).2⟩ : HalfDisk C.δ) =
          ψ ⟨x, ht⟩ := Subtype.ext (hfPush_eq_id _ hout)
      rw [hfeq, ψ.symm_apply_apply]
    · simp only [P, ht, ↓reduceDIte]
  have hP_cont : Continuous P := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases ht : x ∈ C.quotTube
    · have hcon_on : ContinuousOn P C.quotTube := by
        rw [continuousOn_iff_continuous_domRestrict]
        have heq : C.quotTube.domRestrict P = fun y : C.quotTube =>
            (ψ.symm ⟨fPush (ψ y).1, hfPush_mem _ (ψ y).2⟩).1 := by
          funext y; simp [P, y.2]
        rw [heq]
        exact continuous_subtype_val.comp (ψ.symm.continuous.comp
          (Continuous.subtype_mk (hfPush_cont.comp (continuous_subtype_val.comp ψ.continuous)) _))
      exact hcon_on.continuousAt (C.isOpen_quotTube.mem_nhds ht)
    · have hx_out : x ∈ BoxBᶜ := fun hmem => by
        rcases hmem with ⟨y, _, rfl⟩; exact ht y.2
      exact continuousAt_id.congr
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨BoxBᶜ, hBoxB_closed.isOpen_compl.mem_nhds hx_out,
          fun y hy => (hP_id_outside y hy).symm⟩)
  have hP_fix_K : ∀ x ∈ K, P x = x := by
    intro x hxK
    apply hP_id_outside
    rintro ⟨y, ⟨p, hpBox, rfl⟩, rfl⟩
    have hpU : p.1 ∈ U := hBox_sub_U hpBox
    have hp_in : p ∈ ψ '' (Subtype.val ⁻¹' Kᶜ : Set C.quotTube) := by
      rw [← hUeq]; exact hpU
    obtain ⟨z, hzK, hzp⟩ := hp_in
    have hzy : ψ.symm p = z := by rw [← hzp, ψ.symm_apply_apply]
    exact hzK (by rw [← hzy]; exact hxK)
  let VHalf : Set (HalfDisk C.δ) := {p : HalfDisk C.δ | p.1.1 < ε ∧ |p.1.2| < ε}
  have hVHalf_o : IsOpen VHalf :=
    (isOpen_lt (continuous_fst.comp continuous_subtype_val) continuous_const).inter
      (isOpen_lt (continuous_snd.comp continuous_subtype_val).abs continuous_const)
  let V : Set (BInt S) := Subtype.val '' (ψ.symm '' VHalf)
  have hV_open : IsOpen V :=
    C.isOpen_quotTube.isOpenMap_subtype_val _ (ψ.symm.isOpenMap _ hVHalf_o)
  have hP_push_sub : ∀ (x : BInt S) (hx : x ∈ C.quotTube),
      (ψ ⟨x, hx⟩).1.1 < ε → |(ψ ⟨x, hx⟩).1.2| < ε → P x ∈ BRegSet S := by
    intro x hx h1 h2
    simp only [P, hx, ↓reduceDIte]
    rw [C.quotHomeo_mem_BRegSet_iff]
    change 0 < (ψ (ψ.symm ⟨fPush (ψ ⟨x, hx⟩).1, hfPush_mem _ (ψ ⟨x, hx⟩).2⟩)).1.1
    rw [ψ.apply_symm_apply]
    dsimp only [fPush]
    have hb1 : 0 < pushBump ε (ψ ⟨x, hx⟩).1.1 := pushBump_pos hε_pos h1
    have hb2 : 0 < pushBump ε |(ψ ⟨x, hx⟩).1.2| := pushBump_pos hε_pos h2
    have hpos : 0 < (ε / 2) * pushBump ε (ψ ⟨x, hx⟩).1.1 * pushBump ε |(ψ ⟨x, hx⟩).1.2| := by positivity
    linarith [(ψ ⟨x, hx⟩).2.1]
  refine ⟨{
    V := V
    V_open := hV_open
    P := P
    P_cont := hP_cont
    P_fix_K := hP_fix_K
    P_mono := fun x => by
      by_cases hx : x ∈ C.quotTube
      · by_cases hlt : (ψ ⟨x, hx⟩).1.1 < ε ∧ |(ψ ⟨x, hx⟩).1.2| < ε
        · exact Or.inr (hP_push_sub x hx hlt.1 hlt.2)
        · left
          simp only [P, hx, ↓reduceDIte]
          have hout : ε ≤ (ψ ⟨x, hx⟩).1.1 ∨ ε ≤ |(ψ ⟨x, hx⟩).1.2| := by
            rw [not_and_or] at hlt; exact hlt.imp le_of_not_gt le_of_not_gt
          have hfeq : (⟨fPush (ψ ⟨x, hx⟩).1, hfPush_mem _ (ψ ⟨x, hx⟩).2⟩ : HalfDisk C.δ) =
              ψ ⟨x, hx⟩ := Subtype.ext (hfPush_eq_id _ hout)
          rw [hfeq, ψ.symm_apply_apply]
      · exact Or.inl (by simp [P, hx])
    P_push_V := fun x hxV => by
      rcases hxV with ⟨y, ⟨p, hpV, rfl⟩, rfl⟩
      apply hP_push_sub (ψ.symm p).1 (ψ.symm p).2
      · change (ψ (ψ.symm p)).1.1 < ε; rw [ψ.apply_symm_apply]; exact hpV.1
      · change |(ψ (ψ.symm p)).1.2| < ε; rw [ψ.apply_symm_apply]; exact hpV.2 }, ?_⟩
  refine ⟨b₀, ⟨ψ b₀, ?_, ψ.symm_apply_apply b₀⟩, rfl⟩
  change (ψ b₀).1.1 < ε ∧ |(ψ b₀).1.2| < ε
  rw [show (ψ b₀).1 = (0, 0) from C.quotHomeo_center]
  exact ⟨hε_pos, by simpa using hε_pos⟩

/-- Existence of a `LocalPushIn` around any axis-axis corner `q₀`. -/
private theorem exists_localPushIn_corner {S : SmoothVacuumBlackHoleExterior}
    {K : Set (BInt S)} (hK_comp : IsCompact K) {q₀ : S.SliceInt} {vL vR : ℤ × ℤ}
    (C : RawAxisCornerChart S q₀ vL vR) (hdisj : qInt S q₀ ∉ K) :
    ∃ pi : LocalPushIn S K, qInt S q₀ ∈ pi.V := by
  classical
  let ψ := C.quotHomeo
  let b₀ : C.quotTube := ⟨qInt S q₀, C.center_mem_quotTube⟩
  have hK_closed : IsClosed K := hK_comp.isClosed
  have hW_open : IsOpen (Subtype.val ⁻¹' Kᶜ : Set C.quotTube) :=
    hK_closed.isOpen_compl.preimage continuous_subtype_val
  have himg_open : IsOpen (ψ '' (Subtype.val ⁻¹' Kᶜ : Set C.quotTube)) :=
    ψ.isOpenMap _ hW_open
  have h0_mem : (⟨(0, 0), ⟨le_rfl, le_rfl, by simp [sq_pos_of_pos C.r_euc_pos]⟩⟩ : QuadDisk C.r_euc) ∈
      ψ '' (Subtype.val ⁻¹' Kᶜ : Set C.quotTube) :=
    ⟨b₀, hdisj, Subtype.ext C.quotHomeo_center⟩
  obtain ⟨U, hUo, hUeq⟩ := isOpen_induced_iff.mp himg_open
  have h0U : (0, 0) ∈ U := by
    have : (⟨(0, 0), ⟨le_rfl, le_rfl, by simp [sq_pos_of_pos C.r_euc_pos]⟩⟩ : QuadDisk C.r_euc) ∈
        Subtype.val ⁻¹' U := by rw [hUeq]; exact h0_mem
    exact this
  obtain ⟨r, hr_pos, hball_sub⟩ := Metric.isOpen_iff.mp hUo (0, 0) h0U
  let ε : ℝ := min (C.r_euc / 3) (r / 2)
  have hε_pos : 0 < ε := lt_min (by linarith [C.r_euc_pos]) (half_pos hr_pos)
  have h3ε_le : 3 * ε ≤ C.r_euc := by
    have h1 : ε ≤ C.r_euc / 3 := min_le_left _ _
    linarith
  have hε_lt_r : ε < r := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr_pos)
  let Box : Set Plane := {p : Plane | 0 ≤ p.1 ∧ p.1 ≤ ε ∧ 0 ≤ p.2 ∧ p.2 ≤ ε}
  have hBox_sub_quad : Box ⊆ QuadDisk C.r_euc := fun p hp =>
    ⟨hp.1, hp.2.2.1, by nlinarith [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, h3ε_le, hε_pos]⟩
  have hBox_sub_U : Box ⊆ U := fun p hp => by
    apply hball_sub
    rw [Metric.mem_ball, Prod.dist_eq]
    have h1 : dist p.1 0 ≤ ε := by rw [Real.dist_eq, sub_zero, abs_of_nonneg hp.1]; exact hp.2.1
    have h2 : dist p.2 0 ≤ ε := by rw [Real.dist_eq, sub_zero, abs_of_nonneg hp.2.2.1]; exact hp.2.2.2
    exact lt_of_le_of_lt (max_le h1 h2) hε_lt_r
  have hBox_comp : IsCompact Box := by
    have heq : Box = Set.Icc 0 ε ×ˢ Set.Icc 0 ε := by
      ext p; simp only [Box, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc]; tauto
    rw [heq]; exact isCompact_Icc.prod isCompact_Icc
  let fPush : Plane → Plane := fun p =>
    let d := (ε / 2) * pushBump ε p.1 * pushBump ε p.2
    (p.1 + d, p.2 + d)
  have hfPush_cont : Continuous fPush := by
    have hd : Continuous (fun p : Plane => (ε / 2) * pushBump ε p.1 * pushBump ε p.2) :=
      (continuous_const.mul ((continuous_pushBump ε).comp continuous_fst)).mul
        ((continuous_pushBump ε).comp continuous_snd)
    exact (continuous_fst.add hd).prodMk (continuous_snd.add hd)
  have hfPush_eq_id : ∀ p : Plane, ε ≤ p.1 ∨ ε ≤ p.2 → fPush p = p := by
    intro p hp
    rcases hp with h1 | h2
    · simp [fPush, pushBump_eq_zero hε_pos h1]
    · simp [fPush, pushBump_eq_zero hε_pos h2]
  have hfPush_mem : ∀ p ∈ QuadDisk C.r_euc, fPush p ∈ QuadDisk C.r_euc := by
    intro p hp
    by_cases hbox : p.1 < ε ∧ p.2 < ε
    · have hb1 : 0 ≤ pushBump ε p.1 := pushBump_nonneg _ _
      have hb1' : pushBump ε p.1 ≤ 1 := pushBump_le_one hε_pos hp.1
      have hb2 : 0 ≤ pushBump ε p.2 := pushBump_nonneg _ _
      have hb2' : pushBump ε p.2 ≤ 1 := pushBump_le_one hε_pos hp.2.1
      set d := (ε / 2) * pushBump ε p.1 * pushBump ε p.2
      have hd_nn : 0 ≤ d := by positivity
      have hd_le : d ≤ ε / 2 := by
        calc d ≤ (ε / 2) * 1 * 1 := by
              have h1 : (ε / 2) * pushBump ε p.1 ≤ (ε / 2) * 1 :=
                mul_le_mul_of_nonneg_left hb1' (half_pos hε_pos).le
              exact mul_le_mul h1 hb2' hb2 (by linarith)
          _ = ε / 2 := by ring
      refine ⟨by show 0 ≤ p.1 + d; linarith [hp.1, hd_nn],
        by show 0 ≤ p.2 + d; linarith [hp.2.1, hd_nn], ?_⟩
      change (p.1 + d) ^ 2 + (p.2 + d) ^ 2 < C.r_euc ^ 2
      have h1 : p.1 + d ≤ 3 / 2 * ε := by linarith [hbox.1]
      have h2 : p.2 + d ≤ 3 / 2 * ε := by linarith [hbox.2]
      have hnn1 : 0 ≤ p.1 + d := by linarith [hp.1]
      have hnn2 : 0 ≤ p.2 + d := by linarith [hp.2.1]
      nlinarith [h3ε_le, hε_pos]
    · have hout : ε ≤ p.1 ∨ ε ≤ p.2 := by
        rw [not_and_or] at hbox; exact hbox.imp le_of_not_gt le_of_not_gt
      rw [hfPush_eq_id p hout]; exact hp
  let P : BInt S → BInt S := fun x =>
    if hx : x ∈ C.quotTube then
      (ψ.symm ⟨fPush (ψ ⟨x, hx⟩).1, hfPush_mem _ (ψ ⟨x, hx⟩).2⟩).1
    else x
  let BoxQuad : Set (QuadDisk C.r_euc) := Subtype.val ⁻¹' Box
  have hBoxQuad_comp : IsCompact BoxQuad :=
    ((Topology.IsInducing.subtypeVal).isCompact_preimage_iff
      (by rw [Subtype.range_coe]; exact hBox_sub_quad)).mpr hBox_comp
  let BoxB : Set (BInt S) := Subtype.val '' (ψ.symm '' BoxQuad)
  have hBoxB_closed : IsClosed BoxB :=
    ((hBoxQuad_comp.image ψ.symm.continuous).image continuous_subtype_val).isClosed
  have hP_id_outside : ∀ x ∉ BoxB, P x = x := by
    intro x hx
    by_cases ht : x ∈ C.quotTube
    · simp only [P, ht, ↓reduceDIte]
      have hnotbox : (ψ ⟨x, ht⟩).1 ∉ Box := by
        intro hmem
        apply hx
        refine ⟨⟨x, ht⟩, ⟨ψ ⟨x, ht⟩, hmem, ψ.symm_apply_apply _⟩, rfl⟩
      have hout : ε ≤ (ψ ⟨x, ht⟩).1.1 ∨ ε ≤ (ψ ⟨x, ht⟩).1.2 := by
        by_contra hno
        push Not at hno
        exact hnotbox ⟨(ψ ⟨x, ht⟩).2.1, hno.1.le, (ψ ⟨x, ht⟩).2.2.1, hno.2.le⟩
      have hfeq : (⟨fPush (ψ ⟨x, ht⟩).1, hfPush_mem _ (ψ ⟨x, ht⟩).2⟩ : QuadDisk C.r_euc) =
          ψ ⟨x, ht⟩ := Subtype.ext (hfPush_eq_id _ hout)
      rw [hfeq, ψ.symm_apply_apply]
    · simp only [P, ht, ↓reduceDIte]
  have hP_cont : Continuous P := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases ht : x ∈ C.quotTube
    · have hcon_on : ContinuousOn P C.quotTube := by
        rw [continuousOn_iff_continuous_domRestrict]
        have heq : C.quotTube.domRestrict P = fun y : C.quotTube =>
            (ψ.symm ⟨fPush (ψ y).1, hfPush_mem _ (ψ y).2⟩).1 := by
          funext y; simp [P, y.2]
        rw [heq]
        exact continuous_subtype_val.comp (ψ.symm.continuous.comp
          (Continuous.subtype_mk (hfPush_cont.comp (continuous_subtype_val.comp ψ.continuous)) _))
      exact hcon_on.continuousAt (C.isOpen_quotTube.mem_nhds ht)
    · have hx_out : x ∈ BoxBᶜ := fun hmem => by
        rcases hmem with ⟨y, _, rfl⟩; exact ht y.2
      exact continuousAt_id.congr
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨BoxBᶜ, hBoxB_closed.isOpen_compl.mem_nhds hx_out,
          fun y hy => (hP_id_outside y hy).symm⟩)
  have hP_fix_K : ∀ x ∈ K, P x = x := by
    intro x hxK
    apply hP_id_outside
    rintro ⟨y, ⟨p, hpBox, rfl⟩, rfl⟩
    have hpU : p.1 ∈ U := hBox_sub_U hpBox
    have hp_in : p ∈ ψ '' (Subtype.val ⁻¹' Kᶜ : Set C.quotTube) := by
      rw [← hUeq]; exact hpU
    obtain ⟨z, hzK, hzp⟩ := hp_in
    have hzy : ψ.symm p = z := by rw [← hzp, ψ.symm_apply_apply]
    exact hzK (by rw [← hzy]; exact hxK)
  let VQuad : Set (QuadDisk C.r_euc) := {p : QuadDisk C.r_euc | p.1.1 < ε ∧ p.1.2 < ε}
  have hVQuad_o : IsOpen VQuad :=
    (isOpen_lt (continuous_fst.comp continuous_subtype_val) continuous_const).inter
      (isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const)
  let V : Set (BInt S) := Subtype.val '' (ψ.symm '' VQuad)
  have hV_open : IsOpen V :=
    C.isOpen_quotTube.isOpenMap_subtype_val _ (ψ.symm.isOpenMap _ hVQuad_o)
  have hP_push_sub : ∀ (x : BInt S) (hx : x ∈ C.quotTube),
      (ψ ⟨x, hx⟩).1.1 < ε → (ψ ⟨x, hx⟩).1.2 < ε → P x ∈ BRegSet S := by
    intro x hx h1 h2
    simp only [P, hx, ↓reduceDIte]
    rw [C.quotHomeo_mem_BRegSet_iff]
    change 0 < (ψ (ψ.symm ⟨fPush (ψ ⟨x, hx⟩).1, hfPush_mem _ (ψ ⟨x, hx⟩).2⟩)).1.1 ∧
      0 < (ψ (ψ.symm ⟨fPush (ψ ⟨x, hx⟩).1, hfPush_mem _ (ψ ⟨x, hx⟩).2⟩)).1.2
    rw [ψ.apply_symm_apply]
    dsimp only [fPush]
    have hb1 : 0 < pushBump ε (ψ ⟨x, hx⟩).1.1 := pushBump_pos hε_pos h1
    have hb2 : 0 < pushBump ε (ψ ⟨x, hx⟩).1.2 := pushBump_pos hε_pos h2
    have hpos : 0 < (ε / 2) * pushBump ε (ψ ⟨x, hx⟩).1.1 * pushBump ε (ψ ⟨x, hx⟩).1.2 := by positivity
    exact ⟨by linarith [(ψ ⟨x, hx⟩).2.1], by linarith [(ψ ⟨x, hx⟩).2.2.1]⟩
  refine ⟨{
    V := V
    V_open := hV_open
    P := P
    P_cont := hP_cont
    P_fix_K := hP_fix_K
    P_mono := fun x => by
      by_cases hx : x ∈ C.quotTube
      · by_cases hlt : (ψ ⟨x, hx⟩).1.1 < ε ∧ (ψ ⟨x, hx⟩).1.2 < ε
        · exact Or.inr (hP_push_sub x hx hlt.1 hlt.2)
        · left
          simp only [P, hx, ↓reduceDIte]
          have hout : ε ≤ (ψ ⟨x, hx⟩).1.1 ∨ ε ≤ (ψ ⟨x, hx⟩).1.2 := by
            rw [not_and_or] at hlt; exact hlt.imp le_of_not_gt le_of_not_gt
          have hfeq : (⟨fPush (ψ ⟨x, hx⟩).1, hfPush_mem _ (ψ ⟨x, hx⟩).2⟩ : QuadDisk C.r_euc) =
              ψ ⟨x, hx⟩ := Subtype.ext (hfPush_eq_id _ hout)
          rw [hfeq, ψ.symm_apply_apply]
      · exact Or.inl (by simp [P, hx])
    P_push_V := fun x hxV => by
      rcases hxV with ⟨y, ⟨p, hpV, rfl⟩, rfl⟩
      apply hP_push_sub (ψ.symm p).1 (ψ.symm p).2
      · change (ψ (ψ.symm p)).1.1 < ε; rw [ψ.apply_symm_apply]; exact hpV.1
      · change (ψ (ψ.symm p)).1.2 < ε; rw [ψ.apply_symm_apply]; exact hpV.2 }, ?_⟩
  refine ⟨b₀, ⟨ψ b₀, ?_, ψ.symm_apply_apply b₀⟩, rfl⟩
  change (ψ b₀).1.1 < ε ∧ (ψ b₀).1.2 < ε
  rw [show (ψ b₀).1 = (0, 0) from C.quotHomeo_center]
  exact ⟨hε_pos, hε_pos⟩

/-- Finite composition of `LocalPushIn`s maps `BRegSet S ∪ ⋃ pi ∈ L, pi.V` into `BRegSet S`
while fixing `K` pointwise. -/
private theorem compose_localPushIns {S : SmoothVacuumBlackHoleExterior} {K : Set (BInt S)}
    (L : List (LocalPushIn S K)) :
    ∃ F : BInt S → BInt S,
      Continuous F ∧
      (∀ x ∈ K, F x = x) ∧
      (∀ x : BInt S, F x = x ∨ F x ∈ BRegSet S) ∧
      (∀ x : BInt S, (x ∈ BRegSet S ∨ ∃ pi ∈ L, x ∈ pi.V) → F x ∈ BRegSet S) := by
  induction L with
  | nil =>
    refine ⟨id, continuous_id, fun _ _ => rfl, fun _ => Or.inl rfl, ?_⟩
    rintro x (hx | ⟨_, hmem, _⟩)
    · exact hx
    · exact absurd hmem (List.not_mem_nil)
  | cons p0 rest ih =>
    obtain ⟨F', hF'_cont, hF'_fix, hF'_mono, hF'_push⟩ := ih
    refine ⟨p0.P ∘ F', p0.P_cont.comp hF'_cont, ?_, ?_, ?_⟩
    · intro x hxK; simp [hF'_fix x hxK, p0.P_fix_K x hxK]
    · intro x
      rcases hF'_mono x with hx' | hreg'
      · rw [Function.comp_apply, hx']; exact p0.P_mono x
      · rcases p0.P_mono (F' x) with hp | hp
        · exact Or.inr (by rw [Function.comp_apply, hp]; exact hreg')
        · exact Or.inr hp
    · intro x hx
      rcases hx with hreg | ⟨pj, hpj, hxV⟩
      · have h1 : F' x ∈ BRegSet S := hF'_push x (Or.inl hreg)
        rcases p0.P_mono (F' x) with hp | hp
        · rw [Function.comp_apply, hp]; exact h1
        · exact hp
      · rw [List.mem_cons] at hpj
        rcases hpj with hpj_eq | hpj_rest
        · rw [hpj_eq] at hxV
          rcases hF'_mono x with hx' | hreg'
          · rw [Function.comp_apply, hx']; exact p0.P_push_V x hxV
          · rcases p0.P_mono (F' x) with hp | hp
            · rw [Function.comp_apply, hp]; exact hreg'
            · exact hp
        · have h1 : F' x ∈ BRegSet S := hF'_push x (Or.inr ⟨pj, hpj_rest, hxV⟩)
          rcases p0.P_mono (F' x) with hp | hp
          · rw [Function.comp_apply, hp]; exact h1
          · exact hp

/-- `BReg S` is simply connected: any null-homotopy in `BInt S` of a loop in `BReg S` is pushed
completely into `BRegSet S` by a finite composition of boundary radial push-ins fixing the loop
pointwise. -/
instance instSimplyConnectedBReg (S : SmoothVacuumBlackHoleExterior) :
    SimplyConnectedSpace (BReg S) := by
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨inferInstance, fun b₀ γ => ?_⟩
  let γInt : Path b₀.1 b₀.1 := γ.map continuous_subtype_val
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic γInt (Path.refl b₀.1)
  let K : Set (BInt S) := {b₀.1} ∪ Set.range (fun t : unitInterval => (γ t).1)
  have hK_comp : IsCompact K :=
    isCompact_singleton.union
      (isCompact_range (continuous_subtype_val.comp γ.continuous))
  have hK_sub : K ⊆ BRegSet S := by
    rintro x (rfl | ⟨t, rfl⟩)
    · exact b₀.2
    · exact (γ t).2
  let K_bdry : Set (BInt S) := Set.range H ∩ (BRegSet S)ᶜ
  have hKbdry_comp : IsCompact K_bdry :=
    (isCompact_range H.continuous).inter_right (isOpen_BRegSet S).isClosed_compl
  have hex_pi : ∀ b ∈ K_bdry, ∃ pi : LocalPushIn S K, b ∈ pi.V := by
    intro b hb
    have hb_not_reg : b ∉ BRegSet S := hb.2
    have hb_not_K : b ∉ K := fun hK => hb_not_reg (hK_sub hK)
    obtain ⟨q, rfl⟩ := (sliceIntAction S).proj_surj b
    have hq_not_reg : S.sliceMarking.map q ∉ regularExterior S := fun hreg =>
      hb_not_reg ⟨q, hreg, rfl⟩
    by_cases hcor : S.sliceMarking.map q ∈ axisCorners S
    · obtain ⟨vL, vR, ⟨C⟩⟩ := rawAxisCornerChart_exists S hcor
      exact exists_localPushIn_corner hK_comp C hb_not_K
    · obtain ⟨v, ⟨C⟩⟩ := openAxisSliceChart_exists S hq_not_reg hcor
      exact exists_localPushIn_openAxis hK_comp C hb_not_K
  choose pi hpi_mem using hex_pi
  have hcov : K_bdry ⊆ ⋃ b : K_bdry, (pi b.1 b.2).V := fun b hb =>
    Set.mem_iUnion.mpr ⟨⟨b, hb⟩, hpi_mem b hb⟩
  obtain ⟨s_fin, hs_cov⟩ := hKbdry_comp.elim_finite_subcover
    (fun b : K_bdry => (pi b.1 b.2).V) (fun b => (pi b.1 b.2).V_open) hcov
  let L : List (LocalPushIn S K) := s_fin.toList.map fun b => pi b.1 b.2
  obtain ⟨F, hF_cont, hF_fix, _, hF_push⟩ := compose_localPushIns L
  have hFH_mem : ∀ p : unitInterval × unitInterval, F (H p) ∈ BRegSet S := by
    intro p
    apply hF_push (H p)
    by_cases hreg : H p ∈ BRegSet S
    · exact Or.inl hreg
    · right
      have hbd : H p ∈ K_bdry := ⟨Set.mem_range_self p, hreg⟩
      have hin := hs_cov hbd
      simp only [Set.mem_iUnion] at hin
      obtain ⟨b, hb_fin, hHpV⟩ := hin
      exact ⟨pi b.1 b.2, List.mem_map.mpr ⟨b, Finset.mem_toList.mpr hb_fin, rfl⟩, hHpV⟩
  exact ⟨{
    toFun := fun p => ⟨F (H p), hFH_mem p⟩
    continuous_toFun := Continuous.subtype_mk (hF_cont.comp H.continuous) hFH_mem
    map_zero_left := fun t => by
      apply Subtype.ext
      change F (H (0, t)) = (γ t).1
      have h0 : H (0, t) = γInt t := H.map_zero_left t
      rw [h0]
      exact hF_fix (γ t).1 (Or.inr ⟨t, rfl⟩)
    map_one_left := fun t => by
      apply Subtype.ext
      change F (H (1, t)) = b₀.1
      have h1 : H (1, t) = b₀.1 := H.map_one_left t
      rw [h1]
      exact hF_fix b₀.1 (Or.inl rfl)
    prop' := fun s t ht => by
      apply Subtype.ext
      rcases ht with rfl | rfl
      · change F (H (s, 0)) = (γ 0).1
        have h0 : H (s, 0) = γInt 0 := H.prop' s 0 (Or.inl rfl)
        rw [h0]
        change F (γ 0).1 = (γ 0).1
        rw [γ.source]
        exact hF_fix b₀.1 (Or.inl rfl)
      · change F (H (s, 1)) = (γ 1).1
        have h1 : H (s, 1) = γInt 1 := H.prop' s 1 (Or.inr rfl)
        rw [h1]
        change F (γ 1).1 = (γ 1).1
        rw [γ.target]
        exact hF_fix b₀.1 (Or.inl rfl) }⟩

end SimpleConnectednessBIntAndBReg

/-! ## Section 3: Smooth 2D Manifold `BReg S`, `projReg`, `gramOnB`, and `LocalCircularChart` Atlas -/

section SmoothOrbitManifold

/-- Lift an `m = 1` `RegularSliceChart S q₀` to an `OpenPartialHomeomorph (BReg S) Plane`. -/
def RegularSliceChart.regChart {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt}
    (C : RegularSliceChart S q₀) : OpenPartialHomeomorph (BReg S) Plane := by
  let hm1 : C.m = 1 := regularSliceChart_m_eq_one C
  let e := C.freeChart hm1
  let D : Set Plane := {w : Plane | w.1 ^ 2 + w.2 ^ 2 < C.δ ^ 2}
  have hq0_reg : q₀ ∈ sliceIntReg S := by
    change S.sliceMarking.map q₀ ∈ regularExterior S
    simpa [C.sliceMap_zero] using C.sliceMap_regular (0, 0) (by simp [sq_pos_of_pos C.δ_pos])
  let b0 : BReg S := ⟨qInt S q₀, ⟨q₀, hq0_reg, rfl⟩⟩
  let toF : BReg S → Plane := fun b => e b.1
  let invF : Plane → BReg S := fun w =>
    if hw : w.1 ^ 2 + w.2 ^ 2 < C.δ ^ 2 then
      ⟨qInt S (C.sliceMap w), ⟨C.sliceMap w, C.sliceMap_regular w hw, rfl⟩⟩
    else b0
  have hinv_cont : ContinuousOn invF D := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : Continuous (fun w : D => qInt S (C.sliceMap w.1)) :=
      (sliceIntAction S).continuous_proj.comp
        (C.sliceMap_smooth.continuousOn.comp_continuous continuous_subtype_val fun w => w.2)
    refine (Continuous.subtype_mk h1 fun w => ⟨C.sliceMap w.1, C.sliceMap_regular w.1 w.2, rfl⟩).congr
      fun w => Subtype.ext ?_
    have hw : w.1.1 ^ 2 + w.1.2 ^ 2 < C.δ ^ 2 := w.2
    change qInt S (C.sliceMap w.1) = (invF w.1).1
    simp only [invF, hw, ↓reduceDIte]
  exact
    { toFun := toF
      invFun := invF
      source := Subtype.val ⁻¹' e.source
      target := e.target
      map_source' := fun b hb => e.map_source hb
      map_target' := fun w hw => by
        change (invF w).1 ∈ e.source
        have hw' : w.1 ^ 2 + w.2 ^ 2 < C.δ ^ 2 := hw
        simp only [invF, hw', ↓reduceDIte]
        exact e.map_target hw
      left_inv' := fun b hb => by
        apply Subtype.ext
        have htb : e b.1 ∈ e.target := e.map_source hb
        have htb' : (e b.1).1 ^ 2 + (e b.1).2 ^ 2 < C.δ ^ 2 := htb
        change (invF (e b.1)).1 = b.1
        simp only [invF, htb', ↓reduceDIte]
        exact e.left_inv hb
      right_inv' := fun w hw => by
        have hw' : w.1 ^ 2 + w.2 ^ 2 < C.δ ^ 2 := hw
        change e (invF w).1 = w
        simp only [invF, hw', ↓reduceDIte]
        exact e.right_inv hw
      open_source := e.open_source.preimage continuous_subtype_val
      open_target := e.open_target
      continuousOn_toFun := e.continuousOn_toFun.comp continuous_subtype_val.continuousOn
        (fun _ hb => hb)
      continuousOn_invFun := hinv_cont }

theorem RegularSliceChart.regChart_target {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt}
    (C : RegularSliceChart S q₀) :
    C.regChart.target = {w : Plane | w.1 ^ 2 + w.2 ^ 2 < C.δ ^ 2} := rfl

theorem RegularSliceChart.regChart_symm_val {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt}
    (C : RegularSliceChart S q₀) {w : Plane} (hw : w.1 ^ 2 + w.2 ^ 2 < C.δ ^ 2) :
    (C.regChart.symm w).1 = qInt S (C.sliceMap w) := by
  change (if h : w.1 ^ 2 + w.2 ^ 2 < C.δ ^ 2 then _ else _ : BReg S).1 = _
  simp only [hw, ↓reduceDIte]

theorem RegularSliceChart.regChart_center_mem {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt}
    (C : RegularSliceChart S q₀) (hb : qInt S q₀ ∈ BRegSet S) :
    (⟨qInt S q₀, hb⟩ : BReg S) ∈ C.regChart.source :=
  C.center_mem_quotTube

/-- Smooth 2D `ChartedSpace` structure on `BReg S` whose atlas consists of all `C.regChart`. -/
instance instChartedSpaceBReg (S : SmoothVacuumBlackHoleExterior) : ChartedSpace Plane (BReg S) where
  atlas := {c : OpenPartialHomeomorph (BReg S) Plane |
    ∃ (q₀ : S.SliceInt) (C : RegularSliceChart S q₀), c = C.regChart}
  chartAt b :=
    let q₀ := b.2.choose
    let hq₀ : q₀ ∈ sliceIntReg S := b.2.choose_spec.1
    let C := (regularSliceChart_exists S hq₀).some
    C.regChart
  mem_chart_source b := by
    dsimp only
    let q₀ := b.2.choose
    let hq₀ : q₀ ∈ sliceIntReg S := b.2.choose_spec.1
    let hqb : qInt S q₀ = b.1 := b.2.choose_spec.2
    let C := (regularSliceChart_exists S hq₀).some
    change b.1 ∈ C.quotTube
    rw [← hqb]
    exact C.center_mem_quotTube
  chart_mem_atlas b := by
    let q₀ := b.2.choose
    let hq₀ : q₀ ∈ sliceIntReg S := b.2.choose_spec.1
    exact ⟨q₀, (regularSliceChart_exists S hq₀).some, rfl⟩

/-- `BReg S` is a smooth `C^∞` 2-manifold (`IsManifold 𝓘(ℝ, Plane) ∞ (BReg S)`). -/
instance instIsManifoldBReg (S : SmoothVacuumBlackHoleExterior) :
    IsManifold 𝓘(ℝ, Plane) ∞ (BReg S) := by
  refine isManifold_of_contDiffOn 𝓘(ℝ, Plane) ∞ (BReg S) ?_
  intro e₁ e₂ he₁ he₂
  rcases he₁ with ⟨q₁, C₁, rfl⟩
  rcases he₂ with ⟨q₂, C₂, rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, preimage_id_eq, id_eq, range_id, inter_univ]
  intro w hw
  have h1 : w ∈ C₁.regChart.target := hw.1
  have h2 : C₁.regChart.symm w ∈ C₂.regChart.source := hw.2
  have hm₁ : C₁.m = 1 := regularSliceChart_m_eq_one C₁
  have hm₂ : C₂.m = 1 := regularSliceChart_m_eq_one C₂
  have h1' : w ∈ (C₁.freeChart hm₁).target := h1
  have h2' : (C₁.freeChart hm₁).symm w ∈ (C₂.freeChart hm₂).source := by
    have hval : (C₁.regChart.symm w).1 = (C₁.freeChart hm₁).symm w :=
      C₁.regChart_symm_val h1
    rw [← hval]; exact h2
  have hsm := freeChart_transition_smooth C₁ hm₁ C₂ hm₂ h1' h2'
  have hev : (C₁.regChart.symm.trans C₂.regChart : Plane → Plane) =ᶠ[𝓝 w]
      ((C₂.freeChart hm₂) ∘ (C₁.freeChart hm₁).symm) := by
    filter_upwards [C₁.regChart.open_target.mem_nhds h1] with z hz
    change (C₂.freeChart hm₂) (C₁.regChart.symm z).1 = (C₂.freeChart hm₂) ((C₁.freeChart hm₁).symm z)
    rw [C₁.regChart_symm_val hz]; rfl
  exact (hsm.congr_of_eventuallyEq hev).contDiffWithinAt

theorem RegularSliceChart.regChart_mem_maximalAtlas {S : SmoothVacuumBlackHoleExterior}
    {q₀ : S.SliceInt} (C : RegularSliceChart S q₀) :
    C.regChart ∈ IsManifold.maximalAtlas 𝓘(ℝ, Plane) ∞ (BReg S) :=
  IsManifold.subset_maximalAtlas (⟨q₀, C, rfl⟩ : C.regChart ∈ atlas Plane (BReg S))

/-- For `p ∈ regularExterior S`, `sliceProj S p` lies in `sliceIntReg S`. -/
theorem sliceProj_mem_sliceIntReg (S : SmoothVacuumBlackHoleExterior) {p : S.M}
    (hp : p ∈ regularExterior S) : sliceProj S p ∈ sliceIntReg S := by
  change S.sliceMarking.map (sliceProj S p) ∈ regularExterior S
  have hsf := sliceFlow_sliceFlowInv S hp.1
  have heq : S.sliceMarking.map (sliceProj S p) = S.stationFlow (-sliceTime S p) p := by
    have h := congrArg (S.stationFlow (-sliceTime S p)) hsf
    dsimp only [sliceFlow, sliceFlowInv, sliceTime, sliceProj] at h
    rw [← S.station_add, neg_add_cancel, S.station_zero] at h
    exact h
  rw [heq]
  exact stationFlow_mem_regularExterior S (-sliceTime S p) hp

theorem sliceProj_stationFlow (S : SmoothVacuumBlackHoleExterior) (s : ℝ) {p : S.M}
    (hp : p ∈ S.exterior) : sliceProj S (S.stationFlow s p) = sliceProj S p := by
  have hsf : sliceFlow S (s + sliceTime S p, sliceProj S p) = S.stationFlow s p := by
    change S.stationFlow (s + sliceTime S p) (S.sliceMarking.map (sliceProj S p)) = S.stationFlow s p
    rw [S.station_add]
    exact congrArg (S.stationFlow s) (sliceFlow_sliceFlowInv S hp)
  have hinv := sliceFlowInv_sliceFlow S (s + sliceTime S p, sliceProj S p)
  rw [hsf] at hinv
  exact show (sliceFlowInv S (S.stationFlow s p)).2 = (s + sliceTime S p, sliceProj S p).2 from
    congrArg Prod.snd hinv

theorem sliceProj_axialFlow (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) {p : S.M}
    (hp : p ∈ S.exterior) :
    sliceProj S (S.axialFlow θ₁ θ₂ p) = axialSlice S θ₁ θ₂ (sliceProj S p) := by
  have hsf : sliceFlow S (sliceTime S p, axialSlice S θ₁ θ₂ (sliceProj S p)) =
      S.axialFlow θ₁ θ₂ p := by
    change S.stationFlow (sliceTime S p)
        (S.sliceMarking.map (axialSlice S θ₁ θ₂ (sliceProj S p))) = S.axialFlow θ₁ θ₂ p
    rw [sliceMarking_axialSlice, S.flow_comm]
    exact congrArg (S.axialFlow θ₁ θ₂) (sliceFlow_sliceFlowInv S hp)
  have hinv := sliceFlowInv_sliceFlow S (sliceTime S p, axialSlice S θ₁ θ₂ (sliceProj S p))
  rw [hsf] at hinv
  exact show (sliceFlowInv S (S.axialFlow θ₁ θ₂ p)).2 =
      (sliceTime S p, axialSlice S θ₁ θ₂ (sliceProj S p)).2 from congrArg Prod.snd hinv

/-- Canonical orbit projection `projReg S : S.M → BReg S` mapping `p ∈ regularExterior S` to the
`U(1)²`-orbit of `sliceProj S p`. -/
def projReg (S : SmoothVacuumBlackHoleExterior) (p : S.M) : BReg S :=
  open Classical in
  if hp : p ∈ regularExterior S then
    ⟨qInt S (sliceProj S p), ⟨sliceProj S p, sliceProj_mem_sliceIntReg S hp, rfl⟩⟩
  else
    ⟨(isConnected_BRegSet S).nonempty.some, (isConnected_BRegSet S).nonempty.some_mem⟩

theorem projReg_eq_of_mem {S : SmoothVacuumBlackHoleExterior} {p : S.M}
    (hp : p ∈ regularExterior S) :
    (projReg S p).1 = qInt S (sliceProj S p) := by
  classical
  unfold projReg
  simp only [hp, ↓reduceDIte]

theorem projReg_surj (S : SmoothVacuumBlackHoleExterior) (b : BReg S) :
    ∃ p ∈ regularExterior S, projReg S p = b := by
  obtain ⟨q, hq, hqb⟩ := b.2
  refine ⟨S.sliceMarking.map q, hq, Subtype.ext ?_⟩
  rw [projReg_eq_of_mem hq, sliceProj_sliceMarking, hqb]

theorem projReg_station (S : SmoothVacuumBlackHoleExterior) (s : ℝ) {p : S.M}
    (hp : p ∈ regularExterior S) : projReg S (S.stationFlow s p) = projReg S p := by
  have hps : S.stationFlow s p ∈ regularExterior S := stationFlow_mem_regularExterior S s hp
  apply Subtype.ext
  rw [projReg_eq_of_mem hps, projReg_eq_of_mem hp, sliceProj_stationFlow S s hp.1]

theorem projReg_axial (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) {p : S.M}
    (hp : p ∈ regularExterior S) : projReg S (S.axialFlow θ₁ θ₂ p) = projReg S p := by
  have hpa : S.axialFlow θ₁ θ₂ p ∈ regularExterior S := axialFlow_mem_regularExterior S θ₁ θ₂ hp
  apply Subtype.ext
  rw [projReg_eq_of_mem hpa, projReg_eq_of_mem hp, sliceProj_axialFlow S θ₁ θ₂ hp.1]
  exact (sliceIntAction S).proj_act θ₁ θ₂ (sliceProj S p)

theorem projReg_fiber_eq (S : SmoothVacuumBlackHoleExterior) {p p' : S.M}
    (hp : p ∈ regularExterior S) (hp' : p' ∈ regularExterior S) :
    projReg S p = projReg S p' ↔
      ∃ s θ₁ θ₂ : ℝ, S.stationFlow s (S.axialFlow θ₁ θ₂ p) = p' := by
  constructor
  · intro heq
    have hq : qInt S (sliceProj S p) = qInt S (sliceProj S p') := by
      have := congrArg Subtype.val heq
      rwa [projReg_eq_of_mem hp, projReg_eq_of_mem hp'] at this
    obtain ⟨θ₁, θ₂, hact⟩ := ((sliceIntAction S).proj_eq_iff _ _).mp hq
    change axialSlice S θ₁ θ₂ (sliceProj S p) = sliceProj S p' at hact
    refine ⟨sliceTime S p' - sliceTime S p, θ₁, θ₂, ?_⟩
    have hsf_p : S.stationFlow (sliceTime S p) (S.sliceMarking.map (sliceProj S p)) = p :=
      sliceFlow_sliceFlowInv S hp.1
    have hsf_p' : S.stationFlow (sliceTime S p') (S.sliceMarking.map (sliceProj S p')) = p' :=
      sliceFlow_sliceFlowInv S hp'.1
    calc S.stationFlow (sliceTime S p' - sliceTime S p) (S.axialFlow θ₁ θ₂ p)
        = S.stationFlow (sliceTime S p' - sliceTime S p)
            (S.axialFlow θ₁ θ₂ (S.stationFlow (sliceTime S p) (S.sliceMarking.map (sliceProj S p)))) := by
          rw [hsf_p]
      _ = S.stationFlow (sliceTime S p' - sliceTime S p)
            (S.stationFlow (sliceTime S p) (S.axialFlow θ₁ θ₂ (S.sliceMarking.map (sliceProj S p)))) := by
          rw [← S.flow_comm]
      _ = S.stationFlow (sliceTime S p') (S.sliceMarking.map (axialSlice S θ₁ θ₂ (sliceProj S p))) := by
          rw [← S.station_add, sub_add_cancel, sliceMarking_axialSlice]
      _ = p' := by rw [hact, hsf_p']
  · rintro ⟨s, θ₁, θ₂, rfl⟩
    rw [projReg_station S s (axialFlow_mem_regularExterior S θ₁ θ₂ hp),
        projReg_axial S θ₁ θ₂ hp]

/-- Smoothness of `projReg S` on `regularExterior S`. -/
theorem projReg_smooth (S : SmoothVacuumBlackHoleExterior) :
    ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, Plane) ∞ (projReg S) (regularExterior S) := by
  intro p₀ hp₀
  refine (ContMDiffAt.contMDiffWithinAt ?_)
  let q₀ : S.SliceInt := sliceProj S p₀
  have hq₀ : q₀ ∈ sliceIntReg S := sliceProj_mem_sliceIntReg S hp₀
  obtain ⟨C⟩ := regularSliceChart_exists S hq₀
  let F4 : Coord4 → S.SliceInt := fun x => axialSlice S (x 0) (x 1) (C.sliceMap (x 2, x 3))
  let Ω4 : Set Coord4 := {x : Coord4 | x 2 ^ 2 + x 3 ^ 2 < C.δ ^ 2}
  have hΩ4_o : IsOpen Ω4 :=
    isOpen_lt (((continuous_apply (2 : Fin 4)).pow 2).add ((continuous_apply (3 : Fin 4)).pow 2))
      continuous_const
  have hF4_sm : ContMDiffOn 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞ F4 Ω4 := by
    have hp23 : ContDiff ℝ ∞ (fun x : Coord4 => (x 2, x 3)) :=
      (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (2 : Fin 4)).prodMk
        (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (3 : Fin 4))
    have hp01 : ContMDiffOn 𝓘(ℝ, Coord4) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
        (fun x : Coord4 => (x 0, x 1)) Ω4 :=
      (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (0 : Fin 4)).contMDiff.contMDiffOn.prodMk
        (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (1 : Fin 4)).contMDiff.contMDiffOn
    have hsm_slice : ContMDiffOn 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞
        (fun x : Coord4 => C.sliceMap (x 2, x 3)) Ω4 :=
      C.sliceMap_smooth.comp hp23.contMDiff.contMDiffOn (fun _ hx => hx)
    exact (axialSlice_smooth S).comp_contMDiffOn (hp01.prodMk hsm_slice)
  have h04_eq : (![0, 0, 0, 0] : Coord4) = 0 := by ext i; fin_cases i <;> rfl
  have hF4_0 : F4 0 = q₀ := by
    change axialSlice S 0 0 (C.sliceMap (0, 0)) = q₀
    rw [C.sliceMap_zero, axialSlice_zero]
  have hF4_bij0 : Function.Bijective (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 0) := by
    rw [← h04_eq]; exact C.F4_diffeo (0, 0) (by simp [sq_pos_of_pos C.δ_pos])
  obtain ⟨η, V, G, hη_pos, hball_Ω, hVo, hF0V, himg, _, hleft, hFG, _, hG_sm, _⟩ :=
    local_diffeo_of_bijective_mfderiv rfl hΩ4_o
      (show (0 : Coord4) ∈ Ω4 by simp [Ω4, sq_pos_of_pos C.δ_pos]) hF4_sm hF4_bij0
  have hq0V : q₀ ∈ V := by rw [← hF4_0]; exact hF0V
  have hsp_at : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord4) ∞ (sliceProj S) p₀ :=
    (sliceProj_smoothOn S).contMDiffAt ((isOpen_exterior S).mem_nhds hp₀.1)
  have hG_at : ContMDiffAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞ G q₀ :=
    hG_sm.contMDiffAt (hVo.mem_nhds hq0V)
  let locP : S.M → Plane := fun p => ((G (sliceProj S p)) 2, (G (sliceProj S p)) 3)
  have hlocP_sm : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Plane) ∞ locP p₀ := by
    have hcomp : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord4) ∞ (G ∘ sliceProj S) p₀ :=
      hG_at.comp p₀ hsp_at
    have hp23 : ContDiff ℝ ∞ (fun x : Coord4 => (x 2, x 3)) :=
      (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (2 : Fin 4)).prodMk
        (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (3 : Fin 4))
    exact hp23.contMDiff.contMDiffAt.comp p₀ hcomp
  have hlocP_0 : locP p₀ = (0, 0) := by
    have hGq0 : G (F4 0) = 0 := hleft 0 (Metric.mem_ball_self hη_pos)
    rw [hF4_0] at hGq0
    simp [locP, q₀, hGq0]
  have hsymm_at : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ C.regChart.symm (locP p₀) := by
    rw [hlocP_0]
    exact contMDiffAt_symm_of_mem_maximalAtlas C.regChart_mem_maximalAtlas
      (show ((0, 0) : Plane) ∈ C.regChart.target by
        change (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 < C.δ ^ 2; simp [sq_pos_of_pos C.δ_pos])
  have hcomp_sm : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Plane) ∞ (C.regChart.symm ∘ locP) p₀ :=
    hsymm_at.comp p₀ hlocP_sm
  have hnhds : {p : S.M | p ∈ regularExterior S ∧ sliceProj S p ∈ V} ∈ 𝓝 p₀ :=
    Filter.inter_mem ((isOpen_regularExterior S).mem_nhds hp₀)
      (hsp_at.continuousAt.preimage_mem_nhds (hVo.mem_nhds hq0V))
  refine hcomp_sm.congr_of_eventuallyEq ?_
  filter_upwards [hnhds] with p ⟨hp_reg, hpV⟩
  have hG_mem : G (sliceProj S p) ∈ Metric.ball (0 : Coord4) η := by
    rw [← himg] at hpV; obtain ⟨z, hz, hzw⟩ := hpV; rw [← hzw, hleft z hz]; exact hz
  have hGp_Ω : G (sliceProj S p) ∈ Ω4 := hball_Ω hG_mem
  have hFeq : F4 (G (sliceProj S p)) = sliceProj S p := hFG _ hpV
  apply Subtype.ext
  rw [projReg_eq_of_mem hp_reg, Function.comp_apply,
    C.regChart_symm_val (show (locP p).1 ^ 2 + (locP p).2 ^ 2 < C.δ ^ 2 from hGp_Ω)]
  conv_lhs => rw [← hFeq]
  exact (sliceIntAction S).proj_act _ _ _

/-- Quotient Killing Gram matrix `gramOnB S : BReg S → Mat`. -/
def gramOnB (S : SmoothVacuumBlackHoleExterior) (b : BReg S) : Mat :=
  S.killingGram (projReg_surj S b).choose

theorem gramOnB_eq (S : SmoothVacuumBlackHoleExterior) {p : S.M} (hp : p ∈ regularExterior S) :
    gramOnB S (projReg S p) = S.killingGram p := by
  let p' := (projReg_surj S (projReg S p)).choose
  have hp'_reg : p' ∈ regularExterior S := (projReg_surj S (projReg S p)).choose_spec.1
  have hp'_eq : projReg S p' = projReg S p := (projReg_surj S (projReg S p)).choose_spec.2
  obtain ⟨s, θ₁, θ₂, hflow⟩ := (projReg_fiber_eq S hp hp'_reg).mp hp'_eq.symm
  change S.killingGram p' = S.killingGram p
  rw [← hflow]
  exact killingGram_station_axial S s θ₁ θ₂ p

/-- Any open Euclidean disk `{w : Plane | w.1² + w.2² < r²}` (`r > 0`) is convex, hence simply connected. -/
theorem simplyConnectedSpace_planeDisk {r : ℝ} (hr : 0 < r) :
    SimplyConnectedSpace {w : Plane | w.1 ^ 2 + w.2 ^ 2 < r ^ 2} := by
  have hconv : Convex ℝ {w : Plane | w.1 ^ 2 + w.2 ^ 2 < r ^ 2} := by
    intro x hx y hy a b ha hb hab
    change (a * x.1 + b * y.1) ^ 2 + (a * x.2 + b * y.2) ^ 2 < r ^ 2
    have hid : a * (x.1 ^ 2 + x.2 ^ 2) + b * (y.1 ^ 2 + y.2 ^ 2) -
        ((a * x.1 + b * y.1) ^ 2 + (a * x.2 + b * y.2) ^ 2) =
        a * b * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) := by
      have ha1 : a = 1 - b := by linarith
      rw [ha1]; ring
    have hnn : 0 ≤ a * b * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) := by positivity
    have hstrict : a * (x.1 ^ 2 + x.2 ^ 2) + b * (y.1 ^ 2 + y.2 ^ 2) < r ^ 2 := by
      rcases ha.eq_or_lt with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        rw [hb1]; simpa using hy
      · rcases hb.eq_or_lt with rfl | hb_pos
        · have ha1 : a = 1 := by linarith
          rw [ha1]; simpa using hx
        · have h1 : a * (x.1 ^ 2 + x.2 ^ 2) < a * r ^ 2 := mul_lt_mul_of_pos_left hx ha_pos
          have h2 : b * (y.1 ^ 2 + y.2 ^ 2) < b * r ^ 2 := mul_lt_mul_of_pos_left hy hb_pos
          nlinarith
    linarith
  have hne : ({w : Plane | w.1 ^ 2 + w.2 ^ 2 < r ^ 2}).Nonempty :=
    ⟨(0, 0), by simp [sq_pos_of_pos hr]⟩
  have : ContractibleSpace {w : Plane | w.1 ^ 2 + w.2 ^ 2 < r ^ 2} := hconv.contractibleSpace hne
  exact SimplyConnectedSpace.ofContractible _

/-- Local circular block-diagonal chart atlas covering every point `b : BReg S`. -/
theorem localCircularAtlas (S : SmoothVacuumBlackHoleExterior) (b : BReg S) :
    ∃ c : LocalCircularChart S (BReg S) (projReg S), b ∈ c.chart.source := by
  obtain ⟨q₀, hq₀, hqb⟩ := b.2
  obtain ⟨C⟩ := regularSliceChart_exists S hq₀
  let U : Set Plane := C.regChart.target
  have hU_open : IsOpen U := C.regChart.open_target
  have hU_conn : IsConnected U := isConnected_planeDisk C.δ_pos
  have hU_sc : SimplyConnectedSpace U := simplyConnectedSpace_planeDisk C.δ_pos
  let σ : Plane → S.M := fun w => S.sliceMarking.map (C.sliceMap w)
  have hσ_sm : ContMDiffOn 𝓘(ℝ, Plane) IC₅ ∞ σ U :=
    S.sliceMarking.embedded.contMDiff.comp_contMDiffOn C.sliceMap_smooth
  have hσ_reg : ∀ w ∈ U, σ w ∈ regularExterior S := fun w hw => C.sliceMap_regular w hw
  -- Prove `mfderiv (circularChartMap S σ) (planeToSlot w)` is bijective via `sliceFlow S ∘ g_lift`!
  let F4 : Coord4 → S.SliceInt := fun x => axialSlice S (x 0) (x 1) (C.sliceMap (x 2, x 3))
  let Ω4 : Set Coord4 := {x : Coord4 | x 2 ^ 2 + x 3 ^ 2 < C.δ ^ 2}
  have hΩ4_o : IsOpen Ω4 :=
    isOpen_lt (((continuous_apply (2 : Fin 4)).pow 2).add ((continuous_apply (3 : Fin 4)).pow 2))
      continuous_const
  have hF4_sm : ContMDiffOn 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞ F4 Ω4 := by
    have hp23 : ContDiff ℝ ∞ (fun x : Coord4 => (x 2, x 3)) :=
      (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (2 : Fin 4)).prodMk
        (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (3 : Fin 4))
    have hp01 : ContMDiffOn 𝓘(ℝ, Coord4) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
        (fun x : Coord4 => (x 0, x 1)) Ω4 :=
      (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (0 : Fin 4)).contMDiff.contMDiffOn.prodMk
        (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (1 : Fin 4)).contMDiff.contMDiffOn
    have hsm_slice : ContMDiffOn 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞
        (fun x : Coord4 => C.sliceMap (x 2, x 3)) Ω4 :=
      C.sliceMap_smooth.comp hp23.contMDiff.contMDiffOn (fun _ hx => hx)
    exact (axialSlice_smooth S).comp_contMDiffOn (hp01.prodMk hsm_slice)
  let p0 : (Slot → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (Sum.inr 0 : Slot)
  let p4 : (Slot → ℝ) →L[ℝ] Coord4 :=
    ({ toFun := fun v => ![v (.inr 1), v (.inr 2), v (.inl 0), v (.inl 1)]
       map_add' := fun a b => by ext i; fin_cases i <;> simp
       map_smul' := fun c a => by ext i; fin_cases i <;> simp } :
      (Slot → ℝ) →ₗ[ℝ] Coord4).toContinuousLinearMap
  let glift : (Slot → ℝ) → ℝ × S.SliceInt := fun v => (p0 v, F4 (p4 v))
  have hcirc_eq : circularChartMap S σ = sliceFlow S ∘ glift := by
    funext v
    simp only [Function.comp_apply, circularChartMap, sliceFlow, glift, p0, p4, F4, σ,
      ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    rw [sliceMarking_axialSlice]
  have hσ_bij : ∀ w ∈ U,
      Function.Bijective (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (circularChartMap S σ) (planeToSlot w)) := by
    intro w hw
    have hp4_w : p4 (planeToSlot w) = ![0, 0, w.1, w.2] := by
      ext i; fin_cases i <;> rfl
    have hF4_md : MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 (p4 (planeToSlot w)) := by
      have hw' : w.1 ^ 2 + w.2 ^ 2 < C.δ ^ 2 := by
        dsimp only [U] at hw; rw [C.regChart_target] at hw; exact hw
      rw [hp4_w]
      exact (hF4_sm.contMDiffAt (hΩ4_o.mem_nhds (by simpa [Ω4] using hw'))).mdifferentiableAt (by simp)
    have hF4p4_md : MDifferentiableAt 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord4) (F4 ∘ p4) (planeToSlot w) :=
      hF4_md.comp (planeToSlot w) p4.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
    have hp0_md : MDifferentiableAt 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, ℝ) p0 (planeToSlot w) :=
      p0.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
    have hglift_md : MDifferentiableAt 𝓘(ℝ, Slot → ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) glift (planeToSlot w) :=
      hp0_md.prodMk hF4p4_md
    have hsf_md : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) IC₅ (sliceFlow S) (glift (planeToSlot w)) :=
      (sliceFlow_smooth S).mdifferentiable (by simp) _
    rw [hcirc_eq, mfderiv_comp (planeToSlot w) hsf_md hglift_md]
    have hbij_glift : Function.Bijective
        (mfderiv 𝓘(ℝ, Slot → ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) glift (planeToSlot w)) := by
      have hprod_eq := mfderiv_prodMk hp0_md hF4p4_md
      have hcomp2 := mfderiv_comp (planeToSlot w) hF4_md p4.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
      have hp0_eq : mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, ℝ) p0 (planeToSlot w) = p0 :=
        p0.hasFDerivAt.hasMFDerivAt.mfderiv
      have hp4_eq : mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord4) p4 (planeToSlot w) = p4 :=
        p4.hasFDerivAt.hasMFDerivAt.mfderiv
      have hbij_F4 : Function.Bijective (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 (p4 (planeToSlot w))) := by
        have haux : ∀ {y : Coord4} (_ : y = ![0, 0, w.1, w.2]),
            Function.Bijective (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 ![0, 0, w.1, w.2]) →
            Function.Bijective (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 y) := by rintro _ rfl h; exact h
        have hw' : w.1 ^ 2 + w.2 ^ 2 < C.δ ^ 2 := by simpa [U, C.regChart_target] using hw
        exact haux hp4_w (C.F4_diffeo w hw')
      have hglift_eq : glift = fun x : Slot → ℝ => (p0 x, (F4 ∘ p4) x) := rfl
      have hinj : Function.Injective
          (mfderiv 𝓘(ℝ, Slot → ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) glift (planeToSlot w)) := by
        intro u v huv
        rw [hglift_eq, hprod_eq] at huv
        change (mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, ℝ) p0 (planeToSlot w) u,
            mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord4) (F4 ∘ p4) (planeToSlot w) u) =
          (mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, ℝ) p0 (planeToSlot w) v,
            mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord4) (F4 ∘ p4) (planeToSlot w) v) at huv
        have h1 : (u : Slot → ℝ) (.inr 0) = (v : Slot → ℝ) (.inr 0) := by
          have hfst := congrArg Prod.fst huv
          dsimp only at hfst
          rw [hp0_eq] at hfst; exact hfst
        have h2 : p4 (u : Slot → ℝ) = p4 (v : Slot → ℝ) := by
          have hsnd := congrArg Prod.snd huv
          dsimp only at hsnd
          rw [hcomp2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hp4_eq] at hsnd
          exact hbij_F4.1 hsnd
        exact funext fun s => by
          rcases s with a | b
          · fin_cases a
            · exact congrFun h2 2
            · exact congrFun h2 3
          · fin_cases b
            · exact h1
            · exact congrFun h2 0
            · exact congrFun h2 1
      have hdim : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Slot → ℝ) (planeToSlot w)) =
          Module.finrank ℝ (TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) (glift (planeToSlot w))) := by
        change Module.finrank ℝ (Slot → ℝ) = Module.finrank ℝ (ℝ × (Fin 4 → ℝ))
        simp [Module.finrank_prod]
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩
    exact (mfderiv_sliceFlow_bijective S (glift (planeToSlot w))).comp hbij_glift
  obtain ⟨Φ, q, _, hsec_sm, hsec_reg, hq_sm, hq_pd, hpull, hloc_dif⟩ :=
    local_circular_splitting S hU_open hU_sc hσ_sm hσ_reg hσ_bij
  let sec : Plane → S.M := fun z =>
    S.stationFlow (Φ z 0) (S.axialFlow (Φ z 1) (Φ z 2) (σ z))
  refine ⟨{
    chart := C.regChart
    chart_mem := C.regChart_mem_maximalAtlas
    chart_connected := hU_conn
    sec := sec
    sec_smooth := hsec_sm
    sec_mem := hsec_reg
    proj_sec := fun z hz => by
      have hσz : σ z ∈ regularExterior S := hσ_reg z hz
      dsimp only [sec]
      rw [projReg_station S (Φ z 0) (axialFlow_mem_regularExterior S (Φ z 1) (Φ z 2) hσz),
          projReg_axial S (Φ z 1) (Φ z 2) hσz]
      apply Subtype.ext
      rw [projReg_eq_of_mem hσz, sliceProj_sliceMarking, C.regChart_symm_val hz]
    q := q
    q_smooth := hq_sm
    q_pos := hq_pd
    metric_pullback := hpull
    local_diffeo := hloc_dif }, ?_⟩
  change b.1 ∈ C.quotTube
  rw [← hqb]
  exact C.center_mem_quotTube

/-- **Global monopole map on the full orbit space `BAll S`:**
given any regular slice point `q₀ ∈ sliceIntReg S` and chart `C₀ : RegularSliceChart S q₀`,
produces a radius `r_k ∈ (0, C₀.δ / 2)` and a map `Φ : BAll S → ℂ` that is continuous
on `{inclIntToAll S (qInt S q₀)}ᶜ`, has unit norm everywhere off `inclIntToAll S (qInt S q₀)`,
is identically `1` outside `inclIntToAll S '' BRegSet S` (in particular on the entire
axis and horizon boundary), and agrees with `w ↦ planeToC w / ‖planeToC w‖` on
`0 < ‖planeToC w‖ ≤ r_k`. -/
theorem exists_global_monopole_BAll {S : SmoothVacuumBlackHoleExterior}
    {q₀ : S.SliceInt} (C₀ : RegularSliceChart S q₀) :
    ∃ (Φ : BAll S → ℂ) (r_k : ℝ),
      0 < r_k ∧ r_k < C₀.δ / 2 ∧
      ContinuousOn Φ ({inclIntToAll S (qInt S q₀)}ᶜ) ∧
      (∀ x : BAll S, x ≠ inclIntToAll S (qInt S q₀) → ‖Φ x‖ = 1) ∧
      (∀ w : Plane, w ≠ (0, 0) → ‖planeToC w‖ ≤ r_k →
        Φ (inclIntToAll S (qInt S (C₀.sliceMap w))) = planeToC w / (‖planeToC w‖ : ℂ)) ∧
      (∀ x : BAll S, x ∉ inclIntToAll S '' BRegSet S → Φ x = 1) := by
  classical
  have hm1 : C₀.m = 1 := regularSliceChart_m_eq_one C₀
  obtain ⟨_, E, Φ_int, r_k, K_E, hrk_pos, hrk_lt, hKE_comp, hKE_sub,
    hΦ_cont, hΦ_norm, hΦ_near, hΦ_out⟩ := regularSliceChart_exists_monopole_BInt C₀
  let Φ : BAll S → ℂ := fun y =>
    if h : ∃ x : BInt S, inclIntToAll S x = y then Φ_int h.choose else 1
  have hΦ_int : ∀ x : BInt S, Φ (inclIntToAll S x) = Φ_int x := fun x => by
    have hex : ∃ x' : BInt S, inclIntToAll S x' = inclIntToAll S x := ⟨x, rfl⟩
    simp only [Φ, hex, ↓reduceDIte]
    exact congrArg Φ_int ((inclIntToAll_isOpenEmbedding S).injective hex.choose_spec)
  let Z : Set (BAll S) :=
    (inclIntToAll S '' K_E) ∪ (E.mapAll '' {u : Plane | -1 ≤ u.1 ∧ |u.2| ≤ 1})
  have hZ_closed : IsClosed Z := by
    refine (hKE_comp.image (inclIntToAll_isOpenEmbedding S).continuous).isClosed.union ?_
    exact E.isClosed_image_all {u : Plane | -1 ≤ u.1 ∧ |u.2| ≤ 1}
      ((isClosed_le continuous_const continuous_fst).inter
        (isClosed_le continuous_snd.abs continuous_const))
      (fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  have hZ_sub : Z ⊆ inclIntToAll S '' BRegSet S := by
    rintro y (⟨x, hx, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact ⟨x, hKE_sub hx, rfl⟩
    · refine ⟨E.mapInt u, ⟨E.slicePt u, E.slicePt_reg u (by linarith [hu.1]) (by linarith [hu.2]), rfl⟩, rfl⟩
  have hΦ_out_Z : ∀ y : BAll S, y ∉ Z → Φ y = 1 := fun y hy => by
    by_cases h : ∃ x : BInt S, inclIntToAll S x = y
    · rcases h with ⟨x, rfl⟩
      rw [hΦ_int x]
      apply hΦ_out x
      rintro (hxK | ⟨u, hu, hxu⟩)
      · exact hy (Or.inl ⟨x, hxK, rfl⟩)
      · exact hy (Or.inr ⟨u, hu, congrArg (inclIntToAll S) hxu⟩)
    · simp [Φ, h]
  refine ⟨Φ, r_k, hrk_pos, hrk_lt, ?_, ?_, ?_, fun y hy => hΦ_out_Z y (fun h => hy (hZ_sub h))⟩
  · intro y hy
    by_cases h : ∃ x : BInt S, inclIntToAll S x = y
    · rcases h with ⟨x, rfl⟩
      have hx_ne : x ≠ qInt S q₀ := fun h0 => hy (by rw [h0]; exact Set.mem_singleton _)
      have hca_int : ContinuousAt Φ_int x :=
        hΦ_cont.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds hx_ne)
      have hca : ContinuousAt Φ (inclIntToAll S x) := by
        rw [ContinuousAt, ← (inclIntToAll_isOpenEmbedding S).map_nhds_eq x, Filter.tendsto_map'_iff]
        simpa [Function.comp_def, hΦ_int] using hca_int.tendsto
      exact hca.continuousWithinAt
    · have hyZ : y ∉ Z := fun hyZ => by
        rcases hZ_sub hyZ with ⟨x, _, rfl⟩
        exact h ⟨x, rfl⟩
      refine ((continuousAt_const (y := (1 : ℂ))).congr ?_).continuousWithinAt
      filter_upwards [hZ_closed.isOpen_compl.mem_nhds hyZ] with z hz
      exact (hΦ_out_Z z hz).symm
  · intro y hy
    by_cases h : ∃ x : BInt S, inclIntToAll S x = y
    · rcases h with ⟨x, rfl⟩
      rw [hΦ_int x]
      exact hΦ_norm x (fun h0 => hy (by rw [h0]))
    · simp [Φ, h]
  · intro w hw_ne hw_le
    rw [hΦ_int, hΦ_near w hw_ne hw_le, hm1, pow_one]

end SmoothOrbitManifold

end

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold
