/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RationalLattice
public import TruthMines.Core.NumberTheory.Arith.Thesis.Global
public import TruthMines.Core.NumberTheory.Automorphic.AdelicGroup.Measure
import TruthMines.Core.NumberTheory.Arith.Place.Infinity

/-!
# Determinant norm one and the split archimedean center

The determinant norm is the product-formula norm, not the determinant
as an adele. Rational matrices belong to its kernel in every rank.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open NumberField Matrix Topology
open TruthMines.Core.NumberTheory.Arith

namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K]

/-- The adelic determinant modulus, with the product-formula normalization. -/
def determinantModulus (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    AdelicGL n K →* ℝ :=
  Idele.moduleCharacter.comp (Idele.unitsEquiv.symm.toMonoidHom.comp GeneralLinearGroup.det)

theorem determinantModulus_pos {n : ℕ} (g : AdelicGL n K) : 0 < determinantModulus n K g :=
  Idele.moduleCharacter_pos _

@[fun_prop] theorem continuous_determinantModulus (n : ℕ) :
    Continuous (determinantModulus n K) :=
  Idele.continuous_moduleCharacter.comp
    (Idele.continuous_unitsEquiv_symm.comp GeneralLinearGroup.continuous_det)

@[simp] theorem determinantModulus_rational (n : ℕ)
    (γ : GeneralLinearGroup (Fin n) K) : determinantModulus n K (rationalGL n K γ) = 1 := by
  change Idele.moduleCharacter (Idele.unitsEquiv.symm (GeneralLinearGroup.det _)) = 1
  rw [rationalGL, GeneralLinearGroup.map_det]
  exact Idele.moduleCharacter_diag _

/-- The actual norm-one adelic matrix group, not the special linear group. -/
def normOneGL (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    Subgroup (AdelicGL n K) := (determinantModulus n K).ker

theorem isClosed_normOneGL (n : ℕ) : IsClosed (normOneGL n K : Set (AdelicGL n K)) :=
  isClosed_singleton.preimage (continuous_determinantModulus n)

/-- The rational diagonal lifts canonically to the norm-one adelic group. -/
def rationalNormOneGL (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    GeneralLinearGroup (Fin n) K →* normOneGL n K :=
  (rationalGL n K).codRestrict _ (determinantModulus_rational n)

@[simp] theorem determinantModulus_scalar (n : ℕ) (t : Idele K) :
    determinantModulus n K (GeneralLinearGroup.scalar (Fin n) (Idele.unitsEquiv t)) =
      (Idele.moduleCharacter t) ^ n := by simp [determinantModulus]

/-- A central archimedean dilation by a real additive parameter. -/
def archDilation (n : ℕ) (w : InfinitePlace K) (u : ℝ) : AdelicGL n K :=
  GeneralLinearGroup.scalar (Fin n) (Idele.unitsEquiv (Idele.single (.inf w)
    (Units.map (algebraMap ℝ (Place.inf w).Completion).toMonoidHom
      (Units.mk0 (Real.exp u) (Real.exp_ne_zero u)))))

theorem archDilation_central (n : ℕ) (w : InfinitePlace K) (u : ℝ) (g : AdelicGL n K) :
    archDilation n w u * g = g * archDilation n w u :=
  GeneralLinearGroup.scalar_commute _ _

theorem determinantModulus_archDilation (n : ℕ) (w : InfinitePlace K) (u : ℝ) :
    determinantModulus n K (archDilation n w u) = Real.exp (u * w.mult * n) := by
  simp only [archDilation, determinantModulus_scalar, Idele.moduleCharacter_single,
    Place.moduleCharacter_def, Units.coe_map, Units.val_mk0,
    Place.deg_inf]
  change (‖algebraMap ℝ (Place.inf w).Completion (Real.exp u)‖ ^ w.mult) ^ n = _
  rw [norm_algebraMap', Real.norm_eq_abs, abs_of_pos (Real.exp_pos u),
    ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  congr 1
  ring

@[simp] theorem archDilation_zero (n : ℕ) (w : InfinitePlace K) :
    archDilation n w 0 = 1 := by simp [archDilation]

theorem archDilation_add (n : ℕ) (w : InfinitePlace K) (s t : ℝ) :
    archDilation n w (s + t) = archDilation n w s * archDilation n w t := by
  have hu : Units.mk0 (Real.exp (s + t)) (Real.exp_ne_zero _) =
      Units.mk0 (Real.exp s) (Real.exp_ne_zero _) * Units.mk0 (Real.exp t) (Real.exp_ne_zero _) :=
    Units.ext (Real.exp_add s t)
  simp only [archDilation, hu, map_mul]

/-- A choice of archimedean place identifies the split real central direction
with additive real logarithmic modulus. -/
def splitCenter (n : ℕ) (w : InfinitePlace K) (s : ℝ) : AdelicGL n K :=
  archDilation n w (s / (w.mult * n))

@[simp] theorem determinantModulus_splitCenter {n : ℕ} (hn : 0 < n) (w : InfinitePlace K)
    (s : ℝ) : determinantModulus n K (splitCenter n w s) = Real.exp s := by
  rw [splitCenter, determinantModulus_archDilation]
  congr 1
  have hw : 0 < (w.mult : ℝ) := by exact_mod_cast w.mult_pos
  have hr : 0 < (n : ℝ) := by exact_mod_cast hn
  field_simp

theorem splitCenter_add (n : ℕ) (w : InfinitePlace K) (s t : ℝ) :
    splitCenter n w (s+t) = splitCenter n w s * splitCenter n w t := by
  simp [splitCenter, add_div, archDilation_add]

/-- The norm-one component of the central product decomposition. -/
def normOnePart {n : ℕ} (hn : 0 < n) (w : InfinitePlace K) (g : AdelicGL n K) :
    normOneGL n K := ⟨g * (splitCenter n w (Real.log (determinantModulus n K g)))⁻¹, by
  change determinantModulus n K _ = 1
  rw [map_mul]
  have e := determinantModulus_splitCenter hn w (Real.log (determinantModulus n K g))
  rw [Real.exp_log (determinantModulus_pos _)] at e
  calc
    _ = determinantModulus n K (splitCenter n w (Real.log (determinantModulus n K g))) *
      determinantModulus n K (splitCenter n w (Real.log (determinantModulus n K g)))⁻¹ :=
      congrArg (· * _) e.symm
    _ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]⟩

private theorem continuous_scalar_units {R : Type*} [CommRing R] [TopologicalSpace R]
    (n : ℕ) : Continuous (GeneralLinearGroup.scalar (Fin n) (R := R)) := by
  apply Units.continuous_iff.2
  constructor
  · apply continuous_matrix
    intro i j
    by_cases h : i = j
    · subst j
      simpa [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply] using
        (Units.continuous_val : Continuous ((↑) : Rˣ → R))
    · simpa [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, h] using
        (continuous_const : Continuous (fun _ : Rˣ => (0 : R)))
  · apply continuous_matrix
    intro i j
    by_cases h : i = j
    · subst j
      simpa [← map_inv, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply] using
        (Units.continuous_coe_inv : Continuous (fun x : Rˣ => (↑x⁻¹ : R)))
    · simpa [← map_inv, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, h] using
        (continuous_const : Continuous (fun _ : Rˣ => (0 : R)))

theorem continuous_archDilation (n : ℕ) (w : InfinitePlace K) : Continuous (archDilation n w) := by
  apply (continuous_scalar_units n).comp
  apply Idele.continuous_unitsEquiv.comp
  apply (Idele.continuous_single _).comp
  apply Units.continuous_iff.2
  constructor
  · exact (continuous_algebraMap ℝ _).comp Real.continuous_exp
  · change Continuous fun u : ℝ => algebraMap ℝ (Place.inf w).Completion (Real.exp u)⁻¹
    simpa only [Function.comp_apply, Real.exp_neg, Function.comp_def] using
      (continuous_algebraMap ℝ (Place.inf w).Completion).comp (Real.continuous_exp.comp continuous_neg)

theorem continuous_splitCenter (n : ℕ) (w : InfinitePlace K) : Continuous (splitCenter n w) :=
  (continuous_archDilation n w).comp (continuous_id.div_const _)

/-- The central product decomposition of the full adelic matrix group. No
finite-volume or cuspidality claim is implicit in this homeomorphism. -/
def normOneCenterHomeomorph {n : ℕ} (hn : 0 < n) (w : InfinitePlace K) :
    AdelicGL n K ≃ₜ (normOneGL n K × ℝ) where
  toFun g := (normOnePart hn w g, Real.log (determinantModulus n K g))
  invFun p := p.1.val * splitCenter n w p.2
  left_inv g := by simp [normOnePart]
  right_inv p := by
    rcases p with ⟨g,s⟩
    have h : determinantModulus n K (g.val * splitCenter n w s) = Real.exp s := by
      rw [map_mul, show determinantModulus n K g.val = 1 from g.property,
        determinantModulus_splitCenter hn, one_mul]
    apply Prod.ext
    · apply Subtype.ext
      change g.val * splitCenter n w s * (splitCenter n w
        (Real.log (determinantModulus n K _)))⁻¹ = _
      rw [h, Real.log_exp, mul_inv_cancel_right]
    · change Real.log (determinantModulus n K _) = s
      rw [h, Real.log_exp]
  continuous_toFun := by
    have hlog := (continuous_determinantModulus (K := K) n).log
      (fun g => (determinantModulus_pos g).ne')
    have hpart : Continuous (normOnePart hn w) :=
      (continuous_id.mul ((continuous_splitCenter n w).comp hlog).inv).subtype_mk _
    exact hpart.prodMk hlog
  continuous_invFun := (continuous_subtype_val.comp continuous_fst).mul
    ((continuous_splitCenter n w).comp continuous_snd)

end TruthMines.Core.NumberTheory.Automorphic.Global
