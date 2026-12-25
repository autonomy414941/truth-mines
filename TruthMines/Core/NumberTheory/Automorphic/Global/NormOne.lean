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

/-- Put the same positive real scalar at every infinite place, and one
at every finite place. This is the usual real split center of the
restriction of scalars; no infinite place is distinguished. -/
def realCenterIdele (u : ℝ) : Idele K :=
  ∏ w : InfinitePlace K, Idele.single (.inf w)
    (Units.map (algebraMap ℝ (Place.inf w).Completion).toMonoidHom
      (Units.mk0 (Real.exp u) (Real.exp_ne_zero u)))

@[simp] theorem realCenterIdele_zero : realCenterIdele (K := K) 0 = 1 := by
  classical
  simp [realCenterIdele]

theorem realCenter_eval_fin (w : FinPlace K) (s : ℝ) :
    realCenterIdele (K:=K) s (.fin w)=1 := by
  unfold realCenterIdele
  change Idele.eval (.fin w) (∏ x : InfinitePlace K, Idele.single (.inf x)
    (Units.map (algebraMap ℝ (Place.inf x).Completion).toMonoidHom
      (Units.mk0 (Real.exp s) (Real.exp_ne_zero s)))) = 1
  rw [map_prod]
  exact Finset.prod_eq_one fun x _=>by simp [Idele.eval,Idele.single]

theorem realCenter_eval_inf (w : InfinitePlace K) (s : ℝ) :
    realCenterIdele (K:=K) s (.inf w) =
      Units.map (algebraMap ℝ (Place.inf w).Completion).toMonoidHom
        (Units.mk0 (Real.exp s) (Real.exp_ne_zero s)) := by
  unfold realCenterIdele
  change Idele.eval (.inf w) (∏ x : InfinitePlace K, Idele.single (.inf x)
    (Units.map (algebraMap ℝ (Place.inf x).Completion).toMonoidHom
      (Units.mk0 (Real.exp s) (Real.exp_ne_zero s)))) = _
  rw [map_prod,Finset.prod_eq_single w]
  · simp [Idele.eval,Idele.single]
  · intro x _ hx; simp [Idele.eval,Idele.single,hx]
  · exact fun h=>(h (Finset.mem_univ w)).elim

theorem realCenterIdele_add (s t : ℝ) :
    realCenterIdele (K := K) (s+t) = realCenterIdele s * realCenterIdele t := by
  classical
  have hu : Units.mk0 (Real.exp (s + t)) (Real.exp_ne_zero _) =
      Units.mk0 (Real.exp s) (Real.exp_ne_zero _) * Units.mk0 (Real.exp t) (Real.exp_ne_zero _) :=
    Units.ext (Real.exp_add s t)
  simp only [realCenterIdele, hu, map_mul, Finset.prod_mul_distrib]

theorem moduleCharacter_realCenterIdele (u : ℝ) :
    Idele.moduleCharacter (realCenterIdele (K := K) u) =
      Real.exp (u * Module.finrank ℚ K) := by
  classical
  simp only [realCenterIdele,map_prod,Idele.moduleCharacter_single,
    Place.moduleCharacter_def,Units.coe_map,Units.val_mk0,Place.deg_inf]
  change (∏ w : InfinitePlace K, ‖algebraMap ℝ (Place.inf w).Completion (Real.exp u)‖ ^ w.mult) = _
  simp_rw [norm_algebraMap', Real.norm_eq_abs, abs_of_pos (Real.exp_pos u), ← Real.exp_nat_mul]
  rw [← Real.exp_sum]
  congr 1
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, mul_comm]

/-- The standard diagonal real split center, parametrized by the logarithm
of its determinant modulus. At every infinite place the same scalar occurs. -/
def splitCenter (n : ℕ) (s : ℝ) : AdelicGL n K :=
  GeneralLinearGroup.scalar (Fin n) (Idele.unitsEquiv
    (realCenterIdele (s / (Module.finrank ℚ K * n))))

theorem splitCenter_central (n : ℕ) (s : ℝ) (g : AdelicGL n K) :
    splitCenter (K := K) n s * g = g * splitCenter (K := K) n s :=
  GeneralLinearGroup.scalar_commute _ _

@[simp] theorem splitCenter_zero (n : ℕ) : splitCenter (K := K) n 0 = 1 := by simp [splitCenter]

@[simp] theorem determinantModulus_splitCenter {n : ℕ} (hn : 0 < n)
    (s : ℝ) : determinantModulus n K (splitCenter (K := K) n s) = Real.exp s := by
  rw [splitCenter,determinantModulus_scalar,moduleCharacter_realCenterIdele, ← Real.exp_nat_mul]
  congr 1
  have hw : 0 < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hr : 0 < (n : ℝ) := by exact_mod_cast hn
  field_simp

theorem splitCenter_add (n : ℕ) (s t : ℝ) :
    splitCenter (K := K) n (s+t) = splitCenter (K := K) n s * splitCenter (K := K) n t := by
  simp [splitCenter, add_div, realCenterIdele_add]

/-- The norm-one component of the central product decomposition. -/
def normOnePart {n : ℕ} (hn : 0 < n) (g : AdelicGL n K) :
    normOneGL n K := ⟨g * (splitCenter (K := K) n (Real.log (determinantModulus n K g)))⁻¹, by
  change determinantModulus n K _ = 1
  rw [map_mul]
  have e := determinantModulus_splitCenter (K := K) hn (Real.log (determinantModulus n K g))
  rw [Real.exp_log (determinantModulus_pos _)] at e
  calc
    _ = determinantModulus n K (splitCenter (K := K) n (Real.log (determinantModulus n K g))) *
      determinantModulus n K (splitCenter (K := K) n (Real.log (determinantModulus n K g)))⁻¹ :=
      congrArg (· * _) e.symm
    _ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]⟩

/-- Continuity of the scalar matrix map, including its inverse coordinate on units. -/
theorem continuous_scalar_units {R : Type*} [CommRing R] [TopologicalSpace R]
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

theorem continuous_realCenterIdele : Continuous (realCenterIdele (K := K)) := by
  classical
  unfold realCenterIdele
  apply continuous_finsetProd
  intro w _
  apply (Idele.continuous_single _).comp
  apply Units.continuous_iff.2
  constructor
  · exact (continuous_algebraMap ℝ _).comp Real.continuous_exp
  · change Continuous fun u : ℝ => algebraMap ℝ (Place.inf w).Completion (Real.exp u)⁻¹
    simpa only [Function.comp_apply, Real.exp_neg, Function.comp_def] using
      (continuous_algebraMap ℝ (Place.inf w).Completion).comp (Real.continuous_exp.comp continuous_neg)

theorem continuous_splitCenter (n : ℕ) : Continuous (splitCenter (K := K) n) :=
  (continuous_scalar_units n).comp (Idele.continuous_unitsEquiv.comp
    (continuous_realCenterIdele.comp (continuous_id.div_const _)))

/-- The central product decomposition of the full adelic matrix group. No
finite-volume or cuspidality claim is implicit in this homeomorphism. -/
def normOneCenterHomeomorph {n : ℕ} (hn : 0 < n) :
    AdelicGL n K ≃ₜ (normOneGL n K × ℝ) where
  toFun g := (normOnePart hn g, Real.log (determinantModulus n K g))
  invFun p := p.1.val * splitCenter (K := K) n p.2
  left_inv g := by simp [normOnePart]
  right_inv p := by
    rcases p with ⟨g,s⟩
    have h : determinantModulus n K (g.val * splitCenter (K := K) n s) = Real.exp s := by
      rw [map_mul, show determinantModulus n K g.val = 1 from g.property,
        determinantModulus_splitCenter hn, one_mul]
    apply Prod.ext
    · apply Subtype.ext
      change g.val * splitCenter (K := K) n s * (splitCenter (K := K) n
        (Real.log (determinantModulus n K _)))⁻¹ = _
      rw [h, Real.log_exp, mul_inv_cancel_right]
    · change Real.log (determinantModulus n K _) = s
      rw [h, Real.log_exp]
  continuous_toFun := by
    have hlog := (continuous_determinantModulus (K := K) n).log
      (fun g => (determinantModulus_pos g).ne')
    have hpart : Continuous (normOnePart (K := K) hn) :=
      (continuous_id.mul ((continuous_splitCenter (K := K) n).comp hlog).inv).subtype_mk _
    exact hpart.prodMk hlog
  continuous_invFun := (continuous_subtype_val.comp continuous_fst).mul
    ((continuous_splitCenter (K := K) n).comp continuous_snd)

variable {n : ℕ}

/-- The norm-one projection is a homomorphism precisely because the chosen
section is central. It splits the whole group, not the determinant-one group. -/
def normOneProjection (hn : 0 < n) : AdelicGL n K →* normOneGL n K where
  toFun := normOnePart hn
  map_one' := by
    apply Subtype.ext
    change (1 : AdelicGL n K) * (splitCenter (K := K) n (Real.log (determinantModulus n K 1)))⁻¹ = 1
    simp
  map_mul' g h := by
    apply Subtype.ext
    change g*h*(splitCenter (K := K) n (Real.log (determinantModulus n K (g*h))))⁻¹ =
      (g * (splitCenter (K := K) n (Real.log (determinantModulus n K g)))⁻¹) *
      (h * (splitCenter (K := K) n (Real.log (determinantModulus n K h)))⁻¹)
    rw [map_mul, Real.log_mul (determinantModulus_pos _).ne' (determinantModulus_pos _).ne',
      splitCenter_add, _root_.mul_inv_rev]
    let x := splitCenter (K := K) n (Real.log (determinantModulus n K g))
    let y := splitCenter (K := K) n (Real.log (determinantModulus n K h))
    have hx (t : AdelicGL n K) : Commute x t := splitCenter_central _ _ t
    change g * h * (y⁻¹ * x⁻¹) = g * x⁻¹ * (h * y⁻¹)
    rw [mul_assoc g, ← mul_assoc h, ← (hx (h*y⁻¹)).inv_left.eq, mul_assoc g]

theorem continuous_normOneProjection (hn : 0 < n) :
    Continuous (normOneProjection (K := K) hn) :=
  continuous_fst.comp (normOneCenterHomeomorph (K := K) hn).continuous

@[simp] theorem normOneProjection_normOne (hn : 0 < n) (x : normOneGL n K) :
    normOneProjection (K := K) hn x.val = x := by
  apply Subtype.ext
  change x.val * (splitCenter (K := K) n (Real.log (determinantModulus n K x.val)))⁻¹ = x.val
  rw [show determinantModulus n K x.val = 1 from x.property]
  simp

@[simp] theorem normOneProjection_splitCenter (hn : 0 < n) (s : ℝ) :
    normOneProjection (K := K) hn (splitCenter (K := K) n s) = 1 := by
  apply Subtype.ext
  change splitCenter (K := K) n s * (splitCenter (K := K) n (Real.log (determinantModulus n K (splitCenter (K := K) n s))))⁻¹ = 1
  rw [determinantModulus_splitCenter hn, Real.log_exp, mul_inv_cancel]

end TruthMines.Core.NumberTheory.Automorphic.Global
