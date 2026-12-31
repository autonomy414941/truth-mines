module

public import TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.PositiveCycleCones.Definitions
import TruthMines.Core.AlgebraicGeometry.Hodge.LeftWedgeCompatibility
import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.DeRhamCup
import TruthMines.Core.AlgebraicGeometry.Hodge.HodgeCovectorWedge
import Mathlib.LinearAlgebra.Determinant

/-!
# Hermitian exterior pairing for positive torus classes

The complex contraction and mixed determinant formula on decomposable
strongly positive (k,k)-classes, with the actual covector wedge and
canonical holomorphic/antiholomorphic contraction operations.
-/

@[expose] public section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.PositiveCycleCones

open Complex Set
open scoped BigOperators Matrix
open TruthMines.Core.AlgebraicGeometry.Hodge
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge.Spectral
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodgeRiemann
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusDolbeaultSymbols

noncomputable section

theorem elementaryPositive11Covector_apply_pair
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] (φ : W →L[ℂ] ℂ) (x y : W) :
    elementaryPositive11Covector φ ![x, y] =
      (Complex.I / 2 : ℂ) *
        (φ x * starRingEnd ℂ (φ y) - φ y * starRingEnd ℂ (φ x)) := by
  simp only [elementaryPositive11Covector, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    TorusLefschetz.leftWedge_pair_unit, Matrix.cons_val_zero, Matrix.cons_val_one,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply]

/-! ### 1. Covector casts, complex linearity of `wedgeCovector`, and `leftWedge` compatibility -/

theorem cohom_cast_add {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (a b : TorusDeRhamCohomology Λ m₁) :
    cast (congrArg (TorusDeRhamCohomology Λ) h) (a + b) =
      cast (congrArg (TorusDeRhamCohomology Λ) h) a +
        cast (congrArg (TorusDeRhamCohomology Λ) h) b := by
  subst h; rfl

theorem cohom_cast_csmul {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (c : ℂ) (a : TorusDeRhamCohomology Λ m₁) :
    cast (congrArg (TorusDeRhamCohomology Λ) h) (c • a) =
      c • cast (congrArg (TorusDeRhamCohomology Λ) h) a := by
  subst h; rfl

theorem cohom_symm_cast {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {m₁ m₂ : ℕ} (h : m₁ = m₂) (α : TorusDeRhamCohomology Λ m₁) :
    (torusDeRhamEquiv Λ m₂).symm (cast (congrArg (TorusDeRhamCohomology Λ) h) α) =
      cast (congrArg (fun n => W [⋀^Fin n]→L[ℝ] ℂ) h) ((torusDeRhamEquiv Λ m₁).symm α) := by
  subst h; rfl

/-! ### 2. Koszul derivations and the Master Determinant Formula -/

section KoszulAndDeterminant

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
  [IsScalarTower ℝ ℂ W]

omit [IsScalarTower ℝ ℂ W] in
theorem holoInterior_cast {m₁ m₂ : ℕ} (h : m₁ = m₂) (z : W)
    (a : W [⋀^Fin (m₁ + 1)]→L[ℝ] ℂ) :
    holomorphicInterior z (cast (congrArg (fun n => W [⋀^Fin n]→L[ℝ] ℂ) (congrArg (· + 1) h)) a) =
      cast (congrArg (fun n => W [⋀^Fin n]→L[ℝ] ℂ) h) (holomorphicInterior z a) := by
  subst h; rfl

omit [IsScalarTower ℝ ℂ W] in
theorem antiInterior_add {n : ℕ} (z : W) (a b : W [⋀^Fin (n + 1)]→L[ℝ] ℂ) :
    antiInterior z (a + b) = antiInterior z a + antiInterior z b := by
  ext v
  simp only [antiInterior, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply, smul_eq_mul]
  ring

omit [IsScalarTower ℝ ℂ W] in
theorem antiInterior_csmul {n : ℕ} (z : W) (c : ℂ) (a : W [⋀^Fin (n + 1)]→L[ℝ] ℂ) :
    antiInterior z (c • a) = c • antiInterior z a := by
  ext v
  simp only [antiInterior, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply, smul_eq_mul]
  ring

omit [IsScalarTower ℝ ℂ W] in
theorem antiInterior_zero {n : ℕ} (z : W) :
    antiInterior z (0 : W [⋀^Fin (n + 1)]→L[ℝ] ℂ) = 0 := by
  ext v; simp [antiInterior]

omit [IsScalarTower ℝ ℂ W] in
theorem antiInterior_cast {m₁ m₂ : ℕ} (h : m₁ = m₂) (z : W)
    (a : W [⋀^Fin (m₁ + 1)]→L[ℝ] ℂ) :
    antiInterior z (cast (congrArg (fun n => W [⋀^Fin n]→L[ℝ] ℂ) (congrArg (· + 1) h)) a) =
      cast (congrArg (fun n => W [⋀^Fin n]→L[ℝ] ℂ) h) (antiInterior z a) := by
  subst h; rfl

private theorem pairContraction_add {n : ℕ} (x y : W) (a b : W [⋀^Fin (n + 2)]→L[ℝ] ℂ) :
    pairContraction x y (a + b) = pairContraction x y a + pairContraction x y b := by
  simp only [pairContraction, holomorphicInterior_add_form, antiInterior_add, smul_add]

private theorem pairContraction_csmul {n : ℕ} (x y : W) (c : ℂ) (a : W [⋀^Fin (n + 2)]→L[ℝ] ℂ) :
    pairContraction x y (c • a) = c • pairContraction x y a := by
  rw [pairContraction, holomorphicInterior_smul_form, antiInterior_csmul, smul_comm (-2 * Complex.I) c]
  rfl

theorem iterPairContraction_add :
    ∀ (k : ℕ) (x y : Fin k → W) (a b : W [⋀^Fin (2 * k)]→L[ℝ] ℂ),
      iterPairContraction k x y (a + b) =
        iterPairContraction k x y a + iterPairContraction k x y b
  | 0, _, _, a, b => rfl
  | k + 1, x, y, a, b => by
      simp only [iterPairContraction]
      rw [covector_cast_add (by omega : 2 * (k + 1) = 2 * k + 2), pairContraction_add]
      exact iterPairContraction_add k (x ∘ Fin.succ) (y ∘ Fin.succ) _ _

theorem iterPairContraction_csmul :
    ∀ (k : ℕ) (x y : Fin k → W) (c : ℂ) (a : W [⋀^Fin (2 * k)]→L[ℝ] ℂ),
      iterPairContraction k x y (c • a) = c * iterPairContraction k x y a
  | 0, _, _, c, a => rfl
  | k + 1, x, y, c, a => by
      simp only [iterPairContraction]
      rw [covector_cast_csmul (by omega : 2 * (k + 1) = 2 * k + 2), pairContraction_csmul]
      exact iterPairContraction_csmul k (x ∘ Fin.succ) (y ∘ Fin.succ) c _

theorem iterPairContraction_zero (k : ℕ) (x y : Fin k → W) :
    iterPairContraction k x y (0 : W [⋀^Fin (2 * k)]→L[ℝ] ℂ) = 0 := by
  have h := iterPairContraction_add k x y (0 : W [⋀^Fin (2 * k)]→L[ℝ] ℂ) 0
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem iterPairContraction_sum {ι : Type*} (k : ℕ) (x y : Fin k → W)
    (s : Finset ι) (f : ι → W [⋀^Fin (2 * k)]→L[ℝ] ℂ) :
    iterPairContraction k x y (∑ i ∈ s, f i) = ∑ i ∈ s, iterPairContraction k x y (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [iterPairContraction_zero]
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, iterPairContraction_add, ih, Finset.sum_insert hi]

omit [IsScalarTower ℝ ℂ W] in
private theorem holomorphicInterior_leftWedge_anti_eq_neg {n : ℕ} (ξ : W →L[ℝ] ℂ)
    (hξ : ∀ z, ξ (Complex.I • z) = -Complex.I * ξ z)
    (a : W [⋀^Fin (n + 1)]→L[ℝ] ℂ) (z : W) :
    holomorphicInterior z (leftWedge ξ a) = - leftWedge ξ (holomorphicInterior z a) :=
  eq_neg_of_add_eq_zero_left (holomorphicInterior_leftWedge_anti ξ hξ a z)

omit [IsScalarTower ℝ ℂ W] in
private theorem holoInterior_leftWedge_anti_zero (ξ : W →L[ℝ] ℂ)
    (hξ : ∀ z, ξ (Complex.I • z) = -Complex.I * ξ z) (a : W [⋀^Fin 0]→L[ℝ] ℂ) (z : W) :
    holomorphicInterior z (leftWedge ξ a) = 0 := by
  ext v
  have hv : v = Fin.elim0 := funext fun i => Fin.elim0 i
  subst hv
  change (holomorphicInterior z (leftWedge ξ a)) Fin.elim0 = 0
  simp only [holomorphicInterior, ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply, leftWedge_apply, smul_eq_mul]
  rw [Fin.sum_univ_one, Fin.sum_univ_one]
  have hr1 : (0 : Fin 1).removeNth (Matrix.vecCons z Fin.elim0) = Fin.elim0 :=
    funext fun i => Fin.elim0 i
  have hr2 : (0 : Fin 1).removeNth (Matrix.vecCons (Complex.I • z) Fin.elim0) = Fin.elim0 :=
    funext fun i => Fin.elim0 i
  simp only [Fin.val_zero, pow_zero, one_smul, Matrix.cons_val_zero, hr1, hr2, hξ]
  ring_nf; rw [Complex.I_sq]; ring

omit [IsScalarTower ℝ ℂ W] in
/-- Koszul rule for `antiInterior` on `leftWedge ξ a` when `ξ` is complex-linear. -/
theorem antiInterior_leftWedge_holo {n : ℕ} (ξ : W →L[ℝ] ℂ)
    (hξ : ∀ z, ξ (Complex.I • z) = Complex.I * ξ z)
    (a : W [⋀^Fin (n + 1)]→L[ℝ] ℂ) (z : W) :
    antiInterior z (leftWedge ξ a) = - leftWedge ξ (antiInterior z a) := by
  have hW : leftWedge ξ (antiInterior z a) =
      (1 / 2 : ℂ) • (leftWedge ξ (a.curryLeft z) +
        Complex.I • leftWedge ξ (a.curryLeft (Complex.I • z))) := by
    rw [← leftWedgeCLM_apply, antiInterior, map_smul, map_add, map_smul,
      leftWedgeCLM_apply, leftWedgeCLM_apply]
  apply eq_neg_of_add_eq_zero_left
  have hhalf : antiInterior z (leftWedge ξ a) + leftWedge ξ (antiInterior z a) =
      (1 / 2 : ℂ) • (((leftWedge ξ a).curryLeft z +
          Complex.I • (leftWedge ξ a).curryLeft (Complex.I • z)) +
        (leftWedge ξ (a.curryLeft z) +
          Complex.I • leftWedge ξ (a.curryLeft (Complex.I • z)))) := by
    rw [antiInterior, hW]
    ext u
    simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    ring
  rw [hhalf]
  have hsum : ((leftWedge ξ a).curryLeft z +
        Complex.I • (leftWedge ξ a).curryLeft (Complex.I • z)) +
      (leftWedge ξ (a.curryLeft z) +
        Complex.I • leftWedge ξ (a.curryLeft (Complex.I • z))) =
      ξ z • a + Complex.I • (ξ (Complex.I • z) • a) := by
    calc _ = ((leftWedge ξ a).curryLeft z + leftWedge ξ (a.curryLeft z)) +
            Complex.I • ((leftWedge ξ a).curryLeft (Complex.I • z) +
              leftWedge ξ (a.curryLeft (Complex.I • z))) := by
          rw [smul_add]; abel
      _ = _ := by rw [leftWedge_curryLeft, leftWedge_curryLeft]
  rw [hsum, hξ]
  ext u
  change (1 / 2 : ℂ) * (ξ z * a u + Complex.I * (Complex.I * ξ z * a u)) = 0
  ring_nf; rw [Complex.I_sq]; ring

def holoR (φ : W →L[ℂ] ℂ) : W →L[ℝ] ℂ := φ.restrictScalars ℝ
def antiR (ψ : W →L[ℂ] ℂ) : W →L[ℝ] ℂ :=
  Complex.conjCLE.toContinuousLinearMap.comp (ψ.restrictScalars ℝ)

theorem holoR_I (φ : W →L[ℂ] ℂ) (z : W) :
    holoR φ (Complex.I • z) = Complex.I * holoR φ z := by
  change φ (Complex.I • z) = Complex.I * φ z
  rw [φ.map_smul, smul_eq_mul]

private theorem antiR_I (ψ : W →L[ℂ] ℂ) (z : W) :
    antiR ψ (Complex.I • z) = -Complex.I * antiR ψ z := by
  change starRingEnd ℂ (ψ (Complex.I • z)) = -Complex.I * starRingEnd ℂ (ψ z)
  rw [ψ.map_smul, smul_eq_mul, map_mul, Complex.conj_I]

def antiWedge : (q : ℕ) → (Fin q → (W →L[ℂ] ℂ)) → W [⋀^Fin q]→L[ℝ] ℂ
  | 0, _ => TorusLefschetz.unitCov (E := W)
  | q + 1, ψ => leftWedge (antiR (ψ 0)) (antiWedge q (ψ ∘ Fin.succ))

def holOnAnti :
    (p : ℕ) → (q : ℕ) → (Fin p → (W →L[ℂ] ℂ)) → (Fin q → (W →L[ℂ] ℂ)) →
      W [⋀^Fin (q + p)]→L[ℝ] ℂ
  | 0, q, _, ψ => antiWedge q ψ
  | p + 1, q, φ, ψ => leftWedge (holoR (φ 0)) (holOnAnti p q (φ ∘ Fin.succ) ψ)

omit [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] in
theorem leftWedge_zero_cov {n : ℕ} (ξ : W →L[ℝ] ℂ) :
    leftWedge ξ (0 : W [⋀^Fin n]→L[ℝ] ℂ) = 0 := by
  rw [← leftWedgeCLM_apply, map_zero]

omit [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] in
private theorem leftWedge_csmul_cov {n : ℕ} (ξ : W →L[ℝ] ℂ) (c : ℂ) (a : W [⋀^Fin n]→L[ℝ] ℂ) :
    leftWedge ξ (c • a) = c • leftWedge ξ a := by
  rw [← leftWedgeCLM_apply, map_smul, leftWedgeCLM_apply]

omit [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] in
private theorem leftWedge_sum_cov {ι : Type*} {n : ℕ} (ξ : W →L[ℝ] ℂ) (s : Finset ι)
    (f : ι → W [⋀^Fin n]→L[ℝ] ℂ) :
    leftWedge ξ (∑ i ∈ s, f i) = ∑ i ∈ s, leftWedge ξ (f i) := by
  rw [← leftWedgeCLM_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => leftWedgeCLM_apply ξ (f i)

omit [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] in
private theorem leftWedge_cast_cov {m₁ m₂ : ℕ} (h : m₁ = m₂) (ξ : W →L[ℝ] ℂ)
    (a : W [⋀^Fin m₁]→L[ℝ] ℂ) :
    leftWedge ξ (cast (congrArg (fun n => W [⋀^Fin n]→L[ℝ] ℂ) h) a) =
      cast (congrArg (fun n => W [⋀^Fin n]→L[ℝ] ℂ) (congrArg (· + 1) h)) (leftWedge ξ a) := by
  subst h; rfl

theorem holoInterior_antiWedge :
    ∀ (q : ℕ) (ψ : Fin (q + 1) → (W →L[ℂ] ℂ)) (y : W),
      holomorphicInterior y (antiWedge (q + 1) ψ) = 0
  | 0, ψ, y => holoInterior_leftWedge_anti_zero (antiR (ψ 0)) (antiR_I (ψ 0)) _ y
  | q + 1, ψ, y => by
      change holomorphicInterior y (leftWedge (antiR (ψ 0)) (antiWedge (q + 1) (ψ ∘ Fin.succ))) = 0
      rw [holomorphicInterior_leftWedge_anti_eq_neg (antiR (ψ 0)) (antiR_I (ψ 0)),
        holoInterior_antiWedge q (ψ ∘ Fin.succ) y, leftWedge_zero_cov, neg_zero]

theorem holoInterior_holOnAnti :
    ∀ (p q : ℕ) (φ : Fin (p + 1) → (W →L[ℂ] ℂ)) (ψ : Fin q → (W →L[ℂ] ℂ)) (y : W),
      holomorphicInterior y (holOnAnti (p + 1) q φ ψ) =
        ∑ r : Fin (p + 1), ((-1 : ℂ) ^ r.1 * φ r y) • holOnAnti p q (φ ∘ r.succAbove) ψ
  | 0, 0, φ, ψ, y => by
      rw [Fin.sum_univ_one]
      simpa [holOnAnti, holoR] using
        holomorphicInterior_leftWedge_holo_zero (holoR (φ 0)) (holoR_I (φ 0)) (antiWedge 0 ψ) y
  | 0, q + 1, φ, ψ, y => by
      rw [Fin.sum_univ_one]
      change holomorphicInterior y (leftWedge (holoR (φ 0)) (antiWedge (q + 1) ψ)) = _
      have hk := holomorphicInterior_leftWedge_holo (holoR (φ 0)) (holoR_I (φ 0)) (antiWedge (q + 1) ψ) y
      rw [holoInterior_antiWedge q ψ y, leftWedge_zero_cov, add_zero] at hk
      simpa [holOnAnti, holoR] using hk
  | p + 1, q, φ, ψ, y => by
      change holomorphicInterior y (leftWedge (holoR (φ 0)) (holOnAnti (p + 1) q (φ ∘ Fin.succ) ψ)) = _
      have hk := holomorphicInterior_leftWedge_holo (holoR (φ 0)) (holoR_I (φ 0))
        (holOnAnti (p + 1) q (φ ∘ Fin.succ) ψ) y
      rw [eq_sub_of_add_eq hk, holoInterior_holOnAnti p q (φ ∘ Fin.succ) ψ y, leftWedge_sum_cov]
      rw [Fin.sum_univ_succ (f := fun r : Fin (p + 2) =>
        ((-1 : ℂ) ^ r.1 * φ r y) • holOnAnti (p + 1) q (φ ∘ r.succAbove) ψ)]
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · simp [holoR, Fin.succAbove_zero]
      · refine Finset.sum_congr rfl fun r _ => ?_
        rw [leftWedge_csmul_cov]
        have hcomp : (φ ∘ r.succ.succAbove) ∘ Fin.succ = (φ ∘ Fin.succ) ∘ r.succAbove := by
          funext j; simp [Fin.succ_succAbove_succ]
        have h0 : (φ ∘ r.succ.succAbove) 0 = φ 0 := by simp
        change -(((-1 : ℂ) ^ r.1 * (φ ∘ Fin.succ) r y) •
            leftWedge (holoR (φ 0)) (holOnAnti p q ((φ ∘ Fin.succ) ∘ r.succAbove) ψ)) =
          ((-1 : ℂ) ^ r.succ.1 * φ r.succ y) •
            leftWedge (holoR ((φ ∘ r.succ.succAbove) 0))
              (holOnAnti p q ((φ ∘ r.succ.succAbove) ∘ Fin.succ) ψ)
        rw [h0, hcomp, Fin.val_succ, pow_succ]
        simp only [Function.comp_apply, mul_neg, mul_one, neg_mul]
        exact (neg_smul _ _).symm

theorem antiInterior_antiWedge :
    ∀ (q : ℕ) (ψ : Fin (q + 1) → (W →L[ℂ] ℂ)) (x : W),
      antiInterior x (antiWedge (q + 1) ψ) =
        ∑ s : Fin (q + 1), ((-1 : ℂ) ^ s.1 * starRingEnd ℂ (ψ s x)) •
          antiWedge q (ψ ∘ s.succAbove)
  | 0, ψ, x => by
      rw [Fin.sum_univ_one]
      simpa [antiWedge, antiR] using
        TorusDolbeaultModes.antiInterior_leftWedge_degreeZero (antiR (ψ 0)) (antiR_I (ψ 0)) (TorusLefschetz.unitCov (E := W)) x
  | q + 1, ψ, x => by
      change antiInterior x (leftWedge (antiR (ψ 0)) (antiWedge (q + 1) (ψ ∘ Fin.succ))) = _
      have hk := antiInterior_koszul (antiR (ψ 0)) (antiR_I (ψ 0))
        (antiWedge (q + 1) (ψ ∘ Fin.succ)) x
      rw [eq_sub_of_add_eq hk, antiInterior_antiWedge q (ψ ∘ Fin.succ) x, leftWedge_sum_cov]
      rw [Fin.sum_univ_succ (f := fun s : Fin (q + 2) =>
        ((-1 : ℂ) ^ s.1 * starRingEnd ℂ (ψ s x)) • antiWedge (q + 1) (ψ ∘ s.succAbove))]
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · simp [antiR, Fin.succAbove_zero]
      · refine Finset.sum_congr rfl fun s _ => ?_
        rw [leftWedge_csmul_cov]
        have hcomp : (ψ ∘ s.succ.succAbove) ∘ Fin.succ = (ψ ∘ Fin.succ) ∘ s.succAbove := by
          funext j; simp [Fin.succ_succAbove_succ]
        have h0 : (ψ ∘ s.succ.succAbove) 0 = ψ 0 := by simp
        change -(((-1 : ℂ) ^ s.1 * starRingEnd ℂ ((ψ ∘ Fin.succ) s x)) •
            leftWedge (antiR (ψ 0)) (antiWedge q ((ψ ∘ Fin.succ) ∘ s.succAbove))) =
          ((-1 : ℂ) ^ s.succ.1 * starRingEnd ℂ (ψ s.succ x)) •
            leftWedge (antiR ((ψ ∘ s.succ.succAbove) 0))
              (antiWedge q ((ψ ∘ s.succ.succAbove) ∘ Fin.succ))
        rw [h0, hcomp, Fin.val_succ, pow_succ]
        simp only [Function.comp_apply, mul_neg, mul_one, neg_mul]
        exact (neg_smul _ _).symm

theorem antiInterior_holOnAnti :
    ∀ (p q : ℕ) (φ : Fin p → (W →L[ℂ] ℂ)) (ψ : Fin (q + 1) → (W →L[ℂ] ℂ)) (x : W),
      antiInterior x
        (cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) (by omega : q + 1 + p = q + p + 1))
          (holOnAnti p (q + 1) φ ψ)) =
        (-1 : ℂ) ^ p •
          ∑ s : Fin (q + 1), ((-1 : ℂ) ^ s.1 * starRingEnd ℂ (ψ s x)) •
            holOnAnti p q φ (ψ ∘ s.succAbove)
  | 0, q, _, ψ, x => by
      rw [covector_cast_self rfl]
      simpa [holOnAnti] using antiInterior_antiWedge q ψ x
  | p + 1, q, φ, ψ, x => by
      have hcast :
          cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ)
            (by omega : q + 1 + (p + 1) = q + (p + 1) + 1))
            (holOnAnti (p + 1) (q + 1) φ ψ) =
          leftWedge (holoR (φ 0))
            (cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) (by omega : q + 1 + p = q + p + 1))
              (holOnAnti p (q + 1) (φ ∘ Fin.succ) ψ)) := by
        change cast _ (leftWedge (holoR (φ 0)) (holOnAnti p (q + 1) (φ ∘ Fin.succ) ψ)) = _
        rw [leftWedge_cast_cov (by omega : q + 1 + p = q + p + 1)]
      rw [hcast, antiInterior_leftWedge_holo (holoR (φ 0)) (holoR_I (φ 0)),
        antiInterior_holOnAnti p q (φ ∘ Fin.succ) ψ x, leftWedge_csmul_cov, leftWedge_sum_cov]
      have hsum_eq :
          (∑ s : Fin (q + 1),
            leftWedge (holoR (φ 0))
              (((-1 : ℂ) ^ s.1 * starRingEnd ℂ (ψ s x)) •
                holOnAnti p q (φ ∘ Fin.succ) (ψ ∘ s.succAbove))) =
          ∑ s : Fin (q + 1),
            ((-1 : ℂ) ^ s.1 * starRingEnd ℂ (ψ s x)) • holOnAnti (p + 1) q φ (ψ ∘ s.succAbove) :=
        Finset.sum_congr rfl fun s _ => leftWedge_csmul_cov _ _ _
      rw [hsum_eq, pow_succ, mul_neg, mul_one]
      ext u
      simp [ContinuousAlternatingMap.smul_apply]

def biWedge (k : ℕ) (φ ψ : Fin k → (W →L[ℂ] ℂ)) : W [⋀^Fin (2 * k)]→L[ℝ] ℂ :=
  ((-1 : ℂ) ^ (k * (k - 1) / 2) * (Complex.I / 2 : ℂ) ^ k) •
    cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) (by omega : k + k = 2 * k))
      (holOnAnti k k φ ψ)

private theorem leftWedge_antiR_holOnAnti :
    ∀ (p q : ℕ) (η : W →L[ℂ] ℂ) (φ : Fin p → (W →L[ℂ] ℂ)) (ψ : Fin q → (W →L[ℂ] ℂ)),
      leftWedge (antiR η) (holOnAnti p q φ ψ) =
        (-1 : ℂ) ^ p •
          cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) (by omega : q + 1 + p = q + p + 1))
            (holOnAnti p (q + 1) φ (Fin.cons η ψ))
  | 0, q, η, _, ψ => by
      rw [covector_cast_self rfl]
      simp [holOnAnti, antiWedge]
  | p + 1, q, η, φ, ψ => by
      change leftWedge (antiR η) (leftWedge (holoR (φ 0)) (holOnAnti p q (φ ∘ Fin.succ) ψ)) = _
      rw [TorusLefschetzWedge.leftWedge_flip, leftWedge_antiR_holOnAnti p q η (φ ∘ Fin.succ) ψ, leftWedge_csmul_cov,
        leftWedge_cast_cov (by omega : q + 1 + p = q + p + 1), pow_succ, mul_neg, mul_one]
      ext u
      simp [holOnAnti, ContinuousAlternatingMap.smul_apply]

theorem elem11_cup_biWedge
    [FiniteDimensional ℝ W]
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (k : ℕ) (η : W →L[ℂ] ℂ) (φ ψ : Fin k → (W →L[ℂ] ℂ)) :
    cast (congrArg (TorusDeRhamCohomology Λ) (by omega : 2 + 2 * k = 2 * (k + 1)))
      (torusDeRhamCup Λ 2 (2 * k)
        (torusDeRhamEquiv Λ 2 (elementaryPositive11Covector η))
        (torusDeRhamEquiv Λ (2 * k) (biWedge k φ ψ))) =
      torusDeRhamEquiv Λ (2 * (k + 1)) (biWedge (k + 1) (Fin.cons η φ) (Fin.cons η ψ)) := by
  apply (torusDeRhamEquiv Λ (2 * (k + 1))).symm.injective
  have h2k : 2 + 2 * k = 2 * (k + 1) := by omega
  rw [cohom_symm_cast Λ h2k, torusDeRhamCup_eq_equiv, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  simp only [elementaryPositive11Covector, biWedge]
  rw [wedgeCovector_csmul_left, wedgeCovector_csmul_right, covector_cast_csmul h2k,
    covector_cast_csmul h2k]
  have hEq1 : k + k = 2 * k := by omega
  have hwedge :
      cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) h2k)
        (wedgeCovector
          (leftWedge (holoR η) (leftWedge (antiR η) (TorusLefschetz.unitCov (E := W))))
          (cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) hEq1) (holOnAnti k k φ ψ))) =
      (-1 : ℂ) ^ k •
        cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ)
          (by omega : (k + 1) + (k + 1) = 2 * (k + 1)))
          (holOnAnti (k + 1) (k + 1) (Fin.cons η φ) (Fin.cons η ψ)) := by
    have hstep1 := wedgeCovector_leftWedge_pair (holoR η) (antiR η)
      (cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) hEq1) (holOnAnti k k φ ψ))
    have hstep2 :
        cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) h2k)
          (wedgeCovector
            (leftWedge (holoR η) (leftWedge (antiR η) (TorusLefschetz.unitCov (E := W))))
            (cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) hEq1) (holOnAnti k k φ ψ))) =
        cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) (by omega : 2 * k + 2 = 2 * (k + 1)))
          (leftWedge (holoR η) (leftWedge (antiR η)
            (cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) hEq1) (holOnAnti k k φ ψ)))) := by
      rw [← hstep1, covector_cast_cast (Nat.add_comm 2 (2 * k))
        (by omega : 2 * k + 2 = 2 * (k + 1))]
    rw [hstep2, leftWedge_cast_cov hEq1,
      leftWedge_cast_cov (congrArg (· + 1) hEq1),
      covector_cast_cast (congrArg (· + 1) (congrArg (· + 1) hEq1))
        (by omega : 2 * k + 2 = 2 * (k + 1))]
    rw [leftWedge_antiR_holOnAnti k k η φ ψ, leftWedge_csmul_cov,
      leftWedge_cast_cov (by omega : k + 1 + k = k + k + 1),
      covector_cast_csmul (by omega : k + k + 1 + 1 = 2 * (k + 1)),
      covector_cast_cast (congrArg (· + 1) (by omega : k + 1 + k = k + k + 1))
        (by omega : k + k + 1 + 1 = 2 * (k + 1))]
    rfl
  change (Complex.I / 2 : ℂ) •
      (((-1 : ℂ) ^ (k * (k - 1) / 2) * (Complex.I / 2 : ℂ) ^ k) •
        cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) h2k)
          (wedgeCovector
            (leftWedge (holoR η) (leftWedge (antiR η) (TorusLefschetz.unitCov (E := W))))
            (cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) hEq1) (holOnAnti k k φ ψ)))) = _
  rw [hwedge, smul_smul, smul_smul]
  congr 1
  have htri : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
    cases k with
    | zero => simp
    | succ m =>
        have h1 : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
        rw [Nat.add_sub_cancel, h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
  rw [Nat.add_sub_cancel, htri, pow_add, pow_succ]
  ring

theorem decomposableStrongClass_covector
    [FiniteDimensional ℝ W] (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    ∀ (k : ℕ) (ℓ : Fin k → (W →L[ℂ] ℂ)),
      (torusDeRhamEquiv Λ (2 * k)).symm (decomposableStrongClass Λ k ℓ) = biWedge k ℓ ℓ
  | 0, _ => by
      change (torusDeRhamEquiv Λ 0).symm
        (torusDeRhamEquiv Λ 0 (ContinuousAlternatingMap.constOfIsEmpty ℝ W (Fin 0) 1)) = _
      rw [LinearEquiv.symm_apply_apply]
      simp [biWedge, holOnAnti, antiWedge, TorusLefschetz.unitCov]
  | k + 1, ℓ => by
      have ih := decomposableStrongClass_covector Λ k (ℓ ∘ Fin.succ)
      have hclass := (torusDeRhamEquiv Λ (2 * k)).apply_symm_apply
        (decomposableStrongClass Λ k (ℓ ∘ Fin.succ))
      rw [ih] at hclass
      have h2k : 2 + 2 * k = 2 * (k + 1) := by omega
      change (torusDeRhamEquiv Λ (2 * (k + 1))).symm
        (cast (congrArg (TorusDeRhamCohomology Λ) h2k)
          (torusDeRhamCup Λ 2 (2 * k)
            (torusDeRhamEquiv Λ 2 (elementaryPositive11Covector (ℓ 0)))
            (decomposableStrongClass Λ k (ℓ ∘ Fin.succ)))) = _
      have hcons : Fin.cons (ℓ 0) (ℓ ∘ Fin.succ) = ℓ := Fin.cons_self_tail ℓ
      rw [← hclass, elem11_cup_biWedge, LinearEquiv.symm_apply_apply, hcons]

theorem iterPairContraction_biWedge :
    ∀ (k : ℕ) (x y : Fin k → W) (φ ψ : Fin k → (W →L[ℂ] ℂ)),
      iterPairContraction k x y (biWedge k φ ψ) =
        starRingEnd ℂ (Matrix.det (fun i j : Fin k => ψ i (x j))) *
          Matrix.det (fun i j : Fin k => φ i (y j))
  | 0, x, y, φ, ψ => by
      have hdetx : Matrix.det (fun i j : Fin 0 => ψ i (x j)) = 1 :=
        Matrix.det_isEmpty (A := Matrix.of fun i j : Fin 0 => ψ i (x j))
      have hdety : Matrix.det (fun i j : Fin 0 => φ i (y j)) = 1 :=
        Matrix.det_isEmpty (A := Matrix.of fun i j : Fin 0 => φ i (y j))
      rw [hdetx, hdety, map_one, mul_one]
      simp [iterPairContraction, biWedge, holOnAnti, antiWedge, TorusLefschetz.unitCov]
  | k + 1, x, y, φ, ψ => by
      simp only [iterPairContraction]
      have hEq0 : 2 * (k + 1) = 2 * k + 2 := by omega
      have hEq1 : (k + 1) + (k + 1) = 2 * (k + 1) := by omega
      have hEq2 : (k + 1) + (k + 1) = 2 * k + 2 := by omega
      have hEq3 : (k + 1) + k = 2 * k + 1 := by omega
      have hEq4 : k + k = 2 * k := by omega
      have hcast :
          cast (congrArg (fun n => W [⋀^Fin n]→L[ℝ] ℂ) hEq0)
            (biWedge (k + 1) φ ψ) =
          ((-1 : ℂ) ^ ((k + 1) * k / 2) * (Complex.I / 2 : ℂ) ^ (k + 1)) •
            cast (congrArg (fun n => W [⋀^Fin n]→L[ℝ] ℂ) hEq2)
              (holOnAnti (k + 1) (k + 1) φ ψ) := by
        unfold biWedge
        rw [Nat.add_sub_cancel, covector_cast_csmul hEq0, covector_cast_cast hEq1 hEq0]
      rw [hcast, pairContraction_csmul, iterPairContraction_csmul]
      have hholo :
          holomorphicInterior (y 0)
            (cast (congrArg (fun n => W [⋀^Fin n]→L[ℝ] ℂ) hEq2)
              (holOnAnti (k + 1) (k + 1) φ ψ)) =
          ∑ r : Fin (k + 1), ((-1 : ℂ) ^ r.1 * φ r (y 0)) •
            cast (congrArg (fun n => W [⋀^Fin n]→L[ℝ] ℂ) hEq3)
              (holOnAnti k (k + 1) (φ ∘ r.succAbove) ψ) := by
        have h1 : hEq2 = congrArg (· + 1) hEq3 := rfl
        rw [h1, holoInterior_cast hEq3, holoInterior_holOnAnti, covector_cast_sum hEq3]
        refine Finset.sum_congr rfl fun r _ => covector_cast_csmul hEq3 _ _
      have hanti_sum :
          ∀ (S : Finset (Fin (k + 1))) (F : Fin (k + 1) → W [⋀^Fin (2 * k + 1)]→L[ℝ] ℂ),
            antiInterior (x 0) (∑ r ∈ S, F r) = ∑ r ∈ S, antiInterior (x 0) (F r) := by
        intro S F
        induction S using Finset.induction_on with
        | empty => simp [antiInterior_zero]
        | @insert r S hr ih => rw [Finset.sum_insert hr, antiInterior_add, ih, Finset.sum_insert hr]
      have hpc :
          pairContraction (x 0) (y 0)
            (cast (congrArg (fun n => W [⋀^Fin n]→L[ℝ] ℂ) hEq2)
              (holOnAnti (k + 1) (k + 1) φ ψ)) =
          ∑ r : Fin (k + 1), ∑ s : Fin (k + 1),
            ((-2 * Complex.I : ℂ) * (-1 : ℂ) ^ k *
              ((-1 : ℂ) ^ r.1 * φ r (y 0)) * ((-1 : ℂ) ^ s.1 * starRingEnd ℂ (ψ s (x 0)))) •
              cast (congrArg (fun n => W [⋀^Fin n]→L[ℝ] ℂ) hEq4)
                (holOnAnti k k (φ ∘ r.succAbove) (ψ ∘ s.succAbove)) := by
        rw [pairContraction, hholo, hanti_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [antiInterior_csmul]
        have hEq5 : k + 1 + k = k + k + 1 := by omega
        have ha :
            antiInterior (x 0)
              (cast (congrArg (fun n => W [⋀^Fin n]→L[ℝ] ℂ) hEq3)
                (holOnAnti k (k + 1) (φ ∘ r.succAbove) ψ)) =
            cast (congrArg (fun n => W [⋀^Fin n]→L[ℝ] ℂ) hEq4)
              (antiInterior (x 0)
                (cast (congrArg (fun n => W [⋀^Fin n]→L[ℝ] ℂ) hEq5)
                  (holOnAnti k (k + 1) (φ ∘ r.succAbove) ψ))) := by
          have h2 : hEq3 = hEq5.trans (congrArg (· + 1) hEq4) := rfl
          rw [h2, ← covector_cast_cast hEq5 (congrArg (· + 1) hEq4), antiInterior_cast hEq4]
        rw [ha, antiInterior_holOnAnti, covector_cast_csmul hEq4, covector_cast_sum hEq4,
          smul_smul, smul_smul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [covector_cast_csmul hEq4, smul_smul]
        congr 1; ring
      rw [hpc, iterPairContraction_sum]
      simp only [iterPairContraction_sum, iterPairContraction_csmul]
      have htri : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
        cases k with
        | zero => simp
        | succ m =>
            have h1 : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
            rw [Nat.add_sub_cancel, h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
      have hc1 : (-2 * Complex.I : ℂ) * (Complex.I / 2 : ℂ) = 1 := by
        ring_nf; rw [Complex.I_sq]; ring
      have hc2 : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
        rw [← mul_pow]; norm_num
      rw [Finset.mul_sum]
      have hcollapse :
          (∑ r : Fin (k + 1),
            ((-1 : ℂ) ^ ((k + 1) * k / 2) * (Complex.I / 2 : ℂ) ^ (k + 1)) *
              ∑ s : Fin (k + 1),
                ((-2 * Complex.I : ℂ) * (-1 : ℂ) ^ k *
                  ((-1 : ℂ) ^ r.1 * φ r (y 0)) *
                  ((-1 : ℂ) ^ s.1 * starRingEnd ℂ (ψ s (x 0)))) *
                iterPairContraction k (x ∘ Fin.succ) (y ∘ Fin.succ)
                  (cast (congrArg (fun n => W [⋀^Fin n]→L[ℝ] ℂ) hEq4)
                    (holOnAnti k k (φ ∘ r.succAbove) (ψ ∘ s.succAbove)))) =
          ∑ r : Fin (k + 1), ∑ s : Fin (k + 1),
            ((-1 : ℂ) ^ r.1 * φ r (y 0) * ((-1 : ℂ) ^ s.1 * starRingEnd ℂ (ψ s (x 0)))) *
              iterPairContraction k (x ∘ Fin.succ) (y ∘ Fin.succ)
                (biWedge k (φ ∘ r.succAbove) (ψ ∘ s.succAbove)) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        let J : ℂ := iterPairContraction k (x ∘ Fin.succ) (y ∘ Fin.succ)
          (cast (congrArg (fun n => W [⋀^Fin n]→L[ℝ] ℂ) hEq4)
            (holOnAnti k k (φ ∘ r.succAbove) (ψ ∘ s.succAbove)))
        have hbi : iterPairContraction k (x ∘ Fin.succ) (y ∘ Fin.succ)
            (biWedge k (φ ∘ r.succAbove) (ψ ∘ s.succAbove)) =
            ((-1 : ℂ) ^ (k * (k - 1) / 2) * (Complex.I / 2 : ℂ) ^ k) * J := by
          simp [biWedge, iterPairContraction_csmul, J]
        rw [hbi]
        change ((-1 : ℂ) ^ ((k + 1) * k / 2) * (Complex.I / 2 : ℂ) ^ (k + 1)) *
            (((-2 * Complex.I : ℂ) * (-1 : ℂ) ^ k *
              ((-1 : ℂ) ^ r.1 * φ r (y 0)) *
              ((-1 : ℂ) ^ s.1 * starRingEnd ℂ (ψ s (x 0)))) * J) =
          ((-1 : ℂ) ^ r.1 * φ r (y 0) * ((-1 : ℂ) ^ s.1 * starRingEnd ℂ (ψ s (x 0)))) *
            (((-1 : ℂ) ^ (k * (k - 1) / 2) * (Complex.I / 2 : ℂ) ^ k) * J)
        have hpow1 : (-1 : ℂ) ^ ((k + 1) * k / 2) =
            (-1 : ℂ) ^ (k * (k - 1) / 2) * (-1 : ℂ) ^ k := by
          rw [htri, pow_add]
        have hpow2 : (Complex.I / 2 : ℂ) ^ (k + 1) =
            (Complex.I / 2 : ℂ) ^ k * (Complex.I / 2 : ℂ) := pow_succ _ k
        rw [hpow1, hpow2]
        calc ((-1 : ℂ) ^ (k * (k - 1) / 2) * (-1 : ℂ) ^ k *
                ((Complex.I / 2 : ℂ) ^ k * (Complex.I / 2 : ℂ))) *
              (((-2 * Complex.I : ℂ) * (-1 : ℂ) ^ k *
                ((-1 : ℂ) ^ r.1 * φ r (y 0)) *
                ((-1 : ℂ) ^ s.1 * starRingEnd ℂ (ψ s (x 0)))) * J)
            = (((-2 * Complex.I : ℂ) * (Complex.I / 2 : ℂ)) *
                ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k)) *
              (((-1 : ℂ) ^ r.1 * φ r (y 0) * ((-1 : ℂ) ^ s.1 * starRingEnd ℂ (ψ s (x 0)))) *
                (((-1 : ℂ) ^ (k * (k - 1) / 2) * (Complex.I / 2 : ℂ) ^ k) * J)) := by ring
          _ = _ := by rw [hc1, hc2, one_mul, one_mul]
      rw [hcollapse]
      simp_rw [iterPairContraction_biWedge k (x ∘ Fin.succ) (y ∘ Fin.succ)]
      let Mx : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ := fun i j => ψ i (x j)
      let My : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ := fun i j => φ i (y j)
      change _ = starRingEnd ℂ Mx.det * My.det
      rw [Matrix.det_succ_column_zero Mx, Matrix.det_succ_column_zero My, map_sum,
        Finset.sum_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [map_mul, map_pow, map_neg, map_one]
      have hsubx : Mx.submatrix s.succAbove Fin.succ =
          fun i j : Fin k => (ψ ∘ s.succAbove) i ((x ∘ Fin.succ) j) := rfl
      have hsuby : My.submatrix r.succAbove Fin.succ =
          fun i j : Fin k => (φ ∘ r.succAbove) i ((y ∘ Fin.succ) j) := rfl
      rw [hsubx, hsuby]
      dsimp [Mx, My]
      ring

/-- **Master Determinant Formula**: On `Λ^k_ℂ W`, the Hermitian form `iterPairContraction` of any
decomposable strongly positive `(k, k)`-class evaluates to `conj(det(ℓ i (x j))) * det(ℓ i (y j))`. -/
theorem iterPairContraction_decomposableStrongClass
    [FiniteDimensional ℝ W] (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (k : ℕ) (ℓ : Fin k → (W →L[ℂ] ℂ)) (x y : Fin k → W) :
    iterPairContraction k x y
      ((torusDeRhamEquiv Λ (2 * k)).symm (decomposableStrongClass Λ k ℓ)) =
      starRingEnd ℂ (Matrix.det (fun i j : Fin k => ℓ i (x j))) *
        Matrix.det (fun i j : Fin k => ℓ i (y j)) := by
  rw [decomposableStrongClass_covector, iterPairContraction_biWedge]

end KoszulAndDeterminant

end

end TruthMines.Core.AlgebraicGeometry.Hodge.PositiveCycleCones
