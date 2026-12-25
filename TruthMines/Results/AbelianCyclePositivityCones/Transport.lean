module

public import TruthMines.Results.AbelianCyclePositivityCones.Basic
import TruthMines.Core.Geometry.Hodge.ChernWeil.WedgeAlgebra
import TruthMines.Core.Geometry.Hodge.ChernWeil.DeRhamCup
import TruthMines.Core.Geometry.Hodge.HodgeCovectorWedge
import Mathlib.LinearAlgebra.Determinant

/-!
# Transport Layer: Master Determinant Formula, Universal Cone Inclusions, and Factor Retractions

Internal transport module for `TruthMines.Results.AbelianCyclePositivityCones`:
1. Complex bilinearity and `leftWedge` compatibility of `wedgeCovector`, `torusCupProduct`, and
   `torusIterCupProduct`.
2. Koszul derivations for `holoInterior`, `antiInterior`, `pairContraction`, and
   `iterPairContraction`, culminating in the master determinant identity
   `iterPairContraction k x y ((torusDeRhamEquiv Λ (2 * k)).symm (decomposableStrongClass Λ k ℓ))`
   `= conj(det(ℓ i (x j))) * det(ℓ i (y j))`.
3. Pure `(k, k)` real Hodge type of `decomposableStrongClass` and universal inclusions
   `SymPsef1CanonicalCone L R e k ⊆ StrongCanonicalCone L R e k ⊆ SemiCanonicalCone L R e k`.
4. Rank-`1` decomposition of `CanonicalPsef1Cone L R 2` on `A × A`, and factor
   pullback/retraction (`A^m ↔ A^e` for `m ≤ e`) preserving all canonical cones.
-/

@[expose] public section

namespace TruthMines.Results.AbelianCyclePositivityCones

open Complex Set
open scoped BigOperators Matrix
open TruthMines.Core.Geometry.Hodge
open TruthMines.Core.Geometry.Hodge.TorusHodge
open TruthMines.Core.Geometry.Hodge.TorusHodge.Spectral
open TruthMines.Core.Geometry.Hodge.TorusHodgeRiemann
open TruthMines.Core.Geometry.Hodge.TorusDolbeaultSymbols

noncomputable section

/-! ### 1. Covector casts, complex linearity of `wedgeCovector`, and `leftWedge` compatibility -/

theorem covector_cast_apply {W : Type*} [TopologicalSpace W] [AddCommGroup W] [Module ℝ W]
    {m₁ m₂ : ℕ} (h : m₁ = m₂) (a : W [⋀^Fin m₁]→L[ℝ] ℂ) (v : Fin m₂ → W) :
    (cast (congrArg (fun n => W [⋀^Fin n]→L[ℝ] ℂ) h) a) v = a (v ∘ finCongr h) := by
  subst h; rfl

theorem covector_cast_add {W : Type*} [TopologicalSpace W] [AddCommGroup W] [Module ℝ W]
    {m₁ m₂ : ℕ} (h : m₁ = m₂) (a b : W [⋀^Fin m₁]→L[ℝ] ℂ) :
    cast (congrArg (fun n => W [⋀^Fin n]→L[ℝ] ℂ) h) (a + b) =
      cast (congrArg (fun n => W [⋀^Fin n]→L[ℝ] ℂ) h) a +
        cast (congrArg (fun n => W [⋀^Fin n]→L[ℝ] ℂ) h) b := by
  subst h; rfl

theorem covector_cast_csmul {W : Type*} [TopologicalSpace W] [AddCommGroup W] [Module ℝ W]
    {m₁ m₂ : ℕ} (h : m₁ = m₂) (c : ℂ) (a : W [⋀^Fin m₁]→L[ℝ] ℂ) :
    cast (congrArg (fun n => W [⋀^Fin n]→L[ℝ] ℂ) h) (c • a) =
      c • cast (congrArg (fun n => W [⋀^Fin n]→L[ℝ] ℂ) h) a := by
  subst h; rfl

theorem covector_cast_zero {W : Type*} [TopologicalSpace W] [AddCommGroup W] [Module ℝ W]
    {m₁ m₂ : ℕ} (h : m₁ = m₂) :
    cast (congrArg (fun n => W [⋀^Fin n]→L[ℝ] ℂ) h) (0 : W [⋀^Fin m₁]→L[ℝ] ℂ) = 0 := by
  subst h; rfl

theorem covector_cast_sum {W : Type*} [TopologicalSpace W] [AddCommGroup W] [Module ℝ W]
    {ι : Type*} {m₁ m₂ : ℕ} (h : m₁ = m₂) (s : Finset ι) (f : ι → W [⋀^Fin m₁]→L[ℝ] ℂ) :
    cast (congrArg (fun n => W [⋀^Fin n]→L[ℝ] ℂ) h) (∑ i ∈ s, f i) =
      ∑ i ∈ s, cast (congrArg (fun n => W [⋀^Fin n]→L[ℝ] ℂ) h) (f i) := by
  subst h; rfl

theorem covector_cast_cast {W : Type*} [TopologicalSpace W] [AddCommGroup W] [Module ℝ W]
    {m₁ m₂ m₃ : ℕ} (h₁ : m₁ = m₂) (h₂ : m₂ = m₃) (a : W [⋀^Fin m₁]→L[ℝ] ℂ) :
    cast (congrArg (fun n => W [⋀^Fin n]→L[ℝ] ℂ) h₂)
      (cast (congrArg (fun n => W [⋀^Fin n]→L[ℝ] ℂ) h₁) a) =
      cast (congrArg (fun n => W [⋀^Fin n]→L[ℝ] ℂ) (h₁.trans h₂)) a := by
  subst h₁; subst h₂; rfl

theorem covector_cast_self {W : Type*} [TopologicalSpace W] [AddCommGroup W] [Module ℝ W]
    {m : ℕ} (h : m = m) (a : W [⋀^Fin m]→L[ℝ] ℂ) :
    cast (congrArg (fun n => W [⋀^Fin n]→L[ℝ] ℂ) h) a = a := rfl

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

theorem cohom_cast_equiv {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {m₁ m₂ : ℕ} (h : m₁ = m₂) (a : W [⋀^Fin m₁]→L[ℝ] ℂ) :
    cast (congrArg (TorusDeRhamCohomology Λ) h) (torusDeRhamEquiv Λ m₁ a) =
      torusDeRhamEquiv Λ m₂ (cast (congrArg (fun n => W [⋀^Fin n]→L[ℝ] ℂ) h) a) := by
  subst h; rfl

theorem cohom_symm_cast {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {m₁ m₂ : ℕ} (h : m₁ = m₂) (α : TorusDeRhamCohomology Λ m₁) :
    (torusDeRhamEquiv Λ m₂).symm (cast (congrArg (TorusDeRhamCohomology Λ) h) α) =
      cast (congrArg (fun n => W [⋀^Fin n]→L[ℝ] ℂ) h) ((torusDeRhamEquiv Λ m₁).symm α) := by
  subst h; rfl

theorem wedgeCovector_zero_left {W : Type*} [TopologicalSpace W] [AddCommGroup W] [Module ℝ W]
    {k l : ℕ} (b : W [⋀^Fin l]→L[ℝ] ℂ) :
    wedgeCovector (0 : W [⋀^Fin k]→L[ℝ] ℂ) b = 0 := by
  have h := wedgeCovector_add_left (0 : W [⋀^Fin k]→L[ℝ] ℂ) 0 b
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem wedgeCovector_zero_right {W : Type*} [TopologicalSpace W] [AddCommGroup W] [Module ℝ W]
    {k l : ℕ} (a : W [⋀^Fin k]→L[ℝ] ℂ) :
    wedgeCovector a (0 : W [⋀^Fin l]→L[ℝ] ℂ) = 0 := by
  have h := wedgeCovector_add_right a (0 : W [⋀^Fin l]→L[ℝ] ℂ) 0
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

private theorem wedgeAlt_eval_congr_smul {W : Type*} [TopologicalSpace W] [AddCommGroup W]
    [Module ℝ W] {k l : ℕ} (z : ℂ)
    (a' a : W [⋀^Fin k]→L[ℝ] ℂ) (b' b : W [⋀^Fin l]→L[ℝ] ℂ)
    (h : ∀ (u : Fin k → W) (w : Fin l → W), a' u * b' w = z * (a u * b w)) :
    wedgeCovector a' b' = z • wedgeCovector a b := by
  classical
  ext v
  change wedgeAlt a' b' v = z * wedgeAlt a b v
  simp only [wedgeAlt, LinearMap.compAlternatingMap_apply, AlternatingMap.domDomCongr_apply,
    AlternatingMap.domCoprod_apply, _root_.sum_apply, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  induction q using Quotient.inductionOn' with
  | _ σ =>
    simp only [AlternatingMap.domCoprod.summand_mk'', _root_.smul_apply,
      MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply, map_zsmul_unit,
      LinearMap.mul'_apply, Function.comp_apply]
    change (Equiv.Perm.sign σ : ℤ) •
        (a' (fun i => v (finSumFinEquiv (σ (Sum.inl i)))) *
          b' (fun i => v (finSumFinEquiv (σ (Sum.inr i))))) =
      z * ((Equiv.Perm.sign σ : ℤ) •
        (a (fun i => v (finSumFinEquiv (σ (Sum.inl i)))) *
          b (fun i => v (finSumFinEquiv (σ (Sum.inr i))))))
    rw [h]
    simp only [zsmul_eq_mul]
    ring

theorem wedgeCovector_csmul_left {W : Type*} [TopologicalSpace W] [AddCommGroup W] [Module ℝ W]
    {k l : ℕ} (c : ℂ) (a : W [⋀^Fin k]→L[ℝ] ℂ) (b : W [⋀^Fin l]→L[ℝ] ℂ) :
    wedgeCovector (c • a) b = c • wedgeCovector a b :=
  wedgeAlt_eval_congr_smul c (c • a) a b b fun u w => by
    change (c * a u) * b w = c * (a u * b w)
    exact mul_assoc c (a u) (b w)

theorem wedgeCovector_csmul_right {W : Type*} [TopologicalSpace W] [AddCommGroup W] [Module ℝ W]
    {k l : ℕ} (c : ℂ) (a : W [⋀^Fin k]→L[ℝ] ℂ) (b : W [⋀^Fin l]→L[ℝ] ℂ) :
    wedgeCovector a (c • b) = c • wedgeCovector a b :=
  wedgeAlt_eval_congr_smul c a a (c • b) b fun u w => by
    change a u * (c * b w) = c * (a u * b w)
    exact mul_left_comm (a u) c (b w)

theorem wedgeCovector_sum_left {W : Type*} [TopologicalSpace W] [AddCommGroup W] [Module ℝ W]
    {ι : Type*} {k l : ℕ} (s : Finset ι) (f : ι → W [⋀^Fin k]→L[ℝ] ℂ) (b : W [⋀^Fin l]→L[ℝ] ℂ) :
    wedgeCovector (∑ i ∈ s, f i) b = ∑ i ∈ s, wedgeCovector (f i) b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wedgeCovector_zero_left]
  | @insert i s hi ih => rw [Finset.sum_insert hi, wedgeCovector_add_left, ih, Finset.sum_insert hi]

theorem wedgeCovector_sum_right {W : Type*} [TopologicalSpace W] [AddCommGroup W] [Module ℝ W]
    {ι : Type*} {k l : ℕ} (s : Finset ι) (a : W [⋀^Fin k]→L[ℝ] ℂ) (g : ι → W [⋀^Fin l]→L[ℝ] ℂ) :
    wedgeCovector a (∑ j ∈ s, g j) = ∑ j ∈ s, wedgeCovector a (g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wedgeCovector_zero_right]
  | @insert j s hj ih => rw [Finset.sum_insert hj, wedgeCovector_add_right, ih, Finset.sum_insert hj]

def unitCov0 (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] :
    W [⋀^Fin 0]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.constOfIsEmpty ℝ W (Fin 0) (1 : ℂ)

theorem wedgeCovector_leftWedge_one {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {n : ℕ} (ξ : W →L[ℝ] ℂ) (z : W [⋀^Fin n]→L[ℝ] ℂ) :
    cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) (Nat.add_comm 1 n))
      (wedgeCovector (leftWedge ξ (unitCov0 W)) z) = leftWedge ξ z := by
  ext v
  rw [covector_cast_apply (Nat.add_comm 1 n)]
  have h1 := wedgeCovector_one_eval (leftWedge ξ (unitCov0 W)) z v
  rw [h1, leftWedge_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hu : leftWedge ξ (unitCov0 W) (fun _ : Fin 1 => v i) = ξ (v i) := by
    rw [leftWedge_apply, Fin.sum_univ_one]
    simp [unitCov0]
  rw [hu]
  simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rfl

theorem wedgeCovector_leftWedge_pair {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {n : ℕ} (ξ η : W →L[ℝ] ℂ) (z : W [⋀^Fin n]→L[ℝ] ℂ) :
    cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) (Nat.add_comm 2 n))
      (wedgeCovector (leftWedge ξ (leftWedge η (unitCov0 W))) z) =
      leftWedge ξ (leftWedge η z) := by
  have hpair : wedgeCovector (leftWedge ξ (unitCov0 W)) (leftWedge η (unitCov0 W)) =
      leftWedge ξ (leftWedge η (unitCov0 W)) :=
    wedgeCovector_leftWedge_one ξ (leftWedge η (unitCov0 W))
  ext v
  rw [covector_cast_apply (Nat.add_comm 2 n), ← hpair]
  have hassoc := wedgeCovector_assoc_eval (leftWedge ξ (unitCov0 W))
    (leftWedge η (unitCov0 W)) z (v ∘ finCongr (by omega : 1 + (1 + n) = n + 2))
  have hcomp : (v ∘ finCongr (by omega : 1 + (1 + n) = n + 2)) ∘ finCongr (Nat.add_assoc 1 1 n) =
      v ∘ finCongr (Nat.add_comm 2 n) := by
    funext i; apply congrArg v; apply Fin.ext; simp
  rw [← hcomp, hassoc]
  have hη : wedgeCovector (leftWedge η (unitCov0 W)) z =
      cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) (Nat.add_comm n 1)) (leftWedge η z) := by
    rw [← wedgeCovector_leftWedge_one η z,
      covector_cast_cast (Nat.add_comm 1 n) (Nat.add_comm n 1), covector_cast_self rfl]
  rw [hη]
  have hξ := DFunLike.congr_fun (wedgeCovector_leftWedge_one ξ (leftWedge η z)) v
  rw [covector_cast_apply (Nat.add_comm 1 (n + 1))] at hξ
  rw [← hξ]
  have hrcast : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (w : W [⋀^Fin m₁]→L[ℝ] ℂ)
      (u₁ : Fin (1 + m₂) → W) (u₂ : Fin (1 + m₁) → W),
      (∀ j : Fin (1 + m₁), u₁ (finCongr (congrArg (1 + ·) hm) j) = u₂ j) →
      wedgeCovector (leftWedge ξ (unitCov0 W))
        (cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) hm) w) u₁ =
        wedgeCovector (leftWedge ξ (unitCov0 W)) w u₂ := by
    intro m₁ m₂ hm w u₁ u₂ hu
    subst hm
    congr 1; funext j; exact hu j
  exact hrcast (Nat.add_comm n 1) (leftWedge η z) _ _
    (fun j => by apply congrArg v; apply Fin.ext; simp)

theorem leftWedge_comm {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {n : ℕ} (ξ η : W →L[ℝ] ℂ) (z : W [⋀^Fin n]→L[ℝ] ℂ) :
    leftWedge ξ (leftWedge η z) = - leftWedge η (leftWedge ξ z) := by
  rw [← wedgeCovector_leftWedge_pair ξ η z, ← wedgeCovector_leftWedge_pair η ξ z]
  have hswap : leftWedge ξ (leftWedge η (unitCov0 W)) =
      (-1 : ℂ) • leftWedge η (leftWedge ξ (unitCov0 W)) := by
    ext w
    obtain ⟨x, y, rfl⟩ : ∃ x y : W, w = ![x, y] :=
      ⟨w 0, w 1, by ext i; fin_cases i <;> rfl⟩
    have hrem : (1 : Fin 2).removeNth ![x, y] = ![x] := by ext i; fin_cases i; rfl
    rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, leftWedge_apply, leftWedge_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_smul, Matrix.cons_val_zero, Fin.removeNth_zero,
      Fin.tail_vecCons, Fin.val_one, pow_one, neg_smul, Matrix.cons_val_one, hrem]
    rw [leftWedge_apply, leftWedge_apply, leftWedge_apply, leftWedge_apply,
      Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul, Matrix.cons_val_zero, unitCov0,
      ContinuousAlternatingMap.constOfIsEmpty_apply, mul_one]
    ring
  rw [hswap, wedgeCovector_csmul_left, covector_cast_csmul (Nat.add_comm 2 n)]
  ext u
  simp

/-! ### 2. Koszul derivations and the Master Determinant Formula -/

section KoszulAndDeterminant

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
  [IsScalarTower ℝ ℂ W]

omit [IsScalarTower ℝ ℂ W] in
theorem holoInterior_add {n : ℕ} (z : W) (a b : W [⋀^Fin (n + 1)]→L[ℝ] ℂ) :
    holoInterior z (a + b) = holoInterior z a + holoInterior z b := by
  ext v
  simp only [holoInterior, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.curryLeft_apply_apply,
    smul_eq_mul]
  ring

omit [IsScalarTower ℝ ℂ W] in
theorem holoInterior_csmul {n : ℕ} (z : W) (c : ℂ) (a : W [⋀^Fin (n + 1)]→L[ℝ] ℂ) :
    holoInterior z (c • a) = c • holoInterior z a := by
  ext v
  simp only [holoInterior, ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply, smul_eq_mul]
  ring

omit [IsScalarTower ℝ ℂ W] in
theorem holoInterior_zero {n : ℕ} (z : W) :
    holoInterior z (0 : W [⋀^Fin (n + 1)]→L[ℝ] ℂ) = 0 := by
  ext v; simp [holoInterior]

omit [IsScalarTower ℝ ℂ W] in
theorem holoInterior_cast {m₁ m₂ : ℕ} (h : m₁ = m₂) (z : W)
    (a : W [⋀^Fin (m₁ + 1)]→L[ℝ] ℂ) :
    holoInterior z (cast (congrArg (fun n => W [⋀^Fin n]→L[ℝ] ℂ) (congrArg (· + 1) h)) a) =
      cast (congrArg (fun n => W [⋀^Fin n]→L[ℝ] ℂ) h) (holoInterior z a) := by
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

theorem pairContraction_add {n : ℕ} (x y : W) (a b : W [⋀^Fin (n + 2)]→L[ℝ] ℂ) :
    pairContraction x y (a + b) = pairContraction x y a + pairContraction x y b := by
  simp only [pairContraction, holoInterior_add, antiInterior_add, smul_add]

theorem pairContraction_csmul {n : ℕ} (x y : W) (c : ℂ) (a : W [⋀^Fin (n + 2)]→L[ℝ] ℂ) :
    pairContraction x y (c • a) = c • pairContraction x y a := by
  rw [pairContraction, holoInterior_csmul, antiInterior_csmul, smul_comm (-2 * Complex.I) c]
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
/-- Koszul rule for `holoInterior` on `leftWedge ξ a` when `ξ` is complex-linear. -/
theorem holoInterior_leftWedge_holo {n : ℕ} (ξ : W →L[ℝ] ℂ)
    (hξ : ∀ z, ξ (Complex.I • z) = Complex.I * ξ z)
    (a : W [⋀^Fin (n + 1)]→L[ℝ] ℂ) (z : W) :
    holoInterior z (leftWedge ξ a) + leftWedge ξ (holoInterior z a) = ξ z • a := by
  have hW : leftWedge ξ (holoInterior z a) =
      (1 / 2 : ℂ) • (leftWedge ξ (a.curryLeft z) -
        Complex.I • leftWedge ξ (a.curryLeft (Complex.I • z))) := by
    rw [← leftWedgeCLM_apply, holoInterior, map_smul, map_sub, map_smul,
      leftWedgeCLM_apply, leftWedgeCLM_apply]
  have hhalf : holoInterior z (leftWedge ξ a) + leftWedge ξ (holoInterior z a) =
      (1 / 2 : ℂ) • (((leftWedge ξ a).curryLeft z -
          Complex.I • (leftWedge ξ a).curryLeft (Complex.I • z)) +
        (leftWedge ξ (a.curryLeft z) -
          Complex.I • leftWedge ξ (a.curryLeft (Complex.I • z)))) := by
    rw [holoInterior, hW, smul_add]
  rw [hhalf]
  have hsum : ((leftWedge ξ a).curryLeft z -
        Complex.I • (leftWedge ξ a).curryLeft (Complex.I • z)) +
      (leftWedge ξ (a.curryLeft z) -
        Complex.I • leftWedge ξ (a.curryLeft (Complex.I • z))) =
      ξ z • a - Complex.I • (ξ (Complex.I • z) • a) := by
    calc _ = ((leftWedge ξ a).curryLeft z + leftWedge ξ (a.curryLeft z)) -
            Complex.I • ((leftWedge ξ a).curryLeft (Complex.I • z) +
              leftWedge ξ (a.curryLeft (Complex.I • z))) := by
          rw [smul_add]; abel
      _ = _ := by rw [leftWedge_curryLeft, leftWedge_curryLeft]
  rw [hsum, hξ]
  ext u
  simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply, smul_eq_mul]
  ring_nf; rw [Complex.I_sq]; ring

omit [IsScalarTower ℝ ℂ W] in
/-- Base case `n = 0` of `holoInterior_leftWedge_holo`. -/
theorem holoInterior_leftWedge_holo_zero (ξ : W →L[ℝ] ℂ)
    (hξ : ∀ z, ξ (Complex.I • z) = Complex.I * ξ z) (a : W [⋀^Fin 0]→L[ℝ] ℂ) (z : W) :
    holoInterior z (leftWedge ξ a) = ξ z • a := by
  ext v
  have hv : v = Fin.elim0 := funext fun i => Fin.elim0 i
  subst hv
  simp only [holoInterior, ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply, leftWedge_apply, smul_eq_mul]
  rw [Fin.sum_univ_one, Fin.sum_univ_one]
  have hr1 : (0 : Fin 1).removeNth (Matrix.vecCons z Fin.elim0) = Fin.elim0 :=
    funext fun i => Fin.elim0 i
  have hr2 : (0 : Fin 1).removeNth (Matrix.vecCons (Complex.I • z) Fin.elim0) = Fin.elim0 :=
    funext fun i => Fin.elim0 i
  simp only [Fin.val_zero, pow_zero, one_smul, Matrix.cons_val_zero, hr1, hr2, hξ]
  ring_nf; rw [Complex.I_sq]; ring

omit [IsScalarTower ℝ ℂ W] in
/-- Koszul rule for `holoInterior` on `leftWedge ξ a` when `ξ` is conjugate-linear. -/
theorem holoInterior_leftWedge_anti {n : ℕ} (ξ : W →L[ℝ] ℂ)
    (hξ : ∀ z, ξ (Complex.I • z) = -Complex.I * ξ z)
    (a : W [⋀^Fin (n + 1)]→L[ℝ] ℂ) (z : W) :
    holoInterior z (leftWedge ξ a) = - leftWedge ξ (holoInterior z a) := by
  have hW : leftWedge ξ (holoInterior z a) =
      (1 / 2 : ℂ) • (leftWedge ξ (a.curryLeft z) -
        Complex.I • leftWedge ξ (a.curryLeft (Complex.I • z))) := by
    rw [← leftWedgeCLM_apply, holoInterior, map_smul, map_sub, map_smul,
      leftWedgeCLM_apply, leftWedgeCLM_apply]
  apply eq_neg_of_add_eq_zero_left
  have hhalf : holoInterior z (leftWedge ξ a) + leftWedge ξ (holoInterior z a) =
      (1 / 2 : ℂ) • (((leftWedge ξ a).curryLeft z -
          Complex.I • (leftWedge ξ a).curryLeft (Complex.I • z)) +
        (leftWedge ξ (a.curryLeft z) -
          Complex.I • leftWedge ξ (a.curryLeft (Complex.I • z)))) := by
    rw [holoInterior, hW, smul_add]
  rw [hhalf]
  have hsum : ((leftWedge ξ a).curryLeft z -
        Complex.I • (leftWedge ξ a).curryLeft (Complex.I • z)) +
      (leftWedge ξ (a.curryLeft z) -
        Complex.I • leftWedge ξ (a.curryLeft (Complex.I • z))) =
      ξ z • a - Complex.I • (ξ (Complex.I • z) • a) := by
    calc _ = ((leftWedge ξ a).curryLeft z + leftWedge ξ (a.curryLeft z)) -
            Complex.I • ((leftWedge ξ a).curryLeft (Complex.I • z) +
              leftWedge ξ (a.curryLeft (Complex.I • z))) := by
          rw [smul_add]; abel
      _ = _ := by rw [leftWedge_curryLeft, leftWedge_curryLeft]
  rw [hsum, hξ]
  ext u
  change (1 / 2 : ℂ) * (ξ z * a u - Complex.I * (-Complex.I * ξ z * a u)) = 0
  ring_nf; rw [Complex.I_sq]; ring

omit [IsScalarTower ℝ ℂ W] in
theorem holoInterior_leftWedge_anti_zero (ξ : W →L[ℝ] ℂ)
    (hξ : ∀ z, ξ (Complex.I • z) = -Complex.I * ξ z) (a : W [⋀^Fin 0]→L[ℝ] ℂ) (z : W) :
    holoInterior z (leftWedge ξ a) = 0 := by
  ext v
  have hv : v = Fin.elim0 := funext fun i => Fin.elim0 i
  subst hv
  change (holoInterior z (leftWedge ξ a)) Fin.elim0 = 0
  simp only [holoInterior, ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply, leftWedge_apply, smul_eq_mul]
  rw [Fin.sum_univ_one, Fin.sum_univ_one]
  have hr1 : (0 : Fin 1).removeNth (Matrix.vecCons z Fin.elim0) = Fin.elim0 :=
    funext fun i => Fin.elim0 i
  have hr2 : (0 : Fin 1).removeNth (Matrix.vecCons (Complex.I • z) Fin.elim0) = Fin.elim0 :=
    funext fun i => Fin.elim0 i
  simp only [Fin.val_zero, pow_zero, one_smul, Matrix.cons_val_zero, hr1, hr2, hξ]
  ring_nf; rw [Complex.I_sq]; ring

omit [IsScalarTower ℝ ℂ W] in
/-- Koszul rule for `antiInterior` on `leftWedge ξ a` when `ξ` is conjugate-linear. -/
theorem antiInterior_leftWedge_anti {n : ℕ} (ξ : W →L[ℝ] ℂ)
    (hξ : ∀ z, ξ (Complex.I • z) = -Complex.I * ξ z)
    (a : W [⋀^Fin (n + 1)]→L[ℝ] ℂ) (z : W) :
    antiInterior z (leftWedge ξ a) + leftWedge ξ (antiInterior z a) = ξ z • a := by
  have hW : leftWedge ξ (antiInterior z a) =
      (1 / 2 : ℂ) • (leftWedge ξ (a.curryLeft z) +
        Complex.I • leftWedge ξ (a.curryLeft (Complex.I • z))) := by
    rw [← leftWedgeCLM_apply, antiInterior, map_smul, map_add, map_smul,
      leftWedgeCLM_apply, leftWedgeCLM_apply]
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
  simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply, smul_eq_mul]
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

omit [IsScalarTower ℝ ℂ W] in
theorem antiInterior_leftWedge_anti_zero (ξ : W →L[ℝ] ℂ)
    (hξ : ∀ z, ξ (Complex.I • z) = -Complex.I * ξ z) (a : W [⋀^Fin 0]→L[ℝ] ℂ) (z : W) :
    antiInterior z (leftWedge ξ a) = ξ z • a := by
  ext v
  have hv : v = Fin.elim0 := funext fun i => Fin.elim0 i
  subst hv
  simp only [antiInterior, ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply, leftWedge_apply, smul_eq_mul]
  rw [Fin.sum_univ_one, Fin.sum_univ_one]
  have hr1 : (0 : Fin 1).removeNth (Matrix.vecCons z Fin.elim0) = Fin.elim0 :=
    funext fun i => Fin.elim0 i
  have hr2 : (0 : Fin 1).removeNth (Matrix.vecCons (Complex.I • z) Fin.elim0) = Fin.elim0 :=
    funext fun i => Fin.elim0 i
  simp only [Fin.val_zero, pow_zero, one_smul, Matrix.cons_val_zero, hr1, hr2, hξ]
  ring_nf; rw [Complex.I_sq]; ring

def holoR (φ : W →L[ℂ] ℂ) : W →L[ℝ] ℂ := φ.restrictScalars ℝ
def antiR (ψ : W →L[ℂ] ℂ) : W →L[ℝ] ℂ :=
  Complex.conjCLE.toContinuousLinearMap.comp (ψ.restrictScalars ℝ)

private theorem holoR_I (φ : W →L[ℂ] ℂ) (z : W) :
    holoR φ (Complex.I • z) = Complex.I * holoR φ z := by
  change φ (Complex.I • z) = Complex.I * φ z
  rw [φ.map_smul, smul_eq_mul]

private theorem antiR_I (ψ : W →L[ℂ] ℂ) (z : W) :
    antiR ψ (Complex.I • z) = -Complex.I * antiR ψ z := by
  change starRingEnd ℂ (ψ (Complex.I • z)) = -Complex.I * starRingEnd ℂ (ψ z)
  rw [ψ.map_smul, smul_eq_mul, map_mul, Complex.conj_I]

def antiWedge : (q : ℕ) → (Fin q → (W →L[ℂ] ℂ)) → W [⋀^Fin q]→L[ℝ] ℂ
  | 0, _ => unitCov0 W
  | q + 1, ψ => leftWedge (antiR (ψ 0)) (antiWedge q (ψ ∘ Fin.succ))

def holOnAnti :
    (p : ℕ) → (q : ℕ) → (Fin p → (W →L[ℂ] ℂ)) → (Fin q → (W →L[ℂ] ℂ)) →
      W [⋀^Fin (q + p)]→L[ℝ] ℂ
  | 0, q, _, ψ => antiWedge q ψ
  | p + 1, q, φ, ψ => leftWedge (holoR (φ 0)) (holOnAnti p q (φ ∘ Fin.succ) ψ)

omit [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] in
private theorem leftWedge_zero_cov {n : ℕ} (ξ : W →L[ℝ] ℂ) :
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

private theorem holoInterior_antiWedge :
    ∀ (q : ℕ) (ψ : Fin (q + 1) → (W →L[ℂ] ℂ)) (y : W),
      holoInterior y (antiWedge (q + 1) ψ) = 0
  | 0, ψ, y => holoInterior_leftWedge_anti_zero (antiR (ψ 0)) (antiR_I (ψ 0)) _ y
  | q + 1, ψ, y => by
      change holoInterior y (leftWedge (antiR (ψ 0)) (antiWedge (q + 1) (ψ ∘ Fin.succ))) = 0
      rw [holoInterior_leftWedge_anti (antiR (ψ 0)) (antiR_I (ψ 0)),
        holoInterior_antiWedge q (ψ ∘ Fin.succ) y, leftWedge_zero_cov, neg_zero]

private theorem holoInterior_holOnAnti :
    ∀ (p q : ℕ) (φ : Fin (p + 1) → (W →L[ℂ] ℂ)) (ψ : Fin q → (W →L[ℂ] ℂ)) (y : W),
      holoInterior y (holOnAnti (p + 1) q φ ψ) =
        ∑ r : Fin (p + 1), ((-1 : ℂ) ^ r.1 * φ r y) • holOnAnti p q (φ ∘ r.succAbove) ψ
  | 0, 0, φ, ψ, y => by
      rw [Fin.sum_univ_one]
      simpa [holOnAnti, holoR] using
        holoInterior_leftWedge_holo_zero (holoR (φ 0)) (holoR_I (φ 0)) (antiWedge 0 ψ) y
  | 0, q + 1, φ, ψ, y => by
      rw [Fin.sum_univ_one]
      change holoInterior y (leftWedge (holoR (φ 0)) (antiWedge (q + 1) ψ)) = _
      have hk := holoInterior_leftWedge_holo (holoR (φ 0)) (holoR_I (φ 0)) (antiWedge (q + 1) ψ) y
      rw [holoInterior_antiWedge q ψ y, leftWedge_zero_cov, add_zero] at hk
      simpa [holOnAnti, holoR] using hk
  | p + 1, q, φ, ψ, y => by
      change holoInterior y (leftWedge (holoR (φ 0)) (holOnAnti (p + 1) q (φ ∘ Fin.succ) ψ)) = _
      have hk := holoInterior_leftWedge_holo (holoR (φ 0)) (holoR_I (φ 0))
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

private theorem antiInterior_antiWedge :
    ∀ (q : ℕ) (ψ : Fin (q + 1) → (W →L[ℂ] ℂ)) (x : W),
      antiInterior x (antiWedge (q + 1) ψ) =
        ∑ s : Fin (q + 1), ((-1 : ℂ) ^ s.1 * starRingEnd ℂ (ψ s x)) •
          antiWedge q (ψ ∘ s.succAbove)
  | 0, ψ, x => by
      rw [Fin.sum_univ_one]
      simpa [antiWedge, antiR] using
        antiInterior_leftWedge_anti_zero (antiR (ψ 0)) (antiR_I (ψ 0)) (unitCov0 W) x
  | q + 1, ψ, x => by
      change antiInterior x (leftWedge (antiR (ψ 0)) (antiWedge (q + 1) (ψ ∘ Fin.succ))) = _
      have hk := antiInterior_leftWedge_anti (antiR (ψ 0)) (antiR_I (ψ 0))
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

private theorem antiInterior_holOnAnti :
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
      rw [leftWedge_comm, leftWedge_antiR_holOnAnti p q η (φ ∘ Fin.succ) ψ, leftWedge_csmul_cov,
        leftWedge_cast_cov (by omega : q + 1 + p = q + p + 1), pow_succ, mul_neg, mul_one]
      ext u
      simp [holOnAnti, ContinuousAlternatingMap.smul_apply]

theorem decomposableStrongClass_covector
    [FiniteDimensional ℝ W] (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    ∀ (k : ℕ) (ℓ : Fin k → (W →L[ℂ] ℂ)),
      (torusDeRhamEquiv Λ (2 * k)).symm (decomposableStrongClass Λ k ℓ) = biWedge k ℓ ℓ
  | 0, _ => by
      change (torusDeRhamEquiv Λ 0).symm
        (torusDeRhamEquiv Λ 0 (ContinuousAlternatingMap.constOfIsEmpty ℝ W (Fin 0) 1)) = _
      rw [LinearEquiv.symm_apply_apply]
      simp [biWedge, holOnAnti, antiWedge, unitCov0]
  | k + 1, ℓ => by
      have ih := decomposableStrongClass_covector Λ k (ℓ ∘ Fin.succ)
      have h2k : 2 + 2 * k = 2 * (k + 1) := by omega
      change (torusDeRhamEquiv Λ (2 * (k + 1))).symm
        (cast (congrArg (TorusDeRhamCohomology Λ) h2k)
          (torusCupProduct Λ 2 (2 * k)
            (torusDeRhamEquiv Λ 2 (elementaryPositive11Covector (ℓ 0)))
            (decomposableStrongClass Λ k (ℓ ∘ Fin.succ)))) = _
      rw [cohom_symm_cast Λ h2k, torusCupProduct, LinearEquiv.symm_apply_apply,
        LinearEquiv.symm_apply_apply, ih]
      simp only [elementaryPositive11Covector, biWedge]
      rw [wedgeCovector_csmul_left, wedgeCovector_csmul_right, covector_cast_csmul h2k,
        covector_cast_csmul h2k]
      have hEq1 : k + k = 2 * k := by omega
      have hwedge :
          cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) h2k)
            (wedgeCovector
              (leftWedge (holoR (ℓ 0)) (leftWedge (antiR (ℓ 0)) (unitCov0 W)))
              (cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) hEq1)
                (holOnAnti k k (ℓ ∘ Fin.succ) (ℓ ∘ Fin.succ)))) =
          (-1 : ℂ) ^ k •
            cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ)
              (by omega : (k + 1) + (k + 1) = 2 * (k + 1)))
              (holOnAnti (k + 1) (k + 1) ℓ ℓ) := by
        have hstep1 :
            cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) (Nat.add_comm 2 (2 * k)))
              (wedgeCovector
                (leftWedge (holoR (ℓ 0)) (leftWedge (antiR (ℓ 0)) (unitCov0 W)))
                (cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) hEq1)
                  (holOnAnti k k (ℓ ∘ Fin.succ) (ℓ ∘ Fin.succ)))) =
            leftWedge (holoR (ℓ 0)) (leftWedge (antiR (ℓ 0))
              (cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) hEq1)
                (holOnAnti k k (ℓ ∘ Fin.succ) (ℓ ∘ Fin.succ)))) :=
          wedgeCovector_leftWedge_pair _ _ _
        have hstep2 :
            cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) h2k)
              (wedgeCovector
                (leftWedge (holoR (ℓ 0)) (leftWedge (antiR (ℓ 0)) (unitCov0 W)))
                (cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) hEq1)
                  (holOnAnti k k (ℓ ∘ Fin.succ) (ℓ ∘ Fin.succ)))) =
            cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) (by omega : 2 * k + 2 = 2 * (k + 1)))
              (leftWedge (holoR (ℓ 0)) (leftWedge (antiR (ℓ 0))
                (cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) hEq1)
                  (holOnAnti k k (ℓ ∘ Fin.succ) (ℓ ∘ Fin.succ))))) := by
          rw [← hstep1, covector_cast_cast (Nat.add_comm 2 (2 * k))
            (by omega : 2 * k + 2 = 2 * (k + 1))]
        rw [hstep2, leftWedge_cast_cov hEq1,
          leftWedge_cast_cov (congrArg (· + 1) hEq1),
          covector_cast_cast (congrArg (· + 1) (congrArg (· + 1) hEq1))
            (by omega : 2 * k + 2 = 2 * (k + 1))]
        have hcons : Fin.cons (ℓ 0) (ℓ ∘ Fin.succ) = ℓ := Fin.cons_self_tail ℓ
        have hcomm := leftWedge_antiR_holOnAnti k k (ℓ 0) (ℓ ∘ Fin.succ) (ℓ ∘ Fin.succ)
        rw [hcons] at hcomm
        rw [hcomm, leftWedge_csmul_cov,
          leftWedge_cast_cov (by omega : k + 1 + k = k + k + 1),
          covector_cast_csmul (by omega : k + k + 1 + 1 = 2 * (k + 1)),
          covector_cast_cast (congrArg (· + 1) (by omega : k + 1 + k = k + k + 1))
            (by omega : k + k + 1 + 1 = 2 * (k + 1))]
        rfl
      change (Complex.I / 2 : ℂ) •
          (((-1 : ℂ) ^ (k * (k - 1) / 2) * (Complex.I / 2 : ℂ) ^ k) •
            cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) h2k)
              (wedgeCovector
                (leftWedge (holoR (ℓ 0)) (leftWedge (antiR (ℓ 0)) (unitCov0 W)))
                (cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) hEq1)
                  (holOnAnti k k (ℓ ∘ Fin.succ) (ℓ ∘ Fin.succ))))) = _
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
      simp [iterPairContraction, biWedge, holOnAnti, antiWedge, unitCov0]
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
          holoInterior (y 0)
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

/-! ### 3. Real `(k, k)` Hodge type and `StrongPositiveCone Λ k ⊆ SemiPositiveCone Λ k` -/

section RealHodgeAndSemiPositive

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
  [IsScalarTower ℝ ℂ W]

theorem isRealHodgeType_zero (Λ : Submodule ℤ W) [DiscreteTopology Λ] (k : ℕ) :
    IsRealHodgeTypeClass Λ k 0 :=
  ⟨(torusPureClasses Λ k).zero_mem, map_zero (torusConjCohom Λ)⟩

theorem isRealHodgeType_add (Λ : Submodule ℤ W) [DiscreteTopology Λ] (k : ℕ)
    {α β : TorusDeRhamCohomology Λ (2 * k)}
    (hα : IsRealHodgeTypeClass Λ k α) (hβ : IsRealHodgeTypeClass Λ k β) :
    IsRealHodgeTypeClass Λ k (α + β) :=
  ⟨(torusPureClasses Λ k).add_mem hα.1 hβ.1, by rw [map_add, hα.2, hβ.2]⟩

theorem isRealHodgeType_neg (Λ : Submodule ℤ W) [DiscreteTopology Λ] (k : ℕ)
    {α : TorusDeRhamCohomology Λ (2 * k)} (hα : IsRealHodgeTypeClass Λ k α) :
    IsRealHodgeTypeClass Λ k (-α) :=
  ⟨(torusPureClasses Λ k).neg_mem hα.1, by rw [map_neg, hα.2]⟩

theorem isRealHodgeType_sub (Λ : Submodule ℤ W) [DiscreteTopology Λ] (k : ℕ)
    {α β : TorusDeRhamCohomology Λ (2 * k)}
    (hα : IsRealHodgeTypeClass Λ k α) (hβ : IsRealHodgeTypeClass Λ k β) :
    IsRealHodgeTypeClass Λ k (α - β) :=
  ⟨(torusPureClasses Λ k).sub_mem hα.1 hβ.1, by rw [map_sub, hα.2, hβ.2]⟩

theorem isRealHodgeType_real_smul (Λ : Submodule ℤ W) [DiscreteTopology Λ] (k : ℕ)
    (r : ℝ) {α : TorusDeRhamCohomology Λ (2 * k)} (hα : IsRealHodgeTypeClass Λ k α) :
    IsRealHodgeTypeClass Λ k ((r : ℂ) • α) :=
  ⟨(torusPureClasses Λ k).smul_mem (r : ℂ) hα.1, by
    rw [map_smulₛₗ, Complex.conj_ofReal, hα.2]⟩

theorem isRealHodgeType_sum {ι : Type*} (Λ : Submodule ℤ W) [DiscreteTopology Λ] (k : ℕ)
    (s : Finset ι) (f : ι → TorusDeRhamCohomology Λ (2 * k))
    (hf : ∀ i ∈ s, IsRealHodgeTypeClass Λ k (f i)) :
    IsRealHodgeTypeClass Λ k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isRealHodgeType_zero]
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact isRealHodgeType_add Λ k (hf i (Finset.mem_insert_self i s))
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

omit [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] in
private theorem removeNth_rotateSlots {n : ℕ} (i : Fin (n + 1)) (v : Fin (n + 1) → W) (t : ℝ) :
    i.removeNth (rotateSlots v t) = rotateSlots (i.removeNth v) t := by
  funext j; simp [Fin.removeNth, rotateSlots]

private theorem holoR_exp_smul (φ : W →L[ℂ] ℂ) (t : ℝ) (z : W) :
    holoR φ (Complex.exp (t • Complex.I) • z) = Complex.exp (t • Complex.I) * holoR φ z := by
  change φ (Complex.exp (t • Complex.I) • z) = _
  rw [φ.map_smul, smul_eq_mul]
  rfl

private theorem antiR_exp_smul (ψ : W →L[ℂ] ℂ) (t : ℝ) (z : W) :
    antiR ψ (Complex.exp (t • Complex.I) • z) = Complex.exp (-(t • Complex.I)) * antiR ψ z := by
  change starRingEnd ℂ (ψ (Complex.exp (t • Complex.I) • z)) = _
  rw [ψ.map_smul, smul_eq_mul, map_mul, ← Complex.exp_conj]
  have hconj : starRingEnd ℂ (t • Complex.I) = -(t • Complex.I) := by
    apply Complex.ext <;> simp
  rw [hconj]
  rfl

private theorem antiWedge_rotateSlots :
    ∀ (q : ℕ) (ψ : Fin q → (W →L[ℂ] ℂ)) (v : Fin q → W) (t : ℝ),
      antiWedge q ψ (rotateSlots v t) =
        Complex.exp (-(q : ℂ) * (t • Complex.I)) * antiWedge q ψ v
  | 0, _, _, _ => by simp [antiWedge, unitCov0]
  | q + 1, ψ, v, t => by
      simp only [antiWedge, leftWedge_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show rotateSlots v t i = Complex.exp (t • Complex.I) • v i from rfl,
        antiR_exp_smul, removeNth_rotateSlots,
        antiWedge_rotateSlots q (ψ ∘ Fin.succ) (i.removeNth v) t]
      have hexp : Complex.exp (-(t • Complex.I)) * Complex.exp (-(q : ℂ) * (t • Complex.I)) =
          Complex.exp (-((q + 1 : ℕ) : ℂ) * (t • Complex.I)) := by
        rw [← Complex.exp_add]
        congr 1; push_cast; ring
      simp only [zsmul_eq_mul]
      rw [← hexp]
      ring

private theorem holOnAnti_rotateSlots :
    ∀ (p q : ℕ) (φ : Fin p → (W →L[ℂ] ℂ)) (ψ : Fin q → (W →L[ℂ] ℂ))
      (v : Fin (q + p) → W) (t : ℝ),
      holOnAnti p q φ ψ (rotateSlots v t) =
        Complex.exp (((p : ℂ) - (q : ℂ)) * (t • Complex.I)) * holOnAnti p q φ ψ v
  | 0, q, _, ψ, v, t => by
      simpa [holOnAnti] using antiWedge_rotateSlots q ψ v t
  | p + 1, q, φ, ψ, v, t => by
      simp only [holOnAnti, leftWedge_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show rotateSlots v t i = Complex.exp (t • Complex.I) • v i from rfl,
        holoR_exp_smul, removeNth_rotateSlots,
        holOnAnti_rotateSlots p q (φ ∘ Fin.succ) ψ (i.removeNth v) t]
      have hexp : Complex.exp (t • Complex.I) *
            Complex.exp (((p : ℂ) - (q : ℂ)) * (t • Complex.I)) =
          Complex.exp ((((p + 1 : ℕ) : ℂ) - (q : ℂ)) * (t • Complex.I)) := by
        rw [← Complex.exp_add]
        congr 1; push_cast; ring
      simp only [zsmul_eq_mul]
      rw [← hexp]
      ring

theorem biWedge_rotateSlots (k : ℕ) (φ ψ : Fin k → (W →L[ℂ] ℂ))
    (v : Fin (2 * k) → W) (t : ℝ) :
    biWedge k φ ψ (rotateSlots v t) = biWedge k φ ψ v := by
  have hEq : k + k = 2 * k := by omega
  simp only [biWedge, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rw [covector_cast_apply hEq, covector_cast_apply hEq]
  have hrot : rotateSlots v t ∘ finCongr hEq = rotateSlots (v ∘ finCongr hEq) t := rfl
  rw [hrot, holOnAnti_rotateSlots, sub_self, zero_mul, Complex.exp_zero, one_mul]

theorem biWedge_mem_torusPureClasses [FiniteDimensional ℝ W]
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (k : ℕ) (φ ψ : Fin k → (W →L[ℂ] ℂ)) :
    torusDeRhamEquiv Λ (2 * k) (biWedge k φ ψ) ∈ torusPureClasses Λ k := by
  refine (torusDeRham_type_iff_constant Λ (⟨k, by omega⟩ : Fin (2 * k + 1)) _).mpr ?_
  rw [LinearEquiv.symm_apply_apply, hodgeWeight_iff_rotationCharacter]
  intro v t
  have hw : weight (2 * k) k = 0 := by
    simp only [weight]; push_cast; ring
  change biWedge k φ ψ (rotateSlots v t) = Complex.exp (t • weight (2 * k) k) * biWedge k φ ψ v
  rw [hw, smul_zero, Complex.exp_zero, one_mul]
  exact biWedge_rotateSlots k φ ψ v t

private theorem conj_elementaryPositive11Covector_apply
    (φ : W →L[ℂ] ℂ) (v : Fin 2 → W) :
    starRingEnd ℂ (elementaryPositive11Covector φ v) = elementaryPositive11Covector φ v := by
  obtain ⟨x, y, rfl⟩ : ∃ x y : W, v = ![x, y] :=
    ⟨v 0, v 1, by ext i; fin_cases i <;> rfl⟩
  rw [elementaryPositive11Covector_apply_pair]
  simp only [map_mul, map_div₀, Complex.conj_I, map_ofNat, map_sub,
    RingHomCompTriple.comp_apply, RingHom.id_apply]
  ring

omit [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] in
private theorem conj_wedgeCovector_apply {k l : ℕ}
    (a : W [⋀^Fin k]→L[ℝ] ℂ) (b : W [⋀^Fin l]→L[ℝ] ℂ)
    (ha : ∀ u, starRingEnd ℂ (a u) = a u) (hb : ∀ w, starRingEnd ℂ (b w) = b w)
    (v : Fin (k + l) → W) :
    starRingEnd ℂ (wedgeCovector a b v) = wedgeCovector a b v := by
  classical
  change starRingEnd ℂ (wedgeAlt a b v) = wedgeAlt a b v
  simp only [wedgeAlt, LinearMap.compAlternatingMap_apply, AlternatingMap.domDomCongr_apply,
    AlternatingMap.domCoprod_apply, _root_.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  induction q using Quotient.inductionOn' with
  | _ σ =>
    simp only [AlternatingMap.domCoprod.summand_mk'', _root_.smul_apply,
      MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply, map_zsmul_unit,
      LinearMap.mul'_apply, Function.comp_apply]
    congr 1
    rw [map_mul]
    exact congrArg₂ (· * ·) (ha _) (hb _)

private theorem conj_decomposableStrongClass_covector_apply
    [FiniteDimensional ℝ W] (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    ∀ (k : ℕ) (ℓ : Fin k → (W →L[ℂ] ℂ)) (v : Fin (2 * k) → W),
      starRingEnd ℂ (((torusDeRhamEquiv Λ (2 * k)).symm (decomposableStrongClass Λ k ℓ)) v) =
        ((torusDeRhamEquiv Λ (2 * k)).symm (decomposableStrongClass Λ k ℓ)) v
  | 0, ℓ, v => by
      have h0 : (torusDeRhamEquiv Λ 0).symm (decomposableStrongClass Λ 0 ℓ) =
          ContinuousAlternatingMap.constOfIsEmpty ℝ W (Fin 0) 1 :=
        (torusDeRhamEquiv Λ 0).symm_apply_apply _
      rw [h0]
      simp
  | k + 1, ℓ, v => by
      have h2k : 2 + 2 * k = 2 * (k + 1) := by omega
      have hstep : ((torusDeRhamEquiv Λ (2 * (k + 1))).symm
          (decomposableStrongClass Λ (k + 1) ℓ)) v =
          wedgeCovector (elementaryPositive11Covector (ℓ 0))
            ((torusDeRhamEquiv Λ (2 * k)).symm (decomposableStrongClass Λ k (ℓ ∘ Fin.succ)))
            (v ∘ finCongr h2k) := by
        change ((torusDeRhamEquiv Λ (2 * (k + 1))).symm
          (cast (congrArg (TorusDeRhamCohomology Λ) h2k)
            (torusCupProduct Λ 2 (2 * k)
              (torusDeRhamEquiv Λ 2 (elementaryPositive11Covector (ℓ 0)))
              (decomposableStrongClass Λ k (ℓ ∘ Fin.succ))))) v = _
        rw [cohom_symm_cast Λ h2k, torusCupProduct, LinearEquiv.symm_apply_apply,
          LinearEquiv.symm_apply_apply, covector_cast_apply h2k]
      rw [hstep]
      exact conj_wedgeCovector_apply _ _
        (conj_elementaryPositive11Covector_apply (ℓ 0))
        (conj_decomposableStrongClass_covector_apply Λ k (ℓ ∘ Fin.succ))
        (v ∘ finCongr h2k)

theorem decomposableStrongClass_isRealHodgeType
    [FiniteDimensional ℝ W] (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (k : ℕ) (ℓ : Fin k → (W →L[ℂ] ℂ)) :
    IsRealHodgeTypeClass Λ k (decomposableStrongClass Λ k ℓ) := by
  refine ⟨?_, ?_⟩
  · have hcov := decomposableStrongClass_covector Λ k ℓ
    rw [← (torusDeRhamEquiv Λ (2 * k)).apply_symm_apply (decomposableStrongClass Λ k ℓ), hcov]
    exact biWedge_mem_torusPureClasses Λ k ℓ ℓ
  · apply (torusDeRhamEquiv Λ (2 * k)).symm.injective
    ext v
    rw [torusDeRhamEquiv_symm_conj_apply]
    exact conj_decomposableStrongClass_covector_apply Λ k ℓ v

theorem strongPositive_isRealHodgeType
    [FiniteDimensional ℝ W] (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (k : ℕ) {α : TorusDeRhamCohomology Λ (2 * k)} (hα : α ∈ StrongPositiveCone Λ k) :
    IsRealHodgeTypeClass Λ k α := by
  obtain ⟨m, c, ℓ, _, rfl⟩ := hα
  exact isRealHodgeType_sum Λ k Finset.univ _ fun r _ =>
    isRealHodgeType_real_smul Λ k (c r) (decomposableStrongClass_isRealHodgeType Λ k (ℓ r))

/-- Universal inclusion `Strong^k(X) ⊆ Semi^k(X)` on any compact complex torus `ComplexTorus Λ`. -/
theorem strongPositive_subset_semiPositive
    [FiniteDimensional ℝ W] (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (k : ℕ) :
    StrongPositiveCone Λ k ⊆ SemiPositiveCone Λ k := by
  intro α hα
  refine ⟨strongPositive_isRealHodgeType Λ k hα, ?_⟩
  obtain ⟨m₀, d, ℓ, hd, rfl⟩ := hα
  intro m c u
  have hexpand :
      (∑ r : Fin m, ∑ s : Fin m,
        starRingEnd ℂ (c r) * c s *
          iterPairContraction k (u r) (u s)
            ((torusDeRhamEquiv Λ (2 * k)).symm
              (∑ p : Fin m₀, (d p : ℂ) • decomposableStrongClass Λ k (ℓ p)))) =
      ∑ p : Fin m₀, (d p : ℂ) *
        (starRingEnd ℂ (∑ r : Fin m, c r * Matrix.det (fun i j : Fin k => ℓ p i (u r j))) *
          (∑ s : Fin m, c s * Matrix.det (fun i j : Fin k => ℓ p i (u s j)))) := by
    simp only [map_sum, LinearEquiv.map_smul, iterPairContraction_sum, iterPairContraction_csmul,
      iterPairContraction_decomposableStrongClass]
    trans ∑ r : Fin m, ∑ s : Fin m, ∑ p : Fin m₀,
        starRingEnd ℂ (c r) * c s *
          ((d p : ℂ) * (starRingEnd ℂ (Matrix.det (fun i j : Fin k => ℓ p i (u r j))) *
            Matrix.det (fun i j : Fin k => ℓ p i (u s j))))
    · refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
    · rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext r; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Finset.sum_mul, Finset.mul_sum, map_mul]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      ring
  rw [hexpand, Complex.re_sum]
  refine Finset.sum_nonneg fun p _ => ?_
  let Z : ℂ := ∑ s : Fin m, c s * Matrix.det (fun i j : Fin k => ℓ p i (u s j))
  change 0 ≤ ((d p : ℂ) * (starRingEnd ℂ Z * Z)).re
  have hre : ((d p : ℂ) * (starRingEnd ℂ Z * Z)).re = d p * (Z.re * Z.re + Z.im * Z.im) := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [hre]
  exact mul_nonneg (hd p) (add_nonneg (mul_self_nonneg Z.re) (mul_self_nonneg Z.im))

end RealHodgeAndSemiPositive

/-! ### 4. Cup-product multilinearity, universal cone inclusions, and `h11Form` determinant sum -/

section CupMultilinearityAndCones

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
  [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W]

omit [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] in
theorem torusCupProduct_add_left (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (m n : ℕ) (α₁ α₂ : TorusDeRhamCohomology Λ m) (β : TorusDeRhamCohomology Λ n) :
    torusCupProduct Λ m n (α₁ + α₂) β =
      torusCupProduct Λ m n α₁ β + torusCupProduct Λ m n α₂ β := by
  simp only [torusCupProduct, map_add, wedgeCovector_add_left]

omit [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] in
theorem torusCupProduct_add_right (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (m n : ℕ) (α : TorusDeRhamCohomology Λ m) (β₁ β₂ : TorusDeRhamCohomology Λ n) :
    torusCupProduct Λ m n α (β₁ + β₂) =
      torusCupProduct Λ m n α β₁ + torusCupProduct Λ m n α β₂ := by
  simp only [torusCupProduct, map_add, wedgeCovector_add_right]

omit [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] in
theorem torusCupProduct_csmul_left (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (m n : ℕ) (c : ℂ) (α : TorusDeRhamCohomology Λ m) (β : TorusDeRhamCohomology Λ n) :
    torusCupProduct Λ m n (c • α) β = c • torusCupProduct Λ m n α β := by
  simp only [torusCupProduct, LinearEquiv.map_smul, wedgeCovector_csmul_left]

omit [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] in
theorem torusCupProduct_csmul_right (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (m n : ℕ) (c : ℂ) (α : TorusDeRhamCohomology Λ m) (β : TorusDeRhamCohomology Λ n) :
    torusCupProduct Λ m n α (c • β) = c • torusCupProduct Λ m n α β := by
  simp only [torusCupProduct, LinearEquiv.map_smul, wedgeCovector_csmul_right]

omit [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] in
theorem torusCupProduct_zero_left (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (m n : ℕ) (β : TorusDeRhamCohomology Λ n) :
    torusCupProduct Λ m n 0 β = 0 := by
  simp only [torusCupProduct, map_zero, wedgeCovector_zero_left]

omit [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] in
theorem torusCupProduct_zero_right (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (m n : ℕ) (α : TorusDeRhamCohomology Λ m) :
    torusCupProduct Λ m n α 0 = 0 := by
  simp only [torusCupProduct, map_zero, wedgeCovector_zero_right]

omit [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] in
theorem torusCupProduct_sum_left {ι : Type*}
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (m n : ℕ) (s : Finset ι) (f : ι → TorusDeRhamCohomology Λ m)
    (β : TorusDeRhamCohomology Λ n) :
    torusCupProduct Λ m n (∑ i ∈ s, f i) β = ∑ i ∈ s, torusCupProduct Λ m n (f i) β := by
  simp only [torusCupProduct, map_sum, wedgeCovector_sum_left]

omit [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] in
theorem torusCupProduct_sum_right {ι : Type*}
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (m n : ℕ) (α : TorusDeRhamCohomology Λ m)
    (s : Finset ι) (g : ι → TorusDeRhamCohomology Λ n) :
    torusCupProduct Λ m n α (∑ j ∈ s, g j) = ∑ j ∈ s, torusCupProduct Λ m n α (g j) := by
  simp only [torusCupProduct, map_sum, wedgeCovector_sum_right]

theorem decomposableStrongClass_one
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (ℓ : Fin 1 → (W →L[ℂ] ℂ)) :
    decomposableStrongClass Λ 1 ℓ = torusDeRhamEquiv Λ 2 (elementaryPositive11Covector (ℓ 0)) := by
  apply (torusDeRhamEquiv Λ 2).symm.injective
  have hcov := decomposableStrongClass_covector Λ 1 ℓ
  change (torusDeRhamEquiv Λ 2).symm (decomposableStrongClass Λ 1 ℓ) = biWedge 1 ℓ ℓ at hcov
  rw [hcov, LinearEquiv.symm_apply_apply]
  ext v
  obtain ⟨x, y, rfl⟩ : ∃ x y : W, v = ![x, y] :=
    ⟨v 0, v 1, by ext i; fin_cases i <;> rfl⟩
  simp only [biWedge, elementaryPositive11Covector]
  have hcast :
      cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) (by omega : 1 + 1 = 2 * 1))
        (holOnAnti 1 1 ℓ ℓ) =
      leftWedge (holoR (ℓ 0)) (leftWedge (antiR (ℓ 0)) (unitCov0 W)) := rfl
  rw [hcast]
  simp [holoR, antiR, unitCov0]

theorem strongPositiveCone_zero
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (k : ℕ) :
    (0 : TorusDeRhamCohomology Λ (2 * k)) ∈ StrongPositiveCone Λ k :=
  ⟨0, Fin.elim0, Fin.elim0, fun r => Fin.elim0 r, by simp⟩

theorem strongPositiveCone_real_smul
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (k : ℕ)
    {a : ℝ} (ha : 0 ≤ a) {α : TorusDeRhamCohomology Λ (2 * k)} (hα : α ∈ StrongPositiveCone Λ k) :
    (a : ℂ) • α ∈ StrongPositiveCone Λ k := by
  obtain ⟨m, c, ℓ, hc, rfl⟩ := hα
  refine ⟨m, fun r => a * c r, ℓ, fun r => mul_nonneg ha (hc r), ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Complex.ofReal_mul, smul_smul]

theorem strongPositiveCone_add
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (k : ℕ)
    {α β : TorusDeRhamCohomology Λ (2 * k)}
    (hα : α ∈ StrongPositiveCone Λ k) (hβ : β ∈ StrongPositiveCone Λ k) :
    α + β ∈ StrongPositiveCone Λ k := by
  obtain ⟨m₁, c₁, ℓ₁, hc₁, rfl⟩ := hα
  obtain ⟨m₂, c₂, ℓ₂, hc₂, rfl⟩ := hβ
  refine ⟨m₁ + m₂, Fin.append c₁ c₂, Fin.append ℓ₁ ℓ₂, ?_, ?_⟩
  · intro r
    exact Fin.addCases (m := m₁) (n := m₂) (motive := fun r => 0 ≤ Fin.append c₁ c₂ r)
      (fun i => by simpa [Fin.append_left] using hc₁ i)
      (fun j => by simpa [Fin.append_right] using hc₂ j) r
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]

theorem strongPositiveCone_sum {ι : Type*}
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (k : ℕ)
    (s : Finset ι) (f : ι → TorusDeRhamCohomology Λ (2 * k))
    (hf : ∀ i ∈ s, f i ∈ StrongPositiveCone Λ k) :
    (∑ i ∈ s, f i) ∈ StrongPositiveCone Λ k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [strongPositiveCone_zero]
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact strongPositiveCone_add Λ k (hf i (Finset.mem_insert_self i s))
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

omit [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W] in
theorem cohom_cast_sum {ι : Type*}
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (s : Finset ι) (f : ι → TorusDeRhamCohomology Λ m₁) :
    cast (congrArg (TorusDeRhamCohomology Λ) h) (∑ i ∈ s, f i) =
      ∑ i ∈ s, cast (congrArg (TorusDeRhamCohomology Λ) h) (f i) := by
  subst h; rfl

theorem strongPositive_one_cup_strongPositive
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (k : ℕ)
    {δ : TorusDeRhamCohomology Λ 2} {β : TorusDeRhamCohomology Λ (2 * k)}
    (hδ : δ ∈ StrongPositiveCone Λ 1) (hβ : β ∈ StrongPositiveCone Λ k) :
    cast (congrArg (TorusDeRhamCohomology Λ) (by omega : 2 + 2 * k = 2 * (k + 1)))
      (torusCupProduct Λ 2 (2 * k) δ β) ∈ StrongPositiveCone Λ (k + 1) := by
  have h2k : 2 + 2 * k = 2 * (k + 1) := by omega
  obtain ⟨m₁, c₁, ℓ₁, hc₁, rfl⟩ := hδ
  obtain ⟨m₂, c₂, ℓ₂, hc₂, rfl⟩ := hβ
  rw [torusCupProduct_sum_left, cohom_cast_sum Λ h2k]
  refine strongPositiveCone_sum Λ (k + 1) Finset.univ _ fun p _ => ?_
  rw [torusCupProduct_sum_right, cohom_cast_sum Λ h2k]
  refine strongPositiveCone_sum Λ (k + 1) Finset.univ _ fun q _ => ?_
  rw [torusCupProduct_csmul_left, torusCupProduct_csmul_right, smul_smul,
    cohom_cast_csmul Λ h2k, decomposableStrongClass_one Λ (ℓ₁ p), ← Complex.ofReal_mul]
  refine strongPositiveCone_real_smul Λ (k + 1) (mul_nonneg (hc₁ p) (hc₂ q)) ?_
  refine ⟨1, fun _ => 1, fun _ => Fin.cons (ℓ₁ p 0) (ℓ₂ q), fun _ => zero_le_one, ?_⟩
  rw [Fin.sum_univ_one]
  simp only [Complex.ofReal_one, one_smul]
  let L' : Fin (k + 1) → W →L[ℂ] ℂ := Fin.cons (ℓ₁ p 0) (ℓ₂ q)
  have h0 : L' 0 = ℓ₁ p 0 := rfl
  have hsucc : L' ∘ Fin.succ = ℓ₂ q := by funext j; rfl
  change _ = cast (congrArg (TorusDeRhamCohomology Λ) h2k)
    (torusCupProduct Λ 2 (2 * k)
      (torusDeRhamEquiv Λ 2 (elementaryPositive11Covector (L' 0)))
      (decomposableStrongClass Λ k (L' ∘ Fin.succ)))
  rw [h0, hsucc]

theorem torusIterCupProduct_mem_strongPositive
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    ∀ (k : ℕ) (δ : Fin k → TorusDeRhamCohomology Λ 2),
      (∀ j, δ j ∈ StrongPositiveCone Λ 1) →
        torusIterCupProduct Λ k δ ∈ StrongPositiveCone Λ k
  | 0, _, _ => ⟨1, fun _ => 1, fun _ => Fin.elim0, fun _ => zero_le_one, by
      rw [Fin.sum_univ_one]; simp [decomposableStrongClass, torusIterCupProduct]⟩
  | k + 1, δ, hδ =>
      strongPositive_one_cup_strongPositive Λ k (hδ 0)
        (torusIterCupProduct_mem_strongPositive Λ k (δ ∘ Fin.succ) fun j => hδ j.succ)

/-- Universal inclusion `Sym^k Psef¹_can(A^e) ⊆ Strong^k_can(A^e)`. -/
theorem symPsef1Canonical_subset_strongCanonical
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L) (e k : ℕ) :
    SymPsef1CanonicalCone L R e k ⊆ StrongCanonicalCone L R e k := by
  rintro α ⟨m, c, δ, hδ, rfl⟩
  refine ⟨?_, ⟨m, c, δ, fun r j => (hδ r).2 j |>.2, rfl⟩⟩
  exact strongPositiveCone_sum (powerLattice L e) k Finset.univ _ fun r _ =>
    strongPositiveCone_real_smul (powerLattice L e) k (hδ r).1
      (torusIterCupProduct_mem_strongPositive (powerLattice L e) k (δ r)
        fun j => (hδ r).2 j |>.1)

/-- Universal inclusion `Strong^k_can(A^e) ⊆ Semi^k_can(A^e)`. -/
theorem strongCanonical_subset_semiCanonical
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L) (e k : ℕ) :
    StrongCanonicalCone L R e k ⊆ SemiCanonicalCone L R e k := by
  rintro α ⟨hStrong, hCan⟩
  exact ⟨strongPositive_subset_semiPositive (powerLattice L e) k hStrong, hCan⟩

/-- `ℂ`-linear span of elementary `(1, 1)`-classes `[elementaryPositive11Covector φ]` in
`H^2_{dR}(ComplexTorus Λ)`. -/
def elem11Span (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    Submodule ℂ (TorusDeRhamCohomology Λ 2) :=
  Submodule.span ℂ
    (Set.range fun φ : W →L[ℂ] ℂ => torusDeRhamEquiv Λ 2 (elementaryPositive11Covector φ))

/-- `ℝ`-linear span of elementary `(1, 1)`-classes `[elementaryPositive11Covector φ]` in
`H^2_{dR}(ComplexTorus Λ)`. -/
def realElem11Span (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    Submodule ℝ (TorusDeRhamCohomology Λ 2) :=
  Submodule.span ℝ
    (Set.range fun φ : W →L[ℂ] ℂ => torusDeRhamEquiv Λ 2 (elementaryPositive11Covector φ))

theorem realElem11Span_le_elem11Span
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {δ : TorusDeRhamCohomology Λ 2} (hδ : δ ∈ realElem11Span Λ) :
    δ ∈ elem11Span Λ := by
  refine Submodule.span_induction ?_ (elem11Span Λ).zero_mem
    (fun _ _ _ _ => (elem11Span Λ).add_mem)
    (fun r a _ ha => by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
      exact (elem11Span Λ).smul_mem (r : ℂ) ha) hδ
  intro x hx
  exact Submodule.subset_span hx

/-- Degree-`(1, 1)` Hermitian pairing `H_δ(x, y)` associated to `δ ∈ H^2_{dR}(ComplexTorus Λ)`. -/
def h11Form (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (δ : TorusDeRhamCohomology Λ 2) (x y : W) : ℂ :=
  iterPairContraction 1 ![x] ![y] ((torusDeRhamEquiv Λ 2).symm δ)

theorem h11Form_add (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (δ₁ δ₂ : TorusDeRhamCohomology Λ 2) (x y : W) :
    h11Form Λ (δ₁ + δ₂) x y = h11Form Λ δ₁ x y + h11Form Λ δ₂ x y := by
  rw [h11Form, map_add]
  exact iterPairContraction_add 1 ![x] ![y] _ _

theorem h11Form_csmul (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (c : ℂ) (δ : TorusDeRhamCohomology Λ 2) (x y : W) :
    h11Form Λ (c • δ) x y = c * h11Form Λ δ x y := by
  rw [h11Form, LinearEquiv.map_smul]
  exact iterPairContraction_csmul 1 ![x] ![y] c _

theorem h11Form_zero (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (x y : W) :
    h11Form Λ 0 x y = 0 := by
  rw [h11Form, map_zero]
  exact iterPairContraction_zero 1 ![x] ![y]

theorem h11Form_sub (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (δ₁ δ₂ : TorusDeRhamCohomology Λ 2) (x y : W) :
    h11Form Λ (δ₁ - δ₂) x y = h11Form Λ δ₁ x y - h11Form Λ δ₂ x y := by
  rw [sub_eq_add_neg, show -δ₂ = (-1 : ℂ) • δ₂ by simp, h11Form_add, h11Form_csmul]
  ring

theorem h11Form_sum {ι : Type*} (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (s : Finset ι) (f : ι → TorusDeRhamCohomology Λ 2) (x y : W) :
    h11Form Λ (∑ i ∈ s, f i) x y = ∑ i ∈ s, h11Form Λ (f i) x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h11Form_zero]
  | @insert i s hi ih => rw [Finset.sum_insert hi, h11Form_add, ih, Finset.sum_insert hi]

theorem h11Form_elem (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (φ : W →L[ℂ] ℂ) (x y : W) :
    h11Form Λ (torusDeRhamEquiv Λ 2 (elementaryPositive11Covector φ)) x y =
      starRingEnd ℂ (φ x) * φ y := by
  rw [← decomposableStrongClass_one Λ (fun _ => φ), h11Form]
  have h1 := iterPairContraction_decomposableStrongClass Λ 1 (fun _ => φ) ![x] ![y]
  change iterPairContraction 1 ![x] ![y]
      ((torusDeRhamEquiv Λ 2).symm (decomposableStrongClass Λ 1 fun _ => φ)) = _ at h1
  rw [h1]
  have hdx' : Matrix.det (fun _ j : Fin 1 => φ ((![x] : Fin 1 → W) j)) = φ x :=
    Matrix.det_fin_one (Matrix.of fun _ j : Fin 1 => φ ((![x] : Fin 1 → W) j))
  have hdy' : Matrix.det (fun _ j : Fin 1 => φ ((![y] : Fin 1 → W) j)) = φ y :=
    Matrix.det_fin_one (Matrix.of fun _ j : Fin 1 => φ ((![y] : Fin 1 → W) j))
  rw [hdx', hdy']

omit [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] in
theorem torusIterCupProduct_update_add
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    ∀ (k : ℕ) (δ : Fin k → TorusDeRhamCohomology Λ 2) (i : Fin k)
      (a b : TorusDeRhamCohomology Λ 2),
      torusIterCupProduct Λ k (Function.update δ i (a + b)) =
        torusIterCupProduct Λ k (Function.update δ i a) +
          torusIterCupProduct Λ k (Function.update δ i b)
  | 0, _, i, _, _ => Fin.elim0 i
  | k + 1, δ, i, a, b => by
      have h2k : 2 + 2 * k = 2 * (k + 1) := by omega
      refine Fin.cases ?_ (fun i₀ => ?_) i
      · have htail : ∀ z, Function.update δ 0 z ∘ Fin.succ = δ ∘ Fin.succ := by
          intro z; funext j; simp
        simp only [torusIterCupProduct, Function.update_self, htail,
          torusCupProduct_add_left, cohom_cast_add Λ h2k]
      · have h0 : ∀ z, Function.update δ i₀.succ z 0 = δ 0 := fun z =>
          Function.update_of_ne (Fin.succ_ne_zero i₀).symm z δ
        have htail : ∀ z, Function.update δ i₀.succ z ∘ Fin.succ =
            Function.update (δ ∘ Fin.succ) i₀ z := by
          intro z; funext j
          by_cases hj : j = i₀
          · subst hj; simp
          · simp [Function.update_of_ne hj, Function.update_of_ne (Fin.succ_inj.not.mpr hj)]
        simp only [torusIterCupProduct, h0, htail,
          torusIterCupProduct_update_add Λ k (δ ∘ Fin.succ) i₀ a b,
          torusCupProduct_add_right, cohom_cast_add Λ h2k]

omit [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] in
theorem torusIterCupProduct_update_csmul
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    ∀ (k : ℕ) (δ : Fin k → TorusDeRhamCohomology Λ 2) (i : Fin k)
      (c : ℂ) (a : TorusDeRhamCohomology Λ 2),
      torusIterCupProduct Λ k (Function.update δ i (c • a)) =
        c • torusIterCupProduct Λ k (Function.update δ i a)
  | 0, _, i, _, _ => Fin.elim0 i
  | k + 1, δ, i, c, a => by
      have h2k : 2 + 2 * k = 2 * (k + 1) := by omega
      refine Fin.cases ?_ (fun i₀ => ?_) i
      · have htail : ∀ z, Function.update δ 0 z ∘ Fin.succ = δ ∘ Fin.succ := by
          intro z; funext j; simp
        simp only [torusIterCupProduct, Function.update_self, htail,
          torusCupProduct_csmul_left, cohom_cast_csmul Λ h2k]
      · have h0 : ∀ z, Function.update δ i₀.succ z 0 = δ 0 := fun z =>
          Function.update_of_ne (Fin.succ_ne_zero i₀).symm z δ
        have htail : ∀ z, Function.update δ i₀.succ z ∘ Fin.succ =
            Function.update (δ ∘ Fin.succ) i₀ z := by
          intro z; funext j
          by_cases hj : j = i₀
          · subst hj; simp
          · simp [Function.update_of_ne hj, Function.update_of_ne (Fin.succ_inj.not.mpr hj)]
        simp only [torusIterCupProduct, h0, htail,
          torusIterCupProduct_update_csmul Λ k (δ ∘ Fin.succ) i₀ c a,
          torusCupProduct_csmul_right, cohom_cast_csmul Λ h2k]

omit [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] in
theorem torusIterCupProduct_update_zero
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (k : ℕ) (δ : Fin k → TorusDeRhamCohomology Λ 2) (i : Fin k) :
    torusIterCupProduct Λ k (Function.update δ i 0) = 0 := by
  have h := torusIterCupProduct_update_csmul Λ k δ i 0 0
  simpa using h

private theorem iterPairContraction_iterCup_prefix
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (k : ℕ) (x y : Fin k → W) :
    ∀ (m : ℕ) (_ : m ≤ k) (δ : Fin k → TorusDeRhamCohomology Λ 2),
      (∀ j : Fin k, j.1 < m → δ j ∈ elem11Span Λ) →
      (∀ j : Fin k, m ≤ j.1 →
        ∃ φ : W →L[ℂ] ℂ, δ j = torusDeRhamEquiv Λ 2 (elementaryPositive11Covector φ)) →
      iterPairContraction k x y ((torusDeRhamEquiv Λ (2 * k)).symm (torusIterCupProduct Λ k δ)) =
        ∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k),
          (Equiv.Perm.sign σ : ℤ) • (Equiv.Perm.sign τ : ℤ) •
            ∏ i : Fin k, h11Form Λ (δ i) (x (σ i)) (y (τ i))
  | 0, _, δ, _, hgen => by
      choose ℓ hℓ using fun j : Fin k => hgen j (Nat.zero_le j.1)
      have hδ : δ = fun j => torusDeRhamEquiv Λ 2 (elementaryPositive11Covector (ℓ j)) :=
        funext hℓ
      rw [hδ]
      change iterPairContraction k x y
          ((torusDeRhamEquiv Λ (2 * k)).symm (decomposableStrongClass Λ k ℓ)) = _
      rw [iterPairContraction_decomposableStrongClass]
      let Mx : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j => ℓ i (x j)
      let My : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j => ℓ i (y j)
      have hdx : Matrix.det (fun i j : Fin k => ℓ i (x j)) =
          ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin k, ℓ i (x (σ i)) := by
        change Mx.det = _
        rw [← Matrix.det_transpose Mx, Matrix.det_apply']
        refine Finset.sum_congr rfl fun σ _ => by simp [Mx]
      have hdy : Matrix.det (fun i j : Fin k => ℓ i (y j)) =
          ∑ τ : Equiv.Perm (Fin k), (Equiv.Perm.sign τ : ℤ) • ∏ i : Fin k, ℓ i (y (τ i)) := by
        change My.det = _
        rw [← Matrix.det_transpose My, Matrix.det_apply']
        refine Finset.sum_congr rfl fun τ _ => by simp [My]
      rw [hdx, hdy, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      simp only [zsmul_eq_mul, map_mul, map_intCast, map_prod, h11Form_elem,
        Finset.prod_mul_distrib]
      ring
  | m + 1, hm, δ, hspan, hgen => by
      let i₀ : Fin k := ⟨m, hm⟩
      let Lmap : TorusDeRhamCohomology Λ 2 →ₗ[ℂ] ℂ :=
        { toFun := fun z =>
            iterPairContraction k x y
              ((torusDeRhamEquiv Λ (2 * k)).symm
                (torusIterCupProduct Λ k (Function.update δ i₀ z)))
          map_add' := fun a b => by
            rw [torusIterCupProduct_update_add, map_add, iterPairContraction_add]
          map_smul' := fun c a => by
            rw [torusIterCupProduct_update_csmul, LinearEquiv.map_smul,
              iterPairContraction_csmul, RingHom.id_apply, smul_eq_mul] }
      let Rmap : TorusDeRhamCohomology Λ 2 →ₗ[ℂ] ℂ :=
        { toFun := fun z =>
            ∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k),
              (Equiv.Perm.sign σ : ℤ) • (Equiv.Perm.sign τ : ℤ) •
                ∏ i : Fin k, h11Form Λ (Function.update δ i₀ z i) (x (σ i)) (y (τ i))
          map_add' := fun a b => by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun τ _ => ?_
            rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i₀),
              ← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i₀),
              ← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i₀)]
            have herase : ∀ z,
                (∏ i ∈ Finset.univ.erase i₀,
                  h11Form Λ (Function.update δ i₀ z i) (x (σ i)) (y (τ i))) =
                ∏ i ∈ Finset.univ.erase i₀, h11Form Λ (δ i) (x (σ i)) (y (τ i)) := by
              intro z
              refine Finset.prod_congr rfl fun i hi => ?_
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
            rw [herase (a + b), herase a, herase b]
            simp only [Function.update_self, h11Form_add, zsmul_eq_mul]
            ring
          map_smul' := fun c a => by
            simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
            rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i₀),
              ← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i₀)]
            have herase : ∀ z,
                (∏ i ∈ Finset.univ.erase i₀,
                  h11Form Λ (Function.update δ i₀ z i) (x (σ i)) (y (τ i))) =
                ∏ i ∈ Finset.univ.erase i₀, h11Form Λ (δ i) (x (σ i)) (y (τ i)) := by
              intro z
              refine Finset.prod_congr rfl fun i hi => ?_
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
            rw [herase (c • a), herase a]
            simp only [Function.update_self, h11Form_csmul, zsmul_eq_mul]
            ring }
      have h_eq_on (z : TorusDeRhamCohomology Λ 2) (hz : z ∈ elem11Span Λ) :
          Lmap z = Rmap z := by
        refine Submodule.span_induction ?_
          (by rw [map_zero, map_zero])
          (fun a b _ _ ha hb => by rw [map_add, map_add, ha, hb])
          (fun c a _ ha => by rw [map_smul, map_smul, ha]) hz
        rintro w ⟨φ, rfl⟩
        exact iterPairContraction_iterCup_prefix Λ k x y m (Nat.le_of_succ_le hm)
          (Function.update δ i₀ (torusDeRhamEquiv Λ 2 (elementaryPositive11Covector φ)))
          (fun j hj => by
            have hjne : j ≠ i₀ := fun h => by subst h; exact Nat.lt_irrefl m hj
            rw [Function.update_of_ne hjne]
            exact hspan j (Nat.lt_succ_of_lt hj))
          (fun j hj => by
            by_cases hjeq : j = i₀
            · subst hjeq; exact ⟨φ, by simp⟩
            · rw [Function.update_of_ne hjeq]
              have hlt : m + 1 ≤ j.1 :=
                Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hj fun h => hjeq (Fin.ext h.symm))
              exact hgen j hlt)
      have hself : Function.update δ i₀ (δ i₀) = δ := Function.update_eq_self i₀ δ
      simpa only [Lmap, Rmap, LinearMap.coe_mk, AddHom.coe_mk, hself] using
        h_eq_on (δ i₀) (hspan i₀ (Nat.lt_succ_self m))

/-- **Determinant-Sum Formula for `k`-Fold Cup Products of `(1, 1)`-Classes**:
For any `δ₀, ..., δ_{k-1} ∈ elem11Span Λ`,
`H_{δ₀ ⌣ ⋯ ⌣ δ_{k-1}}(x, y) = ∑_{σ, τ ∈ S_k} sign(σ) sign(τ) ∏_i H_{δ_i}(x_{σ(i)}, y_{τ(i)})`. -/
theorem iterPairContraction_iterCup_of_elem11Span
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (k : ℕ) (δ : Fin k → TorusDeRhamCohomology Λ 2)
    (hδ : ∀ j, δ j ∈ elem11Span Λ) (x y : Fin k → W) :
    iterPairContraction k x y ((torusDeRhamEquiv Λ (2 * k)).symm (torusIterCupProduct Λ k δ)) =
      ∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k),
        (Equiv.Perm.sign σ : ℤ) • (Equiv.Perm.sign τ : ℤ) •
          ∏ i : Fin k, h11Form Λ (δ i) (x (σ i)) (y (τ i)) :=
  iterPairContraction_iterCup_prefix Λ k x y k (le_refl k) δ
    (fun j _ => hδ j) (fun j hj => absurd j.2 (not_lt_of_ge hj))

private theorem torusIterCupProduct_isRealHodgeType_prefix
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (k : ℕ) :
    ∀ (m : ℕ) (_ : m ≤ k) (δ : Fin k → TorusDeRhamCohomology Λ 2),
      (∀ j : Fin k, j.1 < m → δ j ∈ realElem11Span Λ) →
      (∀ j : Fin k, m ≤ j.1 →
        ∃ φ : W →L[ℂ] ℂ, δ j = torusDeRhamEquiv Λ 2 (elementaryPositive11Covector φ)) →
      IsRealHodgeTypeClass Λ k (torusIterCupProduct Λ k δ)
  | 0, _, δ, _, hgen => by
      choose ℓ hℓ using fun j : Fin k => hgen j (Nat.zero_le j.1)
      have hδ : δ = fun j => torusDeRhamEquiv Λ 2 (elementaryPositive11Covector (ℓ j)) :=
        funext hℓ
      rw [hδ]
      exact decomposableStrongClass_isRealHodgeType Λ k ℓ
  | m + 1, hm, δ, hspan, hgen => by
      let i₀ : Fin k := ⟨m, hm⟩
      have hind (z : TorusDeRhamCohomology Λ 2) (hz : z ∈ realElem11Span Λ) :
          IsRealHodgeTypeClass Λ k (torusIterCupProduct Λ k (Function.update δ i₀ z)) := by
        refine Submodule.span_induction ?_
          (by rw [torusIterCupProduct_update_zero]; exact isRealHodgeType_zero Λ k)
          (fun a b _ _ ha hb => by
            rw [torusIterCupProduct_update_add]
            exact isRealHodgeType_add Λ k ha hb)
          (fun r a _ ha => by
            rw [RCLike.real_smul_eq_coe_smul (K := ℂ), torusIterCupProduct_update_csmul]
            exact isRealHodgeType_real_smul Λ k r ha) hz
        rintro w ⟨φ, rfl⟩
        exact torusIterCupProduct_isRealHodgeType_prefix Λ k m (Nat.le_of_succ_le hm)
          (Function.update δ i₀ (torusDeRhamEquiv Λ 2 (elementaryPositive11Covector φ)))
          (fun j hj => by
            have hjne : j ≠ i₀ := fun h => by subst h; exact Nat.lt_irrefl m hj
            rw [Function.update_of_ne hjne]
            exact hspan j (Nat.lt_succ_of_lt hj))
          (fun j hj => by
            by_cases hjeq : j = i₀
            · subst hjeq; exact ⟨φ, by simp⟩
            · rw [Function.update_of_ne hjeq]
              have hlt : m + 1 ≤ j.1 :=
                Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hj fun h => hjeq (Fin.ext h.symm))
              exact hgen j hlt)
      simpa only [Function.update_eq_self i₀ δ] using hind (δ i₀) (hspan i₀ (Nat.lt_succ_self m))

theorem torusIterCupProduct_isRealHodgeType_of_realElem11Span
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (k : ℕ) (δ : Fin k → TorusDeRhamCohomology Λ 2)
    (hδ : ∀ j, δ j ∈ realElem11Span Λ) :
    IsRealHodgeTypeClass Λ k (torusIterCupProduct Λ k δ) :=
  torusIterCupProduct_isRealHodgeType_prefix Λ k k (le_refl k) δ
    (fun j _ => hδ j) (fun j hj => absurd j.2 (not_lt_of_ge hj))

end CupMultilinearityAndCones

/-! ### 5. Canonical polarizations, `divisorOfSymMatrix`, `rankOneDivisor`, and `A × A` Cholesky -/

section CanonicalPolarizations

theorem elementaryPositive11Covector_compCLM
    {W₁ W₂ : Type*} [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedSpace ℂ W₁]
    [IsScalarTower ℝ ℂ W₁] [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] [NormedSpace ℂ W₂]
    [IsScalarTower ℝ ℂ W₂]
    (φ : W₂ →L[ℂ] ℂ) (f : W₁ →L[ℂ] W₂) :
    (elementaryPositive11Covector φ).compContinuousLinearMap (f.restrictScalars ℝ) =
      elementaryPositive11Covector (φ.comp f) := by
  ext v
  obtain ⟨x, y, rfl⟩ : ∃ x y : W₁, v = ![x, y] :=
    ⟨v 0, v 1, by ext i; fin_cases i <;> rfl⟩
  have hcomp : (f.restrictScalars ℝ ∘ ![x, y]) = ![f x, f y] := by
    ext i; fin_cases i <;> rfl
  change elementaryPositive11Covector φ (f.restrictScalars ℝ ∘ ![x, y]) = _
  rw [hcomp, elementaryPositive11Covector_apply_pair, elementaryPositive11Covector_apply_pair]
  rfl

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]

/-- Continuous complex-linear coordinate functional `(x : Fin e → V) ↦ u.coord s (x r)`. -/
def coordProjCLM {g : ℕ} (u : Module.Basis (Fin g) ℂ V) (e : ℕ) (r : Fin e) (s : Fin g) :
    (Fin e → V) →L[ℂ] ℂ :=
  (basisCoordCLM u s).comp (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin e => V) r)

@[simp]
theorem coordProjCLM_apply {g : ℕ} (u : Module.Basis (Fin g) ℂ V) (e : ℕ)
    (r : Fin e) (s : Fin g) (x : Fin e → V) :
    coordProjCLM u e r s x = u.coord s (x r) := rfl

/-- Standard Hermitian inner product `⟨x, y⟩_u = ∑ s, conj(u.coord s x) * u.coord s y` on `V`
with respect to a basis `u : Basis (Fin g) ℂ V`. -/
def factorHerm {g : ℕ} (u : Module.Basis (Fin g) ℂ V) (x y : V) : ℂ :=
  ∑ s : Fin g, starRingEnd ℂ (u.coord s x) * u.coord s y

omit [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] in
theorem factorHerm_basis {g : ℕ} (u : Module.Basis (Fin g) ℂ V) (i j : Fin g) :
    factorHerm u (u i) (u j) = if i = j then 1 else 0 := by
  simp only [factorHerm, Module.Basis.coord_apply, Module.Basis.repr_self]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i]
    · simp
    · intro s _ hsi; simp [Ne.symm hsi]
    · simp
  · rw [ite_eq_right hij]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases his : i = s
    · subst his; simp [Ne.symm hij]
    · simp [Finsupp.single_apply, his]

omit [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] in
theorem factorHerm_zero_left {g : ℕ} (u : Module.Basis (Fin g) ℂ V) (y : V) :
    factorHerm u 0 y = 0 := by
  simp [factorHerm]

omit [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] in
theorem factorHerm_zero_right {g : ℕ} (u : Module.Basis (Fin g) ℂ V) (x : V) :
    factorHerm u x 0 = 0 := by
  simp [factorHerm]

omit [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] in
theorem factorHerm_add_left {g : ℕ} (u : Module.Basis (Fin g) ℂ V) (x₁ x₂ y : V) :
    factorHerm u (x₁ + x₂) y = factorHerm u x₁ y + factorHerm u x₂ y := by
  simp only [factorHerm, map_add, add_mul, Finset.sum_add_distrib]

omit [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] in
theorem factorHerm_add_right {g : ℕ} (u : Module.Basis (Fin g) ℂ V) (x y₁ y₂ : V) :
    factorHerm u x (y₁ + y₂) = factorHerm u x y₁ + factorHerm u x y₂ := by
  simp only [factorHerm, map_add, mul_add, Finset.sum_add_distrib]

omit [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] in
theorem factorHerm_smul_left {g : ℕ} (u : Module.Basis (Fin g) ℂ V) (c : ℂ) (x y : V) :
    factorHerm u (c • x) y = starRingEnd ℂ c * factorHerm u x y := by
  simp only [factorHerm, LinearMap.map_smul, smul_eq_mul, map_mul, mul_assoc, Finset.mul_sum]

omit [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] in
theorem factorHerm_smul_right {g : ℕ} (u : Module.Basis (Fin g) ℂ V) (c : ℂ) (x y : V) :
    factorHerm u x (c • y) = c * factorHerm u x y := by
  simp only [factorHerm, LinearMap.map_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => by ring

theorem factorThetaClass_eq_sum_elem
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g : ℕ} (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u)
    (e : ℕ) (r : Fin e) :
    factorThetaClass L R e r =
      ∑ s : Fin g, torusDeRhamEquiv (powerLattice L e) 2
        (elementaryPositive11Covector (coordProjCLM u e r s)) := by
  unfold factorThetaClass
  dsimp only
  rw [riemannCovector_eq_sum_elementary R u hu, ← map_sum]
  congr 1
  have hsum :
      (∑ s : Fin g, elementaryPositive11Covector (basisCoordCLM u s)).compContinuousLinearMap
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin e => V) r) =
      ∑ s : Fin g, (elementaryPositive11Covector (basisCoordCLM u s)).compContinuousLinearMap
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin e => V) r).restrictScalars ℝ) := by
    ext v
    simp only [ContinuousAlternatingMap.sum_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    rfl
  rw [hsum]
  refine Finset.sum_congr rfl fun s _ =>
    elementaryPositive11Covector_compCLM (basisCoordCLM u s)
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin e => V) r)

theorem poincareCrossClass_eq_sum_elem
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g : ℕ} (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u)
    (e : ℕ) (p q : Fin e) :
    poincareCrossClass L R e p q =
      (∑ s : Fin g, torusDeRhamEquiv (powerLattice L e) 2
        (elementaryPositive11Covector (coordProjCLM u e p s + coordProjCLM u e q s))) -
      factorThetaClass L R e p - factorThetaClass L R e q := by
  unfold poincareCrossClass
  dsimp only
  congr 2
  rw [riemannCovector_eq_sum_elementary R u hu, ← map_sum]
  congr 1
  let addPQ : (Fin e → V) →L[ℂ] V :=
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin e => V) p +
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin e => V) q
  have hsum :
      (∑ s : Fin g, elementaryPositive11Covector (basisCoordCLM u s)).compContinuousLinearMap
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin e => V) p +
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin e => V) q) =
      ∑ s : Fin g, (elementaryPositive11Covector (basisCoordCLM u s)).compContinuousLinearMap
        (addPQ.restrictScalars ℝ) := by
    ext v
    simp only [ContinuousAlternatingMap.sum_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    rfl
  rw [hsum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [elementaryPositive11Covector_compCLM]
  congr 1
  ext x
  simp [addPQ, coordProjCLM]

theorem poincareCrossClass_comm
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    (e : ℕ) (p q : Fin e) :
    poincareCrossClass L R e p q = poincareCrossClass L R e q p := by
  unfold poincareCrossClass
  rw [add_comm (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin e => V) p)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin e => V) q),
    sub_right_comm]

theorem canonicalDivisor_mem_realElem11Span
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g : ℕ} (hB : Nonempty (PrincipalMarking R (Fin g)))
    {e : ℕ} {δ : TorusDeRhamCohomology (powerLattice L e) 2}
    (hδ : δ ∈ CanonicalDivisorSpace L R e) :
    δ ∈ realElem11Span (powerLattice L e) := by
  obtain ⟨u, hu⟩ := exists_riemannOrthonormalBasis R hB
  have htheta (r : Fin e) : factorThetaClass L R e r ∈ realElem11Span (powerLattice L e) := by
    rw [factorThetaClass_eq_sum_elem L R u hu e r]
    exact (realElem11Span (powerLattice L e)).sum_mem fun s _ =>
      Submodule.subset_span ⟨coordProjCLM u e r s, rfl⟩
  have hlam (p q : Fin e) : poincareCrossClass L R e p q ∈ realElem11Span (powerLattice L e) := by
    rw [poincareCrossClass_eq_sum_elem L R u hu e p q]
    refine (realElem11Span (powerLattice L e)).sub_mem
      ((realElem11Span (powerLattice L e)).sub_mem ?_ (htheta p)) (htheta q)
    exact (realElem11Span (powerLattice L e)).sum_mem fun s _ =>
      Submodule.subset_span ⟨coordProjCLM u e p s + coordProjCLM u e q s, rfl⟩
  obtain ⟨a, b, _, rfl⟩ := hδ
  refine (realElem11Span (powerLattice L e)).add_mem ?_ ?_
  · refine (realElem11Span (powerLattice L e)).sum_mem fun r _ => ?_
    have hsmul :
        ((a r : ℂ) • factorThetaClass L R e r) = (a r) • factorThetaClass L R e r :=
      (RCLike.real_smul_eq_coe_smul (K := ℂ) (a r) (factorThetaClass L R e r)).symm
    rw [hsmul]
    exact (realElem11Span (powerLattice L e)).smul_mem (a r) (htheta r)
  · refine (realElem11Span (powerLattice L e)).sum_mem fun p _ =>
      (realElem11Span (powerLattice L e)).sum_mem fun q _ => ?_
    have hsmul :
        ((b p q : ℂ) • poincareCrossClass L R e p q) = (b p q) • poincareCrossClass L R e p q :=
      (RCLike.real_smul_eq_coe_smul (K := ℂ) (b p q) (poincareCrossClass L R e p q)).symm
    rw [hsmul]
    exact (realElem11Span (powerLattice L e)).smul_mem (b p q) (hlam p q)

theorem canonicalDivisor_mem_elem11Span
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g : ℕ} (hB : Nonempty (PrincipalMarking R (Fin g)))
    {e : ℕ} {δ : TorusDeRhamCohomology (powerLattice L e) 2}
    (hδ : δ ∈ CanonicalDivisorSpace L R e) :
    δ ∈ elem11Span (powerLattice L e) :=
  realElem11Span_le_elem11Span (powerLattice L e) (canonicalDivisor_mem_realElem11Span L R hB hδ)

theorem canonicalCycle_isRealHodgeType
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g : ℕ} (hB : Nonempty (PrincipalMarking R (Fin g)))
    {e k : ℕ} {α : TorusDeRhamCohomology (powerLattice L e) (2 * k)}
    (hα : α ∈ CanonicalCycleSpace L R e k) :
    IsRealHodgeTypeClass (powerLattice L e) k α := by
  obtain ⟨m, c, δ, hδ, rfl⟩ := hα
  exact isRealHodgeType_sum (powerLattice L e) k Finset.univ _ fun r _ =>
    isRealHodgeType_real_smul (powerLattice L e) k (c r)
      (torusIterCupProduct_isRealHodgeType_of_realElem11Span (powerLattice L e) k (δ r)
        fun j => canonicalDivisor_mem_realElem11Span L R hB (hδ r j))

theorem h11Form_factorTheta
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g : ℕ} (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u)
    (e : ℕ) (r : Fin e) (x y : Fin e → V) :
    h11Form (powerLattice L e) (factorThetaClass L R e r) x y = factorHerm u (x r) (y r) := by
  rw [factorThetaClass_eq_sum_elem L R u hu e r, h11Form_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [h11Form_elem]
  rfl

theorem h11Form_poincareCross
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g : ℕ} (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u)
    (e : ℕ) (p q : Fin e) (x y : Fin e → V) :
    h11Form (powerLattice L e) (poincareCrossClass L R e p q) x y =
      factorHerm u (x p) (y q) + factorHerm u (x q) (y p) := by
  rw [poincareCrossClass_eq_sum_elem L R u hu e p q, h11Form_sub, h11Form_sub,
    h11Form_factorTheta L R u hu, h11Form_factorTheta L R u hu, h11Form_sum]
  simp only [h11Form_elem, FunLike.coe_add, Pi.add_apply, coordProjCLM_apply,
    map_add, factorHerm]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => by ring

/-- Canonical divisor associated to an `e × e` real matrix `Q`:
`(∑ r, Q_{r,r} θ_r) + ∑_{p ≠ q} (Q_{p,q} / 2) λ_{p,q}`. -/
def divisorOfSymMatrix
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    (e : ℕ) (Q : Matrix (Fin e) (Fin e) ℝ) :
    TorusDeRhamCohomology (powerLattice L e) 2 :=
  (∑ r : Fin e, (Q r r : ℂ) • factorThetaClass L R e r) +
    ∑ p : Fin e, ∑ q : Fin e,
      ((if p = q then (0 : ℝ) else Q p q / 2) : ℂ) • poincareCrossClass L R e p q

theorem divisorOfSymMatrix_mem_canonicalDivisorSpace
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    (e : ℕ) (Q : Matrix (Fin e) (Fin e) ℝ) :
    divisorOfSymMatrix L R e Q ∈ CanonicalDivisorSpace L R e := by
  refine ⟨fun r => Q r r, fun p q => if p = q then 0 else Q p q / 2, fun r => by simp, ?_⟩
  unfold divisorOfSymMatrix
  congr 1
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  by_cases hpq : p = q <;> simp [hpq]

theorem divisorOfSymMatrix_add
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    (e : ℕ) (Q₁ Q₂ : Matrix (Fin e) (Fin e) ℝ) :
    divisorOfSymMatrix L R e (Q₁ + Q₂) =
      divisorOfSymMatrix L R e Q₁ + divisorOfSymMatrix L R e Q₂ := by
  have h1 : (∑ r : Fin e, (((Q₁ + Q₂) r r : ℝ) : ℂ) • factorThetaClass L R e r) =
      (∑ r : Fin e, (Q₁ r r : ℂ) • factorThetaClass L R e r) +
        (∑ r : Fin e, (Q₂ r r : ℂ) • factorThetaClass L R e r) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => by
      simp only [Matrix.add_apply, Complex.ofReal_add, add_smul]
  have h2 :
      (∑ p : Fin e, ∑ q : Fin e,
        ((if p = q then (0 : ℝ) else (Q₁ + Q₂) p q / 2) : ℂ) • poincareCrossClass L R e p q) =
      (∑ p : Fin e, ∑ q : Fin e,
        ((if p = q then (0 : ℝ) else Q₁ p q / 2) : ℂ) • poincareCrossClass L R e p q) +
      (∑ p : Fin e, ∑ q : Fin e,
        ((if p = q then (0 : ℝ) else Q₂ p q / 2) : ℂ) • poincareCrossClass L R e p q) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hpq : p = q <;> simp [hpq, Matrix.add_apply, add_div, add_smul]
  unfold divisorOfSymMatrix
  rw [h1, h2]
  abel

theorem canonicalDivisor_eq_divisorOfSymMatrix
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {e : ℕ} {δ : TorusDeRhamCohomology (powerLattice L e) 2}
    (hδ : δ ∈ CanonicalDivisorSpace L R e) :
    ∃ Q : Matrix (Fin e) (Fin e) ℝ, Q.IsSymm ∧ δ = divisorOfSymMatrix L R e Q := by
  obtain ⟨a, b, hb0, rfl⟩ := hδ
  let Q : Matrix (Fin e) (Fin e) ℝ := fun p q => if p = q then a p else b p q + b q p
  have hSymm : Q.IsSymm := by
    ext p q
    change Q q p = Q p q
    by_cases hpq : p = q
    · subst hpq; simp [Q]
    · have hqp : q ≠ p := Ne.symm hpq
      simp [Q, hpq, hqp, add_comm]
  refine ⟨Q, hSymm, ?_⟩
  unfold divisorOfSymMatrix
  congr 1
  · refine Finset.sum_congr rfl fun r _ => by simp [Q]
  · have hsplit :
        (∑ p : Fin e, ∑ q : Fin e,
          ((if p = q then (0 : ℝ) else Q p q / 2) : ℂ) • poincareCrossClass L R e p q) =
        (∑ p : Fin e, ∑ q : Fin e, ((b p q / 2 : ℝ) : ℂ) • poincareCrossClass L R e p q) +
        (∑ p : Fin e, ∑ q : Fin e, ((b q p / 2 : ℝ) : ℂ) • poincareCrossClass L R e p q) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hpq : p = q
      · subst hpq; simp [hb0]
      · simp [Q, hpq, add_div, add_smul]
    have hswap :
        (∑ p : Fin e, ∑ q : Fin e, ((b q p / 2 : ℝ) : ℂ) • poincareCrossClass L R e p q) =
        ∑ p : Fin e, ∑ q : Fin e, ((b p q / 2 : ℝ) : ℂ) • poincareCrossClass L R e p q := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
      rw [poincareCrossClass_comm L R e p q]
    rw [hsplit, hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← add_smul]
    congr 1
    push_cast; ring

theorem h11Form_divisorOfSymMatrix
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g : ℕ} (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u)
    (e : ℕ) (Q : Matrix (Fin e) (Fin e) ℝ) (hQ : Q.IsSymm) (x y : Fin e → V) :
    h11Form (powerLattice L e) (divisorOfSymMatrix L R e Q) x y =
      ∑ p : Fin e, ∑ q : Fin e, (Q p q : ℂ) * factorHerm u (x p) (y q) := by
  unfold divisorOfSymMatrix
  rw [h11Form_add, h11Form_sum, h11Form_sum]
  simp only [h11Form_sum, h11Form_csmul, h11Form_factorTheta L R u hu,
    h11Form_poincareCross L R u hu]
  have hoff :
      (∑ p : Fin e, ∑ q : Fin e,
        ((if p = q then (0 : ℝ) else Q p q / 2) : ℂ) *
          (factorHerm u (x p) (y q) + factorHerm u (x q) (y p))) =
      ∑ p : Fin e, ∑ q : Fin e,
        (if p = q then (0 : ℂ) else (Q p q : ℂ) * factorHerm u (x p) (y q)) := by
    have hsplit :
        (∑ p : Fin e, ∑ q : Fin e,
          ((if p = q then (0 : ℝ) else Q p q / 2) : ℂ) *
            (factorHerm u (x p) (y q) + factorHerm u (x q) (y p))) =
        (∑ p : Fin e, ∑ q : Fin e,
          ((if p = q then (0 : ℝ) else Q p q / 2) : ℂ) * factorHerm u (x p) (y q)) +
        (∑ p : Fin e, ∑ q : Fin e,
          ((if p = q then (0 : ℝ) else Q p q / 2) : ℂ) * factorHerm u (x q) (y p)) := by
      simp only [mul_add, Finset.sum_add_distrib]
    have hswap :
        (∑ p : Fin e, ∑ q : Fin e,
          ((if p = q then (0 : ℝ) else Q p q / 2) : ℂ) * factorHerm u (x q) (y p)) =
        ∑ p : Fin e, ∑ q : Fin e,
          ((if p = q then (0 : ℝ) else Q p q / 2) : ℂ) * factorHerm u (x p) (y q) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      have hsym : Q q p = Q p q := congrFun (congrFun hQ p) q
      by_cases hpq : p = q
      · subst hpq; simp
      · have hqp : q ≠ p := Ne.symm hpq
        simp [hpq, hqp, hsym]
    rw [hsplit, hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hpq : p = q
    · subst hpq; simp
    · simp [hpq]; ring
  rw [hoff]
  have hdiag :
      (∑ r : Fin e, (Q r r : ℂ) * factorHerm u (x r) (y r)) =
      ∑ p : Fin e, ∑ q : Fin e,
        (if p = q then (Q p q : ℂ) * factorHerm u (x p) (y q) else 0) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_ite_eq]
    simp
  rw [hdiag, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hpq : p = q <;> simp [hpq]

/-- Rank-`1` canonical divisor `divisorOfSymMatrix L R e (v v^T)` for `v : Fin e → ℝ`. -/
def rankOneDivisor
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    (e : ℕ) (v : Fin e → ℝ) : TorusDeRhamCohomology (powerLattice L e) 2 :=
  divisorOfSymMatrix L R e (fun p q => v p * v q)

private theorem elementaryPositive11_linear_comb
    {W₀ : Type*} [NormedAddCommGroup W₀] [NormedSpace ℝ W₀] [NormedSpace ℂ W₀]
    [IsScalarTower ℝ ℂ W₀] {e : ℕ} (v : Fin e → ℝ) (ξ : Fin e → (W₀ →L[ℂ] ℂ)) :
    elementaryPositive11Covector (∑ p : Fin e, (v p : ℂ) • ξ p) =
      (∑ r : Fin e, ((v r * v r : ℝ) : ℂ) • elementaryPositive11Covector (ξ r)) +
        ∑ p : Fin e, ∑ q : Fin e,
          ((if p = q then (0 : ℝ) else v p * v q / 2) : ℂ) •
            (elementaryPositive11Covector (ξ p + ξ q) -
              elementaryPositive11Covector (ξ p) -
              elementaryPositive11Covector (ξ q)) := by
  ext w
  obtain ⟨x, y, rfl⟩ : ∃ x y : W₀, w = ![x, y] :=
    ⟨w 0, w 1, by ext i; fin_cases i <;> rfl⟩
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    elementaryPositive11Covector_apply_pair, FunLike.coe_sum,
    FunLike.coe_smul, FunLike.coe_add, Finset.sum_apply,
    Pi.smul_apply, Pi.add_apply]
  let F : Fin e → Fin e → ℂ := fun p q =>
    ((v p * v q : ℝ) : ℂ) * ((Complex.I / 2 : ℂ) *
      (ξ p x * starRingEnd ℂ (ξ q y) - ξ p y * starRingEnd ℂ (ξ q x)))
  have hLHS :
      (Complex.I / 2 : ℂ) *
        ((∑ p : Fin e, (v p : ℂ) * ξ p x) * starRingEnd ℂ (∑ q : Fin e, (v q : ℂ) * ξ q y) -
          (∑ p : Fin e, (v p : ℂ) * ξ p y) * starRingEnd ℂ (∑ q : Fin e, (v q : ℂ) * ξ q x)) =
      ∑ p : Fin e, ∑ q : Fin e, F p q := by
    simp only [map_sum, map_mul, Complex.conj_ofReal]
    rw [Finset.sum_mul, Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    dsimp [F]; push_cast; ring
  have hdiag :
      (∑ r : Fin e, ((v r * v r : ℝ) : ℂ) * ((Complex.I / 2 : ℂ) *
        (ξ r x * starRingEnd ℂ (ξ r y) - ξ r y * starRingEnd ℂ (ξ r x)))) =
      ∑ p : Fin e, ∑ q : Fin e, if p = q then F p q else 0 := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_ite_eq]
    simp [F]
  have hoff :
      (∑ p : Fin e, ∑ q : Fin e,
        ((if p = q then (0 : ℝ) else v p * v q / 2) : ℂ) *
          ((Complex.I / 2 : ℂ) * ((ξ p x + ξ q x) * starRingEnd ℂ (ξ p y + ξ q y) -
              (ξ p y + ξ q y) * starRingEnd ℂ (ξ p x + ξ q x)) -
            (Complex.I / 2 : ℂ) * (ξ p x * starRingEnd ℂ (ξ p y) - ξ p y * starRingEnd ℂ (ξ p x)) -
            (Complex.I / 2 : ℂ) * (ξ q x * starRingEnd ℂ (ξ q y) - ξ q y * starRingEnd ℂ (ξ q x)))) =
      ∑ p : Fin e, ∑ q : Fin e, if p = q then 0 else F p q := by
    have hsplit :
        (∑ p : Fin e, ∑ q : Fin e,
          ((if p = q then (0 : ℝ) else v p * v q / 2) : ℂ) *
            ((Complex.I / 2 : ℂ) * ((ξ p x + ξ q x) * starRingEnd ℂ (ξ p y + ξ q y) -
                (ξ p y + ξ q y) * starRingEnd ℂ (ξ p x + ξ q x)) -
              (Complex.I / 2 : ℂ) * (ξ p x * starRingEnd ℂ (ξ p y) - ξ p y * starRingEnd ℂ (ξ p x)) -
              (Complex.I / 2 : ℂ) * (ξ q x * starRingEnd ℂ (ξ q y) - ξ q y * starRingEnd ℂ (ξ q x)))) =
        (∑ p : Fin e, ∑ q : Fin e, if p = q then (0 : ℂ) else (1 / 2 : ℂ) * F p q) +
        (∑ p : Fin e, ∑ q : Fin e, if p = q then (0 : ℂ) else (1 / 2 : ℂ) * F q p) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hpq : p = q
      · subst hpq; simp
      · simp only [hpq, ite_false, map_add, F]; push_cast; ring
    have hswap :
        (∑ p : Fin e, ∑ q : Fin e, if p = q then (0 : ℂ) else (1 / 2 : ℂ) * F q p) =
        ∑ p : Fin e, ∑ q : Fin e, if p = q then (0 : ℂ) else (1 / 2 : ℂ) * F p q := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      by_cases hpq : p = q
      · subst hpq; simp
      · simp [hpq, Ne.symm hpq]
    rw [hsplit, hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hpq : p = q
    · subst hpq; simp
    · simp [hpq]; ring
  rw [hLHS, hdiag, hoff, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hpq : p = q <;> simp [hpq]

theorem rankOneDivisor_eq_sum_elem
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g : ℕ} (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u)
    (e : ℕ) (v : Fin e → ℝ) :
    rankOneDivisor L R e v =
      ∑ s : Fin g, torusDeRhamEquiv (powerLattice L e) 2
        (elementaryPositive11Covector (∑ p : Fin e, (v p : ℂ) • coordProjCLM u e p s)) := by
  have hRHS :
      (∑ s : Fin g, torusDeRhamEquiv (powerLattice L e) 2
        (elementaryPositive11Covector (∑ p : Fin e, (v p : ℂ) • coordProjCLM u e p s))) =
      (∑ s : Fin g, ∑ r : Fin e, ((v r * v r : ℝ) : ℂ) •
          torusDeRhamEquiv (powerLattice L e) 2
            (elementaryPositive11Covector (coordProjCLM u e r s))) +
      (∑ s : Fin g, ∑ p : Fin e, ∑ q : Fin e,
        ((if p = q then (0 : ℝ) else v p * v q / 2) : ℂ) •
          (torusDeRhamEquiv (powerLattice L e) 2
              (elementaryPositive11Covector (coordProjCLM u e p s + coordProjCLM u e q s)) -
            torusDeRhamEquiv (powerLattice L e) 2
              (elementaryPositive11Covector (coordProjCLM u e p s)) -
            torusDeRhamEquiv (powerLattice L e) 2
              (elementaryPositive11Covector (coordProjCLM u e q s)))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [elementaryPositive11_linear_comb v (fun p => coordProjCLM u e p s),
      map_add, map_sum, map_sum]
    congr 1
    · refine Finset.sum_congr rfl fun r _ => LinearEquiv.map_smul _ _ _
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [LinearEquiv.map_smul, map_sub, map_sub]
  rw [hRHS]
  unfold rankOneDivisor divisorOfSymMatrix
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [factorThetaClass_eq_sum_elem L R u hu e r, Finset.smul_sum]
  · conv_rhs => rw [Finset.sum_comm]
    conv_rhs => arg 2; ext p; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [poincareCrossClass_eq_sum_elem L R u hu e p q,
      factorThetaClass_eq_sum_elem L R u hu e p,
      factorThetaClass_eq_sum_elem L R u hu e q,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hpq : p = q <;> simp [hpq]

theorem rankOneDivisor_mem_canonicalPsef1
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g : ℕ} (hB : Nonempty (PrincipalMarking R (Fin g))) (e : ℕ) (v : Fin e → ℝ) :
    rankOneDivisor L R e v ∈ CanonicalPsef1Cone L R e := by
  obtain ⟨u, hu⟩ := exists_riemannOrthonormalBasis R hB
  refine ⟨?_, divisorOfSymMatrix_mem_canonicalDivisorSpace L R e _⟩
  rw [rankOneDivisor_eq_sum_elem L R u hu e v]
  refine ⟨g, fun _ => 1,
    fun s _ => ∑ p : Fin e, (v p : ℂ) • coordProjCLM u e p s,
    fun _ => zero_le_one, ?_⟩
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Complex.ofReal_one, one_smul, decomposableStrongClass_one]

theorem canonicalPsef1_psd_matrix
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g : ℕ} (hg : 1 ≤ g) (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u)
    {e : ℕ} (Q : Matrix (Fin e) (Fin e) ℝ) (hQ : Q.IsSymm)
    (hmem : divisorOfSymMatrix L R e Q ∈ CanonicalPsef1Cone L R e)
    (v : Fin e → ℝ) :
    0 ≤ ∑ p : Fin e, ∑ q : Fin e, v p * Q p q * v q := by
  have hSemi := strongPositive_subset_semiPositive (powerLattice L e) 1 hmem.1
  let s₀ : Fin g := ⟨0, hg⟩
  let x : Fin e → V := fun p => (v p : ℂ) • u s₀
  have hpos := hSemi.2 1 (fun _ => 1) (fun _ _ => x)
  rw [Fin.sum_univ_one, Fin.sum_univ_one] at hpos
  simp only [map_one, one_mul] at hpos
  have heq : (fun _ : Fin 1 => x) = ![x] := by ext i; fin_cases i; rfl
  rw [heq] at hpos
  change 0 ≤ (h11Form (powerLattice L e) (divisorOfSymMatrix L R e Q) x x).re at hpos
  rw [h11Form_divisorOfSymMatrix L R u hu e Q hQ x x] at hpos
  have hval :
      (∑ p : Fin e, ∑ q : Fin e, (Q p q : ℂ) * factorHerm u (x p) (x q)) =
      ((∑ p : Fin e, ∑ q : Fin e, v p * Q p q * v q : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [x, factorHerm_smul_left, factorHerm_smul_right, factorHerm_basis, ite_true,
      Complex.conj_ofReal, mul_one]
    push_cast; ring
  rw [hval, Complex.ofReal_re] at hpos
  exact hpos

/-- Elementary `2 × 2` real Cholesky decomposition: every symmetric positive semidefinite `2 × 2`
real matrix is the sum of two rank-`1` outer products `v₁ v₁^T + v₂ v₂^T`. -/
theorem symm_psd_two_eq_add_rankOne (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (hSymm : Q.IsSymm)
    (hPSD : ∀ v : Fin 2 → ℝ, 0 ≤ ∑ p : Fin 2, ∑ q : Fin 2, v p * Q p q * v q) :
    ∃ v₁ v₂ : Fin 2 → ℝ, ∀ p q : Fin 2, Q p q = v₁ p * v₁ q + v₂ p * v₂ q := by
  have hsym01 : Q 1 0 = Q 0 1 := congrFun (congrFun hSymm 0) 1
  have hquad : ∀ a b : ℝ, 0 ≤ a * a * Q 0 0 + 2 * a * b * Q 0 1 + b * b * Q 1 1 := by
    intro a b
    have h := hPSD ![a, b]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hsym01] at h
    linarith
  have h00 : 0 ≤ Q 0 0 := by have := hquad 1 0; linarith
  have h11 : 0 ≤ Q 1 1 := by have := hquad 0 1; linarith
  by_cases hpos : 0 < Q 0 0
  · have hdet_mul : 0 ≤ Q 0 0 * (Q 0 0 * Q 1 1 - Q 0 1 * Q 0 1) := by
      have h := hquad (-Q 0 1) (Q 0 0)
      linarith
    have hdet : 0 ≤ Q 0 0 * Q 1 1 - Q 0 1 * Q 0 1 :=
      nonneg_of_mul_nonneg_right hdet_mul hpos
    let s₀ : ℝ := Real.sqrt (Q 0 0)
    have hs₀_ne : s₀ ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hs₀_sq : s₀ * s₀ = Q 0 0 := Real.mul_self_sqrt h00
    let s₁ : ℝ := Real.sqrt (Q 0 0 * Q 1 1 - Q 0 1 * Q 0 1)
    have hs₁_sq : s₁ * s₁ = Q 0 0 * Q 1 1 - Q 0 1 * Q 0 1 := Real.mul_self_sqrt hdet
    refine ⟨![s₀, Q 0 1 / s₀], ![0, s₁ / s₀], fun p q => ?_⟩
    fin_cases p <;> fin_cases q <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    · linarith [hs₀_sq]
    · field_simp [hs₀_ne]; ring
    · rw [hsym01]; field_simp [hs₀_ne]; ring
    · have hcalc : (Q 0 1 / s₀) * (Q 0 1 / s₀) + (s₁ / s₀) * (s₁ / s₀) =
          (Q 0 1 * Q 0 1 + s₁ * s₁) / (s₀ * s₀) := by ring
      rw [hcalc, hs₁_sq, hs₀_sq]
      have hQ00_ne : Q 0 0 ≠ 0 := hpos.ne'
      field_simp [hQ00_ne]
      ring
  · have hQ00_zero : Q 0 0 = 0 := le_antisymm (not_lt.mp hpos) h00
    have hQ01_zero : Q 0 1 = 0 := by
      by_contra hne
      have h := hquad (-(Q 1 1 + 1) / (2 * Q 0 1)) 1
      rw [hQ00_zero] at h
      have hsimp : 2 * (-(Q 1 1 + 1) / (2 * Q 0 1)) * 1 * Q 0 1 + 1 * 1 * Q 1 1 = -1 := by
        field_simp [hne]; ring
      linarith
    let s₁ : ℝ := Real.sqrt (Q 1 1)
    have hs₁_sq : s₁ * s₁ = Q 1 1 := Real.mul_self_sqrt h11
    refine ⟨![0, s₁], ![0, 0], fun p q => ?_⟩
    fin_cases p <;> fin_cases q <;>
      simp [hQ00_zero, hQ01_zero, hsym01, hs₁_sq]

/-- On `A × A` (`g ≥ 1`), every `δ ∈ Psef¹_can(A × A)` decomposes as the sum of two rank-`1`
canonical divisors `rankOneDivisor L R 2 v₁ + rankOneDivisor L R 2 v₂`. -/
theorem canonicalPsef1_two_eq_add_rankOne
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g : ℕ} (hg : 1 ≤ g) (hB : Nonempty (PrincipalMarking R (Fin g)))
    {δ : TorusDeRhamCohomology (powerLattice L 2) 2}
    (hδ : δ ∈ CanonicalPsef1Cone L R 2) :
    ∃ v₁ v₂ : Fin 2 → ℝ, δ = rankOneDivisor L R 2 v₁ + rankOneDivisor L R 2 v₂ := by
  obtain ⟨u, hu⟩ := exists_riemannOrthonormalBasis R hB
  obtain ⟨Q, hSymm, hQeq⟩ := canonicalDivisor_eq_divisorOfSymMatrix L R hδ.2
  rw [hQeq] at hδ
  obtain ⟨v₁, v₂, hv⟩ := symm_psd_two_eq_add_rankOne Q hSymm
    (canonicalPsef1_psd_matrix L R hg u hu Q hSymm hδ)
  refine ⟨v₁, v₂, ?_⟩
  let M₁ : Matrix (Fin 2) (Fin 2) ℝ := fun p q => v₁ p * v₁ q
  let M₂ : Matrix (Fin 2) (Fin 2) ℝ := fun p q => v₂ p * v₂ q
  have hQmat : Q = M₁ + M₂ := by
    ext p q; exact hv p q
  rw [hQeq, hQmat, divisorOfSymMatrix_add]
  rfl

/-- Cone of finite `ℝ_{≥ 0}`-linear combinations of `k`-fold cup products of rank-`1` canonical
divisors on `A^e`. -/
def RankOneProductCone
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    (e k : ℕ) : Set (TorusDeRhamCohomology (powerLattice L e) (2 * k)) :=
  {α | ∃ (m : ℕ) (c : Fin m → ℝ) (v : Fin m → Fin k → (Fin e → ℝ)),
    (∀ r, 0 ≤ c r) ∧
    α = ∑ r : Fin m, (c r : ℂ) •
      torusIterCupProduct (powerLattice L e) k (fun j => rankOneDivisor L R e (v r j))}

theorem rankOneProductCone_zero
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L) (e k : ℕ) :
    (0 : TorusDeRhamCohomology (powerLattice L e) (2 * k)) ∈ RankOneProductCone L R e k :=
  ⟨0, Fin.elim0, Fin.elim0, fun r => Fin.elim0 r, by simp⟩

theorem rankOneProductCone_real_smul
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    (e k : ℕ) {a : ℝ} (ha : 0 ≤ a)
    {α : TorusDeRhamCohomology (powerLattice L e) (2 * k)}
    (hα : α ∈ RankOneProductCone L R e k) :
    (a : ℂ) • α ∈ RankOneProductCone L R e k := by
  obtain ⟨m, c, v, hc, rfl⟩ := hα
  refine ⟨m, fun r => a * c r, v, fun r => mul_nonneg ha (hc r), ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => by rw [Complex.ofReal_mul, smul_smul]

theorem rankOneProductCone_add
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L) (e k : ℕ)
    {α β : TorusDeRhamCohomology (powerLattice L e) (2 * k)}
    (hα : α ∈ RankOneProductCone L R e k) (hβ : β ∈ RankOneProductCone L R e k) :
    α + β ∈ RankOneProductCone L R e k := by
  obtain ⟨m₁, c₁, v₁, hc₁, rfl⟩ := hα
  obtain ⟨m₂, c₂, v₂, hc₂, rfl⟩ := hβ
  refine ⟨m₁ + m₂, Fin.append c₁ c₂, Fin.append v₁ v₂, ?_, ?_⟩
  · intro r
    exact Fin.addCases (m := m₁) (n := m₂) (motive := fun r => 0 ≤ Fin.append c₁ c₂ r)
      (fun i => by simpa [Fin.append_left] using hc₁ i)
      (fun j => by simpa [Fin.append_right] using hc₂ j) r
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]

theorem rankOneProductCone_sum {ι : Type*}
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L) (e k : ℕ)
    (s : Finset ι) (f : ι → TorusDeRhamCohomology (powerLattice L e) (2 * k))
    (hf : ∀ i ∈ s, f i ∈ RankOneProductCone L R e k) :
    (∑ i ∈ s, f i) ∈ RankOneProductCone L R e k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rankOneProductCone_zero]
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact rankOneProductCone_add L R e k (hf i (Finset.mem_insert_self i s))
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem iterCup_pairRankOne_prefix
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    (e k : ℕ) :
    ∀ (m : ℕ) (_ : m ≤ k) (δ : Fin k → TorusDeRhamCohomology (powerLattice L e) 2),
      (∀ j : Fin k, j.1 < m →
        ∃ v₁ v₂ : Fin e → ℝ, δ j = rankOneDivisor L R e v₁ + rankOneDivisor L R e v₂) →
      (∀ j : Fin k, m ≤ j.1 → ∃ v : Fin e → ℝ, δ j = rankOneDivisor L R e v) →
      torusIterCupProduct (powerLattice L e) k δ ∈ RankOneProductCone L R e k
  | 0, _, δ, _, hsingle => by
      choose v hv using fun j : Fin k => hsingle j (Nat.zero_le j.1)
      refine ⟨1, fun _ => 1, fun _ => v, fun _ => zero_le_one, ?_⟩
      rw [Fin.sum_univ_one]
      simp only [Complex.ofReal_one, one_smul]
      congr 1; funext j; exact hv j
  | m + 1, hm, δ, hpair, hsingle => by
      let i₀ : Fin k := ⟨m, hm⟩
      obtain ⟨v₁, v₂, hvi₀⟩ := hpair i₀ (Nat.lt_succ_self m)
      have hupd : δ = Function.update δ i₀ (rankOneDivisor L R e v₁ + rankOneDivisor L R e v₂) := by
        rw [← hvi₀, Function.update_eq_self]
      rw [hupd, torusIterCupProduct_update_add]
      refine rankOneProductCone_add L R e k ?_ ?_
      · exact iterCup_pairRankOne_prefix L R e k m (Nat.le_of_succ_le hm) _
          (fun j hj => by
            have hne : j ≠ i₀ := fun h => by subst h; exact Nat.lt_irrefl m hj
            rw [Function.update_of_ne hne]
            exact hpair j (Nat.lt_succ_of_lt hj))
          (fun j hj => by
            by_cases heq : j = i₀
            · subst heq; exact ⟨v₁, by simp⟩
            · rw [Function.update_of_ne heq]
              exact hsingle j (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hj fun h => heq (Fin.ext h.symm))))
      · exact iterCup_pairRankOne_prefix L R e k m (Nat.le_of_succ_le hm) _
          (fun j hj => by
            have hne : j ≠ i₀ := fun h => by subst h; exact Nat.lt_irrefl m hj
            rw [Function.update_of_ne hne]
            exact hpair j (Nat.lt_succ_of_lt hj))
          (fun j hj => by
            by_cases heq : j = i₀
            · subst heq; exact ⟨v₂, by simp⟩
            · rw [Function.update_of_ne heq]
              exact hsingle j (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hj fun h => heq (Fin.ext h.symm))))

/-- **Exact Rank-`1` Product Characterization of `Sym^k Psef¹_can(A × A)` (`g ≥ 1`)**:
`SymPsef1CanonicalCone L R 2 k = RankOneProductCone L R 2 k`. -/
theorem symPsef1Canonical_two_eq_rankOneProductCone
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g : ℕ} (hg : 1 ≤ g) (hB : Nonempty (PrincipalMarking R (Fin g))) (k : ℕ) :
    SymPsef1CanonicalCone L R 2 k = RankOneProductCone L R 2 k := by
  apply Set.Subset.antisymm
  · rintro α ⟨m, c, δ, hδ, rfl⟩
    refine rankOneProductCone_sum L R 2 k Finset.univ _ fun r _ => ?_
    refine rankOneProductCone_real_smul L R 2 k (hδ r).1 ?_
    exact iterCup_pairRankOne_prefix L R 2 k k (le_refl k) (δ r)
      (fun j _ => canonicalPsef1_two_eq_add_rankOne L R hg hB ((hδ r).2 j))
      (fun j hj => absurd j.2 (not_lt_of_ge hj))
  · rintro α ⟨m, c, v, hc, rfl⟩
    exact ⟨m, c, fun r j => rankOneDivisor L R 2 (v r j),
      fun r => ⟨hc r, fun j => rankOneDivisor_mem_canonicalPsef1 L R hB 2 (v r j)⟩, rfl⟩

theorem factorThetaClass_eq_rankOneDivisor
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    (e : ℕ) (r₀ : Fin e) :
    factorThetaClass L R e r₀ =
      rankOneDivisor L R e (fun i : Fin e => if i = r₀ then (1 : ℝ) else 0) := by
  let δ : Fin e → ℝ := fun i => if i = r₀ then 1 else 0
  change factorThetaClass L R e r₀ = rankOneDivisor L R e δ
  unfold rankOneDivisor divisorOfSymMatrix
  dsimp only
  have h1 :
      (∑ r : Fin e, (((δ r * δ r : ℝ)) : ℂ) • factorThetaClass L R e r) =
      factorThetaClass L R e r₀ := by
    rw [Finset.sum_eq_single r₀]
    · simp [δ]
    · intro r _ hr; simp [δ, hr]
    · simp
  rw [h1]
  symm
  rw [add_eq_left]
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
  by_cases hpq : p = q
  · simp [hpq]
  · by_cases hp : p = r₀
    · subst hp
      have hq : q ≠ p := Ne.symm hpq
      simp [hpq, δ, hq]
    · simp [hpq, δ, hp]

theorem factorThetaClass_mem_canonicalPsef1
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g : ℕ} (hB : Nonempty (PrincipalMarking R (Fin g))) (e : ℕ) (r₀ : Fin e) :
    factorThetaClass L R e r₀ ∈ CanonicalPsef1Cone L R e := by
  rw [factorThetaClass_eq_rankOneDivisor]
  exact rankOneDivisor_mem_canonicalPsef1 L R hB e _

theorem canonicalDivisorSpace_zero
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L) (e : ℕ) :
    (0 : TorusDeRhamCohomology (powerLattice L e) 2) ∈ CanonicalDivisorSpace L R e :=
  ⟨fun _ => 0, fun _ _ => 0, fun _ => rfl, by simp⟩

theorem canonicalDivisorSpace_add
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L) (e : ℕ)
    {δ₁ δ₂ : TorusDeRhamCohomology (powerLattice L e) 2}
    (h₁ : δ₁ ∈ CanonicalDivisorSpace L R e) (h₂ : δ₂ ∈ CanonicalDivisorSpace L R e) :
    δ₁ + δ₂ ∈ CanonicalDivisorSpace L R e := by
  obtain ⟨a₁, b₁, hb₁, rfl⟩ := h₁
  obtain ⟨a₂, b₂, hb₂, rfl⟩ := h₂
  refine ⟨fun r => a₁ r + a₂ r, fun p q => b₁ p q + b₂ p q,
    fun r => by simp [hb₁ r, hb₂ r], ?_⟩
  simp only [Complex.ofReal_add, add_smul, Finset.sum_add_distrib]
  abel

theorem canonicalDivisorSpace_real_smul
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L) (e : ℕ)
    (t : ℝ) {δ : TorusDeRhamCohomology (powerLattice L e) 2}
    (hδ : δ ∈ CanonicalDivisorSpace L R e) :
    (t : ℂ) • δ ∈ CanonicalDivisorSpace L R e := by
  obtain ⟨a, b, hb, rfl⟩ := hδ
  refine ⟨fun r => t * a r, fun p q => t * b p q, fun r => by simp [hb r], ?_⟩
  simp only [Complex.ofReal_mul, mul_smul, Finset.smul_sum, smul_add]

theorem canonicalDivisorSpace_sum {ι : Type*}
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L) (e : ℕ)
    (s : Finset ι) (f : ι → TorusDeRhamCohomology (powerLattice L e) 2)
    (hf : ∀ i ∈ s, f i ∈ CanonicalDivisorSpace L R e) :
    (∑ i ∈ s, f i) ∈ CanonicalDivisorSpace L R e := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [canonicalDivisorSpace_zero]
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact canonicalDivisorSpace_add L R e (hf i (Finset.mem_insert_self i s))
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem factorThetaClass_mem_canonicalDivisorSpace
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    (e : ℕ) (r₀ : Fin e) :
    factorThetaClass L R e r₀ ∈ CanonicalDivisorSpace L R e := by
  rw [factorThetaClass_eq_rankOneDivisor]
  exact divisorOfSymMatrix_mem_canonicalDivisorSpace L R e _

theorem poincareCrossClass_mem_canonicalDivisorSpace
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    (e : ℕ) {p q : Fin e} (hpq : p ≠ q) :
    poincareCrossClass L R e p q ∈ CanonicalDivisorSpace L R e := by
  refine ⟨fun _ => 0, fun i j => if i = p ∧ j = q then 1 else 0, ?_, ?_⟩
  · intro r
    have hne : ¬ (r = p ∧ r = q) := by
      rintro ⟨rfl, h⟩
      exact hpq h
    simp [hne]
  · simp only [Complex.ofReal_zero, zero_smul, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single q]
      · simp
      · intro j _ hj; simp [hj]
      · simp
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => by simp [hi]
    · simp

theorem canonicalCycleSpace_zero
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L) (e k : ℕ) :
    (0 : TorusDeRhamCohomology (powerLattice L e) (2 * k)) ∈ CanonicalCycleSpace L R e k :=
  ⟨0, Fin.elim0, Fin.elim0, fun r => Fin.elim0 r, by simp⟩

theorem canonicalCycleSpace_add
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L) (e k : ℕ)
    {α β : TorusDeRhamCohomology (powerLattice L e) (2 * k)}
    (hα : α ∈ CanonicalCycleSpace L R e k) (hβ : β ∈ CanonicalCycleSpace L R e k) :
    α + β ∈ CanonicalCycleSpace L R e k := by
  obtain ⟨m₁, c₁, δ₁, h₁, rfl⟩ := hα
  obtain ⟨m₂, c₂, δ₂, h₂, rfl⟩ := hβ
  refine ⟨m₁ + m₂, Fin.append c₁ c₂, Fin.append δ₁ δ₂, ?_, ?_⟩
  · intro r j
    exact Fin.addCases (m := m₁) (n := m₂)
      (motive := fun r => Fin.append δ₁ δ₂ r j ∈ CanonicalDivisorSpace L R e)
      (fun i => by simpa [Fin.append_left] using h₁ i j)
      (fun i => by simpa [Fin.append_right] using h₂ i j) r
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]

theorem canonicalCycleSpace_real_smul
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L) (e k : ℕ)
    (t : ℝ) {α : TorusDeRhamCohomology (powerLattice L e) (2 * k)}
    (hα : α ∈ CanonicalCycleSpace L R e k) :
    (t : ℂ) • α ∈ CanonicalCycleSpace L R e k := by
  obtain ⟨m, c, δ, hδ, rfl⟩ := hα
  refine ⟨m, fun r => t * c r, δ, hδ, ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => by rw [Complex.ofReal_mul, smul_smul]

theorem canonicalCycleSpace_neg
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L) (e k : ℕ)
    {α : TorusDeRhamCohomology (powerLattice L e) (2 * k)}
    (hα : α ∈ CanonicalCycleSpace L R e k) :
    -α ∈ CanonicalCycleSpace L R e k := by
  have h := canonicalCycleSpace_real_smul L R e k (-1) hα
  simpa using h

theorem canonicalCycleSpace_sub
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L) (e k : ℕ)
    {α β : TorusDeRhamCohomology (powerLattice L e) (2 * k)}
    (hα : α ∈ CanonicalCycleSpace L R e k) (hβ : β ∈ CanonicalCycleSpace L R e k) :
    α - β ∈ CanonicalCycleSpace L R e k := by
  rw [sub_eq_add_neg]
  exact canonicalCycleSpace_add L R e k hα (canonicalCycleSpace_neg L R e k hβ)

theorem canonicalCycleSpace_sum {ι : Type*}
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L) (e k : ℕ)
    (s : Finset ι) (f : ι → TorusDeRhamCohomology (powerLattice L e) (2 * k))
    (hf : ∀ i ∈ s, f i ∈ CanonicalCycleSpace L R e k) :
    (∑ i ∈ s, f i) ∈ CanonicalCycleSpace L R e k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [canonicalCycleSpace_zero]
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact canonicalCycleSpace_add L R e k (hf i (Finset.mem_insert_self i s))
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem torusIterCupProduct_mem_canonicalCycleSpace
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L) (e k : ℕ)
    (δ : Fin k → TorusDeRhamCohomology (powerLattice L e) 2)
    (hδ : ∀ j, δ j ∈ CanonicalDivisorSpace L R e) :
    torusIterCupProduct (powerLattice L e) k δ ∈ CanonicalCycleSpace L R e k :=
  ⟨1, fun _ => 1, fun _ => δ, fun _ => hδ, by rw [Fin.sum_univ_one]; simp⟩

theorem canonicalDivisor_cup_canonicalCycle
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L) (e k : ℕ)
    {δ₀ : TorusDeRhamCohomology (powerLattice L e) 2}
    {β : TorusDeRhamCohomology (powerLattice L e) (2 * k)}
    (hδ₀ : δ₀ ∈ CanonicalDivisorSpace L R e) (hβ : β ∈ CanonicalCycleSpace L R e k) :
    cast (congrArg (TorusDeRhamCohomology (powerLattice L e))
        (by omega : 2 + 2 * k = 2 * (k + 1)))
      (torusCupProduct (powerLattice L e) 2 (2 * k) δ₀ β) ∈
      CanonicalCycleSpace L R e (k + 1) := by
  have h2k : 2 + 2 * k = 2 * (k + 1) := by omega
  obtain ⟨m, c, δ, hδ, rfl⟩ := hβ
  rw [torusCupProduct_sum_right, cohom_cast_sum (powerLattice L e) h2k]
  refine canonicalCycleSpace_sum L R e (k + 1) Finset.univ _ fun r _ => ?_
  rw [torusCupProduct_csmul_right, cohom_cast_csmul (powerLattice L e) h2k]
  refine canonicalCycleSpace_real_smul L R e (k + 1) (c r) ?_
  let D : Fin (k + 1) → TorusDeRhamCohomology (powerLattice L e) 2 := Fin.cons δ₀ (δ r)
  have h0 : D 0 = δ₀ := rfl
  have hsucc : D ∘ Fin.succ = δ r := by funext j; rfl
  have heq :
      cast (congrArg (TorusDeRhamCohomology (powerLattice L e)) h2k)
        (torusCupProduct (powerLattice L e) 2 (2 * k) δ₀
          (torusIterCupProduct (powerLattice L e) k (δ r))) =
      torusIterCupProduct (powerLattice L e) (k + 1) D := by
    change _ = cast (congrArg (TorusDeRhamCohomology (powerLattice L e)) h2k)
      (torusCupProduct (powerLattice L e) 2 (2 * k) (D 0)
        (torusIterCupProduct (powerLattice L e) k (D ∘ Fin.succ)))
    rw [h0, hsucc]
  rw [heq]
  exact torusIterCupProduct_mem_canonicalCycleSpace L R e (k + 1) D fun j =>
    Fin.cases hδ₀ (fun j₀ => hδ r j₀) j

theorem canonicalPsef1_cup_strongCanonical
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L) (e k : ℕ)
    {δ₀ : TorusDeRhamCohomology (powerLattice L e) 2}
    {β : TorusDeRhamCohomology (powerLattice L e) (2 * k)}
    (hδ₀ : δ₀ ∈ CanonicalPsef1Cone L R e) (hβ : β ∈ StrongCanonicalCone L R e k) :
    cast (congrArg (TorusDeRhamCohomology (powerLattice L e))
        (by omega : 2 + 2 * k = 2 * (k + 1)))
      (torusCupProduct (powerLattice L e) 2 (2 * k) δ₀ β) ∈
      StrongCanonicalCone L R e (k + 1) :=
  ⟨strongPositive_one_cup_strongPositive (powerLattice L e) k hδ₀.1 hβ.1,
    canonicalDivisor_cup_canonicalCycle L R e k hδ₀.2 hβ.2⟩

end CanonicalPolarizations

/-! ### 6. Linear cohomology pullback, factor retractions `A^{e₀} ↔ A^e`, and strict-separation lifts -/

section PullbackAndFactorRetractions

theorem covector_cast_compCLM
    {W₁ W₂ : Type*} [TopologicalSpace W₁] [AddCommGroup W₁] [Module ℝ W₁]
    [TopologicalSpace W₂] [AddCommGroup W₂] [Module ℝ W₂]
    {m₁ m₂ : ℕ} (h : m₁ = m₂) (a : W₂ [⋀^Fin m₁]→L[ℝ] ℂ) (g : W₁ →L[ℝ] W₂) :
    cast (congrArg (fun n => W₁ [⋀^Fin n]→L[ℝ] ℂ) h) (a.compContinuousLinearMap g) =
      (cast (congrArg (fun n => W₂ [⋀^Fin n]→L[ℝ] ℂ) h) a).compContinuousLinearMap g := by
  subst h; rfl

/-- Pullback of torus de Rham cohomology along a continuous `ℂ`-linear map `f : W₁ →L[ℂ] W₂`
via translation-invariant covector representatives. -/
def pullbackLinearCohom
    {W₁ W₂ : Type*} [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedSpace ℂ W₁]
    [IsScalarTower ℝ ℂ W₁] [FiniteDimensional ℝ W₁]
    [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] [NormedSpace ℂ W₂]
    [IsScalarTower ℝ ℂ W₂] [FiniteDimensional ℝ W₂]
    (Λ₁ : Submodule ℤ W₁) [DiscreteTopology Λ₁] [IsZLattice ℝ Λ₁]
    (Λ₂ : Submodule ℤ W₂) [DiscreteTopology Λ₂] [IsZLattice ℝ Λ₂]
    (f : W₁ →L[ℂ] W₂) (n : ℕ) :
    TorusDeRhamCohomology Λ₂ n →ₗ[ℂ] TorusDeRhamCohomology Λ₁ n where
  toFun α :=
    torusDeRhamEquiv Λ₁ n
      (((torusDeRhamEquiv Λ₂ n).symm α).compContinuousLinearMap (f.restrictScalars ℝ))
  map_add' α β := by
    have hcomp :
        (((torusDeRhamEquiv Λ₂ n).symm (α + β)).compContinuousLinearMap (f.restrictScalars ℝ)) =
        (((torusDeRhamEquiv Λ₂ n).symm α).compContinuousLinearMap (f.restrictScalars ℝ)) +
          (((torusDeRhamEquiv Λ₂ n).symm β).compContinuousLinearMap (f.restrictScalars ℝ)) := by
      rw [map_add]
      ext v; rfl
    rw [hcomp, map_add]
  map_smul' c α := by
    simp only [RingHom.id_apply]
    have hcomp :
        (((torusDeRhamEquiv Λ₂ n).symm (c • α)).compContinuousLinearMap (f.restrictScalars ℝ)) =
        c • (((torusDeRhamEquiv Λ₂ n).symm α).compContinuousLinearMap (f.restrictScalars ℝ)) := by
      rw [LinearEquiv.map_smul]
      ext v; rfl
    rw [hcomp, LinearEquiv.map_smul]

section PullbackProps

variable {W₁ W₂ W₃ : Type*}
  [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedSpace ℂ W₁]
  [IsScalarTower ℝ ℂ W₁] [FiniteDimensional ℝ W₁]
  [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] [NormedSpace ℂ W₂]
  [IsScalarTower ℝ ℂ W₂] [FiniteDimensional ℝ W₂]
  [NormedAddCommGroup W₃] [NormedSpace ℝ W₃] [NormedSpace ℂ W₃]
  [IsScalarTower ℝ ℂ W₃] [FiniteDimensional ℝ W₃]

theorem pullbackLinearCohom_equiv
    (Λ₁ : Submodule ℤ W₁) [DiscreteTopology Λ₁] [IsZLattice ℝ Λ₁]
    (Λ₂ : Submodule ℤ W₂) [DiscreteTopology Λ₂] [IsZLattice ℝ Λ₂]
    (f : W₁ →L[ℂ] W₂) (n : ℕ) (a : W₂ [⋀^Fin n]→L[ℝ] ℂ) :
    pullbackLinearCohom Λ₁ Λ₂ f n (torusDeRhamEquiv Λ₂ n a) =
      torusDeRhamEquiv Λ₁ n (a.compContinuousLinearMap (f.restrictScalars ℝ)) := by
  change torusDeRhamEquiv Λ₁ n
    (((torusDeRhamEquiv Λ₂ n).symm (torusDeRhamEquiv Λ₂ n a)).compContinuousLinearMap
      (f.restrictScalars ℝ)) = _
  rw [LinearEquiv.symm_apply_apply]

theorem symm_pullbackLinearCohom
    (Λ₁ : Submodule ℤ W₁) [DiscreteTopology Λ₁] [IsZLattice ℝ Λ₁]
    (Λ₂ : Submodule ℤ W₂) [DiscreteTopology Λ₂] [IsZLattice ℝ Λ₂]
    (f : W₁ →L[ℂ] W₂) (n : ℕ) (α : TorusDeRhamCohomology Λ₂ n) :
    (torusDeRhamEquiv Λ₁ n).symm (pullbackLinearCohom Λ₁ Λ₂ f n α) =
      ((torusDeRhamEquiv Λ₂ n).symm α).compContinuousLinearMap (f.restrictScalars ℝ) := by
  change (torusDeRhamEquiv Λ₁ n).symm
    (torusDeRhamEquiv Λ₁ n
      (((torusDeRhamEquiv Λ₂ n).symm α).compContinuousLinearMap (f.restrictScalars ℝ))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem pullbackLinearCohom_id
    (Λ₁ : Submodule ℤ W₁) [DiscreteTopology Λ₁] [IsZLattice ℝ Λ₁]
    (n : ℕ) (α : TorusDeRhamCohomology Λ₁ n) :
    pullbackLinearCohom Λ₁ Λ₁ (ContinuousLinearMap.id ℂ W₁) n α = α := by
  have hcomp :
      (((torusDeRhamEquiv Λ₁ n).symm α).compContinuousLinearMap
        ((ContinuousLinearMap.id ℂ W₁).restrictScalars ℝ)) =
      (torusDeRhamEquiv Λ₁ n).symm α := by
    ext v; rfl
  change torusDeRhamEquiv Λ₁ n
      (((torusDeRhamEquiv Λ₁ n).symm α).compContinuousLinearMap
        ((ContinuousLinearMap.id ℂ W₁).restrictScalars ℝ)) = α
  rw [hcomp, LinearEquiv.apply_symm_apply]

theorem pullbackLinearCohom_comp
    (Λ₁ : Submodule ℤ W₁) [DiscreteTopology Λ₁] [IsZLattice ℝ Λ₁]
    (Λ₂ : Submodule ℤ W₂) [DiscreteTopology Λ₂] [IsZLattice ℝ Λ₂]
    (Λ₃ : Submodule ℤ W₃) [DiscreteTopology Λ₃] [IsZLattice ℝ Λ₃]
    (f : W₁ →L[ℂ] W₂) (g : W₂ →L[ℂ] W₃) (n : ℕ) (α : TorusDeRhamCohomology Λ₃ n) :
    pullbackLinearCohom Λ₁ Λ₂ f n (pullbackLinearCohom Λ₂ Λ₃ g n α) =
      pullbackLinearCohom Λ₁ Λ₃ (g.comp f) n α := by
  apply (torusDeRhamEquiv Λ₁ n).symm.injective
  rw [symm_pullbackLinearCohom, symm_pullbackLinearCohom, symm_pullbackLinearCohom]
  rfl

theorem pullbackLinearCohom_cast
    (Λ₁ : Submodule ℤ W₁) [DiscreteTopology Λ₁] [IsZLattice ℝ Λ₁]
    (Λ₂ : Submodule ℤ W₂) [DiscreteTopology Λ₂] [IsZLattice ℝ Λ₂]
    (f : W₁ →L[ℂ] W₂) {m₁ m₂ : ℕ} (h : m₁ = m₂) (α : TorusDeRhamCohomology Λ₂ m₁) :
    pullbackLinearCohom Λ₁ Λ₂ f m₂ (cast (congrArg (TorusDeRhamCohomology Λ₂) h) α) =
      cast (congrArg (TorusDeRhamCohomology Λ₁) h) (pullbackLinearCohom Λ₁ Λ₂ f m₁ α) := by
  subst h; rfl

theorem pullbackLinearCohom_cup
    (Λ₁ : Submodule ℤ W₁) [DiscreteTopology Λ₁] [IsZLattice ℝ Λ₁]
    (Λ₂ : Submodule ℤ W₂) [DiscreteTopology Λ₂] [IsZLattice ℝ Λ₂]
    (f : W₁ →L[ℂ] W₂) (m n : ℕ)
    (α : TorusDeRhamCohomology Λ₂ m) (β : TorusDeRhamCohomology Λ₂ n) :
    pullbackLinearCohom Λ₁ Λ₂ f (m + n) (torusCupProduct Λ₂ m n α β) =
      torusCupProduct Λ₁ m n
        (pullbackLinearCohom Λ₁ Λ₂ f m α) (pullbackLinearCohom Λ₁ Λ₂ f n β) := by
  unfold torusCupProduct
  rw [pullbackLinearCohom_equiv, symm_pullbackLinearCohom, symm_pullbackLinearCohom,
    wedgeCovector_compContinuousLinearMap]

theorem pullbackLinearCohom_iterCup
    (Λ₁ : Submodule ℤ W₁) [DiscreteTopology Λ₁] [IsZLattice ℝ Λ₁]
    (Λ₂ : Submodule ℤ W₂) [DiscreteTopology Λ₂] [IsZLattice ℝ Λ₂]
    (f : W₁ →L[ℂ] W₂) :
    ∀ (k : ℕ) (δ : Fin k → TorusDeRhamCohomology Λ₂ 2),
      pullbackLinearCohom Λ₁ Λ₂ f (2 * k) (torusIterCupProduct Λ₂ k δ) =
        torusIterCupProduct Λ₁ k (fun j => pullbackLinearCohom Λ₁ Λ₂ f 2 (δ j))
  | 0, _ => by
      simp only [torusIterCupProduct, pullbackLinearCohom_equiv]
      congr 1
  | k + 1, δ => by
      have h2k : 2 + 2 * k = 2 * (k + 1) := by omega
      change pullbackLinearCohom Λ₁ Λ₂ f (2 * (k + 1))
        (cast (congrArg (TorusDeRhamCohomology Λ₂) h2k)
          (torusCupProduct Λ₂ 2 (2 * k) (δ 0) (torusIterCupProduct Λ₂ k (δ ∘ Fin.succ)))) = _
      rw [pullbackLinearCohom_cast Λ₁ Λ₂ f h2k, pullbackLinearCohom_cup,
        pullbackLinearCohom_iterCup Λ₁ Λ₂ f k (δ ∘ Fin.succ)]
      rfl

theorem pullbackLinearCohom_elem11
    (Λ₁ : Submodule ℤ W₁) [DiscreteTopology Λ₁] [IsZLattice ℝ Λ₁]
    (Λ₂ : Submodule ℤ W₂) [DiscreteTopology Λ₂] [IsZLattice ℝ Λ₂]
    (f : W₁ →L[ℂ] W₂) (φ : W₂ →L[ℂ] ℂ) :
    pullbackLinearCohom Λ₁ Λ₂ f 2 (torusDeRhamEquiv Λ₂ 2 (elementaryPositive11Covector φ)) =
      torusDeRhamEquiv Λ₁ 2 (elementaryPositive11Covector (φ.comp f)) := by
  rw [pullbackLinearCohom_equiv, elementaryPositive11Covector_compCLM]

theorem pullbackLinearCohom_decomposableStrong
    (Λ₁ : Submodule ℤ W₁) [DiscreteTopology Λ₁] [IsZLattice ℝ Λ₁]
    (Λ₂ : Submodule ℤ W₂) [DiscreteTopology Λ₂] [IsZLattice ℝ Λ₂]
    (f : W₁ →L[ℂ] W₂) (k : ℕ) (ℓ : Fin k → (W₂ →L[ℂ] ℂ)) :
    pullbackLinearCohom Λ₁ Λ₂ f (2 * k) (decomposableStrongClass Λ₂ k ℓ) =
      decomposableStrongClass Λ₁ k (fun j => (ℓ j).comp f) := by
  unfold decomposableStrongClass
  rw [pullbackLinearCohom_iterCup]
  congr 1
  funext j
  exact pullbackLinearCohom_elem11 Λ₁ Λ₂ f (ℓ j)

theorem pullbackLinearCohom_strongPositive
    (Λ₁ : Submodule ℤ W₁) [DiscreteTopology Λ₁] [IsZLattice ℝ Λ₁]
    (Λ₂ : Submodule ℤ W₂) [DiscreteTopology Λ₂] [IsZLattice ℝ Λ₂]
    (f : W₁ →L[ℂ] W₂) (k : ℕ)
    {α : TorusDeRhamCohomology Λ₂ (2 * k)} (hα : α ∈ StrongPositiveCone Λ₂ k) :
    pullbackLinearCohom Λ₁ Λ₂ f (2 * k) α ∈ StrongPositiveCone Λ₁ k := by
  obtain ⟨m, c, ℓ, hc, rfl⟩ := hα
  refine ⟨m, c, fun r j => (ℓ r j).comp f, hc, ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_smul, pullbackLinearCohom_decomposableStrong]

omit [FiniteDimensional ℝ W₁] [FiniteDimensional ℝ W₂] in
private theorem curryLeft_compCLM {n : ℕ}
    (f : W₁ →L[ℂ] W₂) (z : W₁) (a : W₂ [⋀^Fin (n + 1)]→L[ℝ] ℂ) :
    (a.compContinuousLinearMap (f.restrictScalars ℝ)).curryLeft z =
      (a.curryLeft (f z)).compContinuousLinearMap (f.restrictScalars ℝ) := by
  ext v
  change a (f.restrictScalars ℝ ∘ Matrix.vecCons z v) =
    a (Matrix.vecCons (f z) (f.restrictScalars ℝ ∘ v))
  congr 1
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

omit [FiniteDimensional ℝ W₁] [FiniteDimensional ℝ W₂] in
theorem holoInterior_compCLM {n : ℕ}
    (f : W₁ →L[ℂ] W₂) (y : W₁) (a : W₂ [⋀^Fin (n + 1)]→L[ℝ] ℂ) :
    holoInterior y (a.compContinuousLinearMap (f.restrictScalars ℝ)) =
      (holoInterior (f y) a).compContinuousLinearMap (f.restrictScalars ℝ) := by
  ext v
  simp only [holoInterior, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply,
    curryLeft_compCLM, f.map_smul]

omit [FiniteDimensional ℝ W₁] [FiniteDimensional ℝ W₂] in
theorem antiInterior_compCLM {n : ℕ}
    (f : W₁ →L[ℂ] W₂) (x : W₁) (a : W₂ [⋀^Fin (n + 1)]→L[ℝ] ℂ) :
    antiInterior x (a.compContinuousLinearMap (f.restrictScalars ℝ)) =
      (antiInterior (f x) a).compContinuousLinearMap (f.restrictScalars ℝ) := by
  ext v
  simp only [antiInterior, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply,
    curryLeft_compCLM, f.map_smul]

omit [FiniteDimensional ℝ W₁] [FiniteDimensional ℝ W₂] in
theorem pairContraction_compCLM {n : ℕ}
    (f : W₁ →L[ℂ] W₂) (x y : W₁) (a : W₂ [⋀^Fin (n + 2)]→L[ℝ] ℂ) :
    pairContraction x y (a.compContinuousLinearMap (f.restrictScalars ℝ)) =
      (pairContraction (f x) (f y) a).compContinuousLinearMap (f.restrictScalars ℝ) := by
  ext v
  simp only [pairContraction, holoInterior_compCLM, antiInterior_compCLM,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousAlternatingMap.smul_apply]

omit [FiniteDimensional ℝ W₁] [FiniteDimensional ℝ W₂] in
theorem iterPairContraction_compCLM
    (f : W₁ →L[ℂ] W₂) :
    ∀ (k : ℕ) (x y : Fin k → W₁) (a : W₂ [⋀^Fin (2 * k)]→L[ℝ] ℂ),
      iterPairContraction k x y (a.compContinuousLinearMap (f.restrictScalars ℝ)) =
        iterPairContraction k (f ∘ x) (f ∘ y) a
  | 0, _, _, a => by
      change a (f.restrictScalars ℝ ∘ Fin.elim0) = a Fin.elim0
      congr 1; funext i; exact Fin.elim0 i
  | k + 1, x, y, a => by
      have hEq : 2 * (k + 1) = 2 * k + 2 := by omega
      change iterPairContraction k (x ∘ Fin.succ) (y ∘ Fin.succ)
        (pairContraction (x 0) (y 0)
          (cast (congrArg (fun n => W₁ [⋀^Fin n]→L[ℝ] ℂ) hEq)
            (a.compContinuousLinearMap (f.restrictScalars ℝ)))) = _
      rw [covector_cast_compCLM hEq, pairContraction_compCLM,
        iterPairContraction_compCLM f k (x ∘ Fin.succ) (y ∘ Fin.succ)]
      rfl

theorem pullbackLinearCohom_isRealHodgeType
    (Λ₁ : Submodule ℤ W₁) [DiscreteTopology Λ₁] [IsZLattice ℝ Λ₁]
    (Λ₂ : Submodule ℤ W₂) [DiscreteTopology Λ₂] [IsZLattice ℝ Λ₂]
    (f : W₁ →L[ℂ] W₂) (k : ℕ)
    {α : TorusDeRhamCohomology Λ₂ (2 * k)} (hα : IsRealHodgeTypeClass Λ₂ k α) :
    IsRealHodgeTypeClass Λ₁ k (pullbackLinearCohom Λ₁ Λ₂ f (2 * k) α) := by
  refine ⟨?_, ?_⟩
  · refine (torusDeRham_type_iff_constant Λ₁ (⟨k, by omega⟩ : Fin (2 * k + 1)) _).mpr ?_
    rw [symm_pullbackLinearCohom, hodgeWeight_iff_rotationCharacter]
    have hpure :=
      (torusDeRham_type_iff_constant Λ₂ (⟨k, by omega⟩ : Fin (2 * k + 1)) α).mp hα.1
    rw [hodgeWeight_iff_rotationCharacter] at hpure
    intro v t
    have hrot : (f.restrictScalars ℝ ∘ rotateSlots v t) = rotateSlots (f ∘ v) t := by
      funext i
      change f (Complex.exp (t • Complex.I) • v i) = Complex.exp (t • Complex.I) • f (v i)
      exact f.map_smul _ _
    change ((torusDeRhamEquiv Λ₂ (2 * k)).symm α) (f.restrictScalars ℝ ∘ rotateSlots v t) =
      Complex.exp (t • weight (2 * k) k) *
        ((torusDeRhamEquiv Λ₂ (2 * k)).symm α) (f.restrictScalars ℝ ∘ v)
    rw [hrot]
    exact hpure (f ∘ v) t
  · apply (torusDeRhamEquiv Λ₁ (2 * k)).symm.injective
    ext v
    rw [torusDeRhamEquiv_symm_conj_apply, symm_pullbackLinearCohom]
    change starRingEnd ℂ (((torusDeRhamEquiv Λ₂ (2 * k)).symm α) (f.restrictScalars ℝ ∘ v)) =
      ((torusDeRhamEquiv Λ₂ (2 * k)).symm α) (f.restrictScalars ℝ ∘ v)
    rw [← torusDeRhamEquiv_symm_conj_apply, hα.2]

theorem pullbackLinearCohom_semiPositive
    (Λ₁ : Submodule ℤ W₁) [DiscreteTopology Λ₁] [IsZLattice ℝ Λ₁]
    (Λ₂ : Submodule ℤ W₂) [DiscreteTopology Λ₂] [IsZLattice ℝ Λ₂]
    (f : W₁ →L[ℂ] W₂) (k : ℕ)
    {α : TorusDeRhamCohomology Λ₂ (2 * k)} (hα : α ∈ SemiPositiveCone Λ₂ k) :
    pullbackLinearCohom Λ₁ Λ₂ f (2 * k) α ∈ SemiPositiveCone Λ₁ k := by
  refine ⟨pullbackLinearCohom_isRealHodgeType Λ₁ Λ₂ f k hα.1, fun m c u => ?_⟩
  simp only [symm_pullbackLinearCohom, iterPairContraction_compCLM]
  exact hα.2 m c (fun r => f ∘ u r)

end PullbackProps

/-- Continuous `ℂ`-linear projection `(Fin e → V) →L[ℂ] (Fin e₀ → V)` onto the first `e₀` factors
for `e₀ ≤ e`. -/
def projPrefix (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    {e₀ e : ℕ} (he : e₀ ≤ e) : (Fin e → V) →L[ℂ] (Fin e₀ → V) :=
  ContinuousLinearMap.pi fun i : Fin e₀ =>
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin e => V)
      ⟨i.1, Nat.lt_of_lt_of_le i.2 he⟩

/-- Continuous `ℂ`-linear zero-padded inclusion `(Fin e₀ → V) →L[ℂ] (Fin e → V)` into the first
`e₀` factors. -/
def inclPrefix (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    (e₀ e : ℕ) : (Fin e₀ → V) →L[ℂ] (Fin e → V) :=
  ContinuousLinearMap.pi fun j : Fin e =>
    if h : j.1 < e₀ then
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin e₀ => V) ⟨j.1, h⟩
    else 0

theorem projPrefix_comp_inclPrefix (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    {e₀ e : ℕ} (he : e₀ ≤ e) :
    (projPrefix V he).comp (inclPrefix V e₀ e) = ContinuousLinearMap.id ℂ (Fin e₀ → V) := by
  ext x i
  simp [projPrefix, inclPrefix, i.2]

section PrefixCanonicalCones

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]

theorem pullback_inclPrefix_projPrefix
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    {e₀ e : ℕ} (he : e₀ ≤ e) (n : ℕ)
    (α : TorusDeRhamCohomology (powerLattice L e₀) n) :
    pullbackLinearCohom (powerLattice L e₀) (powerLattice L e) (inclPrefix V e₀ e) n
      (pullbackLinearCohom (powerLattice L e) (powerLattice L e₀) (projPrefix V he) n α) = α := by
  rw [pullbackLinearCohom_comp, projPrefix_comp_inclPrefix, pullbackLinearCohom_id]

theorem pullback_projPrefix_factorTheta
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {e₀ e : ℕ} (he : e₀ ≤ e) (i : Fin e₀) :
    pullbackLinearCohom (powerLattice L e) (powerLattice L e₀) (projPrefix V he) 2
      (factorThetaClass L R e₀ i) =
      factorThetaClass L R e ⟨i.1, Nat.lt_of_lt_of_le i.2 he⟩ := by
  unfold factorThetaClass
  dsimp only
  rw [pullbackLinearCohom_equiv]
  congr 1

theorem pullback_projPrefix_poincareCross
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {e₀ e : ℕ} (he : e₀ ≤ e) (i j : Fin e₀) :
    pullbackLinearCohom (powerLattice L e) (powerLattice L e₀) (projPrefix V he) 2
      (poincareCrossClass L R e₀ i j) =
      poincareCrossClass L R e
        ⟨i.1, Nat.lt_of_lt_of_le i.2 he⟩ ⟨j.1, Nat.lt_of_lt_of_le j.2 he⟩ := by
  unfold poincareCrossClass
  dsimp only
  rw [map_sub, map_sub, pullback_projPrefix_factorTheta, pullback_projPrefix_factorTheta,
    pullbackLinearCohom_equiv]
  rfl

theorem pullback_projPrefix_mem_canonicalDivisorSpace
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {e₀ e : ℕ} (he : e₀ ≤ e)
    {δ : TorusDeRhamCohomology (powerLattice L e₀) 2}
    (hδ : δ ∈ CanonicalDivisorSpace L R e₀) :
    pullbackLinearCohom (powerLattice L e) (powerLattice L e₀) (projPrefix V he) 2 δ ∈
      CanonicalDivisorSpace L R e := by
  obtain ⟨a, b, hb0, rfl⟩ := hδ
  rw [map_add, map_sum, map_sum]
  refine canonicalDivisorSpace_add L R e ?_ ?_
  · refine canonicalDivisorSpace_sum L R e Finset.univ _ fun i _ => ?_
    rw [map_smul, pullback_projPrefix_factorTheta]
    exact canonicalDivisorSpace_real_smul L R e (a i)
      (factorThetaClass_mem_canonicalDivisorSpace L R e _)
  · refine canonicalDivisorSpace_sum L R e Finset.univ _ fun i _ => ?_
    rw [map_sum]
    refine canonicalDivisorSpace_sum L R e Finset.univ _ fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      rw [hb0 i, Complex.ofReal_zero, zero_smul, map_zero]
      exact canonicalDivisorSpace_zero L R e
    · rw [map_smul, pullback_projPrefix_poincareCross]
      refine canonicalDivisorSpace_real_smul L R e (b i j)
        (poincareCrossClass_mem_canonicalDivisorSpace L R e ?_)
      intro hEq
      exact hij (Fin.ext (congrArg (Fin.val : Fin e → ℕ) hEq))

theorem pullback_projPrefix_mem_canonicalCycleSpace
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {e₀ e : ℕ} (he : e₀ ≤ e) (k : ℕ)
    {α : TorusDeRhamCohomology (powerLattice L e₀) (2 * k)}
    (hα : α ∈ CanonicalCycleSpace L R e₀ k) :
    pullbackLinearCohom (powerLattice L e) (powerLattice L e₀) (projPrefix V he) (2 * k) α ∈
      CanonicalCycleSpace L R e k := by
  obtain ⟨m, c, δ, hδ, rfl⟩ := hα
  rw [map_sum]
  refine canonicalCycleSpace_sum L R e k Finset.univ _ fun r _ => ?_
  rw [map_smul, pullbackLinearCohom_iterCup]
  exact canonicalCycleSpace_real_smul L R e k (c r)
    (torusIterCupProduct_mem_canonicalCycleSpace L R e k _ fun j =>
      pullback_projPrefix_mem_canonicalDivisorSpace L R he (hδ r j))

omit [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] in
private theorem covector_two_comp_zero
    {W₀ : Type*} [TopologicalSpace W₀] [AddCommGroup W₀] [Module ℝ W₀]
    (a : V [⋀^Fin 2]→L[ℝ] ℂ) :
    a.compContinuousLinearMap (0 : W₀ →L[ℝ] V) = 0 := by
  ext v
  change a (0 : Fin 2 → V) = 0
  exact a.map_zero

theorem pullback_inclPrefix_factorTheta
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    (e₀ e : ℕ) (r : Fin e) :
    pullbackLinearCohom (powerLattice L e₀) (powerLattice L e) (inclPrefix V e₀ e) 2
      (factorThetaClass L R e r) =
      if hr : r.1 < e₀ then factorThetaClass L R e₀ ⟨r.1, hr⟩ else 0 := by
  unfold factorThetaClass
  dsimp only
  rw [pullbackLinearCohom_equiv]
  by_cases hr : r.1 < e₀
  · simp only [hr, ↓reduceDIte]
    congr 1
    ext v
    change riemannCovector R (fun i => ((inclPrefix V e₀ e) (v i)) r) =
      riemannCovector R (fun i => v i ⟨r.1, hr⟩)
    congr 1
    funext i
    simp [inclPrefix, hr]
  · simp only [hr, ↓reduceDIte]
    have hcomp0 :
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin e => V) r).comp
          ((inclPrefix V e₀ e).restrictScalars ℝ)) = 0 := by
      ext x
      change (inclPrefix V e₀ e x) r = 0
      simp [inclPrefix, hr]
    have hassoc :
        (((riemannCovector R).compContinuousLinearMap
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin e => V) r)).compContinuousLinearMap
          ((inclPrefix V e₀ e).restrictScalars ℝ)) =
        (riemannCovector R).compContinuousLinearMap
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin e => V) r).comp
            ((inclPrefix V e₀ e).restrictScalars ℝ)) := rfl
    rw [hassoc, hcomp0, covector_two_comp_zero, map_zero]

theorem pullback_inclPrefix_poincareCross
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    (e₀ e : ℕ) (p q : Fin e) :
    pullbackLinearCohom (powerLattice L e₀) (powerLattice L e) (inclPrefix V e₀ e) 2
      (poincareCrossClass L R e p q) =
      if hp : p.1 < e₀ then
        if hq : q.1 < e₀ then
          poincareCrossClass L R e₀ ⟨p.1, hp⟩ ⟨q.1, hq⟩
        else 0
      else 0 := by
  unfold poincareCrossClass
  dsimp only
  rw [map_sub, map_sub, pullback_inclPrefix_factorTheta, pullback_inclPrefix_factorTheta,
    pullbackLinearCohom_equiv]
  let addPQ : (Fin e → V) →L[ℝ] V :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin e => V) p +
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin e => V) q
  have hassoc :
      (((riemannCovector R).compContinuousLinearMap addPQ).compContinuousLinearMap
        ((inclPrefix V e₀ e).restrictScalars ℝ)) =
      (riemannCovector R).compContinuousLinearMap
        (addPQ.comp ((inclPrefix V e₀ e).restrictScalars ℝ)) := rfl
  rw [hassoc]
  by_cases hp : p.1 < e₀
  · by_cases hq : q.1 < e₀
    · simp only [hp, hq, ↓reduceDIte]
      have hcomp :
          addPQ.comp ((inclPrefix V e₀ e).restrictScalars ℝ) =
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin e₀ => V) ⟨p.1, hp⟩ +
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin e₀ => V) ⟨q.1, hq⟩ := by
        ext x
        change (inclPrefix V e₀ e x) p + (inclPrefix V e₀ e x) q = x ⟨p.1, hp⟩ + x ⟨q.1, hq⟩
        simp [inclPrefix, hp, hq]
      rw [hcomp]
    · simp only [hp, hq, ↓reduceDIte, sub_zero]
      have hcomp :
          addPQ.comp ((inclPrefix V e₀ e).restrictScalars ℝ) =
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin e₀ => V) ⟨p.1, hp⟩ := by
        ext x
        change (inclPrefix V e₀ e x) p + (inclPrefix V e₀ e x) q = x ⟨p.1, hp⟩
        simp [inclPrefix, hp, hq]
      rw [hcomp]
      exact sub_self (factorThetaClass L R e₀ ⟨p.1, hp⟩)
  · by_cases hq : q.1 < e₀
    · simp only [hp, hq, ↓reduceDIte, sub_zero]
      have hcomp :
          addPQ.comp ((inclPrefix V e₀ e).restrictScalars ℝ) =
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin e₀ => V) ⟨q.1, hq⟩ := by
        ext x
        change (inclPrefix V e₀ e x) p + (inclPrefix V e₀ e x) q = x ⟨q.1, hq⟩
        simp [inclPrefix, hp, hq]
      rw [hcomp]
      exact sub_self (factorThetaClass L R e₀ ⟨q.1, hq⟩)
    · simp only [hp, hq, ↓reduceDIte, sub_zero]
      have hcomp0 : addPQ.comp ((inclPrefix V e₀ e).restrictScalars ℝ) = 0 := by
        ext x
        change (inclPrefix V e₀ e x) p + (inclPrefix V e₀ e x) q = 0
        simp [inclPrefix, hp, hq]
      rw [hcomp0, covector_two_comp_zero, map_zero]

theorem pullback_inclPrefix_mem_canonicalDivisorSpace
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    (e₀ e : ℕ) {δ : TorusDeRhamCohomology (powerLattice L e) 2}
    (hδ : δ ∈ CanonicalDivisorSpace L R e) :
    pullbackLinearCohom (powerLattice L e₀) (powerLattice L e) (inclPrefix V e₀ e) 2 δ ∈
      CanonicalDivisorSpace L R e₀ := by
  obtain ⟨a, b, hb0, rfl⟩ := hδ
  rw [map_add, map_sum, map_sum]
  refine canonicalDivisorSpace_add L R e₀ ?_ ?_
  · refine canonicalDivisorSpace_sum L R e₀ Finset.univ _ fun r _ => ?_
    rw [map_smul, pullback_inclPrefix_factorTheta]
    by_cases hr : r.1 < e₀
    · simp only [hr, ↓reduceDIte]
      exact canonicalDivisorSpace_real_smul L R e₀ (a r)
        (factorThetaClass_mem_canonicalDivisorSpace L R e₀ _)
    · simp only [hr, ↓reduceDIte, smul_zero]
      exact canonicalDivisorSpace_zero L R e₀
  · refine canonicalDivisorSpace_sum L R e₀ Finset.univ _ fun p _ => ?_
    rw [map_sum]
    refine canonicalDivisorSpace_sum L R e₀ Finset.univ _ fun q _ => ?_
    by_cases hpq : p = q
    · subst hpq
      rw [hb0 p, Complex.ofReal_zero, zero_smul, map_zero]
      exact canonicalDivisorSpace_zero L R e₀
    · rw [map_smul, pullback_inclPrefix_poincareCross]
      by_cases hp : p.1 < e₀
      · by_cases hq : q.1 < e₀
        · simp only [hp, hq, ↓reduceDIte]
          refine canonicalDivisorSpace_real_smul L R e₀ (b p q)
            (poincareCrossClass_mem_canonicalDivisorSpace L R e₀ ?_)
          intro hEq
          exact hpq (Fin.ext (congrArg (Fin.val : Fin e₀ → ℕ) hEq))
        · simp [hp, hq, canonicalDivisorSpace_zero]
      · simp [hp, canonicalDivisorSpace_zero]

theorem pullback_inclPrefix_mem_canonicalPsef1
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    (e₀ e : ℕ) {δ : TorusDeRhamCohomology (powerLattice L e) 2}
    (hδ : δ ∈ CanonicalPsef1Cone L R e) :
    pullbackLinearCohom (powerLattice L e₀) (powerLattice L e) (inclPrefix V e₀ e) 2 δ ∈
      CanonicalPsef1Cone L R e₀ :=
  ⟨pullbackLinearCohom_strongPositive (powerLattice L e₀) (powerLattice L e)
      (inclPrefix V e₀ e) 1 hδ.1,
    pullback_inclPrefix_mem_canonicalDivisorSpace L R e₀ e hδ.2⟩

theorem pullback_inclPrefix_mem_symPsef1Canonical
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    (e₀ e k : ℕ) {α : TorusDeRhamCohomology (powerLattice L e) (2 * k)}
    (hα : α ∈ SymPsef1CanonicalCone L R e k) :
    pullbackLinearCohom (powerLattice L e₀) (powerLattice L e) (inclPrefix V e₀ e) (2 * k) α ∈
      SymPsef1CanonicalCone L R e₀ k := by
  obtain ⟨m, c, δ, hδ, rfl⟩ := hα
  refine ⟨m, c,
    fun r j => pullbackLinearCohom (powerLattice L e₀) (powerLattice L e)
      (inclPrefix V e₀ e) 2 (δ r j),
    fun r => ⟨(hδ r).1, fun j => pullback_inclPrefix_mem_canonicalPsef1 L R e₀ e ((hδ r).2 j)⟩,
    ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_smul, pullbackLinearCohom_iterCup]

/-- **Strict-Separation Lift `Strong^k_can(A^e) ⊂ Semi^k_can(A^e)` from `e₀` to `e ≥ e₀`**:
any witness `α ∈ Semi^k_can(A^{e₀}) \ Strong^k(A^{e₀})` transports via `projPrefix` and retracts
via `inclPrefix` to establish `Strong^k_can(A^e) ⊂ Semi^k_can(A^e)`. -/
theorem liftSemiNotStrong
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {e₀ e : ℕ} (he : e₀ ≤ e) (k : ℕ)
    {α : TorusDeRhamCohomology (powerLattice L e₀) (2 * k)}
    (hSemi : α ∈ SemiCanonicalCone L R e₀ k)
    (hNotStrong : α ∉ StrongPositiveCone (powerLattice L e₀) k) :
    StrongCanonicalCone L R e k ⊂ SemiCanonicalCone L R e k := by
  refine ⟨strongCanonical_subset_semiCanonical L R e k, fun hsub => ?_⟩
  let β := pullbackLinearCohom (powerLattice L e) (powerLattice L e₀) (projPrefix V he) (2 * k) α
  have hβSemi : β ∈ SemiCanonicalCone L R e k :=
    ⟨pullbackLinearCohom_semiPositive (powerLattice L e) (powerLattice L e₀)
        (projPrefix V he) k hSemi.1,
      pullback_projPrefix_mem_canonicalCycleSpace L R he k hSemi.2⟩
  have hβStrong : β ∈ StrongCanonicalCone L R e k := hsub hβSemi
  have hαStrong :
      pullbackLinearCohom (powerLattice L e₀) (powerLattice L e) (inclPrefix V e₀ e) (2 * k) β ∈
        StrongPositiveCone (powerLattice L e₀) k :=
    pullbackLinearCohom_strongPositive (powerLattice L e₀) (powerLattice L e)
      (inclPrefix V e₀ e) k hβStrong.1
  rw [pullback_inclPrefix_projPrefix L he (2 * k) α] at hαStrong
  exact hNotStrong hαStrong

/-- **Strict-Separation Lift `Sym^k Psef¹_can(A^e) ⊂ Strong^k_can(A^e)` from `e₀` to `e ≥ e₀`**:
any witness `α ∈ Strong^k_can(A^{e₀}) \ Sym^k Psef¹_can(A^{e₀})` transports via `projPrefix` and
retracts via `inclPrefix` to establish `Sym^k Psef¹_can(A^e) ⊂ Strong^k_can(A^e)`. -/
theorem liftStrongNotSymPsef1
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {e₀ e : ℕ} (he : e₀ ≤ e) (k : ℕ)
    {α : TorusDeRhamCohomology (powerLattice L e₀) (2 * k)}
    (hStrong : α ∈ StrongCanonicalCone L R e₀ k)
    (hNotSym : α ∉ SymPsef1CanonicalCone L R e₀ k) :
    SymPsef1CanonicalCone L R e k ⊂ StrongCanonicalCone L R e k := by
  refine ⟨symPsef1Canonical_subset_strongCanonical L R e k, fun hsub => ?_⟩
  let β := pullbackLinearCohom (powerLattice L e) (powerLattice L e₀) (projPrefix V he) (2 * k) α
  have hβStrong : β ∈ StrongCanonicalCone L R e k :=
    ⟨pullbackLinearCohom_strongPositive (powerLattice L e) (powerLattice L e₀)
        (projPrefix V he) k hStrong.1,
      pullback_projPrefix_mem_canonicalCycleSpace L R he k hStrong.2⟩
  have hβSym : β ∈ SymPsef1CanonicalCone L R e k := hsub hβStrong
  have hαSym :
      pullbackLinearCohom (powerLattice L e₀) (powerLattice L e) (inclPrefix V e₀ e) (2 * k) β ∈
        SymPsef1CanonicalCone L R e₀ k :=
    pullback_inclPrefix_mem_symPsef1Canonical L R e₀ e k hβSym
  rw [pullback_inclPrefix_projPrefix L he (2 * k) α] at hαSym
  exact hNotSym hαSym

end PrefixCanonicalCones

end PullbackAndFactorRetractions

end

end TruthMines.Results.AbelianCyclePositivityCones
