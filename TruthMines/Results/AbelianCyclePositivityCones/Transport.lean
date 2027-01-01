module

public import TruthMines.Results.AbelianCyclePositivityCones.Basic
public import TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.PositiveCycleCones.ConeInclusions
import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.WedgeAlgebra
import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.DeRhamCup
import TruthMines.Core.AlgebraicGeometry.Hodge.HodgeCovectorWedge
import Mathlib.LinearAlgebra.Determinant

/-!
# Canonical divisor polarizations and factor transport

The general determinant and Hermitian pairing calculus comes from Core.
This module retains the established cone inclusions, factor retractions,
and rank-one divisor decompositions for the Rempel result.
-/

@[expose] public section

namespace TruthMines.Results.AbelianCyclePositivityCones

open TruthMines.Core.AlgebraicGeometry.Hodge.PositiveCycleCones

open Complex Set
open scoped BigOperators Matrix
open TruthMines.Core.AlgebraicGeometry.Hodge
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge.Spectral
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodgeRiemann
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusDolbeaultSymbols

noncomputable section

/-! ### 4. Cup-product multilinearity, universal cone inclusions, and `h11Form` determinant sum -/

section CupMultilinearityAndCones

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
  [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W]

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
          LinearMap.map_add₂, cohom_cast_add Λ h2k]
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
          map_add, cohom_cast_add Λ h2k]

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
          LinearMap.map_smul₂, cohom_cast_csmul Λ h2k]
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
          map_smul, cohom_cast_csmul Λ h2k]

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
      (torusDeRhamCup (powerLattice L e) 2 (2 * k) δ₀ β) ∈
      CanonicalCycleSpace L R e (k + 1) := by
  have h2k : 2 + 2 * k = 2 * (k + 1) := by omega
  obtain ⟨m, c, δ, hδ, rfl⟩ := hβ
  rw [map_sum, cohom_cast_sum (powerLattice L e) h2k]
  refine canonicalCycleSpace_sum L R e (k + 1) Finset.univ _ fun r _ => ?_
  rw [map_smul, cohom_cast_csmul (powerLattice L e) h2k]
  refine canonicalCycleSpace_real_smul L R e (k + 1) (c r) ?_
  let D : Fin (k + 1) → TorusDeRhamCohomology (powerLattice L e) 2 := Fin.cons δ₀ (δ r)
  have h0 : D 0 = δ₀ := rfl
  have hsucc : D ∘ Fin.succ = δ r := by funext j; rfl
  have heq :
      cast (congrArg (TorusDeRhamCohomology (powerLattice L e)) h2k)
        (torusDeRhamCup (powerLattice L e) 2 (2 * k) δ₀
          (torusIterCupProduct (powerLattice L e) k (δ r))) =
      torusIterCupProduct (powerLattice L e) (k + 1) D := by
    change _ = cast (congrArg (TorusDeRhamCohomology (powerLattice L e)) h2k)
      (torusDeRhamCup (powerLattice L e) 2 (2 * k) (D 0)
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
      (torusDeRhamCup (powerLattice L e) 2 (2 * k) δ₀ β) ∈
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
    pullbackLinearCohom Λ₁ Λ₂ f (m + n) (torusDeRhamCup Λ₂ m n α β) =
      torusDeRhamCup Λ₁ m n
        (pullbackLinearCohom Λ₁ Λ₂ f m α) (pullbackLinearCohom Λ₁ Λ₂ f n β) := by
  rw [torusDeRhamCup_eq_equiv, torusDeRhamCup_eq_equiv]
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
          (torusDeRhamCup Λ₂ 2 (2 * k) (δ 0) (torusIterCupProduct Λ₂ k (δ ∘ Fin.succ)))) = _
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
theorem holoInterior_compCLM {n : ℕ}
    (f : W₁ →L[ℂ] W₂) (y : W₁) (a : W₂ [⋀^Fin (n + 1)]→L[ℝ] ℂ) :
    holomorphicInterior y (a.compContinuousLinearMap (f.restrictScalars ℝ)) =
      (holomorphicInterior (f y) a).compContinuousLinearMap (f.restrictScalars ℝ) := by
  ext v
  simp only [holomorphicInterior, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.curryLeft_compContinuousLinearMap,
    ContinuousLinearMap.coe_restrictScalars', f.map_smul]

omit [FiniteDimensional ℝ W₁] [FiniteDimensional ℝ W₂] in
theorem antiInterior_compCLM {n : ℕ}
    (f : W₁ →L[ℂ] W₂) (x : W₁) (a : W₂ [⋀^Fin (n + 1)]→L[ℝ] ℂ) :
    antiInterior x (a.compContinuousLinearMap (f.restrictScalars ℝ)) =
      (antiInterior (f x) a).compContinuousLinearMap (f.restrictScalars ℝ) := by
  ext v
  simp only [antiInterior, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.curryLeft_compContinuousLinearMap,
    ContinuousLinearMap.coe_restrictScalars', f.map_smul]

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
