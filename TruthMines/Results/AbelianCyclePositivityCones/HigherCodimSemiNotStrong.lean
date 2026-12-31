module

public import TruthMines.Results.AbelianCyclePositivityCones.Transport

/-!
# Higher-Codimension Separation `Strong^k_can(A^e) ⊂ Semi^k_can(A^e)` (`3 ≤ k ≤ g`, `e ≥ 2`)

This module proves the second strict inclusion of
`Claim.rempelSection1_higherCodimensionStrictSeparation`:
for every dimension `g ≥ 3`, every power `e ≥ 2`, every codimension `3 ≤ k ≤ g`, and every
`g`-dimensional principally polarized complex torus `(V, L, R)`,
`StrongCanonicalCone L R e k ⊂ SemiCanonicalCone L R e k`.

On `A × A`, we construct the tuned canonical codimension-`k` class
`α_k = (θ₀² + (2 / (k - 1)) θ₀ θ₁ + θ₁² + λ_{0,1}²) ⌣ θ₀^{k - 2}`,
establish an exact global two-family sum-of-squares decomposition for its Hermitian form `H_{α_k}`
on the full exterior power `Λ^k(V ⊕ V)` (valid across both distinct-site and repeated-site sectors),
and rule out `α_k ∈ Strong^k(A × A)` by testing `H_{α_k}`-null combinations on the first `k`
Riemann-orthonormal basis directions. Factor retraction `liftSemiNotStrong` then lifts the strict
separation from `e = 2` to arbitrary `e ≥ 2`.
-/

@[expose] public section

namespace TruthMines.Results.AbelianCyclePositivityCones

open TruthMines.Core.AlgebraicGeometry.Hodge.PositiveCycleCones

open Complex Set
open scoped BigOperators Matrix
open TruthMines.Core.AlgebraicGeometry.Hodge
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodgeRiemann

noncomputable section

section HigherCodimSemiWitness

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]

/-- Tuple of `k` divisors placing `d₀` at slot `0`, `d₁` at slot `1` (when `1 < k`), and `d_rest`
at all slots `j ≥ 2`. -/
def twoLeadTuple {α : Type*} (k : ℕ) (d₀ d₁ d_rest : α) : Fin k → α :=
  fun j => if j.1 = 0 then d₀ else if j.1 = 1 then d₁ else d_rest

/-- Explicit rational canonical codimension-`k` class on `A × A` separating `Semi^k_can(A × A)`
from `Strong^k(A × A)` for all `3 ≤ k ≤ g`:
`(θ₀² + (2 / (k - 1)) θ₀ θ₁ + θ₁² + λ_{0,1}²) ⌣ θ₀^{k - 2}`. -/
def higherCodimSemiWitness
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L) (k : ℕ) :
    TorusDeRhamCohomology (powerLattice L 2) (2 * k) :=
  let θ₀ := factorThetaClass L R 2 0
  let θ₁ := factorThetaClass L R 2 1
  let lam := poincareCrossClass L R 2 0 1
  let cupK := fun d₀ d₁ => torusIterCupProduct (powerLattice L 2) k (twoLeadTuple k d₀ d₁ θ₀)
  cupK θ₀ θ₀ +
    ((2 / ((k : ℝ) - 1) : ℝ) : ℂ) • cupK θ₀ θ₁ +
    cupK θ₁ θ₁ +
    cupK lam lam

theorem higherCodimSemiWitness_mem_canonicalCycleSpace
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L) (k : ℕ) :
    higherCodimSemiWitness L R k ∈ CanonicalCycleSpace L R 2 k := by
  have hθ₀ : factorThetaClass L R 2 0 ∈ CanonicalDivisorSpace L R 2 :=
    factorThetaClass_mem_canonicalDivisorSpace L R 2 0
  have hθ₁ : factorThetaClass L R 2 1 ∈ CanonicalDivisorSpace L R 2 :=
    factorThetaClass_mem_canonicalDivisorSpace L R 2 1
  have hlam : poincareCrossClass L R 2 0 1 ∈ CanonicalDivisorSpace L R 2 :=
    poincareCrossClass_mem_canonicalDivisorSpace L R 2 (by decide)
  have hcup (d₀ d₁ : TorusDeRhamCohomology (powerLattice L 2) 2)
      (h₀ : d₀ ∈ CanonicalDivisorSpace L R 2) (h₁ : d₁ ∈ CanonicalDivisorSpace L R 2) :
      torusIterCupProduct (powerLattice L 2) k
        (twoLeadTuple k d₀ d₁ (factorThetaClass L R 2 0)) ∈
        CanonicalCycleSpace L R 2 k := by
    refine torusIterCupProduct_mem_canonicalCycleSpace L R 2 k _ fun j => ?_
    unfold twoLeadTuple
    split_ifs
    · exact h₀
    · exact h₁
    · exact hθ₀
  unfold higherCodimSemiWitness
  dsimp only
  refine canonicalCycleSpace_add L R 2 k ?_ (hcup _ _ hlam hlam)
  refine canonicalCycleSpace_add L R 2 k ?_ (hcup _ _ hθ₁ hθ₁)
  exact canonicalCycleSpace_add L R 2 k (hcup _ _ hθ₀ hθ₀)
    (canonicalCycleSpace_real_smul L R 2 k _ (hcup _ _ hθ₀ hθ₁))

/-- Factor-index pattern `(0, 0, ..., 0)` of length `k`. -/
def patAllZero (k : ℕ) : Fin k → Fin 2 := fun _ => 0

/-- Factor-index pattern `(1, 1, 0, ..., 0)` placing `1` at slots `0` and `1` and `0` elsewhere. -/
def patTwoLeadOne (k : ℕ) : Fin k → Fin 2 :=
  fun j => if j.1 = 0 ∨ j.1 = 1 then 1 else 0

/-- Factor-index pattern placing `1` solely at slot `a` and `0` elsewhere. -/
def patSingleOne (k : ℕ) (a : Fin k) : Fin k → Fin 2 :=
  fun j => if j = a then 1 else 0

/-- Antisymmetric `k`-vector coordinate `∑ σ ∈ S_k, sign(σ) ∏ i, u.coord (s i) (x (σ i) (p i))`
of a tuple `x : Fin k → (Fin 2 → V)` with respect to `u : Basis (Fin g) ℂ V`. -/
def kVecCoord {g k : ℕ} (u : Module.Basis (Fin g) ℂ V)
    (x : Fin k → (Fin 2 → V)) (p : Fin k → Fin 2) (s : Fin k → Fin g) : ℂ :=
  ∑ σ : Equiv.Perm (Fin k),
    (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin k, u.coord (s i) (x (σ i) (p i))

omit [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] in
theorem kVecCoord_eq_det {g k : ℕ} (u : Module.Basis (Fin g) ℂ V)
    (x : Fin k → (Fin 2 → V)) (p : Fin k → Fin 2) (s : Fin k → Fin g) :
    kVecCoord u x p s =
      Matrix.det (Matrix.of fun i j : Fin k => u.coord (s i) (x j (p i))) := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp [zsmul_eq_mul]

omit [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] in
theorem kVecCoord_comp_perm {g k : ℕ} (u : Module.Basis (Fin g) ℂ V)
    (x : Fin k → (Fin 2 → V)) (p : Fin k → Fin 2) (s : Fin k → Fin g)
    (π : Equiv.Perm (Fin k)) :
    kVecCoord u x (p ∘ π) (s ∘ π) = (Equiv.Perm.sign π : ℤ) • kVecCoord u x p s := by
  rw [kVecCoord_eq_det, kVecCoord_eq_det]
  let A : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j => u.coord (s i) (x j (p i))
  have hsub :
      (Matrix.of fun i j : Fin k => u.coord ((s ∘ π) i) (x j ((p ∘ π) i))) =
        A.submatrix π id := rfl
  rw [hsub, Matrix.det_permute]
  simp [A, zsmul_eq_mul]

/-- Weighted `k`-vector coordinate tensor `∑ r, c r * kVecCoord u (x r) p s` of a formal linear
combination in `Λ^k(V ⊕ V)`. -/
def totalKVec {g k : ℕ} (u : Module.Basis (Fin g) ℂ V)
    (m : ℕ) (c : Fin m → ℂ) (x : Fin m → Fin k → (Fin 2 → V))
    (p : Fin k → Fin 2) (s : Fin k → Fin g) : ℂ :=
  ∑ r : Fin m, c r * kVecCoord u (x r) p s

omit [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] in
theorem totalKVec_comp_perm {g k : ℕ} (u : Module.Basis (Fin g) ℂ V)
    (m : ℕ) (c : Fin m → ℂ) (x : Fin m → Fin k → (Fin 2 → V))
    (p : Fin k → Fin 2) (s : Fin k → Fin g) (π : Equiv.Perm (Fin k)) :
    totalKVec u m c x (p ∘ π) (s ∘ π) = (Equiv.Perm.sign π : ℤ) • totalKVec u m c x p s := by
  unfold totalKVec
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [kVecCoord_comp_perm]
  simp [zsmul_eq_mul, mul_left_comm]

omit [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] in
private theorem conj_kVecCoord_mul {g k : ℕ} (u : Module.Basis (Fin g) ℂ V)
    (x y : Fin k → (Fin 2 → V)) (p q : Fin k → Fin 2) :
    (∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k),
      (Equiv.Perm.sign σ : ℤ) • (Equiv.Perm.sign τ : ℤ) •
        ∏ i : Fin k, factorHerm u (x (σ i) (p i)) (y (τ i) (q i))) =
      ∑ s : Fin k → Fin g,
        starRingEnd ℂ (kVecCoord u x p s) * kVecCoord u y q s := by
  have hprod (σ τ : Equiv.Perm (Fin k)) :
      (∏ i : Fin k, factorHerm u (x (σ i) (p i)) (y (τ i) (q i))) =
        ∑ s : Fin k → Fin g,
          ∏ i : Fin k,
            (starRingEnd ℂ (u.coord (s i) (x (σ i) (p i))) * u.coord (s i) (y (τ i) (q i))) := by
    unfold factorHerm
    exact Fintype.prod_sum fun i s =>
      starRingEnd ℂ (u.coord s (x (σ i) (p i))) * u.coord s (y (τ i) (q i))
  simp_rw [hprod, Finset.smul_sum]
  conv_lhs =>
    arg 2; ext σ
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold kVecCoord
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [zsmul_eq_mul, map_mul, map_intCast, map_prod, Finset.prod_mul_distrib]
  ring

private theorem iterCup_factorTheta_tuple_contraction
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g k : ℕ} (hB : Nonempty (PrincipalMarking R (Fin g)))
    (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u)
    (p : Fin k → Fin 2) (x y : Fin k → (Fin 2 → V)) :
    iterPairContraction k x y
      ((torusDeRhamEquiv (powerLattice L 2) (2 * k)).symm
        (torusIterCupProduct (powerLattice L 2) k
          (fun i => factorThetaClass L R 2 (p i)))) =
      ∑ s : Fin k → Fin g,
        starRingEnd ℂ (kVecCoord u x p s) * kVecCoord u y p s := by
  rw [iterPairContraction_iterCup_of_elem11Span (powerLattice L 2) k
    (fun i => factorThetaClass L R 2 (p i))
    (fun i => canonicalDivisor_mem_elem11Span L R hB
      (factorThetaClass_mem_canonicalDivisorSpace L R 2 (p i))) x y]
  simp only [h11Form_factorTheta L R u hu]
  exact conj_kVecCoord_mul u x y p p

private theorem iterCup_twoCross_contraction
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g k : ℕ} (hk : 2 ≤ k) (hB : Nonempty (PrincipalMarking R (Fin g)))
    (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u)
    (x y : Fin k → (Fin 2 → V)) :
    iterPairContraction k x y
      ((torusDeRhamEquiv (powerLattice L 2) (2 * k)).symm
        (torusIterCupProduct (powerLattice L 2) k
          (twoLeadTuple k (poincareCrossClass L R 2 0 1) (poincareCrossClass L R 2 0 1)
            (factorThetaClass L R 2 0)))) =
      ∑ s : Fin k → Fin g,
        (starRingEnd ℂ (kVecCoord u x (patAllZero k) s) *
            kVecCoord u y (patTwoLeadOne k) s +
          starRingEnd ℂ (kVecCoord u x (patTwoLeadOne k) s) *
            kVecCoord u y (patAllZero k) s +
          starRingEnd ℂ (kVecCoord u x (patSingleOne k ⟨0, by omega⟩) s) *
            kVecCoord u y (patSingleOne k ⟨1, by omega⟩) s +
          starRingEnd ℂ (kVecCoord u x (patSingleOne k ⟨1, by omega⟩) s) *
            kVecCoord u y (patSingleOne k ⟨0, by omega⟩) s) := by
  let δ := twoLeadTuple k (poincareCrossClass L R 2 0 1) (poincareCrossClass L R 2 0 1)
    (factorThetaClass L R 2 0)
  have hδ : ∀ i : Fin k, δ i ∈ elem11Span (powerLattice L 2) := fun i => by
    dsimp [δ, twoLeadTuple]
    split_ifs
    · exact canonicalDivisor_mem_elem11Span L R hB
        (poincareCrossClass_mem_canonicalDivisorSpace L R 2 (by decide))
    · exact canonicalDivisor_mem_elem11Span L R hB
        (poincareCrossClass_mem_canonicalDivisorSpace L R 2 (by decide))
    · exact canonicalDivisor_mem_elem11Span L R hB
        (factorThetaClass_mem_canonicalDivisorSpace L R 2 0)
  rw [iterPairContraction_iterCup_of_elem11Span (powerLattice L 2) k δ hδ x y]
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h => by
    have := congrArg Fin.val h
    norm_num [i₀, i₁] at this
  have hterm (σ τ : Equiv.Perm (Fin k)) :
      (∏ i : Fin k, h11Form (powerLattice L 2) (δ i) (x (σ i)) (y (τ i))) =
        (∏ i : Fin k, factorHerm u (x (σ i) (patAllZero k i)) (y (τ i) (patTwoLeadOne k i))) +
        (∏ i : Fin k, factorHerm u (x (σ i) (patTwoLeadOne k i)) (y (τ i) (patAllZero k i))) +
        (∏ i : Fin k, factorHerm u (x (σ i) (patSingleOne k i₀ i))
          (y (τ i) (patSingleOne k i₁ i))) +
        (∏ i : Fin k, factorHerm u (x (σ i) (patSingleOne k i₁ i))
          (y (τ i) (patSingleOne k i₀ i))) := by
    let Srest : Finset (Fin k) := (Finset.univ.erase i₀).erase i₁
    have hsplit (f : Fin k → ℂ) :
        (∏ i : Fin k, f i) = f i₀ * (f i₁ * ∏ i ∈ Srest, f i) := by
      have h1 : i₀ ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ i₀
      have h2 : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hi₀₁.symm, Finset.mem_univ i₁⟩
      rw [← Finset.mul_prod_erase Finset.univ f h1,
        ← Finset.mul_prod_erase (Finset.univ.erase i₀) f h2]
    rw [hsplit, hsplit, hsplit, hsplit, hsplit]
    have hrest :
        (∏ i ∈ Srest, h11Form (powerLattice L 2) (δ i) (x (σ i)) (y (τ i))) =
          ∏ i ∈ Srest, factorHerm u (x (σ i) 0) (y (τ i) 0) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi1 : i ≠ i₁ := (Finset.mem_erase.mp hi).1
      have hi0 : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have hv0 : i.1 ≠ 0 := fun h => hi0 (Fin.ext h)
      have hv1 : i.1 ≠ 1 := fun h => hi1 (Fin.ext h)
      have hδi : δ i = factorThetaClass L R 2 0 := by simp [δ, twoLeadTuple, hv0, hv1]
      rw [hδi, h11Form_factorTheta L R u hu]
    have hrest1 :
        (∏ i ∈ Srest, factorHerm u (x (σ i) (patAllZero k i)) (y (τ i) (patTwoLeadOne k i))) =
          ∏ i ∈ Srest, factorHerm u (x (σ i) 0) (y (τ i) 0) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hv1 : i.1 ≠ 1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
      have hv0 : i.1 ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
      simp [patAllZero, patTwoLeadOne, hv0, hv1]
    have hrest2 :
        (∏ i ∈ Srest, factorHerm u (x (σ i) (patTwoLeadOne k i)) (y (τ i) (patAllZero k i))) =
          ∏ i ∈ Srest, factorHerm u (x (σ i) 0) (y (τ i) 0) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hv1 : i.1 ≠ 1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
      have hv0 : i.1 ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
      simp [patAllZero, patTwoLeadOne, hv0, hv1]
    have hrest3 :
        (∏ i ∈ Srest, factorHerm u (x (σ i) (patSingleOne k i₀ i))
          (y (τ i) (patSingleOne k i₁ i))) =
          ∏ i ∈ Srest, factorHerm u (x (σ i) 0) (y (τ i) 0) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi1 : i ≠ i₁ := (Finset.mem_erase.mp hi).1
      have hi0 : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [patSingleOne, hi0, hi1]
    have hrest4 :
        (∏ i ∈ Srest, factorHerm u (x (σ i) (patSingleOne k i₁ i))
          (y (τ i) (patSingleOne k i₀ i))) =
          ∏ i ∈ Srest, factorHerm u (x (σ i) 0) (y (τ i) 0) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi1 : i ≠ i₁ := (Finset.mem_erase.mp hi).1
      have hi0 : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [patSingleOne, hi0, hi1]
    rw [hrest, hrest1, hrest2, hrest3, hrest4]
    have hδ0 : δ i₀ = poincareCrossClass L R 2 0 1 := rfl
    have hδ1 : δ i₁ = poincareCrossClass L R 2 0 1 := rfl
    rw [hδ0, hδ1, h11Form_poincareCross L R u hu, h11Form_poincareCross L R u hu]
    simp only [patAllZero, patTwoLeadOne, patSingleOne, i₀, i₁, hi₀₁, hi₀₁.symm,
      ↓reduceIte, true_or, or_true]
    ring
  simp_rw [hterm, smul_add, Finset.sum_add_distrib]
  rw [conj_kVecCoord_mul, conj_kVecCoord_mul, conj_kVecCoord_mul, conj_kVecCoord_mul,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]

omit [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] in
private theorem sum_sesqui_kVec {g k m : ℕ} (u : Module.Basis (Fin g) ℂ V)
    (c : Fin m → ℂ) (x : Fin m → Fin k → (Fin 2 → V)) (p q : Fin k → Fin 2) :
    (∑ r₁ : Fin m, ∑ r₂ : Fin m,
      starRingEnd ℂ (c r₁) * c r₂ *
        (∑ s : Fin k → Fin g,
          starRingEnd ℂ (kVecCoord u (x r₁) p s) * kVecCoord u (x r₂) q s)) =
      ∑ s : Fin k → Fin g,
        starRingEnd ℂ (totalKVec u m c x p s) * totalKVec u m c x q s := by
  simp_rw [Finset.mul_sum]
  conv_lhs =>
    arg 2; ext r₁
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold totalKVec
  simp only [map_sum, map_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r₂ _ => by ring

omit [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  [FiniteDimensional ℝ V] in
private theorem exists_perm_sending_zero_one {k : ℕ} (hk : 2 ≤ k)
    {a b : Fin k} (hab : a ≠ b) :
    ∃ π : Equiv.Perm (Fin k), π a = ⟨0, by omega⟩ ∧ π b = ⟨1, by omega⟩ := by
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  let σ₁ : Equiv.Perm (Fin k) := Equiv.swap a i₀
  have hσ₁a : σ₁ a = i₀ := Equiv.swap_apply_left a i₀
  have hi₀₁ : i₀ ≠ i₁ := fun h => by
    have := congrArg Fin.val h
    norm_num [i₀, i₁] at this
  have hσ₁b_ne : σ₁ b ≠ i₀ := by
    intro h
    exact hab (σ₁.injective (hσ₁a.trans h.symm))
  let σ₂ : Equiv.Perm (Fin k) := Equiv.swap (σ₁ b) i₁
  refine ⟨σ₂ * σ₁, ?_, ?_⟩
  · change σ₂ (σ₁ a) = i₀
    rw [hσ₁a]
    exact Equiv.swap_apply_of_ne_of_ne hσ₁b_ne.symm hi₀₁
  · change σ₂ (σ₁ b) = i₁
    exact Equiv.swap_apply_left (σ₁ b) i₁

omit [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] in
private theorem totalKVec_singleOne_diag_eq {g k m : ℕ} (hk : 2 ≤ k)
    (u : Module.Basis (Fin g) ℂ V) (c : Fin m → ℂ) (x : Fin m → Fin k → (Fin 2 → V))
    (a : Fin k) :
    (∑ s : Fin k → Fin g,
      starRingEnd ℂ (totalKVec u m c x (patSingleOne k a) s) *
        totalKVec u m c x (patSingleOne k a) s) =
      ∑ s : Fin k → Fin g,
        starRingEnd ℂ (totalKVec u m c x (patSingleOne k ⟨0, by omega⟩) s) *
          totalKVec u m c x (patSingleOne k ⟨0, by omega⟩) s := by
  let i₀ : Fin k := ⟨0, by omega⟩
  let π : Equiv.Perm (Fin k) := Equiv.swap a i₀
  have hpat : patSingleOne k i₀ ∘ π = patSingleOne k a := by
    funext j
    change (if π j = i₀ then (1 : Fin 2) else 0) = if j = a then 1 else 0
    have hiff : π j = i₀ ↔ j = a := by
      have hπa : π a = i₀ := Equiv.swap_apply_left a i₀
      rw [← hπa]
      exact π.injective.eq_iff
    by_cases h : j = a
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun hp => h (hiff.mp hp)), ite_eq_right h]
  let eS : (Fin k → Fin g) ≃ (Fin k → Fin g) := Equiv.arrowCongr π.symm (Equiv.refl (Fin g))
  rw [← Equiv.sum_comp eS]
  refine Finset.sum_congr rfl fun s _ => ?_
  have harg : eS s = s ∘ π := rfl
  have hterm :
      totalKVec u m c x (patSingleOne k a) (eS s) =
        (Equiv.Perm.sign π : ℤ) • totalKVec u m c x (patSingleOne k i₀) s := by
    rw [harg, ← hpat, totalKVec_comp_perm]
  rw [hterm]
  have hsq : ((Equiv.Perm.sign π : ℤ) : ℂ) * ((Equiv.Perm.sign π : ℤ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  simp only [zsmul_eq_mul, map_mul, map_intCast]
  calc
    (((Equiv.Perm.sign π : ℤ) : ℂ) * starRingEnd ℂ (totalKVec u m c x (patSingleOne k i₀) s)) *
        (((Equiv.Perm.sign π : ℤ) : ℂ) * totalKVec u m c x (patSingleOne k i₀) s)
      = (((Equiv.Perm.sign π : ℤ) : ℂ) * ((Equiv.Perm.sign π : ℤ) : ℂ)) *
          (starRingEnd ℂ (totalKVec u m c x (patSingleOne k i₀) s) *
            totalKVec u m c x (patSingleOne k i₀) s) := by ring
    _ = starRingEnd ℂ (totalKVec u m c x (patSingleOne k i₀) s) *
          totalKVec u m c x (patSingleOne k i₀) s := by rw [hsq, one_mul]

omit [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] in
private theorem totalKVec_singleOne_offdiag_eq {g k m : ℕ} (hk : 2 ≤ k)
    (u : Module.Basis (Fin g) ℂ V) (c : Fin m → ℂ) (x : Fin m → Fin k → (Fin 2 → V))
    {a b : Fin k} (hab : a ≠ b) :
    (∑ s : Fin k → Fin g,
      starRingEnd ℂ (totalKVec u m c x (patSingleOne k a) s) *
        totalKVec u m c x (patSingleOne k b) s) =
      ∑ s : Fin k → Fin g,
        starRingEnd ℂ (totalKVec u m c x (patSingleOne k ⟨0, by omega⟩) s) *
          totalKVec u m c x (patSingleOne k ⟨1, by omega⟩) s := by
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  obtain ⟨π, hπa, hπb⟩ := exists_perm_sending_zero_one hk hab
  have hπa' : π a = i₀ := hπa
  have hπb' : π b = i₁ := hπb
  have hpat0 : patSingleOne k i₀ ∘ π = patSingleOne k a := by
    funext j
    change (if π j = i₀ then (1 : Fin 2) else 0) = if j = a then 1 else 0
    have hiff : π j = i₀ ↔ j = a := by rw [← hπa']; exact π.injective.eq_iff
    by_cases h : j = a
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun hp => h (hiff.mp hp)), ite_eq_right h]
  have hpat1 : patSingleOne k i₁ ∘ π = patSingleOne k b := by
    funext j
    change (if π j = i₁ then (1 : Fin 2) else 0) = if j = b then 1 else 0
    have hiff : π j = i₁ ↔ j = b := by rw [← hπb']; exact π.injective.eq_iff
    by_cases h : j = b
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun hp => h (hiff.mp hp)), ite_eq_right h]
  let eS : (Fin k → Fin g) ≃ (Fin k → Fin g) := Equiv.arrowCongr π.symm (Equiv.refl (Fin g))
  rw [← Equiv.sum_comp eS]
  refine Finset.sum_congr rfl fun s _ => ?_
  have harg : eS s = s ∘ π := rfl
  have ht0 :
      totalKVec u m c x (patSingleOne k a) (eS s) =
        (Equiv.Perm.sign π : ℤ) • totalKVec u m c x (patSingleOne k i₀) s := by
    rw [harg, ← hpat0, totalKVec_comp_perm]
  have ht1 :
      totalKVec u m c x (patSingleOne k b) (eS s) =
        (Equiv.Perm.sign π : ℤ) • totalKVec u m c x (patSingleOne k i₁) s := by
    rw [harg, ← hpat1, totalKVec_comp_perm]
  rw [ht0, ht1]
  have hsq : ((Equiv.Perm.sign π : ℤ) : ℂ) * ((Equiv.Perm.sign π : ℤ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  simp only [zsmul_eq_mul, map_mul, map_intCast]
  calc
    (((Equiv.Perm.sign π : ℤ) : ℂ) * starRingEnd ℂ (totalKVec u m c x (patSingleOne k i₀) s)) *
        (((Equiv.Perm.sign π : ℤ) : ℂ) * totalKVec u m c x (patSingleOne k i₁) s)
      = (((Equiv.Perm.sign π : ℤ) : ℂ) * ((Equiv.Perm.sign π : ℤ) : ℂ)) *
          (starRingEnd ℂ (totalKVec u m c x (patSingleOne k i₀) s) *
            totalKVec u m c x (patSingleOne k i₁) s) := by ring
    _ = starRingEnd ℂ (totalKVec u m c x (patSingleOne k i₀) s) *
          totalKVec u m c x (patSingleOne k i₁) s := by rw [hsq, one_mul]

omit [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  [FiniteDimensional ℝ V] in
private theorem conj_mul_self_eq_normSq (z : ℂ) :
    starRingEnd ℂ z * z = (Complex.normSq z : ℂ) := by
  rw [mul_comm]
  exact Complex.mul_conj z

omit [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  [FiniteDimensional ℝ V] in
private theorem card_offdiag_fin (k : ℕ) :
    ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin k × Fin k => p.1 ≠ p.2).card =
      k * (k - 1) := by
  have hdisj :
      Disjoint
        ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin k × Fin k => p.1 ≠ p.2)
        ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin k × Fin k => p.1 = p.2) :=
    Finset.disjoint_filter.mpr fun _ _ hne heq => hne heq
  have hunion :
      ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin k × Fin k => p.1 ≠ p.2) ∪
        ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin k × Fin k => p.1 = p.2) =
      (Finset.univ ×ˢ Finset.univ : Finset (Fin k × Fin k)) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and]
    tauto
  have hdiag :
      ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin k × Fin k => p.1 = p.2) =
        Finset.univ.image (fun a : Fin k => (a, a)) := by
    ext ⟨a, b⟩
    simp [eq_comm]
  have hdiag_card :
      ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin k × Fin k => p.1 = p.2).card = k := by
    rw [hdiag, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1),
      Finset.card_fin]
  have htot : (Finset.univ ×ˢ Finset.univ : Finset (Fin k × Fin k)).card = k * k := by
    simp
  have hadd := Finset.card_union_of_disjoint hdisj
  rw [hunion, htot, hdiag_card] at hadd
  cases k with
  | zero => simp
  | succ m =>
      have hm : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
      simp only [Nat.add_sub_cancel]
      omega

/-- **Global Two-Family Sum-of-Squares Formula for `higherCodimSemiWitness` on `Λ^k(V ⊕ V)`**:
For every `k ≥ 2` and every linear combination `∑ r, c r • x r` of `k`-tuples in `V ⊕ V`,
`H_{α_k}` equals
`∑ s, |C(0...0; s) + C(1,1,0...0; s)|² + (2 / (k (k - 1))) ∑ s, |∑ a : Fin k, C(single1 a; s)|²`. -/
theorem higherCodimSemiWitness_quadForm
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g k : ℕ} (hk : 2 ≤ k) (hB : Nonempty (PrincipalMarking R (Fin g)))
    (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u)
    (m : ℕ) (c : Fin m → ℂ) (x : Fin m → Fin k → (Fin 2 → V)) :
    (∑ r₁ : Fin m, ∑ r₂ : Fin m,
      starRingEnd ℂ (c r₁) * c r₂ *
        iterPairContraction k (x r₁) (x r₂)
          ((torusDeRhamEquiv (powerLattice L 2) (2 * k)).symm
            (higherCodimSemiWitness L R k))).re =
      (∑ s : Fin k → Fin g,
        Complex.normSq
          (totalKVec u m c x (patAllZero k) s + totalKVec u m c x (patTwoLeadOne k) s)) +
      (2 / ((k : ℝ) * ((k : ℝ) - 1))) *
        ∑ s : Fin k → Fin g,
          Complex.normSq (∑ a : Fin k, totalKVec u m c x (patSingleOne k a) s) := by
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  have h00 :
      twoLeadTuple k (factorThetaClass L R 2 0) (factorThetaClass L R 2 0)
        (factorThetaClass L R 2 0) =
      fun j => factorThetaClass L R 2 (patAllZero k j) := by
    funext j; simp [twoLeadTuple, patAllZero]
  have h01 :
      twoLeadTuple k (factorThetaClass L R 2 0) (factorThetaClass L R 2 1)
        (factorThetaClass L R 2 0) =
      fun j => factorThetaClass L R 2 (patSingleOne k i₁ j) := by
    funext j
    unfold twoLeadTuple patSingleOne
    have hiff : j = i₁ ↔ j.1 = 1 := ⟨fun h => by subst h; rfl, fun h => Fin.ext h⟩
    by_cases hj0 : j.1 = 0
    · have hj1 : j ≠ i₁ := fun h => by subst h; norm_num [i₁] at hj0
      rw [ite_eq_left hj0, ite_eq_right hj1]
    · by_cases hj1 : j.1 = 1
      · rw [ite_eq_right hj0, ite_eq_left hj1, ite_eq_left (hiff.mpr hj1)]
      · have hne : j ≠ i₁ := fun h => hj1 (hiff.mp h)
        rw [ite_eq_right hj0, ite_eq_right hj1, ite_eq_right hne]
  have h11 :
      twoLeadTuple k (factorThetaClass L R 2 1) (factorThetaClass L R 2 1)
        (factorThetaClass L R 2 0) =
      fun j => factorThetaClass L R 2 (patTwoLeadOne k j) := by
    funext j
    unfold twoLeadTuple patTwoLeadOne
    by_cases hj0 : j.1 = 0
    · simp [hj0]
    · by_cases hj1 : j.1 = 1
      · simp [hj1]
      · simp [hj0, hj1]
  have hexp (r₁ r₂ : Fin m) :
      iterPairContraction k (x r₁) (x r₂)
        ((torusDeRhamEquiv (powerLattice L 2) (2 * k)).symm (higherCodimSemiWitness L R k)) =
      (∑ s : Fin k → Fin g,
        starRingEnd ℂ (kVecCoord u (x r₁) (patAllZero k) s) *
          kVecCoord u (x r₂) (patAllZero k) s) +
      ((2 / ((k : ℝ) - 1) : ℝ) : ℂ) *
        (∑ s : Fin k → Fin g,
          starRingEnd ℂ (kVecCoord u (x r₁) (patSingleOne k i₁) s) *
            kVecCoord u (x r₂) (patSingleOne k i₁) s) +
      (∑ s : Fin k → Fin g,
        starRingEnd ℂ (kVecCoord u (x r₁) (patTwoLeadOne k) s) *
          kVecCoord u (x r₂) (patTwoLeadOne k) s) +
      (∑ s : Fin k → Fin g,
        starRingEnd ℂ (kVecCoord u (x r₁) (patAllZero k) s) *
          kVecCoord u (x r₂) (patTwoLeadOne k) s) +
      (∑ s : Fin k → Fin g,
        starRingEnd ℂ (kVecCoord u (x r₁) (patTwoLeadOne k) s) *
          kVecCoord u (x r₂) (patAllZero k) s) +
      (∑ s : Fin k → Fin g,
        starRingEnd ℂ (kVecCoord u (x r₁) (patSingleOne k i₀) s) *
          kVecCoord u (x r₂) (patSingleOne k i₁) s) +
      (∑ s : Fin k → Fin g,
        starRingEnd ℂ (kVecCoord u (x r₁) (patSingleOne k i₁) s) *
          kVecCoord u (x r₂) (patSingleOne k i₀) s) := by
    unfold higherCodimSemiWitness
    dsimp only
    rw [h00, h01, h11]
    simp only [map_add, LinearEquiv.map_smul, iterPairContraction_add, iterPairContraction_csmul,
      iterCup_factorTheta_tuple_contraction L R hB u hu,
      iterCup_twoCross_contraction L R hk hB u hu, Finset.sum_add_distrib]
    ring
  simp_rw [hexp]
  have hpull_const :
      (∑ r₁ : Fin m, ∑ r₂ : Fin m,
        starRingEnd ℂ (c r₁) * c r₂ *
          (((2 / ((k : ℝ) - 1) : ℝ) : ℂ) *
            ∑ s : Fin k → Fin g,
              starRingEnd ℂ (kVecCoord u (x r₁) (patSingleOne k i₁) s) *
                kVecCoord u (x r₂) (patSingleOne k i₁) s)) =
      ((2 / ((k : ℝ) - 1) : ℝ) : ℂ) *
        ∑ s : Fin k → Fin g,
          starRingEnd ℂ (totalKVec u m c x (patSingleOne k i₁) s) *
            totalKVec u m c x (patSingleOne k i₁) s := by
    rw [← sum_sesqui_kVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r₂ _ => by ring
  simp only [mul_add, Finset.sum_add_distrib]
  rw [hpull_const, sum_sesqui_kVec, sum_sesqui_kVec, sum_sesqui_kVec, sum_sesqui_kVec,
    sum_sesqui_kVec, sum_sesqui_kVec]
  have hfam1 :
      (∑ s : Fin k → Fin g,
        starRingEnd ℂ (totalKVec u m c x (patAllZero k) s) *
          totalKVec u m c x (patAllZero k) s) +
      (∑ s : Fin k → Fin g,
        starRingEnd ℂ (totalKVec u m c x (patTwoLeadOne k) s) *
          totalKVec u m c x (patTwoLeadOne k) s) +
      (∑ s : Fin k → Fin g,
        starRingEnd ℂ (totalKVec u m c x (patAllZero k) s) *
          totalKVec u m c x (patTwoLeadOne k) s) +
      (∑ s : Fin k → Fin g,
        starRingEnd ℂ (totalKVec u m c x (patTwoLeadOne k) s) *
          totalKVec u m c x (patAllZero k) s) =
      ((∑ s : Fin k → Fin g,
        Complex.normSq
          (totalKVec u m c x (patAllZero k) s + totalKVec u m c x (patTwoLeadOne k) s) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← conj_mul_self_eq_normSq, map_add]
    ring
  have hfam2 :
      ((2 / ((k : ℝ) - 1) : ℝ) : ℂ) *
        (∑ s : Fin k → Fin g,
          starRingEnd ℂ (totalKVec u m c x (patSingleOne k i₁) s) *
            totalKVec u m c x (patSingleOne k i₁) s) +
      (∑ s : Fin k → Fin g,
        starRingEnd ℂ (totalKVec u m c x (patSingleOne k i₀) s) *
          totalKVec u m c x (patSingleOne k i₁) s) +
      (∑ s : Fin k → Fin g,
        starRingEnd ℂ (totalKVec u m c x (patSingleOne k i₁) s) *
          totalKVec u m c x (patSingleOne k i₀) s) =
      (((2 / ((k : ℝ) * ((k : ℝ) - 1))) *
        ∑ s : Fin k → Fin g,
          Complex.normSq (∑ a : Fin k, totalKVec u m c x (patSingleOne k a) s) : ℝ) : ℂ) := by
    let D := ∑ s : Fin k → Fin g,
      starRingEnd ℂ (totalKVec u m c x (patSingleOne k i₀) s) *
        totalKVec u m c x (patSingleOne k i₀) s
    let O := ∑ s : Fin k → Fin g,
      starRingEnd ℂ (totalKVec u m c x (patSingleOne k i₀) s) *
        totalKVec u m c x (patSingleOne k i₁) s
    have hD1 :
        (∑ s : Fin k → Fin g,
          starRingEnd ℂ (totalKVec u m c x (patSingleOne k i₁) s) *
            totalKVec u m c x (patSingleOne k i₁) s) = D :=
      totalKVec_singleOne_diag_eq hk u c x i₁
    have hOswap :
        (∑ s : Fin k → Fin g,
          starRingEnd ℂ (totalKVec u m c x (patSingleOne k i₁) s) *
            totalKVec u m c x (patSingleOne k i₀) s) = O :=
      totalKVec_singleOne_offdiag_eq hk u c x (fun h => by
        have := congrArg Fin.val h; norm_num [i₁, i₀] at this)
    have hRHS_expand :
        ((∑ s : Fin k → Fin g,
          Complex.normSq (∑ a : Fin k, totalKVec u m c x (patSingleOne k a) s) : ℝ) : ℂ) =
        (k : ℂ) * D + ((k : ℂ) * ((k : ℂ) - 1)) * O := by
      rw [Complex.ofReal_sum]
      have hsq_sum :
          (∑ s : Fin k → Fin g,
            (Complex.normSq (∑ a : Fin k, totalKVec u m c x (patSingleOne k a) s) : ℂ)) =
          ∑ a : Fin k, ∑ b : Fin k,
            ∑ s : Fin k → Fin g,
              starRingEnd ℂ (totalKVec u m c x (patSingleOne k a) s) *
                totalKVec u m c x (patSingleOne k b) s := by
        have h1 :
            (∑ s : Fin k → Fin g,
              (Complex.normSq (∑ a : Fin k, totalKVec u m c x (patSingleOne k a) s) : ℂ)) =
            ∑ s : Fin k → Fin g,
              ∑ a : Fin k, ∑ b : Fin k,
                starRingEnd ℂ (totalKVec u m c x (patSingleOne k a) s) *
                  totalKVec u m c x (patSingleOne k b) s := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← conj_mul_self_eq_normSq, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
        rw [h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      rw [hsq_sum, ← Finset.sum_product']
      let P : Finset (Fin k × Fin k) := Finset.univ ×ˢ Finset.univ
      have hsplitP := (Finset.sum_filter_add_sum_filter_not P
        (fun p : Fin k × Fin k => p.1 = p.2)
        (fun p => ∑ s : Fin k → Fin g,
          starRingEnd ℂ (totalKVec u m c x (patSingleOne k p.1) s) *
            totalKVec u m c x (patSingleOne k p.2) s)).symm
      rw [hsplitP]
      congr 1
      · have hdiag_eq :
            ∀ p ∈ P.filter (fun p : Fin k × Fin k => p.1 = p.2),
              (∑ s : Fin k → Fin g,
                starRingEnd ℂ (totalKVec u m c x (patSingleOne k p.1) s) *
                  totalKVec u m c x (patSingleOne k p.2) s) = D := by
          intro ⟨a, b⟩ hp
          have hab : a = b := (Finset.mem_filter.mp hp).2
          subst hab
          exact totalKVec_singleOne_diag_eq hk u c x a
        rw [Finset.sum_congr rfl hdiag_eq, Finset.sum_const, nsmul_eq_mul]
        have hcard : (P.filter fun p : Fin k × Fin k => p.1 = p.2).card = k := by
          have himg :
              P.filter (fun p : Fin k × Fin k => p.1 = p.2) =
                Finset.univ.image (fun a : Fin k => (a, a)) := by
            ext ⟨a, b⟩; simp [P, eq_comm]
          rw [himg, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1),
            Finset.card_fin]
        rw [hcard]
      · have hoff_eq :
            ∀ p ∈ P.filter (fun p : Fin k × Fin k => ¬p.1 = p.2),
              (∑ s : Fin k → Fin g,
                starRingEnd ℂ (totalKVec u m c x (patSingleOne k p.1) s) *
                  totalKVec u m c x (patSingleOne k p.2) s) = O := by
          intro ⟨a, b⟩ hp
          exact totalKVec_singleOne_offdiag_eq hk u c x (Finset.mem_filter.mp hp).2
        rw [Finset.sum_congr rfl hoff_eq, Finset.sum_const, nsmul_eq_mul,
          card_offdiag_fin k]
        have hk1 : ((k * (k - 1) : ℕ) : ℂ) = (k : ℂ) * ((k : ℂ) - 1) := by
          have hle : 1 ≤ k := by omega
          push_cast [Nat.cast_sub hle]
          ring
        rw [hk1]
    rw [hD1, hOswap, Complex.ofReal_mul, hRHS_expand]
    have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk1 : ((k : ℂ) - 1) ≠ 0 := by
      have : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
      have hneR : ((k : ℝ) - 1) ≠ 0 := by linarith
      exact_mod_cast hneR
    push_cast
    field_simp [hk0, hk1]
    ring
  have htot :
      (∑ s : Fin k → Fin g,
        starRingEnd ℂ (totalKVec u m c x (patAllZero k) s) *
          totalKVec u m c x (patAllZero k) s) +
      ((2 / ((k : ℝ) - 1) : ℝ) : ℂ) *
        (∑ s : Fin k → Fin g,
          starRingEnd ℂ (totalKVec u m c x (patSingleOne k i₁) s) *
            totalKVec u m c x (patSingleOne k i₁) s) +
      (∑ s : Fin k → Fin g,
        starRingEnd ℂ (totalKVec u m c x (patTwoLeadOne k) s) *
          totalKVec u m c x (patTwoLeadOne k) s) +
      (∑ s : Fin k → Fin g,
        starRingEnd ℂ (totalKVec u m c x (patAllZero k) s) *
          totalKVec u m c x (patTwoLeadOne k) s) +
      (∑ s : Fin k → Fin g,
        starRingEnd ℂ (totalKVec u m c x (patTwoLeadOne k) s) *
          totalKVec u m c x (patAllZero k) s) +
      (∑ s : Fin k → Fin g,
        starRingEnd ℂ (totalKVec u m c x (patSingleOne k i₀) s) *
          totalKVec u m c x (patSingleOne k i₁) s) +
      (∑ s : Fin k → Fin g,
        starRingEnd ℂ (totalKVec u m c x (patSingleOne k i₁) s) *
          totalKVec u m c x (patSingleOne k i₀) s) =
      (((∑ s : Fin k → Fin g,
          Complex.normSq
            (totalKVec u m c x (patAllZero k) s + totalKVec u m c x (patTwoLeadOne k) s)) +
        (2 / ((k : ℝ) * ((k : ℝ) - 1))) *
          ∑ s : Fin k → Fin g,
            Complex.normSq (∑ a : Fin k, totalKVec u m c x (patSingleOne k a) s) : ℝ) : ℂ) := by
    rw [Complex.ofReal_add, ← hfam1, ← hfam2]
    ring
  rw [htot, Complex.ofReal_re]

theorem higherCodimSemiWitness_mem_semiCanonical
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g k : ℕ} (hk : 2 ≤ k) (hB : Nonempty (PrincipalMarking R (Fin g))) :
    higherCodimSemiWitness L R k ∈ SemiCanonicalCone L R 2 k := by
  have hCan := higherCodimSemiWitness_mem_canonicalCycleSpace L R k
  refine ⟨⟨canonicalCycle_isRealHodgeType L R hB hCan, fun m c x => ?_⟩, hCan⟩
  obtain ⟨u, hu⟩ := exists_riemannOrthonormalBasis R hB
  rw [higherCodimSemiWitness_quadForm L R hk hB u hu m c x]
  have hk_pos : (0 : ℝ) ≤ 2 / ((k : ℝ) * ((k : ℝ) - 1)) := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      linarith
    exact div_nonneg (by norm_num) (mul_nonneg hk0 hk1)
  exact add_nonneg
    (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
    (mul_nonneg hk_pos (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _))

/-! ### Obstruction `higherCodimSemiWitness L R k ∉ StrongPositiveCone (powerLattice L 2) k` (`3 ≤ k ≤ g`) -/

omit [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  [FiniteDimensional ℝ V] in
private theorem strongDecomp_quadForm_eq
    {W₀ : Type*} [NormedAddCommGroup W₀] [NormedSpace ℝ W₀] [NormedSpace ℂ W₀]
    [IsScalarTower ℝ ℂ W₀] [FiniteDimensional ℝ W₀]
    (Λ : Submodule ℤ W₀) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {k m q : ℕ} (c : Fin m → ℝ) (ℓ : Fin m → Fin k → (W₀ →L[ℂ] ℂ))
    {α : TorusDeRhamCohomology Λ (2 * k)}
    (hα : α = ∑ r : Fin m, (c r : ℂ) • decomposableStrongClass Λ k (ℓ r))
    (γ : Fin q → ℂ) (w : Fin q → Fin k → W₀) :
    (∑ a : Fin q, ∑ b : Fin q,
      starRingEnd ℂ (γ a) * γ b *
        iterPairContraction k (w a) (w b) ((torusDeRhamEquiv Λ (2 * k)).symm α)).re =
      ∑ r : Fin m, c r *
        Complex.normSq (∑ a : Fin q, γ a * Matrix.det (fun i j : Fin k => ℓ r i (w a j))) := by
  subst hα
  have hEq :
      (∑ a : Fin q, ∑ b : Fin q,
        starRingEnd ℂ (γ a) * γ b *
          iterPairContraction k (w a) (w b)
            ((torusDeRhamEquiv Λ (2 * k)).symm
              (∑ r : Fin m, (c r : ℂ) • decomposableStrongClass Λ k (ℓ r)))) =
      ((∑ r : Fin m, c r *
        Complex.normSq (∑ a : Fin q, γ a * Matrix.det (fun i j : Fin k => ℓ r i (w a j))) : ℝ) : ℂ) := by
    simp only [map_sum, LinearEquiv.map_smul, iterPairContraction_sum, iterPairContraction_csmul,
      iterPairContraction_decomposableStrongClass]
    simp_rw [Finset.mul_sum]
    conv_lhs =>
      arg 2; ext a
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    let D : Fin q → ℂ := fun a => Matrix.det (fun i j : Fin k => ℓ r i (w a j))
    change (∑ a : Fin q, ∑ b : Fin q,
        starRingEnd ℂ (γ a) * γ b * ((c r : ℂ) • (starRingEnd ℂ (D a) * D b))) =
      ((c r * Complex.normSq (∑ a : Fin q, γ a * D a) : ℝ) : ℂ)
    rw [Complex.ofReal_mul, ← conj_mul_self_eq_normSq]
    simp only [smul_eq_mul, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [hEq, Complex.ofReal_re]

omit [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] in
private theorem sum_singleOne_eq_zero_of_not_injective {g k : ℕ}
    (u : Module.Basis (Fin g) ℂ V) (x : Fin k → (Fin 2 → V))
    {s : Fin k → Fin g} (hnot : ¬Function.Injective s) :
    (∑ a : Fin k, kVecCoord u x (patSingleOne k a) s) = 0 := by
  have hex : ∃ i j : Fin k, i ≠ j ∧ s i = s j := by
    by_contra h
    push Not at h
    exact hnot fun i j hij => by
      by_contra hne
      exact absurd hij (h i j hne)
  obtain ⟨i, j, hij, hsij⟩ := hex
  let π : Equiv.Perm (Fin k) := Equiv.swap i j
  have hsπ : s ∘ π = s := by
    funext r
    change s (Equiv.swap i j r) = s r
    by_cases hri : r = i
    · subst hri; simp [hsij]
    · by_cases hrj : r = j
      · subst hrj; simp [hsij]
      · simp [Equiv.swap_apply_of_ne_of_ne hri hrj]
  have hsign : (Equiv.Perm.sign π : ℤ) = -1 := by
    simp [π, Equiv.Perm.sign_swap hij]
  have hswap_term (a : Fin k) :
      kVecCoord u x (patSingleOne k (π a)) s = -kVecCoord u x (patSingleOne k a) s := by
    have hpat : patSingleOne k a ∘ π = patSingleOne k (π a) := by
      funext r
      change (if π r = a then (1 : Fin 2) else 0) = if r = π a then 1 else 0
      have hiff : π r = a ↔ r = π a := by
        constructor
        · intro h; rw [← h]; simp [π]
        · intro h; rw [h]; simp [π]
      by_cases h : r = π a
      · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
      · rw [ite_eq_right (fun hp => h (hiff.mp hp)), ite_eq_right h]
    have h := kVecCoord_comp_perm u x (patSingleOne k a) s π
    rw [hpat, hsπ, hsign] at h
    simpa using h
  have hsum_eq :
      (∑ a : Fin k, kVecCoord u x (patSingleOne k a) s) =
        ∑ a : Fin k, kVecCoord u x (patSingleOne k (π a)) s :=
    (Equiv.sum_comp π fun a => kVecCoord u x (patSingleOne k a) s).symm
  have hneg :
      (∑ a : Fin k, kVecCoord u x (patSingleOne k (π a)) s) =
        -(∑ a : Fin k, kVecCoord u x (patSingleOne k a) s) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => hswap_term a
  rw [hneg] at hsum_eq
  have h2 : (2 : ℂ) * (∑ a : Fin k, kVecCoord u x (patSingleOne k a) s) = 0 := by
    linear_combination hsum_eq
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

omit [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] in
private theorem coord_basis_apply {g : ℕ} (u : Module.Basis (Fin g) ℂ V) (s t : Fin g) :
    u.coord s (u t) = if s = t then 1 else 0 := by
  simp [u.coord_apply, u.repr_self, Finsupp.single_apply, eq_comm]

omit [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  [FiniteDimensional ℝ V] in
private theorem det_updateCol_one {k : ℕ} (a : Fin k) (v : Fin k → ℂ) :
    Matrix.det ((1 : Matrix (Fin k) (Fin k) ℂ).updateCol a v) = v a := by
  rw [Matrix.det_apply']
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin k))]
  · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul,
      Equiv.Perm.coe_one, id_eq]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
    have hrest :
        (∏ i ∈ Finset.univ.erase a,
          ((1 : Matrix (Fin k) (Fin k) ℂ).updateCol a v) i i) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have hia : i ≠ a := (Finset.mem_erase.mp hi).1
      rw [Matrix.updateCol_ne hia, Matrix.one_apply_eq]
    rw [hrest, mul_one, Matrix.updateCol_self]
  · intro σ _ hσ
    have hex : ∃ i : Fin k, i ≠ a ∧ σ i ≠ i := by
      by_contra hall
      push Not at hall
      apply hσ
      apply Equiv.ext
      intro i
      change σ i = i
      by_cases hia : i = a
      · rw [hia]
        by_contra hσa
        have hfix := hall (σ a) hσa
        exact hσa (σ.injective hfix)
      · exact hall i hia
    obtain ⟨i, hia, hσi⟩ := hex
    have hzero :
        (∏ j : Fin k, ((1 : Matrix (Fin k) (Fin k) ℂ).updateCol a v) (σ j) j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by
        rw [Matrix.updateCol_ne hia, Matrix.one_apply_ne hσi])
    rw [hzero, mul_zero]
  · simp

theorem higherCodimSemiWitness_not_strongPositive
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g k : ℕ} (hk : 3 ≤ k) (hkg : k ≤ g) (hB : Nonempty (PrincipalMarking R (Fin g))) :
    higherCodimSemiWitness L R k ∉ StrongPositiveCone (powerLattice L 2) k := by
  obtain ⟨u, hu⟩ := exists_riemannOrthonormalBasis R hB
  rintro ⟨m, c, ℓ, hc, hEq⟩
  let emb : Fin k → Fin g := fun j => ⟨j.1, Nat.lt_of_lt_of_le j.2 hkg⟩
  have hemb_inj : Function.Injective emb := fun i j h =>
    Fin.ext (congrArg (Fin.val : Fin g → ℕ) h)
  have hk2 : 2 ≤ k := by omega
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  let i₂ : Fin k := ⟨2, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h => by have := congrArg Fin.val h; norm_num [i₀, i₁] at this
  have hi₀₂ : i₀ ≠ i₂ := fun h => by have := congrArg Fin.val h; norm_num [i₀, i₂] at this
  have hi₁₂ : i₁ ≠ i₂ := fun h => by have := congrArg Fin.val h; norm_num [i₁, i₂] at this
  have hp01 : (0 : Fin 2) ≠ 1 := by decide
  have hp10 : (1 : Fin 2) ≠ 0 := by decide
  have hzero_det :
      ∀ {q : ℕ} (γ : Fin q → ℂ) (w : Fin q → Fin k → (Fin 2 → V)),
        (∑ a : Fin q, ∑ b : Fin q,
          starRingEnd ℂ (γ a) * γ b *
            iterPairContraction k (w a) (w b)
              ((torusDeRhamEquiv (powerLattice L 2) (2 * k)).symm
                (higherCodimSemiWitness L R k))).re = 0 →
        ∀ r : Fin m, 0 < c r →
          (∑ a : Fin q, γ a * Matrix.det (fun i j : Fin k => ℓ r i (w a j))) = 0 := by
    intro q γ w h0 r hcr
    rw [strongDecomp_quadForm_eq (powerLattice L 2) c ℓ hEq γ w] at h0
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun r' _ =>
      mul_nonneg (hc r') (Complex.normSq_nonneg _)).mp h0 r (Finset.mem_univ r)
    rcases mul_eq_zero.mp hall with hcz | hnorm
    · linarith
    · exact Complex.normSq_eq_zero.mp hnorm
  -- 1. Test `e0` (all slots in factor 0) to pick `r₀` with `0 < c r₀` and `det U ≠ 0`.
  let e0 : Fin k → (Fin 2 → V) := fun j => Pi.single (0 : Fin 2) (u (emb j))
  have he0_allZero : kVecCoord u e0 (patAllZero k) emb = 1 := by
    unfold kVecCoord
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin k))]
    · simp only [Equiv.Perm.sign_one, Units.val_one, one_zsmul, Equiv.Perm.coe_one, id_eq]
      refine Finset.prod_eq_one fun i _ => ?_
      dsimp only [e0, patAllZero]
      rw [Pi.single_eq_same, coord_basis_apply, ite_eq_left rfl]
    · intro σ _ hσ
      have hex : ∃ i : Fin k, σ i ≠ i := by
        by_contra hall
        push Not at hall
        exact hσ (Equiv.ext hall)
      obtain ⟨i, hσi⟩ := hex
      have hne : emb i ≠ emb (σ i) := fun h => hσi (hemb_inj h).symm
      have hz :
          (∏ j : Fin k, u.coord (emb j) (e0 (σ j) (patAllZero k j))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by
          dsimp only [e0, patAllZero]
          rw [Pi.single_eq_same, coord_basis_apply, ite_eq_right hne])
      rw [hz, smul_zero]
    · simp
  have he0_twoLead : kVecCoord u e0 (patTwoLeadOne k) emb = 0 := by
    unfold kVecCoord
    refine Finset.sum_eq_zero fun σ _ => ?_
    have hz :
        (∏ j : Fin k, u.coord (emb j) (e0 (σ j) (patTwoLeadOne k j))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by
        have hpat1 : patTwoLeadOne k i₀ = 1 := by simp [patTwoLeadOne, i₀]
        rw [hpat1]
        dsimp only [e0]
        rw [Pi.single_eq_of_ne hp10, map_zero])
    rw [hz, smul_zero]
  have he0_pos :
      0 < (∑ a : Fin 1, ∑ b : Fin 1,
        starRingEnd ℂ ((fun _ : Fin 1 => (1 : ℂ)) a) * (fun _ : Fin 1 => (1 : ℂ)) b *
          iterPairContraction k ((fun _ : Fin 1 => e0) a) ((fun _ : Fin 1 => e0) b)
            ((torusDeRhamEquiv (powerLattice L 2) (2 * k)).symm
              (higherCodimSemiWitness L R k))).re := by
    rw [higherCodimSemiWitness_quadForm L R hk2 hB u hu 1 (fun _ => 1) (fun _ => e0)]
    have hfam2_nn :
        0 ≤ (2 / ((k : ℝ) * ((k : ℝ) - 1))) *
          ∑ s : Fin k → Fin g,
            Complex.normSq (∑ a : Fin k,
              totalKVec u 1 (fun _ => 1) (fun _ => e0) (patSingleOne k a) s) := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
        linarith
      exact mul_nonneg (div_nonneg (by norm_num) (mul_nonneg hk0 hk1))
        (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
    have hfam1_ge :
        1 ≤ ∑ s : Fin k → Fin g,
          Complex.normSq
            (totalKVec u 1 (fun _ => 1) (fun _ => e0) (patAllZero k) s +
              totalKVec u 1 (fun _ => 1) (fun _ => e0) (patTwoLeadOne k) s) := by
      have hsingle := Finset.single_le_sum
        (f := fun s : Fin k → Fin g =>
          Complex.normSq
            (totalKVec u 1 (fun _ => 1) (fun _ => e0) (patAllZero k) s +
              totalKVec u 1 (fun _ => 1) (fun _ => e0) (patTwoLeadOne k) s))
        (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ emb)
      have hval :
          totalKVec u 1 (fun _ => 1) (fun _ => e0) (patAllZero k) emb +
            totalKVec u 1 (fun _ => 1) (fun _ => e0) (patTwoLeadOne k) emb = 1 := by
        unfold totalKVec
        rw [Fin.sum_univ_one, Fin.sum_univ_one, one_mul, one_mul, he0_allZero, he0_twoLead,
          add_zero]
      rw [hval, Complex.normSq_one] at hsingle
      exact hsingle
    linarith
  have hex_r0 :
      ∃ r₀ : Fin m, 0 < c r₀ ∧ Matrix.det (fun i j : Fin k => ℓ r₀ i (e0 j)) ≠ 0 := by
    rw [strongDecomp_quadForm_eq (powerLattice L 2) c ℓ hEq (fun _ : Fin 1 => (1 : ℂ))
      (fun _ : Fin 1 => e0)] at he0_pos
    by_contra hall
    push Not at hall
    have hsum0 :
        (∑ r : Fin m, c r *
          Complex.normSq (∑ a : Fin 1, (1 : ℂ) *
            Matrix.det (fun i j : Fin k => ℓ r i (e0 j)))) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [Fin.sum_univ_one, one_mul]
      by_cases hcr : 0 < c r
      · rw [hall r hcr, Complex.normSq_zero, mul_zero]
      · have hc0 : c r = 0 := le_antisymm (not_lt.mp hcr) (hc r)
        rw [hc0, zero_mul]
    linarith
  obtain ⟨r₀, hcr₀, hUdet⟩ := hex_r0
  let U : Matrix (Fin k) (Fin k) ℂ := fun i j => ℓ r₀ i (Pi.single (0 : Fin 2) (u (emb j)))
  let W : Matrix (Fin k) (Fin k) ℂ := fun i j => ℓ r₀ i (Pi.single (1 : Fin 2) (u (emb j)))
  have hUunit : IsUnit U.det := isUnit_iff_ne_zero.mpr hUdet
  let T : Matrix (Fin k) (Fin k) ℂ := U⁻¹ * W
  have hUT : U * T = W := by
    dsimp [T]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv U hUunit, Matrix.one_mul]
  have hdet_singleCol (a b : Fin k) :
      Matrix.det (fun i j : Fin k =>
        ℓ r₀ i (if j = a then Pi.single (1 : Fin 2) (u (emb b))
          else Pi.single (0 : Fin 2) (u (emb j)))) =
      U.det * T a b := by
    let M : Matrix (Fin k) (Fin k) ℂ := fun i j =>
      ℓ r₀ i (if j = a then Pi.single (1 : Fin 2) (u (emb b))
        else Pi.single (0 : Fin 2) (u (emb j)))
    have hM : M = U * ((1 : Matrix (Fin k) (Fin k) ℂ).updateCol a (fun r => T r b)) := by
      ext i j
      rw [Matrix.mul_apply]
      by_cases hja : j = a
      · subst hja
        have hcol :
            (∑ r : Fin k, U i r * ((1 : Matrix (Fin k) (Fin k) ℂ).updateCol j (fun r => T r b)) r j) =
              ∑ r : Fin k, U i r * T r b :=
          Finset.sum_congr rfl fun r _ => by rw [Matrix.updateCol_self]
        rw [hcol]
        have hW : (∑ r : Fin k, U i r * T r b) = W i b := congrFun (congrFun hUT i) b
        rw [hW]
        simp [M, W]
      · have hcol :
            (∑ r : Fin k, U i r * ((1 : Matrix (Fin k) (Fin k) ℂ).updateCol a (fun r => T r b)) r j) =
              U i j := by
          rw [Finset.sum_eq_single j]
          · rw [Matrix.updateCol_ne hja, Matrix.one_apply_eq, mul_one]
          · intro r _ hrj
            rw [Matrix.updateCol_ne hja, Matrix.one_apply_ne hrj, mul_zero]
          · simp
        rw [hcol]
        simp [M, U, hja]
    change M.det = U.det * T a b
    rw [hM, Matrix.det_mul, det_updateCol_one]
  -- 2. Off-diagonal entries vanish: `T a b = 0` for `a ≠ b`.
  have hT_off : ∀ a b : Fin k, a ≠ b → T a b = 0 := by
    intro a b hab
    let w : Fin k → (Fin 2 → V) := fun j =>
      if j = a then Pi.single (1 : Fin 2) (u (emb b)) else Pi.single (0 : Fin 2) (u (emb j))
    have hw_all0 (s : Fin k → Fin g) : kVecCoord u w (patAllZero k) s = 0 := by
      unfold kVecCoord
      refine Finset.sum_eq_zero fun σ _ => ?_
      have hz :
          (∏ i : Fin k, u.coord (s i) (w (σ i) (patAllZero k i))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (σ.symm a)) (by
          dsimp only [w, patAllZero]
          rw [σ.apply_symm_apply, ite_eq_left rfl, Pi.single_eq_of_ne hp01, map_zero])
      rw [hz, smul_zero]
    have hw_two1 (s : Fin k → Fin g) : kVecCoord u w (patTwoLeadOne k) s = 0 := by
      unfold kVecCoord
      refine Finset.sum_eq_zero fun σ _ => ?_
      by_cases h0 : σ i₀ = a
      · have h1 : σ i₁ ≠ a := fun h => hi₀₁ (σ.injective (h0.trans h.symm))
        have hz :
            (∏ i : Fin k, u.coord (s i) (w (σ i) (patTwoLeadOne k i))) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₁) (by
            have hp1 : patTwoLeadOne k i₁ = 1 := by simp [patTwoLeadOne, i₁]
            rw [hp1]; dsimp only [w]; rw [ite_eq_right h1, Pi.single_eq_of_ne hp10, map_zero])
        rw [hz, smul_zero]
      · have hz :
            (∏ i : Fin k, u.coord (s i) (w (σ i) (patTwoLeadOne k i))) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (by
            have hp0 : patTwoLeadOne k i₀ = 1 := by simp [patTwoLeadOne, i₀]
            rw [hp0]; dsimp only [w]; rw [ite_eq_right h0, Pi.single_eq_of_ne hp10, map_zero])
        rw [hz, smul_zero]
    have hw_single (s : Fin k → Fin g) :
        (∑ idx : Fin k, kVecCoord u w (patSingleOne k idx) s) = 0 := by
      by_cases hinj : Function.Injective s
      · refine Finset.sum_eq_zero fun idx _ => ?_
        unfold kVecCoord
        refine Finset.sum_eq_zero fun σ _ => ?_
        by_cases hσa : σ idx = a
        · by_cases hs1 : s idx = emb b
          · let j_b : Fin k := σ.symm b
            have hjb_ne : j_b ≠ idx := by
              intro h
              have : b = a := by
                calc b = σ j_b := (σ.apply_symm_apply b).symm
                _ = σ idx := congrArg σ h
                _ = a := hσa
              exact hab this.symm
            have hσjb_ne : σ j_b ≠ a := by rw [σ.apply_symm_apply]; exact hab.symm
            have hs2 : s j_b ≠ emb (σ j_b) := by
              rw [σ.apply_symm_apply, ← hs1]
              exact fun h => hjb_ne (hinj h)
            have hz :
                (∏ i : Fin k, u.coord (s i) (w (σ i) (patSingleOne k idx i))) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ j_b) (by
                have hp0 : patSingleOne k idx j_b = 0 := ite_eq_right hjb_ne
                rw [hp0]; dsimp only [w]
                rw [ite_eq_right hσjb_ne, Pi.single_eq_same, coord_basis_apply, ite_eq_right hs2])
            rw [hz, smul_zero]
          · have hz :
                (∏ i : Fin k, u.coord (s i) (w (σ i) (patSingleOne k idx i))) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ idx) (by
                have hp1 : patSingleOne k idx idx = 1 := ite_eq_left rfl
                rw [hp1]; dsimp only [w]
                rw [ite_eq_left hσa, Pi.single_eq_same, coord_basis_apply, ite_eq_right hs1])
            rw [hz, smul_zero]
        · have hz :
              (∏ i : Fin k, u.coord (s i) (w (σ i) (patSingleOne k idx i))) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ idx) (by
              have hp1 : patSingleOne k idx idx = 1 := ite_eq_left rfl
              rw [hp1]; dsimp only [w]
              rw [ite_eq_right hσa, Pi.single_eq_of_ne hp10, map_zero])
          rw [hz, smul_zero]
      · exact sum_singleOne_eq_zero_of_not_injective u w hinj
    have hquad0 :
        (∑ p : Fin 1, ∑ q : Fin 1,
          starRingEnd ℂ ((fun _ : Fin 1 => (1 : ℂ)) p) * (fun _ : Fin 1 => (1 : ℂ)) q *
            iterPairContraction k ((fun _ : Fin 1 => w) p) ((fun _ : Fin 1 => w) q)
              ((torusDeRhamEquiv (powerLattice L 2) (2 * k)).symm
                (higherCodimSemiWitness L R k))).re = 0 := by
      rw [higherCodimSemiWitness_quadForm L R hk2 hB u hu 1 (fun _ => 1) (fun _ => w)]
      have htk (pat : Fin k → Fin 2) (s : Fin k → Fin g) :
          totalKVec u 1 (fun _ => 1) (fun _ => w) pat s = kVecCoord u w pat s := by
        unfold totalKVec; rw [Fin.sum_univ_one, one_mul]
      simp_rw [htk, hw_all0, hw_two1, hw_single]
      simp
    have hdet0 := hzero_det (fun _ : Fin 1 => (1 : ℂ)) (fun _ : Fin 1 => w) hquad0 r₀ hcr₀
    rw [Fin.sum_univ_one, one_mul, hdet_singleCol a b] at hdet0
    exact (mul_eq_zero.mp hdet0).resolve_left hUdet
  -- 3. Diagonal entries coincide: `T a a = T i₀ i₀` for all `a`.
  have hT_diag : ∀ a : Fin k, T a a = T i₀ i₀ := by
    intro a
    let w_d : Fin k → Fin k → (Fin 2 → V) := fun r j =>
      if j = r then Pi.single (1 : Fin 2) (u (emb r)) else Pi.single (0 : Fin 2) (u (emb j))
    have hwd_all0 (r : Fin k) (s : Fin k → Fin g) :
        kVecCoord u (w_d r) (patAllZero k) s = 0 := by
      unfold kVecCoord
      refine Finset.sum_eq_zero fun σ _ => ?_
      have hz :
          (∏ i : Fin k, u.coord (s i) (w_d r (σ i) (patAllZero k i))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (σ.symm r)) (by
          dsimp only [w_d, patAllZero]
          rw [σ.apply_symm_apply, ite_eq_left rfl, Pi.single_eq_of_ne hp01, map_zero])
      rw [hz, smul_zero]
    have hwd_two1 (r : Fin k) (s : Fin k → Fin g) :
        kVecCoord u (w_d r) (patTwoLeadOne k) s = 0 := by
      unfold kVecCoord
      refine Finset.sum_eq_zero fun σ _ => ?_
      by_cases h0 : σ i₀ = r
      · have h1 : σ i₁ ≠ r := fun h => hi₀₁ (σ.injective (h0.trans h.symm))
        have hz :
            (∏ i : Fin k, u.coord (s i) (w_d r (σ i) (patTwoLeadOne k i))) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₁) (by
            have hp1 : patTwoLeadOne k i₁ = 1 := by simp [patTwoLeadOne, i₁]
            rw [hp1]; dsimp only [w_d]; rw [ite_eq_right h1, Pi.single_eq_of_ne hp10, map_zero])
        rw [hz, smul_zero]
      · have hz :
            (∏ i : Fin k, u.coord (s i) (w_d r (σ i) (patTwoLeadOne k i))) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (by
            have hp0 : patTwoLeadOne k i₀ = 1 := by simp [patTwoLeadOne, i₀]
            rw [hp0]; dsimp only [w_d]; rw [ite_eq_right h0, Pi.single_eq_of_ne hp10, map_zero])
        rw [hz, smul_zero]
    have hwd_single_eq (r : Fin k) (s : Fin k → Fin g) :
        (∑ idx : Fin k, kVecCoord u (w_d r) (patSingleOne k idx) s) =
          if Function.Injective s then kVecCoord u e0 (patAllZero k) s else 0 := by
      by_cases hinj : Function.Injective s
      · simp only [hinj, ↓reduceIte]
        unfold kVecCoord
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_eq_single (σ.symm r)]
        · congr 1
          refine Finset.prod_congr rfl fun i _ => ?_
          by_cases hi : i = σ.symm r
          · rw [hi]
            have hp1 : patSingleOne k (σ.symm r) (σ.symm r) = 1 := ite_eq_left rfl
            rw [hp1]; dsimp only [w_d, e0, patAllZero]
            rw [σ.apply_symm_apply, ite_eq_left rfl, Pi.single_eq_same, Pi.single_eq_same]
          · have hσi : σ i ≠ r := fun h => hi (by rw [← h, σ.symm_apply_apply])
            have hp0 : patSingleOne k (σ.symm r) i = 0 := ite_eq_right hi
            rw [hp0]; dsimp only [w_d, e0, patAllZero]
            rw [ite_eq_right hσi]
        · intro idx _ hidx
          have hσidx : σ idx ≠ r := fun h => hidx (by rw [← h, σ.symm_apply_apply])
          have hz :
              (∏ i : Fin k, u.coord (s i) (w_d r (σ i) (patSingleOne k idx i))) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ idx) (by
              have hp1 : patSingleOne k idx idx = 1 := ite_eq_left rfl
              rw [hp1]; dsimp only [w_d]; rw [ite_eq_right hσidx, Pi.single_eq_of_ne hp10, map_zero])
          rw [hz, smul_zero]
        · simp
      · simp only [hinj, ↓reduceIte]
        exact sum_singleOne_eq_zero_of_not_injective u (w_d r) hinj
    let γ2 : Fin 2 → ℂ := ![1, -1]
    let w2 : Fin 2 → Fin k → (Fin 2 → V) := ![w_d a, w_d i₀]
    have hquad0 :
        (∑ p : Fin 2, ∑ q : Fin 2,
          starRingEnd ℂ (γ2 p) * γ2 q *
            iterPairContraction k (w2 p) (w2 q)
              ((torusDeRhamEquiv (powerLattice L 2) (2 * k)).symm
                (higherCodimSemiWitness L R k))).re = 0 := by
      rw [higherCodimSemiWitness_quadForm L R hk2 hB u hu 2 γ2 w2]
      have htk0 (s : Fin k → Fin g) :
          totalKVec u 2 γ2 w2 (patAllZero k) s = 0 := by
        unfold totalKVec; rw [Fin.sum_univ_two]; dsimp only [γ2, w2]; simp [hwd_all0]
      have htk2 (s : Fin k → Fin g) :
          totalKVec u 2 γ2 w2 (patTwoLeadOne k) s = 0 := by
        unfold totalKVec; rw [Fin.sum_univ_two]; dsimp only [γ2, w2]; simp [hwd_two1]
      have htk1 (s : Fin k → Fin g) :
          (∑ idx : Fin k, totalKVec u 2 γ2 w2 (patSingleOne k idx) s) = 0 := by
        unfold totalKVec
        simp_rw [Fin.sum_univ_two]
        dsimp only [γ2, w2]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, neg_one_mul]
        rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, hwd_single_eq a s,
          hwd_single_eq i₀ s, add_neg_cancel]
      simp_rw [htk0, htk2, htk1]
      simp
    have hdet0 := hzero_det γ2 w2 hquad0 r₀ hcr₀
    rw [Fin.sum_univ_two] at hdet0
    dsimp only [γ2, w2] at hdet0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, neg_one_mul] at hdet0
    rw [hdet_singleCol a a, hdet_singleCol i₀ i₀] at hdet0
    have hsub : U.det * (T a a - T i₀ i₀) = 0 := by linear_combination hdet0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hUdet)
  -- 4. Scalar `μ := T i₀ i₀` satisfies `W = μ • U`, and testing weight-3 tuple (`k ≥ 3`) forces `μ = 0`.
  let μ : ℂ := T i₀ i₀
  have hW_smul : ∀ i j : Fin k, W i j = μ * U i j := by
    intro i j
    rw [← hUT, Matrix.mul_apply, Finset.sum_eq_single j]
    · rw [hT_diag j]; dsimp [μ]; ring
    · intro r _ hrj
      rw [hT_off r j hrj, mul_zero]
    · simp
  let w3 : Fin k → (Fin 2 → V) := fun j =>
    if j.1 < 3 then Pi.single (1 : Fin 2) (u (emb j)) else Pi.single (0 : Fin 2) (u (emb j))
  have hw3_vanish (pat : Fin k → Fin 2)
      (hpat : ∀ i : Fin k, pat i = 1 → i = i₀ ∨ i = i₁) (s : Fin k → Fin g) :
      kVecCoord u w3 pat s = 0 := by
    unfold kVecCoord
    refine Finset.sum_eq_zero fun σ _ => ?_
    have hex : ∃ m ∈ ({σ.symm i₀, σ.symm i₁, σ.symm i₂} : Finset (Fin k)),
        m ≠ i₀ ∧ m ≠ i₁ := by
      by_contra hall
      push Not at hall
      have hsub :
          ({σ.symm i₀, σ.symm i₁, σ.symm i₂} : Finset (Fin k)) ⊆ ({i₀, i₁} : Finset (Fin k)) := by
        intro m hm
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases hm0 : m = i₀
        · exact Or.inl hm0
        · exact Or.inr (hall m hm hm0)
      have hc3 : ({σ.symm i₀, σ.symm i₁, σ.symm i₂} : Finset (Fin k)).card = 3 := by
        have h01 : σ.symm i₀ ≠ σ.symm i₁ := fun h => hi₀₁ (σ.symm.injective h)
        have h02 : σ.symm i₀ ≠ σ.symm i₂ := fun h => hi₀₂ (σ.symm.injective h)
        have h12 : σ.symm i₁ ≠ σ.symm i₂ := fun h => hi₁₂ (σ.symm.injective h)
        rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
          Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
      have hc2 : ({i₀, i₁} : Finset (Fin k)).card ≤ 2 :=
        le_trans (Finset.card_insert_le _ _) (by simp)
      have hle := Finset.card_le_card hsub
      omega
    obtain ⟨m, hm, hm0, hm1⟩ := hex
    have hpat0 : pat m = 0 := by
      have h2 := ( pat m ).2
      have hval : (pat m).1 = 0 ∨ (pat m).1 = 1 := by omega
      rcases hval with h0 | h1
      · exact Fin.ext h0
      · rcases hpat m (Fin.ext h1) with rfl | rfl
        · exact absurd rfl hm0
        · exact absurd rfl hm1
    have hlt3 : (σ m).1 < 3 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl <;> simp [i₀, i₁, i₂]
    have hz :
        (∏ i : Fin k, u.coord (s i) (w3 (σ i) (pat i))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ m) (by
        rw [hpat0]; dsimp only [w3]; rw [ite_eq_left hlt3, Pi.single_eq_of_ne hp01, map_zero])
    rw [hz, smul_zero]
  have hμ_zero : μ = 0 := by
    have hquad0 :
        (∑ p : Fin 1, ∑ q : Fin 1,
          starRingEnd ℂ ((fun _ : Fin 1 => (1 : ℂ)) p) * (fun _ : Fin 1 => (1 : ℂ)) q *
            iterPairContraction k ((fun _ : Fin 1 => w3) p) ((fun _ : Fin 1 => w3) q)
              ((torusDeRhamEquiv (powerLattice L 2) (2 * k)).symm
                (higherCodimSemiWitness L R k))).re = 0 := by
      rw [higherCodimSemiWitness_quadForm L R hk2 hB u hu 1 (fun _ => 1) (fun _ => w3)]
      have htk (pat : Fin k → Fin 2) (s : Fin k → Fin g) :
          totalKVec u 1 (fun _ => 1) (fun _ => w3) pat s = kVecCoord u w3 pat s := by
        unfold totalKVec; rw [Fin.sum_univ_one, one_mul]
      have hall0 (s : Fin k → Fin g) : kVecCoord u w3 (patAllZero k) s = 0 :=
        hw3_vanish (patAllZero k) (fun i hi => by simp [patAllZero] at hi) s
      have htwo1 (s : Fin k → Fin g) : kVecCoord u w3 (patTwoLeadOne k) s = 0 :=
        hw3_vanish (patTwoLeadOne k) (fun i hi => by
          unfold patTwoLeadOne at hi
          split_ifs at hi with h
          · rcases h with h0 | h1
            · exact Or.inl (Fin.ext h0)
            · exact Or.inr (Fin.ext h1)
          · exact absurd hi hp01) s
      have hsingle (s : Fin k → Fin g) :
          (∑ idx : Fin k, kVecCoord u w3 (patSingleOne k idx) s) = 0 := by
        by_cases hinj : Function.Injective s
        · refine Finset.sum_eq_zero fun idx _ => ?_
          unfold kVecCoord
          refine Finset.sum_eq_zero fun σ _ => ?_
          have hex : ∃ m ∈ ({σ.symm i₀, σ.symm i₁} : Finset (Fin k)), m ≠ idx := by
            by_cases h0 : σ.symm i₀ = idx
            · refine ⟨σ.symm i₁, by simp, fun h1 => ?_⟩
              exact hi₀₁ (σ.symm.injective (h0.trans h1.symm))
            · exact ⟨σ.symm i₀, by simp, h0⟩
          obtain ⟨m, hm, hmidx⟩ := hex
          have hlt3 : (σ m).1 < 3 := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl <;> simp [i₀, i₁]
          have hz :
              (∏ i : Fin k, u.coord (s i) (w3 (σ i) (patSingleOne k idx i))) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ m) (by
              have hp0 : patSingleOne k idx m = 0 := ite_eq_right hmidx
              rw [hp0]; dsimp only [w3]; rw [ite_eq_left hlt3, Pi.single_eq_of_ne hp01, map_zero])
          rw [hz, smul_zero]
        · exact sum_singleOne_eq_zero_of_not_injective u w3 hinj
      simp_rw [htk, hall0, htwo1, hsingle]
      simp
    have hdet0 := hzero_det (fun _ : Fin 1 => (1 : ℂ)) (fun _ : Fin 1 => w3) hquad0 r₀ hcr₀
    rw [Fin.sum_univ_one, one_mul] at hdet0
    let M3 : Matrix (Fin k) (Fin k) ℂ := fun i j => ℓ r₀ i (w3 j)
    have hM3 : M3 = U * Matrix.diagonal (fun j : Fin k => if j.1 < 3 then μ else 1) := by
      ext i j
      rw [Matrix.mul_diagonal]
      by_cases hj : j.1 < 3
      · simp only [M3, w3, hj, ↓reduceIte]
        change W i j = U i j * μ
        rw [hW_smul i j]; ring
      · simp [M3, w3, hj, U]
    change M3.det = 0 at hdet0
    rw [hM3, Matrix.det_mul, Matrix.det_diagonal] at hdet0
    have hprod0 := (mul_eq_zero.mp hdet0).resolve_left hUdet
    by_contra hμ_ne
    have hprod_ne : (∏ j : Fin k, (if j.1 < 3 then μ else (1 : ℂ))) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j _
      split_ifs
      · exact hμ_ne
      · exact one_ne_zero
    exact hprod_ne hprod0
  have hW_zero : ∀ i j : Fin k, ℓ r₀ i (Pi.single (1 : Fin 2) (u (emb j))) = 0 := by
    intro i j
    change W i j = 0
    rw [hW_smul i j, hμ_zero, zero_mul]
  -- 5. Contradiction on `e0 - ∑_{a < b} w_two a b`: `H_{α_k} = 0`, yet `det` evaluates to `U.det ≠ 0`.
  let PairIdx := {p : Fin k × Fin k // p.1 < p.2}
  let Idx := Option PairIdx
  let eqv : Idx ≃ Fin (Fintype.card Idx) := Fintype.equivFin Idx
  let w_two : Fin k → Fin k → Fin k → (Fin 2 → V) := fun a b j =>
    if j = a ∨ j = b then Pi.single (1 : Fin 2) (u (emb j)) else Pi.single (0 : Fin 2) (u (emb j))
  let γE : Fin (Fintype.card Idx) → ℂ := fun idx =>
    match eqv.symm idx with
    | none => 1
    | some _ => -1
  let wE : Fin (Fintype.card Idx) → Fin k → (Fin 2 → V) := fun idx =>
    match eqv.symm idx with
    | none => e0
    | some p => w_two p.1.1 p.1.2
  have hsum_idx (f : Idx → ℂ) :
      (∑ idx : Fin (Fintype.card Idx), f (eqv.symm idx)) =
        f none + ∑ p : PairIdx, f (some p) := by
    rw [Equiv.sum_comp eqv.symm f, Fintype.sum_option]
  have hquadE :
      (∑ p : Fin (Fintype.card Idx), ∑ q : Fin (Fintype.card Idx),
        starRingEnd ℂ (γE p) * γE q *
          iterPairContraction k (wE p) (wE q)
            ((torusDeRhamEquiv (powerLattice L 2) (2 * k)).symm
              (higherCodimSemiWitness L R k))).re = 0 := by
    rw [higherCodimSemiWitness_quadForm L R hk2 hB u hu (Fintype.card Idx) γE wE]
    have hsingleE (a : Fin k) (s : Fin k → Fin g) :
        totalKVec u (Fintype.card Idx) γE wE (patSingleOne k a) s = 0 := by
      unfold totalKVec
      let f1 : Idx → ℂ := fun x =>
        match x with
        | none => kVecCoord u e0 (patSingleOne k a) s
        | some p => -kVecCoord u (w_two p.1.1 p.1.2) (patSingleOne k a) s
      have hrew :
          (∑ r : Fin (Fintype.card Idx), γE r * kVecCoord u (wE r) (patSingleOne k a) s) =
          ∑ r : Fin (Fintype.card Idx), f1 (eqv.symm r) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        dsimp [γE, wE, f1]; cases eqv.symm r <;> simp
      rw [hrew, hsum_idx f1]
      dsimp only [f1]
      have h0 : kVecCoord u e0 (patSingleOne k a) s = 0 := by
        unfold kVecCoord
        refine Finset.sum_eq_zero fun σ _ => ?_
        have hz :
            (∏ i : Fin k, u.coord (s i) (e0 (σ i) (patSingleOne k a i))) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ a) (by
            have hp1 : patSingleOne k a a = 1 := ite_eq_left rfl
            rw [hp1]; dsimp only [e0]; rw [Pi.single_eq_of_ne hp10, map_zero])
        rw [hz, smul_zero]
      have hp (p : PairIdx) :
          -kVecCoord u (w_two p.1.1 p.1.2) (patSingleOne k a) s = 0 := by
        rw [neg_eq_zero]
        unfold kVecCoord
        refine Finset.sum_eq_zero fun σ _ => ?_
        have hne : p.1.1 ≠ p.1.2 := ne_of_lt p.2
        have hex : ∃ m : Fin k, (σ m = p.1.1 ∨ σ m = p.1.2) ∧ m ≠ a := by
          by_cases h1 : σ.symm p.1.1 = a
          · refine ⟨σ.symm p.1.2, Or.inr (σ.apply_symm_apply _), fun h2 => ?_⟩
            exact hne (σ.symm.injective (h1.trans h2.symm))
          · exact ⟨σ.symm p.1.1, Or.inl (σ.apply_symm_apply _), h1⟩
        obtain ⟨m, hm, hma⟩ := hex
        have hz :
            (∏ i : Fin k, u.coord (s i) (w_two p.1.1 p.1.2 (σ i) (patSingleOne k a i))) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ m) (by
            have hp0 : patSingleOne k a m = 0 := ite_eq_right hma
            rw [hp0]; dsimp only [w_two]; rw [ite_eq_left hm, Pi.single_eq_of_ne hp01, map_zero])
        rw [hz, smul_zero]
      rw [h0, zero_add]
      exact Finset.sum_eq_zero fun p _ => hp p
    have hevenE (s : Fin k → Fin g) :
        totalKVec u (Fintype.card Idx) γE wE (patAllZero k) s +
          totalKVec u (Fintype.card Idx) γE wE (patTwoLeadOne k) s = 0 := by
      have hall0 :
          totalKVec u (Fintype.card Idx) γE wE (patAllZero k) s =
            kVecCoord u e0 (patAllZero k) s := by
        unfold totalKVec
        let f0 : Idx → ℂ := fun x =>
          match x with
          | none => kVecCoord u e0 (patAllZero k) s
          | some p => -kVecCoord u (w_two p.1.1 p.1.2) (patAllZero k) s
        have hrew :
            (∑ r : Fin (Fintype.card Idx), γE r * kVecCoord u (wE r) (patAllZero k) s) =
            ∑ r : Fin (Fintype.card Idx), f0 (eqv.symm r) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          dsimp [γE, wE, f0]; cases eqv.symm r <;> simp
        rw [hrew, hsum_idx f0]
        dsimp only [f0]
        have hp0 : ∀ p : PairIdx, -kVecCoord u (w_two p.1.1 p.1.2) (patAllZero k) s = 0 := by
          intro p
          rw [neg_eq_zero]
          unfold kVecCoord
          refine Finset.sum_eq_zero fun σ _ => ?_
          have hz :
              (∏ i : Fin k, u.coord (s i) (w_two p.1.1 p.1.2 (σ i) (patAllZero k i))) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ (σ.symm p.1.1)) (by
              dsimp only [w_two, patAllZero]
              rw [σ.apply_symm_apply, ite_eq_left (Or.inl rfl), Pi.single_eq_of_ne hp01, map_zero])
          rw [hz, smul_zero]
        rw [Finset.sum_eq_zero fun p _ => hp0 p, add_zero]
      have htwo1 :
          totalKVec u (Fintype.card Idx) γE wE (patTwoLeadOne k) s =
            -kVecCoord u e0 (patAllZero k) s := by
        unfold totalKVec
        let f2 : Idx → ℂ := fun x =>
          match x with
          | none => kVecCoord u e0 (patTwoLeadOne k) s
          | some p => -kVecCoord u (w_two p.1.1 p.1.2) (patTwoLeadOne k) s
        have hrew :
            (∑ r : Fin (Fintype.card Idx), γE r * kVecCoord u (wE r) (patTwoLeadOne k) s) =
            ∑ r : Fin (Fintype.card Idx), f2 (eqv.symm r) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          dsimp [γE, wE, f2]; cases eqv.symm r <;> simp
        rw [hrew, hsum_idx f2]
        dsimp only [f2]
        have he0_0 : kVecCoord u e0 (patTwoLeadOne k) s = 0 := by
          unfold kVecCoord
          refine Finset.sum_eq_zero fun σ _ => ?_
          have hz :
              (∏ i : Fin k, u.coord (s i) (e0 (σ i) (patTwoLeadOne k i))) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i₀) (by
              have hp1 : patTwoLeadOne k i₀ = 1 := by simp [patTwoLeadOne, i₀]
              rw [hp1]; dsimp only [e0]; rw [Pi.single_eq_of_ne hp10, map_zero])
          rw [hz, smul_zero]
        rw [he0_0, zero_add, Finset.sum_neg_distrib, neg_inj]
        unfold kVecCoord
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        have h01_ne : σ i₀ ≠ σ i₁ := fun h => hi₀₁ (σ.injective h)
        let p_min : Fin k := min (σ i₀) (σ i₁)
        let p_max : Fin k := max (σ i₀) (σ i₁)
        have hp_lt : p_min < p_max := by
          rcases lt_or_gt_of_ne h01_ne with hlt | hgt
          · simp [p_min, p_max, min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt), hlt]
          · simp [p_min, p_max, min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt), hgt]
        let pStar : PairIdx := ⟨(p_min, p_max), hp_lt⟩
        rw [Finset.sum_eq_single pStar]
        · congr 1
          refine Finset.prod_congr rfl fun i _ => ?_
          by_cases hi01 : i.1 = 0 ∨ i.1 = 1
          · have hmem : σ i = p_min ∨ σ i = p_max := by
              have hi_eq : i = i₀ ∨ i = i₁ := by
                rcases hi01 with h0 | h1
                · exact Or.inl (Fin.ext h0)
                · exact Or.inr (Fin.ext h1)
              rcases hi_eq with rfl | rfl
              · rcases le_total (σ i₀) (σ i₁) with hle | hle
                · exact Or.inl (min_eq_left hle).symm
                · exact Or.inr (max_eq_left hle).symm
              · rcases le_total (σ i₀) (σ i₁) with hle | hle
                · exact Or.inr (max_eq_right hle).symm
                · exact Or.inl (min_eq_right hle).symm
            have hp1 : patTwoLeadOne k i = 1 := ite_eq_left hi01
            rw [hp1]; dsimp only [pStar, w_two, e0, patAllZero]
            rw [ite_eq_left hmem, Pi.single_eq_same, Pi.single_eq_same]
          · have hnot : ¬(σ i = p_min ∨ σ i = p_max) := by
              rintro (h1 | h2)
              · rcases min_choice (σ i₀) (σ i₁) with hm | hm
                · exact hi01 (Or.inl (congrArg Fin.val (σ.injective (h1.trans hm))))
                · exact hi01 (Or.inr (congrArg Fin.val (σ.injective (h1.trans hm))))
              · rcases max_choice (σ i₀) (σ i₁) with hm | hm
                · exact hi01 (Or.inl (congrArg Fin.val (σ.injective (h2.trans hm))))
                · exact hi01 (Or.inr (congrArg Fin.val (σ.injective (h2.trans hm))))
            have hp0 : patTwoLeadOne k i = 0 := ite_eq_right hi01
            rw [hp0]; dsimp only [pStar, w_two, e0, patAllZero]
            rw [ite_eq_right hnot]
        · intro p _ hp_ne
          have hbad : ¬((σ i₀ = p.1.1 ∨ σ i₀ = p.1.2) ∧ (σ i₁ = p.1.1 ∨ σ i₁ = p.1.2)) := by
            rintro ⟨h0, h1⟩
            apply hp_ne
            apply Subtype.ext
            rcases h0 with h0a | h0b <;> rcases h1 with h1a | h1b
            · exact absurd (h0a.trans h1a.symm) h01_ne
            · have hlt : σ i₀ < σ i₁ := by rw [h0a, h1b]; exact p.2
              exact Prod.ext
                (h0a.symm.trans (min_eq_left (le_of_lt hlt)).symm)
                (h1b.symm.trans (max_eq_right (le_of_lt hlt)).symm)
            · have hgt : σ i₁ < σ i₀ := by rw [h1a, h0b]; exact p.2
              exact Prod.ext
                (h1a.symm.trans (min_eq_right (le_of_lt hgt)).symm)
                (h0b.symm.trans (max_eq_left (le_of_lt hgt)).symm)
            · exact absurd (h0b.trans h1b.symm) h01_ne
          have hz :
              (∏ i : Fin k, u.coord (s i) (w_two p.1.1 p.1.2 (σ i) (patTwoLeadOne k i))) = 0 := by
            by_cases h0 : σ i₀ = p.1.1 ∨ σ i₀ = p.1.2
            · have h1 : ¬(σ i₁ = p.1.1 ∨ σ i₁ = p.1.2) := fun h => hbad ⟨h0, h⟩
              exact Finset.prod_eq_zero (Finset.mem_univ i₁) (by
                have hp1 : patTwoLeadOne k i₁ = 1 := by simp [patTwoLeadOne, i₁]
                rw [hp1]; dsimp only [w_two]; rw [ite_eq_right h1, Pi.single_eq_of_ne hp10, map_zero])
            · exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by
                have hp1 : patTwoLeadOne k i₀ = 1 := by simp [patTwoLeadOne, i₀]
                rw [hp1]; dsimp only [w_two]; rw [ite_eq_right h0, Pi.single_eq_of_ne hp10, map_zero])
          rw [hz, smul_zero]
        · simp
      rw [hall0, htwo1, add_neg_cancel]
    simp_rw [hsingleE, hevenE]
    simp
  have hdetE := hzero_det γE wE hquadE r₀ hcr₀
  have hdet_eval :
      (∑ a : Fin (Fintype.card Idx), γE a *
        Matrix.det (fun i j : Fin k => ℓ r₀ i (wE a j))) = U.det := by
    let fd : Idx → ℂ := fun x =>
      match x with
      | none => U.det
      | some p => -Matrix.det (fun i j : Fin k => ℓ r₀ i (w_two p.1.1 p.1.2 j))
    have hrew :
        (∑ a : Fin (Fintype.card Idx), γE a *
          Matrix.det (fun i j : Fin k => ℓ r₀ i (wE a j))) =
        ∑ a : Fin (Fintype.card Idx), fd (eqv.symm a) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp [γE, wE, U, e0, fd]; cases eqv.symm a <;> simp
    rw [hrew, hsum_idx fd]
    dsimp only [fd]
    have hp0 : ∀ p : PairIdx,
        -Matrix.det (fun i j : Fin k => ℓ r₀ i (w_two p.1.1 p.1.2 j)) = 0 := by
      intro p
      rw [neg_eq_zero]
      refine Matrix.det_eq_zero_of_column_eq_zero p.1.1 fun i => ?_
      dsimp only [w_two]
      rw [ite_eq_left (Or.inl rfl), hW_zero]
    rw [Finset.sum_eq_zero fun p _ => hp0 p, add_zero]
  rw [hdet_eval] at hdetE
  exact hUdet hdetE

/-- **Second Strict Inclusion of Claim 1 (`3 ≤ k ≤ g`, `e ≥ 2`)**:
`StrongCanonicalCone L R e k ⊂ SemiCanonicalCone L R e k`. -/
theorem higherCodim_strongCanonical_ssubset_semiCanonical
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g e k : ℕ} (he : 2 ≤ e) (hk : 3 ≤ k) (hkg : k ≤ g)
    (hB : Nonempty (PrincipalMarking R (Fin g))) :
    StrongCanonicalCone L R e k ⊂ SemiCanonicalCone L R e k :=
  liftSemiNotStrong L R he k
    (higherCodimSemiWitness_mem_semiCanonical L R (by omega : 2 ≤ k) hB)
    (higherCodimSemiWitness_not_strongPositive L R hk hkg hB)

end HigherCodimSemiWitness

end

end TruthMines.Results.AbelianCyclePositivityCones
