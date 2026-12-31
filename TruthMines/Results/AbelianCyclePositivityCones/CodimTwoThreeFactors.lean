module

public import TruthMines.Results.AbelianCyclePositivityCones.Transport

/-!
# Codimension-Two Separation `Strong²_can(A^e) ⊂ Semi²_can(A^e)` for `e ≥ 3, g ≥ 2`

Resolution of the `k = 2, e ≥ 3` half of Max Rempel's Question 1.5 and Section 1 open paragraph
([`arXiv:1109.2483v2`, p. 3 & Remarque 4.12, pp. 28–29](https://arxiv.org/abs/1109.2483)):
For every dimension `g ≥ 2` (including abelian surfaces `g = 2`) and every power `e ≥ 3`, the
explicit rational canonical class
`α = (3/2) θ₀² + 9 θ₀ θ₁ + θ₀ θ₂ + (1/2) θ₁² + 3 θ₁ θ₂ + (9/2) θ₂² + 3 λ₀₁ λ₀₂ + (3/2) λ₁₂²`
on `A³` lies in `Semi²_can(A³) \ Strong²(A³)`, and lifts via `liftSemiNotStrong` to establish
`Sym² Psef¹_can(A^e) ⊆ Strong²_can(A^e) ⊂ Semi²_can(A^e)` for all `e ≥ 3, g ≥ 2`.
-/

@[expose] public section

namespace TruthMines.Results.AbelianCyclePositivityCones

open TruthMines.Core.AlgebraicGeometry.Hodge.PositiveCycleCones

open Complex Set
open scoped BigOperators Matrix
open TruthMines.Core.AlgebraicGeometry.Hodge
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodgeRiemann

noncomputable section

/-! ### 1. Explicit `k = 2` cup-product contraction formula -/

private theorem sum_perm_fin2 (P : Fin 2 → Fin 2 → ℂ) :
    (∑ σ : Equiv.Perm (Fin 2), (Equiv.Perm.sign σ : ℤ) • (P 0 (σ 0) * P 1 (σ 1))) =
      P 0 0 * P 1 1 - P 0 1 * P 1 0 := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of P
  have hdet :
      M.det = ∑ σ : Equiv.Perm (Fin 2), (Equiv.Perm.sign σ : ℤ) • (P 0 (σ 0) * P 1 (σ 1)) := by
    rw [← Matrix.det_transpose M, Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ => by
      rw [Fin.prod_univ_two]
      simp [M, zsmul_eq_mul]
  rw [← hdet, Matrix.det_fin_two]
  rfl

theorem iterPairContraction_cupTwo
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W]
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {δ₀ δ₁ : TorusDeRhamCohomology Λ 2}
    (h₀ : δ₀ ∈ elem11Span Λ) (h₁ : δ₁ ∈ elem11Span Λ) (x y : Fin 2 → W) :
    iterPairContraction 2 x y
      ((torusDeRhamEquiv Λ (2 * 2)).symm (torusIterCupProduct Λ 2 ![δ₀, δ₁])) =
      h11Form Λ δ₀ (x 0) (y 0) * h11Form Λ δ₁ (x 1) (y 1) -
        h11Form Λ δ₀ (x 0) (y 1) * h11Form Λ δ₁ (x 1) (y 0) -
        h11Form Λ δ₀ (x 1) (y 0) * h11Form Λ δ₁ (x 0) (y 1) +
        h11Form Λ δ₀ (x 1) (y 1) * h11Form Λ δ₁ (x 0) (y 0) := by
  rw [iterPairContraction_iterCup_of_elem11Span Λ 2 ![δ₀, δ₁]
    (fun j => by fin_cases j <;> assumption) x y]
  have hinner (σ : Equiv.Perm (Fin 2)) :
      (∑ τ : Equiv.Perm (Fin 2),
        (Equiv.Perm.sign σ : ℤ) • (Equiv.Perm.sign τ : ℤ) •
          ∏ i : Fin 2, h11Form Λ (![δ₀, δ₁] i) (x (σ i)) (y (τ i))) =
      (Equiv.Perm.sign σ : ℤ) •
        (h11Form Λ δ₀ (x (σ 0)) (y 0) * h11Form Λ δ₁ (x (σ 1)) (y 1)) -
      (Equiv.Perm.sign σ : ℤ) •
        (h11Form Λ δ₀ (x (σ 0)) (y 1) * h11Form Λ δ₁ (x (σ 1)) (y 0)) := by
    rw [← Finset.smul_sum]
    let P : Fin 2 → Fin 2 → ℂ := fun i j =>
      if i = 0 then h11Form Λ δ₀ (x (σ 0)) (y j) else h11Form Λ δ₁ (x (σ 1)) (y j)
    have hτ :
        (∑ τ : Equiv.Perm (Fin 2),
          (Equiv.Perm.sign τ : ℤ) • ∏ i : Fin 2, h11Form Λ (![δ₀, δ₁] i) (x (σ i)) (y (τ i))) =
        ∑ τ : Equiv.Perm (Fin 2), (Equiv.Perm.sign τ : ℤ) • (P 0 (τ 0) * P 1 (τ 1)) := by
      refine Finset.sum_congr rfl fun τ _ => by rw [Fin.prod_univ_two]; rfl
    rw [hτ, sum_perm_fin2 P, smul_sub]
    rfl
  simp_rw [hinner]
  rw [Finset.sum_sub_distrib]
  let Q₁ : Fin 2 → Fin 2 → ℂ := fun i j =>
    if i = 0 then h11Form Λ δ₀ (x j) (y 0) else h11Form Λ δ₁ (x j) (y 1)
  let Q₂ : Fin 2 → Fin 2 → ℂ := fun i j =>
    if i = 0 then h11Form Λ δ₀ (x j) (y 1) else h11Form Λ δ₁ (x j) (y 0)
  have hQ₁ :
      (∑ σ : Equiv.Perm (Fin 2),
        (Equiv.Perm.sign σ : ℤ) • (h11Form Λ δ₀ (x (σ 0)) (y 0) * h11Form Λ δ₁ (x (σ 1)) (y 1))) =
      Q₁ 0 0 * Q₁ 1 1 - Q₁ 0 1 * Q₁ 1 0 := sum_perm_fin2 Q₁
  have hQ₂ :
      (∑ σ : Equiv.Perm (Fin 2),
        (Equiv.Perm.sign σ : ℤ) • (h11Form Λ δ₀ (x (σ 0)) (y 1) * h11Form Λ δ₁ (x (σ 1)) (y 0))) =
      Q₂ 0 0 * Q₂ 1 1 - Q₂ 0 1 * Q₂ 1 0 := sum_perm_fin2 Q₂
  rw [hQ₁, hQ₂]
  dsimp [Q₁, Q₂]
  ring

/-! ### 2. Explicit Choi-type canonical codimension-`2` witness on `A³` -/

section CodimTwoWitness

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]

/-- Explicit rational Choi-type canonical codimension-`2` class on `A³`:
`α = (3/2) θ₀² + 9 θ₀ θ₁ + θ₀ θ₂ + (1/2) θ₁² + 3 θ₁ θ₂ + (9/2) θ₂² + 3 λ₀₁ λ₀₂ + (3/2) λ₁₂²`. -/
def codimTwoThreeWitness
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L) :
    TorusDeRhamCohomology (powerLattice L 3) (2 * 2) :=
  let θ := factorThetaClass L R 3
  let lam := poincareCrossClass L R 3
  let cup2 := fun a b => torusIterCupProduct (powerLattice L 3) 2 ![a, b]
  ((3 / 2 : ℝ) : ℂ) • cup2 (θ 0) (θ 0) +
  ((9 : ℝ) : ℂ) • cup2 (θ 0) (θ 1) +
  ((1 : ℝ) : ℂ) • cup2 (θ 0) (θ 2) +
  ((1 / 2 : ℝ) : ℂ) • cup2 (θ 1) (θ 1) +
  ((3 : ℝ) : ℂ) • cup2 (θ 1) (θ 2) +
  ((9 / 2 : ℝ) : ℂ) • cup2 (θ 2) (θ 2) +
  ((3 : ℝ) : ℂ) • cup2 (lam 0 1) (lam 0 2) +
  ((3 / 2 : ℝ) : ℂ) • cup2 (lam 1 2) (lam 1 2)

theorem codimTwoThreeWitness_mem_canonicalCycleSpace
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L) :
    codimTwoThreeWitness L R ∈ CanonicalCycleSpace L R 3 2 := by
  have hθ (r : Fin 3) : factorThetaClass L R 3 r ∈ CanonicalDivisorSpace L R 3 :=
    factorThetaClass_mem_canonicalDivisorSpace L R 3 r
  have hlam01 : poincareCrossClass L R 3 0 1 ∈ CanonicalDivisorSpace L R 3 :=
    poincareCrossClass_mem_canonicalDivisorSpace L R 3 (by decide)
  have hlam02 : poincareCrossClass L R 3 0 2 ∈ CanonicalDivisorSpace L R 3 :=
    poincareCrossClass_mem_canonicalDivisorSpace L R 3 (by decide)
  have hlam12 : poincareCrossClass L R 3 1 2 ∈ CanonicalDivisorSpace L R 3 :=
    poincareCrossClass_mem_canonicalDivisorSpace L R 3 (by decide)
  have hcup (a b : TorusDeRhamCohomology (powerLattice L 3) 2)
      (ha : a ∈ CanonicalDivisorSpace L R 3) (hb : b ∈ CanonicalDivisorSpace L R 3) :
      torusIterCupProduct (powerLattice L 3) 2 ![a, b] ∈ CanonicalCycleSpace L R 3 2 :=
    torusIterCupProduct_mem_canonicalCycleSpace L R 3 2 ![a, b] fun j => by
      fin_cases j <;> assumption
  unfold codimTwoThreeWitness
  dsimp only
  refine canonicalCycleSpace_add L R 3 2 ?_
    (canonicalCycleSpace_real_smul L R 3 2 _ (hcup _ _ hlam12 hlam12))
  refine canonicalCycleSpace_add L R 3 2 ?_
    (canonicalCycleSpace_real_smul L R 3 2 _ (hcup _ _ hlam01 hlam02))
  refine canonicalCycleSpace_add L R 3 2 ?_
    (canonicalCycleSpace_real_smul L R 3 2 _ (hcup _ _ (hθ 2) (hθ 2)))
  refine canonicalCycleSpace_add L R 3 2 ?_
    (canonicalCycleSpace_real_smul L R 3 2 _ (hcup _ _ (hθ 1) (hθ 2)))
  refine canonicalCycleSpace_add L R 3 2 ?_
    (canonicalCycleSpace_real_smul L R 3 2 _ (hcup _ _ (hθ 1) (hθ 1)))
  refine canonicalCycleSpace_add L R 3 2 ?_
    (canonicalCycleSpace_real_smul L R 3 2 _ (hcup _ _ (hθ 0) (hθ 2)))
  exact canonicalCycleSpace_add L R 3 2
    (canonicalCycleSpace_real_smul L R 3 2 _ (hcup _ _ (hθ 0) (hθ 0)))
    (canonicalCycleSpace_real_smul L R 3 2 _ (hcup _ _ (hθ 0) (hθ 1)))

/-- Coordinate bivector component `(x₀)_{p, s} (x₁)_{q, t} - (x₁)_{p, s} (x₀)_{q, t}` of a pair
`x : Fin 2 → (Fin 3 → V)` with respect to `u : Basis (Fin g) ℂ V`. -/
def bivCoord {g : ℕ} (u : Module.Basis (Fin g) ℂ V) (x : Fin 2 → (Fin 3 → V))
    (s t : Fin g) (p q : Fin 3) : ℂ :=
  u.coord s (x 0 p) * u.coord t (x 1 q) - u.coord s (x 1 p) * u.coord t (x 0 q)

omit [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] in
theorem bivCoord_swap {g : ℕ} (u : Module.Basis (Fin g) ℂ V) (x : Fin 2 → (Fin 3 → V))
    (s t : Fin g) (p q : Fin 3) :
    bivCoord u x t s q p = -bivCoord u x s t p q := by
  dsimp [bivCoord]; ring

omit [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] in
private theorem factorHerm_det2_eq_sum_bivCoord
    {g : ℕ} (u : Module.Basis (Fin g) ℂ V) (x y : Fin 2 → (Fin 3 → V))
    (p₁ q₁ p₂ q₂ : Fin 3) :
    factorHerm u (x 0 p₁) (y 0 q₁) * factorHerm u (x 1 p₂) (y 1 q₂) -
      factorHerm u (x 0 p₁) (y 1 q₁) * factorHerm u (x 1 p₂) (y 0 q₂) -
      factorHerm u (x 1 p₁) (y 0 q₁) * factorHerm u (x 0 p₂) (y 1 q₂) +
      factorHerm u (x 1 p₁) (y 1 q₁) * factorHerm u (x 0 p₂) (y 0 q₂) =
      ∑ s : Fin g, ∑ t : Fin g,
        starRingEnd ℂ (bivCoord u x s t p₁ p₂) * bivCoord u y s t q₁ q₂ := by
  have hmul (a₁ b₁ a₂ b₂ : V) :
      factorHerm u a₁ b₁ * factorHerm u a₂ b₂ =
        ∑ s : Fin g, ∑ t : Fin g,
          (starRingEnd ℂ (u.coord s a₁) * u.coord s b₁) *
            (starRingEnd ℂ (u.coord t a₂) * u.coord t b₂) := by
    unfold factorHerm
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => Finset.mul_sum _ _ _
  rw [hmul, hmul, hmul, hmul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [bivCoord, map_sub, map_mul]
  ring

/-- Sesquilinear `9 × 9` kernel representing `codimTwoThreeWitness` on each `(s, t)` sector. -/
def rawKernel (X Y : Fin 3 → Fin 3 → ℂ) : ℂ :=
  (3 / 2 : ℂ) * (starRingEnd ℂ (X 0 0) * Y 0 0) +
  (9 : ℂ) * (starRingEnd ℂ (X 0 1) * Y 0 1) +
  (1 : ℂ) * (starRingEnd ℂ (X 0 2) * Y 0 2) +
  (1 / 2 : ℂ) * (starRingEnd ℂ (X 1 1) * Y 1 1) +
  (3 : ℂ) * (starRingEnd ℂ (X 1 2) * Y 1 2) +
  (9 / 2 : ℂ) * (starRingEnd ℂ (X 2 2) * Y 2 2) +
  (3 : ℂ) * (starRingEnd ℂ (X 0 0) * Y 1 2 + starRingEnd ℂ (X 0 2) * Y 1 0 +
    starRingEnd ℂ (X 1 0) * Y 0 2 + starRingEnd ℂ (X 1 2) * Y 0 0) +
  (3 / 2 : ℂ) * (starRingEnd ℂ (X 1 1) * Y 2 2 + starRingEnd ℂ (X 1 2) * Y 2 1 +
    starRingEnd ℂ (X 2 1) * Y 1 2 + starRingEnd ℂ (X 2 2) * Y 1 1)

private theorem rawKernel_symmetrized (X : Fin 3 → Fin 3 → ℂ) :
    rawKernel X X + rawKernel (fun p q => -X q p) (fun p q => -X q p) =
      3 * (starRingEnd ℂ (X 0 0 + X 1 2 + X 2 1) * (X 0 0 + X 1 2 + X 2 1)) +
      starRingEnd ℂ (X 1 1 + 3 * X 2 2) * (X 1 1 + 3 * X 2 2) +
      starRingEnd ℂ (3 * X 0 1 + X 2 0) * (3 * X 0 1 + X 2 0) +
      starRingEnd ℂ (3 * X 1 0 + X 0 2) * (3 * X 1 0 + X 0 2) := by
  dsimp [rawKernel]
  simp only [map_add, map_neg, map_mul, map_ofNat]
  ring

private theorem cupTwo_theta_theta_contraction
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g : ℕ} (hB : Nonempty (PrincipalMarking R (Fin g)))
    (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u)
    (p q : Fin 3) (x y : Fin 2 → (Fin 3 → V)) :
    iterPairContraction 2 x y
      ((torusDeRhamEquiv (powerLattice L 3) (2 * 2)).symm
        (torusIterCupProduct (powerLattice L 3) 2
          ![factorThetaClass L R 3 p, factorThetaClass L R 3 q])) =
      ∑ s : Fin g, ∑ t : Fin g,
        starRingEnd ℂ (bivCoord u x s t p q) * bivCoord u y s t p q := by
  have hp := canonicalDivisor_mem_elem11Span L R hB
    (factorThetaClass_mem_canonicalDivisorSpace L R 3 p)
  have hq := canonicalDivisor_mem_elem11Span L R hB
    (factorThetaClass_mem_canonicalDivisorSpace L R 3 q)
  rw [iterPairContraction_cupTwo (powerLattice L 3) hp hq x y]
  simp only [h11Form_factorTheta L R u hu]
  exact factorHerm_det2_eq_sum_bivCoord u x y p p q q

private theorem cupTwo_cross_cross_contraction
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g : ℕ} (hB : Nonempty (PrincipalMarking R (Fin g)))
    (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u)
    {p₁ q₁ p₂ q₂ : Fin 3} (h₁ : p₁ ≠ q₁) (h₂ : p₂ ≠ q₂)
    (x y : Fin 2 → (Fin 3 → V)) :
    iterPairContraction 2 x y
      ((torusDeRhamEquiv (powerLattice L 3) (2 * 2)).symm
        (torusIterCupProduct (powerLattice L 3) 2
          ![poincareCrossClass L R 3 p₁ q₁, poincareCrossClass L R 3 p₂ q₂])) =
      ∑ s : Fin g, ∑ t : Fin g,
        (starRingEnd ℂ (bivCoord u x s t p₁ p₂) * bivCoord u y s t q₁ q₂ +
          starRingEnd ℂ (bivCoord u x s t p₁ q₂) * bivCoord u y s t q₁ p₂ +
          starRingEnd ℂ (bivCoord u x s t q₁ p₂) * bivCoord u y s t p₁ q₂ +
          starRingEnd ℂ (bivCoord u x s t q₁ q₂) * bivCoord u y s t p₁ p₂) := by
  have hc₁ := canonicalDivisor_mem_elem11Span L R hB
    (poincareCrossClass_mem_canonicalDivisorSpace L R 3 h₁)
  have hc₂ := canonicalDivisor_mem_elem11Span L R hB
    (poincareCrossClass_mem_canonicalDivisorSpace L R 3 h₂)
  rw [iterPairContraction_cupTwo (powerLattice L 3) hc₁ hc₂ x y]
  simp only [h11Form_poincareCross L R u hu]
  have hsplit :
      (factorHerm u (x 0 p₁) (y 0 q₁) + factorHerm u (x 0 q₁) (y 0 p₁)) *
        (factorHerm u (x 1 p₂) (y 1 q₂) + factorHerm u (x 1 q₂) (y 1 p₂)) -
      (factorHerm u (x 0 p₁) (y 1 q₁) + factorHerm u (x 0 q₁) (y 1 p₁)) *
        (factorHerm u (x 1 p₂) (y 0 q₂) + factorHerm u (x 1 q₂) (y 0 p₂)) -
      (factorHerm u (x 1 p₁) (y 0 q₁) + factorHerm u (x 1 q₁) (y 0 p₁)) *
        (factorHerm u (x 0 p₂) (y 1 q₂) + factorHerm u (x 0 q₂) (y 1 p₂)) +
      (factorHerm u (x 1 p₁) (y 1 q₁) + factorHerm u (x 1 q₁) (y 1 p₁)) *
        (factorHerm u (x 0 p₂) (y 0 q₂) + factorHerm u (x 0 q₂) (y 0 p₂)) =
      (factorHerm u (x 0 p₁) (y 0 q₁) * factorHerm u (x 1 p₂) (y 1 q₂) -
        factorHerm u (x 0 p₁) (y 1 q₁) * factorHerm u (x 1 p₂) (y 0 q₂) -
        factorHerm u (x 1 p₁) (y 0 q₁) * factorHerm u (x 0 p₂) (y 1 q₂) +
        factorHerm u (x 1 p₁) (y 1 q₁) * factorHerm u (x 0 p₂) (y 0 q₂)) +
      (factorHerm u (x 0 p₁) (y 0 q₁) * factorHerm u (x 1 q₂) (y 1 p₂) -
        factorHerm u (x 0 p₁) (y 1 q₁) * factorHerm u (x 1 q₂) (y 0 p₂) -
        factorHerm u (x 1 p₁) (y 0 q₁) * factorHerm u (x 0 q₂) (y 1 p₂) +
        factorHerm u (x 1 p₁) (y 1 q₁) * factorHerm u (x 0 q₂) (y 0 p₂)) +
      (factorHerm u (x 0 q₁) (y 0 p₁) * factorHerm u (x 1 p₂) (y 1 q₂) -
        factorHerm u (x 0 q₁) (y 1 p₁) * factorHerm u (x 1 p₂) (y 0 q₂) -
        factorHerm u (x 1 q₁) (y 0 p₁) * factorHerm u (x 0 p₂) (y 1 q₂) +
        factorHerm u (x 1 q₁) (y 1 p₁) * factorHerm u (x 0 p₂) (y 0 q₂)) +
      (factorHerm u (x 0 q₁) (y 0 p₁) * factorHerm u (x 1 q₂) (y 1 p₂) -
        factorHerm u (x 0 q₁) (y 1 p₁) * factorHerm u (x 1 q₂) (y 0 p₂) -
        factorHerm u (x 1 q₁) (y 0 p₁) * factorHerm u (x 0 q₂) (y 1 p₂) +
        factorHerm u (x 1 q₁) (y 1 p₁) * factorHerm u (x 0 q₂) (y 0 p₂)) := by ring
  rw [hsplit, factorHerm_det2_eq_sum_bivCoord, factorHerm_det2_eq_sum_bivCoord,
    factorHerm_det2_eq_sum_bivCoord, factorHerm_det2_eq_sum_bivCoord,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]

theorem codimTwoThreeWitness_contraction
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g : ℕ} (hB : Nonempty (PrincipalMarking R (Fin g)))
    (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u)
    (x y : Fin 2 → (Fin 3 → V)) :
    iterPairContraction 2 x y
      ((torusDeRhamEquiv (powerLattice L 3) (2 * 2)).symm (codimTwoThreeWitness L R)) =
      ∑ s : Fin g, ∑ t : Fin g, rawKernel (bivCoord u x s t) (bivCoord u y s t) := by
  unfold codimTwoThreeWitness
  dsimp only
  simp only [map_add, LinearEquiv.map_smul, iterPairContraction_add, iterPairContraction_csmul,
    cupTwo_theta_theta_contraction L R hB u hu,
    cupTwo_cross_cross_contraction L R hB u hu (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2),
    cupTwo_cross_cross_contraction L R hB u hu (by decide : (1 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2),
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  dsimp [rawKernel]
  push_cast
  ring

/-- Weighted bivector coordinate tensor `B_{s, t}(p, q)` of a formal linear combination
`∑ r, c r • (x r 0 ∧ x r 1) ∈ Λ²(V³)`. -/
def totalBiv {g : ℕ} (u : Module.Basis (Fin g) ℂ V)
    (m : ℕ) (c : Fin m → ℂ) (x : Fin m → Fin 2 → (Fin 3 → V))
    (s t : Fin g) (p q : Fin 3) : ℂ :=
  ∑ r : Fin m, c r * bivCoord u (x r) s t p q

omit [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] in
theorem totalBiv_swap {g : ℕ} (u : Module.Basis (Fin g) ℂ V)
    (m : ℕ) (c : Fin m → ℂ) (x : Fin m → Fin 2 → (Fin 3 → V))
    (s t : Fin g) (p q : Fin 3) :
    totalBiv u m c x t s q p = -totalBiv u m c x s t p q := by
  unfold totalBiv
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [bivCoord_swap]
  ring

private theorem conj_mul_self_re (z : ℂ) :
    (starRingEnd ℂ z * z).re = Complex.normSq z := by
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  ring

private theorem sum_sesqui_pair {m : ℕ} (c a b : Fin m → ℂ) (k : ℂ) :
    (∑ r₁ : Fin m, ∑ r₂ : Fin m,
      starRingEnd ℂ (c r₁) * c r₂ * (k * (starRingEnd ℂ (a r₁) * b r₂))) =
      k * (starRingEnd ℂ (∑ r : Fin m, c r * a r) * (∑ r : Fin m, c r * b r)) := by
  simp only [map_sum, map_mul]
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r₁ _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r₂ _ => by ring

/-- **Unified Sum-of-Four-Squares Formula for `H_α` on `Λ²(V³)`**:
On every `(s, t)` sector simultaneously (including both `s = t` and `s ≠ t`), `H_α` evaluates to
`(1 / 2) ∑_{s, t} (3 |B₀₀ + B₁₂ + B₂₁|² + |B₁₁ + 3 B₂₂|² + |3 B₀₁ + B₂₀|² + |3 B₁₀ + B₀₂|²)`. -/
theorem codimTwoThreeWitness_quadForm
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g : ℕ} (hB : Nonempty (PrincipalMarking R (Fin g)))
    (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u)
    (m : ℕ) (c : Fin m → ℂ) (x : Fin m → Fin 2 → (Fin 3 → V)) :
    (∑ r₁ : Fin m, ∑ r₂ : Fin m,
      starRingEnd ℂ (c r₁) * c r₂ *
        iterPairContraction 2 (x r₁) (x r₂)
          ((torusDeRhamEquiv (powerLattice L 3) (2 * 2)).symm (codimTwoThreeWitness L R))).re =
      (1 / 2 : ℝ) * ∑ s : Fin g, ∑ t : Fin g,
        (3 * Complex.normSq (totalBiv u m c x s t 0 0 + totalBiv u m c x s t 1 2 +
            totalBiv u m c x s t 2 1) +
          Complex.normSq (totalBiv u m c x s t 1 1 + 3 * totalBiv u m c x s t 2 2) +
          Complex.normSq (3 * totalBiv u m c x s t 0 1 + totalBiv u m c x s t 2 0) +
          Complex.normSq (3 * totalBiv u m c x s t 1 0 + totalBiv u m c x s t 0 2)) := by
  have hbilin :
      (∑ r₁ : Fin m, ∑ r₂ : Fin m,
        starRingEnd ℂ (c r₁) * c r₂ *
          iterPairContraction 2 (x r₁) (x r₂)
            ((torusDeRhamEquiv (powerLattice L 3) (2 * 2)).symm (codimTwoThreeWitness L R))) =
      ∑ s : Fin g, ∑ t : Fin g, rawKernel (totalBiv u m c x s t) (totalBiv u m c x s t) := by
    simp_rw [codimTwoThreeWitness_contraction L R hB u hu, Finset.mul_sum]
    trans ∑ r₁ : Fin m, ∑ s : Fin g, ∑ t : Fin g, ∑ r₂ : Fin m,
        starRingEnd ℂ (c r₁) * c r₂ * rawKernel (bivCoord u (x r₁) s t) (bivCoord u (x r₂) s t)
    · refine Finset.sum_congr rfl fun r₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      dsimp [rawKernel, totalBiv]
      simp only [mul_add, Finset.sum_add_distrib, sum_sesqui_pair]
  have hsym :
      (∑ s : Fin g, ∑ t : Fin g, rawKernel (totalBiv u m c x s t) (totalBiv u m c x s t)) =
      (1 / 2 : ℂ) * ∑ s : Fin g, ∑ t : Fin g,
        (rawKernel (totalBiv u m c x s t) (totalBiv u m c x s t) +
          rawKernel (totalBiv u m c x t s) (totalBiv u m c x t s)) := by
    have hcomm :
        (∑ s : Fin g, ∑ t : Fin g, rawKernel (totalBiv u m c x t s) (totalBiv u m c x t s)) =
        ∑ s : Fin g, ∑ t : Fin g, rawKernel (totalBiv u m c x s t) (totalBiv u m c x s t) :=
      Finset.sum_comm
    simp only [Finset.sum_add_distrib, hcomm]
    ring
  rw [hbilin, hsym]
  have hswap_eq (s t : Fin g) :
      totalBiv u m c x t s = fun p q => -totalBiv u m c x s t q p := by
    funext p q
    exact totalBiv_swap u m c x s t q p
  have hsum4 :
      ((1 / 2 : ℂ) * ∑ s : Fin g, ∑ t : Fin g,
        (rawKernel (totalBiv u m c x s t) (totalBiv u m c x s t) +
          rawKernel (totalBiv u m c x t s) (totalBiv u m c x t s))).re =
      (1 / 2 : ℝ) * ∑ s : Fin g, ∑ t : Fin g,
        (rawKernel (totalBiv u m c x s t) (totalBiv u m c x s t) +
          rawKernel (fun p q => -totalBiv u m c x s t q p)
            (fun p q => -totalBiv u m c x s t q p)).re := by
    have hre : ∀ z : ℂ, ((1 / 2 : ℂ) * z).re = (1 / 2 : ℝ) * z.re := fun z => by
      simp [Complex.mul_re]
    rw [hre, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hswap_eq s t]
  rw [hsum4]
  congr 1
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  rw [rawKernel_symmetrized (totalBiv u m c x s t)]
  simp only [Complex.add_re, conj_mul_self_re]
  have h3 : ∀ z : ℂ, (3 * (starRingEnd ℂ z * z)).re = 3 * Complex.normSq z := fun z => by
    have : (3 : ℂ) = ((3 : ℝ) : ℂ) := by norm_num
    rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      conj_mul_self_re]
  rw [h3]

theorem codimTwoThreeWitness_mem_semiCanonical
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g : ℕ} (hB : Nonempty (PrincipalMarking R (Fin g))) :
    codimTwoThreeWitness L R ∈ SemiCanonicalCone L R 3 2 := by
  obtain ⟨u, hu⟩ := exists_riemannOrthonormalBasis R hB
  refine ⟨⟨canonicalCycle_isRealHodgeType L R hB
      (codimTwoThreeWitness_mem_canonicalCycleSpace L R), fun m c x => ?_⟩,
    codimTwoThreeWitness_mem_canonicalCycleSpace L R⟩
  rw [codimTwoThreeWitness_quadForm L R hB u hu m c x]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun t _ => ?_)
  exact add_nonneg
    (add_nonneg
      (add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _))
      (Complex.normSq_nonneg _))
    (Complex.normSq_nonneg _)

/-! ### 3. Elementary `(F1)–(F2)` range/kernel obstruction excluding `Strong²(A³)` -/

/-- Pure `ℂ³` polynomial obstruction `(F1)–(F2)`: if `φ(t) = t₀ a₀ + t₁ a₁` and
`ψ(t) = t₀ b₀ + t₁ b₁` satisfy `φ(t) ∧ ψ(t) ∈ ℂ · (e₀ ∧ (3 e₁ - e₂))` for all `(t₀, t₁) ∈ ℂ²` and
their symmetric cross-tensor `S` satisfies `S ∈ R_S` (`S₀₀ = S₁₂`, `S₂₂ = 3 S₁₁`, `S₀₁ = 3 S₀₂`),
then `S₀₀ = 0`. -/
private theorem no_strong_summand_algebraic (a₀ a₁ b₀ b₁ : Fin 3 → ℂ)
    (hskew1 : ∀ t₀ t₁ : ℂ,
      (t₀ * a₀ 1 + t₁ * a₁ 1) * (t₀ * b₀ 2 + t₁ * b₁ 2) -
        (t₀ * a₀ 2 + t₁ * a₁ 2) * (t₀ * b₀ 1 + t₁ * b₁ 1) = 0)
    (hskew2 : ∀ t₀ t₁ : ℂ,
      ((t₀ * a₀ 0 + t₁ * a₁ 0) * (t₀ * b₀ 1 + t₁ * b₁ 1) -
        (t₀ * a₀ 1 + t₁ * a₁ 1) * (t₀ * b₀ 0 + t₁ * b₁ 0)) +
      3 * ((t₀ * a₀ 0 + t₁ * a₁ 0) * (t₀ * b₀ 2 + t₁ * b₁ 2) -
        (t₀ * a₀ 2 + t₁ * a₁ 2) * (t₀ * b₀ 0 + t₁ * b₁ 0)) = 0)
    (hsym1 : (a₀ 0 * b₁ 0 - a₁ 0 * b₀ 0) + (a₀ 0 * b₁ 0 - a₁ 0 * b₀ 0) =
      (a₀ 1 * b₁ 2 - a₁ 2 * b₀ 1) + (a₀ 2 * b₁ 1 - a₁ 1 * b₀ 2))
    (hsym2 : 3 * ((a₀ 1 * b₁ 1 - a₁ 1 * b₀ 1) + (a₀ 1 * b₁ 1 - a₁ 1 * b₀ 1)) =
      (a₀ 2 * b₁ 2 - a₁ 2 * b₀ 2) + (a₀ 2 * b₁ 2 - a₁ 2 * b₀ 2))
    (hsym3 : (a₀ 0 * b₁ 1 - a₁ 1 * b₀ 0) + (a₀ 1 * b₁ 0 - a₁ 0 * b₀ 1) =
      3 * ((a₀ 0 * b₁ 2 - a₁ 2 * b₀ 0) + (a₀ 2 * b₁ 0 - a₁ 0 * b₀ 2))) :
    a₀ 0 * b₁ 0 - a₁ 0 * b₀ 0 = 0 := by
  let φ : ℂ → ℂ → Fin 3 → ℂ := fun t₀ t₁ p => t₀ * a₀ p + t₁ * a₁ p
  let ψ : ℂ → ℂ → Fin 3 → ℂ := fun t₀ t₁ p => t₀ * b₀ p + t₁ * b₁ p
  let w02 : ℂ → ℂ → ℂ := fun t₀ t₁ => φ t₀ t₁ 0 * ψ t₀ t₁ 2 - φ t₀ t₁ 2 * ψ t₀ t₁ 0
  let dotN : (Fin 3 → ℂ) → ℂ := fun u => u 1 + 3 * u 2
  let S : Fin 3 → Fin 3 → ℂ := fun p q =>
    (a₀ p * b₁ q - a₁ q * b₀ p) + (a₀ q * b₁ p - a₁ p * b₀ q)
  have hdotφ (t₀ t₁ : ℂ) : dotN (φ t₀ t₁) * w02 t₀ t₁ = 0 := by
    have h1 := hskew1 t₀ t₁
    have h2 := hskew2 t₀ t₁
    have hid : dotN (φ t₀ t₁) * w02 t₀ t₁ =
        φ t₀ t₁ 2 * (((t₀ * a₀ 0 + t₁ * a₁ 0) * (t₀ * b₀ 1 + t₁ * b₁ 1) -
            (t₀ * a₀ 1 + t₁ * a₁ 1) * (t₀ * b₀ 0 + t₁ * b₁ 0)) +
          3 * ((t₀ * a₀ 0 + t₁ * a₁ 0) * (t₀ * b₀ 2 + t₁ * b₁ 2) -
            (t₀ * a₀ 2 + t₁ * a₁ 2) * (t₀ * b₀ 0 + t₁ * b₁ 0))) +
        φ t₀ t₁ 0 * ((t₀ * a₀ 1 + t₁ * a₁ 1) * (t₀ * b₀ 2 + t₁ * b₁ 2) -
          (t₀ * a₀ 2 + t₁ * a₁ 2) * (t₀ * b₀ 1 + t₁ * b₁ 1)) := by
      dsimp [dotN, w02, φ, ψ]; ring
    rw [hid, h1, h2, mul_zero, mul_zero, add_zero]
  have hdotψ (t₀ t₁ : ℂ) : dotN (ψ t₀ t₁) * w02 t₀ t₁ = 0 := by
    have h1 := hskew1 t₀ t₁
    have h2 := hskew2 t₀ t₁
    have hid : dotN (ψ t₀ t₁) * w02 t₀ t₁ =
        ψ t₀ t₁ 2 * (((t₀ * a₀ 0 + t₁ * a₁ 0) * (t₀ * b₀ 1 + t₁ * b₁ 1) -
            (t₀ * a₀ 1 + t₁ * a₁ 1) * (t₀ * b₀ 0 + t₁ * b₁ 0)) +
          3 * ((t₀ * a₀ 0 + t₁ * a₁ 0) * (t₀ * b₀ 2 + t₁ * b₁ 2) -
            (t₀ * a₀ 2 + t₁ * a₁ 2) * (t₀ * b₀ 0 + t₁ * b₁ 0))) +
        ψ t₀ t₁ 0 * ((t₀ * a₀ 1 + t₁ * a₁ 1) * (t₀ * b₀ 2 + t₁ * b₁ 2) -
          (t₀ * a₀ 2 + t₁ * a₁ 2) * (t₀ * b₀ 1 + t₁ * b₁ 1)) := by
      dsimp [dotN, w02, φ, ψ]; ring
    rw [hid, h1, h2, mul_zero, mul_zero, add_zero]
  by_cases hex : ∃ t₀ t₁ : ℂ, w02 t₀ t₁ ≠ 0
  · obtain ⟨t₀, t₁, hwne⟩ := hex
    have hφ0 : dotN (φ t₀ t₁) = 0 := (mul_eq_zero.mp (hdotφ t₀ t₁)).resolve_right hwne
    have hψ0 : dotN (ψ t₀ t₁) = 0 := (mul_eq_zero.mp (hdotψ t₀ t₁)).resolve_right hwne
    have hall_dot (s₀ s₁ : ℂ) : dotN (φ s₀ s₁) = 0 ∧ dotN (ψ s₀ s₁) = 0 := by
      let q : ℂ → ℂ := fun z => w02 (t₀ + z * s₀) (t₁ + z * s₁)
      have hlag : 3 * q 1 + q (-1) - q 2 = 3 * w02 t₀ t₁ := by
        dsimp [q, w02, φ, ψ]; ring
      have hnot3 : ¬ (q 1 = 0 ∧ q (-1) = 0 ∧ q 2 = 0) := by
        rintro ⟨hq1, hqm1, hq2⟩
        rw [hq1, hqm1, hq2] at hlag
        have h3ne : (3 : ℂ) ≠ 0 := by norm_num
        exact mul_ne_zero h3ne hwne (by simpa using hlag.symm)
      have hexz : ∃ z : ℂ, z ≠ 0 ∧ q z ≠ 0 := by
        by_cases h1 : q 1 ≠ 0
        · exact ⟨1, one_ne_zero, h1⟩
        · rw [not_ne_iff] at h1
          by_cases hm1 : q (-1) ≠ 0
          · exact ⟨-1, by norm_num, hm1⟩
          · rw [not_ne_iff] at hm1
            have h2 : q 2 ≠ 0 := fun h2 => hnot3 ⟨h1, hm1, h2⟩
            exact ⟨2, by norm_num, h2⟩
      obtain ⟨z, hzne, hqzne⟩ := hexz
      have hdφz : dotN (φ (t₀ + z * s₀) (t₁ + z * s₁)) = 0 :=
        (mul_eq_zero.mp (hdotφ (t₀ + z * s₀) (t₁ + z * s₁))).resolve_right hqzne
      have hdψz : dotN (ψ (t₀ + z * s₀) (t₁ + z * s₁)) = 0 :=
        (mul_eq_zero.mp (hdotψ (t₀ + z * s₀) (t₁ + z * s₁))).resolve_right hqzne
      have hlinφ : dotN (φ (t₀ + z * s₀) (t₁ + z * s₁)) =
          dotN (φ t₀ t₁) + z * dotN (φ s₀ s₁) := by dsimp [dotN, φ]; ring
      have hlinψ : dotN (ψ (t₀ + z * s₀) (t₁ + z * s₁)) =
          dotN (ψ t₀ t₁) + z * dotN (ψ s₀ s₁) := by dsimp [dotN, ψ]; ring
      rw [hlinφ, hφ0, zero_add] at hdφz
      rw [hlinψ, hψ0, zero_add] at hdψz
      exact ⟨(mul_eq_zero.mp hdφz).resolve_left hzne, (mul_eq_zero.mp hdψz).resolve_left hzne⟩
    have ha₀ : dotN a₀ = 0 := by simpa [dotN, φ] using (hall_dot 1 0).1
    have hb₀ : dotN b₀ = 0 := by simpa [dotN, ψ] using (hall_dot 1 0).2
    have ha₁ : dotN a₁ = 0 := by simpa [dotN, φ] using (hall_dot 0 1).1
    have hb₁ : dotN b₁ = 0 := by simpa [dotN, ψ] using (hall_dot 0 1).2
    have hSn1 : S 1 1 + 3 * S 1 2 = 0 := by
      have hid : S 1 1 + 3 * S 1 2 =
          a₀ 1 * dotN b₁ + b₁ 1 * dotN a₀ - a₁ 1 * dotN b₀ - b₀ 1 * dotN a₁ := by
        dsimp [S, dotN]; ring
      rw [hid, ha₀, hb₀, ha₁, hb₁]; ring
    have hSn2 : S 2 1 + 3 * S 2 2 = 0 := by
      have hid : S 2 1 + 3 * S 2 2 =
          a₀ 2 * dotN b₁ + b₁ 2 * dotN a₀ - a₁ 2 * dotN b₀ - b₀ 2 * dotN a₁ := by
        dsimp [S, dotN]; ring
      rw [hid, ha₀, hb₀, ha₁, hb₁]; ring
    have hS12 : S 0 0 = S 1 2 := hsym1
    have hS21 : S 2 1 = S 1 2 := by dsimp [S]; ring
    have hS22 : 3 * S 1 1 = S 2 2 := hsym2
    have h26 : (-26 : ℂ) * S 0 0 = 0 := by
      calc (-26 : ℂ) * S 0 0
          = (S 2 1 + 3 * S 2 2) - 9 * (S 1 1 + 3 * S 1 2) +
              27 * (S 1 2 - S 0 0) - (S 2 1 - S 0 0) - 3 * (S 2 2 - 3 * S 1 1) := by ring
        _ = 0 := by rw [hSn1, hSn2, hS21, ← hS12, ← hS22]; ring
    have hS00 : S 0 0 = 0 := (mul_eq_zero.mp h26).resolve_left (by norm_num)
    have hhalf : S 0 0 = 2 * (a₀ 0 * b₁ 0 - a₁ 0 * b₀ 0) := by dsimp [S]; ring
    rw [hhalf] at hS00
    exact (mul_eq_zero.mp hS00).resolve_left (by norm_num)
  · have hall0 (t₀ t₁ : ℂ) : w02 t₀ t₁ = 0 := by
      by_contra hne
      exact hex ⟨t₀, t₁, hne⟩
    have hw01 (t₀ t₁ : ℂ) : φ t₀ t₁ 0 * ψ t₀ t₁ 1 - φ t₀ t₁ 1 * ψ t₀ t₁ 0 = 0 := by
      have h2 := hskew2 t₀ t₁
      have h02 : w02 t₀ t₁ = 0 := hall0 t₀ t₁
      change (φ t₀ t₁ 0 * ψ t₀ t₁ 1 - φ t₀ t₁ 1 * ψ t₀ t₁ 0) + 3 * w02 t₀ t₁ = 0 at h2
      rw [h02, mul_zero, add_zero] at h2
      exact h2
    have he1_01 : a₀ 0 * b₀ 1 - a₀ 1 * b₀ 0 = 0 := by simpa [φ, ψ] using hw01 1 0
    have he2_01 : a₁ 0 * b₁ 1 - a₁ 1 * b₁ 0 = 0 := by simpa [φ, ψ] using hw01 0 1
    have he3_01 : a₀ 0 * b₁ 1 + a₁ 0 * b₀ 1 - a₀ 1 * b₁ 0 - a₁ 1 * b₀ 0 = 0 := by
      have h11 := hw01 1 1
      dsimp [φ, ψ] at h11
      simp only [one_mul] at h11
      calc a₀ 0 * b₁ 1 + a₁ 0 * b₀ 1 - a₀ 1 * b₁ 0 - a₁ 1 * b₀ 0
          = ((a₀ 0 + a₁ 0) * (b₀ 1 + b₁ 1) - (a₀ 1 + a₁ 1) * (b₀ 0 + b₁ 0)) -
              (a₀ 0 * b₀ 1 - a₀ 1 * b₀ 0) - (a₁ 0 * b₁ 1 - a₁ 1 * b₁ 0) := by ring
        _ = 0 := by rw [h11, he1_01, he2_01]; ring
    have he1_02 : a₀ 0 * b₀ 2 - a₀ 2 * b₀ 0 = 0 := by simpa [w02, φ, ψ] using hall0 1 0
    have he2_02 : a₁ 0 * b₁ 2 - a₁ 2 * b₁ 0 = 0 := by simpa [w02, φ, ψ] using hall0 0 1
    have he3_02 : a₀ 0 * b₁ 2 + a₁ 0 * b₀ 2 - a₀ 2 * b₁ 0 - a₁ 2 * b₀ 0 = 0 := by
      have h11 := hall0 1 1
      dsimp [w02, φ, ψ] at h11
      simp only [one_mul] at h11
      calc a₀ 0 * b₁ 2 + a₁ 0 * b₀ 2 - a₀ 2 * b₁ 0 - a₁ 2 * b₀ 0
          = ((a₀ 0 + a₁ 0) * (b₀ 2 + b₁ 2) - (a₀ 2 + a₁ 2) * (b₀ 0 + b₁ 0)) -
              (a₀ 0 * b₀ 2 - a₀ 2 * b₀ 0) - (a₁ 0 * b₁ 2 - a₁ 2 * b₁ 0) := by ring
        _ = 0 := by rw [h11, he1_02, he2_02]; ring
    have hm1 : S 0 0 * S 1 1 - S 0 1 ^ 2 = 0 := by
      calc S 0 0 * S 1 1 - S 0 1 ^ 2
          = 4 * (a₀ 0 * b₀ 1 - a₀ 1 * b₀ 0) * (a₁ 0 * b₁ 1 - a₁ 1 * b₁ 0) -
              (a₀ 0 * b₁ 1 + a₁ 0 * b₀ 1 - a₀ 1 * b₁ 0 - a₁ 1 * b₀ 0) ^ 2 := by
            dsimp [S]; ring
        _ = 0 := by rw [he1_01, he2_01, he3_01]; ring
    have hm2 : S 0 0 * S 2 2 - S 0 2 ^ 2 = 0 := by
      calc S 0 0 * S 2 2 - S 0 2 ^ 2
          = 4 * (a₀ 0 * b₀ 2 - a₀ 2 * b₀ 0) * (a₁ 0 * b₁ 2 - a₁ 2 * b₁ 0) -
              (a₀ 0 * b₁ 2 + a₁ 0 * b₀ 2 - a₀ 2 * b₁ 0 - a₁ 2 * b₀ 0) ^ 2 := by
            dsimp [S]; ring
        _ = 0 := by rw [he1_02, he2_02, he3_02]; ring
    have hm3 : S 0 1 * S 0 2 - S 0 0 * S 1 2 = 0 := by
      calc S 0 1 * S 0 2 - S 0 0 * S 1 2
          = (a₀ 0 * b₁ 1 + a₁ 0 * b₀ 1 - a₀ 1 * b₁ 0 - a₁ 1 * b₀ 0) *
              (a₀ 0 * b₁ 2 + a₁ 0 * b₀ 2 - a₀ 2 * b₁ 0 - a₁ 2 * b₀ 0) -
            2 * ((a₀ 0 * b₀ 1 - a₀ 1 * b₀ 0) * (a₁ 0 * b₁ 2 - a₁ 2 * b₁ 0) +
              (a₀ 0 * b₀ 2 - a₀ 2 * b₀ 0) * (a₁ 0 * b₁ 1 - a₁ 1 * b₁ 0)) := by
            dsimp [S]; ring
        _ = 0 := by rw [he1_01, he2_01, he3_01, he1_02, he2_02, he3_02]; ring
    have hS12 : S 0 0 = S 1 2 := hsym1
    have hS22 : 3 * S 1 1 = S 2 2 := hsym2
    have hS01 : S 0 1 = 3 * S 0 2 := hsym3
    have hy2 : (-26 : ℂ) * S 0 2 ^ 2 = 0 := by
      calc (-26 : ℂ) * S 0 2 ^ 2
          = 3 * (S 0 0 * S 1 1 - S 0 1 ^ 2) - (S 0 0 * S 2 2 - S 0 2 ^ 2) +
              S 0 0 * (S 2 2 - 3 * S 1 1) + 3 * (S 0 1 ^ 2 - (3 * S 0 2) ^ 2) := by ring
        _ = 0 := by rw [hm1, hm2, ← hS22, hS01]; ring
    have hy0 : S 0 2 = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp hy2).resolve_left (by norm_num))
    have hx2 : S 0 0 ^ 2 = 0 := by
      calc S 0 0 ^ 2
          = S 0 1 * S 0 2 - (S 0 1 * S 0 2 - S 0 0 * S 1 2) + S 0 0 * (S 0 0 - S 1 2) := by ring
        _ = 0 := by rw [hm3, hS01, hy0, ← hS12]; ring
    have hS00 : S 0 0 = 0 := sq_eq_zero_iff.mp hx2
    have hhalf : S 0 0 = 2 * (a₀ 0 * b₁ 0 - a₁ 0 * b₀ 0) := by dsimp [S]; ring
    rw [hhalf] at hS00
    exact (mul_eq_zero.mp hS00).resolve_left (by norm_num)

private theorem strongPositive_two_quadForm
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    {M : ℕ} (w : Fin M → ℝ) (ℓ : Fin M → Fin 2 → ((Fin 3 → V) →L[ℂ] ℂ))
    (m : ℕ) (c : Fin m → ℂ) (x : Fin m → Fin 2 → (Fin 3 → V)) :
    (∑ r₁ : Fin m, ∑ r₂ : Fin m,
      starRingEnd ℂ (c r₁) * c r₂ *
        iterPairContraction 2 (x r₁) (x r₂)
          ((torusDeRhamEquiv (powerLattice L 3) (2 * 2)).symm
            (∑ p : Fin M, (w p : ℂ) • decomposableStrongClass (powerLattice L 3) 2 (ℓ p)))).re =
      ∑ p : Fin M, w p * Complex.normSq
        (∑ r : Fin m, c r * (ℓ p 0 (x r 0) * ℓ p 1 (x r 1) - ℓ p 0 (x r 1) * ℓ p 1 (x r 0))) := by
  have hexpand :
      (∑ r₁ : Fin m, ∑ r₂ : Fin m,
        starRingEnd ℂ (c r₁) * c r₂ *
          iterPairContraction 2 (x r₁) (x r₂)
            ((torusDeRhamEquiv (powerLattice L 3) (2 * 2)).symm
              (∑ p : Fin M, (w p : ℂ) • decomposableStrongClass (powerLattice L 3) 2 (ℓ p)))) =
      ∑ p : Fin M, (w p : ℂ) *
        (starRingEnd ℂ
          (∑ r : Fin m, c r * (ℓ p 0 (x r 0) * ℓ p 1 (x r 1) - ℓ p 0 (x r 1) * ℓ p 1 (x r 0))) *
          (∑ r : Fin m, c r * (ℓ p 0 (x r 0) * ℓ p 1 (x r 1) - ℓ p 0 (x r 1) * ℓ p 1 (x r 0)))) := by
    simp only [map_sum, LinearEquiv.map_smul, iterPairContraction_sum, iterPairContraction_csmul,
      iterPairContraction_decomposableStrongClass]
    have hdet (p : Fin M) (r : Fin m) :
        Matrix.det (fun i j : Fin 2 => ℓ p i (x r j)) =
          ℓ p 0 (x r 0) * ℓ p 1 (x r 1) - ℓ p 0 (x r 1) * ℓ p 1 (x r 0) :=
      Matrix.det_fin_two (Matrix.of fun i j : Fin 2 => ℓ p i (x r j))
    simp_rw [hdet]
    trans ∑ r₁ : Fin m, ∑ r₂ : Fin m, ∑ p : Fin M,
        starRingEnd ℂ (c r₁) * c r₂ *
          ((w p : ℂ) * (starRingEnd ℂ
            (ℓ p 0 (x r₁ 0) * ℓ p 1 (x r₁ 1) - ℓ p 0 (x r₁ 1) * ℓ p 1 (x r₁ 0)) *
            (ℓ p 0 (x r₂ 0) * ℓ p 1 (x r₂ 1) - ℓ p 0 (x r₂ 1) * ℓ p 1 (x r₂ 0))))
    · refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
      rw [Finset.mul_sum]
    · rw [Finset.sum_comm]
      conv_lhs => arg 2; ext r₁; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Finset.sum_mul, Finset.mul_sum, map_mul]
      refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => by ring
  rw [hexpand, Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  let Z : ℂ := ∑ r : Fin m, c r * (ℓ p 0 (x r 0) * ℓ p 1 (x r 1) - ℓ p 0 (x r 1) * ℓ p 1 (x r 0))
  change ((w p : ℂ) * (starRingEnd ℂ Z * Z)).re = w p * Complex.normSq Z
  rw [← conj_mul_self_re]
  simp [Complex.mul_re]

theorem codimTwoThreeWitness_not_strongPositive
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g : ℕ} (hg : 2 ≤ g) (hB : Nonempty (PrincipalMarking R (Fin g))) :
    codimTwoThreeWitness L R ∉ StrongPositiveCone (powerLattice L 3) 2 := by
  obtain ⟨u, hu⟩ := exists_riemannOrthonormalBasis R hB
  rintro ⟨M, w, ℓ, hw, hEq⟩
  let s₀ : Fin g := ⟨0, by omega⟩
  let s₁ : Fin g := ⟨1, by omega⟩
  have hs01 : s₀ ≠ s₁ := fun h => by
    have := congrArg Fin.val h; dsimp [s₀, s₁] at this; omega
  -- Single-factor placement `singleVec p v : Fin 3 → V` putting `v` in factor `p` and `0` elsewhere
  let singleVec : Fin 3 → V → (Fin 3 → V) := fun p v q => if q = p then v else 0
  have hcoord_single (s : Fin g) (p q : Fin 3) (v : V) :
      u.coord s (singleVec p v q) = if q = p then u.coord s v else 0 := by
    dsimp [singleVec]
    by_cases hqp : q = p <;> simp [hqp]
  have hcoord_basis (s s' : Fin g) :
      u.coord s (u s') = if s' = s then 1 else 0 := by
    simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  have hbiv_basis (p q : Fin 3) (a b s t : Fin g) (p' q' : Fin 3) :
      bivCoord u ![singleVec p (u a), singleVec q (u b)] s t p' q' =
        (if p' = p then (if s = a then 1 else 0) else 0) *
          (if q' = q then (if t = b then 1 else 0) else 0) -
        (if p' = q then (if s = b then 1 else 0) else 0) *
          (if q' = p then (if t = a then 1 else 0) else 0) := by
    simp only [bivCoord, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hcoord_single, hcoord_single, hcoord_single, hcoord_single,
      hcoord_basis, hcoord_basis, hcoord_basis, hcoord_basis]
    simp only [eq_comm]
  -- Kernel implication: whenever `codimTwoThreeWitness_quadForm` vanishes on `(m, c, x)`,
  -- every `p : Fin M` with `w p ≠ 0` annihilates `(m, c, x)`.
  have hkernel (m : ℕ) (c : Fin m → ℂ) (x : Fin m → Fin 2 → (Fin 3 → V))
      (hzero :
        (1 / 2 : ℝ) * ∑ s : Fin g, ∑ t : Fin g,
          (3 * Complex.normSq (totalBiv u m c x s t 0 0 + totalBiv u m c x s t 1 2 +
              totalBiv u m c x s t 2 1) +
            Complex.normSq (totalBiv u m c x s t 1 1 + 3 * totalBiv u m c x s t 2 2) +
            Complex.normSq (3 * totalBiv u m c x s t 0 1 + totalBiv u m c x s t 2 0) +
            Complex.normSq (3 * totalBiv u m c x s t 1 0 + totalBiv u m c x s t 0 2)) = 0)
      (idx : Fin M) (hwi : w idx ≠ 0) :
      ∑ r : Fin m, c r *
        (ℓ idx 0 (x r 0) * ℓ idx 1 (x r 1) - ℓ idx 0 (x r 1) * ℓ idx 1 (x r 0)) = 0 := by
    have hsum0 :
        ∑ p : Fin M, w p * Complex.normSq
          (∑ r : Fin m, c r * (ℓ p 0 (x r 0) * ℓ p 1 (x r 1) - ℓ p 0 (x r 1) * ℓ p 1 (x r 0))) = 0 := by
      rw [← strongPositive_two_quadForm L w ℓ m c x, ← hEq,
        codimTwoThreeWitness_quadForm L R hB u hu m c x]
      exact hzero
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun p _ =>
      mul_nonneg (hw p) (Complex.normSq_nonneg _)).mp hsum0 idx (Finset.mem_univ idx)
    exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp hall).resolve_left hwi)
  -- Show every `idx : Fin M` with `w idx ≠ 0` has `a₀ 0 * b₁ 0 - a₁ 0 * b₀ 0 = 0`
  have hkill_all (idx : Fin M) (hwi : w idx ≠ 0) :
      ℓ idx 0 (singleVec 0 (u s₀)) * ℓ idx 1 (singleVec 0 (u s₁)) -
        ℓ idx 0 (singleVec 0 (u s₁)) * ℓ idx 1 (singleVec 0 (u s₀)) = 0 := by
    let a₀ : Fin 3 → ℂ := fun p => ℓ idx 0 (singleVec p (u s₀))
    let a₁ : Fin 3 → ℂ := fun p => ℓ idx 0 (singleVec p (u s₁))
    let b₀ : Fin 3 → ℂ := fun p => ℓ idx 1 (singleVec p (u s₀))
    let b₁ : Fin 3 → ℂ := fun p => ℓ idx 1 (singleVec p (u s₁))
    have hlin_comb (i : Fin 2) (t₀ t₁ : ℂ) (p : Fin 3) :
        ℓ idx i (singleVec p (t₀ • u s₀ + t₁ • u s₁)) =
          t₀ * ℓ idx i (singleVec p (u s₀)) + t₁ * ℓ idx i (singleVec p (u s₁)) := by
      have hvec : singleVec p (t₀ • u s₀ + t₁ • u s₁) =
          t₀ • singleVec p (u s₀) + t₁ • singleVec p (u s₁) := by
        ext q; dsimp [singleVec]
        by_cases hqp : q = p <;> simp [hqp]
      rw [hvec, map_add, (ℓ idx i).map_smul, (ℓ idx i).map_smul, smul_eq_mul, smul_eq_mul]
    apply no_strong_summand_algebraic a₀ a₁ b₀ b₁
    · -- `hskew1`: test bivector `ξ₁ = w(1) ∧ w(2)` with `w(p) = singleVec p (t₀ u_{s₀} + t₁ u_{s₁})`
      intro t₀ t₁
      let v : V := t₀ • u s₀ + t₁ • u s₁
      let x : Fin 1 → Fin 2 → (Fin 3 → V) := fun _ => ![singleVec 1 v, singleVec 2 v]
      have hB (s t : Fin g) (p q : Fin 3) :
          totalBiv u 1 (fun _ => 1) x s t p q =
            (if p = 1 ∧ q = 2 then u.coord s v * u.coord t v else 0) -
              (if p = 2 ∧ q = 1 then u.coord s v * u.coord t v else 0) := by
        simp only [totalBiv, Fin.sum_univ_one, one_mul, bivCoord, x, Matrix.cons_val_zero,
          Matrix.cons_val_one, hcoord_single]
        by_cases hp1 : p = 1 <;> by_cases hq2 : q = 2 <;>
          by_cases hp2 : p = 2 <;> by_cases hq1 : q = 1 <;>
          (try (exfalso; subst hp1; exact absurd hp2 (by decide))) <;>
          (try (exfalso; subst hq2; exact absurd hq1 (by decide))) <;>
          simp [hp1, hq2, hp2, hq1]
      have hzero :
          (1 / 2 : ℝ) * ∑ s : Fin g, ∑ t : Fin g,
            (3 * Complex.normSq (totalBiv u 1 (fun _ => 1) x s t 0 0 +
                totalBiv u 1 (fun _ => 1) x s t 1 2 + totalBiv u 1 (fun _ => 1) x s t 2 1) +
              Complex.normSq (totalBiv u 1 (fun _ => 1) x s t 1 1 +
                3 * totalBiv u 1 (fun _ => 1) x s t 2 2) +
              Complex.normSq (3 * totalBiv u 1 (fun _ => 1) x s t 0 1 +
                totalBiv u 1 (fun _ => 1) x s t 2 0) +
              Complex.normSq (3 * totalBiv u 1 (fun _ => 1) x s t 1 0 +
                totalBiv u 1 (fun _ => 1) x s t 0 2)) = 0 := by
        simp only [hB]
        norm_num
      have hk := hkernel 1 (fun _ => 1) x hzero idx hwi
      rw [Fin.sum_univ_one, one_mul] at hk
      simpa only [x, Matrix.cons_val_zero, Matrix.cons_val_one, v, hlin_comb, a₀, a₁, b₀, b₁]
        using hk
    · -- `hskew2`: test bivector `ξ₂ = (w(0) ∧ w(1)) + 3 (w(0) ∧ w(2))`
      intro t₀ t₁
      let v : V := t₀ • u s₀ + t₁ • u s₁
      let x : Fin 2 → Fin 2 → (Fin 3 → V) :=
        ![![singleVec 0 v, singleVec 1 v], ![singleVec 0 v, singleVec 2 v]]
      let c : Fin 2 → ℂ := ![1, 3]
      have hB (s t : Fin g) (p q : Fin 3) :
          totalBiv u 2 c x s t p q =
            ((if p = 0 ∧ q = 1 then u.coord s v * u.coord t v else 0) -
              (if p = 1 ∧ q = 0 then u.coord s v * u.coord t v else 0)) +
            3 * ((if p = 0 ∧ q = 2 then u.coord s v * u.coord t v else 0) -
              (if p = 2 ∧ q = 0 then u.coord s v * u.coord t v else 0)) := by
        simp only [totalBiv, Fin.sum_univ_two, c, x, bivCoord, Matrix.cons_val_zero,
          Matrix.cons_val_one, one_mul, hcoord_single]
        fin_cases p <;> fin_cases q <;> simp
      have hzero :
          (1 / 2 : ℝ) * ∑ s : Fin g, ∑ t : Fin g,
            (3 * Complex.normSq (totalBiv u 2 c x s t 0 0 +
                totalBiv u 2 c x s t 1 2 + totalBiv u 2 c x s t 2 1) +
              Complex.normSq (totalBiv u 2 c x s t 1 1 + 3 * totalBiv u 2 c x s t 2 2) +
              Complex.normSq (3 * totalBiv u 2 c x s t 0 1 + totalBiv u 2 c x s t 2 0) +
              Complex.normSq (3 * totalBiv u 2 c x s t 1 0 + totalBiv u 2 c x s t 0 2)) = 0 := by
        simp only [hB]
        norm_num
      have hk := hkernel 2 c x hzero idx hwi
      rw [Fin.sum_univ_two] at hk
      simpa only [c, x, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, v, hlin_comb,
        a₀, a₁, b₀, b₁] using hk
    · -- `hsym1`: `ζ₁ = 2 (e₀₀ ∧ e₁₀) - (e₀₁ ∧ e₁₂) - (e₀₂ ∧ e₁₁)`
      let x : Fin 3 → Fin 2 → (Fin 3 → V) := fun r =>
        if r = 0 then ![singleVec 0 (u s₀), singleVec 0 (u s₁)]
        else if r = 1 then ![singleVec 1 (u s₀), singleVec 2 (u s₁)]
        else ![singleVec 2 (u s₀), singleVec 1 (u s₁)]
      let c : Fin 3 → ℂ := fun r => if r = 0 then 2 else -1
      have hB0 (s t : Fin g) :
          3 * Complex.normSq (totalBiv u 3 c x s t 0 0 + totalBiv u 3 c x s t 1 2 +
              totalBiv u 3 c x s t 2 1) +
            Complex.normSq (totalBiv u 3 c x s t 1 1 + 3 * totalBiv u 3 c x s t 2 2) +
            Complex.normSq (3 * totalBiv u 3 c x s t 0 1 + totalBiv u 3 c x s t 2 0) +
            Complex.normSq (3 * totalBiv u 3 c x s t 1 0 + totalBiv u 3 c x s t 0 2) = 0 := by
        simp only [totalBiv, Fin.sum_univ_three, c, x, ite_true,
          (by decide : (1 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 0),
          (by decide : (2 : Fin 3) ≠ 1), ite_false, hbiv_basis]
        by_cases hs0 : s = s₀ <;> by_cases hs1 : s = s₁ <;>
          by_cases ht0 : t = s₀ <;> by_cases ht1 : t = s₁ <;>
          simp [hs0, hs1, ht0, ht1, hs01, hs01.symm] <;> norm_num
      have hzero :
          (1 / 2 : ℝ) * ∑ s : Fin g, ∑ t : Fin g,
            (3 * Complex.normSq (totalBiv u 3 c x s t 0 0 + totalBiv u 3 c x s t 1 2 +
                totalBiv u 3 c x s t 2 1) +
              Complex.normSq (totalBiv u 3 c x s t 1 1 + 3 * totalBiv u 3 c x s t 2 2) +
              Complex.normSq (3 * totalBiv u 3 c x s t 0 1 + totalBiv u 3 c x s t 2 0) +
              Complex.normSq (3 * totalBiv u 3 c x s t 1 0 + totalBiv u 3 c x s t 0 2)) = 0 := by
        simp [hB0]
      have hk := hkernel 3 c x hzero idx hwi
      rw [Fin.sum_univ_three] at hk
      simp only [c, x, ite_true, (by decide : (1 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 0),
        (by decide : (2 : Fin 3) ≠ 1), ite_false, Matrix.cons_val_zero, Matrix.cons_val_one] at hk
      dsimp only [a₀, a₁, b₀, b₁] at hk ⊢
      linear_combination hk
    · -- `hsym2`: `ζ₂ = 3 (e₀₁ ∧ e₁₁) - (e₀₂ ∧ e₁₂)`
      let x : Fin 2 → Fin 2 → (Fin 3 → V) :=
        ![![singleVec 1 (u s₀), singleVec 1 (u s₁)],
          ![singleVec 2 (u s₀), singleVec 2 (u s₁)]]
      let c : Fin 2 → ℂ := ![3, -1]
      have hB0 (s t : Fin g) :
          3 * Complex.normSq (totalBiv u 2 c x s t 0 0 + totalBiv u 2 c x s t 1 2 +
              totalBiv u 2 c x s t 2 1) +
            Complex.normSq (totalBiv u 2 c x s t 1 1 + 3 * totalBiv u 2 c x s t 2 2) +
            Complex.normSq (3 * totalBiv u 2 c x s t 0 1 + totalBiv u 2 c x s t 2 0) +
            Complex.normSq (3 * totalBiv u 2 c x s t 1 0 + totalBiv u 2 c x s t 0 2) = 0 := by
        simp only [totalBiv, Fin.sum_univ_two, c, x, Matrix.cons_val_zero,
          Matrix.cons_val_one, hbiv_basis]
        by_cases hs0 : s = s₀ <;> by_cases hs1 : s = s₁ <;>
          by_cases ht0 : t = s₀ <;> by_cases ht1 : t = s₁ <;>
          simp [hs0, hs1, ht0, ht1, hs01, hs01.symm]
      have hzero :
          (1 / 2 : ℝ) * ∑ s : Fin g, ∑ t : Fin g,
            (3 * Complex.normSq (totalBiv u 2 c x s t 0 0 + totalBiv u 2 c x s t 1 2 +
                totalBiv u 2 c x s t 2 1) +
              Complex.normSq (totalBiv u 2 c x s t 1 1 + 3 * totalBiv u 2 c x s t 2 2) +
              Complex.normSq (3 * totalBiv u 2 c x s t 0 1 + totalBiv u 2 c x s t 2 0) +
              Complex.normSq (3 * totalBiv u 2 c x s t 1 0 + totalBiv u 2 c x s t 0 2)) = 0 := by
        simp [hB0]
      have hk := hkernel 2 c x hzero idx hwi
      rw [Fin.sum_univ_two] at hk
      simp only [c, x, Matrix.cons_val_zero, Matrix.cons_val_one] at hk
      dsimp only [a₀, a₁, b₀, b₁] at hk ⊢
      linear_combination 2 * hk
    · -- `hsym3`: `ζ₃ = (e₀₀ ∧ e₁₁) + (e₀₁ ∧ e₁₀) - 3 (e₀₀ ∧ e₁₂) - 3 (e₀₂ ∧ e₁₀)`
      let x : Fin 4 → Fin 2 → (Fin 3 → V) := fun r =>
        if r = 0 then ![singleVec 0 (u s₀), singleVec 1 (u s₁)]
        else if r = 1 then ![singleVec 1 (u s₀), singleVec 0 (u s₁)]
        else if r = 2 then ![singleVec 0 (u s₀), singleVec 2 (u s₁)]
        else ![singleVec 2 (u s₀), singleVec 0 (u s₁)]
      let c : Fin 4 → ℂ := fun r => if r = 0 then 1 else if r = 1 then 1 else -3
      have hB0 (s t : Fin g) :
          3 * Complex.normSq (totalBiv u 4 c x s t 0 0 + totalBiv u 4 c x s t 1 2 +
              totalBiv u 4 c x s t 2 1) +
            Complex.normSq (totalBiv u 4 c x s t 1 1 + 3 * totalBiv u 4 c x s t 2 2) +
            Complex.normSq (3 * totalBiv u 4 c x s t 0 1 + totalBiv u 4 c x s t 2 0) +
            Complex.normSq (3 * totalBiv u 4 c x s t 1 0 + totalBiv u 4 c x s t 0 2) = 0 := by
        simp only [totalBiv, Fin.sum_univ_four, c, x, ite_true,
          (by decide : (1 : Fin 4) ≠ 0), (by decide : (2 : Fin 4) ≠ 0),
          (by decide : (2 : Fin 4) ≠ 1), (by decide : (3 : Fin 4) ≠ 0),
          (by decide : (3 : Fin 4) ≠ 1), (by decide : (3 : Fin 4) ≠ 2), ite_false, hbiv_basis]
        by_cases hs0 : s = s₀ <;> by_cases hs1 : s = s₁ <;>
          by_cases ht0 : t = s₀ <;> by_cases ht1 : t = s₁ <;>
          simp [hs0, hs1, ht0, ht1, hs01, hs01.symm]
      have hzero :
          (1 / 2 : ℝ) * ∑ s : Fin g, ∑ t : Fin g,
            (3 * Complex.normSq (totalBiv u 4 c x s t 0 0 + totalBiv u 4 c x s t 1 2 +
                totalBiv u 4 c x s t 2 1) +
              Complex.normSq (totalBiv u 4 c x s t 1 1 + 3 * totalBiv u 4 c x s t 2 2) +
              Complex.normSq (3 * totalBiv u 4 c x s t 0 1 + totalBiv u 4 c x s t 2 0) +
              Complex.normSq (3 * totalBiv u 4 c x s t 1 0 + totalBiv u 4 c x s t 0 2)) = 0 := by
        simp [hB0]
      have hk := hkernel 4 c x hzero idx hwi
      rw [Fin.sum_univ_four] at hk
      simp only [c, x, ite_true, (by decide : (1 : Fin 4) ≠ 0), (by decide : (2 : Fin 4) ≠ 0),
        (by decide : (2 : Fin 4) ≠ 1), (by decide : (3 : Fin 4) ≠ 0),
        (by decide : (3 : Fin 4) ≠ 1), (by decide : (3 : Fin 4) ≠ 2), ite_false,
        Matrix.cons_val_zero, Matrix.cons_val_one] at hk
      dsimp only [a₀, a₁, b₀, b₁] at hk ⊢
      linear_combination hk
  -- Final contradiction on the positive test bivector `ξ* = e₀₀ ∧ e₁₀` where `H_α(ξ*, ξ*) = 3 > 0`
  let xStar : Fin 1 → Fin 2 → (Fin 3 → V) :=
    fun _ => ![singleVec 0 (u s₀), singleVec 0 (u s₁)]
  have hRHS0 :
      (∑ r₁ : Fin 1, ∑ r₂ : Fin 1,
        starRingEnd ℂ ((1 : ℂ)) * (1 : ℂ) *
          iterPairContraction 2 (xStar r₁) (xStar r₂)
            ((torusDeRhamEquiv (powerLattice L 3) (2 * 2)).symm
              (codimTwoThreeWitness L R))).re = 0 := by
    rw [hEq, strongPositive_two_quadForm L w ℓ 1 (fun _ => 1) xStar]
    refine Finset.sum_eq_zero fun idx _ => ?_
    by_cases hwi : w idx = 0
    · simp [hwi]
    · rw [Fin.sum_univ_one, one_mul]
      dsimp [xStar]
      rw [hkill_all idx hwi, Complex.normSq_zero, mul_zero]
  rw [codimTwoThreeWitness_quadForm L R hB u hu 1 (fun _ => 1) xStar] at hRHS0
  have hterm_nonneg (s t : Fin g) :
      0 ≤ 3 * Complex.normSq (totalBiv u 1 (fun _ => 1) xStar s t 0 0 +
          totalBiv u 1 (fun _ => 1) xStar s t 1 2 +
          totalBiv u 1 (fun _ => 1) xStar s t 2 1) +
        Complex.normSq (totalBiv u 1 (fun _ => 1) xStar s t 1 1 +
          3 * totalBiv u 1 (fun _ => 1) xStar s t 2 2) +
        Complex.normSq (3 * totalBiv u 1 (fun _ => 1) xStar s t 0 1 +
          totalBiv u 1 (fun _ => 1) xStar s t 2 0) +
        Complex.normSq (3 * totalBiv u 1 (fun _ => 1) xStar s t 1 0 +
          totalBiv u 1 (fun _ => 1) xStar s t 0 2) :=
    add_nonneg
      (add_nonneg
        (add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg _))
          (Complex.normSq_nonneg _))
        (Complex.normSq_nonneg _))
      (Complex.normSq_nonneg _)
  have hpos :
      0 < (1 / 2 : ℝ) * ∑ s : Fin g, ∑ t : Fin g,
        (3 * Complex.normSq (totalBiv u 1 (fun _ => 1) xStar s t 0 0 +
            totalBiv u 1 (fun _ => 1) xStar s t 1 2 +
            totalBiv u 1 (fun _ => 1) xStar s t 2 1) +
          Complex.normSq (totalBiv u 1 (fun _ => 1) xStar s t 1 1 +
            3 * totalBiv u 1 (fun _ => 1) xStar s t 2 2) +
          Complex.normSq (3 * totalBiv u 1 (fun _ => 1) xStar s t 0 1 +
            totalBiv u 1 (fun _ => 1) xStar s t 2 0) +
          Complex.normSq (3 * totalBiv u 1 (fun _ => 1) xStar s t 1 0 +
            totalBiv u 1 (fun _ => 1) xStar s t 0 2)) := by
    refine mul_pos (by norm_num) ?_
    refine Finset.sum_pos' (fun s _ => Finset.sum_nonneg fun t _ => hterm_nonneg s t)
      ⟨s₀, Finset.mem_univ s₀, ?_⟩
    refine Finset.sum_pos' (fun t _ => hterm_nonneg s₀ t) ⟨s₁, Finset.mem_univ s₁, ?_⟩
    have hB00 : totalBiv u 1 (fun _ => 1) xStar s₀ s₁ 0 0 = 1 := by
      simp [totalBiv, xStar, hbiv_basis, hs01]
    have hB12 : totalBiv u 1 (fun _ => 1) xStar s₀ s₁ 1 2 = 0 := by
      simp [totalBiv, xStar, hbiv_basis]
    have hB21 : totalBiv u 1 (fun _ => 1) xStar s₀ s₁ 2 1 = 0 := by
      simp [totalBiv, xStar, hbiv_basis]
    rw [hB00, hB12, hB21]
    have h3 : (0 : ℝ) < 3 * Complex.normSq (1 + 0 + 0 : ℂ) := by norm_num
    have hn1 := Complex.normSq_nonneg
      (totalBiv u 1 (fun _ => 1) xStar s₀ s₁ 1 1 + 3 * totalBiv u 1 (fun _ => 1) xStar s₀ s₁ 2 2)
    have hn2 := Complex.normSq_nonneg
      (3 * totalBiv u 1 (fun _ => 1) xStar s₀ s₁ 0 1 + totalBiv u 1 (fun _ => 1) xStar s₀ s₁ 2 0)
    have hn3 := Complex.normSq_nonneg
      (3 * totalBiv u 1 (fun _ => 1) xStar s₀ s₁ 1 0 + totalBiv u 1 (fun _ => 1) xStar s₀ s₁ 0 2)
    linarith
  linarith

end CodimTwoWitness

/-! ### 4. Proof of `Claim.rempelQuestion1_5_codimTwoThreeFactorsSeparation` -/

public theorem rempelQuestion1_5_codimTwoThreeFactorsSeparation_proof :
    Claim.rempelQuestion1_5_codimTwoThreeFactorsSeparation := by
  intro g e hg he
  refine ⟨exists_standard_ppav g, ?_⟩
  intro V _ _ _ _ _ L _ _ R hB
  exact ⟨symPsef1Canonical_subset_strongCanonical L R e 2,
    liftSemiNotStrong L R he 2
      (codimTwoThreeWitness_mem_semiCanonical L R hB)
      (codimTwoThreeWitness_not_strongPositive L R hg hB)⟩

end

end TruthMines.Results.AbelianCyclePositivityCones
