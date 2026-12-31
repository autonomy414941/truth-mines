module

public import TruthMines.Results.AbelianCyclePositivityCones.HermiteBlocks

/-!
# Strict Separation `Sym^k Psef¹_can(A^e) ⊂ Strong^k_can(A^e)` for `3 ≤ k ≤ g`, `e ≥ 2`

This module establishes the first strict inclusion of headline Claim 1
(`Claim.rempelSection1_higherCodimensionStrictSeparation`):
for every `g`-dimensional principally polarized abelian variety `A = (V, L, R)` with `g ≥ 3`,
every `e ≥ 2`, and every codimension `3 ≤ k ≤ g`,
`SymPsef1CanonicalCone L R e k ⊂ StrongCanonicalCone L R e k`.

## Proof architecture
1. **Purely rational `ℤ₄² × S_g` + integer-orthogonal `O(3)` witness in `Strong³_can(A × A)`**:
   For `t = 1 / (4 g)`, we combine `I₃ ± T` (weight `1 - 12 t²`) and `(1 / 9³) (M₀ ± T M₀)`
   (weight `12 t²`, with integer orthogonal `M₀^T M₀ = 9 I₃`) together with two pure-hook
   templates `L_hz, L_hw` and two repeated-site templates `L_dz, L_dw`, averaged over all
   injections `φ : Fin 3 ↪ Fin g` and `16` fourth-root phases `(1, p₁, p₂) ∈ {1, -1, i, -i}²`.
2. **Exact identity in `N³_can(A × A)` and rank-`2` `hermiteSymBlock`**:
   Using `cohom_eq_of_iterPairContraction_basis_eq`, column-permutation antisymmetry on
   `biWedgeSpan`, and `ℤ₄²` phase orthogonality, this positive `Strong³(A × A)` sum coincides
   identically with `canonicalWitness3 L R g ∈ N³_can(A × A)`, whose `hermiteSymBlock` has exact
   rank `2`: `192 • (u₁ u₁^T + u₂ u₂^T)` with `u₁ = (0, -a, 0, 1)`, `u₂ = (b, 0, 1, 0)`,
   `a = 7 / 4 - t²`, `b = 1 / 2 + 2 t²`.
3. **Vieta cubic discriminant obstruction and `θ₀^{k - 3}` shift + factor retraction**:
   Cupping with `θ₀^{k - 3}` via `cupFactorTheta0To` shifts `hermiteSymBlock` to the bottom-right
   `4 × 4` block; any `Sym^k Psef¹_can(A × A)` decomposition forces active summands to carry
   `x^{k - 3}` times a real-rooted cubic in `span(u₁, u₂)`, whose Vieta discriminant identity
   forces `c₂² < c₃²` whenever `c₃ ≠ 0`, contradicting equal `(k - 1, k - 1)` and `(k, k)`
   diagonal entries. Factor retraction `liftStrongNotSymPsef1` lifts `e = 2` to all `e ≥ 2`.
-/

@[expose] public section

namespace TruthMines.Results.AbelianCyclePositivityCones

open TruthMines.Core.AlgebraicGeometry.Hodge.PositiveCycleCones

open Complex Set
open scoped BigOperators Matrix
open TruthMines.Core.AlgebraicGeometry.Hodge
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodgeRiemann
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusDolbeaultSymbols

noncomputable section

/-! ### 1. Column-permutation antisymmetry on `biWedgeSpan` and `ℤ₄²` phase orthogonality -/

section PermAndPhaseCalculus

section BiWedgePerm

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
  [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W]

omit [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W] in
private theorem det_comp_col_perm {k : ℕ} (φ : Fin k → (W →L[ℂ] ℂ))
    (y : Fin k → W) (τ : Equiv.Perm (Fin k)) :
    Matrix.det (fun i j : Fin k => φ i (y (τ j))) =
      ((Equiv.Perm.sign τ : ℤ) : ℂ) * Matrix.det (fun i j : Fin k => φ i (y j)) := by
  let M : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j : Fin k => φ i (y j)
  let Mτ : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j : Fin k => φ i (y (τ j))
  change Mτ.det = ((Equiv.Perm.sign τ : ℤ) : ℂ) * M.det
  have hsub : Mτ = M.submatrix id τ := by ext i j; rfl
  rw [hsub, Matrix.det_permute']

/-- Column permutations `x ∘ σ` and `y ∘ τ` scale `iterPairContraction k` on `biWedgeSpan Λ k`
by `sign(σ) * sign(τ)`. -/
theorem iterPairContraction_perm_of_biWedgeSpan
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (k : ℕ) {α : TorusDeRhamCohomology Λ (2 * k)} (hα : α ∈ biWedgeSpan Λ k)
    (x y : Fin k → W) (σ τ : Equiv.Perm (Fin k)) :
    iterPairContraction k (x ∘ σ) (y ∘ τ) ((torusDeRhamEquiv Λ (2 * k)).symm α) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
        iterPairContraction k x y ((torusDeRhamEquiv Λ (2 * k)).symm α) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hα
  · rintro _ ⟨φ, ψ, rfl⟩
    rw [LinearEquiv.symm_apply_apply, iterPairContraction_biWedge, iterPairContraction_biWedge]
    change starRingEnd ℂ (Matrix.det (fun i j : Fin k => ψ i (x (σ j)))) *
        Matrix.det (fun i j : Fin k => φ i (y (τ j))) = _
    rw [det_comp_col_perm ψ x σ, det_comp_col_perm φ y τ, map_mul, map_intCast]
    ring
  · simp [map_zero, iterPairContraction_zero]
  · intro β γ _ _ hβ hγ
    rw [map_add, iterPairContraction_add, iterPairContraction_add, hβ, hγ]
    ring
  · intro c β _ hβ
    simp only [LinearEquiv.map_smul, iterPairContraction_csmul, hβ]
    ring

/-- If two slots of `x` agree (`j₁ ≠ j₂`, `x j₁ = x j₂`), `iterPairContraction k x y` vanishes on
every class in `biWedgeSpan Λ k`. -/
theorem iterPairContraction_eq_zero_of_dup_left
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (k : ℕ) {α : TorusDeRhamCohomology Λ (2 * k)} (hα : α ∈ biWedgeSpan Λ k)
    (x y : Fin k → W) {j₁ j₂ : Fin k} (hne : j₁ ≠ j₂) (hdup : x j₁ = x j₂) :
    iterPairContraction k x y ((torusDeRhamEquiv Λ (2 * k)).symm α) = 0 := by
  have hx : x ∘ Equiv.swap j₁ j₂ = x := by
    funext j
    by_cases h1 : j = j₁
    · subst h1; simp [hdup]
    · by_cases h2 : j = j₂
      · subst h2; simp [hdup]
      · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hperm := iterPairContraction_perm_of_biWedgeSpan Λ k hα x y (Equiv.swap j₁ j₂) 1
  have hy : y ∘ (1 : Equiv.Perm (Fin k)) = y := rfl
  rw [hx, hy, Equiv.Perm.sign_swap hne, Equiv.Perm.sign_one] at hperm
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hperm
  have h2 : (2 : ℂ) * iterPairContraction k x y ((torusDeRhamEquiv Λ (2 * k)).symm α) = 0 := by
    linear_combination hperm
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- If two slots of `y` agree (`j₁ ≠ j₂`, `y j₁ = y j₂`), `iterPairContraction k x y` vanishes on
every class in `biWedgeSpan Λ k`. -/
theorem iterPairContraction_eq_zero_of_dup_right
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (k : ℕ) {α : TorusDeRhamCohomology Λ (2 * k)} (hα : α ∈ biWedgeSpan Λ k)
    (x y : Fin k → W) {j₁ j₂ : Fin k} (hne : j₁ ≠ j₂) (hdup : y j₁ = y j₂) :
    iterPairContraction k x y ((torusDeRhamEquiv Λ (2 * k)).symm α) = 0 := by
  have hy : y ∘ Equiv.swap j₁ j₂ = y := by
    funext j
    by_cases h1 : j = j₁
    · subst h1; simp [hdup]
    · by_cases h2 : j = j₂
      · subst h2; simp [hdup]
      · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hperm := iterPairContraction_perm_of_biWedgeSpan Λ k hα x y 1 (Equiv.swap j₁ j₂)
  have hx : x ∘ (1 : Equiv.Perm (Fin k)) = x := rfl
  rw [hx, hy, Equiv.Perm.sign_swap hne, Equiv.Perm.sign_one] at hperm
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, one_mul, neg_mul] at hperm
  have h2 : (2 : ℂ) * iterPairContraction k x y ((torusDeRhamEquiv Λ (2 * k)).symm α) = 0 := by
    linear_combination hperm
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

end BiWedgePerm

/-- Multiplicity `#{j : Fin 3 | f j = s}` of a site `s` in a `3`-tuple `f : Fin 3 → α`. -/
def siteCount {α : Type*} [DecidableEq α] (s : α) (f : Fin 3 → α) : ℕ :=
  (Finset.univ.filter (fun j : Fin 3 => f j = s)).card

theorem siteCount_sum_univ {α : Type*} [Fintype α] [DecidableEq α] (f : Fin 3 → α) :
    (∑ s : α, siteCount s f) = 3 := by
  simpa [siteCount] using
    (Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
      (fun j _ => Finset.mem_univ (f j))).symm

/-- Fourth roots of unity `{1, -1, i, -i}` indexed by `Fin 4`. -/
def z4Phase : Fin 4 → ℂ
  | 0 => 1
  | 1 => -1
  | 2 => Complex.I
  | 3 => -Complex.I

/-- Local `3`-site phase vector `(1, z4Phase p.1, z4Phase p.2)` for `p : Fin 4 × Fin 4`. -/
def phaseVec (p : Fin 4 × Fin 4) : Fin 3 → ℂ
  | 0 => 1
  | 1 => z4Phase p.1
  | 2 => z4Phase p.2

private theorem z4_oneVar_orthog (a b : Fin 4) :
    (∑ q : Fin 4, (starRingEnd ℂ (z4Phase q)) ^ a.1 * (z4Phase q) ^ b.1) =
      if a = b then 4 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [z4Phase, Fin.sum_univ_four, Complex.ext_iff, pow_three] <;> norm_num

/-- **Exact `ℤ₄²` Phase-Orthogonality on `Fin 3 → Fin 3`**:
Averaging `∏_{j = 0}^2 conj(phaseVec p (cA j)) * phaseVec p (cB j)` over the `16` phase pairs
`p : Fin 4 × Fin 4` yields `16` when `siteCount c cA = siteCount c cB` for all `c : Fin 3`,
and `0` otherwise. -/
theorem phaseAvg_eq (cA cB : Fin 3 → Fin 3) :
    (∑ p : Fin 4 × Fin 4,
      ∏ j : Fin 3, starRingEnd ℂ (phaseVec p (cA j)) * phaseVec p (cB j)) =
    if (∀ c : Fin 3, siteCount c cA = siteCount c cB) then 16 else 0 := by
  have hleA (c : Fin 3) : siteCount c cA ≤ 3 := by
    simpa [siteCount, Fintype.card_fin] using
      Finset.card_le_univ (Finset.univ.filter (fun j : Fin 3 => cA j = c))
  have hleB (c : Fin 3) : siteCount c cB ≤ 3 := by
    simpa [siteCount, Fintype.card_fin] using
      Finset.card_le_univ (Finset.univ.filter (fun j : Fin 3 => cB j = c))
  let nA (c : Fin 3) : Fin 4 := ⟨siteCount c cA, Nat.lt_succ_of_le (hleA c)⟩
  let nB (c : Fin 3) : Fin 4 := ⟨siteCount c cB, Nat.lt_succ_of_le (hleB c)⟩
  have hprod_factor (p : Fin 4 × Fin 4) :
      (∏ j : Fin 3, starRingEnd ℂ (phaseVec p (cA j)) * phaseVec p (cB j)) =
      ((starRingEnd ℂ (z4Phase p.1)) ^ (nA 1).1 * (z4Phase p.1) ^ (nB 1).1) *
        ((starRingEnd ℂ (z4Phase p.2)) ^ (nA 2).1 * (z4Phase p.2) ^ (nB 2).1) := by
    have h1 (q : Fin 4 × Fin 4) (f : Fin 3 → Fin 3) :
        (∏ j : Fin 3, phaseVec q (f j)) =
          (z4Phase q.1) ^ (siteCount 1 f) * (z4Phase q.2) ^ (siteCount 2 f) := by
      have hfib := Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := f) (fun j _ => Finset.mem_univ (f j)) (fun j => phaseVec q (f j))
      rw [← hfib, Fin.prod_univ_three]
      have hc (c : Fin 3) :
          (∏ j ∈ Finset.univ.filter (fun j : Fin 3 => f j = c), phaseVec q (f j)) =
            (phaseVec q c) ^ (siteCount c f) := by
        calc
          (∏ j ∈ Finset.univ.filter (fun j : Fin 3 => f j = c), phaseVec q (f j))
            = ∏ _j ∈ Finset.univ.filter (fun j : Fin 3 => f j = c), phaseVec q c :=
              Finset.prod_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
          _ = (phaseVec q c) ^ (siteCount c f) := by
              rw [Finset.prod_const]; rfl
      rw [hc 0, hc 1, hc 2]
      simp [phaseVec]
    rw [Finset.prod_mul_distrib, ← map_prod, h1 p cA, h1 p cB, map_mul, map_pow, map_pow]
    dsimp [nA, nB]
    ring
  simp_rw [hprod_factor]
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [z4_oneVar_orthog (nA 1) (nB 1), z4_oneVar_orthog (nA 2) (nB 2)]
  have hsumA : siteCount 0 cA + siteCount 1 cA + siteCount 2 cA = 3 := by
    simpa [Fin.sum_univ_three, add_assoc] using siteCount_sum_univ cA
  have hsumB : siteCount 0 cB + siteCount 1 cB + siteCount 2 cB = 3 := by
    simpa [Fin.sum_univ_three, add_assoc] using siteCount_sum_univ cB
  have hiff : (nA 1 = nB 1 ∧ nA 2 = nB 2) ↔ (∀ c : Fin 3, siteCount c cA = siteCount c cB) := by
    refine ⟨fun ⟨h1, h2⟩ c => ?_, fun h => ⟨Fin.ext (h 1), Fin.ext (h 2)⟩⟩
    have hv1 : siteCount 1 cA = siteCount 1 cB := congrArg Fin.val h1
    have hv2 : siteCount 2 cA = siteCount 2 cB := congrArg Fin.val h2
    fin_cases c
    · change siteCount 0 cA = siteCount 0 cB; omega
    · exact hv1
    · exact hv2
  by_cases h : nA 1 = nB 1 ∧ nA 2 = nB 2
  · rw [ite_eq_left h.1, ite_eq_left h.2, ite_eq_left (hiff.mp h)]
    norm_num
  · rw [ite_eq_right (fun hall => h (hiff.mpr hall))]
    by_cases h1 : nA 1 = nB 1
    · have h2 : nA 2 ≠ nB 2 := fun h2 => h ⟨h1, h2⟩
      rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

end PermAndPhaseCalculus

/-! ### 2. The rational `8`-template witness in `Strong³(A × A)` and its `N³_can(A × A)` identity -/

section StrongWitnessThree

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]

/-- Explicit enumeration of all `6` permutations of `Fin 3`. -/
def allPerm3 : Fin 6 → Equiv.Perm (Fin 3)
  | 0 => 1
  | 1 => Equiv.swap 0 1
  | 2 => Equiv.swap 0 2
  | 3 => Equiv.swap 1 2
  | 4 => Equiv.swap 0 1 * Equiv.swap 1 2
  | 5 => Equiv.swap 0 2 * Equiv.swap 1 2

private theorem allPerm3_bijective : Function.Bijective allPerm3 := by
  refine (Fintype.bijective_iff_injective_and_card allPerm3).mpr ⟨?_, ?_⟩
  · intro i j h
    have h0 := congrArg (fun π : Equiv.Perm (Fin 3) => π 0) h
    have h1 := congrArg (fun π : Equiv.Perm (Fin 3) => π 1) h
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert h0 h1; decide)
  · simp [Fintype.card_perm]
    decide

theorem sum_equivPerm_fin3 {M₀ : Type*} [AddCommMonoid M₀] (F : Equiv.Perm (Fin 3) → M₀) :
    (∑ τ : Equiv.Perm (Fin 3), F τ) =
      F (allPerm3 0) + F (allPerm3 1) + F (allPerm3 2) +
        F (allPerm3 3) + F (allPerm3 4) + F (allPerm3 5) := by
  rw [← Equiv.sum_comp (Equiv.ofBijective allPerm3 allPerm3_bijective)]
  simp only [Equiv.ofBijective_apply, Fin.sum_univ_six]

/-- Explicit `3 × 3` determinant polynomial over any commutative ring. -/
def det3Poly {R₀ : Type*} [CommRing R₀] (F : Fin 3 → Fin 3 → R₀) : R₀ :=
  F 0 0 * (F 1 1 * F 2 2 - F 1 2 * F 2 1) -
    F 0 1 * (F 1 0 * F 2 2 - F 1 2 * F 2 0) +
    F 0 2 * (F 1 0 * F 2 1 - F 1 1 * F 2 0)

theorem matrix_det_fin3_eq_det3Poly {R₀ : Type*} [CommRing R₀] (F : Fin 3 → Fin 3 → R₀) :
    Matrix.det (fun i j : Fin 3 => F i j) = det3Poly F := by
  change (Matrix.of F).det = det3Poly F
  rw [Matrix.det_fin_three]
  dsimp [det3Poly]
  ring

/-- Finset of all injective `3`-site embeddings `φ : Fin 3 → Fin g`. -/
def inj3Finset (g : ℕ) : Finset (Fin 3 → Fin g) :=
  Finset.univ.filter Function.Injective

/-- Perturbation parameter `t_g = 1 / (4 g)`. -/
def witnessParamT (g : ℕ) : ℝ := 1 / (4 * (g : ℝ))

/-- Skew-perturbed `3 × 3` diagonal block `T_t = diag(-2, [[1/2, t], [-t, 1/2]])`. -/
def matT (t : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0, 0 => -2
  | 1, 1 => 1 / 2
  | 1, 2 => t
  | 2, 1 => -t
  | 2, 2 => 1 / 2
  | _, _ => 0

/-- `3 × 3` identity function on `Fin 3` (pattern-matched for `O(1)` `dsimp` reduction). -/
def matI3 : Fin 3 → Fin 3 → ℝ
  | 0, 0 => 1
  | 1, 1 => 1
  | 2, 2 => 1
  | _, _ => 0

/-- Integer orthogonal `3 × 3` matrix `M₀ = [[1, 2, 2], [2, 1, -2], [2, -2, 1]]`
satisfying `M₀^T M₀ = 9 I₃`. -/
def matOrth3 : Fin 3 → Fin 3 → ℝ
  | 0, 0 => 1 | 0, 1 => 2  | 0, 2 => 2
  | 1, 0 => 2 | 1, 1 => 1  | 1, 2 => -2
  | 2, 0 => 2 | 2, 1 => -2 | 2, 2 => 1

/-- Matrix product `A * B` of two `Fin 3 → Fin 3 → ℝ` kernels. -/
def matMul3 (A B : Fin 3 → Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  fun r c => A r 0 * B 0 c + A r 1 * B 1 c + A r 2 * B 2 c

/-- Pure-hook `(2, 1)` template `L_hz` (`z₀ + z₁, w₀ + w₁, z₂`). -/
def tmplHz : Fin 2 → Fin 3 → Fin 3 → ℝ
  | 0, 0, 0 => 1 | 0, 0, 1 => 1 | 0, 2, 2 => 1
  | 1, 1, 0 => 1 | 1, 1, 1 => 1
  | _, _, _ => 0

/-- Pure-hook `(2, 1)` template `L_hw` (`z₀ + z₁, w₀ + w₁, w₂`). -/
def tmplHw : Fin 2 → Fin 3 → Fin 3 → ℝ
  | 0, 0, 0 => 1 | 0, 0, 1 => 1
  | 1, 1, 0 => 1 | 1, 1, 1 => 1 | 1, 2, 2 => 1
  | _, _, _ => 0

/-- Repeated-site template `L_dz` (`z₀, w₀, z₁`). -/
def tmplDz : Fin 2 → Fin 3 → Fin 3 → ℝ
  | 0, 0, 0 => 1 | 0, 2, 1 => 1
  | 1, 1, 0 => 1
  | _, _, _ => 0

/-- Repeated-site template `L_dw` (`z₀, w₀, w₁`). -/
def tmplDw : Fin 2 → Fin 3 → Fin 3 → ℝ
  | 0, 0, 0 => 1
  | 1, 1, 0 => 1 | 1, 2, 1 => 1
  | _, _, _ => 0

/-- The `8` real `3 × 6` templates parameterized directly by `t : ℝ` (pattern-matched on `(idx, p)`
for `O(1)` `dsimp` reduction). -/
def witnessTemplateAllT (t : ℝ) : Fin 8 → Fin 2 → Fin 3 → Fin 3 → ℝ
  | 0, 0 => matI3
  | 0, 1 => matT t
  | 1, 0 => matI3
  | 1, 1 => fun r c => -matT t r c
  | 2, 0 => matOrth3
  | 2, 1 => matMul3 (matT t) matOrth3
  | 3, 0 => matOrth3
  | 3, 1 => fun r c => -matMul3 (matT t) matOrth3 r c
  | 4, p => tmplHz p
  | 5, p => tmplHw p
  | 6, p => tmplDz p
  | 7, p => tmplDw p

/-- The `8` real `3 × 6` templates generating `strongWitness3`. -/
def witnessTemplate (g : ℕ) : Fin 8 → Fin 2 → Fin 3 → Fin 3 → ℝ :=
  witnessTemplateAllT (witnessParamT g)

/-- Strictly positive rational weights of the `8` templates for `g ≥ 3`. -/
def witnessWeight (g : ℕ) : Fin 8 → ℝ
  | 0 => 1 - 12 * (witnessParamT g) ^ 2
  | 1 => 1 - 12 * (witnessParamT g) ^ 2
  | 2 => 12 * (witnessParamT g) ^ 2 / 729
  | 3 => 12 * (witnessParamT g) ^ 2 / 729
  | 4 => 382 * (witnessParamT g) ^ 2 / 9
  | 5 => 4 * (witnessParamT g) ^ 2 * (16 * (witnessParamT g) ^ 4 + 40 * (witnessParamT g) ^ 2 + 7) / 9
  | 6 => (225 + 3092 * (witnessParamT g) ^ 2 - 1600 * (g : ℝ) * (witnessParamT g) ^ 2) /
      (9 * ((g : ℝ) - 2))
  | 7 => (225 + 1832 * (witnessParamT g) ^ 2 + 5264 * (witnessParamT g) ^ 4 +
      2048 * (witnessParamT g) ^ 6 -
      (g : ℝ) * (1600 * (witnessParamT g) ^ 2 + 2560 * (witnessParamT g) ^ 4 +
        1024 * (witnessParamT g) ^ 6)) / (36 * ((g : ℝ) - 2))

theorem witnessWeight_nonneg {g : ℕ} (hg : 3 ≤ g) (idx : Fin 8) :
    0 ≤ witnessWeight g idx := by
  have hgR : (3 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  have hg_pos : (0 : ℝ) < (g : ℝ) := by linarith
  have hg2_pos : (0 : ℝ) < (g : ℝ) - 2 := by linarith
  have ht_pos : 0 < witnessParamT g := by unfold witnessParamT; positivity
  have ht_le : witnessParamT g ≤ 1 / 12 := by
    unfold witnessParamT
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hgt2 : (g : ℝ) * (witnessParamT g) ^ 2 = 1 / (16 * (g : ℝ)) := by
    unfold witnessParamT; field_simp; ring
  have hgt2_le : (g : ℝ) * (witnessParamT g) ^ 2 ≤ 1 / 48 := by
    rw [hgt2, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have ht2_le : (witnessParamT g) ^ 2 ≤ 1 / 144 := by nlinarith
  have ht4_le : (witnessParamT g) ^ 4 ≤ 1 / 20736 := by nlinarith
  fin_cases idx <;> dsimp only [witnessWeight]
  · nlinarith
  · nlinarith
  · positivity
  · positivity
  · positivity
  · positivity
  · refine div_nonneg ?_ (by linarith)
    have h0 : 1600 * (g : ℝ) * (witnessParamT g) ^ 2 =
        1600 * ((g : ℝ) * (witnessParamT g) ^ 2) := by ring
    rw [h0]
    nlinarith [sq_nonneg (witnessParamT g)]
  · refine div_nonneg ?_ (by linarith)
    have h1 : (g : ℝ) * (1600 * (witnessParamT g) ^ 2 + 2560 * (witnessParamT g) ^ 4 +
        1024 * (witnessParamT g) ^ 6) =
        ((g : ℝ) * (witnessParamT g) ^ 2) *
          (1600 + 2560 * (witnessParamT g) ^ 2 + 1024 * (witnessParamT g) ^ 4) := by ring
    rw [h1]
    nlinarith [sq_nonneg (witnessParamT g), sq_nonneg ((witnessParamT g) ^ 2),
      sq_nonneg ((witnessParamT g) ^ 3)]

/-- Linear forms `ℓ₀, ℓ₁, ℓ₂ : (Fin 2 → V) →L[ℂ] ℂ` associated to a template `M`, a site
embedding `φ : Fin 3 → Fin g`, and a phase pair `p : Fin 4 × Fin 4`. -/
def templateLinearForms {g : ℕ} (u : Module.Basis (Fin g) ℂ V)
    (φ : Fin 3 → Fin g) (p : Fin 4 × Fin 4) (M : Fin 2 → Fin 3 → Fin 3 → ℝ) :
    Fin 3 → ((Fin 2 → V) →L[ℂ] ℂ) :=
  fun r =>
    ∑ q : Fin 2, ∑ c : Fin 3,
      (phaseVec p c * (M q r c : ℂ)) • coordProjCLM u 2 q (φ c)

/-- The `Strong³(A × A)` witness assembled from `witnessTemplate g` over `inj3Finset g` and
`Fin 4 × Fin 4`. -/
def strongWitness3
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    {g : ℕ} (u : Module.Basis (Fin g) ℂ V) :
    TorusDeRhamCohomology (powerLattice L 2) (2 * 3) :=
  ∑ idx : Fin 8,
    (witnessWeight g idx : ℂ) •
      ∑ φ ∈ inj3Finset g, ∑ p : Fin 4 × Fin 4,
        decomposableStrongClass (powerLattice L 2) 3
          (templateLinearForms u φ p (witnessTemplate g idx))

theorem strongWitness3_mem_strongPositive
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    {g : ℕ} (hg : 3 ≤ g) (u : Module.Basis (Fin g) ℂ V) :
    strongWitness3 L u ∈ StrongPositiveCone (powerLattice L 2) 3 := by
  unfold strongWitness3
  refine strongPositiveCone_sum (powerLattice L 2) 3 Finset.univ _ fun idx _ => ?_
  refine strongPositiveCone_real_smul (powerLattice L 2) 3 (witnessWeight_nonneg hg idx) ?_
  refine strongPositiveCone_sum (powerLattice L 2) 3 (inj3Finset g) _ fun φ _ => ?_
  refine strongPositiveCone_sum (powerLattice L 2) 3 Finset.univ _ fun p _ => ?_
  exact ⟨1, fun _ => 1, fun _ => templateLinearForms u φ p (witnessTemplate g idx),
    fun _ => zero_le_one, by rw [Fin.sum_univ_one]; simp⟩

/-- The target canonical codimension-`3` class `16 • Γ₀(t_g) ∈ N³_can(A × A)`. -/
def canonicalWitness3
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L) (g : ℕ) :
    TorusDeRhamCohomology (powerLattice L 2) (2 * 3) :=
  let t := witnessParamT g
  ((32 : ℝ) : ℂ) • canMonomial L R 3 3 0 +
    ((16 * (9 - 4 * t ^ 2) : ℝ) : ℂ) • canMonomial L R 3 2 1 +
    ((2 * (16 * t ^ 4 - 120 * t ^ 2 + 33) : ℝ) : ℂ) • canMonomial L R 3 1 2 +
    ((8 * (4 * t ^ 2 + 1) ^ 2 : ℝ) : ℂ) • canMonomial L R 3 0 3 +
    ((8 * (4 * t ^ 2 - 7) : ℝ) : ℂ) • canMonomial L R 3 1 0 +
    ((16 * (4 * t ^ 2 + 1) : ℝ) : ℂ) • canMonomial L R 3 0 1

theorem canonicalWitness3_mem_canonicalCycleSpace
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L) (g : ℕ) :
    canonicalWitness3 L R g ∈ CanonicalCycleSpace L R 2 3 := by
  unfold canonicalWitness3
  dsimp only
  refine canonicalCycleSpace_add L R 2 3 ?_
    (canonicalCycleSpace_real_smul L R 2 3 _ (canMonomial_mem_canonicalCycleSpace L R 3 0 1))
  refine canonicalCycleSpace_add L R 2 3 ?_
    (canonicalCycleSpace_real_smul L R 2 3 _ (canMonomial_mem_canonicalCycleSpace L R 3 1 0))
  refine canonicalCycleSpace_add L R 2 3 ?_
    (canonicalCycleSpace_real_smul L R 2 3 _ (canMonomial_mem_canonicalCycleSpace L R 3 0 3))
  refine canonicalCycleSpace_add L R 2 3 ?_
    (canonicalCycleSpace_real_smul L R 2 3 _ (canMonomial_mem_canonicalCycleSpace L R 3 1 2))
  exact canonicalCycleSpace_add L R 2 3
    (canonicalCycleSpace_real_smul L R 2 3 _ (canMonomial_mem_canonicalCycleSpace L R 3 3 0))
    (canonicalCycleSpace_real_smul L R 2 3 _ (canMonomial_mem_canonicalCycleSpace L R 3 2 1))

/-! #### Basis-triple contraction reduction for `strongWitness3` and `canonicalWitness3` -/

/-- Explicit pattern-matched `3`-tuple avoiding `Matrix.vecCons` simp overhead. -/
def vec3 {α : Type*} (x₀ x₁ x₂ : α) : Fin 3 → α
  | 0 => x₀
  | 1 => x₁
  | 2 => x₂

private theorem coordProjCLM_powerBasisVec {g : ℕ} (u : Module.Basis (Fin g) ℂ V)
    (q : Fin 2) (s : Fin g) (a : Fin 2 × Fin g) :
    coordProjCLM u 2 q s (powerBasisVec u a) = if q = a.1 ∧ s = a.2 then 1 else 0 := by
  change u.coord s ((Pi.single a.1 (u a.2) : Fin 2 → V) q) = _
  by_cases hq : q = a.1
  · subst hq
    simp only [Pi.single_eq_same, Module.Basis.coord_apply, Module.Basis.repr_self, true_and]
    by_cases hs : s = a.2
    · subst hs; simp
    · rw [ite_eq_right hs, Finsupp.single_eq_of_ne hs]
  · simp [hq]

private theorem templateLinearForms_powerBasisVec {g : ℕ} (u : Module.Basis (Fin g) ℂ V)
    (φ : Fin 3 → Fin g) (p : Fin 4 × Fin 4) (M : Fin 2 → Fin 3 → Fin 3 → ℝ)
    (r : Fin 3) (a : Fin 2 × Fin g) :
    templateLinearForms u φ p M r (powerBasisVec u a) =
      ∑ c : Fin 3, if φ c = a.2 then phaseVec p c * (M a.1 r c : ℂ) else 0 := by
  unfold templateLinearForms
  simp only [sum_apply, smul_apply, coordProjCLM_powerBasisVec, smul_eq_mul]
  rw [Finset.sum_eq_single a.1]
  · refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : φ c = a.2 <;> simp [hc]
  · intro q _ hq
    refine Finset.sum_eq_zero fun c _ => by simp [hq]
  · simp

private theorem det3Poly_scale_cols (ph : Fin 3 → ℂ) (F : Fin 3 → Fin 3 → ℝ) :
    det3Poly (fun r j : Fin 3 => ph j * (F r j : ℂ)) =
      (∏ j : Fin 3, ph j) * ((det3Poly F : ℝ) : ℂ) := by
  rw [Fin.prod_univ_three]
  dsimp [det3Poly]
  push_cast
  ring

private theorem det3Poly_zero_col {R₀ : Type*} [CommRing R₀]
    (F : Fin 3 → Fin 3 → R₀) (j₀ : Fin 3) (hz : ∀ r : Fin 3, F r j₀ = 0) :
    det3Poly F = 0 := by
  fin_cases j₀
  · have h0 : F 0 0 = 0 := hz 0; have h1 : F 1 0 = 0 := hz 1; have h2 : F 2 0 = 0 := hz 2
    dsimp only [det3Poly]; rw [h0, h1, h2]; ring
  · have h0 : F 0 1 = 0 := hz 0; have h1 : F 1 1 = 0 := hz 1; have h2 : F 2 1 = 0 := hz 2
    dsimp only [det3Poly]; rw [h0, h1, h2]; ring
  · have h0 : F 0 2 = 0 := hz 0; have h1 : F 1 2 = 0 := hz 1; have h2 : F 2 2 = 0 := hz 2
    dsimp only [det3Poly]; rw [h0, h1, h2]; ring

private theorem phaseAvg_decomposable_on_covered
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    {g : ℕ} (u : Module.Basis (Fin g) ℂ V)
    {φ : Fin 3 → Fin g} (hφ : Function.Injective φ)
    (M : Fin 2 → Fin 3 → Fin 3 → ℝ)
    (A B : Fin 3 → Fin 2 × Fin g) (cA cB : Fin 3 → Fin 3)
    (hcA : ∀ j : Fin 3, φ (cA j) = (A j).2) (hcB : ∀ j : Fin 3, φ (cB j) = (B j).2) :
    (∑ p : Fin 4 × Fin 4,
      iterPairContraction 3 (fun j => powerBasisVec u (A j)) (fun j => powerBasisVec u (B j))
        ((torusDeRhamEquiv (powerLattice L 2) (2 * 3)).symm
          (decomposableStrongClass (powerLattice L 2) 3 (templateLinearForms u φ p M)))) =
    (if ∀ c : Fin 3, siteCount c cA = siteCount c cB then (16 : ℂ) else 0) *
      (((det3Poly (fun r j => M (A j).1 r (cA j)) *
          det3Poly (fun r j => M (B j).1 r (cB j)) : ℝ)) : ℂ) := by
  have hevalA (p : Fin 4 × Fin 4) (r j : Fin 3) :
      templateLinearForms u φ p M r (powerBasisVec u (A j)) =
        phaseVec p (cA j) * (M (A j).1 r (cA j) : ℂ) := by
    rw [templateLinearForms_powerBasisVec, Finset.sum_eq_single (cA j)]
    · rw [ite_eq_left (hcA j)]
    · intro c _ hc
      exact ite_eq_right fun hEq => hc (hφ (hEq.trans (hcA j).symm))
    · simp
  have hevalB (p : Fin 4 × Fin 4) (r j : Fin 3) :
      templateLinearForms u φ p M r (powerBasisVec u (B j)) =
        phaseVec p (cB j) * (M (B j).1 r (cB j) : ℂ) := by
    rw [templateLinearForms_powerBasisVec, Finset.sum_eq_single (cB j)]
    · rw [ite_eq_left (hcB j)]
    · intro c _ hc
      exact ite_eq_right fun hEq => hc (hφ (hEq.trans (hcB j).symm))
    · simp
  have hterm (p : Fin 4 × Fin 4) :
      iterPairContraction 3 (fun j => powerBasisVec u (A j)) (fun j => powerBasisVec u (B j))
        ((torusDeRhamEquiv (powerLattice L 2) (2 * 3)).symm
          (decomposableStrongClass (powerLattice L 2) 3 (templateLinearForms u φ p M))) =
      (∏ j : Fin 3, starRingEnd ℂ (phaseVec p (cA j)) * phaseVec p (cB j)) *
        (((det3Poly (fun r j => M (A j).1 r (cA j)) *
            det3Poly (fun r j => M (B j).1 r (cB j)) : ℝ)) : ℂ) := by
    rw [decomposableStrongClass_covector (powerLattice L 2) 3 _, iterPairContraction_biWedge]
    change starRingEnd ℂ
        (Matrix.det (fun r j : Fin 3 => templateLinearForms u φ p M r (powerBasisVec u (A j)))) *
      Matrix.det (fun r j : Fin 3 => templateLinearForms u φ p M r (powerBasisVec u (B j))) = _
    rw [matrix_det_fin3_eq_det3Poly, matrix_det_fin3_eq_det3Poly]
    simp_rw [hevalA, hevalB]
    rw [det3Poly_scale_cols (fun j => phaseVec p (cA j)) (fun r j => M (A j).1 r (cA j)),
      det3Poly_scale_cols (fun j => phaseVec p (cB j)) (fun r j => M (B j).1 r (cB j)),
      map_mul, map_prod, Complex.conj_ofReal, Complex.ofReal_mul]
    rw [Finset.prod_mul_distrib]
    ring
  simp_rw [hterm, ← Finset.sum_mul, phaseAvg_eq]

private theorem phaseAvg_decomposable_eq_zero_of_uncovered
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    {g : ℕ} (u : Module.Basis (Fin g) ℂ V)
    (φ : Fin 3 → Fin g) (M : Fin 2 → Fin 3 → Fin 3 → ℝ)
    (A B : Fin 3 → Fin 2 × Fin g)
    (huncov : (∃ j : Fin 3, ∀ c : Fin 3, φ c ≠ (A j).2) ∨
      (∃ j : Fin 3, ∀ c : Fin 3, φ c ≠ (B j).2)) :
    (∑ p : Fin 4 × Fin 4,
      iterPairContraction 3 (fun j => powerBasisVec u (A j)) (fun j => powerBasisVec u (B j))
        ((torusDeRhamEquiv (powerLattice L 2) (2 * 3)).symm
          (decomposableStrongClass (powerLattice L 2) 3 (templateLinearForms u φ p M)))) = 0 := by
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [decomposableStrongClass_covector (powerLattice L 2) 3 _, iterPairContraction_biWedge]
  change starRingEnd ℂ
      (Matrix.det (fun r j : Fin 3 => templateLinearForms u φ p M r (powerBasisVec u (A j)))) *
    Matrix.det (fun r j : Fin 3 => templateLinearForms u φ p M r (powerBasisVec u (B j))) = 0
  rw [matrix_det_fin3_eq_det3Poly, matrix_det_fin3_eq_det3Poly]
  rcases huncov with ⟨j₀, hj₀⟩ | ⟨j₀, hj₀⟩
  · have hz : det3Poly (fun r j : Fin 3 =>
        templateLinearForms u φ p M r (powerBasisVec u (A j))) = 0 := by
      refine det3Poly_zero_col _ j₀ fun r => ?_
      rw [templateLinearForms_powerBasisVec]
      exact Finset.sum_eq_zero fun c _ => ite_eq_right (hj₀ c)
    rw [hz, map_zero, zero_mul]
  · have hz : det3Poly (fun r j : Fin 3 =>
        templateLinearForms u φ p M r (powerBasisVec u (B j))) = 0 := by
      refine det3Poly_zero_col _ j₀ fun r => ?_
      rw [templateLinearForms_powerBasisVec]
      exact Finset.sum_eq_zero fun c _ => ite_eq_right (hj₀ c)
    rw [hz, mul_zero]

/-- Local `{0, 1}` factor pairing of `canMonTuple L R a b n` on `(q₁, s₁)` and `(q₂, s₂)` when
`s₁ = s₂`. -/
def canLocalFactor (a b : ℕ) (n : Fin 3) (q₁ q₂ : Fin 2) : ℝ :=
  if n.1 < a then
    if q₁ = 0 ∧ q₂ = 0 then 1 else 0
  else if n.1 < a + b then
    if q₁ = 1 ∧ q₂ = 1 then 1 else 0
  else
    if q₁ ≠ q₂ then 1 else 0

omit [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] in
private theorem factorHerm_powerBasisVec {g : ℕ} (u : Module.Basis (Fin g) ℂ V)
    (x y : Fin 2 × Fin g) (p q : Fin 2) :
    factorHerm u (powerBasisVec u x p) (powerBasisVec u y q) =
      if p = x.1 ∧ q = y.1 ∧ x.2 = y.2 then 1 else 0 := by
  change factorHerm u ((Pi.single x.1 (u x.2) : Fin 2 → V) p)
    ((Pi.single y.1 (u y.2) : Fin 2 → V) q) = _
  by_cases hp : p = x.1
  · subst hp
    by_cases hq : q = y.1
    · subst hq
      simp [Pi.single_eq_same, factorHerm_basis]
    · simp [factorHerm_zero_right, hq]
  · simp [factorHerm_zero_left, hp]

private theorem h11Form_canMonTuple_powerBasisVec
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g : ℕ} (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u)
    (a b : ℕ) (n : Fin 3) (x y : Fin 2 × Fin g) :
    h11Form (powerLattice L 2) (canMonTuple L R (k := 3) a b n)
      (powerBasisVec u x) (powerBasisVec u y) =
      if x.2 = y.2 then (canLocalFactor a b n x.1 y.1 : ℂ) else 0 := by
  rcases x with ⟨px, sx⟩
  rcases y with ⟨py, sy⟩
  unfold canMonTuple
  by_cases hn1 : n.1 < a
  · rw [ite_eq_left hn1, h11Form_factorTheta L R u hu 2 0, factorHerm_powerBasisVec]
    by_cases hs : sx = sy
    · subst hs; fin_cases px <;> fin_cases py <;> simp [canLocalFactor, hn1]
    · simp [hs]
  · rw [ite_eq_right hn1]
    by_cases hn2 : n.1 < a + b
    · rw [ite_eq_left hn2, h11Form_factorTheta L R u hu 2 1, factorHerm_powerBasisVec]
      by_cases hs : sx = sy
      · subst hs; fin_cases px <;> fin_cases py <;> simp [canLocalFactor, hn1, hn2]
      · simp [hs]
    · rw [ite_eq_right hn2, h11Form_poincareCross L R u hu 2 0 1,
        factorHerm_powerBasisVec, factorHerm_powerBasisVec]
      by_cases hs : sx = sy
      · subst hs; fin_cases px <;> fin_cases py <;> simp [canLocalFactor, hn1, hn2]
      · simp [hs]

private theorem iterPairContraction_canMonomial_powerBasisVec
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g : ℕ} (hB : Nonempty (PrincipalMarking R (Fin g)))
    (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u)
    (a b : ℕ) (A B : Fin 3 → Fin 2 × Fin g) :
    iterPairContraction 3 (fun j => powerBasisVec u (A j)) (fun j => powerBasisVec u (B j))
      ((torusDeRhamEquiv (powerLattice L 2) (2 * 3)).symm (canMonomial L R 3 a b)) =
      ((∑ σ : Equiv.Perm (Fin 3), ∑ τ : Equiv.Perm (Fin 3),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) *
          ∏ n : Fin 3,
            (if (A (σ n)).2 = (B (τ n)).2 then
              canLocalFactor a b n (A (σ n)).1 (B (τ n)).1
            else 0) : ℝ) : ℂ) := by
  have hspan (n : Fin 3) : canMonTuple L R (k := 3) a b n ∈ elem11Span (powerLattice L 2) :=
    canonicalDivisor_mem_elem11Span L R hB (canMonTuple_mem_canonicalDivisorSpace L R a b n)
  unfold canMonomial
  rw [iterPairContraction_iterCup_of_elem11Span (powerLattice L 2) 3 _ hspan]
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [h11Form_canMonTuple_powerBasisVec L R u hu a b, zsmul_eq_mul]
  push_cast
  have hprod :
      (∏ n : Fin 3,
        (if (A (σ n)).2 = (B (τ n)).2 then (canLocalFactor a b n (A (σ n)).1 (B (τ n)).1 : ℂ)
        else 0)) =
      ∏ n : Fin 3,
        (((if (A (σ n)).2 = (B (τ n)).2 then canLocalFactor a b n (A (σ n)).1 (B (τ n)).1
          else 0 : ℝ)) : ℂ) := by
    refine Finset.prod_congr rfl fun n _ => ?_
    by_cases h : (A (σ n)).2 = (B (τ n)).2 <;> simp [h]
  rw [hprod]
  ring

private theorem strongWitness3_eq_zero_of_siteCount_mismatch
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    {g : ℕ} (u : Module.Basis (Fin g) ℂ V)
    (A B : Fin 3 → Fin 2 × Fin g)
    (hmis : ¬(∀ s : Fin g, siteCount s (Prod.snd ∘ A) = siteCount s (Prod.snd ∘ B))) :
    iterPairContraction 3 (fun j => powerBasisVec u (A j)) (fun j => powerBasisVec u (B j))
      ((torusDeRhamEquiv (powerLattice L 2) (2 * 3)).symm (strongWitness3 L u)) = 0 := by
  unfold strongWitness3
  rw [map_sum, iterPairContraction_sum]
  refine Finset.sum_eq_zero fun idx _ => ?_
  rw [LinearEquiv.map_smul, iterPairContraction_csmul, map_sum, iterPairContraction_sum]
  suffices hφ0 :
      (∑ φ ∈ inj3Finset g,
        iterPairContraction 3 (fun j => powerBasisVec u (A j)) (fun j => powerBasisVec u (B j))
          ((torusDeRhamEquiv (powerLattice L 2) (2 * 3)).symm
            (∑ p : Fin 4 × Fin 4,
              decomposableStrongClass (powerLattice L 2) 3
                (templateLinearForms u φ p (witnessTemplate g idx))))) = 0 by
    rw [hφ0, mul_zero]
  refine Finset.sum_eq_zero fun φ hφ => ?_
  rw [map_sum, iterPairContraction_sum]
  have hφ_inj : Function.Injective φ := (Finset.mem_filter.mp hφ).2
  by_cases hcov : (∀ j : Fin 3, ∃ c : Fin 3, φ c = (A j).2) ∧
      (∀ j : Fin 3, ∃ c : Fin 3, φ c = (B j).2)
  · choose cA hcA using hcov.1
    choose cB hcB using hcov.2
    rw [phaseAvg_decomposable_on_covered L u hφ_inj _ A B cA cB hcA hcB]
    have hnot : ¬(∀ c : Fin 3, siteCount c cA = siteCount c cB) := by
      intro hall
      apply hmis
      intro s
      by_cases hs : ∃ c : Fin 3, φ c = s
      · obtain ⟨c, rfl⟩ := hs
        have hEqA : siteCount (φ c) (Prod.snd ∘ A) = siteCount c cA := by
          unfold siteCount
          congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Function.comp_apply]
          exact ⟨fun h => hφ_inj ((hcA j).trans h), fun h => by rw [← h, hcA j]⟩
        have hEqB : siteCount (φ c) (Prod.snd ∘ B) = siteCount c cB := by
          unfold siteCount
          congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Function.comp_apply]
          exact ⟨fun h => hφ_inj ((hcB j).trans h), fun h => by rw [← h, hcB j]⟩
        rw [hEqA, hEqB, hall c]
      · push Not at hs
        have hA0 : siteCount s (Prod.snd ∘ A) = 0 := by
          unfold siteCount
          refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun j _ hEq => ?_)
          exact hs (cA j) ((hcA j).trans hEq)
        have hB0 : siteCount s (Prod.snd ∘ B) = 0 := by
          unfold siteCount
          refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun j _ hEq => ?_)
          exact hs (cB j) ((hcB j).trans hEq)
        rw [hA0, hB0]
    rw [ite_eq_right hnot, zero_mul]
  · have huncov : (∃ j : Fin 3, ∀ c : Fin 3, φ c ≠ (A j).2) ∨
        (∃ j : Fin 3, ∀ c : Fin 3, φ c ≠ (B j).2) := by
      by_contra hnone
      push Not at hnone
      exact hcov hnone
    exact phaseAvg_decomposable_eq_zero_of_uncovered L u φ _ A B huncov

private theorem canonicalWitness3_eq_zero_of_siteCount_mismatch
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g : ℕ} (hB : Nonempty (PrincipalMarking R (Fin g)))
    (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u)
    (A B : Fin 3 → Fin 2 × Fin g)
    (hmis : ¬(∀ s : Fin g, siteCount s (Prod.snd ∘ A) = siteCount s (Prod.snd ∘ B))) :
    iterPairContraction 3 (fun j => powerBasisVec u (A j)) (fun j => powerBasisVec u (B j))
      ((torusDeRhamEquiv (powerLattice L 2) (2 * 3)).symm (canonicalWitness3 L R g)) = 0 := by
  have hmon (a b : ℕ) :
      iterPairContraction 3 (fun j => powerBasisVec u (A j)) (fun j => powerBasisVec u (B j))
        ((torusDeRhamEquiv (powerLattice L 2) (2 * 3)).symm (canMonomial L R 3 a b)) = 0 := by
    rw [iterPairContraction_canMonomial_powerBasisVec L R hB u hu a b A B]
    suffices h0 :
        (∑ σ : Equiv.Perm (Fin 3), ∑ τ : Equiv.Perm (Fin 3),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) *
            ∏ n : Fin 3,
              (if (A (σ n)).2 = (B (τ n)).2 then
                canLocalFactor a b n (A (σ n)).1 (B (τ n)).1
              else 0)) = 0 by
      rw [h0, Complex.ofReal_zero]
    refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun τ _ => ?_
    have hex : ∃ n : Fin 3, (A (σ n)).2 ≠ (B (τ n)).2 := by
      by_contra hall
      push Not at hall
      apply hmis
      intro s
      unfold siteCount
      let e : Equiv.Perm (Fin 3) := τ * σ.symm
      refine Finset.card_bij (fun j _ => e j) ?_ ?_ ?_
      · intro j hj
        have hjEq : (A j).2 = s := (Finset.mem_filter.mp hj).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
        have h1 := hall (σ.symm j)
        simp only [Equiv.apply_symm_apply] at h1
        change (B (τ (σ.symm j))).2 = s
        rw [← h1, hjEq]
      · intro j₁ _ j₂ _ h; exact e.injective h
      · intro j hj
        have hjEq : (B j).2 = s := (Finset.mem_filter.mp hj).2
        refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
        change (A (σ (τ.symm j))).2 = s
        rw [hall (τ.symm j), Equiv.apply_symm_apply, hjEq]
    obtain ⟨n₀, hn₀⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ n₀) (ite_eq_right hn₀), mul_zero]
  unfold canonicalWitness3
  dsimp only
  simp only [map_add, LinearEquiv.map_smul, iterPairContraction_add, iterPairContraction_csmul,
    hmon, mul_zero, add_zero]

/-! #### Config A (`3` distinct aligned sites) and Config B (`2` distinct sites, `(2, 1)` split) -/

private inductive B2 | b0 | b1
private inductive B3 | c0 | c1 | c2
private inductive P6 | p0 | p1 | p2 | p3 | p4 | p5

private def fin2ToB2 : Fin 2 → B2
  | ⟨0, _⟩ => .b0
  | _ => .b1

private def b3ToFin3 : B3 → Fin 3
  | .c0 => ⟨0, by decide⟩
  | .c1 => ⟨1, by decide⟩
  | .c2 => ⟨2, by decide⟩

private def fin3ToB3 : Fin 3 → B3
  | ⟨0, _⟩ => .c0
  | ⟨1, _⟩ => .c1
  | _ => .c2

private def vec3B {α : Type*} (x₀ x₁ x₂ : α) : B3 → α
  | .c0 => x₀
  | .c1 => x₁
  | .c2 => x₂

private def det3B (F : B3 → B3 → ℝ) : ℝ :=
  F .c0 .c0 * (F .c1 .c1 * F .c2 .c2 - F .c1 .c2 * F .c2 .c1) -
    F .c0 .c1 * (F .c1 .c0 * F .c2 .c2 - F .c1 .c2 * F .c2 .c0) +
    F .c0 .c2 * (F .c1 .c0 * F .c2 .c1 - F .c1 .c1 * F .c2 .c0)

private theorem det3Poly_eq_det3B (F : Fin 3 → Fin 3 → ℝ) :
    det3Poly F = det3B (fun r c => F (b3ToFin3 r) (b3ToFin3 c)) := rfl

private def perm3B : P6 → B3 → B3
  | .p0, j => j
  | .p1, .c0 => .c1 | .p1, .c1 => .c0 | .p1, .c2 => .c2
  | .p2, .c0 => .c2 | .p2, .c1 => .c1 | .p2, .c2 => .c0
  | .p3, .c0 => .c0 | .p3, .c1 => .c2 | .p3, .c2 => .c1
  | .p4, .c0 => .c1 | .p4, .c1 => .c2 | .p4, .c2 => .c0
  | .p5, .c0 => .c2 | .p5, .c1 => .c0 | .p5, .c2 => .c1

private def signP6 : P6 → ℝ
  | .p0 => 1 | .p1 => -1 | .p2 => -1 | .p3 => -1 | .p4 => 1 | .p5 => 1

private def fin6ToP6 : Fin 6 → P6
  | ⟨0, _⟩ => .p0 | ⟨1, _⟩ => .p1 | ⟨2, _⟩ => .p2
  | ⟨3, _⟩ => .p3 | ⟨4, _⟩ => .p4 | _ => .p5

private def sumP6 (f : P6 → ℝ) : ℝ :=
  f .p0 + f .p1 + f .p2 + f .p3 + f .p4 + f .p5

private theorem sum_fin6_eq_sumP6 (f : P6 → ℝ) :
    (∑ r : Fin 6, f (fin6ToP6 r)) = sumP6 f := by
  rw [Fin.sum_univ_six]; rfl

private theorem allPerm3_b3_eq (r : Fin 6) (j : B3) :
    allPerm3 r (b3ToFin3 j) = b3ToFin3 (perm3B (fin6ToP6 r) j) := by
  fin_cases r <;> cases j <;> decide

private def matT_B (t : ℝ) : B3 → B3 → ℝ
  | .c0, .c0 => -2
  | .c1, .c1 => 1 / 2
  | .c1, .c2 => t
  | .c2, .c1 => -t
  | .c2, .c2 => 1 / 2
  | _, _ => 0

private def matI3_B : B3 → B3 → ℝ
  | .c0, .c0 => 1
  | .c1, .c1 => 1
  | .c2, .c2 => 1
  | _, _ => 0

private def matOrth3_B : B3 → B3 → ℝ
  | .c0, .c0 => 1 | .c0, .c1 => 2  | .c0, .c2 => 2
  | .c1, .c0 => 2 | .c1, .c1 => 1  | .c1, .c2 => -2
  | .c2, .c0 => 2 | .c2, .c1 => -2 | .c2, .c2 => 1

private def matMul3_B (A B : B3 → B3 → ℝ) : B3 → B3 → ℝ :=
  fun r c => A r .c0 * B .c0 c + A r .c1 * B .c1 c + A r .c2 * B .c2 c

private def tmplHz_B : B2 → B3 → B3 → ℝ
  | .b0, .c0, .c0 => 1 | .b0, .c0, .c1 => 1 | .b0, .c2, .c2 => 1
  | .b1, .c1, .c0 => 1 | .b1, .c1, .c1 => 1
  | _, _, _ => 0

private def tmplHw_B : B2 → B3 → B3 → ℝ
  | .b0, .c0, .c0 => 1 | .b0, .c0, .c1 => 1
  | .b1, .c1, .c0 => 1 | .b1, .c1, .c1 => 1 | .b1, .c2, .c2 => 1
  | _, _, _ => 0

private def tmplDz_B : B2 → B3 → B3 → ℝ
  | .b0, .c0, .c0 => 1 | .b0, .c2, .c1 => 1
  | .b1, .c1, .c0 => 1
  | _, _, _ => 0

private def tmplDw_B : B2 → B3 → B3 → ℝ
  | .b0, .c0, .c0 => 1
  | .b1, .c1, .c0 => 1 | .b1, .c2, .c1 => 1
  | _, _, _ => 0

private inductive T8 | t0 | t1 | t2 | t3 | t4 | t5 | t6 | t7

private def fin8ToT8 : Fin 8 → T8
  | ⟨0, _⟩ => .t0 | ⟨1, _⟩ => .t1 | ⟨2, _⟩ => .t2 | ⟨3, _⟩ => .t3
  | ⟨4, _⟩ => .t4 | ⟨5, _⟩ => .t5 | ⟨6, _⟩ => .t6 | _ => .t7

private def tmpl8B (t : ℝ) : T8 → B2 → B3 → B3 → ℝ
  | .t0, .b0 => matI3_B
  | .t0, .b1 => matT_B t
  | .t1, .b0 => matI3_B
  | .t1, .b1 => fun r c => -matT_B t r c
  | .t2, .b0 => matOrth3_B
  | .t2, .b1 => matMul3_B (matT_B t) matOrth3_B
  | .t3, .b0 => matOrth3_B
  | .t3, .b1 => fun r c => -matMul3_B (matT_B t) matOrth3_B r c
  | .t4, p => tmplHz_B p
  | .t5, p => tmplHw_B p
  | .t6, p => tmplDz_B p
  | .t7, p => tmplDw_B p

private theorem witnessTemplateAllT_b_eq (t : ℝ) (idx : Fin 8) (p : Fin 2) (r c : B3) :
    witnessTemplateAllT t idx p (b3ToFin3 r) (b3ToFin3 c) =
      tmpl8B t (fin8ToT8 idx) (fin2ToB2 p) r c := by
  fin_cases idx <;> fin_cases p <;> cases r <;> cases c <;> rfl

private def ez00B : B2 → B2 → ℝ
  | .b0, .b0 => 1
  | _, _ => 0

private def ez11B : B2 → B2 → ℝ
  | .b1, .b1 => 1
  | _, _ => 0

private def ecrossB : B2 → B2 → ℝ
  | .b0, .b1 => 1
  | .b1, .b0 => 1
  | _, _ => 0

private inductive M6 | m0 | m1 | m2 | m3 | m4 | m5

private def canMonFactorB : M6 → B3 → B2 → B2 → ℝ
  | .m0, _ => ez00B
  | .m1, .c0 => ez00B | .m1, .c1 => ez00B | .m1, .c2 => ez11B
  | .m2, .c0 => ez00B | .m2, .c1 => ez11B | .m2, .c2 => ez11B
  | .m3, _ => ez11B
  | .m4, .c0 => ez00B | .m4, .c1 => ecrossB | .m4, .c2 => ecrossB
  | .m5, .c0 => ez11B | .m5, .c1 => ecrossB | .m5, .c2 => ecrossB

private theorem canLocalFactor_b_eq (j : B3) (q₁ q₂ : Fin 2) :
    canLocalFactor 3 0 (b3ToFin3 j) q₁ q₂ = canMonFactorB .m0 j (fin2ToB2 q₁) (fin2ToB2 q₂) ∧
    canLocalFactor 2 1 (b3ToFin3 j) q₁ q₂ = canMonFactorB .m1 j (fin2ToB2 q₁) (fin2ToB2 q₂) ∧
    canLocalFactor 1 2 (b3ToFin3 j) q₁ q₂ = canMonFactorB .m2 j (fin2ToB2 q₁) (fin2ToB2 q₂) ∧
    canLocalFactor 0 3 (b3ToFin3 j) q₁ q₂ = canMonFactorB .m3 j (fin2ToB2 q₁) (fin2ToB2 q₂) ∧
    canLocalFactor 1 0 (b3ToFin3 j) q₁ q₂ = canMonFactorB .m4 j (fin2ToB2 q₁) (fin2ToB2 q₂) ∧
    canLocalFactor 0 1 (b3ToFin3 j) q₁ q₂ = canMonFactorB .m5 j (fin2ToB2 q₁) (fin2ToB2 q₂) := by
  have hf0 : fin2ToB2 0 = .b0 := rfl
  have hf1 : fin2ToB2 1 = .b1 := rfl
  cases j <;> fin_cases q₁ <;> fin_cases q₂ <;>
    simp [b3ToFin3, hf0, hf1, canLocalFactor, canMonFactorB, ez00B, ez11B, ecrossB]

private def witnessTemplateActiveA (t : ℝ) : Fin 6 → Fin 2 → Fin 3 → Fin 3 → ℝ
  | 0, 0 => matI3
  | 0, 1 => matT t
  | 1, 0 => matI3
  | 1, 1 => fun r c => -matT t r c
  | 2, 0 => matOrth3
  | 2, 1 => matMul3 (matT t) matOrth3
  | 3, 0 => matOrth3
  | 3, 1 => fun r c => -matMul3 (matT t) matOrth3 r c
  | 4, p => tmplHz p
  | 5, p => tmplHw p

private def witnessWeightActiveA (t : ℝ) : Fin 6 → ℝ
  | 0 => 1 - 12 * t ^ 2
  | 1 => 1 - 12 * t ^ 2
  | 2 => 12 * t ^ 2 / 729
  | 3 => 12 * t ^ 2 / 729
  | 4 => 382 * t ^ 2 / 9
  | 5 => 4 * t ^ 2 * (16 * t ^ 4 + 40 * t ^ 2 + 7) / 9

private theorem det3Poly_tmplDz_perm_eq_zero (pA : Fin 3 → Fin 2) (τ : Equiv.Perm (Fin 3)) :
    det3Poly (fun r j => tmplDz (pA j) r (τ j)) = 0 := by
  refine det3Poly_zero_col _ (τ.symm 2) fun r => ?_
  rw [Equiv.apply_symm_apply]
  generalize pA (τ.symm 2) = q
  fin_cases q <;> fin_cases r <;> rfl

private theorem det3Poly_tmplDw_perm_eq_zero (pA : Fin 3 → Fin 2) (τ : Equiv.Perm (Fin 3)) :
    det3Poly (fun r j => tmplDw (pA j) r (τ j)) = 0 := by
  refine det3Poly_zero_col _ (τ.symm 2) fun r => ?_
  rw [Equiv.apply_symm_apply]
  generalize pA (τ.symm 2) = q
  fin_cases q <;> fin_cases r <;> rfl

/-- Per-template `S₃`-summed determinant pairing on `3` distinct aligned sites (`8 × 8` values
per template, evaluated quickly via explicit `vec3` pattern matching). -/
private def tmplPairSumA (M : Fin 2 → Fin 3 → Fin 3 → ℝ) (pA pB : Fin 3 → Fin 2) : ℝ :=
  ∑ r : Fin 6,
    det3Poly (fun i j => M (pA j) i (allPerm3 r j)) *
      det3Poly (fun i j => M (pB j) i (allPerm3 r j))

private def canMonSumA (a b : ℕ) (pA pB : Fin 3 → Fin 2) : ℝ :=
  ∑ r : Fin 6,
    canLocalFactor a b 0 (pA (allPerm3 r 0)) (pB (allPerm3 r 0)) *
      canLocalFactor a b 1 (pA (allPerm3 r 1)) (pB (allPerm3 r 1)) *
      canLocalFactor a b 2 (pA (allPerm3 r 2)) (pB (allPerm3 r 2))

private def tmplPairSumAB (M : B2 → B3 → B3 → ℝ) (pA pB : B3 → B2) : ℝ :=
  sumP6 fun r =>
    det3B (fun i j => M (pA j) i (perm3B r j)) *
      det3B (fun i j => M (pB j) i (perm3B r j))

private def canMonSumAB (m : M6) (pA pB : B3 → B2) : ℝ :=
  sumP6 fun r =>
    canMonFactorB m .c0 (pA (perm3B r .c0)) (pB (perm3B r .c0)) *
      canMonFactorB m .c1 (pA (perm3B r .c1)) (pB (perm3B r .c1)) *
      canMonFactorB m .c2 (pA (perm3B r .c2)) (pB (perm3B r .c2))

private def lhsConfigAB (t : ℝ) (pA pB : B3 → B2) : ℝ :=
  (1 - 12 * t ^ 2) * (16 * tmplPairSumAB (tmpl8B t .t0) pA pB) +
    (1 - 12 * t ^ 2) * (16 * tmplPairSumAB (tmpl8B t .t1) pA pB) +
    (12 * t ^ 2 / 729) * (16 * tmplPairSumAB (tmpl8B t .t2) pA pB) +
    (12 * t ^ 2 / 729) * (16 * tmplPairSumAB (tmpl8B t .t3) pA pB) +
    (382 * t ^ 2 / 9) * (16 * tmplPairSumAB (tmpl8B t .t4) pA pB) +
    (4 * t ^ 2 * (16 * t ^ 4 + 40 * t ^ 2 + 7) / 9) *
      (16 * tmplPairSumAB (tmpl8B t .t5) pA pB)

private def rhsConfigAB (t : ℝ) (pA pB : B3 → B2) : ℝ :=
  32 * canMonSumAB .m0 pA pB +
    16 * (9 - 4 * t ^ 2) * canMonSumAB .m1 pA pB +
    2 * (16 * t ^ 4 - 120 * t ^ 2 + 33) * canMonSumAB .m2 pA pB +
    8 * (4 * t ^ 2 + 1) ^ 2 * canMonSumAB .m3 pA pB +
    8 * (4 * t ^ 2 - 7) * canMonSumAB .m4 pA pB +
    16 * (4 * t ^ 2 + 1) * canMonSumAB .m5 pA pB

private theorem configA_poly_B00 (t : ℝ) (pA2 pB0 pB1 pB2 : B2) :
    lhsConfigAB t (vec3B .b0 .b0 pA2) (vec3B pB0 pB1 pB2) =
      rhsConfigAB t (vec3B .b0 .b0 pA2) (vec3B pB0 pB1 pB2) := by
  cases pA2 <;> cases pB0 <;> cases pB1 <;> cases pB2 <;>
    (dsimp only [lhsConfigAB, rhsConfigAB, tmplPairSumAB, canMonSumAB, sumP6, det3B,
       tmpl8B, matMul3_B, matI3_B, matT_B, matOrth3_B, tmplHz_B, tmplHw_B,
       canMonFactorB, ez00B, ez11B, ecrossB, perm3B, vec3B]
     ring)

private theorem configA_poly_B01 (t : ℝ) (pA2 pB0 pB1 pB2 : B2) :
    lhsConfigAB t (vec3B .b0 .b1 pA2) (vec3B pB0 pB1 pB2) =
      rhsConfigAB t (vec3B .b0 .b1 pA2) (vec3B pB0 pB1 pB2) := by
  cases pA2 <;> cases pB0 <;> cases pB1 <;> cases pB2 <;>
    (dsimp only [lhsConfigAB, rhsConfigAB, tmplPairSumAB, canMonSumAB, sumP6, det3B,
       tmpl8B, matMul3_B, matI3_B, matT_B, matOrth3_B, tmplHz_B, tmplHw_B,
       canMonFactorB, ez00B, ez11B, ecrossB, perm3B, vec3B]
     ring)

private theorem configA_poly_B10 (t : ℝ) (pA2 pB0 pB1 pB2 : B2) :
    lhsConfigAB t (vec3B .b1 .b0 pA2) (vec3B pB0 pB1 pB2) =
      rhsConfigAB t (vec3B .b1 .b0 pA2) (vec3B pB0 pB1 pB2) := by
  cases pA2 <;> cases pB0 <;> cases pB1 <;> cases pB2 <;>
    (dsimp only [lhsConfigAB, rhsConfigAB, tmplPairSumAB, canMonSumAB, sumP6, det3B,
       tmpl8B, matMul3_B, matI3_B, matT_B, matOrth3_B, tmplHz_B, tmplHw_B,
       canMonFactorB, ez00B, ez11B, ecrossB, perm3B, vec3B]
     ring)

private theorem configA_poly_B11 (t : ℝ) (pA2 pB0 pB1 pB2 : B2) :
    lhsConfigAB t (vec3B .b1 .b1 pA2) (vec3B pB0 pB1 pB2) =
      rhsConfigAB t (vec3B .b1 .b1 pA2) (vec3B pB0 pB1 pB2) := by
  cases pA2 <;> cases pB0 <;> cases pB1 <;> cases pB2 <;>
    (dsimp only [lhsConfigAB, rhsConfigAB, tmplPairSumAB, canMonSumAB, sumP6, det3B,
       tmpl8B, matMul3_B, matI3_B, matT_B, matOrth3_B, tmplHz_B, tmplHw_B,
       canMonFactorB, ez00B, ez11B, ecrossB, perm3B, vec3B]
     ring)

private theorem vec3_fin2ToB2 (x₀ x₁ x₂ : Fin 2) (j : B3) :
    fin2ToB2 (vec3 x₀ x₁ x₂ (b3ToFin3 j)) =
      vec3B (fin2ToB2 x₀) (fin2ToB2 x₁) (fin2ToB2 x₂) j := by
  cases j <;> rfl

private theorem witnessActiveA_to_allT (t : ℝ) :
    witnessTemplateActiveA t 0 = witnessTemplateAllT t 0 ∧
    witnessTemplateActiveA t 1 = witnessTemplateAllT t 1 ∧
    witnessTemplateActiveA t 2 = witnessTemplateAllT t 2 ∧
    witnessTemplateActiveA t 3 = witnessTemplateAllT t 3 ∧
    witnessTemplateActiveA t 4 = witnessTemplateAllT t 4 ∧
    witnessTemplateActiveA t 5 = witnessTemplateAllT t 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (ext p r c; fin_cases p <;> rfl)

private theorem witnessWeightActiveA_vals (t : ℝ) :
    witnessWeightActiveA t 0 = 1 - 12 * t ^ 2 ∧
    witnessWeightActiveA t 1 = 1 - 12 * t ^ 2 ∧
    witnessWeightActiveA t 2 = 12 * t ^ 2 / 729 ∧
    witnessWeightActiveA t 3 = 12 * t ^ 2 / 729 ∧
    witnessWeightActiveA t 4 = 382 * t ^ 2 / 9 ∧
    witnessWeightActiveA t 5 = 4 * t ^ 2 * (16 * t ^ 4 + 40 * t ^ 2 + 7) / 9 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem tmplPairSumA_eq_B (t : ℝ) (idx : Fin 8) (pA0 pA1 pA2 pB0 pB1 pB2 : Fin 2) :
    tmplPairSumA (witnessTemplateAllT t idx) (vec3 pA0 pA1 pA2) (vec3 pB0 pB1 pB2) =
      tmplPairSumAB (tmpl8B t (fin8ToT8 idx))
        (vec3B (fin2ToB2 pA0) (fin2ToB2 pA1) (fin2ToB2 pA2))
        (vec3B (fin2ToB2 pB0) (fin2ToB2 pB1) (fin2ToB2 pB2)) := by
  unfold tmplPairSumA tmplPairSumAB
  rw [← sum_fin6_eq_sumP6]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [det3Poly_eq_det3B, det3Poly_eq_det3B]
  congr 1 <;>
    (congr 1; funext i j
     rw [allPerm3_b3_eq r j, witnessTemplateAllT_b_eq, vec3_fin2ToB2])

private theorem canMonSumA_eq_B (pA0 pA1 pA2 pB0 pB1 pB2 : Fin 2) :
    let pA := vec3 pA0 pA1 pA2
    let pB := vec3 pB0 pB1 pB2
    let pAB := vec3B (fin2ToB2 pA0) (fin2ToB2 pA1) (fin2ToB2 pA2)
    let pBB := vec3B (fin2ToB2 pB0) (fin2ToB2 pB1) (fin2ToB2 pB2)
    canMonSumA 3 0 pA pB = canMonSumAB .m0 pAB pBB ∧
    canMonSumA 2 1 pA pB = canMonSumAB .m1 pAB pBB ∧
    canMonSumA 1 2 pA pB = canMonSumAB .m2 pAB pBB ∧
    canMonSumA 0 3 pA pB = canMonSumAB .m3 pAB pBB ∧
    canMonSumA 1 0 pA pB = canMonSumAB .m4 pAB pBB ∧
    canMonSumA 0 1 pA pB = canMonSumAB .m5 pAB pBB := by
  dsimp only
  have h0 : (0 : Fin 3) = b3ToFin3 .c0 := rfl
  have h1 : (1 : Fin 3) = b3ToFin3 .c1 := rfl
  have h2 : (2 : Fin 3) = b3ToFin3 .c2 := rfl
  have hf (j : B3) (q₁ q₂ : Fin 2) := canLocalFactor_b_eq j q₁ q₂
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (unfold canMonSumA canMonSumAB
     rw [← sum_fin6_eq_sumP6]
     refine Finset.sum_congr rfl fun r _ => ?_
     rw [h0, h1, h2]
     simp only [allPerm3_b3_eq, (hf _ _ _).1, (hf _ _ _).2.1, (hf _ _ _).2.2.1,
       (hf _ _ _).2.2.2.1, (hf _ _ _).2.2.2.2.1, (hf _ _ _).2.2.2.2.2, vec3_fin2ToB2])

private theorem configA_local_poly_eq (t : ℝ) (pA0 pA1 pA2 pB0 pB1 pB2 : Fin 2) :
    let pA := vec3 pA0 pA1 pA2
    let pB := vec3 pB0 pB1 pB2
    (∑ idx : Fin 6,
      witnessWeightActiveA t idx * (16 * tmplPairSumA (witnessTemplateActiveA t idx) pA pB)) =
    32 * canMonSumA 3 0 pA pB +
      16 * (9 - 4 * t ^ 2) * canMonSumA 2 1 pA pB +
      2 * (16 * t ^ 4 - 120 * t ^ 2 + 33) * canMonSumA 1 2 pA pB +
      8 * (4 * t ^ 2 + 1) ^ 2 * canMonSumA 0 3 pA pB +
      8 * (4 * t ^ 2 - 7) * canMonSumA 1 0 pA pB +
      16 * (4 * t ^ 2 + 1) * canMonSumA 0 1 pA pB := by
  dsimp only
  have htEq := witnessActiveA_to_allT t
  have hwEq := witnessWeightActiveA_vals t
  have hc := canMonSumA_eq_B pA0 pA1 pA2 pB0 pB1 pB2
  dsimp only at hc
  rw [Fin.sum_univ_six,
    htEq.1, htEq.2.1, htEq.2.2.1, htEq.2.2.2.1, htEq.2.2.2.2.1, htEq.2.2.2.2.2,
    hwEq.1, hwEq.2.1, hwEq.2.2.1, hwEq.2.2.2.1, hwEq.2.2.2.2.1, hwEq.2.2.2.2.2,
    tmplPairSumA_eq_B, tmplPairSumA_eq_B, tmplPairSumA_eq_B,
    tmplPairSumA_eq_B, tmplPairSumA_eq_B, tmplPairSumA_eq_B,
    hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2]
  have hfin8 :
      fin8ToT8 0 = .t0 ∧ fin8ToT8 1 = .t1 ∧ fin8ToT8 2 = .t2 ∧
      fin8ToT8 3 = .t3 ∧ fin8ToT8 4 = .t4 ∧ fin8ToT8 5 = .t5 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [hfin8.1, hfin8.2.1, hfin8.2.2.1, hfin8.2.2.2.1, hfin8.2.2.2.2.1, hfin8.2.2.2.2.2]
  change lhsConfigAB t (vec3B (fin2ToB2 pA0) (fin2ToB2 pA1) (fin2ToB2 pA2))
      (vec3B (fin2ToB2 pB0) (fin2ToB2 pB1) (fin2ToB2 pB2)) =
    rhsConfigAB t (vec3B (fin2ToB2 pA0) (fin2ToB2 pA1) (fin2ToB2 pA2))
      (vec3B (fin2ToB2 pB0) (fin2ToB2 pB1) (fin2ToB2 pB2))
  generalize fin2ToB2 pA0 = q0
  generalize fin2ToB2 pA1 = q1
  cases q0 <;> cases q1
  · exact configA_poly_B00 t _ _ _ _
  · exact configA_poly_B01 t _ _ _ _
  · exact configA_poly_B10 t _ _ _ _
  · exact configA_poly_B11 t _ _ _ _

private theorem configA_contraction_eq
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g : ℕ} (hB : Nonempty (PrincipalMarking R (Fin g)))
    (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u)
    (pA pB : Fin 3 → Fin 2) {s : Fin 3 → Fin g} (hs : Function.Injective s) :
    let A : Fin 3 → Fin 2 × Fin g := fun j => (pA j, s j)
    let B : Fin 3 → Fin 2 × Fin g := fun j => (pB j, s j)
    iterPairContraction 3 (fun j => powerBasisVec u (A j)) (fun j => powerBasisVec u (B j))
      ((torusDeRhamEquiv (powerLattice L 2) (2 * 3)).symm (strongWitness3 L u)) =
    iterPairContraction 3 (fun j => powerBasisVec u (A j)) (fun j => powerBasisVec u (B j))
      ((torusDeRhamEquiv (powerLattice L 2) (2 * 3)).symm (canonicalWitness3 L R g)) := by
  intro A B
  let embA (τ : Equiv.Perm (Fin 3)) : Fin 3 → Fin g := s ∘ τ.symm
  have hembA_mem (τ : Equiv.Perm (Fin 3)) : embA τ ∈ inj3Finset g := by
    simp only [inj3Finset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hs.comp τ.symm.injective
  have hembA_inj : Function.Injective embA := by
    intro τ₁ τ₂ hEq
    have hsymm : τ₁.symm = τ₂.symm := Equiv.ext fun c => hs (congrFun hEq c)
    exact Equiv.symm_bijective.injective hsymm
  have hstrong_idx (M : Fin 2 → Fin 3 → Fin 3 → ℝ) :
      (∑ φ ∈ inj3Finset g, ∑ p : Fin 4 × Fin 4,
        iterPairContraction 3 (fun j => powerBasisVec u (A j)) (fun j => powerBasisVec u (B j))
          ((torusDeRhamEquiv (powerLattice L 2) (2 * 3)).symm
            (decomposableStrongClass (powerLattice L 2) 3 (templateLinearForms u φ p M)))) =
      ((16 * tmplPairSumA M pA pB : ℝ) : ℂ) := by
    have hsub : Finset.univ.image embA ⊆ inj3Finset g := by
      intro φ hφ
      obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp hφ
      exact hembA_mem τ
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun τ₁ _ τ₂ _ h => hembA_inj h)]
      have hper (τ : Equiv.Perm (Fin 3)) :
          (∑ p : Fin 4 × Fin 4,
            iterPairContraction 3 (fun j => powerBasisVec u (A j)) (fun j => powerBasisVec u (B j))
              ((torusDeRhamEquiv (powerLattice L 2) (2 * 3)).symm
                (decomposableStrongClass (powerLattice L 2) 3
                  (templateLinearForms u (embA τ) p M)))) =
          ((16 * (det3Poly (fun r j => M (pA j) r (τ j)) *
            det3Poly (fun r j => M (pB j) r (τ j))) : ℝ) : ℂ) := by
        rw [phaseAvg_decomposable_on_covered L u (hs.comp τ.symm.injective) M A B τ τ
          (fun j => by dsimp [embA, A]; simp) (fun j => by dsimp [embA, B]; simp)]
        dsimp only [A, B]
        simp
      simp_rw [hper, ← Complex.ofReal_sum, ← Finset.mul_sum]
      congr 2
      rw [sum_equivPerm_fin3]
      simp [tmplPairSumA, Fin.sum_univ_six, add_assoc]
    · intro φ hφ hnot
      refine phaseAvg_decomposable_eq_zero_of_uncovered L u φ M A B (Or.inl ?_)
      by_contra hall
      push Not at hall
      choose c hc using hall
      have hc_inj : Function.Injective c := fun j₁ j₂ h =>
        hs ((hc j₁).symm.trans ((congrArg φ h).trans (hc j₂)))
      let τ : Equiv.Perm (Fin 3) :=
        Equiv.ofBijective c ((Fintype.bijective_iff_injective_and_card c).mpr ⟨hc_inj, rfl⟩)
      refine hnot (Finset.mem_image.mpr ⟨τ, Finset.mem_univ τ, ?_⟩)
      funext x
      obtain ⟨j, rfl⟩ := τ.surjective x
      change s (τ.symm (τ j)) = φ (τ j)
      rw [Equiv.symm_apply_apply]
      exact (hc j).symm
  have hcan_mon (a b : ℕ) :
      iterPairContraction 3 (fun j => powerBasisVec u (A j)) (fun j => powerBasisVec u (B j))
        ((torusDeRhamEquiv (powerLattice L 2) (2 * 3)).symm (canMonomial L R 3 a b)) =
      ((canMonSumA a b pA pB : ℝ) : ℂ) := by
    rw [iterPairContraction_canMonomial_powerBasisVec L R hB u hu a b A B]
    congr 1
    have h1 :
        (∑ σ : Equiv.Perm (Fin 3), ∑ τ : Equiv.Perm (Fin 3),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) *
            ∏ n : Fin 3,
              (if (A (σ n)).2 = (B (τ n)).2 then
                canLocalFactor a b n (A (σ n)).1 (B (τ n)).1
              else 0)) =
        ∑ σ : Equiv.Perm (Fin 3),
          (canLocalFactor a b 0 (pA (σ 0)) (pB (σ 0)) *
            canLocalFactor a b 1 (pA (σ 1)) (pB (σ 1)) *
            canLocalFactor a b 2 (pA (σ 2)) (pB (σ 2))) := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.sum_eq_single σ]
      · have hsq : ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsq, one_mul, Fin.prod_univ_three]
        dsimp [A, B]
        simp [mul_assoc]
      · intro τ _ hτσ
        have hex : ∃ n : Fin 3, σ n ≠ τ n := by
          by_contra hall; push Not at hall; exact hτσ (Equiv.ext hall).symm
        obtain ⟨n₀, hn₀⟩ := hex
        have hne : (A (σ n₀)).2 ≠ (B (τ n₀)).2 := fun h => hn₀ (hs h)
        rw [Finset.prod_eq_zero (Finset.mem_univ n₀) (ite_eq_right hne), mul_zero]
      · simp
    rw [h1, sum_equivPerm_fin3]
    simp [canMonSumA, Fin.sum_univ_six, add_assoc]
  have hpA_vec : pA = vec3 (pA 0) (pA 1) (pA 2) := by ext j; fin_cases j <;> rfl
  have hpB_vec : pB = vec3 (pB 0) (pB 1) (pB 2) := by ext j; fin_cases j <;> rfl
  have hLHS :
      iterPairContraction 3 (fun j => powerBasisVec u (A j)) (fun j => powerBasisVec u (B j))
        ((torusDeRhamEquiv (powerLattice L 2) (2 * 3)).symm (strongWitness3 L u)) =
      ((∑ idx : Fin 6,
        witnessWeightActiveA (witnessParamT g) idx *
          (16 * tmplPairSumA (witnessTemplateActiveA (witnessParamT g) idx) pA pB) : ℝ) : ℂ) := by
    unfold strongWitness3
    rw [map_sum, iterPairContraction_sum]
    have hidx (idx : Fin 8) :
        iterPairContraction 3 (fun j => powerBasisVec u (A j)) (fun j => powerBasisVec u (B j))
          ((torusDeRhamEquiv (powerLattice L 2) (2 * 3)).symm
            ((witnessWeight g idx : ℂ) •
              ∑ φ ∈ inj3Finset g, ∑ p : Fin 4 × Fin 4,
                decomposableStrongClass (powerLattice L 2) 3
                  (templateLinearForms u φ p (witnessTemplate g idx)))) =
        ((witnessWeight g idx * (16 * tmplPairSumA (witnessTemplate g idx) pA pB) : ℝ) : ℂ) := by
      rw [LinearEquiv.map_smul, iterPairContraction_csmul, map_sum, iterPairContraction_sum]
      have hinner :
          (∑ φ ∈ inj3Finset g,
            iterPairContraction 3 (fun j => powerBasisVec u (A j)) (fun j => powerBasisVec u (B j))
              ((torusDeRhamEquiv (powerLattice L 2) (2 * 3)).symm
                (∑ p : Fin 4 × Fin 4,
                  decomposableStrongClass (powerLattice L 2) 3
                    (templateLinearForms u φ p (witnessTemplate g idx))))) =
          ((16 * tmplPairSumA (witnessTemplate g idx) pA pB : ℝ) : ℂ) := by
        simp_rw [map_sum, iterPairContraction_sum]
        exact hstrong_idx (witnessTemplate g idx)
      rw [hinner]
      push_cast
      ring
    simp_rw [hidx]
    have h6 : tmplPairSumA (witnessTemplate g 6) pA pB = 0 := by
      unfold tmplPairSumA
      refine Finset.sum_eq_zero fun r _ => ?_
      change det3Poly (fun i j => tmplDz (pA j) i (allPerm3 r j)) * _ = 0
      rw [det3Poly_tmplDz_perm_eq_zero, zero_mul]
    have h7 : tmplPairSumA (witnessTemplate g 7) pA pB = 0 := by
      unfold tmplPairSumA
      refine Finset.sum_eq_zero fun r _ => ?_
      change det3Poly (fun i j => tmplDw (pA j) i (allPerm3 r j)) * _ = 0
      rw [det3Poly_tmplDw_perm_eq_zero, zero_mul]
    have htEq := witnessActiveA_to_allT (witnessParamT g)
    have hw0 : witnessWeight g 0 = witnessWeightActiveA (witnessParamT g) 0 := rfl
    have hw1 : witnessWeight g 1 = witnessWeightActiveA (witnessParamT g) 1 := rfl
    have hw2 : witnessWeight g 2 = witnessWeightActiveA (witnessParamT g) 2 := rfl
    have hw3 : witnessWeight g 3 = witnessWeightActiveA (witnessParamT g) 3 := rfl
    have hw4 : witnessWeight g 4 = witnessWeightActiveA (witnessParamT g) 4 := rfl
    have hw5 : witnessWeight g 5 = witnessWeightActiveA (witnessParamT g) 5 := rfl
    change (∑ idx : Fin 8,
        ((witnessWeight g idx *
          (16 * tmplPairSumA (witnessTemplateAllT (witnessParamT g) idx) pA pB) : ℝ) : ℂ)) = _
    have h6' : tmplPairSumA (witnessTemplateAllT (witnessParamT g) 6) pA pB = 0 := h6
    have h7' : tmplPairSumA (witnessTemplateAllT (witnessParamT g) 7) pA pB = 0 := h7
    rw [Fin.sum_univ_eight, Fin.sum_univ_six, h6', h7',
      hw0, hw1, hw2, hw3, hw4, hw5,
      htEq.1, htEq.2.1, htEq.2.2.1, htEq.2.2.2.1, htEq.2.2.2.2.1, htEq.2.2.2.2.2]
    push_cast
    ring
  have hRHS :
      iterPairContraction 3 (fun j => powerBasisVec u (A j)) (fun j => powerBasisVec u (B j))
        ((torusDeRhamEquiv (powerLattice L 2) (2 * 3)).symm (canonicalWitness3 L R g)) =
      ((32 * canMonSumA 3 0 pA pB +
        16 * (9 - 4 * (witnessParamT g) ^ 2) * canMonSumA 2 1 pA pB +
        2 * (16 * (witnessParamT g) ^ 4 - 120 * (witnessParamT g) ^ 2 + 33) * canMonSumA 1 2 pA pB +
        8 * (4 * (witnessParamT g) ^ 2 + 1) ^ 2 * canMonSumA 0 3 pA pB +
        8 * (4 * (witnessParamT g) ^ 2 - 7) * canMonSumA 1 0 pA pB +
        16 * (4 * (witnessParamT g) ^ 2 + 1) * canMonSumA 0 1 pA pB : ℝ) : ℂ) := by
    unfold canonicalWitness3
    dsimp only
    simp only [map_add, LinearEquiv.map_smul, iterPairContraction_add, iterPairContraction_csmul,
      hcan_mon]
    push_cast
    ring
  rw [hLHS, hRHS]
  congr 1
  have hpoly := configA_local_poly_eq (witnessParamT g) (pA 0) (pA 1) (pA 2) (pB 0) (pB 1) (pB 2)
  dsimp only at hpoly
  rw [← hpA_vec, ← hpB_vec] at hpoly
  exact hpoly

/-! #### Config B (`2` distinct sites, `(2, 1)` multiplicity split) -/

private def permSignReal3 : Fin 6 → ℝ
  | 0 => 1
  | 1 => -1
  | 2 => -1
  | 3 => -1
  | 4 => 1
  | 5 => 1

private theorem sign_allPerm3_eq (r : Fin 6) :
    ((Equiv.Perm.sign (allPerm3 r) : ℤ) : ℝ) = permSignReal3 r := by
  have hs01 : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 := Equiv.Perm.sign_swap (by decide)
  have hs02 : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 2) = -1 := Equiv.Perm.sign_swap (by decide)
  have hs12 : Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) = -1 := Equiv.Perm.sign_swap (by decide)
  fin_cases r <;> simp [allPerm3, permSignReal3, hs01, hs02, hs12]

private def witnessWeightTimesG2 (t gR : ℝ) : Fin 8 → ℝ
  | 0 => (gR - 2) * (1 - 12 * t ^ 2)
  | 1 => (gR - 2) * (1 - 12 * t ^ 2)
  | 2 => (gR - 2) * (12 * t ^ 2 / 729)
  | 3 => (gR - 2) * (12 * t ^ 2 / 729)
  | 4 => (gR - 2) * (382 * t ^ 2 / 9)
  | 5 => (gR - 2) * (4 * t ^ 2 * (16 * t ^ 4 + 40 * t ^ 2 + 7) / 9)
  | 6 => (225 + 3092 * t ^ 2 - 1600 * gR * t ^ 2) / 9
  | 7 => (225 + 1832 * t ^ 2 + 5264 * t ^ 4 + 2048 * t ^ 6 -
      gR * (1600 * t ^ 2 + 2560 * t ^ 4 + 1024 * t ^ 6)) / 36

private theorem mul_g2_witnessWeight {g : ℕ} (hg : 3 ≤ g) (idx : Fin 8) :
    ((g : ℝ) - 2) * witnessWeight g idx =
      witnessWeightTimesG2 (witnessParamT g) (g : ℝ) idx := by
  have hgR : (3 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  have hg2_ne : (g : ℝ) - 2 ≠ 0 := by linarith
  fin_cases idx <;> dsimp only [witnessWeight, witnessWeightTimesG2] <;>
    field_simp [hg2_ne]

private def tmplPairSumB (M : Fin 2 → Fin 3 → Fin 3 → ℝ) (qA qB : Fin 2) : ℝ :=
  let pA := vec3 0 1 qA
  let pB := vec3 0 1 qB
  ∑ r : Fin 6,
    let cB := vec3 (allPerm3 r 0) (allPerm3 r 0) (allPerm3 r 1)
    det3Poly (fun i j => M (pA j) i (cB j)) *
      det3Poly (fun i j => M (pB j) i (cB j))

private def canMonLocalConfigB (a b : ℕ) (qA qB : Fin 2) : ℝ :=
  let pA := vec3 0 1 qA
  let pB := vec3 0 1 qB
  let sL := vec3 (0 : Fin 2) 0 1
  ∑ r₁ : Fin 6, ∑ r₂ : Fin 6,
    permSignReal3 r₁ * permSignReal3 r₂ *
      ((if sL (allPerm3 r₁ 0) = sL (allPerm3 r₂ 0) then
          canLocalFactor a b 0 (pA (allPerm3 r₁ 0)) (pB (allPerm3 r₂ 0)) else 0) *
        (if sL (allPerm3 r₁ 1) = sL (allPerm3 r₂ 1) then
          canLocalFactor a b 1 (pA (allPerm3 r₁ 1)) (pB (allPerm3 r₂ 1)) else 0) *
        (if sL (allPerm3 r₁ 2) = sL (allPerm3 r₂ 2) then
          canLocalFactor a b 2 (pA (allPerm3 r₁ 2)) (pB (allPerm3 r₂ 2)) else 0))

private def sameSiteBB : B3 → B3 → ℝ
  | .c0, .c0 => 1 | .c0, .c1 => 1 | .c1, .c0 => 1 | .c1, .c1 => 1 | .c2, .c2 => 1
  | _, _ => 0

private theorem ite_sL_eq_sameSiteBB (i j : B3) (x : ℝ) :
    (if vec3 (0 : Fin 2) 0 1 (b3ToFin3 i) = vec3 (0 : Fin 2) 0 1 (b3ToFin3 j) then x else 0) =
      sameSiteBB i j * x := by
  cases i <;> cases j <;> simp [b3ToFin3, vec3, sameSiteBB]

private theorem permSignReal3_eq_signP6 (r : Fin 6) :
    permSignReal3 r = signP6 (fin6ToP6 r) := by
  fin_cases r <;> rfl

private def tmplPairSumBB (M : B2 → B3 → B3 → ℝ) (qA qB : B2) : ℝ :=
  sumP6 fun r =>
    let cB := vec3B (perm3B r .c0) (perm3B r .c0) (perm3B r .c1)
    det3B (fun i j => M (vec3B .b0 .b1 qA j) i (cB j)) *
      det3B (fun i j => M (vec3B .b0 .b1 qB j) i (cB j))

private def canMonLocalConfigBB (m : M6) (qA qB : B2) : ℝ :=
  let pA := vec3B .b0 .b1 qA
  let pB := vec3B .b0 .b1 qB
  sumP6 fun r₁ => sumP6 fun r₂ =>
    signP6 r₁ * signP6 r₂ *
      ((sameSiteBB (perm3B r₁ .c0) (perm3B r₂ .c0) *
          canMonFactorB m .c0 (pA (perm3B r₁ .c0)) (pB (perm3B r₂ .c0))) *
        (sameSiteBB (perm3B r₁ .c1) (perm3B r₂ .c1) *
          canMonFactorB m .c1 (pA (perm3B r₁ .c1)) (pB (perm3B r₂ .c1))) *
        (sameSiteBB (perm3B r₁ .c2) (perm3B r₂ .c2) *
          canMonFactorB m .c2 (pA (perm3B r₁ .c2)) (pB (perm3B r₂ .c2))))

private theorem tmplPairSumB_eq_BB (t : ℝ) (idx : Fin 8) (qA qB : Fin 2) :
    tmplPairSumB (witnessTemplateAllT t idx) qA qB =
      tmplPairSumBB (tmpl8B t (fin8ToT8 idx)) (fin2ToB2 qA) (fin2ToB2 qB) := by
  unfold tmplPairSumB tmplPairSumBB
  dsimp only
  rw [← sum_fin6_eq_sumP6]
  have h0 : (0 : Fin 3) = b3ToFin3 .c0 := rfl
  have h1 : (1 : Fin 3) = b3ToFin3 .c1 := rfl
  have hv (r : Fin 6) (j : B3) :
      vec3 (allPerm3 r 0) (allPerm3 r 0) (allPerm3 r 1) (b3ToFin3 j) =
        b3ToFin3 (vec3B (perm3B (fin6ToP6 r) .c0) (perm3B (fin6ToP6 r) .c0)
          (perm3B (fin6ToP6 r) .c1) j) := by
    cases j
    · change allPerm3 r 0 = _; rw [h0, allPerm3_b3_eq]; rfl
    · change allPerm3 r 0 = _; rw [h0, allPerm3_b3_eq]; rfl
    · change allPerm3 r 1 = _; rw [h1, allPerm3_b3_eq]; rfl
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [det3Poly_eq_det3B, det3Poly_eq_det3B]
  congr 1 <;>
    (congr 1; funext i j
     rw [hv r j, witnessTemplateAllT_b_eq, vec3_fin2ToB2]
     rfl)

private theorem canMonLocalConfigB_eq_BB (qA qB : Fin 2) :
    canMonLocalConfigB 3 0 qA qB = canMonLocalConfigBB .m0 (fin2ToB2 qA) (fin2ToB2 qB) ∧
    canMonLocalConfigB 2 1 qA qB = canMonLocalConfigBB .m1 (fin2ToB2 qA) (fin2ToB2 qB) ∧
    canMonLocalConfigB 1 2 qA qB = canMonLocalConfigBB .m2 (fin2ToB2 qA) (fin2ToB2 qB) ∧
    canMonLocalConfigB 0 3 qA qB = canMonLocalConfigBB .m3 (fin2ToB2 qA) (fin2ToB2 qB) ∧
    canMonLocalConfigB 1 0 qA qB = canMonLocalConfigBB .m4 (fin2ToB2 qA) (fin2ToB2 qB) ∧
    canMonLocalConfigB 0 1 qA qB = canMonLocalConfigBB .m5 (fin2ToB2 qA) (fin2ToB2 qB) := by
  have h0 : (0 : Fin 3) = b3ToFin3 .c0 := rfl
  have h1 : (1 : Fin 3) = b3ToFin3 .c1 := rfl
  have h2 : (2 : Fin 3) = b3ToFin3 .c2 := rfl
  have hf (j : B3) (q₁ q₂ : Fin 2) := canLocalFactor_b_eq j q₁ q₂
  have hb0 : fin2ToB2 0 = .b0 := rfl
  have hb1 : fin2ToB2 1 = .b1 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (unfold canMonLocalConfigB canMonLocalConfigBB
     dsimp only
     rw [← sum_fin6_eq_sumP6]
     refine Finset.sum_congr rfl fun r₁ _ => ?_
     rw [← sum_fin6_eq_sumP6]
     refine Finset.sum_congr rfl fun r₂ _ => ?_
     rw [permSignReal3_eq_signP6 r₁, permSignReal3_eq_signP6 r₂, h0, h1, h2]
     simp only [allPerm3_b3_eq, ite_sL_eq_sameSiteBB, (hf _ _ _).1, (hf _ _ _).2.1,
       (hf _ _ _).2.2.1, (hf _ _ _).2.2.2.1, (hf _ _ _).2.2.2.2.1, (hf _ _ _).2.2.2.2.2,
       vec3_fin2ToB2, hb0, hb1])

private def lhsConfigBB (t gR : ℝ) (qA qB : B2) : ℝ :=
  ((gR - 2) * (1 - 12 * t ^ 2)) * (16 * tmplPairSumBB (tmpl8B t .t0) qA qB) +
    ((gR - 2) * (1 - 12 * t ^ 2)) * (16 * tmplPairSumBB (tmpl8B t .t1) qA qB) +
    ((gR - 2) * (12 * t ^ 2 / 729)) * (16 * tmplPairSumBB (tmpl8B t .t2) qA qB) +
    ((gR - 2) * (12 * t ^ 2 / 729)) * (16 * tmplPairSumBB (tmpl8B t .t3) qA qB) +
    ((gR - 2) * (382 * t ^ 2 / 9)) * (16 * tmplPairSumBB (tmpl8B t .t4) qA qB) +
    ((gR - 2) * (4 * t ^ 2 * (16 * t ^ 4 + 40 * t ^ 2 + 7) / 9)) *
      (16 * tmplPairSumBB (tmpl8B t .t5) qA qB) +
    ((225 + 3092 * t ^ 2 - 1600 * gR * t ^ 2) / 9) *
      (16 * tmplPairSumBB (tmpl8B t .t6) qA qB) +
    ((225 + 1832 * t ^ 2 + 5264 * t ^ 4 + 2048 * t ^ 6 -
      gR * (1600 * t ^ 2 + 2560 * t ^ 4 + 1024 * t ^ 6)) / 36) *
      (16 * tmplPairSumBB (tmpl8B t .t7) qA qB)

private def rhsConfigBB (t : ℝ) (qA qB : B2) : ℝ :=
  32 * canMonLocalConfigBB .m0 qA qB +
    16 * (9 - 4 * t ^ 2) * canMonLocalConfigBB .m1 qA qB +
    2 * (16 * t ^ 4 - 120 * t ^ 2 + 33) * canMonLocalConfigBB .m2 qA qB +
    8 * (4 * t ^ 2 + 1) ^ 2 * canMonLocalConfigBB .m3 qA qB +
    8 * (4 * t ^ 2 - 7) * canMonLocalConfigBB .m4 qA qB +
    16 * (4 * t ^ 2 + 1) * canMonLocalConfigBB .m5 qA qB

private theorem configB_local_poly_eq_BB (t gR : ℝ) (qA qB : B2) :
    lhsConfigBB t gR qA qB = rhsConfigBB t qA qB := by
  cases qA <;> cases qB <;>
    (dsimp only [lhsConfigBB, rhsConfigBB, tmplPairSumBB, canMonLocalConfigBB, sumP6, det3B,
       tmpl8B, matMul3_B, matI3_B, matT_B, matOrth3_B, tmplHz_B, tmplHw_B, tmplDz_B, tmplDw_B,
       canMonFactorB, ez00B, ez11B, ecrossB, sameSiteBB, perm3B, signP6, vec3B]
     ring)

private theorem witnessWeightTimesG2_vals (t gR : ℝ) :
    witnessWeightTimesG2 t gR 0 = (gR - 2) * (1 - 12 * t ^ 2) ∧
    witnessWeightTimesG2 t gR 1 = (gR - 2) * (1 - 12 * t ^ 2) ∧
    witnessWeightTimesG2 t gR 2 = (gR - 2) * (12 * t ^ 2 / 729) ∧
    witnessWeightTimesG2 t gR 3 = (gR - 2) * (12 * t ^ 2 / 729) ∧
    witnessWeightTimesG2 t gR 4 = (gR - 2) * (382 * t ^ 2 / 9) ∧
    witnessWeightTimesG2 t gR 5 = (gR - 2) * (4 * t ^ 2 * (16 * t ^ 4 + 40 * t ^ 2 + 7) / 9) ∧
    witnessWeightTimesG2 t gR 6 = (225 + 3092 * t ^ 2 - 1600 * gR * t ^ 2) / 9 ∧
    witnessWeightTimesG2 t gR 7 = (225 + 1832 * t ^ 2 + 5264 * t ^ 4 + 2048 * t ^ 6 -
      gR * (1600 * t ^ 2 + 2560 * t ^ 4 + 1024 * t ^ 6)) / 36 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem configB_local_poly_eq (t gR : ℝ) (qA qB : Fin 2) :
    (∑ idx : Fin 8,
      witnessWeightTimesG2 t gR idx *
        (16 * tmplPairSumB (witnessTemplateAllT t idx) qA qB)) =
    32 * canMonLocalConfigB 3 0 qA qB +
      16 * (9 - 4 * t ^ 2) * canMonLocalConfigB 2 1 qA qB +
      2 * (16 * t ^ 4 - 120 * t ^ 2 + 33) * canMonLocalConfigB 1 2 qA qB +
      8 * (4 * t ^ 2 + 1) ^ 2 * canMonLocalConfigB 0 3 qA qB +
      8 * (4 * t ^ 2 - 7) * canMonLocalConfigB 1 0 qA qB +
      16 * (4 * t ^ 2 + 1) * canMonLocalConfigB 0 1 qA qB := by
  have hw := witnessWeightTimesG2_vals t gR
  have hc := canMonLocalConfigB_eq_BB qA qB
  have hf8 :
      fin8ToT8 0 = .t0 ∧ fin8ToT8 1 = .t1 ∧ fin8ToT8 2 = .t2 ∧ fin8ToT8 3 = .t3 ∧
      fin8ToT8 4 = .t4 ∧ fin8ToT8 5 = .t5 ∧ fin8ToT8 6 = .t6 ∧ fin8ToT8 7 = .t7 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [Fin.sum_univ_eight,
    hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1,
    hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2,
    tmplPairSumB_eq_BB, tmplPairSumB_eq_BB, tmplPairSumB_eq_BB, tmplPairSumB_eq_BB,
    tmplPairSumB_eq_BB, tmplPairSumB_eq_BB, tmplPairSumB_eq_BB, tmplPairSumB_eq_BB,
    hf8.1, hf8.2.1, hf8.2.2.1, hf8.2.2.2.1, hf8.2.2.2.2.1, hf8.2.2.2.2.2.1,
    hf8.2.2.2.2.2.2.1, hf8.2.2.2.2.2.2.2,
    hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2]
  exact configB_local_poly_eq_BB t gR (fin2ToB2 qA) (fin2ToB2 qB)

private theorem exists_third_fin3 (c₀ c₁ : Fin 3) (hne : c₀ ≠ c₁) :
    ∃ c₂ : Fin 3, c₂ ≠ c₀ ∧ c₂ ≠ c₁ := by
  fin_cases c₀ <;> fin_cases c₁ <;> first | exact absurd rfl hne | decide

private theorem configB_contraction_eq
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g : ℕ} (hg : 3 ≤ g) (hB : Nonempty (PrincipalMarking R (Fin g)))
    (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u)
    (qA qB : Fin 2) {r₀ r₁ : Fin g} (hr₀₁ : r₀ ≠ r₁) :
    let A : Fin 3 → Fin 2 × Fin g := vec3 (0, r₀) (1, r₀) (qA, r₁)
    let B : Fin 3 → Fin 2 × Fin g := vec3 (0, r₀) (1, r₀) (qB, r₁)
    iterPairContraction 3 (fun j => powerBasisVec u (A j)) (fun j => powerBasisVec u (B j))
      ((torusDeRhamEquiv (powerLattice L 2) (2 * 3)).symm (strongWitness3 L u)) =
    iterPairContraction 3 (fun j => powerBasisVec u (A j)) (fun j => powerBasisVec u (B j))
      ((torusDeRhamEquiv (powerLattice L 2) (2 * 3)).symm (canonicalWitness3 L R g)) := by
  intro A B
  let remSites : Finset (Fin g) := (Finset.univ.erase r₀).erase r₁
  have hcard_rem : remSites.card = g - 2 := by
    have hr₁_mem : r₁ ∈ (Finset.univ.erase r₀ : Finset (Fin g)) :=
      Finset.mem_erase.mpr ⟨Ne.symm hr₀₁, Finset.mem_univ r₁⟩
    rw [Finset.card_erase_of_mem hr₁_mem, Finset.card_erase_of_mem (Finset.mem_univ r₀),
      Finset.card_univ, Fintype.card_fin]
    omega
  let paramSet : Finset (Equiv.Perm (Fin 3) × Fin g) := Finset.univ ×ˢ remSites
  let embB (w : Equiv.Perm (Fin 3) × Fin g) : Fin 3 → Fin g := (vec3 r₀ r₁ w.2) ∘ w.1.symm
  have htriple_inj {r₂ : Fin g} (hr₂ : r₂ ∈ remSites) :
      Function.Injective (vec3 r₀ r₁ r₂ : Fin 3 → Fin g) := by
    have h21 : r₂ ≠ r₁ := (Finset.mem_erase.mp hr₂).1
    have h20 : r₂ ≠ r₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hr₂).2).1
    intro i j h
    fin_cases i <;> fin_cases j <;> dsimp [vec3] at h <;> try rfl
    all_goals first | exact absurd h hr₀₁ | exact absurd h (Ne.symm hr₀₁) |
      exact absurd h h20 | exact absurd h (Ne.symm h20) |
      exact absurd h h21 | exact absurd h (Ne.symm h21)
  have hembB_mem {w : Equiv.Perm (Fin 3) × Fin g} (hw : w ∈ paramSet) :
      embB w ∈ inj3Finset g := by
    have hr₂ : w.2 ∈ remSites := (Finset.mem_product.mp hw).2
    simp only [inj3Finset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (htriple_inj hr₂).comp w.1.symm.injective
  have hembB_inj : Set.InjOn embB (paramSet : Set (Equiv.Perm (Fin 3) × Fin g)) := by
    rintro ⟨τ₁, r₂⟩ hw₁ ⟨τ₂, r₂'⟩ hw₂ hEq
    have hr₂' : r₂' ∈ remSites := (Finset.mem_product.mp hw₂).2
    have hinj₂ := (htriple_inj hr₂').comp τ₂.symm.injective
    have h0 : τ₁ 0 = τ₂ 0 := by
      apply hinj₂
      change embB (τ₂, r₂') (τ₁ 0) = embB (τ₂, r₂') (τ₂ 0)
      have hLHS0 : embB (τ₁, r₂) (τ₁ 0) = r₀ := by dsimp [embB, vec3]; simp
      have hRHS0 : embB (τ₂, r₂') (τ₂ 0) = r₀ := by dsimp [embB, vec3]; simp
      rw [← congrFun hEq (τ₁ 0), hLHS0, hRHS0]
    have h1 : τ₁ 1 = τ₂ 1 := by
      apply hinj₂
      change embB (τ₂, r₂') (τ₁ 1) = embB (τ₂, r₂') (τ₂ 1)
      have hLHS1 : embB (τ₁, r₂) (τ₁ 1) = r₁ := by dsimp [embB, vec3]; simp
      have hRHS1 : embB (τ₂, r₂') (τ₂ 1) = r₁ := by dsimp [embB, vec3]; simp
      rw [← congrFun hEq (τ₁ 1), hLHS1, hRHS1]
    have h2 : τ₁ 2 = τ₂ 2 := by
      have hne0 : τ₂.symm (τ₁ 2) ≠ 0 := fun h => by
        have := congrArg τ₂ h
        simp [← h0] at this
      have hne1 : τ₂.symm (τ₁ 2) ≠ 1 := fun h => by
        have := congrArg τ₂ h
        simp [← h1] at this
      have hval2 : τ₂.symm (τ₁ 2) = 2 := by
        generalize τ₂.symm (τ₁ 2) = z at hne0 hne1
        fin_cases z <;> tauto
      have happ := congrArg τ₂ hval2
      simpa using happ
    have hτ : τ₁ = τ₂ := Equiv.ext fun i => by fin_cases i <;> assumption
    subst hτ
    have hrEq : r₂ = r₂' := by
      have := congrFun hEq (τ₁ 2)
      simpa [embB, vec3] using this
    exact Prod.ext rfl hrEq
  have hstrong_idx (M : Fin 2 → Fin 3 → Fin 3 → ℝ) :
      (∑ φ ∈ inj3Finset g, ∑ p : Fin 4 × Fin 4,
        iterPairContraction 3 (fun j => powerBasisVec u (A j)) (fun j => powerBasisVec u (B j))
          ((torusDeRhamEquiv (powerLattice L 2) (2 * 3)).symm
            (decomposableStrongClass (powerLattice L 2) 3 (templateLinearForms u φ p M)))) =
      ((((g : ℝ) - 2) * (16 * tmplPairSumB M qA qB) : ℝ) : ℂ) := by
    have hsub : paramSet.image embB ⊆ inj3Finset g := by
      intro φ hφ
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hφ
      exact hembB_mem hw
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image hembB_inj]
      change (∑ w ∈ Finset.univ ×ˢ remSites, _) = _
      rw [Finset.sum_product]
      have hper_τ (τ : Equiv.Perm (Fin 3)) :
          (∑ r₂ ∈ remSites, ∑ p : Fin 4 × Fin 4,
            iterPairContraction 3 (fun j => powerBasisVec u (A j)) (fun j => powerBasisVec u (B j))
              ((torusDeRhamEquiv (powerLattice L 2) (2 * 3)).symm
                (decomposableStrongClass (powerLattice L 2) 3
                  (templateLinearForms u (embB (τ, r₂)) p M)))) =
          ((((g : ℝ) - 2) * (16 *
            (det3Poly (fun r j => M (vec3 0 1 qA j) r (vec3 (τ 0) (τ 0) (τ 1) j)) *
              det3Poly (fun r j => M (vec3 0 1 qB j) r (vec3 (τ 0) (τ 0) (τ 1) j)))) : ℝ) : ℂ) := by
        have hconst : ∀ r₂ ∈ remSites,
            (∑ p : Fin 4 × Fin 4,
              iterPairContraction 3 (fun j => powerBasisVec u (A j))
                (fun j => powerBasisVec u (B j))
                ((torusDeRhamEquiv (powerLattice L 2) (2 * 3)).symm
                  (decomposableStrongClass (powerLattice L 2) 3
                    (templateLinearForms u (embB (τ, r₂)) p M)))) =
            ((16 * (det3Poly (fun r j => M (vec3 0 1 qA j) r (vec3 (τ 0) (τ 0) (τ 1) j)) *
              det3Poly (fun r j => M (vec3 0 1 qB j) r (vec3 (τ 0) (τ 0) (τ 1) j))) : ℝ) : ℂ) := by
          intro r₂ hr₂
          have hinj := (htriple_inj hr₂).comp τ.symm.injective
          rw [phaseAvg_decomposable_on_covered L u hinj M A B
            (vec3 (τ 0) (τ 0) (τ 1)) (vec3 (τ 0) (τ 0) (τ 1))
            (fun j => by fin_cases j <;> (dsimp [embB, A, vec3]; simp))
            (fun j => by fin_cases j <;> (dsimp [embB, B, vec3]; simp))]
          have hfstA (j : Fin 3) : (A j).1 = vec3 0 1 qA j := by fin_cases j <;> rfl
          have hfstB (j : Fin 3) : (B j).1 = vec3 0 1 qB j := by fin_cases j <;> rfl
          simp_rw [hfstA, hfstB]
          simp [Complex.ofReal_mul]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard_rem, nsmul_eq_mul,
          Nat.cast_sub (by omega : 2 ≤ g)]
        push_cast
        ring
      simp_rw [hper_τ, ← Complex.ofReal_sum]
      congr 1
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      congr 2
      rw [sum_equivPerm_fin3]
      simp [tmplPairSumB, Fin.sum_univ_six, add_assoc]
    · intro φ hφ hnot
      have hφ_inj : Function.Injective φ := (Finset.mem_filter.mp hφ).2
      refine phaseAvg_decomposable_eq_zero_of_uncovered L u φ M A B (Or.inl ?_)
      by_contra hall
      push Not at hall
      obtain ⟨c₀, hc₀⟩ := hall 0
      obtain ⟨c₁, hc₁⟩ := hall 2
      dsimp [A, vec3] at hc₀ hc₁
      have hc₀₁ : c₀ ≠ c₁ := fun h => hr₀₁ (hc₀.symm.trans ((congrArg φ h).trans hc₁))
      obtain ⟨c₂, hc₂₀, hc₂₁⟩ := exists_third_fin3 c₀ c₁ hc₀₁
      have hc_inj : Function.Injective (vec3 c₀ c₁ c₂ : Fin 3 → Fin 3) := by
        intro i j h
        fin_cases i <;> fin_cases j <;> dsimp [vec3] at h <;> try rfl
        all_goals first | exact absurd h hc₀₁ | exact absurd h (Ne.symm hc₀₁) |
          exact absurd h hc₂₀ | exact absurd h (Ne.symm hc₂₀) |
          exact absurd h hc₂₁ | exact absurd h (Ne.symm hc₂₁)
      let τ : Equiv.Perm (Fin 3) :=
        Equiv.ofBijective (vec3 c₀ c₁ c₂)
          ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hc_inj, rfl⟩)
      have hr₂_mem : φ c₂ ∈ remSites := by
        refine Finset.mem_erase.mpr ⟨fun h => hc₂₁ (hφ_inj (h.trans hc₁.symm)), ?_⟩
        exact Finset.mem_erase.mpr ⟨fun h => hc₂₀ (hφ_inj (h.trans hc₀.symm)),
          Finset.mem_univ _⟩
      refine hnot (Finset.mem_image.mpr ⟨(τ, φ c₂), Finset.mem_product.mpr ⟨Finset.mem_univ τ,
        hr₂_mem⟩, ?_⟩)
      funext x
      obtain ⟨i, rfl⟩ := τ.surjective x
      change (vec3 r₀ r₁ (φ c₂)) (τ.symm (τ i)) = φ (τ i)
      rw [Equiv.symm_apply_apply]
      fin_cases i <;> simp [τ, vec3, hc₀, hc₁]
  have hcan_mon (a b : ℕ) :
      iterPairContraction 3 (fun j => powerBasisVec u (A j)) (fun j => powerBasisVec u (B j))
        ((torusDeRhamEquiv (powerLattice L 2) (2 * 3)).symm (canMonomial L R 3 a b)) =
      ((canMonLocalConfigB a b qA qB : ℝ) : ℂ) := by
    rw [iterPairContraction_canMonomial_powerBasisVec L R hB u hu a b A B]
    congr 1
    let eqv6 : Fin 6 ≃ Equiv.Perm (Fin 3) := Equiv.ofBijective allPerm3 allPerm3_bijective
    rw [← Equiv.sum_comp eqv6]
    unfold canMonLocalConfigB
    refine Finset.sum_congr rfl fun r₁ _ => ?_
    rw [← Equiv.sum_comp eqv6]
    refine Finset.sum_congr rfl fun r₂ _ => ?_
    have he1 : eqv6 r₁ = allPerm3 r₁ := rfl
    have he2 : eqv6 r₂ = allPerm3 r₂ := rfl
    rw [he1, he2, sign_allPerm3_eq r₁, sign_allPerm3_eq r₂, Fin.prod_univ_three]
    have hslot (n : Fin 3) :
        (if (A (allPerm3 r₁ n)).2 = (B (allPerm3 r₂ n)).2 then
          canLocalFactor a b n (A (allPerm3 r₁ n)).1 (B (allPerm3 r₂ n)).1
        else 0) =
        (if vec3 (0 : Fin 2) 0 1 (allPerm3 r₁ n) = vec3 (0 : Fin 2) 0 1 (allPerm3 r₂ n) then
          canLocalFactor a b n (vec3 0 1 qA (allPerm3 r₁ n)) (vec3 0 1 qB (allPerm3 r₂ n))
        else 0) := by
      generalize allPerm3 r₁ n = i
      generalize allPerm3 r₂ n = j
      fin_cases i <;> fin_cases j <;> simp [A, B, vec3, hr₀₁, Ne.symm hr₀₁]
    rw [hslot 0, hslot 1, hslot 2, mul_assoc]
  have hLHS :
      iterPairContraction 3 (fun j => powerBasisVec u (A j)) (fun j => powerBasisVec u (B j))
        ((torusDeRhamEquiv (powerLattice L 2) (2 * 3)).symm (strongWitness3 L u)) =
      ((∑ idx : Fin 8,
        witnessWeightTimesG2 (witnessParamT g) (g : ℝ) idx *
          (16 * tmplPairSumB (witnessTemplateAllT (witnessParamT g) idx) qA qB) : ℝ) : ℂ) := by
    unfold strongWitness3
    rw [map_sum, iterPairContraction_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [LinearEquiv.map_smul, iterPairContraction_csmul, map_sum, iterPairContraction_sum]
    have hinner :
        (∑ φ ∈ inj3Finset g,
          iterPairContraction 3 (fun j => powerBasisVec u (A j)) (fun j => powerBasisVec u (B j))
            ((torusDeRhamEquiv (powerLattice L 2) (2 * 3)).symm
              (∑ p : Fin 4 × Fin 4,
                decomposableStrongClass (powerLattice L 2) 3
                  (templateLinearForms u φ p (witnessTemplate g idx))))) =
        ((((g : ℝ) - 2) * (16 * tmplPairSumB (witnessTemplate g idx) qA qB) : ℝ) : ℂ) := by
      simp_rw [map_sum, iterPairContraction_sum]
      exact hstrong_idx (witnessTemplate g idx)
    rw [hinner, ← Complex.ofReal_mul, ← mul_assoc, mul_comm (witnessWeight g idx),
      mul_g2_witnessWeight hg idx]
    rfl
  have hRHS :
      iterPairContraction 3 (fun j => powerBasisVec u (A j)) (fun j => powerBasisVec u (B j))
        ((torusDeRhamEquiv (powerLattice L 2) (2 * 3)).symm (canonicalWitness3 L R g)) =
      ((32 * canMonLocalConfigB 3 0 qA qB +
        16 * (9 - 4 * (witnessParamT g) ^ 2) * canMonLocalConfigB 2 1 qA qB +
        2 * (16 * (witnessParamT g) ^ 4 - 120 * (witnessParamT g) ^ 2 + 33) *
          canMonLocalConfigB 1 2 qA qB +
        8 * (4 * (witnessParamT g) ^ 2 + 1) ^ 2 * canMonLocalConfigB 0 3 qA qB +
        8 * (4 * (witnessParamT g) ^ 2 - 7) * canMonLocalConfigB 1 0 qA qB +
        16 * (4 * (witnessParamT g) ^ 2 + 1) * canMonLocalConfigB 0 1 qA qB : ℝ) : ℂ) := by
    unfold canonicalWitness3
    dsimp only
    simp only [map_add, LinearEquiv.map_smul, iterPairContraction_add, iterPairContraction_csmul,
      hcan_mon]
    push_cast
    ring
  rw [hLHS, hRHS]
  congr 1
  exact configB_local_poly_eq (witnessParamT g) (g : ℝ) qA qB

private theorem normalize_two_one_tuple {g : ℕ} {r₀ r₁ : Fin g} (hr₀₁ : r₀ ≠ r₁)
    {X : Fin 3 → Fin 2 × Fin g} (hinj : Function.Injective X)
    (hc0 : siteCount r₀ (Prod.snd ∘ X) = 2) (hc1 : siteCount r₁ (Prod.snd ∘ X) = 1) :
    ∃ (σ : Equiv.Perm (Fin 3)) (q : Fin 2),
      X ∘ σ = vec3 (0, r₀) (1, r₀) (q, r₁) := by
  let S₁ : Finset (Fin 3) := Finset.univ.filter (fun j : Fin 3 => (X j).2 = r₁)
  have hS₁_card : S₁.card = 1 := hc1
  obtain ⟨k₂, hk₂_set⟩ := Finset.card_eq_one.mp hS₁_card
  have hk₂_mem : k₂ ∈ S₁ := by
    rw [hk₂_set]; exact Finset.mem_singleton_self k₂
  have hk₂ : (X k₂).2 = r₁ := (Finset.mem_filter.mp hk₂_mem).2
  have hother_r₀ (j : Fin 3) (hne : j ≠ k₂) : (X j).2 = r₀ := by
    have hsub : (Finset.univ.filter (fun i : Fin 3 => (X i).2 = r₀)) ⊆
        Finset.univ.erase k₂ := by
      intro i hi
      have hi₀ : (X i).2 = r₀ := (Finset.mem_filter.mp hi).2
      exact Finset.mem_erase.mpr ⟨fun h => hr₀₁ (by rw [← hi₀, h, hk₂]), Finset.mem_univ i⟩
    have heq_set : Finset.univ.filter (fun i : Fin 3 => (X i).2 = r₀) =
        Finset.univ.erase k₂ := by
      refine Finset.eq_of_subset_of_card_le hsub ?_
      rw [Finset.card_erase_of_mem (Finset.mem_univ k₂), Finset.card_univ, Fintype.card_fin]
      simpa [siteCount] using le_of_eq hc0.symm
    have hmem : j ∈ Finset.univ.filter (fun i : Fin 3 => (X i).2 = r₀) := by
      rw [heq_set]; exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩
    exact (Finset.mem_filter.mp hmem).2
  obtain ⟨a, ha, b, hb, hab⟩ : ∃ a : Fin 3, a ≠ k₂ ∧ ∃ b : Fin 3, b ≠ k₂ ∧ a ≠ b := by
    fin_cases k₂ <;> decide
  have ha₀ : (X a).2 = r₀ := hother_r₀ a ha
  have hb₀ : (X b).2 = r₀ := hother_r₀ b hb
  have hne_fst : (X a).1 ≠ (X b).1 := fun h =>
    hab (hinj (Prod.ext h (ha₀.trans hb₀.symm)))
  by_cases ha_zero : (X a).1 = 0
  · have hb_one : (X b).1 = 1 := by
      generalize (X b).1 = zb at hne_fst
      rw [ha_zero] at hne_fst
      fin_cases zb <;> tauto
    have hvec_inj : Function.Injective (vec3 a b k₂ : Fin 3 → Fin 3) := by
      intro i j h
      fin_cases i <;> fin_cases j <;> dsimp [vec3] at h <;> try rfl
      all_goals first | exact absurd h hab | exact absurd h (Ne.symm hab) |
        exact absurd h ha | exact absurd h (Ne.symm ha) |
        exact absurd h hb | exact absurd h (Ne.symm hb)
    let σ : Equiv.Perm (Fin 3) :=
      Equiv.ofBijective (vec3 a b k₂)
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hvec_inj, rfl⟩)
    refine ⟨σ, (X k₂).1, ?_⟩
    funext i
    fin_cases i
    · exact Prod.ext ha_zero ha₀
    · exact Prod.ext hb_one hb₀
    · exact Prod.ext rfl hk₂
  · have ha_one : (X a).1 = 1 := by
      generalize (X a).1 = za at ha_zero
      fin_cases za <;> tauto
    have hb_zero : (X b).1 = 0 := by
      generalize (X b).1 = zb at hne_fst
      rw [ha_one] at hne_fst
      fin_cases zb <;> tauto
    have hvec_inj : Function.Injective (vec3 b a k₂ : Fin 3 → Fin 3) := by
      intro i j h
      fin_cases i <;> fin_cases j <;> dsimp [vec3] at h <;> try rfl
      all_goals first | exact absurd h hab | exact absurd h (Ne.symm hab) |
        exact absurd h ha | exact absurd h (Ne.symm ha) |
        exact absurd h hb | exact absurd h (Ne.symm hb)
    let σ : Equiv.Perm (Fin 3) :=
      Equiv.ofBijective (vec3 b a k₂)
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hvec_inj, rfl⟩)
    refine ⟨σ, (X k₂).1, ?_⟩
    funext i
    fin_cases i
    · exact Prod.ext hb_zero hb₀
    · exact Prod.ext ha_one ha₀
    · exact Prod.ext rfl hk₂

private theorem exists_two_one_sites_of_not_dist {g : ℕ} {A : Fin 3 → Fin 2 × Fin g}
    (hnot_all_eq : ¬((A 0).2 = (A 1).2 ∧ (A 1).2 = (A 2).2))
    (hdist : ¬((A 0).2 ≠ (A 1).2 ∧ (A 0).2 ≠ (A 2).2 ∧ (A 1).2 ≠ (A 2).2)) :
    ∃ r₀ r₁ : Fin g, r₀ ≠ r₁ ∧
      siteCount r₀ (Prod.snd ∘ A) = 2 ∧ siteCount r₁ (Prod.snd ∘ A) = 1 := by
  by_cases h01 : (A 0).2 = (A 1).2
  · have h12 : (A 1).2 ≠ (A 2).2 := fun h => hnot_all_eq ⟨h01, h⟩
    have h02 : (A 0).2 ≠ (A 2).2 := h01.trans_ne h12
    refine ⟨(A 0).2, (A 2).2, h02, ?_, ?_⟩
    · have hset : Finset.univ.filter (fun j : Fin 3 => (A j).2 = (A 0).2) = {0, 1} := by
        ext j
        fin_cases j
        · simp
        · simp [h01.symm]
        · simp [h02.symm]
      simp [siteCount, hset]
    · have hset : Finset.univ.filter (fun j : Fin 3 => (A j).2 = (A 2).2) = {2} := by
        ext j
        fin_cases j
        · simp [h02]
        · simp [h12]
        · simp
      simp [siteCount, hset]
  · by_cases h02 : (A 0).2 = (A 2).2
    · have h12 : (A 1).2 ≠ (A 2).2 := fun h => h01 (h02.trans h.symm)
      refine ⟨(A 0).2, (A 1).2, h01, ?_, ?_⟩
      · have hset : Finset.univ.filter (fun j : Fin 3 => (A j).2 = (A 0).2) = {0, 2} := by
          ext j
          fin_cases j
          · simp
          · simp [Ne.symm h01]
          · simp [h02.symm]
        simp [siteCount, hset]
      · have hset : Finset.univ.filter (fun j : Fin 3 => (A j).2 = (A 1).2) = {1} := by
          ext j
          fin_cases j
          · simp [h01]
          · simp
          · simp [Ne.symm h12]
        simp [siteCount, hset]
    · have h12 : (A 1).2 = (A 2).2 := by
        by_contra h12; exact hdist ⟨h01, h02, h12⟩
      refine ⟨(A 1).2, (A 0).2, Ne.symm h01, ?_, ?_⟩
      · have hset : Finset.univ.filter (fun j : Fin 3 => (A j).2 = (A 1).2) = {1, 2} := by
          ext j
          fin_cases j
          · simp [h01]
          · simp
          · simp [h12.symm]
        simp [siteCount, hset]
      · have hset : Finset.univ.filter (fun j : Fin 3 => (A j).2 = (A 0).2) = {0} := by
          ext j
          fin_cases j
          · simp
          · simp [Ne.symm h01]
          · simp [Ne.symm h02]
        simp [siteCount, hset]

/-- **Key Cohomological Identity (`k = 3`, `e = 2`, `g ≥ 3`)**:
The positive `Strong³(A × A)` witness `strongWitness3 L u` coincides identically in
`H⁶_{dR}(A × A, ℂ)` with `canonicalWitness3 L R g ∈ N³_can(A × A)`. -/
theorem strongWitness3_eq_canonicalWitness3
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g : ℕ} (hg : 3 ≤ g) (hB : Nonempty (PrincipalMarking R (Fin g)))
    (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u) :
    strongWitness3 L u = canonicalWitness3 L R g := by
  have hS_bi : strongWitness3 L u ∈ biWedgeSpan (powerLattice L 2) 3 :=
    strongPositiveCone_subset_biWedgeSpan (powerLattice L 2) 3
      (strongWitness3_mem_strongPositive L hg u)
  have hC_bi : canonicalWitness3 L R g ∈ biWedgeSpan (powerLattice L 2) 3 :=
    canonicalCycleSpace_subset_biWedgeSpan L R hB 2 3
      (canonicalWitness3_mem_canonicalCycleSpace L R g)
  refine cohom_eq_of_iterPairContraction_basis_eq L u hS_bi hC_bi fun A B => ?_
  by_cases hcnt : ∀ s : Fin g, siteCount s (Prod.snd ∘ A) = siteCount s (Prod.snd ∘ B)
  · by_cases hinjA : Function.Injective A
    · by_cases hinjB : Function.Injective B
      · have hnot_all_eq : ¬((A 0).2 = (A 1).2 ∧ (A 1).2 = (A 2).2) := by
          rintro ⟨h01, h12⟩
          obtain ⟨j₁, j₂, hne, hfst⟩ :=
            Fintype.exists_ne_map_eq_of_card_lt (fun j : Fin 3 => (A j).1) (by decide)
          have hsnd : (A j₁).2 = (A j₂).2 := by
            fin_cases j₁ <;> fin_cases j₂ <;> simp [h01, h12]
          exact hne (hinjA (Prod.ext hfst hsnd))
        by_cases hdist : (A 0).2 ≠ (A 1).2 ∧ (A 0).2 ≠ (A 2).2 ∧ (A 1).2 ≠ (A 2).2
        · have hs_inj : Function.Injective (fun j : Fin 3 => (A j).2) := by
            intro i j h
            dsimp only at h
            fin_cases i <;> fin_cases j
            all_goals first
              | rfl
              | exact False.elim (hdist.1 h)
              | exact False.elim (hdist.1 h.symm)
              | exact False.elim (hdist.2.1 h)
              | exact False.elim (hdist.2.1 h.symm)
              | exact False.elim (hdist.2.2 h)
              | exact False.elim (hdist.2.2 h.symm)
          have hex_B (j : Fin 3) : ∃ i : Fin 3, (A i).2 = (B j).2 := by
            have hpos : 0 < siteCount ((B j).2) (Prod.snd ∘ A) := by
              rw [hcnt ((B j).2)]
              exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
            obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
            exact ⟨i, (Finset.mem_filter.mp hi).2⟩
          choose cB hcB using hex_B
          have hcB_inj : Function.Injective cB := by
            intro j₁ j₂ hEq
            by_contra hne
            have hB12 : (B j₁).2 = (B j₂).2 :=
              (hcB j₁).symm.trans ((congrArg (fun i => (A i).2) hEq).trans (hcB j₂))
            have hge2 : 2 ≤ siteCount ((B j₁).2) (Prod.snd ∘ B) := by
              have hsub : ({j₁, j₂} : Finset (Fin 3)) ⊆
                  Finset.univ.filter (fun j : Fin 3 => (B j).2 = (B j₁).2) := by
                intro j hj
                rcases Finset.mem_insert.mp hj with rfl | hj2
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
                · rw [Finset.mem_singleton.mp hj2]
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB12.symm⟩
              have hpair : ({j₁, j₂} : Finset (Fin 3)).card = 2 := Finset.card_pair hne
              have hle := Finset.card_le_card hsub
              rw [hpair] at hle
              exact hle
            have hle1 : siteCount ((B j₁).2) (Prod.snd ∘ A) ≤ 1 := by
              refine Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ => hs_inj ?_
              exact ((Finset.mem_filter.mp hi₁).2).trans ((Finset.mem_filter.mp hi₂).2).symm
            rw [hcnt ((B j₁).2)] at hle1
            omega
          let π : Equiv.Perm (Fin 3) :=
            Equiv.ofBijective cB
              ((Fintype.bijective_iff_injective_and_card cB).mpr ⟨hcB_inj, rfl⟩)
          let B' : Fin 3 → Fin 2 × Fin g := fun i => ((B (π.symm i)).1, (A i).2)
          have hB_eq : (fun j => powerBasisVec u (B j)) =
              (fun i => powerBasisVec u (B' i)) ∘ π := by
            funext j
            change powerBasisVec u (B j) = powerBasisVec u (B' (π j))
            congr 1
            have h1 : π.symm (π j) = j := Equiv.symm_apply_apply π j
            refine Prod.ext (by simp [B', h1]) ?_
            change (B j).2 = (A (π j)).2
            exact (hcB j).symm
          have hpermS := iterPairContraction_perm_of_biWedgeSpan (powerLattice L 2) 3 hS_bi
              (fun j => powerBasisVec u (A j)) (fun i => powerBasisVec u (B' i)) 1 π
          have hpermC := iterPairContraction_perm_of_biWedgeSpan (powerLattice L 2) 3 hC_bi
              (fun j => powerBasisVec u (A j)) (fun i => powerBasisVec u (B' i)) 1 π
          dsimp only [Equiv.Perm.coe_one, Function.comp_id] at hpermS hpermC
          have hcfgA :=
            configA_contraction_eq L R hB u hu (fun j => (A j).1) (fun i => (B' i).1) hs_inj
          dsimp only at hcfgA
          change iterPairContraction 3 (fun j => powerBasisVec u (A j))
              (fun i => powerBasisVec u (B' i))
              ((torusDeRhamEquiv (powerLattice L 2) (2 * 3)).symm (strongWitness3 L u)) =
            iterPairContraction 3 (fun j => powerBasisVec u (A j))
              (fun i => powerBasisVec u (B' i))
              ((torusDeRhamEquiv (powerLattice L 2) (2 * 3)).symm (canonicalWitness3 L R g))
            at hcfgA
          rw [hB_eq, hpermS, hpermC, hcfgA]
        · obtain ⟨r₀, r₁, hr₀₁, hcA0, hcA1⟩ :=
            exists_two_one_sites_of_not_dist hnot_all_eq hdist
          have hcB0 : siteCount r₀ (Prod.snd ∘ B) = 2 := (hcnt r₀).symm.trans hcA0
          have hcB1 : siteCount r₁ (Prod.snd ∘ B) = 1 := (hcnt r₁).symm.trans hcA1
          obtain ⟨σA, qA, hσA⟩ := normalize_two_one_tuple hr₀₁ hinjA hcA0 hcA1
          obtain ⟨σB, qB, hσB⟩ := normalize_two_one_tuple hr₀₁ hinjB hcB0 hcB1
          let A₀ : Fin 3 → Fin 2 × Fin g := vec3 (0, r₀) (1, r₀) (qA, r₁)
          let B₀ : Fin 3 → Fin 2 × Fin g := vec3 (0, r₀) (1, r₀) (qB, r₁)
          have hA_eq : (fun j => powerBasisVec u (A j)) =
              (fun j => powerBasisVec u (A₀ j)) ∘ σA.symm := by
            funext j
            change powerBasisVec u (A j) = powerBasisVec u (A₀ (σA.symm j))
            rw [show A₀ = A ∘ σA from hσA.symm]
            simp
          have hB_eq : (fun j => powerBasisVec u (B j)) =
              (fun j => powerBasisVec u (B₀ j)) ∘ σB.symm := by
            funext j
            change powerBasisVec u (B j) = powerBasisVec u (B₀ (σB.symm j))
            rw [show B₀ = B ∘ σB from hσB.symm]
            simp
          have hcfgB := configB_contraction_eq L R hg hB u hu qA qB hr₀₁
          dsimp only at hcfgB
          change iterPairContraction 3 (fun j => powerBasisVec u (A₀ j))
              (fun j => powerBasisVec u (B₀ j))
              ((torusDeRhamEquiv (powerLattice L 2) (2 * 3)).symm (strongWitness3 L u)) =
            iterPairContraction 3 (fun j => powerBasisVec u (A₀ j))
              (fun j => powerBasisVec u (B₀ j))
              ((torusDeRhamEquiv (powerLattice L 2) (2 * 3)).symm (canonicalWitness3 L R g))
            at hcfgB
          rw [hA_eq, hB_eq,
            iterPairContraction_perm_of_biWedgeSpan (powerLattice L 2) 3 hS_bi
              (fun j => powerBasisVec u (A₀ j)) (fun j => powerBasisVec u (B₀ j))
              σA.symm σB.symm,
            iterPairContraction_perm_of_biWedgeSpan (powerLattice L 2) 3 hC_bi
              (fun j => powerBasisVec u (A₀ j)) (fun j => powerBasisVec u (B₀ j))
              σA.symm σB.symm,
            hcfgB]
      · have hexB : ∃ j₁ j₂ : Fin 3, j₁ ≠ j₂ ∧ B j₁ = B j₂ := by
          unfold Function.Injective at hinjB; push Not at hinjB
          obtain ⟨j₁, j₂, hEq, hne⟩ := hinjB; exact ⟨j₁, j₂, hne, hEq⟩
        obtain ⟨j₁, j₂, hne, hEq⟩ := hexB
        rw [iterPairContraction_eq_zero_of_dup_right (powerLattice L 2) 3 hS_bi _ _ hne
            (congrArg (powerBasisVec u) hEq),
          iterPairContraction_eq_zero_of_dup_right (powerLattice L 2) 3 hC_bi _ _ hne
            (congrArg (powerBasisVec u) hEq)]
    · have hexA : ∃ j₁ j₂ : Fin 3, j₁ ≠ j₂ ∧ A j₁ = A j₂ := by
        unfold Function.Injective at hinjA; push Not at hinjA
        obtain ⟨j₁, j₂, hEq, hne⟩ := hinjA; exact ⟨j₁, j₂, hne, hEq⟩
      obtain ⟨j₁, j₂, hne, hEq⟩ := hexA
      rw [iterPairContraction_eq_zero_of_dup_left (powerLattice L 2) 3 hS_bi _ _ hne
          (congrArg (powerBasisVec u) hEq),
        iterPairContraction_eq_zero_of_dup_left (powerLattice L 2) 3 hC_bi _ _ hne
          (congrArg (powerBasisVec u) hEq)]
  · exact (strongWitness3_eq_zero_of_siteCount_mismatch L u A B hcnt).trans
      (canonicalWitness3_eq_zero_of_siteCount_mismatch L R hB u hu A B hcnt).symm

theorem canonicalWitness3_mem_strongCanonical
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g : ℕ} (hg : 3 ≤ g) (hB : Nonempty (PrincipalMarking R (Fin g))) :
    canonicalWitness3 L R g ∈ StrongCanonicalCone L R 2 3 := by
  obtain ⟨u, hu⟩ := exists_riemannOrthonormalBasis R hB
  refine ⟨?_, canonicalWitness3_mem_canonicalCycleSpace L R g⟩
  rw [← strongWitness3_eq_canonicalWitness3 L R hg hB u hu]
  exact strongWitness3_mem_strongPositive L hg u

end StrongWitnessThree

/-! ### 3. Rank-`2` `hermiteSymBlock`, Vieta discriminant obstruction, and `θ₀^{k - 3}` lift -/

section VietaAndHigherCodimLift

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]

/-- Explicit pattern-matched `4`-tuple avoiding `Matrix.vecCons` simp overhead. -/
def vec4 {α : Type*} (x₀ x₁ x₂ x₃ : α) : Fin 4 → α
  | 0 => x₀
  | 1 => x₁
  | 2 => x₂
  | 3 => x₃

/-- First rank-`2` spanning vector `u₁(t) = (0, -(7 / 4 - t²), 0, 1)` of
`hermiteSymBlock(canonicalWitness3)`. -/
def u1WitnessVec (t : ℝ) : Fin 4 → ℝ := vec4 0 (-(7 / 4 - t ^ 2)) 0 1

/-- Second rank-`2` spanning vector `u₂(t) = (1 / 2 + 2 t², 0, 1, 0)` of
`hermiteSymBlock(canonicalWitness3)`. -/
def u2WitnessVec (t : ℝ) : Fin 4 → ℝ := vec4 (1 / 2 + 2 * t ^ 2) 0 1 0

/-- **Exact Rank-`2` `hermiteSymBlock` of `canonicalWitness3`**:
`hermiteSymBlock(canonicalWitness3 L R g) = 192 • (u₁ u₁^T + u₂ u₂^T)`. -/
theorem hermiteSymBlock_canonicalWitness3
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g : ℕ} (hg : 3 ≤ g) (hB : Nonempty (PrincipalMarking R (Fin g)))
    (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u)
    (i j : Fin 4) :
    hermiteSymBlock L hg u (canonicalWitness3 L R g) i j =
      192 * (u1WitnessVec (witnessParamT g) i * u1WitnessVec (witnessParamT g) j +
        u2WitnessVec (witnessParamT g) i * u2WitnessVec (witnessParamT g) j) := by
  unfold canonicalWitness3
  dsimp only
  simp only [hermiteSymBlock_add, hermiteSymBlock_real_smul, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul,
    hermiteSymBlock_canMonomial L R hg hB u hu (by decide : 3 + 0 ≤ 3),
    hermiteSymBlock_canMonomial L R hg hB u hu (by decide : 2 + 1 ≤ 3),
    hermiteSymBlock_canMonomial L R hg hB u hu (by decide : 1 + 2 ≤ 3),
    hermiteSymBlock_canMonomial L R hg hB u hu (by decide : 0 + 3 ≤ 3),
    hermiteSymBlock_canMonomial L R hg hB u hu (by decide : 1 + 0 ≤ 3),
    hermiteSymBlock_canMonomial L R hg hB u hu (by decide : 0 + 1 ≤ 3)]
  fin_cases i <;> fin_cases j <;>
    (dsimp only [u1WitnessVec, u2WitnessVec, vec4]
     norm_num
     try ring)

/-! #### Elementary symmetric polynomial calculus on `polySymCoeff` -/

private theorem polySymCoeff_zero (w : Fin 0 → Fin 2 → ℝ) (i : Fin 1) :
    polySymCoeff 0 w i = 1 := by
  fin_cases i
  unfold polySymCoeff
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro S _ hne
    exact False.elim (hne (Finset.eq_empty_of_isEmpty S))
  · intro hnot
    exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, rfl⟩))

private theorem polySymCoeff_perm (k : ℕ) (w : Fin k → Fin 2 → ℝ)
    (π : Equiv.Perm (Fin k)) (i : Fin (k + 1)) :
    polySymCoeff k (w ∘ π) i = polySymCoeff k w i := by
  unfold polySymCoeff
  let mapPerm : Finset (Fin k) ≃ Finset (Fin k) :=
    { toFun := fun S => S.map π.toEmbedding
      invFun := fun S => S.map π.symm.toEmbedding
      left_inv := fun S => by ext x; simp
      right_inv := fun S => by ext x; simp }
  refine Finset.sum_bij (fun S _ => mapPerm S) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mapPerm,
      Equiv.coe_fn_mk, Finset.card_map] at hS ⊢
    exact hS
  · intro S₁ _ S₂ _ h; exact mapPerm.injective h
  · intro S' hS'
    refine ⟨mapPerm.symm S', ?_, mapPerm.apply_symm_apply S'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mapPerm,
      Equiv.coe_fn_symm_mk, Finset.card_map] at hS' ⊢
    exact hS'
  · intro S _
    rw [← Equiv.prod_comp π.symm]
    refine Finset.prod_congr rfl fun m _ => by simp [mapPerm]

private theorem polySymCoeff_succ (k : ℕ) (w : Fin (k + 1) → Fin 2 → ℝ) (i : Fin (k + 2)) :
    polySymCoeff (k + 1) w i =
      (if hi : 1 ≤ i.1 then
        w 0 0 * polySymCoeff k (w ∘ Fin.succ) ⟨i.1 - 1, by omega⟩
      else 0) +
      (if hik : i.1 ≤ k then
        w 0 1 * polySymCoeff k (w ∘ Fin.succ) ⟨i.1, by omega⟩
      else 0) := by
  unfold polySymCoeff
  rw [← Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun S : Finset (Fin (k + 1)) => S.card = i.1))
    (fun S => (0 : Fin (k + 1)) ∈ S)]
  congr 1
  · by_cases hi : 1 ≤ i.1
    · simp only [hi, ↓reduceDIte, Finset.mul_sum]
      refine Finset.sum_bij
        (fun S _ => Finset.univ.filter (fun r : Fin k => r.succ ∈ S))
        ?_ ?_ ?_ ?_
      · intro S hS
        obtain ⟨hcard, h0⟩ := Finset.mem_filter.mp hS
        have hScard : S.card = i.1 := (Finset.mem_filter.mp hcard).2
        have hEqS : S = insert 0
            ((Finset.univ.filter (fun r : Fin k => r.succ ∈ S)).map (Fin.succEmb k)) := by
          ext m
          cases m using Fin.cases with
          | zero => simp [h0]
          | succ r => simp
        have hnot0 : (0 : Fin (k + 1)) ∉
            (Finset.univ.filter (fun r : Fin k => r.succ ∈ S)).map (Fin.succEmb k) := by
          simp
        have hc := congrArg Finset.card hEqS
        rw [hScard, Finset.card_insert_of_notMem hnot0, Finset.card_map] at hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · intro S₁ hS₁ S₂ hS₂ hEq
        have h0₁ : (0 : Fin (k + 1)) ∈ S₁ := (Finset.mem_filter.mp hS₁).2
        have h0₂ : (0 : Fin (k + 1)) ∈ S₂ := (Finset.mem_filter.mp hS₂).2
        ext m
        cases m using Fin.cases with
        | zero => simp [h0₁, h0₂]
        | succ r =>
            have := Finset.ext_iff.mp hEq r
            simpa using this
      · intro S' hS'
        have hS'card : S'.card = i.1 - 1 := (Finset.mem_filter.mp hS').2
        let S : Finset (Fin (k + 1)) := insert 0 (S'.map (Fin.succEmb k))
        have hnot0 : (0 : Fin (k + 1)) ∉ S'.map (Fin.succEmb k) := by simp
        refine ⟨S, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ S, ?_⟩,
            Finset.mem_insert_self 0 _⟩
          rw [Finset.card_insert_of_notMem hnot0, Finset.card_map, hS'card]
          omega
        · ext r; simp [S]
      · intro S hS
        have h0 : (0 : Fin (k + 1)) ∈ S := (Finset.mem_filter.mp hS).2
        rw [Fin.prod_univ_succ, ite_eq_left h0]
        congr 1
        refine Finset.prod_congr rfl fun r _ => by simp
    · simp only [hi, ↓reduceDIte]
      refine Finset.sum_eq_zero fun S hS => ?_
      obtain ⟨hcard, h0⟩ := Finset.mem_filter.mp hS
      have hScard : S.card = i.1 := (Finset.mem_filter.mp hcard).2
      have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨0, h0⟩
      omega
  · by_cases hik : i.1 ≤ k
    · simp only [hik, ↓reduceDIte, Finset.mul_sum]
      refine Finset.sum_bij
        (fun S _ => Finset.univ.filter (fun r : Fin k => r.succ ∈ S))
        ?_ ?_ ?_ ?_
      · intro S hS
        obtain ⟨hcard, hn0⟩ := Finset.mem_filter.mp hS
        have hScard : S.card = i.1 := (Finset.mem_filter.mp hcard).2
        have hEqS : S =
            (Finset.univ.filter (fun r : Fin k => r.succ ∈ S)).map (Fin.succEmb k) := by
          ext m
          cases m using Fin.cases with
          | zero => simp [hn0]
          | succ r => simp
        have hc := congrArg Finset.card hEqS
        rw [hScard, Finset.card_map] at hc
        simp [hc.symm]
      · intro S₁ hS₁ S₂ hS₂ hEq
        have hn0₁ : (0 : Fin (k + 1)) ∉ S₁ := (Finset.mem_filter.mp hS₁).2
        have hn0₂ : (0 : Fin (k + 1)) ∉ S₂ := (Finset.mem_filter.mp hS₂).2
        ext m
        cases m using Fin.cases with
        | zero => simp [hn0₁, hn0₂]
        | succ r =>
            have := Finset.ext_iff.mp hEq r
            simpa using this
      · intro S' hS'
        have hS'card : S'.card = i.1 := (Finset.mem_filter.mp hS').2
        let S : Finset (Fin (k + 1)) := S'.map (Fin.succEmb k)
        refine ⟨S, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ S, ?_⟩, ?_⟩
          · rw [Finset.card_map, hS'card]
          · simp [S]
        · ext r; simp [S]
      · intro S hS
        have hn0 : (0 : Fin (k + 1)) ∉ S := (Finset.mem_filter.mp hS).2
        rw [Fin.prod_univ_succ, ite_eq_right hn0]
        congr 1
        refine Finset.prod_congr rfl fun r _ => by simp
    · simp only [hik, ↓reduceDIte]
      refine Finset.sum_eq_zero fun S hS => ?_
      obtain ⟨hcard, hn0⟩ := Finset.mem_filter.mp hS
      have hScard : S.card = i.1 := (Finset.mem_filter.mp hcard).2
      have hi_eq : i.1 = k + 1 := by omega
      have huniv : S = Finset.univ :=
        Finset.eq_univ_of_card S (by simpa [hi_eq] using hScard)
      exact False.elim (hn0 (huniv ▸ Finset.mem_univ 0))

private theorem polySymCoeff_zero_idx :
    ∀ (k : ℕ) (w : Fin k → Fin 2 → ℝ),
      polySymCoeff k w 0 = ∏ m : Fin k, w m 1
  | 0, w => by simp [polySymCoeff_zero]
  | k + 1, w => by
      rw [polySymCoeff_succ k w 0, Fin.prod_univ_succ]
      simp [polySymCoeff_zero_idx k (w ∘ Fin.succ)]

private theorem polySymCoeff_three_explicit (w : Fin 3 → Fin 2 → ℝ) :
    polySymCoeff 3 w 0 = w 0 1 * w 1 1 * w 2 1 ∧
    polySymCoeff 3 w 1 =
      w 0 0 * w 1 1 * w 2 1 + w 0 1 * w 1 0 * w 2 1 + w 0 1 * w 1 1 * w 2 0 ∧
    polySymCoeff 3 w 2 =
      w 0 0 * w 1 0 * w 2 1 + w 0 0 * w 1 1 * w 2 0 + w 0 1 * w 1 0 * w 2 0 ∧
    polySymCoeff 3 w 3 = w 0 0 * w 1 0 * w 2 0 := by
  have hv3 : (3 : Fin 4).1 = 3 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [polySymCoeff_succ 2 w]
     simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hv3,
       polySymCoeff_succ 1, polySymCoeff_succ 0, polySymCoeff_zero]
     norm_num
     ring)

/-- If `polySymCoeff (m + 3) w i = 0` for all `i < m`, then `polySymCoeff (m + 3) w` on the top `4`
indices `m .. m + 3` is a scalar multiple `λ • polySymCoeff 3 w'` of a `3`-factor product. -/
private theorem polySymCoeff_factor_prefix :
    ∀ (m : ℕ) (w : Fin (m + 3) → Fin 2 → ℝ),
      (∀ i : Fin (m + 4), i.1 < m → polySymCoeff (m + 3) w i = 0) →
      ∃ (lam : ℝ) (w' : Fin 3 → Fin 2 → ℝ),
        ∀ d : Fin 4, polySymCoeff (m + 3) w ⟨m + d.1, by omega⟩ = lam * polySymCoeff 3 w' d
  | 0, w, _ => ⟨1, w, fun d => by simp⟩
  | m + 1, w, hzero => by
      have h0 : polySymCoeff (m + 4) w 0 = 0 := hzero 0 (by simp)
      rw [polySymCoeff_zero_idx] at h0
      obtain ⟨n₀, _, hn₀⟩ := Finset.prod_eq_zero_iff.mp h0
      let π : Equiv.Perm (Fin (m + 4)) := Equiv.swap 0 n₀
      let w₁ : Fin (m + 4) → Fin 2 → ℝ := w ∘ π
      have hw₁_01 : w₁ 0 1 = 0 := by simp [w₁, π, hn₀]
      have hw₁_succ (j : Fin (m + 4)) :
          polySymCoeff (m + 4) w j.succ =
            w₁ 0 0 * polySymCoeff (m + 3) (w₁ ∘ Fin.succ) j := by
        rw [← polySymCoeff_perm (m + 4) w π j.succ, polySymCoeff_succ (m + 3) w₁ j.succ]
        have h1 : 1 ≤ j.succ.1 := by simp [Fin.val_succ]
        have hcond :
            (if _ : j.succ.1 ≤ m + 3 then
              w₁ 0 1 * polySymCoeff (m + 3) (w₁ ∘ Fin.succ) ⟨j.succ.1, by omega⟩
            else 0) = 0 := by
          split_ifs <;> simp [hw₁_01]
        rw [hcond, add_zero]
        simp only [h1, ↓reduceDIte]
        congr 2
      by_cases hw₁_00 : w₁ 0 0 = 0
      · refine ⟨0, fun _ _ => 0, fun d => ?_⟩
        let j : Fin (m + 4) := ⟨m + d.1, by omega⟩
        have hidx : (⟨m + 1 + d.1, by omega⟩ : Fin (m + 5)) = j.succ :=
          Fin.ext (by dsimp [j]; omega)
        rw [hidx, hw₁_succ j, hw₁_00, zero_mul, zero_mul]
      · have hsub_zero (j : Fin (m + 4)) (hj : j.1 < m) :
            polySymCoeff (m + 3) (w₁ ∘ Fin.succ) j = 0 := by
          have hs : polySymCoeff (m + 4) w j.succ = 0 :=
            hzero j.succ (by simp [Fin.val_succ]; omega)
          rw [hw₁_succ j] at hs
          exact (mul_eq_zero.mp hs).resolve_left hw₁_00
        obtain ⟨lam, w', hw'⟩ := polySymCoeff_factor_prefix m (w₁ ∘ Fin.succ) hsub_zero
        refine ⟨w₁ 0 0 * lam, w', fun d => ?_⟩
        let j : Fin (m + 4) := ⟨m + d.1, by omega⟩
        have hidx : (⟨m + 1 + d.1, by omega⟩ : Fin (m + 5)) = j.succ :=
          Fin.ext (by dsimp [j]; omega)
        rw [hidx, hw₁_succ j, hw' d, mul_assoc]

/-- **Vieta Cubic Discriminant Bound on `span(u₁(t), u₂(t))`**:
For any `t ≠ 0`, `a = 7 / 4 - t²`, `b = 1 / 2 + 2 t²`, and `w : Fin 3 → Fin 2 → ℝ` whose
`c = polySymCoeff 3 w` lies in `span(u₁(t), u₂(t))` (`c 0 = b * c 2`, `c 1 = -a * c 3`), we have
`(c 2)² ≤ (c 3)²`, with strict inequality `(c 2)² < (c 3)²` whenever `c 3 ≠ 0`. -/
private theorem polySymCoeff_three_vieta_bound {t : ℝ} (ht : t ≠ 0)
    (w : Fin 3 → Fin 2 → ℝ)
    (hk1 : polySymCoeff 3 w 0 - (1 / 2 + 2 * t ^ 2) * polySymCoeff 3 w 2 = 0)
    (hk2 : polySymCoeff 3 w 1 + (7 / 4 - t ^ 2) * polySymCoeff 3 w 3 = 0) :
    (polySymCoeff 3 w 2) ^ 2 ≤ (polySymCoeff 3 w 3) ^ 2 ∧
      (polySymCoeff 3 w 3 ≠ 0 → (polySymCoeff 3 w 2) ^ 2 < (polySymCoeff 3 w 3) ^ 2) := by
  obtain ⟨hc0, hc1, hc2, hc3⟩ := polySymCoeff_three_explicit w
  have hb_pos : (0 : ℝ) < 1 / 2 + 2 * t ^ 2 := by positivity
  by_cases hc3_zero : polySymCoeff 3 w 3 = 0
  · have hc1_zero : polySymCoeff 3 w 1 = 0 := by
      have hk2' := hk2; rw [hc3_zero, mul_zero, add_zero] at hk2'; exact hk2'
    have hc2_zero : polySymCoeff 3 w 2 = 0 := by
      have hprod0 : w 0 0 * w 1 0 * w 2 0 = 0 := hc3.symm.trans hc3_zero
      have hzero_of_mul {x : ℝ} (hx : (1 / 2 + 2 * t ^ 2) * x ^ 2 ≤ 0) : x = 0 := by
        by_contra hne
        have hpos : 0 < (1 / 2 + 2 * t ^ 2) * x ^ 2 := mul_pos hb_pos (sq_pos_of_ne_zero hne)
        linarith
      rcases mul_eq_zero.mp hprod0 with h01 | hw20
      · rcases mul_eq_zero.mp h01 with hw00 | hw10
        · have hid : (w 0 1 * w 1 0 * w 2 1) ^ 2 + (1 / 2 + 2 * t ^ 2) * (polySymCoeff 3 w 2) ^ 2 =
              (w 0 1 * w 1 0 * w 2 1) * polySymCoeff 3 w 1 -
                polySymCoeff 3 w 2 *
                  (polySymCoeff 3 w 0 - (1 / 2 + 2 * t ^ 2) * polySymCoeff 3 w 2) := by
            rw [hc0, hc1, hc2, hw00]; ring
          rw [hc1_zero, hk1, mul_zero, mul_zero, sub_zero] at hid
          exact hzero_of_mul (by linarith [sq_nonneg (w 0 1 * w 1 0 * w 2 1)])
        · have hid : (w 0 0 * w 1 1 * w 2 1) ^ 2 + (1 / 2 + 2 * t ^ 2) * (polySymCoeff 3 w 2) ^ 2 =
              (w 0 0 * w 1 1 * w 2 1) * polySymCoeff 3 w 1 -
                polySymCoeff 3 w 2 *
                  (polySymCoeff 3 w 0 - (1 / 2 + 2 * t ^ 2) * polySymCoeff 3 w 2) := by
            rw [hc0, hc1, hc2, hw10]; ring
          rw [hc1_zero, hk1, mul_zero, mul_zero, sub_zero] at hid
          exact hzero_of_mul (by linarith [sq_nonneg (w 0 0 * w 1 1 * w 2 1)])
      · have hid : (w 0 0 * w 1 1 * w 2 1) ^ 2 + (1 / 2 + 2 * t ^ 2) * (polySymCoeff 3 w 2) ^ 2 =
            (w 0 0 * w 1 1 * w 2 1) * polySymCoeff 3 w 1 -
              polySymCoeff 3 w 2 *
                (polySymCoeff 3 w 0 - (1 / 2 + 2 * t ^ 2) * polySymCoeff 3 w 2) := by
          rw [hc0, hc1, hc2, hw20]; ring
        rw [hc1_zero, hk1, mul_zero, mul_zero, sub_zero] at hid
        exact hzero_of_mul (by linarith [sq_nonneg (w 0 0 * w 1 1 * w 2 1)])
    exact ⟨by simp [hc2_zero, hc3_zero], fun hne => absurd hc3_zero hne⟩
  · suffices hlt : (polySymCoeff 3 w 2) ^ 2 < (polySymCoeff 3 w 3) ^ 2 from
      ⟨le_of_lt hlt, fun _ => hlt⟩
    have hprod_ne : w 0 0 * w 1 0 * w 2 0 ≠ 0 := fun h => hc3_zero (hc3.trans h)
    have hw00 : w 0 0 ≠ 0 := fun h => hprod_ne (by simp [h])
    have hw10 : w 1 0 ≠ 0 := fun h => hprod_ne (by simp [h])
    have hw20 : w 2 0 ≠ 0 := fun h => hprod_ne (by simp [h])
    let r₀ : ℝ := -w 0 1 / w 0 0
    let r₁ : ℝ := -w 1 1 / w 1 0
    let r₂ : ℝ := -w 2 1 / w 2 0
    let μ : ℝ := polySymCoeff 3 w 2 / polySymCoeff 3 w 3
    have hr0_eq : w 0 1 = -r₀ * w 0 0 := by dsimp [r₀]; field_simp
    have hr1_eq : w 1 1 = -r₁ * w 1 0 := by dsimp [r₁]; field_simp
    have hr2_eq : w 2 1 = -r₂ * w 2 0 := by dsimp [r₂]; field_simp
    have hμ_vieta : μ = -(r₀ + r₁ + r₂) := by
      dsimp [μ]
      rw [hc2, hc3, hr0_eq, hr1_eq, hr2_eq]
      field_simp
      ring
    have ha_vieta : -(7 / 4 - t ^ 2) = r₀ * r₁ + r₁ * r₂ + r₂ * r₀ := by
      have h1 : polySymCoeff 3 w 1 = -(7 / 4 - t ^ 2) * polySymCoeff 3 w 3 := by linarith
      have h2 : polySymCoeff 3 w 1 / polySymCoeff 3 w 3 = -(7 / 4 - t ^ 2) := by
        rw [h1, mul_div_cancel_right₀ _ hc3_zero]
      rw [← h2, hc1, hc3, hr0_eq, hr1_eq, hr2_eq]
      field_simp
      ring
    have hb_vieta : (1 / 2 + 2 * t ^ 2) * μ = -(r₀ * r₁ * r₂) := by
      have h1 : polySymCoeff 3 w 0 = (1 / 2 + 2 * t ^ 2) * polySymCoeff 3 w 2 := by linarith
      dsimp [μ]
      rw [mul_div_assoc', ← h1, hc0, hc3, hr0_eq, hr1_eq, hr2_eq]
      field_simp
    have hdisc_nonneg :
        0 ≤ -t ^ 2 * (4 * t ^ 2 + 25) ^ 2 / 4 -
          (1136 * t ^ 4 + 2040 * t ^ 2 + 375) / 16 * (μ ^ 2 - 1) -
          2 * (4 * t ^ 2 + 1) * (μ ^ 2 - 1) ^ 2 := by
      let p : ℝ := (1 / 2 + 2 * t ^ 2) * μ
      have hp : p = -(r₀ * r₁ * r₂) := hb_vieta
      have hdisc_id :
          ((r₀ - r₁) * (r₁ - r₂) * (r₂ - r₀)) ^ 2 =
            μ ^ 2 * (-(7 / 4 - t ^ 2)) ^ 2 - 4 * (-(7 / 4 - t ^ 2)) ^ 3 -
              4 * μ ^ 3 * p - 27 * p ^ 2 +
              18 * μ * (-(7 / 4 - t ^ 2)) * p := by
        rw [hp, hμ_vieta, ha_vieta]; ring
      have hdisc_expand :
          μ ^ 2 * (-(7 / 4 - t ^ 2)) ^ 2 - 4 * (-(7 / 4 - t ^ 2)) ^ 3 -
              4 * μ ^ 3 * p - 27 * p ^ 2 +
              18 * μ * (-(7 / 4 - t ^ 2)) * p =
            -t ^ 2 * (4 * t ^ 2 + 25) ^ 2 / 4 -
              (1136 * t ^ 4 + 2040 * t ^ 2 + 375) / 16 * (μ ^ 2 - 1) -
              2 * (4 * t ^ 2 + 1) * (μ ^ 2 - 1) ^ 2 := by
        dsimp [p]; ring
      rw [← hdisc_expand, ← hdisc_id]
      exact sq_nonneg _
    have hμ_lt : μ ^ 2 < 1 := by
      by_contra hge
      push Not at hge
      have hd_nonneg : 0 ≤ μ ^ 2 - 1 := sub_nonneg.mpr hge
      have ht2_pos : 0 < t ^ 2 := sq_pos_of_ne_zero ht
      have hterm1_pos : 0 < t ^ 2 * (4 * t ^ 2 + 25) ^ 2 / 4 := by positivity
      have hterm2_nonneg : 0 ≤ (1136 * t ^ 4 + 2040 * t ^ 2 + 375) / 16 * (μ ^ 2 - 1) := by
        positivity
      have hterm3_nonneg : 0 ≤ 2 * (4 * t ^ 2 + 1) * (μ ^ 2 - 1) ^ 2 := by positivity
      linarith
    have hc3_sq_pos : 0 < (polySymCoeff 3 w 3) ^ 2 := sq_pos_of_ne_zero hc3_zero
    have hmul_eq : (polySymCoeff 3 w 2) ^ 2 = μ ^ 2 * (polySymCoeff 3 w 3) ^ 2 := by
      dsimp [μ]
      field_simp
    nlinarith

/-- The shifted codimension-`k` witness `θ₀^{k - 3} ⌣ canonicalWitness3 L R g` does not lie in
`SymPsef1CanonicalCone L R 2 k` for any `3 ≤ k ≤ g`. -/
theorem cupFactorTheta0To_canonicalWitness3_not_symPsef1
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g k : ℕ} (hk : 3 ≤ k) (hkg : k ≤ g) (hB : Nonempty (PrincipalMarking R (Fin g))) :
    cupFactorTheta0To L R 3 (canonicalWitness3 L R g) k ∉ SymPsef1CanonicalCone L R 2 k := by
  obtain ⟨m₀, rfl⟩ : ∃ m₀ : ℕ, k = m₀ + 3 := ⟨k - 3, by omega⟩
  intro hmem
  have hg : 3 ≤ g := Nat.le_trans hk hkg
  rw [symPsef1Canonical_two_eq_rankOneProductCone L R (by omega : 1 ≤ g) hB (m₀ + 3)] at hmem
  obtain ⟨m, wt, v, hwt, hEq⟩ := hmem
  obtain ⟨u, hu⟩ := exists_riemannOrthonormalBasis R hB
  let α_k := cupFactorTheta0To L R 3 (canonicalWitness3 L R g) (m₀ + 3)
  have hcan3 : canonicalWitness3 L R g ∈ CanonicalCycleSpace L R 2 3 :=
    canonicalWitness3_mem_canonicalCycleSpace L R g
  let idx (d : Fin 4) : Fin (m₀ + 4) := ⟨m₀ + d.1, by omega⟩
  let t : ℝ := witnessParamT g
  have ht_ne : t ≠ 0 := by
    dsimp [t, witnessParamT]
    have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
    positivity
  let S : ℝ := (Nat.factorial (m₀ + 3) : ℝ) / (Nat.factorial 3 : ℝ)
  have hfac_k_pos : (0 : ℝ) < (Nat.factorial (m₀ + 3) : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (m₀ + 3))
  have hS_pos : 0 < S :=
    div_pos hfac_k_pos (Nat.cast_pos.mpr (Nat.factorial_pos 3))
  have hMat_eq (i j : Fin (m₀ + 4)) :
      hermiteSymBlock L hkg u α_k i j =
        ∑ r : Fin m, wt r * (Nat.factorial (m₀ + 3) : ℝ) *
          polySymCoeff (m₀ + 3) (v r) i * polySymCoeff (m₀ + 3) (v r) j := by
    change hermiteSymBlock L hkg u
      (cupFactorTheta0To L R 3 (canonicalWitness3 L R g) (m₀ + 3)) i j = _
    rw [hEq, hermiteSymBlock_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hermiteSymBlock_real_smul, Matrix.smul_apply, smul_eq_mul,
      hermiteSymBlock_iterCup_rankOneDivisor L R hkg hB u hu (v r) i j]
    ring
  have hBlock (d₁ d₂ : Fin 4) :
      hermiteSymBlock L hkg u α_k (idx d₁) (idx d₂) =
        S * (192 * (u1WitnessVec t d₁ * u1WitnessVec t d₂ +
          u2WitnessVec t d₁ * u2WitnessVec t d₂)) := by
    dsimp [α_k]
    rw [hermiteSymBlock_cupFactorTheta0To L R hk hkg hB u hu hcan3 (idx d₁) (idx d₂)]
    have h1 : m₀ + 3 - 3 ≤ (idx d₁).1 := by simp [idx]
    have h2 : m₀ + 3 - 3 ≤ (idx d₂).1 := by simp [idx]
    simp only [h1, h2, ↓reduceDIte]
    have he1 : (⟨(idx d₁).1 - (m₀ + 3 - 3), by omega⟩ : Fin 4) = d₁ :=
      Fin.ext (by simp [idx])
    have he2 : (⟨(idx d₂).1 - (m₀ + 3 - 3), by omega⟩ : Fin 4) = d₂ :=
      Fin.ext (by simp [idx])
    rw [he1, he2, hermiteSymBlock_canonicalWitness3 L R hg hB u hu d₁ d₂]
  have hprefix_zero (r : Fin m) (hr : 0 < wt r) (i : Fin (m₀ + 4)) (hi : i.1 < m₀) :
      polySymCoeff (m₀ + 3) (v r) i = 0 := by
    have hLHS0 : hermiteSymBlock L hkg u α_k i i = 0 := by
      dsimp [α_k]
      rw [hermiteSymBlock_cupFactorTheta0To L R hk hkg hB u hu hcan3 i i]
      have hnot : ¬(m₀ + 3 - 3 ≤ i.1) := by omega
      simp only [hnot, ↓reduceDIte]
    rw [hMat_eq i i] at hLHS0
    have hnonneg (q : Fin m) :
        0 ≤ wt q * (Nat.factorial (m₀ + 3) : ℝ) *
          polySymCoeff (m₀ + 3) (v q) i * polySymCoeff (m₀ + 3) (v q) i := by
      have h1 : 0 ≤ wt q * (Nat.factorial (m₀ + 3) : ℝ) :=
        mul_nonneg (hwt q) (le_of_lt hfac_k_pos)
      have h2 : 0 ≤ (polySymCoeff (m₀ + 3) (v q) i) ^ 2 := sq_nonneg _
      nlinarith
    have hterm0 :
        wt r * (Nat.factorial (m₀ + 3) : ℝ) *
          polySymCoeff (m₀ + 3) (v r) i * polySymCoeff (m₀ + 3) (v r) i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun q _ => hnonneg q).mp hLHS0 r (Finset.mem_univ r)
    have hpos_wt : wt r * (Nat.factorial (m₀ + 3) : ℝ) ≠ 0 := (mul_pos hr hfac_k_pos).ne'
    have hsq0 : polySymCoeff (m₀ + 3) (v r) i * polySymCoeff (m₀ + 3) (v r) i = 0 := by
      have : (wt r * (Nat.factorial (m₀ + 3) : ℝ)) *
          (polySymCoeff (m₀ + 3) (v r) i * polySymCoeff (m₀ + 3) (v r) i) = 0 := by
        linarith
      exact (mul_eq_zero.mp this).resolve_left hpos_wt
    exact mul_self_eq_zero.mp hsq0
  let w₁ : Fin 4 → ℝ := vec4 1 0 (-(1 / 2 + 2 * t ^ 2)) 0
  let w₂ : Fin 4 → ℝ := vec4 0 1 0 (7 / 4 - t ^ 2)
  have hker_quad (w : Fin 4 → ℝ)
      (hu1 : (∑ d : Fin 4, w d * u1WitnessVec t d) = 0)
      (hu2 : (∑ d : Fin 4, w d * u2WitnessVec t d) = 0)
      (r : Fin m) (hr : 0 < wt r) :
      (∑ d : Fin 4, w d * polySymCoeff (m₀ + 3) (v r) (idx d)) = 0 := by
    have hQ0 :
        (∑ d₁ : Fin 4, ∑ d₂ : Fin 4,
          w d₁ * hermiteSymBlock L hkg u α_k (idx d₁) (idx d₂) * w d₂) = 0 := by
      simp_rw [hBlock]
      have hrew :
          (∑ d₁ : Fin 4, ∑ d₂ : Fin 4,
            w d₁ * (S * (192 * (u1WitnessVec t d₁ * u1WitnessVec t d₂ +
              u2WitnessVec t d₁ * u2WitnessVec t d₂))) * w d₂) =
          192 * S * ((∑ d : Fin 4, w d * u1WitnessVec t d) ^ 2 +
            (∑ d : Fin 4, w d * u2WitnessVec t d) ^ 2) := by
        simp only [Fin.sum_univ_four]
        ring
      rw [hrew, hu1, hu2]
      ring
    have hQsum' :
        (∑ d₁ : Fin 4, ∑ d₂ : Fin 4,
          w d₁ * hermiteSymBlock L hkg u α_k (idx d₁) (idx d₂) * w d₂) =
        ∑ q : Fin m, wt q * (Nat.factorial (m₀ + 3) : ℝ) *
          (∑ d : Fin 4, w d * polySymCoeff (m₀ + 3) (v q) (idx d)) ^ 2 := by
      trans ∑ d₁ : Fin 4, ∑ d₂ : Fin 4, ∑ q : Fin m,
          wt q * (Nat.factorial (m₀ + 3) : ℝ) *
            (w d₁ * polySymCoeff (m₀ + 3) (v q) (idx d₁)) *
            (w d₂ * polySymCoeff (m₀ + 3) (v q) (idx d₂))
      · refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
        rw [hMat_eq, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => by ring
      · conv_lhs => arg 2; ext d₁; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp only [Fin.sum_univ_four]
        ring
    rw [hQsum'] at hQ0
    have hnonneg (q : Fin m) :
        0 ≤ wt q * (Nat.factorial (m₀ + 3) : ℝ) *
          (∑ d : Fin 4, w d * polySymCoeff (m₀ + 3) (v q) (idx d)) ^ 2 :=
      mul_nonneg (mul_nonneg (hwt q) (le_of_lt hfac_k_pos)) (sq_nonneg _)
    have hterm0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun q _ => hnonneg q).mp hQ0 r (Finset.mem_univ r)
    have hpos_wt : wt r * (Nat.factorial (m₀ + 3) : ℝ) ≠ 0 := (mul_pos hr hfac_k_pos).ne'
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm0).resolve_left hpos_wt)
  have hw1_u1 : (∑ d : Fin 4, w₁ d * u1WitnessVec t d) = 0 := by
    simp [Fin.sum_univ_four, w₁, u1WitnessVec, vec4]
  have hw1_u2 : (∑ d : Fin 4, w₁ d * u2WitnessVec t d) = 0 := by
    simp only [Fin.sum_univ_four]; dsimp [w₁, u2WitnessVec, vec4]; ring
  have hw2_u1 : (∑ d : Fin 4, w₂ d * u1WitnessVec t d) = 0 := by
    simp only [Fin.sum_univ_four]; dsimp [w₂, u1WitnessVec, vec4]; ring
  have hw2_u2 : (∑ d : Fin 4, w₂ d * u2WitnessVec t d) = 0 := by
    simp [Fin.sum_univ_four, w₂, u2WitnessVec, vec4]
  have hper_r (r : Fin m) :
      wt r * (Nat.factorial (m₀ + 3) : ℝ) * (polySymCoeff (m₀ + 3) (v r) (idx 2)) ^ 2 ≤
        wt r * (Nat.factorial (m₀ + 3) : ℝ) * (polySymCoeff (m₀ + 3) (v r) (idx 3)) ^ 2 ∧
      (0 < wt r → polySymCoeff (m₀ + 3) (v r) (idx 3) ≠ 0 →
        wt r * (Nat.factorial (m₀ + 3) : ℝ) * (polySymCoeff (m₀ + 3) (v r) (idx 2)) ^ 2 <
          wt r * (Nat.factorial (m₀ + 3) : ℝ) * (polySymCoeff (m₀ + 3) (v r) (idx 3)) ^ 2) := by
    by_cases hr : 0 < wt r
    · obtain ⟨lam, w', hw'⟩ := polySymCoeff_factor_prefix m₀ (v r) (hprefix_zero r hr)
      have hfactor (d : Fin 4) :
          polySymCoeff (m₀ + 3) (v r) (idx d) = lam * polySymCoeff 3 w' d := hw' d
      by_cases hlam : lam = 0
      · simp [hfactor 2, hfactor 3, hlam]
      · have hq1 := hker_quad w₁ hw1_u1 hw1_u2 r hr
        have hq2 := hker_quad w₂ hw2_u1 hw2_u2 r hr
        simp only [Fin.sum_univ_four, hfactor] at hq1 hq2
        dsimp only [w₁, w₂, vec4] at hq1 hq2
        have hk1_w' : polySymCoeff 3 w' 0 - (1 / 2 + 2 * t ^ 2) * polySymCoeff 3 w' 2 = 0 := by
          have : lam * (polySymCoeff 3 w' 0 - (1 / 2 + 2 * t ^ 2) * polySymCoeff 3 w' 2) = 0 := by
            linarith
          exact (mul_eq_zero.mp this).resolve_left hlam
        have hk2_w' : polySymCoeff 3 w' 1 + (7 / 4 - t ^ 2) * polySymCoeff 3 w' 3 = 0 := by
          have : lam * (polySymCoeff 3 w' 1 + (7 / 4 - t ^ 2) * polySymCoeff 3 w' 3) = 0 := by
            linarith
          exact (mul_eq_zero.mp this).resolve_left hlam
        obtain ⟨hle_w', hlt_w'⟩ := polySymCoeff_three_vieta_bound ht_ne w' hk1_w' hk2_w'
        have hpos_c : 0 < wt r * (Nat.factorial (m₀ + 3) : ℝ) * lam ^ 2 :=
          mul_pos (mul_pos hr hfac_k_pos) (sq_pos_of_ne_zero hlam)
        refine ⟨?_, fun _ hne3 => ?_⟩
        · rw [hfactor 2, hfactor 3]; nlinarith
        · have hw'3_ne : polySymCoeff 3 w' 3 ≠ 0 := fun h0 => hne3 (by simp [hfactor 3, h0])
          have hstrict := hlt_w' hw'3_ne
          rw [hfactor 2, hfactor 3]; nlinarith
    · have hr0 : wt r = 0 := le_antisymm (not_lt.mp hr) (hwt r)
      simp [hr0]
  have hdiag2 : hermiteSymBlock L hkg u α_k (idx 2) (idx 2) = 192 * S := by
    rw [hBlock 2 2]
    dsimp [u1WitnessVec, u2WitnessVec, vec4]
    ring
  have hdiag3 : hermiteSymBlock L hkg u α_k (idx 3) (idx 3) = 192 * S := by
    rw [hBlock 3 3]
    dsimp [u1WitnessVec, u2WitnessVec, vec4]
    ring
  have hex_active : ∃ r₀ : Fin m, 0 < wt r₀ ∧ polySymCoeff (m₀ + 3) (v r₀) (idx 3) ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hsum0 :
        (∑ r : Fin m, wt r * (Nat.factorial (m₀ + 3) : ℝ) *
          polySymCoeff (m₀ + 3) (v r) (idx 3) * polySymCoeff (m₀ + 3) (v r) (idx 3)) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hr : 0 < wt r
      · simp [hnone r hr]
      · have hr0 : wt r = 0 := le_antisymm (not_lt.mp hr) (hwt r)
        simp [hr0]
    have hpos192 : (0 : ℝ) < 192 * S := by positivity
    linarith [hMat_eq (idx 3) (idx 3)]
  obtain ⟨r₀, hr₀_pos, hr₀_ne⟩ := hex_active
  have hlt_sum :
      (∑ r : Fin m,
        wt r * (Nat.factorial (m₀ + 3) : ℝ) * (polySymCoeff (m₀ + 3) (v r) (idx 2)) ^ 2) <
        ∑ r : Fin m,
          wt r * (Nat.factorial (m₀ + 3) : ℝ) * (polySymCoeff (m₀ + 3) (v r) (idx 3)) ^ 2 :=
    Finset.sum_lt_sum (fun r _ => (hper_r r).1)
      ⟨r₀, Finset.mem_univ r₀, (hper_r r₀).2 hr₀_pos hr₀_ne⟩
  have heq2 :
      hermiteSymBlock L hkg u α_k (idx 2) (idx 2) =
        ∑ r : Fin m,
          wt r * (Nat.factorial (m₀ + 3) : ℝ) * (polySymCoeff (m₀ + 3) (v r) (idx 2)) ^ 2 := by
    rw [hMat_eq]; refine Finset.sum_congr rfl fun r _ => by ring
  have heq3 :
      hermiteSymBlock L hkg u α_k (idx 3) (idx 3) =
        ∑ r : Fin m,
          wt r * (Nat.factorial (m₀ + 3) : ℝ) * (polySymCoeff (m₀ + 3) (v r) (idx 3)) ^ 2 := by
    rw [hMat_eq]; refine Finset.sum_congr rfl fun r _ => by ring
  linarith

/-- **Higher-Codimension Strict Separation `Sym^k Psef¹_can(A^e) ⊂ Strong^k_can(A^e)`**
(`3 ≤ k ≤ g`, `e ≥ 2`), completing the first strict inclusion of
`Claim.rempelSection1_higherCodimensionStrictSeparation`. -/
theorem higherCodim_symPsef1Canonical_ssubset_strongCanonical
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g e k : ℕ} (he : 2 ≤ e) (hk : 3 ≤ k) (hkg : k ≤ g)
    (hB : Nonempty (PrincipalMarking R (Fin g))) :
    SymPsef1CanonicalCone L R e k ⊂ StrongCanonicalCone L R e k := by
  have hg : 3 ≤ g := Nat.le_trans hk hkg
  exact liftStrongNotSymPsef1 L R he k
    (cupFactorTheta0To_mem_strongCanonical L R hB hk
      (canonicalWitness3_mem_strongCanonical L R hg hB))
    (cupFactorTheta0To_canonicalWitness3_not_symPsef1 L R hk hkg hB)

end VietaAndHigherCodimLift

end

end TruthMines.Results.AbelianCyclePositivityCones
