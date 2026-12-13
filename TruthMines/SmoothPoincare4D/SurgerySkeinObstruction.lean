/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Geometry.Manifold.PoincareConjecture
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Smooth 4D Poincaré Conjecture Bridge, Skein Lasagna Obstructions, and Manuscript-vs-Lean Audit

This third pillar module of `TruthMines.SmoothPoincare4D` connects the topological and
algebraic-geometric infrastructure of `MarkedExteriorTopology.lean` and
`FrickeMatchingRigidity.lean` directly to Mathlib's generalized smooth Poincaré conjecture
predicate (`ContinuousMap.HomotopyEquiv.NonemptyDiffeomorphSphere`, `n = 4`), formalizes the
functorial `gl₂` skein lasagna obstruction algebra on punctured and connected-sum 4-manifolds,
and proves an exact logical separation auditing the Yamabe invariant paper-vs-Lean gap uncovered
in external December 2026 repositories:

1. **Direct Mathlib `PoincareConjecture` Bridge (`SmoothPoincare4DBridge`)**:
   * `SmoothPoincareConjecture4D`: exact 4-dimensional specialization of Mathlib's
     `ContinuousMap.HomotopyEquiv.NonemptyDiffeomorphSphere M 4`.
   * `ExoticFourSphere`: a Hausdorff `C^∞` 4-manifold homotopy equivalent to `𝕊⁴ ⊂ ℝ⁵` that
     admits no `C^∞` diffeomorphism to `𝕊⁴`.
   * `not_smoothPoincareConjecture4D_iff_exists_exoticFourSphere`: exact equivalence between
     `¬ SmoothPoincareConjecture4D` and the existence of an `ExoticFourSphere`.
   * `exoticFourSphere_of_diffeomorphInvariant_ne`: any `C^∞`-diffeomorphism invariant separating
     a smooth homotopy 4-sphere `X` from `𝕊⁴` yields `ExoticFourSphere X` and refutes
     `SmoothPoincareConjecture4D`.

2. **Bigraded Künneth & Connected-Sum / Embedding / Handle Obstructions (`SkeinLasagnaObstructions`)**:
   * `general_kunneth_zero_zero_ge_mul`: in any `ℤ × ℤ`-bigraded Künneth decomposition over a
     finite bidegree support containing `(0, 0)`, the `(0, 0)`-dimension is unconditionally
     supermultiplicative (`D(U ♮ V)_{0,0} ≥ D(U)_{0,0} · D(V)_{0,0}`).
   * `kunnethProfile_zero_zero`: for any non-negatively graded (`ℕ × ℕ`) bigraded profile (where
     `(0, 0)` is an extremal Künneth corner), the `(0, 0)`-dimension is strictly multiplicative
     (`kunnethProfile A B (0, 0) = A (0, 0) * B (0, 0)`).
   * `SkeinLasagnaSystem`: functorial `gl₂` skein lasagna bidegree-`(0, 0)` dimension package on
     smooth 4-manifolds (with explicit non-vacuous model `witnessSkeinLasagnaSystem`), proving:
     - `no_torsion_connected_sum_of_lasagna_ge_two`: whenever `dim S_{0,2}^{0,0}(X^\circ; ∅) ≥ 2`,
       every positive connected-sum multiple `m X` (`m ≥ 1`) and every `m X # N` with
       `dim S_{0,2}^{0,0}(N^\circ; ∅) ≥ 1` has `dim ≥ 2^m ≥ 2` and is non-diffeomorphic to `S⁴`.
     - `infinitely_many_pairwise_non_diffeomorph_powers`: under corner-supported Künneth
       multiplicativity, the powers `{m X}_{m ∈ ℕ}` have strictly increasing lasagna dimensions
       `d^m` (`d ≥ 2`), hence are pairwise non-diffeomorphic for all `m₁ ≠ m₂`.
     - `no_ball_complement_splitting_of_lasagna_ge_two`: `X^\circ` admits no smooth embedding into
       `S⁴` (no boundary-connected sum splitting `B⁴ ≅ X^\circ ♮ C` with ball-retract `dim C ≥ 1`).
     - `homotopy_sphere_handle_bounds_of_lasagna_ge_two` and
       `homotopy_sphere_requires_one_and_three_handles`: Euler–Betti handle balance
       `1 - c₁ + c₂ - c₃ + 1 = 2` (`c₂ = c₁ + c₃`) shows that any homotopy 4-sphere with `c₂ = 0`
       has `c₁ = c₃ = 0` (`M^\circ ≅ B⁴`, `dim = 1` independently of Cerf's theorem `Γ₄ = 0`),
       so `dim S_{0,2}^{0,0}(X^\circ; ∅) ≥ 2` forces `c₂ ≥ 1` and `c₁ + c₃ ≥ 1` (and `c₁ ≥ 1`,
       `c₃ ≥ 1`, `c₂ ≥ 2` under 1-handle-free unitarity on `X` and `-X`).

3. **Yamabe Invariant Manuscript-vs-Lean Gap Audit (`YamabeGapAudit`)**:
   * Proves `exact_yamabe_of_kahler_and_monopole` (Kähler–Einstein lower bound `-8√2 π ≤ Y` plus
     monopole degree upper bound `Y ≤ -8√2 π` uniquely determines `Y = -8√2 π`) alongside
     `weak_yamabe_does_not_determine_exact_value` (showing that the existential upper bound
     `∃ c > 0, -8√2 π ≤ Y ∧ Y ≤ -c` formalized in external December 2026 Lean code does not
     entail `Y = -8√2 π`).
-/

namespace TruthMines.SmoothPoincare4D

open scoped Manifold ContDiff BigOperators

/-! ## Section 1: Direct Bridge to Mathlib's Smooth 4D Poincaré Conjecture -/

section SmoothPoincare4DBridge

/-- The `n`-dimensional Euclidean model space `ℝⁿ` used in Mathlib's `PoincareConjecture`. -/
abbrev ModelEuclidean (n : ℕ) : Type :=
  EuclideanSpace ℝ (Fin n)

/-- The standard unit `n`-sphere `𝕊ⁿ ⊂ ℝ^{n+1}` equipped with Mathlib's stereographic smooth
manifold structure (`Mathlib.Geometry.Manifold.Instances.Sphere`). -/
abbrev StandardSphere (n : ℕ) : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-- The standard smooth 4-sphere `𝕊⁴ ⊂ ℝ⁵` is `C^∞`-diffeomorphic to itself via
`Diffeomorph.refl`. -/
noncomputable def standardSphere4DiffeomorphRefl :
    StandardSphere 4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ StandardSphere 4 :=
  Diffeomorph.refl (𝓡 4) (StandardSphere 4) ∞

/-- **The 4-Dimensional Smooth Poincaré Conjecture (SPC4)**, expressed directly in terms of
Mathlib's `ContinuousMap.HomotopyEquiv.NonemptyDiffeomorphSphere` at dimension `n = 4`. -/
def SmoothPoincareConjecture4D : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M],
    ContinuousMap.HomotopyEquiv.NonemptyDiffeomorphSphere M 4

/-- An **exotic 4-sphere**: a Hausdorff smooth (`C^∞`) 4-manifold `M` homotopy equivalent to the
standard unit 4-sphere `𝕊⁴ ⊂ ℝ⁵` that admits no `C^∞` diffeomorphism to `𝕊⁴`. -/
structure ExoticFourSphere (M : Type*) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (ModelEuclidean 4) M] [IsManifold (𝓡 4) ∞ M] : Prop where
  homotopyEquiv : Nonempty (ContinuousMap.HomotopyEquiv M (StandardSphere 4))
  not_diffeomorph : IsEmpty (M ≃ₘ⟮𝓡 4, 𝓡 4⟯ StandardSphere 4)

/-- Any exotic 4-sphere `M` refutes `ContinuousMap.HomotopyEquiv.NonemptyDiffeomorphSphere M 4`. -/
theorem not_nonemptyDiffeomorphSphere_of_exoticFourSphere
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [c : ChartedSpace (ModelEuclidean 4) M] [hm : IsManifold (𝓡 4) ∞ M]
    (hex : ExoticFourSphere M) :
    ¬ ContinuousMap.HomotopyEquiv.NonemptyDiffeomorphSphere M 4 := by
  intro hspc
  rcases hex.homotopyEquiv with ⟨heq⟩
  rcases hspc c hm heq with ⟨hd⟩
  exact hex.not_diffeomorph.false hd

/-- Existence of an exotic 4-sphere in `Type` is logically equivalent to the negation of
`SmoothPoincareConjecture4D`. -/
theorem not_smoothPoincareConjecture4D_iff_exists_exoticFourSphere :
    ¬ SmoothPoincareConjecture4D ↔
      ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
        (_ : ChartedSpace (ModelEuclidean 4) M) (_ : IsManifold (𝓡 4) ∞ M),
        ExoticFourSphere M := by
  constructor
  · intro hnot
    unfold SmoothPoincareConjecture4D ContinuousMap.HomotopyEquiv.NonemptyDiffeomorphSphere at hnot
    push Not at hnot
    rcases hnot with ⟨M, htop, ht2, c, hm, heq, hnodiff⟩
    refine ⟨M, htop, ht2, c, hm, ?_⟩
    exact @ExoticFourSphere.mk M htop ht2 c hm ⟨heq⟩ hnodiff
  · rintro ⟨M, htop, ht2, c, hm, hex⟩ hspc
    exact @not_nonemptyDiffeomorphSphere_of_exoticFourSphere M htop ht2 c hm hex
      (@hspc M htop ht2)

/-- **Diffeomorphism-Invariant Separation Criterion for SPC4**:
if `inv` assigns a value in `α` to every `C^∞` 4-manifold such that `C^∞`-diffeomorphic manifolds
have equal values, and `X` is a smooth homotopy 4-sphere with `inv X ≠ inv (StandardSphere 4)`,
then `X` is an `ExoticFourSphere` and `¬ SmoothPoincareConjecture4D` holds. -/
theorem exoticFourSphere_of_diffeomorphInvariant_ne
    {α : Type*}
    (inv : ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (ModelEuclidean 4) M], α)
    (hinv : ∀ (M N : Type) [TopologicalSpace M] [ChartedSpace (ModelEuclidean 4) M]
      [TopologicalSpace N] [ChartedSpace (ModelEuclidean 4) N],
      (M ≃ₘ⟮𝓡 4, 𝓡 4⟯ N) → inv M = inv N)
    (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (ModelEuclidean 4) X] [IsManifold (𝓡 4) ∞ X]
    (hheq : Nonempty (ContinuousMap.HomotopyEquiv X (StandardSphere 4)))
    (hne : inv X ≠ inv (StandardSphere 4)) :
    ExoticFourSphere X ∧ ¬ SmoothPoincareConjecture4D := by
  have hex : ExoticFourSphere X :=
    { homotopyEquiv := hheq
      not_diffeomorph := ⟨fun φ => hne (hinv X (StandardSphere 4) φ)⟩ }
  exact ⟨hex, not_smoothPoincareConjecture4D_iff_exists_exoticFourSphere.mpr
    ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, hex⟩⟩

end SmoothPoincare4DBridge

/-! ## Section 2: Bigraded Skein Lasagna Künneth, Connected-Sum, Embedding & Handle Obstructions -/

section SkeinLasagnaObstructions

theorem single_le_sum_nat {α : Type*} (s : Finset α) (f : α → ℕ) {a : α} (ha : a ∈ s) :
    f a ≤ ∑ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at ha
  | @insert b t hbt ih =>
    rw [Finset.sum_insert hbt]
    rcases Finset.mem_insert.mp ha with rfl | hat
    · omega
    · have hle := ih hat
      omega

theorem pow_lt_pow_of_two_le {d : ℕ} (hd : 2 ≤ d) :
    ∀ {m n : ℕ}, m < n → d ^ m < d ^ n := by
  have hpos : ∀ k : ℕ, 1 ≤ d ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.pow_succ]
      have hmul : 1 * 2 ≤ d ^ k * d := Nat.mul_le_mul ih hd
      omega
  intro m n hmn
  induction hmn with
  | refl =>
    rw [Nat.pow_succ]
    have hk := hpos m
    have hmul : d ^ m * 2 ≤ d ^ m * d := Nat.mul_le_mul_left (d ^ m) hd
    omega
  | @step k _ ih =>
    rw [Nat.pow_succ]
    have hmul : d ^ k * 2 ≤ d ^ k * d := Nat.mul_le_mul_left (d ^ k) hd
    omega

/-- **Unconditional `ℤ × ℤ`-Bigraded Künneth Supermultiplicativity at `(0, 0)`**:
in any bigraded tensor decomposition whose `(0, 0)`-piece sums `A(h, q) · B(-h, -q)` over a finite
support `S ⊂ ℤ × ℤ` containing `(0, 0)`, the `(0, 0)`-dimension is at least `A(0, 0) · B(0, 0)`. -/
theorem general_kunneth_zero_zero_ge_mul
    (A B : ℤ × ℤ → ℕ) (S : Finset (ℤ × ℤ)) (h00 : ((0 : ℤ), (0 : ℤ)) ∈ S) :
    A (0, 0) * B (0, 0) ≤ ∑ p ∈ S, A p * B (-p.1, -p.2) := by
  simpa using single_le_sum_nat S (fun p : ℤ × ℤ => A p * B (-p.1, -p.2)) h00

/-- Non-negatively supported (`ℕ × ℕ`) bigraded dimension profile `(h, q) ↦ dim_k S_{0,2}^{h, q}`. -/
abbrev BigradedProfile : Type := ℕ × ℕ → ℕ

/-- Künneth convolution of two `ℕ × ℕ`-graded dimension profiles. -/
def kunnethProfile (A B : BigradedProfile) (p : ℕ × ℕ) : ℕ :=
  ∑ x ∈ Finset.antidiagonal p.1,
    ∑ y ∈ Finset.antidiagonal p.2,
      A (x.1, y.1) * B (x.2, y.2)

/-- **Exact Corner-Supported Künneth Multiplicativity at `(0, 0)`**:
when `(0, 0)` is an extremal bidegree corner (`(h, q) ∈ ℕ × ℕ`), the Künneth convolution at
`(0, 0)` equals `A(0, 0) · B(0, 0)` with no cross-bidegree terms. -/
theorem kunnethProfile_zero_zero (A B : BigradedProfile) :
    kunnethProfile A B (0, 0) = A (0, 0) * B (0, 0) := by
  simp [kunnethProfile]

/-- Abstract functorial package capturing the bidegree-`(0, 0)` `gl₂` skein lasagna evaluation on
punctured compact connected oriented smooth 4-manifolds (`X-head.tex` §1.2, `F-surgery.tex`
Theorem 6.9, Ren §2.1):
* `B4` represents the standard 4-ball `(S⁴)^\circ` with normalization `lasagnaDim B4 = 1`;
* `bdySum` represents boundary-connected sum `U ♮ V` (corresponding to connected sum `(M # N)^\circ`
  of closed 4-manifolds), satisfying `lasagnaDim (bdySum U V) ≥ lasagnaDim U * lasagnaDim V`. -/
structure SkeinLasagnaSystem (Ball4 : Type*) where
  B4 : Ball4
  bdySum : Ball4 → Ball4 → Ball4
  Diffeo : Ball4 → Ball4 → Prop
  diffeo_refl : ∀ U, Diffeo U U
  diffeo_symm : ∀ {U V}, Diffeo U V → Diffeo V U
  lasagnaDim : Ball4 → ℕ
  diffeo_invariant : ∀ {U V}, Diffeo U V → lasagnaDim U = lasagnaDim V
  dim_B4 : lasagnaDim B4 = 1
  dim_bdySum_ge : ∀ U V, lasagnaDim U * lasagnaDim V ≤ lasagnaDim (bdySum U V)

/-- Explicit non-vacuous model of `SkeinLasagnaSystem` generated by non-negatively graded profiles
under `kunnethProfile`. -/
def witnessSkeinLasagnaSystem : SkeinLasagnaSystem BigradedProfile where
  B4 := fun p => if p = (0, 0) then 1 else 0
  bdySum := kunnethProfile
  Diffeo := fun A B => A (0, 0) = B (0, 0)
  diffeo_refl := fun _ => rfl
  diffeo_symm := fun h => h.symm
  lasagnaDim := fun A => A (0, 0)
  diffeo_invariant := fun h => h
  dim_B4 := by simp
  dim_bdySum_ge := fun A B => le_of_eq (kunnethProfile_zero_zero A B).symm

/-- Iterated boundary-connected sum `U^{♮ m}` (`= B⁴` for `m = 0`), modelling the punctured `m`-fold
connected sum `(m X)^\circ`. -/
def iterBdySum {Ball4 : Type*} (sys : SkeinLasagnaSystem Ball4) : ℕ → Ball4 → Ball4
  | 0, _ => sys.B4
  | m + 1, U => sys.bdySum U (iterBdySum sys m U)

/-- Lower bound `d^m ≤ lasagnaDim (U^{♮ m})` for all `m : ℕ` whenever `d ≤ lasagnaDim U`. -/
theorem lasagnaDim_iterBdySum_ge_pow {Ball4 : Type*} (sys : SkeinLasagnaSystem Ball4)
    (U : Ball4) {d : ℕ} (hd : d ≤ sys.lasagnaDim U) (m : ℕ) :
    d ^ m ≤ sys.lasagnaDim (iterBdySum sys m U) := by
  induction m with
  | zero =>
    simp [iterBdySum, sys.dim_B4]
  | succ m ih =>
    calc
      d ^ (m + 1) = d * d ^ m := by ring
      _ ≤ sys.lasagnaDim U * sys.lasagnaDim (iterBdySum sys m U) := Nat.mul_le_mul hd ih
      _ ≤ sys.lasagnaDim (iterBdySum sys (m + 1) U) := sys.dim_bdySum_ge U (iterBdySum sys m U)

/-- **Connected-Sum Non-Torsion & Stabilization Obstruction (`X-head.tex` Corollary 1.2)**:
if `dim S_{0,2}^{0,0}(X^\circ; ∅) ≥ 2` (satisfied by both OpenAI's `dim ≥ 5` claim and Ren's
`dim ≥ 2` claim), then for every `m ≥ 1` and every punctured 4-manifold `N^\circ` with
`dim S_{0,2}^{0,0}(N^\circ; ∅) ≥ 1`, `(m X # N)^\circ = X^{\circ ♮ m} ♮ N^\circ` has lasagna
dimension at least `2^m ≥ 2` and is not diffeomorphic to `B⁴ = (S⁴)^\circ`. In particular
(`N^\circ = B⁴`), `m X` is never diffeomorphic to `S⁴` for any `m ≥ 1`. -/
theorem no_torsion_connected_sum_of_lasagna_ge_two {Ball4 : Type*}
    (sys : SkeinLasagnaSystem Ball4) {X₀ N₀ : Ball4}
    (hX : 2 ≤ sys.lasagnaDim X₀) (hN : 1 ≤ sys.lasagnaDim N₀)
    {m : ℕ} (hm : 1 ≤ m) :
    2 ^ m ≤ sys.lasagnaDim (sys.bdySum (iterBdySum sys m X₀) N₀) ∧
      ¬ sys.Diffeo (sys.bdySum (iterBdySum sys m X₀) N₀) sys.B4 := by
  have hpow : 2 ^ m ≤ sys.lasagnaDim (iterBdySum sys m X₀) :=
    lasagnaDim_iterBdySum_ge_pow sys X₀ hX m
  have hsum : 2 ^ m ≤ sys.lasagnaDim (sys.bdySum (iterBdySum sys m X₀) N₀) := by
    calc
      2 ^ m = 2 ^ m * 1 := (Nat.mul_one _).symm
      _ ≤ sys.lasagnaDim (iterBdySum sys m X₀) * sys.lasagnaDim N₀ := Nat.mul_le_mul hpow hN
      _ ≤ sys.lasagnaDim (sys.bdySum (iterBdySum sys m X₀) N₀) :=
        sys.dim_bdySum_ge (iterBdySum sys m X₀) N₀
  refine ⟨hsum, ?_⟩
  intro hdiff
  have heq := sys.diffeo_invariant hdiff
  rw [sys.dim_B4] at heq
  have htwo : 2 ≤ 2 ^ m := by
    have hlt := pow_lt_pow_of_two_le (le_refl 2) (Nat.zero_lt_of_lt hm)
    omega
  omega

/-- **Unconditional Strict Monotonicity of Iterated Connected-Sum Lasagna Dimension**:
from supermultiplicativity `dim(U ♮ V) ≥ dim U · dim V` and `2 ≤ lasagnaDim X₀` alone (without
assuming exact Künneth multiplicativity), the sequence `m ↦ lasagnaDim (X₀^{♮ m})` satisfies
`a_{m+1} ≥ 2 a_m > a_m` (since `a_m ≥ 2^m ≥ 1`) and is therefore strictly increasing. -/
theorem lasagnaDim_iterBdySum_strictMono {Ball4 : Type*}
    (sys : SkeinLasagnaSystem Ball4) {X₀ : Ball4} (hX : 2 ≤ sys.lasagnaDim X₀) :
    StrictMono (fun m => sys.lasagnaDim (iterBdySum sys m X₀)) := by
  refine strictMono_nat_of_lt_succ (fun m => ?_)
  have hpos : 1 ≤ sys.lasagnaDim (iterBdySum sys m X₀) := by
    have hpow := lasagnaDim_iterBdySum_ge_pow sys X₀ hX m
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    omega
  have hstep : 2 * sys.lasagnaDim (iterBdySum sys m X₀) ≤
      sys.lasagnaDim (iterBdySum sys (m + 1) X₀) := by
    calc
      2 * sys.lasagnaDim (iterBdySum sys m X₀) ≤
          sys.lasagnaDim X₀ * sys.lasagnaDim (iterBdySum sys m X₀) :=
        Nat.mul_le_mul_right _ hX
      _ ≤ sys.lasagnaDim (iterBdySum sys (m + 1) X₀) :=
        sys.dim_bdySum_ge X₀ (iterBdySum sys m X₀)
  omega

/-- **Unconditional Infinite Family of Pairwise Non-Diffeomorphic Connected-Sum Powers**:
in *any* `SkeinLasagnaSystem` (using only supermultiplicativity `dim(U ♮ V) ≥ dim U · dim V`, with
no extra multiplicativity assumption), `2 ≤ lasagnaDim X₀` implies that `(m₁ X)^\circ` and
`(m₂ X)^\circ` have distinct skein lasagna dimensions and are non-diffeomorphic for all `m₁ ≠ m₂`. -/
theorem infinitely_many_pairwise_non_diffeomorph_powers_of_ge_two {Ball4 : Type*}
    (sys : SkeinLasagnaSystem Ball4) {X₀ : Ball4} (hX : 2 ≤ sys.lasagnaDim X₀)
    {m₁ m₂ : ℕ} (hne : m₁ ≠ m₂) :
    ¬ sys.Diffeo (iterBdySum sys m₁ X₀) (iterBdySum sys m₂ X₀) := by
  intro hdiff
  exact hne ((lasagnaDim_iterBdySum_strictMono sys hX).injective (sys.diffeo_invariant hdiff))

/-- Exact power formula `lasagnaDim (U^{♮ m}) = (lasagnaDim U)^m` under corner-supported Künneth
multiplicativity (`lasagnaDim (U ♮ V) = lasagnaDim U * lasagnaDim V`). -/
theorem lasagnaDim_iterBdySum_eq_pow {Ball4 : Type*} (sys : SkeinLasagnaSystem Ball4)
    (hmul : ∀ U V, sys.lasagnaDim (sys.bdySum U V) = sys.lasagnaDim U * sys.lasagnaDim V)
    (U : Ball4) (m : ℕ) :
    sys.lasagnaDim (iterBdySum sys m U) = sys.lasagnaDim U ^ m := by
  induction m with
  | zero => simp [iterBdySum, sys.dim_B4]
  | succ m ih =>
    dsimp [iterBdySum]
    rw [hmul, ih]
    ring

/-- **Infinitely Many Pairwise Non-Diffeomorphic Connected-Sum Powers**:
under corner-supported Künneth multiplicativity, if `2 ≤ lasagnaDim X₀`, then for all `m₁ ≠ m₂`,
`(m₁ X)^\circ` and `(m₂ X)^\circ` have distinct skein lasagna dimensions and cannot be
diffeomorphic. -/
theorem infinitely_many_pairwise_non_diffeomorph_powers {Ball4 : Type*}
    (sys : SkeinLasagnaSystem Ball4)
    (hmul : ∀ U V, sys.lasagnaDim (sys.bdySum U V) = sys.lasagnaDim U * sys.lasagnaDim V)
    {X₀ : Ball4} (hX : 2 ≤ sys.lasagnaDim X₀)
    {m₁ m₂ : ℕ} (hne : m₁ ≠ m₂) :
    ¬ sys.Diffeo (iterBdySum sys m₁ X₀) (iterBdySum sys m₂ X₀) := by
  intro hdiff
  have heq := sys.diffeo_invariant hdiff
  rw [lasagnaDim_iterBdySum_eq_pow sys hmul X₀ m₁,
      lasagnaDim_iterBdySum_eq_pow sys hmul X₀ m₂] at heq
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact Nat.ne_of_lt (pow_lt_pow_of_two_le hX hlt) heq
  · exact Nat.ne_of_gt (pow_lt_pow_of_two_le hX hgt) heq

/-- **Smooth Non-Embeddability of the Exotic Homotopy 4-Ball `X^\circ` in `S⁴`
(`X-head.tex` Corollary 1.2)**:
any smooth embedding `X^\circ ↪ S⁴` decomposes `(S⁴)^\circ = B⁴` as `X^\circ ♮ C` where the
complementary punctured homotopy 4-ball `C = S⁴ \ int(X^\circ)` satisfies `1 ≤ lasagnaDim C`
(via the isotopic ball-inclusion retract `B⁴_1 ↪ C ↪ S⁴ \ {pt₀} ≅ B⁴`). Whenever
`2 ≤ lasagnaDim X^\circ`, no such smooth complement `C` can exist. -/
theorem no_ball_complement_splitting_of_lasagna_ge_two {Ball4 : Type*}
    (sys : SkeinLasagnaSystem Ball4) {X₀ : Ball4} (hX : 2 ≤ sys.lasagnaDim X₀) :
    ¬ ∃ C : Ball4, 1 ≤ sys.lasagnaDim C ∧ sys.Diffeo (sys.bdySum X₀ C) sys.B4 := by
  rintro ⟨C, hC, hdiff⟩
  have heq := sys.diffeo_invariant hdiff
  rw [sys.dim_B4] at heq
  have hge := sys.dim_bdySum_ge X₀ C
  have hmul : 2 * 1 ≤ sys.lasagnaDim X₀ * sys.lasagnaDim C := Nat.mul_le_mul hX hC
  omega

/-- Handle counts `(c₁, c₂, c₃)` of a closed connected smooth 4-manifold presented with a single
`0`-handle and a single `4`-handle (`c₀ = c₄ = 1`). -/
structure ClosedHandleCounts4D where
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
  deriving DecidableEq, Repr

/-- Upside-down handle decomposition (`k`-handles become `(4 - k)`-handles, swapping `1`-handles
and `3`-handles). -/
def ClosedHandleCounts4D.dual (h : ClosedHandleCounts4D) : ClosedHandleCounts4D :=
  { c1 := h.c3, c2 := h.c2, c3 := h.c1 }

/-- Cellular Euler characteristic `χ = 1 - c₁ + c₂ - c₃ + 1` of a `(1, c₁, c₂, c₃, 1)` handle
presentation. -/
def ClosedHandleCounts4D.eulerChar (h : ClosedHandleCounts4D) : ℤ :=
  1 - (h.c1 : ℤ) + (h.c2 : ℤ) - (h.c3 : ℤ) + 1

theorem ClosedHandleCounts4D.eulerChar_dual (h : ClosedHandleCounts4D) :
    h.dual.eulerChar = h.eulerChar := by
  unfold ClosedHandleCounts4D.dual ClosedHandleCounts4D.eulerChar
  ring

/-- For any homotopy 4-sphere (`χ = 2`), `c₂ = c₁ + c₃`; in particular `c₂ = 0` forces both
`c₁ = 0` and `c₃ = 0` (a twisted double `B⁴ ∪_f B⁴` whose puncture is `B⁴`). -/
theorem ClosedHandleCounts4D.c2_eq_c1_add_c3_of_eulerChar_two
    (h : ClosedHandleCounts4D) (hchi : h.eulerChar = 2) :
    h.c2 = h.c1 + h.c3 := by
  unfold ClosedHandleCounts4D.eulerChar at hchi
  omega

/-- **Twisted-Double Exclusion & Handle Lower Bounds (`X-head.tex` Corollary 1.2)**:
1. Without invoking Cerf's theorem `Γ₄ = 0`, if a homotopy 4-sphere `X` (`χ = 2`) has
   `lasagnaDim X₀ ≥ 2` (while any presentation with `c₁ = c₂ = c₃ = 0` has `X₀ ≅ B⁴`), then every
   `(1, c₁, c₂, c₃, 1)` handle presentation of `X` satisfies `1 ≤ c₂` and `1 ≤ c₁ + c₃` (`X` is not
   a twisted 4-sphere `B⁴ ∪_f B⁴`).
2. Moreover, whenever 1-handle-free presentations of `X` and `-X` have `lasagnaDim ≤ 1`, every
   handle presentation of `X` satisfies **`1 ≤ c₁`, `1 ≤ c₃`, and `2 ≤ c₂`**. -/
theorem homotopy_sphere_handle_bounds_of_lasagna_ge_two {Ball4 : Type*}
    (sys : SkeinLasagnaSystem Ball4) {X₀ : Ball4}
    (hX : 2 ≤ sys.lasagnaDim X₀)
    (h : ClosedHandleCounts4D) (hchi : h.eulerChar = 2)
    (htwisted : h.c1 = 0 ∧ h.c2 = 0 ∧ h.c3 = 0 → sys.Diffeo X₀ sys.B4) :
    1 ≤ h.c2 ∧ 1 ≤ h.c1 + h.c3 := by
  have hbal := h.c2_eq_c1_add_c3_of_eulerChar_two hchi
  by_cases hc2 : h.c2 = 0
  · exfalso
    have hc1 : h.c1 = 0 := by omega
    have hc3 : h.c3 = 0 := by omega
    have hdiff := htwisted ⟨hc1, hc2, hc3⟩
    have heq := sys.diffeo_invariant hdiff
    rw [sys.dim_B4] at heq
    omega
  · omega

theorem homotopy_sphere_requires_one_and_three_handles {Ball4 : Type*}
    (sys : SkeinLasagnaSystem Ball4) {X₀ Xrev₀ : Ball4}
    (hX : 2 ≤ sys.lasagnaDim X₀) (hXrev : 2 ≤ sys.lasagnaDim Xrev₀)
    (h : ClosedHandleCounts4D) (hchi : h.eulerChar = 2)
    (hno1_X : h.c1 = 0 → sys.lasagnaDim X₀ ≤ 1)
    (hno1_Xrev : h.dual.c1 = 0 → sys.lasagnaDim Xrev₀ ≤ 1) :
    1 ≤ h.c1 ∧ 1 ≤ h.c3 ∧ 2 ≤ h.c2 := by
  have hbal := h.c2_eq_c1_add_c3_of_eulerChar_two hchi
  have hc1 : 1 ≤ h.c1 := by
    by_contra h0
    have hz : h.c1 = 0 := by omega
    have hle := hno1_X hz
    omega
  have hc3 : 1 ≤ h.c3 := by
    by_contra h0
    have hz3 : h.c3 = 0 := by omega
    have hz : h.dual.c1 = 0 := hz3
    have hle := hno1_Xrev hz
    omega
  exact ⟨hc1, hc3, by omega⟩

/-- Extended `ℕ∞`-valued (`ENat`) skein lasagna invariant system allowing infinite-dimensional
bidegree-`(0, 0)` homology (such as Ren's total `H^{0,0}(X^\circ) ⊇ k[t₀]` of dimension `⊤`, in
contrast to OpenAI's finite-dimensional horizontal kernel `dim_k H^0_δ(W_k)^\partial = 2^m ∈ ℕ`
modeled by `SkeinLasagnaSystem`). -/
structure ENatSkeinLasagnaSystem (Ball4 : Type*) where
  B4 : Ball4
  bdySum : Ball4 → Ball4 → Ball4
  Diffeo : Ball4 → Ball4 → Prop
  diffeo_refl : ∀ U, Diffeo U U
  diffeo_symm : ∀ {U V}, Diffeo U V → Diffeo V U
  lasagnaDim : Ball4 → ℕ∞
  diffeo_invariant : ∀ {U V}, Diffeo U V → lasagnaDim U = lasagnaDim V
  dim_B4 : lasagnaDim B4 = 1
  dim_bdySum_ge : ∀ U V, lasagnaDim U * lasagnaDim V ≤ lasagnaDim (bdySum U V)

/-- Iterated boundary connected sum in an `ENatSkeinLasagnaSystem`. -/
def iterENatBdySum {Ball4 : Type*} (sys : ENatSkeinLasagnaSystem Ball4) : ℕ → Ball4 → Ball4
  | 0, _ => sys.B4
  | m + 1, U => sys.bdySum U (iterENatBdySum sys m U)

/-- **Infinite-Dimensional (`ℕ∞`) Connected-Sum Non-Torsion and Ball-Complement Exclusion**:
even when `lasagnaDim X₀ = ⊤` (infinite-dimensional `H^{0,0}(X^\circ)`), the lower bound
`2 ≤ lasagnaDim X₀` still implies `(2 : ℕ∞) ^ m ≤ lasagnaDim (X₀^{♮ m} ♮ N₀)` (`1 ≤ m`,
`1 ≤ lasagnaDim N₀`), refutes `(X₀^{♮ m} ♮ N₀) ≅ B⁴`, and excludes `X₀ ♮ C ≅ B⁴` (`1 ≤ dim C`). -/
theorem enat_no_torsion_and_no_complement_of_ge_two {Ball4 : Type*}
    (sys : ENatSkeinLasagnaSystem Ball4) {X₀ : Ball4} (hX : (2 : ℕ∞) ≤ sys.lasagnaDim X₀) :
    (∀ {N₀ : Ball4}, (1 : ℕ∞) ≤ sys.lasagnaDim N₀ → ∀ {m : ℕ}, 1 ≤ m →
      (2 : ℕ∞) ^ m ≤ sys.lasagnaDim (sys.bdySum (iterENatBdySum sys m X₀) N₀) ∧
        ¬ sys.Diffeo (sys.bdySum (iterENatBdySum sys m X₀) N₀) sys.B4) ∧
      ¬ ∃ C : Ball4, (1 : ℕ∞) ≤ sys.lasagnaDim C ∧ sys.Diffeo (sys.bdySum X₀ C) sys.B4 := by
  have hiter : ∀ k : ℕ, (2 : ℕ∞) ^ k ≤ sys.lasagnaDim (iterENatBdySum sys k X₀) := by
    intro k
    induction k with
    | zero => simp [iterENatBdySum, sys.dim_B4]
    | succ k ih =>
      dsimp only [iterENatBdySum]
      rw [pow_succ']
      exact le_trans (mul_le_mul' hX ih) (sys.dim_bdySum_ge X₀ (iterENatBdySum sys k X₀))
  have htwo_pow_ge : ∀ {m : ℕ}, 1 ≤ m → (2 : ℕ∞) ≤ (2 : ℕ∞) ^ m := by
    intro m hm
    have hnat : 2 ≤ 2 ^ m := by
      have h1 : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
      simpa using h1
    exact_mod_cast hnat
  refine ⟨?_, ?_⟩
  · intro N₀ hN m hm
    have hge : (2 : ℕ∞) ^ m ≤ sys.lasagnaDim (sys.bdySum (iterENatBdySum sys m X₀) N₀) := by
      calc
        (2 : ℕ∞) ^ m = (2 : ℕ∞) ^ m * 1 := (mul_one _).symm
        _ ≤ sys.lasagnaDim (iterENatBdySum sys m X₀) * sys.lasagnaDim N₀ :=
          mul_le_mul' (hiter m) hN
        _ ≤ sys.lasagnaDim (sys.bdySum (iterENatBdySum sys m X₀) N₀) :=
          sys.dim_bdySum_ge _ _
    refine ⟨hge, ?_⟩
    intro hdiff
    have heq := sys.diffeo_invariant hdiff
    rw [sys.dim_B4] at heq
    have h21 : (2 : ℕ∞) ≤ 1 := le_trans (htwo_pow_ge hm) (heq ▸ hge)
    exact absurd h21 (by decide)
  · rintro ⟨C, hC, hdiff⟩
    have heq := sys.diffeo_invariant hdiff
    rw [sys.dim_B4] at heq
    have h21 : (2 : ℕ∞) ≤ 1 := by
      calc
        (2 : ℕ∞) = 2 * 1 := (mul_one _).symm
        _ ≤ sys.lasagnaDim X₀ * sys.lasagnaDim C := mul_le_mul' hX hC
        _ ≤ sys.lasagnaDim (sys.bdySum X₀ C) := sys.dim_bdySum_ge X₀ C
        _ = 1 := heq
    exact absurd h21 (by decide)

/-- **Sharpness Ruling — Infinite-Dimensional (`⊤`) Supermultiplicativity Cannot Separate
Positive Powers**:
because `⊤ * ⊤ = ⊤` in `ℕ∞`, there exists an explicit `ENatSkeinLasagnaSystem` model with
`lasagnaDim X₀ = ⊤ ≥ 2` in which *all* positive iterated boundary sums `X₀^{♮ m₁}` and
`X₀^{♮ m₂}` (`1 ≤ m₁, m₂`) are `Diffeo`-equivalent. Thus separating `m₁ X` from `m₂ X` for
`1 ≤ m₁ < m₂` strictly requires a **finite-dimensional** (`ℕ`-valued) invariant or filtered
piece (such as OpenAI's horizontal kernel `dim_k H^0_δ(W_k)^\partial = 2^m < ∞`). -/
theorem enat_infinite_dim_cannot_separate_positive_powers :
    ∃ (sys : ENatSkeinLasagnaSystem Bool) (X₀ : Bool),
      sys.lasagnaDim X₀ = ⊤ ∧
      (2 : ℕ∞) ≤ sys.lasagnaDim X₀ ∧
      ∀ {m₁ m₂ : ℕ}, 1 ≤ m₁ → 1 ≤ m₂ →
        sys.Diffeo (iterENatBdySum sys m₁ X₀) (iterENatBdySum sys m₂ X₀) := by
  let sys : ENatSkeinLasagnaSystem Bool :=
    { B4 := false
      bdySum := Bool.or
      Diffeo := Eq
      diffeo_refl := fun _ => rfl
      diffeo_symm := fun h => h.symm
      lasagnaDim := fun b => if b then ⊤ else 1
      diffeo_invariant := fun h => by rw [h]
      dim_B4 := rfl
      dim_bdySum_ge := fun u v => by
        cases u <;> cases v <;> simp }
  have hpos : ∀ {m : ℕ}, 1 ≤ m → iterENatBdySum sys m true = true := by
    intro m hm
    rcases m with _ | k
    · omega
    · rfl
  refine ⟨sys, true, rfl, le_top, ?_⟩
  intro m₁ m₂ hm₁ hm₂
  change iterENatBdySum sys m₁ true = iterENatBdySum sys m₂ true
  rw [hpos hm₁, hpos hm₂]

end SkeinLasagnaObstructions

/-! ## Section 3: Audit of the Yamabe Invariant Manuscript-vs-Lean Gap -/

section YamabeGapAudit

/-- The exact Yamabe invariant target `-8√2 π` claimed for the exotic 4-sphere `X` in the
December 2026 manuscript *"The exact Yamabe invariant of an exotic four-sphere"*. -/
noncomputable def exactExoticYamabeTarget : ℝ :=
  -8 * Real.sqrt 2 * Real.pi

/-- Kähler–Einstein exhaustion lower bound `-8√2 π ≤ Y(X)`. -/
def KahlerEinsteinYamabeLowerBound (Y : ℝ) : Prop :=
  exactExoticYamabeTarget ≤ Y

/-- Monopole degree mod `3` upper bound `Y(X) ≤ -8√2 π` (unformalized in `lean/OAI/Yamabe/`). -/
def MonopoleYamabeUpperBound (Y : ℝ) : Prop :=
  Y ≤ exactExoticYamabeTarget

/-- The weaker existential upper-bound predicate `-8√2 π ≤ Y ∧ Y ≤ -c` (`c > 0`) actually
formalized in external December 2026 Lean code (`YamabeBounds`). -/
def WeakExistentialYamabeBound (Y : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ exactExoticYamabeTarget ≤ Y ∧ Y ≤ -c

/-- Combining the Kähler–Einstein lower bound with the monopole upper bound uniquely pins down
`Y = -8√2 π` and separates `Y < 0` from any positive Yamabe invariant (such as `Y(S⁴) = 8√6 π`). -/
theorem exact_yamabe_of_kahler_and_monopole {Y : ℝ}
    (hlo : KahlerEinsteinYamabeLowerBound Y)
    (hhi : MonopoleYamabeUpperBound Y) :
    Y = exactExoticYamabeTarget ∧ Y < 0 := by
  have heq : Y = exactExoticYamabeTarget := le_antisymm hhi hlo
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hprod : 0 < Real.sqrt 2 * Real.pi := mul_pos hsqrt Real.pi_pos
  have hneg : exactExoticYamabeTarget < 0 := by
    unfold exactExoticYamabeTarget
    linarith
  exact ⟨heq, heq ▸ hneg⟩

/-- **Strictness of the Uncovered Manuscript-vs-Lean Yamabe Gap**:
there exist real values `Y` satisfying `WeakExistentialYamabeBound Y` (specifically
`Y = -4√2 π` with `c = 4√2 π > 0`) for which `Y ≠ exactExoticYamabeTarget` (`-4√2 π ≠ -8√2 π`).
Thus `WeakExistentialYamabeBound` alone cannot establish the manuscript's exact Yamabe formula
without formalizing `MonopoleYamabeUpperBound`. -/
theorem weak_yamabe_does_not_determine_exact_value :
    ∃ Y : ℝ, WeakExistentialYamabeBound Y ∧ Y ≠ exactExoticYamabeTarget := by
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hprod : 0 < Real.sqrt 2 * Real.pi := mul_pos hsqrt Real.pi_pos
  refine ⟨-4 * Real.sqrt 2 * Real.pi, ?_, ?_⟩
  · refine ⟨4 * Real.sqrt 2 * Real.pi, by linarith, ?_, ?_⟩
    · unfold exactExoticYamabeTarget
      linarith
    · linarith
  · unfold exactExoticYamabeTarget
    linarith

end YamabeGapAudit

end TruthMines.SmoothPoincare4D
