/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TruthMines.DecomposableFormSubexponential.TriangleBridgeHyperplaneGraphs

/-!
# Sub-Exponential Bounds for Multi-Component Tower Norm Forms and Monogenic `S`-Order Equations

This module instantiates the two-tier `(𝒢, ℋ)`-triangle-bridge framework of
`TriangleBridgeHyperplaneGraphs.lean` on two algebraic families of higher-degree decomposable form
equations over arbitrary algebraic number fields `K`:

1. **Multi-Component (`k = [F : K]`) Tower Norm-Form Equations in `m = [F : K] + 1` Variables
   (`tower_norm_form_affine_subexponential`, `tower_norm_form_projective_sunit_subexponential`)**:
   For any tower of number fields `K ⊆ F ⊆ M` with `[F : K] = r ≥ 1`, `[M : F] ≥ 3`, a `K`-basis
   `v₁, …, vᵣ` of `F`, and a relative primitive generator `θ ∈ M` (`F(θ) = M`), the `(r + 1)`-variable
   norm form
     `N_{M/K}(x₁ v₁ + ⋯ + xᵣ vᵣ + x_{r+1} θ)`
   splits over the normal closure `L / K` of `M` into `r · [M : F]` linear forms partitioned into
   `r` triangle cliques (one per `K`-embedding `τ : F →ₐ[K] L`) bridged by the single coordinate
   form `b₀(x) = x_{r+1}`. In the `S`-aspect when `|S| ≥ 3` has primes of comparable norm
   (`P_S' ≥ Q_S^η`), this improves the `P_S' / log* P_S'` exponential-in-`siegelLogConductor S`
   bounds of Bugeaud and Győry (*Acta Arithmetica* 74, 1996) and Győry (*Publ. Math. Debrecen* 95,
   2019 / `arXiv:1901.11289v1`, Theorem 3 & Corollary 4) to
   `exp(C₁ * subexpPsi(max(r_K(S) + 2 h_K(δ), 16)))` (while trading Baker-linear `h_K(δ)` dependence
   in the affine case for `2 h_K(δ)` inside `subexpPsi`, and achieving pure `r_K(S)` in the
   projective `S`-unit case), with zero class-number or regulator factors.
2. **Single-Component (`k = 1`, `ℬ = ∅`) Projective `S`-Unit Relative Discriminant-Form and
   Monogenic `S`-Order Bounds (`discriminant_form_projective_sunit_subexponential`,
   `monogenic_sOrder_index_projective_subexponential`,
   `isSUnit_discr_ratio_of_generatesSIntegralOrder`,
   `monogenic_sOrder_generator_projective_subexponential`,
   `discriminant_form_affine_subexponential`)**:
   For any extension `M / K` of relative degree `m + 1 ≥ 3` (`2 ≤ m`) and any `K`-basis
   `ω₀ = 1, ω₁, …, ωₘ` of `M`, the relative power-discriminant
     `D_{M/K}(1, α, …, α^m)`  for  `α = x₀ + x₁ ω₁ + ⋯ + xₘ ωₘ`
   factors via Vandermonde into `∏_{i < j} (ℓ_{i,j}(x₁, …, xₘ))²` over `L` with a single connected
   triangle component (`ℬ = ∅`, zero bridge side conditions) of full rank `m`, invariant under
   `K`-translations `x₀ ∈ K`. Whenever `D_{M/K}(1, α, …, α^m) / δ₀` is an `S`-unit, the projective
   height of `(x₁, …, xₘ)` is bounded sub-exponentially in `siegelLogConductor S` alone. Moreover,
   when `ω` is an `S`-integral order basis (`IsSIntegralOrderBasis S ω`) and `α` generates the
   associated `S`-order `Λ_{S, ω} = ⨁_r 𝓞_{K, S} ω_r` over `𝓞_{K, S}`
   (`GeneratesSIntegralOrder S ω α`), we machine-check via the monic characteristic polynomial of
   `α` that `D_{M/K}(1, α, …, α^m) / D_{M/K}(ω) ∈ 𝓞_{K, S}ˣ`, yielding sub-exponential projective
   height bounds for monogenic `S`-order generators (improving Evertse and Győry, *Discriminant
   Equations in Diophantine Number Theory*, Cambridge University Press, 2017, Chapters 6 & 8 in
   the `|S| ≥ 3` comparable-prime Siegel-conductor regime).
-/

set_option autoImplicit false

namespace TruthMines.DecomposableFormSubexponential

open scoped Classical Finset BigOperators Matrix NumberField Polynomial
open NumberField
open TruthMines.NumberFieldSubexponentialAbc
open TruthMines.UniformAbcAndHyperbolicSiegelSubexponential

/-! ## Section 1: Normal-Closure Splitting Extensions and Matrix Adjugate Dual Span -/

/-- Canonical normal-closure splitting number field of `M / K` inside `AlgebraicClosure K`. -/
noncomputable abbrev NormalClosureSplit (K M : Type*) [Field K] [Field M] [Algebra K M] : Type _ :=
  ↥(IntermediateField.normalClosure K M (AlgebraicClosure K))

private lemma finiteDimensional_of_numberField_tower
    (K M : Type*) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M] :
    FiniteDimensional K M := by
  have : IsScalarTower ℚ K M := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  exact Module.Finite.of_restrictScalars_finite ℚ K M

noncomputable instance instNumberFieldNormalClosureSplit
    (K M : Type*) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M] :
    NumberField (NormalClosureSplit K M) := by
  have : FiniteDimensional K M := finiteDimensional_of_numberField_tower K M
  have : FiniteDimensional K (NormalClosureSplit K M) :=
    normalClosure.is_finiteDimensional K M (AlgebraicClosure K)
  have : IsScalarTower ℚ K (NormalClosureSplit K M) :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have : FiniteDimensional ℚ (NormalClosureSplit K M) :=
    Module.Finite.trans K (NormalClosureSplit K M)
  exact {}

/-- Bijection between `K`-embeddings of `M` into `NormalClosureSplit K M` and into
`AlgebraicClosure K`. -/
private noncomputable def algHomNormalClosureEquiv
    (K M : Type*) [Field K] [Field M] [Algebra K M] :
    (M →ₐ[K] NormalClosureSplit K M) ≃ (M →ₐ[K] AlgebraicClosure K) where
  toFun g := (IntermediateField.val _).comp g
  invFun f :=
    f.codRestrict (IntermediateField.normalClosure K M (AlgebraicClosure K)).toSubalgebra
      (fun x => AlgHom.fieldRange_le_normalClosure f ⟨x, rfl⟩)
  left_inv g := by ext x; rfl
  right_inv f := by ext x; rfl

private lemma card_algHom_normalClosureSplit
    (K M : Type*) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M] :
    Fintype.card (M →ₐ[K] NormalClosureSplit K M) = Module.finrank K M := by
  have : FiniteDimensional K M := finiteDimensional_of_numberField_tower K M
  rw [Fintype.card_congr (algHomNormalClosureEquiv K M)]
  exact AlgHom.card K M (AlgebraicClosure K)

private lemma algebraMap_norm_eq_prod_normalClosureSplit
    (K M : Type*) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M] (z : M) :
    algebraMap K (NormalClosureSplit K M) (Algebra.norm K z) =
      ∏ σ : (M →ₐ[K] NormalClosureSplit K M), σ z := by
  have : FiniteDimensional K M := finiteDimensional_of_numberField_tower K M
  let ι : NormalClosureSplit K M →ₐ[K] AlgebraicClosure K := IntermediateField.val _
  apply ι.injective
  change ι (algebraMap K (NormalClosureSplit K M) (Algebra.norm K z)) =
    ι (∏ σ : (M →ₐ[K] NormalClosureSplit K M), σ z)
  rw [ι.commutes (Algebra.norm K z), Algebra.norm_eq_prod_embeddings K (AlgebraicClosure K) z,
    map_prod]
  exact (Equiv.prod_comp (algHomNormalClosureEquiv K M) (fun f => f z)).symm

private lemma algebraMap_discr_eq_det_sq_normalClosureSplit
    {κ : Type*} [DecidableEq κ] [Fintype κ]
    (K M : Type*) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
    (b : κ → M) (e : κ ≃ (M →ₐ[K] NormalClosureSplit K M)) :
    algebraMap K (NormalClosureSplit K M) (Algebra.discr K b) =
      (Matrix.of (fun i j : κ => (e j) (b i))).det ^ 2 := by
  have : FiniteDimensional K M := finiteDimensional_of_numberField_tower K M
  let ι : NormalClosureSplit K M →ₐ[K] AlgebraicClosure K := IntermediateField.val _
  apply ι.injective
  change ι (algebraMap K (NormalClosureSplit K M) (Algebra.discr K b)) =
    ι ((Matrix.of (fun i j : κ => (e j) (b i))).det ^ 2)
  rw [ι.commutes (Algebra.discr K b),
    Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two K (AlgebraicClosure K) b
      (e.trans (algHomNormalClosureEquiv K M)),
    map_pow]
  have hdet_map :
      ι (Matrix.of (fun i j : κ => (e j) (b i))).det =
        (ι.toRingHom.mapMatrix (Matrix.of (fun i j : κ => (e j) (b i)))).det :=
    RingHom.map_det ι.toRingHom _
  rw [hdet_map]
  congr 2

/-- If an `r × r` matrix `E` over a field `L` has `E.det ≠ 0`, its columns `(fun u => E u k)` span
`Fin r → L`. -/
private lemma pi_single_mem_span_cols_of_det_ne_zero
    {L : Type*} [Field L] {r : ℕ} {E : Matrix (Fin r) (Fin r) L} (hdet : E.det ≠ 0)
    {S : Submodule L (Fin r → L)} (hcols : ∀ k : Fin r, (fun u : Fin r => E u k) ∈ S)
    (u₀ : Fin r) :
    (Pi.single u₀ (1 : L) : Fin r → L) ∈ S := by
  let B : Matrix (Fin r) (Fin r) L := (E.det)⁻¹ • E.adjugate
  have hEB : E * B = 1 := by
    dsimp only [B]
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet, one_smul]
  have hlin :
      (Pi.single u₀ (1 : L) : Fin r → L) =
        ∑ k : Fin r, B k u₀ • (fun u : Fin r => E u k) := by
    ext u
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hentry : (E * B) u u₀ = (1 : Matrix (Fin r) (Fin r) L) u u₀ := by rw [hEB]
    simp only [Matrix.mul_apply, Matrix.one_apply] at hentry
    have hcomm : ∑ k : Fin r, B k u₀ * E u k = ∑ k : Fin r, E u k * B k u₀ :=
      Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [Pi.single_apply, hcomm, hentry]
  rw [hlin]
  exact Submodule.sum_mem S fun k _ => Submodule.smul_mem S _ (hcols k)

/-- If an `(m + 1) × (m + 1)` matrix `E` over a field `L` has `E.det ≠ 0` and top row
`E 0 k = 1` for all `k`, then the `m` difference columns `fun u : Fin m => E u.succ j.succ - E u.succ 0`
span `Fin m → L`. -/
private lemma span_diff_cols_eq_top_of_det_ne_zero_top_row_one
    {L : Type*} [Field L] {m : ℕ} {E : Matrix (Fin (m + 1)) (Fin (m + 1)) L}
    (hdet : E.det ≠ 0) (htop : ∀ k : Fin (m + 1), E 0 k = 1)
    {S : Submodule L (Fin m → L)}
    (hdiff : ∀ j : Fin m, (fun u : Fin m => E u.succ j.succ - E u.succ 0) ∈ S) :
    S = ⊤ := by
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) L := (E.det)⁻¹ • E.adjugate
  have hEB : E * B = 1 := by
    dsimp only [B]
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet, one_smul]
  have hsingle : ∀ u₀ : Fin m, (Pi.single u₀ (1 : L) : Fin m → L) ∈ S := by
    intro u₀
    have hrow0 : B 0 u₀.succ = - ∑ j : Fin m, B j.succ u₀.succ := by
      have h0 : (E * B) 0 u₀.succ = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) L) 0 u₀.succ := by
        rw [hEB]
      simp only [Matrix.mul_apply, htop, one_mul, Matrix.one_apply,
        (Fin.succ_ne_zero u₀).symm, ↓reduceIte] at h0
      rw [Fin.sum_univ_succ] at h0
      exact eq_neg_of_add_eq_zero_left h0
    have hlin :
        (Pi.single u₀ (1 : L) : Fin m → L) =
          ∑ j : Fin m, B j.succ u₀.succ • (fun u : Fin m => E u.succ j.succ - E u.succ 0) := by
      ext u
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hentry :
          (E * B) u.succ u₀.succ =
            (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) L) u.succ u₀.succ := by
        rw [hEB]
      simp only [Matrix.mul_apply, Matrix.one_apply, Fin.succ_inj] at hentry
      rw [Fin.sum_univ_succ, hrow0] at hentry
      have hcalc :
          ∑ j : Fin m, B j.succ u₀.succ * (E u.succ j.succ - E u.succ 0) =
            E u.succ 0 * (- ∑ j : Fin m, B j.succ u₀.succ) +
              ∑ j : Fin m, E u.succ j.succ * B j.succ u₀.succ := by
        simp only [mul_sub, Finset.sum_sub_distrib]
        have hc1 :
            ∑ j : Fin m, B j.succ u₀.succ * E u.succ j.succ =
              ∑ j : Fin m, E u.succ j.succ * B j.succ u₀.succ :=
          Finset.sum_congr rfl fun j _ => mul_comm _ _
        have hc2 :
            (∑ j : Fin m, B j.succ u₀.succ * E u.succ 0) =
              E u.succ 0 * ∑ j : Fin m, B j.succ u₀.succ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => mul_comm _ _
        rw [hc1, hc2]
        ring
      rw [Pi.single_apply, hcalc, hentry]
    rw [hlin]
    exact Submodule.sum_mem S fun j _ => Submodule.smul_mem S _ (hdiff j)
  rw [eq_top_iff]
  intro w _
  have hw : w = ∑ u : Fin m, w u • (Pi.single u (1 : L) : Fin m → L) := by
    ext u
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hw]
  exact Submodule.sum_mem S fun u _ => Submodule.smul_mem S _ (hsingle u)

/-! ## Section 2: Multi-Component Tower Norm-Form Equations and Bridge Sharpness -/

/-- The `(r + 1)`-variable `K`-linear combination
`∑_{u < r} x_u v_u + x_r θ ∈ M` associated to a `K`-basis `v : Fin r → F` and an element `θ ∈ M`
in a field tower `K ⊆ F ⊆ M`. -/
noncomputable def towerLinearComb
    {K F M : Type*} [Field K] [Field F] [Field M]
    [Algebra K F] [Algebra F M] [Algebra K M] [IsScalarTower K F M]
    {r : ℕ} (v : Module.Basis (Fin r) K F) (θ : M) (x : Fin (r + 1) → K) : M :=
  (∑ u : Fin r, algebraMap K M (x (Fin.castSucc u)) * algebraMap F M (v u)) +
    algebraMap K M (x (Fin.last r)) * θ

/-- The `(r + 1)`-variable tower norm form `N_{M/K}(∑_{u < r} x_u v_u + x_r θ) ∈ K`. -/
noncomputable def towerNormForm
    {K F M : Type*} [Field K] [Field F] [Field M]
    [Algebra K F] [Algebra F M] [Algebra K M] [IsScalarTower K F M]
    {r : ℕ} (v : Module.Basis (Fin r) K F) (θ : M) (x : Fin (r + 1) → K) : K :=
  Algebra.norm K (towerLinearComb v θ x)

private lemma algHom_eq_of_eq_on_base_and_gen
    {K F M L : Type*} [Field K] [Field F] [Field M] [Field L]
    [Algebra K F] [Algebra F M] [Algebra K M] [IsScalarTower K F M] [Algebra K L]
    {θ : M} (hθ : IntermediateField.adjoin F ({θ} : Set M) = ⊤)
    {σ₁ σ₂ : M →ₐ[K] L}
    (hF : ∀ y : F, σ₁ (algebraMap F M y) = σ₂ (algebraMap F M y))
    (hgen : σ₁ θ = σ₂ θ) :
    σ₁ = σ₂ := by
  let E_eq : IntermediateField F M :=
    { carrier := {z : M | σ₁ z = σ₂ z}
      mul_mem' := fun {a b} ha hb => by
        change σ₁ (a * b) = σ₂ (a * b)
        rw [map_mul, map_mul, ha, hb]
      one_mem' := by
        change σ₁ 1 = σ₂ 1
        rw [map_one, map_one]
      add_mem' := fun {a b} ha hb => by
        change σ₁ (a + b) = σ₂ (a + b)
        rw [map_add, map_add, ha, hb]
      zero_mem' := by
        change σ₁ 0 = σ₂ 0
        rw [map_zero, map_zero]
      algebraMap_mem' := fun y => hF y
      inv_mem' := fun a ha => by
        change σ₁ a⁻¹ = σ₂ a⁻¹
        rw [map_inv₀, map_inv₀, ha] }
  have hle : IntermediateField.adjoin F ({θ} : Set M) ≤ E_eq :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hgen)
  rw [hθ] at hle
  ext z
  exact hle ( trivial : z ∈ (⊤ : IntermediateField F M) )

set_option linter.style.haveILetI false in
private lemma exists_fiber_finset_normalClosureSplit
    {K F M : Type*} [Field K] [NumberField K] [Field F] [NumberField F]
    [Field M] [NumberField M]
    [Algebra K F] [Algebra F M] [Algebra K M] [IsScalarTower K F M]
    (τ_bar : F →ₐ[K] AlgebraicClosure K) :
    ∃ S_fib : Finset (M →ₐ[K] NormalClosureSplit K M),
      S_fib.card = Module.finrank F M ∧
        ∀ σ ∈ S_fib, ∀ y : F,
          (IntermediateField.val _) (σ (algebraMap F M y)) = τ_bar y := by
  have : FiniteDimensional F M := finiteDimensional_of_numberField_tower F M
  letI : Algebra F (AlgebraicClosure K) := τ_bar.toAlgebra
  have : IsScalarTower K F (AlgebraicClosure K) :=
    IsScalarTower.of_algebraMap_eq (fun c => (τ_bar.commutes c).symm)
  let liftFn : (M →ₐ[F] AlgebraicClosure K) → (M →ₐ[K] NormalClosureSplit K M) :=
    fun g => (algHomNormalClosureEquiv K M).symm (g.restrictScalars K)
  have hinj : Function.Injective liftFn := by
    intro g₁ g₂ h
    have h1 : g₁.restrictScalars K = g₂.restrictScalars K :=
      (algHomNormalClosureEquiv K M).symm.injective h
    ext z
    exact AlgHom.congr_fun h1 z
  refine ⟨Finset.univ.image liftFn, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ,
      AlgHom.card F M (AlgebraicClosure K)]
  · intro σ hσ y
    rcases Finset.mem_image.mp hσ with ⟨g, _, rfl⟩
    have hval : (IntermediateField.val _).comp (liftFn g) = g.restrictScalars K :=
      (algHomNormalClosureEquiv K M).apply_symm_apply (g.restrictScalars K)
    have hy : (IntermediateField.val _) ((liftFn g) (algebraMap F M y)) = g (algebraMap F M y) :=
      AlgHom.congr_fun hval (algebraMap F M y)
    exact hy.trans (g.commutes y)

private noncomputable def towerLinearFormOfEmb
    {K F M : Type*} [Field K] [Field F] [Field M]
    [Algebra K F] [Algebra F M] [Algebra K M] [IsScalarTower K F M]
    {r : ℕ} (v : Module.Basis (Fin r) K F) (θ : M)
    (σ : M →ₐ[K] NormalClosureSplit K M) :
    Fin (r + 1) → NormalClosureSplit K M :=
  Fin.lastCases (σ θ) (fun u => σ (algebraMap F M (v u)))

private lemma evalLinearForm_towerLinearFormOfEmb
    {K F M : Type*} [Field K] [Field F] [Field M]
    [Algebra K F] [Algebra F M] [Algebra K M] [IsScalarTower K F M]
    {r : ℕ} (v : Module.Basis (Fin r) K F) (θ : M)
    (σ : M →ₐ[K] NormalClosureSplit K M) (x : Fin (r + 1) → K) :
    evalLinearForm (towerLinearFormOfEmb v θ σ)
        (fun w => algebraMap K (NormalClosureSplit K M) (x w)) =
      σ (towerLinearComb v θ x) := by
  unfold evalLinearForm towerLinearFormOfEmb towerLinearComb
  rw [Fin.sum_univ_castSucc, Fin.lastCases_last, map_add, map_sum, map_mul, σ.commutes]
  congr 1
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [Fin.lastCases_castSucc, map_mul, σ.commutes, mul_comm]
  · rw [mul_comm]

private lemma towerNormForm_factored_and_connected
    {K F M : Type*} [Field K] [NumberField K] [Field F] [NumberField F]
    [Field M] [NumberField M]
    [Algebra K F] [Algebra F M] [Algebra K M] [IsScalarTower K F M]
    {r : ℕ} (hr : 1 ≤ r) (hd : 3 ≤ Module.finrank F M)
    (v : Module.Basis (Fin r) K F) {θ : M}
    (hθ : IntermediateField.adjoin F ({θ} : Set M) = ⊤) :
    let L := NormalClosureSplit K M
    let n := Fintype.card (M →ₐ[K] L)
    let e_emb : Fin n ≃ (M →ₐ[K] L) := (Fintype.equivFin (M →ₐ[K] L)).symm
    let ℒ : Fin n → Fin (r + 1) → L := fun i => towerLinearFormOfEmb v θ (e_emb i)
    let b₀ : Fin (r + 1) → L := Pi.single (Fin.last r) (1 : L)
    IsFactoredMap L (towerNormForm v θ) (1 : L) ℒ (fun _ => 1) ∧
      IsGyoryConnected ℒ {b₀} := by
  intro L n e_emb ℒ b₀
  have hfd_KF : FiniteDimensional K F := finiteDimensional_of_numberField_tower K F
  have hfd_FM : FiniteDimensional F M := finiteDimensional_of_numberField_tower F M
  have hfd_KM : FiniteDimensional K M := finiteDimensional_of_numberField_tower K M
  have hfinrank_KF : Module.finrank K F = r := by
    rw [Module.finrank_eq_card_basis v, Fintype.card_fin]
  have hn_eq : n = r * Module.finrank F M := by
    dsimp only [n, L]
    rw [card_algHom_normalClosureSplit K M, ← Module.finrank_mul_finrank K F M, hfinrank_KF]
  have hn_pos : 0 < n := by
    have : 3 ≤ n := by nlinarith [hr, hd, hn_eq]
    omega
  have hfac : IsFactoredMap L (towerNormForm v θ) (1 : L) ℒ (fun _ => 1) := by
    refine ⟨one_ne_zero, fun _ => le_rfl, fun x => ?_⟩
    unfold towerNormForm evalFactoredDecomposable
    rw [one_mul, algebraMap_norm_eq_prod_normalClosureSplit K M (towerLinearComb v θ x)]
    rw [← Equiv.prod_comp e_emb (fun σ => σ (towerLinearComb v θ x))]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [pow_one, evalLinearForm_towerLinearFormOfEmb]
  -- Helper: any two distinct indices sharing the same F-restriction are TriangleAdj
  have htri_of_same_base :
      ∀ {i₁ i₂ : Fin n}, i₁ ≠ i₂ →
        (∀ y : F, (e_emb i₁) (algebraMap F M y) = (e_emb i₂) (algebraMap F M y)) →
        TriangleAdj ℒ i₁ i₂ := by
    intro i₁ i₂ hne12 hbase12
    let σ₁ : M →ₐ[K] L := e_emb i₁
    let σ₂ : M →ₐ[K] L := e_emb i₂
    let τ_bar : F →ₐ[K] AlgebraicClosure K :=
      ((IntermediateField.val _).comp σ₁).comp (IsScalarTower.toAlgHom K F M)
    obtain ⟨S_fib, hcard_fib, hmem_fib⟩ := exists_fiber_finset_normalClosureSplit (M := M) τ_bar
    have hcard_er : 1 ≤ ((S_fib.erase σ₁).erase σ₂).card := by
      have h1 : (S_fib.erase σ₁).card + 1 ≥ S_fib.card := by
        by_cases hmem : σ₁ ∈ S_fib
        · have := Finset.card_erase_add_one hmem; omega
        · rw [Finset.erase_eq_of_notMem hmem]; omega
      by_cases hmem2 : σ₂ ∈ S_fib.erase σ₁
      · have := Finset.card_erase_add_one hmem2; omega
      · rw [Finset.erase_eq_of_notMem hmem2]; omega
    obtain ⟨σ₃, hσ₃_mem⟩ := Finset.card_pos.mp (by omega : 0 < ((S_fib.erase σ₁).erase σ₂).card)
    have hσ₃_ne2 : σ₃ ≠ σ₂ := (Finset.mem_erase.mp hσ₃_mem).1
    have hσ₃_er1 : σ₃ ∈ S_fib.erase σ₁ := (Finset.mem_erase.mp hσ₃_mem).2
    have hσ₃_ne1 : σ₃ ≠ σ₁ := (Finset.mem_erase.mp hσ₃_er1).1
    have hσ₃_S : σ₃ ∈ S_fib := Finset.mem_of_mem_erase hσ₃_er1
    have hbase31 : ∀ y : F, σ₃ (algebraMap F M y) = σ₁ (algebraMap F M y) := by
      intro y
      apply (IntermediateField.val _).injective
      exact hmem_fib σ₃ hσ₃_S y
    let i₃ : Fin n := e_emb.symm σ₃
    have he3 : e_emb i₃ = σ₃ := e_emb.apply_symm_apply σ₃
    have hσ₁_ne_σ₂ : σ₁ ≠ σ₂ := fun h => hne12 (e_emb.injective h)
    have ht12 : σ₁ θ ≠ σ₂ θ := fun h =>
      hσ₁_ne_σ₂ (algHom_eq_of_eq_on_base_and_gen hθ hbase12 h)
    have ht23 : σ₂ θ ≠ σ₃ θ := fun h =>
      hσ₃_ne2.symm (algHom_eq_of_eq_on_base_and_gen hθ
        (fun y => (hbase12 y).symm.trans (hbase31 y).symm) h)
    have ht31 : σ₃ θ ≠ σ₁ θ := fun h =>
      hσ₃_ne1 (algHom_eq_of_eq_on_base_and_gen hθ hbase31 h)
    refine ⟨i₃, σ₂ θ - σ₃ θ, σ₃ θ - σ₁ θ, σ₁ θ - σ₂ θ,
      sub_ne_zero.mpr ht23, sub_ne_zero.mpr ht31, sub_ne_zero.mpr ht12, ?_⟩
    intro w
    refine Fin.lastCases ?_ ?_ w
    · dsimp only [ℒ, towerLinearFormOfEmb]
      rw [he3, Fin.lastCases_last, Fin.lastCases_last, Fin.lastCases_last]
      change (σ₂ θ - σ₃ θ) * σ₁ θ + (σ₃ θ - σ₁ θ) * σ₂ θ + (σ₁ θ - σ₂ θ) * σ₃ θ = 0
      ring
    · intro u
      dsimp only [ℒ, towerLinearFormOfEmb]
      rw [he3, Fin.lastCases_castSucc, Fin.lastCases_castSucc, Fin.lastCases_castSucc]
      change (σ₂ θ - σ₃ θ) * σ₁ (algebraMap F M (v u)) +
        (σ₃ θ - σ₁ θ) * σ₂ (algebraMap F M (v u)) +
        (σ₁ θ - σ₂ θ) * σ₃ (algebraMap F M (v u)) = 0
      rw [← hbase12 (v u), hbase31 (v u)]
      ring
  -- Every triangle component contains the bridge form b₀ = Pi.single (Fin.last r) 1
  have hb₀_in_comp : ∀ i : Fin n, b₀ ∈ triangleComponentSpan ℒ i := by
    intro i
    let σ₁ : M →ₐ[K] L := e_emb i
    let τ_bar : F →ₐ[K] AlgebraicClosure K :=
      ((IntermediateField.val _).comp σ₁).comp (IsScalarTower.toAlgHom K F M)
    obtain ⟨S_fib, hcard_fib, hmem_fib⟩ := exists_fiber_finset_normalClosureSplit (M := M) τ_bar
    have hcard_er : 0 < (S_fib.erase σ₁).card := by
      by_cases hmem : σ₁ ∈ S_fib
      · have := Finset.card_erase_add_one hmem; omega
      · rw [Finset.erase_eq_of_notMem hmem]; omega
    obtain ⟨σ₂, hσ₂_er⟩ := Finset.card_pos.mp hcard_er
    have hσ₂_ne1 : σ₂ ≠ σ₁ := (Finset.mem_erase.mp hσ₂_er).1
    have hσ₂_S : σ₂ ∈ S_fib := Finset.mem_of_mem_erase hσ₂_er
    have hbase12 : ∀ y : F, σ₁ (algebraMap F M y) = σ₂ (algebraMap F M y) := by
      intro y
      apply (IntermediateField.val _).injective
      exact (hmem_fib σ₂ hσ₂_S y).symm
    let i₂ : Fin n := e_emb.symm σ₂
    have he2 : e_emb i₂ = σ₂ := e_emb.apply_symm_apply σ₂
    have hne_i : i ≠ i₂ := fun h => hσ₂_ne1 (by rw [← he2, ← h])
    have hbase_i : ∀ y : F, (e_emb i) (algebraMap F M y) = (e_emb i₂) (algebraMap F M y) := by
      intro y; rw [he2]; exact hbase12 y
    have htri : TriangleAdj ℒ i i₂ := htri_of_same_base hne_i hbase_i
    have hmem_i : ℒ i ∈ triangleComponentSpan ℒ i :=
      Submodule.subset_span ⟨i, Relation.ReflTransGen.refl, rfl⟩
    have hmem_i₂ : ℒ i₂ ∈ triangleComponentSpan ℒ i :=
      Submodule.subset_span ⟨i₂, Relation.ReflTransGen.single htri, rfl⟩
    have ht12 : σ₁ θ ≠ σ₂ θ := fun h =>
      hσ₂_ne1.symm (algHom_eq_of_eq_on_base_and_gen hθ hbase12 h)
    have hb₀_eq : b₀ = (σ₁ θ - σ₂ θ)⁻¹ • (ℒ i - ℒ i₂) := by
      funext w
      refine Fin.lastCases ?_ ?_ w
      · simp only [b₀, ℒ, towerLinearFormOfEmb, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, he2,
          Pi.single_eq_same, Fin.lastCases_last]
        exact (inv_mul_cancel₀ (sub_ne_zero.mpr ht12)).symm
      · intro u
        simp only [b₀, ℒ, towerLinearFormOfEmb, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, he2,
          Pi.single_eq_of_ne (Fin.castSucc_ne_last u), Fin.lastCases_castSucc]
        change 0 = (σ₁ θ - σ₂ θ)⁻¹ * (σ₁ (algebraMap F M (v u)) - σ₂ (algebraMap F M (v u)))
        rw [hbase12 (v u), sub_self, mul_zero]
    rw [hb₀_eq]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hmem_i hmem_i₂)
  refine ⟨hfac, ⟨Fin.pos_iff_nonempty.mp hn_pos, ?_, ?_⟩⟩
  · -- Full dual rank r + 1: Submodule.span L (Set.range ℒ) = ⊤
    let S_all : Submodule L (Fin (r + 1) → L) := Submodule.span L (Set.range ℒ)
    let i₀ : Fin n := ⟨0, hn_pos⟩
    have hcomp_le : triangleComponentSpan ℒ i₀ ≤ S_all :=
      Submodule.span_mono (Set.image_subset_range ℒ _)
    have hb₀_mem : b₀ ∈ S_all := hcomp_le (hb₀_in_comp i₀)
    have hcard_F : Fintype.card (F →ₐ[K] AlgebraicClosure K) = r := by
      rw [AlgHom.card K F (AlgebraicClosure K), hfinrank_KF]
    let e_F : Fin r ≃ (F →ₐ[K] AlgebraicClosure K) :=
      (Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard_F]))
    have hex_rep : ∀ k : Fin r,
        ∃ i : Fin n, ∀ y : F,
          (IntermediateField.val _) ((e_emb i) (algebraMap F M y)) = (e_F k) y := by
      intro k
      obtain ⟨S_fib, hcard_fib, hmem_fib⟩ :=
        exists_fiber_finset_normalClosureSplit (M := M) (e_F k)
      obtain ⟨σ, hσ⟩ := Finset.card_pos.mp (by omega : 0 < S_fib.card)
      refine ⟨e_emb.symm σ, fun y => ?_⟩
      rw [e_emb.apply_symm_apply]
      exact hmem_fib σ hσ y
    choose rep hrep using hex_rep
    let E_F : Matrix (Fin r) (Fin r) L :=
      Matrix.of fun u k : Fin r => (e_emb (rep k)) (algebraMap F M (v u))
    have hEF_det : E_F.det ≠ 0 := by
      intro h0
      let ι : L →ₐ[K] AlgebraicClosure K := IntermediateField.val _
      have hmap_det :
          (Algebra.embeddingsMatrixReindex K (AlgebraicClosure K) v e_F).det =
            ι.toRingHom E_F.det := by
        rw [RingHom.map_det]
        congr 1
        ext u k
        exact (hrep k (v u)).symm
      have hdiscr :=
        Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two K (AlgebraicClosure K) v e_F
      rw [hmap_det, h0, map_zero, zero_pow (by norm_num : 2 ≠ 0)] at hdiscr
      exact Algebra.discr_not_zero_of_basis K v
        ((RingHom.injective (algebraMap K (AlgebraicClosure K)))
          (hdiscr.trans (map_zero _).symm))
    let liftSub : (Fin r → L) →ₗ[L] (Fin (r + 1) → L) :=
      { toFun := fun w => Fin.lastCases 0 w
        map_add' := fun w₁ w₂ => by
          ext z; refine Fin.lastCases ?_ ?_ z <;> simp
        map_smul' := fun c w => by
          ext z; refine Fin.lastCases ?_ ?_ z <;> simp }
    let S_sub : Submodule L (Fin r → L) := S_all.comap liftSub
    have hcols_sub : ∀ k : Fin r, (fun u : Fin r => E_F u k) ∈ S_sub := by
      intro k
      change Fin.lastCases (0 : L) (fun u : Fin r => E_F u k) ∈ S_all
      have hcol_eq :
          Fin.lastCases (0 : L) (fun u : Fin r => E_F u k) =
            ℒ (rep k) - ((e_emb (rep k)) θ) • b₀ := by
        ext z
        refine Fin.lastCases ?_ ?_ z
        · simp [ℒ, towerLinearFormOfEmb, b₀, Fin.lastCases_last]
        · intro u
          simp [ℒ, towerLinearFormOfEmb, b₀, E_F, Fin.lastCases_castSucc]
      rw [hcol_eq]
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨rep k, rfl⟩)
        (Submodule.smul_mem _ _ hb₀_mem)
    have hsingle_cast : ∀ u₀ : Fin r,
        (Pi.single (Fin.castSucc u₀) (1 : L) : Fin (r + 1) → L) ∈ S_all := by
      intro u₀
      have hmem : (Pi.single u₀ (1 : L) : Fin r → L) ∈ S_sub :=
        pi_single_mem_span_cols_of_det_ne_zero hEF_det hcols_sub u₀
      have heq : liftSub (Pi.single u₀ (1 : L)) = Pi.single (Fin.castSucc u₀) (1 : L) := by
        ext z
        refine Fin.lastCases ?_ ?_ z
        · dsimp only [liftSub]
          simp
        · intro u
          dsimp only [liftSub]
          simp [Pi.single_apply]
      rwa [Submodule.mem_comap, heq] at hmem
    rw [eq_top_iff]
    intro w _
    have hw :
        w = (∑ u : Fin r, w (Fin.castSucc u) • Pi.single (Fin.castSucc u) (1 : L)) +
              w (Fin.last r) • b₀ := by
      ext z
      refine Fin.lastCases ?_ ?_ z
      · simp only [b₀, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_eq_same, mul_one]
        have hz0 : ∑ u : Fin r, w (Fin.castSucc u) *
            (Pi.single (Fin.castSucc u) (1 : L) : Fin (r + 1) → L) (Fin.last r) = 0 :=
          Finset.sum_eq_zero fun u _ => by
            rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last u).symm, mul_zero]
        rw [hz0, zero_add]
      · intro u
        simp [b₀, Finset.sum_apply, Pi.single_apply, (Fin.castSucc_ne_last u)]
    rw [hw]
    exact Submodule.add_mem _
      (Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (hsingle_cast u))
      (Submodule.smul_mem _ _ hb₀_mem)
  · -- Connectedness across {b₀}
    intro i j
    refine Relation.ReflTransGen.single (Or.inr ?_)
    exact ⟨b₀, Finset.mem_singleton_self b₀, hb₀_in_comp i, hb₀_in_comp j⟩

/-- **Sub-Exponential Projective `S`-Unit Multi-Component Tower Norm-Form Theorem**:
For any tower of algebraic number fields `K ⊆ F ⊆ M` with `[F : K] = r ≥ 1`, `[M : F] ≥ 3`,
`K`-basis `v : Module.Basis (Fin r) K F`, and relative primitive generator `θ ∈ M` (`F(θ) = M`),
there exist `C₀, C₁ > 0` (independent of `S` and `x`) such that every `S`-integral tuple
`x : Fin (r + 1) → K` with `x (Fin.last r) ≠ 0` and `N_{M/K}(∑_{u < r} x_u v_u + x_r θ) ∈ 𝓞_{K, S}ˣ`
satisfies
`Height.logHeight x / [K : ℚ] ≤ C₀ * exp(C₁ * subexpPsi (max (siegelLogConductor S) 16))`. -/
theorem tower_norm_form_projective_sunit_subexponential
    {K F M : Type*} [Field K] [NumberField K] [Field F] [NumberField F]
    [Field M] [NumberField M]
    [Algebra K F] [Algebra F M] [Algebra K M] [IsScalarTower K F M]
    {r : ℕ} (hr : 1 ≤ r) (hd : 3 ≤ Module.finrank F M)
    (v : Module.Basis (Fin r) K F) {θ : M}
    (hθ : IntermediateField.adjoin F ({θ} : Set M) = ⊤) :
    ∃ (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
      ∀ (S : Finset (FinitePlace K)) (x : Fin (r + 1) → K),
        (∀ w : Fin (r + 1), IsSIntegral S (x w)) →
        IsSUnit S (towerNormForm v θ x) →
        x (Fin.last r) ≠ 0 →
        let W₀ := max (siegelLogConductor S) 16
        Height.logHeight x / (Module.finrank ℚ K : ℝ) ≤
          C₀ * Real.exp (C₁ * subexpPsi W₀) := by
  let L := NormalClosureSplit K M
  let n := Fintype.card (M →ₐ[K] L)
  let e_emb : Fin n ≃ (M →ₐ[K] L) := (Fintype.equivFin (M →ₐ[K] L)).symm
  let ℒ : Fin n → Fin (r + 1) → L := fun i => towerLinearFormOfEmb v θ (e_emb i)
  let b₀ : Fin (r + 1) → L := Pi.single (Fin.last r) (1 : L)
  obtain ⟨hfac, hgyory⟩ := towerNormForm_factored_and_connected hr hd v hθ
  obtain ⟨C₀, C₁, hC₀, hC₁, hbound⟩ :=
    factored_map_projective_sunit_subexponential (towerNormForm v θ) (1 : L) ℒ (fun _ => 1) {b₀}
      hfac hgyory
  refine ⟨C₀, C₁, hC₀, hC₁, fun S x hx_int hunit hx_last => hbound S x hx_int hunit ?_⟩
  intro b hb
  rw [Finset.mem_singleton] at hb
  rw [hb]
  unfold evalLinearForm
  rw [Finset.sum_eq_single (Fin.last r)]
  · simp [b₀, hx_last]
  · intro w _ hw
    simp [b₀, Pi.single_eq_of_ne hw]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- **Sub-Exponential Affine Multi-Component Tower Norm-Form Theorem
(Sub-Exponential `S`-Aspect vs. Bugeaud–Győry 1996 and Győry 2019 `arXiv:1901.11289v1`)**:
For any tower of algebraic number fields `K ⊆ F ⊆ M` with `[F : K] = r ≥ 1`, `[M : F] ≥ 3`,
`K`-basis `v : Module.Basis (Fin r) K F`, and relative primitive generator `θ ∈ M` (`F(θ) = M`),
there exist `C₀, C₁ > 0` (independent of `S`, `δ`, and `x`) such that every `S`-integral solution
`x : Fin (r + 1) → K` to `N_{M/K}(∑_{u < r} x_u v_u + x_r θ) = δ` (`δ ∈ K \ {0}`) with
`x (Fin.last r) ≠ 0` satisfies
`max_w h_K(x_w) ≤ C₀ * (1 + h_K(δ)) * exp(C₁ * subexpPsi (max (siegelLogConductor S + 2 * h_K(δ)) 16))`
(improving the `P_S' / log* P_S'` `S`-aspect when `|S| ≥ 3` has comparable prime norms while
placing `2 h_K(δ)` inside `subexpPsi`). -/
theorem tower_norm_form_affine_subexponential
    {K F M : Type*} [Field K] [NumberField K] [Field F] [NumberField F]
    [Field M] [NumberField M]
    [Algebra K F] [Algebra F M] [Algebra K M] [IsScalarTower K F M]
    {r : ℕ} (hr : 1 ≤ r) (hd : 3 ≤ Module.finrank F M)
    (v : Module.Basis (Fin r) K F) {θ : M}
    (hθ : IntermediateField.adjoin F ({θ} : Set M) = ⊤) :
    ∃ (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
      ∀ (S : Finset (FinitePlace K)) {δ : K}, δ ≠ 0 →
        ∀ (x : Fin (r + 1) → K),
          (∀ w : Fin (r + 1), IsSIntegral S (x w)) →
          towerNormForm v θ x = δ →
          x (Fin.last r) ≠ 0 →
          let W_δ := max (siegelLogConductor S + 2 * absoluteLogHeight δ) 16
          ∀ w : Fin (r + 1),
            absoluteLogHeight (x w) ≤
              C₀ * (1 + absoluteLogHeight δ) * Real.exp (C₁ * subexpPsi W_δ) := by
  let L := NormalClosureSplit K M
  let n := Fintype.card (M →ₐ[K] L)
  let e_emb : Fin n ≃ (M →ₐ[K] L) := (Fintype.equivFin (M →ₐ[K] L)).symm
  let ℒ : Fin n → Fin (r + 1) → L := fun i => towerLinearFormOfEmb v θ (e_emb i)
  let b₀ : Fin (r + 1) → L := Pi.single (Fin.last r) (1 : L)
  obtain ⟨hfac, hgyory⟩ := towerNormForm_factored_and_connected hr hd v hθ
  obtain ⟨C₀, C₁, hC₀, hC₁, hbound⟩ :=
    factored_map_affine_subexponential (towerNormForm v θ) (1 : L) ℒ (fun _ => 1) {b₀}
      hfac hgyory
  refine ⟨C₀, C₁, hC₀, hC₁, fun S δ hδ x hx_int hFx hx_last =>
    hbound S hδ x hx_int hFx ?_⟩
  intro b hb
  rw [Finset.mem_singleton] at hb
  rw [hb]
  unfold evalLinearForm
  rw [Finset.sum_eq_single (Fin.last r)]
  · simp [b₀, hx_last]
  · intro w _ hw
    simp [b₀, Pi.single_eq_of_ne hw]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-! ## Section 3: Single-Component Relative Discriminant-Form and Monogenic `S`-Order Bounds -/

/-- Element `α(x₀, x) = x₀ + ∑_{u=0}^{m-1} x_u ω_{u+1} ∈ M` parametrized by a `K`-shift `x₀ ∈ K`
and the `m` non-constant coordinates `x : Fin m → K` with respect to a `K`-basis
`ω : Fin (m + 1) → M` satisfying `ω 0 = 1`. -/
noncomputable def basisShiftedElem
    {K M : Type*} [Field K] [Field M] [Algebra K M] {m : ℕ}
    (ω : Module.Basis (Fin (m + 1)) K M) (x₀ : K) (x : Fin m → K) : M :=
  algebraMap K M x₀ + ∑ u : Fin m, algebraMap K M (x u) * ω u.succ

/-- Relative power-basis discriminant `D_{M/K}(1, α, α², …, α^m) ∈ K` of
`α = basisShiftedElem ω x₀ x`. -/
noncomputable def relativePowerDiscrForm
    {K M : Type*} [Field K] [Field M] [Algebra K M] {m : ℕ}
    (ω : Module.Basis (Fin (m + 1)) K M) (x₀ : K) (x : Fin m → K) : K :=
  Algebra.discr K (fun j : Fin (m + 1) => (basisShiftedElem ω x₀ x) ^ (j : ℕ))

private abbrev OrderedFinPairs (N : ℕ) : Type :=
  { p : Fin N × Fin N // p.1 < p.2 }

private noncomputable def discrRootDiffForm
    {K M : Type*} [Field K] [Field M] [Algebra K M] {m : ℕ}
    (ω : Module.Basis (Fin (m + 1)) K M)
    (e_emb : Fin (m + 1) ≃ (M →ₐ[K] NormalClosureSplit K M))
    (i j : Fin (m + 1)) : Fin m → NormalClosureSplit K M :=
  fun u => (e_emb j) (ω u.succ) - (e_emb i) (ω u.succ)

private lemma evalLinearForm_discrRootDiffForm
    {K M : Type*} [Field K] [Field M] [Algebra K M] {m : ℕ}
    (ω : Module.Basis (Fin (m + 1)) K M)
    (e_emb : Fin (m + 1) ≃ (M →ₐ[K] NormalClosureSplit K M))
    (i j : Fin (m + 1)) (x₀ : K) (x : Fin m → K) :
    evalLinearForm (discrRootDiffForm ω e_emb i j)
        (fun u => algebraMap K (NormalClosureSplit K M) (x u)) =
      (e_emb j) (basisShiftedElem ω x₀ x) - (e_emb i) (basisShiftedElem ω x₀ x) := by
  unfold evalLinearForm discrRootDiffForm basisShiftedElem
  rw [map_add, map_add, (e_emb j).commutes x₀, (e_emb i).commutes x₀,
    add_sub_add_left_eq_sub, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_mul, map_mul, (e_emb j).commutes (x u), (e_emb i).commutes (x u)]
  ring

private lemma algebraMap_relativePowerDiscrForm_eq_prod_pairs
    {K M : Type*} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
    {m : ℕ} (ω : Module.Basis (Fin (m + 1)) K M)
    (e_emb : Fin (m + 1) ≃ (M →ₐ[K] NormalClosureSplit K M))
    (x₀ : K) (x : Fin m → K) :
    algebraMap K (NormalClosureSplit K M) (relativePowerDiscrForm ω x₀ x) =
      ∏ p : OrderedFinPairs (m + 1),
        (evalLinearForm (discrRootDiffForm ω e_emb p.1.1 p.1.2)
          (fun u => algebraMap K (NormalClosureSplit K M) (x u))) ^ 2 := by
  let L := NormalClosureSplit K M
  let α : M := basisShiftedElem ω x₀ x
  have hdiscr :=
    algebraMap_discr_eq_det_sq_normalClosureSplit K M
      (fun j : Fin (m + 1) => α ^ (j : ℕ)) e_emb
  change algebraMap K L (relativePowerDiscrForm ω x₀ x) =
    (Matrix.of (fun j k : Fin (m + 1) => (e_emb k) (α ^ (j : ℕ)))).det ^ 2 at hdiscr
  have hmat_tr :
      (Matrix.of (fun j k : Fin (m + 1) => (e_emb k) (α ^ (j : ℕ))))ᵀ =
        Matrix.vandermonde (fun k : Fin (m + 1) => (e_emb k) α) := by
    ext k j
    simp [Matrix.vandermonde]
  have hdet :
      (Matrix.of (fun j k : Fin (m + 1) => (e_emb k) (α ^ (j : ℕ)))).det =
        ∏ i : Fin (m + 1), ∏ j ∈ Finset.Ioi i, ((e_emb j) α - (e_emb i) α) := by
    rw [← Matrix.det_transpose, hmat_tr, Matrix.det_vandermonde]
  rw [hdiscr, hdet]
  have hrew :
      (∏ i : Fin (m + 1), ∏ j ∈ Finset.Ioi i, ((e_emb j) α - (e_emb i) α)) ^ 2 =
        ∏ i : Fin (m + 1), ∏ j ∈ Finset.Ioi i,
          (evalLinearForm (discrRootDiffForm ω e_emb i j)
            (fun u => algebraMap K L (x u))) ^ 2 := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [evalLinearForm_discrRootDiffForm ω e_emb i j x₀ x]
  rw [hrew, Finset.prod_sigma']
  refine Finset.prod_bij
    (fun s hs => (⟨(s.1, s.2), by simpa [Finset.mem_sigma, Finset.mem_Ioi] using hs⟩ :
      OrderedFinPairs (m + 1)))
    (fun _ _ => Finset.mem_univ _)
    (fun a₁ _ a₂ _ h => by
      rcases a₁ with ⟨i₁, j₁⟩
      rcases a₂ with ⟨i₂, j₂⟩
      rcases Prod.mk.inj (congrArg Subtype.val h) with ⟨rfl, rfl⟩
      rfl)
    (fun p _ => ⟨⟨p.1.1, p.1.2⟩,
      by simp [Finset.mem_sigma, Finset.mem_Ioi, p.2],
      by ext <;> rfl⟩)
    (fun _ _ => rfl)

/-- **Exact `K`-Translation Invariance of the Relative Power Discriminant**:
Shifting `α` by any base-field scalar `x₀ ∈ K` leaves `D_{M/K}(1, α, …, α^m)` unchanged. -/
theorem relativePowerDiscrForm_translation_invariant
    {K M : Type*} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
    {m : ℕ} (ω : Module.Basis (Fin (m + 1)) K M) (x₀ : K) (x : Fin m → K) :
    relativePowerDiscrForm ω x₀ x = relativePowerDiscrForm ω 0 x := by
  let L := NormalClosureSplit K M
  have hcard : Fintype.card (M →ₐ[K] L) = m + 1 := by
    rw [card_algHom_normalClosureSplit K M, Module.finrank_eq_card_basis ω, Fintype.card_fin]
  let e_emb : Fin (m + 1) ≃ (M →ₐ[K] L) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard])
  apply (RingHom.injective (algebraMap K L))
  rw [algebraMap_relativePowerDiscrForm_eq_prod_pairs ω e_emb x₀ x,
    algebraMap_relativePowerDiscrForm_eq_prod_pairs ω e_emb 0 x]

private lemma triangleAdj_symm {L : Type*} [Field L] {m n : ℕ}
    {ℒ : Fin n → Fin m → L} {i j : Fin n} (h : TriangleAdj ℒ i j) :
    TriangleAdj ℒ j i := by
  rcases h with ⟨c, a₁, a₂, a₃, ha₁, ha₂, ha₃, hsum⟩
  refine ⟨c, a₂, a₁, a₃, ha₂, ha₁, ha₃, fun u => ?_⟩
  have hu := hsum u
  linear_combination hu

private lemma reflTransGen_triangleAdj_symm {L : Type*} [Field L] {m n : ℕ}
    {ℒ : Fin n → Fin m → L} {i j : Fin n}
    (h : Relation.ReflTransGen (TriangleAdj ℒ) i j) :
    Relation.ReflTransGen (TriangleAdj ℒ) j i := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    exact (Relation.ReflTransGen.single (triangleAdj_symm hbc)).trans ih

private lemma reflTransGen_triangle_to_gyory {L : Type*} [Field L] {m n : ℕ}
    {ℒ : Fin n → Fin m → L} {ℬ : Finset (Fin m → L)} {i j : Fin n}
    (h : Relation.ReflTransGen (TriangleAdj ℒ) i j) :
    Relation.ReflTransGen (fun a b => TriangleAdj ℒ a b ∨ BridgeAdj ℒ ℬ a b) i j := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    exact Relation.ReflTransGen.tail ih (Or.inl hbc)

private lemma relativePowerDiscrForm_div_factored_and_connected
    {K M : Type*} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
    {m : ℕ} (hm : 2 ≤ m) (ω : Module.Basis (Fin (m + 1)) K M) (hω0 : ω 0 = 1)
    {δ₀ : K} (hδ₀ : δ₀ ≠ 0) :
    let L := NormalClosureSplit K M
    let n_p := Fintype.card (OrderedFinPairs (m + 1))
    ∃ (c₀ : L) (ℒ : Fin n_p → Fin m → L),
      IsFactoredMap L (fun x => relativePowerDiscrForm ω 0 x / δ₀) c₀ ℒ (fun _ => 2) ∧
        IsGyoryConnected ℒ ∅ := by
  intro L n_p
  have hcard : Fintype.card (M →ₐ[K] L) = m + 1 := by
    rw [card_algHom_normalClosureSplit K M, Module.finrank_eq_card_basis ω, Fintype.card_fin]
  let e_emb : Fin (m + 1) ≃ (M →ₐ[K] L) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard])
  let e_pair : Fin n_p ≃ OrderedFinPairs (m + 1) :=
    (Fintype.equivFin (OrderedFinPairs (m + 1))).symm
  let c₀ : L := (algebraMap K L δ₀)⁻¹
  have hc₀_ne : c₀ ≠ 0 :=
    inv_ne_zero ((map_ne_zero_iff (algebraMap K L) (RingHom.injective _)).mpr hδ₀)
  let ℒ : Fin n_p → Fin m → L :=
    fun q => discrRootDiffForm ω e_emb (e_pair q).1.1 (e_pair q).1.2
  refine ⟨c₀, ℒ, ⟨hc₀_ne, fun _ => by norm_num, ?_⟩, ?_⟩
  · intro x
    rw [map_div₀, div_eq_inv_mul,
      algebraMap_relativePowerDiscrForm_eq_prod_pairs ω e_emb 0 x]
    unfold evalFactoredDecomposable
    congr 1
    rw [← Equiv.prod_comp e_pair]
  · let idx1 : Fin (m + 1) := ⟨1, by omega⟩
    have h01 : (0 : Fin (m + 1)) < idx1 := by simp [Fin.lt_def, idx1]
    let p₀ : OrderedFinPairs (m + 1) := ⟨(0, idx1), h01⟩
    let q₀ : Fin n_p := e_pair.symm p₀
    have hnonempty : Nonempty (Fin n_p) := ⟨q₀⟩
    -- 1. Full dual rank m via span_diff_cols_eq_top_of_det_ne_zero_top_row_one
    have hspan : Submodule.span L (Set.range ℒ) = ⊤ := by
      let E : Matrix (Fin (m + 1)) (Fin (m + 1)) L :=
        Matrix.of fun r k : Fin (m + 1) => (e_emb k) (ω r)
      have hdet : E.det ≠ 0 := by
        intro h0
        have hdiscr := algebraMap_discr_eq_det_sq_normalClosureSplit K M ω e_emb
        change algebraMap K L (Algebra.discr K ω) = E.det ^ 2 at hdiscr
        rw [h0, zero_pow (by norm_num : 2 ≠ 0)] at hdiscr
        have : FiniteDimensional K M := finiteDimensional_of_numberField_tower K M
        exact Algebra.discr_not_zero_of_basis K ω
          ((RingHom.injective (algebraMap K L)) (hdiscr.trans (map_zero _).symm))
      have htop : ∀ k : Fin (m + 1), E 0 k = 1 := by
        intro k
        change (e_emb k) (ω 0) = 1
        rw [hω0, map_one]
      refine span_diff_cols_eq_top_of_det_ne_zero_top_row_one hdet htop fun j => ?_
      let p_j : OrderedFinPairs (m + 1) := ⟨(0, j.succ), Fin.succ_pos j⟩
      let q_j : Fin n_p := e_pair.symm p_j
      have hℒ_eq : ℒ q_j = fun u : Fin m => E u.succ j.succ - E u.succ 0 := by
        dsimp only [ℒ, q_j]
        rw [e_pair.apply_symm_apply]
        rfl
      rw [← hℒ_eq]
      exact Submodule.subset_span ⟨q_j, rfl⟩
    -- 2. Single-component TriangleAdj connectedness (ℬ = ∅)
    have htri_triple :
        ∀ {a b c : Fin (m + 1)} (hab : a < b) (hbc : b < c),
          let q_ab := e_pair.symm ⟨(a, b), hab⟩
          let q_bc := e_pair.symm ⟨(b, c), hbc⟩
          let q_ac := e_pair.symm ⟨(a, c), hab.trans hbc⟩
          TriangleAdj ℒ q_ab q_ac ∧ TriangleAdj ℒ q_ab q_bc := by
      intro a b c hab hbc q_ab q_bc q_ac
      have hab_eq : e_pair q_ab = ⟨(a, b), hab⟩ := e_pair.apply_symm_apply _
      have hbc_eq : e_pair q_bc = ⟨(b, c), hbc⟩ := e_pair.apply_symm_apply _
      have hac_eq : e_pair q_ac = ⟨(a, c), hab.trans hbc⟩ := e_pair.apply_symm_apply _
      constructor
      · refine ⟨q_bc, 1, -1, 1, one_ne_zero, neg_ne_zero.mpr one_ne_zero, one_ne_zero, fun u => ?_⟩
        dsimp only [ℒ]
        rw [hab_eq, hbc_eq, hac_eq]
        unfold discrRootDiffForm
        ring
      · refine ⟨q_ac, 1, 1, -1, one_ne_zero, one_ne_zero, neg_ne_zero.mpr one_ne_zero, fun u => ?_⟩
        dsimp only [ℒ]
        rw [hab_eq, hbc_eq, hac_eq]
        unfold discrRootDiffForm
        ring
    have hconn_from_q₀ :
        ∀ q : Fin n_p, Relation.ReflTransGen (TriangleAdj ℒ) q₀ q := by
      intro q
      have hrow0 :
          ∀ (c : Fin (m + 1)) (h0c : (0 : Fin (m + 1)) < c),
            Relation.ReflTransGen (TriangleAdj ℒ) q₀ (e_pair.symm ⟨(0, c), h0c⟩) := by
        intro c h0c
        by_cases hc1 : c = idx1
        · subst hc1
          exact Relation.ReflTransGen.refl
        · have h1c : idx1 < c := by
            have h0lt : 0 < c.val := h0c
            have hne1 : c.val ≠ 1 := fun h => hc1 (Fin.ext h)
            exact Fin.mk_lt_mk.mpr (by omega)
          exact Relation.ReflTransGen.single (htri_triple h01 h1c).1
      rcases hp : e_pair q with ⟨⟨a, b⟩, hab⟩
      have hq_eq : q = e_pair.symm ⟨(a, b), hab⟩ := by
        apply e_pair.injective
        rw [hp, e_pair.apply_symm_apply]
      rw [hq_eq]
      by_cases ha0 : a = 0
      · subst ha0
        exact hrow0 b hab
      · have h0a : (0 : Fin (m + 1)) < a := Fin.pos_iff_ne_zero.mpr ha0
        have hstep1 := hrow0 a h0a
        have hstep2 :
            TriangleAdj ℒ (e_pair.symm ⟨(0, a), h0a⟩) (e_pair.symm ⟨(a, b), hab⟩) :=
          (htri_triple h0a hab).2
        exact Relation.ReflTransGen.tail hstep1 hstep2
    refine ⟨hnonempty, hspan, fun q₁ q₂ => ?_⟩
    have h1 : Relation.ReflTransGen (TriangleAdj ℒ) q₁ q₀ :=
      reflTransGen_triangleAdj_symm (hconn_from_q₀ q₁)
    exact reflTransGen_triangle_to_gyory (h1.trans (hconn_from_q₀ q₂))

/-- **Sub-Exponential Projective `S`-Unit Relative Discriminant-Form Theorem
(Sub-Exponential `S`-Aspect vs. Evertse–Győry 2017, Chapters 6 & 8)**:
For any extension of algebraic number fields `M / K` of relative degree `m + 1 ≥ 3` (`2 ≤ m`),
any `K`-basis `ω : Module.Basis (Fin (m + 1)) K M` with `ω 0 = 1`, and any nonzero scalar
`δ₀ ∈ K \ {0}`, there exist `C₀, C₁ > 0` (independent of `S`, `x₀`, and `x`) such that for every
finite set of places `S : Finset (FinitePlace K)`, every shift `x₀ : K`, and every `S`-integral
tuple `x : Fin m → K` satisfying `D_{M/K}(1, α, …, α^m) / δ₀ ∈ 𝓞_{K, S}ˣ`
(`α = x₀ + ∑_{u=0}^{m-1} x_u ω_{u+1}`),
`Height.logHeight x / [K : ℚ] ≤ C₀ * exp(C₁ * subexpPsi (max (siegelLogConductor S) 16))`. -/
theorem discriminant_form_projective_sunit_subexponential
    {K M : Type*} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
    {m : ℕ} (hm : 2 ≤ m) (ω : Module.Basis (Fin (m + 1)) K M) (hω0 : ω 0 = 1)
    {δ₀ : K} (hδ₀ : δ₀ ≠ 0) :
    ∃ (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
      ∀ (S : Finset (FinitePlace K)) (x₀ : K) (x : Fin m → K),
        (∀ u : Fin m, IsSIntegral S (x u)) →
        IsSUnit S (relativePowerDiscrForm ω x₀ x / δ₀) →
        let W₀ := max (siegelLogConductor S) 16
        Height.logHeight x / (Module.finrank ℚ K : ℝ) ≤
          C₀ * Real.exp (C₁ * subexpPsi W₀) := by
  obtain ⟨c₀, ℒ, hfac, hgyory⟩ :=
    relativePowerDiscrForm_div_factored_and_connected hm ω hω0 hδ₀
  obtain ⟨C₀, C₁, hC₀, hC₁, hbound⟩ :=
    factored_map_projective_sunit_subexponential
      (fun x => relativePowerDiscrForm ω 0 x / δ₀) c₀ ℒ (fun _ => 2) ∅ hfac hgyory
  refine ⟨C₀, C₁, hC₀, hC₁, fun S x₀ x hx_int hunit => ?_⟩
  rw [relativePowerDiscrForm_translation_invariant ω x₀ x] at hunit
  exact hbound S x hx_int hunit (by simp)

/-- **Sub-Exponential Projective `S`-Unit Bound for Relative Discriminant-Ratio / Index Equations**:
Specializing `discriminant_form_projective_sunit_subexponential` to `δ₀ = D_{M/K}(ω) ≠ 0` bounds the
projective height of `(x₁, …, xₘ)` whenever the squared index ratio
`D_{M/K}(1, α, …, α^m) / D_{M/K}(ω)` relative to `ω` is an `S`-unit (even though
`D_{M/K}(1, α, …, α^m)` varies over unbounded `S`-unit multiples of `D_{M/K}(ω)`). For arbitrary
non-`S`-integral `K`-bases `ω`, monogenic `S`-order generators need not satisfy this ratio
condition directly; see `isSUnit_discr_ratio_of_generatesSIntegralOrder` and
`monogenic_sOrder_generator_projective_subexponential` for the machine-checked reduction when `ω`
is an `S`-integral order basis. -/
theorem monogenic_sOrder_index_projective_subexponential
    {K M : Type*} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
    {m : ℕ} (hm : 2 ≤ m) (ω : Module.Basis (Fin (m + 1)) K M) (hω0 : ω 0 = 1) :
    ∃ (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
      ∀ (S : Finset (FinitePlace K)) (x₀ : K) (x : Fin m → K),
        (∀ u : Fin m, IsSIntegral S (x u)) →
        IsSUnit S (relativePowerDiscrForm ω x₀ x / Algebra.discr K ω) →
        let W₀ := max (siegelLogConductor S) 16
        Height.logHeight x / (Module.finrank ℚ K : ℝ) ≤
          C₀ * Real.exp (C₁ * subexpPsi W₀) := by
  have : FiniteDimensional K M := finiteDimensional_of_numberField_tower K M
  exact discriminant_form_projective_sunit_subexponential hm ω hω0
    (Algebra.discr_not_zero_of_basis K ω)

/-- **Sub-Exponential Affine Relative Discriminant-Form Equation Theorem**:
For any extension of algebraic number fields `M / K` of relative degree `m + 1 ≥ 3` (`2 ≤ m`) and
any `K`-basis `ω : Module.Basis (Fin (m + 1)) K M` with `ω 0 = 1`, there exist `C₀, C₁ > 0`
(independent of `S`, `δ`, `x₀`, and `x`) such that every `S`-integral tuple `x : Fin m → K` and
arbitrary shift `x₀ : K` solving `D_{M/K}(1, α, …, α^m) = δ` (`δ ∈ K \ {0}`) satisfies
`max_u h_K(x_u) ≤ C₀ * (1 + h_K(δ)) * exp(C₁ * subexpPsi (max (siegelLogConductor S + 2 * h_K(δ)) 16))`. -/
theorem discriminant_form_affine_subexponential
    {K M : Type*} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
    {m : ℕ} (hm : 2 ≤ m) (ω : Module.Basis (Fin (m + 1)) K M) (hω0 : ω 0 = 1) :
    ∃ (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
      ∀ (S : Finset (FinitePlace K)) {δ : K}, δ ≠ 0 →
        ∀ (x₀ : K) (x : Fin m → K),
          (∀ u : Fin m, IsSIntegral S (x u)) →
          relativePowerDiscrForm ω x₀ x = δ →
          let W_δ := max (siegelLogConductor S + 2 * absoluteLogHeight δ) 16
          ∀ u : Fin m,
            absoluteLogHeight (x u) ≤
              C₀ * (1 + absoluteLogHeight δ) * Real.exp (C₁ * subexpPsi W_δ) := by
  obtain ⟨c₀, ℒ, hfac, hgyory⟩ :=
    relativePowerDiscrForm_div_factored_and_connected hm ω hω0 (one_ne_zero : (1 : K) ≠ 0)
  have hfac1 : IsFactoredMap (NormalClosureSplit K M)
      (fun x => relativePowerDiscrForm ω 0 x) c₀ ℒ (fun _ => 2) := by
    refine ⟨hfac.c₀_ne_zero, hfac.pos_exp, fun x => ?_⟩
    have hm := hfac.map_eval x
    rwa [div_one] at hm
  obtain ⟨C₀, C₁, hC₀, hC₁, hbound⟩ :=
    factored_map_affine_subexponential
      (fun x => relativePowerDiscrForm ω 0 x) c₀ ℒ (fun _ => 2) ∅ hfac1 hgyory
  refine ⟨C₀, C₁, hC₀, hC₁, fun S δ hδ x₀ x hx_int hFx => ?_⟩
  rw [relativePowerDiscrForm_translation_invariant ω x₀ x] at hFx
  exact hbound S hδ x hx_int hFx (by simp)

/-- A `K`-basis `ω : Fin (m + 1) → M` is an `S`-integral order basis if `ω 0 = 1` and all
multiplication structure constants `ω.repr (ω i * ω k) r` are `S`-integral, so that the free
`𝓞_{K, S}`-lattice `Λ_{S, ω} = ⨁_{r=0}^m 𝓞_{K, S} ω_r` forms an `𝓞_{K, S}`-subalgebra (`S`-order)
of `M`. -/
def IsSIntegralOrderBasis
    {K M : Type*} [Field K] [NumberField K] [Field M] [Algebra K M] {m : ℕ}
    (S : Finset (FinitePlace K)) (ω : Module.Basis (Fin (m + 1)) K M) : Prop :=
  ω 0 = 1 ∧ ∀ i k r : Fin (m + 1), IsSIntegral S (ω.repr (ω i * ω k) r)

/-- An element `α ∈ M` is a monogenic `𝓞_{K, S}`-algebra generator of the `S`-order
`Λ_{S, ω} = ⨁_{r=0}^m 𝓞_{K, S} ω_r` (`𝓞_{K, S}[α] = Λ_{S, ω}`) if `α ∈ Λ_{S, ω}` and every basis
element `ω r` is the evaluation at `α` of a polynomial `P ∈ K[X]` with `S`-integral coefficients. -/
def GeneratesSIntegralOrder
    {K M : Type*} [Field K] [NumberField K] [Field M] [Algebra K M] {m : ℕ}
    (S : Finset (FinitePlace K)) (ω : Module.Basis (Fin (m + 1)) K M) (α : M) : Prop :=
  (∀ r : Fin (m + 1), IsSIntegral S (ω.repr α r)) ∧
    ∀ r : Fin (m + 1),
      ∃ P : K[X], (∀ d : ℕ, IsSIntegral S (P.coeff d)) ∧ Polynomial.aeval α P = ω r

private lemma isSIntegral_repr_mul_of_orderBasis
    {K M : Type*} [Field K] [NumberField K] [Field M] [Algebra K M] {m : ℕ}
    {S : Finset (FinitePlace K)} {ω : Module.Basis (Fin (m + 1)) K M}
    (hord : IsSIntegralOrderBasis S ω) {z w : M}
    (hz : ∀ r : Fin (m + 1), IsSIntegral S (ω.repr z r))
    (hw : ∀ r : Fin (m + 1), IsSIntegral S (ω.repr w r)) :
    ∀ r : Fin (m + 1), IsSIntegral S (ω.repr (z * w) r) := by
  intro r
  have hzw :
      z * w =
        ∑ i : Fin (m + 1), ∑ k : Fin (m + 1),
          (ω.repr z i * ω.repr w k) • (ω i * ω k) := by
    conv_lhs => rw [← ω.sum_repr z, ← ω.sum_repr w]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Algebra.smul_def, map_mul]
    ring
  rw [hzw, map_sum, Finsupp.finsetSum_apply]
  refine IsSIntegral.finset_sum _ fun i _ => ?_
  rw [map_sum, Finsupp.finsetSum_apply]
  refine IsSIntegral.finset_sum _ fun k _ => ?_
  simp only [LinearEquiv.map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  exact ((hz i).mul (hw k)).mul (hord.2 i k r)

private lemma isSIntegral_repr_pow_of_orderBasis
    {K M : Type*} [Field K] [NumberField K] [Field M] [Algebra K M] {m : ℕ}
    {S : Finset (FinitePlace K)} {ω : Module.Basis (Fin (m + 1)) K M}
    (hord : IsSIntegralOrderBasis S ω) {α : M}
    (hα : ∀ r : Fin (m + 1), IsSIntegral S (ω.repr α r)) (d : ℕ) :
    ∀ r : Fin (m + 1), IsSIntegral S (ω.repr (α ^ d) r) := by
  induction d with
  | zero =>
    intro r
    rw [pow_zero, ← hord.1, Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs
    · exact IsSIntegral.one S
    · exact IsSIntegral.zero S
  | succ d ih =>
    rw [pow_succ]
    exact isSIntegral_repr_mul_of_orderBasis hord ih hα

private lemma isSIntegral_matrix_det
    {K : Type*} [Field K] [NumberField K] {N : ℕ}
    {S : Finset (FinitePlace K)} {A : Matrix (Fin N) (Fin N) K}
    (hA : ∀ i j : Fin N, IsSIntegral S (A i j)) :
    IsSIntegral S A.det := by
  rw [Matrix.det_apply]
  refine IsSIntegral.finset_sum _ fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  exact (IsSIntegral.intCast S _).mul
    (IsSIntegral.finset_prod _ fun i _ => hA (σ i) i)

private lemma isSIntegral_poly_charpoly_coeff
    {K : Type*} [Field K] [NumberField K] {N : ℕ}
    {S : Finset (FinitePlace K)} {T : Matrix (Fin N) (Fin N) K}
    (hT : ∀ i j : Fin N, IsSIntegral S (T i j)) :
    ∀ d : ℕ, IsSIntegral S (T.charpoly.coeff d) := by
  have hmul : ∀ {P Q : K[X]},
      (∀ d, IsSIntegral S (P.coeff d)) →
      (∀ d, IsSIntegral S (Q.coeff d)) →
      ∀ d, IsSIntegral S ((P * Q).coeff d) := by
    intro P Q hP hQ d
    rw [Polynomial.coeff_mul]
    exact IsSIntegral.finset_sum _ fun p _ => (hP p.1).mul (hQ p.2)
  have hprod : ∀ (s : Finset (Fin N)) (f : Fin N → K[X]),
      (∀ i ∈ s, ∀ d, IsSIntegral S ((f i).coeff d)) →
      ∀ d, IsSIntegral S ((∏ i ∈ s, f i).coeff d) := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty =>
      intro d
      rw [Finset.prod_empty, Polynomial.coeff_one]
      split_ifs
      · exact IsSIntegral.one S
      · exact IsSIntegral.zero S
    | @insert a s ha ih =>
      intro d
      rw [Finset.prod_insert ha]
      exact hmul (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)) d
  have hentry : ∀ i j : Fin N, ∀ d : ℕ, IsSIntegral S ((T.charmatrix i j).coeff d) := by
    intro i j d
    rw [Matrix.charmatrix_apply, Polynomial.coeff_sub, Polynomial.coeff_C]
    have h1 : IsSIntegral S ((Matrix.diagonal (fun _ : Fin N => (Polynomial.X : K[X])) i j).coeff d) := by
      by_cases hij : i = j
      · subst hij
        rw [Matrix.diagonal_apply_eq, Polynomial.coeff_X]
        split_ifs
        · exact IsSIntegral.one S
        · exact IsSIntegral.zero S
      · rw [Matrix.diagonal_apply_ne _ hij, Polynomial.coeff_zero]
        exact IsSIntegral.zero S
    have h2 : IsSIntegral S (if d = 0 then T i j else 0) := by
      split_ifs
      · exact hT i j
      · exact IsSIntegral.zero S
    exact h1.sub h2
  intro d
  rw [Matrix.charpoly, Matrix.det_apply, Polynomial.finsetSum_coeff]
  refine IsSIntegral.finset_sum _ fun σ _ => ?_
  rw [Units.smul_def, Polynomial.coeff_smul, zsmul_eq_mul]
  exact (IsSIntegral.intCast S _).mul
    (hprod _ _ (fun i _ => hentry (σ i) i) d)

private lemma lmul_aeval_apply_one
    {K M : Type*} [Field K] [Field M] [Algebra K M] (α : M) (P : K[X]) :
    (Polynomial.aeval (LinearMap.mulLeft K α) P) (1 : M) = Polynomial.aeval α P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a => simp [Polynomial.aeval_monomial, Algebra.smul_def]

private lemma exists_low_pow_sIntegral_comb_of_orderBasis
    {K M : Type*} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
    {m : ℕ} {S : Finset (FinitePlace K)} {ω : Module.Basis (Fin (m + 1)) K M}
    (hord : IsSIntegralOrderBasis S ω) {α : M}
    (hα : ∀ r : Fin (m + 1), IsSIntegral S (ω.repr α r)) :
    ∀ d : ℕ, ∃ c : Fin (m + 1) → K,
      (∀ j : Fin (m + 1), IsSIntegral S (c j)) ∧
        α ^ d = ∑ j : Fin (m + 1), algebraMap K M (c j) * α ^ (j : ℕ) := by
  have : FiniteDimensional K M := finiteDimensional_of_numberField_tower K M
  let T : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
    LinearMap.toMatrix ω ω (LinearMap.mulLeft K α)
  have hT_int : ∀ r s : Fin (m + 1), IsSIntegral S (T r s) := by
    intro r s
    dsimp only [T]
    rw [LinearMap.toMatrix_apply, LinearMap.mulLeft_apply]
    refine isSIntegral_repr_mul_of_orderBasis hord hα (fun k => ?_) r
    rw [Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs
    · exact IsSIntegral.one S
    · exact IsSIntegral.zero S
  let χ : K[X] := T.charpoly
  have hχ_int : ∀ k : ℕ, IsSIntegral S (χ.coeff k) := isSIntegral_poly_charpoly_coeff hT_int
  have hχ_monic : χ.Monic := Matrix.charpoly_monic T
  have hχ_deg : χ.natDegree = m + 1 := by
    dsimp only [χ]
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hχ_zero : Polynomial.aeval α χ = 0 := by
    dsimp only [χ, T]
    rw [LinearMap.charpoly_toMatrix (LinearMap.mulLeft K α) ω, ← lmul_aeval_apply_one α,
      LinearMap.aeval_self_charpoly]
    rfl
  have hpow_top :
      α ^ (m + 1) = ∑ j : Fin (m + 1), algebraMap K M (- χ.coeff (j : ℕ)) * α ^ (j : ℕ) := by
    have hexp := Polynomial.aeval_eq_sum_range (p := χ) α
    rw [hχ_zero, hχ_deg, Finset.sum_range_succ] at hexp
    have hlead : χ.coeff (m + 1) = 1 := by
      rw [← hχ_deg, Polynomial.coeff_natDegree, hχ_monic.leadingCoeff]
    rw [hlead, one_smul, ← Fin.sum_univ_eq_sum_range] at hexp
    have hsum_eq :
        (∑ j : Fin (m + 1), χ.coeff (j : ℕ) • α ^ (j : ℕ)) =
          ∑ j : Fin (m + 1), algebraMap K M (χ.coeff (j : ℕ)) * α ^ (j : ℕ) :=
      Finset.sum_congr rfl fun j _ => Algebra.smul_def _ _
    rw [hsum_eq] at hexp
    have hneg :
        α ^ (m + 1) = - ∑ j : Fin (m + 1), algebraMap K M (χ.coeff (j : ℕ)) * α ^ (j : ℕ) := by
      linear_combination -hexp
    rw [hneg, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_neg, neg_mul]
  intro d
  induction d with
  | zero =>
    refine ⟨Pi.single 0 1, ?_, ?_⟩
    · intro j
      by_cases hj : j = 0
      · subst hj; simpa using IsSIntegral.one S
      · simpa [Pi.single_eq_of_ne hj] using IsSIntegral.zero S
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h; exact False.elim (h (Finset.mem_univ 0))
  | succ d ih =>
    rcases ih with ⟨c, hc_int, hc_eq⟩
    let c' : Fin (m + 1) → K :=
      Fin.cases (-(c (Fin.last m) * χ.coeff 0))
        (fun u : Fin m => c (Fin.castSucc u) - c (Fin.last m) * χ.coeff (u.succ : ℕ))
    refine ⟨c', ?_, ?_⟩
    · intro j
      refine Fin.cases ?_ ?_ j
      · dsimp only [c']
        simp only [Fin.cases_zero]
        exact ((hc_int (Fin.last m)).mul (hχ_int 0)).neg
      · intro u
        dsimp only [c']
        simp only [Fin.cases_succ]
        exact (hc_int (Fin.castSucc u)).sub ((hc_int (Fin.last m)).mul (hχ_int _))
    · rw [pow_succ, hc_eq, Finset.sum_mul, Fin.sum_univ_castSucc, Fin.val_last]
      have hlast_pow : α ^ m * α = α ^ (m + 1) := by rw [← pow_succ]
      rw [mul_assoc, hlast_pow, hpow_top, Finset.mul_sum, Fin.sum_univ_succ]
      rw [Fin.sum_univ_succ]
      dsimp only [c']
      simp only [Fin.cases_zero, Fin.cases_succ, map_neg, map_sub, map_mul, Fin.val_castSucc,
        Fin.val_succ, Fin.val_zero]
      have h1 :
          (∑ u : Fin m, algebraMap K M (c (Fin.castSucc u)) * α ^ (u : ℕ) * α) =
            ∑ u : Fin m, algebraMap K M (c (Fin.castSucc u)) * α ^ ((u : ℕ) + 1) :=
        Finset.sum_congr rfl fun u _ => by rw [mul_assoc, ← pow_succ]
      rw [h1]
      have h2 :
          (∑ u : Fin m,
              (algebraMap K M (c (Fin.castSucc u)) -
                algebraMap K M (c (Fin.last m)) * algebraMap K M (χ.coeff ((u : ℕ) + 1))) *
                α ^ ((u : ℕ) + 1)) =
            (∑ u : Fin m, algebraMap K M (c (Fin.castSucc u)) * α ^ ((u : ℕ) + 1)) +
              ∑ u : Fin m,
                algebraMap K M (c (Fin.last m)) *
                  (-algebraMap K M (χ.coeff ((u : ℕ) + 1)) * α ^ ((u : ℕ) + 1)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u _ => by ring
      rw [h2]
      ring

/-- **Machine-Checked Discriminant-Ratio Reduction for Monogenic `S`-Order Generators**:
If `ω` is an `S`-integral order basis of `M / K` (`IsSIntegralOrderBasis S ω`) and
`α = basisShiftedElem ω x₀ x` generates the associated `S`-order `Λ_{S, ω} = ⨁_r 𝓞_{K, S} ω_r`
as a monogenic `𝓞_{K, S}`-algebra (`GeneratesSIntegralOrder S ω α`), then the power-discriminant
ratio `D_{M/K}(1, α, …, α^m) / D_{M/K}(ω)` is an `S`-unit. -/
theorem isSUnit_discr_ratio_of_generatesSIntegralOrder
    {K M : Type*} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
    {m : ℕ} {S : Finset (FinitePlace K)} {ω : Module.Basis (Fin (m + 1)) K M}
    (hord : IsSIntegralOrderBasis S ω) {x₀ : K} {x : Fin m → K}
    (hgen : GeneratesSIntegralOrder S ω (basisShiftedElem ω x₀ x)) :
    IsSUnit S (relativePowerDiscrForm ω x₀ x / Algebra.discr K ω) := by
  have : FiniteDimensional K M := finiteDimensional_of_numberField_tower K M
  let α : M := basisShiftedElem ω x₀ x
  choose c_pow hc_pow_int hc_pow_eq using
    exists_low_pow_sIntegral_comb_of_orderBasis hord hgen.1
  choose P_r hP_int hP_eval using hgen.2
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
    Matrix.of fun r j : Fin (m + 1) =>
      ∑ d ∈ Finset.range ((P_r r).natDegree + 1), (P_r r).coeff d * c_pow d j
  have hB_int : ∀ r j : Fin (m + 1), IsSIntegral S (B r j) := by
    intro r j
    dsimp only [B, Matrix.of_apply]
    exact IsSIntegral.finset_sum _ fun d _ => (hP_int r d).mul (hc_pow_int d j)
  have hB_span :
      ∀ r : Fin (m + 1),
        ω r = ∑ j : Fin (m + 1), algebraMap K M (B r j) * α ^ (j : ℕ) := by
    intro r
    rw [← hP_eval r, Polynomial.aeval_eq_sum_range]
    calc
      (∑ d ∈ Finset.range ((P_r r).natDegree + 1), (P_r r).coeff d • α ^ d)
          = ∑ d ∈ Finset.range ((P_r r).natDegree + 1),
              algebraMap K M ((P_r r).coeff d) *
                (∑ j : Fin (m + 1), algebraMap K M (c_pow d j) * α ^ (j : ℕ)) := by
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Algebra.smul_def, ← hc_pow_eq d]
      _ = ∑ d ∈ Finset.range ((P_r r).natDegree + 1),
            ∑ j : Fin (m + 1),
              (algebraMap K M ((P_r r).coeff d * c_pow d j)) * α ^ (j : ℕ) := by
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by rw [map_mul, mul_assoc]
      _ = ∑ j : Fin (m + 1), algebraMap K M (B r j) * α ^ (j : ℕ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            dsimp only [B, Matrix.of_apply]
            rw [map_sum, Finset.sum_mul]
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
    Matrix.of fun j s : Fin (m + 1) => ω.repr (α ^ (j : ℕ)) s
  have hA_int : ∀ j s : Fin (m + 1), IsSIntegral S (A j s) := by
    intro j s
    dsimp only [A, Matrix.of_apply]
    exact isSIntegral_repr_pow_of_orderBasis hord hgen.1 (j : ℕ) s
  have hA_span :
      ∀ j : Fin (m + 1),
        α ^ (j : ℕ) = ∑ s : Fin (m + 1), algebraMap K M (A j s) * ω s := by
    intro j
    conv_lhs => rw [← ω.sum_repr (α ^ (j : ℕ))]
    exact Finset.sum_congr rfl fun s _ => Algebra.smul_def _ _
  have hBA : B * A = 1 := by
    ext r s₀
    have hωr :
        ω r = ∑ s : Fin (m + 1), ((B * A) r s) • ω s := by
      rw [hB_span r]
      calc
        (∑ j : Fin (m + 1), algebraMap K M (B r j) * α ^ (j : ℕ))
            = ∑ j : Fin (m + 1), ∑ s : Fin (m + 1),
                algebraMap K M (B r j * A j s) * ω s := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [hA_span j, Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ => by rw [map_mul, mul_assoc]
        _ = ∑ s : Fin (m + 1), ((B * A) r s) • ω s := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [Algebra.smul_def, Matrix.mul_apply, map_sum, Finset.sum_mul]
    have hrepr := congrArg (fun z => ω.repr z s₀) hωr
    simp only [map_sum, LinearEquiv.map_smul, Finsupp.finsetSum_apply, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hrepr
    rw [Matrix.one_apply]
    exact hrepr.symm
  have hBdet_int : IsSIntegral S B.det := isSIntegral_matrix_det hB_int
  have hAdet_int : IsSIntegral S A.det := isSIntegral_matrix_det hA_int
  have hdet_mul_unit : IsSUnit S (B.det * A.det) := by
    rw [← Matrix.det_mul, hBA, Matrix.det_one]
    exact IsSUnit.one S
  have hAdet_unit : IsSUnit S A.det :=
    (IsSUnit.of_mul_isSUnit hBdet_int hAdet_int hdet_mul_unit).2
  -- Relate relativePowerDiscrForm ω x₀ x to A.det ^ 2 * Algebra.discr K ω over NormalClosureSplit K M
  let L := NormalClosureSplit K M
  have hcard : Fintype.card (M →ₐ[K] L) = m + 1 := by
    rw [card_algHom_normalClosureSplit K M, Module.finrank_eq_card_basis ω, Fintype.card_fin]
  let e_emb : Fin (m + 1) ≃ (M →ₐ[K] L) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard])
  have hdiscr_mul :
      relativePowerDiscrForm ω x₀ x = A.det ^ 2 * Algebra.discr K ω := by
    apply (RingHom.injective (algebraMap K L))
    unfold relativePowerDiscrForm
    change algebraMap K L (Algebra.discr K (fun j : Fin (m + 1) => α ^ (j : ℕ))) =
      algebraMap K L (A.det ^ 2 * Algebra.discr K ω)
    rw [map_mul, map_pow,
      algebraMap_discr_eq_det_sq_normalClosureSplit K M (fun j : Fin (m + 1) => α ^ (j : ℕ)) e_emb,
      algebraMap_discr_eq_det_sq_normalClosureSplit K M ω e_emb]
    have hmat_eq :
        Matrix.of (fun j k : Fin (m + 1) => (e_emb k) (α ^ (j : ℕ))) =
          A.map (algebraMap K L) *
            Matrix.of (fun s k : Fin (m + 1) => (e_emb k) (ω s)) := by
      refine Matrix.ext fun j k => ?_
      simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply]
      rw [hA_span j, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_mul, (e_emb k).commutes (A j s)]
    have hAdet_map : algebraMap K L A.det = (A.map (algebraMap K L)).det := by
      simp [Matrix.det_apply, Units.smul_def]
    rw [hmat_eq, Matrix.det_mul, ← hAdet_map, mul_pow]
  have hdiscr_ω_ne : Algebra.discr K ω ≠ 0 := Algebra.discr_not_zero_of_basis K ω
  rw [hdiscr_mul, mul_div_cancel_right₀ _ hdiscr_ω_ne, sq]
  exact hAdet_unit.mul hAdet_unit

/-- **Sub-Exponential Projective Height Bound for Monogenic `S`-Order Generators**:
For any extension of algebraic number fields `M / K` of relative degree `m + 1 ≥ 3` (`2 ≤ m`) and
any `K`-basis `ω : Module.Basis (Fin (m + 1)) K M` with `ω 0 = 1`, there exist `C₀, C₁ > 0`
(independent of `S`, `x₀`, and `x`) such that for every finite set of places `S` for which `ω` is
an `S`-integral order basis (`IsSIntegralOrderBasis S ω`) and every `α = basisShiftedElem ω x₀ x`
generating the `S`-order `Λ_{S, ω} = ⨁_r 𝓞_{K, S} ω_r` over `𝓞_{K, S}`
(`GeneratesSIntegralOrder S ω α`), the normalized projective height of `x` satisfies
`Height.logHeight x / [K : ℚ] ≤ C₀ * exp(C₁ * subexpPsi (max (siegelLogConductor S) 16))`. -/
theorem monogenic_sOrder_generator_projective_subexponential
    {K M : Type*} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
    {m : ℕ} (hm : 2 ≤ m) (ω : Module.Basis (Fin (m + 1)) K M) (hω0 : ω 0 = 1) :
    ∃ (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
      ∀ (S : Finset (FinitePlace K)) (x₀ : K) (x : Fin m → K),
        IsSIntegralOrderBasis S ω →
        GeneratesSIntegralOrder S ω (basisShiftedElem ω x₀ x) →
        let W₀ := max (siegelLogConductor S) 16
        Height.logHeight x / (Module.finrank ℚ K : ℝ) ≤
          C₀ * Real.exp (C₁ * subexpPsi W₀) := by
  obtain ⟨C₀, C₁, hC₀, hC₁, hbound⟩ :=
    monogenic_sOrder_index_projective_subexponential hm ω hω0
  refine ⟨C₀, C₁, hC₀, hC₁, fun S x₀ x hord hgen => ?_⟩
  have hx_int : ∀ u : Fin m, IsSIntegral S (x u) := by
    intro u
    have hu := hgen.1 u.succ
    have hrepr : ω.repr (basisShiftedElem ω x₀ x) u.succ = x u := by
      unfold basisShiftedElem
      have hrw :
          algebraMap K M x₀ + ∑ v : Fin m, algebraMap K M (x v) * ω v.succ =
            x₀ • ω 0 + ∑ v : Fin m, x v • ω v.succ := by
        rw [hω0, Algebra.smul_def, mul_one]
        congr 1
        exact Finset.sum_congr rfl fun v _ => (Algebra.smul_def _ _).symm
      rw [hrw]
      simp only [map_add, map_sum, LinearEquiv.map_smul, Finsupp.add_apply,
        Finsupp.finsetSum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        Module.Basis.repr_self, Finsupp.single_apply, (Fin.succ_ne_zero u).symm, ↓reduceIte,
        mul_zero, zero_add, Fin.succ_inj, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ]
    rwa [hrepr] at hu
  exact hbound S x₀ x hx_int (isSUnit_discr_ratio_of_generatesSIntegralOrder hord hgen)

end TruthMines.DecomposableFormSubexponential
