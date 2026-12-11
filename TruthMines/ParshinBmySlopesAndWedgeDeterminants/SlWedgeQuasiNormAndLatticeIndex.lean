/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Free-Lattice Exterior-Power `wedgeIndex` Quotient Law, Fixed-Measure $\mathrm{SL}_n(\mathbb{C})$ $L^{2/m}$ `wedgeNorm` Covariance, Complex Hadamard Lower Bounds, and Rational-Frame `detDegree` Invariance

This module proves the free-`𝓞 E`-lattice and fixed-measure-space algebraic/archimedean identities
motivated by `Arithmetic.Parshin.SchemeSetting` (`BogomolovMiyaokaYau.lean`, lines 167–212) in
Levent Alpöge's December 2026 release, strictly scoped to free `𝓞 E`-modules with an explicit
global basis `b : Module.Basis (Fin n) (𝓞 E) M` and a fixed measure space `(Ω, μ σ)` (corresponding
to a fixed transcendental coordinate, without non-free Steinitz projective lattices or
Riemann-surface coordinate changes `t → t'`):

1. **Free-lattice exterior-power `alpogeWedgeIndex` = lattice quotient cardinality over arbitrary
   number fields (`alpogeWedgeIndex_eq_natCard_quotient_det`,
   `alpogeWedgeIndex_ringOfIntegers_eq_lattice_quotient_card`)**:
   For **every** commutative ring `R`, free `R`-module `M` with `n`-element basis `b`, and
   `ξ : Fin n → M`, `alpogeWedgeIndex R ξ = Nat.card (⋀[R]^n M ⧸ R · (ξ_0 ∧ ⋯ ∧ ξ_{n-1}))` equals
   `Nat.card (R ⧸ Ideal.span {b.det ξ})`. Over `𝓞 E` for **any** number field `E` and any free
   `𝓞 E`-module `(M, b)`, whenever `ξ` is `𝓞 E`-linearly independent, scalar restriction to `ℤ`
   (`LinearMap.det_restrictScalars`) and Smith-normal-form quotient cardinality
   (`Submodule.natAbs_det_equiv`) prove `alpogeWedgeIndex (𝓞 E) ξ ≠ 0`,
   `alpogeWedgeIndex (𝓞 E) ξ = Nat.card (M ⧸ Submodule.span (𝓞 E) (Set.range ξ))`, and
   `(alpogeWedgeIndex (𝓞 E) ξ : ℝ) = ∏ σ : E →+* ℂ, ‖σ ((b.det ξ : 𝓞 E) : E)‖`. (Removing the
   global `𝓞 E`-basis hypothesis `b` for non-free projective `𝓞 E`-modules of rank `n` when
   `h_E > 1` is registered as `ProjectiveDedekindWedgeIndexQuotientIdentity` in `Questions.lean`.)
2. **Complex Hadamard determinant inequality & conditional $L^{2/m}$ quasi-norm positivity on a
   fixed measure space (`complex_hadamard_det_sq_le`,
   `bmyAbstractWedgeNorm_ge_of_euclidean_lower_bound`)**:
   Row-normalized positive-semidefinite eigenvalue AM-GM proves `‖A.det‖^2 ≤ ∏_i ∑_j ‖A_{i,j}‖^2`
   for every `A ∈ M_n(ℂ)`, yielding `(δ₀ : ℝ≥0∞)^n ≤ bmyAbstractWedgeNorm μ 1 m s` across **all**
   weights `m ≥ 1` (including the non-convex quasi-norm regime `m ≥ 3`, `2 / m < 1`) whenever `s`
   satisfies an explicit Euclidean lower bound `(bmyAbstractIntegral μ 1 m s c)^{m/2} ≥ δ₀ ‖c‖₂`.
3. **Fixed-measure `a^{nm/2}` scaling, $\mathrm{SL}_n(\mathbb{C})$ determinant covariance, and
   free-lattice rational-frame (`\mathrm{GL}_n(E)`) `detDegree` invariance
   (`bmyAbstractWedgeNorm_scale`, `bmyAbstractWedgeNorm_matrix_transform`,
   `bmyAbstractDetDegree_free_lattice_frames`, `bmyAbstractDetDegree_frame_change`)**:
   Factoring `M ∈ GL_n(ℂ)` as `λ · M₀` with `λ^n = det M` (`IsAlgClosed ℂ`) and `M₀ ∈ SL_n(ℂ)`
   proves `bmyAbstractWedgeNorm μ a m (M · s) = ‖det M‖ₑ · bmyAbstractWedgeNorm μ a m s` for all
   `m ≥ 1` on a fixed measure space `(Ω, μ)`. For **any** two `𝓞 E`-linearly independent tuples
   `ξ, ξ' : Fin n → M` in a free `𝓞 E`-lattice `(M, b)` — with **no** integral transition matrix
   required, as their unique transition matrix `freeLatticeTransitionMatrix E b ξ ξ'` lies in
   `GL_n(E)` (e.g. `(3/2) ∈ GL_1(ℚ)` between `(2)` and `(3)` in `ℤ`) — assuming positive finite
   `bmyAbstractWedgeNorm (μ σ) 1 m (s σ)` on a fixed measure space `(Ω, μ σ)` (fixed coordinate),
   archimedean covariance cancels `alpogeWedgeIndex (𝓞 E)` across all `σ : E →+* ℂ` to yield
   `bmyAbstractDetDegree E μ m 1 ξ' s' = bmyAbstractDetDegree E μ m a ξ s + [E : ℚ] * (n * m / 2 * Real.log a)`.
-/

set_option autoImplicit false

namespace TruthMines.ParshinBmySlopesAndWedgeDeterminants

open scoped BigOperators ENNReal Matrix NNReal NumberField TensorProduct
open MeasureTheory Module NumberField

/-! ## 1. Verbatim `BogomolovMiyaokaYau.wedgeIndex` and lattice-quotient theorem over `𝓞 E` -/

/-- Alpöge's `Arithmetic.Parshin.SchemeSetting.wedgeIndex` (`BogomolovMiyaokaYau.lean` line 184). -/
noncomputable def alpogeWedgeIndex (R : Type*) [CommRing R]
    {M : Type*} [AddCommGroup M] [Module R M] {n : ℕ} (ξ : Fin n → M) : ℕ :=
  Nat.card (⋀[R]^n M ⧸ Submodule.span R {exteriorPower.ιMulti R n ξ})

private theorem strictMono_fin_eq_id {n : ℕ} {f : Fin n → Fin n} (hf : StrictMono f) :
    ∀ j : Fin n, f j = j := by
  have hle : ∀ (k : ℕ) (hk : k < n), k ≤ (f ⟨k, hk⟩ : ℕ) := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have hlt : (⟨k, by omega⟩ : Fin n) < ⟨k + 1, hk⟩ := Fin.mk_lt_mk.mpr (by omega)
        have h2 : (f ⟨k, by omega⟩ : ℕ) < (f ⟨k + 1, hk⟩ : ℕ) := hf hlt
        omega
  have hstep : ∀ (d k : ℕ) (hdk : k + d < n),
      (f ⟨k, by omega⟩ : ℕ) + d ≤ (f ⟨k + d, hdk⟩ : ℕ) := by
    intro d
    induction d with
    | zero => intro _ _; simp
    | succ d ih =>
        intro k hdk
        have h1 := ih k (by omega)
        have hlt : (⟨k + d, by omega⟩ : Fin n) < ⟨k + (d + 1), hdk⟩ :=
          Fin.mk_lt_mk.mpr (by omega)
        have h2 : (f ⟨k + d, by omega⟩ : ℕ) < (f ⟨k + (d + 1), hdk⟩ : ℕ) := hf hlt
        omega
  intro j
  have hj_lt : (j : ℕ) < n := j.2
  have heta : (⟨(j : ℕ), hj_lt⟩ : Fin n) = j := Fin.eta j hj_lt
  have hlow : (j : ℕ) ≤ (f j : ℕ) := by
    have h0 := hle (j : ℕ) hj_lt
    rwa [heta] at h0
  have hup_step : (f j : ℕ) + (n - 1 - (j : ℕ)) ≤
      (f ⟨(j : ℕ) + (n - 1 - (j : ℕ)), by omega⟩ : ℕ) := by
    have h0 := hstep (n - 1 - (j : ℕ)) (j : ℕ) (by omega)
    rwa [heta] at h0
  have hlast_lt : (f ⟨(j : ℕ) + (n - 1 - (j : ℕ)), by omega⟩ : ℕ) < n :=
    (f ⟨(j : ℕ) + (n - 1 - (j : ℕ)), by omega⟩).2
  have hup : (f j : ℕ) ≤ (j : ℕ) := by omega
  exact Fin.ext (le_antisymm hup hlow)

/-- Canonical `R`-linear isomorphism `⋀[R]^n M ≃ₗ[R] R` attached to an `n`-element basis
`b : Module.Basis (Fin n) R M`, sending `exteriorPower.ιMulti R n ξ` to `b.det ξ`. -/
noncomputable def exteriorPowerTopEquiv {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {n : ℕ} (b : Module.Basis (Fin n) R M) :
    (⋀[R]^n M) ≃ₗ[R] R := by
  let s₀ : Set.powersetCard (Fin n) n := ⟨Finset.univ, Finset.card_fin n⟩
  have huniq : ∀ s : Set.powersetCard (Fin n) n, s = s₀ := fun s =>
    Subtype.ext (Finset.eq_univ_of_card s.1
      ((Set.powersetCard.mem_iff.mp s.2).trans (Fintype.card_fin n).symm))
  let B : Module.Basis (Set.powersetCard (Fin n) n) R (⋀[R]^n M) := b.exteriorPower n
  refine B.repr.trans
    { toFun := fun c => c s₀
      invFun := fun r => Finsupp.single s₀ r
      left_inv := fun c => by
        ext s
        rw [huniq s, Finsupp.single_eq_same]
      right_inv := fun r => Finsupp.single_eq_same
      map_add' := fun c₁ c₂ => Finsupp.coe_add c₁ c₂ ▸ rfl
      map_smul' := fun r c => by simp }

theorem exteriorPowerTopEquiv_apply_ιMulti {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {n : ℕ} (b : Module.Basis (Fin n) R M) (ξ : Fin n → M) :
    exteriorPowerTopEquiv b (exteriorPower.ιMulti R n ξ) = b.det ξ := by
  let s₀ : Set.powersetCard (Fin n) n := ⟨Finset.univ, Finset.card_fin n⟩
  change (b.exteriorPower n).repr (exteriorPower.ιMulti R n ξ) s₀ = b.det ξ
  rw [exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti]
  have hid : ∀ j : Fin n, Set.powersetCard.ofFinEmbEquiv.symm s₀ j = j :=
    strictMono_fin_eq_id (Set.powersetCard.ofFinEmbEquiv.symm s₀).strictMono
  have hmat :
      (Matrix.of fun i j : Fin n =>
        b.coord (Set.powersetCard.ofFinEmbEquiv.symm s₀ j) (ξ i)) =
      (b.toMatrix ξ)ᵀ := by
    apply Matrix.ext
    intro i j
    simp [hid j, Module.Basis.toMatrix_apply, Module.Basis.coord_apply]
  rw [hmat, Matrix.det_transpose, ← Module.Basis.det_apply]

/-- For **every** commutative ring `R`, free `R`-module `M` with basis `b : Module.Basis (Fin n) R M`,
and `ξ : Fin n → M`, `alpogeWedgeIndex R ξ = Nat.card (R ⧸ Ideal.span {b.det ξ})`. -/
theorem alpogeWedgeIndex_eq_natCard_quotient_det {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {n : ℕ}
    (b : Module.Basis (Fin n) R M) (ξ : Fin n → M) :
    alpogeWedgeIndex R ξ = Nat.card (R ⧸ Ideal.span ({b.det ξ} : Set R)) := by
  unfold alpogeWedgeIndex
  let e := exteriorPowerTopEquiv b
  have hmap :
      Submodule.map (e : (⋀[R]^n M) →ₗ[R] R)
        (Submodule.span R ({exteriorPower.ιMulti R n ξ} : Set (⋀[R]^n M))) =
      Ideal.span ({b.det ξ} : Set R) := by
    rw [LinearMap.map_span, Set.image_singleton]
    change Submodule.span R ({exteriorPowerTopEquiv b (exteriorPower.ιMulti R n ξ)} : Set R) = _
    rw [exteriorPowerTopEquiv_apply_ιMulti]
  exact Nat.card_congr (Submodule.Quotient.equiv _ _ e hmap).toEquiv

/-- For every `r : 𝓞 E` in a number field `E`, `|(Algebra.norm ℤ r : ℝ)|` equals the product of
complex archimedean norms across all embeddings `σ : E →+* ℂ`. -/
theorem abs_intNorm_eq_prod_complex_embeddings {E : Type*} [Field E] [NumberField E] (r : 𝓞 E) :
    |(Algebra.norm ℤ r : ℝ)| = ∏ σ : E →+* ℂ, ‖σ (r : E)‖ := by
  classical
  have hq : ((Algebra.norm ℤ r : ℚ) : ℝ) = (Algebra.norm ℤ r : ℝ) := by norm_cast
  rw [← hq, Algebra.coe_norm_int]
  let q : ℚ := Algebra.norm ℚ (r : E)
  change |(q : ℝ)| = ∏ σ : E →+* ℂ, ‖σ (r : E)‖
  have hrat_norm : |(q : ℝ)| = ‖algebraMap ℚ ℂ q‖ := by
    have h1 : ‖(q : ℂ)‖ = |(q : ℝ)| := Complex.norm_ratCast q
    exact h1.symm
  rw [hrat_norm]
  dsimp [q]
  rw [Algebra.norm_eq_prod_embeddings ℚ ℂ (r : E), norm_prod]
  let eAlg : (E →ₐ[ℚ] ℂ) ≃ (E →+* ℂ) :=
    { toFun := fun τ => τ.toRingHom
      invFun := fun σ => σ.toRatAlgHom
      left_inv := fun τ => by ext x; rfl
      right_inv := fun σ => by ext x; rfl }
  exact Fintype.prod_equiv eAlg
    (fun τ : E →ₐ[ℚ] ℂ => ‖τ (r : E)‖)
    (fun σ : E →+* ℂ => ‖σ (r : E)‖)
    (fun _ => rfl)

private theorem ringOfIntegers_det_eq_quotient_card_aux
    (E : Type*) [Field E] [NumberField E]
    {M : Type*} [AddCommGroup M] [Module (𝓞 E) M]
    [Module.Free (𝓞 E) M] [Module.Finite (𝓞 E) M] {n : ℕ}
    (b : Module.Basis (Fin n) (𝓞 E) M) {ξ : Fin n → M}
    (hξ : LinearIndependent (𝓞 E) ξ) :
    (Algebra.norm ℤ (b.det ξ)).natAbs =
        Nat.card (M ⧸ Submodule.span (𝓞 E) (Set.range ξ)) ∧
      Nat.card (M ⧸ Submodule.span (𝓞 E) (Set.range ξ)) ≠ 0 := by
  let _ : Module.Free ℤ M := Module.Free.trans (R := ℤ) (S := 𝓞 E) (M := M)
  let _ : Module.Finite ℤ M := Module.Finite.trans (R := ℤ) (A := 𝓞 E) (M := M)
  let N : Submodule (𝓞 E) M := Submodule.span (𝓞 E) (Set.range ξ)
  let bN : Module.Basis (Fin n) (𝓞 E) N := Module.Basis.span hξ
  let e : M ≃ₗ[𝓞 E] N := b.equiv bN (Equiv.refl (Fin n))
  let f : M →ₗ[𝓞 E] M := N.subtype.comp (e : M →ₗ[𝓞 E] N)
  have hf_det : LinearMap.det f = b.det ξ := by
    have hfb : ∀ j : Fin n, f (b j) = ξ j := by
      intro j
      change (e (b j) : M) = ξ j
      dsimp [e, bN]
      rw [Module.Basis.equiv_apply, Equiv.refl_apply, Module.Basis.span_apply]
    have hmat : LinearMap.toMatrix b b f = b.toMatrix ξ := by
      apply Matrix.ext
      intro i j
      rw [LinearMap.toMatrix_apply, hfb j, Module.Basis.toMatrix_apply]
    rw [← LinearMap.det_toMatrix b f, Module.Basis.det_apply, hmat]
  let N_Z : Submodule ℤ M := N.restrictScalars ℤ
  let e_Z : M ≃ₗ[ℤ] N_Z := e.restrictScalars ℤ
  have hfZ_eq :
      N_Z.subtype ∘ₗ AddMonoidHom.toIntLinearMap (e_Z : M →+ N_Z) =
        f.restrictScalars ℤ := by
    ext x; rfl
  have hcard_Z :
      (Algebra.norm ℤ (b.det ξ)).natAbs = Nat.card (M ⧸ N_Z) := by
    have h1 := Submodule.natAbs_det_equiv N_Z e_Z
    rw [hfZ_eq, LinearMap.det_restrictScalars (R := ℤ) (S := 𝓞 E), hf_det] at h1
    exact h1
  let qEquiv : (M ⧸ N_Z) ≃ (M ⧸ N) :=
    { toFun := Quotient.map' id (fun _ _ h => h)
      invFun := Quotient.map' id (fun _ _ h => h)
      left_inv := fun q => by induction q using Quotient.inductionOn'; rfl
      right_inv := fun q => by induction q using Quotient.inductionOn'; rfl }
  have hcard_eq : Nat.card (M ⧸ N_Z) = Nat.card (M ⧸ N) := Nat.card_congr qEquiv
  have hrank : Module.finrank ℤ N_Z = Module.finrank ℤ M := e_Z.symm.finrank_eq
  have hfinQ : Finite (M ⧸ N_Z) := Submodule.finiteQuotientOfFreeOfRankEq N_Z hrank
  have hpos : 0 < Nat.card (M ⧸ N_Z) := @Nat.card_pos (M ⧸ N_Z) inferInstance hfinQ
  exact ⟨hcard_Z.trans hcard_eq, hcard_eq ▸ ne_of_gt hpos⟩

/-- **Free-Lattice Exterior-Power `alpogeWedgeIndex` Quotient Theorem over Arbitrary Number Fields
`E` (cf. `BogomolovMiyaokaYau.lean` lines 184, 206, scoped to free `𝓞 E`-lattices `(M, b)`)**:
for every number field `E`, every free `𝓞 E`-module `M` equipped with an explicit global basis
`b : Module.Basis (Fin n) (𝓞 E) M`, and every `𝓞 E`-linearly independent tuple `ξ : Fin n → M`:
1. `alpogeWedgeIndex (𝓞 E) ξ = (Algebra.norm ℤ (b.det ξ)).natAbs`,
2. `alpogeWedgeIndex (𝓞 E) ξ ≠ 0`,
3. `alpogeWedgeIndex (𝓞 E) ξ = Nat.card (M ⧸ Submodule.span (𝓞 E) (Set.range ξ))`, and
4. `(alpogeWedgeIndex (𝓞 E) ξ : ℝ) = ∏ σ : E →+* ℂ, ‖σ ((b.det ξ : 𝓞 E) : E)‖`. -/
theorem alpogeWedgeIndex_ringOfIntegers_eq_lattice_quotient_card
    (E : Type*) [Field E] [NumberField E]
    {M : Type*} [AddCommGroup M] [Module (𝓞 E) M] {n : ℕ}
    (b : Module.Basis (Fin n) (𝓞 E) M) {ξ : Fin n → M}
    (hξ : LinearIndependent (𝓞 E) ξ) :
    alpogeWedgeIndex (𝓞 E) ξ = (Algebra.norm ℤ (b.det ξ)).natAbs ∧
      alpogeWedgeIndex (𝓞 E) ξ ≠ 0 ∧
      alpogeWedgeIndex (𝓞 E) ξ =
        Nat.card (M ⧸ Submodule.span (𝓞 E) (Set.range ξ)) ∧
      (alpogeWedgeIndex (𝓞 E) ξ : ℝ) =
        ∏ σ : E →+* ℂ, ‖σ ((b.det ξ : 𝓞 E) : E)‖ := by
  have hwedge_norm : alpogeWedgeIndex (𝓞 E) ξ = (Algebra.norm ℤ (b.det ξ)).natAbs := by
    rw [alpogeWedgeIndex_eq_natCard_quotient_det b ξ,
      ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, Ideal.absNorm_span_singleton]
  obtain ⟨hquot, hne⟩ :=
    @ringOfIntegers_det_eq_quotient_card_aux E _ _ M _ _
      (Module.Free.of_basis b) (Module.Finite.of_basis b) n b ξ hξ
  have hprod : (alpogeWedgeIndex (𝓞 E) ξ : ℝ) =
      ∏ σ : E →+* ℂ, ‖σ ((b.det ξ : 𝓞 E) : E)‖ := by
    rw [hwedge_norm, Nat.cast_natAbs, Int.cast_abs,
      abs_intNorm_eq_prod_complex_embeddings (b.det ξ)]
  exact ⟨hwedge_norm, (hwedge_norm.trans hquot) ▸ hne, hwedge_norm.trans hquot, hprod⟩

/-! ## 2. Complex Hadamard determinant inequality and $L^{2/m}$ quasi-norm positivity of `wedgeNorm` -/

private theorem complex_mul_star_re_eq_norm_sq (z : ℂ) :
    (z * star z).re = ‖z‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  change z.re * (star z).re - z.im * (star z).im = z.re * z.re + z.im * z.im
  simp only [Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private theorem complex_re_prod_ofReal {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∏ i ∈ s, (f i : ℂ)).re = ∏ i ∈ s, f i := by
  classical
  have hcast : (∏ i ∈ s, (f i : ℂ)) = ((∏ i ∈ s, f i : ℝ) : ℂ) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, Complex.ofReal_mul]
  rw [hcast, Complex.ofReal_re]

/-- **Complex Hadamard Determinant Inequality**:
for every `n : ℕ` and every `A : Matrix (Fin n) (Fin n) ℂ`,
`‖A.det‖ ^ 2 ≤ ∏ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2`. -/
theorem complex_hadamard_det_sq_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖A.det‖ ^ 2 ≤ ∏ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp
  · by_cases hzero : ∃ i : Fin n, (∑ j : Fin n, ‖A i j‖ ^ 2) = 0
    · obtain ⟨i₀, hi₀⟩ := hzero
      have hrow0 : ∀ j : Fin n, A i₀ j = 0 := by
        intro j
        have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg ‖A i₀ k‖).mp
          hi₀ j (Finset.mem_univ j)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj0)
      rw [Matrix.det_eq_zero_of_row_eq_zero i₀ hrow0, norm_zero, zero_pow (by norm_num)]
      exact Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    · push Not at hzero
      have hsum_pos : ∀ i : Fin n, 0 < ∑ j : Fin n, ‖A i j‖ ^ 2 := fun i =>
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm (hzero i))
      let r : Fin n → ℝ := fun i => Real.sqrt (∑ j : Fin n, ‖A i j‖ ^ 2)
      have hr_pos : ∀ i : Fin n, 0 < r i := fun i => Real.sqrt_pos.mpr (hsum_pos i)
      have hr_sq : ∀ i : Fin n, (r i) ^ 2 = ∑ j : Fin n, ‖A i j‖ ^ 2 :=
        fun i => Real.sq_sqrt (le_of_lt (hsum_pos i))
      let U : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => A i j / (r i : ℂ)
      have hU_apply : ∀ i j : Fin n, U i j = A i j / (r i : ℂ) := fun _ _ => rfl
      have hAU : A = Matrix.diagonal (fun i => (r i : ℂ)) * U := by
        apply Matrix.ext
        intro i j
        rw [Matrix.diagonal_mul, hU_apply,
          mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt (hr_pos i)))]
      have hAdet : ‖A.det‖ ^ 2 =
          (∏ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2) * ‖U.det‖ ^ 2 := by
        calc
          ‖A.det‖ ^ 2
              = ‖(Matrix.diagonal (fun i => (r i : ℂ)) * U).det‖ ^ 2 := by rw [← hAU]
          _ = (∏ i : Fin n, ‖(r i : ℂ)‖) ^ 2 * ‖U.det‖ ^ 2 := by
                rw [Matrix.det_mul, Matrix.det_diagonal, norm_mul, mul_pow, norm_prod]
          _ = (∏ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2) * ‖U.det‖ ^ 2 := by
                have hr_norm : ∀ i : Fin n, ‖(r i : ℂ)‖ = r i := fun i => by
                  rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt (hr_pos i))]
                simp_rw [hr_norm, ← Finset.prod_pow, hr_sq]
      rw [hAdet]
      refine mul_le_of_le_one_right
        (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_
      let P : Matrix (Fin n) (Fin n) ℂ := U * U.conjTranspose
      let hH : P.IsHermitian := Matrix.isHermitian_mul_conjTranspose_self U
      have hPdet_re : (P.det).re = ‖U.det‖ ^ 2 := by
        dsimp [P]
        rw [Matrix.det_mul, Matrix.det_conjTranspose, complex_mul_star_re_eq_norm_sq]
      have hcoe : ∀ x : ℝ, (@RCLike.ofReal ℂ _ x) = Complex.ofReal x := fun _ => rfl
      have hPdet_eig : (P.det).re = ∏ i : Fin n, hH.eigenvalues i := by
        have h1 := congrArg Complex.re hH.det_eq_prod_eigenvalues
        simp_rw [hcoe] at h1
        rwa [complex_re_prod_ofReal] at h1
      have hPtr_eig : (P.trace).re = ∑ i : Fin n, hH.eigenvalues i := by
        have h1 := congrArg Complex.re hH.trace_eq_sum_eigenvalues
        rw [Complex.re_sum] at h1
        simp_rw [hcoe, Complex.ofReal_re] at h1
        exact h1
      have hPtr_re : (P.trace).re = (n : ℝ) := by
        change (∑ i : Fin n, P i i).re = (n : ℝ)
        rw [Complex.re_sum]
        have hdiag : ∀ i : Fin n, (P i i).re = 1 := by
          intro i
          change (∑ j : Fin n, U i j * (U.conjTranspose j i)).re = 1
          rw [Complex.re_sum]
          have hterm : ∀ j : Fin n,
              (U i j * (U.conjTranspose j i)).re = ‖A i j‖ ^ 2 / (r i) ^ 2 := by
            intro j
            change (U i j * star (U i j)).re = _
            rw [complex_mul_star_re_eq_norm_sq, hU_apply, norm_div, Complex.norm_real,
              Real.norm_of_nonneg (le_of_lt (hr_pos i)), div_pow]
          simp_rw [hterm, ← Finset.sum_div, ← hr_sq i,
            div_self (pow_ne_zero 2 (ne_of_gt (hr_pos i)))]
        simp_rw [hdiag, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
      have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn_pos)
      let w : Fin n → ℝ := fun _ => (1 : ℝ) / (n : ℝ)
      have hw : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ w i := fun _ _ => by positivity
      have hw' : ∑ i ∈ (Finset.univ : Finset (Fin n)), w i = 1 := by
        simp [w, hn_ne]
      have hz : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ hH.eigenvalues i :=
        fun i _ => Matrix.eigenvalues_self_mul_conjTranspose_nonneg U i
      have hamgm := Real.geom_mean_le_arith_mean_weighted (s := Finset.univ) w hH.eigenvalues
        hw hw' hz
      have hrhs_one : (∑ i ∈ (Finset.univ : Finset (Fin n)), w i * hH.eigenvalues i) = 1 := by
        dsimp [w]
        rw [← Finset.mul_sum, ← hPtr_eig, hPtr_re, one_div_mul_cancel hn_ne]
      rw [hrhs_one] at hamgm
      have hpow_le : (∏ i : Fin n, (hH.eigenvalues i) ^ ((1 : ℝ) / (n : ℝ))) ^ n ≤ 1 :=
        pow_le_one₀ (Finset.prod_nonneg fun i _ =>
          Real.rpow_nonneg (hz i (Finset.mem_univ i)) _) hamgm
      have hpow_eq :
          (∏ i : Fin n, (hH.eigenvalues i) ^ ((1 : ℝ) / (n : ℝ))) ^ n =
            ∏ i : Fin n, hH.eigenvalues i := by
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hzi := hz i (Finset.mem_univ i)
        rw [← Real.rpow_natCast, ← Real.rpow_mul hzi, one_div_mul_cancel hn_ne, Real.rpow_one]
      rw [← hPdet_re, hPdet_eig, ← hpow_eq]
      exact hpow_le

/-- Row extraction `(Matrix.of.symm γ) k : Fin n → ℂ` (transparent at all elaboration levels). -/
def matrixRow {m n α : Type*} (γ : Matrix m n α) (k : m) : n → α :=
  (Matrix.of.symm γ) k

@[simp]
theorem matrixRow_apply {m n α : Type*} (γ : Matrix m n α) (k : m) (j : n) :
    matrixRow γ k j = γ k j := rfl

/-- Alpöge's parameterized $L^{2/m}$ integral functional (`BogomolovMiyaokaYau.lean` line 167) on
any measure space `(Ω, μ)` (instantiated in `BogomolovMiyaokaYau` on fibered complex values over
`(ℂ, volume)`). -/
noncomputable def bmyAbstractIntegral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (a : ℝ≥0) (m : ℕ) {n : ℕ}
    (s : Fin n → Ω → ℂ) (c : Fin n → ℂ) : ℝ≥0∞ :=
  ∫⁻ x : Ω, ‖∑ j : Fin n, c j * s j x‖ₑ ^ (2 / (m : ℝ)) ∂(a • μ)

/-- Alpöge's $\mathrm{SL}_n(\mathbb{C})$ $L^{2/m}$ determinant functional `wedgeNorm`
(`BogomolovMiyaokaYau.lean` line 171). -/
noncomputable def bmyAbstractWedgeNorm {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (a : ℝ≥0) (m : ℕ) {n : ℕ}
    (s : Fin n → Ω → ℂ) : ℝ≥0∞ :=
  ⨅ (γ : Matrix (Fin n) (Fin n) ℂ) (_ : γ.det = 1),
    ∏ k : Fin n, (bmyAbstractIntegral μ a m s (matrixRow γ k)) ^ ((m : ℝ) / 2)

/-- **Hadamard Positivity Bound for `bmyAbstractWedgeNorm` Across All Pluricanonical Weights `m ≥ 1`
(Including the Non-Convex Quasi-Norm Regime `m ≥ 3`, `2 / m < 1`)**:
whenever `(∫ ‖∑_j c_j s_j‖^{2/m})^{m/2} ≥ δ₀ ‖c‖₂` for all `c ∈ ℂ^n` (`δ₀ ≥ 0`), Complex Hadamard's
determinant inequality forces `(δ₀ : ℝ≥0∞) ^ n ≤ bmyAbstractWedgeNorm μ 1 m s`. -/
theorem bmyAbstractWedgeNorm_ge_of_euclidean_lower_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (m : ℕ) {n : ℕ}
    (s : Fin n → Ω → ℂ) (δ₀ : ℝ≥0)
    (hlow : ∀ c : Fin n → ℂ,
      ENNReal.ofReal ((δ₀ : ℝ) * Real.sqrt (∑ j : Fin n, ‖c j‖ ^ 2)) ≤
        (bmyAbstractIntegral μ 1 m s c) ^ ((m : ℝ) / 2)) :
    (δ₀ : ℝ≥0∞) ^ n ≤ bmyAbstractWedgeNorm μ 1 m s := by
  unfold bmyAbstractWedgeNorm
  refine le_iInf fun γ => le_iInf fun hγ => ?_
  have hprod_le :
      (∏ k : Fin n,
        ENNReal.ofReal ((δ₀ : ℝ) * Real.sqrt (∑ j : Fin n, ‖matrixRow γ k j‖ ^ 2))) ≤
        ∏ k : Fin n, (bmyAbstractIntegral μ 1 m s (matrixRow γ k)) ^ ((m : ℝ) / 2) :=
    Finset.prod_le_prod fun k _ => hlow (matrixRow γ k)
  refine le_trans ?_ hprod_le
  simp only [matrixRow_apply]
  have hofReal_prod :
      (∏ k : Fin n, ENNReal.ofReal ((δ₀ : ℝ) * Real.sqrt (∑ j : Fin n, ‖γ k j‖ ^ 2))) =
        ENNReal.ofReal ((δ₀ : ℝ) ^ n * ∏ k : Fin n, Real.sqrt (∑ j : Fin n, ‖γ k j‖ ^ 2)) := by
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity),
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  have hhad := complex_hadamard_det_sq_le γ
  rw [hγ, norm_one, one_pow] at hhad
  have hsqrt_sq :
      (∏ k : Fin n, Real.sqrt (∑ j : Fin n, ‖γ k j‖ ^ 2)) ^ 2 =
        ∏ k : Fin n, ∑ j : Fin n, ‖γ k j‖ ^ 2 := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun k _ =>
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hsqrt_ge_one : 1 ≤ ∏ k : Fin n, Real.sqrt (∑ j : Fin n, ‖γ k j‖ ^ 2) := by
    have hnn : 0 ≤ ∏ k : Fin n, Real.sqrt (∑ j : Fin n, ‖γ k j‖ ^ 2) :=
      Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
    nlinarith
  have hδ_pow : ((δ₀ : ℝ≥0∞) ^ n) = ENNReal.ofReal ((δ₀ : ℝ) ^ n) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_pow δ₀.2 n).symm
  rw [hδ_pow, hofReal_prod]
  exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right (pow_nonneg δ₀.2 n) hsqrt_ge_one)

/-! ## 3. Exact `a^{nm/2}` measure-scaling law, $\mathrm{SL}_n(\mathbb{C})$ determinant covariance, and `detDegree` frame invariance -/

private theorem ennreal_mul_biInf {α : Sort*} {p : α → Prop} {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hctop : c ≠ ⊤) (f : ∀ a, p a → ℝ≥0∞) :
    c * (⨅ a, ⨅ (h : p a), f a h) = ⨅ a, ⨅ (h : p a), c * f a h := by
  rw [ENNReal.mul_iInf' (fun htop _ => False.elim (hctop htop)) (fun h0 => False.elim (hc0 h0))]
  refine iInf_congr fun a => ?_
  exact ENNReal.mul_iInf' (fun htop _ => False.elim (hctop htop)) (fun h0 => False.elim (hc0 h0))

theorem bmyAbstractIntegral_scale {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (a : ℝ≥0) (m : ℕ) {n : ℕ}
    (s : Fin n → Ω → ℂ) (c : Fin n → ℂ) :
    bmyAbstractIntegral μ a m s c = (a : ℝ≥0∞) * bmyAbstractIntegral μ 1 m s c := by
  unfold bmyAbstractIntegral
  rw [lintegral_smul_measure, one_smul]
  rfl

/-- **Exact `a^{n m / 2}` Measure-Scaling Law for `bmyAbstractWedgeNorm`**:
for every `a : ℝ≥0` with `0 < a`,
`bmyAbstractWedgeNorm μ a m s = a^(n * m / 2) * bmyAbstractWedgeNorm μ 1 m s`. -/
theorem bmyAbstractWedgeNorm_scale {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {a : ℝ≥0} (ha : 0 < a) (m : ℕ) {n : ℕ}
    (s : Fin n → Ω → ℂ) :
    bmyAbstractWedgeNorm μ a m s =
      ((a : ℝ≥0∞) ^ (((n : ℝ) * (m : ℝ)) / 2)) * bmyAbstractWedgeNorm μ 1 m s := by
  have hc_ne0 : ((a : ℝ≥0∞) ^ (((n : ℝ) * (m : ℝ)) / 2)) ≠ 0 := by
    refine ne_of_gt (ENNReal.rpow_pos ?_ ENNReal.coe_ne_top)
    exact_mod_cast ha
  have hc_netop : ((a : ℝ≥0∞) ^ (((n : ℝ) * (m : ℝ)) / 2)) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.coe_ne_top
  unfold bmyAbstractWedgeNorm
  rw [ennreal_mul_biInf hc_ne0 hc_netop]
  refine iInf_congr fun γ => iInf_congr fun _ => ?_
  have hrow : ∀ k : Fin n,
      (bmyAbstractIntegral μ a m s (matrixRow γ k)) ^ ((m : ℝ) / 2) =
        ((a : ℝ≥0∞) ^ ((m : ℝ) / 2)) *
          (bmyAbstractIntegral μ 1 m s (matrixRow γ k)) ^ ((m : ℝ) / 2) := by
    intro k
    rw [bmyAbstractIntegral_scale, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  simp_rw [hrow]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
    ← ENNReal.rpow_natCast ((a : ℝ≥0∞) ^ ((m : ℝ) / 2)) n, ← ENNReal.rpow_mul]
  congr 2
  ring

/-- Matrix transformation of a section frame `(M · s)_i(x) = ∑_j M_{i,j} s_j(x)`. -/
def matrixTransformSections {Ω : Type*} {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (s : Fin n → Ω → ℂ) : Fin n → Ω → ℂ :=
  fun i x => ∑ j : Fin n, M i j * s j x

private theorem bmyAbstractIntegral_smul_vec {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (a : ℝ≥0) {m : ℕ} (_hm : 1 ≤ m) {n : ℕ}
    (s : Fin n → Ω → ℂ) (lam : ℂ) (v : Fin n → ℂ) :
    bmyAbstractIntegral μ a m s (lam • v) =
      (‖lam‖ₑ ^ (2 / (m : ℝ))) * bmyAbstractIntegral μ a m s v := by
  have hm_nn : (0 : ℝ) ≤ 2 / (m : ℝ) := by positivity
  have hr_top : (‖lam‖ₑ ^ (2 / (m : ℝ))) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hm_nn enorm_ne_top
  unfold bmyAbstractIntegral
  have hpt : ∀ x : Ω,
      ‖∑ j : Fin n, (lam • v) j * s j x‖ₑ ^ (2 / (m : ℝ)) =
        (‖lam‖ₑ ^ (2 / (m : ℝ))) * (‖∑ j : Fin n, v j * s j x‖ₑ ^ (2 / (m : ℝ))) := by
    intro x
    have hsum : (∑ j : Fin n, (lam • v) j * s j x) = lam * ∑ j : Fin n, v j * s j x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Pi.smul_apply, mul_assoc]
    rw [hsum, enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hm_nn]
  simp_rw [hpt]
  exact lintegral_const_mul' _ _ hr_top

/-- **$\mathrm{SL}_n(\mathbb{C})$ Determinant Covariance Law of `bmyAbstractWedgeNorm` Across All
Pluricanonical Weights `m ≥ 1`**:
for every `n ≥ 1`, `m ≥ 1`, measure `μ`, scaling `a : ℝ≥0`, and `M ∈ GL_n(ℂ)` (`M.det ≠ 0`),
`bmyAbstractWedgeNorm μ a m (matrixTransformSections M s) = ‖M.det‖ₑ * bmyAbstractWedgeNorm μ a m s`. -/
theorem bmyAbstractWedgeNorm_matrix_transform {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (a : ℝ≥0) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.det ≠ 0)
    (s : Fin n → Ω → ℂ) :
    bmyAbstractWedgeNorm μ a m (matrixTransformSections M s) =
      ‖M.det‖ₑ * bmyAbstractWedgeNorm μ a m s := by
  obtain ⟨lam, hlam⟩ := IsAlgClosed.exists_pow_nat_eq M.det (by omega : 0 < n)
  have hlam_ne : lam ≠ 0 := fun h0 => hM (by rw [← hlam, h0, zero_pow (by omega)])
  have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
  let Φ : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ :=
    fun γ => lam⁻¹ • (γ * M)
  let Ψ : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ :=
    fun γ' => lam • (γ' * M⁻¹)
  have hΨΦ : ∀ γ, Ψ (Φ γ) = γ := by
    intro γ
    dsimp [Φ, Ψ]
    rw [Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hlam_ne, one_smul,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv M hM_unit, Matrix.mul_one]
  have hΦΨ : ∀ γ', Φ (Ψ γ') = γ' := by
    intro γ'
    dsimp [Φ, Ψ]
    rw [Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hlam_ne, one_smul,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul M hM_unit, Matrix.mul_one]
  have hΦ_det : ∀ {γ}, γ.det = 1 → (Φ γ).det = 1 := by
    intro γ hγ
    dsimp [Φ]
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, hγ, one_mul,
      inv_pow, hlam, inv_mul_cancel₀ hM]
  have hΨ_det : ∀ {γ'}, γ'.det = 1 → (Ψ γ').det = 1 := by
    intro γ' hγ'
    have h1 : (Φ (Ψ γ')).det = 1 := by rw [hΦΨ]; exact hγ'
    dsimp [Φ] at h1
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, inv_pow, hlam] at h1
    calc
      (Ψ γ').det = (M.det)⁻¹ * ((Ψ γ').det * M.det) := by
        rw [mul_comm ((Ψ γ').det) M.det, inv_mul_cancel_left₀ hM]
      _ = 1 := h1
  have htrans_int : ∀ (γ : Matrix (Fin n) (Fin n) ℂ) (k : Fin n),
      bmyAbstractIntegral μ a m (matrixTransformSections M s) (matrixRow γ k) =
        bmyAbstractIntegral μ a m s (matrixRow (γ * M) k) := by
    intro γ k
    unfold bmyAbstractIntegral matrixTransformSections
    have hsum_eq : ∀ x : Ω,
        (∑ i : Fin n, matrixRow γ k i * ∑ j : Fin n, M i j * s j x) =
          ∑ j : Fin n, matrixRow (γ * M) k j * s j x := by
      intro x
      simp only [matrixRow_apply]
      simp_rw [Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_apply, Finset.sum_mul]
    simp_rw [hsum_eq]
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hprod_rel : ∀ γ : Matrix (Fin n) (Fin n) ℂ,
      (∏ k : Fin n,
        (bmyAbstractIntegral μ a m (matrixTransformSections M s) (matrixRow γ k)) ^
          ((m : ℝ) / 2)) =
      ‖M.det‖ₑ *
        (∏ k : Fin n, (bmyAbstractIntegral μ a m s (matrixRow (Φ γ) k)) ^ ((m : ℝ) / 2)) := by
    intro γ
    have hmat_Φ : γ * M = lam • Φ γ := by
      dsimp [Φ]
      rw [smul_smul, mul_inv_cancel₀ hlam_ne, one_smul]
    have hγM : ∀ k : Fin n, matrixRow (γ * M) k = lam • matrixRow (Φ γ) k := by
      intro k
      rw [hmat_Φ]
      rfl
    have hrow : ∀ k : Fin n,
        (bmyAbstractIntegral μ a m (matrixTransformSections M s) (matrixRow γ k)) ^
            ((m : ℝ) / 2) =
          ‖lam‖ₑ * (bmyAbstractIntegral μ a m s (matrixRow (Φ γ) k)) ^ ((m : ℝ) / 2) := by
      intro k
      rw [htrans_int, hγM, bmyAbstractIntegral_smul_vec μ a hm s lam (matrixRow (Φ γ) k),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul]
      have hexp : (2 / (m : ℝ)) * ((m : ℝ) / 2) = 1 := by field_simp [hm_ne]
      rw [hexp, ENNReal.rpow_one]
    simp_rw [hrow]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← enorm_pow, hlam]
  have hdet_ne0 : ‖M.det‖ₑ ≠ 0 := enorm_ne_zero.mpr hM
  have hdet_netop : ‖M.det‖ₑ ≠ ⊤ := enorm_ne_top
  unfold bmyAbstractWedgeNorm
  rw [ennreal_mul_biInf hdet_ne0 hdet_netop]
  apply le_antisymm
  · refine le_iInf fun γ' => le_iInf fun hγ' => ?_
    have h1 := iInf_le (fun γ : Matrix (Fin n) (Fin n) ℂ =>
      ⨅ (_ : γ.det = 1),
        ∏ k : Fin n,
          (bmyAbstractIntegral μ a m (matrixTransformSections M s) (matrixRow γ k)) ^
            ((m : ℝ) / 2))
      (Ψ γ')
    have h2 := le_trans h1 (iInf_le _ (hΨ_det hγ'))
    rwa [hprod_rel (Ψ γ'), hΦΨ γ'] at h2
  · refine le_iInf fun γ => le_iInf fun hγ => ?_
    rw [hprod_rel γ]
    have h1 := iInf_le (fun γ' : Matrix (Fin n) (Fin n) ℂ =>
      ⨅ (_ : γ'.det = 1),
        ‖M.det‖ₑ *
          ∏ k : Fin n, (bmyAbstractIntegral μ a m s (matrixRow γ' k)) ^ ((m : ℝ) / 2))
      (Φ γ)
    exact le_trans h1 (iInf_le _ (hΦ_det hγ))

/-- Abstract Arakelov determinant degree on a fixed family of measure spaces `(Ω, μ σ)` over a
number field `E` (modeling `BogomolovMiyaokaYau.detDegree` at a fixed coordinate, line 188). -/
noncomputable def bmyAbstractDetDegree (E : Type*) [Field E] [NumberField E]
    {M Ω : Type*} [AddCommGroup M] [Module (𝓞 E) M] [MeasurableSpace Ω]
    (μ : (E →+* ℂ) → Measure Ω) (m : ℕ) {n : ℕ}
    (a : ℝ≥0) (ξ : Fin n → M) (s : (E →+* ℂ) → Fin n → Ω → ℂ) : ℝ :=
  Real.log (alpogeWedgeIndex (𝓞 E) ξ) -
    ∑ σ : E →+* ℂ, Real.log (bmyAbstractWedgeNorm (μ σ) a m (s σ)).toReal

/-- Fraction-field coordinate matrix `(algebraMap (𝓞 E) E).mapMatrix (b.toMatrix ξ) ∈ M_n(E)` of a
tuple `ξ : Fin n → M` in a free `𝓞 E`-lattice `(M, b)`. -/
noncomputable def freeLatticeCoordMatrix (E : Type*) [Field E] [NumberField E]
    {M : Type*} [AddCommGroup M] [Module (𝓞 E) M] {n : ℕ}
    (b : Module.Basis (Fin n) (𝓞 E) M) (ξ : Fin n → M) :
    Matrix (Fin n) (Fin n) E :=
  (algebraMap (𝓞 E) E).mapMatrix (b.toMatrix ξ)

/-- Unique rational change-of-frame matrix
`((freeLatticeCoordMatrix E b ξ)⁻¹ * freeLatticeCoordMatrix E b ξ')ᵀ ∈ M_n(E)` expressing any tuple
`ξ' : Fin n → M` in terms of an `𝓞 E`-linearly independent tuple `ξ : Fin n → M` over the fraction
field `E` (for example `((3 / 2)) ∈ GL_1(ℚ)` between `(2)` and `(3)` in `ℤ`, where no integral
change matrix exists). -/
noncomputable def freeLatticeTransitionMatrix (E : Type*) [Field E] [NumberField E]
    {M : Type*} [AddCommGroup M] [Module (𝓞 E) M] {n : ℕ}
    (b : Module.Basis (Fin n) (𝓞 E) M) (ξ ξ' : Fin n → M) :
    Matrix (Fin n) (Fin n) E :=
  ((freeLatticeCoordMatrix E b ξ)⁻¹ * freeLatticeCoordMatrix E b ξ')ᵀ

private theorem freeLatticeCoordMatrix_det_eq (E : Type*) [Field E] [NumberField E]
    {M : Type*} [AddCommGroup M] [Module (𝓞 E) M] {n : ℕ}
    (b : Module.Basis (Fin n) (𝓞 E) M) (ξ : Fin n → M) :
    (freeLatticeCoordMatrix E b ξ).det = ((b.det ξ : 𝓞 E) : E) := by
  unfold freeLatticeCoordMatrix
  rw [← RingHom.map_det, Module.Basis.det_apply]

private theorem freeLatticeCoordMatrix_det_ne_zero (E : Type*) [Field E] [NumberField E]
    {M : Type*} [AddCommGroup M] [Module (𝓞 E) M] {n : ℕ}
    (b : Module.Basis (Fin n) (𝓞 E) M) {ξ : Fin n → M}
    (hξ : LinearIndependent (𝓞 E) ξ) :
    (freeLatticeCoordMatrix E b ξ).det ≠ 0 := by
  rw [freeLatticeCoordMatrix_det_eq]
  obtain ⟨_, hidx_ne0, _, hidx_prod⟩ :=
    alpogeWedgeIndex_ringOfIntegers_eq_lattice_quotient_card E b hξ
  have hcard_pos : 0 < (Finset.univ : Finset (E →+* ℂ)).card := by
    rw [Finset.card_univ, NumberField.Embeddings.card E ℂ]
    exact Module.finrank_pos
  obtain ⟨σ₀, hσ₀⟩ := Finset.card_pos.mp hcard_pos
  intro h0
  have hprod0 : (∏ σ : E →+* ℂ, ‖σ ((b.det ξ : 𝓞 E) : E)‖) = 0 :=
    Finset.prod_eq_zero hσ₀ (by rw [h0, map_zero, norm_zero])
  rw [hprod0] at hidx_prod
  exact hidx_ne0 (by exact_mod_cast hidx_prod)

/-- Every `𝓞 E`-linearly independent tuple `ξ : Fin n → M` in a free `𝓞 E`-lattice `(M, b)` spans
`M` over the fraction field `E`: `freeLatticeTransitionMatrix E b ξ ξ'` expresses every
`E`-coordinate of `ξ'` as an `E`-linear combination of the `E`-coordinates of `ξ`, with
`((b.det ξ' : 𝓞 E) : E) = (freeLatticeTransitionMatrix E b ξ ξ').det * ((b.det ξ : 𝓞 E) : E)`. -/
theorem freeLatticeTransitionMatrix_coord_and_det
    (E : Type*) [Field E] [NumberField E]
    {M : Type*} [AddCommGroup M] [Module (𝓞 E) M] {n : ℕ}
    (b : Module.Basis (Fin n) (𝓞 E) M) {ξ : Fin n → M}
    (hξ : LinearIndependent (𝓞 E) ξ) (ξ' : Fin n → M) :
    freeLatticeCoordMatrix E b ξ' =
        freeLatticeCoordMatrix E b ξ * (freeLatticeTransitionMatrix E b ξ ξ')ᵀ ∧
      (∀ i k : Fin n,
        (((b.repr (ξ' i)) k : 𝓞 E) : E) =
          ∑ j : Fin n,
            freeLatticeTransitionMatrix E b ξ ξ' i j * (((b.repr (ξ j)) k : 𝓞 E) : E)) ∧
      ((b.det ξ' : 𝓞 E) : E) =
        (freeLatticeTransitionMatrix E b ξ ξ').det * ((b.det ξ : 𝓞 E) : E) := by
  have hunit : IsUnit (freeLatticeCoordMatrix E b ξ).det :=
    isUnit_iff_ne_zero.mpr (freeLatticeCoordMatrix_det_ne_zero E b hξ)
  have hmat :
      freeLatticeCoordMatrix E b ξ' =
        freeLatticeCoordMatrix E b ξ * (freeLatticeTransitionMatrix E b ξ ξ')ᵀ := by
    unfold freeLatticeTransitionMatrix
    rw [Matrix.transpose_transpose, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hunit, Matrix.one_mul]
  refine ⟨hmat, ?_, ?_⟩
  · intro i k
    have hentry := congrArg (fun X : Matrix (Fin n) (Fin n) E => X k i) hmat
    change (((b.repr (ξ' i)) k : 𝓞 E) : E) =
      (freeLatticeCoordMatrix E b ξ * (freeLatticeTransitionMatrix E b ξ ξ')ᵀ) k i at hentry
    rw [hentry, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (((b.repr (ξ j)) k : 𝓞 E) : E) * freeLatticeTransitionMatrix E b ξ ξ' i j = _
    ring
  · have hdet := congrArg Matrix.det hmat
    rw [Matrix.det_mul, Matrix.det_transpose,
      freeLatticeCoordMatrix_det_eq, freeLatticeCoordMatrix_det_eq, mul_comm] at hdet
    exact hdet

/-- **Free-Lattice Rational-Frame (`\mathrm{GL}_n(E)`) & Fixed-Measure Scaling Invariance of
`bmyAbstractDetDegree` over Arbitrary Number Fields `E` (cf. `BogomolovMiyaokaYau.lean` line 211,
scoped to free `𝓞 E`-lattices and a fixed measure space / fixed coordinate)**:
for every number field `E`, free `𝓞 E`-module `M` equipped with a global basis
`b : Module.Basis (Fin n) (𝓞 E) M` (`n ≥ 1`), weight `m ≥ 1`, measure scaling `0 < a`, **arbitrary**
`𝓞 E`-linearly independent tuples `ξ, ξ' : Fin n → M` (requiring **no** integral transition matrix,
since `A := freeLatticeTransitionMatrix E b ξ ξ' ∈ GL_n(E)` relates them over `E`), and section
family `s` with positive finite `bmyAbstractWedgeNorm (μ σ) 1 m (s σ)` on a fixed family of measure
spaces `(Ω, μ σ)` (fixed coordinate):
`bmyAbstractDetDegree E μ m 1 ξ' s' = bmyAbstractDetDegree E μ m a ξ s + [E : ℚ] * (n * m / 2 * Real.log a)`
where `s' σ = matrixTransformSections (A.map σ) (s σ)`. -/
theorem bmyAbstractDetDegree_free_lattice_frames
    (E : Type*) [Field E] [NumberField E]
    {M Ω : Type*} [AddCommGroup M] [Module (𝓞 E) M] [MeasurableSpace Ω]
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (b : Module.Basis (Fin n) (𝓞 E) M)
    (μ : (E →+* ℂ) → Measure Ω) {a : ℝ≥0} (ha : 0 < a)
    {ξ ξ' : Fin n → M} (hξ : LinearIndependent (𝓞 E) ξ) (hξ' : LinearIndependent (𝓞 E) ξ')
    (s : (E →+* ℂ) → Fin n → Ω → ℂ)
    (hw_ne0 : ∀ σ : E →+* ℂ, bmyAbstractWedgeNorm (μ σ) 1 m (s σ) ≠ 0)
    (hw_netop : ∀ σ : E →+* ℂ, bmyAbstractWedgeNorm (μ σ) 1 m (s σ) ≠ ⊤) :
    let s' : (E →+* ℂ) → Fin n → Ω → ℂ := fun σ =>
      matrixTransformSections ((freeLatticeTransitionMatrix E b ξ ξ').map σ) (s σ)
    bmyAbstractDetDegree E μ m 1 ξ' s' =
      bmyAbstractDetDegree E μ m a ξ s +
        (Module.finrank ℚ E : ℝ) * (((n : ℝ) * (m : ℝ)) / 2 * Real.log (a : ℝ)) := by
  intro s'
  let A : Matrix (Fin n) (Fin n) E := freeLatticeTransitionMatrix E b ξ ξ'
  obtain ⟨_, hidx_ne0, _, hidx_prod⟩ :=
    alpogeWedgeIndex_ringOfIntegers_eq_lattice_quotient_card E b hξ
  obtain ⟨_, hidx'_ne0, _, hidx'_prod⟩ :=
    alpogeWedgeIndex_ringOfIntegers_eq_lattice_quotient_card E b hξ'
  obtain ⟨_, _, hdet_rel⟩ := freeLatticeTransitionMatrix_coord_and_det E b hξ ξ'
  change ((b.det ξ' : 𝓞 E) : E) = A.det * ((b.det ξ : 𝓞 E) : E) at hdet_rel
  have hAdet_ne0 : A.det ≠ 0 := by
    have hdet'_ne0 : ((b.det ξ' : 𝓞 E) : E) ≠ 0 := by
      rw [← freeLatticeCoordMatrix_det_eq E b ξ']
      exact freeLatticeCoordMatrix_det_ne_zero E b hξ'
    intro h0
    rw [h0, zero_mul] at hdet_rel
    exact hdet'_ne0 hdet_rel
  have hprod_pos : 0 < ∏ σ : E →+* ℂ, ‖σ ((b.det ξ : 𝓞 E) : E)‖ := by
    rw [← hidx_prod]; exact_mod_cast Nat.pos_of_ne_zero hidx_ne0
  have hAdet_norm_pos : ∀ σ : E →+* ℂ, 0 < ‖σ A.det‖ := fun σ =>
    norm_pos_iff.mpr ((map_ne_zero_iff σ σ.injective).mpr hAdet_ne0)
  have hlog_index_diff :
      Real.log (alpogeWedgeIndex (𝓞 E) ξ') - Real.log (alpogeWedgeIndex (𝓞 E) ξ) =
        ∑ σ : E →+* ℂ, Real.log ‖σ A.det‖ := by
    have hprod_split :
        (∏ σ : E →+* ℂ, ‖σ ((b.det ξ' : 𝓞 E) : E)‖) =
          (∏ σ : E →+* ℂ, ‖σ A.det‖) *
            (∏ σ : E →+* ℂ, ‖σ ((b.det ξ : 𝓞 E) : E)‖) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun σ _ => ?_
      rw [hdet_rel, map_mul, norm_mul]
    have hAdet_prod_pos : 0 < ∏ σ : E →+* ℂ, ‖σ A.det‖ :=
      Finset.prod_pos fun σ _ => hAdet_norm_pos σ
    rw [hidx'_prod, hidx_prod, hprod_split,
      Real.log_mul (ne_of_gt hAdet_prod_pos) (ne_of_gt hprod_pos),
      add_sub_cancel_right,
      Real.log_prod (fun σ _ => ne_of_gt (hAdet_norm_pos σ))]
  have hw_pos : ∀ σ : E →+* ℂ, 0 < (bmyAbstractWedgeNorm (μ σ) 1 m (s σ)).toReal :=
    fun σ => ENNReal.toReal_pos (hw_ne0 σ) (hw_netop σ)
  have harch_s' : ∀ σ : E →+* ℂ,
      Real.log (bmyAbstractWedgeNorm (μ σ) 1 m (s' σ)).toReal =
        Real.log ‖σ A.det‖ +
          Real.log (bmyAbstractWedgeNorm (μ σ) 1 m (s σ)).toReal := by
    intro σ
    have hmap_eq : A.map σ = σ.mapMatrix A := by
      apply Matrix.ext; intro i j; rfl
    have hdet_σ : (A.map σ).det = σ A.det := by
      rw [hmap_eq, ← RingHom.map_det]
    have hdet_σ_ne : (A.map σ).det ≠ 0 := by
      rw [hdet_σ]; exact norm_ne_zero_iff.mp (ne_of_gt (hAdet_norm_pos σ))
    have henorm_toReal : (‖σ A.det‖ₑ).toReal = ‖σ A.det‖ := by
      change ((‖σ A.det‖₊ : ℝ≥0∞)).toReal = _
      rw [ENNReal.coe_toReal, coe_nnnorm]
    change Real.log (bmyAbstractWedgeNorm (μ σ) 1 m
      (matrixTransformSections (A.map σ) (s σ))).toReal = _
    rw [bmyAbstractWedgeNorm_matrix_transform (μ σ) 1 hm hn hdet_σ_ne (s σ), hdet_σ,
      ENNReal.toReal_mul, henorm_toReal,
      Real.log_mul (ne_of_gt (hAdet_norm_pos σ)) (ne_of_gt (hw_pos σ))]
  have ha_pos_real : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hscale_pos : 0 < ((a : ℝ) ^ (((n : ℝ) * (m : ℝ)) / 2)) :=
    Real.rpow_pos_of_pos ha_pos_real _
  have harch_a : ∀ σ : E →+* ℂ,
      Real.log (bmyAbstractWedgeNorm (μ σ) a m (s σ)).toReal =
        (((n : ℝ) * (m : ℝ)) / 2 * Real.log (a : ℝ)) +
          Real.log (bmyAbstractWedgeNorm (μ σ) 1 m (s σ)).toReal := by
    intro σ
    rw [bmyAbstractWedgeNorm_scale (μ σ) ha m (s σ), ENNReal.toReal_mul,
      ← ENNReal.toReal_rpow, ENNReal.coe_toReal,
      Real.log_mul (ne_of_gt hscale_pos) (ne_of_gt (hw_pos σ)),
      Real.log_rpow ha_pos_real]
  have hcard_emb : (Finset.univ : Finset (E →+* ℂ)).card = Module.finrank ℚ E := by
    rw [Finset.card_univ, NumberField.Embeddings.card E ℂ]
  unfold bmyAbstractDetDegree
  simp_rw [harch_s', harch_a, Finset.sum_add_distrib, Finset.sum_const, hcard_emb, nsmul_eq_mul]
  linarith

/-- Specialization of `bmyAbstractDetDegree_free_lattice_frames` when `ξ'` happens to be an
`𝓞 E`-integral linear transformation `ξ'_i = ∑_j A_{i,j} • ξ_j` (`A : Matrix (Fin n) (Fin n) (𝓞 E)`)
of `ξ` on a free `𝓞 E`-lattice `(M, b)` and fixed measure space `(Ω, μ σ)`. -/
theorem bmyAbstractDetDegree_frame_change
    (E : Type*) [Field E] [NumberField E]
    {M Ω : Type*} [AddCommGroup M] [Module (𝓞 E) M] [MeasurableSpace Ω]
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (b : Module.Basis (Fin n) (𝓞 E) M)
    (μ : (E →+* ℂ) → Measure Ω) {a : ℝ≥0} (ha : 0 < a)
    {ξ ξ' : Fin n → M} (hξ : LinearIndependent (𝓞 E) ξ) (hξ' : LinearIndependent (𝓞 E) ξ')
    (A : Matrix (Fin n) (Fin n) (𝓞 E))
    (hA_rel : ∀ i : Fin n, ξ' i = ∑ j : Fin n, A i j • ξ j)
    (s : (E →+* ℂ) → Fin n → Ω → ℂ)
    (hw_ne0 : ∀ σ : E →+* ℂ, bmyAbstractWedgeNorm (μ σ) 1 m (s σ) ≠ 0)
    (hw_netop : ∀ σ : E →+* ℂ, bmyAbstractWedgeNorm (μ σ) 1 m (s σ) ≠ ⊤) :
    let s' : (E →+* ℂ) → Fin n → Ω → ℂ := fun σ =>
      matrixTransformSections (A.map fun r : 𝓞 E => σ (r : E)) (s σ)
    bmyAbstractDetDegree E μ m 1 ξ' s' =
      bmyAbstractDetDegree E μ m a ξ s +
        (Module.finrank ℚ E : ℝ) * (((n : ℝ) * (m : ℝ)) / 2 * Real.log (a : ℝ)) := by
  have hmat_rel : b.toMatrix ξ' = b.toMatrix ξ * Aᵀ := by
    have hrepr : ∀ k i : Fin n,
        (b.repr (ξ' i)) k = ∑ j : Fin n, b.toMatrix ξ k j * A i j := by
      intro k i
      rw [hA_rel i, map_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        Module.Basis.toMatrix_apply, mul_comm]
    apply Matrix.ext
    intro k i
    rw [Module.Basis.toMatrix_apply, hrepr k i, Matrix.mul_apply]
    rfl
  have htrans_eq :
      freeLatticeTransitionMatrix E b ξ ξ' = (algebraMap (𝓞 E) E).mapMatrix A := by
    have hunit : IsUnit (freeLatticeCoordMatrix E b ξ).det :=
      isUnit_iff_ne_zero.mpr (freeLatticeCoordMatrix_det_ne_zero E b hξ)
    have hcoord :
        freeLatticeCoordMatrix E b ξ' =
          freeLatticeCoordMatrix E b ξ * ((algebraMap (𝓞 E) E).mapMatrix A)ᵀ := by
      apply Matrix.ext
      intro k i
      unfold freeLatticeCoordMatrix
      simp [hmat_rel, Matrix.mul_apply]
    unfold freeLatticeTransitionMatrix
    rw [hcoord, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul,
      Matrix.transpose_transpose]
  have hmain :=
    bmyAbstractDetDegree_free_lattice_frames E hm hn b μ ha hξ hξ' s hw_ne0 hw_netop
  dsimp only at hmain ⊢
  have hmap : (fun σ : E →+* ℂ =>
      matrixTransformSections ((freeLatticeTransitionMatrix E b ξ ξ').map σ) (s σ)) =
      (fun σ : E →+* ℂ =>
        matrixTransformSections (A.map fun r : 𝓞 E => σ (r : E)) (s σ)) := by
    ext σ i x
    rw [htrans_eq]
    rfl
  rwa [hmap] at hmain

/-- Specialization of `bmyAbstractDetDegree_free_lattice_frames` to `ξ' = ξ`: pure measure-scaling
identity for `bmyAbstractDetDegree` on a fixed measure space `(Ω, μ σ)`. -/
theorem bmyAbstractDetDegree_scale
    (E : Type*) [Field E] [NumberField E]
    {M Ω : Type*} [AddCommGroup M] [Module (𝓞 E) M] [MeasurableSpace Ω]
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (b : Module.Basis (Fin n) (𝓞 E) M)
    (μ : (E →+* ℂ) → Measure Ω) {a : ℝ≥0} (ha : 0 < a)
    {ξ : Fin n → M} (hξ : LinearIndependent (𝓞 E) ξ)
    (s : (E →+* ℂ) → Fin n → Ω → ℂ)
    (hw_ne0 : ∀ σ : E →+* ℂ, bmyAbstractWedgeNorm (μ σ) 1 m (s σ) ≠ 0)
    (hw_netop : ∀ σ : E →+* ℂ, bmyAbstractWedgeNorm (μ σ) 1 m (s σ) ≠ ⊤) :
    bmyAbstractDetDegree E μ m 1 ξ s =
      bmyAbstractDetDegree E μ m a ξ s +
        (Module.finrank ℚ E : ℝ) * (((n : ℝ) * (m : ℝ)) / 2 * Real.log (a : ℝ)) := by
  have hrel : ∀ i : Fin n, ξ i = ∑ j : Fin n, (1 : Matrix (Fin n) (Fin n) (𝓞 E)) i j • ξ j := by
    intro i; simp [Matrix.one_apply]
  have h := bmyAbstractDetDegree_frame_change E hm hn b μ ha hξ hξ 1 hrel s hw_ne0 hw_netop
  have hs_id : (fun σ : E →+* ℂ =>
      matrixTransformSections ((1 : Matrix (Fin n) (Fin n) (𝓞 E)).map fun r : 𝓞 E => σ (r : E))
        (s σ)) = s := by
    ext σ i x
    unfold matrixTransformSections
    simp [Matrix.one_apply]
  dsimp only at h
  rwa [hs_id] at h

end TruthMines.ParshinBmySlopesAndWedgeDeterminants
