import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RepresentationTheory.Invariants
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Order

/-!
# Conditional Analytic Continuation from Extended Riemann Hypothesis and Explicit Zeta Factorizations to Critical-Line Artin GRH and Taylor-Order Decomposition

This module formalizes the conditional complex-analytic continuation and Maschke matrix-coefficient
regular-representation splitting relating Levent Alpöge's `ExtendedRiemannHypothesis.lean` and
`ArtinHolomorphy.lean` (7 December 2026 41-statement release; cf. Rubinstein et al.,
*Alpöge's 41 Lean files described*, Abstract & §XI, and *Forty-one statements and a missing
definition*, §12.1):

1. **Entire Half-Plane Identity Principle** (`entire_eq_of_eq_on_re_gt_one`,
   `entire_analyticOrderAt_ne_top_of_exists_ne_zero`):
   any two entire functions `F₁, F₂ : ℂ → ℂ` (`Differentiable ℂ`) agreeing on the convergent
   Euler-product half-plane `{s : ℂ | 1 < s.re}` coincide everywhere on `ℂ`, and any entire
   function non-vanishing at one point has finite complex Taylor vanishing order
   (`analyticOrderAt f s₀ ≠ ⊤`) at every `s₀ ∈ ℂ`.
2. **Uniqueness, Residue Non-Vanishing, and `Re(s) > 1` Non-Vanishing under ERH**
   (`erh_completion_unique_and_nonvanishing`):
   the entire completion `Z_F` in `ExtendedRiemannHypothesisStatement` is unique on `ℂ`, satisfies
   `Z_F 1 ≠ 0` (non-vanishing residue at the `s = 1` pole of `dedekindZeta F`), forces
   `NumberField.dedekindZeta F s ≠ 0` on `1 < s.re`, and has finite Taylor order everywhere.
3. **Conditional Critical-Line Confinement, `Re(s) ≥ 1` Non-Vanishing, and Complex Taylor-Order
   Identity from an Explicit `Re(s) > 1` Factorization**
   (`erh_and_entire_factorization_implies_artin_grh_and_taylor_orders`):
   given an explicit `Re(s) > 1` factorization
   `dedekindZeta L s = dedekindZeta K s * ∏ i, f i s ^ d i` into entire functions `f i : ℂ → ℂ`
   with positive multiplicities `d i ≥ 1` as input, `ExtendedRiemannHypothesisStatement` propagates
   `Z_L s = Z_K s * ∏ i, f i s ^ d i` to all `s ∈ ℂ`, confines every zero of `f i` in `0 < s.re`
   to `s.re = 1 / 2` (in particular `f i s ≠ 0` on the closed half-plane `1 ≤ s.re`), and yields
   the conditional `ℕ`-valued complex Taylor-order identity
   `analyticOrderNatAt Z_L s₀ = analyticOrderNatAt Z_K s₀ + ∑ i, d i * analyticOrderNatAt (f i) s₀`
   for that given factorization.
4. **Algebraic Maschke Regular-Representation Split & Conditional Artin-Cofactor Reduction**
   (`maschke_equivariant_complement`, `nontrivial_irrep_splits_from_regularRep`,
   `ArtinRegularCofactorFactorization`, `erh_and_artin_implies_artin_grh_of_entire_cofactor`):
   algebraically, every nontrivial finite-dimensional irreducible `ℂ`-representation `ρ` of a
   finite group `G` embeds `G`-equivariantly into `regularRep G` disjointly from the constant
   trivial line `ℂ · 1`, splitting `regularRep G ≅ 1 ⊕ ρ ⊕ U` with `U^G = ⊥`. Analytically,
   deducing `ArtinGeneralizedRiemannHypothesisConjecture` from `ExtendedRiemannHypothesisStatement`
   and `ArtinConjecture` requires an additional local-to-global factorization input
   (`ArtinRegularCofactorFactorization`), which is not proved here: assembling an entire Artin
   cofactor `g` for the invariant-free complement `U` and establishing the `Re(s) > 1` Euler-product
   identity `NumberField.dedekindZeta L s = NumberField.dedekindZeta K s * (f s * g s)` for
   Mathlib's `NumberField.dedekindZeta`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.ArtinGRHStepanovBarriers

open NumberField IsDedekindDomain Filter
open scoped Topology BigOperators

noncomputable section

section AlpogeExactDefinitions

/-- Exact statement of `ExtendedRiemannHypothesis.Statement` from Alpöge's 7 December 2026 release
(`ExtendedRiemannHypothesis.lean`). -/
def ExtendedRiemannHypothesisStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
      (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta F s) ∧
      (∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2)

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {V : Type} [AddCommGroup V] [Module ℂ V]

/-- Exact inertia-invariant subspace `V^{I_Q}` from `ArtinHolomorphy.lean`. -/
def inertiaInvariants (ρ : Representation ℂ (L ≃ₐ[K] L) V) (Q : Ideal (𝓞 L)) :
    Submodule ℂ V :=
  Representation.invariants (ρ.comp (Q.inertia (L ≃ₐ[K] L)).subtype)

/-- Exact Frobenius lift predicate `σ • x - x^{N(v)} ∈ Q` from `ArtinHolomorphy.lean`. -/
def IsFrobeniusAt (v : HeightOneSpectrum (𝓞 K)) (σ : L ≃ₐ[K] L) (Q : Ideal (𝓞 L)) : Prop :=
  ∀ x : 𝓞 L, σ • x - x ^ Nat.card (𝓞 K ⧸ v.asIdeal) ∈ Q

/-- Exact ramified local Artin Euler-factor predicate from `ArtinHolomorphy.lean`. -/
def IsEulerFactor (ρ : Representation ℂ (L ≃ₐ[K] L) V) (v : HeightOneSpectrum (𝓞 K))
    (P : ℂ → ℂ) : Prop :=
  ∃ Q : Ideal (𝓞 L), Q.IsPrime ∧ Q.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal ∧
    ∃ σ : L ≃ₐ[K] L, IsFrobeniusAt v σ Q ∧
      ∃ A : Module.End ℂ (inertiaInvariants ρ Q),
        (∀ x : inertiaInvariants ρ Q, (A x : V) = ρ σ x) ∧
        ∀ z : ℂ, P z = LinearMap.det (1 - z • A)

/-- Exact statement of `ArtinHolomorphy.Statement` (`ArtinConjecture`) from Alpöge's
7 December 2026 release (`ArtinHolomorphy.lean`). -/
def ArtinConjecture : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V), Nontrivial V →
    (∀ W : Submodule ℂ V, (∀ g, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤) →
    (∃ g, ρ g ≠ 1) →
    (∀ v : HeightOneSpectrum (𝓞 K), ∃ P : ℂ → ℂ, IsEulerFactor ρ v P) ∧
    ∀ P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ, (∀ v, IsEulerFactor ρ v (P v)) →
      ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ s : ℂ, 1 < s.re →
        HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) (f s)

end AlpogeExactDefinitions

section EntireIdentityAndTaylorOrders

/-- **Complex-Analytic Half-Plane Identity Principle**:
two entire functions `F₁, F₂ : ℂ → ℂ` that agree on the convergent Dirichlet/Euler half-plane
`{s : ℂ | 1 < s.re}` are equal everywhere on `ℂ`. -/
theorem entire_eq_of_eq_on_re_gt_one {F₁ F₂ : ℂ → ℂ}
    (h₁ : Differentiable ℂ F₁) (h₂ : Differentiable ℂ F₂)
    (heq : ∀ s : ℂ, 1 < s.re → F₁ s = F₂ s) :
    F₁ = F₂ := by
  have ha₁ : AnalyticOnNhd ℂ F₁ Set.univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr h₁
  have ha₂ : AnalyticOnNhd ℂ F₂ Set.univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr h₂
  have hopen : IsOpen {s : ℂ | 1 < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hmem : (2 : ℂ) ∈ {s : ℂ | 1 < s.re} := by norm_num
  have hev : F₁ =ᶠ[𝓝 (2 : ℂ)] F₂ :=
    Filter.eventually_of_mem (hopen.mem_nhds hmem) fun s hs => heq s hs
  exact ha₁.eq_of_eventuallyEq ha₂ hev

/-- Any entire function `f : ℂ → ℂ` that is non-zero at at least one point `w ∈ ℂ` has finite
complex Taylor vanishing order `analyticOrderAt f s₀ ≠ ⊤` at every `s₀ ∈ ℂ`. -/
theorem entire_analyticOrderAt_ne_top_of_exists_ne_zero {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {w : ℂ} (hw : f w ≠ 0) (s₀ : ℂ) :
    analyticOrderAt f s₀ ≠ ⊤ := by
  intro htop
  have hev : f =ᶠ[𝓝 s₀] (0 : ℂ → ℂ) := analyticOrderAt_eq_top.mp htop
  have ha : AnalyticOnNhd ℂ f Set.univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr hf
  have ha0 : AnalyticOnNhd ℂ (0 : ℂ → ℂ) Set.univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr (differentiable_const (0 : ℂ))
  have hzero : f = 0 := ha.eq_of_eventuallyEq ha0 hev
  exact hw (congrFun hzero w)

/-- Uniqueness of any entire completion `f : ℂ → ℂ` of a convergent Euler product on `1 < s.re`. -/
theorem entire_euler_completion_unique {α : Type*} (term : α → ℂ → ℂ) {f₁ f₂ : ℂ → ℂ}
    (hf₁ : Differentiable ℂ f₁) (hf₂ : Differentiable ℂ f₂)
    (hp₁ : ∀ s : ℂ, 1 < s.re → HasProd (fun v => term v s) (f₁ s))
    (hp₂ : ∀ s : ℂ, 1 < s.re → HasProd (fun v => term v s) (f₂ s)) :
    f₁ = f₂ :=
  entire_eq_of_eq_on_re_gt_one hf₁ hf₂ fun s hs => (hp₁ s hs).unique (hp₂ s hs)

/-- Structural properties of the entire Dedekind completion `Z` under
`ExtendedRiemannHypothesisStatement`: global uniqueness, non-vanishing residue `Z 1 ≠ 0` at `s = 1`,
non-vanishing of `NumberField.dedekindZeta F s` for `1 < s.re`, and finite Taylor order everywhere. -/
theorem erh_completion_unique_and_nonvanishing
    (hERH : ExtendedRiemannHypothesisStatement)
    (F : Type) [Field F] [NumberField F] :
    ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
      (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta F s) ∧
      (∀ Z' : ℂ → ℂ, Differentiable ℂ Z' →
        (∀ s : ℂ, 1 < s.re → Z' s = (s - 1) * NumberField.dedekindZeta F s) → Z' = Z) ∧
      Z 1 ≠ 0 ∧
      (∀ s : ℂ, 0 < s.re → s.re ≠ 1 / 2 → Z s ≠ 0) ∧
      (∀ s : ℂ, 1 < s.re → NumberField.dedekindZeta F s ≠ 0) ∧
      (∀ s₀ : ℂ, analyticOrderAt Z s₀ ≠ ⊤) := by
  obtain ⟨Z, hZ_diff, hZ_eq, hZ_rh⟩ := hERH F
  have hZ_off : ∀ s : ℂ, 0 < s.re → s.re ≠ 1 / 2 → Z s ≠ 0 :=
    fun s hpos hne hz => hne (hZ_rh s hpos hz)
  have hZ1 : Z 1 ≠ 0 := hZ_off 1 (by norm_num) (by norm_num)
  refine ⟨Z, hZ_diff, hZ_eq, ?_, hZ1, hZ_off, ?_, ?_⟩
  · intro Z' hZ'_diff hZ'_eq
    exact entire_eq_of_eq_on_re_gt_one hZ'_diff hZ_diff fun s hs =>
      (hZ'_eq s hs).trans (hZ_eq s hs).symm
  · intro s hs hzeta0
    have hZs : Z s = 0 := by rw [hZ_eq s hs, hzeta0, mul_zero]
    exact hZ_off s (by linarith) (by linarith) hZs
  · exact entire_analyticOrderAt_ne_top_of_exists_ne_zero hZ_diff hZ1

private lemma differentiable_finset_prod_pow {ι : Type*} (S : Finset ι)
    (f : ι → ℂ → ℂ) (d : ι → ℕ) (hf : ∀ i ∈ S, Differentiable ℂ (f i)) :
    Differentiable ℂ (fun s => ∏ i ∈ S, f i s ^ d i) := by
  classical
  induction S using Finset.induction with
  | empty =>
    simp
  | insert a S' ha ih =>
    have hfa : Differentiable ℂ (fun s => f a s ^ d a) :=
      (hf a (Finset.mem_insert_self a S')).pow (d a)
    have hfS : Differentiable ℂ (fun s => ∏ i ∈ S', f i s ^ d i) :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    intro s
    simp only [Finset.prod_insert ha]
    exact (hfa s).mul (hfS s)

private lemma analyticOrderNatAt_finset_prod_pow {ι : Type*} (S : Finset ι)
    (f : ι → ℂ → ℂ) (d : ι → ℕ) (s₀ : ℂ)
    (hf_diff : ∀ i ∈ S, Differentiable ℂ (f i))
    (hf_top : ∀ i ∈ S, analyticOrderAt (f i) s₀ ≠ ⊤) :
    analyticOrderAt (fun s => ∏ i ∈ S, f i s ^ d i) s₀ ≠ ⊤ ∧
      analyticOrderNatAt (fun s => ∏ i ∈ S, f i s ^ d i) s₀ =
        ∑ i ∈ S, d i * analyticOrderNatAt (f i) s₀ := by
  classical
  induction S using Finset.induction with
  | empty =>
    have hconst : (fun s : ℂ => ∏ i ∈ (∅ : Finset ι), f i s ^ d i) = fun _ => (1 : ℂ) := by
      funext s; simp
    rw [hconst]
    have ha1 : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) s₀ := analyticAt_const
    have h0 : analyticOrderAt (fun _ : ℂ => (1 : ℂ)) s₀ = 0 :=
      ha1.analyticOrderAt_eq_zero.mpr one_ne_zero
    refine ⟨by rw [h0]; exact ENat.zero_ne_top, ?_⟩
    simp [analyticOrderNatAt, h0]
  | insert a S' ha ih =>
    have hfa_diff : Differentiable ℂ (f a) := hf_diff a (Finset.mem_insert_self a S')
    have hfa_an : AnalyticAt ℂ (f a) s₀ := hfa_diff.analyticAt s₀
    have hfa_top : analyticOrderAt (f a) s₀ ≠ ⊤ := hf_top a (Finset.mem_insert_self a S')
    have hpow_an : AnalyticAt ℂ (f a ^ d a) s₀ := hfa_an.pow (d a)
    have hpow_top : analyticOrderAt (f a ^ d a) s₀ ≠ ⊤ := by
      intro htop
      have hev : (f a ^ d a) =ᶠ[𝓝 s₀] (0 : ℂ → ℂ) := analyticOrderAt_eq_top.mp htop
      exact hfa_top (analyticOrderAt_eq_top.mpr (hev.mono fun z hz => eq_zero_of_pow_eq_zero hz))
    obtain ⟨hrest_top, hrest_nat⟩ :=
      ih (fun i hi => hf_diff i (Finset.mem_insert_of_mem hi))
         (fun i hi => hf_top i (Finset.mem_insert_of_mem hi))
    have hrest_diff : Differentiable ℂ (fun s => ∏ i ∈ S', f i s ^ d i) :=
      differentiable_finset_prod_pow S' f d (fun i hi => hf_diff i (Finset.mem_insert_of_mem hi))
    have hrest_an : AnalyticAt ℂ (fun s => ∏ i ∈ S', f i s ^ d i) s₀ :=
      hrest_diff.analyticAt s₀
    have hfn_eq :
        (fun s => ∏ i ∈ insert a S', f i s ^ d i) =
          ((f a ^ d a) * (fun s => ∏ i ∈ S', f i s ^ d i)) := by
      funext s
      simp [Finset.prod_insert ha]
    rw [hfn_eq]
    have hmul_top :
        analyticOrderAt ((f a ^ d a) * (fun s => ∏ i ∈ S', f i s ^ d i)) s₀ ≠ ⊤ := by
      rw [analyticOrderAt_mul hpow_an hrest_an]
      exact WithTop.add_ne_top.mpr ⟨hpow_top, hrest_top⟩
    refine ⟨hmul_top, ?_⟩
    rw [analyticOrderNatAt_mul hpow_an hrest_an hpow_top hrest_top,
      analyticOrderNatAt_pow hfa_an (d a), smul_eq_mul, hrest_nat, Finset.sum_insert ha]

/-- **Conditional Analytic Continuation, Critical-Line GRH, and Complex Taylor-Order Identity
from an Explicit `Re(s) > 1` Entire Factorization**:
under `ExtendedRiemannHypothesisStatement`, given an explicit `1 < s.re` factorization
`dedekindZeta L s = dedekindZeta K s * ∏ i, f i s ^ d i` into entire functions `f i : ℂ → ℂ` with
positive degree weights `d i ≥ 1` as input, the completed identity
`Z_L s = Z_K s * ∏ i, f i s ^ d i` holds for **all** `s ∈ ℂ`, every zero of `f i` in `0 < s.re`
lies on the critical line `s.re = 1 / 2` (in particular `f i s ≠ 0` throughout the closed
half-plane `1 ≤ s.re`), and at **every** `s₀ ∈ ℂ` the `ℕ`-valued complex Taylor vanishing orders
of the given factors satisfy
`analyticOrderNatAt Z_L s₀ = analyticOrderNatAt Z_K s₀ + ∑ i, d i * analyticOrderNatAt (f i) s₀`. -/
theorem erh_and_entire_factorization_implies_artin_grh_and_taylor_orders
    (hERH : ExtendedRiemannHypothesisStatement)
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    {ι : Type*} [Fintype ι] (d : ι → ℕ) (hd : ∀ i : ι, 1 ≤ d i)
    (f : ι → ℂ → ℂ) (hf : ∀ i : ι, Differentiable ℂ (f i))
    (hfac : ∀ s : ℂ, 1 < s.re →
      NumberField.dedekindZeta L s =
        NumberField.dedekindZeta K s * ∏ i : ι, f i s ^ d i) :
    ∃ Z_K Z_L : ℂ → ℂ,
      Differentiable ℂ Z_K ∧ Differentiable ℂ Z_L ∧
      (∀ s : ℂ, 1 < s.re → Z_K s = (s - 1) * NumberField.dedekindZeta K s) ∧
      (∀ s : ℂ, 1 < s.re → Z_L s = (s - 1) * NumberField.dedekindZeta L s) ∧
      (∀ s : ℂ, Z_L s = Z_K s * ∏ i : ι, f i s ^ d i) ∧
      (∀ (i : ι) (s : ℂ), 0 < s.re → f i s = 0 → s.re = 1 / 2) ∧
      (∀ (i : ι) (s : ℂ), 1 ≤ s.re → f i s ≠ 0) ∧
      (∀ (i : ι) (s₀ : ℂ), analyticOrderAt (f i) s₀ ≠ ⊤) ∧
      (∀ s₀ : ℂ,
        analyticOrderNatAt Z_L s₀ =
          analyticOrderNatAt Z_K s₀ + ∑ i : ι, d i * analyticOrderNatAt (f i) s₀) := by
  obtain ⟨Z_K, hZK_diff, hZK_eq, _, _, _, _, hZK_top⟩ :=
    erh_completion_unique_and_nonvanishing hERH K
  obtain ⟨Z_L, hZL_diff, hZL_eq, _, _, hZL_off, _, _⟩ :=
    erh_completion_unique_and_nonvanishing hERH L
  have hprod_diff : Differentiable ℂ (fun s => ∏ i : ι, f i s ^ d i) :=
    differentiable_finset_prod_pow Finset.univ f d (fun i _ => hf i)
  have hglobal_fn : Z_L = fun s => Z_K s * ∏ i : ι, f i s ^ d i := by
    refine entire_eq_of_eq_on_re_gt_one hZL_diff (hZK_diff.mul hprod_diff) fun s hs => ?_
    rw [hZL_eq s hs, hZK_eq s hs, hfac s hs, mul_assoc]
  have hglobal : ∀ s : ℂ, Z_L s = Z_K s * ∏ i : ι, f i s ^ d i :=
    fun s => congrFun hglobal_fn s
  have hfi_vanish_imp_ZL : ∀ (i : ι) (s : ℂ), f i s = 0 → Z_L s = 0 := by
    intro i s hfis
    have hpow0 : f i s ^ d i = 0 := by
      rw [hfis]
      exact zero_pow (Nat.ne_of_gt (hd i))
    have hprod0 : (∏ j : ι, f j s ^ d j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hpow0
    rw [hglobal s, hprod0, mul_zero]
  have hgrh : ∀ (i : ι) (s : ℂ), 0 < s.re → f i s = 0 → s.re = 1 / 2 := by
    intro i s hs0 hfis
    by_contra hne
    exact hZL_off s hs0 hne (hfi_vanish_imp_ZL i s hfis)
  have hge1 : ∀ (i : ι) (s : ℂ), 1 ≤ s.re → f i s ≠ 0 := by
    intro i s hs1 hfis
    have hhalf := hgrh i s (by linarith) hfis
    linarith
  have hfi_top : ∀ (i : ι) (s₀ : ℂ), analyticOrderAt (f i) s₀ ≠ ⊤ :=
    fun i s₀ => entire_analyticOrderAt_ne_top_of_exists_ne_zero (hf i)
      (hge1 i 1 (by norm_num)) s₀
  refine ⟨Z_K, Z_L, hZK_diff, hZL_diff, hZK_eq, hZL_eq, hglobal, hgrh, hge1, hfi_top, ?_⟩
  intro s₀
  obtain ⟨hprod_top, hprod_nat⟩ :=
    analyticOrderNatAt_finset_prod_pow Finset.univ f d s₀
      (fun i _ => hf i) (fun i _ => hfi_top i s₀)
  have hmul_eq : Z_L = Z_K * (fun s => ∏ i : ι, f i s ^ d i) := hglobal_fn
  rw [hmul_eq,
    analyticOrderNatAt_mul (hZK_diff.analyticAt s₀) (hprod_diff.analyticAt s₀)
      (hZK_top s₀) hprod_top,
    hprod_nat]

end EntireIdentityAndTaylorOrders

section MatrixCoefficientRegularSplit

/-- The left-regular `ℂ`-representation of a group `G` on `G → ℂ`: `(h • ψ)(g) = ψ(h⁻¹ * g)`. -/
def regularRep (G : Type*) [Group G] : Representation ℂ G (G → ℂ) where
  toFun h :=
    { toFun := fun ψ g => ψ (h⁻¹ * g)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext ψ g; simp
  map_mul' a b := by ext ψ g; simp [mul_assoc]

/-- The 1-dimensional trivial `ℂ`-representation of `G` on `ℂ`. -/
def trivialRep (G : Type*) [Group G] : Representation ℂ G ℂ := 1

/-- Any nontrivial irreducible representation `ρ` has zero `G`-invariants (`V^G = ⊥`). -/
theorem invariants_eq_bot_of_nontrivial_irrep {G V : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (hirr : ∀ W : Submodule ℂ V, (∀ g, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤)
    (hnontriv : ∃ g : G, ρ g ≠ 1) :
    Representation.invariants ρ = ⊥ := by
  have hinv_sub : ∀ g : G, ∀ x ∈ Representation.invariants ρ, ρ g x ∈ Representation.invariants ρ := by
    intro g x hx h
    rw [hx g]
    exact hx h
  rcases hirr (Representation.invariants ρ) hinv_sub with hbot | htop
  · exact hbot
  · exfalso
    obtain ⟨g, hg⟩ := hnontriv
    apply hg
    ext x
    have hx : x ∈ Representation.invariants ρ := by rw [htop]; trivial
    exact hx g

/-- **Maschke Equivariant Complement Lemma**: in any `ℂ`-representation `σ` of a finite group `G`,
every `G`-invariant submodule `S` admits a `G`-invariant linear complement `U` and a `G`-equivariant
linear equivalence `S × U ≃ₗ[ℂ] E`. -/
theorem maschke_equivariant_complement {G E : Type*} [Group G] [Fintype G]
    [AddCommGroup E] [Module ℂ E] (σ : Representation ℂ G E)
    (S : Submodule ℂ E) (hS : ∀ g : G, ∀ x ∈ S, σ g x ∈ S) :
    ∃ (U : Submodule ℂ E) (hU : ∀ g : G, ∀ u ∈ U, σ g u ∈ U),
      IsCompl S U ∧
      ∃ e : (S × U) ≃ₗ[ℂ] E,
        ∀ (g : G) (x : S) (u : U),
          σ g (e (x, u)) = e (⟨σ g x.1, hS g x.1 x.2⟩, ⟨σ g u.1, hU g u.1 u.2⟩) := by
  obtain ⟨W₀, hCompl₀⟩ := S.exists_isCompl
  let p₀ : E →ₗ[ℂ] S := S.projectionOnto W₀ hCompl₀
  let ρS : G → Module.End ℂ S := fun g =>
    { toFun := fun x => ⟨σ g x.1, hS g x.1 x.2⟩
      map_add' := fun a b => Subtype.ext (map_add (σ g) a.1 b.1)
      map_smul' := fun c a => Subtype.ext (map_smul (σ g) c a.1) }
  let p : E →ₗ[ℂ] S :=
    ((Fintype.card G : ℂ)⁻¹) • ∑ g : G, (ρS g).comp (p₀.comp (σ g⁻¹))
  have hG0 : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hp_id : ∀ x : S, p x.1 = x := by
    intro x
    have hterm : ∀ g : G, ρS g (p₀ (σ g⁻¹ x.1)) = x := by
      intro g
      let y : S := ⟨σ g⁻¹ x.1, hS g⁻¹ x.1 x.2⟩
      have hp0 : p₀ y.1 = y := Submodule.projectionOnto_apply_left hCompl₀ y
      change ρS g (p₀ y.1) = x
      rw [hp0]
      ext
      change σ g (σ g⁻¹ x.1) = x.1
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    dsimp only [p]
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, hterm,
      Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hG0, one_smul]
  have hp_equiv : ∀ (h : G) (v : E), p (σ h v) = ρS h (p v) := by
    intro h v
    dsimp only [p]
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, map_smul, map_sum]
    congr 1
    symm
    refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun u => ?_
    ext
    change σ h (σ u (p₀ (σ u⁻¹ v)).1) = σ (h * u) (p₀ (σ (h * u)⁻¹ (σ h v))).1
    have harg : σ (h * u)⁻¹ (σ h v) = σ u⁻¹ v := by
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_rev, inv_mul_cancel_right]
    rw [harg, map_mul, Module.End.mul_apply]
  let U : Submodule ℂ E := LinearMap.ker p
  have hU_inv : ∀ g : G, ∀ u ∈ U, σ g u ∈ U := by
    intro g u hu
    change p (σ g u) = 0
    rw [hp_equiv g u, hu, map_zero]
  have hdisj : Disjoint S U := by
    rw [Submodule.disjoint_def]
    intro x hxS hxU
    have hx0 : p x = 0 := hxU
    have hxid : p (⟨x, hxS⟩ : S).1 = ⟨x, hxS⟩ := hp_id ⟨x, hxS⟩
    rw [hx0] at hxid
    exact congrArg Subtype.val hxid.symm
  have hcodisj : Codisjoint S U := by
    rw [Submodule.codisjoint_iff_exists_add_eq]
    intro v
    refine ⟨(p v).1, v - (p v).1, (p v).2, ?_, add_sub_cancel _ _⟩
    change p (v - (p v).1) = 0
    rw [map_sub, hp_id (p v), sub_self]
  have hCompl : IsCompl S U := ⟨hdisj, hcodisj⟩
  let e : (S × U) ≃ₗ[ℂ] E :=
    LinearEquiv.ofBijective
      { toFun := fun xu => xu.1.1 + xu.2.1
        map_add' := fun a b => by dsimp; abel
        map_smul' := fun c a => by dsimp; rw [smul_add] }
      ⟨by
        intro a b hab
        dsimp at hab
        have hsub : a.1.1 - b.1.1 = b.2.1 - a.2.1 := by
          calc a.1.1 - b.1.1
              = (a.1.1 + a.2.1) - b.1.1 - a.2.1 := by abel
            _ = (b.1.1 + b.2.1) - b.1.1 - a.2.1 := by rw [hab]
            _ = b.2.1 - a.2.1 := by abel
        have hmemS : a.1.1 - b.1.1 ∈ S := S.sub_mem a.1.2 b.1.2
        have hmemU : a.1.1 - b.1.1 ∈ U := hsub ▸ U.sub_mem b.2.2 a.2.2
        have hz1 : a.1.1 - b.1.1 = 0 := Submodule.disjoint_def.mp hdisj _ hmemS hmemU
        have ha1 : a.1 = b.1 := Subtype.ext (sub_eq_zero.mp hz1)
        have ha2 : a.2 = b.2 := Subtype.ext (sub_eq_zero.mp (hsub.symm.trans hz1)).symm
        exact Prod.ext ha1 ha2,
       by
        intro v
        refine ⟨(p v, ⟨v - (p v).1, ?_⟩), add_sub_cancel _ _⟩
        change p (v - (p v).1) = 0
        rw [map_sub, hp_id (p v), sub_self]⟩
  refine ⟨U, hU_inv, hCompl, e, ?_⟩
  intro g x u
  change σ g (x.1 + u.1) = σ g x.1 + σ g u.1
  exact map_add (σ g) x.1 u.1

/-- **Matrix-Coefficient Embedding & Regular Augmentation Split**:
for every finite group `G` and every nontrivial finite-dimensional irreducible `ℂ`-representation
`ρ : Representation ℂ G V`, the left-regular representation `regularRep G` splits `G`-equivariantly
into `(1 ⊕ ρ) ⊕ U` where `U` has zero `G`-invariants (`U^G = ⊥`). -/
theorem nontrivial_irrep_splits_from_regularRep {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) [Nontrivial V]
    (hirr : ∀ W : Submodule ℂ V, (∀ g, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤)
    (hnontriv : ∃ g : G, ρ g ≠ 1) :
    ∃ (U : Submodule ℂ (G → ℂ))
      (ρU : Representation ℂ G U)
      (e : ((ℂ × V) × U) ≃ₗ[ℂ] (G → ℂ)),
      Representation.invariants ρU = ⊥ ∧
      ∀ (g : G) (c : ℂ) (v : V) (u : U),
        regularRep G g (e ((c, v), u)) = e ((c, ρ g v), ρU g u) := by
  -- 1. Build a nonzero linear functional ℓ : V →ₗ[ℂ] ℂ via a vector-space basis
  let b := Module.Basis.ofVectorSpace ℂ V
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have hrepr_ne : b.repr v₀ ≠ 0 := fun h => hv₀ (b.repr.injective (h.trans (map_zero b.repr).symm))
  obtain ⟨i₀, hi₀⟩ : ∃ i, b.repr v₀ i ≠ 0 := by
    by_contra hall
    apply hrepr_ne
    ext i
    exact Classical.not_not.mp (fun h => hall ⟨i, h⟩)
  let ℓ : V →ₗ[ℂ] ℂ := b.coord i₀
  have hℓ_ne : ℓ v₀ ≠ 0 := hi₀
  -- 2. Define the G-equivariant matrix-coefficient map T : V →ₗ[ℂ] (G → ℂ)
  let T : V →ₗ[ℂ] (G → ℂ) :=
    { toFun := fun v g => ℓ (ρ g⁻¹ v)
      map_add' := fun x y => by ext g; simp
      map_smul' := fun c x => by ext g; simp }
  have hT_equiv : ∀ (h : G) (v : V), T (ρ h v) = regularRep G h (T v) := by
    intro h v; ext g
    change ℓ (ρ g⁻¹ (ρ h v)) = ℓ (ρ (h⁻¹ * g)⁻¹ v)
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_rev, inv_inv]
  have hker_inv : ∀ g : G, ∀ x ∈ LinearMap.ker T, ρ g x ∈ LinearMap.ker T := by
    intro g x hx
    change T (ρ g x) = 0
    rw [hT_equiv g x, hx, map_zero]
  have hker_ne_top : LinearMap.ker T ≠ ⊤ := by
    intro htop
    have hv0_ker : v₀ ∈ LinearMap.ker T := by rw [htop]; trivial
    have h1 : T v₀ 1 = 0 := congrFun hv0_ker 1
    change ℓ (ρ (1 : G)⁻¹ v₀) = 0 at h1
    rw [inv_one, map_one, Module.End.one_apply] at h1
    exact hℓ_ne h1
  have hT_inj : Function.Injective T :=
    LinearMap.ker_eq_bot.mp ((hirr (LinearMap.ker T) hker_inv).resolve_right hker_ne_top)
  -- 3. Constant-function trivial line C₁ = invariants (regularRep G)
  let C₁ : Submodule ℂ (G → ℂ) := Representation.invariants (regularRep G)
  have hC₁_const : ∀ ψ : G → ℂ, ψ ∈ C₁ ↔ ∀ g : G, ψ g = ψ 1 := by
    intro ψ
    constructor
    · intro hψ g
      have h := congrFun (hψ g⁻¹) 1
      change ψ ((g⁻¹)⁻¹ * 1) = ψ 1 at h
      simpa using h
    · intro hconst h
      ext g
      change ψ (h⁻¹ * g) = ψ g
      rw [hconst (h⁻¹ * g), hconst g]
  have hC₁_inv : ∀ g : G, ∀ ψ ∈ C₁, regularRep G g ψ ∈ C₁ := by
    intro g ψ hψ h
    rw [hψ g]
    exact hψ h
  let SV : Submodule ℂ (G → ℂ) := LinearMap.range T
  have hSV_inv : ∀ g : G, ∀ ψ ∈ SV, regularRep G g ψ ∈ SV := by
    rintro g _ ⟨v, rfl⟩
    exact ⟨ρ g v, hT_equiv g v⟩
  have hV_inv_bot : Representation.invariants ρ = ⊥ :=
    invariants_eq_bot_of_nontrivial_irrep ρ hirr hnontriv
  have hdisj_C1_SV : Disjoint C₁ SV := by
    rw [Submodule.disjoint_def]
    rintro ψ hψC ⟨v, rfl⟩
    have hv_inv : v ∈ Representation.invariants ρ := by
      intro g
      apply hT_inj
      rw [hT_equiv g v]
      exact hψC g
    rw [hV_inv_bot, Submodule.mem_bot] at hv_inv
    rw [hv_inv, map_zero]
  -- 4. Split S = C₁ ⊔ SV from regularRep G via Maschke
  let S : Submodule ℂ (G → ℂ) := C₁ ⊔ SV
  have hS_inv : ∀ g : G, ∀ ψ ∈ S, regularRep G g ψ ∈ S := by
    intro g ψ hψ
    rcases Submodule.mem_sup.mp hψ with ⟨ψ₁, h₁, ψ₂, h₂, rfl⟩
    rw [map_add]
    exact Submodule.add_mem_sup (hC₁_inv g ψ₁ h₁) (hSV_inv g ψ₂ h₂)
  obtain ⟨U, hU_inv, hCompl_SU, eSU, heSU⟩ :=
    maschke_equivariant_complement (regularRep G) S hS_inv
  let ρU : Representation ℂ G U :=
    { toFun := fun g =>
        { toFun := fun u => ⟨regularRep G g u.1, hU_inv g u.1 u.2⟩
          map_add' := fun a b => Subtype.ext (map_add (regularRep G g) a.1 b.1)
          map_smul' := fun c a => Subtype.ext (map_smul (regularRep G g) c a.1) }
      map_one' := by ext u g; simp [regularRep]
      map_mul' := fun a b => by ext u g; simp [regularRep, mul_assoc] }
  have hU_invariants_bot : Representation.invariants ρU = ⊥ := by
    rw [eq_bot_iff]
    intro u hu
    have huC : u.1 ∈ C₁ := by
      intro g
      exact congrArg Subtype.val (hu g)
    have huS : u.1 ∈ S := Submodule.mem_sup_left huC
    have hu0 : u.1 = 0 := Submodule.disjoint_def.mp hCompl_SU.disjoint u.1 huS u.2
    have hu_eq : u = 0 := Subtype.ext hu0
    rw [hu_eq]
    exact Submodule.zero_mem ⊥
  -- 5. Equivalence (ℂ × V) ≃ₗ[ℂ] S
  let constFun : ℂ →ₗ[ℂ] (G → ℂ) :=
    { toFun := fun c _ => c
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hconst_mem : ∀ c : ℂ, constFun c ∈ C₁ := fun c => (hC₁_const _).mpr fun _ => rfl
  let phiS : (ℂ × V) →ₗ[ℂ] S :=
    { toFun := fun cv => ⟨constFun cv.1 + T cv.2,
        Submodule.add_mem_sup (hconst_mem cv.1) ⟨cv.2, rfl⟩⟩
      map_add' := fun a b => Subtype.ext (by dsimp [constFun]; ext g; simp; ring)
      map_smul' := fun c a => Subtype.ext (by dsimp [constFun]; ext g; simp; ring) }
  have hphiS_bij : Function.Bijective phiS := by
    refine ⟨?_, ?_⟩
    · intro a b hab
      have hval := congrArg Subtype.val hab
      dsimp [phiS] at hval
      have hdiff : constFun (a.1 - b.1) = T (b.2 - a.2) := by
        ext g
        have hg := congrFun hval g
        dsimp [constFun] at hg ⊢
        have hmap : T (b.2 - a.2) g = T b.2 g - T a.2 g := by
          rw [map_sub]; rfl
        rw [hmap]
        linear_combination hg
      have h0 : constFun (a.1 - b.1) = 0 :=
        Submodule.disjoint_def.mp hdisj_C1_SV _ (hconst_mem _) ⟨b.2 - a.2, hdiff.symm⟩
      have ha1 : a.1 = b.1 := sub_eq_zero.mp (congrFun h0 1)
      have hT0 : T (b.2 - a.2) = 0 := hdiff.symm.trans h0
      have ha2 : a.2 = b.2 :=
        (sub_eq_zero.mp (hT_inj (hT0.trans (map_zero T).symm))).symm
      exact Prod.ext ha1 ha2
    · rintro ⟨ψ, hψ⟩
      rcases Submodule.mem_sup.mp hψ with ⟨ψ₁, h₁, _, ⟨v, rfl⟩, rfl⟩
      refine ⟨(ψ₁ 1, v), Subtype.ext ?_⟩
      ext g
      have hc1 : ψ₁ g = ψ₁ 1 := (hC₁_const ψ₁).mp h₁ g
      dsimp [phiS, constFun]
      rw [hc1]
  let eS : (ℂ × V) ≃ₗ[ℂ] S := LinearEquiv.ofBijective phiS hphiS_bij
  let eFull : ((ℂ × V) × U) ≃ₗ[ℂ] (G → ℂ) := (eS.prodCongr (LinearEquiv.refl ℂ U)).trans eSU
  refine ⟨U, ρU, eFull, hU_invariants_bot, ?_⟩
  intro g c v u
  dsimp [eFull]
  rw [heSU g (eS (c, v)) u]
  refine congrArg eSU (Prod.ext (Subtype.ext (funext fun x => ?_)) rfl)
  change regularRep G g (constFun c + T v) x = (constFun c + T (ρ g v)) x
  rw [map_add, hT_equiv g v]
  rfl

/-- **Explicit Regular-Representation Dedekind–Artin Cofactor Factorization Hypothesis**:
isolates the analytic local-to-global factorization premise not discharged by the algebraic
Maschke splitting `nontrivial_irrep_splits_from_regularRep` (`regularRep G ≅ 1 ⊕ ρ ⊕ U`,
`U^G = ⊥`). Namely, for a finite Galois extension `L/K`, nontrivial finite-dimensional irreducible
`ρ : Representation ℂ (L ≃ₐ[K] L) V`, local Euler-factor family `P` (`∀ v, IsEulerFactor ρ v (P v)`),
and entire completion `f` of `∏_v P_v(N(v)^{-s})⁻¹` on `1 < s.re`, there exists an entire analytic
cofactor `g : ℂ → ℂ` (corresponding to the invariant-free complement `U` via semisimple
decomposition into nontrivial irreducibles) satisfying the `Re(s) > 1` Dedekind–Artin Euler-product
identity `NumberField.dedekindZeta L s = NumberField.dedekindZeta K s * (f s * g s)`. -/
def ArtinRegularCofactorFactorization : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L]
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V), Nontrivial V →
    (∀ W : Submodule ℂ V, (∀ g, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤) →
    (∃ g, ρ g ≠ 1) →
    ∀ (P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ), (∀ v, IsEulerFactor ρ v (P v)) →
    ∀ (f : ℂ → ℂ), Differentiable ℂ f →
      (∀ s : ℂ, 1 < s.re →
        HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) (f s)) →
      ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
        ∀ s : ℂ, 1 < s.re →
          NumberField.dedekindZeta L s = NumberField.dedekindZeta K s * (f s * g s)

/-- **Conditional Reduction from `ExtendedRiemannHypothesisStatement ∧ ArtinConjecture` plus an
Entire Cofactor Factorization to Critical-Line Artin GRH**:
for any nontrivial finite-dimensional irreducible Galois representation
`ρ : Representation ℂ (L ≃ₐ[K] L) V`, `ArtinConjecture` supplies an entire completion `f_ρ` of
its local Euler product; **given** an entire cofactor `g : ℂ → ℂ` and the `1 < s.re` factorization
`dedekindZeta L s = dedekindZeta K s * (f_ρ s * g s)` as explicit premises,
`ExtendedRiemannHypothesisStatement` confines all zeros of `f_ρ` in `0 < s.re` to `s.re = 1 / 2`,
forces `f_ρ s ≠ 0` on `1 ≤ s.re`, and ensures finite complex Taylor order `analyticOrderAt f_ρ s₀ ≠ ⊤`
at every `s₀ ∈ ℂ`. Constructing `g` and proving `dedekindZeta L = dedekindZeta K * (f_ρ * g)` from
`nontrivial_irrep_splits_from_regularRep` is isolated separately in
`ArtinRegularCofactorFactorization`. -/
theorem erh_and_artin_implies_artin_grh_of_entire_cofactor
    (hERH : ExtendedRiemannHypothesisStatement)
    (hArtin : ArtinConjecture)
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L]
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V) [hV : Nontrivial V]
    (hirr : ∀ W : Submodule ℂ V, (∀ g, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤)
    (hnontriv : ∃ g, ρ g ≠ 1) :
    (∀ v : HeightOneSpectrum (𝓞 K), ∃ P : ℂ → ℂ, IsEulerFactor ρ v P) ∧
    ∀ (P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ),
      (∀ v, IsEulerFactor ρ v (P v)) →
      ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
        (∀ s : ℂ, 1 < s.re →
          HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) (f s)) ∧
        ∀ (g : ℂ → ℂ), Differentiable ℂ g →
          (∀ s : ℂ, 1 < s.re →
            NumberField.dedekindZeta L s = NumberField.dedekindZeta K s * (f s * g s)) →
          (∀ s : ℂ, 0 < s.re → f s = 0 → s.re = 1 / 2) ∧
          (∀ s : ℂ, 1 ≤ s.re → f s ≠ 0) ∧
          (∀ s₀ : ℂ, analyticOrderAt f s₀ ≠ ⊤) := by
  obtain ⟨hP_ex, hArtin_f⟩ := hArtin K L V ρ hV hirr hnontriv
  refine ⟨hP_ex, fun P hP => ?_⟩
  obtain ⟨f, hf_diff, hf_prod⟩ := hArtin_f P hP
  refine ⟨f, hf_diff, hf_prod, fun g hg_diff hfac => ?_⟩
  let fam : Fin 2 → ℂ → ℂ := ![f, g]
  let deg : Fin 2 → ℕ := ![1, 1]
  have hdeg : ∀ i : Fin 2, 1 ≤ deg i := by intro i; fin_cases i <;> decide
  have hfam_diff : ∀ i : Fin 2, Differentiable ℂ (fam i) := by
    intro i; fin_cases i
    · exact hf_diff
    · exact hg_diff
  have hfac2 : ∀ s : ℂ, 1 < s.re →
      NumberField.dedekindZeta L s =
        NumberField.dedekindZeta K s * ∏ i : Fin 2, fam i s ^ deg i := by
    intro s hs
    rw [Fin.prod_univ_two]
    simpa [fam, deg] using hfac s hs
  obtain ⟨_, _, _, _, _, _, _, hgrh, hge1, htop, _⟩ :=
    erh_and_entire_factorization_implies_artin_grh_and_taylor_orders
      hERH K L deg hdeg fam hfam_diff hfac2
  exact ⟨fun s hs hfs => hgrh 0 s hs hfs,
         fun s hs => hge1 0 s hs,
         fun s₀ => htop 0 s₀⟩

end MatrixCoefficientRegularSplit

end

end TruthMines.ArtinGRHStepanovBarriers
