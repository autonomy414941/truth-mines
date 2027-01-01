/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Ring.Units
public import TruthMines.Core.Analysis.C0Semigroup.HilleYosida

/-!
# Dissipative Operators and the Lumer–Phillips Generation Theorem

This file defines dissipative and m-dissipative unbounded linear operators on normed and Banach
spaces, proves the Hahn–Banach duality characterization of dissipativity, establishes automatic
closedness and range invariance of `r I - A` via Neumann series, and proves the **Lumer–Phillips
Generation Theorem** along with its Hilbert-space specialization.

## Main Definitions

* `IsDissipative A`: norm criterion `∀ r > 0, ∀ x ∈ D, r * ‖x‖ ≤ ‖(r I - A) x‖`.
* `DualitySet 𝕜 x`: the normalized duality set `{f : StrongDual 𝕜 E | ‖f‖ = ‖x‖ ∧ f x = ‖x‖²}`.
* `IsMDissipative A`: `IsDissipative A ∧ ∀ r > 0, Function.Surjective (resolventMap A r)`.

## Main Results

* `isDissipative_iff_exists_dual`: equivalence between the norm criterion and the existence of a
  duality functional `f ∈ DualitySet 𝕜 x` with `Re (f (A x)) ≤ 0` (Pazy, Theorem 1.4.2).
* `surjective_resolventMap_of_exists`: if `A` is dissipative and `r₀ I - A` is surjective for a
  single `r₀ > 0`, then `r I - A` is bijective for every `r > 0` and `A` is closed.
* `lumerPhillips_exists_unique`, `lumerPhillips_iff`, `lumerPhillips_iff'`,
  `lumerPhillips_iff_mDissipative`: the Lumer–Phillips Generation Theorem in surjective-range form
  (Pazy, Theorem 1.4.3; compare Engel–Nagel, Theorem II.3.15 for the closable/dense-range variant).
* `isDissipative_iff_inner_re_nonpos` and `lumerPhillips_hilbert_iff`: Hilbert-space
  specialization via `Re ⟪A x, x⟫ ≤ 0`.

## References

* A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*,
  Applied Mathematical Sciences 44, Springer (1983), Chapter 1, §1.4 (Theorems 1.4.2, 1.4.3).
* K.-J. Engel & R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*,
  GTM 194, Springer (2000), Chapter II, §3.15.
* L. C. Evans, *Partial Differential Equations* (2nd ed.), GSM 19, AMS (2010), Chapter 7, §7.4.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Analysis.C0Semigroup

open Filter Topology Set
open scoped NNReal

section Dissipative

variable {𝕜 : Type*} {E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {D : Submodule 𝕜 E}

/-- An unbounded linear operator `A : D →ₗ[𝕜] E` is *dissipative* if
`r * ‖x‖ ≤ ‖(r I - A) x‖` for all `r > 0` and all `x ∈ D`. -/
def IsDissipative (A : D →ₗ[𝕜] E) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ x : D, r * ‖(x : E)‖ ≤ ‖resolventMap A r x‖

/-- The normalized duality set `F(x) = {f ∈ E* | ‖f‖ = ‖x‖ ∧ f x = ‖x‖²}` of a vector `x ∈ E`. -/
def DualitySet (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (x : E) : Set (StrongDual 𝕜 E) :=
  {f : StrongDual 𝕜 E | ‖f‖ = ‖x‖ ∧ f x = ((‖x‖ ^ 2 : ℝ) : 𝕜)}

theorem mem_dualitySet_iff {x : E} {f : StrongDual 𝕜 E} :
    f ∈ DualitySet 𝕜 x ↔ ‖f‖ = ‖x‖ ∧ f x = ((‖x‖ ^ 2 : ℝ) : 𝕜) :=
  Iff.rfl

theorem zero_mem_dualitySet_zero : (0 : StrongDual 𝕜 E) ∈ DualitySet 𝕜 (0 : E) := by
  simp [DualitySet]

theorem dualitySet_nonempty (x : E) : (DualitySet 𝕜 x).Nonempty := by
  by_cases hx : ‖x‖ = 0
  · refine ⟨0, ?_, ?_⟩
    · simp [hx]
    · simp [hx]
  · obtain ⟨g, hg_norm, hg_val⟩ := exists_dual_vector 𝕜 x hx
    refine ⟨(‖x‖ : 𝕜) • g, ?_, ?_⟩
    · rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg x), hg_norm, mul_one]
    · simp only [smul_apply, smul_eq_mul, hg_val]
      rw [← RCLike.ofReal_mul, sq]

theorem IsDissipative.injective_resolventMap {A : D →ₗ[𝕜] E} (hdiss : IsDissipative A)
    {r : ℝ} (hr : 0 < r) : Function.Injective (resolventMap A r) := by
  intro x y hxy
  have hsub : resolventMap A r (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  have hle := hdiss r hr (x - y)
  rw [hsub, norm_zero] at hle
  have hnorm : ‖((x - y : D) : E)‖ ≤ 0 := nonpos_of_mul_nonpos_right hle hr
  have hzero : ((x - y : D) : E) = 0 := norm_le_zero_iff.mp hnorm
  exact sub_eq_zero.mp (Subtype.ext hzero)

/-- Every generator of a `C₀`-semigroup of contractions is dissipative. -/
theorem C0ContractionSemigroup.isDissipative_generator [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    [CompleteSpace E] (T : C0ContractionSemigroup 𝕜 E) :
    IsDissipative T.generator :=
  fun _ hr x => T.mul_norm_le_resolventMap hr x

/-- **Duality characterization of dissipative operators** (Pazy, Theorem 1.4.2;
Engel–Nagel, Proposition II.3.23):
a linear operator `A : D →ₗ[𝕜] E` is dissipative if and only if for every `x ∈ D`, there exists a
duality functional `f ∈ DualitySet 𝕜 x` with `Re (f (A x)) ≤ 0`. -/
theorem isDissipative_iff_exists_dual (A : D →ₗ[𝕜] E) :
    IsDissipative A ↔
      ∀ x : D, ∃ f ∈ DualitySet 𝕜 (x : E), RCLike.re (f (A x)) ≤ 0 := by
  constructor
  · intro hdiss x
    by_cases hx : ‖(x : E)‖ = 0
    · have hx0 : (x : E) = 0 := norm_eq_zero.mp hx
      have hAx0 : A x = 0 := by
        have hxD : x = 0 := Subtype.ext hx0
        rw [hxD, map_zero]
      refine ⟨0, ?_, by simp [hAx0]⟩
      simp [DualitySet, hx0]
    · have hx_pos : 0 < ‖(x : E)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
      let t : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
      let y : ℕ → E := fun n => (x : E) - (t n : 𝕜) • A x
      have ht_pos : ∀ n : ℕ, 0 < t n := fun n => by
        dsimp only [t]
        positivity
      have hy_ge : ∀ n : ℕ, ‖(x : E)‖ ≤ ‖y n‖ := fun n => by
        have hr_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have h1 := hdiss ((n : ℝ) + 1) hr_pos x
        have heq : resolventMap A ((n : ℝ) + 1) x = (((n : ℝ) + 1 : ℝ) : 𝕜) • y n := by
          simp only [resolventMap_apply, y, t, smul_sub, smul_smul]
          rw [← RCLike.ofReal_mul, mul_inv_cancel₀ hr_pos.ne', RCLike.ofReal_one, one_smul]
        rw [heq, norm_smul, RCLike.norm_ofReal, abs_of_pos hr_pos] at h1
        exact le_of_mul_le_mul_left h1 hr_pos
      have hy_ne : ∀ n : ℕ, ‖y n‖ ≠ 0 := fun n =>
        ne_of_gt (lt_of_lt_of_le hx_pos (hy_ge n))
      choose g hg_norm hg_val using fun n => exists_dual_vector 𝕜 (y n) (hy_ne n)
      have hg_re_Ax : ∀ n : ℕ, RCLike.re (g n (A x)) ≤ 0 := fun n => by
        have h1 : ‖(x : E)‖ ≤ RCLike.re (g n (y n)) := by
          rw [hg_val n, RCLike.ofReal_re]
          exact hy_ge n
        have h2 : RCLike.re (g n (y n)) =
            RCLike.re (g n (x : E)) - t n * RCLike.re (g n (A x)) := by
          dsimp only [y]
          rw [map_sub, map_smul, map_sub, smul_eq_mul, RCLike.re_ofReal_mul]
        have h3 : RCLike.re (g n (x : E)) ≤ ‖(x : E)‖ := by
          calc
            RCLike.re (g n (x : E)) ≤ ‖g n (x : E)‖ := RCLike.re_le_norm _
            _ ≤ ‖g n‖ * ‖(x : E)‖ := (g n).le_opNorm (x : E)
            _ = ‖(x : E)‖ := by rw [hg_norm n, one_mul]
        have h4 : t n * RCLike.re (g n (A x)) ≤ 0 := by linarith
        exact nonpos_of_mul_nonpos_right h4 (ht_pos n)
      have ht_tendsto : Tendsto t atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hg_x_tendsto : Tendsto (fun n => g n (x : E)) atTop (𝓝 ((‖(x : E)‖ : ℝ) : 𝕜)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
          (by simpa using (ht_tendsto.const_mul (2 * ‖A x‖)))
        have hdiff1 : g n (x : E) - (‖y n‖ : 𝕜) = (t n : 𝕜) * g n (A x) := by
          have := hg_val n
          dsimp only [y] at this
          rw [map_sub, map_smul, smul_eq_mul] at this
          linear_combination this
        have hnorm1 : ‖g n (x : E) - (‖y n‖ : 𝕜)‖ ≤ t n * ‖A x‖ := by
          rw [hdiff1, norm_mul, RCLike.norm_ofReal, abs_of_pos (ht_pos n)]
          calc
            t n * ‖g n (A x)‖ ≤ t n * (‖g n‖ * ‖A x‖) :=
              mul_le_mul_of_nonneg_left ((g n).le_opNorm (A x)) (ht_pos n).le
            _ = t n * ‖A x‖ := by rw [hg_norm n, one_mul]
        have hnorm2 : ‖((‖y n‖ : ℝ) : 𝕜) - ((‖(x : E)‖ : ℝ) : 𝕜)‖ ≤ t n * ‖A x‖ := by
          rw [← RCLike.ofReal_sub, RCLike.norm_ofReal]
          calc
            |‖y n‖ - ‖(x : E)‖| ≤ ‖y n - (x : E)‖ := abs_norm_sub_norm_le _ _
            _ = ‖-((t n : 𝕜) • A x)‖ := by dsimp only [y]; abel_nf
            _ = t n * ‖A x‖ := by
              rw [norm_neg, norm_smul, RCLike.norm_ofReal, abs_of_pos (ht_pos n)]
        calc
          ‖g n (x : E) - ((‖(x : E)‖ : ℝ) : 𝕜)‖
            = ‖(g n (x : E) - (‖y n‖ : 𝕜)) + ((‖y n‖ : 𝕜) - ((‖(x : E)‖ : ℝ) : 𝕜))‖ := by abel_nf
          _ ≤ ‖g n (x : E) - (‖y n‖ : 𝕜)‖ + ‖(‖y n‖ : 𝕜) - ((‖(x : E)‖ : ℝ) : 𝕜)‖ :=
              norm_add_le _ _
          _ ≤ t n * ‖A x‖ + t n * ‖A x‖ := add_le_add hnorm1 hnorm2
          _ = 2 * ‖A x‖ * t n := by ring
      have hg_Ax_mem : ∀ n : ℕ, g n (A x) ∈ Metric.closedBall (0 : 𝕜) ‖A x‖ := fun n => by
        rw [Metric.mem_closedBall, dist_zero_right]
        calc
          ‖g n (A x)‖ ≤ ‖g n‖ * ‖A x‖ := (g n).le_opNorm (A x)
          _ = ‖A x‖ := by rw [hg_norm n, one_mul]
      obtain ⟨β, _, φ, hφ_mono, hβ_tendsto⟩ :=
        (isCompact_closedBall (0 : 𝕜) ‖A x‖).tendsto_subseq hg_Ax_mem
      have hx_sub : Tendsto (fun n => g (φ n) (x : E)) atTop (𝓝 ((‖(x : E)‖ : ℝ) : 𝕜)) :=
        hg_x_tendsto.comp hφ_mono.tendsto_atTop
      have hβ_re : RCLike.re β ≤ 0 :=
        le_of_tendsto (RCLike.continuous_re.continuousAt.tendsto.comp hβ_tendsto)
          (Eventually.of_forall fun n => hg_re_Ax (φ n))
      let S : Submodule 𝕜 E := Submodule.span 𝕜 {(x : E), A x}
      have hx_mem_S : (x : E) ∈ S := Submodule.subset_span (by simp)
      have hAx_mem_S : A x ∈ S := Submodule.subset_span (by simp)
      have hex_lim : ∀ v : S, ∃ l : 𝕜, Tendsto (fun n => g (φ n) (v : E)) atTop (𝓝 l) := by
        intro v
        obtain ⟨c₁, c₂, hv⟩ := Submodule.mem_span_pair.mp v.2
        refine ⟨c₁ * ((‖(x : E)‖ : ℝ) : 𝕜) + c₂ * β, ?_⟩
        have hfun : (fun n => g (φ n) (v : E)) =
            fun n => c₁ * g (φ n) (x : E) + c₂ * g (φ n) (A x) := by
          funext n
          rw [← hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        rw [hfun]
        exact (hx_sub.const_mul c₁).add (hβ_tendsto.const_mul c₂)
      let Lfun : S → 𝕜 := fun v => limUnder atTop (fun n => g (φ n) (v : E))
      have hL_tendsto : ∀ v : S, Tendsto (fun n => g (φ n) (v : E)) atTop (𝓝 (Lfun v)) := by
        intro v
        obtain ⟨l, hl⟩ := hex_lim v
        simpa only [Lfun, hl.limUnder_eq] using hl
      let Llin : S →ₗ[𝕜] 𝕜 :=
        { toFun := Lfun
          map_add' := fun u v => by
            have h1 := (hL_tendsto u).add (hL_tendsto v)
            have h2 := hL_tendsto (u + v)
            simp only [Submodule.coe_add, map_add] at h2
            exact tendsto_nhds_unique h2 h1
          map_smul' := fun c u => by
            have h1 := (hL_tendsto u).const_mul c
            have h2 := hL_tendsto (c • u)
            simp only [SetLike.val_smul, map_smul, smul_eq_mul, RingHom.id_apply] at h2 ⊢
            exact tendsto_nhds_unique h2 h1 }
      let h₀ : StrongDual 𝕜 S :=
        Llin.mkContinuous 1 fun v => by
          rw [one_mul]
          refine le_of_tendsto (hL_tendsto v).norm (Eventually.of_forall fun n => ?_)
          calc
            ‖g (φ n) (v : E)‖ ≤ ‖g (φ n)‖ * ‖(v : E)‖ := (g (φ n)).le_opNorm (v : E)
            _ = ‖v‖ := by rw [hg_norm (φ n), one_mul]; rfl
      have hh₀_norm : ‖h₀‖ ≤ 1 :=
        Llin.mkContinuous_norm_le zero_le_one _
      have hh₀_x : h₀ ⟨(x : E), hx_mem_S⟩ = ((‖(x : E)‖ : ℝ) : 𝕜) :=
        tendsto_nhds_unique (hL_tendsto ⟨(x : E), hx_mem_S⟩) hx_sub
      have hh₀_Ax : h₀ ⟨A x, hAx_mem_S⟩ = β :=
        tendsto_nhds_unique (hL_tendsto ⟨A x, hAx_mem_S⟩) hβ_tendsto
      obtain ⟨g₀, hg₀_ext, hg₀_norm_eq⟩ := exists_extension_norm_eq S h₀
      have hg₀_x : g₀ (x : E) = ((‖(x : E)‖ : ℝ) : 𝕜) := by
        simpa [hh₀_x] using hg₀_ext ⟨(x : E), hx_mem_S⟩
      have hg₀_Ax : g₀ (A x) = β := by
        simpa [hh₀_Ax] using hg₀_ext ⟨A x, hAx_mem_S⟩
      have hg₀_norm : ‖g₀‖ = 1 := by
        refine le_antisymm (hg₀_norm_eq.le.trans hh₀_norm) ?_
        have h1 : ‖(x : E)‖ ≤ ‖g₀‖ * ‖(x : E)‖ := by
          calc
            ‖(x : E)‖ = ‖((‖(x : E)‖ : ℝ) : 𝕜)‖ := by
              rw [RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
            _ = ‖g₀ (x : E)‖ := by rw [hg₀_x]
            _ ≤ ‖g₀‖ * ‖(x : E)‖ := g₀.le_opNorm (x : E)
        nlinarith
      refine ⟨((‖(x : E)‖ : ℝ) : 𝕜) • g₀, ⟨?_, ?_⟩, ?_⟩
      · rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _), hg₀_norm, mul_one]
      · simp only [smul_apply, smul_eq_mul, hg₀_x]
        rw [← RCLike.ofReal_mul, sq]
      · simp only [smul_apply, smul_eq_mul, hg₀_Ax, RCLike.re_ofReal_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hβ_re
  · intro hdual r hr x
    by_cases hx : ‖(x : E)‖ = 0
    · rw [hx, mul_zero]
      exact norm_nonneg _
    · have hx_pos : 0 < ‖(x : E)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
      obtain ⟨f, ⟨hf_norm, hf_val⟩, hf_re⟩ := hdual x
      have h1 : r * ‖(x : E)‖ ^ 2 ≤ ‖(x : E)‖ * ‖resolventMap A r x‖ := by
        calc
          r * ‖(x : E)‖ ^ 2
            = r * RCLike.re (f (x : E)) := by rw [hf_val, RCLike.ofReal_re]
          _ ≤ r * RCLike.re (f (x : E)) - RCLike.re (f (A x)) := by linarith
          _ = RCLike.re (f (resolventMap A r x)) := by
              simp only [resolventMap_apply, map_sub, map_smul, smul_eq_mul, RCLike.re_ofReal_mul]
          _ ≤ ‖f (resolventMap A r x)‖ := RCLike.re_le_norm _
          _ ≤ ‖f‖ * ‖resolventMap A r x‖ := f.le_opNorm _
          _ = ‖(x : E)‖ * ‖resolventMap A r x‖ := by rw [hf_norm]
      have h2 : ‖(x : E)‖ * (r * ‖(x : E)‖) ≤ ‖(x : E)‖ * ‖resolventMap A r x‖ := by
        linarith [sq (‖(x : E)‖)]
      exact le_of_mul_le_mul_left h2 hx_pos

end Dissipative

section RangeInvarianceAndMDissipative

variable {𝕜 : Type*} {E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {D : Submodule 𝕜 E}

/-- An operator `A : D →ₗ[𝕜] E` is *m-dissipative* if it is dissipative and `r I - A` is
surjective for every `r > 0`. -/
def IsMDissipative (A : D →ₗ[𝕜] E) : Prop :=
  IsDissipative A ∧ ∀ r : ℝ, 0 < r → Function.Surjective (resolventMap A r)

/-- If `A` is dissipative and `r₀ I - A` is surjective for some `r₀ > 0`, then `A` is closed. -/
theorem isClosed_of_isDissipative_surjective (A : D →ₗ[𝕜] E)
    (hdiss : IsDissipative A) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hsurj : Function.Surjective (resolventMap A r₀)) :
    (⟨D, A⟩ : E →ₗ.[𝕜] E).IsClosed :=
  isClosed_of_resolvent A hr₀ ⟨hdiss.injective_resolventMap hr₀, hsurj⟩ (hdiss r₀ hr₀)

/-- Every m-dissipative operator is closed. -/
theorem IsMDissipative.isClosed {A : D →ₗ[𝕜] E} (h : IsMDissipative A) :
    (⟨D, A⟩ : E →ₗ.[𝕜] E).IsClosed :=
  isClosed_of_isDissipative_surjective A h.1 zero_lt_one (h.2 1 zero_lt_one)

/-- Local perturbation of surjectivity for dissipative operators via Neumann series:
if `A` is dissipative on a Banach space `E`, `s > 0`, `s I - A` is surjective, and `|s - r| < s`,
then `r I - A` is surjective. -/
theorem surjective_resolventMap_of_near [CompleteSpace E] (A : D →ₗ[𝕜] E)
    (hdiss : IsDissipative A) {s r : ℝ} (hs : 0 < s)
    (hsurj : Function.Surjective (resolventMap A s)) (hnear : |s - r| < s) :
    Function.Surjective (resolventMap A r) := by
  have hbij : Function.Bijective (resolventMap A s) :=
    ⟨hdiss.injective_resolventMap hs, hsurj⟩
  let R : E →L[𝕜] E := singleResolvent A hs hbij (hdiss s hs)
  have hR_norm : ‖R‖ ≤ s⁻¹ := opNorm_singleResolvent_le A hs hbij (hdiss s hs)
  let X : E →L[𝕜] E := ((s - r : ℝ) : 𝕜) • R
  have hX_norm : ‖X‖ < 1 := by
    calc
      ‖X‖ = |s - r| * ‖R‖ := by rw [norm_smul, RCLike.norm_ofReal]
      _ ≤ |s - r| * s⁻¹ := mul_le_mul_of_nonneg_left hR_norm (abs_nonneg _)
      _ < s * s⁻¹ := mul_lt_mul_of_pos_right hnear (inv_pos.mpr hs)
      _ = 1 := mul_inv_cancel₀ hs.ne'
  let u : (E →L[𝕜] E)ˣ := Units.oneSub X hX_norm
  intro y
  let z : E := (↑u⁻¹ : E →L[𝕜] E) y
  refine ⟨⟨R z, singleResolvent_mem A hs hbij (hdiss s hs) z⟩, ?_⟩
  have hres_s : resolventMap A s ⟨R z, singleResolvent_mem A hs hbij (hdiss s hs) z⟩ = z :=
    resolventMap_singleResolvent A hs hbij (hdiss s hs) z
  have hdiff : resolventMap A r ⟨R z, singleResolvent_mem A hs hbij (hdiss s hs) z⟩ =
      resolventMap A s ⟨R z, singleResolvent_mem A hs hbij (hdiss s hs) z⟩ - X z := by
    simp only [resolventMap_apply, X, smul_apply]
    rw [RCLike.ofReal_sub, sub_smul]
    abel
  rw [hdiff, hres_s]
  have hu_apply : (1 - X) z = y := by
    have h1 : (u : E →L[𝕜] E) = 1 - X := Units.val_oneSub X hX_norm
    rw [← h1]
    dsimp only [z]
    have hmul : (u : E →L[𝕜] E) * (↑u⁻¹ : E →L[𝕜] E) = 1 := u.mul_inv
    calc
      (u : E →L[𝕜] E) ((↑u⁻¹ : E →L[𝕜] E) y)
        = ((u : E →L[𝕜] E) * (↑u⁻¹ : E →L[𝕜] E)) y := rfl
      _ = (1 : E →L[𝕜] E) y := by rw [hmul]
      _ = y := rfl
  simpa [sub_apply] using hu_apply

/-- **Range invariance for dissipative operators** (Pazy, Theorem 1.4.3 / Lemma 1.4.1):
if `A` is dissipative on a Banach space `E` and `r₀ I - A` is surjective for a single `r₀ > 0`,
then `r I - A` is surjective (hence bijective) for every `r > 0`. -/
theorem surjective_resolventMap_of_exists [CompleteSpace E] (A : D →ₗ[𝕜] E)
    (hdiss : IsDissipative A) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hsurj₀ : Function.Surjective (resolventMap A r₀)) :
    ∀ r : ℝ, 0 < r → Function.Surjective (resolventMap A r) := by
  have hup : ∀ n : ℕ, Function.Surjective (resolventMap A ((3 / 2 : ℝ) ^ n * r₀)) := by
    intro n
    induction n with
    | zero => simpa using hsurj₀
    | succ k ih =>
      have hs : 0 < (3 / 2 : ℝ) ^ k * r₀ := by positivity
      have hnear : |(3 / 2 : ℝ) ^ k * r₀ - (3 / 2 : ℝ) ^ (k + 1) * r₀| <
          (3 / 2 : ℝ) ^ k * r₀ := by
        have hval : (3 / 2 : ℝ) ^ k * r₀ - (3 / 2 : ℝ) ^ (k + 1) * r₀ =
            -((1 / 2 : ℝ) * ((3 / 2 : ℝ) ^ k * r₀)) := by
          rw [pow_succ]
          ring
        rw [hval, abs_neg, abs_of_pos (by positivity)]
        linarith
      exact surjective_resolventMap_of_near A hdiss hs ih hnear
  have hdown : ∀ n : ℕ, Function.Surjective (resolventMap A ((2 / 3 : ℝ) ^ n * r₀)) := by
    intro n
    induction n with
    | zero => simpa using hsurj₀
    | succ k ih =>
      have hs : 0 < (2 / 3 : ℝ) ^ k * r₀ := by positivity
      have hnear : |(2 / 3 : ℝ) ^ k * r₀ - (2 / 3 : ℝ) ^ (k + 1) * r₀| <
          (2 / 3 : ℝ) ^ k * r₀ := by
        have hval : (2 / 3 : ℝ) ^ k * r₀ - (2 / 3 : ℝ) ^ (k + 1) * r₀ =
            (1 / 3 : ℝ) * ((2 / 3 : ℝ) ^ k * r₀) := by
          rw [pow_succ]
          ring
        rw [hval, abs_of_pos (by positivity)]
        linarith
      exact surjective_resolventMap_of_near A hdiss hs ih hnear
  intro r hr
  by_cases hle : r₀ ≤ r
  · have hex : ∃ n : ℕ, r < (3 / 2 : ℝ) ^ n * r₀ := by
      have htend : Tendsto (fun n : ℕ => (3 / 2 : ℝ) ^ n * r₀) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3 / 2)).atTop_mul_const hr₀
      exact (tendsto_atTop.mp htend (r + 1)).exists.imp fun n hn => by linarith
    classical
    let N := Nat.find hex
    have hN : r < (3 / 2 : ℝ) ^ N * r₀ := Nat.find_spec hex
    have hN_ne : N ≠ 0 := by
      intro h0
      rw [h0, pow_zero, one_mul] at hN
      linarith
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hN_ne
    have hm_le : (3 / 2 : ℝ) ^ m * r₀ ≤ r := by
      have hnot := Nat.find_min hex (m := m) (by omega)
      linarith
    rw [hm] at hN
    have hs : 0 < (3 / 2 : ℝ) ^ m * r₀ := by positivity
    have hnear : |(3 / 2 : ℝ) ^ m * r₀ - r| < (3 / 2 : ℝ) ^ m * r₀ := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hm_le)]
      rw [pow_succ] at hN
      linarith
    exact surjective_resolventMap_of_near A hdiss hs (hup m) hnear
  · push Not at hle
    have hex : ∃ n : ℕ, (2 / 3 : ℝ) ^ n * r₀ < r := by
      have htend : Tendsto (fun n : ℕ => (2 / 3 : ℝ) ^ n * r₀) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1)).mul_const r₀
      exact ((tendsto_order.mp htend).2 r hr).exists
    classical
    let N := Nat.find hex
    have hN : (2 / 3 : ℝ) ^ N * r₀ < r := Nat.find_spec hex
    have hN_ne : N ≠ 0 := by
      intro h0
      rw [h0, pow_zero, one_mul] at hN
      linarith
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hN_ne
    have hm_ge : r ≤ (2 / 3 : ℝ) ^ m * r₀ := by
      have hnot := Nat.find_min hex (m := m) (by omega)
      linarith
    rw [hm] at hN
    have hs : 0 < (2 / 3 : ℝ) ^ m * r₀ := by positivity
    have hnear : |(2 / 3 : ℝ) ^ m * r₀ - r| < (2 / 3 : ℝ) ^ m * r₀ := by
      rw [abs_of_nonneg (sub_nonneg.mpr hm_ge)]
      rw [pow_succ] at hN
      linarith
    exact surjective_resolventMap_of_near A hdiss hs (hdown m) hnear

/-- On a Banach space, an operator `A` is m-dissipative if and only if it is dissipative and
`r₀ I - A` is surjective for some `r₀ > 0`. -/
theorem isMDissipative_iff_exists_surjective [CompleteSpace E] (A : D →ₗ[𝕜] E) :
    IsMDissipative A ↔
      IsDissipative A ∧ ∃ r₀ : ℝ, 0 < r₀ ∧ Function.Surjective (resolventMap A r₀) := by
  constructor
  · intro ⟨hdiss, hsurj⟩
    exact ⟨hdiss, 1, zero_lt_one, hsurj 1 zero_lt_one⟩
  · intro ⟨hdiss, r₀, hr₀, hsurj₀⟩
    exact ⟨hdiss, surjective_resolventMap_of_exists A hdiss hr₀ hsurj₀⟩

end RangeInvarianceAndMDissipative

section LumerPhillipsTheorems

variable {𝕜 : Type*} {E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
variable {D : Submodule 𝕜 E} (A : D →ₗ[𝕜] E)

/-- **Lumer–Phillips Generation Theorem (existence and uniqueness)** (Pazy, Theorem 1.4.3;
Engel–Nagel, Theorem II.3.15):
if `A : D →ₗ[𝕜] E` is densely defined, dissipative, and `r₀ I - A` is surjective for some
`r₀ > 0`, then there exists a unique `C₀`-semigroup of contractions `T` whose infinitesimal
generator is `A`. -/
theorem lumerPhillips_exists_unique
    (hdense : Dense (D : Set E))
    (hdiss : IsDissipative A)
    (hsurj : ∃ r₀ : ℝ, 0 < r₀ ∧ Function.Surjective (resolventMap A r₀)) :
    ∃! T : C0ContractionSemigroup 𝕜 E, IsGenerator A T := by
  obtain ⟨r₀, hr₀, hsurj₀⟩ := hsurj
  have hall_surj := surjective_resolventMap_of_exists A hdiss hr₀ hsurj₀
  have hres : ∀ r : ℝ, 0 < r → Function.Bijective (resolventMap A r) :=
    fun r hr => ⟨hdiss.injective_resolventMap hr, hall_surj r hr⟩
  exact hilleYosida_exists_unique A hdense hres hdiss

/-- **Lumer–Phillips Generation Theorem (iff for densely defined operators)** (Pazy, Theorem 1.4.3;
Engel–Nagel, Theorem II.3.15):
a densely defined linear operator `A : D →ₗ[𝕜] E` on a Banach space `E` is the infinitesimal
generator of a `C₀`-semigroup of contractions on `E` **if and only if** `A` is dissipative and
`r₀ I - A` is surjective for some `r₀ > 0`. -/
theorem lumerPhillips_iff (hdense : Dense (D : Set E)) :
    (∃ T : C0ContractionSemigroup 𝕜 E, IsGenerator A T) ↔
      IsDissipative A ∧ ∃ r₀ : ℝ, 0 < r₀ ∧ Function.Surjective (resolventMap A r₀) := by
  constructor
  · intro hgen
    obtain ⟨_, _, hrb⟩ := (hilleYosida_iff A).mp hgen
    exact ⟨fun r hr => (hrb r hr).2, 1, zero_lt_one, (hrb 1 zero_lt_one).1.2⟩
  · intro ⟨hdiss, hsurj⟩
    obtain ⟨T, hT, _⟩ := lumerPhillips_exists_unique A hdense hdiss hsurj
    exact ⟨T, hT⟩

/-- **Lumer–Phillips Generation Theorem (full iff characterization)**:
an unbounded linear operator `A : D →ₗ[𝕜] E` on a Banach space `E` is the infinitesimal generator
of a `C₀`-semigroup of contractions on `E` **if and only if** `D` is dense in `E`, `A` is
dissipative, and `r₀ I - A` is surjective for some `r₀ > 0`. -/
theorem lumerPhillips_iff' :
    (∃ T : C0ContractionSemigroup 𝕜 E, IsGenerator A T) ↔
      Dense (D : Set E) ∧ IsDissipative A ∧
        ∃ r₀ : ℝ, 0 < r₀ ∧ Function.Surjective (resolventMap A r₀) := by
  constructor
  · intro hgen
    obtain ⟨hdense, _, hrb⟩ := (hilleYosida_iff A).mp hgen
    exact ⟨hdense, fun r hr => (hrb r hr).2, 1, zero_lt_one, (hrb 1 zero_lt_one).1.2⟩
  · intro ⟨hdense, hdiss, hsurj⟩
    exact (lumerPhillips_iff A hdense).mpr ⟨hdiss, hsurj⟩

/-- **Lumer–Phillips Theorem via m-dissipativity**:
`A : D →ₗ[𝕜] E` generates a `C₀`-semigroup of contractions on `E` **if and only if** `D` is dense
in `E` and `A` is m-dissipative. -/
theorem lumerPhillips_iff_mDissipative :
    (∃ T : C0ContractionSemigroup 𝕜 E, IsGenerator A T) ↔
      Dense (D : Set E) ∧ IsMDissipative A := by
  rw [lumerPhillips_iff', isMDissipative_iff_exists_surjective]

end LumerPhillipsTheorems

section HilbertSpace

variable {𝕜 : Type*} {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- **Dissipativity on inner product / Hilbert spaces**:
a linear operator `A : D →ₗ[𝕜] H` is dissipative if and only if `Re ⟪A x, x⟫ ≤ 0` for every
`x ∈ D`. -/
theorem isDissipative_iff_inner_re_nonpos {D : Submodule 𝕜 H} (A : D →ₗ[𝕜] H) :
    IsDissipative A ↔ ∀ x : D, RCLike.re (inner 𝕜 (A x) (x : H)) ≤ 0 := by
  have hexpand : ∀ (r : ℝ) (x : D),
      ‖resolventMap A r x‖ ^ 2 =
        (r * ‖(x : H)‖) ^ 2 - 2 * r * RCLike.re (inner 𝕜 (A x) (x : H)) + ‖A x‖ ^ 2 := by
    intro r x
    rw [resolventMap_apply, norm_sub_sq (𝕜 := 𝕜), norm_smul, RCLike.norm_ofReal,
      inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul, inner_re_symm]
    rw [mul_pow, sq_abs]
    ring
  constructor
  · intro hdiss x
    by_contra hpos
    push Not at hpos
    let r : ℝ := (‖A x‖ ^ 2 + 1) / (2 * RCLike.re (inner 𝕜 (A x) (x : H)))
    have hr : 0 < r := by positivity
    have h1 := hdiss r hr x
    have hsq : (r * ‖(x : H)‖) ^ 2 ≤ ‖resolventMap A r x‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    rw [hexpand r x] at hsq
    have hr_mul : 2 * r * RCLike.re (inner 𝕜 (A x) (x : H)) = ‖A x‖ ^ 2 + 1 := by
      dsimp only [r]
      field_simp [hpos.ne']
    linarith
  · intro hre r hr x
    have hsq : (r * ‖(x : H)‖) ^ 2 ≤ ‖resolventMap A r x‖ ^ 2 := by
      rw [hexpand r x]
      have hterm : 2 * r * RCLike.re (inner 𝕜 (A x) (x : H)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (hre x)
      have hAx : 0 ≤ ‖A x‖ ^ 2 := sq_nonneg _
      linarith
    have habs := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (norm_nonneg _)] at habs

/-- **Lumer–Phillips Theorem on Hilbert spaces**:
an unbounded linear operator `A : D →ₗ[𝕜] H` on a Hilbert space `H` is the infinitesimal generator
of a `C₀`-semigroup of contractions on `H` **if and only if** `D` is dense in `H`,
`Re ⟪A x, x⟫ ≤ 0` for all `x ∈ D`, and `r₀ I - A` is surjective for some `r₀ > 0`. -/
theorem lumerPhillips_hilbert_iff [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H] [CompleteSpace H]
    {D : Submodule 𝕜 H} (A : D →ₗ[𝕜] H) :
    (∃ T : C0ContractionSemigroup 𝕜 H, IsGenerator A T) ↔
      Dense (D : Set H) ∧ (∀ x : D, RCLike.re (inner 𝕜 (A x) (x : H)) ≤ 0) ∧
        ∃ r₀ : ℝ, 0 < r₀ ∧ Function.Surjective (resolventMap A r₀) := by
  rw [lumerPhillips_iff', isDissipative_iff_inner_re_nonpos]

end HilbertSpace

end TruthMines.Core.Analysis.C0Semigroup
