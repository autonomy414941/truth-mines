import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TruthMines.PlanarJacobianCremona.ArbitraryCremonaExclusion

/-!
# Infinite-Center (Case B2) 2D Cremona Exclusions and Full Two-Sided Conic Resolution

In `ArbitraryCremonaExclusion.lean`, we eliminated all compositions `F = Ψ ∘ T ∘ Φ` around a
general non-collinear planar tangent sweep `T(γ, w) = (p(w) + γ u(w), q(w) + γ v(w))` whenever the
arbitrary-depth pre-Cremona transformation `Φ ∈ Cr₂(K)` (`φ : K(γ, w) ≃ₐ[K] K(x, y)`) has **finite**
`γ`-adic center on `𝔸²_K` (`0 ≤ ν_φ(x)` and `0 ≤ ν_φ(y)`), leaving the **infinite-center regime
(Case B2: `min(ν_φ(x), ν_φ(y)) < 0`, where `Φ⁻¹` sends the envelope `γ = 0` to infinity)**.

In this module we break through the infinite-center Case B2 barrier across two broad fronts over
**every** characteristic-zero field `K` (without requiring algebraic closure):

## Main Theorems

1. **Strict Degree Dominance, Unconditional Finite Extension Degree & Upper Bound**
   (`natDegree_sub_mul_gt_max_of_wronskian`,
    `module_finite_and_finrank_map_sweepSubfield_le`,
    `arbitrary_twoSided_cremona_finrank_bounds`):
   For every non-collinear polynomial curve `(p, q)` (`p' q'' ≠ q' p''`) and every nonzero
   tangent-parallel velocity `(u, v)` (`p' v = q' u`, `u ≠ 0`):
   - `max (deg u) (deg v) < deg (v p - u q)`,
   - for **every** arbitrary-depth `φ ∈ Cr₂(K)` (with **no** center restriction, including all
     infinite-center Case B2 maps!), `K(x, y)` is unconditionally a finite algebraic extension of
     `φ(K(T₁, T₂))` of degree `3 ≤ [K(x, y) : φ(K(T₁, T₂))] ≤ deg (v p - u q)` whenever a planar
     Keller pair generates `φ(K(T₁, T₂))`.

2. **Complete Two-Sided Arbitrary-Depth Cremona Resolution for All Quadratic / Conic Curves**
   (`speyer_conic_arbitrary_twoSided_cremona_exclusion`):
   For **every** non-collinear polynomial plane curve `(p, q)` with `deg p ≤ 2` and `deg q ≤ 2`
   (every parabola and conic parametrization in `𝔸²_K`), **every** arbitrary-depth pre-Cremona
   `φ ∈ Cr₂(K)` (**including all infinite-center Case B2 maps!**), and **every** arbitrary-depth
   birational post-Cremona `Ψ ∈ Cr₂(K)` (`kellerSubfield F₁ F₂ = φ(K(T₁, T₂))`), `(F₁, F₂)` is
   **never** a planar Keller pair (`¬ IsPlanarKellerPair F₁ F₂`).

3. **Unconditional Arbitrary-Depth Pre-Cremona (Including All Infinite-Center Case B2!) ×
   Arbitrary-Depth Post-Automorphism Exclusion for All Curves of All Degrees**
   (`not_isPlanarKellerPair_of_rational_sweep`,
    `not_isPlanarKellerPair_of_arbitrary_preRational_postAutomorphism`,
    `not_isPlanarKellerPair_of_arbitrary_preCremona_postAutomorphism`,
    `speyer_canonical_arbitrary_preCremona_postAutomorphism_exclusion`):
   For **every** non-collinear polynomial curve `(p, q)` of **any** degree, **every** nonzero
   tangent-parallel velocity `(u, v)`, **any** rational functions `Γ, W ∈ K(x, y)` whatsoever (in
   particular, **every** arbitrary-depth `Φ ∈ Cr₂(K)` with **zero center restriction — eliminating
   100% of infinite-center Case B2!**), and **every** arbitrary-depth polynomial automorphism
   `Ψ ∈ Aut(𝔸²_K)`, the composite `F = Ψ(T₁(Γ, W), T₂(Γ, W))` can **never** land in `K[x, y]²`
   as a planar Keller pair — even for singular curves (such as `(w², w³)`) where `u, v` share roots
   so `Γ` is not a priori integral over `K[T₁, T₂]`.

4. **Direct Two-Sided Cremona Group Composition (`Φ, Ψ ∈ Cr₂(K)`) & Case B2 Non-Vacuity Witness**
   (`sweepFieldEmbedding`, `kellerSubfield_eq_map_sweepSubfield_of_twoSided_cremona`,
    `arbitrary_twoSided_cremona_exact_finrank_bounds`,
    `not_isPlanarKellerPair_of_conic_arbitrary_twoSided_cremona`,
    `not_isPlanarKellerPair_of_finiteCenter_arbitrary_twoSided_cremona`,
    `infiniteCenterCremona_caseB2_witness`):
   Canonical lifting of `T` to `K(X₀, X₁) →ₐ[K] K(γ, w)`, proving `K(F₁, F₂) = φ(K(T₁, T₂))` for
   all `φ, Ψ ∈ Cr₂(K)` without auxiliary subfield hypotheses, plus an explicit Case B2 witness
   `infiniteCenterCremona` with `ν_φ(y) = -1 < 0`.
-/

set_option autoImplicit false

namespace TruthMines.PlanarJacobianCremona

open MvPolynomial TruthMines.JacobianConjecture

section DegreeDominanceAndTwoSidedConicExclusion

variable {K : Type*} [Field K] [CharZero K]

/-- In characteristic zero, every polynomial `f` with `f.derivative ≠ 0` has `1 ≤ f.natDegree`,
`f.derivative.natDegree = f.natDegree - 1`, and
`f.derivative.leadingCoeff = f.leadingCoeff * (f.natDegree : K)`. -/
theorem natDegree_and_leadingCoeff_derivative_of_ne_zero {f : Polynomial K}
    (hf' : f.derivative ≠ 0) :
    1 ≤ f.natDegree ∧
      f.derivative.natDegree = f.natDegree - 1 ∧
      f.derivative.leadingCoeff = f.leadingCoeff * (f.natDegree : K) := by
  have hf_ne : f ≠ 0 := fun h0 => hf' (by simp [h0])
  have hd_pos : 1 ≤ f.natDegree := by
    by_contra hlt
    have h0 : f.natDegree = 0 := by omega
    exact hf' (by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C])
  have hcoeff_top : f.derivative.coeff (f.natDegree - 1) =
      f.leadingCoeff * (f.natDegree : K) := by
    rw [Polynomial.coeff_derivative]
    have h1 : f.natDegree - 1 + 1 = f.natDegree := by omega
    rw [h1]
    have hcast : ((f.natDegree - 1 : ℕ) : K) + 1 = (f.natDegree : K) := by
      exact_mod_cast h1
    rw [hcast]
    rfl
  have htop_ne : f.derivative.coeff (f.natDegree - 1) ≠ 0 := by
    rw [hcoeff_top]
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hf_ne)
      (by exact_mod_cast (show f.natDegree ≠ 0 by omega))
  have hdeg_eq : f.derivative.natDegree = f.natDegree - 1 := by
    apply le_antisymm
    · exact Polynomial.natDegree_derivative_le f
    · exact Polynomial.le_natDegree_of_ne_zero htop_ne
  refine ⟨hd_pos, hdeg_eq, ?_⟩
  unfold Polynomial.leadingCoeff at hcoeff_top ⊢
  rw [hdeg_eq, hcoeff_top]

/-- **Strict Degree Dominance Theorem**:
for every non-collinear polynomial curve `(p, q)` (`p' q'' ≠ q' p''`) and every nonzero
tangent-parallel velocity `(u, v)` (`p' v = q' u`, `u ≠ 0`) over a characteristic-zero field `K`,
`v * p - u * q ≠ 0` and `max u.natDegree v.natDegree < (v * p - u * q).natDegree`. -/
theorem natDegree_sub_mul_gt_max_of_wronskian {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0) :
    v * p - u * q ≠ 0 ∧
      max u.natDegree v.natDegree < (v * p - u * q).natDegree := by
  have hp' : p.derivative ≠ 0 := fun h0 => hwr (by simp [h0])
  have hq' : q.derivative ≠ 0 := fun h0 => hwr (by simp [h0])
  have hv : v ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hpar
    exact mul_ne_zero hq' hu hpar.symm
  have hneq_case : ∀ {p₁ q₁ u₁ v₁ : Polynomial K},
      p₁.derivative ≠ 0 → q₁.derivative ≠ 0 → u₁ ≠ 0 → v₁ ≠ 0 →
      p₁.derivative * v₁ = q₁.derivative * u₁ →
      p₁.natDegree ≠ q₁.natDegree →
      v₁ * p₁ - u₁ * q₁ ≠ 0 ∧
        (v₁ * p₁ - u₁ * q₁).natDegree = v₁.natDegree + p₁.natDegree ∧
        max u₁.natDegree v₁.natDegree < (v₁ * p₁ - u₁ * q₁).natDegree := by
    intro p₁ q₁ u₁ v₁ hp₁' hq₁' hu₁ hv₁ hpar₁ hdeg_ne
    have hp₁_ne : p₁ ≠ 0 := fun h0 => hp₁' (by simp [h0])
    have hq₁_ne : q₁ ≠ 0 := fun h0 => hq₁' (by simp [h0])
    obtain ⟨hdp₁, hdeg_p₁', hlc_p₁'⟩ := natDegree_and_leadingCoeff_derivative_of_ne_zero hp₁'
    obtain ⟨hdq₁, hdeg_q₁', hlc_q₁'⟩ := natDegree_and_leadingCoeff_derivative_of_ne_zero hq₁'
    have hdeg_par := congrArg Polynomial.natDegree hpar₁
    rw [Polynomial.natDegree_mul hp₁' hv₁, Polynomial.natDegree_mul hq₁' hu₁,
      hdeg_p₁', hdeg_q₁'] at hdeg_par
    have hM_eq : v₁.natDegree + p₁.natDegree = u₁.natDegree + q₁.natDegree := by omega
    let M := v₁.natDegree + p₁.natDegree
    have hlc_par := congrArg Polynomial.leadingCoeff hpar₁
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul, hlc_p₁', hlc_q₁'] at hlc_par
    have hcoeffM : (v₁ * p₁ - u₁ * q₁).coeff M ≠ 0 := by
      rw [Polynomial.coeff_sub]
      have hc1 : (v₁ * p₁).coeff M = v₁.leadingCoeff * p₁.leadingCoeff :=
        Polynomial.coeff_mul_degree_add_degree v₁ p₁
      have hc2 : (u₁ * q₁).coeff M = u₁.leadingCoeff * q₁.leadingCoeff := by
        dsimp [M]
        rw [hM_eq]
        exact Polynomial.coeff_mul_degree_add_degree u₁ q₁
      rw [hc1, hc2]
      intro hsub0
      have hmul_p : (p₁.natDegree : K) *
          (v₁.leadingCoeff * p₁.leadingCoeff - u₁.leadingCoeff * q₁.leadingCoeff) =
          ((q₁.natDegree : K) - (p₁.natDegree : K)) *
            (u₁.leadingCoeff * q₁.leadingCoeff) := by
        linear_combination hlc_par
      rw [hsub0, mul_zero] at hmul_p
      have hdiff_ne : (q₁.natDegree : K) - (p₁.natDegree : K) ≠ 0 := by
        intro h0
        have heqK : (q₁.natDegree : K) = (p₁.natDegree : K) := sub_eq_zero.mp h0
        exact hdeg_ne (Nat.cast_injective heqK).symm
      exact mul_ne_zero hdiff_ne
        (mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hu₁)
          (Polynomial.leadingCoeff_ne_zero.mpr hq₁_ne))
        hmul_p.symm
    have hne : v₁ * p₁ - u₁ * q₁ ≠ 0 := fun h0 => hcoeffM (by simp [h0])
    have hle_M : (v₁ * p₁ - u₁ * q₁).natDegree ≤ M := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
      · rw [Polynomial.natDegree_mul hv₁ hp₁_ne]
      · rw [Polynomial.natDegree_mul hu₁ hq₁_ne, ← hM_eq]
    have hge_M : M ≤ (v₁ * p₁ - u₁ * q₁).natDegree :=
      Polynomial.le_natDegree_of_ne_zero hcoeffM
    have hdeg_final : (v₁ * p₁ - u₁ * q₁).natDegree = M := le_antisymm hle_M hge_M
    refine ⟨hne, hdeg_final, ?_⟩
    rw [hdeg_final]
    dsimp [M]
    omega
  by_cases hdeg : p.natDegree ≠ q.natDegree
  · obtain ⟨hne, _, hlt⟩ := hneq_case hp' hq' hu hv hpar hdeg
    exact ⟨hne, hlt⟩
  · push Not at hdeg
    have hp_ne : p ≠ 0 := fun h0 => hp' (by simp [h0])
    have hq_ne : q ≠ 0 := fun h0 => hq' (by simp [h0])
    obtain ⟨hdp, hdeg_p', _⟩ := natDegree_and_leadingCoeff_derivative_of_ne_zero hp'
    obtain ⟨_, hdeg_q', _⟩ := natDegree_and_leadingCoeff_derivative_of_ne_zero hq'
    have hdeg_uv : u.natDegree = v.natDegree := by
      have hd := congrArg Polynomial.natDegree hpar
      rw [Polynomial.natDegree_mul hp' hv, Polynomial.natDegree_mul hq' hu,
        hdeg_p', hdeg_q', hdeg] at hd
      omega
    let α : K := q.leadingCoeff / p.leadingCoeff
    have hα_ne : α ≠ 0 := div_ne_zero
      (Polynomial.leadingCoeff_ne_zero.mpr hq_ne)
      (Polynomial.leadingCoeff_ne_zero.mpr hp_ne)
    let q₁ : Polynomial K := q - Polynomial.C α * p
    let v₁ : Polynomial K := v - Polynomial.C α * u
    have hq₁' : q₁.derivative ≠ 0 := by
      intro h0
      dsimp [q₁] at h0
      rw [Polynomial.derivative_sub, Polynomial.derivative_C_mul] at h0
      have hqp : q.derivative = Polynomial.C α * p.derivative := sub_eq_zero.mp h0
      have hqp2 : q.derivative.derivative = Polynomial.C α * p.derivative.derivative := by
        rw [hqp, Polynomial.derivative_C_mul]
      apply hwr
      rw [hqp2, hqp]
      ring
    have hq₁_ne : q₁ ≠ 0 := fun h0 => hq₁' (by simp [h0])
    have hpar₁ : p.derivative * v₁ = q₁.derivative * u := by
      dsimp [q₁, v₁]
      rw [Polynomial.derivative_sub, Polynomial.derivative_C_mul]
      linear_combination hpar
    have hv₁_ne : v₁ ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hpar₁
      exact mul_ne_zero hq₁' hu hpar₁.symm
    have hq₁_lt : q₁.natDegree < p.natDegree := by
      have hle : q₁.natDegree ≤ max q.natDegree (Polynomial.C α * p).natDegree :=
        Polynomial.natDegree_sub_le q (Polynomial.C α * p)
      rw [Polynomial.natDegree_C_mul hα_ne, ← hdeg, max_self] at hle
      by_contra hnot_lt
      have heq : q₁.natDegree = p.natDegree := by omega
      have hcoeff : q₁.coeff p.natDegree = 0 := by
        dsimp [q₁]
        rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        have h1 : q.coeff p.natDegree = q.leadingCoeff := by rw [hdeg]; rfl
        have h2 : p.coeff p.natDegree = p.leadingCoeff := rfl
        rw [h1, h2]
        dsimp [α]
        rw [div_mul_cancel₀ _ (Polynomial.leadingCoeff_ne_zero.mpr hp_ne), sub_self]
      rw [← heq] at hcoeff
      exact Polynomial.leadingCoeff_ne_zero.mpr hq₁_ne hcoeff
    have hv₁_le : v₁.natDegree ≤ u.natDegree := by
      obtain ⟨_, hdeg_q₁', _⟩ := natDegree_and_leadingCoeff_derivative_of_ne_zero hq₁'
      have hd₁ := congrArg Polynomial.natDegree hpar₁
      rw [Polynomial.natDegree_mul hp' hv₁_ne, Polynomial.natDegree_mul hq₁' hu,
        hdeg_p', hdeg_q₁'] at hd₁
      omega
    have hid : v₁ * p - u * q₁ = v * p - u * q := by
      dsimp [q₁, v₁]
      ring
    obtain ⟨hne₁, _, hlt₁⟩ := hneq_case hp' hq₁' hu hv₁_ne hpar₁ (Nat.ne_of_gt hq₁_lt)
    rw [hid] at hne₁ hlt₁
    refine ⟨hne₁, ?_⟩
    have hmax_eq : max u.natDegree v.natDegree = max u.natDegree v₁.natDegree := by
      rw [← hdeg_uv, max_self, max_eq_left hv₁_le]
    rwa [hmax_eq]

/-- **Unconditional Finite Extension & Upper Degree Bound for Arbitrary-Depth Cremona Sweeps**:
for **every** non-collinear polynomial curve `(p, q)`, **every** nonzero tangent-parallel velocity
`(u, v)`, and **every** arbitrary-depth birational transformation `φ ∈ Cr₂(K)` (with **no** center
assumption — including all infinite-center Case B2 transformations!), `K(x, y)` is a finite
extension of `φ(tangentSweepSubfield p q u v)` of degree at most `(v * p - u * q).natDegree`. -/
theorem module_finite_and_finrank_map_sweepSubfield_le {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K)) :
    let S' := (tangentSweepSubfield p q u v).map φ.toRingHom
    Module.Finite S' (FractionRing (MvPolynomial (Fin 2) K)) ∧
      Module.finrank S' (FractionRing (MvPolynomial (Fin 2) K)) ≤
        (v * p - u * q).natDegree := by
  classical
  let E := FractionRing (MvPolynomial (Fin 2) K)
  let am := algebraMap (MvPolynomial (Fin 2) K) E
  let hinjM := IsFractionRing.injective (MvPolynomial (Fin 2) K) E
  let S' := (tangentSweepSubfield p q u v).map φ.toRingHom
  obtain ⟨hS_ne, hmax_lt⟩ := natDegree_sub_mul_gt_max_of_wronskian hwr hpar hu
  let Spoly := v * p - u * q
  let m := Spoly.natDegree
  have hm_pos : 1 ≤ m := by dsimp [m, Spoly]; omega
  let W_E : E := φ (am (X 1))
  let Γ_E : E := φ (am (X 0))
  let T₁_E : E := φ (am (sweepT₁ p u))
  let T₂_E : E := φ (am (sweepT₂ q v))
  have hT₁_mem : T₁_E ∈ S' := by
    refine Subfield.mem_map.mpr ⟨am (sweepT₁ p u), ?_, rfl⟩
    refine Subfield.subset_closure ⟨X 0, ?_⟩
    simp [am, E]
  have hT₂_mem : T₂_E ∈ S' := by
    refine Subfield.mem_map.mpr ⟨am (sweepT₂ q v), ?_, rfl⟩
    refine Subfield.subset_closure ⟨X 1, ?_⟩
    simp [am, E]
  have hK_mem : ∀ c : K, algebraMap K E c ∈ S' := by
    intro c
    have hcT : am (MvPolynomial.C c) ∈ tangentSweepSubfield p q u v := by
      refine Subfield.subset_closure ⟨MvPolynomial.C c, ?_⟩
      simp [am, E, MvPolynomial.algebraMap_eq]
    refine Subfield.mem_map.mpr ⟨am (MvPolynomial.C c), hcT, ?_⟩
    exact φ.commutes c
  have hphi_aeval_X1 : ∀ f : Polynomial K,
      φ (am (Polynomial.aeval (X (1 : Fin 2)) f)) = Polynomial.aeval W_E f := by
    intro f
    let hom1 : Polynomial K →ₐ[K] E :=
      φ.toAlgHom.comp ((IsScalarTower.toAlgHom K (MvPolynomial (Fin 2) K) E).comp
        (Polynomial.aeval (X (1 : Fin 2))))
    have heq : hom1 = Polynomial.aeval W_E := by
      apply Polynomial.algHom_ext
      simp [hom1, W_E, am]
    exact congrArg (fun g => g f) heq
  have hT₁_eq : T₁_E = Polynomial.aeval W_E p + Γ_E * Polynomial.aeval W_E u := by
    dsimp [T₁_E]
    unfold sweepT₁
    rw [map_add, map_add, map_mul, map_mul, hphi_aeval_X1, hphi_aeval_X1]
  have hT₂_eq : T₂_E = Polynomial.aeval W_E q + Γ_E * Polynomial.aeval W_E v := by
    dsimp [T₂_E]
    unfold sweepT₂
    rw [map_add, map_add, map_mul, map_mul, hphi_aeval_X1, hphi_aeval_X1]
  have hrel_W : Polynomial.aeval W_E Spoly - T₁_E * Polynomial.aeval W_E v +
      T₂_E * Polynomial.aeval W_E u = 0 := by
    dsimp [Spoly]
    rw [map_sub, map_mul, map_mul, hT₁_eq, hT₂_eq]
    ring
  -- Express W_E ^ m as an S'-linear combination of {W_E ^ i | i < m}:
  let Vm : Submodule S' E := Submodule.span S' (Set.range fun i : Fin m => W_E ^ i.1)
  have hbasis_mem : ∀ (i : ℕ), i < m → W_E ^ i ∈ Vm := fun i hi =>
    Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  have hpoly_lt_mem : ∀ (f : Polynomial K), f.natDegree < m →
      ∀ (s : S'), (s : E) * Polynomial.aeval W_E f ∈ Vm := by
    intro f hf_lt s
    rw [Polynomial.aeval_eq_sum_range]
    rw [Finset.mul_sum]
    refine Submodule.sum_mem Vm fun i hi => ?_
    have hi_lt : i < m := lt_of_lt_of_le (Finset.mem_range.mp hi) hf_lt
    rw [Algebra.smul_def, ← mul_assoc]
    have hsc : (s : E) * algebraMap K E (f.coeff i) ∈ S' :=
      mul_mem s.2 (hK_mem (f.coeff i))
    let sc : S' := ⟨(s : E) * algebraMap K E (f.coeff i), hsc⟩
    change (sc : E) * W_E ^ i ∈ Vm
    exact Vm.smul_mem sc (hbasis_mem i hi_lt)
  have hWm_mem : W_E ^ m ∈ Vm := by
    have hSplit : Polynomial.aeval W_E Spoly =
        algebraMap K E (Spoly.coeff m) * W_E ^ m +
          ∑ i ∈ Finset.range m, algebraMap K E (Spoly.coeff i) * W_E ^ i := by
      rw [Polynomial.aeval_eq_sum_range]
      change ∑ i ∈ Finset.range (m + 1), Spoly.coeff i • W_E ^ i = _
      rw [Finset.sum_range_succ, Algebra.smul_def, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ => Algebra.smul_def _ _
    have hcm_ne : Spoly.coeff m ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hS_ne
    have hcmE_ne : algebraMap K E (Spoly.coeff m) ≠ 0 := by
      intro h0
      exact hcm_ne ((RingHom.injective (algebraMap K E)) (h0.trans (map_zero _).symm))
    have hcm_inv_mem : (algebraMap K E (Spoly.coeff m))⁻¹ ∈ S' :=
      inv_mem (hK_mem (Spoly.coeff m))
    have hlow_mem : ∑ i ∈ Finset.range m, algebraMap K E (Spoly.coeff i) * W_E ^ i ∈ Vm := by
      refine Submodule.sum_mem Vm fun i hi => ?_
      let ci : S' := ⟨algebraMap K E (Spoly.coeff i), hK_mem _⟩
      change (ci : E) * W_E ^ i ∈ Vm
      exact Vm.smul_mem ci (hbasis_mem i (Finset.mem_range.mp hi))
    have hu_lt : u.natDegree < m := lt_of_le_of_lt (le_max_left _ _) hmax_lt
    have hv_lt : v.natDegree < m := lt_of_le_of_lt (le_max_right _ _) hmax_lt
    have ht1_mem : T₁_E * Polynomial.aeval W_E v ∈ Vm :=
      hpoly_lt_mem v hv_lt ⟨T₁_E, hT₁_mem⟩
    have ht2_mem : T₂_E * Polynomial.aeval W_E u ∈ Vm :=
      hpoly_lt_mem u hu_lt ⟨T₂_E, hT₂_mem⟩
    have hcmWm_eq : algebraMap K E (Spoly.coeff m) * W_E ^ m =
        T₁_E * Polynomial.aeval W_E v - T₂_E * Polynomial.aeval W_E u -
          ∑ i ∈ Finset.range m, algebraMap K E (Spoly.coeff i) * W_E ^ i := by
      rw [hSplit] at hrel_W
      linear_combination hrel_W
    have hcmWm_mem : algebraMap K E (Spoly.coeff m) * W_E ^ m ∈ Vm := by
      rw [hcmWm_eq]
      exact sub_mem (sub_mem ht1_mem ht2_mem) hlow_mem
    let cinv : S' := ⟨(algebraMap K E (Spoly.coeff m))⁻¹, hcm_inv_mem⟩
    have hfin := Vm.smul_mem cinv hcmWm_mem
    change (algebraMap K E (Spoly.coeff m))⁻¹ * (algebraMap K E (Spoly.coeff m) * W_E ^ m) ∈ Vm
      at hfin
    rwa [inv_mul_cancel_left₀ hcmE_ne] at hfin
  -- Vm is closed under multiplication by W_E, hence contains W_E ^ n for all n and is a ring:
  have hmul_WE : ∀ {z : E}, z ∈ Vm → z * W_E ∈ Vm := by
    intro z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨⟨i, hi⟩, rfl⟩
      rw [← pow_succ]
      by_cases hi1 : i + 1 < m
      · exact hbasis_mem (i + 1) hi1
      · have heq : i + 1 = m := by omega
        rw [heq]
        exact hWm_mem
    · simp
    · intro x y _ _ hx hy
      rw [add_mul]
      exact add_mem hx hy
    · intro s x _ hx
      change ((s : E) * x) * W_E ∈ Vm
      rw [mul_assoc]
      exact Vm.smul_mem s hx
  have hpow_all : ∀ n : ℕ, W_E ^ n ∈ Vm := by
    intro n
    induction n with
    | zero => simpa using hbasis_mem 0 hm_pos
    | succ k ih =>
      rw [pow_succ]
      exact hmul_WE ih
  have hVm_mul : ∀ {x y : E}, x ∈ Vm → y ∈ Vm → x * y ∈ Vm := by
    have hmul_pow : ∀ (n : ℕ) {x : E}, x ∈ Vm → x * W_E ^ n ∈ Vm := by
      intro n
      induction n with
      | zero => intro x hx; simpa using hx
      | succ k ih =>
        intro x hx
        rw [pow_succ, ← mul_assoc]
        exact hmul_WE (ih hx)
    intro x y hx hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨⟨i, _⟩, rfl⟩
      exact hmul_pow i hx
    · simp
    · intro y₁ y₂ _ _ h1 h2
      rw [mul_add]
      exact add_mem h1 h2
    · intro s y₁ _ h1
      change x * ((s : E) * y₁) ∈ Vm
      rw [show x * ((s : E) * y₁) = (s : E) * (x * y₁) by ring]
      exact Vm.smul_mem s h1
  -- Finite-dimensionality of Vm over the field S' forces Vm to be closed under inverses:
  have hVm_fin : Module.Finite S' Vm :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range _))
  have hVm_inv : ∀ {a : E}, a ∈ Vm → a ≠ 0 → a⁻¹ ∈ Vm := by
    intro a ha ha_ne
    let mulL : Vm →ₗ[S'] Vm :=
      { toFun := fun v => ⟨a * v.1, hVm_mul ha v.2⟩
        map_add' := fun v₁ v₂ => Subtype.ext (mul_add a v₁.1 v₂.1)
        map_smul' := fun s v => Subtype.ext (by
          change a * ((s : E) * v.1) = (s : E) * (a * v.1)
          ring) }
    have hmulL_inj : Function.Injective mulL := by
      intro v₁ v₂ h12
      have hv : a * v₁.1 = a * v₂.1 := congrArg Subtype.val h12
      exact Subtype.ext (mul_left_cancel₀ ha_ne hv)
    have hmulL_surj : Function.Surjective mulL :=
      LinearMap.injective_iff_surjective.mp hmulL_inj
    have h1_mem : (1 : E) ∈ Vm := hpow_all 0
    obtain ⟨b, hb⟩ := hmulL_surj ⟨1, h1_mem⟩
    have hab : a * b.1 = 1 := congrArg Subtype.val hb
    have hbinv : b.1 = a⁻¹ := by
      apply mul_left_cancel₀ ha_ne
      rw [hab, mul_inv_cancel₀ ha_ne]
    rw [← hbinv]
    exact b.2
  -- Show Γ_E ∈ Vm, then φ(E) = E ⊆ Vm, so Vm = ⊤:
  have haeval_WE_mem : ∀ f : Polynomial K, Polynomial.aeval W_E f ∈ Vm := by
    intro f
    rw [Polynomial.aeval_eq_sum_range]
    refine Submodule.sum_mem Vm fun i _ => ?_
    rw [Algebra.smul_def]
    let ci : S' := ⟨algebraMap K E (f.coeff i), hK_mem _⟩
    exact Vm.smul_mem ci (hpow_all i)
  have huWE_ne : Polynomial.aeval W_E u ≠ 0 := by
    rw [← hphi_aeval_X1]
    intro h0
    have h1 : am (Polynomial.aeval (X (1 : Fin 2)) u) = 0 :=
      φ.injective (h0.trans (map_zero φ).symm)
    have h2 : Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) K) u = 0 :=
      hinjM (h1.trans (map_zero am).symm)
    exact hu (aeval_X_one_injective (h2.trans (map_zero _).symm))
  have hΓ_mem : Γ_E ∈ Vm := by
    have hΓu : Γ_E * Polynomial.aeval W_E u = T₁_E - Polynomial.aeval W_E p := by
      linear_combination -hT₁_eq
    have hT₁V : T₁_E ∈ Vm := by
      let t1s : S' := ⟨T₁_E, hT₁_mem⟩
      have h := Vm.smul_mem t1s (hpow_all 0)
      change T₁_E * W_E ^ 0 ∈ Vm at h
      simpa using h
    have hΓu_mem : Γ_E * Polynomial.aeval W_E u ∈ Vm := by
      rw [hΓu]
      exact sub_mem hT₁V (haeval_WE_mem p)
    have hinv_u := hVm_inv (haeval_WE_mem u) huWE_ne
    have hprod := hVm_mul hΓu_mem hinv_u
    rwa [mul_inv_cancel_right₀ huWE_ne] at hprod
  have hphi_poly_mem : ∀ G : MvPolynomial (Fin 2) K, φ (am G) ∈ Vm := by
    intro G
    induction G using MvPolynomial.induction_on with
    | C c =>
      have hc : φ (am (MvPolynomial.C c)) = algebraMap K E c := φ.commutes c
      rw [hc]
      let cs : S' := ⟨algebraMap K E c, hK_mem c⟩
      have h := Vm.smul_mem cs (hpow_all 0)
      change algebraMap K E c * W_E ^ 0 ∈ Vm at h
      simpa using h
    | add G₁ G₂ h1 h2 =>
      rw [map_add, map_add]
      exact add_mem h1 h2
    | mul_X G₁ j ih =>
      rw [map_mul, map_mul]
      fin_cases j
      · exact hVm_mul ih hΓ_mem
      · exact hVm_mul ih (by simpa using hpow_all 1)
  have hVm_top : Vm = ⊤ := by
    ext z
    simp only [Submodule.mem_top, iff_true]
    obtain ⟨A, B, hB_mem, hdiv⟩ :=
      IsFractionRing.div_surjective (A := MvPolynomial (Fin 2) K) (φ.symm z)
    have hB_ne : B ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hB_mem
    have hφB_ne : φ (am B) ≠ 0 := by
      intro h0
      exact hB_ne (hinjM ((φ.injective (h0.trans (map_zero φ).symm)).trans (map_zero am).symm))
    have hz_eq : z = φ (am A) * (φ (am B))⁻¹ := by
      have h1 := congrArg φ hdiv
      rw [AlgEquiv.apply_symm_apply, map_div₀] at h1
      rw [← h1, div_eq_mul_inv]
    rw [hz_eq]
    exact hVm_mul (hphi_poly_mem A) (hVm_inv (hphi_poly_mem B) hφB_ne)
  have hE_fin : Module.Finite S' E := by
    rw [Module.finite_def, ← hVm_top]
    exact Submodule.fg_span (Set.finite_range _)
  refine ⟨hE_fin, ?_⟩
  have hfr_le := finrank_range_le_card (R := S') (fun i : Fin m => W_E ^ i.1)
  unfold Set.finrank at hfr_le
  change Module.finrank S' Vm ≤ Fintype.card (Fin m) at hfr_le
  rw [hVm_top, finrank_top, Fintype.card_fin] at hfr_le
  exact hfr_le

/-- **Unconditional Finite Two-Sided Cremona Degree Sandwich (`3 ≤ [K(x, y) : K(F₁, F₂)] ≤ deg(v p - u q)`)**:
across **all** arbitrary-depth `Φ, Ψ ∈ Cr₂(K)` (including infinite-center Case B2!), any
hypothetical planar Keller pair `(F₁, F₂)` with `kellerSubfield F₁ F₂ = φ(K(T₁, T₂))` has finite
extension degree satisfying `3 ≤ [K(x, y) : K(F₁, F₂)] ≤ (v * p - u * q).natDegree` (with no
`[Module.Finite ...]` assumption needed). -/
theorem arbitrary_twoSided_cremona_finrank_bounds {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hK : IsPlanarKellerPair F₁ F₂)
    (heq : kellerSubfield F₁ F₂ = (tangentSweepSubfield p q u v).map φ.toRingHom) :
    3 ≤ Module.finrank (kellerSubfield F₁ F₂) (FractionRing (MvPolynomial (Fin 2) K)) ∧
      Module.finrank (kellerSubfield F₁ F₂) (FractionRing (MvPolynomial (Fin 2) K)) ≤
        (v * p - u * q).natDegree := by
  obtain ⟨hfin, hle⟩ := module_finite_and_finrank_map_sweepSubfield_le hwr hpar hu φ
  rw [← heq] at hfin hle
  have hge3 := @arbitrary_cremona_sweep_finrank_ge_three K _ _ p q u v hwr hpar hu φ F₁ F₂ hK
    (le_of_eq heq) hfin
  exact ⟨hge3, hle⟩

omit [CharZero K] in
/-- For any polynomials `p, q : Polynomial K` of degree at most `2`,
`(q.derivative * p - p.derivative * q).natDegree ≤ 2` (the `X^3` terms cancel identically). -/
theorem natDegree_canonical_wronskian_poly_le_two {p q : Polynomial K}
    (hp : p.natDegree ≤ 2) (hq : q.natDegree ≤ 2) :
    (q.derivative * p - p.derivative * q).natDegree ≤ 2 := by
  have hexpand : ∀ {f : Polynomial K}, f.natDegree ≤ 2 →
      f = Polynomial.C (f.coeff 2) * Polynomial.X ^ 2 +
        Polynomial.C (f.coeff 1) * Polynomial.X +
        Polynomial.C (f.coeff 0) := by
    intro f hf
    ext n
    rcases n with _ | _ | _ | k
    · simp
    · simp
    · simp [pow_two]
    · have hlt : f.natDegree < k + 3 := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
      simp
  have hp_eq := hexpand hp
  have hq_eq := hexpand hq
  let a2 := p.coeff 2; let a1 := p.coeff 1; let a0 := p.coeff 0
  let b2 := q.coeff 2; let b1 := q.coeff 1; let b0 := q.coeff 0
  have hid : q.derivative * p - p.derivative * q =
      Polynomial.C (b2 * a1 - a2 * b1) * Polynomial.X ^ 2 +
        Polynomial.C (2 * (b2 * a0 - a2 * b0)) * Polynomial.X +
        Polynomial.C (b1 * a0 - a1 * b0) := by
    conv_lhs => rw [hp_eq, hq_eq]
    simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
      Polynomial.derivative_X, Polynomial.derivative_X_pow, zero_mul, zero_add, mul_one, add_zero,
      Nat.cast_ofNat]
    simp only [map_sub, map_mul, map_ofNat]
    ring
  rw [hid]
  refine le_trans (Polynomial.natDegree_add_le _ _)
    (max_le ?_ (by rw [Polynomial.natDegree_C]; omega))
  refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
  · refine le_trans Polynomial.natDegree_mul_le ?_
    rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
  · refine le_trans Polynomial.natDegree_mul_le ?_
    rw [Polynomial.natDegree_C, Polynomial.natDegree_X]; omega

/-- **Complete Two-Sided Arbitrary-Depth Cremona Exclusion for All Non-Collinear Quadratic / Conic
Curves (`deg p ≤ 2`, `deg q ≤ 2`)**:
over **any** characteristic-zero field `K`, for **every** non-collinear polynomial curve `(p, q)`
with `p.natDegree ≤ 2` and `q.natDegree ≤ 2` (every parabola and conic parametrization), **every**
arbitrary-depth pre-Cremona `φ ∈ Cr₂(K)` (**with zero center assumption — including all
infinite-center Case B2 maps!**), and **every** arbitrary-depth birational post-Cremona
`Ψ ∈ Cr₂(K)` (`kellerSubfield F₁ F₂ = φ(K(T₁, T₂))`), `(F₁, F₂)` is **never** a planar Keller
pair. -/
theorem speyer_conic_arbitrary_twoSided_cremona_exclusion {p q : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hp_deg : p.natDegree ≤ 2) (hq_deg : q.natDegree ≤ 2)
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (heq : kellerSubfield F₁ F₂ =
      (tangentSweepSubfield p q p.derivative q.derivative).map φ.toRingHom) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  intro hK
  have hp' : p.derivative ≠ 0 := fun h0 => hwr (by simp [h0])
  obtain ⟨hge3, hle⟩ := arbitrary_twoSided_cremona_finrank_bounds hwr (mul_comm _ _) hp' φ hK heq
  have hle2 := natDegree_canonical_wronskian_poly_le_two hp_deg hq_deg
  omega

end DegreeDominanceAndTwoSidedConicExclusion

section InfiniteCenterPostAutomorphismExclusion

/-- Chain rule for `pderiv i (Polynomial.aeval W f)` on bivariate polynomials. -/
theorem pderiv_aeval_poly {R : Type*} [CommRing R]
    (W : MvPolynomial (Fin 2) R) (i : Fin 2) (f : Polynomial R) :
    pderiv i (Polynomial.aeval W f) = Polynomial.aeval W f.derivative * pderiv i W := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ h1 h2 =>
    rw [map_add, map_add, Polynomial.derivative_add, map_add, h1, h2, add_mul]
  | monomial n a =>
    induction n with
    | zero => simp
    | succ k ih =>
      have hm : (Polynomial.monomial (k + 1) a) =
          Polynomial.monomial k a * Polynomial.X := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, pow_succ]
        ring
      rw [hm, map_mul, Polynomial.aeval_X, Derivation.leibniz, ih,
        Polynomial.derivative_mul, Polynomial.derivative_X, map_add, map_mul, map_mul,
        Polynomial.aeval_X]
      simp only [smul_eq_mul, map_one]
      ring

theorem jacobianBracket_aeval_poly_right {R : Type*} [CommRing R]
    (G W : MvPolynomial (Fin 2) R) (f : Polynomial R) :
    jacobianBracket G (Polynomial.aeval W f) =
      Polynomial.aeval W f.derivative * jacobianBracket G W := by
  unfold jacobianBracket
  rw [pderiv_aeval_poly, pderiv_aeval_poly]
  ring

theorem jacobianBracket_aeval_poly_left {R : Type*} [CommRing R]
    (W G : MvPolynomial (Fin 2) R) (f : Polynomial R) :
    jacobianBracket (Polynomial.aeval W f) G =
      Polynomial.aeval W f.derivative * jacobianBracket W G := by
  unfold jacobianBracket
  rw [pderiv_aeval_poly, pderiv_aeval_poly]
  ring

/-- Exact cleared-denominator polynomial Jacobian identity for
`B F₁ = B p(W) + A u(W)` and `B F₂ = B q(W) + A v(W)` when `p' v = q' u`:
`B³ [F₁, F₂] = A · (u v' - v u')(W) · (B [A, W] - A [B, W])`. -/
theorem cleared_denominator_sweep_jacobian_identity {R : Type*} [CommRing R] [IsDomain R]
    {p q u v : Polynomial R} (hpar : p.derivative * v = q.derivative * u)
    {A B W F₁ F₂ : MvPolynomial (Fin 2) R} (hB : B ≠ 0)
    (h1 : B * F₁ = B * Polynomial.aeval W p + A * Polynomial.aeval W u)
    (h2 : B * F₂ = B * Polynomial.aeval W q + A * Polynomial.aeval W v) :
    B ^ 3 * jacobianBracket F₁ F₂ =
      A * Polynomial.aeval W (u * v.derivative - v * u.derivative) *
        (B * jacobianBracket A W - A * jacobianBracket B W) := by
  let N₁ := B * F₁
  let N₂ := B * F₂
  have hquot : B ^ 3 * jacobianBracket F₁ F₂ =
      B * jacobianBracket N₁ N₂ - N₁ * jacobianBracket B N₂ - N₂ * jacobianBracket N₁ B := by
    apply mul_left_cancel₀ hB
    dsimp [N₁, N₂]
    unfold jacobianBracket
    simp only [Derivation.leibniz, smul_eq_mul]
    ring
  have hparW : Polynomial.aeval W p.derivative * Polynomial.aeval W v =
      Polynomial.aeval W q.derivative * Polynomial.aeval W u := by
    rw [← map_mul, ← map_mul, hpar]
  have hBN₂ : jacobianBracket B N₂ =
      B * Polynomial.aeval W q.derivative * jacobianBracket B W +
        Polynomial.aeval W v * jacobianBracket B A +
        A * Polynomial.aeval W v.derivative * jacobianBracket B W := by
    dsimp [N₂]
    rw [h2]
    simp only [jacobianBracket_add_right, jacobianBracket_mul_right,
      jacobianBracket_aeval_poly_right, jacobianBracket_self]
    ring
  have hN₁B : jacobianBracket N₁ B =
      B * Polynomial.aeval W p.derivative * jacobianBracket W B +
        Polynomial.aeval W u * jacobianBracket A B +
        A * Polynomial.aeval W u.derivative * jacobianBracket W B := by
    dsimp [N₁]
    rw [h1]
    simp only [jacobianBracket_add_left, jacobianBracket_mul_left,
      jacobianBracket_aeval_poly_left, jacobianBracket_self]
    ring
  have hN₁N₂ : jacobianBracket N₁ N₂ =
      (B * Polynomial.aeval W q.derivative + A * Polynomial.aeval W v.derivative) *
          (Polynomial.aeval W p * jacobianBracket B W +
            Polynomial.aeval W u * jacobianBracket A W) +
        (B * Polynomial.aeval W p.derivative + A * Polynomial.aeval W u.derivative) *
          (Polynomial.aeval W q * jacobianBracket W B +
            Polynomial.aeval W v * jacobianBracket W A) +
        (Polynomial.aeval W p * Polynomial.aeval W v -
            Polynomial.aeval W u * Polynomial.aeval W q) *
          jacobianBracket B A := by
    dsimp [N₁, N₂]
    rw [h1, h2]
    simp only [jacobianBracket_add_left, jacobianBracket_add_right,
      jacobianBracket_mul_left, jacobianBracket_mul_right,
      jacobianBracket_aeval_poly_left, jacobianBracket_aeval_poly_right,
      jacobianBracket_self]
    rw [jacobianBracket_skew A B, jacobianBracket_skew W B, jacobianBracket_skew W A]
    ring
  rw [hquot, hN₁N₂, hBN₂, hN₁B]
  dsimp [N₁, N₂]
  rw [h1, h2, map_sub, map_mul, map_mul,
    jacobianBracket_skew W B, jacobianBracket_skew W A, jacobianBracket_skew A B]
  linear_combination (B * A * jacobianBracket B W -
    B ^ 2 * jacobianBracket A W) * hparW

/-- Exact polynomial Wronskian power-factoring identity:
`((X - C α)^m u₁) ((X - C α)^m v₁)' - ((X - C α)^m v₁) ((X - C α)^m u₁)' =
  (X - C α)^(2 m) (u₁ v₁' - v₁ u₁')`. -/
theorem wronskian_mul_X_sub_C_pow {L : Type*} [CommRing L]
    (α : L) (m : ℕ) (u₁ v₁ : Polynomial L) :
    ((Polynomial.X - Polynomial.C α) ^ m * u₁) *
        ((Polynomial.X - Polynomial.C α) ^ m * v₁).derivative -
      ((Polynomial.X - Polynomial.C α) ^ m * v₁) *
        ((Polynomial.X - Polynomial.C α) ^ m * u₁).derivative =
    (Polynomial.X - Polynomial.C α) ^ (2 * m) *
      (u₁ * v₁.derivative - v₁ * u₁.derivative) := by
  induction m generalizing u₁ v₁ with
  | zero => simp
  | succ k ih =>
    have hpow : (Polynomial.X - Polynomial.C α) ^ (k + 1) =
        (Polynomial.X - Polynomial.C α) ^ k * (Polynomial.X - Polynomial.C α) := pow_succ _ _
    have h1 : (Polynomial.X - Polynomial.C α) ^ (k + 1) * u₁ =
        (Polynomial.X - Polynomial.C α) ^ k * ((Polynomial.X - Polynomial.C α) * u₁) := by
      rw [hpow]; ring
    have h2 : (Polynomial.X - Polynomial.C α) ^ (k + 1) * v₁ =
        (Polynomial.X - Polynomial.C α) ^ k * ((Polynomial.X - Polynomial.C α) * v₁) := by
      rw [hpow]; ring
    rw [h1, h2, ih ((Polynomial.X - Polynomial.C α) * u₁) ((Polynomial.X - Polynomial.C α) * v₁)]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero]
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, pow_two]
    ring

/-- Factor out the exact multiplicity of `X - C α` from any nonzero univariate polynomial. -/
theorem exists_pow_X_sub_C_mul_of_ne_zero {L : Type*} [Field L]
    (α : L) {f : Polynomial L} (hf : f ≠ 0) :
    ∃ (m : ℕ) (f₀ : Polynomial L),
      Polynomial.eval α f₀ ≠ 0 ∧ f = (Polynomial.X - Polynomial.C α) ^ m * f₀ := by
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f with
  | h n ih =>
    by_cases hroot : Polynomial.eval α f = 0
    · have hdvd : Polynomial.X - Polynomial.C α ∣ f :=
        Polynomial.dvd_iff_isRoot.mpr hroot
      rcases hdvd with ⟨f₁, rfl⟩
      have hlin_ne : (Polynomial.X - Polynomial.C α : Polynomial L) ≠ 0 :=
        Polynomial.X_sub_C_ne_zero α
      have hf₁_ne : f₁ ≠ 0 := right_ne_zero_of_mul hf
      have hdeg_mul : ((Polynomial.X - Polynomial.C α) * f₁).natDegree =
          1 + f₁.natDegree := by
        rw [Polynomial.natDegree_mul hlin_ne hf₁_ne, Polynomial.natDegree_X_sub_C]
      obtain ⟨m, f₀, hf₀_ev, hf₁_eq⟩ := ih f₁.natDegree (by omega) hf₁_ne rfl
      refine ⟨m + 1, f₀, hf₀_ev, ?_⟩
      rw [hf₁_eq, pow_succ', mul_assoc]
    · exact ⟨0, f, hroot, by simp⟩

/-- Divisibility of `[π^b * Q_B, C α + π^r * Q_W]` by `π^(b + r - 1)` when `1 ≤ b` and `1 ≤ r`. -/
theorem pow_dvd_jacobianBracket_of_pow_dvd {R : Type*} [CommRing R]
    {π B W : MvPolynomial (Fin 2) R} {α : R} {b r : ℕ}
    (hb : 1 ≤ b) (hr : 1 ≤ r) (hdB : π ^ b ∣ B) (hdW : π ^ r ∣ W - MvPolynomial.C α) :
    π ^ (b + r - 1) ∣ jacobianBracket B W := by
  have hpow_jb : ∀ (k : ℕ) (G : MvPolynomial (Fin 2) R),
      jacobianBracket (π ^ (k + 1)) G =
        MvPolynomial.C ((k + 1 : ℕ) : R) * π ^ k * jacobianBracket π G := by
    intro k G
    induction k with
    | zero => simp
    | succ j ih =>
      rw [show π ^ (j + 1 + 1) = π * π ^ (j + 1) from pow_succ' π (j + 1),
        jacobianBracket_mul_left, ih]
      push_cast
      simp only [map_add, map_one]
      ring
  have hpow_jb_right : ∀ (k : ℕ) (G : MvPolynomial (Fin 2) R),
      jacobianBracket G (π ^ (k + 1)) =
        MvPolynomial.C ((k + 1 : ℕ) : R) * π ^ k * jacobianBracket G π := by
    intro k G
    rw [jacobianBracket_skew G (π ^ (k + 1)), hpow_jb k G, jacobianBracket_skew π G]
    ring
  rcases hdB with ⟨QB, rfl⟩
  rcases hdW with ⟨QW, hWsub⟩
  have hW : W = MvPolynomial.C α + π ^ r * QW := by linear_combination hWsub
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  rw [hW, jacobianBracket_add_right, jacobianBracket_C_right, zero_add,
    jacobianBracket_mul_left, jacobianBracket_mul_right, jacobianBracket_mul_right,
    hpow_jb_right r' QB, hpow_jb b' QW, hpow_jb b' (π ^ (r' + 1)),
    hpow_jb_right r' π, jacobianBracket_self]
  have hexp : b' + 1 + (r' + 1) - 1 = b' + r' + 1 := by omega
  rw [hexp]
  refine ⟨π * jacobianBracket QB QW +
      MvPolynomial.C ((r' + 1 : ℕ) : R) * QW * jacobianBracket QB π +
      MvPolynomial.C ((b' + 1 : ℕ) : R) * QB * jacobianBracket π QW, ?_⟩
  rw [pow_add π (b' + r') 1, pow_add π b' r', pow_one, pow_succ, pow_succ]
  ring

/-- In a UFD, if `S` is squarefree and every irreducible factor of `S` divides `G`, then `S ∣ G`. -/
theorem dvd_of_squarefree_of_forall_irreducible_dvd {L : Type*} [Field L]
    {S G : MvPolynomial (Fin 2) L} (hS_ne : S ≠ 0) (hS_sqf : Squarefree S)
    (hall : ∀ π : MvPolynomial (Fin 2) L, Irreducible π → π ∣ S → π ∣ G) :
    S ∣ G := by
  induction hn : S.totalDegree using Nat.strong_induction_on generalizing S G with
  | h n ih =>
    by_cases hu : IsUnit S
    · exact hu.dvd
    · obtain ⟨π, hπ_irr, hπ_dvd_S⟩ := WfDvdMonoid.exists_irreducible_factor hu hS_ne
      rcases hπ_dvd_S with ⟨S₁, rfl⟩
      have hπ_ne : π ≠ 0 := hπ_irr.ne_zero
      have hS₁_ne : S₁ ≠ 0 := right_ne_zero_of_mul hS_ne
      have hπ_td : 0 < π.totalDegree := by
        by_contra hle
        have h0 := Nat.eq_zero_of_not_pos hle
        have hπC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
        have hc : π.coeff 0 ≠ 0 := fun h => hπ_ne (by rw [hπC, h, map_zero])
        exact hπ_irr.not_isUnit (hπC ▸ (Ne.isUnit hc).map MvPolynomial.C)
      have htd_mul := MvPolynomial.totalDegree_mul_of_isDomain hπ_ne hS₁_ne
      have hS₁_sqf : Squarefree S₁ := hS_sqf.of_mul_right
      have hπ_ndvd_S₁ : ¬ (π ∣ S₁) := by
        rintro ⟨S₂, rfl⟩
        exact hπ_irr.not_isUnit (hS_sqf π ⟨S₂, by ring⟩)
      rcases hall π hπ_irr ⟨S₁, rfl⟩ with ⟨G₁, rfl⟩
      have hall₁ : ∀ π' : MvPolynomial (Fin 2) L, Irreducible π' → π' ∣ S₁ → π' ∣ G₁ := by
        intro π' hπ'_irr hπ'_S₁
        have hπ'_G : π' ∣ π * G₁ := hall π' hπ'_irr (dvd_mul_of_dvd_right hπ'_S₁ π)
        have hπ'_prime : Prime π' :=
          UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ'_irr
        rcases hπ'_prime.dvd_mul.mp hπ'_G with hπ'_π | hπ'_G₁
        · exfalso
          have hassoc : Associated π' π := hπ'_irr.associated_of_dvd hπ_irr hπ'_π
          exact hπ_ndvd_S₁ (hassoc.symm.dvd.trans hπ'_S₁)
        · exact hπ'_G₁
      rcases ih S₁.totalDegree (by omega) hS₁_ne hS₁_sqf hall₁ rfl with ⟨Q, rfl⟩
      exact ⟨Q, by ring⟩

/-- Over an algebraically closed field `L` of characteristic zero, no rational functions
`Γ, W ∈ L(x, y)` can ever map `(p(W) + Γ u(W), q(W) + Γ v(W))` to a planar Keller pair in
`L[x, y]²`. -/
theorem not_isPlanarKellerPair_of_rational_sweep_algClosed
    {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    {p q u v : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (Γ W : FractionRing (MvPolynomial (Fin 2) L))
    {F₁ F₂ : MvPolynomial (Fin 2) L}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₁ =
      Polynomial.aeval W p + Γ * Polynomial.aeval W u)
    (hF₂ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₂ =
      Polynomial.aeval W q + Γ * Polynomial.aeval W v) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  classical
  intro hK
  let E := FractionRing (MvPolynomial (Fin 2) L)
  let am := algebraMap (MvPolynomial (Fin 2) L) E
  have hinjM := IsFractionRing.injective (MvPolynomial (Fin 2) L) E
  -- Step 1: Prove W = am Wpoly for a polynomial Wpoly ∈ L[x, y]:
  obtain ⟨hS_ne, hmax_lt⟩ := natDegree_sub_mul_gt_max_of_wronskian hwr hpar hu
  let Spoly := v * p - u * q
  let mS := Spoly.natDegree
  have hmS_pos : 1 ≤ mS := by dsimp [mS, Spoly]; omega
  have hrelW : Polynomial.aeval W Spoly =
      Polynomial.aeval W v * am F₁ - Polynomial.aeval W u * am F₂ := by
    dsimp [Spoly]
    rw [map_sub, map_mul, map_mul, hF₁, hF₂]
    ring
  have hex_Wpoly : ∃ Wpoly : MvPolynomial (Fin 2) L, W = am Wpoly := by
    have hex_rep : ∃ d : ℕ, ∃ M N : MvPolynomial (Fin 2) L,
        N ≠ 0 ∧ N.totalDegree = d ∧ W = am M / am N := by
      obtain ⟨M, N, hN_mem, hdiv⟩ :=
        IsFractionRing.div_surjective (A := MvPolynomial (Fin 2) L) W
      have hN : N ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hN_mem
      exact ⟨N.totalDegree, M, N, hN, rfl, hdiv.symm⟩
    let d₀ := Nat.find hex_rep
    obtain ⟨M, N, hN_ne, hN_td, hW_div⟩ := Nat.find_spec hex_rep
    have hN_min : ∀ M' N' : MvPolynomial (Fin 2) L, N' ≠ 0 →
        W = am M' / am N' → d₀ ≤ N'.totalDegree := fun M' N' hN' hW' =>
      Nat.find_min' hex_rep ⟨M', N', hN', rfl, hW'⟩
    by_cases hd₀ : d₀ = 0
    · have hNC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (hN_td.trans hd₀)
      have hc0 : N.coeff 0 ≠ 0 := fun h0 => hN_ne (by rw [hNC, h0, map_zero])
      refine ⟨MvPolynomial.C (N.coeff 0)⁻¹ * M, ?_⟩
      have hNF : am N ≠ 0 := fun h0 => hN_ne (hinjM (h0.trans (map_zero am).symm))
      have hN_inv : am N * am (MvPolynomial.C (N.coeff 0)⁻¹) = 1 := by
        conv_lhs => arg 1; rw [hNC]
        rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc0, map_one, map_one]
      rw [hW_div, div_eq_iff hNF, map_mul]
      calc am M = am M * (am N * am (MvPolynomial.C (N.coeff 0)⁻¹)) := by
            rw [hN_inv, mul_one]
        _ = am (MvPolynomial.C (N.coeff 0)⁻¹) * am M * am N := by ring
    · exfalso
      have hN_nu : ¬ IsUnit N := by
        intro huN
        rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced] at huN
        rcases huN with ⟨c, _, hNc⟩
        rw [hNc, MvPolynomial.totalDegree_C] at hN_td
        exact hd₀ hN_td.symm
      obtain ⟨π, hπ_irr, hπ_dvd_N⟩ := WfDvdMonoid.exists_irreducible_factor hN_nu hN_ne
      have hπ_ndvd_M : ¬ (π ∣ M) := by
        rintro ⟨M', rfl⟩
        rcases hπ_dvd_N with ⟨N', rfl⟩
        have hπ_ne : π ≠ 0 := hπ_irr.ne_zero
        have hN'_ne : N' ≠ 0 := right_ne_zero_of_mul hN_ne
        have hπF : am π ≠ 0 := fun h0 => hπ_ne (hinjM (h0.trans (map_zero am).symm))
        have hW' : W = am M' / am N' := by
          rw [hW_div, map_mul, map_mul, mul_div_mul_left _ _ hπF]
        have hπ_td : 0 < π.totalDegree := by
          by_contra hle
          have h0 := Nat.eq_zero_of_not_pos hle
          have hπC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
          have hc : π.coeff 0 ≠ 0 := fun h => hπ_ne (by rw [hπC, h, map_zero])
          exact hπ_irr.not_isUnit (hπC ▸ (Ne.isUnit hc).map MvPolynomial.C)
        have htd_mul := MvPolynomial.totalDegree_mul_of_isDomain hπ_ne hN'_ne
        have hmin' := hN_min M' N' hN'_ne hW'
        omega
      have hNF : am N ≠ 0 := fun h0 => hN_ne (hinjM (h0.trans (map_zero am).symm))
      have hclear_poly : ∀ (f : Polynomial L), f.natDegree ≤ mS →
          Polynomial.aeval W f * (am N) ^ mS =
            am (∑ i ∈ Finset.range (f.natDegree + 1),
              MvPolynomial.C (f.coeff i) * M ^ i * N ^ (mS - i)) := by
        intro f hf_le
        rw [Polynomial.aeval_eq_sum_range, Finset.sum_mul, map_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi_le : i ≤ mS := le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hf_le
        rw [Algebra.smul_def, hW_div, div_pow, map_mul, map_mul, map_pow, map_pow]
        have hC_eq : algebraMap L (FractionRing (MvPolynomial (Fin 2) L)) (f.coeff i) =
            am (MvPolynomial.C (f.coeff i)) := rfl
        have hNm : (am N) ^ mS = (am N) ^ i * (am N) ^ (mS - i) := by
          rw [← pow_add, Nat.add_sub_of_le hi_le]
        have hNi_ne : (am N) ^ i ≠ 0 := pow_ne_zero i hNF
        calc (algebraMap L (FractionRing (MvPolynomial (Fin 2) L)) (f.coeff i) *
              (am M ^ i / am N ^ i)) * am N ^ mS
            = am (MvPolynomial.C (f.coeff i)) *
                ((am M ^ i / am N ^ i) * am N ^ i) * am N ^ (mS - i) := by
              rw [hC_eq, hNm]; ring
          _ = am (MvPolynomial.C (f.coeff i)) * am M ^ i * am N ^ (mS - i) := by
              rw [div_mul_cancel₀ _ hNi_ne]
      have hu_lt : u.natDegree < mS := lt_of_le_of_lt (le_max_left _ _) hmax_lt
      have hv_lt : v.natDegree < mS := lt_of_le_of_lt (le_max_right _ _) hmax_lt
      have hmul_eq := congrArg (fun z : E => z * (am N) ^ mS) hrelW
      rw [sub_mul, mul_right_comm (Polynomial.aeval W v) (am F₁),
        mul_right_comm (Polynomial.aeval W u) (am F₂),
        hclear_poly Spoly (le_refl mS), hclear_poly v (le_of_lt hv_lt),
        hclear_poly u (le_of_lt hu_lt), ← map_mul, ← map_mul, ← map_sub] at hmul_eq
      have hpoly_eq : ∑ i ∈ Finset.range (mS + 1),
            MvPolynomial.C (Spoly.coeff i) * M ^ i * N ^ (mS - i) =
          (∑ i ∈ Finset.range (v.natDegree + 1),
            MvPolynomial.C (v.coeff i) * M ^ i * N ^ (mS - i)) * F₁ -
          (∑ i ∈ Finset.range (u.natDegree + 1),
            MvPolynomial.C (u.coeff i) * M ^ i * N ^ (mS - i)) * F₂ :=
        hinjM hmul_eq
      have hdvd_sum_lt : ∀ (f : Polynomial L), f.natDegree < mS →
          π ∣ ∑ i ∈ Finset.range (f.natDegree + 1),
            MvPolynomial.C (f.coeff i) * M ^ i * N ^ (mS - i) := by
        intro f hf_lt
        apply Finset.dvd_sum
        intro i hi
        have hi_lt : i < mS := lt_of_lt_of_le (Finset.mem_range.mp hi) hf_lt
        have hdvd_pow : π ∣ N ^ (mS - i) :=
          dvd_trans hπ_dvd_N (dvd_pow_self N (by omega))
        exact dvd_mul_of_dvd_right hdvd_pow _
      have hdvd_rhs : π ∣
          (∑ i ∈ Finset.range (v.natDegree + 1),
            MvPolynomial.C (v.coeff i) * M ^ i * N ^ (mS - i)) * F₁ -
          (∑ i ∈ Finset.range (u.natDegree + 1),
            MvPolynomial.C (u.coeff i) * M ^ i * N ^ (mS - i)) * F₂ :=
        dvd_sub (dvd_mul_of_dvd_left (hdvd_sum_lt v hv_lt) F₁)
          (dvd_mul_of_dvd_left (hdvd_sum_lt u hu_lt) F₂)
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one] at hpoly_eq
      have hdvd_init : π ∣ ∑ i ∈ Finset.range mS,
          MvPolynomial.C (Spoly.coeff i) * M ^ i * N ^ (mS - i) := by
        apply Finset.dvd_sum
        intro i hi
        have hi_lt : i < mS := Finset.mem_range.mp hi
        exact dvd_mul_of_dvd_right
          (dvd_trans hπ_dvd_N (dvd_pow_self N (by omega))) _
      have hdvd_top : π ∣ MvPolynomial.C (Spoly.coeff mS) * M ^ mS := by
        have htop_eq : MvPolynomial.C (Spoly.coeff mS) * M ^ mS =
            ((∑ i ∈ Finset.range (v.natDegree + 1),
              MvPolynomial.C (v.coeff i) * M ^ i * N ^ (mS - i)) * F₁ -
            (∑ i ∈ Finset.range (u.natDegree + 1),
              MvPolynomial.C (u.coeff i) * M ^ i * N ^ (mS - i)) * F₂) -
            ∑ i ∈ Finset.range mS,
              MvPolynomial.C (Spoly.coeff i) * M ^ i * N ^ (mS - i) := by
          linear_combination hpoly_eq
        rw [htop_eq]
        exact dvd_sub hdvd_rhs hdvd_init
      have hπ_prime : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ_irr
      rcases hπ_prime.dvd_mul.mp hdvd_top with hdC | hdM
      · have hlc : Spoly.coeff mS ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hS_ne
        exact hπ_irr.not_isUnit
          (isUnit_of_dvd_unit hdC ((Ne.isUnit hlc).map MvPolynomial.C))
      · exact hπ_ndvd_M (hπ_prime.dvd_of_dvd_pow hdM)
  obtain ⟨Wpoly, rfl⟩ := hex_Wpoly
  -- Step 2: Write Γ = am A / am B with IsRelPrime A B:
  have hex_Γ : ∃ A B : MvPolynomial (Fin 2) L,
      B ≠ 0 ∧ IsRelPrime A B ∧ Γ = am A / am B := by
    obtain ⟨A₀, B₀, hB₀_mem, hdiv₀⟩ :=
      IsFractionRing.div_surjective (A := MvPolynomial (Fin 2) L) Γ
    have hB₀ : B₀ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hB₀_mem
    have hred : ∀ (n : ℕ) (A B : MvPolynomial (Fin 2) L),
        B ≠ 0 → B.totalDegree = n → Γ = am A / am B →
        ∃ A' B' : MvPolynomial (Fin 2) L, B' ≠ 0 ∧ IsRelPrime A' B' ∧ Γ = am A' / am B' := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro A B hB htd hΓ
        by_cases hrel : IsRelPrime A B
        · exact ⟨A, B, hB, hrel, hΓ⟩
        · unfold IsRelPrime at hrel
          push Not at hrel
          rcases hrel with ⟨d, hdA, hdB, hd_nu⟩
          rcases hdA with ⟨A', rfl⟩
          rcases hdB with ⟨B', rfl⟩
          have hd_ne : d ≠ 0 := left_ne_zero_of_mul hB
          have hB'_ne : B' ≠ 0 := right_ne_zero_of_mul hB
          have hdF : am d ≠ 0 := fun h0 => hd_ne (hinjM (h0.trans (map_zero am).symm))
          have hΓ' : Γ = am A' / am B' := by
            rw [hΓ, map_mul, map_mul, mul_div_mul_left _ _ hdF]
          have hd_td : 0 < d.totalDegree := by
            by_contra hle
            have h0 := Nat.eq_zero_of_not_pos hle
            have hdC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
            have hc : d.coeff 0 ≠ 0 := fun h => hd_ne (by rw [hdC, h, map_zero])
            exact hd_nu (hdC ▸ (Ne.isUnit hc).map MvPolynomial.C)
          have htd_mul := MvPolynomial.totalDegree_mul_of_isDomain hd_ne hB'_ne
          exact ih B'.totalDegree (by omega) A' B' hB'_ne rfl hΓ'
    exact hred B₀.totalDegree A₀ B₀ hB₀ rfl hdiv₀.symm
  obtain ⟨A, B, hB_ne, hAB_rel, hΓ_div⟩ := hex_Γ
  have hBF : am B ≠ 0 := fun h0 => hB_ne (hinjM (h0.trans (map_zero am).symm))
  have haev_map : ∀ f : Polynomial L,
      Polynomial.aeval (am Wpoly) f = am (Polynomial.aeval Wpoly f) := by
    intro f
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ h1 h2 => simp [map_add, h1, h2]
    | monomial k c =>
      simp only [Polynomial.aeval_monomial, map_mul, map_pow]
      rfl
  rw [hΓ_div, haev_map p, haev_map u] at hF₁
  rw [hΓ_div, haev_map q, haev_map v] at hF₂
  have hBF₁ : B * F₁ = B * Polynomial.aeval Wpoly p + A * Polynomial.aeval Wpoly u := by
    apply hinjM
    change am (B * F₁) = am (B * Polynomial.aeval Wpoly p + A * Polynomial.aeval Wpoly u)
    rw [map_mul, map_add, map_mul, map_mul, hF₁, mul_add, ← mul_assoc,
      mul_div_cancel₀ _ hBF]
  have hBF₂ : B * F₂ = B * Polynomial.aeval Wpoly q + A * Polynomial.aeval Wpoly v := by
    apply hinjM
    change am (B * F₂) = am (B * Polynomial.aeval Wpoly q + A * Polynomial.aeval Wpoly v)
    rw [map_mul, map_add, map_mul, map_mul, hF₂, mul_add, ← mul_assoc,
      mul_div_cancel₀ _ hBF]
  -- Step 3: Polynomial Jacobian identity forces A = C a₀ (a₀ ≠ 0):
  rcases hK with ⟨κu, hjb_F⟩
  let κ : L := κu
  have hκ_ne : κ ≠ 0 := κu.ne_zero
  let Rwr := u * v.derivative - v * u.derivative
  have hRwr_ne : Rwr ≠ 0 := velocity_wronskian_ne_zero hwr hpar hu
  have hJB_id := cleared_denominator_sweep_jacobian_identity hpar hB_ne hBF₁ hBF₂
  rw [hjb_F] at hJB_id
  have hAdvd : A ∣ B ^ 3 * MvPolynomial.C κ :=
    ⟨Polynomial.aeval Wpoly Rwr * (B * jacobianBracket A Wpoly - A * jacobianBracket B Wpoly),
      by rw [hJB_id]; ring⟩
  have hAdvd_κ : A ∣ MvPolynomial.C κ :=
    (hAB_rel.pow_right (n := 3)).dvd_of_dvd_mul_left hAdvd
  have hA_unit : IsUnit A :=
    isUnit_of_dvd_unit hAdvd_κ ((Ne.isUnit hκ_ne).map MvPolynomial.C)
  rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced] at hA_unit
  rcases hA_unit with ⟨a₀, ha₀_u, hA_eq⟩
  have ha₀_ne : a₀ ≠ 0 := ha₀_u.ne_zero
  rw [hA_eq, jacobianBracket_C_left, mul_zero, zero_sub] at hJB_id
  have hJB : MvPolynomial.C κ * B ^ 3 =
      -MvPolynomial.C (a₀ ^ 2) * Polynomial.aeval Wpoly Rwr * jacobianBracket B Wpoly := by
    rw [pow_two, map_mul]
    linear_combination hJB_id
  have hEqu : B * (F₁ - Polynomial.aeval Wpoly p) =
      MvPolynomial.C a₀ * Polynomial.aeval Wpoly u := by
    rw [hA_eq] at hBF₁
    linear_combination hBF₁
  have hEqv : B * (F₂ - Polynomial.aeval Wpoly q) =
      MvPolynomial.C a₀ * Polynomial.aeval Wpoly v := by
    rw [hA_eq] at hBF₂
    linear_combination hBF₂
  have hB_nu : ¬ IsUnit B := by
    intro huB
    rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced] at huB
    rcases huB with ⟨b₀, _, hBc⟩
    rw [hBc, jacobianBracket_C_left, mul_zero] at hJB
    have hB3_ne : (MvPolynomial.C b₀ : MvPolynomial (Fin 2) L) ^ 3 ≠ 0 :=
      pow_ne_zero 3 (by rw [← hBc]; exact hB_ne)
    have hCκ_ne : (MvPolynomial.C κ : MvPolynomial (Fin 2) L) ≠ 0 :=
      fun h0 => hκ_ne (by simpa using congrArg (fun G => G.coeff 0) h0)
    exact mul_ne_zero hCκ_ne hB3_ne hJB
  have hW_sub_ne : ∀ α : L, Wpoly - MvPolynomial.C α ≠ 0 := by
    intro α h0
    have hW_eq : Wpoly = MvPolynomial.C α := sub_eq_zero.mp h0
    rw [hW_eq, jacobianBracket_C_right, mul_zero] at hJB
    have hCκ_ne : (MvPolynomial.C κ : MvPolynomial (Fin 2) L) ≠ 0 :=
      fun h => hκ_ne (by simpa using congrArg (fun G => G.coeff 0) h)
    exact mul_ne_zero hCκ_ne (pow_ne_zero 3 hB_ne) hJB
  -- Helper: exact prime-power extraction in MvPolynomial (Fin 2) L:
  have hfactor : ∀ (π G : MvPolynomial (Fin 2) L), Irreducible π → G ≠ 0 →
      ∃ (k : ℕ) (Q : MvPolynomial (Fin 2) L), Q ≠ 0 ∧ ¬ (π ∣ Q) ∧ G = π ^ k * Q := by
    intro π G0 hπ_irr hG0_ne
    have hπ_ne : π ≠ 0 := hπ_irr.ne_zero
    have hπ_td : 0 < π.totalDegree := by
      by_contra hle
      have h0 := Nat.eq_zero_of_not_pos hle
      have hπC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
      have hc : π.coeff 0 ≠ 0 := fun h => hπ_ne (by rw [hπC, h, map_zero])
      exact hπ_irr.not_isUnit (hπC ▸ (Ne.isUnit hc).map MvPolynomial.C)
    have haux : ∀ (n : ℕ) (G : MvPolynomial (Fin 2) L),
        G ≠ 0 → G.totalDegree = n →
        ∃ (k : ℕ) (Q : MvPolynomial (Fin 2) L), Q ≠ 0 ∧ ¬ (π ∣ Q) ∧ G = π ^ k * Q := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro G hG_ne hn
        by_cases hdvd : π ∣ G
        · rcases hdvd with ⟨G₁, rfl⟩
          have hG₁_ne : G₁ ≠ 0 := right_ne_zero_of_mul hG_ne
          have htd := MvPolynomial.totalDegree_mul_of_isDomain hπ_ne hG₁_ne
          obtain ⟨k, Q, hQ_ne, hndvd, hG₁_eq⟩ := ih G₁.totalDegree (by omega) G₁ hG₁_ne rfl
          refine ⟨k + 1, Q, hQ_ne, hndvd, ?_⟩
          rw [hG₁_eq, pow_succ', mul_assoc]
        · exact ⟨0, G, hG_ne, hdvd, by simp⟩
    exact haux G0.totalDegree G0 hG0_ne rfl
  have haeval_sub_eval_dvd : ∀ (f : Polynomial L) (α : L),
      Wpoly - MvPolynomial.C α ∣
        Polynomial.aeval Wpoly f - MvPolynomial.C (Polynomial.eval α f) := by
    intro f α
    have hroot : Polynomial.IsRoot (f - Polynomial.C (Polynomial.eval α f)) α := by
      simp [Polynomial.IsRoot]
    rcases Polynomial.dvd_iff_isRoot.mpr hroot with ⟨g, hg⟩
    have h1 := congrArg (Polynomial.aeval Wpoly) hg
    simp only [map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      MvPolynomial.algebraMap_eq] at h1
    exact ⟨Polynomial.aeval Wpoly g, h1⟩
  have hndvd_aeval_of_eval_ne : ∀ {π : MvPolynomial (Fin 2) L} {f : Polynomial L} {α : L},
      Irreducible π → π ∣ Wpoly - MvPolynomial.C α → Polynomial.eval α f ≠ 0 →
      ¬ (π ∣ Polynomial.aeval Wpoly f) := by
    intro π f α hπ_irr hπ_W hfev hπ_f
    have hπ_sub : π ∣ Polynomial.aeval Wpoly f - MvPolynomial.C (Polynomial.eval α f) :=
      dvd_trans hπ_W (haeval_sub_eval_dvd f α)
    have hπ_C : π ∣ MvPolynomial.C (Polynomial.eval α f) := by
      have hid : MvPolynomial.C (Polynomial.eval α f) =
          Polynomial.aeval Wpoly f -
            (Polynomial.aeval Wpoly f - MvPolynomial.C (Polynomial.eval α f)) := by ring
      rw [hid]
      exact dvd_sub hπ_f hπ_sub
    exact hπ_irr.not_isUnit
      (isUnit_of_dvd_unit hπ_C ((Ne.isUnit hfev).map MvPolynomial.C))
  have hpow_dvd_le : ∀ {π Q : MvPolynomial (Fin 2) L} {a b : ℕ},
      Irreducible π → ¬ (π ∣ Q) → π ^ a ∣ π ^ b * Q → a ≤ b := by
    intro π Q a
    induction a with
    | zero => intros; omega
    | succ a ih =>
      intro b hπ_irr hndvd hdvd
      have hπ_prime : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ_irr
      cases b with
      | zero =>
        exfalso
        rw [pow_zero, one_mul, pow_succ'] at hdvd
        exact hndvd (dvd_of_mul_right_dvd hdvd)
      | succ b =>
        rw [pow_succ', pow_succ', mul_assoc] at hdvd
        have h1 : π ^ a ∣ π ^ b * Q :=
          (mul_dvd_mul_iff_left hπ_irr.ne_zero).mp hdvd
        exact Nat.succ_le_succ (ih hπ_irr hndvd h1)
  -- Step 4: Local multiplicity structure at any irreducible factor π ∣ B:
  have hB_root_structure : ∀ {π : MvPolynomial (Fin 2) L}, Irreducible π → π ∣ B →
      ∃ (α : L) (mα : ℕ) (Brest : MvPolynomial (Fin 2) L),
        1 ≤ mα ∧
        π ∣ Wpoly - MvPolynomial.C α ∧
        B = (Wpoly - MvPolynomial.C α) ^ mα * Brest ∧
        IsRelPrime (Wpoly - MvPolynomial.C α) Brest := by
    intro π hπ_irr hπ_B
    have hπ_prime : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ_irr
    have hπ_Cu : π ∣ MvPolynomial.C a₀ * Polynomial.aeval Wpoly u :=
      dvd_trans hπ_B ⟨F₁ - Polynomial.aeval Wpoly p, hEqu.symm⟩
    have hπ_u : π ∣ Polynomial.aeval Wpoly u := by
      rcases hπ_prime.dvd_mul.mp hπ_Cu with hC | hu_dvd
      · exact False.elim (hπ_irr.not_isUnit
          (isUnit_of_dvd_unit hC ((Ne.isUnit ha₀_ne).map MvPolynomial.C)))
      · exact hu_dvd
    obtain ⟨α, hπ_W⟩ := exists_dvd_sub_C_of_prime_dvd_aeval hπ_prime hu hπ_u
    have hv_ne : v ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hpar
      exact mul_ne_zero (fun hq0 => hwr (by simp [hq0])) hu hpar.symm
    obtain ⟨mu, u₀, hu₀_ev, hu_eq⟩ := exists_pow_X_sub_C_mul_of_ne_zero α hu
    obtain ⟨mv, v₀, hv₀_ev, hv_eq⟩ := exists_pow_X_sub_C_mul_of_ne_zero α hv_ne
    obtain ⟨kα, R₀, hR₀_ev, hR_eq⟩ := exists_pow_X_sub_C_mul_of_ne_zero α hRwr_ne
    let mα := min mu mv
    have h2m_le_k : 2 * mα ≤ kα := by
      let u₁ := (Polynomial.X - Polynomial.C α) ^ (mu - mα) * u₀
      let v₁ := (Polynomial.X - Polynomial.C α) ^ (mv - mα) * v₀
      have hu_m : u = (Polynomial.X - Polynomial.C α) ^ mα * u₁ := by
        dsimp [u₁]
        rw [← mul_assoc, ← pow_add, show mα + (mu - mα) = mu by dsimp [mα]; omega, hu_eq]
      have hv_m : v = (Polynomial.X - Polynomial.C α) ^ mα * v₁ := by
        dsimp [v₁]
        rw [← mul_assoc, ← pow_add, show mα + (mv - mα) = mv by dsimp [mα]; omega, hv_eq]
      have hwr_m : Rwr = (Polynomial.X - Polynomial.C α) ^ (2 * mα) *
          (u₁ * v₁.derivative - v₁ * u₁.derivative) := by
        dsimp [Rwr]
        conv_lhs => rw [hu_m, hv_m]
        exact wronskian_mul_X_sub_C_pow α mα u₁ v₁
      have hdvd_R : (Polynomial.X - Polynomial.C α) ^ (2 * mα) ∣
          (Polynomial.X - Polynomial.C α) ^ kα * R₀ := by
        rw [← hR_eq, hwr_m]
        exact dvd_mul_right _ _
      -- deduce 2 * mα ≤ kα in Polynomial L:
      have hlin_irr : Irreducible (Polynomial.X - Polynomial.C α) :=
        Polynomial.irreducible_X_sub_C α
      have hlin_ndvd : ¬ (Polynomial.X - Polynomial.C α ∣ R₀) :=
        fun hd => hR₀_ev (Polynomial.dvd_iff_isRoot.mp hd)
      have hle_poly : ∀ (a b : ℕ),
          (Polynomial.X - Polynomial.C α) ^ a ∣ (Polynomial.X - Polynomial.C α) ^ b * R₀ →
          a ≤ b := by
        intro a
        induction a with
        | zero => intros; omega
        | succ a ih =>
          intro b hd
          cases b with
          | zero =>
            rw [pow_zero, one_mul, pow_succ'] at hd
            exact False.elim (hlin_ndvd (dvd_of_mul_right_dvd hd))
          | succ b =>
            rw [pow_succ', pow_succ', mul_assoc] at hd
            exact Nat.succ_le_succ
              (ih b ((mul_dvd_mul_iff_left hlin_irr.ne_zero).mp hd))
      exact hle_poly (2 * mα) kα hdvd_R
    -- Local exact exponents at ANY irreducible π' dividing both B and Wpoly - C α:
    have hlocal_exact : ∀ {π' : MvPolynomial (Fin 2) L},
        Irreducible π' → π' ∣ B → π' ∣ Wpoly - MvPolynomial.C α →
        1 ≤ mα ∧ π' ^ mα ∣ B ∧ ¬ (π' ^ (mα + 1) ∣ B) ∧ ¬ (π' ^ 2 ∣ Wpoly - MvPolynomial.C α) := by
      intro π' hπ'_irr hπ'_B hπ'_W
      have hπ'_prime : Prime π' := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ'_irr
      obtain ⟨b, QB, hQB_ne, hQB_ndvd, hB_fac⟩ := hfactor π' B hπ'_irr hB_ne
      obtain ⟨r, QW, hQW_ne, hQW_ndvd, hW_fac⟩ := hfactor π' (Wpoly - MvPolynomial.C α)
        hπ'_irr (hW_sub_ne α)
      have hb_pos : 1 ≤ b := by
        by_contra h0
        have hb0 : b = 0 := by omega
        rw [hb0, pow_zero, one_mul] at hB_fac
        exact hQB_ndvd (hB_fac ▸ hπ'_B)
      have hr_pos : 1 ≤ r := by
        by_contra h0
        have hr0 : r = 0 := by omega
        rw [hr0, pow_zero, one_mul] at hW_fac
        exact hQW_ndvd (hW_fac ▸ hπ'_W)
      have haev_u : Polynomial.aeval Wpoly u =
          π' ^ (mu * r) * (QW ^ mu * Polynomial.aeval Wpoly u₀) := by
        conv_lhs => rw [hu_eq]
        simp only [map_mul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
          MvPolynomial.algebraMap_eq]
        rw [hW_fac, mul_pow, ← pow_mul]
        ring
      have haev_v : Polynomial.aeval Wpoly v =
          π' ^ (mv * r) * (QW ^ mv * Polynomial.aeval Wpoly v₀) := by
        conv_lhs => rw [hv_eq]
        simp only [map_mul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
          MvPolynomial.algebraMap_eq]
        rw [hW_fac, mul_pow, ← pow_mul]
        ring
      have haev_R : Polynomial.aeval Wpoly Rwr =
          π' ^ (kα * r) * (QW ^ kα * Polynomial.aeval Wpoly R₀) := by
        conv_lhs => rw [hR_eq]
        simp only [map_mul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
          MvPolynomial.algebraMap_eq]
        rw [hW_fac, mul_pow, ← pow_mul]
        ring
      have hndvd_Ca0 : ¬ (π' ∣ MvPolynomial.C a₀) := fun hd =>
        hπ'_irr.not_isUnit (isUnit_of_dvd_unit hd ((Ne.isUnit ha₀_ne).map MvPolynomial.C))
      have hndvd_uprod : ¬ (π' ∣ MvPolynomial.C a₀ * (QW ^ mu * Polynomial.aeval Wpoly u₀)) := by
        intro hd
        rcases hπ'_prime.dvd_mul.mp hd with h1 | h2
        · exact hndvd_Ca0 h1
        · rcases hπ'_prime.dvd_mul.mp h2 with h21 | h22
          · exact hQW_ndvd (hπ'_prime.dvd_of_dvd_pow h21)
          · exact hndvd_aeval_of_eval_ne hπ'_irr hπ'_W hu₀_ev h22
      have hndvd_vprod : ¬ (π' ∣ MvPolynomial.C a₀ * (QW ^ mv * Polynomial.aeval Wpoly v₀)) := by
        intro hd
        rcases hπ'_prime.dvd_mul.mp hd with h1 | h2
        · exact hndvd_Ca0 h1
        · rcases hπ'_prime.dvd_mul.mp h2 with h21 | h22
          · exact hQW_ndvd (hπ'_prime.dvd_of_dvd_pow h21)
          · exact hndvd_aeval_of_eval_ne hπ'_irr hπ'_W hv₀_ev h22
      have hb_le_mu : b ≤ mu * r := by
        apply hpow_dvd_le hπ'_irr hndvd_uprod
        refine ⟨QB * (F₁ - Polynomial.aeval Wpoly p), ?_⟩
        calc π' ^ (mu * r) * (MvPolynomial.C a₀ * (QW ^ mu * Polynomial.aeval Wpoly u₀))
            = MvPolynomial.C a₀ * Polynomial.aeval Wpoly u := by rw [haev_u]; ring
          _ = B * (F₁ - Polynomial.aeval Wpoly p) := hEqu.symm
          _ = π' ^ b * (QB * (F₁ - Polynomial.aeval Wpoly p)) := by rw [hB_fac]; ring
      have hb_le_mv : b ≤ mv * r := by
        apply hpow_dvd_le hπ'_irr hndvd_vprod
        refine ⟨QB * (F₂ - Polynomial.aeval Wpoly q), ?_⟩
        calc π' ^ (mv * r) * (MvPolynomial.C a₀ * (QW ^ mv * Polynomial.aeval Wpoly v₀))
            = MvPolynomial.C a₀ * Polynomial.aeval Wpoly v := by rw [haev_v]; ring
          _ = B * (F₂ - Polynomial.aeval Wpoly q) := hEqv.symm
          _ = π' ^ b * (QB * (F₂ - Polynomial.aeval Wpoly q)) := by rw [hB_fac]; ring
      have hb_eq_mr : b = mα * r := by
        have hle : b ≤ mα * r := by
          dsimp [mα]
          rcases min_cases mu mv with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]
          · exact hb_le_mu
          · exact hb_le_mv
        by_contra hne
        have hlt : b + 1 ≤ mα * r := by omega
        have hlt_u : b + 1 ≤ mu * r :=
          le_trans hlt (Nat.mul_le_mul_right r (min_le_left mu mv))
        have hlt_v : b + 1 ≤ mv * r :=
          le_trans hlt (Nat.mul_le_mul_right r (min_le_right mu mv))
        have hdvd_F₁p : π' ∣ F₁ - Polynomial.aeval Wpoly p := by
          have h1 : π' ^ b * (QB * (F₁ - Polynomial.aeval Wpoly p)) =
              π' ^ b * (π' * (π' ^ (mu * r - (b + 1)) *
                MvPolynomial.C a₀ * (QW ^ mu * Polynomial.aeval Wpoly u₀))) := by
            calc π' ^ b * (QB * (F₁ - Polynomial.aeval Wpoly p))
                = B * (F₁ - Polynomial.aeval Wpoly p) := by rw [hB_fac]; ring
              _ = MvPolynomial.C a₀ * Polynomial.aeval Wpoly u := hEqu
              _ = MvPolynomial.C a₀ *
                    (π' ^ (mu * r) * (QW ^ mu * Polynomial.aeval Wpoly u₀)) := by rw [haev_u]
              _ = π' ^ (b + 1 + (mu * r - (b + 1))) *
                    (MvPolynomial.C a₀ * (QW ^ mu * Polynomial.aeval Wpoly u₀)) := by
                  rw [show b + 1 + (mu * r - (b + 1)) = mu * r by omega]; ring
              _ = _ := by rw [pow_add, pow_succ]; ring
          have h2 := mul_left_cancel₀ (pow_ne_zero b hπ'_irr.ne_zero) h1
          have h3 : π' ∣ QB * (F₁ - Polynomial.aeval Wpoly p) := ⟨_, h2⟩
          exact (hπ'_prime.dvd_mul.mp h3).resolve_left hQB_ndvd
        have hdvd_F₂q : π' ∣ F₂ - Polynomial.aeval Wpoly q := by
          have h1 : π' ^ b * (QB * (F₂ - Polynomial.aeval Wpoly q)) =
              π' ^ b * (π' * (π' ^ (mv * r - (b + 1)) *
                MvPolynomial.C a₀ * (QW ^ mv * Polynomial.aeval Wpoly v₀))) := by
            calc π' ^ b * (QB * (F₂ - Polynomial.aeval Wpoly q))
                = B * (F₂ - Polynomial.aeval Wpoly q) := by rw [hB_fac]; ring
              _ = MvPolynomial.C a₀ * Polynomial.aeval Wpoly v := hEqv
              _ = MvPolynomial.C a₀ *
                    (π' ^ (mv * r) * (QW ^ mv * Polynomial.aeval Wpoly v₀)) := by rw [haev_v]
              _ = π' ^ (b + 1 + (mv * r - (b + 1))) *
                    (MvPolynomial.C a₀ * (QW ^ mv * Polynomial.aeval Wpoly v₀)) := by
                  rw [show b + 1 + (mv * r - (b + 1)) = mv * r by omega]; ring
              _ = _ := by rw [pow_add, pow_succ]; ring
          have h2 := mul_left_cancel₀ (pow_ne_zero b hπ'_irr.ne_zero) h1
          have h3 : π' ∣ QB * (F₂ - Polynomial.aeval Wpoly q) := ⟨_, h2⟩
          exact (hπ'_prime.dvd_mul.mp h3).resolve_left hQB_ndvd
        have hdvd_F₁c : π' ∣ F₁ - MvPolynomial.C (Polynomial.eval α p) := by
          have hid : F₁ - MvPolynomial.C (Polynomial.eval α p) =
              (F₁ - Polynomial.aeval Wpoly p) +
                (Polynomial.aeval Wpoly p - MvPolynomial.C (Polynomial.eval α p)) := by ring
          rw [hid]
          exact dvd_add hdvd_F₁p (dvd_trans hπ'_W (haeval_sub_eval_dvd p α))
        have hdvd_F₂c : π' ∣ F₂ - MvPolynomial.C (Polynomial.eval α q) := by
          have hid : F₂ - MvPolynomial.C (Polynomial.eval α q) =
              (F₂ - Polynomial.aeval Wpoly q) +
                (Polynomial.aeval Wpoly q - MvPolynomial.C (Polynomial.eval α q)) := by ring
          rw [hid]
          exact dvd_add hdvd_F₂q (dvd_trans hπ'_W (haeval_sub_eval_dvd q α))
        have hdvd_jb := dvd_jacobianBracket_of_dvd_sub_C hdvd_F₁c hdvd_F₂c
        rw [hjb_F] at hdvd_jb
        exact hπ'_irr.not_isUnit
          (isUnit_of_dvd_unit hdvd_jb ((Ne.isUnit hκ_ne).map MvPolynomial.C))
      have hmα_pos : 1 ≤ mα := by
        by_contra h0
        have hm0 : mα = 0 := by omega
        rw [hm0, zero_mul] at hb_eq_mr
        omega
      have hdvd_jbBW : π' ^ (b + r - 1) ∣ jacobianBracket B Wpoly :=
        pow_dvd_jacobianBracket_of_pow_dvd hb_pos hr_pos ⟨QB, hB_fac⟩ ⟨QW, hW_fac⟩
      rcases hdvd_jbBW with ⟨QJB, hJB_BW⟩
      have hndvd_LHS : ¬ (π' ∣ MvPolynomial.C κ * QB ^ 3) := by
        intro hd
        rcases hπ'_prime.dvd_mul.mp hd with h1 | h2
        · exact hπ'_irr.not_isUnit
            (isUnit_of_dvd_unit h1 ((Ne.isUnit hκ_ne).map MvPolynomial.C))
        · exact hQB_ndvd (hπ'_prime.dvd_of_dvd_pow h2)
      have hle_3b : kα * r + (b + r - 1) ≤ 3 * b := by
        apply hpow_dvd_le hπ'_irr hndvd_LHS
        refine ⟨-MvPolynomial.C (a₀ ^ 2) * (QW ^ kα * Polynomial.aeval Wpoly R₀) * QJB, ?_⟩
        calc π' ^ (3 * b) * (MvPolynomial.C κ * QB ^ 3)
            = MvPolynomial.C κ * B ^ 3 := by
              rw [hB_fac, mul_pow, ← pow_mul, show b * 3 = 3 * b by omega]; ring
          _ = -MvPolynomial.C (a₀ ^ 2) * Polynomial.aeval Wpoly Rwr *
                jacobianBracket B Wpoly := hJB
          _ = -MvPolynomial.C (a₀ ^ 2) *
                (π' ^ (kα * r) * (QW ^ kα * Polynomial.aeval Wpoly R₀)) *
                (π' ^ (b + r - 1) * QJB) := by rw [haev_R, hJB_BW]
          _ = π' ^ (kα * r + (b + r - 1)) *
                (-MvPolynomial.C (a₀ ^ 2) * (QW ^ kα * Polynomial.aeval Wpoly R₀) * QJB) := by
              rw [pow_add]; ring
      have h2b_le_kr : 2 * b ≤ kα * r := by
        rw [hb_eq_mr, ← mul_assoc]
        exact Nat.mul_le_mul_right r h2m_le_k
      have hr_eq_1 : r = 1 := by omega
      have hb_eq_mα : b = mα := by rw [hb_eq_mr, hr_eq_1, mul_one]
      refine ⟨hmα_pos, ⟨QB, by rw [← hb_eq_mα]; exact hB_fac⟩, ?_, ?_⟩
      · intro hd
        rw [← hb_eq_mα, hB_fac] at hd
        have := hpow_dvd_le hπ'_irr hQB_ndvd hd
        omega
      · intro hd
        rw [hW_fac, hr_eq_1] at hd
        have := hpow_dvd_le hπ'_irr hQW_ndvd hd
        omega
    obtain ⟨hmα_pos, _, _, _⟩ := hlocal_exact hπ_irr hπ_B hπ_W
    have hkα_pos : 1 ≤ kα := by omega
    -- Every irreducible factor π' of Wpoly - C α divides B (via hJB):
    have hall_W_in_B : ∀ {π' : MvPolynomial (Fin 2) L},
        Irreducible π' → π' ∣ Wpoly - MvPolynomial.C α → π' ∣ B := by
      intro π' hπ'_irr hπ'_W
      have hπ'_prime : Prime π' := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ'_irr
      have hW_R : Wpoly - MvPolynomial.C α ∣ Polynomial.aeval Wpoly Rwr := by
        rw [hR_eq, map_mul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
          MvPolynomial.algebraMap_eq]
        exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
      have hπ'_LHS : π' ∣ MvPolynomial.C κ * B ^ 3 := by
        rw [hJB]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_trans hπ'_W hW_R) _) _
      rcases hπ'_prime.dvd_mul.mp hπ'_LHS with hC | hB3
      · exact False.elim (hπ'_irr.not_isUnit
          (isUnit_of_dvd_unit hC ((Ne.isUnit hκ_ne).map MvPolynomial.C)))
      · exact hπ'_prime.dvd_of_dvd_pow hB3
    have hW_sqf : Squarefree (Wpoly - MvPolynomial.C α) := by
      intro x hx
      by_contra hnu
      have hx_ne : x ≠ 0 := by
        rintro rfl
        simp at hx
        exact hW_sub_ne α hx
      obtain ⟨π', hπ'_irr, hπ'_x⟩ := WfDvdMonoid.exists_irreducible_factor hnu hx_ne
      have hπ'_sq : π' ^ 2 ∣ Wpoly - MvPolynomial.C α := by
        rw [pow_two]
        exact dvd_trans (mul_dvd_mul hπ'_x hπ'_x) hx
      have hπ'_W : π' ∣ Wpoly - MvPolynomial.C α :=
        dvd_trans (dvd_pow_self π' (by decide)) hπ'_sq
      obtain ⟨_, _, _, hnot_sq⟩ := hlocal_exact hπ'_irr (hall_W_in_B hπ'_irr hπ'_W) hπ'_W
      exact hnot_sq hπ'_sq
    -- Prove (Wpoly - C α) ^ j ∣ B for all j ≤ mα:
    have hpow_W_dvd_B : ∀ j : ℕ, j ≤ mα → (Wpoly - MvPolynomial.C α) ^ j ∣ B := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj1
        rcases ih (by omega) with ⟨Bj, hBj⟩
        have hW_dvd_Bj : Wpoly - MvPolynomial.C α ∣ Bj := by
          apply dvd_of_squarefree_of_forall_irreducible_dvd (hW_sub_ne α) hW_sqf
          intro π' hπ'_irr hπ'_W
          have hπ'_prime : Prime π' := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ'_irr
          obtain ⟨_, hπ'_mα, _, _⟩ := hlocal_exact hπ'_irr (hall_W_in_B hπ'_irr hπ'_W) hπ'_W
          have hπ'_j1 : π' ^ (j + 1) ∣ B :=
            dvd_trans (pow_dvd_pow π' hj1) hπ'_mα
          have hπ'_Wj : π' ^ j ∣ (Wpoly - MvPolynomial.C α) ^ j := pow_dvd_pow_of_dvd hπ'_W j
          rcases hπ'_Wj with ⟨Qj, hQj⟩
          have hQj_ndvd : ¬ (π' ∣ Qj) := by
            intro hπ'_Qj
            have hsq_Wj : π' ^ (j + 1) ∣ (Wpoly - MvPolynomial.C α) ^ j := by
              rcases hπ'_Qj with ⟨Q', rfl⟩
              exact ⟨Q', by rw [hQj, pow_succ]; ring⟩
            -- In UFD, Squarefree S → ¬ (π'^(j+1) ∣ S^j) when j ≥ 1, wait: what if j = 0?
            -- For j = 0, Qj = 1, ¬ (π' ∣ 1) directly! For j ≥ 1, extract factor of Wpoly - C α:
            rcases hπ'_W with ⟨Wrest, hWrest⟩
            have hWrest_ndvd : ¬ (π' ∣ Wrest) := by
              rintro ⟨W', rfl⟩
              exact hπ'_irr.not_isUnit (hW_sqf π' ⟨W', by rw [hWrest]; ring⟩)
            have hWj_eq : (Wpoly - MvPolynomial.C α) ^ j = π' ^ j * Wrest ^ j := by
              rw [hWrest, mul_pow]
            have hWrest_pow_ndvd : ¬ (π' ∣ Wrest ^ j) := fun hd =>
              hWrest_ndvd (hπ'_prime.dvd_of_dvd_pow hd)
            have := hpow_dvd_le hπ'_irr hWrest_pow_ndvd (by rwa [← hWj_eq])
            omega
          rw [hBj, hQj, mul_assoc] at hπ'_j1
          rw [pow_succ] at hπ'_j1
          have hcancel : π' ∣ Qj * Bj :=
            (mul_dvd_mul_iff_left (pow_ne_zero j hπ'_irr.ne_zero)).mp (by
              simpa [mul_assoc] using hπ'_j1)
          exact (hπ'_prime.dvd_mul.mp hcancel).resolve_left hQj_ndvd
        rcases hW_dvd_Bj with ⟨Bj1, rfl⟩
        exact ⟨Bj1, by rw [hBj, pow_succ]; ring⟩
    rcases hpow_W_dvd_B mα (le_refl mα) with ⟨Brest, hBrest⟩
    refine ⟨α, mα, Brest, hmα_pos, hπ_W, hBrest, ?_⟩
    intro d hdW hdBrest
    by_contra hd_nu
    have hd_ne : d ≠ 0 := by
      rintro rfl; simp at hdW; exact hW_sub_ne α hdW
    obtain ⟨π', hπ'_irr, hπ'_d⟩ := WfDvdMonoid.exists_irreducible_factor hd_nu hd_ne
    have hπ'_W : π' ∣ Wpoly - MvPolynomial.C α := dvd_trans hπ'_d hdW
    have hπ'_Brest : π' ∣ Brest := dvd_trans hπ'_d hdBrest
    obtain ⟨_, _, hnot_mα1, _⟩ := hlocal_exact hπ'_irr (hall_W_in_B hπ'_irr hπ'_W) hπ'_W
    have hπ'_mα1 : π' ^ (mα + 1) ∣ B := by
      rw [hBrest, pow_succ]
      exact mul_dvd_mul (pow_dvd_pow_of_dvd hπ'_W mα) hπ'_Brest
    exact hnot_mα1 hπ'_mα1
  -- Step 5: Inductive peeling proves B = Polynomial.aeval Wpoly Q₀, so [B, Wpoly] = 0!
  have hex_Q₀ : ∀ (n : ℕ) (D : MvPolynomial (Fin 2) L) (Prem : Polynomial L),
      D.totalDegree = n →
      B = Polynomial.aeval Wpoly Prem * D →
      IsRelPrime (Polynomial.aeval Wpoly Prem) D →
      ∃ Q₀ : Polynomial L, B = Polynomial.aeval Wpoly Q₀ := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro D Prem htd hBD hrel_PD
      have hD_ne : D ≠ 0 := right_ne_zero_of_mul (hBD ▸ hB_ne)
      by_cases hDu : IsUnit D
      · rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced] at hDu
        rcases hDu with ⟨c, _, hDc⟩
        refine ⟨Prem * Polynomial.C c, ?_⟩
        rw [map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, ← hDc, hBD]
      · obtain ⟨π, hπ_irr, hπ_D⟩ := WfDvdMonoid.exists_irreducible_factor hDu hD_ne
        have hπ_B : π ∣ B := dvd_trans hπ_D ⟨Polynomial.aeval Wpoly Prem, by rw [hBD]; ring⟩
        obtain ⟨α, mα, Brest, hmα_pos, hπ_W, hB_split, hrel_WBrest⟩ :=
          hB_root_structure hπ_irr hπ_B
        have hPrem_ev_ne : Polynomial.eval α Prem ≠ 0 := by
          intro hev0
          rcases Polynomial.dvd_iff_isRoot.mpr hev0 with ⟨Prem1, hPrem1⟩
          have hW_Prem : Wpoly - MvPolynomial.C α ∣ Polynomial.aeval Wpoly Prem := by
            rw [hPrem1, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
              MvPolynomial.algebraMap_eq]
            exact dvd_mul_right _ _
          exact hπ_irr.not_isUnit (hrel_PD (dvd_trans hπ_W hW_Prem) hπ_D)
        have hrel_W_Prem : IsRelPrime (Wpoly - MvPolynomial.C α) (Polynomial.aeval Wpoly Prem) := by
          intro d hdW hdPrem
          by_contra hd_nu
          have hd_ne : d ≠ 0 := by rintro rfl; simp at hdW; exact hW_sub_ne α hdW
          obtain ⟨π', hπ'_irr, hπ'_d⟩ := WfDvdMonoid.exists_irreducible_factor hd_nu hd_ne
          exact hndvd_aeval_of_eval_ne hπ'_irr (dvd_trans hπ'_d hdW) hPrem_ev_ne
            (dvd_trans hπ'_d hdPrem)
        have hWm_dvd_D : (Wpoly - MvPolynomial.C α) ^ mα ∣ D := by
          have hdvd_prod : (Wpoly - MvPolynomial.C α) ^ mα ∣
              Polynomial.aeval Wpoly Prem * D := ⟨Brest, by rw [← hBD, hB_split]⟩
          exact (hrel_W_Prem.pow_left (m := mα)).dvd_of_dvd_mul_left hdvd_prod
        rcases hWm_dvd_D with ⟨D', rfl⟩
        have hWm_ne : (Wpoly - MvPolynomial.C α) ^ mα ≠ 0 :=
          pow_ne_zero mα (hW_sub_ne α)
        have hD'_ne : D' ≠ 0 := right_ne_zero_of_mul hD_ne
        have hBrest_eq : Brest = Polynomial.aeval Wpoly Prem * D' := by
          apply mul_left_cancel₀ hWm_ne
          calc (Wpoly - MvPolynomial.C α) ^ mα * Brest
              = B := hB_split.symm
            _ = Polynomial.aeval Wpoly Prem * ((Wpoly - MvPolynomial.C α) ^ mα * D') := hBD
            _ = (Wpoly - MvPolynomial.C α) ^ mα * (Polynomial.aeval Wpoly Prem * D') := by ring
        let Prem' := Prem * (Polynomial.X - Polynomial.C α) ^ mα
        have haev_Prem' : Polynomial.aeval Wpoly Prem' =
            Polynomial.aeval Wpoly Prem * (Wpoly - MvPolynomial.C α) ^ mα := by
          dsimp [Prem']
          simp [map_mul, map_pow, map_sub, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
        have hBD' : B = Polynomial.aeval Wpoly Prem' * D' := by
          rw [haev_Prem', mul_assoc, hBD]
        have hrel_Prem_D' : IsRelPrime (Polynomial.aeval Wpoly Prem) D' :=
          fun d hd1 hd2 => hrel_PD hd1 (dvd_mul_of_dvd_right hd2 _)
        have hrel_W_D' : IsRelPrime ((Wpoly - MvPolynomial.C α) ^ mα) D' := by
          refine (hrel_WBrest.pow_left (m := mα)).of_dvd_right ?_
          exact ⟨Polynomial.aeval Wpoly Prem, by rw [hBrest_eq]; ring⟩
        have hrel_PD' : IsRelPrime (Polynomial.aeval Wpoly Prem') D' := by
          rw [haev_Prem']
          exact hrel_Prem_D'.mul_left hrel_W_D'
        have hW_td : 0 < (Wpoly - MvPolynomial.C α).totalDegree := by
          have hπ_td : 0 < π.totalDegree := by
            by_contra hle
            have h0 := Nat.eq_zero_of_not_pos hle
            have hπC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
            have hc : π.coeff 0 ≠ 0 := fun h => hπ_irr.ne_zero (by rw [hπC, h, map_zero])
            exact hπ_irr.not_isUnit (hπC ▸ (Ne.isUnit hc).map MvPolynomial.C)
          rcases hπ_W with ⟨QW0, hQW0⟩
          have hQW0_ne : QW0 ≠ 0 := right_ne_zero_of_mul (hQW0 ▸ hW_sub_ne α)
          have := MvPolynomial.totalDegree_mul_of_isDomain hπ_irr.ne_zero hQW0_ne
          rw [← hQW0] at this
          omega
        have hWm_td : 0 < ((Wpoly - MvPolynomial.C α) ^ mα).totalDegree := by
          obtain ⟨k0, hk0⟩ : ∃ k0, mα = k0 + 1 := ⟨mα - 1, by omega⟩
          rw [hk0, pow_succ', MvPolynomial.totalDegree_mul_of_isDomain
            (hW_sub_ne α) (pow_ne_zero k0 (hW_sub_ne α))]
          omega
        have htd_mul := MvPolynomial.totalDegree_mul_of_isDomain hWm_ne hD'_ne
        exact ih D'.totalDegree (by omega) D' Prem' rfl hBD' hrel_PD'
  obtain ⟨Q₀, hB_Q₀⟩ := hex_Q₀ B.totalDegree B 1 rfl (by simp)
    (by rw [map_one]; exact isRelPrime_one_left)
  have hJB_BW0 : jacobianBracket B Wpoly = 0 := by
    rw [hB_Q₀, jacobianBracket_aeval_poly_left, jacobianBracket_self, mul_zero]
  rw [hJB_BW0, mul_zero] at hJB
  have hCκ_ne : (MvPolynomial.C κ : MvPolynomial (Fin 2) L) ≠ 0 :=
    fun h => hκ_ne (by simpa using congrArg (fun G => G.coeff 0) h)
  exact mul_ne_zero hCκ_ne (pow_ne_zero 3 hB_ne) hJB

/-- **Unconditional Rational-Input Planar Tangent Sweep Exclusion over Arbitrary Characteristic-Zero
Fields**:
over **any** characteristic-zero field `K` (without requiring algebraic closure), no rational
functions `Γ, W ∈ K(x, y)` can ever map `(p(W) + Γ u(W), q(W) + Γ v(W))` to a planar Keller pair
in `K[x, y]²`. -/
theorem not_isPlanarKellerPair_of_rational_sweep {K : Type*} [Field K] [CharZero K]
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (Γ W : FractionRing (MvPolynomial (Fin 2) K))
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      Polynomial.aeval W p + Γ * Polynomial.aeval W u)
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      Polynomial.aeval W q + Γ * Polynomial.aeval W v) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  intro hK
  let L := AlgebraicClosure K
  let iKL : K →+* L := algebraMap K L
  have hiKL_inj : Function.Injective iKL := iKL.injective
  let mapP : Polynomial K →+* Polynomial L := Polynomial.mapRingHom iKL
  let mapM : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) L := MvPolynomial.map iKL
  have hmapP_inj : Function.Injective mapP := Polynomial.map_injective iKL hiKL_inj
  have hmapM_inj : Function.Injective mapM := MvPolynomial.map_injective iKL hiKL_inj
  let amK := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
  let amL := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  have hinjL := IsFractionRing.injective (MvPolynomial (Fin 2) L)
    (FractionRing (MvPolynomial (Fin 2) L))
  have hunitL : ∀ y : nonZeroDivisors (MvPolynomial (Fin 2) K),
      IsUnit ((amL.comp mapM) y) := by
    intro y
    rw [isUnit_iff_ne_zero]
    intro h0
    have hy : (y : MvPolynomial (Fin 2) K) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp y.2
    have h0' : amL (mapM (y : MvPolynomial (Fin 2) K)) = amL 0 := by
      simpa only [RingHom.comp_apply, map_zero] using h0
    have h1 : mapM (y : MvPolynomial (Fin 2) K) = mapM 0 := by
      rw [hinjL h0', map_zero]
    exact hy (hmapM_inj h1)
  let liftF : FractionRing (MvPolynomial (Fin 2) K) →+*
      FractionRing (MvPolynomial (Fin 2) L) := IsLocalization.lift hunitL
  have hlift_am : ∀ G : MvPolynomial (Fin 2) K, liftF (amK G) = amL (mapM G) := fun G =>
    IsLocalization.lift_eq hunitL G
  have hlift_aeval : ∀ (z : FractionRing (MvPolynomial (Fin 2) K)) (f : Polynomial K),
      liftF (Polynomial.aeval z f) = Polynomial.aeval (liftF z) (mapP f) := by
    intro z f
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ h1 h2 => simp [map_add, h1, h2]
    | monomial n c =>
      simp only [mapP, Polynomial.coe_mapRingHom, Polynomial.map_monomial,
        Polynomial.aeval_monomial, map_mul, map_pow]
      congr 1
      have hcK : algebraMap K (FractionRing (MvPolynomial (Fin 2) K)) c =
          amK (MvPolynomial.C c) := rfl
      rw [hcK, hlift_am, MvPolynomial.map_C]
      rfl
  let pL := mapP p; let qL := mapP q; let uL := mapP u; let vL := mapP v
  have hderiv_map : ∀ f : Polynomial K, (mapP f).derivative = mapP f.derivative := fun f =>
    Polynomial.derivative_map f iKL
  have hwrL : pL.derivative * qL.derivative.derivative ≠
      qL.derivative * pL.derivative.derivative := by
    intro h0
    apply hwr
    apply hmapP_inj
    simpa only [pL, qL, hderiv_map, map_mul] using h0
  have hparL : pL.derivative * vL = qL.derivative * uL := by
    dsimp [pL, qL, uL, vL]
    rw [hderiv_map, hderiv_map, ← map_mul, ← map_mul, hpar]
  have huL : uL ≠ 0 := fun h0 => hu (hmapP_inj (h0.trans (map_zero mapP).symm))
  let F₁L := mapM F₁; let F₂L := mapM F₂
  have hF₁L : amL F₁L = Polynomial.aeval (liftF W) pL + liftF Γ * Polynomial.aeval (liftF W) uL := by
    rw [← hlift_am F₁, hF₁, map_add, map_mul, hlift_aeval, hlift_aeval]
  have hF₂L : amL F₂L = Polynomial.aeval (liftF W) qL + liftF Γ * Polynomial.aeval (liftF W) vL := by
    rw [← hlift_am F₂, hF₂, map_add, map_mul, hlift_aeval, hlift_aeval]
  have hKL : IsPlanarKellerPair F₁L F₂L := by
    rcases hK with ⟨κu, hjb⟩
    refine ⟨Units.map iKL.toMonoidHom κu, ?_⟩
    have hpderiv_map : ∀ (j : Fin 2) (G : MvPolynomial (Fin 2) K),
        pderiv j (mapM G) = mapM (pderiv j G) := by
      intro j G
      ext d
      simp [mapM, MvPolynomial.coeff_map, MvPolynomial.coeff_pderiv]
    have hjb_map : jacobianBracket F₁L F₂L = mapM (jacobianBracket F₁ F₂) := by
      unfold jacobianBracket
      simp only [F₁L, F₂L, hpderiv_map, map_sub, map_mul]
    rw [hjb_map, hjb]
    simp [mapM]
  exact not_isPlanarKellerPair_of_rational_sweep_algClosed hwrL hparL huL
    (liftF Γ) (liftF W) hF₁L hF₂L hKL

/-- **Unconditional Arbitrary Rational Pre-Composition × Arbitrary-Depth Post-Automorphism
Exclusion**:
for **any** rational functions `Γ, W ∈ K(x, y)` whatsoever and **any** polynomial automorphism
`Ψ : K[X, Y] ≃ₐ[K] K[X, Y]` of arbitrary Jung–van der Kulk depth, if
`(F₁, F₂) = Ψ(p(W) + Γ u(W), q(W) + Γ v(W))` lands in `K[x, y]²`, then `(F₁, F₂)` is **never** a
planar Keller pair. -/
theorem not_isPlanarKellerPair_of_arbitrary_preRational_postAutomorphism
    {K : Type*} [Field K] [CharZero K]
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (Γ W : FractionRing (MvPolynomial (Fin 2) K))
    (Ψ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      MvPolynomial.aeval
        ![Polynomial.aeval W p + Γ * Polynomial.aeval W u,
          Polynomial.aeval W q + Γ * Polynomial.aeval W v] (Ψ (X 0)))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      MvPolynomial.aeval
        ![Polynomial.aeval W p + Γ * Polynomial.aeval W u,
          Polynomial.aeval W q + Γ * Polynomial.aeval W v] (Ψ (X 1))) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  intro hK
  let am := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
  let U := Polynomial.aeval W p + Γ * Polynomial.aeval W u
  let V := Polynomial.aeval W q + Γ * Polynomial.aeval W v
  let A₀ := Ψ.symm (X 0)
  let A₁ := Ψ.symm (X 1)
  let G₁ := MvPolynomial.aeval ![F₁, F₂] A₀
  let G₂ := MvPolynomial.aeval ![F₁, F₂] A₁
  have hPsi_eq : ∀ P : MvPolynomial (Fin 2) K,
      MvPolynomial.aeval ![Ψ (X 0), Ψ (X 1)] P = Ψ P := by
    have heq : MvPolynomial.aeval ![Ψ (X 0), Ψ (X 1)] = Ψ.toAlgHom := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp
    exact fun P => congrArg (fun f => f P) heq
  have haev_am : ∀ P : MvPolynomial (Fin 2) K,
      am (MvPolynomial.aeval ![F₁, F₂] P) = MvPolynomial.aeval ![U, V] (Ψ P) := by
    let hom1 : MvPolynomial (Fin 2) K →ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
      (IsScalarTower.toAlgHom K (MvPolynomial (Fin 2) K)
        (FractionRing (MvPolynomial (Fin 2) K))).comp (MvPolynomial.aeval ![F₁, F₂])
    let hom2 : MvPolynomial (Fin 2) K →ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
      (MvPolynomial.aeval ![U, V]).comp Ψ.toAlgHom
    have heq : hom1 = hom2 := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simpa [hom1, hom2, am, U, V] using hF₁
      · simpa [hom1, hom2, am, U, V] using hF₂
    exact fun P => congrArg (fun f => f P) heq
  have hG₁ : am G₁ = U := by
    dsimp [G₁, A₀]
    rw [haev_am, AlgEquiv.apply_symm_apply]
    simp
  have hG₂ : am G₂ = V := by
    dsimp [G₂, A₁]
    rw [haev_am, AlgEquiv.apply_symm_apply]
    simp
  -- Prove IsPlanarKellerPair G₁ G₂:
  have hA_id0 : MvPolynomial.aeval ![Ψ (X 0), Ψ (X 1)] A₀ = X 0 := by
    rw [hPsi_eq]; exact Ψ.apply_symm_apply (X 0)
  have hA_id1 : MvPolynomial.aeval ![Ψ (X 0), Ψ (X 1)] A₁ = X 1 := by
    rw [hPsi_eq]; exact Ψ.apply_symm_apply (X 1)
  have hjb_one := jacobianBracket_aeval (Ψ (X 0)) (Ψ (X 1)) A₀ A₁
  rw [hA_id0, hA_id1,
    show jacobianBracket (X 0 : MvPolynomial (Fin 2) K) (X 1) = 1 by
      unfold jacobianBracket; simp [pderiv_X]] at hjb_one
  have hu_A : IsUnit (MvPolynomial.aeval ![Ψ (X 0), Ψ (X 1)] (jacobianBracket A₀ A₁)) :=
    ⟨{ val := MvPolynomial.aeval ![Ψ (X 0), Ψ (X 1)] (jacobianBracket A₀ A₁)
       inv := jacobianBracket (Ψ (X 0)) (Ψ (X 1))
       val_inv := hjb_one.symm
       inv_val := by rw [mul_comm]; exact hjb_one.symm }, rfl⟩
  rw [hPsi_eq] at hu_A
  have hu_jbA : IsUnit (jacobianBracket A₀ A₁) := by
    rcases hu_A with ⟨u0, hu0⟩
    refine ⟨{ val := Ψ.symm u0.1
              inv := Ψ.symm u0.2
              val_inv := by rw [← map_mul, u0.3, map_one]
              inv_val := by rw [← map_mul, u0.4, map_one] }, ?_⟩
    exact Ψ.injective (by simp [hu0])
  rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced] at hu_jbA
  rcases hu_jbA with ⟨cA, hcA_u, hjbA_eq⟩
  rcases hK with ⟨κu, hjbF⟩
  have hKG : IsPlanarKellerPair G₁ G₂ := by
    refine ⟨hcA_u.unit * κu, ?_⟩
    dsimp [G₁, G₂]
    rw [jacobianBracket_aeval, hjbA_eq, hjbF, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq, ← map_mul]
  exact not_isPlanarKellerPair_of_rational_sweep hwr hpar hu Γ W hG₁ hG₂ hKG

/-- **Unconditional Arbitrary-Depth Pre-Cremona (Including All Infinite-Center Case B2!) ×
Arbitrary-Depth Post-Automorphism Exclusion**:
for **every** non-collinear polynomial curve `(p, q)` of **any** degree, **every** nonzero
tangent-parallel velocity `(u, v)`, **every** arbitrary-depth birational transformation
`φ : K(γ, w) ≃ₐ[K] K(x, y)` in `Cr₂(K)` (**with zero center assumption — completely eliminating
all infinite-center Case B2 pre-Cremona transformations!**), and **every** arbitrary-depth
polynomial automorphism `Ψ ∈ Aut(𝔸²_K)`, if `Fᵢ = φ(Ψᵢ(T₁, T₂))` lands in `K[x, y]`, then
`(F₁, F₂)` is **never** a planar Keller pair. -/
theorem not_isPlanarKellerPair_of_arbitrary_preCremona_postAutomorphism
    {K : Type*} [Field K] [CharZero K]
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    (Ψ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      φ (algebraMap _ _ (MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] (Ψ (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (algebraMap _ _ (MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] (Ψ (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  let am := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
  let Γ := φ (am (X 0))
  let W := φ (am (X 1))
  have hphi_X1 : ∀ f : Polynomial K,
      φ (am (Polynomial.aeval (X (1 : Fin 2)) f)) = Polynomial.aeval W f := by
    intro f
    let hom1 : Polynomial K →ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
      φ.toAlgHom.comp ((IsScalarTower.toAlgHom K (MvPolynomial (Fin 2) K)
        (FractionRing (MvPolynomial (Fin 2) K))).comp (Polynomial.aeval (X (1 : Fin 2))))
    have heq : hom1 = Polynomial.aeval W := by
      apply Polynomial.algHom_ext
      simp [hom1, W, am]
    exact congrArg (fun g => g f) heq
  have hT₁ : φ (am (sweepT₁ p u)) = Polynomial.aeval W p + Γ * Polynomial.aeval W u := by
    unfold sweepT₁
    rw [map_add, map_add, map_mul, map_mul, hphi_X1, hphi_X1]
  have hT₂ : φ (am (sweepT₂ q v)) = Polynomial.aeval W q + Γ * Polynomial.aeval W v := by
    unfold sweepT₂
    rw [map_add, map_add, map_mul, map_mul, hphi_X1, hphi_X1]
  have hphi_sweep : ∀ P : MvPolynomial (Fin 2) K,
      φ (am (MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] P)) =
        MvPolynomial.aeval
          ![Polynomial.aeval W p + Γ * Polynomial.aeval W u,
            Polynomial.aeval W q + Γ * Polynomial.aeval W v] P := by
    let hom1 : MvPolynomial (Fin 2) K →ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
      φ.toAlgHom.comp ((IsScalarTower.toAlgHom K (MvPolynomial (Fin 2) K)
        (FractionRing (MvPolynomial (Fin 2) K))).comp
          (MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v]))
    let hom2 : MvPolynomial (Fin 2) K →ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
      MvPolynomial.aeval
        ![Polynomial.aeval W p + Γ * Polynomial.aeval W u,
          Polynomial.aeval W q + Γ * Polynomial.aeval W v]
    have heq : hom1 = hom2 := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simpa [hom1, hom2, am] using hT₁
      · simpa [hom1, hom2, am] using hT₂
    exact fun P => congrArg (fun g => g P) heq
  rw [hphi_sweep] at hF₁ hF₂
  exact not_isPlanarKellerPair_of_arbitrary_preRational_postAutomorphism
    hwr hpar hu Γ W Ψ hF₁ hF₂

/-- **Speyer's Canonical Planar Tangent Sweep Exclusion under Arbitrary-Depth `Φ ∈ Cr₂(K)`
(Including All Infinite-Center Case B2!) and Arbitrary-Depth `Ψ ∈ Aut(𝔸²_K)`**. -/
theorem speyer_canonical_arbitrary_preCremona_postAutomorphism_exclusion
    {K : Type*} [Field K] [CharZero K]
    {p q : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    (Ψ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      φ (algebraMap _ _
        (MvPolynomial.aeval ![sweepT₁ p p.derivative, sweepT₂ q q.derivative] (Ψ (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (algebraMap _ _
        (MvPolynomial.aeval ![sweepT₁ p p.derivative, sweepT₂ q q.derivative] (Ψ (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ :=
  not_isPlanarKellerPair_of_arbitrary_preCremona_postAutomorphism hwr (mul_comm _ _)
    (fun h0 => hwr (by simp [h0])) φ Ψ hF₁ hF₂

end InfiniteCenterPostAutomorphismExclusion

/-! ### 5. Explicit Non-Vacuity Witness for Case B2 Infinite-Center Cremona Maps -/

section InfiniteCenterWitness

variable {K : Type*} [Field K] [CharZero K]

/-- Explicit Case B2 infinite-center Cremona transformation in `Cr₂(K)`:
the inverse of `originBlowupCremona K`, whose inverse map sends `(x, y) ↦ (γ, w / γ)` and maps
the tangent-sweep base curve `γ = 0` directly to infinity (`ν(y) = -1 < 0`). -/
noncomputable def infiniteCenterCremona (K : Type*) [Field K] [CharZero K] :
    FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
  (originBlowupCremona K).symm

/-- Non-vacuity witness confirming that `infiniteCenterCremona K` lies strictly in the Case B2
infinite-center regime (`transportedValuation φ y = -1 < 0`, violating the finite-center
hypothesis `0 ≤ ν(x) ∧ 0 ≤ ν(y)`) while being unconditionally covered by
`not_isPlanarKellerPair_of_arbitrary_preCremona_postAutomorphism` and
`speyer_conic_arbitrary_twoSided_cremona_exclusion`. -/
theorem infiniteCenterCremona_caseB2_witness :
    transportedValuation (infiniteCenterCremona K)
        (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)) = 1 ∧
      transportedValuation (infiniteCenterCremona K)
        (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)) = -1 ∧
      ¬ (0 ≤ transportedValuation (infiniteCenterCremona K)
            (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)) ∧
          0 ≤ transportedValuation (infiniteCenterCremona K)
            (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1))) := by
  let am := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
  obtain ⟨_, _, hfwd1⟩ := originBlowupCremona_finiteCenter_witness (K := K)
  have hfwd0 : originBlowupCremona K (am (X 0)) = am (X 0) := by
    unfold originBlowupCremona
    change IsLocalization.lift (M := nonZeroDivisors (MvPolynomial (Fin 2) K))
      (P := FractionRing (MvPolynomial (Fin 2) K)) _ (am (X 0)) = am (X 0)
    rw [IsLocalization.lift_eq]
    change MvPolynomial.aeval ![am (X 0), am (X 1) / am (X 0)] (X 0) = am (X 0)
    simp
  have hv0 : transportedValuation (infiniteCenterCremona K) (am (X 0)) = 1 := by
    unfold transportedValuation infiniteCenterCremona
    change gammaValuation (originBlowupCremona K (am (X 0))) = 1
    rw [hfwd0]
    exact gammaValuation_X_zero
  have hv1 : transportedValuation (infiniteCenterCremona K) (am (X 1)) = -1 := by
    unfold transportedValuation infiniteCenterCremona
    change gammaValuation (originBlowupCremona K (am (X 1))) = -1
    rw [gammaValuation_eq_sub (MvPolynomial.X_ne_zero 1) (MvPolynomial.X_ne_zero 0) hfwd1]
    have hordX0 : (gammaOrdPoly (X (0 : Fin 2) : MvPolynomial (Fin 2) K) : ℤ) = 1 := by
      rw [← gammaValuation_algebraMap (MvPolynomial.X_ne_zero 0)]
      exact gammaValuation_X_zero
    have hordX1 : gammaOrdPoly (X (1 : Fin 2) : MvPolynomial (Fin 2) K) = 0 := by
      have hX1 : (X (1 : Fin 2) : MvPolynomial (Fin 2) K) =
          Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) K)
            (Polynomial.X : Polynomial K) := by simp
      unfold gammaOrdPoly
      rw [hX1, bivToPolyPoly_aeval_X_one]
      exact Polynomial.natTrailingDegree_C Polynomial.X
    rw [hordX0, hordX1]
    norm_num
  refine ⟨hv0, hv1, ?_⟩
  rw [hv0, hv1]
  omega

end InfiniteCenterWitness

/-! ### 6. Direct Two-Sided Arbitrary-Depth Cremona Group Composition (`Φ, Ψ ∈ Cr₂(K)`) -/

section TwoSidedCremonaComposition

variable {K : Type*} [Field K] [CharZero K]

private theorem sweep_lift_isUnit {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0) :
    ∀ y : nonZeroDivisors (MvPolynomial (Fin 2) K),
      IsUnit (((algebraMap (MvPolynomial (Fin 2) K)
        (FractionRing (MvPolynomial (Fin 2) K))).comp
          (MvPolynomial.aeval (R := K) ![sweepT₁ p u, sweepT₂ q v]).toRingHom)
            (y : MvPolynomial (Fin 2) K)) := by
  intro y
  rw [isUnit_iff_ne_zero]
  intro h0
  have hev_inj :=
    aeval_injective_of_jacobianBracket_ne_zero (jacobianBracket_sweep_ne_zero hwr hpar hu)
  have hinjM := IsFractionRing.injective (MvPolynomial (Fin 2) K)
    (FractionRing (MvPolynomial (Fin 2) K))
  have hy : (y : MvPolynomial (Fin 2) K) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp y.2
  have h0' : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
      (MvPolynomial.aeval (R := K) ![sweepT₁ p u, sweepT₂ q v] (y : MvPolynomial (Fin 2) K)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) 0 := by
    simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_zero] using h0
  have h1 : MvPolynomial.aeval (R := K) ![sweepT₁ p u, sweepT₂ q v] (y : MvPolynomial (Fin 2) K) =
      MvPolynomial.aeval (R := K) ![sweepT₁ p u, sweepT₂ q v] 0 := by
    rw [hinjM h0', map_zero]
  exact hy (hev_inj h1)

/-- Canonical `K`-algebra fraction-field embedding `K(X₀, X₁) →ₐ[K] K(γ, w)` induced by any
non-collinear planar tangent sweep `(sweepT₁ p u, sweepT₂ q v)`. -/
noncomputable def sweepFieldEmbedding {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0) :
    FractionRing (MvPolynomial (Fin 2) K) →ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
  AlgHom.ofLinearMap
    { toFun := IsLocalization.lift (sweep_lift_isUnit hwr hpar hu)
      map_add' := (IsLocalization.lift (sweep_lift_isUnit hwr hpar hu)).map_add
      map_smul' := fun c z => by
        simp only [RingHom.id_apply, Algebra.smul_def, map_mul]
        congr 1
        have hc : algebraMap K (FractionRing (MvPolynomial (Fin 2) K)) c =
            algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
              (MvPolynomial.C c) := rfl
        rw [hc, IsLocalization.lift_eq (sweep_lift_isUnit hwr hpar hu)]
        simp }
    (IsLocalization.lift (sweep_lift_isUnit hwr hpar hu)).map_one
    (IsLocalization.lift (sweep_lift_isUnit hwr hpar hu)).map_mul

theorem sweepFieldEmbedding_algebraMap {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (P : MvPolynomial (Fin 2) K) :
    sweepFieldEmbedding hwr hpar hu
        (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) P) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] P) :=
  IsLocalization.lift_eq (sweep_lift_isUnit hwr hpar hu) P

/-- **Exact Subfield Identity for Arbitrary Two-Sided Cremona Compositions (`F = Ψ ∘ T ∘ Φ`)**:
for **any two** arbitrary-depth 2D Cremona transformations `φ, Ψ ∈ Cr₂(K)`, if the composed
coordinates `F₁, F₂` land in `K[x, y]` (`am Fᵢ = φ(sweepFieldEmbedding(Ψ(am Xᵢ)))`), then
`kellerSubfield F₁ F₂ = (tangentSweepSubfield p q u v).map φ.toRingHom` unconditionally. -/
theorem kellerSubfield_eq_map_sweepSubfield_of_twoSided_cremona
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1))))) :
    kellerSubfield F₁ F₂ = (tangentSweepSubfield p q u v).map φ.toRingHom := by
  let am := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
  let amAlg := IsScalarTower.toAlgHom K (MvPolynomial (Fin 2) K)
    (FractionRing (MvPolynomial (Fin 2) K))
  let ιT := sweepFieldEmbedding hwr hpar hu
  let θ : FractionRing (MvPolynomial (Fin 2) K) →ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
    φ.toAlgHom.comp (ιT.comp Ψ.toAlgHom)
  have hθ_am : ∀ P : MvPolynomial (Fin 2) K,
      θ (am P) = am (MvPolynomial.aeval ![F₁, F₂] P) := by
    let hom1 := θ.comp amAlg
    let hom2 := amAlg.comp (MvPolynomial.aeval ![F₁, F₂])
    have heq : hom1 = hom2 := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simpa [hom1, hom2, θ, ιT, amAlg, am] using hF₁.symm
      · simpa [hom1, hom2, θ, ιT, amAlg, am] using hF₂.symm
    exact fun P => congrArg (fun g => g P) heq
  have hθ_range : θ.toRingHom.fieldRange = kellerSubfield F₁ F₂ := by
    apply le_antisymm
    · rintro _ ⟨z, rfl⟩
      obtain ⟨A, B, _, hAB⟩ :=
        IsFractionRing.div_surjective (A := MvPolynomial (Fin 2) K) z
      change θ z ∈ kellerSubfield F₁ F₂
      rw [← hAB, map_div₀]
      exact div_mem
        (by rw [show θ (am A) = am (MvPolynomial.aeval ![F₁, F₂] A) from hθ_am A]
            exact Subfield.subset_closure ⟨A, rfl⟩)
        (by rw [show θ (am B) = am (MvPolynomial.aeval ![F₁, F₂] B) from hθ_am B]
            exact Subfield.subset_closure ⟨B, rfl⟩)
    · unfold kellerSubfield
      rw [Subfield.closure_le]
      rintro _ ⟨P, rfl⟩
      exact ⟨am P, hθ_am P⟩
  have hι_range : ιT.toRingHom.fieldRange = tangentSweepSubfield p q u v := by
    apply le_antisymm
    · rintro _ ⟨z, rfl⟩
      obtain ⟨A, B, _, hAB⟩ :=
        IsFractionRing.div_surjective (A := MvPolynomial (Fin 2) K) z
      change ιT z ∈ tangentSweepSubfield p q u v
      rw [← hAB, map_div₀]
      exact div_mem
        (by rw [sweepFieldEmbedding_algebraMap]
            exact Subfield.subset_closure ⟨A, rfl⟩)
        (by rw [sweepFieldEmbedding_algebraMap]
            exact Subfield.subset_closure ⟨B, rfl⟩)
    · unfold tangentSweepSubfield
      rw [Subfield.closure_le]
      rintro _ ⟨P, rfl⟩
      exact ⟨am P, sweepFieldEmbedding_algebraMap hwr hpar hu P⟩
  rw [← hθ_range, ← hι_range]
  ext w
  simp only [RingHom.mem_fieldRange, Subfield.mem_map]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨ιT (Ψ z), ⟨Ψ z, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨Ψ.symm z, by simp [θ]⟩

/-- **Direct Two-Sided Arbitrary-Depth Cremona Degree Sandwich (`3 ≤ [K(x, y) : K(F₁, F₂)] ≤ deg(v p - u q)`)**:
for **any two** arbitrary-depth 2D Cremona transformations `φ, Ψ ∈ Cr₂(K)` (**including simultaneous
infinite-center Case B2 `Φ ∉ Aut` and non-automorphism `Ψ ∉ Aut`!**) and **every** non-collinear
polynomial curve `(p, q)` of **any** degree, any hypothetical planar Keller pair `F = Ψ ∘ T ∘ Φ`
satisfies `3 ≤ [K(x, y) : K(F₁, F₂)] ≤ (v * p - u * q).natDegree`. -/
theorem arbitrary_twoSided_cremona_exact_finrank_bounds
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)))))
    (hK : IsPlanarKellerPair F₁ F₂) :
    3 ≤ Module.finrank (kellerSubfield F₁ F₂) (FractionRing (MvPolynomial (Fin 2) K)) ∧
      Module.finrank (kellerSubfield F₁ F₂) (FractionRing (MvPolynomial (Fin 2) K)) ≤
        (v * p - u * q).natDegree :=
  arbitrary_twoSided_cremona_finrank_bounds hwr hpar hu φ hK
    (kellerSubfield_eq_map_sweepSubfield_of_twoSided_cremona hwr hpar hu φ Ψ hF₁ hF₂)

/-- **Direct Unconditional Two-Sided Arbitrary-Depth Cremona Exclusion for All Non-Collinear
Conic / Quadratic Curves (`Φ, Ψ ∈ Cr₂(K)`, Zero Center Hypothesis)**:
for **every** non-collinear polynomial curve `(p, q)` with `deg p ≤ 2` and `deg q ≤ 2` and
**every** pair of arbitrary-depth 2D Cremona transformations `φ, Ψ ∈ Cr₂(K)` (**including
simultaneous infinite-center Case B2 `Φ` and arbitrary non-automorphism `Ψ`!**), if the two-sided
composition `F = Ψ ∘ T_{p,q} ∘ Φ` lands in `K[x, y]`, then `(F₁, F₂)` is **never** a planar Keller
pair. -/
theorem not_isPlanarKellerPair_of_conic_arbitrary_twoSided_cremona
    {p q : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hp_deg : p.natDegree ≤ 2) (hq_deg : q.natDegree ≤ 2)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      φ (sweepFieldEmbedding hwr (mul_comm p.derivative q.derivative)
        (fun h0 => hwr (by simp [h0]))
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (sweepFieldEmbedding hwr (mul_comm p.derivative q.derivative)
        (fun h0 => hwr (by simp [h0]))
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ :=
  speyer_conic_arbitrary_twoSided_cremona_exclusion hwr hp_deg hq_deg φ
    (kellerSubfield_eq_map_sweepSubfield_of_twoSided_cremona hwr
      (mul_comm p.derivative q.derivative) (fun h0 => hwr (by simp [h0])) φ Ψ hF₁ hF₂)

/-- **Direct Unconditional Two-Sided Arbitrary-Depth Finite-Center Cremona Exclusion for All
Curves of All Degrees (`Φ, Ψ ∈ Cr₂(K)`)**:
for **every** non-collinear polynomial curve `(p, q)` of **any** degree, **every** finite-center
`φ ∈ Cr₂(K)` (`0 ≤ ν(x)` and `0 ≤ ν(y)`), and **every** arbitrary-depth `Ψ ∈ Cr₂(K)`, if the
two-sided composition `F = Ψ ∘ T ∘ Φ` lands in `K[x, y]`, then `(F₁, F₂)` is **never** a planar
Keller pair. -/
theorem not_isPlanarKellerPair_of_finiteCenter_arbitrary_twoSided_cremona
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    (hx_nonneg : 0 ≤ transportedValuation φ
      (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))
    (hy_nonneg : 0 ≤ transportedValuation φ
      (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)))
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ :=
  not_isPlanarKellerPair_of_finiteCenter_cremona hwr hpar hu φ hx_nonneg hy_nonneg
    (le_of_eq (kellerSubfield_eq_map_sweepSubfield_of_twoSided_cremona hwr hpar hu φ Ψ hF₁ hF₂))

end TwoSidedCremonaComposition

end TruthMines.PlanarJacobianCremona
