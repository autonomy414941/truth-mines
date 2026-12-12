import TruthMines.Frontier
import TruthMines.AdelicCasoratianAndUniformAbc.CasoratianMultiCenterFiltration
import TruthMines.AdelicCasoratianAndUniformAbc.GeneralizedWronskianSubspaceFiltration
import TruthMines.AdelicCasoratianAndUniformAbc.MultiCenterOrbitAbcAndRothSubspaceBridges

/-!
# Named Questions and Frontier for Adelic Casoratian Filtrations, Product Wronskians, and Conditional Galois-Splitting `EffectiveSubspace → EffectiveRoth`

Registers the formally verified multi-center Casoratian, product-Wronskian filtration, and
conditional Galois-splitting Subspace-to-Roth results in `TruthMines.AdelicCasoratianAndUniformAbc`:

## Settled Structural Results & Conditional Reductions

1. **`MultiCenterCasoratianNonvanishingAndAdelicContraction`**:
   Replaces full Hasse–Schmidt Taylor cones on `gridS` with a `(k + 1)`-layer shifted Casoratian
   matrix `casoratianMatrix m q v_vec Bset z ϖ ρ_star ρ` on `casoratianGrid k m q v_vec`. Proves
   unconditional full row rank (`exists_nonsingular_casoratian_multicenter_minor`) via iterated
   twisted difference annihilation of exponential-polynomial eigenfunctions together with
   place-dependent multi-center adelic determinant contraction
   (`casoratian_placeDependent_adelic_determinant_bound`).
2. **`ProductWronskianJetIndexAndAdelicMultiweightFiltration`**:
   Establishes non-vanishing of the tensor-product evaluation / shifted Wronskian determinant
   (`det_productWronskianMatrix_ne_zero`, `det_shiftedProductWronskianMatrix_ne_zero`), full-box
   Hasse–Schmidt Taylor completeness on `ProductIndexBox d_cap`
   (`exists_low_order_nonvanishing_jet_of_product_grid`), and place-dependent unimodular
   row-filtration determinant contraction (`adelic_multiweight_filtration_determinant_bound`).
3. **`PrimeDegreeSmallHeightShellCollapse`**:
   Proves via Vandermonde power-basis discriminant upper bounds (`discr_le_of_primitive_integer_bound`)
   that over any prime-degree number field `K`, every algebraic-integer shell `B_shell ⊆ 𝓞 K`
   below `(2 * B_arch) ^ ([K : ℚ] * ([K : ℚ] - 1)) < |discr K|` collapses strictly to rational
   integers `ℤ ∩ [-B_arch, B_arch]`, bounding `#B_shell ≤ 2 * ⌊B_arch⌋` for nonzero shells
   (`prime_degree_small_shell_collapses_to_int`, `prime_degree_small_shell_card_le`).
4. **`ThreeCuspOrbitSimultaneousProximityAndCasoratianContraction`**:
   Proves both (a) the unconditional `{0, 1, ∞}` valuation-regime proximity extraction for all
   `x ∈ K \ {0, 1}` onto `sThreeOrbitCenters x = ![(1 - x)⁻¹, x⁻¹, x / (x - 1)]`, capturing
   `(3 * Height.logHeight₁ x - [K : ℚ] * log 2) / d` at single (`1 × [K : ℚ] * W`) radical rounding
   loss (`extract_sThreeOrbit_simultaneous_proximity`), and (b) the conditional three-cusp
   Casoratian determinant height contraction (`sThreeOrbit_three_cusp_casoratian_height_contraction`)
   under `x ∉ {0, 1, -1}`, `2 * x ≠ 1`, `x ^ 2 - x + 1 ≠ 0` and auxiliary multiplier/proximity
   hypotheses.
5. **`GaloisSplittingSubspaceImpliesEffectiveRothAndThresholdGap`**:
   Conditionally on the open `EffectiveSubspaceStatement`, lifts `f : ℤ[X]` (`2 ≤ deg f`) to its
   Galois splitting field `E = (f.map (Int.castRingHom ℚ)).SplittingField`, matches each infinite
   place `w` to a root `r_w ∈ E` with `w.embedding r_w = (α : ℂ)`, cancels `|(f.leadingCoeff : ℝ)|`
   via Cauchy–Mahler product-formula duality, and deduces an explicit effective Roth bound above the
   splitting-field threshold (`effectiveSubspace_implies_effective_roth_splittingField`), alongside
   the explicit threshold formula comparison
   `(rothExplicitThreshold d n) ^ (d ^ 7) < singleBound 2 (d + 1) d (2 * n + 1)` specialized at
   degree `d ≥ 2` (`galois_splitting_subspace_vs_roth_threshold_gap`).

## Open Frontier Question

* **`UniformDegreeNormalizedNumberFieldAbcConjecture`**:
  Vojta's uniform degree-normalized `abc` conjecture across all algebraic number fields `K` with a
  field-independent constant `C(ε) > 0`.
-/

set_option autoImplicit false
set_option maxHeartbeats 50000

namespace TruthMines.AdelicCasoratianAndUniformAbc

open Polynomial
open TruthMines.NumberFieldSubexponentialAbc
open TruthMines.MultiCenterPadeDeterminantBarriers
open scoped Classical Finset BigOperators NumberField Matrix

/-! ## Settled questions -/

/-- **Multi-Center Shifted Casoratian Non-Vanishing and Place-Dependent Adelic Determinant
Contraction**:
Over any characteristic-zero field `K` (`2 ≤ m`, `q.Prime`), the `(k + 1)`-layer shifted
Casoratian matrix `casoratianMatrix m q v_vec Bset z ϖ ρ_star ρ` has full row rank for injective
centers `z : Fin k → K` (`z j ∉ {0, 1}`), and over any algebraic number field `K` (`k ≥ 1`) its
non-singular minor contracts the sum of pairwise-disjoint finite and archimedean proximity gains
across all `k` centers against `∑ j, Height.logHeight (casoratianPsi k m q v_vec (z j) (ϖ j)) / paramD m q`
while sharing a single `AIndex m q` polynomial base block of weight `(m + 1) * 2 ^ m`. -/
@[open_question, search_keys "Casoratian determinant" "multicenter Pade" "adelic filtration" "abc inequality" "Pasten"]
def MultiCenterCasoratianNonvanishingAndAdelicContraction : Prop :=
  (∀ (K : Type) [Field K] [CharZero K] (k m q : ℕ),
    2 ≤ m → q.Prime →
    ∀ (v_vec : Fin m → ℤ),
      (∀ i : Fin m, 2 * |v_vec i| ≤ (m : ℤ) * (q : ℤ)) →
      (∀ i : Fin m, ∃ n_i : ℤ, v_vec i = (i.val : ℤ) + (m : ℤ) * n_i) →
      ∀ (Bset : Fin k → Finset (Fin m → ℕ)),
        (∀ (j : Fin k), ∀ β ∈ Bset j, ∑ i : Fin m, β i < paramD m q) →
        ∀ (z : Fin k → K), Function.Injective z →
          (∀ j : Fin k, z j ≠ 0) → (∀ j : Fin k, z j ≠ 1) →
          ∀ (ϖ : Fin k → Fin m → K), (∀ j i, ϖ j i ≠ 0) →
          ∀ (ρ_star : Fin k → K), (∀ j, ρ_star j ≠ 0) →
          ∀ (ρ : Fin k → Fin m → K), (∀ j i, ρ j i ≠ 0) →
          ∃ colSel : CasoratianRow m q Bset → CasoratianCol k m q v_vec,
            Function.Injective colSel ∧
              ((casoratianMatrix m q v_vec Bset z ϖ ρ_star ρ).submatrix id colSel).det ≠ 0) ∧
  (∀ (K : Type) [Field K] [NumberField K] (k m q : ℕ),
    1 ≤ k → 2 ≤ m → q.Prime →
    ∀ (v_vec : Fin m → ℤ),
      (∀ i : Fin m, 2 * |v_vec i| ≤ (m : ℤ) * (q : ℤ)) →
      (∀ i : Fin m, ∃ n_i : ℤ, v_vec i = (i.val : ℤ) + (m : ℤ) * n_i) →
      ∀ (z : Fin k → K), Function.Injective z →
        (∀ j : Fin k, z j ≠ 0) → (∀ j : Fin k, z j ≠ 1) →
        ∀ (ϖ : Fin k → Fin m → K), (∀ j i, ϖ j i ≠ 0) →
        ∀ (ρ_star : Fin k → K), (∀ j, ρ_star j ≠ 0) →
        ∀ (ρ : Fin k → Fin m → K), (∀ j i, ρ j i ≠ 0) →
        (∀ (v : NumberField.FinitePlace K) (j : Fin k), v (ρ_star j) ≤ 1) →
        (∀ (v : NumberField.FinitePlace K) (j : Fin k) (i : Fin m), v (ρ j i) ≤ 1) →
        ∀ (T_fin : Fin k → Finset (NumberField.FinitePlace K)),
          Pairwise (fun j₁ j₂ => Disjoint (T_fin j₁) (T_fin j₂)) →
          ∀ (δ_fin : NumberField.FinitePlace K → ℝ),
            (∀ j, ∀ v ∈ T_fin j, 0 < δ_fin v) →
            (∀ j, ∀ v ∈ T_fin j, δ_fin v ≤ 1) →
            (∀ j, ∀ v ∈ T_fin j, v (z j) = 1) →
            (∀ j, ∀ v ∈ T_fin j, ∀ i : Fin m, v (ϖ j i) = 1) →
            (∀ j, ∀ v ∈ T_fin j, v (z j - 1) ≤ (δ_fin v) ^ q) →
            (∀ j, ∀ v ∈ T_fin j, ∀ i : Fin m, v (ρ j i * ϖ j i - ρ_star j) ≤ δ_fin v) →
            ∀ (B_arch : Fin k → ℝ), (∀ j, 1 ≤ B_arch j) →
              (∀ (w : NumberField.InfinitePlace K) (j : Fin k), w (ρ_star j) ≤ B_arch j) →
              (∀ (w : NumberField.InfinitePlace K) (j : Fin k) (i : Fin m), w (ρ j i) ≤ B_arch j) →
              ∀ (g_arch : Fin k → NumberField.InfinitePlace K → ℝ),
                (∀ j w, 0 ≤ g_arch j w) →
                (∀ w j₁ j₂, 0 < g_arch j₁ w → 0 < g_arch j₂ w → j₁ = j₂) →
                (∀ j w, 0 < g_arch j w →
                  1 / 2 ≤ w (z j) ∧
                  w (z j - 1) ≤ Real.exp (-(q : ℝ) * g_arch j w) ∧
                  ∀ i : Fin m, w (ρ j i * ϖ j i / ρ_star j - 1) ≤ Real.exp (-g_arch j w)) →
                let n_K : ℝ := (Module.finrank ℚ K : ℝ)
                let G_center : Fin k → ℝ := fun j =>
                  (∑ v ∈ T_fin j, Real.log ((δ_fin v)⁻¹)) +
                    ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch j w
                ((∑ j : Fin k, G_center j) - n_K * ∑ j : Fin k, Real.log (B_arch j)) / 2 ≤
                  (∑ j : Fin k, Height.logHeight (casoratianPsi k m q v_vec (z j) (ϖ j))) /
                      (paramD m q : ℝ) +
                    n_K * (∑ j : Fin k, Real.log (B_arch j)) / ((m : ℝ) + 1) +
                    n_K * (((m : ℝ) + 1) * (2 : ℝ) ^ m *
                        (9 + 2 * (k : ℝ) / (paramD m q : ℝ)) +
                      (k : ℝ) * (28 + 3 * (k : ℝ) / (paramD m q : ℝ))))

theorem multiCenterCasoratianNonvanishingAndAdelicContraction_proved :
    MultiCenterCasoratianNonvanishingAndAdelicContraction := by
  refine ⟨?_, ?_⟩
  · intro K _ _ k m q hm hq v_vec hv hv_mod Bset hB z hz_inj hz0 hz1 ϖ hϖ ρ_star hρs ρ hρ
    exact exists_nonsingular_casoratian_multicenter_minor hm hq hv hv_mod hB hz_inj hz0 hz1
      hϖ hρs hρ
  · intro K _ _ k m q hk hm hq v_vec hv hv_mod z hz_inj hz0 hz1 ϖ hϖ ρ_star hρs ρ hρ
      hv_int_s hv_int_ρ T_fin hT_disj δ_fin hδ_pos hδ_le hv_uz hv_uϖ hv_pz hv_pf
      B_arch hB1 hw_ρs hw_ρ g_arch hg_nn hg_disj hw_act
    exact casoratian_placeDependent_adelic_determinant_bound hk hm hq hv hv_mod hz_inj hz0 hz1
      hϖ hρs hρ hv_int_s hv_int_ρ T_fin hT_disj δ_fin hδ_pos hδ_le hv_uz hv_uϖ hv_pz hv_pf
      B_arch hB1 hw_ρs hw_ρ g_arch hg_nn hg_disj hw_act

/-- **Product-Grid Wronskian Non-Vanishing, Full-Box Hasse–Schmidt Taylor Completeness, and
Place-Dependent Adelic Multi-Weight Filtration Contraction**:
Over any characteristic-zero field `K`, injective coordinate grids make the product Wronskian
evaluation matrix non-singular (`det_productWronskianMatrix_ne_zero`), so every nonzero polynomial
`c : ProductIndexBox d_cap → K` possesses a non-vanishing Hasse–Schmidt jet
`hasseJetEval d_cap c ξ β ≠ 0` inside the full degree box `ProductIndexBox d_cap` at every basepoint
`ξ` (`exists_low_order_nonvanishing_jet_of_product_grid`); and over any number field `K`, any
non-singular matrix `M : Matrix (Fin N) (Fin N) K` (`1 ≤ N`) satisfies the place-dependent
unimodular multi-weight filtration height bound (`adelic_multiweight_filtration_determinant_bound`). -/
@[open_question, search_keys "product Wronskian" "Hasse derivative" "Taylor completeness" "adelic multiweight filtration" "EffectiveSubspace"]
def ProductWronskianJetIndexAndAdelicMultiweightFiltration : Prop :=
  (∀ (K : Type) [Field K] [CharZero K] (r : ℕ) (d_cap : Fin r → ℕ),
    (∀ (nodes : (i : Fin r) → Fin (d_cap i) → K),
      (∀ i : Fin r, Function.Injective (nodes i)) →
      (productWronskianMatrix d_cap nodes).det ≠ 0) ∧
    (∀ (c : ProductIndexBox d_cap → K), c ≠ 0 →
      ∀ (ξ : Fin r → K), ∃ β : ProductIndexBox d_cap, hasseJetEval d_cap c ξ β ≠ 0)) ∧
  (∀ (K : Type) [Field K] [NumberField K] (N : ℕ), 1 ≤ N →
    ∀ (M : Matrix (Fin N) (Fin N) K), M.det ≠ 0 →
    ∀ (U_arch : NumberField.InfinitePlace K → Matrix (Fin N) (Fin N) K)
      (C_arch : NumberField.InfinitePlace K → ℝ)
      (γ_arch : NumberField.InfinitePlace K → Fin N → ℝ),
      (∀ (w : NumberField.InfinitePlace K), w (U_arch w).det = 1) →
      (∀ (w : NumberField.InfinitePlace K), 0 < C_arch w) →
      (∀ (w : NumberField.InfinitePlace K) (a b : Fin N),
        w ((U_arch w * M) a b) ≤ C_arch w * Real.exp (-γ_arch w a)) →
      ∀ (T S_pole : Finset (NumberField.FinitePlace K)), Disjoint T S_pole →
      ∀ (U_fin : NumberField.FinitePlace K → Matrix (Fin N) (Fin N) K)
        (δ_fin : NumberField.FinitePlace K → Fin N → ℝ),
        (∀ (v : NumberField.FinitePlace K), v ∈ T → v (U_fin v).det = 1) →
        (∀ (v : NumberField.FinitePlace K), v ∈ T → ∀ a : Fin N, 0 < δ_fin v a) →
        (∀ (v : NumberField.FinitePlace K), v ∈ T → ∀ a b : Fin N,
          v ((U_fin v * M) a b) ≤ δ_fin v a) →
        ∀ (B_fin : NumberField.FinitePlace K → ℝ),
          (∀ (v : NumberField.FinitePlace K), v ∈ S_pole → 1 ≤ B_fin v) →
          (∀ (v : NumberField.FinitePlace K), v ∈ S_pole → ∀ a b : Fin N, v (M a b) ≤ B_fin v) →
          (∀ (v : NumberField.FinitePlace K), v ∉ T → v ∉ S_pole →
            ∀ a b : Fin N, v (M a b) ≤ 1) →
          (∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * ∑ a : Fin N, γ_arch w a) +
              (∑ v ∈ T, ∑ a : Fin N, -Real.log (δ_fin v a)) ≤
            (Module.finrank ℚ K : ℝ) * ((N : ℝ) * Real.log (N : ℝ)) +
              (N : ℝ) * (∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * Real.log (C_arch w)) +
              (N : ℝ) * (∑ v ∈ S_pole, Real.log (B_fin v)))

theorem productWronskianJetIndexAndAdelicMultiweightFiltration_proved :
    ProductWronskianJetIndexAndAdelicMultiweightFiltration := by
  refine ⟨fun K _ _ r d_cap =>
      ⟨fun nodes hinj => det_productWronskianMatrix_ne_zero d_cap nodes hinj,
       fun c hc ξ => exists_low_order_nonvanishing_jet_of_product_grid d_cap hc ξ⟩,
    fun K _ _ N hN M hdet U_arch C_arch γ_arch hU_arch hC_pos hM_arch T S_pole hdisj
      U_fin δ_fin hU_fin hδ_pos hM_fin B_fin hB_one hM_pole hM_out =>
      adelic_multiweight_filtration_determinant_bound hN M hdet U_arch C_arch γ_arch
        hU_arch hC_pos hM_arch T S_pole hdisj U_fin δ_fin hU_fin hδ_pos hM_fin
        B_fin hB_one hM_pole hM_out⟩

/-- **Prime-Degree Vandermonde Discriminant Shell Collapse Theorem**:
Over any algebraic number field `K` of prime degree `[K : ℚ]`, if an archimedean shell radius
`0 ≤ B_arch` satisfies `(2 * B_arch) ^ ([K : ℚ] * ([K : ℚ] - 1)) < |discr K|`, then every algebraic
integer `α ∈ 𝓞 K` bounded by `w (α : K) ≤ B_arch` at all infinite places `w` lies in `ℤ`, and any
finite set `B_shell ⊆ 𝓞 K \ {0}` in that shell has cardinality at most `2 * ⌊B_arch⌋`. -/
@[open_question, search_keys "Vandermonde discriminant" "prime degree number field" "small height shell" "Minkowski shell" "uniform abc"]
def PrimeDegreeSmallHeightShellCollapse : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Nat.Prime (Module.finrank ℚ K) →
    ∀ (B_arch : ℝ), 0 ≤ B_arch →
      (2 * B_arch) ^ (Module.finrank ℚ K * (Module.finrank ℚ K - 1)) <
        |(NumberField.discr K : ℝ)| →
      (∀ (α : 𝓞 K), (∀ w : NumberField.InfinitePlace K, w (α : K) ≤ B_arch) →
        ∃ m : ℤ, α = (m : 𝓞 K) ∧ |(m : ℝ)| ≤ B_arch) ∧
      (∀ (B_shell : Finset (𝓞 K)),
        (∀ α ∈ B_shell, α ≠ 0) →
        (∀ α ∈ B_shell, ∀ w : NumberField.InfinitePlace K, w (α : K) ≤ B_arch) →
        B_shell.card ≤ 2 * Nat.floor B_arch)

theorem primeDegreeSmallHeightShellCollapse_proved :
    PrimeDegreeSmallHeightShellCollapse := by
  intro K _ _ hp B_arch hB hlt
  exact ⟨fun α hw => prime_degree_small_shell_collapses_to_int hp hB hlt hw,
    fun B_shell hnz hw => prime_degree_small_shell_card_le hp hB hlt B_shell hnz hw⟩

/-- **Unconditional Three-Cusp `S₃`-Orbit Proximity Extraction and Conditional Three-Cusp
Casoratian Determinant Contraction**:
1. Unconditionally over any algebraic number field `K`, for `x ∈ K \ {0, 1}`,
   `logarithmicRadical x ≤ W`, and `1 ≤ d`, the `{0, 1, ∞}` orbit
   `sThreeOrbitCenters x = ![(1 - x)⁻¹, x⁻¹, x / (x - 1)]` admits pairwise-disjoint finite-place
   proximity sets `T_fin` and pairwise-disjoint-support archimedean proximity weights `g_arch`
   capturing `(3 * Height.logHeight₁ x - [K : ℚ] * log 2) / d` at single (`1 × [K : ℚ] * W`)
   radical rounding cost (`extract_sThreeOrbit_simultaneous_proximity`).
2. Under the distinct-center restrictions `x ≠ 0`, `x ≠ 1`, `x ≠ -1`, `2 * x ≠ 1`,
   `x ^ 2 - x + 1 ≠ 0` and auxiliary `S₃`-orbit multiplier/proximity hypotheses,
   `sThreeOrbit_three_cusp_casoratian_height_contraction` contracts `(3 * Height.logHeight₁ x - [K : ℚ] * log 2) / (2 * q)`
   inside a single non-singular three-center Casoratian determinant. -/
@[open_question, search_keys "three cusps" "S3 orbit" "simultaneous proximity" "logarithmic radical" "Casoratian abc"]
def ThreeCuspOrbitSimultaneousProximityAndCasoratianContraction : Prop :=
  (∀ (K : Type) [Field K] [NumberField K] (x : K), x ≠ 0 → x ≠ 1 →
    ∀ (W : ℝ), logarithmicRadical x ≤ W →
    ∀ (d : ℕ), 1 ≤ d →
      let z : Fin 3 → K := sThreeOrbitCenters x
      let n_K : ℝ := (Module.finrank ℚ K : ℝ)
      ∃ (T_fin : Fin 3 → Finset (NumberField.FinitePlace K))
        (δ_fin : NumberField.FinitePlace K → ℝ)
        (g_arch : Fin 3 → NumberField.InfinitePlace K → ℝ),
        let G_center : Fin 3 → ℝ := fun j =>
          (∑ v ∈ T_fin j, Real.log ((δ_fin v)⁻¹)) +
            ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch j w
        Pairwise (fun j₁ j₂ => Disjoint (T_fin j₁) (T_fin j₂)) ∧
        (∀ j, ∀ v ∈ T_fin j, 0 < δ_fin v ∧ δ_fin v ≤ 1) ∧
        (∀ j, ∀ v ∈ T_fin j, v (z j) = 1 ∧ ∀ q ≤ d, v (z j - 1) ≤ (δ_fin v) ^ q) ∧
        (∀ j w, 0 ≤ g_arch j w) ∧
        (∀ w j₁ j₂, 0 < g_arch j₁ w → 0 < g_arch j₂ w → j₁ = j₂) ∧
        (∀ j w, 0 < g_arch j w →
          1 / 2 ≤ w (z j) ∧ ∀ q ≤ d, w (z j - 1) ≤ Real.exp (-(q : ℝ) * g_arch j w)) ∧
        (3 * Height.logHeight₁ x - n_K * Real.log 2) / (d : ℝ) -
            n_K * W - 3 * n_K * Real.log 8 ≤ ∑ j : Fin 3, G_center j ∧
        ∑ j : Fin 3, G_center j ≤
          (2 * Height.logHeight₁ x + Height.logHeight₁ (1 - x)) / (d : ℝ)) ∧
  (∀ (K : Type) [Field K] [NumberField K] (m q : ℕ), 2 ≤ m → q.Prime →
    ∀ (v_vec : Fin m → ℤ),
      (∀ i : Fin m, 2 * |v_vec i| ≤ (m : ℤ) * (q : ℤ)) →
      (∀ i : Fin m, ∃ n_i : ℤ, v_vec i = (i.val : ℤ) + (m : ℤ) * n_i) →
      ∀ (x : K), x ≠ 0 → x ≠ 1 → x ≠ -1 → 2 * x ≠ 1 → x ^ 2 - x + 1 ≠ 0 →
      ∀ (W : ℝ), logarithmicRadical x ≤ W →
      ∀ (T_fin : Fin 3 → Finset (NumberField.FinitePlace K)),
        Pairwise (fun j₁ j₂ => Disjoint (T_fin j₁) (T_fin j₂)) →
        ∀ (δ_fin : NumberField.FinitePlace K → ℝ),
          (∀ j, ∀ v ∈ T_fin j, 0 < δ_fin v ∧ δ_fin v ≤ 1) →
          (∀ j, ∀ v ∈ T_fin j,
            v (sThreeOrbitCenters x j) = 1 ∧
              v (sThreeOrbitCenters x j - 1) ≤ (δ_fin v) ^ q) →
          ∀ (g_arch : Fin 3 → NumberField.InfinitePlace K → ℝ),
            (∀ j w, 0 ≤ g_arch j w) →
            (∀ w j₁ j₂, 0 < g_arch j₁ w → 0 < g_arch j₂ w → j₁ = j₂) →
            (∀ j w, 0 < g_arch j w →
              1 / 2 ≤ w (sThreeOrbitCenters x j) ∧
                w (sThreeOrbitCenters x j - 1) ≤ Real.exp (-(q : ℝ) * g_arch j w)) →
            ((3 * Height.logHeight₁ x - (Module.finrank ℚ K : ℝ) * Real.log 2) / (q : ℝ) -
                (Module.finrank ℚ K : ℝ) * W - 3 * (Module.finrank ℚ K : ℝ) * Real.log 8 ≤
              ∑ j : Fin 3,
                ((∑ v ∈ T_fin j, Real.log ((δ_fin v)⁻¹)) +
                  ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch j w)) →
            ∀ (ϖ : Fin 3 → Fin m → K), (∀ j i, ϖ j i ≠ 0) →
            ∀ (ρ_star : Fin 3 → K), (∀ j, ρ_star j ≠ 0) →
            ∀ (ρ : Fin 3 → Fin m → K), (∀ j i, ρ j i ≠ 0) →
              (∀ (v : NumberField.FinitePlace K) (j : Fin 3), v (ρ_star j) ≤ 1) →
              (∀ (v : NumberField.FinitePlace K) (j : Fin 3) (i : Fin m), v (ρ j i) ≤ 1) →
              (∀ j, ∀ v ∈ T_fin j, ∀ i : Fin m, v (ϖ j i) = 1) →
              (∀ j, ∀ v ∈ T_fin j, ∀ i : Fin m, v (ρ j i * ϖ j i - ρ_star j) ≤ δ_fin v) →
              ∀ (B_arch : Fin 3 → ℝ), (∀ j, 1 ≤ B_arch j) →
                (∀ (w : NumberField.InfinitePlace K) (j : Fin 3), w (ρ_star j) ≤ B_arch j) →
                (∀ (w : NumberField.InfinitePlace K) (j : Fin 3) (i : Fin m), w (ρ j i) ≤ B_arch j) →
                (∀ j w, 0 < g_arch j w →
                  ∀ i : Fin m, w (ρ j i * ϖ j i / ρ_star j - 1) ≤ Real.exp (-g_arch j w)) →
                let n_K : ℝ := (Module.finrank ℚ K : ℝ)
                (3 * Height.logHeight₁ x - n_K * Real.log 2) / (2 * (q : ℝ)) ≤
                  (∑ j : Fin 3, Height.logHeight (casoratianPsi 3 m q v_vec (sThreeOrbitCenters x j) (ϖ j))) /
                      (paramD m q : ℝ) +
                    n_K * W / 2 +
                    n_K * (1 / 2 + 1 / ((m : ℝ) + 1)) * (∑ j : Fin 3, Real.log (B_arch j)) +
                    n_K * (((m : ℝ) + 1) * (2 : ℝ) ^ m *
                        (9 + 6 / (paramD m q : ℝ)) +
                      3 * (28 + 9 / (paramD m q : ℝ)) + 3 * Real.log 8 / 2))

theorem threeCuspOrbitSimultaneousProximityAndCasoratianContraction_proved :
    ThreeCuspOrbitSimultaneousProximityAndCasoratianContraction := by
  refine ⟨?_, ?_⟩
  · intro K _ _ x hx0 hx1 W hW d hd
    obtain ⟨T_fin, δ_fin, g_arch, hT, hδ, hv, hgnn, hgd, hgw, _, hlow3, hup⟩ :=
      extract_sThreeOrbit_simultaneous_proximity hx0 hx1 hW hd
    exact ⟨T_fin, δ_fin, g_arch, hT, hδ, hv, hgnn, hgd, hgw, hlow3, hup⟩
  · intro K _ _ m q hm hq v_vec hv hv_mod x hx0 hx1 hxn hxh hxc W hW T_fin hT_disj δ_fin
      hδ_b hv_p g_arch hg_nn hg_disj hw_p hG_cap ϖ hϖ ρ_star hρs ρ hρ hv_is hv_iρ
      hv_uϖ hv_pf B_arch hB1 hw_ρs hw_ρ hw_pf
    exact sThreeOrbit_three_cusp_casoratian_height_contraction hm hq hv hv_mod hx0 hx1 hxn hxh
      hxc hW hT_disj hδ_b hv_p hg_nn hg_disj hw_p hG_cap hϖ hρs hρ hv_is hv_iρ hv_uϖ hv_pf
      B_arch hB1 hw_ρs hw_ρ hw_pf

/-- **Conditional Galois-Splitting Implication `EffectiveSubspaceStatement → EffectiveRoth` and
Explicit Threshold Formula Comparison**:
1. Conditionally on the open `EffectiveSubspaceStatement`, lifting any `f : ℤ[X]`
   (`2 ≤ f.natDegree`) with real root `α : ℝ` to its Galois splitting field
   `E = (f.map (Int.castRingHom ℚ)).SplittingField` and pairing each infinite place `w` with a root
   `r_w ∈ E` satisfying `w.embedding r_w = (α : ℂ)` yields the effective Roth bound
   `(q : ℝ) ^ (-2 - 1 / (n + 1)) < |α - p / q|` for all coprime `(p : ℤ, q : ℕ)` (`0 < q`) above
   the explicit splitting-field threshold.
2. For all `d ≥ 2` and `n : ℕ`, `(rothExplicitThreshold d n) ^ (d ^ 7) < singleBound 2 (d + 1) d (2 * n + 1)`
   (comparing the explicit threshold formula `rothExplicitThreshold d n` with `singleBound`
   specialized at field degree `d`). -/
@[open_question, search_keys "EffectiveSubspace" "EffectiveRoth" "splitting field" "Roth theorem" "Cauchy Mahler" "Alpoge 2026"]
def GaloisSplittingSubspaceImpliesEffectiveRothAndThresholdGap : Prop :=
  (EffectiveSubspaceStatement →
    ∀ (n : ℕ) (f : ℤ[X]), 2 ≤ f.natDegree →
      ∀ (α : ℝ), Polynomial.aeval α f = 0 →
        ∀ (p : ℤ) (q : ℕ), 0 < q → Nat.Coprime p.natAbs q →
          let E : Type := (f.map (Int.castRingHom ℚ)).SplittingField
          (singleBound 2 (f.natDegree + 1) (Module.finrank ℚ E) (2 * n + 1) : ℝ) *
            (1 + Real.log (∑ i ∈ f.support, |(f.coeff i : ℝ)|) +
              Real.log |(NumberField.discr E : ℝ)|) < Real.log (q : ℝ) →
          (q : ℝ) ^ (-(2 : ℝ) - 1 / ((n : ℝ) + 1)) < |α - (p : ℝ) / (q : ℝ)|) ∧
  (∀ (d n : ℕ), 2 ≤ d →
    rothExplicitThreshold d n < singleBound 2 (d + 1) d (2 * n + 1) ∧
      (rothExplicitThreshold d n) ^ (d ^ 7) < singleBound 2 (d + 1) d (2 * n + 1))

theorem galoisSplittingSubspaceImpliesEffectiveRothAndThresholdGap_proved :
    GaloisSplittingSubspaceImpliesEffectiveRothAndThresholdGap := by
  unfold GaloisSplittingSubspaceImpliesEffectiveRothAndThresholdGap
  exact ⟨effectiveSubspace_implies_effective_roth_splittingField,
    galois_splitting_subspace_vs_roth_threshold_gap⟩

/-! ## Open frontier question -/

/-- **Vojta's Uniform Degree-Normalized Number-Field `abc` Conjecture**:
For every `ε > 0`, does there exist a field-independent constant `C > 0` (depending only on `ε`,
independent of both `[K : ℚ]` and `discr K`) such that for every algebraic number field `K` and
every `x ∈ K \ {0, 1}`,
`absoluteLogHeight x ≤ C + (1 + ε) * (logarithmicRadical x + log |discr K| / [K : ℚ])`?
Over `K = ℚ` (`discr ℚ = 1`), this specializes directly to the Masser–Oesterlé `abc` conjecture. -/
@[open_question, search_keys "uniform abc conjecture" "Vojta abc" "number field abc" "logarithmic radical" "discriminant"]
def UniformDegreeNormalizedNumberFieldAbcConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Type) [Field K] [NumberField K] (x : K),
        x ≠ 0 → x ≠ 1 →
        absoluteLogHeight x ≤
          C + (1 + ε) *
            (logarithmicRadical x +
              Real.log |(NumberField.discr K : ℝ)| / (Module.finrank ℚ K : ℝ))

end TruthMines.AdelicCasoratianAndUniformAbc
