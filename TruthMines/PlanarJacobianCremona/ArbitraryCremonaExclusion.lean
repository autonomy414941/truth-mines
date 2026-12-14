import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Span
import TruthMines.PlanarJacobianCremona.TangentSweepValuation

/-!
# Arbitrary-Depth 2D Cremona Transformations and Planar Tangent Sweep Exclusions

Motivated by David E. Speyer's July 2026 question (*The geometry and structure of Gallagher's
counterexamples to the Jacobian conjecture*, p. 3, asking whether composing a 2D curve tangent
sweep with compositions of monomial maps and linear maps can produce a 2-variable Jacobian
Conjecture counterexample) and Shuhong Gao's 2D tangent-sweep analysis (*Counterexamples to the
Jacobian conjecture in dimensions greater than two*, `arXiv:2608.00222v2`, §3.1), we formulate and
study the general problem of arbitrary-depth two-sided birational (Cremona) pre- and
post-compositions

`F = Ψ ∘ T ∘ Φ : 𝔸²_K ⇢ 𝔸²_K`

around a general non-collinear planar curve tangent sweep
`T(γ, w) = (p(w) + γ u(w), q(w) + γ v(w))` (`p' q'' ≠ q' p''`, `p' v = q' u`, `u ≠ 0`,
including `deg p = 1` rectifiable curves and Speyer's canonical velocity `(u, v) = (p', q')`)
over any characteristic-zero field `K`.

Here `Φ ∈ Cr₂(K)` is represented without depth or generator restrictions by any `K`-algebra
automorphism `φ : K(γ, w) ≃ₐ[K] K(x, y)` of the bivariate rational function field (pullback
`g ↦ g ∘ Φ`), and `Ψ` is any arbitrary-depth rational or Cremona transformation whose composite
with `T ∘ Φ` yields polynomials `(F₁, F₂) ∈ K[x, y]²` (so `K(F₁, F₂) ⊆ φ(K(T₁, T₂))`).

## Main Theorems

1. **Explicit Rational / Cremona Post-Composition Subfield Containment**
   (`kellerSubfield_le_map_sweepSubfield_of_rational_postComposition`):
   For any arbitrary-degree rational map `Ψ = (Ψ₁ / Θ₁, Ψ₂ / Θ₂)` (`Θᵢ(T₁, T₂) ≠ 0`) and any
   `φ ∈ Cr₂(K)` such that `Fᵢ = φ(Ψᵢ(T₁, T₂) / Θᵢ(T₁, T₂)) ∈ K[x, y]`, we have
   `kellerSubfield F₁ F₂ ≤ (tangentSweepSubfield p q u v).map φ.toRingHom`.
2. **Unconditional Arbitrary-Depth Non-Birationality, Degree `≥ 3` Obstruction & Subalgebra Rigidity**
   (`arbitrary_cremona_sweep_not_birational`,
    `arbitrary_cremona_sweep_finrank_ne_one_ne_two`,
    `arbitrary_cremona_sweep_finrank_ge_three`,
    `arbitrary_cremona_sweep_subalgebra_rigidity`):
   Across **all** `φ ∈ Cr₂(K)` and **all** post-compositions `Ψ` without any center restriction,
   every hypothetical Keller pair `(F₁, F₂)` satisfies `K(F₁, F₂) ≠ K(x, y)`,
   `[K(x, y) : K(F₁, F₂)] ∉ {1, 2}` (combining our Even Ramification Valuation Theorem with
   Wang's 1980 Quadratic Theorem), and `{G ∈ K[x, y] | G ∈ K(F₁, F₂)} = K[F₁, F₂]`.
3. **Unified Finite-Center Arbitrary-Depth Pre-Cremona × Arbitrary-Depth Post-Cremona Exclusion**
   (`not_isPlanarKellerPair_of_finiteCenter_cremona`):
   Over **any** characteristic-zero field `K` (without requiring algebraic closure), if `φ ∈ Cr₂(K)`
   has finite `γ`-adic center on `𝔸²_K` (`0 ≤ ν(x)` and `0 ≤ ν(y)`), then **no** arbitrary-depth
   rational or Cremona post-composition `Ψ` can ever produce a planar Keller pair `(F₁, F₂)` —
   simultaneously eliminating **all height-1 curve centers (Case A)** via `Squarefree (M(F₁, F₂))`
   and **all height-2 blown-up point centers (Case B1)** via inductive Taylor congruences modulo
   `(x - x₀, y - y₀)^k`.
4. **Unconditional Arbitrary-Depth `Φ ∈ Aut(𝔸²_K)` × Arbitrary-Depth Rational / Cremona `Ψ` Exclusion**
   (`not_isPlanarKellerPair_of_preAutomorphism_arbitrary_postCremona`,
    `speyer_canonical_preAutomorphism_arbitrary_postCremona_exclusion`):
   For **every** polynomial automorphism `Φ : K[γ, w] ≃ₐ[K] K[x, y]` of arbitrary Jung–van der Kulk
   depth, **every** non-collinear polynomial curve `(p, q)`, and **every** arbitrary-depth rational
   or Cremona post-composition `Ψ`, `(F₁, F₂)` is never a planar Keller pair.
-/

set_option autoImplicit false

namespace TruthMines.PlanarJacobianCremona

open MvPolynomial TruthMines.JacobianConjecture

section TransportedValuationAndDegreeBounds

variable {K : Type*} [Field K]

/-- Induced `K`-algebra automorphism of `K(x, y)` from any polynomial automorphism
`Φ : K[γ, w] ≃ₐ[K] K[x, y]` in `Aut(𝔸²_K)` of arbitrary Jung–van der Kulk depth. -/
theorem cremonaOfPolyAut_submonoid
    (Φ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K) :
    Submonoid.map Φ.toRingEquiv.toRingHom.toMonoidHom
      (nonZeroDivisors (MvPolynomial (Fin 2) K)) =
      nonZeroDivisors (MvPolynomial (Fin 2) K) := by
  ext x
  simp only [Submonoid.mem_map, RingEquiv.toRingHom_eq_coe,
    mem_nonZeroDivisors_iff_ne_zero]
  constructor
  · rintro ⟨y, hy, rfl⟩
    intro h0
    exact hy (Φ.injective (h0.trans (map_zero Φ).symm))
  · intro hx
    exact ⟨Φ.symm x, fun h0 => hx (by rw [← Φ.apply_symm_apply x, h0, map_zero]),
      Φ.apply_symm_apply x⟩

noncomputable def cremonaOfPolyAut
    (Φ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K) :
    FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
  AlgEquiv.ofRingEquiv
    (f := IsLocalization.ringEquivOfRingEquiv
      (FractionRing (MvPolynomial (Fin 2) K))
      (FractionRing (MvPolynomial (Fin 2) K))
      Φ.toRingEquiv (cremonaOfPolyAut_submonoid Φ))
    (fun c => by
      change IsLocalization.ringEquivOfRingEquiv
          (FractionRing (MvPolynomial (Fin 2) K))
          (FractionRing (MvPolynomial (Fin 2) K))
          Φ.toRingEquiv (cremonaOfPolyAut_submonoid Φ)
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
            (algebraMap K (MvPolynomial (Fin 2) K) c)) =
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
          (algebraMap K (MvPolynomial (Fin 2) K) c)
      rw [IsLocalization.ringEquivOfRingEquiv_eq]
      change algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
          (Φ (algebraMap K (MvPolynomial (Fin 2) K) c)) = _
      rw [Φ.commutes])

theorem cremonaOfPolyAut_algebraMap
    (Φ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)
    (G : MvPolynomial (Fin 2) K) :
    cremonaOfPolyAut Φ
      (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) G) =
    algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (Φ G) := by
  unfold cremonaOfPolyAut
  change IsLocalization.ringEquivOfRingEquiv
      (FractionRing (MvPolynomial (Fin 2) K))
      (FractionRing (MvPolynomial (Fin 2) K))
      Φ.toRingEquiv (cremonaOfPolyAut_submonoid Φ)
      (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) G) = _
  rw [IsLocalization.ringEquivOfRingEquiv_eq]
  rfl

theorem mem_adjoin_pair_iff_exists_aeval
    (F₁ F₂ G : MvPolynomial (Fin 2) K) :
    G ∈ Algebra.adjoin K ({F₁, F₂} : Set (MvPolynomial (Fin 2) K)) ↔
      ∃ P : MvPolynomial (Fin 2) K, MvPolynomial.aeval ![F₁, F₂] P = G := by
  constructor
  · intro hmem
    have hle : Algebra.adjoin K ({F₁, F₂} : Set (MvPolynomial (Fin 2) K)) ≤
        (MvPolynomial.aeval ![F₁, F₂]).range := by
      rw [Algebra.adjoin_le_iff]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact ⟨X 0, by simp⟩
      · exact ⟨X 1, by simp⟩
    exact hle hmem
  · rintro ⟨P, rfl⟩
    induction P using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.aeval_C]
      exact (Algebra.adjoin K ({F₁, F₂} : Set (MvPolynomial (Fin 2) K))).algebraMap_mem c
    | add P₁ P₂ h1 h2 =>
      rw [map_add]
      exact add_mem h1 h2
    | mul_X P₁ j ih =>
      fin_cases j
      · simp only [Fin.zero_eta, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero]
        exact mul_mem ih (Algebra.subset_adjoin (by simp))
      · simp only [Fin.mk_one, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_one,
          Matrix.cons_val_zero]
        exact mul_mem ih (Algebra.subset_adjoin (by simp))

theorem cremonaOfPolyAut_symm_algebraMap
    (Φ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)
    (G : MvPolynomial (Fin 2) K) :
    (cremonaOfPolyAut Φ).symm
      (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) G) =
    algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (Φ.symm G) := by
  apply (cremonaOfPolyAut Φ).injective
  rw [AlgEquiv.apply_symm_apply, cremonaOfPolyAut_algebraMap, AlgEquiv.apply_symm_apply]

/-- Transported `γ`-adic discrete valuation `ν_φ(z) = gammaValuation (φ⁻¹(z))` on `K(x, y)`
for any birational Cremona transformation `φ ∈ Cr₂(K)`. -/
noncomputable def transportedValuation
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    (z : FractionRing (MvPolynomial (Fin 2) K)) : ℤ :=
  gammaValuation (φ.symm z)

theorem transportedValuation_mul
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {z₁ z₂ : FractionRing (MvPolynomial (Fin 2) K)} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) :
    transportedValuation φ (z₁ * z₂) =
      transportedValuation φ z₁ + transportedValuation φ z₂ := by
  unfold transportedValuation
  rw [map_mul]
  exact gammaValuation_mul
    (fun h0 => hz₁ (φ.symm.injective (by simpa using h0)))
    (fun h0 => hz₂ (φ.symm.injective (by simpa using h0)))

theorem transportedValuation_add_ge_min
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {z₁ z₂ : FractionRing (MvPolynomial (Fin 2) K)}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hsum : z₁ + z₂ ≠ 0) :
    min (transportedValuation φ z₁) (transportedValuation φ z₂) ≤
      transportedValuation φ (z₁ + z₂) := by
  unfold transportedValuation
  rw [map_add]
  exact gammaValuation_add_ge_min
    (fun h0 => hz₁ (φ.symm.injective (by simpa using h0)))
    (fun h0 => hz₂ (φ.symm.injective (by simpa using h0)))
    (fun h0 => hsum (φ.symm.injective (by simpa using h0)))

theorem transportedValuation_phi_gamma
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K)) :
    transportedValuation φ
      (φ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0))) = 1 := by
  unfold transportedValuation
  rw [AlgEquiv.symm_apply_apply, gammaValuation_X_zero]

/-- **Explicit Rational / Cremona Post-Composition Subfield Containment**:
if `Ψ = (Ψ₁ / Θ₁, Ψ₂ / Θ₂)` is any rational map (`Ψᵢ, Θᵢ ∈ K[X, Y]`, `Θᵢ(T₁, T₂) ≠ 0`) and
`φ ∈ Cr₂(K)` is any birational pre-composition such that the composite coordinates equal
polynomials `F₁, F₂ ∈ K[x, y]`, then `kellerSubfield F₁ F₂ ≤ φ(tangentSweepSubfield p q u v)`. -/
theorem kellerSubfield_le_map_sweepSubfield_of_rational_postComposition
    {p q u v : Polynomial K}
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {Ψ₁ Θ₁ Ψ₂ Θ₂ F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      φ (algebraMap _ _ (MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] Ψ₁) /
         algebraMap _ _ (MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] Θ₁)))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (algebraMap _ _ (MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] Ψ₂) /
         algebraMap _ _ (MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] Θ₂))) :
    kellerSubfield F₁ F₂ ≤ (tangentSweepSubfield p q u v).map φ.toRingHom := by
  let S := (tangentSweepSubfield p q u v).map φ.toRingHom
  have hgen_mem : ∀ Q : MvPolynomial (Fin 2) K,
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] Q) ∈
        tangentSweepSubfield p q u v := fun Q =>
    Subfield.subset_closure ⟨Q, rfl⟩
  have hF₁_mem :
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ ∈ S := by
    rw [hF₁]
    exact Subfield.mem_map.mpr ⟨_, div_mem (hgen_mem Ψ₁) (hgen_mem Θ₁), rfl⟩
  have hF₂_mem :
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ ∈ S := by
    rw [hF₂]
    exact Subfield.mem_map.mpr ⟨_, div_mem (hgen_mem Ψ₂) (hgen_mem Θ₂), rfl⟩
  have hC_mem : ∀ c : K,
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (MvPolynomial.C c) ∈ S := by
    intro c
    have hcT : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] (MvPolynomial.C c)) ∈
        tangentSweepSubfield p q u v := hgen_mem (MvPolynomial.C c)
    rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq] at hcT
    refine Subfield.mem_map.mpr ⟨_, hcT, ?_⟩
    change φ (algebraMap K (FractionRing (MvPolynomial (Fin 2) K)) c) =
      algebraMap K (FractionRing (MvPolynomial (Fin 2) K)) c
    exact φ.commutes c
  unfold kellerSubfield
  rw [Subfield.closure_le]
  rintro _ ⟨P, rfl⟩
  dsimp only
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    exact hC_mem c
  | add P₁ P₂ h1 h2 =>
    rw [map_add, map_add]
    exact add_mem h1 h2
  | mul_X P₁ j ih =>
    fin_cases j
    · simp only [Fin.zero_eta, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero]
      exact mul_mem ih hF₁_mem
    · simp only [Fin.mk_one, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      exact mul_mem ih hF₂_mem

/-- Every nonzero element of `φ(tangentSweepSubfield p q u v)` has **even** transported valuation. -/
theorem even_transportedValuation_of_mem_map_sweepSubfield [CharZero K]
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {z : FractionRing (MvPolynomial (Fin 2) K)}
    (hz_mem : z ∈ (tangentSweepSubfield p q u v).map φ.toRingHom) (hz_ne : z ≠ 0) :
    Even (transportedValuation φ z) := by
  rcases Subfield.mem_map.mp hz_mem with ⟨w, hw_mem, rfl⟩
  change Even (gammaValuation (φ.symm (φ w)))
  rw [AlgEquiv.symm_apply_apply]
  have hw_ne : w ≠ 0 := fun h0 => hz_ne (by simp [h0])
  exact even_gammaValuation_of_mem_sweepSubfield hwr hpar hu hw_mem hw_ne

/-- **Unconditional Arbitrary-Depth Non-Birationality**:
across **all** `φ ∈ Cr₂(K)` and **all** post-compositions `Ψ` (with no center restriction),
`kellerSubfield F₁ F₂` is strictly smaller than `K(x, y)`. -/
theorem arbitrary_cremona_sweep_not_birational [CharZero K]
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hle : kellerSubfield F₁ F₂ ≤ (tangentSweepSubfield p q u v).map φ.toRingHom) :
    kellerSubfield F₁ F₂ ≠ ⊤ := by
  intro htop
  let zγ := φ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0))
  have hz_mem : zγ ∈ (tangentSweepSubfield p q u v).map φ.toRingHom :=
    hle (by rw [htop]; trivial)
  have hz_ne : zγ ≠ 0 := by
    intro h0
    have hX : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0) = 0 :=
      φ.injective (h0.trans (map_zero φ).symm)
    exact MvPolynomial.X_ne_zero (0 : Fin 2) ((IsFractionRing.to_map_eq_zero_iff).mp hX)
  have heven := even_transportedValuation_of_mem_map_sweepSubfield hwr hpar hu φ hz_mem hz_ne
  rw [transportedValuation_phi_gamma φ] at heven
  rcases heven with ⟨k, hk⟩
  omega

/-- **Unconditional Arbitrary-Depth Degree `∉ {1, 2}` Theorem**:
combining Even Ramification Valuation with Wang's 1980 Quadratic Theorem, any hypothetical planar
Keller pair `(F₁, F₂)` arising from **any** non-collinear curve `(p, q)` (including `deg p = 1`)
and **any** arbitrary-depth Cremona pre/post-compositions `Φ, Ψ ∈ Cr₂(K)` cannot have field
extension degree `1` or `2`. -/
theorem arbitrary_cremona_sweep_finrank_ne_one_ne_two [CharZero K]
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hK : IsPlanarKellerPair F₁ F₂)
    (hle : kellerSubfield F₁ F₂ ≤ (tangentSweepSubfield p q u v).map φ.toRingHom) :
    Module.finrank (kellerSubfield F₁ F₂) (FractionRing (MvPolynomial (Fin 2) K)) ≠ 1 ∧
      Module.finrank (kellerSubfield F₁ F₂) (FractionRing (MvPolynomial (Fin 2) K)) ≠ 2 := by
  refine ⟨?_, wang_quadratic_jacobian_theorem_1980 hK⟩
  intro hfr1
  apply arbitrary_cremona_sweep_not_birational hwr hpar hu φ hle
  have : Module.Finite (kellerSubfield F₁ F₂) (FractionRing (MvPolynomial (Fin 2) K)) :=
    Module.finite_of_finrank_pos (by omega)
  let S1 := Submodule.span (kellerSubfield F₁ F₂)
    ({(1 : FractionRing (MvPolynomial (Fin 2) K))} : Set (FractionRing (MvPolynomial (Fin 2) K)))
  have hS1_fr : Module.finrank (kellerSubfield F₁ F₂) S1 = 1 :=
    finrank_span_singleton one_ne_zero
  have hS1_top : S1 = ⊤ := Submodule.eq_top_of_finrank_eq (hS1_fr.trans hfr1.symm)
  ext z
  simp only [Subfield.mem_top, iff_true]
  have hz : z ∈ S1 := by rw [hS1_top]; trivial
  rcases Submodule.mem_span_singleton.mp hz with ⟨c, rfl⟩
  change (c : FractionRing (MvPolynomial (Fin 2) K)) * 1 ∈ kellerSubfield F₁ F₂
  rw [mul_one]
  exact c.2

/-- Whenever `[K(x, y) : K(F₁, F₂)] < ∞`, any hypothetical planar Keller pair `(F₁, F₂)` obtained
from arbitrary-depth `Φ, Ψ ∈ Cr₂(K)` must have extension degree **at least `3`**. -/
theorem arbitrary_cremona_sweep_finrank_ge_three [CharZero K]
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hK : IsPlanarKellerPair F₁ F₂)
    (hle : kellerSubfield F₁ F₂ ≤ (tangentSweepSubfield p q u v).map φ.toRingHom)
    [Module.Finite (kellerSubfield F₁ F₂) (FractionRing (MvPolynomial (Fin 2) K))] :
    3 ≤ Module.finrank (kellerSubfield F₁ F₂) (FractionRing (MvPolynomial (Fin 2) K)) := by
  have hpos : 0 < Module.finrank (kellerSubfield F₁ F₂) (FractionRing (MvPolynomial (Fin 2) K)) :=
    Module.finrank_pos
  obtain ⟨hne1, hne2⟩ := arbitrary_cremona_sweep_finrank_ne_one_ne_two hwr hpar hu φ hK hle
  omega

/-- **Post-Cremona Subalgebra Rigidity**:
if `Ψ ∈ Cr₂(K)` is birational on `(T₁, T₂)` so that `kellerSubfield F₁ F₂ = φ(K(T₁, T₂))` for a
planar Keller pair `(F₁, F₂)`, then the subalgebra of polynomials `φ(K(T₁, T₂)) ∩ K[x, y]`
cannot be a singular-fiber ring and is forced to coincide with `K[F₁, F₂]`. -/
theorem arbitrary_cremona_sweep_subalgebra_rigidity [CharZero K]
    {p q u v : Polynomial K}
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hK : IsPlanarKellerPair F₁ F₂)
    (heq : kellerSubfield F₁ F₂ = (tangentSweepSubfield p q u v).map φ.toRingHom)
    (G : MvPolynomial (Fin 2) K) :
    algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) G ∈
      (tangentSweepSubfield p q u v).map φ.toRingHom ↔
      G ∈ Algebra.adjoin K ({F₁, F₂} : Set (MvPolynomial (Fin 2) K)) := by
  rw [← heq, mem_kellerSubfield_iff hK]
  constructor
  · rintro ⟨A, B, hB_ne, hdiv⟩
    have hBF : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (MvPolynomial.aeval ![F₁, F₂] B) ≠ 0 := by
      intro h0
      exact hB_ne (aeval_injective_of_isPlanarKellerPair hK
        ((IsFractionRing.to_map_eq_zero_iff).mp h0))
    have hmul : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (MvPolynomial.aeval ![F₁, F₂] B * G) =
        algebraMap _ _ (MvPolynomial.aeval ![F₁, F₂] A) := by
      rw [map_mul, hdiv, mul_div_cancel₀ _ hBF]
    have hpoly : MvPolynomial.aeval ![F₁, F₂] B * G = MvPolynomial.aeval ![F₁, F₂] A :=
      IsFractionRing.injective _ _ hmul
    rcases planar_keller_algebraic_fullness hK hB_ne hpoly with ⟨P, rfl⟩
    rw [mem_adjoin_pair_iff_exists_aeval]
    exact ⟨P, rfl⟩
  · intro hmem
    rw [mem_adjoin_pair_iff_exists_aeval] at hmem
    rcases hmem with ⟨P, rfl⟩
    refine ⟨P, 1, one_ne_zero, ?_⟩
    rw [map_one, map_one, div_one]

end TransportedValuationAndDegreeBounds

section GammaValuationRingAndResidue

variable {K : Type*} [Field K]

/-- Evaluation at `γ = 0` (`X 0 ↦ 0, X 1 ↦ Polynomial.X`), mapping `K[γ, w]` onto `K[w]`. -/
noncomputable def evalGammaZero : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K :=
  MvPolynomial.aeval ![0, Polynomial.X]

theorem evalGammaZero_eq_coeff_zero (G : MvPolynomial (Fin 2) K) :
    evalGammaZero G = (bivToPolyPoly K G).coeff 0 := by
  let ccAlg : Polynomial (Polynomial K) →ₐ[K] Polynomial K :=
    { toRingHom := Polynomial.constantCoeff
      commutes' := fun c => by
        have hc : algebraMap K (Polynomial (Polynomial K)) c =
            Polynomial.C (Polynomial.C c) := rfl
        rw [hc]
        simp [Polynomial.algebraMap_eq] }
  have heq : evalGammaZero (K := K) = ccAlg.comp (bivToPolyPoly K).toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · unfold evalGammaZero
      simp only [Fin.zero_eta, MvPolynomial.aeval_X, Matrix.cons_val_zero, AlgHom.comp_apply]
      change (0 : Polynomial K) = Polynomial.constantCoeff (bivToPolyPoly K (X 0))
      rw [bivToPolyPoly_X_zero]
      simp
    · unfold evalGammaZero
      have hX1 : (X (1 : Fin 2) : MvPolynomial (Fin 2) K) =
          Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) K)
            (Polynomial.X : Polynomial K) := by simp
      simp only [Fin.mk_one, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero,
        AlgHom.comp_apply]
      change Polynomial.X = Polynomial.constantCoeff (bivToPolyPoly K (X 1))
      rw [hX1, bivToPolyPoly_aeval_X_one]
      simp
  exact congrArg (fun f : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K => f G) heq

theorem evalGammaZero_ne_zero_iff_gammaOrdPoly_eq_zero {G : MvPolynomial (Fin 2) K} :
    evalGammaZero G ≠ 0 ↔ G ≠ 0 ∧ gammaOrdPoly G = 0 := by
  rw [evalGammaZero_eq_coeff_zero]
  unfold gammaOrdPoly
  constructor
  · intro hne
    have hg_ne : bivToPolyPoly K G ≠ 0 := fun h0 => hne (by simp [h0])
    have hG_ne : G ≠ 0 := fun h0 => hg_ne (by simp [h0])
    refine ⟨hG_ne, Polynomial.natTrailingDegree_eq_zero_of_constantCoeff_ne_zero ?_⟩
    simpa [Polynomial.constantCoeff_apply] using hne
  · rintro ⟨hG_ne, hntd⟩
    have hg_ne : bivToPolyPoly K G ≠ 0 := fun h0 =>
      hG_ne ((bivToPolyPoly K).injective (by simpa using h0))
    have hc_ne := Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hg_ne
    unfold Polynomial.trailingCoeff at hc_ne
    rwa [hntd] at hc_ne

theorem exists_X_zero_pow_mul_of_le_gammaOrdPoly {G : MvPolynomial (Fin 2) K} {k : ℕ}
    (hG : G ≠ 0) (hk : k ≤ gammaOrdPoly G) :
    ∃ G' : MvPolynomial (Fin 2) K, G' ≠ 0 ∧
      G = (X (0 : Fin 2)) ^ k * G' ∧ gammaOrdPoly G' = gammaOrdPoly G - k := by
  have hdvd_poly : (Polynomial.X : Polynomial (Polynomial K)) ^ k ∣ bivToPolyPoly K G := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (lt_of_lt_of_le hd hk)
  rcases hdvd_poly with ⟨g', hg'⟩
  let G' := (bivToPolyPoly K).symm g'
  have hGG' : G = (X (0 : Fin 2)) ^ k * G' := by
    apply (bivToPolyPoly K).injective
    rw [hg', map_mul, map_pow, bivToPolyPoly_X_zero, AlgEquiv.apply_symm_apply]
  have hG'_ne : G' ≠ 0 := fun h0 => hG (by simp [hGG', h0])
  refine ⟨G', hG'_ne, hGG', ?_⟩
  have hXpow_ne : (X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ k ≠ 0 :=
    pow_ne_zero k (MvPolynomial.X_ne_zero 0)
  have hord := congrArg gammaOrdPoly hGG'
  have hord_pow : gammaOrdPoly ((X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ k) = k := by
    unfold gammaOrdPoly
    rw [map_pow, bivToPolyPoly_X_zero, Polynomial.natTrailingDegree_X_pow]
  rw [gammaOrdPoly_mul hXpow_ne hG'_ne, hord_pow] at hord
  omega

/-- The `γ`-adic valuation subalgebra `O_γ = {z ∈ K(γ, w) | z = 0 ∨ 0 ≤ gammaValuation z}`. -/
noncomputable def gammaValSubalgebra (K : Type*) [Field K] :
    Subalgebra K (FractionRing (MvPolynomial (Fin 2) K)) where
  carrier := {z | z = 0 ∨ 0 ≤ gammaValuation z}
  mul_mem' := by
    rintro z₁ z₂ (rfl | h1) (rfl | h2)
    · exact Or.inl ( zero_mul _)
    · exact Or.inl (zero_mul _)
    · exact Or.inl (mul_zero _)
    · by_cases hz₁ : z₁ = 0
      · exact Or.inl (by simp [hz₁])
      · by_cases hz₂ : z₂ = 0
        · exact Or.inl (by simp [hz₂])
        · exact Or.inr (by rw [gammaValuation_mul hz₁ hz₂]; omega)
  one_mem' := by
    right
    have h1 : (1 : FractionRing (MvPolynomial (Fin 2) K)) =
        algebraMap (MvPolynomial (Fin 2) K) _ 1 := (map_one _).symm
    rw [h1, gammaValuation_algebraMap one_ne_zero]
    exact Int.natCast_nonneg _
  add_mem' := by
    rintro z₁ z₂ (rfl | h1) (rfl | h2)
    · exact Or.inl (add_zero _)
    · rw [zero_add]; exact Or.inr h2
    · rw [add_zero]; exact Or.inr h1
    · by_cases hz₁ : z₁ = 0
      · rw [hz₁, zero_add]; exact Or.inr h2
      · by_cases hz₂ : z₂ = 0
        · rw [hz₂, add_zero]; exact Or.inr h1
        · by_cases hsum : z₁ + z₂ = 0
          · exact Or.inl hsum
          · exact Or.inr (le_trans (le_min h1 h2) (gammaValuation_add_ge_min hz₁ hz₂ hsum))
  zero_mem' := Or.inl rfl
  algebraMap_mem' := by
    intro c
    by_cases hc : c = 0
    · subst hc; exact Or.inl (map_zero _)
    · right
      have hC : algebraMap K (FractionRing (MvPolynomial (Fin 2) K)) c =
          algebraMap (MvPolynomial (Fin 2) K) _ (MvPolynomial.C c) := rfl
      have hC_ne : (MvPolynomial.C c : MvPolynomial (Fin 2) K) ≠ 0 := by
        simpa using hc
      rw [hC, gammaValuation_algebraMap hC_ne]
      exact Int.natCast_nonneg _

theorem exists_clean_rep_of_mem_gammaValSubalgebra
    (z : gammaValSubalgebra K) :
    ∃ A B : MvPolynomial (Fin 2) K,
      evalGammaZero B ≠ 0 ∧
      (z : FractionRing (MvPolynomial (Fin 2) K)) =
        algebraMap _ _ A / algebraMap _ _ B := by
  by_cases hz : (z : FractionRing (MvPolynomial (Fin 2) K)) = 0
  · refine ⟨0, 1, ?_, by simp [hz]⟩
    rw [map_one]
    exact one_ne_zero
  · have hnonneg : 0 ≤ gammaValuation (z : FractionRing (MvPolynomial (Fin 2) K)) :=
      z.2.resolve_left hz
    obtain ⟨A₀, B₀, hB₀_mem, hdiv⟩ :=
      IsFractionRing.div_surjective (A := MvPolynomial (Fin 2) K)
        (z : FractionRing (MvPolynomial (Fin 2) K))
    have hB₀ : B₀ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hB₀_mem
    have hA₀ : A₀ ≠ 0 := fun h0 => hz (by rw [← hdiv, h0, map_zero, zero_div])
    rw [gammaValuation_eq_sub hA₀ hB₀ hdiv.symm] at hnonneg
    let k₀ := gammaOrdPoly B₀
    have hle : k₀ ≤ gammaOrdPoly A₀ := by dsimp [k₀]; omega
    obtain ⟨A, _, hA_eq, _⟩ := exists_X_zero_pow_mul_of_le_gammaOrdPoly hA₀ hle
    obtain ⟨B, hB_ne, hB_eq, hB_ord⟩ :=
      exists_X_zero_pow_mul_of_le_gammaOrdPoly hB₀ (le_refl k₀)
    have hX_ne : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        ((X (0 : Fin 2)) ^ k₀) ≠ 0 := by
      intro h0
      exact pow_ne_zero k₀ (MvPolynomial.X_ne_zero (0 : Fin 2))
        ((IsFractionRing.to_map_eq_zero_iff).mp h0)
    refine ⟨A, B, evalGammaZero_ne_zero_iff_gammaOrdPoly_eq_zero.mpr ⟨hB_ne, by omega⟩, ?_⟩
    rw [← hdiv, hA_eq, hB_eq, map_mul, map_mul, mul_div_mul_left _ _ hX_ne]

/-- The `γ = 0` residue `K`-algebra homomorphism `res_γ : O_γ →ₐ[K] K(w)`. -/
noncomputable def gammaResidueHom :
    gammaValSubalgebra K →ₐ[K] FractionRing (Polynomial K) := by
  classical
  let f : gammaValSubalgebra K → FractionRing (Polynomial K) := fun z =>
    let A := (exists_clean_rep_of_mem_gammaValSubalgebra z).choose
    let B := (exists_clean_rep_of_mem_gammaValSubalgebra z).choose_spec.choose
    algebraMap (Polynomial K) (FractionRing (Polynomial K)) (evalGammaZero A) /
      algebraMap (Polynomial K) (FractionRing (Polynomial K)) (evalGammaZero B)
  have hf_eq : ∀ (z : gammaValSubalgebra K) (A B : MvPolynomial (Fin 2) K),
      evalGammaZero B ≠ 0 →
      (z : FractionRing (MvPolynomial (Fin 2) K)) = algebraMap _ _ A / algebraMap _ _ B →
      f z = algebraMap (Polynomial K) (FractionRing (Polynomial K)) (evalGammaZero A) /
        algebraMap (Polynomial K) (FractionRing (Polynomial K)) (evalGammaZero B) := by
    intro z A B hB0 hdiv
    let hrep := exists_clean_rep_of_mem_gammaValSubalgebra z
    let A₀ := hrep.choose
    let B₀ := hrep.choose_spec.choose
    obtain ⟨hB₀0, hdiv₀⟩ : evalGammaZero B₀ ≠ 0 ∧
        (z : FractionRing (MvPolynomial (Fin 2) K)) = algebraMap _ _ A₀ / algebraMap _ _ B₀ :=
      hrep.choose_spec.choose_spec
    change algebraMap (Polynomial K) (FractionRing (Polynomial K)) (evalGammaZero A₀) /
        algebraMap (Polynomial K) (FractionRing (Polynomial K)) (evalGammaZero B₀) = _
    have hinjM := IsFractionRing.injective (MvPolynomial (Fin 2) K)
      (FractionRing (MvPolynomial (Fin 2) K))
    have hinjP := IsFractionRing.injective (Polynomial K) (FractionRing (Polynomial K))
    have hB_ne : B ≠ 0 := (evalGammaZero_ne_zero_iff_gammaOrdPoly_eq_zero.mp hB0).1
    have hB₀_ne : B₀ ≠ 0 := (evalGammaZero_ne_zero_iff_gammaOrdPoly_eq_zero.mp hB₀0).1
    have hBF : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) B ≠ 0 :=
      fun h0 => hB_ne (hinjM (by simpa using h0))
    have hB₀F : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) B₀ ≠ 0 :=
      fun h0 => hB₀_ne (hinjM (by simpa using h0))
    have hcross : A₀ * B = A * B₀ := hinjM (by
      rw [map_mul, map_mul]
      exact (div_eq_div_iff hB₀F hBF).mp (hdiv₀.symm.trans hdiv))
    have hev_cross := congrArg (evalGammaZero (K := K)) hcross
    simp only [map_mul] at hev_cross
    have hBeP : algebraMap (Polynomial K) (FractionRing (Polynomial K)) (evalGammaZero B) ≠ 0 :=
      fun h0 => hB0 (hinjP (by simpa using h0))
    have hB₀eP : algebraMap (Polynomial K) (FractionRing (Polynomial K)) (evalGammaZero B₀) ≠ 0 :=
      fun h0 => hB₀0 (hinjP (by simpa using h0))
    rw [div_eq_div_iff hB₀eP hBeP]
    have hmap_cross :=
      congrArg (algebraMap (Polynomial K) (FractionRing (Polynomial K))) hev_cross
    simpa only [map_mul] using hmap_cross
  refine
    { toFun := f
      map_one' := by
        rw [hf_eq 1 1 1 (by rw [map_one]; exact one_ne_zero) (by simp)]
        simp
      map_mul' := by
        intro z₁ z₂
        obtain ⟨A₁, B₁, hB₁, h1⟩ := exists_clean_rep_of_mem_gammaValSubalgebra z₁
        obtain ⟨A₂, B₂, hB₂, h2⟩ := exists_clean_rep_of_mem_gammaValSubalgebra z₂
        have hB12 : evalGammaZero (B₁ * B₂) ≠ 0 := by
          rw [map_mul]; exact mul_ne_zero hB₁ hB₂
        have hmul : ((z₁ * z₂ : gammaValSubalgebra K) :
            FractionRing (MvPolynomial (Fin 2) K)) =
            algebraMap _ _ (A₁ * A₂) / algebraMap _ _ (B₁ * B₂) := by
          change (z₁ : FractionRing (MvPolynomial (Fin 2) K)) *
            (z₂ : FractionRing (MvPolynomial (Fin 2) K)) = _
          rw [h1, h2, map_mul, map_mul, div_mul_div_comm]
        rw [hf_eq (z₁ * z₂) (A₁ * A₂) (B₁ * B₂) hB12 hmul,
          hf_eq z₁ A₁ B₁ hB₁ h1, hf_eq z₂ A₂ B₂ hB₂ h2]
        simp only [map_mul]
        exact (div_mul_div_comm _ _ _ _).symm
      map_zero' := by
        rw [hf_eq 0 0 1 (by rw [map_one]; exact one_ne_zero) (by simp)]
        simp
      map_add' := by
        intro z₁ z₂
        have hinjM := IsFractionRing.injective (MvPolynomial (Fin 2) K)
          (FractionRing (MvPolynomial (Fin 2) K))
        have hinjP := IsFractionRing.injective (Polynomial K) (FractionRing (Polynomial K))
        obtain ⟨A₁, B₁, hB₁, h1⟩ := exists_clean_rep_of_mem_gammaValSubalgebra z₁
        obtain ⟨A₂, B₂, hB₂, h2⟩ := exists_clean_rep_of_mem_gammaValSubalgebra z₂
        have hB₁_ne : B₁ ≠ 0 := (evalGammaZero_ne_zero_iff_gammaOrdPoly_eq_zero.mp hB₁).1
        have hB₂_ne : B₂ ≠ 0 := (evalGammaZero_ne_zero_iff_gammaOrdPoly_eq_zero.mp hB₂).1
        have hB₁F : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) B₁ ≠ 0 :=
          fun h0 => hB₁_ne (hinjM (by simpa using h0))
        have hB₂F : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) B₂ ≠ 0 :=
          fun h0 => hB₂_ne (hinjM (by simpa using h0))
        have hB₁P : algebraMap (Polynomial K) (FractionRing (Polynomial K)) (evalGammaZero B₁) ≠ 0 :=
          fun h0 => hB₁ (hinjP (by simpa using h0))
        have hB₂P : algebraMap (Polynomial K) (FractionRing (Polynomial K)) (evalGammaZero B₂) ≠ 0 :=
          fun h0 => hB₂ (hinjP (by simpa using h0))
        have hB12 : evalGammaZero (B₁ * B₂) ≠ 0 := by
          rw [map_mul]; exact mul_ne_zero hB₁ hB₂
        have hadd : ((z₁ + z₂ : gammaValSubalgebra K) :
            FractionRing (MvPolynomial (Fin 2) K)) =
            algebraMap _ _ (A₁ * B₂ + A₂ * B₁) / algebraMap _ _ (B₁ * B₂) := by
          change (z₁ : FractionRing (MvPolynomial (Fin 2) K)) +
            (z₂ : FractionRing (MvPolynomial (Fin 2) K)) = _
          rw [h1, h2, div_add_div _ _ hB₁F hB₂F, map_add, map_mul, map_mul, map_mul]
          congr 2
          ring
        rw [hf_eq (z₁ + z₂) (A₁ * B₂ + A₂ * B₁) (B₁ * B₂) hB12 hadd,
          hf_eq z₁ A₁ B₁ hB₁ h1, hf_eq z₂ A₂ B₂ hB₂ h2,
          div_add_div _ _ hB₁P hB₂P]
        simp only [map_add, map_mul]
        congr 2
        ring
      commutes' := by
        intro c
        have hc_div : ((algebraMap K (gammaValSubalgebra K) c : gammaValSubalgebra K) :
            FractionRing (MvPolynomial (Fin 2) K)) =
            algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
              (MvPolynomial.C c) /
            algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) 1 := by
          rw [map_one, div_one]
          rfl
        rw [hf_eq (algebraMap K (gammaValSubalgebra K) c) (MvPolynomial.C c) 1
          (by rw [map_one]; exact one_ne_zero) hc_div]
        unfold evalGammaZero
        rw [MvPolynomial.aeval_C, map_one, map_one, div_one]
        rfl }

theorem gammaResidueHom_eq_zero_iff (z : gammaValSubalgebra K) :
    gammaResidueHom z = 0 ↔
      (z : FractionRing (MvPolynomial (Fin 2) K)) = 0 ∨
        1 ≤ gammaValuation (z : FractionRing (MvPolynomial (Fin 2) K)) := by
  classical
  let hrep := exists_clean_rep_of_mem_gammaValSubalgebra z
  let A := hrep.choose
  let B := hrep.choose_spec.choose
  obtain ⟨hB0, hdiv⟩ : evalGammaZero B ≠ 0 ∧
      (z : FractionRing (MvPolynomial (Fin 2) K)) = algebraMap _ _ A / algebraMap _ _ B :=
    hrep.choose_spec.choose_spec
  obtain ⟨hB_ne, hB_ord⟩ := evalGammaZero_ne_zero_iff_gammaOrdPoly_eq_zero.mp hB0
  have hinjP := IsFractionRing.injective (Polynomial K) (FractionRing (Polynomial K))
  have hinjM := IsFractionRing.injective (MvPolynomial (Fin 2) K)
    (FractionRing (MvPolynomial (Fin 2) K))
  have hBeP : algebraMap (Polynomial K) (FractionRing (Polynomial K)) (evalGammaZero B) ≠ 0 :=
    fun h0 => hB0 (hinjP (by simpa using h0))
  have hBF : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) B ≠ 0 :=
    fun h0 => hB_ne (hinjM (by simpa using h0))
  change algebraMap (Polynomial K) (FractionRing (Polynomial K)) (evalGammaZero A) /
      algebraMap (Polynomial K) (FractionRing (Polynomial K)) (evalGammaZero B) = 0 ↔ _
  rw [div_eq_zero_iff, or_iff_left hBeP, IsFractionRing.to_map_eq_zero_iff]
  by_cases hA : A = 0
  · rw [hA] at hdiv ⊢
    simp [hdiv]
  · have hz_ne : (z : FractionRing (MvPolynomial (Fin 2) K)) ≠ 0 := by
      rw [hdiv]
      exact div_ne_zero (fun h0 => hA (hinjM (by simpa using h0))) hBF
    rw [or_iff_right hz_ne, gammaValuation_eq_sub hA hB_ne hdiv, hB_ord]
    constructor
    · intro hA0
      have hnot : ¬ (A ≠ 0 ∧ gammaOrdPoly A = 0) := fun h =>
        (evalGammaZero_ne_zero_iff_gammaOrdPoly_eq_zero.mpr h) hA0
      have hord_ne : gammaOrdPoly A ≠ 0 := fun h0 => hnot ⟨hA, h0⟩
      omega
    · intro h1
      by_contra hA0
      have h0 := (evalGammaZero_ne_zero_iff_gammaOrdPoly_eq_zero.mp hA0).2
      omega

end GammaValuationRingAndResidue

section RationalFunctionFieldRelations

variable {K : Type*} [Field K]

/-- **`K` Is Algebraically Closed Inside `K(w)`**:
any rational function `r ∈ K(w)` annihilated by a nonzero univariate polynomial `R ∈ K[T]` lies
in the base field `K`. -/
theorem exists_eq_algebraMap_of_aeval_eq_zero_ratFunc
    {R : Polynomial K} (hR : R ≠ 0) {r : FractionRing (Polynomial K)}
    (hr : Polynomial.aeval r R = 0) :
    ∃ c : K, algebraMap K (FractionRing (Polynomial K)) c = r := by
  classical
  have hinjP := IsFractionRing.injective (Polynomial K) (FractionRing (Polynomial K))
  have hex_rep : ∃ n : ℕ, ∃ a b : Polynomial K,
      b ≠ 0 ∧ b.natDegree = n ∧
      r = algebraMap (Polynomial K) (FractionRing (Polynomial K)) a /
        algebraMap (Polynomial K) (FractionRing (Polynomial K)) b := by
    obtain ⟨a, b, hb_mem, hdiv⟩ := IsFractionRing.div_surjective (A := Polynomial K) r
    have hb : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb_mem
    exact ⟨b.natDegree, a, b, hb, rfl, hdiv.symm⟩
  let n₀ := Nat.find hex_rep
  obtain ⟨a, b, hb_ne, hb_deg, hr_eq⟩ := Nat.find_spec hex_rep
  have hb_min : ∀ a' b' : Polynomial K, b' ≠ 0 →
      r = algebraMap _ _ a' / algebraMap _ _ b' → n₀ ≤ b'.natDegree := by
    intro a' b' hb' hr'
    exact Nat.find_min' hex_rep ⟨a', b', hb', rfl, hr'⟩
  have haev_comp : ∀ (f g : Polynomial K), Polynomial.aeval g f = f.comp g := by
    intro f g
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ h1 h2 => simp [map_add, Polynomial.add_comp, h1, h2]
    | monomial n c =>
      simp [Polynomial.monomial_comp, Polynomial.aeval_monomial, Polynomial.algebraMap_eq]
  by_cases hn₀ : n₀ = 0
  · have hb_deg0 : b.natDegree = 0 := hb_deg.trans hn₀
    have hbC : b = Polynomial.C (b.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hb_deg0
    have hbc0 : b.coeff 0 ≠ 0 := fun h0 => hb_ne (by rw [hbC, h0, Polynomial.C_0])
    let f : Polynomial K := Polynomial.C (b.coeff 0)⁻¹ * a
    have hrf : r = algebraMap (Polynomial K) (FractionRing (Polynomial K)) f := by
      have hb_inv : algebraMap (Polynomial K) (FractionRing (Polynomial K)) b *
          algebraMap (Polynomial K) (FractionRing (Polynomial K)) (Polynomial.C (b.coeff 0)⁻¹) = 1 := by
        conv_lhs =>
          arg 1
          rw [hbC]
        rw [← map_mul, ← Polynomial.C_mul, mul_inv_cancel₀ hbc0, Polynomial.C_1, map_one]
      have hbF : algebraMap (Polynomial K) (FractionRing (Polynomial K)) b ≠ 0 :=
        fun h0 => hb_ne (hinjP (by simpa using h0))
      rw [hr_eq, div_eq_iff hbF]
      dsimp [f]
      rw [map_mul]
      symm
      calc algebraMap (Polynomial K) (FractionRing (Polynomial K)) (Polynomial.C (b.coeff 0)⁻¹) *
            algebraMap (Polynomial K) (FractionRing (Polynomial K)) a *
            algebraMap (Polynomial K) (FractionRing (Polynomial K)) b
          = algebraMap (Polynomial K) (FractionRing (Polynomial K)) a *
              (algebraMap (Polynomial K) (FractionRing (Polynomial K)) b *
                algebraMap (Polynomial K) (FractionRing (Polynomial K)) (Polynomial.C (b.coeff 0)⁻¹)) := by
            ring
        _ = algebraMap (Polynomial K) (FractionRing (Polynomial K)) a := by rw [hb_inv, mul_one]
    have hRf_map : ∀ Q : Polynomial K,
        Polynomial.aeval (algebraMap (Polynomial K) (FractionRing (Polynomial K)) f) Q =
          algebraMap (Polynomial K) (FractionRing (Polynomial K)) (Polynomial.aeval f Q) := by
      intro Q
      induction Q using Polynomial.induction_on' with
      | add Q₁ Q₂ h1 h2 => simp [map_add, h1, h2]
      | monomial m c =>
        simp only [Polynomial.aeval_monomial, map_mul, map_pow]
        rfl
    rw [hrf, hRf_map R] at hr
    have hRf : R.comp f = 0 := by
      rw [← haev_comp]
      exact hinjP (hr.trans (map_zero _).symm)
    by_cases hf_deg : f.natDegree = 0
    · have hfC := Polynomial.eq_C_of_natDegree_eq_zero hf_deg
      refine ⟨f.coeff 0, ?_⟩
      conv_rhs => rw [hrf, hfC]
      rfl
    · exfalso
      by_cases hR_deg : R.natDegree = 0
      · have hRC := Polynomial.eq_C_of_natDegree_eq_zero hR_deg
        have hc : R.coeff 0 ≠ 0 := fun h0 => hR (by rw [hRC, h0, Polynomial.C_0])
        rw [hRC, Polynomial.C_comp] at hRf
        exact hc (Polynomial.C_injective (by simpa using hRf))
      · have hnd := congrArg Polynomial.natDegree hRf
        rw [Polynomial.natDegree_comp, Polynomial.natDegree_zero] at hnd
        exact mul_ne_zero hR_deg hf_deg hnd
  · exfalso
    have hb_pos : 0 < b.natDegree := by omega
    have hb_nu : ¬ IsUnit b := by
      intro hu
      exact hn₀ (hb_deg.symm.trans (Polynomial.natDegree_eq_zero_of_isUnit hu))
    obtain ⟨q, hq_irr, hq_dvd_b⟩ := WfDvdMonoid.exists_irreducible_factor hb_nu hb_ne
    have hq_ndvd_a : ¬ (q ∣ a) := by
      rintro ⟨a', rfl⟩
      rcases hq_dvd_b with ⟨b', rfl⟩
      have hq_ne : q ≠ 0 := hq_irr.ne_zero
      have hb'_ne : b' ≠ 0 := right_ne_zero_of_mul hb_ne
      have hqF : algebraMap (Polynomial K) (FractionRing (Polynomial K)) q ≠ 0 :=
        fun h0 => hq_ne (hinjP (by simpa using h0))
      have hr' : r = algebraMap _ _ a' / algebraMap _ _ b' := by
        rw [hr_eq, map_mul, map_mul, mul_div_mul_left _ _ hqF]
      have hq_pos : 0 < q.natDegree := by
        by_contra hle
        have h0 := Nat.eq_zero_of_not_pos hle
        have hqC := Polynomial.eq_C_of_natDegree_eq_zero h0
        have hc : q.coeff 0 ≠ 0 := fun h => hq_ne (by rw [hqC, h, Polynomial.C_0])
        exact hq_irr.not_isUnit (hqC ▸ (Ne.isUnit hc).map Polynomial.C)
      have hdeg_mul : (q * b').natDegree = q.natDegree + b'.natDegree :=
        Polynomial.natDegree_mul hq_ne hb'_ne
      have hmin' := hb_min a' b' hb'_ne hr'
      omega
    let m := R.natDegree
    have hm_pos : 0 < m := by
      by_contra hle
      have h0 : R.natDegree = 0 := Nat.eq_zero_of_not_pos hle
      have hRC := Polynomial.eq_C_of_natDegree_eq_zero h0
      have hc : R.coeff 0 ≠ 0 := fun h => hR (by rw [hRC, h, Polynomial.C_0])
      rw [hRC, Polynomial.aeval_C] at hr
      exact hc ((RingHom.injective (algebraMap K (FractionRing (Polynomial K))))
        (hr.trans (map_zero _).symm))
    have hbF : algebraMap (Polynomial K) (FractionRing (Polynomial K)) b ≠ 0 :=
      fun h0 => hb_ne (hinjP (by simpa using h0))
    have hclear : ∑ i ∈ Finset.range (m + 1),
        Polynomial.C (R.coeff i) * a ^ i * b ^ (m - i) = 0 := by
      apply hinjP
      rw [map_zero, map_sum]
      have hmul0 : Polynomial.aeval r R *
          (algebraMap (Polynomial K) (FractionRing (Polynomial K)) b) ^ m = 0 := by
        rw [hr, zero_mul]
      rw [← hmul0, Polynomial.aeval_eq_sum_range, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_le : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [Algebra.smul_def, hr_eq, div_pow, map_mul, map_mul, map_pow, map_pow]
      have hbm : (algebraMap (Polynomial K) (FractionRing (Polynomial K)) b) ^ m =
          (algebraMap (Polynomial K) (FractionRing (Polynomial K)) b) ^ i *
            (algebraMap (Polynomial K) (FractionRing (Polynomial K)) b) ^ (m - i) := by
        rw [← pow_add, Nat.add_sub_of_le hi_le]
      have hbi_ne : (algebraMap (Polynomial K) (FractionRing (Polynomial K)) b) ^ i ≠ 0 :=
        pow_ne_zero i hbF
      have hC_eq : algebraMap (Polynomial K) (FractionRing (Polynomial K))
          (Polynomial.C (R.coeff i)) =
          algebraMap K (FractionRing (Polynomial K)) (R.coeff i) := rfl
      rw [hC_eq, hbm]
      field_simp [hbi_ne]
    rw [Finset.sum_range_succ] at hclear
    have hdvd_init : q ∣ ∑ i ∈ Finset.range m,
        Polynomial.C (R.coeff i) * a ^ i * b ^ (m - i) := by
      apply Finset.dvd_sum
      intro i hi
      have hi_lt : i < m := Finset.mem_range.mp hi
      have hsub_pos : 1 ≤ m - i := by omega
      have hdvd_pow : q ∣ b ^ (m - i) :=
        dvd_trans hq_dvd_b (dvd_pow_self b (by omega))
      exact dvd_mul_of_dvd_right hdvd_pow _
    have hdvd_top : q ∣ Polynomial.C (R.coeff m) * a ^ m := by
      have hneg : Polynomial.C (R.coeff m) * a ^ m =
          -(∑ i ∈ Finset.range m, Polynomial.C (R.coeff i) * a ^ i * b ^ (m - i)) := by
        rw [Nat.sub_self, pow_zero, mul_one] at hclear
        linear_combination hclear
      rw [hneg]
      exact hdvd_init.neg_right
    have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
    rcases hq_prime.dvd_mul.mp hdvd_top with hdvd_C | hdvd_am
    · have hlc_ne : R.coeff m ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hR
      have huC : IsUnit (Polynomial.C (R.coeff m)) := (Ne.isUnit hlc_ne).map Polynomial.C
      exact hq_irr.not_isUnit (isUnit_of_dvd_unit hdvd_C huC)
    · exact hq_ndvd_a (hq_prime.dvd_of_dvd_pow hdvd_am)

/-- **Algebraic Dependence in `K(w)`**:
every pair of rational functions `r₁, r₂ ∈ K(w)` satisfies at least one irreducible bivariate
polynomial `M(r₁, r₂) = 0` over `K`. -/
theorem exists_irreducible_ratFunc_relation (r₁ r₂ : FractionRing (Polynomial K)) :
    ∃ M : MvPolynomial (Fin 2) K,
      Irreducible M ∧ MvPolynomial.aeval ![r₁, r₂] M = 0 := by
  classical
  have hinjP := IsFractionRing.injective (Polynomial K) (FractionRing (Polynomial K))
  obtain ⟨a₁, b₁, hb₁_mem, hr₁⟩ := IsFractionRing.div_surjective (A := Polynomial K) r₁
  obtain ⟨a₂, b₂, hb₂_mem, hr₂⟩ := IsFractionRing.div_surjective (A := Polynomial K) r₂
  have hb₁ : b₁ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb₁_mem
  have hb₂ : b₂ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb₂_mem
  have hb₁F : algebraMap (Polynomial K) (FractionRing (Polynomial K)) b₁ ≠ 0 :=
    fun h0 => hb₁ (hinjP (by simpa using h0))
  have hb₂F : algebraMap (Polynomial K) (FractionRing (Polynomial K)) b₂ ≠ 0 :=
    fun h0 => hb₂ (hinjP (by simpa using h0))
  let p₁ : Polynomial K := a₁ * b₂
  let p₂ : Polynomial K := a₂ * b₁
  let d : Polynomial K := b₁ * b₂
  have hd_ne : d ≠ 0 := mul_ne_zero hb₁ hb₂
  have hdF : algebraMap (Polynomial K) (FractionRing (Polynomial K)) d ≠ 0 :=
    fun h0 => hd_ne (hinjP (by simpa using h0))
  have hr₁_d : r₁ = algebraMap _ _ p₁ / algebraMap _ _ d := by
    dsimp [p₁, d]
    rw [← hr₁, map_mul, map_mul, mul_div_mul_right _ _ hb₂F]
  have hr₂_d : r₂ = algebraMap _ _ p₂ / algebraMap _ _ d := by
    dsimp [p₂, d]
    rw [← hr₂, map_mul, map_mul]
    rw [show algebraMap (Polynomial K) (FractionRing (Polynomial K)) b₁ *
        algebraMap (Polynomial K) (FractionRing (Polynomial K)) b₂ =
        algebraMap (Polynomial K) (FractionRing (Polynomial K)) b₂ *
        algebraMap (Polynomial K) (FractionRing (Polynomial K)) b₁ by ring]
    rw [mul_div_mul_right _ _ hb₁F]
  have hex_rel : ∃ H₀ : MvPolynomial (Fin 2) K,
      H₀ ≠ 0 ∧ MvPolynomial.aeval ![r₁, r₂] H₀ = 0 := by
    let D : ℕ := max (max p₁.natDegree p₂.natDegree) d.natDegree + 1
    let N : ℕ := 2 * D + 2
    let B : ℕ := 2 * N * D + 1
    have hcard_gt : B < Fintype.card (Fin (N + 1) × Fin (N + 1)) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      dsimp only [B, N]
      nlinarith
    let trunc : Polynomial K →ₗ[K] (Fin B → K) :=
      { toFun := fun f k => f.coeff k.1
        map_add' := fun f g => by ext k; simp
        map_smul' := fun c f => by ext k; simp }
    let gPoly : Fin (N + 1) × Fin (N + 1) → Polynomial K :=
      fun ij => p₁ ^ ij.1.1 * p₂ ^ ij.2.1 * d ^ (2 * N - ij.1.1 - ij.2.1)
    let vecs : Fin (N + 1) × Fin (N + 1) → (Fin B → K) :=
      fun ij => trunc (gPoly ij)
    have hdep : ¬ LinearIndependent K vecs := by
      intro hli
      have hle := hli.fintype_card_le_finrank
      rw [Module.finrank_pi, Fintype.card_fin] at hle
      omega
    rw [Fintype.not_linearIndependent_iff] at hdep
    rcases hdep with ⟨c, hc_sum, ij₀, hij₀⟩
    let H₀ : MvPolynomial (Fin 2) K :=
      ∑ ij : Fin (N + 1) × Fin (N + 1), monomXY ij.1.1 ij.2.1 (c ij)
    have hH₀_ne : H₀ ≠ 0 := by
      intro h0
      have hcoeff := congrArg (fun G : MvPolynomial (Fin 2) K => coeffXY G ij₀.1.1 ij₀.2.1) h0
      dsimp [H₀, coeffXY, monomXY] at hcoeff
      rw [MvPolynomial.coeff_sum] at hcoeff
      have hsum_eq : (∑ ij : Fin (N + 1) × Fin (N + 1),
          (MvPolynomial.monomial (xyExp ij.1.1 ij.2.1) (c ij)).coeff
            (xyExp ij₀.1.1 ij₀.2.1)) = c ij₀ := by
        rw [Finset.sum_eq_single ij₀]
        · simp [MvPolynomial.coeff_monomial]
        · intro ij _ hij_ne
          rw [MvPolynomial.coeff_monomial]
          split_ifs with hxy
          · rcases xyExp_inj hxy with ⟨h1, h2⟩
            exact False.elim (hij_ne (Prod.ext (Fin.ext h1) (Fin.ext h2)))
          · rfl
        · intro hmem; exact False.elim (hmem (Finset.mem_univ ij₀))
      rw [hsum_eq] at hcoeff
      exact hij₀ hcoeff
    have hpoly_sum_zero :
        ∑ ij : Fin (N + 1) × Fin (N + 1), Polynomial.C (c ij) * gPoly ij = 0 := by
      have hdeg_le : ∀ ij : Fin (N + 1) × Fin (N + 1),
          (Polynomial.C (c ij) * gPoly ij).natDegree < B := by
        intro ij
        have h1 : (Polynomial.C (c ij) * gPoly ij).natDegree ≤
            (Polynomial.C (c ij)).natDegree + (gPoly ij).natDegree :=
          Polynomial.natDegree_mul_le
        rw [Polynomial.natDegree_C, zero_add] at h1
        have h2 : (gPoly ij).natDegree ≤
            (p₁ ^ ij.1.1 * p₂ ^ ij.2.1).natDegree +
              (d ^ (2 * N - ij.1.1 - ij.2.1)).natDegree := Polynomial.natDegree_mul_le
        have h3 : (p₁ ^ ij.1.1 * p₂ ^ ij.2.1).natDegree ≤
            (p₁ ^ ij.1.1).natDegree + (p₂ ^ ij.2.1).natDegree := Polynomial.natDegree_mul_le
        have h4 : (p₁ ^ ij.1.1).natDegree ≤ ij.1.1 * p₁.natDegree := Polynomial.natDegree_pow_le
        have h5 : (p₂ ^ ij.2.1).natDegree ≤ ij.2.1 * p₂.natDegree := Polynomial.natDegree_pow_le
        have h6 : (d ^ (2 * N - ij.1.1 - ij.2.1)).natDegree ≤
            (2 * N - ij.1.1 - ij.2.1) * d.natDegree := Polynomial.natDegree_pow_le
        have hp₁D : p₁.natDegree ≤ D :=
          le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (Nat.le_succ _)
        have hp₂D : p₂.natDegree ≤ D :=
          le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (Nat.le_succ _)
        have hdD : d.natDegree ≤ D :=
          le_trans (le_max_right _ _) (Nat.le_succ _)
        have hij1 : ij.1.1 ≤ N := Nat.le_of_lt_succ ij.1.2
        have hij2 : ij.2.1 ≤ N := Nat.le_of_lt_succ ij.2.2
        have hm1 : ij.1.1 * p₁.natDegree ≤ ij.1.1 * D := Nat.mul_le_mul_left _ hp₁D
        have hm2 : ij.2.1 * p₂.natDegree ≤ ij.2.1 * D := Nat.mul_le_mul_left _ hp₂D
        have hm3 : (2 * N - ij.1.1 - ij.2.1) * d.natDegree ≤
            (2 * N - ij.1.1 - ij.2.1) * D := Nat.mul_le_mul_left _ hdD
        have hsum_coeff : ij.1.1 * D + ij.2.1 * D + (2 * N - ij.1.1 - ij.2.1) * D =
            2 * N * D := by
          have hsub : ij.1.1 + ij.2.1 + (2 * N - ij.1.1 - ij.2.1) = 2 * N := by omega
          calc ij.1.1 * D + ij.2.1 * D + (2 * N - ij.1.1 - ij.2.1) * D
              = (ij.1.1 + ij.2.1 + (2 * N - ij.1.1 - ij.2.1)) * D := by ring
            _ = 2 * N * D := by rw [hsub]
        dsimp only [B]
        omega
      ext m
      rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff]
      by_cases hm : m < B
      · have htr := congrArg (fun f : Fin B → K => f ⟨m, hm⟩) hc_sum
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at htr
        simpa [trunc, vecs, Polynomial.coeff_C_mul] using htr
      · apply Finset.sum_eq_zero
        intro ij _
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hdeg_le ij) (by omega))
    refine ⟨H₀, hH₀_ne, ?_⟩
    have hd_pow_ne :
        (algebraMap (Polynomial K) (FractionRing (Polynomial K)) d) ^ (2 * N) ≠ 0 :=
      pow_ne_zero (2 * N) hdF
    apply mul_right_cancel₀ hd_pow_ne
    rw [zero_mul]
    have hlhs : MvPolynomial.aeval ![r₁, r₂] H₀ *
        (algebraMap (Polynomial K) (FractionRing (Polynomial K)) d) ^ (2 * N) =
        algebraMap (Polynomial K) (FractionRing (Polynomial K))
          (∑ ij : Fin (N + 1) × Fin (N + 1), Polynomial.C (c ij) * gPoly ij) := by
      dsimp only [H₀, monomXY]
      rw [map_sum, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ij _ => ?_
      have hij1 : ij.1.1 ≤ N := Nat.le_of_lt_succ ij.1.2
      have hij2 : ij.2.1 ≤ N := Nat.le_of_lt_succ ij.2.2
      have hexp0 : (xyExp ij.1.1 ij.2.1) 0 = ij.1.1 := by simp [xyExp]
      have hexp1 : (xyExp ij.1.1 ij.2.1) 1 = ij.2.1 := by simp [xyExp]
      rw [MvPolynomial.aeval_monomial,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hexp0, hexp1]
      have hrhs :
          algebraMap (Polynomial K) (FractionRing (Polynomial K)) (Polynomial.C (c ij) * gPoly ij) =
          algebraMap K (FractionRing (Polynomial K)) (c ij) *
            ((algebraMap (Polynomial K) (FractionRing (Polynomial K)) p₁) ^ ij.1.1 *
              (algebraMap (Polynomial K) (FractionRing (Polynomial K)) p₂) ^ ij.2.1 *
              (algebraMap (Polynomial K) (FractionRing (Polynomial K)) d) ^
                (2 * N - ij.1.1 - ij.2.1)) := by
        dsimp only [gPoly]
        rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow]
        rfl
      rw [hr₁_d, hr₂_d, div_pow, div_pow, hrhs]
      have hd_split :
          (algebraMap (Polynomial K) (FractionRing (Polynomial K)) d) ^ (2 * N) =
          (algebraMap (Polynomial K) (FractionRing (Polynomial K)) d) ^ ij.1.1 *
            (algebraMap (Polynomial K) (FractionRing (Polynomial K)) d) ^ ij.2.1 *
            (algebraMap (Polynomial K) (FractionRing (Polynomial K)) d) ^
              (2 * N - ij.1.1 - ij.2.1) := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
      have hd1_ne :
          (algebraMap (Polynomial K) (FractionRing (Polynomial K)) d) ^ ij.1.1 ≠ 0 :=
        pow_ne_zero ij.1.1 hdF
      have hd2_ne :
          (algebraMap (Polynomial K) (FractionRing (Polynomial K)) d) ^ ij.2.1 ≠ 0 :=
        pow_ne_zero ij.2.1 hdF
      rw [hd_split]
      field_simp [hd1_ne, hd2_ne]
    rw [hlhs, hpoly_sum_zero, map_zero]
  have hex_deg : ∃ deg : ℕ, ∃ M : MvPolynomial (Fin 2) K,
      M ≠ 0 ∧ MvPolynomial.aeval ![r₁, r₂] M = 0 ∧ M.totalDegree = deg := by
    rcases hex_rel with ⟨H₀, h0, hev⟩
    exact ⟨H₀.totalDegree, H₀, h0, hev, rfl⟩
  obtain ⟨M, hM_ne, hM_ev, hM_deg⟩ := Nat.find_spec hex_deg
  have hM_min : ∀ Q : MvPolynomial (Fin 2) K,
      Q ≠ 0 → MvPolynomial.aeval ![r₁, r₂] Q = 0 → M.totalDegree ≤ Q.totalDegree := by
    intro Q hQ hQ_ev
    rw [hM_deg]
    exact Nat.find_min' hex_deg ⟨Q, hQ, hQ_ev, rfl⟩
  have hM_nu : ¬ IsUnit M := by
    intro hu
    rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced] at hu
    rcases hu with ⟨c, hc_u, hMc⟩
    rw [hMc, MvPolynomial.aeval_C] at hM_ev
    exact hc_u.ne_zero
      ((RingHom.injective (algebraMap K (FractionRing (Polynomial K))))
        (hM_ev.trans (map_zero _).symm))
  refine ⟨M, ⟨hM_nu, ?_⟩, hM_ev⟩
  intro A B hAB
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨hAu, hBu⟩
  have hA_ne : A ≠ 0 := by rintro rfl; simp at hAB; exact hM_ne hAB
  have hB_ne : B ≠ 0 := by rintro rfl; simp at hAB; exact hM_ne hAB
  have hAtd : 0 < A.totalDegree := by
    by_contra hle
    have h0 := Nat.eq_zero_of_not_pos hle
    have hAC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
    have hc0 : A.coeff 0 ≠ 0 := fun hc => hA_ne (by rw [hAC, hc, map_zero])
    exact hAu (hAC ▸ (Ne.isUnit hc0).map MvPolynomial.C)
  have hBtd : 0 < B.totalDegree := by
    by_contra hle
    have h0 := Nat.eq_zero_of_not_pos hle
    have hBC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
    have hc0 : B.coeff 0 ≠ 0 := fun hc => hB_ne (by rw [hBC, hc, map_zero])
    exact hBu (hBC ▸ (Ne.isUnit hc0).map MvPolynomial.C)
  have htd_mul : M.totalDegree = A.totalDegree + B.totalDegree := by
    rw [hAB, MvPolynomial.totalDegree_mul_of_isDomain hA_ne hB_ne]
  have hev_mul : MvPolynomial.aeval ![r₁, r₂] A * MvPolynomial.aeval ![r₁, r₂] B = 0 := by
    rw [← map_mul, ← hAB, hM_ev]
  rcases mul_eq_zero.mp hev_mul with hA_ev | hB_ev
  · have := hM_min A hA_ne hA_ev; omega
  · have := hM_min B hB_ne hB_ev; omega

end RationalFunctionFieldRelations

section UnifiedFiniteCenterAndAutomorphismExclusion

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- Exact first-order Taylor expansion modulo `(X 0 - C x₀, X 1 - C y₀)^2` in `K[x, y]`. -/
theorem mem_maximal_ideal_sq_taylor (x₀ y₀ : K) (F : MvPolynomial (Fin 2) K) :
    let ev₀ := MvPolynomial.aeval ![x₀, y₀]
    let δx : MvPolynomial (Fin 2) K := X 0 - MvPolynomial.C x₀
    let δy : MvPolynomial (Fin 2) K := X 1 - MvPolynomial.C y₀
    let I : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {δx, δy}
    F - MvPolynomial.C (ev₀ F) -
      MvPolynomial.C (ev₀ (pderiv 0 F)) * δx -
      MvPolynomial.C (ev₀ (pderiv 1 F)) * δy ∈ I ^ 2 := by
  intro ev₀ δx δy I
  have hδx : δx ∈ I := Ideal.subset_span (by simp)
  have hδy : δy ∈ I := Ideal.subset_span (by simp)
  have hxx : δx * δx ∈ I ^ 2 := by rw [sq]; exact Ideal.mul_mem_mul hδx hδx
  have hyx : δy * δx ∈ I ^ 2 := by rw [sq]; exact Ideal.mul_mem_mul hδy hδx
  have hxy : δx * δy ∈ I ^ 2 := by rw [sq]; exact Ideal.mul_mem_mul hδx hδy
  have hyy : δy * δy ∈ I ^ 2 := by rw [sq]; exact Ideal.mul_mem_mul hδy hδy
  induction F using MvPolynomial.induction_on with
  | C a =>
    have hevC : ev₀ (MvPolynomial.C a) = a := by
      dsimp [ev₀]
      simp
    simp [hevC]
  | add P Q hP hQ =>
    have hsplit :
        P + Q - MvPolynomial.C (ev₀ (P + Q)) -
          MvPolynomial.C (ev₀ (pderiv 0 (P + Q))) * δx -
          MvPolynomial.C (ev₀ (pderiv 1 (P + Q))) * δy =
        (P - MvPolynomial.C (ev₀ P) - MvPolynomial.C (ev₀ (pderiv 0 P)) * δx -
          MvPolynomial.C (ev₀ (pderiv 1 P)) * δy) +
        (Q - MvPolynomial.C (ev₀ Q) - MvPolynomial.C (ev₀ (pderiv 0 Q)) * δx -
          MvPolynomial.C (ev₀ (pderiv 1 Q)) * δy) := by
      simp only [map_add]
      ring
    rw [hsplit]
    exact Ideal.add_mem _ hP hQ
  | mul_X P j ih =>
    fin_cases j
    · have hevX0 : ev₀ (X (0 : Fin 2)) = x₀ := by dsimp [ev₀]; simp
      simp only [Fin.zero_eta, Derivation.leibniz, pderiv_X_self,
        show pderiv (1 : Fin 2) (X (0 : Fin 2) : MvPolynomial (Fin 2) K) = 0 by
          rw [pderiv_X]; simp,
        smul_eq_mul, mul_one, mul_zero, zero_add, map_add, map_mul, hevX0]
      let RP := P - MvPolynomial.C (ev₀ P) - MvPolynomial.C (ev₀ (pderiv 0 P)) * δx -
        MvPolynomial.C (ev₀ (pderiv 1 P)) * δy
      have hid :
          P * X 0 - MvPolynomial.C (ev₀ P) * MvPolynomial.C x₀ -
            (MvPolynomial.C (ev₀ P) + MvPolynomial.C x₀ * MvPolynomial.C (ev₀ (pderiv 0 P))) * δx -
            MvPolynomial.C x₀ * MvPolynomial.C (ev₀ (pderiv 1 P)) * δy =
          RP * X 0 + MvPolynomial.C (ev₀ (pderiv 0 P)) * (δx * δx) +
            MvPolynomial.C (ev₀ (pderiv 1 P)) * (δy * δx) := by
        dsimp [RP, δx]
        ring
      rw [hid]
      exact Ideal.add_mem _
        (Ideal.add_mem _ (Ideal.mul_mem_right _ _ ih) (Ideal.mul_mem_left _ _ hxx))
        (Ideal.mul_mem_left _ _ hyx)
    · have hevX1 : ev₀ (X (1 : Fin 2)) = y₀ := by dsimp [ev₀]; simp
      simp only [Fin.mk_one, Derivation.leibniz, pderiv_X_self,
        show pderiv (0 : Fin 2) (X (1 : Fin 2) : MvPolynomial (Fin 2) K) = 0 by
          rw [pderiv_X]; simp,
        smul_eq_mul, mul_one, mul_zero, zero_add, map_add, map_mul, hevX1]
      let RP := P - MvPolynomial.C (ev₀ P) - MvPolynomial.C (ev₀ (pderiv 0 P)) * δx -
        MvPolynomial.C (ev₀ (pderiv 1 P)) * δy
      have hid :
          P * X 1 - MvPolynomial.C (ev₀ P) * MvPolynomial.C y₀ -
            MvPolynomial.C y₀ * MvPolynomial.C (ev₀ (pderiv 0 P)) * δx -
            (MvPolynomial.C (ev₀ P) + MvPolynomial.C y₀ * MvPolynomial.C (ev₀ (pderiv 1 P))) * δy =
          RP * X 1 + MvPolynomial.C (ev₀ (pderiv 0 P)) * (δx * δy) +
            MvPolynomial.C (ev₀ (pderiv 1 P)) * (δy * δy) := by
        dsimp [RP, δy]
        ring
      rw [hid]
      exact Ideal.add_mem _
        (Ideal.add_mem _ (Ideal.mul_mem_right _ _ ih) (Ideal.mul_mem_left _ _ hxy))
        (Ideal.mul_mem_left _ _ hyy)

omit [CharZero K] in
/-- Inductive formal Taylor approximation of any polynomial `G ∈ K[x, y]` by elements of
`K[F₁, F₂]` modulo `(x - x₀, y - y₀)^m` around any `K`-rational point `(x₀, y₀)` for a planar
Keller pair `(F₁, F₂)`. -/
theorem exists_adjoin_sub_mem_maximal_ideal_pow
    {F₁ F₂ : MvPolynomial (Fin 2) K} (hK : IsPlanarKellerPair F₁ F₂)
    (x₀ y₀ : K) (m : ℕ) (G : MvPolynomial (Fin 2) K) :
    ∃ P ∈ Algebra.adjoin K ({F₁, F₂} : Set (MvPolynomial (Fin 2) K)),
      G - P ∈ (Ideal.span ({X 0 - MvPolynomial.C x₀, X 1 - MvPolynomial.C y₀} :
        Set (MvPolynomial (Fin 2) K))) ^ m := by
  let ev₀ : MvPolynomial (Fin 2) K →ₐ[K] K := MvPolynomial.aeval ![x₀, y₀]
  let δx : MvPolynomial (Fin 2) K := X 0 - MvPolynomial.C x₀
  let δy : MvPolynomial (Fin 2) K := X 1 - MvPolynomial.C y₀
  let I : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {δx, δy}
  let Asub : Subalgebra K (MvPolynomial (Fin 2) K) := Algebra.adjoin K {F₁, F₂}
  have hδx : δx ∈ I := Ideal.subset_span (by simp)
  have hδy : δy ∈ I := Ideal.subset_span (by simp)
  have hsub_ev : ∀ Q : MvPolynomial (Fin 2) K, Q - MvPolynomial.C (ev₀ Q) ∈ I := by
    intro Q
    have hT := mem_maximal_ideal_sq_taylor x₀ y₀ Q
    change Q - MvPolynomial.C (ev₀ Q) -
      MvPolynomial.C (ev₀ (pderiv 0 Q)) * δx -
      MvPolynomial.C (ev₀ (pderiv 1 Q)) * δy ∈ I ^ 2 at hT
    have hI2_le : I ^ 2 ≤ I := by
      rw [sq]
      exact Ideal.mul_le_right
    have hT1 : Q - MvPolynomial.C (ev₀ Q) -
        MvPolynomial.C (ev₀ (pderiv 0 Q)) * δx -
        MvPolynomial.C (ev₀ (pderiv 1 Q)) * δy ∈ I := hI2_le hT
    have hsum : Q - MvPolynomial.C (ev₀ Q) =
        (Q - MvPolynomial.C (ev₀ Q) -
          MvPolynomial.C (ev₀ (pderiv 0 Q)) * δx -
          MvPolynomial.C (ev₀ (pderiv 1 Q)) * δy) +
        MvPolynomial.C (ev₀ (pderiv 0 Q)) * δx +
        MvPolynomial.C (ev₀ (pderiv 1 Q)) * δy := by ring
    rw [hsum]
    exact Ideal.add_mem _
      (Ideal.add_mem _ hT1 (Ideal.mul_mem_left _ _ hδx))
      (Ideal.mul_mem_left _ _ hδy)
  rcases hK with ⟨κu, hjb⟩
  let κ : K := κu
  have hκ_ne : κ ≠ 0 := κu.ne_zero
  let a10 := ev₀ (pderiv 0 F₁)
  let a11 := ev₀ (pderiv 1 F₁)
  let a20 := ev₀ (pderiv 0 F₂)
  let a21 := ev₀ (pderiv 1 F₂)
  have hdet : a10 * a21 - a11 * a20 = κ := by
    have hev_jb := congrArg ev₀ hjb
    unfold jacobianBracket at hev_jb
    simpa [ev₀, a10, a11, a20, a21] using hev_jb
  let Δ₁ : MvPolynomial (Fin 2) K := F₁ - MvPolynomial.C (ev₀ F₁)
  let Δ₂ : MvPolynomial (Fin 2) K := F₂ - MvPolynomial.C (ev₀ F₂)
  have hF₁_mem : F₁ ∈ Asub := Algebra.subset_adjoin (by simp)
  have hF₂_mem : F₂ ∈ Asub := Algebra.subset_adjoin (by simp)
  have hC_mem : ∀ c : K, MvPolynomial.C c ∈ Asub := fun c => by
    rw [← MvPolynomial.algebraMap_eq]
    exact Asub.algebraMap_mem c
  have hΔ₁_mem : Δ₁ ∈ Asub := sub_mem hF₁_mem (hC_mem _)
  have hΔ₂_mem : Δ₂ ∈ Asub := sub_mem hF₂_mem (hC_mem _)
  let Ux : MvPolynomial (Fin 2) K :=
    MvPolynomial.C (κ⁻¹ * a21) * Δ₁ - MvPolynomial.C (κ⁻¹ * a11) * Δ₂
  let Uy : MvPolynomial (Fin 2) K :=
    -MvPolynomial.C (κ⁻¹ * a20) * Δ₁ + MvPolynomial.C (κ⁻¹ * a10) * Δ₂
  have hUx_A : Ux ∈ Asub :=
    sub_mem (mul_mem (hC_mem _) hΔ₁_mem) (mul_mem (hC_mem _) hΔ₂_mem)
  have hUy_A : Uy ∈ Asub :=
    add_mem (mul_mem (neg_mem (hC_mem _)) hΔ₁_mem) (mul_mem (hC_mem _) hΔ₂_mem)
  have hUx_I : Ux ∈ I :=
    Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (hsub_ev F₁)) (Ideal.mul_mem_left _ _ (hsub_ev F₂))
  have hUy_I : Uy ∈ I :=
    Ideal.add_mem _ (Ideal.mul_mem_left _ _ (hsub_ev F₁))
      (Ideal.mul_mem_left _ _ (hsub_ev F₂))
  let R₁ := Δ₁ - MvPolynomial.C a10 * δx - MvPolynomial.C a11 * δy
  let R₂ := Δ₂ - MvPolynomial.C a20 * δx - MvPolynomial.C a21 * δy
  have hR₁ : R₁ ∈ I ^ 2 := mem_maximal_ideal_sq_taylor x₀ y₀ F₁
  have hR₂ : R₂ ∈ I ^ 2 := mem_maximal_ideal_sq_taylor x₀ y₀ F₂
  have hCdet1 : (MvPolynomial.C (κ⁻¹ * a21) : MvPolynomial (Fin 2) K) * MvPolynomial.C a10 -
      MvPolynomial.C (κ⁻¹ * a11) * MvPolynomial.C a20 = 1 := by
    rw [← map_mul, ← map_mul, ← map_sub,
      ← map_one (MvPolynomial.C : K →+* MvPolynomial (Fin 2) K)]
    congr 1
    calc κ⁻¹ * a21 * a10 - κ⁻¹ * a11 * a20
        = κ⁻¹ * (a10 * a21 - a11 * a20) := by ring
      _ = 1 := by rw [hdet, inv_mul_cancel₀ hκ_ne]
  have hCdet2 : -(MvPolynomial.C (κ⁻¹ * a20) : MvPolynomial (Fin 2) K) * MvPolynomial.C a11 +
      MvPolynomial.C (κ⁻¹ * a10) * MvPolynomial.C a21 = 1 := by
    rw [neg_mul, ← map_mul, ← map_mul, ← map_neg, ← map_add,
      ← map_one (MvPolynomial.C : K →+* MvPolynomial (Fin 2) K)]
    congr 1
    calc -(κ⁻¹ * a20 * a11) + κ⁻¹ * a10 * a21
        = κ⁻¹ * (a10 * a21 - a11 * a20) := by ring
      _ = 1 := by rw [hdet, inv_mul_cancel₀ hκ_ne]
  have hδx_Ux : δx - Ux ∈ I ^ 2 := by
    have hid : δx - Ux =
        (1 - (MvPolynomial.C (κ⁻¹ * a21) * MvPolynomial.C a10 -
          MvPolynomial.C (κ⁻¹ * a11) * MvPolynomial.C a20)) * δx -
        (MvPolynomial.C (κ⁻¹ * a21) * R₁ - MvPolynomial.C (κ⁻¹ * a11) * R₂) -
        (MvPolynomial.C (κ⁻¹ * a21 * a11) - MvPolynomial.C (κ⁻¹ * a11 * a21)) * δy := by
      dsimp [Ux, R₁, R₂]
      simp only [map_mul]
      ring
    have hzero_y : (MvPolynomial.C (κ⁻¹ * a21 * a11) : MvPolynomial (Fin 2) K) - MvPolynomial.C (κ⁻¹ * a11 * a21) = 0 := by
      rw [← map_sub]
      have h0 : κ⁻¹ * a21 * a11 - κ⁻¹ * a11 * a21 = 0 := by ring
      rw [h0, map_zero]
    rw [hid, hCdet1, sub_self, zero_mul, hzero_y, zero_mul, sub_zero, zero_sub]
    exact neg_mem
      (sub_mem (Ideal.mul_mem_left _ _ hR₁) (Ideal.mul_mem_left _ _ hR₂))
  have hδy_Uy : δy - Uy ∈ I ^ 2 := by
    have hid : δy - Uy =
        (1 - (-MvPolynomial.C (κ⁻¹ * a20) * MvPolynomial.C a11 +
          MvPolynomial.C (κ⁻¹ * a10) * MvPolynomial.C a21)) * δy -
        (-MvPolynomial.C (κ⁻¹ * a20) * R₁ + MvPolynomial.C (κ⁻¹ * a10) * R₂) -
        (-MvPolynomial.C (κ⁻¹ * a20 * a10) + MvPolynomial.C (κ⁻¹ * a10 * a20)) * δx := by
      dsimp [Uy, R₁, R₂]
      simp only [map_mul]
      ring
    have hzero_x : -(MvPolynomial.C (κ⁻¹ * a20 * a10) : MvPolynomial (Fin 2) K) + MvPolynomial.C (κ⁻¹ * a10 * a20) = 0 := by
      rw [← map_neg, ← map_add]
      have h0 : -(κ⁻¹ * a20 * a10) + κ⁻¹ * a10 * a20 = 0 := by ring
      rw [h0, map_zero]
    rw [hid, hCdet2, sub_self, zero_mul, hzero_x, zero_mul, sub_zero, zero_sub]
    exact neg_mem
      (add_mem (Ideal.mul_mem_left _ _ hR₁) (Ideal.mul_mem_left _ _ hR₂))
  have hstep : ∀ (k : ℕ) {E : MvPolynomial (Fin 2) K}, E ∈ I ^ k →
      ∃ Q ∈ Asub, Q ∈ I ^ k ∧ E - Q ∈ I ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro E _
      refine ⟨MvPolynomial.C (ev₀ E), hC_mem _, by simp, ?_⟩
      simpa using hsub_ev E
    | succ k ih =>
      intro E hE
      rw [pow_succ'] at hE
      refine Submodule.mul_induction_on hE ?_ ?_
      · intro m hm n hn
        rcases Ideal.mem_span_pair.mp hm with ⟨r₁, r₂, rfl⟩
        have hE₁ : r₁ * n ∈ I ^ k := Ideal.mul_mem_left _ _ hn
        have hE₂ : r₂ * n ∈ I ^ k := Ideal.mul_mem_left _ _ hn
        obtain ⟨Q₁, hQ₁A, hQ₁I, hQ₁rem⟩ := ih hE₁
        obtain ⟨Q₂, hQ₂A, hQ₂I, hQ₂rem⟩ := ih hE₂
        refine ⟨Ux * Q₁ + Uy * Q₂,
          add_mem (mul_mem hUx_A hQ₁A) (mul_mem hUy_A hQ₂A), ?_, ?_⟩
        · rw [pow_succ']
          exact Ideal.add_mem _
            (Ideal.mul_mem_mul hUx_I hQ₁I)
            (Ideal.mul_mem_mul hUy_I hQ₂I)
        · have hid : (r₁ * δx + r₂ * δy) * n - (Ux * Q₁ + Uy * Q₂) =
              δx * (r₁ * n - Q₁) + (δx - Ux) * Q₁ +
              (δy * (r₂ * n - Q₂) + (δy - Uy) * Q₂) := by ring
          have hpow1 : I * I ^ (k + 1) = I ^ (k + 1 + 1) := (pow_succ' I (k + 1)).symm
          have hpow2 : I ^ 2 * I ^ k = I ^ (k + 1 + 1) := by
            rw [← pow_add]
            congr 1
            omega
          have ht1 : δx * (r₁ * n - Q₁) ∈ I ^ (k + 1 + 1) := by
            rw [← hpow1]; exact Ideal.mul_mem_mul hδx hQ₁rem
          have ht2 : (δx - Ux) * Q₁ ∈ I ^ (k + 1 + 1) := by
            rw [← hpow2]; exact Ideal.mul_mem_mul hδx_Ux hQ₁I
          have ht3 : δy * (r₂ * n - Q₂) ∈ I ^ (k + 1 + 1) := by
            rw [← hpow1]; exact Ideal.mul_mem_mul hδy hQ₂rem
          have ht4 : (δy - Uy) * Q₂ ∈ I ^ (k + 1 + 1) := by
            rw [← hpow2]; exact Ideal.mul_mem_mul hδy_Uy hQ₂I
          rw [hid]
          exact Ideal.add_mem _ (Ideal.add_mem _ ht1 ht2) (Ideal.add_mem _ ht3 ht4)
      · intro x y hx hy
        rcases hx with ⟨Qx, hQxA, hQxI, hQxrem⟩
        rcases hy with ⟨Qy, hQyA, hQyI, hQyrem⟩
        refine ⟨Qx + Qy, add_mem hQxA hQyA, Ideal.add_mem _ hQxI hQyI, ?_⟩
        rw [show (x + y) - (Qx + Qy) = (x - Qx) + (y - Qy) by ring]
        exact Ideal.add_mem _ hQxrem hQyrem
  induction m with
  | zero =>
    exact ⟨0, zero_mem Asub, by simp⟩
  | succ k ih =>
    obtain ⟨Pk, hPkA, hPk_rem⟩ := ih
    obtain ⟨Q, hQA, _, hQ_rem⟩ := hstep k hPk_rem
    refine ⟨Pk + Q, add_mem hPkA hQA, ?_⟩
    rw [show G - (Pk + Q) = (G - Pk) - Q by ring]
    exact hQ_rem

/-- **Unified Finite-Center Arbitrary-Depth Pre-Cremona × Arbitrary-Depth Post-Cremona Exclusion**:
over **any** characteristic-zero field `K`, for **any** non-collinear polynomial curve `(p, q)`
(of any degree, including `deg p = 1`), **any** nonzero tangent-parallel velocity `(u, v)`,
**any** arbitrary-depth birational transformation `φ ∈ Cr₂(K)` whose `γ`-adic center on `𝔸²_K`
is finite (`0 ≤ ν(x)` and `0 ≤ ν(y)`), and **any** arbitrary-depth rational or Cremona
post-composition `Ψ` (`kellerSubfield F₁ F₂ ≤ φ(tangentSweepSubfield p q u v)`),
`(F₁, F₂)` is **never** a planar Keller pair. -/
theorem not_isPlanarKellerPair_of_finiteCenter_cremona
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    (hx_nonneg : 0 ≤ transportedValuation φ
      (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))
    (hy_nonneg : 0 ≤ transportedValuation φ
      (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)))
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hle : kellerSubfield F₁ F₂ ≤ (tangentSweepSubfield p q u v).map φ.toRingHom) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  classical
  intro hK
  have hinjM := IsFractionRing.injective (MvPolynomial (Fin 2) K)
    (FractionRing (MvPolynomial (Fin 2) K))
  let xO : gammaValSubalgebra K :=
    ⟨φ.symm (algebraMap _ _ (X 0)), Or.inr hx_nonneg⟩
  let yO : gammaValSubalgebra K :=
    ⟨φ.symm (algebraMap _ _ (X 1)), Or.inr hy_nonneg⟩
  let liftO : MvPolynomial (Fin 2) K →ₐ[K] gammaValSubalgebra K :=
    MvPolynomial.aeval ![xO, yO]
  have hliftO_val : ∀ G : MvPolynomial (Fin 2) K,
      ((liftO G : gammaValSubalgebra K) : FractionRing (MvPolynomial (Fin 2) K)) =
        φ.symm (algebraMap _ _ G) := by
    let lhsHom : MvPolynomial (Fin 2) K →ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
      (gammaValSubalgebra K).val.comp liftO
    let rhsHom : MvPolynomial (Fin 2) K →ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
      φ.symm.toAlgHom.comp
        (IsScalarTower.toAlgHom K (MvPolynomial (Fin 2) K)
          (FractionRing (MvPolynomial (Fin 2) K)))
    have heq : lhsHom = rhsHom := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp [lhsHom, rhsHom, liftO, xO]
      · simp [lhsHom, rhsHom, liftO, yO]
    exact fun G => congrArg (fun f => f G) heq
  have hnu_poly_nonneg : ∀ {G : MvPolynomial (Fin 2) K}, G ≠ 0 →
      0 ≤ transportedValuation φ (algebraMap _ _ G) := by
    intro G hG
    have hGF : φ.symm (algebraMap _ _ G) ≠ 0 := fun h0 =>
      hG (hinjM (φ.symm.injective (by simpa using h0)))
    have hmem := (liftO G).2
    rw [hliftO_val G] at hmem
    exact hmem.resolve_left hGF
  let rho : MvPolynomial (Fin 2) K →ₐ[K] FractionRing (Polynomial K) :=
    gammaResidueHom.comp liftO
  have hrho_zero_iff : ∀ {G : MvPolynomial (Fin 2) K}, G ≠ 0 →
      (rho G = 0 ↔ 1 ≤ transportedValuation φ (algebraMap _ _ G)) := by
    intro G hG
    have hGF : φ.symm (algebraMap _ _ G) ≠ 0 := fun h0 =>
      hG (hinjM (φ.symm.injective (by simpa using h0)))
    change gammaResidueHom (liftO G) = 0 ↔ _
    rw [gammaResidueHom_eq_zero_iff, hliftO_val G]
    exact ⟨fun h => h.resolve_left hGF, fun h => Or.inr h⟩
  -- Existence of at least one nonzero polynomial G_odd ∈ K[x, y] with odd transported valuation:
  have hex_odd : ∃ Godd : MvPolynomial (Fin 2) K, Godd ≠ 0 ∧
      ¬ Even (transportedValuation φ (algebraMap _ _ Godd)) := by
    let zγ := φ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0))
    obtain ⟨Aγ, Bγ, hBγ_mem, hdivγ⟩ :=
      IsFractionRing.div_surjective (A := MvPolynomial (Fin 2) K) zγ
    have hBγ : Bγ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hBγ_mem
    have hzγ_ne : zγ ≠ 0 := by
      intro h0
      have hX :
          algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0) = 0 :=
        φ.injective (h0.trans (map_zero φ).symm)
      exact MvPolynomial.X_ne_zero (0 : Fin 2) ((IsFractionRing.to_map_eq_zero_iff).mp hX)
    have hAγ : Aγ ≠ 0 := fun h0 => hzγ_ne (by rw [← hdivγ, h0, map_zero, zero_div])
    have hAF : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) Aγ ≠ 0 :=
      fun h0 => hAγ (hinjM (by simpa using h0))
    have hBF : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) Bγ ≠ 0 :=
      fun h0 => hBγ (hinjM (by simpa using h0))
    have hmulγ : algebraMap _ _ Aγ = zγ * algebraMap _ _ Bγ :=
      ((div_eq_iff hBF).mp hdivγ)
    have hvalγ := congrArg (transportedValuation φ) hmulγ
    rw [transportedValuation_mul φ hzγ_ne hBF, transportedValuation_phi_gamma φ] at hvalγ
    by_contra hall
    push Not at hall
    rcases hall Aγ hAγ with ⟨kA, hkA⟩
    rcases hall Bγ hBγ with ⟨kB, hkB⟩
    omega
  obtain ⟨Godd, hGodd_ne, hGodd_odd⟩ := hex_odd
  -- Evenness of transportedValuation on every nonzero polynomial in K[F₁, F₂]:
  have heven_adjoin : ∀ {P : MvPolynomial (Fin 2) K},
      P ∈ Algebra.adjoin K ({F₁, F₂} : Set (MvPolynomial (Fin 2) K)) → P ≠ 0 →
      Even (transportedValuation φ (algebraMap _ _ P)) := by
    intro P hP_mem hP_ne
    rw [mem_adjoin_pair_iff_exists_aeval] at hP_mem
    rcases hP_mem with ⟨Q, rfl⟩
    have hPF : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (MvPolynomial.aeval ![F₁, F₂] Q) ≠ 0 :=
      fun h0 => hP_ne (hinjM (h0.trans (map_zero _).symm))
    have hK_mem : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (MvPolynomial.aeval ![F₁, F₂] Q) ∈ kellerSubfield F₁ F₂ :=
      Subfield.subset_closure ⟨Q, rfl⟩
    exact even_transportedValuation_of_mem_map_sweepSubfield hwr hpar hu φ (hle hK_mem) hPF
  -- Split into Case B1 (height-2 K-rational point center) vs Case A (height-1 curve center):
  by_cases hpt : ∃ x₀ y₀ : K,
      rho (X 0) = algebraMap K (FractionRing (Polynomial K)) x₀ ∧
      rho (X 1) = algebraMap K (FractionRing (Polynomial K)) y₀
  · -- Case B1: Height-2 point center (x₀, y₀) ∈ K²
    rcases hpt with ⟨x₀, y₀, hx₀, hy₀⟩
    let δx : MvPolynomial (Fin 2) K := X 0 - MvPolynomial.C x₀
    let δy : MvPolynomial (Fin 2) K := X 1 - MvPolynomial.C y₀
    let I : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {δx, δy}
    have hδx_ne : δx ≠ 0 := by
      intro h0
      have hc := congrArg (pderiv (0 : Fin 2)) h0
      simp [δx] at hc
    have hδy_ne : δy ≠ 0 := by
      intro h0
      have hc := congrArg (pderiv (1 : Fin 2)) h0
      simp [δy] at hc
    have hδx_val : 1 ≤ transportedValuation φ (algebraMap _ _ δx) := by
      apply (hrho_zero_iff hδx_ne).mp
      dsimp [δx]
      rw [map_sub, hx₀, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, sub_self]
    have hδy_val : 1 ≤ transportedValuation φ (algebraMap _ _ δy) := by
      apply (hrho_zero_iff hδy_ne).mp
      dsimp [δy]
      rw [map_sub, hy₀, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, sub_self]
    have hI_val : ∀ (k : ℕ) {E : MvPolynomial (Fin 2) K}, E ∈ I ^ k →
        E = 0 ∨ (k : ℤ) ≤ transportedValuation φ (algebraMap _ _ E) := by
      intro k
      induction k with
      | zero =>
        intro E _
        by_cases hE : E = 0
        · exact Or.inl hE
        · exact Or.inr (by simpa using hnu_poly_nonneg hE)
      | succ k ih =>
        intro E hE
        rw [pow_succ'] at hE
        refine Submodule.mul_induction_on hE ?_ ?_
        · intro m hm n hn
          rcases Ideal.mem_span_pair.mp hm with ⟨r₁, r₂, rfl⟩
          have hmI : r₁ * δx + r₂ * δy = 0 ∨
              1 ≤ transportedValuation φ (algebraMap _ _ (r₁ * δx + r₂ * δy)) := by
            have hterm1 : r₁ * δx = 0 ∨ 1 ≤ transportedValuation φ (algebraMap _ _ (r₁ * δx)) := by
              by_cases hr₁ : r₁ = 0
              · exact Or.inl (by simp [hr₁])
              · right
                have hr₁F : algebraMap (MvPolynomial (Fin 2) K)
                    (FractionRing (MvPolynomial (Fin 2) K)) r₁ ≠ 0 :=
                  fun h0 => hr₁ (hinjM (by simpa using h0))
                have hδxF : algebraMap (MvPolynomial (Fin 2) K)
                    (FractionRing (MvPolynomial (Fin 2) K)) δx ≠ 0 :=
                  fun h0 => hδx_ne (hinjM (by simpa using h0))
                rw [map_mul, transportedValuation_mul φ hr₁F hδxF]
                have := hnu_poly_nonneg hr₁
                omega
            have hterm2 : r₂ * δy = 0 ∨ 1 ≤ transportedValuation φ (algebraMap _ _ (r₂ * δy)) := by
              by_cases hr₂ : r₂ = 0
              · exact Or.inl (by simp [hr₂])
              · right
                have hr₂F : algebraMap (MvPolynomial (Fin 2) K)
                    (FractionRing (MvPolynomial (Fin 2) K)) r₂ ≠ 0 :=
                  fun h0 => hr₂ (hinjM (by simpa using h0))
                have hδyF : algebraMap (MvPolynomial (Fin 2) K)
                    (FractionRing (MvPolynomial (Fin 2) K)) δy ≠ 0 :=
                  fun h0 => hδy_ne (hinjM (by simpa using h0))
                rw [map_mul, transportedValuation_mul φ hr₂F hδyF]
                have := hnu_poly_nonneg hr₂
                omega
            rcases hterm1 with h01 | h11
            · rw [h01, zero_add]; exact hterm2
            · rcases hterm2 with h02 | h12
              · rw [h02, add_zero]; exact Or.inr h11
              · by_cases hsum : r₁ * δx + r₂ * δy = 0
                · exact Or.inl hsum
                · right
                  by_cases ha0 : r₁ * δx = 0
                  · rw [ha0, zero_add]; exact h12
                  by_cases hb0 : r₂ * δy = 0
                  · rw [hb0, add_zero]; exact h11
                  have haF' : algebraMap (MvPolynomial (Fin 2) K)
                      (FractionRing (MvPolynomial (Fin 2) K)) (r₁ * δx) ≠ 0 :=
                    fun h0 => ha0 (hinjM (by simpa using h0))
                  have hbF' : algebraMap (MvPolynomial (Fin 2) K)
                      (FractionRing (MvPolynomial (Fin 2) K)) (r₂ * δy) ≠ 0 :=
                    fun h0 => hb0 (hinjM (by simpa using h0))
                  have hsF' : algebraMap (MvPolynomial (Fin 2) K)
                      (FractionRing (MvPolynomial (Fin 2) K)) (r₁ * δx) +
                      algebraMap _ _ (r₂ * δy) ≠ 0 := by
                    rw [← map_add]; exact fun h0 => hsum (hinjM (by simpa using h0))
                  rw [map_add]
                  exact le_trans (le_min h11 h12)
                    (transportedValuation_add_ge_min φ haF' hbF' hsF')
          rcases hmI with hm0 | hm1
          · rw [hm0, zero_mul]; exact Or.inl rfl
          · rcases ih hn with hn0 | hnk
            · rw [hn0, mul_zero]; exact Or.inl rfl
            · by_cases hm_zero : r₁ * δx + r₂ * δy = 0
              · rw [hm_zero, zero_mul]; exact Or.inl rfl
              · by_cases hn_zero : n = 0
                · rw [hn_zero, mul_zero]; exact Or.inl rfl
                · right
                  have hmF : algebraMap (MvPolynomial (Fin 2) K)
                      (FractionRing (MvPolynomial (Fin 2) K)) (r₁ * δx + r₂ * δy) ≠ 0 :=
                    fun h0 => hm_zero (hinjM (by simpa using h0))
                  have hnF : algebraMap (MvPolynomial (Fin 2) K)
                      (FractionRing (MvPolynomial (Fin 2) K)) n ≠ 0 :=
                    fun h0 => hn_zero (hinjM (by simpa using h0))
                  rw [map_mul, transportedValuation_mul φ hmF hnF, Nat.cast_add, Nat.cast_one]
                  omega
        · intro x y hx hy
          rcases hx with rfl | hx_ge
          · rw [zero_add]; exact hy
          · rcases hy with rfl | hy_ge
            · rw [add_zero]; exact Or.inr hx_ge
            · by_cases hx0 : x = 0
              · rw [hx0, zero_add]; exact Or.inr hy_ge
              · by_cases hy0 : y = 0
                · rw [hy0, add_zero]; exact Or.inr hx_ge
                · by_cases hs0 : x + y = 0
                  · exact Or.inl hs0
                  · right
                    have hxF : algebraMap (MvPolynomial (Fin 2) K)
                        (FractionRing (MvPolynomial (Fin 2) K)) x ≠ 0 :=
                      fun h0 => hx0 (hinjM (by simpa using h0))
                    have hyF : algebraMap (MvPolynomial (Fin 2) K)
                        (FractionRing (MvPolynomial (Fin 2) K)) y ≠ 0 :=
                      fun h0 => hy0 (hinjM (by simpa using h0))
                    have hsF : algebraMap (MvPolynomial (Fin 2) K)
                        (FractionRing (MvPolynomial (Fin 2) K)) x + algebraMap _ _ y ≠ 0 := by
                      rw [← map_add]; exact fun h0 => hs0 (hinjM (by simpa using h0))
                    rw [map_add]
                    exact le_trans (le_min hx_ge hy_ge)
                      (transportedValuation_add_ge_min φ hxF hyF hsF)
    let v₀ := transportedValuation φ (algebraMap _ _ Godd)
    have hv₀_nonneg : 0 ≤ v₀ := hnu_poly_nonneg hGodd_ne
    let m : ℕ := v₀.toNat + 1
    have hm_gt : v₀ < (m : ℤ) := by
      dsimp [m]
      omega
    obtain ⟨P, hP_mem, hGP_mem⟩ := exists_adjoin_sub_mem_maximal_ideal_pow hK x₀ y₀ m Godd
    let E := Godd - P
    have hE_val : E = 0 ∨ (m : ℤ) ≤ transportedValuation φ (algebraMap _ _ E) :=
      hI_val m hGP_mem
    have hP_ne : P ≠ 0 := by
      intro h0
      have hEG : E = Godd := by simp [E, h0]
      rcases hE_val with hE0 | hE_ge
      · exact hGodd_ne (hEG ▸ hE0)
      · rw [hEG] at hE_ge
        change (m : ℤ) ≤ v₀ at hE_ge
        omega
    have hval_eq : transportedValuation φ (algebraMap _ _ P) = v₀ := by
      by_cases hE_ne : E = 0
      · have hPG : P = Godd := by dsimp [E] at hE_ne; linear_combination -hE_ne
        rw [hPG]
      · have hE_ge : (m : ℤ) ≤ transportedValuation φ (algebraMap _ _ E) :=
          hE_val.resolve_left hE_ne
        have hGF : algebraMap (MvPolynomial (Fin 2) K)
            (FractionRing (MvPolynomial (Fin 2) K)) Godd ≠ 0 :=
          fun h0 => hGodd_ne (hinjM (by simpa using h0))
        have hPF : algebraMap (MvPolynomial (Fin 2) K)
            (FractionRing (MvPolynomial (Fin 2) K)) P ≠ 0 :=
          fun h0 => hP_ne (hinjM (by simpa using h0))
        have hEF : algebraMap (MvPolynomial (Fin 2) K)
            (FractionRing (MvPolynomial (Fin 2) K)) E ≠ 0 :=
          fun h0 => hE_ne (hinjM (by simpa using h0))
        have hnegEF : algebraMap (MvPolynomial (Fin 2) K)
            (FractionRing (MvPolynomial (Fin 2) K)) (-E) ≠ 0 := by
          rw [map_neg]; exact neg_ne_zero.mpr hEF
        have hnegE_val : transportedValuation φ (algebraMap _ _ (-E)) =
            transportedValuation φ (algebraMap _ _ E) := by
          have hneg1 : (-E : MvPolynomial (Fin 2) K) = (-1) * E := by ring
          have hm1_ne : (-1 : MvPolynomial (Fin 2) K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
          have hm1F : algebraMap (MvPolynomial (Fin 2) K)
              (FractionRing (MvPolynomial (Fin 2) K)) (-1) ≠ 0 :=
            fun h0 => hm1_ne (hinjM (h0.trans (map_zero _).symm))
          have hm1_val : transportedValuation φ (algebraMap _ _ (-1 : MvPolynomial (Fin 2) K)) = 0 := by
            have hsq : (-1 : MvPolynomial (Fin 2) K) * (-1) = 1 := by ring
            have hv := congrArg (fun Q => transportedValuation φ (algebraMap _ _ Q)) hsq
            simp only [map_mul, transportedValuation_mul φ hm1F hm1F] at hv
            have hv1 : transportedValuation φ (algebraMap _ _ (1 : MvPolynomial (Fin 2) K)) = 0 := by
              unfold transportedValuation
              rw [map_one, map_one]
              have h1eq : (1 : FractionRing (MvPolynomial (Fin 2) K)) =
                  algebraMap (MvPolynomial (Fin 2) K) _ 1 := (map_one _).symm
              rw [h1eq, gammaValuation_algebraMap one_ne_zero]
              unfold gammaOrdPoly
              rw [map_one, Polynomial.natTrailingDegree_one]
              rfl
            omega
          rw [hneg1, map_mul, transportedValuation_mul φ hm1F hEF, hm1_val, zero_add]
        have hP_eq : P = Godd + (-E) := by dsimp [E]; ring
        have hG_eq : Godd = P + E := by dsimp [E]; ring
        have hge : v₀ ≤ transportedValuation φ (algebraMap _ _ P) := by
          have h1 := transportedValuation_add_ge_min φ hGF hnegEF (by
            rw [← map_add, ← hP_eq]; exact hPF)
          rw [← map_add, ← hP_eq, hnegE_val] at h1
          have hmin_eq : min v₀ (transportedValuation φ (algebraMap _ _ E)) = v₀ :=
            min_eq_left (le_of_lt (lt_of_lt_of_le hm_gt hE_ge))
          rwa [hmin_eq] at h1
        have hle' : transportedValuation φ (algebraMap _ _ P) ≤ v₀ := by
          by_contra hgt
          push Not at hgt
          have h2 := transportedValuation_add_ge_min φ hPF hEF (by
            rw [← map_add, ← hG_eq]; exact hGF)
          rw [← map_add, ← hG_eq] at h2
          change min (transportedValuation φ (algebraMap _ _ P))
            (transportedValuation φ (algebraMap _ _ E)) ≤ v₀ at h2
          have : v₀ < min (transportedValuation φ (algebraMap _ _ P))
              (transportedValuation φ (algebraMap _ _ E)) :=
            lt_min hgt (lt_of_lt_of_le hm_gt hE_ge)
          omega
        omega
    have hevP := heven_adjoin hP_mem hP_ne
    rw [hval_eq] at hevP
    exact hGodd_odd hevP
  · -- Case A: Height-1 curve center (rho (X 0) ∉ K ∨ rho (X 1) ∉ K)
    have hrho_aeval : ∀ Q : MvPolynomial (Fin 2) K,
        MvPolynomial.aeval ![rho (X 0), rho (X 1)] Q = rho Q := by
      have heq : MvPolynomial.aeval ![rho (X 0), rho (X 1)] = rho := by
        apply MvPolynomial.algHom_ext
        intro i
        fin_cases i <;> simp
      exact fun Q => congrArg (fun f => f Q) heq
    obtain ⟨π₀, hπ₀_irr, hπ₀_ev⟩ := exists_irreducible_ratFunc_relation (rho (X 0)) (rho (X 1))
    rw [hrho_aeval] at hπ₀_ev
    have hex_ker : ∃ deg : ℕ, ∃ π : MvPolynomial (Fin 2) K,
        π ≠ 0 ∧ rho π = 0 ∧ π.totalDegree = deg :=
      ⟨π₀.totalDegree, π₀, hπ₀_irr.ne_zero, hπ₀_ev, rfl⟩
    obtain ⟨π, hπ_ne, hπ_rho, hπ_deg⟩ := Nat.find_spec hex_ker
    have hπ_min : ∀ Q : MvPolynomial (Fin 2) K,
        Q ≠ 0 → rho Q = 0 → π.totalDegree ≤ Q.totalDegree := by
      intro Q hQ hQ0
      rw [hπ_deg]
      exact Nat.find_min' hex_ker ⟨Q, hQ, hQ0, rfl⟩
    have hπ_nu : ¬ IsUnit π := by
      intro hu
      rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced] at hu
      rcases hu with ⟨c, hc_u, hπc⟩
      rw [hπc, ← MvPolynomial.algebraMap_eq, AlgHom.commutes] at hπ_rho
      exact hc_u.ne_zero
        ((RingHom.injective (algebraMap K (FractionRing (Polynomial K))))
          (hπ_rho.trans (map_zero _).symm))
    have hπ_irr : Irreducible π := by
      refine ⟨hπ_nu, ?_⟩
      intro A B hAB
      by_contra hboth
      push Not at hboth
      rcases hboth with ⟨hAu, hBu⟩
      have hA_ne : A ≠ 0 := by rintro rfl; simp at hAB; exact hπ_ne hAB
      have hB_ne : B ≠ 0 := by rintro rfl; simp at hAB; exact hπ_ne hAB
      have hAtd : 0 < A.totalDegree := by
        by_contra hle
        have h0 := Nat.eq_zero_of_not_pos hle
        have hAC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
        have hc0 : A.coeff 0 ≠ 0 := fun hc => hA_ne (by rw [hAC, hc, map_zero])
        exact hAu (hAC ▸ (Ne.isUnit hc0).map MvPolynomial.C)
      have hBtd : 0 < B.totalDegree := by
        by_contra hle
        have h0 := Nat.eq_zero_of_not_pos hle
        have hBC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
        have hc0 : B.coeff 0 ≠ 0 := fun hc => hB_ne (by rw [hBC, hc, map_zero])
        exact hBu (hBC ▸ (Ne.isUnit hc0).map MvPolynomial.C)
      have htd_mul : π.totalDegree = A.totalDegree + B.totalDegree := by
        rw [hAB, MvPolynomial.totalDegree_mul_of_isDomain hA_ne hB_ne]
      have hev_mul : rho A * rho B = 0 := by rw [← map_mul, ← hAB, hπ_rho]
      rcases mul_eq_zero.mp hev_mul with hA0 | hB0
      · have := hπ_min A hA_ne hA0; omega
      · have := hπ_min B hB_ne hB0; omega
    have hπ_ker : ∀ P : MvPolynomial (Fin 2) K, rho P = 0 ↔ π ∣ P := by
      intro P
      constructor
      · intro hP0
        by_contra hndvd
        have hrel : IsRelPrime π P := (Irreducible.isRelPrime_iff_not_dvd hπ_irr).mpr hndvd
        obtain ⟨⟨A₁, B₁, R₁, hR₁_ne, hEq₁⟩, ⟨A₂, B₂, R₂, hR₂_ne, hEq₂⟩⟩ :=
          exists_univariate_eliminants_of_isRelPrime hrel
        have hcomp_i : ∀ i : Fin 2, ∀ R : Polynomial K,
            rho (Polynomial.aeval (X i : MvPolynomial (Fin 2) K) R) =
              Polynomial.aeval (rho (X i)) R := by
          intro i R
          have hhom : rho.comp (Polynomial.aeval (X i : MvPolynomial (Fin 2) K)) =
              Polynomial.aeval (rho (X i)) := by
            apply Polynomial.algHom_ext
            simp
          exact congrArg (fun f => f R) hhom
        have hr1 := congrArg rho hEq₁
        simp only [map_add, map_mul, hπ_rho, hP0, mul_zero, add_zero, hcomp_i 0 R₁] at hr1
        have hr2 := congrArg rho hEq₂
        simp only [map_add, map_mul, hπ_rho, hP0, mul_zero, add_zero, hcomp_i 1 R₂] at hr2
        obtain ⟨x₀, hx₀⟩ := exists_eq_algebraMap_of_aeval_eq_zero_ratFunc hR₁_ne hr1.symm
        obtain ⟨y₀, hy₀⟩ := exists_eq_algebraMap_of_aeval_eq_zero_ratFunc hR₂_ne hr2.symm
        exact hpt ⟨x₀, y₀, hx₀.symm, hy₀.symm⟩
      · rintro ⟨Q, rfl⟩
        rw [map_mul, hπ_rho, zero_mul]
    have hval_zero_of_ndvd : ∀ {Q : MvPolynomial (Fin 2) K}, Q ≠ 0 → ¬ (π ∣ Q) →
        transportedValuation φ (algebraMap _ _ Q) = 0 := by
      intro Q hQ hndvd
      have hrho_ne : rho Q ≠ 0 := fun h0 => hndvd ((hπ_ker Q).mp h0)
      have hnot1 : ¬ (1 ≤ transportedValuation φ (algebraMap _ _ Q)) :=
        fun h1 => hrho_ne ((hrho_zero_iff hQ).mpr h1)
      have h0 := hnu_poly_nonneg hQ
      omega
    have hπ_td_pos : 0 < π.totalDegree := by
      by_contra hle
      have h0 := Nat.eq_zero_of_not_pos hle
      have hπC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
      have hc0 : π.coeff 0 ≠ 0 := fun hc => hπ_ne (by rw [hπC, hc, map_zero])
      exact hπ_nu (hπC ▸ (Ne.isUnit hc0).map MvPolynomial.C)
    have hfactor_π : ∀ G : MvPolynomial (Fin 2) K, G ≠ 0 →
        ∃ (k : ℕ) (Q : MvPolynomial (Fin 2) K), Q ≠ 0 ∧ ¬ (π ∣ Q) ∧ G = π ^ k * Q := by
      intro G
      induction hn : G.totalDegree using Nat.strong_induction_on generalizing G with
      | h n ih =>
        intro hG_ne
        by_cases hdvd : π ∣ G
        · rcases hdvd with ⟨G₁, rfl⟩
          have hG₁_ne : G₁ ≠ 0 := right_ne_zero_of_mul hG_ne
          have htd := MvPolynomial.totalDegree_mul_of_isDomain hπ_ne hG₁_ne
          obtain ⟨k, Q, hQ_ne, hndvd, hG₁_eq⟩ := ih G₁.totalDegree (by omega) G₁ rfl hG₁_ne
          refine ⟨k + 1, Q, hQ_ne, hndvd, ?_⟩
          rw [hG₁_eq, pow_succ', mul_assoc]
        · exact ⟨0, G, hG_ne, hdvd, by simp⟩
    -- Deduce that ν(π) is odd from Godd:
    obtain ⟨k_odd, Q_odd, hQodd_ne, hQodd_ndvd, hGodd_eq⟩ := hfactor_π Godd hGodd_ne
    have hπF : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) π ≠ 0 :=
      fun h0 => hπ_ne (hinjM (by simpa using h0))
    have hpow_val : ∀ k : ℕ,
        transportedValuation φ (algebraMap _ _ (π ^ k)) =
          (k : ℤ) * transportedValuation φ (algebraMap _ _ π) := by
      intro k
      induction k with
      | zero =>
        simp only [pow_zero, Nat.cast_zero, zero_mul]
        exact hval_zero_of_ndvd one_ne_zero (fun hd => hπ_nu (isUnit_of_dvd_one hd))
      | succ k ih =>
        have hπk_ne : π ^ k ≠ 0 := pow_ne_zero k hπ_ne
        have hπkF : algebraMap (MvPolynomial (Fin 2) K)
            (FractionRing (MvPolynomial (Fin 2) K)) (π ^ k) ≠ 0 :=
          fun h0 => hπk_ne (hinjM (by simpa using h0))
        rw [pow_succ', map_mul, transportedValuation_mul φ hπF hπkF, ih]
        push_cast
        ring
    have hπ_odd : ¬ Even (transportedValuation φ (algebraMap _ _ π)) := by
      intro hπ_ev
      apply hGodd_odd
      have hπk_ne : π ^ k_odd ≠ 0 := pow_ne_zero k_odd hπ_ne
      have hπkF : algebraMap (MvPolynomial (Fin 2) K)
          (FractionRing (MvPolynomial (Fin 2) K)) (π ^ k_odd) ≠ 0 :=
        fun h0 => hπk_ne (hinjM (by simpa using h0))
      have hQF : algebraMap (MvPolynomial (Fin 2) K)
          (FractionRing (MvPolynomial (Fin 2) K)) Q_odd ≠ 0 :=
        fun h0 => hQodd_ne (hinjM (by simpa using h0))
      rw [hGodd_eq, map_mul, transportedValuation_mul φ hπkF hQF,
        hpow_val k_odd, hval_zero_of_ndvd hQodd_ne hQodd_ndvd, add_zero]
      rcases hπ_ev with ⟨m, hm⟩
      exact ⟨(k_odd : ℤ) * m, by rw [hm]; ring⟩
    -- Construct irreducible M(rho F₁, rho F₂) = 0 and use Squarefree (M(F₁, F₂)):
    obtain ⟨M, hM_irr, hM_ev⟩ := exists_irreducible_ratFunc_relation (rho F₁) (rho F₂)
    have hrho_MF : rho (MvPolynomial.aeval ![F₁, F₂] M) = 0 := by
      have hcompM : rho.comp (MvPolynomial.aeval ![F₁, F₂]) =
          MvPolynomial.aeval ![rho F₁, rho F₂] := by
        apply MvPolynomial.algHom_ext
        intro i
        fin_cases i <;> simp
      calc rho (MvPolynomial.aeval ![F₁, F₂] M)
          = (rho.comp (MvPolynomial.aeval ![F₁, F₂])) M := rfl
        _ = MvPolynomial.aeval ![rho F₁, rho F₂] M := by rw [hcompM]
        _ = 0 := hM_ev
    rcases (hπ_ker (MvPolynomial.aeval ![F₁, F₂] M)).mp hrho_MF with ⟨QM, hMF_eq⟩
    obtain ⟨hMF_sqf, _⟩ := squarefree_aeval_of_irreducible hK hM_irr
    have hMF_ne : MvPolynomial.aeval ![F₁, F₂] M ≠ 0 := fun h0 =>
      hM_irr.ne_zero (aeval_injective_of_isPlanarKellerPair hK (by simpa using h0))
    have hQM_ne : QM ≠ 0 := right_ne_zero_of_mul (hMF_eq ▸ hMF_ne)
    have hπ_ndvd_QM : ¬ (π ∣ QM) := by
      rintro ⟨QM', rfl⟩
      have hsq_dvd : π * π ∣ MvPolynomial.aeval ![F₁, F₂] M :=
        ⟨QM', by rw [hMF_eq, mul_assoc]⟩
      exact hπ_nu (hMF_sqf π hsq_dvd)
    have hMF_mem : MvPolynomial.aeval ![F₁, F₂] M ∈
        Algebra.adjoin K ({F₁, F₂} : Set (MvPolynomial (Fin 2) K)) := by
      rw [mem_adjoin_pair_iff_exists_aeval]
      exact ⟨M, rfl⟩
    have hev_MF := heven_adjoin hMF_mem hMF_ne
    have hQMF : algebraMap (MvPolynomial (Fin 2) K)
        (FractionRing (MvPolynomial (Fin 2) K)) QM ≠ 0 :=
      fun h0 => hQM_ne (hinjM (by simpa using h0))
    rw [hMF_eq, map_mul, transportedValuation_mul φ hπF hQMF,
      hval_zero_of_ndvd hQM_ne hπ_ndvd_QM, add_zero] at hev_MF
    exact hπ_odd hev_MF

/-- **Unconditional Arbitrary-Depth `Φ ∈ Aut(𝔸²_K)` × Arbitrary-Depth Rational / Cremona `Ψ`
Exclusion**:
for **every** polynomial automorphism `Φ : K[γ, w] ≃ₐ[K] K[x, y]` of arbitrary Jung–van der Kulk
depth, **every** non-collinear polynomial curve `(p, q)` (of any degree, including `deg p = 1`),
**every** nonzero tangent-parallel velocity `(u, v)`, and **every** arbitrary-depth rational or
Cremona post-composition `Ψ`, the resulting polynomial pair `(F₁, F₂)` is never a planar Keller
pair. -/
theorem not_isPlanarKellerPair_of_preAutomorphism_arbitrary_postCremona
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (Φ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hle : kellerSubfield F₁ F₂ ≤
      (tangentSweepSubfield p q u v).map (cremonaOfPolyAut Φ).toRingHom) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  have hnonneg : ∀ i : Fin 2,
      0 ≤ transportedValuation (cremonaOfPolyAut Φ)
        (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X i)) := by
    intro i
    unfold transportedValuation
    rw [cremonaOfPolyAut_symm_algebraMap]
    have hne : Φ.symm (X i) ≠ 0 := fun h0 =>
      MvPolynomial.X_ne_zero i (Φ.symm.injective (h0.trans (map_zero _).symm))
    rw [gammaValuation_algebraMap hne]
    exact Int.natCast_nonneg _
  exact not_isPlanarKellerPair_of_finiteCenter_cremona hwr hpar hu
    (cremonaOfPolyAut Φ) (hnonneg 0) (hnonneg 1) hle

/-- **Speyer's Canonical Planar Tangent Sweep Exclusion**
(`T₀(γ, w) = (p(w) + γ p'(w), q(w) + γ q'(w))` composed with arbitrary-depth finite-center
`φ ∈ Cr₂(K)` and arbitrary-depth rational/Cremona `Ψ`):
direct specialization of `not_isPlanarKellerPair_of_finiteCenter_cremona` to `(u, v) = (p', q')`,
requiring **only** that `(p(w), q(w))` is non-collinear (`p' q'' ≠ q' p''`). -/
theorem speyer_canonical_finiteCenter_cremona_exclusion
    {p q : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    (hx_nonneg : 0 ≤ transportedValuation φ
      (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))
    (hy_nonneg : 0 ≤ transportedValuation φ
      (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)))
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hle : kellerSubfield F₁ F₂ ≤
      (tangentSweepSubfield p q p.derivative q.derivative).map φ.toRingHom) :
    ¬ IsPlanarKellerPair F₁ F₂ :=
  not_isPlanarKellerPair_of_finiteCenter_cremona hwr (mul_comm _ _)
    (fun h0 => hwr (by simp [h0])) φ hx_nonneg hy_nonneg hle

/-- **Speyer's Canonical Planar Tangent Sweep Exclusion under Arbitrary-Depth `Φ ∈ Aut(𝔸²_K)`
and Arbitrary-Depth Rational / Cremona `Ψ`**. -/
theorem speyer_canonical_preAutomorphism_arbitrary_postCremona_exclusion
    {p q : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (Φ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hle : kellerSubfield F₁ F₂ ≤
      (tangentSweepSubfield p q p.derivative q.derivative).map (cremonaOfPolyAut Φ).toRingHom) :
    ¬ IsPlanarKellerPair F₁ F₂ :=
  not_isPlanarKellerPair_of_preAutomorphism_arbitrary_postCremona hwr (mul_comm _ _)
    (fun h0 => hwr (by simp [h0])) Φ hle

end UnifiedFiniteCenterAndAutomorphismExclusion

section NonVacuityAndBlowupWitnesses

variable {K : Type*} [Field K] [CharZero K]

/-- Satisfiability witness 1 (`deg p = 1` rectifiable parabola `(w, w²)`):
satisfies the Wronskian non-collinearity hypothesis `p' q'' ≠ q' p''`. -/
theorem wronskian_parabola_ne_zero :
    (Polynomial.X : Polynomial K).derivative *
        ((Polynomial.X : Polynomial K) ^ 2).derivative.derivative ≠
      ((Polynomial.X : Polynomial K) ^ 2).derivative *
        (Polynomial.X : Polynomial K).derivative.derivative := by
  intro h
  have hc := congrArg (fun f : Polynomial K => f.coeff 0) h
  norm_num [Polynomial.derivative_X, Polynomial.derivative_X_pow] at hc

/-- Satisfiability witness 2 (singular cuspidal cubic `(w², w³)`):
satisfies the Wronskian non-collinearity hypothesis `p' q'' ≠ q' p''`. -/
theorem wronskian_cuspidal_cubic_ne_zero :
    ((Polynomial.X : Polynomial K) ^ 2).derivative *
        ((Polynomial.X : Polynomial K) ^ 3).derivative.derivative ≠
      ((Polynomial.X : Polynomial K) ^ 3).derivative *
        ((Polynomial.X : Polynomial K) ^ 2).derivative.derivative := by
  intro h
  have hc := congrArg (Polynomial.eval (1 : K)) h
  norm_num [Polynomial.derivative_X_pow] at hc

/-- Explicit affine point-blowup Cremona transformation `φ_blow ∈ Cr₂(K) \ Aut(𝔸²_K)`
(`γ ↦ x, w ↦ y / x`, inverse `x ↦ γ, y ↦ γ w`), blowing up the origin `(0, 0) ∈ 𝔸²_K`
to the exceptional divisor `γ = 0` (a concrete height-2 Case B1 witness). -/
noncomputable def originBlowupCremona (K : Type*) [Field K] [CharZero K] :
    FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K) := by
  let hinj := IsFractionRing.injective (MvPolynomial (Fin 2) K)
    (FractionRing (MvPolynomial (Fin 2) K))
  let am := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
  let polyInv : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
    MvPolynomial.aeval ![X 0, X 0 * X 1]
  have hjb : jacobianBracket (X 0 : MvPolynomial (Fin 2) K) (X 0 * X 1) ≠ 0 := by
    have h1 : jacobianBracket (X 0 : MvPolynomial (Fin 2) K) (X 0 * X 1) = X 0 := by
      unfold jacobianBracket
      simp only [Derivation.leibniz, pderiv_X_self,
        show pderiv (1 : Fin 2) (X (0 : Fin 2) : MvPolynomial (Fin 2) K) = 0 by
          rw [pderiv_X]; simp,
        show pderiv (0 : Fin 2) (X (1 : Fin 2) : MvPolynomial (Fin 2) K) = 0 by
          rw [pderiv_X]; simp,
        smul_eq_mul]
      ring
    rw [h1]
    exact MvPolynomial.X_ne_zero 0
  have hpolyInv_inj : Function.Injective polyInv :=
    aeval_injective_of_jacobianBracket_ne_zero hjb
  let g₂ : MvPolynomial (Fin 2) K →+* FractionRing (MvPolynomial (Fin 2) K) :=
    am.comp polyInv.toRingHom
  have hg₂_unit : ∀ y : nonZeroDivisors (MvPolynomial (Fin 2) K), IsUnit (g₂ y) := by
    intro y
    rw [isUnit_iff_ne_zero]
    intro h0
    have hy_ne : (y : MvPolynomial (Fin 2) K) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp y.2
    exact hy_ne (hpolyInv_inj (hinj (h0.trans (map_zero am).symm)))
  let L₂ : FractionRing (MvPolynomial (Fin 2) K) →+* FractionRing (MvPolynomial (Fin 2) K) :=
    IsLocalization.lift hg₂_unit
  have hxF_ne : am (X 0) ≠ 0 := fun h0 =>
    MvPolynomial.X_ne_zero (0 : Fin 2) (hinj (h0.trans (map_zero am).symm))
  let g₁_alg : MvPolynomial (Fin 2) K →ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
    MvPolynomial.aeval ![am (X 0), am (X 1) / am (X 0)]
  let g₁ : MvPolynomial (Fin 2) K →+* FractionRing (MvPolynomial (Fin 2) K) := g₁_alg.toRingHom
  have hL₂_g₁ : L₂.comp g₁ = am := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change L₂ (g₁_alg (MvPolynomial.C c)) = am (MvPolynomial.C c)
      rw [MvPolynomial.aeval_C]
      change L₂ (am (MvPolynomial.C c)) = am (MvPolynomial.C c)
      dsimp [L₂]
      rw [IsLocalization.lift_eq]
      change am (polyInv (MvPolynomial.C c)) = am (MvPolynomial.C c)
      rw [MvPolynomial.aeval_C]
      rfl
    · intro i
      fin_cases i
      · change L₂ (g₁_alg (X 0)) = am (X 0)
        simp only [g₁_alg, MvPolynomial.aeval_X, Matrix.cons_val_zero]
        dsimp [L₂]
        rw [IsLocalization.lift_eq]
        change am (polyInv (X 0)) = am (X 0)
        simp [polyInv]
      · change L₂ (g₁_alg (X 1)) = am (X 1)
        simp only [g₁_alg, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [map_div₀]
        dsimp [L₂]
        rw [IsLocalization.lift_eq, IsLocalization.lift_eq]
        change am (polyInv (X 1)) / am (polyInv (X 0)) = am (X 1)
        simp only [polyInv, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [map_mul, mul_div_cancel_left₀ _ hxF_ne]
  have hg₁_unit : ∀ y : nonZeroDivisors (MvPolynomial (Fin 2) K), IsUnit (g₁ y) := by
    intro y
    rw [isUnit_iff_ne_zero]
    intro h0
    have hy_ne : (y : MvPolynomial (Fin 2) K) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp y.2
    have h1 : (L₂.comp g₁) y = 0 := by simp [h0]
    rw [hL₂_g₁] at h1
    exact hy_ne (hinj (h1.trans (map_zero am).symm))
  let L₁ : FractionRing (MvPolynomial (Fin 2) K) →+* FractionRing (MvPolynomial (Fin 2) K) :=
    IsLocalization.lift hg₁_unit
  have hL₁_g₂ : L₁.comp g₂ = am := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change L₁ (am (polyInv (MvPolynomial.C c))) = am (MvPolynomial.C c)
      dsimp [L₁]
      rw [IsLocalization.lift_eq]
      change g₁_alg (polyInv (MvPolynomial.C c)) = am (MvPolynomial.C c)
      rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C]
      rfl
    · intro i
      fin_cases i
      · change L₁ (am (polyInv (X 0))) = am (X 0)
        dsimp [L₁]
        rw [IsLocalization.lift_eq]
        change g₁_alg (polyInv (X 0)) = am (X 0)
        simp [polyInv, g₁_alg]
      · change L₁ (am (polyInv (X 1))) = am (X 1)
        dsimp [L₁]
        rw [IsLocalization.lift_eq]
        change g₁_alg (polyInv (X 1)) = am (X 1)
        simp only [polyInv, g₁_alg, MvPolynomial.aeval_X, Matrix.cons_val_zero,
          Matrix.cons_val_one, map_mul]
        exact mul_div_cancel₀ _ hxF_ne
  have hL₁L₂ : L₁.comp L₂ = RingHom.id _ :=
    IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Fin 2) K)) (by
      apply RingHom.ext
      intro P
      simp only [RingHom.comp_apply, RingHom.id_apply]
      dsimp [L₂]
      rw [IsLocalization.lift_eq]
      exact congrArg (fun f => f P) hL₁_g₂)
  have hL₂L₁ : L₂.comp L₁ = RingHom.id _ :=
    IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Fin 2) K)) (by
      apply RingHom.ext
      intro P
      simp only [RingHom.comp_apply, RingHom.id_apply]
      dsimp [L₁]
      rw [IsLocalization.lift_eq]
      exact congrArg (fun f => f P) hL₂_g₁)
  let re : FractionRing (MvPolynomial (Fin 2) K) ≃+* FractionRing (MvPolynomial (Fin 2) K) :=
    { toFun := L₁
      invFun := L₂
      left_inv := fun z => congrArg (fun f => f z) hL₂L₁
      right_inv := fun z => congrArg (fun f => f z) hL₁L₂
      map_mul' := L₁.map_mul
      map_add' := L₁.map_add }
  refine AlgEquiv.ofRingEquiv (f := re) ?_
  intro c
  change L₁ (am (MvPolynomial.C c)) = am (MvPolynomial.C c)
  dsimp [L₁]
  rw [IsLocalization.lift_eq]
  change g₁_alg (MvPolynomial.C c) = am (MvPolynomial.C c)
  rw [MvPolynomial.aeval_C]
  rfl

/-- Non-vacuity witness for Case B1 finite-center non-automorphism Cremona maps:
`originBlowupCremona K` has `ν(x) = 1 ≥ 0` and `ν(y) = 1 ≥ 0`, while mapping `w` to the
non-polynomial rational function `y / x`. -/
theorem originBlowupCremona_finiteCenter_witness :
    transportedValuation (originBlowupCremona K)
        (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)) = 1 ∧
      transportedValuation (originBlowupCremona K)
        (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)) = 1 ∧
      originBlowupCremona K
        (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)) =
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1) /
          algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0) := by
  let am := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
  have h0_ne : am (X 0) ≠ 0 :=
    fun h => MvPolynomial.X_ne_zero (0 : Fin 2) ((IsFractionRing.to_map_eq_zero_iff).mp h)
  have hfwd0 : originBlowupCremona K (am (X 0)) = am (X 0) := by
    unfold originBlowupCremona
    change IsLocalization.lift (M := nonZeroDivisors (MvPolynomial (Fin 2) K))
      (P := FractionRing (MvPolynomial (Fin 2) K)) _ (am (X 0)) = am (X 0)
    rw [IsLocalization.lift_eq]
    change MvPolynomial.aeval ![am (X 0), am (X 1) / am (X 0)] (X 0) = am (X 0)
    simp
  have hfwd1 : originBlowupCremona K (am (X 1)) = am (X 1) / am (X 0) := by
    unfold originBlowupCremona
    change IsLocalization.lift (M := nonZeroDivisors (MvPolynomial (Fin 2) K))
      (P := FractionRing (MvPolynomial (Fin 2) K)) _ (am (X 1)) = am (X 1) / am (X 0)
    rw [IsLocalization.lift_eq]
    change MvPolynomial.aeval ![am (X 0), am (X 1) / am (X 0)] (X 1) = am (X 1) / am (X 0)
    simp
  have hsymm0 : (originBlowupCremona K).symm (am (X 0)) = am (X 0) :=
    (originBlowupCremona K).injective (by rw [AlgEquiv.apply_symm_apply, hfwd0])
  have hsymm1 : (originBlowupCremona K).symm (am (X 1)) = am (X 0 * X 1) :=
    (originBlowupCremona K).injective (by
      rw [AlgEquiv.apply_symm_apply, show am (X 0 * X 1) = am (X 0) * am (X 1) from map_mul am _ _,
        map_mul, hfwd0, hfwd1, mul_div_cancel₀ _ h0_ne])
  refine ⟨?_, ?_, hfwd1⟩
  · unfold transportedValuation
    change gammaValuation ((originBlowupCremona K).symm (am (X 0))) = 1
    rw [hsymm0]
    exact gammaValuation_X_zero
  · unfold transportedValuation
    change gammaValuation ((originBlowupCremona K).symm (am (X 1))) = 1
    rw [hsymm1, show am (X 0 * X 1) = am (X 0) * am (X 1) from map_mul am _ _]
    have h1_ne : am (X 1) ≠ 0 :=
      fun h => MvPolynomial.X_ne_zero (1 : Fin 2) ((IsFractionRing.to_map_eq_zero_iff).mp h)
    rw [gammaValuation_mul h0_ne h1_ne, gammaValuation_X_zero,
      gammaValuation_algebraMap (MvPolynomial.X_ne_zero 1)]
    have hordX1 : gammaOrdPoly (X (1 : Fin 2) : MvPolynomial (Fin 2) K) = 0 := by
      have hX1 : (X (1 : Fin 2) : MvPolynomial (Fin 2) K) =
          Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) K)
            (Polynomial.X : Polynomial K) := by simp
      unfold gammaOrdPoly
      rw [hX1, bivToPolyPoly_aeval_X_one]
      exact Polynomial.natTrailingDegree_C Polynomial.X
    rw [hordX1]
    rfl

end NonVacuityAndBlowupWitnesses

end TruthMines.PlanarJacobianCremona
