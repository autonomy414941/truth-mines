import TruthMines.TwinPrimeActiveTubeBounds.ActiveTubeReduction
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Non-Separable Multi-Body Rational Correlation Family for the Maynard–Tao Functional

This module develops the primal variational lower-bound machinery for the 53-tuple
Maynard–Tao sieve constant `M_{53}` (`standardMaynardConstant 52`), advancing beyond
Polymath8b Table 3 (`arXiv:1407.4897`, `M_{53} ≥ 3.98621`) and Lewulis Table 1
(`arXiv:2610.41113`, `M_{53} ≥ 3.99017`):

1. **Exact Coordinate-Symmetric Rayleigh Reduction (`standardMaynardConstant_ge_of_coordSymmetric`)**:
   Using `insertNth_comp_swapInsertPerm`, any coordinate-symmetric test function `F` on `R_{k+1}`
   has identical marginal fiber integrals across all `k + 1` coordinates pointwise on `R_k`,
   collapsing `totalStandardMarginalEnergy F` to `(k + 1) * standardMarginalEnergy 0 F` and
   yielding `((k + 1) * J_0(F)) / I_{k+1}(F) ≤ M_{k+1}`.
2. **Non-Separable Multi-Body Rational Correlation Family (`multiBodyTrial`)**:
   Formalizes linear combinations of collar-weighted rational products multiplied by arbitrary
   products of Newton power sums `channelPowerSum A m t = ∑_j (1 + A t_j)^{-m}` of the rational
   channels `u_j = (1 + A t_j)^{-1}` (spanning symmetric 1-body through 4-body correlations),
   proving coordinate symmetry, continuity, and admissibility on `R_{k+1}`
   (`standardMaynardConstant_ge_multiBodyTrial`).
3. **Exact Marginal Fiber Splitting and Algebraic 1D Collar-Channel Recurrence (`rationalCollarKernel`)**:
   Proves the exact fiber splitting of `rationalChannelProd` and `channelPowerSum` under
   `Fin.insertNth` and establishes the integration-by-parts-free recurrence and closed forms
   for `K_{d, q}(A, L) = ∫_0^L (L - u)^d (1 + A u)^{-q} du` (`rationalCollarKernel_zero_right`,
   `rationalCollarKernel_zero_one`, `rationalCollarKernel_zero_add_two`,
   `rationalCollarKernel_succ_succ`) evaluated directly by the Laplace–Bromwich verifiers in
   `certificates/maynard-multibody-sieve/`.
-/

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory
open TruthMines.TwinPrimeActiveTubeBounds

namespace TruthMines.MaynardMultiBodySieve

/-! ## Section 1: Exact Coordinate-Symmetric Rayleigh Reduction on `R_{k+1}` -/

/-- For any coordinate-symmetric function `F : (Fin (k + 1) → ℝ) → ℝ`, the `i`-th marginal fiber
integral equals the `0`-th marginal fiber integral pointwise at every `s : Fin k → ℝ`. -/
theorem marginalFiberIntegral_eq_zero_of_coordSymmetric {k : ℕ} (scale : ℝ)
    (i : Fin (k + 1)) {F : (Fin (k + 1) → ℝ) → ℝ} (hSym : IsCoordSymmetric F)
    (s : Fin k → ℝ) :
    marginalFiberIntegral scale i F s = marginalFiberIntegral scale 0 F s := by
  unfold marginalFiberIntegral
  refine intervalIntegral.integral_congr (fun u _ => ?_)
  rw [← insertNth_comp_swapInsertPerm i 0 u s]
  exact hSym (swapInsertPerm i 0) ((0 : Fin (k + 1)).insertNth u s)

/-- Coordinate symmetry equates every `ε`-truncated marginal energy `J_{i, 1 - ε}(F)` to `J_{0, 1 - ε}(F)`. -/
theorem truncatedMarginalEnergy_eq_zero_of_coordSymmetric {k : ℕ} (eps : ℝ)
    (i : Fin (k + 1)) {F : (Fin (k + 1) → ℝ) → ℝ} (hSym : IsCoordSymmetric F) :
    truncatedMarginalEnergy eps i F = truncatedMarginalEnergy eps 0 F := by
  unfold truncatedMarginalEnergy
  simp_rw [marginalFiberIntegral_eq_zero_of_coordSymmetric (1 + eps) i hSym]

/-- Coordinate symmetry equates every standard marginal energy `J_i(F)` to `J_0(F)`. -/
theorem standardMarginalEnergy_eq_zero_of_coordSymmetric {k : ℕ}
    (i : Fin (k + 1)) {F : (Fin (k + 1) → ℝ) → ℝ} (hSym : IsCoordSymmetric F) :
    standardMarginalEnergy i F = standardMarginalEnergy 0 F :=
  truncatedMarginalEnergy_eq_zero_of_coordSymmetric 0 i hSym

/-- For any coordinate-symmetric `F` on `R_{k+1}`, the total standard marginal energy equals
`(k + 1) * standardMarginalEnergy 0 F`. -/
theorem totalStandardMarginalEnergy_eq_mul_zero_of_coordSymmetric {k : ℕ}
    {F : (Fin (k + 1) → ℝ) → ℝ} (hSym : IsCoordSymmetric F) :
    totalStandardMarginalEnergy F = ((k : ℝ) + 1) * standardMarginalEnergy 0 F := by
  unfold totalStandardMarginalEnergy totalTruncatedMarginalEnergy
  have hterm : ∀ i : Fin (k + 1),
      truncatedMarginalEnergy 0 i F = standardMarginalEnergy 0 F :=
    fun i => truncatedMarginalEnergy_eq_zero_of_coordSymmetric 0 i hSym
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rfl

/-- Unweighted Cauchy–Schwarz bound `J_i(F) ≤ I_{k+1}(F)` for each coordinate `i : Fin (k + 1)`. -/
private lemma truncatedMarginalEnergy_zero_le_simplexEnergy {k : ℕ} (i : Fin (k + 1))
    {F : (Fin (k + 1) → ℝ) → ℝ}
    (hF2 : IntegrableOn (fun t => (F t) ^ 2) (dilatedSimplex (k + 1) 1) volume)
    (hF1 : IntegrableOn F (dilatedSimplex (k + 1) 1) volume) :
    truncatedMarginalEnergy 0 i F ≤ standardSimplexEnergy (k + 1) F := by
  unfold truncatedMarginalEnergy standardSimplexEnergy simplexEnergy
  simp only [sub_zero, add_zero]
  have htube_eq : activeTubeSet 1 1 i = dilatedSimplex (k + 1) 1 := by
    ext t
    simp only [activeTubeSet, dilatedSimplex, Set.mem_ofPred_eq, and_iff_left_iff_imp]
    rintro ⟨ht0, htsum⟩
    have hti : 0 ≤ t i := ht0 i
    have hsplit := sum_eq_add_deletedSum i t
    linarith
  have hF_fub := fubini_fiber_activeTubeSet (le_rfl : (1 : ℝ) ≤ 1) i (G := F)
    (by rwa [htube_eq])
  have hF2_fub := fubini_fiber_activeTubeSet (le_rfl : (1 : ℝ) ≤ 1) i
    (G := fun t => (F t) ^ 2) (by rwa [htube_eq])
  rw [setIntegral_dilatedSimplex_eq_iterated 1 i (fun t => (F t) ^ 2) hF2]
  have hae1 := hF_fub.1
  have hae2 := hF2_fub.1
  rw [ae_restrict_iff' (measurableSet_dilatedSimplex k 1)] at hae1 hae2
  have hae_le : ∀ᵐ s ∂(volume.restrict (dilatedSimplex k 1)),
      (marginalFiberIntegral 1 i F s) ^ 2 ≤
        ∫ u in (0 : ℝ)..(1 - ∑ j : Fin k, s j), (F (i.insertNth u s)) ^ 2 := by
    rw [ae_restrict_iff' (measurableSet_dilatedSimplex k 1)]
    filter_upwards [hae1, hae2] with s hFi hF2i hs
    have hb0 : 0 ≤ 1 - ∑ j : Fin k, s j := by linarith [hs.2]
    have hsum_nn : 0 ≤ ∑ j : Fin k, s j := Finset.sum_nonneg (fun j _ => hs.1 j)
    have hb1 : 1 - ∑ j : Fin k, s j ≤ 1 := by linarith
    have h1_int : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 (1 - ∑ j : Fin k, s j) :=
      continuous_const.intervalIntegrable 0 _
    have hdiv_eq : (fun u : ℝ => (F (i.insertNth u s)) ^ 2 / (1 : ℝ)) =
        fun u => (F (i.insertNth u s)) ^ 2 := by
      ext u; exact div_one _
    have hcs := sq_intervalIntegral_le_mul_intervalIntegral_div hb0 (hFi hs) h1_int
      (by rw [hdiv_eq]; exact hF2i hs) (fun _ _ => zero_lt_one)
    rw [hdiv_eq] at hcs
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hcs
    have hint_nn : 0 ≤ ∫ u in (0 : ℝ)..(1 - ∑ j : Fin k, s j), (F (i.insertNth u s)) ^ 2 :=
      intervalIntegral.integral_nonneg hb0 (fun _ _ => sq_nonneg _)
    unfold marginalFiberIntegral
    nlinarith
  have hsq_int : IntegrableOn (fun s => (marginalFiberIntegral 1 i F s) ^ 2)
      (dilatedSimplex k 1) volume := by
    refine Integrable.mono' hF2_fub.2
      ((continuous_pow 2).comp_aestronglyMeasurable hF_fub.2.aestronglyMeasurable) ?_
    filter_upwards [hae_le] with s hs_le
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hs_le
  exact integral_mono_ae hsq_int hF2_fub.2 hae_le

/-- The set of Maynard–Tao Rayleigh quotients on `R_{k+1}` is bounded above (by `k + 1`) for every `k : ℕ`. -/
lemma bddAbove_standardMaynardSet (k : ℕ) :
    BddAbove {r : ℝ | ∃ F : (Fin (k + 1) → ℝ) → ℝ,
      IsAdmissibleSimplexTest (k + 1) 1 F ∧
        r = totalStandardMarginalEnergy F / standardSimplexEnergy (k + 1) F} := by
  refine ⟨(k : ℝ) + 1, ?_⟩
  rintro r ⟨F, ⟨hF2, hF1, hFpos⟩, rfl⟩
  have hFpos' : 0 < standardSimplexEnergy (k + 1) F := hFpos
  rw [div_le_iff₀ hFpos']
  unfold totalStandardMarginalEnergy totalTruncatedMarginalEnergy
  calc
    ∑ i : Fin (k + 1), truncatedMarginalEnergy 0 i F
        ≤ ∑ _i : Fin (k + 1), standardSimplexEnergy (k + 1) F :=
      Finset.sum_le_sum (fun i _ => truncatedMarginalEnergy_zero_le_simplexEnergy i hF2 hF1)
    _ = ((k : ℝ) + 1) * standardSimplexEnergy (k + 1) F := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      rfl

/-- **Coordinate-Symmetric Standard-Simplex Rayleigh Lower Bound**:
Every coordinate-symmetric admissible test function `F` on `R_{k+1}` satisfies
$$M_{k+1} \;\ge\; \frac{(k + 1) \, J_0(F)}{I_{k+1}(F)}.$$ -/
theorem standardMaynardConstant_ge_of_coordSymmetric {k : ℕ}
    {F : (Fin (k + 1) → ℝ) → ℝ}
    (hSym : IsCoordSymmetric F) (hAdm : IsAdmissibleSimplexTest (k + 1) 1 F) :
    (((k : ℝ) + 1) * standardMarginalEnergy 0 F) / standardSimplexEnergy (k + 1) F ≤
      standardMaynardConstant k := by
  rw [← totalStandardMarginalEnergy_eq_mul_zero_of_coordSymmetric hSym]
  exact le_csSup (bddAbove_standardMaynardSet k) ⟨F, hAdm, rfl⟩

/-! ## Section 2: Non-Separable Multi-Body Rational Correlation Family -/

/-- Single-coordinate rational Maynard–Polymath channel `u(x) = (1 + A x)⁻¹`. -/
noncomputable def rationalChannel (A x : ℝ) : ℝ :=
  (1 + A * x)⁻¹

/-- Full separable rational channel product `∏_{j=0}^{n-1} (1 + A t_j)⁻¹`. -/
noncomputable def rationalChannelProd {n : ℕ} (A : ℝ) (t : Fin n → ℝ) : ℝ :=
  ∏ j : Fin n, rationalChannel A (t j)

/-- `m`-th Newton power sum `P_m(A, t) = ∑_{j=0}^{n-1} (1 + A t_j)^{-m}` of the rational channels.
Polynomials in `P_1, P_2, …` generate all symmetric multi-body rational correlations on `R_n`. -/
noncomputable def channelPowerSum {n : ℕ} (A : ℝ) (m : ℕ) (t : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, (rationalChannel A (t j)) ^ m

/-- Specification of one multi-body correlation basis term
`coeff * (1 - ∑ t_j)^collarDeg * (∏_j u_j) * ∏_{m ∈ modes} P_m(A, t)`. -/
structure MultiBodyTerm where
  /-- Exponent `d` on the simplex collar slack `(1 - ∑ t_j)^d`. -/
  collarDeg : ℕ
  /-- Multiset (represented as a list) of power-sum degrees `[m_1, …, m_r]` forming the `r`-body
  correlation factor `∏_{m ∈ modes} P_m(A, t)`. Empty list `[]` recovers a single-channel polynomial-collar rational term. -/
  modes : List ℕ
  /-- Real linear-combination weight. -/
  coeff : ℝ

/-- Evaluation of a single `MultiBodyTerm` at `t : Fin n → ℝ`. -/
noncomputable def evalMultiBodyTerm {n : ℕ} (A : ℝ) (term : MultiBodyTerm) (t : Fin n → ℝ) : ℝ :=
  term.coeff * (1 - ∑ j : Fin n, t j) ^ term.collarDeg *
    rationalChannelProd A t *
    (term.modes.map (fun m => channelPowerSum A m t)).prod

/-- Non-separable multi-body rational trial function on `ℝ^n` built from a finite list of
`MultiBodyTerm`s. -/
noncomputable def multiBodyTrial {n : ℕ} (A : ℝ) (terms : List MultiBodyTerm)
    (t : Fin n → ℝ) : ℝ :=
  (terms.map (fun term => evalMultiBodyTerm A term t)).sum

lemma isCoordSymmetric_rationalChannelProd {n : ℕ} (A : ℝ) :
    IsCoordSymmetric (rationalChannelProd (n := n) A) := by
  intro σ x
  unfold rationalChannelProd
  exact Equiv.prod_comp σ (fun i => rationalChannel A (x i))

lemma isCoordSymmetric_channelPowerSum {n : ℕ} (A : ℝ) (m : ℕ) :
    IsCoordSymmetric (channelPowerSum (n := n) A m) := by
  intro σ x
  unfold channelPowerSum
  exact Equiv.sum_comp σ (fun i => (rationalChannel A (x i)) ^ m)

/-- Every `multiBodyTrial` function is invariant under all coordinate permutations `Equiv.Perm (Fin n)`. -/
theorem isCoordSymmetric_multiBodyTrial {n : ℕ} (A : ℝ) (terms : List MultiBodyTerm) :
    IsCoordSymmetric (multiBodyTrial (n := n) A terms) := by
  intro σ x
  unfold multiBodyTrial
  congr 1
  refine List.map_congr_left (fun term _ => ?_)
  unfold evalMultiBodyTerm
  have hsum : ∑ j : Fin n, (x ∘ σ) j = ∑ j : Fin n, x j :=
    Equiv.sum_comp σ x
  have hprod := isCoordSymmetric_rationalChannelProd A σ x
  have hmodes : (term.modes.map (fun m => channelPowerSum A m (x ∘ σ))) =
      term.modes.map (fun m => channelPowerSum A m x) :=
    List.map_congr_left (fun m _ => isCoordSymmetric_channelPowerSum A m σ x)
  rw [hsum, hprod, hmodes]

lemma rationalChannel_pos_of_nonneg {A x : ℝ} (hA : 0 ≤ A) (hx : 0 ≤ x) :
    0 < rationalChannel A x := by
  unfold rationalChannel
  have hpos : 0 < 1 + A * x := by nlinarith
  exact inv_pos.mpr hpos

lemma continuousOn_rationalChannel_Ici {A : ℝ} (hA : 0 ≤ A) :
    ContinuousOn (rationalChannel A) (Set.Ici (0 : ℝ)) := by
  unfold rationalChannel
  exact (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).inv₀
    (fun x hx => by
      have hx0 : 0 ≤ x := hx
      exact ne_of_gt (by dsimp; nlinarith))

/-- For `0 ≤ A`, every `multiBodyTrial A terms` is continuous on the compact simplex
`dilatedSimplex n scale` (hence automatically integrable and square-integrable when `0 ≤ scale`). -/
theorem continuousOn_multiBodyTrial_dilatedSimplex {n : ℕ} {A : ℝ} (hA : 0 ≤ A)
    (scale : ℝ) (terms : List MultiBodyTerm) :
    ContinuousOn (multiBodyTrial (n := n) A terms) (dilatedSimplex n scale) := by
  have hchan : ∀ j : Fin n,
      ContinuousOn (fun t : Fin n → ℝ => rationalChannel A (t j)) (dilatedSimplex n scale) := by
    intro j
    exact (continuousOn_rationalChannel_Ici hA).comp (continuous_apply j).continuousOn
      (fun t ht => ht.1 j)
  have hprod : ContinuousOn (rationalChannelProd (n := n) A) (dilatedSimplex n scale) := by
    unfold rationalChannelProd
    exact continuousOn_finsetProd Finset.univ (fun j _ => hchan j)
  have hpowsum : ∀ m : ℕ,
      ContinuousOn (channelPowerSum (n := n) A m) (dilatedSimplex n scale) := by
    intro m
    unfold channelPowerSum
    exact continuousOn_finsetSum Finset.univ (fun j _ => (hchan j).pow m)
  have hslack : ContinuousOn (fun t : Fin n → ℝ => 1 - ∑ j : Fin n, t j)
      (dilatedSimplex n scale) :=
    (continuous_const.sub (continuous_finsetSum Finset.univ (fun j _ => continuous_apply j))).continuousOn
  have hlist_prod : ∀ (L : List ℕ),
      ContinuousOn (fun t : Fin n → ℝ => (L.map (fun m => channelPowerSum A m t)).prod)
        (dilatedSimplex n scale) := by
    intro L
    induction L with
    | nil => simpa using continuousOn_const
    | cons m rest ih =>
        simp only [List.map_cons, List.prod_cons]
        exact (hpowsum m).mul ih
  have hterm : ∀ term : MultiBodyTerm,
      ContinuousOn (evalMultiBodyTerm (n := n) A term) (dilatedSimplex n scale) := by
    intro term
    unfold evalMultiBodyTerm
    exact ((continuousOn_const.mul (hslack.pow term.collarDeg)).mul hprod).mul
      (hlist_prod term.modes)
  unfold multiBodyTrial
  induction terms with
  | nil => simpa using continuousOn_const
  | cons term rest ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (hterm term).add ih

/-- For `0 ≤ A`, if `multiBodyTrial A terms` has positive `L^2` energy on `R_{k+1}`, it is an
admissible coordinate-symmetric test function yielding an immediate lower bound on `M_{k+1}`. -/
theorem standardMaynardConstant_ge_multiBodyTrial {k : ℕ} {A : ℝ} (hA : 0 ≤ A)
    (terms : List MultiBodyTerm)
    (hPos : 0 < standardSimplexEnergy (k + 1) (multiBodyTrial (n := k + 1) A terms)) :
    (((k : ℝ) + 1) * standardMarginalEnergy (0 : Fin (k + 1))
          (multiBodyTrial (n := k + 1) A terms)) /
        standardSimplexEnergy (k + 1) (multiBodyTrial (n := k + 1) A terms) ≤
      standardMaynardConstant k := by
  have hK := isCompact_dilatedSimplex (k + 1) zero_le_one
  have hcont := continuousOn_multiBodyTrial_dilatedSimplex (n := k + 1) hA 1 terms
  have hAdm : IsAdmissibleSimplexTest (k + 1) 1 (multiBodyTrial A terms) :=
    ⟨(hcont.pow 2).integrableOn_compact hK, hcont.integrableOn_compact hK, hPos⟩
  exact standardMaynardConstant_ge_of_coordSymmetric
    (isCoordSymmetric_multiBodyTrial A terms) hAdm

/-! ## Section 3: Exact Marginal Fiber Splitting and Algebraic 1D Collar-Channel Recurrence -/

/-- Exact multiplicative fiber splitting of `rationalChannelProd` along `i.insertNth u s`. -/
lemma rationalChannelProd_insertNth {k : ℕ} (A : ℝ) (i : Fin (k + 1))
    (u : ℝ) (s : Fin k → ℝ) :
    rationalChannelProd A (i.insertNth u s) =
      rationalChannel A u * rationalChannelProd A s := by
  unfold rationalChannelProd
  rw [Fin.prod_univ_succAbove _ i]
  congr 1
  · exact congrArg (rationalChannel A)
      (Fin.insertNth_apply_same (α := fun _ => ℝ) i u s)
  · refine Finset.prod_congr rfl (fun j _ => ?_)
    exact congrArg (rationalChannel A)
      (Fin.insertNth_apply_succAbove (α := fun _ => ℝ) i u s j)

/-- Exact additive fiber splitting of Newton power sums `channelPowerSum A m` along
`i.insertNth u s`: `P_m(A, i.insertNth u s) = (1 + A u)^{-m} + P_m(A, s)`. -/
lemma channelPowerSum_insertNth {k : ℕ} (A : ℝ) (m : ℕ) (i : Fin (k + 1))
    (u : ℝ) (s : Fin k → ℝ) :
    channelPowerSum A m (i.insertNth u s) =
      (rationalChannel A u) ^ m + channelPowerSum A m s := by
  unfold channelPowerSum
  rw [Fin.sum_univ_succAbove _ i]
  congr 1
  · exact congrArg (fun z => (rationalChannel A z) ^ m)
      (Fin.insertNth_apply_same (α := fun _ => ℝ) i u s)
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    exact congrArg (fun z => (rationalChannel A z) ^ m)
      (Fin.insertNth_apply_succAbove (α := fun _ => ℝ) i u s j)

/-- Fundamental 1D collar-channel fiber integral
`K_{d, q}(A, L) = ∫_0^L (L - u)^d (1 + A u)^{-q} du` into which every marginal fiber integral of
`multiBodyTrial` expands via `rationalChannelProd_insertNth` and `channelPowerSum_insertNth`. -/
noncomputable def rationalCollarKernel (A : ℝ) (d q : ℕ) (L : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..L, (L - u) ^ d * (rationalChannel A u) ^ q

/-- Exact polynomial base case (`q = 0`): `∫_0^L (L - u)^d du = L^{d + 1} / (d + 1)`. -/
theorem rationalCollarKernel_zero_right (A : ℝ) (d : ℕ) (L : ℝ) :
    rationalCollarKernel A d 0 L = L ^ (d + 1) / ((d : ℝ) + 1) := by
  unfold rationalCollarKernel
  simp only [pow_zero, mul_one]
  let H : ℝ → ℝ := fun u => -((L - u) ^ (d + 1)) / ((d : ℝ) + 1)
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) L, HasDerivAt H ((L - u) ^ d) u := by
    intro u _
    have h1 : HasDerivAt (fun u : ℝ => L - u) (-1) u := by
      simpa using (hasDerivAt_id' u).const_sub L
    have h2 := (h1.pow (d + 1)).neg.div_const ((d : ℝ) + 1)
    convert h2 using 1
    push_cast
    field_simp [hd1]
  have hcont : Continuous (fun u : ℝ => (L - u) ^ d) :=
    (continuous_const.sub continuous_id).pow d
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 L)]
  dsimp [H]
  simp only [sub_self, sub_zero, zero_pow (Nat.succ_ne_zero d)]
  ring

/-- Exact logarithmic base case (`d = 0, q = 1`): for `A > 0` and `0 ≤ L`,
`∫_0^L (1 + A u)⁻¹ du = log(1 + A L) / A`. -/
theorem rationalCollarKernel_zero_one {A L : ℝ} (hA : 0 < A) (hL : 0 ≤ L) :
    rationalCollarKernel A 0 1 L = Real.log (1 + A * L) / A := by
  unfold rationalCollarKernel rationalChannel
  simp only [pow_zero, pow_one, one_mul]
  let H : ℝ → ℝ := fun u => Real.log (1 + A * u) / A
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) L, HasDerivAt H ((1 + A * u)⁻¹) u := by
    intro u hu
    rw [Set.uIcc_of_le hL] at hu
    have hpos : 0 < 1 + A * u := by nlinarith [hu.1]
    have hlin : HasDerivAt (fun u : ℝ => 1 + A * u) A u := by
      simpa using ((hasDerivAt_id' u).const_mul A).const_add 1
    convert (hlin.log hpos.ne').div_const A using 1
    field_simp [hA.ne']
  have hcont : ContinuousOn (fun u : ℝ => (1 + A * u)⁻¹) (Set.Icc (0 : ℝ) L) :=
    (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).inv₀
      (fun u hu => ne_of_gt (by dsimp; nlinarith [hu.1]))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hL)]
  dsimp [H]
  simp [Real.log_one]

/-- Exact rational power base case (`d = 0, q + 2`): for `A > 0` and `0 ≤ L`,
`∫_0^L (1 + A u)^{-(q + 2)} du = (1 - (1 + A L)^{-(q + 1)}) / ((q + 1) A)`. -/
theorem rationalCollarKernel_zero_add_two {A L : ℝ} (hA : 0 < A) (hL : 0 ≤ L) (q : ℕ) :
    rationalCollarKernel A 0 (q + 2) L =
      (1 - (rationalChannel A L) ^ (q + 1)) / (((q : ℝ) + 1) * A) := by
  unfold rationalCollarKernel rationalChannel
  simp only [pow_zero, one_mul]
  have hqA : ((q : ℝ) + 1) * A ≠ 0 := mul_ne_zero (by positivity) hA.ne'
  let H : ℝ → ℝ := fun u => -(((1 + A * u) ^ (q + 1))⁻¹) / (((q : ℝ) + 1) * A)
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) L, HasDerivAt H (((1 + A * u)⁻¹) ^ (q + 2)) u := by
    intro u hu
    rw [Set.uIcc_of_le hL] at hu
    have hpos : 0 < 1 + A * u := by nlinarith [hu.1]
    have hpow_ne : (1 + A * u) ^ (q + 1) ≠ 0 := pow_ne_zero (q + 1) hpos.ne'
    have hlin : HasDerivAt (fun u : ℝ => 1 + A * u) A u := by
      simpa using ((hasDerivAt_id' u).const_mul A).const_add 1
    have hpow := ((hlin.pow (q + 1)).inv hpow_ne).neg.div_const (((q : ℝ) + 1) * A)
    convert hpow using 1
    dsimp only [Pi.pow_apply]
    rw [inv_pow]
    push_cast
    field_simp [hpos.ne', hpow_ne, hqA]
    ring
  have hcont : ContinuousOn (fun u : ℝ => ((1 + A * u)⁻¹) ^ (q + 2)) (Set.Icc (0 : ℝ) L) :=
    ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).inv₀
      (fun u hu => ne_of_gt (by dsimp; nlinarith [hu.1]))).pow (q + 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hL)]
  dsimp [H]
  rw [inv_pow]
  simp only [mul_zero, add_zero, one_pow, inv_one]
  ring

/-- **Integration-by-Parts-Free Collar Degree Recurrence**:
Using the pointwise polynomial identity `A (L - u) = (1 + A L) - (1 + A u)`, for all `d, q : ℕ`,
`0 ≤ A`, and `0 ≤ L`:
$$A \cdot \mathcal{K}_{d+1, q+1}(A, L) = (1 + A L) \cdot \mathcal{K}_{d, q+1}(A, L) - \mathcal{K}_{d, q}(A, L).$$
Together with `rationalCollarKernel_zero_right`, `rationalCollarKernel_zero_one`, and
`rationalCollarKernel_zero_add_two`, this evaluates every multi-body marginal fiber integral in
closed rational-logarithmic form. -/
theorem rationalCollarKernel_succ_succ {A L : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L) (d q : ℕ) :
    A * rationalCollarKernel A (d + 1) (q + 1) L =
      (1 + A * L) * rationalCollarKernel A d (q + 1) L - rationalCollarKernel A d q L := by
  unfold rationalCollarKernel
  have hcont_chan : ContinuousOn (rationalChannel A) (Set.Icc (0 : ℝ) L) :=
    (continuousOn_rationalChannel_Ici hA).mono (fun u hu => hu.1)
  have hint1 : IntervalIntegrable
      (fun u : ℝ => (1 + A * L) * ((L - u) ^ d * (rationalChannel A u) ^ (q + 1))) volume 0 L :=
    (continuousOn_const.mul
      ((((continuous_const.sub continuous_id).pow d).continuousOn).mul
        (hcont_chan.pow (q + 1)))).intervalIntegrable_of_Icc hL
  have hint2 : IntervalIntegrable
      (fun u : ℝ => (L - u) ^ d * (rationalChannel A u) ^ q) volume 0 L :=
    ((((continuous_const.sub continuous_id).pow d).continuousOn).mul
      (hcont_chan.pow q)).intervalIntegrable_of_Icc hL
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub hint1 hint2]
  refine intervalIntegral.integral_congr (fun u hu => ?_)
  rw [Set.uIcc_of_le hL] at hu
  unfold rationalChannel
  have hpos : 1 + A * u ≠ 0 := ne_of_gt (by nlinarith [hu.1])
  rw [pow_succ ((1 + A * u)⁻¹) q]
  field_simp [hpos]
  ring

end TruthMines.MaynardMultiBodySieve
