import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Definitions and Target Statements for Repeated-Basis Minimizers of the `p`-Frame Potential

This module defines the finite `p`-frame potential `F_p`, balanced repeated orthonormal bases,
the balanced energy `B`, the residue gap `Δ`, and the transition exponent `p_*^𝔽(d, N)` over any
real or complex scalar field `[RCLike 𝕜]` (`𝕜 = ℝ` or `𝕜 = ℂ`), following
`experiments/repeated-frame-minimizers/README.md`.

Main definitions:
* `IsUnitConfig X`: every vector in `X : Fin N → EuclideanSpace 𝕜 (Fin d)` has norm `1`.
* `sqOverlap x y`: squared inner-product magnitude `‖⟪x, y⟫‖²`.
* `framePotential p X`: finite `p`-frame energy `F_p(X) = ∑ i, ∑ j, ‖⟪X i, X j⟫‖ ^ p`.
* `overlapDefect X`: quadratic overlap defect `M(X) = ∑ i, ∑ j, s_{ij} (1 - s_{ij})`.
* `balancedEnergyNat d N`, `balancedEnergy d N`: `B = (d - r) k² + r (k + 1)²` for `N = k d + r`.
* `residueGap d N`: `Δ = r (d - r) / d`, satisfying `B = N² / d + Δ`.
* `canonicalBalancedBasis 𝕜 d N hd`: standard basis vectors repeated with multiplicities
  `k + 1` on the first `r` axes and `k` on the remaining `d - r` axes.
* `IsBalancedRepeatedBasis X` and `IsBalancedBasisOrbit hd X`: intrinsic orthonormal-basis
  definition and explicit symmetry-orbit definition (common linear isometry, permutation, and
  individual unit scalars), proved equivalent in `isBalancedRepeatedBasis_iff_orbit`.
* `balancedMinimizes 𝕜 d N p`, `optimalitySet 𝕜 d N`, `transitionExponent 𝕜 d N`: the set of
  exponents in `(0, 2]` where balanced repeated bases minimize `F_p` and its supremum `p_*^𝔽(d, N)`.
* Target theorem statements (`RepeatedBasisOptimalityNearTwoStatement`,
  `SimplexTightFrameCompetitorStatement`, `SimplexTightFrameCompetitorOverStatement`,
  `DivisibleRepeatedBasisOptimalityStatement`, `TransitionExponentStatement`,
  `ComplexLeRealTransitionStatement`, `RepeatedFrameMinimizersFullStatement`), proved in
  `Competitor.lean` and `Main.lean`.
-/

open scoped BigOperators RealInnerProductSpace

namespace TruthMines.RepeatedFrameMinimizers

/-! ### Core configuration, energy, and balancing definitions -/

/-- A configuration of `N` unit vectors in `𝔽^d = EuclideanSpace 𝕜 (Fin d)`. -/
def IsUnitConfig {𝕜 : Type*} [RCLike 𝕜] {d N : ℕ}
    (X : Fin N → EuclideanSpace 𝕜 (Fin d)) : Prop :=
  ∀ i : Fin N, ‖X i‖ = 1

/-- Squared inner-product overlap `s(x, y) = ‖⟪x, y⟫‖²`. -/
noncomputable def sqOverlap {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (x y : EuclideanSpace 𝕜 (Fin d)) : ℝ :=
  ‖@inner 𝕜 _ _ x y‖ ^ (2 : ℕ)

/-- The finite `p`-frame potential `F_p(X) = ∑_{i,j} ‖⟪x_i, x_j⟫‖^p`. -/
noncomputable def framePotential {𝕜 : Type*} [RCLike 𝕜] {d N : ℕ}
    (p : ℝ) (X : Fin N → EuclideanSpace 𝕜 (Fin d)) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, ‖@inner 𝕜 _ _ (X i) (X j)‖ ^ p

/-- The quadratic overlap defect `M(X) = ∑_{i,j} s_{ij} (1 - s_{ij})`. -/
noncomputable def overlapDefect {𝕜 : Type*} [RCLike 𝕜] {d N : ℕ}
    (X : Fin N → EuclideanSpace 𝕜 (Fin d)) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, sqOverlap (X i) (X j) * (1 - sqOverlap (X i) (X j))

/-- Natural-number balanced repeated-basis energy `B = (d - r) k² + r (k + 1)²`
for `k = N / d` and `r = N % d`. -/
def balancedEnergyNat (d N : ℕ) : ℕ :=
  (d - N % d) * (N / d) ^ 2 + (N % d) * (N / d + 1) ^ 2

/-- Real-valued balanced repeated-basis energy `B(d, N)`. -/
noncomputable def balancedEnergy (d N : ℕ) : ℝ :=
  (balancedEnergyNat d N : ℝ)

/-- Residue gap `Δ(d, N) = r (d - r) / d` where `r = N % d`. -/
noncomputable def residueGap (d N : ℕ) : ℝ :=
  ((N % d * (d - N % d) : ℕ) : ℝ) / (d : ℝ)

/-- Canonical balanced repeated orthonormal basis in `𝔽^d` of size `N`: vector `i` is the standard
basis vector `e_{i mod d}`, giving multiplicity `N / d + 1` on the first `N % d` axes and `N / d`
on the remaining `d - N % d` axes. -/
noncomputable def canonicalBalancedBasis (𝕜 : Type*) [RCLike 𝕜] (d N : ℕ) (hd : 0 < d) :
    Fin N → EuclideanSpace 𝕜 (Fin d) :=
  fun i ↦ EuclideanSpace.basisFun (Fin d) 𝕜 ⟨i.1 % d, Nat.mod_lt _ hd⟩

/-- Intrinsic characterization of a balanced repeated orthonormal basis: all vectors lie on the lines
of a single orthonormal basis `e` of `𝔽^d`, with each axis repeated either `N / d` or `N / d + 1`
times. -/
def IsBalancedRepeatedBasis {𝕜 : Type*} [RCLike 𝕜] {d N : ℕ}
    (X : Fin N → EuclideanSpace 𝕜 (Fin d)) : Prop :=
  ∃ (e : OrthonormalBasis (Fin d) 𝕜 (EuclideanSpace 𝕜 (Fin d)))
    (assign : Fin N → Fin d) (phase : Fin N → 𝕜),
    (∀ i : Fin N, ‖phase i‖ = 1) ∧
    (∀ i : Fin N, X i = phase i • e (assign i)) ∧
    (∀ j : Fin d,
      (Finset.univ.filter fun i : Fin N ↦ assign i = j).card = N / d ∨
      (Finset.univ.filter fun i : Fin N ↦ assign i = j).card = N / d + 1)

/-- Explicit symmetry-orbit characterization of a balanced repeated orthonormal basis: `X` is
obtained from `canonicalBalancedBasis 𝕜 d N hd` by a common linear isometry `U`, a permutation `σ`,
and individual unit scalars `phase`. -/
def IsBalancedBasisOrbit {𝕜 : Type*} [RCLike 𝕜] {d N : ℕ} (hd : 0 < d)
    (X : Fin N → EuclideanSpace 𝕜 (Fin d)) : Prop :=
  ∃ (U : EuclideanSpace 𝕜 (Fin d) ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin d))
    (σ : Equiv.Perm (Fin N)) (phase : Fin N → 𝕜),
    (∀ i : Fin N, ‖phase i‖ = 1) ∧
    ∀ i : Fin N, X i = phase i • U (canonicalBalancedBasis 𝕜 d N hd (σ i))

/-- A balanced repeated orthonormal basis minimizes `F_p` among all `N`-point unit configurations in
`𝔽^d`. -/
def balancedMinimizes (𝕜 : Type*) [RCLike 𝕜] (d N : ℕ) (p : ℝ) : Prop :=
  ∀ X : Fin N → EuclideanSpace 𝕜 (Fin d), IsUnitConfig X →
    balancedEnergy d N ≤ framePotential p X

/-- The optimality set of exponents `p ∈ (0, 2]` at which a balanced repeated orthonormal basis
minimizes `F_p` in `𝔽^d`. -/
def optimalitySet (𝕜 : Type*) [RCLike 𝕜] (d N : ℕ) : Set ℝ :=
  {p : ℝ | 0 < p ∧ p ≤ 2 ∧ balancedMinimizes 𝕜 d N p}

/-- The transition exponent `p_*^𝔽(d, N) = sup {p ∈ (0, 2] : balanced repeated bases minimize F_p}`. -/
noncomputable def transitionExponent (𝕜 : Type*) [RCLike 𝕜] (d N : ℕ) : ℝ :=
  sSup (optimalitySet 𝕜 d N)

/-- Isometric embedding of a real configuration in `ℝ^d` into `𝔽^d` for any `[RCLike 𝕜]`. -/
noncomputable def embedRealConfig (𝕜 : Type*) [RCLike 𝕜] {d N : ℕ}
    (X : Fin N → EuclideanSpace ℝ (Fin d)) : Fin N → EuclideanSpace 𝕜 (Fin d) :=
  fun i ↦ WithLp.toLp 2 (fun j : Fin d ↦ (X i j : 𝕜))

/-! ### Basic identities for `balancedEnergy`, `residueGap`, `sqOverlap`, and `framePotential` -/

lemma balancedEnergy_eq_div_add_residueGap {d N : ℕ} (hd : 0 < d) :
    balancedEnergy d N = (N : ℝ) ^ 2 / (d : ℝ) + residueGap d N := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hrmod : N % d ≤ d := le_of_lt (Nat.mod_lt N hd)
  have hdiv : d * (N / d) + N % d = N := Nat.div_add_mod N d
  unfold balancedEnergy balancedEnergyNat residueGap
  rw [← add_div, eq_div_iff hdR.ne']
  have hnat : ((d - N % d) * (N / d) ^ 2 + (N % d) * (N / d + 1) ^ 2) * d =
      N ^ 2 + N % d * (d - N % d) := by
    generalize hk : N / d = k at hdiv ⊢
    generalize hr : N % d = r at hdiv hrmod ⊢
    zify [hrmod]
    have hdivZ : (d : ℤ) * (k : ℤ) + (r : ℤ) = (N : ℤ) := by exact_mod_cast hdiv
    rw [← hdivZ]
    ring
  exact_mod_cast hnat

lemma residueGap_nonneg (d N : ℕ) : 0 ≤ residueGap d N := by
  unfold residueGap
  positivity

lemma residueGap_pos {d N : ℕ} (hd : 0 < d) (hr : 0 < N % d) : 0 < residueGap d N := by
  unfold residueGap
  have hlt : N % d < d := Nat.mod_lt N hd
  have hsub : 0 < d - N % d := Nat.sub_pos_of_lt hlt
  have hnum : (0 : ℝ) < ((N % d * (d - N % d) : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hr hsub
  exact div_pos hnum (Nat.cast_pos.mpr hd)

lemma residueGap_le_div_four {d N : ℕ} (hd : 0 < d) :
    residueGap d N ≤ (d : ℝ) / 4 := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hrmod : N % d ≤ d := le_of_lt (Nat.mod_lt N hd)
  unfold residueGap
  rw [div_le_div_iff₀ hdR (by norm_num : (0 : ℝ) < 4)]
  have hmul : (N % d * (d - N % d) : ℕ) * 4 ≤ d * d := by
    zify [hrmod]
    nlinarith [sq_nonneg ((d : ℤ) - 2 * (N % d : ℤ))]
  exact_mod_cast hmul

lemma sqOverlap_nonneg {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (x y : EuclideanSpace 𝕜 (Fin d)) : 0 ≤ sqOverlap x y := by
  unfold sqOverlap
  positivity

lemma sqOverlap_comm {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (x y : EuclideanSpace 𝕜 (Fin d)) : sqOverlap x y = sqOverlap y x := by
  unfold sqOverlap
  rw [norm_inner_symm]

lemma sqOverlap_self {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {x : EuclideanSpace 𝕜 (Fin d)} (hx : ‖x‖ = 1) : sqOverlap x x = 1 := by
  unfold sqOverlap
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg x), hx]
  norm_num

lemma norm_inner_le_one {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {x y : EuclideanSpace 𝕜 (Fin d)} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖@inner 𝕜 _ _ x y‖ ≤ 1 := by
  calc
    ‖@inner 𝕜 _ _ x y‖ ≤ ‖x‖ * ‖y‖ := norm_inner_le_norm x y
    _ = 1 := by rw [hx, hy, mul_one]

lemma sqOverlap_le_one {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {x y : EuclideanSpace 𝕜 (Fin d)} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    sqOverlap x y ≤ 1 := by
  unfold sqOverlap
  have h := norm_inner_le_one hx hy
  nlinarith [norm_nonneg (@inner 𝕜 _ _ x y)]

lemma overlapDefect_nonneg {𝕜 : Type*} [RCLike 𝕜] {d N : ℕ}
    {X : Fin N → EuclideanSpace 𝕜 (Fin d)} (hX : IsUnitConfig X) :
    0 ≤ overlapDefect X := by
  unfold overlapDefect
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  exact mul_nonneg (sqOverlap_nonneg _ _) (sub_nonneg.mpr (sqOverlap_le_one (hX i) (hX j)))

lemma framePotential_two_eq_sum_sqOverlap {𝕜 : Type*} [RCLike 𝕜] {d N : ℕ}
    (X : Fin N → EuclideanSpace 𝕜 (Fin d)) :
    framePotential 2 X = ∑ i : Fin N, ∑ j : Fin N, sqOverlap (X i) (X j) := by
  unfold framePotential sqOverlap
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  exact Real.rpow_two _

lemma framePotential_eq_sum_sqOverlap_rpow {𝕜 : Type*} [RCLike 𝕜] {d N : ℕ}
    (p : ℝ) (X : Fin N → EuclideanSpace 𝕜 (Fin d)) :
    framePotential p X = ∑ i : Fin N, ∑ j : Fin N, (sqOverlap (X i) (X j)) ^ (p / 2) := by
  unfold framePotential sqOverlap
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  congr 1
  ring

/-! ### Real-to-`𝕜` isometric embedding -/

lemma inner_embedRealConfig {𝕜 : Type*} [RCLike 𝕜] {d N : ℕ}
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (i j : Fin N) :
    @inner 𝕜 _ _ (embedRealConfig 𝕜 X i) (embedRealConfig 𝕜 X j) =
      ((@inner ℝ _ _ (X i) (X j) : ℝ) : 𝕜) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply, embedRealConfig, WithLp.ofLp_toLp,
    RCLike.star_def, RCLike.conj_ofReal, star_trivial, map_sum, map_mul]

lemma norm_embedRealConfig {𝕜 : Type*} [RCLike 𝕜] {d N : ℕ}
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    ‖embedRealConfig 𝕜 X i‖ = ‖X i‖ := by
  have hsq : ‖embedRealConfig 𝕜 X i‖ ^ 2 = ‖X i‖ ^ 2 := by
    have h1 := inner_embedRealConfig (𝕜 := 𝕜) X i i
    have h2 : RCLike.re (@inner 𝕜 _ _ (embedRealConfig 𝕜 X i) (embedRealConfig 𝕜 X i)) =
        ‖embedRealConfig 𝕜 X i‖ ^ 2 := by
      rw [inner_self_eq_norm_sq]
    have h3 : @inner ℝ _ _ (X i) (X i) = ‖X i‖ ^ 2 := real_inner_self_eq_norm_sq (X i)
    rw [h1, RCLike.ofReal_re, h3] at h2
    exact h2.symm
  nlinarith [norm_nonneg (embedRealConfig 𝕜 X i), norm_nonneg (X i)]

lemma isUnitConfig_embedRealConfig {𝕜 : Type*} [RCLike 𝕜] {d N : ℕ}
    {X : Fin N → EuclideanSpace ℝ (Fin d)} (hX : IsUnitConfig X) :
    IsUnitConfig (embedRealConfig 𝕜 X) := fun i ↦ by
  rw [norm_embedRealConfig, hX i]

lemma framePotential_embedRealConfig {𝕜 : Type*} [RCLike 𝕜] {d N : ℕ}
    (p : ℝ) (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    framePotential p (embedRealConfig 𝕜 X) = framePotential p X := by
  unfold framePotential
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_embedRealConfig, RCLike.norm_ofReal, Real.norm_eq_abs]

/-! ### Balanced repeated orthonormal bases: orbit equivalence and energy -/

lemma isUnitConfig_canonicalBalancedBasis (𝕜 : Type*) [RCLike 𝕜] {d N : ℕ} (hd : 0 < d) :
    IsUnitConfig (canonicalBalancedBasis 𝕜 d N hd) := fun i ↦ by
  unfold canonicalBalancedBasis
  exact (EuclideanSpace.basisFun (Fin d) 𝕜).orthonormal.1 _

lemma card_canonicalBalancedBasis_fiber {d N : ℕ} (hd : 0 < d) (j : Fin d) :
    (Finset.univ.filter fun i : Fin N ↦ i.1 % d = j.1).card =
      if j.1 < N % d then N / d + 1 else N / d := by
  set m : ℕ := if j.1 < N % d then N / d + 1 else N / d
  have hdiv : d * (N / d) + N % d = N := Nat.div_add_mod N d
  have hcard : (Finset.univ.filter fun i : Fin N ↦ i.1 % d = j.1).card =
      (Finset.univ : Finset (Fin m)).card := by
    refine Finset.card_bij
      (fun (i : Fin N) (hi : i ∈ Finset.univ.filter fun i : Fin N ↦ i.1 % d = j.1) ↦
        (⟨i.1 / d, by
          have hmod : i.1 % d = j.1 := (Finset.mem_filter.mp hi).2
          have hiN : i.1 < N := i.2
          have hidi : d * (i.1 / d) + i.1 % d = i.1 := Nat.div_add_mod i.1 d
          by_cases hj : j.1 < N % d
          · simp only [m, hj, ↓reduceIte]
            have hle : i.1 / d ≤ N / d := Nat.div_le_div_right hiN.le
            omega
          · simp only [m, hj, ↓reduceIte]
            by_contra hge
            have hge' : N / d ≤ i.1 / d := Nat.le_of_not_lt hge
            have hmul : d * (N / d) ≤ d * (i.1 / d) := Nat.mul_le_mul_left d hge'
            omega⟩ : Fin m))
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro i₁ hi₁ i₂ hi₂ heq
      have hmod₁ : i₁.1 % d = j.1 := (Finset.mem_filter.mp hi₁).2
      have hmod₂ : i₂.1 % d = j.1 := (Finset.mem_filter.mp hi₂).2
      have hdiv_eq : i₁.1 / d = i₂.1 / d := by simpa using congrArg Fin.val heq
      apply Fin.ext
      have h1 := Nat.div_add_mod i₁.1 d
      have h2 := Nat.div_add_mod i₂.1 d
      rw [hdiv_eq, hmod₁] at h1
      rw [hmod₂] at h2
      omega
    · intro q _
      have hlt : d * q.1 + j.1 < N := by
        have hq2 := q.2
        by_cases hj : j.1 < N % d
        · simp only [m, hj, ↓reduceIte] at hq2
          have hq : q.1 ≤ N / d := Nat.lt_succ_iff.mp hq2
          have hmul : d * q.1 ≤ d * (N / d) := Nat.mul_le_mul_left d hq
          omega
        · simp only [m, hj, ↓reduceIte] at hq2
          have hq : q.1 + 1 ≤ N / d := hq2
          have hmul : d * (q.1 + 1) ≤ d * (N / d) := Nat.mul_le_mul_left d hq
          have hjlt : j.1 < d := j.2
          have hmul2 : d * q.1 + d ≤ d * (N / d) := by nlinarith
          omega
      refine ⟨⟨d * q.1 + j.1, hlt⟩, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
      · apply Fin.ext
        dsimp only
        rw [Nat.mul_add_div hd, Nat.div_eq_of_lt j.2, add_zero]
  simpa [Fintype.card_fin] using hcard

lemma card_high_multiplicity_eq_mod {d N : ℕ} (hd : 0 < d) (assign : Fin N → Fin d)
    (hbal : ∀ j : Fin d,
      (Finset.univ.filter fun i : Fin N ↦ assign i = j).card = N / d ∨
      (Finset.univ.filter fun i : Fin N ↦ assign i = j).card = N / d + 1) :
    (Finset.univ.filter fun j : Fin d ↦
      (Finset.univ.filter fun i : Fin N ↦ assign i = j).card = N / d + 1).card = N % d := by
  let m : Fin d → ℕ := fun j ↦ (Finset.univ.filter fun i : Fin N ↦ assign i = j).card
  let Sh : Finset (Fin d) := Finset.univ.filter fun j : Fin d ↦ m j = N / d + 1
  let Sl : Finset (Fin d) := Finset.univ.filter fun j : Fin d ↦ m j = N / d
  have hsum_m : ∑ j : Fin d, m j = N := by
    have := Finset.card_eq_sum_card_fiberwise
      (f := assign) (s := (Finset.univ : Finset (Fin N))) (t := (Finset.univ : Finset (Fin d)))
      (fun _ _ ↦ Finset.mem_univ _)
    simpa [m, Fintype.card_fin] using this.symm
  have hdisj : Disjoint Sh Sl := by
    rw [Finset.disjoint_left]
    intro j hjh hjl
    have h1 : m j = N / d + 1 := (Finset.mem_filter.mp hjh).2
    have h2 : m j = N / d := (Finset.mem_filter.mp hjl).2
    omega
  have hunion : Sh ∪ Sl = Finset.univ := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Sh, Sl, m]
    exact (hbal j).symm
  have hcard_sum : Sh.card + Sl.card = d := by
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at this
    exact this.symm
  have hval_sum : ∑ j : Fin d, m j = Sh.card * (N / d + 1) + Sl.card * (N / d) := by
    rw [← hunion, Finset.sum_union hdisj]
    have h1 : ∑ j ∈ Sh, m j = Sh.card * (N / d + 1) := by
      rw [Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2, Finset.sum_const, smul_eq_mul]
    have h2 : ∑ j ∈ Sl, m j = Sl.card * (N / d) := by
      rw [Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2, Finset.sum_const, smul_eq_mul]
    rw [h1, h2]
  have hdiv : d * (N / d) + N % d = N := Nat.div_add_mod N d
  have hlin : Sh.card * (N / d + 1) + Sl.card * (N / d) = d * (N / d) + Sh.card := by
    have h1 : (Sh.card + Sl.card) * (N / d) = d * (N / d) := by rw [hcard_sum]
    nlinarith
  have hSh : d * (N / d) + Sh.card = d * (N / d) + N % d := by
    rw [← hlin, ← hval_sum, hsum_m, hdiv]
  have _ := hd
  exact Nat.add_left_cancel hSh

/-- Equivalence between the intrinsic orthonormal-basis definition `IsBalancedRepeatedBasis`
and the explicit symmetry-orbit definition `IsBalancedBasisOrbit` (common linear isometry,
ordering permutation, and individual unit scalars). -/
theorem isBalancedRepeatedBasis_iff_orbit {𝕜 : Type*} [RCLike 𝕜] {d N : ℕ} (hd : 0 < d)
    {X : Fin N → EuclideanSpace 𝕜 (Fin d)} :
    IsBalancedRepeatedBasis X ↔ IsBalancedBasisOrbit hd X := by
  constructor
  · rintro ⟨e, assign, phase, hphase, hX, hbal⟩
    let m : Fin d → ℕ := fun j ↦ (Finset.univ.filter fun i : Fin N ↦ assign i = j).card
    let Sh : Finset (Fin d) := Finset.univ.filter fun j : Fin d ↦ m j = N / d + 1
    let Th : Finset (Fin d) := Finset.univ.filter fun j : Fin d ↦ j.1 < N % d
    have hSh_card : Sh.card = N % d := card_high_multiplicity_eq_mod hd assign hbal
    have hTh_card : Th.card = N % d := by
      have hbij : Th.card = (Finset.univ : Finset (Fin (N % d))).card := by
        refine Finset.card_bij
          (fun j hj ↦ (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin (N % d)))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)) ?_
        intro q _
        refine ⟨⟨q.1, lt_trans q.2 (Nat.mod_lt N hd)⟩, ?_, Fin.ext rfl⟩
        simp [Th, q.2]
      simpa [Fintype.card_fin] using hbij
    have hcard_eq_high : Fintype.card {j : Fin d // j ∈ Th} = Fintype.card {j : Fin d // j ∈ Sh} := by
      rw [Fintype.card_coe, Fintype.card_coe, hTh_card, hSh_card]
    have hcard_eq_low : Fintype.card {j : Fin d // j ∉ Th} = Fintype.card {j : Fin d // j ∉ Sh} := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl,
        Fintype.card_coe, Fintype.card_coe, hTh_card, hSh_card]
    let eHigh : {j : Fin d // j ∈ Th} ≃ {j : Fin d // j ∈ Sh} := Fintype.equivOfCardEq hcard_eq_high
    let eLow : {j : Fin d // j ∉ Th} ≃ {j : Fin d // j ∉ Sh} := Fintype.equivOfCardEq hcard_eq_low
    let τ : Equiv.Perm (Fin d) :=
      (Equiv.sumCompl (· ∈ Th)).symm.trans <|
      (Equiv.sumCongr eHigh eLow).trans <|
      (Equiv.sumCompl (· ∈ Sh))
    have hτ_mem : ∀ j : Fin d, τ j ∈ Sh ↔ j ∈ Th := by
      intro j
      by_cases hj : j ∈ Th
      · have hval : τ j = (eHigh ⟨j, hj⟩).1 := by
          simp [τ, Equiv.sumCompl_symm_apply_of_pos hj]
        rw [hval]
        exact ⟨fun _ ↦ hj, fun _ ↦ (eHigh ⟨j, hj⟩).2⟩
      · have hval : τ j = (eLow ⟨j, hj⟩).1 := by
          simp [τ, Equiv.sumCompl_symm_apply_of_neg hj]
        rw [hval]
        exact ⟨fun h ↦ absurd h (eLow ⟨j, hj⟩).2, fun h ↦ absurd h hj⟩
    let canonAssign : Fin N → Fin d := fun i ↦ ⟨i.1 % d, Nat.mod_lt _ hd⟩
    have hfiber_card : ∀ j : Fin d,
        Fintype.card {i : Fin N // assign i = τ j} =
        Fintype.card {i : Fin N // canonAssign i = j} := by
      intro j
      have hl : Fintype.card {i : Fin N // assign i = τ j} = m (τ j) :=
        Fintype.card_subtype _
      have hr : Fintype.card {i : Fin N // canonAssign i = j} =
          (Finset.univ.filter fun i : Fin N ↦ i.1 % d = j.1).card := by
        rw [Fintype.card_subtype]
        exact congrArg Finset.card (by ext i; simp [canonAssign, Fin.ext_iff])
      rw [hl, hr, card_canonicalBalancedBasis_fiber hd j]
      by_cases hj : j.1 < N % d
      · have hjT : j ∈ Th := by simp [Th, hj]
        have hτS : τ j ∈ Sh := (hτ_mem j).mpr hjT
        simp only [hj, ↓reduceIte]
        exact (Finset.mem_filter.mp hτS).2
      · have hjT : j ∉ Th := by simp [Th, hj]
        have hτS : τ j ∉ Sh := fun h ↦ hjT ((hτ_mem j).mp h)
        simp only [hj, ↓reduceIte]
        rcases hbal (τ j) with h1 | h2
        · exact h1
        · exact absurd (by simp [Sh, m, h2]) hτS
    let eFiber : ∀ j : Fin d,
        {i : Fin N // assign i = τ j} ≃ {i : Fin N // canonAssign i = j} :=
      fun j ↦ Fintype.equivOfCardEq (hfiber_card j)
    let eL : Fin N ≃ Σ j : Fin d, {i : Fin N // assign i = τ j} :=
      (Equiv.sigmaFiberEquiv (fun i ↦ τ.symm (assign i))).symm.trans
        (Equiv.sigmaCongrRight fun j ↦ Equiv.subtypeEquivRight fun i ↦ by
          constructor
          · intro h; rw [← h, Equiv.apply_symm_apply]
          · intro h; rw [h, Equiv.symm_apply_apply])
    let eR : (Σ j : Fin d, {i : Fin N // canonAssign i = j}) ≃ Fin N :=
      Equiv.sigmaFiberEquiv canonAssign
    let σ : Equiv.Perm (Fin N) := eL.trans ((Equiv.sigmaCongrRight eFiber).trans eR)
    have hσ_assign : ∀ i : Fin N, canonAssign (σ i) = τ.symm (assign i) := by
      intro i
      dsimp only [σ, Equiv.trans_apply, eL, eR, Equiv.sigmaCongrRight_apply,
        Equiv.sigmaFiberEquiv_apply, Equiv.subtypeEquivRight_apply]
      exact (eFiber (τ.symm (assign i)) ⟨i, by simp⟩).2
    let U : EuclideanSpace 𝕜 (Fin d) ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin d) :=
      (EuclideanSpace.basisFun (Fin d) 𝕜).repr.trans (e.reindex τ.symm).repr.symm
    have hU_apply : ∀ j : Fin d, U (EuclideanSpace.basisFun (Fin d) 𝕜 j) = e (τ j) := by
      intro j
      change (e.reindex τ.symm).repr.symm
        ((EuclideanSpace.basisFun (Fin d) 𝕜).repr (EuclideanSpace.basisFun (Fin d) 𝕜 j)) = e (τ j)
      rw [OrthonormalBasis.repr_self, OrthonormalBasis.repr_symm_single, OrthonormalBasis.reindex_apply]
      simp
    refine ⟨U, σ, phase, hphase, fun i ↦ ?_⟩
    rw [hX i]
    congr 1
    change e (assign i) = U (EuclideanSpace.basisFun (Fin d) 𝕜 (canonAssign (σ i)))
    rw [hσ_assign i, hU_apply, Equiv.apply_symm_apply]
  · rintro ⟨U, σ, phase, hphase, hX⟩
    let e : OrthonormalBasis (Fin d) 𝕜 (EuclideanSpace 𝕜 (Fin d)) :=
      (EuclideanSpace.basisFun (Fin d) 𝕜).map U
    let assign : Fin N → Fin d := fun i ↦ ⟨(σ i).1 % d, Nat.mod_lt _ hd⟩
    refine ⟨e, assign, phase, hphase, ?_, ?_⟩
    · intro i
      rw [hX i]
      rfl
    · intro j
      have hcard : (Finset.univ.filter fun i : Fin N ↦ assign i = j).card =
          (Finset.univ.filter fun i : Fin N ↦ i.1 % d = j.1).card := by
        refine Finset.card_bij (fun i _ ↦ σ i)
          (fun i hi ↦ ?_)
          (fun _ _ _ _ h ↦ σ.injective h)
          (fun k hk ↦ ⟨σ.symm k, ?_, σ.apply_symm_apply k⟩)
        · rw [Finset.mem_filter] at hi ⊢
          exact ⟨Finset.mem_univ _, by simpa [assign, Fin.ext_iff] using hi.2⟩
        · rw [Finset.mem_filter] at hk ⊢
          exact ⟨Finset.mem_univ _, by simp [assign, hk.2]⟩
      rw [hcard, card_canonicalBalancedBasis_fiber hd j]
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl

lemma isBalancedRepeatedBasis_canonical (𝕜 : Type*) [RCLike 𝕜] {d N : ℕ} (hd : 0 < d) :
    IsBalancedRepeatedBasis (canonicalBalancedBasis 𝕜 d N hd) :=
  (isBalancedRepeatedBasis_iff_orbit hd).mpr
    ⟨LinearIsometryEquiv.refl 𝕜 _, Equiv.refl _, fun _ ↦ 1,
      fun _ ↦ norm_one, fun i ↦ by simp⟩

lemma isUnitConfig_of_isBalancedRepeatedBasis {𝕜 : Type*} [RCLike 𝕜] {d N : ℕ}
    {X : Fin N → EuclideanSpace 𝕜 (Fin d)} (hX : IsBalancedRepeatedBasis X) :
    IsUnitConfig X := by
  rcases hX with ⟨e, assign, phase, hphase, hval, _⟩
  intro i
  rw [hval i, norm_smul, hphase i, one_mul, e.orthonormal.1]

/-- Every balanced repeated orthonormal basis has energy `F_p(X) = B(d, N)` at every `p > 0`. -/
theorem framePotential_of_isBalancedRepeatedBasis {𝕜 : Type*} [RCLike 𝕜] {d N : ℕ} (hd : 0 < d)
    {p : ℝ} (hp : 0 < p) {X : Fin N → EuclideanSpace 𝕜 (Fin d)}
    (hX : IsBalancedRepeatedBasis X) :
    framePotential p X = balancedEnergy d N := by
  rcases hX with ⟨e, assign, phase, hphase, hval, hbal⟩
  have hterm : ∀ i j : Fin N,
      ‖@inner 𝕜 _ _ (X i) (X j)‖ ^ p = if assign i = assign j then (1 : ℝ) else 0 := by
    intro i j
    rw [hval i, hval j, inner_smul_left, inner_smul_right, norm_mul, norm_mul,
      RCLike.norm_conj, hphase i, hphase j, one_mul, one_mul]
    by_cases hij : assign i = assign j
    · rw [hij, orthonormal_iff_ite.mp e.orthonormal]
      simp [Real.one_rpow]
    · rw [orthonormal_iff_ite.mp e.orthonormal]
      simp [hij, Real.zero_rpow hp.ne']
  unfold framePotential
  simp_rw [hterm]
  let m : Fin d → ℕ := fun c ↦ (Finset.univ.filter fun i : Fin N ↦ assign i = c).card
  have hsum_nat :
      (∑ i : Fin N, ∑ j : Fin N, (if assign i = assign j then (1 : ℝ) else 0)) =
      ∑ c : Fin d, ((m c : ℕ) : ℝ) ^ 2 := by
    have h1 : ∀ i : Fin N,
        (∑ j : Fin N, if assign i = assign j then (1 : ℝ) else 0) = (m (assign i) : ℝ) := by
      intro i
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      dsimp only [m]
      congr 1; ext j; simp [eq_comm]
    simp_rw [h1]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin N))) (t := (Finset.univ : Finset (Fin d)))
      (g := assign) (fun _ _ ↦ Finset.mem_univ _) (fun i ↦ (m (assign i) : ℝ))
    rw [← hfib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_congr rfl (fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2])]
    rw [Finset.sum_const, nsmul_eq_mul]
    change ((m c : ℕ) : ℝ) * ((m c : ℕ) : ℝ) = ((m c : ℕ) : ℝ) ^ 2
    ring
  rw [hsum_nat]
  let Sh : Finset (Fin d) := Finset.univ.filter fun c : Fin d ↦ m c = N / d + 1
  let Sl : Finset (Fin d) := Finset.univ.filter fun c : Fin d ↦ m c = N / d
  have hdisj : Disjoint Sh Sl := by
    rw [Finset.disjoint_left]
    intro c h1 h2
    have hm1 := (Finset.mem_filter.mp h1).2
    have hm2 := (Finset.mem_filter.mp h2).2
    omega
  have hunion : Sh ∪ Sl = Finset.univ := by
    ext c
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Sh, Sl, m]
    exact (hbal c).symm
  have hSh : Sh.card = N % d := card_high_multiplicity_eq_mod hd assign hbal
  have hSl : Sl.card = d - N % d := by
    have htot := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, hSh] at htot
    omega
  rw [← hunion, Finset.sum_union hdisj]
  have h1 : ∑ c ∈ Sh, ((m c : ℕ) : ℝ) ^ 2 = ((N % d : ℕ) : ℝ) * (((N / d + 1 : ℕ) : ℝ) ^ 2) := by
    rw [Finset.sum_congr rfl fun c hc ↦ by rw [(Finset.mem_filter.mp hc).2]]
    rw [Finset.sum_const, nsmul_eq_mul, hSh]
  have h2 : ∑ c ∈ Sl, ((m c : ℕ) : ℝ) ^ 2 = ((d - N % d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) ^ 2) := by
    rw [Finset.sum_congr rfl fun c hc ↦ by rw [(Finset.mem_filter.mp hc).2]]
    rw [Finset.sum_const, nsmul_eq_mul, hSl]
  rw [h1, h2]
  unfold balancedEnergy balancedEnergyNat
  push_cast
  ring

/-! ### Monotonicity and continuity of `p ↦ F_p(X)` -/

lemma framePotential_antitoneOn {𝕜 : Type*} [RCLike 𝕜] {d N : ℕ}
    {X : Fin N → EuclideanSpace 𝕜 (Fin d)} (hX : IsUnitConfig X) :
    AntitoneOn (fun p : ℝ ↦ framePotential p X) (Set.Ioi 0) := by
  intro p hp q hq hpq
  unfold framePotential
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have h0 : 0 ≤ ‖@inner 𝕜 _ _ (X i) (X j)‖ := norm_nonneg _
  have h1 : ‖@inner 𝕜 _ _ (X i) (X j)‖ ≤ 1 := norm_inner_le_one (hX i) (hX j)
  rcases eq_or_lt_of_le h0 with hz | hpos
  · rw [← hz, Real.zero_rpow (ne_of_gt hp), Real.zero_rpow (ne_of_gt hq)]
  · exact Real.rpow_le_rpow_of_exponent_ge hpos h1 hpq

lemma framePotential_continuousOn {𝕜 : Type*} [RCLike 𝕜] {d N : ℕ}
    (X : Fin N → EuclideanSpace 𝕜 (Fin d)) :
    ContinuousOn (fun p : ℝ ↦ framePotential p X) (Set.Ioi 0) := by
  unfold framePotential
  refine continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦ ?_
  set c : ℝ := ‖@inner 𝕜 _ _ (X i) (X j)‖
  by_cases hc : c = 0
  · refine (continuousOn_const (c := (0 : ℝ))).congr fun p hp ↦ ?_
    rw [hc, Real.zero_rpow (ne_of_gt hp)]
  · exact (continuousOn_const.rpow continuousOn_id fun p _ ↦ Or.inl hc)

/-! ### Target Theorem Statements (proved in `Competitor.lean` and `Main.lean`) -/

/-- **Repeated-basis optimality near exponent `2`** (first part of the main theorem): for `d ≥ 2`,
`0 < p < 2`, and `(2 - p) N ≥ 32768 d⁴`, every unit configuration `X` in `𝔽^d` satisfies
`F_p(X) ≥ B`, with equality if and only if `X` is a balanced repeated orthonormal basis
(equivalently, in the symmetry orbit of `canonicalBalancedBasis` by
`isBalancedRepeatedBasis_iff_orbit`). -/
def RepeatedBasisOptimalityNearTwoStatement (𝕜 : Type*) [RCLike 𝕜] : Prop :=
  ∀ {d N : ℕ}, 2 ≤ d → ∀ {p : ℝ}, 0 < p → p < 2 →
    (32768 : ℝ) * (d : ℝ) ^ 4 ≤ (2 - p) * (N : ℝ) →
    ∀ X : Fin N → EuclideanSpace 𝕜 (Fin d), IsUnitConfig X →
      balancedEnergy d N ≤ framePotential p X ∧
      (framePotential p X = balancedEnergy d N ↔ IsBalancedRepeatedBasis X)

/-- **Simplex–basis tight-frame competitor** (second part of the main theorem, real form): for
`d ≥ 2`, `0 < r < d`, `k ≥ r`, `N = k d + r`, `0 < p < 2`, and
`(2 - p) N ≤ (d - r) / (4 d (d + 1))`, there exists a real unit configuration `X` in `ℝ^d`
with `F_p(X) ≤ B - Δ / 2`. -/
def SimplexTightFrameCompetitorStatement : Prop :=
  ∀ {d k r : ℕ}, 2 ≤ d → 0 < r → r < d → r ≤ k →
    ∀ {p : ℝ}, 0 < p → p < 2 →
      let N : ℕ := k * d + r
      (2 - p) * (N : ℝ) ≤ ((d - r : ℕ) : ℝ) / (4 * (d : ℝ) * ((d : ℝ) + 1)) →
      ∃ X : Fin N → EuclideanSpace ℝ (Fin d),
        IsUnitConfig X ∧ framePotential p X ≤ balancedEnergy d N - residueGap d N / 2

/-- **Simplex–basis tight-frame competitor over any `[RCLike 𝕜]`** (`ℝ` or `ℂ`): obtained by
isometric embedding (`embedRealConfig`) of the real competitor into `EuclideanSpace 𝕜 (Fin d)`. -/
def SimplexTightFrameCompetitorOverStatement (𝕜 : Type*) [RCLike 𝕜] : Prop :=
  ∀ {d k r : ℕ}, 2 ≤ d → 0 < r → r < d → r ≤ k →
    ∀ {p : ℝ}, 0 < p → p < 2 →
      let N : ℕ := k * d + r
      (2 - p) * (N : ℝ) ≤ ((d - r : ℕ) : ℝ) / (4 * (d : ℝ) * ((d : ℝ) + 1)) →
      ∃ X : Fin N → EuclideanSpace 𝕜 (Fin d),
        IsUnitConfig X ∧ framePotential p X ≤ balancedEnergy d N - residueGap d N / 2

/-- **Divisible-cardinality optimality** (third part of the main theorem): for `d ≥ 2`, `N ≥ d`
with `d ∣ N` (`N % d = 0`), and every `0 < p < 2`, balanced repeated orthonormal bases uniquely
minimize `F_p` in `𝔽^d`. -/
def DivisibleRepeatedBasisOptimalityStatement (𝕜 : Type*) [RCLike 𝕜] : Prop :=
  ∀ {d N : ℕ}, 2 ≤ d → d ≤ N → N % d = 0 →
    ∀ {p : ℝ}, 0 < p → p < 2 →
    ∀ X : Fin N → EuclideanSpace 𝕜 (Fin d), IsUnitConfig X →
      balancedEnergy d N ≤ framePotential p X ∧
      (framePotential p X = balancedEnergy d N ↔ IsBalancedRepeatedBasis X)

/-- **Transition interval, strict uniqueness, and two-sided rate**: for `d ≥ 2` and
`N > 16384 d⁴`:
1. `0 < p_*^𝔽(d, N) ≤ 2`, and the optimality set is the half-open initial interval
   `(0, p_*^𝔽(d, N)]` containing its positive upper endpoint.
2. For every `0 < p < p_*^𝔽(d, N)`, balanced repeated orthonormal bases are the unique minimizers
   of `F_p` (up to common isometry, ordering, and individual unit scalars).
3. When `N % d = 0`, `p_*^𝔽(d, N) = 2`.
4. Whenever `0 < N % d < d`, the transition exponent satisfies the two-sided `Θ(1 / N)` rate
   `(d - r) / (4 d (d + 1) N) < 2 - p_*^𝔽(d, N) ≤ 32768 d⁴ / N`. -/
def TransitionExponentStatement (𝕜 : Type*) [RCLike 𝕜] : Prop :=
  ∀ {d N : ℕ}, 2 ≤ d → 16384 * d ^ 4 < N →
    0 < transitionExponent 𝕜 d N ∧
    transitionExponent 𝕜 d N ≤ 2 ∧
    optimalitySet 𝕜 d N = Set.Ioc 0 (transitionExponent 𝕜 d N) ∧
    (∀ {p : ℝ}, 0 < p → p < transitionExponent 𝕜 d N →
      ∀ X : Fin N → EuclideanSpace 𝕜 (Fin d), IsUnitConfig X →
        balancedEnergy d N ≤ framePotential p X ∧
        (framePotential p X = balancedEnergy d N ↔ IsBalancedRepeatedBasis X)) ∧
    (N % d = 0 → transitionExponent 𝕜 d N = 2) ∧
    (0 < N % d →
      (((d - N % d : ℕ) : ℝ) / (4 * (d : ℝ) * ((d : ℝ) + 1) * (N : ℝ))) <
        2 - transitionExponent 𝕜 d N ∧
      2 - transitionExponent 𝕜 d N ≤ (32768 : ℝ) * (d : ℝ) ^ 4 / (N : ℝ))

/-- Field comparison: since every real unit configuration embeds isometrically into `ℂ^d`,
`p_*^ℂ(d, N) ≤ p_*^ℝ(d, N)`. -/
def ComplexLeRealTransitionStatement : Prop :=
  ∀ {d N : ℕ}, 2 ≤ d → 16384 * d ^ 4 < N →
    transitionExponent ℂ d N ≤ transitionExponent ℝ d N

/-- Complete bundled statement over both `ℝ` and `ℂ` covering near-two optimality, the real and
complex simplex–basis competitors, divisible-cardinality optimality, the optimality interval,
strict uniqueness strictly below `p_*^𝔽`, field comparison `p_*^ℂ ≤ p_*^ℝ`, and the two-sided
transition rate. -/
def RepeatedFrameMinimizersFullStatement : Prop :=
  RepeatedBasisOptimalityNearTwoStatement ℝ ∧
  RepeatedBasisOptimalityNearTwoStatement ℂ ∧
  SimplexTightFrameCompetitorStatement ∧
  SimplexTightFrameCompetitorOverStatement ℂ ∧
  DivisibleRepeatedBasisOptimalityStatement ℝ ∧
  DivisibleRepeatedBasisOptimalityStatement ℂ ∧
  TransitionExponentStatement ℝ ∧
  TransitionExponentStatement ℂ ∧
  ComplexLeRealTransitionStatement

end TruthMines.RepeatedFrameMinimizers
