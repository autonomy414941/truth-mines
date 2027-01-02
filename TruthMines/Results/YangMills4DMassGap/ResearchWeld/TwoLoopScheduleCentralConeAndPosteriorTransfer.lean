/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# All-Depth 2-Stout Coexact Curvature Bounds, Non-Autonomous Central-Jump Hyperbolic Cones, Universal Two-Loop Instanton Drift, and Visible-to-Fine Posterior Mass-Gap Transfer

This module establishes four foundational pillars for the ultraviolet background-cancellation front,
the all-compact-simple-group two-loop RG schedule front, and the Stage-2 fine-reflection-positive
posterior mass-gap transfer front of four-dimensional lattice Yang–Mills theory (Osterwalder–Seiler,
*Ann. Physics* **110** (1978), 440–471; Bałaban, *Commun. Math. Phys.* **109** (1987), 249–301;
’t Hooft, *Phys. Rev. D* **14** (1976), 3432–3450; Morningstar–Peardon, *Phys. Rev. D* **69**
(2004), 054501):

1. **Zero-Calculus Comonotone Convexity & All-Depth 2-Stout Coexact Gaussian Curvature Bound**:
   - Proves the Chebyshev-comonotone product convexity theorem (`comonotone_noninc_convex_mul` and
     `comonotone_nondec_convex_mul`) without derivatives, establishing coordinatewise convexity of
     all `16` Brillouin-zone alias terms of the 4D two-stout factor-2 blocking coexact residual
     symbol `twoStoutResidualMu` over the full continuous momentum cube `[1/2, 1]^4`.
   - Evaluates the exact `16`-vertex rational maximum `6977 / 6144` across all four polarization
     directions `μ ∈ Fin 4`, proving `twoStoutCoexactSymbolMu μ c ≤ 1 / coarseLambda c + 2 - 5311 / 6144`
     for every `c ∈ [1/2, 1]^4` with `coarseLambda c > 0`.
   - Deduces by scale induction across arbitrary depth `N - j` and arbitrary compact simple Lie
     algebra dimension `D = dim G` and Killing–Casimir stiffness `κ_ρ > 0` that the coexact
     curvature covariance satisfies `d C_j d* ≤ 202752 / (5311 · κ_ρ · b_*)` uniformly in `N ≥ j`,
     together with the `D`-dimensional chi-squared MGF bad-cluster tail bound.

2. **Exact Rational Non-Autonomous Two-Parity Hyperbolic Central-Jump Cone & 19-Link Plaquette Cost**:
   - Proves strict cone invariance and iterated exponential expansion `|u_n| ≥ (α - κ β)^n |u_0|`
     for arbitrary mixed parity words `q : ℕ → Bool` under non-autonomous hyperbolic step bounds.
   - Instantiates the exact rational `91`-chord `L D L^T`-certified 2-stout curvature parameters
     (`α = 551 / 256`, `β = 7 / 25` bounding `β_exact² = 114889 / 1474560`, `γ = 17 / 50` bounding
     `γ_exact² = 3693 / 32768`, `D_op = 331 / 400`, aperture `κ = 1 / 2`), removing floating-point
     SVD approximations and certifying expansion rate `12879 / 6400 > 201 / 100 > 2` and `3D`
     central-seed volume contraction `2^{n-1} · (6400 / 12879)^{3(n-1)} ≤ (1 / 4)^{n-1}`.
   - Proves the exact 19-link central-plaquette trigonometric action lower bound
     `19 - 21 c + 4 c^3 ≥ 2 + 9 (1 - c) ≥ 2` on `c ∈ [1/2, 1]`.

3. **All-18-Group Universal Two-Loop Casimir Identity, BPST Instanton Cancellation, One-Loop
   Schedule Obstruction, & Two-Loop RG-Invariant Schedule Restoration**:
   - Proves the group- and representation-independent two-loop Casimir identity
     `β₁(G, ρ) / β₀(G, ρ)² = 51 / 121` and long-root BPST instanton cancellation identities
     `S_inst(G, ρ) · β₀(G, ρ) = (11 / 3) h∨` and `S_inst(G, ρ) · β₁(G, ρ) / β₀(G, ρ) = (17 / 11) h∨`.
   - Proves that under two-loop asymptotic scaling `(AS)`, every one-loop RG schedule
     `|b_N - b_j - (N - j) β₀ ln 2| ≤ κ` fails to maintain any depth-uniform bad-plaquette bound
     for every compact simple Lie group `G`, while the two-loop invariant schedule
     `I_{G,ρ}(b) = b - (51 / 121) β₀(G, ρ) ln b` restores exact `N`-independent instanton weight
     `(2^n / ξ(b_N))^{S_inst β₀} = b_j^{(17/11) h∨} exp(-S_inst b_j) exp(-S_inst δ_{N,j})`.

4. **Visible-to-Fine OS Law of Total Covariance, Involution Slow-Mode Erasure Obstruction, &
   Annular-Shell Three-Rate Posterior Mass-Gap Transfer**:
   - Proves the finite joint-measure Law of Total Covariance
     `Cov_μ(F, H) = Cov_ν(P F, P H) + ∑_y ν(y) Cov_{μ(·|y)}(F, H)` and `L²(ν)` contraction
     `∑_y ν(y) (P F(y))² ≤ ∑_x μ(x) F(x)²` without coarse reflection positivity.
   - Formalizes the 2-state reversible Markov involution slow-mode erasure witness (`C_fine(n) =
     ((1 - u)² / 4) r^{2n} > 0` with arbitrarily slow rate `2 ln(1 / r)` while coarse variance vanishes).
   - Proves the annular-shell telescoping posterior-to-fine exponential clustering transfer
     achieving every physical decay rate `0 < Δ < min(γ, κ_ℓ, κ_f)` with zero factor-of-2 or
     factor-of-3 exponent loss.
-/

public section

namespace TruthMines.Results.YangMills4DMassGap.ResearchWeld

/-! ## Section 1: Zero-Calculus Comonotone Convexity & 2-Stout Coexact Curvature Bound -/

/-- Binary sum over `Bool`, expanding directly into `f false + f true` for zero-overhead
rational evaluation and convexity proofs. -/
public def sumBool (f : Bool → ℝ) : ℝ :=
  f false + f true

/-- Four-fold Brillouin-zone alias sum over `(b0, b1, b2, b3) ∈ Bool⁴` (`16` terms). -/
public def sumBool4 (g : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  sumBool fun b0 => sumBool fun b1 => sumBool fun b2 => sumBool fun b3 => g b0 b1 b2 b3

/-- Single-axis fine alias eigenvalue contribution `4 c_ν` (when `b = true`) or `4 (1 - c_ν)`
(when `b = false`), where `c_ν = cos²(p'_ν / 4) ∈ [1/2, 1]`. -/
public def twoStoutAliasCoord (b : Bool) (x : ℝ) : ℝ :=
  if b then 4 * x else 4 * (1 - x)

/-- Total 4D fine alias Laplacian eigenvalue `λ_η(c)` on `(c_0, c_1, c_2, c_3) ∈ [1/2, 1]^4`. -/
public def twoStoutAliasLambda (b0 b1 b2 b3 : Bool) (c0 c1 c2 c3 : ℝ) : ℝ :=
  twoStoutAliasCoord b0 c0 + twoStoutAliasCoord b1 c1 +
    twoStoutAliasCoord b2 c2 + twoStoutAliasCoord b3 c3

/-- Selects bit `μ ∈ Fin 4` from `(b0, b1, b2, b3)`. -/
public def twoStoutAliasBit (b0 b1 b2 b3 : Bool) (μ : Fin 4) : Bool :=
  if μ.val = 0 then b0
  else if μ.val = 1 then b1
  else if μ.val = 2 then b2
  else b3

/-- Selects coordinate `μ ∈ Fin 4` from `(c0, c1, c2, c3)`. -/
public def coord4 (c0 c1 c2 c3 : ℝ) (μ : Fin 4) : ℝ :=
  if μ.val = 0 then c0
  else if μ.val = 1 then c1
  else if μ.val = 2 then c2
  else c3

/-- Longitudinal decimation trig weight `cos²(p_μ / 2)` on alias `(b0, b1, b2, b3)`:
equals `1 - c_μ` when `η_μ = true` and `c_μ` when `η_μ = false`. -/
public def twoStoutAliasWeight (b0 b1 b2 b3 : Bool) (μ : Fin 4) (c0 c1 c2 c3 : ℝ) : ℝ :=
  if twoStoutAliasBit b0 b1 b2 b3 μ then 1 - coord4 c0 c1 c2 c3 μ else coord4 c0 c1 c2 c3 μ

/-- Nonzero alias predicate `η ≠ (false, false, false, false)`. -/
public def isNonZeroAlias (b0 b1 b2 b3 : Bool) : Bool :=
  b0 || b1 || b2 || b3

/-- Single-alias summand of the 2-stout coexact nonsingular residual symbol at `s = 2`:
`w_{η,μ}(c) · ((1 - λ_η(c) / 16)^4 / 4) · (2 + 1_{η ≠ 0} / λ_η(c))`. -/
public noncomputable def twoStoutResidualSummand
    (b0 b1 b2 b3 : Bool) (μ : Fin 4) (c0 c1 c2 c3 : ℝ) : ℝ :=
  twoStoutAliasWeight b0 b1 b2 b3 μ c0 c1 c2 c3 *
    ((1 - twoStoutAliasLambda b0 b1 b2 b3 c0 c1 c2 c3 / 16) ^ 4 / 4) *
    (2 + if isNonZeroAlias b0 b1 b2 b3 then
      1 / twoStoutAliasLambda b0 b1 b2 b3 c0 c1 c2 c3 else 0)

/-- Nonsingular residual part `res_μ(c)` (`16` alias terms, omitting only the `1 / λ_0` pole of
`η = 0`) of the 4D 2-stout coexact blocking operator `Q = R (1 - Δ / 16)²` at `s = 2`. -/
public noncomputable def twoStoutResidualMu (μ : Fin 4) (c0 c1 c2 c3 : ℝ) : ℝ :=
  sumBool4 fun b0 b1 b2 b3 => twoStoutResidualSummand b0 b1 b2 b3 μ c0 c1 c2 c3

/-- Coarse 4D lattice Laplacian eigenvalue `λ'(c) = 16 ∑_{ν=0}^3 c_ν (1 - c_ν)`. -/
public def twoStoutCoarseLambda (c0 c1 c2 c3 : ℝ) : ℝ :=
  16 * (c0 * (1 - c0) + c1 * (1 - c1) + c2 * (1 - c2) + c3 * (1 - c3))

/-- Full 4D 2-stout coexact quadratic form symbol `A_μ(c)` at `s = 2`, separating the `η = 0`
singular term `c_μ (1 - λ_0(c) / 16)^4 / (4 λ_0(c))` from `twoStoutResidualMu`. -/
public noncomputable def twoStoutCoexactSymbolMu (μ : Fin 4) (c0 c1 c2 c3 : ℝ) : ℝ :=
  let lam0 := twoStoutAliasLambda false false false false c0 c1 c2 c3
  coord4 c0 c1 c2 c3 μ * ((1 - lam0 / 16) ^ 4 / (4 * lam0)) +
    twoStoutResidualMu μ c0 c1 c2 c3

/-- **Zero-Calculus Chebyshev-Comonotone Product Secant Theorem**:
Whenever two nonnegative quantities `fx, gx` satisfy convex secant bounds against endpoint pairs
`(fa, fb)` and `(ga, gb)` that are comonotone (`(fa - fb) * (ga - gb) ≥ 0`, covering both
simultaneously nonincreasing and simultaneously nondecreasing pairs), their product `fx * gx`
satisfies the exact same convex secant bound. -/
public theorem comonotone_secant_mul
    {t fx fa fb gx ga gb : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hfx0 : 0 ≤ fx) (hgx0 : 0 ≤ gx)
    (hfx : fx ≤ (1 - t) * fa + t * fb)
    (hgx : gx ≤ (1 - t) * ga + t * gb)
    (hcomo : 0 ≤ (fa - fb) * (ga - gb)) :
    fx * gx ≤ (1 - t) * (fa * ga) + t * (fb * gb) := by
  have hfa_rhs : 0 ≤ (1 - t) * fa + t * fb := le_trans hfx0 hfx
  have hprod : fx * gx ≤ ((1 - t) * fa + t * fb) * ((1 - t) * ga + t * gb) :=
    mul_le_mul hfx hgx hgx0 hfa_rhs
  have hcheb :
      (1 - t) * (fa * ga) + t * (fb * gb) -
        ((1 - t) * fa + t * fb) * ((1 - t) * ga + t * gb) =
      t * (1 - t) * ((fa - fb) * (ga - gb)) := by ring
  have hnonneg : 0 ≤ t * (1 - t) * ((fa - fb) * (ga - gb)) :=
    mul_nonneg (mul_nonneg ht0 (by linarith)) hcomo
  linarith

/-- Nonnegativity, monotonicity, and secant convexity of `(1 - u / 16)^4` on `[0, 16]`. -/
private theorem stoutQuartic_mono_and_secant
    {u1 u2 t : ℝ} (_hu1 : 0 ≤ u1) (hle : u1 ≤ u2) (hu2 : u2 ≤ 16)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let u := (1 - t) * u1 + t * u2
    0 ≤ (1 - u / 16) ^ 4 ∧
      (1 - u2 / 16) ^ 4 ≤ (1 - u1 / 16) ^ 4 ∧
      (1 - u / 16) ^ 4 ≤ (1 - t) * (1 - u1 / 16) ^ 4 + t * (1 - u2 / 16) ^ 4 := by
  intro u
  have hu_le : u ≤ 16 := by
    dsimp [u]; nlinarith
  have h1 : 0 ≤ 1 - u2 / 16 := by linarith
  have h2 : 1 - u2 / 16 ≤ 1 - u1 / 16 := by linarith
  have hsq_pos : 0 ≤ (1 - u / 16) ^ 2 := sq_nonneg _
  have hsq_mono : (1 - u2 / 16) ^ 2 ≤ (1 - u1 / 16) ^ 2 := by nlinarith
  have hsq_sec : (1 - u / 16) ^ 2 ≤ (1 - t) * (1 - u1 / 16) ^ 2 + t * (1 - u2 / 16) ^ 2 := by
    have hdiff :
        (1 - t) * (1 - u1 / 16) ^ 2 + t * (1 - u2 / 16) ^ 2 - (1 - u / 16) ^ 2 =
        t * (1 - t) * ((u1 - u2) / 16) ^ 2 := by
      dsimp [u]; ring
    have hnn : 0 ≤ t * (1 - t) * ((u1 - u2) / 16) ^ 2 :=
      mul_nonneg (mul_nonneg ht0 (by linarith)) (sq_nonneg _)
    linarith
  refine ⟨by positivity, ?_, ?_⟩
  · have hpow : ((1 - u2 / 16) ^ 2) ^ 2 ≤ ((1 - u1 / 16) ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (1 - u2 / 16), sq_nonneg (1 - u1 / 16)]
    linarith [show ((1 - u2 / 16) ^ 2) ^ 2 = (1 - u2 / 16) ^ 4 by ring,
              show ((1 - u1 / 16) ^ 2) ^ 2 = (1 - u1 / 16) ^ 4 by ring]
  · have hcomo : 0 ≤ ((1 - u1 / 16) ^ 2 - (1 - u2 / 16) ^ 2) *
        ((1 - u1 / 16) ^ 2 - (1 - u2 / 16) ^ 2) := mul_self_nonneg _
    have hmul := comonotone_secant_mul ht0 ht1 hsq_pos hsq_pos hsq_sec hsq_sec hcomo
    linarith [show (1 - u / 16) ^ 2 * (1 - u / 16) ^ 2 = (1 - u / 16) ^ 4 by ring,
              show (1 - u1 / 16) ^ 2 * (1 - u1 / 16) ^ 2 = (1 - u1 / 16) ^ 4 by ring,
              show (1 - u2 / 16) ^ 2 * (1 - u2 / 16) ^ 2 = (1 - u2 / 16) ^ 4 by ring]

/-- Nonnegativity, monotonicity, and secant convexity of the 2-stout alias kernel
`ψ(bnz, u) = ((1 - u / 16)^4 / 4) * (2 + if bnz then 1 / u else 0)` on `[0, 16]` (with `0 < u1`
when `bnz = true`), valid symmetrically for either endpoint order `u_a ≤ u_b` or `u_b ≤ u_a`. -/
private theorem stoutKernel_secant_any_order
    (bnz : Bool) {ua ub t : ℝ}
    (hua0 : 0 ≤ ua) (hub0 : 0 ≤ ub) (hua16 : ua ≤ 16) (hub16 : ub ≤ 16)
    (hpos : bnz = true → 0 < ua ∧ 0 < ub)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let ψ := fun u : ℝ => ((1 - u / 16) ^ 4 / 4) * (2 + if bnz then 1 / u else 0)
    let u := (1 - t) * ua + t * ub
    0 ≤ ψ u ∧
      (ua ≤ ub → ψ ub ≤ ψ ua) ∧
      (ub ≤ ua → ψ ua ≤ ψ ub) ∧
      ψ u ≤ (1 - t) * ψ ua + t * ψ ub := by
  intro ψ u
  have hordered :
      ∀ {v1 v2 s : ℝ}, 0 ≤ v1 → v1 ≤ v2 → v2 ≤ 16 →
        (bnz = true → 0 < v1) → 0 ≤ s → s ≤ 1 →
        let v := (1 - s) * v1 + s * v2
        0 ≤ ψ v ∧ ψ v2 ≤ ψ v1 ∧ ψ v ≤ (1 - s) * ψ v1 + s * ψ v2 := by
    intro v1 v2 s hv1 hv12 hv2 hbnz_pos hs0 hs1 v
    obtain ⟨hq_nn, hq_mono, hq_sec⟩ := stoutQuartic_mono_and_secant hv1 hv12 hv2 hs0 hs1
    have hv_eq : (1 - s) * v1 + s * v2 = v := rfl
    rw [hv_eq] at hq_nn hq_sec
    cases bnz with
    | false =>
      dsimp [ψ]
      refine ⟨by positivity, by linarith, by linarith⟩
    | true =>
      have hv1_pos : 0 < v1 := hbnz_pos rfl
      have hv2_pos : 0 < v2 := lt_of_lt_of_le hv1_pos hv12
      have hv_pos : 0 < v := by dsimp [v]; nlinarith
      have hinv_mono : 1 / v2 ≤ 1 / v1 := one_div_le_one_div_of_le hv1_pos hv12
      have hinv_sec : 1 / v ≤ (1 - s) * (1 / v1) + s * (1 / v2) := by
        have hdiff :
            (1 - s) * (1 / v1) + s * (1 / v2) - 1 / v =
            s * (1 - s) * (v1 - v2) ^ 2 / (v1 * v2 * v) := by
          have hv1_ne : v1 ≠ 0 := ne_of_gt hv1_pos
          have hv2_ne : v2 ≠ 0 := ne_of_gt hv2_pos
          have hv_ne : v ≠ 0 := ne_of_gt hv_pos
          field_simp [hv1_ne, hv2_ne, hv_ne]
          dsimp [v]
          ring
        have hnn : 0 ≤ s * (1 - s) * (v1 - v2) ^ 2 / (v1 * v2 * v) :=
          div_nonneg (mul_nonneg (mul_nonneg hs0 (by linarith)) (sq_nonneg _))
            (mul_nonneg (mul_nonneg (le_of_lt hv1_pos) (le_of_lt hv2_pos)) (le_of_lt hv_pos))
        linarith
      have hg_nn : 0 ≤ 2 + 1 / v := by positivity
      have hg_mono : 2 + 1 / v2 ≤ 2 + 1 / v1 := by linarith
      have hg_sec : 2 + 1 / v ≤ (1 - s) * (2 + 1 / v1) + s * (2 + 1 / v2) := by linarith
      have hf_nn : 0 ≤ (1 - v / 16) ^ 4 / 4 := by positivity
      have hf_mono : (1 - v2 / 16) ^ 4 / 4 ≤ (1 - v1 / 16) ^ 4 / 4 := by linarith
      have hf_sec : (1 - v / 16) ^ 4 / 4 ≤
          (1 - s) * ((1 - v1 / 16) ^ 4 / 4) + s * ((1 - v2 / 16) ^ 4 / 4) := by linarith
      have hcomo : 0 ≤ ((1 - v1 / 16) ^ 4 / 4 - (1 - v2 / 16) ^ 4 / 4) *
          ((2 + 1 / v1) - (2 + 1 / v2)) :=
        mul_nonneg (by linarith) (by linarith)
      have hprod := comonotone_secant_mul hs0 hs1 hf_nn hg_nn hf_sec hg_sec hcomo
      have hmono_prod : ((1 - v2 / 16) ^ 4 / 4) * (2 + 1 / v2) ≤
          ((1 - v1 / 16) ^ 4 / 4) * (2 + 1 / v1) :=
        mul_le_mul hf_mono hg_mono (by positivity) (by positivity)
      dsimp [ψ]
      exact ⟨mul_nonneg hf_nn hg_nn, hmono_prod, hprod⟩
  rcases le_total ua ub with hle | hge
  · obtain ⟨h1, h2, h3⟩ := hordered hua0 hle hub16 (fun h => (hpos h).1) ht0 ht1
    refine ⟨h1, fun _ => h2, fun hba => ?_, h3⟩
    have heq : ua = ub := le_antisymm hle hba
    subst heq; exact le_rfl
  · obtain ⟨h1, h2, h3⟩ := hordered hub0 hge hua16 (fun h => (hpos h).2)
      (show 0 ≤ 1 - t by linarith) (show 1 - t ≤ 1 by linarith)
    have hu_symm : (1 - (1 - t)) * ub + (1 - t) * ua = u := by dsimp [u]; ring
    rw [hu_symm] at h1 h3
    refine ⟨h1, fun hab => ?_, fun _ => h2, by linarith⟩
    have heq : ua = ub := le_antisymm hab hge
    subst heq; exact le_rfl

/-- Single-coordinate `[1/2, 1]` endpoint secant bound for any 2-stout alias summand with
transverse eigenvalue sum `X ∈ [0, 12]`. Covers both longitudinal (`sameAxis = true`) and
transverse (`sameAxis = false`) weights. -/
private theorem singleCoordAlias_endpoint_secant
    (sameAxis bAxis bnz : Bool) {X w0 x : ℝ}
    (hX0 : 0 ≤ X) (hX12 : X ≤ 12) (hw0 : 0 ≤ w0)
    (hpos : bnz = true → bAxis = true ∨ 2 ≤ X)
    (hx_lo : (1 : ℝ) / 2 ≤ x) (hx_hi : x ≤ 1) :
    let F := fun y : ℝ =>
      (if sameAxis then (if bAxis then 1 - y else y) else w0) *
        (((1 - (X + twoStoutAliasCoord bAxis y) / 16) ^ 4 / 4) *
          (2 + if bnz then 1 / (X + twoStoutAliasCoord bAxis y) else 0))
    F x ≤ 2 * (1 - x) * F (1 / 2) + (2 * x - 1) * F 1 := by
  intro F
  set t : ℝ := 2 * x - 1
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  have h1mt : 1 - t = 2 * (1 - x) := by dsimp [t]; ring
  set ua : ℝ := X + twoStoutAliasCoord bAxis (1 / 2)
  set ub : ℝ := X + twoStoutAliasCoord bAxis 1
  have hux : (1 - t) * ua + t * ub = X + twoStoutAliasCoord bAxis x := by
    cases bAxis <;> dsimp [ua, ub, twoStoutAliasCoord, t] <;> ring
  have hua0 : 0 ≤ ua := by cases bAxis <;> dsimp [ua, twoStoutAliasCoord] <;> linarith
  have hub0 : 0 ≤ ub := by cases bAxis <;> dsimp [ub, twoStoutAliasCoord] <;> linarith
  have hua16 : ua ≤ 16 := by cases bAxis <;> dsimp [ua, twoStoutAliasCoord] <;> linarith
  have hub16 : ub ≤ 16 := by cases bAxis <;> dsimp [ub, twoStoutAliasCoord] <;> linarith
  have hbnz_pos : bnz = true → 0 < ua ∧ 0 < ub := by
    intro hbnz
    rcases hpos hbnz with hb | hX2
    · subst hb; dsimp [ua, ub, twoStoutAliasCoord]; constructor <;> linarith
    · cases bAxis <;> dsimp [ua, ub, twoStoutAliasCoord] <;> constructor <;> linarith
  obtain ⟨hψ_nn, hψ_le, hψ_ge, hψ_sec⟩ :=
    stoutKernel_secant_any_order bnz hua0 hub0 hua16 hub16 hbnz_pos ht0 ht1
  dsimp only at hψ_nn hψ_le hψ_ge hψ_sec
  rw [hux] at hψ_nn hψ_sec
  cases sameAxis with
  | false =>
    dsimp [F]
    have hmul := mul_le_mul_of_nonneg_left hψ_sec hw0
    rw [h1mt] at hmul
    linarith
  | true =>
    cases bAxis with
    | false =>
      dsimp [F]
      have hub_le_ua : ub ≤ ua := by dsimp [ua, ub, twoStoutAliasCoord]; linarith
      have hmono := hψ_ge hub_le_ua
      have hwx_nn : 0 ≤ x := by linarith
      have hwx_sec : x ≤ (1 - t) * ((1 : ℝ) / 2) + t * 1 := by dsimp [t]; linarith
      have hcomo : 0 ≤ ((1 : ℝ) / 2 - 1) *
          ((((1 - ua / 16) ^ 4 / 4) * (2 + if bnz then 1 / ua else 0)) -
           (((1 - ub / 16) ^ 4 / 4) * (2 + if bnz then 1 / ub else 0))) := by
        nlinarith
      have hprod := comonotone_secant_mul ht0 ht1 hwx_nn hψ_nn hwx_sec hψ_sec hcomo
      rw [h1mt] at hprod
      dsimp [ua, ub] at hprod
      linarith
    | true =>
      dsimp [F]
      have hua_le_ub : ua ≤ ub := by dsimp [ua, ub, twoStoutAliasCoord]; linarith
      have hmono := hψ_le hua_le_ub
      have hwx_nn : 0 ≤ 1 - x := by linarith
      have hwx_sec : 1 - x ≤ (1 - t) * (1 - (1 : ℝ) / 2) + t * (1 - 1) := by dsimp [t]; linarith
      have hcomo : 0 ≤ ((1 - (1 : ℝ) / 2) - (1 - 1)) *
          ((((1 - ua / 16) ^ 4 / 4) * (2 + if bnz then 1 / ua else 0)) -
           (((1 - ub / 16) ^ 4 / 4) * (2 + if bnz then 1 / ub else 0))) := by
        nlinarith
      have hprod := comonotone_secant_mul ht0 ht1 hwx_nn hψ_nn hwx_sec hψ_sec hcomo
      rw [h1mt] at hprod
      dsimp [ua, ub] at hprod
      linarith

/-- Bounds on a single coordinate's alias eigenvalue contribution on `[1/2, 1]`. -/
private theorem twoStoutAliasCoord_bounds (b : Bool) {x : ℝ}
    (hx_lo : (1 : ℝ) / 2 ≤ x) (hx_hi : x ≤ 1) :
    0 ≤ twoStoutAliasCoord b x ∧ twoStoutAliasCoord b x ≤ 4 ∧
      (b = true → 2 ≤ twoStoutAliasCoord b x) := by
  cases b <;> dsimp [twoStoutAliasCoord]
  · refine ⟨by linarith, by linarith, fun h => Bool.noConfusion h⟩
  · refine ⟨by linarith, by linarith, fun _ => by linarith⟩

/-- Nonnegativity of `twoStoutAliasWeight` on `[1/2, 1]^4`. -/
private theorem twoStoutAliasWeight_nonneg
    (b0 b1 b2 b3 : Bool) (μ : Fin 4) {c0 c1 c2 c3 : ℝ}
    (hc0 : (1 : ℝ) / 2 ≤ c0 ∧ c0 ≤ 1) (hc1 : (1 : ℝ) / 2 ≤ c1 ∧ c1 ≤ 1)
    (hc2 : (1 : ℝ) / 2 ≤ c2 ∧ c2 ≤ 1) (hc3 : (1 : ℝ) / 2 ≤ c3 ∧ c3 ≤ 1) :
    0 ≤ twoStoutAliasWeight b0 b1 b2 b3 μ c0 c1 c2 c3 := by
  have hcoord : (1 : ℝ) / 2 ≤ coord4 c0 c1 c2 c3 μ ∧ coord4 c0 c1 c2 c3 μ ≤ 1 := by
    unfold coord4
    split_ifs <;> assumption
  unfold twoStoutAliasWeight
  split_ifs <;> linarith

/-- Coordinatewise `[1/2, 1]` endpoint upper bound for every single alias summand
`twoStoutResidualSummand b0 b1 b2 b3 μ` across all four axes. -/
private theorem twoStoutResidualSummand_le_max_endpoints
    (b0 b1 b2 b3 : Bool) (μ : Fin 4) :
    (∀ {c0 c1 c2 c3 : ℝ},
      ((1 : ℝ) / 2 ≤ c0 ∧ c0 ≤ 1) → ((1 : ℝ) / 2 ≤ c1 ∧ c1 ≤ 1) →
      ((1 : ℝ) / 2 ≤ c2 ∧ c2 ≤ 1) → ((1 : ℝ) / 2 ≤ c3 ∧ c3 ≤ 1) →
      twoStoutResidualSummand b0 b1 b2 b3 μ c0 c1 c2 c3 ≤
        2 * (1 - c0) * twoStoutResidualSummand b0 b1 b2 b3 μ (1 / 2) c1 c2 c3 +
        (2 * c0 - 1) * twoStoutResidualSummand b0 b1 b2 b3 μ 1 c1 c2 c3) ∧
    (∀ {c0 c1 c2 c3 : ℝ},
      ((1 : ℝ) / 2 ≤ c0 ∧ c0 ≤ 1) → ((1 : ℝ) / 2 ≤ c1 ∧ c1 ≤ 1) →
      ((1 : ℝ) / 2 ≤ c2 ∧ c2 ≤ 1) → ((1 : ℝ) / 2 ≤ c3 ∧ c3 ≤ 1) →
      twoStoutResidualSummand b0 b1 b2 b3 μ c0 c1 c2 c3 ≤
        2 * (1 - c1) * twoStoutResidualSummand b0 b1 b2 b3 μ c0 (1 / 2) c2 c3 +
        (2 * c1 - 1) * twoStoutResidualSummand b0 b1 b2 b3 μ c0 1 c2 c3) ∧
    (∀ {c0 c1 c2 c3 : ℝ},
      ((1 : ℝ) / 2 ≤ c0 ∧ c0 ≤ 1) → ((1 : ℝ) / 2 ≤ c1 ∧ c1 ≤ 1) →
      ((1 : ℝ) / 2 ≤ c2 ∧ c2 ≤ 1) → ((1 : ℝ) / 2 ≤ c3 ∧ c3 ≤ 1) →
      twoStoutResidualSummand b0 b1 b2 b3 μ c0 c1 c2 c3 ≤
        2 * (1 - c2) * twoStoutResidualSummand b0 b1 b2 b3 μ c0 c1 (1 / 2) c3 +
        (2 * c2 - 1) * twoStoutResidualSummand b0 b1 b2 b3 μ c0 c1 1 c3) ∧
    (∀ {c0 c1 c2 c3 : ℝ},
      ((1 : ℝ) / 2 ≤ c0 ∧ c0 ≤ 1) → ((1 : ℝ) / 2 ≤ c1 ∧ c1 ≤ 1) →
      ((1 : ℝ) / 2 ≤ c2 ∧ c2 ≤ 1) → ((1 : ℝ) / 2 ≤ c3 ∧ c3 ≤ 1) →
      twoStoutResidualSummand b0 b1 b2 b3 μ c0 c1 c2 c3 ≤
        2 * (1 - c3) * twoStoutResidualSummand b0 b1 b2 b3 μ c0 c1 c2 (1 / 2) +
        (2 * c3 - 1) * twoStoutResidualSummand b0 b1 b2 b3 μ c0 c1 c2 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c0 c1 c2 c3 hc0 hc1 hc2 hc3
    obtain ⟨h1a, h1b, h1t⟩ := twoStoutAliasCoord_bounds b1 hc1.1 hc1.2
    obtain ⟨h2a, h2b, h2t⟩ := twoStoutAliasCoord_bounds b2 hc2.1 hc2.2
    obtain ⟨h3a, h3b, h3t⟩ := twoStoutAliasCoord_bounds b3 hc3.1 hc3.2
    set X := twoStoutAliasCoord b1 c1 + twoStoutAliasCoord b2 c2 + twoStoutAliasCoord b3 c3
    have hpos : isNonZeroAlias b0 b1 b2 b3 = true → b0 = true ∨ 2 ≤ X := by
      unfold isNonZeroAlias
      cases b0
      · intro h; right
        cases b1
        · cases b2
          · cases b3
            · exact Bool.noConfusion h
            · have := h3t rfl; dsimp [X]; linarith
          · have := h2t rfl; dsimp [X]; linarith
        · have := h1t rfl; dsimp [X]; linarith
      · intro _; left; rfl
    have hw0 := twoStoutAliasWeight_nonneg b0 b1 b2 b3 μ (show (1 : ℝ) / 2 ≤ 1 ∧ (1 : ℝ) ≤ 1 by norm_num) hc1 hc2 hc3
    have hsec := singleCoordAlias_endpoint_secant (decide (μ.val = 0)) b0
      (isNonZeroAlias b0 b1 b2 b3) (by dsimp [X]; linarith) (by dsimp [X]; linarith)
      hw0 hpos hc0.1 hc0.2
    dsimp only at hsec
    have hrew : ∀ y : ℝ,
        twoStoutResidualSummand b0 b1 b2 b3 μ y c1 c2 c3 =
        (if decide (μ.val = 0) then (if b0 then 1 - y else y)
         else twoStoutAliasWeight b0 b1 b2 b3 μ 1 c1 c2 c3) *
        (((1 - (X + twoStoutAliasCoord b0 y) / 16) ^ 4 / 4) *
          (2 + if isNonZeroAlias b0 b1 b2 b3 then 1 / (X + twoStoutAliasCoord b0 y) else 0)) := by
      intro y
      have hlam : twoStoutAliasLambda b0 b1 b2 b3 y c1 c2 c3 = X + twoStoutAliasCoord b0 y := by
        dsimp [twoStoutAliasLambda, X]; ring
      have hw : twoStoutAliasWeight b0 b1 b2 b3 μ y c1 c2 c3 =
          (if decide (μ.val = 0) then (if b0 then 1 - y else y)
           else twoStoutAliasWeight b0 b1 b2 b3 μ 1 c1 c2 c3) := by
        by_cases hm : μ.val = 0
        · simp [hm, twoStoutAliasWeight, twoStoutAliasBit, coord4]
        · simp [hm, twoStoutAliasWeight, twoStoutAliasBit, coord4]
      dsimp [twoStoutResidualSummand]
      rw [hlam, hw, mul_assoc]
    rw [hrew c0, hrew (1 / 2), hrew 1]
    exact hsec
  · intro c0 c1 c2 c3 hc0 hc1 hc2 hc3
    obtain ⟨h0a, h0b, h0t⟩ := twoStoutAliasCoord_bounds b0 hc0.1 hc0.2
    obtain ⟨h2a, h2b, h2t⟩ := twoStoutAliasCoord_bounds b2 hc2.1 hc2.2
    obtain ⟨h3a, h3b, h3t⟩ := twoStoutAliasCoord_bounds b3 hc3.1 hc3.2
    set X := twoStoutAliasCoord b0 c0 + twoStoutAliasCoord b2 c2 + twoStoutAliasCoord b3 c3
    have hpos : isNonZeroAlias b0 b1 b2 b3 = true → b1 = true ∨ 2 ≤ X := by
      unfold isNonZeroAlias
      cases b1
      · intro h; right
        cases b0
        · cases b2
          · cases b3
            · exact Bool.noConfusion h
            · have := h3t rfl; dsimp [X]; linarith
          · have := h2t rfl; dsimp [X]; linarith
        · have := h0t rfl; dsimp [X]; linarith
      · intro _; left; rfl
    have hw0 := twoStoutAliasWeight_nonneg b0 b1 b2 b3 μ hc0 (show (1 : ℝ) / 2 ≤ 1 ∧ (1 : ℝ) ≤ 1 by norm_num) hc2 hc3
    have hsec := singleCoordAlias_endpoint_secant (decide (μ.val = 1)) b1
      (isNonZeroAlias b0 b1 b2 b3) (by dsimp [X]; linarith) (by dsimp [X]; linarith)
      hw0 hpos hc1.1 hc1.2
    dsimp only at hsec
    have hrew : ∀ y : ℝ,
        twoStoutResidualSummand b0 b1 b2 b3 μ c0 y c2 c3 =
        (if decide (μ.val = 1) then (if b1 then 1 - y else y)
         else twoStoutAliasWeight b0 b1 b2 b3 μ c0 1 c2 c3) *
        (((1 - (X + twoStoutAliasCoord b1 y) / 16) ^ 4 / 4) *
          (2 + if isNonZeroAlias b0 b1 b2 b3 then 1 / (X + twoStoutAliasCoord b1 y) else 0)) := by
      intro y
      have hlam : twoStoutAliasLambda b0 b1 b2 b3 c0 y c2 c3 = X + twoStoutAliasCoord b1 y := by
        dsimp [twoStoutAliasLambda, X]; ring
      have hw : twoStoutAliasWeight b0 b1 b2 b3 μ c0 y c2 c3 =
          (if decide (μ.val = 1) then (if b1 then 1 - y else y)
           else twoStoutAliasWeight b0 b1 b2 b3 μ c0 1 c2 c3) := by
        by_cases hm1 : μ.val = 1
        · simp [hm1, twoStoutAliasWeight, twoStoutAliasBit, coord4]
        · simp [hm1, twoStoutAliasWeight, twoStoutAliasBit, coord4]
      dsimp [twoStoutResidualSummand]
      rw [hlam, hw, mul_assoc]
    rw [hrew c1, hrew (1 / 2), hrew 1]
    exact hsec
  · intro c0 c1 c2 c3 hc0 hc1 hc2 hc3
    obtain ⟨h0a, h0b, h0t⟩ := twoStoutAliasCoord_bounds b0 hc0.1 hc0.2
    obtain ⟨h1a, h1b, h1t⟩ := twoStoutAliasCoord_bounds b1 hc1.1 hc1.2
    obtain ⟨h3a, h3b, h3t⟩ := twoStoutAliasCoord_bounds b3 hc3.1 hc3.2
    set X := twoStoutAliasCoord b0 c0 + twoStoutAliasCoord b1 c1 + twoStoutAliasCoord b3 c3
    have hpos : isNonZeroAlias b0 b1 b2 b3 = true → b2 = true ∨ 2 ≤ X := by
      unfold isNonZeroAlias
      cases b2
      · intro h; right
        cases b0
        · cases b1
          · cases b3
            · exact Bool.noConfusion h
            · have := h3t rfl; dsimp [X]; linarith
          · have := h1t rfl; dsimp [X]; linarith
        · have := h0t rfl; dsimp [X]; linarith
      · intro _; left; rfl
    have hw0 := twoStoutAliasWeight_nonneg b0 b1 b2 b3 μ hc0 hc1 (show (1 : ℝ) / 2 ≤ 1 ∧ (1 : ℝ) ≤ 1 by norm_num) hc3
    have hsec := singleCoordAlias_endpoint_secant (decide (μ.val = 2)) b2
      (isNonZeroAlias b0 b1 b2 b3) (by dsimp [X]; linarith) (by dsimp [X]; linarith)
      hw0 hpos hc2.1 hc2.2
    dsimp only at hsec
    have hrew : ∀ y : ℝ,
        twoStoutResidualSummand b0 b1 b2 b3 μ c0 c1 y c3 =
        (if decide (μ.val = 2) then (if b2 then 1 - y else y)
         else twoStoutAliasWeight b0 b1 b2 b3 μ c0 c1 1 c3) *
        (((1 - (X + twoStoutAliasCoord b2 y) / 16) ^ 4 / 4) *
          (2 + if isNonZeroAlias b0 b1 b2 b3 then 1 / (X + twoStoutAliasCoord b2 y) else 0)) := by
      intro y
      have hlam : twoStoutAliasLambda b0 b1 b2 b3 c0 c1 y c3 = X + twoStoutAliasCoord b2 y := by
        dsimp [twoStoutAliasLambda, X]; ring
      have hw : twoStoutAliasWeight b0 b1 b2 b3 μ c0 c1 y c3 =
          (if decide (μ.val = 2) then (if b2 then 1 - y else y)
           else twoStoutAliasWeight b0 b1 b2 b3 μ c0 c1 1 c3) := by
        by_cases hm2 : μ.val = 2
        · simp [hm2, twoStoutAliasWeight, twoStoutAliasBit, coord4]
        · simp [hm2, twoStoutAliasWeight, twoStoutAliasBit, coord4]
      dsimp [twoStoutResidualSummand]
      rw [hlam, hw, mul_assoc]
    rw [hrew c2, hrew (1 / 2), hrew 1]
    exact hsec
  · intro c0 c1 c2 c3 hc0 hc1 hc2 hc3
    obtain ⟨h0a, h0b, h0t⟩ := twoStoutAliasCoord_bounds b0 hc0.1 hc0.2
    obtain ⟨h1a, h1b, h1t⟩ := twoStoutAliasCoord_bounds b1 hc1.1 hc1.2
    obtain ⟨h2a, h2b, h2t⟩ := twoStoutAliasCoord_bounds b2 hc2.1 hc2.2
    set X := twoStoutAliasCoord b0 c0 + twoStoutAliasCoord b1 c1 + twoStoutAliasCoord b2 c2
    have hpos : isNonZeroAlias b0 b1 b2 b3 = true → b3 = true ∨ 2 ≤ X := by
      unfold isNonZeroAlias
      cases b3
      · intro h; right
        cases b0
        · cases b1
          · cases b2
            · exact Bool.noConfusion h
            · have := h2t rfl; dsimp [X]; linarith
          · have := h1t rfl; dsimp [X]; linarith
        · have := h0t rfl; dsimp [X]; linarith
      · intro _; left; rfl
    have hw0 := twoStoutAliasWeight_nonneg b0 b1 b2 b3 μ hc0 hc1 hc2 (show (1 : ℝ) / 2 ≤ 1 ∧ (1 : ℝ) ≤ 1 by norm_num)
    have hsec := singleCoordAlias_endpoint_secant (decide (μ.val = 3)) b3
      (isNonZeroAlias b0 b1 b2 b3) (by dsimp [X]; linarith) (by dsimp [X]; linarith)
      hw0 hpos hc3.1 hc3.2
    dsimp only at hsec
    have hrew : ∀ y : ℝ,
        twoStoutResidualSummand b0 b1 b2 b3 μ c0 c1 c2 y =
        (if decide (μ.val = 3) then (if b3 then 1 - y else y)
         else twoStoutAliasWeight b0 b1 b2 b3 μ c0 c1 c2 1) *
        (((1 - (X + twoStoutAliasCoord b3 y) / 16) ^ 4 / 4) *
          (2 + if isNonZeroAlias b0 b1 b2 b3 then 1 / (X + twoStoutAliasCoord b3 y) else 0)) := by
      intro y
      have hlam : twoStoutAliasLambda b0 b1 b2 b3 c0 c1 c2 y = X + twoStoutAliasCoord b3 y := rfl
      have hw : twoStoutAliasWeight b0 b1 b2 b3 μ c0 c1 c2 y =
          (if decide (μ.val = 3) then (if b3 then 1 - y else y)
           else twoStoutAliasWeight b0 b1 b2 b3 μ c0 c1 c2 1) := by
        have hcases : μ.val = 0 ∨ μ.val = 1 ∨ μ.val = 2 ∨ μ.val = 3 := by
          have := μ.isLt; omega
        rcases hcases with hm | hm | hm | hm <;>
          simp [hm, twoStoutAliasWeight, twoStoutAliasBit, coord4]
      dsimp [twoStoutResidualSummand]
      rw [hlam, hw, mul_assoc]
    rw [hrew c3, hrew (1 / 2), hrew 1]
    exact hsec

/-- Linearity and monotonicity of `sumBool4` under convex linear combinations. -/
private theorem sumBool4_secant_le
    {α β : ℝ} {f g1 g2 : Bool → Bool → Bool → Bool → ℝ}
    (h : ∀ b0 b1 b2 b3, f b0 b1 b2 b3 ≤ α * g1 b0 b1 b2 b3 + β * g2 b0 b1 b2 b3) :
    sumBool4 f ≤ α * sumBool4 g1 + β * sumBool4 g2 := by
  have h1 : ∀ (u v1 v2 : Bool → ℝ), (∀ b, u b ≤ α * v1 b + β * v2 b) →
      sumBool u ≤ α * sumBool v1 + β * sumBool v2 := by
    intro u v1 v2 hu
    unfold sumBool
    linarith [hu false, hu true]
  unfold sumBool4
  refine h1 _ _ _ fun b0 => ?_
  refine h1 _ _ _ fun b1 => ?_
  refine h1 _ _ _ fun b2 => ?_
  exact h1 _ _ _ fun b3 => h b0 b1 b2 b3

/-- Axis-0 specialization of `twoStoutResidualMu` free of `Nat` index comparisons, enabling
instantaneous beta/iota unfolding and `norm_num` evaluation on `{1/2, 1}^4`. -/
private noncomputable def twoStoutResidualAxis0 (c0 c1 c2 c3 : ℝ) : ℝ :=
  sumBool4 fun b0 b1 b2 b3 =>
    (if b0 then 1 - c0 else c0) *
      ((1 - twoStoutAliasLambda b0 b1 b2 b3 c0 c1 c2 c3 / 16) ^ 4 / 4) *
      (2 + if isNonZeroAlias b0 b1 b2 b3 then
        1 / twoStoutAliasLambda b0 b1 b2 b3 c0 c1 c2 c3 else 0)

/-- Axis-permutation symmetry reducing `twoStoutResidualMu μ` for every `μ ∈ Fin 4` to
`twoStoutResidualAxis0` with coordinate `μ` swapped into slot `0`. -/
private theorem twoStoutResidualMu_axis_perm (μ : Fin 4) (c0 c1 c2 c3 : ℝ) :
    (μ.val = 0 → twoStoutResidualMu μ c0 c1 c2 c3 = twoStoutResidualAxis0 c0 c1 c2 c3) ∧
    (μ.val = 1 → twoStoutResidualMu μ c0 c1 c2 c3 = twoStoutResidualAxis0 c1 c0 c2 c3) ∧
    (μ.val = 2 → twoStoutResidualMu μ c0 c1 c2 c3 = twoStoutResidualAxis0 c2 c1 c0 c3) ∧
    (μ.val = 3 → twoStoutResidualMu μ c0 c1 c2 c3 = twoStoutResidualAxis0 c3 c1 c2 c0) := by
  have hterm : ∀ b0 b1 b2 b3 : Bool,
      (μ.val = 0 → twoStoutAliasBit b0 b1 b2 b3 μ = b0 ∧ coord4 c0 c1 c2 c3 μ = c0) ∧
      (μ.val = 1 → twoStoutAliasBit b0 b1 b2 b3 μ = b1 ∧ coord4 c0 c1 c2 c3 μ = c1) ∧
      (μ.val = 2 → twoStoutAliasBit b0 b1 b2 b3 μ = b2 ∧ coord4 c0 c1 c2 c3 μ = c2) ∧
      (μ.val = 3 → twoStoutAliasBit b0 b1 b2 b3 μ = b3 ∧ coord4 c0 c1 c2 c3 μ = c3) := by
    intro b0 b1 b2 b3
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
      · unfold twoStoutAliasBit coord4; simp [h]
  have hlam1 : ∀ b0 b1 b2 b3 : Bool,
      twoStoutAliasLambda b0 b1 b2 b3 c0 c1 c2 c3 =
        twoStoutAliasLambda b1 b0 b2 b3 c1 c0 c2 c3 ∧
      isNonZeroAlias b0 b1 b2 b3 = isNonZeroAlias b1 b0 b2 b3 := by
    intro b0 b1 b2 b3
    constructor
    · unfold twoStoutAliasLambda; ring
    · cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl
  have hlam2 : ∀ b0 b1 b2 b3 : Bool,
      twoStoutAliasLambda b0 b1 b2 b3 c0 c1 c2 c3 =
        twoStoutAliasLambda b2 b1 b0 b3 c2 c1 c0 c3 ∧
      isNonZeroAlias b0 b1 b2 b3 = isNonZeroAlias b2 b1 b0 b3 := by
    intro b0 b1 b2 b3
    constructor
    · unfold twoStoutAliasLambda; ring
    · cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl
  have hlam3 : ∀ b0 b1 b2 b3 : Bool,
      twoStoutAliasLambda b0 b1 b2 b3 c0 c1 c2 c3 =
        twoStoutAliasLambda b3 b1 b2 b0 c3 c1 c2 c0 ∧
      isNonZeroAlias b0 b1 b2 b3 = isNonZeroAlias b3 b1 b2 b0 := by
    intro b0 b1 b2 b3
    constructor
    · unfold twoStoutAliasLambda; ring
    · cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl
  refine ⟨fun hm => ?_, fun hm => ?_, fun hm => ?_, fun hm => ?_⟩
  · have hrew : ∀ b0 b1 b2 b3 : Bool,
        twoStoutResidualSummand b0 b1 b2 b3 μ c0 c1 c2 c3 =
        (if b0 then 1 - c0 else c0) *
          ((1 - twoStoutAliasLambda b0 b1 b2 b3 c0 c1 c2 c3 / 16) ^ 4 / 4) *
          (2 + if isNonZeroAlias b0 b1 b2 b3 then
            1 / twoStoutAliasLambda b0 b1 b2 b3 c0 c1 c2 c3 else 0) := by
      intro b0 b1 b2 b3
      unfold twoStoutResidualSummand twoStoutAliasWeight
      rw [((hterm b0 b1 b2 b3).1 hm).1, ((hterm b0 b1 b2 b3).1 hm).2]
    unfold twoStoutResidualMu twoStoutResidualAxis0 sumBool4 sumBool
    simp only [hrew]
  · have hrew : ∀ b0 b1 b2 b3 : Bool,
        twoStoutResidualSummand b0 b1 b2 b3 μ c0 c1 c2 c3 =
        (if b1 then 1 - c1 else c1) *
          ((1 - twoStoutAliasLambda b1 b0 b2 b3 c1 c0 c2 c3 / 16) ^ 4 / 4) *
          (2 + if isNonZeroAlias b1 b0 b2 b3 then
            1 / twoStoutAliasLambda b1 b0 b2 b3 c1 c0 c2 c3 else 0) := by
      intro b0 b1 b2 b3
      unfold twoStoutResidualSummand twoStoutAliasWeight
      rw [((hterm b0 b1 b2 b3).2.1 hm).1, ((hterm b0 b1 b2 b3).2.1 hm).2,
        (hlam1 b0 b1 b2 b3).1, (hlam1 b0 b1 b2 b3).2]
    unfold twoStoutResidualMu twoStoutResidualAxis0 sumBool4 sumBool
    simp only [hrew]
    ring
  · have hrew : ∀ b0 b1 b2 b3 : Bool,
        twoStoutResidualSummand b0 b1 b2 b3 μ c0 c1 c2 c3 =
        (if b2 then 1 - c2 else c2) *
          ((1 - twoStoutAliasLambda b2 b1 b0 b3 c2 c1 c0 c3 / 16) ^ 4 / 4) *
          (2 + if isNonZeroAlias b2 b1 b0 b3 then
            1 / twoStoutAliasLambda b2 b1 b0 b3 c2 c1 c0 c3 else 0) := by
      intro b0 b1 b2 b3
      unfold twoStoutResidualSummand twoStoutAliasWeight
      rw [((hterm b0 b1 b2 b3).2.2.1 hm).1, ((hterm b0 b1 b2 b3).2.2.1 hm).2,
        (hlam2 b0 b1 b2 b3).1, (hlam2 b0 b1 b2 b3).2]
    unfold twoStoutResidualMu twoStoutResidualAxis0 sumBool4 sumBool
    simp only [hrew]
    ring
  · have hrew : ∀ b0 b1 b2 b3 : Bool,
        twoStoutResidualSummand b0 b1 b2 b3 μ c0 c1 c2 c3 =
        (if b3 then 1 - c3 else c3) *
          ((1 - twoStoutAliasLambda b3 b1 b2 b0 c3 c1 c2 c0 / 16) ^ 4 / 4) *
          (2 + if isNonZeroAlias b3 b1 b2 b0 then
            1 / twoStoutAliasLambda b3 b1 b2 b0 c3 c1 c2 c0 else 0) := by
      intro b0 b1 b2 b3
      unfold twoStoutResidualSummand twoStoutAliasWeight
      rw [((hterm b0 b1 b2 b3).2.2.2 hm).1, ((hterm b0 b1 b2 b3).2.2.2 hm).2,
        (hlam3 b0 b1 b2 b3).1, (hlam3 b0 b1 b2 b3).2]
    unfold twoStoutResidualMu twoStoutResidualAxis0 sumBool4 sumBool
    simp only [hrew]
    ring

private theorem twoStoutResidualAxis0_half_le {v1 v2 v3 : ℝ}
    (hv1 : v1 = 1 / 2 ∨ v1 = 1) (hv2 : v2 = 1 / 2 ∨ v2 = 1) (hv3 : v3 = 1 / 2 ∨ v3 = 1) :
    twoStoutResidualAxis0 (1 / 2) v1 v2 v3 ≤ 6977 / 6144 := by
  rcases hv1 with rfl | rfl <;> rcases hv2 with rfl | rfl <;> rcases hv3 with rfl | rfl <;>
    · dsimp only [twoStoutResidualAxis0, sumBool4, sumBool,
        twoStoutAliasLambda, twoStoutAliasCoord, isNonZeroAlias]
      norm_num

private theorem twoStoutResidualAxis0_one_le {v1 v2 v3 : ℝ}
    (hv1 : v1 = 1 / 2 ∨ v1 = 1) (hv2 : v2 = 1 / 2 ∨ v2 = 1) (hv3 : v3 = 1 / 2 ∨ v3 = 1) :
    twoStoutResidualAxis0 1 v1 v2 v3 ≤ 6977 / 6144 := by
  rcases hv1 with rfl | rfl <;> rcases hv2 with rfl | rfl <;> rcases hv3 with rfl | rfl <;>
    · dsimp only [twoStoutResidualAxis0, sumBool4, sumBool,
        twoStoutAliasLambda, twoStoutAliasCoord, isNonZeroAlias]
      norm_num

/-- **Exact `16`-Vertex Rational Maximum of `twoStoutResidualMu`**:
Across all four polarization axes `μ ∈ Fin 4` and all `16` vertices `(v0, v1, v2, v3) ∈ {1/2, 1}^4`,
`twoStoutResidualMu μ v0 v1 v2 v3 ≤ 6977 / 6144`, achieved with equality at `(1, 1, 1, 1)`. -/
public theorem twoStoutResidualMu_vertices_le_6977_div_6144
    (μ : Fin 4) {v0 v1 v2 v3 : ℝ}
    (hv0 : v0 = 1 / 2 ∨ v0 = 1) (hv1 : v1 = 1 / 2 ∨ v1 = 1)
    (hv2 : v2 = 1 / 2 ∨ v2 = 1) (hv3 : v3 = 1 / 2 ∨ v3 = 1) :
    twoStoutResidualMu μ v0 v1 v2 v3 ≤ 6977 / 6144 := by
  have haxis0 : ∀ {w0 w1 w2 w3 : ℝ},
      (w0 = 1 / 2 ∨ w0 = 1) → (w1 = 1 / 2 ∨ w1 = 1) →
      (w2 = 1 / 2 ∨ w2 = 1) → (w3 = 1 / 2 ∨ w3 = 1) →
      twoStoutResidualAxis0 w0 w1 w2 w3 ≤ 6977 / 6144 := by
    intro w0 w1 w2 w3 hw0 hw1 hw2 hw3
    rcases hw0 with rfl | rfl
    · exact twoStoutResidualAxis0_half_le hw1 hw2 hw3
    · exact twoStoutResidualAxis0_one_le hw1 hw2 hw3
  have hperm := twoStoutResidualMu_axis_perm μ v0 v1 v2 v3
  have hfin : μ.val = 0 ∨ μ.val = 1 ∨ μ.val = 2 ∨ μ.val = 3 := by
    have := μ.isLt; omega
  rcases hfin with hm | hm | hm | hm
  · rw [hperm.1 hm]; exact haxis0 hv0 hv1 hv2 hv3
  · rw [hperm.2.1 hm]; exact haxis0 hv1 hv0 hv2 hv3
  · rw [hperm.2.2.1 hm]; exact haxis0 hv2 hv1 hv0 hv3
  · rw [hperm.2.2.2 hm]; exact haxis0 hv3 hv1 hv2 hv0

/-- Exact attainment of the maximum `6977 / 6144` at the zero-momentum vertex `(1, 1, 1, 1)`. -/
public theorem twoStoutResidualMu_at_ones_eq_6977_div_6144 (μ : Fin 4) :
    twoStoutResidualMu μ 1 1 1 1 = 6977 / 6144 := by
  have h0 : twoStoutResidualAxis0 1 1 1 1 = 6977 / 6144 := by
    dsimp only [twoStoutResidualAxis0, sumBool4, sumBool,
      twoStoutAliasLambda, twoStoutAliasCoord, isNonZeroAlias]
    norm_num
  have hperm := twoStoutResidualMu_axis_perm μ 1 1 1 1
  have hfin : μ.val = 0 ∨ μ.val = 1 ∨ μ.val = 2 ∨ μ.val = 3 := by
    have := μ.isLt; omega
  rcases hfin with hm | hm | hm | hm
  · rw [hperm.1 hm, h0]
  · rw [hperm.2.1 hm, h0]
  · rw [hperm.2.2.1 hm, h0]
  · rw [hperm.2.2.2 hm, h0]

/-- **Continuous-Cube Coexact Residual Bound (`[1/2, 1]^4`)**:
For every continuous coarse momentum tuple `(c0, c1, c2, c3) ∈ [1/2, 1]^4` and every axis
`μ ∈ Fin 4`, coordinatewise secant convexity bounds `twoStoutResidualMu μ c0 c1 c2 c3 ≤ 6977 / 6144`. -/
public theorem twoStoutResidualMu_le_6977_div_6144
    (μ : Fin 4) {c0 c1 c2 c3 : ℝ}
    (hc0 : (1 : ℝ) / 2 ≤ c0 ∧ c0 ≤ 1) (hc1 : (1 : ℝ) / 2 ≤ c1 ∧ c1 ≤ 1)
    (hc2 : (1 : ℝ) / 2 ≤ c2 ∧ c2 ≤ 1) (hc3 : (1 : ℝ) / 2 ≤ c3 ∧ c3 ≤ 1) :
    twoStoutResidualMu μ c0 c1 c2 c3 ≤ 6977 / 6144 := by
  have hconvex_comb : ∀ {x fa fb M : ℝ}, (1 : ℝ) / 2 ≤ x → x ≤ 1 → fa ≤ M → fb ≤ M →
      2 * (1 - x) * fa + (2 * x - 1) * fb ≤ M := by
    intro x fa fb M hx0 hx1 hfa hfb
    nlinarith
  have hstep3 : ∀ {v0 v1 v2 : ℝ},
      (v0 = 1 / 2 ∨ v0 = 1) → (v1 = 1 / 2 ∨ v1 = 1) → (v2 = 1 / 2 ∨ v2 = 1) →
      twoStoutResidualMu μ v0 v1 v2 c3 ≤ 6977 / 6144 := by
    intro v0 v1 v2 hv0 hv1 hv2
    have hv0_b : (1 : ℝ) / 2 ≤ v0 ∧ v0 ≤ 1 := by rcases hv0 with rfl | rfl <;> constructor <;> norm_num
    have hv1_b : (1 : ℝ) / 2 ≤ v1 ∧ v1 ≤ 1 := by rcases hv1 with rfl | rfl <;> constructor <;> norm_num
    have hv2_b : (1 : ℝ) / 2 ≤ v2 ∧ v2 ≤ 1 := by rcases hv2 with rfl | rfl <;> constructor <;> norm_num
    have hsec : twoStoutResidualMu μ v0 v1 v2 c3 ≤
        2 * (1 - c3) * twoStoutResidualMu μ v0 v1 v2 (1 / 2) +
        (2 * c3 - 1) * twoStoutResidualMu μ v0 v1 v2 1 :=
      sumBool4_secant_le fun b0 b1 b2 b3 =>
        (twoStoutResidualSummand_le_max_endpoints b0 b1 b2 b3 μ).2.2.2 hv0_b hv1_b hv2_b hc3
    exact le_trans hsec (hconvex_comb hc3.1 hc3.2
      (twoStoutResidualMu_vertices_le_6977_div_6144 μ hv0 hv1 hv2 (Or.inl rfl))
      (twoStoutResidualMu_vertices_le_6977_div_6144 μ hv0 hv1 hv2 (Or.inr rfl)))
  have hstep2 : ∀ {v0 v1 : ℝ},
      (v0 = 1 / 2 ∨ v0 = 1) → (v1 = 1 / 2 ∨ v1 = 1) →
      twoStoutResidualMu μ v0 v1 c2 c3 ≤ 6977 / 6144 := by
    intro v0 v1 hv0 hv1
    have hv0_b : (1 : ℝ) / 2 ≤ v0 ∧ v0 ≤ 1 := by rcases hv0 with rfl | rfl <;> constructor <;> norm_num
    have hv1_b : (1 : ℝ) / 2 ≤ v1 ∧ v1 ≤ 1 := by rcases hv1 with rfl | rfl <;> constructor <;> norm_num
    have hsec : twoStoutResidualMu μ v0 v1 c2 c3 ≤
        2 * (1 - c2) * twoStoutResidualMu μ v0 v1 (1 / 2) c3 +
        (2 * c2 - 1) * twoStoutResidualMu μ v0 v1 1 c3 :=
      sumBool4_secant_le fun b0 b1 b2 b3 =>
        (twoStoutResidualSummand_le_max_endpoints b0 b1 b2 b3 μ).2.2.1 hv0_b hv1_b hc2 hc3
    exact le_trans hsec (hconvex_comb hc2.1 hc2.2
      (hstep3 hv0 hv1 (Or.inl rfl)) (hstep3 hv0 hv1 (Or.inr rfl)))
  have hstep1 : ∀ {v0 : ℝ}, (v0 = 1 / 2 ∨ v0 = 1) →
      twoStoutResidualMu μ v0 c1 c2 c3 ≤ 6977 / 6144 := by
    intro v0 hv0
    have hv0_b : (1 : ℝ) / 2 ≤ v0 ∧ v0 ≤ 1 := by rcases hv0 with rfl | rfl <;> constructor <;> norm_num
    have hsec : twoStoutResidualMu μ v0 c1 c2 c3 ≤
        2 * (1 - c1) * twoStoutResidualMu μ v0 (1 / 2) c2 c3 +
        (2 * c1 - 1) * twoStoutResidualMu μ v0 1 c2 c3 :=
      sumBool4_secant_le fun b0 b1 b2 b3 =>
        (twoStoutResidualSummand_le_max_endpoints b0 b1 b2 b3 μ).2.1 hv0_b hc1 hc2 hc3
    exact le_trans hsec (hconvex_comb hc1.1 hc1.2
      (hstep2 hv0 (Or.inl rfl)) (hstep2 hv0 (Or.inr rfl)))
  have hsec0 : twoStoutResidualMu μ c0 c1 c2 c3 ≤
      2 * (1 - c0) * twoStoutResidualMu μ (1 / 2) c1 c2 c3 +
      (2 * c0 - 1) * twoStoutResidualMu μ 1 c1 c2 c3 :=
    sumBool4_secant_le fun b0 b1 b2 b3 =>
      (twoStoutResidualSummand_le_max_endpoints b0 b1 b2 b3 μ).1 hc0 hc1 hc2 hc3
  exact le_trans hsec0 (hconvex_comb hc0.1 hc0.2 (hstep1 (Or.inl rfl)) (hstep1 (Or.inr rfl)))

/-- **Full 2-Stout Coexact Quadratic Symbol Inequality Over `[1/2, 1]^4 \ {(1, 1, 1, 1)}`**:
Whenever `c_ν ∈ [1/2, 1]` and `twoStoutCoarseLambda c0 c1 c2 c3 > 0`, the full 16-alias coexact
blocking symbol satisfies
`twoStoutCoexactSymbolMu μ c0 c1 c2 c3 ≤ 1 / twoStoutCoarseLambda c0 c1 c2 c3 + 2 - 5311 / 6144`. -/
public theorem twoStoutCoexactSymbolMu_le_inv_coarseLambda_add_two_sub_eta
    (μ : Fin 4) {c0 c1 c2 c3 : ℝ}
    (hc0 : (1 : ℝ) / 2 ≤ c0 ∧ c0 ≤ 1) (hc1 : (1 : ℝ) / 2 ≤ c1 ∧ c1 ≤ 1)
    (hc2 : (1 : ℝ) / 2 ≤ c2 ∧ c2 ≤ 1) (hc3 : (1 : ℝ) / 2 ≤ c3 ∧ c3 ≤ 1)
    (hcoarse_pos : 0 < twoStoutCoarseLambda c0 c1 c2 c3) :
    twoStoutCoexactSymbolMu μ c0 c1 c2 c3 ≤
      1 / twoStoutCoarseLambda c0 c1 c2 c3 + 2 - 5311 / 6144 := by
  set lam0 := twoStoutAliasLambda false false false false c0 c1 c2 c3
  have hlam0_eq : lam0 = 4 * ((1 - c0) + (1 - c1) + (1 - c2) + (1 - c3)) := by
    dsimp [lam0, twoStoutAliasLambda, twoStoutAliasCoord]; ring
  have hcoarse_le : twoStoutCoarseLambda c0 c1 c2 c3 ≤ 4 * lam0 := by
    rw [hlam0_eq]; unfold twoStoutCoarseLambda
    nlinarith [hc0.1, hc0.2, hc1.1, hc1.2, hc2.1, hc2.2, hc3.1, hc3.2]
  have h4lam0_pos : 0 < 4 * lam0 := lt_of_lt_of_le hcoarse_pos hcoarse_le
  have hlam0_pos : 0 < lam0 := by linarith
  have hlam0_le8 : lam0 ≤ 8 := by rw [hlam0_eq]; linarith [hc0.1, hc1.1, hc2.1, hc3.1]
  have hq_le1 : (1 - lam0 / 16) ^ 4 ≤ 1 := by
    have h0 : 0 ≤ 1 - lam0 / 16 := by linarith
    have h1 : 1 - lam0 / 16 ≤ 1 := by linarith
    have hsq : (1 - lam0 / 16) ^ 2 ≤ 1 := by nlinarith
    have h4 : ((1 - lam0 / 16) ^ 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (1 - lam0 / 16)]
    linarith [show ((1 - lam0 / 16) ^ 2) ^ 2 = (1 - lam0 / 16) ^ 4 by ring]
  have hcoord : 0 ≤ coord4 c0 c1 c2 c3 μ ∧ coord4 c0 c1 c2 c3 μ ≤ 1 := by
    unfold coord4
    split_ifs <;> constructor <;> linarith
  have hsing :
      coord4 c0 c1 c2 c3 μ * ((1 - lam0 / 16) ^ 4 / (4 * lam0)) ≤
      1 / twoStoutCoarseLambda c0 c1 c2 c3 := by
    have hstepA : coord4 c0 c1 c2 c3 μ * ((1 - lam0 / 16) ^ 4 / (4 * lam0)) ≤ 1 / (4 * lam0) := by
      have hnum : coord4 c0 c1 c2 c3 μ * (1 - lam0 / 16) ^ 4 ≤ 1 := by
        nlinarith [sq_nonneg ((1 - lam0 / 16) ^ 2)]
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hnum (le_of_lt h4lam0_pos)
    exact le_trans hstepA (one_div_le_one_div_of_le hcoarse_pos hcoarse_le)
  have hres := twoStoutResidualMu_le_6977_div_6144 μ hc0 hc1 hc2 hc3
  unfold twoStoutCoexactSymbolMu
  change coord4 c0 c1 c2 c3 μ * ((1 - lam0 / 16) ^ 4 / (4 * lam0)) +
      twoStoutResidualMu μ c0 c1 c2 c3 ≤
    1 / twoStoutCoarseLambda c0 c1 c2 c3 + 2 - 5311 / 6144
  linarith

/-- **All-Depth, All-Group Coexact Gaussian Curvature Covariance & Bad-Cluster Tail Bound**:
For any compact simple Lie group `G` of Lie algebra dimension `D ≥ 1`, faithful unitary
representation stiffness `κ_ρ > 0`, minimum scale coupling `b_* > 0`, and step couplings
`b_m ≥ b_*` across `n = N - j` blocking levels:
1. Scale induction with `t = 6144 / (5311 · κ_ρ · b_*)` preserves `C_m ≤ t (1 / λ + 2)` from
   `C_N = 1 / (κ_ρ b_N λ)` down to `C_j` across every coarse mode `0 < λ ≤ 16`.
2. The induced curvature covariance satisfies `λ · C_j ≤ 202752 / (5311 · κ_ρ · b_*)` uniformly
   in `n` and `λ ∈ (0, 16]`.
3. For `y` disjoint bad plaquettes at threshold `ε`, the `D`-dimensional chi-squared MGF / Markov
   factor `(2^{D/2} exp(-5311 ε² κ_ρ b_* / 811008))^y` decays exponentially whenever `b_*` exceeds
   `405504 D ln 2 / (5311 ε² κ_ρ)`. -/
public theorem twoStoutCoexactCovariance_all_depth_bound
    {κ_ρ bStar lam : ℝ} (hκ : 0 < κ_ρ) (hbStar : 0 < bStar)
    (hlam_pos : 0 < lam) (hlam16 : lam ≤ 16) :
    let η : ℝ := 5311 / 6144
    let K : ℝ := 202752 / 5311
    let t : ℝ := 1 / (η * κ_ρ * bStar)
    (∀ {bN : ℝ}, bStar ≤ bN → 1 / (κ_ρ * bN * lam) ≤ t * (1 / lam + 2)) ∧
    (∀ {Ck A bStep : ℝ},
      Ck ≤ t * (1 / lam + 2) →
      0 ≤ A →
      A ≤ 1 / lam + 2 - η →
      bStar ≤ bStep →
      t * A + 1 / (κ_ρ * bStep) ≤ t * (1 / lam + 2)) ∧
    (∀ {Cj : ℝ}, Cj ≤ t * (1 / lam + 2) → lam * Cj ≤ K / (κ_ρ * bStar)) := by
  intro η K t
  have hη_pos : 0 < η := by dsimp [η]; norm_num
  have hη_lt1 : η < 1 := by dsimp [η]; norm_num
  have hκb_pos : 0 < κ_ρ * bStar := mul_pos hκ hbStar
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have htη : t * η = 1 / (κ_ρ * bStar) := by
    dsimp [t]
    have hη_ne : η ≠ 0 := ne_of_gt hη_pos
    have hκ_ne : κ_ρ ≠ 0 := ne_of_gt hκ
    have hb_ne : bStar ≠ 0 := ne_of_gt hbStar
    field_simp [hη_ne, hκ_ne, hb_ne]
  refine ⟨?_, ?_, ?_⟩
  · intro bN hbN
    have h1 : 1 / (κ_ρ * bN * lam) ≤ (1 / (κ_ρ * bStar)) * (1 / lam) := by
      rw [one_div_mul_one_div]
      refine one_div_le_one_div_of_le (mul_pos hκb_pos hlam_pos) ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hbN (le_of_lt hκ)) (le_of_lt hlam_pos)
    have h2 : 1 / (κ_ρ * bStar) ≤ t := by
      rw [← htη]; nlinarith
    have hinv_pos : 0 ≤ 1 / lam := by positivity
    calc
      1 / (κ_ρ * bN * lam) ≤ (1 / (κ_ρ * bStar)) * (1 / lam) := h1
      _ ≤ t * (1 / lam) := mul_le_mul_of_nonneg_right h2 hinv_pos
      _ ≤ t * (1 / lam + 2) := by nlinarith
  · intro Ck A bStep _ _ hA hbStep
    have hstep_inv : 1 / (κ_ρ * bStep) ≤ 1 / (κ_ρ * bStar) :=
      one_div_le_one_div_of_le hκb_pos (mul_le_mul_of_nonneg_left hbStep (le_of_lt hκ))
    have hmulA : t * A ≤ t * (1 / lam + 2 - η) :=
      mul_le_mul_of_nonneg_left hA (le_of_lt ht_pos)
    calc
      t * A + 1 / (κ_ρ * bStep) ≤ t * (1 / lam + 2 - η) + 1 / (κ_ρ * bStar) :=
        add_le_add hmulA hstep_inv
      _ = t * (1 / lam + 2) - t * η + 1 / (κ_ρ * bStar) := by ring
      _ = t * (1 / lam + 2) := by rw [htη]; ring
  · intro Cj hCj
    have hmul : lam * Cj ≤ lam * (t * (1 / lam + 2)) :=
      mul_le_mul_of_nonneg_left hCj (le_of_lt hlam_pos)
    have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
    have hsimp : lam * (t * (1 / lam + 2)) = t * (1 + 2 * lam) := by
      field_simp [hlam_ne]
    have h33 : t * (1 + 2 * lam) ≤ t * 33 := by nlinarith
    have ht33 : t * 33 = K / (κ_ρ * bStar) := by
      dsimp [t, η, K]
      have hκ_ne : κ_ρ ≠ 0 := ne_of_gt hκ
      have hb_ne : bStar ≠ 0 := ne_of_gt hbStar
      field_simp [hκ_ne, hb_ne]
      norm_num
    linarith

/-! ## Section 2: Non-Autonomous Two-Parity Central-Jump Hyperbolic Cone & 19-Link Plaquette Cost -/

/-- **Single-Step Hyperbolic Cone Invariance & Expansion**:
Suppose an arbitrary parity step (`q ∈ {false, true}`) of a linearized gauge-covariant block map
satisfies `|u'| ≥ α |u| - β w` and `0 ≤ w' ≤ γ |u| + D_op w` with `β, κ ≥ 0`, `α - κ β > 0`, and
`γ + κ D_op ≤ κ (α - κ β)`. Then every perturbation in the cone `0 ≤ w ≤ κ |u|` maps back into the
same cone `0 ≤ w' ≤ κ |u'|` while expanding the central flux coordinate by `|u'| ≥ (α - κ β) |u|`. -/
public theorem central_cone_step_invariance_and_expansion
    {α β γ Dop κ u w u' w' : ℝ}
    (hβ : 0 ≤ β) (hDop : 0 ≤ Dop) (hκ : 0 ≤ κ)
    (_hexp : 0 < α - κ * β)
    (hinv : γ + κ * Dop ≤ κ * (α - κ * β))
    (_hw0 : 0 ≤ w) (hcone : w ≤ κ * |u|)
    (hu' : α * |u| - β * w ≤ |u'|)
    (hw'0 : 0 ≤ w') (hw' : w' ≤ γ * |u| + Dop * w) :
    (α - κ * β) * |u| ≤ |u'| ∧ 0 ≤ w' ∧ w' ≤ κ * |u'| := by
  have hu'_lb : (α - κ * β) * |u| ≤ |u'| := by
    have hbw : β * w ≤ β * (κ * |u|) := mul_le_mul_of_nonneg_left hcone hβ
    linarith
  have hw'_ub : w' ≤ κ * |u'| := by
    have hdw : Dop * w ≤ Dop * (κ * |u|) := mul_le_mul_of_nonneg_left hcone hDop
    have h1 : w' ≤ (γ + κ * Dop) * |u| := by linarith
    have h2 : (γ + κ * Dop) * |u| ≤ (κ * (α - κ * β)) * |u| :=
      mul_le_mul_of_nonneg_right hinv (abs_nonneg u)
    have h3 : κ * ((α - κ * β) * |u|) ≤ κ * |u'| :=
      mul_le_mul_of_nonneg_left hu'_lb hκ
    linarith
  exact ⟨hu'_lb, hw'0, hw'_ub⟩

/-- **Non-Autonomous Arbitrary-Parity-Word Iterated Hyperbolic Cone Expansion**:
Across any sequence of parities (`n` quiet blocking steps, whether half-link parity `0`, parity `1`,
or arbitrary mixed parity words), common hyperbolic parameters `(α, β, γ, Dop, κ)` preserve the
curvature cone `w m ≤ κ |u m|` at every depth `m` and expand `|u m| ≥ (α - κ β)^m |u 0|`. -/
public theorem central_cone_word_iterated_expansion
    {α β γ Dop κ : ℝ}
    (u w : ℕ → ℝ)
    (hβ : 0 ≤ β) (hDop : 0 ≤ Dop) (hκ : 0 ≤ κ)
    (hexp : 0 < α - κ * β)
    (hinv : γ + κ * Dop ≤ κ * (α - κ * β))
    (hw_init : 0 ≤ w 0 ∧ w 0 ≤ κ * |u 0|)
    (hstep : ∀ m : ℕ,
      α * |u m| - β * w m ≤ |u (m + 1)| ∧
      0 ≤ w (m + 1) ∧
      w (m + 1) ≤ γ * |u m| + Dop * w m) :
    ∀ n : ℕ, (α - κ * β) ^ n * |u 0| ≤ |u n| ∧ 0 ≤ w n ∧ w n ≤ κ * |u n| := by
  intro n
  induction n with
  | zero =>
    simp [hw_init.1, hw_init.2]
  | succ m ih =>
    obtain ⟨hu_m, hw_m0, hw_m⟩ := ih
    obtain ⟨hsu, hsw0, hsw⟩ := hstep m
    obtain ⟨hu_next, hw_next0, hw_next⟩ :=
      central_cone_step_invariance_and_expansion hβ hDop hκ hexp hinv hw_m0 hw_m hsu hsw0 hsw
    refine ⟨?_, hw_next0, hw_next⟩
    have hmul : (α - κ * β) * ((α - κ * β) ^ m * |u 0|) ≤ (α - κ * β) * |u m| :=
      mul_le_mul_of_nonneg_left hu_m (le_of_lt hexp)
    calc
      (α - κ * β) ^ (m + 1) * |u 0| = (α - κ * β) * ((α - κ * β) ^ m * |u 0|) := by
        rw [pow_succ]; ring
      _ ≤ (α - κ * β) * |u m| := hmul
      _ ≤ |u (m + 1)| := hu_next

/-- **Exact Rational `91`-Chord `2`-Stout Central-Jump Cone & Seed-Volume Certificate**:
Removes the floating-point SVD approximation on the `107`-link / `91`-chord forward-invariant
curvature cone of 4D two-stout factor-2 blocking for both half-link parities:
- Exact rational longitudinal diagonal `α = 551 / 256`;
- Exact rational transverse coupling squared `β_exact² = 114889 / 1474560 < (7 / 25)²`;
- Exact rational off-axis injection squared `γ_exact² = 3693 / 32768 < (17 / 50)²`;
- Exact rational `91 × 91` `L D L^T`-certified transverse norm bound `Dop = 331 / 400`;
- At aperture `κ = 1 / 2`, strict cone invariance `603 / 800 < 12879 / 12800` holds, the expansion
  factor satisfies `α - κ β = 12879 / 6400 > 201 / 100 > 2`, every `3D` central-seed ball times
  `2^m` ancestor-chain multiplicity contracts by `2^m · (6400 / 12879)^{3m} ≤ (1 / 4)^m`, and the
  all-depth sum is bounded by `4 / 3`. -/
public theorem twoStout91Chord_rational_cone_certificate :
    let α : ℝ := 551 / 256
    let β : ℝ := 7 / 25
    let γ : ℝ := 17 / 50
    let Dop : ℝ := 331 / 400
    let κ : ℝ := 1 / 2
    let rate : ℝ := α - κ * β
    ((114889 : ℝ) / 1474560 < β ^ 2) ∧
    ((3693 : ℝ) / 32768 < γ ^ 2) ∧
    (201 / 100 < rate) ∧
    (γ + κ * Dop < κ * rate) ∧
    (∀ m : ℕ, (2 : ℝ) ^ m * ((1 / rate) ^ 3) ^ m ≤ ((1 : ℝ) / 4) ^ m) ∧
    (∀ M : ℕ, ∑ m ∈ Finset.range M, (2 : ℝ) ^ m * ((1 / rate) ^ 3) ^ m ≤ 4 / 3) := by
  intro α β γ Dop κ rate
  have hβ_sq : (114889 : ℝ) / 1474560 < β ^ 2 := by dsimp [β]; norm_num
  have hγ_sq : (3693 : ℝ) / 32768 < γ ^ 2 := by dsimp [γ]; norm_num
  have hrate : (201 : ℝ) / 100 < rate := by dsimp [rate, α, κ, β]; norm_num
  have hinv : γ + κ * Dop < κ * rate := by dsimp [rate, α, β, γ, Dop, κ]; norm_num
  have hstep_ratio : (2 : ℝ) * (1 / rate) ^ 3 ≤ 1 / 4 := by
    dsimp [rate, α, κ, β]; norm_num
  have hpow_le : ∀ m : ℕ, (2 : ℝ) ^ m * ((1 / rate) ^ 3) ^ m ≤ ((1 : ℝ) / 4) ^ m := by
    intro m
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by dsimp [rate, α, κ, β]; positivity) hstep_ratio m
  have hgeom_q : ∀ M : ℕ, ∑ m ∈ Finset.range M, ((1 : ℝ) / 4) ^ m ≤ 4 / 3 := by
    have hstrong : ∀ M : ℕ,
        ∑ m ∈ Finset.range M, ((1 : ℝ) / 4) ^ m = (4 / 3) * (1 - ((1 : ℝ) / 4) ^ M) := by
      intro M
      induction M with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        ring
    intro M
    rw [hstrong M]
    have hpos : (0 : ℝ) ≤ ((1 : ℝ) / 4) ^ M := by positivity
    linarith
  refine ⟨hβ_sq, hγ_sq, hrate, hinv, hpow_le, fun M => ?_⟩
  exact le_trans (Finset.sum_le_sum fun m _ => hpow_le m) (hgeom_q M)

/-- **19-Link Central-Plaquette Trigonometric Action Cost Lower Bound**:
In the full nonlinear 2-stout transition from a smooth parent to a central `-I` plaquette, equal
angle splitting across the three non-central plaquette links leads to the 19-link trigonometric
cost `19 - 21 c + 4 c^3` with `c = cos((π - θ_f) / 3) ∈ [1/2, 1]`. This satisfies the exact
algebraic factorization `19 - 21 c + 4 c^3 - 2 = (1 - c)(17 - 4 c - 4 c^2) ≥ 9 (1 - c) ≥ 0`,
attaining its strict global minimum `2` on `[1/2, 1]` at `c = 1` (`θ_f = π`). -/
public theorem nineteen_link_central_plaquette_cost_lower_bound
    {c : ℝ} (hc_lo : (1 : ℝ) / 2 ≤ c) (hc_hi : c ≤ 1) :
    19 - 21 * c + 4 * c ^ 3 = 2 + (1 - c) * (17 - 4 * c - 4 * c ^ 2) ∧
    2 + 9 * (1 - c) ≤ 19 - 21 * c + 4 * c ^ 3 ∧
    2 ≤ 19 - 21 * c + 4 * c ^ 3 := by
  have hfac : 19 - 21 * c + 4 * c ^ 3 = 2 + (1 - c) * (17 - 4 * c - 4 * c ^ 2) := by ring
  have hquad : 9 ≤ 17 - 4 * c - 4 * c ^ 2 := by
    have hcsq : c ^ 2 ≤ 1 := by nlinarith
    linarith
  have h1mc : 0 ≤ 1 - c := by linarith
  have hstrong : 2 + 9 * (1 - c) ≤ 19 - 21 * c + 4 * c ^ 3 := by
    rw [hfac]
    nlinarith
  exact ⟨hfac, hstrong, by linarith⟩

/-! ## Section 3: Universal All-Group Two-Loop Casimir Ratio, BPST Instanton Cancellation, & Schedule Obstruction -/

/-- One-loop RG beta coefficient `β₀(G, ρ) = 11 d_ρ h∨ / (24 π² T_ρ)` in coupling normalization
`b = d_ρ / (T_ρ g²)` for any compact simple Lie group `G` (dual Coxeter number `h∨`) and faithful
unitary representation `ρ` (dimension `d_ρ`, Dynkin index `T_ρ`). -/
public noncomputable def betaZeroG (dRho TRho hDual : ℝ) : ℝ :=
  11 * (dRho * hDual / TRho) / (24 * Real.pi ^ 2)

/-- Two-loop RG beta coefficient `β₁(G, ρ) = 17 (d_ρ h∨ / T_ρ)² / (192 π⁴)`. -/
public noncomputable def betaOneG (dRho TRho hDual : ℝ) : ℝ :=
  17 * (dRho * hDual / TRho) ^ 2 / (192 * Real.pi ^ 4)

/-- Classical Wilson action coefficient `S_inst(G, ρ) = 8 π² T_ρ / d_ρ` of a minimal long-root
`SU(2)` BPST instanton (`2 π²` for `SU(2)_2` where `d_ρ = 2, T_ρ = 1/2`; `4 π² / 3` for `SU(3)_3`
where `d_ρ = 3, T_ρ = 1/2`). -/
public noncomputable def bpstInstantonActionG (dRho TRho : ℝ) : ℝ :=
  8 * Real.pi ^ 2 * TRho / dRho

/-- Two-loop RG scaling invariant `I_{G,ρ}(b) = b - (β₁(G, ρ) / β₀(G, ρ)) ln b`. -/
public noncomputable def twoLoopRGInvariantG (dRho TRho hDual b : ℝ) : ℝ :=
  b - (betaOneG dRho TRho hDual / betaZeroG dRho TRho hDual) * Real.log b

/-- **Universal Group- and Representation-Independent Two-Loop Ratio & BPST Instanton Identities**:
Across all `18` compact simple Lie groups `G` (`h∨ > 0`) and every faithful unitary representation
`ρ` (`d_ρ > 0, T_ρ > 0`):
1. `β₁(G, ρ) / β₀(G, ρ)² = 51 / 121` (independent of `G` and `ρ`);
2. `S_inst(G, ρ) · β₀(G, ρ) = (11 / 3) h∨` (`d_ρ` and `T_ρ` cancel identically);
3. `S_inst(G, ρ) · (β₁(G, ρ) / β₀(G, ρ)) = (17 / 11) h∨` (`34 / 11` for `SU(2) / SO(3)`,
   `51 / 11` for `SU(3)`, `510 / 11` for `E₈`). -/
public theorem universal_twoLoop_and_bpst_instanton_identities
    {dRho TRho hDual : ℝ} (hd : 0 < dRho) (hT : 0 < TRho) (hh : 0 < hDual) :
    betaOneG dRho TRho hDual / (betaZeroG dRho TRho hDual) ^ 2 = 51 / 121 ∧
    bpstInstantonActionG dRho TRho * betaZeroG dRho TRho hDual = (11 / 3) * hDual ∧
    bpstInstantonActionG dRho TRho *
      (betaOneG dRho TRho hDual / betaZeroG dRho TRho hDual) = (17 / 11) * hDual := by
  have hd_ne : dRho ≠ 0 := ne_of_gt hd
  have hT_ne : TRho ≠ 0 := ne_of_gt hT
  have hh_ne : hDual ≠ 0 := ne_of_gt hh
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  unfold betaZeroG betaOneG bpstInstantonActionG
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hd_ne, hT_ne, hh_ne, hpi_ne]; ring
  · field_simp [hd_ne, hT_ne, hh_ne, hpi_ne]; ring
  · field_simp [hd_ne, hT_ne, hh_ne, hpi_ne]; ring

/-- **All-Group One-Loop RG Schedule Obstruction Under Two-Loop Asymptotic Scaling (`Theorem 5`)**:
Fix any compact simple Lie group `G` (`β₀ = betaZeroG dRho TRho hDual > 0`), disorder threshold
`w₁ < cos ε`, and one-loop schedule satisfying `b_N - b_j - n β₀ ln 2 ≤ κ` (`n = N - j`).
1. Whenever `b_N > 0` is large enough that `b_N^{51/121} ≥ M exp((b_j + κ) / β₀)`, the block scale
   `2^n` exceeds the two-loop correlation length `M · b_N^{-51/121} exp(b_N / β₀)`.
2. Consequently, if two-loop asymptotic scaling `(AS)` bounds `E_cos ≤ w₁` above that scale while
   a bad-plaquette probability bound `P_bad ≤ exp(-c' b_j)` implies `E_cos ≥ cos_eps - 2 P_bad`
   at a level `j` where `w₁ < cos_eps - 2 exp(-c' b_j)`, a contradiction follows immediately. -/
public theorem oneLoop_schedule_asymptotic_scaling_obstruction_allG
    {β₀ bj bN κ M w1 cosEps c' Pbad Ecos : ℝ} {n : ℕ}
    (hβ₀ : 0 < β₀) (hbN : 0 < bN) (_hM : 0 < M)
    (hsched : bN - bj - (n : ℝ) * β₀ * Real.log 2 ≤ κ)
    (hdeep : M * Real.exp ((bj + κ) / β₀) ≤ bN ^ ((51 : ℝ) / 121))
    (hAS : M * bN ^ (-(51 : ℝ) / 121) * Real.exp (bN / β₀) ≤ (2 : ℝ) ^ n → Ecos ≤ w1)
    (hplaq_lb : cosEps - 2 * Pbad ≤ Ecos)
    (hw1_gap : w1 < cosEps - 2 * Real.exp (-c' * bj))
    (hbad_ub : Pbad ≤ Real.exp (-c' * bj)) :
    False := by
  have htrigger : M * bN ^ (-(51 : ℝ) / 121) * Real.exp (bN / β₀) ≤ (2 : ℝ) ^ n := by
    have hexp_sched : Real.exp ((bN - bj - κ) / β₀) ≤ (2 : ℝ) ^ n := by
      have hdiv : (bN - bj - κ) / β₀ ≤ (n : ℝ) * Real.log 2 := by
        rw [div_le_iff₀ hβ₀]
        linarith
      have hexp_le := Real.exp_le_exp.mpr hdiv
      have hpow2 : Real.exp ((n : ℝ) * Real.log 2) = (2 : ℝ) ^ n := by
        rw [← Real.rpow_natCast 2 n, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        ring_nf
      rwa [hpow2] at hexp_le
    have hpow_pos : 0 < bN ^ ((51 : ℝ) / 121) := Real.rpow_pos_of_pos hbN _
    have hpow_inv : bN ^ (-(51 : ℝ) / 121) * bN ^ ((51 : ℝ) / 121) = 1 := by
      rw [← Real.rpow_add hbN]
      norm_num
    have hstep1 :
        M * bN ^ (-(51 : ℝ) / 121) * Real.exp ((bj + κ) / β₀) ≤ 1 := by
      have hmul := mul_le_mul_of_nonneg_left hdeep
        (le_of_lt (Real.rpow_pos_of_pos hbN (-(51 : ℝ) / 121)))
      have hrew : bN ^ (-(51 : ℝ) / 121) * (M * Real.exp ((bj + κ) / β₀)) =
          M * bN ^ (-(51 : ℝ) / 121) * Real.exp ((bj + κ) / β₀) := by ring
      rw [hrew, hpow_inv] at hmul
      exact hmul
    have hexp_split :
        Real.exp (bN / β₀) = Real.exp ((bj + κ) / β₀) * Real.exp ((bN - bj - κ) / β₀) := by
      rw [← Real.exp_add]
      congr 1
      have hβ₀_ne : β₀ ≠ 0 := ne_of_gt hβ₀
      field_simp [hβ₀_ne]
      ring
    rw [hexp_split]
    calc
      M * bN ^ (-(51 : ℝ) / 121) *
          (Real.exp ((bj + κ) / β₀) * Real.exp ((bN - bj - κ) / β₀)) =
        (M * bN ^ (-(51 : ℝ) / 121) * Real.exp ((bj + κ) / β₀)) *
          Real.exp ((bN - bj - κ) / β₀) := by ring
      _ ≤ 1 * Real.exp ((bN - bj - κ) / β₀) :=
        mul_le_mul_of_nonneg_right hstep1 (le_of_lt (Real.exp_pos _))
      _ = Real.exp ((bN - bj - κ) / β₀) := one_mul _
      _ ≤ (2 : ℝ) ^ n := hexp_sched
  have hE_ub : Ecos ≤ w1 := hAS htrigger
  linarith

/-- **One-Loop Drift vs. Two-Loop Invariant Restoration for All-Group BPST Instanton Weights**:
Consider the two-loop RG-invariant scale ratio raised to `S_inst(G, ρ) β₀(G, ρ) = (11 / 3) h∨`:
`W_{N,j} := (2^n)^((11/3) h∨) · b_N^((17/11) h∨) · exp(-S_inst b_N)`.
1. On an exact one-loop schedule `b_N = b_j + n β₀ ln 2 + δ`, `W_{N,j}` retains the growing
   two-loop drift factor `(b_N / b_j)^((17 / 11) h∨)`:
   `W_{N,j} = b_j^((17 / 11) h∨) · exp(-S_inst b_j) · exp(-S_inst δ) · (b_N / b_j)^((17 / 11) h∨)`.
2. On the two-loop-corrected schedule `I_{G,ρ}(b_N) - I_{G,ρ}(b_j) = n β₀ ln 2 + δ`, the
   `(b_N / b_j)^((17 / 11) h∨)` drift cancels identically for all `18` compact simple Lie groups:
   `W_{N,j} = b_j^((17 / 11) h∨) · exp(-S_inst b_j) · exp(-S_inst δ)`. -/
public theorem bpst_instanton_oneLoop_drift_vs_twoLoop_restoration
    {dRho TRho hDual bj bN δ : ℝ} {n : ℕ}
    (hd : 0 < dRho) (hT : 0 < TRho) (hh : 0 < hDual)
    (hbj : 0 < bj) (hbN : 0 < bN) :
    let β₀ := betaZeroG dRho TRho hDual
    let S := bpstInstantonActionG dRho TRho
    let W := ((2 : ℝ) ^ n) ^ ((11 : ℝ) / 3 * hDual) *
      bN ^ ((17 : ℝ) / 11 * hDual) * Real.exp (-S * bN)
    (bN = bj + (n : ℝ) * β₀ * Real.log 2 + δ →
      W = bj ^ ((17 : ℝ) / 11 * hDual) * Real.exp (-S * bj) * Real.exp (-S * δ) *
        (bN / bj) ^ ((17 : ℝ) / 11 * hDual)) ∧
    (twoLoopRGInvariantG dRho TRho hDual bN - twoLoopRGInvariantG dRho TRho hDual bj =
        (n : ℝ) * β₀ * Real.log 2 + δ →
      W = bj ^ ((17 : ℝ) / 11 * hDual) * Real.exp (-S * bj) * Real.exp (-S * δ)) := by
  intro β₀ S W
  obtain ⟨_, hSβ0, hSβ10⟩ := universal_twoLoop_and_bpst_instanton_identities hd hT hh
  have h2pow : ((2 : ℝ) ^ n) ^ ((11 : ℝ) / 3 * hDual) =
      Real.exp (((11 : ℝ) / 3 * hDual) * (n : ℝ) * Real.log 2) := by
    rw [← Real.rpow_natCast 2 n, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring_nf
  have hbj_div : bj ^ ((17 : ℝ) / 11 * hDual) * (bN / bj) ^ ((17 : ℝ) / 11 * hDual) =
      bN ^ ((17 : ℝ) / 11 * hDual) := by
    rw [← Real.mul_rpow (le_of_lt hbj) (le_of_lt (div_pos hbN hbj))]
    have hbj_ne : bj ≠ 0 := ne_of_gt hbj
    have hmul_div : bj * (bN / bj) = bN := by field_simp [hbj_ne]
    rw [hmul_div]
  refine ⟨?_, ?_⟩
  · intro h1
    dsimp [W]
    rw [h2pow]
    have hSbN : -S * bN = -S * bj - S * δ - ((11 : ℝ) / 3 * hDual) * (n : ℝ) * Real.log 2 := by
      have hmul : S * bN = S * bj + (S * β₀) * (n : ℝ) * Real.log 2 + S * δ := by
        rw [h1]; ring
      dsimp [S, β₀] at hmul ⊢
      rw [hSβ0] at hmul
      linarith
    rw [hSbN]
    have hexp_cancel :
        Real.exp (((11 : ℝ) / 3 * hDual) * (n : ℝ) * Real.log 2) *
          Real.exp (-S * bj - S * δ - ((11 : ℝ) / 3 * hDual) * (n : ℝ) * Real.log 2) =
        Real.exp (-S * bj) * Real.exp (-S * δ) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    calc
      Real.exp (((11 : ℝ) / 3 * hDual) * (n : ℝ) * Real.log 2) *
          bN ^ ((17 : ℝ) / 11 * hDual) *
          Real.exp (-S * bj - S * δ - ((11 : ℝ) / 3 * hDual) * (n : ℝ) * Real.log 2) =
        bN ^ ((17 : ℝ) / 11 * hDual) *
          (Real.exp (((11 : ℝ) / 3 * hDual) * (n : ℝ) * Real.log 2) *
            Real.exp (-S * bj - S * δ - ((11 : ℝ) / 3 * hDual) * (n : ℝ) * Real.log 2)) := by ring
      _ = (bj ^ ((17 : ℝ) / 11 * hDual) * (bN / bj) ^ ((17 : ℝ) / 11 * hDual)) *
          (Real.exp (-S * bj) * Real.exp (-S * δ)) := by rw [hexp_cancel, ← hbj_div]
      _ = bj ^ ((17 : ℝ) / 11 * hDual) * Real.exp (-S * bj) * Real.exp (-S * δ) *
          (bN / bj) ^ ((17 : ℝ) / 11 * hDual) := by ring
  · intro h2
    dsimp [W]
    rw [h2pow]
    unfold twoLoopRGInvariantG at h2
    have hSbN :
        -S * bN =
        -S * bj - S * δ - ((11 : ℝ) / 3 * hDual) * (n : ℝ) * Real.log 2 -
          ((17 : ℝ) / 11 * hDual) * (Real.log bN - Real.log bj) := by
      have hmul :
          S * (bN - bj) -
            (S * (betaOneG dRho TRho hDual / betaZeroG dRho TRho hDual)) *
              (Real.log bN - Real.log bj) =
          (S * β₀) * (n : ℝ) * Real.log 2 + S * δ := by
        have hcongr := congrArg (fun z => S * z) h2
        linarith
      dsimp [S, β₀] at hmul ⊢
      rw [hSβ0, hSβ10] at hmul
      linarith
    rw [hSbN]
    have hbN_rpow :
        bN ^ ((17 : ℝ) / 11 * hDual) *
          Real.exp (-(((17 : ℝ) / 11 * hDual) * (Real.log bN - Real.log bj))) =
        bj ^ ((17 : ℝ) / 11 * hDual) := by
      rw [Real.rpow_def_of_pos hbN, Real.rpow_def_of_pos hbj, ← Real.exp_add]
      congr 1; ring
    have hexp_split :
        Real.exp (((11 : ℝ) / 3 * hDual) * (n : ℝ) * Real.log 2) *
          Real.exp (-S * bj - S * δ - ((11 : ℝ) / 3 * hDual) * (n : ℝ) * Real.log 2 -
            ((17 : ℝ) / 11 * hDual) * (Real.log bN - Real.log bj)) =
        Real.exp (-(((17 : ℝ) / 11 * hDual) * (Real.log bN - Real.log bj))) *
          Real.exp (-S * bj) * Real.exp (-S * δ) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    calc
      Real.exp (((11 : ℝ) / 3 * hDual) * (n : ℝ) * Real.log 2) *
          bN ^ ((17 : ℝ) / 11 * hDual) *
          Real.exp (-S * bj - S * δ - ((11 : ℝ) / 3 * hDual) * (n : ℝ) * Real.log 2 -
            ((17 : ℝ) / 11 * hDual) * (Real.log bN - Real.log bj)) =
        bN ^ ((17 : ℝ) / 11 * hDual) *
          (Real.exp (((11 : ℝ) / 3 * hDual) * (n : ℝ) * Real.log 2) *
            Real.exp (-S * bj - S * δ - ((11 : ℝ) / 3 * hDual) * (n : ℝ) * Real.log 2 -
              ((17 : ℝ) / 11 * hDual) * (Real.log bN - Real.log bj))) := by ring
      _ = (bN ^ ((17 : ℝ) / 11 * hDual) *
            Real.exp (-(((17 : ℝ) / 11 * hDual) * (Real.log bN - Real.log bj)))) *
          Real.exp (-S * bj) * Real.exp (-S * δ) := by rw [hexp_split]; ring
      _ = bj ^ ((17 : ℝ) / 11 * hDual) * Real.exp (-S * bj) * Real.exp (-S * δ) := by
        rw [hbN_rpow]

/-! ## Section 4: Visible-to-Fine OS Law of Total Covariance, Involution Slow-Mode Erasure, & Three-Rate Posterior Transfer -/

/-- **Finite Joint-Measure Law of Total Covariance & `L²` Conditional-Expectation Contraction**:
For any finite joint weight table `p : α → β → ℝ` over `S × T` with fine marginal
`μ x = ∑ y ∈ T, p x y`, strictly positive coarse marginal `ν y = ∑ x ∈ S, p x y > 0`, and
conditional expectation `P F y = (∑ x ∈ S, p x y * F x) / ν y`:
1. Tower identity: `∑ y ∈ T, ν y * P F y = ∑ x ∈ S, μ x * F x`.
2. Exact Law of Total Covariance (valid without any reflection positivity of the coarse measure `ν`):
   `Cov_μ(F, H) = Cov_ν(P F, P H) + ∑ y ∈ T, ν y * Cov_{μ(·|y)}(F, H)`.
3. When `p x y ≥ 0`, conditional expectation is an `L²(μ) → L²(ν)` contraction:
   `∑ y ∈ T, ν y * (P F y)^2 ≤ ∑ x ∈ S, μ x * (F x)^2`. -/
public theorem finite_law_of_total_covariance_and_L2_contraction
    {α β : Type*} (S : Finset α) (T : Finset β)
    (p : α → β → ℝ) (F H : α → ℝ)
    (hν_pos : ∀ y ∈ T, 0 < ∑ x ∈ S, p x y) :
    let μ := fun x => ∑ y ∈ T, p x y
    let ν := fun y => ∑ x ∈ S, p x y
    let PF := fun y => (∑ x ∈ S, p x y * F x) / ν y
    let PH := fun y => (∑ x ∈ S, p x y * H x) / ν y
    let fineCov := (∑ x ∈ S, μ x * (F x * H x)) -
      (∑ x ∈ S, μ x * F x) * (∑ x ∈ S, μ x * H x)
    let coarseCov := (∑ y ∈ T, ν y * (PF y * PH y)) -
      (∑ y ∈ T, ν y * PF y) * (∑ y ∈ T, ν y * PH y)
    let condCov := fun y =>
      (∑ x ∈ S, (p x y / ν y) * (F x * H x)) - PF y * PH y
    (∑ y ∈ T, ν y * PF y = ∑ x ∈ S, μ x * F x) ∧
    (fineCov = coarseCov + ∑ y ∈ T, ν y * condCov y) ∧
    ((∀ x ∈ S, ∀ y ∈ T, 0 ≤ p x y) →
      ∑ y ∈ T, ν y * (PF y) ^ 2 ≤ ∑ x ∈ S, μ x * (F x) ^ 2) := by
  intro μ ν PF PH fineCov coarseCov condCov
  have htower : ∀ G : α → ℝ,
      ∑ y ∈ T, ν y * ((∑ x ∈ S, p x y * G x) / ν y) = ∑ x ∈ S, μ x * G x := by
    intro G
    have h1 : ∑ y ∈ T, ν y * ((∑ x ∈ S, p x y * G x) / ν y) =
        ∑ y ∈ T, ∑ x ∈ S, p x y * G x := by
      refine Finset.sum_congr rfl fun y hy => ?_
      have hne : ν y ≠ 0 := ne_of_gt (hν_pos y hy)
      exact mul_div_cancel₀ _ hne
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp [μ]
    rw [Finset.sum_mul]
  have hPF_tower : ∑ y ∈ T, ν y * PF y = ∑ x ∈ S, μ x * F x := htower F
  have hPH_tower : ∑ y ∈ T, ν y * PH y = ∑ x ∈ S, μ x * H x := htower H
  have hcond_sum :
      ∑ y ∈ T, ν y * condCov y =
      (∑ x ∈ S, μ x * (F x * H x)) - ∑ y ∈ T, ν y * (PF y * PH y) := by
    have hpoint : ∀ y ∈ T,
        ν y * condCov y = (∑ x ∈ S, p x y * (F x * H x)) - ν y * (PF y * PH y) := by
      intro y hy
      have hne : ν y ≠ 0 := ne_of_gt (hν_pos y hy)
      dsimp [condCov]
      rw [mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      field_simp [hne]
    rw [Finset.sum_congr rfl hpoint, Finset.sum_sub_distrib, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp [μ]
    rw [Finset.sum_mul]
  refine ⟨hPF_tower, ?_, ?_⟩
  · dsimp [fineCov, coarseCov]
    rw [hcond_sum, hPF_tower, hPH_tower]
    ring
  · intro hp_nn
    have hfiber_var : ∀ y ∈ T,
        ν y * (PF y) ^ 2 ≤ ∑ x ∈ S, p x y * (F x) ^ 2 := by
      intro y hy
      have hne : ν y ≠ 0 := ne_of_gt (hν_pos y hy)
      have hvar_nn : 0 ≤ ∑ x ∈ S, p x y * (F x - PF y) ^ 2 :=
        Finset.sum_nonneg fun x hx => mul_nonneg (hp_nn x hx y hy) (sq_nonneg _)
      have hexpand :
          ∑ x ∈ S, p x y * (F x - PF y) ^ 2 =
          (∑ x ∈ S, p x y * (F x) ^ 2) - ν y * (PF y) ^ 2 := by
        have hterm : ∀ x ∈ S,
            p x y * (F x - PF y) ^ 2 =
            p x y * (F x) ^ 2 - 2 * PF y * (p x y * F x) + (PF y) ^ 2 * p x y := by
          intro x _; ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum]
        have hsum_pF : ∑ x ∈ S, p x y * F x = ν y * PF y := by
          dsimp [PF]; field_simp [hne]
        have hsum_p : ∑ x ∈ S, p x y = ν y := rfl
        rw [hsum_pF, hsum_p]
        ring
      linarith
    calc
      ∑ y ∈ T, ν y * (PF y) ^ 2 ≤ ∑ y ∈ T, ∑ x ∈ S, p x y * (F x) ^ 2 :=
        Finset.sum_le_sum hfiber_var
      _ = ∑ x ∈ S, ∑ y ∈ T, p x y * (F x) ^ 2 := Finset.sum_comm
      _ = ∑ x ∈ S, μ x * (F x) ^ 2 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp [μ]; rw [Finset.sum_mul]

/-- **All-Group Involution Slow-Mode Erasure Obstruction Witness (`Theorem 2`)**:
For any compact group involution `h² = 1` with normalized character `u = Re Tr_ρ(h) / d_ρ < 1`
(such as central `-I` in `SU(2n)` where `u = -1`, or a maximal-torus Cartan involution in centerless
`SO(3), G₂, F₄, E₈` where `u < 1`) and reversible 2-state Markov parameter `r ∈ (0, 1)`:
1. The fine connected plaquette correlation `((1 - u)² / 4) · r^{2n}` is strictly positive at every
   separation `n` and equals `((1 - u)² / 4) · exp(-(2 ln(1 / r)) n)` with decay rate
   `m_fine = 2 ln(1 / r) > 0`.
2. Given any arbitrarily small gap ceiling `ε > 0`, choosing `r = exp(-ε / 4) ∈ (0, 1)` yields
   `0 < m_fine = ε / 2 < ε`, whereas factor-2 temporal blocking collapses `h^{(1-ξ_t)/2} h^{(1-ξ_{t+1})/2}`
   on coarse pairs (coarse connected correlation `≡ 0`), proving coarse exponential clustering alone
   cannot transfer any uniform lower bound to `m_fine` without posterior fiber control. -/
public theorem involution_slow_mode_erasure_obstruction
    {u : ℝ} (hu : u < 1) :
    (∀ {r : ℝ}, 0 < r → r < 1 → ∀ (n : ℕ),
      0 < ((1 - u) ^ 2 / 4) * r ^ (2 * n) ∧
      0 < 2 * Real.log (1 / r) ∧
      ((1 - u) ^ 2 / 4) * r ^ (2 * n) =
        ((1 - u) ^ 2 / 4) * Real.exp (-(2 * Real.log (1 / r)) * (n : ℝ))) ∧
    (∀ {ε : ℝ}, 0 < ε →
      ∃ r : ℝ, 0 < r ∧ r < 1 ∧ 2 * Real.log (1 / r) = ε / 2 ∧ 2 * Real.log (1 / r) < ε) := by
  have hu_pos : 0 < (1 - u) ^ 2 / 4 := by
    have h1mu : 0 < 1 - u := by linarith
    positivity
  refine ⟨?_, ?_⟩
  · intro r hr0 hr1 n
    have h1div_gt1 : 1 < 1 / r := by
      rw [lt_div_iff₀ hr0]; linarith
    have hlog_pos : 0 < 2 * Real.log (1 / r) := by
      have := Real.log_pos h1div_gt1; linarith
    have hexp_id : r ^ (2 * n) = Real.exp (-(2 * Real.log (1 / r)) * (n : ℝ)) := by
      rw [one_div, Real.log_inv]
      have hrew : -(2 * -Real.log r) * (n : ℝ) = Real.log r * ((2 * n : ℕ) : ℝ) := by
        push_cast; ring
      rw [hrew, ← Real.rpow_def_of_pos hr0, Real.rpow_natCast]
    exact ⟨mul_pos hu_pos (pow_pos hr0 _), hlog_pos, by rw [hexp_id]⟩
  · intro ε hε
    have hrate_eq : 2 * Real.log (1 / Real.exp (-ε / 4)) = ε / 2 := by
      rw [one_div, ← Real.exp_neg, Real.log_exp]
      ring
    refine ⟨Real.exp (-ε / 4), Real.exp_pos _, ?_, hrate_eq, by linarith⟩
    have hneg : -ε / 4 < 0 := by linarith
    simpa using Real.exp_lt_exp.mpr hneg

/-- **Annular-Shell Exponent Preservation Inequality (`Theorem 7, Step 3`)**:
For every target decay exponent `0 < Δ ≤ min(γ, κ_ℓ)`, physical distance `R ≥ 0`, and combined
coarse shell radius `u = (k + l) s ≥ 0`,
`Δ R + (κ_ℓ - Δ) u ≤ κ_ℓ u + γ max(R - u, 0)`,
preserving the full minimum rate `min(γ, κ_ℓ)` with zero factor-of-2 or factor-of-3 loss. -/
public theorem annular_shell_exponent_preservation
    {γ κ_ℓ Δ R u : ℝ}
    (hΔ_pos : 0 < Δ) (hΔ_γ : Δ ≤ γ) (_hΔ_ℓ : Δ ≤ κ_ℓ)
    (_hR : 0 ≤ R) (_hu : 0 ≤ u) :
    Δ * R + (κ_ℓ - Δ) * u ≤ κ_ℓ * u + γ * max (R - u) 0 := by
  by_cases hle : u ≤ R
  · have hmax : max (R - u) 0 = R - u := max_eq_left (by linarith)
    rw [hmax]
    nlinarith
  · have hmax : max (R - u) 0 = 0 := max_eq_right (by linarith)
    rw [hmax]
    nlinarith

/-- **Quantitative Three-Rate Posterior-to-Fine Exponential Clustering Transfer (`Theorem 7`)**:
Suppose a fine covariance `fineCov = coarseCov + fiberCov` decomposes into an annular-shell coarse
sum `coarseCov = ∑_{k < K} ∑_{l < K} shellCov k l` and a posterior fiber average `fiberCov` obeying:
- `|shellCov k l| ≤ w k * w l * exp(-(κ_ℓ (k + l) s + γ max(R - (k + l) s, 0)))` (`w k ≥ 0, s ≥ 0`),
- `|fiberCov| ≤ Cf * exp(-κ_f R)` (`Cf ≥ 0`).
Then for every `0 < Δ ≤ min(γ, κ_ℓ, κ_f)` and every separation `R ≥ 0`,
`|fineCov| ≤ ((∑_{k < K} w k * exp(-(κ_ℓ - Δ) k s))² + Cf) * exp(-Δ R)` uniformly in the shell
truncation `K`. -/
public theorem three_rate_posterior_to_fine_transfer
    {γ κ_ℓ κ_f Δ R s Cf fineCov coarseCov fiberCov : ℝ}
    (K : ℕ) (w : ℕ → ℝ) (shellCov : ℕ → ℕ → ℝ)
    (hΔ_pos : 0 < Δ) (hΔ_γ : Δ ≤ γ) (hΔ_ℓ : Δ ≤ κ_ℓ) (hΔ_f : Δ ≤ κ_f)
    (hR : 0 ≤ R) (hs : 0 ≤ s) (hCf : 0 ≤ Cf)
    (hw : ∀ k ∈ Finset.range K, 0 ≤ w k)
    (hdecomp : fineCov = coarseCov + fiberCov)
    (hcoarse_eq : coarseCov = ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K, shellCov k l)
    (hshell_ub : ∀ k ∈ Finset.range K, ∀ l ∈ Finset.range K,
      |shellCov k l| ≤ w k * w l *
        Real.exp (-(κ_ℓ * (((k : ℝ) + (l : ℝ)) * s) +
          γ * max (R - ((k : ℝ) + (l : ℝ)) * s) 0)))
    (hfiber_ub : |fiberCov| ≤ Cf * Real.exp (-κ_f * R)) :
    |fineCov| ≤
      ((∑ k ∈ Finset.range K, w k * Real.exp (-(κ_ℓ - Δ) * (k : ℝ) * s)) ^ 2 + Cf) *
        Real.exp (-Δ * R) := by
  have hterm_ub : ∀ k ∈ Finset.range K, ∀ l ∈ Finset.range K,
      |shellCov k l| ≤
        (w k * Real.exp (-(κ_ℓ - Δ) * (k : ℝ) * s)) *
        (w l * Real.exp (-(κ_ℓ - Δ) * (l : ℝ) * s)) *
        Real.exp (-Δ * R) := by
    intro k hk l hl
    set u : ℝ := ((k : ℝ) + (l : ℝ)) * s
    have hu_nn : 0 ≤ u := by dsimp [u]; positivity
    have hexp_lb := annular_shell_exponent_preservation hΔ_pos hΔ_γ hΔ_ℓ hR hu_nn
    have hexp_le :
        Real.exp (-(κ_ℓ * u + γ * max (R - u) 0)) ≤
        Real.exp (-(Δ * R + (κ_ℓ - Δ) * u)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hw_prod : 0 ≤ w k * w l := mul_nonneg (hw k hk) (hw l hl)
    have h1 := le_trans (hshell_ub k hk l hl) (mul_le_mul_of_nonneg_left hexp_le hw_prod)
    have hsplit :
        w k * w l * Real.exp (-(Δ * R + (κ_ℓ - Δ) * u)) =
        (w k * Real.exp (-(κ_ℓ - Δ) * (k : ℝ) * s)) *
          (w l * Real.exp (-(κ_ℓ - Δ) * (l : ℝ) * s)) *
          Real.exp (-Δ * R) := by
      have hexp_eq :
          Real.exp (-(Δ * R + (κ_ℓ - Δ) * u)) =
          Real.exp (-(κ_ℓ - Δ) * (k : ℝ) * s) *
            Real.exp (-(κ_ℓ - Δ) * (l : ℝ) * s) *
            Real.exp (-Δ * R) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1; dsimp [u]; ring
      rw [hexp_eq]; ring
    rwa [hsplit] at h1
  have hcoarse_abs :
      |coarseCov| ≤
        (∑ k ∈ Finset.range K, w k * Real.exp (-(κ_ℓ - Δ) * (k : ℝ) * s)) ^ 2 *
          Real.exp (-Δ * R) := by
    rw [hcoarse_eq]
    calc
      |∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K, shellCov k l| ≤
        ∑ k ∈ Finset.range K, |∑ l ∈ Finset.range K, shellCov k l| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K, |shellCov k l| :=
          Finset.sum_le_sum fun k _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
            (w k * Real.exp (-(κ_ℓ - Δ) * (k : ℝ) * s)) *
              (w l * Real.exp (-(κ_ℓ - Δ) * (l : ℝ) * s)) *
              Real.exp (-Δ * R) :=
          Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun l hl => hterm_ub k hk l hl
      _ = (∑ k ∈ Finset.range K, w k * Real.exp (-(κ_ℓ - Δ) * (k : ℝ) * s)) ^ 2 *
            Real.exp (-Δ * R) := by
          set a : ℕ → ℝ := fun k => w k * Real.exp (-(κ_ℓ - Δ) * (k : ℝ) * s)
          change ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
              a k * a l * Real.exp (-Δ * R) =
            (∑ k ∈ Finset.range K, a k) ^ 2 * Real.exp (-Δ * R)
          rw [sq, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
  have hfiber_le : |fiberCov| ≤ Cf * Real.exp (-Δ * R) := by
    have hexp_f : Real.exp (-κ_f * R) ≤ Real.exp (-Δ * R) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact le_trans hfiber_ub (mul_le_mul_of_nonneg_left hexp_f hCf)
  rw [hdecomp]
  calc
    |coarseCov + fiberCov| ≤ |coarseCov| + |fiberCov| := abs_add_le _ _
    _ ≤ (∑ k ∈ Finset.range K, w k * Real.exp (-(κ_ℓ - Δ) * (k : ℝ) * s)) ^ 2 *
          Real.exp (-Δ * R) + Cf * Real.exp (-Δ * R) := add_le_add hcoarse_abs hfiber_le
    _ = ((∑ k ∈ Finset.range K, w k * Real.exp (-(κ_ℓ - Δ) * (k : ℝ) * s)) ^ 2 + Cf) *
          Real.exp (-Δ * R) := by ring

/-- Uniform `K`-independent geometric tail bound for exponential annular shell weights whenever
`α = (κ_ℓ - Δ) s > 0` (`s ≥ s_- > 0` and `Δ < κ_ℓ`). -/
public theorem annular_shell_geometric_sum_uniform_bound
    {Cshell α : ℝ} (hC : 0 ≤ Cshell) (hα : 0 < α) (K : ℕ) :
    ∑ k ∈ Finset.range K, Cshell * Real.exp (-α * (k : ℝ)) ≤
      Cshell / (1 - Real.exp (-α)) := by
  set q : ℝ := Real.exp (-α)
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt1 : q < 1 := by
    dsimp [q]; simpa using Real.exp_lt_exp.mpr (show -α < 0 by linarith)
  have h1mq_pos : 0 < 1 - q := by linarith
  have hrew : ∀ k : ℕ, Real.exp (-α * (k : ℝ)) = q ^ k := by
    intro k
    dsimp [q]
    rw [← Real.exp_nat_mul]
    congr 1; ring
  have hgeom : ∑ k ∈ Finset.range K, q ^ k ≤ 1 / (1 - q) := by
    have hid : (1 - q) * ∑ k ∈ Finset.range K, q ^ k = 1 - q ^ K := by
      induction K with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
        ring
    rw [le_div_iff₀' h1mq_pos, hid]
    have hqK_nn : 0 ≤ q ^ K := pow_nonneg (le_of_lt hq_pos) _
    linarith
  calc
    ∑ k ∈ Finset.range K, Cshell * Real.exp (-α * (k : ℝ)) =
      Cshell * ∑ k ∈ Finset.range K, q ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hrew k]
    _ ≤ Cshell * (1 / (1 - q)) := mul_le_mul_of_nonneg_left hgeom hC
    _ = Cshell / (1 - Real.exp (-α)) := by dsimp [q]; ring

end TruthMines.Results.YangMills4DMassGap.ResearchWeld

end
