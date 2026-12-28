module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Shared Minimal Hypersurface Jet and Model Definitions

Extracted verbatim from `PrincipalFrameAlgebraAndQuarticProjection.lean`,
`QuarticOmoriYauCascadeEngine.lean`, and `GaussCodazziGeneralFrame5Jet.lean` so that
`Statement.lean` depends only on pure definitions (no proof modules, no `opaque` declarations,
and no unreachable theorems).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.ChernMinimalHypersurfaceSecondGap

open scoped BigOperators Topology

/-- Kronecker delta on `Fin n` valued in `ℝ`. -/
def kroneckerReal {n : ℕ} (i j : Fin n) : ℝ :=
  if i = j then 1 else 0

/-- **Pointwise 4-Jet of a Constant-Scalar-Curvature Minimal Hypersurface in `𝕊ⁿ⁺¹(1)`**:
encodes the principal curvatures `lam i`, first covariant derivatives `h3 i j k = h_{ijk}`,
and second covariant derivatives `h4 i j k l = h_{ijkl}` in a parallel-at-`p` principal
orthonormal frame of an immersed minimal hypersurface `X : Mⁿ → 𝕊ⁿ⁺¹(1)` with constant squared
norm `S = |h|²`, recording the Gauss–Codazzi–Ricci–Peng–Terng identities `(2.1)`, `(2.12)`,
and `(2.13)`. Note that Simons's Laplacian identity `∑_k h_{ijkk} = (n - S) λ_i δ_{ij}` is
**not** assumed as a structure field: it is proved below (`CSCMinimalHypersurfaceJet.simons_laplacian`)
from `ricci_comm`, `h4_symm_base`, `h4_symm_codazzi`, `minimal_covariant_second`, `minimal_trace`,
and `norm_sq` (and `peng_terng_grad_orth` and `peng_terng_fourth_norm` are themselves derived
without any principal-frame assumption from the general-frame 5-jet `GaussCodazziCSCMinimalJet` in
`GaussCodazziGeneralFrame5Jet.lean`). -/
structure CSCMinimalHypersurfaceJet (n : ℕ) (S : ℝ) where
  lam : Fin n → ℝ
  h3 : Fin n → Fin n → Fin n → ℝ
  h4 : Fin n → Fin n → Fin n → Fin n → ℝ
  minimal_trace : ∑ i : Fin n, lam i = 0
  norm_sq : ∑ i : Fin n, (lam i) ^ 2 = S
  codazzi_symm_left : ∀ i j k : Fin n, h3 i j k = h3 j i k
  codazzi_symm_right : ∀ i j k : Fin n, h3 i j k = h3 i k j
  h4_symm_base : ∀ i j k l : Fin n, h4 i j k l = h4 j i k l
  h4_symm_codazzi : ∀ i j k l : Fin n, h4 i j k l = h4 i k j l
  ricci_comm :
    ∀ i j k l : Fin n,
      h4 i j k l - h4 i j l k =
        (lam i - lam j) *
          (kroneckerReal i k * kroneckerReal j l - kroneckerReal i l * kroneckerReal j k) *
          (1 + lam i * lam j)
  minimal_covariant_first : ∀ k : Fin n, ∑ i : Fin n, h3 i i k = 0
  const_scalar_first : ∀ k : Fin n, ∑ i : Fin n, lam i * h3 i i k = 0
  minimal_covariant_second : ∀ k l : Fin n, ∑ i : Fin n, h4 i i k l = 0
  const_scalar_second :
    ∀ k l : Fin n,
      ∑ i : Fin n, lam i * h4 i i k l =
        -∑ i : Fin n, ∑ j : Fin n, h3 i j k * h3 i j l
  peng_terng_grad_orth :
    ∀ l : Fin n,
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, h3 i j k * h4 i j k l = 0
  peng_terng_fourth_norm :
    (n : ℝ) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (h4 i j k l) ^ 2) =
      (((2 * (n : ℝ) + 3) * (S - (n : ℝ)) - ((n : ℝ) + 3) * S) * (S - (n : ℝ)) * S) +
        3 * (n : ℝ) *
          ((∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (lam i) ^ 2 * (h3 i j k) ^ 2) -
            2 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, lam i * lam j * (h3 i j k) ^ 2))

namespace CSCMinimalHypersurfaceJet

/-- Cubic trace `f₃ = ∑_i λ_i³`. -/
def f3 {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) : ℝ :=
  ∑ i : Fin n, (J.lam i) ^ 3

/-- Quartic trace `f₄ = ∑_i λ_i⁴`. -/
def f4 {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) : ℝ :=
  ∑ i : Fin n, (J.lam i) ^ 4

/-- Principal-frame covariant gradient `(∇ f₃)_k = 3 ∑_i λ_i² h_{iik}` of `f₃ = tr(A³)`. -/
def gradF3 {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) (k : Fin n) : ℝ :=
  3 * ∑ i : Fin n, (J.lam i) ^ 2 * J.h3 i i k

/-- Principal-frame covariant gradient `(∇ f₄)_k = 4 ∑_i λ_i³ h_{iik}` of `f₄ = tr(A⁴)`. -/
def gradF4 {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) (k : Fin n) : ℝ :=
  4 * ∑ i : Fin n, (J.lam i) ^ 3 * J.h3 i i k

/-- Principal-frame rough Laplacian `Δ f₃` of `f₃ = tr(A³)`. -/
def lapF3 {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) : ℝ :=
  3 * (∑ i : Fin n, (J.lam i) ^ 2 * (∑ k : Fin n, J.h4 i i k k)) +
    6 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, J.lam i * (J.h3 i j k) ^ 2)

/-- Principal-frame rough Laplacian `Δ f₄` of `f₄ = tr(A⁴)`. -/
def lapF4 {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) : ℝ :=
  4 * (∑ i : Fin n, (J.lam i) ^ 3 * (∑ k : Fin n, J.h4 i i k k)) +
    4 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      ((J.lam i) ^ 2 + J.lam i * J.lam j + (J.lam j) ^ 2) * (J.h3 i j k) ^ 2)

end CSCMinimalHypersurfaceJet

/-- Quartic auxiliary potential `F_{μ0, μ1} = (S / 4) f₄ - (μ0 / 6) f₃² - (μ1 / (12 S³)) f₃⁴`. -/
noncomputable def quarticPotential (S μ0 μ1 : ℝ) {n : ℕ} (J : CSCMinimalHypersurfaceJet n S) : ℝ :=
  (S / 4) * J.f4 - (μ0 / 6) * J.f3 ^ 2 - (μ1 / (12 * S ^ 3)) * J.f3 ^ 4

/-- Principal-frame covariant gradient `(∇ F_{μ0, μ1})_k` via the chain rule on `(f₃, f₄)`. -/
noncomputable def quarticGrad (S μ0 μ1 : ℝ) {n : ℕ} (J : CSCMinimalHypersurfaceJet n S)
    (k : Fin n) : ℝ :=
  (S / 4) * J.gradF4 k - (μ0 / 3) * J.f3 * J.gradF3 k -
    (μ1 / (3 * S ^ 3)) * J.f3 ^ 3 * J.gradF3 k

/-- Principal-frame Laplacian `Δ F_{μ0, μ1}` via the Riemannian chain rule
`Δ(f₃²) = 2 f₃ Δ f₃ + 2 |∇ f₃|²` and `Δ(f₃⁴) = 4 f₃³ Δ f₃ + 12 f₃² |∇ f₃|²`. -/
noncomputable def quarticLaplacian (S μ0 μ1 : ℝ) {n : ℕ}
    (J : CSCMinimalHypersurfaceJet n S) : ℝ :=
  (S / 4) * J.lapF4 -
    (μ0 / 6) * (2 * J.f3 * J.lapF3 + 2 * (∑ k : Fin n, (J.gradF3 k) ^ 2)) -
    (μ1 / (12 * S ^ 3)) *
      (4 * J.f3 ^ 3 * J.lapF3 + 12 * J.f3 ^ 2 * (∑ k : Fin n, (J.gradF3 k) ^ 2))

/-- **Closed (Compact) Constant-Scalar-Curvature Minimal Hypersurface Model in `𝕊ⁿ⁺¹(1)`**:
a nonempty point space equipped with principal-frame 4-jets `jet : Point → CSCMinimalHypersurfaceJet n S`
satisfying the classical elliptic maximum principle on a closed Riemannian manifold for every smooth
quartic trace potential `quarticPotential S μ0 μ1`. -/
structure CompactCSCMinimalHypersurfaceModel (n : ℕ) (S : ℝ) : Type 1 where
  Point : Type
  nonempty_point : Nonempty Point
  jet : Point → CSCMinimalHypersurfaceJet n S
  attains_quartic_max :
    ∀ μ0 μ1 : ℝ, ∃ pMax : Point,
      (∀ p : Point, quarticPotential S μ0 μ1 (jet p) ≤ quarticPotential S μ0 μ1 (jet pMax)) ∧
      (∀ k : Fin n, quarticGrad S μ0 μ1 (jet pMax) k = 0) ∧
      quarticLaplacian S μ0 μ1 (jet pMax) ≤ 0

/-- **Complete Constant-Scalar-Curvature Minimal Hypersurface Model in `𝕊ⁿ⁺¹(1)`**:
a nonempty point space equipped with principal-frame 4-jets `jet : Point → CSCMinimalHypersurfaceJet n S`
satisfying the Omori–Yau generalized maximum principle (with Bolzano–Weierstrass subsequence
extraction in the uniformly bounded principal-frame 4-jet space `|λ|² = S`, `|∇h|² = S(S - n)`,
`|∇²h|² ≤ C(n, S)`): for every `(μ0, μ1)`, there exist a maximizing sequence `seq : ℕ → Point` and
a limit 4-jet `JLim : CSCMinimalHypersurfaceJet n S` such that `(f₃, f₄)` along `seq` converges to
`(JLim.f3, JLim.f4)`, `JLim` bounds `quarticPotential S μ0 μ1` from above across the hypersurface,
`∇ F_{μ0, μ1}(JLim) = 0`, and `Δ F_{μ0, μ1}(JLim) ≤ 0`. -/
structure CompleteCSCMinimalHypersurfaceModel (n : ℕ) (S : ℝ) : Type 1 where
  Point : Type
  nonempty_point : Nonempty Point
  jet : Point → CSCMinimalHypersurfaceJet n S
  omori_yau_quartic_limit :
    ∀ μ0 μ1 : ℝ, ∃ (JLim : CSCMinimalHypersurfaceJet n S) (seq : ℕ → Point),
      Filter.Tendsto (fun m => (jet (seq m)).f3) Filter.atTop (𝓝 JLim.f3) ∧
      Filter.Tendsto (fun m => (jet (seq m)).f4) Filter.atTop (𝓝 JLim.f4) ∧
      (∀ p : Point, quarticPotential S μ0 μ1 (jet p) ≤ quarticPotential S μ0 μ1 JLim) ∧
      (∀ k : Fin n, quarticGrad S μ0 μ1 JLim k = 0) ∧
      quarticLaplacian S μ0 μ1 JLim ≤ 0

/-- Intrinsic Riemann curvature tensor `R_{abcd}` in an arbitrary orthonormal frame via the Gauss
equation for a hypersurface in the unit sphere `𝕊ⁿ⁺¹(1)`:
`R_{abcd} = (δ_{ac} δ_{bd} - δ_{ad} δ_{bc}) + (h_{ac} h_{bd} - h_{ad} h_{bc})`. -/
def gaussCurvR {n : ℕ} (h2 : Fin n → Fin n → ℝ) (a b c d : Fin n) : ℝ :=
  (kroneckerReal a c * kroneckerReal b d - kroneckerReal a d * kroneckerReal b c) +
    (h2 a c * h2 b d - h2 a d * h2 b c)

/-- First covariant derivative `∇_m R_{abcd}` of the Gauss curvature tensor in an arbitrary
parallel-at-`p` orthonormal frame. -/
def gaussCurvR1 {n : ℕ} (h2 : Fin n → Fin n → ℝ) (h3 : Fin n → Fin n → Fin n → ℝ)
    (a b c d m : Fin n) : ℝ :=
  h3 a c m * h2 b d + h2 a c * h3 b d m - h3 a d m * h2 b c - h2 a d * h3 b c m

/-- **General-Orthonormal-Frame 5-Jet of a CSC Minimal Hypersurface in `𝕊ⁿ⁺¹(1)`**:
assumes **no** principal-curvature diagonalization of `h₂` and **no** Simons or Peng–Terng formulas,
recording only Gauss–Codazzi–Ricci commutation and covariant derivatives of `tr(h) = 0` and
`|h|² = S`. -/
structure GaussCodazziCSCMinimalJet (n : ℕ) (S : ℝ) where
  h2 : Fin n → Fin n → ℝ
  h3 : Fin n → Fin n → Fin n → ℝ
  h4 : Fin n → Fin n → Fin n → Fin n → ℝ
  h5 : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ
  h2_symm : ∀ i j : Fin n, h2 i j = h2 j i
  minimal_trace : ∑ i : Fin n, h2 i i = 0
  norm_sq : ∑ i : Fin n, ∑ j : Fin n, (h2 i j) ^ 2 = S
  codazzi_symm_left : ∀ i j k : Fin n, h3 i j k = h3 j i k
  codazzi_symm_right : ∀ i j k : Fin n, h3 i j k = h3 i k j
  h4_symm_12 : ∀ i j k l : Fin n, h4 i j k l = h4 j i k l
  h4_symm_23 : ∀ i j k l : Fin n, h4 i j k l = h4 i k j l
  h5_symm_12 : ∀ i j k l m : Fin n, h5 i j k l m = h5 j i k l m
  h5_symm_23 : ∀ i j k l m : Fin n, h5 i j k l m = h5 i k j l m
  ricci_comm_2 :
    ∀ i j k l : Fin n,
      h4 i j k l - h4 i j l k =
        (∑ p : Fin n, h2 p j * gaussCurvR h2 p i k l) +
          (∑ p : Fin n, h2 i p * gaussCurvR h2 p j k l)
  ricci_comm_2_deriv :
    ∀ i j k l m : Fin n,
      h5 i j k l m - h5 i j l k m =
        (∑ p : Fin n, (h3 p j m * gaussCurvR h2 p i k l +
          h2 p j * gaussCurvR1 h2 h3 p i k l m)) +
        (∑ p : Fin n, (h3 i p m * gaussCurvR h2 p j k l +
          h2 i p * gaussCurvR1 h2 h3 p j k l m))
  ricci_comm_3 :
    ∀ i j k l m : Fin n,
      h5 i j k l m - h5 i j k m l =
        (∑ p : Fin n, h3 p j k * gaussCurvR h2 p i l m) +
        (∑ p : Fin n, h3 i p k * gaussCurvR h2 p j l m) +
        (∑ p : Fin n, h3 i j p * gaussCurvR h2 p k l m)
  minimal_covariant_1 : ∀ k : Fin n, ∑ i : Fin n, h3 i i k = 0
  minimal_covariant_2 : ∀ k l : Fin n, ∑ i : Fin n, h4 i i k l = 0
  minimal_covariant_3 : ∀ k l m : Fin n, ∑ i : Fin n, h5 i i k l m = 0
  const_norm_1 : ∀ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, h2 i j * h3 i j k = 0
  const_norm_2 :
    ∀ k l : Fin n,
      (∑ i : Fin n, ∑ j : Fin n, h2 i j * h4 i j k l) +
        (∑ i : Fin n, ∑ j : Fin n, h3 i j k * h3 i j l) = 0
  const_norm_3 :
    ∀ k l m : Fin n,
      (∑ i : Fin n, ∑ j : Fin n, h2 i j * h5 i j k l m) +
        (∑ i : Fin n, ∑ j : Fin n, h3 i j m * h4 i j k l) +
        (∑ i : Fin n, ∑ j : Fin n, h3 i j k * h4 i j l m) +
        (∑ i : Fin n, ∑ j : Fin n, h3 i j l * h4 i j k m) = 0
  const_grad_laplacian :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (h4 i j k l) ^ 2) +
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, h3 i j k * h5 i j k l l) = 0

namespace GaussCodazziCSCMinimalJet

/-- Frame-invariant cubic contraction `A = ∑_{j,k,p} (∑_i h_{pi} h_{ijk})²`
(equal to `∑_{i,j,k} λ_i² h_{ijk}²` in any principal frame). -/
def genTermA {n : ℕ} {S : ℝ} (G : GaussCodazziCSCMinimalJet n S) : ℝ :=
  ∑ j : Fin n, ∑ k : Fin n, ∑ p : Fin n, (∑ i : Fin n, G.h2 p i * G.h3 i j k) ^ 2

/-- Frame-invariant cubic contraction
`B = ∑_{k,i,j,i',j'} h_{ii'} h_{jj'} h_{ijk} h_{i'j'k}`
(equal to `∑_{i,j,k} λ_i λ_j h_{ijk}²` in any principal frame). -/
def genTermB {n : ℕ} {S : ℝ} (G : GaussCodazziCSCMinimalJet n S) : ℝ :=
  ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ i' : Fin n, ∑ j' : Fin n,
    G.h2 i i' * G.h2 j j' * G.h3 i j k * G.h3 i' j' k

/-- Frame-invariant cubic trace `f₃ = tr(h³) = ∑_{i,j,k} h_{ij} h_{jk} h_{ki}`. -/
def f3 {n : ℕ} {S : ℝ} (G : GaussCodazziCSCMinimalJet n S) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, G.h2 i j * G.h2 j k * G.h2 k i

/-- Frame-invariant quartic trace `f₄ = tr(h⁴) = ∑_{i,j,k,l} h_{ij} h_{jk} h_{kl} h_{li}`. -/
def f4 {n : ℕ} {S : ℝ} (G : GaussCodazziCSCMinimalJet n S) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
    G.h2 i j * G.h2 j k * G.h2 k l * G.h2 l i

/-- Covariant gradient `(∇ f₃)_m = 3 ∑_{i,j,k} h_{ij} h_{jk} h_{kim}` in an arbitrary orthonormal frame. -/
def gradF3 {n : ℕ} {S : ℝ} (G : GaussCodazziCSCMinimalJet n S) (m : Fin n) : ℝ :=
  3 * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, G.h2 i j * G.h2 j k * G.h3 k i m

/-- Covariant gradient `(∇ f₄)_m = 4 ∑_{i,j,k,l} h_{ij} h_{jk} h_{kl} h_{lim}` in an arbitrary
orthonormal frame. -/
def gradF4 {n : ℕ} {S : ℝ} (G : GaussCodazziCSCMinimalJet n S) (m : Fin n) : ℝ :=
  4 * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
    G.h2 i j * G.h2 j k * G.h2 k l * G.h3 l i m

/-- Frame-invariant quadratic-cubic contraction `C = ∑_{a,a',b,c} h_{aa'} h_{abc} h_{a'bc}`
(equal to `∑_{i,j,k} λ_i h_{ijk}²` in any principal frame). -/
def genTermC {n : ℕ} {S : ℝ} (G : GaussCodazziCSCMinimalJet n S) : ℝ :=
  ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, (∑ p : Fin n, G.h2 a p * G.h3 p b c) * G.h3 a b c

/-- Rough Laplacian `Δ f₃` of `f₃ = tr(h³)` in an arbitrary orthonormal frame. -/
def lapF3 {n : ℕ} {S : ℝ} (G : GaussCodazziCSCMinimalJet n S) : ℝ :=
  3 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
    G.h2 i j * G.h2 j k * (∑ l : Fin n, G.h4 k i l l)) +
  6 * G.genTermC

/-- Rough Laplacian `Δ f₄` of `f₄ = tr(h⁴)` in an arbitrary orthonormal frame. -/
def lapF4 {n : ℕ} {S : ℝ} (G : GaussCodazziCSCMinimalJet n S) : ℝ :=
  4 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
    G.h2 i j * G.h2 j k * G.h2 k l * (∑ m : Fin n, G.h4 l i m m)) +
  8 * G.genTermA + 4 * G.genTermB

end GaussCodazziCSCMinimalJet

/-- Quartic auxiliary potential `F_{μ0, μ1}` defined directly on general-frame 5-jets without
diagonalization. -/
noncomputable def genQuarticPotential (S μ0 μ1 : ℝ) {n : ℕ}
    (G : GaussCodazziCSCMinimalJet n S) : ℝ :=
  (S / 4) * G.f4 - (μ0 / 6) * G.f3 ^ 2 - (μ1 / (12 * S ^ 3)) * G.f3 ^ 4

/-- Covariant gradient `∇_m F_{μ0, μ1}` defined directly on general-frame 5-jets. -/
noncomputable def genQuarticGrad (S μ0 μ1 : ℝ) {n : ℕ}
    (G : GaussCodazziCSCMinimalJet n S) (m : Fin n) : ℝ :=
  (S / 4) * G.gradF4 m - (μ0 / 3) * G.f3 * G.gradF3 m -
    (μ1 / (3 * S ^ 3)) * G.f3 ^ 3 * G.gradF3 m

/-- Rough Laplacian `Δ F_{μ0, μ1}` defined directly on general-frame 5-jets. -/
noncomputable def genQuarticLaplacian (S μ0 μ1 : ℝ) {n : ℕ}
    (G : GaussCodazziCSCMinimalJet n S) : ℝ :=
  (S / 4) * G.lapF4 -
    (μ0 / 6) * (2 * G.f3 * G.lapF3 + 2 * (∑ m : Fin n, (G.gradF3 m) ^ 2)) -
    (μ1 / (12 * S ^ 3)) *
      (4 * G.f3 ^ 3 * G.lapF3 + 12 * G.f3 ^ 2 * (∑ m : Fin n, (G.gradF3 m) ^ 2))

/-- **Closed (Compact) General-Frame CSC Minimal Hypersurface Model in `𝕊ⁿ⁺¹(1)`**:
requires **no** principal-frame diagonalization and **no** Simons or Peng–Terng hypotheses,
operating directly on arbitrary-orthonormal-frame 5-jets `GaussCodazziCSCMinimalJet n S`. -/
structure GaussCodazziCompactModel (n : ℕ) (S : ℝ) : Type 1 where
  Point : Type
  nonempty_point : Nonempty Point
  jet : Point → GaussCodazziCSCMinimalJet n S
  attains_quartic_max :
    ∀ μ0 μ1 : ℝ, ∃ pMax : Point,
      (∀ p : Point,
        genQuarticPotential S μ0 μ1 (jet p) ≤ genQuarticPotential S μ0 μ1 (jet pMax)) ∧
      (∀ m : Fin n, genQuarticGrad S μ0 μ1 (jet pMax) m = 0) ∧
      genQuarticLaplacian S μ0 μ1 (jet pMax) ≤ 0

/-- **Complete General-Frame CSC Minimal Hypersurface Model in `𝕊ⁿ⁺¹(1)`**:
Omori–Yau generalized maximum-principle model in arbitrary orthonormal frames, with **no**
principal-frame assumption and **no** Simons or Peng–Terng hypotheses. -/
structure GaussCodazziCompleteModel (n : ℕ) (S : ℝ) : Type 1 where
  Point : Type
  nonempty_point : Nonempty Point
  jet : Point → GaussCodazziCSCMinimalJet n S
  omori_yau_quartic_limit :
    ∀ μ0 μ1 : ℝ, ∃ (GLim : GaussCodazziCSCMinimalJet n S) (seq : ℕ → Point),
      Filter.Tendsto (fun r => (jet (seq r)).f3) Filter.atTop (𝓝 GLim.f3) ∧
      Filter.Tendsto (fun r => (jet (seq r)).f4) Filter.atTop (𝓝 GLim.f4) ∧
      (∀ p : Point, genQuarticPotential S μ0 μ1 (jet p) ≤ genQuarticPotential S μ0 μ1 GLim) ∧
      (∀ m : Fin n, genQuarticGrad S μ0 μ1 GLim m = 0) ∧
      genQuarticLaplacian S μ0 μ1 GLim ≤ 0

end TruthMines.ChernMinimalHypersurfaceSecondGap
