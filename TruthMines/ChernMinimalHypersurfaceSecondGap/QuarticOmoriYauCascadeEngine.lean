import TruthMines.ChernMinimalHypersurfaceSecondGap.CovariantDerivativeAndSymmetrizedHessianBounds

/-!
# Quartic Omori–Yau Sublevel Cascade and Improved Second Pinching Bounds (`S > (21 / 13) n`)

Completes the pure-kernel formalization of our improved second pinching theorems for complete and
compact minimal hypersurface models (`CompleteCSCMinimalHypersurfaceModel`,
`CompactCSCMinimalHypersurfaceModel`) of minimal immersions `X : Mⁿ → 𝕊ⁿ⁺¹(1)` with constant
scalar curvature (`S = |h|²` constant). Note on formalization boundary: because Mathlib does not
yet formalize isometric minimal immersions into spheres or the PDE Omori–Yau maximum principle on
complete Riemannian manifolds, the geometric input is encoded explicitly in the principal-frame
4-jet record `CSCMinimalHypersurfaceJet` and the maximum-principle model structures below, verified
non-vacuous on concrete isoparametric witnesses at `S = 0`, `S = n`, and `S = 2 n` (`n = 3`).

1. **Quartic Auxiliary Potential Family and Exact Principal-Frame Chain-Rule Identities**:
   for `F_{μ0, μ1} = (S / 4) f₄ - (μ0 / 6) f₃² - (μ1 / (12 S³)) f₃⁴`, proves the exact normalized
   decomposition `F_{μ0, μ1} / S³ = 1 / (4 n) + gVal μ0 μ1 (f / S²) (f₃² / S³)` and derives the
   exact principal-frame covariant gradient (`quarticGrad_eq`) and Bochner–Simons Laplacian
   (`quarticLaplacian_eq`) with effective multipliers `μ_eff(s) = μ0 + μ1 s` and
   `ν_eff(s) = μ0 + 3 μ1 s`.
2. **Compact and Complete CSC Minimal Hypersurface Models and Non-Vacuous Isoparametric Witnesses**:
   defines `CompactCSCMinimalHypersurfaceModel n S`, `CompleteCSCMinimalHypersurfaceModel n S`,
   the canonical embedding `CompactCSCMinimalHypersurfaceModel.toCompleteModel`, and three explicit
   non-vacuous isoparametric models (`equatorCompactModel` at `S = 0`,
   `cliffordSymmetricCompactModel` at `S = n = 2 m`, and `cartan3dCompactModel` at `n = 3`,
   `S = 2 n = 6`, `h₁₂₃² = 3`).
3. **Pure-Kernel Coupled `(s, x, ũ)` Rational Cascade Checker and Soundness (`checkCascade_sound`)**:
   implements an exact integer-pair fraction (`Frac`) checker for multi-step quartic-potential
   sublevel propagation over `(s, x, ũ)` and verifies its soundness over `ℝ` against
   `jacobi_uJac_wJac_bound`, `coupled_phiStarMuSq_bound`, and
   `master_symmetrized_quartic_bochner_simons_bound` with zero `native_decide` and zero `sorry`.
4. **Main Second Pinching Theorems**:
   - `second_gap_gt_21_div_13` & `compact_second_gap_gt_21_div_13`: for all `n ≥ 4`, any
     `CompleteCSCMinimalHypersurfaceModel n S` (and hence any `CompactCSCMinimalHypersurfaceModel n S`)
     with `S > n` satisfies `S > (21 / 13) n ≈ 1.6153846 n`, strictly surpassing the
     `S > (8 / 5) n = 1.6000 n` bound of Li–Xu–Xu–Zhao (`arXiv:2611.40480v1`, November 30, 2026)
     and the `S > (3 / 2) n` bound of Cheng–Li–Wei–Yin (`arXiv:2610.05276v2`, October 2026).
   - `second_gap_gt_5_div_3_of_le_8` & `compact_second_gap_gt_5_div_3_of_le_8`: for `4 ≤ n ≤ 8`,
     `S > n` implies `S > (5 / 3) n ≈ 1.6666667 n`.
-/

set_option autoImplicit false

namespace TruthMines.ChernMinimalHypersurfaceSecondGap

open scoped BigOperators Topology

/-! ## Quartic Auxiliary Potentials and Principal-Frame Gradient / Laplacian Identities -/

/-- Effective gradient multiplier `μ_eff(s) = μ0 + μ1 s` at normalized skewness `s = f₃² / S³`. -/
def muEff (μ0 μ1 s : ℝ) : ℝ :=
  μ0 + μ1 * s

/-- Effective Hessian-Laplacian multiplier `ν_eff(s) = μ0 + 3 μ1 s` at `s = f₃² / S³`. -/
def nuEff (μ0 μ1 s : ℝ) : ℝ :=
  μ0 + 3 * μ1 * s

/-- Dimensionless potential excess `g_{μ0, μ1}(x, s) = x / 4 + ((3 - 2 μ0) / 12) s - (μ1 / 12) s²`. -/
noncomputable def gVal (μ0 μ1 x s : ℝ) : ℝ :=
  (1 / 4) * x + ((3 - 2 * μ0) / 12) * s - (μ1 / 12) * s ^ 2

/-- Quartic auxiliary potential `F_{μ0, μ1} = (S / 4) f₄ - (μ0 / 6) f₃² - (μ1 / (12 S³)) f₃⁴`. -/
noncomputable def quarticPotential (S μ0 μ1 : ℝ) {n : ℕ} (J : CSCMinimalHypersurfaceJet n S) : ℝ :=
  (S / 4) * J.f4 - (μ0 / 6) * J.f3 ^ 2 - (μ1 / (12 * S ^ 3)) * J.f3 ^ 4

/-- Exact dimensionless decomposition of `quarticPotential`:
`F_{μ0, μ1}(J) / S³ = 1 / (4 n) + gVal μ0 μ1 (J.fDev / S²) (J.f₃² / S³)`. -/
theorem quarticPotential_div_cube {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    (hn : 0 < n) (hS : 0 < S) (μ0 μ1 : ℝ) :
    quarticPotential S μ0 μ1 J / S ^ 3 =
      1 / (4 * (n : ℝ)) + gVal μ0 μ1 (J.fDev / S ^ 2) (J.f3 ^ 2 / S ^ 3) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  have hS0 : S ≠ 0 := ne_of_gt hS
  have hf4 : J.f4 = J.fDev + J.f3 ^ 2 / S + S ^ 2 / (n : ℝ) := by
    have h := J.fDev_eq hn hS
    linarith
  unfold quarticPotential gVal
  rw [hf4]
  set f3v : ℝ := J.f3
  set fDevv : ℝ := J.fDev
  clear_value f3v fDevv
  field_simp [hn0, hS0]
  ring

theorem gVal_le_iff_quarticPotential_le {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    (hn : 0 < n) (hS : 0 < S) (μ0 μ1 gCap : ℝ) :
    gVal μ0 μ1 (J.fDev / S ^ 2) (J.f3 ^ 2 / S ^ 3) ≤ gCap ↔
      quarticPotential S μ0 μ1 J ≤ S ^ 3 * (1 / (4 * (n : ℝ)) + gCap) := by
  have hS3 : 0 < S ^ 3 := pow_pos hS 3
  have hdecomp := quarticPotential_div_cube J hn hS μ0 μ1
  rw [← div_le_iff₀' hS3, hdecomp]
  constructor <;> intro h <;> linarith

namespace CSCMinimalHypersurfaceJet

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

theorem sum_gradF3_sq_eq {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) :
    (∑ k : Fin n, (J.gradF3 k) ^ 2) = 9 * J.sumDSq := by
  unfold gradF3 sumDSq vecD
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

theorem lapF3_eq {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) :
    J.lapF3 = -3 * (S - (n : ℝ)) * J.f3 + 6 * J.termC := by
  have hsim :
      (∑ i : Fin n, (J.lam i) ^ 2 * (∑ k : Fin n, J.h4 i i k k)) =
        ((n : ℝ) - S) * J.f3 := by
    unfold f3
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [J.simons_laplacian i i, kroneckerReal_self]
    ring
  unfold lapF3 termC
  rw [hsim]
  ring

theorem lapF4_eq {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) :
    J.lapF4 = -4 * (S - (n : ℝ)) * J.f4 + 8 * J.termA + 4 * J.termB := by
  have hsim :
      (∑ i : Fin n, (J.lam i) ^ 3 * (∑ k : Fin n, J.h4 i i k k)) =
        ((n : ℝ) - S) * J.f4 := by
    unfold f4
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [J.simons_laplacian i i, kroneckerReal_self]
    ring
  have hAj :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (J.lam j) ^ 2 * (J.h3 i j k) ^ 2) = J.termA := by
    unfold termA
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun k _ => ?_
    rw [J.codazzi_symm_left i j k]
  have hquad :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          ((J.lam i) ^ 2 + J.lam i * J.lam j + (J.lam j) ^ 2) * (J.h3 i j k) ^ 2) =
        2 * J.termA + J.termB := by
    have hsplit :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            ((J.lam i) ^ 2 + J.lam i * J.lam j + (J.lam j) ^ 2) * (J.h3 i j k) ^ 2) =
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (J.lam i) ^ 2 * (J.h3 i j k) ^ 2) +
            (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, J.lam i * J.lam j * (J.h3 i j k) ^ 2) +
            (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (J.lam j) ^ 2 * (J.h3 i j k) ^ 2) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
    rw [hsplit, hAj]
    unfold termA termB
    ring
  unfold lapF4
  rw [hsim, hquad]
  ring

end CSCMinimalHypersurfaceJet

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

/-- **Exact Quartic-Potential Gradient Identity**:
`∇_k F_{μ0, μ1} = S ∑_i q_{μ_eff(s), i} h_{iik}` with `s = f₃² / S³`. -/
theorem quarticGrad_eq {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    (hS : 0 < S) (μ0 μ1 : ℝ) (k : Fin n) :
    quarticGrad S μ0 μ1 J k =
      S * ∑ i : Fin n, J.qMuVec (muEff μ0 μ1 (J.f3 ^ 2 / S ^ 3)) i * J.h3 i i k := by
  have hS0 : S ≠ 0 := ne_of_gt hS
  unfold quarticGrad CSCMinimalHypersurfaceJet.gradF4 CSCMinimalHypersurfaceJet.gradF3
    CSCMinimalHypersurfaceJet.qMuVec muEff
  have hrhs :
      (∑ i : Fin n,
          ((J.lam i) ^ 3 -
              (μ0 + μ1 * (J.f3 ^ 2 / S ^ 3)) * (J.f3 / S) * (J.lam i) ^ 2) *
            J.h3 i i k) =
        (∑ i : Fin n, (J.lam i) ^ 3 * J.h3 i i k) -
          (μ0 + μ1 * (J.f3 ^ 2 / S ^ 3)) * (J.f3 / S) *
            (∑ i : Fin n, (J.lam i) ^ 2 * J.h3 i i k) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hrhs]
  set s3 : ℝ := ∑ i : Fin n, (J.lam i) ^ 3 * J.h3 i i k
  set s2 : ℝ := ∑ i : Fin n, (J.lam i) ^ 2 * J.h3 i i k
  set f3v : ℝ := J.f3
  clear_value s3 s2 f3v
  field_simp [hS0]
  ring

/-- **Exact Quartic-Potential Bochner–Simons Laplacian Identity**:
`Δ F_{μ0, μ1} = -(S - n) S f₄ + S (2 A + B) - μ_eff(s) (-(S - n) f₃² + 2 f₃ C) - 3 ν_eff(s) ∑ D_l²`
with `μ_eff(s) = μ0 + μ1 s` and `ν_eff(s) = μ0 + 3 μ1 s` (`s = f₃² / S³`). -/
theorem quarticLaplacian_eq {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    (hS : 0 < S) (μ0 μ1 : ℝ) :
    quarticLaplacian S μ0 μ1 J =
      -(S - (n : ℝ)) * S * J.f4 + S * (2 * J.termA + J.termB) -
        muEff μ0 μ1 (J.f3 ^ 2 / S ^ 3) * (-(S - (n : ℝ)) * J.f3 ^ 2 + 2 * J.f3 * J.termC) -
        3 * nuEff μ0 μ1 (J.f3 ^ 2 / S ^ 3) * J.sumDSq := by
  have hS0 : S ≠ 0 := ne_of_gt hS
  unfold quarticLaplacian muEff nuEff
  rw [J.lapF4_eq, J.lapF3_eq, J.sum_gradF3_sq_eq]
  set f3v : ℝ := J.f3
  set f4v : ℝ := J.f4
  set tA : ℝ := J.termA
  set tB : ℝ := J.termB
  set tC : ℝ := J.termC
  set sD : ℝ := J.sumDSq
  clear_value f3v f4v tA tB tC sD
  field_simp [hS0]
  ring

/-! ## Compact and Complete CSC Minimal Hypersurface Models & Isoparametric Witnesses -/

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

/-- Every closed CSC minimal hypersurface model canonically embeds into a complete CSC minimal
hypersurface model via the constant sequence at a global maximizer `pMax`. -/
def CompactCSCMinimalHypersurfaceModel.toCompleteModel {n : ℕ} {S : ℝ}
    (M : CompactCSCMinimalHypersurfaceModel n S) : CompleteCSCMinimalHypersurfaceModel n S where
  Point := M.Point
  nonempty_point := M.nonempty_point
  jet := M.jet
  omori_yau_quartic_limit := fun μ0 μ1 => by
    rcases M.attains_quartic_max μ0 μ1 with ⟨pMax, hSup, hGrad, hLap⟩
    exact ⟨M.jet pMax, fun _ => pMax, tendsto_const_nhds, tendsto_const_nhds, hSup, hGrad, hLap⟩

/-- First non-vacuous compact isoparametric witness: totally geodesic equator `𝕊ⁿ(1) ⊂ 𝕊ⁿ⁺¹(1)`
(`S = 0`). -/
def equatorCompactModel (n : ℕ) : CompactCSCMinimalHypersurfaceModel n 0 where
  Point := Unit
  nonempty_point := ⟨()⟩
  jet := fun _ => equatorJet n
  attains_quartic_max := fun μ0 μ1 => by
    refine ⟨(), fun _ => le_rfl, fun k => ?_, ?_⟩
    · simp [quarticGrad, CSCMinimalHypersurfaceJet.gradF3, CSCMinimalHypersurfaceJet.gradF4,
        equatorJet]
    · simp [quarticLaplacian, CSCMinimalHypersurfaceJet.lapF3, CSCMinimalHypersurfaceJet.lapF4,
        CSCMinimalHypersurfaceJet.gradF3, equatorJet]

/-- Second non-vacuous compact isoparametric witness: symmetric minimal Clifford torus
`𝕊ᵐ(√(1/2)) × 𝕊ᵐ(√(1/2)) ⊂ 𝕊²ᵐ⁺¹(1)` (`n = 2 m`, `S = n`). -/
def cliffordSymmetricCompactModel (m : ℕ) :
    CompactCSCMinimalHypersurfaceModel (m + m) (((m + m : ℕ) : ℝ)) where
  Point := Unit
  nonempty_point := ⟨()⟩
  jet := fun _ => cliffordSymmetricJet m
  attains_quartic_max := fun μ0 μ1 => by
    have hh3 : ∀ i j k : Fin (m + m), (cliffordSymmetricJet m).h3 i j k = 0 := fun _ _ _ => rfl
    have hg3 : ∀ k : Fin (m + m), (cliffordSymmetricJet m).gradF3 k = 0 := by
      intro k; simp [CSCMinimalHypersurfaceJet.gradF3, hh3]
    have hg4 : ∀ k : Fin (m + m), (cliffordSymmetricJet m).gradF4 k = 0 := by
      intro k; simp [CSCMinimalHypersurfaceJet.gradF4, hh3]
    have hC : (cliffordSymmetricJet m).termC = 0 := by
      simp [CSCMinimalHypersurfaceJet.termC, hh3]
    have hA : (cliffordSymmetricJet m).termA = 0 := by
      simp [CSCMinimalHypersurfaceJet.termA, hh3]
    have hB : (cliffordSymmetricJet m).termB = 0 := by
      simp [CSCMinimalHypersurfaceJet.termB, hh3]
    have hl3 : (cliffordSymmetricJet m).lapF3 = 0 := by
      rw [(cliffordSymmetricJet m).lapF3_eq, hC]; ring
    have hl4 : (cliffordSymmetricJet m).lapF4 = 0 := by
      rw [(cliffordSymmetricJet m).lapF4_eq, hA, hB]; ring
    refine ⟨(), fun _ => le_rfl, fun k => ?_, ?_⟩
    · simp [quarticGrad, hg3, hg4]
    · simp [quarticLaplacian, hl3, hl4, hg3]

/-- Third non-vacuous compact isoparametric witness: Cartan's homogeneous minimal hypersurface in
`𝕊⁴(1)` achieving Chern's second discrete value `S = 2 n = 6` at `n = 3`. -/
noncomputable def cartan3dCompactModel : CompactCSCMinimalHypersurfaceModel 3 6 where
  Point := Unit
  nonempty_point := ⟨()⟩
  jet := fun _ => cartan3dJet
  attains_quartic_max := fun μ0 μ1 => by
    have hh3_diag : ∀ i k : Fin 3, cartan3dJet.h3 i i k = 0 := by
      intro i k
      simp [cartan3dJet, cartanJetOfSq, cartanH3Int]
    have hg3 : ∀ k : Fin 3, cartan3dJet.gradF3 k = 0 := by
      intro k; simp [CSCMinimalHypersurfaceJet.gradF3, hh3_diag]
    have hg4 : ∀ k : Fin 3, cartan3dJet.gradF4 k = 0 := by
      intro k; simp [CSCMinimalHypersurfaceJet.gradF4, hh3_diag]
    have hsD : cartan3dJet.sumDSq = 0 := by
      simp [CSCMinimalHypersurfaceJet.sumDSq, CSCMinimalHypersurfaceJet.vecD, hh3_diag]
    have hr2 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hf3 : cartan3dJet.f3 = 0 := by
      unfold CSCMinimalHypersurfaceJet.f3
      rw [Fin.sum_univ_three]
      simp [cartan3dJet, cartanJetOfSq, cartanLamInt]
      ring
    have hf4 : cartan3dJet.f4 = 18 := by
      unfold CSCMinimalHypersurfaceJet.f4
      rw [Fin.sum_univ_three]
      simp only [cartan3dJet, cartanJetOfSq, cartanLamInt]
      have hr4 : (Real.sqrt 3) ^ 4 = 9 := by
        calc (Real.sqrt 3) ^ 4 = ((Real.sqrt 3) ^ 2) ^ 2 := by ring
        _ = 9 := by rw [hr2]; norm_num
      push_cast
      linarith [hr4]
    have hA : cartan3dJet.termA = 36 := by
      unfold CSCMinimalHypersurfaceJet.termA
      simp only [Fin.sum_univ_three, cartan3dJet, cartanJetOfSq, cartanLamInt, cartanH3Int]
      norm_num [Fin.ext_iff, hr2]
    have hB : cartan3dJet.termB = -18 := by
      unfold CSCMinimalHypersurfaceJet.termB
      simp only [Fin.sum_univ_three, cartan3dJet, cartanJetOfSq, cartanLamInt, cartanH3Int]
      norm_num [Fin.ext_iff, hr2]
    refine ⟨(), fun _ => le_rfl, fun k => ?_, ?_⟩
    · simp [quarticGrad, hg3, hg4]
    · rw [quarticLaplacian_eq cartan3dJet (by norm_num) μ0 μ1, hf3, hf4, hA, hB, hsD]
      norm_num

/-- Simons first gap dichotomy on any `CompleteCSCMinimalHypersurfaceModel`:
`S ≤ n` implies `S = 0` or `S = n`. -/
theorem simons_first_gap_complete {n : ℕ} {S : ℝ}
    (M : CompleteCSCMinimalHypersurfaceModel n S) (hle : S ≤ (n : ℝ)) :
    S = 0 ∨ S = (n : ℝ) := by
  rcases M.nonempty_point with ⟨p0⟩
  exact simons_first_gap_dichotomy (M.jet p0) hle

/-- Sublevel closure lemma: any pointwise upper bound on `gVal μ0' μ1'` across `M.Point` transfers
to every Omori–Yau limit jet `JLim` along its convergent sequence `seq : ℕ → M.Point`. -/
theorem gVal_le_of_seq_tendsto {n : ℕ} {S : ℝ}
    (M : CompleteCSCMinimalHypersurfaceModel n S) (hn : 0 < n) (hS : 0 < S)
    (JLim : CSCMinimalHypersurfaceJet n S) (seq : ℕ → M.Point)
    (hf3 : Filter.Tendsto (fun m => (M.jet (seq m)).f3) Filter.atTop (𝓝 JLim.f3))
    (hf4 : Filter.Tendsto (fun m => (M.jet (seq m)).f4) Filter.atTop (𝓝 JLim.f4))
    (μ0' μ1' gCap : ℝ)
    (hBound : ∀ p : M.Point,
      gVal μ0' μ1' ((M.jet p).fDev / S ^ 2) ((M.jet p).f3 ^ 2 / S ^ 3) ≤ gCap) :
    gVal μ0' μ1' (JLim.fDev / S ^ 2) (JLim.f3 ^ 2 / S ^ 3) ≤ gCap := by
  rw [gVal_le_iff_quarticPotential_le JLim hn hS μ0' μ1' gCap]
  have hQ_tendsto :
      Filter.Tendsto (fun m => quarticPotential S μ0' μ1' (M.jet (seq m)))
        Filter.atTop (𝓝 (quarticPotential S μ0' μ1' JLim)) := by
    unfold quarticPotential
    exact ((hf4.const_mul (S / 4)).sub ((hf3.pow 2).const_mul (μ0' / 6))).sub
      ((hf3.pow 4).const_mul (μ1' / (12 * S ^ 3)))
  refine le_of_tendsto hQ_tendsto (Filter.Eventually.of_forall fun m => ?_)
  exact (gVal_le_iff_quarticPotential_le (M.jet (seq m)) hn hS μ0' μ1' gCap).mp (hBound (seq m))

/-! ## Pure-Kernel Integer-Pair Rational (`Frac`) Arithmetic -/

/-- Exact integer-pair fraction `(num, den)` avoiding `Nat.gcd` / `WellFounded.fix` during pure
kernel `decide` reduction. -/
structure Frac where
  num : ℤ
  den : ℤ
  deriving DecidableEq

namespace Frac

noncomputable def toReal (a : Frac) : ℝ :=
  (a.num : ℝ) / (a.den : ℝ)

def posDen (a : Frac) : Bool :=
  decide (0 < a.den)

def fadd (a b : Frac) : Frac :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den⟩

def fsub (a b : Frac) : Frac :=
  ⟨a.num * b.den - b.num * a.den, a.den * b.den⟩

def fmul (a b : Frac) : Frac :=
  ⟨a.num * b.num, a.den * b.den⟩

def fdiv (a b : Frac) : Frac :=
  ⟨a.num * b.den, a.den * b.num⟩

def fle (a b : Frac) : Bool :=
  decide (a.num * b.den ≤ b.num * a.den)

def flt (a b : Frac) : Bool :=
  decide (a.num * b.den < b.num * a.den)

def feq (a b : Frac) : Bool :=
  decide (a.num * b.den = b.num * a.den)

def fmax (a b : Frac) : Frac :=
  if fle a b then b else a

def fmin (a b : Frac) : Frac :=
  if fle a b then a else b

def f0 : Frac := ⟨0, 1⟩
def f1 : Frac := ⟨1, 1⟩
def f2 : Frac := ⟨2, 1⟩
def f3 : Frac := ⟨3, 1⟩
def f4 : Frac := ⟨4, 1⟩
def f5 : Frac := ⟨5, 1⟩
def f8 : Frac := ⟨8, 1⟩
def f15 : Frac := ⟨15, 1⟩
def f24 : Frac := ⟨24, 1⟩
def fhalf : Frac := ⟨1, 2⟩
def fquar : Frac := ⟨1, 4⟩
def f3_8 : Frac := ⟨3, 8⟩
def f3_2 : Frac := ⟨3, 2⟩
def fm3_2 : Frac := ⟨-3, 2⟩
def f8_3 : Frac := ⟨8, 3⟩
def f4_3 : Frac := ⟨4, 3⟩
def f2_3 : Frac := ⟨2, 3⟩
def f1_3 : Frac := ⟨1, 3⟩

theorem posDen_iff (a : Frac) : a.posDen = true ↔ 0 < a.den :=
  decide_eq_true_iff

theorem fadd_den_pos {a b : Frac} (ha : 0 < a.den) (hb : 0 < b.den) : 0 < (fadd a b).den :=
  mul_pos ha hb

theorem fsub_den_pos {a b : Frac} (ha : 0 < a.den) (hb : 0 < b.den) : 0 < (fsub a b).den :=
  mul_pos ha hb

theorem fmul_den_pos {a b : Frac} (ha : 0 < a.den) (hb : 0 < b.den) : 0 < (fmul a b).den :=
  mul_pos ha hb

theorem fdiv_den_pos {a b : Frac} (ha : 0 < a.den) (hbn : 0 < b.num) : 0 < (fdiv a b).den :=
  mul_pos ha hbn

theorem fmax_den_pos {a b : Frac} (ha : 0 < a.den) (hb : 0 < b.den) : 0 < (fmax a b).den := by
  unfold fmax; split_ifs <;> assumption

theorem fmin_den_pos {a b : Frac} (ha : 0 < a.den) (hb : 0 < b.den) : 0 < (fmin a b).den := by
  unfold fmin; split_ifs <;> assumption

theorem toReal_fadd {a b : Frac} (ha : 0 < a.den) (hb : 0 < b.den) :
    (fadd a b).toReal = a.toReal + b.toReal := by
  unfold toReal fadd
  have ha0 : (a.den : ℝ) ≠ 0 := ne_of_gt (Int.cast_pos.mpr ha)
  have hb0 : (b.den : ℝ) ≠ 0 := ne_of_gt (Int.cast_pos.mpr hb)
  push_cast
  field_simp [ha0, hb0]

theorem toReal_fsub {a b : Frac} (ha : 0 < a.den) (hb : 0 < b.den) :
    (fsub a b).toReal = a.toReal - b.toReal := by
  unfold toReal fsub
  have ha0 : (a.den : ℝ) ≠ 0 := ne_of_gt (Int.cast_pos.mpr ha)
  have hb0 : (b.den : ℝ) ≠ 0 := ne_of_gt (Int.cast_pos.mpr hb)
  push_cast
  field_simp [ha0, hb0]

theorem toReal_fmul (a b : Frac) :
    (fmul a b).toReal = a.toReal * b.toReal := by
  unfold toReal fmul
  push_cast
  exact (div_mul_div_comm _ _ _ _).symm

theorem toReal_fdiv {a b : Frac} (ha : 0 < a.den) (hb : 0 < b.den) (hbn : 0 < b.num) :
    (fdiv a b).toReal = a.toReal / b.toReal := by
  unfold toReal fdiv
  have ha0 : (a.den : ℝ) ≠ 0 := ne_of_gt (Int.cast_pos.mpr ha)
  have hb0 : (b.den : ℝ) ≠ 0 := ne_of_gt (Int.cast_pos.mpr hb)
  have hbn0 : (b.num : ℝ) ≠ 0 := ne_of_gt (Int.cast_pos.mpr hbn)
  push_cast
  field_simp [ha0, hb0, hbn0]

theorem fle_iff {a b : Frac} (ha : 0 < a.den) (hb : 0 < b.den) :
    fle a b = true ↔ a.toReal ≤ b.toReal := by
  unfold fle toReal
  rw [decide_eq_true_iff]
  have har : (0 : ℝ) < (a.den : ℝ) := Int.cast_pos.mpr ha
  have hbr : (0 : ℝ) < (b.den : ℝ) := Int.cast_pos.mpr hb
  have ha0 : (a.den : ℝ) ≠ 0 := ne_of_gt har
  have hb0 : (b.den : ℝ) ≠ 0 := ne_of_gt hbr
  have hcast : a.num * b.den ≤ b.num * a.den ↔
      (a.num : ℝ) * (b.den : ℝ) ≤ (b.num : ℝ) * (a.den : ℝ) := by
    exact_mod_cast Iff.rfl
  rw [hcast]
  constructor
  · intro h
    have hm := div_le_div_of_nonneg_right h (le_of_lt (mul_pos har hbr))
    have hl : ((a.num : ℝ) * (b.den : ℝ)) / ((a.den : ℝ) * (b.den : ℝ)) =
        (a.num : ℝ) / (a.den : ℝ) := by field_simp [ha0, hb0]
    have hr : ((b.num : ℝ) * (a.den : ℝ)) / ((a.den : ℝ) * (b.den : ℝ)) =
        (b.num : ℝ) / (b.den : ℝ) := by field_simp [ha0, hb0]
    rwa [hl, hr] at hm
  · intro h
    have hm := mul_le_mul_of_nonneg_right h (le_of_lt (mul_pos har hbr))
    have hl : ((a.num : ℝ) / (a.den : ℝ)) * ((a.den : ℝ) * (b.den : ℝ)) =
        (a.num : ℝ) * (b.den : ℝ) := by field_simp [ha0, hb0]
    have hr : ((b.num : ℝ) / (b.den : ℝ)) * ((a.den : ℝ) * (b.den : ℝ)) =
        (b.num : ℝ) * (a.den : ℝ) := by field_simp [ha0, hb0]
    rwa [hl, hr] at hm

theorem flt_iff {a b : Frac} (ha : 0 < a.den) (hb : 0 < b.den) :
    flt a b = true ↔ a.toReal < b.toReal := by
  unfold flt toReal
  rw [decide_eq_true_iff]
  have har : (0 : ℝ) < (a.den : ℝ) := Int.cast_pos.mpr ha
  have hbr : (0 : ℝ) < (b.den : ℝ) := Int.cast_pos.mpr hb
  have ha0 : (a.den : ℝ) ≠ 0 := ne_of_gt har
  have hb0 : (b.den : ℝ) ≠ 0 := ne_of_gt hbr
  have hcast : a.num * b.den < b.num * a.den ↔
      (a.num : ℝ) * (b.den : ℝ) < (b.num : ℝ) * (a.den : ℝ) := by
    exact_mod_cast Iff.rfl
  rw [hcast]
  constructor
  · intro h
    have hm := div_lt_div_of_pos_right h (mul_pos har hbr)
    have hl : ((a.num : ℝ) * (b.den : ℝ)) / ((a.den : ℝ) * (b.den : ℝ)) =
        (a.num : ℝ) / (a.den : ℝ) := by field_simp [ha0, hb0]
    have hr : ((b.num : ℝ) * (a.den : ℝ)) / ((a.den : ℝ) * (b.den : ℝ)) =
        (b.num : ℝ) / (b.den : ℝ) := by field_simp [ha0, hb0]
    rwa [hl, hr] at hm
  · intro h
    have hm := mul_lt_mul_of_pos_right h (mul_pos har hbr)
    have hl : ((a.num : ℝ) / (a.den : ℝ)) * ((a.den : ℝ) * (b.den : ℝ)) =
        (a.num : ℝ) * (b.den : ℝ) := by field_simp [ha0, hb0]
    have hr : ((b.num : ℝ) / (b.den : ℝ)) * ((a.den : ℝ) * (b.den : ℝ)) =
        (b.num : ℝ) * (a.den : ℝ) := by field_simp [ha0, hb0]
    rwa [hl, hr] at hm

theorem feq_imp {a b : Frac} (ha : 0 < a.den) (hb : 0 < b.den) (h : feq a b = true) :
    a.toReal = b.toReal := by
  unfold feq toReal at *
  rw [decide_eq_true_iff] at h
  have ha0 : (a.den : ℝ) ≠ 0 := ne_of_gt (Int.cast_pos.mpr ha)
  have hb0 : (b.den : ℝ) ≠ 0 := ne_of_gt (Int.cast_pos.mpr hb)
  have hr : (a.num : ℝ) * (b.den : ℝ) = (b.num : ℝ) * (a.den : ℝ) := by exact_mod_cast h
  rw [div_eq_div_iff ha0 hb0]
  exact hr

theorem toReal_fmax {a b : Frac} (ha : 0 < a.den) (hb : 0 < b.den) :
    (fmax a b).toReal = max a.toReal b.toReal := by
  unfold fmax
  split_ifs with h
  · exact (max_eq_right ((fle_iff ha hb).mp h)).symm
  · have hnot : ¬ a.toReal ≤ b.toReal := fun hle => h ((fle_iff ha hb).mpr hle)
    exact (max_eq_left (le_of_lt (lt_of_not_ge hnot))).symm

theorem toReal_fmin {a b : Frac} (ha : 0 < a.den) (hb : 0 < b.den) :
    (fmin a b).toReal = min a.toReal b.toReal := by
  unfold fmin
  split_ifs with h
  · exact (min_eq_left ((fle_iff ha hb).mp h)).symm
  · have hnot : ¬ a.toReal ≤ b.toReal := fun hle => h ((fle_iff ha hb).mpr hle)
    exact (min_eq_right (le_of_lt (lt_of_not_ge hnot))).symm

@[simp] theorem toReal_f0 : f0.toReal = 0 := by unfold f0 toReal; norm_num
@[simp] theorem toReal_f1 : f1.toReal = 1 := by unfold f1 toReal; norm_num
@[simp] theorem toReal_f2 : f2.toReal = 2 := by unfold f2 toReal; norm_num
@[simp] theorem toReal_f3 : f3.toReal = 3 := by unfold f3 toReal; norm_num
@[simp] theorem toReal_f4 : f4.toReal = 4 := by unfold f4 toReal; norm_num
@[simp] theorem toReal_f5 : f5.toReal = 5 := by unfold f5 toReal; norm_num
@[simp] theorem toReal_f8 : f8.toReal = 8 := by unfold f8 toReal; norm_num
@[simp] theorem toReal_f15 : f15.toReal = 15 := by unfold f15 toReal; norm_num
@[simp] theorem toReal_f24 : f24.toReal = 24 := by unfold f24 toReal; norm_num
@[simp] theorem toReal_fhalf : fhalf.toReal = 1 / 2 := by unfold fhalf toReal; norm_num
@[simp] theorem toReal_fquar : fquar.toReal = 1 / 4 := by unfold fquar toReal; norm_num
@[simp] theorem toReal_f3_8 : f3_8.toReal = 3 / 8 := by unfold f3_8 toReal; norm_num
@[simp] theorem toReal_f3_2 : f3_2.toReal = 3 / 2 := by unfold f3_2 toReal; norm_num
@[simp] theorem toReal_fm3_2 : fm3_2.toReal = -(3 / 2) := by unfold fm3_2 toReal; norm_num
@[simp] theorem toReal_f8_3 : f8_3.toReal = 8 / 3 := by unfold f8_3 toReal; norm_num
@[simp] theorem toReal_f4_3 : f4_3.toReal = 4 / 3 := by unfold f4_3 toReal; norm_num
@[simp] theorem toReal_f2_3 : f2_3.toReal = 2 / 3 := by unfold f2_3 toReal; norm_num
@[simp] theorem toReal_f1_3 : f1_3.toReal = 1 / 3 := by unfold f1_3 toReal; norm_num

end Frac

/-! ## Certificate Data Structures and Pure-Kernel Coupled `(s, x, ũ)` Cascade Checker -/

/-- Rational dimension-band parameters enclosing `1 / n`, `1 / (n - 2)`, `αₙ = (n - 2) / (n - 3)`,
and `ρ = n / (n + 2)` across a dimension interval `[nLo, nHi]` or ray `[nLo, ∞)`. -/
structure BandSpec where
  sigA : Frac
  sigB : Frac
  invN2Lo : Frac
  invN2Hi : Frac
  alphaLo : Frac
  rhoLo : Frac
  rhoHi : Frac
  cCubHi : Frac

/-- Verified sublevel upper bound `g_{μ0, μ1}(x, s) ≤ gCap` propagated from an earlier cascade step. -/
structure PrevCap where
  mu0 : Frac
  mu1 : Frac
  gCap : Frac

/-- Sub-box `[ua, ub]` in the signed normalized Jacobi moment
`ũ = (if 0 ≤ f₃ then uJac else -uJac) / (S √S)` carrying per-cell Bochner–Simons test parameters
`(u, vhat, khat, z0)` and rational upper-bound / tangent witnesses
`(wD, Rub, thetaUb, sxUb, c0Wit, numBHi)`. -/
structure UBoxCert where
  ua : Frac
  ub : Frac
  u : Frac
  vhat : Frac
  khat : Frac
  z0 : Frac
  wD : Frac
  Rub : Frac
  thetaUb : Frac
  sxUb : Frac
  c0Wit : Frac
  numBHi : Frac

/-- Certificate box `[xa, xb]` in `x = fDev / S²` covered by a contiguous list of `UBoxCert`s. -/
structure XBoxCert where
  xa : Frac
  xb : Frac
  rtXbHi : Frac
  uBoxes : List UBoxCert

/-- Strip `[sa, sb] ⊆ [0, 1]` in `s = f₃² / S³` with rational square-root enclosure
`[sigLo, sigHi]` (`0 ≤ sigLo`, `sigLo² ≤ sa`, `sb ≤ sigHi²`) covered by `XBoxCert`s. -/
structure SStripCert where
  sa : Frac
  sb : Frac
  sigLo : Frac
  sigHi : Frac
  xBoxes : List XBoxCert

/-- One stage of the Inductive Multi-Function Omori–Yau Sublevel Cascade. -/
structure StepCert where
  mu0 : Frac
  mu1 : Frac
  gTarget : Option Frac
  strips : List SStripCert

open Frac

def ivSqLo (a b : Frac) : Frac :=
  if fle f0 a then fmul a a
  else if fle b f0 then fmul b b
  else f0

def checkBandSpec (bp : BandSpec) : Bool :=
  bp.sigA.posDen && bp.sigB.posDen &&
    bp.invN2Lo.posDen && bp.invN2Hi.posDen &&
    bp.alphaLo.posDen && bp.rhoLo.posDen && bp.rhoHi.posDen && bp.cCubHi.posDen

def checkRhoEndpoint (rho tStar u vhat khat z0 wD Rub : Frac) : Bool :=
  let M_AB := fadd f5 (fmul f4_3 u)
  let P0 := fmul rho wD
  let L1 := fadd
    (fmul rho (fsub (fmul f8 (fmul M_AB (fmul khat khat))) (fmul f2 wD)))
    (fdiv (fsub
      (fmul f4 (fmul (fmul vhat vhat) (fadd f1 (fmul f3 rho))))
      (fmul f4 (fmul (fadd f3 (fmul f2 u)) vhat))) tStar)
  let Q2 := fdiv (fmul f24 (fmul (fmul vhat vhat) rho)) tStar
  let a0 := fadd P0 (fmul Q2 (fmul z0 z0))
  let a1 := fsub L1 (fmul f2 (fmul Q2 z0))
  fle a0 Rub && fle (fadd a0 (fmul fhalf a1)) Rub

def sxCornerFrac (xb YMax alphaLo ue ce : Frac) : Frac :=
  let diff := fsub ue ce
  let aw := fadd (fmul diff diff) (fmul fhalf (fsub YMax (fmul alphaLo (fmul ue ue))))
  fadd f2_3 (fmul f8_3 (fadd xb aw))

def numBCornerFrac (D_over_t c0Wit be ce : Frac) : Frac :=
  fadd (fmul D_over_t (fmul c0Wit c0Wit))
    (fmul f2 (fmul (fsub be (fmul D_over_t c0Wit)) ce))

def termAAtFrac (gamma D tStar dzHi u m : Frac) : Frac :=
  let num := fsub (fmul gamma m) (fmul f2 u)
  let den := fadd (fmul D dzHi) tStar
  fadd (fmul gamma (fsub f1 m)) (fdiv (fmul dzHi (fmul num num)) den)

def checkUBoxPosDen (ubx : UBoxCert) : Bool :=
  ubx.ua.posDen && ubx.ub.posDen && ubx.u.posDen && ubx.vhat.posDen &&
    ubx.khat.posDen && ubx.z0.posDen && ubx.wD.posDen && ubx.Rub.posDen &&
    ubx.thetaUb.posDen && ubx.sxUb.posDen && ubx.c0Wit.posDen && ubx.numBHi.posDen

def checkUBoxDomains (bp : BandSpec) (ubx : UBoxCert) : Bool :=
  checkUBoxPosDen ubx &&
    fle ubx.ua ubx.ub &&
    fle f0 ubx.u && fle ubx.u f3_2 &&
    fle f0 ubx.khat && fle ubx.khat f1 &&
    fle f0 ubx.z0 && fle ubx.z0 fhalf &&
    flt f0 ubx.vhat &&
    fle (fmul ubx.vhat (fadd f1 (fmul f3 bp.rhoHi))) (fadd f3 (fmul f2 ubx.u))

def checkUBoxResidual (sa sb : Frac) (bp : BandSpec) (tStar mu0 mu1 : Frac) (ubx : UBoxCert) :
    Bool :=
  let gamma := fadd f4 (fmul f8_3 ubx.u)
  let M_AB := fadd f5 (fmul f4_3 ubx.u)
  let muLo := fadd mu0 (fmul mu1 sb)
  let muHi := fadd mu0 (fmul mu1 sa)
  let nuHi := fadd mu0 (fmul f3 (fmul mu1 sa))
  let rawWD := fsub (fmul f3 (fmul nuHi gamma))
    (fmul f4 (fmul M_AB (fsub (fmul f2 ubx.khat) (fmul ubx.khat ubx.khat))))
  fle f1 muLo && fle muHi f2 && fle mu1 f0 &&
    fle f0 ubx.wD && fle rawWD ubx.wD && fle f0 ubx.Rub &&
    checkRhoEndpoint bp.rhoLo tStar ubx.u ubx.vhat ubx.khat ubx.z0 ubx.wD ubx.Rub &&
    checkRhoEndpoint bp.rhoHi tStar ubx.u ubx.vhat ubx.khat ubx.z0 ubx.wD ubx.Rub

def wCubHiFrac (sb sigLo sigHi xa rtXbHi : Frac) (bp : BandSpec) (ubx : UBoxCert) : Frac :=
  let remCubHi :=
    fadd (fadd (fsub bp.sigB xa) (fmul fquar sb)) (fmul bp.cCubHi rtXbHi)
  let dCubLo := fsub ubx.ua (fmul (fadd fhalf bp.invN2Hi) sigHi)
  let dCubHi := fsub ubx.ub (fmul (fadd fhalf bp.invN2Lo) sigLo)
  fsub remCubHi (ivSqLo dCubLo dCubHi)

def sxCubHiFrac (sa sigLo sigHi rtXbHi : Frac) (bp : BandSpec) (ubx : UBoxCert) : Frac :=
  let suHi := fmax (fmul sigLo ubx.ub) (fmul sigHi ubx.ub)
  let awxCubHi :=
    fadd (fsub (fadd bp.sigB (fmul bp.cCubHi rtXbHi)) (fmul bp.invN2Lo sa)) suHi
  fadd f2_3 (fmul f8_3 awxCubHi)

def checkUBoxProjAndSx (sa sb sigLo sigHi xb rtXbHi YMax : Frac) (bp : BandSpec) (mu0 mu1 : Frac)
    (wHi : Frac) (ubx : UBoxCert) : Bool :=
  let muLo := fadd mu0 (fmul mu1 sb)
  let muHi := fadd mu0 (fmul mu1 sa)
  let dMuLo := fadd (fsub muLo f1) bp.invN2Lo
  let dMuHi := fadd (fsub muHi f1) bp.invN2Hi
  let VLo := fsub ubx.ua (fmul dMuHi sigHi)
  let VHi := fsub ubx.ub (fmul dMuLo sigLo)
  let VSqLo := ivSqLo VLo VHi
  let denTh := fadd VSqLo wHi
  let cLo := fmul sigLo bp.invN2Lo
  let cHi := fmul sigHi bp.invN2Hi
  fle f0 ubx.thetaUb &&
    (feq ubx.thetaUb f1 || (flt f0 denTh && fle wHi (fmul ubx.thetaUb denTh))) &&
    (feq ubx.sxUb f2 ||
      fle (sxCubHiFrac sa sigLo sigHi rtXbHi bp ubx) ubx.sxUb ||
      (fle (sxCornerFrac xb YMax bp.alphaLo ubx.ua cLo) ubx.sxUb &&
        fle (sxCornerFrac xb YMax bp.alphaLo ubx.ua cHi) ubx.sxUb &&
        fle (sxCornerFrac xb YMax bp.alphaLo ubx.ub cLo) ubx.sxUb &&
        fle (sxCornerFrac xb YMax bp.alphaLo ubx.ub cHi) ubx.sxUb))

def checkUBoxMaster (sa sb sigLo sigHi xa xb : Frac) (bp : BandSpec) (tStar mu0 mu1 : Frac)
    (ubx : UBoxCert) : Bool :=
  let gamma := fadd f4 (fmul f8_3 ubx.u)
  let D := fadd f15 (fmul f4 ubx.u)
  let muLo := fadd mu0 (fmul mu1 sb)
  let muHi := fadd mu0 (fmul mu1 sa)
  let linSig := fsub f1 (fmul f4_3 ubx.u)
  let linSigHi := if fle f0 linSig then fmul linSig bp.sigB else fmul linSig bp.sigA
  let c0Hi := fadd (fsub
    (fmul (fadd (fadd f2 (fmul f3_8 bp.sigB)) (fmul f3_2 (fmul bp.sigB bp.sigB))) tStar) f1)
    linSigHi
  let cxHi := fsub
    (fadd (fdiv (fadd (fsub fm3_2 (fmul f2 ubx.u)) (fmul (fmul ubx.u ubx.u) ubx.sxUb)) tStar) gamma)
    (fmul f4 (fmul ubx.u bp.sigA))
  let slopeX := fadd cxHi (fmul ubx.Rub ubx.thetaUb)
  let xTermHi := fmax (fmul slopeX xa) (fmul slopeX xb)
  let dzLo := fmul f1_3 (fadd (fsub f2 bp.rhoHi) (fmul f2 (fadd xa sa)))
  let dzHi := fmul f1_3 (fadd (fsub f2 bp.rhoLo) (fmul f2 (fadd xb sb)))
  let csHi := fmax (termAAtFrac gamma D tStar dzHi ubx.u muLo)
    (termAAtFrac gamma D tStar dzHi ubx.u muHi)
  let termAHi := if fle f0 csHi then fmul sb csHi else fmul sa csHi
  let bLo := fmul (fsub (fmul gamma muLo) (fmul f2 ubx.u)) sigLo
  let bHi := fmul (fsub (fmul gamma muHi) (fmul f2 ubx.u)) sigHi
  let asLo := fadd ubx.ua (fmul (fsub f1 bp.invN2Hi) sigLo)
  let asHi := fadd ubx.ub (fmul (fsub f1 bp.invN2Lo) sigHi)
  let xasLo := fmin (fmul xa asLo) (fmul xb asLo)
  let xasHi := fmax (fmul xa asHi) (fmul xb asHi)
  let cLo := fsub (fmul tStar (fmul bp.sigA sigLo)) (fmul f4_3 (fmul ubx.u xasHi))
  let cHi := fsub (fmul tStar (fmul bp.sigB sigHi)) (fmul f4_3 (fmul ubx.u xasLo))
  let D_over_t := fdiv D tStar
  let termBHi :=
    if fle f0 ubx.numBHi then fdiv ubx.numBHi (fadd (fmul D dzLo) tStar)
    else fdiv ubx.numBHi (fadd (fmul D dzHi) tStar)
  fle (numBCornerFrac D_over_t ubx.c0Wit bLo cLo) ubx.numBHi &&
    fle (numBCornerFrac D_over_t ubx.c0Wit bLo cHi) ubx.numBHi &&
    fle (numBCornerFrac D_over_t ubx.c0Wit bHi cLo) ubx.numBHi &&
    fle (numBCornerFrac D_over_t ubx.c0Wit bHi cHi) ubx.numBHi &&
    flt (fadd (fadd c0Hi termAHi) (fadd termBHi xTermHi)) f0

def checkUBox (sa sb sigLo sigHi xa xb rtXbHi YMax : Frac) (bp : BandSpec) (tStar mu0 mu1 : Frac)
    (ubx : UBoxCert) : Bool :=
  checkUBoxDomains bp ubx &&
    let wJacHi := fmul fhalf (fsub YMax (fmul bp.alphaLo (ivSqLo ubx.ua ubx.ub)))
    let wCubHi := wCubHiFrac sb sigLo sigHi xa rtXbHi bp ubx
    let wHi := fmin wJacHi wCubHi
    (flt wHi f0 ||
      (checkUBoxResidual sa sb bp tStar mu0 mu1 ubx &&
        checkUBoxProjAndSx sa sb sigLo sigHi xb rtXbHi YMax bp mu0 mu1 wHi ubx &&
        checkUBoxMaster sa sb sigLo sigHi xa xb bp tStar mu0 mu1 ubx))

def checkUBoxChain (sa sb sigLo sigHi xa xb rtXbHi YMax : Frac) (bp : BandSpec)
    (tStar mu0 mu1 : Frac) (curU : Frac) : List UBoxCert → Bool
  | [] => false
  | [ubx] =>
      fle ubx.ua curU && fle f0 ubx.ub &&
        fle YMax (fmul bp.alphaLo (fmul ubx.ub ubx.ub)) &&
        checkUBox sa sb sigLo sigHi xa xb rtXbHi YMax bp tStar mu0 mu1 ubx
  | ubx :: rest =>
      fle ubx.ua curU &&
        checkUBox sa sb sigLo sigHi xa xb rtXbHi YMax bp tStar mu0 mu1 ubx &&
        checkUBoxChain sa sb sigLo sigHi xa xb rtXbHi YMax bp tStar mu0 mu1 ubx.ub rest

def checkXBox (sa sb sigLo sigHi : Frac) (bp : BandSpec) (tStar mu0 mu1 : Frac)
    (box : XBoxCert) : Bool :=
  box.xa.posDen && box.xb.posDen && box.rtXbHi.posDen &&
    fle f0 box.xa && fle box.xa box.xb &&
    fle f0 box.rtXbHi && fle box.xb (fmul box.rtXbHi box.rtXbHi) &&
    let jacBase := fsub (fsub f1 (fmul f2 bp.sigA)) (fmul (fadd f1 bp.invN2Lo) sa)
    let YMax := fsub jacBase (fmul f2 box.xa)
    match box.uBoxes with
    | [] => flt YMax f0
    | u0 :: _ =>
        fle u0.ua f0 && fle YMax (fmul bp.alphaLo (fmul u0.ua u0.ua)) &&
          checkUBoxChain sa sb sigLo sigHi box.xa box.xb box.rtXbHi YMax bp tStar mu0 mu1
            u0.ua box.uBoxes

def applyPrevCapsHi (sa sb sMid : Frac) : List PrevCap → Frac → Frac
  | [], xHi => xHi
  | pc :: rest, xHi =>
      let c2 := fmul pc.mu1 f1_3
      let t0 := fsub (fmul f4 pc.gCap) (fmul c2 (fmul sMid sMid))
      let t1 := fadd (fmul (fsub (fmul f2 pc.mu0) f3) f1_3) (fmul f2 (fmul c2 sMid))
      let ub := fmax (fadd t0 (fmul t1 sa)) (fadd t0 (fmul t1 sb))
      applyPrevCapsHi sa sb sMid rest (fmin xHi ub)

def xStripBounds (sa sb : Frac) (bp : BandSpec) (prevCaps : List PrevCap)
    (mu0 mu1 : Frac) (gTarget : Option Frac) : Frac × Frac :=
  let jacBase := fsub (fsub f1 (fmul f2 bp.sigA)) (fmul (fadd f1 bp.invN2Lo) sa)
  let xHi0 := fdiv jacBase f2
  let sMid := fdiv (fadd sa sb) f2
  let xHi := applyPrevCapsHi sa sb sMid prevCaps xHi0
  let xLo :=
    match gTarget with
    | none => f0
    | some gT =>
        let c0 := fmul f4 gT
        let c1 := fmul (fsub (fmul f2 mu0) f3) f1_3
        let c2 := fmul mu1 f1_3
        let vA := fadd (fadd c0 (fmul c1 sa)) (fmul c2 (fmul sa sa))
        let vB := fadd (fadd c0 (fmul c1 sb)) (fmul c2 (fmul sb sb))
        fmax f0 (fmin vA vB)
  (xLo, xHi)

def checkXBoxChain (sa sb sigLo sigHi : Frac) (bp : BandSpec) (tStar mu0 mu1 : Frac)
    (curX xHi : Frac) : List XBoxCert → Bool
  | [] => false
  | [b] =>
      fle b.xa curX && fle xHi b.xb && checkXBox sa sb sigLo sigHi bp tStar mu0 mu1 b
  | b :: rest =>
      fle b.xa curX && checkXBox sa sb sigLo sigHi bp tStar mu0 mu1 b &&
        checkXBoxChain sa sb sigLo sigHi bp tStar mu0 mu1 b.xb xHi rest

def checkSStrip (bp : BandSpec) (tStar mu0 mu1 : Frac) (prevCaps : List PrevCap)
    (gTarget : Option Frac) (st : SStripCert) : Bool :=
  st.sa.posDen && st.sb.posDen && st.sigLo.posDen && st.sigHi.posDen &&
    fle f0 st.sa && fle st.sa st.sb && fle st.sb f1 &&
    fle f0 st.sigLo && fle st.sigLo st.sigHi &&
    fle (fmul st.sigLo st.sigLo) st.sa && fle st.sb (fmul st.sigHi st.sigHi) &&
    let (xLo, xHi) := xStripBounds st.sa st.sb bp prevCaps mu0 mu1 gTarget
    match st.xBoxes with
    | [] => flt xHi xLo
    | _ => checkXBoxChain st.sa st.sb st.sigLo st.sigHi bp tStar mu0 mu1 xLo xHi st.xBoxes

def checkSStripChain (bp : BandSpec) (tStar mu0 mu1 : Frac) (prevCaps : List PrevCap)
    (gTarget : Option Frac) (curS : Frac) : List SStripCert → Bool
  | [] => false
  | [st] =>
      feq st.sa curS && feq st.sb f1 &&
        checkSStrip bp tStar mu0 mu1 prevCaps gTarget st
  | st :: rest =>
      feq st.sa curS && checkSStrip bp tStar mu0 mu1 prevCaps gTarget st &&
        checkSStripChain bp tStar mu0 mu1 prevCaps gTarget st.sb rest

def checkCascadeAux (bp : BandSpec) (tStar : Frac) (prevCaps : List PrevCap) :
    List StepCert → Bool
  | [] => false
  | [step] =>
      step.mu0.posDen && step.mu1.posDen && fle step.mu1 f0 &&
        step.gTarget.isNone &&
        checkSStripChain bp tStar step.mu0 step.mu1 prevCaps none f0 step.strips
  | step :: rest =>
      match step.gTarget with
      | none => false
      | some gT =>
          step.mu0.posDen && step.mu1.posDen && gT.posDen && fle step.mu1 f0 &&
            checkSStripChain bp tStar step.mu0 step.mu1 prevCaps (some gT) f0 step.strips &&
            checkCascadeAux bp tStar (prevCaps ++ [⟨step.mu0, step.mu1, gT⟩]) rest

def checkCascade (bp : BandSpec) (tStar : Frac) (steps : List StepCert) : Bool :=
  checkBandSpec bp && tStar.posDen && flt f0 tStar && fle tStar fhalf &&
    checkCascadeAux bp tStar [] steps

/-! ## Real-Analytic Soundness of the Coupled `(s, x, ũ)` Cascade Checker -/

/-- Semantic validity of `bp : BandSpec` at dimension `n : ℕ`. -/
def BandValid (bp : BandSpec) (n : ℕ) : Prop :=
  4 ≤ n ∧
    0 ≤ bp.sigA.toReal ∧ bp.sigA.toReal ≤ 1 / (n : ℝ) ∧ 1 / (n : ℝ) ≤ bp.sigB.toReal ∧
    0 ≤ bp.invN2Lo.toReal ∧ bp.invN2Lo.toReal ≤ 1 / ((n : ℝ) - 2) ∧
    1 / ((n : ℝ) - 2) ≤ bp.invN2Hi.toReal ∧ bp.invN2Hi.toReal ≤ 1 ∧
    1 ≤ bp.alphaLo.toReal ∧ bp.alphaLo.toReal ≤ ((n : ℝ) - 2) / ((n : ℝ) - 3) ∧
    bp.alphaLo.toReal ≤ 2 ∧
    0 < bp.rhoLo.toReal ∧ bp.rhoLo.toReal ≤ (n : ℝ) / ((n : ℝ) + 2) ∧
    (n : ℝ) / ((n : ℝ) + 2) ≤ bp.rhoHi.toReal ∧ bp.rhoHi.toReal ≤ 1 ∧
    ((n : ℝ) - 2) / Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) ≤ bp.cCubHi.toReal

/-- Semantic invariant for a list of previously certified sublevel caps on a hypersurface `M`. -/
def PrevCapsHold {n : ℕ} {S : ℝ} (M : CompleteCSCMinimalHypersurfaceModel n S)
    (prevCaps : List PrevCap) : Prop :=
  ∀ pc ∈ prevCaps,
    0 < pc.mu0.den ∧ 0 < pc.mu1.den ∧ 0 < pc.gCap.den ∧ pc.mu1.toReal ≤ 0 ∧
      ∀ p : M.Point,
        gVal pc.mu0.toReal pc.mu1.toReal ((M.jet p).fDev / S ^ 2) ((M.jet p).f3 ^ 2 / S ^ 3) ≤
          pc.gCap.toReal

private theorem affine_le_of_endpoints {a b x c0 c1 B : ℝ}
    (hax : a ≤ x) (hxb : x ≤ b)
    (ha : c0 + c1 * a ≤ B) (hb : c0 + c1 * b ≤ B) :
    c0 + c1 * x ≤ B := by
  by_cases hc : 0 ≤ c1
  · have hm : c1 * x ≤ c1 * b := mul_le_mul_of_nonneg_left hxb hc
    linarith only [hb, hm]
  · push Not at hc
    have hm : c1 * x ≤ c1 * a := mul_le_mul_of_nonpos_left hax (le_of_lt hc)
    linarith only [ha, hm]

private theorem concave_quad_ge_min_endpoints {a b s c0 c1 c2 : ℝ}
    (has : a ≤ s) (hsb : s ≤ b) (hc2 : c2 ≤ 0) :
    min (c0 + c1 * a + c2 * a ^ 2) (c0 + c1 * b + c2 * b ^ 2) ≤ c0 + c1 * s + c2 * s ^ 2 := by
  by_cases hab : a = b
  · have hsa : s = a := le_antisymm (hab ▸ hsb) has
    subst hab hsa
    simp
  · have hlt : a < b := lt_of_le_of_ne (le_trans has hsb) hab
    have hba_pos : 0 < b - a := sub_pos.mpr hlt
    set θ : ℝ := (s - a) / (b - a)
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr has) (le_of_lt hba_pos)
    have hθ1 : θ ≤ 1 := (div_le_one hba_pos).mpr (by linarith only [hsb])
    have hs_eq : s = (1 - θ) * a + θ * b := by
      dsimp only [θ]; field_simp [ne_of_gt hba_pos]; ring
    have hid :
        (c0 + c1 * s + c2 * s ^ 2) -
          ((1 - θ) * (c0 + c1 * a + c2 * a ^ 2) + θ * (c0 + c1 * b + c2 * b ^ 2)) =
          (-c2) * (θ * (1 - θ) * (b - a) ^ 2) := by
      rw [hs_eq]; ring
    have hdiff_nn : 0 ≤ (-c2) * (θ * (1 - θ) * (b - a) ^ 2) :=
      mul_nonneg (by linarith only [hc2])
        (mul_nonneg (mul_nonneg hθ0 (by linarith only [hθ1])) (sq_nonneg _))
    set m : ℝ := min (c0 + c1 * a + c2 * a ^ 2) (c0 + c1 * b + c2 * b ^ 2)
    have hm1 : (1 - θ) * m ≤ (1 - θ) * (c0 + c1 * a + c2 * a ^ 2) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith only [hθ1])
    have hm2 : θ * m ≤ θ * (c0 + c1 * b + c2 * b ^ 2) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hθ0
    linarith only [hid, hdiff_nn, hm1, hm2]

private theorem convex_quad_le_of_endpoints {a b x c0 c1 c2 B : ℝ}
    (hax : a ≤ x) (hxb : x ≤ b) (hc2 : 0 ≤ c2)
    (ha : c0 + c1 * a + c2 * a ^ 2 ≤ B) (hb : c0 + c1 * b + c2 * b ^ 2 ≤ B) :
    c0 + c1 * x + c2 * x ^ 2 ≤ B := by
  have hconc := concave_quad_ge_min_endpoints (c0 := -c0) (c1 := -c1) (c2 := -c2)
    hax hxb (by linarith only [hc2])
  have hmin : -B ≤ min (-c0 + -c1 * a + -c2 * a ^ 2) (-c0 + -c1 * b + -c2 * b ^ 2) :=
    le_min (by linarith only [ha]) (by linarith only [hb])
  linarith only [hconc, hmin]

private theorem ivSqLo_sound {a b : Frac} {z : ℝ}
    (ha : 0 < a.den) (hb : 0 < b.den) (haz : a.toReal ≤ z) (hzb : z ≤ b.toReal) :
    0 < (ivSqLo a b).den ∧ 0 ≤ (ivSqLo a b).toReal ∧ (ivSqLo a b).toReal ≤ z ^ 2 := by
  have hf0_d : (0 : ℤ) < f0.den := by decide
  unfold ivSqLo
  split_ifs with h1 h2
  · have ha0 : 0 ≤ a.toReal := by simpa using (fle_iff hf0_d ha).mp h1
    refine ⟨fmul_den_pos ha ha, ?_, ?_⟩
    · rw [toReal_fmul]; exact mul_self_nonneg _
    · rw [toReal_fmul, sq]; exact mul_self_le_mul_self ha0 haz
  · have hb0 : b.toReal ≤ 0 := by simpa using (fle_iff hb hf0_d).mp h2
    refine ⟨fmul_den_pos hb hb, ?_, ?_⟩
    · rw [toReal_fmul]; exact mul_self_nonneg _
    · rw [toReal_fmul]
      have hnb0 : 0 ≤ -b.toReal := by linarith only [hb0]
      have hnbz : -b.toReal ≤ -z := by linarith only [hzb]
      have hp := mul_self_le_mul_self hnb0 hnbz
      linarith [show (-b.toReal) * (-b.toReal) = b.toReal * b.toReal by ring,
        show (-z) * (-z) = z ^ 2 by ring, hp]
  · exact ⟨hf0_d, by rw [toReal_f0], by rw [toReal_f0]; exact sq_nonneg z⟩

private theorem sxCorner_le_of_four_corners {x xb YMax alpha ua ub u cLo cHi c B : ℝ}
    (hx : x ≤ xb) (halpha : alpha ≤ 2)
    (hua : ua ≤ u) (hub : u ≤ ub) (hcL : cLo ≤ c) (hcH : c ≤ cHi)
    (h00 : 2 / 3 + (8 / 3) * (xb + ((ua - cLo) ^ 2 + (1 / 2) * (YMax - alpha * ua ^ 2))) ≤ B)
    (h01 : 2 / 3 + (8 / 3) * (xb + ((ua - cHi) ^ 2 + (1 / 2) * (YMax - alpha * ua ^ 2))) ≤ B)
    (h10 : 2 / 3 + (8 / 3) * (xb + ((ub - cLo) ^ 2 + (1 / 2) * (YMax - alpha * ub ^ 2))) ≤ B)
    (h11 : 2 / 3 + (8 / 3) * (xb + ((ub - cHi) ^ 2 + (1 / 2) * (YMax - alpha * ub ^ 2))) ≤ B) :
    2 / 3 + (8 / 3) * (x + ((u - c) ^ 2 + (1 / 2) * (YMax - alpha * u ^ 2))) ≤ B := by
  have hid_c : ∀ ue ce : ℝ,
      2 / 3 + (8 / 3) * (xb + ((ue - ce) ^ 2 + (1 / 2) * (YMax - alpha * ue ^ 2))) =
        (2 / 3 + (8 / 3) * (xb + ue ^ 2 + (1 / 2) * (YMax - alpha * ue ^ 2))) +
          (-(16 / 3) * ue) * ce + (8 / 3) * ce ^ 2 := by
    intro ue ce; ring
  have hua_c :
      2 / 3 + (8 / 3) * (xb + ((ua - c) ^ 2 + (1 / 2) * (YMax - alpha * ua ^ 2))) ≤ B := by
    rw [hid_c ua c]
    exact convex_quad_le_of_endpoints hcL hcH (by norm_num)
      (by rwa [← hid_c ua cLo]) (by rwa [← hid_c ua cHi])
  have hub_c :
      2 / 3 + (8 / 3) * (xb + ((ub - c) ^ 2 + (1 / 2) * (YMax - alpha * ub ^ 2))) ≤ B := by
    rw [hid_c ub c]
    exact convex_quad_le_of_endpoints hcL hcH (by norm_num)
      (by rwa [← hid_c ub cLo]) (by rwa [← hid_c ub cHi])
  have hid_u : ∀ ue : ℝ,
      2 / 3 + (8 / 3) * (xb + ((ue - c) ^ 2 + (1 / 2) * (YMax - alpha * ue ^ 2))) =
        (2 / 3 + (8 / 3) * (xb + c ^ 2 + (1 / 2) * YMax)) +
          (-(16 / 3) * c) * ue + ((4 / 3) * (2 - alpha)) * ue ^ 2 := by
    intro ue; ring
  have hu_xb :
      2 / 3 + (8 / 3) * (xb + ((u - c) ^ 2 + (1 / 2) * (YMax - alpha * u ^ 2))) ≤ B := by
    rw [hid_u u]
    exact convex_quad_le_of_endpoints hua hub (by linarith only [halpha])
      (by rwa [← hid_u ua]) (by rwa [← hid_u ub])
  linarith only [hx, hu_xb]

private theorem bilinear_numB_le_of_four_corners {Dt c0 bLo bHi b cLo cHi c B : ℝ}
    (hDt : 0 ≤ Dt) (hbL : bLo ≤ b) (hbH : b ≤ bHi) (hcL : cLo ≤ c) (hcH : c ≤ cHi)
    (h00 : Dt * c0 ^ 2 + 2 * (bLo - Dt * c0) * cLo ≤ B)
    (h01 : Dt * c0 ^ 2 + 2 * (bLo - Dt * c0) * cHi ≤ B)
    (h10 : Dt * c0 ^ 2 + 2 * (bHi - Dt * c0) * cLo ≤ B)
    (h11 : Dt * c0 ^ 2 + 2 * (bHi - Dt * c0) * cHi ≤ B) :
    2 * b * c - Dt * c ^ 2 ≤ B := by
  have htan : 2 * b * c - Dt * c ^ 2 ≤ Dt * c0 ^ 2 + 2 * (b - Dt * c0) * c := by
    have hsq : 0 ≤ Dt * (c - c0) ^ 2 := mul_nonneg hDt (sq_nonneg _)
    have hid : (Dt * c0 ^ 2 + 2 * (b - Dt * c0) * c) - (2 * b * c - Dt * c ^ 2) =
        Dt * (c - c0) ^ 2 := by ring
    linarith only [hsq, hid]
  have hbLo_c : Dt * c0 ^ 2 + 2 * (bLo - Dt * c0) * c ≤ B :=
    affine_le_of_endpoints hcL hcH h00 h01
  have hbHi_c : Dt * c0 ^ 2 + 2 * (bHi - Dt * c0) * c ≤ B :=
    affine_le_of_endpoints hcL hcH h10 h11
  have hid_b : ∀ be : ℝ,
      Dt * c0 ^ 2 + 2 * (be - Dt * c0) * c = (Dt * c0 ^ 2 - 2 * Dt * c0 * c) + (2 * c) * be := by
    intro be; ring
  have hb_c : Dt * c0 ^ 2 + 2 * (b - Dt * c0) * c ≤ B := by
    rw [hid_b b]
    exact affine_le_of_endpoints hbL hbH (by rwa [← hid_b bLo]) (by rwa [← hid_b bHi])
  exact le_trans htan hb_c

private theorem termA_bound_on_strip {γ D tStar u dz dzHi muLo muHi μ : ℝ}
    (hγ_nn : 0 ≤ γ) (hD_pos : 0 < D) (ht_pos : 0 < tStar)
    (hdz_pos : 0 < dz) (hdz_le : dz ≤ dzHi)
    (hmu_lo : muLo ≤ μ) (hmu_hi : μ ≤ muHi) :
    γ * (1 - μ) + dz * (γ * μ - 2 * u) ^ 2 / (D * dz + tStar) ≤
      max (γ * (1 - muLo) + dzHi * (γ * muLo - 2 * u) ^ 2 / (D * dzHi + tStar))
        (γ * (1 - muHi) + dzHi * (γ * muHi - 2 * u) ^ 2 / (D * dzHi + tStar)) := by
  have hdzHi_pos : 0 < dzHi := lt_of_lt_of_le hdz_pos hdz_le
  have hden1 : 0 < D * dz + tStar := add_pos (mul_pos hD_pos hdz_pos) ht_pos
  have hden2 : 0 < D * dzHi + tStar := add_pos (mul_pos hD_pos hdzHi_pos) ht_pos
  have hrat_le : dz / (D * dz + tStar) ≤ dzHi / (D * dzHi + tStar) := by
    rw [div_le_div_iff₀ hden1 hden2]
    have hid : dzHi * (D * dz + tStar) - dz * (D * dzHi + tStar) = (dzHi - dz) * tStar := by ring
    have hnn : 0 ≤ (dzHi - dz) * tStar := mul_nonneg (by linarith only [hdz_le]) (le_of_lt ht_pos)
    linarith only [hid, hnn]
  have hstep1 :
      γ * (1 - μ) + dz * (γ * μ - 2 * u) ^ 2 / (D * dz + tStar) ≤
        γ * (1 - μ) + dzHi * (γ * μ - 2 * u) ^ 2 / (D * dzHi + tStar) := by
    have hr1 : dz * (γ * μ - 2 * u) ^ 2 / (D * dz + tStar) =
        (dz / (D * dz + tStar)) * (γ * μ - 2 * u) ^ 2 := by ring
    have hr2 : dzHi * (γ * μ - 2 * u) ^ 2 / (D * dzHi + tStar) =
        (dzHi / (D * dzHi + tStar)) * (γ * μ - 2 * u) ^ 2 := by ring
    rw [hr1, hr2]
    have hm := mul_le_mul_of_nonneg_right hrat_le (sq_nonneg (γ * μ - 2 * u))
    linarith only [hm]
  set K : ℝ := dzHi / (D * dzHi + tStar)
  have hK_nn : 0 ≤ K := div_nonneg (le_of_lt hdzHi_pos) (le_of_lt hden2)
  have hid_m : ∀ m : ℝ,
      γ * (1 - m) + dzHi * (γ * m - 2 * u) ^ 2 / (D * dzHi + tStar) =
        (γ + 4 * K * u ^ 2) + (-(γ + 4 * K * γ * u)) * m + (K * γ ^ 2) * m ^ 2 := by
    intro m; dsimp only [K]; ring
  set M : ℝ := max (γ * (1 - muLo) + dzHi * (γ * muLo - 2 * u) ^ 2 / (D * dzHi + tStar))
    (γ * (1 - muHi) + dzHi * (γ * muHi - 2 * u) ^ 2 / (D * dzHi + tStar))
  have hstep2 : γ * (1 - μ) + dzHi * (γ * μ - 2 * u) ^ 2 / (D * dzHi + tStar) ≤ M := by
    rw [hid_m μ]
    exact convex_quad_le_of_endpoints hmu_lo hmu_hi (mul_nonneg hK_nn (sq_nonneg γ))
      (by rw [← hid_m muLo]; exact le_max_left _ _)
      (by rw [← hid_m muHi]; exact le_max_right _ _)
  have _ := hγ_nn
  exact le_trans hstep1 hstep2

/-- Soundness of `checkRhoEndpoint` at `rho : Frac`: converts the Boolean endpoint check into the
two real tangent-dominance inequalities at `rho.toReal`. -/
private theorem checkRhoEndpoint_sound
    {rho tStar u vhat khat z0 wD Rub : Frac}
    (hrho : 0 < rho.den) (htStar : 0 < tStar.den) (htStar_num : 0 < tStar.num)
    (hu : 0 < u.den) (hv : 0 < vhat.den) (hk : 0 < khat.den)
    (hz0 : 0 < z0.den) (hwD : 0 < wD.den) (hRub : 0 < Rub.den)
    (hchk : checkRhoEndpoint rho tStar u vhat khat z0 wD Rub = true) :
    let ρr := rho.toReal
    let M_AB := 5 + (4 / 3) * u.toReal
    let P0 := ρr * wD.toReal
    let L1 :=
      ρr * (8 * M_AB * khat.toReal ^ 2 - 2 * wD.toReal) +
        (1 / tStar.toReal) *
          (4 * vhat.toReal ^ 2 * (1 + 3 * ρr) - 4 * (3 + 2 * u.toReal) * vhat.toReal)
    let Q2 := 24 * vhat.toReal ^ 2 * ρr / tStar.toReal
    P0 + Q2 * z0.toReal ^ 2 ≤ Rub.toReal ∧
      (P0 + Q2 * z0.toReal ^ 2) + (1 / 2) * (L1 - 2 * Q2 * z0.toReal) ≤ Rub.toReal := by
  unfold checkRhoEndpoint at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨hc0, hc1⟩
  have hf1 : (0 : ℤ) < f1.den := by decide
  have hf2 : (0 : ℤ) < f2.den := by decide
  have hf3 : (0 : ℤ) < f3.den := by decide
  have hf4 : (0 : ℤ) < f4.den := by decide
  have hf5 : (0 : ℤ) < f5.den := by decide
  have hf8 : (0 : ℤ) < f8.den := by decide
  have hf24 : (0 : ℤ) < f24.den := by decide
  have hf43 : (0 : ℤ) < f4_3.den := by decide
  have hfh : (0 : ℤ) < fhalf.den := by decide
  set Mf := fadd f5 (fmul f4_3 u)
  have hMf_d : 0 < Mf.den := fadd_den_pos hf5 (fmul_den_pos hf43 hu)
  set P0f := fmul rho wD
  have hP0_d : 0 < P0f.den := fmul_den_pos hrho hwD
  set numLf := fsub
    (fmul f4 (fmul (fmul vhat vhat) (fadd f1 (fmul f3 rho))))
    (fmul f4 (fmul (fadd f3 (fmul f2 u)) vhat))
  have hnumL_d : 0 < numLf.den :=
    fsub_den_pos
      (fmul_den_pos hf4 (fmul_den_pos (fmul_den_pos hv hv) (fadd_den_pos hf1 (fmul_den_pos hf3 hrho))))
      (fmul_den_pos hf4 (fmul_den_pos (fadd_den_pos hf3 (fmul_den_pos hf2 hu)) hv))
  set L1f := fadd
    (fmul rho (fsub (fmul f8 (fmul Mf (fmul khat khat))) (fmul f2 wD)))
    (fdiv numLf tStar)
  have hL1_d : 0 < L1f.den :=
    fadd_den_pos
      (fmul_den_pos hrho (fsub_den_pos (fmul_den_pos hf8 (fmul_den_pos hMf_d (fmul_den_pos hk hk)))
        (fmul_den_pos hf2 hwD)))
      (fdiv_den_pos hnumL_d htStar_num)
  set Q2f := fdiv (fmul f24 (fmul (fmul vhat vhat) rho)) tStar
  have hQ2_d : 0 < Q2f.den :=
    fdiv_den_pos (fmul_den_pos hf24 (fmul_den_pos (fmul_den_pos hv hv) hrho)) htStar_num
  set a0f := fadd P0f (fmul Q2f (fmul z0 z0))
  have ha0_d : 0 < a0f.den := fadd_den_pos hP0_d (fmul_den_pos hQ2_d (fmul_den_pos hz0 hz0))
  set a1f := fsub L1f (fmul f2 (fmul Q2f z0))
  have ha1_d : 0 < a1f.den := fsub_den_pos hL1_d (fmul_den_pos hf2 (fmul_den_pos hQ2_d hz0))
  have hr0 : a0f.toReal ≤ Rub.toReal := (fle_iff ha0_d hRub).mp hc0
  have hr1 : (fadd a0f (fmul fhalf a1f)).toReal ≤ Rub.toReal :=
    (fle_iff (fadd_den_pos ha0_d (fmul_den_pos hfh ha1_d)) hRub).mp hc1
  have hP0_eq : P0f.toReal = rho.toReal * wD.toReal := toReal_fmul _ _
  have hQ2_eq : Q2f.toReal = 24 * vhat.toReal ^ 2 * rho.toReal / tStar.toReal := by
    dsimp only [Q2f]
    rw [toReal_fdiv (fmul_den_pos hf24 (fmul_den_pos (fmul_den_pos hv hv) hrho)) htStar htStar_num]
    simp only [toReal_fmul, toReal_f24]
    ring
  have ha0_eq : a0f.toReal = P0f.toReal + Q2f.toReal * z0.toReal ^ 2 := by
    dsimp only [a0f]
    rw [toReal_fadd hP0_d (fmul_den_pos hQ2_d (fmul_den_pos hz0 hz0))]
    simp only [toReal_fmul]
    ring
  have hMf_eq : Mf.toReal = 5 + (4 / 3) * u.toReal := by
    dsimp only [Mf]
    rw [toReal_fadd hf5 (fmul_den_pos hf43 hu), toReal_fmul, toReal_f5, toReal_f4_3]
  have hnumL_eq :
      numLf.toReal =
        4 * vhat.toReal ^ 2 * (1 + 3 * rho.toReal) - 4 * (3 + 2 * u.toReal) * vhat.toReal := by
    dsimp only [numLf]
    rw [toReal_fsub
      (fmul_den_pos hf4 (fmul_den_pos (fmul_den_pos hv hv) (fadd_den_pos hf1 (fmul_den_pos hf3 hrho))))
      (fmul_den_pos hf4 (fmul_den_pos (fadd_den_pos hf3 (fmul_den_pos hf2 hu)) hv))]
    simp only [toReal_fmul]
    rw [toReal_fadd hf1 (fmul_den_pos hf3 hrho), toReal_fadd hf3 (fmul_den_pos hf2 hu)]
    simp only [toReal_fmul, toReal_f1, toReal_f2, toReal_f3, toReal_f4]
    ring
  have hL1_eq :
      L1f.toReal =
        rho.toReal * (8 * Mf.toReal * khat.toReal ^ 2 - 2 * wD.toReal) +
          (1 / tStar.toReal) * numLf.toReal := by
    dsimp only [L1f]
    rw [toReal_fadd
      (fmul_den_pos hrho (fsub_den_pos (fmul_den_pos hf8 (fmul_den_pos hMf_d (fmul_den_pos hk hk)))
        (fmul_den_pos hf2 hwD)))
      (fdiv_den_pos hnumL_d htStar_num)]
    rw [toReal_fmul,
      toReal_fsub (fmul_den_pos hf8 (fmul_den_pos hMf_d (fmul_den_pos hk hk))) (fmul_den_pos hf2 hwD),
      toReal_fdiv hnumL_d htStar htStar_num]
    simp only [toReal_fmul, toReal_f8, toReal_f2]
    ring
  have ha1_eq : a1f.toReal = L1f.toReal - 2 * Q2f.toReal * z0.toReal := by
    dsimp only [a1f]
    rw [toReal_fsub hL1_d (fmul_den_pos hf2 (fmul_den_pos hQ2_d hz0))]
    simp only [toReal_fmul, toReal_f2]
    ring
  have hr1_eq :
      (fadd a0f (fmul fhalf a1f)).toReal = a0f.toReal + (1 / 2) * a1f.toReal := by
    rw [toReal_fadd ha0_d (fmul_den_pos hfh ha1_d), toReal_fmul, toReal_fhalf]
  rw [hr1_eq, ha0_eq, ha1_eq, hL1_eq, hnumL_eq, hMf_eq, hP0_eq, hQ2_eq] at hr1
  rw [ha0_eq, hP0_eq, hQ2_eq] at hr0
  exact ⟨hr0, hr1⟩

/-! ## Signed Normalized Curvature Moments `(sigmaNorm, uTilde)` -/

namespace CSCMinimalHypersurfaceJet

noncomputable def f3Sign {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) : ℝ :=
  if 0 ≤ J.f3 then 1 else -1

noncomputable def sigmaNorm {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) : ℝ :=
  (J.f3Sign * J.f3) / (S * Real.sqrt S)

noncomputable def uTilde {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) : ℝ :=
  (J.f3Sign * J.uJac) / (S * Real.sqrt S)

private theorem f3Sign_sq {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) :
    J.f3Sign ^ 2 = 1 := by
  unfold f3Sign; split_ifs <;> norm_num

private theorem f3Sign_mul_self {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) :
    J.f3Sign * J.f3Sign = 1 := by
  unfold f3Sign; split_ifs <;> norm_num

private theorem s32_pos_and_sq {S : ℝ} (hS : 0 < S) :
    0 < S * Real.sqrt S ∧ (S * Real.sqrt S) ^ 2 = S ^ 3 := by
  refine ⟨mul_pos hS (Real.sqrt_pos.mpr hS), ?_⟩
  rw [mul_pow, Real.sq_sqrt (le_of_lt hS)]; ring

private theorem sigmaNorm_nonneg_and_sq {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    (hS : 0 < S) :
    0 ≤ J.sigmaNorm ∧ J.sigmaNorm ^ 2 = J.f3 ^ 2 / S ^ 3 := by
  rcases s32_pos_and_sq hS with ⟨hs32_pos, hs32_sq⟩
  have hnum_nn : 0 ≤ J.f3Sign * J.f3 := by
    unfold f3Sign; split_ifs with h <;> linarith
  refine ⟨div_nonneg hnum_nn (le_of_lt hs32_pos), ?_⟩
  unfold sigmaNorm
  rw [div_pow, hs32_sq, mul_pow, J.f3Sign_sq, one_mul]

private theorem uTilde_sq_eq {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) (hS : 0 < S) :
    J.uTilde ^ 2 = J.uJac ^ 2 / S ^ 3 := by
  rcases s32_pos_and_sq hS with ⟨_, hs32_sq⟩
  unfold uTilde
  rw [div_pow, hs32_sq, mul_pow, J.f3Sign_sq, one_mul]

private theorem aEff_shift_sq_div_cube {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    (hn : 4 ≤ n) (hS : 0 < S) (c : ℝ) :
    (J.aEff + c * J.f3) ^ 2 / S ^ 3 =
      (J.uTilde + (c - 1 / ((n : ℝ) - 2)) * J.sigmaNorm) ^ 2 := by
  rcases s32_pos_and_sq hS with ⟨hs32_pos, hs32_sq⟩
  have hs32_ne : S * Real.sqrt S ≠ 0 := ne_of_gt hs32_pos
  have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn2_ne : (n : ℝ) - 2 ≠ 0 := by linarith only [hn4_r]
  have hlin :
      (J.f3Sign * (J.aEff + c * J.f3)) / (S * Real.sqrt S) =
        J.uTilde + (c - 1 / ((n : ℝ) - 2)) * J.sigmaNorm := by
    unfold uTilde sigmaNorm aEff
    generalize J.f3Sign = sg, J.uJac = uj, J.f3 = f30, (S * Real.sqrt S) = s32 at hs32_ne ⊢
    field_simp [hs32_ne, hn2_ne]; ring
  rw [← hlin, div_pow, hs32_sq, mul_pow, J.f3Sign_sq, one_mul]

private theorem quad_C_split_sigmaNorm {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    (hn : 4 ≤ n) (hS : 0 < S) (γ μ u tStar D dz : ℝ)
    (htStar0 : tStar ≠ 0) (_hDdz_ne : D * dz + tStar ≠ 0) :
    let x : ℝ := J.fDev / S ^ 2
    let s : ℝ := J.f3 ^ 2 / S ^ 3
    let B_C : ℝ := (γ * μ - 2 * u) * J.f3
    let cs_ts : ℝ := (tStar / (n : ℝ)) * J.f3 - (4 / 3) * u * x * (J.aEff + J.f3)
    let bHat : ℝ := (γ * μ - 2 * u) * J.sigmaNorm
    let cHat : ℝ :=
      (tStar / (n : ℝ)) * J.sigmaNorm -
        (4 / 3) * u * x * (J.uTilde + (1 - 1 / ((n : ℝ) - 2)) * J.sigmaNorm)
    (dz * B_C ^ 2 + 2 * B_C * cs_ts - (D / tStar) * cs_ts ^ 2) / ((D * dz + tStar) * S ^ 3) =
      (dz * (γ * μ - 2 * u) ^ 2 / (D * dz + tStar)) * s +
        (2 * bHat * cHat - (D / tStar) * cHat ^ 2) / (D * dz + tStar) := by
  intro x s B_C cs_ts bHat cHat
  rcases s32_pos_and_sq hS with ⟨hs32_pos, hs32_sq⟩
  have hs32_ne : S * Real.sqrt S ≠ 0 := ne_of_gt hs32_pos
  have hS3_ne : S ^ 3 ≠ 0 := pow_ne_zero 3 (ne_of_gt hS)
  have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn2_ne : (n : ℝ) - 2 ≠ 0 := by linarith only [hn4_r]
  have hb_eq : J.f3Sign * B_C = bHat * (S * Real.sqrt S) := by
    dsimp only [B_C, bHat]
    unfold sigmaNorm
    field_simp [hs32_ne]
  have ha_eq :
      J.f3Sign * (J.aEff + J.f3) =
        (J.uTilde + (1 - 1 / ((n : ℝ) - 2)) * J.sigmaNorm) * (S * Real.sqrt S) := by
    unfold uTilde sigmaNorm aEff
    generalize J.f3Sign = sg, J.uJac = uj, J.f3 = f30, (S * Real.sqrt S) = s32 at hs32_ne ⊢
    field_simp [hs32_ne, hn2_ne]; ring
  have hc_eq : J.f3Sign * cs_ts = cHat * (S * Real.sqrt S) := by
    dsimp only [cs_ts, cHat]
    have hf3_eq : J.f3Sign * J.f3 = J.sigmaNorm * (S * Real.sqrt S) := by
      unfold sigmaNorm; field_simp [hs32_ne]
    linear_combination (tStar / (n : ℝ)) * hf3_eq - (4 / 3) * u * x * ha_eq
  have hBC2 : B_C ^ 2 = (γ * μ - 2 * u) ^ 2 * s * S ^ 3 := by
    dsimp only [B_C, s]; field_simp [hS3_ne]
  have hBcs : B_C * cs_ts = bHat * cHat * S ^ 3 := by
    calc
      B_C * cs_ts = (J.f3Sign * J.f3Sign) * (B_C * cs_ts) := by rw [J.f3Sign_mul_self, one_mul]
      _ = (J.f3Sign * B_C) * (J.f3Sign * cs_ts) := by ring
      _ = (bHat * (S * Real.sqrt S)) * (cHat * (S * Real.sqrt S)) := by rw [hb_eq, hc_eq]
      _ = bHat * cHat * (S * Real.sqrt S) ^ 2 := by ring
      _ = bHat * cHat * S ^ 3 := by rw [hs32_sq]
  have hcs2 : cs_ts ^ 2 = cHat ^ 2 * S ^ 3 := by
    calc
      cs_ts ^ 2 = J.f3Sign ^ 2 * cs_ts ^ 2 := by rw [J.f3Sign_sq, one_mul]
      _ = (J.f3Sign * cs_ts) ^ 2 := by ring
      _ = (cHat * (S * Real.sqrt S)) ^ 2 := by rw [hc_eq]
      _ = cHat ^ 2 * (S * Real.sqrt S) ^ 2 := by ring
      _ = cHat ^ 2 * S ^ 3 := by rw [hs32_sq]
  rw [show 2 * B_C * cs_ts = 2 * (B_C * cs_ts) by ring, hBC2, hBcs, hcs2]
  clear_value x s B_C cs_ts bHat cHat
  field_simp [_hDdz_ne, hS3_ne, htStar0]
  ring

private theorem f3_mul_aEff_div_cube {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    (hn : 4 ≤ n) (hS : 0 < S) :
    (J.f3 * J.aEff) / S ^ 3 =
      J.sigmaNorm * J.uTilde - (1 / ((n : ℝ) - 2)) * (J.f3 ^ 2 / S ^ 3) := by
  rcases s32_pos_and_sq hS with ⟨hs32_pos, hs32_sq⟩
  have hs32_ne : S * Real.sqrt S ≠ 0 := ne_of_gt hs32_pos
  have hS3_ne : S ^ 3 ≠ 0 := ne_of_gt (pow_pos hS 3)
  have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn2_ne : (n : ℝ) - 2 ≠ 0 := by linarith only [hn4_r]
  have hprod :
      J.sigmaNorm * J.uTilde = (J.f3 * J.uJac) / S ^ 3 := by
    unfold sigmaNorm uTilde
    have hnum : (J.f3Sign * J.f3) * (J.f3Sign * J.uJac) = J.f3 * J.uJac := by
      calc
        (J.f3Sign * J.f3) * (J.f3Sign * J.uJac) =
            (J.f3Sign * J.f3Sign) * (J.f3 * J.uJac) := by ring
        _ = J.f3 * J.uJac := by rw [J.f3Sign_mul_self, one_mul]
    rw [div_mul_div_comm, hnum, ← sq, hs32_sq]
  rw [hprod]
  unfold aEff
  field_simp [hS3_ne, hn2_ne]

end CSCMinimalHypersurfaceJet

private theorem wCubHiFrac_sound {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    {sb sigLo sigHi xa rtXbHi : Frac} {bp : BandSpec} {ubx : UBoxCert}
    (hBand : BandValid bp n) (hnS : (n : ℝ) < S)
    (hsigB_d : 0 < bp.sigB.den) (hinvL_d : 0 < bp.invN2Lo.den) (hinvH_d : 0 < bp.invN2Hi.den)
    (hcCub_d : 0 < bp.cCubHi.den)
    (hsb_d : 0 < sb.den) (hsigLo_d : 0 < sigLo.den) (hsigHi_d : 0 < sigHi.den)
    (hxa_d : 0 < xa.den) (hrt_d : 0 < rtXbHi.den)
    (hua_d : 0 < ubx.ua.den) (hub_d : 0 < ubx.ub.den)
    (hsb : J.f3 ^ 2 / S ^ 3 ≤ sb.toReal)
    (hsigLo0 : 0 ≤ sigLo.toReal)
    (hsigLo_le : sigLo.toReal ≤ J.sigmaNorm) (hsigHi_ge : J.sigmaNorm ≤ sigHi.toReal)
    (hax : xa.toReal ≤ J.fDev / S ^ 2)
    (hrt_ge : Real.sqrt (J.fDev / S ^ 2) ≤ rtXbHi.toReal)
    (hua : ubx.ua.toReal ≤ J.uTilde) (hub : J.uTilde ≤ ubx.ub.toReal) :
    0 < (wCubHiFrac sb sigLo sigHi xa rtXbHi bp ubx).den ∧
      J.wJac / S ^ 3 ≤ (wCubHiFrac sb sigLo sigHi xa rtXbHi bp ubx).toReal := by
  rcases hBand with ⟨hn4, _, _, hsigB_ge, hinvL0, hinvL_le, hinvH_ge, _, _, _, _, _, _, _, _, hcCub_ge⟩
  have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hS : 0 < S := lt_trans (by linarith only [hn4_r]) hnS
  have hfh_d : (0 : ℤ) < fhalf.den := by decide
  have hfq_d : (0 : ℤ) < fquar.den := by decide
  unfold wCubHiFrac
  set remf := fadd (fadd (fsub bp.sigB xa) (fmul fquar sb)) (fmul bp.cCubHi rtXbHi)
  have hrem_d : 0 < remf.den :=
    fadd_den_pos (fadd_den_pos (fsub_den_pos hsigB_d hxa_d) (fmul_den_pos hfq_d hsb_d))
      (fmul_den_pos hcCub_d hrt_d)
  set dLof := fsub ubx.ua (fmul (fadd fhalf bp.invN2Hi) sigHi)
  have hdLo_d : 0 < dLof.den :=
    fsub_den_pos hua_d (fmul_den_pos (fadd_den_pos hfh_d hinvH_d) hsigHi_d)
  set dHif := fsub ubx.ub (fmul (fadd fhalf bp.invN2Lo) sigLo)
  have hdHi_d : 0 < dHif.den :=
    fsub_den_pos hub_d (fmul_den_pos (fadd_den_pos hfh_d hinvL_d) hsigLo_d)
  set dVal : ℝ := J.uTilde - (1 / 2 + 1 / ((n : ℝ) - 2)) * J.sigmaNorm
  have hd_lo : dLof.toReal ≤ dVal := by
    dsimp only [dLof, dVal]
    rw [toReal_fsub hua_d (fmul_den_pos (fadd_den_pos hfh_d hinvH_d) hsigHi_d),
      toReal_fmul, toReal_fadd hfh_d hinvH_d, toReal_fhalf]
    have hn2_nn : 0 ≤ 1 / 2 + 1 / ((n : ℝ) - 2) :=
      add_nonneg (by norm_num) (div_nonneg zero_le_one (by linarith only [hn4_r]))
    have hm : (1 / 2 + 1 / ((n : ℝ) - 2)) * J.sigmaNorm ≤
        (1 / 2 + bp.invN2Hi.toReal) * sigHi.toReal :=
      mul_le_mul (by linarith only [hinvH_ge]) hsigHi_ge
        (le_trans hsigLo0 hsigLo_le) (by linarith only [hn2_nn, hinvH_ge])
    linarith only [hua, hm]
  have hd_hi : dVal ≤ dHif.toReal := by
    dsimp only [dHif, dVal]
    rw [toReal_fsub hub_d (fmul_den_pos (fadd_den_pos hfh_d hinvL_d) hsigLo_d),
      toReal_fmul, toReal_fadd hfh_d hinvL_d, toReal_fhalf]
    have hm : (1 / 2 + bp.invN2Lo.toReal) * sigLo.toReal ≤
        (1 / 2 + 1 / ((n : ℝ) - 2)) * J.sigmaNorm :=
      mul_le_mul (by linarith only [hinvL_le]) hsigLo_le hsigLo0
        (add_nonneg (by norm_num) (div_nonneg zero_le_one (by linarith only [hn4_r])))
    linarith only [hub, hm]
  rcases ivSqLo_sound hdLo_d hdHi_d hd_lo hd_hi with ⟨hdSq_d, _, hdSq_le⟩
  refine ⟨fsub_den_pos hrem_d hdSq_d, ?_⟩
  rw [toReal_fsub hrem_d hdSq_d]
  have hrem_eq :
      remf.toReal =
        bp.sigB.toReal - xa.toReal + (1 / 4) * sb.toReal + bp.cCubHi.toReal * rtXbHi.toReal := by
    dsimp only [remf]
    rw [toReal_fadd (fadd_den_pos (fsub_den_pos hsigB_d hxa_d) (fmul_den_pos hfq_d hsb_d))
      (fmul_den_pos hcCub_d hrt_d),
      toReal_fadd (fsub_den_pos hsigB_d hxa_d) (fmul_den_pos hfq_d hsb_d),
      toReal_fsub hsigB_d hxa_d, toReal_fmul, toReal_fmul, toReal_fquar]
  have hd2_eq : (J.aEff - (1 / 2) * J.f3) ^ 2 / S ^ 3 = dVal ^ 2 := by
    have h0 := J.aEff_shift_sq_div_cube hn4 hS (-(1 / 2))
    have hrw1 : J.aEff + (-(1 / 2)) * J.f3 = J.aEff - (1 / 2) * J.f3 := by ring
    have hrw2 : J.uTilde + (-(1 / 2) - 1 / ((n : ℝ) - 2)) * J.sigmaNorm = dVal := by
      dsimp only [dVal]; ring
    rwa [hrw1, hrw2] at h0
  have hwc := J.wJac_div_cube_cubic_bound hn4 hS
  rw [hd2_eq] at hwc
  have hc_nn : 0 ≤ ((n : ℝ) - 2) / Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) :=
    div_nonneg (by linarith only [hn4_r]) (Real.sqrt_nonneg _)
  have hrt_prod :
      (((n : ℝ) - 2) / Real.sqrt ((n : ℝ) * ((n : ℝ) - 1))) * Real.sqrt (J.fDev / S ^ 2) ≤
        bp.cCubHi.toReal * rtXbHi.toReal :=
    mul_le_mul hcCub_ge hrt_ge (Real.sqrt_nonneg _) (le_trans hc_nn hcCub_ge)
  rw [hrem_eq]
  linarith only [hwc, hsigB_ge, hax, hsb, hrt_prod, hdSq_le]

private theorem sxCubHiFrac_sound {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    {sa sigLo sigHi rtXbHi : Frac} {bp : BandSpec} {ubx : UBoxCert}
    (hBand : BandValid bp n) (hnS : (n : ℝ) < S)
    (hsigB_d : 0 < bp.sigB.den) (hinvL_d : 0 < bp.invN2Lo.den) (hcCub_d : 0 < bp.cCubHi.den)
    (hsa_d : 0 < sa.den) (hsigLo_d : 0 < sigLo.den) (hsigHi_d : 0 < sigHi.den)
    (hrt_d : 0 < rtXbHi.den) (hub_d : 0 < ubx.ub.den)
    (hsa0 : 0 ≤ sa.toReal) (has : sa.toReal ≤ J.f3 ^ 2 / S ^ 3)
    (hsigLo_le : sigLo.toReal ≤ J.sigmaNorm) (hsigHi_ge : J.sigmaNorm ≤ sigHi.toReal)
    (hrt_ge : Real.sqrt (J.fDev / S ^ 2) ≤ rtXbHi.toReal)
    (hub : J.uTilde ≤ ubx.ub.toReal) :
    0 < (sxCubHiFrac sa sigLo sigHi rtXbHi bp ubx).den ∧
      2 / 3 + (8 / 3) * (J.fDev / S ^ 2 + (J.aEff ^ 2 + J.wJac) / S ^ 3) ≤
        (sxCubHiFrac sa sigLo sigHi rtXbHi bp ubx).toReal := by
  rcases hBand with ⟨hn4, _, _, hsigB_ge, hinvL0, hinvL_le, _, _, _, _, _, _, _, _, _, hcCub_ge⟩
  have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hS : 0 < S := lt_trans (by linarith only [hn4_r]) hnS
  have hf23_d : (0 : ℤ) < f2_3.den := by decide
  have hf83_d : (0 : ℤ) < f8_3.den := by decide
  unfold sxCubHiFrac
  set suf := fmax (fmul sigLo ubx.ub) (fmul sigHi ubx.ub)
  have hsu_d : 0 < suf.den :=
    fmax_den_pos (fmul_den_pos hsigLo_d hub_d) (fmul_den_pos hsigHi_d hub_d)
  set awxf := fadd (fsub (fadd bp.sigB (fmul bp.cCubHi rtXbHi)) (fmul bp.invN2Lo sa)) suf
  have hawx_d : 0 < awxf.den :=
    fadd_den_pos
      (fsub_den_pos (fadd_den_pos hsigB_d (fmul_den_pos hcCub_d hrt_d))
        (fmul_den_pos hinvL_d hsa_d))
      hsu_d
  refine ⟨fadd_den_pos hf23_d (fmul_den_pos hf83_d hawx_d), ?_⟩
  rw [toReal_fadd hf23_d (fmul_den_pos hf83_d hawx_d), toReal_fmul, toReal_f2_3, toReal_f8_3]
  have hawx_eq :
      awxf.toReal =
        bp.sigB.toReal + bp.cCubHi.toReal * rtXbHi.toReal -
          bp.invN2Lo.toReal * sa.toReal +
          max (sigLo.toReal * ubx.ub.toReal) (sigHi.toReal * ubx.ub.toReal) := by
    dsimp only [awxf, suf]
    rw [toReal_fadd
      (fsub_den_pos (fadd_den_pos hsigB_d (fmul_den_pos hcCub_d hrt_d))
        (fmul_den_pos hinvL_d hsa_d))
      hsu_d,
      toReal_fsub (fadd_den_pos hsigB_d (fmul_den_pos hcCub_d hrt_d))
        (fmul_den_pos hinvL_d hsa_d),
      toReal_fadd hsigB_d (fmul_den_pos hcCub_d hrt_d),
      toReal_fmax (fmul_den_pos hsigLo_d hub_d) (fmul_den_pos hsigHi_d hub_d)]
    simp only [toReal_fmul]
  have hsxc := J.sx_cubic_deviation_bound hn4 hS
  rw [J.f3_mul_aEff_div_cube hn4 hS] at hsxc
  rcases J.sigmaNorm_nonneg_and_sq hS with ⟨hσ_nn, _⟩
  have hsu_le :
      J.sigmaNorm * J.uTilde ≤
        max (sigLo.toReal * ubx.ub.toReal) (sigHi.toReal * ubx.ub.toReal) := by
    have h1 : J.sigmaNorm * J.uTilde ≤ J.sigmaNorm * ubx.ub.toReal :=
      mul_le_mul_of_nonneg_left hub hσ_nn
    have h2 :
        J.sigmaNorm * ubx.ub.toReal ≤
          max (sigLo.toReal * ubx.ub.toReal) (sigHi.toReal * ubx.ub.toReal) := by
      have haff := affine_le_of_endpoints (c0 := 0) (c1 := ubx.ub.toReal)
        (B := max (sigLo.toReal * ubx.ub.toReal) (sigHi.toReal * ubx.ub.toReal))
        hsigLo_le hsigHi_ge
        (by simp [mul_comm])
        (by simp [mul_comm])
      simpa [mul_comm] using haff
    exact le_trans h1 h2
  have hinv_sa :
      bp.invN2Lo.toReal * sa.toReal ≤ (1 / ((n : ℝ) - 2)) * (J.f3 ^ 2 / S ^ 3) :=
    mul_le_mul hinvL_le has hsa0
      (div_nonneg zero_le_one (by linarith only [hn4_r]))
  have hc_nn : 0 ≤ ((n : ℝ) - 2) / Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) :=
    div_nonneg (by linarith only [hn4_r]) (Real.sqrt_nonneg _)
  have hrt_prod :
      (((n : ℝ) - 2) / Real.sqrt ((n : ℝ) * ((n : ℝ) - 1))) * Real.sqrt (J.fDev / S ^ 2) ≤
        bp.cCubHi.toReal * rtXbHi.toReal :=
    mul_le_mul hcCub_ge hrt_ge (Real.sqrt_nonneg _) (le_trans hc_nn hcCub_ge)
  rw [hawx_eq]
  linarith only [hsxc, hsigB_ge, hrt_prod, hinv_sa, hsu_le]

private theorem checkUBoxProjAndSx_sound {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    {sa sb sigLo sigHi xb rtXbHi YMax wHi : Frac} {bp : BandSpec} {mu0 mu1 : Frac} {ubx : UBoxCert}
    (hBand : BandValid bp n) (hnS : (n : ℝ) < S)
    (hbp_chk : checkBandSpec bp = true)
    (hsa_d : 0 < sa.den) (hsb_d : 0 < sb.den)
    (hsigLo_d : 0 < sigLo.den) (hsigHi_d : 0 < sigHi.den)
    (hxb_d : 0 < xb.den) (hrt_d : 0 < rtXbHi.den) (hYMax_d : 0 < YMax.den) (hwHi_d : 0 < wHi.den)
    (hmu0_d : 0 < mu0.den) (hmu1_d : 0 < mu1.den) (hmu1_le : mu1.toReal ≤ 0)
    (hua_d : 0 < ubx.ua.den) (hub_d : 0 < ubx.ub.den)
    (hth_d : 0 < ubx.thetaUb.den) (hsx_d : 0 < ubx.sxUb.den)
    (hmuLo_ge1 : 1 ≤ mu0.toReal + mu1.toReal * sb.toReal)
    (hsa0 : 0 ≤ sa.toReal)
    (has : sa.toReal ≤ J.f3 ^ 2 / S ^ 3) (hsb : J.f3 ^ 2 / S ^ 3 ≤ sb.toReal)
    (hsigLo0 : 0 ≤ sigLo.toReal)
    (hsigLo_le : sigLo.toReal ≤ J.sigmaNorm) (hsigHi_ge : J.sigmaNorm ≤ sigHi.toReal)
    (hx_nn : 0 ≤ J.fDev / S ^ 2) (hxb : J.fDev / S ^ 2 ≤ xb.toReal)
    (hrt_ge : Real.sqrt (J.fDev / S ^ 2) ≤ rtXbHi.toReal)
    (hua : ubx.ua.toReal ≤ J.uTilde) (hub : J.uTilde ≤ ubx.ub.toReal)
    (hjac_Y : bp.alphaLo.toReal * J.uTilde ^ 2 + 2 * (J.wJac / S ^ 3) ≤ YMax.toReal)
    (hwHi_le : J.wJac / S ^ 3 ≤ wHi.toReal)
    (hchk : checkUBoxProjAndSx sa sb sigLo sigHi xb rtXbHi YMax bp mu0 mu1 wHi ubx = true) :
    let μ : ℝ := muEff mu0.toReal mu1.toReal (J.f3 ^ 2 / S ^ 3)
    0 ≤ ubx.thetaUb.toReal ∧
      J.phiStarMuSq μ ≤ ubx.thetaUb.toReal * (J.fDev / S ^ 2) ∧
      min 2 (2 / 3 + (8 / 3) * (J.fDev / S ^ 2 + (J.aEff ^ 2 + J.wJac) / S ^ 3)) ≤
        ubx.sxUb.toReal := by
  intro μ
  have hBand_save := hBand
  unfold checkBandSpec at hbp_chk
  simp only [Bool.and_eq_true, posDen_iff, and_assoc] at hbp_chk
  rcases hbp_chk with ⟨_, hsigB_d, hinvL_d, hinvH_d, halpha_d, _, _, hcCub_d⟩
  rcases hBand with ⟨hn4, _, _, _, hinvL0, hinvL_le, hinvH_ge, _, _, _, halpha_le2, _⟩
  have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hS : 0 < S := lt_trans (by linarith only [hn4_r]) hnS
  have hS3 : 0 < S ^ 3 := pow_pos hS 3
  have hf0_d : (0 : ℤ) < f0.den := by decide
  have hf1_d : (0 : ℤ) < f1.den := by decide
  have hf2_d : (0 : ℤ) < f2.den := by decide
  have hfh_d : (0 : ℤ) < fhalf.den := by decide
  have hf23_d : (0 : ℤ) < f2_3.den := by decide
  have hf83_d : (0 : ℤ) < f8_3.den := by decide
  unfold checkUBoxProjAndSx at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, and_assoc] at hchk
  rcases hchk with ⟨hth_nn_b, hth_cases, hsx_cases⟩
  have hth_nn : 0 ≤ ubx.thetaUb.toReal := by simpa using (fle_iff hf0_d hth_d).mp hth_nn_b
  -- 1. Coupled projection `phiStarMuSq μ ≤ thetaUb * x`:
  have hphi_ub : J.phiStarMuSq μ ≤ ubx.thetaUb.toReal * (J.fDev / S ^ 2) := by
    rcases hth_cases with hth1 | ⟨hden_pos_b, hwHi_le_b⟩
    · rw [feq_imp hth_d hf1_d hth1, toReal_f1, one_mul]
      exact J.phiStarMuSq_le μ
    · set muLof := fadd mu0 (fmul mu1 sb)
      have hmuLo_d : 0 < muLof.den := fadd_den_pos hmu0_d (fmul_den_pos hmu1_d hsb_d)
      set muHif := fadd mu0 (fmul mu1 sa)
      have hmuHi_d : 0 < muHif.den := fadd_den_pos hmu0_d (fmul_den_pos hmu1_d hsa_d)
      set dMuLof := fadd (fsub muLof f1) bp.invN2Lo
      have hdMuL_d : 0 < dMuLof.den := fadd_den_pos (fsub_den_pos hmuLo_d hf1_d) hinvL_d
      set dMuHif := fadd (fsub muHif f1) bp.invN2Hi
      have hdMuH_d : 0 < dMuHif.den := fadd_den_pos (fsub_den_pos hmuHi_d hf1_d) hinvH_d
      set VLof := fsub ubx.ua (fmul dMuHif sigHi)
      have hVLo_d : 0 < VLof.den := fsub_den_pos hua_d (fmul_den_pos hdMuH_d hsigHi_d)
      set VHif := fsub ubx.ub (fmul dMuLof sigLo)
      have hVHi_d : 0 < VHif.den := fsub_den_pos hub_d (fmul_den_pos hdMuL_d hsigLo_d)
      set VSqLof := ivSqLo VLof VHif
      set denThf := fadd VSqLof wHi
      have hmu_lo : muLof.toReal ≤ μ := by
        dsimp only [muLof, μ, muEff]
        rw [toReal_fadd hmu0_d (fmul_den_pos hmu1_d hsb_d), toReal_fmul]
        have hm := mul_le_mul_of_nonpos_left hsb hmu1_le
        linarith only [hm]
      have hmu_hi : μ ≤ muHif.toReal := by
        dsimp only [muHif, μ, muEff]
        rw [toReal_fadd hmu0_d (fmul_den_pos hmu1_d hsa_d), toReal_fmul]
        have hm := mul_le_mul_of_nonpos_left has hmu1_le
        linarith only [hm]
      have hdMuL_eq : dMuLof.toReal = muLof.toReal - 1 + bp.invN2Lo.toReal := by
        dsimp only [dMuLof]
        rw [toReal_fadd (fsub_den_pos hmuLo_d hf1_d) hinvL_d, toReal_fsub hmuLo_d hf1_d, toReal_f1]
      have hdMuH_eq : dMuHif.toReal = muHif.toReal - 1 + bp.invN2Hi.toReal := by
        dsimp only [dMuHif]
        rw [toReal_fadd (fsub_den_pos hmuHi_d hf1_d) hinvH_d, toReal_fsub hmuHi_d hf1_d, toReal_f1]
      have hmuLo_eq : muLof.toReal = mu0.toReal + mu1.toReal * sb.toReal := by
        dsimp only [muLof]; rw [toReal_fadd hmu0_d (fmul_den_pos hmu1_d hsb_d), toReal_fmul]
      have hdMuL_nn : 0 ≤ dMuLof.toReal := by
        rw [hdMuL_eq, hmuLo_eq]; linarith only [hmuLo_ge1, hinvL0]
      have hdMu_lo : dMuLof.toReal ≤ μ - 1 + 1 / ((n : ℝ) - 2) := by
        rw [hdMuL_eq]; linarith only [hmu_lo, hinvL_le]
      have hdMu_hi : μ - 1 + 1 / ((n : ℝ) - 2) ≤ dMuHif.toReal := by
        rw [hdMuH_eq]; linarith only [hmu_hi, hinvH_ge]
      have hsub_lo : dMuLof.toReal * sigLo.toReal ≤ (μ - 1 + 1 / ((n : ℝ) - 2)) * J.sigmaNorm :=
        mul_le_mul hdMu_lo hsigLo_le hsigLo0 (le_trans hdMuL_nn hdMu_lo)
      have hsub_hi : (μ - 1 + 1 / ((n : ℝ) - 2)) * J.sigmaNorm ≤ dMuHif.toReal * sigHi.toReal :=
        mul_le_mul hdMu_hi hsigHi_ge (le_trans hsigLo0 hsigLo_le)
          (le_trans (le_trans hdMuL_nn hdMu_lo) hdMu_hi)
      set V : ℝ := J.uTilde - (μ - 1 + 1 / ((n : ℝ) - 2)) * J.sigmaNorm
      have hV_lo : VLof.toReal ≤ V := by
        dsimp only [VLof, V]
        rw [toReal_fsub hua_d (fmul_den_pos hdMuH_d hsigHi_d), toReal_fmul]
        linarith only [hua, hsub_hi]
      have hV_hi : V ≤ VHif.toReal := by
        dsimp only [VHif, V]
        rw [toReal_fsub hub_d (fmul_den_pos hdMuL_d hsigLo_d), toReal_fmul]
        linarith only [hub, hsub_lo]
      rcases ivSqLo_sound hVLo_d hVHi_d hV_lo hV_hi with ⟨hVSq_d, _, hVSq_le⟩
      have hdenTh_d : 0 < denThf.den := fadd_den_pos hVSq_d hwHi_d
      have hdenTh_pos : 0 < denThf.toReal := by
        simpa using (flt_iff hf0_d hdenTh_d).mp hden_pos_b
      have hwHi_prod : wHi.toReal ≤ ubx.thetaUb.toReal * denThf.toReal := by
        rw [← toReal_fmul]
        exact (fle_iff hwHi_d (fmul_den_pos hth_d hdenTh_d)).mp hwHi_le_b
      have hdenTh_eq : denThf.toReal = VSqLof.toReal + wHi.toReal :=
        toReal_fadd hVSq_d hwHi_d
      have hV2_eq : (J.aEff + (1 - μ) * J.f3) ^ 2 / S ^ 3 = V ^ 2 := by
        have h := J.aEff_shift_sq_div_cube hn4 hS (1 - μ)
        have hv_rw : J.uTilde + ((1 - μ) - 1 / ((n : ℝ) - 2)) * J.sigmaNorm = V := by
          dsimp only [V]; ring
        rwa [hv_rw] at h
      have hwJac_ub : J.wJac ≤ S ^ 3 * wHi.toReal := by
        have hm := (div_le_iff₀' hS3).mp hwHi_le
        linarith only [hm]
      have hcoup := J.coupled_phiStarMuSq_bound (by omega) hS μ (S ^ 3 * wHi.toReal) hwJac_ub
      have hcoup_div :
          (V ^ 2 + wHi.toReal) * J.phiStarMuSq μ ≤ (J.fDev / S ^ 2) * wHi.toReal := by
        have hdiv := div_le_div_of_nonneg_right hcoup (le_of_lt hS3)
        have hl :
            (((J.aEff + (1 - μ) * J.f3) ^ 2 + S ^ 3 * wHi.toReal) * J.phiStarMuSq μ) / S ^ 3 =
              (((J.aEff + (1 - μ) * J.f3) ^ 2 / S ^ 3) + wHi.toReal) * J.phiStarMuSq μ := by
          field_simp [ne_of_gt hS3]
        have hr : ((J.fDev / S ^ 2) * (S ^ 3 * wHi.toReal)) / S ^ 3 =
            (J.fDev / S ^ 2) * wHi.toReal := by
          field_simp [ne_of_gt hS3]
        rw [hl, hr, hV2_eq] at hdiv
        exact hdiv
      have hφ_nn : 0 ≤ J.phiStarMuSq μ := J.phiStarMuSq_nonneg μ
      have hden_φ : denThf.toReal * J.phiStarMuSq μ ≤ wHi.toReal * (J.fDev / S ^ 2) := by
        rw [hdenTh_eq]
        have hm := mul_le_mul_of_nonneg_right hVSq_le hφ_nn
        linarith only [hcoup_div, hm]
      have hmul_x : wHi.toReal * (J.fDev / S ^ 2) ≤
          (ubx.thetaUb.toReal * denThf.toReal) * (J.fDev / S ^ 2) :=
        mul_le_mul_of_nonneg_right hwHi_prod hx_nn
      have hmul_den :
          denThf.toReal * J.phiStarMuSq μ ≤
            denThf.toReal * (ubx.thetaUb.toReal * (J.fDev / S ^ 2)) := by
        linarith [show (ubx.thetaUb.toReal * denThf.toReal) * (J.fDev / S ^ 2) =
          denThf.toReal * (ubx.thetaUb.toReal * (J.fDev / S ^ 2)) by ring, hden_φ, hmul_x]
      exact le_of_mul_le_mul_left hmul_den hdenTh_pos
  -- 2. Coupled `sxCoeff ≤ sxUb`:
  have hsx_ub :
      min 2 (2 / 3 + (8 / 3) * (J.fDev / S ^ 2 + (J.aEff ^ 2 + J.wJac) / S ^ 3)) ≤
        ubx.sxUb.toReal := by
    rcases hsx_cases with (hsx2 | hsx_cub_b) | ⟨hc00, hc01, hc10, hc11⟩
    · rw [feq_imp hsx_d hf2_d hsx2, toReal_f2]
      exact min_le_left _ _
    · refine le_trans (min_le_right _ _) ?_
      rcases sxCubHiFrac_sound J hBand_save hnS hsigB_d hinvL_d hcCub_d hsa_d hsigLo_d hsigHi_d
        hrt_d hub_d hsa0 has hsigLo_le hsigHi_ge hrt_ge hub with ⟨hsxCub_d, hsxCub_le⟩
      exact le_trans hsxCub_le ((fle_iff hsxCub_d hsx_d).mp hsx_cub_b)
    · refine le_trans (min_le_right _ _) ?_
      set cLof := fmul sigLo bp.invN2Lo
      have hcLo_d : 0 < cLof.den := fmul_den_pos hsigLo_d hinvL_d
      set cHif := fmul sigHi bp.invN2Hi
      have hcHi_d : 0 < cHif.den := fmul_den_pos hsigHi_d hinvH_d
      have hsx_corner : ∀ (ue ce : Frac), 0 < ue.den → 0 < ce.den →
          fle (sxCornerFrac xb YMax bp.alphaLo ue ce) ubx.sxUb = true →
          2 / 3 + (8 / 3) * (xb.toReal +
            ((ue.toReal - ce.toReal) ^ 2 +
              (1 / 2) * (YMax.toReal - bp.alphaLo.toReal * ue.toReal ^ 2))) ≤
            ubx.sxUb.toReal := by
        intro ue ce hue hce hfle
        have hd_diff : 0 < (fsub ue ce).den := fsub_den_pos hue hce
        have hd_aw : 0 < (fadd (fmul (fsub ue ce) (fsub ue ce))
            (fmul fhalf (fsub YMax (fmul bp.alphaLo (fmul ue ue))))).den :=
          fadd_den_pos (fmul_den_pos hd_diff hd_diff)
            (fmul_den_pos hfh_d (fsub_den_pos hYMax_d (fmul_den_pos halpha_d (fmul_den_pos hue hue))))
        have hd_tot : 0 < (sxCornerFrac xb YMax bp.alphaLo ue ce).den :=
          fadd_den_pos hf23_d (fmul_den_pos hf83_d (fadd_den_pos hxb_d hd_aw))
        have hr := (fle_iff hd_tot hsx_d).mp hfle
        unfold sxCornerFrac at hr
        rw [toReal_fadd hf23_d (fmul_den_pos hf83_d (fadd_den_pos hxb_d hd_aw)),
          toReal_fmul, toReal_fadd hxb_d hd_aw,
          toReal_fadd (fmul_den_pos hd_diff hd_diff)
            (fmul_den_pos hfh_d (fsub_den_pos hYMax_d (fmul_den_pos halpha_d (fmul_den_pos hue hue)))),
          toReal_fmul, toReal_fsub hue hce, toReal_fmul,
          toReal_fsub hYMax_d (fmul_den_pos halpha_d (fmul_den_pos hue hue)),
          toReal_fmul, toReal_fmul, toReal_f2_3, toReal_f8_3, toReal_fhalf] at hr
        linarith [show (ue.toReal - ce.toReal) * (ue.toReal - ce.toReal) =
            (ue.toReal - ce.toReal) ^ 2 by ring,
          show ue.toReal * ue.toReal = ue.toReal ^ 2 by ring, hr]
      have hc_lo : cLof.toReal ≤ J.sigmaNorm * (1 / ((n : ℝ) - 2)) := by
        dsimp only [cLof]; rw [toReal_fmul]
        exact mul_le_mul hsigLo_le hinvL_le hinvL0 (le_trans hsigLo0 hsigLo_le)
      have hc_hi : J.sigmaNorm * (1 / ((n : ℝ) - 2)) ≤ cHif.toReal := by
        dsimp only [cHif]; rw [toReal_fmul]
        have hn2_nn : 0 ≤ 1 / ((n : ℝ) - 2) := div_nonneg zero_le_one (by linarith only [hn4_r])
        exact mul_le_mul hsigHi_ge hinvH_ge hn2_nn (le_trans (le_trans hsigLo0 hsigLo_le) hsigHi_ge)
      have haEff_sq :
          J.aEff ^ 2 / S ^ 3 = (J.uTilde - J.sigmaNorm * (1 / ((n : ℝ) - 2))) ^ 2 := by
        have h0 := J.aEff_shift_sq_div_cube hn4 hS 0
        have hrw1 : J.aEff + 0 * J.f3 = J.aEff := by ring
        have hrw2 : J.uTilde + (0 - 1 / ((n : ℝ) - 2)) * J.sigmaNorm =
            J.uTilde - J.sigmaNorm * (1 / ((n : ℝ) - 2)) := by ring
        rwa [hrw1, hrw2] at h0
      have haw_le :
          (J.aEff ^ 2 + J.wJac) / S ^ 3 ≤
            (J.uTilde - J.sigmaNorm * (1 / ((n : ℝ) - 2))) ^ 2 +
              (1 / 2) * (YMax.toReal - bp.alphaLo.toReal * J.uTilde ^ 2) := by
        rw [add_div, haEff_sq]
        linarith only [hjac_Y]
      have h4c := sxCorner_le_of_four_corners hxb halpha_le2 hua hub hc_lo hc_hi
        (hsx_corner ubx.ua cLof hua_d hcLo_d hc00)
        (hsx_corner ubx.ua cHif hua_d hcHi_d hc01)
        (hsx_corner ubx.ub cLof hub_d hcLo_d hc10)
        (hsx_corner ubx.ub cHif hub_d hcHi_d hc11)
      linarith only [haw_le, h4c]
  exact ⟨hth_nn, hphi_ub, hsx_ub⟩

private theorem pos_num_of_pos_toReal {a : Frac} (hd : 0 < a.den) (hr : 0 < a.toReal) :
    0 < a.num := by
  unfold toReal at hr
  have hm := mul_pos hr (Int.cast_pos.mpr hd)
  rw [div_mul_cancel₀ _ (ne_of_gt (Int.cast_pos.mpr hd))] at hm
  exact Int.cast_pos.mp hm

private theorem x_mul_as_bounds {xa xb x asLo asHi asVal : ℝ}
    (hxa0 : 0 ≤ xa) (hax : xa ≤ x) (hxb : x ≤ xb)
    (hasL : asLo ≤ asVal) (hasH : asVal ≤ asHi) :
    min (xa * asLo) (xb * asLo) ≤ x * asVal ∧
      x * asVal ≤ max (xa * asHi) (xb * asHi) := by
  have hx0 : 0 ≤ x := le_trans hxa0 hax
  refine ⟨?_, ?_⟩
  · have h1 : x * asLo ≤ x * asVal := mul_le_mul_of_nonneg_left hasL hx0
    by_cases hL : 0 ≤ asLo
    · exact le_trans (min_le_left _ _) (le_trans (mul_le_mul_of_nonneg_right hax hL) h1)
    · push Not at hL
      exact le_trans (min_le_right _ _)
        (le_trans (mul_le_mul_of_nonpos_right hxb (le_of_lt hL)) h1)
  · have h1 : x * asVal ≤ x * asHi := mul_le_mul_of_nonneg_left hasH hx0
    by_cases hH : 0 ≤ asHi
    · exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_right hxb hH) (le_max_right _ _))
    · push Not at hH
      exact le_trans h1
        (le_trans (mul_le_mul_of_nonpos_right hax (le_of_lt hH)) (le_max_left _ _))

private theorem checkUBoxMaster_sound {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    {sa sb sigLo sigHi xa xb : Frac} {bp : BandSpec} {tStar mu0 mu1 : Frac} {ubx : UBoxCert}
    (hBand : BandValid bp n) (hnS : (n : ℝ) < S)
    (hbp_chk : checkBandSpec bp = true)
    (htStar_d : 0 < tStar.den) (htStar_num : 0 < tStar.num)
    (hsa_d : 0 < sa.den) (hsb_d : 0 < sb.den)
    (hsigLo_d : 0 < sigLo.den) (hsigHi_d : 0 < sigHi.den)
    (hxa_d : 0 < xa.den) (hxb_d : 0 < xb.den)
    (hmu0_d : 0 < mu0.den) (hmu1_d : 0 < mu1.den) (hmu1_le : mu1.toReal ≤ 0)
    (hua_d : 0 < ubx.ua.den) (hub_d : 0 < ubx.ub.den) (hu_d : 0 < ubx.u.den)
    (hRub_d : 0 < ubx.Rub.den) (hth_d : 0 < ubx.thetaUb.den) (hsx_d : 0 < ubx.sxUb.den)
    (hc0W_d : 0 < ubx.c0Wit.den) (hnumB_d : 0 < ubx.numBHi.den)
    (hu0 : 0 ≤ ubx.u.toReal) (hRub_nn : 0 ≤ ubx.Rub.toReal)
    (hmuLo_ge1 : 1 ≤ mu0.toReal + mu1.toReal * sb.toReal)
    (hsa0 : 0 ≤ sa.toReal) (has : sa.toReal ≤ J.f3 ^ 2 / S ^ 3)
    (hsb : J.f3 ^ 2 / S ^ 3 ≤ sb.toReal)
    (hsigLo0 : 0 ≤ sigLo.toReal)
    (hsigLo_le : sigLo.toReal ≤ J.sigmaNorm) (hsigHi_ge : J.sigmaNorm ≤ sigHi.toReal)
    (hxa0 : 0 ≤ xa.toReal) (hax : xa.toReal ≤ J.fDev / S ^ 2)
    (hxb : J.fDev / S ^ 2 ≤ xb.toReal)
    (hua : ubx.ua.toReal ≤ J.uTilde) (hub : J.uTilde ≤ ubx.ub.toReal)
    (hphi_ub :
      J.phiStarMuSq (muEff mu0.toReal mu1.toReal (J.f3 ^ 2 / S ^ 3)) ≤
        ubx.thetaUb.toReal * (J.fDev / S ^ 2))
    (hsx_ub :
      min 2 (2 / 3 + (8 / 3) * (J.fDev / S ^ 2 + (J.aEff ^ 2 + J.wJac) / S ^ 3)) ≤
        ubx.sxUb.toReal)
    (hchk : checkUBoxMaster sa sb sigLo sigHi xa xb bp tStar mu0 mu1 ubx = true) :
    let x : ℝ := J.fDev / S ^ 2
    let s : ℝ := J.f3 ^ 2 / S ^ 3
    let μ : ℝ := muEff mu0.toReal mu1.toReal s
    let γ : ℝ := 4 + (8 / 3) * ubx.u.toReal
    let D : ℝ := 15 + 4 * ubx.u.toReal
    let dz : ℝ := (2 - (n : ℝ) / ((n : ℝ) + 2) + 2 * (x + s)) / 3
    let sxCoeff : ℝ := min 2 (2 / 3 + (8 / 3) * (x + (J.aEff ^ 2 + J.wJac) / S ^ 3))
    let B_C : ℝ := (γ * μ - 2 * ubx.u.toReal) * J.f3
    let cs_ts : ℝ :=
      (tStar.toReal / (n : ℝ)) * J.f3 - (4 / 3) * ubx.u.toReal * x * (J.aEff + J.f3)
    ((2 + 3 / (8 * (n : ℝ)) + 3 / (2 * (n : ℝ) ^ 2)) * tStar.toReal -
        (1 - 1 / (n : ℝ) + 4 * ubx.u.toReal / (3 * (n : ℝ)))) +
      γ * (1 - μ) * s +
      (dz * B_C ^ 2 + 2 * B_C * cs_ts - (D / tStar.toReal) * cs_ts ^ 2) /
        ((D * dz + tStar.toReal) * S ^ 3) +
      ((-(3 / 2 + 2 * ubx.u.toReal) + ubx.u.toReal ^ 2 * sxCoeff) / tStar.toReal +
        γ - 4 * ubx.u.toReal / (n : ℝ)) * x +
      ubx.Rub.toReal * J.phiStarMuSq μ < 0 := by
  intro x s μ γ D dz sxCoeff B_C cs_ts
  unfold checkBandSpec at hbp_chk
  simp only [Bool.and_eq_true, posDen_iff, and_assoc] at hbp_chk
  rcases hbp_chk with ⟨hsigA_d, hsigB_d, hinvL_d, hinvH_d, _, hrhoL_d, hrhoH_d, _⟩
  rcases hBand with ⟨hn4, _, hsigA_le, hsigB_ge, hinvL0, hinvL_le, hinvH_ge, hinvH_le1,
    _, _, _, _, hrhoLo_le, hrhoHi_ge, hrhoHi_le1, _⟩
  have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hS : 0 < S := lt_trans (by linarith only [hn4_r]) hnS
  have htStar_pos : 0 < tStar.toReal :=
    div_pos (Int.cast_pos.mpr htStar_num) (Int.cast_pos.mpr htStar_d)
  have hf0_d : (0 : ℤ) < f0.den := by decide
  have hf1_d : (0 : ℤ) < f1.den := by decide
  have hf2_d : (0 : ℤ) < f2.den := by decide
  have hf4_d : (0 : ℤ) < f4.den := by decide
  have hf15_d : (0 : ℤ) < f15.den := by decide
  have hf38_d : (0 : ℤ) < f3_8.den := by decide
  have hf32_d : (0 : ℤ) < f3_2.den := by decide
  have hfm32_d : (0 : ℤ) < fm3_2.den := by decide
  have hf83_d : (0 : ℤ) < f8_3.den := by decide
  have hf43_d : (0 : ℤ) < f4_3.den := by decide
  have hf13_d : (0 : ℤ) < f1_3.den := by decide
  unfold checkUBoxMaster at hchk
  simp only [Bool.and_eq_true, and_assoc] at hchk
  rcases hchk with ⟨hnb00, hnb01, hnb10, hnb11, htot_lt_b⟩
  set gammaf := fadd f4 (fmul f8_3 ubx.u)
  have hgam_d : 0 < gammaf.den := fadd_den_pos hf4_d (fmul_den_pos hf83_d hu_d)
  have hgam_eq : gammaf.toReal = γ := by
    dsimp only [gammaf, γ]; rw [toReal_fadd hf4_d (fmul_den_pos hf83_d hu_d), toReal_fmul,
      toReal_f4, toReal_f8_3]
  set Df := fadd f15 (fmul f4 ubx.u)
  have hD_d : 0 < Df.den := fadd_den_pos hf15_d (fmul_den_pos hf4_d hu_d)
  have hD_eq : Df.toReal = D := by
    dsimp only [Df, D]; rw [toReal_fadd hf15_d (fmul_den_pos hf4_d hu_d), toReal_fmul,
      toReal_f15, toReal_f4]
  have hD_pos : 0 < D := by dsimp only [D]; linarith only [hu0]
  set muLof := fadd mu0 (fmul mu1 sb)
  have hmuLo_d : 0 < muLof.den := fadd_den_pos hmu0_d (fmul_den_pos hmu1_d hsb_d)
  have hmuLo_eq : muLof.toReal = mu0.toReal + mu1.toReal * sb.toReal := by
    dsimp only [muLof]; rw [toReal_fadd hmu0_d (fmul_den_pos hmu1_d hsb_d), toReal_fmul]
  set muHif := fadd mu0 (fmul mu1 sa)
  have hmuHi_d : 0 < muHif.den := fadd_den_pos hmu0_d (fmul_den_pos hmu1_d hsa_d)
  have hmuHi_eq : muHif.toReal = mu0.toReal + mu1.toReal * sa.toReal := by
    dsimp only [muHif]; rw [toReal_fadd hmu0_d (fmul_den_pos hmu1_d hsa_d), toReal_fmul]
  have hmu_lo : muLof.toReal ≤ μ := by
    rw [hmuLo_eq]; dsimp only [μ, muEff, s]
    have hm := mul_le_mul_of_nonpos_left hsb hmu1_le; linarith only [hm]
  have hmu_hi : μ ≤ muHif.toReal := by
    rw [hmuHi_eq]; dsimp only [μ, muEff, s]
    have hm := mul_le_mul_of_nonpos_left has hmu1_le; linarith only [hm]
  -- 1. `c0Hi` bound:
  set linSigf := fsub f1 (fmul f4_3 ubx.u)
  have hlin_d : 0 < linSigf.den := fsub_den_pos hf1_d (fmul_den_pos hf43_d hu_d)
  set linSigHif := if fle f0 linSigf then fmul linSigf bp.sigB else fmul linSigf bp.sigA
  have hlinHi_d : 0 < linSigHif.den := by
    dsimp only [linSigHif]; split_ifs
    · exact fmul_den_pos hlin_d hsigB_d
    · exact fmul_den_pos hlin_d hsigA_d
  set c0Hif := fadd (fsub
    (fmul (fadd (fadd f2 (fmul f3_8 bp.sigB)) (fmul f3_2 (fmul bp.sigB bp.sigB))) tStar) f1)
    linSigHif
  have hc0Hi_d : 0 < c0Hif.den :=
    fadd_den_pos
      (fsub_den_pos
        (fmul_den_pos
          (fadd_den_pos (fadd_den_pos hf2_d (fmul_den_pos hf38_d hsigB_d))
            (fmul_den_pos hf32_d (fmul_den_pos hsigB_d hsigB_d)))
          htStar_d)
        hf1_d)
      hlinHi_d
  have hc0_ub :
      (2 + 3 / (8 * (n : ℝ)) + 3 / (2 * (n : ℝ) ^ 2)) * tStar.toReal -
          (1 - 1 / (n : ℝ) + 4 * ubx.u.toReal / (3 * (n : ℝ))) ≤
        c0Hif.toReal := by
    have hlinHi_ub : (1 - (4 / 3) * ubx.u.toReal) * (1 / (n : ℝ)) ≤ linSigHif.toReal := by
      have hlin_eq : linSigf.toReal = 1 - (4 / 3) * ubx.u.toReal := by
        dsimp only [linSigf]
        rw [toReal_fsub hf1_d (fmul_den_pos hf43_d hu_d), toReal_fmul, toReal_f1, toReal_f4_3]
      dsimp only [linSigHif]
      split_ifs with hl0
      · rw [toReal_fmul, hlin_eq]
        have hnn : 0 ≤ 1 - (4 / 3) * ubx.u.toReal := by
          rw [← hlin_eq]; simpa using (fle_iff hf0_d hlin_d).mp hl0
        exact mul_le_mul_of_nonneg_left hsigB_ge hnn
      · rw [toReal_fmul, hlin_eq]
        have hneg : 1 - (4 / 3) * ubx.u.toReal ≤ 0 := by
          rw [← hlin_eq]
          have hnot : ¬ (0 : ℝ) ≤ linSigf.toReal := fun h =>
            hl0 ((fle_iff hf0_d hlin_d).mpr (by simpa using h))
          linarith only [hnot]
        exact mul_le_mul_of_nonpos_left hsigA_le hneg
    have hc0Hi_eq :
        c0Hif.toReal =
          (2 + (3 / 8) * bp.sigB.toReal + (3 / 2) * bp.sigB.toReal ^ 2) * tStar.toReal - 1 +
            linSigHif.toReal := by
      dsimp only [c0Hif]
      rw [toReal_fadd
        (fsub_den_pos
          (fmul_den_pos
            (fadd_den_pos (fadd_den_pos hf2_d (fmul_den_pos hf38_d hsigB_d))
              (fmul_den_pos hf32_d (fmul_den_pos hsigB_d hsigB_d)))
            htStar_d)
          hf1_d)
        hlinHi_d,
        toReal_fsub
          (fmul_den_pos
            (fadd_den_pos (fadd_den_pos hf2_d (fmul_den_pos hf38_d hsigB_d))
              (fmul_den_pos hf32_d (fmul_den_pos hsigB_d hsigB_d)))
            htStar_d)
          hf1_d,
        toReal_fmul,
        toReal_fadd (fadd_den_pos hf2_d (fmul_den_pos hf38_d hsigB_d))
          (fmul_den_pos hf32_d (fmul_den_pos hsigB_d hsigB_d)),
        toReal_fadd hf2_d (fmul_den_pos hf38_d hsigB_d)]
      simp only [toReal_fmul, toReal_f1, toReal_f2, toReal_f3_8, toReal_f3_2]; ring
    have hinv_nn : 0 ≤ 1 / (n : ℝ) := div_nonneg zero_le_one (by linarith only [hn4_r])
    have hinv_sq : (1 / (n : ℝ)) ^ 2 ≤ bp.sigB.toReal ^ 2 := by
      simpa only [sq] using mul_self_le_mul_self hinv_nn hsigB_ge
    have hrew :
        (2 + 3 / (8 * (n : ℝ)) + 3 / (2 * (n : ℝ) ^ 2)) * tStar.toReal -
            (1 - 1 / (n : ℝ) + 4 * ubx.u.toReal / (3 * (n : ℝ))) =
          (2 + (3 / 8) * (1 / (n : ℝ)) + (3 / 2) * (1 / (n : ℝ)) ^ 2) * tStar.toReal - 1 +
            (1 - (4 / 3) * ubx.u.toReal) * (1 / (n : ℝ)) := by
      field_simp [show (n : ℝ) ≠ 0 by linarith only [hn4_r]]; ring
    have hq_le := mul_le_mul_of_nonneg_right (by linarith only [hsigB_ge, hinv_sq] :
        2 + (3 / 8) * (1 / (n : ℝ)) + (3 / 2) * (1 / (n : ℝ)) ^ 2 ≤
          2 + (3 / 8) * bp.sigB.toReal + (3 / 2) * bp.sigB.toReal ^ 2)
      (le_of_lt htStar_pos)
    rw [hrew, hc0Hi_eq]
    linarith only [hlinHi_ub, hq_le]
  clear_value linSigf linSigHif c0Hif
  -- 2. `xTermHi` bound:
  set cxHif := fsub
    (fadd (fdiv (fadd (fsub fm3_2 (fmul f2 ubx.u)) (fmul (fmul ubx.u ubx.u) ubx.sxUb)) tStar) gammaf)
    (fmul f4 (fmul ubx.u bp.sigA))
  have hcxHi_d : 0 < cxHif.den :=
    fsub_den_pos
      (fadd_den_pos
        (fdiv_den_pos
          (fadd_den_pos (fsub_den_pos hfm32_d (fmul_den_pos hf2_d hu_d))
            (fmul_den_pos (fmul_den_pos hu_d hu_d) hsx_d))
          htStar_num)
        hgam_d)
      (fmul_den_pos hf4_d (fmul_den_pos hu_d hsigA_d))
  set slopeXf := fadd cxHif (fmul ubx.Rub ubx.thetaUb)
  have hslope_d : 0 < slopeXf.den := fadd_den_pos hcxHi_d (fmul_den_pos hRub_d hth_d)
  set xTermHif := fmax (fmul slopeXf xa) (fmul slopeXf xb)
  have hxTerm_d : 0 < xTermHif.den :=
    fmax_den_pos (fmul_den_pos hslope_d hxa_d) (fmul_den_pos hslope_d hxb_d)
  have hxTerm_ub :
      ((-(3 / 2 + 2 * ubx.u.toReal) + ubx.u.toReal ^ 2 * sxCoeff) / tStar.toReal +
          γ - 4 * ubx.u.toReal / (n : ℝ)) * x +
        ubx.Rub.toReal * J.phiStarMuSq μ ≤
      xTermHif.toReal := by
    have hcxHi_eq :
        cxHif.toReal =
          (-(3 / 2 + 2 * ubx.u.toReal) + ubx.u.toReal ^ 2 * ubx.sxUb.toReal) / tStar.toReal +
            γ - 4 * ubx.u.toReal * bp.sigA.toReal := by
      dsimp only [cxHif]
      rw [toReal_fsub
        (fadd_den_pos
          (fdiv_den_pos
            (fadd_den_pos (fsub_den_pos hfm32_d (fmul_den_pos hf2_d hu_d))
              (fmul_den_pos (fmul_den_pos hu_d hu_d) hsx_d))
            htStar_num)
          hgam_d)
        (fmul_den_pos hf4_d (fmul_den_pos hu_d hsigA_d)),
        toReal_fadd
          (fdiv_den_pos
            (fadd_den_pos (fsub_den_pos hfm32_d (fmul_den_pos hf2_d hu_d))
              (fmul_den_pos (fmul_den_pos hu_d hu_d) hsx_d))
            htStar_num)
          hgam_d,
        toReal_fdiv
          (fadd_den_pos (fsub_den_pos hfm32_d (fmul_den_pos hf2_d hu_d))
            (fmul_den_pos (fmul_den_pos hu_d hu_d) hsx_d))
          htStar_d htStar_num,
        toReal_fadd (fsub_den_pos hfm32_d (fmul_den_pos hf2_d hu_d))
          (fmul_den_pos (fmul_den_pos hu_d hu_d) hsx_d),
        toReal_fsub hfm32_d (fmul_den_pos hf2_d hu_d),
        hgam_eq]
      simp only [toReal_fmul, toReal_fm3_2, toReal_f2, toReal_f4]; ring
    have hcx_le :
        (-(3 / 2 + 2 * ubx.u.toReal) + ubx.u.toReal ^ 2 * sxCoeff) / tStar.toReal +
            γ - 4 * ubx.u.toReal / (n : ℝ) ≤
          cxHif.toReal := by
      rw [hcxHi_eq]
      have hu2_sx : ubx.u.toReal ^ 2 * sxCoeff ≤ ubx.u.toReal ^ 2 * ubx.sxUb.toReal :=
        mul_le_mul_of_nonneg_left hsx_ub (sq_nonneg _)
      have hd_le := div_le_div_of_nonneg_right
        (by linarith only [hu2_sx] :
          -(3 / 2 + 2 * ubx.u.toReal) + ubx.u.toReal ^ 2 * sxCoeff ≤
            -(3 / 2 + 2 * ubx.u.toReal) + ubx.u.toReal ^ 2 * ubx.sxUb.toReal)
        (le_of_lt htStar_pos)
      have hsig_le : 4 * ubx.u.toReal * bp.sigA.toReal ≤ 4 * ubx.u.toReal * (1 / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hsigA_le (by linarith only [hu0])
      linarith [show 4 * ubx.u.toReal * (1 / (n : ℝ)) = 4 * ubx.u.toReal / (n : ℝ) by ring,
        hd_le, hsig_le]
    have hx_nn : 0 ≤ x := le_trans hxa0 hax
    have hslope_eq : slopeXf.toReal = cxHif.toReal + ubx.Rub.toReal * ubx.thetaUb.toReal := by
      dsimp only [slopeXf]; rw [toReal_fadd hcxHi_d (fmul_den_pos hRub_d hth_d), toReal_fmul]
    have hstep1 :
        ((-(3 / 2 + 2 * ubx.u.toReal) + ubx.u.toReal ^ 2 * sxCoeff) / tStar.toReal +
            γ - 4 * ubx.u.toReal / (n : ℝ)) * x +
          ubx.Rub.toReal * J.phiStarMuSq μ ≤
        slopeXf.toReal * x := by
      rw [hslope_eq]
      have hm1 := mul_le_mul_of_nonneg_right hcx_le hx_nn
      have hm2 := mul_le_mul_of_nonneg_left hphi_ub hRub_nn
      linarith [show (cxHif.toReal + ubx.Rub.toReal * ubx.thetaUb.toReal) * x =
        cxHif.toReal * x + ubx.Rub.toReal * (ubx.thetaUb.toReal * x) by ring, hm1, hm2]
    have hxTerm_eq :
        xTermHif.toReal = max (slopeXf.toReal * xa.toReal) (slopeXf.toReal * xb.toReal) := by
      dsimp only [xTermHif]
      rw [toReal_fmax (fmul_den_pos hslope_d hxa_d) (fmul_den_pos hslope_d hxb_d),
        toReal_fmul, toReal_fmul]
    have hstep2 : slopeXf.toReal * x ≤ xTermHif.toReal := by
      rw [hxTerm_eq]
      have haff := affine_le_of_endpoints (c0 := 0) (c1 := slopeXf.toReal)
        (B := max (slopeXf.toReal * xa.toReal) (slopeXf.toReal * xb.toReal)) hax hxb
        (by simp) (by simp)
      simpa using haff
    exact le_trans hstep1 hstep2
  clear_value cxHif slopeXf xTermHif
  -- 3. `dzLo`, `dzHi`, `termAHi`, and `termBHi` bounds:
  set dzLof := fmul f1_3 (fadd (fsub f2 bp.rhoHi) (fmul f2 (fadd xa sa)))
  have hdzLo_d : 0 < dzLof.den :=
    fmul_den_pos hf13_d (fadd_den_pos (fsub_den_pos hf2_d hrhoH_d)
      (fmul_den_pos hf2_d (fadd_den_pos hxa_d hsa_d)))
  have hdzLo_eq : dzLof.toReal = (2 - bp.rhoHi.toReal + 2 * (xa.toReal + sa.toReal)) / 3 := by
    dsimp only [dzLof]
    rw [toReal_fmul, toReal_fadd (fsub_den_pos hf2_d hrhoH_d) (fmul_den_pos hf2_d (fadd_den_pos hxa_d hsa_d)),
      toReal_fsub hf2_d hrhoH_d, toReal_fmul, toReal_fadd hxa_d hsa_d, toReal_f1_3, toReal_f2]; ring
  set dzHif := fmul f1_3 (fadd (fsub f2 bp.rhoLo) (fmul f2 (fadd xb sb)))
  have hdzHi_d : 0 < dzHif.den :=
    fmul_den_pos hf13_d (fadd_den_pos (fsub_den_pos hf2_d hrhoL_d)
      (fmul_den_pos hf2_d (fadd_den_pos hxb_d hsb_d)))
  have hdzHi_eq : dzHif.toReal = (2 - bp.rhoLo.toReal + 2 * (xb.toReal + sb.toReal)) / 3 := by
    dsimp only [dzHif]
    rw [toReal_fmul, toReal_fadd (fsub_den_pos hf2_d hrhoL_d) (fmul_den_pos hf2_d (fadd_den_pos hxb_d hsb_d)),
      toReal_fsub hf2_d hrhoL_d, toReal_fmul, toReal_fadd hxb_d hsb_d, toReal_f1_3, toReal_f2]; ring
  clear_value dzLof dzHif
  have hdzLo_pos : 0 < dzLof.toReal := by rw [hdzLo_eq]; linarith only [hxa0, hsa0, hrhoHi_le1]
  have hdz_ge_Lo : dzLof.toReal ≤ dz := by
    rw [hdzLo_eq]; dsimp only [dz]; linarith only [hax, has, hrhoHi_ge]
  have hdz_le_Hi : dz ≤ dzHif.toReal := by
    rw [hdzHi_eq]; dsimp only [dz]; linarith only [hxb, hsb, hrhoLo_le]
  have hdz_pos : 0 < dz := lt_of_lt_of_le hdzLo_pos hdz_ge_Lo
  have hdzHi_pos : 0 < dzHif.toReal := lt_of_lt_of_le hdz_pos hdz_le_Hi
  set denLof := fadd (fmul Df dzLof) tStar
  have hdenLo_d : 0 < denLof.den := fadd_den_pos (fmul_den_pos hD_d hdzLo_d) htStar_d
  have hdenLo_eq : denLof.toReal = D * dzLof.toReal + tStar.toReal := by
    dsimp only [denLof]; rw [toReal_fadd (fmul_den_pos hD_d hdzLo_d) htStar_d, toReal_fmul, hD_eq]
  have hdenLo_pos : 0 < denLof.toReal := by
    rw [hdenLo_eq]; exact add_pos (mul_pos hD_pos hdzLo_pos) htStar_pos
  have hdenLo_num : 0 < denLof.num := pos_num_of_pos_toReal hdenLo_d hdenLo_pos
  set denHif := fadd (fmul Df dzHif) tStar
  have hdenHi_d : 0 < denHif.den := fadd_den_pos (fmul_den_pos hD_d hdzHi_d) htStar_d
  have hdenHi_eq : denHif.toReal = D * dzHif.toReal + tStar.toReal := by
    dsimp only [denHif]; rw [toReal_fadd (fmul_den_pos hD_d hdzHi_d) htStar_d, toReal_fmul, hD_eq]
  have hdenHi_pos : 0 < denHif.toReal := by
    rw [hdenHi_eq]; exact add_pos (mul_pos hD_pos hdzHi_pos) htStar_pos
  have hdenHi_num : 0 < denHif.num := pos_num_of_pos_toReal hdenHi_d hdenHi_pos
  have htermA_ep : ∀ (mf : Frac), 0 < mf.den →
      0 < (termAAtFrac gammaf Df tStar dzHif ubx.u mf).den ∧
        (termAAtFrac gammaf Df tStar dzHif ubx.u mf).toReal =
          γ * (1 - mf.toReal) +
            dzHif.toReal * (γ * mf.toReal - 2 * ubx.u.toReal) ^ 2 /
              (D * dzHif.toReal + tStar.toReal) := by
    intro mf hmf
    unfold termAAtFrac
    have hnum_d : 0 < (fsub (fmul gammaf mf) (fmul f2 ubx.u)).den :=
      fsub_den_pos (fmul_den_pos hgam_d hmf) (fmul_den_pos hf2_d hu_d)
    have hd : 0 < (fadd (fmul gammaf (fsub f1 mf))
        (fdiv (fmul dzHif (fmul (fsub (fmul gammaf mf) (fmul f2 ubx.u))
          (fsub (fmul gammaf mf) (fmul f2 ubx.u)))) denHif)).den :=
      fadd_den_pos (fmul_den_pos hgam_d (fsub_den_pos hf1_d hmf))
        (fdiv_den_pos (fmul_den_pos hdzHi_d (fmul_den_pos hnum_d hnum_d)) hdenHi_num)
    refine ⟨hd, ?_⟩
    clear_value gammaf Df
    rw [toReal_fadd (fmul_den_pos hgam_d (fsub_den_pos hf1_d hmf))
      (fdiv_den_pos (fmul_den_pos hdzHi_d (fmul_den_pos hnum_d hnum_d)) hdenHi_num),
      toReal_fmul, toReal_fsub hf1_d hmf,
      toReal_fdiv (fmul_den_pos hdzHi_d (fmul_den_pos hnum_d hnum_d)) hdenHi_d hdenHi_num]
    simp only [toReal_fmul, toReal_fsub (fmul_den_pos hgam_d hmf) (fmul_den_pos hf2_d hu_d),
      hgam_eq, hdenHi_eq, toReal_f1, toReal_f2]
    ring
  rcases htermA_ep muLof hmuLo_d with ⟨htAL_d, htAL_eq⟩
  rcases htermA_ep muHif hmuHi_d with ⟨htAH_d, htAH_eq⟩
  set csHif := fmax (termAAtFrac gammaf Df tStar dzHif ubx.u muLof)
    (termAAtFrac gammaf Df tStar dzHif ubx.u muHif)
  have hcsHi_d : 0 < csHif.den := fmax_den_pos htAL_d htAH_d
  set termAHif := if fle f0 csHif then fmul sb csHif else fmul sa csHif
  have htermAHi_d : 0 < termAHif.den := by
    dsimp only [termAHif]; split_ifs
    · exact fmul_den_pos hsb_d hcsHi_d
    · exact fmul_den_pos hsa_d hcsHi_d
  have htermA_ub :
      γ * (1 - μ) * s + (dz * (γ * μ - 2 * ubx.u.toReal) ^ 2 / (D * dz + tStar.toReal)) * s ≤
        termAHif.toReal := by
    have hcs_le :
        γ * (1 - μ) + dz * (γ * μ - 2 * ubx.u.toReal) ^ 2 / (D * dz + tStar.toReal) ≤
          csHif.toReal := by
      dsimp only [csHif]
      rw [toReal_fmax htAL_d htAH_d, htAL_eq, htAH_eq]
      exact termA_bound_on_strip (by dsimp only [γ]; linarith only [hu0]) hD_pos htStar_pos
        hdz_pos hdz_le_Hi hmu_lo hmu_hi
    have hs_nn : 0 ≤ s := le_trans hsa0 has
    have hs1 :
        (γ * (1 - μ) + dz * (γ * μ - 2 * ubx.u.toReal) ^ 2 / (D * dz + tStar.toReal)) * s ≤
          csHif.toReal * s :=
      mul_le_mul_of_nonneg_right hcs_le hs_nn
    have hlhs_rw :
        γ * (1 - μ) * s + (dz * (γ * μ - 2 * ubx.u.toReal) ^ 2 / (D * dz + tStar.toReal)) * s =
          (γ * (1 - μ) + dz * (γ * μ - 2 * ubx.u.toReal) ^ 2 / (D * dz + tStar.toReal)) * s := by
      ring
    rw [hlhs_rw]
    dsimp only [termAHif]
    split_ifs with hcs0
    · rw [toReal_fmul]
      have hnn : 0 ≤ csHif.toReal := by simpa using (fle_iff hf0_d hcsHi_d).mp hcs0
      have hm := mul_le_mul_of_nonneg_left hsb hnn
      linarith [show csHif.toReal * sb.toReal = sb.toReal * csHif.toReal by ring, hs1, hm]
    · rw [toReal_fmul]
      have hneg : csHif.toReal ≤ 0 := by
        have hnot : ¬ (0 : ℝ) ≤ csHif.toReal := fun h =>
          hcs0 ((fle_iff hf0_d hcsHi_d).mpr (by simpa using h))
        linarith only [hnot]
      have hm := mul_le_mul_of_nonpos_left has hneg
      linarith [show csHif.toReal * sa.toReal = sa.toReal * csHif.toReal by ring, hs1, hm]
  clear_value csHif termAHif
  -- 4. `termBHi` bound via 4-corner bilinear tangent bound:
  set bLof := fmul (fsub (fmul gammaf muLof) (fmul f2 ubx.u)) sigLo
  have hbLo_d : 0 < bLof.den :=
    fmul_den_pos (fsub_den_pos (fmul_den_pos hgam_d hmuLo_d) (fmul_den_pos hf2_d hu_d)) hsigLo_d
  set bHif := fmul (fsub (fmul gammaf muHif) (fmul f2 ubx.u)) sigHi
  have hbHi_d : 0 < bHif.den :=
    fmul_den_pos (fsub_den_pos (fmul_den_pos hgam_d hmuHi_d) (fmul_den_pos hf2_d hu_d)) hsigHi_d
  set asLof := fadd ubx.ua (fmul (fsub f1 bp.invN2Hi) sigLo)
  have hasLo_d : 0 < asLof.den :=
    fadd_den_pos hua_d (fmul_den_pos (fsub_den_pos hf1_d hinvH_d) hsigLo_d)
  set asHif := fadd ubx.ub (fmul (fsub f1 bp.invN2Lo) sigHi)
  have hasHi_d : 0 < asHif.den :=
    fadd_den_pos hub_d (fmul_den_pos (fsub_den_pos hf1_d hinvL_d) hsigHi_d)
  set xasLof := fmin (fmul xa asLof) (fmul xb asLof)
  have hxasLo_d : 0 < xasLof.den :=
    fmin_den_pos (fmul_den_pos hxa_d hasLo_d) (fmul_den_pos hxb_d hasLo_d)
  set xasHif := fmax (fmul xa asHif) (fmul xb asHif)
  have hxasHi_d : 0 < xasHif.den :=
    fmax_den_pos (fmul_den_pos hxa_d hasHi_d) (fmul_den_pos hxb_d hasHi_d)
  set cLof := fsub (fmul tStar (fmul bp.sigA sigLo)) (fmul f4_3 (fmul ubx.u xasHif))
  have hcLo_d : 0 < cLof.den :=
    fsub_den_pos (fmul_den_pos htStar_d (fmul_den_pos hsigA_d hsigLo_d))
      (fmul_den_pos hf43_d (fmul_den_pos hu_d hxasHi_d))
  set cHif := fsub (fmul tStar (fmul bp.sigB sigHi)) (fmul f4_3 (fmul ubx.u xasLof))
  have hcHi_d : 0 < cHif.den :=
    fsub_den_pos (fmul_den_pos htStar_d (fmul_den_pos hsigB_d hsigHi_d))
      (fmul_den_pos hf43_d (fmul_den_pos hu_d hxasLo_d))
  set Dtf := fdiv Df tStar
  have hDt_d : 0 < Dtf.den := fdiv_den_pos hD_d htStar_num
  have hDt_eq : Dtf.toReal = D / tStar.toReal := by
    dsimp only [Dtf]; rw [toReal_fdiv hD_d htStar_d htStar_num, hD_eq]
  set termBHif :=
    if fle f0 ubx.numBHi then fdiv ubx.numBHi denLof else fdiv ubx.numBHi denHif
  have htermBHi_d : 0 < termBHif.den := by
    dsimp only [termBHif]; split_ifs
    · exact fdiv_den_pos hnumB_d hdenLo_num
    · exact fdiv_den_pos hnumB_d hdenHi_num
  have htot_lt : c0Hif.toReal + termAHif.toReal + (termBHif.toReal + xTermHif.toReal) < 0 := by
    have hr := (flt_iff
      (fadd_den_pos (fadd_den_pos hc0Hi_d htermAHi_d) (fadd_den_pos htermBHi_d hxTerm_d))
      hf0_d).mp htot_lt_b
    rw [toReal_fadd (fadd_den_pos hc0Hi_d htermAHi_d) (fadd_den_pos htermBHi_d hxTerm_d),
      toReal_fadd hc0Hi_d htermAHi_d, toReal_fadd htermBHi_d hxTerm_d, toReal_f0] at hr
    exact hr
  set bHat : ℝ := (γ * μ - 2 * ubx.u.toReal) * J.sigmaNorm
  set cHat : ℝ :=
    (tStar.toReal / (n : ℝ)) * J.sigmaNorm -
      (4 / 3) * ubx.u.toReal * x * (J.uTilde + (1 - 1 / ((n : ℝ) - 2)) * J.sigmaNorm)
  have hb_lo : bLof.toReal ≤ bHat := by
    dsimp only [bLof, bHat]
    rw [toReal_fmul, toReal_fsub (fmul_den_pos hgam_d hmuLo_d) (fmul_den_pos hf2_d hu_d),
      toReal_fmul, toReal_fmul, hgam_eq, toReal_f2]
    have hγ_nn : 0 ≤ γ := by dsimp only [γ]; linarith only [hu0]
    have hm1 : γ * muLof.toReal - 2 * ubx.u.toReal ≤ γ * μ - 2 * ubx.u.toReal := by
      have hm := mul_le_mul_of_nonneg_left hmu_lo hγ_nn; linarith only [hm]
    have hpos : 0 ≤ γ * muLof.toReal - 2 * ubx.u.toReal := by
      rw [hmuLo_eq]; dsimp only [γ]
      have hm := mul_le_mul_of_nonneg_left hmuLo_ge1 (by linarith only [hu0] : 0 ≤ 4 + (8 / 3) * ubx.u.toReal)
      linarith only [hm, hu0]
    exact mul_le_mul hm1 hsigLo_le hsigLo0 (le_trans hpos hm1)
  have hb_hi : bHat ≤ bHif.toReal := by
    dsimp only [bHif, bHat]
    rw [toReal_fmul, toReal_fsub (fmul_den_pos hgam_d hmuHi_d) (fmul_den_pos hf2_d hu_d),
      toReal_fmul, toReal_fmul, hgam_eq, toReal_f2]
    have hγ_nn : 0 ≤ γ := by dsimp only [γ]; linarith only [hu0]
    have hm1 : γ * μ - 2 * ubx.u.toReal ≤ γ * muHif.toReal - 2 * ubx.u.toReal := by
      have hm := mul_le_mul_of_nonneg_left hmu_hi hγ_nn; linarith only [hm]
    have hpos : 0 ≤ γ * μ - 2 * ubx.u.toReal := by
      dsimp only [γ]
      have h1 : 1 ≤ μ := le_trans (by rwa [hmuLo_eq]) hmu_lo
      have hm := mul_le_mul_of_nonneg_left h1 (by linarith only [hu0] : 0 ≤ 4 + (8 / 3) * ubx.u.toReal)
      linarith only [hm, hu0]
    exact mul_le_mul hm1 hsigHi_ge (le_trans hsigLo0 hsigLo_le) (le_trans hpos hm1)
  have hc_bounds : cLof.toReal ≤ cHat ∧ cHat ≤ cHif.toReal := by
    set asVal : ℝ := J.uTilde + (1 - 1 / ((n : ℝ) - 2)) * J.sigmaNorm
    have has_lo : asLof.toReal ≤ asVal := by
      dsimp only [asLof, asVal]
      rw [toReal_fadd hua_d (fmul_den_pos (fsub_den_pos hf1_d hinvH_d) hsigLo_d),
        toReal_fmul, toReal_fsub hf1_d hinvH_d, toReal_f1]
      have hm : (1 - bp.invN2Hi.toReal) * sigLo.toReal ≤ (1 - 1 / ((n : ℝ) - 2)) * J.sigmaNorm :=
        mul_le_mul (by linarith only [hinvH_ge]) hsigLo_le hsigLo0
          (by linarith only [hinvH_ge, hinvH_le1])
      linarith only [hua, hm]
    have has_hi : asVal ≤ asHif.toReal := by
      dsimp only [asHif, asVal]
      rw [toReal_fadd hub_d (fmul_den_pos (fsub_den_pos hf1_d hinvL_d) hsigHi_d),
        toReal_fmul, toReal_fsub hf1_d hinvL_d, toReal_f1]
      have hm : (1 - 1 / ((n : ℝ) - 2)) * J.sigmaNorm ≤ (1 - bp.invN2Lo.toReal) * sigHi.toReal :=
        mul_le_mul (by linarith only [hinvL_le]) hsigHi_ge
          (le_trans hsigLo0 hsigLo_le) (by linarith only [hinvL0, hinvL_le, hinvH_ge, hinvH_le1])
      linarith only [hub, hm]
    rcases x_mul_as_bounds hxa0 hax hxb has_lo has_hi with ⟨hxas_lo, hxas_hi⟩
    have hxasLo_eq : xasLof.toReal = min (xa.toReal * asLof.toReal) (xb.toReal * asLof.toReal) := by
      dsimp only [xasLof]
      rw [toReal_fmin (fmul_den_pos hxa_d hasLo_d) (fmul_den_pos hxb_d hasLo_d),
        toReal_fmul, toReal_fmul]
    have hxasHi_eq : xasHif.toReal = max (xa.toReal * asHif.toReal) (xb.toReal * asHif.toReal) := by
      dsimp only [xasHif]
      rw [toReal_fmax (fmul_den_pos hxa_d hasHi_d) (fmul_den_pos hxb_d hasHi_d),
        toReal_fmul, toReal_fmul]
    rw [← hxasLo_eq] at hxas_lo
    rw [← hxasHi_eq] at hxas_hi
    have ht_lo : tStar.toReal * bp.sigA.toReal * sigLo.toReal ≤
        (tStar.toReal / (n : ℝ)) * J.sigmaNorm := by
      have hinv_nn : 0 ≤ 1 / (n : ℝ) := div_nonneg zero_le_one (by linarith only [hn4_r])
      have h1 : bp.sigA.toReal * sigLo.toReal ≤ (1 / (n : ℝ)) * J.sigmaNorm :=
        mul_le_mul hsigA_le hsigLo_le hsigLo0 hinv_nn
      have hm := mul_le_mul_of_nonneg_left h1 (le_of_lt htStar_pos)
      linarith [show tStar.toReal * ((1 / (n : ℝ)) * J.sigmaNorm) =
        (tStar.toReal / (n : ℝ)) * J.sigmaNorm by ring,
        show tStar.toReal * (bp.sigA.toReal * sigLo.toReal) =
        tStar.toReal * bp.sigA.toReal * sigLo.toReal by ring, hm]
    have ht_hi : (tStar.toReal / (n : ℝ)) * J.sigmaNorm ≤
        tStar.toReal * bp.sigB.toReal * sigHi.toReal := by
      have hinv_nn : 0 ≤ 1 / (n : ℝ) := div_nonneg zero_le_one (by linarith only [hn4_r])
      have h1 : (1 / (n : ℝ)) * J.sigmaNorm ≤ bp.sigB.toReal * sigHi.toReal :=
        mul_le_mul hsigB_ge hsigHi_ge (le_trans hsigLo0 hsigLo_le) (le_trans hinv_nn hsigB_ge)
      have hm := mul_le_mul_of_nonneg_left h1 (le_of_lt htStar_pos)
      linarith [show tStar.toReal * ((1 / (n : ℝ)) * J.sigmaNorm) =
        (tStar.toReal / (n : ℝ)) * J.sigmaNorm by ring,
        show tStar.toReal * (bp.sigB.toReal * sigHi.toReal) =
        tStar.toReal * bp.sigB.toReal * sigHi.toReal by ring, hm]
    have hcLo_eq : cLof.toReal =
        tStar.toReal * bp.sigA.toReal * sigLo.toReal - (4 / 3) * ubx.u.toReal * xasHif.toReal := by
      dsimp only [cLof]
      rw [toReal_fsub (fmul_den_pos htStar_d (fmul_den_pos hsigA_d hsigLo_d))
        (fmul_den_pos hf43_d (fmul_den_pos hu_d hxasHi_d))]
      simp only [toReal_fmul, toReal_f4_3]; ring
    have hcHi_eq : cHif.toReal =
        tStar.toReal * bp.sigB.toReal * sigHi.toReal - (4 / 3) * ubx.u.toReal * xasLof.toReal := by
      dsimp only [cHif]
      rw [toReal_fsub (fmul_den_pos htStar_d (fmul_den_pos hsigB_d hsigHi_d))
        (fmul_den_pos hf43_d (fmul_den_pos hu_d hxasLo_d))]
      simp only [toReal_fmul, toReal_f4_3]; ring
    have hu43_nn : 0 ≤ (4 / 3) * ubx.u.toReal := by linarith only [hu0]
    have hm_hi := mul_le_mul_of_nonneg_left hxas_hi hu43_nn
    have hm_lo := mul_le_mul_of_nonneg_left hxas_lo hu43_nn
    dsimp only [cHat]
    rw [show (4 / 3) * ubx.u.toReal * x * (J.uTilde + (1 - 1 / ((n : ℝ) - 2)) * J.sigmaNorm) =
        ((4 / 3) * ubx.u.toReal) * (x * asVal) by dsimp only [asVal]; ring,
      hcLo_eq, hcHi_eq]
    exact ⟨by linarith only [hm_hi, ht_lo], by linarith only [hm_lo, ht_hi]⟩
  have hnb_corner : ∀ (be ce : Frac), 0 < be.den → 0 < ce.den →
      fle (numBCornerFrac Dtf ubx.c0Wit be ce) ubx.numBHi = true →
      (D / tStar.toReal) * ubx.c0Wit.toReal ^ 2 +
        2 * (be.toReal - (D / tStar.toReal) * ubx.c0Wit.toReal) * ce.toReal ≤
        ubx.numBHi.toReal := by
    intro be ce hbe hce hfle
    have hd : 0 < (numBCornerFrac Dtf ubx.c0Wit be ce).den :=
      fadd_den_pos (fmul_den_pos hDt_d (fmul_den_pos hc0W_d hc0W_d))
        (fmul_den_pos hf2_d (fmul_den_pos (fsub_den_pos hbe (fmul_den_pos hDt_d hc0W_d)) hce))
    have hr := (fle_iff hd hnumB_d).mp hfle
    unfold numBCornerFrac at hr
    rw [toReal_fadd (fmul_den_pos hDt_d (fmul_den_pos hc0W_d hc0W_d))
      (fmul_den_pos hf2_d (fmul_den_pos (fsub_den_pos hbe (fmul_den_pos hDt_d hc0W_d)) hce))] at hr
    simp only [toReal_fmul, toReal_fsub hbe (fmul_den_pos hDt_d hc0W_d), hDt_eq, toReal_f2] at hr
    linarith [show ubx.c0Wit.toReal * ubx.c0Wit.toReal = ubx.c0Wit.toReal ^ 2 by ring, hr]
  have hnumB_ub : 2 * bHat * cHat - (D / tStar.toReal) * cHat ^ 2 ≤ ubx.numBHi.toReal :=
    bilinear_numB_le_of_four_corners
      (div_nonneg (le_of_lt hD_pos) (le_of_lt htStar_pos))
      hb_lo hb_hi hc_bounds.1 hc_bounds.2
      (hnb_corner bLof cLof hbLo_d hcLo_d hnb00)
      (hnb_corner bLof cHif hbLo_d hcHi_d hnb01)
      (hnb_corner bHif cLof hbHi_d hcLo_d hnb10)
      (hnb_corner bHif cHif hbHi_d hcHi_d hnb11)
  have hDdz_pos : 0 < D * dz + tStar.toReal := add_pos (mul_pos hD_pos hdz_pos) htStar_pos
  have htermB_ub :
      (2 * bHat * cHat - (D / tStar.toReal) * cHat ^ 2) / (D * dz + tStar.toReal) ≤
        termBHif.toReal := by
    have h1 :
        (2 * bHat * cHat - (D / tStar.toReal) * cHat ^ 2) / (D * dz + tStar.toReal) ≤
          ubx.numBHi.toReal / (D * dz + tStar.toReal) :=
      div_le_div_of_nonneg_right hnumB_ub (le_of_lt hDdz_pos)
    dsimp only [termBHif]
    split_ifs with hnb0
    · rw [toReal_fdiv hnumB_d hdenLo_d hdenLo_num, hdenLo_eq]
      have hnn : 0 ≤ ubx.numBHi.toReal := by simpa using (fle_iff hf0_d hnumB_d).mp hnb0
      have hden_le : D * dzLof.toReal + tStar.toReal ≤ D * dz + tStar.toReal := by
        have hm := mul_le_mul_of_nonneg_left hdz_ge_Lo (le_of_lt hD_pos); linarith only [hm]
      have h2 : ubx.numBHi.toReal / (D * dz + tStar.toReal) ≤
          ubx.numBHi.toReal / (D * dzLof.toReal + tStar.toReal) := by
        have hdLo_pos : 0 < D * dzLof.toReal + tStar.toReal := by linarith only [hdenLo_eq, hdenLo_pos]
        rw [div_le_div_iff₀ hDdz_pos hdLo_pos]
        nlinarith only [hnn, hden_le]
      exact le_trans h1 h2
    · rw [toReal_fdiv hnumB_d hdenHi_d hdenHi_num, hdenHi_eq]
      have hneg : ubx.numBHi.toReal ≤ 0 := by
        have hnot : ¬ (0 : ℝ) ≤ ubx.numBHi.toReal := fun h =>
          hnb0 ((fle_iff hf0_d hnumB_d).mpr (by simpa using h))
        linarith only [hnot]
      have hden_le : D * dz + tStar.toReal ≤ D * dzHif.toReal + tStar.toReal := by
        have hm := mul_le_mul_of_nonneg_left hdz_le_Hi (le_of_lt hD_pos); linarith only [hm]
      have h2 : ubx.numBHi.toReal / (D * dz + tStar.toReal) ≤
          ubx.numBHi.toReal / (D * dzHif.toReal + tStar.toReal) := by
        have hdHi_pos : 0 < D * dzHif.toReal + tStar.toReal := by linarith only [hdenHi_eq, hdenHi_pos]
        rw [div_le_div_iff₀ hDdz_pos hdHi_pos]
        nlinarith only [hneg, hden_le]
      exact le_trans h1 h2
  have hQ_split :=
    J.quad_C_split_sigmaNorm hn4 hS γ μ ubx.u.toReal tStar.toReal D dz
      (ne_of_gt htStar_pos) (ne_of_gt hDdz_pos)
  dsimp only at hQ_split
  change (dz * B_C ^ 2 + 2 * B_C * cs_ts - (D / tStar.toReal) * cs_ts ^ 2) /
      ((D * dz + tStar.toReal) * S ^ 3) =
    (dz * (γ * μ - 2 * ubx.u.toReal) ^ 2 / (D * dz + tStar.toReal)) * s +
      (2 * bHat * cHat - (D / tStar.toReal) * cHat ^ 2) / (D * dz + tStar.toReal) at hQ_split
  rw [hQ_split]
  linarith only [hc0_ub, htermA_ub, htermB_ub, hxTerm_ub, htot_lt]

private theorem checkUBox_sound {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    {sa sb sigLo sigHi xa xb rtXbHi YMax : Frac} {bp : BandSpec} {tStar mu0 mu1 : Frac}
    {ubx : UBoxCert}
    (hBand : BandValid bp n) (hnS : (n : ℝ) < S)
    (htStar_le : (S - (n : ℝ)) / S ≤ tStar.toReal)
    (hbp_chk : checkBandSpec bp = true)
    (htStar_d : 0 < tStar.den) (htStar_num : 0 < tStar.num) (htStar_half : tStar.toReal ≤ 1 / 2)
    (hsa_d : 0 < sa.den) (hsb_d : 0 < sb.den)
    (hsigLo_d : 0 < sigLo.den) (hsigHi_d : 0 < sigHi.den)
    (hxa_d : 0 < xa.den) (hxb_d : 0 < xb.den) (hrt_d : 0 < rtXbHi.den) (hYMax_d : 0 < YMax.den)
    (hmu0_d : 0 < mu0.den) (hmu1_d : 0 < mu1.den)
    (hsa0 : 0 ≤ sa.toReal)
    (has : sa.toReal ≤ J.f3 ^ 2 / S ^ 3) (hsb : J.f3 ^ 2 / S ^ 3 ≤ sb.toReal)
    (hsigLo0 : 0 ≤ sigLo.toReal)
    (hsigLo_le : sigLo.toReal ≤ J.sigmaNorm) (hsigHi_ge : J.sigmaNorm ≤ sigHi.toReal)
    (hxa0 : 0 ≤ xa.toReal) (hax : xa.toReal ≤ J.fDev / S ^ 2) (hxb : J.fDev / S ^ 2 ≤ xb.toReal)
    (hrt_ge : Real.sqrt (J.fDev / S ^ 2) ≤ rtXbHi.toReal)
    (hua : ubx.ua.toReal ≤ J.uTilde) (hub : J.uTilde ≤ ubx.ub.toReal)
    (hjac_Y : bp.alphaLo.toReal * J.uTilde ^ 2 + 2 * (J.wJac / S ^ 3) ≤ YMax.toReal)
    (hGrad : ∀ k : Fin n, quarticGrad S mu0.toReal mu1.toReal J k = 0)
    (hLap : quarticLaplacian S mu0.toReal mu1.toReal J ≤ 0)
    (hchk : checkUBox sa sb sigLo sigHi xa xb rtXbHi YMax bp tStar mu0 mu1 ubx = true) :
    False := by
  unfold checkUBox at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, and_assoc] at hchk
  rcases hchk with ⟨hDom, hCases⟩
  have hbp_save := hbp_chk
  unfold checkBandSpec at hbp_chk
  simp only [Bool.and_eq_true, posDen_iff, and_assoc] at hbp_chk
  rcases hbp_chk with ⟨_, hsigB_d, hinvL_d, hinvH_d, halpha_d, hrhoL_d, hrhoH_d, hcCub_d⟩
  unfold checkUBoxDomains checkUBoxPosDen at hDom
  simp only [Bool.and_eq_true, posDen_iff, and_assoc] at hDom
  rcases hDom with ⟨hua_d, hub_d, hu_d, hv_d, hk_d, hz0_d, hwD_d, hRub_d, hth_d, hsx_d,
    hc0W_d, hnumB_d, huab_b, hu0_b, hu32_b, hk0_b, hk1_b, hz0_lo_b, hz0_hi_b, hv_pos_b, hv_hi_b⟩
  have _ := huab_b
  have hf0_d : (0 : ℤ) < f0.den := by decide
  have hf1_d : (0 : ℤ) < f1.den := by decide
  have hf2_d : (0 : ℤ) < f2.den := by decide
  have hf3_d : (0 : ℤ) < f3.den := by decide
  have hf4_d : (0 : ℤ) < f4.den := by decide
  have hf5_d : (0 : ℤ) < f5.den := by decide
  have hfh_d : (0 : ℤ) < fhalf.den := by decide
  have hf32_d : (0 : ℤ) < f3_2.den := by decide
  have hf83_d : (0 : ℤ) < f8_3.den := by decide
  have hf43_d : (0 : ℤ) < f4_3.den := by decide
  have hBand_save := hBand
  rcases hBand with ⟨hn4, _, _, _, _, _, _, _, halpha_ge1, _, _, hrhoLo_pos, hrhoLo_le,
    hrhoHi_ge, _⟩
  have _ := hrhoLo_pos
  have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hS : 0 < S := lt_trans (by linarith only [hn4_r]) hnS
  have hS0 : S ≠ 0 := ne_of_gt hS
  have hS3 : 0 < S ^ 3 := pow_pos hS 3
  rcases ivSqLo_sound hua_d hub_d hua hub with ⟨huSq_d, _, huSq_le⟩
  set wJacHif := fmul fhalf (fsub YMax (fmul bp.alphaLo (ivSqLo ubx.ua ubx.ub)))
  have hwJacHi_d : 0 < wJacHif.den :=
    fmul_den_pos hfh_d (fsub_den_pos hYMax_d (fmul_den_pos halpha_d huSq_d))
  have hwJacHi_eq :
      wJacHif.toReal = (1 / 2) * (YMax.toReal - bp.alphaLo.toReal * (ivSqLo ubx.ua ubx.ub).toReal) := by
    dsimp only [wJacHif]
    rw [toReal_fmul, toReal_fsub hYMax_d (fmul_den_pos halpha_d huSq_d), toReal_fmul, toReal_fhalf]
  have hwJacHi_le : J.wJac / S ^ 3 ≤ wJacHif.toReal := by
    rw [hwJacHi_eq]
    have hm := mul_le_mul_of_nonneg_left huSq_le (by linarith only [halpha_ge1] : 0 ≤ bp.alphaLo.toReal)
    linarith only [hjac_Y, hm]
  rcases wCubHiFrac_sound J hBand_save hnS hsigB_d hinvL_d hinvH_d hcCub_d
    hsb_d hsigLo_d hsigHi_d hxa_d hrt_d hua_d hub_d
    hsb hsigLo0 hsigLo_le hsigHi_ge hax hrt_ge hua hub with ⟨hwCubHi_d, hwCubHi_le⟩
  set wHif := fmin wJacHif (wCubHiFrac sb sigLo sigHi xa rtXbHi bp ubx)
  have hwHi_d : 0 < wHif.den := fmin_den_pos hwJacHi_d hwCubHi_d
  have hwHi_le : J.wJac / S ^ 3 ≤ wHif.toReal := by
    dsimp only [wHif]; rw [toReal_fmin hwJacHi_d hwCubHi_d]; exact le_min hwJacHi_le hwCubHi_le
  rcases hCases with hwHi_neg_b | ⟨hRes, hProjSx, hMas⟩
  · have hwHi_lt0 : wHif.toReal < 0 := by simpa using (flt_iff hwHi_d hf0_d).mp hwHi_neg_b
    have hw_nn : 0 ≤ J.wJac / S ^ 3 := div_nonneg J.wJac_nonneg (le_of_lt hS3)
    linarith only [hw_nn, hwHi_le, hwHi_lt0]
  · have hu0 : 0 ≤ ubx.u.toReal := by simpa using (fle_iff hf0_d hu_d).mp hu0_b
    have hu32 : ubx.u.toReal ≤ 3 / 2 := by simpa using (fle_iff hu_d hf32_d).mp hu32_b
    have hk0 : 0 ≤ ubx.khat.toReal := by simpa using (fle_iff hf0_d hk_d).mp hk0_b
    have hk1 : ubx.khat.toReal ≤ 1 := by simpa using (fle_iff hk_d hf1_d).mp hk1_b
    have hz0_lo : 0 ≤ ubx.z0.toReal := by simpa using (fle_iff hf0_d hz0_d).mp hz0_lo_b
    have hz0_hi : ubx.z0.toReal ≤ 1 / 2 := by simpa using (fle_iff hz0_d hfh_d).mp hz0_hi_b
    have hv_pos : 0 < ubx.vhat.toReal := by simpa using (flt_iff hf0_d hv_d).mp hv_pos_b
    have hv_rhoHi :
        ubx.vhat.toReal * (1 + 3 * bp.rhoHi.toReal) ≤ 3 + 2 * ubx.u.toReal := by
      have hr := (fle_iff
        (fmul_den_pos hv_d (fadd_den_pos hf1_d (fmul_den_pos hf3_d hrhoH_d)))
        (fadd_den_pos hf3_d (fmul_den_pos hf2_d hu_d))).mp hv_hi_b
      rw [toReal_fmul, toReal_fadd hf1_d (fmul_den_pos hf3_d hrhoH_d),
        toReal_fadd hf3_d (fmul_den_pos hf2_d hu_d),
        toReal_fmul, toReal_fmul, toReal_f1, toReal_f2, toReal_f3] at hr
      exact hr
    have hv_hi :
        ubx.vhat.toReal ≤ (3 + 2 * ubx.u.toReal) * ((n : ℝ) + 2) / (4 * (n : ℝ) + 2) := by
      have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by linarith only [hn4_r]
      have h4n2_pos : (0 : ℝ) < 4 * (n : ℝ) + 2 := by linarith only [hn4_r]
      rw [le_div_iff₀ h4n2_pos]
      have h1 : ubx.vhat.toReal * (1 + 3 * ((n : ℝ) / ((n : ℝ) + 2))) ≤
          ubx.vhat.toReal * (1 + 3 * bp.rhoHi.toReal) :=
        mul_le_mul_of_nonneg_left (by linarith only [hrhoHi_ge]) (le_of_lt hv_pos)
      have hid : (1 + 3 * ((n : ℝ) / ((n : ℝ) + 2))) * ((n : ℝ) + 2) = 4 * (n : ℝ) + 2 := by
        field_simp [ne_of_gt hn2_pos]; ring
      have hmul := mul_le_mul_of_nonneg_right (le_trans h1 hv_rhoHi) (le_of_lt hn2_pos)
      linarith [show ubx.vhat.toReal * (1 + 3 * ((n : ℝ) / ((n : ℝ) + 2))) * ((n : ℝ) + 2) =
        ubx.vhat.toReal * (4 * (n : ℝ) + 2) by rw [mul_assoc, hid], hmul]
    unfold checkUBoxResidual at hRes
    simp only [Bool.and_eq_true, and_assoc] at hRes
    rcases hRes with ⟨hmuLo_ge1_b, hmuHi_le2_b, hmu1_le0_b, hwD_nn_b, hrawWD_b,
      hRub_nn_b, hrhoLo_chk, hrhoHi_chk⟩
    have hmu1_le0 : mu1.toReal ≤ 0 := by simpa using (fle_iff hmu1_d hf0_d).mp hmu1_le0_b
    have hwD_nn : 0 ≤ ubx.wD.toReal := by simpa using (fle_iff hf0_d hwD_d).mp hwD_nn_b
    have hRub_nn : 0 ≤ ubx.Rub.toReal := by simpa using (fle_iff hf0_d hRub_d).mp hRub_nn_b
    have hmuLo_ge1 : 1 ≤ mu0.toReal + mu1.toReal * sb.toReal := by
      have hr := (fle_iff hf1_d (fadd_den_pos hmu0_d (fmul_den_pos hmu1_d hsb_d))).mp hmuLo_ge1_b
      rw [toReal_f1, toReal_fadd hmu0_d (fmul_den_pos hmu1_d hsb_d), toReal_fmul] at hr
      exact hr
    have hmuHi_le2 : mu0.toReal + mu1.toReal * sa.toReal ≤ 2 := by
      have hr := (fle_iff (fadd_den_pos hmu0_d (fmul_den_pos hmu1_d hsa_d)) hf2_d).mp hmuHi_le2_b
      rw [toReal_fadd hmu0_d (fmul_den_pos hmu1_d hsa_d), toReal_fmul, toReal_f2] at hr
      exact hr
    set s : ℝ := J.f3 ^ 2 / S ^ 3
    set μ : ℝ := muEff mu0.toReal mu1.toReal s
    set ν : ℝ := nuEff mu0.toReal mu1.toReal s
    have hμ1 : 1 ≤ μ := by
      dsimp only [μ, muEff]; have hm := mul_le_mul_of_nonpos_left hsb hmu1_le0; linarith
    have hμ2 : μ ≤ 2 := by
      dsimp only [μ, muEff]; have hm := mul_le_mul_of_nonpos_left has hmu1_le0; linarith
    have hwD_hi :
        3 * ν * (4 + (8 / 3) * ubx.u.toReal) -
            4 * (5 + (4 / 3) * ubx.u.toReal) * (2 * ubx.khat.toReal - ubx.khat.toReal ^ 2) ≤
          ubx.wD.toReal := by
      set gammaf := fadd f4 (fmul f8_3 ubx.u)
      have hgam_d : 0 < gammaf.den := fadd_den_pos hf4_d (fmul_den_pos hf83_d hu_d)
      set Mf := fadd f5 (fmul f4_3 ubx.u)
      have hMf_d : 0 < Mf.den := fadd_den_pos hf5_d (fmul_den_pos hf43_d hu_d)
      set nuHif := fadd mu0 (fmul f3 (fmul mu1 sa))
      have hnuHi_d : 0 < nuHif.den :=
        fadd_den_pos hmu0_d (fmul_den_pos hf3_d (fmul_den_pos hmu1_d hsa_d))
      set kqf := fsub (fmul f2 ubx.khat) (fmul ubx.khat ubx.khat)
      have hkq_d : 0 < kqf.den := fsub_den_pos (fmul_den_pos hf2_d hk_d) (fmul_den_pos hk_d hk_d)
      set rawWDf := fsub (fmul f3 (fmul nuHif gammaf)) (fmul f4 (fmul Mf kqf))
      have hraw_d : 0 < rawWDf.den :=
        fsub_den_pos (fmul_den_pos hf3_d (fmul_den_pos hnuHi_d hgam_d))
          (fmul_den_pos hf4_d (fmul_den_pos hMf_d hkq_d))
      have hraw_le : rawWDf.toReal ≤ ubx.wD.toReal := (fle_iff hraw_d hwD_d).mp hrawWD_b
      have hraw_eq :
          rawWDf.toReal =
            3 * (mu0.toReal + 3 * mu1.toReal * sa.toReal) * (4 + (8 / 3) * ubx.u.toReal) -
              4 * (5 + (4 / 3) * ubx.u.toReal) * (2 * ubx.khat.toReal - ubx.khat.toReal ^ 2) := by
        dsimp only [rawWDf, nuHif, gammaf, Mf, kqf]
        rw [toReal_fsub (fmul_den_pos hf3_d (fmul_den_pos hnuHi_d hgam_d))
          (fmul_den_pos hf4_d (fmul_den_pos hMf_d hkq_d))]
        simp only [toReal_fmul]
        rw [toReal_fadd hmu0_d (fmul_den_pos hf3_d (fmul_den_pos hmu1_d hsa_d)),
          toReal_fadd hf4_d (fmul_den_pos hf83_d hu_d),
          toReal_fadd hf5_d (fmul_den_pos hf43_d hu_d),
          toReal_fsub (fmul_den_pos hf2_d hk_d) (fmul_den_pos hk_d hk_d)]
        simp only [toReal_fmul, toReal_f2, toReal_f3, toReal_f4, toReal_f5, toReal_f8_3, toReal_f4_3]
        ring
      have hν_le : ν ≤ mu0.toReal + 3 * mu1.toReal * sa.toReal := by
        dsimp only [ν, nuEff]; have hm := mul_le_mul_of_nonpos_left has hmu1_le0; linarith
      have hm := mul_le_mul_of_nonneg_right hν_le (by linarith only [hu0] : 0 ≤ 4 + (8 / 3) * ubx.u.toReal)
      linarith only [hraw_le, hraw_eq, hm]
    rcases checkRhoEndpoint_sound hrhoL_d htStar_d htStar_num hu_d hv_d hk_d hz0_d hwD_d hRub_d
      hrhoLo_chk with ⟨hLo0, hLo1⟩
    rcases checkRhoEndpoint_sound hrhoH_d htStar_d htStar_num hu_d hv_d hk_d hz0_d hwD_d hRub_d
      hrhoHi_chk with ⟨hHi0, hHi1⟩
    have hRub_z0 :
        (let ρ : ℝ := (n : ℝ) / ((n : ℝ) + 2)
         let P0 : ℝ := ρ * ubx.wD.toReal
         let Q2 : ℝ := 24 * ubx.vhat.toReal ^ 2 * ρ / tStar.toReal
         P0 + Q2 * ubx.z0.toReal ^ 2 ≤ ubx.Rub.toReal) := by
      dsimp only
      have hl : ∀ r : ℝ,
          r * ubx.wD.toReal + (24 * ubx.vhat.toReal ^ 2 * r / tStar.toReal) * ubx.z0.toReal ^ 2 =
            0 + (ubx.wD.toReal + 24 * ubx.vhat.toReal ^ 2 * ubx.z0.toReal ^ 2 / tStar.toReal) * r := by
        intro r; ring
      rw [hl]
      exact affine_le_of_endpoints hrhoLo_le hrhoHi_ge (by rwa [← hl]) (by rwa [← hl])
    have hRub_z1 :
        (let ρ : ℝ := (n : ℝ) / ((n : ℝ) + 2)
         let M_AB : ℝ := 5 + (4 / 3) * ubx.u.toReal
         let P0 : ℝ := ρ * ubx.wD.toReal
         let L1 : ℝ :=
           ρ * (8 * M_AB * ubx.khat.toReal ^ 2 - 2 * ubx.wD.toReal) +
             (1 / tStar.toReal) *
               (4 * ubx.vhat.toReal ^ 2 * (1 + 3 * ρ) -
                 4 * (3 + 2 * ubx.u.toReal) * ubx.vhat.toReal)
         let Q2 : ℝ := 24 * ubx.vhat.toReal ^ 2 * ρ / tStar.toReal
         (P0 + Q2 * ubx.z0.toReal ^ 2) + (1 / 2) * (L1 - 2 * Q2 * ubx.z0.toReal) ≤
           ubx.Rub.toReal) := by
      dsimp only
      set M_AB : ℝ := 5 + (4 / 3) * ubx.u.toReal
      have hl : ∀ r : ℝ,
          (r * ubx.wD.toReal +
              (24 * ubx.vhat.toReal ^ 2 * r / tStar.toReal) * ubx.z0.toReal ^ 2) +
            (1 / 2) *
              ((r * (8 * M_AB * ubx.khat.toReal ^ 2 - 2 * ubx.wD.toReal) +
                (1 / tStar.toReal) *
                  (4 * ubx.vhat.toReal ^ 2 * (1 + 3 * r) -
                    4 * (3 + 2 * ubx.u.toReal) * ubx.vhat.toReal)) -
                2 * (24 * ubx.vhat.toReal ^ 2 * r / tStar.toReal) * ubx.z0.toReal) =
          ((1 / (2 * tStar.toReal)) *
            (4 * ubx.vhat.toReal ^ 2 - 4 * (3 + 2 * ubx.u.toReal) * ubx.vhat.toReal)) +
          (ubx.wD.toReal +
            (24 * ubx.vhat.toReal ^ 2 / tStar.toReal) * ubx.z0.toReal ^ 2 +
            (1 / 2) * (8 * M_AB * ubx.khat.toReal ^ 2 - 2 * ubx.wD.toReal) +
            (6 * ubx.vhat.toReal ^ 2 / tStar.toReal) -
            (24 * ubx.vhat.toReal ^ 2 / tStar.toReal) * ubx.z0.toReal) * r := by
        intro r; ring
      rw [hl]
      exact affine_le_of_endpoints hrhoLo_le hrhoHi_ge (by rwa [← hl]) (by rwa [← hl])
    have hGrad_q : ∀ k : Fin n, ∑ i : Fin n, J.qMuVec μ i * J.h3 i i k = 0 := by
      intro k
      have hg := hGrad k
      rw [quarticGrad_eq J hS mu0.toReal mu1.toReal k] at hg
      exact (mul_eq_zero.mp hg).resolve_left hS0
    have hLap_q :
        -(S - (n : ℝ)) * S * J.f4 + S * (2 * J.termA + J.termB) -
          μ * (-(S - (n : ℝ)) * J.f3 ^ 2 + 2 * J.f3 * J.termC) - 3 * ν * J.sumDSq ≤ 0 := by
      have hl := hLap
      rwa [quarticLaplacian_eq J hS mu0.toReal mu1.toReal] at hl
    have hMaster :=
      J.master_symmetrized_quartic_bochner_simons_bound hn4 hnS
        tStar.toReal μ ν ubx.u.toReal ubx.vhat.toReal ubx.khat.toReal ubx.z0.toReal
        ubx.wD.toReal ubx.Rub.toReal
        htStar_le htStar_half hu0 hu32 hμ1 hμ2 hk0 hk1 hz0_lo hz0_hi
        hv_pos hv_hi hwD_nn hwD_hi hRub_nn hRub_z0 hRub_z1 hGrad_q hLap_q
    rcases checkUBoxProjAndSx_sound J hBand_save hnS hbp_save
      hsa_d hsb_d hsigLo_d hsigHi_d hxb_d hrt_d hYMax_d hwHi_d hmu0_d hmu1_d hmu1_le0
      hua_d hub_d hth_d hsx_d hmuLo_ge1 hsa0 has hsb hsigLo0 hsigLo_le hsigHi_ge
      (le_trans hxa0 hax) hxb hrt_ge hua hub hjac_Y hwHi_le hProjSx with ⟨_, hphi_ub, hsx_ub⟩
    have hMas_lt := checkUBoxMaster_sound J hBand_save hnS hbp_save
      htStar_d htStar_num hsa_d hsb_d hsigLo_d hsigHi_d hxa_d hxb_d
      hmu0_d hmu1_d hmu1_le0 hua_d hub_d hu_d hRub_d hth_d hsx_d hc0W_d hnumB_d
      hu0 hRub_nn hmuLo_ge1 hsa0 has hsb hsigLo0 hsigLo_le hsigHi_ge
      hxa0 hax hxb hua hub hphi_ub hsx_ub hMas
    dsimp only [s, μ] at hMaster hMas_lt
    linarith only [hMaster, hMas_lt]

private theorem checkUBoxChain_sound {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    {sa sb sigLo sigHi xa xb rtXbHi YMax : Frac} {bp : BandSpec} {tStar mu0 mu1 : Frac}
    (hBand : BandValid bp n) (hnS : (n : ℝ) < S)
    (htStar_le : (S - (n : ℝ)) / S ≤ tStar.toReal)
    (hbp_chk : checkBandSpec bp = true)
    (htStar_d : 0 < tStar.den) (htStar_num : 0 < tStar.num) (htStar_half : tStar.toReal ≤ 1 / 2)
    (hsa_d : 0 < sa.den) (hsb_d : 0 < sb.den)
    (hsigLo_d : 0 < sigLo.den) (hsigHi_d : 0 < sigHi.den)
    (hxa_d : 0 < xa.den) (hxb_d : 0 < xb.den) (hrt_d : 0 < rtXbHi.den) (hYMax_d : 0 < YMax.den)
    (hmu0_d : 0 < mu0.den) (hmu1_d : 0 < mu1.den)
    (hsa0 : 0 ≤ sa.toReal)
    (has : sa.toReal ≤ J.f3 ^ 2 / S ^ 3) (hsb : J.f3 ^ 2 / S ^ 3 ≤ sb.toReal)
    (hsigLo0 : 0 ≤ sigLo.toReal)
    (hsigLo_le : sigLo.toReal ≤ J.sigmaNorm) (hsigHi_ge : J.sigmaNorm ≤ sigHi.toReal)
    (hxa0 : 0 ≤ xa.toReal) (hax : xa.toReal ≤ J.fDev / S ^ 2) (hxb : J.fDev / S ^ 2 ≤ xb.toReal)
    (hrt_ge : Real.sqrt (J.fDev / S ^ 2) ≤ rtXbHi.toReal)
    (hjac_Y : bp.alphaLo.toReal * J.uTilde ^ 2 + 2 * (J.wJac / S ^ 3) ≤ YMax.toReal)
    (hGrad : ∀ k : Fin n, quarticGrad S mu0.toReal mu1.toReal J k = 0)
    (hLap : quarticLaplacian S mu0.toReal mu1.toReal J ≤ 0) :
    ∀ (uboxes : List UBoxCert) (curU : Frac),
      0 < curU.den →
      curU.toReal ≤ J.uTilde →
      checkUBoxChain sa sb sigLo sigHi xa xb rtXbHi YMax bp tStar mu0 mu1 curU uboxes = true →
      False
  | [], _, _, _, hchk => by simp [checkUBoxChain] at hchk
  | [ubx], curU, hcur_d, hcur_le, hchk => by
      unfold checkUBoxChain at hchk
      simp only [Bool.and_eq_true, and_assoc] at hchk
      rcases hchk with ⟨hua_cur, hub0_b, hY_ub_b, hub_chk⟩
      have hub_save := hub_chk
      unfold checkUBox checkUBoxDomains checkUBoxPosDen at hub_chk
      simp only [Bool.and_eq_true, posDen_iff, and_assoc] at hub_chk
      have hua_d : 0 < ubx.ua.den := hub_chk.1
      have hub_d : 0 < ubx.ub.den := hub_chk.2.1
      have hbp_save := hbp_chk
      unfold checkBandSpec at hbp_chk
      simp only [Bool.and_eq_true, posDen_iff, and_assoc] at hbp_chk
      have halpha_d : 0 < bp.alphaLo.den := hbp_chk.2.2.2.2.1
      have hf0_d : (0 : ℤ) < f0.den := by decide
      have hua : ubx.ua.toReal ≤ J.uTilde :=
        le_trans ((fle_iff hua_d hcur_d).mp hua_cur) hcur_le
      have hub0 : 0 ≤ ubx.ub.toReal := by simpa using (fle_iff hf0_d hub_d).mp hub0_b
      have hY_ub : YMax.toReal ≤ bp.alphaLo.toReal * ubx.ub.toReal ^ 2 := by
        have hr := (fle_iff hYMax_d (fmul_den_pos halpha_d (fmul_den_pos hub_d hub_d))).mp hY_ub_b
        rw [toReal_fmul, toReal_fmul, ← sq] at hr
        exact hr
      have hub : J.uTilde ≤ ubx.ub.toReal := by
        by_contra hgt
        push Not at hgt
        have hS : 0 < S := lt_trans (by exact_mod_cast (by linarith [hBand.1] : 0 < n)) hnS
        have hw_nn : 0 ≤ 2 * (J.wJac / S ^ 3) :=
          mul_nonneg zero_le_two (div_nonneg J.wJac_nonneg (pow_nonneg (le_of_lt hS) 3))
        have hα_pos : 0 < bp.alphaLo.toReal := by linarith [hBand.2.2.2.2.2.2.2.2.1]
        have hu2_gt : ubx.ub.toReal ^ 2 < J.uTilde ^ 2 := by
          have hp := mul_lt_mul' (le_of_lt hgt) hgt hub0 (lt_of_le_of_lt hub0 hgt)
          linarith [show ubx.ub.toReal * ubx.ub.toReal = ubx.ub.toReal ^ 2 by ring,
            show J.uTilde * J.uTilde = J.uTilde ^ 2 by ring, hp]
        have hm := mul_lt_mul_of_pos_left hu2_gt hα_pos
        linarith only [hjac_Y, hw_nn, hY_ub, hm]
      exact checkUBox_sound J hBand hnS htStar_le hbp_save htStar_d htStar_num htStar_half
        hsa_d hsb_d hsigLo_d hsigHi_d hxa_d hxb_d hrt_d hYMax_d hmu0_d hmu1_d hsa0 has hsb
        hsigLo0 hsigLo_le hsigHi_ge hxa0 hax hxb hrt_ge hua hub hjac_Y hGrad hLap hub_save
  | ubx :: ubx2 :: rest, curU, hcur_d, hcur_le, hchk => by
      simp only [checkUBoxChain, Bool.and_eq_true, and_assoc] at hchk
      rcases hchk with ⟨hua_cur, hub_chk, hrest_chk⟩
      have hub_save := hub_chk
      unfold checkUBox checkUBoxDomains checkUBoxPosDen at hub_chk
      simp only [Bool.and_eq_true, posDen_iff, and_assoc] at hub_chk
      have hua_d : 0 < ubx.ua.den := hub_chk.1
      have hub_d : 0 < ubx.ub.den := hub_chk.2.1
      by_cases hle_u : J.uTilde ≤ ubx.ub.toReal
      · have hua : ubx.ua.toReal ≤ J.uTilde :=
          le_trans ((fle_iff hua_d hcur_d).mp hua_cur) hcur_le
        exact checkUBox_sound J hBand hnS htStar_le hbp_chk htStar_d htStar_num htStar_half
          hsa_d hsb_d hsigLo_d hsigHi_d hxa_d hxb_d hrt_d hYMax_d hmu0_d hmu1_d hsa0 has hsb
          hsigLo0 hsigLo_le hsigHi_ge hxa0 hax hxb hrt_ge hua hle_u hjac_Y hGrad hLap hub_save
      · push Not at hle_u
        exact checkUBoxChain_sound J hBand hnS htStar_le hbp_chk htStar_d htStar_num htStar_half
          hsa_d hsb_d hsigLo_d hsigHi_d hxa_d hxb_d hrt_d hYMax_d hmu0_d hmu1_d hsa0 has hsb
          hsigLo0 hsigLo_le hsigHi_ge hxa0 hax hxb hrt_ge hjac_Y hGrad hLap
          (ubx2 :: rest) ubx.ub hub_d (le_of_lt hle_u) hrest_chk

theorem checkXBox_sound {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    {sa sb sigLo sigHi : Frac} {bp : BandSpec} {tStar mu0 mu1 : Frac} {box : XBoxCert}
    (hBand : BandValid bp n) (hnS : (n : ℝ) < S)
    (htStar_le : (S - (n : ℝ)) / S ≤ tStar.toReal)
    (hbp_chk : checkBandSpec bp = true)
    (htStar_d : 0 < tStar.den) (htStar_num : 0 < tStar.num) (htStar_half : tStar.toReal ≤ 1 / 2)
    (hsa_d : 0 < sa.den) (hsb_d : 0 < sb.den)
    (hsigLo_d : 0 < sigLo.den) (hsigHi_d : 0 < sigHi.den)
    (hmu0_d : 0 < mu0.den) (hmu1_d : 0 < mu1.den)
    (hsa0 : 0 ≤ sa.toReal)
    (has : sa.toReal ≤ J.f3 ^ 2 / S ^ 3) (hsb : J.f3 ^ 2 / S ^ 3 ≤ sb.toReal)
    (hsigLo0 : 0 ≤ sigLo.toReal)
    (hsigLo_le : sigLo.toReal ≤ J.sigmaNorm) (hsigHi_ge : J.sigmaNorm ≤ sigHi.toReal)
    (hax : box.xa.toReal ≤ J.fDev / S ^ 2) (hxb : J.fDev / S ^ 2 ≤ box.xb.toReal)
    (hGrad : ∀ k : Fin n, quarticGrad S mu0.toReal mu1.toReal J k = 0)
    (hLap : quarticLaplacian S mu0.toReal mu1.toReal J ≤ 0)
    (hchk : checkXBox sa sb sigLo sigHi bp tStar mu0 mu1 box = true) :
    False := by
  unfold checkXBox at hchk
  simp only [Bool.and_eq_true, posDen_iff, and_assoc] at hchk
  rcases hchk with ⟨hxa_d, hxb_d, hrt_d, hxa0_b, hxab_b, hrt0_b, hrt_sq_b, hU_chk⟩
  have _ := hxab_b
  have hf0_d : (0 : ℤ) < f0.den := by decide
  have hf1_d : (0 : ℤ) < f1.den := by decide
  have hf2_d : (0 : ℤ) < f2.den := by decide
  have hxa0 : 0 ≤ box.xa.toReal := by simpa using (fle_iff hf0_d hxa_d).mp hxa0_b
  have hrt0 : 0 ≤ box.rtXbHi.toReal := by simpa using (fle_iff hf0_d hrt_d).mp hrt0_b
  have hrt_ge : Real.sqrt (J.fDev / S ^ 2) ≤ box.rtXbHi.toReal := by
    have hsq : box.xb.toReal ≤ box.rtXbHi.toReal ^ 2 := by
      have hr := (fle_iff hxb_d (fmul_den_pos hrt_d hrt_d)).mp hrt_sq_b
      rwa [toReal_fmul, ← sq] at hr
    calc
      Real.sqrt (J.fDev / S ^ 2) ≤ Real.sqrt (box.rtXbHi.toReal ^ 2) :=
        Real.sqrt_le_sqrt (le_trans hxb hsq)
      _ = box.rtXbHi.toReal := Real.sqrt_sq hrt0
  have hbp_save := hbp_chk
  unfold checkBandSpec at hbp_chk
  simp only [Bool.and_eq_true, posDen_iff, and_assoc] at hbp_chk
  rcases hbp_chk with ⟨hsigA_d, _, hinvL_d, _, halpha_d, _, _⟩
  set jacBasef := fsub (fsub f1 (fmul f2 bp.sigA)) (fmul (fadd f1 bp.invN2Lo) sa)
  have hjac_d : 0 < jacBasef.den :=
    fsub_den_pos (fsub_den_pos hf1_d (fmul_den_pos hf2_d hsigA_d))
      (fmul_den_pos (fadd_den_pos hf1_d hinvL_d) hsa_d)
  set YMaxf := fsub jacBasef (fmul f2 box.xa)
  have hYMax_d : 0 < YMaxf.den := fsub_den_pos hjac_d (fmul_den_pos hf2_d hxa_d)
  have hBand_save := hBand
  rcases hBand with ⟨hn4, _, hsigA_le, _, hinvL0, hinvL_le, _, _, halpha_ge1, halpha_le_n, _⟩
  have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hS : 0 < S := lt_trans (by linarith only [hn4_r]) hnS
  have hS0 : S ≠ 0 := ne_of_gt hS
  have hS3 : 0 < S ^ 3 := pow_pos hS 3
  have hjac_Y : bp.alphaLo.toReal * J.uTilde ^ 2 + 2 * (J.wJac / S ^ 3) ≤ YMaxf.toReal := by
    have hjb := J.jacobi_uJac_wJac_bound hn4 hS
    have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith only [hn4_r]
    have hdiv := div_le_div_of_nonneg_right hjb (le_of_lt hS3)
    have hl :
        ((((n : ℝ) - 2) / ((n : ℝ) - 3)) * J.uJac ^ 2 + 2 * J.wJac) / S ^ 3 =
          (((n : ℝ) - 2) / ((n : ℝ) - 3)) * (J.uJac ^ 2 / S ^ 3) + 2 * (J.wJac / S ^ 3) := by
      field_simp [hS0]
    have hr :
        ((1 - 2 / (n : ℝ)) * S ^ 3 - 2 * S * J.fDev -
            (((n : ℝ) - 1) / ((n : ℝ) - 2)) * J.f3 ^ 2) / S ^ 3 =
          (1 - 2 / (n : ℝ)) - 2 * (J.fDev / S ^ 2) -
            (1 + 1 / ((n : ℝ) - 2)) * (J.f3 ^ 2 / S ^ 3) := by
      field_simp [hS0, ne_of_gt hn2_pos]; ring
    rw [hl, hr, ← J.uTilde_sq_eq hS] at hdiv
    have hYMax_eq :
        YMaxf.toReal =
          (1 - 2 * bp.sigA.toReal) - (1 + bp.invN2Lo.toReal) * sa.toReal - 2 * box.xa.toReal := by
      dsimp only [YMaxf, jacBasef]
      rw [toReal_fsub hjac_d (fmul_den_pos hf2_d hxa_d),
        toReal_fsub (fsub_den_pos hf1_d (fmul_den_pos hf2_d hsigA_d))
          (fmul_den_pos (fadd_den_pos hf1_d hinvL_d) hsa_d),
        toReal_fsub hf1_d (fmul_den_pos hf2_d hsigA_d),
        toReal_fmul, toReal_fmul, toReal_fmul, toReal_fadd hf1_d hinvL_d, toReal_f1, toReal_f2]
    rw [hYMax_eq]
    have hm_α := mul_le_mul_of_nonneg_right halpha_le_n (sq_nonneg J.uTilde)
    have h1 : 2 * bp.sigA.toReal ≤ 2 / (n : ℝ) := by
      rw [show (2 : ℝ) / (n : ℝ) = 2 * (1 / (n : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_left hsigA_le (by norm_num)
    have h2 : (1 + bp.invN2Lo.toReal) * sa.toReal ≤ (1 + 1 / ((n : ℝ) - 2)) * (J.f3 ^ 2 / S ^ 3) :=
      mul_le_mul (by linarith only [hinvL_le]) has hsa0 (by linarith only [hn2_pos, hinvL0, hinvL_le])
    linarith only [hdiv, hm_α, h1, h2, hax]
  cases hub : box.uBoxes with
  | nil =>
      rw [hub] at hU_chk
      have hY_lt0 : YMaxf.toReal < 0 := by simpa using (flt_iff hYMax_d hf0_d).mp hU_chk
      have hu_nn : 0 ≤ bp.alphaLo.toReal * J.uTilde ^ 2 :=
        mul_nonneg (by linarith only [halpha_ge1]) (sq_nonneg _)
      have hw_nn : 0 ≤ 2 * (J.wJac / S ^ 3) :=
        mul_nonneg zero_le_two (div_nonneg J.wJac_nonneg (le_of_lt hS3))
      linarith only [hjac_Y, hY_lt0, hu_nn, hw_nn]
  | cons u0 rest =>
      rw [hub] at hU_chk
      simp only [Bool.and_eq_true, and_assoc] at hU_chk
      rcases hU_chk with ⟨hu0_le0_b, hY_u0_b, hchain_chk⟩
      have hchain_save := hchain_chk
      cases rest with
      | nil =>
          unfold checkUBoxChain at hchain_chk
          simp only [Bool.and_eq_true, and_assoc] at hchain_chk
          have hu0_chk := hchain_chk.2.2.2
          unfold checkUBox checkUBoxDomains checkUBoxPosDen at hu0_chk
          simp only [Bool.and_eq_true, posDen_iff, and_assoc] at hu0_chk
          have hua_d : 0 < u0.ua.den := hu0_chk.1
          have hua_le0 : u0.ua.toReal ≤ 0 := by simpa using (fle_iff hua_d hf0_d).mp hu0_le0_b
          have hY_ua : YMaxf.toReal ≤ bp.alphaLo.toReal * u0.ua.toReal ^ 2 := by
            have hr := (fle_iff hYMax_d (fmul_den_pos halpha_d (fmul_den_pos hua_d hua_d))).mp hY_u0_b
            rw [toReal_fmul, toReal_fmul, ← sq] at hr; exact hr
          have hua_le_u : u0.ua.toReal ≤ J.uTilde := by
            by_contra hlt
            push Not at hlt
            have hw_nn : 0 ≤ 2 * (J.wJac / S ^ 3) :=
              mul_nonneg zero_le_two (div_nonneg J.wJac_nonneg (le_of_lt hS3))
            have hna0 : 0 ≤ -u0.ua.toReal := by linarith only [hua_le0]
            have hnlt : -u0.ua.toReal < -J.uTilde := by linarith only [hlt]
            have hp := mul_lt_mul' (le_of_lt hnlt) hnlt hna0 (lt_of_le_of_lt hna0 hnlt)
            have hu2_gt : u0.ua.toReal ^ 2 < J.uTilde ^ 2 := by
              linarith [show (-u0.ua.toReal) * (-u0.ua.toReal) = u0.ua.toReal ^ 2 by ring,
                show (-J.uTilde) * (-J.uTilde) = J.uTilde ^ 2 by ring, hp]
            have hm := mul_lt_mul_of_pos_left hu2_gt (by linarith only [halpha_ge1])
            linarith only [hjac_Y, hw_nn, hY_ua, hm]
          exact checkUBoxChain_sound J hBand_save hnS htStar_le hbp_save
            htStar_d htStar_num htStar_half hsa_d hsb_d hsigLo_d hsigHi_d
            hxa_d hxb_d hrt_d hYMax_d hmu0_d hmu1_d hsa0 has hsb hsigLo0 hsigLo_le hsigHi_ge
            hxa0 hax hxb hrt_ge hjac_Y hGrad hLap [u0] u0.ua hua_d hua_le_u hchain_save
      | cons u1 rest2 =>
          simp only [checkUBoxChain, Bool.and_eq_true, and_assoc] at hchain_chk
          have hu0_chk := hchain_chk.2.1
          unfold checkUBox checkUBoxDomains checkUBoxPosDen at hu0_chk
          simp only [Bool.and_eq_true, posDen_iff, and_assoc] at hu0_chk
          have hua_d : 0 < u0.ua.den := hu0_chk.1
          have hua_le0 : u0.ua.toReal ≤ 0 := by simpa using (fle_iff hua_d hf0_d).mp hu0_le0_b
          have hY_ua : YMaxf.toReal ≤ bp.alphaLo.toReal * u0.ua.toReal ^ 2 := by
            have hr := (fle_iff hYMax_d (fmul_den_pos halpha_d (fmul_den_pos hua_d hua_d))).mp hY_u0_b
            rw [toReal_fmul, toReal_fmul, ← sq] at hr; exact hr
          have hua_le_u : u0.ua.toReal ≤ J.uTilde := by
            by_contra hlt
            push Not at hlt
            have hw_nn : 0 ≤ 2 * (J.wJac / S ^ 3) :=
              mul_nonneg zero_le_two (div_nonneg J.wJac_nonneg (le_of_lt hS3))
            have hna0 : 0 ≤ -u0.ua.toReal := by linarith only [hua_le0]
            have hnlt : -u0.ua.toReal < -J.uTilde := by linarith only [hlt]
            have hp := mul_lt_mul' (le_of_lt hnlt) hnlt hna0 (lt_of_le_of_lt hna0 hnlt)
            have hu2_gt : u0.ua.toReal ^ 2 < J.uTilde ^ 2 := by
              linarith [show (-u0.ua.toReal) * (-u0.ua.toReal) = u0.ua.toReal ^ 2 by ring,
                show (-J.uTilde) * (-J.uTilde) = J.uTilde ^ 2 by ring, hp]
            have hm := mul_lt_mul_of_pos_left hu2_gt (by linarith only [halpha_ge1])
            linarith only [hjac_Y, hw_nn, hY_ua, hm]
          exact checkUBoxChain_sound J hBand_save hnS htStar_le hbp_save
            htStar_d htStar_num htStar_half hsa_d hsb_d hsigLo_d hsigHi_d
            hxa_d hxb_d hrt_d hYMax_d hmu0_d hmu1_d hsa0 has hsb hsigLo0 hsigLo_le hsigHi_ge
            hxa0 hax hxb hrt_ge hjac_Y hGrad hLap (u0 :: u1 :: rest2) u0.ua hua_d hua_le_u hchain_save

private theorem applyPrevCapsHi_sound {n : ℕ} {S : ℝ}
    (M : CompleteCSCMinimalHypersurfaceModel n S)
    (hn : 0 < n) (hS : 0 < S)
    (JLim : CSCMinimalHypersurfaceJet n S) (seq : ℕ → M.Point)
    (hf3 : Filter.Tendsto (fun m => (M.jet (seq m)).f3) Filter.atTop (𝓝 JLim.f3))
    (hf4 : Filter.Tendsto (fun m => (M.jet (seq m)).f4) Filter.atTop (𝓝 JLim.f4))
    (sa sb sMid : Frac) (hsa_d : 0 < sa.den) (hsb_d : 0 < sb.den) (hsm_d : 0 < sMid.den)
    (has : sa.toReal ≤ JLim.f3 ^ 2 / S ^ 3) (hsb : JLim.f3 ^ 2 / S ^ 3 ≤ sb.toReal) :
    ∀ (prevCaps : List PrevCap) (xHi : Frac),
      PrevCapsHold M prevCaps →
      0 < xHi.den →
      JLim.fDev / S ^ 2 ≤ xHi.toReal →
      0 < (applyPrevCapsHi sa sb sMid prevCaps xHi).den ∧
        JLim.fDev / S ^ 2 ≤ (applyPrevCapsHi sa sb sMid prevCaps xHi).toReal
  | [], xHi, _, hxHi_d, hxHi_le => ⟨hxHi_d, hxHi_le⟩
  | pc :: rest, xHi, hPrev, hxHi_d, hxHi_le => by
      have hpc :
          0 < pc.mu0.den ∧ 0 < pc.mu1.den ∧ 0 < pc.gCap.den ∧ pc.mu1.toReal ≤ 0 ∧
            ∀ p : M.Point,
              gVal pc.mu0.toReal pc.mu1.toReal ((M.jet p).fDev / S ^ 2)
                  ((M.jet p).f3 ^ 2 / S ^ 3) ≤ pc.gCap.toReal :=
        hPrev pc List.mem_cons_self
      rcases hpc with ⟨hmu0_d, hmu1_d, hg_d, hmu1_le, hp_bound⟩
      have hrest : PrevCapsHold M rest := fun q hq => hPrev q (List.mem_cons_of_mem _ hq)
      have hJ_g :
          gVal pc.mu0.toReal pc.mu1.toReal (JLim.fDev / S ^ 2) (JLim.f3 ^ 2 / S ^ 3) ≤
            pc.gCap.toReal :=
        gVal_le_of_seq_tendsto M hn hS JLim seq hf3 hf4 _ _ _ hp_bound
      have hf2_d : (0 : ℤ) < f2.den := by decide
      have hf3_d : (0 : ℤ) < f3.den := by decide
      have hf4_d : (0 : ℤ) < f4.den := by decide
      have hf13_d : (0 : ℤ) < f1_3.den := by decide
      set c2f := fmul pc.mu1 f1_3
      have hc2_d : 0 < c2f.den := fmul_den_pos hmu1_d hf13_d
      set t0f := fsub (fmul f4 pc.gCap) (fmul c2f (fmul sMid sMid))
      have ht0_d : 0 < t0f.den :=
        fsub_den_pos (fmul_den_pos hf4_d hg_d) (fmul_den_pos hc2_d (fmul_den_pos hsm_d hsm_d))
      set t1f := fadd (fmul (fsub (fmul f2 pc.mu0) f3) f1_3) (fmul f2 (fmul c2f sMid))
      have ht1_d : 0 < t1f.den :=
        fadd_den_pos
          (fmul_den_pos (fsub_den_pos (fmul_den_pos hf2_d hmu0_d) hf3_d) hf13_d)
          (fmul_den_pos hf2_d (fmul_den_pos hc2_d hsm_d))
      set ubf := fmax (fadd t0f (fmul t1f sa)) (fadd t0f (fmul t1f sb))
      have hub_d : 0 < ubf.den :=
        fmax_den_pos (fadd_den_pos ht0_d (fmul_den_pos ht1_d hsa_d))
          (fadd_den_pos ht0_d (fmul_den_pos ht1_d hsb_d))
      have hx_ub : JLim.fDev / S ^ 2 ≤ ubf.toReal := by
        set s : ℝ := JLim.f3 ^ 2 / S ^ 3
        set x : ℝ := JLim.fDev / S ^ 2
        have hx_quad :
            x ≤ 4 * pc.gCap.toReal + ((2 * pc.mu0.toReal - 3) / 3) * s +
              (pc.mu1.toReal / 3) * s ^ 2 := by
          unfold gVal at hJ_g; linarith
        have htan_quad :
            4 * pc.gCap.toReal + ((2 * pc.mu0.toReal - 3) / 3) * s +
                (pc.mu1.toReal / 3) * s ^ 2 ≤
              t0f.toReal + t1f.toReal * s := by
          have ht0_eq :
              t0f.toReal = 4 * pc.gCap.toReal - (pc.mu1.toReal / 3) * sMid.toReal ^ 2 := by
            dsimp only [t0f]
            rw [toReal_fsub (fmul_den_pos hf4_d hg_d)
              (fmul_den_pos hc2_d (fmul_den_pos hsm_d hsm_d))]
            simp only [c2f, toReal_fmul, toReal_f4, toReal_f1_3]; ring
          have ht1_eq :
              t1f.toReal =
                (2 * pc.mu0.toReal - 3) / 3 + 2 * (pc.mu1.toReal / 3) * sMid.toReal := by
            dsimp only [t1f]
            rw [toReal_fadd
              (fmul_den_pos (fsub_den_pos (fmul_den_pos hf2_d hmu0_d) hf3_d) hf13_d)
              (fmul_den_pos hf2_d (fmul_den_pos hc2_d hsm_d))]
            simp only [toReal_fmul]
            rw [toReal_fsub (fmul_den_pos hf2_d hmu0_d) hf3_d]
            simp only [c2f, toReal_fmul, toReal_f2, toReal_f3, toReal_f1_3]; ring
          have hdiff :
              (t0f.toReal + t1f.toReal * s) -
                (4 * pc.gCap.toReal + ((2 * pc.mu0.toReal - 3) / 3) * s +
                  (pc.mu1.toReal / 3) * s ^ 2) =
                (-(pc.mu1.toReal / 3)) * (s - sMid.toReal) ^ 2 := by
            rw [ht0_eq, ht1_eq]; ring
          have hnn : 0 ≤ (-(pc.mu1.toReal / 3)) * (s - sMid.toReal) ^ 2 :=
            mul_nonneg (by linarith only [hmu1_le]) (sq_nonneg _)
          linarith only [hdiff, hnn]
        have hub_eq :
            ubf.toReal =
              max (t0f.toReal + t1f.toReal * sa.toReal) (t0f.toReal + t1f.toReal * sb.toReal) := by
          dsimp only [ubf]
          rw [toReal_fmax (fadd_den_pos ht0_d (fmul_den_pos ht1_d hsa_d))
            (fadd_den_pos ht0_d (fmul_den_pos ht1_d hsb_d)),
            toReal_fadd ht0_d (fmul_den_pos ht1_d hsa_d),
            toReal_fadd ht0_d (fmul_den_pos ht1_d hsb_d),
            toReal_fmul, toReal_fmul]
        have haff : t0f.toReal + t1f.toReal * s ≤ ubf.toReal := by
          rw [hub_eq]
          exact affine_le_of_endpoints has hsb (le_max_left _ _) (le_max_right _ _)
        exact le_trans hx_quad (le_trans htan_quad haff)
      set nextXHi := fmin xHi ubf
      have hnext_d : 0 < nextXHi.den := fmin_den_pos hxHi_d hub_d
      have hnext_le : JLim.fDev / S ^ 2 ≤ nextXHi.toReal := by
        dsimp only [nextXHi]; rw [toReal_fmin hxHi_d hub_d]; exact le_min hxHi_le hx_ub
      exact applyPrevCapsHi_sound M hn hS JLim seq hf3 hf4 sa sb sMid hsa_d hsb_d hsm_d has hsb
        rest nextXHi hrest hnext_d hnext_le

private theorem checkXBoxChain_sound {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    {sa sb sigLo sigHi : Frac} {bp : BandSpec} {tStar mu0 mu1 : Frac}
    (hBand : BandValid bp n) (hnS : (n : ℝ) < S)
    (htStar_le : (S - (n : ℝ)) / S ≤ tStar.toReal)
    (hbp_chk : checkBandSpec bp = true)
    (htStar_d : 0 < tStar.den) (htStar_num : 0 < tStar.num) (htStar_half : tStar.toReal ≤ 1 / 2)
    (hsa_d : 0 < sa.den) (hsb_d : 0 < sb.den)
    (hsigLo_d : 0 < sigLo.den) (hsigHi_d : 0 < sigHi.den)
    (hmu0_d : 0 < mu0.den) (hmu1_d : 0 < mu1.den)
    (hsa0 : 0 ≤ sa.toReal)
    (has : sa.toReal ≤ J.f3 ^ 2 / S ^ 3) (hsb : J.f3 ^ 2 / S ^ 3 ≤ sb.toReal)
    (hsigLo0 : 0 ≤ sigLo.toReal)
    (hsigLo_le : sigLo.toReal ≤ J.sigmaNorm) (hsigHi_ge : J.sigmaNorm ≤ sigHi.toReal)
    (hGrad : ∀ k : Fin n, quarticGrad S mu0.toReal mu1.toReal J k = 0)
    (hLap : quarticLaplacian S mu0.toReal mu1.toReal J ≤ 0) :
    ∀ (boxes : List XBoxCert) (curX xHi : Frac),
      0 < curX.den → 0 < xHi.den →
      curX.toReal ≤ J.fDev / S ^ 2 →
      J.fDev / S ^ 2 ≤ xHi.toReal →
      checkXBoxChain sa sb sigLo sigHi bp tStar mu0 mu1 curX xHi boxes = true →
      False
  | [], _, _, _, _, _, _, hchk => by simp [checkXBoxChain] at hchk
  | [b], curX, xHi, hcur_d, hxHi_d, hcur_le, hxHi_le, hchk => by
      unfold checkXBoxChain at hchk
      simp only [Bool.and_eq_true, and_assoc] at hchk
      rcases hchk with ⟨hxa_cur, hxHi_xb, hb_chk⟩
      have hb_save := hb_chk
      unfold checkXBox at hb_chk
      simp only [Bool.and_eq_true, posDen_iff, and_assoc] at hb_chk
      have hxa_d : 0 < b.xa.den := hb_chk.1
      have hxb_d : 0 < b.xb.den := hb_chk.2.1
      have hax : b.xa.toReal ≤ J.fDev / S ^ 2 :=
        le_trans ((fle_iff hxa_d hcur_d).mp hxa_cur) hcur_le
      have hxb : J.fDev / S ^ 2 ≤ b.xb.toReal :=
        le_trans hxHi_le ((fle_iff hxHi_d hxb_d).mp hxHi_xb)
      exact checkXBox_sound J hBand hnS htStar_le hbp_chk htStar_d htStar_num htStar_half
        hsa_d hsb_d hsigLo_d hsigHi_d hmu0_d hmu1_d hsa0 has hsb
        hsigLo0 hsigLo_le hsigHi_ge hax hxb hGrad hLap hb_save
  | b :: b2 :: rest, curX, xHi, hcur_d, hxHi_d, hcur_le, hxHi_le, hchk => by
      simp only [checkXBoxChain, Bool.and_eq_true, and_assoc] at hchk
      rcases hchk with ⟨hxa_cur, hb_chk, hrest_chk⟩
      have hb_save := hb_chk
      unfold checkXBox at hb_chk
      simp only [Bool.and_eq_true, posDen_iff, and_assoc] at hb_chk
      have hxa_d : 0 < b.xa.den := hb_chk.1
      have hxb_d : 0 < b.xb.den := hb_chk.2.1
      by_cases hle_b : J.fDev / S ^ 2 ≤ b.xb.toReal
      · have hax : b.xa.toReal ≤ J.fDev / S ^ 2 :=
          le_trans ((fle_iff hxa_d hcur_d).mp hxa_cur) hcur_le
        exact checkXBox_sound J hBand hnS htStar_le hbp_chk htStar_d htStar_num htStar_half
          hsa_d hsb_d hsigLo_d hsigHi_d hmu0_d hmu1_d hsa0 has hsb
          hsigLo0 hsigLo_le hsigHi_ge hax hle_b hGrad hLap hb_save
      · push Not at hle_b
        exact checkXBoxChain_sound J hBand hnS htStar_le hbp_chk htStar_d htStar_num htStar_half
          hsa_d hsb_d hsigLo_d hsigHi_d hmu0_d hmu1_d hsa0 has hsb
          hsigLo0 hsigLo_le hsigHi_ge hGrad hLap (b2 :: rest) b.xb xHi
          hxb_d hxHi_d (le_of_lt hle_b) hxHi_le hrest_chk

private theorem checkSStrip_sound {n : ℕ} {S : ℝ}
    (M : CompleteCSCMinimalHypersurfaceModel n S)
    (JLim : CSCMinimalHypersurfaceJet n S) (seq : ℕ → M.Point)
    (hf3 : Filter.Tendsto (fun m => (M.jet (seq m)).f3) Filter.atTop (𝓝 JLim.f3))
    (hf4 : Filter.Tendsto (fun m => (M.jet (seq m)).f4) Filter.atTop (𝓝 JLim.f4))
    {bp : BandSpec} {tStar mu0 mu1 : Frac} {prevCaps : List PrevCap}
    {gTarget : Option Frac} {st : SStripCert}
    (hBand : BandValid bp n) (hnS : (n : ℝ) < S)
    (htStar_le : (S - (n : ℝ)) / S ≤ tStar.toReal)
    (hbp_chk : checkBandSpec bp = true)
    (htStar_d : 0 < tStar.den) (htStar_num : 0 < tStar.num) (htStar_half : tStar.toReal ≤ 1 / 2)
    (hmu0_d : 0 < mu0.den) (hmu1_d : 0 < mu1.den) (hmu1_le : mu1.toReal ≤ 0)
    (hPrev : PrevCapsHold M prevCaps)
    (hgT_prop :
      match gTarget with
      | none => True
      | some gT =>
          0 < gT.den ∧
            gT.toReal ≤ gVal mu0.toReal mu1.toReal (JLim.fDev / S ^ 2) (JLim.f3 ^ 2 / S ^ 3))
    (has : st.sa.toReal ≤ JLim.f3 ^ 2 / S ^ 3)
    (hsb : JLim.f3 ^ 2 / S ^ 3 ≤ st.sb.toReal)
    (hGrad : ∀ k : Fin n, quarticGrad S mu0.toReal mu1.toReal JLim k = 0)
    (hLap : quarticLaplacian S mu0.toReal mu1.toReal JLim ≤ 0)
    (hchk : checkSStrip bp tStar mu0 mu1 prevCaps gTarget st = true) :
    False := by
  unfold checkSStrip at hchk
  simp only [Bool.and_eq_true, posDen_iff, and_assoc] at hchk
  rcases hchk with ⟨hsa_d, hsb_d, hsigLo_d, hsigHi_d, hsa0_b, hsab_b, hsb1_b,
    hsigLo0_b, hsigLoHi_b, hsigLo_sq_b, hsigHi_sq_b, hboxes_chk⟩
  have _ := hsab_b; have _ := hsb1_b
  have hf0_d : (0 : ℤ) < f0.den := by decide
  have hf1_d : (0 : ℤ) < f1.den := by decide
  have hf2_d : (0 : ℤ) < f2.den := by decide
  have hf2_n : (0 : ℤ) < f2.num := by decide
  have hf3_d : (0 : ℤ) < f3.den := by decide
  have hf4_d : (0 : ℤ) < f4.den := by decide
  have hf13_d : (0 : ℤ) < f1_3.den := by decide
  have hsa0 : 0 ≤ st.sa.toReal := by simpa using (fle_iff hf0_d hsa_d).mp hsa0_b
  have hsigLo0 : 0 ≤ st.sigLo.toReal := by simpa using (fle_iff hf0_d hsigLo_d).mp hsigLo0_b
  have hsigHi0 : 0 ≤ st.sigHi.toReal :=
    le_trans hsigLo0 ((fle_iff hsigLo_d hsigHi_d).mp hsigLoHi_b)
  have hbp_save := hbp_chk
  unfold checkBandSpec at hbp_chk
  simp only [Bool.and_eq_true, posDen_iff, and_assoc] at hbp_chk
  rcases hbp_chk with ⟨hsigA_d, _, hinvL_d, _, _, _, _⟩
  have hn4 := hBand.1
  have hn_pos : 0 < n := by omega
  have hS : 0 < S := lt_trans (by exact_mod_cast hn_pos) hnS
  have hS0 : S ≠ 0 := ne_of_gt hS
  have hS3 : 0 < S ^ 3 := pow_pos hS 3
  rcases JLim.sigmaNorm_nonneg_and_sq hS with ⟨hσ_nn, hσ_sq⟩
  have hsigLo_le : st.sigLo.toReal ≤ JLim.sigmaNorm := by
    have hsq_le : st.sigLo.toReal ^ 2 ≤ JLim.sigmaNorm ^ 2 := by
      have hr := (fle_iff (fmul_den_pos hsigLo_d hsigLo_d) hsa_d).mp hsigLo_sq_b
      rw [toReal_fmul, ← sq] at hr
      rw [hσ_sq]; exact le_trans hr has
    by_contra hgt
    push Not at hgt
    have hp := mul_lt_mul' (le_of_lt hgt) hgt hσ_nn (lt_of_le_of_lt hσ_nn hgt)
    linarith [show JLim.sigmaNorm * JLim.sigmaNorm = JLim.sigmaNorm ^ 2 by ring,
      show st.sigLo.toReal * st.sigLo.toReal = st.sigLo.toReal ^ 2 by ring, hsq_le, hp]
  have hsigHi_ge : JLim.sigmaNorm ≤ st.sigHi.toReal := by
    have hsq_le : JLim.sigmaNorm ^ 2 ≤ st.sigHi.toReal ^ 2 := by
      have hr := (fle_iff hsb_d (fmul_den_pos hsigHi_d hsigHi_d)).mp hsigHi_sq_b
      rw [toReal_fmul, ← sq] at hr
      rw [hσ_sq]; exact le_trans hsb hr
    by_contra hgt
    push Not at hgt
    have hp := mul_lt_mul' (le_of_lt hgt) hgt hsigHi0 (lt_of_le_of_lt hsigHi0 hgt)
    linarith [show st.sigHi.toReal * st.sigHi.toReal = st.sigHi.toReal ^ 2 by ring,
      show JLim.sigmaNorm * JLim.sigmaNorm = JLim.sigmaNorm ^ 2 by ring, hsq_le, hp]
  set jacBasef := fsub (fsub f1 (fmul f2 bp.sigA)) (fmul (fadd f1 bp.invN2Lo) st.sa)
  have hjac_d : 0 < jacBasef.den :=
    fsub_den_pos (fsub_den_pos hf1_d (fmul_den_pos hf2_d hsigA_d))
      (fmul_den_pos (fadd_den_pos hf1_d hinvL_d) hsa_d)
  set xHi0f := fdiv jacBasef f2
  have hxHi0_d : 0 < xHi0f.den := fdiv_den_pos hjac_d hf2_n
  set sMidf := fdiv (fadd st.sa st.sb) f2
  have hsMid_d : 0 < sMidf.den := fdiv_den_pos (fadd_den_pos hsa_d hsb_d) hf2_n
  have hxHi0_le : JLim.fDev / S ^ 2 ≤ xHi0f.toReal := by
    have hjt := JLim.jacobi_four_block_trace_bound hn4 hS
    have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith only [hn4_r]
    have hnorm :
        2 * (JLim.fDev / S ^ 2) + (1 + 1 / ((n : ℝ) - 2)) * (JLim.f3 ^ 2 / S ^ 3) ≤
          1 - 2 / (n : ℝ) := by
      have hm := div_le_div_of_nonneg_right hjt (le_of_lt hS3)
      have hl : (2 * S * JLim.fDev + (((n : ℝ) - 1) / ((n : ℝ) - 2)) * JLim.f3 ^ 2) / S ^ 3 =
          2 * (JLim.fDev / S ^ 2) + (1 + 1 / ((n : ℝ) - 2)) * (JLim.f3 ^ 2 / S ^ 3) := by
        field_simp [hS0, ne_of_gt hn2_pos]; ring
      have hr : ((1 - 2 / (n : ℝ)) * S ^ 3) / S ^ 3 = 1 - 2 / (n : ℝ) := by
        field_simp [hS0]
      rwa [hl, hr] at hm
    have hxHi0_eq :
        xHi0f.toReal =
          ((1 - 2 * bp.sigA.toReal) - (1 + bp.invN2Lo.toReal) * st.sa.toReal) / 2 := by
      dsimp only [xHi0f, jacBasef]
      rw [toReal_fdiv hjac_d hf2_d hf2_n,
        toReal_fsub (fsub_den_pos hf1_d (fmul_den_pos hf2_d hsigA_d))
          (fmul_den_pos (fadd_den_pos hf1_d hinvL_d) hsa_d),
        toReal_fsub hf1_d (fmul_den_pos hf2_d hsigA_d),
        toReal_fmul, toReal_fmul, toReal_fadd hf1_d hinvL_d, toReal_f1, toReal_f2]
    rw [hxHi0_eq]
    have h1 : 2 * bp.sigA.toReal ≤ 2 / (n : ℝ) := by
      rw [show (2 : ℝ) / (n : ℝ) = 2 * (1 / (n : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_left hBand.2.2.1 (by norm_num)
    have h2 :
        (1 + bp.invN2Lo.toReal) * st.sa.toReal ≤
          (1 + 1 / ((n : ℝ) - 2)) * (JLim.f3 ^ 2 / S ^ 3) :=
      mul_le_mul (by linarith only [hBand.2.2.2.2.2.1]) has hsa0 (by positivity)
    linarith only [hnorm, h1, h2]
  rcases applyPrevCapsHi_sound M hn_pos hS JLim seq hf3 hf4 st.sa st.sb sMidf
    hsa_d hsb_d hsMid_d has hsb prevCaps xHi0f hPrev hxHi0_d hxHi0_le with ⟨hxHi_d, hxHi_le⟩
  have hx_nn : 0 ≤ JLim.fDev / S ^ 2 := div_nonneg JLim.fDev_nonneg (sq_nonneg S)
  have hxLo_prop :
      0 < (xStripBounds st.sa st.sb bp prevCaps mu0 mu1 gTarget).1.den ∧
        (xStripBounds st.sa st.sb bp prevCaps mu0 mu1 gTarget).1.toReal ≤ JLim.fDev / S ^ 2 := by
    unfold xStripBounds
    cases gTarget with
    | none =>
        refine ⟨hf0_d, ?_⟩
        simpa using hx_nn
    | some gT =>
        rcases hgT_prop with ⟨hgT_d, hgT_le⟩
        set c0f := fmul f4 gT
        have hc0_d : 0 < c0f.den := fmul_den_pos hf4_d hgT_d
        set c1f := fmul (fsub (fmul f2 mu0) f3) f1_3
        have hc1_d : 0 < c1f.den :=
          fmul_den_pos (fsub_den_pos (fmul_den_pos hf2_d hmu0_d) hf3_d) hf13_d
        set c2f := fmul mu1 f1_3
        have hc2_d : 0 < c2f.den := fmul_den_pos hmu1_d hf13_d
        set vAf := fadd (fadd c0f (fmul c1f st.sa)) (fmul c2f (fmul st.sa st.sa))
        have hvA_d : 0 < vAf.den :=
          fadd_den_pos (fadd_den_pos hc0_d (fmul_den_pos hc1_d hsa_d))
            (fmul_den_pos hc2_d (fmul_den_pos hsa_d hsa_d))
        set vBf := fadd (fadd c0f (fmul c1f st.sb)) (fmul c2f (fmul st.sb st.sb))
        have hvB_d : 0 < vBf.den :=
          fadd_den_pos (fadd_den_pos hc0_d (fmul_den_pos hc1_d hsb_d))
            (fmul_den_pos hc2_d (fmul_den_pos hsb_d hsb_d))
        refine ⟨fmax_den_pos hf0_d (fmin_den_pos hvA_d hvB_d), ?_⟩
        rw [toReal_fmax hf0_d (fmin_den_pos hvA_d hvB_d), toReal_f0,
          toReal_fmin hvA_d hvB_d]
        refine max_le hx_nn ?_
        have hx_quad :
            4 * gT.toReal + ((2 * mu0.toReal - 3) / 3) * (JLim.f3 ^ 2 / S ^ 3) +
                (mu1.toReal / 3) * (JLim.f3 ^ 2 / S ^ 3) ^ 2 ≤
              JLim.fDev / S ^ 2 := by
          unfold gVal at hgT_le; linarith
        have hvA_eq :
            vAf.toReal =
              4 * gT.toReal + ((2 * mu0.toReal - 3) / 3) * st.sa.toReal +
                (mu1.toReal / 3) * st.sa.toReal ^ 2 := by
          dsimp only [vAf]
          rw [toReal_fadd (fadd_den_pos hc0_d (fmul_den_pos hc1_d hsa_d))
            (fmul_den_pos hc2_d (fmul_den_pos hsa_d hsa_d)),
            toReal_fadd hc0_d (fmul_den_pos hc1_d hsa_d)]
          dsimp only [c0f, c1f, c2f]
          simp only [toReal_fmul]
          rw [toReal_fsub (fmul_den_pos hf2_d hmu0_d) hf3_d]
          simp only [toReal_fmul, toReal_f2, toReal_f3, toReal_f4, toReal_f1_3]; ring
        have hvB_eq :
            vBf.toReal =
              4 * gT.toReal + ((2 * mu0.toReal - 3) / 3) * st.sb.toReal +
                (mu1.toReal / 3) * st.sb.toReal ^ 2 := by
          dsimp only [vBf]
          rw [toReal_fadd (fadd_den_pos hc0_d (fmul_den_pos hc1_d hsb_d))
            (fmul_den_pos hc2_d (fmul_den_pos hsb_d hsb_d)),
            toReal_fadd hc0_d (fmul_den_pos hc1_d hsb_d)]
          dsimp only [c0f, c1f, c2f]
          simp only [toReal_fmul]
          rw [toReal_fsub (fmul_den_pos hf2_d hmu0_d) hf3_d]
          simp only [toReal_fmul, toReal_f2, toReal_f3, toReal_f4, toReal_f1_3]; ring
        rw [hvA_eq, hvB_eq]
        exact le_trans (concave_quad_ge_min_endpoints has hsb (by linarith only [hmu1_le])) hx_quad
  rcases hxLo_prop with ⟨hxLo_d, hxLo_le⟩
  have hxHi_eq :
      (xStripBounds st.sa st.sb bp prevCaps mu0 mu1 gTarget).2 =
        applyPrevCapsHi st.sa st.sb sMidf prevCaps xHi0f := rfl
  rw [← hxHi_eq] at hxHi_d hxHi_le
  cases hxb : st.xBoxes with
  | nil =>
      rw [hxb] at hboxes_chk
      have hlt_x :
          (xStripBounds st.sa st.sb bp prevCaps mu0 mu1 gTarget).2.toReal <
            (xStripBounds st.sa st.sb bp prevCaps mu0 mu1 gTarget).1.toReal :=
        (flt_iff hxHi_d hxLo_d).mp hboxes_chk
      linarith only [hxLo_le, hxHi_le, hlt_x]
  | cons b rest =>
      rw [hxb] at hboxes_chk
      exact checkXBoxChain_sound JLim hBand hnS htStar_le hbp_save htStar_d htStar_num htStar_half
        hsa_d hsb_d hsigLo_d hsigHi_d hmu0_d hmu1_d hsa0 has hsb
        hsigLo0 hsigLo_le hsigHi_ge hGrad hLap (b :: rest)
        (xStripBounds st.sa st.sb bp prevCaps mu0 mu1 gTarget).1
        (xStripBounds st.sa st.sb bp prevCaps mu0 mu1 gTarget).2
        hxLo_d hxHi_d hxLo_le hxHi_le hboxes_chk

private theorem checkSStripChain_sound {n : ℕ} {S : ℝ}
    (M : CompleteCSCMinimalHypersurfaceModel n S)
    (JLim : CSCMinimalHypersurfaceJet n S) (seq : ℕ → M.Point)
    (hf3 : Filter.Tendsto (fun m => (M.jet (seq m)).f3) Filter.atTop (𝓝 JLim.f3))
    (hf4 : Filter.Tendsto (fun m => (M.jet (seq m)).f4) Filter.atTop (𝓝 JLim.f4))
    {bp : BandSpec} {tStar mu0 mu1 : Frac} {prevCaps : List PrevCap}
    {gTarget : Option Frac}
    (hBand : BandValid bp n) (hnS : (n : ℝ) < S)
    (htStar_le : (S - (n : ℝ)) / S ≤ tStar.toReal)
    (hbp_chk : checkBandSpec bp = true)
    (htStar_d : 0 < tStar.den) (htStar_num : 0 < tStar.num) (htStar_half : tStar.toReal ≤ 1 / 2)
    (hmu0_d : 0 < mu0.den) (hmu1_d : 0 < mu1.den) (hmu1_le : mu1.toReal ≤ 0)
    (hPrev : PrevCapsHold M prevCaps)
    (hgT_prop :
      match gTarget with
      | none => True
      | some gT =>
          0 < gT.den ∧
            gT.toReal ≤ gVal mu0.toReal mu1.toReal (JLim.fDev / S ^ 2) (JLim.f3 ^ 2 / S ^ 3))
    (hGrad : ∀ k : Fin n, quarticGrad S mu0.toReal mu1.toReal JLim k = 0)
    (hLap : quarticLaplacian S mu0.toReal mu1.toReal JLim ≤ 0) :
    ∀ (strips : List SStripCert) (curS : Frac),
      0 < curS.den →
      curS.toReal ≤ JLim.f3 ^ 2 / S ^ 3 →
      JLim.f3 ^ 2 / S ^ 3 ≤ 1 →
      checkSStripChain bp tStar mu0 mu1 prevCaps gTarget curS strips = true →
      False
  | [], _, _, _, _, hchk => by simp [checkSStripChain] at hchk
  | [st], curS, hcur_d, hcur_le, hs_le1, hchk => by
      unfold checkSStripChain at hchk
      simp only [Bool.and_eq_true, and_assoc] at hchk
      rcases hchk with ⟨hsa_eq, hsb_eq, hst_chk⟩
      have hst_save := hst_chk
      unfold checkSStrip at hst_chk
      simp only [Bool.and_eq_true, posDen_iff, and_assoc] at hst_chk
      have hsa_d : 0 < st.sa.den := hst_chk.1
      have hsb_d : 0 < st.sb.den := hst_chk.2.1
      have hf1_d : (0 : ℤ) < f1.den := by decide
      have has : st.sa.toReal ≤ JLim.f3 ^ 2 / S ^ 3 := by
        rw [feq_imp hsa_d hcur_d hsa_eq]; exact hcur_le
      have hsb : JLim.f3 ^ 2 / S ^ 3 ≤ st.sb.toReal := by
        rw [feq_imp hsb_d hf1_d hsb_eq, toReal_f1]; exact hs_le1
      exact checkSStrip_sound M JLim seq hf3 hf4 hBand hnS htStar_le hbp_chk htStar_d htStar_num
        htStar_half hmu0_d hmu1_d hmu1_le hPrev hgT_prop has hsb hGrad hLap hst_save
  | st :: st2 :: rest, curS, hcur_d, hcur_le, hs_le1, hchk => by
      simp only [checkSStripChain, Bool.and_eq_true, and_assoc] at hchk
      rcases hchk with ⟨hsa_eq, hst_chk, hrest_chk⟩
      have hst_save := hst_chk
      unfold checkSStrip at hst_chk
      simp only [Bool.and_eq_true, posDen_iff, and_assoc] at hst_chk
      have hsa_d : 0 < st.sa.den := hst_chk.1
      have hsb_d : 0 < st.sb.den := hst_chk.2.1
      by_cases hle_st : JLim.f3 ^ 2 / S ^ 3 ≤ st.sb.toReal
      · have has : st.sa.toReal ≤ JLim.f3 ^ 2 / S ^ 3 := by
          rw [feq_imp hsa_d hcur_d hsa_eq]; exact hcur_le
        exact checkSStrip_sound M JLim seq hf3 hf4 hBand hnS htStar_le hbp_chk htStar_d htStar_num
          htStar_half hmu0_d hmu1_d hmu1_le hPrev hgT_prop has hle_st hGrad hLap hst_save
      · push Not at hle_st
        exact checkSStripChain_sound M JLim seq hf3 hf4 hBand hnS htStar_le hbp_chk
          htStar_d htStar_num htStar_half hmu0_d hmu1_d hmu1_le hPrev hgT_prop hGrad hLap
          (st2 :: rest) st.sb hsb_d (le_of_lt hle_st) hs_le1 hrest_chk

private theorem checkCascadeAux_sound {n : ℕ} {S : ℝ}
    (M : CompleteCSCMinimalHypersurfaceModel n S)
    {bp : BandSpec} {tStar : Frac}
    (hBand : BandValid bp n) (hnS : (n : ℝ) < S)
    (htStar_le : (S - (n : ℝ)) / S ≤ tStar.toReal)
    (hbp_chk : checkBandSpec bp = true)
    (htStar_d : 0 < tStar.den) (htStar_num : 0 < tStar.num) (htStar_half : tStar.toReal ≤ 1 / 2) :
    ∀ (steps : List StepCert) (prevCaps : List PrevCap),
      PrevCapsHold M prevCaps →
      checkCascadeAux bp tStar prevCaps steps = true →
      False
  | [], _, _, hchk => by simp [checkCascadeAux] at hchk
  | [step], prevCaps, hPrev, hchk => by
      unfold checkCascadeAux at hchk
      simp only [Bool.and_eq_true, posDen_iff, and_assoc] at hchk
      rcases hchk with ⟨hmu0_d, hmu1_d, hmu1_b, _, hstrips_chk⟩
      have hf0_d : (0 : ℤ) < f0.den := by decide
      have hmu1_le : step.mu1.toReal ≤ 0 := by simpa using (fle_iff hmu1_d hf0_d).mp hmu1_b
      have hn_pos : 0 < n := by linarith [hBand.1]
      have hS : 0 < S := lt_trans (by exact_mod_cast hn_pos) hnS
      rcases M.omori_yau_quartic_limit step.mu0.toReal step.mu1.toReal with
        ⟨JLim, seq, hf3, hf4, _, hGrad, hLap⟩
      have hs0 : f0.toReal ≤ JLim.f3 ^ 2 / S ^ 3 := by
        rw [toReal_f0]; exact div_nonneg (sq_nonneg _) (pow_nonneg (le_of_lt hS) 3)
      have hs1 : JLim.f3 ^ 2 / S ^ 3 ≤ 1 :=
        (div_le_one (pow_pos hS 3)).mpr (JLim.f3_sq_le_cube hn_pos hS)
      exact checkSStripChain_sound M JLim seq hf3 hf4 hBand hnS htStar_le hbp_chk
        htStar_d htStar_num htStar_half hmu0_d hmu1_d hmu1_le hPrev trivial hGrad hLap
        step.strips f0 hf0_d hs0 hs1 hstrips_chk
  | step :: step2 :: rest, prevCaps, hPrev, hchk => by
      simp only [checkCascadeAux] at hchk
      cases hgT : step.gTarget with
      | none =>
          rw [hgT] at hchk; simp at hchk
      | some gT =>
          rw [hgT] at hchk
          simp only [Bool.and_eq_true, posDen_iff, and_assoc] at hchk
          rcases hchk with ⟨hmu0_d, hmu1_d, hgT_d, hmu1_b, hstrips_chk, hrest_chk⟩
          have hf0_d : (0 : ℤ) < f0.den := by decide
          have hmu1_le : step.mu1.toReal ≤ 0 := by simpa using (fle_iff hmu1_d hf0_d).mp hmu1_b
          have hn_pos : 0 < n := by linarith [hBand.1]
          have hS : 0 < S := lt_trans (by exact_mod_cast hn_pos) hnS
          rcases M.omori_yau_quartic_limit step.mu0.toReal step.mu1.toReal with
            ⟨JLim, seq, hf3, hf4, hSup, hGrad, hLap⟩
          have hs0 : f0.toReal ≤ JLim.f3 ^ 2 / S ^ 3 := by
            rw [toReal_f0]; exact div_nonneg (sq_nonneg _) (pow_nonneg (le_of_lt hS) 3)
          have hs1 : JLim.f3 ^ 2 / S ^ 3 ≤ 1 :=
            (div_le_one (pow_pos hS 3)).mpr (JLim.f3_sq_le_cube hn_pos hS)
          have hgJ_lt :
              gVal step.mu0.toReal step.mu1.toReal (JLim.fDev / S ^ 2) (JLim.f3 ^ 2 / S ^ 3) <
                gT.toReal := by
            by_contra hge
            push Not at hge
            exact checkSStripChain_sound (gTarget := some gT) M JLim seq hf3 hf4 hBand hnS
              htStar_le hbp_chk htStar_d htStar_num htStar_half hmu0_d hmu1_d hmu1_le hPrev
              ⟨hgT_d, hge⟩ hGrad hLap step.strips f0 hf0_d hs0 hs1 hstrips_chk
          have hp_cap : ∀ p : M.Point,
              gVal step.mu0.toReal step.mu1.toReal
                  ((M.jet p).fDev / S ^ 2) ((M.jet p).f3 ^ 2 / S ^ 3) ≤ gT.toReal := by
            intro p
            rw [gVal_le_iff_quarticPotential_le (M.jet p) hn_pos hS]
            have hJ_cap :
                quarticPotential S step.mu0.toReal step.mu1.toReal JLim ≤
                  S ^ 3 * (1 / (4 * (n : ℝ)) + gT.toReal) :=
              (gVal_le_iff_quarticPotential_le JLim hn_pos hS _ _ _).mp (le_of_lt hgJ_lt)
            exact le_trans (hSup p) hJ_cap
          have hPrev_next : PrevCapsHold M (prevCaps ++ [⟨step.mu0, step.mu1, gT⟩]) := by
            intro pc hmem
            rcases List.mem_append.mp hmem with hleft | hright
            · exact hPrev pc hleft
            · rcases List.mem_singleton.mp hright with rfl
              exact ⟨hmu0_d, hmu1_d, hgT_d, hmu1_le, hp_cap⟩
          exact checkCascadeAux_sound M hBand hnS htStar_le hbp_chk htStar_d htStar_num htStar_half
            (step2 :: rest) (prevCaps ++ [⟨step.mu0, step.mu1, gT⟩]) hPrev_next hrest_chk

/-- **Master Pure-Kernel Coupled `(s, x, ũ)` Cascade Soundness Theorem (`checkCascade_sound`)**:
if `checkCascade bp tStar steps = true` and `BandValid bp n`, then every complete minimal
hypersurface model `M : CompleteCSCMinimalHypersurfaceModel n S` with `S > n` satisfies
`tStar.toReal < (S - n) / S`. -/
theorem checkCascade_sound {n : ℕ} {S : ℝ}
    (M : CompleteCSCMinimalHypersurfaceModel n S)
    {bp : BandSpec} {tStar : Frac} {steps : List StepCert}
    (hBand : BandValid bp n) (hnS : (n : ℝ) < S)
    (hchk : checkCascade bp tStar steps = true) :
    tStar.toReal < (S - (n : ℝ)) / S := by
  unfold checkCascade at hchk
  simp only [Bool.and_eq_true, posDen_iff, and_assoc] at hchk
  rcases hchk with ⟨hbp_chk, htStar_d, htStar_pos_b, htStar_half_b, haux_chk⟩
  have hf0_d : (0 : ℤ) < f0.den := by decide
  have hfh_d : (0 : ℤ) < fhalf.den := by decide
  have htStar_pos : 0 < tStar.toReal := by simpa using (flt_iff hf0_d htStar_d).mp htStar_pos_b
  have htStar_num : 0 < tStar.num := pos_num_of_pos_toReal htStar_d htStar_pos
  have htStar_half : tStar.toReal ≤ 1 / 2 := by
    simpa using (fle_iff htStar_d hfh_d).mp htStar_half_b
  by_contra hnot
  push Not at hnot
  have hPrev_nil : PrevCapsHold M [] := fun _ h => absurd h List.not_mem_nil
  exact checkCascadeAux_sound M hBand hnS hnot hbp_chk htStar_d htStar_num htStar_half
    steps [] hPrev_nil haux_chk

/-! ## Dimension-Band Enclosure Helpers -/

/-- Builds `BandSpec` for a finite dimension interval `[nLo, nHi]` (`4 ≤ nLo ≤ nHi`) with explicit
cubic-deviation numerator `cCubNum` (`cCubHi = cCubNum / 10000`). -/
def makeIntervalBand (nLo nHi cCubNum : ℕ) : BandSpec where
  sigA := ⟨1, nHi⟩
  sigB := ⟨1, nLo⟩
  invN2Lo := ⟨1, (nHi : ℤ) - 2⟩
  invN2Hi := ⟨1, (nLo : ℤ) - 2⟩
  alphaLo := ⟨(nHi : ℤ) - 2, (nHi : ℤ) - 3⟩
  rhoLo := ⟨nLo, (nLo : ℤ) + 2⟩
  rhoHi := ⟨nHi, (nHi : ℤ) + 2⟩
  cCubHi := ⟨cCubNum, 10000⟩

/-- Builds `BandSpec` for an infinite dimension ray `[nLo, ∞)` (`4 ≤ nLo`). -/
def makeRayBand (nLo : ℕ) : BandSpec where
  sigA := ⟨0, 1⟩
  sigB := ⟨1, nLo⟩
  invN2Lo := ⟨0, 1⟩
  invN2Hi := ⟨1, (nLo : ℤ) - 2⟩
  alphaLo := ⟨1, 1⟩
  rhoLo := ⟨nLo, (nLo : ℤ) + 2⟩
  rhoHi := ⟨1, 1⟩
  cCubHi := ⟨1, 1⟩

theorem bandValid_interval (nLo nHi cCubNum n : ℕ) (h4 : 4 ≤ nLo) (hlo : nLo ≤ n) (hhi : n ≤ nHi)
    (hCub : (10000 * (nHi - 2)) ^ 2 ≤ (nHi * (nHi - 1)) * cCubNum ^ 2) :
    BandValid (makeIntervalBand nLo nHi cCubNum) n := by
  have hn4 : 4 ≤ n := le_trans h4 hlo
  have hlo_r : (4 : ℝ) ≤ (nLo : ℝ) := by exact_mod_cast h4
  have hn_lo_r : (nLo : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlo
  have hn_hi_r : (n : ℝ) ≤ (nHi : ℝ) := by exact_mod_cast hhi
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hlo_r, hn_lo_r]
  have hlo_pos : (0 : ℝ) < (nLo : ℝ) := by linarith only [hlo_r]
  have hhi_pos : (0 : ℝ) < (nHi : ℝ) := by linarith only [hn_pos, hn_hi_r]
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith only [hlo_r, hn_lo_r]
  have hhi1_pos : (0 : ℝ) < (nHi : ℝ) - 1 := by linarith only [hn1_pos, hn_hi_r]
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith only [hlo_r, hn_lo_r]
  have hlo2_pos : (0 : ℝ) < (nLo : ℝ) - 2 := by linarith only [hlo_r]
  have hhi2_pos : (0 : ℝ) < (nHi : ℝ) - 2 := by linarith only [hn2_pos, hn_hi_r]
  have hn3_pos : (0 : ℝ) < (n : ℝ) - 3 := by linarith only [hlo_r, hn_lo_r]
  have hhi3_pos : (0 : ℝ) < (nHi : ℝ) - 3 := by linarith only [hn3_pos, hn_hi_r]
  have hn_p2 : (0 : ℝ) < (n : ℝ) + 2 := by linarith only [hn_pos]
  have hlo_p2 : (0 : ℝ) < (nLo : ℝ) + 2 := by linarith only [hlo_pos]
  have hhi_p2 : (0 : ℝ) < (nHi : ℝ) + 2 := by linarith only [hhi_pos]
  unfold BandValid makeIntervalBand toReal
  push_cast
  refine ⟨hn4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact div_nonneg zero_le_one (le_of_lt hhi_pos)
  · exact one_div_le_one_div_of_le hn_pos hn_hi_r
  · exact one_div_le_one_div_of_le hlo_pos hn_lo_r
  · exact div_nonneg zero_le_one (le_of_lt hhi2_pos)
  · exact one_div_le_one_div_of_le hn2_pos (by linarith only [hn_hi_r])
  · exact one_div_le_one_div_of_le hlo2_pos (by linarith only [hn_lo_r])
  · rw [div_le_iff₀ hlo2_pos]; linarith only [hlo_r]
  · rw [one_le_div hhi3_pos]; linarith only [hlo_r, hn_lo_r, hn_hi_r]
  · rw [div_le_div_iff₀ hhi3_pos hn3_pos]; nlinarith only [hlo_r, hn_lo_r, hn_hi_r]
  · rw [div_le_iff₀ hhi3_pos]; linarith only [hlo_r, hn_lo_r, hn_hi_r]
  · exact div_pos hlo_pos hlo_p2
  · rw [div_le_div_iff₀ hlo_p2 hn_p2]; nlinarith only [hlo_r, hn_lo_r]
  · rw [div_le_div_iff₀ hn_p2 hhi_p2]; nlinarith only [hlo_r, hn_lo_r, hn_hi_r]
  · rw [div_le_iff₀ hhi_p2]; linarith only [hhi_pos]
  · have hmono_sq :
        ((n : ℝ) - 2) ^ 2 * ((nHi : ℝ) * ((nHi : ℝ) - 1)) ≤
          ((nHi : ℝ) - 2) ^ 2 * ((n : ℝ) * ((n : ℝ) - 1)) := by
      have hid :
          ((nHi : ℝ) - 2) ^ 2 * ((n : ℝ) * ((n : ℝ) - 1)) -
            ((n : ℝ) - 2) ^ 2 * ((nHi : ℝ) * ((nHi : ℝ) - 1)) =
          ((nHi : ℝ) - (n : ℝ)) *
            (3 * ((n : ℝ) - 4) * ((nHi : ℝ) - 4) +
              8 * ((n : ℝ) - 4) + 8 * ((nHi : ℝ) - 4) + 20) := by
        ring
      have hnn :
          0 ≤ ((nHi : ℝ) - (n : ℝ)) *
            (3 * ((n : ℝ) - 4) * ((nHi : ℝ) - 4) +
              8 * ((n : ℝ) - 4) + 8 * ((nHi : ℝ) - 4) + 20) :=
        mul_nonneg (by linarith only [hn_hi_r])
          (by nlinarith only [hlo_r, hn_lo_r, hn_hi_r])
      linarith only [hid, hnn]
    set A : ℕ := (10000 * (nHi - 2)) ^ 2
    set B : ℕ := nHi * (nHi - 1)
    set M : ℕ := cCubNum
    have hA_le_BM2 : A ≤ B * M ^ 2 := hCub
    have hA_le_r : (A : ℝ) ≤ (B : ℝ) * (M : ℝ) ^ 2 := by exact_mod_cast hA_le_BM2
    have hA_eq : (A : ℝ) = 10000 ^ 2 * ((nHi : ℝ) - 2) ^ 2 := by
      dsimp only [A]
      push_cast
      rw [Nat.cast_sub (by omega : 2 ≤ nHi)]
      push_cast; ring
    have hB_eq : (B : ℝ) = (nHi : ℝ) * ((nHi : ℝ) - 1) := by
      dsimp only [B]
      push_cast
      rw [Nat.cast_sub (by omega : 1 ≤ nHi)]
      push_cast; ring
    rw [hA_eq, hB_eq] at hA_le_r
    have hnn1_pos : 0 < (n : ℝ) * ((n : ℝ) - 1) := mul_pos hn_pos hn1_pos
    have hrt_pos : 0 < Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) := Real.sqrt_pos.mpr hnn1_pos
    rw [div_le_iff₀ hrt_pos]
    set R : ℝ := ((M : ℝ) / 10000) * Real.sqrt ((n : ℝ) * ((n : ℝ) - 1))
    have hR_nn : 0 ≤ R :=
      mul_nonneg (div_nonneg (Nat.cast_nonneg M) (by norm_num)) (le_of_lt hrt_pos)
    have hsq_le : ((n : ℝ) - 2) ^ 2 ≤ R ^ 2 := by
      have hR2 : R ^ 2 = ((M : ℝ) ^ 2 / 10000 ^ 2) * ((n : ℝ) * ((n : ℝ) - 1)) := by
        dsimp only [R]
        rw [mul_pow, Real.sq_sqrt (le_of_lt hnn1_pos)]
        ring
      rw [hR2]
      have hhi_prod_pos : 0 < (nHi : ℝ) * ((nHi : ℝ) - 1) := mul_pos hhi_pos hhi1_pos
      have hm1 := mul_le_mul_of_nonneg_left hmono_sq (by norm_num : (0 : ℝ) ≤ 10000 ^ 2)
      have hm2 := mul_le_mul_of_nonneg_right hA_le_r (le_of_lt hnn1_pos)
      have hcomb :
          (10000 ^ 2 * ((nHi : ℝ) * ((nHi : ℝ) - 1))) * ((n : ℝ) - 2) ^ 2 ≤
            (10000 ^ 2 * ((nHi : ℝ) * ((nHi : ℝ) - 1))) *
              (((M : ℝ) ^ 2 / 10000 ^ 2) * ((n : ℝ) * ((n : ℝ) - 1))) := by
        linarith [show 10000 ^ 2 * (((n : ℝ) - 2) ^ 2 * ((nHi : ℝ) * ((nHi : ℝ) - 1))) =
            (10000 ^ 2 * ((nHi : ℝ) * ((nHi : ℝ) - 1))) * ((n : ℝ) - 2) ^ 2 by ring,
          show 10000 ^ 2 * (((nHi : ℝ) - 2) ^ 2 * ((n : ℝ) * ((n : ℝ) - 1))) =
            (10000 ^ 2 * ((nHi : ℝ) - 2) ^ 2) * ((n : ℝ) * ((n : ℝ) - 1)) by ring,
          show ((nHi : ℝ) * ((nHi : ℝ) - 1) * (M : ℝ) ^ 2) * ((n : ℝ) * ((n : ℝ) - 1)) =
            (10000 ^ 2 * ((nHi : ℝ) * ((nHi : ℝ) - 1))) *
              (((M : ℝ) ^ 2 / 10000 ^ 2) * ((n : ℝ) * ((n : ℝ) - 1))) by ring,
          hm1, hm2]
      exact le_of_mul_le_mul_left hcomb (mul_pos (by norm_num) hhi_prod_pos)
    by_contra hgt
    push Not at hgt
    have hp := mul_lt_mul' (le_of_lt hgt) hgt hR_nn (lt_of_le_of_lt hR_nn hgt)
    linarith [show ((n : ℝ) - 2) * ((n : ℝ) - 2) = ((n : ℝ) - 2) ^ 2 by ring,
      show R * R = R ^ 2 by ring, hsq_le, hp]

theorem bandValid_ray (nLo n : ℕ) (h4 : 4 ≤ nLo) (hlo : nLo ≤ n) :
    BandValid (makeRayBand nLo) n := by
  have hn4 : 4 ≤ n := le_trans h4 hlo
  have hlo_r : (4 : ℝ) ≤ (nLo : ℝ) := by exact_mod_cast h4
  have hn_lo_r : (nLo : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlo
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hlo_r, hn_lo_r]
  have hlo_pos : (0 : ℝ) < (nLo : ℝ) := by linarith only [hlo_r]
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith only [hlo_r, hn_lo_r]
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith only [hlo_r, hn_lo_r]
  have hlo2_pos : (0 : ℝ) < (nLo : ℝ) - 2 := by linarith only [hlo_r]
  have hn3_pos : (0 : ℝ) < (n : ℝ) - 3 := by linarith only [hlo_r, hn_lo_r]
  have hn_p2 : (0 : ℝ) < (n : ℝ) + 2 := by linarith only [hn_pos]
  have hlo_p2 : (0 : ℝ) < (nLo : ℝ) + 2 := by linarith only [hlo_pos]
  unfold BandValid makeRayBand toReal
  push_cast
  refine ⟨hn4, by norm_num, ?_, ?_, by norm_num, ?_, ?_, ?_, by norm_num, ?_, by norm_num, ?_, ?_, ?_, by norm_num, ?_⟩
  · simp
  · exact one_div_le_one_div_of_le hlo_pos hn_lo_r
  · simpa using div_nonneg zero_le_one (le_of_lt hn2_pos)
  · exact one_div_le_one_div_of_le hlo2_pos (by linarith only [hn_lo_r])
  · rw [div_le_iff₀ hlo2_pos]; linarith only [hlo_r]
  · simpa [one_div] using (one_le_div hn3_pos).mpr (by linarith only [hlo_r, hn_lo_r])
  · exact div_pos hlo_pos hlo_p2
  · rw [div_le_div_iff₀ hlo_p2 hn_p2]; nlinarith only [hlo_r, hn_lo_r]
  · rw [div_le_iff₀ hn_p2]; linarith only [hn_pos]
  · have hnn1_pos : 0 < (n : ℝ) * ((n : ℝ) - 1) := mul_pos hn_pos hn1_pos
    have hrt_pos : 0 < Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) := Real.sqrt_pos.mpr hnn1_pos
    rw [div_one, div_le_one hrt_pos]
    have hsq : ((n : ℝ) - 2) ^ 2 ≤ (Real.sqrt ((n : ℝ) * ((n : ℝ) - 1))) ^ 2 := by
      rw [Real.sq_sqrt (le_of_lt hnn1_pos)]
      nlinarith only [hlo_r, hn_lo_r]
    by_contra hgt
    push Not at hgt
    have hrt_nn := le_of_lt hrt_pos
    have hp := mul_lt_mul' (le_of_lt hgt) hgt hrt_nn (lt_of_le_of_lt hrt_nn hgt)
    linarith [show ((n : ℝ) - 2) * ((n : ℝ) - 2) = ((n : ℝ) - 2) ^ 2 by ring,
      show Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) * Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) =
        (Real.sqrt ((n : ℝ) * ((n : ℝ) - 1))) ^ 2 by ring, hsq, hp]

theorem gt_21_div_13_of_t_gt {n : ℕ} {S : ℝ} (hS : 0 < S)
    (ht : (⟨8, 21⟩ : Frac).toReal < (S - (n : ℝ)) / S) :
    (21 / 13 : ℝ) * (n : ℝ) < S := by
  have hr : (8 / 21 : ℝ) < (S - (n : ℝ)) / S := by
    simpa [Frac.toReal] using ht
  rw [lt_div_iff₀ hS] at hr
  linarith

theorem gt_5_div_3_of_t_gt {n : ℕ} {S : ℝ} (hS : 0 < S)
    (ht : (⟨2, 5⟩ : Frac).toReal < (S - (n : ℝ)) / S) :
    (5 / 3 : ℝ) * (n : ℝ) < S := by
  have hr : (2 / 5 : ℝ) < (S - (n : ℝ)) / S := by
    simpa [Frac.toReal] using ht
  rw [lt_div_iff₀ hS] at hr
  linarith

theorem gt_13_div_8_of_t_gt {n : ℕ} {S : ℝ} (hS : 0 < S)
    (ht : (⟨5, 13⟩ : Frac).toReal < (S - (n : ℝ)) / S) :
    (13 / 8 : ℝ) * (n : ℝ) < S := by
  have hr : (5 / 13 : ℝ) < (S - (n : ℝ)) / S := by
    simpa [Frac.toReal] using ht
  rw [lt_div_iff₀ hS] at hr
  linarith

theorem gt_17_div_10_of_t_gt {n : ℕ} {S : ℝ} (hS : 0 < S)
    (ht : (⟨7, 17⟩ : Frac).toReal < (S - (n : ℝ)) / S) :
    (17 / 10 : ℝ) * (n : ℝ) < S := by
  have hr : (7 / 17 : ℝ) < (S - (n : ℝ)) / S := by
    simpa [Frac.toReal] using ht
  rw [lt_div_iff₀ hS] at hr
  linarith

theorem gt_12_div_7_of_t_gt {n : ℕ} {S : ℝ} (hS : 0 < S)
    (ht : (⟨5, 12⟩ : Frac).toReal < (S - (n : ℝ)) / S) :
    (12 / 7 : ℝ) * (n : ℝ) < S := by
  have hr : (5 / 12 : ℝ) < (S - (n : ℝ)) / S := by
    simpa [Frac.toReal] using ht
  rw [lt_div_iff₀ hS] at hr
  linarith

theorem gt_7_div_4_of_t_gt {n : ℕ} {S : ℝ} (hS : 0 < S)
    (ht : (⟨3, 7⟩ : Frac).toReal < (S - (n : ℝ)) / S) :
    (7 / 4 : ℝ) * (n : ℝ) < S := by
  have hr : (3 / 7 : ℝ) < (S - (n : ℝ)) / S := by
    simpa [Frac.toReal] using ht
  rw [lt_div_iff₀ hS] at hr
  linarith


/-! ## Segment-Level Strip-Chain Verification Helpers -/

/-- Checks a contiguous sub-list of `SStripCert`s running from `curS` to `endS`. -/
def checkSStripSegment (bp : BandSpec) (tStar mu0 mu1 : Frac) (prevCaps : List PrevCap)
    (gTarget : Option Frac) (curS endS : Frac) : List SStripCert → Bool
  | [] => (curS.num == endS.num) && (curS.den == endS.den)
  | st :: rest =>
      Frac.feq st.sa curS && checkSStrip bp tStar mu0 mu1 prevCaps gTarget st &&
        checkSStripSegment bp tStar mu0 mu1 prevCaps gTarget st.sb endS rest

theorem checkSStripSegment_append {bp : BandSpec} {tStar mu0 mu1 : Frac}
    {prevCaps : List PrevCap} {gTarget : Option Frac} {s0 s1 s2 : Frac}
    {xs ys : List SStripCert}
    (h1 : checkSStripSegment bp tStar mu0 mu1 prevCaps gTarget s0 s1 xs = true)
    (h2 : checkSStripSegment bp tStar mu0 mu1 prevCaps gTarget s1 s2 ys = true) :
    checkSStripSegment bp tStar mu0 mu1 prevCaps gTarget s0 s2 (xs ++ ys) = true := by
  induction xs generalizing s0 with
  | nil =>
    simp only [checkSStripSegment, Bool.and_eq_true, beq_iff_eq] at h1
    cases s0; cases s1; dsimp only at h1
    rcases h1 with ⟨rfl, rfl⟩
    simpa using h2
  | cons st rest ih =>
    simp only [checkSStripSegment, List.cons_append, Bool.and_eq_true] at h1 ⊢
    exact ⟨⟨h1.1.1, h1.1.2⟩, ih h1.2⟩

theorem checkSStripSegment_to_chain {bp : BandSpec} {tStar mu0 mu1 : Frac}
    {prevCaps : List PrevCap} {gTarget : Option Frac}
    {xs : List SStripCert}
    (h : checkSStripSegment bp tStar mu0 mu1 prevCaps gTarget ⟨0, 1⟩ ⟨1, 1⟩ xs = true) :
    checkSStripChain bp tStar mu0 mu1 prevCaps gTarget Frac.f0 xs = true := by
  have haux : ∀ (ys : List SStripCert) (curS : Frac), ys ≠ [] →
      checkSStripSegment bp tStar mu0 mu1 prevCaps gTarget curS ⟨1, 1⟩ ys = true →
      checkSStripChain bp tStar mu0 mu1 prevCaps gTarget curS ys = true := by
    intro ys
    induction ys with
    | nil => intro _ hne; exact absurd rfl hne
    | cons st rest ih =>
      intro curS _ hseg
      cases rest with
      | nil =>
        simp only [checkSStripSegment, checkSStripChain, Bool.and_eq_true, beq_iff_eq] at hseg ⊢
        rcases hseg with ⟨⟨hsa, hst⟩, hsb_n, hsb_d⟩
        have hsb : st.sb = Frac.f1 := by cases st_sb : st.sb; simp_all [Frac.f1]
        rw [hsb]
        exact ⟨⟨hsa, by decide⟩, hst⟩
      | cons st2 rest2 =>
        change (Frac.feq st.sa curS && checkSStrip bp tStar mu0 mu1 prevCaps gTarget st &&
          checkSStripSegment bp tStar mu0 mu1 prevCaps gTarget st.sb ⟨1, 1⟩ (st2 :: rest2)) = true at hseg
        change (Frac.feq st.sa curS && checkSStrip bp tStar mu0 mu1 prevCaps gTarget st &&
          checkSStripChain bp tStar mu0 mu1 prevCaps gTarget st.sb (st2 :: rest2)) = true
        simp only [Bool.and_eq_true] at hseg ⊢
        exact ⟨⟨hseg.1.1, hseg.1.2⟩, ih st.sb (List.cons_ne_nil _ _) hseg.2⟩
  refine haux xs ⟨0, 1⟩ ?_ h
  intro hnil; subst hnil
  simp [checkSStripSegment] at h

end TruthMines.ChernMinimalHypersurfaceSecondGap
