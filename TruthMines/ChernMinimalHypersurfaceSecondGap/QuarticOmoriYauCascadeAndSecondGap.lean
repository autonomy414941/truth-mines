import TruthMines.ChernMinimalHypersurfaceSecondGap.CovariantDerivativeAndSymmetrizedHessianBounds

/-!
# Quartic Omori–Yau Sublevel Cascade and Improved Second Pinching Bounds (`S > (25 / 16) n`)

Completes the pure-kernel formalization of our improved second pinching theorems for complete and
compact minimal hypersurfaces `X : Mⁿ → 𝕊ⁿ⁺¹(1)` with constant scalar curvature (`S = |h|²`
constant):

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
   `S = 2 n = 6`).
3. **Pure-Kernel Rational Omori–Yau Cascade Checker and Soundness (`checkCascade_sound`)**:
   implements an exact integer-pair fraction (`Frac`) checker for multi-step quartic-potential
   sublevel propagation and verifies its soundness over `ℝ` against
   `sharpened_general_mu_projection_bound` and `master_quartic_bochner_simons_bound` with zero
   `native_decide` and zero `sorry`.
4. **Main Second Pinching Theorems**:
   - `second_gap_gt_25_div_16` & `compact_second_gap_gt_25_div_16`: for all `n ≥ 4`, any complete
     (in particular, closed) minimal hypersurface in `𝕊ⁿ⁺¹(1)` with constant scalar curvature and
     `S > n` satisfies `S > (25 / 16) n = 1.5625 n` (strictly surpassing the `S > (3 / 2) n`
     bound of Cheng–Li–Wei–Yin, `arXiv:2610.05276v2`, October 2026).
   - `second_gap_gt_8_div_5_of_le_8` & `compact_second_gap_gt_8_div_5_of_le_8`: for `4 ≤ n ≤ 8`,
     `S > n` implies `S > (8 / 5) n = 1.6000 n`.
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
def f3_8 : Frac := ⟨3, 8⟩
def f3_2 : Frac := ⟨3, 2⟩
def fm3_2 : Frac := ⟨-3, 2⟩
def f8_3 : Frac := ⟨8, 3⟩
def f4_3 : Frac := ⟨4, 3⟩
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
@[simp] theorem toReal_f3_8 : f3_8.toReal = 3 / 8 := by unfold f3_8 toReal; norm_num
@[simp] theorem toReal_f3_2 : f3_2.toReal = 3 / 2 := by unfold f3_2 toReal; norm_num
@[simp] theorem toReal_fm3_2 : fm3_2.toReal = -(3 / 2) := by unfold fm3_2 toReal; norm_num
@[simp] theorem toReal_f8_3 : f8_3.toReal = 8 / 3 := by unfold f8_3 toReal; norm_num
@[simp] theorem toReal_f4_3 : f4_3.toReal = 4 / 3 := by unfold f4_3 toReal; norm_num
@[simp] theorem toReal_f1_3 : f1_3.toReal = 1 / 3 := by unfold f1_3 toReal; norm_num

end Frac

/-! ## Certificate Data Structures and Pure-Kernel Cascade Checker -/

/-- Rational dimension-band parameters enclosing `1 / n`, `(n - 4) / (n - 2)`, `1 / (n - 2)`, and
`ρ = n / (n + 2)` across a dimension interval `[nLo, nHi]` or ray `[nLo, ∞)`. -/
structure BandSpec where
  sigA : Frac
  sigB : Frac
  betaHi : Frac
  invN2Lo : Frac
  rhoLo : Frac
  rhoHi : Frac

/-- Verified sublevel upper bound `g_{μ0, μ1}(x, s) ≤ gCap` propagated from an earlier cascade step. -/
structure PrevCap where
  mu0 : Frac
  mu1 : Frac
  gCap : Frac

/-- Certificate box `[xa, xb]` on an `s`-strip `[sa, sb]` carrying rational Bochner–Simons test
parameters `(u, vhat, khat, z0)` and rational upper bounds `(wD, Rub, thetaUb)`. -/
structure XBoxCert where
  xa : Frac
  xb : Frac
  u : Frac
  vhat : Frac
  khat : Frac
  z0 : Frac
  wD : Frac
  Rub : Frac
  thetaUb : Frac

/-- Strip `[sa, sb] ⊆ [0, 1]` in `s = f₃² / S³` covered by a contiguous list of `XBoxCert`s. -/
structure SStripCert where
  sa : Frac
  sb : Frac
  xBoxes : List XBoxCert

/-- One stage of the Inductive Multi-Function Omori–Yau Sublevel Cascade. -/
structure StepCert where
  mu0 : Frac
  mu1 : Frac
  gTarget : Option Frac
  strips : List SStripCert

open Frac

def checkBandSpec (bp : BandSpec) : Bool :=
  bp.sigA.posDen && bp.sigB.posDen && bp.betaHi.posDen &&
    bp.invN2Lo.posDen && bp.rhoLo.posDen && bp.rhoHi.posDen

def checkXBoxDomains (bp : BandSpec) (box : XBoxCert) : Bool :=
  box.xa.posDen && box.xb.posDen && box.u.posDen && box.vhat.posDen &&
    box.khat.posDen && box.z0.posDen && box.wD.posDen &&
    box.Rub.posDen && box.thetaUb.posDen &&
    fle f0 box.xa && fle box.xa box.xb &&
    fle f0 box.u && fle box.u f1 &&
    fle f0 box.khat && fle box.khat f1 &&
    fle f0 box.z0 && fle box.z0 fhalf &&
    flt f0 box.vhat &&
    fle (fmul box.vhat (fadd f1 (fmul f3 bp.rhoHi))) (fadd f3 (fmul f2 box.u))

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

def checkXBoxResidual (sa sb : Frac) (bp : BandSpec) (tStar mu0 mu1 : Frac) (box : XBoxCert) :
    Bool :=
  let gamma := fadd f4 (fmul f8_3 box.u)
  let M_AB := fadd f5 (fmul f4_3 box.u)
  let muLo := fadd mu0 (fmul mu1 sb)
  let muHi := fadd mu0 (fmul mu1 sa)
  let nuHi := fadd mu0 (fmul f3 (fmul mu1 sa))
  let rawWD := fsub (fmul f3 (fmul nuHi gamma))
    (fmul f4 (fmul M_AB (fsub (fmul f2 box.khat) (fmul box.khat box.khat))))
  fle f1 muLo && fle muHi f2 && fle mu1 f0 &&
    fle f0 box.wD && fle rawWD box.wD && fle f0 box.Rub &&
    checkRhoEndpoint bp.rhoLo tStar box.u box.vhat box.khat box.z0 box.wD box.Rub &&
    checkRhoEndpoint bp.rhoHi tStar box.u box.vhat box.khat box.z0 box.wD box.Rub

def checkXBoxProj (sa sb : Frac) (bp : BandSpec) (mu0 mu1 : Frac) (box : XBoxCert) : Bool :=
  let muLo := fadd mu0 (fmul mu1 sb)
  let jacBase := fsub (fsub f1 (fmul f2 bp.sigA)) (fmul (fadd f1 bp.invN2Lo) sa)
  let dMu := fadd (fsub muLo f1) bp.invN2Lo
  let BLo := fmul (fmul dMu dMu) sa
  let YMax := fsub jacBase (fmul f2 box.xa)
  let denomTh := fsub (fmul f2 BLo) (fmul YMax bp.betaHi)
  fle (fmul f2 box.xa) jacBase && fle f0 dMu &&
    (feq box.thetaUb f1 ||
      (flt f0 denomTh && fle YMax (fmul box.thetaUb denomTh) && fle f0 box.thetaUb))

def csEndpointFrac (bp : BandSpec) (tStar u muE : Frac) : Frac :=
  let gamma := fadd f4 (fmul f8_3 u)
  let denCs := fadd (fadd f15 (fmul f4 u)) tStar
  let num := fadd (fsub (fmul muE gamma) (fmul f2 u)) (fmul tStar bp.sigB)
  fadd (fsub (fmul gamma (fsub f1 muE)) (fmul tStar (fmul bp.sigA bp.sigA)))
    (fdiv (fmul num num) denCs)

def checkXBoxMaster (sa sb : Frac) (bp : BandSpec) (tStar mu0 mu1 : Frac) (box : XBoxCert) :
    Bool :=
  let gamma := fadd f4 (fmul f8_3 box.u)
  let muLo := fadd mu0 (fmul mu1 sb)
  let muHi := fadd mu0 (fmul mu1 sa)
  let linSig := fsub f1 (fmul f4_3 box.u)
  let linSigHi := if fle f0 linSig then fmul linSig bp.sigB else fmul linSig bp.sigA
  let c0Hi := fadd (fsub
    (fmul (fadd (fadd f2 (fmul f3_8 bp.sigB)) (fmul f3_2 (fmul bp.sigB bp.sigB))) tStar) f1)
    linSigHi
  let cxHi := fsub
    (fadd (fadd (fdiv (fsub (fadd fm3_2 (fmul f2 (fmul box.u box.u))) (fmul f2 box.u)) tStar) f4)
      (fmul f8_3 box.u))
    (fmul f4 (fmul box.u bp.sigA))
  let csHi := fmax (csEndpointFrac bp tStar box.u muLo) (csEndpointFrac bp tStar box.u muHi)
  let sCsHi := if fle f0 csHi then fmul sb csHi else fmul sa csHi
  let slopeX := fadd cxHi (fmul box.Rub box.thetaUb)
  let xTermHi := fmax (fmul slopeX box.xa) (fmul slopeX box.xb)
  fle f0 (fadd (fsub (fmul muLo gamma) (fmul f2 box.u)) (fmul tStar bp.sigA)) &&
    flt (fadd (fadd c0Hi sCsHi) xTermHi) f0

def checkXBox (sa sb : Frac) (bp : BandSpec) (tStar mu0 mu1 : Frac) (box : XBoxCert) : Bool :=
  checkXBoxDomains bp box &&
    checkXBoxResidual sa sb bp tStar mu0 mu1 box &&
    checkXBoxProj sa sb bp mu0 mu1 box &&
    checkXBoxMaster sa sb bp tStar mu0 mu1 box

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

def checkXBoxChain (sa sb : Frac) (bp : BandSpec) (tStar mu0 mu1 : Frac)
    (curX xHi : Frac) : List XBoxCert → Bool
  | [] => false
  | [b] =>
      fle b.xa curX && fle xHi b.xb && checkXBox sa sb bp tStar mu0 mu1 b
  | b :: rest =>
      fle b.xa curX && checkXBox sa sb bp tStar mu0 mu1 b &&
        checkXBoxChain sa sb bp tStar mu0 mu1 b.xb xHi rest

def checkSStrip (bp : BandSpec) (tStar mu0 mu1 : Frac) (prevCaps : List PrevCap)
    (gTarget : Option Frac) (st : SStripCert) : Bool :=
  st.sa.posDen && st.sb.posDen &&
    fle f0 st.sa && fle st.sa st.sb && fle st.sb f1 &&
    let (xLo, xHi) := xStripBounds st.sa st.sb bp prevCaps mu0 mu1 gTarget
    match st.xBoxes with
    | [] => flt xHi xLo
    | _ => checkXBoxChain st.sa st.sb bp tStar mu0 mu1 xLo xHi st.xBoxes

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

/-! ## Real-Analytic Soundness of the Pure-Kernel Cascade Checker -/

/-- Semantic validity of `bp : BandSpec` at dimension `n : ℕ`. -/
def BandValid (bp : BandSpec) (n : ℕ) : Prop :=
  4 ≤ n ∧
    0 ≤ bp.sigA.toReal ∧ bp.sigA.toReal ≤ 1 / (n : ℝ) ∧ 1 / (n : ℝ) ≤ bp.sigB.toReal ∧
    ((n : ℝ) - 4) / ((n : ℝ) - 2) ≤ bp.betaHi.toReal ∧ 0 ≤ bp.betaHi.toReal ∧
    0 ≤ bp.invN2Lo.toReal ∧ bp.invN2Lo.toReal ≤ 1 / ((n : ℝ) - 2) ∧
    0 < bp.rhoLo.toReal ∧ bp.rhoLo.toReal ≤ (n : ℝ) / ((n : ℝ) + 2) ∧
    (n : ℝ) / ((n : ℝ) + 2) ≤ bp.rhoHi.toReal ∧ bp.rhoHi.toReal ≤ 1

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
    linarith
  · push Not at hc
    have hm : c1 * x ≤ c1 * a := mul_le_mul_of_nonpos_left hax (le_of_lt hc)
    linarith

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
    have hθ1 : θ ≤ 1 := (div_le_one hba_pos).mpr (by linarith)
    have hs_eq : s = (1 - θ) * a + θ * b := by
      dsimp only [θ]; field_simp [ne_of_gt hba_pos]; ring
    have hid :
        (c0 + c1 * s + c2 * s ^ 2) -
          ((1 - θ) * (c0 + c1 * a + c2 * a ^ 2) + θ * (c0 + c1 * b + c2 * b ^ 2)) =
          (-c2) * (θ * (1 - θ) * (b - a) ^ 2) := by
      rw [hs_eq]; ring
    have hdiff_nn : 0 ≤ (-c2) * (θ * (1 - θ) * (b - a) ^ 2) :=
      mul_nonneg (by linarith)
        (mul_nonneg (mul_nonneg hθ0 (by linarith)) (sq_nonneg _))
    set m : ℝ := min (c0 + c1 * a + c2 * a ^ 2) (c0 + c1 * b + c2 * b ^ 2)
    have hm1 : (1 - θ) * m ≤ (1 - θ) * (c0 + c1 * a + c2 * a ^ 2) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)
    have hm2 : θ * m ≤ θ * (c0 + c1 * b + c2 * b ^ 2) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hθ0
    linarith

private theorem cs_bound_on_strip {sa sb s mu0 mu1 γ u sigA sigB σ tStar : ℝ}
    (hsa0 : 0 ≤ sa) (has : sa ≤ s) (hsb : s ≤ sb)
    (hmu1 : mu1 ≤ 0)
    (hsigA0 : 0 ≤ sigA) (hsigA : sigA ≤ σ) (hsigB : σ ≤ sigB)
    (htStar_pos : 0 < tStar) (hu0 : 0 ≤ u) (hγ_nn : 0 ≤ γ)
    (hnum_nn : 0 ≤ (mu0 + mu1 * sb) * γ - 2 * u + tStar * sigA) :
    let mu := mu0 + mu1 * s
    let muLo := mu0 + mu1 * sb
    let muHi := mu0 + mu1 * sa
    let den := 15 + 4 * u + tStar
    let csAt (m : ℝ) :=
      γ * (1 - m) - tStar * sigA ^ 2 + (m * γ - 2 * u + tStar * sigB) ^ 2 / den
    γ * (1 - mu) - tStar * σ ^ 2 + (mu * γ - 2 * u + tStar * σ) ^ 2 / den ≤
      max (csAt muLo) (csAt muHi) := by
  intro mu muLo muHi den csAt
  have hden_pos : 0 < den := by dsimp only [den]; linarith
  have hmu_lo : muLo ≤ mu := by
    dsimp only [muLo, mu]
    have hm : mu1 * sb ≤ mu1 * s := mul_le_mul_of_nonpos_left hsb hmu1
    linarith
  have hσ_sq : sigA ^ 2 ≤ σ ^ 2 := by
    have h1 : sigA * sigA ≤ sigA * σ := mul_le_mul_of_nonneg_left hsigA hsigA0
    have h2 : sigA * σ ≤ σ * σ := mul_le_mul_of_nonneg_right hsigA (le_trans hsigA0 hsigA)
    nlinarith
  have hbase_nn : 0 ≤ mu * γ - 2 * u + tStar * σ := by
    have h1 : muLo * γ ≤ mu * γ := mul_le_mul_of_nonneg_right hmu_lo hγ_nn
    have h2 : tStar * sigA ≤ tStar * σ := mul_le_mul_of_nonneg_left hsigA (le_of_lt htStar_pos)
    linarith
  have hnum_le : mu * γ - 2 * u + tStar * σ ≤ mu * γ - 2 * u + tStar * sigB := by
    have h2 : tStar * σ ≤ tStar * sigB := mul_le_mul_of_nonneg_left hsigB (le_of_lt htStar_pos)
    linarith
  have hnum_sq :
      (mu * γ - 2 * u + tStar * σ) ^ 2 ≤ (mu * γ - 2 * u + tStar * sigB) ^ 2 := by
    have hsum_nn : 0 ≤ (mu * γ - 2 * u + tStar * σ) + (mu * γ - 2 * u + tStar * sigB) := by
      linarith
    nlinarith
  have hstep_σ :
      γ * (1 - mu) - tStar * σ ^ 2 + (mu * γ - 2 * u + tStar * σ) ^ 2 / den ≤ csAt mu := by
    dsimp only [csAt]
    have hd : (mu * γ - 2 * u + tStar * σ) ^ 2 / den ≤
        (mu * γ - 2 * u + tStar * sigB) ^ 2 / den :=
      div_le_div_of_nonneg_right hnum_sq (le_of_lt hden_pos)
    have ht : tStar * sigA ^ 2 ≤ tStar * σ ^ 2 :=
      mul_le_mul_of_nonneg_left hσ_sq (le_of_lt htStar_pos)
    linarith
  by_cases hab : sa = sb
  · have hss : s = sa := le_antisymm (hab ▸ hsb) has
    have hm_eq : mu = muHi := by dsimp only [mu, muHi]; rw [hss]
    exact le_trans hstep_σ (by rw [hm_eq]; exact le_max_right _ _)
  · have hlt : sa < sb := lt_of_le_of_ne (le_trans has hsb) hab
    have hba_pos : 0 < sb - sa := sub_pos.mpr hlt
    set θ : ℝ := (s - sa) / (sb - sa)
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr has) (le_of_lt hba_pos)
    have hθ1 : θ ≤ 1 := (div_le_one hba_pos).mpr (by linarith)
    have hs_eq : s = (1 - θ) * sa + θ * sb := by
      dsimp only [θ]; field_simp [ne_of_gt hba_pos]; ring
    have hmu_conv : mu = (1 - θ) * muHi + θ * muLo := by
      dsimp only [mu, muHi, muLo]; rw [hs_eq]; ring
    have hconv_id :
        ((1 - θ) * csAt muHi + θ * csAt muLo) - csAt mu =
          (θ * (1 - θ) * ((muHi - muLo) * γ) ^ 2) / den := by
      dsimp only [csAt]
      rw [hmu_conv]
      field_simp [ne_of_gt hden_pos]
      ring
    have hconv_nn : 0 ≤ (θ * (1 - θ) * ((muHi - muLo) * γ) ^ 2) / den :=
      div_nonneg (mul_nonneg (mul_nonneg hθ0 (by linarith)) (sq_nonneg _)) (le_of_lt hden_pos)
    set M : ℝ := max (csAt muLo) (csAt muHi)
    have hm1 : (1 - θ) * csAt muHi ≤ (1 - θ) * M :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)
    have hm2 : θ * csAt muLo ≤ θ * M :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) hθ0
    have _ := hsa0; have _ := hu0
    linarith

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

/-- Soundness of `checkXBoxProj`: proves `J.phiStarMuSq μ ≤ box.thetaUb.toReal * (J.fDev / S²)` and
`0 ≤ box.thetaUb.toReal` using `sharpened_general_mu_projection_bound` and `phiStarMuSq_le`. -/
private theorem checkXBoxProj_sound {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    {sa sb : Frac} {bp : BandSpec} {mu0 mu1 : Frac} {box : XBoxCert}
    (hBand : BandValid bp n) (hnS : (n : ℝ) < S)
    (hsa_d : 0 < sa.den) (hsb_d : 0 < sb.den)
    (hbp_chk : checkBandSpec bp = true)
    (hmu0_d : 0 < mu0.den) (hmu1_d : 0 < mu1.den) (hmu1_le : mu1.toReal ≤ 0)
    (hxa_d : 0 < box.xa.den) (hth_d : 0 < box.thetaUb.den)
    (hsa0 : 0 ≤ sa.toReal) (has : sa.toReal ≤ J.f3 ^ 2 / S ^ 3)
    (hsb : J.f3 ^ 2 / S ^ 3 ≤ sb.toReal)
    (hxa0 : 0 ≤ box.xa.toReal) (hax : box.xa.toReal ≤ J.fDev / S ^ 2)
    (hchk : checkXBoxProj sa sb bp mu0 mu1 box = true) :
    0 ≤ box.thetaUb.toReal ∧
      J.phiStarMuSq (muEff mu0.toReal mu1.toReal (J.f3 ^ 2 / S ^ 3)) ≤
        box.thetaUb.toReal * (J.fDev / S ^ 2) := by
  unfold checkBandSpec at hbp_chk
  simp only [Bool.and_eq_true, posDen_iff, and_assoc] at hbp_chk
  rcases hbp_chk with ⟨hsigA_d, hsigB_d, hbeta_d, hinv_d, hrhoL_d, hrhoH_d⟩
  have _ := hsigB_d; have _ := hrhoL_d; have _ := hrhoH_d
  rcases hBand with ⟨hn4, hsigA0, hsigA_le, _, hbeta_le, hbeta0, hinv0, hinv_le, _⟩
  have hn_pos : 0 < n := by omega
  have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hS : 0 < S := lt_trans (by linarith) hnS
  have hS0 : S ≠ 0 := ne_of_gt hS
  have hS3 : 0 < S ^ 3 := pow_pos hS 3
  unfold checkXBoxProj at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, and_assoc] at hchk
  rcases hchk with ⟨hjac_ge, hdMu_nn, hth_cases⟩
  have hf0_d : (0 : ℤ) < f0.den := by decide
  have hf1_d : (0 : ℤ) < f1.den := by decide
  have hf2_d : (0 : ℤ) < f2.den := by decide
  set μ := muEff mu0.toReal mu1.toReal (J.f3 ^ 2 / S ^ 3)
  rcases hth_cases with hth_one | hth_rat
  · have hth_eq : box.thetaUb.toReal = 1 := by
      rw [feq_imp hth_d hf1_d hth_one, toReal_f1]
    rw [hth_eq, one_mul]
    exact ⟨zero_le_one, J.phiStarMuSq_le μ⟩
  · rcases hth_rat with ⟨hden_pos_b, hY_le_b, hth_nn_b⟩
    set muLof := fadd mu0 (fmul mu1 sb)
    have hmuLo_d : 0 < muLof.den := fadd_den_pos hmu0_d (fmul_den_pos hmu1_d hsb_d)
    set jacBasef := fsub (fsub f1 (fmul f2 bp.sigA)) (fmul (fadd f1 bp.invN2Lo) sa)
    have hjac_d : 0 < jacBasef.den :=
      fsub_den_pos (fsub_den_pos hf1_d (fmul_den_pos hf2_d hsigA_d))
        (fmul_den_pos (fadd_den_pos hf1_d hinv_d) hsa_d)
    set dMuf := fadd (fsub muLof f1) bp.invN2Lo
    have hdMu_d : 0 < dMuf.den := fadd_den_pos (fsub_den_pos hmuLo_d hf1_d) hinv_d
    set BLof := fmul (fmul dMuf dMuf) sa
    have hBLo_d : 0 < BLof.den := fmul_den_pos (fmul_den_pos hdMu_d hdMu_d) hsa_d
    set YMaxf := fsub jacBasef (fmul f2 box.xa)
    have hYMax_d : 0 < YMaxf.den := fsub_den_pos hjac_d (fmul_den_pos hf2_d hxa_d)
    set denomThf := fsub (fmul f2 BLof) (fmul YMaxf bp.betaHi)
    have hdenTh_d : 0 < denomThf.den :=
      fsub_den_pos (fmul_den_pos hf2_d hBLo_d) (fmul_den_pos hYMax_d hbeta_d)
    have hth_nn : 0 ≤ box.thetaUb.toReal := by
      simpa using (fle_iff hf0_d hth_d).mp hth_nn_b
    refine ⟨hth_nn, ?_⟩
    have hdenTh_pos : 0 < denomThf.toReal := by
      simpa using (flt_iff hf0_d hdenTh_d).mp hden_pos_b
    have hY_le_prod : YMaxf.toReal ≤ box.thetaUb.toReal * denomThf.toReal := by
      rw [← toReal_fmul]
      exact (fle_iff hYMax_d (fmul_den_pos hth_d hdenTh_d)).mp hY_le_b
    have hdMu_r : 0 ≤ dMuf.toReal := by
      simpa using (fle_iff hf0_d hdMu_d).mp hdMu_nn
    have hmuLo_eq : muLof.toReal = mu0.toReal + mu1.toReal * sb.toReal := by
      dsimp only [muLof]
      rw [toReal_fadd hmu0_d (fmul_den_pos hmu1_d hsb_d), toReal_fmul]
    have hdMu_eq : dMuf.toReal = muLof.toReal - 1 + bp.invN2Lo.toReal := by
      dsimp only [dMuf]
      rw [toReal_fadd (fsub_den_pos hmuLo_d hf1_d) hinv_d, toReal_fsub hmuLo_d hf1_d, toReal_f1]
    have hjac_eq :
        jacBasef.toReal = (1 - 2 * bp.sigA.toReal) - (1 + bp.invN2Lo.toReal) * sa.toReal := by
      dsimp only [jacBasef]
      rw [toReal_fsub (fsub_den_pos hf1_d (fmul_den_pos hf2_d hsigA_d))
        (fmul_den_pos (fadd_den_pos hf1_d hinv_d) hsa_d)]
      rw [toReal_fsub hf1_d (fmul_den_pos hf2_d hsigA_d), toReal_fmul, toReal_fmul,
        toReal_fadd hf1_d hinv_d, toReal_f1, toReal_f2]
    have hYMax_eq : YMaxf.toReal = jacBasef.toReal - 2 * box.xa.toReal := by
      dsimp only [YMaxf]
      rw [toReal_fsub hjac_d (fmul_den_pos hf2_d hxa_d), toReal_fmul, toReal_f2]
    have hBLo_eq : BLof.toReal = dMuf.toReal ^ 2 * sa.toReal := by
      dsimp only [BLof]
      simp only [toReal_fmul]; ring
    have hdenTh_eq : denomThf.toReal = 2 * BLof.toReal - YMaxf.toReal * bp.betaHi.toReal := by
      dsimp only [denomThf]
      rw [toReal_fsub (fmul_den_pos hf2_d hBLo_d) (fmul_den_pos hYMax_d hbeta_d),
        toReal_fmul f2 BLof, toReal_fmul YMaxf bp.betaHi, toReal_f2]
    clear_value muLof jacBasef dMuf BLof YMaxf denomThf
    have hproj := J.sharpened_general_mu_projection_bound hn4 hS μ
    dsimp only at hproj
    set αn : ℝ := ((n : ℝ) - 2) / ((n : ℝ) - 3)
    have hn3_pos : (0 : ℝ) < (n : ℝ) - 3 := by linarith only [hn4_r]
    have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith only [hn4_r]
    have hα_pos : 0 < αn := div_pos hn2_pos hn3_pos
    have h2sub_div : (2 - αn) / αn = ((n : ℝ) - 4) / ((n : ℝ) - 2) := by
      dsimp only [αn]; field_simp [ne_of_gt hn3_pos, ne_of_gt hn2_pos]; ring
    set x : ℝ := J.fDev / S ^ 2
    set s : ℝ := J.f3 ^ 2 / S ^ 3
    set φ : ℝ := J.phiStarMuSq μ
    have hx_nn : 0 ≤ x := le_trans hxa0 hax
    have hs_nn : 0 ≤ s := le_trans hsa0 has
    have hφ_nn : 0 ≤ φ := J.phiStarMuSq_nonneg μ
    have hjac_trace := J.jacobi_four_block_trace_bound hn4 hS
    set Y : ℝ := (1 - 2 / (n : ℝ)) - 2 * x - (1 + 1 / ((n : ℝ) - 2)) * s
    have hYS3 :
        (1 - 2 / (n : ℝ)) * S ^ 3 - 2 * S * J.fDev - (((n : ℝ) - 1) / ((n : ℝ) - 2)) * J.f3 ^ 2 =
          S ^ 3 * Y := by
      dsimp only [Y, x, s]
      field_simp [hS0, ne_of_gt hn2_pos]
      ring
    have hY_nn : 0 ≤ Y := by
      have h1 : 0 ≤ S ^ 3 * Y := by rw [← hYS3]; linarith only [hjac_trace]
      exact nonneg_of_mul_nonneg_right h1 hS3
    have hα_comb :
        αn * x + (2 - αn) * φ = αn * (x + (((n : ℝ) - 4) / ((n : ℝ) - 2)) * φ) := by
      rw [← h2sub_div]
      field_simp [ne_of_gt hα_pos]
    have hproj_norm :
        2 * (μ - 1 + 1 / ((n : ℝ) - 2)) ^ 2 * s * φ ≤
          Y * (x + (((n : ℝ) - 4) / ((n : ℝ) - 2)) * φ) := by
      have hscale_pos : 0 < αn * S ^ 3 := mul_pos hα_pos hS3
      have hmul_le :
          (αn * S ^ 3) * (2 * (μ - 1 + 1 / ((n : ℝ) - 2)) ^ 2 * s * φ) ≤
            (αn * S ^ 3) * (Y * (x + (((n : ℝ) - 4) / ((n : ℝ) - 2)) * φ)) := by
        have hl : (αn * S ^ 3) * (2 * (μ - 1 + 1 / ((n : ℝ) - 2)) ^ 2 * s * φ) =
            2 * αn * (μ - 1 + 1 / ((n : ℝ) - 2)) ^ 2 * J.f3 ^ 2 * φ := by
          dsimp only [s]; field_simp [hS0]
        have hr : (αn * S ^ 3) * (Y * (x + (((n : ℝ) - 4) / ((n : ℝ) - 2)) * φ)) =
            ((1 - 2 / (n : ℝ)) * S ^ 3 - 2 * S * J.fDev -
              (((n : ℝ) - 1) / ((n : ℝ) - 2)) * J.f3 ^ 2) * (αn * x + (2 - αn) * φ) := by
          rw [hYS3, hα_comb]; ring
        rw [hl, hr]
        exact hproj
      exact le_of_mul_le_mul_left hmul_le hscale_pos
    have hmu_ge : muLof.toReal ≤ μ := by
      rw [hmuLo_eq]
      dsimp only [μ, muEff, s]
      have hm : mu1.toReal * sb.toReal ≤ mu1.toReal * (J.f3 ^ 2 / S ^ 3) :=
        mul_le_mul_of_nonpos_left hsb hmu1_le
      linarith only [hm]
    clear_value x s φ μ αn
    have hY_le_YMax : Y ≤ YMaxf.toReal := by
      rw [hYMax_eq, hjac_eq]
      dsimp only [Y]
      have h1 : 2 * bp.sigA.toReal ≤ 2 / (n : ℝ) := by
        rw [show (2 : ℝ) / (n : ℝ) = 2 * (1 / (n : ℝ)) by ring]
        exact mul_le_mul_of_nonneg_left hsigA_le (by norm_num)
      have h2 : (1 + bp.invN2Lo.toReal) * sa.toReal ≤ (1 + 1 / ((n : ℝ) - 2)) * s :=
        mul_le_mul (by linarith only [hinv_le]) has hsa0 (by linarith only [hn2_pos, hinv_le, hinv0])
      linarith only [h1, h2, hax]
    clear_value Y
    have hdMu_le : dMuf.toReal ≤ μ - 1 + 1 / ((n : ℝ) - 2) := by
      rw [hdMu_eq]; linarith only [hmu_ge, hinv_le]
    have hBLo_le : BLof.toReal ≤ (μ - 1 + 1 / ((n : ℝ) - 2)) ^ 2 * s := by
      rw [hBLo_eq]
      have hsq : dMuf.toReal ^ 2 ≤ (μ - 1 + 1 / ((n : ℝ) - 2)) ^ 2 := by
        simpa only [sq] using mul_self_le_mul_self hdMu_r hdMu_le
      exact mul_le_mul hsq has hsa0 (sq_nonneg _)
    have hlhs_le : 2 * BLof.toReal * φ ≤ 2 * (μ - 1 + 1 / ((n : ℝ) - 2)) ^ 2 * s * φ := by
      have hm := mul_le_mul_of_nonneg_right hBLo_le hφ_nn
      linarith only [hm]
    have hrhs_le :
        Y * (x + (((n : ℝ) - 4) / ((n : ℝ) - 2)) * φ) ≤
          YMaxf.toReal * (x + bp.betaHi.toReal * φ) := by
      have hinner_nn : 0 ≤ x + (((n : ℝ) - 4) / ((n : ℝ) - 2)) * φ :=
        add_nonneg hx_nn (mul_nonneg (div_nonneg (by linarith only [hn4_r]) (le_of_lt hn2_pos)) hφ_nn)
      have hinner_le : x + (((n : ℝ) - 4) / ((n : ℝ) - 2)) * φ ≤ x + bp.betaHi.toReal * φ := by
        have hm := mul_le_mul_of_nonneg_right hbeta_le hφ_nn
        linarith only [hm]
      exact mul_le_mul hY_le_YMax hinner_le hinner_nn (le_trans hY_nn hY_le_YMax)
    have hden_φ : denomThf.toReal * φ ≤ YMaxf.toReal * x := by
      rw [hdenTh_eq]
      have hchain : 2 * BLof.toReal * φ ≤ YMaxf.toReal * (x + bp.betaHi.toReal * φ) :=
        le_trans hlhs_le (le_trans hproj_norm hrhs_le)
      have hexp : YMaxf.toReal * (x + bp.betaHi.toReal * φ) =
          YMaxf.toReal * x + YMaxf.toReal * bp.betaHi.toReal * φ := by ring
      have hsub : (2 * BLof.toReal - YMaxf.toReal * bp.betaHi.toReal) * φ =
          2 * BLof.toReal * φ - YMaxf.toReal * bp.betaHi.toReal * φ := by ring
      linarith only [hchain, hexp, hsub]
    have hprod_le : YMaxf.toReal * x ≤ (box.thetaUb.toReal * denomThf.toReal) * x :=
      mul_le_mul_of_nonneg_right hY_le_prod hx_nn
    have hmul_den : denomThf.toReal * φ ≤ denomThf.toReal * (box.thetaUb.toReal * x) := by
      have hcomm : (box.thetaUb.toReal * denomThf.toReal) * x =
          denomThf.toReal * (box.thetaUb.toReal * x) := by ring
      linarith only [hden_φ, hprod_le, hcomm]
    exact le_of_mul_le_mul_left hmul_den hdenTh_pos

/-- Soundness of `checkXBox`: if `checkXBox sa sb bp tStar mu0 mu1 box = true`, then no critical
limit 4-jet `J : CSCMinimalHypersurfaceJet n S` with `(S - n) / S ≤ tStar.toReal` can have
`(s, x) = (J.f3² / S³, J.fDev / S²) ∈ [sa, sb] × [box.xa, box.xb]`. -/
theorem checkXBox_sound {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    {sa sb : Frac} {bp : BandSpec} {tStar mu0 mu1 : Frac} {box : XBoxCert}
    (hBand : BandValid bp n) (hnS : (n : ℝ) < S)
    (htStar_le : (S - (n : ℝ)) / S ≤ tStar.toReal)
    (hbp_chk : checkBandSpec bp = true)
    (htStar_d : 0 < tStar.den) (htStar_num : 0 < tStar.num) (htStar_half : tStar.toReal ≤ 1 / 2)
    (hsa_d : 0 < sa.den) (hsb_d : 0 < sb.den)
    (hmu0_d : 0 < mu0.den) (hmu1_d : 0 < mu1.den)
    (hsa0 : 0 ≤ sa.toReal)
    (has : sa.toReal ≤ J.f3 ^ 2 / S ^ 3) (hsb : J.f3 ^ 2 / S ^ 3 ≤ sb.toReal)
    (hax : box.xa.toReal ≤ J.fDev / S ^ 2) (hxb : J.fDev / S ^ 2 ≤ box.xb.toReal)
    (hGrad : ∀ k : Fin n, quarticGrad S mu0.toReal mu1.toReal J k = 0)
    (hLap : quarticLaplacian S mu0.toReal mu1.toReal J ≤ 0)
    (hchk : checkXBox sa sb bp tStar mu0 mu1 box = true) :
    False := by
  unfold checkXBox at hchk
  simp only [Bool.and_eq_true, and_assoc] at hchk
  rcases hchk with ⟨hDom, hRes, hProj, hMas⟩
  have hbp_save := hbp_chk
  unfold checkBandSpec at hbp_chk
  simp only [Bool.and_eq_true, posDen_iff, and_assoc] at hbp_chk
  rcases hbp_chk with ⟨hsigA_d, hsigB_d, hbeta_d, hinv_d, hrhoL_d, hrhoH_d⟩
  have _ := hbeta_d; have _ := hinv_d
  unfold checkXBoxDomains at hDom
  simp only [Bool.and_eq_true, posDen_iff, and_assoc] at hDom
  rcases hDom with ⟨hxa_d, hxb_d, hu_d, hv_d, hk_d, hz0_d, hwD_d,
    hRub_d, hth_d, hxa0_b, hxab_b, hu0_b, hu1_b, hk0_b, hk1_b, hz0_lo_b, hz0_hi_b,
    hv_pos_b, hv_hi_b⟩
  have hf0_d : (0 : ℤ) < f0.den := by decide
  have hf1_d : (0 : ℤ) < f1.den := by decide
  have hf2_d : (0 : ℤ) < f2.den := by decide
  have hf3_d : (0 : ℤ) < f3.den := by decide
  have hf4_d : (0 : ℤ) < f4.den := by decide
  have hf5_d : (0 : ℤ) < f5.den := by decide
  have hf15_d : (0 : ℤ) < f15.den := by decide
  have hfh_d : (0 : ℤ) < fhalf.den := by decide
  have hf83_d : (0 : ℤ) < f8_3.den := by decide
  have hf43_d : (0 : ℤ) < f4_3.den := by decide
  have hf38_d : (0 : ℤ) < f3_8.den := by decide
  have hf32_d : (0 : ℤ) < f3_2.den := by decide
  have hfm32_d : (0 : ℤ) < fm3_2.den := by decide
  have _ := hxab_b
  have hxa0 : 0 ≤ box.xa.toReal := by simpa using (fle_iff hf0_d hxa_d).mp hxa0_b
  have hu0 : 0 ≤ box.u.toReal := by simpa using (fle_iff hf0_d hu_d).mp hu0_b
  have hu1 : box.u.toReal ≤ 1 := by simpa using (fle_iff hu_d hf1_d).mp hu1_b
  have hk0 : 0 ≤ box.khat.toReal := by simpa using (fle_iff hf0_d hk_d).mp hk0_b
  have hk1 : box.khat.toReal ≤ 1 := by simpa using (fle_iff hk_d hf1_d).mp hk1_b
  have hz0_lo : 0 ≤ box.z0.toReal := by simpa using (fle_iff hf0_d hz0_d).mp hz0_lo_b
  have hz0_hi : box.z0.toReal ≤ 1 / 2 := by simpa using (fle_iff hz0_d hfh_d).mp hz0_hi_b
  have hv_pos : 0 < box.vhat.toReal := by simpa using (flt_iff hf0_d hv_d).mp hv_pos_b
  have hv_rhoHi :
      box.vhat.toReal * (1 + 3 * bp.rhoHi.toReal) ≤ 3 + 2 * box.u.toReal := by
    have hr := (fle_iff
      (fmul_den_pos hv_d (fadd_den_pos hf1_d (fmul_den_pos hf3_d hrhoH_d)))
      (fadd_den_pos hf3_d (fmul_den_pos hf2_d hu_d))).mp hv_hi_b
    rw [toReal_fmul, toReal_fadd hf1_d (fmul_den_pos hf3_d hrhoH_d),
      toReal_fadd hf3_d (fmul_den_pos hf2_d hu_d),
      toReal_fmul, toReal_fmul, toReal_f1, toReal_f2, toReal_f3] at hr
    exact hr
  unfold checkXBoxResidual at hRes
  simp only [Bool.and_eq_true, and_assoc] at hRes
  rcases hRes with ⟨hmuLo_ge1_b, hmuHi_le2_b, hmu1_le0_b, hwD_nn_b, hrawWD_b,
    hRub_nn_b, hrhoLo_chk, hrhoHi_chk⟩
  have hmu1_le0 : mu1.toReal ≤ 0 := by simpa using (fle_iff hmu1_d hf0_d).mp hmu1_le0_b
  have hwD_nn : 0 ≤ box.wD.toReal := by simpa using (fle_iff hf0_d hwD_d).mp hwD_nn_b
  have hRub_nn : 0 ≤ box.Rub.toReal := by simpa using (fle_iff hf0_d hRub_d).mp hRub_nn_b
  rcases checkXBoxProj_sound J hBand hnS hsa_d hsb_d hbp_save hmu0_d hmu1_d hmu1_le0
    hxa_d hth_d hsa0 has hsb hxa0 hax hProj with ⟨hth_nn, hphi_ub⟩
  have hBand_save := hBand
  rcases hBand with ⟨hn4, hsigA0, hsigA_le, hsigB_ge, _, _, _, _, hrhoLo_pos, hrhoLo_le,
    hrhoHi_ge, _⟩
  have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hS : 0 < S := lt_trans (by linarith) hnS
  have hS0 : S ≠ 0 := ne_of_gt hS
  have htStar_pos : 0 < tStar.toReal :=
    div_pos (Int.cast_pos.mpr htStar_num) (Int.cast_pos.mpr htStar_d)
  have hv_hi :
      box.vhat.toReal ≤ (3 + 2 * box.u.toReal) * ((n : ℝ) + 2) / (4 * (n : ℝ) + 2) := by
    have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by linarith
    have h4n2_pos : (0 : ℝ) < 4 * (n : ℝ) + 2 := by linarith
    rw [le_div_iff₀ h4n2_pos]
    have h1 : box.vhat.toReal * (1 + 3 * ((n : ℝ) / ((n : ℝ) + 2))) ≤
        box.vhat.toReal * (1 + 3 * bp.rhoHi.toReal) :=
      mul_le_mul_of_nonneg_left (by linarith [hrhoHi_ge]) (le_of_lt hv_pos)
    have hid : (1 + 3 * ((n : ℝ) / ((n : ℝ) + 2))) * ((n : ℝ) + 2) = 4 * (n : ℝ) + 2 := by
      field_simp [ne_of_gt hn2_pos]; ring
    have hmul := mul_le_mul_of_nonneg_right (le_trans h1 hv_rhoHi) (le_of_lt hn2_pos)
    linarith [show box.vhat.toReal * (1 + 3 * ((n : ℝ) / ((n : ℝ) + 2))) * ((n : ℝ) + 2) =
      box.vhat.toReal * (4 * (n : ℝ) + 2) by rw [mul_assoc, hid]]
  set s : ℝ := J.f3 ^ 2 / S ^ 3
  set μ : ℝ := muEff mu0.toReal mu1.toReal s
  set ν : ℝ := nuEff mu0.toReal mu1.toReal s
  have hmuLo_ge1 : 1 ≤ mu0.toReal + mu1.toReal * sb.toReal := by
    have hr := (fle_iff hf1_d (fadd_den_pos hmu0_d (fmul_den_pos hmu1_d hsb_d))).mp hmuLo_ge1_b
    rw [toReal_f1, toReal_fadd hmu0_d (fmul_den_pos hmu1_d hsb_d), toReal_fmul] at hr
    exact hr
  have hmuHi_le2 : mu0.toReal + mu1.toReal * sa.toReal ≤ 2 := by
    have hr := (fle_iff (fadd_den_pos hmu0_d (fmul_den_pos hmu1_d hsa_d)) hf2_d).mp hmuHi_le2_b
    rw [toReal_fadd hmu0_d (fmul_den_pos hmu1_d hsa_d), toReal_fmul, toReal_f2] at hr
    exact hr
  have hμ1 : 1 ≤ μ := by
    dsimp only [μ, muEff]
    have hm : mu1.toReal * sb.toReal ≤ mu1.toReal * s :=
      mul_le_mul_of_nonpos_left hsb hmu1_le0
    linarith
  have hμ2 : μ ≤ 2 := by
    dsimp only [μ, muEff]
    have hm : mu1.toReal * s ≤ mu1.toReal * sa.toReal :=
      mul_le_mul_of_nonpos_left has hmu1_le0
    linarith
  have hwD_hi :
      3 * ν * (4 + (8 / 3) * box.u.toReal) -
          4 * (5 + (4 / 3) * box.u.toReal) * (2 * box.khat.toReal - box.khat.toReal ^ 2) ≤
        box.wD.toReal := by
    set gammaf := fadd f4 (fmul f8_3 box.u)
    have hgam_d : 0 < gammaf.den := fadd_den_pos hf4_d (fmul_den_pos hf83_d hu_d)
    set Mf := fadd f5 (fmul f4_3 box.u)
    have hMf_d : 0 < Mf.den := fadd_den_pos hf5_d (fmul_den_pos hf43_d hu_d)
    set nuHif := fadd mu0 (fmul f3 (fmul mu1 sa))
    have hnuHi_d : 0 < nuHif.den :=
      fadd_den_pos hmu0_d (fmul_den_pos hf3_d (fmul_den_pos hmu1_d hsa_d))
    set kqf := fsub (fmul f2 box.khat) (fmul box.khat box.khat)
    have hkq_d : 0 < kqf.den := fsub_den_pos (fmul_den_pos hf2_d hk_d) (fmul_den_pos hk_d hk_d)
    set rawWDf := fsub (fmul f3 (fmul nuHif gammaf)) (fmul f4 (fmul Mf kqf))
    have hraw_d : 0 < rawWDf.den :=
      fsub_den_pos (fmul_den_pos hf3_d (fmul_den_pos hnuHi_d hgam_d))
        (fmul_den_pos hf4_d (fmul_den_pos hMf_d hkq_d))
    have hraw_le : rawWDf.toReal ≤ box.wD.toReal := (fle_iff hraw_d hwD_d).mp hrawWD_b
    have hraw_eq :
        rawWDf.toReal =
          3 * (mu0.toReal + 3 * mu1.toReal * sa.toReal) * (4 + (8 / 3) * box.u.toReal) -
            4 * (5 + (4 / 3) * box.u.toReal) * (2 * box.khat.toReal - box.khat.toReal ^ 2) := by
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
      dsimp only [ν, nuEff]
      have hm : mu1.toReal * s ≤ mu1.toReal * sa.toReal :=
        mul_le_mul_of_nonpos_left has hmu1_le0
      linarith
    have hm := mul_le_mul_of_nonneg_right hν_le (by linarith : 0 ≤ 4 + (8 / 3) * box.u.toReal)
    linarith [hraw_le, hraw_eq, hm]
  rcases checkRhoEndpoint_sound hrhoL_d htStar_d htStar_num hu_d hv_d hk_d hz0_d hwD_d hRub_d
    hrhoLo_chk with ⟨hLo0, hLo1⟩
  rcases checkRhoEndpoint_sound hrhoH_d htStar_d htStar_num hu_d hv_d hk_d hz0_d hwD_d hRub_d
    hrhoHi_chk with ⟨hHi0, hHi1⟩
  have hRub_z0 :
      (let ρ : ℝ := (n : ℝ) / ((n : ℝ) + 2)
       let P0 : ℝ := ρ * box.wD.toReal
       let Q2 : ℝ := 24 * box.vhat.toReal ^ 2 * ρ / tStar.toReal
       P0 + Q2 * box.z0.toReal ^ 2 ≤ box.Rub.toReal) := by
    dsimp only
    have hl : ∀ r : ℝ,
        r * box.wD.toReal + (24 * box.vhat.toReal ^ 2 * r / tStar.toReal) * box.z0.toReal ^ 2 =
          0 + (box.wD.toReal + 24 * box.vhat.toReal ^ 2 * box.z0.toReal ^ 2 / tStar.toReal) * r := by
      intro r; ring
    rw [hl]
    exact affine_le_of_endpoints hrhoLo_le hrhoHi_ge (by rwa [← hl]) (by rwa [← hl])
  have hRub_z1 :
      (let ρ : ℝ := (n : ℝ) / ((n : ℝ) + 2)
       let M_AB : ℝ := 5 + (4 / 3) * box.u.toReal
       let P0 : ℝ := ρ * box.wD.toReal
       let L1 : ℝ :=
         ρ * (8 * M_AB * box.khat.toReal ^ 2 - 2 * box.wD.toReal) +
           (1 / tStar.toReal) *
             (4 * box.vhat.toReal ^ 2 * (1 + 3 * ρ) -
               4 * (3 + 2 * box.u.toReal) * box.vhat.toReal)
       let Q2 : ℝ := 24 * box.vhat.toReal ^ 2 * ρ / tStar.toReal
       (P0 + Q2 * box.z0.toReal ^ 2) + (1 / 2) * (L1 - 2 * Q2 * box.z0.toReal) ≤
         box.Rub.toReal) := by
    dsimp only
    set M_AB : ℝ := 5 + (4 / 3) * box.u.toReal
    have hl : ∀ r : ℝ,
        (r * box.wD.toReal +
            (24 * box.vhat.toReal ^ 2 * r / tStar.toReal) * box.z0.toReal ^ 2) +
          (1 / 2) *
            ((r * (8 * M_AB * box.khat.toReal ^ 2 - 2 * box.wD.toReal) +
              (1 / tStar.toReal) *
                (4 * box.vhat.toReal ^ 2 * (1 + 3 * r) -
                  4 * (3 + 2 * box.u.toReal) * box.vhat.toReal)) -
              2 * (24 * box.vhat.toReal ^ 2 * r / tStar.toReal) * box.z0.toReal) =
        ((1 / (2 * tStar.toReal)) *
          (4 * box.vhat.toReal ^ 2 - 4 * (3 + 2 * box.u.toReal) * box.vhat.toReal)) +
        (box.wD.toReal +
          (24 * box.vhat.toReal ^ 2 / tStar.toReal) * box.z0.toReal ^ 2 +
          (1 / 2) * (8 * M_AB * box.khat.toReal ^ 2 - 2 * box.wD.toReal) +
          (6 * box.vhat.toReal ^ 2 / tStar.toReal) -
          (24 * box.vhat.toReal ^ 2 / tStar.toReal) * box.z0.toReal) * r := by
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
    J.master_quartic_bochner_simons_bound hn4 hnS
      tStar.toReal μ ν box.u.toReal box.vhat.toReal box.khat.toReal box.z0.toReal
      box.wD.toReal box.Rub.toReal
      htStar_le htStar_half hu0 hu1 hμ1 hμ2 hk0 hk1 hz0_lo hz0_hi
      hv_pos hv_hi hwD_nn hwD_hi hRub_nn hRub_z0 hRub_z1 hGrad_q hLap_q
  unfold checkXBoxMaster at hMas
  simp only [Bool.and_eq_true] at hMas
  rcases hMas with ⟨hnum_nn_b, htot_lt_b⟩
  set gammaf := fadd f4 (fmul f8_3 box.u)
  have hgam_d : 0 < gammaf.den := fadd_den_pos hf4_d (fmul_den_pos hf83_d hu_d)
  set muLof := fadd mu0 (fmul mu1 sb)
  have hmuLo_d : 0 < muLof.den := fadd_den_pos hmu0_d (fmul_den_pos hmu1_d hsb_d)
  set muHif := fadd mu0 (fmul mu1 sa)
  have hmuHi_d : 0 < muHif.den := fadd_den_pos hmu0_d (fmul_den_pos hmu1_d hsa_d)
  set linSigf := fsub f1 (fmul f4_3 box.u)
  have hlin_d : 0 < linSigf.den := fsub_den_pos hf1_d (fmul_den_pos hf43_d hu_d)
  set linSigHif := if fle f0 linSigf then fmul linSigf bp.sigB else fmul linSigf bp.sigA
  have hlinHi_d : 0 < linSigHif.den := by
    dsimp only [linSigHif]
    split_ifs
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
  set cxHif := fsub
    (fadd (fadd (fdiv (fsub (fadd fm3_2 (fmul f2 (fmul box.u box.u))) (fmul f2 box.u)) tStar) f4)
      (fmul f8_3 box.u))
    (fmul f4 (fmul box.u bp.sigA))
  have hcxHi_d : 0 < cxHif.den :=
    fsub_den_pos
      (fadd_den_pos
        (fadd_den_pos
          (fdiv_den_pos
            (fsub_den_pos (fadd_den_pos hfm32_d (fmul_den_pos hf2_d (fmul_den_pos hu_d hu_d)))
              (fmul_den_pos hf2_d hu_d))
            htStar_num)
          hf4_d)
        (fmul_den_pos hf83_d hu_d))
      (fmul_den_pos hf4_d (fmul_den_pos hu_d hsigA_d))
  have hdenCs_pos_num : 0 < (fadd (fadd f15 (fmul f4 box.u)) tStar).num := by
    have hd_d : 0 < (fadd (fadd f15 (fmul f4 box.u)) tStar).den :=
      fadd_den_pos (fadd_den_pos hf15_d (fmul_den_pos hf4_d hu_d)) htStar_d
    have hr : 0 < (fadd (fadd f15 (fmul f4 box.u)) tStar).toReal := by
      rw [toReal_fadd (fadd_den_pos hf15_d (fmul_den_pos hf4_d hu_d)) htStar_d,
        toReal_fadd hf15_d (fmul_den_pos hf4_d hu_d), toReal_fmul, toReal_f15, toReal_f4]
      linarith
    unfold toReal at hr
    have hmul := mul_pos hr (Int.cast_pos.mpr hd_d)
    rw [div_mul_cancel₀ _ (ne_of_gt (Int.cast_pos.mpr hd_d))] at hmul
    exact Int.cast_pos.mp hmul
  have hcs_den : ∀ m : Frac, 0 < m.den → 0 < (csEndpointFrac bp tStar box.u m).den := by
    intro m hm
    unfold csEndpointFrac
    exact fadd_den_pos
      (fsub_den_pos (fmul_den_pos hgam_d (fsub_den_pos hf1_d hm))
        (fmul_den_pos htStar_d (fmul_den_pos hsigA_d hsigA_d)))
      (fdiv_den_pos
        (fmul_den_pos
          (fadd_den_pos (fsub_den_pos (fmul_den_pos hm hgam_d) (fmul_den_pos hf2_d hu_d))
            (fmul_den_pos htStar_d hsigB_d))
          (fadd_den_pos (fsub_den_pos (fmul_den_pos hm hgam_d) (fmul_den_pos hf2_d hu_d))
            (fmul_den_pos htStar_d hsigB_d)))
        hdenCs_pos_num)
  set csHif := fmax (csEndpointFrac bp tStar box.u muLof) (csEndpointFrac bp tStar box.u muHif)
  have hcsHi_d : 0 < csHif.den :=
    fmax_den_pos (hcs_den muLof hmuLo_d) (hcs_den muHif hmuHi_d)
  set sCsHif := if fle f0 csHif then fmul sb csHif else fmul sa csHif
  have hsCsHi_d : 0 < sCsHif.den := by
    dsimp only [sCsHif]
    split_ifs
    · exact fmul_den_pos hsb_d hcsHi_d
    · exact fmul_den_pos hsa_d hcsHi_d
  set slopeXf := fadd cxHif (fmul box.Rub box.thetaUb)
  have hslope_d : 0 < slopeXf.den := fadd_den_pos hcxHi_d (fmul_den_pos hRub_d hth_d)
  set xTermHif := fmax (fmul slopeXf box.xa) (fmul slopeXf box.xb)
  have hxTerm_d : 0 < xTermHif.den :=
    fmax_den_pos (fmul_den_pos hslope_d hxa_d) (fmul_den_pos hslope_d hxb_d)
  have htot_lt : c0Hif.toReal + sCsHif.toReal + xTermHif.toReal < 0 := by
    have hr := (flt_iff (fadd_den_pos (fadd_den_pos hc0Hi_d hsCsHi_d) hxTerm_d) hf0_d).mp htot_lt_b
    rw [toReal_fadd (fadd_den_pos hc0Hi_d hsCsHi_d) hxTerm_d,
      toReal_fadd hc0Hi_d hsCsHi_d, toReal_f0] at hr
    exact hr
  set σ : ℝ := 1 / (n : ℝ)
  have hσ_nn : 0 ≤ σ := div_nonneg zero_le_one (by linarith)
  have hc0_ub :
      (2 + 3 / (8 * (n : ℝ)) + 3 / (2 * (n : ℝ) ^ 2)) * tStar.toReal -
          (1 - 1 / (n : ℝ) + 4 * box.u.toReal / (3 * (n : ℝ))) ≤
        c0Hif.toReal := by
    have hlinHi_ub : (1 - (4 / 3) * box.u.toReal) * σ ≤ linSigHif.toReal := by
      have hlin_eq : linSigf.toReal = 1 - (4 / 3) * box.u.toReal := by
        dsimp only [linSigf]
        rw [toReal_fsub hf1_d (fmul_den_pos hf43_d hu_d), toReal_fmul, toReal_f1, toReal_f4_3]
      dsimp only [linSigHif]
      split_ifs with hl0
      · rw [toReal_fmul, hlin_eq]
        have hnn : 0 ≤ 1 - (4 / 3) * box.u.toReal := by
          rw [← hlin_eq]; simpa using (fle_iff hf0_d hlin_d).mp hl0
        exact mul_le_mul_of_nonneg_left hsigB_ge hnn
      · rw [toReal_fmul, hlin_eq]
        have hneg : 1 - (4 / 3) * box.u.toReal ≤ 0 := by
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
        hlinHi_d]
      rw [toReal_fsub
        (fmul_den_pos
          (fadd_den_pos (fadd_den_pos hf2_d (fmul_den_pos hf38_d hsigB_d))
            (fmul_den_pos hf32_d (fmul_den_pos hsigB_d hsigB_d)))
          htStar_d)
        hf1_d]
      rw [toReal_fmul,
        toReal_fadd (fadd_den_pos hf2_d (fmul_den_pos hf38_d hsigB_d))
          (fmul_den_pos hf32_d (fmul_den_pos hsigB_d hsigB_d)),
        toReal_fadd hf2_d (fmul_den_pos hf38_d hsigB_d)]
      simp only [toReal_fmul, toReal_f1, toReal_f2, toReal_f3_8, toReal_f3_2]
      ring
    clear_value linSigf linSigHif c0Hif
    have hσ_sq : σ ^ 2 ≤ bp.sigB.toReal ^ 2 := by
      simpa only [sq] using mul_self_le_mul_self hσ_nn hsigB_ge
    have hrew :
        (2 + 3 / (8 * (n : ℝ)) + 3 / (2 * (n : ℝ) ^ 2)) * tStar.toReal -
            (1 - 1 / (n : ℝ) + 4 * box.u.toReal / (3 * (n : ℝ))) =
          (2 + (3 / 8) * σ + (3 / 2) * σ ^ 2) * tStar.toReal - 1 +
            (1 - (4 / 3) * box.u.toReal) * σ := by
      dsimp only [σ]; field_simp [show (n : ℝ) ≠ 0 by linarith only [hn4_r]]; ring
    have hq_le :
        (2 + (3 / 8) * σ + (3 / 2) * σ ^ 2) * tStar.toReal ≤
          (2 + (3 / 8) * bp.sigB.toReal + (3 / 2) * bp.sigB.toReal ^ 2) * tStar.toReal :=
      mul_le_mul_of_nonneg_right (by linarith only [hsigB_ge, hσ_sq]) (le_of_lt htStar_pos)
    rw [hrew, hc0Hi_eq]
    linarith only [hlinHi_ub, hq_le]
  clear_value linSigf linSigHif c0Hif
  have hsCs_ub :
      s * ((4 + (8 / 3) * box.u.toReal) * (1 - μ) - tStar.toReal / (n : ℝ) ^ 2 +
          (μ * (4 + (8 / 3) * box.u.toReal) - 2 * box.u.toReal + tStar.toReal / (n : ℝ)) ^ 2 /
            (15 + 4 * box.u.toReal + tStar.toReal)) ≤
        sCsHif.toReal := by
    have hnum_nn :
        0 ≤ (mu0.toReal + mu1.toReal * sb.toReal) * (4 + (8 / 3) * box.u.toReal) -
            2 * box.u.toReal + tStar.toReal * bp.sigA.toReal := by
      have hr := (fle_iff hf0_d
        (fadd_den_pos (fsub_den_pos (fmul_den_pos hmuLo_d hgam_d) (fmul_den_pos hf2_d hu_d))
          (fmul_den_pos htStar_d hsigA_d))).mp hnum_nn_b
      rw [toReal_f0,
        toReal_fadd (fsub_den_pos (fmul_den_pos hmuLo_d hgam_d) (fmul_den_pos hf2_d hu_d))
          (fmul_den_pos htStar_d hsigA_d),
        toReal_fsub (fmul_den_pos hmuLo_d hgam_d) (fmul_den_pos hf2_d hu_d),
        toReal_fmul, toReal_fmul, toReal_fmul] at hr
      have hml : muLof.toReal = mu0.toReal + mu1.toReal * sb.toReal := by
        dsimp only [muLof]; rw [toReal_fadd hmu0_d (fmul_den_pos hmu1_d hsb_d), toReal_fmul]
      have hgm : gammaf.toReal = 4 + (8 / 3) * box.u.toReal := by
        dsimp only [gammaf]; rw [toReal_fadd hf4_d (fmul_den_pos hf83_d hu_d), toReal_fmul,
          toReal_f4, toReal_f8_3]
      rw [hml, hgm, toReal_f2] at hr
      exact hr
    have hcs_ep_eq : ∀ m : Frac, 0 < m.den →
        (csEndpointFrac bp tStar box.u m).toReal =
          (4 + (8 / 3) * box.u.toReal) * (1 - m.toReal) - tStar.toReal * bp.sigA.toReal ^ 2 +
            (m.toReal * (4 + (8 / 3) * box.u.toReal) - 2 * box.u.toReal +
                tStar.toReal * bp.sigB.toReal) ^ 2 /
              (15 + 4 * box.u.toReal + tStar.toReal) := by
      intro m hm
      unfold csEndpointFrac
      have hden_d : 0 < (fadd (fadd f15 (fmul f4 box.u)) tStar).den :=
        fadd_den_pos (fadd_den_pos hf15_d (fmul_den_pos hf4_d hu_d)) htStar_d
      have hnum_d : 0 < (fadd (fsub (fmul m gammaf) (fmul f2 box.u)) (fmul tStar bp.sigB)).den :=
        fadd_den_pos (fsub_den_pos (fmul_den_pos hm hgam_d) (fmul_den_pos hf2_d hu_d))
          (fmul_den_pos htStar_d hsigB_d)
      rw [toReal_fadd
        (fsub_den_pos (fmul_den_pos hgam_d (fsub_den_pos hf1_d hm))
          (fmul_den_pos htStar_d (fmul_den_pos hsigA_d hsigA_d)))
        (fdiv_den_pos (fmul_den_pos hnum_d hnum_d) hdenCs_pos_num)]
      rw [toReal_fsub (fmul_den_pos hgam_d (fsub_den_pos hf1_d hm))
          (fmul_den_pos htStar_d (fmul_den_pos hsigA_d hsigA_d)),
        toReal_fdiv (fmul_den_pos hnum_d hnum_d) hden_d hdenCs_pos_num]
      simp only [toReal_fmul]
      rw [toReal_fsub hf1_d hm,
        toReal_fadd (fsub_den_pos (fmul_den_pos hm hgam_d) (fmul_den_pos hf2_d hu_d))
          (fmul_den_pos htStar_d hsigB_d),
        toReal_fsub (fmul_den_pos hm hgam_d) (fmul_den_pos hf2_d hu_d),
        toReal_fadd (fadd_den_pos hf15_d (fmul_den_pos hf4_d hu_d)) htStar_d,
        toReal_fadd hf15_d (fmul_den_pos hf4_d hu_d)]
      have hgm : gammaf.toReal = 4 + (8 / 3) * box.u.toReal := by
        dsimp only [gammaf]; rw [toReal_fadd hf4_d (fmul_den_pos hf83_d hu_d), toReal_fmul,
          toReal_f4, toReal_f8_3]
      simp only [toReal_fmul, hgm, toReal_f1, toReal_f2, toReal_f4, toReal_f15]
      ring
    have hcsHi_eq :
        csHif.toReal =
          max ((csEndpointFrac bp tStar box.u muLof).toReal)
            ((csEndpointFrac bp tStar box.u muHif).toReal) :=
      toReal_fmax (hcs_den muLof hmuLo_d) (hcs_den muHif hmuHi_d)
    have hml : muLof.toReal = mu0.toReal + mu1.toReal * sb.toReal := by
      dsimp only [muLof]; rw [toReal_fadd hmu0_d (fmul_den_pos hmu1_d hsb_d), toReal_fmul]
    have hmh : muHif.toReal = mu0.toReal + mu1.toReal * sa.toReal := by
      dsimp only [muHif]; rw [toReal_fadd hmu0_d (fmul_den_pos hmu1_d hsa_d), toReal_fmul]
    have hcs_le :
        (4 + (8 / 3) * box.u.toReal) * (1 - μ) - tStar.toReal / (n : ℝ) ^ 2 +
            (μ * (4 + (8 / 3) * box.u.toReal) - 2 * box.u.toReal + tStar.toReal / (n : ℝ)) ^ 2 /
              (15 + 4 * box.u.toReal + tStar.toReal) ≤
          csHif.toReal := by
      have hrew1 : tStar.toReal / (n : ℝ) ^ 2 = tStar.toReal * σ ^ 2 := by
        dsimp only [σ]; ring
      have hrew2 : tStar.toReal / (n : ℝ) = tStar.toReal * σ := by
        dsimp only [σ]; ring
      rw [hrew1, hrew2, hcsHi_eq, hcs_ep_eq muLof hmuLo_d, hcs_ep_eq muHif hmuHi_d, hml, hmh]
      exact cs_bound_on_strip hsa0 has hsb hmu1_le0 hsigA0 hsigA_le hsigB_ge htStar_pos hu0
        (by linarith only [hu0]) hnum_nn
    have hs_nn : 0 ≤ s := le_trans hsa0 has
    have hs1 :
        s * ((4 + (8 / 3) * box.u.toReal) * (1 - μ) - tStar.toReal / (n : ℝ) ^ 2 +
            (μ * (4 + (8 / 3) * box.u.toReal) - 2 * box.u.toReal + tStar.toReal / (n : ℝ)) ^ 2 /
              (15 + 4 * box.u.toReal + tStar.toReal)) ≤
          s * csHif.toReal :=
      mul_le_mul_of_nonneg_left hcs_le hs_nn
    dsimp only [sCsHif]
    split_ifs with hcs0
    · rw [toReal_fmul]
      have hnn : 0 ≤ csHif.toReal := by simpa using (fle_iff hf0_d hcsHi_d).mp hcs0
      exact le_trans hs1 (mul_le_mul_of_nonneg_right hsb hnn)
    · rw [toReal_fmul]
      have hneg : csHif.toReal ≤ 0 := by
        have hnot : ¬ (0 : ℝ) ≤ csHif.toReal := fun h =>
          hcs0 ((fle_iff hf0_d hcsHi_d).mpr (by simpa using h))
        linarith only [hnot]
      exact le_trans hs1 (mul_le_mul_of_nonpos_right has hneg)
  clear_value gammaf muLof muHif csHif sCsHif
  have hxTerm_ub :
      ((-(3 / 2) + 2 * box.u.toReal ^ 2 - 2 * box.u.toReal) / tStar.toReal +
          4 + (8 / 3) * box.u.toReal - 4 * box.u.toReal / (n : ℝ)) *
        (J.fDev / S ^ 2) +
        box.Rub.toReal * J.phiStarMuSq μ ≤
      xTermHif.toReal := by
    have hcxHi_eq :
        cxHif.toReal =
          (-(3 / 2) + 2 * box.u.toReal ^ 2 - 2 * box.u.toReal) / tStar.toReal +
            4 + (8 / 3) * box.u.toReal - 4 * box.u.toReal * bp.sigA.toReal := by
      dsimp only [cxHif]
      rw [toReal_fsub
        (fadd_den_pos
          (fadd_den_pos
            (fdiv_den_pos
              (fsub_den_pos (fadd_den_pos hfm32_d (fmul_den_pos hf2_d (fmul_den_pos hu_d hu_d)))
                (fmul_den_pos hf2_d hu_d))
              htStar_num)
            hf4_d)
          (fmul_den_pos hf83_d hu_d))
        (fmul_den_pos hf4_d (fmul_den_pos hu_d hsigA_d))]
      rw [toReal_fadd
        (fadd_den_pos
          (fdiv_den_pos
            (fsub_den_pos (fadd_den_pos hfm32_d (fmul_den_pos hf2_d (fmul_den_pos hu_d hu_d)))
              (fmul_den_pos hf2_d hu_d))
            htStar_num)
          hf4_d)
        (fmul_den_pos hf83_d hu_d)]
      rw [toReal_fadd
        (fdiv_den_pos
          (fsub_den_pos (fadd_den_pos hfm32_d (fmul_den_pos hf2_d (fmul_den_pos hu_d hu_d)))
            (fmul_den_pos hf2_d hu_d))
          htStar_num)
        hf4_d]
      rw [toReal_fdiv
        (fsub_den_pos (fadd_den_pos hfm32_d (fmul_den_pos hf2_d (fmul_den_pos hu_d hu_d)))
          (fmul_den_pos hf2_d hu_d))
        htStar_d htStar_num]
      rw [toReal_fsub (fadd_den_pos hfm32_d (fmul_den_pos hf2_d (fmul_den_pos hu_d hu_d)))
          (fmul_den_pos hf2_d hu_d),
        toReal_fadd hfm32_d (fmul_den_pos hf2_d (fmul_den_pos hu_d hu_d))]
      simp only [toReal_fmul, toReal_fm3_2, toReal_f2, toReal_f4, toReal_f8_3]
      ring
    have hcx_le :
        (-(3 / 2) + 2 * box.u.toReal ^ 2 - 2 * box.u.toReal) / tStar.toReal +
            4 + (8 / 3) * box.u.toReal - 4 * box.u.toReal / (n : ℝ) ≤
          cxHif.toReal := by
      rw [hcxHi_eq]
      have h4u_nn : 0 ≤ 4 * box.u.toReal := by linarith only [hu0]
      have hm : 4 * box.u.toReal * bp.sigA.toReal ≤ 4 * box.u.toReal * (1 / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hsigA_le h4u_nn
      have hdiv_eq : 4 * box.u.toReal * (1 / (n : ℝ)) = 4 * box.u.toReal / (n : ℝ) := by ring
      linarith only [hm, hdiv_eq]
    have hx_nn : 0 ≤ J.fDev / S ^ 2 := le_trans hxa0 hax
    have hstep1 :
        ((-(3 / 2) + 2 * box.u.toReal ^ 2 - 2 * box.u.toReal) / tStar.toReal +
            4 + (8 / 3) * box.u.toReal - 4 * box.u.toReal / (n : ℝ)) *
          (J.fDev / S ^ 2) +
          box.Rub.toReal * J.phiStarMuSq μ ≤
        slopeXf.toReal * (J.fDev / S ^ 2) := by
      have hslope_eq : slopeXf.toReal = cxHif.toReal + box.Rub.toReal * box.thetaUb.toReal := by
        dsimp only [slopeXf]; rw [toReal_fadd hcxHi_d (fmul_den_pos hRub_d hth_d), toReal_fmul]
      clear_value cxHif slopeXf
      rw [hslope_eq]
      have hm1 := mul_le_mul_of_nonneg_right hcx_le hx_nn
      have hm2 := mul_le_mul_of_nonneg_left hphi_ub hRub_nn
      have hadd_eq :
          (cxHif.toReal + box.Rub.toReal * box.thetaUb.toReal) * (J.fDev / S ^ 2) =
            cxHif.toReal * (J.fDev / S ^ 2) +
              box.Rub.toReal * (box.thetaUb.toReal * (J.fDev / S ^ 2)) := by ring
      linarith only [hm1, hm2, hadd_eq]
    have hxTerm_eq :
        xTermHif.toReal =
          max (slopeXf.toReal * box.xa.toReal) (slopeXf.toReal * box.xb.toReal) := by
      dsimp only [xTermHif]
      rw [toReal_fmax (fmul_den_pos hslope_d hxa_d) (fmul_den_pos hslope_d hxb_d),
        toReal_fmul, toReal_fmul]
    have hstep2 : slopeXf.toReal * (J.fDev / S ^ 2) ≤ xTermHif.toReal := by
      rw [hxTerm_eq]
      have ha : 0 + slopeXf.toReal * box.xa.toReal ≤
          max (slopeXf.toReal * box.xa.toReal) (slopeXf.toReal * box.xb.toReal) := by
        simp
      have hb : 0 + slopeXf.toReal * box.xb.toReal ≤
          max (slopeXf.toReal * box.xa.toReal) (slopeXf.toReal * box.xb.toReal) := by
        simp
      have haff := affine_le_of_endpoints hax hxb ha hb
      simpa using haff
    exact le_trans hstep1 hstep2
  dsimp only [s, σ] at hMaster hc0_ub hsCs_ub
  clear_value cxHif slopeXf xTermHif s μ ν σ
  linarith only [hMaster, hc0_ub, hsCs_ub, hxTerm_ub, htot_lt]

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
          unfold gVal at hJ_g
          linarith
        have htan_quad :
            4 * pc.gCap.toReal + ((2 * pc.mu0.toReal - 3) / 3) * s +
                (pc.mu1.toReal / 3) * s ^ 2 ≤
              t0f.toReal + t1f.toReal * s := by
          have ht0_eq :
              t0f.toReal = 4 * pc.gCap.toReal - (pc.mu1.toReal / 3) * sMid.toReal ^ 2 := by
            dsimp only [t0f]
            rw [toReal_fsub (fmul_den_pos hf4_d hg_d)
              (fmul_den_pos hc2_d (fmul_den_pos hsm_d hsm_d))]
            simp only [c2f, toReal_fmul, toReal_f4, toReal_f1_3]
            ring
          have ht1_eq :
              t1f.toReal =
                (2 * pc.mu0.toReal - 3) / 3 + 2 * (pc.mu1.toReal / 3) * sMid.toReal := by
            dsimp only [t1f]
            rw [toReal_fadd
              (fmul_den_pos (fsub_den_pos (fmul_den_pos hf2_d hmu0_d) hf3_d) hf13_d)
              (fmul_den_pos hf2_d (fmul_den_pos hc2_d hsm_d))]
            simp only [toReal_fmul]
            rw [toReal_fsub (fmul_den_pos hf2_d hmu0_d) hf3_d]
            simp only [c2f, toReal_fmul, toReal_f2, toReal_f3, toReal_f1_3]
            ring
          have hdiff :
              (t0f.toReal + t1f.toReal * s) -
                (4 * pc.gCap.toReal + ((2 * pc.mu0.toReal - 3) / 3) * s +
                  (pc.mu1.toReal / 3) * s ^ 2) =
                (-(pc.mu1.toReal / 3)) * (s - sMid.toReal) ^ 2 := by
            rw [ht0_eq, ht1_eq]; ring
          have hnn : 0 ≤ (-(pc.mu1.toReal / 3)) * (s - sMid.toReal) ^ 2 :=
            mul_nonneg (by linarith) (sq_nonneg _)
          linarith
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
        dsimp only [nextXHi]
        rw [toReal_fmin hxHi_d hub_d]
        exact le_min hxHi_le hx_ub
      exact applyPrevCapsHi_sound M hn hS JLim seq hf3 hf4 sa sb sMid hsa_d hsb_d hsm_d has hsb
        rest nextXHi hrest hnext_d hnext_le

private theorem checkXBoxChain_sound {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    {sa sb : Frac} {bp : BandSpec} {tStar mu0 mu1 : Frac}
    (hBand : BandValid bp n) (hnS : (n : ℝ) < S)
    (htStar_le : (S - (n : ℝ)) / S ≤ tStar.toReal)
    (hbp_chk : checkBandSpec bp = true)
    (htStar_d : 0 < tStar.den) (htStar_num : 0 < tStar.num) (htStar_half : tStar.toReal ≤ 1 / 2)
    (hsa_d : 0 < sa.den) (hsb_d : 0 < sb.den)
    (hmu0_d : 0 < mu0.den) (hmu1_d : 0 < mu1.den)
    (hsa0 : 0 ≤ sa.toReal)
    (has : sa.toReal ≤ J.f3 ^ 2 / S ^ 3) (hsb : J.f3 ^ 2 / S ^ 3 ≤ sb.toReal)
    (hGrad : ∀ k : Fin n, quarticGrad S mu0.toReal mu1.toReal J k = 0)
    (hLap : quarticLaplacian S mu0.toReal mu1.toReal J ≤ 0) :
    ∀ (boxes : List XBoxCert) (curX xHi : Frac),
      0 < curX.den → 0 < xHi.den →
      curX.toReal ≤ J.fDev / S ^ 2 →
      J.fDev / S ^ 2 ≤ xHi.toReal →
      checkXBoxChain sa sb bp tStar mu0 mu1 curX xHi boxes = true →
      False
  | [], _, _, _, _, _, _, hchk => by simp [checkXBoxChain] at hchk
  | [b], curX, xHi, hcur_d, hxHi_d, hcur_le, hxHi_le, hchk => by
      unfold checkXBoxChain at hchk
      simp only [Bool.and_eq_true, and_assoc] at hchk
      rcases hchk with ⟨hxa_cur, hxHi_xb, hb_chk⟩
      have hb_save := hb_chk
      unfold checkXBox checkXBoxDomains at hb_chk
      simp only [Bool.and_eq_true, posDen_iff, and_assoc] at hb_chk
      have hxa_d : 0 < b.xa.den := hb_chk.1
      have hxb_d : 0 < b.xb.den := hb_chk.2.1
      have hax : b.xa.toReal ≤ J.fDev / S ^ 2 :=
        le_trans ((fle_iff hxa_d hcur_d).mp hxa_cur) hcur_le
      have hxb : J.fDev / S ^ 2 ≤ b.xb.toReal :=
        le_trans hxHi_le ((fle_iff hxHi_d hxb_d).mp hxHi_xb)
      exact checkXBox_sound J hBand hnS htStar_le hbp_chk htStar_d htStar_num htStar_half
        hsa_d hsb_d hmu0_d hmu1_d hsa0 has hsb hax hxb hGrad hLap hb_save
  | b :: b2 :: rest, curX, xHi, hcur_d, hxHi_d, hcur_le, hxHi_le, hchk => by
      simp only [checkXBoxChain, Bool.and_eq_true, and_assoc] at hchk
      rcases hchk with ⟨hxa_cur, hb_chk, hrest_chk⟩
      have hb_save := hb_chk
      unfold checkXBox checkXBoxDomains at hb_chk
      simp only [Bool.and_eq_true, posDen_iff, and_assoc] at hb_chk
      have hxa_d : 0 < b.xa.den := hb_chk.1
      have hxb_d : 0 < b.xb.den := hb_chk.2.1
      by_cases hle_b : J.fDev / S ^ 2 ≤ b.xb.toReal
      · have hax : b.xa.toReal ≤ J.fDev / S ^ 2 :=
          le_trans ((fle_iff hxa_d hcur_d).mp hxa_cur) hcur_le
        exact checkXBox_sound J hBand hnS htStar_le hbp_chk htStar_d htStar_num htStar_half
          hsa_d hsb_d hmu0_d hmu1_d hsa0 has hsb hax hle_b hGrad hLap hb_save
      · push Not at hle_b
        exact checkXBoxChain_sound J hBand hnS htStar_le hbp_chk htStar_d htStar_num htStar_half
          hsa_d hsb_d hmu0_d hmu1_d hsa0 has hsb hGrad hLap (b2 :: rest) b.xb xHi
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
  rcases hchk with ⟨hsa_d, hsb_d, hsa0_b, hsab_b, hsb1_b, hboxes_chk⟩
  have _ := hsab_b; have _ := hsb1_b
  have hf0_d : (0 : ℤ) < f0.den := by decide
  have hf1_d : (0 : ℤ) < f1.den := by decide
  have hf2_d : (0 : ℤ) < f2.den := by decide
  have hf2_n : (0 : ℤ) < f2.num := by decide
  have hf3_d : (0 : ℤ) < f3.den := by decide
  have hf4_d : (0 : ℤ) < f4.den := by decide
  have hf13_d : (0 : ℤ) < f1_3.den := by decide
  have hsa0 : 0 ≤ st.sa.toReal := by simpa using (fle_iff hf0_d hsa_d).mp hsa0_b
  have hbp_save := hbp_chk
  unfold checkBandSpec at hbp_chk
  simp only [Bool.and_eq_true, posDen_iff, and_assoc] at hbp_chk
  rcases hbp_chk with ⟨hsigA_d, _, _, hinv_d, _, _⟩
  have hn4 := hBand.1
  have hn_pos : 0 < n := by omega
  have hS : 0 < S := lt_trans (by exact_mod_cast hn_pos) hnS
  have hS0 : S ≠ 0 := ne_of_gt hS
  have hS3 : 0 < S ^ 3 := pow_pos hS 3
  set jacBasef := fsub (fsub f1 (fmul f2 bp.sigA)) (fmul (fadd f1 bp.invN2Lo) st.sa)
  have hjac_d : 0 < jacBasef.den :=
    fsub_den_pos (fsub_den_pos hf1_d (fmul_den_pos hf2_d hsigA_d))
      (fmul_den_pos (fadd_den_pos hf1_d hinv_d) hsa_d)
  set xHi0f := fdiv jacBasef f2
  have hxHi0_d : 0 < xHi0f.den := fdiv_den_pos hjac_d hf2_n
  set sMidf := fdiv (fadd st.sa st.sb) f2
  have hsMid_d : 0 < sMidf.den := fdiv_den_pos (fadd_den_pos hsa_d hsb_d) hf2_n
  have hxHi0_le : JLim.fDev / S ^ 2 ≤ xHi0f.toReal := by
    have hjt := JLim.jacobi_four_block_trace_bound hn4 hS
    have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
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
          (fmul_den_pos (fadd_den_pos hf1_d hinv_d) hsa_d),
        toReal_fsub hf1_d (fmul_den_pos hf2_d hsigA_d),
        toReal_fmul, toReal_fmul, toReal_fadd hf1_d hinv_d, toReal_f1, toReal_f2]
    rw [hxHi0_eq]
    have h1 : 2 * bp.sigA.toReal ≤ 2 / (n : ℝ) := by
      rw [show (2 : ℝ) / (n : ℝ) = 2 * (1 / (n : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_left hBand.2.2.1 (by norm_num)
    have h2 :
        (1 + bp.invN2Lo.toReal) * st.sa.toReal ≤
          (1 + 1 / ((n : ℝ) - 2)) * (JLim.f3 ^ 2 / S ^ 3) :=
      mul_le_mul (by linarith only [hBand.2.2.2.2.2.2.2.1]) has hsa0 (by positivity)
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
          unfold gVal at hgT_le
          linarith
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
          simp only [toReal_fmul, toReal_f2, toReal_f3, toReal_f4, toReal_f1_3]
          ring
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
          simp only [toReal_fmul, toReal_f2, toReal_f3, toReal_f4, toReal_f1_3]
          ring
        rw [hvA_eq, hvB_eq]
        exact le_trans (concave_quad_ge_min_endpoints has hsb (by linarith)) hx_quad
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
      linarith
  | cons b rest =>
      rw [hxb] at hboxes_chk
      exact checkXBoxChain_sound JLim hBand hnS htStar_le hbp_save htStar_d htStar_num htStar_half
        hsa_d hsb_d hmu0_d hmu1_d hsa0 has hsb hGrad hLap (b :: rest)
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

/-- **Master Pure-Kernel Cascade Soundness Theorem (`checkCascade_sound`)**:
if `checkCascade bp tStar steps = true` and `BandValid bp n`, then every complete minimal
hypersurface `M : CompleteCSCMinimalHypersurfaceModel n S` with `S > n` satisfies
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
  have htStar_num : 0 < tStar.num := by
    unfold toReal at htStar_pos
    have hm := mul_pos htStar_pos (Int.cast_pos.mpr htStar_d)
    rw [div_mul_cancel₀ _ (ne_of_gt (Int.cast_pos.mpr htStar_d))] at hm
    exact Int.cast_pos.mp hm
  have htStar_half : tStar.toReal ≤ 1 / 2 := by
    simpa using (fle_iff htStar_d hfh_d).mp htStar_half_b
  by_contra hnot
  push Not at hnot
  have hPrev_nil : PrevCapsHold M [] := fun _ h => absurd h List.not_mem_nil
  exact checkCascadeAux_sound M hBand hnS hnot hbp_chk htStar_d htStar_num htStar_half
    steps [] hPrev_nil haux_chk

/-! ## Dimension-Band Enclosure Helpers -/

/-- Builds `BandSpec` for a finite dimension interval `[nLo, nHi]` (`4 ≤ nLo ≤ nHi`). -/
def makeIntervalBand (nLo nHi : ℕ) : BandSpec where
  sigA := ⟨1, nHi⟩
  sigB := ⟨1, nLo⟩
  betaHi := ⟨(nHi : ℤ) - 4, (nHi : ℤ) - 2⟩
  invN2Lo := ⟨1, (nHi : ℤ) - 2⟩
  rhoLo := ⟨nLo, (nLo : ℤ) + 2⟩
  rhoHi := ⟨nHi, (nHi : ℤ) + 2⟩

/-- Builds `BandSpec` for an infinite dimension ray `[nLo, ∞)` (`4 ≤ nLo`). -/
def makeRayBand (nLo : ℕ) : BandSpec where
  sigA := ⟨0, 1⟩
  sigB := ⟨1, nLo⟩
  betaHi := ⟨1, 1⟩
  invN2Lo := ⟨0, 1⟩
  rhoLo := ⟨nLo, (nLo : ℤ) + 2⟩
  rhoHi := ⟨1, 1⟩

theorem bandValid_interval (nLo nHi n : ℕ) (h4 : 4 ≤ nLo) (hlo : nLo ≤ n) (hhi : n ≤ nHi) :
    BandValid (makeIntervalBand nLo nHi) n := by
  have hn4 : 4 ≤ n := le_trans h4 hlo
  have hlo_r : (4 : ℝ) ≤ (nLo : ℝ) := by exact_mod_cast h4
  have hn_lo_r : (nLo : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlo
  have hn_hi_r : (n : ℝ) ≤ (nHi : ℝ) := by exact_mod_cast hhi
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlo_pos : (0 : ℝ) < (nLo : ℝ) := by linarith
  have hhi_pos : (0 : ℝ) < (nHi : ℝ) := by linarith
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hhi2_pos : (0 : ℝ) < (nHi : ℝ) - 2 := by linarith
  have hn_p2 : (0 : ℝ) < (n : ℝ) + 2 := by linarith
  have hlo_p2 : (0 : ℝ) < (nLo : ℝ) + 2 := by linarith
  have hhi_p2 : (0 : ℝ) < (nHi : ℝ) + 2 := by linarith
  unfold BandValid makeIntervalBand toReal
  push_cast
  refine ⟨hn4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact div_nonneg zero_le_one (le_of_lt hhi_pos)
  · exact one_div_le_one_div_of_le hn_pos hn_hi_r
  · exact one_div_le_one_div_of_le hlo_pos hn_lo_r
  · rw [div_le_div_iff₀ hn2_pos hhi2_pos]; nlinarith
  · exact div_nonneg (by linarith) (le_of_lt hhi2_pos)
  · exact div_nonneg zero_le_one (le_of_lt hhi2_pos)
  · exact one_div_le_one_div_of_le hn2_pos (by linarith)
  · exact div_pos hlo_pos hlo_p2
  · rw [div_le_div_iff₀ hlo_p2 hn_p2]; nlinarith
  · rw [div_le_div_iff₀ hn_p2 hhi_p2]; nlinarith
  · rw [div_le_iff₀ hhi_p2]; linarith

theorem bandValid_ray (nLo n : ℕ) (h4 : 4 ≤ nLo) (hlo : nLo ≤ n) :
    BandValid (makeRayBand nLo) n := by
  have hn4 : 4 ≤ n := le_trans h4 hlo
  have hlo_r : (4 : ℝ) ≤ (nLo : ℝ) := by exact_mod_cast h4
  have hn_lo_r : (nLo : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlo
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlo_pos : (0 : ℝ) < (nLo : ℝ) := by linarith
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hn_p2 : (0 : ℝ) < (n : ℝ) + 2 := by linarith
  have hlo_p2 : (0 : ℝ) < (nLo : ℝ) + 2 := by linarith
  unfold BandValid makeRayBand toReal
  push_cast
  refine ⟨hn4, by norm_num, ?_, ?_, ?_, by norm_num, by norm_num, ?_, ?_, ?_, ?_, by norm_num⟩
  · simp
  · exact one_div_le_one_div_of_le hlo_pos hn_lo_r
  · rw [div_le_iff₀ hn2_pos]; linarith
  · simpa using div_nonneg zero_le_one (le_of_lt hn2_pos)
  · exact div_pos hlo_pos hlo_p2
  · rw [div_le_div_iff₀ hlo_p2 hn_p2]; nlinarith
  · rw [div_le_iff₀ hn_p2]; linarith

private theorem gt_25_div_16_of_t_gt {n : ℕ} {S : ℝ} (hS : 0 < S)
    (ht : (⟨9, 25⟩ : Frac).toReal < (S - (n : ℝ)) / S) :
    (25 / 16 : ℝ) * (n : ℝ) < S := by
  have hr : (9 / 25 : ℝ) < (S - (n : ℝ)) / S := by
    simpa [Frac.toReal] using ht
  rw [lt_div_iff₀ hS] at hr
  linarith

private theorem gt_8_div_5_of_t_gt {n : ℕ} {S : ℝ} (hS : 0 < S)
    (ht : (⟨3, 8⟩ : Frac).toReal < (S - (n : ℝ)) / S) :
    (8 / 5 : ℝ) * (n : ℝ) < S := by
  have hr : (3 / 8 : ℝ) < (S - (n : ℝ)) / S := by
    simpa [Frac.toReal] using ht
  rw [lt_div_iff₀ hS] at hr
  linarith

/-! ## Pure-Kernel Certified Dimension-Band Cascades -/

def steps925N4 : List StepCert := [
    ⟨⟨6, 5⟩, ⟨0, 1⟩, none, [
      ⟨⟨0, 1⟩, ⟨1, 4⟩, [
        ⟨⟨0, 1⟩, ⟨1, 4⟩, ⟨29, 40⟩, ⟨297, 400⟩, ⟨7, 10⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 4⟩, ⟨5, 16⟩, [
        ⟨⟨0, 1⟩, ⟨1, 16⟩, ⟨9, 10⟩, ⟨4, 5⟩, ⟨3, 4⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨25, 49⟩⟩]⟩,
      ⟨⟨5, 16⟩, ⟨3, 8⟩, [
        ⟨⟨0, 1⟩, ⟨1, 64⟩, ⟨9, 10⟩, ⟨4, 5⟩, ⟨3, 4⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨5, 49⟩⟩]⟩,
      ⟨⟨3, 8⟩, ⟨1, 2⟩, []⟩,
      ⟨⟨1, 2⟩, ⟨1, 1⟩, []⟩]⟩]
theorem steps925N4_valid : checkCascade (makeIntervalBand 4 4) ⟨9, 25⟩ steps925N4 = true := by
  decide

def steps925N5 : List StepCert := [
    ⟨⟨5, 4⟩, ⟨0, 1⟩, none, [
      ⟨⟨0, 1⟩, ⟨1, 4⟩, [
        ⟨⟨0, 1⟩, ⟨3, 10⟩, ⟨7, 10⟩, ⟨37, 50⟩, ⟨3, 4⟩, ⟨1, 25⟩, ⟨0, 1⟩, ⟨2738, 65625⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 4⟩, ⟨3, 8⟩, [
        ⟨⟨0, 1⟩, ⟨2, 15⟩, ⟨7, 10⟩, ⟨37, 50⟩, ⟨3, 4⟩, ⟨1, 25⟩, ⟨0, 1⟩, ⟨2738, 65625⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨3, 8⟩, ⟨7, 16⟩, [
        ⟨⟨0, 1⟩, ⟨1, 20⟩, ⟨9, 10⟩, ⟨323, 400⟩, ⟨4, 5⟩, ⟨1, 25⟩, ⟨24, 125⟩, ⟨56047, 300000⟩, ⟨32, 71⟩⟩]⟩,
      ⟨⟨7, 16⟩, ⟨1, 2⟩, [
        ⟨⟨0, 1⟩, ⟨1, 120⟩, ⟨9, 10⟩, ⟨323, 400⟩, ⟨4, 5⟩, ⟨1, 25⟩, ⟨24, 125⟩, ⟨56047, 300000⟩, ⟨32, 561⟩⟩]⟩,
      ⟨⟨1, 2⟩, ⟨1, 1⟩, []⟩]⟩]
theorem steps925N5_valid : checkCascade (makeIntervalBand 5 5) ⟨9, 25⟩ steps925N5 = true := by
  decide

def steps925N6 : List StepCert := [
    ⟨⟨5, 4⟩, ⟨0, 1⟩, none, [
      ⟨⟨0, 1⟩, ⟨1, 4⟩, [
        ⟨⟨0, 1⟩, ⟨1, 3⟩, ⟨13, 20⟩, ⟨7, 10⟩, ⟨7, 10⟩, ⟨1, 25⟩, ⟨109, 750⟩, ⟨741, 5000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 4⟩, ⟨3, 8⟩, [
        ⟨⟨0, 1⟩, ⟨17, 96⟩, ⟨13, 20⟩, ⟨7, 10⟩, ⟨7, 10⟩, ⟨1, 25⟩, ⟨109, 750⟩, ⟨741, 5000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨3, 8⟩, ⟨7, 16⟩, [
        ⟨⟨0, 1⟩, ⟨19, 384⟩, ⟨17, 20⟩, ⟨13, 16⟩, ⟨4, 5⟩, ⟨2, 25⟩, ⟨0, 1⟩, ⟨169, 800⟩, ⟨1, 1⟩⟩,
        ⟨⟨19, 384⟩, ⟨19, 256⟩, ⟨29, 40⟩, ⟨299, 400⟩, ⟨3, 4⟩, ⟨3, 50⟩, ⟨0, 1⟩, ⟨916657, 9000000⟩, ⟨38, 53⟩⟩,
        ⟨⟨19, 256⟩, ⟨19, 192⟩, ⟨5, 8⟩, ⟨277, 400⟩, ⟨7, 10⟩, ⟨1, 25⟩, ⟨1, 60⟩, ⟨101729, 2000000⟩, ⟨38, 125⟩⟩]⟩,
      ⟨⟨7, 16⟩, ⟨29, 64⟩, [
        ⟨⟨0, 1⟩, ⟨23, 768⟩, ⟨9, 10⟩, ⟨161, 200⟩, ⟨4, 5⟩, ⟨3, 50⟩, ⟨24, 125⟩, ⟨698297, 2250000⟩, ⟨46, 61⟩⟩,
        ⟨⟨23, 768⟩, ⟨23, 384⟩, ⟨3, 4⟩, ⟨151, 200⟩, ⟨3, 4⟩, ⟨3, 50⟩, ⟨0, 1⟩, ⟨205209, 2000000⟩, ⟨46, 145⟩⟩]⟩,
      ⟨⟨29, 64⟩, ⟨15, 32⟩, [
        ⟨⟨0, 1⟩, ⟨77, 3072⟩, ⟨9, 10⟩, ⟨161, 200⟩, ⟨4, 5⟩, ⟨3, 50⟩, ⟨24, 125⟩, ⟨698297, 2250000⟩, ⟨154, 271⟩⟩,
        ⟨⟨77, 3072⟩, ⟨77, 1536⟩, ⟨17, 20⟩, ⟨13, 16⟩, ⟨4, 5⟩, ⟨2, 25⟩, ⟨0, 1⟩, ⟨169, 800⟩, ⟨154, 619⟩⟩]⟩,
      ⟨⟨15, 32⟩, ⟨1, 2⟩, [
        ⟨⟨0, 1⟩, ⟨31, 1536⟩, ⟨9, 10⟩, ⟨161, 200⟩, ⟨4, 5⟩, ⟨3, 50⟩, ⟨24, 125⟩, ⟨698297, 2250000⟩, ⟨62, 149⟩⟩,
        ⟨⟨31, 1536⟩, ⟨31, 1024⟩, ⟨9, 10⟩, ⟨161, 200⟩, ⟨4, 5⟩, ⟨3, 50⟩, ⟨24, 125⟩, ⟨698297, 2250000⟩, ⟨62, 329⟩⟩,
        ⟨⟨31, 1024⟩, ⟨31, 768⟩, ⟨9, 10⟩, ⟨161, 200⟩, ⟨4, 5⟩, ⟨3, 50⟩, ⟨24, 125⟩, ⟨698297, 2250000⟩, ⟨62, 689⟩⟩]⟩,
      ⟨⟨1, 2⟩, ⟨17, 32⟩, [
        ⟨⟨0, 1⟩, ⟨1, 48⟩, ⟨9, 10⟩, ⟨161, 200⟩, ⟨4, 5⟩, ⟨3, 50⟩, ⟨24, 125⟩, ⟨698297, 2250000⟩, ⟨2, 11⟩⟩]⟩,
      ⟨⟨17, 32⟩, ⟨9, 16⟩, [
        ⟨⟨0, 1⟩, ⟨1, 768⟩, ⟨9, 10⟩, ⟨161, 200⟩, ⟨4, 5⟩, ⟨3, 50⟩, ⟨24, 125⟩, ⟨698297, 2250000⟩, ⟨2, 203⟩⟩]⟩,
      ⟨⟨9, 16⟩, ⟨5, 8⟩, []⟩,
      ⟨⟨5, 8⟩, ⟨3, 4⟩, []⟩,
      ⟨⟨3, 4⟩, ⟨1, 1⟩, []⟩]⟩]
theorem steps925N6_valid : checkCascade (makeIntervalBand 6 6) ⟨9, 25⟩ steps925N6 = true := by
  decide

def steps925N7 : List StepCert := [
    ⟨⟨13, 10⟩, ⟨0, 1⟩, none, [
      ⟨⟨0, 1⟩, ⟨1, 4⟩, [
        ⟨⟨0, 1⟩, ⟨5, 14⟩, ⟨21, 40⟩, ⟨137, 200⟩, ⟨7, 10⟩, ⟨2, 25⟩, ⟨39, 125⟩, ⟨336133, 843750⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 4⟩, ⟨3, 8⟩, [
        ⟨⟨0, 1⟩, ⟨29, 140⟩, ⟨11, 20⟩, ⟨37, 50⟩, ⟨3, 4⟩, ⟨3, 25⟩, ⟨0, 1⟩, ⟨19166, 46875⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨3, 8⟩, ⟨7, 16⟩, [
        ⟨⟨0, 1⟩, ⟨37, 280⟩, ⟨11, 20⟩, ⟨37, 50⟩, ⟨3, 4⟩, ⟨3, 25⟩, ⟨0, 1⟩, ⟨19166, 46875⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨7, 16⟩, ⟨1, 2⟩, [
        ⟨⟨0, 1⟩, ⟨53, 1120⟩, ⟨31, 40⟩, ⟨317, 400⟩, ⟨4, 5⟩, ⟨1, 10⟩, ⟨123, 250⟩, ⟨1529983, 2160000⟩, ⟨1, 1⟩⟩,
        ⟨⟨53, 1120⟩, ⟨53, 560⟩, ⟨5, 8⟩, ⟨297, 400⟩, ⟨3, 4⟩, ⟨1, 10⟩, ⟨9, 40⟩, ⟨36869, 80000⟩, ⟨530, 907⟩⟩]⟩,
      ⟨⟨1, 2⟩, ⟨9, 16⟩, [
        ⟨⟨0, 1⟩, ⟨1, 35⟩, ⟨9, 10⟩, ⟨157, 200⟩, ⟨4, 5⟩, ⟨3, 50⟩, ⟨144, 125⟩, ⟨13783687, 13500000⟩, ⟨80, 127⟩⟩,
        ⟨⟨1, 35⟩, ⟨2, 35⟩, ⟨31, 40⟩, ⟨317, 400⟩, ⟨4, 5⟩, ⟨1, 10⟩, ⟨123, 250⟩, ⟨1529983, 2160000⟩, ⟨40, 151⟩⟩]⟩,
      ⟨⟨9, 16⟩, ⟨5, 8⟩, [
        ⟨⟨0, 1⟩, ⟨11, 560⟩, ⟨9, 10⟩, ⟨157, 200⟩, ⟨4, 5⟩, ⟨3, 50⟩, ⟨144, 125⟩, ⟨13783687, 13500000⟩, ⟨220, 1443⟩⟩]⟩,
      ⟨⟨5, 8⟩, ⟨3, 4⟩, []⟩,
      ⟨⟨3, 4⟩, ⟨1, 1⟩, []⟩]⟩]
theorem steps925N7_valid : checkCascade (makeIntervalBand 7 7) ⟨9, 25⟩ steps925N7 = true := by
  decide

def steps925N8 : List StepCert := [
    ⟨⟨13, 10⟩, ⟨0, 1⟩, none, [
      ⟨⟨0, 1⟩, ⟨1, 4⟩, [
        ⟨⟨0, 1⟩, ⟨3, 8⟩, ⟨1, 2⟩, ⟨137, 200⟩, ⟨7, 10⟩, ⟨1, 10⟩, ⟨13, 75⟩, ⟨9723, 25000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 4⟩, ⟨3, 8⟩, [
        ⟨⟨0, 1⟩, ⟨11, 48⟩, ⟨1, 2⟩, ⟨137, 200⟩, ⟨7, 10⟩, ⟨1, 10⟩, ⟨13, 75⟩, ⟨9723, 25000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨3, 8⟩, ⟨7, 16⟩, [
        ⟨⟨0, 1⟩, ⟨5, 32⟩, ⟨1, 2⟩, ⟨137, 200⟩, ⟨7, 10⟩, ⟨1, 10⟩, ⟨13, 75⟩, ⟨9723, 25000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨7, 16⟩, ⟨15, 32⟩, [
        ⟨⟨0, 1⟩, ⟨23, 192⟩, ⟨1, 2⟩, ⟨137, 200⟩, ⟨7, 10⟩, ⟨1, 10⟩, ⟨13, 75⟩, ⟨9723, 25000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨15, 32⟩, ⟨1, 2⟩, [
        ⟨⟨0, 1⟩, ⟨13, 256⟩, ⟨13, 20⟩, ⟨59, 80⟩, ⟨3, 4⟩, ⟨1, 10⟩, ⟨9, 25⟩, ⟨29039, 48000⟩, ⟨1, 1⟩⟩,
        ⟨⟨13, 256⟩, ⟨39, 512⟩, ⟨3, 5⟩, ⟨297, 400⟩, ⟨3, 4⟩, ⟨3, 25⟩, ⟨9, 100⟩, ⟨309627, 625000⟩, ⟨195, 262⟩⟩,
        ⟨⟨39, 512⟩, ⟨13, 128⟩, ⟨3, 5⟩, ⟨297, 400⟩, ⟨3, 4⟩, ⟨3, 25⟩, ⟨9, 100⟩, ⟨309627, 625000⟩, ⟨65, 218⟩⟩]⟩,
      ⟨⟨1, 2⟩, ⟨17, 32⟩, [
        ⟨⟨0, 1⟩, ⟨1, 48⟩, ⟨9, 10⟩, ⟨159, 200⟩, ⟨4, 5⟩, ⟨2, 25⟩, ⟨144, 125⟩, ⟨88854, 78125⟩, ⟨1, 1⟩⟩,
        ⟨⟨1, 48⟩, ⟨1, 24⟩, ⟨33, 40⟩, ⟨159, 200⟩, ⟨4, 5⟩, ⟨1, 10⟩, ⟨189, 250⟩, ⟨23547, 25000⟩, ⟨225, 242⟩⟩,
        ⟨⟨1, 24⟩, ⟨1, 16⟩, ⟨13, 20⟩, ⟨59, 80⟩, ⟨3, 4⟩, ⟨1, 10⟩, ⟨9, 25⟩, ⟨29039, 48000⟩, ⟨75, 146⟩⟩,
        ⟨⟨1, 16⟩, ⟨1, 12⟩, ⟨13, 20⟩, ⟨59, 80⟩, ⟨3, 4⟩, ⟨1, 10⟩, ⟨9, 25⟩, ⟨29039, 48000⟩, ⟨25, 114⟩⟩]⟩,
      ⟨⟨17, 32⟩, ⟨9, 16⟩, [
        ⟨⟨0, 1⟩, ⟨25, 768⟩, ⟨9, 10⟩, ⟨159, 200⟩, ⟨4, 5⟩, ⟨2, 25⟩, ⟨144, 125⟩, ⟨88854, 78125⟩, ⟨625, 694⟩⟩,
        ⟨⟨25, 768⟩, ⟨25, 512⟩, ⟨33, 40⟩, ⟨159, 200⟩, ⟨4, 5⟩, ⟨1, 10⟩, ⟨189, 250⟩, ⟨23547, 25000⟩, ⟨1875, 5414⟩⟩,
        ⟨⟨25, 512⟩, ⟨25, 384⟩, ⟨3, 4⟩, ⟨319, 400⟩, ⟨4, 5⟩, ⟨3, 25⟩, ⟨9, 25⟩, ⟨70376777, 90000000⟩, ⟨625, 4026⟩⟩]⟩,
      ⟨⟨9, 16⟩, ⟨19, 32⟩, [
        ⟨⟨0, 1⟩, ⟨3, 128⟩, ⟨9, 10⟩, ⟨159, 200⟩, ⟨4, 5⟩, ⟨2, 25⟩, ⟨144, 125⟩, ⟨88854, 78125⟩, ⟨75, 146⟩⟩,
        ⟨⟨3, 128⟩, ⟨3, 64⟩, ⟨9, 10⟩, ⟨159, 200⟩, ⟨4, 5⟩, ⟨2, 25⟩, ⟨144, 125⟩, ⟨88854, 78125⟩, ⟨25, 114⟩⟩]⟩,
      ⟨⟨19, 32⟩, ⟨5, 8⟩, [
        ⟨⟨0, 1⟩, ⟨11, 384⟩, ⟨9, 10⟩, ⟨159, 200⟩, ⟨4, 5⟩, ⟨2, 25⟩, ⟨144, 125⟩, ⟨88854, 78125⟩, ⟨275, 1058⟩⟩]⟩,
      ⟨⟨5, 8⟩, ⟨3, 4⟩, [
        ⟨⟨0, 1⟩, ⟨1, 96⟩, ⟨9, 10⟩, ⟨159, 200⟩, ⟨4, 5⟩, ⟨2, 25⟩, ⟨144, 125⟩, ⟨88854, 78125⟩, ⟨5, 62⟩⟩]⟩,
      ⟨⟨3, 4⟩, ⟨1, 1⟩, []⟩]⟩]
theorem steps925N8_valid : checkCascade (makeIntervalBand 8 8) ⟨9, 25⟩ steps925N8 = true := by
  decide

def steps925N9To11 : List StepCert := [
    ⟨⟨7, 5⟩, ⟨-3, 50⟩, none, [
      ⟨⟨0, 1⟩, ⟨1, 8⟩, [
        ⟨⟨0, 1⟩, ⟨9, 22⟩, ⟨3, 20⟩, ⟨121, 200⟩, ⟨13, 20⟩, ⟨4, 25⟩, ⟨57, 250⟩, ⟨22366421, 29250000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 8⟩, ⟨1, 4⟩, [
        ⟨⟨0, 1⟩, ⟨269, 792⟩, ⟨7, 40⟩, ⟨123, 200⟩, ⟨13, 20⟩, ⟨4, 25⟩, ⟨179, 2000⟩, ⟨2021261, 3250000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 4⟩, ⟨3, 8⟩, [
        ⟨⟨0, 1⟩, ⟨107, 396⟩, ⟨1, 4⟩, ⟨31, 50⟩, ⟨13, 20⟩, ⟨7, 50⟩, ⟨1, 4⟩, ⟨1551583, 2437500⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨3, 8⟩, ⟨7, 16⟩, [
        ⟨⟨0, 1⟩, ⟨53, 264⟩, ⟨13, 40⟩, ⟨249, 400⟩, ⟨13, 20⟩, ⟨3, 25⟩, ⟨767, 2000⟩, ⟨4155283, 6500000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨7, 16⟩, ⟨1, 2⟩, [
        ⟨⟨0, 1⟩, ⟨263, 1584⟩, ⟨17, 40⟩, ⟨17, 25⟩, ⟨7, 10⟩, ⟨7, 50⟩, ⟨203, 2400⟩, ⟨1164601, 1828125⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 2⟩, ⟨9, 16⟩, [
        ⟨⟨0, 1⟩, ⟨13, 99⟩, ⟨9, 20⟩, ⟨69, 100⟩, ⟨7, 10⟩, ⟨7, 50⟩, ⟨13, 250⟩, ⟨926893, 1625000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨9, 16⟩, ⟨5, 8⟩, [
        ⟨⟨0, 1⟩, ⟨17, 352⟩, ⟨27, 40⟩, ⟨297, 400⟩, ⟨3, 4⟩, ⟨3, 25⟩, ⟨1893, 4000⟩, ⟨1378443, 1625000⟩, ⟨1, 1⟩⟩,
        ⟨⟨17, 352⟩, ⟨17, 176⟩, ⟨21, 40⟩, ⟨277, 400⟩, ⟨7, 10⟩, ⟨3, 25⟩, ⟨1167, 4000⟩, ⟨2068341, 3250000⟩, ⟨489600, 898291⟩⟩]⟩,
      ⟨⟨5, 8⟩, ⟨11, 16⟩, [
        ⟨⟨0, 1⟩, ⟨49, 1584⟩, ⟨9, 10⟩, ⟨41, 50⟩, ⟨4, 5⟩, ⟨3, 25⟩, ⟨114, 125⟩, ⟨20592, 15625⟩, ⟨6272000, 9109731⟩⟩,
        ⟨⟨49, 1584⟩, ⟨49, 792⟩, ⟨3, 4⟩, ⟨297, 400⟩, ⟨3, 4⟩, ⟨1, 10⟩, ⟨27, 40⟩, ⟨935253, 1040000⟩, ⟨28224000, 103939579⟩⟩]⟩,
      ⟨⟨11, 16⟩, ⟨3, 4⟩, [
        ⟨⟨0, 1⟩, ⟨43, 1584⟩, ⟨9, 10⟩, ⟨41, 50⟩, ⟨4, 5⟩, ⟨3, 25⟩, ⟨87, 125⟩, ⟨230571, 203125⟩, ⟨1720000, 8126049⟩⟩]⟩,
      ⟨⟨3, 4⟩, ⟨1, 1⟩, []⟩]⟩]
theorem steps925N9To11_valid : checkCascade (makeIntervalBand 9 11) ⟨9, 25⟩ steps925N9To11 = true := by
  decide

def steps925N12To15 : List StepCert := [
    ⟨⟨27, 20⟩, ⟨-3, 50⟩, (some ⟨21, 500⟩), [
      ⟨⟨0, 1⟩, ⟨1, 4⟩, [
        ⟨⟨567, 4000⟩, ⟨13, 30⟩, ⟨1, 4⟩, ⟨5, 8⟩, ⟨13, 20⟩, ⟨4, 25⟩, ⟨9, 50⟩, ⟨127, 170⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 4⟩, ⟨3, 8⟩, [
        ⟨⟨2043, 16000⟩, ⟨233, 780⟩, ⟨7, 20⟩, ⟨51, 80⟩, ⟨13, 20⟩, ⟨7, 50⟩, ⟨63, 500⟩, ⟨157689, 272000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨3, 8⟩, ⟨1, 2⟩, [
        ⟨⟨113, 1000⟩, ⟨361, 1560⟩, ⟨3, 8⟩, ⟨129, 200⟩, ⟨13, 20⟩, ⟨7, 50⟩, ⟨0, 1⟩, ⟨815409, 1700000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 2⟩, ⟨17, 32⟩, [
        ⟨⟨27963, 256000⟩, ⟨32, 195⟩, ⟨9, 20⟩, ⟨259, 400⟩, ⟨13, 20⟩, ⟨3, 25⟩, ⟨0, 1⟩, ⟨603729, 1700000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨17, 32⟩, ⟨9, 16⟩, [
        ⟨⟨6747, 64000⟩, ⟨919, 6240⟩, ⟨9, 20⟩, ⟨259, 400⟩, ⟨13, 20⟩, ⟨3, 25⟩, ⟨0, 1⟩, ⟨603729, 1700000⟩, ⟨33429440, 37307087⟩⟩]⟩,
      ⟨⟨9, 16⟩, ⟨19, 32⟩, [
        ⟨⟨26003, 256000⟩, ⟨407, 3120⟩, ⟨1, 2⟩, ⟨257, 400⟩, ⟨13, 20⟩, ⟨1, 10⟩, ⟨9, 100⟩, ⟨858821, 2448000⟩, ⟨46125280, 98553199⟩⟩]⟩,
      ⟨⟨19, 32⟩, ⟨39, 64⟩, [
        ⟨⟨102027, 1024000⟩, ⟨709, 6240⟩, ⟨21, 40⟩, ⟨13, 20⟩, ⟨13, 20⟩, ⟨1, 10⟩, ⟨1053, 8000⟩, ⟨9919, 27200⟩, ⟨178735040, 1005008189⟩⟩]⟩,
      ⟨⟨39, 64⟩, ⟨5, 8⟩, [
        ⟨⟨1563, 16000⟩, ⟨101, 960⟩, ⟨21, 40⟩, ⟨13, 20⟩, ⟨13, 20⟩, ⟨1, 10⟩, ⟨1377, 16000⟩, ⟨17651, 54400⟩, ⟨600704, 6872837⟩⟩]⟩,
      ⟨⟨5, 8⟩, ⟨81, 128⟩, [
        ⟨⟨396123, 4096000⟩, ⟨151, 1560⟩, ⟨11, 20⟩, ⟨263, 400⟩, ⟨13, 20⟩, ⟨1, 10⟩, ⟨171, 1000⟩, ⟨110209, 272000⟩, ⟨217648, 241485295⟩⟩]⟩,
      ⟨⟨81, 128⟩, ⟨41, 64⟩, []⟩,
      ⟨⟨41, 64⟩, ⟨21, 32⟩, []⟩,
      ⟨⟨21, 32⟩, ⟨11, 16⟩, []⟩,
      ⟨⟨11, 16⟩, ⟨3, 4⟩, []⟩,
      ⟨⟨3, 4⟩, ⟨1, 1⟩, []⟩]⟩,
    ⟨⟨29, 20⟩, ⟨-3, 25⟩, none, [
      ⟨⟨0, 1⟩, ⟨1, 8⟩, [
        ⟨⟨0, 1⟩, ⟨10757, 64000⟩, ⟨3, 20⟩, ⟨59, 100⟩, ⟨13, 20⟩, ⟨4, 25⟩, ⟨111, 125⟩, ⟨69473, 53125⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 8⟩, ⟨1, 4⟩, [
        ⟨⟨0, 1⟩, ⟨9937, 64000⟩, ⟨3, 20⟩, ⟨49, 80⟩, ⟨13, 20⟩, ⟨9, 50⟩, ⟨147, 500⟩, ⟨265041, 272000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 4⟩, ⟨3, 8⟩, [
        ⟨⟨0, 1⟩, ⟨9077, 64000⟩, ⟨11, 40⟩, ⟨61, 100⟩, ⟨13, 20⟩, ⟨7, 50⟩, ⟨19, 40⟩, ⟨1116937, 1275000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨3, 8⟩, ⟨1, 2⟩, [
        ⟨⟨0, 1⟩, ⟨8177, 64000⟩, ⟨13, 40⟩, ⟨251, 400⟩, ⟨13, 20⟩, ⟨7, 50⟩, ⟨16, 125⟩, ⟨11568847, 20400000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 2⟩, ⟨5, 8⟩, [
        ⟨⟨0, 1⟩, ⟨7237, 64000⟩, ⟨19, 40⟩, ⟨253, 400⟩, ⟨13, 20⟩, ⟨1, 10⟩, ⟨293, 1000⟩, ⟨1244081, 2448000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨5, 8⟩, ⟨11, 16⟩, [
        ⟨⟨0, 1⟩, ⟨151, 1560⟩, ⟨11, 20⟩, ⟨263, 400⟩, ⟨13, 20⟩, ⟨1, 10⟩, ⟨0, 1⟩, ⟨69169, 272000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨11, 16⟩, ⟨3, 4⟩, [
        ⟨⟨0, 1⟩, ⟨197, 3120⟩, ⟨5, 8⟩, ⟨33, 50⟩, ⟨13, 20⟩, ⟨2, 25⟩, ⟨0, 1⟩, ⟨8712, 53125⟩, ⟨24625, 30349⟩⟩]⟩,
      ⟨⟨3, 4⟩, ⟨7, 8⟩, [
        ⟨⟨0, 1⟩, ⟨23, 780⟩, ⟨9, 10⟩, ⟨149, 200⟩, ⟨7, 10⟩, ⟨2, 25⟩, ⟨11, 125⟩, ⟨30451, 106250⟩, ⟨184000, 677437⟩⟩]⟩,
      ⟨⟨7, 8⟩, ⟨1, 1⟩, []⟩]⟩]
theorem steps925N12To15_valid : checkCascade (makeIntervalBand 12 15) ⟨9, 25⟩ steps925N12To15 = true := by
  decide

def steps925N16To23 : List StepCert := [
    ⟨⟨27, 20⟩, ⟨-3, 50⟩, (some ⟨47, 1000⟩), [
      ⟨⟨0, 1⟩, ⟨1, 8⟩, [
        ⟨⟨2803, 16000⟩, ⟨21, 46⟩, ⟨1, 8⟩, ⟨113, 200⟩, ⟨3, 5⟩, ⟨4, 25⟩, ⟨19, 100⟩, ⟨6377167, 9375000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 8⟩, ⟨1, 4⟩, [
        ⟨⟨647, 4000⟩, ⟨1511, 3864⟩, ⟨3, 20⟩, ⟨229, 400⟩, ⟨3, 5⟩, ⟨4, 25⟩, ⟨51, 1000⟩, ⟨5264447, 9375000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 4⟩, ⟨3, 8⟩, [
        ⟨⟨2363, 16000⟩, ⟨629, 1932⟩, ⟨9, 40⟩, ⟨231, 400⟩, ⟨3, 5⟩, ⟨7, 50⟩, ⟨201, 1000⟩, ⟨29291949, 50000000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨3, 8⟩, ⟨1, 2⟩, [
        ⟨⟨133, 1000⟩, ⟨335, 1288⟩, ⟨1, 4⟩, ⟨117, 200⟩, ⟨3, 5⟩, ⟨7, 50⟩, ⟨7, 200⟩, ⟨5545001, 12500000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 2⟩, ⟨17, 32⟩, [
        ⟨⟨33083, 256000⟩, ⟨94, 483⟩, ⟨3, 10⟩, ⟨29, 50⟩, ⟨3, 5⟩, ⟨3, 25⟩, ⟨0, 1⟩, ⟨1413797, 3515625⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨17, 32⟩, ⟨35, 64⟩, [
        ⟨⟨130387, 1024000⟩, ⟨2755, 15456⟩, ⟨13, 40⟩, ⟨59, 100⟩, ⟨3, 5⟩, ⟨3, 25⟩, ⟨463, 8000⟩, ⟨9017173, 25000000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨35, 64⟩, ⟨9, 16⟩, [
        ⟨⟨8027, 64000⟩, ⟨751, 4416⟩, ⟨13, 40⟩, ⟨59, 100⟩, ⟨3, 5⟩, ⟨3, 25⟩, ⟨269, 16000⟩, ⟨16145471, 50000000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨9, 16⟩, ⟨73, 128⟩, [
        ⟨⟨509803, 4096000⟩, ⟨417, 2576⟩, ⟨13, 40⟩, ⟨59, 100⟩, ⟨3, 5⟩, ⟨3, 25⟩, ⟨0, 1⟩, ⟨240189, 781250⟩, ⟨11843384160, 12798212387⟩⟩]⟩,
      ⟨⟨73, 128⟩, ⟨37, 64⟩, [
        ⟨⟨126467, 1024000⟩, ⟨9755, 61824⟩, ⟨13, 40⟩, ⟨59, 100⟩, ⟨3, 5⟩, ⟨3, 25⟩, ⟨0, 1⟩, ⟨240189, 781250⟩, ⟨21704241920, 27920369499⟩⟩]⟩,
      ⟨⟨37, 64⟩, ⟨19, 32⟩, [
        ⟨⟨31123, 256000⟩, ⟨4751, 30912⟩, ⟨13, 40⟩, ⟨59, 100⟩, ⟨3, 5⟩, ⟨3, 25⟩, ⟨0, 1⟩, ⟨240189, 781250⟩, ⟨2541818240, 3695294079⟩⟩]⟩,
      ⟨⟨19, 32⟩, ⟨39, 64⟩, [
        ⟨⟨122507, 1024000⟩, ⟨2249, 15456⟩, ⟨3, 8⟩, ⟨117, 200⟩, ⟨3, 5⟩, ⟨1, 10⟩, ⟨267, 1600⟩, ⟨363423, 1000000⟩, ⟨4095078080, 8545353873⟩⟩]⟩,
      ⟨⟨39, 64⟩, ⟨5, 8⟩, [
        ⟨⟨1883, 16000⟩, ⟨1415, 10304⟩, ⟨1, 2⟩, ⟨129, 200⟩, ⟨13, 20⟩, ⟨3, 25⟩, ⟨0, 1⟩, ⟨2956183, 6250000⟩, ⟨19425408, 60597113⟩⟩]⟩,
      ⟨⟨5, 8⟩, ⟨41, 64⟩, [
        ⟨⟨118507, 1024000⟩, ⟨499, 3864⟩, ⟨21, 40⟩, ⟨261, 400⟩, ⟨13, 20⟩, ⟨3, 25⟩, ⟨81, 2000⟩, ⟨5166099, 12500000⟩, ⟨106129904, 542057691⟩⟩]⟩,
      ⟨⟨41, 64⟩, ⟨83, 128⟩, [
        ⟨⟨470003, 4096000⟩, ⟨3739, 30912⟩, ⟨1, 2⟩, ⟨129, 200⟩, ⟨13, 20⟩, ⟨3, 25⟩, ⟨0, 1⟩, ⟨2956183, 6250000⟩, ⟨7862112640, 97258821483⟩⟩]⟩,
      ⟨⟨83, 128⟩, ⟨21, 32⟩, [
        ⟨⟨29123, 256000⟩, ⟨7225, 61824⟩, ⟨1, 2⟩, ⟨129, 200⟩, ⟨13, 20⟩, ⟨3, 25⟩, ⟨0, 1⟩, ⟨2956183, 6250000⟩, ⟨490996480, 12726898681⟩⟩]⟩,
      ⟨⟨21, 32⟩, ⟨85, 128⟩, []⟩,
      ⟨⟨85, 128⟩, ⟨43, 64⟩, []⟩,
      ⟨⟨43, 64⟩, ⟨11, 16⟩, []⟩,
      ⟨⟨11, 16⟩, ⟨3, 4⟩, []⟩,
      ⟨⟨3, 4⟩, ⟨1, 1⟩, []⟩]⟩,
    ⟨⟨29, 20⟩, ⟨-3, 25⟩, none, [
      ⟨⟨0, 1⟩, ⟨1, 16⟩, [
        ⟨⟨0, 1⟩, ⟨48133, 256000⟩, ⟨1, 10⟩, ⟨241, 400⟩, ⟨13, 20⟩, ⟨1, 5⟩, ⟨271, 500⟩, ⟨2083823, 1500000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 16⟩, ⟨1, 8⟩, [
        ⟨⟨0, 1⟩, ⟨46513, 256000⟩, ⟨1, 5⟩, ⟨59, 100⟩, ⟨13, 20⟩, ⟨4, 25⟩, ⟨116, 125⟩, ⟨5084062, 3515625⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 8⟩, ⟨1, 4⟩, [
        ⟨⟨0, 1⟩, ⟨11217, 64000⟩, ⟨9, 40⟩, ⟨3, 5⟩, ⟨13, 20⟩, ⟨4, 25⟩, ⟨393, 500⟩, ⟨161611, 125000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 4⟩, ⟨3, 8⟩, [
        ⟨⟨0, 1⟩, ⟨10357, 64000⟩, ⟨9, 40⟩, ⟨249, 400⟩, ⟨13, 20⟩, ⟨9, 50⟩, ⟨33, 200⟩, ⟨46092621, 50000000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨3, 8⟩, ⟨1, 2⟩, [
        ⟨⟨0, 1⟩, ⟨9457, 64000⟩, ⟨13, 40⟩, ⟨127, 200⟩, ⟨13, 20⟩, ⟨4, 25⟩, ⟨16, 125⟩, ⟨879934, 1171875⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 2⟩, ⟨5, 8⟩, [
        ⟨⟨0, 1⟩, ⟨8517, 64000⟩, ⟨17, 40⟩, ⟨129, 200⟩, ⟨13, 20⟩, ⟨7, 50⟩, ⟨19, 1000⟩, ⟨6469969, 12500000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨5, 8⟩, ⟨11, 16⟩, [
        ⟨⟨0, 1⟩, ⟨30133, 256000⟩, ⟨21, 40⟩, ⟨261, 400⟩, ⟨13, 20⟩, ⟨3, 25⟩, ⟨0, 1⟩, ⟨4700349, 12500000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨11, 16⟩, ⟨3, 4⟩, [
        ⟨⟨0, 1⟩, ⟨745, 15456⟩, ⟨33, 40⟩, ⟨29, 40⟩, ⟨7, 10⟩, ⟨1, 10⟩, ⟨13, 80⟩, ⟨28313, 60000⟩, ⟨1, 1⟩⟩,
        ⟨⟨745, 15456⟩, ⟨745, 7728⟩, ⟨5, 8⟩, ⟨53, 80⟩, ⟨13, 20⟩, ⟨1, 10⟩, ⟨0, 1⟩, ⟨64607, 240000⟩, ⟨9778125, 14325901⟩⟩]⟩,
      ⟨⟨3, 4⟩, ⟨25, 32⟩, [
        ⟨⟨0, 1⟩, ⟨41, 1288⟩, ⟨7, 8⟩, ⟨37, 50⟩, ⟨7, 10⟩, ⟨1, 10⟩, ⟨0, 1⟩, ⟨31487, 93750⟩, ⟨1049600, 1067187⟩⟩,
        ⟨⟨41, 1288⟩, ⟨41, 644⟩, ⟨7, 10⟩, ⟨53, 80⟩, ⟨13, 20⟩, ⟨2, 25⟩, ⟨0, 1⟩, ⟨1959163, 9000000⟩, ⟨11020800, 32382127⟩⟩]⟩,
      ⟨⟨25, 32⟩, ⟨13, 16⟩, [
        ⟨⟨0, 1⟩, ⟨731, 15456⟩, ⟨3, 4⟩, ⟨271, 400⟩, ⟨13, 20⟩, ⟨2, 25⟩, ⟨0, 1⟩, ⟨1689143, 9375000⟩, ⟨4678400, 8139323⟩⟩]⟩,
      ⟨⟨13, 16⟩, ⟨7, 8⟩, [
        ⟨⟨0, 1⟩, ⟨239, 7728⟩, ⟨9, 10⟩, ⟨299, 400⟩, ⟨7, 10⟩, ⟨1, 10⟩, ⟨0, 1⟩, ⟨2056223, 6000000⟩, ⟨9560000, 30066719⟩⟩]⟩,
      ⟨⟨7, 8⟩, ⟨1, 1⟩, []⟩]⟩]
theorem steps925N16To23_valid : checkCascade (makeIntervalBand 16 23) ⟨9, 25⟩ steps925N16To23 = true := by
  decide

def steps925N24To31 : List StepCert := [
    ⟨⟨27, 20⟩, ⟨-3, 50⟩, (some ⟨6, 125⟩), [
      ⟨⟨0, 1⟩, ⟨1, 8⟩, [
        ⟨⟨2867, 16000⟩, ⟨29, 62⟩, ⟨1, 10⟩, ⟨57, 100⟩, ⟨3, 5⟩, ⟨9, 50⟩, ⟨4, 125⟩, ⟨2884313, 4125000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 8⟩, ⟨1, 4⟩, [
        ⟨⟨663, 4000⟩, ⟨2899, 7192⟩, ⟨7, 40⟩, ⟨23, 40⟩, ⟨3, 5⟩, ⟨4, 25⟩, ⟨409, 2000⟩, ⟨714953, 990000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 4⟩, ⟨3, 8⟩, [
        ⟨⟨2427, 16000⟩, ⟨1217, 3596⟩, ⟨1, 5⟩, ⟨233, 400⟩, ⟨3, 5⟩, ⟨4, 25⟩, ⟨13, 250⟩, ⟨917042, 1546875⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨3, 8⟩, ⟨1, 2⟩, [
        ⟨⟨137, 1000⟩, ⟨1969, 7192⟩, ⟨1, 4⟩, ⟨231, 400⟩, ⟨3, 5⟩, ⟨7, 50⟩, ⟨7, 200⟩, ⟨35973253, 66000000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 2⟩, ⟨9, 16⟩, [
        ⟨⟨8283, 64000⟩, ⟨188, 899⟩, ⟨3, 10⟩, ⟨119, 200⟩, ⟨3, 5⟩, ⟨7, 50⟩, ⟨0, 1⟩, ⟨21510559, 49500000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨9, 16⟩, ⟨37, 64⟩, [
        ⟨⟨130563, 1024000⟩, ⟨2543, 14384⟩, ⟨7, 20⟩, ⟨59, 100⟩, ⟨3, 5⟩, ⟨3, 25⟩, ⟨227, 2000⟩, ⟨3469489, 8250000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨37, 64⟩, ⟨19, 32⟩, [
        ⟨⟨32147, 256000⟩, ⟨9707, 57536⟩, ⟨7, 20⟩, ⟨59, 100⟩, ⟨3, 5⟩, ⟨3, 25⟩, ⟨23, 320⟩, ⟨12587581, 33000000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨19, 32⟩, ⟨77, 128⟩, [
        ⟨⟨510387, 4096000⟩, ⟨4621, 28768⟩, ⟨7, 20⟩, ⟨59, 100⟩, ⟨3, 5⟩, ⟨3, 25⟩, ⟨121, 4000⟩, ⟨539812, 1546875⟩, ⟨42448027840, 45397886441⟩⟩]⟩,
      ⟨⟨77, 128⟩, ⟨39, 64⟩, [
        ⟨⟨126603, 1024000⟩, ⟨18019, 115072⟩, ⟨7, 20⟩, ⟨59, 100⟩, ⟨3, 5⟩, ⟨3, 25⟩, ⟨151, 16000⟩, ⟨539812, 1546875⟩, ⟨38829955840, 49652421487⟩⟩]⟩,
      ⟨⟨39, 64⟩, ⟨5, 8⟩, [
        ⟨⟨1947, 16000⟩, ⟨8777, 57536⟩, ⟨7, 20⟩, ⟨59, 100⟩, ⟨3, 5⟩, ⟨3, 25⟩, ⟨0, 1⟩, ⟨539812, 1546875⟩, ⟨56818816, 82179417⟩⟩]⟩,
      ⟨⟨5, 8⟩, ⟨41, 64⟩, [
        ⟨⟨122603, 1024000⟩, ⟨1039, 7192⟩, ⟨3, 8⟩, ⟨239, 400⟩, ⟨3, 5⟩, ⟨3, 25⟩, ⟨33, 400⟩, ⟨2197001, 5500000⟩, ⟨364350448, 763142267⟩⟩]⟩,
      ⟨⟨41, 64⟩, ⟨21, 32⟩, [
        ⟨⟨30147, 256000⟩, ⟨7847, 57536⟩, ⟨3, 8⟩, ⟨239, 400⟩, ⟨3, 5⟩, ⟨3, 25⟩, ⟨129, 3200⟩, ⟨7916129, 22000000⟩, ⟨2742942080, 8684328091⟩⟩]⟩,
      ⟨⟨21, 32⟩, ⟨85, 128⟩, [
        ⟨⟨478307, 4096000⟩, ⟨3691, 28768⟩, ⟨17, 40⟩, ⟨237, 400⟩, ⟨3, 5⟩, ⟨1, 10⟩, ⟨427, 1600⟩, ⟨112933, 240000⟩, ⟨2716800448, 15840084531⟩⟩]⟩,
      ⟨⟨85, 128⟩, ⟨43, 64⟩, [
        ⟨⟨118563, 1024000⟩, ⟨14299, 115072⟩, ⟨17, 40⟩, ⟨237, 400⟩, ⟨3, 5⟩, ⟨1, 10⟩, ⟨7847, 32000⟩, ⟨216101, 480000⟩, ⟨1997788928, 16677663859⟩⟩]⟩,
      ⟨⟨43, 64⟩, ⟨87, 128⟩, [
        ⟨⟨470187, 4096000⟩, ⟨6917, 57536⟩, ⟨17, 40⟩, ⟨237, 400⟩, ⟨3, 5⟩, ⟨1, 10⟩, ⟨3577, 16000⟩, ⟨806, 1875⟩, ⟨12793527680, 175135881497⟩⟩]⟩,
      ⟨⟨87, 128⟩, ⟨11, 16⟩, [
        ⟨⟨7283, 64000⟩, ⟨461, 3968⟩, ⟨19, 40⟩, ⟨261, 400⟩, ⟨13, 20⟩, ⟨7, 50⟩, ⟨0, 1⟩, ⟨11497311, 22000000⟩, ⟨175466240, 5733706197⟩⟩]⟩,
      ⟨⟨11, 16⟩, ⟨89, 128⟩, []⟩,
      ⟨⟨89, 128⟩, ⟨45, 64⟩, []⟩,
      ⟨⟨45, 64⟩, ⟨23, 32⟩, []⟩,
      ⟨⟨23, 32⟩, ⟨3, 4⟩, []⟩,
      ⟨⟨3, 4⟩, ⟨7, 8⟩, []⟩,
      ⟨⟨7, 8⟩, ⟨1, 1⟩, []⟩]⟩,
    ⟨⟨29, 20⟩, ⟨-3, 25⟩, (some ⟨1, 1000⟩), [
      ⟨⟨0, 1⟩, ⟨1, 16⟩, [
        ⟨⟨169, 96000⟩, ⟨49157, 256000⟩, ⟨1, 20⟩, ⟨213, 400⟩, ⟨3, 5⟩, ⟨4, 25⟩, ⟨239, 250⟩, ⟨697469, 515625⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 16⟩, ⟨1, 8⟩, [
        ⟨⟨0, 1⟩, ⟨47537, 256000⟩, ⟨7, 40⟩, ⟨239, 400⟩, ⟨13, 20⟩, ⟨9, 50⟩, ⟨1519, 2000⟩, ⟨32141959, 22000000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 8⟩, ⟨1, 4⟩, [
        ⟨⟨0, 1⟩, ⟨11473, 64000⟩, ⟨3, 20⟩, ⟨49, 80⟩, ⟨13, 20⟩, ⟨1, 5⟩, ⟨147, 500⟩, ⟨970157, 792000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 4⟩, ⟨3, 8⟩, [
        ⟨⟨0, 1⟩, ⟨10613, 64000⟩, ⟨1, 5⟩, ⟨253, 400⟩, ⟨13, 20⟩, ⟨1, 5⟩, ⟨1, 100⟩, ⟨2002879, 1980000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨3, 8⟩, ⟨1, 2⟩, [
        ⟨⟨0, 1⟩, ⟨9713, 64000⟩, ⟨9, 40⟩, ⟨57, 100⟩, ⟨3, 5⟩, ⟨7, 50⟩, ⟨339, 1000⟩, ⟨493117, 687500⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 2⟩, ⟨5, 8⟩, [
        ⟨⟨0, 1⟩, ⟨8773, 64000⟩, ⟨13, 40⟩, ⟨29, 50⟩, ⟨3, 5⟩, ⟨3, 25⟩, ⟨143, 500⟩, ⟨1179829, 2062500⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨5, 8⟩, ⟨11, 16⟩, [
        ⟨⟨0, 1⟩, ⟨31157, 256000⟩, ⟨17, 40⟩, ⟨237, 400⟩, ⟨3, 5⟩, ⟨1, 10⟩, ⟨161, 1000⟩, ⟨89063, 240000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨11, 16⟩, ⟨3, 4⟩, [
        ⟨⟨0, 1⟩, ⟨1613, 28768⟩, ⟨13, 20⟩, ⟨33, 50⟩, ⟨13, 20⟩, ⟨1, 10⟩, ⟨91, 1000⟩, ⟨59117, 165000⟩, ⟨1, 1⟩⟩,
        ⟨⟨1613, 28768⟩, ⟨8065, 115072⟩, ⟨13, 20⟩, ⟨33, 50⟩, ⟨13, 20⟩, ⟨1, 10⟩, ⟨91, 1000⟩, ⟨59117, 165000⟩, ⟨1, 1⟩⟩,
        ⟨⟨8065, 115072⟩, ⟨4839, 57536⟩, ⟨23, 40⟩, ⟨33, 50⟩, ⟨13, 20⟩, ⟨3, 25⟩, ⟨0, 1⟩, ⟨6138, 15625⟩, ⟨87706875, 141481363⟩⟩,
        ⟨⟨4839, 57536⟩, ⟨1613, 14384⟩, ⟨1, 2⟩, ⟨119, 200⟩, ⟨3, 5⟩, ⟨2, 25⟩, ⟨1, 5⟩, ⟨1020241, 3093750⟩, ⟨29235625, 84350369⟩⟩]⟩,
      ⟨⟨3, 4⟩, ⟨25, 32⟩, [
        ⟨⟨0, 1⟩, ⟨287, 7192⟩, ⟨7, 8⟩, ⟨73, 100⟩, ⟨7, 10⟩, ⟨1, 10⟩, ⟨0, 1⟩, ⟨96667, 247500⟩, ⟨1, 1⟩⟩,
        ⟨⟨287, 7192⟩, ⟨287, 3596⟩, ⟨11, 20⟩, ⟨61, 100⟩, ⟨3, 5⟩, ⟨2, 25⟩, ⟨11, 125⟩, ⟨358577, 1546875⟩, ⟨15219200, 29500131⟩⟩]⟩,
      ⟨⟨25, 32⟩, ⟨13, 16⟩, [
        ⟨⟨0, 1⟩, ⟨1831, 57536⟩, ⟨9, 10⟩, ⟨59, 80⟩, ⟨7, 10⟩, ⟨1, 10⟩, ⟨0, 1⟩, ⟨107911, 316800⟩, ⟨1, 1⟩⟩,
        ⟨⟨1831, 57536⟩, ⟨5493, 115072⟩, ⟨31, 40⟩, ⟨27, 40⟩, ⟨13, 20⟩, ⟨2, 25⟩, ⟨377, 4000⟩, ⟨178963, 660000⟩, ⟨169916800, 466486351⟩⟩,
        ⟨⟨5493, 115072⟩, ⟨1831, 28768⟩, ⟨7, 10⟩, ⟨27, 40⟩, ⟨13, 20⟩, ⟨1, 10⟩, ⟨0, 1⟩, ⟨2511, 8800⟩, ⟨84958400, 545585551⟩⟩]⟩,
      ⟨⟨13, 16⟩, ⟨27, 32⟩, [
        ⟨⟨0, 1⟩, ⟨683, 28768⟩, ⟨9, 10⟩, ⟨59, 80⟩, ⟨7, 10⟩, ⟨1, 10⟩, ⟨0, 1⟩, ⟨107911, 316800⟩, ⟨437120000, 691546967⟩⟩,
        ⟨⟨683, 28768⟩, ⟨2049, 57536⟩, ⟨9, 10⟩, ⟨59, 80⟩, ⟨7, 10⟩, ⟨1, 10⟩, ⟨0, 1⟩, ⟨107911, 316800⟩, ⟨6338240000, 25955982043⟩⟩,
        ⟨⟨2049, 57536⟩, ⟨683, 14384⟩, ⟨4, 5⟩, ⟨273, 400⟩, ⟨13, 20⟩, ⟨2, 25⟩, ⟨1, 250⟩, ⟨785633, 4125000⟩, ⟨3169120000, 28906542043⟩⟩]⟩,
      ⟨⟨27, 32⟩, ⟨7, 8⟩, [
        ⟨⟨0, 1⟩, ⟨901, 28768⟩, ⟨9, 10⟩, ⟨69, 100⟩, ⟨13, 20⟩, ⟨3, 50⟩, ⟨123, 500⟩, ⟨465341, 1375000⟩, ⟨36040000, 106264953⟩⟩]⟩,
      ⟨⟨7, 8⟩, ⟨15, 16⟩, [
        ⟨⟨0, 1⟩, ⟨109, 7192⟩, ⟨9, 10⟩, ⟨69, 100⟩, ⟨13, 20⟩, ⟨3, 50⟩, ⟨3, 100⟩, ⟨186341, 1375000⟩, ⟨697600, 4923437⟩⟩]⟩,
      ⟨⟨15, 16⟩, ⟨1, 1⟩, []⟩]⟩,
    ⟨⟨3, 2⟩, ⟨-3, 25⟩, none, [
      ⟨⟨0, 1⟩, ⟨1, 1⟩, [
        ⟨⟨0, 1⟩, ⟨7, 500⟩, ⟨9, 10⟩, ⟨57, 80⟩, ⟨4, 5⟩, ⟨2, 25⟩, ⟨624, 125⟩, ⟨269111, 55000⟩, ⟨1, 1⟩⟩]⟩]⟩]
theorem steps925N24To31_valid : checkCascade (makeIntervalBand 24 31) ⟨9, 25⟩ steps925N24To31 = true := by
  decide

def steps925N32To43 : List StepCert := [
    ⟨⟨13, 10⟩, ⟨-3, 50⟩, (some ⟨31, 500⟩), [
      ⟨⟨0, 1⟩, ⟨1, 4⟩, [
        ⟨⟨2561, 12000⟩, ⟨41, 86⟩, ⟨1, 5⟩, ⟨231, 400⟩, ⟨3, 5⟩, ⟨4, 25⟩, ⟨0, 1⟩, ⟨9711029, 15000000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 4⟩, ⟨1, 2⟩, [
        ⟨⟨529, 3000⟩, ⟨2459, 7052⟩, ⟨3, 10⟩, ⟨47, 80⟩, ⟨3, 5⟩, ⟨7, 50⟩, ⟨0, 1⟩, ⟨1611161, 3600000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 2⟩, ⟨9, 16⟩, [
        ⟨⟨10667, 64000⟩, ⟨389, 1763⟩, ⟨11, 40⟩, ⟨27, 50⟩, ⟨11, 20⟩, ⟨1, 10⟩, ⟨187, 3000⟩, ⟨165593, 675000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨9, 16⟩, ⟨37, 64⟩, [
        ⟨⟨504521, 3072000⟩, ⟨5321, 28208⟩, ⟨11, 40⟩, ⟨27, 50⟩, ⟨11, 20⟩, ⟨1, 10⟩, ⟨0, 1⟩, ⟨1161, 6250⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨37, 64⟩, ⟨19, 32⟩, [
        ⟨⟨124249, 768000⟩, ⟨20381, 112832⟩, ⟨3, 10⟩, ⟨219, 400⟩, ⟨11, 20⟩, ⟨1, 10⟩, ⟨0, 1⟩, ⟨229147, 1200000⟩, ⟨16333448320, 26237212317⟩⟩]⟩,
      ⟨⟨19, 32⟩, ⟨39, 64⟩, [
        ⟨⟨163147, 1024000⟩, ⟨9739, 56416⟩, ⟨3, 10⟩, ⟨219, 400⟩, ⟨11, 20⟩, ⟨1, 10⟩, ⟨0, 1⟩, ⟨229147, 1200000⟩, ⟨7686348480, 21105134033⟩⟩]⟩,
      ⟨⟨39, 64⟩, ⟨79, 128⟩, [
        ⟨⟨1942609, 12288000⟩, ⟨18575, 112832⟩, ⟨7, 20⟩, ⟨217, 400⟩, ⟨11, 20⟩, ⟨2, 25⟩, ⟨4271, 24000⟩, ⟨13051747, 45000000⟩, ⟨90611413120, 611474900439⟩⟩]⟩,
      ⟨⟨79, 128⟩, ⟨5, 8⟩, [
        ⟨⟨7529, 48000⟩, ⟨36247, 225664⟩, ⟨7, 20⟩, ⟨217, 400⟩, ⟨11, 20⟩, ⟨2, 25⟩, ⟨7543, 48000⟩, ⟨24313619, 90000000⟩, ⟨81663488, 1022800203⟩⟩]⟩,
      ⟨⟨5, 8⟩, ⟨81, 128⟩, [
        ⟨⟨637403, 4096000⟩, ⟨2209, 14104⟩, ⟨3, 8⟩, ⟨213, 400⟩, ⟨11, 20⟩, ⟨3, 50⟩, ⟨107, 400⟩, ⟨30410501, 90000000⟩, ⟨116264176, 5813522123⟩⟩]⟩,
      ⟨⟨81, 128⟩, ⟨41, 64⟩, []⟩,
      ⟨⟨41, 64⟩, ⟨21, 32⟩, []⟩,
      ⟨⟨21, 32⟩, ⟨11, 16⟩, []⟩,
      ⟨⟨11, 16⟩, ⟨3, 4⟩, []⟩,
      ⟨⟨3, 4⟩, ⟨1, 1⟩, []⟩]⟩,
    ⟨⟨7, 5⟩, ⟨-3, 25⟩, (some ⟨9, 200⟩), [
      ⟨⟨0, 1⟩, ⟨1, 8⟩, [
        ⟨⟨821, 4800⟩, ⟨15877, 64000⟩, ⟨1, 40⟩, ⟨14, 25⟩, ⟨3, 5⟩, ⟨1, 5⟩, ⟨21, 125⟩, ⟨9161, 9375⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 8⟩, ⟨1, 4⟩, [
        ⟨⟨193, 1200⟩, ⟨44371, 192000⟩, ⟨3, 20⟩, ⟨14, 25⟩, ⟨3, 5⟩, ⟨4, 25⟩, ⟨207, 500⟩, ⟨1983134, 2109375⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 4⟩, ⟨3, 8⟩, [
        ⟨⟨239, 1600⟩, ⟨40991, 192000⟩, ⟨1, 5⟩, ⟨231, 400⟩, ⟨3, 5⟩, ⟨4, 25⟩, ⟨3, 25⟩, ⟨102899, 156250⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨3, 8⟩, ⟨1, 2⟩, [
        ⟨⟨41, 300⟩, ⟨12497, 64000⟩, ⟨3, 10⟩, ⟨47, 80⟩, ⟨3, 5⟩, ⟨7, 50⟩, ⟨9, 125⟩, ⟨5397403, 10800000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 2⟩, ⟨5, 8⟩, [
        ⟨⟨589, 4800⟩, ⟨33871, 192000⟩, ⟨2, 5⟩, ⟨239, 400⟩, ⟨3, 5⟩, ⟨3, 25⟩, ⟨0, 1⟩, ⟨2456203, 7500000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨5, 8⟩, ⟨21, 32⟩, [
        ⟨⟨3047, 25600⟩, ⟨2209, 14104⟩, ⟨7, 20⟩, ⟨217, 400⟩, ⟨11, 20⟩, ⟨2, 25⟩, ⟨0, 1⟩, ⟨2024827, 16875000⟩, ⟨67877560, 70230747⟩⟩]⟩,
      ⟨⟨21, 32⟩, ⟨11, 16⟩, [
        ⟨⟨2213, 19200⟩, ⟨7933, 56416⟩, ⟨3, 8⟩, ⟨11, 20⟩, ⟨11, 20⟩, ⟨2, 25⟩, ⟨0, 1⟩, ⟨10406, 84375⟩, ⟨686624800, 1424107101⟩⟩]⟩,
      ⟨⟨11, 16⟩, ⟨45, 64⟩, [
        ⟨⟨11607, 102400⟩, ⟨3515, 28208⟩, ⟨17, 40⟩, ⟨219, 400⟩, ⟨11, 20⟩, ⟨3, 50⟩, ⟨0, 1⟩, ⟨23788207, 270000000⟩, ⟨32525744, 198644937⟩⟩]⟩,
      ⟨⟨45, 64⟩, ⟨91, 128⟩, [
        ⟨⟨138101, 1228800⟩, ⟨13157, 112832⟩, ⟨9, 20⟩, ⟨221, 400⟩, ⟨11, 20⟩, ⟨3, 50⟩, ⟨109, 4000⟩, ⟨8643989, 90000000⟩, ⟨2925547840, 53259287889⟩⟩]⟩,
      ⟨⟨91, 128⟩, ⟨183, 256⟩, [
        ⟨⟨183343, 1638400⟩, ⟨25411, 225664⟩, ⟨9, 20⟩, ⟨221, 400⟩, ⟨11, 20⟩, ⟨3, 50⟩, ⟨0, 1⟩, ⟨2100163, 30000000⟩, ⟨2162230400, 249091043331⟩⟩]⟩,
      ⟨⟨183, 256⟩, ⟨23, 32⟩, []⟩,
      ⟨⟨23, 32⟩, ⟨47, 64⟩, []⟩,
      ⟨⟨47, 64⟩, ⟨3, 4⟩, []⟩,
      ⟨⟨3, 4⟩, ⟨13, 16⟩, []⟩,
      ⟨⟨13, 16⟩, ⟨7, 8⟩, []⟩,
      ⟨⟨7, 8⟩, ⟨1, 1⟩, []⟩]⟩,
    ⟨⟨29, 20⟩, ⟨-3, 25⟩, (some ⟨1, 1000⟩), [
      ⟨⟨0, 1⟩, ⟨1, 16⟩, [
        ⟨⟨169, 96000⟩, ⟨4609, 25600⟩, ⟨1, 40⟩, ⟨43, 80⟩, ⟨3, 5⟩, ⟨9, 50⟩, ⟨389, 500⟩, ⟨4823009, 3600000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 16⟩, ⟨1, 8⟩, [
        ⟨⟨0, 1⟩, ⟨2699, 15360⟩, ⟨1, 20⟩, ⟨219, 400⟩, ⟨3, 5⟩, ⟨9, 50⟩, ⟨677, 1000⟩, ⟨113904721, 90000000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 8⟩, ⟨1, 4⟩, [
        ⟨⟨0, 1⟩, ⟨3287, 19200⟩, ⟨1, 10⟩, ⟨217, 400⟩, ⟨3, 5⟩, ⟨4, 25⟩, ⟨92, 125⟩, ⟨164885189, 135000000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 4⟩, ⟨3, 8⟩, [
        ⟨⟨0, 1⟩, ⟨3091, 19200⟩, ⟨3, 20⟩, ⟨14, 25⟩, ⟨3, 5⟩, ⟨4, 25⟩, ⟨12, 25⟩, ⟨2046284, 2109375⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨3, 8⟩, ⟨1, 2⟩, [
        ⟨⟨0, 1⟩, ⟨957, 6400⟩, ⟨1, 5⟩, ⟨231, 400⟩, ⟨3, 5⟩, ⟨4, 25⟩, ⟨47, 250⟩, ⟨508733, 703125⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 2⟩, ⟨5, 8⟩, [
        ⟨⟨0, 1⟩, ⟨2627, 19200⟩, ⟨3, 10⟩, ⟨47, 80⟩, ⟨3, 5⟩, ⟨7, 50⟩, ⟨18, 125⟩, ⟨6140443, 10800000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨5, 8⟩, ⟨11, 16⟩, [
        ⟨⟨0, 1⟩, ⟨9427, 76800⟩, ⟨2, 5⟩, ⟨239, 400⟩, ⟨3, 5⟩, ⟨3, 25⟩, ⟨7, 250⟩, ⟨7970609, 22500000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨11, 16⟩, ⟨3, 4⟩, [
        ⟨⟨0, 1⟩, ⟨1771, 15360⟩, ⟨19, 40⟩, ⟨3, 5⟩, ⟨3, 5⟩, ⟨1, 10⟩, ⟨143, 2000⟩, ⟨26789, 90000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨3, 4⟩, ⟨25, 32⟩, [
        ⟨⟨0, 1⟩, ⟨653, 14104⟩, ⟨7, 10⟩, ⟨267, 400⟩, ⟨13, 20⟩, ⟨1, 10⟩, ⟨0, 1⟩, ⟨340603, 1200000⟩, ⟨1, 1⟩⟩,
        ⟨⟨653, 14104⟩, ⟨653, 7052⟩, ⟨21, 40⟩, ⟨123, 200⟩, ⟨3, 5⟩, ⟨1, 10⟩, ⟨0, 1⟩, ⟨72283, 300000⟩, ⟨342694400, 478338561⟩⟩]⟩,
      ⟨⟨25, 32⟩, ⟨13, 16⟩, [
        ⟨⟨0, 1⟩, ⟨4321, 112832⟩, ⟨3, 4⟩, ⟨273, 400⟩, ⟨13, 20⟩, ⟨1, 10⟩, ⟨0, 1⟩, ⟨356083, 1200000⟩, ⟨1, 1⟩⟩,
        ⟨⟨4321, 112832⟩, ⟨12963, 225664⟩, ⟨7, 10⟩, ⟨267, 400⟩, ⟨13, 20⟩, ⟨1, 10⟩, ⟨0, 1⟩, ⟨340603, 1200000⟩, ⟨566915200, 1103543923⟩⟩,
        ⟨⟨12963, 225664⟩, ⟨4321, 56416⟩, ⟨23, 40⟩, ⟨61, 100⟩, ⟨3, 5⟩, ⟨2, 25⟩, ⟨101, 4000⟩, ⟨11868817, 67500000⟩, ⟨283457600, 1373174323⟩⟩]⟩,
      ⟨⟨13, 16⟩, ⟨105, 128⟩, [
        ⟨⟨0, 1⟩, ⟨1709, 56416⟩, ⟨4, 5⟩, ⟨27, 40⟩, ⟨13, 20⟩, ⟨2, 25⟩, ⟨1, 250⟩, ⟨267641, 1350000⟩, ⟨1, 1⟩⟩,
        ⟨⟨1709, 56416⟩, ⟨5127, 112832⟩, ⟨4, 5⟩, ⟨27, 40⟩, ⟨13, 20⟩, ⟨2, 25⟩, ⟨1, 250⟩, ⟨267641, 1350000⟩, ⟨574005248, 1630030519⟩⟩,
        ⟨⟨5127, 112832⟩, ⟨1709, 28208⟩, ⟨7, 10⟩, ⟨267, 400⟩, ⟨13, 20⟩, ⟨1, 10⟩, ⟨0, 1⟩, ⟨340603, 1200000⟩, ⟨287002624, 1903033015⟩⟩]⟩,
      ⟨⟨105, 128⟩, ⟨53, 64⟩, [
        ⟨⟨0, 1⟩, ⟨12769, 451328⟩, ⟨7, 8⟩, ⟨27, 40⟩, ⟨13, 20⟩, ⟨3, 50⟩, ⟨941, 3200⟩, ⟨1387739, 3600000⟩, ⟨6537728000, 7110549183⟩⟩,
        ⟨⟨12769, 451328⟩, ⟨38307, 902656⟩, ⟨4, 5⟩, ⟨27, 40⟩, ⟨13, 20⟩, ⟨2, 25⟩, ⟨0, 1⟩, ⟨267641, 1350000⟩, ⟨134023424000, 419018212503⟩⟩,
        ⟨⟨38307, 902656⟩, ⟨12769, 225664⟩, ⟨29, 40⟩, ⟨27, 40⟩, ⟨13, 20⟩, ⟨1, 10⟩, ⟨0, 1⟩, ⟨1161, 4000⟩, ⟨67011712000, 482761060503⟩⟩]⟩,
      ⟨⟨53, 64⟩, ⟨107, 128⟩, [
        ⟨⟨0, 1⟩, ⟨5933, 225664⟩, ⟨9, 10⟩, ⟨273, 400⟩, ⟨13, 20⟩, ⟨3, 50⟩, ⟨177, 500⟩, ⟨13352747, 30000000⟩, ⟨3573760000, 4476519887⟩⟩,
        ⟨⟨5933, 225664⟩, ⟨17799, 451328⟩, ⟨33, 40⟩, ⟨273, 400⟩, ⟨13, 20⟩, ⟨2, 25⟩, ⟨111, 8000⟩, ⟨3047539, 15000000⟩, ⟨73262080000, 253225635367⟩⟩,
        ⟨⟨17799, 451328⟩, ⟨5933, 112832⟩, ⟨3, 4⟩, ⟨273, 400⟩, ⟨13, 20⟩, ⟨1, 10⟩, ⟨0, 1⟩, ⟨356083, 1200000⟩, ⟨36631040000, 288069795367⟩⟩]⟩,
      ⟨⟨107, 128⟩, ⟨27, 32⟩, [
        ⟨⟨0, 1⟩, ⟨10963, 451328⟩, ⟨9, 10⟩, ⟨273, 400⟩, ⟨13, 20⟩, ⟨3, 50⟩, ⟨3, 10⟩, ⟨11804747, 30000000⟩, ⟨7016320000, 10135650481⟩⟩,
        ⟨⟨10963, 451328⟩, ⟨32889, 902656⟩, ⟨7, 8⟩, ⟨27, 40⟩, ⟨13, 20⟩, ⟨3, 50⟩, ⟨599, 3200⟩, ⟨800473, 2700000⟩, ⟨143834560000, 552379909721⟩⟩,
        ⟨⟨32889, 902656⟩, ⟨10963, 225664⟩, ⟨4, 5⟩, ⟨27, 40⟩, ⟨13, 20⟩, ⟨2, 25⟩, ⟨0, 1⟩, ⟨267641, 1350000⟩, ⟨71917280000, 620789029721⟩⟩]⟩,
      ⟨⟨27, 32⟩, ⟨109, 128⟩, [
        ⟨⟨0, 1⟩, ⟨2515, 112832⟩, ⟨9, 10⟩, ⟨273, 400⟩, ⟨13, 20⟩, ⟨3, 50⟩, ⟨123, 500⟩, ⟨10256747, 30000000⟩, ⟨25753600000, 43029318369⟩⟩,
        ⟨⟨2515, 112832⟩, ⟨2515, 56416⟩, ⟨33, 40⟩, ⟨273, 400⟩, ⟨13, 20⟩, ⟨2, 25⟩, ⟨0, 1⟩, ⟨356083, 1875000⟩, ⟨527948800000, 2266397253129⟩⟩]⟩,
      ⟨⟨109, 128⟩, ⟨55, 64⟩, [
        ⟨⟨0, 1⟩, ⟨9157, 225664⟩, ⟨17, 20⟩, ⟨69, 100⟩, ⟨13, 20⟩, ⟨2, 25⟩, ⟨0, 1⟩, ⟨45494, 234375⟩, ⟨937676800, 1820423687⟩⟩]⟩,
      ⟨⟨55, 64⟩, ⟨7, 8⟩, [
        ⟨⟨0, 1⟩, ⟨4127, 112832⟩, ⟨9, 10⟩, ⟨273, 400⟩, ⟨13, 20⟩, ⟨3, 50⟩, ⟨69, 500⟩, ⟨7160747, 30000000⟩, ⟨33016000, 74440873⟩⟩]⟩,
      ⟨⟨7, 8⟩, ⟨29, 32⟩, [
        ⟨⟨0, 1⟩, ⟨403, 14104⟩, ⟨9, 10⟩, ⟨273, 400⟩, ⟨13, 20⟩, ⟨3, 50⟩, ⟨3, 100⟩, ⟨13043641, 90000000⟩, ⟨257920000, 810599189⟩⟩]⟩,
      ⟨⟨29, 32⟩, ⟨15, 16⟩, [
        ⟨⟨0, 1⟩, ⟨709, 56416⟩, ⟨9, 10⟩, ⟨273, 400⟩, ⟨13, 20⟩, ⟨3, 50⟩, ⟨0, 1⟩, ⟨13043641, 90000000⟩, ⟨4537600, 38537023⟩⟩]⟩,
      ⟨⟨15, 16⟩, ⟨1, 1⟩, []⟩]⟩,
    ⟨⟨3, 2⟩, ⟨-3, 25⟩, none, [
      ⟨⟨0, 1⟩, ⟨1, 1⟩, [
        ⟨⟨0, 1⟩, ⟨7, 500⟩, ⟨9, 10⟩, ⟨141, 200⟩, ⟨4, 5⟩, ⟨2, 25⟩, ⟨624, 125⟩, ⟨2330987, 468750⟩, ⟨1, 1⟩⟩]⟩]⟩]
theorem steps925N32To43_valid : checkCascade (makeIntervalBand 32 43) ⟨9, 25⟩ steps925N32To43 = true := by
  decide

def steps925N44To99 : List StepCert := [
    ⟨⟨13, 10⟩, ⟨-3, 50⟩, (some ⟨33, 500⟩), [
      ⟨⟨0, 1⟩, ⟨1, 4⟩, [
        ⟨⟨2753, 12000⟩, ⟨97, 198⟩, ⟨1, 5⟩, ⟨59, 100⟩, ⟨3, 5⟩, ⟨9, 50⟩, ⟨0, 1⟩, ⟨9304713, 12625000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 4⟩, ⟨3, 8⟩, [
        ⟨⟨3379, 16000⟩, ⟨13967, 38412⟩, ⟨3, 20⟩, ⟨53, 100⟩, ⟨11, 20⟩, ⟨7, 50⟩, ⟨0, 1⟩, ⟨44337827, 113625000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨3, 8⟩, ⟨1, 2⟩, [
        ⟨⟨577, 3000⟩, ⟨23083, 76824⟩, ⟨9, 40⟩, ⟨213, 400⟩, ⟨11, 20⟩, ⟨3, 25⟩, ⟨203, 2000⟩, ⟨18498843, 50500000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 2⟩, ⟨9, 16⟩, [
        ⟨⟨11691, 64000⟩, ⟨2279, 9603⟩, ⟨1, 4⟩, ⟨27, 50⟩, ⟨11, 20⟩, ⟨3, 25⟩, ⟨0, 1⟩, ⟨433026, 1578125⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨9, 16⟩, ⟨73, 128⟩, [
        ⟨⟨2229697, 12288000⟩, ⟨31613, 153648⟩, ⟨3, 10⟩, ⟨43, 80⟩, ⟨11, 20⟩, ⟨1, 10⟩, ⟨9, 250⟩, ⟨4076569, 14544000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨73, 128⟩, ⟨147, 256⟩, [
        ⟨⟨2962931, 16384000⟩, ⟨248053, 1229184⟩, ⟨3, 10⟩, ⟨43, 80⟩, ⟨11, 20⟩, ⟨1, 10⟩, ⟨63, 4000⟩, ⟨4076569, 14544000⟩, ⟨4221129736960, 4605977271019⟩⟩]⟩,
      ⟨⟨147, 256⟩, ⟨37, 64⟩, [
        ⟨⟨553673, 3072000⟩, ⟨491255, 2458368⟩, ⟨3, 10⟩, ⟨43, 80⟩, ⟨11, 20⟩, ⟨1, 10⟩, ⟨9, 1600⟩, ⟨4076569, 14544000⟩, ⟨493344581120, 614951214041⟩⟩]⟩,
      ⟨⟨37, 64⟩, ⟨75, 128⟩, [
        ⟨⟨733219, 4096000⟩, ⟨121601, 614592⟩, ⟨3, 10⟩, ⟨43, 80⟩, ⟨11, 20⟩, ⟨1, 10⟩, ⟨0, 1⟩, ⟨4076569, 14544000⟩, ⟨94894328704, 127429575715⟩⟩]⟩,
      ⟨⟨75, 128⟩, ⟨19, 32⟩, [
        ⟨⟨136537, 768000⟩, ⟨238351, 1229184⟩, ⟨13, 40⟩, ⟨109, 200⟩, ⟨11, 20⟩, ⟨1, 10⟩, ⟨10351, 96000⟩, ⟨4844499, 16160000⟩, ⟨10149648128, 17882738525⟩⟩]⟩,
      ⟨⟨19, 32⟩, ⟨39, 64⟩, [
        ⟨⟨179531, 1024000⟩, ⟨58375, 307296⟩, ⟨13, 40⟩, ⟨109, 200⟩, ⟨11, 20⟩, ⟨1, 10⟩, ⟨419, 4800⟩, ⟨1129821, 4040000⟩, ⟨46068418240, 94891273393⟩⟩]⟩,
      ⟨⟨39, 64⟩, ⟨5, 8⟩, [
        ⟨⟨8297, 48000⟩, ⟨111899, 614592⟩, ⟨13, 40⟩, ⟨109, 200⟩, ⟨11, 20⟩, ⟨1, 10⟩, ⟨2219, 48000⟩, ⟨1934427, 8080000⟩, ⟨181254784, 714430945⟩⟩]⟩,
      ⟨⟨5, 8⟩, ⟨41, 64⟩, [
        ⟨⟨523393, 3072000⟩, ⟨13381, 76824⟩, ⟨13, 40⟩, ⟨109, 200⟩, ⟨11, 20⟩, ⟨1, 10⟩, ⟨31, 6000⟩, ⟨402303, 2020000⟩, ⟨598192112, 6682480187⟩⟩]⟩,
      ⟨⟨41, 64⟩, ⟨21, 32⟩, []⟩,
      ⟨⟨21, 32⟩, ⟨11, 16⟩, []⟩,
      ⟨⟨11, 16⟩, ⟨3, 4⟩, []⟩,
      ⟨⟨3, 4⟩, ⟨7, 8⟩, []⟩,
      ⟨⟨7, 8⟩, ⟨1, 1⟩, []⟩]⟩,
    ⟨⟨7, 5⟩, ⟨-3, 25⟩, (some ⟨49, 1000⟩), [
      ⟨⟨0, 1⟩, ⟨1, 16⟩, [
        ⟨⟨18401, 96000⟩, ⟨67589, 256000⟩, ⟨1, 20⟩, ⟨14, 25⟩, ⟨3, 5⟩, ⟨1, 5⟩, ⟨42, 125⟩, ⟨72534, 63125⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 16⟩, ⟨1, 8⟩, [
        ⟨⟨4489, 24000⟩, ⟨196307, 768000⟩, ⟨3, 40⟩, ⟨57, 100⟩, ⟨3, 5⟩, ⟨1, 5⟩, ⟨441, 2000⟩, ⟨1076031, 1010000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 8⟩, ⟨1, 4⟩, [
        ⟨⟨1061, 6000⟩, ⟨47443, 192000⟩, ⟨7, 40⟩, ⟨223, 400⟩, ⟨3, 5⟩, ⟨4, 25⟩, ⟨573, 1000⟩, ⟨986835941, 909000000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 4⟩, ⟨3, 8⟩, [
        ⟨⟨1323, 8000⟩, ⟨44063, 192000⟩, ⟨7, 40⟩, ⟨29, 50⟩, ⟨3, 5⟩, ⟨9, 50⟩, ⟨0, 1⟩, ⟨2247993, 3156250⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨3, 8⟩, ⟨1, 2⟩, [
        ⟨⟨229, 1500⟩, ⟨13521, 64000⟩, ⟨11, 40⟩, ⟨237, 400⟩, ⟨3, 5⟩, ⟨4, 25⟩, ⟨0, 1⟩, ⟨1853577, 3156250⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 2⟩, ⟨5, 8⟩, [
        ⟨⟨3329, 24000⟩, ⟨36943, 192000⟩, ⟨17, 40⟩, ⟨119, 200⟩, ⟨3, 5⟩, ⟨3, 25⟩, ⟨21, 250⟩, ⟨2074972, 4734375⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨5, 8⟩, ⟨21, 32⟩, [
        ⟨⟨17283, 128000⟩, ⟨531023, 3072000⟩, ⟨7, 20⟩, ⟨221, 400⟩, ⟨11, 20⟩, ⟨1, 10⟩, ⟨0, 1⟩, ⟨1611753, 8080000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨21, 32⟩, ⟨11, 16⟩, [
        ⟨⟨12601, 96000⟩, ⟨48673, 307296⟩, ⟨2, 5⟩, ⟨219, 400⟩, ⟨11, 20⟩, ⟨2, 25⟩, ⟨113, 3000⟩, ⟨1024419, 6312500⟩, ⟨1333951840, 2160830527⟩⟩]⟩,
      ⟨⟨11, 16⟩, ⟨23, 32⟩, [
        ⟨⟨48929, 384000⟩, ⟨21911, 153648⟩, ⟨17, 40⟩, ⟨111, 200⟩, ⟨11, 20⟩, ⟨2, 25⟩, ⟨0, 1⟩, ⟨406593, 3156250⟩, ⟨1493301680, 5637000233⟩⟩]⟩,
      ⟨⟨23, 32⟩, ⟨93, 128⟩, [
        ⟨⟨258963, 2048000⟩, ⟨38971, 307296⟩, ⟨17, 40⟩, ⟨111, 200⟩, ⟨11, 20⟩, ⟨2, 25⟩, ⟨0, 1⟩, ⟨406593, 3156250⟩, ⟨1171569760, 234991294069⟩⟩]⟩,
      ⟨⟨93, 128⟩, ⟨47, 64⟩, []⟩,
      ⟨⟨47, 64⟩, ⟨3, 4⟩, []⟩,
      ⟨⟨3, 4⟩, ⟨13, 16⟩, []⟩,
      ⟨⟨13, 16⟩, ⟨7, 8⟩, []⟩,
      ⟨⟨7, 8⟩, ⟨1, 1⟩, []⟩]⟩,
    ⟨⟨29, 20⟩, ⟨-3, 25⟩, (some ⟨33, 1000⟩), [
      ⟨⟨0, 1⟩, ⟨1, 32⟩, [
        ⟨⟨50273, 384000⟩, ⟨100357, 512000⟩, ⟨0, 1⟩, ⟨217, 400⟩, ⟨3, 5⟩, ⟨1, 5⟩, ⟨3, 5⟩, ⟨50237311, 36360000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 32⟩, ⟨1, 16⟩, [
        ⟨⟨12457, 96000⟩, ⟨297811, 1536000⟩, ⟨1, 20⟩, ⟨43, 80⟩, ⟨3, 5⟩, ⟨9, 50⟩, ⟨1633, 2000⟩, ⟨104195173, 72720000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 16⟩, ⟨1, 8⟩, [
        ⟨⟨3053, 24000⟩, ⟨73619, 384000⟩, ⟨1, 40⟩, ⟨221, 400⟩, ⟨3, 5⟩, ⟨1, 5⟩, ⟨1007, 2000⟩, ⟨2608683, 2020000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 8⟩, ⟨3, 16⟩, [
        ⟨⟨3979, 32000⟩, ⟨71839, 384000⟩, ⟨1, 8⟩, ⟨217, 400⟩, ⟨3, 5⟩, ⟨4, 25⟩, ⟨181, 200⟩, ⟨17415123, 12625000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨3, 16⟩, ⟨1, 4⟩, [
        ⟨⟨727, 6000⟩, ⟨23313, 128000⟩, ⟨1, 10⟩, ⟨111, 200⟩, ⟨3, 5⟩, ⟨9, 50⟩, ⟨56, 125⟩, ⟨174429799, 151500000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 4⟩, ⟨3, 8⟩, [
        ⟨⟨911, 8000⟩, ⟨16991, 96000⟩, ⟨1, 8⟩, ⟨113, 200⟩, ⟨3, 5⟩, ⟨9, 50⟩, ⟨8, 25⟩, ⟨151628161, 151500000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨3, 8⟩, ⟨1, 2⟩, [
        ⟨⟨79, 750⟩, ⟨5297, 32000⟩, ⟨7, 40⟩, ⟨29, 50⟩, ⟨3, 5⟩, ⟨9, 50⟩, ⟨37, 1000⟩, ⟨9449847, 12625000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 2⟩, ⟨5, 8⟩, [
        ⟨⟨2293, 24000⟩, ⟨14671, 96000⟩, ⟨11, 40⟩, ⟨237, 400⟩, ⟨3, 5⟩, ⟨4, 25⟩, ⟨1, 500⟩, ⟨3719529, 6312500⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨5, 8⟩, ⟨11, 16⟩, [
        ⟨⟨8657, 96000⟩, ⟨53279, 384000⟩, ⟨3, 8⟩, ⟨241, 400⟩, ⟨3, 5⟩, ⟨7, 50⟩, ⟨0, 1⟩, ⟨93916977, 202000000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨11, 16⟩, ⟨3, 4⟩, [
        ⟨⟨169, 2000⟩, ⟨50419, 384000⟩, ⟨9, 20⟩, ⟨241, 400⟩, ⟨3, 5⟩, ⟨3, 25⟩, ⟨0, 1⟩, ⟨17250057, 50500000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨3, 4⟩, ⟨25, 32⟩, [
        ⟨⟨31313, 384000⟩, ⟨4265, 38412⟩, ⟨21, 40⟩, ⟨121, 200⟩, ⟨3, 5⟩, ⟨1, 10⟩, ⟨0, 1⟩, ⟨5333867, 18180000⟩, ⟨144988348, 353481625⟩⟩]⟩,
      ⟨⟨25, 32⟩, ⟨13, 16⟩, [
        ⟨⟨7537, 96000⟩, ⟨29269, 307296⟩, ⟨11, 20⟩, ⟨49, 80⟩, ⟨3, 5⟩, ⟨1, 10⟩, ⟨0, 1⟩, ⟨79233, 323200⟩, ⟨164578016, 850054055⟩⟩]⟩,
      ⟨⟨13, 16⟩, ⟨105, 128⟩, [
        ⟨⟨159211, 2048000⟩, ⟨12209, 153648⟩, ⟨23, 40⟩, ⟨31, 50⟩, ⟨3, 5⟩, ⟨1, 10⟩, ⟨0, 1⟩, ⟨31713, 126250⟩, ⟨541580272, 32949911155⟩⟩]⟩,
      ⟨⟨105, 128⟩, ⟨53, 64⟩, []⟩,
      ⟨⟨53, 64⟩, ⟨27, 32⟩, []⟩,
      ⟨⟨27, 32⟩, ⟨7, 8⟩, []⟩,
      ⟨⟨7, 8⟩, ⟨1, 1⟩, []⟩]⟩,
    ⟨⟨3, 2⟩, ⟨-3, 25⟩, none, [
      ⟨⟨0, 1⟩, ⟨1, 8⟩, [
        ⟨⟨0, 1⟩, ⟨4229, 32000⟩, ⟨1, 10⟩, ⟨29, 50⟩, ⟨13, 20⟩, ⟨1, 5⟩, ⟨591, 500⟩, ⟨4635341, 2272500⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 8⟩, ⟨1, 4⟩, [
        ⟨⟨0, 1⟩, ⟨12227, 96000⟩, ⟨3, 40⟩, ⟨21, 40⟩, ⟨3, 5⟩, ⟨4, 25⟩, ⟨1197, 1000⟩, ⟨825363, 505000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 4⟩, ⟨3, 8⟩, [
        ⟨⟨0, 1⟩, ⟨11647, 96000⟩, ⟨1, 8⟩, ⟨217, 400⟩, ⟨3, 5⟩, ⟨4, 25⟩, ⟨97, 100⟩, ⟨9109749, 6312500⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨3, 8⟩, ⟨1, 2⟩, [
        ⟨⟨0, 1⟩, ⟨3649, 32000⟩, ⟨9, 40⟩, ⟨5, 8⟩, ⟨13, 20⟩, ⟨1, 5⟩, ⟨117, 500⟩, ⟨576281, 454500⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 2⟩, ⟨5, 8⟩, [
        ⟨⟨0, 1⟩, ⟨10127, 96000⟩, ⟨13, 40⟩, ⟨253, 400⟩, ⟨13, 20⟩, ⟨9, 50⟩, ⟨201, 1000⟩, ⟨1953105913, 1818000000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨5, 8⟩, ⟨3, 4⟩, [
        ⟨⟨0, 1⟩, ⟨9187, 96000⟩, ⟨17, 40⟩, ⟨257, 400⟩, ⟨13, 20⟩, ⟨4, 25⟩, ⟨12, 125⟩, ⟨809688221, 909000000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨3, 4⟩, ⟨13, 16⟩, [
        ⟨⟨0, 1⟩, ⟨10821, 128000⟩, ⟨11, 20⟩, ⟨263, 400⟩, ⟨13, 20⟩, ⟨7, 50⟩, ⟨6, 125⟩, ⟨121350273, 202000000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨13, 16⟩, ⟨7, 8⟩, [
        ⟨⟨0, 1⟩, ⟨30163, 384000⟩, ⟨9, 20⟩, ⟨241, 400⟩, ⟨3, 5⟩, ⟨3, 25⟩, ⟨21, 1000⟩, ⟨18289557, 50500000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨7, 8⟩, ⟨1, 1⟩, [
        ⟨⟨0, 1⟩, ⟨3679, 76824⟩, ⟨7, 8⟩, ⟨147, 200⟩, ⟨7, 10⟩, ⟨3, 25⟩, ⟨41, 600⟩, ⟨3631749, 6312500⟩, ⟨9197500, 16593481⟩⟩]⟩]⟩]
theorem steps925N44To99_valid : checkCascade (makeIntervalBand 44 99) ⟨9, 25⟩ steps925N44To99 = true := by
  decide

def steps925N100Inf : List StepCert := [
    ⟨⟨13, 10⟩, ⟨-3, 50⟩, (some ⟨69, 1000⟩), [
      ⟨⟨0, 1⟩, ⟨1, 4⟩, [
        ⟨⟨2897, 12000⟩, ⟨1, 2⟩, ⟨1, 5⟩, ⟨233, 400⟩, ⟨3, 5⟩, ⟨9, 50⟩, ⟨0, 1⟩, ⟨14086577, 18000000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 4⟩, ⟨3, 8⟩, [
        ⟨⟨3571, 16000⟩, ⟨3, 8⟩, ⟨7, 40⟩, ⟨53, 100⟩, ⟨11, 20⟩, ⟨7, 50⟩, ⟨46, 375⟩, ⟨183641, 375000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨3, 8⟩, ⟨1, 2⟩, [
        ⟨⟨613, 3000⟩, ⟨5, 16⟩, ⟨1, 5⟩, ⟨43, 80⟩, ⟨11, 20⟩, ⟨7, 50⟩, ⟨0, 1⟩, ⟨90601, 240000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 2⟩, ⟨9, 16⟩, [
        ⟨⟨12459, 64000⟩, ⟨1, 4⟩, ⟨11, 40⟩, ⟨27, 50⟩, ⟨11, 20⟩, ⟨3, 25⟩, ⟨187, 3000⟩, ⟨128351, 375000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨9, 16⟩, ⟨37, 64⟩, [
        ⟨⟨590537, 3072000⟩, ⟨7, 32⟩, ⟨11, 40⟩, ⟨27, 50⟩, ⟨11, 20⟩, ⟨3, 25⟩, ⟨0, 1⟩, ⟨4374, 15625⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨37, 64⟩, ⟨75, 128⟩, [
        ⟨⟨782371, 4096000⟩, ⟨27, 128⟩, ⟨3, 10⟩, ⟨11, 20⟩, ⟨11, 20⟩, ⟨3, 25⟩, ⟨0, 1⟩, ⟨363, 1250⟩, ⟨10448512, 10811873⟩⟩]⟩,
      ⟨⟨75, 128⟩, ⟨19, 32⟩, [
        ⟨⟨145753, 768000⟩, ⟨53, 256⟩, ⟨3, 10⟩, ⟨11, 20⟩, ⟨11, 20⟩, ⟨3, 25⟩, ⟨0, 1⟩, ⟨363, 1250⟩, ⟨3391232, 4660573⟩⟩]⟩,
      ⟨⟨19, 32⟩, ⟨39, 64⟩, [
        ⟨⟨191819, 1024000⟩, ⟨13, 64⟩, ⟨3, 10⟩, ⟨11, 20⟩, ⟨11, 20⟩, ⟨3, 25⟩, ⟨0, 1⟩, ⟨363, 1250⟩, ⟨5177920, 8324411⟩⟩]⟩,
      ⟨⟨39, 64⟩, ⟨5, 8⟩, [
        ⟨⟨8873, 48000⟩, ⟨25, 128⟩, ⟨3, 10⟩, ⟨11, 20⟩, ⟨11, 20⟩, ⟨3, 25⟩, ⟨0, 1⟩, ⟨363, 1250⟩, ⟨64256, 193729⟩⟩]⟩,
      ⟨⟨5, 8⟩, ⟨21, 32⟩, [
        ⟨⟨46051, 256000⟩, ⟨3, 16⟩, ⟨13, 40⟩, ⟨223, 400⟩, ⟨11, 20⟩, ⟨3, 25⟩, ⟨31, 6000⟩, ⟨455311, 1500000⟩, ⟨31184, 142705⟩⟩]⟩,
      ⟨⟨21, 32⟩, ⟨11, 16⟩, []⟩,
      ⟨⟨11, 16⟩, ⟨3, 4⟩, []⟩,
      ⟨⟨3, 4⟩, ⟨7, 8⟩, []⟩,
      ⟨⟨7, 8⟩, ⟨1, 1⟩, []⟩]⟩,
    ⟨⟨7, 5⟩, ⟨-3, 25⟩, (some ⟨1, 20⟩), [
      ⟨⟨0, 1⟩, ⟨1, 256⟩, [
        ⟨⟨981757, 4915200⟩, ⟨18087941, 65536000⟩, ⟨1, 10⟩, ⟨219, 400⟩, ⟨3, 5⟩, ⟨9, 50⟩, ⟨84, 125⟩, ⟨8221891, 6000000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 256⟩, ⟨1, 128⟩, [
        ⟨⟨245117, 1228800⟩, ⟨54161363, 196608000⟩, ⟨1, 40⟩, ⟨57, 100⟩, ⟨3, 5⟩, ⟨11, 50⟩, ⟨4827, 32000⟩, ⟨4796751, 4000000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 128⟩, ⟨1, 64⟩, [
        ⟨⟨61117, 307200⟩, ⟨13514707, 49152000⟩, ⟨1, 40⟩, ⟨57, 100⟩, ⟨3, 5⟩, ⟨11, 50⟩, ⟨2139, 16000⟩, ⟨2364063, 2000000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 64⟩, ⟨1, 32⟩, [
        ⟨⟨15197, 76800⟩, ⟨3365843, 12288000⟩, ⟨1, 40⟩, ⟨57, 100⟩, ⟨3, 5⟩, ⟨11, 50⟩, ⟨159, 1600⟩, ⟨1147719, 1000000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 32⟩, ⟨1, 16⟩, [
        ⟨⟨3757, 19200⟩, ⟨835027, 3072000⟩, ⟨3, 40⟩, ⟨9, 16⟩, ⟨3, 5⟩, ⟨1, 5⟩, ⟨1449, 4000⟩, ⟨603, 500⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 16⟩, ⟨1, 8⟩, [
        ⟨⟨917, 4800⟩, ⟨205523, 768000⟩, ⟨1, 8⟩, ⟨223, 400⟩, ⟨3, 5⟩, ⟨9, 50⟩, ⟨219, 400⟩, ⟨7334999, 6000000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 8⟩, ⟨1, 4⟩, [
        ⟨⟨217, 1200⟩, ⟨49747, 192000⟩, ⟨1, 10⟩, ⟨229, 400⟩, ⟨3, 5⟩, ⟨1, 5⟩, ⟨12, 125⟩, ⟨180293, 180000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 4⟩, ⟨3, 8⟩, [
        ⟨⟨271, 1600⟩, ⟨46367, 192000⟩, ⟨1, 5⟩, ⟨233, 400⟩, ⟨3, 5⟩, ⟨9, 50⟩, ⟨3, 25⟩, ⟨1705803, 2000000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨3, 8⟩, ⟨1, 2⟩, [
        ⟨⟨47, 300⟩, ⟨14289, 64000⟩, ⟨3, 10⟩, ⟨237, 400⟩, ⟨3, 5⟩, ⟨4, 25⟩, ⟨9, 125⟩, ⟨20973, 31250⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 2⟩, ⟨5, 8⟩, [
        ⟨⟨137, 960⟩, ⟨39247, 192000⟩, ⟨2, 5⟩, ⟨241, 400⟩, ⟨3, 5⟩, ⟨7, 50⟩, ⟨0, 1⟩, ⟨2845969, 6000000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨5, 8⟩, ⟨11, 16⟩, [
        ⟨⟨2597, 19200⟩, ⟨141983, 768000⟩, ⟨7, 20⟩, ⟨109, 200⟩, ⟨11, 20⟩, ⟨1, 10⟩, ⟨0, 1⟩, ⟨41453, 180000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨11, 16⟩, ⟨23, 32⟩, [
        ⟨⟨10093, 76800⟩, ⟨5, 32⟩, ⟨2, 5⟩, ⟨14, 25⟩, ⟨11, 20⟩, ⟨1, 10⟩, ⟨0, 1⟩, ⟨392, 1875⟩, ⟨762800, 1316233⟩⟩]⟩,
      ⟨⟨23, 32⟩, ⟨47, 64⟩, [
        ⟨⟨39773, 307200⟩, ⟨9, 64⟩, ⟨9, 20⟩, ⟨111, 200⟩, ⟨11, 20⟩, ⟨2, 25⟩, ⟨0, 1⟩, ⟨4107, 31250⟩, ⟨119200, 627803⟩⟩]⟩,
      ⟨⟨47, 64⟩, ⟨95, 128⟩, [
        ⟨⟨31577, 245760⟩, ⟨17, 128⟩, ⟨2, 5⟩, ⟨14, 25⟩, ⟨11, 20⟩, ⟨1, 10⟩, ⟨0, 1⟩, ⟨392, 1875⟩, ⟨340160, 5243581⟩⟩]⟩,
      ⟨⟨95, 128⟩, ⟨191, 256⟩, [
        ⟨⟨629117, 4915200⟩, ⟨33, 256⟩, ⟨2, 5⟩, ⟨14, 25⟩, ⟨11, 20⟩, ⟨1, 10⟩, ⟨0, 1⟩, ⟨392, 1875⟩, ⟨2869120, 222176513⟩⟩]⟩,
      ⟨⟨191, 256⟩, ⟨3, 4⟩, []⟩,
      ⟨⟨3, 4⟩, ⟨49, 64⟩, []⟩,
      ⟨⟨49, 64⟩, ⟨25, 32⟩, []⟩,
      ⟨⟨25, 32⟩, ⟨13, 16⟩, []⟩,
      ⟨⟨13, 16⟩, ⟨7, 8⟩, []⟩,
      ⟨⟨7, 8⟩, ⟨1, 1⟩, []⟩]⟩,
    ⟨⟨29, 20⟩, ⟨-3, 25⟩, (some ⟨7, 200⟩), [
      ⟨⟨0, 1⟩, ⟨1, 256⟩, [
        ⟨⟨137497, 983040⟩, ⟨1310721, 6553600⟩, ⟨1, 40⟩, ⟨109, 200⟩, ⟨3, 5⟩, ⟨1, 5⟩, ⟨389, 500⟩, ⟨23551, 15000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 256⟩, ⟨1, 128⟩, [
        ⟨⟨171709, 1228800⟩, ⟨3927031, 19660800⟩, ⟨1, 40⟩, ⟨109, 200⟩, ⟨3, 5⟩, ⟨1, 5⟩, ⟨24347, 32000⟩, ⟨745397, 480000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 128⟩, ⟨1, 64⟩, [
        ⟨⟨8569, 61440⟩, ⟨980471, 4915200⟩, ⟨1, 40⟩, ⟨109, 200⟩, ⟨3, 5⟩, ⟨1, 5⟩, ⟨11899, 16000⟩, ⟨368581, 240000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 64⟩, ⟨1, 32⟩, [
        ⟨⟨10669, 76800⟩, ⟨244471, 1228800⟩, ⟨1, 40⟩, ⟨109, 200⟩, ⟨3, 5⟩, ⟨1, 5⟩, ⟨227, 320⟩, ⟨180173, 120000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 32⟩, ⟨1, 16⟩, [
        ⟨⟨529, 3840⟩, ⟨60791, 307200⟩, ⟨1, 40⟩, ⟨109, 200⟩, ⟨3, 5⟩, ⟨1, 5⟩, ⟨2563, 4000⟩, ⟨43367, 30000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 16⟩, ⟨3, 32⟩, [
        ⟨⟨699, 5120⟩, ⟨12023, 61440⟩, ⟨3, 40⟩, ⟨27, 50⟩, ⟨3, 5⟩, ⟨9, 50⟩, ⟨1701, 2000⟩, ⟨94041, 62500⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨3, 32⟩, ⟨1, 8⟩, [
        ⟨⟨649, 4800⟩, ⟨3961, 20480⟩, ⟨1, 20⟩, ⟨221, 400⟩, ⟨3, 5⟩, ⟨1, 5⟩, ⟨43, 80⟩, ⟨81091, 60000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 8⟩, ⟨3, 16⟩, [
        ⟨⟨847, 6400⟩, ⟨587, 3072⟩, ⟨1, 10⟩, ⟨219, 400⟩, ⟨3, 5⟩, ⟨9, 50⟩, ⟨92, 125⟩, ⟨2766947, 2000000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨3, 16⟩, ⟨1, 4⟩, [
        ⟨⟨31, 240⟩, ⟨953, 5120⟩, ⟨3, 40⟩, ⟨9, 16⟩, ⟨3, 5⟩, ⟨1, 5⟩, ⟨567, 2000⟩, ⟨2313, 2000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 4⟩, ⟨3, 8⟩, [
        ⟨⟨39, 320⟩, ⟨139, 768⟩, ⟨1, 10⟩, ⟨229, 400⟩, ⟨3, 5⟩, ⟨1, 5⟩, ⟨4, 25⟩, ⟨62041, 60000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨3, 8⟩, ⟨1, 2⟩, [
        ⟨⟨17, 150⟩, ⟨217, 1280⟩, ⟨1, 5⟩, ⟨233, 400⟩, ⟨3, 5⟩, ⟨9, 50⟩, ⟨47, 250⟩, ⟨1841803, 2000000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 2⟩, ⟨5, 8⟩, [
        ⟨⟨497, 4800⟩, ⟨3011, 19200⟩, ⟨3, 10⟩, ⟨237, 400⟩, ⟨3, 5⟩, ⟨4, 25⟩, ⟨18, 125⟩, ⟨23223, 31250⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨5, 8⟩, ⟨11, 16⟩, [
        ⟨⟨377, 3840⟩, ⟨10963, 76800⟩, ⟨2, 5⟩, ⟨241, 400⟩, ⟨3, 5⟩, ⟨7, 50⟩, ⟨7, 250⟩, ⟨3013969, 6000000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨11, 16⟩, ⟨3, 4⟩, [
        ⟨⟨37, 400⟩, ⟨3499, 30720⟩, ⟨19, 40⟩, ⟨241, 400⟩, ⟨3, 5⟩, ⟨3, 25⟩, ⟨143, 2000⟩, ⟨209993, 500000⟩, ⟨1, 1⟩⟩,
        ⟨⟨3499, 30720⟩, ⟨10391, 76800⟩, ⟨19, 40⟩, ⟨241, 400⟩, ⟨3, 5⟩, ⟨3, 25⟩, ⟨143, 2000⟩, ⟨209993, 500000⟩, ⟨162625, 179519⟩⟩]⟩,
      ⟨⟨3, 4⟩, ⟨25, 32⟩, [
        ⟨⟨6877, 76800⟩, ⟨1, 8⟩, ⟨1, 2⟩, ⟨61, 100⟩, ⟨3, 5⟩, ⟨3, 25⟩, ⟨0, 1⟩, ⟨11163, 31250⟩, ⟨10892, 18349⟩⟩]⟩,
      ⟨⟨25, 32⟩, ⟨13, 16⟩, [
        ⟨⟨1661, 19200⟩, ⟨7, 64⟩, ⟨21, 40⟩, ⟨247, 400⟩, ⟨3, 5⟩, ⟨3, 25⟩, ⟨0, 1⟩, ⟨183027, 500000⟩, ⟨14048, 45595⟩⟩]⟩,
      ⟨⟨13, 16⟩, ⟨53, 64⟩, [
        ⟨⟨26101, 307200⟩, ⟨3, 32⟩, ⟨21, 40⟩, ⟨247, 400⟩, ⟨3, 5⟩, ⟨3, 25⟩, ⟨0, 1⟩, ⟨183027, 500000⟩, ⟨1079600, 11194519⟩⟩]⟩,
      ⟨⟨53, 64⟩, ⟨107, 128⟩, [
        ⟨⟨20689, 245760⟩, ⟨11, 128⟩, ⟨11, 20⟩, ⟨5, 8⟩, ⟨3, 5⟩, ⟨3, 25⟩, ⟨0, 1⟩, ⟨3, 8⟩, ⟨3448000, 195645599⟩⟩]⟩,
      ⟨⟨107, 128⟩, ⟨27, 32⟩, []⟩,
      ⟨⟨27, 32⟩, ⟨7, 8⟩, []⟩,
      ⟨⟨7, 8⟩, ⟨1, 1⟩, []⟩]⟩,
    ⟨⟨3, 2⟩, ⟨-3, 25⟩, none, [
      ⟨⟨0, 1⟩, ⟨1, 16⟩, [
        ⟨⟨0, 1⟩, ⟨717, 5120⟩, ⟨1, 20⟩, ⟨51, 100⟩, ⟨3, 5⟩, ⟨4, 25⟩, ⟨197, 125⟩, ⟨31561, 15625⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 16⟩, ⟨1, 8⟩, [
        ⟨⟨0, 1⟩, ⟨10583, 76800⟩, ⟨0, 1⟩, ⟨107, 200⟩, ⟨3, 5⟩, ⟨1, 5⟩, ⟨93, 100⟩, ⟨25399, 15000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 8⟩, ⟨3, 16⟩, [
        ⟨⟨0, 1⟩, ⟨10387, 76800⟩, ⟨1, 20⟩, ⟨53, 100⟩, ⟨3, 5⟩, ⟨9, 50⟩, ⟨509, 500⟩, ⟨1852187, 1125000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨3, 16⟩, ⟨1, 4⟩, [
        ⟨⟨0, 1⟩, ⟨3389, 25600⟩, ⟨3, 40⟩, ⟨27, 50⟩, ⟨3, 5⟩, ⟨9, 50⟩, ⟨1827, 2000⟩, ⟨385839, 250000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 4⟩, ⟨3, 8⟩, [
        ⟨⟨0, 1⟩, ⟨2483, 19200⟩, ⟨1, 10⟩, ⟨219, 400⟩, ⟨3, 5⟩, ⟨9, 50⟩, ⟨4, 5⟩, ⟨2894947, 2000000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨3, 8⟩, ⟨1, 2⟩, [
        ⟨⟨0, 1⟩, ⟨781, 6400⟩, ⟨1, 4⟩, ⟨5, 8⟩, ⟨13, 20⟩, ⟨1, 5⟩, ⟨39, 100⟩, ⟨859, 600⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 2⟩, ⟨5, 8⟩, [
        ⟨⟨0, 1⟩, ⟨2179, 19200⟩, ⟨7, 20⟩, ⟨253, 400⟩, ⟨13, 20⟩, ⟨9, 50⟩, ⟨87, 250⟩, ⟨2424243, 2000000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨5, 8⟩, ⟨3, 4⟩, [
        ⟨⟨0, 1⟩, ⟨1991, 19200⟩, ⟨2, 5⟩, ⟨13, 20⟩, ⟨13, 20⟩, ⟨9, 50⟩, ⟨0, 1⟩, ⟨4563, 5000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨3, 4⟩, ⟨13, 16⟩, [
        ⟨⟨0, 1⟩, ⟨2369, 25600⟩, ⟨2, 5⟩, ⟨241, 400⟩, ⟨3, 5⟩, ⟨7, 50⟩, ⟨13, 125⟩, ⟨3469969, 6000000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨13, 16⟩, ⟨7, 8⟩, [
        ⟨⟨0, 1⟩, ⟨6647, 153600⟩, ⟨4, 5⟩, ⟨291, 400⟩, ⟨7, 10⟩, ⟨7, 50⟩, ⟨203, 1500⟩, ⟨4961369, 6000000⟩, ⟨1, 1⟩⟩,
        ⟨⟨6647, 153600⟩, ⟨6647, 76800⟩, ⟨19, 40⟩, ⟨241, 400⟩, ⟨3, 5⟩, ⟨3, 25⟩, ⟨301, 2000⟩, ⟨249493, 500000⟩, ⟨193825, 292973⟩⟩]⟩,
      ⟨⟨7, 8⟩, ⟨15, 16⟩, [
        ⟨⟨0, 1⟩, ⟨1, 16⟩, ⟨7, 10⟩, ⟨67, 100⟩, ⟨13, 20⟩, ⟨3, 25⟩, ⟨3, 100⟩, ⟨261481, 562500⟩, ⟨3200, 3527⟩⟩]⟩,
      ⟨⟨15, 16⟩, ⟨1, 1⟩, [
        ⟨⟨0, 1⟩, ⟨1, 32⟩, ⟨9, 10⟩, ⟨19, 25⟩, ⟨7, 10⟩, ⟨7, 50⟩, ⟨0, 1⟩, ⟨35378, 46875⟩, ⟨250, 833⟩⟩]⟩]⟩]
theorem steps925N100Inf_valid : checkCascade (makeRayBand 100) ⟨9, 25⟩ steps925N100Inf = true := by
  decide

def steps38N4 : List StepCert := [
    ⟨⟨6, 5⟩, ⟨0, 1⟩, none, [
      ⟨⟨0, 1⟩, ⟨1, 4⟩, [
        ⟨⟨0, 1⟩, ⟨1, 4⟩, ⟨27, 40⟩, ⟨29, 40⟩, ⟨7, 10⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 4⟩, ⟨9, 32⟩, [
        ⟨⟨0, 1⟩, ⟨1, 16⟩, ⟨9, 10⟩, ⟨4, 5⟩, ⟨3, 4⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨25, 49⟩⟩]⟩,
      ⟨⟨9, 32⟩, ⟨5, 16⟩, [
        ⟨⟨0, 1⟩, ⟨5, 128⟩, ⟨9, 10⟩, ⟨4, 5⟩, ⟨3, 4⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨125, 441⟩⟩]⟩,
      ⟨⟨5, 16⟩, ⟨11, 32⟩, [
        ⟨⟨0, 1⟩, ⟨1, 64⟩, ⟨9, 10⟩, ⟨4, 5⟩, ⟨3, 4⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨5, 49⟩⟩]⟩,
      ⟨⟨11, 32⟩, ⟨3, 8⟩, []⟩,
      ⟨⟨3, 8⟩, ⟨1, 2⟩, []⟩,
      ⟨⟨1, 2⟩, ⟨1, 1⟩, []⟩]⟩]
theorem steps38N4_valid : checkCascade (makeIntervalBand 4 4) ⟨3, 8⟩ steps38N4 = true := by
  decide

def steps38N5 : List StepCert := [
    ⟨⟨13, 10⟩, ⟨-3, 50⟩, (some ⟨1, 1000⟩), [
      ⟨⟨0, 1⟩, ⟨1, 4⟩, [
        ⟨⟨0, 1⟩, ⟨3, 10⟩, ⟨23, 40⟩, ⟨37, 50⟩, ⟨3, 4⟩, ⟨2, 25⟩, ⟨0, 1⟩, ⟨2960609, 13125000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 4⟩, ⟨5, 16⟩, [
        ⟨⟨0, 1⟩, ⟨2, 15⟩, ⟨5, 8⟩, ⟨139, 200⟩, ⟨7, 10⟩, ⟨1, 50⟩, ⟨61, 600⟩, ⟨1069051, 13125000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨5, 16⟩, ⟨11, 32⟩, [
        ⟨⟨0, 1⟩, ⟨11, 120⟩, ⟨13, 20⟩, ⟨281, 400⟩, ⟨7, 10⟩, ⟨1, 50⟩, ⟨227, 6000⟩, ⟨473129, 13125000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨11, 32⟩, ⟨3, 8⟩, [
        ⟨⟨0, 1⟩, ⟨17, 240⟩, ⟨31, 40⟩, ⟨153, 200⟩, ⟨3, 4⟩, ⟨1, 25⟩, ⟨0, 1⟩, ⟨23409, 546875⟩, ⟨1088000, 1607393⟩⟩]⟩,
      ⟨⟨3, 8⟩, ⟨13, 32⟩, [
        ⟨⟨0, 1⟩, ⟨1, 20⟩, ⟨9, 10⟩, ⟨333, 400⟩, ⟨4, 5⟩, ⟨3, 50⟩, ⟨0, 1⟩, ⟨998001, 8750000⟩, ⟨1024000, 2506643⟩⟩]⟩,
      ⟨⟨13, 32⟩, ⟨7, 16⟩, [
        ⟨⟨0, 1⟩, ⟨7, 240⟩, ⟨9, 10⟩, ⟨333, 400⟩, ⟨4, 5⟩, ⟨3, 50⟩, ⟨0, 1⟩, ⟨998001, 8750000⟩, ⟨1792000, 8601679⟩⟩]⟩,
      ⟨⟨7, 16⟩, ⟨1, 2⟩, [
        ⟨⟨0, 1⟩, ⟨1, 120⟩, ⟨9, 10⟩, ⟨333, 400⟩, ⟨4, 5⟩, ⟨3, 50⟩, ⟨0, 1⟩, ⟨998001, 8750000⟩, ⟨4000, 75109⟩⟩]⟩,
      ⟨⟨1, 2⟩, ⟨1, 1⟩, []⟩]⟩,
    ⟨⟨7, 5⟩, ⟨-3, 25⟩, none, [
      ⟨⟨0, 1⟩, ⟨1, 2⟩, [
        ⟨⟨0, 1⟩, ⟨21, 4000⟩, ⟨9, 10⟩, ⟨323, 400⟩, ⟨17, 20⟩, ⟨1, 25⟩, ⟨1319, 500⟩, ⟨1056551, 546875⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 2⟩, ⟨1, 1⟩, []⟩]⟩]
theorem steps38N5_valid : checkCascade (makeIntervalBand 5 5) ⟨3, 8⟩ steps38N5 = true := by
  decide

def steps38N6 : List StepCert := [
    ⟨⟨13, 10⟩, ⟨-3, 50⟩, (some ⟨37, 1000⟩), [
      ⟨⟨0, 1⟩, ⟨1, 4⟩, [
        ⟨⟨1361, 12000⟩, ⟨1, 3⟩, ⟨9, 20⟩, ⟨279, 400⟩, ⟨7, 10⟩, ⟨1, 10⟩, ⟨0, 1⟩, ⟨233523, 1000000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 4⟩, ⟨5, 16⟩, [
        ⟨⟨20041, 192000⟩, ⟨17, 96⟩, ⟨3, 5⟩, ⟨141, 200⟩, ⟨7, 10⟩, ⟨3, 50⟩, ⟨0, 1⟩, ⟨536787, 6250000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨5, 16⟩, ⟨3, 8⟩, [
        ⟨⟨1523, 16000⟩, ⟨53, 384⟩, ⟨3, 5⟩, ⟨141, 200⟩, ⟨7, 10⟩, ⟨3, 50⟩, ⟨0, 1⟩, ⟨536787, 6250000⟩, ⟨65792, 100667⟩⟩]⟩,
      ⟨⟨3, 8⟩, ⟨49, 128⟩, [
        ⟨⟨1155409, 12288000⟩, ⟨19, 192⟩, ⟨5, 8⟩, ⟨57, 80⟩, ⟨7, 10⟩, ⟨3, 50⟩, ⟨0, 1⟩, ⟨87723, 1000000⟩, ⟨1615760, 33323507⟩⟩]⟩,
      ⟨⟨49, 128⟩, ⟨25, 64⟩, [
        ⟨⟨285281, 3072000⟩, ⟨289, 3072⟩, ⟨5, 8⟩, ⟨57, 80⟩, ⟨7, 10⟩, ⟨3, 50⟩, ⟨0, 1⟩, ⟨87723, 1000000⟩, ⟨952064, 82997183⟩⟩]⟩,
      ⟨⟨25, 64⟩, ⟨13, 32⟩, []⟩,
      ⟨⟨13, 32⟩, ⟨7, 16⟩, []⟩,
      ⟨⟨7, 16⟩, ⟨1, 2⟩, []⟩,
      ⟨⟨1, 2⟩, ⟨3, 4⟩, []⟩,
      ⟨⟨3, 4⟩, ⟨1, 1⟩, []⟩]⟩,
    ⟨⟨7, 5⟩, ⟨-3, 25⟩, none, [
      ⟨⟨0, 1⟩, ⟨1, 8⟩, [
        ⟨⟨0, 1⟩, ⟨9477, 64000⟩, ⟨1, 4⟩, ⟨267, 400⟩, ⟨7, 10⟩, ⟨7, 50⟩, ⟨14, 75⟩, ⟨13979483, 25000000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 8⟩, ⟨1, 4⟩, [
        ⟨⟨0, 1⟩, ⟨25171, 192000⟩, ⟨17, 40⟩, ⟨147, 200⟩, ⟨3, 4⟩, ⟨7, 50⟩, ⟨0, 1⟩, ⟨6794771, 12500000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 4⟩, ⟨3, 8⟩, [
        ⟨⟨0, 1⟩, ⟨21791, 192000⟩, ⟨11, 20⟩, ⟨303, 400⟩, ⟨3, 4⟩, ⟨3, 25⟩, ⟨0, 1⟩, ⟨2478843, 6250000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨3, 8⟩, ⟨7, 16⟩, [
        ⟨⟨0, 1⟩, ⟨24373, 256000⟩, ⟨23, 40⟩, ⟨279, 400⟩, ⟨7, 10⟩, ⟨3, 50⟩, ⟨1, 120⟩, ⟨241727, 1562500⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨7, 16⟩, ⟨1, 2⟩, [
        ⟨⟨0, 1⟩, ⟨23, 384⟩, ⟨9, 10⟩, ⟨83, 100⟩, ⟨4, 5⟩, ⟨2, 25⟩, ⟨6, 125⟩, ⟨193461, 781250⟩, ⟨14375, 29363⟩⟩]⟩,
      ⟨⟨1, 2⟩, ⟨5, 8⟩, [
        ⟨⟨0, 1⟩, ⟨1, 48⟩, ⟨9, 10⟩, ⟨313, 400⟩, ⟨3, 4⟩, ⟨1, 25⟩, ⟨87, 500⟩, ⟨277383, 1562500⟩, ⟨200, 1487⟩⟩]⟩,
      ⟨⟨5, 8⟩, ⟨3, 4⟩, []⟩,
      ⟨⟨3, 4⟩, ⟨1, 1⟩, []⟩]⟩]
theorem steps38N6_valid : checkCascade (makeIntervalBand 6 6) ⟨3, 8⟩ steps38N6 = true := by
  decide

def steps38N7 : List StepCert := [
    ⟨⟨13, 10⟩, ⟨-3, 50⟩, (some ⟨43, 1000⟩), [
      ⟨⟨0, 1⟩, ⟨1, 4⟩, [
        ⟨⟨1649, 12000⟩, ⟨5, 14⟩, ⟨13, 40⟩, ⟨51, 80⟩, ⟨13, 20⟩, ⟨1, 10⟩, ⟨0, 1⟩, ⟨2023, 10000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 4⟩, ⟨3, 8⟩, [
        ⟨⟨1907, 16000⟩, ⟨29, 140⟩, ⟨19, 40⟩, ⟨259, 400⟩, ⟨13, 20⟩, ⟨3, 50⟩, ⟨7, 125⟩, ⟨6676103, 56250000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨3, 8⟩, ⟨13, 32⟩, [
        ⟨⟨87961, 768000⟩, ⟨37, 280⟩, ⟨21, 40⟩, ⟨53, 80⟩, ⟨13, 20⟩, ⟨3, 50⟩, ⟨0, 1⟩, ⟨19663, 250000⟩, ⟨7573840, 31940319⟩⟩]⟩,
      ⟨⟨13, 32⟩, ⟨105, 256⟩, []⟩,
      ⟨⟨105, 256⟩, ⟨53, 128⟩, []⟩,
      ⟨⟨53, 128⟩, ⟨27, 64⟩, []⟩,
      ⟨⟨27, 64⟩, ⟨7, 16⟩, []⟩,
      ⟨⟨7, 16⟩, ⟨1, 2⟩, []⟩,
      ⟨⟨1, 2⟩, ⟨3, 4⟩, []⟩,
      ⟨⟨3, 4⟩, ⟨1, 1⟩, []⟩]⟩,
    ⟨⟨7, 5⟩, ⟨-3, 25⟩, none, [
      ⟨⟨0, 1⟩, ⟨1, 8⟩, [
        ⟨⟨0, 1⟩, ⟨11013, 64000⟩, ⟨1, 4⟩, ⟨271, 400⟩, ⟨7, 10⟩, ⟨4, 25⟩, ⟨14, 75⟩, ⟨7700294, 10546875⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 8⟩, ⟨1, 4⟩, [
        ⟨⟨0, 1⟩, ⟨29779, 192000⟩, ⟨13, 40⟩, ⟨17, 25⟩, ⟨7, 10⟩, ⟨7, 50⟩, ⟨17, 3000⟩, ⟨10434017, 21093750⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 4⟩, ⟨3, 8⟩, [
        ⟨⟨0, 1⟩, ⟨26399, 192000⟩, ⟨19, 40⟩, ⟨69, 100⟩, ⟨7, 10⟩, ⟨1, 10⟩, ⟨289, 1500⟩, ⟨652799, 1687500⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨3, 8⟩, ⟨7, 16⟩, [
        ⟨⟨0, 1⟩, ⟨30517, 256000⟩, ⟨23, 40⟩, ⟨7, 10⟩, ⟨7, 10⟩, ⟨2, 25⟩, ⟨1, 120⟩, ⟨180187, 843750⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨7, 16⟩, ⟨1, 2⟩, [
        ⟨⟨0, 1⟩, ⟨53, 1120⟩, ⟨9, 10⟩, ⟨67, 80⟩, ⟨4, 5⟩, ⟨1, 10⟩, ⟨6, 125⟩, ⟨34783, 90000⟩, ⟨1, 1⟩⟩,
        ⟨⟨53, 1120⟩, ⟨53, 560⟩, ⟨5, 8⟩, ⟨287, 400⟩, ⟨7, 10⟩, ⟨2, 25⟩, ⟨0, 1⟩, ⟨576583, 3515625⟩, ⟨13250, 27771⟩⟩]⟩,
      ⟨⟨1, 2⟩, ⟨9, 16⟩, [
        ⟨⟨0, 1⟩, ⟨2, 35⟩, ⟨7, 8⟩, ⟨311, 400⟩, ⟨3, 4⟩, ⟨3, 50⟩, ⟨11, 200⟩, ⟨8499673, 56250000⟩, ⟨128000, 240783⟩⟩]⟩,
      ⟨⟨9, 16⟩, ⟨5, 8⟩, [
        ⟨⟨0, 1⟩, ⟨11, 560⟩, ⟨9, 10⟩, ⟨157, 200⟩, ⟨3, 4⟩, ⟨3, 50⟩, ⟨0, 1⟩, ⟨172543, 1562500⟩, ⟨3520, 25671⟩⟩]⟩,
      ⟨⟨5, 8⟩, ⟨3, 4⟩, []⟩,
      ⟨⟨3, 4⟩, ⟨1, 1⟩, []⟩]⟩]
theorem steps38N7_valid : checkCascade (makeIntervalBand 7 7) ⟨3, 8⟩ steps38N7 = true := by
  decide

def steps38N8 : List StepCert := [
    ⟨⟨13, 10⟩, ⟨-3, 50⟩, (some ⟨47, 1000⟩), [
      ⟨⟨0, 1⟩, ⟨1, 4⟩, [
        ⟨⟨1841, 12000⟩, ⟨3, 8⟩, ⟨7, 20⟩, ⟨253, 400⟩, ⟨13, 20⟩, ⟨1, 10⟩, ⟨13, 250⟩, ⟨1201853, 3750000⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 4⟩, ⟨3, 8⟩, [
        ⟨⟨2163, 16000⟩, ⟨11, 48⟩, ⟨9, 20⟩, ⟨259, 400⟩, ⟨13, 20⟩, ⟨2, 25⟩, ⟨0, 1⟩, ⟨268324, 1953125⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨3, 8⟩, ⟨13, 32⟩, [
        ⟨⟨100249, 768000⟩, ⟨5, 32⟩, ⟨21, 40⟩, ⟨13, 20⟩, ⟨13, 20⟩, ⟨3, 50⟩, ⟨0, 1⟩, ⟨50479, 468750⟩, ⟨4740240, 10361227⟩⟩]⟩,
      ⟨⟨13, 32⟩, ⟨27, 64⟩, [
        ⟨⟨131267, 1024000⟩, ⟨53, 384⟩, ⟨21, 40⟩, ⟨13, 20⟩, ⟨13, 20⟩, ⟨3, 50⟩, ⟨0, 1⟩, ⟨50479, 468750⟩, ⟨743360, 5488483⟩⟩]⟩,
      ⟨⟨27, 64⟩, ⟨55, 128⟩, [
        ⟨⟨1560769, 12288000⟩, ⟨33, 256⟩, ⟨1, 2⟩, ⟨53, 80⟩, ⟨13, 20⟩, ⟨2, 25⟩, ⟨0, 1⟩, ⟨11236, 78125⟩, ⟨8920704, 380996479⟩⟩]⟩,
      ⟨⟨55, 128⟩, ⟨7, 16⟩, []⟩,
      ⟨⟨7, 16⟩, ⟨15, 32⟩, []⟩,
      ⟨⟨15, 32⟩, ⟨1, 2⟩, []⟩,
      ⟨⟨1, 2⟩, ⟨5, 8⟩, []⟩,
      ⟨⟨5, 8⟩, ⟨3, 4⟩, []⟩,
      ⟨⟨3, 4⟩, ⟨1, 1⟩, []⟩]⟩,
    ⟨⟨7, 5⟩, ⟨-3, 25⟩, none, [
      ⟨⟨0, 1⟩, ⟨1, 8⟩, [
        ⟨⟨0, 1⟩, ⟨12037, 64000⟩, ⟨9, 40⟩, ⟨17, 25⟩, ⟨7, 10⟩, ⟨9, 50⟩, ⟨7, 250⟩, ⟨1541926, 1953125⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 8⟩, ⟨1, 4⟩, [
        ⟨⟨0, 1⟩, ⟨32851, 192000⟩, ⟨13, 40⟩, ⟨277, 400⟩, ⟨7, 10⟩, ⟨4, 25⟩, ⟨17, 3000⟩, ⟨7419109, 11718750⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨1, 4⟩, ⟨3, 8⟩, [
        ⟨⟨0, 1⟩, ⟨29471, 192000⟩, ⟨9, 20⟩, ⟨69, 100⟩, ⟨7, 10⟩, ⟨3, 25⟩, ⟨13, 250⟩, ⟨953009, 1953125⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨3, 8⟩, ⟨7, 16⟩, [
        ⟨⟨0, 1⟩, ⟨34613, 256000⟩, ⟨23, 40⟩, ⟨71, 100⟩, ⟨7, 10⟩, ⟨1, 10⟩, ⟨1, 120⟩, ⟨124109, 468750⟩, ⟨1, 1⟩⟩]⟩,
      ⟨⟨7, 16⟩, ⟨1, 2⟩, [
        ⟨⟨0, 1⟩, ⟨23, 384⟩, ⟨13, 20⟩, ⟨57, 80⟩, ⟨7, 10⟩, ⟨2, 25⟩, ⟨49, 3000⟩, ⟨84101, 468750⟩, ⟨1, 1⟩⟩,
        ⟨⟨23, 384⟩, ⟨23, 256⟩, ⟨13, 20⟩, ⟨57, 80⟩, ⟨7, 10⟩, ⟨2, 25⟩, ⟨49, 3000⟩, ⟨84101, 468750⟩, ⟨43125, 52114⟩⟩,
        ⟨⟨23, 256⟩, ⟨23, 192⟩, ⟨23, 40⟩, ⟨71, 100⟩, ⟨7, 10⟩, ⟨1, 10⟩, ⟨0, 1⟩, ⟨20164, 78125⟩, ⟨14375, 44326⟩⟩]⟩,
      ⟨⟨1, 2⟩, ⟨17, 32⟩, [
        ⟨⟨0, 1⟩, ⟨1, 24⟩, ⟨7, 8⟩, ⟨63, 80⟩, ⟨3, 4⟩, ⟨2, 25⟩, ⟨11, 200⟩, ⟨38627, 156250⟩, ⟨1, 1⟩⟩,
        ⟨⟨1, 24⟩, ⟨1, 16⟩, ⟨3, 4⟩, ⟨289, 400⟩, ⟨7, 10⟩, ⟨3, 50⟩, ⟨3, 25⟩, ⟨1501689, 7812500⟩, ⟨480000, 1136849⟩⟩,
        ⟨⟨1, 16⟩, ⟨1, 12⟩, ⟨13, 20⟩, ⟨57, 80⟩, ⟨7, 10⟩, ⟨2, 25⟩, ⟨0, 1⟩, ⟨12996, 78125⟩, ⟨80000, 432283⟩⟩]⟩,
      ⟨⟨17, 32⟩, ⟨35, 64⟩, [
        ⟨⟨0, 1⟩, ⟨25, 384⟩, ⟨3, 4⟩, ⟨289, 400⟩, ⟨7, 10⟩, ⟨3, 50⟩, ⟨0, 1⟩, ⟨751689, 7812500⟩, ⟨640000, 884379⟩⟩]⟩,
      ⟨⟨35, 64⟩, ⟨9, 16⟩, [
        ⟨⟨0, 1⟩, ⟨43, 768⟩, ⟨31, 40⟩, ⟨73, 100⟩, ⟨7, 10⟩, ⟨3, 50⟩, ⟨0, 1⟩, ⟨191844, 1953125⟩, ⟨344000, 607869⟩⟩]⟩,
      ⟨⟨9, 16⟩, ⟨19, 32⟩, [
        ⟨⟨0, 1⟩, ⟨3, 64⟩, ⟨9, 10⟩, ⟨159, 200⟩, ⟨3, 4⟩, ⟨2, 25⟩, ⟨0, 1⟩, ⟨404496, 1953125⟩, ⟨480000, 1093721⟩⟩]⟩,
      ⟨⟨19, 32⟩, ⟨5, 8⟩, [
        ⟨⟨0, 1⟩, ⟨11, 384⟩, ⟨9, 10⟩, ⟨291, 400⟩, ⟨7, 10⟩, ⟨1, 50⟩, ⟨26, 125⟩, ⟨1384681, 7812500⟩, ⟨4400, 19113⟩⟩]⟩,
      ⟨⟨5, 8⟩, ⟨11, 16⟩, [
        ⟨⟨0, 1⟩, ⟨1, 96⟩, ⟨9, 10⟩, ⟨299, 400⟩, ⟨7, 10⟩, ⟨1, 25⟩, ⟨0, 1⟩, ⟨89401, 1953125⟩, ⟨8000, 107187⟩⟩]⟩,
      ⟨⟨11, 16⟩, ⟨3, 4⟩, []⟩,
      ⟨⟨3, 4⟩, ⟨1, 1⟩, []⟩]⟩]
theorem steps38N8_valid : checkCascade (makeIntervalBand 8 8) ⟨3, 8⟩ steps38N8 = true := by
  decide

/-! ## Main Second Pinching Theorems (`S > (25 / 16) n` for `n ≥ 4`, `S > (8 / 5) n` for `4 ≤ n ≤ 8`) -/

/-- **All-Dimensions Improved Second Pinching Theorem for Complete CSC Minimal Hypersurfaces
(`S > (25 / 16) n = 1.5625 n` for all `n ≥ 4`)**:
every complete minimal hypersurface `M : CompleteCSCMinimalHypersurfaceModel n S` (`n ≥ 4`) in the
unit sphere `𝕊ⁿ⁺¹(1)` with constant squared second-fundamental-form norm `S > n` satisfies
`S > (25 / 16) n`, strictly improving the `S > (3 / 2) n = 1.5000 n` world record of
Cheng–Li–Wei–Yin (`arXiv:2610.05276v2`, October 2026) in every dimension `n ≥ 4`. -/
theorem second_gap_gt_25_div_16 {n : ℕ} {S : ℝ} (hn : 4 ≤ n)
    (M : CompleteCSCMinimalHypersurfaceModel n S) (hnS : (n : ℝ) < S) :
    (25 / 16 : ℝ) * (n : ℝ) < S := by
  have hn_pos : 0 < n := by omega
  have hS : 0 < S := lt_trans (by exact_mod_cast hn_pos) hnS
  refine gt_25_div_16_of_t_gt hS ?_
  by_cases h4 : n ≤ 4
  · have hEq : n = 4 := by omega
    subst hEq
    exact checkCascade_sound M (bandValid_interval 4 4 4 (by omega) (by omega) (by omega))
      hnS steps925N4_valid
  · by_cases h5 : n ≤ 5
    · have hEq : n = 5 := by omega
      subst hEq
      exact checkCascade_sound M (bandValid_interval 5 5 5 (by omega) (by omega) (by omega))
        hnS steps925N5_valid
    · by_cases h6 : n ≤ 6
      · have hEq : n = 6 := by omega
        subst hEq
        exact checkCascade_sound M (bandValid_interval 6 6 6 (by omega) (by omega) (by omega))
          hnS steps925N6_valid
      · by_cases h7 : n ≤ 7
        · have hEq : n = 7 := by omega
          subst hEq
          exact checkCascade_sound M (bandValid_interval 7 7 7 (by omega) (by omega) (by omega))
            hnS steps925N7_valid
        · by_cases h8 : n ≤ 8
          · have hEq : n = 8 := by omega
            subst hEq
            exact checkCascade_sound M (bandValid_interval 8 8 8 (by omega) (by omega) (by omega))
              hnS steps925N8_valid
          · by_cases h11 : n ≤ 11
            · exact checkCascade_sound M
                (bandValid_interval 9 11 n (by omega) (by omega) h11)
                hnS steps925N9To11_valid
            · by_cases h15 : n ≤ 15
              · exact checkCascade_sound M
                  (bandValid_interval 12 15 n (by omega) (by omega) h15)
                  hnS steps925N12To15_valid
              · by_cases h23 : n ≤ 23
                · exact checkCascade_sound M
                    (bandValid_interval 16 23 n (by omega) (by omega) h23)
                    hnS steps925N16To23_valid
                · by_cases h31 : n ≤ 31
                  · exact checkCascade_sound M
                      (bandValid_interval 24 31 n (by omega) (by omega) h31)
                      hnS steps925N24To31_valid
                  · by_cases h43 : n ≤ 43
                    · exact checkCascade_sound M
                        (bandValid_interval 32 43 n (by omega) (by omega) h43)
                        hnS steps925N32To43_valid
                    · by_cases h99 : n ≤ 99
                      · exact checkCascade_sound M
                          (bandValid_interval 44 99 n (by omega) (by omega) h99)
                          hnS steps925N44To99_valid
                      · exact checkCascade_sound M
                          (bandValid_ray 100 n (by omega) (by omega))
                          hnS steps925N100Inf_valid

/-- **All-Dimensions Improved Second Pinching Theorem for Closed (Compact) CSC Minimal
Hypersurfaces (`S > (25 / 16) n = 1.5625 n` for all `n ≥ 4`)**. -/
theorem compact_second_gap_gt_25_div_16 {n : ℕ} {S : ℝ} (hn : 4 ≤ n)
    (M : CompactCSCMinimalHypersurfaceModel n S) (hnS : (n : ℝ) < S) :
    (25 / 16 : ℝ) * (n : ℝ) < S :=
  second_gap_gt_25_div_16 hn M.toCompleteModel hnS

/-- **Low-Dimension Improved Second Pinching Theorem (`S > (8 / 5) n = 1.6000 n` for `4 ≤ n ≤ 8`)**:
every complete minimal hypersurface `M : CompleteCSCMinimalHypersurfaceModel n S` with
`4 ≤ n ≤ 8` and `S > n` satisfies `S > (8 / 5) n`. -/
theorem second_gap_gt_8_div_5_of_le_8 {n : ℕ} {S : ℝ} (hn4 : 4 ≤ n) (hn8 : n ≤ 8)
    (M : CompleteCSCMinimalHypersurfaceModel n S) (hnS : (n : ℝ) < S) :
    (8 / 5 : ℝ) * (n : ℝ) < S := by
  have hn_pos : 0 < n := by omega
  have hS : 0 < S := lt_trans (by exact_mod_cast hn_pos) hnS
  refine gt_8_div_5_of_t_gt hS ?_
  have hcases : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · exact checkCascade_sound M (bandValid_interval 4 4 4 (by omega) (by omega) (by omega))
      hnS steps38N4_valid
  · exact checkCascade_sound M (bandValid_interval 5 5 5 (by omega) (by omega) (by omega))
      hnS steps38N5_valid
  · exact checkCascade_sound M (bandValid_interval 6 6 6 (by omega) (by omega) (by omega))
      hnS steps38N6_valid
  · exact checkCascade_sound M (bandValid_interval 7 7 7 (by omega) (by omega) (by omega))
      hnS steps38N7_valid
  · exact checkCascade_sound M (bandValid_interval 8 8 8 (by omega) (by omega) (by omega))
      hnS steps38N8_valid

/-- **Low-Dimension Improved Second Pinching Theorem for Closed CSC Minimal Hypersurfaces
(`S > (8 / 5) n = 1.6000 n` for `4 ≤ n ≤ 8`)**. -/
theorem compact_second_gap_gt_8_div_5_of_le_8 {n : ℕ} {S : ℝ} (hn4 : 4 ≤ n) (hn8 : n ≤ 8)
    (M : CompactCSCMinimalHypersurfaceModel n S) (hnS : (n : ℝ) < S) :
    (8 / 5 : ℝ) * (n : ℝ) < S :=
  second_gap_gt_8_div_5_of_le_8 hn4 hn8 M.toCompleteModel hnS

/-- **Unified First-and-Second Gap Pinching Dichotomy (`S = 0 ∨ S = n ∨ S > (25 / 16) n`)**:
on any complete CSC minimal hypersurface `M : CompleteCSCMinimalHypersurfaceModel n S` of dimension
`n ≥ 4`, either `S = 0`, `S = n`, or `S > (25 / 16) n`. -/
theorem csc_minimal_hypersurface_pinching_dichotomy {n : ℕ} {S : ℝ} (hn : 4 ≤ n)
    (M : CompleteCSCMinimalHypersurfaceModel n S) :
    S = 0 ∨ S = (n : ℝ) ∨ (25 / 16 : ℝ) * (n : ℝ) < S := by
  by_cases hle : S ≤ (n : ℝ)
  · rcases simons_first_gap_complete M hle with h0 | hnEq
    · exact Or.inl h0
    · exact Or.inr (Or.inl hnEq)
  · push Not at hle
    exact Or.inr (Or.inr (second_gap_gt_25_div_16 hn M hle))

/-- **Low-Dimension Unified Pinching Dichotomy (`S = 0 ∨ S = n ∨ S > (8 / 5) n` for `4 ≤ n ≤ 8`)**. -/
theorem csc_minimal_hypersurface_low_dim_pinching_dichotomy {n : ℕ} {S : ℝ}
    (hn4 : 4 ≤ n) (hn8 : n ≤ 8) (M : CompleteCSCMinimalHypersurfaceModel n S) :
    S = 0 ∨ S = (n : ℝ) ∨ (8 / 5 : ℝ) * (n : ℝ) < S := by
  by_cases hle : S ≤ (n : ℝ)
  · rcases simons_first_gap_complete M hle with h0 | hnEq
    · exact Or.inl h0
    · exact Or.inr (Or.inl hnEq)
  · push Not at hle
    exact Or.inr (Or.inr (second_gap_gt_8_div_5_of_le_8 hn4 hn8 M hle))

end TruthMines.ChernMinimalHypersurfaceSecondGap
