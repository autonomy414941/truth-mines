module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Statement: 3D Navier–Stokes Octahedral Orbit Stretching and A Posteriori Grönwall Criteria
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.NavierStokes3DOrbitAndAPosteriori

/-- A 3D integer Fourier mode `k ∈ ℤ³`. -/
abbrev Wavevector : Type := Fin 3 → ℤ

/-- Squared Euclidean wavenumber `|k|² = k₀² + k₁² + k₂²`. -/
def waveNormSq (k : Wavevector) : ℕ :=
  (k 0).natAbs ^ 2 + (k 1).natAbs ^ 2 + (k 2).natAbs ^ 2

/-- Cubic (`ℓ^∞`) wavenumber `|k|_∞ = max(|k₀|, |k₁|, |k₂|)`. -/
def waveSupNorm (k : Wavevector) : ℕ :=
  max (k 0).natAbs (max (k 1).natAbs (k 2).natAbs)

/-- Elements of the full octahedral group `O_h = S₃ ⋉ (ℤ/2ℤ)³` of signed coordinate permutations. -/
abbrev OctahedralElem : Type := Equiv.Perm (Fin 3) × (Fin 3 → Bool)

/-- Signed coordinate permutation action of `O_h` on `ℤ³`. -/
def octAct (g : OctahedralElem) (k : Wavevector) : Wavevector :=
  fun i => if g.2 i then -k (g.1 i) else k (g.1 i)

/-- The `O_h`-orbit of a wavevector `k ∈ ℤ³`. -/
def octOrbit (k : Wavevector) : Finset Wavevector :=
  Finset.univ.image (fun g : OctahedralElem => octAct g k)

/-- Box `[-N, N]³ ⊂ ℤ³` including `0`. -/
def fullBox (N : ℕ) : Finset Wavevector :=
  Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(N : ℤ)) (N : ℤ))

/-- Cubic Fourier–Galerkin lattice `Λ_N^cube = {k ∈ ℤ³ \ {0} : |k|_∞ ≤ N}`. -/
def cubicLattice (N : ℕ) : Finset Wavevector :=
  (fullBox N).erase 0

/-- Spherical Fourier–Galerkin lattice `Λ_N^sph = {k ∈ ℤ³ \ {0} : |k|² ≤ N²}`. -/
def sphericalLattice (N : ℕ) : Finset Wavevector :=
  (cubicLattice N).filter (fun k => waveNormSq k ≤ N ^ 2)

/-- An `O_h`-invariant nonzero finite Fourier truncation domain `D ⊂ ℤ³ \ {0}`. -/
def IsOctahedralTruncation (D : Finset Wavevector) : Prop :=
  (0 : Wavevector) ∉ D ∧ ∀ g : OctahedralElem, ∀ k ∈ D, octAct g k ∈ D

/-- Quotient orbit set `O(D) = D / O_h` of an `O_h`-invariant truncation `D`. -/
def orbitSet (D : Finset Wavevector) : Finset (Finset Wavevector) :=
  D.image octOrbit

/-- Number of ordered triads `(k, p, k - p)` with `k ∈ α`, `p ∈ β`, and `k - p ∈ D`. -/
def orbitTriadCount (D α β : Finset Wavevector) : ℕ :=
  ((α ×ˢ β).filter (fun kp => kp.1 - kp.2 ∈ D)).card

/-- Unweighted square-root incidence row sum `∑_{β ∈ O(D)} √Γ^D(α, β)`. -/
noncomputable def orbitTriadSqrtSum (D α : Finset Wavevector) : ℝ :=
  ∑ β ∈ orbitSet D, Real.sqrt (orbitTriadCount D α β : ℝ)

/-- Maximum orbit-triad square-root sum `S^D = max_{α ∈ O(D)} ∑_{β ∈ O(D)} √Γ^D(α, β)`. -/
noncomputable def maxOrbitTriadSqrtSum (D : Finset Wavevector) : ℝ :=
  if h : (orbitSet D).Nonempty then
    (orbitSet D).sup' h (orbitTriadSqrtSum D)
  else 0

/-- Diagonal orbit-triad sum `D^D = ∑_{α ∈ O(D)} Γ^D(α, α)`. -/
def diagonalOrbitTriadSum (D : Finset Wavevector) : ℕ :=
  ∑ α ∈ orbitSet D, orbitTriadCount D α α

/-- Signed face `(j, σ)` of the shifted box `k + [-N, N]³`. -/
abbrev BoxFace : Type := Fin 3 × Bool

/-- Inward face-height `h_f(p, k)` from signed face `f`. -/
def inwardFaceHeight (N : ℕ) (k p : Wavevector) (f : BoxFace) : ℤ :=
  if f.2 then k f.1 + (N : ℤ) - p f.1
  else p f.1 - (k f.1 - (N : ℤ))

/-- Lexicographically first signed face attaining `min_f h_f(p, k)`. -/
def minimizingBoxFace (N : ℕ) (k p : Wavevector) : BoxFace :=
  ([(0, false), (1, true), (1, false), (2, true), (2, false)] : List BoxFace).foldl
    (fun best f => if inwardFaceHeight N k p f < inwardFaceHeight N k p best then f else best)
    (0, true)

/-- Dyadic height scale `H(p)`. -/
def dyadicFaceScale (N : ℕ) (k p : Wavevector) : ℕ :=
  2 ^ Nat.log 2 (inwardFaceHeight N k p (minimizingBoxFace N k p)).toNat

/-- Shell slice `A_r(k) = {p ∈ Λ_N^cube : |p|² = r ∧ k - p ∈ Λ_N^cube}`. -/
def shellSlice (N : ℕ) (k : Wavevector) (r : ℕ) : Finset Wavevector :=
  (cubicLattice N).filter (fun p => waveNormSq p = r ∧ k - p ∈ cubicLattice N)

/-- Normalized face patch `A_{r, f, H}(k)`. -/
def normalizedFacePatch (N : ℕ) (k : Wavevector) (f : BoxFace) (H r : ℕ) : Finset Wavevector :=
  (shellSlice N k r).filter (fun p => minimizingBoxFace N k p = f ∧ dyadicFaceScale N k p = H)

/-- Active shell-radius set `R_{f, H}(k) = {r ∈ R_N : A_{r, f, H}(k) ≠ ∅}`. -/
def activePatchShellRadii (N : ℕ) (k : Wavevector) (f : BoxFace) (H : ℕ) : Finset ℕ :=
  ((cubicLattice N).image waveNormSq).filter
    (fun r => (normalizedFacePatch N k f H r).Nonempty)

/-- A 3D complex Fourier velocity field `û : ℤ³ → ℂ³`. -/
abbrev FourierVelocity : Type := Wavevector → (Fin 3 → ℂ)

/-- Modewise Fourier incompressibility `k · û_k = 0` on `D`. -/
def IsDivergenceFree (D : Finset Wavevector) (u : FourierVelocity) : Prop :=
  ∀ k ∈ D, ∑ j : Fin 3, (k j : ℂ) * u k j = 0

/-- Hermitian reality symmetry `û_{-k} = conj(û_k)` on `D`. -/
def IsRealitySymmetric (D : Finset Wavevector) (u : FourierVelocity) : Prop :=
  ∀ k ∈ D, ∀ j : Fin 3, u (-k) j = starRingEnd ℂ (u k j)

/-- Squared Euclidean amplitude `|û_k|² = ∑_{j=0}^2 |û_{k, j}|²` of Fourier mode `k`. -/
def modeNormSq (u : FourierVelocity) (k : Wavevector) : ℝ :=
  ∑ j : Fin 3, Complex.normSq (u k j)

/-- Homogeneous `H^s(𝕋³)` norm squared `‖u‖_{H^s}² = ∑_{k ∈ D} |k|^(2s) |û_k|²` on `D`. -/
noncomputable def sobolevNormSq (D : Finset Wavevector) (s : ℝ) (u : FourierVelocity) : ℝ :=
  ∑ k ∈ D, ((waveNormSq k : ℝ) ^ s) * modeNormSq u k

/-- Exact Fourier-side Leray projector `P(k) w = w - ((k · w) / |k|²) k` (`k ≠ 0`; `0` at `k = 0`). -/
noncomputable def fourierLerayProj (k : Wavevector) (w : Fin 3 → ℂ) : Fin 3 → ℂ :=
  if waveNormSq k = 0 then 0
  else fun j => w j - ((∑ l : Fin 3, (k l : ℂ) * w l) / (waveNormSq k : ℂ)) * (k j : ℂ)

/-- Kiriukhin's printed scalar-dot model triad coefficient. -/
noncomputable def triadEnstrophyTransfer (u : FourierVelocity) (k p : Wavevector) : ℝ :=
  let q := k - p
  let conv : Fin 3 → ℂ := fun j => (q j : ℂ) * (∑ m : Fin 3, u p m * u q m)
  (waveNormSq k : ℝ) *
    (∑ j : Fin 3, starRingEnd ℂ (u k j) * (-Complex.I * fourierLerayProj k conv j)).re

/-- Total truncated enstrophy `Z_D(u) = (1 / 2) ∑_{k ∈ D} |k|² |û_k|²`. -/
noncomputable def totalEnstrophy (D : Finset Wavevector) (u : FourierVelocity) : ℝ :=
  (1 / 2) * ∑ k ∈ D, (waveNormSq k : ℝ) * modeNormSq u k

/-- Raw orbit-level enstrophy transfer matrix `M_{α, β}(u)` on `O(D)`. -/
noncomputable def rawOrbitTransfer
    (D : Finset Wavevector) (u : FourierVelocity) (α β : Finset Wavevector) : ℝ :=
  (1 / (α.card : ℝ)) *
    ∑ k ∈ α, ∑ p ∈ β.filter (fun p => k - p ∈ D), triadEnstrophyTransfer u k p

/-- Symmetric orbit-level stretching matrix `V_{α, β}(u) = (M_{α, β}(u) + M_{β, α}(u)) / 2`. -/
noncomputable def symOrbitStretching
    (D : Finset Wavevector) (u : FourierVelocity) (α β : Finset Wavevector) : ℝ :=
  (rawOrbitTransfer D u α β + rawOrbitTransfer D u β α) / 2

/-- Matrix row-sum `ℓ^∞` norm `‖B‖_∞ = max_{α ∈ O(D)} ∑_{β ∈ O(D)} |B_{α, β}|`. -/
noncomputable def orbitMatrixInfNorm
    (D : Finset Wavevector) (B : Finset Wavevector → Finset Wavevector → ℝ) : ℝ :=
  if h : (orbitSet D).Nonempty then
    (orbitSet D).sup' h (fun α => ∑ β ∈ orbitSet D, |B α β|)
  else 0

/-- Matrix column-sum `ℓ¹` norm `‖B^T‖_∞ = max_{β ∈ O(D)} ∑_{α ∈ O(D)} |B_{α, β}|`. -/
noncomputable def orbitColumnInfNorm
    (D : Finset Wavevector) (B : Finset Wavevector → Finset Wavevector → ℝ) : ℝ :=
  orbitMatrixInfNorm D (fun β α => B α β)

/-- Exact Rayleigh–Ritz spectral radius `ρ(V) = sup_{x ≠ 0} |x^T V x| / (x^T x)` on `O(D)`. -/
noncomputable def orbitSymSpectralRadius
    (D : Finset Wavevector) (V : Finset Wavevector → Finset Wavevector → ℝ) : ℝ :=
  sSup ({0} ∪ {q : ℝ | ∃ x : Finset Wavevector → ℝ,
    0 < (∑ α ∈ orbitSet D, (x α) ^ 2) ∧
    q = |∑ α ∈ orbitSet D, ∑ β ∈ orbitSet D, x α * V α β * x β| /
          (∑ α ∈ orbitSet D, (x α) ^ 2)})

/-- Orbit-level critical viscosity threshold ratio `ν_c*(N; u) = ρ(V_D(u)) / N²`. -/
noncomputable def criticalThresholdRatio
    (N : ℕ) (D : Finset Wavevector) (u : FourierVelocity) : ℝ :=
  orbitSymSpectralRadius D (symOrbitStretching D u) / ((N : ℝ) ^ 2)

/-- Nonlinear amplification polynomial `Φ(R) = B₁ R^β₁ + B₂ R^β₂`. -/
noncomputable def bgtPhi (B₁ B₂ β₁ β₂ R : ℝ) : ℝ :=
  B₁ * R ^ β₁ + B₂ * R ^ β₂

/-- Brunk–Giesselmann–Tscherpel Condition (42) left-hand side (`arXiv:2509.25105v1`, Theorem 15). -/
noncomputable def bgtCondition42LHS (T' B₁ B₂ A M : ℝ) : ℝ :=
  8 * (1 + T') * bgtPhi B₁ B₂ (2 / 3) (1 / 3) (8 * A * M)

/-- Sharpened dissipation-absorption left-hand side replacing Condition (42). -/
noncomputable def sharpenedBGTConditionLHS (T' B₁ B₂ A M : ℝ) : ℝ :=
  2 * (1 + T') * bgtPhi B₁ B₂ (2 / 3) (1 / 3) (2 * A * M)

/-- Log-free (`c = 0`) settlement of both interpretations of Kiriukhin's spherical Conjecture 13.5
and refutation of the linear `O(N H)` face-patch shell-window bound. -/
def Claim.kiriukhinSphericalIncidenceAndFacePatchResolution : Prop :=
  (∀ N : ℕ, (orbitSet (cubicLattice N)).card = Nat.choose (N + 3) 3 - 1) ∧
  (∀ N : ℕ, 8 ≤ N →
    ((1 : ℝ) / 250) * (N : ℝ) ^ 3 ≤ maxOrbitTriadSqrtSum (sphericalLattice N) ∧
    maxOrbitTriadSqrtSum (sphericalLattice N) ≤ 30 * (N : ℝ) ^ 3) ∧
  (diagonalOrbitTriadSum (sphericalLattice 2) = 126 ∧
    ∀ N : ℕ, 8 ≤ N →
      ((1 : ℝ) / 170) * (N : ℝ) ^ 3 ≤ (diagonalOrbitTriadSum (sphericalLattice N) : ℝ) ∧
      (diagonalOrbitTriadSum (sphericalLattice N) : ℝ) ≤ 547 * (N : ℝ) ^ 3) ∧
  (¬ ∃ C : ℝ, 0 < C ∧
    ∀ N : ℕ, 2 ≤ N → ∀ k ∈ cubicLattice N, ∀ f : BoxFace, ∀ j : ℕ, 2 ^ j ≤ N →
      ((activePatchShellRadii N k f (2 ^ j)).card : ℝ) ≤
        C * ((N * (2 ^ j) + 1 : ℕ) : ℝ))

/-- Uniform `s ≥ 1` two-sided symmetrized bounds, settlement of Remark 5.9, and exact Onsager
`s = 1 / 3` deterministic subcriticality dichotomy for Kiriukhin's printed scalar-dot orbit matrix. -/
def Claim.deterministicOrbitStretchingAndOnsagerThreshold : Prop :=
  (∀ (D : Finset Wavevector), IsOctahedralTruncation D →
    ∀ (s M : ℝ), 1 ≤ s → 0 ≤ M →
    ∀ (u : FourierVelocity), IsDivergenceFree D u → sobolevNormSq D s u ≤ M ^ 2 →
      orbitMatrixInfNorm D (rawOrbitTransfer D u) ≤ 2 * M ^ 3 ∧
      orbitColumnInfNorm D (rawOrbitTransfer D u) ≤ (7 / 3) * M ^ 3 ∧
      orbitMatrixInfNorm D (symOrbitStretching D u) ≤ (13 / 6) * M ^ 3 ∧
      orbitSymSpectralRadius D (symOrbitStretching D u) ≤ (13 / 6) * M ^ 3) ∧
  ((∀ N : ℕ, 1 ≤ N → ∀ u : FourierVelocity,
      IsDivergenceFree (cubicLattice N) u → totalEnstrophy (cubicLattice N) u ≤ 1 →
      orbitSymSpectralRadius (cubicLattice N) (symOrbitStretching (cubicLattice N) u) ≤
        (13 / 3) * Real.sqrt 2 ∧
      orbitMatrixInfNorm (cubicLattice N) (symOrbitStretching (cubicLattice N) u) ≤
        (13 / 3) * Real.sqrt 2 ∧
      criticalThresholdRatio N (cubicLattice N) u ≤ ((13 / 3) * Real.sqrt 2) / ((N : ℝ) ^ 2)) ∧
   (∀ N : ℕ, 2 ≤ N → ∃ u : FourierVelocity,
      IsDivergenceFree (cubicLattice N) u ∧ IsRealitySymmetric (cubicLattice N) u ∧
      totalEnstrophy (cubicLattice N) u ≤ 1 ∧
      Real.sqrt 2 / 10500 ≤
        orbitSymSpectralRadius (cubicLattice N) (symOrbitStretching (cubicLattice N) u))) ∧
  (∀ (N : ℕ), 2 ≤ N → ∀ (s M : ℝ), 0 ≤ s → s ≤ 1 → 0 ≤ M →
    (∀ u : FourierVelocity, IsDivergenceFree (cubicLattice N) u →
      sobolevNormSq (cubicLattice N) s u ≤ M ^ 2 →
      criticalThresholdRatio N (cubicLattice N) u ≤
        (52 / 3) * M ^ 3 * ((N : ℝ) ^ (1 - 3 * s))) ∧
    (∃ u : FourierVelocity, IsDivergenceFree (cubicLattice N) u ∧
      IsRealitySymmetric (cubicLattice N) u ∧ sobolevNormSq (cubicLattice N) s u ≤ M ^ 2 ∧
      (1 / 21000) * M ^ 3 * ((N : ℝ) ^ (1 - 3 * s)) ≤
        criticalThresholdRatio N (cubicLattice N) u))

/-- Comparison of the sharpened `2`-factor scalar smallness condition against BGT Condition (42). -/
def Claim.sharpenedBGTConditionComparison : Prop :=
  ∀ (T' B₁ B₂ A M : ℝ), 0 ≤ T' → 0 ≤ B₁ → 0 ≤ B₂ → 0 < A → 0 < M →
    sharpenedBGTConditionLHS T' B₁ B₂ A M ≤ ((1 : ℝ) / 6) * bgtCondition42LHS T' B₁ B₂ A M ∧
    (B₂ = 0 → 0 < B₁ →
      sharpenedBGTConditionLHS T' B₁ 0 A M < ((1 : ℝ) / 10) * bgtCondition42LHS T' B₁ 0 A M)

/-- Two-factor envelope-Grönwall stability criterion sharpening BGT Lemma 14 / Condition (42). -/
def Claim.sharpened_bgt_two_factor_criterion : Prop :=
  ∀ {T' A B₁ B₂ : ℝ} {g₁ g₂ α : ℝ → ℝ},
    0 ≤ T' → 0 ≤ A → 0 ≤ B₁ → 0 ≤ B₂ →
    ContinuousOn g₁ (Set.Icc 0 T') →
    MeasureTheory.IntegrableOn g₂ (Set.Icc 0 T') MeasureTheory.volume →
    ContinuousOn α (Set.Icc 0 T') →
    (∀ s ∈ Set.Icc 0 T', 0 ≤ g₁ s) →
    (∀ s ∈ Set.Icc 0 T', 0 ≤ g₂ s) →
    (∀ s ∈ Set.Icc 0 T', 0 ≤ α s) →
    (∀ τ ∈ Set.Icc 0 T', ∀ R' : ℝ, 0 ≤ R' → (∀ s ∈ Set.Icc 0 τ, g₁ s ≤ R') →
      ∀ t ∈ Set.Icc 0 τ,
        g₁ t + (∫ s in (0 : ℝ)..t, g₂ s) ≤
          A + (∫ s in (0 : ℝ)..t, α s * g₁ s) +
            bgtPhi B₁ B₂ (2 / 3) (1 / 3) R' * ∫ s in (0 : ℝ)..t, (g₁ s + g₂ s)) →
    sharpenedBGTConditionLHS T' B₁ B₂ A (Real.exp (∫ s in (0 : ℝ)..T', α s)) ≤ 1 →
    ∀ t ∈ Set.Icc 0 T',
      g₁ t ≤ Real.exp ((1 : ℝ) / 2) * A * Real.exp (∫ s in (0 : ℝ)..T', α s) ∧
      g₁ t ≤ 2 * A * Real.exp (∫ s in (0 : ℝ)..T', α s) ∧
      (∫ s in (0 : ℝ)..t, g₂ s) ≤
        2 * Real.exp ((1 : ℝ) / 2) * A * Real.exp (∫ s in (0 : ℝ)..T', α s)

end TruthMines.Results.NavierStokes3DOrbitAndAPosteriori
