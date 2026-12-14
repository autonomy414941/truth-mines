module

public import TruthMines.StronglyPolynomialConvexOptimization.MonotoneLCPSupportRecovery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform Ordered-Field RAM Compiler for Monotone Linear Complementarity (`Theorem 6.1`)

Compiles any uniform `OrderedFieldRAM.Program` deciding linear inequality feasibility `A x ≤ b`
(`pLP`, `Theorem 1.1`) together with any uniform `OrderedFieldRAM.Program` producing a sign-separating
price vector on nontrivial linearly feasible Monotone LCP instances (`pSign`, `quadratic.tex` §6.2)
into a single explicit uniform `OrderedFieldRAM.Program`
(`compileMonotoneLCPFromSignOracle pLP cLP eLP pSign cSign eSign`) solving Monotone Linear
Complementarity (`z ≥ 0, w = M z + q ≥ 0, zᵀ w = 0` for `M + Mᵀ ⪰ 0`):

1. **Stage 0 — Fast Nonnegative-`q` Exit (`∀ i : Fin N, 0 ≤ q i`)**:
   Saves `lcpInput M q` to the odd register bank, clears the initial even bank, and scans `q`. If
   `q ≥ 0`, zeroes `data[0 .. N - 1]` and halts immediately with `tag = 0` (`z = 0` is an exact
   `MonotoneLCPSolution M q 0` with zero subroutine calls).
2. **Stage 1 — Linear Feasibility & Dual Certificate LP (`pLP` on `(lcpLinearMatrix M, lcpLinearRHS q)`)**:
   When `∃ i : Fin N, q i < 0` (so `0 < N` and `q ≠ 0`), assembles the `2N × N` linear system
   `z ≥ 0 ∧ M z + q ≥ 0` using zero multiplications (`0, -1, -M, q`). If `pLP` returns `tag = 1`
   (`LPCertificate`), extracts `u i = y₁ (N + i)` (`MonotoneLCPCertificate M q u`, with `qᵀ u = -1`
   when `pLP` is normalized) and halts with `tag = 1`.
3. **Stage 2 — Sign-Separating Price Oracle (`pSign` on `(M, q)`)**:
   When Call 1 returns `tag = 0` (`∃ z₁, MonotoneLCPLinearFeasible M q z₁`), dynamically clears
   `pLP`'s touched even bank using `Footprint` + `Frame.addrPowConst` + `Frame.clearEvenBank`,
   restores `start [N] (lcpInput M q)`, invokes `pSign`, and saves `x : Fin N → K` in `xOdd`.
4. **Stage 3 — Sign-Restricted Support-Recovery LP (`pLP` on `(lcpSignRestrictedMatrix M σ, lcpSignRestrictedRHS q σ)`)**:
   Clears `pSign`'s touched even bank, assembles the `3N × N` linear system with
   `σ i = decide (0 ≤ x i)` via `Cond.scalarLT` (`0, 1, -1, ±M, ±q`, zero multiplications), and
   invokes `pLP`. By `lpFeasible_signRestricted_iff_signSeparation` and
   `lpCertificate_excludes_feasible`, the `tag = 1` branch is mathematically impossible, and `tag = 0`
   exports an exact `MonotoneLCPSolution M q z` (`halt 0`).

Also proves **ordered-field extension invariance and trace descent** for `MonotoneLCPSignOracleOutput`
(`monotoneLCPSignOracleOutput_map_iff`, `orderedFieldMonotoneLCPSignOracle_descent_of_extension`) via
Farkas duality, and lifts the compiler to `StronglyPolynomial{OrderedField,Real,Rational}MonotoneLCP`
and `UniformSingleProgramMonotoneLCP`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.StronglyPolynomialConvexOptimization

open Matrix TruthMines.Core.Optimization TruthMines.Core.Optimization.OrderedFieldRAM
open TruthMines.Core.Optimization.StructuredRAM

/-! ## Section 1: Sign-Oracle Specification, Farkas Extension Invariance, and Trace Descent -/

section SignOracleSpec

/-- **Farkas Transfer of Linear Feasibility across Ordered-Field Extensions**:
For any strictly monotone ring homomorphism `f : K →+* L` between ordered fields, `A x ≤ b` is
feasible over `L` if and only if it is feasible over `K`. -/
theorem lpFeasible_exists_map_iff {K L : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Field L] [LinearOrder L] [IsStrictOrderedRing L]
    (f : K →+* L) (hf : StrictMono f) {m d : Nat}
    (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) :
    (∃ xL : Fin d → L, LPFeasible (A.map f) (f ∘ b) xL) ↔
      (∃ xK : Fin d → K, LPFeasible A b xK) := by
  constructor
  · intro ⟨xL, hxL⟩
    rcases exists_normalizedLPFeasibility_witness A b with hxK | ⟨yK, hyK, _⟩
    · exact hxK
    · have hyL : LPCertificate (A.map f) (f ∘ b) (f ∘ yK) :=
        (lpCertificate_map_iff f hf A b yK).mpr hyK
      exact False.elim (lpCertificate_excludes_feasible (A.map f) (f ∘ b) hyL ⟨xL, hxL⟩)
  · intro ⟨xK, hxK⟩
    refine ⟨f ∘ xK, fun i => ?_⟩
    have hmul : ((A.map f) *ᵥ (f ∘ xK)) i = f ((A *ᵥ xK) i) := by
      simp [Matrix.mulVec, dotProduct, Function.comp_apply, map_sum, map_mul]
    rw [hmul]
    exact hf.monotone (hxK i)

/-- Exact characterization of `LPFeasible (lcpSignRestrictedMatrix M σ) (lcpSignRestrictedRHS q σ)`
at `σ i = decide (0 ≤ x i)` as a `MonotoneLCPSolution` whose positive primal/slack supports are
sign-separated by `x`. -/
theorem lpFeasible_signRestricted_iff_signSeparation {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] {N : Nat}
    (M : Matrix (Fin N) (Fin N) K) (q x z₀ : Fin N → K) :
    let σ : Fin N → Bool := fun i => decide (0 ≤ x i)
    LPFeasible (lcpSignRestrictedMatrix M σ) (lcpSignRestrictedRHS q σ) z₀ ↔
      (MonotoneLCPSolution M q z₀ ∧
        (∀ i : Fin N, 0 < z₀ i → 0 ≤ x i) ∧
        (∀ i : Fin N, 0 < (M *ᵥ z₀ + q) i → x i < 0)) := by
  intro σ
  constructor
  · intro hfeas
    have hsol : MonotoneLCPSolution M q z₀ :=
      monotoneLCPSolution_of_lpFeasible_signRestricted M q σ hfeas
    refine ⟨hsol, fun i hzi => ?_, fun i hwi => ?_⟩
    · by_contra hnot
      have hσ : σ i = false := decide_eq_false hnot
      have hrow := hfeas (Fin.natAdd (N + N) i)
      simp only [lcpSignRestrictedMatrix, lcpSignRestrictedRHS, hσ, Bool.false_eq_true, ite_false,
        Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.addCases_right] at hrow
      rw [Finset.sum_eq_single i] at hrow
      · simp only [ ↓reduceIte, one_mul] at hrow
        linarith
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    · by_contra hnot
      have hx0 : 0 ≤ x i := not_lt.mp hnot
      have hσ : σ i = true := decide_eq_true hx0
      have hrow := hfeas (Fin.natAdd (N + N) i)
      simp only [lcpSignRestrictedMatrix, lcpSignRestrictedRHS, hσ, ite_true,
        Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.addCases_right] at hrow
      change (M *ᵥ z₀) i ≤ -q i at hrow
      change 0 < (M *ᵥ z₀) i + q i at hwi
      linarith
  · rintro ⟨hz₀, hpos, hneg⟩ r
    obtain ⟨hz0, hw0, _⟩ := (monotoneLCPSolution_iff_coordwise M q z₀).mp hz₀
    have hlin := (lpFeasible_lcpLinear_iff M q z₀).mpr ⟨hz0, hw0⟩
    refine Fin.addCases (fun r₀ => ?_) (fun i => ?_) r
    · have hr := hlin r₀
      simpa [lcpSignRestrictedMatrix, lcpSignRestrictedRHS, Matrix.mulVec, dotProduct] using hr
    · by_cases hx : 0 ≤ x i
      · have hσ : σ i = true := decide_eq_true hx
        have hw_zero : (M *ᵥ z₀ + q) i = 0 := by
          by_contra hne
          have hposw : 0 < (M *ᵥ z₀ + q) i := lt_of_le_of_ne (hw0 i) (Ne.symm hne)
          exact absurd (hneg i hposw) (not_lt.mpr hx)
        simp only [lcpSignRestrictedMatrix, lcpSignRestrictedRHS, hσ, ite_true,
          Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.addCases_right]
        change (M *ᵥ z₀) i ≤ -q i
        change (M *ᵥ z₀) i + q i = 0 at hw_zero
        linarith
      · have hσ : σ i = false := decide_eq_false hx
        have hz_zero : z₀ i = 0 := by
          by_contra hne
          have hposz : 0 < z₀ i := lt_of_le_of_ne (hz0 i) (Ne.symm hne)
          exact hx (hpos i hposz)
        simp only [lcpSignRestrictedMatrix, lcpSignRestrictedRHS, hσ, Bool.false_eq_true, ite_false,
          Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.addCases_right]
        rw [Finset.sum_eq_single i]
        · simp [hz_zero]
        · intro j _ hji; simp [Ne.symm hji]
        · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Output contract for a Monotone LCP sign-separating price oracle (`quadratic.tex` §6.2):
halts with `tag = 0` and writes a vector `x = readVector s 0 N` whose sign pattern `0 ≤ x i` vs.
`x i < 0` separates the positive primal and slack supports of some `MonotoneLCPSolution M q z₀`. -/
def MonotoneLCPSignOracleOutput {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {N : Nat} (M : Matrix (Fin N) (Fin N) K) (q : Fin N → K) (s : State K) : Prop :=
  s.output = some 0 ∧
    let x := readVector s 0 N
    ∃ z₀ : Fin N → K,
      MonotoneLCPSolution M q z₀ ∧
      (∀ i : Fin N, 0 < z₀ i → 0 ≤ x i) ∧
      (∀ i : Fin N, 0 < (M *ᵥ z₀ + q) i → x i < 0)

/-- Any price vector meeting unit price-game demands (`1 ≤ x i` on `z₀ i > 0` and `x i ≤ -1` on
`(M z₀ + q) i > 0`) satisfies `MonotoneLCPSignOracleOutput`. -/
theorem monotoneLCPSignOracleOutput_of_priceDemands {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] {N : Nat}
    (M : Matrix (Fin N) (Fin N) K) (q : Fin N → K) {s : State K}
    (hout : s.output = some 0) {z₀ : Fin N → K} (hz₀ : MonotoneLCPSolution M q z₀)
    (hpos : ∀ i : Fin N, 0 < z₀ i → 1 ≤ readVector s 0 N i)
    (hneg : ∀ i : Fin N, 0 < (M *ᵥ z₀ + q) i → readVector s 0 N i ≤ -1) :
    MonotoneLCPSignOracleOutput M q s :=
  ⟨hout, z₀, hz₀,
    fun i hi => le_trans zero_le_one (hpos i hi),
    fun i hi => lt_of_le_of_lt (hneg i hi) (by norm_num)⟩

private theorem lcpSignRestrictedMatrix_map {K L : Type*} [Field K] [Field L] (f : K →+* L)
    {N : Nat} (M : Matrix (Fin N) (Fin N) K) (σ : Fin N → Bool) :
    lcpSignRestrictedMatrix (M.map f) σ = (lcpSignRestrictedMatrix M σ).map f := by
  ext r j
  simp only [Matrix.map_apply]
  by_cases hr2 : r.val < N + N
  · have h1 : lcpSignRestrictedMatrix (M.map f) σ r j =
        lcpLinearMatrix (M.map f) (r.castLT hr2) j := by
      unfold lcpSignRestrictedMatrix; simp [Fin.addCases, hr2]
    have h2 : lcpSignRestrictedMatrix M σ r j = lcpLinearMatrix M (r.castLT hr2) j := by
      unfold lcpSignRestrictedMatrix; simp [Fin.addCases, hr2]
    rw [h1, h2]
    by_cases hr1 : r.val < N
    · unfold lcpLinearMatrix
      by_cases hij : ((r.castLT hr2).castLT hr1) = j <;> simp [Fin.addCases, hr1, hij]
    · unfold lcpLinearMatrix
      simp [Fin.addCases, hr1, Fin.subNat]
  · unfold lcpSignRestrictedMatrix
    simp only [Matrix.of_apply, Fin.addCases, hr2, ↓reduceDIte, Fin.subNat]
    by_cases hij : (⟨r.val - (N + N), by omega⟩ : Fin N) = j
    · cases hσ : σ j <;> simp [hij, hσ]
    · cases hσ : σ ⟨r.val - (N + N), by omega⟩ <;> simp [hij, hσ]

private theorem lcpSignRestrictedRHS_map {K L : Type*} [Field K] [Field L] (f : K →+* L)
    {N : Nat} (q : Fin N → K) (σ : Fin N → Bool) :
    lcpSignRestrictedRHS (f ∘ q) σ = f ∘ lcpSignRestrictedRHS q σ := by
  funext r
  simp only [Function.comp_apply]
  by_cases hr2 : r.val < N + N
  · by_cases hr1 : r.val < N
    · unfold lcpSignRestrictedRHS lcpLinearRHS
      simp [Fin.addCases, hr2, hr1]
    · unfold lcpSignRestrictedRHS lcpLinearRHS
      simp [Fin.addCases, hr2, hr1, Fin.subNat]
  · unfold lcpSignRestrictedRHS
    cases hσ : σ ⟨r.val - (N + N), by omega⟩ <;>
      simp [Fin.addCases, hr2, Fin.subNat, hσ]

/-- **Ordered-Field Extension Invariance of `MonotoneLCPSignOracleOutput`**:
Because `MonotoneLCPSignOracleOutput` is equivalent via `lpFeasible_signRestricted_iff_signSeparation`
to feasibility of a linear system with coefficients in `K`, it is invariant under every strictly
monotone field embedding `f : K →+* L`. -/
theorem monotoneLCPSignOracleOutput_map_iff {K L : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Field L] [LinearOrder L] [IsStrictOrderedRing L]
    (f : K →+* L) (hf : StrictMono f) {N : Nat}
    (M : Matrix (Fin N) (Fin N) K) (q : Fin N → K) (s : State K) :
    MonotoneLCPSignOracleOutput (M.map f) (f ∘ q) (mapState f s) ↔
      MonotoneLCPSignOracleOutput M q s := by
  unfold MonotoneLCPSignOracleOutput
  have ho : (mapState f s).output = s.output := rfl
  rw [ho, mapState_readVector]
  let x := readVector s 0 N
  let σ : Fin N → Bool := fun i => decide (0 ≤ x i)
  have hσ_eq : (fun i : Fin N => decide ((0 : L) ≤ (f ∘ x) i)) = σ := by
    funext i
    have hiff : ((0 : L) ≤ f (x i)) ↔ ((0 : K) ≤ x i) := by
      rw [← map_zero f]
      exact hf.le_iff_le
    exact decide_eq_decide.mpr hiff
  have hL_iff :
      (∃ zL : Fin N → L,
        MonotoneLCPSolution (M.map f) (f ∘ q) zL ∧
        (∀ i : Fin N, 0 < zL i → 0 ≤ (f ∘ x) i) ∧
        (∀ i : Fin N, 0 < ((M.map f) *ᵥ zL + (f ∘ q)) i → (f ∘ x) i < 0)) ↔
      (∃ zL : Fin N → L,
        LPFeasible (lcpSignRestrictedMatrix (M.map f) σ)
          (lcpSignRestrictedRHS (f ∘ q) σ) zL) := by
    constructor
    · rintro ⟨zL, hzL⟩
      refine ⟨zL, ?_⟩
      rw [← hσ_eq]
      exact (lpFeasible_signRestricted_iff_signSeparation (M.map f) (f ∘ q) (f ∘ x) zL).mpr hzL
    · rintro ⟨zL, hzL⟩
      refine ⟨zL, ?_⟩
      rw [← hσ_eq] at hzL
      exact (lpFeasible_signRestricted_iff_signSeparation (M.map f) (f ∘ q) (f ∘ x) zL).mp hzL
  have hK_iff :
      (∃ zK : Fin N → K,
        MonotoneLCPSolution M q zK ∧
        (∀ i : Fin N, 0 < zK i → 0 ≤ x i) ∧
        (∀ i : Fin N, 0 < (M *ᵥ zK + q) i → x i < 0)) ↔
      (∃ zK : Fin N → K,
        LPFeasible (lcpSignRestrictedMatrix M σ) (lcpSignRestrictedRHS q σ) zK) :=
    ⟨fun ⟨zK, hzK⟩ =>
      ⟨zK, (lpFeasible_signRestricted_iff_signSeparation M q x zK).mpr hzK⟩,
      fun ⟨zK, hzK⟩ =>
      ⟨zK, (lpFeasible_signRestricted_iff_signSeparation M q x zK).mp hzK⟩⟩
  rw [hL_iff, hK_iff, lcpSignRestrictedMatrix_map f M σ, lcpSignRestrictedRHS_map f q σ,
    lpFeasible_exists_map_iff f hf]

/-- **Step-Bound-Preserving Ordered-Field Descent for `MonotoneLCPSignOracleOutput`**:
Any `k`-step execution (`k ≤ B`) of a uniform sign-oracle program `pSign` over an ordered extension
field `L` (such as `ℝ` or a real closure of `K`) descends to an identical `k`-step execution over
`K` itself. -/
theorem orderedFieldMonotoneLCPSignOracle_descent_of_extension {K L : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Field L] [LinearOrder L] [IsStrictOrderedRing L]
    (f : K →+* L) (hf : StrictMono f) (pSign : Program) {N B : Nat}
    {M : Matrix (Fin N) (Fin N) K} (hM : IsMonotoneMatrix M) (q : Fin N → K)
    (hqneg : ∃ i : Fin N, q i < 0)
    (hfeas : ∃ z₁ : Fin N → K, MonotoneLCPLinearFeasible M q z₁)
    (hL : IsMonotoneMatrix (M.map f) →
      (∃ i : Fin N, (f ∘ q) i < 0) →
      (∃ zL : Fin N → L, MonotoneLCPLinearFeasible (M.map f) (f ∘ q) zL) →
      ∃ (k : Nat) (u : Fin (k + 1) → State L),
        Trace pSign (start [N] (lcpInput (M.map f) (f ∘ q))) k u ∧
        k ≤ B ∧ MonotoneLCPSignOracleOutput (M.map f) (f ∘ q) (u (Fin.last k))) :
    ∃ (k : Nat) (t : Fin (k + 1) → State K),
      Trace pSign (start [N] (lcpInput M q)) k t ∧
      k ≤ B ∧ MonotoneLCPSignOracleOutput M q (t (Fin.last k)) := by
  have hML : IsMonotoneMatrix (M.map f) := (isMonotoneMatrix_map_iff f hf M).mpr hM
  obtain ⟨i₀, hi₀⟩ := hqneg
  have hqL : ∃ i : Fin N, (f ∘ q) i < 0 := ⟨i₀, by simpa [Function.comp_apply, map_zero] using hf hi₀⟩
  obtain ⟨z₁, hz₁_0, hw₁_0⟩ := hfeas
  have hfeasL : ∃ zL : Fin N → L, MonotoneLCPLinearFeasible (M.map f) (f ∘ q) zL := by
    refine ⟨f ∘ z₁, fun i => by simpa [Function.comp_apply, map_zero] using hf.monotone (hz₁_0 i),
      fun i => ?_⟩
    have hval : ((M.map f) *ᵥ (f ∘ z₁) + (f ∘ q)) i = f ((M *ᵥ z₁ + q) i) := by
      simp [Matrix.mulVec, dotProduct, Function.comp_apply, map_add, map_sum, map_mul]
    change (0 : L) ≤ ((M.map f) *ᵥ (f ∘ z₁) + (f ∘ q)) i
    rw [hval, ← map_zero f]
    exact hf.monotone (hw₁_0 i)
  obtain ⟨k, u, hu, hkB, houtL⟩ := hL hML hqL hfeasL
  have hstart : start [N] (lcpInput (M.map f) (f ∘ q)) =
      mapState f (start [N] (lcpInput M q)) := by
    rw [mapState_start, lcpInput_map]
  rw [hstart] at hu
  obtain ⟨t, ht, hmap⟩ := descends_trace f hf pSign (start [N] (lcpInput M q)) hu
  rw [← hmap (Fin.last k), monotoneLCPSignOracleOutput_map_iff f hf] at houtL
  exact ⟨k, t, ht, hkB, houtL⟩

/-- Program-explicit uniform ordered-field sign-oracle specification on nontrivial linearly feasible
monotone LCP instances (`IsMonotoneMatrix M`, `∃ i, q i < 0`, `∃ z₁, MonotoneLCPLinearFeasible M q z₁`). -/
def OrderedFieldMonotoneLCPSignOracleSolver (pSign : Program) (c e : Nat) : Prop :=
  ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
    ∀ (N : Nat), 0 < N →
      ∀ (M : Matrix (Fin N) (Fin N) K) (q : Fin N → K),
        IsMonotoneMatrix M →
        (∃ i : Fin N, q i < 0) →
        (∃ z₁ : Fin N → K, MonotoneLCPLinearFeasible M q z₁) →
        ∃ (k : Nat) (t : Fin (k + 1) → State K),
          Trace pSign (start [N] (lcpInput M q)) k t ∧
          k ≤ polyBound c e N ∧
          MonotoneLCPSignOracleOutput M q (t (Fin.last k))

/-- Strongly polynomial uniform ordered-field Monotone LCP sign-separating price oracle. -/
def StronglyPolynomialOrderedFieldMonotoneLCPSignOracle : Prop :=
  ∃ (pSign : Program) (c e : Nat), OrderedFieldMonotoneLCPSignOracleSolver pSign c e

/-- Strongly polynomial uniform real Monotone LCP sign-separating price oracle. -/
def StronglyPolynomialRealMonotoneLCPSignOracle : Prop :=
  ∃ (pSign : Program) (c e : Nat),
    ∀ (N : Nat), 0 < N →
      ∀ (M : Matrix (Fin N) (Fin N) ℝ) (q : Fin N → ℝ),
        IsMonotoneMatrix M →
        (∃ i : Fin N, q i < 0) →
        (∃ z₁ : Fin N → ℝ, MonotoneLCPLinearFeasible M q z₁) →
        ∃ (k : Nat) (t : Fin (k + 1) → State ℝ),
          Trace pSign (start [N] (lcpInput M q)) k t ∧
          k ≤ polyBound c e N ∧
          MonotoneLCPSignOracleOutput M q (t (Fin.last k))

/-- Strongly polynomial uniform rational Monotone LCP sign-separating price oracle with polynomial
intermediate bit-length bounds. -/
def StronglyPolynomialRationalMonotoneLCPSignOracle : Prop :=
  ∃ (pSign : Program) (c e bC bE : Nat),
    ∀ (N : Nat), 0 < N →
      ∀ (M : Matrix (Fin N) (Fin N) ℚ) (q : Fin N → ℚ),
        IsMonotoneMatrix M →
        (∃ i : Fin N, q i < 0) →
        (∃ z₁ : Fin N → ℚ, MonotoneLCPLinearFeasible M q z₁) →
        ∃ (k : Nat) (t : Fin (k + 1) → State ℚ),
          Trace pSign (start [N] (lcpInput M q)) k t ∧
          k ≤ polyBound c e N ∧
          (∀ i, scalarBound (polyBound bC bE (totalBits (lcpInput M q))) (t i)) ∧
          MonotoneLCPSignOracleOutput M q (t (Fin.last k))

/-- Single-program simultaneous ordered-field and rational-bit-bounded Monotone LCP sign oracle. -/
def UniformSingleProgramMonotoneLCPSignOracle : Prop :=
  ∃ (pSign : Program) (c e bC bE : Nat),
    OrderedFieldMonotoneLCPSignOracleSolver pSign c e ∧
    (∀ (N : Nat), 0 < N →
      ∀ (M : Matrix (Fin N) (Fin N) ℚ) (q : Fin N → ℚ),
        IsMonotoneMatrix M →
        (∃ i : Fin N, q i < 0) →
        (∃ z₁ : Fin N → ℚ, MonotoneLCPLinearFeasible M q z₁) →
        ∃ (k : Nat) (t : Fin (k + 1) → State ℚ),
          Trace pSign (start [N] (lcpInput M q)) k t ∧
          k ≤ polyBound c e N ∧
          (∀ i, scalarBound (polyBound bC bE (totalBits (lcpInput M q))) (t i)) ∧
          MonotoneLCPSignOracleOutput M q (t (Fin.last k)))

end SignOracleSpec

/-! ## Section 2: Matrix Entry Indexing and Rational `totalBits` Bounds for Both LP Calls -/

section BitBounds

private theorem fin_addCases_lt_lcp {m₁ m₂ : Nat} {α : Sort*}
    (f : Fin m₁ → α) (g : Fin m₂ → α) {r : Nat} (hr : r < m₁ + m₂) (h : r < m₁) :
    Fin.addCases (m := m₁) (n := m₂) (motive := fun _ => α) f g ⟨r, hr⟩ = f ⟨r, h⟩ := by
  simp [Fin.addCases, h]

private theorem fin_addCases_ge_lcp {m₁ m₂ : Nat} {α : Sort*}
    (f : Fin m₁ → α) (g : Fin m₂ → α) {r : Nat} (hr : r < m₁ + m₂) (h : m₁ ≤ r) :
    Fin.addCases (m := m₁) (n := m₂) (motive := fun _ => α) f g ⟨r, hr⟩ =
      g ⟨r - m₁, by omega⟩ := by
  have hnot : ¬ (r < m₁) := Nat.not_lt.mpr h
  simp [Fin.addCases, hnot, Fin.subNat]

private theorem list_sum_le_length_mul_lcp {xs : List Nat} {B : Nat}
    (h : ∀ x ∈ xs, x ≤ B) : xs.sum ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    have ha : a ≤ B := h a (List.mem_cons_self ..)
    have ht : t.sum ≤ t.length * B := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

theorem ratBits_one : ratBits (1 : ℚ) = 3 := by decide

theorem lcpLinearMatrix_apply_top {K : Type*} [Field K] {N : Nat}
    (M : Matrix (Fin N) (Fin N) K) {r : Nat} (hr : r < N + N) (h : r < N) (j : Fin N) :
    lcpLinearMatrix M ⟨r, hr⟩ j = if r = j.val then -1 else 0 := by
  unfold lcpLinearMatrix
  simp only [Matrix.of_apply, fin_addCases_lt_lcp _ _ hr h, Fin.ext_iff]

theorem lcpLinearMatrix_apply_bot {K : Type*} [Field K] {N : Nat}
    (M : Matrix (Fin N) (Fin N) K) {r : Nat} (hr : r < N + N) (h : N ≤ r) (j : Fin N) :
    lcpLinearMatrix M ⟨r, hr⟩ j = - M ⟨r - N, by omega⟩ j := by
  unfold lcpLinearMatrix
  simp only [Matrix.of_apply, fin_addCases_ge_lcp _ _ hr h]

theorem lcpLinearRHS_apply_top {K : Type*} [Field K] {N : Nat}
    (q : Fin N → K) {r : Nat} (hr : r < N + N) (h : r < N) :
    lcpLinearRHS q ⟨r, hr⟩ = 0 := by
  unfold lcpLinearRHS
  exact fin_addCases_lt_lcp _ _ hr h

theorem lcpLinearRHS_apply_bot {K : Type*} [Field K] {N : Nat}
    (q : Fin N → K) {r : Nat} (hr : r < N + N) (h : N ≤ r) :
    lcpLinearRHS q ⟨r, hr⟩ = q ⟨r - N, by omega⟩ := by
  unfold lcpLinearRHS
  exact fin_addCases_ge_lcp _ _ hr h

theorem lcpSignRestrictedMatrix_apply_linear {K : Type*} [Field K] {N : Nat}
    (M : Matrix (Fin N) (Fin N) K) (σ : Fin N → Bool)
    {r : Nat} (hr : r < (N + N) + N) (h : r < N + N) (j : Fin N) :
    lcpSignRestrictedMatrix M σ ⟨r, hr⟩ j = lcpLinearMatrix M ⟨r, h⟩ j := by
  unfold lcpSignRestrictedMatrix
  simp only [Matrix.of_apply, fin_addCases_lt_lcp _ _ hr h]

theorem lcpSignRestrictedMatrix_apply_sign {K : Type*} [Field K] {N : Nat}
    (M : Matrix (Fin N) (Fin N) K) (σ : Fin N → Bool)
    {r : Nat} (hr : r < (N + N) + N) (h : N + N ≤ r) (j : Fin N) :
    lcpSignRestrictedMatrix M σ ⟨r, hr⟩ j =
      if σ ⟨r - (N + N), by omega⟩ then M ⟨r - (N + N), by omega⟩ j
      else (if r - (N + N) = j.val then 1 else 0) := by
  unfold lcpSignRestrictedMatrix
  simp only [Matrix.of_apply, fin_addCases_ge_lcp _ _ hr h, Fin.ext_iff]

theorem lcpSignRestrictedRHS_apply_linear {K : Type*} [Field K] {N : Nat}
    (q : Fin N → K) (σ : Fin N → Bool)
    {r : Nat} (hr : r < (N + N) + N) (h : r < N + N) :
    lcpSignRestrictedRHS q σ ⟨r, hr⟩ = lcpLinearRHS q ⟨r, h⟩ := by
  unfold lcpSignRestrictedRHS
  exact fin_addCases_lt_lcp _ _ hr h

theorem lcpSignRestrictedRHS_apply_sign {K : Type*} [Field K] {N : Nat}
    (q : Fin N → K) (σ : Fin N → Bool)
    {r : Nat} (hr : r < (N + N) + N) (h : N + N ≤ r) :
    lcpSignRestrictedRHS q σ ⟨r, hr⟩ =
      if σ ⟨r - (N + N), by omega⟩ then - q ⟨r - (N + N), by omega⟩ else 0 := by
  unfold lcpSignRestrictedRHS
  exact fin_addCases_ge_lcp _ _ hr h

/-- Bit-size bound for Call 1: `totalBits (lpInput (lcpLinearMatrix M) (lcpLinearRHS q))` is bounded
by `polyBound 8 3 (totalBits (lcpInput M q))`. -/
theorem totalBits_lcpLinear_le {N : Nat}
    (M : Matrix (Fin N) (Fin N) ℚ) (q : Fin N → ℚ) :
    totalBits (lpInput (lcpLinearMatrix M) (lcpLinearRHS q)) ≤
      polyBound 8 3 (totalBits (lcpInput M q)) := by
  let T := totalBits (lcpInput M q)
  have hN_le_T : N ≤ T := by
    have h1 : N ≤ (lcpInput M q).length := by rw [lcpInput_length]; omega
    exact h1.trans (entry_count_le_totalBits (lcpInput M q))
  have hM_bits (i j : Fin N) : ratBits (M i j) ≤ T :=
    member_bits_le_totalBits (List.mem_of_getElem? (lcpInput_getElem?_M M q i.isLt j.isLt))
  have hq_bits (i : Fin N) : ratBits (q i) ≤ T :=
    member_bits_le_totalBits (List.mem_of_getElem? (lcpInput_getElem?_q M q i.isLt))
  have hentry :
      ∀ v ∈ lpInput (lcpLinearMatrix M) (lcpLinearRHS q), ratBits v ≤ T + 3 := by
    intro v hv
    unfold lpInput at hv
    rcases List.mem_append.mp hv with hmat | hrhs
    · unfold matrixEntries at hmat
      rcases List.mem_flatten.mp hmat with ⟨rowL, hrowL, hv_row⟩
      rcases List.mem_ofFn.mp hrowL with ⟨r, rfl⟩
      rcases List.mem_ofFn.mp hv_row with ⟨col, rfl⟩
      by_cases hr : r.val < N
      · rw [show r = ⟨r.val, r.isLt⟩ from rfl, lcpLinearMatrix_apply_top M r.isLt hr col]
        by_cases hrc : r.val = col.val
        · simp [hrc, ratBits_neg, ratBits_one]
        · simp [hrc, ratBits_zero]
      · rw [show r = ⟨r.val, r.isLt⟩ from rfl,
          lcpLinearMatrix_apply_bot M r.isLt (Nat.le_of_not_lt hr) col, ratBits_neg]
        exact (hM_bits ⟨r.val - N, by omega⟩ col).trans (Nat.le_add_right T 3)
    · rcases List.mem_ofFn.mp hrhs with ⟨r, rfl⟩
      by_cases hr : r.val < N
      · rw [show r = ⟨r.val, r.isLt⟩ from rfl, lcpLinearRHS_apply_top q r.isLt hr, ratBits_zero]
        omega
      · rw [show r = ⟨r.val, r.isLt⟩ from rfl,
          lcpLinearRHS_apply_bot q r.isLt (Nat.le_of_not_lt hr)]
        exact (hq_bits ⟨r.val - N, by omega⟩).trans (Nat.le_add_right T 3)
  have hsum : totalBits (lpInput (lcpLinearMatrix M) (lcpLinearRHS q)) ≤
      ((N + N) * N + (N + N)) * (T + 3) := by
    unfold totalBits
    have hmap : ∀ x ∈ (lpInput (lcpLinearMatrix M) (lcpLinearRHS q)).map ratBits,
        x ≤ T + 3 := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
      exact hentry v hv
    have := list_sum_le_length_mul_lcp hmap
    simpa [List.length_map, lpInput_length] using this
  have hlen_le : (N + N) * N + (N + N) ≤ 2 * (T + 1) ^ 2 := by
    calc
      (N + N) * N + (N + N) = (2 * N) * (N + 1) := by ring
      _ ≤ (2 * (T + 1)) * (T + 1) := Nat.mul_le_mul (by omega) (by omega)
      _ = 2 * (T + 1) ^ 2 := by ring
  have hT3 : T + 3 ≤ 4 * (T + 1) := by omega
  calc
    totalBits (lpInput (lcpLinearMatrix M) (lcpLinearRHS q))
      ≤ ((N + N) * N + (N + N)) * (T + 3) := hsum
    _ ≤ (2 * (T + 1) ^ 2) * (4 * (T + 1)) := Nat.mul_le_mul hlen_le hT3
    _ = polyBound 8 3 T := by unfold polyBound; ring

/-- Bit-size bound for Call 3: `totalBits (lpInput (lcpSignRestrictedMatrix M σ) (lcpSignRestrictedRHS q σ))`
is bounded by `polyBound 12 3 (totalBits (lcpInput M q))`. -/
theorem totalBits_lcpSignRestricted_le {N : Nat}
    (M : Matrix (Fin N) (Fin N) ℚ) (q : Fin N → ℚ) (σ : Fin N → Bool) :
    totalBits (lpInput (lcpSignRestrictedMatrix M σ) (lcpSignRestrictedRHS q σ)) ≤
      polyBound 12 3 (totalBits (lcpInput M q)) := by
  let T := totalBits (lcpInput M q)
  have hN_le_T : N ≤ T := by
    have h1 : N ≤ (lcpInput M q).length := by rw [lcpInput_length]; omega
    exact h1.trans (entry_count_le_totalBits (lcpInput M q))
  have hM_bits (i j : Fin N) : ratBits (M i j) ≤ T :=
    member_bits_le_totalBits (List.mem_of_getElem? (lcpInput_getElem?_M M q i.isLt j.isLt))
  have hq_bits (i : Fin N) : ratBits (q i) ≤ T :=
    member_bits_le_totalBits (List.mem_of_getElem? (lcpInput_getElem?_q M q i.isLt))
  have hentry :
      ∀ v ∈ lpInput (lcpSignRestrictedMatrix M σ) (lcpSignRestrictedRHS q σ),
        ratBits v ≤ T + 3 := by
    intro v hv
    unfold lpInput at hv
    rcases List.mem_append.mp hv with hmat | hrhs
    · unfold matrixEntries at hmat
      rcases List.mem_flatten.mp hmat with ⟨rowL, hrowL, hv_row⟩
      rcases List.mem_ofFn.mp hrowL with ⟨r, rfl⟩
      rcases List.mem_ofFn.mp hv_row with ⟨col, rfl⟩
      by_cases hr2 : r.val < N + N
      · rw [show r = ⟨r.val, r.isLt⟩ from rfl,
          lcpSignRestrictedMatrix_apply_linear M σ r.isLt hr2 col]
        by_cases hr1 : r.val < N
        · rw [lcpLinearMatrix_apply_top M hr2 hr1 col]
          by_cases hrc : r.val = col.val
          · simp [hrc, ratBits_neg, ratBits_one]
          · simp [hrc, ratBits_zero]
        · rw [lcpLinearMatrix_apply_bot M hr2 (Nat.le_of_not_lt hr1) col, ratBits_neg]
          exact (hM_bits ⟨r.val - N, by omega⟩ col).trans (Nat.le_add_right T 3)
      · rw [show r = ⟨r.val, r.isLt⟩ from rfl,
          lcpSignRestrictedMatrix_apply_sign M σ r.isLt (Nat.le_of_not_lt hr2) col]
        cases σ ⟨r.val - (N + N), by omega⟩
        · by_cases hrc : r.val - (N + N) = col.val
          · simp [hrc, ratBits_one]
          · simp [hrc, ratBits_zero]
        · simpa using (hM_bits ⟨r.val - (N + N), by omega⟩ col).trans (Nat.le_add_right T 3)
    · rcases List.mem_ofFn.mp hrhs with ⟨r, rfl⟩
      by_cases hr2 : r.val < N + N
      · rw [show r = ⟨r.val, r.isLt⟩ from rfl,
          lcpSignRestrictedRHS_apply_linear q σ r.isLt hr2]
        by_cases hr1 : r.val < N
        · rw [lcpLinearRHS_apply_top q hr2 hr1, ratBits_zero]; omega
        · rw [lcpLinearRHS_apply_bot q hr2 (Nat.le_of_not_lt hr1)]
          exact (hq_bits ⟨r.val - N, by omega⟩).trans (Nat.le_add_right T 3)
      · rw [show r = ⟨r.val, r.isLt⟩ from rfl,
          lcpSignRestrictedRHS_apply_sign q σ r.isLt (Nat.le_of_not_lt hr2)]
        cases σ ⟨r.val - (N + N), by omega⟩
        · simp [ratBits_zero]
        · simp only [ ↓reduceIte, ratBits_neg]
          exact (hq_bits ⟨r.val - (N + N), by omega⟩).trans (Nat.le_add_right T 3)
  have hsum : totalBits (lpInput (lcpSignRestrictedMatrix M σ) (lcpSignRestrictedRHS q σ)) ≤
      (((N + N) + N) * N + ((N + N) + N)) * (T + 3) := by
    unfold totalBits
    have hmap : ∀ x ∈ (lpInput (lcpSignRestrictedMatrix M σ) (lcpSignRestrictedRHS q σ)).map ratBits,
        x ≤ T + 3 := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
      exact hentry v hv
    have := list_sum_le_length_mul_lcp hmap
    simpa [List.length_map, lpInput_length] using this
  have hlen_le : ((N + N) + N) * N + ((N + N) + N) ≤ 3 * (T + 1) ^ 2 := by
    calc
      ((N + N) + N) * N + ((N + N) + N) = (3 * N) * (N + 1) := by ring
      _ ≤ (3 * (T + 1)) * (T + 1) := Nat.mul_le_mul (by omega) (by omega)
      _ = 3 * (T + 1) ^ 2 := by ring
  have hT3 : T + 3 ≤ 4 * (T + 1) := by omega
  calc
    totalBits (lpInput (lcpSignRestrictedMatrix M σ) (lcpSignRestrictedRHS q σ))
      ≤ (((N + N) + N) * N + ((N + N) + N)) * (T + 3) := hsum
    _ ≤ (3 * (T + 1) ^ 2) * (4 * (T + 1)) := Nat.mul_le_mul hlen_le hT3
    _ = polyBound 12 3 T := by unfold polyBound; ring

end BitBounds

/-! ## Section 3: Odd-Bank Frame State and Structured `Block` Subroutines -/

section LCPBlocks

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def IsLCPScratchIdx (r : Nat) : Prop :=
  r = 5 ∨ r = 7 ∨ r = 9 ∨ r = 29 ∨ r = 33 ∨ r = 35 ∨ r = 37 ∨ r = 39 ∨
    r = 41 ∨ r = 43 ∨ r = 45

/-- Persistent caller frame invariant across all odd-bank stages of
`compileMonotoneLCPFromSignOracle`. -/
structure LCPFrameState {N : Nat} (M : Matrix (Fin N) (Fin N) K) (q : Fin N → K)
    (P : K → Prop) (t : Memory K) : Prop where
  allData : t.AllData P
  data3 : t.data 3 = 0
  index3 : t.index 3 = 0
  idxN : t.index 11 = N
  idxNN : t.index 13 = N * N
  idxLen0 : t.index 15 = N * N + N
  idx2N : t.index 17 = N + N
  idx3N : t.index 19 = (N + N) + N
  idxBase : t.index 21 = 2 * (N * N + N) + 51
  idxQ : t.index 23 = (2 * (N * N + N) + 51) + 2 * (N * N)
  idxX : t.index 25 = (2 * (N * N + N) + 51) + 2 * (N * N + N) + 16
  idxOut : t.index 27 = (2 * (N * N + N) + 51) + 2 * (N * N + N) + 16 + 2 * N + 16
  idxZero : t.index 31 = 0
  savedTape : ∀ j < N * N + N,
    t.data ((2 * (N * N + N) + 51) + 2 * j) = (start [N] (lcpInput M q)).data j

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem LCPFrameState.saved_M {N : Nat} {M : Matrix (Fin N) (Fin N) K} {q : Fin N → K}
    {P : K → Prop} {s : Memory K} (hf : LCPFrameState M q P s)
    {r c : Nat} (hr : r < N) (hc : c < N) :
    s.data ((2 * (N * N + N) + 51) + 2 * (r * N + c)) = M ⟨r, hr⟩ ⟨c, hc⟩ := by
  have hlt : r * N + c < N * N + N := by nlinarith
  rw [hf.savedTape (r * N + c) hlt]
  simpa [start] using congrArg (fun o => o.getD 0) (lcpInput_getElem?_M M q hr hc)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem LCPFrameState.saved_q {N : Nat} {M : Matrix (Fin N) (Fin N) K} {q : Fin N → K}
    {P : K → Prop} {s : Memory K} (hf : LCPFrameState M q P s)
    {i : Nat} (hi : i < N) :
    s.data (s.index 23 + 2 * i) = q ⟨i, hi⟩ := by
  rw [hf.idxQ, show (2 * (N * N + N) + 51) + 2 * (N * N) + 2 * i =
    (2 * (N * N + N) + 51) + 2 * (N * N + i) by omega]
  rw [hf.savedTape (N * N + i) (by omega)]
  simpa [start] using congrArg (fun o => o.getD 0) (lcpInput_getElem?_q M q hi)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem LCPFrameState.preserve {N : Nat} {M : Matrix (Fin N) (Fin N) K} {q : Fin N → K}
    {P : K → Prop} {s t : Memory K} (hf : LCPFrameState M q P s)
    (hall : t.AllData P) (hd3 : t.data 3 = 0) (hi3 : t.index 3 = 0)
    (htape : ∀ j < N * N + N,
      t.data ((2 * (N * N + N) + 51) + 2 * j) = s.data ((2 * (N * N + N) + 51) + 2 * j))
    (hidx : ∀ r, r % 2 = 1 → r ≠ 3 → ¬ IsLCPScratchIdx r → t.index r = s.index r) :
    LCPFrameState M q P t where
  allData := hall
  data3 := hd3
  index3 := hi3
  idxN := (hidx 11 (by decide) (by decide) (by unfold IsLCPScratchIdx; omega)).trans hf.idxN
  idxNN := (hidx 13 (by decide) (by decide) (by unfold IsLCPScratchIdx; omega)).trans hf.idxNN
  idxLen0 := (hidx 15 (by decide) (by decide) (by unfold IsLCPScratchIdx; omega)).trans hf.idxLen0
  idx2N := (hidx 17 (by decide) (by decide) (by unfold IsLCPScratchIdx; omega)).trans hf.idx2N
  idx3N := (hidx 19 (by decide) (by decide) (by unfold IsLCPScratchIdx; omega)).trans hf.idx3N
  idxBase := (hidx 21 (by decide) (by decide) (by unfold IsLCPScratchIdx; omega)).trans hf.idxBase
  idxQ := (hidx 23 (by decide) (by decide) (by unfold IsLCPScratchIdx; omega)).trans hf.idxQ
  idxX := (hidx 25 (by decide) (by decide) (by unfold IsLCPScratchIdx; omega)).trans hf.idxX
  idxOut := (hidx 27 (by decide) (by decide) (by unfold IsLCPScratchIdx; omega)).trans hf.idxOut
  idxZero := (hidx 31 (by decide) (by decide) (by unfold IsLCPScratchIdx; omega)).trans hf.idxZero
  savedTape := fun j hj => (htape j hj).trans (hf.savedTape j hj)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Preserves `LCPFrameState` across `Call.pack _ (Call.oddFrame s)` for any even-bank subroutine
memory `v` satisfying `v.AllData P`. -/
theorem LCPFrameState.of_even_subroutine {N : Nat} {M : Matrix (Fin N) (Fin N) K} {q : Fin N → K}
    {P : K → Prop} {s v : Memory K} (hf : LCPFrameState M q P s) (hv : v.AllData P) :
    LCPFrameState M q P (Call.pack v (Call.oddFrame s)) := by
  have hd_odd (m : Nat) : (Call.pack v (Call.oddFrame s)).data (2 * m + 1) = s.data (2 * m + 1) := by
    rw [Call.data_odd]; rfl
  have hi_odd (m : Nat) : (Call.pack v (Call.oddFrame s)).index (2 * m + 1) = s.index (2 * m + 1) := by
    rw [Call.index_odd]; rfl
  refine hf.preserve
    (Call.pack_allData v (Call.oddFrame s) hv (fun m => hf.allData (2 * m + 1)))
    ((hd_odd 1).trans hf.data3)
    ((hi_odd 1).trans hf.index3)
    (fun j _ => by
      have heq : (2 * (N * N + N) + 51) + 2 * j = 2 * ((N * N + N) + 25 + j) + 1 := by omega
      rw [heq]; exact hd_odd _)
    (fun r hodd _ _ => by
      have heq : r = 2 * (r / 2) + 1 := by omega
      rw [heq]; exact hi_odd _)

private theorem addConstBlock_eval_lcp {P : K → Prop} (n dst : Nat) (s : Memory K)
    (hs : s.AllData P) :
    ∃ t, Block.Eval (Memory.AllData P) (addConstBlock n dst) s n t ∧
      t.data = s.data ∧ t.index dst = s.index dst + n ∧
      ∀ r, r ≠ dst → t.index r = s.index r := by
  induction n generalizing s with
  | zero => exact ⟨s, .skip hs, rfl, by simp, fun _ _ => rfl⟩
  | succ n ih =>
    let s₁ := s.putIndex dst (s.index dst + 1)
    have h1 := Block.Eval.op_incr (safe := Memory.AllData P) s dst dst hs hs
    obtain ⟨t, hrest, hdat, hdst, hoth⟩ := ih s₁ hs
    refine ⟨t, by simpa [addConstBlock, Nat.add_comm 1 n] using h1.seq hrest,
      hdat, ?_, fun r hr => (hoth r hr).trans (by simp [s₁, hr])⟩
    rw [hdst]; simp [s₁]; omega

private theorem step_addrConst_lcp {P : K → Prop} (dst val : Nat) (s : Memory K) (hs : s.AllData P) :
    ∃ t, Block.Eval (Memory.AllData P) (.op (.addrConst dst val)) s 1 t ∧
      t.data = s.data ∧ t.index dst = val ∧ ∀ r, r ≠ dst → t.index r = s.index r :=
  ⟨s.putIndex dst val, Block.Eval.op_addrConst s dst val hs hs, rfl,
    by simp, fun _ hr => by simp [hr]⟩

private theorem step_addrCopy_lcp {P : K → Prop} (dst src : Nat) (s : Memory K) (hs : s.AllData P) :
    ∃ t, Block.Eval (Memory.AllData P) (.op (.addrCopy dst src)) s 1 t ∧
      t.data = s.data ∧ t.index dst = s.index src ∧ ∀ r, r ≠ dst → t.index r = s.index r :=
  ⟨s.putIndex dst (s.index src), Block.Eval.op_addrCopy s dst src hs hs, rfl,
    by simp, fun _ hr => by simp [hr]⟩

private theorem step_incr_lcp {P : K → Prop} (dst src : Nat) (s : Memory K) (hs : s.AllData P) :
    ∃ t, Block.Eval (Memory.AllData P) (.op (.incr dst src)) s 1 t ∧
      t.data = s.data ∧ t.index dst = s.index src + 1 ∧ ∀ r, r ≠ dst → t.index r = s.index r :=
  ⟨s.putIndex dst (s.index src + 1), Block.Eval.op_incr s dst src hs hs, rfl,
    by simp, fun _ hr => by simp [hr]⟩

private theorem step_const_lcp {P : K → Prop} (dst : Nat) (q : ℚ) (s : Memory K)
    (hs : s.AllData P) (hq : P (q : K)) :
    ∃ t, Block.Eval (Memory.AllData P) (.op (.const dst q)) s 1 t ∧
      t.data = Function.update s.data dst (q : K) ∧ t.index = s.index :=
  ⟨s.putData dst (q : K), Block.Eval.op_const s dst q hs (hs.putData dst hq), rfl, rfl⟩

private theorem step_load_lcp {P : K → Prop} (dst addr : Nat) (s : Memory K) (hs : s.AllData P) :
    ∃ t, Block.Eval (Memory.AllData P) (.op (.load dst addr)) s 1 t ∧
      t.data = Function.update s.data dst (s.data (s.index addr)) ∧ t.index = s.index :=
  ⟨s.putData dst (s.data (s.index addr)),
    Block.Eval.op_load s dst addr hs (hs.putData dst (hs (s.index addr))), rfl, rfl⟩

private theorem step_store_lcp {P : K → Prop} (addr src : Nat) (s : Memory K) (hs : s.AllData P) :
    ∃ t, Block.Eval (Memory.AllData P) (.op (.store addr src)) s 1 t ∧
      t.data = Function.update s.data (s.index addr) (s.data src) ∧ t.index = s.index :=
  ⟨s.putData (s.index addr) (s.data src),
    Block.Eval.op_store s addr src hs (hs.putData (s.index addr) (hs src)), rfl, rfl⟩

private theorem step_sub_lcp {P : K → Prop} (dst a b : Nat) (s : Memory K) (hs : s.AllData P)
    (hres : P (s.data a - s.data b)) :
    ∃ t, Block.Eval (Memory.AllData P) (.op (.sub dst a b)) s 1 t ∧
      t.data = Function.update s.data dst (s.data a - s.data b) ∧ t.index = s.index :=
  ⟨s.putData dst (s.data a - s.data b), Block.Eval.op_sub s dst a b hs (hs.putData dst hres),
    rfl, rfl⟩

private theorem lcp_quad_bounds (N : Nat) :
    N * (N * 4 + 5) ≤ 5 * (N + 1) ^ 2 ∧
      N * N ≤ (N + 1) ^ 2 ∧
      N * N + N ≤ (N + 1) ^ 2 ∧
      N ≤ (N + 1) ^ 2 :=
  ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

def initLCPDimsPart1 : Block :=
  .seq (.op (.addrCopy 11 0))
  (.seq (Frame.addrMul 13 11 11 5 7)
  (.seq (.op (.addrCopy 15 13))
  (.seq (Frame.addrAdd 15 11 5)
  (.seq (.op (.addrCopy 17 11))
  (.seq (Frame.addrAdd 17 11 5)
  (.seq (.op (.addrCopy 19 17))
  (.seq (Frame.addrAdd 19 11 5)
  (.seq (Frame.addrDouble 21 15 5)
  (.seq (.op (.addrConst 39 51))
  (.seq (Frame.addrAdd 21 39 5)
  (.seq (Frame.addrDouble 39 13 5)
  (.seq (.op (.addrCopy 23 21))
    (Frame.addrAdd 23 39 5)))))))))))))

private theorem initLCPDimsPart1_correct {P : K → Prop} {N : Nat}
    (M : Matrix (Fin N) (Fin N) K) (q : Fin N → K)
    (hs₀ : (start [N] (lcpInput M q)).memory.AllData P) :
    let s0 := (start [N] (lcpInput M q)).memory
    ∃ t k, k ≤ 40 * (N + 1) ^ 2 + 300 ∧
      Block.Eval (Memory.AllData P) initLCPDimsPart1 s0 k t ∧
      t.data = (start [N] (lcpInput M q)).data ∧
      t.index 11 = N ∧ t.index 13 = N * N ∧ t.index 15 = N * N + N ∧
      t.index 17 = N + N ∧ t.index 19 = (N + N) + N ∧
      t.index 21 = 2 * (N * N + N) + 51 ∧
      t.index 23 = (2 * (N * N + N) + 51) + 2 * (N * N) ∧
      (∀ i, 1 ≤ i → t.index (2 * i) = 0) := by
  intro s0
  have hs0_0 : s0.index 0 = N := rfl
  obtain ⟨m1, e1, hd1, hi11_1, hoth1⟩ := step_addrCopy_lcp 11 0 s0 hs₀
  rw [hs0_0] at hi11_1
  obtain ⟨m2, k2, hk2, e2, hd2, hi13_2, hoth2⟩ :=
    Frame.addrMul_correct (dst := 13) (a := 11) (b := 11) (tmp1 := 5) (tmp2 := 7)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) m1 e1.safe_end
  rw [hi11_1] at hk2 hi13_2
  have hm2_11 : m2.index 11 = N := (hoth2 11 (by decide) (by decide) (by decide)).trans hi11_1
  obtain ⟨m3, e3, hd3, hi15_3, hoth3⟩ := step_addrCopy_lcp 15 13 m2 e2.safe_end
  rw [hi13_2] at hi15_3
  have hm3_11 : m3.index 11 = N := (hoth3 11 (by decide)).trans hm2_11
  obtain ⟨m4, k4, hk4, e4, hd4, hi15_4, hoth4⟩ :=
    Frame.addrAdd_correct (dst := 15) (addend := 11) (tmp := 5)
      (by decide) (by decide) (by decide) m3 e3.safe_end
  rw [hm3_11] at hk4; rw [hi15_3, hm3_11] at hi15_4
  have hm4_11 : m4.index 11 = N := (hoth4 11 (by decide) (by decide)).trans hm3_11
  obtain ⟨m5, e5, hd5, hi17_5, hoth5⟩ := step_addrCopy_lcp 17 11 m4 e4.safe_end
  rw [hm4_11] at hi17_5
  have hm5_11 : m5.index 11 = N := (hoth5 11 (by decide)).trans hm4_11
  obtain ⟨m6, k6, hk6, e6, hd6, hi17_6, hoth6⟩ :=
    Frame.addrAdd_correct (dst := 17) (addend := 11) (tmp := 5)
      (by decide) (by decide) (by decide) m5 e5.safe_end
  rw [hm5_11] at hk6; rw [hi17_5, hm5_11] at hi17_6
  have hm6_11 : m6.index 11 = N := (hoth6 11 (by decide) (by decide)).trans hm5_11
  obtain ⟨m7, e7, hd7, hi19_7, hoth7⟩ := step_addrCopy_lcp 19 17 m6 e6.safe_end
  rw [hi17_6] at hi19_7
  have hm7_11 : m7.index 11 = N := (hoth7 11 (by decide)).trans hm6_11
  obtain ⟨m8, k8, hk8, e8, hd8, hi19_8, hoth8⟩ :=
    Frame.addrAdd_correct (dst := 19) (addend := 11) (tmp := 5)
      (by decide) (by decide) (by decide) m7 e7.safe_end
  rw [hm7_11] at hk8; rw [hi19_7, hm7_11] at hi19_8
  have hm8_15 : m8.index 15 = N * N + N := by
    rw [hoth8 15 (by decide) (by decide), hoth7 15 (by decide),
      hoth6 15 (by decide) (by decide), hoth5 15 (by decide), hi15_4]
  obtain ⟨m9, k9, hk9, e9, hd9, hi21_9, hoth9⟩ :=
    Frame.addrDouble_correct (dst := 21) (src := 15) (tmp := 5)
      (by decide) (by decide) (by decide) m8 e8.safe_end
  rw [hm8_15] at hk9 hi21_9
  obtain ⟨m9b, e9b, hd9b, hi39_9b, hoth9b⟩ := step_addrConst_lcp 39 51 m9 e9.safe_end
  have hm9b_21 : m9b.index 21 = 2 * (N * N + N) := (hoth9b 21 (by decide)).trans hi21_9
  obtain ⟨m10, k10, hk10, e10, hd10, hi21_10, hoth10⟩ :=
    Frame.addrAdd_correct (dst := 21) (addend := 39) (tmp := 5)
      (by decide) (by decide) (by decide) m9b e9b.safe_end
  rw [hi39_9b] at hk10; rw [hm9b_21, hi39_9b] at hi21_10
  have hm10_13 : m10.index 13 = N * N := by
    rw [hoth10 13 (by decide) (by decide), hoth9b 13 (by decide),
      hoth9 13 (by decide) (by decide), hoth8 13 (by decide) (by decide),
      hoth7 13 (by decide), hoth6 13 (by decide) (by decide), hoth5 13 (by decide),
      hoth4 13 (by decide) (by decide), hoth3 13 (by decide), hi13_2]
  obtain ⟨m11, k11, hk11, e11, hd11, hi39_11, hoth11⟩ :=
    Frame.addrDouble_correct (dst := 39) (src := 13) (tmp := 5)
      (by decide) (by decide) (by decide) m10 e10.safe_end
  rw [hm10_13] at hk11 hi39_11
  have hm11_21 : m11.index 21 = 2 * (N * N + N) + 51 :=
    (hoth11 21 (by decide) (by decide)).trans hi21_10
  obtain ⟨m12, e12, hd12, hi23_12, hoth12⟩ := step_addrCopy_lcp 23 21 m11 e11.safe_end
  rw [hm11_21] at hi23_12
  have hm12_39 : m12.index 39 = 2 * (N * N) := (hoth12 39 (by decide)).trans hi39_11
  obtain ⟨m13, k13, hk13, e13, hd13, hi23_13, hoth13⟩ :=
    Frame.addrAdd_correct (dst := 23) (addend := 39) (tmp := 5)
      (by decide) (by decide) (by decide) m12 e12.safe_end
  rw [hm12_39] at hk13; rw [hi23_12, hm12_39] at hi23_13
  refine ⟨m13, _, ?_,
    e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq
      (e8.seq (e9.seq (e9b.seq (e10.seq (e11.seq (e12.seq e13)))))))))))),
    by rw [hd13, hd12, hd11, hd10, hd9b, hd9, hd8, hd7, hd6, hd5, hd4, hd3, hd2, hd1]; rfl,
    by rw [hoth13 11 (by decide) (by decide), hoth12 11 (by decide),
      hoth11 11 (by decide) (by decide), hoth10 11 (by decide) (by decide),
      hoth9b 11 (by decide), hoth9 11 (by decide) (by decide),
      hoth8 11 (by decide) (by decide), hm7_11],
    by rw [hoth13 13 (by decide) (by decide), hoth12 13 (by decide),
      hoth11 13 (by decide) (by decide), hm10_13],
    by rw [hoth13 15 (by decide) (by decide), hoth12 15 (by decide),
      hoth11 15 (by decide) (by decide), hoth10 15 (by decide) (by decide),
      hoth9b 15 (by decide), hoth9 15 (by decide) (by decide), hm8_15],
    by rw [hoth13 17 (by decide) (by decide), hoth12 17 (by decide),
      hoth11 17 (by decide) (by decide), hoth10 17 (by decide) (by decide),
      hoth9b 17 (by decide), hoth9 17 (by decide) (by decide),
      hoth8 17 (by decide) (by decide), hoth7 17 (by decide), hi17_6],
    by rw [hoth13 19 (by decide) (by decide), hoth12 19 (by decide),
      hoth11 19 (by decide) (by decide), hoth10 19 (by decide) (by decide),
      hoth9b 19 (by decide), hoth9 19 (by decide) (by decide), hi19_8],
    by rw [hoth13 21 (by decide) (by decide), hoth12 21 (by decide), hm11_21],
    hi23_13,
    fun i hi => ?_⟩
  · obtain ⟨hq1, hq2, hq3, hq4⟩ := lcp_quad_bounds N
    omega
  · have hne (r : Nat) (hr : r % 2 = 1) : 2 * i ≠ r := by omega
    rw [hoth13 _ (hne _ (by decide)) (hne _ (by decide)), hoth12 _ (hne _ (by decide)),
      hoth11 _ (hne _ (by decide)) (hne _ (by decide)),
      hoth10 _ (hne _ (by decide)) (hne _ (by decide)), hoth9b _ (hne _ (by decide)),
      hoth9 _ (hne _ (by decide)) (hne _ (by decide)),
      hoth8 _ (hne _ (by decide)) (hne _ (by decide)), hoth7 _ (hne _ (by decide)),
      hoth6 _ (hne _ (by decide)) (hne _ (by decide)), hoth5 _ (hne _ (by decide)),
      hoth4 _ (hne _ (by decide)) (hne _ (by decide)), hoth3 _ (hne _ (by decide)),
      hoth2 _ (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide)),
      hoth1 _ (hne _ (by decide))]
    have hnone : ([N] : List Nat)[2 * i]? = none :=
      List.getElem?_eq_none (by simp; omega)
    simp [s0, start, State.memory, hnone]

def initLCPDimsPart2 : Block :=
  .seq (Frame.addrDouble 39 15 5)
  (.seq (.op (.addrCopy 25 21))
  (.seq (Frame.addrAdd 25 39 5)
  (.seq (.op (.addrConst 39 16))
  (.seq (Frame.addrAdd 25 39 5)
  (.seq (Frame.addrDouble 39 11 5)
  (.seq (.op (.addrCopy 27 25))
  (.seq (Frame.addrAdd 27 39 5)
  (.seq (.op (.addrConst 39 16))
  (.seq (Frame.addrAdd 27 39 5)
  (.seq (.op (.addrConst 31 0))
  (.seq (.op (.addrConst 3 0))
  (.seq (Frame.saveTapeToOddBank 15 21)
  (.seq (.op (.addrCopy 39 27))
    (Frame.clearEvenBank 39))))))))))))))

/-- Part 1 of initialization: compute caller frame dimensions `11..31` and save `lcpInput M q` to
`baseOdd = index[21]`, then clear the initial even bank `[0 .. outOdd)`. -/
def initLCPFrameBlock : Block :=
  .seq initLCPDimsPart1 initLCPDimsPart2

theorem initLCPFrameBlock_correct {P : K → Prop} {N : Nat}
    (M : Matrix (Fin N) (Fin N) K) (q : Fin N → K)
    (hP0 : P 0) (hs₀ : (start [N] (lcpInput M q)).memory.AllData P) :
    ∃ t k, k ≤ 150 * (N + 1) ^ 2 + 1500 ∧
      Block.Eval (Memory.AllData P) initLCPFrameBlock (start [N] (lcpInput M q)).memory k t ∧
      LCPFrameState M q P t ∧
      (∀ i, t.data (2 * i) = 0 ∧ t.index (2 * i) = 0) ∧
      (∀ j, t.data (t.index 27 + 2 * j) = 0) := by
  obtain ⟨m13, kp1, hkp1, ep1, hdp1, hm13_11, hm13_13, hm13_15, hm13_17, hm13_19,
      hm13_21, hm13_23, hm13_ev⟩ := initLCPDimsPart1_correct M q hs₀
  obtain ⟨m14, k14, hk14, e14, hd14, hi39_14, hoth14⟩ :=
    Frame.addrDouble_correct (dst := 39) (src := 15) (tmp := 5)
      (by decide) (by decide) (by decide) m13 ep1.safe_end
  rw [hm13_15] at hk14 hi39_14
  have hm14_21 : m14.index 21 = 2 * (N * N + N) + 51 :=
    (hoth14 21 (by decide) (by decide)).trans hm13_21
  obtain ⟨m15, e15, hd15, hi25_15, hoth15⟩ := step_addrCopy_lcp 25 21 m14 e14.safe_end
  rw [hm14_21] at hi25_15
  have hm15_39 : m15.index 39 = 2 * (N * N + N) := (hoth15 39 (by decide)).trans hi39_14
  obtain ⟨m16, k16, hk16, e16, hd16, hi25_16, hoth16⟩ :=
    Frame.addrAdd_correct (dst := 25) (addend := 39) (tmp := 5)
      (by decide) (by decide) (by decide) m15 e15.safe_end
  rw [hm15_39] at hk16; rw [hi25_15, hm15_39] at hi25_16
  obtain ⟨m16b, e16b, hd16b, hi39_16b, hoth16b⟩ := step_addrConst_lcp 39 16 m16 e16.safe_end
  have hm16b_25 : m16b.index 25 = (2 * (N * N + N) + 51) + 2 * (N * N + N) :=
    (hoth16b 25 (by decide)).trans hi25_16
  obtain ⟨m17, k17, hk17, e17, hd17, hi25_17, hoth17⟩ :=
    Frame.addrAdd_correct (dst := 25) (addend := 39) (tmp := 5)
      (by decide) (by decide) (by decide) m16b e16b.safe_end
  rw [hi39_16b] at hk17; rw [hm16b_25, hi39_16b] at hi25_17
  have hm17_11 : m17.index 11 = N := by
    rw [hoth17 11 (by decide) (by decide), hoth16b 11 (by decide),
      hoth16 11 (by decide) (by decide), hoth15 11 (by decide),
      hoth14 11 (by decide) (by decide), hm13_11]
  obtain ⟨m18, k18, hk18, e18, hd18, hi39_18, hoth18⟩ :=
    Frame.addrDouble_correct (dst := 39) (src := 11) (tmp := 5)
      (by decide) (by decide) (by decide) m17 e17.safe_end
  rw [hm17_11] at hk18 hi39_18
  have hm18_25 : m18.index 25 = (2 * (N * N + N) + 51) + 2 * (N * N + N) + 16 :=
    (hoth18 25 (by decide) (by decide)).trans hi25_17
  obtain ⟨m19, e19, hd19, hi27_19, hoth19⟩ := step_addrCopy_lcp 27 25 m18 e18.safe_end
  rw [hm18_25] at hi27_19
  have hm19_39 : m19.index 39 = 2 * N := (hoth19 39 (by decide)).trans hi39_18
  obtain ⟨m20, k20, hk20, e20, hd20, hi27_20, hoth20⟩ :=
    Frame.addrAdd_correct (dst := 27) (addend := 39) (tmp := 5)
      (by decide) (by decide) (by decide) m19 e19.safe_end
  rw [hm19_39] at hk20; rw [hi27_19, hm19_39] at hi27_20
  obtain ⟨m20b, e20b, hd20b, hi39_20b, hoth20b⟩ := step_addrConst_lcp 39 16 m20 e20.safe_end
  have hm20b_27 : m20b.index 27 = (2 * (N * N + N) + 51) + 2 * (N * N + N) + 16 + 2 * N :=
    (hoth20b 27 (by decide)).trans hi27_20
  obtain ⟨m21, k21, hk21, e21, hd21, hi27_21, hoth21⟩ :=
    Frame.addrAdd_correct (dst := 27) (addend := 39) (tmp := 5)
      (by decide) (by decide) (by decide) m20b e20b.safe_end
  rw [hi39_20b] at hk21; rw [hm20b_27, hi39_20b] at hi27_21
  obtain ⟨m22, e22, hd22, hi31_22, hoth22⟩ := step_addrConst_lcp 31 0 m21 e21.safe_end
  obtain ⟨m23, e23, hd23, hi3_23, hoth23⟩ := step_addrConst_lcp 3 0 m22 e22.safe_end
  have hm23_data : m23.data = (start [N] (lcpInput M q)).data := by
    rw [hd23, hd22, hd21, hd20b, hd20, hd19, hd18, hd17, hd16b, hd16, hd15, hd14, hdp1]
  have hm23_11 : m23.index 11 = N := by
    rw [hoth23 11 (by decide), hoth22 11 (by decide), hoth21 11 (by decide) (by decide),
      hoth20b 11 (by decide), hoth20 11 (by decide) (by decide), hoth19 11 (by decide),
      hoth18 11 (by decide) (by decide), hm17_11]
  have hm23_13 : m23.index 13 = N * N := by
    rw [hoth23 13 (by decide), hoth22 13 (by decide), hoth21 13 (by decide) (by decide),
      hoth20b 13 (by decide), hoth20 13 (by decide) (by decide), hoth19 13 (by decide),
      hoth18 13 (by decide) (by decide), hoth17 13 (by decide) (by decide),
      hoth16b 13 (by decide), hoth16 13 (by decide) (by decide), hoth15 13 (by decide),
      hoth14 13 (by decide) (by decide), hm13_13]
  have hm23_15 : m23.index 15 = N * N + N := by
    rw [hoth23 15 (by decide), hoth22 15 (by decide), hoth21 15 (by decide) (by decide),
      hoth20b 15 (by decide), hoth20 15 (by decide) (by decide), hoth19 15 (by decide),
      hoth18 15 (by decide) (by decide), hoth17 15 (by decide) (by decide),
      hoth16b 15 (by decide), hoth16 15 (by decide) (by decide), hoth15 15 (by decide),
      hoth14 15 (by decide) (by decide), hm13_15]
  have hm23_17 : m23.index 17 = N + N := by
    rw [hoth23 17 (by decide), hoth22 17 (by decide), hoth21 17 (by decide) (by decide),
      hoth20b 17 (by decide), hoth20 17 (by decide) (by decide), hoth19 17 (by decide),
      hoth18 17 (by decide) (by decide), hoth17 17 (by decide) (by decide),
      hoth16b 17 (by decide), hoth16 17 (by decide) (by decide), hoth15 17 (by decide),
      hoth14 17 (by decide) (by decide), hm13_17]
  have hm23_19 : m23.index 19 = (N + N) + N := by
    rw [hoth23 19 (by decide), hoth22 19 (by decide), hoth21 19 (by decide) (by decide),
      hoth20b 19 (by decide), hoth20 19 (by decide) (by decide), hoth19 19 (by decide),
      hoth18 19 (by decide) (by decide), hoth17 19 (by decide) (by decide),
      hoth16b 19 (by decide), hoth16 19 (by decide) (by decide), hoth15 19 (by decide),
      hoth14 19 (by decide) (by decide), hm13_19]
  have hm23_21 : m23.index 21 = 2 * (N * N + N) + 51 := by
    rw [hoth23 21 (by decide), hoth22 21 (by decide), hoth21 21 (by decide) (by decide),
      hoth20b 21 (by decide), hoth20 21 (by decide) (by decide), hoth19 21 (by decide),
      hoth18 21 (by decide) (by decide), hoth17 21 (by decide) (by decide),
      hoth16b 21 (by decide), hoth16 21 (by decide) (by decide), hoth15 21 (by decide), hm14_21]
  have hm23_23 : m23.index 23 = (2 * (N * N + N) + 51) + 2 * (N * N) := by
    rw [hoth23 23 (by decide), hoth22 23 (by decide), hoth21 23 (by decide) (by decide),
      hoth20b 23 (by decide), hoth20 23 (by decide) (by decide), hoth19 23 (by decide),
      hoth18 23 (by decide) (by decide), hoth17 23 (by decide) (by decide),
      hoth16b 23 (by decide), hoth16 23 (by decide) (by decide), hoth15 23 (by decide),
      hoth14 23 (by decide) (by decide), hm13_23]
  have hm23_25 : m23.index 25 = (2 * (N * N + N) + 51) + 2 * (N * N + N) + 16 := by
    rw [hoth23 25 (by decide), hoth22 25 (by decide), hoth21 25 (by decide) (by decide),
      hoth20b 25 (by decide), hoth20 25 (by decide) (by decide), hoth19 25 (by decide), hm18_25]
  have hm23_27 : m23.index 27 = (2 * (N * N + N) + 51) + 2 * (N * N + N) + 16 + 2 * N + 16 := by
    rw [hoth23 27 (by decide), hoth22 27 (by decide), hi27_21]
  have hm23_31 : m23.index 31 = 0 := by
    rw [hoth23 31 (by decide), hi31_22]
  have hm23_even_idx (i : Nat) (hi : 1 ≤ i) : m23.index (2 * i) = 0 := by
    have hne (r : Nat) (hr : r % 2 = 1) : 2 * i ≠ r := by omega
    rw [hoth23 _ (hne _ (by decide)), hoth22 _ (hne _ (by decide)),
      hoth21 _ (hne _ (by decide)) (hne _ (by decide)), hoth20b _ (hne _ (by decide)),
      hoth20 _ (hne _ (by decide)) (hne _ (by decide)), hoth19 _ (hne _ (by decide)),
      hoth18 _ (hne _ (by decide)) (hne _ (by decide)),
      hoth17 _ (hne _ (by decide)) (hne _ (by decide)), hoth16b _ (hne _ (by decide)),
      hoth16 _ (hne _ (by decide)) (hne _ (by decide)), hoth15 _ (hne _ (by decide)),
      hoth14 _ (hne _ (by decide)) (hne _ (by decide)), hm13_ev i hi]
  obtain ⟨m25, k25, hk25, e25, _, hsaved_25, hhigh_25, hoth25⟩ :=
    Frame.saveTapeToOddBank_correct (lenReg := 15) (baseReg := 21)
      (by decide) (by decide) (by decide) (by decide) m23
      (by rw [hm23_15, hm23_21]; omega) hP0 e23.safe_end
  rw [hm23_15] at hk25 hsaved_25 hhigh_25
  rw [hm23_21] at hsaved_25 hhigh_25
  obtain ⟨m26, e26, hd26, hi39_26, hoth26⟩ := step_addrCopy_lcp 39 27 m25 e25.safe_end
  rw [hoth25 27 (by decide) (by decide), hm23_27] at hi39_26
  obtain ⟨t, k28, hk28, e28, hd3_t, hi3_t, heven_lt, heven_ge, hoddD_t, hoddI_t⟩ :=
    Frame.clearEvenBank_correct (countReg := 39)
      (by decide) (by decide) (by decide) (by decide) m26 hP0 e26.safe_end
  rw [hi39_26] at hk28 heven_lt heven_ge
  have ht_27 : t.index 27 = (2 * (N * N + N) + 51) + 2 * (N * N + N) + 16 + 2 * N + 16 := by
    rw [hoddI_t 27 (by decide) (by decide) (by decide) (by decide),
      hoth26 27 (by decide), hoth25 27 (by decide) (by decide), hm23_27]
  have ht_frame : LCPFrameState M q P t :=
    { allData := e28.safe_end
      data3 := hd3_t
      index3 := hi3_t
      idxN := by
        rw [hoddI_t 11 (by decide) (by decide) (by decide) (by decide),
          hoth26 11 (by decide), hoth25 11 (by decide) (by decide), hm23_11]
      idxNN := by
        rw [hoddI_t 13 (by decide) (by decide) (by decide) (by decide),
          hoth26 13 (by decide), hoth25 13 (by decide) (by decide), hm23_13]
      idxLen0 := by
        rw [hoddI_t 15 (by decide) (by decide) (by decide) (by decide),
          hoth26 15 (by decide), hoth25 15 (by decide) (by decide), hm23_15]
      idx2N := by
        rw [hoddI_t 17 (by decide) (by decide) (by decide) (by decide),
          hoth26 17 (by decide), hoth25 17 (by decide) (by decide), hm23_17]
      idx3N := by
        rw [hoddI_t 19 (by decide) (by decide) (by decide) (by decide),
          hoth26 19 (by decide), hoth25 19 (by decide) (by decide), hm23_19]
      idxBase := by
        rw [hoddI_t 21 (by decide) (by decide) (by decide) (by decide),
          hoth26 21 (by decide), hoth25 21 (by decide) (by decide), hm23_21]
      idxQ := by
        rw [hoddI_t 23 (by decide) (by decide) (by decide) (by decide),
          hoth26 23 (by decide), hoth25 23 (by decide) (by decide), hm23_23]
      idxX := by
        rw [hoddI_t 25 (by decide) (by decide) (by decide) (by decide),
          hoth26 25 (by decide), hoth25 25 (by decide) (by decide), hm23_25]
      idxOut := ht_27
      idxZero := by
        rw [hoddI_t 31 (by decide) (by decide) (by decide) (by decide),
          hoth26 31 (by decide), hoth25 31 (by decide) (by decide), hm23_31]
      savedTape := fun j hj => by
        have hodd_eq : (2 * (N * N + N) + 51) + 2 * j = 2 * ((N * N + N) + 25 + j) + 1 := by omega
        rw [hodd_eq, hoddD_t _ (by omega), hd26, ← hodd_eq, hsaved_25 j hj, hm23_data] }
  have ht_even (i : Nat) : t.data (2 * i) = 0 ∧ t.index (2 * i) = 0 := by
    let W := (2 * (N * N + N) + 51) + 2 * (N * N + N) + 16 + 2 * N + 16
    by_cases hlt : i < W
    · exact heven_lt i hlt
    · have hge : W ≤ i := Nat.le_of_not_lt hlt
      obtain ⟨hd_ge, hi_ge⟩ := heven_ge i hge
      rw [hd_ge, hi_ge, hd26, hhigh_25 (2 * i) (by dsimp [W] at hge; omega), hm23_data]
      have hlen : (lcpInput M q).length = N * N + N := lcpInput_length M q
      have hd0 : (start [N] (lcpInput M q)).data (2 * i) = 0 := by
        have hnone : (lcpInput M q)[2 * i]? = none :=
          List.getElem?_eq_none (by rw [hlen]; dsimp [W] at hge; omega)
        simp [start, hnone]
      have hi0 : m26.index (2 * i) = 0 := by
        rw [hoth26 _ (by omega), hoth25 _ (by omega) (by omega),
          hm23_even_idx i (by dsimp [W] at hge; omega)]
      exact ⟨hd0, hi0⟩
  have ht_out0 (j : Nat) : t.data (t.index 27 + 2 * j) = 0 := by
    rw [ht_27]
    have hodd_eq :
        (2 * (N * N + N) + 51) + 2 * (N * N + N) + 16 + 2 * N + 16 + 2 * j =
          2 * (2 * (N * N + N) + N + j + 41) + 1 := by omega
    rw [hodd_eq, hoddD_t _ (by omega), hd26, hhigh_25 _ (by omega), hm23_data]
    have hlen : (lcpInput M q).length = N * N + N := lcpInput_length M q
    have hnone : (lcpInput M q)[2 * (2 * (N * N + N) + N + j + 41) + 1]? = none :=
      List.getElem?_eq_none (by rw [hlen]; omega)
    simp [start, hnone]
  have ep2 : Block.Eval (Memory.AllData P) initLCPDimsPart2 m13 _ t :=
    e14.seq (e15.seq (e16.seq (e16b.seq (e17.seq (e18.seq (e19.seq
      (e20.seq (e20b.seq (e21.seq (e22.seq (e23.seq (e25.seq (e26.seq e28)))))))))))))
  refine ⟨t, _, ?_, ep1.seq ep2, ht_frame, ht_even, ht_out0⟩
  obtain ⟨_, hq2, hq3, hq4⟩ := lcp_quad_bounds N
  omega

/-- Part 2 of initialization: scan `q` (`N` entries at `qOdd = index[23]`) and set `index[29] := 1`
iff `∃ i : Fin N, q i < 0` (else `index[29] := 0`). -/
def scanQBody : Block :=
  .seq (.op (.load 17 41))
  (.seq (.branch (.scalarLT 17 11) (.op (.addrConst 29 1)) .skip)
    (addConstBlock 2 41))

def scanQBlock : Block :=
  .seq (.op (.addrConst 29 0))
  (.seq (.op (.const 11 0))
  (.seq (.op (.addrCopy 41 23))
    (Block.forRange 33 11 scanQBody)))

theorem scanQBlock_correct {P : K → Prop} {N : Nat}
    {M : Matrix (Fin N) (Fin N) K} {q : Fin N → K}
    (hP0 : P 0) (s : Memory K) (hframe : LCPFrameState M q P s)
    (heven : ∀ i, s.data (2 * i) = 0 ∧ s.index (2 * i) = 0)
    (hout0 : ∀ j, s.data (s.index 27 + 2 * j) = 0) :
    ∃ t k, k ≤ 10 * N + 10 ∧
      Block.Eval (Memory.AllData P) scanQBlock s k t ∧
      LCPFrameState M q P t ∧
      (∀ i, t.data (2 * i) = 0 ∧ t.index (2 * i) = 0) ∧
      (∀ j, t.data (t.index 27 + 2 * j) = 0) ∧
      ((t.index 29 = 1 ∧ ∃ i : Fin N, q i < 0) ∨
        (t.index 29 = 0 ∧ ∀ i : Fin N, 0 ≤ q i)) := by
  obtain ⟨m1, e1, hd1, hi29_1, hoth1⟩ := step_addrConst_lcp 29 0 s hframe.allData
  obtain ⟨m2, e2, hd2, hi_2⟩ := step_const_lcp 11 0 m1 e1.safe_end (by simpa using hP0)
  obtain ⟨m3, e3, hd3, hi41_3, hoth3⟩ := step_addrCopy_lcp 41 23 m2 e2.safe_end
  have hm3_23 : m3.index 23 = s.index 23 := by
    rw [hoth3 23 (by decide), hi_2, hoth1 23 (by decide)]
  rw [hi_2, hoth1 23 (by decide)] at hi41_3
  let I (j : Nat) (m : Memory K) : Prop :=
    LCPFrameState M q P m ∧
    (∀ i, m.data (2 * i) = 0 ∧ m.index (2 * i) = 0) ∧
    (∀ i, m.data (m.index 27 + 2 * i) = 0) ∧
    m.data 11 = 0 ∧
    m.index 33 = j ∧
    m.index 41 = m.index 23 + 2 * j ∧
    ((m.index 29 = 1 ∧ ∃ i : Fin N, i.val < j ∧ q i < 0) ∨
      (m.index 29 = 0 ∧ ∀ i : Fin N, i.val < j → 0 ≤ q i))
  have hfr3 : LCPFrameState M q P m3 :=
    hframe.preserve e3.safe_end
      (by rw [hd3, hd2, Function.update_of_ne (by decide), hd1, hframe.data3])
      (by rw [hoth3 3 (by decide), hi_2, hoth1 3 (by decide), hframe.index3])
      (fun j _ => by rw [hd3, hd2, Function.update_of_ne (by omega), hd1])
      (fun r hodd _ hns => by
        rw [hoth3 r (by intro h; exact hns (by unfold IsLCPScratchIdx; omega)),
          hi_2, hoth1 r (by intro h; exact hns (by unfold IsLCPScratchIdx; omega))])
  have hI0 : I 0 (m3.putIndex 33 0) := by
    refine ⟨hfr3.preserve e3.safe_end hfr3.data3
        (by rw [Memory.putIndex_ne _ (by decide : 3 ≠ 33), hfr3.index3])
        (fun _ _ => rfl)
        (fun r _ _ hns =>
          Memory.putIndex_ne m3 (by intro h; exact hns (by unfold IsLCPScratchIdx; omega)) 0),
      fun i => ⟨by rw [Memory.putIndex_data, hd3, hd2, Function.update_of_ne (by omega), hd1, (heven i).1],
        by rw [Memory.putIndex_ne _ (by omega : 2 * i ≠ 33),
          hoth3 _ (by omega), hi_2, hoth1 _ (by omega), (heven i).2]⟩,
      fun i => by
        rw [Memory.putIndex_data, Memory.putIndex_ne _ (by decide : 27 ≠ 33),
          hfr3.idxOut, ← hframe.idxOut, hd3, hd2,
          Function.update_of_ne (by rw [hframe.idxOut]; omega), hd1, hout0 i],
      by simp [Memory.putIndex_data, hd3, hd2],
      Memory.putIndex_same m3 33 0,
      by rw [Memory.putIndex_ne _ (by decide : 41 ≠ 33),
        Memory.putIndex_ne _ (by decide : 23 ≠ 33), hi41_3, hm3_23]; omega,
      Or.inr ⟨by rw [Memory.putIndex_ne _ (by decide : 29 ≠ 33),
        hoth3 29 (by decide), hi_2, hi29_1], fun i hi => (Nat.not_lt_zero _ hi).elim⟩⟩
  obtain ⟨t, kl, hkl, el, hIN⟩ :=
    Block.Eval.forRange_invariant (safe := Memory.AllData P) (body := scanQBody)
      33 11 N 6 I m3 e3.safe_end hI0
      (fun j m hm => ⟨hm.1.allData, hm.2.2.2.2.1, hm.1.idxN⟩)
      (fun j hj m ⟨hfm, hevm, houtm, hd11, hi33, hi41, hflag⟩ => by
        obtain ⟨u1, eu1, hdu1, hiu1⟩ := step_load_lcp 17 41 m hfm.allData
        have hq_val : m.data (m.index 41) = q ⟨j, hj⟩ := by
          rw [hi41]
          exact hfm.saved_q hj
        have hu1_17 : u1.data 17 = q ⟨j, hj⟩ := by rw [hdu1, hq_val, Function.update_self]
        have hu1_11 : u1.data 11 = 0 := by rw [hdu1, Function.update_of_ne (by decide), hd11]
        by_cases hneg : q ⟨j, hj⟩ < 0
        · have htest : (Cond.scalarLT 17 11).test u1 = true := by
            simp [Cond.test, hu1_17, hu1_11, hneg]
          obtain ⟨u2, eu2, hdu2, hi29_2, hothu2⟩ := step_addrConst_lcp 29 1 u1 eu1.safe_end
          have ebr : Block.Eval (Memory.AllData P)
              (.branch (.scalarLT 17 11) (.op (.addrConst 29 1)) .skip) u1 3 u2 :=
            by simpa using Block.Eval.branchTrue htest eu2
          obtain ⟨u3, eu3, hdu3, hi41_3', hothu3⟩ := addConstBlock_eval_lcp 2 41 u2 eu2.safe_end
          have hu3_fr : LCPFrameState M q P u3 :=
            hfm.preserve eu3.safe_end
              (by rw [hdu3, hdu2, hdu1, Function.update_of_ne (by decide), hfm.data3])
              (by rw [hothu3 3 (by decide), hothu2 3 (by decide), hiu1, hfm.index3])
              (fun a _ => by rw [hdu3, hdu2, hdu1, Function.update_of_ne (by omega)])
              (fun r _ _ hns => by
                rw [hothu3 r (by intro h; exact hns (by unfold IsLCPScratchIdx; omega)),
                  hothu2 r (by intro h; exact hns (by unfold IsLCPScratchIdx; omega)), hiu1])
          refine ⟨u3, 1 + (3 + 2), by omega, eu1.seq (ebr.seq eu3), ?_⟩
          have hu3_33 : u3.index 33 = j := by
            rw [hothu3 33 (by decide), hothu2 33 (by decide), hiu1, hi33]
          refine ⟨hu3_fr.preserve eu3.safe_end hu3_fr.data3
              (by rw [Memory.putIndex_ne _ (by decide : 3 ≠ 33), hu3_fr.index3])
              (fun _ _ => rfl)
              (fun r _ _ hns =>
                Memory.putIndex_ne u3 (by intro h; exact hns (by unfold IsLCPScratchIdx; omega)) _),
            fun i => ⟨by rw [Memory.putIndex_data, hdu3, hdu2, hdu1,
                Function.update_of_ne (by omega), (hevm i).1],
              by rw [Memory.putIndex_ne _ (by omega : 2 * i ≠ 33),
                hothu3 _ (by omega), hothu2 _ (by omega), hiu1, (hevm i).2]⟩,
            fun i => by
              rw [Memory.putIndex_data, Memory.putIndex_ne _ (by decide : 27 ≠ 33),
                hu3_fr.idxOut, ← hfm.idxOut, hdu3, hdu2, hdu1,
                Function.update_of_ne (by rw [hfm.idxOut]; omega), houtm i],
            by simp [Memory.putIndex_data, hdu3, hdu2, hu1_11],
            by rw [Memory.putIndex_same, hu3_33],
            by
              rw [Memory.putIndex_ne _ (by decide : 41 ≠ 33),
                Memory.putIndex_ne _ (by decide : 23 ≠ 33),
                hi41_3', hothu2 41 (by decide), hiu1, hi41, hu3_fr.idxQ, hfm.idxQ]; omega,
            Or.inl ⟨by rw [Memory.putIndex_ne _ (by decide : 29 ≠ 33),
              hothu3 29 (by decide), hi29_2], ⟨⟨j, hj⟩, by simp, hneg⟩⟩⟩
        · have htest : (Cond.scalarLT 17 11).test u1 = false := by
            simp [Cond.test, hu1_17, hu1_11, hneg]
          have ebr : Block.Eval (Memory.AllData P)
              (.branch (.scalarLT 17 11) (.op (.addrConst 29 1)) .skip) u1 1 u1 :=
            Block.Eval.branchFalse htest (.skip eu1.safe_end)
          obtain ⟨u3, eu3, hdu3, hi41_3', hothu3⟩ := addConstBlock_eval_lcp 2 41 u1 eu1.safe_end
          have hu3_fr : LCPFrameState M q P u3 :=
            hfm.preserve eu3.safe_end
              (by rw [hdu3, hdu1, Function.update_of_ne (by decide), hfm.data3])
              (by rw [hothu3 3 (by decide), hiu1, hfm.index3])
              (fun a _ => by rw [hdu3, hdu1, Function.update_of_ne (by omega)])
              (fun r _ _ hns => by
                rw [hothu3 r (by intro h; exact hns (by unfold IsLCPScratchIdx; omega)), hiu1])
          refine ⟨u3, 1 + (1 + 2), by omega, eu1.seq (ebr.seq eu3), ?_⟩
          have hu3_33 : u3.index 33 = j := by rw [hothu3 33 (by decide), hiu1, hi33]
          have hu3_29 : (u3.putIndex 33 (u3.index 33 + 1)).index 29 = m.index 29 := by
            rw [Memory.putIndex_ne _ (by decide : 29 ≠ 33), hothu3 29 (by decide), hiu1]
          refine ⟨hu3_fr.preserve eu3.safe_end hu3_fr.data3
              (by rw [Memory.putIndex_ne _ (by decide : 3 ≠ 33), hu3_fr.index3])
              (fun _ _ => rfl)
              (fun r _ _ hns =>
                Memory.putIndex_ne u3 (by intro h; exact hns (by unfold IsLCPScratchIdx; omega)) _),
            fun i => ⟨by rw [Memory.putIndex_data, hdu3, hdu1,
                Function.update_of_ne (by omega), (hevm i).1],
              by rw [Memory.putIndex_ne _ (by omega : 2 * i ≠ 33),
                hothu3 _ (by omega), hiu1, (hevm i).2]⟩,
            fun i => by
              rw [Memory.putIndex_data, Memory.putIndex_ne _ (by decide : 27 ≠ 33),
                hu3_fr.idxOut, ← hfm.idxOut, hdu3, hdu1,
                Function.update_of_ne (by rw [hfm.idxOut]; omega), houtm i],
            by simp [Memory.putIndex_data, hdu3, hu1_11],
            by rw [Memory.putIndex_same, hu3_33],
            by
              rw [Memory.putIndex_ne _ (by decide : 41 ≠ 33),
                Memory.putIndex_ne _ (by decide : 23 ≠ 33),
                hi41_3', hiu1, hi41, hu3_fr.idxQ, hfm.idxQ]; omega,
            ?_⟩
          rw [hu3_29]
          rcases hflag with ⟨h1, i₀, hi₀_lt, hi₀_neg⟩ | ⟨h0, hall⟩
          · exact Or.inl ⟨h1, i₀, Nat.lt_succ_of_lt hi₀_lt, hi₀_neg⟩
          · refine Or.inr ⟨h0, fun i hi => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
            · exact hall i hlt
            · have hi_eq : i = ⟨j, hj⟩ := Fin.ext heq
              rw [hi_eq]
              exact not_lt.mp hneg)
  obtain ⟨hft, hevt, houtt, _, _, _, hflagN⟩ := hIN
  refine ⟨t, 1 + (1 + (1 + kl)), by omega, e1.seq (e2.seq (e3.seq el)), hft, hevt, houtt, ?_⟩
  rcases hflagN with ⟨h1, i₀, _, hneg⟩ | ⟨h0, hall⟩
  · exact Or.inl ⟨h1, i₀, hneg⟩
  · exact Or.inr ⟨h0, fun i => hall i i.isLt⟩

/-- Zero-vector fast exit when `∀ i : Fin N, 0 ≤ q i`: exports `0` from `outOdd = index[27]` into
`data[0 .. N - 1]`. -/
def zeroExitBlock : Block :=
  Frame.exportOddToDirect 27 11

theorem zeroExitBlock_correct {P : K → Prop} {N : Nat}
    {M : Matrix (Fin N) (Fin N) K} {q : Fin N → K}
    (s : Memory K) (hframe : LCPFrameState M q P s)
    (hout0 : ∀ j, s.data (s.index 27 + 2 * j) = 0)
    (hq_nonneg : ∀ i : Fin N, 0 ≤ q i) :
    ∃ t k, k ≤ 8 * N + 13 ∧
      Block.Eval (Memory.AllData P) zeroExitBlock s k t ∧
      MonotoneLCPSolution M q (fun i : Fin N => t.data i.val) := by
  obtain ⟨t, k, hk, e, hexp⟩ :=
    Frame.exportOddToDirect_correct (srcOddReg := 27) (countReg := 11)
      (by decide) (by decide) s (by rw [hframe.idxN, hframe.idxOut]; omega) hframe.allData
  rw [hframe.idxN] at hk hexp
  refine ⟨t, k, by omega, e, ?_⟩
  have hvec : (fun i : Fin N => t.data i.val) = 0 := by
    funext i
    change t.data i.val = 0
    rw [hexp i.val i.isLt, hout0 i.val]
  rw [hvec, monotoneLCPSolution_iff_coordwise]
  refine ⟨le_refl 0, fun i => ?_, fun _ => by simp⟩
  simpa using hq_nonneg i

/-! ### Dynamic Footprint-Driven Even-Bank Reset -/

def lcpClearExp (eSub : Nat) : Nat := max eSub 2

def lcpClearCoef (subProg : Program) (cSub eSub : Nat) : Nat :=
  addressBudget subProg + cSub * 4 ^ lcpClearExp eSub + 25

def lcpResetBoundCoef (subProg : Program) (cSub eSub : Nat) : Nat :=
  (lcpClearExp eSub + 1) * (9 * 2 ^ (lcpClearExp eSub + 1) + 5) +
    16 * lcpClearCoef subProg cSub eSub + 40

theorem subroutine_even_far_zero_lcp {N : Nat}
    (subProg : Program) (cSub eSub : Nat)
    (dims : List Nat) (input : List K)
    (hdims_len : dims.length ≤ 2)
    (hdims_val : ∀ a ∈ dims, a ≤ 3 * (N + 1))
    (hinp_len : input.length ≤ 12 * (N + 1) ^ 2)
    {k_sub : Nat} {tr_sub : Fin (k_sub + 1) → State K}
    (htrace : Trace subProg (start dims input) k_sub tr_sub)
    (hk_sub : k_sub ≤ polyBound cSub eSub (4 * N))
    (f : Memory K) :
    ∀ i, lcpClearCoef subProg cSub eSub * (N + 1) ^ lcpClearExp eSub ≤ i →
      (Call.pack (tr_sub (Fin.last k_sub)).memory f).data (2 * i) = 0 ∧
      (Call.pack (tr_sub (Fin.last k_sub)).memory f).index (2 * i) = 0 := by
  intro i hi
  let S := N + 1
  let E := lcpClearExp eSub
  let B_init := addressBudget subProg + 12 * S ^ 2 + 3
  have hS1 : 1 ≤ S := by dsimp [S]; omega
  have hSE : 1 ≤ S ^ E := Nat.one_le_pow E S hS1
  have hS2_le : S ^ 2 ≤ S ^ E := Nat.pow_le_pow_right hS1 (le_max_right eSub 2)
  have hS_le_S2 : 3 * S ≤ 12 * S ^ 2 := by nlinarith
  have hinit_fp : Footprint B_init (start dims input) :=
    Footprint.initial dims input
      (hinp_len.trans (by dsimp [B_init, S]; omega))
      (hdims_len.trans (by dsimp [B_init, S]; omega))
      (fun a ha => (hdims_val a ha).trans (hS_le_S2.trans (by dsimp [B_init]; omega)))
  have hend_fp : Footprint (B_init + k_sub) (tr_sub (Fin.last k_sub)) := by
    simpa using
      trace_footprint (by dsimp [B_init]; omega : addressBudget subProg ≤ B_init)
        hinit_fp htrace (Fin.last k_sub)
  have hk_le : k_sub ≤ (cSub * 4 ^ E) * S ^ E := by
    have h4N : 4 * N + 1 ≤ 4 * S := by dsimp [S]; omega
    have h1 : (4 * N + 1) ^ eSub ≤ (4 * S) ^ E :=
      (Nat.pow_le_pow_left h4N eSub).trans
        (Nat.pow_le_pow_right (by omega : 1 ≤ 4 * S) (le_max_left eSub 2))
    calc
      k_sub ≤ cSub * (4 * N + 1) ^ eSub := hk_sub
      _ ≤ cSub * (4 * S) ^ E := Nat.mul_le_mul_left cSub h1
      _ = (cSub * 4 ^ E) * S ^ E := by rw [Nat.mul_pow, Nat.mul_assoc]
  have hbudget_le : addressBudget subProg + 4 ≤ (addressBudget subProg + 4) * S ^ E := by
    simpa using Nat.mul_le_mul_left (addressBudget subProg + 4) hSE
  have h12_le : 12 * S ^ 2 ≤ 12 * S ^ E := Nat.mul_le_mul_left 12 hS2_le
  have hlt_W : B_init + k_sub < lcpClearCoef subProg cSub eSub * S ^ E := by
    have hsum : B_init + k_sub + 1 ≤ lcpClearCoef subProg cSub eSub * S ^ E := by
      calc
        B_init + k_sub + 1 = (addressBudget subProg + 4) + 12 * S ^ 2 + k_sub := by
          dsimp [B_init]; omega
        _ ≤ (addressBudget subProg + 4) * S ^ E + 12 * S ^ E + (cSub * 4 ^ E) * S ^ E :=
          Nat.add_le_add (Nat.add_le_add hbudget_le h12_le) hk_le
        _ ≤ (addressBudget subProg + cSub * 4 ^ E + 25) * S ^ E := by ring_nf; omega
    exact Nat.lt_of_succ_le hsum
  have hlt_i : B_init + k_sub < i := lt_of_lt_of_le hlt_W hi
  refine ⟨?_, ?_⟩
  · rw [Call.data_even]
    exact hend_fp.data_zero i hlt_i
  · rw [Call.index_even]
    change 2 * (tr_sub (Fin.last k_sub)).index i = 0
    simp [hend_fp.index_zero i hlt_i]

def resetEvenBankLCP (subProg : Program) (cSub eSub : Nat) : Block :=
  .seq (.op (.addrCopy 35 11))
  (.seq (.op (.incr 35 35))
  (.seq (Frame.addrPowConst (lcpClearExp eSub) 37 35 39 5 7)
  (.seq (.op (.addrConst 35 (lcpClearCoef subProg cSub eSub)))
  (.seq (Frame.addrMul 39 35 37 5 7)
    (Frame.clearEvenBank 39)))))

theorem resetEvenBankLCP_correct {P : K → Prop} {N : Nat}
    {M : Matrix (Fin N) (Fin N) K} {q : Fin N → K}
    (subProg : Program) (cSub eSub : Nat)
    (hP0 : P 0) (s : Memory K) (hframe : LCPFrameState M q P s)
    (hfar_zero : ∀ i, lcpClearCoef subProg cSub eSub * (N + 1) ^ lcpClearExp eSub ≤ i →
      s.data (2 * i) = 0 ∧ s.index (2 * i) = 0) :
    ∃ t k, k ≤ polyBound (lcpResetBoundCoef subProg cSub eSub) (lcpClearExp eSub + 1) N ∧
      Block.Eval (Memory.AllData P) (resetEvenBankLCP subProg cSub eSub) s k t ∧
      LCPFrameState M q P t ∧
      (∀ i, t.data (2 * i) = 0 ∧ t.index (2 * i) = 0) ∧
      (∀ j, 2 * j + 1 ≠ 3 → t.data (2 * j + 1) = s.data (2 * j + 1)) := by
  let S := N + 1
  let E := lcpClearExp eSub
  let C := lcpClearCoef subProg cSub eSub
  obtain ⟨m1, e1, hd1, hi35_1, hoth1⟩ := step_addrCopy_lcp 35 11 s hframe.allData
  rw [hframe.idxN] at hi35_1
  obtain ⟨m2, e2, hd2, hi35_2, hoth2⟩ := step_incr_lcp 35 35 m1 e1.safe_end
  rw [hi35_1] at hi35_2
  change m2.index 35 = S at hi35_2
  obtain ⟨m3, k3, hk3, e3, hd3, hi37_3, hoth3⟩ :=
    Frame.addrPowConst_correct E (dst := 37) (base := 35) (acc := 39) (tmp1 := 5) (tmp2 := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) m2 e2.safe_end
  rw [hi35_2] at hk3 hi37_3
  obtain ⟨m4, e4, hd4, hi35_4, hoth4⟩ := step_addrConst_lcp 35 C m3 e3.safe_end
  have hm4_37 : m4.index 37 = S ^ E := (hoth4 37 (by decide)).trans hi37_3
  obtain ⟨m5, k5, hk5, e5, hd5, hi39_5, hoth5⟩ :=
    Frame.addrMul_correct (dst := 39) (a := 35) (b := 37) (tmp1 := 5) (tmp2 := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) m4 e4.safe_end
  rw [hi35_4, hm4_37] at hk5 hi39_5
  obtain ⟨t, k6, hk6, e6, hd3_t, hi3_t, heven_lt, heven_ge, hoddD_t, hoddI_t⟩ :=
    Frame.clearEvenBank_correct (countReg := 39)
      (by decide) (by decide) (by decide) (by decide) m5 hP0 e5.safe_end
  rw [hi39_5] at hk6 heven_lt heven_ge
  have hm5_data : m5.data = s.data := hd5.trans (hd4.trans (hd3.trans (hd2.trans hd1)))
  have hm5_even_idx (i : Nat) : m5.index (2 * i) = s.index (2 * i) := by
    have hne (r : Nat) (hr : r % 2 = 1) : 2 * i ≠ r := by omega
    rw [hoth5 _ (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide)),
      hoth4 _ (hne _ (by decide)),
      hoth3 _ (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide)),
      hoth2 _ (hne _ (by decide)), hoth1 _ (hne _ (by decide))]
  have ht_frame : LCPFrameState M q P t :=
    hframe.preserve e6.safe_end hd3_t hi3_t
      (fun j _ => by
        have hodd_eq : (2 * (N * N + N) + 51) + 2 * j = 2 * ((N * N + N) + 25 + j) + 1 := by omega
        rw [hodd_eq, hoddD_t _ (by omega), hm5_data, ← hodd_eq])
      (fun r hodd hr3 hns => by
        have hne35 : r ≠ 35 := fun h => hns (by unfold IsLCPScratchIdx; omega)
        have hne37 : r ≠ 37 := fun h => hns (by unfold IsLCPScratchIdx; omega)
        have hne39 : r ≠ 39 := fun h => hns (by unfold IsLCPScratchIdx; omega)
        have hne5 : r ≠ 5 := fun h => hns (by unfold IsLCPScratchIdx; omega)
        have hne7 : r ≠ 7 := fun h => hns (by unfold IsLCPScratchIdx; omega)
        rw [hoddI_t r hodd hr3 hne5 hne7, hoth5 r hne39 hne5 hne7, hoth4 r hne35,
          hoth3 r hne37 hne39 hne5 hne7, hoth2 r hne35, hoth1 r hne35])
  have ht_even (i : Nat) : t.data (2 * i) = 0 ∧ t.index (2 * i) = 0 := by
    by_cases hlt : i < C * S ^ E
    · exact heven_lt i hlt
    · obtain ⟨hd_ge, hi_ge⟩ := heven_ge i (Nat.le_of_not_lt hlt)
      rw [hd_ge, hm5_data, hi_ge, hm5_even_idx]
      exact hfar_zero i (Nat.le_of_not_lt hlt)
  have hS1 : 1 ≤ S := by dsimp [S]; omega
  have hSE_pos : 1 ≤ S ^ (E + 1) := Nat.one_le_pow (E + 1) S hS1
  have hS1_pow : (S + 1) ^ (E + 1) ≤ (2 * S) ^ (E + 1) :=
    Nat.pow_le_pow_left (by dsimp [S]; omega) (E + 1)
  have hk3_bound : k3 ≤ ((E + 1) * (9 * 2 ^ (E + 1) + 5)) * S ^ (E + 1) := by
    have h1 : (S + 1) ^ (E + 1) * 9 + 5 ≤ (9 * 2 ^ (E + 1) + 5) * S ^ (E + 1) := by
      have hmul : (S + 1) ^ (E + 1) * 9 ≤ (9 * 2 ^ (E + 1)) * S ^ (E + 1) := by
        calc
          (S + 1) ^ (E + 1) * 9 ≤ (2 * S) ^ (E + 1) * 9 := Nat.mul_le_mul_right 9 hS1_pow
          _ = (9 * 2 ^ (E + 1)) * S ^ (E + 1) := by rw [Nat.mul_pow]; ring
      have h5 : 5 ≤ 5 * S ^ (E + 1) := by simpa using Nat.mul_le_mul_left 5 hSE_pos
      calc
        (S + 1) ^ (E + 1) * 9 + 5 ≤ (9 * 2 ^ (E + 1)) * S ^ (E + 1) + 5 * S ^ (E + 1) :=
          Nat.add_le_add hmul h5
        _ = (9 * 2 ^ (E + 1) + 5) * S ^ (E + 1) := by ring
    calc
      k3 ≤ (E + 1) * ((S + 1) ^ (E + 1) * 9 + 5) := hk3
      _ ≤ (E + 1) * ((9 * 2 ^ (E + 1) + 5) * S ^ (E + 1)) := Nat.mul_le_mul_left (E + 1) h1
      _ = ((E + 1) * (9 * 2 ^ (E + 1) + 5)) * S ^ (E + 1) := by ring
  have hSE_le_SE1 : S ^ E ≤ S ^ (E + 1) := Nat.pow_le_pow_right hS1 (Nat.le_succ E)
  have hk56_bound : k5 + k6 + 10 ≤ (16 * C + 40) * S ^ (E + 1) := by
    have hCS : C * S ^ E ≤ C * S ^ (E + 1) := Nat.mul_le_mul_left C hSE_le_SE1
    have hC5 : 5 * C ≤ 5 * (C * S ^ (E + 1)) :=
      Nat.mul_le_mul_left 5 (by simpa using Nat.mul_le_mul_left C hSE_pos)
    have h40 : 40 ≤ 40 * S ^ (E + 1) := by simpa using Nat.mul_le_mul_left 40 hSE_pos
    have hk5_exp : C * (S ^ E * 4 + 5) = 4 * (C * S ^ E) + 5 * C := by ring
    rw [hk5_exp] at hk5
    have hsum : k5 + k6 + 10 ≤ 11 * (C * S ^ E) + 5 * C + 40 := by omega
    calc
      k5 + k6 + 10 ≤ 11 * (C * S ^ E) + 5 * C + 40 := hsum
      _ ≤ 11 * (C * S ^ (E + 1)) + 5 * (C * S ^ (E + 1)) + 40 * S ^ (E + 1) :=
        Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 11 hCS) hC5) h40
      _ = (16 * C + 40) * S ^ (E + 1) := by ring
  refine ⟨t, 1 + (1 + (k3 + (1 + (k5 + k6)))), ?_,
    e1.seq (e2.seq (e3.seq (e4.seq (e5.seq e6)))),
    ht_frame, ht_even, fun j hj => (hoddD_t j hj).trans (by rw [hm5_data])⟩
  unfold polyBound lcpResetBoundCoef
  change 1 + (1 + (k3 + (1 + (k5 + k6)))) ≤
    ((E + 1) * (9 * 2 ^ (E + 1) + 5) + 16 * C + 40) * S ^ (E + 1)
  have hsplit :
      ((E + 1) * (9 * 2 ^ (E + 1) + 5) + 16 * C + 40) * S ^ (E + 1) =
        ((E + 1) * (9 * 2 ^ (E + 1) + 5)) * S ^ (E + 1) + (16 * C + 40) * S ^ (E + 1) := by
    ring
  rw [hsplit]
  omega

/-! ### Top `-I_N` Diagonal Helper (Shared by Call 1 and Call 3) -/

private theorem row_col_lt_mul_lcp {r c N : Nat} (hr : r < N) (hc : c < N) :
    r * N + c < N * N := by nlinarith

private theorem row_col_inj_lcp {r₁ c₁ r₂ c₂ N : Nat} (hc₁ : c₁ < N) (hc₂ : c₂ < N)
    (h : r₁ * N + c₁ = r₂ * N + c₂) : r₁ = r₂ ∧ c₁ = c₂ := by
  have hr : r₁ = r₂ := by
    by_cases h1 : r₁ < r₂
    · have : r₁ + 1 ≤ r₂ := by omega
      nlinarith
    · by_cases h2 : r₂ < r₁
      · have : r₂ + 1 ≤ r₁ := by omega
        nlinarith
      · omega
  subst hr
  exact ⟨rfl, by omega⟩

private theorem neg_id_cost_bound_lcp (N : Nat) :
    1 + (N * (((N + 1) * (N + 1) * 16 + (N + 1) * 14 + 12) + 3) + 2) ≤ 32 * (N + 1) ^ 3 := by
  nlinarith

private theorem sign_row_cost_bound_lcp (N : Nat) :
    ((N + 1) + (N + N)) * (N + 1) * 40 + (N * N + N) * 60 + 200 ≤ 240 * (N + 1) ^ 2 := by
  nlinarith

private theorem sign_loop_cost_bound_lcp (N : Nat) :
    1 + (1 + (N * (240 * (N + 1) ^ 2 + 3) + 2)) ≤ 250 * (N + 1) ^ 3 := by
  nlinarith

def writeNegIdentityBlock : Block :=
  .seq (.op (.const 15 (-1)))
    (Block.forRange 33 11 (writeEvenCell 33 33 11 15))

theorem writeNegIdentityBlock_correct {P : K → Prop} {N : Nat}
    {M : Matrix (Fin N) (Fin N) K} {q : Fin N → K}
    (hPm1 : P (-1)) (s : Memory K) (hframe : LCPFrameState M q P s)
    (heven0 : ∀ i, s.data (2 * i) = 0) :
    ∃ t k, k ≤ 32 * (N + 1) ^ 3 ∧
      Block.Eval (Memory.AllData P) writeNegIdentityBlock s k t ∧
      LCPFrameState M q P t ∧
      (∀ r < N, ∀ c < N, t.data (2 * (r * N + c)) = if r = c then -1 else 0) ∧
      (∀ idx, N * N ≤ idx → t.data (2 * idx) = 0) ∧
      (∀ j, 2 * j + 1 ≠ 15 → t.data (2 * j + 1) = s.data (2 * j + 1)) ∧
      (∀ i, t.index (2 * i) = s.index (2 * i)) := by
  obtain ⟨m1, e1, hd1, hi1⟩ := step_const_lcp 15 (-1) s hframe.allData (by simpa using hPm1)
  let I (j : Nat) (m : Memory K) : Prop :=
    LCPFrameState M q P m ∧
    m.data 15 = -1 ∧
    m.index 33 = j ∧
    (∀ r < N, ∀ c < N, m.data (2 * (r * N + c)) = if r < j ∧ r = c then -1 else 0) ∧
    (∀ idx, N * N ≤ idx → m.data (2 * idx) = 0) ∧
    (∀ a, 2 * a + 1 ≠ 15 → m.data (2 * a + 1) = s.data (2 * a + 1)) ∧
    (∀ i, m.index (2 * i) = s.index (2 * i))
  have hfr1 : LCPFrameState M q P m1 :=
    hframe.preserve e1.safe_end
      (by rw [hd1, Function.update_of_ne (by decide), hframe.data3])
      (by rw [hi1, hframe.index3])
      (fun j _ => by rw [hd1, Function.update_of_ne (by omega)])
      (fun _ _ _ _ => by rw [hi1])
  have hI0 : I 0 (m1.putIndex 33 0) :=
    ⟨hfr1.preserve e1.safe_end hfr1.data3
        (by rw [Memory.putIndex_ne _ (by decide : 3 ≠ 33), hfr1.index3])
        (fun _ _ => rfl)
        (fun r _ _ hns =>
          Memory.putIndex_ne m1 (by intro h; exact hns (by unfold IsLCPScratchIdx; omega)) 0),
      by simp [Memory.putIndex_data, hd1],
      Memory.putIndex_same m1 33 0,
      fun r _ c _ => by
        simp only [Nat.not_lt_zero, false_and, ↓reduceIte, Memory.putIndex_data]
        rw [hd1, Function.update_of_ne (by omega), heven0],
      fun idx _ => by
        rw [Memory.putIndex_data, hd1, Function.update_of_ne (by omega), heven0],
      fun a ha => by rw [Memory.putIndex_data, hd1, Function.update_of_ne ha],
      fun i => by rw [Memory.putIndex_ne _ (by omega : 2 * i ≠ 33), hi1]⟩
  let Bbody := (N + 1) * (N + 1) * 16 + (N + 1) * 14 + 12
  obtain ⟨t, kl, hkl, el, hIN⟩ :=
    Block.Eval.forRange_invariant (safe := Memory.AllData P)
      (body := writeEvenCell 33 33 11 15) 33 11 N Bbody I m1 e1.safe_end hI0
      (fun j m hm => ⟨hm.1.allData, hm.2.2.1, hm.1.idxN⟩)
      (fun j hj m ⟨hfm, hd15, hi33, htop, hhigh, hodd, hevI⟩ => by
        obtain ⟨u, ku, hku, eu, hdu, hothu⟩ :=
          writeEvenCell_correct (rowReg := 33) (colReg := 33) (strideReg := 11) (valScalarReg := 15)
            (by decide) (by decide) (by decide) m hfm.allData
        rw [hi33, hfm.idxN] at hku hdu
        rw [hd15] at hdu
        have hu_fr : LCPFrameState M q P u :=
          hfm.preserve eu.safe_end
            (by rw [hdu, Function.update_of_ne (by omega), hfm.data3])
            (by rw [hothu 3 (by decide) (by decide) (by decide) (by decide), hfm.index3])
            (fun a _ => by rw [hdu, Function.update_of_ne (by omega)])
            (fun r _ _ hns => hothu r
              (fun h => hns (by unfold IsLCPScratchIdx; omega))
              (fun h => hns (by unfold IsLCPScratchIdx; omega))
              (fun h => hns (by unfold IsLCPScratchIdx; omega))
              (fun h => hns (by unfold IsLCPScratchIdx; omega)))
        have hku_B : ku ≤ Bbody := by
          dsimp [Bbody]
          have h1 : (j + 1) * (N + 1) ≤ (N + 1) * (N + 1) :=
            Nat.mul_le_mul_right (N + 1) (by omega)
          omega
        have hu33 : u.index 33 = j :=
          (hothu 33 (by decide) (by decide) (by decide) (by decide)).trans hi33
        refine ⟨u, ku, hku_B, eu, ?_⟩
        refine ⟨hu_fr.preserve eu.safe_end hu_fr.data3
            (by rw [Memory.putIndex_ne _ (by decide : 3 ≠ 33), hu_fr.index3])
            (fun _ _ => rfl)
            (fun r _ _ hns =>
              Memory.putIndex_ne u (by intro h; exact hns (by unfold IsLCPScratchIdx; omega)) _),
          by rw [Memory.putIndex_data, hdu, Function.update_of_ne (by omega), hd15],
          by rw [Memory.putIndex_same, hu33],
          fun r hr c hc => by
            rw [Memory.putIndex_data, hdu]
            by_cases hhit : r = j ∧ c = j
            · obtain ⟨rfl, rfl⟩ := hhit
              rw [Function.update_self]
              simp
            · have hne_idx : r * N + c ≠ j * N + j := fun heq =>
                hhit (row_col_inj_lcp hc hj heq)
              rw [Function.update_of_ne (by omega), htop r hr c hc]
              by_cases hrc : r = c
              · subst hrc
                have hrne : r ≠ j := fun h => hhit ⟨h, h⟩
                have hiff : (r < j + 1) ↔ (r < j) := by omega
                simp [hiff]
              · simp [hrc],
          fun idx hidx => by
            have hlt_jN : j * N + j < N * N := row_col_lt_mul_lcp hj hj
            rw [Memory.putIndex_data, hdu, Function.update_of_ne (by omega), hhigh idx hidx],
          fun a ha => by
            rw [Memory.putIndex_data, hdu, Function.update_of_ne (by omega), hodd a ha],
          fun i => by
            rw [Memory.putIndex_ne _ (by omega : 2 * i ≠ 33),
              hothu _ (by omega) (by omega) (by omega) (by omega), hevI i]⟩)
  obtain ⟨hft, _, _, htopN, hhighN, hoddN, hevIN⟩ := hIN
  refine ⟨t, 1 + kl, ?_, e1.seq el, hft,
    fun r hr c hc => by simpa [hr] using htopN r hr c hc,
    hhighN, hoddN, hevIN⟩
  have h1 := neg_id_cost_bound_lcp N
  dsimp [Bbody] at hkl
  omega

/-! ### Stage 1 Assembly (`lcpLinearMatrix M`, `lcpLinearRHS q`) and Certificate Extraction -/

def assembleLCPLinearLP : Block :=
  .seq (Frame.addrDouble 0 17 5)
  (.seq (Frame.addrDouble 2 11 5)
  (.seq writeNegIdentityBlock
  (.seq (Frame.addrDouble 39 13 5)
  (.seq (Frame.copyStrided2 21 39 13 true)
  (.seq (Frame.addrDouble 39 13 5)
  (.seq (Frame.addrAdd 39 11 5)
  (.seq (Frame.addrDouble 41 39 5)
    (Frame.copyStrided2 23 41 11 false))))))))

theorem assembleLCPLinearLP_correct {P : K → Prop} {N : Nat}
    {M : Matrix (Fin N) (Fin N) K} {q : Fin N → K}
    (hPm1 : P (-1)) (hPneg : ∀ x, P x → P (-x))
    (s : Memory K) (hframe : LCPFrameState M q P s)
    (heven : ∀ i, s.data (2 * i) = 0 ∧ s.index (2 * i) = 0) :
    ∃ t k, k ≤ 110 * (N + 1) ^ 3 ∧
      Block.Eval (Memory.AllData P) assembleLCPLinearLP s k t ∧
      LCPFrameState M q P t ∧
      Call.pack (start [N + N, N]
        (lpInput (lcpLinearMatrix M) (lcpLinearRHS q))).memory (Call.oddFrame t) = t := by
  obtain ⟨m1, k1, hk1, e1, hd1, hi0_1, hoth1⟩ :=
    Frame.addrDouble_correct (dst := 0) (src := 17) (tmp := 5)
      (by decide) (by decide) (by decide) s hframe.allData
  rw [hframe.idx2N] at hk1 hi0_1
  have hm1_11 : m1.index 11 = N := (hoth1 11 (by decide) (by decide)).trans hframe.idxN
  obtain ⟨m2, k2, hk2, e2, hd2, hi2_2, hoth2⟩ :=
    Frame.addrDouble_correct (dst := 2) (src := 11) (tmp := 5)
      (by decide) (by decide) (by decide) m1 e1.safe_end
  rw [hm1_11] at hk2 hi2_2
  have hm2_data : m2.data = s.data := hd2.trans hd1
  have hfr2 : LCPFrameState M q P m2 :=
    hframe.preserve e2.safe_end (by rw [hm2_data, hframe.data3])
      (by rw [hoth2 3 (by decide) (by decide), hoth1 3 (by decide) (by decide), hframe.index3])
      (fun _ _ => by rw [hm2_data])
      (fun r hodd _ hns => by
        have hne5 : r ≠ 5 := fun h => hns (by unfold IsLCPScratchIdx; omega)
        rw [hoth2 r (by omega) hne5, hoth1 r (by omega) hne5])
  obtain ⟨m3, k3, hk3, e3, hfr3, htop3, hhigh3, _, hevI3⟩ :=
    writeNegIdentityBlock_correct hPm1 m2 hfr2 (fun i => by rw [hm2_data, (heven i).1])
  obtain ⟨m4, k4, hk4, e4, hd4, hi39_4, hoth4⟩ :=
    Frame.addrDouble_correct (dst := 39) (src := 13) (tmp := 5)
      (by decide) (by decide) (by decide) m3 e3.safe_end
  rw [hfr3.idxNN] at hk4 hi39_4
  have hfr4 : LCPFrameState M q P m4 :=
    hfr3.preserve e4.safe_end (by rw [hd4, hfr3.data3])
      (by rw [hoth4 3 (by decide) (by decide), hfr3.index3])
      (fun _ _ => by rw [hd4])
      (fun r _ _ hns => hoth4 r
        (fun h => hns (by unfold IsLCPScratchIdx; omega))
        (fun h => hns (by unfold IsLCPScratchIdx; omega)))
  obtain ⟨m5, k5, hk5, e5, hcp5, hrest5, hoth5⟩ :=
    Frame.copyStrided2_correct (srcReg := 21) (dstReg := 39) (countReg := 13) (negate := true)
      (by decide) (by decide) (by decide) m4
      (by rw [hfr4.idxBase, hi39_4]; omega)
      (fun a _ => by rw [hfr4.idxBase]; omega)
      (fun a _ => by rw [hi39_4]; omega)
      (fun _ => hfr4.data3) (fun _ x hx => hPneg x hx) e4.safe_end
  rw [hfr4.idxNN] at hk5 hcp5 hrest5
  rw [hfr4.idxBase, hi39_4] at hcp5
  rw [hi39_4] at hrest5
  have hfr5 : LCPFrameState M q P m5 :=
    hfr4.preserve e5.safe_end
      (by rw [hrest5 3 (by decide) (fun _ _ => by omega), hfr4.data3])
      (by rw [hoth5 3 (by decide) (by decide) (by decide), hfr4.index3])
      (fun j _ => hrest5 _ (by omega) (fun _ _ => by omega))
      (fun r _ _ hns => hoth5 r
        (fun h => hns (by unfold IsLCPScratchIdx; omega))
        (fun h => hns (by unfold IsLCPScratchIdx; omega))
        (fun h => hns (by unfold IsLCPScratchIdx; omega)))
  obtain ⟨m6, k6, hk6, e6, hd6, hi39_6, hoth6⟩ :=
    Frame.addrDouble_correct (dst := 39) (src := 13) (tmp := 5)
      (by decide) (by decide) (by decide) m5 e5.safe_end
  rw [hfr5.idxNN] at hk6 hi39_6
  have hm6_11 : m6.index 11 = N := (hoth6 11 (by decide) (by decide)).trans hfr5.idxN
  obtain ⟨m7, k7, hk7, e7, hd7, hi39_7, hoth7⟩ :=
    Frame.addrAdd_correct (dst := 39) (addend := 11) (tmp := 5)
      (by decide) (by decide) (by decide) m6 e6.safe_end
  rw [hm6_11] at hk7; rw [hi39_6, hm6_11] at hi39_7
  obtain ⟨m8, k8, hk8, e8, hd8, hi41_8, hoth8⟩ :=
    Frame.addrDouble_correct (dst := 41) (src := 39) (tmp := 5)
      (by decide) (by decide) (by decide) m7 e7.safe_end
  rw [hi39_7] at hk8 hi41_8
  have hm8_data : m8.data = m5.data := hd8.trans (hd7.trans hd6)
  have hfr8 : LCPFrameState M q P m8 :=
    hfr5.preserve e8.safe_end (by rw [hm8_data, hfr5.data3])
      (by rw [hoth8 3 (by decide) (by decide), hoth7 3 (by decide) (by decide),
        hoth6 3 (by decide) (by decide), hfr5.index3])
      (fun _ _ => by rw [hm8_data])
      (fun r _ _ hns => by
        have hne5 : r ≠ 5 := fun h => hns (by unfold IsLCPScratchIdx; omega)
        have hne39 : r ≠ 39 := fun h => hns (by unfold IsLCPScratchIdx; omega)
        have hne41 : r ≠ 41 := fun h => hns (by unfold IsLCPScratchIdx; omega)
        rw [hoth8 r hne41 hne5, hoth7 r hne39 hne5, hoth6 r hne39 hne5])
  obtain ⟨t, k9, hk9, e9, hcp9, hrest9, hoth9⟩ :=
    Frame.copyStrided2_correct (srcReg := 23) (dstReg := 41) (countReg := 11) (negate := false)
      (by decide) (by decide) (by decide) m8
      (by rw [hfr8.idxQ, hi41_8]; omega)
      (fun a _ => by rw [hfr8.idxQ]; omega)
      (fun a _ => by rw [hi41_8]; omega)
      (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h) e8.safe_end
  rw [hfr8.idxN] at hk9 hcp9 hrest9
  rw [hi41_8] at hcp9 hrest9
  have hfr_t : LCPFrameState M q P t :=
    hfr8.preserve e9.safe_end
      (by rw [hrest9 3 (by decide) (fun _ _ => by omega), hfr8.data3])
      (by rw [hoth9 3 (by decide) (by decide) (by decide), hfr8.index3])
      (fun j _ => hrest9 _ (by omega) (fun _ _ => by omega))
      (fun r _ _ hns => hoth9 r
        (fun h => hns (by unfold IsLCPScratchIdx; omega))
        (fun h => hns (by unfold IsLCPScratchIdx; omega))
        (fun h => hns (by unfold IsLCPScratchIdx; omega)))
  have hpack :
      Call.pack (start [N + N, N]
        (lpInput (lcpLinearMatrix M) (lcpLinearRHS q))).memory (Call.oddFrame t) = t := by
    apply Call.pack_oddFrame_eq
    · intro idx
      have hm4_ev (a : Nat) : m4.data (2 * a) = m3.data (2 * a) := by rw [hd4]
      by_cases hmat : idx < (N + N) * N
      · have hposN : 0 < N := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hmat
        have h2NN : (N + N) * N = 2 * (N * N) := by ring
        let r := idx / N
        let c := idx % N
        have hc : c < N := Nat.mod_lt idx hposN
        have hr : r < N + N := (Nat.div_lt_iff_lt_mul hposN).mpr hmat
        have hrc : r * N + c = idx := by
          dsimp [r, c]
          simpa [Nat.mul_comm] using Nat.div_add_mod idx N
        have hstart_mat :
            (start [N + N, N] (lpInput (lcpLinearMatrix M) (lcpLinearRHS q))).memory.data idx =
              lcpLinearMatrix M ⟨r, hr⟩ ⟨c, hc⟩ := by
          rw [← hrc]
          simpa [start, State.memory] using congrArg (fun o => o.getD 0)
            (lpInput_getElem?_A (lcpLinearMatrix M) (lcpLinearRHS q) hr hc)
        rw [hstart_mat, hrest9 (2 * idx) (by omega) (fun j _ => by omega), hm8_data]
        by_cases hr1 : r < N
        · have hltNN : idx < N * N := hrc ▸ row_col_lt_mul_lcp hr1 hc
          rw [hrest5 (2 * idx) (by omega) (fun j _ => by omega), hm4_ev, ← hrc,
            htop3 r hr1 c hc, lcpLinearMatrix_apply_top M hr hr1 ⟨c, hc⟩]
        · have hgeN : N ≤ r := Nat.le_of_not_lt hr1
          let i := r - N
          have hi : i < N := by dsimp [i]; omega
          let k := i * N + c
          have hk_lt : k < N * N := row_col_lt_mul_lcp hi hc
          have hidx_eq : 2 * idx = 2 * (N * N) + 2 * k := by
            have : r = N + i := by dsimp [i]; omega
            rw [← hrc, this]; dsimp [k]; ring
          rw [hidx_eq, hcp5 k hk_lt]
          simp only [ ↓reduceIte]
          rw [show m4.data ((2 * (N * N + N) + 51) + 2 * k) = M ⟨i, hi⟩ ⟨c, hc⟩ from
            hfr4.saved_M hi hc,
            lcpLinearMatrix_apply_bot M hr hgeN ⟨c, hc⟩]
      · by_cases hrhs : idx < (N + N) * N + (N + N)
        · let r := idx - (N + N) * N
          have hr : r < N + N := by dsimp [r]; omega
          have hidx_r : idx = (N + N) * N + r := by dsimp [r]; omega
          have hstart_rhs :
              (start [N + N, N] (lpInput (lcpLinearMatrix M) (lcpLinearRHS q))).memory.data idx =
                lcpLinearRHS q ⟨r, hr⟩ := by
            rw [hidx_r]
            simpa [start, State.memory] using congrArg (fun o => o.getD 0)
              (lpInput_getElem?_b (lcpLinearMatrix M) (lcpLinearRHS q) hr)
          rw [hstart_rhs]
          by_cases hr1 : r < N
          · have h2NN : (N + N) * N = 2 * (N * N) := by ring
            rw [hrest9 (2 * idx) (by omega) (fun j _ => by omega), hm8_data,
              hrest5 (2 * idx) (by omega) (fun j hj => by omega), hm4_ev,
              hhigh3 idx (by omega), lcpLinearRHS_apply_top q hr hr1]
          · have hgeN : N ≤ r := Nat.le_of_not_lt hr1
            let i := r - N
            have hi : i < N := by dsimp [i]; omega
            have hidx_eq : 2 * idx = 2 * (2 * (N * N) + N) + 2 * i := by
              have : r = N + i := by dsimp [i]; omega
              rw [hidx_r, this]; ring
            rw [hidx_eq, hcp9 i hi]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hfr8.saved_q hi, lcpLinearRHS_apply_bot q hr hgeN]
        · have hlen : (lpInput (lcpLinearMatrix M) (lcpLinearRHS q)).length =
              (N + N) * N + (N + N) := lpInput_length _ _
          have hnone : (lpInput (lcpLinearMatrix M) (lcpLinearRHS q))[idx]? = none :=
            List.getElem?_eq_none (by rw [hlen]; omega)
          have hstart0 :
              (start [N + N, N] (lpInput (lcpLinearMatrix M) (lcpLinearRHS q))).memory.data idx = 0 := by
            simp [start, State.memory, hnone]
          have h2NN : (N + N) * N = 2 * (N * N) := by ring
          rw [hstart0, hrest9 (2 * idx) (by omega) (fun j hj => by omega), hm8_data,
            hrest5 (2 * idx) (by omega) (fun j hj => by omega), hm4_ev, hhigh3 idx (by omega)]
    · intro i
      have ht_ev_idx : t.index (2 * i) = m2.index (2 * i) := by
        rw [hoth9 _ (by omega) (by omega) (by omega),
          hoth8 _ (by omega) (by omega), hoth7 _ (by omega) (by omega),
          hoth6 _ (by omega) (by omega), hoth5 _ (by omega) (by omega) (by omega),
          hoth4 _ (by omega) (by omega), hevI3 i]
      rw [ht_ev_idx]
      match i with
      | 0 =>
        rw [hoth2 0 (by decide) (by decide), hi0_1]
        rfl
      | 1 =>
        rw [hi2_2]
        rfl
      | i + 2 =>
        rw [hoth2 _ (by omega) (by omega), hoth1 _ (by omega) (by omega), (heven (i + 2)).2]
        simp [start, State.memory]
  refine ⟨t, _, ?_,
    e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq e9))))))),
    hfr_t, hpack⟩
  obtain ⟨_, hq2, _, hq4⟩ := lcp_quad_bounds N
  have hq5 : (N + 1) ^ 2 ≤ (N + 1) ^ 3 :=
    Nat.pow_le_pow_right (by omega : 1 ≤ N + 1) (by decide : 2 ≤ 3)
  have h1 : 1 ≤ (N + 1) ^ 3 := Nat.one_le_pow 3 (N + 1) (by omega)
  omega

/-- Extract dual `MonotoneLCPCertificate` `u i = y₁ (N + i)` from Call-1 `LPCertificate` output
`data[2 * (N + i)]` into `data[0 .. N - 1]`. -/
def extractLCPCertificate : Block :=
  .seq (.op (.addrCopy 39 17))
  (.seq (Frame.copyStrided2 39 27 11 false)
    (Frame.exportOddToDirect 27 11))

theorem extractLCPCertificate_correct {P : K → Prop} {N : Nat}
    {M : Matrix (Fin N) (Fin N) K} {q : Fin N → K}
    (s : Memory K) (hframe : LCPFrameState M q P s) :
    ∃ t k, k ≤ 18 * N + 20 ∧
      Block.Eval (Memory.AllData P) extractLCPCertificate s k t ∧
      (∀ i < N, t.data i = s.data (2 * (N + i))) := by
  obtain ⟨m1, e1, hd1, hi39_1, hoth1⟩ := step_addrCopy_lcp 39 17 s hframe.allData
  rw [hframe.idx2N] at hi39_1
  have hm1_27 : m1.index 27 = s.index 27 := hoth1 27 (by decide)
  have hm1_11 : m1.index 11 = N := (hoth1 11 (by decide)).trans hframe.idxN
  obtain ⟨m2, k2, hk2, e2, hcp2, _, hoth2⟩ :=
    Frame.copyStrided2_correct (srcReg := 39) (dstReg := 27) (countReg := 11) (negate := false)
      (by decide) (by decide) (by decide) m1
      (by rw [hi39_1, hm1_27, hframe.idxOut]; omega)
      (fun a _ => by rw [hi39_1]; omega)
      (fun a _ => by rw [hm1_27, hframe.idxOut]; omega)
      (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h) e1.safe_end
  rw [hm1_11] at hk2 hcp2
  rw [hi39_1, hm1_27] at hcp2
  have hm2_27 : m2.index 27 = s.index 27 :=
    (hoth2 27 (by decide) (by decide) (by decide)).trans hm1_27
  have hm2_11 : m2.index 11 = N :=
    (hoth2 11 (by decide) (by decide) (by decide)).trans hm1_11
  obtain ⟨t, k3, hk3, e3, hexp3⟩ :=
    Frame.exportOddToDirect_correct (srcOddReg := 27) (countReg := 11)
      (by decide) (by decide) m2
      (by rw [hm2_11, hm2_27, hframe.idxOut]; omega) e2.safe_end
  rw [hm2_11] at hk3 hexp3
  rw [hm2_27] at hexp3
  refine ⟨t, 1 + (k2 + k3), by omega, e1.seq (e2.seq e3), fun i hi => ?_⟩
  rw [hexp3 i hi, hcp2 i hi]
  simp only [Bool.false_eq_true, ↓reduceIte, hd1]
  congr 1; omega

/-! ### Stage 2 Assembly (`start [N] (lcpInput M q)`) and Sign-Vector Save (`saveSignFromEven`) -/

def assembleSignOracleInput : Block :=
  .seq (Frame.addrDouble 0 11 5)
  (.seq (.op (.addrConst 39 0))
    (Frame.copyStrided2 21 39 15 false))

theorem assembleSignOracleInput_correct {P : K → Prop} {N : Nat}
    {M : Matrix (Fin N) (Fin N) K} {q : Fin N → K}
    (s : Memory K) (hframe : LCPFrameState M q P s)
    (heven : ∀ i, s.data (2 * i) = 0 ∧ s.index (2 * i) = 0) :
    ∃ t k, k ≤ 25 * (N + 1) ^ 2 ∧
      Block.Eval (Memory.AllData P) assembleSignOracleInput s k t ∧
      LCPFrameState M q P t ∧
      Call.pack (start [N] (lcpInput M q)).memory (Call.oddFrame t) = t := by
  obtain ⟨m1, k1, hk1, e1, hd1, hi0_1, hoth1⟩ :=
    Frame.addrDouble_correct (dst := 0) (src := 11) (tmp := 5)
      (by decide) (by decide) (by decide) s hframe.allData
  rw [hframe.idxN] at hk1 hi0_1
  obtain ⟨m2, e2, hd2, hi39_2, hoth2⟩ := step_addrConst_lcp 39 0 m1 e1.safe_end
  have hm2_data : m2.data = s.data := hd2.trans hd1
  have hm2_21 : m2.index 21 = 2 * (N * N + N) + 51 :=
    (hoth2 21 (by decide)).trans ((hoth1 21 (by decide) (by decide)).trans hframe.idxBase)
  have hm2_15 : m2.index 15 = N * N + N :=
    (hoth2 15 (by decide)).trans ((hoth1 15 (by decide) (by decide)).trans hframe.idxLen0)
  obtain ⟨t, k3, hk3, e3, hcp3, hrest3, hoth3⟩ :=
    Frame.copyStrided2_correct (srcReg := 21) (dstReg := 39) (countReg := 15) (negate := false)
      (by decide) (by decide) (by decide) m2
      (by rw [hm2_21, hi39_2]; omega)
      (fun a _ => by rw [hm2_21]; omega)
      (fun a _ => by rw [hi39_2]; omega)
      (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h) e2.safe_end
  rw [hm2_15] at hk3 hcp3 hrest3
  rw [hm2_21, hi39_2] at hcp3
  rw [hi39_2] at hrest3
  have hfr_t : LCPFrameState M q P t :=
    hframe.preserve e3.safe_end
      (by rw [hrest3 3 (by decide) (fun _ _ => by omega), hm2_data, hframe.data3])
      (by rw [hoth3 3 (by decide) (by decide) (by decide), hoth2 3 (by decide),
        hoth1 3 (by decide) (by decide), hframe.index3])
      (fun j _ => (hrest3 _ (by omega) (fun _ _ => by omega)).trans (by rw [hm2_data]))
      (fun r hodd _ hns => by
        have hne5 : r ≠ 5 := fun h => hns (by unfold IsLCPScratchIdx; omega)
        have hne7 : r ≠ 7 := fun h => hns (by unfold IsLCPScratchIdx; omega)
        have hne9 : r ≠ 9 := fun h => hns (by unfold IsLCPScratchIdx; omega)
        have hne39 : r ≠ 39 := fun h => hns (by unfold IsLCPScratchIdx; omega)
        rw [hoth3 r hne5 hne7 hne9, hoth2 r hne39, hoth1 r (by omega) hne5])
  have hpack : Call.pack (start [N] (lcpInput M q)).memory (Call.oddFrame t) = t := by
    apply Call.pack_oddFrame_eq
    · intro idx
      by_cases hlt : idx < N * N + N
      · have h := hcp3 idx hlt
        simp only [Nat.zero_add, Bool.false_eq_true, ↓reduceIte, hm2_data] at h
        rw [h, hframe.savedTape idx hlt]; rfl
      · rw [hrest3 (2 * idx) (by omega) (fun j hj => by omega), hm2_data, (heven idx).1]
        have hlen : (lcpInput M q).length = N * N + N := lcpInput_length M q
        have hnone : (lcpInput M q)[idx]? = none :=
          List.getElem?_eq_none (by rw [hlen]; omega)
        simp [start, State.memory, hnone]
    · intro i
      match i with
      | 0 =>
        rw [hoth3 0 (by decide) (by decide) (by decide), hoth2 0 (by decide), hi0_1]; rfl
      | i + 1 =>
        rw [hoth3 _ (by omega) (by omega) (by omega), hoth2 _ (by omega),
          hoth1 _ (by omega) (by omega), (heven (i + 1)).2]
        simp [start, State.memory]
  refine ⟨t, k1 + (1 + k3), ?_, e1.seq (e2.seq e3), hfr_t, hpack⟩
  obtain ⟨_, _, hq3, hq4⟩ := lcp_quad_bounds N
  have h1 : 1 ≤ (N + 1) ^ 2 := Nat.one_le_pow 2 (N + 1) (by omega)
  omega

def saveSignFromEven : Block :=
  .seq (.op (.addrConst 39 0))
    (Frame.copyStrided2 39 25 11 false)

theorem saveSignFromEven_correct {P : K → Prop} {N : Nat}
    {M : Matrix (Fin N) (Fin N) K} {q : Fin N → K}
    (s : Memory K) (hframe : LCPFrameState M q P s) :
    ∃ t k, k ≤ 10 * N + 6 ∧
      Block.Eval (Memory.AllData P) saveSignFromEven s k t ∧
      LCPFrameState M q P t ∧
      (∀ i < N, t.data (t.index 25 + 2 * i) = s.data (2 * i)) ∧
      (∀ i, t.data (2 * i) = s.data (2 * i) ∧ t.index (2 * i) = s.index (2 * i)) := by
  obtain ⟨m1, e1, hd1, hi39_1, hoth1⟩ := step_addrConst_lcp 39 0 s hframe.allData
  have hm1_25 : m1.index 25 = s.index 25 := hoth1 25 (by decide)
  have hm1_11 : m1.index 11 = N := (hoth1 11 (by decide)).trans hframe.idxN
  obtain ⟨t, k2, hk2, e2, hcp2, hrest2, hoth2⟩ :=
    Frame.copyStrided2_correct (srcReg := 39) (dstReg := 25) (countReg := 11) (negate := false)
      (by decide) (by decide) (by decide) m1
      (by rw [hi39_1, hm1_25, hframe.idxX]; omega)
      (fun a _ => by rw [hi39_1]; omega)
      (fun a _ => by rw [hm1_25, hframe.idxX]; omega)
      (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h) e1.safe_end
  rw [hm1_11] at hk2 hcp2 hrest2
  rw [hi39_1, hm1_25] at hcp2
  rw [hm1_25] at hrest2
  have hfr_t : LCPFrameState M q P t :=
    hframe.preserve e2.safe_end
      (by rw [hrest2 3 (by decide) (fun _ _ => by rw [hframe.idxX]; omega), hd1, hframe.data3])
      (by rw [hoth2 3 (by decide) (by decide) (by decide), hoth1 3 (by decide), hframe.index3])
      (fun j hj => (hrest2 _ (by omega)
        (fun a _ => by rw [hframe.idxX]; omega)).trans (by rw [hd1]))
      (fun r _ _ hns => by
        have hne5 : r ≠ 5 := fun h => hns (by unfold IsLCPScratchIdx; omega)
        have hne7 : r ≠ 7 := fun h => hns (by unfold IsLCPScratchIdx; omega)
        have hne9 : r ≠ 9 := fun h => hns (by unfold IsLCPScratchIdx; omega)
        have hne39 : r ≠ 39 := fun h => hns (by unfold IsLCPScratchIdx; omega)
        rw [hoth2 r hne5 hne7 hne9, hoth1 r hne39])
  refine ⟨t, 1 + k2, by omega, e1.seq e2, hfr_t,
    fun i hi => by
      rw [hfr_t.idxX, ← hframe.idxX, hcp2 i hi]
      simp [hd1],
    fun i => ⟨(hrest2 (2 * i) (by omega)
        (fun j _ => by rw [hframe.idxX]; omega)).trans (by rw [hd1]),
      by rw [hoth2 _ (by omega) (by omega) (by omega), hoth1 _ (by omega)]⟩⟩

/-! ### Stage 3 Assembly (`lcpSignRestrictedMatrix M σ`, `lcpSignRestrictedRHS q σ`) -/

def assembleSignRestrictedHeaderAndTop : Block :=
  .seq (Frame.addrDouble 0 19 5)
  (.seq (Frame.addrDouble 2 11 5)
  (.seq writeNegIdentityBlock
  (.seq (Frame.addrDouble 39 13 5)
  (.seq (Frame.copyStrided2 21 39 13 true)
  (.seq (Frame.addrDouble 39 13 5)
  (.seq (Frame.addrAdd 39 13 5)
  (.seq (Frame.addrAdd 39 11 5)
  (.seq (Frame.addrDouble 41 39 5)
    (Frame.copyStrided2 23 41 11 false)))))))))

theorem assembleSignRestrictedHeaderAndTop_correct {P : K → Prop} {N : Nat}
    {M : Matrix (Fin N) (Fin N) K} {q : Fin N → K}
    (hPm1 : P (-1)) (hPneg : ∀ x, P x → P (-x))
    (s : Memory K) (hframe : LCPFrameState M q P s)
    (heven : ∀ i, s.data (2 * i) = 0 ∧ s.index (2 * i) = 0) :
    ∃ t k, k ≤ 130 * (N + 1) ^ 3 ∧
      Block.Eval (Memory.AllData P) assembleSignRestrictedHeaderAndTop s k t ∧
      LCPFrameState M q P t ∧
      t.index 0 = 2 * ((N + N) + N) ∧
      t.index 2 = 2 * N ∧
      (∀ i, t.index (2 * (i + 2)) = 0) ∧
      (∀ i < N, t.data (t.index 25 + 2 * i) = s.data (s.index 25 + 2 * i)) ∧
      (∀ r < N, ∀ c < N, t.data (2 * (r * N + c)) = if r = c then -1 else 0) ∧
      (∀ (i : Nat) (hi : i < N) (c : Nat) (hc : c < N),
        t.data (2 * (N * N + (i * N + c))) = - M ⟨i, hi⟩ ⟨c, hc⟩) ∧
      (∀ idx, 2 * (N * N) ≤ idx → idx < 3 * (N * N) + N → t.data (2 * idx) = 0) ∧
      (∀ (i : Nat) (hi : i < N), t.data (2 * (3 * (N * N) + N + i)) = q ⟨i, hi⟩) ∧
      (∀ idx, 3 * (N * N) + (N + N) ≤ idx → t.data (2 * idx) = 0) := by
  obtain ⟨m1, k1, hk1, e1, hd1, hi0_1, hoth1⟩ :=
    Frame.addrDouble_correct (dst := 0) (src := 19) (tmp := 5)
      (by decide) (by decide) (by decide) s hframe.allData
  rw [hframe.idx3N] at hk1 hi0_1
  have hm1_11 : m1.index 11 = N := (hoth1 11 (by decide) (by decide)).trans hframe.idxN
  obtain ⟨m2, k2, hk2, e2, hd2, hi2_2, hoth2⟩ :=
    Frame.addrDouble_correct (dst := 2) (src := 11) (tmp := 5)
      (by decide) (by decide) (by decide) m1 e1.safe_end
  rw [hm1_11] at hk2 hi2_2
  have hm2_data : m2.data = s.data := hd2.trans hd1
  have hfr2 : LCPFrameState M q P m2 :=
    hframe.preserve e2.safe_end (by rw [hm2_data, hframe.data3])
      (by rw [hoth2 3 (by decide) (by decide), hoth1 3 (by decide) (by decide), hframe.index3])
      (fun _ _ => by rw [hm2_data])
      (fun r hodd _ hns => by
        have hne5 : r ≠ 5 := fun h => hns (by unfold IsLCPScratchIdx; omega)
        rw [hoth2 r (by omega) hne5, hoth1 r (by omega) hne5])
  obtain ⟨m3, k3, hk3, e3, hfr3, htop3, hhigh3, hodd3, hevI3⟩ :=
    writeNegIdentityBlock_correct hPm1 m2 hfr2 (fun i => by rw [hm2_data, (heven i).1])
  obtain ⟨m4, k4, hk4, e4, hd4, hi39_4, hoth4⟩ :=
    Frame.addrDouble_correct (dst := 39) (src := 13) (tmp := 5)
      (by decide) (by decide) (by decide) m3 e3.safe_end
  rw [hfr3.idxNN] at hk4 hi39_4
  have hfr4 : LCPFrameState M q P m4 :=
    hfr3.preserve e4.safe_end (by rw [hd4, hfr3.data3])
      (by rw [hoth4 3 (by decide) (by decide), hfr3.index3])
      (fun _ _ => by rw [hd4])
      (fun r _ _ hns => hoth4 r
        (fun h => hns (by unfold IsLCPScratchIdx; omega))
        (fun h => hns (by unfold IsLCPScratchIdx; omega)))
  obtain ⟨m5, k5, hk5, e5, hcp5, hrest5, hoth5⟩ :=
    Frame.copyStrided2_correct (srcReg := 21) (dstReg := 39) (countReg := 13) (negate := true)
      (by decide) (by decide) (by decide) m4
      (by rw [hfr4.idxBase, hi39_4]; omega)
      (fun a _ => by rw [hfr4.idxBase]; omega)
      (fun a _ => by rw [hi39_4]; omega)
      (fun _ => hfr4.data3) (fun _ x hx => hPneg x hx) e4.safe_end
  rw [hfr4.idxNN] at hk5 hcp5 hrest5
  rw [hfr4.idxBase, hi39_4] at hcp5
  rw [hi39_4] at hrest5
  have hfr5 : LCPFrameState M q P m5 :=
    hfr4.preserve e5.safe_end
      (by rw [hrest5 3 (by decide) (fun _ _ => by omega), hfr4.data3])
      (by rw [hoth5 3 (by decide) (by decide) (by decide), hfr4.index3])
      (fun j _ => hrest5 _ (by omega) (fun _ _ => by omega))
      (fun r _ _ hns => hoth5 r
        (fun h => hns (by unfold IsLCPScratchIdx; omega))
        (fun h => hns (by unfold IsLCPScratchIdx; omega))
        (fun h => hns (by unfold IsLCPScratchIdx; omega)))
  obtain ⟨m6, k6, hk6, e6, hd6, hi39_6, hoth6⟩ :=
    Frame.addrDouble_correct (dst := 39) (src := 13) (tmp := 5)
      (by decide) (by decide) (by decide) m5 e5.safe_end
  rw [hfr5.idxNN] at hk6 hi39_6
  have hm6_13 : m6.index 13 = N * N := (hoth6 13 (by decide) (by decide)).trans hfr5.idxNN
  obtain ⟨m6b, k6b, hk6b, e6b, hd6b, hi39_6b, hoth6b⟩ :=
    Frame.addrAdd_correct (dst := 39) (addend := 13) (tmp := 5)
      (by decide) (by decide) (by decide) m6 e6.safe_end
  rw [hm6_13] at hk6b
  rw [hi39_6, hm6_13, show 2 * (N * N) + N * N = 3 * (N * N) by ring] at hi39_6b
  have hm6b_11 : m6b.index 11 = N :=
    (hoth6b 11 (by decide) (by decide)).trans ((hoth6 11 (by decide) (by decide)).trans hfr5.idxN)
  obtain ⟨m7, k7, hk7, e7, hd7, hi39_7, hoth7⟩ :=
    Frame.addrAdd_correct (dst := 39) (addend := 11) (tmp := 5)
      (by decide) (by decide) (by decide) m6b e6b.safe_end
  rw [hm6b_11] at hk7; rw [hi39_6b, hm6b_11] at hi39_7
  obtain ⟨m8, k8, hk8, e8, hd8, hi41_8, hoth8⟩ :=
    Frame.addrDouble_correct (dst := 41) (src := 39) (tmp := 5)
      (by decide) (by decide) (by decide) m7 e7.safe_end
  rw [hi39_7] at hk8 hi41_8
  have hm8_data : m8.data = m5.data := hd8.trans (hd7.trans (hd6b.trans hd6))
  have hfr8 : LCPFrameState M q P m8 :=
    hfr5.preserve e8.safe_end (by rw [hm8_data, hfr5.data3])
      (by rw [hoth8 3 (by decide) (by decide), hoth7 3 (by decide) (by decide),
        hoth6b 3 (by decide) (by decide), hoth6 3 (by decide) (by decide), hfr5.index3])
      (fun _ _ => by rw [hm8_data])
      (fun r _ _ hns => by
        have hne5 : r ≠ 5 := fun h => hns (by unfold IsLCPScratchIdx; omega)
        have hne39 : r ≠ 39 := fun h => hns (by unfold IsLCPScratchIdx; omega)
        have hne41 : r ≠ 41 := fun h => hns (by unfold IsLCPScratchIdx; omega)
        rw [hoth8 r hne41 hne5, hoth7 r hne39 hne5, hoth6b r hne39 hne5, hoth6 r hne39 hne5])
  obtain ⟨t, k9, hk9, e9, hcp9, hrest9, hoth9⟩ :=
    Frame.copyStrided2_correct (srcReg := 23) (dstReg := 41) (countReg := 11) (negate := false)
      (by decide) (by decide) (by decide) m8
      (by rw [hfr8.idxQ, hi41_8]; omega)
      (fun a _ => by rw [hfr8.idxQ]; omega)
      (fun a _ => by rw [hi41_8]; omega)
      (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h) e8.safe_end
  rw [hfr8.idxN] at hk9 hcp9 hrest9
  rw [hi41_8] at hcp9 hrest9
  have hfr_t : LCPFrameState M q P t :=
    hfr8.preserve e9.safe_end
      (by rw [hrest9 3 (by decide) (fun _ _ => by omega), hfr8.data3])
      (by rw [hoth9 3 (by decide) (by decide) (by decide), hfr8.index3])
      (fun j _ => hrest9 _ (by omega) (fun _ _ => by omega))
      (fun r _ _ hns => hoth9 r
        (fun h => hns (by unfold IsLCPScratchIdx; omega))
        (fun h => hns (by unfold IsLCPScratchIdx; omega))
        (fun h => hns (by unfold IsLCPScratchIdx; omega)))
  have ht_ev_idx (i : Nat) : t.index (2 * i) = m2.index (2 * i) := by
    rw [hoth9 _ (by omega) (by omega) (by omega),
      hoth8 _ (by omega) (by omega), hoth7 _ (by omega) (by omega),
      hoth6b _ (by omega) (by omega), hoth6 _ (by omega) (by omega),
      hoth5 _ (by omega) (by omega) (by omega),
      hoth4 _ (by omega) (by omega), hevI3 i]
  refine ⟨t, _, ?_,
    e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e6b.seq (e7.seq (e8.seq e9)))))))),
    hfr_t,
    (ht_ev_idx 0).trans ((hoth2 0 (by decide) (by decide)).trans hi0_1),
    (ht_ev_idx 1).trans hi2_2,
    fun i => (ht_ev_idx (i + 2)).trans
      ((hoth2 _ (by omega) (by omega)).trans
        ((hoth1 _ (by omega) (by omega)).trans (heven (i + 2)).2)),
    fun i hi => by
      rw [hfr_t.idxX, ← hframe.idxX]
      have hx_odd : ∃ a, s.index 25 + 2 * i = 2 * a + 1 ∧ 2 * a + 1 ≠ 15 ∧ 2 * a + 1 ≠ 1 := by
        refine ⟨(s.index 25 + 2 * i) / 2, ?_, ?_, ?_⟩ <;> (rw [hframe.idxX]; omega)
      obtain ⟨a, ha_eq, ha15, ha1⟩ := hx_odd
      rw [ha_eq, hrest9 _ ha1 (fun j _ => by omega), hm8_data,
        hrest5 _ ha1 (fun j _ => by omega), hd4, hodd3 a ha15, hm2_data],
    fun r hr c hc => by
      have hlt : r * N + c < N * N := row_col_lt_mul_lcp hr hc
      rw [hrest9 _ (by omega) (fun j _ => by omega), hm8_data,
        hrest5 _ (by omega) (fun j _ => by omega), hd4, htop3 r hr c hc],
    fun i hi c hc => by
      let k := i * N + c
      have hk_lt : k < N * N := row_col_lt_mul_lcp hi hc
      rw [hrest9 _ (by omega) (fun j _ => by omega), hm8_data,
        show 2 * (N * N + k) = 2 * (N * N) + 2 * k by omega, hcp5 k hk_lt]
      simp only [↓reduceIte]
      exact congrArg Neg.neg (hfr4.saved_M hi hc),
    fun idx hlo hhi => by
      rw [hrest9 _ (by omega) (fun j _ => by omega), hm8_data,
        hrest5 _ (by omega) (fun j hj => by omega), hd4, hhigh3 idx (by omega)],
    fun i hi => by
      rw [show 2 * (3 * (N * N) + N + i) = 2 * (3 * (N * N) + N) + 2 * i by omega, hcp9 i hi]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact hfr8.saved_q hi,
    fun idx hlo => by
      rw [hrest9 _ (by omega) (fun j hj => by omega), hm8_data,
        hrest5 _ (by omega) (fun j hj => by omega), hd4, hhigh3 idx (by omega)]⟩
  obtain ⟨_, hq2, _, hq4⟩ := lcp_quad_bounds N
  have hq5 : (N + 1) ^ 2 ≤ (N + 1) ^ 3 :=
    Nat.pow_le_pow_right (by omega : 1 ≤ N + 1) (by decide : 2 ≤ 3)
  have h1 : 1 ≤ (N + 1) ^ 3 := Nat.one_le_pow 3 (N + 1) (by omega)
  omega

def signRestrictedNegBranch : Block :=
  .seq (.op (.addrCopy 39 43))
  (.seq (Frame.addrDouble 35 33 5)
  (.seq (Frame.addrAdd 39 35 5)
    (.op (.store 39 15))))

def signRestrictedPosBranch : Block :=
  .seq (Frame.copyStrided2 41 43 11 false)
  (.seq (.op (.addrCopy 39 23))
  (.seq (Frame.addrDouble 35 33 5)
  (.seq (Frame.addrAdd 39 35 5)
  (.seq (.op (.load 17 39))
  (.seq (.op (.sub 17 3 17))
    (.op (.store 45 17)))))))

def signRestrictedAdvance : Block :=
  .seq (addConstBlock 2 29)
  (.seq (Frame.addrDouble 39 11 5)
  (.seq (Frame.addrAdd 41 39 5)
  (.seq (Frame.addrAdd 43 39 5)
    (addConstBlock 2 45))))

def signRestrictedRowBody : Block :=
  .seq (.op (.load 19 29))
  (.seq (.branch (.scalarLT 19 11) signRestrictedNegBranch signRestrictedPosBranch)
    signRestrictedAdvance)

def assembleSignRestrictedBottom : Block :=
  .seq (.op (.const 11 0))
  (.seq (.op (.const 15 1))
  (.seq (.op (.addrCopy 29 25))
  (.seq (.op (.addrCopy 41 21))
  (.seq (Frame.addrDouble 39 13 5)
  (.seq (Frame.addrDouble 43 39 5)
  (.seq (Frame.addrAdd 39 13 5)
  (.seq (Frame.addrAdd 39 17 5)
  (.seq (Frame.addrDouble 45 39 5)
    (Block.forRange 33 11 signRestrictedRowBody)))))))))

private theorem sign_bottom_total_bound (N : Nat) :
    80 * (N + 1) ^ 2 + (N * ((50 * N + 35) + 3) + 2) ≤ 170 * (N + 1) ^ 2 := by
  nlinarith

theorem assembleSignRestrictedBottom_correct {P : K → Prop} {N : Nat}
    {M : Matrix (Fin N) (Fin N) K} {q x : Fin N → K}
    (hP0 : P 0) (hP1 : P 1) (hPneg : ∀ v, P v → P (-v))
    (s : Memory K) (hframe : LCPFrameState M q P s)
    (hx : ∀ (i : Nat) (hi : i < N), s.data (s.index 25 + 2 * i) = x ⟨i, hi⟩)
    (hmid0 : ∀ idx, 2 * (N * N) ≤ idx → idx < 3 * (N * N) + N → s.data (2 * idx) = 0)
    (hbot0 : ∀ idx, 3 * (N * N) + (N + N) ≤ idx → s.data (2 * idx) = 0) :
    let σ : Fin N → Bool := fun i => decide (0 ≤ x i)
    ∃ t k, k ≤ 170 * (N + 1) ^ 2 ∧
      Block.Eval (Memory.AllData P) assembleSignRestrictedBottom s k t ∧
      LCPFrameState M q P t ∧
      (∀ i, t.index (2 * i) = s.index (2 * i)) ∧
      (∀ idx < 2 * (N * N), t.data (2 * idx) = s.data (2 * idx)) ∧
      (∀ (i : Nat) (hi : i < N) (c : Nat) (hc : c < N),
        t.data (2 * (2 * (N * N) + (i * N + c))) =
          if σ ⟨i, hi⟩ then M ⟨i, hi⟩ ⟨c, hc⟩ else (if i = c then 1 else 0)) ∧
      (∀ idx, 3 * (N * N) ≤ idx → idx < 3 * (N * N) + (N + N) →
        t.data (2 * idx) = s.data (2 * idx)) ∧
      (∀ (i : Nat) (hi : i < N),
        t.data (2 * (3 * (N * N) + (N + N) + i)) = if σ ⟨i, hi⟩ then - q ⟨i, hi⟩ else 0) ∧
      (∀ idx, 3 * (N * N) + ((N + N) + N) ≤ idx → t.data (2 * idx) = 0) := by
  intro σ
  obtain ⟨m1, e1, hd1, hi1⟩ := step_const_lcp 11 0 s hframe.allData (by simpa using hP0)
  obtain ⟨m2, e2, hd2, hi2⟩ := step_const_lcp 15 1 m1 e1.safe_end (by simpa using hP1)
  obtain ⟨m3, e3, hd3, hi29_3, hoth3⟩ := step_addrCopy_lcp 29 25 m2 e2.safe_end
  rw [hi2, hi1, hframe.idxX] at hi29_3
  obtain ⟨m4, e4, hd4, hi41_4, hoth4⟩ := step_addrCopy_lcp 41 21 m3 e3.safe_end
  rw [hoth3 21 (by decide), hi2, hi1, hframe.idxBase] at hi41_4
  have hm4_13 : m4.index 13 = N * N := by
    rw [hoth4 13 (by decide), hoth3 13 (by decide), hi2, hi1, hframe.idxNN]
  obtain ⟨m5, k5, hk5, e5, hd5, hi39_5, hoth5⟩ :=
    Frame.addrDouble_correct (dst := 39) (src := 13) (tmp := 5)
      (by decide) (by decide) (by decide) m4 e4.safe_end
  rw [hm4_13] at hk5 hi39_5
  obtain ⟨m6, k6, hk6, e6, hd6, hi43_6, hoth6⟩ :=
    Frame.addrDouble_correct (dst := 43) (src := 39) (tmp := 5)
      (by decide) (by decide) (by decide) m5 e5.safe_end
  rw [hi39_5] at hk6
  rw [hi39_5, show 2 * (2 * (N * N)) = 2 * (2 * (N * N) + 0 * N) by ring] at hi43_6
  have hm6_39 : m6.index 39 = 2 * (N * N) := (hoth6 39 (by decide) (by decide)).trans hi39_5
  have hm6_13 : m6.index 13 = N * N :=
    (hoth6 13 (by decide) (by decide)).trans ((hoth5 13 (by decide) (by decide)).trans hm4_13)
  obtain ⟨m7, k7, hk7, e7, hd7, hi39_7, hoth7⟩ :=
    Frame.addrAdd_correct (dst := 39) (addend := 13) (tmp := 5)
      (by decide) (by decide) (by decide) m6 e6.safe_end
  rw [hm6_13] at hk7
  rw [hm6_39, hm6_13, show 2 * (N * N) + N * N = 3 * (N * N) by ring] at hi39_7
  have hm7_17 : m7.index 17 = N + N := by
    rw [hoth7 17 (by decide) (by decide), hoth6 17 (by decide) (by decide),
      hoth5 17 (by decide) (by decide), hoth4 17 (by decide), hoth3 17 (by decide),
      hi2, hi1, hframe.idx2N]
  obtain ⟨m8, k8, hk8, e8, hd8, hi39_8, hoth8⟩ :=
    Frame.addrAdd_correct (dst := 39) (addend := 17) (tmp := 5)
      (by decide) (by decide) (by decide) m7 e7.safe_end
  rw [hm7_17] at hk8
  rw [hi39_7, hm7_17] at hi39_8
  obtain ⟨m9, k9, hk9, e9, hd9, hi45_9, hoth9⟩ :=
    Frame.addrDouble_correct (dst := 45) (src := 39) (tmp := 5)
      (by decide) (by decide) (by decide) m8 e8.safe_end
  rw [hi39_8] at hk9 hi45_9
  have hm9_data (a : Nat) (h11 : a ≠ 11) (h15 : a ≠ 15) : m9.data a = s.data a := by
    rw [hd9, hd8, hd7, hd6, hd5, hd4, hd3, hd2, Function.update_of_ne h15,
      hd1, Function.update_of_ne h11]
  have hm9_d11 : m9.data 11 = 0 := by
    rw [hd9, hd8, hd7, hd6, hd5, hd4, hd3, hd2, Function.update_of_ne (by decide),
      hd1, Function.update_self]
    simp
  have hm9_d15 : m9.data 15 = 1 := by
    rw [hd9, hd8, hd7, hd6, hd5, hd4, hd3, hd2, Function.update_self]
    simp
  have hm9_idx_pres (r : Nat) (h5 : r ≠ 5) (h29 : r ≠ 29) (h39 : r ≠ 39)
      (h41 : r ≠ 41) (h43 : r ≠ 43) (h45 : r ≠ 45) : m9.index r = s.index r := by
    rw [hoth9 r h45 h5, hoth8 r h39 h5, hoth7 r h39 h5, hoth6 r h43 h5,
      hoth5 r h39 h5, hoth4 r h41, hoth3 r h29, hi2, hi1]
  have hfr9 : LCPFrameState M q P m9 :=
    hframe.preserve e9.safe_end
      (by rw [hm9_data 3 (by decide) (by decide), hframe.data3])
      (by rw [hm9_idx_pres 3 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), hframe.index3])
      (fun j _ => hm9_data _ (by omega) (by omega))
      (fun r _ _ hns => hm9_idx_pres r
        (fun h => hns (by unfold IsLCPScratchIdx; omega))
        (fun h => hns (by unfold IsLCPScratchIdx; omega))
        (fun h => hns (by unfold IsLCPScratchIdx; omega))
        (fun h => hns (by unfold IsLCPScratchIdx; omega))
        (fun h => hns (by unfold IsLCPScratchIdx; omega))
        (fun h => hns (by unfold IsLCPScratchIdx; omega)))
  let baseOdd := 2 * (N * N + N) + 51
  let xOdd := (2 * (N * N + N) + 51) + 2 * (N * N + N) + 16
  let I (j : Nat) (m : Memory K) : Prop :=
    LCPFrameState M q P m ∧
    m.data 11 = 0 ∧
    m.data 15 = 1 ∧
    m.index 33 = j ∧
    m.index 29 = xOdd + 2 * j ∧
    m.index 41 = baseOdd + 2 * (j * N) ∧
    m.index 43 = 2 * (2 * (N * N) + j * N) ∧
    m.index 45 = 2 * (3 * (N * N) + (N + N) + j) ∧
    (∀ i, m.index (2 * i) = s.index (2 * i)) ∧
    (∀ (i : Nat) (hi : i < N), m.data (xOdd + 2 * i) = x ⟨i, hi⟩) ∧
    (∀ idx < 2 * (N * N), m.data (2 * idx) = s.data (2 * idx)) ∧
    (∀ (i : Nat) (hi : i < N) (c : Nat) (hc : c < N),
      m.data (2 * (2 * (N * N) + (i * N + c))) =
        if i < j then
          (if σ ⟨i, hi⟩ then M ⟨i, hi⟩ ⟨c, hc⟩ else (if i = c then 1 else 0))
        else 0) ∧
    (∀ idx, 3 * (N * N) ≤ idx → idx < 3 * (N * N) + (N + N) →
      m.data (2 * idx) = s.data (2 * idx)) ∧
    (∀ (i : Nat) (hi : i < N),
      m.data (2 * (3 * (N * N) + (N + N) + i)) =
        if i < j then (if σ ⟨i, hi⟩ then - q ⟨i, hi⟩ else 0) else 0) ∧
    (∀ idx, 3 * (N * N) + ((N + N) + j) ≤ idx → m.data (2 * idx) = 0)
  have hI0 : I 0 (m9.putIndex 33 0) := by
    refine ⟨hfr9.preserve e9.safe_end hfr9.data3
        (by rw [Memory.putIndex_ne _ (by decide : 3 ≠ 33), hfr9.index3])
        (fun _ _ => rfl)
        (fun r _ _ hns =>
          Memory.putIndex_ne m9 (by intro h; exact hns (by unfold IsLCPScratchIdx; omega)) _),
      hm9_d11, hm9_d15, by simp,
      by rw [Memory.putIndex_ne _ (by decide), hoth9 29 (by decide) (by decide),
          hoth8 29 (by decide) (by decide), hoth7 29 (by decide) (by decide),
          hoth6 29 (by decide) (by decide), hoth5 29 (by decide) (by decide),
          hoth4 29 (by decide), hi29_3],
      by rw [Memory.putIndex_ne _ (by decide), hoth9 41 (by decide) (by decide),
          hoth8 41 (by decide) (by decide), hoth7 41 (by decide) (by decide),
          hoth6 41 (by decide) (by decide), hoth5 41 (by decide) (by decide), hi41_4]; simp [baseOdd],
      by rw [Memory.putIndex_ne _ (by decide), hoth9 43 (by decide) (by decide),
          hoth8 43 (by decide) (by decide), hoth7 43 (by decide) (by decide), hi43_6],
      by rw [Memory.putIndex_ne _ (by decide), hi45_9]; omega,
      fun i => by rw [Memory.putIndex_ne _ (by omega),
        hm9_idx_pres _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)],
      fun i hi => by
        rw [Memory.putIndex_data, hm9_data _ (by dsimp [xOdd]; omega) (by dsimp [xOdd]; omega)]
        dsimp [xOdd]
        rw [← hframe.idxX, hx i hi],
      fun idx _ => hm9_data _ (by omega) (by omega),
      fun i hi c hc => by
        have hlt : i * N + c < N * N := row_col_lt_mul_lcp hi hc
        simp only [Nat.not_lt_zero, ↓reduceIte, Memory.putIndex_data]
        rw [hm9_data _ (by omega) (by omega)]
        exact hmid0 (2 * (N * N) + (i * N + c)) (by omega) (by omega),
      fun idx _ _ => hm9_data _ (by omega) (by omega),
      fun i hi => by
        simp only [Nat.not_lt_zero, ↓reduceIte, Memory.putIndex_data]
        rw [hm9_data _ (by omega) (by omega)]
        exact hbot0 (3 * (N * N) + (N + N) + i) (by omega),
      fun idx hidx => by
        rw [Memory.putIndex_data, hm9_data _ (by omega) (by omega)]
        exact hbot0 idx (by omega)⟩
  obtain ⟨t, kl, hkl, el, hIN⟩ :=
    Block.Eval.forRange_invariant (safe := Memory.AllData P) 33 11 N (50 * N + 35) I m9 e9.safe_end
      hI0
      (fun j m hm => ⟨hm.1.allData, hm.2.2.2.1, hm.1.idxN⟩)
      (fun j hj m ⟨hfm, hd11, hd15, hi33, hi29, hi41, hi43, hi45, hevI, hxI, hlowI,
          hsignM, hmidRHS, hsignQ, hfarI⟩ => by
        obtain ⟨u0, eu0, hdu0, hiu0⟩ := step_load_lcp 19 29 m hfm.allData
        have hu0_19 : u0.data 19 = x ⟨j, hj⟩ := by
          rw [hdu0, Function.update_self, hi29, hxI j hj]
        have hu0_11 : u0.data 11 = 0 := by
          rw [hdu0, Function.update_of_ne (by decide), hd11]
        have hfr_u0 : LCPFrameState M q P u0 :=
          hfm.preserve eu0.safe_end
            (by rw [hdu0, Function.update_of_ne (by decide), hfm.data3])
            (by rw [hiu0, hfm.index3])
            (fun a _ => by rw [hdu0, Function.update_of_ne (by omega)])
            (fun r _ _ _ => by rw [hiu0])
        have hbranch :
            ∃ ub kb, kb ≤ 25 * N + 20 ∧
              Block.Eval (Memory.AllData P)
                (.branch (.scalarLT 19 11) signRestrictedNegBranch signRestrictedPosBranch)
                u0 kb ub ∧
              LCPFrameState M q P ub ∧
              ub.data 11 = 0 ∧ ub.data 15 = 1 ∧
              ub.index 33 = j ∧ ub.index 29 = xOdd + 2 * j ∧
              ub.index 41 = baseOdd + 2 * (j * N) ∧
              ub.index 43 = 2 * (2 * (N * N) + j * N) ∧
              ub.index 45 = 2 * (3 * (N * N) + (N + N) + j) ∧
              (∀ i, ub.index (2 * i) = s.index (2 * i)) ∧
              (∀ (i : Nat) (hi : i < N), ub.data (xOdd + 2 * i) = x ⟨i, hi⟩) ∧
              (∀ idx < 2 * (N * N), ub.data (2 * idx) = s.data (2 * idx)) ∧
              (∀ (i : Nat) (hi : i < N) (c : Nat) (hc : c < N),
                ub.data (2 * (2 * (N * N) + (i * N + c))) =
                  if i < j + 1 then
                    (if σ ⟨i, hi⟩ then M ⟨i, hi⟩ ⟨c, hc⟩ else (if i = c then 1 else 0))
                  else 0) ∧
              (∀ idx, 3 * (N * N) ≤ idx → idx < 3 * (N * N) + (N + N) →
                ub.data (2 * idx) = s.data (2 * idx)) ∧
              (∀ (i : Nat) (hi : i < N),
                ub.data (2 * (3 * (N * N) + (N + N) + i)) =
                  if i < j + 1 then (if σ ⟨i, hi⟩ then - q ⟨i, hi⟩ else 0) else 0) ∧
              (∀ idx, 3 * (N * N) + ((N + N) + (j + 1)) ≤ idx → ub.data (2 * idx) = 0) := by
          by_cases hlt_x : x ⟨j, hj⟩ < 0
          · have hσ_j : σ ⟨j, hj⟩ = false := decide_eq_false (not_le.mpr hlt_x)
            have htest : (Cond.scalarLT 19 11).test u0 = true := by
              simp [Cond.test, hu0_19, hu0_11, hlt_x]
            obtain ⟨n1, en1, hdn1, hi39_n1, hoth_n1⟩ :=
              step_addrCopy_lcp 39 43 u0 eu0.safe_end
            rw [hiu0, hi43] at hi39_n1
            have hn1_33 : n1.index 33 = j := (hoth_n1 33 (by decide)).trans (by rw [hiu0, hi33])
            obtain ⟨n2, kn2, hkn2, en2, hdn2, hi35_n2, hoth_n2⟩ :=
              Frame.addrDouble_correct (dst := 35) (src := 33) (tmp := 5)
                (by decide) (by decide) (by decide) n1 en1.safe_end
            rw [hn1_33] at hkn2 hi35_n2
            have hn2_39 : n2.index 39 = 2 * (2 * (N * N) + j * N) :=
              (hoth_n2 39 (by decide) (by decide)).trans hi39_n1
            obtain ⟨n3, kn3, hkn3, en3, hdn3, hi39_n3, hoth_n3⟩ :=
              Frame.addrAdd_correct (dst := 39) (addend := 35) (tmp := 5)
                (by decide) (by decide) (by decide) n2 en2.safe_end
            rw [hi35_n2] at hkn3
            rw [hn2_39, hi35_n2,
              show 2 * (2 * (N * N) + j * N) + 2 * j = 2 * (2 * (N * N) + (j * N + j)) by omega]
              at hi39_n3
            have hn3_data : n3.data = u0.data := hdn3.trans (hdn2.trans hdn1)
            obtain ⟨ub, en4, hdub, hiub⟩ := step_store_lcp 39 15 n3 en3.safe_end
            have hn3_d15 : n3.data 15 = 1 := by
              rw [hn3_data, hdu0, Function.update_of_ne (by decide), hd15]
            rw [hi39_n3, hn3_d15] at hdub
            have hub_idx (r : Nat) (h5 : r ≠ 5) (h35 : r ≠ 35) (h39 : r ≠ 39) :
                ub.index r = m.index r := by
              rw [hiub, hoth_n3 r h39 h5, hoth_n2 r h35 h5, hoth_n1 r h39, hiu0]
            have hfr_ub : LCPFrameState M q P ub :=
              hfr_u0.preserve en4.safe_end
                (by rw [hdub, Function.update_of_ne (by omega), hn3_data, hfr_u0.data3])
                (by rw [hub_idx 3 (by decide) (by decide) (by decide), hfm.index3])
                (fun a _ => by rw [hdub, Function.update_of_ne (by omega), hn3_data])
                (fun r _ _ hns => by
                  rw [hiub, hoth_n3 r (fun h => hns (by unfold IsLCPScratchIdx; omega))
                    (fun h => hns (by unfold IsLCPScratchIdx; omega)),
                    hoth_n2 r (fun h => hns (by unfold IsLCPScratchIdx; omega))
                    (fun h => hns (by unfold IsLCPScratchIdx; omega)),
                    hoth_n1 r (fun h => hns (by unfold IsLCPScratchIdx; omega))])
            have hj_lt_NN : j * N + j < N * N := row_col_lt_mul_lcp hj hj
            refine ⟨ub, 1 + (1 + (kn2 + (kn3 + 1))) + 1, by omega,
              Block.Eval.branchTrue htest (en1.seq (en2.seq (en3.seq en4))),
              hfr_ub,
              by rw [hdub, Function.update_of_ne (by omega), hn3_data, hu0_11],
              by rw [hdub, Function.update_of_ne (by omega), hn3_d15],
              (hub_idx 33 (by decide) (by decide) (by decide)).trans hi33,
              (hub_idx 29 (by decide) (by decide) (by decide)).trans hi29,
              (hub_idx 41 (by decide) (by decide) (by decide)).trans hi41,
              (hub_idx 43 (by decide) (by decide) (by decide)).trans hi43,
              (hub_idx 45 (by decide) (by decide) (by decide)).trans hi45,
              fun i => (hub_idx _ (by omega) (by omega) (by omega)).trans (hevI i),
              fun i hi => by
                rw [hdub, Function.update_of_ne (by dsimp [xOdd]; omega), hn3_data, hdu0,
                  Function.update_of_ne (by dsimp [xOdd]; omega), hxI i hi],
              fun idx hidx => by
                rw [hdub, Function.update_of_ne (by omega), hn3_data, hdu0,
                  Function.update_of_ne (by omega), hlowI idx hidx],
              fun i hi c hc => by
                rw [hdub]
                by_cases hhit : i = j ∧ c = j
                · obtain ⟨rfl, rfl⟩ := hhit
                  rw [Function.update_self]
                  simp [hσ_j]
                · have hne_rc : i * N + c ≠ j * N + j := fun heq =>
                    hhit (row_col_inj_lcp hc hj heq)
                  rw [Function.update_of_ne (by omega), hn3_data, hdu0,
                    Function.update_of_ne (by omega), hsignM i hi c hc]
                  by_cases hij : i = j
                  · subst hij
                    have hcne : i ≠ c := fun h => hhit ⟨rfl, h.symm⟩
                    simp [hσ_j, hcne]
                  · have hiff : (i < j + 1) ↔ (i < j) := by omega
                    simp [hiff],
              fun idx hlo hhi => by
                rw [hdub, Function.update_of_ne (by omega), hn3_data, hdu0,
                  Function.update_of_ne (by omega), hmidRHS idx hlo hhi],
              fun i hi => by
                rw [hdub, Function.update_of_ne (by omega), hn3_data, hdu0,
                  Function.update_of_ne (by omega), hsignQ i hi]
                by_cases hij : i = j
                · subst hij; simp [hσ_j]
                · have hiff : (i < j + 1) ↔ (i < j) := by omega
                  simp [hiff],
              fun idx hidx => by
                rw [hdub, Function.update_of_ne (by omega), hn3_data, hdu0,
                  Function.update_of_ne (by omega)]
                exact hfarI idx (by omega)⟩
          · have hx_nonneg : 0 ≤ x ⟨j, hj⟩ := not_lt.mp hlt_x
            have hσ_j : σ ⟨j, hj⟩ = true := decide_eq_true hx_nonneg
            have htest : (Cond.scalarLT 19 11).test u0 = false := by
              simp [Cond.test, hu0_19, hu0_11, hlt_x]
            have hu0_41 : u0.index 41 = baseOdd + 2 * (j * N) := by rw [hiu0, hi41]
            have hu0_43 : u0.index 43 = 2 * (2 * (N * N) + j * N) := by rw [hiu0, hi43]
            have hu0_11_idx : u0.index 11 = N := by rw [hiu0, hfm.idxN]
            have hjN_le : j * N + N ≤ N * N := by
              have : (j + 1) * N ≤ N * N := Nat.mul_le_mul_right N hj
              simpa [Nat.add_mul, Nat.one_mul] using this
            obtain ⟨p1, kp1, hkp1, ep1, hcp_p1, hrest_p1, hoth_p1⟩ :=
              Frame.copyStrided2_correct (srcReg := 41) (dstReg := 43) (countReg := 11)
                (negate := false) (by decide) (by decide) (by decide) u0
                (by rw [hu0_41, hu0_43]; dsimp [baseOdd]; omega)
                (fun a _ => by rw [hu0_41]; dsimp [baseOdd]; omega)
                (fun a _ => by rw [hu0_43]; omega)
                (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h) eu0.safe_end
            rw [hu0_11_idx] at hkp1 hcp_p1 hrest_p1
            rw [hu0_41, hu0_43] at hcp_p1
            rw [hu0_43] at hrest_p1
            obtain ⟨p2, ep2, hdp2, hi39_p2, hoth_p2⟩ :=
              step_addrCopy_lcp 39 23 p1 ep1.safe_end
            have hp1_23 : p1.index 23 = m.index 23 :=
              (hoth_p1 23 (by decide) (by decide) (by decide)).trans (by rw [hiu0])
            rw [hp1_23] at hi39_p2
            have hp2_33 : p2.index 33 = j :=
              (hoth_p2 33 (by decide)).trans
                ((hoth_p1 33 (by decide) (by decide) (by decide)).trans (by rw [hiu0, hi33]))
            obtain ⟨p3, kp3, hkp3, ep3, hdp3, hi35_p3, hoth_p3⟩ :=
              Frame.addrDouble_correct (dst := 35) (src := 33) (tmp := 5)
                (by decide) (by decide) (by decide) p2 ep2.safe_end
            rw [hp2_33] at hkp3 hi35_p3
            have hp3_39 : p3.index 39 = m.index 23 :=
              (hoth_p3 39 (by decide) (by decide)).trans hi39_p2
            obtain ⟨p4, kp4, hkp4, ep4, hdp4, hi39_p4, hoth_p4⟩ :=
              Frame.addrAdd_correct (dst := 39) (addend := 35) (tmp := 5)
                (by decide) (by decide) (by decide) p3 ep3.safe_end
            rw [hi35_p3] at hkp4
            rw [hp3_39, hi35_p3] at hi39_p4
            have hp4_data : p4.data = p1.data := hdp4.trans (hdp3.trans hdp2)
            obtain ⟨p5, ep5, hdp5, hip5⟩ := step_load_lcp 17 39 p4 ep4.safe_end
            have hp4_qj : p4.data (m.index 23 + 2 * j) = q ⟨j, hj⟩ := by
              rw [hp4_data, hrest_p1 _ (by rw [hfm.idxQ]; omega)
                (fun c _ => by rw [hfm.idxQ]; omega),
                hdu0, Function.update_of_ne (by rw [hfm.idxQ]; omega), hfm.saved_q hj]
            have hp5_17 : p5.data 17 = q ⟨j, hj⟩ := by
              rw [hdp5, Function.update_self, hi39_p4, hp4_qj]
            have hp5_3 : p5.data 3 = 0 := by
              rw [hdp5, Function.update_of_ne (by decide), hp4_data,
                hrest_p1 3 (by decide) (fun _ _ => by omega), hfr_u0.data3]
            have hP_negq : P (p5.data 3 - p5.data 17) := by
              rw [hp5_3, zero_sub]
              exact hPneg _ (ep5.safe_end 17)
            obtain ⟨p6, ep6, hdp6, hip6⟩ := step_sub_lcp 17 3 17 p5 ep5.safe_end hP_negq
            have hp6_17 : p6.data 17 = - q ⟨j, hj⟩ := by
              rw [hdp6, Function.update_self, hp5_3, hp5_17, zero_sub]
            obtain ⟨ub, ep7, hdub, hiub⟩ := step_store_lcp 45 17 p6 ep6.safe_end
            have hp6_45 : p6.index 45 = 2 * (3 * (N * N) + (N + N) + j) := by
              rw [hip6, hip5, hoth_p4 45 (by decide) (by decide),
                hoth_p3 45 (by decide) (by decide), hoth_p2 45 (by decide),
                hoth_p1 45 (by decide) (by decide) (by decide), hiu0, hi45]
            rw [hp6_45, hp6_17] at hdub
            have hub_idx (r : Nat) (h5 : r ≠ 5) (h7 : r ≠ 7) (h9 : r ≠ 9)
                (h35 : r ≠ 35) (h39 : r ≠ 39) : ub.index r = m.index r := by
              rw [hiub, hip6, hip5, hoth_p4 r h39 h5, hoth_p3 r h35 h5, hoth_p2 r h39,
                hoth_p1 r h5 h7 h9, hiu0]
            have hp6_non17 (a : Nat) (ha17 : a ≠ 17) : p6.data a = p1.data a := by
              rw [hdp6, Function.update_of_ne ha17, hdp5, Function.update_of_ne ha17, hp4_data]
            have hfr_ub : LCPFrameState M q P ub :=
              hfr_u0.preserve ep7.safe_end
                (by rw [hdub, Function.update_of_ne (by omega), hp6_non17 3 (by decide),
                  hrest_p1 3 (by decide) (fun _ _ => by omega), hfr_u0.data3])
                (by rw [hub_idx 3 (by decide) (by decide) (by decide) (by decide) (by decide),
                  hfm.index3])
                (fun a _ => by
                  rw [hdub, Function.update_of_ne (by omega), hp6_non17 _ (by omega),
                    hrest_p1 _ (by omega) (fun _ _ => by omega)])
                (fun r _ _ hns => by
                  rw [hiub, hip6, hip5,
                    hoth_p4 r (fun h => hns (by unfold IsLCPScratchIdx; omega))
                      (fun h => hns (by unfold IsLCPScratchIdx; omega)),
                    hoth_p3 r (fun h => hns (by unfold IsLCPScratchIdx; omega))
                      (fun h => hns (by unfold IsLCPScratchIdx; omega)),
                    hoth_p2 r (fun h => hns (by unfold IsLCPScratchIdx; omega)),
                    hoth_p1 r (fun h => hns (by unfold IsLCPScratchIdx; omega))
                      (fun h => hns (by unfold IsLCPScratchIdx; omega))
                      (fun h => hns (by unfold IsLCPScratchIdx; omega))])
            refine ⟨ub, 1 + (kp1 + (1 + (kp3 + (kp4 + (1 + (1 + 1)))))), by omega,
              Block.Eval.branchFalse htest
                (ep1.seq (ep2.seq (ep3.seq (ep4.seq (ep5.seq (ep6.seq ep7)))))),
              hfr_ub,
              by rw [hdub, Function.update_of_ne (by omega), hp6_non17 11 (by decide),
                  hrest_p1 11 (by decide) (fun _ _ => by omega), hu0_11],
              by rw [hdub, Function.update_of_ne (by omega), hp6_non17 15 (by decide),
                  hrest_p1 15 (by decide) (fun _ _ => by omega), hdu0,
                  Function.update_of_ne (by decide), hd15],
              (hub_idx 33 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hi33,
              (hub_idx 29 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hi29,
              (hub_idx 41 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hi41,
              (hub_idx 43 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hi43,
              (hub_idx 45 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hi45,
              fun i =>
                (hub_idx _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans (hevI i),
              fun i hi => by
                rw [hdub, Function.update_of_ne (by dsimp [xOdd]; omega),
                  hp6_non17 _ (by dsimp [xOdd]; omega),
                  hrest_p1 _ (by dsimp [xOdd]; omega) (fun _ _ => by dsimp [xOdd]; omega),
                  hdu0, Function.update_of_ne (by dsimp [xOdd]; omega), hxI i hi],
              fun idx hidx => by
                rw [hdub, Function.update_of_ne (by omega), hp6_non17 _ (by omega),
                  hrest_p1 _ (by omega) (fun _ _ => by omega), hdu0,
                  Function.update_of_ne (by omega), hlowI idx hidx],
              fun i hi c hc => by
                have hlt_ic : i * N + c < N * N := row_col_lt_mul_lcp hi hc
                rw [hdub, Function.update_of_ne (by omega), hp6_non17 _ (by omega)]
                by_cases hij : i = j
                · subst hij
                  rw [show 2 * (2 * (N * N) + (i * N + c)) =
                    2 * (2 * (N * N) + i * N) + 2 * c by omega, hcp_p1 c hc]
                  simp only [Bool.false_eq_true, ↓reduceIte, Nat.lt_succ_self, hσ_j]
                  rw [show baseOdd + 2 * (i * N) + 2 * c =
                    (2 * (N * N + N) + 51) + 2 * (i * N + c) by dsimp [baseOdd]; omega]
                  exact hfr_u0.saved_M hi hc
                · have hno_hit : ∀ c' < N,
                      2 * (2 * (N * N) + (i * N + c)) ≠
                        2 * (2 * (N * N) + j * N) + 2 * c' := by
                    intro c' hc' heq
                    have h1 : i * N + c = j * N + c' := by omega
                    exact hij (row_col_inj_lcp hc hc' h1).1
                  rw [hrest_p1 _ (by omega) hno_hit, hdu0, Function.update_of_ne (by omega),
                    hsignM i hi c hc]
                  have hiff : (i < j + 1) ↔ (i < j) := by omega
                  simp [hiff],
              fun idx hlo hhi => by
                rw [hdub, Function.update_of_ne (by omega), hp6_non17 _ (by omega),
                  hrest_p1 _ (by omega) (fun c' hc' => by omega),
                  hdu0, Function.update_of_ne (by omega), hmidRHS idx hlo hhi],
              fun i hi => by
                rw [hdub]
                by_cases hij : i = j
                · subst hij
                  rw [Function.update_self]
                  simp [hσ_j]
                · rw [Function.update_of_ne (by omega), hp6_non17 _ (by omega),
                    hrest_p1 _ (by omega) (fun c' hc' => by omega),
                    hdu0, Function.update_of_ne (by omega), hsignQ i hi]
                  have hiff : (i < j + 1) ↔ (i < j) := by omega
                  simp [hiff],
              fun idx hidx => by
                rw [hdub, Function.update_of_ne (by omega), hp6_non17 _ (by omega),
                  hrest_p1 _ (by omega) (fun c' hc' => by omega),
                  hdu0, Function.update_of_ne (by omega)]
                exact hfarI idx (by omega)⟩
        obtain ⟨ub, kb, hkb, eb, hf_ub, hub11, hub15, hub33, hub29, hub41, hub43, hub45,
            hub_evI, hub_x, hub_low, hub_signM, hub_midRHS, hub_signQ, hub_far⟩ := hbranch
        obtain ⟨a1, ea1, hda1, hi29_a1, hoth_a1⟩ := addConstBlock_eval_lcp 2 29 ub hf_ub.allData
        have ha1_11 : a1.index 11 = N := (hoth_a1 11 (by decide)).trans hf_ub.idxN
        obtain ⟨a2, ka2, hka2, ea2, hda2, hi39_a2, hoth_a2⟩ :=
          Frame.addrDouble_correct (dst := 39) (src := 11) (tmp := 5)
            (by decide) (by decide) (by decide) a1 ea1.safe_end
        rw [ha1_11] at hka2 hi39_a2
        have ha2_41 : a2.index 41 = baseOdd + 2 * (j * N) :=
          (hoth_a2 41 (by decide) (by decide)).trans ((hoth_a1 41 (by decide)).trans hub41)
        obtain ⟨a3, ka3, hka3, ea3, hda3, hi41_a3, hoth_a3⟩ :=
          Frame.addrAdd_correct (dst := 41) (addend := 39) (tmp := 5)
            (by decide) (by decide) (by decide) a2 ea2.safe_end
        rw [hi39_a2] at hka3
        rw [ha2_41, hi39_a2,
          show baseOdd + 2 * (j * N) + 2 * N = baseOdd + 2 * ((j + 1) * N) by ring] at hi41_a3
        have ha3_39 : a3.index 39 = 2 * N :=
          (hoth_a3 39 (by decide) (by decide)).trans hi39_a2
        have ha3_43 : a3.index 43 = 2 * (2 * (N * N) + j * N) :=
          (hoth_a3 43 (by decide) (by decide)).trans
            ((hoth_a2 43 (by decide) (by decide)).trans ((hoth_a1 43 (by decide)).trans hub43))
        obtain ⟨a4, ka4, hka4, ea4, hda4, hi43_a4, hoth_a4⟩ :=
          Frame.addrAdd_correct (dst := 43) (addend := 39) (tmp := 5)
            (by decide) (by decide) (by decide) a3 ea3.safe_end
        rw [ha3_39] at hka4
        rw [ha3_43, ha3_39,
          show 2 * (2 * (N * N) + j * N) + 2 * N = 2 * (2 * (N * N) + (j + 1) * N) by ring]
          at hi43_a4
        obtain ⟨u, ea5, hda5, hi45_u, hoth_a5⟩ := addConstBlock_eval_lcp 2 45 a4 ea4.safe_end
        have ha4_45 : a4.index 45 = 2 * (3 * (N * N) + (N + N) + j) := by
          rw [hoth_a4 45 (by decide) (by decide), hoth_a3 45 (by decide) (by decide),
            hoth_a2 45 (by decide) (by decide), hoth_a1 45 (by decide), hub45]
        rw [ha4_45,
          show 2 * (3 * (N * N) + (N + N) + j) + 2 = 2 * (3 * (N * N) + (N + N) + (j + 1)) by
            omega] at hi45_u
        have hu_data : u.data = ub.data := hda5.trans (hda4.trans (hda3.trans (hda2.trans hda1)))
        have hu_idx (r : Nat) (h5 : r ≠ 5) (h29 : r ≠ 29) (h39 : r ≠ 39)
            (h41 : r ≠ 41) (h43 : r ≠ 43) (h45 : r ≠ 45) : u.index r = ub.index r := by
          rw [hoth_a5 r h45, hoth_a4 r h43 h5, hoth_a3 r h41 h5, hoth_a2 r h39 h5, hoth_a1 r h29]
        have hu_33 : u.index 33 = j :=
          (hu_idx 33 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
            hub33
        have hfr_u : LCPFrameState M q P (u.putIndex 33 (u.index 33 + 1)) :=
          hf_ub.preserve ea5.safe_end
            (by rw [Memory.putIndex_data, hu_data, hf_ub.data3])
            (by rw [Memory.putIndex_ne _ (by decide),
              hu_idx 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hf_ub.index3])
            (fun _ _ => by rw [Memory.putIndex_data, hu_data])
            (fun r _ _ hns => by
              rw [Memory.putIndex_ne _ (fun h => hns (by unfold IsLCPScratchIdx; omega)),
                hu_idx r
                  (fun h => hns (by unfold IsLCPScratchIdx; omega))
                  (fun h => hns (by unfold IsLCPScratchIdx; omega))
                  (fun h => hns (by unfold IsLCPScratchIdx; omega))
                  (fun h => hns (by unfold IsLCPScratchIdx; omega))
                  (fun h => hns (by unfold IsLCPScratchIdx; omega))
                  (fun h => hns (by unfold IsLCPScratchIdx; omega))])
        refine ⟨u, 1 + (kb + (2 + (ka2 + (ka3 + (ka4 + 2))))), by omega,
          eu0.seq (eb.seq (ea1.seq (ea2.seq (ea3.seq (ea4.seq ea5))))),
          hfr_u,
          by rw [Memory.putIndex_data, hu_data, hub11],
          by rw [Memory.putIndex_data, hu_data, hub15],
          by rw [Memory.putIndex_same, hu_33],
          by rw [Memory.putIndex_ne _ (by decide), hoth_a5 29 (by decide),
            hoth_a4 29 (by decide) (by decide), hoth_a3 29 (by decide) (by decide),
            hoth_a2 29 (by decide) (by decide), hi29_a1, hub29]; omega,
          by rw [Memory.putIndex_ne _ (by decide), hoth_a5 41 (by decide),
            hoth_a4 41 (by decide) (by decide), hi41_a3],
          by rw [Memory.putIndex_ne _ (by decide), hoth_a5 43 (by decide), hi43_a4],
          by rw [Memory.putIndex_ne _ (by decide), hi45_u],
          fun i => by
            rw [Memory.putIndex_ne _ (by omega),
              hu_idx _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
              hub_evI i],
          fun i hi => by rw [Memory.putIndex_data, hu_data, hub_x i hi],
          fun idx hidx => by rw [Memory.putIndex_data, hu_data, hub_low idx hidx],
          fun i hi c hc => by rw [Memory.putIndex_data, hu_data, hub_signM i hi c hc],
          fun idx hlo hhi => by rw [Memory.putIndex_data, hu_data, hub_midRHS idx hlo hhi],
          fun i hi => by rw [Memory.putIndex_data, hu_data, hub_signQ i hi],
          fun idx hidx => by rw [Memory.putIndex_data, hu_data, hub_far idx hidx]⟩)
  obtain ⟨hfr_t, _, _, _, _, _, _, _, hevI_t, _, hlow_t, hsignM_t, hmidRHS_t, hsignQ_t, hfar_t⟩ :=
    hIN
  refine ⟨t, 1 + (1 + (1 + (1 + (k5 + (k6 + (k7 + (k8 + (k9 + kl)))))))), ?_,
    e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq (e9.seq el)))))))),
    hfr_t, hevI_t, hlow_t,
    fun i hi c hc => by simpa [hi] using hsignM_t i hi c hc,
    hmidRHS_t,
    fun i hi => by simpa [hi] using hsignQ_t i hi,
    hfar_t⟩
  obtain ⟨_, hq2, _, hq4⟩ := lcp_quad_bounds N
  have h1 : 1 ≤ (N + 1) ^ 2 := Nat.one_le_pow 2 (N + 1) (by omega)
  have hsetup : 1 + (1 + (1 + (1 + (k5 + (k6 + (k7 + (k8 + k9))))))) ≤ 80 * (N + 1) ^ 2 := by
    omega
  have htot := sign_bottom_total_bound N
  omega

def assembleSignRestrictedLP : Block :=
  .seq assembleSignRestrictedHeaderAndTop assembleSignRestrictedBottom

theorem assembleSignRestrictedLP_correct {P : K → Prop} {N : Nat}
    {M : Matrix (Fin N) (Fin N) K} {q x : Fin N → K}
    (hP0 : P 0) (hP1 : P 1) (hPm1 : P (-1)) (hPneg : ∀ v, P v → P (-v))
    (s : Memory K) (hframe : LCPFrameState M q P s)
    (hx : ∀ (i : Nat) (hi : i < N), s.data (s.index 25 + 2 * i) = x ⟨i, hi⟩)
    (heven : ∀ i, s.data (2 * i) = 0 ∧ s.index (2 * i) = 0) :
    let σ : Fin N → Bool := fun i => decide (0 ≤ x i)
    ∃ t k, k ≤ 300 * (N + 1) ^ 3 ∧
      Block.Eval (Memory.AllData P) assembleSignRestrictedLP s k t ∧
      LCPFrameState M q P t ∧
      Call.pack (start [(N + N) + N, N]
        (lpInput (lcpSignRestrictedMatrix M σ) (lcpSignRestrictedRHS q σ))).memory
        (Call.oddFrame t) = t := by
  intro σ
  obtain ⟨m1, k1, hk1, e1, hfr1, hi0_1, hi2_1, hevI_1, hx1, htop1, hmidM1, hmid0_1, hmidQ1,
      hbot0_1⟩ :=
    assembleSignRestrictedHeaderAndTop_correct hPm1 hPneg s hframe heven
  obtain ⟨t, k2, hk2, e2, hfr_t, hevI_t, hlow_t, hsignM_t, hmidRHS_t, hsignQ_t, hfar_t⟩ :=
    assembleSignRestrictedBottom_correct (x := x) hP0 hP1 hPneg m1 hfr1
      (fun i hi => (hx1 i hi).trans (hx i hi)) hmid0_1 hbot0_1
  have hpack :
      Call.pack (start [(N + N) + N, N]
        (lpInput (lcpSignRestrictedMatrix M σ) (lcpSignRestrictedRHS q σ))).memory
        (Call.oddFrame t) = t := by
    apply Call.pack_oddFrame_eq
    · intro idx
      have h3NN : ((N + N) + N) * N = 3 * (N * N) := by ring
      by_cases hmat : idx < ((N + N) + N) * N
      · have hposN : 0 < N := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hmat
        let r := idx / N
        let c := idx % N
        have hc : c < N := Nat.mod_lt idx hposN
        have hr : r < (N + N) + N := (Nat.div_lt_iff_lt_mul hposN).mpr hmat
        have hrc : r * N + c = idx := by
          dsimp [r, c]
          simpa [Nat.mul_comm] using Nat.div_add_mod idx N
        have hstart_mat :
            (start [(N + N) + N, N]
              (lpInput (lcpSignRestrictedMatrix M σ) (lcpSignRestrictedRHS q σ))).memory.data idx =
              lcpSignRestrictedMatrix M σ ⟨r, hr⟩ ⟨c, hc⟩ := by
          rw [← hrc]
          simpa [start, State.memory] using congrArg (fun o => o.getD 0)
            (lpInput_getElem?_A (lcpSignRestrictedMatrix M σ) (lcpSignRestrictedRHS q σ) hr hc)
        rw [hstart_mat]
        by_cases hr2 : r < N + N
        · rw [lcpSignRestrictedMatrix_apply_linear M σ hr hr2 ⟨c, hc⟩]
          by_cases hr1 : r < N
          · have hltNN : idx < N * N := hrc ▸ row_col_lt_mul_lcp hr1 hc
            rw [hlow_t idx (by omega), ← hrc, htop1 r hr1 c hc,
              lcpLinearMatrix_apply_top M hr2 hr1 ⟨c, hc⟩]
          · have hgeN : N ≤ r := Nat.le_of_not_lt hr1
            let i := r - N
            have hi : i < N := by dsimp [i]; omega
            have hlt_iN : i * N + c < N * N := row_col_lt_mul_lcp hi hc
            have hidx_eq : idx = N * N + (i * N + c) := by
              have : r = N + i := by dsimp [i]; omega
              rw [← hrc, this]; ring
            rw [hlow_t idx (by omega), hidx_eq, hmidM1 i hi c hc,
              lcpLinearMatrix_apply_bot M hr2 hgeN ⟨c, hc⟩]
        · have hge2N : N + N ≤ r := Nat.le_of_not_lt hr2
          let i := r - (N + N)
          have hi : i < N := by dsimp [i]; omega
          have hidx_eq : idx = 2 * (N * N) + (i * N + c) := by
            have : r = (N + N) + i := by dsimp [i]; omega
            rw [← hrc, this]; ring
          rw [hidx_eq, hsignM_t i hi c hc, lcpSignRestrictedMatrix_apply_sign M σ hr hge2N ⟨c, hc⟩]
      · by_cases hrhs : idx < ((N + N) + N) * N + ((N + N) + N)
        · let r := idx - ((N + N) + N) * N
          have hr : r < (N + N) + N := by dsimp [r]; omega
          have hidx_r : idx = ((N + N) + N) * N + r := by dsimp [r]; omega
          have hstart_rhs :
              (start [(N + N) + N, N]
                (lpInput (lcpSignRestrictedMatrix M σ) (lcpSignRestrictedRHS q σ))).memory.data idx =
                lcpSignRestrictedRHS q σ ⟨r, hr⟩ := by
            rw [hidx_r]
            simpa [start, State.memory] using congrArg (fun o => o.getD 0)
              (lpInput_getElem?_b (lcpSignRestrictedMatrix M σ) (lcpSignRestrictedRHS q σ) hr)
          rw [hstart_rhs]
          by_cases hr2 : r < N + N
          · rw [lcpSignRestrictedRHS_apply_linear q σ hr hr2,
              hmidRHS_t idx (by omega) (by omega)]
            by_cases hr1 : r < N
            · rw [hmid0_1 idx (by omega) (by omega), lcpLinearRHS_apply_top q hr2 hr1]
            · have hgeN : N ≤ r := Nat.le_of_not_lt hr1
              let i := r - N
              have hi : i < N := by dsimp [i]; omega
              have hidx_eq : idx = 3 * (N * N) + N + i := by
                have : r = N + i := by dsimp [i]; omega
                rw [hidx_r, h3NN, this]; omega
              rw [hidx_eq, hmidQ1 i hi, lcpLinearRHS_apply_bot q hr2 hgeN]
          · have hge2N : N + N ≤ r := Nat.le_of_not_lt hr2
            let i := r - (N + N)
            have hi : i < N := by dsimp [i]; omega
            have hidx_eq : idx = 3 * (N * N) + (N + N) + i := by
              have : r = (N + N) + i := by dsimp [i]; omega
              rw [hidx_r, h3NN, this]; omega
            rw [hidx_eq, hsignQ_t i hi, lcpSignRestrictedRHS_apply_sign q σ hr hge2N]
        · have hlen :
              (lpInput (lcpSignRestrictedMatrix M σ) (lcpSignRestrictedRHS q σ)).length =
                ((N + N) + N) * N + ((N + N) + N) := lpInput_length _ _
          have hnone :
              (lpInput (lcpSignRestrictedMatrix M σ) (lcpSignRestrictedRHS q σ))[idx]? = none :=
            List.getElem?_eq_none (by rw [hlen]; omega)
          have hstart0 :
              (start [(N + N) + N, N]
                (lpInput (lcpSignRestrictedMatrix M σ) (lcpSignRestrictedRHS q σ))).memory.data idx = 0 := by
            simp [start, State.memory, hnone]
          rw [hstart0, hfar_t idx (by omega)]
    · intro i
      rw [hevI_t i]
      match i with
      | 0 => rw [hi0_1]; rfl
      | 1 => rw [hi2_1]; rfl
      | i + 2 =>
        rw [hevI_1 i]
        simp [start, State.memory]
  refine ⟨t, k1 + k2, ?_, e1.seq e2, hfr_t, hpack⟩
  have hq5 : (N + 1) ^ 2 ≤ (N + 1) ^ 3 :=
    Nat.pow_le_pow_right (by omega : 1 ≤ N + 1) (by decide : 2 ≤ 3)
  omega

end LCPBlocks

/-! ## Section 4: Uniform Three-Call Monotone LCP RAM Compiler (`compileMonotoneLCPFromSignOracle`, `Theorem 6.1`) -/

section MonotoneLCPCompiler

/-- Total step-bound exponent for `compileMonotoneLCPFromSignOracle`. -/
def lcpStepExp (eLP eSign : Nat) : Nat :=
  max (max (lcpClearExp eLP + 1) (lcpClearExp eSign + 1)) (max (max eLP eSign) 3)

/-- Total step-bound coefficient for `compileMonotoneLCPFromSignOracle`. -/
def lcpStepCoef (pLP : Program) (cLP eLP : Nat) (pSign : Program) (cSign eSign : Nat) : Nat :=
  2 * (cLP * 3 ^ eLP) + 2 * (cLP * 4 ^ eLP) + 2 * cSign +
    lcpResetBoundCoef pLP cLP eLP + lcpResetBoundCoef pSign cSign eSign + 2500

private theorem codeAt_15
    (s1 : Program) (i2 : Instr) (s3 : Program) (i4 : Instr)
    (s5 s6 s7 : Program) (i8 : Instr)
    (s9 s10 s11 s12 s13 : Program) (i14 i15 : Instr)
    {p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Nat}
    (h1 : p1 = s1.length)
    (h2 : p2 = p1 + 1)
    (h3 : p3 = p2 + s3.length)
    (h4 : p4 = p3 + 1)
    (h5 : p5 = p4 + s5.length)
    (h6 : p6 = p5 + s6.length)
    (h7 : p7 = p6 + s7.length)
    (h8 : p8 = p7 + 1)
    (h9 : p9 = p8 + s9.length)
    (h10 : p10 = p9 + s10.length)
    (h11 : p11 = p10 + s11.length)
    (h12 : p12 = p11 + s12.length)
    (h13 : p13 = p12 + s13.length) :
    let prog := s1 ++ ([i2] ++ (s3 ++ ([i4] ++ (s5 ++ (s6 ++ (s7 ++ ([i8] ++
      (s9 ++ (s10 ++ (s11 ++ (s12 ++ (s13 ++ ([i14] ++ [i15])))))))))))))
    CodeAt prog 0 s1 ∧
    prog[p1]? = some i2 ∧
    CodeAt prog p2 s3 ∧
    prog[p3]? = some i4 ∧
    CodeAt prog p4 s5 ∧
    CodeAt prog p5 s6 ∧
    CodeAt prog p6 s7 ∧
    prog[p7]? = some i8 ∧
    CodeAt prog p8 s9 ∧
    CodeAt prog p9 s10 ∧
    CodeAt prog p10 s11 ∧
    CodeAt prog p11 s12 ∧
    CodeAt prog p12 s13 ∧
    prog[p13]? = some i14 := by
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  intro prog
  have w0 := CodeAt.whole prog
  have w1 := w0.right; rw [Nat.zero_add] at w1
  have w2 := w1.right; simp only [List.length_singleton] at w2
  have w3 := w2.right
  have w4 := w3.right; simp only [List.length_singleton] at w4
  have w5 := w4.right
  have w6 := w5.right
  have w7 := w6.right
  have w8 := w7.right; simp only [List.length_singleton] at w8
  have w9 := w8.right
  have w10 := w9.right
  have w11 := w10.right
  have w12 := w11.right
  have w13 := w12.right
  exact ⟨w0.left, w1.left.head, w2.left, w3.left.head, w4.left, w5.left, w6.left, w7.left.head,
    w8.left, w9.left, w10.left, w11.left, w12.left, w13.left.head⟩

/-- Compile any uniform LP-feasibility solver `(pLP, cLP, eLP)` (`Theorem 1.1`) and any uniform
Monotone LCP sign-separating price oracle `(pSign, cSign, eSign)` (`quadratic.tex` §6.2) into a
single uniform `OrderedFieldRAM.Program` solving Monotone Linear Complementarity (`Theorem 6.1`). -/
def compileMonotoneLCPFromSignOracle
    (pLP : Program) (cLP eLP : Nat) (pSign : Program) (cSign eSign : Nat) : Program :=
  let pre0 := Block.seq initLCPFrameBlock scanQBlock
  let subLP := (pLP.map Call.width).sum
  let subSign := (pSign.map Call.width).sum
  let mid12 := Block.seq (resetEvenBankLCP pLP cLP eLP) assembleSignOracleInput
  let mid23 := Block.seq saveSignFromEven
    (.seq (resetEvenBankLCP pSign cSign eSign) assembleSignRestrictedLP)
  let epiSol3 := exportEvenVector 11 27
  let pcBranchQ := pre0.size
  let pcZeroExit := pcBranchQ + 1
  let pcHaltZero := pcZeroExit + zeroExitBlock.size
  let pcNontrivial := pcHaltZero + 1
  let pcCall1 := pcNontrivial + assembleLCPLinearLP.size
  let pcCert1 := pcCall1 + subLP
  let pcHaltCert1 := pcCert1 + extractLCPCertificate.size
  let pcFeas1 := pcHaltCert1 + 1
  let pcCall2 := pcFeas1 + mid12.size
  let pcAfter2 := pcCall2 + subSign
  let pcCall3 := pcAfter2 + mid23.size
  let pcSol3 := pcCall3 + subLP
  let pcHaltSol3 := pcSol3 + epiSol3.size
  let pcDead3 := pcHaltSol3 + 1
  pre0.compile 0 ++
    ([.branchAddrLT 31 29 pcNontrivial pcZeroExit] ++
      (zeroExitBlock.compile pcZeroExit ++
        ([.halt 0] ++
          (assembleLCPLinearLP.compile pcNontrivial ++
            (Call.subroutine pLP pcCall1 (retAVI pcFeas1 pcCert1) ++
              (extractLCPCertificate.compile pcCert1 ++
                ([.halt 1] ++
                  (mid12.compile pcFeas1 ++
                    (Call.subroutine pSign pcCall2 (retAVI pcAfter2 pcAfter2) ++
                      (mid23.compile pcAfter2 ++
                        (Call.subroutine pLP pcCall3 (retAVI pcSol3 pcDead3) ++
                          (epiSol3.compile pcSol3 ++
                            ([.halt 0] ++ [.halt 0])))))))))))))

private theorem pow_le_lcpStepExp {S eLP eSign p : Nat} (hS : 1 ≤ S)
    (hp : p ≤ lcpStepExp eLP eSign) : S ^ p ≤ S ^ lcpStepExp eLP eSign :=
  Nat.pow_le_pow_right hS hp

private theorem mul_pow_le_lcpStepExp {c S eLP eSign p : Nat} (hS : 1 ≤ S)
    (hp : p ≤ lcpStepExp eLP eSign) : c * S ^ p ≤ c * S ^ lcpStepExp eLP eSign :=
  Nat.mul_le_mul_left c (pow_le_lcpStepExp hS hp)

private theorem lpLinear_len_le_12 (N : Nat) :
    (N + N) * N + (N + N) ≤ 12 * (N + 1) ^ 2 := by
  nlinarith

private theorem lcpInput_len_le_12 (N : Nat) :
    N * N + N ≤ 12 * (N + 1) ^ 2 := by
  nlinarith

theorem compileMonotoneLCPFromSignOracle_trace
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {P : K → Prop} {N : Nat}
    (pLP : Program) (cLP eLP : Nat) (pSign : Program) (cSign eSign : Nat)
    (M : Matrix (Fin N) (Fin N) K) (q : Fin N → K)
    (hP0 : P 0) (hP1 : P 1) (hPm1 : P (-1)) (hPneg : ∀ x, P x → P (-x))
    (hs₀ : (start [N] (lcpInput M q)).memory.AllData P)
    (hLP1 : (∃ i : Fin N, q i < 0) →
      ∃ (k₁ : Nat) (tr₁ : Fin (k₁ + 1) → State K),
        Trace pLP (start [N + N, N] (lpInput (lcpLinearMatrix M) (lcpLinearRHS q))) k₁ tr₁ ∧
        k₁ ≤ polyBound cLP eLP ((N + N) + N) ∧
        (∀ i, (tr₁ i).memory.AllData P) ∧
        LPFeasibilityOutput (lcpLinearMatrix M) (lcpLinearRHS q) (tr₁ (Fin.last k₁)))
    (hSign : (∃ i : Fin N, q i < 0) →
      (∃ z₁ : Fin N → K, MonotoneLCPLinearFeasible M q z₁) →
      ∃ (k₂ : Nat) (tr₂ : Fin (k₂ + 1) → State K),
        Trace pSign (start [N] (lcpInput M q)) k₂ tr₂ ∧
        k₂ ≤ polyBound cSign eSign N ∧
        (∀ i, (tr₂ i).memory.AllData P) ∧
        MonotoneLCPSignOracleOutput M q (tr₂ (Fin.last k₂)))
    (hLP3 : ∀ (σ : Fin N → Bool), (∃ i : Fin N, q i < 0) →
      ∃ (k₃ : Nat) (tr₃ : Fin (k₃ + 1) → State K),
        Trace pLP (start [(N + N) + N, N]
          (lpInput (lcpSignRestrictedMatrix M σ) (lcpSignRestrictedRHS q σ))) k₃ tr₃ ∧
        k₃ ≤ polyBound cLP eLP (((N + N) + N) + N) ∧
        (∀ i, (tr₃ i).memory.AllData P) ∧
        LPFeasibilityOutput (lcpSignRestrictedMatrix M σ) (lcpSignRestrictedRHS q σ)
          (tr₃ (Fin.last k₃))) :
    ∃ (k_tot : Nat) (trace_tot : Fin (k_tot + 1) → State K),
      Trace (compileMonotoneLCPFromSignOracle pLP cLP eLP pSign cSign eSign)
        (start [N] (lcpInput M q)) k_tot trace_tot ∧
      k_tot ≤ polyBound (lcpStepCoef pLP cLP eLP pSign cSign eSign) (lcpStepExp eLP eSign) N ∧
      (∀ i, (trace_tot i).memory.AllData P) ∧
      MonotoneLCPOutput M q (trace_tot (Fin.last k_tot)) := by
  let prog := compileMonotoneLCPFromSignOracle pLP cLP eLP pSign cSign eSign
  let pre0 := Block.seq initLCPFrameBlock scanQBlock
  let subLP := (pLP.map Call.width).sum
  let subSign := (pSign.map Call.width).sum
  let mid12 := Block.seq (resetEvenBankLCP pLP cLP eLP) assembleSignOracleInput
  let mid23 := Block.seq saveSignFromEven
    (.seq (resetEvenBankLCP pSign cSign eSign) assembleSignRestrictedLP)
  let epiSol3 := exportEvenVector 11 27
  let pcBranchQ := pre0.size
  let pcZeroExit := pcBranchQ + 1
  let pcHaltZero := pcZeroExit + zeroExitBlock.size
  let pcNontrivial := pcHaltZero + 1
  let pcCall1 := pcNontrivial + assembleLCPLinearLP.size
  let pcCert1 := pcCall1 + subLP
  let pcHaltCert1 := pcCert1 + extractLCPCertificate.size
  let pcFeas1 := pcHaltCert1 + 1
  let pcCall2 := pcFeas1 + mid12.size
  let pcAfter2 := pcCall2 + subSign
  let pcCall3 := pcAfter2 + mid23.size
  let pcSol3 := pcCall3 + subLP
  let pcHaltSol3 := pcSol3 + epiSol3.size
  let pcDead3 := pcHaltSol3 + 1
  let S := N + 1
  let E_tot := lcpStepExp eLP eSign
  have hS1 : 1 ≤ S := by dsimp [S]; omega
  have hSE_pos : 1 ≤ S ^ E_tot := Nat.one_le_pow E_tot S hS1
  have he1 : 1 ≤ E_tot :=
    le_trans (by decide : 1 ≤ 3) (le_trans (le_max_right _ 3) (le_max_right _ _))
  have he2 : 2 ≤ E_tot :=
    le_trans (by decide : 2 ≤ 3) (le_trans (le_max_right _ 3) (le_max_right _ _))
  have he3 : 3 ≤ E_tot :=
    le_trans (le_max_right _ 3) (le_max_right _ _)
  have heRstLP : lcpClearExp eLP + 1 ≤ E_tot :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have heRstSign : lcpClearExp eSign + 1 ≤ E_tot :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have heLP_tot : eLP ≤ E_tot :=
    le_trans (le_max_left eLP eSign) (le_trans (le_max_left _ 3) (le_max_right _ _))
  have heSign_tot : eSign ≤ E_tot :=
    le_trans (le_max_right eLP eSign) (le_trans (le_max_left _ 3) (le_max_right _ _))
  obtain ⟨hcode_pre0, hbr_at, hcode_zero, hhaltZero_at, hcode_asm1, hcode_sub1,
      hcode_cert1, hhaltCert1_at, hcode_mid12, hcode_sub2, hcode_mid23, hcode_sub3,
      hcode_sol3, hhaltSol3_at⟩ :
      CodeAt prog 0 (pre0.compile 0) ∧
      prog[pcBranchQ]? = some (.branchAddrLT 31 29 pcNontrivial pcZeroExit) ∧
      CodeAt prog pcZeroExit (zeroExitBlock.compile pcZeroExit) ∧
      prog[pcHaltZero]? = some (.halt 0) ∧
      CodeAt prog pcNontrivial (assembleLCPLinearLP.compile pcNontrivial) ∧
      CodeAt prog pcCall1 (Call.subroutine pLP pcCall1 (retAVI pcFeas1 pcCert1)) ∧
      CodeAt prog pcCert1 (extractLCPCertificate.compile pcCert1) ∧
      prog[pcHaltCert1]? = some (.halt 1) ∧
      CodeAt prog pcFeas1 (mid12.compile pcFeas1) ∧
      CodeAt prog pcCall2 (Call.subroutine pSign pcCall2 (retAVI pcAfter2 pcAfter2)) ∧
      CodeAt prog pcAfter2 (mid23.compile pcAfter2) ∧
      CodeAt prog pcCall3 (Call.subroutine pLP pcCall3 (retAVI pcSol3 pcDead3)) ∧
      CodeAt prog pcSol3 (epiSol3.compile pcSol3) ∧
      prog[pcHaltSol3]? = some (.halt 0) :=
    codeAt_15
      (pre0.compile 0)
      (.branchAddrLT 31 29 pcNontrivial pcZeroExit)
      (zeroExitBlock.compile pcZeroExit)
      (.halt 0)
      (assembleLCPLinearLP.compile pcNontrivial)
      (Call.subroutine pLP pcCall1 (retAVI pcFeas1 pcCert1))
      (extractLCPCertificate.compile pcCert1)
      (.halt 1)
      (mid12.compile pcFeas1)
      (Call.subroutine pSign pcCall2 (retAVI pcAfter2 pcAfter2))
      (mid23.compile pcAfter2)
      (Call.subroutine pLP pcCall3 (retAVI pcSol3 pcDead3))
      (epiSol3.compile pcSol3)
      (.halt 0)
      (.halt 0)
      (Block.length_compile pre0 0).symm
      rfl
      (by dsimp only [pcHaltZero]; rw [Block.length_compile])
      rfl
      (by dsimp only [pcCall1]; rw [Block.length_compile])
      (by dsimp only [pcCert1, subLP]; rw [Call.subroutine_length])
      (by dsimp only [pcHaltCert1]; rw [Block.length_compile])
      rfl
      (by dsimp only [pcCall2]; rw [Block.length_compile])
      (by dsimp only [pcAfter2, subSign]; rw [Call.subroutine_length])
      (by dsimp only [pcCall3]; rw [Block.length_compile])
      (by dsimp only [pcSol3, subLP]; rw [Call.subroutine_length])
      (by dsimp only [pcHaltSol3]; rw [Block.length_compile])
  -- Stage 0: initLCPFrameBlock + scanQBlock
  obtain ⟨t_init, k_init, hk_init, e_init, hfr_init, hev_init, hout0_init⟩ :=
    initLCPFrameBlock_correct M q hP0 hs₀
  obtain ⟨t_scan, k_scan, hk_scan, e_scan, hfr_scan, hev_scan, hout0_scan, hq_case⟩ :=
    scanQBlock_correct hP0 t_init hfr_init hev_init hout0_init
  have hexec_pre0 : Execution prog (fun st => st.memory.AllData P)
      (start [N] (lcpInput M q)) (k_init + k_scan) (t_scan.atPC pcBranchQ) := by
    have h0 : (start [N] (lcpInput M q)).memory.atPC 0 = start [N] (lcpInput M q) := rfl
    have hc := (e_init.seq e_scan).compile_correct hcode_pre0
    rwa [h0, Nat.zero_add] at hc
  have hk_pre0_bound : k_init + k_scan ≤ 1660 * S ^ E_tot := by
    have h1 : k_init ≤ 1650 * S ^ 2 := by
      have hS2 : 1 ≤ S ^ 2 := Nat.one_le_pow 2 S hS1
      dsimp [S] at hS2 ⊢; omega
    have h2 : k_scan ≤ 10 * S ^ 1 := by rw [pow_one]; dsimp [S]; omega
    have h1' : k_init ≤ 1650 * S ^ E_tot := h1.trans (mul_pow_le_lcpStepExp hS1 he2)
    have h2' : k_scan ≤ 10 * S ^ E_tot := h2.trans (mul_pow_le_lcpStepExp hS1 he1)
    omega
  rcases hq_case with ⟨hi29_1, hqneg⟩ | ⟨hi29_0, hq_nonneg⟩
  · -- Nontrivial branch: `∃ i : Fin N, q i < 0`
    have hstep_br : step prog (t_scan.atPC pcBranchQ) = some (t_scan.atPC pcNontrivial) := by
      change (match (none : Option Nat), prog[pcBranchQ]? with
        | none, some i => execInstr i (t_scan.atPC pcBranchQ)
        | _, _ => none) = _
      rw [hbr_at]
      simp [execInstr, Memory.atPC, hfr_scan.idxZero, hi29_1]
    have hexec_br : Execution prog (fun st => st.memory.AllData P)
        (t_scan.atPC pcBranchQ) 1 (t_scan.atPC pcNontrivial) :=
      Execution.one hfr_scan.allData hstep_br hfr_scan.allData
    obtain ⟨t_pre1, k_asm1, hk_asm1, e_asm1, hfr_pre1, hpack_pre1⟩ :=
      assembleLCPLinearLP_correct hPm1 hPneg t_scan hfr_scan hev_scan
    have hexec_asm1 : Execution prog (fun st => st.memory.AllData P)
        (t_scan.atPC pcNontrivial) k_asm1 (t_pre1.atPC pcCall1) :=
      e_asm1.compile_correct hcode_asm1
    have hk_asm1_bound : k_asm1 ≤ 110 * S ^ E_tot :=
      (hk_asm1 : k_asm1 ≤ 110 * S ^ 3).trans (mul_pow_le_lcpStepExp hS1 he3)
    -- Call 1: pLP on `(lcpLinearMatrix M, lcpLinearRHS q)`
    obtain ⟨k_lp1, tr_lp1, htr_lp1, hk_lp1, hbits_lp1, hout_lp1⟩ := hLP1 hqneg
    let f1 := Call.oddFrame t_pre1
    have hf1_P : f1.AllData P := fun j => hfr_pre1.allData (2 * j + 1)
    have hexec_virt1 : Execution pLP
        (fun st => (fun d => ∀ j, P (d j)) (Call.pack st.memory f1).data)
        (start [N + N, N] (lpInput (lcpLinearMatrix M) (lcpLinearRHS q)))
        k_lp1 (tr_lp1 (Fin.last k_lp1)) :=
      Execution.of_trace htr_lp1 (fun i => Call.pack_allData _ f1 (hbits_lp1 i) hf1_P)
    obtain ⟨l_sub1, hl_sub1, hexec_sub1⟩ :=
      Call.simulate_execution (good := fun d => ∀ j, P (d j)) hcode_sub1 hexec_virt1
    have himg_start1 :
        Call.image f1 (retAVI pcFeas1 pcCert1) (Layout.addr pLP Call.width pcCall1)
          (start [N + N, N] (lpInput (lcpLinearMatrix M) (lcpLinearRHS q))) =
          t_pre1.atPC pcCall1 := by
      change (Call.pack
        (start [N + N, N] (lpInput (lcpLinearMatrix M) (lcpLinearRHS q))).memory f1).atPC
        (Layout.addr pLP Call.width pcCall1 0) = t_pre1.atPC pcCall1
      rw [Layout.addr_zero, hpack_pre1]
    rw [himg_start1] at hexec_sub1
    let s_end1 := tr_lp1 (Fin.last k_lp1)
    let m_ret1 := Call.pack s_end1.memory f1
    have hfr_ret1 : LCPFrameState M q P m_ret1 :=
      hfr_pre1.of_even_subroutine (hbits_lp1 (Fin.last k_lp1))
    have hl_sub1_bound : l_sub1 ≤ (2 * (cLP * 3 ^ eLP)) * S ^ E_tot := by
      have h3S : (N + N) + N + 1 ≤ 3 * S := by dsimp [S]; omega
      have hpow : ((N + N) + N + 1) ^ eLP ≤ 3 ^ eLP * S ^ E_tot := by
        calc
          ((N + N) + N + 1) ^ eLP ≤ (3 * S) ^ eLP := Nat.pow_le_pow_left h3S eLP
          _ = 3 ^ eLP * S ^ eLP := Nat.mul_pow 3 S eLP
          _ ≤ 3 ^ eLP * S ^ E_tot := mul_pow_le_lcpStepExp hS1 heLP_tot
      have hk1 : k_lp1 ≤ (cLP * 3 ^ eLP) * S ^ E_tot := by
        calc
          k_lp1 ≤ cLP * ((N + N) + N + 1) ^ eLP := hk_lp1
          _ ≤ cLP * (3 ^ eLP * S ^ E_tot) := Nat.mul_le_mul_left cLP hpow
          _ = (cLP * 3 ^ eLP) * S ^ E_tot := (Nat.mul_assoc _ _ _).symm
      calc
        l_sub1 ≤ 2 * k_lp1 := hl_sub1
        _ ≤ 2 * ((cLP * 3 ^ eLP) * S ^ E_tot) := Nat.mul_le_mul_left 2 hk1
        _ = (2 * (cLP * 3 ^ eLP)) * S ^ E_tot := (Nat.mul_assoc _ _ _).symm
    rcases hout_lp1 with ⟨hout1_0, hfeas1_lp⟩ | ⟨hout1_1, hcert1_lp⟩
    · -- Call 1 feasible (`tag = 0`): reset even bank, assemble `[N] (lcpInput M q)`, run `pSign`
      have himg_end1 :
          Call.image f1 (retAVI pcFeas1 pcCert1) (Layout.addr pLP Call.width pcCall1) s_end1 =
            m_ret1.atPC pcFeas1 := by
        simp [Call.image, Call.position, s_end1, hout1_0, retAVI, m_ret1]
      rw [himg_end1] at hexec_sub1
      have hlin_feas : ∃ z₁ : Fin N → K, MonotoneLCPLinearFeasible M q z₁ :=
        ⟨readVector s_end1 0 N, (lpFeasible_lcpLinear_iff M q _).mp hfeas1_lp⟩
      have hfar1 :
          ∀ i, lcpClearCoef pLP cLP eLP * (N + 1) ^ lcpClearExp eLP ≤ i →
            m_ret1.data (2 * i) = 0 ∧ m_ret1.index (2 * i) = 0 :=
        subroutine_even_far_zero_lcp pLP cLP eLP [N + N, N]
          (lpInput (lcpLinearMatrix M) (lcpLinearRHS q))
          (by simp)
          (by intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha;
              rcases ha with rfl | rfl <;> omega)
          (by rw [lpInput_length]; exact lpLinear_len_le_12 N)
          htr_lp1 (hk_lp1.trans (polyBound_mono (by omega : (N + N) + N ≤ 4 * N))) f1
      obtain ⟨t_rst1, k_rst1, hk_rst1, e_rst1, hfr_rst1, hev_rst1, _⟩ :=
        resetEvenBankLCP_correct pLP cLP eLP hP0 m_ret1 hfr_ret1 hfar1
      obtain ⟨t_pre2, k_asm2, hk_asm2, e_asm2, hfr_pre2, hpack_pre2⟩ :=
        assembleSignOracleInput_correct t_rst1 hfr_rst1 hev_rst1
      have hexec_mid12 : Execution prog (fun st => st.memory.AllData P)
          (m_ret1.atPC pcFeas1) (k_rst1 + k_asm2) (t_pre2.atPC pcCall2) :=
        (e_rst1.seq e_asm2).compile_correct hcode_mid12
      have hk_mid12_bound :
          k_rst1 + k_asm2 ≤
            lcpResetBoundCoef pLP cLP eLP * S ^ E_tot + 25 * S ^ E_tot := by
        have h1 : k_rst1 ≤ lcpResetBoundCoef pLP cLP eLP * S ^ E_tot :=
          (hk_rst1 : k_rst1 ≤ lcpResetBoundCoef pLP cLP eLP * S ^ (lcpClearExp eLP + 1)).trans
            (mul_pow_le_lcpStepExp hS1 heRstLP)
        have h2 : k_asm2 ≤ 25 * S ^ E_tot :=
          (hk_asm2 : k_asm2 ≤ 25 * S ^ 2).trans (mul_pow_le_lcpStepExp hS1 he2)
        omega
      -- Call 2: pSign on `(M, q)`
      obtain ⟨k_sign, tr_sign, htr_sign, hk_sign, hbits_sign, hout_sign⟩ := hSign hqneg hlin_feas
      let f2 := Call.oddFrame t_pre2
      have hf2_P : f2.AllData P := fun j => hfr_pre2.allData (2 * j + 1)
      have hexec_virt2 : Execution pSign
          (fun st => (fun d => ∀ j, P (d j)) (Call.pack st.memory f2).data)
          (start [N] (lcpInput M q)) k_sign (tr_sign (Fin.last k_sign)) :=
        Execution.of_trace htr_sign (fun i => Call.pack_allData _ f2 (hbits_sign i) hf2_P)
      obtain ⟨l_sub2, hl_sub2, hexec_sub2⟩ :=
        Call.simulate_execution (good := fun d => ∀ j, P (d j)) hcode_sub2 hexec_virt2
      have himg_start2 :
          Call.image f2 (retAVI pcAfter2 pcAfter2) (Layout.addr pSign Call.width pcCall2)
            (start [N] (lcpInput M q)) =
            t_pre2.atPC pcCall2 := by
        change (Call.pack (start [N] (lcpInput M q)).memory f2).atPC
          (Layout.addr pSign Call.width pcCall2 0) = t_pre2.atPC pcCall2
        rw [Layout.addr_zero, hpack_pre2]
      rw [himg_start2] at hexec_sub2
      let s_end2 := tr_sign (Fin.last k_sign)
      let m_ret2 := Call.pack s_end2.memory f2
      have hfr_ret2 : LCPFrameState M q P m_ret2 :=
        hfr_pre2.of_even_subroutine (hbits_sign (Fin.last k_sign))
      obtain ⟨hout2_0, z₀, hz₀_sol, hz₀_pos, hz₀_neg⟩ := hout_sign
      have himg_end2 :
          Call.image f2 (retAVI pcAfter2 pcAfter2) (Layout.addr pSign Call.width pcCall2) s_end2 =
            m_ret2.atPC pcAfter2 := by
        simp [Call.image, Call.position, s_end2, hout2_0, retAVI, m_ret2]
      rw [himg_end2] at hexec_sub2
      have hl_sub2_bound : l_sub2 ≤ (2 * cSign) * S ^ E_tot := by
        have hk2 : k_sign ≤ cSign * S ^ E_tot :=
          (hk_sign : k_sign ≤ cSign * S ^ eSign).trans (mul_pow_le_lcpStepExp hS1 heSign_tot)
        calc
          l_sub2 ≤ 2 * k_sign := hl_sub2
          _ ≤ 2 * (cSign * S ^ E_tot) := Nat.mul_le_mul_left 2 hk2
          _ = (2 * cSign) * S ^ E_tot := (Nat.mul_assoc _ _ _).symm
      -- Stage 3: save sign vector `x`, reset `pSign`'s even bank, assemble sign-restricted LP
      let xVec : Fin N → K := readVector s_end2 0 N
      let σ : Fin N → Bool := fun i => decide (0 ≤ xVec i)
      obtain ⟨t_save, k_save, hk_save, e_save, hfr_save, hx_save, hev_save⟩ :=
        saveSignFromEven_correct m_ret2 hfr_ret2
      have hfar2_ret :
          ∀ i, lcpClearCoef pSign cSign eSign * (N + 1) ^ lcpClearExp eSign ≤ i →
            m_ret2.data (2 * i) = 0 ∧ m_ret2.index (2 * i) = 0 :=
        subroutine_even_far_zero_lcp pSign cSign eSign [N] (lcpInput M q)
          (by simp)
          (by intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha;
              subst ha; omega)
          (by rw [lcpInput_length]; exact lcpInput_len_le_12 N)
          htr_sign (hk_sign.trans (polyBound_mono (by omega : N ≤ 4 * N))) f2
      have hfar2_save :
          ∀ i, lcpClearCoef pSign cSign eSign * (N + 1) ^ lcpClearExp eSign ≤ i →
            t_save.data (2 * i) = 0 ∧ t_save.index (2 * i) = 0 := by
        intro i hi
        rw [(hev_save i).1, (hev_save i).2]
        exact hfar2_ret i hi
      obtain ⟨t_rst2, k_rst2, hk_rst2, e_rst2, hfr_rst2, hev_rst2, hodd_rst2⟩ :=
        resetEvenBankLCP_correct pSign cSign eSign hP0 t_save hfr_save hfar2_save
      have hx_rst2 : ∀ (i : Nat) (hi : i < N), t_rst2.data (t_rst2.index 25 + 2 * i) = xVec ⟨i, hi⟩ := by
        intro i hi
        have hodd_addr :
            ∃ j, t_rst2.index 25 + 2 * i = 2 * j + 1 ∧ 2 * j + 1 ≠ 3 := by
          refine ⟨(t_rst2.index 25 + 2 * i) / 2, ?_, ?_⟩ <;> (rw [hfr_rst2.idxX]; omega)
        obtain ⟨j, hj_eq, hj_ne3⟩ := hodd_addr
        rw [hj_eq, hodd_rst2 j hj_ne3, ← hj_eq, hfr_rst2.idxX, ← hfr_save.idxX, hx_save i hi]
        simp [m_ret2, Call.data_even, State.memory, xVec, readVector]
      obtain ⟨t_pre3, k_asm3, hk_asm3, e_asm3, hfr_pre3, hpack_pre3⟩ :=
        assembleSignRestrictedLP_correct (x := xVec) hP0 hP1 hPm1 hPneg t_rst2 hfr_rst2
          hx_rst2 hev_rst2
      have hexec_mid23 : Execution prog (fun st => st.memory.AllData P)
          (m_ret2.atPC pcAfter2) (k_save + (k_rst2 + k_asm3)) (t_pre3.atPC pcCall3) :=
        (e_save.seq (e_rst2.seq e_asm3)).compile_correct hcode_mid23
      have hk_mid23_bound :
          k_save + (k_rst2 + k_asm3) ≤
            lcpResetBoundCoef pSign cSign eSign * S ^ E_tot + 310 * S ^ E_tot := by
        have h1 : k_save ≤ 10 * S ^ 1 := by rw [pow_one]; dsimp [S]; omega
        have h1' : k_save ≤ 10 * S ^ E_tot := h1.trans (mul_pow_le_lcpStepExp hS1 he1)
        have h2' : k_rst2 ≤ lcpResetBoundCoef pSign cSign eSign * S ^ E_tot :=
          (hk_rst2 : k_rst2 ≤ lcpResetBoundCoef pSign cSign eSign * S ^ (lcpClearExp eSign + 1)).trans
            (mul_pow_le_lcpStepExp hS1 heRstSign)
        have h3' : k_asm3 ≤ 300 * S ^ E_tot :=
          (hk_asm3 : k_asm3 ≤ 300 * S ^ 3).trans (mul_pow_le_lcpStepExp hS1 he3)
        omega
      -- Call 3: pLP on `(lcpSignRestrictedMatrix M σ, lcpSignRestrictedRHS q σ)`
      obtain ⟨k_lp3, tr_lp3, htr_lp3, hk_lp3, hbits_lp3, hout_lp3⟩ := hLP3 σ hqneg
      let f3 := Call.oddFrame t_pre3
      have hf3_P : f3.AllData P := fun j => hfr_pre3.allData (2 * j + 1)
      have hexec_virt3 : Execution pLP
          (fun st => (fun d => ∀ j, P (d j)) (Call.pack st.memory f3).data)
          (start [(N + N) + N, N]
            (lpInput (lcpSignRestrictedMatrix M σ) (lcpSignRestrictedRHS q σ)))
          k_lp3 (tr_lp3 (Fin.last k_lp3)) :=
        Execution.of_trace htr_lp3 (fun i => Call.pack_allData _ f3 (hbits_lp3 i) hf3_P)
      obtain ⟨l_sub3, hl_sub3, hexec_sub3⟩ :=
        Call.simulate_execution (good := fun d => ∀ j, P (d j)) hcode_sub3 hexec_virt3
      have himg_start3 :
          Call.image f3 (retAVI pcSol3 pcDead3) (Layout.addr pLP Call.width pcCall3)
            (start [(N + N) + N, N]
              (lpInput (lcpSignRestrictedMatrix M σ) (lcpSignRestrictedRHS q σ))) =
            t_pre3.atPC pcCall3 := by
        change (Call.pack
          (start [(N + N) + N, N]
            (lpInput (lcpSignRestrictedMatrix M σ) (lcpSignRestrictedRHS q σ))).memory f3).atPC
          (Layout.addr pLP Call.width pcCall3 0) = t_pre3.atPC pcCall3
        rw [Layout.addr_zero, hpack_pre3]
      rw [himg_start3] at hexec_sub3
      let s_end3 := tr_lp3 (Fin.last k_lp3)
      let m_ret3 := Call.pack s_end3.memory f3
      have hfr_ret3 : LCPFrameState M q P m_ret3 :=
        hfr_pre3.of_even_subroutine (hbits_lp3 (Fin.last k_lp3))
      have hl_sub3_bound : l_sub3 ≤ (2 * (cLP * 4 ^ eLP)) * S ^ E_tot := by
        have h4S : ((N + N) + N) + N + 1 ≤ 4 * S := by dsimp [S]; omega
        have hpow : (((N + N) + N) + N + 1) ^ eLP ≤ 4 ^ eLP * S ^ E_tot := by
          calc
            (((N + N) + N) + N + 1) ^ eLP ≤ (4 * S) ^ eLP := Nat.pow_le_pow_left h4S eLP
            _ = 4 ^ eLP * S ^ eLP := Nat.mul_pow 4 S eLP
            _ ≤ 4 ^ eLP * S ^ E_tot := mul_pow_le_lcpStepExp hS1 heLP_tot
        have hk3 : k_lp3 ≤ (cLP * 4 ^ eLP) * S ^ E_tot := by
          calc
            k_lp3 ≤ cLP * (((N + N) + N) + N + 1) ^ eLP := hk_lp3
            _ ≤ cLP * (4 ^ eLP * S ^ E_tot) := Nat.mul_le_mul_left cLP hpow
            _ = (cLP * 4 ^ eLP) * S ^ E_tot := (Nat.mul_assoc _ _ _).symm
        calc
          l_sub3 ≤ 2 * k_lp3 := hl_sub3
          _ ≤ 2 * ((cLP * 4 ^ eLP) * S ^ E_tot) := Nat.mul_le_mul_left 2 hk3
          _ = (2 * (cLP * 4 ^ eLP)) * S ^ E_tot := (Nat.mul_assoc _ _ _).symm
      rcases hout_lp3 with ⟨hout3_0, hfeas3_lp⟩ | ⟨_, hcert3_lp⟩
      · -- Call 3 feasible (`tag = 0`): export exact Monotone LCP solution and halt with `tag = 0`
        have himg_end3 :
            Call.image f3 (retAVI pcSol3 pcDead3) (Layout.addr pLP Call.width pcCall3) s_end3 =
              m_ret3.atPC pcSol3 := by
          simp [Call.image, Call.position, s_end3, hout3_0, retAVI, m_ret3]
        rw [himg_end3] at hexec_sub3
        obtain ⟨t_sol3, k_sol3, hk_sol3, e_sol3, hexp_z⟩ :=
          exportEvenVector_correct (countReg := 11) (outOddReg := 27)
            (by decide) (by decide) m_ret3
            (by rw [hfr_ret3.idxOut]; omega)
            (by rw [hfr_ret3.idxN, hfr_ret3.idxOut]; omega) hfr_ret3.allData
        rw [hfr_ret3.idxN] at hk_sol3 hexp_z
        have hexec_sol3 : Execution prog (fun st => st.memory.AllData P)
            (m_ret3.atPC pcSol3) k_sol3 (t_sol3.atPC pcHaltSol3) :=
          e_sol3.compile_correct hcode_sol3
        let st_final : State K := ⟨pcHaltSol3, t_sol3.data, t_sol3.index, some 0⟩
        have hexec_halt3 : Execution prog (fun st => st.memory.AllData P)
            (t_sol3.atPC pcHaltSol3) 1 st_final :=
          Execution.halt_at hhaltSol3_at e_sol3.safe_end e_sol3.safe_end
        have hexec_all :=
          ((((((((hexec_pre0.append hexec_br).append hexec_asm1).append hexec_sub1).append
            hexec_mid12).append hexec_sub2).append hexec_mid23).append hexec_sub3).append
            hexec_sol3).append hexec_halt3
        obtain ⟨trace_tot, htr_tot, hend_tot, hsafe_tot⟩ := hexec_all.to_trace
        refine ⟨_, trace_tot, htr_tot, ?_, hsafe_tot, ?_⟩
        · have hk_sol3' : k_sol3 ≤ 18 * S ^ E_tot := by
            have h1 : k_sol3 ≤ 18 * S ^ 1 := by rw [pow_one]; dsimp [S]; omega
            exact h1.trans (mul_pow_le_lcpStepExp hS1 he1)
          unfold polyBound lcpStepCoef
          change (((k_init + k_scan) + 1 + k_asm1 + l_sub1 + (k_rst1 + k_asm2) + l_sub2 +
              (k_save + (k_rst2 + k_asm3)) + l_sub3 + k_sol3 + 1)) ≤
            (2 * (cLP * 3 ^ eLP) + 2 * (cLP * 4 ^ eLP) + 2 * cSign +
              lcpResetBoundCoef pLP cLP eLP + lcpResetBoundCoef pSign cSign eSign + 2500) *
              S ^ E_tot
          have hsplit :
              (2 * (cLP * 3 ^ eLP) + 2 * (cLP * 4 ^ eLP) + 2 * cSign +
                lcpResetBoundCoef pLP cLP eLP + lcpResetBoundCoef pSign cSign eSign + 2500) *
                S ^ E_tot =
              (2 * (cLP * 3 ^ eLP)) * S ^ E_tot + (2 * (cLP * 4 ^ eLP)) * S ^ E_tot +
                (2 * cSign) * S ^ E_tot + lcpResetBoundCoef pLP cLP eLP * S ^ E_tot +
                lcpResetBoundCoef pSign cSign eSign * S ^ E_tot + 2500 * S ^ E_tot := by
            ring
          rw [hsplit]
          omega
        · rw [hend_tot]
          refine Or.inl ⟨rfl, ?_⟩
          have hz_eq : readVector st_final 0 N = readVector s_end3 0 N := by
            funext i
            change t_sol3.data (0 + i.val) = _
            rw [Nat.zero_add, hexp_z i.val i.isLt]
            simp [m_ret3, Call.data_even, State.memory, readVector]
          rw [hz_eq]
          exact monotoneLCPSolution_of_lpFeasible_signRestricted M q σ hfeas3_lp
      · -- Call 3 `tag = 1` (`LPCertificate`) is impossible by `lpFeasible_signRestricted_iff_signSeparation`
        have hz₀_feas :
            LPFeasible (lcpSignRestrictedMatrix M σ) (lcpSignRestrictedRHS q σ) z₀ :=
          (lpFeasible_signRestricted_iff_signSeparation M q xVec z₀).mpr ⟨hz₀_sol, hz₀_pos, hz₀_neg⟩
        exact False.elim (lpCertificate_excludes_feasible _ _ hcert3_lp ⟨z₀, hz₀_feas⟩)
    · -- Call 1 certificate (`tag = 1`): extract `u i = y₁ (N + i)` and halt with `tag = 1`
      have himg_end1 :
          Call.image f1 (retAVI pcFeas1 pcCert1) (Layout.addr pLP Call.width pcCall1) s_end1 =
            m_ret1.atPC pcCert1 := by
        simp [Call.image, Call.position, s_end1, hout1_1, retAVI, m_ret1]
      rw [himg_end1] at hexec_sub1
      obtain ⟨t_cert1, k_cert1, hk_cert1, e_cert1, hexp_u⟩ :=
        extractLCPCertificate_correct m_ret1 hfr_ret1
      have hexec_cert1 : Execution prog (fun st => st.memory.AllData P)
          (m_ret1.atPC pcCert1) k_cert1 (t_cert1.atPC pcHaltCert1) :=
        e_cert1.compile_correct hcode_cert1
      let st_final : State K := ⟨pcHaltCert1, t_cert1.data, t_cert1.index, some 1⟩
      have hexec_halt1 : Execution prog (fun st => st.memory.AllData P)
          (t_cert1.atPC pcHaltCert1) 1 st_final :=
        Execution.halt_at hhaltCert1_at e_cert1.safe_end e_cert1.safe_end
      have hexec_all :=
        ((((hexec_pre0.append hexec_br).append hexec_asm1).append hexec_sub1).append
          hexec_cert1).append hexec_halt1
      obtain ⟨trace_tot, htr_tot, hend_tot, hsafe_tot⟩ := hexec_all.to_trace
      refine ⟨_, trace_tot, htr_tot, ?_, hsafe_tot, ?_⟩
      · have hk_cert1' : k_cert1 ≤ 20 * S ^ E_tot := by
          have h1 : k_cert1 ≤ 20 * S ^ 1 := by rw [pow_one]; dsimp [S]; omega
          exact h1.trans (mul_pow_le_lcpStepExp hS1 he1)
        unfold polyBound lcpStepCoef
        change ((k_init + k_scan) + 1 + k_asm1 + l_sub1 + k_cert1 + 1) ≤
          (2 * (cLP * 3 ^ eLP) + 2 * (cLP * 4 ^ eLP) + 2 * cSign +
            lcpResetBoundCoef pLP cLP eLP + lcpResetBoundCoef pSign cSign eSign + 2500) *
            S ^ E_tot
        have hsub :
            ((k_init + k_scan) + 1 + k_asm1 + l_sub1 + k_cert1 + 1) ≤
              (2 * (cLP * 3 ^ eLP)) * S ^ E_tot + 2500 * S ^ E_tot := by
          omega
        refine hsub.trans ?_
        have hsplit :
            (2 * (cLP * 3 ^ eLP) + 2 * (cLP * 4 ^ eLP) + 2 * cSign +
              lcpResetBoundCoef pLP cLP eLP + lcpResetBoundCoef pSign cSign eSign + 2500) *
              S ^ E_tot =
            ((2 * (cLP * 3 ^ eLP)) * S ^ E_tot + 2500 * S ^ E_tot) +
              (2 * (cLP * 4 ^ eLP) + 2 * cSign +
                lcpResetBoundCoef pLP cLP eLP + lcpResetBoundCoef pSign cSign eSign) *
                S ^ E_tot := by
          ring
        rw [hsplit]
        omega
      · rw [hend_tot]
        refine Or.inr ⟨rfl, ?_⟩
        have hu_eq :
            readVector st_final 0 N =
              (fun i : Fin N => readVector s_end1 0 (N + N) (Fin.natAdd N i)) := by
          funext i
          change t_cert1.data (0 + i.val) = _
          rw [Nat.zero_add, hexp_u i.val i.isLt]
          simp [m_ret1, Call.data_even, State.memory, readVector, Fin.natAdd]
        rw [hu_eq]
        exact (monotoneLCPCertificate_of_lpCertificate_lcpLinear M q hcert1_lp).1
  · -- Fast `q ≥ 0` exit: export `z = 0` and halt with `tag = 0`
    have hstep_br : step prog (t_scan.atPC pcBranchQ) = some (t_scan.atPC pcZeroExit) := by
      change (match (none : Option Nat), prog[pcBranchQ]? with
        | none, some i => execInstr i (t_scan.atPC pcBranchQ)
        | _, _ => none) = _
      rw [hbr_at]
      simp [execInstr, Memory.atPC, hfr_scan.idxZero, hi29_0]
    have hexec_br : Execution prog (fun st => st.memory.AllData P)
        (t_scan.atPC pcBranchQ) 1 (t_scan.atPC pcZeroExit) :=
      Execution.one hfr_scan.allData hstep_br hfr_scan.allData
    obtain ⟨t_zero, k_zero, hk_zero, e_zero, hsol_zero⟩ :=
      zeroExitBlock_correct t_scan hfr_scan hout0_scan hq_nonneg
    have hexec_zero : Execution prog (fun st => st.memory.AllData P)
        (t_scan.atPC pcZeroExit) k_zero (t_zero.atPC pcHaltZero) :=
      e_zero.compile_correct hcode_zero
    let st_final : State K := ⟨pcHaltZero, t_zero.data, t_zero.index, some 0⟩
    have hexec_halt0 : Execution prog (fun st => st.memory.AllData P)
        (t_zero.atPC pcHaltZero) 1 st_final :=
      Execution.halt_at hhaltZero_at e_zero.safe_end e_zero.safe_end
    have hexec_all := ((hexec_pre0.append hexec_br).append hexec_zero).append hexec_halt0
    obtain ⟨trace_tot, htr_tot, hend_tot, hsafe_tot⟩ := hexec_all.to_trace
    refine ⟨_, trace_tot, htr_tot, ?_, hsafe_tot, ?_⟩
    · have hk_zero' : k_zero ≤ 13 * S ^ E_tot := by
        have h1 : k_zero ≤ 13 * S ^ 1 := by rw [pow_one]; dsimp [S]; omega
        exact h1.trans (mul_pow_le_lcpStepExp hS1 he1)
      unfold polyBound lcpStepCoef
      change ((k_init + k_scan) + 1 + k_zero + 1) ≤
        (2 * (cLP * 3 ^ eLP) + 2 * (cLP * 4 ^ eLP) + 2 * cSign +
          lcpResetBoundCoef pLP cLP eLP + lcpResetBoundCoef pSign cSign eSign + 2500) *
          S ^ E_tot
      have hsub : ((k_init + k_scan) + 1 + k_zero + 1) ≤ 2500 * S ^ E_tot := by omega
      refine hsub.trans ?_
      have hsplit :
          (2 * (cLP * 3 ^ eLP) + 2 * (cLP * 4 ^ eLP) + 2 * cSign +
            lcpResetBoundCoef pLP cLP eLP + lcpResetBoundCoef pSign cSign eSign + 2500) *
            S ^ E_tot =
          2500 * S ^ E_tot +
            (2 * (cLP * 3 ^ eLP) + 2 * (cLP * 4 ^ eLP) + 2 * cSign +
              lcpResetBoundCoef pLP cLP eLP + lcpResetBoundCoef pSign cSign eSign) *
              S ^ E_tot := by
        ring
      rw [hsplit]
      omega
    · rw [hend_tot]
      refine Or.inl ⟨rfl, ?_⟩
      have hvec_eq : readVector st_final 0 N = (fun i : Fin N => t_zero.data i.val) := by
        funext i
        change t_zero.data (0 + i.val) = t_zero.data i.val
        rw [Nat.zero_add]
      rw [hvec_eq]
      exact hsol_zero

/-- **Uniform Ordered-Field RAM Compiler: LP Feasibility + Sign-Separating Price Oracle ⇒
Monotone LCP (`Theorem 6.1`)**. -/
theorem compileMonotoneLCPFromSignOracle_orderedField
    (pLP : Program) (cLP eLP : Nat)
    (pSign : Program) (cSign eSign : Nat)
    (hpLP : OrderedFieldLPFeasibilitySolver pLP cLP eLP)
    (hpSign : OrderedFieldMonotoneLCPSignOracleSolver pSign cSign eSign) :
    OrderedFieldMonotoneLCPSolver
      (compileMonotoneLCPFromSignOracle pLP cLP eLP pSign cSign eSign)
      (lcpStepCoef pLP cLP eLP pSign cSign eSign)
      (lcpStepExp eLP eSign) := by
  intro K _ _ _ N hN M q hM
  obtain ⟨k_tot, trace_tot, htr_tot, hk_tot, _, hout_tot⟩ :=
    compileMonotoneLCPFromSignOracle_trace (P := fun _ => True)
      pLP cLP eLP pSign cSign eSign M q
      trivial trivial trivial (fun _ _ => trivial) (fun _ => trivial)
      (fun _ => by
        obtain ⟨k₁, tr₁, htr₁, hk₁, hout₁⟩ :=
          hpLP K (N + N) N (by omega) hN (lcpLinearMatrix M) (lcpLinearRHS q)
        exact ⟨k₁, tr₁, htr₁, hk₁, fun _ _ => trivial,
          normalizedLPFeasibilityOutput_to_plain _ _ hout₁⟩)
      (fun hqneg hlin => by
        obtain ⟨k₂, tr₂, htr₂, hk₂, hout₂⟩ := hpSign K N hN M q hM hqneg hlin
        exact ⟨k₂, tr₂, htr₂, hk₂, fun _ _ => trivial, hout₂⟩)
      (fun σ _ => by
        obtain ⟨k₃, tr₃, htr₃, hk₃, hout₃⟩ :=
          hpLP K ((N + N) + N) N (by omega) hN
            (lcpSignRestrictedMatrix M σ) (lcpSignRestrictedRHS q σ)
        exact ⟨k₃, tr₃, htr₃, hk₃, fun _ _ => trivial,
          normalizedLPFeasibilityOutput_to_plain _ _ hout₃⟩)
  exact ⟨k_tot, trace_tot, htr_tot, hk_tot, hout_tot⟩

theorem stronglyPolynomialOrderedFieldMonotoneLCP_of_lpFeasibility_and_signOracle
    (hLP : StronglyPolynomialOrderedFieldLPFeasibility)
    (hSign : StronglyPolynomialOrderedFieldMonotoneLCPSignOracle) :
    StronglyPolynomialOrderedFieldMonotoneLCP := by
  obtain ⟨pLP, cLP, eLP, hpLP⟩ := hLP
  obtain ⟨pSign, cSign, eSign, hpSign⟩ := hSign
  exact ⟨compileMonotoneLCPFromSignOracle pLP cLP eLP pSign cSign eSign,
    lcpStepCoef pLP cLP eLP pSign cSign eSign,
    lcpStepExp eLP eSign,
    compileMonotoneLCPFromSignOracle_orderedField pLP cLP eLP pSign cSign eSign hpLP hpSign⟩

/-- **Uniform Real RAM Compiler: Real LP Feasibility + Real Sign-Separating Price Oracle ⇒
Real Monotone LCP (`Theorem 6.1` over `ℝ`)**. -/
theorem stronglyPolynomialRealMonotoneLCP_of_lpFeasibility_and_signOracle
    (hLP : StronglyPolynomialRealLPFeasibility)
    (hSign : StronglyPolynomialRealMonotoneLCPSignOracle) :
    StronglyPolynomialRealMonotoneLCP := by
  obtain ⟨pLP, cLP, eLP, hpLP⟩ := hLP
  obtain ⟨pSign, cSign, eSign, hpSign⟩ := hSign
  refine ⟨compileMonotoneLCPFromSignOracle pLP cLP eLP pSign cSign eSign,
    lcpStepCoef pLP cLP eLP pSign cSign eSign,
    lcpStepExp eLP eSign, ?_⟩
  intro N hN M q hM
  obtain ⟨k_tot, trace_tot, htr_tot, hk_tot, _, hout_tot⟩ :=
    compileMonotoneLCPFromSignOracle_trace (P := fun _ => True)
      pLP cLP eLP pSign cSign eSign M q
      trivial trivial trivial (fun _ _ => trivial) (fun _ => trivial)
      (fun _ => by
        obtain ⟨k₁, tr₁, htr₁, hk₁, hout₁⟩ :=
          hpLP (N + N) N (by omega) hN (lcpLinearMatrix M) (lcpLinearRHS q)
        exact ⟨k₁, tr₁, htr₁, hk₁, fun _ _ => trivial,
          normalizedLPFeasibilityOutput_to_plain _ _ hout₁⟩)
      (fun hqneg hlin => by
        obtain ⟨k₂, tr₂, htr₂, hk₂, hout₂⟩ := hpSign N hN M q hM hqneg hlin
        exact ⟨k₂, tr₂, htr₂, hk₂, fun _ _ => trivial, hout₂⟩)
      (fun σ _ => by
        obtain ⟨k₃, tr₃, htr₃, hk₃, hout₃⟩ :=
          hpLP ((N + N) + N) N (by omega) hN
            (lcpSignRestrictedMatrix M σ) (lcpSignRestrictedRHS q σ)
        exact ⟨k₃, tr₃, htr₃, hk₃, fun _ _ => trivial,
          normalizedLPFeasibilityOutput_to_plain _ _ hout₃⟩)
  exact ⟨k_tot, trace_tot, htr_tot, hk_tot, hout_tot⟩

/-- **Uniform Rational RAM Compiler with Polynomial Intermediate Bit-Size Bounds:
Rational LP Feasibility + Rational Sign-Separating Price Oracle ⇒ Rational Monotone LCP
(`Theorem 6.1` over `ℚ`)**. -/
theorem compileMonotoneLCPFromSignOracle_rational
    (pLP : Program) (cLP eLP bCLP bELP : Nat)
    (pSign : Program) (cSign eSign bCSign bESign : Nat)
    (hpLP : ∀ (m d : Nat), 0 < m → 0 < d →
      ∀ (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ),
        ∃ (k : Nat) (t : Fin (k + 1) → State ℚ),
          Trace pLP (start [m, d] (lpInput A b)) k t ∧
          k ≤ polyBound cLP eLP (m + d) ∧
          (∀ i, scalarBound (polyBound bCLP bELP (totalBits (lpInput A b))) (t i)) ∧
          LPFeasibilityOutput A b (t (Fin.last k)))
    (hpSign : ∀ (N : Nat), 0 < N →
      ∀ (M : Matrix (Fin N) (Fin N) ℚ) (q : Fin N → ℚ),
        IsMonotoneMatrix M →
        (∃ i : Fin N, q i < 0) →
        (∃ z₁ : Fin N → ℚ, MonotoneLCPLinearFeasible M q z₁) →
        ∃ (k : Nat) (t : Fin (k + 1) → State ℚ),
          Trace pSign (start [N] (lcpInput M q)) k t ∧
          k ≤ polyBound cSign eSign N ∧
          (∀ i, scalarBound (polyBound bCSign bESign (totalBits (lcpInput M q))) (t i)) ∧
          MonotoneLCPSignOracleOutput M q (t (Fin.last k))) :
    ∃ (outBC outBE : Nat),
      ∀ (N : Nat), 0 < N →
        ∀ (M : Matrix (Fin N) (Fin N) ℚ) (q : Fin N → ℚ),
          IsMonotoneMatrix M →
          ∃ (k : Nat) (t : Fin (k + 1) → State ℚ),
            Trace (compileMonotoneLCPFromSignOracle pLP cLP eLP pSign cSign eSign)
              (start [N] (lcpInput M q)) k t ∧
            k ≤ polyBound (lcpStepCoef pLP cLP eLP pSign cSign eSign) (lcpStepExp eLP eSign) N ∧
            (∀ i, scalarBound (polyBound outBC outBE (totalBits (lcpInput M q))) (t i)) ∧
            MonotoneLCPOutput M q (t (Fin.last k)) := by
  let outBC := bCLP * 9 ^ bELP + bCLP * 13 ^ bELP + bCSign + 4
  let outBE := max (bELP * 3) (max bESign 1)
  refine ⟨outBC, outBE, ?_⟩
  intro N hN M q hM
  let T := totalBits (lcpInput M q)
  let B := polyBound outBC outBE T
  have hpow_le (p : Nat) (hp : p ≤ outBE) : (T + 1) ^ p ≤ (T + 1) ^ outBE :=
    Nat.pow_le_pow_right (by omega : 1 ≤ T + 1) hp
  have he_lp3 : bELP * 3 ≤ outBE := le_max_left _ _
  have he_sign : bESign ≤ outBE := le_trans (le_max_left _ _) (le_max_right _ _)
  have he_1 : 1 ≤ outBE := le_trans (le_max_right _ _) (le_max_right _ _)
  have hT3_le : T + 3 ≤ B := by
    have h1 : T + 3 ≤ 4 * (T + 1) ^ 1 := by rw [pow_one]; omega
    have h2 : 4 * (T + 1) ^ 1 ≤ 4 * (T + 1) ^ outBE := Nat.mul_le_mul_left 4 (hpow_le 1 he_1)
    have h3 : 4 * (T + 1) ^ outBE ≤ outBC * (T + 1) ^ outBE :=
      Nat.mul_le_mul_right _ (by dsimp [outBC]; omega)
    exact h1.trans (h2.trans h3)
  have hB1_le :
      polyBound bCLP bELP (totalBits (lpInput (lcpLinearMatrix M) (lcpLinearRHS q))) ≤ B := by
    have h1 := (polyBound_mono (c := bCLP) (e := bELP)
      (totalBits_lcpLinear_le M q)).trans (polyBound_comp_le bCLP bELP 8 3 T)
    have h2 : (bCLP * 9 ^ bELP) * (T + 1) ^ (bELP * 3) ≤
        (bCLP * 9 ^ bELP) * (T + 1) ^ outBE :=
      Nat.mul_le_mul_left _ (hpow_le (bELP * 3) he_lp3)
    have h3 : (bCLP * 9 ^ bELP) * (T + 1) ^ outBE ≤ outBC * (T + 1) ^ outBE :=
      Nat.mul_le_mul_right _ (by dsimp [outBC]; omega)
    exact h1.trans (h2.trans h3)
  have hBSign_le : polyBound bCSign bESign T ≤ B := by
    have h1 : bCSign * (T + 1) ^ bESign ≤ bCSign * (T + 1) ^ outBE :=
      Nat.mul_le_mul_left bCSign (hpow_le bESign he_sign)
    have h2 : bCSign * (T + 1) ^ outBE ≤ outBC * (T + 1) ^ outBE :=
      Nat.mul_le_mul_right _ (by dsimp [outBC]; omega)
    exact h1.trans h2
  have hB3_le (σ : Fin N → Bool) :
      polyBound bCLP bELP
        (totalBits (lpInput (lcpSignRestrictedMatrix M σ) (lcpSignRestrictedRHS q σ))) ≤ B := by
    have h1 := (polyBound_mono (c := bCLP) (e := bELP)
      (totalBits_lcpSignRestricted_le M q σ)).trans (polyBound_comp_le bCLP bELP 12 3 T)
    have h2 : (bCLP * 13 ^ bELP) * (T + 1) ^ (bELP * 3) ≤
        (bCLP * 13 ^ bELP) * (T + 1) ^ outBE :=
      Nat.mul_le_mul_left _ (hpow_le (bELP * 3) he_lp3)
    have h3 : (bCLP * 13 ^ bELP) * (T + 1) ^ outBE ≤ outBC * (T + 1) ^ outBE :=
      Nat.mul_le_mul_right _ (by dsimp [outBC]; omega)
    exact h1.trans (h2.trans h3)
  exact compileMonotoneLCPFromSignOracle_trace
    (P := fun r => ratBits r ≤ B)
    pLP cLP eLP pSign cSign eSign M q
    (by rw [ratBits_zero]; omega)
    (by rw [ratBits_one]; omega)
    (by rw [ratBits_neg_one]; omega)
    (fun x hx => by simpa [ratBits_neg] using hx)
    (start_allData_ratBits (by omega : 3 ≤ B) ((Nat.le_add_right T 3).trans hT3_le))
    (fun _ => by
      obtain ⟨k₁, tr₁, htr₁, hk₁, hbits₁, hout₁⟩ :=
        hpLP (N + N) N (by omega) hN (lcpLinearMatrix M) (lcpLinearRHS q)
      exact ⟨k₁, tr₁, htr₁, hk₁, fun i j => (hbits₁ i j).trans hB1_le, hout₁⟩)
    (fun hqneg hlin => by
      obtain ⟨k₂, tr₂, htr₂, hk₂, hbits₂, hout₂⟩ := hpSign N hN M q hM hqneg hlin
      exact ⟨k₂, tr₂, htr₂, hk₂, fun i j => (hbits₂ i j).trans hBSign_le, hout₂⟩)
    (fun σ _ => by
      obtain ⟨k₃, tr₃, htr₃, hk₃, hbits₃, hout₃⟩ :=
        hpLP ((N + N) + N) N (by omega) hN
          (lcpSignRestrictedMatrix M σ) (lcpSignRestrictedRHS q σ)
      exact ⟨k₃, tr₃, htr₃, hk₃, fun i j => (hbits₃ i j).trans (hB3_le σ), hout₃⟩)

theorem stronglyPolynomialRationalMonotoneLCP_of_lpFeasibility_and_signOracle
    (hLP : StronglyPolynomialRationalLPFeasibility)
    (hSign : StronglyPolynomialRationalMonotoneLCPSignOracle) :
    StronglyPolynomialRationalMonotoneLCP := by
  obtain ⟨pLP, cLP, eLP, bCLP, bELP, hpLP⟩ := hLP
  obtain ⟨pSign, cSign, eSign, bCSign, bESign, hpSign⟩ := hSign
  obtain ⟨outBC, outBE, hout⟩ :=
    compileMonotoneLCPFromSignOracle_rational pLP cLP eLP bCLP bELP pSign cSign eSign
      bCSign bESign hpLP hpSign
  exact ⟨compileMonotoneLCPFromSignOracle pLP cLP eLP pSign cSign eSign,
    lcpStepCoef pLP cLP eLP pSign cSign eSign,
    lcpStepExp eLP eSign, outBC, outBE, hout⟩

/-- **Single-Program Uniform Compiler Preservation (`Theorem 6.1`)**:
`compileMonotoneLCPFromSignOracle` compiles single simultaneously ordered-field and
rational-bit-bounded `Program`s for LP Feasibility (`UniformSingleProgramLPFeasibility`) and
Monotone LCP sign separation (`UniformSingleProgramMonotoneLCPSignOracle`) into a single
simultaneously ordered-field and rational-bit-bounded `Program` solving Monotone LCP
(`UniformSingleProgramMonotoneLCP`). -/
theorem uniformSingleProgramMonotoneLCP_of_lpFeasibility_and_signOracle
    (hLP : UniformSingleProgramLPFeasibility)
    (hSign : UniformSingleProgramMonotoneLCPSignOracle) :
    UniformSingleProgramMonotoneLCP := by
  obtain ⟨pLP, cLP, eLP, bCLP, bELP, hpLPOrd, hpLPRat⟩ := hLP
  obtain ⟨pSign, cSign, eSign, bCSign, bESign, hpSignOrd, hpSignRat⟩ := hSign
  obtain ⟨outBC, outBE, hRatLCP⟩ :=
    compileMonotoneLCPFromSignOracle_rational pLP cLP eLP bCLP bELP pSign cSign eSign
      bCSign bESign hpLPRat hpSignRat
  exact ⟨compileMonotoneLCPFromSignOracle pLP cLP eLP pSign cSign eSign,
    lcpStepCoef pLP cLP eLP pSign cSign eSign,
    lcpStepExp eLP eSign, outBC, outBE,
    compileMonotoneLCPFromSignOracle_orderedField pLP cLP eLP pSign cSign eSign hpLPOrd hpSignOrd,
    hRatLCP⟩

end MonotoneLCPCompiler

end TruthMines.StronglyPolynomialConvexOptimization
