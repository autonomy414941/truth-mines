module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TruthMines.Core.MeasureTheory.GaugeTheory.InfiniteLattice
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPhysicalTransfer

/-!
# Physical energy windows for the periodic four-dimensional Wilson law

The color number is N and the blocking depth is n. The interval endpoints grow as
c log(ℓ^n) + (51/121)c log n + O(1), with c = 11 N²/(12π²).
A distance j ℓ^n therefore corresponds to a bounded, strictly positive physical distance.
The statement concerns upper spectral control and local weight at these distances.
It leaves the infrared lower gap and continuum field identification open.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.YangMills4DPhysicalNoncollapse

open TruthMines.Core.MeasureTheory.GaugeTheory
open WilsonTransfer

noncomputable section

/-- For the plaquette cost 1 − Re Tr(U)/N, the slope is 11/(3π²) when N = 2. -/
def slope (N : ℕ) : ℝ := 11 * (N : ℝ) ^ 2 / (12 * Real.pi ^ 2)

/-- Adjacent depth intervals cover the entire weak-coupling ray. -/
def endpoint (N ℓ : ℕ) (B : ℝ) (n : ℕ) : ℝ :=
  let u := slope N * Real.log ℓ * n
  B + u + (51 / 121 : ℝ) * slope N * Real.log (1 + u / B)

/-- Both endpoints of a positive link must belong to the specified box. -/
def inBox (r : ℕ) (e : LinkZ4) : Prop :=
  (∀ i, |e.1 i| ≤ (r : ℤ)) ∧ (∀ i, |shiftSiteZ4 e.1 e.2 i| ≤ (r : ℤ))

/-- One bounded continuous local test, independent of the periods. -/
def LocalTest (N r : ℕ) (F : LinkField (SUN N) → ℝ) : Prop :=
  Continuous F ∧
  (∀ U, 0 ≤ F U ∧ F U ≤ 1) ∧
  (∀ U V, (∀ e, inBox r e → U e = V e) → F U = F V) ∧
  (∀ g U, F (gaugeTransformZ4 g U) = F U) ∧
  (∀ U, F (reflection U) = F U)

/-- Periodic reading on a time-first Wilson torus. -/
def extend {N : ℕ} {P : Fin 4 → ℕ} (U : GaugeConfig N P) : LinkField (SUN N) :=
  fun e => U ((fun i => (e.1 i : ZMod (P i))), e.2)

/-- Subtracting the two lags cancels all constant contributions. -/
def lagDifference (N m L T : ℕ) [NeZero L] [NeZero T] (β : ℝ)
    (F : LinkField (SUN N) → ℝ) : ℝ :=
  let P : Fin 4 → ℕ := fun i => if i = 0 then T else L
  haveI : ∀ i, NeZero (P i) := fun i => by
    dsimp [P]
    split <;> infer_instance
  wilsonExpectation N P β fun U =>
    F (extend U) *
      (F (translate (m : ℤ) (extend U)) - F (translate (2 * (m : ℤ)) (extend U)))

/-- Distinct non-vacuum eigenvalues of the original transfer, measured relative to its norm.
The dimensionless energy m log(‖A‖/λ) lies in the prescribed open interval. -/
def HasWindow (N k m L : ℕ) [NeZero L] (β lo hi : ℝ) : Prop :=
  let S : Fin 3 → ℕ := fun _ => L
  haveI : ∀ i, NeZero (S i) := fun _ => inferInstanceAs (NeZero L)
  let A := spatialPhysicalWilsonTransfer (S := S) (N := N) β
  0 < ‖A‖ ∧
    ∃ v : Fin k → ℝ, Function.Injective v ∧ ∀ i,
      Real.exp (-hi / (m : ℝ)) < v i ∧ v i < Real.exp (-lo / (m : ℝ)) ∧
      ∃ w : gaugeFixed (S := S) (N := N),
        ‖w‖ = 1 ∧ A w = ((‖A‖ * v i : ℝ) : ℂ) • w

/-- Uniform physical-scale non-collapse for the homogeneous SU(N) Wilson lattice.
The smallest aligned spatial side p ℓ^n has fixed physical length in the spacing
convention aₙ = κ⁻¹ℓ⁻ⁿ. Arbitrary spatial sides above the second bound are included.
The same local test works simultaneously at every admitted side and all T ≥ L. -/
def Claim.physicalNoncollapse : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ k : ℕ, 1 ≤ k → ∀ lo hi : ℝ, 0 < lo → lo < hi →
    ∃ (ℓ j p : ℕ) (B D ε : ℝ),
      3 ≤ ℓ ∧ Odd ℓ ∧ 10 ≤ j ∧ 4 * j < p ∧ 4 ∣ p ∧
      1 < B ∧ 0 < D ∧ 0 < ε ∧
      ∀ n : ℕ, 1 ≤ n → ∀ β : ℝ, endpoint N ℓ B n ≤ β →
        β ≤ endpoint N ℓ B (n + 1) →
        ∃ F : LinkField (SUN N) → ℝ, LocalTest N (j * ℓ ^ n / 10) F ∧
          ∀ (L : ℕ) [NeZero L], (p * ℓ ^ n ∣ L ∨ D * β * ((ℓ : ℝ) ^ n) ^ 4 ≤ L) →
            HasWindow N k (j * ℓ ^ n) L β lo hi ∧
            ∀ (T : ℕ) [NeZero T], L ≤ T → ε ≤ lagDifference N (j * ℓ ^ n) L T β F

end

end TruthMines.Results.YangMills4DPhysicalNoncollapse
