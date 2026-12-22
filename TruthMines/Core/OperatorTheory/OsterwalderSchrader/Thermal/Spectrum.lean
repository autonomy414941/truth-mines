module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Limit

/-!
# A physical vacuum spectral bound from thermal purity
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer

open scoped InnerProductSpace
open Filter
open scoped Topology NNReal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.PhysicalScaleLimit

variable {I J : Type*} {l : Filter I} [l.NeBot]
variable {G : I → Type*} [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℂ (G i)]
  [∀ i, CompleteSpace (G i)]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Physical vacuum spectral estimate from finite-period traces. The limit
is tested on a dense family of actual states of the given semigroup.
No norm decay of the approximating covariances is assumed. -/
theorem physical_gap_of_purity
    (U : ℝ≥0 → H →L[ℂ] H) (hU₀ : U 0 = 1)
    (hadd : ∀ s t, U (s + t) = U s * U t) (hpos : ∀ t, (U t).IsPositive)
    (Ω : H) (hunit : ‖Ω‖ = 1) (hinv : ∀ t, U t Ω = Ω)
    (q : J → H) (hq : DenseRange q)
    (T : ∀ i, ThermalTransfer (G i)) (p : I → ℕ) (w : I → J → ℕ)
    (A : ∀ i, J → (G i →L[ℂ] G i)) {a : I → ℝ} (ha : ∀ i, 0 < a i)
    (ha₀ : Tendsto a l (𝓝 0))
    (hP : Tendsto (fun i => a i * p i) l atTop)
    (hw : ∀ j, ∃ B : ℝ, ∀ᶠ i in l, a i * w i j ≤ B)
    {m : ℝ} (hm : 0 < m)
    (hd : ∀ᶠ i in l, (T i).defect (p i) ≤ Real.exp (-m * (a i * p i)))
    (hD : ∀ j, Tendsto
      (fun i => (T i).defect (p i) * (T i).fourth (p i) (w i j) (A i j)) l (𝓝 0))
    (hconv : ∀ j (t : ℝ≥0),
      Tendsto (fun i => (T i).covariance (p i) (w i j) ⌊(t : ℝ) / a i⌋₊ (A i j))
        l (𝓝 (connected U Ω (q j) t)))
    (u : ℝ≥0) :
    spectrum ℝ (vacuumRestriction (U u) Ω) ⊆ Set.Icc 0 (Real.exp (-m * (u : ℝ))) := by
  apply (vacuum_spectrum_iff_connected_decay (U u) (hpos u) Ω (hinv u) hunit q hq
    (Real.exp_pos _)).mpr
  intro j
  refine ⟨‖connected U Ω (q j) 0‖, fun k => ?_⟩
  let t := k • u
  let n : I → ℕ := fun i => ⌊(t : ℝ) / a i⌋₊
  have ht : Tendsto (fun i => a i * n i) l (𝓝 (t : ℝ)) :=
    latticeElapsed_tendsto ha t.property ha₀
  let r : I → ℕ := fun i => ⌊((t+t : ℝ≥0) : ℝ) / a i⌋₊
  have ht₂ : Tendsto (fun i => a i * r i) l (𝓝 ((t + t : ℝ≥0) : ℝ)) :=
    latticeElapsed_tendsto ha (t+t).property ha₀
  have hk : ∀ᶠ i in l, 2*n i ≤ r i ∧ 2*w i j + r i < p i := by
    filter_upwards [eventual_room ha hP (hw j) ht₂] with i hi
    refine ⟨?_, by omega⟩
    dsimp only [n, r]
    rw [two_mul, NNReal.coe_add, add_div]
    apply Nat.le_floor
    rw [Nat.cast_add]
    have hle := Nat.floor_le (div_nonneg t.property (ha i).le)
    exact add_le_add hle hle
  have h₀ : Tendsto (fun i => (T i).covariance (p i) (w i j) 0 (A i j))
      l (𝓝 (connected U Ω (q j) 0)) := by
    simpa only [NNReal.coe_zero, zero_div, Nat.floor_zero] using hconv j 0
  have h := pass_covariance T ha hm hP (hw j) ht hd (fun i => A i j) (hD j)
    hk h₀ (hconv j t) (hconv j (t+t))
  have exp_eq : -m * (t : ℝ) = (k : ℝ) * (-m * (u : ℝ)) := by
    dsimp [t]
    simp [nsmul_eq_mul, mul_left_comm]
  have pow_eq (k : ℕ) : U (k • u) = U u ^ k := by
    induction k with
    | zero => simpa using hU₀
    | succ k ih => rw [succ_nsmul', hadd, ih, pow_succ']
  rw [exp_eq, Real.exp_nat_mul, connected, show U t = _ from pow_eq k] at h
  exact h

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer

