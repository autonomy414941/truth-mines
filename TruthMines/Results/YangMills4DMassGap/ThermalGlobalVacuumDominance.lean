/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.ContinuumBoxContraction
public import TruthMines.Results.YangMills4DMassGap.Statement

/-! # Global vacuum dominance for the reflected thermal pair

Section 6.4 of the continuum-clause calculation uses actual vacuum
trace mass rather than a uniform bound on the insertion operator.
The reflected fourth moment and the larger-delay pair control the
omitted rows. The lattice-to-transfer pairing identity is a separate
input; off-diagonal convergence alone does not supply it. -/

@[expose] public section

set_option autoImplicit false

open Filter Set ContinuousLinearMap
open scoped Topology InnerProductSpace NNReal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.PhysicalScaleLimit

namespace TruthMines.Results.YangMills4DMassGap

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The normalized trace of the complement of the designated eigenprojection. -/
def vacuumTraceRemainder (T : ThermalTransfer H) (p : ℕ) (i : T.Index) : ℝ :=
  1 - T.mass p i

theorem vacuumTraceRemainder_nonneg (T : ThermalTransfer H) {p : ℕ} (hp : 0 < p)
    (i : T.Index) : 0 ≤ vacuumTraceRemainder T p i :=
  sub_nonneg.mpr (T.mass_le_one hp i)

/-- The complement trace is exactly the sum over the other modes. -/
theorem vacuumTraceRemainder_hasSum (T : ThermalTransfer H) [DecidableEq T.Index]
    {p : ℕ} (hp : 0 < p) (i : T.Index) :
    HasSum (fun j => if j = i then 0 else T.mass p j) (vacuumTraceRemainder T p i) := by
  classical
  simpa [vacuumTraceRemainder] using hasSum_ite_sub_hasSum (T.hasSum_mass hp) i

theorem covariance_bound_of_vacuumTraceRemainder
    (T : ThermalTransfer H) {p w n : ℕ} (hw : 4*w < p) (hn : 2*w+2*n < p)
    {b : ℝ} (hb : 0 ≤ b) (i : T.Index)
    (hrest : ∀ j, j ≠ i → T.value j ≤ b*T.value i)
    (A : H →L[ℂ] H) :
    ‖T.covariance p w n A‖ ≤
      (vacuumTraceRemainder T p i + b^n) * ‖T.covariance p w 0 A‖ +
      Real.sqrt (Real.sqrt (vacuumTraceRemainder T p i * T.fourth p w A) *
        ‖T.covariance p w (2*n) A‖) := by
  let B := T.center p w A
  have hp : 0 < p := by omega
  have hx := T.selected_row_le (i := i) hn hb hrest B
  have hparallel := T.parallel_center_le (by omega : 2*w < p) A i
  have hdiagonal := le_hasSum (T.hasSum_diagonal_zero p w (by omega) B) i
    (fun j _ => T.diagonal_nonneg hp _ _ _ j)
  have hr : ‖T.row p w n B i‖ ≤
      (vacuumTraceRemainder T p i + b^n) * ‖T.covariance p w 0 A‖ := by
    rw [add_mul]
    exact hx.trans (add_le_add hparallel
      (mul_le_mul_of_nonneg_left hdiagonal (pow_nonneg hb _)))
  have hsplit := norm_add_le (T.row p w n B i) (T.pair p w n B-T.row p w n B i)
  rw [add_sub_cancel] at hsplit
  exact hsplit.trans (add_le_add hr (T.omitted_pair_le hw hn B i))

section Limit

variable {I J : Type*} {l : Filter I} [l.NeBot]
variable {G : I → Type*} [∀ i, NormedAddCommGroup (G i)]
  [∀ i, InnerProductSpace ℂ (G i)] [∀ i, CompleteSpace (G i)]

/-- With the true modal gap and actual vanishing normalized complementary
trace, bounded reflected fourth moments imply the physical connected
decay. No common bound on the insertion is present. -/
theorem pass_covariance_of_global_vacuum_dominance
    (T : ∀ i, ThermalTransfer (G i)) (p w n : I → ℕ)
    (v : ∀ i, (T i).Index) {a : I → ℝ} (ha : ∀ i, 0 < a i)
    (hP : Tendsto (fun i=>a i*p i) l atTop)
    (hw : ∃ B : ℝ, ∀ᶠ i in l, a i*w i≤B)
    {t Δ : ℝ} (ht : Tendsto (fun i=>a i*n i) l (𝓝 t))
    (hrest : ∀ᶠ i in l, ∀ j, j ≠ v i →
      (T i).value j ≤ Real.exp (-Δ*a i)*(T i).value (v i))
    (hVG : Tendsto (fun i=>vacuumTraceRemainder (T i) (p i) (v i)) l (𝓝 0))
    (A : ∀ i,G i→L[ℂ]G i)
    {D : ℝ} (hD : ∀ᶠ i in l, (T i).fourth (p i) (w i) (A i) ≤ D)
    {k : I → ℕ} (hk : ∀ᶠ i in l, 2*n i ≤ k i ∧ 2*w i+k i<p i)
    {c₀ c₁ c₂ : ℂ}
    (h₀ : Tendsto (fun i=>(T i).covariance (p i) (w i) 0 (A i)) l (𝓝 c₀))
    (h₁ : Tendsto (fun i=>(T i).covariance (p i) (w i) (n i) (A i)) l (𝓝 c₁))
    (h₂ : Tendsto (fun i=>(T i).covariance (p i) (w i) (k i) (A i)) l (𝓝 c₂)) :
    ‖c₁‖ ≤ ‖c₀‖ * Real.exp (-Δ*t) := by
  have hroom := ThermalTransfer.eventual_room ha hP hw ht
  have hprod : Tendsto (fun i=>vacuumTraceRemainder (T i) (p i) (v i) *
      (T i).fourth (p i) (w i) (A i)) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hVG.mul_const D) ?_ ?_
    · filter_upwards [hroom] with i hi
      exact mul_nonneg (vacuumTraceRemainder_nonneg _ (by omega) _) (norm_nonneg _)
    · filter_upwards [hroom,hD] with i hi hdi
      exact mul_le_mul_of_nonneg_left hdi (vacuumTraceRemainder_nonneg _ (by omega) _)
  have hb := Real.continuous_exp.continuousAt.tendsto.comp (ht.const_mul (-Δ))
  have hroot := (Real.continuous_sqrt.tendsto _).comp
    (((Real.continuous_sqrt.tendsto _).comp hprod).mul (h₀.norm.add h₂.norm))
  have hlim := ((hVG.add hb).mul h₀.norm).add hroot
  rw [zero_add,Real.sqrt_zero,zero_mul,Real.sqrt_zero,add_zero,mul_comm] at hlim
  apply le_of_tendsto_of_tendsto h₁.norm hlim
  filter_upwards [hroom,hrest,hk] with i hi hr hki
  have he : Real.exp (-Δ*a i)^(n i)=Real.exp (-Δ*(a i*n i)) := by rw [←Real.exp_nat_mul]; congr 1; ring
  have h := covariance_bound_of_vacuumTraceRemainder (T i) hi.1 hi.2
    (Real.exp_pos _).le (v i) hr (A i)
  rw [he] at h
  exact h.trans (add_le_add le_rfl (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    ((T i).pair_le_endpoints hki.1 hki.2 _) (Real.sqrt_nonneg _))))

open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

/-- The actual frozen OS time-gap predicate, under the physical modal gap,
VG and the explicit slab transfer realization and all-moment bounds. -/
theorem hasOSTimeMassGap_of_global_vacuum_dominance
    {Label : Type*} {F : Family Label} (hOS : ScalarOSTimeData F)
    (T : ∀ i, ThermalTransfer (G i)) (p : I → ℕ)
    (w : I → TestPolynomial Label → ℕ) (v : ∀ i,(T i).Index)
    (A : ∀ i, TestPolynomial Label → (G i →L[ℂ] G i))
    {a : I → ℝ} (ha : ∀ i, 0<a i) (ha₀ : Tendsto a l (𝓝 0))
    (hP : Tendsto (fun i=>a i*p i) l atTop)
    (hw : ∀ j,∃ B:ℝ,∀ᶠ i in l,a i*w i j≤B)
    {Δ : ℝ} (hrest : ∀ᶠ i in l, ∀ j, j≠v i →
      (T i).value j ≤ Real.exp (-Δ*a i)*(T i).value (v i))
    (hVG : Tendsto (fun i=>vacuumTraceRemainder (T i) (p i) (v i)) l (𝓝 0))
    (hD : ∀ j,∃ D:ℝ,∀ᶠ i in l,(T i).fourth (p i) (w i j) (A i j)≤D)
    (hconv : ∀ j (t : ℝ≥0),
      Tendsto (fun i=>(T i).covariance (p i) (w i j) ⌊(t:ℝ)/a i⌋₊ (A i j))
        l (𝓝 (connected (intrinsicT hOS) (intrinsicVacuum hOS)
          (FormDomain.quantize (schwingerForm F hOS.reflected) j) t))) :
    HasOSTimeMassGap hOS Δ := by
  intro u
  let q := FormDomain.quantize (schwingerForm F hOS.reflected)
  apply (vacuum_spectrum_iff_connected_decay (intrinsicT hOS u) (intrinsicT_isPositive hOS u)
    (intrinsicVacuum hOS) (intrinsicT_vacuum hOS u) (intrinsicVacuum_norm hOS) q
    (FormDomain.denseRange_quantize _) (Real.exp_pos _)).mpr
  intro j
  refine ⟨‖connected (intrinsicT hOS) (intrinsicVacuum hOS) (q j) 0‖, fun k=>?_⟩
  let t := k • u
  let n : I→ℕ := fun i=>⌊(t:ℝ)/a i⌋₊
  let r : I→ℕ := fun i=>⌊((t+t:ℝ≥0):ℝ)/a i⌋₊
  have ht : Tendsto (fun i=>a i*n i) l (𝓝 (t:ℝ)) :=
    latticeElapsed_tendsto ha t.property ha₀
  have ht₂ : Tendsto (fun i=>a i*r i) l (𝓝 ((t+t:ℝ≥0):ℝ)) :=
    latticeElapsed_tendsto ha (t+t).property ha₀
  have hk : ∀ᶠ i in l,2*n i≤r i ∧ 2*w i j+r i<p i := by
    filter_upwards [ThermalTransfer.eventual_room ha hP (hw j) ht₂] with i hi
    refine ⟨?_,by omega⟩
    dsimp only [n,r]
    rw [two_mul, NNReal.coe_add, add_div]
    apply Nat.le_floor
    rw [Nat.cast_add]
    have hle := Nat.floor_le (div_nonneg t.property (ha i).le)
    exact add_le_add hle hle
  have h₀ : Tendsto (fun i=>(T i).covariance (p i) (w i j) 0 (A i j))
      l (𝓝 (connected (intrinsicT hOS) (intrinsicVacuum hOS) (q j) 0)) := by
    simpa only [NNReal.coe_zero,zero_div,Nat.floor_zero] using hconv j 0
  obtain ⟨D,hDj⟩ := hD j
  have hc := pass_covariance_of_global_vacuum_dominance T p (fun i=>w i j) n v ha hP
    (hw j) ht hrest hVG (fun i=>A i j) hDj hk h₀ (hconv j t) (hconv j (t+t))
  have he : -Δ*(t:ℝ)=(k:ℝ)*(-Δ*(u:ℝ)) := by
    dsimp [t]
    simp [nsmul_eq_mul,mul_left_comm]
  rw [he,Real.exp_nat_mul,connected,
    time_semigroup_nsmul (intrinsicT hOS) (intrinsicT_zero hOS) (intrinsicT_add hOS) u k] at hc
  exact hc

end Limit
end
end TruthMines.Results.YangMills4DMassGap