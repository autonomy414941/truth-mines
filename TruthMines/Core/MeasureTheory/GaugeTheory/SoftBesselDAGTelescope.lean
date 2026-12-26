module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux.Twist
public import TruthMines.Core.MeasureTheory.GaugeTheory.InfiniteLattice
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPeriodicTransferSpectrum

/-!
# Machine-Verified Foundations for the Soft Bessel-DAG `2:1` Multiscale RG Telescope

Formalizes and kernel-verifies the four algebraic, combinatorial, spectral, and Hilbert-space
pillars underlying `W8-200(a,b)` and `W8-201(a)` on the 4D `SU(2)` / `SU(N)` Wilson lattice:

1. **All-Period Cut-Cylinder Spectral $\chi^2$ Bound on Genuine 4D `SU(N)` `partitionFunction`**:
   - `partitionFunction_update_three_mul_sq_le_cube`:
     `Z_N(L[μ := 3 * b]; β)^2 ≤ Z_N(L[μ := 2 * b]; β)^3` for every `N`, `L`, `μ`, `b ≥ 1`, `β ≥ 0`.
   - `partitionFunction_cutCylinder_chiSq_le_exp_doublingLog`:
     `Z_b * Z_{3b} / Z_{2b}^2 - 1 ≤ exp(log Z_b - (1/2) * log Z_{2b}) - 1`.
2. **Shrinkage-Free 4D 16-Orthant Centered Symmetric Stencil Closure (`W8-201(a).2`)**:
   - `interiorCone_16orthant_time_closure`: every site visited along any 16-orthant centered paired
     walk (arbitrary offset `η : Fin 4 → ℤ` with `|η α| ≤ 1` and axis order) for an edge in the
     coarse interior slab `I_j = [1, s - 1]` stays strictly inside `I_{j-1} = [1, 2 * s - 1]`.
3. **Universal-Cover ’t Hooft `ℤ₂` 1-Cochain Coboundary & `2:1` Coarse Seam Descent (`W8-200(a)`)**:
   - `coverSeamSign_timeSite_coboundary`: shifting `x ↦ timeSite L0 x` changes the universal-cover
     link 1-cochain `coverSeamSign L0 L1` by the coboundary of `coverSiteGaugeSign L1`.
   - `walkTransport_timeSite_liftTwisted`: shifting any signed lattice walk on `ℤ⁴` by `+L0 e_0`
     multiplies its `SU(2)` parallel transport in `liftTwistedField` by the walk-independent
     endpoint central flip `CenterFlux.flip (τ(x) ^^ τ(walkEndZ4 x w))`.
   - `coverSiteGaugeSign_two_mul_coarse_descent`: under `2:1` coarsening `(2 * L0, 2 * L1)`, the
     endpoint sign product on `(2 • yc, 2 • shiftSiteZ4 yc μ)` equals the coarse seam indicator
     `decide (μ = 1 ∧ yc 1 % L1 = L1 - 1)` with zero seam-straddling error.
4. **Multiscale Orthogonal Projection Telescope & $\chi^2$-Budget Conservation (`W8-201(a).3`)**:
   - `orthogonal_chain_inner_telescope` and `orthogonal_chain_norm_sq_conservation` for any nested
     chain of self-adjoint projections `P_0 = id ≥ P_1 ≥ ⋯ ≥ P_K` on a real inner product space.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Set Finset Filter Topology InnerProductSpace
open scoped BigOperators RealInnerProductSpace
open WilsonTransfer

/-! ## Section 1: All-Period Cut-Cylinder Spectral $\chi^2$ Bound on 4D `SU(N)` `partitionFunction` -/

/-- Finite-sum $\ell^3$–$\ell^2$ power inequality `(∑ c_j^3)^2 ≤ (∑ c_j^2)^3` for `c_j ≥ 0`, proved
purely algebraically via a polynomial sum-of-squares identity without square roots. -/
theorem sum_cube_sq_le_sum_sq_cube {ι : Type*} (F : Finset ι) (c : ι → ℝ)
    (hc : ∀ j ∈ F, 0 ≤ c j) :
    (∑ j ∈ F, (c j) ^ 3) ^ 2 ≤ (∑ j ∈ F, (c j) ^ 2) ^ 3 := by
  induction F using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    simp only [Finset.sum_cons]
    have ha : 0 ≤ c a := hc a (Finset.mem_cons_self a s)
    have hs : ∀ j ∈ s, 0 ≤ c j := fun j hj => hc j (Finset.mem_cons.mpr (Or.inr hj))
    have hih := ih hs
    set S2 := ∑ j ∈ s, (c j) ^ 2
    set S3 := ∑ j ∈ s, (c j) ^ 3
    have hS2 : 0 ≤ S2 := Finset.sum_nonneg fun j _ => sq_nonneg (c j)
    have hS3 : 0 ≤ S3 := Finset.sum_nonneg fun j hj => pow_nonneg (hs j hj) 3
    by_cases hS2_zero : S2 = 0
    · have hS3_sq : S3 ^ 2 ≤ 0 := by linarith [show S2 ^ 3 = 0 by rw [hS2_zero]; ring]
      have hS3_zero : S3 = 0 := sq_eq_zero_iff.mp (le_antisymm hS3_sq (sq_nonneg S3))
      rw [hS2_zero, hS3_zero]
      linarith
    · have hS2_pos : 0 < S2 := lt_of_le_of_ne hS2 (Ne.symm hS2_zero)
      have hpoly : S2 * (((c a) ^ 2 + S2) ^ 3 - ((c a) ^ 3 + S3) ^ 2) =
          (S2 + (c a) ^ 2) * (S2 ^ 3 - S3 ^ 2) +
            (c a) ^ 2 * (S3 - S2 * (c a)) ^ 2 +
            2 * S2 ^ 2 * (c a) ^ 2 * (S2 + (c a) ^ 2) := by ring
      have hnn : 0 ≤ S2 * (((c a) ^ 2 + S2) ^ 3 - ((c a) ^ 3 + S3) ^ 2) := by
        rw [hpoly]
        have h1 : 0 ≤ (S2 + (c a) ^ 2) * (S2 ^ 3 - S3 ^ 2) :=
          mul_nonneg (by positivity) (by linarith)
        have h2 : 0 ≤ (c a) ^ 2 * (S3 - S2 * (c a)) ^ 2 := by positivity
        have h3 : 0 ≤ 2 * S2 ^ 2 * (c a) ^ 2 * (S2 + (c a) ^ 2) := by positivity
        linarith
      have hdiff : 0 ≤ ((c a) ^ 2 + S2) ^ 3 - ((c a) ^ 3 + S3) ^ 2 :=
        nonneg_of_mul_nonneg_right hnn hS2_pos
      linarith

private instance instNeZeroFinConsLocal {m : ℕ} [hm : NeZero m]
    {S : Fin 3 → ℕ} [hS : ∀ j, NeZero (S j)] (i : Fin 4) :
    NeZero ((Fin.cons m S : Fin 4 → ℕ) i) :=
  Fin.cases hm hS i

private instance instNeZeroUpdateLocal (L : Fin 4 → ℕ) [hL : ∀ ν, NeZero (L ν)]
    (μ : Fin 4) (m : ℕ) [NeZero m] (ν : Fin 4) :
    NeZero (Function.update L μ m ν) := by
  by_cases h : ν = μ
  · subst h; rw [Function.update_self]; infer_instance
  · rw [Function.update_of_ne h]; exact hL ν

private instance instNeZeroCompPermLocal (L : Fin 4 → ℕ) [hL : ∀ μ, NeZero (L μ)]
    (σ : Equiv.Perm (Fin 4)) (i : Fin 4) : NeZero ((L ∘ σ) i) :=
  hL (σ i)

/-- Universal periodic tripling-vs-doubling inequality
`Z_N(L[μ := 3 * b]; β)^2 ≤ Z_N(L[μ := 2 * b]; β)^3` for every `b ≥ 1` and `β ≥ 0`. -/
theorem partitionFunction_update_three_mul_sq_le_cube
    (N : ℕ) (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    (μ : Fin 4) (b : ℕ) [NeZero b] {β : ℝ} (hβ : 0 ≤ β) :
    (partitionFunction N (Function.update L μ (3 * b)) β) ^ 2 ≤
      (partitionFunction N (Function.update L μ (2 * b)) β) ^ 3 := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 μ
  let S : Fin 3 → ℕ := fun j => (L ∘ σ) j.succ
  have _ : ∀ j, NeZero (S j) := fun j => inferInstance
  obtain ⟨ι, _, lam, hlam_nn, _, hsum⟩ :=
    exists_hilbertBasis_eigenvalues_spatialPhysicalWilsonTransfer N S hβ
  have hZ_eq : ∀ (m : ℕ) [NeZero m],
      partitionFunction N (Fin.cons m S) β = partitionFunction N (Function.update L μ m) β := by
    intro m _
    have hdim_eq : Fin.cons m S = (Function.update L μ m) ∘ σ := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · change m = Function.update L μ m (Equiv.swap 0 μ 0)
        rw [Equiv.swap_apply_left, Function.update_self]
      · change L (Equiv.swap 0 μ j.succ) = Function.update L μ m (Equiv.swap 0 μ j.succ)
        have hne0 : j.succ ≠ (0 : Fin 4) := Fin.succ_ne_zero j
        have hswap_ne : Equiv.swap 0 μ j.succ ≠ μ := by
          intro heq
          exact hne0 ((Equiv.swap 0 μ).injective (heq.trans (Equiv.swap_apply_left 0 μ).symm))
        rw [Function.update_of_ne hswap_ne]
    calc partitionFunction N (Fin.cons m S) β
        = partitionFunction N ((Function.update L μ m) ∘ σ) β := by
            congr 1
      _ = partitionFunction N (Function.update L μ m) β :=
            partitionFunction_comp_perm N σ (Function.update L μ m) β
  have h2 : HasSum (fun j => ((lam j) ^ b) ^ 2)
      (partitionFunction N (Function.update L μ (2 * b)) β) := by
    rw [← hZ_eq (2 * b)]
    convert hsum (2 * b) using 1
    funext j; rw [← pow_mul, mul_comm]
  have h3 : HasSum (fun j => ((lam j) ^ b) ^ 3)
      (partitionFunction N (Function.update L μ (3 * b)) β) := by
    rw [← hZ_eq (3 * b)]
    convert hsum (3 * b) using 1
    funext j; rw [← pow_mul, mul_comm]
  have hfin : ∀ F : Finset ι,
      (∑ j ∈ F, ((lam j) ^ b) ^ 3) ^ 2 ≤ (∑ j ∈ F, ((lam j) ^ b) ^ 2) ^ 3 :=
    fun F => sum_cube_sq_le_sum_sq_cube F (fun j => (lam j) ^ b)
      (fun j _ => pow_nonneg (hlam_nn j) b)
  exact le_of_tendsto_of_tendsto (h3.pow 2) (h2.pow 3) (Eventually.of_forall hfin)

/-- Exact cut-cylinder $\chi^2$-divergence bound on 4D `SU(N)` `partitionFunction` (`W8-201(a).1` /
`one-shape-exit.md`): `(Z_b * Z_{3b}) / Z_{2b}^2 - 1 ≤ exp(log Z_b - (1/2) * log Z_{2b}) - 1`. -/
theorem partitionFunction_cutCylinder_chiSq_le_exp_doublingLog
    (N : ℕ) (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    (μ : Fin 4) (b : ℕ) [NeZero b] {β : ℝ} (hβ : 0 ≤ β) :
    (partitionFunction N (Function.update L μ b) β *
        partitionFunction N (Function.update L μ (3 * b)) β) /
      (partitionFunction N (Function.update L μ (2 * b)) β) ^ 2 - 1 ≤
    Real.exp (Real.log (partitionFunction N (Function.update L μ b) β) -
      (1 / 2 : ℝ) * Real.log (partitionFunction N (Function.update L μ (2 * b)) β)) - 1 := by
  set Z1 := partitionFunction N (Function.update L μ b) β
  set Z2 := partitionFunction N (Function.update L μ (2 * b)) β
  set Z3 := partitionFunction N (Function.update L μ (3 * b)) β
  have hZ1_pos : 0 < Z1 := partitionFunction_pos N (Function.update L μ b) β
  have hZ2_pos : 0 < Z2 := partitionFunction_pos N (Function.update L μ (2 * b)) β
  have h32 : Z3 ^ 2 ≤ Z2 ^ 3 := partitionFunction_update_three_mul_sq_le_cube N L μ b hβ
  have hsqrt_pos : 0 < Real.sqrt Z2 := Real.sqrt_pos.mpr hZ2_pos
  have hZ3_le : Z3 ≤ Z2 * Real.sqrt Z2 := by
    have hsq : (Z2 * Real.sqrt Z2) ^ 2 = Z2 ^ 3 := by
      calc (Z2 * Real.sqrt Z2) ^ 2 = Z2 ^ 2 * (Real.sqrt Z2) ^ 2 := by ring
        _ = Z2 ^ 2 * Z2 := by rw [Real.sq_sqrt (le_of_lt hZ2_pos)]
        _ = Z2 ^ 3 := by ring
    have h32' : Z3 ^ 2 ≤ (Z2 * Real.sqrt Z2) ^ 2 := by linarith
    exact le_of_sq_le_sq h32' (by positivity)
  have hsqrt_exp : Real.exp ((1 / 2 : ℝ) * Real.log Z2) = Real.sqrt Z2 := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hZ2_pos]
    congr 1; ring
  have hexp : Real.exp (Real.log Z1 - (1 / 2 : ℝ) * Real.log Z2) = Z1 / Real.sqrt Z2 := by
    rw [Real.exp_sub, Real.exp_log hZ1_pos, hsqrt_exp]
  rw [hexp]
  have hdiv : Z1 * Z3 / Z2 ^ 2 ≤ Z1 / Real.sqrt Z2 := by
    rw [div_le_div_iff₀ (by positivity) hsqrt_pos]
    have hmul : Z1 * Z3 * Real.sqrt Z2 ≤ Z1 * (Z2 * Real.sqrt Z2) * Real.sqrt Z2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hZ3_le (le_of_lt hZ1_pos))
        (le_of_lt hsqrt_pos)
    have hrhs : Z1 * (Z2 * Real.sqrt Z2) * Real.sqrt Z2 = Z1 * Z2 ^ 2 := by
      calc Z1 * (Z2 * Real.sqrt Z2) * Real.sqrt Z2
          = Z1 * Z2 * (Real.sqrt Z2 ^ 2) := by ring
        _ = Z1 * Z2 * Z2 := by rw [Real.sq_sqrt (le_of_lt hZ2_pos)]
        _ = Z1 * Z2 ^ 2 := by ring
    linarith
  linarith

/-! ## Section 2: Shrinkage-Free 4D 16-Orthant Centered Symmetric Stencil Closure (`W8-201(a).2`) -/

/-- Displace site `x : SiteZ4` along axis `α : Fin 4` by integer offset `d : ℤ`. -/
def shiftAxisZ4 (x : SiteZ4) (α : Fin 4) (d : ℤ) : SiteZ4 :=
  Function.update x α (x α + d)

/-- Partial displacement after executing an ordered list of distinct axis shifts `axes` with
offset vector `η : Fin 4 → ℤ`. -/
def accessFold (x : SiteZ4) (η : Fin 4 → ℤ) : List (Fin 4) → SiteZ4
  | [] => x
  | α :: rest => accessFold (shiftAxisZ4 x α (η α)) η rest

theorem accessFold_coord_not_mem (x : SiteZ4) (η : Fin 4 → ℤ) (μ : Fin 4) :
    ∀ (l : List (Fin 4)), μ ∉ l → accessFold x η l μ = x μ
  | [], _ => rfl
  | α :: rest, hnot => by
    have hne : μ ≠ α := fun h => hnot (List.mem_cons.mpr (Or.inl h))
    have hrest : μ ∉ rest := fun h => hnot (List.mem_cons.mpr (Or.inr h))
    rw [accessFold, accessFold_coord_not_mem _ _ _ rest hrest]
    simp [shiftAxisZ4, Function.update_of_ne hne]

theorem accessFold_coord_nodup_bounds (x : SiteZ4) (η : Fin 4 → ℤ) (μ : Fin 4)
    (hη : -1 ≤ η μ ∧ η μ ≤ 1) :
    ∀ (l : List (Fin 4)), l.Nodup →
      x μ - 1 ≤ accessFold x η l μ ∧ accessFold x η l μ ≤ x μ + 1
  | [], _ => by simp [accessFold]
  | α :: rest, hnd => by
    rw [List.nodup_cons] at hnd
    by_cases hα : μ = α
    · subst hα
      rw [accessFold, accessFold_coord_not_mem _ _ _ rest hnd.1]
      simp only [shiftAxisZ4, Function.update_self]
      omega
    · have ih := accessFold_coord_nodup_bounds (shiftAxisZ4 x α (η α)) η μ hη rest hnd.2
      simpa [accessFold, shiftAxisZ4, Function.update_of_ne hα] using ih

/-- Shrinkage-free 4D 16-orthant interior-cone closure (`Theorem W8-201(a).2`):
for any coarse time endpoints `a, b` inside `I_j = [1, s - 1]` (`a = b` for spatial coarse edges,
`b = a + 1` for temporal coarse edges), every prefix `l` (`l.Nodup`) of any access order with
offsets `|η_0| ≤ 1` at any intermediate core point `2 * a ≤ x_0 ≤ 2 * b` keeps the level-`(j-1)`
time coordinate inside `I_{j-1} = [1, 2 * s - 1]`. -/
theorem interiorCone_16orthant_time_closure
    {s a b : ℤ} (ha : 1 ≤ a) (hb : b ≤ s - 1)
    (x : SiteZ4) (hx : 2 * a ≤ x 0 ∧ x 0 ≤ 2 * b)
    (η : Fin 4 → ℤ) (hη0 : -1 ≤ η 0 ∧ η 0 ≤ 1)
    (l : List (Fin 4)) (hl : l.Nodup) :
    1 ≤ accessFold x η l 0 ∧ accessFold x η l 0 ≤ 2 * s - 1 := by
  have h := accessFold_coord_nodup_bounds x η 0 hη0 l hl
  omega

/-! ## Section 3: Universal-Cover ’t Hooft `ℤ₂` 1-Cochain & `2:1` Coarse Seam Descent (`W8-200(a)`) -/

/-- Universal-cover central `ℤ₂` 1-cochain `s(x, μ; L0, L1)` for the `(0, 1)` ’t Hooft twist on
`ℤ⁴`, taking values in `Bool` (`true` corresponds to `-I ∈ Z(SU(2))` via `CenterFlux.flip`). -/
def coverSeamSign (L0 L1 : ℤ) (e : LinkZ4) : Bool :=
  decide (e.2 = 1 ∧ e.1 1 % L1 = L1 - 1) && decide ((e.1 0 / L0) % 2 ≠ 0)

/-- Site `0`-cochain `τ(x; L1) = (-1)^{⌊x_1 / L_1⌋}` in `Bool` representation. -/
def coverSiteGaugeSign (L1 : ℤ) (x : SiteZ4) : Bool :=
  decide ((x 1 / L1) % 2 ≠ 0)

private theorem ediv_add_one_parity (y L : ℤ) (hL : 0 < L) :
    (decide (((y + 1) / L) % 2 ≠ 0)) =
      (xor (decide ((y / L) % 2 ≠ 0)) (decide (y % L = L - 1))) := by
  have hdiv_mod : L * (y / L) + y % L = y := Int.mul_ediv_add_emod y L
  have hmod_nn : 0 ≤ y % L := Int.emod_nonneg y (ne_of_gt hL)
  have hmod_lt : y % L < L := Int.emod_lt_of_pos y hL
  by_cases hlast : y % L = L - 1
  · have hy1 : y + 1 = (y / L + 1) * L := by
      calc y + 1 = L * (y / L) + y % L + 1 := by rw [hdiv_mod]
        _ = L * (y / L) + (L - 1) + 1 := by rw [hlast]
        _ = (y / L + 1) * L := by ring
    have hq : (y + 1) / L = y / L + 1 := by
      rw [hy1, Int.mul_ediv_cancel _ (ne_of_gt hL)]
    rw [hq, decide_eq_true hlast]
    by_cases hp : (y / L) % 2 = 0
    · have hp1 : (y / L + 1) % 2 ≠ 0 := by omega
      simp [hp, hp1]
    · have hp1 : (y / L + 1) % 2 = 0 := by omega
      simp [hp, hp1]
  · have hlt' : y % L + 1 < L := by omega
    have hy1 : y + 1 = (y % L + 1) + (y / L) * L := by
      calc y + 1 = L * (y / L) + y % L + 1 := by rw [hdiv_mod]
        _ = (y % L + 1) + (y / L) * L := by ring
    have hq : (y + 1) / L = y / L := by
      rw [hy1, Int.add_mul_ediv_right _ _ (ne_of_gt hL),
        Int.ediv_eq_zero_of_lt (by omega) hlt', zero_add]
    rw [hq, decide_eq_false hlast]
    simp

/-- Period-translation coboundary law (`Theorem W8-200(a)` + `casimir-remainder.md`):
translating `x` by `+L0 e_0` (`timeSite L0 x`) shifts `coverSeamSign L0 L1` by the exact site
coboundary `coverSiteGaugeSign L1 x ^^ coverSiteGaugeSign L1 (shiftSiteZ4 x μ)`. -/
theorem coverSeamSign_timeSite_coboundary {L0 L1 : ℤ} (hL0 : 0 < L0) (hL1 : 0 < L1)
    (x : SiteZ4) (μ : Fin 4) :
    coverSeamSign L0 L1 (timeSite L0 x, μ) =
      ((coverSeamSign L0 L1 (x, μ) ^^ coverSiteGaugeSign L1 x) ^^
        coverSiteGaugeSign L1 (shiftSiteZ4 x μ)) := by
  have hx0 : timeSite L0 x 0 = x 0 + L0 := by simp [timeSite]
  have hx1 : timeSite L0 x 1 = x 1 := by simp [timeSite]
  have hq0 : (x 0 + L0) / L0 = x 0 / L0 + 1 := by
    have : x 0 + L0 = x 0 + 1 * L0 := by ring
    rw [this, Int.add_mul_ediv_right _ _ (ne_of_gt hL0)]
  by_cases hμ : μ = 1
  · subst hμ
    have hshift1 : shiftSiteZ4 x 1 1 = x 1 + 1 := by simp [shiftSiteZ4]
    unfold coverSeamSign coverSiteGaugeSign
    simp only [hx0, hx1, hq0, hshift1, ediv_add_one_parity (x 1) L1 hL1]
    by_cases hseam : x 1 % L1 = L1 - 1
    · by_cases hp0 : (x 0 / L0) % 2 = 0
      · have hp0' : (x 0 / L0 + 1) % 2 ≠ 0 := by omega
        cases hb1 : decide ((x 1 / L1) % 2 ≠ 0) <;> simp [hseam, hp0, hp0']
      · have hp0' : (x 0 / L0 + 1) % 2 = 0 := by omega
        cases hb1 : decide ((x 1 / L1) % 2 ≠ 0) <;> simp [hseam, hp0, hp0']
    · simp [hseam]
  · have hshift1 : shiftSiteZ4 x μ 1 = x 1 := by
      have h1ne : (1 : Fin 4) ≠ μ := fun h => hμ h.symm
      simp [shiftSiteZ4, Function.update_of_ne h1ne]
    unfold coverSeamSign coverSiteGaugeSign
    simp [hμ, hshift1]

/-- Signed lattice step `(μ, forward)` on `ℤ⁴`: `true` steps `+e_μ`, `false` steps `-e_μ`. -/
def stepSiteZ4 (x : SiteZ4) (st : Fin 4 × Bool) : SiteZ4 :=
  if st.2 then shiftSiteZ4 x st.1 else shiftAxisZ4 x st.1 (-1)

/-- Final endpoint of a signed lattice walk `w : List (Fin 4 × Bool)` starting at `x`. -/
def walkEndZ4 (x : SiteZ4) : List (Fin 4 × Bool) → SiteZ4
  | [] => x
  | st :: rest => walkEndZ4 (stepSiteZ4 x st) rest

/-- Single signed link traversal in a `LinkField G` (`U(x, μ)` forward, `U(x - e_μ, μ)⁻¹` back). -/
def stepTransport {G : Type*} [Group G] (U : LinkField G) (x : SiteZ4) (st : Fin 4 × Bool) : G :=
  if st.2 then U (x, st.1) else (U (shiftAxisZ4 x st.1 (-1), st.1))⁻¹

/-- Ordered parallel transport along a signed walk `w : List (Fin 4 × Bool)` on `ℤ⁴`. -/
def walkTransportZ4 {G : Type*} [Group G] (U : LinkField G) (x : SiteZ4) :
    List (Fin 4 × Bool) → G
  | [] => 1
  | st :: rest => stepTransport U x st * walkTransportZ4 U (stepSiteZ4 x st) rest

/-- Universal-cover twisted `SU(2)` lift `U_lift^-(e) = flip (coverSeamSign L0 L1 e) (U_per e)`
for a periodic base field `U_per : LinkField (SUN 2)` invariant under `timeSite L0`. -/
def liftTwistedField (L0 L1 : ℤ) (U_per : LinkField (SUN 2)) : LinkField (SUN 2) :=
  fun e => CenterFlux.flip (coverSeamSign L0 L1 e) (U_per e)

private theorem shiftSiteZ4_timeSite_comm (L0 : ℤ) (x : SiteZ4) (μ : Fin 4) :
    shiftSiteZ4 (timeSite L0 x) μ = timeSite L0 (shiftSiteZ4 x μ) := by
  ext ν
  by_cases h0 : ν = 0 <;> by_cases hμ : ν = μ
  · subst h0; subst hμ; simp [shiftSiteZ4, timeSite]; ring
  · subst h0; simp [shiftSiteZ4, timeSite, Function.update_of_ne hμ]
  · subst hμ; simp [shiftSiteZ4, timeSite, Function.update_of_ne h0]
  · simp [shiftSiteZ4, timeSite, Function.update_of_ne h0, Function.update_of_ne hμ]

theorem timeSite_shiftAxisZ4_neg_one (L0 : ℤ) (x : SiteZ4) (μ : Fin 4) :
    shiftAxisZ4 (timeSite L0 x) μ (-1) = timeSite L0 (shiftAxisZ4 x μ (-1)) := by
  ext ν
  by_cases h0 : ν = 0 <;> by_cases hμ : ν = μ
  · subst h0; subst hμ; simp [shiftAxisZ4, timeSite]; ring
  · subst h0; simp [shiftAxisZ4, timeSite, Function.update_of_ne hμ]
  · subst hμ; simp [shiftAxisZ4, timeSite, Function.update_of_ne h0]
  · simp [shiftAxisZ4, timeSite, Function.update_of_ne h0, Function.update_of_ne hμ]

theorem timeSite_stepSiteZ4 (L0 : ℤ) (x : SiteZ4) (st : Fin 4 × Bool) :
    stepSiteZ4 (timeSite L0 x) st = timeSite L0 (stepSiteZ4 x st) := by
  rcases st with ⟨μ, (_ | _)⟩
  · simp [stepSiteZ4, timeSite_shiftAxisZ4_neg_one]
  · simp [stepSiteZ4, shiftSiteZ4_timeSite_comm]

theorem timeSite_walkEndZ4 (L0 : ℤ) (x : SiteZ4) :
    ∀ (w : List (Fin 4 × Bool)), walkEndZ4 (timeSite L0 x) w = timeSite L0 (walkEndZ4 x w)
  | [] => rfl
  | st :: rest => by
    simp only [walkEndZ4, timeSite_stepSiteZ4]
    exact timeSite_walkEndZ4 L0 (stepSiteZ4 x st) rest

theorem shiftSiteZ4_shiftAxisZ4_neg_one (x : SiteZ4) (μ : Fin 4) :
    shiftSiteZ4 (shiftAxisZ4 x μ (-1)) μ = x := by
  ext ν
  by_cases h : ν = μ
  · subst h; simp [shiftSiteZ4, shiftAxisZ4]
  · simp [shiftSiteZ4, shiftAxisZ4, Function.update_of_ne h]

/-- Walk-independent endpoint sign telescoping on `SUN 2` (`Theorem W8-200(a)`):
for ANY `timeSite L0`-periodic base field `U_per` and ANY signed walk `w` on `ℤ⁴` (including every
16-orthant access-core-return path of `Ψ^sym16`), translating the walk by `+L0 e_0` multiplies its
twisted `SU(2)` parallel transport by the purely endpoint-dependent central flip
`CenterFlux.flip (τ(x) ^^ τ(walkEndZ4 x w))`. -/
theorem walkTransport_timeSite_liftTwisted
    {L0 L1 : ℤ} (hL0 : 0 < L0) (hL1 : 0 < L1)
    (U_per : LinkField (SUN 2))
    (hper : ∀ e : LinkZ4, U_per (timeSite L0 e.1, e.2) = U_per e) :
    ∀ (x : SiteZ4) (w : List (Fin 4 × Bool)),
      walkTransportZ4 (liftTwistedField L0 L1 U_per) (timeSite L0 x) w =
        CenterFlux.flip
          (coverSiteGaugeSign L1 x ^^ coverSiteGaugeSign L1 (walkEndZ4 x w))
          (walkTransportZ4 (liftTwistedField L0 L1 U_per) x w)
  | x, [] => by simp [walkTransportZ4, walkEndZ4]
  | x, st :: rest => by
    have ih := walkTransport_timeSite_liftTwisted hL0 hL1 U_per hper (stepSiteZ4 x st) rest
    rw [walkTransportZ4, timeSite_stepSiteZ4, ih]
    have hstep : stepTransport (liftTwistedField L0 L1 U_per) (timeSite L0 x) st =
        CenterFlux.flip
          (coverSiteGaugeSign L1 x ^^ coverSiteGaugeSign L1 (stepSiteZ4 x st))
          (stepTransport (liftTwistedField L0 L1 U_per) x st) := by
      rcases st with ⟨μ, dir⟩
      cases dir with
      | true =>
        simp only [stepTransport, stepSiteZ4, ↓reduceIte, liftTwistedField,
          hper (x, μ), coverSeamSign_timeSite_coboundary hL0 hL1 x μ]
        rw [CenterFlux.flip_flip]
        congr 1
        cases coverSeamSign L0 L1 (x, μ) <;> cases coverSiteGaugeSign L1 x <;>
          cases coverSiteGaugeSign L1 (shiftSiteZ4 x μ) <;> rfl
      | false =>
        set y := shiftAxisZ4 x μ (-1)
        have hxy : shiftSiteZ4 y μ = x := shiftSiteZ4_shiftAxisZ4_neg_one x μ
        simp only [stepTransport, stepSiteZ4, Bool.false_eq_true, ↓reduceIte]
        rw [timeSite_shiftAxisZ4_neg_one]
        change (CenterFlux.flip (coverSeamSign L0 L1 (timeSite L0 y, μ))
            (U_per (timeSite L0 y, μ)))⁻¹ =
          CenterFlux.flip (coverSiteGaugeSign L1 x ^^ coverSiteGaugeSign L1 y)
            (CenterFlux.flip (coverSeamSign L0 L1 (y, μ)) (U_per (y, μ)))⁻¹
        rw [hper (y, μ), CenterFlux.flip_inv, CenterFlux.flip_inv, CenterFlux.flip_flip,
          coverSeamSign_timeSite_coboundary hL0 hL1 y μ, hxy]
        congr 1
        cases coverSeamSign L0 L1 (y, μ) <;> cases coverSiteGaugeSign L1 y <;>
          cases coverSiteGaugeSign L1 x <;> rfl
    rw [hstep, CenterFlux.flip_mul]
    simp only [walkTransportZ4, walkEndZ4]
    congr 1
    cases coverSiteGaugeSign L1 x <;> cases coverSiteGaugeSign L1 (stepSiteZ4 x st) <;>
      cases coverSiteGaugeSign L1 (walkEndZ4 (stepSiteZ4 x st) rest) <;> rfl

/-- Exact `2:1` coarse seam descent (`Theorem W8-200(a)`, zero seam straddling):
doubling `yc : SiteZ4` to `2 • yc` on a fine lattice with even periods `(2 * L0, 2 * L1)` induces
the exact coarse `(0, 1)` seam sign `decide (μ = 1 ∧ yc 1 % L1 = L1 - 1)` across `(2 • yc, 2 • (yc + e_μ))`. -/
theorem coverSiteGaugeSign_two_mul_coarse_descent {L1 : ℤ} (hL1 : 0 < L1)
    (yc : SiteZ4) (μ : Fin 4) :
    (coverSiteGaugeSign (2 * L1) (fun α => 2 * yc α) ^^
      coverSiteGaugeSign (2 * L1) (fun α => 2 * shiftSiteZ4 yc μ α)) =
      decide (μ = 1 ∧ yc 1 % L1 = L1 - 1) := by
  have h2 : ∀ z : ℤ, (2 * z) / (2 * L1) = z / L1 :=
    fun z => Int.mul_ediv_mul_of_pos z L1 (by norm_num : (0 : ℤ) < 2)
  unfold coverSiteGaugeSign
  simp only [h2]
  by_cases hμ : μ = 1
  · subst hμ
    have hshift : shiftSiteZ4 yc 1 1 = yc 1 + 1 := by simp [shiftSiteZ4]
    have hrhs : decide ((1 : Fin 4) = 1 ∧ yc 1 % L1 = L1 - 1) =
        decide (yc 1 % L1 = L1 - 1) := by simp
    rw [hshift, hrhs, ediv_add_one_parity (yc 1) L1 hL1]
    cases decide ((yc 1 / L1) % 2 ≠ 0) <;> cases decide (yc 1 % L1 = L1 - 1) <;> rfl
  · have hshift : shiftSiteZ4 yc μ 1 = yc 1 := by
      have h1ne : (1 : Fin 4) ≠ μ := fun h => hμ h.symm
      simp [shiftSiteZ4, Function.update_of_ne h1ne]
    simp [hμ, hshift]

/-! ## Section 4: Multiscale Orthogonal Projection Telescope & $\chi^2$-Budget Conservation (`W8-201(a).3`) -/

section OrthogonalTelescope

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Exact $K$-level orthogonal inner-product telescope (`Theorem W8-201(a).3`):
for any family of self-adjoint operators `P : ℕ → H →L[ℝ] H` with `P 0 = id` and tower property
`P j (P (j + 1) z) = P (j + 1) z` and `P (j + 1) (P (j + 1) z) = P (j + 1) z`,
`⟪x, y⟫ = ⟪P K x, P K y⟫ + ∑ j < K, ⟪P j x - P (j + 1) x, P j y - P (j + 1) y⟫`. -/
theorem orthogonal_chain_inner_telescope
    (P : ℕ → H →L[ℝ] H)
    (hP0 : ∀ z : H, P 0 z = z)
    (hsa : ∀ (j : ℕ) (u v : H), ⟪P j u, v⟫ = ⟪u, P j v⟫)
    (htower : ∀ (j : ℕ) (z : H), P j (P (j + 1) z) = P (j + 1) z)
    (hidem : ∀ (j : ℕ) (z : H), P j (P j z) = P j z)
    (K : ℕ) (x y : H) :
    ⟪x, y⟫ = ⟪P K x, P K y⟫ +
      ∑ j ∈ Finset.range K, ⟪P j x - P (j + 1) x, P j y - P (j + 1) y⟫ := by
  induction K with
  | zero => simp [hP0]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : ⟪P k x, P (k + 1) y⟫ = ⟪P (k + 1) x, P (k + 1) y⟫ := by
      calc ⟪P k x, P (k + 1) y⟫
          = ⟪x, P k (P (k + 1) y)⟫ := hsa k x (P (k + 1) y)
        _ = ⟪x, P (k + 1) y⟫ := by rw [htower k y]
        _ = ⟪x, P (k + 1) (P (k + 1) y)⟫ := by rw [hidem (k + 1) y]
        _ = ⟪P (k + 1) x, P (k + 1) y⟫ := (hsa (k + 1) x (P (k + 1) y)).symm
    have h2 : ⟪P (k + 1) x, P k y⟫ = ⟪P (k + 1) x, P (k + 1) y⟫ := by
      calc ⟪P (k + 1) x, P k y⟫
          = ⟪P k (P (k + 1) x), y⟫ := (hsa k (P (k + 1) x) y).symm
        _ = ⟪P (k + 1) x, y⟫ := by rw [htower k x]
        _ = ⟪P (k + 1) (P (k + 1) x), y⟫ := by rw [hidem (k + 1) x]
        _ = ⟪P (k + 1) x, P (k + 1) y⟫ := hsa (k + 1) (P (k + 1) x) y
    have hexp : ⟪P k x - P (k + 1) x, P k y - P (k + 1) y⟫ =
        ⟪P k x, P k y⟫ - ⟪P k x, P (k + 1) y⟫ -
          ⟪P (k + 1) x, P k y⟫ + ⟪P (k + 1) x, P (k + 1) y⟫ := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right]
      ring
    linarith

/-- Exact $K$-level multiscale $\chi^2$ / $L^2$-norm conservation (`Theorem W8-201(a).3`):
`‖y‖^2 = ‖P K y‖^2 + ∑ j < K, ‖P j y - P (j + 1) y‖^2`. -/
theorem orthogonal_chain_norm_sq_conservation
    (P : ℕ → H →L[ℝ] H)
    (hP0 : ∀ z : H, P 0 z = z)
    (hsa : ∀ (j : ℕ) (u v : H), ⟪P j u, v⟫ = ⟪u, P j v⟫)
    (htower : ∀ (j : ℕ) (z : H), P j (P (j + 1) z) = P (j + 1) z)
    (hidem : ∀ (j : ℕ) (z : H), P j (P j z) = P j z)
    (K : ℕ) (y : H) :
    ‖y‖ ^ 2 = ‖P K y‖ ^ 2 + ∑ j ∈ Finset.range K, ‖P j y - P (j + 1) y‖ ^ 2 := by
  have h := orthogonal_chain_inner_telescope P hP0 hsa htower hidem K y y
  simp_rw [real_inner_self_eq_norm_sq] at h
  exact h

end OrthogonalTelescope

end TruthMines.Core.MeasureTheory.GaugeTheory
