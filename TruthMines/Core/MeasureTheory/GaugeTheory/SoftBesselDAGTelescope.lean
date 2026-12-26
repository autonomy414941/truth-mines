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
5. **Non-Abelian Walk-Invisible Blind Fiber Valley, Weighted/Forest Dobrushin Bounds, and Hurwitz `2T` Chiral Order (`W8-202`–`W8-204`)**:
   - `walkTransportZ4_pairedWalkZ4_cubicBlindValley_eq_one`, `exists_weighted_row_sum_ge_subgraph_row_sum`,
     `exists_globalForest_nonEven_chord_perpDeg_le_four`, `matrixPontryaginChirality_conj_invariant`,
     and `hurwitzTetPlus2_exact_properties` / `hurwitzTetMinus2_exact_properties`.
6. **UV Radial-Angular Lasso Peeling, Reverse-Markov Frustration Floor, and Cut-to-Midpoint Operator-Norm No-Gain Sandwich (`W8-205(a,b,c)`)**:
   - `norm_sub_unit_sq_eq_radial_add_normalized`, `norm_normalized_sub_unit_sq_le_of_le_norm`,
     `norm_conjLassoProd_sub_one_le`, `reverse_markov_frustration_toReal_ge`, and
     `cut_operator_norm_sq_sum_ge_cut_proj_norm_sq`.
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

/-! ## Section 5: Non-Abelian Blind Fiber Valley & Transverse `2`-Periodic Kernel (`W8-202(a,b)`) -/

section BlindFiberValley

/-- Recursive nested definition of a 16-orthant centered paired walk around a `2`-step core along
direction `μ : Fin 4`, for access axis list `l : List (Fin 4)` and offset signs `η : Fin 4 → ℤ`
(`η α > 0` steps `+e_α` then returns `-e_α`; `η α < 0` steps `-e_α` then returns `+e_α`;
`η α = 0` skips axis `α`). -/
def pairedWalkZ4 (μ : Fin 4) (η : Fin 4 → ℤ) : List (Fin 4) → List (Fin 4 × Bool)
  | [] => [(μ, true), (μ, true)]
  | α :: rest =>
    if 0 < η α then
      (α, true) :: (pairedWalkZ4 μ η rest ++ [(α, false)])
    else if η α < 0 then
      (α, false) :: (pairedWalkZ4 μ η rest ++ [(α, true)])
    else
      pairedWalkZ4 μ η rest

theorem walkEndZ4_append (x : SiteZ4) :
    ∀ (w₁ w₂ : List (Fin 4 × Bool)),
      walkEndZ4 x (w₁ ++ w₂) = walkEndZ4 (walkEndZ4 x w₁) w₂
  | [], _ => rfl
  | st :: rest, w₂ => walkEndZ4_append (stepSiteZ4 x st) rest w₂

theorem walkTransportZ4_append {G : Type*} [Group G] (U : LinkField G) (x : SiteZ4) :
    ∀ (w₁ w₂ : List (Fin 4 × Bool)),
      walkTransportZ4 U x (w₁ ++ w₂) =
        walkTransportZ4 U x w₁ * walkTransportZ4 U (walkEndZ4 x w₁) w₂
  | [], _ => by simp [walkTransportZ4, walkEndZ4]
  | st :: rest, w₂ => by
    simp only [List.cons_append, walkTransportZ4, walkEndZ4]
    rw [walkTransportZ4_append U (stepSiteZ4 x st) rest w₂, mul_assoc]

private theorem shiftSiteZ4_comm (x : SiteZ4) (μ ν : Fin 4) :
    shiftSiteZ4 (shiftSiteZ4 x μ) ν = shiftSiteZ4 (shiftSiteZ4 x ν) μ := by
  ext ρ
  by_cases hμ : ρ = μ <;> by_cases hν : ρ = ν
  · subst hμ; subst hν; rfl
  · subst hμ; simp [shiftSiteZ4, Function.update_of_ne hν]
  · subst hν; simp [shiftSiteZ4, Function.update_of_ne hμ]
  · simp [shiftSiteZ4, Function.update_of_ne hμ, Function.update_of_ne hν]

private theorem shiftAxisZ4_neg_one_shiftSiteZ4_comm (x : SiteZ4) (μ ν : Fin 4) :
    shiftAxisZ4 (shiftSiteZ4 x μ) ν (-1) = shiftSiteZ4 (shiftAxisZ4 x ν (-1)) μ := by
  ext ρ
  by_cases hμ : ρ = μ <;> by_cases hν : ρ = ν
  · subst hμ; subst hν; simp [shiftSiteZ4, shiftAxisZ4]
  · subst hμ; simp [shiftSiteZ4, shiftAxisZ4, Function.update_of_ne hν]
  · subst hν; simp [shiftSiteZ4, shiftAxisZ4, Function.update_of_ne hμ]
  · simp [shiftSiteZ4, shiftAxisZ4, Function.update_of_ne hμ, Function.update_of_ne hν]

private theorem shiftAxisZ4_neg_one_shiftSiteZ4_cancel (x : SiteZ4) (α : Fin 4) :
    shiftAxisZ4 (shiftSiteZ4 x α) α (-1) = x := by
  ext ρ
  by_cases h : ρ = α
  · subst h; simp [shiftSiteZ4, shiftAxisZ4]
  · simp [shiftSiteZ4, shiftAxisZ4, Function.update_of_ne h]

/-- Every centered paired walk `pairedWalkZ4 μ η l` starting at `x` ends at `x + 2 e_μ`. -/
theorem walkEndZ4_pairedWalkZ4 (x : SiteZ4) (μ : Fin 4) (η : Fin 4 → ℤ) :
    ∀ (l : List (Fin 4)),
      walkEndZ4 x (pairedWalkZ4 μ η l) = shiftSiteZ4 (shiftSiteZ4 x μ) μ
  | [] => rfl
  | α :: rest => by
    unfold pairedWalkZ4
    split_ifs with hpos hneg
    · simp only [walkEndZ4, walkEndZ4_append, stepSiteZ4, ↓reduceIte, Bool.false_eq_true]
      rw [walkEndZ4_pairedWalkZ4 (shiftSiteZ4 x α) μ η rest,
        shiftSiteZ4_comm x α μ, shiftSiteZ4_comm (shiftSiteZ4 x μ) α μ,
        shiftAxisZ4_neg_one_shiftSiteZ4_cancel]
    · simp only [walkEndZ4, walkEndZ4_append, stepSiteZ4, Bool.false_eq_true, ↓reduceIte]
      rw [walkEndZ4_pairedWalkZ4 (shiftAxisZ4 x α (-1)) μ η rest,
        ← shiftAxisZ4_neg_one_shiftSiteZ4_comm x μ α,
        ← shiftAxisZ4_neg_one_shiftSiteZ4_comm (shiftSiteZ4 x μ) μ α,
        shiftSiteZ4_shiftAxisZ4_neg_one]
    · exact walkEndZ4_pairedWalkZ4 x μ η rest

/-- General conjugation-cancellation criterion for `pairedWalkZ4` (`Theorem W8-202(a,b)`):
if a link field `U : LinkField G` is `2`-periodic along axis `μ` (`U(x + 2 e_μ, α) = U(x, α)`) and
has trivial `2`-step core product `U(x, μ) * U(x + e_μ, μ) = 1` at every `x : SiteZ4`, then EVERY
centered paired walk `pairedWalkZ4 μ η l` has parallel transport identically `1 : G`. -/
theorem walkTransportZ4_pairedWalkZ4_eq_one_of_twoPeriodic_core
    {G : Type*} [Group G] (U : LinkField G) (μ : Fin 4)
    (hper2 : ∀ (x : SiteZ4) (α : Fin 4),
      U (shiftSiteZ4 (shiftSiteZ4 x μ) μ, α) = U (x, α))
    (hcore : ∀ x : SiteZ4, U (x, μ) * U (shiftSiteZ4 x μ, μ) = 1)
    (η : Fin 4 → ℤ) :
    ∀ (l : List (Fin 4)) (x : SiteZ4),
      walkTransportZ4 U x (pairedWalkZ4 μ η l) = 1
  | [], x => by
    simp [pairedWalkZ4, walkTransportZ4, stepTransport, stepSiteZ4, hcore x]
  | α :: rest, x => by
    unfold pairedWalkZ4
    split_ifs with hpos hneg
    · simp only [walkTransportZ4, walkTransportZ4_append, walkEndZ4_pairedWalkZ4,
        stepSiteZ4, ↓reduceIte, stepTransport, Bool.false_eq_true, mul_one]
      rw [walkTransportZ4_pairedWalkZ4_eq_one_of_twoPeriodic_core U μ hper2 hcore η rest
        (shiftSiteZ4 x α), one_mul,
        shiftSiteZ4_comm x α μ, shiftSiteZ4_comm (shiftSiteZ4 x μ) α μ,
        shiftAxisZ4_neg_one_shiftSiteZ4_cancel, hper2 x α, mul_inv_cancel]
    · simp only [walkTransportZ4, walkTransportZ4_append, walkEndZ4_pairedWalkZ4,
        stepSiteZ4, Bool.false_eq_true, ↓reduceIte, stepTransport, mul_one]
      rw [walkTransportZ4_pairedWalkZ4_eq_one_of_twoPeriodic_core U μ hper2 hcore η rest
        (shiftAxisZ4 x α (-1)), one_mul,
        hper2 (shiftAxisZ4 x α (-1)) α, inv_mul_cancel]
    · exact walkTransportZ4_pairedWalkZ4_eq_one_of_twoPeriodic_core U μ hper2 hcore η rest x

/-- Continuous non-Abelian blind fiber valley `cubicBlindValley g` (`Theorem W8-202(b)`):
assigns `g` at even `x_0` and `g⁻¹` at odd `x_0` on temporal links `(x, 0)` along the odd spatial
sublattice `x_1 ≡ x_2 ≡ x_3 ≡ 1 (mod 2)`, and `1 : G` on all other links in `ℤ⁴`. For `G = SUN 2`
and `g(t) = -exp(j t)` (`t ∈ [0, π]`), this connects the minimal `12/96`-density central saddle
`g(0) = -I` smoothly to the flat vacuum `g(π) = +I`. -/
def cubicBlindValley {G : Type*} [Group G] (g : G) : LinkField G :=
  fun e =>
    if e.2 = 0 ∧ e.1 1 % 2 = 1 ∧ e.1 2 % 2 = 1 ∧ e.1 3 % 2 = 1 then
      if e.1 0 % 2 = 0 then g else g⁻¹
    else
      1

theorem cubicBlindValley_twoPeriodic {G : Type*} [Group G] (g : G)
    (x : SiteZ4) (μ α : Fin 4) :
    cubicBlindValley g (shiftSiteZ4 (shiftSiteZ4 x μ) μ, α) = cubicBlindValley g (x, α) := by
  have hmod : ∀ ν : Fin 4, shiftSiteZ4 (shiftSiteZ4 x μ) μ ν % 2 = x ν % 2 := by
    intro ν
    by_cases h : ν = μ
    · subst h; simp only [shiftSiteZ4, Function.update_self]; omega
    · simp [shiftSiteZ4, Function.update_of_ne h]
  unfold cubicBlindValley
  simp only [hmod]

theorem cubicBlindValley_core_mul_eq_one {G : Type*} [Group G] (g : G)
    (μ : Fin 4) (x : SiteZ4) :
    cubicBlindValley g (x, μ) * cubicBlindValley g (shiftSiteZ4 x μ, μ) = 1 := by
  by_cases hμ : μ = 0
  · subst hμ
    have h0 : shiftSiteZ4 x 0 0 = x 0 + 1 := by simp [shiftSiteZ4]
    have h1 : shiftSiteZ4 x 0 1 = x 1 := by simp [shiftSiteZ4]
    have h2 : shiftSiteZ4 x 0 2 = x 2 := by simp [shiftSiteZ4]
    have h3 : shiftSiteZ4 x 0 3 = x 3 := by simp [shiftSiteZ4]
    unfold cubicBlindValley
    simp only [true_and, h0, h1, h2, h3]
    by_cases hodd : x 1 % 2 = 1 ∧ x 2 % 2 = 1 ∧ x 3 % 2 = 1
    · simp only [hodd, and_self, ↓reduceIte]
      by_cases ht : x 0 % 2 = 0
      · have ht1 : (x 0 + 1) % 2 ≠ 0 := by omega
        simp [ht, ht1]
      · have ht1 : (x 0 + 1) % 2 = 0 := by omega
        simp [ht, ht1]
    · simp [hodd]
  · unfold cubicBlindValley
    simp [hμ]

/-- Exact blindness of `cubicBlindValley g` to EVERY 16-orthant centered paired walk in 4D
(`Theorem W8-202(b)`): for any group `G` (`including` `SUN 2`), any `g : G`, any direction `μ`,
any offsets `η`, any axis list `l`, and any starting site `x : SiteZ4`, the walk parallel transport
equals `1 : G`, while the `(0, 1)` plaquette holonomy at `(0, 1, 1, 1)` equals `g`. -/
theorem walkTransportZ4_pairedWalkZ4_cubicBlindValley_eq_one
    {G : Type*} [Group G] (g : G) (μ : Fin 4) (η : Fin 4 → ℤ)
    (l : List (Fin 4)) (x : SiteZ4) :
    walkTransportZ4 (cubicBlindValley g) x (pairedWalkZ4 μ η l) = 1 :=
  walkTransportZ4_pairedWalkZ4_eq_one_of_twoPeriodic_core
    (cubicBlindValley g) μ (fun y α => cubicBlindValley_twoPeriodic g y μ α)
    (cubicBlindValley_core_mul_eq_one g μ) η l x

/-- Non-triviality witness for `cubicBlindValley g` (`Theorem W8-202(b)`): on the elementary
temporal `(0, 1)` plaquette based at `x_* = (0, 1, 1, 1)`, the oriented plaquette holonomy equals
`g` (hence `≠ 1` whenever `g ≠ 1`, proving `cubicBlindValley g` is not gauge-equivalent to `1`). -/
theorem plaquette01_cubicBlindValley_eq_self {G : Type*} [Group G] (g : G) :
    let xStar : SiteZ4 := ![0, 1, 1, 1]
    let U := cubicBlindValley g
    U (xStar, 0) * U (shiftSiteZ4 xStar 0, 1) *
      (U (shiftSiteZ4 xStar 1, 0))⁻¹ * (U (xStar, 1))⁻¹ = g := by
  dsimp only
  have h1 : cubicBlindValley g ((![0, 1, 1, 1] : SiteZ4), 0) = g := by
    unfold cubicBlindValley; simp
  have h2 : cubicBlindValley g (shiftSiteZ4 (![0, 1, 1, 1] : SiteZ4) 0, 1) = 1 := by
    unfold cubicBlindValley; simp
  have h3 : cubicBlindValley g (shiftSiteZ4 (![0, 1, 1, 1] : SiteZ4) 1, 0) = 1 := by
    have hx1 : shiftSiteZ4 (![0, 1, 1, 1] : SiteZ4) 1 1 % 2 = 0 := by
      simp [shiftSiteZ4]
    unfold cubicBlindValley
    simp [hx1]
  have h4 : cubicBlindValley g ((![0, 1, 1, 1] : SiteZ4), 1) = 1 := by
    unfold cubicBlindValley; simp
  rw [h1, h2, h3, h4]
  simp

end BlindFiberValley

/-! ## Section 6: Subgraph Collatz–Wielandt Weighted-Norm & Forest-Chord Pigeonhole Bounds (`W8-203(a,b)`) -/

section DobrushinObstructions

/-- Subgraph Collatz–Wielandt lower bound for arbitrary positive weight vectors (`Theorem W8-203(a)`):
for any nonnegative coupling matrix `C : ι → ι → ℝ` (`C i j ≥ 0`), any nonempty finite subgraph
`S : Finset ι`, and **any** strictly positive weight vector `r : ι → ℝ` (`∀ i ∈ S, 0 < r i` and
`∀ j, 0 ≤ r j`), there exists an element `e ∈ S` whose `r`-weighted full row sum is at least its
unweighted restricted row sum inside `S`. Consequently, if every `i ∈ S` satisfies
`∑ j ∈ S.erase i, C i j > 1`, then NO positive weight vector `r` can achieve weighted Dobrushin
contraction `max_i r_i⁻¹ ∑_{j ≠ i} C_{ij} r_j < 1`. -/
theorem exists_weighted_row_sum_ge_subgraph_row_sum
    {ι : Type*} [DecidableEq ι] [Fintype ι]
    (C : ι → ι → ℝ) (hC : ∀ i j, 0 ≤ C i j)
    (S : Finset ι) (hS : S.Nonempty)
    (r : ι → ℝ) (hr_pos : ∀ i ∈ S, 0 < r i) (hr_nn : ∀ j, 0 ≤ r j) :
    ∃ e ∈ S, (∑ j ∈ S.erase e, C e j) ≤
      (∑ j ∈ Finset.univ.erase e, C e j * r j) / r e := by
  obtain ⟨e, heS, he_min⟩ := S.exists_min_image r hS
  refine ⟨e, heS, ?_⟩
  have hre_pos : 0 < r e := hr_pos e heS
  rw [le_div_iff₀ hre_pos, Finset.sum_mul]
  have hsub : S.erase e ⊆ Finset.univ.erase e :=
    Finset.erase_subset_erase e (Finset.subset_univ S)
  calc ∑ j ∈ S.erase e, C e j * r e
      ≤ ∑ j ∈ S.erase e, C e j * r j := by
        refine Finset.sum_le_sum fun j hj => ?_
        exact mul_le_mul_of_nonneg_left (he_min j (Finset.mem_of_mem_erase hj)) (hC e j)
    _ ≤ ∑ j ∈ Finset.univ.erase e, C e j * r j := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => ?_
        exact mul_nonneg (hC e j) (hr_nn j)

/-- Intra-cell `2⁴`-tree boundary-chord pigeonhole bound (`Theorem W8-203(b).1`):
for any degree distribution `deg : Fin 32 → ℕ` across the `32` boundary-crossing chords of a
`2⁴`-cell with total perpendicular internal-tree incidences `∑ e, deg e ≤ 90` (`15` internal tree
edges × `6` perpendicular incidences), there exists a boundary-crossing chord `e` with `deg e ≤ 2`. -/
theorem exists_intraCell_boundary_chord_perpDeg_le_two
    (deg : Fin 32 → ℕ) (hsum : (∑ e : Fin 32, deg e) ≤ 90) :
    ∃ e : Fin 32, deg e ≤ 2 := by
  by_contra h
  push Not at h
  have hlow : 32 * 3 ≤ ∑ e : Fin 32, deg e := by
    calc 32 * 3 = ∑ _e : Fin 32, 3 := by simp
      _ ≤ ∑ e : Fin 32, deg e := Finset.sum_le_sum fun e _ => h e
  omega

/-- Global 4-torus arbitrary spanning-forest non-even chord pigeonhole bound (`Theorem W8-203(b).2`):
on any even 4-torus of `V = 16 * M` vertices (`M ≥ 1` coarse `2⁴`-cells) and any global forest
`F` (`|F| ≤ V - 1`), any nonempty set `Ch : Finset α` of non-even chords (`|Ch| ≥ 40 * M + 1`,
since `56 * M - (16 * M - 1) = 40 * M + 1`) whose perpendicular forest incidences sum to at most
`12 * (16 * M - 1)` necessarily contains a non-even chord `e ∈ Ch` with `deg e ≤ 4`. -/
theorem exists_globalForest_nonEven_chord_perpDeg_le_four
    {α : Type*} (M : ℕ) (Ch : Finset α)
    (hcard : 40 * M + 1 ≤ Ch.card)
    (deg : α → ℕ)
    (hsum : (∑ e ∈ Ch, deg e) ≤ 12 * (16 * M - 1)) :
    ∃ e ∈ Ch, deg e ≤ 4 := by
  by_contra h
  push Not at h
  have hlow : Ch.card * 5 ≤ ∑ e ∈ Ch, deg e := by
    calc Ch.card * 5 = ∑ _e ∈ Ch, 5 := by simp
      _ ≤ ∑ e ∈ Ch, deg e := Finset.sum_le_sum fun e he => h e he
  omega

end DobrushinObstructions

/-! ## Section 7: Cut-Augmented Pythagoras Lower Bound & Weighted Multiscale Slope Bound (`W8-204(c)`) -/

section CutAugmentedTelescopeComparison

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Exact subspace Pythagoras decomposition (`Theorem W8-204(c).1`):
if `Q` (unblocked cut projection onto `σ(W)`) and `P0` (cut-augmented soft-DAG projection onto
`σ(W, U_int^{(1..K)})`) are self-adjoint projections with `range(Q) ⊆ range(P0)` (`P0 (Q z) = Q z`),
then `‖P0 x‖^2 = ‖Q x‖^2 + ‖P0 x - Q x‖^2` and hence `‖Q x‖^2 ≤ ‖P0 x‖^2`. Consequently, an
unweighted variance sum across the cut-augmented soft-DAG levels satisfies
`∑_j ‖Δ_j X‖^2 = ‖P0 x‖^2 ≥ ‖Q x‖^2 = G_{L_0}(L_0 / 2)` and never improves upon the unblocked
cut-variance bound without level-wise spatial/temporal separation weights. -/
theorem orthogonal_subspace_pythagoras_eq
    (Q P0 : H →L[ℝ] H)
    (hQ_sa : ∀ u v : H, ⟪Q u, v⟫ = ⟪u, Q v⟫)
    (hQ_idem : ∀ z : H, Q (Q z) = Q z)
    (hP0_sa : ∀ u v : H, ⟪P0 u, v⟫ = ⟪u, P0 v⟫)
    (hsub : ∀ z : H, P0 (Q z) = Q z)
    (x : H) :
    ‖P0 x‖ ^ 2 = ‖Q x‖ ^ 2 + ‖P0 x - Q x‖ ^ 2 := by
  have horth : ⟪Q x, P0 x - Q x⟫ = 0 := by
    rw [inner_sub_right]
    have h1 : ⟪Q x, P0 x⟫ = ⟪Q x, x⟫ := by
      calc ⟪Q x, P0 x⟫ = ⟪P0 (Q x), x⟫ := (hP0_sa (Q x) x).symm
        _ = ⟪Q x, x⟫ := by rw [hsub x]
    have h2 : ⟪Q x, Q x⟫ = ⟪Q x, x⟫ := by
      calc ⟪Q x, Q x⟫ = ⟪Q (Q x), x⟫ := (hQ_sa (Q x) x).symm
        _ = ⟪Q x, x⟫ := by rw [hQ_idem x]
    linarith
  have horth2 : ⟪P0 x - Q x, Q x⟫ = 0 := by
    rw [real_inner_comm, horth]
  have hsplit : P0 x = Q x + (P0 x - Q x) := by abel
  calc ‖P0 x‖ ^ 2
      = ⟪P0 x, P0 x⟫ := (real_inner_self_eq_norm_sq (P0 x)).symm
    _ = ⟪Q x + (P0 x - Q x), Q x + (P0 x - Q x)⟫ := by nth_rw 1 [hsplit]; nth_rw 2 [hsplit]
    _ = ⟪Q x, Q x⟫ + ⟪Q x, P0 x - Q x⟫ + ⟪P0 x - Q x, Q x⟫ +
          ⟪P0 x - Q x, P0 x - Q x⟫ := by
        rw [inner_add_left, inner_add_right, inner_add_right]
        ring
    _ = ‖Q x‖ ^ 2 + ‖P0 x - Q x‖ ^ 2 := by
        rw [horth, horth2, real_inner_self_eq_norm_sq (Q x),
          real_inner_self_eq_norm_sq (P0 x - Q x)]
        ring

theorem orthogonal_subspace_pythagoras_le
    (Q P0 : H →L[ℝ] H)
    (hQ_sa : ∀ u v : H, ⟪Q u, v⟫ = ⟪u, Q v⟫)
    (hQ_idem : ∀ z : H, Q (Q z) = Q z)
    (hP0_sa : ∀ u v : H, ⟪P0 u, v⟫ = ⟪u, P0 v⟫)
    (hsub : ∀ z : H, P0 (Q z) = Q z)
    (x : H) :
    ‖Q x‖ ^ 2 ≤ ‖P0 x‖ ^ 2 := by
  rw [orthogonal_subspace_pythagoras_eq Q P0 hQ_sa hQ_idem hP0_sa hsub x]
  linarith [sq_nonneg ‖P0 x - Q x‖]

private theorem finset_cauchy_schwarz_sq {ι : Type*} (F : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ F, a i * b i) ^ 2 ≤ (∑ i ∈ F, (a i) ^ 2) * (∑ i ∈ F, (b i) ^ 2) := by
  induction F using Finset.cons_induction with
  | empty => simp
  | cons i₀ s hi₀ ih =>
    simp only [Finset.sum_cons]
    have hsum_sq : 0 ≤ ∑ i ∈ s, (a i₀ * b i - b i₀ * a i) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have hexp : ∑ i ∈ s, (a i₀ * b i - b i₀ * a i) ^ 2 =
        (a i₀) ^ 2 * (∑ i ∈ s, (b i) ^ 2) -
          2 * (a i₀ * b i₀) * (∑ i ∈ s, a i * b i) +
          (b i₀) ^ 2 * (∑ i ∈ s, (a i) ^ 2) := by
      have hpoint : ∀ i : ι, (a i₀ * b i - b i₀ * a i) ^ 2 =
          (a i₀) ^ 2 * (b i) ^ 2 - 2 * (a i₀ * b i₀) * (a i * b i) +
            (b i₀) ^ 2 * (a i) ^ 2 := fun _ => by ring
      simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hlagrange :
        ((a i₀) ^ 2 + ∑ i ∈ s, (a i) ^ 2) * ((b i₀) ^ 2 + ∑ i ∈ s, (b i) ^ 2) -
          (a i₀ * b i₀ + ∑ i ∈ s, a i * b i) ^ 2 =
        ((∑ i ∈ s, (a i) ^ 2) * (∑ i ∈ s, (b i) ^ 2) - (∑ i ∈ s, a i * b i) ^ 2) +
          ((a i₀) ^ 2 * (∑ i ∈ s, (b i) ^ 2) -
            2 * (a i₀ * b i₀) * (∑ i ∈ s, a i * b i) +
            (b i₀) ^ 2 * (∑ i ∈ s, (a i) ^ 2)) := by ring
    linarith

/-- Optimal level-wise operator-norm Cauchy–Schwarz bound for the `W8-201(a)` soft-DAG derivative
telescope (`Theorem W8-204(c).2`): if each scale increment satisfies
`|⟪P_j x - P_{j+1} x, P_j y - P_{j+1} y⟫| ≤ σ_j ‖P_j y - P_{j+1} y‖` (`j < K`) and the top coarse
pairing satisfies `|⟪P_K x, P_K y⟫| ≤ σ_K ‖P_K y‖`, then
`⟪x, y⟫^2 ≤ (σ_K^2 + ∑_{j < K} σ_j^2) ‖y‖^2`, avoiding bulk `O(L_0^3)` midpoint variance. -/
theorem orthogonal_chain_operator_bound_sq_le
    (P : ℕ → H →L[ℝ] H)
    (hP0 : ∀ z : H, P 0 z = z)
    (hsa : ∀ (j : ℕ) (u v : H), ⟪P j u, v⟫ = ⟪u, P j v⟫)
    (htower : ∀ (j : ℕ) (z : H), P j (P (j + 1) z) = P (j + 1) z)
    (hidem : ∀ (j : ℕ) (z : H), P j (P j z) = P j z)
    (K : ℕ) (x y : H) (σ : ℕ → ℝ)
    (hK : |⟪P K x, P K y⟫| ≤ σ K * ‖P K y‖)
    (hstep : ∀ j ∈ Finset.range K,
      |⟪P j x - P (j + 1) x, P j y - P (j + 1) y⟫| ≤ σ j * ‖P j y - P (j + 1) y‖) :
    ⟪x, y⟫ ^ 2 ≤ (σ K ^ 2 + ∑ j ∈ Finset.range K, σ j ^ 2) * ‖y‖ ^ 2 := by
  have htele := orthogonal_chain_inner_telescope P hP0 hsa htower hidem K x y
  have hnorm := orthogonal_chain_norm_sq_conservation P hP0 hsa htower hidem K y
  let a : ℕ → ℝ := fun j => if j = K then σ K else σ j
  let b : ℕ → ℝ := fun j => if j = K then ‖P K y‖ else ‖P j y - P (j + 1) y‖
  have habs_le : |⟪x, y⟫| ≤ ∑ j ∈ Finset.range (K + 1), a j * b j := by
    rw [htele, Finset.sum_range_succ]
    have h1 : |⟪P K x, P K y⟫ +
        ∑ j ∈ Finset.range K, ⟪P j x - P (j + 1) x, P j y - P (j + 1) y⟫| ≤
        |⟪P K x, P K y⟫| +
          ∑ j ∈ Finset.range K, |⟪P j x - P (j + 1) x, P j y - P (j + 1) y⟫| :=
      le_trans (abs_add_le _ _) (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
    have h2 : |⟪P K x, P K y⟫| ≤ a K * b K := by
      dsimp [a, b]; simp only [↓reduceIte]; exact hK
    have h3 : ∑ j ∈ Finset.range K, |⟪P j x - P (j + 1) x, P j y - P (j + 1) y⟫| ≤
        ∑ j ∈ Finset.range K, a j * b j := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hjne : j ≠ K := ne_of_lt (Finset.mem_range.mp hj)
      dsimp [a, b]; simp only [hjne, ↓reduceIte]; exact hstep j hj
    linarith
  have hsq1 : ⟪x, y⟫ ^ 2 ≤ (∑ j ∈ Finset.range (K + 1), a j * b j) ^ 2 := by
    rw [← sq_abs ⟪x, y⟫]
    exact pow_le_pow_left₀ (abs_nonneg _) habs_le 2
  have hcs := finset_cauchy_schwarz_sq (Finset.range (K + 1)) a b
  have ha_sq : ∑ j ∈ Finset.range (K + 1), (a j) ^ 2 =
      σ K ^ 2 + ∑ j ∈ Finset.range K, σ j ^ 2 := by
    rw [Finset.sum_range_succ]
    have htop : (a K) ^ 2 = σ K ^ 2 := by dsimp [a]; simp
    have hbot : ∑ j ∈ Finset.range K, (a j) ^ 2 = ∑ j ∈ Finset.range K, σ j ^ 2 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjne : j ≠ K := ne_of_lt (Finset.mem_range.mp hj)
      dsimp [a]; simp [hjne]
    linarith
  have hb_sq : ∑ j ∈ Finset.range (K + 1), (b j) ^ 2 = ‖y‖ ^ 2 := by
    rw [Finset.sum_range_succ, hnorm]
    have htop : (b K) ^ 2 = ‖P K y‖ ^ 2 := by dsimp [b]; simp
    have hbot : ∑ j ∈ Finset.range K, (b j) ^ 2 =
        ∑ j ∈ Finset.range K, ‖P j y - P (j + 1) y‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjne : j ≠ K := ne_of_lt (Finset.mem_range.mp hj)
      dsimp [b]; simp [hjne]
    linarith
  rw [ha_sq, hb_sq] at hcs
  exact le_trans hsq1 hcs

end CutAugmentedTelescopeComparison

/-! ## Section 8: All-6-Planes $\pi$-Flux Coarse-Shift Symmetry, Non-Abelian Gauge Invariance of Pontryagin Chirality, and Hurwitz Binary-Tetrahedral (`2T`) Vacuum Bifurcation (`W8-204(a)`) -/

section HurwitzChiralFiberSymmetryBreaking

/-- Central site-gauge transformation `U'(x, μ) = flip (τ(x) ^^ τ(x + e_μ)) U(x, μ)` on `SUN 2`. -/
def centralGaugeField (τ : SiteZ4 → Bool) (U : LinkField (SUN 2)) : LinkField (SUN 2) :=
  fun e => CenterFlux.flip (τ e.1 ^^ τ (shiftSiteZ4 e.1 e.2)) (U e)

/-- Elementary oriented `(μ, ν)` plaquette holonomy based at `x : SiteZ4`. -/
def plaquetteHolonomyZ4 {G : Type*} [Group G] (U : LinkField G) (x : SiteZ4) (μ ν : Fin 4) : G :=
  U (x, μ) * U (shiftSiteZ4 x μ, ν) * (U (shiftSiteZ4 x ν, μ))⁻¹ * (U (x, ν))⁻¹

/-- Exact invariance of every elementary plaquette holonomy under arbitrary central site gauge
flips `centralGaugeField τ` (`Theorem W8-204(a).1`). -/
theorem plaquetteHolonomyZ4_centralGauge
    (τ : SiteZ4 → Bool) (U : LinkField (SUN 2)) (x : SiteZ4) (μ ν : Fin 4) :
    plaquetteHolonomyZ4 (centralGaugeField τ U) x μ ν = plaquetteHolonomyZ4 U x μ ν := by
  unfold plaquetteHolonomyZ4 centralGaugeField
  have hcomm : shiftSiteZ4 (shiftSiteZ4 x μ) ν = shiftSiteZ4 (shiftSiteZ4 x ν) μ := by
    ext ρ
    by_cases hμ : ρ = μ <;> by_cases hν : ρ = ν
    · subst hμ; subst hν; rfl
    · subst hμ; simp [shiftSiteZ4, Function.update_of_ne hν]
    · subst hν; simp [shiftSiteZ4, Function.update_of_ne hμ]
    · simp [shiftSiteZ4, Function.update_of_ne hμ, Function.update_of_ne hν]
  rw [← hcomm, CenterFlux.flip_inv, CenterFlux.flip_inv,
    CenterFlux.flip_mul, CenterFlux.flip_mul, CenterFlux.flip_mul]
  have hbool : ∀ a b c d : Bool,
      ((((a ^^ b) ^^ (b ^^ c)) ^^ (d ^^ c)) ^^ (a ^^ d)) = false := by decide
  rw [hbool, CenterFlux.flip_false]

/-- Exact endpoint central-sign covariance of `walkTransportZ4` under `centralGaugeField τ` along
ANY signed lattice walk `w` (`Theorem W8-204(a).1`). -/
theorem walkTransportZ4_centralGauge
    (τ : SiteZ4 → Bool) (U : LinkField (SUN 2)) :
    ∀ (x : SiteZ4) (w : List (Fin 4 × Bool)),
      walkTransportZ4 (centralGaugeField τ U) x w =
        CenterFlux.flip (τ x ^^ τ (walkEndZ4 x w)) (walkTransportZ4 U x w)
  | x, [] => by simp [walkTransportZ4, walkEndZ4]
  | x, st :: rest => by
    have ih := walkTransportZ4_centralGauge τ U (stepSiteZ4 x st) rest
    rw [walkTransportZ4, ih]
    have hstep : stepTransport (centralGaugeField τ U) x st =
        CenterFlux.flip (τ x ^^ τ (stepSiteZ4 x st)) (stepTransport U x st) := by
      rcases st with ⟨μ, (_ | _)⟩
      · simp only [stepTransport, stepSiteZ4, Bool.false_eq_true, ↓reduceIte, centralGaugeField]
        rw [CenterFlux.flip_inv, shiftSiteZ4_shiftAxisZ4_neg_one]
        congr 1
        cases τ (shiftAxisZ4 x μ (-1)) <;> cases τ x <;> rfl
      · simp [stepTransport, stepSiteZ4, centralGaugeField]
    rw [hstep, CenterFlux.flip_mul]
    simp only [walkTransportZ4, walkEndZ4]
    congr 1
    cases τ x <;> cases τ (stepSiteZ4 x st) <;> cases τ (walkEndZ4 (stepSiteZ4 x st) rest) <;> rfl

/-- All-6-planes central `π`-flux coarse background sign `V_{*, (yc, μ)} = (-1)^{∑_{ν < μ} yc_ν} I`. -/
def frustratedPiFluxSign (yc : SiteZ4) (μ : Fin 4) : Bool :=
  match μ with
  | ⟨0, _⟩ => false
  | ⟨1, _⟩ => decide (yc 0 % 2 ≠ 0)
  | ⟨2, _⟩ => decide ((yc 0 + yc 1) % 2 ≠ 0)
  | ⟨3, _⟩ => decide ((yc 0 + yc 1 + yc 2) % 2 ≠ 0)

/-- Cell-constant central fine gauge sign `ε̃(x) = (-1)^{⌊x_1/2⌋ + ⌊x_2/2⌋ + ⌊x_3/2⌋}` restoring
`frustratedPiFluxSign` after a coarse translation `x ↦ x + 2 e_0` (`timeSite 2 x`). -/
def coarseShiftCellSign (x : SiteZ4) : Bool :=
  decide (((x 1 / 2) + (x 2 / 2) + (x 3 / 2)) % 2 ≠ 0)

/-- Coarse-step central-gauge translation involution `Θ_0(U)` shifting `x ↦ timeSite 2 x` and
applying `centralGaugeField coarseShiftCellSign`. -/
def coarseShift0Field (U : LinkField (SUN 2)) : LinkField (SUN 2) :=
  centralGaugeField coarseShiftCellSign (fun e => U (timeSite 2 e.1, e.2))

private theorem decide_mod2_add_one (z : ℤ) :
    decide ((z + 1) % 2 ≠ 0) = !decide (z % 2 ≠ 0) := by
  by_cases h : z % 2 = 0
  · have h1 : (z + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (z + 1) % 2 = 0 := by omega
    simp [h, h1]

/-- Exact coarse-shift equivariance of `coarseShiftCellSign` against `frustratedPiFluxSign`
(`Theorem W8-204(a).1`): for every coarse edge `(yc, μ)`, the central endpoint coboundary of
`coarseShiftCellSign` on `(2 • yc, 2 • (yc + e_μ))` maps `frustratedPiFluxSign yc μ` to
`frustratedPiFluxSign (yc + e_0) μ`, proving exact invariance of every `W8-195` coarse pin factor. -/
theorem coarseShiftCellSign_two_mul_xor_frustratedPiFluxSign
    (yc : SiteZ4) (μ : Fin 4) :
    ((coarseShiftCellSign (fun α => 2 * yc α) ^^
      coarseShiftCellSign (fun α => 2 * shiftSiteZ4 yc μ α)) ^^
        frustratedPiFluxSign yc μ) =
      frustratedPiFluxSign (shiftSiteZ4 yc 0) μ := by
  have hdiv : ∀ z : ℤ, (2 * z) / 2 = z :=
    fun z => Int.mul_ediv_cancel_left z (by norm_num : (2 : ℤ) ≠ 0)
  have ht0 : shiftSiteZ4 yc 0 0 = yc 0 + 1 := by simp [shiftSiteZ4]
  have ht1 : shiftSiteZ4 yc 0 1 = yc 1 := by simp [shiftSiteZ4]
  have ht2 : shiftSiteZ4 yc 0 2 = yc 2 := by simp [shiftSiteZ4]
  have ht3 : shiftSiteZ4 yc 0 3 = yc 3 := by simp [shiftSiteZ4]
  unfold coarseShiftCellSign
  simp only [hdiv]
  fin_cases μ
  · change ((decide ((yc 1 + yc 2 + yc 3) % 2 ≠ 0) ^^
        decide ((shiftSiteZ4 yc 0 1 + shiftSiteZ4 yc 0 2 + shiftSiteZ4 yc 0 3) % 2 ≠ 0)) ^^
          frustratedPiFluxSign yc 0) = frustratedPiFluxSign (shiftSiteZ4 yc 0) 0
    simp [frustratedPiFluxSign, ht1, ht2, ht3]
  · change ((decide ((yc 1 + yc 2 + yc 3) % 2 ≠ 0) ^^
        decide ((shiftSiteZ4 yc 1 1 + shiftSiteZ4 yc 1 2 + shiftSiteZ4 yc 1 3) % 2 ≠ 0)) ^^
          frustratedPiFluxSign yc 1) = frustratedPiFluxSign (shiftSiteZ4 yc 0) 1
    have hs : shiftSiteZ4 yc 1 1 + shiftSiteZ4 yc 1 2 + shiftSiteZ4 yc 1 3 =
        (yc 1 + yc 2 + yc 3) + 1 := by simp [shiftSiteZ4]; ring
    simp only [frustratedPiFluxSign, hs, ht0, decide_mod2_add_one]
    cases decide ((yc 1 + yc 2 + yc 3) % 2 ≠ 0) <;> cases decide (yc 0 % 2 ≠ 0) <;> rfl
  · change ((decide ((yc 1 + yc 2 + yc 3) % 2 ≠ 0) ^^
        decide ((shiftSiteZ4 yc 2 1 + shiftSiteZ4 yc 2 2 + shiftSiteZ4 yc 2 3) % 2 ≠ 0)) ^^
          frustratedPiFluxSign yc 2) = frustratedPiFluxSign (shiftSiteZ4 yc 0) 2
    have hs : shiftSiteZ4 yc 2 1 + shiftSiteZ4 yc 2 2 + shiftSiteZ4 yc 2 3 =
        (yc 1 + yc 2 + yc 3) + 1 := by simp [shiftSiteZ4]; ring
    have hp : yc 0 + 1 + yc 1 = (yc 0 + yc 1) + 1 := by ring
    simp only [frustratedPiFluxSign, hs, ht0, ht1, hp, decide_mod2_add_one]
    cases decide ((yc 1 + yc 2 + yc 3) % 2 ≠ 0) <;> cases decide ((yc 0 + yc 1) % 2 ≠ 0) <;> rfl
  · change ((decide ((yc 1 + yc 2 + yc 3) % 2 ≠ 0) ^^
        decide ((shiftSiteZ4 yc 3 1 + shiftSiteZ4 yc 3 2 + shiftSiteZ4 yc 3 3) % 2 ≠ 0)) ^^
          frustratedPiFluxSign yc 3) = frustratedPiFluxSign (shiftSiteZ4 yc 0) 3
    have hs : shiftSiteZ4 yc 3 1 + shiftSiteZ4 yc 3 2 + shiftSiteZ4 yc 3 3 =
        (yc 1 + yc 2 + yc 3) + 1 := by simp [shiftSiteZ4]; ring
    have hp : yc 0 + 1 + yc 1 + yc 2 = (yc 0 + yc 1 + yc 2) + 1 := by ring
    simp only [frustratedPiFluxSign, hs, ht0, ht1, ht2, hp, decide_mod2_add_one]
    cases decide ((yc 1 + yc 2 + yc 3) % 2 ≠ 0) <;>
      cases decide ((yc 0 + yc 1 + yc 2) % 2 ≠ 0) <;> rfl

/-- Exact non-Abelian local gauge invariance of the matrix Pontryagin chirality observable
`Tr(F_01 F_23) - Tr(F_02 F_13) + Tr(F_03 F_12)` under simultaneous vertex conjugation
`F ↦ g * F * g_inv` whenever `g_inv * g = 1` (`in particular for every` `g ∈ SU(N)` `with`
`g_inv = gᴴ`, `Theorem W8-204(a).2`). -/
def matrixPontryaginChirality {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    (F01 F23 F02 F13 F03 F12 : Matrix n n R) : R :=
  (F01 * F23).trace - (F02 * F13).trace + (F03 * F12).trace

private theorem trace_conj_mul_eq_of_inv
    {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    (g g_inv : Matrix n n R) (hinv : g_inv * g = 1) (A B : Matrix n n R) :
    ((g * A * g_inv) * (g * B * g_inv)).trace = (A * B).trace := by
  have hmid : (g * A * g_inv) * (g * B * g_inv) = (g * (A * B)) * g_inv := by
    calc (g * A * g_inv) * (g * B * g_inv)
        = g * A * (g_inv * g) * B * g_inv := by simp [Matrix.mul_assoc]
      _ = (g * (A * B)) * g_inv := by rw [hinv]; simp [Matrix.mul_assoc]
  rw [hmid, Matrix.trace_mul_comm (g * (A * B)) g_inv, ← Matrix.mul_assoc, hinv, Matrix.one_mul]

theorem matrixPontryaginChirality_conj_invariant
    {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    (g g_inv : Matrix n n R) (hinv : g_inv * g = 1)
    (F01 F23 F02 F13 F03 F12 : Matrix n n R) :
    matrixPontryaginChirality
      (g * F01 * g_inv) (g * F23 * g_inv)
      (g * F02 * g_inv) (g * F13 * g_inv)
      (g * F03 * g_inv) (g * F12 * g_inv) =
    matrixPontryaginChirality F01 F23 F02 F13 F03 F12 := by
  unfold matrixPontryaginChirality
  rw [trace_conj_mul_eq_of_inv g g_inv hinv,
    trace_conj_mul_eq_of_inv g g_inv hinv,
    trace_conj_mul_eq_of_inv g g_inv hinv]

/-- `2`-periodic coarse hypercube `{0, 1}⁴` and doubled Hurwitz integer quaternions `2 q ∈ ℤ⁴`. -/
abbrev Cube4 := Fin 4 → Fin 2
abbrev QuatZ := Fin 4 → ℤ

def cubeFlip (y : Cube4) (μ : Fin 4) : Cube4 :=
  Function.update y μ (if y μ = 0 then 1 else 0)

def cubePiFluxSignZ (y : Cube4) (μ : Fin 4) : ℤ :=
  match μ with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => if y 0 = 0 then 1 else -1
  | ⟨2, _⟩ => if (y 0 + y 1) = 0 then 1 else -1
  | ⟨3, _⟩ => if (y 0 + y 1 + y 2) = 0 then 1 else -1

def cubeParitySignZ (y : Cube4) : ℤ :=
  if (y 0 + y 1 + y 2 + y 3) = 0 then 1 else -1

def quatNormSq2 (q : QuatZ) : ℤ :=
  q 0 * q 0 + q 1 * q 1 + q 2 * q 2 + q 3 * q 3

def quatConj2 (q : QuatZ) : QuatZ :=
  ![q 0, -q 1, -q 2, -q 3]

/-- Doubled quaternion multiplication `(2 a) ⋆ (2 b) := 2 (a * b)` on Hurwitz integer coordinates. -/
def quatMul2 (a b : QuatZ) : QuatZ :=
  ![(a 0 * b 0 - a 1 * b 1 - a 2 * b 2 - a 3 * b 3) / 2,
    (a 0 * b 1 + a 1 * b 0 + a 2 * b 3 - a 3 * b 2) / 2,
    (a 0 * b 2 - a 1 * b 3 + a 2 * b 0 + a 3 * b 1) / 2,
    (a 0 * b 3 + a 1 * b 2 - a 2 * b 1 + a 3 * b 0) / 2]

/-- Explicit Hurwitz binary-tetrahedral (`2T ⊂ SU(2)`) `+2`-eigenvector
`2 * Q_tet^+(y) ∈ ℤ⁴` on `{0, 1}⁴` (`Theorem W8-204(a).3`). -/
def hurwitzTetPlus2 (y : Cube4) : QuatZ :=
  match y 0, y 1, y 2, y 3 with
  | 0, 0, 0, 0 => ![2, 0, 0, 0]
  | 0, 0, 0, 1 => ![1, -1, -1, 1]
  | 0, 0, 1, 0 => ![1, -1, 1, -1]
  | 0, 0, 1, 1 => ![0, 0, -2, 0]
  | 0, 1, 0, 0 => ![1, 1, -1, -1]
  | 0, 1, 0, 1 => ![0, 0, 0, 2]
  | 0, 1, 1, 0 => ![0, -2, 0, 0]
  | 0, 1, 1, 1 => ![-1, -1, -1, -1]
  | 1, 0, 0, 0 => ![1, 1, 1, 1]
  | 1, 0, 0, 1 => ![0, -2, 0, 0]
  | 1, 0, 1, 0 => ![0, 0, 0, -2]
  | 1, 0, 1, 1 => ![1, 1, -1, -1]
  | 1, 1, 0, 0 => ![0, 0, -2, 0]
  | 1, 1, 0, 1 => ![-1, 1, -1, 1]
  | 1, 1, 1, 0 => ![1, -1, -1, 1]
  | 1, 1, 1, 1 => ![-2, 0, 0, 0]

/-- Conjugate Hurwitz binary-tetrahedral (`2T ⊂ SU(2)`) `+2`-eigenvector
`2 * Q_tet^-(y) = 2 * (Q_tet^+(y))^*` on `{0, 1}⁴` (`Theorem W8-204(a).3`). -/
def hurwitzTetMinus2 (y : Cube4) : QuatZ :=
  quatConj2 (hurwitzTetPlus2 y)

/-- Gauge-transformed doubled coarse target `2 W_{y, μ} = s_{y, μ} * (2 Q(y)^*) ⋆ (2 Q(y ⊕ e_μ))`. -/
def cubeEdgeQuat2 (Q : Cube4 → QuatZ) (y : Cube4) (μ : Fin 4) : QuatZ :=
  fun a => cubePiFluxSignZ y μ * quatMul2 (quatConj2 (Q y)) (Q (cubeFlip y μ)) a

/-- Tetrahedral `3 × 3` volume determinant `det(Im(W_1 - W_0), Im(W_2 - W_0), Im(W_3 - W_0))` of the
four incident doubled coarse edge targets at vertex `y : Cube4`. Because every proper `SO(3)`
adjoint gauge rotation has `det = +1`, opposite nonzero signs at `y` certify `SO(3)`-inequivalent
chiral configurations. -/
def cubeTetrahedralDet2 (Q : Cube4 → QuatZ) (y : Cube4) : ℤ :=
  let u1 := fun i : Fin 3 => cubeEdgeQuat2 Q y 1 i.succ - cubeEdgeQuat2 Q y 0 i.succ
  let u2 := fun i : Fin 3 => cubeEdgeQuat2 Q y 2 i.succ - cubeEdgeQuat2 Q y 0 i.succ
  let u3 := fun i : Fin 3 => cubeEdgeQuat2 Q y 3 i.succ - cubeEdgeQuat2 Q y 0 i.succ
  u1 0 * (u2 1 * u3 2 - u2 2 * u3 1) -
    u1 1 * (u2 0 * u3 2 - u2 2 * u3 0) +
    u1 2 * (u2 0 * u3 1 - u2 1 * u3 0)

/-- Exact Hurwitz `2T` unit-norm, `+2`-eigenvalue, regular-tetrahedral `cos θ = -1/3` alignment,
and opposite staggered chirality determinants (`∓16 * (-1)^{∑ y_μ}`) for `hurwitzTetPlus2` and
`hurwitzTetMinus2` across all `16` vertices of `{0, 1}⁴` (`Theorem W8-204(a).3`). -/
theorem hurwitzTetPlus2_exact_properties :
    (∀ y : Cube4, quatNormSq2 (hurwitzTetPlus2 y) = 4) ∧
    (∀ (y : Cube4) (a : Fin 4),
      (∑ μ : Fin 4, cubePiFluxSignZ y μ * hurwitzTetPlus2 (cubeFlip y μ) a) =
        2 * hurwitzTetPlus2 y a) ∧
    (∀ (y : Cube4) (μ : Fin 4), cubeEdgeQuat2 hurwitzTetPlus2 y μ 0 = 1) ∧
    (∀ (y : Cube4) (μ ν : Fin 4), μ ≠ ν →
      (∑ i : Fin 3,
        cubeEdgeQuat2 hurwitzTetPlus2 y μ i.succ *
          cubeEdgeQuat2 hurwitzTetPlus2 y ν i.succ) = -1) ∧
    (∀ y : Cube4, cubeTetrahedralDet2 hurwitzTetPlus2 y = -16 * cubeParitySignZ y) := by
  decide

theorem hurwitzTetMinus2_exact_properties :
    (∀ y : Cube4, quatNormSq2 (hurwitzTetMinus2 y) = 4) ∧
    (∀ (y : Cube4) (a : Fin 4),
      (∑ μ : Fin 4, cubePiFluxSignZ y μ * hurwitzTetMinus2 (cubeFlip y μ) a) =
        2 * hurwitzTetMinus2 y a) ∧
    (∀ (y : Cube4) (μ : Fin 4), cubeEdgeQuat2 hurwitzTetMinus2 y μ 0 = 1) ∧
    (∀ (y : Cube4) (μ ν : Fin 4), μ ≠ ν →
      (∑ i : Fin 3,
        cubeEdgeQuat2 hurwitzTetMinus2 y μ i.succ *
          cubeEdgeQuat2 hurwitzTetMinus2 y ν i.succ) = -1) ∧
    (∀ y : Cube4, cubeTetrahedralDet2 hurwitzTetMinus2 y = 16 * cubeParitySignZ y) := by
  decide

end HurwitzChiralFiberSymmetryBreaking

/-! ## Section 9: UV Radial-Angular Lasso Peeling, Reverse-Markov Crossover Frustration Floor, and Universal Cut-to-Midpoint Operator-Norm No-Gain Sandwich (`W8-205(a,b,c)`) -/

section FrustrationDichotomyAndOperatorNormNoGain

/-- Exact global radial-angular Hilbert-space decomposition (`Theorem W8-205(a).1`):
for every nonzero vector `z` and every unit vector `c` (`‖c‖ = 1`),
`‖z - c‖^2 = (1 - ‖z‖)^2 + ‖z‖ * ‖(‖z‖⁻¹ • z) - c‖^2`.
Applied to the `W8-195` centered 16-orthant pin average `z = Ψ_e(U^{(0)})` and the 2-step straight
core `c = U_{e, core}^{(0)} ∈ SU(2) ≅ S³ ⊂ ℝ⁴`, this separates radial pin shrinkage `(1 - |Ψ_e|)^2`
from vMF mean-direction deviation `|Ψ̂_e - U_{e, core}^{(0)}|^2` without Taylor approximation. -/
theorem norm_sub_unit_sq_eq_radial_add_normalized
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z c : E) (hz : z ≠ 0) (hc : ‖c‖ = 1) :
    ‖z - c‖ ^ 2 = (1 - ‖z‖) ^ 2 + ‖z‖ * ‖(‖z‖⁻¹ • z) - c‖ ^ 2 := by
  have hr_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hr_ne : ‖z‖ ≠ 0 := ne_of_gt hr_pos
  have hnorm_hat : ‖‖z‖⁻¹ • z‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos), inv_mul_cancel₀ hr_ne]
  have h1 : ‖z - c‖ ^ 2 = ‖z‖ ^ 2 - 2 * ⟪z, c⟫ + ‖c‖ ^ 2 := norm_sub_sq_real z c
  have h2 : ‖(‖z‖⁻¹ • z) - c‖ ^ 2 =
      ‖‖z‖⁻¹ • z‖ ^ 2 - 2 * ⟪‖z‖⁻¹ • z, c⟫ + ‖c‖ ^ 2 :=
    norm_sub_sq_real (‖z‖⁻¹ • z) c
  rw [h1, h2, hc, hnorm_hat, real_inner_smul_left]
  have hcancel : ‖z‖ * (‖z‖⁻¹ * ⟪z, c⟫) = ⟪z, c⟫ := by
    rw [← mul_assoc, mul_inv_cancel₀ hr_ne, one_mul]
  calc
    ‖z‖ ^ 2 - 2 * ⟪z, c⟫ + 1 ^ 2
        = (1 - ‖z‖) ^ 2 + (2 * ‖z‖ - 2 * ⟪z, c⟫) := by ring
    _ = (1 - ‖z‖) ^ 2 + (2 * ‖z‖ - 2 * (‖z‖ * (‖z‖⁻¹ * ⟪z, c⟫))) := by rw [hcancel]
    _ = (1 - ‖z‖) ^ 2 + ‖z‖ * (1 ^ 2 - 2 * (‖z‖⁻¹ * ⟪z, c⟫) + 1 ^ 2) := by ring

/-- Non-perturbative vMF mean-direction stability bound (`Theorem W8-205(a).1`):
whenever `0 < r₀ ≤ ‖z‖` and `‖c‖ = 1`, `‖(‖z‖⁻¹ • z) - c‖^2 ≤ r₀⁻¹ * ‖z - c‖^2`. -/
theorem norm_normalized_sub_unit_sq_le_of_le_norm
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z c : E) {r₀ : ℝ} (hr₀ : 0 < r₀) (hle : r₀ ≤ ‖z‖) (hc : ‖c‖ = 1) :
    ‖(‖z‖⁻¹ • z) - c‖ ^ 2 ≤ r₀⁻¹ * ‖z - c‖ ^ 2 := by
  have hz : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hr₀ hle)
  have hid := norm_sub_unit_sq_eq_radial_add_normalized z c hz hc
  have hmul : r₀ * ‖(‖z‖⁻¹ • z) - c‖ ^ 2 ≤ ‖z - c‖ ^ 2 := by
    calc
      r₀ * ‖(‖z‖⁻¹ • z) - c‖ ^ 2
          ≤ ‖z‖ * ‖(‖z‖⁻¹ • z) - c‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      _ ≤ (1 - ‖z‖) ^ 2 + ‖z‖ * ‖(‖z‖⁻¹ • z) - c‖ ^ 2 :=
            le_add_of_nonneg_left (sq_nonneg _)
      _ = ‖z - c‖ ^ 2 := hid.symm
  calc
    ‖(‖z‖⁻¹ • z) - c‖ ^ 2
        = r₀⁻¹ * (r₀ * ‖(‖z‖⁻¹ • z) - c‖ ^ 2) := by
            rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hr₀), one_mul]
    _ ≤ r₀⁻¹ * ‖z - c‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr (le_of_lt hr₀))

/-- Ordered non-Abelian product `∏_s (g_s * u_s * g_inv_s)` of conjugated plaquette lassos in a
normed ring `R`. -/
def conjLassoProd {R : Type*} [NormedRing R] : List (R × R × R) → R
  | [] => 1
  | (g, g_inv, u) :: rest => (g * u * g_inv) * conjLassoProd rest

/-- Exact non-Abelian conjugated-lasso chord subadditivity (`Theorem W8-205(a).1`):
in any normed ring `R`, if every triple `(g, g_inv, u)` satisfies `g * g_inv = 1` and unit-ball
bounds `‖g‖ ≤ 1`, `‖g_inv‖ ≤ 1`, `‖u‖ ≤ 1`, then
`‖∏_s (g_s * u_s * g_inv_s) - 1‖ ≤ ∑_s ‖u_s - 1‖`. -/
theorem norm_conjLassoProd_sub_one_le
    {R : Type*} [NormedRing R] :
    ∀ (lassos : List (R × R × R)),
      (∀ t ∈ lassos, t.1 * t.2.1 = 1 ∧ ‖t.1‖ ≤ 1 ∧ ‖t.2.1‖ ≤ 1 ∧ ‖t.2.2‖ ≤ 1) →
      ‖conjLassoProd lassos - 1‖ ≤ (lassos.map (fun t => ‖t.2.2 - 1‖)).sum
  | [], _ => by simp [conjLassoProd]
  | (g, g_inv, u) :: rest, h => by
    obtain ⟨hginv, hg, hgi, hu⟩ := h (g, g_inv, u) (by simp)
    have hrest : ∀ t ∈ rest, t.1 * t.2.1 = 1 ∧ ‖t.1‖ ≤ 1 ∧ ‖t.2.1‖ ≤ 1 ∧ ‖t.2.2‖ ≤ 1 :=
      fun t ht => h t (List.mem_cons_of_mem _ ht)
    have ih := norm_conjLassoProd_sub_one_le rest hrest
    let a : R := g * u * g_inv
    let P : R := conjLassoProd rest
    have ha_norm : ‖a‖ ≤ 1 := by
      have hgu : ‖g * u‖ ≤ 1 := by
        have hm := norm_mul_le g u
        nlinarith [norm_nonneg u]
      have htot := norm_mul_le (g * u) g_inv
      nlinarith [norm_nonneg g_inv]
    have ha_sub : ‖a - 1‖ ≤ ‖u - 1‖ := by
      have heq : a - 1 = g * (u - 1) * g_inv := by
        dsimp [a]
        rw [mul_sub, sub_mul, mul_one, hginv]
      rw [heq]
      calc
        ‖g * (u - 1) * g_inv‖
            ≤ ‖g * (u - 1)‖ * ‖g_inv‖ := norm_mul_le _ _
        _ ≤ (‖g‖ * ‖u - 1‖) * ‖g_inv‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ (1 * ‖u - 1‖) * 1 := by
            have h1 : ‖g‖ * ‖u - 1‖ ≤ 1 * ‖u - 1‖ :=
              mul_le_mul_of_nonneg_right hg (norm_nonneg _)
            exact mul_le_mul h1 hgi (norm_nonneg _) (by positivity)
        _ = ‖u - 1‖ := by ring
    have hsplit : a * P - 1 = (a - 1) + a * (P - 1) := by
      rw [mul_sub, mul_one]
      abel
    simp only [conjLassoProd, List.map_cons, List.sum_cons]
    change ‖a * P - 1‖ ≤ ‖u - 1‖ + (List.map (fun t => ‖t.2.2 - 1‖) rest).sum
    rw [hsplit]
    calc
      ‖(a - 1) + a * (P - 1)‖
          ≤ ‖a - 1‖ + ‖a * (P - 1)‖ := norm_add_le _ _
      _ ≤ ‖a - 1‖ + ‖a‖ * ‖P - 1‖ :=
          add_le_add le_rfl (norm_mul_le _ _)
      _ ≤ ‖u - 1‖ + 1 * ‖P - 1‖ :=
          add_le_add ha_sub (mul_le_mul_of_nonneg_right ha_norm (norm_nonneg _))
      _ ≤ ‖u - 1‖ + (List.map (fun t => ‖t.2.2 - 1‖) rest).sum := by linarith

/-- Sharp Reverse-Markov equilibrium frustration-density lower bound (`Theorem W8-205(a).2`):
for any bounded plaquette observable `u : Ω → ℝ` valued in `[-1, 1]` on a probability space `(Ω, μ)`
with `∫ u dμ ≤ m_max` (for instance `m_max = m(γ_j)^4` conditionally or `m_max ≤ 1/2` in the
crossover/strong-coupling sink) and any defect threshold `δ < 2`,
`((1 - m_max) - δ) / (2 - δ) ≤ (μ {ω | δ ≤ 1 - u ω}).toReal`. -/
theorem reverse_markov_frustration_toReal_ge
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : Ω → ℝ) (hu_meas : Measurable u) (hu_int : Integrable u μ)
    (hu_bd : ∀ ω : Ω, -1 ≤ u ω ∧ u ω ≤ 1)
    (m_max δ : ℝ) (hm : ∫ ω, u ω ∂μ ≤ m_max) (hδ : δ < 2) :
    ((1 - m_max) - δ) / (2 - δ) ≤ (μ {ω : Ω | δ ≤ 1 - u ω}).toReal := by
  let S : Set Ω := {ω : Ω | δ ≤ 1 - u ω}
  have hS_meas : MeasurableSet S :=
    measurableSet_le measurable_const (measurable_const.sub hu_meas)
  have hpw : ∀ ω : Ω,
      1 - u ω ≤ δ + (2 - δ) * S.indicator (fun _ : Ω => (1 : ℝ)) ω := by
    intro ω
    by_cases hω : ω ∈ S
    · simp only [Set.indicator_of_mem hω]
      have hlow : -1 ≤ u ω := (hu_bd ω).1
      linarith
    · simp only [Set.indicator_of_notMem hω]
      have hlt : 1 - u ω < δ := lt_of_not_ge hω
      linarith
  have hint_lhs : Integrable (fun ω : Ω => 1 - u ω) μ :=
    (integrable_const (1 : ℝ)).sub hu_int
  have hint_ind : Integrable (S.indicator (fun _ : Ω => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hS_meas
  have hint_rhs :
      Integrable (fun ω : Ω => δ + (2 - δ) * S.indicator (fun _ : Ω => (1 : ℝ)) ω) μ :=
    (integrable_const δ).add (hint_ind.const_mul (2 - δ))
  have hint_le :
      (∫ ω : Ω, (1 - u ω) ∂μ) ≤
        ∫ ω : Ω, (δ + (2 - δ) * S.indicator (fun _ : Ω => (1 : ℝ)) ω) ∂μ :=
    integral_mono hint_lhs hint_rhs hpw
  have hlhs : (∫ ω : Ω, (1 - u ω) ∂μ) = 1 - ∫ ω : Ω, u ω ∂μ := by
    rw [integral_sub (integrable_const (1 : ℝ)) hu_int, integral_const]
    simp [Measure.real_def]
  have hrhs :
      (∫ ω : Ω, (δ + (2 - δ) * S.indicator (fun _ : Ω => (1 : ℝ)) ω) ∂μ) =
        δ + (2 - δ) * (μ S).toReal := by
    rw [integral_add (integrable_const δ) (hint_ind.const_mul (2 - δ)),
      integral_const, integral_const_mul, integral_indicator hS_meas, setIntegral_const]
    simp [Measure.real_def]
  rw [hlhs, hrhs] at hint_le
  have h2δ : 0 < 2 - δ := by linarith
  rw [div_le_iff₀ h2δ]
  linarith

/-- Universal Hilbert-space No-Gain theorem for soft-DAG cut-to-midpoint operator norms
(`Theorem W8-205(b).1`): for ANY self-adjoint idempotent boundary-cut projection `Q` and ANY nested
chain of self-adjoint idempotent coarse projections `P 0 ≥ P 1 ≥ ⋯ ≥ P K` whose cut-augmented
finest level dominates `Q` (`P 0 (Q z) = Q z`), any level-wise operator bounds `σ 0, …, σ K` valid
across all cut observables `y = Q w ∈ Ran(Q)` satisfy
`‖Q x‖ ^ 2 ≤ σ K ^ 2 + ∑_{j < K} σ j ^ 2`.
Consequently, bounding the `W8-201(a)` soft-DAG derivative telescope via level-wise cut-to-midpoint
`L²` operator norms can NEVER improve upon the unblocked one-shape-exit variance `G_{L_0}(L_0/2) = ‖Q x‖^2`. -/
theorem cut_operator_norm_sq_sum_ge_cut_proj_norm_sq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : ℕ → H →L[ℝ] H) (Q : H →L[ℝ] H)
    (hsa : ∀ (j : ℕ) (u v : H), ⟪P j u, v⟫ = ⟪u, P j v⟫)
    (htower : ∀ (j : ℕ) (z : H), P j (P (j + 1) z) = P (j + 1) z)
    (hidem : ∀ (j : ℕ) (z : H), P j (P j z) = P j z)
    (hQsa : ∀ u v : H, ⟪Q u, v⟫ = ⟪u, Q v⟫)
    (hQidem : ∀ z : H, Q (Q z) = Q z)
    (hP0Q : ∀ z : H, P 0 (Q z) = Q z)
    (K : ℕ) (x : H) (σ : ℕ → ℝ)
    (hK : ∀ w : H, |⟪P K x, P K (Q w)⟫| ≤ σ K * ‖P K (Q w)‖)
    (hstep : ∀ j ∈ Finset.range K, ∀ w : H,
      |⟪P j x - P (j + 1) x, P j (Q w) - P (j + 1) (Q w)⟫| ≤
        σ j * ‖P j (Q w) - P (j + 1) (Q w)‖) :
    ‖Q x‖ ^ 2 ≤ σ K ^ 2 + ∑ j ∈ Finset.range K, σ j ^ 2 := by
  have hP0Pj : ∀ (j : ℕ) (z : H), P 0 (P j z) = P j z := by
    intro j
    induction j with
    | zero => exact hidem 0
    | succ m ih =>
      intro z
      calc
        P 0 (P (m + 1) z) = P 0 (P m (P (m + 1) z)) := by rw [htower m z]
        _ = P m (P (m + 1) z) := ih (P (m + 1) z)
        _ = P (m + 1) z := htower m z
  have hPjP0 : ∀ (j : ℕ) (z : H), P j (P 0 z) = P j z := by
    intro j z
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    have hsq : ‖P j (P 0 z) - P j z‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left]
      have h1 : ⟪P j (P 0 z), P j (P 0 z) - P j z⟫ = ⟪P j z, P j (P 0 z) - P j z⟫ := by
        rw [hsa j (P 0 z), hsa 0 z, hP0Pj j, ← hsa j z]
      linarith
    exact sq_eq_zero_iff.mp hsq
  let P' : ℕ → H →L[ℝ] H := fun j => if j = 0 then ContinuousLinearMap.id ℝ H else P j
  have hP'0 : ∀ z : H, P' 0 z = z := fun _ => rfl
  have hsa' : ∀ (j : ℕ) (u v : H), ⟪P' j u, v⟫ = ⟪u, P' j v⟫ := by
    intro j u v
    by_cases hj : j = 0
    · subst hj; rfl
    · dsimp [P']; simp only [hj, ↓reduceIte]; exact hsa j u v
  have htower' : ∀ (j : ℕ) (z : H), P' j (P' (j + 1) z) = P' (j + 1) z := by
    intro j z
    by_cases hj : j = 0
    · subst hj; rfl
    · dsimp [P']; simp only [hj, ↓reduceIte]; exact htower j z
  have hidem' : ∀ (j : ℕ) (z : H), P' j (P' j z) = P' j z := by
    intro j z
    by_cases hj : j = 0
    · subst hj; rfl
    · dsimp [P']; simp only [hj, ↓reduceIte]; exact hidem j z
  have hK' : |⟪P' K (P 0 x), P' K (Q x)⟫| ≤ σ K * ‖P' K (Q x)‖ := by
    by_cases hK0 : K = 0
    · subst hK0
      have h0 : P' 0 (P 0 x) = P 0 x := rfl
      have hq : P' 0 (Q x) = P 0 (Q x) := (hP0Q x).symm
      rw [h0, hq]
      exact hK x
    · dsimp [P']
      simp only [hK0, ↓reduceIte, hPjP0 K x]
      exact hK x
  have hstep' : ∀ j ∈ Finset.range K,
      |⟪P' j (P 0 x) - P' (j + 1) (P 0 x), P' j (Q x) - P' (j + 1) (Q x)⟫| ≤
        σ j * ‖P' j (Q x) - P' (j + 1) (Q x)‖ := by
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0
      have h1 : P' 0 (P 0 x) - P' 1 (P 0 x) = P 0 x - P 1 x := by
        dsimp [P']; simp [hPjP0 1 x]
      have h2 : P' 0 (Q x) - P' 1 (Q x) = P 0 (Q x) - P 1 (Q x) := by
        dsimp [P']; simp [hP0Q x]
      rw [h1, h2]
      exact hstep 0 hj x
    · dsimp [P']
      simp only [hj0, ↓reduceIte, hPjP0 j x, hPjP0 (j + 1) x]
      exact hstep j hj x
  have hmain := orthogonal_chain_operator_bound_sq_le P' hP'0 hsa' htower' hidem'
    K (P 0 x) (Q x) σ hK' hstep'
  have hinner : ⟪P 0 x, Q x⟫ = ‖Q x‖ ^ 2 := by
    calc
      ⟪P 0 x, Q x⟫ = ⟪x, P 0 (Q x)⟫ := hsa 0 x (Q x)
      _ = ⟪x, Q x⟫ := by rw [hP0Q x]
      _ = ⟪x, Q (Q x)⟫ := by rw [hQidem x]
      _ = ⟪Q x, Q x⟫ := (hQsa x (Q x)).symm
      _ = ‖Q x‖ ^ 2 := real_inner_self_eq_norm_sq (Q x)
  rw [hinner] at hmain
  by_cases hQx : ‖Q x‖ = 0
  · rw [hQx]
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range K, σ j ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [sq_nonneg (σ K)]
  · have hpos : 0 < ‖Q x‖ ^ 2 := sq_pos_of_ne_zero hQx
    have hmul : ‖Q x‖ ^ 2 * ‖Q x‖ ^ 2 ≤
        (σ K ^ 2 + ∑ j ∈ Finset.range K, σ j ^ 2) * ‖Q x‖ ^ 2 := by
      nlinarith [hmain]
    exact le_of_mul_le_mul_right hmul hpos

end FrustrationDichotomyAndOperatorNormNoGain

end TruthMines.Core.MeasureTheory.GaugeTheory
