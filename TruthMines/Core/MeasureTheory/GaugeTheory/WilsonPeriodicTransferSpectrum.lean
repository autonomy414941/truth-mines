module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPeriodicPartition
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.CompactPositiveEigenbasis

/-!
# Periodic 4D Wilson Physical Transfer Eigenvalue Series and Pressure Monotonicity

Nonnegative physical transfer eigenvalue trace expansion (Osterwalder–Seiler, *Ann. Physics* **110**
(1978), 440–471, Section II; Lüscher, *Selected Topics in Lattice Field Theory*, Les Houches
Session XLIX (1988), Section 2.1, p. 459, Eq. (2.13)) and periodic axis-doubling
submultiplicativity derived from the nonnegative transfer eigenvalue series and the shared `S₄`
coordinate-permutation transport in `LinkReflectionAction.lean` for 4D `SU(N)` Wilson lattice gauge
theory on finite periodic tori:

1. **4D Hypercubic Axis-Permutation Corollary (`partitionFunction_comp_perm`)**:
   - `partitionFunction N (L ∘ σ) β = partitionFunction N L β` for every `σ : Equiv.Perm (Fin 4)`
     and every `β : ℝ`, derived directly from `partitionFunction_spacetimePerm N σ.symm L β` in
     `LinkReflectionAction.lean` (shared with `FourAxisPlaquetteChessboard.lean`).
2. **Nonnegative Physical Transfer Eigenvalue Series
   (`exists_hilbertBasis_eigenvalues_spatialPhysicalWilsonTransfer`)**:
   - Diagonalizes the compact positive self-adjoint physical transfer operator
     `spatialPhysicalWilsonTransfer β` (`β ≥ 0`) on `gaugeFixed (S := S) (N := N)` via
     `TruthMines.Core.OperatorTheory.OsterwalderSchrader.exists_hilbertBasis_eigenvectors_of_isCompact_isPositive`
     and identifies `partitionFunction N (Fin.cons T S) β = ∑' j, (λ j) ^ T` (`λ j ≥ 0`) for every
     temporal extent `T ≥ 1`.
3. **Periodic Axis-Doubling Submultiplicativity and Pressure Monotonicity**:
   - Derived directly from the nonnegative transfer-eigenvalue series via `∑ c_j² ≤ (∑ c_j)²`
     (`Finset.sum_sq_le_sq_sum_of_nonneg`):
   - `partitionFunction_update_two_mul_le_sq`:
     `partitionFunction N (Function.update L μ (2 * b)) β ≤ (partitionFunction N (Function.update L μ b) β) ^ 2`
     for every spacetime direction `μ : Fin 4`, extent `b ≥ 1`, and coupling `β ≥ 0`;
   - `torusPressure_update_two_mul_le`: finite-volume pressure `(∏ ν, L ν)⁻¹ log Z_N(L; β)`
     decreases monotonically when any periodic spacetime axis `μ` is doubled (`L μ ↦ 2 * L μ`,
     `β ≥ 0`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Set Finset Matrix Filter Topology InnerProductSpace
open scoped BigOperators Matrix ComplexConjugate InnerProductSpace

open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open WilsonTransfer

/-! ## Section 1: 4D Hypercubic Axis-Permutation Invariance of `partitionFunction` -/

scoped instance instNeZeroCompPerm (L : Fin 4 → ℕ) [hL : ∀ μ, NeZero (L μ)]
    (σ : Equiv.Perm (Fin 4)) (i : Fin 4) : NeZero ((L ∘ σ) i) :=
  hL (σ i)

scoped instance instNeZeroUpdate (L : Fin 4 → ℕ) [hL : ∀ ν, NeZero (L ν)]
    (μ : Fin 4) (m : ℕ) [NeZero m] (ν : Fin 4) :
    NeZero (Function.update L μ m ν) := by
  by_cases h : ν = μ
  · subst h; rw [Function.update_self]; infer_instance
  · rw [Function.update_of_ne h]; exact hL ν

/-- Exact 4D hypercubic axis-permutation invariance of the periodic Wilson partition function
(`partitionFunction N (L ∘ σ) β = partitionFunction N L β`), derived as an immediate corollary of
`partitionFunction_spacetimePerm` from `LinkReflectionAction.lean` at `σ.symm`. -/
theorem partitionFunction_comp_perm (N : ℕ) (σ : Equiv.Perm (Fin 4))
    (L : Fin 4 → ℕ) [hL : ∀ μ, NeZero (L μ)] (β : ℝ) :
    partitionFunction N (L ∘ σ) β = partitionFunction N L β := by
  have hdim : spacetimePermDim σ.symm L = L ∘ σ := by
    funext μ; simp [spacetimePermDim]
  exact (partitionFunction_congr hdim β).symm.trans
    (partitionFunction_spacetimePerm N σ.symm L β).symm

/-! ## Section 2: Nonnegative Eigenvalue Series of `spatialPhysicalWilsonTransfer` -/

/-- Exact nonnegative spectral trace series for the periodic 4D `SU(N)` Wilson partition function
(Lüscher, Les Houches Session XLIX (1988), Section 2.1, p. 459, Eq. (2.13)):
for every `N : ℕ`, spatial torus `S : Fin 3 → ℕ` (`S j ≥ 1`), and `β ≥ 0`, there exists an
orthonormal `HilbertBasis` `e` of `gaugeFixed (S := S) (N := N)` with real nonnegative eigenvalues
`λ j ≥ 0` of `spatialPhysicalWilsonTransfer β` such that
`HasSum (fun j => (λ j) ^ T) (partitionFunction N (Fin.cons T S) β)` for every `T ≥ 1`. -/
theorem exists_hilbertBasis_eigenvalues_spatialPhysicalWilsonTransfer
    (N : ℕ) (S : Fin 3 → ℕ) [∀ j, NeZero (S j)] {β : ℝ} (hβ : 0 ≤ β) :
    ∃ (ι : Type) (e : HilbertBasis ι ℂ (gaugeFixed (S := S) (N := N))) (lam : ι → ℝ),
      (∀ j, 0 ≤ lam j) ∧
      (∀ j, spatialPhysicalWilsonTransfer (S := S) (N := N) β (e j) = (lam j : ℂ) • e j) ∧
      (∀ (T : ℕ) [NeZero T],
        HasSum (fun j => (lam j) ^ T) (partitionFunction N (Fin.cons T S) β)) := by
  obtain ⟨ι, e, lam, hlam_nn, heig⟩ :=
    exists_hilbertBasis_eigenvectors_of_isCompact_isPositive
      (spatialPhysicalWilsonTransfer_compact (S := S) (N := N) hβ)
      (spatialPhysicalWilsonTransfer_positive (S := S) (N := N) hβ)
  refine ⟨ι, e, lam, hlam_nn, heig, fun T _ => ?_⟩
  have hC : HasSum
      (fun j : ι => ⟪e j, (spatialPhysicalWilsonTransfer (S := S) (N := N) β ^ T) (e j)⟫_ℂ)
      ((partitionFunction N (Fin.cons T S) β : ℝ) : ℂ) :=
    partitionFunction_hasSum_physicalWilsonTransfer (L := Fin.cons T S) hβ e
  have hterm : ∀ j : ι,
      ⟪e j, (spatialPhysicalWilsonTransfer (S := S) (N := N) β ^ T) (e j)⟫_ℂ =
        (((lam j) ^ T : ℝ) : ℂ) := by
    intro j
    have hev : Module.End.HasEigenvector
        (spatialPhysicalWilsonTransfer (S := S) (N := N) β : Module.End ℂ _) (lam j : ℂ) (e j) :=
      ⟨Module.End.mem_eigenspace_iff.mpr (heig j), e.orthonormal.ne_zero j⟩
    have hpow : (spatialPhysicalWilsonTransfer (S := S) (N := N) β ^ T) (e j) =
        (((lam j) ^ T : ℝ) : ℂ) • e j := by
      change ((spatialPhysicalWilsonTransfer (S := S) (N := N) β ^ T :
        gaugeFixed (S := S) (N := N) →L[ℂ] gaugeFixed (S := S) (N := N)) :
        Module.End ℂ _) (e j) = _
      rw [ContinuousLinearMap.toLinearMap_pow, hev.pow_apply T, Complex.ofReal_pow]
    rw [hpow]
    exact (inner_smul_right (e j) (e j) (((lam j) ^ T : ℝ) : ℂ)).trans (by
      rw [inner_self_eq_norm_sq_to_K, e.orthonormal.1 j]; norm_num)
  simp_rw [hterm] at hC
  have hre := Complex.reCLM.hasSum hC
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at hre
  exact hre

/-! ## Section 3: Periodic Axis-Doubling Submultiplicativity and Pressure Monotonicity -/

private theorem hasSum_update_axis_eigenvalues
    (N : ℕ) (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] (μ : Fin 4) {β : ℝ} (hβ : 0 ≤ β) :
    ∃ (ι : Type) (lam : ι → ℝ),
      (∀ j, 0 ≤ lam j) ∧
      ∀ (m : ℕ) [NeZero m],
        HasSum (fun j => (lam j) ^ m) (partitionFunction N (Function.update L μ m) β) := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 μ
  let S : Fin 3 → ℕ := fun j => (L ∘ σ) j.succ
  obtain ⟨ι, _, lam, hlam_nn, _, hsum⟩ :=
    exists_hilbertBasis_eigenvalues_spatialPhysicalWilsonTransfer N S hβ
  refine ⟨ι, lam, hlam_nn, fun m _ => ?_⟩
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
  have hZ : partitionFunction N (Fin.cons m S) β =
      partitionFunction N (Function.update L μ m) β := by
    calc partitionFunction N (Fin.cons m S) β
        = partitionFunction N ((Function.update L μ m) ∘ σ) β :=
            partitionFunction_congr hdim_eq β
      _ = partitionFunction N (Function.update L μ m) β :=
            partitionFunction_comp_perm N σ (Function.update L μ m) β
  rw [← hZ]
  exact hsum m

/-- Universal periodic axis-doubling submultiplicativity
`Z_N(L[μ := 2 * b]; β) ≤ Z_N(L[μ := b]; β)^2` for every `b ≥ 1` and `β ≥ 0`. -/
theorem partitionFunction_update_two_mul_le_sq
    (N : ℕ) (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    (μ : Fin 4) (b : ℕ) [NeZero b] {β : ℝ} (hβ : 0 ≤ β) :
    partitionFunction N (Function.update L μ (2 * b)) β ≤
      (partitionFunction N (Function.update L μ b) β) ^ 2 := by
  obtain ⟨ι, lam, hlam_nn, hsum⟩ := hasSum_update_axis_eigenvalues N L μ hβ
  have h1 := hsum b
  have h2 := hsum (2 * b)
  let c : ι → ℝ := fun j => (lam j) ^ b
  have hc_nn : ∀ j, 0 ≤ c j := fun j => pow_nonneg (hlam_nn j) b
  have hfn2 : (fun j : ι => (lam j) ^ (2 * b)) = fun j => (c j) ^ 2 := by
    funext j; dsimp only [c]; rw [← pow_mul, mul_comm]
  have h2_c : HasSum (fun j => (c j) ^ 2)
      (partitionFunction N (Function.update L μ (2 * b)) β) := hfn2 ▸ h2
  have hfin : ∀ F : Finset ι, (∑ j ∈ F, (c j) ^ 2) ≤ (∑ j ∈ F, c j) ^ 2 :=
    fun F => Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => hc_nn j
  exact le_of_tendsto_of_tendsto h2_c (h1.pow 2) (Eventually.of_forall hfin)

/-- Specific-volume periodic torus pressure `(∏ μ, L μ)⁻¹ log Z_N(L; β)`. -/
noncomputable def torusPressure (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) : ℝ :=
  Real.log (partitionFunction N L β) / (∏ μ : Fin 4, (L μ : ℝ))

/-- Doubling any spacetime axis `μ : Fin 4` (`L μ ↦ 2 * L μ`) monotonically decreases the
periodic torus pressure for all `L μ ≥ 1` and `β ≥ 0`. -/
theorem torusPressure_update_two_mul_le
    (N : ℕ) (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    (μ : Fin 4) {β : ℝ} (hβ : 0 ≤ β) :
    torusPressure N (Function.update L μ (2 * L μ)) β ≤ torusPressure N L β := by
  have hZ2_pos := partitionFunction_pos N (Function.update L μ (2 * L μ)) β
  have hle := partitionFunction_update_two_mul_le_sq N L μ (L μ) hβ
  have hself : Function.update L μ (L μ) = L := Function.update_eq_self μ L
  rw [partitionFunction_congr hself β] at hle
  have hlog := Real.log_le_log hZ2_pos hle
  rw [Real.log_pow] at hlog
  push_cast at hlog
  unfold torusPressure
  have hvol_pos : (0 : ℝ) < ∏ ν : Fin 4, (L ν : ℝ) :=
    Finset.prod_pos fun ν _ => Nat.cast_pos.mpr (NeZero.pos (L ν))
  have hvol_two : (∏ ν : Fin 4, (Function.update L μ (2 * L μ) ν : ℝ)) =
      2 * (∏ ν : Fin 4, (L ν : ℝ)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ μ),
      ← Finset.mul_prod_erase Finset.univ (fun ν => (L ν : ℝ)) (Finset.mem_univ μ),
      Function.update_self]
    have herase : (∏ ν ∈ Finset.univ.erase μ, (Function.update L μ (2 * L μ) ν : ℝ)) =
        ∏ ν ∈ Finset.univ.erase μ, (L ν : ℝ) :=
      Finset.prod_congr rfl fun ν hν => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hν)]
    rw [herase]
    push_cast; ring
  rw [hvol_two]
  have hdiv : Real.log (partitionFunction N (Function.update L μ (2 * L μ)) β) /
      (2 * ∏ ν : Fin 4, (L ν : ℝ)) =
      ((1 / 2 : ℝ) * Real.log (partitionFunction N (Function.update L μ (2 * L μ)) β)) /
        (∏ ν : Fin 4, (L ν : ℝ)) := by ring
  rw [hdiv]
  exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hvol_pos)

end TruthMines.Core.MeasureTheory.GaugeTheory
