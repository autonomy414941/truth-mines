module

public import TruthMines.YangMills4DMassGap.CombGaugeSmallFieldAndTorellonBridge

/-!
# Periodic-Torus Toron Flat-Connection Moduli & Bakry–Émery Obstruction, 4D RG Coarse Block-Plaquette & Block-Link Small-Field Stability, and Non-Perturbative `SU(N)`-to-Maxwell Action Linearization

Advances the non-perturbative weak-coupling (`β → ∞`) analysis of four-dimensional `SU(N)` (`N ≥ 2`)
Wilson lattice gauge theory on periodic 4D tori in three tightly connected directions:

1. **Exact Periodic-Torus Flat-Connection (`Toron`) Moduli Space & Weak-Coupling Bakry–Émery /
   Log-Concavity Obstruction on Gauge-Fixed `SU(N)` Configurations (`toronFlatConfig`,
   `cartanDiagSUN`, `toronFlatConfig_combGauge_and_flatness_iff`,
   `combGauge_toronModuli_and_bakryEmery_obstruction`)**:
   - Constructs the wrapping-slice holonomy configuration `toronFlatConfig W` (`W : Fin 4 → SUN N`),
     proving that `toronFlatConfig W` is an exact fixed point of `combGaugeFix`
     (`combGaugeFix (toronFlatConfig W) = toronFlatConfig W`), carries winding-`1` Polyakov /
     torellon invariant `axisPolyakovLoopC μ x (toronFlatConfig W) = Tr(W μ) / N` across all sites
     `x` and axes `μ`, concentrates all 4D curvature onto corner plaquettes as the exact group
     commutator `W μ * W ν * (W μ)⁻¹ * (W ν)⁻¹`, and satisfies
     `wilsonAction β (toronFlatConfig W) = 0 ↔ ∀ μ < ν, W μ * W ν = W ν * W μ` (`β > 0`).
   - Proves two non-perturbative weak-coupling obstructions on periodic 4D `SU(N)` tori:
     (i) even after complete comb-tree gauge fixing (`combGaugeFix U = U`), `wilsonAction β`
     admits a continuous `4`-parameter gauge-inequivalent zero-action flat toron valley (`S_W = 0`,
     all directional derivatives/Hessians `= 0`, macroscopic wrapping-link deviation
     `‖U e - I_N‖_F² = 8` at `θ = π`); and
     (ii) even after additionally freezing all wrapping boundary links to `I_N` (eliminating both
     all `|Λ_L| - 1` local gauge zero modes and all 4D toron modes), varying an interior non-tree
     link along `cartanDiagSUN` yields exact second derivative `-(12 β / N) < 0` at the critical
     geodesic midpoint `θ = π`, so `Hess(S_W(β)) + Ric_{SU(N)}` takes strictly negative values
     `-(12 β / N) + N < 0` (`→ -∞` as `β → ∞`) for all `β > N² / 12`, ruling out global single-scale
     Bakry–Émery / Brascamp–Lieb log-concavity above `β = N² / 12`.

2. **4D Renormalization-Group (`b × b`) Coarse Block Plaquette `O_N(b⁴ / β)` / `O_N(b⁸ / β²)`
   Scaling & Balaban Block-Averaged Coarse-Link Small-Field Invertibility
   (`coarseBlockPlaquetteHolonomy`, `blockSquarePlaquettes`, `rgBlockAveragedMatrix`,
   `stapled7LinkPaths`, `coarseBlockPlaquette_stokes_and_peierls_concentration`,
   `rgBlockAveragedMatrix_smallField_invertibility_and_staple_concentration`)**:
   - Proves exact local `SU(N)` gauge covariance and the deterministic non-Abelian surface Stokes
     bound for `b × b` coarse block plaquettes, deducing `O_N(b⁴ / β)` variance, `O_N(b⁸ / β²)`
     fourth-moment scaling (isolating the 4D RG small-field blocking regime `b⁴ ≪ β`), and
     single-plane Peierls sub-Gaussian tail decay `≤ exp(stage1CancelRate N · b² - β δ / (2 N b²))`.
   - Proves deterministic Balaban RG block-averaging stability: whenever a finite family of
     parallel-transport paths `V : ι → SUN N` lies within Frobenius radius `√ε < 1` of `V a₀`, the
     averaged matrix `Ū = rgBlockAveragedMatrix V` satisfies `frobNormSq (star Ū * Ū - 1) ≤ 9 ε`
     and is strictly invertible (`IsUnit Ū` and `Ū.det ≠ 0`), with non-invertibility / unitary-defect
     events across 7-path 4D stapled block links exponentially suppressed by `O(exp(-c β ε / N))`.

3. **Non-Perturbative `𝔰𝔲(N)` Skew-Hermitian Linearization & `O_N(D_p² / √β)` Convergence of the 4D
   `SU(N)` Wilson Action Density to the Free Maxwell Quadratic Gauge Action
   (`sunSkewProj`, `combLinearFieldStrength`,
   `unitary_skewHermitian_pythagoras_and_plaquette_linearization`,
   `combGauge_nonAbelian_to_maxwell_action_linearization`)**:
   - Proves exact Frobenius Pythagoras `frobNormSq (W.1 - 1) = frobNormSq (sunSkewProj W) +
     frobNormSq ((W.1 - 1) - sunSkewProj W)` with quartic symmetric remainder `≤ (1/4) ‖W - 1‖_F⁴`
     on `SU(N)` and deterministic 4-link curvature linearization
     `‖(U_p - I_N) - F_lin(V, p)‖_F² ≤ 16 ∑_{k : Fin 4} ‖V_{e_k} - I_N‖_F⁴`.
   - Combines comb-sheet Stokes reconstruction with periodic-chessboard Peierls fourth moments to
     prove that on every even 4D periodic torus (`L α = 2 M α ≥ 4`, `1 ≤ β`, `ln β ≤ L_1, L_2, L_3`)
     and every non-wrapping plaquette `p` at spatial depth `D_p = (x_1).val + (x_2).val + (x_3).val + 1`
     (uniformly across all Euclidean times `x_0` and all 4D torus volumes `L`), the non-Abelian
     curvature linearizes in `L²(μ_β)` at rate `O_N(D_p⁴ / β²)` (subleading to `Θ_N(1 / β)`), and
     even after multiplying by `β → ∞`, the `L¹(μ_β)` discrepancy between the non-Abelian Wilson
     plaquette action `β (1 - Re Tr(U_p) / N)` and the quadratic Maxwell action
     `(β / (2 N)) ‖F_lin(combGaugeFix U, p)‖_F²` vanishes as `O_N(D_p² / √β) + O_N(D_p⁴ / β) → 0`.
-/

@[expose] public section

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Matrix Filter Topology
open scoped BigOperators

/-! ## Section 1: Exact Periodic-Torus Flat-Connection (`Toron`) Moduli Space & Weak-Coupling
Bakry–Émery / Log-Concavity Obstruction on Gauge-Fixed `SU(N)` Configurations -/

/-- Wrapping-slice holonomy configuration placing `W μ ∈ SU(N)` on the periodic wrap slice
`(x μ).val + 1 = L μ` along each spacetime axis `μ : Fin 4` and `1` on all interior links. -/
def toronFlatConfig {N : ℕ} {L : Fin 4 → ℕ} (W : Fin 4 → SUN N) : GaugeConfig N L :=
  fun e => if (e.1 e.2).val + 1 = L e.2 then W e.2 else 1

/-- Explicit 1-parameter Cartan subgroup `diag(e^{i θ}, e^{-i θ}, 1, ..., 1) ∈ SU(N)` (`N ≥ 2`),
satisfying unitarity, unit determinant, group homomorphism `θ₁ + θ₂ ↦ g(θ₁) g(θ₂)`, and
closed-form trace `(N - 2) + 2 cos θ`. -/
noncomputable def cartanDiagSUN {N : ℕ} (hN : 2 ≤ N) (θ : ℝ) : SUN N :=
  ⟨Matrix.diagonal (fun j : Fin N =>
      if j.val = 0 then Complex.exp (Complex.I * (θ : ℂ))
      else if j.val = 1 then Complex.exp (-(Complex.I * (θ : ℂ)))
      else 1), by
    let entry : Fin N → ℂ := fun j =>
      if j.val = 0 then Complex.exp (Complex.I * (θ : ℂ))
      else if j.val = 1 then Complex.exp (-(Complex.I * (θ : ℂ)))
      else 1
    have hent_unit : ∀ j : Fin N, entry j * star (entry j) = 1 := by
      intro j
      dsimp only [entry]
      by_cases hj0 : j.val = 0
      · simp only [hj0, ↓reduceIte]
        rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
          ← Complex.exp_add]
        simp
      · simp only [hj0, ↓reduceIte]
        by_cases hj1 : j.val = 1
        · simp only [hj1, ↓reduceIte]
          rw [Complex.star_def, ← Complex.exp_conj, map_neg, map_mul, Complex.conj_I,
            Complex.conj_ofReal, ← Complex.exp_add]
          simp
        · simp [hj1]
    rw [Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff]
      change Matrix.diagonal entry * star (Matrix.diagonal entry) = 1
      have hstar : star (Matrix.diagonal entry) = Matrix.diagonal (fun j => star (entry j)) := by
        ext a b
        by_cases hab : a = b
        · subst hab; simp [Matrix.star_apply, Matrix.diagonal]
        · simp [Matrix.star_apply, Matrix.diagonal_apply_ne _ hab,
            Matrix.diagonal_apply_ne _ (Ne.symm hab)]
      rw [hstar, Matrix.diagonal_mul_diagonal]
      ext a b
      by_cases hab : a = b
      · subst hab
        rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        exact hent_unit a
      · rw [Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]
    · change (Matrix.diagonal entry).det = 1
      rw [Matrix.det_diagonal]
      let i0 : Fin N := ⟨0, by omega⟩
      let i1 : Fin N := ⟨1, by omega⟩
      have hi01 : i0 ≠ i1 := fun h => by
        have hv := congrArg Fin.val h; dsimp only [i0, i1] at hv; omega
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
      have hi1_mem : i1 ∈ (Finset.univ : Finset (Fin N)).erase i0 :=
        Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩
      rw [← Finset.mul_prod_erase _ _ hi1_mem]
      have hrest : ∀ j ∈ ((Finset.univ : Finset (Fin N)).erase i0).erase i1,
          entry j = 1 := by
        intro j hj
        have hj1 : j ≠ i1 := (Finset.mem_erase.mp hj).1
        have hj0 : j ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have hv0 : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
        have hv1 : j.val ≠ 1 := fun h => hj1 (Fin.ext h)
        simp [entry, hv0, hv1]
      rw [Finset.prod_eq_one hrest, mul_one]
      have he0 : entry i0 = Complex.exp (Complex.I * (θ : ℂ)) := by simp [entry, i0]
      have he1 : entry i1 = Complex.exp (-(Complex.I * (θ : ℂ))) := by simp [entry, i1]
      rw [he0, he1, ← Complex.exp_add]
      simp⟩

private theorem cartanDiagSUN_comm {N : ℕ} (hN : 2 ≤ N) (θ₁ θ₂ : ℝ) :
    cartanDiagSUN hN θ₁ * cartanDiagSUN hN θ₂ =
      cartanDiagSUN hN θ₂ * cartanDiagSUN hN θ₁ := by
  apply Subtype.ext
  unfold cartanDiagSUN
  change Matrix.diagonal _ * Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; funext j; exact mul_comm _ _

private theorem cartanDiagSUN_trace_and_frobNormSq {N : ℕ} (hN : 2 ≤ N) (θ : ℝ) :
    (cartanDiagSUN hN θ).1.trace =
        ((((N - 2 : ℕ) : ℝ) + 2 * Real.cos θ : ℝ) : ℂ) ∧
      ((cartanDiagSUN hN θ).1.trace).re = ((N - 2 : ℕ) : ℝ) + 2 * Real.cos θ ∧
      frobNormSq ((cartanDiagSUN hN θ).1 - 1) = 4 * (1 - Real.cos θ) := by
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := fun h => by
    have hv := congrArg Fin.val h; dsimp only [i0, i1] at hv; omega
  let entry : Fin N → ℂ := fun j =>
    if j.val = 0 then Complex.exp (Complex.I * (θ : ℂ))
    else if j.val = 1 then Complex.exp (-(Complex.I * (θ : ℂ)))
    else 1
  have htr : (cartanDiagSUN hN θ).1.trace =
      ((((N - 2 : ℕ) : ℝ) + 2 * Real.cos θ : ℝ) : ℂ) := by
    have hval : (cartanDiagSUN hN θ).1 = Matrix.diagonal entry := rfl
    rw [hval, Matrix.trace_diagonal]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
    have hi1_mem : i1 ∈ (Finset.univ : Finset (Fin N)).erase i0 :=
      Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩
    rw [← Finset.add_sum_erase _ _ hi1_mem]
    have hrest : ∀ j ∈ ((Finset.univ : Finset (Fin N)).erase i0).erase i1,
        entry j = 1 := by
      intro j hj
      have hj1 : j ≠ i1 := (Finset.mem_erase.mp hj).1
      have hj0 : j ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      have hv0 : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
      have hv1 : j.val ≠ 1 := fun h => hj1 (Fin.ext h)
      simp [entry, hv0, hv1]
    rw [Finset.sum_congr rfl hrest, Finset.sum_const,
      Finset.card_erase_of_mem hi1_mem,
      Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
    have he0 : entry i0 = Complex.exp (Complex.I * (θ : ℂ)) := by simp [entry, i0]
    have he1 : entry i1 = Complex.exp (-(Complex.I * (θ : ℂ))) := by simp [entry, i1]
    rw [he0, he1]
    have hexp_sum :
        Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-(Complex.I * (θ : ℂ))) =
          ((2 * Real.cos θ : ℝ) : ℂ) := by
      rw [mul_comm Complex.I (θ : ℂ), ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I]
      push_cast
      rw [Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos]
      ring
    rw [nsmul_eq_mul, mul_one, show N - 1 - 1 = N - 2 by omega]
    calc Complex.exp (Complex.I * (θ : ℂ)) +
          (Complex.exp (-(Complex.I * (θ : ℂ))) + ((N - 2 : ℕ) : ℂ))
        = (Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-(Complex.I * (θ : ℂ)))) +
            ((N - 2 : ℕ) : ℂ) := by ring
      _ = ((2 * Real.cos θ : ℝ) : ℂ) + ((N - 2 : ℕ) : ℂ) := by rw [hexp_sum]
      _ = ((((N - 2 : ℕ) : ℝ) + 2 * Real.cos θ : ℝ) : ℂ) := by push_cast; ring
  have hre : ((cartanDiagSUN hN θ).1.trace).re = ((N - 2 : ℕ) : ℝ) + 2 * Real.cos θ := by
    rw [htr, Complex.ofReal_re]
  have hfrob : frobNormSq ((cartanDiagSUN hN θ).1 - 1) = 4 * (1 - Real.cos θ) := by
    have hN1 : 1 ≤ N := by omega
    have hNr_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdef := plaquetteDefect_eq_frobNormSq_div hN1 (cartanDiagSUN hN θ)
    rw [hre] at hdef
    have hcast : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := Nat.cast_sub hN
    rw [hcast] at hdef
    have h2N : (2 * (N : ℝ)) ≠ 0 := by positivity
    field_simp [hNr_ne, h2N] at hdef
    linarith
  exact ⟨htr, hre, hfrob⟩

private theorem axisLineHolonomy_toronFlatConfig_of_lt {N : ℕ} {L : Fin 4 → ℕ}
    [∀ α, NeZero (L α)] (W : Fin 4 → SUN N) (μ : Fin 4) (x : Site4D L)
    (hx0 : (x μ).val = 0) :
    ∀ {k : ℕ}, k < L μ → axisLineHolonomy μ x (toronFlatConfig W) k = 1 := by
  intro k hk
  induction k with
  | zero => rfl
  | succ m ih =>
      have hm_lt : m < L μ := Nat.lt_of_succ_lt hk
      change axisLineHolonomy μ x (toronFlatConfig W) m *
          toronFlatConfig W (Function.update x μ (x μ + (m : ZMod (L μ))), μ) = 1
      rw [ih hm_lt, one_mul]
      unfold toronFlatConfig
      dsimp only
      have hx_eq0 : x μ = 0 := by
        rw [← ZMod.natCast_zmod_val (x μ), hx0, Nat.cast_zero]
      have hne : (x μ + (m : ZMod (L μ))).val + 1 ≠ L μ := by
        rw [hx_eq0, zero_add, ZMod.val_natCast_of_lt hm_lt]; omega
      simp [hne]

private theorem axisLineHolonomy_toronFlatConfig_full_at_zero {N : ℕ} {L : Fin 4 → ℕ}
    [∀ α, NeZero (L α)] (W : Fin 4 → SUN N) (μ : Fin 4) (x : Site4D L)
    (hx0 : (x μ).val = 0) :
    axisLineHolonomy μ x (toronFlatConfig W) (L μ) = W μ := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne (L μ))
  have hm_lt : m < L μ := by omega
  conv_lhs => rw [hm]
  change axisLineHolonomy μ x (toronFlatConfig W) m *
      toronFlatConfig W (Function.update x μ (x μ + (m : ZMod (L μ))), μ) = W μ
  rw [axisLineHolonomy_toronFlatConfig_of_lt W μ x hx0 hm_lt, one_mul]
  unfold toronFlatConfig
  dsimp only
  have hx_eq0 : x μ = 0 := by
    rw [← ZMod.natCast_zmod_val (x μ), hx0, Nat.cast_zero]
  have hval : (x μ + (m : ZMod (L μ))).val + 1 = L μ := by
    rw [hx_eq0, zero_add, ZMod.val_natCast_of_lt hm_lt]; omega
  simp [hval]

private theorem axisLineHolonomy_add {N : ℕ} {L : Fin 4 → ℕ}
    (μ : Fin 4) (x : Site4D L) (U : GaugeConfig N L) (a b : ℕ) :
    axisLineHolonomy μ x U (a + b) =
      axisLineHolonomy μ x U a *
        axisLineHolonomy μ (Function.update x μ (x μ + (a : ZMod (L μ)))) U b := by
  induction b with
  | zero =>
      simp [axisLineHolonomy]
  | succ k ih =>
      rw [Nat.add_succ]
      change axisLineHolonomy μ x U (a + k) *
          U (Function.update x μ (x μ + ((a + k : ℕ) : ZMod (L μ))), μ) =
        axisLineHolonomy μ x U a *
          (axisLineHolonomy μ (Function.update x μ (x μ + (a : ZMod (L μ)))) U k *
            U (Function.update (Function.update x μ (x μ + (a : ZMod (L μ)))) μ
                ((Function.update x μ (x μ + (a : ZMod (L μ)))) μ + (k : ZMod (L μ))), μ))
      rw [ih, mul_assoc]
      congr 2
      rw [Function.update_self, Function.update_idem]
      refine congrArg (fun z => U (Function.update x μ z, μ)) ?_
      push_cast; ring

private theorem combGaugeMap_eq_one_and_fix_eq_self_of_tree {N : ℕ} {L : Fin 4 → ℕ}
    [∀ α, NeZero (L α)] {U : GaugeConfig N L}
    (htree : ∀ e : Link4D L, isCombTreeLink e = true → U e = 1) :
    combGaugeMap U = (fun _ => 1) ∧ combGaugeFix U = U := by
  have hhol1 : ∀ (μ : Fin 4) (y : Site4D L),
      (y μ).val = 0 → (∀ ν : Fin 4, μ < ν → (y ν).val = 0) →
        ∀ {k : ℕ}, k < L μ → axisLineHolonomy μ y U k = 1 := by
    intro μ y hy0 hgt k hk
    induction k with
    | zero => rfl
    | succ m ih =>
        have hm_lt : m < L μ := Nat.lt_of_succ_lt hk
        change axisLineHolonomy μ y U m *
            U (Function.update y μ (y μ + (m : ZMod (L μ))), μ) = 1
        rw [ih hm_lt, one_mul]
        refine htree _ ?_
        rw [isCombTreeLink_iff]
        dsimp only
        have hy_eq0 : y μ = 0 := by
          rw [← ZMod.natCast_zmod_val (y μ), hy0, Nat.cast_zero]
        refine ⟨?_, fun ν hμν => ?_⟩
        · rw [Function.update_self, hy_eq0, zero_add, ZMod.val_natCast_of_lt hm_lt]
          exact hk
        · rw [Function.update_of_ne (ne_of_gt hμν)]
          exact hgt ν hμν
  have hzero_val : ∀ α : Fin 4, ((0 : Site4D L) α).val = 0 := fun _ => ZMod.val_zero
  have hmap : combGaugeMap U = fun _ => 1 := by
    funext x
    unfold combGaugeMap
    dsimp only
    let s1 : Site4D L := Function.update (0 : Site4D L) 0 (x 0)
    let s2 : Site4D L := Function.update s1 1 (x 1)
    let s3 : Site4D L := Function.update s2 2 (x 2)
    have h0 : axisLineHolonomy 0 (0 : Site4D L) U (x 0).val = 1 :=
      hhol1 0 0 (hzero_val 0) (fun ν _ => hzero_val ν) (ZMod.val_lt (x 0))
    have h1 : axisLineHolonomy 1 s1 U (x 1).val = 1 := by
      refine hhol1 1 s1 ?_ (fun ν hν => ?_) (ZMod.val_lt (x 1))
      · dsimp only [s1]; rw [Function.update_of_ne (by decide)]; exact hzero_val 1
      · dsimp only [s1]
        rw [Function.update_of_ne (ne_of_gt (lt_trans (by decide : (0 : Fin 4) < 1) hν))]
        exact hzero_val ν
    have h2 : axisLineHolonomy 2 s2 U (x 2).val = 1 := by
      refine hhol1 2 s2 ?_ (fun ν hν => ?_) (ZMod.val_lt (x 2))
      · dsimp only [s2, s1]
        rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
        exact hzero_val 2
      · dsimp only [s2, s1]
        rw [Function.update_of_ne (ne_of_gt (lt_trans (by decide : (1 : Fin 4) < 2) hν)),
          Function.update_of_ne (ne_of_gt (lt_trans (by decide : (0 : Fin 4) < 2) hν))]
        exact hzero_val ν
    have h3 : axisLineHolonomy 3 s3 U (x 3).val = 1 := by
      refine hhol1 3 s3 ?_ (fun ν hν => absurd hν (by fin_cases ν <;> decide)) (ZMod.val_lt (x 3))
      dsimp only [s3, s2, s1]
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide)]
      exact hzero_val 3
    change axisLineHolonomy 0 0 U (x 0).val *
      axisLineHolonomy 1 s1 U (x 1).val *
      axisLineHolonomy 2 s2 U (x 2).val *
      axisLineHolonomy 3 s3 U (x 3).val = 1
    rw [h0, h1, h2, h3]
    group
  refine ⟨hmap, ?_⟩
  unfold combGaugeFix
  rw [hmap]
  funext e
  unfold gaugeTransform
  simp

/-- **Exact Comb-Gauge Fixed Point, Polyakov Invariants, Corner-Commutator Curvature, and
Flat-Connection Moduli Equivalence (`↔`) for `toronFlatConfig`**:
For every `W : Fin 4 → SUN N` on a 4D periodic torus `L` (`∀ α, 2 ≤ L α`):
1. `toronFlatConfig W` equals `1` on all `|Λ_L| - 1` comb-tree links, has trivial comb transport
   `combGaugeMap (toronFlatConfig W) = 1`, and is a fixed point
   `combGaugeFix (toronFlatConfig W) = toronFlatConfig W`.
2. At every site `x : Site4D L` and along every spacetime axis `μ : Fin 4`,
   `axisPolyakovLoopC μ x (toronFlatConfig W) = (W μ).1.trace / N` (with exact matrix holonomy
   `axisLineHolonomy μ x (toronFlatConfig W) (L μ) = W μ` whenever `(x μ).val = 0`).
3. Every plaquette `p = ⟨(y, μ, ν), hμν⟩` has holonomy equal to `1` away from the `(μ, ν)` wrap
   corner and equal to the group commutator `W μ * W ν * (W μ)⁻¹ * (W ν)⁻¹` on the corner slice
   `(y μ).val + 1 = L μ ∧ (y ν).val + 1 = L ν`.
4. For `N ≥ 1` and `0 < β`, `toronFlatConfig W` is a zero-action global minimum of the 4D Wilson
   action (`wilsonAction β (toronFlatConfig W) = 0`) **if and only if** the four holonomies
   pairwise commute (`∀ μ ν : Fin 4, μ < ν → W μ * W ν = W ν * W μ`). -/
theorem toronFlatConfig_combGauge_and_flatness_iff {N : ℕ}
    {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] (hL2 : ∀ α : Fin 4, 2 ≤ L α)
    (W : Fin 4 → SUN N) :
    ((∀ e : Link4D L, isCombTreeLink e = true → toronFlatConfig W e = 1) ∧
      combGaugeMap (L := L) (toronFlatConfig W) = (fun _ => 1) ∧
      combGaugeFix (L := L) (toronFlatConfig W) = toronFlatConfig W) ∧
    (∀ (μ : Fin 4) (x : Site4D L),
      ((x μ).val = 0 → axisLineHolonomy μ x (toronFlatConfig W) (L μ) = W μ) ∧
        axisPolyakovLoopC μ x (toronFlatConfig W) = ((W μ).1.trace) / (N : ℂ)) ∧
    (∀ p : Plaquette4D L,
      plaquetteHolonomy (toronFlatConfig W) p =
        if (p.1.1 p.1.2.1).val + 1 = L p.1.2.1 ∧ (p.1.1 p.1.2.2).val + 1 = L p.1.2.2 then
          W p.1.2.1 * W p.1.2.2 * (W p.1.2.1)⁻¹ * (W p.1.2.2)⁻¹
        else 1) ∧
    (1 ≤ N → ∀ {β : ℝ}, 0 < β →
      (wilsonAction β (toronFlatConfig (L := L) W) = 0 ↔
        ∀ μ ν : Fin 4, μ < ν → W μ * W ν = W ν * W μ)) := by
  have htree : ∀ e : Link4D L, isCombTreeLink e = true → toronFlatConfig W e = 1 := by
    intro e he
    have hlt := ((isCombTreeLink_iff e).mp he).1
    unfold toronFlatConfig
    have hne : (e.1 e.2).val + 1 ≠ L e.2 := ne_of_lt hlt
    simp [hne]
  rcases combGaugeMap_eq_one_and_fix_eq_self_of_tree (L := L) htree with ⟨hmap, hfix⟩
  have hpoly : ∀ (μ : Fin 4) (x : Site4D L),
      ((x μ).val = 0 → axisLineHolonomy μ x (toronFlatConfig W) (L μ) = W μ) ∧
        axisPolyakovLoopC μ x (toronFlatConfig W) = ((W μ).1.trace) / (N : ℂ) := by
    intro μ x
    refine ⟨axisLineHolonomy_toronFlatConfig_full_at_zero W μ x, ?_⟩
    let x0 : Site4D L := Function.update x μ 0
    have hx0_val : (x0 μ).val = 0 := by
      dsimp only [x0]; rw [Function.update_self, ZMod.val_zero]
    let k : ℕ := (x μ).val
    have hk_lt : k < L μ := ZMod.val_lt (x μ)
    have hx_eq : Function.update x0 μ (x0 μ + (k : ZMod (L μ))) = x := by
      dsimp only [x0, k]
      rw [Function.update_self, zero_add, ZMod.natCast_zmod_val, Function.update_idem,
        Function.update_eq_self]
    have hsplit1 :
        axisLineHolonomy μ x0 (toronFlatConfig W) (k + L μ) =
          axisLineHolonomy μ x0 (toronFlatConfig W) k *
            axisLineHolonomy μ x (toronFlatConfig W) (L μ) := by
      rw [axisLineHolonomy_add μ x0 (toronFlatConfig W) k (L μ), hx_eq]
    have hsplit2 :
        axisLineHolonomy μ x0 (toronFlatConfig W) (L μ + k) =
          axisLineHolonomy μ x0 (toronFlatConfig W) (L μ) *
            axisLineHolonomy μ x0 (toronFlatConfig W) k := by
      rw [axisLineHolonomy_add μ x0 (toronFlatConfig W) (L μ) k]
      have hwrap : Function.update x0 μ (x0 μ + ((L μ : ℕ) : ZMod (L μ))) = x0 := by
        rw [ZMod.natCast_self, add_zero, Function.update_eq_self]
      rw [hwrap]
    have h1_k : axisLineHolonomy μ x0 (toronFlatConfig W) k = 1 :=
      axisLineHolonomy_toronFlatConfig_of_lt W μ x0 hx0_val hk_lt
    have hW_full : axisLineHolonomy μ x0 (toronFlatConfig W) (L μ) = W μ :=
      axisLineHolonomy_toronFlatConfig_full_at_zero W μ x0 hx0_val
    have heq_hol : axisLineHolonomy μ x (toronFlatConfig W) (L μ) = W μ := by
      rw [Nat.add_comm] at hsplit1
      rw [hsplit2, h1_k, hW_full, one_mul, mul_one] at hsplit1
      exact hsplit1.symm
    unfold axisPolyakovLoopC
    rw [heq_hol]
  have hplaq : ∀ p : Plaquette4D L,
      plaquetteHolonomy (toronFlatConfig W) p =
        if (p.1.1 p.1.2.1).val + 1 = L p.1.2.1 ∧ (p.1.1 p.1.2.2).val + 1 = L p.1.2.2 then
          W p.1.2.1 * W p.1.2.2 * (W p.1.2.1)⁻¹ * (W p.1.2.2)⁻¹
        else 1 := by
    intro p
    rcases p with ⟨⟨y, μ, ν⟩, hμν⟩
    dsimp only at hμν ⊢
    have hne : μ ≠ ν := ne_of_lt hμν
    unfold plaquetteHolonomy toronFlatConfig
    dsimp only
    have hsh_μ : (shiftSite y μ) ν = y ν := by
      unfold shiftSite; exact Function.update_of_ne hne.symm _ y
    have hsh_ν : (shiftSite y ν) μ = y μ := by
      unfold shiftSite; exact Function.update_of_ne hne _ y
    simp only [hsh_μ, hsh_ν]
    by_cases h1 : (y μ).val + 1 = L μ <;> by_cases h2 : (y ν).val + 1 = L ν
    · simp [h1, h2]
    · simp only [h1, h2, and_false, ↓reduceIte]; group
    · simp only [h1, h2, false_and, ↓reduceIte]; group
    · simp only [h1, h2, false_and, ↓reduceIte]; group
  refine ⟨⟨htree, hmap, hfix⟩, hpoly, hplaq, ?_⟩
  intro hN1 β hβ
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  constructor
  · intro hact0 μ ν hμν
    have hterm_nn : ∀ q : Plaquette4D L,
        0 ≤ 1 - (plaquetteHolonomy (toronFlatConfig W) q).1.trace.re / (N : ℝ) := by
      intro q
      rw [plaquetteDefect_eq_frobNormSq_div hN1]
      exact div_nonneg (frobNormSq_nonneg _) (by positivity)
    unfold wilsonAction at hact0
    have hsum0 :
        (∑ q : Plaquette4D L,
          (1 - (plaquetteHolonomy (toronFlatConfig W) q).1.trace.re / (N : ℝ))) = 0 :=
      (mul_eq_zero.mp hact0).resolve_left (ne_of_gt hβ)
    have hall0 : ∀ q : Plaquette4D L,
        1 - (plaquetteHolonomy (toronFlatConfig W) q).1.trace.re / (N : ℝ) = 0 := by
      intro q
      exact (Finset.sum_eq_zero_iff_of_nonneg fun r _ => hterm_nn r).mp hsum0 q (Finset.mem_univ q)
    let y_corner : Site4D L := fun α => (((L α - 1 : ℕ) : ZMod (L α)))
    have hy_val : ∀ α : Fin 4, (y_corner α).val + 1 = L α := by
      intro α
      have hLα := hL2 α
      dsimp only [y_corner]
      rw [ZMod.val_natCast_of_lt (by omega : L α - 1 < L α)]
      omega
    let p_c : Plaquette4D L := ⟨(y_corner, μ, ν), hμν⟩
    have hp0 := hall0 p_c
    rw [plaquetteDefect_eq_frobNormSq_div hN1] at hp0
    have hfrob0 : frobNormSq ((plaquetteHolonomy (toronFlatConfig W) p_c).1 - 1) = 0 := by
      have h2N : (2 * (N : ℝ)) ≠ 0 := by positivity
      exact (div_eq_zero_iff.mp hp0).resolve_right h2N
    rw [hplaq p_c] at hfrob0
    dsimp only [p_c] at hfrob0
    simp only [hy_val μ, hy_val ν, and_self, ↓reduceIte] at hfrob0
    let C : SUN N := W μ * W ν * (W μ)⁻¹ * (W ν)⁻¹
    have hC1 : C = 1 := by
      apply Subtype.ext
      ext a b
      have hsum_ab :
          (∑ i : Fin N, ∑ j : Fin N, ‖(C.1 - 1) i j‖ ^ 2) = 0 := hfrob0
      have hrow0 : (∑ j : Fin N, ‖(C.1 - 1) a j‖ ^ 2) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
          Finset.sum_nonneg fun j _ => sq_nonneg _).mp hsum_ab a (Finset.mem_univ a)
      have hent0 : ‖(C.1 - 1) a b‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp hrow0 b (Finset.mem_univ b)
      have hn0 : ‖(C.1 - 1) a b‖ = 0 := sq_eq_zero_iff.mp hent0
      exact sub_eq_zero.mp (norm_eq_zero.mp hn0)
    calc W μ * W ν
        = C * (W ν * W μ) := by dsimp only [C]; group
      _ = W ν * W μ := by rw [hC1, one_mul]
  · intro hcomm
    unfold wilsonAction
    have hsum0 :
        (∑ q : Plaquette4D L,
          (1 - (plaquetteHolonomy (toronFlatConfig W) q).1.trace.re / (N : ℝ))) = 0 := by
      refine Finset.sum_eq_zero fun q _ => ?_
      rw [hplaq q]
      have hcomm_q :
          W q.1.2.1 * W q.1.2.2 * (W q.1.2.1)⁻¹ * (W q.1.2.2)⁻¹ = 1 := by
        rw [hcomm q.1.2.1 q.1.2.2 q.2]
        group
      rw [hcomm_q, ite_self]
      change 1 - ((1 : Matrix (Fin N) (Fin N) ℂ)).trace.re / (N : ℝ) = 0
      rw [Matrix.trace_one, Fintype.card_fin]
      simp [ne_of_gt hNr_pos]
    rw [hsum0, mul_zero]

private theorem card_incidentPlaquettes_eq_six {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hL2 : ∀ μ : Fin 4, 2 ≤ L μ) (e₀ : Link4D L) :
    (incidentPlaquettes e₀).card = 6 := by
  have hsum_real :
      (∑ e : Link4D L, ((incidentPlaquettes e).card : ℝ)) =
        4 * (Fintype.card (Plaquette4D L) : ℝ) := by
    have h := sum_incidentPlaquettes_eq_four_mul hL2 (fun _ => (1 : ℝ))
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using h
  have hsum_nat :
      (∑ e : Link4D L, (incidentPlaquettes e).card) = 4 * Fintype.card (Plaquette4D L) := by
    exact_mod_cast hsum_real
  have hcount : 4 * Fintype.card (Plaquette4D L) = 6 * Fintype.card (Link4D L) := by
    have h32 := three_mul_card_link4D_eq_two_mul_card_plaquette4D L
    omega
  rw [hcount] at hsum_nat
  have h6_sum : (∑ _e : Link4D L, 6) = 6 * Fintype.card (Link4D L) := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm]
  rw [← h6_sum] at hsum_nat
  exact (Finset.sum_eq_sum_iff_of_le fun e _ => card_incidentPlaquettes_le_six e).mp
    hsum_nat e₀ (Finset.mem_univ e₀)

/-- **Non-Perturbative Periodic-Torus Toron Valley & Transverse Interior Comb-Gauge Bakry–Émery
Hessian Obstruction at Weak Coupling (`β > N² / 12`)**:
On every 4D periodic torus `L` (`∀ α, 2 ≤ L α`) and for every `N ≥ 2`:
1. **Continuous `4`-Parameter Zero-Action Toron Moduli Inside `combGaugeFix U = U`**:
   Along `U_toron θ := toronFlatConfig (fun μ => cartanDiagSUN hN (θ μ))` (`θ : Fin 4 → ℝ`),
   `combGaugeFix (U_toron θ) = U_toron θ`, `wilsonAction β (U_toron θ) = 0` for all `β ∈ ℝ`,
   `axisPolyakovLoopC μ 0 (U_toron θ) = ((N - 2) + 2 cos(θ μ)) / N` (gauge-inequivalent to `1`
   whenever `cos(θ μ) ≠ 1`), and at `θ = fun _ => π` every wrapping link has macroscopic `O(1)`
   deviation `frobNormSq ((U_toron (fun _ => π) e).1 - 1) = 8` at zero action cost.
2. **Transverse Interior Comb-Gauge Hessian Sign Reversal & Global Bakry–Émery Failure**:
   There exists an explicit interior non-tree, non-wrapping link `e₀ : Link4D L`
   (`isCombTreeLink e₀ = false ∧ (e₀.1 e₀.2).val + 1 < L e₀.2`) such that along
   `U_int θ := singleLinkMultiplier e₀ (cartanDiagSUN hN θ) * 1`:
   - `combGaugeFix (U_int θ) = U_int θ` and `∀ e, (e.1 e.2).val + 1 = L e.2 → U_int θ e = 1`
     (eliminating all local gauge zero modes and all 4D toron wrapping modes simultaneously);
   - `frobNormSq ((U_int π e₀).1 - 1) = 8`, and `wilsonAction β (U_int θ) = (12 β / N) (1 - cos θ)`
     with exact first derivative `(12 β / N) sin θ` and exact second derivative `(12 β / N) cos θ`;
   - at the critical geodesic midpoint `θ = π` (first derivative `= 0`), the second derivative is
     `-(12 β / N) < 0` (`β > 0`), and adding the `SU(N)` Ricci curvature `(N : ℝ)` along the
     Cartan geodesic (`‖d/dθ cartanDiagSUN‖_F² = 2`, `Ric_{SU(N)} = N`) yields strictly negative
     Bakry–Émery curvature `-(12 β / N) + N < 0` for all `β > N² / 12` (`→ -∞` as `β → ∞`). -/
theorem combGauge_toronModuli_and_bakryEmery_obstruction {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] (hL2 : ∀ α : Fin 4, 2 ≤ L α) :
    let U_toron : (Fin 4 → ℝ) → GaugeConfig N L :=
      fun θ => toronFlatConfig (fun μ => cartanDiagSUN hN (θ μ))
    (∀ (θ : Fin 4 → ℝ) (β : ℝ),
      combGaugeFix (U_toron θ) = U_toron θ ∧
        wilsonAction β (U_toron θ) = 0 ∧
        (∀ μ : Fin 4,
          axisPolyakovLoopC μ 0 (U_toron θ) =
            ((((N - 2 : ℕ) : ℝ) + 2 * Real.cos (θ μ) : ℝ) : ℂ) / (N : ℂ)) ∧
        (∀ e : Link4D L, (e.1 e.2).val + 1 = L e.2 →
          frobNormSq ((U_toron (fun _ => Real.pi) e).1 - 1) = 8)) ∧
    ∃ e₀ : Link4D L,
      isCombTreeLink e₀ = false ∧
      (e₀.1 e₀.2).val + 1 < L e₀.2 ∧
      let U_int : ℝ → GaugeConfig N L :=
        fun θ => singleLinkMultiplier e₀ (cartanDiagSUN hN θ) * (1 : GaugeConfig N L)
      (∀ θ : ℝ,
        combGaugeFix (U_int θ) = U_int θ ∧
          (∀ e : Link4D L, (e.1 e.2).val + 1 = L e.2 → U_int θ e = 1)) ∧
      frobNormSq ((U_int Real.pi e₀).1 - 1) = 8 ∧
      (∀ (β : ℝ) (θ : ℝ),
        wilsonAction β (U_int θ) = ((12 * β) / (N : ℝ)) * (1 - Real.cos θ) ∧
          HasDerivAt (fun t => wilsonAction β (U_int t))
            (((12 * β) / (N : ℝ)) * Real.sin θ) θ ∧
          HasDerivAt (fun t => ((12 * β) / (N : ℝ)) * Real.sin t)
            (((12 * β) / (N : ℝ)) * Real.cos θ) θ) ∧
      (∀ {β : ℝ}, (N : ℝ) ^ 2 / 12 < β →
        ((12 * β) / (N : ℝ)) * Real.sin Real.pi = 0 ∧
          ((12 * β) / (N : ℝ)) * Real.cos Real.pi = -(12 * β) / (N : ℝ) ∧
          ((12 * β) / (N : ℝ)) * Real.cos Real.pi + (N : ℝ) < 0) := by
  intro U_toron
  have hN1 : 1 ≤ N := by omega
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNr_ne : (N : ℝ) ≠ 0 := ne_of_gt hNr_pos
  have htoron : ∀ (θ : Fin 4 → ℝ) (β : ℝ),
      combGaugeFix (U_toron θ) = U_toron θ ∧
        wilsonAction β (U_toron θ) = 0 ∧
        (∀ μ : Fin 4,
          axisPolyakovLoopC μ 0 (U_toron θ) =
            ((((N - 2 : ℕ) : ℝ) + 2 * Real.cos (θ μ) : ℝ) : ℂ) / (N : ℂ)) ∧
        (∀ e : Link4D L, (e.1 e.2).val + 1 = L e.2 →
          frobNormSq ((U_toron (fun _ => Real.pi) e).1 - 1) = 8) := by
    intro θ β
    have hflat := toronFlatConfig_combGauge_and_flatness_iff (N := N) hL2
      (fun μ => cartanDiagSUN hN (θ μ))
    have hact1 : wilsonAction 1 (U_toron θ) = 0 :=
      (hflat.2.2.2 hN1 zero_lt_one).mpr fun μ ν _ => cartanDiagSUN_comm hN (θ μ) (θ ν)
    have hactβ : wilsonAction β (U_toron θ) = 0 := by
      unfold wilsonAction at hact1 ⊢
      rw [one_mul] at hact1
      rw [hact1, mul_zero]
    refine ⟨hflat.1.2.2, hactβ, fun μ => ?_, fun e he => ?_⟩
    · rw [(hflat.2.1 μ 0).2, (cartanDiagSUN_trace_and_frobNormSq hN (θ μ)).1]
    · dsimp only [U_toron, toronFlatConfig]
      simp [he, (cartanDiagSUN_trace_and_frobNormSq hN Real.pi).2.2, Real.cos_pi]
      norm_num
  refine ⟨htoron, ?_⟩
  let x₀ : Site4D L := Function.update (0 : Site4D L) 1 1
  let e₀ : Link4D L := (x₀, 0)
  have hx₀_1 : (x₀ 1).val = 1 := by
    dsimp only [x₀]
    have hL1 := hL2 1
    rw [Function.update_self]
    exact ZMod.val_one_eq_one_mod (L 1) |>.trans (Nat.mod_eq_of_lt hL1)
  have he₀_not_tree : isCombTreeLink e₀ = false := by
    rw [Bool.eq_false_iff]
    intro htr
    have hcond := ((isCombTreeLink_iff e₀).mp htr).2 1 (by decide : (0 : Fin 4) < 1)
    dsimp only [e₀] at hcond
    rw [hx₀_1] at hcond
    exact one_ne_zero hcond
  have he₀_nonwrap : (e₀.1 e₀.2).val + 1 < L e₀.2 := by
    dsimp only [e₀, x₀]
    rw [Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1)]
    have h00 : ((0 : Site4D L) 0).val = 0 := ZMod.val_zero
    rw [h00]
    exact hL2 0
  let U_int : ℝ → GaugeConfig N L :=
    fun θ => singleLinkMultiplier e₀ (cartanDiagSUN hN θ) * (1 : GaugeConfig N L)
  have hUint_apply : ∀ (θ : ℝ) (e : Link4D L),
      U_int θ e = if e = e₀ then cartanDiagSUN hN θ else 1 := by
    intro θ e
    dsimp only [U_int, singleLinkMultiplier, Pi.mul_apply, Pi.one_apply]
    rw [mul_one]
  have hUint_tree : ∀ (θ : ℝ) (e : Link4D L), isCombTreeLink e = true → U_int θ e = 1 := by
    intro θ e he
    rw [hUint_apply]
    have hne : e ≠ e₀ := by
      intro h; subst h; rw [he₀_not_tree] at he; exact Bool.false_ne_true he
    simp [hne]
  have hUint_comb : ∀ θ : ℝ,
      combGaugeFix (U_int θ) = U_int θ ∧
        (∀ e : Link4D L, (e.1 e.2).val + 1 = L e.2 → U_int θ e = 1) := by
    intro θ
    refine ⟨(combGaugeMap_eq_one_and_fix_eq_self_of_tree (hUint_tree θ)).2, ?_⟩
    intro e he
    rw [hUint_apply]
    have hne : e ≠ e₀ := by
      intro h; subst h; exact ne_of_lt he₀_nonwrap he
    simp [hne]
  have hact_all : ∀ (β t : ℝ),
      wilsonAction β (U_int t) = ((12 * β) / (N : ℝ)) * (1 - Real.cos t) := by
    intro β t
    unfold wilsonAction
    have hplaq_each : ∀ p : Plaquette4D L,
        1 - (plaquetteHolonomy (U_int t) p).1.trace.re / (N : ℝ) =
          if p ∈ incidentPlaquettes e₀ then (2 * (1 - Real.cos t)) / (N : ℝ) else 0 := by
      intro p
      have hmem_iff : e₀ ∈ boundaryFinset p ↔ p ∈ incidentPlaquettes e₀ := by
        simp [incidentPlaquettes]
      have htr_p := re_trace_plaquette_singleLinkMultiplier hL2 (1 : GaugeConfig N L)
        e₀ (cartanDiagSUN hN t) p
      change ((plaquetteHolonomy (U_int t) p).1.trace).re = _ at htr_p
      have hroot1 : rootedIncidentHolonomy (1 : GaugeConfig N L) e₀ p = 1 := by
        unfold rootedIncidentHolonomy
        split_ifs <;> simp
      have hpl1 : ((plaquetteHolonomy (1 : GaugeConfig N L) p).1.trace).re = (N : ℝ) := by
        have hp1 : plaquetteHolonomy (1 : GaugeConfig N L) p = 1 := by
          unfold plaquetteHolonomy; simp
        rw [hp1]
        change ((1 : Matrix (Fin N) (Fin N) ℂ)).trace.re = (N : ℝ)
        rw [Matrix.trace_one, Fintype.card_fin]
        simp
      rw [hroot1, hpl1] at htr_p
      change ((plaquetteHolonomy (U_int t) p).1.trace).re =
        if e₀ ∈ boundaryFinset p then
          (((1 : Matrix (Fin N) (Fin N) ℂ) * (cartanDiagSUN hN t).1).trace).re
        else (N : ℝ) at htr_p
      rw [Matrix.one_mul, (cartanDiagSUN_trace_and_frobNormSq hN t).2.1] at htr_p
      by_cases hp : p ∈ incidentPlaquettes e₀
      · have heb : e₀ ∈ boundaryFinset p := hmem_iff.mpr hp
        simp only [hp, heb, ↓reduceIte] at htr_p ⊢
        rw [htr_p]
        have hcast : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := Nat.cast_sub hN
        rw [hcast]; field_simp [hNr_ne]; ring
      · have heb : e₀ ∉ boundaryFinset p := fun h => hp (hmem_iff.mp h)
        simp only [hp, heb, ↓reduceIte] at htr_p ⊢
        rw [htr_p, div_self hNr_ne, sub_self]
    simp_rw [hplaq_each]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      card_incidentPlaquettes_eq_six hL2 e₀, nsmul_eq_mul]
    push_cast; ring
  refine ⟨e₀, he₀_not_tree, he₀_nonwrap, hUint_comb, ?_, ?_, ?_⟩
  · change frobNormSq ((U_int Real.pi e₀).1 - 1) = 8
    rw [hUint_apply]
    simp only [↓reduceIte, (cartanDiagSUN_trace_and_frobNormSq hN Real.pi).2.2, Real.cos_pi]
    norm_num
  · intro β θ
    have hfun : (fun t : ℝ => wilsonAction β (U_int t)) =
        fun t => ((12 * β) / (N : ℝ)) * (1 - Real.cos t) := funext (hact_all β)
    refine ⟨hact_all β θ, ?_, ?_⟩
    · have hd1 : HasDerivAt (fun t : ℝ => 1 - Real.cos t) (Real.sin θ) θ := by
        have h0 := (Real.hasDerivAt_cos θ).const_sub (1 : ℝ)
        rwa [neg_neg] at h0
      rw [hfun]
      exact hd1.const_mul ((12 * β) / (N : ℝ))
    · exact (Real.hasDerivAt_sin θ).const_mul ((12 * β) / (N : ℝ))
  · intro β hβ_gt
    rw [Real.sin_pi, Real.cos_pi, mul_zero, mul_neg_one, neg_div]
    refine ⟨rfl, rfl, ?_⟩
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 12)] at hβ_gt
    rw [show -(12 * β / (N : ℝ)) + (N : ℝ) = ((N : ℝ) ^ 2 - 12 * β) / (N : ℝ) by
      field_simp [hNr_ne]; ring]
    exact div_neg_of_neg_of_pos (by linarith) hNr_pos

/-! ## 2. 4D Renormalization-Group (`b × b`) Coarse Block Plaquette Scaling & Balaban Block-Link Small-Field Stability -/

/-- Ordered `SU(N)` holonomy around the `b × b` coarse renormalization-group block square in the
`(μ, ν)` spacetime plane anchored at site `x : Site4D L`. -/
def coarseBlockPlaquetteHolonomy {N : ℕ} {L : Fin 4 → ℕ}
    (μ ν : Fin 4) (b : ℕ) (x : Site4D L) (U : GaugeConfig N L) : SUN N :=
  axisLineHolonomy μ x U b *
    axisLineHolonomy ν (Function.update x μ (x μ + (b : ZMod (L μ)))) U b *
    (axisLineHolonomy μ (Function.update x ν (x ν + (b : ZMod (L ν)))) U b)⁻¹ *
    (axisLineHolonomy ν x U b)⁻¹

/-- The `b × b` grid of elementary oriented plaquettes tiling the coarse block square in the
`(μ, ν)` plane (`μ < ν`) anchored at `x : Site4D L`. -/
def blockSquarePlaquettes {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (μ ν : Fin 4) (hμν : μ < ν) (b : ℕ) (x : Site4D L) : Finset (Plaquette4D L) :=
  (Finset.range b ×ˢ Finset.range b).image
    (fun sk : ℕ × ℕ =>
      ⟨(Function.update
          (Function.update x μ (x μ + (sk.1 : ZMod (L μ))))
          ν (x ν + (sk.2 : ZMod (L ν))),
        μ, ν), hμν⟩)

/-- Arithmetic mean in `M_N(ℂ)` of a finite family of `SU(N)` parallel-transport path holonomies
`V : ι → SUN N` (Balaban / APE renormalization-group block-averaged coarse link matrix prior to
polar/unitary projection). -/
noncomputable def rgBlockAveragedMatrix {N : ℕ} {ι : Type} [Fintype ι]
    (V : ι → SUN N) : Matrix (Fin N) (Fin N) ℂ :=
  ((1 / (Fintype.card ι : ℝ) : ℝ) : ℂ) • ∑ a : ι, (V a).1

/-- The `7` gauge-covariant parallel-transport paths connecting `e.1` to `shiftSite e.1 e.2` in 4D
APE / Balaban link blocking: the direct link `U e` (`none`) together with the `6` forward and
backward orthogonal 3-link staples across the `3` axes `σ ≠ e.2` (`some (σ, ±)`). -/
def stapled7LinkPaths {N : ℕ} {L : Fin 4 → ℕ}
    (e : Link4D L) (U : GaugeConfig N L) :
    Option ({ σ : Fin 4 // σ ≠ e.2 } × Bool) → SUN N
  | none => U e
  | some (⟨σ, _⟩, true) =>
      U (e.1, σ) * U (shiftSite e.1 σ, e.2) * (U (shiftSite e.1 e.2, σ))⁻¹
  | some (⟨σ, _⟩, false) =>
      let z := unshiftSite e.1 σ
      (U (z, σ))⁻¹ * U (z, e.2) * U (shiftSite z e.2, σ)

private theorem continuous_frobNormSq_comp {X : Type*} [TopologicalSpace X] {N : ℕ}
    {f : X → Matrix (Fin N) (Fin N) ℂ} (hf : Continuous f) :
    Continuous (fun x => frobNormSq (f x)) := by
  unfold frobNormSq
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact (((continuous_apply j).comp ((continuous_apply i).comp hf)).norm).pow 2

private theorem continuous_axisLineHolonomy_local {N : ℕ} {L : Fin 4 → ℕ}
    (μ : Fin 4) (x : Site4D L) :
    ∀ k : ℕ, Continuous (fun U : GaugeConfig N L => axisLineHolonomy μ x U k)
  | 0 => continuous_const
  | k + 1 => (continuous_axisLineHolonomy_local μ x k).mul (continuous_apply _)

private theorem axisLineHolonomy_gaugeTransform_local {N : ℕ} {L : Fin 4 → ℕ}
    (μ : Fin 4) (x : Site4D L) (γ : Site4D L → SUN N) (U : GaugeConfig N L) :
    ∀ k : ℕ,
      axisLineHolonomy μ x (gaugeTransform γ U) k =
        γ x * axisLineHolonomy μ x U k *
          (γ (Function.update x μ (x μ + (k : ZMod (L μ)))))⁻¹ := by
  intro k
  induction k with
  | zero =>
      simp [axisLineHolonomy]
  | succ m ih =>
      let ym : Site4D L := Function.update x μ (x μ + (m : ZMod (L μ)))
      have hshift : shiftSite ym μ =
          Function.update x μ (x μ + ((m + 1 : ℕ) : ZMod (L μ))) := by
        dsimp only [ym, shiftSite]
        rw [Function.update_self, Function.update_idem]
        refine congrArg (Function.update x μ) ?_
        push_cast; ring
      change axisLineHolonomy μ x (gaugeTransform γ U) m * gaugeTransform γ U (ym, μ) = _
      rw [ih]
      change (γ x * axisLineHolonomy μ x U m * (γ ym)⁻¹) *
          (γ ym * U (ym, μ) * (γ (shiftSite ym μ))⁻¹) = _
      rw [hshift]
      change _ = γ x * (axisLineHolonomy μ x U m * U (ym, μ)) *
        (γ (Function.update x μ (x μ + ((m + 1 : ℕ) : ZMod (L μ)))))⁻¹
      group

private theorem frobNormSq_conj_SUN_local {N : ℕ}
    (W : SUN N) (M : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq (W.1 * M * (W⁻¹).1) = frobNormSq M := by
  have hW : W.1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp W.2).1
  have hWinv : (W⁻¹).1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp (W⁻¹).2).1
  rw [frobNormSq_mul_unitary_right _ hWinv, frobNormSq_unitary_mul_left hW]

private theorem sqrt_frobNormSq_mul_sub_one_le_local {N : ℕ} (A B : SUN N) :
    Real.sqrt (frobNormSq ((A * B).1 - 1)) ≤
      Real.sqrt (frobNormSq (A.1 - 1)) + Real.sqrt (frobNormSq (B.1 - 1)) := by
  have hB : B.1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp B.2).1
  have hsplit : (A * B).1 - 1 = (A.1 - 1) * B.1 + (B.1 - 1) := by
    change A.1 * B.1 - 1 = _
    rw [Matrix.sub_mul, Matrix.one_mul]
    abel
  rw [hsplit]
  calc Real.sqrt (frobNormSq ((A.1 - 1) * B.1 + (B.1 - 1)))
      ≤ Real.sqrt (frobNormSq ((A.1 - 1) * B.1)) + Real.sqrt (frobNormSq (B.1 - 1)) :=
        sqrt_frobNormSq_add_le _ _
    _ = Real.sqrt (frobNormSq (A.1 - 1)) + Real.sqrt (frobNormSq (B.1 - 1)) := by
        rw [frobNormSq_mul_unitary_right _ hB]

private theorem strip_1xb_holonomy_sqrt_frob_le {N : ℕ} {L : Fin 4 → ℕ}
    {μ ν : Fin 4} (hμν : μ < ν) (y : Site4D L) (U : GaugeConfig N L) (b : ℕ) :
    Real.sqrt (frobNormSq
      ((U (y, μ) * axisLineHolonomy ν (shiftSite y μ) U b *
          (U (Function.update y ν (y ν + (b : ZMod (L ν))), μ))⁻¹ *
          (axisLineHolonomy ν y U b)⁻¹).1 - 1)) ≤
      ∑ k ∈ Finset.range b,
        Real.sqrt (frobNormSq
          ((plaquetteHolonomy U
            ⟨(Function.update y ν (y ν + (k : ZMod (L ν))), μ, ν), hμν⟩).1 - 1)) := by
  have hne : μ ≠ ν := ne_of_lt hμν
  let yk : ℕ → Site4D L := fun k => Function.update y ν (y ν + (k : ZMod (L ν)))
  let W : ℕ → SUN N := fun k =>
    U (y, μ) * axisLineHolonomy ν (shiftSite y μ) U k * (U (yk k, μ))⁻¹ *
      (axisLineHolonomy ν y U k)⁻¹
  induction b with
  | zero =>
      have h0 : W 0 = 1 := by
        dsimp only [W, yk, axisLineHolonomy]
        rw [Nat.cast_zero, add_zero, Function.update_eq_self]
        group
      change Real.sqrt (frobNormSq ((W 0).1 - 1)) ≤ _
      rw [h0]
      simp [frobNormSq]
  | succ k ih =>
      have hshift_comm :
          Function.update (shiftSite y μ) ν ((shiftSite y μ) ν + (k : ZMod (L ν))) =
            shiftSite (yk k) μ := by
        dsimp only [yk, shiftSite]
        rw [Function.update_of_ne hne.symm, Function.update_comm hne,
          Function.update_of_ne hne]
      have hshift_ν : shiftSite (yk k) ν = yk (k + 1) := by
        dsimp only [yk, shiftSite]
        rw [Function.update_self, Function.update_idem]
        refine congrArg (Function.update y ν) ?_
        push_cast; ring
      let g : SUN N := axisLineHolonomy ν y U k
      let pk : Plaquette4D L := ⟨(yk k, μ, ν), hμν⟩
      have hW_step : W (k + 1) = W k * (g * plaquetteHolonomy U pk * g⁻¹) := by
        dsimp only [W, g, pk, plaquetteHolonomy, axisLineHolonomy]
        rw [hshift_comm, hshift_ν]
        dsimp only [yk]
        group
      have hconj_eq :
          frobNormSq ((g * plaquetteHolonomy U pk * g⁻¹).1 - 1) =
            frobNormSq ((plaquetteHolonomy U pk).1 - 1) := by
        have h1 : (g * plaquetteHolonomy U pk * g⁻¹).1 - 1 =
            g.1 * ((plaquetteHolonomy U pk).1 - 1) * (g⁻¹).1 := by
          have hgg : g.1 * (g⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel g)
          change g.1 * (plaquetteHolonomy U pk).1 * (g⁻¹).1 - 1 = _
          rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hgg]
        rw [h1, frobNormSq_conj_SUN_local]
      change Real.sqrt (frobNormSq ((W (k + 1)).1 - 1)) ≤ _
      rw [hW_step, Finset.sum_range_succ]
      calc Real.sqrt (frobNormSq ((W k * (g * plaquetteHolonomy U pk * g⁻¹)).1 - 1))
          ≤ Real.sqrt (frobNormSq ((W k).1 - 1)) +
              Real.sqrt (frobNormSq ((g * plaquetteHolonomy U pk * g⁻¹).1 - 1)) :=
            sqrt_frobNormSq_mul_sub_one_le_local _ _
        _ = Real.sqrt (frobNormSq ((W k).1 - 1)) +
              Real.sqrt (frobNormSq ((plaquetteHolonomy U pk).1 - 1)) := by
            rw [hconj_eq]
        _ ≤ (∑ j ∈ Finset.range k,
              Real.sqrt (frobNormSq
                ((plaquetteHolonomy U ⟨(yk j, μ, ν), hμν⟩).1 - 1))) +
              Real.sqrt (frobNormSq ((plaquetteHolonomy U pk).1 - 1)) :=
            add_le_add ih le_rfl
private theorem wilsonExpectation_mono {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (β : ℝ) {f g : GaugeConfig N L → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hle : ∀ U : GaugeConfig N L, f U ≤ g U) :
    wilsonExpectation N L β f ≤ wilsonExpectation N L β g := by
  unfold wilsonExpectation
  refine div_le_div_of_nonneg_right ?_ (le_of_lt (partitionFunction_pos N L β))
  exact integral_mono
    ((hf.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    ((hg.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    fun U => mul_le_mul_of_nonneg_right (hle U) (le_of_lt (boltzmannWeight_pos β U))

private theorem wilsonExpectation_finsetSum {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    {ι : Type*} (β : ℝ) (S : Finset ι) (f : ι → GaugeConfig N L → ℝ)
    (hf : ∀ a ∈ S, Continuous (f a)) :
    wilsonExpectation N L β (fun U => ∑ a ∈ S, f a U) =
      ∑ a ∈ S, wilsonExpectation N L β (f a) := by
  unfold wilsonExpectation
  have hpt : (fun U : GaugeConfig N L => (∑ a ∈ S, f a U) * boltzmannWeight β U) =
      fun U => ∑ a ∈ S, f a U * boltzmannWeight β U := by
    funext U; exact Finset.sum_mul S (fun a => f a U) (boltzmannWeight β U)
  change (∫ U, (∑ a ∈ S, f a U) * boltzmannWeight β U ∂(configHaar N L)) /
      partitionFunction N L β =
    ∑ a ∈ S, (∫ U, f a U * boltzmannWeight β U ∂(configHaar N L)) / partitionFunction N L β
  rw [hpt,
    MeasureTheory.integral_finsetSum S (f := fun a U => f a U * boltzmannWeight β U) (fun a ha =>
      ((hf a ha).mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)),
    Finset.sum_div]

private theorem continuous_plaqFrobNormSq {N : ℕ} {L : Fin 4 → ℕ}
    (p : Plaquette4D L) :
    Continuous (fun U : GaugeConfig N L => frobNormSq ((plaquetteHolonomy U p).1 - 1)) :=
  continuous_frobNormSq_comp (((continuous_plaquetteHolonomy p).subtype_val).sub continuous_const)

private theorem singlePlaquette_frobNormSq_expect_le {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] {M : Fin 4 → ℕ}
    (heven : ∀ α : Fin 4, L α = 2 * M α) (hM2 : ∀ α : Fin 4, 2 ≤ M α)
    {β : ℝ} (hβ : 1 ≤ β) (hlogLs : ∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ))
    (p : Plaquette4D L) :
    wilsonExpectation N L β (fun U => frobNormSq ((plaquetteHolonomy U p).1 - 1)) ≤
      (2 * (N : ℝ) * stage1CancelRate N) / β := by
  have hN1 : 1 ≤ N := by omega
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdef := individual_plaquetteDefect_le_inv_beta hN heven hM2 hβ hlogLs p
  have hrew :
      wilsonExpectation N L β (fun U => frobNormSq ((plaquetteHolonomy U p).1 - 1)) =
        2 * (N : ℝ) *
          (1 - wilsonExpectation N L β (fun U => (plaquetteHolonomy U p).1.trace.re / (N : ℝ))) := by
    have h1 :
        (fun U : GaugeConfig N L => frobNormSq ((plaquetteHolonomy U p).1 - 1)) =
        fun U => 2 * (N : ℝ) *
          ((1 : ℝ) + (-1 : ℝ) * ((plaquetteHolonomy U p).1.trace.re / (N : ℝ))) := by
      funext U
      have h := plaquetteDefect_eq_frobNormSq_div hN1 (plaquetteHolonomy U p)
      have hne : (2 * (N : ℝ)) ≠ 0 := by positivity
      linarith [(div_eq_iff hne).mp h.symm]
    have hcontP : Continuous (fun U : GaugeConfig N L =>
        (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) :=
      (Complex.continuous_re.comp
        (((continuous_plaquetteHolonomy p).subtype_val).matrix_trace)).div_const _
    rw [h1, wilsonExpectation_const_mul,
      wilsonExpectation_add β
        (f := fun _ => (1 : ℝ))
        (g := fun U => (-1 : ℝ) * ((plaquetteHolonomy U p).1.trace.re / (N : ℝ)))
        continuous_const (hcontP.const_mul (-1 : ℝ)),
      wilsonExpectation_const, wilsonExpectation_const_mul]
    ring
  rw [hrew]
  calc 2 * (N : ℝ) *
        (1 - wilsonExpectation N L β (fun U => (plaquetteHolonomy U p).1.trace.re / (N : ℝ)))
      ≤ 2 * (N : ℝ) * (stage1CancelRate N / β) :=
        mul_le_mul_of_nonneg_left hdef (by positivity)
    _ = (2 * (N : ℝ) * stage1CancelRate N) / β := by ring

private theorem singlePlaquette_frobNormSq_sq_expect_le {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] {M : Fin 4 → ℕ}
    (heven : ∀ α : Fin 4, L α = 2 * M α) (hM2 : ∀ α : Fin 4, 2 ≤ M α)
    {β : ℝ} (hβ : 1 ≤ β) (hlogLs : ∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ))
    (p : Plaquette4D L) :
    wilsonExpectation N L β (fun U => (frobNormSq ((plaquetteHolonomy U p).1 - 1)) ^ 2) ≤
      (8 * (N : ℝ) ^ 2 * Real.exp (stage1CancelRate N)) / β ^ 2 := by
  classical
  have hN1 : 1 ≤ N := by omega
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let w_p : Plaquette4D L → ℝ := fun q => if q ∈ ({p} : Finset (Plaquette4D L)) then β else 0
  have hcont_pw : Continuous (plaqWeightExp (N := N) (L := L) w_p) := by
    unfold plaqWeightExp
    refine Real.continuous_exp.comp (continuous_finsetSum _ fun q _ => ?_)
    exact continuous_const.mul (continuous_const.sub
      ((Complex.continuous_re.comp
        (((continuous_plaquetteHolonomy q).subtype_val).matrix_trace)).div_const _))
  have hpt : ∀ U : GaugeConfig N L,
      (frobNormSq ((plaquetteHolonomy U p).1 - 1)) ^ 2 ≤
        ((8 * (N : ℝ) ^ 2) / β ^ 2) * plaqWeightExp w_p U := by
    intro U
    have hdef := plaquetteDefect_eq_frobNormSq_div hN1 (plaquetteHolonomy U p)
    set t : ℝ := β * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ))
    have ht_nn : 0 ≤ t := by
      dsimp only [t]
      rw [hdef]
      exact mul_nonneg (le_of_lt hβ_pos) (div_nonneg (frobNormSq_nonneg _) (by positivity))
    have hfrob_eq : frobNormSq ((plaquetteHolonomy U p).1 - 1) = ((2 * (N : ℝ)) / β) * t := by
      dsimp only [t]
      rw [hdef]
      have hne_β : β ≠ 0 := ne_of_gt hβ_pos
      have hne_2N : (2 * (N : ℝ)) ≠ 0 := by positivity
      field_simp [hne_β, hne_2N]
    have ht_sq : t ^ 2 ≤ 2 * Real.exp t := by
      have hsum := Real.sum_le_exp_of_nonneg ht_nn 3
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      linarith
    have hpw_eq : plaqWeightExp w_p U = Real.exp t := by
      unfold plaqWeightExp
      dsimp only [w_p, t]
      simp_rw [ite_mul, zero_mul]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_singleton]
    rw [hfrob_eq, hpw_eq]
    calc (((2 * (N : ℝ)) / β) * t) ^ 2
        = ((4 * (N : ℝ) ^ 2) / β ^ 2) * t ^ 2 := by ring
      _ ≤ ((4 * (N : ℝ) ^ 2) / β ^ 2) * (2 * Real.exp t) :=
          mul_le_mul_of_nonneg_left ht_sq (by positivity)
      _ = ((8 * (N : ℝ) ^ 2) / β ^ 2) * Real.exp t := by ring
  have hmono := wilsonExpectation_mono β
    (f := fun U => (frobNormSq ((plaquetteHolonomy U p).1 - 1)) ^ 2)
    (g := fun U => ((8 * (N : ℝ) ^ 2) / β ^ 2) * plaqWeightExp w_p U)
    ((continuous_plaqFrobNormSq p).pow 2) (hcont_pw.const_mul _) hpt
  rw [wilsonExpectation_const_mul] at hmono
  have hpeierls := singlePlane_polymer_peierls_exp_le hN heven hM2 hβ (le_of_lt hβ_pos)
    le_rfl hlogLs ⟨p.1.2, p.2⟩ {p} (fun q hq => by rw [Finset.mem_singleton.mp hq])
  rw [Finset.card_singleton, Nat.cast_one, mul_one] at hpeierls
  calc wilsonExpectation N L β (fun U => (frobNormSq ((plaquetteHolonomy U p).1 - 1)) ^ 2)
      ≤ ((8 * (N : ℝ) ^ 2) / β ^ 2) * wilsonExpectation N L β (plaqWeightExp w_p) := hmono
    _ ≤ ((8 * (N : ℝ) ^ 2) / β ^ 2) * Real.exp (stage1CancelRate N) :=
        mul_le_mul_of_nonneg_left hpeierls (by positivity)
    _ = (8 * (N : ℝ) ^ 2 * Real.exp (stage1CancelRate N)) / β ^ 2 := by ring

/-- **4D Renormalization-Group (`b × b`) Coarse Block Plaquette Non-Abelian Surface Stokes Bound,
`O_N(b⁴ / β)` / `O_N(b⁸ / β²)` Scaling, and Single-Plane Peierls Sub-Gaussian Concentration**:
For every oriented plane `μ < ν`, block scale `b : ℕ`, and anchor site `x : Site4D L`:
1. **Local `SU(N)` Gauge Covariance**: `coarseBlockPlaquetteHolonomy μ ν b x (gaugeTransform γ U) =
   γ x * coarseBlockPlaquetteHolonomy μ ν b x U * (γ x)⁻¹`.
2. **Exact `b × b` Tiling & Non-Abelian Surface Stokes Bound**: all plaquettes in
   `blockSquarePlaquettes μ ν hμν b x` lie in plane `(μ, ν)`; whenever `b ≤ L μ` and `b ≤ L ν`,
   `(blockSquarePlaquettes μ ν hμν b x).card = b * b` and
   `‖coarseBlockPlaquetteHolonomy μ ν b x U - I_N‖_F² ≤ (b * b) ∑_{p ∈ □_{b×b}} ‖U_p - I_N‖_F²`.
3. **Constructive Even-Torus `O_N(b⁴ / β)` Variance, `O_N(b⁸ / β²)` Fourth Moment & Single-Plane
   Peierls Tail** (`N ≥ 2`, `L α = 2 M α ≥ 4`, `1 ≤ b`, `b ≤ L μ`, `b ≤ L ν`, `1 ≤ β`,
   `ln β ≤ L_1, L_2, L_3` with no `ln β ≤ L_0` restriction):
   - `⟨‖U_{□, b} - I_N‖_F²⟩_β ≤ 2 N · stage1CancelRate N · b⁴ / β`;
   - `⟨‖U_{□, b} - I_N‖_F⁴⟩_β ≤ 8 N² · exp(stage1CancelRate N) · b⁸ / β²`;
   - for every `δ > 0`, `ℙ_β(δ ≤ ‖U_{□, b} - I_N‖_F²) ≤ exp(stage1CancelRate N · b² - β δ / (2 N b²))`,
     pinpointing `b⁴ ≪ β` as the exact 4D renormalization-group small-field blocking threshold. -/
theorem coarseBlockPlaquette_stokes_and_peierls_concentration
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    {μ ν : Fin 4} (hμν : μ < ν) (b : ℕ) (x : Site4D L) :
    (∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L),
      coarseBlockPlaquetteHolonomy μ ν b x (gaugeTransform γ U) =
        γ x * coarseBlockPlaquetteHolonomy μ ν b x U * (γ x)⁻¹) ∧
    (∀ p ∈ blockSquarePlaquettes μ ν hμν b x, p.1.2 = (μ, ν)) ∧
    (b ≤ L μ → b ≤ L ν →
      (blockSquarePlaquettes μ ν hμν b x).card = b * b ∧
        ∀ U : GaugeConfig N L,
          frobNormSq ((coarseBlockPlaquetteHolonomy μ ν b x U).1 - 1) ≤
            ((b * b : ℕ) : ℝ) *
              ∑ p ∈ blockSquarePlaquettes μ ν hμν b x,
                frobNormSq ((plaquetteHolonomy U p).1 - 1)) ∧
    (∀ {M : Fin 4 → ℕ} {β : ℝ},
      2 ≤ N →
      (∀ α : Fin 4, L α = 2 * M α) →
      (∀ α : Fin 4, 2 ≤ M α) →
      1 ≤ b → b ≤ L μ → b ≤ L ν →
      1 ≤ β →
      (∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ)) →
        wilsonExpectation N L β
            (fun U => frobNormSq ((coarseBlockPlaquetteHolonomy μ ν b x U).1 - 1)) ≤
          (2 * (N : ℝ) * stage1CancelRate N * ((b : ℝ) ^ 4)) / β ∧
        wilsonExpectation N L β
            (fun U => (frobNormSq ((coarseBlockPlaquetteHolonomy μ ν b x U).1 - 1)) ^ 2) ≤
          (8 * (N : ℝ) ^ 2 * Real.exp (stage1CancelRate N) * ((b : ℝ) ^ 8)) / β ^ 2 ∧
        (∀ {δ : ℝ}, 0 < δ →
          wilsonProb N L β
              { U : GaugeConfig N L |
                δ ≤ frobNormSq ((coarseBlockPlaquetteHolonomy μ ν b x U).1 - 1) } ≤
            Real.exp (stage1CancelRate N * ((b : ℝ) ^ 2) -
              (β * δ) / (2 * (N : ℝ) * ((b : ℝ) ^ 2))))) := by
  have hne : μ ≠ ν := ne_of_lt hμν
  have hcov : ∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L),
      coarseBlockPlaquetteHolonomy μ ν b x (gaugeTransform γ U) =
        γ x * coarseBlockPlaquetteHolonomy μ ν b x U * (γ x)⁻¹ := by
    intro γ U
    unfold coarseBlockPlaquetteHolonomy
    rw [axisLineHolonomy_gaugeTransform_local, axisLineHolonomy_gaugeTransform_local,
      axisLineHolonomy_gaugeTransform_local, axisLineHolonomy_gaugeTransform_local]
    have hcorner :
        Function.update (Function.update x μ (x μ + (b : ZMod (L μ)))) ν
            ((Function.update x μ (x μ + (b : ZMod (L μ)))) ν + (b : ZMod (L ν))) =
          Function.update (Function.update x ν (x ν + (b : ZMod (L ν)))) μ
            ((Function.update x ν (x ν + (b : ZMod (L ν)))) μ + (b : ZMod (L μ))) := by
      rw [Function.update_of_ne hne.symm, Function.update_of_ne hne, Function.update_comm hne]
    rw [hcorner]
    group
  have hplane : ∀ p ∈ blockSquarePlaquettes μ ν hμν b x, p.1.2 = (μ, ν) := by
    intro p hp
    unfold blockSquarePlaquettes at hp
    rcases Finset.mem_image.mp hp with ⟨_, _, rfl⟩
    rfl
  have hstokes_pair : b ≤ L μ → b ≤ L ν →
      (blockSquarePlaquettes μ ν hμν b x).card = b * b ∧
        ∀ U : GaugeConfig N L,
          frobNormSq ((coarseBlockPlaquetteHolonomy μ ν b x U).1 - 1) ≤
            ((b * b : ℕ) : ℝ) *
              ∑ p ∈ blockSquarePlaquettes μ ν hμν b x,
                frobNormSq ((plaquetteHolonomy U p).1 - 1) := by
    intro hbμ hbν
    let mkP : ℕ × ℕ → Plaquette4D L := fun sk =>
      ⟨(Function.update
          (Function.update x μ (x μ + (sk.1 : ZMod (L μ))))
          ν (x ν + (sk.2 : ZMod (L ν))),
        μ, ν), hμν⟩
    have hinj : Set.InjOn mkP ↑(Finset.range b ×ˢ Finset.range b) := by
      intro sk₁ h₁ sk₂ h₂ heq
      rcases Finset.mem_product.mp h₁ with ⟨hs₁, hk₁⟩
      rcases Finset.mem_product.mp h₂ with ⟨hs₂, hk₂⟩
      have hs₁_lt : sk₁.1 < L μ := lt_of_lt_of_le (Finset.mem_range.mp hs₁) hbμ
      have hs₂_lt : sk₂.1 < L μ := lt_of_lt_of_le (Finset.mem_range.mp hs₂) hbμ
      have hk₁_lt : sk₁.2 < L ν := lt_of_lt_of_le (Finset.mem_range.mp hk₁) hbν
      have hk₂_lt : sk₂.2 < L ν := lt_of_lt_of_le (Finset.mem_range.mp hk₂) hbν
      have hsite : (mkP sk₁).1.1 = (mkP sk₂).1.1 := congrArg (fun p : Plaquette4D L => p.1.1) heq
      have hcoord_μ : (sk₁.1 : ZMod (L μ)) = (sk₂.1 : ZMod (L μ)) := by
        have h := congrFun hsite μ
        dsimp only [mkP] at h
        rw [Function.update_of_ne hne, Function.update_of_ne hne,
          Function.update_self, Function.update_self] at h
        exact add_left_cancel h
      have hcoord_ν : (sk₁.2 : ZMod (L ν)) = (sk₂.2 : ZMod (L ν)) := by
        have h := congrFun hsite ν
        dsimp only [mkP] at h
        rw [Function.update_self, Function.update_self] at h
        exact add_left_cancel h
      have hs_eq : sk₁.1 = sk₂.1 := by
        have hv := congrArg ZMod.val hcoord_μ
        rwa [ZMod.val_natCast_of_lt hs₁_lt, ZMod.val_natCast_of_lt hs₂_lt] at hv
      have hk_eq : sk₁.2 = sk₂.2 := by
        have hv := congrArg ZMod.val hcoord_ν
        rwa [ZMod.val_natCast_of_lt hk₁_lt, ZMod.val_natCast_of_lt hk₂_lt] at hv
      exact Prod.ext hs_eq hk_eq
    have hcard : (blockSquarePlaquettes μ ν hμν b x).card = b * b := by
      change ((Finset.range b ×ˢ Finset.range b).image mkP).card = b * b
      rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range]
    refine ⟨hcard, fun U => ?_⟩
    let xs : ℕ → Site4D L := fun s => Function.update x μ (x μ + (s : ZMod (L μ)))
    let xν : Site4D L := Function.update x ν (x ν + (b : ZMod (L ν)))
    let R : ℕ → SUN N := fun s =>
      axisLineHolonomy μ x U s * axisLineHolonomy ν (xs s) U b *
        (axisLineHolonomy μ xν U s)⁻¹ * (axisLineHolonomy ν x U b)⁻¹
    have hrec_rect : ∀ m : ℕ,
        Real.sqrt (frobNormSq ((R m).1 - 1)) ≤
          ∑ s ∈ Finset.range m, ∑ k ∈ Finset.range b,
            Real.sqrt (frobNormSq ((plaquetteHolonomy U (mkP (s, k))).1 - 1)) := by
      intro m
      induction m with
      | zero =>
          have hR0 : R 0 = 1 := by
            dsimp only [R, xs, axisLineHolonomy]
            rw [Nat.cast_zero, add_zero, Function.update_eq_self]
            group
          rw [hR0]
          simp [frobNormSq]
      | succ s ih =>
          have hxs_step : xs (s + 1) = shiftSite (xs s) μ := by
            dsimp only [xs, shiftSite]
            rw [Function.update_self, Function.update_idem]
            refine congrArg (Function.update x μ) ?_
            push_cast; ring
          have hxν_comm :
              Function.update xν μ (xν μ + (s : ZMod (L μ))) =
                Function.update (xs s) ν ((xs s) ν + (b : ZMod (L ν))) := by
            dsimp only [xν, xs]
            rw [Function.update_of_ne hne, Function.update_of_ne hne.symm,
              Function.update_comm hne.symm]
          let A : SUN N := axisLineHolonomy μ x U s
          let Strip : SUN N :=
            U (xs s, μ) * axisLineHolonomy ν (shiftSite (xs s) μ) U b *
              (U (Function.update (xs s) ν ((xs s) ν + (b : ZMod (L ν))), μ))⁻¹ *
              (axisLineHolonomy ν (xs s) U b)⁻¹
          have hR_step : R (s + 1) = (A * Strip * A⁻¹) * R s := by
            dsimp only [R, A, Strip, axisLineHolonomy]
            rw [hxs_step, hxν_comm]
            dsimp only [xs]
            group
          have hA_conj : frobNormSq ((A * Strip * A⁻¹).1 - 1) = frobNormSq (Strip.1 - 1) := by
            have h1 : (A * Strip * A⁻¹).1 - 1 = A.1 * (Strip.1 - 1) * (A⁻¹).1 := by
              have hAA : A.1 * (A⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel A)
              change A.1 * Strip.1 * (A⁻¹).1 - 1 = _
              rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hAA]
            rw [h1, frobNormSq_conj_SUN_local]
          have hstrip_le := strip_1xb_holonomy_sqrt_frob_le hμν (xs s) U b
          have hxs_ν : ∀ k : ℕ,
              (⟨(Function.update (xs s) ν ((xs s) ν + (k : ZMod (L ν))), μ, ν), hμν⟩ :
                Plaquette4D L) = mkP (s, k) := by
            intro k
            dsimp only [mkP, xs]
            rw [Function.update_of_ne hne.symm]
          simp_rw [hxs_ν] at hstrip_le
          rw [hR_step, Finset.sum_range_succ, add_comm (∑ _ ∈ Finset.range s, _)]
          calc Real.sqrt (frobNormSq (((A * Strip * A⁻¹) * R s).1 - 1))
              ≤ Real.sqrt (frobNormSq ((A * Strip * A⁻¹).1 - 1)) +
                  Real.sqrt (frobNormSq ((R s).1 - 1)) :=
                sqrt_frobNormSq_mul_sub_one_le_local _ _
            _ = Real.sqrt (frobNormSq (Strip.1 - 1)) +
                  Real.sqrt (frobNormSq ((R s).1 - 1)) := by
                rw [hA_conj]
            _ ≤ (∑ k ∈ Finset.range b,
                  Real.sqrt (frobNormSq ((plaquetteHolonomy U (mkP (s, k))).1 - 1))) +
                  ∑ j ∈ Finset.range s, ∑ k ∈ Finset.range b,
                    Real.sqrt (frobNormSq ((plaquetteHolonomy U (mkP (j, k))).1 - 1)) :=
                add_le_add hstrip_le ih
    have hRb : R b = coarseBlockPlaquetteHolonomy μ ν b x U := rfl
    have hsqrt_le :
        Real.sqrt (frobNormSq ((coarseBlockPlaquetteHolonomy μ ν b x U).1 - 1)) ≤
          ∑ p ∈ blockSquarePlaquettes μ ν hμν b x,
            Real.sqrt (frobNormSq ((plaquetteHolonomy U p).1 - 1)) := by
      rw [← hRb]
      calc Real.sqrt (frobNormSq ((R b).1 - 1))
          ≤ ∑ s ∈ Finset.range b, ∑ k ∈ Finset.range b,
              Real.sqrt (frobNormSq ((plaquetteHolonomy U (mkP (s, k))).1 - 1)) := hrec_rect b
        _ = ∑ sk ∈ Finset.range b ×ˢ Finset.range b,
              Real.sqrt (frobNormSq ((plaquetteHolonomy U (mkP sk)).1 - 1)) := by
            rw [← Finset.sum_product']
        _ = ∑ p ∈ blockSquarePlaquettes μ ν hμν b x,
              Real.sqrt (frobNormSq ((plaquetteHolonomy U p).1 - 1)) := by
            change _ = ∑ p ∈ (Finset.range b ×ˢ Finset.range b).image mkP, _
            rw [Finset.sum_image hinj]
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    rw [Real.sq_sqrt (frobNormSq_nonneg _)] at hsq
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq
      (blockSquarePlaquettes μ ν hμν b x) (fun _ => (1 : ℝ))
      (fun p => Real.sqrt (frobNormSq ((plaquetteHolonomy U p).1 - 1)))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hsum_sq :
        (∑ p ∈ blockSquarePlaquettes μ ν hμν b x,
          (Real.sqrt (frobNormSq ((plaquetteHolonomy U p).1 - 1))) ^ 2) =
        ∑ p ∈ blockSquarePlaquettes μ ν hμν b x,
          frobNormSq ((plaquetteHolonomy U p).1 - 1) :=
      Finset.sum_congr rfl fun p _ => Real.sq_sqrt (frobNormSq_nonneg _)
    rw [hsum_sq, hcard] at hcs
    exact le_trans hsq hcs
  refine ⟨hcov, hplane, hstokes_pair, ?_⟩
  intro M β hN heven hM2 hb1 hbμ hbν hβ hlogLs
  classical
  rcases hstokes_pair hbμ hbν with ⟨hcard, hstokes⟩
  let S := blockSquarePlaquettes μ ν hμν b x
  have hN1 : 1 ≤ N := by omega
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbr_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hZ_pos : 0 < partitionFunction N L β := partitionFunction_pos N L β
  have hcont_coarse : Continuous
      (fun U : GaugeConfig N L => frobNormSq ((coarseBlockPlaquetteHolonomy μ ν b x U).1 - 1)) := by
    unfold coarseBlockPlaquetteHolonomy
    exact continuous_frobNormSq_comp
      ((((((continuous_axisLineHolonomy_local μ x b).mul
        (continuous_axisLineHolonomy_local ν _ b)).mul
        (continuous_axisLineHolonomy_local μ _ b).inv).mul
        (continuous_axisLineHolonomy_local ν x b).inv).subtype_val).sub continuous_const)
  have hcard_r : (S.card : ℝ) = (b : ℝ) ^ 2 := by
    change ((blockSquarePlaquettes μ ν hμν b x).card : ℝ) = _
    rw [hcard]; push_cast; ring
  have hexp1 :
      wilsonExpectation N L β
          (fun U => frobNormSq ((coarseBlockPlaquetteHolonomy μ ν b x U).1 - 1)) ≤
        (2 * (N : ℝ) * stage1CancelRate N * ((b : ℝ) ^ 4)) / β := by
    have hmono := wilsonExpectation_mono β
      (f := fun U => frobNormSq ((coarseBlockPlaquetteHolonomy μ ν b x U).1 - 1))
      (g := fun U => ((b * b : ℕ) : ℝ) *
        ∑ p ∈ S, frobNormSq ((plaquetteHolonomy U p).1 - 1))
      hcont_coarse
      (continuous_const.mul (continuous_finsetSum S fun p _ => continuous_plaqFrobNormSq p))
      hstokes
    rw [wilsonExpectation_const_mul,
      wilsonExpectation_finsetSum β S _ (fun p _ => continuous_plaqFrobNormSq p)] at hmono
    calc wilsonExpectation N L β
          (fun U => frobNormSq ((coarseBlockPlaquetteHolonomy μ ν b x U).1 - 1))
        ≤ ((b * b : ℕ) : ℝ) * ∑ p ∈ S,
            wilsonExpectation N L β (fun U => frobNormSq ((plaquetteHolonomy U p).1 - 1)) := hmono
      _ ≤ ((b * b : ℕ) : ℝ) * ∑ _p ∈ S, ((2 * (N : ℝ) * stage1CancelRate N) / β) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun p _ =>
              singlePlaquette_frobNormSq_expect_le hN heven hM2 hβ hlogLs p)
            (Nat.cast_nonneg _)
      _ = (2 * (N : ℝ) * stage1CancelRate N * ((b : ℝ) ^ 4)) / β := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_r]
          push_cast; ring
  have hexp2 :
      wilsonExpectation N L β
          (fun U => (frobNormSq ((coarseBlockPlaquetteHolonomy μ ν b x U).1 - 1)) ^ 2) ≤
        (8 * (N : ℝ) ^ 2 * Real.exp (stage1CancelRate N) * ((b : ℝ) ^ 8)) / β ^ 2 := by
    have hpt_sq : ∀ U : GaugeConfig N L,
        (frobNormSq ((coarseBlockPlaquetteHolonomy μ ν b x U).1 - 1)) ^ 2 ≤
          ((b : ℝ) ^ 6) * ∑ p ∈ S, (frobNormSq ((plaquetteHolonomy U p).1 - 1)) ^ 2 := by
      intro U
      have h1 := pow_le_pow_left₀ (frobNormSq_nonneg _) (hstokes U) 2
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ))
        (fun p => frobNormSq ((plaquetteHolonomy U p).1 - 1))
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_r] at hcs
      calc (frobNormSq ((coarseBlockPlaquetteHolonomy μ ν b x U).1 - 1)) ^ 2
          ≤ (((b * b : ℕ) : ℝ) * ∑ p ∈ S, frobNormSq ((plaquetteHolonomy U p).1 - 1)) ^ 2 := h1
        _ = ((b : ℝ) ^ 4) * (∑ p ∈ S, frobNormSq ((plaquetteHolonomy U p).1 - 1)) ^ 2 := by
            push_cast; ring
        _ ≤ ((b : ℝ) ^ 4) * (((b : ℝ) ^ 2) *
              ∑ p ∈ S, (frobNormSq ((plaquetteHolonomy U p).1 - 1)) ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = ((b : ℝ) ^ 6) * ∑ p ∈ S, (frobNormSq ((plaquetteHolonomy U p).1 - 1)) ^ 2 := by ring
    have hmono := wilsonExpectation_mono β
      (f := fun U => (frobNormSq ((coarseBlockPlaquetteHolonomy μ ν b x U).1 - 1)) ^ 2)
      (g := fun U => ((b : ℝ) ^ 6) *
        ∑ p ∈ S, (frobNormSq ((plaquetteHolonomy U p).1 - 1)) ^ 2)
      (hcont_coarse.pow 2)
      ((continuous_finsetSum S fun p _ => (continuous_plaqFrobNormSq p).pow 2).const_mul _)
      hpt_sq
    rw [wilsonExpectation_const_mul,
      wilsonExpectation_finsetSum β S
        (fun p U => (frobNormSq ((plaquetteHolonomy U p).1 - 1)) ^ 2)
        (fun p _ => (continuous_plaqFrobNormSq p).pow 2)] at hmono
    calc wilsonExpectation N L β
          (fun U => (frobNormSq ((coarseBlockPlaquetteHolonomy μ ν b x U).1 - 1)) ^ 2)
        ≤ ((b : ℝ) ^ 6) * ∑ p ∈ S,
            wilsonExpectation N L β
              (fun U => (frobNormSq ((plaquetteHolonomy U p).1 - 1)) ^ 2) := hmono
      _ ≤ ((b : ℝ) ^ 6) * ∑ _p ∈ S,
            ((8 * (N : ℝ) ^ 2 * Real.exp (stage1CancelRate N)) / β ^ 2) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun p _ =>
              singlePlaquette_frobNormSq_sq_expect_le hN heven hM2 hβ hlogLs p)
            (by positivity)
      _ = (8 * (N : ℝ) ^ 2 * Real.exp (stage1CancelRate N) * ((b : ℝ) ^ 8)) / β ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_r]
          ring
  refine ⟨hexp1, hexp2, ?_⟩
  intro δ hδ
  let Ev : Set (GaugeConfig N L) :=
    { U : GaugeConfig N L | δ ≤ frobNormSq ((coarseBlockPlaquetteHolonomy μ ν b x U).1 - 1) }
  have hEv_meas : MeasurableSet Ev :=
    (isClosed_le continuous_const hcont_coarse).measurableSet
  let t : ℝ := (β * δ) / (2 * (N : ℝ) * ((b : ℝ) ^ 2))
  let wS : Plaquette4D L → ℝ := fun p => if p ∈ S then β else 0
  have hcont_pw : Continuous (plaqWeightExp (N := N) (L := L) wS) := by
    unfold plaqWeightExp
    refine Real.continuous_exp.comp (continuous_finsetSum _ fun p _ => ?_)
    exact continuous_const.mul (continuous_const.sub
      ((Complex.continuous_re.comp
        (((continuous_plaquetteHolonomy p).subtype_val).matrix_trace)).div_const _))
  have hpt_ind : ∀ U : GaugeConfig N L,
      Ev.indicator (boltzmannWeight β) U ≤
        Real.exp (-t) * (plaqWeightExp wS U * boltzmannWeight β U) := by
    intro U
    by_cases hU : U ∈ Ev
    · rw [Set.indicator_of_mem hU]
      have hδ_le : δ ≤ ((b : ℝ) ^ 2) *
          ∑ p ∈ S, 2 * (N : ℝ) * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) := by
        have h1 : δ ≤ ((b * b : ℕ) : ℝ) *
            ∑ p ∈ S, frobNormSq ((plaquetteHolonomy U p).1 - 1) := le_trans hU (hstokes U)
        have h2 : (∑ p ∈ S, frobNormSq ((plaquetteHolonomy U p).1 - 1)) =
            ∑ p ∈ S, 2 * (N : ℝ) * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          have hd := plaquetteDefect_eq_frobNormSq_div hN1 (plaquetteHolonomy U p)
          have hne_2N : (2 * (N : ℝ)) ≠ 0 := by positivity
          linarith [(div_eq_iff hne_2N).mp hd.symm]
        rw [h2] at h1
        calc δ ≤ ((b * b : ℕ) : ℝ) *
              ∑ p ∈ S, 2 * (N : ℝ) * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) := h1
          _ = ((b : ℝ) ^ 2) *
              ∑ p ∈ S, 2 * (N : ℝ) * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) := by
              push_cast; ring
      have hpw_eq : plaqWeightExp wS U =
          Real.exp (∑ p ∈ S, β * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ))) := by
        unfold plaqWeightExp
        dsimp only [wS]
        simp_rw [ite_mul, zero_mul]
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [hpw_eq, ← mul_assoc, ← Real.exp_add]
      have hexp_nn :
          0 ≤ -t + ∑ p ∈ S, β * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) := by
        rw [← Finset.mul_sum]
        rw [ ← Finset.mul_sum] at hδ_le
        have hdiv : δ / (2 * (N : ℝ) * ((b : ℝ) ^ 2)) ≤
            ∑ p ∈ S, (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) := by
          rw [div_le_iff₀ (by positivity)]
          linarith
        have hmul := mul_le_mul_of_nonneg_left hdiv (le_of_lt hβ_pos)
        have ht_eq : β * (δ / (2 * (N : ℝ) * ((b : ℝ) ^ 2))) = t := by
          dsimp only [t]; ring
        linarith
      have h1 : 1 ≤ Real.exp (-t +
          ∑ p ∈ S, β * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ))) := by
        simpa only [Real.exp_zero] using Real.exp_le_exp.mpr hexp_nn
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right h1 (le_of_lt (boltzmannWeight_pos β U))
    · rw [Set.indicator_of_notMem hU]
      exact mul_nonneg (le_of_lt (Real.exp_pos _))
        (mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (boltzmannWeight_pos β U)))
  have hprob_le :
      wilsonProb N L β Ev ≤ Real.exp (-t) * wilsonExpectation N L β (plaqWeightExp wS) := by
    unfold wilsonProb wilsonExpectation
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
    rw [← MeasureTheory.integral_indicator hEv_meas, ← integral_const_mul]
    exact integral_mono
      (((continuous_boltzmannWeight β).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).indicator hEv_meas)
      ((continuous_const.mul (hcont_pw.mul (continuous_boltzmannWeight β))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      hpt_ind
  have hpeierls := singlePlane_polymer_peierls_exp_le hN heven hM2 hβ (le_of_lt hβ_pos)
    le_rfl hlogLs ⟨(μ, ν), hμν⟩ S hplane
  rw [hcard_r] at hpeierls
  calc wilsonProb N L β Ev
      ≤ Real.exp (-t) * Real.exp (stage1CancelRate N * ((b : ℝ) ^ 2)) :=
        le_trans hprob_le (mul_le_mul_of_nonneg_left hpeierls (le_of_lt (Real.exp_pos _)))
    _ = Real.exp (stage1CancelRate N * ((b : ℝ) ^ 2) - t) := by
        rw [← Real.exp_add]; congr 1; ring
private theorem frobNormSq_star {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq (star A) = frobNormSq A := by
  unfold frobNormSq
  have h1 : ∀ i j : Fin N, ‖(star A) i j‖ ^ 2 = ‖A j i‖ ^ 2 := fun i j => by
    rw [Matrix.star_apply, norm_star]
  simp_rw [h1]
  exact Finset.sum_comm

private theorem frobNormSq_sub_comm {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq (A - B) = frobNormSq (B - A) := by
  rw [← neg_sub B A, frobNormSq_neg]

private theorem frobNormSq_smul_real {N : ℕ} (c : ℝ) (A : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq ((c : ℂ) • A) = (c ^ 2) * frobNormSq A := by
  unfold frobNormSq
  have h1 : ∀ i j : Fin N, ‖((c : ℂ) • A) i j‖ ^ 2 = (c ^ 2) * ‖A i j‖ ^ 2 := fun i j => by
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]
  simp_rw [h1, ← Finset.mul_sum]

private theorem matrix_close_to_SUN_nearUnitary_and_isUnit {N : ℕ}
    (Ubar : Matrix (Fin N) (Fin N) ℂ) (W : SUN N) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hclose : frobNormSq (Ubar - W.1) ≤ ε) :
    frobNormSq (star Ubar * Ubar - 1) ≤ 9 * ε ∧ IsUnit Ubar ∧ Ubar.det ≠ 0 := by
  let E : Matrix (Fin N) (Fin N) ℂ := (W⁻¹).1 * (Ubar - W.1)
  have hW_unit : W.1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp W.2).1
  have hWinv_unit : (W⁻¹).1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp (W⁻¹).2).1
  have hE_frob : frobNormSq E ≤ ε := by
    dsimp only [E]
    rwa [frobNormSq_unitary_mul_left hWinv_unit]
  have hUbar_fact : Ubar = W.1 * (1 + E) := by
    dsimp only [E]
    have hmul : W.1 * (W⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel W)
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, hmul, Matrix.one_mul]
    abel
  have hunit_defect : frobNormSq (star Ubar * Ubar - 1) ≤ 9 * ε := by
    have hstar_W : star W.1 * W.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp hW_unit
    have hident : star Ubar * Ubar - 1 = (star E + E) + star E * E := by
      rw [hUbar_fact, star_mul, star_add, star_one,
        Matrix.mul_assoc, ← Matrix.mul_assoc (star W.1), hstar_W, Matrix.one_mul,
        Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one]
      abel
    have hEE_le : frobNormSq (star E * E) ≤ ε := by
      have h1 : frobNormSq (star E * E) ≤ frobNormSq (star E) * frobNormSq E :=
        frobNormSq_mul_le _ _
      rw [frobNormSq_star] at h1
      have h2 : frobNormSq E * frobNormSq E ≤ 1 * ε :=
        mul_le_mul (le_trans hE_frob (le_of_lt hε1)) hE_frob (frobNormSq_nonneg _) zero_le_one
      linarith
    have hsqrt_sum :
        Real.sqrt (frobNormSq (star Ubar * Ubar - 1)) ≤ 3 * Real.sqrt ε := by
      rw [hident]
      calc Real.sqrt (frobNormSq ((star E + E) + star E * E))
          ≤ Real.sqrt (frobNormSq (star E + E)) +
              Real.sqrt (frobNormSq (star E * E)) := sqrt_frobNormSq_add_le _ _
        _ ≤ (Real.sqrt (frobNormSq (star E)) + Real.sqrt (frobNormSq E)) +
              Real.sqrt (frobNormSq (star E * E)) :=
            add_le_add (sqrt_frobNormSq_add_le _ _) le_rfl
        _ ≤ (Real.sqrt ε + Real.sqrt ε) + Real.sqrt ε := by
            rw [frobNormSq_star]
            exact add_le_add
              (add_le_add (Real.sqrt_le_sqrt hE_frob) (Real.sqrt_le_sqrt hE_frob))
              (Real.sqrt_le_sqrt hEE_le)
        _ = 3 * Real.sqrt ε := by ring
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_sum 2
    rw [Real.sq_sqrt (frobNormSq_nonneg _), mul_pow, Real.sq_sqrt hε0] at hsq
    linarith
  have h1E_ker : ∀ v : Fin N → ℂ, (1 + E).mulVec v = 0 → v = 0 := by
    intro v hv0
    by_contra hv_ne
    have hv_norm_pos : 0 < ∑ j : Fin N, ‖v j‖ ^ 2 := by
      have hex : ∃ j : Fin N, v j ≠ 0 := by
        by_contra hall
        simp only [not_exists, not_not] at hall
        exact hv_ne (funext hall)
      rcases hex with ⟨j₀, hj₀⟩
      exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hj₀) 2)
        (Finset.single_le_sum (fun j _ => sq_nonneg ‖v j‖) (Finset.mem_univ j₀))
    have hvi : ∀ i : Fin N,
        ‖v i‖ ^ 2 ≤ (∑ j : Fin N, ‖E i j‖ ^ 2) * (∑ j : Fin N, ‖v j‖ ^ 2) := by
      intro i
      have hi0 : v i + (E.mulVec v) i = 0 := by
        have h := congrFun hv0 i
        simpa only [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.zero_apply] using h
      have hvi_eq : v i = - ∑ j : Fin N, E i j * v j := by
        rw [Matrix.mulVec, dotProduct] at hi0
        exact eq_neg_of_add_eq_zero_left hi0
      have hn : ‖v i‖ ≤ ∑ j : Fin N, ‖E i j‖ * ‖v j‖ := by
        rw [hvi_eq, norm_neg]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => le_of_eq (norm_mul _ _))
      exact le_trans (pow_le_pow_left₀ (norm_nonneg _) hn 2)
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖E i j‖) (fun j => ‖v j‖))
    have hsum_v :
        (∑ i : Fin N, ‖v i‖ ^ 2) ≤ frobNormSq E * (∑ j : Fin N, ‖v j‖ ^ 2) := by
      calc (∑ i : Fin N, ‖v i‖ ^ 2)
          ≤ ∑ i : Fin N, ((∑ j : Fin N, ‖E i j‖ ^ 2) * (∑ j : Fin N, ‖v j‖ ^ 2)) :=
            Finset.sum_le_sum fun i _ => hvi i
        _ = frobNormSq E * (∑ j : Fin N, ‖v j‖ ^ 2) := by
            rw [← Finset.sum_mul]; rfl
    have hE_lt1 : frobNormSq E < 1 := lt_of_le_of_lt hE_frob hε1
    have hstrict : frobNormSq E * (∑ j : Fin N, ‖v j‖ ^ 2) < 1 * (∑ j : Fin N, ‖v j‖ ^ 2) :=
      mul_lt_mul_of_pos_right hE_lt1 hv_norm_pos
    linarith
  have hdet_1E : (1 + E).det ≠ 0 := by
    intro h0
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr h0 with ⟨v, hv_ne, hv0⟩
    exact hv_ne (h1E_ker v hv0)
  have hdet_W : W.1.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp W.2).2
  have hdet_Ubar : Ubar.det ≠ 0 := by
    rw [hUbar_fact, Matrix.det_mul, hdet_W, one_mul]
    exact hdet_1E
  have hu_Ubar : IsUnit Ubar :=
    (Matrix.isUnit_iff_isUnit_det Ubar).mpr (isUnit_iff_ne_zero.mpr hdet_Ubar)
  exact ⟨hunit_defect, hu_Ubar, hdet_Ubar⟩

private theorem frobNormSq_sub_eq_mul_inv_sub_one {N : ℕ} (A B : SUN N) :
    frobNormSq (A.1 - B.1) = frobNormSq ((A * B⁻¹).1 - 1) := by
  have hBinv : (B⁻¹).1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp (B⁻¹).2).1
  have h1 : (A.1 - B.1) * (B⁻¹).1 = (A * B⁻¹).1 - 1 := by
    have hBB : B.1 * (B⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel B)
    change (A.1 - B.1) * (B⁻¹).1 = A.1 * (B⁻¹).1 - 1
    rw [Matrix.sub_mul, hBB]
  rw [← frobNormSq_mul_unitary_right _ hBinv, h1]

private theorem frobNormSq_conj_sub_one {N : ℕ} (g P : SUN N) :
    frobNormSq ((g * P * g⁻¹).1 - 1) = frobNormSq (P.1 - 1) := by
  have h1 : (g * P * g⁻¹).1 - 1 = g.1 * (P.1 - 1) * (g⁻¹).1 := by
    have hgg : g.1 * (g⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel g)
    change g.1 * P.1 * (g⁻¹).1 - 1 = _
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hgg]
  rw [h1, frobNormSq_conj_SUN_local]

private def stapleIncidentPlaquette {L : Fin 4 → ℕ} (e : Link4D L)
    (q : { σ : Fin 4 // σ ≠ e.2 } × Bool) : Plaquette4D L :=
  let y := e.1
  let ρ := e.2
  let σ := q.1.1
  let base : Site4D L := if q.2 then y else unshiftSite y σ
  if h : ρ < σ then
    ⟨(base, ρ, σ), h⟩
  else
    ⟨(base, σ, ρ), lt_of_le_of_ne (not_lt.mp h) q.1.2⟩

private theorem stapled7LinkPaths_gaugeTransform {N : ℕ} {L : Fin 4 → ℕ}
    (e : Link4D L) (γ : Site4D L → SUN N) (U : GaugeConfig N L)
    (a : Option ({ σ : Fin 4 // σ ≠ e.2 } × Bool)) :
    stapled7LinkPaths e (gaugeTransform γ U) a =
      γ e.1 * stapled7LinkPaths e U a * (γ (shiftSite e.1 e.2))⁻¹ := by
  have hsh_comm : ∀ (w : Site4D L) {σ ρ : Fin 4}, σ ≠ ρ →
      shiftSite (shiftSite w σ) ρ = shiftSite (shiftSite w ρ) σ := by
    intro w σ ρ hne
    unfold shiftSite
    rw [Function.update_of_ne hne.symm, Function.update_of_ne hne, Function.update_comm hne]
  cases a with
  | none => rfl
  | some q =>
      rcases q with ⟨⟨σ, hne⟩, b⟩
      cases b
      · dsimp only [stapled7LinkPaths, gaugeTransform]
        have hz : shiftSite (unshiftSite e.1 σ) σ = e.1 := by
          ext τ; unfold shiftSite unshiftSite
          by_cases hτ : τ = σ
          · subst hτ; simp
          · simp [Function.update_of_ne hτ]
        have hz_comm : shiftSite (shiftSite (unshiftSite e.1 σ) e.2) σ = shiftSite e.1 e.2 := by
          rw [hsh_comm (unshiftSite e.1 σ) hne.symm, hz]
        rw [hz, hz_comm]
        group
      · dsimp only [stapled7LinkPaths, gaugeTransform]
        rw [hsh_comm e.1 hne]
        group

private theorem stapled7LinkPaths_frobNormSq_sub_eq_plaquette {N : ℕ} {L : Fin 4 → ℕ}
    (e : Link4D L) (U : GaugeConfig N L) (q : { σ : Fin 4 // σ ≠ e.2 } × Bool) :
    frobNormSq ((stapled7LinkPaths e U (some q)).1 - (stapled7LinkPaths e U none).1) =
      frobNormSq ((plaquetteHolonomy U (stapleIncidentPlaquette e q)).1 - 1) := by
  rcases q with ⟨⟨σ, hne⟩, b⟩
  have hz : shiftSite (unshiftSite e.1 σ) σ = e.1 := by
    ext τ; unfold shiftSite unshiftSite
    by_cases hτ : τ = σ
    · subst hτ; simp
    · simp [Function.update_of_ne hτ]
  cases b
  · by_cases hlt : e.2 < σ
    · rw [frobNormSq_sub_eq_mul_inv_sub_one,
        ← frobNormSq_conj_sub_one (U (unshiftSite e.1 σ, σ))]
      congr 2
      dsimp only [stapleIncidentPlaquette, stapled7LinkPaths]
      simp only [Bool.false_eq_true, ↓reduceIte, hlt, ↓reduceDIte]
      unfold plaquetteHolonomy
      dsimp only
      rw [hz]
      group
    · rw [frobNormSq_sub_comm, frobNormSq_sub_eq_mul_inv_sub_one,
        ← frobNormSq_conj_sub_one (U (unshiftSite e.1 σ, σ))]
      congr 2
      dsimp only [stapleIncidentPlaquette, stapled7LinkPaths]
      simp only [Bool.false_eq_true, ↓reduceIte, hlt, ↓reduceDIte]
      unfold plaquetteHolonomy
      dsimp only
      rw [hz]
      group
  · by_cases hlt : e.2 < σ
    · rw [frobNormSq_sub_comm, frobNormSq_sub_eq_mul_inv_sub_one]
      congr 2
      dsimp only [stapleIncidentPlaquette, stapled7LinkPaths]
      simp only [↓reduceIte, hlt, ↓reduceDIte]
      unfold plaquetteHolonomy
      dsimp only
      group
    · rw [frobNormSq_sub_eq_mul_inv_sub_one]
      congr 2
      dsimp only [stapleIncidentPlaquette, stapled7LinkPaths]
      simp only [↓reduceIte, hlt, ↓reduceDIte]
      rfl

/-- **Balaban / APE Renormalization-Group Block-Averaged Coarse-Link Small-Field Invertibility,
Near-Unitarity, and 7-Path 4D Stapled Link Exponential Concentration**:
1. **Deterministic Arbitrary-Path-Family Stability**: For every nonempty finite index set `ι` and
   every family `V : ι → SUN N`:
   - `rgBlockAveragedMatrix` transforms gauge-covariantly under two-sided `SU(N)` multiplication:
     `rgBlockAveragedMatrix (fun a => gL * V a * gR) = gL.1 * rgBlockAveragedMatrix V * gR.1`;
   - whenever `0 ≤ ε < 1` and `∀ a : ι, ‖V a - V a₀‖_F² ≤ ε` around a reference path `a₀ : ι`, the
     averaged coarse link matrix `Ū = rgBlockAveragedMatrix V` satisfies
     `‖Ū - V a₀‖_F² ≤ ε`, `‖Ū† Ū - I_N‖_F² ≤ 9 ε`, `IsUnit Ū`, and `Ū.det ≠ 0` (guaranteeing
     well-defined polar / `SU(N)` projection throughout the small-field sector).
2. **4D 7-Path Stapled Block-Link Concentration**: For every 4D link `e : Link4D L`, the 7-path
   direct+staple family `stapled7LinkPaths e U` (`Fintype.card = 7`) transforms gauge-covariantly
   from `e.1` to `shiftSite e.1 e.2`, and on every even 4D periodic torus (`N ≥ 2`,
   `L α = 2 M α ≥ 4`, `1 ≤ β`, `ln β ≤ L_1, L_2, L_3`) and `0 < ε < 1`, the probability that
   `Ū_7(e, U) = rgBlockAveragedMatrix (stapled7LinkPaths e U)` fails to be invertible, has
   vanishing determinant, violates `‖Ū_7† Ū_7 - I_N‖_F² ≤ 9 ε`, or violates
   `‖Ū_7 - U e‖_F² ≤ ε` is exponentially suppressed by
   `≤ 6 * exp(stage1CancelRate N - β ε / (2 N))`. -/
theorem rgBlockAveragedMatrix_smallField_invertibility_and_staple_concentration :
    (∀ {N : ℕ} {ι : Type} [Fintype ι] [Nonempty ι] (V : ι → SUN N),
      (∀ gL gR : SUN N,
        rgBlockAveragedMatrix (fun a => gL * V a * gR) =
          gL.1 * rgBlockAveragedMatrix V * gR.1) ∧
      (∀ (a₀ : ι) {ε : ℝ}, 0 ≤ ε → ε < 1 →
        (∀ a : ι, frobNormSq ((V a).1 - (V a₀).1) ≤ ε) →
          frobNormSq (rgBlockAveragedMatrix V - (V a₀).1) ≤ ε ∧
          frobNormSq (star (rgBlockAveragedMatrix V) * rgBlockAveragedMatrix V - 1) ≤ 9 * ε ∧
          IsUnit (rgBlockAveragedMatrix V) ∧
          (rgBlockAveragedMatrix V).det ≠ 0)) ∧
    (∀ {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] (e : Link4D L),
      Fintype.card (Option ({ σ : Fin 4 // σ ≠ e.2 } × Bool)) = 7 ∧
      (∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L),
        rgBlockAveragedMatrix (stapled7LinkPaths e (gaugeTransform γ U)) =
          (γ e.1).1 * rgBlockAveragedMatrix (stapled7LinkPaths e U) *
            ((γ (shiftSite e.1 e.2))⁻¹).1) ∧
      (∀ {M : Fin 4 → ℕ} {β ε : ℝ},
        2 ≤ N →
        (∀ α : Fin 4, L α = 2 * M α) →
        (∀ α : Fin 4, 2 ≤ M α) →
        1 ≤ β →
        (∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ)) →
        0 < ε → ε < 1 →
          wilsonProb N L β
              { U : GaugeConfig N L |
                let Ubar := rgBlockAveragedMatrix (stapled7LinkPaths e U)
                ¬IsUnit Ubar ∨ Ubar.det = 0 ∨
                  9 * ε < frobNormSq (star Ubar * Ubar - 1) ∨
                  ε < frobNormSq (Ubar - (U e).1) } ≤
            6 * Real.exp (stage1CancelRate N - (β * ε) / (2 * (N : ℝ))))) := by
  have hpart1 :
      ∀ {N : ℕ} {ι : Type} [Fintype ι] [Nonempty ι] (V : ι → SUN N),
        (∀ gL gR : SUN N,
          rgBlockAveragedMatrix (fun a => gL * V a * gR) =
            gL.1 * rgBlockAveragedMatrix V * gR.1) ∧
        (∀ (a₀ : ι) {ε : ℝ}, 0 ≤ ε → ε < 1 →
          (∀ a : ι, frobNormSq ((V a).1 - (V a₀).1) ≤ ε) →
            frobNormSq (rgBlockAveragedMatrix V - (V a₀).1) ≤ ε ∧
            frobNormSq (star (rgBlockAveragedMatrix V) * rgBlockAveragedMatrix V - 1) ≤ 9 * ε ∧
            IsUnit (rgBlockAveragedMatrix V) ∧
            (rgBlockAveragedMatrix V).det ≠ 0) := by
    intro N ι _ _ V
    refine ⟨?_, ?_⟩
    · intro gL gR
      unfold rgBlockAveragedMatrix
      have hval : (fun a : ι => (gL * V a * gR).1) = fun a => (gL.1 * (V a).1) * gR.1 := rfl
      simp_rw [hval]
      rw [Matrix.mul_smul, Matrix.smul_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    · intro a₀ ε hε0 hε1 hV
      let m : ℕ := Fintype.card ι
      have hm_pos : 0 < m := Fintype.card_pos
      have hmr_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
      have hmr_ne : (m : ℝ) ≠ 0 := ne_of_gt hmr_pos
      have hmc_ne : ((m : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hmr_ne
      let Ubar : Matrix (Fin N) (Fin N) ℂ := rgBlockAveragedMatrix V
      have hdiff_eq : Ubar - (V a₀).1 =
          ((1 / (m : ℝ) : ℝ) : ℂ) • ∑ a : ι, ((V a).1 - (V a₀).1) := by
        ext i j
        dsimp only [Ubar, rgBlockAveragedMatrix, m]
        rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
          Matrix.sum_apply, Matrix.sum_apply]
        simp only [Matrix.sub_apply, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, smul_eq_mul]
        push_cast
        field_simp [hmc_ne]
      have hclose : frobNormSq (Ubar - (V a₀).1) ≤ ε := by
        rw [hdiff_eq, frobNormSq_smul_real]
        have hentry : ∀ i j : Fin N,
            ‖(∑ a : ι, ((V a).1 - (V a₀).1)) i j‖ ^ 2 ≤
              (m : ℝ) * ∑ a : ι, ‖((V a).1 - (V a₀).1) i j‖ ^ 2 := by
          intro i j
          rw [Matrix.sum_apply]
          have hn : ‖∑ a : ι, ((V a).1 - (V a₀).1) i j‖ ≤
              ∑ a : ι, ‖((V a).1 - (V a₀).1) i j‖ := norm_sum_le _ _
          have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
            (fun _ => (1 : ℝ)) (fun a => ‖((V a).1 - (V a₀).1) i j‖)
          simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, mul_one] at hcs
          exact le_trans hsq hcs
        have hsum_frob :
            frobNormSq (∑ a : ι, ((V a).1 - (V a₀).1)) ≤
              (m : ℝ) * ∑ a : ι, frobNormSq ((V a).1 - (V a₀).1) := by
          unfold frobNormSq
          calc (∑ i : Fin N, ∑ j : Fin N, ‖(∑ a : ι, ((V a).1 - (V a₀).1)) i j‖ ^ 2)
              ≤ ∑ i : Fin N, ∑ j : Fin N,
                  ((m : ℝ) * ∑ a : ι, ‖((V a).1 - (V a₀).1) i j‖ ^ 2) :=
                Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
            _ = (m : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
                  ∑ a : ι, ‖((V a).1 - (V a₀).1) i j‖ ^ 2 := by
                simp_rw [← Finset.mul_sum]
            _ = (m : ℝ) * ∑ a : ι, ∑ i : Fin N, ∑ j : Fin N,
                  ‖((V a).1 - (V a₀).1) i j‖ ^ 2 := by
                congr 1
                exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
        calc ((1 / (m : ℝ)) ^ 2) * frobNormSq (∑ a : ι, ((V a).1 - (V a₀).1))
            ≤ ((1 / (m : ℝ)) ^ 2) * ((m : ℝ) * ∑ a : ι, frobNormSq ((V a).1 - (V a₀).1)) :=
              mul_le_mul_of_nonneg_left hsum_frob (sq_nonneg _)
          _ ≤ ((1 / (m : ℝ)) ^ 2) * ((m : ℝ) * ∑ _a : ι, ε) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hV a) (le_of_lt hmr_pos))
                (sq_nonneg _)
          _ = ε := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              dsimp only [m] at hmr_ne ⊢
              field_simp [hmr_ne]
      rcases matrix_close_to_SUN_nearUnitary_and_isUnit Ubar (V a₀) hε0 hε1 hclose with
        ⟨hunit_defect, hu_Ubar, hdet_Ubar⟩
      exact ⟨hclose, hunit_defect, hu_Ubar, hdet_Ubar⟩
  refine ⟨hpart1, ?_⟩
  intro N L _ e
  have hcard7 : Fintype.card (Option ({ σ : Fin 4 // σ ≠ e.2 } × Bool)) = 7 := by
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_bool, Fintype.card_subtype_compl,
      Fintype.card_fin, Fintype.card_unique]
  have hcov7 : ∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L),
      rgBlockAveragedMatrix (stapled7LinkPaths e (gaugeTransform γ U)) =
        (γ e.1).1 * rgBlockAveragedMatrix (stapled7LinkPaths e U) *
          ((γ (shiftSite e.1 e.2))⁻¹).1 := by
    intro γ U
    have hfn : stapled7LinkPaths e (gaugeTransform γ U) =
        fun a => γ e.1 * stapled7LinkPaths e U a * (γ (shiftSite e.1 e.2))⁻¹ :=
      funext (stapled7LinkPaths_gaugeTransform e γ U)
    rw [hfn]
    exact (hpart1 (stapled7LinkPaths e U)).1 (γ e.1) ((γ (shiftSite e.1 e.2))⁻¹)
  refine ⟨hcard7, hcov7, ?_⟩
  intro M β ε hN heven hM2 hβ hlogLs hε0 hε1
  classical
  have hZ_pos : 0 < partitionFunction N L β := partitionFunction_pos N L β
  let Idx6 := { σ : Fin 4 // σ ≠ e.2 } × Bool
  have hcard6 : Fintype.card Idx6 = 6 := by
    dsimp only [Idx6]
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_subtype_compl,
      Fintype.card_fin, Fintype.card_unique]
  let Ev : Idx6 → Set (GaugeConfig N L) := fun q =>
    { U : GaugeConfig N L |
      ε ≤ frobNormSq ((plaquetteHolonomy U (stapleIncidentPlaquette e q)).1 - 1) }
  have hEv_meas : ∀ q : Idx6, MeasurableSet (Ev q) := fun q =>
    (isClosed_le continuous_const (continuous_plaqFrobNormSq _)).measurableSet
  let Ebad : Set (GaugeConfig N L) :=
    { U : GaugeConfig N L |
      let Ubar := rgBlockAveragedMatrix (stapled7LinkPaths e U)
      ¬IsUnit Ubar ∨ Ubar.det = 0 ∨
        9 * ε < frobNormSq (star Ubar * Ubar - 1) ∨
        ε < frobNormSq (Ubar - (U e).1) }
  have hsub : Ebad ⊆ ⋃ q ∈ (Finset.univ : Finset Idx6), Ev q := by
    intro U hU
    by_contra hnot
    simp only [Set.mem_iUnion, Finset.mem_univ, not_exists, Ev,
      Set.mem_ofPred_eq, not_le] at hnot
    have hall : ∀ a : Option Idx6,
        frobNormSq ((stapled7LinkPaths e U a).1 - (stapled7LinkPaths e U none).1) ≤ ε := by
      intro a
      cases a with
      | none =>
          rw [sub_self]
          have h0 : frobNormSq (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by simp [frobNormSq]
          rw [h0]; exact le_of_lt hε0
      | some q =>
          rw [stapled7LinkPaths_frobNormSq_sub_eq_plaquette]
          exact le_of_lt (hnot q trivial)
    rcases (hpart1 (stapled7LinkPaths e U)).2 none (le_of_lt hε0) hε1 hall with
      ⟨hcl, hdef, hu, hdet⟩
    change ¬IsUnit _ ∨ _ ∨ _ ∨ _ at hU
    dsimp only [stapled7LinkPaths] at hcl
    rcases hU with h1 | h2 | h3 | h4
    · exact h1 hu
    · exact hdet h2
    · linarith
    · linarith
  have hmono_bad :
      wilsonProb N L β Ebad ≤ wilsonProb N L β (⋃ q ∈ (Finset.univ : Finset Idx6), Ev q) := by
    unfold wilsonProb
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
    exact MeasureTheory.integral_mono_measure
      (MeasureTheory.Measure.restrict_mono_set (configHaar N L) hsub)
      (Filter.Eventually.of_forall fun U => le_of_lt (boltzmannWeight_pos β U))
      ((continuous_boltzmannWeight β).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).integrableOn
  have hsubadd : ∀ S : Finset Idx6,
      wilsonProb N L β (⋃ q ∈ S, Ev q) ≤ ∑ q ∈ S, wilsonProb N L β (Ev q) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
        unfold wilsonProb; simp
    | @insert q s hq ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert hq]
        have hmeas_s : MeasurableSet (⋃ r ∈ s, Ev r) := by
          clear ih hq q
          induction s using Finset.induction_on with
          | empty => simp
          | @insert r t _ iht =>
              rw [Finset.set_biUnion_insert]
              exact (hEv_meas r).union iht
        have hu_le :
            wilsonProb N L β (Ev q ∪ ⋃ r ∈ s, Ev r) ≤
              wilsonProb N L β (Ev q) + wilsonProb N L β (⋃ r ∈ s, Ev r) := by
          unfold wilsonProb
          rw [← add_div]
          refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
          rw [← MeasureTheory.integral_indicator ((hEv_meas q).union hmeas_s),
            ← MeasureTheory.integral_indicator (hEv_meas q),
            ← MeasureTheory.integral_indicator hmeas_s,
            ← integral_add
              (((continuous_boltzmannWeight β).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)).indicator (hEv_meas q))
              (((continuous_boltzmannWeight β).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)).indicator hmeas_s)]
          refine integral_mono
            (((continuous_boltzmannWeight β).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)).indicator ((hEv_meas q).union hmeas_s))
            ((((continuous_boltzmannWeight β).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)).indicator (hEv_meas q)).add
              (((continuous_boltzmannWeight β).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)).indicator hmeas_s))
            fun U => ?_
          by_cases h1 : U ∈ Ev q <;> by_cases h2 : U ∈ ⋃ r ∈ s, Ev r
          · simp [h1, h2, le_of_lt (boltzmannWeight_pos β U)]
          · simp [h1, h2]
          · simp [h1, h2]
          · simp [h1, h2]
        exact le_trans hu_le (add_le_add le_rfl ih)
  have hsingle : ∀ q : Idx6,
      wilsonProb N L β (Ev q) ≤
        Real.exp (stage1CancelRate N - (β * ε) / (2 * (N : ℝ))) := by
    intro q
    let p := stapleIncidentPlaquette e q
    have hL1 : ∀ α : Fin 4, 1 ≤ L α := fun α => by
      have h1 := heven α; have h2 := hM2 α; omega
    have h1x1_eq : ∀ U : GaugeConfig N L,
        coarseBlockPlaquetteHolonomy p.1.2.1 p.1.2.2 1 p.1.1 U = plaquetteHolonomy U p := by
      intro U
      rcases p with ⟨⟨y, μ, ν⟩, hμν⟩
      unfold coarseBlockPlaquetteHolonomy plaquetteHolonomy shiftSite
      dsimp only
      simp only [axisLineHolonomy, Nat.cast_zero, add_zero, Function.update_eq_self,
        one_mul, Nat.cast_one]
    have htail :=
      (coarseBlockPlaquette_stokes_and_peierls_concentration p.2 1 p.1.1).2.2.2
        hN heven hM2 le_rfl (hL1 _) (hL1 _) hβ hlogLs |>.2.2 hε0
    simp_rw [h1x1_eq] at htail
    simpa only [Nat.cast_one, one_pow, mul_one] using htail
  calc wilsonProb N L β Ebad
      ≤ wilsonProb N L β (⋃ q ∈ (Finset.univ : Finset Idx6), Ev q) := hmono_bad
    _ ≤ ∑ q ∈ (Finset.univ : Finset Idx6), wilsonProb N L β (Ev q) := hsubadd Finset.univ
    _ ≤ ∑ _q ∈ (Finset.univ : Finset Idx6),
          Real.exp (stage1CancelRate N - (β * ε) / (2 * (N : ℝ))) :=
        Finset.sum_le_sum fun q _ => hsingle q
    _ = 6 * Real.exp (stage1CancelRate N - (β * ε) / (2 * (N : ℝ))) := by
        rw [Finset.sum_const, Finset.card_univ, hcard6, nsmul_eq_mul]
        norm_num
/-! ## 3. Non-Perturbative `𝔰𝔲(N)` Skew-Hermitian Linearization & `SU(N)`-to-Maxwell Action Convergence -/

/-- Orthogonal projection `(W - W†) / 2` of an `SU(N)` link matrix `W` onto the real Lie algebra
`𝔰𝔲(N)` of skew-Hermitian matrices (up to trace `(W - W†) / 2`, whose symmetric complement
`(W - I_N) - (W - W†) / 2 = -(W - I_N)† (W - I_N) / 2` is purely quadratic in `W - I_N`). -/
noncomputable def sunSkewProj {N : ℕ} (W : SUN N) : Matrix (Fin N) (Fin N) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (W.1 - star W.1)

/-- Linearized Abelian / Maxwell lattice field-strength tensor
`F_lin(V, p) = A(e_0) + A(e_1) - A(e_2) - A(e_3)` (`A(e) = sunSkewProj (V e)`) around oriented
plaquette `p = (x, μ, ν)` (`μ < ν`). -/
noncomputable def combLinearFieldStrength {N : ℕ} {L : Fin 4 → ℕ}
    (V : GaugeConfig N L) (p : Plaquette4D L) : Matrix (Fin N) (Fin N) ℂ :=
  sunSkewProj (V (plaquetteBoundaryLinks p 0)) +
    sunSkewProj (V (plaquetteBoundaryLinks p 1)) -
    sunSkewProj (V (plaquetteBoundaryLinks p 2)) -
    sunSkewProj (V (plaquetteBoundaryLinks p 3))

private theorem inv_val_eq_star_of_SUN {N : ℕ} (W : SUN N) :
    (W⁻¹).1 = star W.1 := by
  have hW : W.1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp W.2).1
  have hstar : star W.1 * W.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp hW
  have hinv : W.1 * (W⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel W)
  calc (W⁻¹).1 = 1 * (W⁻¹).1 := (Matrix.one_mul _).symm
    _ = (star W.1 * W.1) * (W⁻¹).1 := by rw [hstar]
    _ = star W.1 * (W.1 * (W⁻¹).1) := Matrix.mul_assoc _ _ _
    _ = star W.1 := by rw [hinv, Matrix.mul_one]

private theorem sunSkewProj_inv {N : ℕ} (W : SUN N) :
    sunSkewProj (W⁻¹) = -sunSkewProj W := by
  unfold sunSkewProj
  rw [inv_val_eq_star_of_SUN, star_star, ← smul_neg, neg_sub]

private theorem sqrt_frobNormSq_mul_le {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    Real.sqrt (frobNormSq (A * B)) ≤
      Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq B) := by
  rw [← Real.sqrt_mul (frobNormSq_nonneg A)]
  exact Real.sqrt_le_sqrt (frobNormSq_mul_le A B)

/-- **Exact `SU(N)` Skew-Hermitian Frobenius Pythagoras, Quartic Symmetric Remainder, and
Deterministic 4-Link Plaquette Curvature Linearization**:
1. For every `W : SUN N`:
   - `sunSkewProj W` is skew-Hermitian (`star (sunSkewProj W) = -sunSkewProj W`);
   - exact orthogonal Frobenius decomposition
     `‖W - I_N‖_F² = ‖sunSkewProj W‖_F² + ‖(W - I_N) - sunSkewProj W‖_F²`;
   - quartic symmetric remainder `‖(W - I_N) - sunSkewProj W‖_F² ≤ (1 / 4) ‖W - I_N‖_F⁴`
     (via `(W - I_N) - sunSkewProj W = -(W - I_N)† (W - I_N) / 2` on `SU(N)`).
2. On every 4D gauge configuration:
   - comb-tree links have identically zero linearized gauge potential
     (`isCombTreeLink e = true → sunSkewProj (combGaugeFix U e) = 0`);
   - for every configuration `V : GaugeConfig N L` and every plaquette `p : Plaquette4D L`,
     `‖(plaquetteHolonomy V p - I_N) - combLinearFieldStrength V p‖_F² ≤
       16 ∑_{k : Fin 4} ‖V (plaquetteBoundaryLinks p k) - I_N‖_F⁴`. -/
theorem unitary_skewHermitian_pythagoras_and_plaquette_linearization :
    (∀ {N : ℕ} (W : SUN N),
      star (sunSkewProj W) = -sunSkewProj W ∧
      frobNormSq (W.1 - 1) =
        frobNormSq (sunSkewProj W) + frobNormSq ((W.1 - 1) - sunSkewProj W) ∧
      frobNormSq ((W.1 - 1) - sunSkewProj W) ≤
        (1 / 4 : ℝ) * (frobNormSq (W.1 - 1)) ^ 2) ∧
    (∀ {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] (U : GaugeConfig N L) (e : Link4D L),
      isCombTreeLink e = true → sunSkewProj (combGaugeFix U e) = 0) ∧
    (∀ {N : ℕ} {L : Fin 4 → ℕ} (V : GaugeConfig N L) (p : Plaquette4D L),
      frobNormSq (((plaquetteHolonomy V p).1 - 1) - combLinearFieldStrength V p) ≤
        16 * ∑ k : Fin 4, (frobNormSq ((V (plaquetteBoundaryLinks p k)).1 - 1)) ^ 2) := by
  have hpart1 :
      ∀ {N : ℕ} (W : SUN N),
        star (sunSkewProj W) = -sunSkewProj W ∧
        frobNormSq (W.1 - 1) =
          frobNormSq (sunSkewProj W) + frobNormSq ((W.1 - 1) - sunSkewProj W) ∧
        frobNormSq ((W.1 - 1) - sunSkewProj W) ≤
          (1 / 4 : ℝ) * (frobNormSq (W.1 - 1)) ^ 2 := by
    intro N W
    let Δ : Matrix (Fin N) (Fin N) ℂ := W.1 - 1
    have hA_eq : sunSkewProj W = ((1 / 2 : ℝ) : ℂ) • (Δ - star Δ) := by
      dsimp only [sunSkewProj, Δ]
      rw [star_sub, star_one, sub_sub_sub_cancel_right]
    have hS_eq : (W.1 - 1) - sunSkewProj W = ((1 / 2 : ℝ) : ℂ) • (Δ + star Δ) := by
      change Δ - sunSkewProj W = _
      rw [hA_eq]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      push_cast; ring
    have hskew : star (sunSkewProj W) = -sunSkewProj W := by
      unfold sunSkewProj
      rw [star_smul, star_sub, star_star,
        show star (((1 / 2 : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) by simp,
        ← smul_neg, neg_sub]
    have hpyth :
        frobNormSq (W.1 - 1) =
          frobNormSq (sunSkewProj W) + frobNormSq ((W.1 - 1) - sunSkewProj W) := by
      rw [hS_eq, hA_eq]
      change frobNormSq Δ = _
      have hpara : ∀ u v : ℂ,
          ‖((1 / 2 : ℝ) : ℂ) * (u - v)‖ ^ 2 + ‖((1 / 2 : ℝ) : ℂ) * (u + v)‖ ^ 2 =
            (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 := by
        intro u v
        simp only [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
          Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
        norm_num
        ring
      have hentry_para : ∀ i j : Fin N,
          ‖(((1 / 2 : ℝ) : ℂ) • (Δ - star Δ)) i j‖ ^ 2 +
            ‖(((1 / 2 : ℝ) : ℂ) • (Δ + star Δ)) i j‖ ^ 2 =
          (‖Δ i j‖ ^ 2 + ‖(star Δ) i j‖ ^ 2) / 2 := by
        intro i j
        rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
          smul_eq_mul, smul_eq_mul]
        exact hpara (Δ i j) ((star Δ) i j)
      have hsum_add :
          frobNormSq (((1 / 2 : ℝ) : ℂ) • (Δ - star Δ)) +
            frobNormSq (((1 / 2 : ℝ) : ℂ) • (Δ + star Δ)) =
          (frobNormSq Δ + frobNormSq (star Δ)) / 2 := by
        unfold frobNormSq
        rw [← Finset.sum_add_distrib]
        have hrow : ∀ i : Fin N,
            (∑ j : Fin N, ‖(((1 / 2 : ℝ) : ℂ) • (Δ - star Δ)) i j‖ ^ 2) +
              (∑ j : Fin N, ‖(((1 / 2 : ℝ) : ℂ) • (Δ + star Δ)) i j‖ ^ 2) =
            ∑ j : Fin N, (‖Δ i j‖ ^ 2 + ‖(star Δ) i j‖ ^ 2) / 2 := by
          intro i
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => hentry_para i j
        simp_rw [hrow, ← Finset.sum_div, Finset.sum_add_distrib]
      rw [hsum_add, frobNormSq_star]
      ring
    have hrem :
        frobNormSq ((W.1 - 1) - sunSkewProj W) ≤
          (1 / 4 : ℝ) * (frobNormSq (W.1 - 1)) ^ 2 := by
      have hW_unit : W.1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
        (Matrix.mem_specialUnitaryGroup_iff.mp W.2).1
      have hstarW : star W.1 * W.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp hW_unit
      have hW_decomp : W.1 = 1 + Δ := by dsimp only [Δ]; abel
      have hquad : Δ + star Δ = -(star Δ * Δ) := by
        have h1 : (1 + star Δ) * (1 + Δ) = 1 := by
          have hst : 1 + star Δ = star W.1 := by
            rw [hW_decomp, star_add, star_one]
          rwa [hst, ← hW_decomp]
        have h2 : (1 + star Δ) * (1 + Δ) - 1 = (Δ + star Δ) + star Δ * Δ := by
          rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one]
          abel
        rw [h1, sub_self] at h2
        exact eq_neg_of_add_eq_zero_left h2.symm
      rw [hS_eq, hquad, smul_neg, frobNormSq_neg, frobNormSq_smul_real]
      calc ((1 / 2 : ℝ) ^ 2) * frobNormSq (star Δ * Δ)
          ≤ ((1 / 2 : ℝ) ^ 2) * (frobNormSq (star Δ) * frobNormSq Δ) :=
            mul_le_mul_of_nonneg_left (frobNormSq_mul_le _ _) (by norm_num)
        _ = (1 / 4 : ℝ) * (frobNormSq (W.1 - 1)) ^ 2 := by
            rw [frobNormSq_star]; dsimp only [Δ]; ring
    exact ⟨hskew, hpyth, hrem⟩
  refine ⟨hpart1, ?_, ?_⟩
  · intro N L _ U e he
    rw [(combGaugeFix_properties U).2.2.2.1 e he]
    change ((1 / 2 : ℝ) : ℂ) • ((1 : Matrix (Fin N) (Fin N) ℂ) - star 1) = 0
    rw [star_one, sub_self, smul_zero]
  · intro N L V p
    rcases p with ⟨⟨x, μ, ν⟩, hμν⟩
    let U0 : SUN N := V (x, μ)
    let U1 : SUN N := V (shiftSite x μ, ν)
    let U2 : SUN N := V (shiftSite x ν, μ)
    let U3 : SUN N := V (x, ν)
    let W0 : SUN N := U0
    let W1 : SUN N := U1
    let W2 : SUN N := U2⁻¹
    let W3 : SUN N := U3⁻¹
    let d : Fin 4 → ℝ := fun k =>
      frobNormSq ((V (plaquetteBoundaryLinks ⟨(x, μ, ν), hμν⟩ k)).1 - 1)
    have hd0 : frobNormSq (W0.1 - 1) = d 0 := rfl
    have hd1 : frobNormSq (W1.1 - 1) = d 1 := rfl
    have hd2 : frobNormSq (W2.1 - 1) = d 2 := by
      dsimp only [W2, U2, d, plaquetteBoundaryLinks]
      exact frobNormSq_inv_sub_one _
    have hd3 : frobNormSq (W3.1 - 1) = d 3 := by
      dsimp only [W3, U3, d, plaquetteBoundaryLinks]
      exact frobNormSq_inv_sub_one _
    have hplaq_eq :
        plaquetteHolonomy V ⟨(x, μ, ν), hμν⟩ = ((W0 * W1) * W2) * W3 := rfl
    have hlin_eq :
        combLinearFieldStrength V ⟨(x, μ, ν), hμν⟩ =
          sunSkewProj W0 + sunSkewProj W1 + sunSkewProj W2 + sunSkewProj W3 := by
      unfold combLinearFieldStrength
      dsimp only [plaquetteBoundaryLinks, W0, W1, W2, W3, U0, U1, U2, U3]
      rw [sunSkewProj_inv, sunSkewProj_inv]
      abel
    let S0 : Matrix (Fin N) (Fin N) ℂ := (W0.1 - 1) - sunSkewProj W0
    let S1 : Matrix (Fin N) (Fin N) ℂ := (W1.1 - 1) - sunSkewProj W1
    let S2 : Matrix (Fin N) (Fin N) ℂ := (W2.1 - 1) - sunSkewProj W2
    let S3 : Matrix (Fin N) (Fin N) ℂ := (W3.1 - 1) - sunSkewProj W3
    let C1 : Matrix (Fin N) (Fin N) ℂ := (W0.1 - 1) * (W1.1 - 1)
    let C2 : Matrix (Fin N) (Fin N) ℂ := ((W0 * W1).1 - 1) * (W2.1 - 1)
    let C3 : Matrix (Fin N) (Fin N) ℂ := (((W0 * W1) * W2).1 - 1) * (W3.1 - 1)
    have hmul_sub : ∀ X Y : SUN N,
        (X * Y).1 - 1 = (X.1 - 1) + (Y.1 - 1) + (X.1 - 1) * (Y.1 - 1) := by
      intro X Y
      change X.1 * Y.1 - 1 = (X.1 - 1) + (Y.1 - 1) + (X.1 - 1) * (Y.1 - 1)
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one]
      abel
    have hR_decomp :
        ((plaquetteHolonomy V ⟨(x, μ, ν), hμν⟩).1 - 1) -
          combLinearFieldStrength V ⟨(x, μ, ν), hμν⟩ =
        (((S0 + S1) + (S2 + S3)) + (C1 + C2)) + C3 := by
      have hs3 : (((W0 * W1) * W2) * W3).1 - 1 =
          (((W0 * W1) * W2).1 - 1) + (W3.1 - 1) + C3 := hmul_sub ((W0 * W1) * W2) W3
      have hs2 : ((W0 * W1) * W2).1 - 1 =
          ((W0 * W1).1 - 1) + (W2.1 - 1) + C2 := hmul_sub (W0 * W1) W2
      have hs1 : (W0 * W1).1 - 1 =
          (W0.1 - 1) + (W1.1 - 1) + C1 := hmul_sub W0 W1
      rw [hplaq_eq, hlin_eq, hs3, hs2, hs1]
      change ((W0.1 - 1) + (W1.1 - 1) + C1 + (W2.1 - 1) + C2 + (W3.1 - 1) + C3) -
          (sunSkewProj W0 + sunSkewProj W1 + sunSkewProj W2 + sunSkewProj W3) =
        ((((W0.1 - 1 - sunSkewProj W0) + (W1.1 - 1 - sunSkewProj W1)) +
          ((W2.1 - 1 - sunSkewProj W2) + (W3.1 - 1 - sunSkewProj W3))) +
          (C1 + C2)) + C3
      abel
    have hS_sqrt : ∀ (W : SUN N),
        Real.sqrt (frobNormSq ((W.1 - 1) - sunSkewProj W)) ≤
          (1 / 2 : ℝ) * frobNormSq (W.1 - 1) := by
      intro W
      have hle := (hpart1 W).2.2
      have h1 : (1 / 4 : ℝ) * (frobNormSq (W.1 - 1)) ^ 2 =
          ((1 / 2 : ℝ) * frobNormSq (W.1 - 1)) ^ 2 := by ring
      rw [h1] at hle
      have hnn : 0 ≤ (1 / 2 : ℝ) * frobNormSq (W.1 - 1) :=
        mul_nonneg (by norm_num) (frobNormSq_nonneg _)
      simpa only [Real.sqrt_sq hnn] using Real.sqrt_le_sqrt hle
    have hamgm_sqrt : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
        Real.sqrt a * Real.sqrt b ≤ (a + b) / 2 := by
      intro a b ha hb
      have hsq : 0 ≤ (Real.sqrt a - Real.sqrt b) ^ 2 := sq_nonneg _
      have hexp : (Real.sqrt a - Real.sqrt b) ^ 2 =
          (Real.sqrt a) ^ 2 + (Real.sqrt b) ^ 2 - 2 * (Real.sqrt a * Real.sqrt b) := by ring
      rw [hexp, Real.sq_sqrt ha, Real.sq_sqrt hb] at hsq
      linarith
    have hd_nn : ∀ k : Fin 4, 0 ≤ d k := fun k => frobNormSq_nonneg _
    have hC1_le : Real.sqrt (frobNormSq C1) ≤ (d 0 + d 1) / 2 := by
      dsimp only [C1]
      calc Real.sqrt (frobNormSq ((W0.1 - 1) * (W1.1 - 1)))
          ≤ Real.sqrt (frobNormSq (W0.1 - 1)) * Real.sqrt (frobNormSq (W1.1 - 1)) :=
            sqrt_frobNormSq_mul_le _ _
        _ ≤ (d 0 + d 1) / 2 := by
            rw [hd0, hd1]; exact hamgm_sqrt (hd_nn 0) (hd_nn 1)
    have hC2_le : Real.sqrt (frobNormSq C2) ≤ d 0 / 2 + d 1 / 2 + d 2 := by
      dsimp only [C2]
      have h01 : Real.sqrt (frobNormSq ((W0 * W1).1 - 1)) ≤
          Real.sqrt (d 0) + Real.sqrt (d 1) := by
        simpa only [hd0, hd1] using sqrt_frobNormSq_mul_sub_one_le_local W0 W1
      calc Real.sqrt (frobNormSq (((W0 * W1).1 - 1) * (W2.1 - 1)))
          ≤ Real.sqrt (frobNormSq ((W0 * W1).1 - 1)) * Real.sqrt (frobNormSq (W2.1 - 1)) :=
            sqrt_frobNormSq_mul_le _ _
        _ ≤ (Real.sqrt (d 0) + Real.sqrt (d 1)) * Real.sqrt (d 2) := by
            rw [hd2]; exact mul_le_mul_of_nonneg_right h01 (Real.sqrt_nonneg _)
        _ = Real.sqrt (d 0) * Real.sqrt (d 2) + Real.sqrt (d 1) * Real.sqrt (d 2) := by ring
        _ ≤ (d 0 + d 2) / 2 + (d 1 + d 2) / 2 :=
            add_le_add (hamgm_sqrt (hd_nn 0) (hd_nn 2)) (hamgm_sqrt (hd_nn 1) (hd_nn 2))
        _ = d 0 / 2 + d 1 / 2 + d 2 := by ring
    have hC3_le :
        Real.sqrt (frobNormSq C3) ≤ d 0 / 2 + d 1 / 2 + d 2 / 2 + (3 / 2 : ℝ) * d 3 := by
      dsimp only [C3]
      have h012 : Real.sqrt (frobNormSq (((W0 * W1) * W2).1 - 1)) ≤
          Real.sqrt (d 0) + Real.sqrt (d 1) + Real.sqrt (d 2) := by
        calc Real.sqrt (frobNormSq (((W0 * W1) * W2).1 - 1))
            ≤ Real.sqrt (frobNormSq ((W0 * W1).1 - 1)) +
                Real.sqrt (frobNormSq (W2.1 - 1)) :=
              sqrt_frobNormSq_mul_sub_one_le_local (W0 * W1) W2
          _ ≤ (Real.sqrt (d 0) + Real.sqrt (d 1)) + Real.sqrt (d 2) := by
              rw [hd2]
              refine add_le_add ?_ le_rfl
              simpa only [hd0, hd1] using sqrt_frobNormSq_mul_sub_one_le_local W0 W1
      calc Real.sqrt (frobNormSq ((((W0 * W1) * W2).1 - 1) * (W3.1 - 1)))
          ≤ Real.sqrt (frobNormSq (((W0 * W1) * W2).1 - 1)) *
              Real.sqrt (frobNormSq (W3.1 - 1)) := sqrt_frobNormSq_mul_le _ _
        _ ≤ (Real.sqrt (d 0) + Real.sqrt (d 1) + Real.sqrt (d 2)) * Real.sqrt (d 3) := by
            rw [hd3]; exact mul_le_mul_of_nonneg_right h012 (Real.sqrt_nonneg _)
        _ = Real.sqrt (d 0) * Real.sqrt (d 3) + Real.sqrt (d 1) * Real.sqrt (d 3) +
              Real.sqrt (d 2) * Real.sqrt (d 3) := by ring
        _ ≤ (d 0 + d 3) / 2 + (d 1 + d 3) / 2 + (d 2 + d 3) / 2 :=
            add_le_add (add_le_add (hamgm_sqrt (hd_nn 0) (hd_nn 3))
              (hamgm_sqrt (hd_nn 1) (hd_nn 3))) (hamgm_sqrt (hd_nn 2) (hd_nn 3))
        _ = d 0 / 2 + d 1 / 2 + d 2 / 2 + (3 / 2 : ℝ) * d 3 := by ring
    have hS0_le : Real.sqrt (frobNormSq S0) ≤ (1 / 2 : ℝ) * d 0 := by
      simpa only [S0, hd0] using hS_sqrt W0
    have hS1_le : Real.sqrt (frobNormSq S1) ≤ (1 / 2 : ℝ) * d 1 := by
      simpa only [S1, hd1] using hS_sqrt W1
    have hS2_le : Real.sqrt (frobNormSq S2) ≤ (1 / 2 : ℝ) * d 2 := by
      simpa only [S2, hd2] using hS_sqrt W2
    have hS3_le : Real.sqrt (frobNormSq S3) ≤ (1 / 2 : ℝ) * d 3 := by
      simpa only [S3, hd3] using hS_sqrt W3
    have hsqrt_R :
        Real.sqrt
          (frobNormSq (((plaquetteHolonomy V ⟨(x, μ, ν), hμν⟩).1 - 1) -
            combLinearFieldStrength V ⟨(x, μ, ν), hμν⟩)) ≤
          2 * (d 0 + d 1 + d 2 + d 3) := by
      rw [hR_decomp]
      have htri1 := sqrt_frobNormSq_add_le (((S0 + S1) + (S2 + S3)) + (C1 + C2)) C3
      have htri2 := sqrt_frobNormSq_add_le ((S0 + S1) + (S2 + S3)) (C1 + C2)
      have htri3 := sqrt_frobNormSq_add_le (S0 + S1) (S2 + S3)
      have htri4 := sqrt_frobNormSq_add_le S0 S1
      have htri5 := sqrt_frobNormSq_add_le S2 S3
      have htri6 := sqrt_frobNormSq_add_le C1 C2
      linarith
    have hsq_R := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_R 2
    rw [Real.sq_sqrt (frobNormSq_nonneg _)] at hsq_R
    have hcs4 : (d 0 + d 1 + d 2 + d 3) ^ 2 ≤ 4 * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4))
        (fun _ => (1 : ℝ)) d
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Fin.sum_univ_four] at h
      norm_num at h
      linarith
    calc frobNormSq (((plaquetteHolonomy V ⟨(x, μ, ν), hμν⟩).1 - 1) -
            combLinearFieldStrength V ⟨(x, μ, ν), hμν⟩)
        ≤ (2 * (d 0 + d 1 + d 2 + d 3)) ^ 2 := hsq_R
      _ = 4 * (d 0 + d 1 + d 2 + d 3) ^ 2 := by ring
      _ ≤ 4 * (4 * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs4 (by norm_num)
      _ = 16 * ∑ k : Fin 4, d k ^ 2 := by
          rw [Fin.sum_univ_four]; ring

private theorem continuous_combGaugeFix_local {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] :
    Continuous (combGaugeFix (N := N) (L := L)) := by
  have hmap : ∀ x : Site4D L, Continuous (fun U : GaugeConfig N L => combGaugeMap U x) := by
    intro x
    unfold combGaugeMap
    exact (((continuous_axisLineHolonomy_local 0 0 (x 0).val).mul
      (continuous_axisLineHolonomy_local 1 _ (x 1).val)).mul
      (continuous_axisLineHolonomy_local 2 _ (x 2).val)).mul
      (continuous_axisLineHolonomy_local 3 _ (x 3).val)
  refine continuous_pi fun e => ?_
  unfold combGaugeFix gaugeTransform
  exact ((hmap e.1).mul (continuous_apply e)).mul (hmap _).inv

private theorem continuous_matrix_star {X : Type*} [TopologicalSpace X] {N : ℕ}
    {f : X → Matrix (Fin N) (Fin N) ℂ} (hf : Continuous f) :
    Continuous (fun x => star (f x)) :=
  continuous_pi fun i => continuous_pi fun j =>
    continuous_star.comp ((continuous_apply i).comp ((continuous_apply j).comp hf))

private theorem continuous_sunSkewProj_comp {X : Type*} [TopologicalSpace X] {N : ℕ}
    {f : X → SUN N} (hf : Continuous f) :
    Continuous (fun x => sunSkewProj (f x)) := by
  unfold sunSkewProj
  exact (continuous_const : Continuous fun _ : X => ((1 / 2 : ℝ) : ℂ)).smul
    (hf.subtype_val.sub (continuous_matrix_star hf.subtype_val))

private theorem shiftSite_spatialSum_le {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (x : Site4D L) (α : Fin 4) :
    ((shiftSite x α) 1).val + ((shiftSite x α) 2).val + ((shiftSite x α) 3).val ≤
      (x 1).val + (x 2).val + (x 3).val + 1 := by
  have hval_add1 : ∀ τ : Fin 4, (x τ + 1).val ≤ (x τ).val + 1 := by
    intro τ
    rw [ZMod.val_add]
    have hmod : ((x τ).val + (1 : ZMod (L τ)).val) % L τ ≤ (x τ).val + (1 : ZMod (L τ)).val :=
      Nat.mod_le _ _
    have h1 : (1 : ZMod (L τ)).val ≤ 1 := by
      rw [ZMod.val_one_eq_one_mod]
      exact Nat.mod_le 1 (L τ)
    omega
  unfold shiftSite
  fin_cases α
  · change (Function.update x 0 (x 0 + 1) 1).val +
        (Function.update x 0 (x 0 + 1) 2).val +
        (Function.update x 0 (x 0 + 1) 3).val ≤ _
    rw [Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0),
      Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0),
      Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0)]
    omega
  · change (Function.update x 1 (x 1 + 1) 1).val +
        (Function.update x 1 (x 1 + 1) 2).val +
        (Function.update x 1 (x 1 + 1) 3).val ≤ _
    rw [Function.update_self,
      Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1),
      Function.update_of_ne (by decide : (3 : Fin 4) ≠ 1)]
    have h := hval_add1 1; omega
  · change (Function.update x 2 (x 2 + 1) 1).val +
        (Function.update x 2 (x 2 + 1) 2).val +
        (Function.update x 2 (x 2 + 1) 3).val ≤ _
    rw [Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2),
      Function.update_self,
      Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2)]
    have h := hval_add1 2; omega
  · change (Function.update x 3 (x 3 + 1) 1).val +
        (Function.update x 3 (x 3 + 1) 2).val +
        (Function.update x 3 (x 3 + 1) 3).val ≤ _
    rw [Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3),
      Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3),
      Function.update_self]
    have h := hval_add1 3; omega

/-- **Non-Perturbative Weak-Coupling (`β → ∞`) Convergence of the 4D `SU(N)` Wilson Plaquette
Action Density to the Free Maxwell Quadratic Gauge Action in Comb Gauge**:
On every even 4D periodic torus `L α = 2 * M α` (`2 ≤ M α`, `N ≥ 2`) at coupling `1 ≤ β` with
`∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ)` (uniformly across all temporal extents `L 0 ≥ 4` with
zero `Real.log β ≤ L 0` restriction), for every non-wrapping plaquette `p : Plaquette4D L`
(`(p.1.1 p.1.2.1).val + 1 < L p.1.2.1 ∧ (p.1.1 p.1.2.2).val + 1 < L p.1.2.2`) at spatial depth
`D_p = (p.1.1 1).val + (p.1.1 2).val + (p.1.1 3).val + 1` (independent of Euclidean time
`p.1.1 0` and of the 4D torus dimensions `L`):
1. **Non-Abelian Curvature `L²(μ_β)` Linearization (`O_N(D_p⁴ / β²)` vs. `Θ_N(1 / β)`)**:
   `⟨‖(plaquetteHolonomy (combGaugeFix U) p - I_N) - combLinearFieldStrength (combGaugeFix U) p‖_F²⟩_β ≤
     512 N² · exp(stage1CancelRate N) · D_p⁴ / β²`.
2. **`β`-Scaled Action-Density `L¹(μ_β)` Maxwell Convergence (`O_N(D_p² / √β) → 0`)**:
   `⟨|β (1 - Re Tr(U_p) / N) - (β / (2 N)) ‖combLinearFieldStrength (combGaugeFix U) p‖_F²|⟩_β ≤
     32 √(N · stage1CancelRate N · exp(stage1CancelRate N)) · D_p² / √β +
     256 N · exp(stage1CancelRate N) · D_p⁴ / β`. -/
theorem combGauge_nonAbelian_to_maxwell_action_linearization
    {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] {M : Fin 4 → ℕ}
    (heven : ∀ α : Fin 4, L α = 2 * M α) (hM2 : ∀ α : Fin 4, 2 ≤ M α)
    {β : ℝ} (hβ : 1 ≤ β) (hlogLs : ∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ))
    (p : Plaquette4D L)
    (hnonwrap : (p.1.1 p.1.2.1).val + 1 < L p.1.2.1 ∧ (p.1.1 p.1.2.2).val + 1 < L p.1.2.2) :
    let D_p : ℕ := (p.1.1 1).val + (p.1.1 2).val + (p.1.1 3).val + 1
    wilsonExpectation N L β
        (fun U =>
          frobNormSq (((plaquetteHolonomy (combGaugeFix U) p).1 - 1) -
            combLinearFieldStrength (combGaugeFix U) p)) ≤
      (512 * (N : ℝ) ^ 2 * Real.exp (stage1CancelRate N) * ((D_p : ℝ) ^ 4)) / β ^ 2 ∧
    wilsonExpectation N L β
        (fun U =>
          |β * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) -
            (β / (2 * (N : ℝ))) *
              frobNormSq (combLinearFieldStrength (combGaugeFix U) p)|) ≤
      (32 * Real.sqrt ((N : ℝ) * stage1CancelRate N * Real.exp (stage1CancelRate N)) *
          ((D_p : ℝ) ^ 2)) / Real.sqrt β +
        (256 * (N : ℝ) * Real.exp (stage1CancelRate N) * ((D_p : ℝ) ^ 4)) / β := by
  classical
  intro D_p
  have hN1 : 1 ≤ N := by omega
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hDp_pos : 0 < D_p := by dsimp only [D_p]; omega
  have hDpr_pos : (0 : ℝ) < (D_p : ℝ) := Nat.cast_pos.mpr hDp_pos
  have hcont_combLink : ∀ e : Link4D L,
      Continuous (fun U : GaugeConfig N L => combGaugeFix U e) := fun e =>
    (continuous_apply e).comp continuous_combGaugeFix_local
  have hcont_combFrob : ∀ e : Link4D L,
      Continuous (fun U : GaugeConfig N L => frobNormSq ((combGaugeFix U e).1 - 1)) := fun e =>
    continuous_frobNormSq_comp (((hcont_combLink e).subtype_val).sub continuous_const)
  have hcont_linF : Continuous
      (fun U : GaugeConfig N L => combLinearFieldStrength (combGaugeFix U) p) := by
    unfold combLinearFieldStrength
    exact (((continuous_sunSkewProj_comp (hcont_combLink _)).add
      (continuous_sunSkewProj_comp (hcont_combLink _))).sub
      (continuous_sunSkewProj_comp (hcont_combLink _))).sub
      (continuous_sunSkewProj_comp (hcont_combLink _))
  have hcont_combPlaq : Continuous
      (fun U : GaugeConfig N L => (plaquetteHolonomy (combGaugeFix U) p).1 - 1) :=
    (((continuous_plaquetteHolonomy p).comp continuous_combGaugeFix_local).subtype_val).sub
      continuous_const
  have hcont_R : Continuous
      (fun U : GaugeConfig N L =>
        frobNormSq (((plaquetteHolonomy (combGaugeFix U) p).1 - 1) -
          combLinearFieldStrength (combGaugeFix U) p)) :=
    continuous_frobNormSq_comp (hcont_combPlaq.sub hcont_linF)
  -- Fourth-moment (`O_N(D_p⁴ / β²)`) bound on each of the 4 boundary links of `p`
  have hlink_bdy_info : ∀ k : Fin 4,
      let ek := plaquetteBoundaryLinks p k
      (ek.1 ek.2).val + 1 < L ek.2 ∧
        (ek.1 1).val + (ek.1 2).val + (ek.1 3).val ≤ D_p := by
    intro k
    have hDp_eq : D_p = (p.1.1 1).val + (p.1.1 2).val + (p.1.1 3).val + 1 := rfl
    rw [hDp_eq]
    rcases p with ⟨⟨x, μ, ν⟩, hμν⟩
    dsimp only at hnonwrap ⊢
    have hne : μ ≠ ν := ne_of_lt hμν
    fin_cases k
    · dsimp only [plaquetteBoundaryLinks]
      exact ⟨hnonwrap.1, by omega⟩
    · dsimp only [plaquetteBoundaryLinks]
      refine ⟨?_, shiftSite_spatialSum_le x μ⟩
      unfold shiftSite
      rw [Function.update_of_ne hne.symm]
      exact hnonwrap.2
    · dsimp only [plaquetteBoundaryLinks]
      refine ⟨?_, shiftSite_spatialSum_le x ν⟩
      unfold shiftSite
      rw [Function.update_of_ne hne]
      exact hnonwrap.1
    · dsimp only [plaquetteBoundaryLinks]
      exact ⟨hnonwrap.2, by omega⟩
  have hlink_fourth : ∀ k : Fin 4,
      wilsonExpectation N L β
          (fun U => (frobNormSq ((combGaugeFix U (plaquetteBoundaryLinks p k)).1 - 1)) ^ 2) ≤
        (8 * (N : ℝ) ^ 2 * Real.exp (stage1CancelRate N) * ((D_p : ℝ) ^ 4)) / β ^ 2 := by
    intro k
    let ek := plaquetteBoundaryLinks p k
    rcases hlink_bdy_info k with ⟨hek_lt, hek_sp⟩
    let Γ := combSheetPlaquettes ek
    have hcard_le : Γ.card ≤ D_p :=
      le_trans (frobNormSq_combGaugeFix_sub_one_le_combSheet (N := N) (fun _ => 1) hek_lt).2.1
        hek_sp
    have hcard_r : (Γ.card : ℝ) ≤ (D_p : ℝ) := by exact_mod_cast hcard_le
    have hpt_sq : ∀ U : GaugeConfig N L,
        (frobNormSq ((combGaugeFix U ek).1 - 1)) ^ 2 ≤
          ((Γ.card : ℝ) ^ 3) * ∑ q ∈ Γ, (frobNormSq ((plaquetteHolonomy U q).1 - 1)) ^ 2 := by
      intro U
      have h1 := pow_le_pow_left₀ (frobNormSq_nonneg _)
        (frobNormSq_combGaugeFix_sub_one_le_combSheet U hek_lt).2.2 2
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Γ (fun _ => (1 : ℝ))
        (fun q => frobNormSq ((plaquetteHolonomy U q).1 - 1))
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
      calc (frobNormSq ((combGaugeFix U ek).1 - 1)) ^ 2
          ≤ ((Γ.card : ℝ) * ∑ q ∈ Γ, frobNormSq ((plaquetteHolonomy U q).1 - 1)) ^ 2 := h1
        _ = ((Γ.card : ℝ) ^ 2) * (∑ q ∈ Γ, frobNormSq ((plaquetteHolonomy U q).1 - 1)) ^ 2 := by
            ring
        _ ≤ ((Γ.card : ℝ) ^ 2) * ((Γ.card : ℝ) *
              ∑ q ∈ Γ, (frobNormSq ((plaquetteHolonomy U q).1 - 1)) ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        _ = ((Γ.card : ℝ) ^ 3) *
              ∑ q ∈ Γ, (frobNormSq ((plaquetteHolonomy U q).1 - 1)) ^ 2 := by ring
    have hmono := wilsonExpectation_mono β
      (f := fun U => (frobNormSq ((combGaugeFix U ek).1 - 1)) ^ 2)
      (g := fun U => ((Γ.card : ℝ) ^ 3) *
        ∑ q ∈ Γ, (frobNormSq ((plaquetteHolonomy U q).1 - 1)) ^ 2)
      ((hcont_combFrob ek).pow 2)
      ((continuous_finsetSum Γ fun q _ => (continuous_plaqFrobNormSq q).pow 2).const_mul _)
      hpt_sq
    rw [wilsonExpectation_const_mul,
      wilsonExpectation_finsetSum β Γ
        (fun q U => (frobNormSq ((plaquetteHolonomy U q).1 - 1)) ^ 2)
        (fun q _ => (continuous_plaqFrobNormSq q).pow 2)] at hmono
    calc wilsonExpectation N L β (fun U => (frobNormSq ((combGaugeFix U ek).1 - 1)) ^ 2)
        ≤ ((Γ.card : ℝ) ^ 3) * ∑ q ∈ Γ,
            wilsonExpectation N L β
              (fun U => (frobNormSq ((plaquetteHolonomy U q).1 - 1)) ^ 2) := hmono
      _ ≤ ((Γ.card : ℝ) ^ 3) * ∑ _q ∈ Γ,
            ((8 * (N : ℝ) ^ 2 * Real.exp (stage1CancelRate N)) / β ^ 2) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun q _ =>
              singlePlaquette_frobNormSq_sq_expect_le hN heven hM2 hβ hlogLs q)
            (pow_nonneg (Nat.cast_nonneg _) 3)
      _ = ((Γ.card : ℝ) ^ 4) * ((8 * (N : ℝ) ^ 2 * Real.exp (stage1CancelRate N)) / β ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ((D_p : ℝ) ^ 4) * ((8 * (N : ℝ) ^ 2 * Real.exp (stage1CancelRate N)) / β ^ 2) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_r 4)
            (by positivity)
      _ = (8 * (N : ℝ) ^ 2 * Real.exp (stage1CancelRate N) * ((D_p : ℝ) ^ 4)) / β ^ 2 := by ring
  -- Part 1: Curvature `L²(μ_β)` linearization
  have hcurv_L2 :
      wilsonExpectation N L β
          (fun U =>
            frobNormSq (((plaquetteHolonomy (combGaugeFix U) p).1 - 1) -
              combLinearFieldStrength (combGaugeFix U) p)) ≤
        (512 * (N : ℝ) ^ 2 * Real.exp (stage1CancelRate N) * ((D_p : ℝ) ^ 4)) / β ^ 2 := by
    have hcont_sum4 : Continuous
        (fun U : GaugeConfig N L =>
          (16 : ℝ) *
            ∑ k : Fin 4,
              (frobNormSq ((combGaugeFix U (plaquetteBoundaryLinks p k)).1 - 1)) ^ 2) := by
      refine continuous_const.mul (continuous_finsetSum Finset.univ fun k _ => ?_)
      exact (hcont_combFrob (plaquetteBoundaryLinks p k)).pow 2
    have hmono := wilsonExpectation_mono β
      (f := fun U =>
        frobNormSq (((plaquetteHolonomy (combGaugeFix U) p).1 - 1) -
          combLinearFieldStrength (combGaugeFix U) p))
      (g := fun U => (16 : ℝ) *
        ∑ k : Fin 4, (frobNormSq ((combGaugeFix U (plaquetteBoundaryLinks p k)).1 - 1)) ^ 2)
      hcont_R hcont_sum4
      (fun U => unitary_skewHermitian_pythagoras_and_plaquette_linearization.2.2
        (combGaugeFix U) p)
    rw [wilsonExpectation_const_mul,
      wilsonExpectation_finsetSum β Finset.univ
        (fun k U => (frobNormSq ((combGaugeFix U (plaquetteBoundaryLinks p k)).1 - 1)) ^ 2)
        (fun k _ => (hcont_combFrob (plaquetteBoundaryLinks p k)).pow 2)] at hmono
    calc wilsonExpectation N L β
          (fun U =>
            frobNormSq (((plaquetteHolonomy (combGaugeFix U) p).1 - 1) -
              combLinearFieldStrength (combGaugeFix U) p))
        ≤ 16 * ∑ k ∈ (Finset.univ : Finset (Fin 4)),
            wilsonExpectation N L β
              (fun U =>
                (frobNormSq ((combGaugeFix U (plaquetteBoundaryLinks p k)).1 - 1)) ^ 2) := hmono
      _ ≤ 16 * ∑ _k ∈ (Finset.univ : Finset (Fin 4)),
            ((8 * (N : ℝ) ^ 2 * Real.exp (stage1CancelRate N) * ((D_p : ℝ) ^ 4)) / β ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hlink_fourth k) (by norm_num)
      _ = (512 * (N : ℝ) ^ 2 * Real.exp (stage1CancelRate N) * ((D_p : ℝ) ^ 4)) / β ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          norm_num; ring
  refine ⟨hcurv_L2, ?_⟩
  -- Part 2: `β`-scaled Wilson-to-Maxwell action density `L¹(μ_β)` convergence
  let r : ℝ := stage1CancelRate N
  have hr_pos : 0 < r := stage1CancelRate_pos hN
  let er : ℝ := Real.exp r
  have her_pos : 0 < er := Real.exp_pos r
  let K : ℝ := Real.sqrt ((N : ℝ) * r * er)
  have hK_pos : 0 < K := Real.sqrt_pos.mpr (by positivity)
  have hK_sq : K ^ 2 = (N : ℝ) * r * er := Real.sq_sqrt (by positivity)
  let c : ℝ := (16 * ((D_p : ℝ) ^ 2) * K) / (r * Real.sqrt β)
  have hc_pos : 0 < c := by positivity
  have hc_ne : c ≠ 0 := ne_of_gt hc_pos
  have hcont_actDiff : Continuous
      (fun U : GaugeConfig N L =>
        |β * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) -
          (β / (2 * (N : ℝ))) *
            frobNormSq (combLinearFieldStrength (combGaugeFix U) p)|) := by
    refine Continuous.abs ?_
    refine (continuous_const.mul (continuous_const.sub ?_)).sub
      (continuous_const.mul (continuous_frobNormSq_comp hcont_linF))
    exact (Complex.continuous_re.comp
      (((continuous_plaquetteHolonomy p).subtype_val).matrix_trace)).div_const _
  have hpt_act : ∀ U : GaugeConfig N L,
      |β * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) -
          (β / (2 * (N : ℝ))) *
            frobNormSq (combLinearFieldStrength (combGaugeFix U) p)| ≤
        ((β * c) / (2 * (N : ℝ))) * frobNormSq ((plaquetteHolonomy U p).1 - 1) +
          ((β / (2 * (N : ℝ) * c)) + (β / (2 * (N : ℝ)))) *
            frobNormSq (((plaquetteHolonomy (combGaugeFix U) p).1 - 1) -
              combLinearFieldStrength (combGaugeFix U) p) := by
    intro U
    let A : Matrix (Fin N) (Fin N) ℂ := (plaquetteHolonomy (combGaugeFix U) p).1 - 1
    let B : Matrix (Fin N) (Fin N) ℂ := combLinearFieldStrength (combGaugeFix U) p
    let R : Matrix (Fin N) (Fin N) ℂ := A - B
    have hA_frob : frobNormSq A = frobNormSq ((plaquetteHolonomy U p).1 - 1) :=
      (combGaugeFix_properties U).2.2.1 p
    have hact_rew :
        β * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) -
            (β / (2 * (N : ℝ))) * frobNormSq B =
          (β / (2 * (N : ℝ))) * (frobNormSq A - frobNormSq B) := by
      rw [hA_frob, plaquetteDefect_eq_frobNormSq_div hN1 (plaquetteHolonomy U p)]
      ring
    let a : ℝ := Real.sqrt (frobNormSq A)
    let b : ℝ := Real.sqrt (frobNormSq B)
    let u : ℝ := Real.sqrt (frobNormSq R)
    have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
    have hb_nn : 0 ≤ b := Real.sqrt_nonneg _
    have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
    have ha_le : a ≤ b + u := by
      have hAB : A = B + R := by dsimp only [R]; abel
      dsimp only [a, b, u]
      rw [hAB]
      exact sqrt_frobNormSq_add_le B R
    have hb_le : b ≤ a + u := by
      have hBA : B = A + (-R) := by dsimp only [R]; abel
      dsimp only [a, b, u]
      have h1 := sqrt_frobNormSq_add_le A (-R)
      rw [← hBA, frobNormSq_neg] at h1
      exact h1
    have habs_ab : |a - b| ≤ u := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have hdiff_frob :
        |frobNormSq A - frobNormSq B| ≤ 2 * a * u + frobNormSq R := by
      have ha2 : a ^ 2 = frobNormSq A := Real.sq_sqrt (frobNormSq_nonneg _)
      have hb2 : b ^ 2 = frobNormSq B := Real.sq_sqrt (frobNormSq_nonneg _)
      have hu2 : u ^ 2 = frobNormSq R := Real.sq_sqrt (frobNormSq_nonneg _)
      rw [← ha2, ← hb2, show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring,
        abs_mul, abs_of_nonneg (by linarith : 0 ≤ a + b)]
      calc |a - b| * (a + b)
          ≤ u * (2 * a + u) :=
            mul_le_mul habs_ab (by linarith) (by linarith) hu_nn
        _ = 2 * a * u + u ^ 2 := by ring
        _ = 2 * a * u + frobNormSq R := by rw [hu2]
    have hamgm_c : 2 * a * u ≤ c * frobNormSq A + (1 / c) * frobNormSq R := by
      have hsq : 0 ≤ (c * a - u) ^ 2 := sq_nonneg _
      have hexp : (c * a - u) ^ 2 = c ^ 2 * a ^ 2 + u ^ 2 - 2 * c * a * u := by ring
      rw [hexp, Real.sq_sqrt (frobNormSq_nonneg A), Real.sq_sqrt (frobNormSq_nonneg R)] at hsq
      have hdiv := div_le_div_of_nonneg_right
        (show 2 * c * a * u ≤ c ^ 2 * frobNormSq A + frobNormSq R by linarith) (le_of_lt hc_pos)
      have hL : (2 * c * a * u) / c = 2 * a * u := by field_simp [hc_ne]
      have hR_eq : (c ^ 2 * frobNormSq A + frobNormSq R) / c =
          c * frobNormSq A + (1 / c) * frobNormSq R := by field_simp [hc_ne]
      linarith
    rw [hact_rew, abs_mul, abs_of_nonneg (by positivity : 0 ≤ β / (2 * (N : ℝ)))]
    calc (β / (2 * (N : ℝ))) * |frobNormSq A - frobNormSq B|
        ≤ (β / (2 * (N : ℝ))) * (2 * a * u + frobNormSq R) :=
          mul_le_mul_of_nonneg_left hdiff_frob (by positivity)
      _ ≤ (β / (2 * (N : ℝ))) * ((c * frobNormSq A + (1 / c) * frobNormSq R) + frobNormSq R) :=
          mul_le_mul_of_nonneg_left (add_le_add hamgm_c le_rfl) (by positivity)
      _ = ((β * c) / (2 * (N : ℝ))) * frobNormSq ((plaquetteHolonomy U p).1 - 1) +
            ((β / (2 * (N : ℝ) * c)) + (β / (2 * (N : ℝ)))) * frobNormSq R := by
          rw [hA_frob]; ring
  let c1 : ℝ := (β * c) / (2 * (N : ℝ))
  let c2 : ℝ := (β / (2 * (N : ℝ) * c)) + (β / (2 * (N : ℝ)))
  have hc1_nn : 0 ≤ c1 := by dsimp only [c1]; positivity
  have hc2_nn : 0 ≤ c2 := by dsimp only [c2]; positivity
  have hmono_act := wilsonExpectation_mono β hcont_actDiff
    ((continuous_const.mul (continuous_plaqFrobNormSq p)).add (continuous_const.mul hcont_R))
    hpt_act
  have hlin_add :
      wilsonExpectation N L β
          (fun U =>
            c1 * frobNormSq ((plaquetteHolonomy U p).1 - 1) +
              c2 * frobNormSq (((plaquetteHolonomy (combGaugeFix U) p).1 - 1) -
                combLinearFieldStrength (combGaugeFix U) p)) =
        c1 * wilsonExpectation N L β (fun U => frobNormSq ((plaquetteHolonomy U p).1 - 1)) +
          c2 * wilsonExpectation N L β
            (fun U =>
              frobNormSq (((plaquetteHolonomy (combGaugeFix U) p).1 - 1) -
                combLinearFieldStrength (combGaugeFix U) p)) := by
    let f : Bool → GaugeConfig N L → ℝ := fun b U =>
      if b then c1 * frobNormSq ((plaquetteHolonomy U p).1 - 1)
      else c2 * frobNormSq (((plaquetteHolonomy (combGaugeFix U) p).1 - 1) -
        combLinearFieldStrength (combGaugeFix U) p)
    have hsum := wilsonExpectation_finsetSum β (Finset.univ : Finset Bool) f (fun b _ => by
      cases b
      · exact continuous_const.mul hcont_R
      · exact continuous_const.mul (continuous_plaqFrobNormSq p))
    simp only [Fintype.sum_bool, f, ↓reduceIte, Bool.false_eq_true] at hsum
    rw [hsum, wilsonExpectation_const_mul, wilsonExpectation_const_mul]
  change wilsonExpectation N L β _ ≤
    wilsonExpectation N L β (fun U => c1 * _ + c2 * _) at hmono_act
  rw [hlin_add] at hmono_act
  have hEA := singlePlaquette_frobNormSq_expect_le hN heven hM2 hβ hlogLs p
  have hcomb_bound :
      c1 * ((2 * (N : ℝ) * r) / β) +
          c2 * ((512 * (N : ℝ) ^ 2 * er * ((D_p : ℝ) ^ 4)) / β ^ 2) =
        (32 * K * ((D_p : ℝ) ^ 2)) / Real.sqrt β +
          (256 * (N : ℝ) * er * ((D_p : ℝ) ^ 4)) / β := by
    have hsqrtβ_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ_pos
    have hsqrtβ_ne : Real.sqrt β ≠ 0 := ne_of_gt hsqrtβ_pos
    have hsqrtβ_sq : (Real.sqrt β) ^ 2 = β := Real.sq_sqrt (le_of_lt hβ_pos)
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    have hNr_ne : (N : ℝ) ≠ 0 := ne_of_gt hNr_pos
    have hβ_ne : β ≠ 0 := ne_of_gt hβ_pos
    have hK_ne : K ≠ 0 := ne_of_gt hK_pos
    have hDpr_ne : (D_p : ℝ) ≠ 0 := ne_of_gt hDpr_pos
    have hterm1 : c1 * ((2 * (N : ℝ) * r) / β) = (16 * K * ((D_p : ℝ) ^ 2)) / Real.sqrt β := by
      dsimp only [c1, c]
      field_simp [hNr_ne, hr_ne, hsqrtβ_ne, hβ_ne]
    have hterm2 :
        (β / (2 * (N : ℝ) * c)) * ((512 * (N : ℝ) ^ 2 * er * ((D_p : ℝ) ^ 4)) / β ^ 2) =
          (16 * K * ((D_p : ℝ) ^ 2)) / Real.sqrt β := by
      dsimp only [c]
      have her_eq : (N : ℝ) * er = (K ^ 2) / r := by
        rw [hK_sq]; field_simp [hr_ne]
      have hrew : 512 * (N : ℝ) ^ 2 * er * ((D_p : ℝ) ^ 4) =
          512 * (N : ℝ) * ((N : ℝ) * er) * ((D_p : ℝ) ^ 4) := by ring
      have hβ2 : β ^ 2 = β * (Real.sqrt β) ^ 2 := by rw [hsqrtβ_sq, sq]
      rw [hrew, her_eq, hβ2]
      field_simp [hNr_ne, hr_ne, hsqrtβ_ne, hβ_ne, hK_ne, hDpr_ne]
      ring
    have hterm3 :
        (β / (2 * (N : ℝ))) * ((512 * (N : ℝ) ^ 2 * er * ((D_p : ℝ) ^ 4)) / β ^ 2) =
          (256 * (N : ℝ) * er * ((D_p : ℝ) ^ 4)) / β := by
      field_simp [hNr_ne, hβ_ne]; ring
    dsimp only [c2]
    rw [add_mul, hterm1, hterm2, hterm3]
    ring
  calc wilsonExpectation N L β
        (fun U =>
          |β * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) -
            (β / (2 * (N : ℝ))) *
              frobNormSq (combLinearFieldStrength (combGaugeFix U) p)|)
      ≤ c1 * wilsonExpectation N L β (fun U => frobNormSq ((plaquetteHolonomy U p).1 - 1)) +
          c2 * wilsonExpectation N L β
            (fun U =>
              frobNormSq (((plaquetteHolonomy (combGaugeFix U) p).1 - 1) -
                combLinearFieldStrength (combGaugeFix U) p)) := hmono_act
    _ ≤ c1 * ((2 * (N : ℝ) * r) / β) +
          c2 * ((512 * (N : ℝ) ^ 2 * er * ((D_p : ℝ) ^ 4)) / β ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hEA hc1_nn)
          (mul_le_mul_of_nonneg_left hcurv_L2 hc2_nn)
    _ = (32 * K * ((D_p : ℝ) ^ 2)) / Real.sqrt β +
          (256 * (N : ℝ) * er * ((D_p : ℝ) ^ 4)) / β := hcomb_bound

end TruthMines.YangMills4DMassGap
