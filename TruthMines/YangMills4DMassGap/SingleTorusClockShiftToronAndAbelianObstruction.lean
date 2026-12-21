module

public import Mathlib.GroupTheory.Perm.Fin
public import TruthMines.YangMills4DMassGap.SingleTorusZeroFluxSemigroupAndChiSqBridge

/-!
# Exact Non-Abelian `'t Hooft` Clock-and-Shift Zero-Action Twisted Flat Torons vs Abelian / Unbroken-Cartan 2D Stokes Action Obstruction on `(2m, (4m)³)`

Unconditional machine-checked theorems establishing the exact classical and topological dichotomy
between pure non-Abelian `SU(N)` (`N ≥ 2`) and Abelian / unbroken-Cartan submodels (`4D compact U(1)`
and unitary-gauge `Georgi–Glashow` / `Maximal Abelian Gauge`) in Sector I ('t Hooft `ℤ_N³`
center-twisted partition functions `Z_N^{twist = z}`) of the single-torus partition-function ratio
route:

1. **Exact `SU(N)` Clock-and-Shift Matrices `clockSUN N, shiftSUN N ∈ SU(N)` (`det = 1`) and
   Weyl–Heisenberg Center Commutation**:
   - Constructs `clockSUN N` and `shiftSUN N` in `SUN N` for all `N ≥ 1` using the half-twist
     determinant normalizer `exp(πi(N - 1) / N)` so both parity signs `(-1)^{N - 1}` cancel
     uniformly without even/odd case splits;
   - `shiftSUN_mul_clockSUN` & `clockSUN_inv_mul_shiftSUN_pow_comm`: proves
     `(clockSUN N)⁻¹ * (shiftSUN N)^k * clockSUN N * ((shiftSUN N)^k)⁻¹ = centerPhase N k`
     for all `k : ℕ`.
2. **Exact Zero-Action Non-Abelian Twisted Flat Toron Vacuum Across All `N³` `'t Hooft` Sectors**:
   - `twistedWilsonAction_nonneg`: `0 ≤ twistedWilsonAction z a β U` for all `β ≥ 0` and all `U`;
   - `nonAbelianTwistedFlatToron`, `twistedPlaquetteHolonomy_nonAbelianTwistedFlatToron`,
     `twistedWilsonAction_nonAbelianTwistedFlatToron`, and
     `twistedBoltzmannWeight_nonAbelianTwistedFlatToron`: constructs an explicit flat twisted 4D
     `SU(N)` gauge field `U^{flat}_{z, a}` for **every** `z ∈ ℤ_N³` and **every** 4D anchor `a` on
     any periodic 4-torus `L` (`∀ μ, NeZero (L μ)`) such that **every** twisted plaquette holonomy
     is identically `1 ∈ SU(N)` and `twistedWilsonAction z a β U^{flat}_{z, a} = 0` (`exp(-S) = 1`),
     eliminating any `e^{-c β}` classical action suppression in pure `SU(N)`.
3. **Exact Abelian / Unbroken-Cartan 2D Stokes Obstruction & Scale-Invariant `4D` Action Floor
   `2 β (1 - Re(ω^{-z_i})) ≤ S^{twist}_{z, a}(β, U)` on `(2m, 4m, 4m, 4m)`**:
   - `prod_twistedPlaquetteHolonomy_diag_electricSlice`: proves that for any diagonal / Cartan
     gauge configuration `U` (`IsDiagonalConfig U`), the 2D product of `(twistedPlaquetteHolonomy).1 c c`
     over any `(0, i.succ)`-plane slice equals `centerScalar N (-z i)`;
   - `twistedWilsonAction_ge_of_isDiagonalConfig` &
     `twistedWilsonAction_halfTorusDim_ge_of_isDiagonalConfig`: via unit-circle telescoping,
     Cauchy–Schwarz, and a self-inverse 4D slice-reindexing involution, proves the `m`-uniform
     4D lower bound
     `2 * β * (1 - (centerScalar N (-z i)).re) ≤ twistedWilsonAction z a β U`
     for all `m ≥ 1`, `β ≥ 0`, `i : Fin 3`, and all `IsDiagonalConfig U` on `(2m, 4m, 4m, 4m)`
     (strictly positive whenever `β > 0` and `z i ≠ 0`, e.g. `≥ 4 β > 0` for `N = 2, z_i = 1`).
4. **Strict Exponential Boltzmann Separation (`1` vs `≤ exp(-2 β (1 - cos(2π z_i / N))) < 1`)
   Between Non-Abelian `SU(N)` and Diagonal / Cartan Submodels**:
   - `centerScalar_ne_one_of_ne_zero` & `re_centerScalar_lt_one_of_ne_zero`: proves `ω_N^k ≠ 1` and
     `Re(ω_N^k) < 1` for every nonzero `k : ZMod N`;
   - `nonAbelian_vs_diagonal_twistedBoltzmannWeight_halfTorusDim`: proves that for every `N ≥ 2`,
     `m ≥ 1`, `β > 0`, and `z i ≠ 0` on `(2m, 4m, 4m, 4m)`, pure `SU(N)` attains twisted Boltzmann
     weight `= 1` while every diagonal / Cartan configuration satisfies
     `twistedBoltzmannWeight z a β U ≤ exp(-2 β (1 - Re(ω_N^{-z_i}))) < 1` uniformly in `m`.
5. **Exact Schur Rigidity & Complete Toron Zero-Mode Elimination Around `(clockSUN N, shiftSUN N)`**:
   - `eq_smul_one_of_comm_clockSUN_shiftSUN` & `traceless_eq_zero_of_comm_clockSUN_shiftSUN`:
     proves for all `N ≥ 1` that any `N × N` complex matrix commuting with both `clockSUN N` and
     `shiftSUN N` is a scalar multiple of `1`, and hence every traceless Lie-algebra perturbation
     `X` (`X.trace = 0`) commuting with both vanishes identically (`X = 0`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Set Finset Matrix Filter Topology
open scoped BigOperators Matrix

private lemma ite_true_eq {α : Type*} {P : Prop} [Decidable P]
    (h : P) (a b : α) : (if P then a else b) = a := by
  split_ifs; rfl

private lemma ite_false_eq {α : Type*} {P : Prop} [Decidable P]
    (h : ¬ P) (a b : α) : (if P then a else b) = b := by
  split_ifs; rfl

private lemma dite_true_eq {α : Type*} {P : Prop} [Decidable P]
    (h : P) (a : P → α) (b : ¬ P → α) : (if hp : P then a hp else b hp) = a h := by
  split_ifs; rfl

private lemma dite_false_eq {α : Type*} {P : Prop} [Decidable P]
    (h : ¬ P) (a : P → α) (b : ¬ P → α) : (if hp : P then a hp else b hp) = b h := by
  split_ifs; rfl

private lemma sq_sum_le_card_mul_sum_sq_local {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
      push_cast
      have hdiff : 0 ≤ ∑ j ∈ s, (f a - f j) ^ 2 :=
        Finset.sum_nonneg fun j _ => sq_nonneg _
      have hexp : (∑ j ∈ s, (f a - f j) ^ 2) =
          (s.card : ℝ) * (f a) ^ 2 - 2 * f a * (∑ j ∈ s, f j) + ∑ j ∈ s, (f j) ^ 2 := by
        have h1 : ∀ j ∈ s, (f a - f j) ^ 2 = (f a) ^ 2 - 2 * f a * f j + (f j) ^ 2 :=
          fun _ _ => by ring
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      nlinarith


/-! ## Section 1: Exact `SU(N)` `'t Hooft` Clock-and-Shift Matrices `clockSUN N, shiftSUN N ∈ SU(N)` -/

/-- Determinant-normalizing half-twist phase `α_N = exp(πi (N - 1) / N)`. -/
noncomputable def halfTwistScalar (N : ℕ) : ℂ :=
  Complex.exp (↑Real.pi * Complex.I * ((N - 1 : ℕ) : ℂ) / (N : ℂ))

theorem norm_halfTwistScalar (N : ℕ) : ‖halfTwistScalar N‖ = 1 := by
  unfold halfTwistScalar
  have hre : (↑Real.pi * Complex.I * ((N - 1 : ℕ) : ℂ) / (N : ℂ)) =
      (((Real.pi * ((N - 1 : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hre, Complex.norm_exp_ofReal_mul_I]

theorem halfTwistScalar_conj_mul (N : ℕ) :
    star (halfTwistScalar N) * halfTwistScalar N = 1 := by
  rw [TruthMines.Core.complex_star_mul_eq_norm_sq, norm_halfTwistScalar]
  norm_num

theorem halfTwistScalar_pow_eq (N : ℕ) [NeZero N] :
    halfTwistScalar N ^ N = (-1 : ℂ) ^ (N - 1) := by
  unfold halfTwistScalar
  rw [← Complex.exp_nat_mul]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have harg : (N : ℂ) * (↑Real.pi * Complex.I * ((N - 1 : ℕ) : ℂ) / (N : ℂ)) =
      ((N - 1 : ℕ) : ℂ) * (↑Real.pi * Complex.I) := by
    field_simp [hN]
  rw [harg, Complex.exp_nat_mul, Complex.exp_pi_mul_I]

/-- `N × N` `'t Hooft` clock matrix `diag(α_N, α_N ω, ..., α_N ω^{N - 1})` of determinant `1`. -/
noncomputable def clockMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun j : Fin N => halfTwistScalar N * centerScalar N (j.val : ZMod N)

lemma prod_centerScalar_fin (N : ℕ) [NeZero N] :
    (∏ j : Fin N, centerScalar N (j.val : ZMod N)) = (-1 : ℂ) ^ (N - 1) := by
  have hval : ∀ j : Fin N, ((j.val : ZMod N).val : ℕ) = j.val := fun j =>
    ZMod.val_natCast_of_lt j.isLt
  have hexp : (∏ j : Fin N, centerScalar N (j.val : ZMod N)) =
      Complex.exp (∑ j : Fin N, (2 * ↑Real.pi * Complex.I * (j.val : ℂ) / (N : ℂ))) := by
    rw [Complex.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    unfold centerScalar
    rw [hval j]
  rw [hexp]
  have hsum_nat : 2 * (∑ j : Fin N, j.val) = N * (N - 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => k) N, Finset.sum_range_id N]
    have heven : Even (N * (N - 1)) := Nat.even_mul_pred_self N
    rcases heven with ⟨m, hm⟩
    omega
  have hsum_c : (2 : ℂ) * (∑ j : Fin N, (j.val : ℂ)) = (N : ℂ) * ((N - 1 : ℕ) : ℂ) := by
    exact_mod_cast hsum_nat
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have harg : (∑ j : Fin N, (2 * ↑Real.pi * Complex.I * (j.val : ℂ) / (N : ℂ))) =
      ((N - 1 : ℕ) : ℂ) * (↑Real.pi * Complex.I) := by
    have hpull : (∑ j : Fin N, (2 * ↑Real.pi * Complex.I * (j.val : ℂ) / (N : ℂ))) =
        (↑Real.pi * Complex.I / (N : ℂ)) * ((2 : ℂ) * ∑ j : Fin N, (j.val : ℂ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hpull, hsum_c]
    field_simp [hN]
  rw [harg, Complex.exp_nat_mul, Complex.exp_pi_mul_I]

theorem clockMatrix_mem_specialUnitaryGroup (N : ℕ) [NeZero N] :
    clockMatrix N ∈ Matrix.specialUnitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff']
  refine ⟨?_, ?_⟩
  · unfold clockMatrix
    rw [star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext j k
    by_cases hjk : j = k
    · subst hjk
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      change star (halfTwistScalar N * centerScalar N (j.val : ZMod N)) *
        (halfTwistScalar N * centerScalar N (j.val : ZMod N)) = 1
      have hnorm : ‖halfTwistScalar N * centerScalar N (j.val : ZMod N)‖ = 1 := by
        rw [norm_mul, norm_halfTwistScalar, norm_centerScalar, mul_one]
      rw [TruthMines.Core.complex_star_mul_eq_norm_sq, hnorm]
      norm_num
    · simp [Matrix.diagonal_apply_ne _ hjk, Matrix.one_apply_ne hjk]
  · unfold clockMatrix
    rw [Matrix.det_diagonal, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, halfTwistScalar_pow_eq, prod_centerScalar_fin, ← mul_pow]
    norm_num

/-- `'t Hooft` clock element `P_N ∈ SU(N)`. -/
noncomputable def clockSUN (N : ℕ) [NeZero N] : SUN N :=
  ⟨clockMatrix N, clockMatrix_mem_specialUnitaryGroup N⟩

/-- `N × N` `'t Hooft` cyclic shift matrix `α_N • (1.submatrix (finRotate N) id)` of determinant `1`. -/
noncomputable def shiftMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  halfTwistScalar N • (1 : Matrix (Fin N) (Fin N) ℂ).submatrix (finRotate N) id

theorem shiftMatrix_mem_specialUnitaryGroup (N : ℕ) [NeZero N] :
    shiftMatrix N ∈ Matrix.specialUnitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff']
  refine ⟨?_, ?_⟩
  · unfold shiftMatrix
    rw [star_eq_conjTranspose, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, halfTwistScalar_conj_mul, one_smul]
    ext i j
    rw [Matrix.mul_apply]
    have hterm : ∀ k : Fin N,
        (((1 : Matrix (Fin N) (Fin N) ℂ).submatrix (finRotate N) id)ᴴ i k) *
          (((1 : Matrix (Fin N) (Fin N) ℂ).submatrix (finRotate N) id) k j) =
        if k = (finRotate N).symm i ∧ i = j then 1 else 0 := by
      intro k
      rw [Matrix.conjTranspose_apply, Matrix.submatrix_apply, Matrix.submatrix_apply,
        id_eq, id_eq, Matrix.one_apply, Matrix.one_apply]
      by_cases hki : finRotate N k = i
      · have hk_eq : k = (finRotate N).symm i := (Equiv.eq_symm_apply (finRotate N)).mpr hki
        rw [ite_true_eq hki, star_one, one_mul]
        by_cases hij : i = j
        · subst hij
          rw [ite_true_eq hki, ite_true_eq ⟨hk_eq, rfl⟩]
        · have hkj : finRotate N k ≠ j := fun h => hij (hki.symm.trans h)
          rw [ite_false_eq hkj, ite_false_eq (fun h => hij h.2)]
      · have hk_ne : k ≠ (finRotate N).symm i :=
          fun h => hki ((Equiv.eq_symm_apply (finRotate N)).mp h)
        rw [ite_false_eq hki, star_zero, zero_mul, ite_false_eq (fun h => hk_ne h.1)]
    simp_rw [hterm]
    by_cases hij : i = j
    · subst hij; simp [Matrix.one_apply_eq]
    · simp [hij, Matrix.one_apply_ne hij]
  · unfold shiftMatrix
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_permute, Matrix.det_one, mul_one,
      halfTwistScalar_pow_eq, sign_finRotate]
    push_cast
    rw [← mul_pow]
    norm_num

/-- `'t Hooft` cyclic shift element `Q_N ∈ SU(N)`. -/
noncomputable def shiftSUN (N : ℕ) [NeZero N] : SUN N :=
  ⟨shiftMatrix N, shiftMatrix_mem_specialUnitaryGroup N⟩

lemma natCast_finRotate_zmod {N : ℕ} [NeZero N] (i : Fin N) :
    (((finRotate N i).val : ℕ) : ZMod N) = (i.val : ZMod N) + 1 := by
  rcases Nat.exists_eq_succ_of_ne_zero (NeZero.ne N) with ⟨n, rfl⟩
  rw [coe_finRotate]
  by_cases hi : i = Fin.last n
  · rw [ite_true_eq hi]
    have hival : i.val = n := by rw [hi]; rfl
    rw [hival, Nat.cast_zero]
    have hmod : ((n : ZMod (n + 1)) + 1) = (((n + 1 : ℕ) : ZMod (n + 1))) := by push_cast; ring
    rw [hmod, ZMod.natCast_self]
  · rw [ite_false_eq hi]
    push_cast; ring

theorem shiftMatrix_mul_clockMatrix (N : ℕ) [NeZero N] :
    shiftMatrix N * clockMatrix N =
      centerScalar N 1 • (clockMatrix N * shiftMatrix N) := by
  ext i j
  unfold shiftMatrix clockMatrix
  rw [Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.submatrix_apply, id_eq, Matrix.one_apply,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  by_cases hij : finRotate N i = j
  · subst hij
    rw [ite_true_eq rfl, one_mul, mul_one, natCast_finRotate_zmod i, centerScalar_add]
    ring
  · rw [ite_false_eq hij]
    ring

/-- **Fundamental `'t Hooft` Weyl–Heisenberg Relation in `SU(N)`**:
`Q_N * P_N = ω_N I_N * (P_N * Q_N)`. -/
theorem shiftSUN_mul_clockSUN (N : ℕ) [NeZero N] :
    shiftSUN N * clockSUN N = centerPhase N 1 * (clockSUN N * shiftSUN N) := by
  apply Subtype.ext
  change shiftMatrix N * clockMatrix N =
    (centerScalar N 1 • (1 : Matrix (Fin N) (Fin N) ℂ)) * (clockMatrix N * shiftMatrix N)
  rw [Matrix.smul_mul, Matrix.one_mul]
  exact shiftMatrix_mul_clockMatrix N

/-- **All-Power `'t Hooft` Clock-Shift Commutator Identity in `SU(N)`**:
`P_N⁻¹ * Q_N^k * P_N * (Q_N^k)⁻¹ = centerPhase N k` for every `k : ℕ`. -/
theorem clockSUN_inv_mul_shiftSUN_pow_comm (N : ℕ) [NeZero N] (k : ℕ) :
    (clockSUN N)⁻¹ * (shiftSUN N) ^ k * clockSUN N * ((shiftSUN N) ^ k)⁻¹ =
      centerPhase N (k : ZMod N) := by
  have hconj : ∀ m : ℕ,
      (clockSUN N)⁻¹ * (shiftSUN N) ^ m * clockSUN N =
        centerPhase N (m : ZMod N) * (shiftSUN N) ^ m := by
    intro m
    induction m with
    | zero => simp [centerPhase_zero_eq_one]
    | succ m ih =>
        have hstep1 : (clockSUN N)⁻¹ * shiftSUN N * clockSUN N =
            centerPhase N 1 * shiftSUN N := by
          calc (clockSUN N)⁻¹ * shiftSUN N * clockSUN N
              = (clockSUN N)⁻¹ * (shiftSUN N * clockSUN N) := by group
            _ = (clockSUN N)⁻¹ * (centerPhase N 1 * (clockSUN N * shiftSUN N)) := by
                  rw [shiftSUN_mul_clockSUN]
            _ = ((clockSUN N)⁻¹ * centerPhase N 1) * clockSUN N * shiftSUN N := by group
            _ = (centerPhase N 1 * (clockSUN N)⁻¹) * clockSUN N * shiftSUN N := by
                  rw [centerPhase_comm 1 (clockSUN N)⁻¹]
            _ = centerPhase N 1 * shiftSUN N := by group
        calc (clockSUN N)⁻¹ * (shiftSUN N) ^ (m + 1) * clockSUN N
            = ((clockSUN N)⁻¹ * (shiftSUN N) ^ m * clockSUN N) *
                ((clockSUN N)⁻¹ * shiftSUN N * clockSUN N) := by
                rw [pow_succ]; group
          _ = (centerPhase N (m : ZMod N) * (shiftSUN N) ^ m) *
                (centerPhase N 1 * shiftSUN N) := by rw [ih, hstep1]
          _ = centerPhase N (m : ZMod N) * ((shiftSUN N) ^ m * centerPhase N 1) *
                shiftSUN N := by group
          _ = centerPhase N (m : ZMod N) * (centerPhase N 1 * (shiftSUN N) ^ m) *
                shiftSUN N := by rw [centerPhase_comm 1 ((shiftSUN N) ^ m)]
          _ = (centerPhase N (m : ZMod N) * centerPhase N 1) * (shiftSUN N) ^ (m + 1) := by
                rw [pow_succ]; group
          _ = centerPhase N ((m + 1 : ℕ) : ZMod N) * (shiftSUN N) ^ (m + 1) := by
                rw [← centerPhase_mul]; push_cast; rfl
  rw [hconj k]
  simp [mul_assoc]


/-! ## Section 2: Exact Zero-Action Non-Abelian Twisted Flat Toron Vacuum Across All `ℤ_N³` Sectors -/

/-- For `β ≥ 0`, `twistedWilsonAction z a β U ≥ 0` on every 4D gauge configuration `U`. -/
theorem twistedWilsonAction_nonneg
    {N : ℕ} [NeZero N] {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (z : Fin 3 → ZMod N) (a : Site4D L) {β : ℝ} (hβ : 0 ≤ β) (U : GaugeConfig N L) :
    0 ≤ twistedWilsonAction z a β U := by
  unfold twistedWilsonAction
  refine mul_nonneg hβ (Finset.sum_nonneg fun p _ => ?_)
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hle : ((twistedPlaquetteHolonomy z a U p).1.trace.re) ≤ (N : ℝ) :=
    re_trace_le_dim_of_mem_unitaryGroup
      ((Matrix.mem_specialUnitaryGroup_iff.mp (twistedPlaquetteHolonomy z a U p).2).1)
  have hdiv : ((twistedPlaquetteHolonomy z a U p).1.trace.re) / (N : ℝ) ≤ 1 :=
    (div_le_one hNr).mpr hle
  linarith

/-- **Explicit Zero-Action Non-Abelian `'t Hooft` Twisted Flat Toron Configuration `U^{flat}_{z, a}`**:
Places `P_N⁻¹` on the temporal hyperplane `x 0 = a 0` and `Q_N^{z_i}` on each spatial hyperplane
`x (i + 1) = a (i + 1)` (`i ∈ {0, 1, 2}`), with `1 ∈ SU(N)` on all remaining links. -/
noncomputable def nonAbelianTwistedFlatToron
    {N : ℕ} [NeZero N] {L : Fin 4 → ℕ}
    (z : Fin 3 → ZMod N) (a : Site4D L) : GaugeConfig N L :=
  fun l =>
    if h0 : l.2 = 0 then
      if l.1 0 = a 0 then (clockSUN N)⁻¹ else 1
    else
      if l.1 l.2 = a l.2 then (shiftSUN N) ^ (z (l.2.pred h0)).val else 1

private lemma pow_comm_cancel_group {G : Type*} [Group G] (g : G) (m n : ℕ) :
    g ^ m * g ^ n * (g ^ m)⁻¹ * (g ^ n)⁻¹ = 1 := by
  rw [← pow_add, Nat.add_comm m n, pow_add]
  group

/-- **Every Twisted Plaquette Holonomy of `nonAbelianTwistedFlatToron z a` Equals `1 ∈ SU(N)`**. -/
theorem twistedPlaquetteHolonomy_nonAbelianTwistedFlatToron
    {N : ℕ} [NeZero N] {L : Fin 4 → ℕ}
    (z : Fin 3 → ZMod N) (a : Site4D L) (p : Plaquette4D L) :
    twistedPlaquetteHolonomy z a (nonAbelianTwistedFlatToron z a) p = 1 := by
  rcases p with ⟨⟨x, ⟨μ, ν⟩⟩, hlt⟩
  have hne : μ ≠ ν := ne_of_lt hlt
  have hν0 : ν ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le μ) hlt)
  have hshift_μ : nonAbelianTwistedFlatToron z a (shiftSite x μ, ν) =
      nonAbelianTwistedFlatToron z a (x, ν) := by
    unfold nonAbelianTwistedFlatToron
    dsimp only
    rw [dite_false_eq hν0, dite_false_eq hν0]
    have hxν : shiftSite x μ ν = x ν := by
      unfold shiftSite; exact Function.update_of_ne hne.symm _ _
    simp only [hxν]
  have hshift_ν : nonAbelianTwistedFlatToron z a (shiftSite x ν, μ) =
      nonAbelianTwistedFlatToron z a (x, μ) := by
    unfold nonAbelianTwistedFlatToron
    dsimp only
    have hxμ : shiftSite x ν μ = x μ := by
      unfold shiftSite; exact Function.update_of_ne hne _ _
    by_cases hμ0 : μ = 0
    · rw [dite_true_eq hμ0, dite_true_eq hμ0]
      subst hμ0; simp only [hxμ]
    · rw [dite_false_eq hμ0, dite_false_eq hμ0]; simp only [hxμ]
  unfold twistedPlaquetteHolonomy plaquetteHolonomy
  dsimp only
  rw [hshift_μ, hshift_ν]
  by_cases hμ0 : μ = 0
  · have hUμ : nonAbelianTwistedFlatToron z a (x, μ) =
        if x 0 = a 0 then (clockSUN N)⁻¹ else 1 := by
      unfold nonAbelianTwistedFlatToron; dsimp only; rw [dite_true_eq hμ0]
    have hUν : nonAbelianTwistedFlatToron z a (x, ν) =
        if x ν = a ν then (shiftSUN N) ^ (z (ν.pred hν0)).val else 1 := by
      unfold nonAbelianTwistedFlatToron; dsimp only; rw [dite_false_eq hν0]
    rw [hUμ, hUν]
    by_cases hx0 : x 0 = a 0
    · by_cases hxν : x ν = a ν
      · rw [ite_true_eq ⟨hμ0, hx0, hxν⟩, ite_true_eq hx0, ite_true_eq hxν,
          inv_inv (clockSUN N),
          clockSUN_inv_mul_shiftSUN_pow_comm N (z (ν.pred hν0)).val,
          ZMod.natCast_zmod_val, ← centerPhase_mul, neg_add_cancel, centerPhase_zero_eq_one]
      · rw [ite_false_eq (fun h => hxν h.2.2), ite_true_eq hx0, ite_false_eq hxν]
        group
    · rw [ite_false_eq (fun h => hx0 h.2.1), ite_false_eq hx0]
      group
  · rw [ite_false_eq (fun h => hμ0 h.1)]
    have hUμ : nonAbelianTwistedFlatToron z a (x, μ) =
        (shiftSUN N) ^ (if x μ = a μ then (z (μ.pred hμ0)).val else 0) := by
      unfold nonAbelianTwistedFlatToron; dsimp only; rw [dite_false_eq hμ0]
      by_cases hxμ : x μ = a μ <;> simp [hxμ]
    have hUν : nonAbelianTwistedFlatToron z a (x, ν) =
        (shiftSUN N) ^ (if x ν = a ν then (z (ν.pred hν0)).val else 0) := by
      unfold nonAbelianTwistedFlatToron; dsimp only; rw [dite_false_eq hν0]
      by_cases hxν : x ν = a ν <;> simp [hxν]
    rw [hUμ, hUν]
    exact pow_comm_cancel_group (shiftSUN N) _ _

/-- **Exact Zero Classical Twisted Action in Pure `SU(N)` Across All `N³` `'t Hooft` Sectors**:
`twistedWilsonAction z a β (nonAbelianTwistedFlatToron z a) = 0` for all `N ≥ 1`, `L`, `z ∈ ℤ_N³`,
`a ∈ Site4D L`, and `β ∈ ℝ`. -/
theorem twistedWilsonAction_nonAbelianTwistedFlatToron
    {N : ℕ} [NeZero N] {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (z : Fin 3 → ZMod N) (a : Site4D L) (β : ℝ) :
    twistedWilsonAction z a β (nonAbelianTwistedFlatToron z a) = 0 := by
  unfold twistedWilsonAction
  simp_rw [twistedPlaquetteHolonomy_nonAbelianTwistedFlatToron]
  have htr : ((1 : SUN N).1.trace.re) = (N : ℝ) := by
    change ((1 : Matrix (Fin N) (Fin N) ℂ).trace.re) = (N : ℝ)
    simp [Matrix.trace_one]
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [htr, div_self hNr]
  simp

theorem twistedBoltzmannWeight_nonAbelianTwistedFlatToron
    {N : ℕ} [NeZero N] {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (z : Fin 3 → ZMod N) (a : Site4D L) (β : ℝ) :
    twistedBoltzmannWeight z a β (nonAbelianTwistedFlatToron z a) = 1 := by
  unfold twistedBoltzmannWeight
  rw [twistedWilsonAction_nonAbelianTwistedFlatToron, neg_zero, Real.exp_zero]


/-! ## Section 3: Exact Abelian / Unbroken-Cartan 2D Stokes Obstruction & Scale-Invariant `4D` Positive Action Floor on `(2m, 4m, 4m, 4m)` -/

/-- Predicate for diagonal / Cartan-torus gauge configurations `U : Link4D L → T^{N - 1} ⊂ SU(N)`
(modeling Abelian `U(1)` embeddings and unitary-gauge `Georgi–Glashow` / `Maximal Abelian Gauge`
configurations where off-diagonal charged gluons are frozen out). -/
def IsDiagonalConfig {N : ℕ} {L : Fin 4 → ℕ} (U : GaugeConfig N L) : Prop :=
  ∀ (l : Link4D L) (j k : Fin N), j ≠ k → (U l).1 j k = 0

private def IsDiagMatrix {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∀ j k : Fin N, j ≠ k → M j k = 0

private lemma isDiagMatrix_mul {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : IsDiagMatrix A) (hB : IsDiagMatrix B) :
    IsDiagMatrix (A * B) ∧ ∀ c : Fin N, (A * B) c c = A c c * B c c := by
  refine ⟨fun j k hjk => ?_, fun c => ?_⟩
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases hjm : j = m
    · subst hjm; rw [hB j k hjk, mul_zero]
    · rw [hA j m hjm, zero_mul]
  · rw [Matrix.mul_apply, Finset.sum_eq_single c]
    · intro m _ hmc; rw [hA c m hmc.symm, zero_mul]
    · intro hc; exact absurd (Finset.mem_univ c) hc

private lemma isDiagMatrix_inv_sun {N : ℕ} {g : SUN N} (hg : IsDiagMatrix g.1) :
    IsDiagMatrix (g⁻¹).1 ∧ ∀ c : Fin N, ‖g.1 c c‖ = 1 ∧ (g⁻¹).1 c c = (g.1 c c)⁻¹ := by
  have hinv_eq : (g⁻¹).1 = (g.1)ᴴ := by
    change (star g).1 = (g.1)ᴴ
    simp [Matrix.star_eq_conjTranspose]
  have hdiag_inv : IsDiagMatrix (g⁻¹).1 := by
    intro j k hjk
    rw [hinv_eq, Matrix.conjTranspose_apply, hg k j hjk.symm, star_zero]
  refine ⟨hdiag_inv, fun c => ?_⟩
  have hunit : g.1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1
  have hrow := TruthMines.Core.unitary_row_normSq_sum hunit c
  have hsingle : (∑ k : Fin N, ‖g.1 c k‖ ^ 2) = ‖g.1 c c‖ ^ 2 := by
    refine Finset.sum_eq_single c (fun k _ hkc => ?_) (fun hc => absurd (Finset.mem_univ c) hc)
    rw [hg c k hkc.symm, norm_zero, sq, mul_zero]
  rw [hsingle] at hrow
  have hnorm : ‖g.1 c c‖ = 1 := by nlinarith [norm_nonneg (g.1 c c)]
  have hmul : (g⁻¹).1 c c * g.1 c c = 1 := by
    rw [hinv_eq, Matrix.conjTranspose_apply, TruthMines.Core.complex_star_mul_eq_norm_sq, hnorm]
    norm_num
  have hne : g.1 c c ≠ 0 := fun h0 => by rw [h0, norm_zero] at hnorm; norm_num at hnorm
  exact ⟨hnorm, mul_right_cancel₀ hne (hmul.trans (inv_mul_cancel₀ hne).symm)⟩

private lemma plaquetteHolonomy_diag_apply
    {N : ℕ} {L : Fin 4 → ℕ} {U : GaugeConfig N L} (hU : IsDiagonalConfig U)
    (p : Plaquette4D L) :
    IsDiagMatrix (plaquetteHolonomy U p).1 ∧
      ∀ c : Fin N,
        (plaquetteHolonomy U p).1 c c =
          (U (p.1.1, p.1.2.1)).1 c c *
            (U (shiftSite p.1.1 p.1.2.1, p.1.2.2)).1 c c *
            ((U (shiftSite p.1.1 p.1.2.2, p.1.2.1)).1 c c)⁻¹ *
            ((U (p.1.1, p.1.2.2)).1 c c)⁻¹ := by
  have hd1 : IsDiagMatrix (U (p.1.1, p.1.2.1)).1 := hU _
  have hd2 : IsDiagMatrix (U (shiftSite p.1.1 p.1.2.1, p.1.2.2)).1 := hU _
  have ⟨hd3, hinv3⟩ := isDiagMatrix_inv_sun (g := U (shiftSite p.1.1 p.1.2.2, p.1.2.1)) (hU _)
  have ⟨hd4, hinv4⟩ := isDiagMatrix_inv_sun (g := U (p.1.1, p.1.2.2)) (hU _)
  have ⟨hd12, hm12⟩ := isDiagMatrix_mul hd1 hd2
  have ⟨hd123, hm123⟩ := isDiagMatrix_mul hd12 hd3
  have ⟨hd1234, hm1234⟩ := isDiagMatrix_mul hd123 hd4
  have hval : (plaquetteHolonomy U p).1 =
      (U (p.1.1, p.1.2.1)).1 * (U (shiftSite p.1.1 p.1.2.1, p.1.2.2)).1 *
        ((U (shiftSite p.1.1 p.1.2.2, p.1.2.1))⁻¹).1 * ((U (p.1.1, p.1.2.2))⁻¹).1 := rfl
  rw [hval]
  refine ⟨hd1234, fun c => ?_⟩
  rw [hm1234 c, hm123 c, hm12 c, (hinv3 c).2, (hinv4 c).2]

/-- 2D `(0, i.succ)` electric-plane site at coordinates `(t, s)` with perpendicular coordinates `y`. -/
def electricSliceSite {L : Fin 4 → ℕ} (i : Fin 3) (y : Site4D L)
    (t : ZMod (L 0)) (s : ZMod (L i.succ)) : Site4D L :=
  Function.update (Function.update y 0 t) i.succ s

/-- 2D `(0, i.succ)` electric-plane plaquette at `(t, s)` with perpendicular coordinates `y`. -/
def electricSlicePlaq {L : Fin 4 → ℕ} (i : Fin 3) (y : Site4D L)
    (t : ZMod (L 0)) (s : ZMod (L i.succ)) : Plaquette4D L :=
  ⟨(electricSliceSite i y t s, (0, i.succ)), Fin.succ_pos i⟩

private lemma electricSliceSite_apply_zero {L : Fin 4 → ℕ} (i : Fin 3) (y : Site4D L)
    (t : ZMod (L 0)) (s : ZMod (L i.succ)) :
    electricSliceSite i y t s 0 = t := by
  unfold electricSliceSite
  rw [Function.update_of_ne (Fin.succ_ne_zero i).symm, Function.update_self]

private lemma electricSliceSite_apply_succ {L : Fin 4 → ℕ} (i : Fin 3) (y : Site4D L)
    (t : ZMod (L 0)) (s : ZMod (L i.succ)) :
    electricSliceSite i y t s i.succ = s := by
  unfold electricSliceSite
  simp

private lemma shiftSite_electricSliceSite_zero {L : Fin 4 → ℕ} (i : Fin 3) (y : Site4D L)
    (t : ZMod (L 0)) (s : ZMod (L i.succ)) :
    shiftSite (electricSliceSite i y t s) 0 = electricSliceSite i y (t + 1) s := by
  ext ρ
  unfold shiftSite
  by_cases hρ0 : ρ = 0
  · subst hρ0
    rw [Function.update_self, electricSliceSite_apply_zero, electricSliceSite_apply_zero]
  · rw [Function.update_of_ne hρ0]
    unfold electricSliceSite
    by_cases hρi : ρ = i.succ
    · subst hρi; simp
    · simp [Function.update_of_ne hρi, Function.update_of_ne hρ0]

private lemma shiftSite_electricSliceSite_succ {L : Fin 4 → ℕ} (i : Fin 3) (y : Site4D L)
    (t : ZMod (L 0)) (s : ZMod (L i.succ)) :
    shiftSite (electricSliceSite i y t s) i.succ = electricSliceSite i y t (s + 1) := by
  ext ρ
  unfold shiftSite
  by_cases hρi : ρ = i.succ
  · subst hρi
    rw [Function.update_self, electricSliceSite_apply_succ, electricSliceSite_apply_succ]
  · rw [Function.update_of_ne hρi]
    unfold electricSliceSite
    simp [Function.update_of_ne hρi]

/-- **Exact 2D Lattice Stokes Obstruction for Diagonal / Cartan Configurations**:
For any `IsDiagonalConfig U`, any spatial axis `i : Fin 3`, any perpendicular site `y`, and any
diagonal color index `c : Fin N`, the 2D product of `(twistedPlaquetteHolonomy z a U p).1 c c`
over `(t, s) ∈ ZMod (L 0) × ZMod (L i.succ)` equals `centerScalar N (-z i)` independently of `U`. -/
theorem prod_twistedPlaquetteHolonomy_diag_electricSlice
    {N : ℕ} [NeZero N] {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (z : Fin 3 → ZMod N) (a y : Site4D L) (i : Fin 3)
    {U : GaugeConfig N L} (hU : IsDiagonalConfig U) (c : Fin N) :
    (∏ q : ZMod (L 0) × ZMod (L i.succ),
      (twistedPlaquetteHolonomy z a U (electricSlicePlaq i y q.1 q.2)).1 c c) =
      centerScalar N (-z i) := by
  let u₀ : ZMod (L 0) → ZMod (L i.succ) → ℂ :=
    fun t s => (U (electricSliceSite i y t s, 0)).1 c c
  let u₁ : ZMod (L 0) → ZMod (L i.succ) → ℂ :=
    fun t s => (U (electricSliceSite i y t s, i.succ)).1 c c
  have hu₀_ne : ∀ t s, u₀ t s ≠ 0 := fun t s => by
    have hn := ((isDiagMatrix_inv_sun (g := U (electricSliceSite i y t s, 0)) (hU _)).2 c).1
    intro h0; dsimp only [u₀] at h0; rw [h0, norm_zero] at hn; norm_num at hn
  have hu₁_ne : ∀ t s, u₁ t s ≠ 0 := fun t s => by
    have hn := ((isDiagMatrix_inv_sun (g := U (electricSliceSite i y t s, i.succ)) (hU _)).2 c).1
    intro h0; dsimp only [u₁] at h0; rw [h0, norm_zero] at hn; norm_num at hn
  let tw : ZMod (L 0) × ZMod (L i.succ) → ℂ :=
    fun q => if q = (a 0, a i.succ) then centerScalar N (-z i) else 1
  have hterm : ∀ q : ZMod (L 0) × ZMod (L i.succ),
      (twistedPlaquetteHolonomy z a U (electricSlicePlaq i y q.1 q.2)).1 c c =
        tw q * ((u₀ q.1 q.2 * (u₀ q.1 (q.2 + 1))⁻¹) * (u₁ (q.1 + 1) q.2 * (u₁ q.1 q.2)⁻¹)) := by
    rintro ⟨t, s⟩
    have hp_diag := (plaquetteHolonomy_diag_apply hU (electricSlicePlaq i y t s)).2 c
    dsimp only [electricSlicePlaq] at hp_diag
    rw [shiftSite_electricSliceSite_zero, shiftSite_electricSliceSite_succ] at hp_diag
    have hcond : ((electricSlicePlaq i y t s).1.2.1 = 0 ∧
        (electricSlicePlaq i y t s).1.1 0 = a 0 ∧
        (electricSlicePlaq i y t s).1.1 (electricSlicePlaq i y t s).1.2.2 =
          a (electricSlicePlaq i y t s).1.2.2) ↔ (t, s) = (a 0, a i.succ) := by
      dsimp only [electricSlicePlaq]
      rw [electricSliceSite_apply_zero, electricSliceSite_apply_succ]
      simp [Prod.mk.injEq]
    unfold twistedPlaquetteHolonomy
    dsimp only [tw, u₀, u₁]
    by_cases hc : (t, s) = (a 0, a i.succ)
    · rw [ite_true_eq (hcond.mpr hc), ite_true_eq hc]
      have hpred : ((electricSlicePlaq i y t s).1.2.2).pred (Fin.succ_ne_zero i) = i :=
        Fin.pred_succ i
      have hmul_c : (centerPhase N (-z (((electricSlicePlaq i y t s).1.2.2).pred
            (Fin.succ_ne_zero i))) *
          plaquetteHolonomy U (electricSlicePlaq i y t s)).1 c c =
          centerScalar N (-z i) *
            (plaquetteHolonomy U (electricSlicePlaq i y t s)).1 c c := by
        rw [hpred]
        change ((centerScalar N (-z i) • (1 : Matrix (Fin N) (Fin N) ℂ)) *
          (plaquetteHolonomy U (electricSlicePlaq i y t s)).1) c c = _
        rw [Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]
      dsimp only [electricSlicePlaq] at hmul_c ⊢
      rw [hmul_c, hp_diag]
      ring
    · rw [ite_false_eq (fun h => hc (hcond.mp h)), ite_false_eq hc, one_mul]
      dsimp only [electricSlicePlaq]
      rw [hp_diag]
      ring
  rw [Finset.prod_congr rfl fun q _ => hterm q, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib]
  have htw_prod : (∏ q : ZMod (L 0) × ZMod (L i.succ), tw q) = centerScalar N (-z i) := by
    rw [Finset.prod_eq_single (a 0, a i.succ)]
    · simp [tw]
    · intro q _ hq; simp [tw, hq]
    · intro ha; exact absurd (Finset.mem_univ _) ha
  have hu₀_prod : (∏ q : ZMod (L 0) × ZMod (L i.succ), u₀ q.1 q.2 * (u₀ q.1 (q.2 + 1))⁻¹) = 1 := by
    rw [Fintype.prod_prod_type]
    refine Finset.prod_eq_one fun t _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib]
    have hshift : (∏ s : ZMod (L i.succ), u₀ t (s + 1)) = ∏ s : ZMod (L i.succ), u₀ t s :=
      Fintype.prod_equiv (Equiv.addRight (1 : ZMod (L i.succ))) _ _ (fun _ => rfl)
    have hne : (∏ s : ZMod (L i.succ), u₀ t s) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun s _ => hu₀_ne t s
    rw [hshift, mul_inv_cancel₀ hne]
  have hu₁_prod : (∏ q : ZMod (L 0) × ZMod (L i.succ), u₁ (q.1 + 1) q.2 * (u₁ q.1 q.2)⁻¹) = 1 := by
    rw [Fintype.prod_prod_type, Finset.prod_comm]
    refine Finset.prod_eq_one fun s _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib]
    have hshift : (∏ t : ZMod (L 0), u₁ (t + 1) s) = ∏ t : ZMod (L 0), u₁ t s :=
      Fintype.prod_equiv (Equiv.addRight (1 : ZMod (L 0))) _ _ (fun _ => rfl)
    have hne : (∏ t : ZMod (L 0), u₁ t s) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun t _ => hu₁_ne t s
    rw [hshift, mul_inv_cancel₀ hne]
  rw [htw_prod, hu₀_prod, hu₁_prod, mul_one, mul_one]

private lemma norm_one_sub_sq_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) :
    ‖1 - w‖ ^ 2 = 2 * (1 - w.re) := by
  have h1 : ‖1 - w‖ ^ 2 = Complex.normSq (1 - w) := Complex.sq_norm (1 - w)
  have h2 : (1 : ℝ) = Complex.normSq w := by
    rw [← Complex.sq_norm, hw]; norm_num
  rw [h1]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im] at h2 ⊢
  linarith

private lemma norm_one_sub_prod_le_sum {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (w : ι → ℂ) (hw : ∀ x ∈ S, ‖w x‖ = 1) :
    ‖1 - ∏ x ∈ S, w x‖ ≤ ∑ x ∈ S, ‖1 - w x‖ := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x₀ S hx₀ ih =>
      rw [Finset.prod_insert hx₀, Finset.sum_insert hx₀]
      have hid : (1 : ℂ) - w x₀ * (∏ x ∈ S, w x) =
          (1 - w x₀) + w x₀ * (1 - ∏ x ∈ S, w x) := by ring
      have hw0 : ‖w x₀‖ = 1 := hw x₀ (Finset.mem_insert_self x₀ S)
      have hsub := ih (fun x hx => hw x (Finset.mem_insert_of_mem hx))
      calc ‖1 - w x₀ * ∏ x ∈ S, w x‖
          = ‖(1 - w x₀) + w x₀ * (1 - ∏ x ∈ S, w x)‖ := by rw [hid]
        _ ≤ ‖1 - w x₀‖ + ‖w x₀ * (1 - ∏ x ∈ S, w x)‖ := norm_add_le _ _
        _ = ‖1 - w x₀‖ + ‖1 - ∏ x ∈ S, w x‖ := by rw [norm_mul, hw0, one_mul]
        _ ≤ ‖1 - w x₀‖ + ∑ x ∈ S, ‖1 - w x‖ := add_le_add le_rfl hsub

private lemma one_sub_re_prod_le_card_mul_sum_one_sub_re
    {ι : Type*} [DecidableEq ι] (S : Finset ι) (w : ι → ℂ) (hw : ∀ x ∈ S, ‖w x‖ = 1) :
    1 - (∏ x ∈ S, w x).re ≤ (S.card : ℝ) * ∑ x ∈ S, (1 - (w x).re) := by
  have htri := norm_one_sub_prod_le_sum S w hw
  have hsq : ‖1 - ∏ x ∈ S, w x‖ ^ 2 ≤ (∑ x ∈ S, ‖1 - w x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcs := sq_sum_le_card_mul_sum_sq_local S (fun x => ‖1 - w x‖)
  have hprod_norm : ‖∏ x ∈ S, w x‖ = 1 := by
    rw [norm_prod]
    exact Finset.prod_eq_one fun x hx => hw x hx
  have hlhs := norm_one_sub_sq_of_norm_eq_one hprod_norm
  have hrhs : (∑ x ∈ S, ‖1 - w x‖ ^ 2) = 2 * ∑ x ∈ S, (1 - (w x).re) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => norm_one_sub_sq_of_norm_eq_one (hw x hx)
  have hcomb := le_trans hsq hcs
  rw [hlhs, hrhs] at hcomb
  linarith

private def electricSliceReindexEquiv {L : Fin 4 → ℕ} (i : Fin 3) :
    (Site4D L × (ZMod (L 0) × ZMod (L i.succ))) ≃
      (Site4D L × (ZMod (L 0) × ZMod (L i.succ))) where
  toFun r := (electricSliceSite i r.1 r.2.1 r.2.2, (r.1 0, r.1 i.succ))
  invFun r := (electricSliceSite i r.1 r.2.1 r.2.2, (r.1 0, r.1 i.succ))
  left_inv := by
    rintro ⟨y, ⟨t, s⟩⟩
    ext ρ
    · unfold electricSliceSite
      by_cases hρi : ρ = i.succ
      · subst hρi; simp
      · by_cases hρ0 : ρ = 0
        · subst hρ0; simp [Function.update_of_ne (Fin.succ_ne_zero i).symm]
        · simp [Function.update_of_ne hρi, Function.update_of_ne hρ0]
    · exact electricSliceSite_apply_zero i y t s
    · exact electricSliceSite_apply_succ i y t s
  right_inv := by
    rintro ⟨y, ⟨t, s⟩⟩
    ext ρ
    · unfold electricSliceSite
      by_cases hρi : ρ = i.succ
      · subst hρi; simp
      · by_cases hρ0 : ρ = 0
        · subst hρ0; simp [Function.update_of_ne (Fin.succ_ne_zero i).symm]
        · simp [Function.update_of_ne hρi, Function.update_of_ne hρ0]
    · exact electricSliceSite_apply_zero i y t s
    · exact electricSliceSite_apply_succ i y t s

/-- **Quantitative 4D Aspect-Ratio Lower Bound on `twistedWilsonAction` for Diagonal / Cartan Fields**:
For any `IsDiagonalConfig U`, any `β ≥ 0`, and any spatial axis `i : Fin 3`,
`β * ((L 0 * L 1 * L 2 * L 3) / (L 0 * L i.succ)²) * (1 - Re(ω^{-z_i})) ≤ twistedWilsonAction z a β U`. -/
theorem twistedWilsonAction_ge_of_isDiagonalConfig
    {N : ℕ} [NeZero N] {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (z : Fin 3 → ZMod N) (a : Site4D L) {β : ℝ} (hβ : 0 ≤ β) (i : Fin 3)
    {U : GaugeConfig N L} (hU : IsDiagonalConfig U) :
    β * (((L 0 * L 1 * L 2 * L 3 : ℕ) : ℝ) / ((L 0 * L i.succ : ℕ) : ℝ) ^ 2) *
        (1 - (centerScalar N (-z i)).re) ≤
      twistedWilsonAction z a β U := by
  let δ : Plaquette4D L → ℝ :=
    fun p => 1 - ((twistedPlaquetteHolonomy z a U p).1.trace.re) / (N : ℝ)
  have hδ_nn : ∀ p : Plaquette4D L, 0 ≤ δ p := fun p => by
    dsimp only [δ]
    have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
    have hle : ((twistedPlaquetteHolonomy z a U p).1.trace.re) ≤ (N : ℝ) :=
      re_trace_le_dim_of_mem_unitaryGroup
        ((Matrix.mem_specialUnitaryGroup_iff.mp (twistedPlaquetteHolonomy z a U p).2).1)
    have hdiv : ((twistedPlaquetteHolonomy z a U p).1.trace.re) / (N : ℝ) ≤ 1 :=
      (div_le_one hNr).mpr hle
    linarith
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hNr_ne : (N : ℝ) ≠ 0 := ne_of_gt hNr_pos
  have hM_card : (Fintype.card (ZMod (L 0) × ZMod (L i.succ)) : ℝ) =
      ((L 0 * L i.succ : ℕ) : ℝ) := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card]
  have hM_pos : (0 : ℝ) < ((L 0 * L i.succ : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (NeZero.pos (L 0)) (NeZero.pos (L i.succ)))
  have hslice : ∀ y : Site4D L,
      1 - (centerScalar N (-z i)).re ≤
        ((L 0 * L i.succ : ℕ) : ℝ) *
          ∑ q : ZMod (L 0) × ZMod (L i.succ), δ (electricSlicePlaq i y q.1 q.2) := by
    intro y
    have hper_c : ∀ c : Fin N,
        1 - (centerScalar N (-z i)).re ≤
          ((L 0 * L i.succ : ℕ) : ℝ) *
            ∑ q : ZMod (L 0) × ZMod (L i.succ),
              (1 - ((twistedPlaquetteHolonomy z a U (electricSlicePlaq i y q.1 q.2)).1 c c).re) := by
      intro c
      have hw_norm : ∀ q ∈ (Finset.univ : Finset (ZMod (L 0) × ZMod (L i.succ))),
          ‖(twistedPlaquetteHolonomy z a U (electricSlicePlaq i y q.1 q.2)).1 c c‖ = 1 := by
        intro q _
        have hdiag_tw : IsDiagMatrix
            (twistedPlaquetteHolonomy z a U (electricSlicePlaq i y q.1 q.2)).1 := by
          unfold twistedPlaquetteHolonomy
          dsimp only
          split_ifs
          · refine (isDiagMatrix_mul ?_ (plaquetteHolonomy_diag_apply hU _).1).1
            intro j k hjk
            change (centerScalar N _ • (1 : Matrix (Fin N) (Fin N) ℂ)) j k = 0
            simp [Matrix.one_apply_ne hjk]
          · exact (plaquetteHolonomy_diag_apply hU _).1
        exact ((isDiagMatrix_inv_sun hdiag_tw).2 c).1
      have h1 := one_sub_re_prod_le_card_mul_sum_one_sub_re Finset.univ
        (fun q : ZMod (L 0) × ZMod (L i.succ) =>
          (twistedPlaquetteHolonomy z a U (electricSlicePlaq i y q.1 q.2)).1 c c) hw_norm
      rw [Finset.card_univ, hM_card,
        prod_twistedPlaquetteHolonomy_diag_electricSlice z a y i hU c] at h1
      exact h1
    have hsum_c := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun c _ => hper_c c
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, Finset.sum_comm] at hsum_c
    have htr_eq : ∀ q : ZMod (L 0) × ZMod (L i.succ),
        (∑ c : Fin N,
          (1 - ((twistedPlaquetteHolonomy z a U (electricSlicePlaq i y q.1 q.2)).1 c c).re)) =
        (N : ℝ) * δ (electricSlicePlaq i y q.1 q.2) := by
      intro q
      dsimp only [δ]
      have hre_tr : ((twistedPlaquetteHolonomy z a U (electricSlicePlaq i y q.1 q.2)).1.trace.re) =
          ∑ c : Fin N, ((twistedPlaquetteHolonomy z a U (electricSlicePlaq i y q.1 q.2)).1 c c).re := by
        change Complex.reCLM (∑ c : Fin N,
          (twistedPlaquetteHolonomy z a U (electricSlicePlaq i y q.1 q.2)).1 c c) = _
        exact map_sum Complex.reCLM _ _
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, ← hre_tr]
      field_simp [hNr_ne]
    simp_rw [htr_eq, ← Finset.mul_sum] at hsum_c
    have hrew : ((L 0 * L i.succ : ℕ) : ℝ) *
        ((N : ℝ) * ∑ q : ZMod (L 0) × ZMod (L i.succ), δ (electricSlicePlaq i y q.1 q.2)) =
        (N : ℝ) * (((L 0 * L i.succ : ℕ) : ℝ) *
          ∑ q : ZMod (L 0) × ZMod (L i.succ), δ (electricSlicePlaq i y q.1 q.2)) := by
      ring
    rw [hrew] at hsum_c
    exact le_of_mul_le_mul_left hsum_c hNr_pos
  have hsum_y := Finset.sum_le_sum (s := (Finset.univ : Finset (Site4D L))) fun y _ => hslice y
  have hV_card : (Fintype.card (Site4D L) : ℝ) = ((L 0 * L 1 * L 2 * L 3 : ℕ) : ℝ) := by
    rw [card_site4D]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hV_card, ← Finset.mul_sum] at hsum_y
  have hreindex : (∑ y : Site4D L, ∑ q : ZMod (L 0) × ZMod (L i.succ),
      δ (electricSlicePlaq i y q.1 q.2)) =
      ((L 0 * L i.succ : ℕ) : ℝ) *
        ∑ x : Site4D L, δ ⟨(x, (0, i.succ)), Fin.succ_pos i⟩ := by
    have hprod_in : (∑ y : Site4D L, ∑ q : ZMod (L 0) × ZMod (L i.succ),
        δ (electricSlicePlaq i y q.1 q.2)) =
        ∑ r : Site4D L × (ZMod (L 0) × ZMod (L i.succ)),
          δ (electricSlicePlaq i r.1 r.2.1 r.2.2) :=
      (Fintype.sum_prod_type (fun r : Site4D L × (ZMod (L 0) × ZMod (L i.succ)) =>
        δ (electricSlicePlaq i r.1 r.2.1 r.2.2))).symm
    have heq := Fintype.sum_equiv (electricSliceReindexEquiv (L := L) i)
      (fun r : Site4D L × (ZMod (L 0) × ZMod (L i.succ)) =>
        δ (electricSlicePlaq i r.1 r.2.1 r.2.2))
      (fun r' : Site4D L × (ZMod (L 0) × ZMod (L i.succ)) =>
        δ ⟨(r'.1, (0, i.succ)), Fin.succ_pos i⟩)
      (fun _ => rfl)
    rw [hprod_in, heq, Fintype.sum_prod_type]
    simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hM_card, ← Finset.mul_sum]
  rw [hreindex] at hsum_y
  have hinj : Function.Injective
      (fun x : Site4D L => (⟨(x, (0, i.succ)), Fin.succ_pos i⟩ : Plaquette4D L)) := by
    intro x₁ x₂ h
    exact congrArg (fun p : Plaquette4D L => p.1.1) h
  have hsub_plaq : (∑ x : Site4D L, δ ⟨(x, (0, i.succ)), Fin.succ_pos i⟩) ≤
      ∑ p : Plaquette4D L, δ p := by
    rw [← Finset.sum_image (f := δ) (g := fun x : Site4D L =>
      (⟨(x, (0, i.succ)), Fin.succ_pos i⟩ : Plaquette4D L)) (fun x₁ _ x₂ _ h => hinj h)]
    exact Finset.sum_le_univ_sum_of_nonneg hδ_nn
  have hM2_pos : (0 : ℝ) < ((L 0 * L i.succ : ℕ) : ℝ) ^ 2 := sq_pos_of_pos hM_pos
  have hact_le : (((L 0 * L 1 * L 2 * L 3 : ℕ) : ℝ) / ((L 0 * L i.succ : ℕ) : ℝ) ^ 2) *
      (1 - (centerScalar N (-z i)).re) ≤ ∑ p : Plaquette4D L, δ p := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hM2_pos]
    calc ((L 0 * L 1 * L 2 * L 3 : ℕ) : ℝ) * (1 - (centerScalar N (-z i)).re)
        ≤ ((L 0 * L i.succ : ℕ) : ℝ) *
            (((L 0 * L i.succ : ℕ) : ℝ) *
              ∑ x : Site4D L, δ ⟨(x, (0, i.succ)), Fin.succ_pos i⟩) := hsum_y
      _ = (∑ x : Site4D L, δ ⟨(x, (0, i.succ)), Fin.succ_pos i⟩) *
            ((L 0 * L i.succ : ℕ) : ℝ) ^ 2 := by ring
      _ ≤ (∑ p : Plaquette4D L, δ p) * ((L 0 * L i.succ : ℕ) : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hsub_plaq (le_of_lt hM2_pos)
  unfold twistedWilsonAction
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hact_le hβ

/-- **Scale-Invariant `m`-Uniform Positive Twisted Action Floor on `(2m, 4m, 4m, 4m)` for
Abelian / Unbroken-Cartan Configurations**:
For **all** `m ≥ 1` (`L = 2m → ∞`), `β ≥ 0`, `i : Fin 3`, and `IsDiagonalConfig U`,
`2 * β * (1 - (centerScalar N (-z i)).re) ≤ twistedWilsonAction z a β U`
(e.g., `≥ 4 β > 0` for `N = 2, z_i = 1`, vs `= 0` on `nonAbelianTwistedFlatToron` in pure `SU(N)`). -/
theorem twistedWilsonAction_halfTorusDim_ge_of_isDiagonalConfig
    {N m : ℕ} [NeZero N] [NeZero m]
    (z : Fin 3 → ZMod N) (a : Site4D (halfTorusDim (2 * m)))
    {β : ℝ} (hβ : 0 ≤ β) (i : Fin 3)
    {U : GaugeConfig N (halfTorusDim (2 * m))} (hU : IsDiagonalConfig U) :
    2 * β * (1 - (centerScalar N (-z i)).re) ≤ twistedWilsonAction z a β U := by
  have hgen := twistedWilsonAction_ge_of_isDiagonalConfig z a hβ i hU
  have hdim0 : halfTorusDim (2 * m) 0 = 2 * m := rfl
  have hdim_i : halfTorusDim (2 * m) i.succ = 4 * m := by
    fin_cases i <;> (change 2 * (2 * m) = 4 * m; omega)
  have hdim1 : halfTorusDim (2 * m) 1 = 4 * m := by change 2 * (2 * m) = 4 * m; omega
  have hdim2 : halfTorusDim (2 * m) 2 = 4 * m := by change 2 * (2 * m) = 4 * m; omega
  have hdim3 : halfTorusDim (2 * m) 3 = 4 * m := by change 2 * (2 * m) = 4 * m; omega
  rw [hdim0, hdim_i, hdim1, hdim2, hdim3] at hgen
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hrat : (((2 * m * (4 * m) * (4 * m) * (4 * m) : ℕ) : ℝ) /
      ((2 * m * (4 * m) : ℕ) : ℝ) ^ 2) = 2 := by
    push_cast
    field_simp [hm_ne]
    ring
  rw [hrat, mul_comm β 2] at hgen
  exact hgen


/-! ## Section 4: Strict Exponential Boltzmann Separation Between Non-Abelian `SU(N)` and Diagonal / Unbroken-Cartan Configurations -/

/-- For every nonzero `k : ZMod N`, `centerScalar N k ≠ 1`. -/
theorem centerScalar_ne_one_of_ne_zero
    {N : ℕ} [NeZero N] {k : ZMod N} (hk : k ≠ 0) :
    centerScalar N k ≠ 1 := by
  unfold centerScalar
  rw [Ne, Complex.exp_eq_one_iff]
  rintro ⟨m, hm⟩
  have hk_pos : 0 < k.val := Nat.pos_of_ne_zero fun h0 =>
    hk ((ZMod.val_eq_zero k).mp h0)
  have hk_lt : k.val < N := ZMod.val_lt k
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hpi_ne : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hm_c : (k.val : ℂ) = (m : ℂ) * (N : ℂ) := by
    apply mul_left_cancel₀ hpi_ne
    calc (2 * ↑Real.pi * Complex.I : ℂ) * (k.val : ℂ)
        = (2 * ↑Real.pi * Complex.I * (k.val : ℂ) / (N : ℂ)) * (N : ℂ) := by
            field_simp [hN_ne]
      _ = ((m : ℂ) * (2 * ↑Real.pi * Complex.I)) * (N : ℂ) := by rw [hm]
      _ = (2 * ↑Real.pi * Complex.I) * ((m : ℂ) * (N : ℂ)) := by ring
  have hm_z : (k.val : ℤ) = m * (N : ℤ) := by exact_mod_cast hm_c
  have hdvd : (N : ℤ) ∣ (k.val : ℤ) := ⟨m, by linarith⟩
  have hk_z_pos : (0 : ℤ) < (k.val : ℤ) := by exact_mod_cast hk_pos
  have hle : (N : ℤ) ≤ (k.val : ℤ) := Int.le_of_dvd hk_z_pos hdvd
  omega

/-- For every nonzero `k : ZMod N`, `(centerScalar N k).re < 1` (`0 < 1 - Re(ω_N^k)`). -/
theorem re_centerScalar_lt_one_of_ne_zero
    {N : ℕ} [NeZero N] {k : ZMod N} (hk : k ≠ 0) :
    (centerScalar N k).re < 1 := by
  have hne : 1 - centerScalar N k ≠ 0 :=
    sub_ne_zero.mpr (centerScalar_ne_one_of_ne_zero hk).symm
  have hpos : 0 < ‖1 - centerScalar N k‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hne)
  rw [norm_one_sub_sq_of_norm_eq_one (norm_centerScalar N k)] at hpos
  linarith

/-- **Strict Volume-Uniform Exponential Suppression on Diagonal / Cartan Configurations vs
Unit Weight in Pure Non-Abelian `SU(N)` on `(2m, 4m, 4m, 4m)`**:
For every `N, m ≥ 1`, `β > 0`, `a`, and `z` with `z i ≠ 0` (which exists for all `N ≥ 2`):
1. `twistedBoltzmannWeight z a β (nonAbelianTwistedFlatToron z a) = 1`;
2. for every `IsDiagonalConfig U`,
   `twistedBoltzmannWeight z a β U ≤ exp(-2 β (1 - (centerScalar N (-z i)).re)) < 1`
   uniformly across all `m ≥ 1`. -/
theorem nonAbelian_vs_diagonal_twistedBoltzmannWeight_halfTorusDim
    {N m : ℕ} [NeZero N] [NeZero m]
    (z : Fin 3 → ZMod N) (a : Site4D (halfTorusDim (2 * m)))
    {β : ℝ} (hβ : 0 < β) {i : Fin 3} (hzi : z i ≠ 0) :
    twistedBoltzmannWeight z a β (nonAbelianTwistedFlatToron z a) = 1 ∧
      (∀ U : GaugeConfig N (halfTorusDim (2 * m)), IsDiagonalConfig U →
        twistedBoltzmannWeight z a β U ≤
          Real.exp (-(2 * β * (1 - (centerScalar N (-z i)).re)))) ∧
      Real.exp (-(2 * β * (1 - (centerScalar N (-z i)).re))) < 1 := by
  have hneg_ne : -z i ≠ 0 := neg_ne_zero.mpr hzi
  have hre_lt : (centerScalar N (-z i)).re < 1 := re_centerScalar_lt_one_of_ne_zero hneg_ne
  have hgap_pos : 0 < 2 * β * (1 - (centerScalar N (-z i)).re) := by nlinarith
  refine ⟨twistedBoltzmannWeight_nonAbelianTwistedFlatToron z a β, fun U hU => ?_, ?_⟩
  · unfold twistedBoltzmannWeight
    exact Real.exp_le_exp.mpr
      (neg_le_neg (twistedWilsonAction_halfTorusDim_ge_of_isDiagonalConfig z a (le_of_lt hβ) i hU))
  · rw [Real.exp_lt_one_iff]
    linarith


/-! ## Section 5: Exact Schur Rigidity & Complete Elimination of Traceless Toron Zero Modes Around `(clockSUN N, shiftSUN N)` -/

private lemma finRotate_pow_zero_eq {N : ℕ} [NeZero N] (j : Fin N) :
    ((finRotate N) ^ j.val) ⟨0, NeZero.pos N⟩ = j := by
  rcases j with ⟨k, hk⟩
  induction k with
  | zero => simp
  | succ k ih =>
      have hk_lt : k < N := Nat.lt_of_succ_lt hk
      rw [pow_succ', Equiv.Perm.mul_apply, ih hk_lt]
      rcases Nat.exists_eq_succ_of_ne_zero (NeZero.ne N) with ⟨n, rfl⟩
      apply Fin.ext
      rw [coe_finRotate]
      have hne_last : (⟨k, hk_lt⟩ : Fin (n + 1)) ≠ Fin.last n := by
        intro hlast
        have hval := congrArg Fin.val hlast
        dsimp at hval
        omega
      rw [ite_false_eq hne_last]

/-- **Irreducibility / Schur Commutant Rigidity of `(clockSUN N, shiftSUN N)`**:
Every `N × N` complex matrix `X` commuting with both `(clockSUN N).1` and `(shiftSUN N).1` is a
scalar multiple of the identity matrix `1`. -/
theorem eq_smul_one_of_comm_clockSUN_shiftSUN
    {N : ℕ} [NeZero N] (X : Matrix (Fin N) (Fin N) ℂ)
    (hP : X * (clockSUN N).1 = (clockSUN N).1 * X)
    (hQ : X * (shiftSUN N).1 = (shiftSUN N).1 * X) :
    X = (X ⟨0, NeZero.pos N⟩ ⟨0, NeZero.pos N⟩) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  have hα_ne : halfTwistScalar N ≠ 0 := by
    intro h0
    have hn := norm_halfTwistScalar N
    rw [h0, norm_zero] at hn
    norm_num at hn
  have hX_diag : ∀ i j : Fin N, i ≠ j → X i j = 0 := by
    intro i j hij
    have hentry := congrArg (fun M => M i j) hP
    change (X * clockMatrix N) i j = (clockMatrix N * X) i j at hentry
    unfold clockMatrix at hentry
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at hentry
    have hdiff : halfTwistScalar N *
        (X i j * (centerScalar N (j.val : ZMod N) - centerScalar N (i.val : ZMod N))) = 0 := by
      linear_combination hentry
    have hprod := (mul_eq_zero.mp hdiff).resolve_left hα_ne
    have hcs_ne : centerScalar N (j.val : ZMod N) - centerScalar N (i.val : ZMod N) ≠ 0 := by
      intro hsub
      have heq_cs : centerScalar N (j.val : ZMod N) = centerScalar N (i.val : ZMod N) :=
        sub_eq_zero.mp hsub
      have hratio : centerScalar N ((j.val : ZMod N) + (-(i.val : ZMod N))) = 1 := by
        rw [centerScalar_add]
        have hinv : centerScalar N (-(i.val : ZMod N)) * centerScalar N (i.val : ZMod N) = 1 := by
          rw [← centerScalar_add, neg_add_cancel, centerScalar_zero]
        have hne_i : centerScalar N (i.val : ZMod N) ≠ 0 := by
          intro h0; have hn := norm_centerScalar N (i.val : ZMod N); rw [h0, norm_zero] at hn; norm_num at hn
        rw [heq_cs, mul_comm]
        exact hinv
      have hji_ne : (j.val : ZMod N) + (-(i.val : ZMod N)) ≠ 0 := by
        intro hz
        have hcast_eq : (j.val : ZMod N) = (i.val : ZMod N) := by
          calc (j.val : ZMod N) = (j.val : ZMod N) + (-(i.val : ZMod N)) + (i.val : ZMod N) := by ring
            _ = 0 + (i.val : ZMod N) := by rw [hz]
            _ = (i.val : ZMod N) := zero_add _
        have hval_eq : j.val = i.val := by
          have hv := congrArg ZMod.val hcast_eq
          rw [ZMod.val_natCast_of_lt j.isLt, ZMod.val_natCast_of_lt i.isLt] at hv
          exact hv
        exact hij (Fin.ext hval_eq).symm
      exact centerScalar_ne_one_of_ne_zero hji_ne hratio
    exact (mul_eq_zero.mp hprod).resolve_right hcs_ne
  have hX_rot : ∀ i : Fin N, X (finRotate N i) (finRotate N i) = X i i := by
    intro i
    have hentry := congrArg (fun M => M i (finRotate N i)) hQ
    change (X * shiftMatrix N) i (finRotate N i) = (shiftMatrix N * X) i (finRotate N i) at hentry
    unfold shiftMatrix at hentry
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, Matrix.smul_apply,
      smul_eq_mul, smul_eq_mul, Matrix.mul_apply, Matrix.mul_apply] at hentry
    have hl : (∑ k : Fin N, X i k *
        ((1 : Matrix (Fin N) (Fin N) ℂ).submatrix (finRotate N) id k (finRotate N i))) = X i i := by
      rw [Finset.sum_eq_single i]
      · rw [Matrix.submatrix_apply, id_eq, Matrix.one_apply_eq, mul_one]
      · intro k _ hki; rw [hX_diag i k hki.symm, zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hr : (∑ k : Fin N,
        ((1 : Matrix (Fin N) (Fin N) ℂ).submatrix (finRotate N) id i k) * X k (finRotate N i)) =
        X (finRotate N i) (finRotate N i) := by
      rw [Finset.sum_eq_single (finRotate N i)]
      · rw [Matrix.submatrix_apply, id_eq, Matrix.one_apply_eq, one_mul]
      · intro k _ hk; rw [hX_diag k (finRotate N i) hk, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ _) hi
    rw [hl, hr] at hentry
    exact (mul_left_cancel₀ hα_ne hentry).symm
  have hX_pow : ∀ (k : ℕ) (i : Fin N),
      X (((finRotate N) ^ k) i) (((finRotate N) ^ k) i) = X i i := by
    intro k
    induction k with
    | zero => intro i; simp
    | succ k ih =>
        intro i
        rw [pow_succ', Equiv.Perm.mul_apply, hX_rot, ih i]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    have h0 := hX_pow i.val ⟨0, NeZero.pos N⟩
    rwa [finRotate_pow_zero_eq i] at h0
  · simp [hX_diag i j hij, Matrix.one_apply_ne hij]

/-- **Complete Traceless Toron Zero-Mode Elimination Around `(clockSUN N, shiftSUN N)`**:
Every traceless `N × N` matrix `X` (`X.trace = 0`, in particular every `X ∈ 𝔰𝔲(N)`) commuting
with both `(clockSUN N).1` and `(shiftSUN N).1` vanishes identically (`X = 0`). -/
theorem traceless_eq_zero_of_comm_clockSUN_shiftSUN
    {N : ℕ} [NeZero N] (X : Matrix (Fin N) (Fin N) ℂ)
    (htr : X.trace = 0)
    (hP : X * (clockSUN N).1 = (clockSUN N).1 * X)
    (hQ : X * (shiftSUN N).1 = (shiftSUN N).1 * X) :
    X = 0 := by
  have hsmul := eq_smul_one_of_comm_clockSUN_shiftSUN X hP hQ
  have htr_smul : X.trace =
      (X ⟨0, NeZero.pos N⟩ ⟨0, NeZero.pos N⟩) * (N : ℂ) := by
    conv_lhs => rw [hsmul]
    simp [Matrix.trace_one, mul_comm]
  rw [htr] at htr_smul
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h00 : X ⟨0, NeZero.pos N⟩ ⟨0, NeZero.pos N⟩ = 0 :=
    (mul_eq_zero.mp htr_smul.symm).resolve_right hN_ne
  rw [hsmul, h00, zero_smul]

end TruthMines.YangMills4DMassGap
