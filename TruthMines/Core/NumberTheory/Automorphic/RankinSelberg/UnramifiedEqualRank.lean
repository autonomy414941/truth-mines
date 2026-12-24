/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.CauchySchur
public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.EqualRankLFactor
public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.IwasawaQuotientIntegral
public import TruthMines.Core.NumberTheory.Automorphic.Spherical.CofiniteParameter
public import TruthMines.Core.NumberTheory.Automorphic.BaseChange
public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson.Translated

/-!
# All-Rank Unramified Spherical Equal-Rank JPSS Local `L`-Factor

Evaluates `equalRankZeta` on `LeftUnipotentQuotient (m + 1) v` for unramified spherical
Whittaker functionals against the unit-cube row indicator `basicVec (Fin (m + 1)) v` to
`((A.tensor B).eulerDen v s)⁻¹` at every conductor-zero finite place, without distinct-root
or Ramanujan bounds on `A` and `B`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter Topology MeasureTheory MeasureTheory.Measure Set Matrix NumberField
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open scoped Classical BigOperators NNReal ENNReal Pointwise

namespace TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

section UnramifiedSphericalEqualRankJPSS

open TruthMines.Core.LinearAlgebra.GeneralLinear

/-- Every unordered `SatakeParameter n` admits an inducing tuple `α : Fin n → ℂˣ`
ordered in nondecreasing complex norm `‖(α 0 : ℂ)‖ ≤ ⋯ ≤ ‖(α (n - 1) : ℂ)‖`. -/
theorem exists_monotone_norm_inducingValues {n : ℕ} (A : SatakeParameter n) :
    ∃ α : Fin n → ℂˣ,
      Monotone (fun i : Fin n => ‖(α i : ℂ)‖) ∧
        SatakeParameter.ofInducingValues α = A := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩
    apply Subtype.ext
    have h0 : A.eigenvalues = 0 := Multiset.card_eq_zero.mp A.card_eigenvalues
    change (0 : Multiset ℂˣ) = A.eigenvalues
    exact h0.symm
  | succ m ih =>
    have hpos : 0 < A.eigenvalues.card := by
      rw [A.card_eigenvalues]
      exact Nat.succ_pos m
    have hne_ms : A.eigenvalues ≠ 0 := fun h0 => by simp [h0] at hpos
    have hne_fs : A.eigenvalues.toFinset.Nonempty := by
      obtain ⟨u, hu⟩ := Multiset.exists_mem_of_ne_zero hne_ms
      exact ⟨u, Multiset.mem_toFinset.mpr hu⟩
    obtain ⟨u₀, hu₀_fs, hu₀_min⟩ :=
      A.eigenvalues.toFinset.exists_min_image (fun u : ℂˣ => ‖(u : ℂ)‖) hne_fs
    have hu₀ : u₀ ∈ A.eigenvalues := Multiset.mem_toFinset.mp hu₀_fs
    let A' : SatakeParameter m := ⟨A.eigenvalues.erase u₀, by
      rw [Multiset.card_erase_of_mem hu₀, A.card_eigenvalues]
      rfl⟩
    obtain ⟨α', hmono', hα'_eq⟩ := ih A'
    let α : Fin (m + 1) → ℂˣ := Fin.cons u₀ α'
    have hα'_mem : ∀ i : Fin m, α' i ∈ A.eigenvalues := by
      intro i
      have hmem' : α' i ∈ A'.eigenvalues := by
        rw [← hα'_eq]
        change α' i ∈ ((List.ofFn α' : List ℂˣ) : Multiset ℂˣ)
        exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)
      exact Multiset.mem_of_mem_erase hmem'
    refine ⟨α, ?_, ?_⟩
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases (fun _ => le_rfl) (fun j' _ => ?_) j
        simp only [α, Fin.cons_zero, Fin.cons_succ]
        exact hu₀_min (α' j') (Multiset.mem_toFinset.mpr (hα'_mem j'))
      · refine Fin.cases (fun hij => ?_) (fun j' hij => ?_) j
        · exact absurd hij (not_le_of_gt (Fin.succ_pos i'))
        · simp only [α, Fin.cons_succ]
          exact hmono' (Fin.succ_le_succ_iff.mp hij)
    · apply Subtype.ext
      change ((List.ofFn (Fin.cons u₀ α') : List ℂˣ) : Multiset ℂˣ) = A.1
      rw [List.ofFn_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      change u₀ ::ₘ (SatakeParameter.ofInducingValues α').1 = A.1
      rw [hα'_eq]
      exact Multiset.cons_erase hu₀

/-- When `α : Fin n → ℂˣ` is ordered in nondecreasing norm, every positive-root factor
`1 - q_v⁻¹ (α i / α j)` (`i < j`) satisfies `‖q_v⁻¹ (α i / α j)‖ ≤ q_v⁻¹ < 1`, so the
open-cell Casselman–Shalika Euler factor `casselmanShalikaEuler v α` is unconditionally nonzero
without any Ramanujan or eigenvalue-genericity hypothesis. -/
theorem casselmanShalikaEuler_ne_zero_of_monotone_norm
    {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (v : FinPlace K) (α : Fin n → ℂˣ)
    (hmono : Monotone (fun i : Fin n => ‖(α i : ℂ)‖)) :
    casselmanShalikaEuler v α ≠ 0 := by
  rw [casselmanShalikaEuler_eq_denominator]
  unfold Whittaker.Spherical.CasselmanAlgebra.denominator
  refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
  have hlt : p.1 < p.2 :=
    (Whittaker.Spherical.CasselmanAlgebra.mem_positiveRootPairs.mp hp)
  have hle_norm : ‖(α p.1 : ℂ)‖ ≤ ‖(α p.2 : ℂ)‖ := hmono hlt.le
  have hα2_pos : 0 < ‖(α p.2 : ℂ)‖ := norm_pos_iff.mpr (α p.2).ne_zero
  have hdiv_le : ‖(α p.1 : ℂ) / (α p.2 : ℂ)‖ ≤ 1 := by
    rw [norm_div, div_le_one hα2_pos]
    exact hle_norm
  have hq_gt1 : (1 : ℝ) < (v.asIdeal.absNorm : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hq_inv_lt1 : ‖((v.asIdeal.absNorm : ℂ))⁻¹‖ < 1 := by
    rw [norm_inv, Complex.norm_natCast]
    exact inv_lt_one_of_one_lt₀ hq_gt1
  have hprod_lt1 :
      ‖((v.asIdeal.absNorm : ℂ))⁻¹ * ((α p.1 : ℂ) / (α p.2 : ℂ))‖ < 1 := by
    rw [norm_mul]
    calc ‖((v.asIdeal.absNorm : ℂ))⁻¹‖ * ‖(α p.1 : ℂ) / (α p.2 : ℂ)‖
        ≤ ‖((v.asIdeal.absNorm : ℂ))⁻¹‖ * 1 :=
          mul_le_mul_of_nonneg_left hdiv_le (norm_nonneg _)
      _ = ‖((v.asIdeal.absNorm : ℂ))⁻¹‖ := mul_one _
      _ < 1 := hq_inv_lt1
  unfold Whittaker.Spherical.CasselmanAlgebra.rootFactor
  intro h0
  have heq1 : ((v.asIdeal.absNorm : ℂ))⁻¹ * ((α p.1 : ℂ) / (α p.2 : ℂ)) = 1 := by
    linear_combination -h0
  rw [heq1, norm_one] at hprod_lt1
  exact lt_irrefl (1 : ℝ) hprod_lt1

/-- On any nonnegative dominant partition `castShape μ.val` (`μ : SchurPartition n`, `n ≥ 1`),
`CasselmanShalika.integralSchur` coincides with polynomial evaluation of `schurPolynomial μ`,
absorbing the central shift `μ (n - 1)` via `schurPolynomial_add_const`. -/
theorem integralSchur_castShape_eq_eval_schurPolynomial
    {n : ℕ} [NeZero n] (α : Fin n → ℂˣ) (μ : SchurPartition n)
    (hm : Antitone (castShape μ.val)) :
    integralSchur α (castShape μ.val) hm =
      MvPolynomial.eval (fun i => (α i : ℂ)) (schurPolynomial μ) := by
  unfold integralSchur
  let i_last : Fin n := ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.zero_lt_one⟩
  let d : ℕ := μ.val i_last
  have hcs : centralShift (castShape μ.val) = (d : ℤ) := rfl
  let ν : SchurPartition n := shiftedPartition (castShape μ.val) hm
  have hμ_eq :
      μ = ⟨fun j => ν.val j + d, fun _ _ hab => Nat.add_le_add_right (ν.2 hab) d⟩ := by
    apply Subtype.ext
    funext j
    have hle : d ≤ μ.val j := by
      apply μ.2
      change j.val ≤ n - 1
      have := j.isLt
      omega
    change μ.val j = ((μ.val j : ℤ) - (d : ℤ)).toNat + d
    have hsub : ((μ.val j : ℤ) - (d : ℤ)).toNat = μ.val j - d := by omega
    rw [hsub]
    omega
  have hschur_eq :
      schurPolynomial μ =
        (∏ i : Fin n, MvPolynomial.X i ^ d) * schurPolynomial ν := by
    rw [hμ_eq]
    exact schurPolynomial_add_const ν d
  rw [hschur_eq, map_mul, map_prod]
  congr 1
  rw [hcs]
  unfold centralMonomial
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [zpow_natCast, map_pow, MvPolynomial.eval_X]

/-- At any finite place `v` where the local additive character has unit dual ball
(`(Place.fin v).dualBall = Metric.closedBall 0 1`, holding cofinitely by
`Place.eventually_dualBall`), `StandardCharacter.standardGenericCharacter v` has conductor zero. -/
theorem standardGenericCharacter_isConductorZero
    {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K)
    (hdual : (Place.fin v).dualBall = Metric.closedBall 0 1) :
    IsConductorZero v (StandardCharacter.standardGenericCharacter (n := n) v) := by
  have ha : (Place.fin v).dualBall =
      Metric.closedBall 0 ‖((1 : (Place.fin v).Completionˣ) : (Place.fin v).Completion)‖ := by
    simpa using hdual
  have hscaled := conductorScaledCharacter_isConductorZero (n := n) v 1 ha
  have heq : conductorScaledCharacter (n := n) v 1 =
      StandardCharacter.standardGenericCharacter (n := n) v := by
    ext u
    change (Place.fin v).psi (((1 : (Place.fin v).Completionˣ) : (Place.fin v).Completion) *
      StandardCharacter.simpleRootSum u) =
      (Place.fin v).psi (StandardCharacter.simpleRootSum u)
    rw [Units.val_one, one_mul]
  rwa [heq] at hscaled

/-- At any finite place `v` with `(Place.fin v).dualBall = Metric.closedBall 0 1`, the inverse
standard generic character `(StandardCharacter.standardGenericCharacter v)⁻¹` also has
conductor zero. -/
theorem inv_standardGenericCharacter_isConductorZero
    {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K)
    (hdual : (Place.fin v).dualBall = Metric.closedBall 0 1) :
    IsConductorZero v ((StandardCharacter.standardGenericCharacter (n := n) v)⁻¹) := by
  have ha : (Place.fin v).dualBall =
      Metric.closedBall 0 ‖((-1 : (Place.fin v).Completionˣ) : (Place.fin v).Completion)‖ := by
    simpa using hdual
  have hscaled := conductorScaledCharacter_isConductorZero (n := n) v (-1) ha
  have heq : conductorScaledCharacter (n := n) v (-1) =
      (StandardCharacter.standardGenericCharacter (n := n) v)⁻¹ := by
    apply MonoidHom.ext
    intro u
    apply Units.ext
    have hmul :
        (Place.fin v).psi ((-1 : (Place.fin v).Completion) * StandardCharacter.simpleRootSum u) *
          (Place.fin v).psi (StandardCharacter.simpleRootSum u) = 1 := by
      rw [← (Place.fin v).psi.map_add_eq_mul]
      have hsum0 :
          (-1 : (Place.fin v).Completion) * StandardCharacter.simpleRootSum u +
            StandardCharacter.simpleRootSum u = 0 := by ring
      rw [hsum0, (Place.fin v).psi.map_zero_eq_one]
    have hunit :
        conductorScaledCharacter (n := n) v (-1) u *
          StandardCharacter.standardGenericCharacter (n := n) v u = 1 :=
      Units.ext hmul
    exact congrArg Units.val (mul_eq_one_iff_eq_inv.mp hunit)
  rwa [heq] at hscaled

private lemma isLocallyConstant_basicVec
    {K : Type*} [Field K] [NumberField K] (I : Type*) [Fintype I] (v : FinPlace K) :
    IsLocallyConstant (basicVec I v) := by
  let S : Set (FiniteVector I v) := (integerVec I K (Place.fin v) : Set _)
  have hS_open : IsOpen S := integerVec_isOpen I K (Place.fin v)
  have hS_closed : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    have hnhds : (fun y : FiniteVector I v => y - x) ⁻¹' S ∈ 𝓝 x := by
      refine (hS_open.preimage (continuous_id.sub continuous_const)).mem_nhds ?_
      change x - x ∈ integerVec I K (Place.fin v)
      rw [sub_self]
      exact (integerVec I K (Place.fin v)).zero_mem
    refine Filter.mem_of_superset hnhds fun y hy hyS => hx ?_
    have hx_eq : x = y - (y - x) := by abel
    rw [hx_eq]
    exact (integerVec I K (Place.fin v)).sub_mem hyS hy
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  by_cases hx : x ∈ S
  · filter_upwards [hS_open.mem_nhds hx] with y hy
    simp [basicVec, S, Set.indicator_of_mem hx, Set.indicator_of_mem hy]
  · filter_upwards [hS_closed.isOpen_compl.mem_nhds hx] with y hy
    simp [basicVec, S, Set.indicator_of_notMem hx, Set.indicator_of_notMem hy]

/-- Evaluation of the unit-cube row test `basicVec (Fin (m + 1)) v` on the last row of an
Iwasawa orbit element `iwasawaDiagonal v ell * k` (`k ∈ GL_{m+1}(O_v)`): it equals `1` if and
only if `0 ≤ ell (Fin.last m)`, and `0` otherwise. -/
theorem basicVec_lastMatrixRow_iwasawaDiagonal_mul
    {K : Type*} [Field K] [NumberField K] {m : ℕ} (v : FinPlace K)
    (ell : Fin (m + 1) → ℤ) {k : FinitePlaceGL (m + 1) v}
    (hk : k ∈ finitePlaceIntegralSubgroup (m + 1) v) :
    basicVec (Fin (m + 1)) v (lastMatrixRow (iwasawaDiagonal v ell * k)) =
      if 0 ≤ ell (Fin.last m) then 1 else 0 := by
  have hrow : ∀ j : Fin (m + 1),
      lastMatrixRow (iwasawaDiagonal v ell * k) j =
        ((v.uniformizer ^ ell (Fin.last m) : (Place.fin v).Completionˣ) :
          (Place.fin v).Completion) * k.val (Fin.last m) j := by
    intro j
    change ((iwasawaDiagonal v ell).val * k.val) (Fin.last m) j = _
    rw [iwasawaDiagonal, Gn.val_diag, Matrix.diagonal_mul]
  have hnorm_π : ∀ b : ℤ,
      ‖((v.uniformizer ^ b : (Place.fin v).Completionˣ) : (Place.fin v).Completion)‖ =
        v.step ^ (-b) := by
    intro b
    rw [Units.val_zpow_eq_zpow_val, norm_zpow,
      show ‖(v.uniformizer : (Place.fin v).Completion)‖ = v.step⁻¹ by
        simpa only [v.ord_uniformizer, _root_.zpow_neg_one] using v.norm_eq v.uniformizer,
      _root_.inv_zpow, ← _root_.zpow_neg]
  by_cases h0 : 0 ≤ ell (Fin.last m)
  · rw [ite_eq_left_iff.mpr fun h => (h h0).elim]
    have hmem :
        lastMatrixRow (iwasawaDiagonal v ell * k) ∈
          (integerVec (Fin (m + 1)) K (Place.fin v) : Set _) := by
      refine (AddSubgroup.mem_pi _).mpr fun j _ => (Place.mem_subring_fin v _).mpr ?_
      rw [hrow j, norm_mul, hnorm_π]
      have hπ_le1 : v.step ^ (-ell (Fin.last m)) ≤ 1 := by
        rw [← _root_.zpow_zero v.step]
        exact (zpow_right_mono₀ v.one_lt_step.le) (by omega)
      have hk_le1 : ‖k.val (Fin.last m) j‖ ≤ 1 :=
        finitePlaceIntegralEntryNorm v hk (Fin.last m) j
      calc v.step ^ (-ell (Fin.last m)) * ‖k.val (Fin.last m) j‖
          ≤ 1 * 1 := mul_le_mul hπ_le1 hk_le1 (norm_nonneg _) zero_le_one
        _ = 1 := mul_one 1
    exact Set.indicator_of_mem hmem _
  · rw [ite_eq_right_iff.mpr fun h => (h0 h).elim]
    have hlt0 : ell (Fin.last m) < 0 := lt_of_not_ge h0
    have hnotMem :
        lastMatrixRow (iwasawaDiagonal v ell * k) ∉
          (integerVec (Fin (m + 1)) K (Place.fin v) : Set _) := by
      intro hmem
      let u_pos : (Place.fin v).Completion :=
        ((v.uniformizer ^ (-ell (Fin.last m)) : (Place.fin v).Completionˣ) :
          (Place.fin v).Completion)
      let y : Fin (m + 1) → (Place.fin v).Completion :=
        lastMatrixRow (iwasawaDiagonal v ell * k)
      have hy_mem : ∀ j : Fin (m + 1), y j ∈ (Place.fin v).subring := fun j =>
        (AddSubgroup.mem_pi _).mp hmem j (Set.mem_univ j)
      have hk_inv_mem : ∀ j : Fin (m + 1),
          (k⁻¹ : FinitePlaceGL (m + 1) v).val j (Fin.last m) ∈ (Place.fin v).subring := fun j =>
        (Place.mem_subring_fin v _).mpr
          (finitePlaceIntegralEntryNorm v ((finitePlaceIntegralSubgroup (m + 1) v).inv_mem hk)
            j (Fin.last m))
      have hk_entry : ∀ j : Fin (m + 1), k.val (Fin.last m) j = u_pos * y j := by
        intro j
        dsimp only [u_pos, y]
        rw [hrow j, ← mul_assoc]
        have hmul_one :
            ((v.uniformizer ^ (-ell (Fin.last m)) : (Place.fin v).Completionˣ) :
              (Place.fin v).Completion) *
            ((v.uniformizer ^ ell (Fin.last m) : (Place.fin v).Completionˣ) :
              (Place.fin v).Completion) = 1 := by
          rw [← Units.val_mul, ← _root_.zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
        rw [hmul_one, one_mul]
      have hone_eq :
          (1 : (Place.fin v).Completion) =
            u_pos * ∑ j : Fin (m + 1),
              y j * (k⁻¹ : FinitePlaceGL (m + 1) v).val j (Fin.last m) := by
        have hmat : (k.val * (k⁻¹ : FinitePlaceGL (m + 1) v).val) (Fin.last m) (Fin.last m) = 1 := by
          rw [Units.mul_inv, Matrix.one_apply_eq]
        rw [← hmat, Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hk_entry j, mul_assoc]
      let S_sum : (Place.fin v).Completion :=
        ∑ j : Fin (m + 1), y j * (k⁻¹ : FinitePlaceGL (m + 1) v).val j (Fin.last m)
      have hS_sub : S_sum ∈ (Place.fin v).subring :=
        (Place.fin v).subring.sum_mem fun j _ =>
          (Place.fin v).subring.mul_mem (hy_mem j) (hk_inv_mem j)
      have hS_norm : ‖S_sum‖ ≤ 1 := (Place.mem_subring_fin v S_sum).mp hS_sub
      have hu_norm : ‖u_pos‖ < 1 := by
        dsimp only [u_pos]
        rw [hnorm_π, neg_neg, ← _root_.zpow_zero v.step]
        exact (zpow_right_strictMono₀ v.one_lt_step) hlt0
      have h1_lt : (1 : ℝ) < 1 := by
        calc (1 : ℝ) = ‖(1 : (Place.fin v).Completion)‖ := norm_one.symm
          _ = ‖u_pos * S_sum‖ := congrArg norm hone_eq
          _ = ‖u_pos‖ * ‖S_sum‖ := norm_mul u_pos S_sum
          _ ≤ ‖u_pos‖ * 1 := mul_le_mul_of_nonneg_left hS_norm (norm_nonneg _)
          _ = ‖u_pos‖ := mul_one _
          _ < 1 := hu_norm
      exact lt_irrefl (1 : ℝ) h1_lt
    exact Set.indicator_of_notMem hnotMem _

private lemma torusHalf_sq_mul_inv_zpow
    {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K) (ell : Fin n → ℤ) :
    (((v.asIdeal.absNorm : ℝ) ^ (-positiveRootOrderSum ell) : ℝ) : ℂ) *
      (torusHalf v ell) ^ 2 = 1 := by
  have hq_ne : (v.asIdeal.absNorm : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)).ne'
  have hth :
      (torusHalf v ell) ^ 2 = (v.asIdeal.absNorm : ℂ) ^ (positiveRootOrderSum ell) := by
    unfold torusHalf
    rw [borelHalfModulus_eq_zpow, borel_diag_orders, Units.val_zpow_eq_zpow_val,
      ← zpow_natCast, ← _root_.zpow_mul, mul_comm (positiveRootOrderSum ell),
      _root_.zpow_mul, zpow_natCast, residueCardSqrt_sq]
  rw [hth, Complex.ofReal_zpow, Complex.ofReal_natCast, ← zpow_add₀ hq_ne,
    neg_add_cancel, zpow_zero]

private lemma finitePlaceDetModule_iwasawaDiagonal_mul_integral
    {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K)
    (ell : Fin n → ℤ) {k : FinitePlaceGL n v}
    (hk : k ∈ finitePlaceIntegralSubgroup n v) :
    finitePlaceDetModule v (iwasawaDiagonal v ell * k) =
      (v.asIdeal.absNorm : ℝ) ^ (-(∑ i : Fin n, ell i)) := by
  rw [finitePlaceDetModule_mul, finitePlaceDetModule_eq_one_of_integral v hk, mul_one]
  have hzpow_sum :
      ∀ (s : Finset (Fin n)) (u : (Place.fin v).Completionˣ),
        (∏ i ∈ s, u ^ ell i) = u ^ (∑ i ∈ s, ell i) := by
    intro s u
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a t ha ih => rw [Finset.prod_cons, Finset.sum_cons, ih, _root_.zpow_add]
  have hdet :
      Matrix.GeneralLinearGroup.det (iwasawaDiagonal v ell) =
        v.uniformizer ^ (∑ i : Fin n, ell i) := by
    change Gn.det (Gn.diag (fun i => v.uniformizer ^ ell i)) = _
    rw [Gn.det_diag]
    exact hzpow_sum Finset.univ v.uniformizer
  change (Place.fin v).moduleCharacter
      (Matrix.GeneralLinearGroup.det (iwasawaDiagonal v ell) : (Place.fin v).Completion) = _
  rw [hdet, moduleCharacter_uniformizer_zpow]

private lemma cpow_absNorm_neg_natCast
    {K : Type*} [Field K] [NumberField K] (v : FinPlace K) (d : ℕ) (s : ℂ) :
    (((v.asIdeal.absNorm : ℝ) ^ (-(d : ℤ)) : ℝ) : ℂ) ^ s =
      ((v.asIdeal.absNorm : ℂ) ^ (-s)) ^ d := by
  have hq : 0 < (v.asIdeal.absNorm : ℝ) := by
    exact_mod_cast Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)
  have harg : (v.asIdeal.absNorm : ℂ).arg = 0 := by
    rw [← Complex.ofReal_natCast]
    exact Complex.arg_ofReal_of_nonneg hq.le
  let z : ℤ := -(d : ℤ)
  have hlo : -Real.pi < (z : ℝ) * (v.asIdeal.absNorm : ℂ).arg := by
    simpa [harg] using Real.pi_pos
  have hhi : (z : ℝ) * (v.asIdeal.absNorm : ℂ).arg ≤ Real.pi := by
    simpa [harg] using Real.pi_pos.le
  change (((v.asIdeal.absNorm : ℝ) ^ z : ℝ) : ℂ) ^ s = _
  rw [Complex.ofReal_zpow, Complex.ofReal_natCast, ← zpow_natCast ((v.asIdeal.absNorm : ℂ) ^ (-s)) d,
    ← Complex.cpow_int_mul, ← Complex.cpow_int_mul' hlo hhi]
  congr 1
  dsimp only [z]
  push_cast
  ring

/-- Product expansion of `((ofInducingValues α).tensor (ofInducingValues β)).eulerDen v s`. -/
theorem eulerDen_tensor_ofInducingValues
    {K : Type*} [Field K] [NumberField K] {n₁ n₂ : ℕ}
    (v : FinPlace K) (α : Fin n₁ → ℂˣ) (β : Fin n₂ → ℂˣ) (s : ℂ) :
    ((SatakeParameter.ofInducingValues α).tensor
      (SatakeParameter.ofInducingValues β)).eulerDen v s =
      ∏ i : Fin n₁, ∏ j : Fin n₂,
        (1 - (α i : ℂ) * (β j : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s)) := by
  unfold SatakeParameter.eulerDen SatakeParameter.eulerPolynomial SatakeParameter.tensor
    SatakeParameter.ofInducingValues SatakeParameter.eigenvalues
  dsimp only
  have hsprod :
      ((List.ofFn α : Multiset ℂˣ) ×ˢ (List.ofFn β : Multiset ℂˣ)) =
        (((Finset.univ : Finset (Fin n₁)) ×ˢ (Finset.univ : Finset (Fin n₂))).val.map
          fun p : Fin n₁ × Fin n₂ => (α p.1, β p.2)) := by
    have hL : ∀ {m : ℕ} (γ : Fin m → ℂˣ),
        (List.ofFn γ : Multiset ℂˣ) = (Finset.univ : Finset (Fin m)).val.map γ := by
      intro m γ
      rw [List.ofFn_eq_map]
      rfl
    rw [hL α, hL β, Finset.product_val]
    generalize (Finset.univ : Finset (Fin n₁)).val = s₁
    generalize (Finset.univ : Finset (Fin n₂)).val = s₂
    induction s₁ using Multiset.induction_on with
    | empty => simp
    | @cons a t ih =>
      rw [Multiset.map_cons, Multiset.cons_product, Multiset.cons_product, ih,
        Multiset.map_add, Multiset.map_map, Multiset.map_map]
      rfl
  rw [hsprod, Multiset.map_map, Multiset.map_map]
  change Polynomial.eval ((v.asIdeal.absNorm : ℂ) ^ (-s))
    (∏ p ∈ (Finset.univ : Finset (Fin n₁)) ×ˢ (Finset.univ : Finset (Fin n₂)),
      (1 - Polynomial.C (((α p.1 * β p.2 : ℂˣ) : ℂ)) * Polynomial.X)) = _
  rw [Polynomial.eval_prod, Finset.prod_product]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  simp [Units.val_mul, mul_assoc]

private def unramifiedSphericalZetaKernel
    {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (v : FinPlace K) (hdual : (Place.fin v).dualBall = Metric.closedBall 0 1)
    (α β : Fin (m + 1) → ℂˣ) (s : ℂ) :
    LeftUnipotentQuotient (m + 1) v → ℂ :=
  equalRankZetaKernel v
    (unramifiedPrincipalSeries v α)
    (whittakerFunctional v α
      (StandardCharacter.standardGenericCharacter (n := m + 1) v)
      (standardGenericCharacter_isConductorZero (n := m + 1) v hdual).smoothGeneric)
    (unramifiedPrincipalSeries v β)
    (whittakerFunctional v β
      ((StandardCharacter.standardGenericCharacter (n := m + 1) v)⁻¹)
      (inv_standardGenericCharacter_isConductorZero (n := m + 1) v hdual).smoothGeneric)
    (normalizedSphericalVector v α).val (normalizedSphericalVector v β).val
    (basicVec (Fin (m + 1)) v) s

private lemma whittakerFunctional_covariant_upperPos
    {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (v : FinPlace K) (hdual : (Place.fin v).dualBall = Metric.closedBall 0 1)
    (α : Fin (m + 1) → ℂˣ)
    (u : Gn.N (m + 1) (Place.fin v).Completion)
    (w : UnramifiedPrincipalSeriesSpace v α) :
    whittakerFunctional v α
      (StandardCharacter.standardGenericCharacter (n := m + 1) v)
      (standardGenericCharacter_isConductorZero (n := m + 1) v hdual).smoothGeneric
      (unramifiedPrincipalSeries v α u.val w) =
    (upperUnipotentWhittakerCharacter v (m + 1) u).val *
      whittakerFunctional v α
        (StandardCharacter.standardGenericCharacter (n := m + 1) v)
        (standardGenericCharacter_isConductorZero (n := m + 1) v hdual).smoothGeneric w := by
  let u' : Intertwining.inversionUnipotent (Place.fin v).Completion (Fin.revPerm (n := m + 1)) :=
    ⟨u.val,
      (Whittaker.Exhaustion.longestInversion_eq_upperUnipotent
        (F := (Place.fin v).Completion) (n := m + 1)).ge u.prop⟩
  exact whittakerFunctional_covariant v α
    (StandardCharacter.standardGenericCharacter (n := m + 1) v)
    (standardGenericCharacter_isConductorZero (n := m + 1) v hdual).smoothGeneric u' w

private lemma whittakerFunctional_covariant_upperNeg
    {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (v : FinPlace K) (hdual : (Place.fin v).dualBall = Metric.closedBall 0 1)
    (β : Fin (m + 1) → ℂˣ)
    (u : Gn.N (m + 1) (Place.fin v).Completion)
    (z : UnramifiedPrincipalSeriesSpace v β) :
    whittakerFunctional v β
      ((StandardCharacter.standardGenericCharacter (n := m + 1) v)⁻¹)
      (inv_standardGenericCharacter_isConductorZero (n := m + 1) v hdual).smoothGeneric
      (unramifiedPrincipalSeries v β u.val z) =
    ((upperUnipotentWhittakerCharacter v (m + 1) u)⁻¹).val *
      whittakerFunctional v β
        ((StandardCharacter.standardGenericCharacter (n := m + 1) v)⁻¹)
        (inv_standardGenericCharacter_isConductorZero (n := m + 1) v hdual).smoothGeneric z := by
  let u' : Intertwining.inversionUnipotent (Place.fin v).Completion (Fin.revPerm (n := m + 1)) :=
    ⟨u.val,
      (Whittaker.Exhaustion.longestInversion_eq_upperUnipotent
        (F := (Place.fin v).Completion) (n := m + 1)).ge u.prop⟩
  exact whittakerFunctional_covariant v β
    ((StandardCharacter.standardGenericCharacter (n := m + 1) v)⁻¹)
    (inv_standardGenericCharacter_isConductorZero (n := m + 1) v hdual).smoothGeneric u' z

private def unramifiedSphericalOrbitVal
    {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (v : FinPlace K) (hdual : (Place.fin v).dualBall = Metric.closedBall 0 1)
    (α β : Fin (m + 1) → ℂˣ) (s : ℂ) (ell : Fin (m + 1) → ℤ) : ℂ :=
  sphericalWhittaker v α
      (StandardCharacter.standardGenericCharacter (n := m + 1) v)
      (standardGenericCharacter_isConductorZero (n := m + 1) v hdual).smoothGeneric
      (iwasawaDiagonal v ell) *
    sphericalWhittaker v β
      ((StandardCharacter.standardGenericCharacter (n := m + 1) v)⁻¹)
      (inv_standardGenericCharacter_isConductorZero (n := m + 1) v hdual).smoothGeneric
      (iwasawaDiagonal v ell) *
    (if 0 ≤ ell (Fin.last m) then 1 else 0) *
    (((v.asIdeal.absNorm : ℝ) ^ (-(∑ i : Fin (m + 1), ell i)) : ℝ) : ℂ) ^ s

private lemma unramifiedSphericalZetaKernel_on_orbit
    {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (v : FinPlace K) (hdual : (Place.fin v).dualBall = Metric.closedBall 0 1)
    (α β : Fin (m + 1) → ℂˣ) (s : ℂ)
    (ell : Fin (m + 1) → ℤ) {k : FinitePlaceGL (m + 1) v}
    (hk : k ∈ finitePlaceIntegralSubgroup (m + 1) v) :
    unramifiedSphericalZetaKernel v hdual α β s
      (leftUnipotentProjection v (iwasawaDiagonal v ell * k)) =
      unramifiedSphericalOrbitVal v hdual α β s ell := by
  have hproj := equalRankZetaKernel_projection v
    (unramifiedPrincipalSeries v α)
    (whittakerFunctional v α
      (StandardCharacter.standardGenericCharacter (n := m + 1) v)
      (standardGenericCharacter_isConductorZero (n := m + 1) v hdual).smoothGeneric)
    (unramifiedPrincipalSeries v β)
    (whittakerFunctional v β
      ((StandardCharacter.standardGenericCharacter (n := m + 1) v)⁻¹)
      (inv_standardGenericCharacter_isConductorZero (n := m + 1) v hdual).smoothGeneric)
    (whittakerFunctional_covariant_upperPos v hdual α)
    (whittakerFunctional_covariant_upperNeg v hdual β)
    (normalizedSphericalVector v α).val (normalizedSphericalVector v β).val
    (basicVec (Fin (m + 1)) v) s (iwasawaDiagonal v ell * k)
  have hWα :
      whittakerFunctional v α
        (StandardCharacter.standardGenericCharacter (n := m + 1) v)
        (standardGenericCharacter_isConductorZero (n := m + 1) v hdual).smoothGeneric
        (unramifiedPrincipalSeries v α (iwasawaDiagonal v ell * k)
          (normalizedSphericalVector v α).val) =
      sphericalWhittaker v α
        (StandardCharacter.standardGenericCharacter (n := m + 1) v)
        (standardGenericCharacter_isConductorZero (n := m + 1) v hdual).smoothGeneric
        (iwasawaDiagonal v ell) :=
    sphericalWhittaker_right v α
      (StandardCharacter.standardGenericCharacter (n := m + 1) v)
      (standardGenericCharacter_isConductorZero (n := m + 1) v hdual).smoothGeneric
      ⟨k, hk⟩ (iwasawaDiagonal v ell)
  have hWβ :
      whittakerFunctional v β
        ((StandardCharacter.standardGenericCharacter (n := m + 1) v)⁻¹)
        (inv_standardGenericCharacter_isConductorZero (n := m + 1) v hdual).smoothGeneric
        (unramifiedPrincipalSeries v β (iwasawaDiagonal v ell * k)
          (normalizedSphericalVector v β).val) =
      sphericalWhittaker v β
        ((StandardCharacter.standardGenericCharacter (n := m + 1) v)⁻¹)
        (inv_standardGenericCharacter_isConductorZero (n := m + 1) v hdual).smoothGeneric
        (iwasawaDiagonal v ell) :=
    sphericalWhittaker_right v β
      ((StandardCharacter.standardGenericCharacter (n := m + 1) v)⁻¹)
      (inv_standardGenericCharacter_isConductorZero (n := m + 1) v hdual).smoothGeneric
      ⟨k, hk⟩ (iwasawaDiagonal v ell)
  unfold unramifiedSphericalZetaKernel unramifiedSphericalOrbitVal
  exact hproj.trans
    (congrArg₂ (· * ·)
      (congrArg₂ (· * ·)
        (congrArg₂ (· * ·) hWα hWβ)
        (basicVec_lastMatrixRow_iwasawaDiagonal_mul v ell hk))
      (congrArg (fun r : ℝ => (r : ℂ) ^ s)
        (finitePlaceDetModule_iwasawaDiagonal_mul_integral v ell hk)))

private lemma measurable_unramifiedSphericalZetaKernel
    {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (v : FinPlace K) (hdual : (Place.fin v).dualBall = Metric.closedBall 0 1)
    (α β : Fin (m + 1) → ℂˣ) (s : ℂ) :
    Measurable (unramifiedSphericalZetaKernel v hdual α β s) := by
  intro U _
  obtain ⟨_, hcover⟩ := iwasawaQuotientOrbit_partition (n := m + 1) v
  have hpre :
      unramifiedSphericalZetaKernel v hdual α β s ⁻¹' U =
        ⋃ ell : Fin (m + 1) → ℤ,
          if unramifiedSphericalOrbitVal v hdual α β s ell ∈ U then
            iwasawaQuotientOrbit (n := m + 1) v ell
          else ∅ := by
    ext q
    simp only [Set.mem_preimage, Set.mem_iUnion]
    have hq_mem : q ∈ ⋃ ell : Fin (m + 1) → ℤ, iwasawaQuotientOrbit (n := m + 1) v ell := by
      rw [hcover]; exact Set.mem_univ q
    obtain ⟨ell₀, hq₀⟩ := Set.mem_iUnion.mp hq_mem
    obtain ⟨k₀, rfl⟩ := (mem_iwasawaQuotientOrbit_iff v ell₀ q).mp hq₀
    constructor
    · intro hU
      rw [unramifiedSphericalZetaKernel_on_orbit v hdual α β s ell₀ k₀.property] at hU
      refine ⟨ell₀, ?_⟩
      rw [ite_eq_left_iff.mpr fun h => (h hU).elim]
      exact hq₀
    · rintro ⟨ell, hq_ell⟩
      by_cases hval : unramifiedSphericalOrbitVal v hdual α β s ell ∈ U
      · rw [ite_eq_left_iff.mpr fun h => (h hval).elim] at hq_ell
        obtain ⟨k, hk⟩ := (mem_iwasawaQuotientOrbit_iff v ell _).mp hq_ell
        rw [← hk, unramifiedSphericalZetaKernel_on_orbit v hdual α β s ell k.property]
        exact hval
      · rw [ite_eq_right_iff.mpr fun h => (hval h).elim] at hq_ell
        exact hq_ell.elim
  rw [hpre]
  refine MeasurableSet.iUnion fun ell => ?_
  by_cases hval : unramifiedSphericalOrbitVal v hdual α β s ell ∈ U
  · rw [ite_eq_left_iff.mpr fun h => (h hval).elim]
    exact (isOpen_iwasawaQuotientOrbit (n := m + 1) v ell).measurableSet
  · rw [ite_eq_right_iff.mpr fun h => (hval h).elim]
    exact MeasurableSet.empty

private lemma unramifiedSphericalWeightedOrbit_castShape
    {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (v : FinPlace K) (hdual : (Place.fin v).dualBall = Metric.closedBall 0 1)
    (α β : Fin (m + 1) → ℂˣ) (s : ℂ) (μ : SchurPartition (m + 1)) :
    ((v.asIdeal.absNorm : ℝ) ^ (-positiveRootOrderSum (castShape μ.val))) •
      unramifiedSphericalOrbitVal v hdual α β s (castShape μ.val) =
    casselmanShalikaEuler v α * casselmanShalikaEuler v β *
      (MvPolynomial.eval (fun i => (α i : ℂ)) (schurPolynomial μ) *
        MvPolynomial.eval (fun j => ((v.asIdeal.absNorm : ℂ) ^ (-s)) * (β j : ℂ))
          (schurPolynomial μ)) := by
  have hm : Antitone (castShape μ.val) := fun i j hij => Int.ofNat_le.mpr (μ.2 hij)
  have h0 : 0 ≤ castShape μ.val (Fin.last m) := Int.natCast_nonneg _
  let hψPos := standardGenericCharacter_isConductorZero (n := m + 1) v hdual
  let hψNeg := inv_standardGenericCharacter_isConductorZero (n := m + 1) v hdual
  unfold unramifiedSphericalOrbitVal
  rw [Complex.real_smul, ite_eq_left_iff.mpr (fun h => (h h0).elim), mul_one,
    casselmanShalika v α _ hψPos (castShape μ.val),
    casselmanShalika v β _ hψNeg (castShape μ.val),
    dite_eq_left hm, dite_eq_left hm,
    integralSchur_castShape_eq_eval_schurPolynomial α μ hm,
    integralSchur_castShape_eq_eval_schurPolynomial β μ hm]
  have hsum_cast :
      (∑ i : Fin (m + 1), castShape μ.val i) = ((∑ i : Fin (m + 1), μ.val i : ℕ) : ℤ) := by
    simp [castShape]
  rw [hsum_cast, cpow_absNorm_neg_natCast v (∑ i : Fin (m + 1), μ.val i) s,
    eval_schurPolynomial_smul μ ((v.asIdeal.absNorm : ℂ) ^ (-s)) (fun j => (β j : ℂ))]
  have hth_cancel := torusHalf_sq_mul_inv_zpow v (castShape μ.val)
  calc (((v.asIdeal.absNorm : ℝ) ^ (-positiveRootOrderSum (castShape μ.val)) : ℝ) : ℂ) *
          (torusHalf v (castShape μ.val) * casselmanShalikaEuler v α *
            MvPolynomial.eval (fun i => (α i : ℂ)) (schurPolynomial μ) *
          (torusHalf v (castShape μ.val) * casselmanShalikaEuler v β *
            MvPolynomial.eval (fun i => (β i : ℂ)) (schurPolynomial μ)) *
          ((v.asIdeal.absNorm : ℂ) ^ (-s)) ^ ∑ i : Fin (m + 1), μ.val i)
      = ((((v.asIdeal.absNorm : ℝ) ^ (-positiveRootOrderSum (castShape μ.val)) : ℝ) : ℂ) *
          (torusHalf v (castShape μ.val)) ^ 2) *
        (casselmanShalikaEuler v α * casselmanShalikaEuler v β *
          (MvPolynomial.eval (fun i => (α i : ℂ)) (schurPolynomial μ) *
            (((v.asIdeal.absNorm : ℂ) ^ (-s)) ^ (∑ i : Fin (m + 1), μ.val i) *
              MvPolynomial.eval (fun j => (β j : ℂ)) (schurPolynomial μ)))) := by ring
    _ = casselmanShalikaEuler v α * casselmanShalikaEuler v β *
          (MvPolynomial.eval (fun i => (α i : ℂ)) (schurPolynomial μ) *
            (((v.asIdeal.absNorm : ℂ) ^ (-s)) ^ (∑ i : Fin (m + 1), μ.val i) *
              MvPolynomial.eval (fun j => (β j : ℂ)) (schurPolynomial μ))) := by
        rw [hth_cancel, one_mul]

/-- **All-Rank Unramified Spherical Equal-Rank JPSS Local `L`-Factor**:
at any finite place `v` of a number field `K` where `(Place.fin v).dualBall = Metric.closedBall 0 1`
(which holds for all but finitely many `v` by `Place.eventually_dualBall`), and for any inducing
parameters `α, β : Fin (m + 1) → ℂˣ` (`m : ℕ`), the genuine equal-rank Rankin–Selberg quotient
integral `equalRankZeta` on `LeftUnipotentQuotient (m + 1) v` against the unit-cube row indicator
`basicVec (Fin (m + 1)) v` converges absolutely whenever
`∀ i j, ‖(α i : ℂ) * (β j : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s)‖ < 1` and evaluates to
`casselmanShalikaEuler v α * casselmanShalikaEuler v β * (((ofInducingValues α).tensor (ofInducingValues β)).eulerDen v s)⁻¹`. -/
theorem unramified_spherical_equalRankZeta_eq_inv_eulerDen
    {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (v : FinPlace K) (hdual : (Place.fin v).dualBall = Metric.closedBall 0 1)
    (α β : Fin (m + 1) → ℂˣ) (s : ℂ)
    (hconv : ∀ i j : Fin (m + 1),
      ‖(α i : ℂ) * (β j : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s)‖ < 1) :
    let ψPos := StandardCharacter.standardGenericCharacter (n := m + 1) v
    let ψNeg := (StandardCharacter.standardGenericCharacter (n := m + 1) v)⁻¹
    let hψPos := standardGenericCharacter_isConductorZero (n := m + 1) v hdual
    let hψNeg := inv_standardGenericCharacter_isConductorZero (n := m + 1) v hdual
    Integrable
      (equalRankZetaKernel v
        (unramifiedPrincipalSeries v α) (whittakerFunctional v α ψPos hψPos.smoothGeneric)
        (unramifiedPrincipalSeries v β) (whittakerFunctional v β ψNeg hψNeg.smoothGeneric)
        (normalizedSphericalVector v α).val (normalizedSphericalVector v β).val
        (basicVec (Fin (m + 1)) v) s)
      (leftUnipotentQuotientMeasure (m + 1) v) ∧
    equalRankZeta v
        (unramifiedPrincipalSeries v α) (whittakerFunctional v α ψPos hψPos.smoothGeneric)
        (unramifiedPrincipalSeries v β) (whittakerFunctional v β ψNeg hψNeg.smoothGeneric)
        (leftUnipotentQuotientMeasure (m + 1) v)
        (normalizedSphericalVector v α).val (normalizedSphericalVector v β).val
        (basicVec (Fin (m + 1)) v) s =
      casselmanShalikaEuler v α * casselmanShalikaEuler v β *
        (((SatakeParameter.ofInducingValues α).tensor
          (SatakeParameter.ofInducingValues β)).eulerDen v s)⁻¹ := by
  change Integrable (unramifiedSphericalZetaKernel v hdual α β s)
      (leftUnipotentQuotientMeasure (m + 1) v) ∧
    (∫ q, unramifiedSphericalZetaKernel v hdual α β s q
      ∂leftUnipotentQuotientMeasure (m + 1) v) = _
  have hker_meas : Measurable (unramifiedSphericalZetaKernel v hdual α β s) :=
    measurable_unramifiedSphericalZetaKernel v hdual α β s
  let q_s : ℂ := (v.asIdeal.absNorm : ℂ) ^ (-s)
  let x_val : Fin (m + 1) → ℂ := fun i => (α i : ℂ)
  let y_val : Fin (m + 1) → ℂ := fun j => q_s * (β j : ℂ)
  have hxy_lt1 : ∀ i j : Fin (m + 1), ‖x_val i * y_val j‖ < 1 := by
    intro i j
    have heq : x_val i * y_val j = (α i : ℂ) * (β j : ℂ) * q_s := by
      dsimp only [x_val, y_val]; ring
    rw [heq]
    exact hconv i j
  obtain ⟨hschur_norm_summ, hschur_hasSum⟩ :=
    hasSum_schurPolynomial_mul_eq_inv_prod x_val y_val hxy_lt1
  let weightedOrbit : (Fin (m + 1) → ℤ) → ℂ := fun ell =>
    ((v.asIdeal.absNorm : ℝ) ^ (-positiveRootOrderSum ell)) •
      unramifiedSphericalOrbitVal v hdual α β s ell
  let schurTerm : SchurPartition (m + 1) → ℂ := fun μ =>
    casselmanShalikaEuler v α * casselmanShalikaEuler v β *
      (MvPolynomial.eval x_val (schurPolynomial μ) *
        MvPolynomial.eval y_val (schurPolynomial μ))
  have hcastShape_inj : Function.Injective
      (fun μ : SchurPartition (m + 1) => castShape μ.val) := by
    intro μ₁ μ₂ hEq
    apply Subtype.ext
    funext i
    exact Int.ofNat.inj (congrFun hEq i)
  have hweighted_castShape : ∀ μ : SchurPartition (m + 1),
      weightedOrbit (castShape μ.val) = schurTerm μ :=
    unramifiedSphericalWeightedOrbit_castShape v hdual α β s
  have hweighted_outside : ∀ ell : Fin (m + 1) → ℤ,
      (¬ ∃ μ : SchurPartition (m + 1), castShape μ.val = ell) →
        weightedOrbit ell = 0 := by
    intro ell hnot
    dsimp only [weightedOrbit, unramifiedSphericalOrbitVal]
    by_cases hm : Antitone ell
    · by_cases h0 : 0 ≤ ell (Fin.last m)
      · exfalso
        apply hnot
        let μ : SchurPartition (m + 1) :=
          ⟨fun i => (ell i).toNat, fun i j hij => Int.toNat_le_toNat (hm hij)⟩
        refine ⟨μ, funext fun i => ?_⟩
        have hle : 0 ≤ ell i := h0.trans (hm (Fin.le_last i))
        exact Int.toNat_of_nonneg hle
      · simp [h0]
    · rw [casselmanShalika v α _
        (standardGenericCharacter_isConductorZero (n := m + 1) v hdual) ell,
        dite_eq_right hm]
      simp
  have hK_meas : MeasurableSet
      (finitePlaceIntegralSubgroup (m + 1) v : Set (FinitePlaceGL (m + 1) v)) :=
    (finitePlaceIntegralSubgroup_isOpen (m + 1) v).measurableSet
  have hK_vol :
      finitePlaceSphericalHaar (m + 1) v
        (finitePlaceIntegralSubgroup (m + 1) v : Set (FinitePlaceGL (m + 1) v)) = 1 :=
    finitePlaceSphericalHaar_unitMass v
  have hschurTerm_norm_summ : Summable (fun μ : SchurPartition (m + 1) => ‖schurTerm μ‖) := by
    have heq_n : (fun μ : SchurPartition (m + 1) => ‖schurTerm μ‖) =
        fun μ => ‖casselmanShalikaEuler v α * casselmanShalikaEuler v β‖ *
          ‖MvPolynomial.eval x_val (schurPolynomial μ) *
            MvPolynomial.eval y_val (schurPolynomial μ)‖ := by
      funext μ; dsimp only [schurTerm]; exact norm_mul _ _
    rw [heq_n]
    exact hschur_norm_summ.mul_left _
  have hweighted_norm_summ : Summable (fun ell : Fin (m + 1) → ℤ => ‖weightedOrbit ell‖) := by
    have hinj_norm :
        ∀ ell ∉ Set.range (fun μ : SchurPartition (m + 1) => castShape μ.val),
          ‖weightedOrbit ell‖ = 0 := by
      intro ell hnot
      rw [hweighted_outside ell hnot, norm_zero]
    rw [← Function.Injective.summable_iff hcastShape_inj hinj_norm]
    simpa only [Function.comp_def, hweighted_castShape] using hschurTerm_norm_summ
  have hint_ker :
      Integrable (unramifiedSphericalZetaKernel v hdual α β s)
        (leftUnipotentQuotientMeasure (m + 1) v) := by
    refine ⟨hker_meas.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    rw [lintegral_leftUnipotentQuotient_iwasawa_arithmetic v hker_meas.enorm]
    have hq_pos : 0 < (v.asIdeal.absNorm : ℝ) := by
      exact_mod_cast Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)
    have hterm_enorm : ∀ ell : Fin (m + 1) → ℤ,
        ENNReal.ofReal ((v.asIdeal.absNorm : ℝ) ^ (-positiveRootOrderSum ell)) *
          (∫⁻ k in (finitePlaceIntegralSubgroup (m + 1) v : Set (FinitePlaceGL (m + 1) v)),
            ‖unramifiedSphericalZetaKernel v hdual α β s
              (leftUnipotentProjection v (iwasawaDiagonal v ell * k))‖ₑ
              ∂finitePlaceSphericalHaar (m + 1) v) =
        ENNReal.ofReal ‖weightedOrbit ell‖ := by
      intro ell
      have hcongr :
          (∫⁻ k in (finitePlaceIntegralSubgroup (m + 1) v : Set (FinitePlaceGL (m + 1) v)),
            ‖unramifiedSphericalZetaKernel v hdual α β s
              (leftUnipotentProjection v (iwasawaDiagonal v ell * k))‖ₑ
              ∂finitePlaceSphericalHaar (m + 1) v) =
          ‖unramifiedSphericalOrbitVal v hdual α β s ell‖ₑ := by
        rw [setLIntegral_congr_fun hK_meas
            (fun k hk => congrArg (‖·‖ₑ)
              (unramifiedSphericalZetaKernel_on_orbit v hdual α β s ell hk)),
          lintegral_const, Measure.restrict_apply_univ, hK_vol, mul_one]
      rw [hcongr]
      have hw_nn : 0 ≤ (v.asIdeal.absNorm : ℝ) ^ (-positiveRootOrderSum ell) :=
        (zpow_pos hq_pos _).le
      have hnorm_w :
          ‖weightedOrbit ell‖ =
            ((v.asIdeal.absNorm : ℝ) ^ (-positiveRootOrderSum ell)) *
              ‖unramifiedSphericalOrbitVal v hdual α β s ell‖ := by
        dsimp only [weightedOrbit]
        rw [norm_smul, Real.norm_of_nonneg hw_nn]
      rw [hnorm_w, ENNReal.ofReal_mul hw_nn, ← ofReal_norm]
    simp_rw [hterm_enorm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hweighted_norm_summ]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint_ker, ?_⟩
  have hiw_hasSum :=
    hasSum_integral_leftUnipotentQuotient_iwasawa_arithmetic v hker_meas hint_ker
  have horbit_avg : ∀ ell : Fin (m + 1) → ℤ,
      ((v.asIdeal.absNorm : ℝ) ^ (-positiveRootOrderSum ell)) •
        (∫ k in (finitePlaceIntegralSubgroup (m + 1) v : Set (FinitePlaceGL (m + 1) v)),
          unramifiedSphericalZetaKernel v hdual α β s
            (leftUnipotentProjection v (iwasawaDiagonal v ell * k))
            ∂finitePlaceSphericalHaar (m + 1) v) =
      weightedOrbit ell := by
    intro ell
    congr 1
    rw [setIntegral_congr_fun hK_meas
        (fun k hk => unramifiedSphericalZetaKernel_on_orbit v hdual α β s ell hk),
      setIntegral_const, measureReal_def, hK_vol, ENNReal.toReal_one, one_smul]
  simp_rw [horbit_avg] at hiw_hasSum
  have hschur_sum :
      HasSum schurTerm
        (casselmanShalikaEuler v α * casselmanShalikaEuler v β *
          ∏ i : Fin (m + 1), ∏ j : Fin (m + 1), (1 - x_val i * y_val j)⁻¹) :=
    hschur_hasSum.mul_left (casselmanShalikaEuler v α * casselmanShalikaEuler v β)
  have hweighted_hasSum :
      HasSum weightedOrbit
        (casselmanShalikaEuler v α * casselmanShalikaEuler v β *
          ∏ i : Fin (m + 1), ∏ j : Fin (m + 1), (1 - x_val i * y_val j)⁻¹) := by
    have hinj_zero :
        ∀ ell ∉ Set.range (fun μ : SchurPartition (m + 1) => castShape μ.val),
          weightedOrbit ell = 0 := fun ell hnot => hweighted_outside ell hnot
    rw [← Function.Injective.hasSum_iff hcastShape_inj hinj_zero]
    simpa only [Function.comp_def, hweighted_castShape] using hschur_sum
  have hint_eq :
      (∫ q, unramifiedSphericalZetaKernel v hdual α β s q
        ∂leftUnipotentQuotientMeasure (m + 1) v) =
        casselmanShalikaEuler v α * casselmanShalikaEuler v β *
          ∏ i : Fin (m + 1), ∏ j : Fin (m + 1), (1 - x_val i * y_val j)⁻¹ :=
    hiw_hasSum.unique hweighted_hasSum
  have hprod_inv :
      (∏ i : Fin (m + 1), ∏ j : Fin (m + 1), (1 - x_val i * y_val j)⁻¹) =
        (∏ i : Fin (m + 1), ∏ j : Fin (m + 1),
          (1 - (α i : ℂ) * (β j : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s)))⁻¹ := by
    simp only [Finset.prod_inv_distrib]
    refine congrArg (Inv.inv : ℂ → ℂ)
      (Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_)
    dsimp only [x_val, y_val, q_s]
    ring
  rw [hint_eq, eulerDen_tensor_ofInducingValues v α β s, hprod_inv]

/-- **Identity-Normalized Unramified Spherical Equal-Rank JPSS Local `L`-Factor for Unordered
Satake Parameters**:
for any unordered `A, B : SatakeParameter (m + 1)` and any finite place `v` with
`(Place.fin v).dualBall = Metric.closedBall 0 1`, norm-sorted inducing tuples `α, β` provide
identity-normalized spherical Whittaker functionals (`l₀ w₀ = 1`, `m₀ z₀ = 1`) whose genuine
equal-rank quotient zeta integral against `basicVec (Fin (m + 1)) v` converges absolutely on
`∀ a ∈ A.eigenvalues, ∀ b ∈ B.eigenvalues, ‖(a : ℂ) * (b : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s)‖ < 1`
and equals `((A.tensor B).eulerDen v s)⁻¹` unconditionally (with zero Ramanujan or
distinct-eigenvalue assumption). -/
theorem exists_normalized_unramified_spherical_equalRankZeta_eq_inv_eulerDen
    {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (v : FinPlace K) (hdual : (Place.fin v).dualBall = Metric.closedBall 0 1)
    (A B : SatakeParameter (m + 1)) :
    ∃ (α β : Fin (m + 1) → ℂˣ)
      (l₀ : UnramifiedPrincipalSeriesSpace v α →ₗ[ℂ] ℂ)
      (m₀ : UnramifiedPrincipalSeriesSpace v β →ₗ[ℂ] ℂ),
      SatakeParameter.ofInducingValues α = A ∧
      SatakeParameter.ofInducingValues β = B ∧
      l₀ (normalizedSphericalVector v α).val = 1 ∧
      m₀ (normalizedSphericalVector v β).val = 1 ∧
      (∀ (u : Gn.N (m + 1) (Place.fin v).Completion) w,
        l₀ (unramifiedPrincipalSeries v α u.val w) =
          (upperUnipotentWhittakerCharacter v (m + 1) u).val * l₀ w) ∧
      (∀ (u : Gn.N (m + 1) (Place.fin v).Completion) z,
        m₀ (unramifiedPrincipalSeries v β u.val z) =
          ((upperUnipotentWhittakerCharacter v (m + 1) u)⁻¹).val * m₀ z) ∧
      ∀ s : ℂ,
        (∀ a ∈ A.eigenvalues, ∀ b ∈ B.eigenvalues,
          ‖(a : ℂ) * (b : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s)‖ < 1) →
        Integrable
          (equalRankZetaKernel v
            (unramifiedPrincipalSeries v α) l₀
            (unramifiedPrincipalSeries v β) m₀
            (normalizedSphericalVector v α).val (normalizedSphericalVector v β).val
            (basicVec (Fin (m + 1)) v) s)
          (leftUnipotentQuotientMeasure (m + 1) v) ∧
        equalRankZeta v
            (unramifiedPrincipalSeries v α) l₀
            (unramifiedPrincipalSeries v β) m₀
            (leftUnipotentQuotientMeasure (m + 1) v)
            (normalizedSphericalVector v α).val (normalizedSphericalVector v β).val
            (basicVec (Fin (m + 1)) v) s =
          ((A.tensor B).eulerDen v s)⁻¹ := by
  obtain ⟨α, hα_mono, hα_eq⟩ := exists_monotone_norm_inducingValues A
  obtain ⟨β, hβ_mono, hβ_eq⟩ := exists_monotone_norm_inducingValues B
  let ψPos := StandardCharacter.standardGenericCharacter (n := m + 1) v
  let ψNeg := (StandardCharacter.standardGenericCharacter (n := m + 1) v)⁻¹
  let hψPos := standardGenericCharacter_isConductorZero (n := m + 1) v hdual
  let hψNeg := inv_standardGenericCharacter_isConductorZero (n := m + 1) v hdual
  have hcsα_ne : casselmanShalikaEuler v α ≠ 0 :=
    casselmanShalikaEuler_ne_zero_of_monotone_norm v α hα_mono
  have hcsβ_ne : casselmanShalikaEuler v β ≠ 0 :=
    casselmanShalikaEuler_ne_zero_of_monotone_norm v β hβ_mono
  let l := whittakerFunctional v α ψPos hψPos.smoothGeneric
  let m_func := whittakerFunctional v β ψNeg hψNeg.smoothGeneric
  let l₀ : UnramifiedPrincipalSeriesSpace v α →ₗ[ℂ] ℂ :=
    (casselmanShalikaEuler v α)⁻¹ • l
  let m₀ : UnramifiedPrincipalSeriesSpace v β →ₗ[ℂ] ℂ :=
    (casselmanShalikaEuler v β)⁻¹ • m_func
  let ι_N := Subgroup.inclusion
    (Whittaker.Exhaustion.longestInversion_eq_upperUnipotent
      (F := (Place.fin v).Completion) (n := m + 1)).ge
  refine ⟨α, β, l₀, m₀, hα_eq, hβ_eq, ?_, ?_, ?_, ?_, ?_⟩
  · change (casselmanShalikaEuler v α)⁻¹ * l (normalizedSphericalVector v α).val = 1
    have hl1 : l (normalizedSphericalVector v α).val = casselmanShalikaEuler v α := by
      have h1 := sphericalWhittaker_at_one v α ψPos hψPos
      unfold sphericalWhittaker at h1
      rwa [map_one, Module.End.one_apply] at h1
    rw [hl1, inv_mul_cancel₀ hcsα_ne]
  · change (casselmanShalikaEuler v β)⁻¹ * m_func (normalizedSphericalVector v β).val = 1
    have hm1 : m_func (normalizedSphericalVector v β).val = casselmanShalikaEuler v β := by
      have h1 := sphericalWhittaker_at_one v β ψNeg hψNeg
      unfold sphericalWhittaker at h1
      rwa [map_one, Module.End.one_apply] at h1
    rw [hm1, inv_mul_cancel₀ hcsβ_ne]
  · intro u w
    have hcov : l (unramifiedPrincipalSeries v α u.val w) =
        (upperUnipotentWhittakerCharacter v (m + 1) u).val * l w :=
      whittakerFunctional_covariant v α ψPos hψPos.smoothGeneric (ι_N u) w
    change (casselmanShalikaEuler v α)⁻¹ * l (unramifiedPrincipalSeries v α u.val w) =
      (upperUnipotentWhittakerCharacter v (m + 1) u).val *
        ((casselmanShalikaEuler v α)⁻¹ * l w)
    rw [hcov]
    ring
  · intro u z
    have hcov : m_func (unramifiedPrincipalSeries v β u.val z) =
        ((upperUnipotentWhittakerCharacter v (m + 1) u)⁻¹).val * m_func z :=
      whittakerFunctional_covariant v β ψNeg hψNeg.smoothGeneric (ι_N u) z
    change (casselmanShalikaEuler v β)⁻¹ * m_func (unramifiedPrincipalSeries v β u.val z) =
      ((upperUnipotentWhittakerCharacter v (m + 1) u)⁻¹).val *
        ((casselmanShalikaEuler v β)⁻¹ * m_func z)
    rw [hcov]
    ring
  · intro s hconvAB
    have hα_mem : ∀ i : Fin (m + 1), α i ∈ A.eigenvalues := by
      intro i
      rw [← hα_eq]
      exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)
    have hβ_mem : ∀ j : Fin (m + 1), β j ∈ B.eigenvalues := by
      intro j
      rw [← hβ_eq]
      exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨j, rfl⟩)
    have hconv : ∀ i j : Fin (m + 1),
        ‖(α i : ℂ) * (β j : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s)‖ < 1 :=
      fun i j => hconvAB (α i) (hα_mem i) (β j) (hβ_mem j)
    obtain ⟨hint_raw, hval_raw⟩ :=
      unramified_spherical_equalRankZeta_eq_inv_eulerDen v hdual α β s hconv
    have hker_scale :
        equalRankZetaKernel v
          (unramifiedPrincipalSeries v α) l₀
          (unramifiedPrincipalSeries v β) m₀
          (normalizedSphericalVector v α).val (normalizedSphericalVector v β).val
          (basicVec (Fin (m + 1)) v) s =
        fun q =>
          ((casselmanShalikaEuler v α)⁻¹ * (casselmanShalikaEuler v β)⁻¹) *
            equalRankZetaKernel v
              (unramifiedPrincipalSeries v α) l
              (unramifiedPrincipalSeries v β) m_func
              (normalizedSphericalVector v α).val (normalizedSphericalVector v β).val
              (basicVec (Fin (m + 1)) v) s q := by
      funext q
      dsimp only [equalRankZetaKernel, l₀, m₀, LinearMap.smul_apply, smul_eq_mul]
      ring
    rw [hker_scale]
    refine ⟨hint_raw.const_mul _, ?_⟩
    unfold equalRankZeta
    rw [hker_scale, integral_const_mul]
    change ((casselmanShalikaEuler v α)⁻¹ * (casselmanShalikaEuler v β)⁻¹) *
      equalRankZeta v
        (unramifiedPrincipalSeries v α) l
        (unramifiedPrincipalSeries v β) m_func
        (leftUnipotentQuotientMeasure (m + 1) v)
        (normalizedSphericalVector v α).val (normalizedSphericalVector v β).val
        (basicVec (Fin (m + 1)) v) s = _
    rw [hval_raw, hα_eq, hβ_eq]
    calc ((casselmanShalikaEuler v α)⁻¹ * (casselmanShalikaEuler v β)⁻¹) *
            (casselmanShalikaEuler v α * casselmanShalikaEuler v β *
              ((A.tensor B).eulerDen v s)⁻¹)
        = ((casselmanShalikaEuler v α)⁻¹ * casselmanShalikaEuler v α) *
            ((casselmanShalikaEuler v β)⁻¹ * casselmanShalikaEuler v β) *
            ((A.tensor B).eulerDen v s)⁻¹ := by ring
      _ = ((A.tensor B).eulerDen v s)⁻¹ := by
          rw [inv_mul_cancel₀ hcsα_ne, inv_mul_cancel₀ hcsβ_ne, one_mul, one_mul]

end UnramifiedSphericalEqualRankJPSS

end TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
