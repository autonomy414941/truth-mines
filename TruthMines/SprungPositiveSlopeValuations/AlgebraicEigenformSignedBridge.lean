module

public import TruthMines.SprungChromaticConjectures.CuspFormSignedExistence
public import TruthMines.SprungPositiveSlopeValuations.CriticalSlopeFiniteInvariant

/-!
# Algebraic-Integer Hecke Eigenform Period Lifting, All-Units Tame-Character Projection,
  and Closed-Form Cyclotomic Valuation Bridge on `CuspForm (Gamma0 N) 2`

Bridges Mathlib's weight-2 cusp form space `CuspForm (CongruenceSubgroup.Gamma0 N) 2` with
arbitrary algebraic-integer Hecke `T_p`-eigenvalue `a_p : ℂ` (`IsIntegral ℤ a_p`), arbitrary
tame Dirichlet character `η : (ZMod (p ^ canonicalC p))ˣ →* ℂˣ`, and arbitrary finite positive
slope `0 < v_p(ι a_p) < ∞` (`ι a_p ≠ 0`, `‖ι a_p‖ < 1`) directly to the closed-form asymptotic
cyclotomic valuation theorem `ClosedFormAsymptoticValuation.closedForm_valuation_of_isCompact_coeffs`
(`0 sorry`):

1. **`PositiveSlopeRecovery`**: Extends integral reciprocal-system recovery and bounded-interpolant
   uniqueness from `p`-divisible integer traces `(p : O p) ∣ a` to **all** positive-slope elements
   `a : O p` with `‖inc p a‖ < 1` via upper-triangularization along the Frobenius roots of
   `Y^2 - a Y + p = 0` in `ℂ_[p]`.
2. **`CompactAlgebraicIntegerLift`**: Constructs for any `IsIntegral ℤ a_p` and `ι : ℂ →+* ℂ_[p]`
   a compact `ℤ_[p]`-subring `R_sub ⊆ O p` containing `ι(ℤ[a_p])`, decomposes any finite-rank
   `ℤ`-spanned `T_p`-distribution table over `ℚ(a_p)` with cleared denominators in `ℤ[a_p]`, lifts
   each coordinate distribution via `SignedReciprocity.lift_exists` over `R_sub⟦X⟧`, and proves
   that all coefficients of the unique bounded signed pair `V ∈ ℂ_[p]⟦X⟧²` lie in a compact period
   subset `Λ_per ⊂ ℂ_[p]`.
3. **`StepMatrixToCuspSignedBridge`**: Identifies `(CuspSigned.product p a V (n + 1)).1` at every
   primitive `p^{n+1}`-th root `z = ι(e(u / p^{n+1}))` with
   `UniformValuation.P a 1 z n (coeff · (-V.1)) (coeff · (-V.2))`.
4. **`AlgebraicEigenformPositiveSlope`**: Establishes for **every** prime `p ≥ 2` the multiplicative
   tame section `tameSection p n : (ZMod (p ^ canonicalC p))ˣ →* (ZMod (p ^ (canonicalC p + n)))ˣ`
   and all-units bijection `tameCoordEquiv p n`, defines the tame-projected modular-symbol table
   `tameCuspTable p N f w η` and multiplicative Dirichlet character `fullTwistChar p η m u_idx`
   summing over **all** units `(ZMod (p ^ (canonicalC p + m)))ˣ` (Sprung 2017, Example 2.9 &
   Theorem 8.5), proves its finite `ℤ`-span and `T_p` distribution relation, discharges the
   nonzero-twist premise unconditionally for `p ∈ {2, 3}`, and connects directly to
   `closedFormPairVal` on `(coeff · V.1, coeff · V.2)`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.SprungPositiveSlopeValuations

open PowerSeries Matrix Filter Topology
open scoped PowerSeries.WithPiTopology BigOperators
open TruthMines.SprungChromaticConjectures
open TruthMines.SprungChromaticConjectures.SignedReciprocity
open TruthMines.SprungChromaticConjectures.BoundedKernel
open TruthMines.SprungChromaticConjectures.PeriodLift
open TruthMines.SprungChromaticConjectures.CuspSigned

/-! ## Section 1: Positive-Slope Recovery and Uniqueness -/

namespace PositiveSlopeRecovery

variable {p : ℕ} [Fact p.Prime]

lemma norm_p_eq_inv (p : ℕ) [Fact p.Prime] : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ :=
  TruthMines.SprungChromaticConjectures.padicComplex_norm_p p

lemma norm_p_lt_one (p : ℕ) [Fact p.Prime] : ‖(p : ℂ_[p])‖ < 1 := by
  rw [norm_p_eq_inv p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

/-- For any `a' : ℂ_[p]` with `‖a'‖ < 1`, the Frobenius polynomial `Y^2 - a' Y + p` splits in `ℂ_[p]`
with two roots `α, β` satisfying `α + β = a'`, `α * β = p`, `α ≠ 0`, `β ≠ 0`, `‖α‖ < 1`, `‖β‖ < 1`. -/
lemma exists_frobenius_roots_lt_one {a' : ℂ_[p]} (ha_lt : ‖a'‖ < 1) :
    ∃ α β : ℂ_[p], α + β = a' ∧ α * β = (p : ℂ_[p]) ∧
      α ≠ 0 ∧ β ≠ 0 ∧ ‖α‖ < 1 ∧ ‖β‖ < 1 := by
  have hp : p.Prime := Fact.out
  have hp_ne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  let P : Polynomial ℂ_[p] :=
    Polynomial.X ^ 2 - Polynomial.C a' * Polynomial.X + Polynomial.C (p : ℂ_[p])
  have hdeg : P.degree ≠ 0 := by
    intro hd
    have hn : P.natDegree = 0 := by rw [Polynomial.natDegree, hd]; rfl
    have hev : Polynomial.eval 0 P = Polynomial.eval 1 P := by
      conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hn, Polynomial.eval_C]
      conv_rhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hn, Polynomial.eval_C]
    have h0 : Polynomial.eval 0 P = (p : ℂ_[p]) := by simp [P]
    have h1 : Polynomial.eval 1 P = 1 - a' + (p : ℂ_[p]) := by simp [P]
    rw [h0, h1] at hev
    have ha1 : a' = 1 := by linear_combination hev
    rw [ha1, norm_one] at ha_lt
    exact lt_irrefl 1 ha_lt
  obtain ⟨α, hα_root⟩ := IsAlgClosed.exists_root P hdeg
  have hα_eq : α ^ 2 - a' * α + (p : ℂ_[p]) = 0 := by
    simpa [Polynomial.IsRoot.def, P] using hα_root
  let β : ℂ_[p] := a' - α
  have hsum : α + β = a' := by simp [β]
  have hprod : α * β = (p : ℂ_[p]) := by
    dsimp [β]; linear_combination -hα_eq
  have hα_ne : α ≠ 0 := fun h0 ↦ hp_ne (by rw [← hprod, h0, zero_mul])
  have hβ_ne : β ≠ 0 := fun h0 ↦ hp_ne (by rw [← hprod, h0, mul_zero])
  have hnorm_lt : ∀ {x y : ℂ_[p]}, x + y = a' → x * y = (p : ℂ_[p]) → ‖x‖ < 1 := by
    intro x y hs hxy
    by_contra! hx_ge
    have hx_pos : 0 < ‖x‖ := zero_lt_one.trans_le hx_ge
    have hy_lt : ‖y‖ < ‖x‖ := by
      have hmul : ‖x‖ * ‖y‖ = ‖(p : ℂ_[p])‖ := by rw [← norm_mul, hxy]
      have hy_eq : ‖y‖ = ‖(p : ℂ_[p])‖ / ‖x‖ := (eq_div_iff hx_pos.ne').mpr (by linarith)
      rw [hy_eq]
      calc ‖(p : ℂ_[p])‖ / ‖x‖
          ≤ ‖(p : ℂ_[p])‖ / 1 := div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hx_ge
        _ = ‖(p : ℂ_[p])‖ := div_one _
        _ < 1 := norm_p_lt_one p
        _ ≤ ‖x‖ := hx_ge
    have hdom : ‖x + y‖ = ‖x‖ := by
      rw [add_comm]
      exact RootValues.dominant hy_lt
    rw [hs] at hdom
    linarith
  exact ⟨α, β, hsum, hprod, hα_ne, hβ_ne,
    hnorm_lt hsum hprod, hnorm_lt (by rw [add_comm]; exact hsum) (by rw [mul_comm]; exact hprod)⟩

/-- Positive-slope replacement for `SignedReciprocity.recover` over `O p`: holds for **every**
`a : O p` with `‖inc p a‖ < 1` (arbitrary fractional positive slope `0 < v_p(a) ≤ ∞`). -/
lemma recover_of_norm_lt_one {a : O p} (ha_lt : ‖inc p a‖ < 1)
    (u : ℕ → O p × O p) (hu : ∀ n, u (n + 1) = base (p : O p) a (u n))
    (hd : ∀ n, Both ((p : O p) ^ n) (u n)) : u 0 = 0 := by
  obtain ⟨α, β, hsum, hprod, hα_ne, hβ_ne, hα_lt, hβ_lt⟩ := exists_frobenius_roots_lt_one ha_lt
  let x : ℕ → ℂ_[p] := fun n ↦ inc p (u n).1
  let y : ℕ → ℂ_[p] := fun n ↦ inc p (u n).2
  have hstep : ∀ n, x (n + 1) = inc p a * x n - (p : ℂ_[p]) * y n ∧ y (n + 1) = x n := by
    intro n
    have h1 := congrArg (fun q : O p × O p ↦ inc p q.1) (hu n)
    have h2 := congrArg (fun q : O p × O p ↦ inc p q.2) (hu n)
    dsimp [x, y] at h1 h2 ⊢
    rw [h1, h2]
    simp [base]
  have hbound : ∀ n, ‖x n‖ ≤ (‖α‖ * ‖β‖) ^ n ∧ ‖y n‖ ≤ (‖α‖ * ‖β‖) ^ n := by
    intro n
    have hp_ab : ‖(p : ℂ_[p])‖ = ‖α‖ * ‖β‖ := by rw [← hprod, norm_mul]
    obtain ⟨⟨z1, hz1⟩, ⟨z2, hz2⟩⟩ := hd n
    have hx1 : x n = (p : ℂ_[p]) ^ n * inc p z1 := by
      dsimp [x]; rw [hz1, map_mul, map_pow, map_natCast]
    have hy1 : y n = (p : ℂ_[p]) ^ n * inc p z2 := by
      dsimp [y]; rw [hz2, map_mul, map_pow, map_natCast]
    constructor
    · rw [hx1, norm_mul, norm_pow, hp_ab]
      exact mul_le_of_le_one_right (by positivity) (inc_bound z1)
    · rw [hy1, norm_mul, norm_pow, hp_ab]
      exact mul_le_of_le_one_right (by positivity) (inc_bound z2)
  let w : ℕ → ℂ_[p] := fun n ↦ x n - β * y n
  have hw_pow : ∀ n, w n = α ^ n * w 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        dsimp [w]
        rw [(hstep n).1, (hstep n).2, ← hsum, ← hprod]
        calc (α + β) * x n - α * β * y n - β * x n
            = α * w n := by dsimp [w]; ring
          _ = α * (α ^ n * w 0) := by rw [ih]
          _ = α ^ (n + 1) * w 0 := by rw [pow_succ']; ring
  have hw0 : w 0 = 0 := by
    rw [← norm_le_zero_iff]
    apply ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg β) hβ_lt)
    intro n
    have hαn_pos : 0 < ‖α‖ ^ n := pow_pos (norm_pos_iff.mpr hα_ne) n
    apply le_of_mul_le_mul_left _ hαn_pos
    calc ‖α‖ ^ n * ‖w 0‖
        = ‖α ^ n * w 0‖ := by rw [norm_mul, norm_pow]
      _ = ‖w n‖ := by rw [← hw_pow n]
      _ ≤ max ‖x n‖ ‖β * y n‖ := by
          dsimp [w]; rw [sub_eq_add_neg]
          simpa using IsUltrametricDist.norm_add_le_max (x n) (-(β * y n))
      _ ≤ (‖α‖ * ‖β‖) ^ n := by
          refine max_le (hbound n).1 ?_
          rw [norm_mul]
          calc ‖β‖ * ‖y n‖ ≤ 1 * (‖α‖ * ‖β‖) ^ n :=
                mul_le_mul hβ_lt.le (hbound n).2 (norm_nonneg _) zero_le_one
            _ = (‖α‖ * ‖β‖) ^ n := one_mul _
      _ = ‖α‖ ^ n * ‖β‖ ^ n := mul_pow _ _ _
  have hxy : ∀ n, x n = β * y n := fun n ↦ sub_eq_zero.mp
    (by rw [show x n - β * y n = w n from rfl, hw_pow n, hw0, mul_zero])
  have hy_pow : ∀ n, y n = β ^ n * y 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [(hstep n).2, hxy n, ih, pow_succ']; ring
  have hy0 : y 0 = 0 := by
    rw [← norm_le_zero_iff]
    apply ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg α) hα_lt)
    intro n
    have hβn_pos : 0 < ‖β‖ ^ n := pow_pos (norm_pos_iff.mpr hβ_ne) n
    apply le_of_mul_le_mul_left _ hβn_pos
    calc ‖β‖ ^ n * ‖y 0‖
        = ‖β ^ n * y 0‖ := by rw [norm_mul, norm_pow]
      _ = ‖y n‖ := by rw [← hy_pow n]
      _ ≤ (‖α‖ * ‖β‖) ^ n := (hbound n).2
      _ = ‖β‖ ^ n * ‖α‖ ^ n := by rw [mul_pow, mul_comm]
  have hx0 : x 0 = 0 := by rw [hxy 0, hy0, mul_zero]
  exact Prod.ext (inc_inj p (by simpa [x] using hx0)) (inc_inj p (by simpa [y] using hy0))

lemma charZero_O (p : ℕ) [Fact p.Prime] : CharZero (O p) :=
  ⟨fun m n hm ↦ Nat.cast_injective (R := ℂ_[p]) (by simpa using congrArg (inc p) hm)⟩

lemma constantCoeff_eq_one_of_norm_lt_one {a : O p} (ha_lt : ‖inc p a‖ < 1)
    {u : (O p)⟦X⟧} {w : (O p)⟦X⟧ × (O p)⟦X⟧}
    (h : System p a u w) (hb : vals w ≠ 0) :
    constantCoeff u = 1 := by
  have hz := recover_of_norm_lt_one ha_lt
    (fun n ↦ (1 - constantCoeff u) • vals (walk p a w n))
    (by
      intro n
      rw [walk_zero]
      apply Prod.ext
      · simp [base]; ring
      · simp [base])
    (fun _ ↦ both_low h)
  rw [walk] at hz
  exact (sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hb)).symm

theorem homogeneous_of_norm_lt_one {a : O p} (ha_lt : ‖inc p a‖ < 1) {V : Pair p}
    (h : ∀ m, ∀ z : ℂ_[p], ∀ hz : IsPrimitiveRoot z (p ^ (m + 1)),
      evaluateO z (root_small hz.pow_eq_one) (BoundedKernel.row p a V (m + 1)) = 0) :
    V = 0 := by
  have _ : CharZero (O p) := charZero_O p
  have hR : Reflection p a 0 V := by
    intro m z hz
    rw [zero_mul, sub_zero]
    exact h m z hz
  have hS := reflect_system hR
  obtain ⟨f, g⟩ := V
  by_contra hw
  have hn : f ≠ 0 ∨ g ≠ 0 := by
    by_contra! e
    exact hw (Prod.ext e.1 e.2)
  have hp : (p : O p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  obtain ⟨_, _, _, _, _, hv, hs⟩ := strip hp hS hn
  have he := constantCoeff_eq_one_of_norm_lt_one ha_lt hs hv
  simp at he

theorem injection_of_norm_lt_one {a : O p} (ha_lt : ‖inc p a‖ < 1) {V U : Pair p}
    (h : ∀ m, ∀ z : ℂ_[p], ∀ hz : IsPrimitiveRoot z (p ^ (m + 1)),
      evaluateO z (root_small hz.pow_eq_one) (BoundedKernel.row p a V (m + 1)) =
      evaluateO z (root_small hz.pow_eq_one) (BoundedKernel.row p a U (m + 1))) : V = U := by
  apply sub_eq_zero.mp
  apply homogeneous_of_norm_lt_one ha_lt
  intro m z hz
  rw [BoundedKernel.row_sub, map_sub, h m z hz, sub_self]

end PositiveSlopeRecovery

/-! ## Section 2: Compact Algebraic-Integer Subring in `ℂ_[p]` and Denominator-Cleared Period Lifting -/

namespace CompactAlgebraicIntegerLift

variable {p : ℕ} [Fact p.Prime]

lemma isometry_includeZ (p : ℕ) [Fact p.Prime] : Isometry (includeZ p) := by
  rw [isometry_iff_dist_eq]
  intro x y
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact PadicComplex.norm_extends' p ((x - y : ℤ_[p]) : ℚ_[p])

lemma continuous_includeZ (p : ℕ) [Fact p.Prime] : Continuous (includeZ p) :=
  (isometry_includeZ p).continuous

private lemma monic_natDegree_pos_of_eval₂_eq_zero {R : Type*} [CommRing R] [Nontrivial R]
    {P : Polynomial ℤ} (hP_monic : P.Monic) {x : R}
    (hP_eval : Polynomial.eval₂ (algebraMap ℤ R) x P = 0) :
    0 < P.natDegree := by
  by_contra! hd0
  have hd_eq : P.natDegree = 0 := Nat.eq_zero_of_le_zero hd0
  have hP_C : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd_eq
  have hc0 : P.coeff 0 = 1 := by rw [← hd_eq]; exact hP_monic.coeff_natDegree
  rw [hP_C, hc0, map_one, Polynomial.eval₂_one] at hP_eval
  exact one_ne_zero hP_eval

/-- Every algebraic integer `x ∈ ℂ` (`IsIntegral ℤ x`) maps into the valuation subring `O p`
under any ring embedding `ι : ℂ →+* ℂ_[p]`. -/
lemma norm_le_one_of_isIntegral_int {x : ℂ} (hx : IsIntegral ℤ x) (ι : ℂ →+* ℂ_[p]) :
    ‖ι x‖ ≤ 1 := by
  obtain ⟨P, hP_monic, hP_eval⟩ := hx
  by_contra! hgt
  let d := P.natDegree
  let y := ι x
  have hy_pos : 0 < ‖y‖ := zero_lt_one.trans hgt
  have hd_pos : 0 < d := monic_natDegree_pos_of_eval₂_eq_zero hP_monic hP_eval
  have hy_eq : y ^ d = -∑ k ∈ Finset.range d, (P.coeff k : ℂ_[p]) * y ^ k := by
    have hmap := congrArg ι hP_eval
    rw [map_zero, Polynomial.eval₂_eq_sum_range, map_sum, Finset.sum_range_succ] at hmap
    have hlead : ι ((algebraMap ℤ ℂ) (P.coeff d) * x ^ d) = y ^ d := by
      have hcd : P.coeff d = 1 := hP_monic.coeff_natDegree
      simp [hcd, y]
    rw [hlead] at hmap
    have hsum_cast :
        (∑ k ∈ Finset.range d, ι ((algebraMap ℤ ℂ) (P.coeff k) * x ^ k)) =
          ∑ k ∈ Finset.range d, (P.coeff k : ℂ_[p]) * y ^ k := by
      refine Finset.sum_congr rfl fun k _ ↦ by simp [y]
    rw [hsum_cast] at hmap
    linear_combination hmap
  have hpow_bound : ‖y ^ d‖ ≤ ‖y‖ ^ (d - 1) := by
    rw [hy_eq, norm_neg]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [norm_mul, norm_pow]
    calc ‖(P.coeff k : ℂ_[p])‖ * ‖y‖ ^ k
        ≤ 1 * ‖y‖ ^ (d - 1) :=
          mul_le_mul (norm_intCast_le_one_ultra (K := ℂ_[p]) _)
            (pow_le_pow_right₀ hgt.le (by omega)) (by positivity) zero_le_one
      _ = ‖y‖ ^ (d - 1) := one_mul _
  rw [norm_pow] at hpow_bound
  have hstrict : ‖y‖ ^ (d - 1) < ‖y‖ ^ d :=
    pow_lt_pow_right₀ hgt (Nat.sub_lt hd_pos Nat.one_pos)
  exact not_lt_of_ge hpow_bound hstrict

/-- Compact subring of `ℂ_[p]` spanned over `ℤ_[p]` by `{1, ι a_p, ..., (ι a_p)^{d-1}}` for an
algebraic integer `a_p : ℂ` (`IsIntegral ℤ a_p`). -/
theorem exists_compact_subring_containing_adjoin
    {a_p : ℂ} (ha_int : IsIntegral ℤ a_p) (ι : ℂ →+* ℂ_[p]) :
    ∃ R_sub : Subring ℂ_[p],
      IsCompact (R_sub : Set ℂ_[p]) ∧
      (∀ z ∈ R_sub, ‖z‖ ≤ 1) ∧
      (∀ w ∈ Algebra.adjoin ℤ ({a_p} : Set ℂ), ι w ∈ R_sub) := by
  obtain ⟨P, hP_monic, hP_eval⟩ := ha_int
  let d := P.natDegree
  have hd_pos : 0 < d := monic_natDegree_pos_of_eval₂_eq_zero hP_monic hP_eval
  let y : ℂ_[p] := ι a_p
  have hy_le : ‖y‖ ≤ 1 := norm_le_one_of_isIntegral_int ⟨P, hP_monic, hP_eval⟩ ι
  let Φ : (Fin d → ℤ_[p]) → ℂ_[p] := fun u ↦ ∑ i : Fin d, includeZ p (u i) * y ^ i.1
  have hΦ_cont : Continuous Φ := by
    refine continuous_finsetSum _ fun i _ ↦ ?_
    exact ((continuous_includeZ p).comp (continuous_apply i)).mul continuous_const
  let S_set : Set ℂ_[p] := Set.range Φ
  have hS_compact : IsCompact S_set := isCompact_range hΦ_cont
  have hS_norm : ∀ z ∈ S_set, ‖z‖ ≤ 1 := by
    rintro _ ⟨u, rfl⟩
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ ↦ ?_
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (by positivity) (norm_include (u i))).trans
      (pow_le_one₀ (norm_nonneg y) hy_le)
  have h0_mem : (0 : ℂ_[p]) ∈ S_set := ⟨0, by simp [Φ]⟩
  have hadd_mem : ∀ {z₁ z₂}, z₁ ∈ S_set → z₂ ∈ S_set → z₁ + z₂ ∈ S_set := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    refine ⟨u + v, ?_⟩
    dsimp [Φ]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by simp [add_mul]
  have hneg_mem : ∀ {z}, z ∈ S_set → -z ∈ S_set := by
    rintro _ ⟨u, rfl⟩
    refine ⟨-u, ?_⟩
    dsimp [Φ]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by simp
  have hsmul_Z : ∀ (c : ℤ_[p]) {z}, z ∈ S_set → includeZ p c * z ∈ S_set := by
    rintro c _ ⟨u, rfl⟩
    refine ⟨fun i ↦ c * u i, ?_⟩
    dsimp [Φ]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, mul_assoc]
  have hsum_mem : ∀ {ι_idx : Type} (s : Finset ι_idx) (g : ι_idx → ℂ_[p]),
      (∀ i ∈ s, g i ∈ S_set) → (∑ i ∈ s, g i) ∈ S_set := by
    classical
    intro ι_idx s g hg
    induction s using Finset.induction_on with
    | empty => simpa using h0_mem
    | insert a t ha ih =>
        rw [Finset.sum_insert ha]
        exact hadd_mem (hg a (Finset.mem_insert_self a t))
          (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
  have hbasis_mem : ∀ (k : ℕ) (hk : k < d), y ^ k ∈ S_set := by
    intro k hk
    classical
    refine ⟨fun i ↦ if i.1 = k then 1 else 0, ?_⟩
    dsimp [Φ]
    rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro b _ hb
      have hne : b.1 ≠ k := fun he ↦ hb (Fin.ext he)
      simp [hne]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  have h1_mem : (1 : ℂ_[p]) ∈ S_set := by
    simpa using hbasis_mem 0 hd_pos
  have hyd_mem : y ^ d ∈ S_set := by
    have hmap := congrArg ι hP_eval
    rw [map_zero, Polynomial.eval₂_eq_sum_range, map_sum, Finset.sum_range_succ] at hmap
    have hlead : ι ((algebraMap ℤ ℂ) (P.coeff d) * a_p ^ d) = y ^ d := by
      rw [hP_monic.coeff_natDegree]; simp [y]
    rw [hlead] at hmap
    have hy_eq : y ^ d = ∑ k ∈ Finset.range d, includeZ p (-(P.coeff k : ℤ_[p])) * y ^ k := by
      have hcast :
          (∑ k ∈ Finset.range d, ι ((algebraMap ℤ ℂ) (P.coeff k) * a_p ^ k)) =
            ∑ k ∈ Finset.range d, includeZ p (P.coeff k : ℤ_[p]) * y ^ k := by
        refine Finset.sum_congr rfl fun k _ ↦ by simp [y]
      rw [hcast] at hmap
      have hneg_sum :
          (∑ k ∈ Finset.range d, includeZ p (-(P.coeff k : ℤ_[p])) * y ^ k) =
            -(∑ k ∈ Finset.range d, includeZ p (P.coeff k : ℤ_[p]) * y ^ k) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by simp
      rw [hneg_sum]
      linear_combination hmap
    rw [hy_eq]
    refine hsum_mem (Finset.range d) _ fun k hk ↦ ?_
    exact hsmul_Z _ (hbasis_mem k (Finset.mem_range.mp hk))
  have hmul_y : ∀ {z}, z ∈ S_set → y * z ∈ S_set := by
    rintro _ ⟨u, rfl⟩
    dsimp [Φ]
    rw [Finset.mul_sum]
    refine hsum_mem (Finset.univ : Finset (Fin d)) _ fun i _ ↦ ?_
    rw [mul_left_comm, ← pow_succ']
    refine hsmul_Z (u i) ?_
    by_cases hlt : i.1 + 1 < d
    · exact hbasis_mem (i.1 + 1) hlt
    · have heq : i.1 + 1 = d := by omega
      rw [heq]; exact hyd_mem
  have hmul_ypow : ∀ (m : ℕ) {z}, z ∈ S_set → y ^ m * z ∈ S_set := by
    intro m
    induction m with
    | zero => intro z hz; simpa using hz
    | succ m ih =>
        intro z hz
        rw [pow_succ', mul_assoc]
        exact hmul_y (ih hz)
  have hmul_mem : ∀ {z₁ z₂}, z₁ ∈ S_set → z₂ ∈ S_set → z₁ * z₂ ∈ S_set := by
    rintro _ z₂ ⟨u, rfl⟩ hz₂
    dsimp [Φ]
    rw [Finset.sum_mul]
    refine hsum_mem (Finset.univ : Finset (Fin d)) _ fun i _ ↦ ?_
    rw [mul_assoc]
    exact hsmul_Z (u i) (hmul_ypow i.1 hz₂)
  let R_sub : Subring ℂ_[p] :=
    { carrier := S_set
      mul_mem' := hmul_mem
      one_mem' := h1_mem
      add_mem' := hadd_mem
      zero_mem' := h0_mem
      neg_mem' := hneg_mem }
  refine ⟨R_sub, hS_compact, hS_norm, ?_⟩
  intro w hw
  refine Algebra.adjoin_induction (hx := hw) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    change y ∈ S_set
    simpa using hmul_y h1_mem
  · intro r
    change ι (algebraMap ℤ ℂ r) ∈ S_set
    have hr : ι (algebraMap ℤ ℂ r) = includeZ p (r : ℤ_[p]) * 1 := by simp
    rw [hr]
    exact hsmul_Z (r : ℤ_[p]) h1_mem
  · intro x₁ x₂ _ _ hx₁ hx₂
    rw [map_add]; exact R_sub.add_mem hx₁ hx₂
  · intro x₁ x₂ _ _ hx₁ hx₂
    rw [map_mul]; exact R_sub.mul_mem hx₁ hx₂

/-- Clearing rational denominators in `ℚ(a_p)` into `ℤ[a_p]` when `IsIntegral ℤ a_p`. -/
lemma exists_pos_nat_mul_mem_adjoin_int {a_p : ℂ} (ha_int : IsIntegral ℤ a_p)
    {z : ℂ} (hz : z ∈ IntermediateField.adjoin ℚ ({a_p} : Set ℂ)) :
    ∃ m : ℕ, 0 < m ∧ (m : ℂ) * z ∈ Algebra.adjoin ℤ ({a_p} : Set ℂ) := by
  have ha_alg : IsAlgebraic ℚ a_p := by
    obtain ⟨P, hPm, hPe⟩ := ha_int
    refine isAlgebraic_iff_isIntegral.mpr ⟨P.map (Int.castRingHom ℚ), hPm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hPe
  have hmem_sub : z ∈ (IntermediateField.adjoin ℚ ({a_p} : Set ℂ)).toSubalgebra := hz
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic ha_alg,
    Algebra.adjoin_singleton_eq_range_aeval] at hmem_sub
  obtain ⟨Q, hQ⟩ := hmem_sub
  have hz_eq : z = Polynomial.aeval a_p Q := hQ.symm
  rw [hz_eq]
  let m : ℕ := ∏ i ∈ Finset.range (Q.natDegree + 1), (Q.coeff i).den
  have hm_pos : 0 < m :=
    Finset.prod_pos fun i _ ↦ Nat.pos_of_ne_zero (Q.coeff i).den_nz
  refine ⟨m, hm_pos, ?_⟩
  rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
  refine Subalgebra.sum_mem _ fun i hi ↦ ?_
  have hdvd : (Q.coeff i).den ∣ m := Finset.dvd_prod_of_mem _ hi
  obtain ⟨k, hk⟩ := hdvd
  have hrat : (m : ℚ) * Q.coeff i = ((k : ℤ) * (Q.coeff i).num : ℤ) := by
    rw [hk, Nat.cast_mul, mul_comm (↑(Q.coeff i).den : ℚ) (k : ℚ), mul_assoc,
      mul_comm (↑(Q.coeff i).den : ℚ) (Q.coeff i), Rat.mul_den_eq_num]
    push_cast; ring
  have hC : (m : ℂ) * (algebraMap ℚ ℂ (Q.coeff i) * a_p ^ i) =
      (((k : ℤ) * (Q.coeff i).num : ℤ) : ℂ) * a_p ^ i := by
    rw [← mul_assoc]
    have h1 : (m : ℂ) * algebraMap ℚ ℂ (Q.coeff i) = (((k : ℤ) * (Q.coeff i).num : ℤ) : ℂ) := by
      simpa using congrArg (algebraMap ℚ ℂ) hrat
    rw [h1]
  rw [Algebra.smul_def, hC]
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
    (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton a_p)) i)

/-- Decomposes any `ℤ`-spanned table satisfying `HeckeTrace.Distribution p a_p F` (`IsIntegral ℤ a_p`)
into `Fin k` coordinate tables taking values in `ℤ[a_p]` that each satisfy the exact scalar
distribution relation for `a_p`. -/
lemma coordinates_adjoin {S : Set ℂ} (hS : S.Finite) {F : Table p ℂ}
    (hF : ∀ n x, F n x ∈ Submodule.span ℤ S)
    {a_p : ℂ} (ha_int : IsIntegral ℤ a_p) (h : HeckeTrace.Distribution p a_p F) :
    ∃ (k : ℕ) (t : Fin k → ℂ) (c : Fin k → Table p (Algebra.adjoin ℤ ({a_p} : Set ℂ))),
      (∀ j, HeckeTrace.Distribution p ⟨a_p, Algebra.subset_adjoin (Set.mem_singleton a_p)⟩ (c j)) ∧
      (∀ n x, F n x = ∑ j : Fin k, (c j n x : ℂ) * t j) := by
  classical
  let K := IntermediateField.adjoin ℚ ({a_p} : Set ℂ)
  let aK : K := ⟨a_p, IntermediateField.mem_adjoin_simple_self ℚ a_p⟩
  let VK := Submodule.span K S
  let _ : Module.Finite K VK := Module.Finite.span_of_finite K hS
  let k := Module.finrank K VK
  let β := Module.finBasis K VK
  have hZ_sub_VK : ∀ {w : ℂ}, w ∈ Submodule.span ℤ S → w ∈ VK := by
    intro w hw
    have hle : Submodule.span ℤ S ≤ VK.restrictScalars ℤ := by
      rw [Submodule.span_le]
      intro s hs
      exact Submodule.subset_span hs
    exact hle hw
  let S_fin : Finset ℂ := hS.toFinset
  have hclear_pair : ∀ (s : S_fin) (j : Fin k),
      ∃ m : ℕ, 0 < m ∧
        (m : ℂ) * ((β.coord j ⟨s.1, Submodule.subset_span (hS.mem_toFinset.mp s.2)⟩ : K) : ℂ) ∈
          Algebra.adjoin ℤ ({a_p} : Set ℂ) := by
    intro s j
    exact exists_pos_nat_mul_mem_adjoin_int ha_int (β.coord j _).2
  choose m_fn hm_pos hm_mem using hclear_pair
  let D : ℕ := ∏ p_idx : S_fin × Fin k, m_fn p_idx.1 p_idx.2
  have hD_pos : 0 < D :=
    Finset.prod_pos fun p_idx _ ↦ hm_pos p_idx.1 p_idx.2
  have hD_ne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  have hD_gen : ∀ (s : ℂ) (hs : s ∈ S) (j : Fin k),
      (D : ℂ) * ((β.coord j ⟨s, Submodule.subset_span hs⟩ : K) : ℂ) ∈
        Algebra.adjoin ℤ ({a_p} : Set ℂ) := by
    intro s hs j
    let sf : S_fin := ⟨s, hS.mem_toFinset.mpr hs⟩
    have hdvd : m_fn sf j ∣ D :=
      Finset.dvd_prod_of_mem (fun q : S_fin × Fin k ↦ m_fn q.1 q.2) (Finset.mem_univ (sf, j))
    obtain ⟨q_nat, hq⟩ := hdvd
    rw [hq, Nat.cast_mul, mul_comm (m_fn sf j : ℂ) (q_nat : ℂ), mul_assoc]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ (q_nat : ℤ)) (hm_mem sf j)
  let R0 := Algebra.adjoin ℤ ({a_p} : Set ℂ)
  have hD_span : ∀ (w : ℂ) (hw : w ∈ Submodule.span ℤ S) (j : Fin k),
      (D : ℂ) * ((β.coord j ⟨w, hZ_sub_VK hw⟩ : K) : ℂ) ∈ R0 := by
    intro w hw j
    induction hw using Submodule.span_induction with
    | mem s hs => exact hD_gen s hs j
    | zero =>
        have hz0 : (⟨(0 : ℂ), hZ_sub_VK (Submodule.zero_mem _)⟩ : VK) = 0 := rfl
        rw [hz0, map_zero, ZeroMemClass.coe_zero, mul_zero]
        exact R0.zero_mem
    | add x y hx hy ihx ihy =>
        have hadd : (⟨x + y, hZ_sub_VK (Submodule.add_mem _ hx hy)⟩ : VK) =
            ⟨x, hZ_sub_VK hx⟩ + ⟨y, hZ_sub_VK hy⟩ := rfl
        rw [hadd, map_add, AddMemClass.coe_add, mul_add]
        exact R0.add_mem ihx ihy
    | smul r x hx ihx =>
        let xV : VK := ⟨x, hZ_sub_VK hx⟩
        have hsmul : (⟨r • x, hZ_sub_VK (Submodule.smul_mem _ r hx)⟩ : VK) =
            (r : K) • xV := by
          apply Subtype.ext
          change r • x = (r : ℂ) * x
          exact zsmul_eq_mul x r
        rw [hsmul, map_smul, smul_eq_mul]
        change (D : ℂ) * ((r : ℂ) * ((β.coord j xV : K) : ℂ)) ∈ R0
        rw [← mul_assoc, mul_comm (D : ℂ) (r : ℂ), mul_assoc]
        exact R0.mul_mem (Subalgebra.algebraMap_mem _ r) ihx
  let B (n : ℕ) (x : ZMod (p ^ n)) : VK := ⟨F n x, hZ_sub_VK (hF n x)⟩
  have hB_dist (n : ℕ) (x : ZMod (p ^ (n + 1))) :
      ∑ y : ZMod p, B (n + 2) (HeckeTrace.up x y) =
        aK • B (n + 1) x - B n (HeckeTrace.down p n x) := by
    apply Subtype.ext
    rw [Submodule.coe_sum, Submodule.coe_sub]
    change ∑ y : ZMod p, F (n + 2) (HeckeTrace.up x y) =
      a_p * F (n + 1) x - F n (HeckeTrace.down p n x)
    exact h n x
  let c (j : Fin k) (n : ℕ) (x : ZMod (p ^ n)) : R0 :=
    ⟨(D : ℂ) * ((β.coord j (B n x) : K) : ℂ), hD_span (F n x) (hF n x) j⟩
  let t (j : Fin k) : ℂ := (D : ℂ)⁻¹ * (β j : ℂ)
  refine ⟨k, t, c, ?_, ?_⟩
  · intro j n x
    apply Subtype.ext
    have he := congrArg (fun u_v : VK ↦ (D : ℂ) * ((β.coord j u_v : K) : ℂ)) (hB_dist n x)
    rw [map_sum, map_sub, map_smul, smul_eq_mul] at he
    rw [AddSubmonoidClass.coe_finsetSum]
    change (∑ y : ZMod p, (D : ℂ) * ((β.coord j (B (n + 2) (HeckeTrace.up x y)) : K) : ℂ)) =
      a_p * ((D : ℂ) * ((β.coord j (B (n + 1) x) : K) : ℂ)) -
        (D : ℂ) * ((β.coord j (B n (HeckeTrace.down p n x)) : K) : ℂ)
    have hsum_cast :
        ((∑ y : ZMod p, β.coord j (B (n + 2) (HeckeTrace.up x y)) : K) : ℂ) =
          ∑ y : ZMod p, ((β.coord j (B (n + 2) (HeckeTrace.up x y)) : K) : ℂ) :=
      map_sum (IntermediateField.val K) _ _
    have hsub_cast :
        ((aK * β.coord j (B (n + 1) x) - β.coord j (B n (HeckeTrace.down p n x)) : K) : ℂ) =
          a_p * ((β.coord j (B (n + 1) x) : K) : ℂ) -
            ((β.coord j (B n (HeckeTrace.down p n x)) : K) : ℂ) := rfl
    rw [hsum_cast, Finset.mul_sum, hsub_cast] at he
    rw [he]
    ring
  · intro n x
    have he := congrArg (fun u_v : VK ↦ (u_v : ℂ)) (β.sum_repr (B n x))
    rw [Submodule.coe_sum] at he
    change (∑ j : Fin k, ((β.repr (B n x) j • β j : VK) : ℂ)) = F n x at he
    rw [← he]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ((β.coord j (B n x) : K) : ℂ) * (β j : ℂ) =
      ((D : ℂ) * ((β.coord j (B n x) : K) : ℂ)) * ((D : ℂ)⁻¹ * (β j : ℂ))
    field_simp [hD_ne]

/-- Positive-slope generalization of `PeriodLift.Data` for any `a : O p`. -/
def DataPos (F : Table p ℂ) (ι : ℂ →+* ℂ_[p]) (d : ℂ_[p]) (a : O p) (V : Pair p) : Prop :=
  ∀ n, ∀ u_idx : ZMod (p ^ (n + 1)), IsUnit u_idx →
    valueO (ι (ZMod.stdAddChar u_idx)) (BoundedKernel.row p a V (n + 1)) =
      d * ι (FrickeInterpolation.dft (F (n + 1)) u_idx)

/-- Positive-slope generalization of `CuspSigned.Interpolation` for any `a : ℂ_[p]`. -/
def InterpolationPos (F : Table p ℂ) (ι : ℂ →+* ℂ_[p]) (a : ℂ_[p]) (V : SeriesPair p) : Prop :=
  Bounded V ∧ ∀ n, ∀ u_idx : ZMod (p ^ (n + 1)), IsUnit u_idx →
    At (ι (ZMod.stdAddChar u_idx)) (CuspSigned.product p a V (n + 1)).1
      (ι (FrickeInterpolation.dft (F (n + 1)) u_idx)) ∧
    At (ι (ZMod.stdAddChar u_idx)) (CuspSigned.product p a V (n + 1)).2 0

lemma first_pos {a : O p} {d : ℂ_[p]} (V : Pair p) (n : ℕ) :
    (CuspSigned.product p (inc p a) (upPair d V) n).1 =
      lift d (BoundedKernel.row p a V n) := by
  suffices h : walk p (inc p a) (upPair d V) n =
      upPair d (walk p a V n) by
    rw [CuspSigned.product_eq, h]
    dsimp only [upPair, lift, BoundedKernel.row]
    rw [RingHom.map_neg, mul_neg]
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [walk, ih, walk]
      apply Prod.ext
      · simp only [upPair, lift, map_sub, map_mul, geom, map_sum,
          map_pow, map_add, map_one, PowerSeries.map_X, PowerSeries.map_C]
        ring
      · rfl

lemma second_pos {a : O p} {d : ℂ_[p]} {n : ℕ} {z : ℂ_[p]}
    (hz : IsPrimitiveRoot z (p ^ (n + 1))) (V : Pair p) :
    At z (CuspSigned.product p (inc p a) (upPair d V) (n + 1)).2 0 := by
  have he : geom p (p ^ n) * lift d (BoundedKernel.row p a V n) =
      lift d (geom p (p ^ n) * BoundedKernel.row p a V n) := by
    simp only [lift, geom, map_mul, map_sum, map_pow, map_add, map_one, PowerSeries.map_X]
    ring
  change At z (geom p (p ^ n) * (CuspSigned.product p (inc p a) (upPair d V) n).1) 0
  rw [first_pos, he]
  have hs := root_small hz.pow_eq_one
  have hd : valueO z (geom p (p ^ n) * BoundedKernel.row p a V n) = 0 := by
    change evaluateO z hs _ = _
    rw [map_mul, eval_geomO hz, zero_mul]
  have hh := at_lift (d := d) hs (geom p (p ^ n) * BoundedKernel.row p a V n)
  rw [hd, mul_zero] at hh
  exact hh

lemma iff_dataPos {F : Table p ℂ} {ι : ℂ →+* ℂ_[p]} {d : ℂ_[p]} {a : O p} {U : Pair p}
    (hd : d ≠ 0) :
    InterpolationPos F ι (inc p a) (upPair d U) ↔ DataPos F ι d a U := by
  constructor
  · intro h n u_idx hu
    have hz := (FrickeInterpolation.root_char u_idx hu).map_of_injective ι.injective
    have hf := (h.2 n u_idx hu).1
    rw [first_pos] at hf
    have ht := at_lift (d := d) (root_small hz.pow_eq_one) (BoundedKernel.row p a U (n + 1))
    rw [← HasSum.unique ht hf, mul_inv_cancel_left₀ hd]
  · intro h
    refine ⟨bounded _ _, ?_⟩
    intro n u_idx hu
    have hz := (FrickeInterpolation.root_char u_idx hu).map_of_injective ι.injective
    refine ⟨?_, second_pos hz U⟩
    rw [first_pos, ← inv_mul_cancel_left₀ hd (ι (FrickeInterpolation.dft (F (n + 1)) u_idx)),
      ← h n u_idx hu]
    exact at_lift (root_small hz.pow_eq_one) _

theorem dataPos_unique {F : Table p ℂ} {ι : ℂ →+* ℂ_[p]} {d : ℂ_[p]} {a : O p}
    (ha_lt : ‖inc p a‖ < 1) {V U : Pair p}
    (hV : DataPos F ι d a V) (hU : DataPos F ι d a U) : V = U := by
  apply PositiveSlopeRecovery.injection_of_norm_lt_one ha_lt
  intro n z hz
  obtain ⟨u_idx, hu', rfl⟩ := as_character ι hz
  exact (hV n u_idx hu').trans (hU n u_idx hu').symm

theorem interpolationPos_unique {F : Table p ℂ} {ι : ℂ →+* ℂ_[p]} {a' : ℂ_[p]}
    (ha_lt : ‖a'‖ < 1) {V U : SeriesPair p}
    (hV : InterpolationPos F ι a' V) (hU : InterpolationPos F ι a' U) : V = U := by
  let aO : O p := ⟨a', ha_lt.le⟩
  have ha_eq : inc p aO = a' := rfl
  rw [← ha_eq] at hV hU
  obtain ⟨d, hd, V', U', rfl, rfl⟩ := common_scale hV.1 hU.1
  exact congrArg (upPair d)
    (dataPos_unique (a := aO) ha_lt ((iff_dataPos hd).mp hV) ((iff_dataPos hd).mp hU))

/-- Lifts a single coordinate distribution over a compact subring `R_sub ⊆ O p` to `Pair p` with
every coefficient remaining inside `R_sub`. -/
lemma one_coordinate_compactSubring {R_sub : Subring ℂ_[p]}
    (hR_compact : IsCompact (R_sub : Set ℂ_[p]))
    (hR_norm : ∀ z ∈ R_sub, ‖z‖ ≤ 1)
    {aR : R_sub} {b : Table p R_sub}
    (hb : HeckeTrace.Distribution p aR b) (ι : ℂ →+* ℂ_[p]) :
    let toO : R_sub →+* O p :=
      { toFun := fun x ↦ ⟨x.1, hR_norm x.1 x.2⟩
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    ∃ W_R : R_sub⟦X⟧ × R_sub⟦X⟧,
      ∀ n, ∀ u_idx : ZMod (p ^ (n + 1)), IsUnit u_idx →
        valueO (ι (ZMod.stdAddChar u_idx))
          (BoundedKernel.row p (toO aR)
            (PowerSeries.map toO (-W_R.1), PowerSeries.map toO (-W_R.2)) (n + 1)) =
          ∑ x : ZMod (p ^ (n + 1)), (b (n + 1) x : ℂ_[p]) * ι (ZMod.stdAddChar (x * u_idx)) := by
  intro toO
  let _ : CompactSpace R_sub := isCompact_iff_compactSpace.mp hR_compact
  obtain ⟨W_R, hW_R⟩ := SignedReciprocity.lift_exists (HeckeTrace.to_queue hb)
  refine ⟨W_R, ?_⟩
  intro n u_idx hu
  have hz := (FrickeInterpolation.root_char u_idx hu).map_of_injective ι.injective
  have hs := root_small hz.pow_eq_one
  let mapO : R_sub⟦X⟧ →+* (O p)⟦X⟧ := PowerSeries.map toO
  have hwalk_map : ∀ m : ℕ,
      walk p (toO aR) (mapO (-W_R.1), mapO (-W_R.2)) m =
        (mapO (walk p aR (-W_R) m).1, mapO (walk p aR (-W_R) m).2) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
        rw [walk, ih, walk]
        apply Prod.ext
        · simp only [mapO, map_sub, map_mul, PowerSeries.map_C, geom, map_sum, map_pow, map_add,
            map_one, PowerSeries.map_X]
        · rfl
  have hrow_eq :
      BoundedKernel.row p (toO aR) (mapO (-W_R.1), mapO (-W_R.2)) (n + 1) =
        mapO (walk p aR W_R (n + 1)).2 := by
    rw [BoundedKernel.row, hwalk_map (n + 1), walk_neg]
    simp [mapO]
  change evaluateO _ hs (BoundedKernel.row p (toO aR) (mapO (-W_R.1), mapO (-W_R.2)) (n + 1)) = _
  rw [hrow_eq]
  obtain ⟨B, hB⟩ := hW_R (n + 1)
  have hB_O := congrArg mapO hB
  rw [map_sub, map_mul] at hB_O
  have hval := congrArg (evaluateO (ι (ZMod.stdAddChar u_idx)) hs) hB_O
  have homega_zero : evaluateO (ι (ZMod.stdAddChar u_idx)) hs (mapO (omega p (n + 1))) = 0 := by
    have hmap_om : mapO (omega p (n + 1)) = omega (R := O p) p (n + 1) := by
      simp [mapO, omega]
    rw [hmap_om, omega, map_sub, map_pow, eval_xO, map_one, hz.pow_eq_one, sub_self]
  rw [map_sub, map_mul, homega_zero, zero_mul, sub_eq_zero] at hval
  rw [hval]
  unfold HeckeTrace.groupElement
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_mul, map_mul, PowerSeries.map_C, eval_CO, map_pow, map_pow, map_add, map_one,
    PowerSeries.map_X, eval_xO, ← map_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
    ZMod.natCast_zmod_val]
  rfl

lemma row_sum_pos {I : Type} (S : Finset I) {a : O p} (u : I → O p) (W : I → Pair p) (n : ℕ) :
    BoundedKernel.row p a (∑ j ∈ S, mult (u j) (W j)) n =
      ∑ j ∈ S, C (u j) * BoundedKernel.row p a (W j) n := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      have h : BoundedKernel.row p a (0 - 0) n =
          BoundedKernel.row p a 0 n - BoundedKernel.row p a 0 n := BoundedKernel.row_sub n
      simpa using h
  | @insert j S hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, BoundedKernel.row_add,
        BoundedKernel.row_mult, ih]

/-- **Algebraic-Integer Period-Free Lifting Theorem with Compact Coefficient Lattice**:
for any finite-`ℤ`-span table `F : Table p ℂ` satisfying `Distribution p a_p F` with
`IsIntegral ℤ a_p`, and any `ι : ℂ →+* ℂ_[p]`, there exist `d ≠ 0`, `U : Pair p` (`DataPos F ι d aO U`),
and a **compact** subset `Λ_per ⊂ ℂ_[p]` containing every coefficient of `(upPair d U).1`,
`(upPair d U).2`, `-(upPair d U).1`, and `-(upPair d U).2`. -/
theorem lift_table_algebraic {S : Set ℂ} (hS : S.Finite) {F : Table p ℂ}
    (hF : ∀ n x, F n x ∈ Submodule.span ℤ S)
    {a_p : ℂ} (ha_int : IsIntegral ℤ a_p) (h : HeckeTrace.Distribution p a_p F)
    (ι : ℂ →+* ℂ_[p]) :
    let aO : O p := ⟨ι a_p, norm_le_one_of_isIntegral_int ha_int ι⟩
    ∃ (d : ℂ_[p]), d ≠ 0 ∧
      ∃ (U : Pair p) (Λ_per : Set ℂ_[p]),
        IsCompact Λ_per ∧
        DataPos F ι d aO U ∧
        (∀ m : ℕ, coeff m (upPair d U).1 ∈ Λ_per ∧ coeff m (upPair d U).2 ∈ Λ_per ∧
          coeff m (-(upPair d U).1) ∈ Λ_per ∧ coeff m (-(upPair d U).2) ∈ Λ_per) := by
  intro aO
  obtain ⟨R_sub, hR_compact, hR_norm, hR_adj⟩ := exists_compact_subring_containing_adjoin ha_int ι
  obtain ⟨k, t, c, hc_dist, hF_sum⟩ := coordinates_adjoin hS hF ha_int h
  let toO : R_sub →+* O p :=
    { toFun := fun x ↦ ⟨x.1, hR_norm x.1 x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  let aR : R_sub := ⟨ι a_p, hR_adj a_p (Algebra.subset_adjoin (Set.mem_singleton a_p))⟩
  let bR (j : Fin k) : Table p R_sub := fun n x ↦ ⟨ι (c j n x).1, hR_adj _ (c j n x).2⟩
  have hbR_dist : ∀ j : Fin k, HeckeTrace.Distribution p aR (bR j) := by
    intro j n x
    apply Subtype.ext
    have hj := congrArg (fun q : Algebra.adjoin ℤ ({a_p} : Set ℂ) ↦ ι q.1) (hc_dist j n x)
    rw [AddSubmonoidClass.coe_finsetSum, map_sum] at hj
    rw [AddSubmonoidClass.coe_finsetSum]
    simpa [bR, aR] using hj
  choose W_R hW_R using fun j : Fin k ↦
    one_coordinate_compactSubring hR_compact hR_norm (hbR_dist j) ι
  let W (j : Fin k) : Pair p :=
    (PowerSeries.map toO (-(W_R j).1), PowerSeries.map toO (-(W_R j).2))
  obtain ⟨d, hd, u, hu⟩ := PeriodLift.rescale (fun j : Fin k ↦ ι (t j))
  let U : Pair p := ∑ j : Fin k, mult (u j) (W j)
  have hU_data : DataPos F ι d aO U := by
    intro n u_idx hu_unit
    have hz := (FrickeInterpolation.root_char u_idx hu_unit).map_of_injective ι.injective
    have hs := root_small hz.pow_eq_one
    change evaluateO _ hs (BoundedKernel.row p aO (∑ j : Fin k, mult (u j) (W j)) (n + 1)) = _
    rw [row_sum_pos, map_sum]
    have he (j : Fin k) :
        evaluateO _ hs (BoundedKernel.row p aO (W j) (n + 1)) =
          ∑ x : ZMod (p ^ (n + 1)), (bR j (n + 1) x : ℂ_[p]) * ι (ZMod.stdAddChar (x * u_idx)) :=
      hW_R j n u_idx hu_unit
    have hF_ι : ∀ m x, ι (F m x) = ∑ j : Fin k, ι (t j) * (bR j m x : ℂ_[p]) := by
      intro m x
      rw [hF_sum m x, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, mul_comm]
    simp only [map_mul, eval_CO, hu, he, FrickeInterpolation.dft, map_sum, hF_ι,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  let _ : CompactSpace R_sub := isCompact_iff_compactSpace.mp hR_compact
  let Ψ : (Fin k → R_sub) → ℂ_[p] := fun r ↦ ∑ j : Fin k, (d⁻¹ * inc p (u j)) * (r j : ℂ_[p])
  have hΨ_cont : Continuous Ψ := by
    refine continuous_finsetSum _ fun j _ ↦ ?_
    exact continuous_const.mul (continuous_subtype_val.comp (continuous_apply j))
  let Λ_pos : Set ℂ_[p] := Set.range Ψ
  let Λ_neg : Set ℂ_[p] := Set.range (fun r ↦ -Ψ r)
  let Λ_per : Set ℂ_[p] := Λ_pos ∪ Λ_neg
  have hΛ_compact : IsCompact Λ_per :=
    (isCompact_range hΨ_cont).union (isCompact_range hΨ_cont.neg)
  have hcoeff_U1 : ∀ m : ℕ, coeff m (upPair d U).1 = Ψ (fun j ↦ coeff m (-(W_R j).1)) := by
    intro m
    dsimp [upPair, lift, U, W, mult, Ψ]
    rw [coeff_C_mul, coeff_map, Prod.fst_sum, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coeff_C_mul, coeff_map, map_mul, mul_assoc]
    rfl
  have hcoeff_U2 : ∀ m : ℕ, coeff m (upPair d U).2 = Ψ (fun j ↦ coeff m (-(W_R j).2)) := by
    intro m
    dsimp [upPair, lift, U, W, mult, Ψ]
    rw [coeff_C_mul, coeff_map, Prod.snd_sum, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coeff_C_mul, coeff_map, map_mul, mul_assoc]
    rfl
  refine ⟨d, hd, U, Λ_per, hΛ_compact, hU_data, fun m ↦ ?_⟩
  refine ⟨Or.inl ⟨_, (hcoeff_U1 m).symm⟩, Or.inl ⟨_, (hcoeff_U2 m).symm⟩, ?_, ?_⟩
  · rw [map_neg, hcoeff_U1 m]; exact Or.inr ⟨_, rfl⟩
  · rw [map_neg, hcoeff_U2 m]; exact Or.inr ⟨_, rfl⟩

end CompactAlgebraicIntegerLift

/-! ## Section 3: Exact Step-Matrix Evaluation Identity Between `CuspSigned.product` and
  `UniformValuation.P` -/

namespace StepMatrixToCuspSignedBridge

variable {p : ℕ} [Fact p.Prime]

/-- Uncompleted basis-change matrix `Ỹ(a) = [[0, 1], [-1, -a]]` for arbitrary `a : ℂ_[p]`. -/
def sprungYtildePos (a : ℂ_[p]) : Matrix (Fin 2) (Fin 2) ℂ_[p] :=
  !![0, 1; -1, -a]

/-- Step matrix `A_{i+1}(X) = [[a, Φ_{i+1}(1 + X)], [-1, 0]] ∈ M₂(OpenUnitDiscSeries ℂ_[p])`. -/
def sprungStepDiscPos (p : ℕ) [Fact p.Prime] (a : ℂ_[p]) (i : ℕ) :
    Matrix (Fin 2) (Fin 2) (OpenUnitDiscSeries ℂ_[p]) :=
  !![discC a, sprungPhiDisc p i; -1, 0]

/-- Finite zero-finding matrix `H_n(X) = Ỹ(a) A_1(X) ⋯ A_n(X) ∈ M₂(OpenUnitDiscSeries ℂ_[p])`. -/
def sprungHnDiscPos (p : ℕ) [Fact p.Prime] (a : ℂ_[p]) :
    ℕ → Matrix (Fin 2) (Fin 2) (OpenUnitDiscSeries ℂ_[p])
  | 0 => (sprungYtildePos a).map discC
  | n + 1 => sprungHnDiscPos p a n * sprungStepDiscPos p a n

lemma row_mul_sprungHnDiscPos_val_eq_product (a : ℂ_[p])
    {V : SeriesPair p} (hB : Bounded V) (m : ℕ) :
    ((![boundedFirstToDisc hB, boundedSecondToDisc hB] ᵥ*
        sprungHnDiscPos p a m) 0).1 =
      (CuspSigned.product p a V m).1 ∧
    ((![boundedFirstToDisc hB, boundedSecondToDisc hB] ᵥ*
        sprungHnDiscPos p a m) 1).1 =
      (CuspSigned.product p a V m).2 := by
  induction m with
  | zero =>
      have hV1 : (boundedFirstToDisc hB).1 = V.1 := rfl
      have hV2 : (boundedSecondToDisc hB).1 = V.2 := rfl
      constructor
      · simp [sprungHnDiscPos, sprungYtildePos, vecMul, dotProduct, Fin.sum_univ_two,
          CuspSigned.product, hV1, hV2]
      · simp [sprungHnDiscPos, sprungYtildePos, vecMul, dotProduct, Fin.sum_univ_two,
          CuspSigned.product, hV1, hV2]
        ring
  | succ m ih =>
      let r : Fin 2 → OpenUnitDiscSeries ℂ_[p] :=
        ![boundedFirstToDisc hB, boundedSecondToDisc hB] ᵥ* sprungHnDiscPos p a m
      have hvec_mul :
          ![boundedFirstToDisc hB, boundedSecondToDisc hB] ᵥ*
              (sprungHnDiscPos p a m * sprungStepDiscPos p a m) =
            r ᵥ* sprungStepDiscPos p a m :=
        (Matrix.vecMul_vecMul _ _ _).symm
      change ((![boundedFirstToDisc hB, boundedSecondToDisc hB] ᵥ*
          (sprungHnDiscPos p a m * sprungStepDiscPos p a m)) 0).1 = _ ∧
        ((![boundedFirstToDisc hB, boundedSecondToDisc hB] ᵥ*
          (sprungHnDiscPos p a m * sprungStepDiscPos p a m)) 1).1 = _
      rw [hvec_mul]
      have ih0 : (r 0).1 = (CuspSigned.product p a V m).1 := ih.1
      have ih1 : (r 1).1 = (CuspSigned.product p a V m).2 := ih.2
      constructor
      · simp [sprungStepDiscPos, vecMul, dotProduct, Fin.sum_univ_two, CuspSigned.product]
        rw [ih0, ih1]; ring
      · simp [sprungStepDiscPos, vecMul, dotProduct, Fin.sum_univ_two, CuspSigned.product,
          sprungPhiSeries, SignedReciprocity.geom]
        rw [ih0]; ring

lemma evalDiscHom_neg_eq_tailValue {g : OpenUnitDiscSeries ℂ_[p]} {z : ℂ_[p]} (hs : ‖z - 1‖ < 1) :
    TailEstimate.value z (fun k ↦ coeff k (-g.1)) = -evalDiscHom hs g := by
  have h1 : CuspSigned.At z (-g).1 (evalDiscHom hs (-g)) :=
    (summable_evalDisc (-g) hs).hasSum
  have h2 : (-g).1 = -g.1 := rfl
  rw [h2, map_neg] at h1
  unfold TailEstimate.value TailEstimate.term
  exact h1.tsum_eq

/-- Exact `2 × 2` matrix evaluation identity linking `sprungHnDiscPos` at `z - 1` to
`SprungStepValuation.product a 1 n z` for all `n ≥ 0` and `‖z - 1‖ < 1`. -/
lemma eval_row_sprungHnDiscPos_eq_vecMul_stepProduct (a : ℂ_[p])
    {V : SeriesPair p} (hB : Bounded V) {z : ℂ_[p]} (hs : ‖z - 1‖ < 1) (n : ℕ) :
    ![-evalDiscHom hs (boundedFirstToDisc hB), -evalDiscHom hs (boundedSecondToDisc hB)] ᵥ*
        SprungStepValuation.product a 1 n z =
      ![evalDiscHom hs ((![boundedFirstToDisc hB, boundedSecondToDisc hB] ᵥ*
          sprungHnDiscPos p a (n + 1)) 0),
        evalDiscHom hs ((![boundedFirstToDisc hB, boundedSecondToDisc hB] ᵥ*
          sprungHnDiscPos p a n) 0)] := by
  let u_eval (m : ℕ) : ℂ_[p] :=
    evalDiscHom hs ((![boundedFirstToDisc hB, boundedSecondToDisc hB] ᵥ*
      sprungHnDiscPos p a m) 0)
  change ![-evalDiscHom hs (boundedFirstToDisc hB), -evalDiscHom hs (boundedSecondToDisc hB)] ᵥ*
      SprungStepValuation.product a 1 n z = ![u_eval (n + 1), u_eval n]
  have hu0 : u_eval 0 = -evalDiscHom hs (boundedSecondToDisc hB) := by
    have h0 : ((![boundedFirstToDisc hB, boundedSecondToDisc hB] ᵥ*
        sprungHnDiscPos p a 0) 0) = -boundedSecondToDisc hB := by
      apply Subtype.ext
      rw [(row_mul_sprungHnDiscPos_val_eq_product a hB 0).1]
      rfl
    dsimp [u_eval]; rw [h0, map_neg]
  have hu1 : u_eval 1 = -evalDiscHom hs (boundedFirstToDisc hB) := by
    have h1 : ((![boundedFirstToDisc hB, boundedSecondToDisc hB] ᵥ*
        sprungHnDiscPos p a 1) 0) = -boundedFirstToDisc hB := by
      apply Subtype.ext
      rw [(row_mul_sprungHnDiscPos_val_eq_product a hB 1).1]
      change C a * (-V.2) - (V.1 - C a * V.2) = -V.1
      ring
    dsimp [u_eval]; rw [h1, map_neg]
  have hphi_eval : ∀ k : ℕ,
      evalDiscHom hs (sprungPhiDisc (K := ℂ_[p]) p k) = RootValues.phi p (z ^ (p ^ k)) := by
    intro k
    unfold sprungPhiDisc RootValues.phi
    rw [map_sum]
    have h1x : evalDiscHom hs (1 + discX ℂ_[p]) = z := by
      rw [map_add, map_one, evalDiscHom_X]; ring
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_pow, h1x, pow_mul]
  have hstep_u : ∀ k : ℕ,
      ![u_eval (k + 1), u_eval k] ᵥ* SprungStepValuation.step a 1 (z ^ (p ^ k)) =
        ![u_eval (k + 2), u_eval (k + 1)] := by
    intro k
    let Rk := ![boundedFirstToDisc hB, boundedSecondToDisc hB] ᵥ* sprungHnDiscPos p a k
    let Rk1 := ![boundedFirstToDisc hB, boundedSecondToDisc hB] ᵥ* sprungHnDiscPos p a (k + 1)
    have hRk1 : Rk1 = Rk ᵥ* sprungStepDiscPos p a k :=
      (Matrix.vecMul_vecMul _ _ _).symm
    have hRk2 : (![boundedFirstToDisc hB, boundedSecondToDisc hB] ᵥ* sprungHnDiscPos p a (k + 2)) =
        Rk1 ᵥ* sprungStepDiscPos p a (k + 1) :=
      (Matrix.vecMul_vecMul _ _ _).symm
    have hu_k1_1 : evalDiscHom hs (Rk1 1) = RootValues.phi p (z ^ (p ^ k)) * u_eval k := by
      have hcomp : Rk1 1 = Rk 0 * sprungPhiDisc (K := ℂ_[p]) p k := by
        rw [hRk1]; simp [sprungStepDiscPos, vecMul, dotProduct, Fin.sum_univ_two]
      rw [hcomp, map_mul, hphi_eval k, mul_comm]
    have hu_k2_0 :
        u_eval (k + 2) = a * u_eval (k + 1) - RootValues.phi p (z ^ (p ^ k)) * u_eval k := by
      have hcomp : ((![boundedFirstToDisc hB, boundedSecondToDisc hB] ᵥ*
          sprungHnDiscPos p a (k + 2)) 0) = Rk1 0 * discC a - Rk1 1 := by
        rw [hRk2]
        simp only [Matrix.cons_val_zero, sprungStepDiscPos, vecMul, dotProduct, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
      dsimp [u_eval]
      rw [hcomp, map_sub, map_mul, evalDiscHom_C, hu_k1_1, mul_comm]
    ext j
    fin_cases j
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, SprungStepValuation.step, vecMul, dotProduct,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul]
      rw [hu_k2_0]; ring
    · simp [SprungStepValuation.step, vecMul, dotProduct, Fin.sum_univ_two]
  have hprod_right : ∀ (k : ℕ) (w : ℂ_[p]),
      SprungStepValuation.product a 1 (k + 1) w =
        SprungStepValuation.product a 1 k w * SprungStepValuation.step a 1 (w ^ (p ^ k)) := by
    intro k
    induction k with
    | zero => intro w; simp [SprungStepValuation.product]
    | succ k ih =>
        intro w
        calc SprungStepValuation.product a 1 (k + 2) w
            = SprungStepValuation.step a 1 w * SprungStepValuation.product a 1 (k + 1) (w ^ p) := rfl
          _ = SprungStepValuation.step a 1 w *
                (SprungStepValuation.product a 1 k (w ^ p) *
                  SprungStepValuation.step a 1 ((w ^ p) ^ (p ^ k))) := by rw [ih (w ^ p)]
          _ = (SprungStepValuation.step a 1 w * SprungStepValuation.product a 1 k (w ^ p)) *
                SprungStepValuation.step a 1 (w ^ (p ^ (k + 1))) := by
              rw [Matrix.mul_assoc, ← pow_mul, ← pow_succ']
          _ = SprungStepValuation.product a 1 (k + 1) w *
                SprungStepValuation.step a 1 (w ^ (p ^ (k + 1))) := rfl
  induction n with
  | zero =>
      rw [show SprungStepValuation.product a 1 0 z = 1 from rfl, Matrix.vecMul_one, hu0, hu1]
  | succ n ih =>
      rw [hprod_right n z, ← Matrix.vecMul_vecMul, ih, hstep_u n]

/-- **Exact Evaluation Identity Between `UniformValuation.P` and `InterpolationPos`**:
for any `InterpolationPos F ι a V`, at every level `n ≥ 0` and every unit `u_idx ∈ (ℤ/p^{n+1}ℤ)^×`
(`z = ι(e(u_idx / p^{n+1}))`),
`UniformValuation.P a 1 z n (coeff · (-V.1)) (coeff · (-V.2)) = ι (dft (F (n + 1)) u_idx)`. -/
theorem uniformValuationP_eq_dft_of_interpolationPos
    {F : Table p ℂ} {ι : ℂ →+* ℂ_[p]} {a : ℂ_[p]} {V : SeriesPair p}
    (hI : CompactAlgebraicIntegerLift.InterpolationPos F ι a V)
    (n : ℕ) (u_idx : ZMod (p ^ (n + 1))) (hu : IsUnit u_idx) :
    UniformValuation.P a 1 (ι (ZMod.stdAddChar u_idx)) n
        (fun k ↦ coeff k (-V.1)) (fun k ↦ coeff k (-V.2)) =
      ι (FrickeInterpolation.dft (F (n + 1)) u_idx) := by
  obtain ⟨hB, hAt⟩ := hI
  let z := ι (ZMod.stdAddChar u_idx)
  have hz : IsPrimitiveRoot z (p ^ (n + 1)) :=
    (FrickeInterpolation.root_char u_idx hu).map_of_injective ι.injective
  have hs : ‖z - 1‖ < 1 := root_small hz.pow_eq_one
  have hrow := congrFun (eval_row_sprungHnDiscPos_eq_vecMul_stepProduct a hB hs n) 0
  dsimp only [Matrix.cons_val_zero] at hrow
  have hf_val : TailEstimate.value z (fun k ↦ coeff k (-V.1)) =
      -evalDiscHom hs (boundedFirstToDisc hB) :=
    evalDiscHom_neg_eq_tailValue (g := boundedFirstToDisc hB) hs
  have hg_val : TailEstimate.value z (fun k ↦ coeff k (-V.2)) =
      -evalDiscHom hs (boundedSecondToDisc hB) :=
    evalDiscHom_neg_eq_tailValue (g := boundedSecondToDisc hB) hs
  have hP_lhs : UniformValuation.P a 1 z n (fun k ↦ coeff k (-V.1)) (fun k ↦ coeff k (-V.2)) =
      (![-evalDiscHom hs (boundedFirstToDisc hB), -evalDiscHom hs (boundedSecondToDisc hB)] ᵥ*
        SprungStepValuation.product a 1 n z) 0 := by
    unfold UniformValuation.P UniformWeights.top UniformWeights.bot
    rw [hf_val, hg_val]
    simp [vecMul, dotProduct, Fin.sum_univ_two]
  rw [hP_lhs, hrow]
  obtain ⟨hr0, _⟩ := row_mul_sprungHnDiscPos_val_eq_product a hB (n + 1)
  have h1 := (hAt n u_idx hu).1
  rw [← hr0, cuspSignedAt_iff_evalDiscHom _ hs] at h1
  exact h1

end StepMatrixToCuspSignedBridge

/-! ## Section 4: All-Units Multiplicative Tame-Wild Decomposition and Positive-Slope Cusp-Form
  Valuation Engine on `CuspForm (CongruenceSubgroup.Gamma0 N) 2` -/

namespace AlgebraicEigenformPositiveSlope

open CongruenceSubgroup UpperHalfPlane
open CompactAlgebraicIntegerLift StepMatrixToCuspSignedBridge ClosedFormAsymptoticValuation

/-- Canonical base exponent `c(p)` (`2` at `p = 2`, `1` at odd primes `p ≥ 3`). -/
abbrev canonicalC (p : ℕ) : ℕ := if p = 2 then 2 else 1

/-- Canonical pro-`p` unit generator `g(p) = 1 + p^{c(p)}` (`5` at `p = 2`, `1 + p` at `p ≥ 3`). -/
abbrev canonicalG (p : ℕ) : ℕ := 1 + p ^ canonicalC p

lemma canonicalC_pos (p : ℕ) : 0 < canonicalC p := by
  unfold canonicalC; split_ifs <;> decide

lemma binomial_lte_all_primes (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ∃ r : ℕ, (canonicalG p) ^ (p ^ n) = 1 + p ^ (canonicalC p + n) * (1 + p * r) := by
  have hp : p.Prime := Fact.out
  by_cases hp2 : p = 2
  · subst hp2
    simpa [canonicalG, canonicalC] using
      FrickeInterpolation.binomial (p := 2) (c := 2) (Or.inl ⟨rfl, rfl⟩) n
  · have hc : canonicalC p = 1 := by simp [canonicalC, hp2]
    have hg : canonicalG p = 1 + p := by simp [canonicalG, hc]
    rw [hc, hg]
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
        obtain ⟨r, hr⟩ := ih
        rw [pow_succ p n, pow_mul, hr]
        let M : ℕ := p ^ (1 + n) * (1 + p * r)
        have hexp : (1 + M) ^ p =
            1 + p * M + ∑ j ∈ ((Finset.range (p + 1)).erase 0).erase 1, p.choose j * M ^ j := by
          rw [add_comm 1 M, add_pow]
          have h0 : (0 : ℕ) ∈ Finset.range (p + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ p)
          rw [← Finset.add_sum_erase _ _ h0]
          have h1 : (1 : ℕ) ∈ (Finset.range (p + 1)).erase 0 :=
            Finset.mem_erase.mpr ⟨Nat.one_ne_zero, Finset.mem_range.mpr (by omega)⟩
          rw [← Finset.add_sum_erase _ _ h1]
          simp only [pow_zero, Nat.choose_zero_right, one_pow, mul_one, pow_one,
            Nat.choose_one_right, add_assoc]
          congr 2
          · simp [mul_comm]
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [mul_comm]
        have hdvd_tail :
            p ^ (3 + n) ∣ ∑ j ∈ ((Finset.range (p + 1)).erase 0).erase 1, p.choose j * M ^ j := by
          refine Finset.dvd_sum fun j hj ↦ ?_
          have hj1 : j ≠ 1 := (Finset.mem_erase.mp hj).1
          have hj0 : j ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          have hj2 : 2 ≤ j := by omega
          by_cases hjeq2 : j = 2
          · subst hjeq2
            have hdvd_ch : p ∣ p.choose 2 := hp.dvd_choose_self (by decide) (by omega)
            have hdvd_M2 : p ^ (2 + 2 * n) ∣ M ^ 2 := by
              dsimp [M]
              rw [mul_pow, ← pow_mul, show (1 + n) * 2 = 2 + 2 * n by omega]
              exact dvd_mul_right _ _
            have hmul : p * p ^ (2 + 2 * n) ∣ p.choose 2 * M ^ 2 := mul_dvd_mul hdvd_ch hdvd_M2
            rw [← pow_succ'] at hmul
            exact dvd_trans (pow_dvd_pow p (by omega)) hmul
          · have hj3 : 3 ≤ j := by omega
            have hdvd_Mj : p ^ ((1 + n) * j) ∣ M ^ j := by
              dsimp [M]; rw [mul_pow, ← pow_mul]; exact dvd_mul_right _ _
            have hle : 3 + n ≤ (1 + n) * j := by
              calc 3 + n ≤ 3 + 3 * n := by omega
                _ = (1 + n) * 3 := by ring
                _ ≤ (1 + n) * j := Nat.mul_le_mul_left (1 + n) hj3
            exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow p hle) hdvd_Mj) _
        obtain ⟨q_tail, hq_tail⟩ := hdvd_tail
        refine ⟨r + q_tail, ?_⟩
        change (1 + M) ^ p = 1 + p ^ (1 + (n + 1)) * (1 + p * (r + q_tail))
        rw [hexp, hq_tail]
        dsimp [M]
        rw [show 3 + n = (2 + n) + 1 by omega, show 1 + (n + 1) = 2 + n by omega,
          pow_succ p (2 + n), show 2 + n = (1 + n) + 1 by omega, pow_succ' p (1 + n)]
        ring

/-- Every prime `p ≥ 2` admits the canonical pro-`p` LTE unit chart `(canonicalC p, canonicalG p)`. -/
theorem canonical_chart_all_primes (p : ℕ) [Fact p.Prime] :
    FrickeInterpolation.Chart p (canonicalC p) (canonicalG p) := by
  intro n
  have hp := Fact.out (p := p.Prime)
  have h1 : (↑(canonicalG p) : ZMod (p ^ (canonicalC p + n))) ^ (p ^ n) = 1 := by
    rw [← Nat.cast_pow, (binomial_lte_all_primes p n).choose_spec]
    simp
  apply IsPrimitiveRoot.iff_orderOf.mpr
  obtain ⟨k, _, e⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one h1)
  by_cases he : k = n
  · rwa [he] at e
  have h0 := orderOf_dvd_iff_pow_eq_one.mp
    (show orderOf (↑(canonicalG p) : ZMod (p ^ (canonicalC p + n))) ∣ p ^ k by rw [e])
  obtain ⟨r, hr⟩ := binomial_lte_all_primes p k
  rw [← Nat.cast_pow, hr, Nat.cast_add, Nat.cast_one, add_eq_left,
    ZMod.natCast_eq_zero_iff] at h0
  have h2 := dvd_trans (pow_dvd_pow p (show canonicalC p + k + 1 ≤ canonicalC p + n by omega)) h0
  rw [pow_succ, Nat.mul_dvd_mul_iff_left (pow_pos hp.pos _)] at h2
  have h3 := (Nat.dvd_add_left (dvd_mul_right p r)).mp h2
  exact False.elim (hp.not_dvd_one h3)

private lemma int_pow_p_pow_dvd_sub {p : ℕ} [Fact p.Prime] {a b : ℤ}
    (hab : (p : ℤ) ∣ a - b) (n : ℕ) :
    ((p : ℤ) ^ (n + 1)) ∣ a ^ (p ^ n) - b ^ (p ^ n) := by
  induction n with
  | zero => simpa using hab
  | succ n ih =>
      let A : ℤ := a ^ (p ^ n)
      let B : ℤ := b ^ (p ^ n)
      have hAB_pow : a ^ (p ^ (n + 1)) - b ^ (p ^ (n + 1)) = A ^ p - B ^ p := by
        dsimp [A, B]
        rw [pow_succ p n, pow_mul, pow_mul]
      rw [hAB_pow, ← geom_sum₂_mul]
      have hp1 : (p : ℤ) ∣ A - B :=
        dvd_trans (by simpa only [pow_one] using pow_dvd_pow (p : ℤ) (Nat.succ_pos n)) ih
      have hmod : (A : ZMod p) = (B : ZMod p) := by
        apply sub_eq_zero.mp
        rw [← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact hp1
      have hsum_dvd : (p : ℤ) ∣ ∑ i ∈ Finset.range p, A ^ i * B ^ (p - 1 - i) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sum]
        have hterm : ∀ i ∈ Finset.range p,
            ((A ^ i * B ^ (p - 1 - i) : ℤ) : ZMod p) = (B : ZMod p) ^ (p - 1) := by
          intro i hi
          rw [Finset.mem_range] at hi
          push_cast
          rw [hmod, ← pow_add, show i + (p - 1 - i) = p - 1 by omega]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ZMod.natCast_self, zero_mul]
      rw [pow_succ' (p : ℤ) (n + 1)]
      exact mul_dvd_mul hsum_dvd ih

def rawLift (p n : ℕ) (x : ZMod (p ^ canonicalC p)) :
    ZMod (p ^ (canonicalC p + n)) :=
  (x.val : ZMod (p ^ (canonicalC p + n))) ^ (p ^ n)

lemma rawLift_intCast {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (n : ℕ) (k : ℤ) :
    rawLift p n (k : ZMod (p ^ canonicalC p)) =
      (k : ZMod (p ^ (canonicalC p + n))) ^ (p ^ n) := by
  have hc : canonicalC p = 1 := by unfold canonicalC; exact ite_eq_right hp2
  have hpc : p ^ canonicalC p = p := by rw [hc, pow_one]
  have hpcn : p ^ (canonicalC p + n) = p ^ (n + 1) := by rw [hc, Nat.add_comm]
  unfold rawLift
  have h1 : (((((k : ZMod (p ^ canonicalC p)).val : ℕ) : ℤ) - k : ℤ) :
      ZMod (p ^ canonicalC p)) = 0 := by simp
  have hdvd1 : (p : ℤ) ∣ (((k : ZMod (p ^ canonicalC p)).val : ℕ) : ℤ) - k :=
    dvd_trans (by simp [hpc]) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ canonicalC p)).mp h1)
  have hdvdn : ((p ^ (canonicalC p + n) : ℕ) : ℤ) ∣
      (((k : ZMod (p ^ canonicalC p)).val : ℕ) : ℤ) ^ (p ^ n) - k ^ (p ^ n) := by
    rw [hpcn]
    simpa using int_pow_p_pow_dvd_sub hdvd1 n
  have hz0 : ((((((k : ZMod (p ^ canonicalC p)).val : ℕ) : ℤ) ^ (p ^ n) -
      k ^ (p ^ n) : ℤ) : ZMod (p ^ (canonicalC p + n)))) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ (canonicalC p + n))).mpr hdvdn
  push_cast at hz0
  exact sub_eq_zero.mp hz0

private lemma zmod_pow_p_eq_self {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (x : ZMod (p ^ canonicalC p)) : x ^ p = x := by
  have hpc : p ^ canonicalC p = p := by
    rw [show canonicalC p = 1 by unfold canonicalC; exact ite_eq_right hp2, pow_one]
  let e : ZMod (p ^ canonicalC p) ≃+* ZMod p := ZMod.ringEquivCongr hpc
  apply e.injective
  rw [map_pow, ZMod.pow_card]

def rawLiftMonoidHom {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (n : ℕ) :
    ZMod (p ^ canonicalC p) →* ZMod (p ^ (canonicalC p + n)) where
  toFun := rawLift p n
  map_one' := by
    have h1 := rawLift_intCast hp2 n 1
    simpa using h1
  map_mul' x y := by
    have hx : rawLift p n x = ((x.val : ℤ) : ZMod (p ^ (canonicalC p + n))) ^ (p ^ n) := by
      unfold rawLift; simp
    have hy : rawLift p n y = ((y.val : ℤ) : ZMod (p ^ (canonicalC p + n))) ^ (p ^ n) := by
      unfold rawLift; simp
    have hxy : x * y = (((x.val : ℤ) * (y.val : ℤ) : ℤ) : ZMod (p ^ canonicalC p)) := by simp
    rw [hxy, rawLift_intCast hp2 n ((x.val : ℤ) * (y.val : ℤ)), hx, hy]
    push_cast
    rw [mul_pow]

lemma units_zmod_four_cases : ∀ u : (ZMod 4)ˣ, u = 1 ∨ u = -1 := by decide

lemma units_zmod_three_cases : ∀ u : (ZMod 3)ˣ, u = 1 ∨ u = -1 := by decide

/-- Canonical multiplicative tame section
`tameSection p n : (ZMod (p ^ canonicalC p))ˣ →* (ZMod (p ^ (canonicalC p + n)))ˣ`
splitting the reduction map `ZMod.unitsMap` for **every** prime `p ≥ 2` and level `n ≥ 0`
(`±1` at `p = 2`, Teichmüller `p^n`-th power lift at odd primes `p ≥ 3`). -/
def tameSection (p n : ℕ) [Fact p.Prime] :
    (ZMod (p ^ canonicalC p))ˣ →* (ZMod (p ^ (canonicalC p + n)))ˣ := by
  classical
  exact if hp2 : p = 2 then
    { toFun := fun τ ↦ if τ = 1 then 1 else -1
      map_one' := by simp
      map_mul' := fun τ₁ τ₂ ↦ by
        subst hp2
        have hne4 : (-1 : (ZMod 4)ˣ) ≠ 1 := by decide
        have hsq4 : (-1 : (ZMod 4)ˣ) * (-1) = 1 := by decide
        rcases units_zmod_four_cases τ₁ with rfl | rfl <;>
          rcases units_zmod_four_cases τ₂ with rfl | rfl
        · simp
        · rw [one_mul, ite_eq_left rfl, one_mul, ite_eq_right hne4]
        · rw [mul_one, ite_eq_left rfl, mul_one, ite_eq_right hne4]
        · rw [hsq4, ite_eq_left rfl, ite_eq_right hne4]
          apply Units.ext
          push_cast
          ring }
  else
    Units.map (rawLiftMonoidHom hp2 n)

lemma tameSection_reduce (p n : ℕ) [Fact p.Prime] (τ : (ZMod (p ^ canonicalC p))ˣ) :
    ZMod.unitsMap (pow_dvd_pow p (Nat.le_add_right (canonicalC p) n))
        (tameSection p n τ) = τ := by
  classical
  unfold tameSection
  split_ifs with hp2
  · subst hp2
    rcases units_zmod_four_cases τ with rfl | rfl
    · simp
    · have hne4 : (-1 : (ZMod 4)ˣ) ≠ 1 := by decide
      simp only [MonoidHom.coe_mk, OneHom.coe_mk, ite_eq_right hne4]
      apply Units.ext
      simp [ZMod.unitsMap]
  · apply Units.ext
    change ZMod.castHom (pow_dvd_pow p (Nat.le_add_right (canonicalC p) n))
        (ZMod (p ^ canonicalC p)) (rawLift p n τ.1) = τ.1
    unfold rawLift
    rw [map_pow, map_natCast, ZMod.natCast_zmod_val]
    have hpow : ∀ m : ℕ, (τ.1 : ZMod (p ^ canonicalC p)) ^ (p ^ m) = τ.1 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ p m, pow_mul, ih, zmod_pow_p_eq_self hp2]
    exact hpow n

lemma tameSection_step (p n : ℕ) [Fact p.Prime] (τ : (ZMod (p ^ canonicalC p))ˣ) :
    ZMod.unitsMap (pow_dvd_pow p (Nat.le_succ (canonicalC p + n)))
        (tameSection p (n + 1) τ) = tameSection p n τ := by
  classical
  unfold tameSection
  split_ifs with hp2
  · by_cases h1 : τ = 1
    · simp [h1]
    · simp only [MonoidHom.coe_mk, OneHom.coe_mk, ite_eq_right h1]
      apply Units.ext
      simp [ZMod.unitsMap]
  · apply Units.ext
    change ZMod.castHom (pow_dvd_pow p (Nat.le_succ (canonicalC p + n)))
        (ZMod (p ^ (canonicalC p + n))) (rawLift p (n + 1) τ.1) = rawLift p n τ.1
    have hxp : (((τ.1.val : ℤ) ^ p : ℤ) : ZMod (p ^ canonicalC p)) = τ.1 := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      exact zmod_pow_p_eq_self hp2 τ.1
    have hlift := rawLift_intCast hp2 n ((τ.1.val : ℤ) ^ p)
    rw [hxp] at hlift
    rw [hlift]
    unfold rawLift
    rw [map_pow, map_natCast]
    push_cast
    rw [← pow_mul, ← pow_succ' p n]

lemma tameSection_neg_one (p n : ℕ) [Fact p.Prime] :
    tameSection p n (-1) = -1 := by
  classical
  have hp : p.Prime := Fact.out
  unfold tameSection
  split_ifs with hp2
  · subst hp2
    have hne4 : (-1 : (ZMod 4)ˣ) ≠ 1 := by decide
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, ite_eq_right hne4]
  · apply Units.ext
    change rawLift p n (-1 : ZMod (p ^ canonicalC p)) = -1
    have h1 := rawLift_intCast hp2 n (-1)
    simpa [((hp.odd_of_ne_two hp2).pow (n := n)).neg_one_pow] using h1

/-- All-units multiplicative tame-wild coordinate map
`(τ, x) ↦ tameSection p n τ · (1 + p^{c(p)})^x ∈ (ZMod (p ^ (canonicalC p + n)))ˣ`. -/
def tameCoord (p n : ℕ) [Fact p.Prime]
    (z : (ZMod (p ^ canonicalC p))ˣ × ZMod (p ^ n)) :
    (ZMod (p ^ (canonicalC p + n)))ˣ :=
  tameSection p n z.1 * ((canonical_chart_all_primes p).unit z.2).unit

lemma tameCoord_one (p n : ℕ) [Fact p.Prime] :
    tameCoord p n (1, 0) = 1 := by
  unfold tameCoord
  rw [map_one, one_mul]
  apply Units.ext
  change FrickeInterpolation.coord (canonicalG p) (canonicalC p) (0 : ZMod (p ^ n)) = 1
  simp [FrickeInterpolation.coord]

lemma tameCoord_mul (p n : ℕ) [Fact p.Prime]
    (τ₁ τ₂ : (ZMod (p ^ canonicalC p))ˣ) (x₁ x₂ : ZMod (p ^ n)) :
    tameCoord p n (τ₁ * τ₂, x₁ + x₂) =
      tameCoord p n (τ₁, x₁) * tameCoord p n (τ₂, x₂) := by
  apply Units.ext
  unfold tameCoord
  rw [map_mul]
  push_cast
  have hmul := (canonical_chart_all_primes p).mul x₁ x₂
  have hu1 : (((canonical_chart_all_primes p).unit x₁).unit :
      ZMod (p ^ (canonicalC p + n))) =
      FrickeInterpolation.coord (canonicalG p) (canonicalC p) x₁ :=
    IsUnit.unit_spec _
  have hu2 : (((canonical_chart_all_primes p).unit x₂).unit :
      ZMod (p ^ (canonicalC p + n))) =
      FrickeInterpolation.coord (canonicalG p) (canonicalC p) x₂ :=
    IsUnit.unit_spec _
  have hu12 : (((canonical_chart_all_primes p).unit (x₁ + x₂)).unit :
      ZMod (p ^ (canonicalC p + n))) =
      FrickeInterpolation.coord (canonicalG p) (canonicalC p) (x₁ + x₂) :=
    IsUnit.unit_spec _
  rw [hu1, hu2, hu12, hmul]
  ring

private lemma unitsMap_chart_unit_eq_one (p n : ℕ) [Fact p.Prime] (x : ZMod (p ^ n)) :
    ZMod.unitsMap (pow_dvd_pow p (Nat.le_add_right (canonicalC p) n))
        (((canonical_chart_all_primes p).unit x).unit) = 1 := by
  apply Units.ext
  have hbase := (canonical_chart_all_primes p).base x
  have hu : (((canonical_chart_all_primes p).unit x).unit :
      ZMod (p ^ (canonicalC p + n))) =
      FrickeInterpolation.coord (canonicalG p) (canonicalC p) x :=
    IsUnit.unit_spec _
  change ZMod.castHom (pow_dvd_pow p (Nat.le_add_right (canonicalC p) n))
      (ZMod (p ^ canonicalC p)) (((canonical_chart_all_primes p).unit x).unit :
        ZMod (p ^ (canonicalC p + n))) = 1
  rw [hu]
  simpa [FrickeInterpolation.reduce] using hbase

/-- For **every** prime `p ≥ 2` and every `n : ℕ`, `tameCoord p n` is a bijection onto **all**
units `(ZMod (p ^ (canonicalC p + n)))ˣ`. -/
theorem tameCoord_bijective (p n : ℕ) [Fact p.Prime] :
    Function.Bijective (tameCoord p n) := by
  have hp : p.Prime := Fact.out
  have hc_pos : 0 < canonicalC p := canonicalC_pos p
  let _ : NeZero (p ^ canonicalC p) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let _ : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let _ : NeZero (p ^ (canonicalC p + n)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · rintro ⟨τ₁, x₁⟩ ⟨τ₂, x₂⟩ h
    have hred := congrArg
      (ZMod.unitsMap (pow_dvd_pow p (Nat.le_add_right (canonicalC p) n))) h
    unfold tameCoord at hred
    rw [map_mul, map_mul, tameSection_reduce, tameSection_reduce,
      unitsMap_chart_unit_eq_one, unitsMap_chart_unit_eq_one, mul_one, mul_one] at hred
    subst hred
    unfold tameCoord at h
    have hg_eq : ((canonical_chart_all_primes p).unit x₁).unit =
        ((canonical_chart_all_primes p).unit x₂).unit :=
      mul_left_cancel h
    have hval_eq := congrArg Units.val hg_eq
    rw [IsUnit.unit_spec, IsUnit.unit_spec] at hval_eq
    exact Prod.ext rfl ((canonical_chart_all_primes p).inj n hval_eq)
  · rw [Fintype.card_prod, ZMod.card_units_eq_totient, ZMod.card,
      ZMod.card_units_eq_totient,
      Nat.totient_prime_pow hp hc_pos,
      Nat.totient_prime_pow hp (by omega : 0 < canonicalC p + n)]
    calc p ^ (canonicalC p - 1) * (p - 1) * p ^ n
        = (p ^ (canonicalC p - 1) * p ^ n) * (p - 1) := by ring
      _ = p ^ (canonicalC p - 1 + n) * (p - 1) := by rw [← pow_add]
      _ = p ^ (canonicalC p + n - 1) * (p - 1) := by
          rw [show canonicalC p - 1 + n = canonicalC p + n - 1 by omega]

/-- Canonical equivalence `(ZMod (p ^ canonicalC p))ˣ × ZMod (p ^ n) ≃ (ZMod (p ^ (canonicalC p + n)))ˣ`
covering **all** units at every prime `p ≥ 2` and level `n ≥ 0`. -/
def tameCoordEquiv (p n : ℕ) [Fact p.Prime] :
    (ZMod (p ^ canonicalC p))ˣ × ZMod (p ^ n) ≃ (ZMod (p ^ (canonicalC p + n)))ˣ :=
  Equiv.ofBijective (tameCoord p n) (tameCoord_bijective p n)

/-- Multiplicative tame projection `(ZMod (p ^ (canonicalC p + n)))ˣ →* (ZMod (p ^ canonicalC p))ˣ`. -/
def tameProj (p n : ℕ) :
    (ZMod (p ^ (canonicalC p + n)))ˣ →* (ZMod (p ^ canonicalC p))ˣ :=
  ZMod.unitsMap (pow_dvd_pow p (Nat.le_add_right (canonicalC p) n))

/-- Wild discrete-logarithm projection `(ZMod (p ^ (canonicalC p + n)))ˣ → ZMod (p ^ n)` in the
canonical unit chart `1 + p^{c(p)}`. -/
def wildLog (p n : ℕ) [Fact p.Prime]
    (u : (ZMod (p ^ (canonicalC p + n)))ˣ) : ZMod (p ^ n) :=
  ((tameCoordEquiv p n).symm u).2

lemma tameProj_tameCoord (p n : ℕ) [Fact p.Prime]
    (τ : (ZMod (p ^ canonicalC p))ˣ) (x : ZMod (p ^ n)) :
    tameProj p n (tameCoord p n (τ, x)) = τ := by
  unfold tameProj tameCoord
  rw [map_mul, tameSection_reduce, unitsMap_chart_unit_eq_one, mul_one]

lemma wildLog_tameCoord (p n : ℕ) [Fact p.Prime]
    (τ : (ZMod (p ^ canonicalC p))ˣ) (x : ZMod (p ^ n)) :
    wildLog p n (tameCoord p n (τ, x)) = x := by
  unfold wildLog
  change ((tameCoordEquiv p n).symm (tameCoordEquiv p n (τ, x))).2 = x
  rw [Equiv.symm_apply_apply]

lemma wildLog_one (p n : ℕ) [Fact p.Prime] :
    wildLog p n 1 = 0 := by
  rw [← tameCoord_one p n, wildLog_tameCoord]

lemma wildLog_mul (p n : ℕ) [Fact p.Prime]
    (u₁ u₂ : (ZMod (p ^ (canonicalC p + n)))ˣ) :
    wildLog p n (u₁ * u₂) = wildLog p n u₁ + wildLog p n u₂ := by
  obtain ⟨⟨τ₁, x₁⟩, rfl⟩ := (tameCoord_bijective p n).2 u₁
  obtain ⟨⟨τ₂, x₂⟩, rfl⟩ := (tameCoord_bijective p n).2 u₂
  rw [← tameCoord_mul, wildLog_tameCoord, wildLog_tameCoord, wildLog_tameCoord]

lemma stdAddChar_ne_zero {m : ℕ} [NeZero m] (a : ZMod m) :
    ZMod.stdAddChar a ≠ 0 := by
  intro h0
  have hn : ‖ZMod.stdAddChar a‖ = 1 := SplitSymbol.char_norm a
  rw [h0, norm_zero] at hn
  exact zero_ne_one hn

/-- The full multiplicative Dirichlet character
`χ_{η, u_idx} : (ZMod (p ^ (canonicalC p + m)))ˣ →* ℂˣ` attached to a tame character
`η : (ZMod (p ^ canonicalC p))ˣ →* ℂˣ` and wild frequency `u_idx : ZMod (p ^ m)`:
`χ_{η, u_idx}(tameSection(τ) · (1 + p^{c(p)})^x) = η(τ) · e(x · u_idx / p^m)`. -/
def fullTwistChar (p : ℕ) [Fact p.Prime]
    (η : (ZMod (p ^ canonicalC p))ˣ →* ℂˣ)
    (m : ℕ) (u_idx : ZMod (p ^ m)) :
    (ZMod (p ^ (canonicalC p + m)))ˣ →* ℂˣ :=
  let _ : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  { toFun := fun u ↦
      η (tameProj p m u) *
        Units.mk0 (ZMod.stdAddChar (wildLog p m u * u_idx))
          (stdAddChar_ne_zero (wildLog p m u * u_idx))
    map_one' := by
      rw [map_one, map_one, one_mul, wildLog_one, zero_mul]
      apply Units.ext
      simp
    map_mul' := fun u₁ u₂ ↦ by
      apply Units.ext
      simp only [Units.val_mul, Units.val_mk0, map_mul, wildLog_mul, add_mul,
        AddChar.map_add_eq_mul]
      ring }

/-- Tame-character-projected modular-symbol table on `ZMod (p ^ n)` attached to
`f : CuspForm (Gamma0 N) 2`, Fricke sign `w`, and tame character
`η : (ZMod (p ^ canonicalC p))ˣ →* ℂˣ` (Sprung 2017, Example 2.9 & Theorem 8.5). -/
def tameCuspTable (p N : ℕ) [Fact p.Prime] [NeZero N]
    (f : CuspForm (Gamma0 N) 2) (w : ℂ)
    (η : (ZMod (p ^ canonicalC p))ˣ →* ℂˣ) : Table p ℂ :=
  fun n x ↦
    let _ : NeZero (p ^ (canonicalC p + n)) :=
      ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    ∑ τ : (ZMod (p ^ canonicalC p))ˣ,
      (η τ : ℂ) *
        FrickeInterpolation.raw (FrickeForms.coeffs f) (FrickeForms.kappa N) w
          (FrickeInterpolation.fricke N (p ^ (canonicalC p + n)))
          ((tameCoord p n (τ, x) : (ZMod (p ^ (canonicalC p + n)))ˣ) :
            ZMod (p ^ (canonicalC p + n)))

/-- Complete all-units character-twisted modular-symbol sum over `(ℤ / p^{c(p) + m} ℤ)ˣ`
weighted by the multiplicative Dirichlet character `fullTwistChar p η m u_idx`. -/
def fullCharacterTwistSum (p N : ℕ) [Fact p.Prime] [NeZero N]
    (f : CuspForm (Gamma0 N) 2) (w : ℂ)
    (η : (ZMod (p ^ canonicalC p))ˣ →* ℂˣ)
    (m : ℕ) (u_idx : ZMod (p ^ m)) : ℂ :=
  let _ : NeZero (p ^ (canonicalC p + m)) :=
    ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  ∑ u : (ZMod (p ^ (canonicalC p + m)))ˣ,
    (fullTwistChar p η m u_idx u : ℂ) *
      FrickeInterpolation.raw (FrickeForms.coeffs f) (FrickeForms.kappa N) w
        (FrickeInterpolation.fricke N (p ^ (canonicalC p + m)))
        (u : ZMod (p ^ (canonicalC p + m)))

/-- Exact all-units Fourier identity: for **every** prime `p ≥ 2`, tame character `η`, level `m`,
and frequency `u_idx : ZMod (p ^ m)`, `dft (tameCuspTable p N f w η m) u_idx` equals the complete
Dirichlet-character modular-symbol sum `fullCharacterTwistSum p N f w η m u_idx` over **all**
units `(ZMod (p ^ (canonicalC p + m)))ˣ`. -/
theorem dft_tameCuspTable_eq_fullCharacterTwistSum
    (p N : ℕ) [Fact p.Prime] [NeZero N]
    (f : CuspForm (Gamma0 N) 2) (w : ℂ)
    (η : (ZMod (p ^ canonicalC p))ˣ →* ℂˣ)
    (m : ℕ) (u_idx : ZMod (p ^ m)) :
    let _ : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    FrickeInterpolation.dft (tameCuspTable p N f w η m) u_idx =
      fullCharacterTwistSum p N f w η m u_idx := by
  have hp : p.Prime := Fact.out
  let _ : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let _ : NeZero (p ^ canonicalC p) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let _ : NeZero (p ^ (canonicalC p + m)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  unfold FrickeInterpolation.dft tameCuspTable fullCharacterTwistSum
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (tameCoordEquiv p m) _ _ fun ⟨τ, x⟩ ↦ ?_
  have heq : (tameCoordEquiv p m (τ, x) : (ZMod (p ^ (canonicalC p + m)))ˣ) =
      tameCoord p m (τ, x) := rfl
  rw [heq]
  have hchar : ((fullTwistChar p η m u_idx (tameCoord p m (τ, x)) : ℂˣ) : ℂ) =
      (η τ : ℂ) * ZMod.stdAddChar (x * u_idx) := by
    unfold fullTwistChar
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mul, Units.val_mk0,
      tameProj_tameCoord, wildLog_tameCoord]
  rw [hchar]
  ring

/-- Implication from positivity `0 < C`, normalization `coeff 1 (qExpansion 1 f) = 1`, and
textbook Fourier growth `‖c_m(f)‖^8 ≤ C^8 · m^5` (`m ≠ 0`) on `qExpansion 1 f` to
`SplitSymbol.Coeff (FrickeForms.coeffs f) C`. -/
lemma coeff_of_qExpansion_growth {N : ℕ} [NeZero N] {f : CuspForm (Gamma0 N) 2} {C : ℝ}
    (hC : 0 < C)
    (hnorm : coeff 1 (qExpansion 1 f) = 1)
    (hgrow : ∀ m : ℕ, m ≠ 0 → ‖coeff m (qExpansion 1 f)‖ ^ 8 ≤ C ^ 8 * (m : ℝ) ^ 5) :
    SplitSymbol.Coeff (FrickeForms.coeffs f) C := by
  refine ⟨hC, ?_, ?_⟩
  · unfold FrickeForms.coeffs
    rw [Nat.zero_add, hnorm, Nat.cast_zero, zero_add, div_one]
  · intro n
    unfold FrickeForms.coeffs
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hnorm_den : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
      have h1 : ((n + 1 : ℕ) : ℂ) = (n : ℂ) + 1 := by push_cast; rfl
      rw [← h1, Complex.norm_natCast]
      push_cast; rfl
    rw [norm_div, hnorm_den, div_pow]
    have hm := hgrow (n + 1) (Nat.succ_ne_zero n)
    rw [Nat.cast_add, Nat.cast_one] at hm
    have hpow8 : (((n : ℝ) + 1) ^ 8)⁻¹ * ((n : ℝ) + 1) ^ 3 = (((n : ℝ) + 1) ^ 5)⁻¹ := by
      field_simp [hn1_pos.ne']
    calc ‖coeff (n + 1) (qExpansion 1 f)‖ ^ 8 / ((n : ℝ) + 1) ^ 8 * ((n : ℝ) + 1) ^ 3
        = ‖coeff (n + 1) (qExpansion 1 f)‖ ^ 8 * ((((n : ℝ) + 1) ^ 8)⁻¹ * ((n : ℝ) + 1) ^ 3) := by
          rw [div_eq_mul_inv, mul_assoc]
      _ = ‖coeff (n + 1) (qExpansion 1 f)‖ ^ 8 * (((n : ℝ) + 1) ^ 5)⁻¹ := by rw [hpow8]
      _ ≤ (C ^ 8 * ((n : ℝ) + 1) ^ 5) * (((n : ℝ) + 1) ^ 5)⁻¹ :=
          mul_le_mul_of_nonneg_right hm (by positivity)
      _ = C ^ 8 := by field_simp [hn1_pos.ne']

/-- Finite `ℤ`-span of `tameCuspTable p N f w η` across **all** primes `p ≥ 2` and **all** tame
characters `η : (ZMod (p ^ canonicalC p))ˣ →* ℂˣ`. -/
lemma tameCuspTable_finite_span {p N : ℕ} [Fact p.Prime] [NeZero N]
    {f : CuspForm (Gamma0 N) 2} {C : ℝ} {w : ℂ}
    (hf : FrickeForms.Fricke f w)
    (ha : SplitSymbol.Coeff (FrickeForms.coeffs f) C)
    (hN : ¬ p ∣ N)
    (η : (ZMod (p ^ canonicalC p))ˣ →* ℂˣ) :
    ∃ S_η : Set ℂ, S_η.Finite ∧
      ∀ n x, tameCuspTable p N f w η n x ∈ Submodule.span ℤ S_η := by
  have hp : p.Prime := Fact.out
  let _ : NeZero (p ^ canonicalC p) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨S₀, hS₀, hb, hP⟩ := SymbolPeriods.period_span f ha (SymbolPeriods.offset f w)
  let S_η : Set ℂ :=
    Set.image2 (fun (τ : (ZMod (p ^ canonicalC p))ˣ) (s : ℂ) ↦ (η τ : ℂ) * s) Set.univ S₀
  have hS_η_fin : S_η.Finite := Set.Finite.image2 _ Set.finite_univ hS₀
  refine ⟨S_η, hS_η_fin, fun n x ↦ ?_⟩
  let _ : NeZero (p ^ (canonicalC p + n)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  unfold tameCuspTable
  refine Submodule.sum_mem _ fun τ _ ↦ ?_
  let u_val : ZMod (p ^ (canonicalC p + n)) := (tameCoord p n (τ, x)).1
  have hu_unit : IsUnit u_val := (tameCoord p n (τ, x)).isUnit
  obtain ⟨γ, hγ⟩ :=
    SymbolPeriods.representative hf ha (FrickeInterpolation.fr_unit hN (canonicalC p + n)) hu_unit
  have hraw_mem :
      FrickeInterpolation.raw (FrickeForms.coeffs f) (FrickeForms.kappa N) w
        (FrickeInterpolation.fricke N (p ^ (canonicalC p + n))) u_val ∈
          Submodule.span ℤ S₀ := by
    rw [hγ]
    exact Submodule.add_mem _ (hP γ) hb
  refine Submodule.span_induction
    (p := fun z _ ↦ (η τ : ℂ) * z ∈ Submodule.span ℤ S_η)
    ?_ ?_ ?_ ?_ hraw_mem
  · intro s hs
    exact Submodule.subset_span ⟨τ, Set.mem_univ τ, s, hs, rfl⟩
  · rw [mul_zero]; exact Submodule.zero_mem _
  · intro y₁ y₂ _ _ ih₁ ih₂
    rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
  · intro r y _ ihy
    rw [zsmul_eq_mul, mul_left_comm, ← zsmul_eq_mul]
    exact Submodule.smul_mem _ r ihy

/-- Complex-eigenvalue Hecke `T_p` distribution relation on `tameCuspTable p N f w η` for **every**
prime `p ≥ 2` (`¬ p ∣ N`) and **every** tame character `η`. -/
lemma tameCuspTable_distribution {p N : ℕ} [Fact p.Prime] [NeZero N]
    {f : CuspForm (Gamma0 N) 2} {C : ℝ} {w a_p : ℂ}
    (ha : SplitSymbol.Coeff (FrickeForms.coeffs f) C)
    (hN : ¬ p ∣ N)
    (η : (ZMod (p ^ canonicalC p))ˣ →* ℂˣ)
    (hhecke : ∀ m : ℕ, m ≠ 0 →
      coeff (p * m) (qExpansion 1 f) =
        a_p * coeff m (qExpansion 1 f) -
          if p ∣ m then (p : ℂ) * coeff (m / p) (qExpansion 1 f) else 0) :
    HeckeTrace.Distribution p a_p (tameCuspTable p N f w η) := by
  have hp : p.Prime := Fact.out
  have hp_C_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  let _ : NeZero (p ^ canonicalC p) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hpad : ∀ k : ℕ, (p : ℂ) * HeckeTrace.pad (FrickeForms.coeffs f) (p * k) =
      a_p * HeckeTrace.pad (FrickeForms.coeffs f) k -
        if p ∣ k then HeckeTrace.pad (FrickeForms.coeffs f) (k / p) else 0 := by
    intro k
    cases k with
    | zero => simp [HeckeTrace.pad]
    | succ m =>
        have hm_ne : m + 1 ≠ 0 := Nat.succ_ne_zero m
        have hm_C_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_ne
        have hpm_pos : 0 < p * (m + 1) := Nat.mul_pos hp.pos (Nat.succ_pos m)
        obtain ⟨r_pm, hr_pm⟩ := Nat.exists_eq_succ_of_ne_zero hpm_pos.ne'
        have hpad_lhs : (p : ℂ) * HeckeTrace.pad (FrickeForms.coeffs f) (p * (m + 1)) =
            coeff (p * (m + 1)) (qExpansion 1 f) / ((m + 1 : ℕ) : ℂ) := by
          rw [hr_pm]
          change (p : ℂ) * FrickeForms.coeffs f r_pm =
            coeff (r_pm + 1) (qExpansion 1 f) / ((m + 1 : ℕ) : ℂ)
          unfold FrickeForms.coeffs
          have hcast : ((r_pm : ℂ) + 1) = (p : ℂ) * ((m + 1 : ℕ) : ℂ) := by
            have h1 : r_pm + 1 = p * (m + 1) := hr_pm.symm
            exact_mod_cast h1
          rw [hcast]
          field_simp [hp_C_ne, hm_C_ne]
        have hpad_mid : HeckeTrace.pad (FrickeForms.coeffs f) (m + 1) =
            coeff (m + 1) (qExpansion 1 f) / ((m + 1 : ℕ) : ℂ) := by
          unfold HeckeTrace.pad FrickeForms.coeffs
          push_cast; rfl
        rw [hpad_lhs, hpad_mid, hhecke (m + 1) hm_ne]
        split_ifs with hdvd
        · obtain ⟨q_div, hq_div⟩ := hdvd
          have hq_ne : q_div ≠ 0 := fun h0 ↦ hm_ne (by rw [hq_div, h0, mul_zero])
          have hdiv_eq : (m + 1) / p = q_div := by
            rw [hq_div, Nat.mul_div_cancel_left _ hp.pos]
          rw [hdiv_eq]
          obtain ⟨q_pred, hq_pred⟩ := Nat.exists_eq_succ_of_ne_zero hq_ne
          rw [hq_pred]
          change (a_p * coeff (m + 1) (qExpansion 1 f) -
                (p : ℂ) * coeff (q_pred + 1) (qExpansion 1 f)) /
              ((m + 1 : ℕ) : ℂ) =
            a_p * (coeff (m + 1) (qExpansion 1 f) / ((m + 1 : ℕ) : ℂ)) -
              FrickeForms.coeffs f q_pred
          unfold FrickeForms.coeffs
          have hm_cast : ((m + 1 : ℕ) : ℂ) = (p : ℂ) * ((q_pred : ℂ) + 1) := by
            have h1 : m + 1 = p * (q_pred + 1) := by rw [hq_div, hq_pred]
            exact_mod_cast h1
          have hqp_ne : (q_pred : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero q_pred
          rw [hm_cast]
          field_simp [hp_C_ne, hqp_ne]
        · simp [mul_div_assoc]
  have hk_pos : 0 < FrickeForms.kappa N := FrickeForms.kappa_pos N
  have hdist_piece : ∀ {n : ℕ} (x : ZMod (p ^ (n + 1))),
      ∑ y : ZMod p,
          HeckeTrace.piece (FrickeForms.coeffs f) (FrickeForms.kappa N) (HeckeTrace.up x y) =
        a_p * HeckeTrace.piece (FrickeForms.coeffs f) (FrickeForms.kappa N) x -
          HeckeTrace.piece (FrickeForms.coeffs f) (FrickeForms.kappa N) (HeckeTrace.down p n x) := by
    intro n x
    apply (HeckeTrace.orbit_sum ha hk_pos x).unique
    refine (((HeckeTrace.amp_sum ha hk_pos x).mul_left a_p).sub
      (HeckeTrace.down_sum ha hk_pos x)).congr_fun fun j ↦ ?_
    rw [hpad j, sub_mul, mul_assoc]
    rfl
  have hraw_trace : ∀ {n : ℕ} (x : ZMod (p ^ (n + 1))) (hx : IsUnit x),
      ∑ y : ZMod p, FrickeInterpolation.raw (FrickeForms.coeffs f) (FrickeForms.kappa N) w
          (FrickeInterpolation.fricke N _) (HeckeTrace.up x y) =
        a_p * FrickeInterpolation.raw (FrickeForms.coeffs f) (FrickeForms.kappa N) w
            (FrickeInterpolation.fricke N _) x -
          FrickeInterpolation.raw (FrickeForms.coeffs f) (FrickeForms.kappa N) w
            (FrickeInterpolation.fricke N _) (HeckeTrace.down p n x) := by
    intro n x hx
    let fn := fun i ↦ HeckeTrace.inversePoint N (HeckeTrace.up x i)
    have hfn_inj : Function.Injective fn := fun i j he ↦
      HeckeTrace.up_right x
        (HeckeTrace.inverse_inj (HeckeTrace.up_unit hx i) (HeckeTrace.up_unit hx j) hN he)
    have hfn_down :
        ∀ i : ZMod p, HeckeTrace.down p (n + 1) (fn i) = HeckeTrace.inversePoint N x := by
      intro i; dsimp [fn]; rw [HeckeTrace.inverse_down (HeckeTrace.up_unit hx i) hN, HeckeTrace.down_up]
    change ∑ y : ZMod p,
          (HeckeTrace.piece (FrickeForms.coeffs f) (FrickeForms.kappa N) (HeckeTrace.up x y) +
            w * HeckeTrace.piece (FrickeForms.coeffs f) (FrickeForms.kappa N) (fn y)) =
      a_p * (HeckeTrace.piece (FrickeForms.coeffs f) (FrickeForms.kappa N) x +
          w * HeckeTrace.piece (FrickeForms.coeffs f) (FrickeForms.kappa N)
            (HeckeTrace.inversePoint N x)) -
        (HeckeTrace.piece (FrickeForms.coeffs f) (FrickeForms.kappa N) (HeckeTrace.down p n x) +
          w * HeckeTrace.piece (FrickeForms.coeffs f) (FrickeForms.kappa N)
            (HeckeTrace.inversePoint N (HeckeTrace.down p n x)))
    rw [Finset.sum_add_distrib, ← Finset.mul_sum,
      HeckeTrace.spread (HeckeTrace.inversePoint N x) fn hfn_inj hfn_down
        (HeckeTrace.piece (FrickeForms.coeffs f) (FrickeForms.kappa N)),
      hdist_piece x, hdist_piece (HeckeTrace.inversePoint N x), HeckeTrace.inverse_down hx hN]
    ring
  have H := canonical_chart_all_primes p
  intro n x
  unfold tameCuspTable
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [← Finset.mul_sum]
  let fn : ZMod p → ZMod (p ^ (canonicalC p + (n + 2))) :=
    fun i ↦ (tameCoord p (n + 2) (τ, HeckeTrace.up x i)).1
  have hfn_inj : Function.Injective fn := by
    intro i j hij
    have hu : tameCoord p (n + 2) (τ, HeckeTrace.up x i) =
        tameCoord p (n + 2) (τ, HeckeTrace.up x j) := Units.ext hij
    have hpair := (tameCoord_bijective p (n + 2)).1 hu
    exact HeckeTrace.up_right x (congrArg Prod.snd hpair)
  have htame_down : ∀ m : ℕ,
      HeckeTrace.down p (canonicalC p + m) ((tameSection p (m + 1) τ).1) =
        (tameSection p m τ).1 := by
    intro m
    exact congrArg Units.val (tameSection_step p m τ)
  have hcoord_down : ∀ (m : ℕ) (y : ZMod (p ^ (m + 1))),
      HeckeTrace.down p (canonicalC p + m) ((tameCoord p (m + 1) (τ, y)).1) =
        (tameCoord p m (τ, HeckeTrace.down p m y)).1 := by
    intro m y
    unfold tameCoord
    push_cast
    rw [map_mul, htame_down m, IsUnit.unit_spec, IsUnit.unit_spec, HeckeTrace.chart_down H]
  have hfn_down : ∀ i : ZMod p,
      HeckeTrace.down p (canonicalC p + (n + 1)) (fn i) =
        (tameCoord p (n + 1) (τ, x)).1 := by
    intro i
    dsimp [fn]
    rw [hcoord_down (n + 1) (HeckeTrace.up x i), HeckeTrace.down_up]
  let RF (k : ℕ) [NeZero (p ^ k)] (y : ZMod (p ^ k)) :=
    FrickeInterpolation.raw (FrickeForms.coeffs f) (FrickeForms.kappa N) w
      (FrickeInterpolation.fricke N (p ^ k)) y
  let _ : NeZero (p ^ (canonicalC p + (n + 2))) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let _ : NeZero (p ^ (canonicalC p + (n + 1))) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let _ : NeZero (p ^ (canonicalC p + n)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hspread :
      ∑ i : ZMod p, RF (canonicalC p + (n + 2)) (fn i) =
        ∑ i : ZMod p,
          RF (canonicalC p + (n + 2))
            (HeckeTrace.up ((tameCoord p (n + 1) (τ, x)).1) i) :=
    HeckeTrace.spread _ fn hfn_inj hfn_down (RF (canonicalC p + (n + 2)))
  change (η τ : ℂ) * (∑ i : ZMod p, RF (canonicalC p + (n + 2)) (fn i)) =
    a_p * ((η τ : ℂ) * RF (canonicalC p + (n + 1)) ((tameCoord p (n + 1) (τ, x)).1)) -
      (η τ : ℂ) * RF (canonicalC p + n) ((tameCoord p n (τ, HeckeTrace.down p n x)).1)
  rw [hspread]
  dsimp [RF]
  have heq1 : canonicalC p + (n + 1) = (canonicalC p + n) + 1 := (Nat.add_assoc (canonicalC p) n 1).symm
  have heq2 : canonicalC p + (n + 2) = (canonicalC p + n) + 2 := (Nat.add_assoc (canonicalC p) n 2).symm
  have hraw_explicit :
      ∑ y : ZMod p,
          FrickeInterpolation.raw (FrickeForms.coeffs f) (FrickeForms.kappa N) w
            (FrickeInterpolation.fricke N (p ^ (canonicalC p + (n + 2))))
            (HeckeTrace.up ((tameCoord p (n + 1) (τ, x)).1) y) =
        a_p * FrickeInterpolation.raw (FrickeForms.coeffs f) (FrickeForms.kappa N) w
            (FrickeInterpolation.fricke N (p ^ (canonicalC p + (n + 1))))
            ((tameCoord p (n + 1) (τ, x)).1) -
          FrickeInterpolation.raw (FrickeForms.coeffs f) (FrickeForms.kappa N) w
            (FrickeInterpolation.fricke N (p ^ (canonicalC p + n)))
            (HeckeTrace.down p (canonicalC p + n) ((tameCoord p (n + 1) (τ, x)).1)) := by
    have h0 := @hraw_trace (canonicalC p + n)
    convert h0 (cast (congrArg (fun t ↦ ZMod (p ^ t)) heq1) ((tameCoord p (n + 1) (τ, x)).1))
      (by
        have hu := (tameCoord p (n + 1) (τ, x)).isUnit
        clear * - heq1 hu
        cases heq1
        exact hu) using 1
    · clear * - heq1 heq2
      cases heq1
      rfl
    · clear * - heq1
      cases heq1
      rfl
  rw [hraw_explicit, hcoord_down n x]
  ring

private lemma sign_eta_neg_one {p : ℕ} [Fact p.Prime]
    (η : (ZMod (p ^ canonicalC p))ˣ →* ℂˣ) :
    FrickeInterpolation.Sign ((η (-1) : ℂˣ) : ℂ) := by
  have hsq : ((-1 : (ZMod (p ^ canonicalC p))ˣ) * (-1)) = 1 := by simp
  have hη : ((η (-1) : ℂˣ) : ℂ) * ((η (-1) : ℂˣ) : ℂ) = 1 := by
    rw [← Units.val_mul, ← map_mul, hsq, map_one, Units.val_one]
  have hsub : (((η (-1) : ℂˣ) : ℂ) - 1) * (((η (-1) : ℂˣ) : ℂ) + 1) = 0 := by
    linear_combination hη
  rcases mul_eq_zero.mp hsub with h1 | h2
  · exact Or.inl (sub_eq_zero.mp h1)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h2)

/-- At `p ∈ {2, 3}`, `(ZMod (p ^ canonicalC p))ˣ = {1, -1}`, so `tameCuspTable p N f w η`
coincides identically with `PeriodLift.cuspTable` for sign `e = η(-1) ∈ {±1}`. -/
lemma tameCuspTable_eq_cuspTable_of_two_or_three {p N : ℕ} [Fact p.Prime] [NeZero N]
    (hp : p = 2 ∨ p = 3)
    (f : CuspForm (Gamma0 N) 2) (w : ℂ)
    (η : (ZMod (p ^ canonicalC p))ˣ →* ℂˣ) (n : ℕ) (x : ZMod (p ^ n)) :
    tameCuspTable p N f w η n x =
      PeriodLift.cuspTable p (FrickeForms.coeffs f) (FrickeForms.kappa N) w
        ((η (-1) : ℂˣ) : ℂ) N (canonicalG p) (canonicalC p) n x := by
  have huniv : (Finset.univ : Finset (ZMod (p ^ canonicalC p))ˣ) = {1, -1} ∧
      (1 : (ZMod (p ^ canonicalC p))ˣ) ≠ -1 := by
    rcases hp with rfl | rfl
    · refine ⟨?_, by decide⟩
      ext u
      change u ∈ (Finset.univ : Finset (ZMod 4)ˣ) ↔ u ∈ ({1, -1} : Finset (ZMod 4)ˣ)
      rcases units_zmod_four_cases u with rfl | rfl <;> simp
    · refine ⟨?_, by decide⟩
      ext u
      change u ∈ (Finset.univ : Finset (ZMod 3)ˣ) ↔ u ∈ ({1, -1} : Finset (ZMod 3)ˣ)
      rcases units_zmod_three_cases u with rfl | rfl <;> simp
  unfold tameCuspTable PeriodLift.cuspTable FrickeInterpolation.baseValues
    FrickeInterpolation.values FrickeInterpolation.parity
  dsimp only
  rw [huniv.1, Finset.sum_pair huniv.2]
  have ht1 : ((tameCoord p n (1, x) : (ZMod (p ^ (canonicalC p + n)))ˣ) :
      ZMod (p ^ (canonicalC p + n))) =
      FrickeInterpolation.coord (canonicalG p) (canonicalC p) x := by
    unfold tameCoord
    rw [map_one, one_mul, IsUnit.unit_spec]
  have htm1 : ((tameCoord p n (-1, x) : (ZMod (p ^ (canonicalC p + n)))ˣ) :
      ZMod (p ^ (canonicalC p + n))) =
      -FrickeInterpolation.coord (canonicalG p) (canonicalC p) x := by
    unfold tameCoord
    rw [tameSection_neg_one]
    push_cast
    rw [neg_one_mul, IsUnit.unit_spec]
  rw [map_one, Units.val_one, one_mul, ht1, htm1]

/-- Unconditional discharge of the nonzero-twist premise at `p ∈ {2, 3}` via
`FrickeForms.primitive_nonvanishing`. -/
theorem exists_nonzero_fullCharacterTwistSum_of_two_or_three
    {p N : ℕ} [Fact p.Prime] [NeZero N] (hp : p = 2 ∨ p = 3) (hN : ¬ p ∣ N)
    {w : ℂ} (hw : FrickeInterpolation.Sign w)
    {f : CuspForm (Gamma0 N) 2} (hf_fricke : FrickeForms.Fricke f w)
    {C : ℝ} (ha_coeff : SplitSymbol.Coeff (FrickeForms.coeffs f) C)
    (η : (ZMod (p ^ canonicalC p))ˣ →* ℂˣ) :
    ∃ (m₀ : ℕ) (u₀ : ZMod (p ^ (m₀ + 1))), IsUnit u₀ ∧
      fullCharacterTwistSum p N f w η (m₀ + 1) u₀ ≠ 0 := by
  have hsmall : FrickeInterpolation.Small p (canonicalC p) := by
    rcases hp with rfl | rfl
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  have H := canonical_chart_all_primes p
  have he := sign_eta_neg_one η
  obtain ⟨K, hK⟩ := FrickeForms.primitive_nonvanishing hsmall H hf_fricke ha_coeff hw he hN 0
  obtain ⟨u₀, hu₀, hdft_ne⟩ := hK K (le_refl K) (9 + 0 + 64 * K) rfl
  refine ⟨9 + 0 + 64 * K, u₀, hu₀, ?_⟩
  rw [← dft_tameCuspTable_eq_fullCharacterTwistSum]
  have hfun : tameCuspTable p N f w η (9 + 0 + 64 * K + 1) =
      PeriodLift.cuspTable p (FrickeForms.coeffs f) (FrickeForms.kappa N) w
        ((η (-1) : ℂˣ) : ℂ) N (canonicalG p) (canonicalC p) (9 + 0 + 64 * K + 1) := by
    ext x
    exact tameCuspTable_eq_cuspTable_of_two_or_three hp f w η _ x
  rw [hfun]
  exact hdft_ne

/-- Non-triviality equivalence: for a positive-slope bounded signed interpolant `V`,
`(coeff · (-V.1)) ≠ 0 ∨ (coeff · (-V.2)) ≠ 0` holds if and only if at least one primitive
cyclotomic twisted sum `dft (F (n + 1)) u_idx` is nonzero. -/
lemma seriesPair_nonvanishing_iff_exists_dft_ne_zero {p : ℕ} [Fact p.Prime]
    {F : Table p ℂ} {ι : ℂ →+* ℂ_[p]} {a' : ℂ_[p]} (ha_lt : ‖a'‖ < 1)
    {V : SeriesPair p} (hI : InterpolationPos F ι a' V) :
    ((fun k ↦ coeff k (-V.1)) ≠ 0 ∨ (fun k ↦ coeff k (-V.2)) ≠ 0) ↔
      ∃ (n : ℕ) (u_idx : ZMod (p ^ (n + 1))), IsUnit u_idx ∧
        FrickeInterpolation.dft (F (n + 1)) u_idx ≠ 0 := by
  have hcoeff_iff : ((fun k ↦ coeff k (-V.1)) ≠ 0 ∨ (fun k ↦ coeff k (-V.2)) ≠ 0) ↔ V ≠ 0 := by
    constructor
    · rintro (h1 | h2) hV0
      · apply h1; subst hV0; ext k; simp
      · apply h2; subst hV0; ext k; simp
    · intro hV
      by_contra! hboth
      apply hV
      apply Prod.ext
      · apply neg_eq_zero.mp; ext k; simpa using congrFun hboth.1 k
      · apply neg_eq_zero.mp; ext k; simpa using congrFun hboth.2 k
  rw [hcoeff_iff]
  constructor
  · intro hV_ne
    by_contra! hall0
    apply hV_ne
    have h0_interp : InterpolationPos F ι a' 0 := by
      refine ⟨⟨0, fun _ ↦ by simp⟩, fun n u_idx hu ↦ ?_⟩
      rw [hall0 n u_idx hu, map_zero]
      have hprod0 : ∀ m : ℕ, CuspSigned.product p a' 0 m = (0, 0) := by
        intro m
        induction m with
        | zero => simp [CuspSigned.product]
        | succ m ih => simp [CuspSigned.product, ih]
      rw [hprod0 (n + 1)]
      exact ⟨by simp [CuspSigned.At], by simp [CuspSigned.At]⟩
    exact interpolationPos_unique ha_lt hI h0_interp
  · rintro ⟨n, u_idx, hu, hdft_ne⟩ hV0
    subst hV0
    have heq := uniformValuationP_eq_dft_of_interpolationPos hI n u_idx hu
    have hP0 : UniformValuation.P a' 1 (ι (ZMod.stdAddChar u_idx)) n
        (fun k ↦ coeff k (-(0 : SeriesPair p).1))
        (fun k ↦ coeff k (-(0 : SeriesPair p).2)) = 0 := by
      have hf0 : (fun k ↦ coeff k (-(0 : SeriesPair p).1)) = 0 := by ext k; simp
      have hg0 : (fun k ↦ coeff k (-(0 : SeriesPair p).2)) = 0 := by ext k; simp
      rw [hf0, hg0]
      simp [UniformValuation.P, UniformWeights.top, UniformWeights.bot,
        TailEstimate.value, TailEstimate.term]
    rw [hP0] at heq
    exact ((map_ne_zero ι).mpr hdft_ne) heq.symm

lemma positive_slope_of_norm_lt_one {p : ℕ} [Fact p.Prime] {a' : ℂ_[p]}
    (ha_nz : a' ≠ 0) (ha_lt : ‖a'‖ < 1) :
    0 < RootValues.v a' := by
  have h1 : RootValues.v (1 : ℂ_[p]) < RootValues.v a' :=
    (RootValues.vlt one_ne_zero ha_nz).mpr (by simpa using ha_lt)
  have hv1 : RootValues.v (1 : ℂ_[p]) = 0 := by simp [RootValues.v]
  rwa [hv1] at h1

private lemma leading_neg_iff {p : ℕ} [Fact p.Prime] (f : ℕ → ℂ_[p]) (i : ℕ) :
    TailEstimate.Leading (fun m ↦ -f m) i ↔ TailEstimate.Leading f i := by
  constructor
  · intro h
    exact ⟨fun h0 ↦ h.nz (by simp [h0]),
      fun m ↦ by simpa using h.max m,
      fun m hm ↦ by simpa using h.first m hm⟩
  · intro h
    exact ⟨fun h0 ↦ h.nz (neg_eq_zero.mp h0),
      fun m ↦ by simpa using h.max m,
      fun m hm ↦ by simpa using h.first m hm⟩

private lemma closedFormPairVal_neg {p : ℕ} [Fact p.Prime] (a : ℂ_[p]) (k : ℕ) (ℓ : ℝ)
    (f g : ℕ → ℂ_[p]) (i j n : ℕ) :
    closedFormPairVal p a k ℓ (fun m ↦ -f m) (fun m ↦ -g m) i j n =
      closedFormPairVal p a k ℓ f g i j n := by
  have hf0 : ((fun m ↦ -f m) = 0) ↔ (f = 0) := by
    change (-f = 0) ↔ (f = 0); exact neg_eq_zero
  have hg0 : ((fun m ↦ -g m) = 0) ↔ (g = 0) := by
    change (-g = 0) ↔ (g = 0); exact neg_eq_zero
  have hcong : ‖a * (-g i) - (-f i)‖ = ‖a * g i - f i‖ := by
    rw [show a * (-g i) - (-f i) = -(a * g i - f i) by ring, norm_neg]
  unfold closedFormPairVal
  by_cases hf : f = 0
  · rw [ite_eq_left (hf0.mpr hf), ite_eq_left hf, Continuants.vneg]
  · rw [ite_eq_right (mt hf0.mp hf), ite_eq_right hf]
    by_cases hg : g = 0
    · rw [ite_eq_left (hg0.mpr hg), ite_eq_left hg, Continuants.vneg]
    · rw [ite_eq_right (mt hg0.mp hg), ite_eq_right hg,
        Continuants.vneg, Continuants.vneg, hcong, norm_neg]

/-- Closed-form asymptotic cyclotomic valuation law from compact-coefficient signed interpolation
on an abstract table `F : Table p ℂ`, expressed directly in terms of `(coeff · V.1, coeff · V.2)`. -/
theorem table_closedForm_valuation_law
    {p : ℕ} [Fact p.Prime] {F : Table p ℂ} {ι : ℂ →+* ℂ_[p]} {a' : ℂ_[p]}
    (ha_nz : a' ≠ 0) (ha_lt : ‖a'‖ < 1)
    {V : SeriesPair p} {Λ_per : Set ℂ_[p]} (hΛ_compact : IsCompact Λ_per)
    (hI : InterpolationPos F ι a' V)
    (hΛ_neg1 : ∀ m : ℕ, coeff m (-V.1) ∈ Λ_per)
    (hΛ_neg2 : ∀ m : ℕ, coeff m (-V.2) ∈ Λ_per)
    (hP_eval : ∀ (n : ℕ) (u_idx : ZMod (p ^ (n + 1))), IsUnit u_idx →
      UniformValuation.P a' 1 (ι (ZMod.stdAddChar u_idx)) n
        (fun m ↦ coeff m (-V.1)) (fun m ↦ coeff m (-V.2)) =
          ι (FrickeInterpolation.dft (F (n + 1)) u_idx))
    (hex_nz : ∃ (m₀ : ℕ) (u₀ : ZMod (p ^ (m₀ + 1))), IsUnit u₀ ∧
      FrickeInterpolation.dft (F (m₀ + 1)) u₀ ≠ 0) :
    let hs_pos := positive_slope_of_norm_lt_one ha_nz ha_lt
    ∃ (k i j N₀ : ℕ) (ℓ : ℝ),
      IsCriticalThreshold p (RootValues.v a') k ∧
      0 ≤ ℓ ∧
      (1 / (p : ℝ) ^ k < 2 * RootValues.v a' →
        ℓ = 2 * RootValues.v a' - 1 / (p : ℝ) ^ k +
          1 / (((p : ℝ) + 1) * (p : ℝ) ^ k)) ∧
      (∀ Z : SprungStepValuation.Tower p,
        let D := SprungStepValuation.factors Z ha_nz hs_pos (norm_one (α := ℂ_[p]))
        FiniteInvariant.First D k ∧
        FiniteInvariant.offset D k = ℓ ∧
        (ℓ = 0 ↔ ∀ m : ℕ, CriticalDichotomy.Tie D (k + 2 * m))) ∧
      ((fun m ↦ coeff m V.1) = 0 ∨ TailEstimate.Leading (fun m ↦ coeff m V.1) i) ∧
      ((fun m ↦ coeff m V.2) = 0 ∨ TailEstimate.Leading (fun m ↦ coeff m V.2) j) ∧
      ∀ n ≥ N₀, ∀ u_idx : ZMod (p ^ (n + 1)), IsUnit u_idx →
        FrickeInterpolation.dft (F (n + 1)) u_idx ≠ 0 ∧
        RootValues.v (ι (FrickeInterpolation.dft (F (n + 1)) u_idx)) =
          closedFormPairVal p a' k ℓ
            (fun m ↦ coeff m V.1) (fun m ↦ coeff m V.2) i j n := by
  let hs_pos := positive_slope_of_norm_lt_one ha_nz ha_lt
  have hne_pair :
      (fun m ↦ coeff m (-V.1)) ≠ 0 ∨ (fun m ↦ coeff m (-V.2)) ≠ 0 :=
    (seriesPair_nonvanishing_iff_exists_dft_ne_zero ha_lt hI).mpr hex_nz
  obtain ⟨k, i, j, N₀, ℓ, hcrit, hℓ_nn, hℓ_strict, hZ_inv, hfi_neg, hgj_neg, hval⟩ :=
    closedForm_valuation_of_isCompact_coeffs ha_nz hs_pos (norm_one (α := ℂ_[p]))
      hΛ_compact hΛ_neg1 hΛ_neg2 hne_pair
  have hf_neg_fn : (fun m ↦ coeff m (-V.1)) = (fun m ↦ -coeff m V.1) := by ext m; simp
  have hg_neg_fn : (fun m ↦ coeff m (-V.2)) = (fun m ↦ -coeff m V.2) := by ext m; simp
  have hfi : (fun m ↦ coeff m V.1) = 0 ∨ TailEstimate.Leading (fun m ↦ coeff m V.1) i := by
    rw [hf_neg_fn] at hfi_neg
    rcases hfi_neg with h0 | hl
    · exact Or.inl (neg_eq_zero.mp h0)
    · exact Or.inr ((leading_neg_iff _ i).mp hl)
  have hgj : (fun m ↦ coeff m V.2) = 0 ∨ TailEstimate.Leading (fun m ↦ coeff m V.2) j := by
    rw [hg_neg_fn] at hgj_neg
    rcases hgj_neg with h0 | hl
    · exact Or.inl (neg_eq_zero.mp h0)
    · exact Or.inr ((leading_neg_iff _ j).mp hl)
  refine ⟨k, i, j, N₀, ℓ, hcrit, hℓ_nn, hℓ_strict, hZ_inv, hfi, hgj, fun n hn u_idx hu ↦ ?_⟩
  have hz := (FrickeInterpolation.root_char u_idx hu).map_of_injective ι.injective
  obtain ⟨hP_nz, hP_val⟩ := hval n hn _ hz
  have hP_eq := hP_eval n u_idx hu
  have hdft_nz : FrickeInterpolation.dft (F (n + 1)) u_idx ≠ 0 := by
    intro h0
    apply hP_nz
    rw [hP_eq, h0, map_zero]
  refine ⟨hdft_nz, ?_⟩
  rw [← hP_eq, hP_val, hf_neg_fn, hg_neg_fn, closedFormPairVal_neg]

end AlgebraicEigenformPositiveSlope

end TruthMines.SprungPositiveSlopeValuations
end
