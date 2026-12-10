import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import TruthMines.KrzyzUniformBound.EighthCertificateChain
import TruthMines.KrzyzUniformBound.EighthWienerAndLaguerre

/-!
# Bidisk Harmonic Sum-of-Squares Subordination and Eighth-Coefficient Bounds (`n = 8`)

Establishes the Bidisk Harmonic Sum-of-Squares Master Inequality on `𝔻²`, deduces the Rank-1 `L²`
Subordination corollary and soundness of the 76-node 1D-Kronecker SOS certificate schedule, and
proves two headline theorems for the smallest open individual Taylor coefficient `n = 8` in
Krzyż's conjecture:

* `krzyz_eighth_coefficient_lt_nineteen_twentyfifths`:
  For **every** holomorphic `f : 𝔻 → ℂ` satisfying `f z ≠ 0` and `‖f z‖ ≤ 1` on `Metric.ball 0 1`,
  `‖iteratedDeriv 8 f 0 / 8!‖ < 19 / 25 = 0.76` (improving `< 85084 / 100000` by `0.09084` and
  closing `90.83%` of the gap from `1` to `2 / e`).
* `krzyz_eighth_coefficient_lt_two_div_exp_one_outside_window`:
  Whenever `‖f 0‖ ≤ exp(-27 / 8)` or `exp(-181 / 200) ≤ ‖f 0‖`,
  `‖iteratedDeriv 8 f 0 / 8!‖ < 2 / Real.exp 1` (in fact `< 147 / 200 = 0.735 < 2 / e`).
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.KrzyzUniformBound

/-! ## 1. Strictness Wrappers and 1D Kronecker Dot-Product Soundness -/

private lemma withStrictNat_eq {α : Type} (n : ℕ) (k : ℕ → α) :
    withStrictNat n k = k n := by
  cases n <;> rfl

private lemma withStrictPackedVec_eq {α : Type} (v : PackedVec) (k : PackedVec → α) :
    withStrictPackedVec v k = k v := by
  cases v
  simp [withStrictPackedVec, withStrictNat_eq]

private lemma withStrictPackedRow_eq {α : Type} :
    ∀ (r : List PackedVec) (k : List PackedVec → α), withStrictPackedRow r k = k r
  | [], _ => rfl
  | v :: vs, k => by
      simp only [withStrictPackedRow, withStrictPackedVec_eq]
      exact withStrictPackedRow_eq vs (fun vs' => k (v :: vs'))

private lemma withStrictPackedGrid_eq {α : Type} :
    ∀ (g : List (List PackedVec)) (k : List (List PackedVec) → α), withStrictPackedGrid g k = k g
  | [], _ => rfl
  | r :: rs, k => by
      simp only [withStrictPackedGrid, withStrictPackedRow_eq]
      exact withStrictPackedGrid_eq rs (fun rs' => k (r :: rs'))

private lemma sum_lt_pow_of_lt_base {M : ℕ} (hM : 0 < M) (c : ℕ → ℕ) :
    ∀ (k : ℕ), (∀ d < k, c d < M) → ∑ d ∈ Finset.range k, c d * M ^ d < M ^ k
  | 0, _ => by simp
  | m + 1, hc => by
      rw [Finset.sum_range_succ]
      have hlow : ∑ d ∈ Finset.range m, c d * M ^ d < M ^ m :=
        sum_lt_pow_of_lt_base hM c m (fun d hd => hc d (Nat.lt_succ_of_lt hd))
      have hcm : c m + 1 ≤ M := hc m (Nat.lt_succ_self m)
      have hmul : (c m + 1) * M ^ m ≤ M * M ^ m := Nat.mul_le_mul_right (M ^ m) hcm
      have hpow : M ^ (m + 1) = M * M ^ m := by rw [pow_succ']
      have _ := hM
      calc
        (∑ d ∈ Finset.range m, c d * M ^ d) + c m * M ^ m
            < M ^ m + c m * M ^ m := Nat.add_lt_add_right hlow _
        _ = (c m + 1) * M ^ m := by ring
        _ ≤ M * M ^ m := hmul
        _ = M ^ (m + 1) := hpow.symm

private lemma nat_base_digit_extract {M : ℕ} (hM : 0 < M) (c : ℕ → ℕ) :
    ∀ (D : ℕ), (∀ d < D, c d < M) → ∀ {k : ℕ}, k < D →
      ((∑ d ∈ Finset.range D, c d * M ^ d) / M ^ k) % M = c k
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | m + 1, hc, k, hk => by
      have hMk_pos : 0 < M ^ k := Nat.pow_pos hM
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkm | rfl
      · rw [Finset.sum_range_succ]
        have hpow_m : M ^ m = (M ^ (m - k - 1) * M) * M ^ k := by
          conv_lhs => rw [show m = (m - k - 1) + 1 + k by omega]
          rw [pow_add, pow_succ']
          ring
        have hterm : c m * M ^ m = ((c m * M ^ (m - k - 1)) * M) * M ^ k := by
          rw [hpow_m]
          ring
        rw [hterm, Nat.add_mul_div_right _ _ hMk_pos, Nat.add_mul_mod_self_right]
        exact nat_base_digit_extract hM c m (fun d hd => hc d (Nat.lt_succ_of_lt hd)) hkm
      · rw [Finset.sum_range_succ, Nat.add_mul_div_right _ _ hMk_pos]
        have hlow : ∑ d ∈ Finset.range k, c d * M ^ d < M ^ k :=
          sum_lt_pow_of_lt_base hM c k (fun d hd => hc d (Nat.lt_succ_of_lt hd))
        rw [Nat.div_eq_of_lt hlow, zero_add]
        exact Nat.mod_eq_of_lt (hc k (Nat.lt_succ_self k))

private lemma buildFwd_eq_sum :
    ∀ (us : List ℕ),
      packBiasedVec.buildFwd us = ∑ i ∈ Finset.range us.length, us.getD i 0 * kroneckerBase ^ i
  | [] => by simp [packBiasedVec.buildFwd]
  | u :: rest => by
      simp only [packBiasedVec.buildFwd, buildFwd_eq_sum rest, List.length_cons]
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one]
      have hsum :
          (∑ k ∈ Finset.range rest.length, kroneckerBase * (rest.getD k 0 * kroneckerBase ^ k)) =
            ∑ k ∈ Finset.range rest.length, rest.getD k 0 * kroneckerBase ^ (k + 1) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [pow_succ']
        ring
      rw [hsum, add_comm]

private lemma buildRevSum_eq_sum :
    ∀ (us : List ℕ) (revAcc sumAcc : ℕ),
      packBiasedVec.buildRevSum us revAcc sumAcc =
        (revAcc * kroneckerBase ^ us.length +
            ∑ j ∈ Finset.range us.length, us.getD j 0 * kroneckerBase ^ (us.length - 1 - j),
          sumAcc + ∑ j ∈ Finset.range us.length, us.getD j 0)
  | [], revAcc, sumAcc => by simp [packBiasedVec.buildRevSum]
  | u :: rest, revAcc, sumAcc => by
      simp only [packBiasedVec.buildRevSum, buildRevSum_eq_sum rest, List.length_cons,
        Nat.add_sub_cancel]
      ext
      · simp only
        rw [Finset.sum_range_succ' (fun j => (u :: rest).getD j 0 * kroneckerBase ^ (rest.length - j))
          rest.length]
        simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.sub_zero]
        have hsum :
            (∑ k ∈ Finset.range rest.length, rest.getD k 0 * kroneckerBase ^ (rest.length - 1 - k)) =
              ∑ k ∈ Finset.range rest.length, rest.getD k 0 * kroneckerBase ^ (rest.length - (k + 1)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have : rest.length - 1 - k = rest.length - (k + 1) := by omega
          rw [this]
        rw [hsum, pow_succ]
        ring
      · simp only
        rw [Finset.sum_range_succ' (fun j => (u :: rest).getD j 0) rest.length]
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        ring

/-- Soundness of 1D Kronecker dot-product extraction (`M = 2^44`, `1 ≤ R ≤ 16`, entries `< 2^20`). -/
theorem packBiasedVec_kronecker_dot
    {R : ℕ} (hR1 : 1 ≤ R) (hR16 : R ≤ 16)
    {us vs : List ℕ} (hus_len : us.length = R) (hvs_len : vs.length = R)
    (hus_lt : ∀ x ∈ us, x < 1048576) (hvs_lt : ∀ y ∈ vs, y < 1048576) :
    (((packBiasedVec us).fwd * (packBiasedVec vs).rev) / kroneckerBase ^ (R - 1)) % kroneckerBase =
      ∑ i ∈ Finset.range R, us.getD i 0 * vs.getD i 0 ∧
    (packBiasedVec us).sumU = ∑ i ∈ Finset.range R, us.getD i 0 ∧
    (packBiasedVec vs).sumU = ∑ i ∈ Finset.range R, vs.getD i 0 := by
  have hget_gen : ∀ (ws : List ℕ) (i : ℕ), i < ws.length → (∀ w ∈ ws, w < 1048576) →
      ws.getD i 0 < 1048576 := by
    intro ws
    induction ws with
    | nil => intro i hi _; exact absurd hi (Nat.not_lt_zero _)
    | cons w rest ih =>
        intro i hi hlt
        cases i with
        | zero =>
            simp only [List.getD_cons_zero]
            exact hlt w List.mem_cons_self
        | succ j =>
            simp only [List.getD_cons_succ]
            exact ih j (Nat.lt_of_succ_lt_succ hi) (fun x hx => hlt x (List.mem_cons_of_mem _ hx))
  have hget_lt : ∀ {ws : List ℕ}, ws.length = R → (∀ w ∈ ws, w < 1048576) →
      ∀ i < R, ws.getD i 0 < 1048576 := by
    intro ws hlen hlt i hi
    exact hget_gen ws i (by omega) hlt
  have hfwd : (packBiasedVec us).fwd = ∑ i ∈ Finset.range R, us.getD i 0 * kroneckerBase ^ i := by
    dsimp [packBiasedVec]
    rw [buildFwd_eq_sum, hus_len]
  have hrev_u : (packBiasedVec us).sumU = ∑ i ∈ Finset.range R, us.getD i 0 := by
    dsimp [packBiasedVec]
    rw [buildRevSum_eq_sum, hus_len, zero_add]
  have hrev_v :
      (packBiasedVec vs).rev =
        ∑ j ∈ Finset.range R, vs.getD j 0 * kroneckerBase ^ (R - 1 - j) ∧
      (packBiasedVec vs).sumU = ∑ i ∈ Finset.range R, vs.getD i 0 := by
    dsimp [packBiasedVec]
    rw [buildRevSum_eq_sum, hvs_len, zero_mul, zero_add, zero_add]
    exact ⟨rfl, rfl⟩
  refine ⟨?_, hrev_u, hrev_v.2⟩
  rw [hfwd, hrev_v.1]
  let P : Finset (ℕ × ℕ) := Finset.range R ×ˢ Finset.range R
  let deg : ℕ × ℕ → ℕ := fun p => p.1 + (R - 1 - p.2)
  let c : ℕ → ℕ := fun d => ∑ p ∈ P.filter (fun p => deg p = d), us.getD p.1 0 * vs.getD p.2 0
  have hMaps : Set.MapsTo deg (↑P) (↑(Finset.range (2 * R - 1))) := by
    intro p hp
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range, P, deg] at hp ⊢
    omega
  have hmul_sum :
      (∑ i ∈ Finset.range R, us.getD i 0 * kroneckerBase ^ i) *
          (∑ j ∈ Finset.range R, vs.getD j 0 * kroneckerBase ^ (R - 1 - j)) =
        ∑ d ∈ Finset.range (2 * R - 1), c d * kroneckerBase ^ d := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    have hprod_eq :
        (∑ p ∈ P, (us.getD p.1 0 * kroneckerBase ^ p.1) *
            (vs.getD p.2 0 * kroneckerBase ^ (R - 1 - p.2))) =
          ∑ p ∈ P, (us.getD p.1 0 * vs.getD p.2 0) * kroneckerBase ^ (deg p) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp [deg]
      rw [pow_add]
      ring
    rw [hprod_eq, ← Finset.sum_fiberwise_of_maps_to hMaps]
    refine Finset.sum_congr rfl fun d _ => ?_
    dsimp [c]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2]
  have hc_lt : ∀ d < 2 * R - 1, c d < kroneckerBase := by
    intro d _
    let Fd : Finset (ℕ × ℕ) := P.filter (fun p => deg p = d)
    have hcard : Fd.card ≤ R := by
      have hcard_range : (Finset.range R).card = R := Finset.card_range R
      rw [← hcard_range]
      refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Fd, P] at hp
        exact hp.1.1
      · intro p hp q hq hfst
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Fd, P, deg] at hp hq
        ext
        · exact hfst
        · omega
    have hterm_le : ∀ p ∈ Fd, us.getD p.1 0 * vs.getD p.2 0 ≤ 1048575 * 1048575 := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Fd, P] at hp
      have hu := hget_lt hus_len hus_lt p.1 hp.1.1
      have hv := hget_lt hvs_len hvs_lt p.2 hp.1.2
      exact Nat.mul_le_mul (by omega) (by omega)
    have hsum_le : c d ≤ Fd.card * (1048575 * 1048575) := by
      simpa [c, Fd] using Finset.sum_le_card_nsmul Fd (fun p => us.getD p.1 0 * vs.getD p.2 0)
        (1048575 * 1048575) hterm_le
    have hcard16 : Fd.card ≤ 16 := le_trans hcard hR16
    have h16 : Fd.card * (1048575 * 1048575) ≤ 16 * (1048575 * 1048575) :=
      Nat.mul_le_mul_right _ hcard16
    unfold kroneckerBase
    omega
  rw [hmul_sum, nat_base_digit_extract (by decide : 0 < kroneckerBase) c (2 * R - 1) hc_lt (by omega)]
  dsimp [c]
  refine Finset.sum_bij' (fun p _ => p.1) (fun i _ => (i, i)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, P] at hp
    exact hp.1.1
  · intro i hi
    simp only [Finset.mem_range] at hi
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, P, deg]
    exact ⟨⟨hi, hi⟩, by omega⟩
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, P, deg] at hp
    ext
    · rfl
    · dsimp; omega
  · intro _ _; rfl
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, P, deg] at hp
    have : p.2 = p.1 := by omega
    rw [this]

/-! ## 2. Bidisk Harmonic Sum-of-Squares Master Inequality and `L²` Subordination -/

/-- Gram inner product `∑_{r=0}^{R-1} A(m1, b1, r) * A(m2, b2, r)` between modes `p` and `q`. -/
def bidiskGram (R : ℕ) (A : ℕ → ℕ → ℕ → ℝ) (p q : ℕ × ℕ) : ℝ :=
  ∑ r ∈ Finset.range R, A p.1 p.2 r * A q.1 q.2 r

/-- Diagonal energy `Q_{0, 0} = ∑_{m=0}^M ∑_{b=0}^B ‖A(m, b)‖²`. -/
def bidiskDiag (M B R : ℕ) (A : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  ∑ m ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (B + 1), bidiskGram R A (m, b) (m, b)

/-- Shifted off-diagonal correlation `2 * ∑_{m1} ∑_{b2} ⟨A(m1, b2 + db), A(m1 + dm, b2)⟩`. -/
def bidiskOffCorr (M B R : ℕ) (A : ℕ → ℕ → ℕ → ℝ) (dm db : ℕ) : ℝ :=
  2 * ∑ m1 ∈ Finset.range (M + 1 - dm),
    ∑ b2 ∈ Finset.range (B + 1 - db), bidiskGram R A (m1, b2 + db) (m1 + dm, b2)

/-- Bidisk Harmonic SOS majorant `U(γ, A)`. -/
def bidiskMajorant (M B R : ℕ) (γ : ℕ → ℝ) (A : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  bidiskDiag M B R A +
    (∑ k ∈ Finset.Icc 1 8, |γ k + bidiskOffCorr M B R A 1 k|) +
    ∑ dm ∈ Finset.Icc 2 M, ∑ db ∈ Finset.Icc 1 (min B (8 * dm)), |bidiskOffCorr M B R A dm db|

private def bidiskLtLex (pq : (ℕ × ℕ) × (ℕ × ℕ)) : Prop :=
  pq.1.1 < pq.2.1 ∨ (pq.1.1 = pq.2.1 ∧ pq.1.2 < pq.2.2)

private instance : DecidablePred bidiskLtLex := fun pq => by
  unfold bidiskLtLex; infer_instance

private def bidiskIsForb (pq : (ℕ × ℕ) × (ℕ × ℕ)) : Prop :=
  pq.1.1 < pq.2.1 ∧ pq.2.2 < pq.1.2 ∧ pq.1.2 - pq.2.2 ≤ 8 * (pq.2.1 - pq.1.1)

private instance : DecidablePred bidiskIsForb := fun pq => by
  unfold bidiskIsForb; infer_instance

private def allowM (pq : (ℕ × ℕ) × (ℕ × ℕ)) : ℤ :=
  if pq.1.2 ≤ pq.2.2 then ((pq.2.1 : ℤ) - (pq.1.1 : ℤ)) else -((pq.2.1 : ℤ) - (pq.1.1 : ℤ))

private def allowB (pq : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ :=
  if pq.1.2 ≤ pq.2.2 then pq.2.2 - pq.1.2 else pq.1.2 - pq.2.2

private lemma allow_deg_pos {pq : (ℕ × ℕ) × (ℕ × ℕ)}
    (hlex : bidiskLtLex pq) (hnf : ¬ bidiskIsForb pq) :
    1 ≤ 8 * allowM pq + (allowB pq : ℤ) := by
  unfold bidiskLtLex at hlex
  unfold bidiskIsForb at hnf
  unfold allowM allowB
  split_ifs with hb <;> omega

private lemma exp_ofReal_mul_I_eq (x : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) = (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma conj_exp_ofReal_mul_I (φ : ℝ) :
    starRingEnd ℂ (Complex.exp ((φ : ℂ) * Complex.I)) =
      Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) := by
  rw [exp_ofReal_mul_I_eq φ, exp_ofReal_mul_I_eq (-φ), Real.cos_neg, Real.sin_neg,
    map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private lemma re_ofReal_mul_exp_mul_I (c x : ℝ) :
    ((c : ℂ) * Complex.exp ((x : ℂ) * Complex.I)).re = c * Real.cos x := by
  rw [Complex.re_ofReal_mul, exp_ofReal_mul_I_eq]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

private lemma re_real_mul_exp_diff (a b φ₁ φ₂ : ℝ) :
    (((a : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I)) *
        ((b : ℂ) * starRingEnd ℂ (Complex.exp ((φ₂ : ℂ) * Complex.I)))).re =
      a * b * Real.cos (φ₁ - φ₂) := by
  rw [conj_exp_ofReal_mul_I]
  have hmul :
      ((a : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I)) *
          ((b : ℂ) * Complex.exp (((-φ₂ : ℝ) : ℂ) * Complex.I)) =
        ((a * b : ℝ) : ℂ) * Complex.exp (((φ₁ - φ₂ : ℝ) : ℂ) * Complex.I) := by
    calc
      ((a : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I)) *
          ((b : ℂ) * Complex.exp (((-φ₂ : ℝ) : ℂ) * Complex.I))
          = ((a : ℂ) * (b : ℂ)) *
              (Complex.exp ((φ₁ : ℂ) * Complex.I) * Complex.exp (((-φ₂ : ℝ) : ℂ) * Complex.I)) := by ring
      _ = ((a * b : ℝ) : ℂ) * Complex.exp (((φ₁ - φ₂ : ℝ) : ℂ) * Complex.I) := by
            rw [← Complex.exp_add]
            push_cast
            congr 2
            ring
  rw [hmul, re_ofReal_mul_exp_mul_I]

/-- **Bidisk Harmonic Sum-of-Squares Master Inequality**: For every holomorphic self-map
`ω : 𝔻 → 𝔻` with `ω 0 = 0`, every `1 ≤ M`, `8 ≤ B`, `R : ℕ`, real weights `γ : ℕ → ℝ`, and real
tensor `A : ℕ → ℕ → ℕ → ℝ`,
`∑_{k=1}^8 γ_k Re ([z^8] (ω z)^k) ≤ bidiskMajorant M B R γ A`. -/
theorem sum_gamma_re_eighth_coeff_le_bidiskMajorant
    (ω : ℂ → ℂ) (hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1))
    (hω0 : ω 0 = 0) (hω_lt : ∀ z ∈ Metric.ball 0 1, ‖ω z‖ < 1)
    {M B R : ℕ} (hM : 1 ≤ M) (hB : 8 ≤ B)
    (γ : ℕ → ℝ) (A : ℕ → ℕ → ℕ → ℝ) :
    (∑ k ∈ Finset.Icc 1 8, γ k * (taylorCoeffAtZero 8 (fun z => (ω z) ^ k)).re) ≤
      bidiskMajorant M B R γ A := by
  let I : Finset (ℕ × ℕ) := Finset.range (M + 1) ×ˢ Finset.range (B + 1)
  let Half : Finset ((ℕ × ℕ) × (ℕ × ℕ)) := (I ×ˢ I).filter bidiskLtLex
  let Forb : Finset ((ℕ × ℕ) × (ℕ × ℕ)) := Half.filter bidiskIsForb
  let Allow : Finset ((ℕ × ℕ) × (ℕ × ℕ)) := Half.filter (fun pq => ¬ bidiskIsForb pq)
  let G : (ℕ × ℕ) → (ℕ × ℕ) → ℝ := bidiskGram R A
  have hG_symm : ∀ p q, G q p = G p q := fun p q => by
    dsimp [G, bidiskGram]; refine Finset.sum_congr rfl fun r _ => by ring
  let U : ℝ := bidiskMajorant M B R γ A
  -- Holomorphic polynomial `P_θ(w)` on `ℂ` for each `θ : ℝ`.
  let P_poly : ℝ → ℂ → ℂ := fun θ w =>
    (∑ k ∈ Finset.Icc 1 8,
        (γ k : ℂ) * Complex.exp (((-8 * θ : ℝ) : ℂ) * Complex.I) * w ^ k) -
      ∑ pq ∈ Allow,
        ((2 * G pq.1 pq.2 : ℝ) : ℂ) *
          Complex.exp (((8 * (allowM pq : ℝ) * θ : ℝ) : ℂ) * Complex.I) * w ^ (allowB pq)
  -- Step 1: Torus inequality `(P_poly θ (exp(α * I))).re ≤ U` for all `(θ, α) ∈ ℝ²`.
  have htorus : ∀ (θ α : ℝ),
      (P_poly θ (Complex.exp ((α : ℂ) * Complex.I))).re ≤ U := by
    intro θ α
    let phase : ℕ × ℕ → ℝ := fun p => 8 * (p.1 : ℝ) * θ + (p.2 : ℝ) * α
    let Z : ℕ → ℂ := fun r =>
      ∑ p ∈ I, (A p.1 p.2 r : ℂ) * Complex.exp ((phase p : ℂ) * Complex.I)
    have hsos_nn : 0 ≤ ∑ r ∈ Finset.range R, (Z r * starRingEnd ℂ (Z r)).re := by
      refine Finset.sum_nonneg fun r _ => ?_
      rw [Complex.mul_conj, Complex.ofReal_re]
      exact Complex.normSq_nonneg (Z r)
    have hsos_expand :
        (∑ r ∈ Finset.range R, (Z r * starRingEnd ℂ (Z r)).re) =
          ∑ pq ∈ I ×ˢ I, G pq.1 pq.2 * Real.cos (phase pq.1 - phase pq.2) := by
      have hr : ∀ r ∈ Finset.range R,
          (Z r * starRingEnd ℂ (Z r)).re =
            ∑ pq ∈ I ×ˢ I, A pq.1.1 pq.1.2 r * A pq.2.1 pq.2.2 r *
              Real.cos (phase pq.1 - phase pq.2) := by
        intro r _
        dsimp [Z]
        rw [map_sum, Finset.sum_mul_sum, ← Finset.sum_product', Complex.re_sum]
        refine Finset.sum_congr rfl fun pq _ => ?_
        rw [map_mul, Complex.conj_ofReal]
        exact re_real_mul_exp_diff (A pq.1.1 pq.1.2 r) (A pq.2.1 pq.2.2 r) (phase pq.1) (phase pq.2)
      rw [Finset.sum_congr rfl hr, Finset.sum_comm]
      refine Finset.sum_congr rfl fun pq _ => ?_
      dsimp [G, bidiskGram]
      rw [Finset.sum_mul]
    -- Split `I ×ˢ I` into diagonal and `Half`!
    have hsplit_diag :
        (∑ pq ∈ I ×ˢ I, G pq.1 pq.2 * Real.cos (phase pq.1 - phase pq.2)) =
          bidiskDiag M B R A +
            ∑ pq ∈ Half, 2 * G pq.1 pq.2 * Real.cos (phase pq.1 - phase pq.2) := by
      rw [← Finset.sum_filter_add_sum_filter_not (I ×ˢ I) (fun pq => pq.1 = pq.2)]
      have hdiag_eq :
          (∑ pq ∈ (I ×ˢ I).filter (fun pq => pq.1 = pq.2),
              G pq.1 pq.2 * Real.cos (phase pq.1 - phase pq.2)) =
            bidiskDiag M B R A := by
        have h1 :
            (∑ pq ∈ (I ×ˢ I).filter (fun pq => pq.1 = pq.2),
                G pq.1 pq.2 * Real.cos (phase pq.1 - phase pq.2)) =
              ∑ p ∈ I, G p p := by
          refine Finset.sum_bij' (fun pq _ => pq.1) (fun p _ => (p, p)) ?_ ?_ ?_ ?_ ?_
          · intro pq hpq
            simp only [Finset.mem_filter, Finset.mem_product] at hpq
            exact hpq.1.1
          · intro p hp
            simp [hp]
          · intro pq hpq
            simp only [Finset.mem_filter] at hpq
            ext <;> simp [hpq.2]
          · intro _ _; rfl
          · intro pq hpq
            simp only [Finset.mem_filter] at hpq
            rw [hpq.2, sub_self, Real.cos_zero, mul_one]
        rw [h1]
        dsimp [bidiskDiag, I, G]
        rw [Finset.sum_product]
      have hoff_eq :
          (∑ pq ∈ (I ×ˢ I).filter (fun pq => ¬ pq.1 = pq.2),
              G pq.1 pq.2 * Real.cos (phase pq.1 - phase pq.2)) =
            ∑ pq ∈ Half, 2 * G pq.1 pq.2 * Real.cos (phase pq.1 - phase pq.2) := by
        let Off := (I ×ˢ I).filter (fun pq => ¬ pq.1 = pq.2)
        rw [← Finset.sum_filter_add_sum_filter_not Off bidiskLtLex]
        have hhalf1 : Off.filter bidiskLtLex = Half := by
          ext pq
          simp only [Finset.mem_filter, Off, Half, bidiskLtLex]
          constructor
          · rintro ⟨⟨hI, _⟩, hlex⟩; exact ⟨hI, hlex⟩
          · rintro ⟨hI, hlex⟩
            refine ⟨⟨hI, ?_⟩, hlex⟩
            intro heq; rw [heq] at hlex; omega
        have hhalf2 :
            (∑ pq ∈ Off.filter (fun pq => ¬ bidiskLtLex pq),
                G pq.1 pq.2 * Real.cos (phase pq.1 - phase pq.2)) =
              ∑ pq ∈ Half, G pq.1 pq.2 * Real.cos (phase pq.1 - phase pq.2) := by
          refine Finset.sum_bij' (fun pq _ => (pq.2, pq.1)) (fun pq _ => (pq.2, pq.1)) ?_ ?_ ?_ ?_ ?_
          · intro pq hpq
            have hpq' : ((pq.1 ∈ I ∧ pq.2 ∈ I) ∧ ¬ pq.1 = pq.2) ∧ ¬ bidiskLtLex pq := by
              simpa only [Off, Finset.mem_filter, Finset.mem_product] using hpq
            rcases hpq' with ⟨⟨⟨h1, h2⟩, hne⟩, hnlex⟩
            simp only [Half, Finset.mem_filter, Finset.mem_product]
            refine ⟨⟨h2, h1⟩, ?_⟩
            unfold bidiskLtLex at hnlex ⊢
            dsimp only
            have hne_pair : pq.1.1 ≠ pq.2.1 ∨ pq.1.2 ≠ pq.2.2 := by
              by_contra hboth; push Not at hboth
              apply hne; ext <;> [exact hboth.1; exact hboth.2]
            omega
          · intro pq hpq
            have hpq' : (pq.1 ∈ I ∧ pq.2 ∈ I) ∧ bidiskLtLex pq := by
              simpa only [Half, Finset.mem_filter, Finset.mem_product] using hpq
            rcases hpq' with ⟨⟨h1, h2⟩, hlex⟩
            simp only [Off, Finset.mem_filter, Finset.mem_product]
            unfold bidiskLtLex at hlex ⊢
            dsimp only
            refine ⟨⟨⟨h2, h1⟩, ?_⟩, ?_⟩
            · intro heq; rw [heq] at hlex; omega
            · omega
          · intro _ _; rfl
          · intro _ _; rfl
          · intro pq _
            dsimp
            rw [hG_symm pq.1 pq.2, show phase pq.2 - phase pq.1 = -(phase pq.1 - phase pq.2) by ring,
              Real.cos_neg]
        rw [hhalf1, hhalf2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun pq _ => by ring
      rw [hdiag_eq, hoff_eq]
    -- Split `Half` into `Forb` and `Allow`!
    have hsplit_half :
        (∑ pq ∈ Half, 2 * G pq.1 pq.2 * Real.cos (phase pq.1 - phase pq.2)) =
          (∑ pq ∈ Forb, 2 * G pq.1 pq.2 * Real.cos (phase pq.1 - phase pq.2)) +
            ∑ pq ∈ Allow, 2 * G pq.1 pq.2 * Real.cos (phase pq.1 - phase pq.2) := by
      dsimp [Forb, Allow]
      exact (Finset.sum_filter_add_sum_filter_not Half bidiskIsForb _).symm
    -- Reindex `Forb` by `(dm, db, m1, b2)`!
    have hforb_eq :
        (∑ pq ∈ Forb, 2 * G pq.1 pq.2 * Real.cos (phase pq.1 - phase pq.2)) =
          ∑ dm ∈ Finset.Icc 1 M,
            ∑ db ∈ Finset.Icc 1 (min B (8 * dm)),
              bidiskOffCorr M B R A dm db * Real.cos (-8 * (dm : ℝ) * θ + (db : ℝ) * α) := by
      let S1 := (Finset.Icc 1 M).sigma fun dm =>
        (Finset.Icc 1 (min B (8 * dm))).sigma fun db =>
          Finset.range (M + 1 - dm) ×ˢ Finset.range (B + 1 - db)
      have hbij :
          (∑ pq ∈ Forb, 2 * G pq.1 pq.2 * Real.cos (phase pq.1 - phase pq.2)) =
            ∑ s ∈ S1, 2 * G (s.2.2.1, s.2.2.2 + s.2.1) (s.2.2.1 + s.1, s.2.2.2) *
              Real.cos (-8 * (s.1 : ℝ) * θ + (s.2.1 : ℝ) * α) := by
        refine Finset.sum_bij'
          (fun pq _ => ⟨pq.2.1 - pq.1.1, ⟨pq.1.2 - pq.2.2, (pq.1.1, pq.2.2)⟩⟩)
          (fun s _ => ((s.2.2.1, s.2.2.2 + s.2.1), (s.2.2.1 + s.1, s.2.2.2)))
          ?_ ?_ ?_ ?_ ?_
        · intro pq hpq
          dsimp only [Forb, Half, I, S1] at hpq ⊢
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
            bidiskLtLex, bidiskIsForb] at hpq
          simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_product, Finset.mem_range,
            Nat.le_min]
          omega
        · intro s hs
          dsimp only [Forb, Half, I, S1] at hs ⊢
          simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_product, Finset.mem_range,
            Nat.le_min] at hs
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
            bidiskLtLex, bidiskIsForb]
          omega
        · intro pq hpq
          dsimp only [Forb] at hpq
          simp only [Finset.mem_filter, bidiskIsForb] at hpq
          ext <;> dsimp <;> omega
        · intro s _
          rcases s with ⟨dm, ⟨db, ⟨m1, b2⟩⟩⟩
          dsimp
          simp
        · intro pq hpq
          dsimp only [Forb] at hpq
          simp only [Finset.mem_filter, bidiskIsForb] at hpq
          rcases hpq with ⟨_, hm_lt, hb_lt, _⟩
          have hm_sub : pq.1.1 + (pq.2.1 - pq.1.1) = pq.2.1 := by omega
          have hb_sub : pq.2.2 + (pq.1.2 - pq.2.2) = pq.1.2 := by omega
          have hm_cast : ((pq.2.1 - pq.1.1 : ℕ) : ℝ) = (pq.2.1 : ℝ) - (pq.1.1 : ℝ) :=
            Nat.cast_sub hm_lt.le
          have hb_cast : ((pq.1.2 - pq.2.2 : ℕ) : ℝ) = (pq.1.2 : ℝ) - (pq.2.2 : ℝ) :=
            Nat.cast_sub hb_lt.le
          dsimp [phase]
          rw [hb_sub, hm_sub, hm_cast, hb_cast]
          congr 2
          ring
      rw [hbij]
      dsimp [S1]
      rw [Finset.sum_sigma, Finset.sum_congr rfl]
      intro dm _
      rw [Finset.sum_sigma, Finset.sum_congr rfl]
      intro db _
      dsimp [bidiskOffCorr, G]
      rw [Finset.sum_product, Finset.mul_sum]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m1 _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
    -- Match `(P_poly θ (exp(α * I))).re` on `Allow` and `Icc 1 8`!
    have hP_re :
        (P_poly θ (Complex.exp ((α : ℂ) * Complex.I))).re =
          (∑ k ∈ Finset.Icc 1 8, γ k * Real.cos (-8 * θ + (k : ℝ) * α)) -
            ∑ pq ∈ Allow, 2 * G pq.1 pq.2 * Real.cos (phase pq.1 - phase pq.2) := by
      dsimp [P_poly]
      rw [Complex.re_sum, Complex.re_sum]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Complex.exp_nat_mul]
        have hexp :
            (γ k : ℂ) * Complex.exp (((-8 * θ : ℝ) : ℂ) * Complex.I) *
                Complex.exp ((k : ℂ) * ((α : ℂ) * Complex.I)) =
              (γ k : ℂ) * Complex.exp (((-8 * θ + (k : ℝ) * α : ℝ) : ℂ) * Complex.I) := by
          rw [mul_assoc, ← Complex.exp_add]
          congr 2; push_cast; ring
        rw [hexp, re_ofReal_mul_exp_mul_I]
      · refine Finset.sum_congr rfl fun pq _ => ?_
        rw [← Complex.exp_nat_mul]
        have hexp :
            ((2 * G pq.1 pq.2 : ℝ) : ℂ) *
                Complex.exp (((8 * (allowM pq : ℝ) * θ : ℝ) : ℂ) * Complex.I) *
                Complex.exp ((allowB pq : ℂ) * ((α : ℂ) * Complex.I)) =
              ((2 * G pq.1 pq.2 : ℝ) : ℂ) *
                Complex.exp (((8 * (allowM pq : ℝ) * θ + (allowB pq : ℝ) * α : ℝ) : ℂ) * Complex.I) := by
          rw [mul_assoc, ← Complex.exp_add]
          congr 2; push_cast; ring
        rw [hexp, re_ofReal_mul_exp_mul_I]
        congr 1
        unfold allowM allowB
        by_cases hb : pq.1.2 ≤ pq.2.2
        · simp only [hb, ↓reduceIte]
          have hbc : ((pq.2.2 - pq.1.2 : ℕ) : ℝ) = (pq.2.2 : ℝ) - (pq.1.2 : ℝ) := Nat.cast_sub hb
          rw [hbc]; push_cast
          have : 8 * ((pq.2.1 : ℝ) - (pq.1.1 : ℝ)) * θ + ((pq.2.2 : ℝ) - (pq.1.2 : ℝ)) * α =
              -(phase pq.1 - phase pq.2) := by dsimp [phase]; ring
          rw [this, Real.cos_neg]
        · simp only [hb, ↓reduceIte]
          have hb' : pq.2.2 ≤ pq.1.2 := by omega
          have hbc : ((pq.1.2 - pq.2.2 : ℕ) : ℝ) = (pq.1.2 : ℝ) - (pq.2.2 : ℝ) := Nat.cast_sub hb'
          rw [hbc]; push_cast
          congr 1; dsimp [phase]; ring
    -- Split `dm ∈ Icc 1 M` into `dm = 1` and `dm ∈ Icc 2 M`, add `0 ≤ SOS`, and bound cosines by `|·|`!
    have hdm_split : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
      ext dm; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hmin8 : min B (8 * 1) = 8 := Nat.min_eq_right (by omega)
    rw [hsos_expand, hsplit_diag, hsplit_half, hforb_eq, hdm_split,
      Finset.sum_insert (by simp), hmin8] at hsos_nn
    have hcomb :
        (P_poly θ (Complex.exp ((α : ℂ) * Complex.I))).re ≤
          bidiskDiag M B R A +
            (∑ k ∈ Finset.Icc 1 8,
              (γ k + bidiskOffCorr M B R A 1 k) * Real.cos (-8 * θ + (k : ℝ) * α)) +
            ∑ dm ∈ Finset.Icc 2 M,
              ∑ db ∈ Finset.Icc 1 (min B (8 * dm)),
                bidiskOffCorr M B R A dm db * Real.cos (-8 * (dm : ℝ) * θ + (db : ℝ) * α) := by
      have h1 :
          (∑ k ∈ Finset.Icc 1 8, γ k * Real.cos (-8 * θ + (k : ℝ) * α)) +
              (∑ k ∈ Finset.Icc 1 8, bidiskOffCorr M B R A 1 k * Real.cos (-8 * ((1 : ℕ) : ℝ) * θ + (k : ℝ) * α)) =
            ∑ k ∈ Finset.Icc 1 8,
              (γ k + bidiskOffCorr M B R A 1 k) * Real.cos (-8 * θ + (k : ℝ) * α) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by rw [Nat.cast_one, mul_one]; ring
      linarith [hP_re, hsos_nn, h1]
    have hcos_abs : ∀ (c φ : ℝ), c * Real.cos φ ≤ |c| := fun c φ => by
      calc
        c * Real.cos φ ≤ |c * Real.cos φ| := le_abs_self _
        _ = |c| * |Real.cos φ| := abs_mul c (Real.cos φ)
        _ ≤ |c| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one φ) (abs_nonneg c)
        _ = |c| := mul_one _
    refine le_trans hcomb ?_
    dsimp [U, bidiskMajorant]
    refine add_le_add (add_le_add le_rfl ?_) ?_
    · exact Finset.sum_le_sum fun k _ => hcos_abs _ _
    · exact Finset.sum_le_sum fun dm _ => Finset.sum_le_sum fun db _ => hcos_abs _ _
  -- Step 2: Maximum Modulus Principle on `w ∈ Metric.closedBall (0 : ℂ) 1` via `exp (P_poly θ w)`.
  have hdisk : ∀ (θ : ℝ) {w : ℂ}, ‖w‖ ≤ 1 → (P_poly θ w).re ≤ U := by
    intro θ w hw
    let F_θ : ℂ → ℂ := fun z => Complex.exp (P_poly θ z)
    have hP_entire : Differentiable ℂ (P_poly θ) := by
      dsimp [P_poly]
      refine Differentiable.sub ?_ ?_
      · exact Differentiable.fun_sum fun k _ => (differentiable_const _).mul (differentiable_id.pow k)
      · exact Differentiable.fun_sum fun pq _ => (differentiable_const _).mul (differentiable_id.pow _)
    have hF_entire : Differentiable ℂ F_θ := hP_entire.cexp
    have hbound_fr : ∀ z ∈ frontier (Metric.ball (0 : ℂ) 1), ‖F_θ z‖ ≤ Real.exp U := by
      intro z hz
      rw [frontier_ball (0 : ℂ) one_ne_zero, Metric.mem_sphere, dist_zero_right] at hz
      have hz_eq : z = Complex.exp ((z.arg : ℂ) * Complex.I) := by
        have := Complex.norm_mul_exp_arg_mul_I z
        rw [hz, Complex.ofReal_one, one_mul] at this
        exact this.symm
      dsimp [F_θ]
      rw [Complex.norm_exp, hz_eq]
      exact Real.exp_le_exp.mpr (htorus θ z.arg)
    have hmem_cl : w ∈ closure (Metric.ball (0 : ℂ) 1) := by
      rw [closure_ball (0 : ℂ) one_ne_zero, Metric.mem_closedBall, dist_zero_right]
      exact hw
    have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le
      Metric.isBounded_ball hF_entire.diffContOnCl hbound_fr hmem_cl
    dsimp [F_θ] at hmax
    rw [Complex.norm_exp] at hmax
    exact Real.exp_le_exp.mp hmax
  -- Step 3: Integrate `P_poly θ (ω (r * exp(θ * I)))` along `|z| = r` (`0 < r < 1`).
  let ψ : ℂ → ℂ := dslope ω 0
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1) :=
    (Complex.differentiableOn_dslope (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)).mpr hω_diff
  have hω_fac : ∀ z : ℂ, ω z = z * ψ z := by
    intro z
    have h := sub_smul_dslope ω 0 z
    simpa [ψ, hω0, smul_eq_mul] using h.symm
  have hcircle_r : ∀ {r : ℝ}, 0 < r → r < 1 →
      r ^ 8 * (∑ k ∈ Finset.Icc 1 8, γ k * (taylorCoeffAtZero 8 (fun z => (ω z) ^ k)).re) ≤ U := by
    intro r hr0 hr1
    let z_r : ℝ → ℂ := fun θ => (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    have hzr_mem : ∀ θ : ℝ, z_r θ ∈ Metric.ball (0 : ℂ) 1 := by
      intro θ
      simp [z_r, Metric.mem_ball, dist_zero_right, Complex.norm_exp_ofReal_mul_I, abs_of_pos hr0, hr1]
    have hzr_cont : Continuous z_r := by dsimp [z_r]; fun_prop
    have hω_cont : Continuous (fun θ : ℝ => ω (z_r θ)) :=
      hω_diff.continuousOn.comp_continuous hzr_cont hzr_mem
    have hInt_cont : Continuous (fun θ : ℝ => P_poly θ (ω (z_r θ))) := by
      dsimp [P_poly]
      refine Continuous.sub ?_ ?_
      · refine continuous_finsetSum _ fun k _ => ?_
        exact (continuous_const.mul (by fun_prop)).mul (hω_cont.pow k)
      · refine continuous_finsetSum _ fun pq _ => ?_
        exact (continuous_const.mul (by fun_prop)).mul (hω_cont.pow _)
    -- Compute the complex integral of `P_poly θ (ω (z_r θ))`!
    have hint_allow_zero :
        ∀ pq ∈ Allow,
          (∫ θ in (0 : ℝ)..(2 * Real.pi),
            ((2 * G pq.1 pq.2 : ℝ) : ℂ) *
              Complex.exp (((8 * (allowM pq : ℝ) * θ : ℝ) : ℂ) * Complex.I) *
              (ω (z_r θ)) ^ (allowB pq)) = 0 := by
      intro pq hpq
      simp only [Finset.mem_filter, Allow, Half] at hpq
      have hdeg1 : 1 ≤ 8 * allowM pq + (allowB pq : ℤ) := allow_deg_pos hpq.1.2 hpq.2
      let d : ℕ := (8 * allowM pq + (allowB pq : ℤ)).toNat
      have hd1 : 1 ≤ d := by dsimp [d]; omega
      have hd_cast : (d : ℤ) = 8 * allowM pq + (allowB pq : ℤ) := Int.toNat_of_nonneg (by omega)
      have hd_real : (d : ℝ) = 8 * (allowM pq : ℝ) + (allowB pq : ℝ) := by
        have := congrArg (Int.cast (R := ℝ)) hd_cast
        simpa using this
      have hrew :
          (fun θ : ℝ =>
            ((2 * G pq.1 pq.2 : ℝ) : ℂ) *
              Complex.exp (((8 * (allowM pq : ℝ) * θ : ℝ) : ℂ) * Complex.I) *
              (ω (z_r θ)) ^ (allowB pq)) =
          (fun θ : ℝ =>
            (((2 * G pq.1 pq.2 : ℝ) : ℂ) * ((r : ℂ) ^ (allowB pq))) *
              ((ψ (z_r θ)) ^ (allowB pq) * Complex.exp ((d : ℂ) * (θ : ℂ) * Complex.I))) := by
        ext θ
        rw [hω_fac (z_r θ)]
        dsimp [z_r]
        rw [mul_pow, mul_pow, ← Complex.exp_nat_mul]
        have hexp_comb :
            Complex.exp (((8 * (allowM pq : ℝ) * θ : ℝ) : ℂ) * Complex.I) *
                Complex.exp ((allowB pq : ℂ) * ((θ : ℂ) * Complex.I)) =
              Complex.exp ((d : ℂ) * (θ : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]
          congr 1
          have h1 : (d : ℂ) = ((d : ℝ) : ℂ) := by norm_cast
          rw [h1, hd_real]
          push_cast; ring
        calc
          ((2 * G pq.1 pq.2 : ℝ) : ℂ) *
              Complex.exp (((8 * (allowM pq : ℝ) * θ : ℝ) : ℂ) * Complex.I) *
              ((r : ℂ) ^ allowB pq * Complex.exp ((allowB pq : ℂ) * ((θ : ℂ) * Complex.I)) *
                ψ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ allowB pq)
              = (((2 * G pq.1 pq.2 : ℝ) : ℂ) * (r : ℂ) ^ allowB pq) *
                  (ψ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ allowB pq *
                    (Complex.exp (((8 * (allowM pq : ℝ) * θ : ℝ) : ℂ) * Complex.I) *
                      Complex.exp ((allowB pq : ℂ) * ((θ : ℂ) * Complex.I)))) := by ring
          _ = (((2 * G pq.1 pq.2 : ℝ) : ℂ) * (r : ℂ) ^ allowB pq) *
                (ψ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ allowB pq *
                  Complex.exp ((d : ℂ) * (θ : ℂ) * Complex.I)) := by rw [hexp_comb]
      rw [hrew, intervalIntegral.integral_const_mul]
      have hzero := cauchy_circle_pos_mode_zero (fun z => (ψ z) ^ (allowB pq))
        (hψ_diff.pow (allowB pq)) hr0 hr1 hd1
      dsimp [z_r]
      rw [hzero, mul_zero]
    have hint_target :
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∑ k ∈ Finset.Icc 1 8,
            (γ k : ℂ) * Complex.exp (((-8 * θ : ℝ) : ℂ) * Complex.I) * (ω (z_r θ)) ^ k) =
        ∑ k ∈ Finset.Icc 1 8,
          (γ k : ℂ) * ((2 * Real.pi : ℂ) * ((r : ℂ) ^ 8 * taylorCoeffAtZero 8 (fun z => (ω z) ^ k))) := by
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun k _ => ?_
        have hrew :
            (fun θ : ℝ => (γ k : ℂ) * Complex.exp (((-8 * θ : ℝ) : ℂ) * Complex.I) * (ω (z_r θ)) ^ k) =
              (fun θ : ℝ => (γ k : ℂ) * ((ω (z_r θ)) ^ k * Complex.exp (-(8 : ℂ) * (θ : ℂ) * Complex.I))) := by
          ext θ
          have : ((-8 * θ : ℝ) : ℂ) * Complex.I = -(8 : ℂ) * (θ : ℂ) * Complex.I := by push_cast; ring
          rw [this]; ring
        rw [hrew, intervalIntegral.integral_const_mul,
          ← cauchy_circle_eighth_coeff_integral (fun z => (ω z) ^ k) (hω_diff.pow k) hr0 hr1]
      · intro k _
        exact ((continuous_const.mul (by fun_prop)).mul (hω_cont.pow k)).intervalIntegrable _ _
    have hint_total :
        (∫ θ in (0 : ℝ)..(2 * Real.pi), P_poly θ (ω (z_r θ))) =
          ∑ k ∈ Finset.Icc 1 8,
            (γ k : ℂ) * ((2 * Real.pi : ℂ) * ((r : ℂ) ^ 8 * taylorCoeffAtZero 8 (fun z => (ω z) ^ k))) := by
      have h1 : IntervalIntegrable
          (fun θ : ℝ => ∑ k ∈ Finset.Icc 1 8,
            (γ k : ℂ) * Complex.exp (((-8 * θ : ℝ) : ℂ) * Complex.I) * (ω (z_r θ)) ^ k)
          MeasureTheory.volume 0 (2 * Real.pi) :=
        (continuous_finsetSum _ fun k _ =>
          (continuous_const.mul (by fun_prop)).mul (hω_cont.pow k)).intervalIntegrable _ _
      have h2_each : ∀ pq ∈ Allow, IntervalIntegrable
          (fun θ : ℝ => ((2 * G pq.1 pq.2 : ℝ) : ℂ) *
            Complex.exp (((8 * (allowM pq : ℝ) * θ : ℝ) : ℂ) * Complex.I) * (ω (z_r θ)) ^ (allowB pq))
          MeasureTheory.volume 0 (2 * Real.pi) := fun pq _ =>
        ((continuous_const.mul (by fun_prop)).mul (hω_cont.pow _)).intervalIntegrable _ _
      have h2 : IntervalIntegrable
          (fun θ : ℝ => ∑ pq ∈ Allow, ((2 * G pq.1 pq.2 : ℝ) : ℂ) *
            Complex.exp (((8 * (allowM pq : ℝ) * θ : ℝ) : ℂ) * Complex.I) * (ω (z_r θ)) ^ (allowB pq))
          MeasureTheory.volume 0 (2 * Real.pi) :=
        (continuous_finsetSum _ fun pq _ =>
          (continuous_const.mul (by fun_prop)).mul (hω_cont.pow _)).intervalIntegrable _ _
      dsimp [P_poly]
      rw [intervalIntegral.integral_sub h1 h2, hint_target,
        intervalIntegral.integral_finsetSum h2_each,
        Finset.sum_eq_zero hint_allow_zero, sub_zero]
    -- Take real parts and bound pointwise by `U`!
    have hre_comm :
        (∫ θ in (0 : ℝ)..(2 * Real.pi), P_poly θ (ω (z_r θ))).re =
          ∫ θ in (0 : ℝ)..(2 * Real.pi), (P_poly θ (ω (z_r θ))).re := by
      simpa using (Complex.reCLM.intervalIntegral_comp_comm (hInt_cont.intervalIntegrable 0 (2 * Real.pi))).symm
    have hre_lhs :
        (∑ k ∈ Finset.Icc 1 8,
          (γ k : ℂ) * ((2 * Real.pi : ℂ) * ((r : ℂ) ^ 8 * taylorCoeffAtZero 8 (fun z => (ω z) ^ k)))).re =
        (2 * Real.pi) * (r ^ 8 * ∑ k ∈ Finset.Icc 1 8, γ k * (taylorCoeffAtZero 8 (fun z => (ω z) ^ k)).re) := by
      rw [Complex.re_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hreal_fac :
          (γ k : ℂ) * ((2 * Real.pi : ℂ) * ((r : ℂ) ^ 8 * taylorCoeffAtZero 8 (fun z => (ω z) ^ k))) =
            (((2 * Real.pi) * (r ^ 8 * γ k) : ℝ) : ℂ) * taylorCoeffAtZero 8 (fun z => (ω z) ^ k) := by
        push_cast; ring
      rw [hreal_fac, Complex.re_ofReal_mul]
      ring
    have hre_le :
        (∫ θ in (0 : ℝ)..(2 * Real.pi), (P_poly θ (ω (z_r θ))).re) ≤ (2 * Real.pi) * U := by
      have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
        (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
        ((Complex.continuous_re.comp hInt_cont).intervalIntegrable 0 (2 * Real.pi))
        intervalIntegrable_const
        (fun θ _ => hdisk θ (hω_lt (z_r θ) (hzr_mem θ)).le)
      simpa [mul_comm] using hmono
    rw [hint_total, hre_lhs] at hre_comm
    rw [← hre_comm] at hre_le
    exact le_of_mul_le_mul_left hre_le (by positivity : 0 < 2 * Real.pi)
  -- Step 4: Send `r → 1⁻`!
  by_contra hgt
  push Not at hgt
  let S_val : ℝ := ∑ k ∈ Finset.Icc 1 8, γ k * (taylorCoeffAtZero 8 (fun z => (ω z) ^ k)).re
  have hcont : Continuous (fun r : ℝ => r ^ 8 * S_val) := by fun_prop
  have hlim : Filter.Tendsto (fun r : ℝ => r ^ 8 * S_val) (nhds 1) (nhds S_val) := by
    simpa using hcont.tendsto 1
  rcases Metric.eventually_nhds_iff.mp (hlim.eventually (lt_mem_nhds hgt)) with ⟨ε, hε, hball⟩
  let r : ℝ := 1 - min (ε / 2) (1 / 2)
  have hr0 : 0 < r := by
    have : min (ε / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
    dsimp [r]; linarith
  have hr1 : r < 1 := by
    have : 0 < min (ε / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
    dsimp [r]; linarith
  have hr_dist : dist r 1 < ε := by
    rw [Real.dist_eq]
    have h1 : 1 - r = min (ε / 2) (1 / 2) := by dsimp [r]; ring
    have h2 : |r - 1| = 1 - r := by rw [abs_sub_comm, abs_of_pos (by linarith)]
    have h3 : min (ε / 2) (1 / 2) ≤ ε / 2 := min_le_left _ _
    linarith
  have := hball hr_dist
  have := hcircle_r hr0 hr1
  have _ := hM
  linarith

/-- **Rank-1 `L²` Subordination Corollary**: Specializing the Bidisk Harmonic SOS Master Inequality
to `M = 1, B = 8, R = 1` yields `∑_{k=1}^8 γ_k Re ([z^8] (ω z)^k) ≤ √(∑_{k=1}^8 γ_k²)`. -/
theorem sum_gamma_re_eighth_coeff_le_sqrt
    (ω : ℂ → ℂ) (hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1))
    (hω0 : ω 0 = 0) (hω_lt : ∀ z ∈ Metric.ball 0 1, ‖ω z‖ < 1)
    (γ : ℕ → ℝ) :
    (∑ k ∈ Finset.Icc 1 8, γ k * (taylorCoeffAtZero 8 (fun z => (ω z) ^ k)).re) ≤
      Real.sqrt (∑ k ∈ Finset.Icc 1 8, γ k ^ 2) := by
  let S : ℝ := ∑ k ∈ Finset.Icc 1 8, γ k ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun k _ => sq_nonneg (γ k)
  rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
  · have hγ0 : ∀ k ∈ Finset.Icc 1 8, γ k = 0 := by
      intro k hk
      have hsq0 : γ k ^ 2 = 0 := by
        have hle : γ k ^ 2 ≤ S :=
          Finset.single_le_sum (fun j _ => sq_nonneg (γ j)) hk
        nlinarith [sq_nonneg (γ k)]
      exact sq_eq_zero_iff.mp hsq0
    change _ ≤ Real.sqrt S
    rw [← hS0, Real.sqrt_zero, Finset.sum_eq_zero fun k hk => by rw [hγ0 k hk, zero_mul]]
  · let σ : ℝ := Real.sqrt S
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hS_pos
    have hσ_sq : σ ^ 2 = S := Real.sq_sqrt hS_pos.le
    let A : ℕ → ℕ → ℕ → ℝ := fun m b r =>
      if r = 0 then
        if m = 1 ∧ b = 0 then Real.sqrt (σ / 2)
        else if m = 0 ∧ 1 ≤ b ∧ b ≤ 8 then -γ b / Real.sqrt (2 * σ)
        else 0
      else 0
    have hmaster :=
      sum_gamma_re_eighth_coeff_le_bidiskMajorant ω hω_diff hω0 hω_lt
        (M := 1) (B := 8) (R := 1) le_rfl le_rfl γ A
    have hG_eval : ∀ p q : ℕ × ℕ, bidiskGram 1 A p q = A p.1 p.2 0 * A q.1 q.2 0 := by
      intro p q; simp [bidiskGram]
    have hdiag : bidiskDiag 1 8 1 A = σ := by
      dsimp [bidiskDiag]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hG_eval]
      have hsq1 : Real.sqrt (σ / 2) * Real.sqrt (σ / 2) = σ / 2 :=
        Real.mul_self_sqrt (by positivity)
      have hsq2 : ∀ k : ℕ, (-γ k / Real.sqrt (2 * σ)) * (-γ k / Real.sqrt (2 * σ)) =
          γ k ^ 2 / (2 * σ) := fun k => by
        rw [div_mul_div_comm, Real.mul_self_sqrt (by positivity)]
        ring
      have hS_expand : S = γ 1 ^ 2 + γ 2 ^ 2 + γ 3 ^ 2 + γ 4 ^ 2 +
          γ 5 ^ 2 + γ 6 ^ 2 + γ 7 ^ 2 + γ 8 ^ 2 := by
        have hrange : Finset.range 9 = insert 0 (Finset.Icc 1 8) := by decide
        have hsum9 : (∑ k ∈ Finset.range 9, γ k ^ 2) = γ 0 ^ 2 + S := by
          dsimp [S]; rw [hrange, Finset.sum_insert (by simp)]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hsum9
        linarith
      dsimp only [A]
      norm_num only [↓reduceIte, and_self, and_true, and_false, false_and]
      simp only [hsq1, hsq2, add_zero, zero_add]
      have : γ 1 ^ 2 / (2 * σ) + γ 2 ^ 2 / (2 * σ) + γ 3 ^ 2 / (2 * σ) + γ 4 ^ 2 / (2 * σ) +
          γ 5 ^ 2 / (2 * σ) + γ 6 ^ 2 / (2 * σ) + γ 7 ^ 2 / (2 * σ) + γ 8 ^ 2 / (2 * σ) + σ / 2 =
          S / (2 * σ) + σ / 2 := by rw [hS_expand]; ring
      rw [this, ← hσ_sq]
      field_simp [hσ_pos.ne']
      ring
    have hoff1 : ∀ k ∈ Finset.Icc 1 8, bidiskOffCorr 1 8 1 A 1 k = -γ k := by
      intro k hk
      obtain ⟨hk1, hk8⟩ := Finset.mem_Icc.mp hk
      dsimp [bidiskOffCorr]
      rw [Finset.sum_singleton]
      simp only [zero_add, hG_eval]
      have hrange_pos : 0 ∈ Finset.range (9 - k) := Finset.mem_range.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ hrange_pos]
      have herase0 :
          ∑ b2 ∈ (Finset.range (9 - k)).erase 0, A 0 (b2 + k) 0 * A 1 b2 0 = 0 := by
        refine Finset.sum_eq_zero fun b2 hb2 => ?_
        have hb2_ne : b2 ≠ 0 := (Finset.mem_erase.mp hb2).1
        have hA1 : A 1 b2 0 = 0 := by dsimp [A]; simp [hb2_ne]
        rw [hA1, mul_zero]
      rw [herase0, add_zero, zero_add]
      have hA0k : A 0 k 0 = -γ k / Real.sqrt (2 * σ) := by
        dsimp [A]; simp [hk1, hk8]
      have hA10 : A 1 0 0 = Real.sqrt (σ / 2) := by simp [A]
      rw [hA0k, hA10]
      have hrad : Real.sqrt (2 * σ) = 2 * Real.sqrt (σ / 2) := by
        have h4 : (2 * σ : ℝ) = 4 * (σ / 2) := by ring
        have hsqrt4 : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [h4, Real.sqrt_mul (by norm_num), hsqrt4]
      have hrs_ne : Real.sqrt (σ / 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      rw [hrad]
      field_simp [hrs_ne]
    have hIcc21 : Finset.Icc 2 1 = ∅ := by decide
    have hmaj : bidiskMajorant 1 8 1 γ A = σ := by
      dsimp [bidiskMajorant]
      rw [hdiag, hIcc21, Finset.sum_empty, add_zero]
      have h0 : ∑ k ∈ Finset.Icc 1 8, |γ k + bidiskOffCorr 1 8 1 A 1 k| = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [hoff1 k hk, add_neg_cancel, abs_zero]
      rw [h0, add_zero]
    rwa [hmaj] at hmaster

/-- Pointwise `B₀` subordination bound `phiLaguerre c x ≤ e^{-x} √(∑_{k=0}^8 p_k(x)²)` for the
real parts `c_k = Re ([z^8] (ω z)^k)`. -/
theorem phiLaguerre_le_B0
    (ω : ℂ → ℂ) (hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1))
    (hω0 : ω 0 = 0) (hω_lt : ∀ z ∈ Metric.ball 0 1, ‖ω z‖ < 1) (x : ℝ) :
    phiLaguerre (fun k => (taylorCoeffAtZero 8 (fun z => (ω z) ^ k)).re) x ≤
      Real.exp (-x) * Real.sqrt (∑ k ∈ Finset.range 9, laguerreP k x ^ 2) := by
  unfold phiLaguerre
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine le_trans (sum_gamma_re_eighth_coeff_le_sqrt ω hω_diff hω0 hω_lt (fun k => laguerreP k x)) ?_
  refine Real.sqrt_le_sqrt ?_
  have hsub : Finset.Icc 1 8 ⊆ Finset.range 9 := by decide
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => sq_nonneg _

/-- Pointwise `B₂` second-derivative bound `|phiLaguerreDeriv2 c x| ≤ e^{-x} √(∑_{k=0}^8 d_{k,2}(x)²)`. -/
theorem abs_phiLaguerreDeriv2_le_B2
    (ω : ℂ → ℂ) (hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1))
    (hω0 : ω 0 = 0) (hω_lt : ∀ z ∈ Metric.ball 0 1, ‖ω z‖ < 1) (x : ℝ) :
    |phiLaguerreDeriv2 (fun k => (taylorCoeffAtZero 8 (fun z => (ω z) ^ k)).re) x| ≤
      Real.exp (-x) * Real.sqrt (∑ k ∈ Finset.range 9, laguerreD2 k x ^ 2) := by
  unfold phiLaguerreDeriv2
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have hsub : Finset.Icc 1 8 ⊆ Finset.range 9 := by decide
  rw [abs_le]
  constructor
  · have hm := sum_gamma_re_eighth_coeff_le_sqrt ω hω_diff hω0 hω_lt (fun k => -laguerreD2 k x)
    simp only [neg_mul, Finset.sum_neg_distrib, neg_sq] at hm
    have hrt : Real.sqrt (∑ k ∈ Finset.Icc 1 8, laguerreD2 k x ^ 2) ≤
        Real.sqrt (∑ k ∈ Finset.range 9, laguerreD2 k x ^ 2) :=
      Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => sq_nonneg _)
    linarith
  · refine le_trans (sum_gamma_re_eighth_coeff_le_sqrt ω hω_diff hω0 hω_lt (fun k => laguerreD2 k x)) ?_
    exact Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => sq_nonneg _)


/-! ## 3. Soundness of the 1D-Kronecker Bidisk SOS Certificate Checker and Interval Chains -/

private noncomputable def exp28Scale : ℝ :=
  (Nat.factorial 28 : ℝ) * (400 : ℝ) ^ 28

private lemma exp28Scale_pos : 0 < exp28Scale := by
  unfold exp28Scale
  positivity

private lemma laguerreScaleW_pos : 0 < ((laguerreScaleW : ℤ) : ℝ) := by
  unfold laguerreScaleW
  norm_num

private lemma nodeBoundScale_eq : ((nodeBoundScale : ℤ) : ℝ) = 100000 * exp28Scale := by
  unfold nodeBoundScale exp28Scale
  simp only [Nat.factorial]
  norm_num

private lemma derivBoundScaleSq_eq :
    ((derivBoundScaleSq : ℤ) : ℝ) = (1000 * exp28Scale) ^ 2 := by
  unfold derivBoundScaleSq exp28Scale
  simp only [Nat.factorial]
  norm_num

private lemma exp28Int_eq_real_sum (u : ℕ) :
    ((exp28Int (u : ℤ) : ℤ) : ℝ) =
      exp28Scale * ∑ j ∈ Finset.range 29, ((u : ℝ) / 400) ^ j / (j.factorial : ℝ) := by
  unfold exp28Int exp28Scale
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
    Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Nat.cast_mul, Nat.cast_one]
  ring

private lemma exp28Int_pos (u : ℕ) : 0 < ((exp28Int (u : ℤ) : ℤ) : ℝ) := by
  rw [exp28Int_eq_real_sum u]
  have h1 : (1 : ℝ) ≤ ∑ j ∈ Finset.range 29, ((u : ℝ) / 400) ^ j / (j.factorial : ℝ) := by
    have h0 : (0 : ℕ) ∈ Finset.range 29 := by decide
    have hle := Finset.single_le_sum
      (f := fun j : ℕ => ((u : ℝ) / 400) ^ j / (j.factorial : ℝ))
      (fun j _ => by positivity) h0
    simpa using hle
  nlinarith [exp28Scale_pos]

private lemma exp_neg_mul_exp28Int_le (u : ℕ) :
    Real.exp (-((u : ℝ) / 400)) * ((exp28Int (u : ℤ) : ℤ) : ℝ) ≤ exp28Scale := by
  let x : ℝ := (u : ℝ) / 400
  have hx_nn : 0 ≤ x := by dsimp [x]; positivity
  have hsum_le : ∑ j ∈ Finset.range 29, x ^ j / (j.factorial : ℝ) ≤ Real.exp x :=
    Real.sum_le_exp_of_nonneg hx_nn 29
  rw [exp28Int_eq_real_sum u]
  calc
    Real.exp (-x) * (exp28Scale * ∑ j ∈ Finset.range 29, x ^ j / (j.factorial : ℝ))
        = exp28Scale * (Real.exp (-x) * ∑ j ∈ Finset.range 29, x ^ j / (j.factorial : ℝ)) := by ring
    _ ≤ exp28Scale * (Real.exp (-x) * Real.exp x) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos _).le) exp28Scale_pos.le
    _ = exp28Scale := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

private lemma sumLaguerreIntPSq_eq_real (u : ℤ) :
    ((sumLaguerreIntPSq u : ℤ) : ℝ) =
      ((laguerreScaleW : ℤ) : ℝ) ^ 2 * ∑ k ∈ Finset.range 9, laguerreP k ((u : ℝ) / 400) ^ 2 := by
  dsimp [sumLaguerreIntPSq, sumLaguerreIntPSq.loop]
  push_cast
  rw [laguerreIntP_eq_real 0 (by decide) u, laguerreIntP_eq_real 1 (by decide) u,
    laguerreIntP_eq_real 2 (by decide) u, laguerreIntP_eq_real 3 (by decide) u,
    laguerreIntP_eq_real 4 (by decide) u, laguerreIntP_eq_real 5 (by decide) u,
    laguerreIntP_eq_real 6 (by decide) u, laguerreIntP_eq_real 7 (by decide) u,
    laguerreIntP_eq_real 8 (by decide) u]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring

private lemma sumLaguerreIntD2Sq_eq_real (u : ℤ) :
    ((sumLaguerreIntD2Sq u : ℤ) : ℝ) =
      ((laguerreScaleW : ℤ) : ℝ) ^ 2 * ∑ k ∈ Finset.range 9, laguerreD2 k ((u : ℝ) / 400) ^ 2 := by
  dsimp [sumLaguerreIntD2Sq, sumLaguerreIntD2Sq.loop]
  push_cast
  rw [laguerreIntD2_eq_real 0 (by decide) u, laguerreIntD2_eq_real 1 (by decide) u,
    laguerreIntD2_eq_real 2 (by decide) u, laguerreIntD2_eq_real 3 (by decide) u,
    laguerreIntD2_eq_real 4 (by decide) u, laguerreIntD2_eq_real 5 (by decide) u,
    laguerreIntD2_eq_real 6 (by decide) u, laguerreIntD2_eq_real 7 (by decide) u,
    laguerreIntD2_eq_real 8 (by decide) u]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring

private lemma intAbs_cast_real (x : ℤ) : ((intAbs x : ℤ) : ℝ) = |(x : ℝ)| := by
  unfold intAbs
  split_ifs with h
  · have hr : (x : ℝ) < 0 := by exact_mod_cast h
    rw [Int.cast_neg, abs_of_neg hr]
  · have hx : 0 ≤ x := by omega
    have hr : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    rw [abs_of_nonneg hr]

private lemma list_getD_drop {α : Type} :
    ∀ (k : ℕ) (l : List α) (d : α) (j : ℕ), (l.drop k).getD j d = l.getD (k + j) d
  | 0, l, d, j => by simp
  | k + 1, [], d, j => by simp
  | k + 1, _ :: xs, d, j => by
      simp only [List.drop_succ_cons, list_getD_drop k xs d j]
      have : k + 1 + j = (k + j) + 1 := by omega
      rw [this, List.getD_cons_succ]

private lemma zipPackedRowDot_eq {R : ℕ} (hR1 : 1 ≤ R) (hR16 : R ≤ 16) :
    ∀ (r1 r2 : List (List ℕ)),
      (∀ v ∈ r1, v.length = R ∧ ∀ x ∈ v, x < 1048576) →
      (∀ v ∈ r2, v.length = R ∧ ∀ x ∈ v, x < 1048576) →
      zipPackedRowDot (kroneckerBase ^ (R - 1)) (r1.map packBiasedVec) (r2.map packBiasedVec) =
        (∑ j ∈ Finset.range (min r1.length r2.length),
            ∑ r ∈ Finset.range R, (r1.getD j []).getD r 0 * (r2.getD j []).getD r 0,
          ∑ j ∈ Finset.range (min r1.length r2.length),
            ((∑ r ∈ Finset.range R, (r1.getD j []).getD r 0) +
              (∑ r ∈ Finset.range R, (r2.getD j []).getD r 0)),
          min r1.length r2.length)
  | [], _, _, _ => by simp [zipPackedRowDot]
  | _ :: _, [], _, _ => by simp [zipPackedRowDot]
  | v1 :: t1, v2 :: t2, h1, h2 => by
      have hv1 := h1 v1 List.mem_cons_self
      have hv2 := h2 v2 List.mem_cons_self
      have ht1 : ∀ v ∈ t1, v.length = R ∧ ∀ x ∈ v, x < 1048576 :=
        fun v hv => h1 v (List.mem_cons_of_mem _ hv)
      have ht2 : ∀ v ∈ t2, v.length = R ∧ ∀ x ∈ v, x < 1048576 :=
        fun v hv => h2 v (List.mem_cons_of_mem _ hv)
      have hih := zipPackedRowDot_eq hR1 hR16 t1 t2 ht1 ht2
      have hdot := packBiasedVec_kronecker_dot hR1 hR16 hv1.1 hv2.1 hv1.2 hv2.2
      have hmin : min (v1 :: t1).length (v2 :: t2).length = min t1.length t2.length + 1 := by
        simp only [List.length_cons]
        omega
      simp only [List.map_cons, zipPackedRowDot, hih, hdot.1, hdot.2.1, hdot.2.2, hmin]
      refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · rw [Finset.sum_range_succ'
          (fun j => ∑ r ∈ Finset.range R, ((v1 :: t1).getD j []).getD r 0 * ((v2 :: t2).getD j []).getD r 0)
          (min t1.length t2.length)]
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        omega
      · rw [Finset.sum_range_succ'
          (fun j => (∑ r ∈ Finset.range R, ((v1 :: t1).getD j []).getD r 0) +
            (∑ r ∈ Finset.range R, ((v2 :: t2).getD j []).getD r 0))
          (min t1.length t2.length)]
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        omega

private lemma signedRowPairCorr_eq {R : ℕ} (hR1 : 1 ≤ R) (hR16 : R ≤ 16)
    (r1 r2 : List (List ℕ))
    (h1 : ∀ v ∈ r1, v.length = R ∧ ∀ x ∈ v, x < 1048576)
    (h2 : ∀ v ∈ r2, v.length = R ∧ ∀ x ∈ v, x < 1048576) :
    signedRowPairCorr R (kroneckerBase ^ (R - 1))
        (r1.map packBiasedVec) (r2.map packBiasedVec) =
      ∑ j ∈ Finset.range (min r1.length r2.length),
        ∑ r ∈ Finset.range R,
          ((((r1.getD j []).getD r 0 : ℕ) : ℤ) - (entryBias : ℤ)) *
            ((((r2.getD j []).getD r 0 : ℕ) : ℤ) - (entryBias : ℤ)) := by
  unfold signedRowPairCorr
  rw [zipPackedRowDot_eq hR1 hR16 r1 r2 h1 h2]
  dsimp only
  let L := min r1.length r2.length
  let B : ℤ := (entryBias : ℤ)
  have hcast :
      (Int.ofNat
          ((∑ j ∈ Finset.range L, ∑ r ∈ Finset.range R,
              (r1.getD j []).getD r 0 * (r2.getD j []).getD r 0) +
            L * R * entryBias * entryBias) -
        Int.ofNat
          (entryBias * ∑ j ∈ Finset.range L,
            ((∑ r ∈ Finset.range R, (r1.getD j []).getD r 0) +
              (∑ r ∈ Finset.range R, (r2.getD j []).getD r 0)))) =
      (∑ j ∈ Finset.range L, ∑ r ∈ Finset.range R,
          (((r1.getD j []).getD r 0 : ℕ) : ℤ) * (((r2.getD j []).getD r 0 : ℕ) : ℤ)) +
        (L : ℤ) * (R : ℤ) * B * B -
        B * ∑ j ∈ Finset.range L,
          ((∑ r ∈ Finset.range R, (((r1.getD j []).getD r 0 : ℕ) : ℤ)) +
            (∑ r ∈ Finset.range R, (((r2.getD j []).getD r 0 : ℕ) : ℤ))) := by
    simp only [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_sum, B]
  rw [hcast]
  have hexpand :
      (∑ j ∈ Finset.range L, ∑ r ∈ Finset.range R,
          ((((r1.getD j []).getD r 0 : ℕ) : ℤ) - B) *
            ((((r2.getD j []).getD r 0 : ℕ) : ℤ) - B)) =
        (∑ j ∈ Finset.range L, ∑ r ∈ Finset.range R,
            (((r1.getD j []).getD r 0 : ℕ) : ℤ) * (((r2.getD j []).getD r 0 : ℕ) : ℤ)) +
          (∑ j ∈ Finset.range L, ∑ r ∈ Finset.range R, (B * B)) -
          (∑ j ∈ Finset.range L, ∑ r ∈ Finset.range R,
            B * ((((r1.getD j []).getD r 0 : ℕ) : ℤ) + (((r2.getD j []).getD r 0 : ℕ) : ℤ))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hexpand]
  have hconst : (∑ _j ∈ Finset.range L, ∑ _r ∈ Finset.range R, (B * B)) =
      (L : ℤ) * (R : ℤ) * B * B := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hlin :
      (∑ j ∈ Finset.range L, ∑ r ∈ Finset.range R,
          B * ((((r1.getD j []).getD r 0 : ℕ) : ℤ) + (((r2.getD j []).getD r 0 : ℕ) : ℤ))) =
        B * ∑ j ∈ Finset.range L,
          ((∑ r ∈ Finset.range R, (((r1.getD j []).getD r 0 : ℕ) : ℤ)) +
            (∑ r ∈ Finset.range R, (((r2.getD j []).getD r 0 : ℕ) : ℤ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [hconst, hlin]

private lemma list_drop_map {α β : Type} (f : α → β) :
    ∀ (k : ℕ) (l : List α), (l.map f).drop k = (l.drop k).map f
  | 0, l => by simp
  | _ + 1, [] => by simp
  | k + 1, _ :: xs => by
      simp only [List.map_cons, List.drop_succ_cons]
      exact list_drop_map f k xs

private lemma list_mem_of_mem_drop {α : Type} :
    ∀ (k : ℕ) (l : List α) {x : α}, x ∈ l.drop k → x ∈ l
  | 0, _, _, hx => hx
  | _ + 1, [], _, hx => by simp at hx
  | k + 1, _ :: xs, _, hx => List.mem_cons_of_mem _ (list_mem_of_mem_drop k xs hx)

private def certIntA (ugrid : List (List (List ℕ))) (m b r : ℕ) : ℤ :=
  ((((ugrid.getD m []).getD b []).getD r 0 : ℕ) : ℤ) - (entryBias : ℤ)

private noncomputable def certRealA (c : BidiskNodeCert) (m b r : ℕ) : ℝ :=
  (certIntA c.ugrid m b r : ℝ) / (c.scale : ℝ)

private lemma diagPackedGridSum_eq {B R : ℕ} (hR1 : 1 ≤ R) (hR16 : R ≤ 16) :
    ∀ (rs : List (List (List ℕ))),
      (∀ row ∈ rs, row.length = B + 1 ∧ ∀ v ∈ row, v.length = R ∧ ∀ x ∈ v, x < 1048576) →
      diagPackedGridSum R (kroneckerBase ^ (R - 1))
          (rs.map (fun row => row.map packBiasedVec)) =
        ∑ m ∈ Finset.range rs.length,
          ∑ b ∈ Finset.range (B + 1),
            ∑ r ∈ Finset.range R, certIntA rs m b r * certIntA rs m b r
  | [], _ => by simp [diagPackedGridSum]
  | row :: tail, hrows => by
      have hrow := hrows row List.mem_cons_self
      have htail : ∀ row' ∈ tail,
          row'.length = B + 1 ∧ ∀ v ∈ row', v.length = R ∧ ∀ x ∈ v, x < 1048576 :=
        fun row' hmem => hrows row' (List.mem_cons_of_mem _ hmem)
      simp only [List.map_cons, diagPackedGridSum, List.length_cons,
        diagPackedGridSum_eq hR1 hR16 tail htail,
        signedRowPairCorr_eq hR1 hR16 row row hrow.2 hrow.2, hrow.1, min_self]
      rw [Finset.sum_range_succ' _ tail.length, add_comm]
      rfl

private lemma sumPackedRowsAtShift_eq {B R db : ℕ} (hR1 : 1 ≤ R) (hR16 : R ≤ 16)
    (hdb : db ≤ B + 1) :
    ∀ (rs1 rs2 : List (List (List ℕ))),
      (∀ row ∈ rs1, row.length = B + 1 ∧ ∀ v ∈ row, v.length = R ∧ ∀ x ∈ v, x < 1048576) →
      (∀ row ∈ rs2, row.length = B + 1 ∧ ∀ v ∈ row, v.length = R ∧ ∀ x ∈ v, x < 1048576) →
      sumPackedRowsAtShift R (kroneckerBase ^ (R - 1)) db
          (rs1.map (fun row => row.map packBiasedVec))
          (rs2.map (fun row => row.map packBiasedVec)) =
        2 * ∑ m1 ∈ Finset.range (min rs1.length rs2.length),
          ∑ b2 ∈ Finset.range (B + 1 - db),
            ∑ r ∈ Finset.range R, certIntA rs1 m1 (b2 + db) r * certIntA rs2 m1 b2 r
  | [], _, _, _ => by simp [sumPackedRowsAtShift]
  | _ :: _, [], _, _ => by simp [sumPackedRowsAtShift]
  | row1 :: t1, row2 :: t2, h1, h2 => by
      have hr1 := h1 row1 List.mem_cons_self
      have hr2 := h2 row2 List.mem_cons_self
      have ht1 : ∀ row ∈ t1,
          row.length = B + 1 ∧ ∀ v ∈ row, v.length = R ∧ ∀ x ∈ v, x < 1048576 :=
        fun row hmem => h1 row (List.mem_cons_of_mem _ hmem)
      have ht2 : ∀ row ∈ t2,
          row.length = B + 1 ∧ ∀ v ∈ row, v.length = R ∧ ∀ x ∈ v, x < 1048576 :=
        fun row hmem => h2 row (List.mem_cons_of_mem _ hmem)
      have hdrop_mem : ∀ v ∈ row1.drop db, v.length = R ∧ ∀ x ∈ v, x < 1048576 :=
        fun v hv => hr1.2 v (list_mem_of_mem_drop db row1 hv)
      have hmin_b : min (row1.drop db).length row2.length = B + 1 - db := by
        rw [List.length_drop, hr1.1, hr2.1]
        omega
      have hmin_m : min (row1 :: t1).length (row2 :: t2).length = min t1.length t2.length + 1 := by
        simp only [List.length_cons]
        omega
      simp only [List.map_cons, sumPackedRowsAtShift, list_drop_map,
        sumPackedRowsAtShift_eq hR1 hR16 hdb t1 t2 ht1 ht2,
        signedRowPairCorr_eq hR1 hR16 (row1.drop db) row2 hdrop_mem hr2.2,
        hmin_b, hmin_m]
      rw [Finset.sum_range_succ' _ (min t1.length t2.length), mul_add, add_comm]
      congr 1
      congr 1
      refine Finset.sum_congr rfl fun b2 _ => ?_
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp [certIntA]
      rw [List.getD_cons_zero, List.getD_cons_zero, list_getD_drop, Nat.add_comm db b2]

private lemma sumPackedRowsAtShift_real_eq (c : BidiskNodeCert)
    (hM_len : c.ugrid.length = c.mMax + 1)
    (hR1 : 1 ≤ c.rank) (hR16 : c.rank ≤ 16) (hS1 : 1 ≤ c.scale)
    (hrows : ∀ row ∈ c.ugrid,
      row.length = c.bMax + 1 ∧ ∀ v ∈ row, v.length = c.rank ∧ ∀ x ∈ v, x < 1048576)
    {dm db : ℕ} (hdm : dm ≤ c.mMax + 1) (hdb : db ≤ c.bMax + 1) :
    let pgrid := c.ugrid.map (fun row => row.map packBiasedVec)
    ((sumPackedRowsAtShift c.rank (kroneckerBase ^ (c.rank - 1)) db
        pgrid (pgrid.drop dm) : ℤ) : ℝ) =
      (c.scale : ℝ) ^ 2 * bidiskOffCorr c.mMax c.bMax c.rank (certRealA c) dm db := by
  intro pgrid
  have hdrop_rows : ∀ row ∈ c.ugrid.drop dm,
      row.length = c.bMax + 1 ∧ ∀ v ∈ row, v.length = c.rank ∧ ∀ x ∈ v, x < 1048576 :=
    fun row hmem => hrows row (list_mem_of_mem_drop dm c.ugrid hmem)
  dsimp only [pgrid]
  rw [list_drop_map, sumPackedRowsAtShift_eq hR1 hR16 hdb c.ugrid (c.ugrid.drop dm) hrows hdrop_rows]
  have hmin : min c.ugrid.length (c.ugrid.drop dm).length = c.mMax + 1 - dm := by
    rw [List.length_drop, hM_len]
    omega
  rw [hmin]
  have hs_ne : (c.scale : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp [bidiskOffCorr, bidiskGram, certRealA]
  push_cast
  rw [show (c.scale : ℝ) ^ 2 *
      (2 * ∑ m1 ∈ Finset.range (c.mMax + 1 - dm),
        ∑ b2 ∈ Finset.range (c.bMax + 1 - db),
          ∑ r ∈ Finset.range c.rank,
            ((certIntA c.ugrid m1 (b2 + db) r : ℝ) / (c.scale : ℝ)) *
              ((certIntA c.ugrid (m1 + dm) b2 r : ℝ) / (c.scale : ℝ))) =
      2 * ∑ m1 ∈ Finset.range (c.mMax + 1 - dm),
        ∑ b2 ∈ Finset.range (c.bMax + 1 - db),
          ∑ r ∈ Finset.range c.rank,
            ((c.scale : ℝ) ^ 2 *
              (((certIntA c.ugrid m1 (b2 + db) r : ℝ) / (c.scale : ℝ)) *
                ((certIntA c.ugrid (m1 + dm) b2 r : ℝ) / (c.scale : ℝ)))) by
    rw [← mul_assoc, mul_comm ((c.scale : ℝ) ^ 2) 2, mul_assoc, Finset.mul_sum]
    refine congrArg (2 * ·) (Finset.sum_congr rfl fun m1 _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b2 _ => ?_
    rw [Finset.mul_sum]]
  congr 1
  refine Finset.sum_congr rfl fun m1 _ => ?_
  refine Finset.sum_congr rfl fun b2 _ => ?_
  refine Finset.sum_congr rfl fun r _ => ?_
  have hget : certIntA (c.ugrid.drop dm) m1 b2 r = certIntA c.ugrid (m1 + dm) b2 r := by
    dsimp [certIntA]
    rw [list_getD_drop, Nat.add_comm dm m1]
  rw [hget]
  field_simp [hs_ne]

private lemma diagPackedGridSum_real_eq (c : BidiskNodeCert)
    (hM_len : c.ugrid.length = c.mMax + 1)
    (hR1 : 1 ≤ c.rank) (hR16 : c.rank ≤ 16) (hS1 : 1 ≤ c.scale)
    (hrows : ∀ row ∈ c.ugrid,
      row.length = c.bMax + 1 ∧ ∀ v ∈ row, v.length = c.rank ∧ ∀ x ∈ v, x < 1048576) :
    ((diagPackedGridSum c.rank (kroneckerBase ^ (c.rank - 1))
        (c.ugrid.map (fun row => row.map packBiasedVec)) : ℤ) : ℝ) =
      (c.scale : ℝ) ^ 2 * bidiskDiag c.mMax c.bMax c.rank (certRealA c) := by
  rw [diagPackedGridSum_eq hR1 hR16 c.ugrid hrows, hM_len]
  have hs_ne : (c.scale : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp [bidiskDiag, bidiskGram, certRealA]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  field_simp [hs_ne]

private lemma targetResidualPackedSum_real_eq (c : BidiskNodeCert)
    (hM1 : 1 ≤ c.mMax) (hB8 : 8 ≤ c.bMax) (hM_len : c.ugrid.length = c.mMax + 1)
    (hR1 : 1 ≤ c.rank) (hR16 : c.rank ≤ 16) (hS1 : 1 ≤ c.scale)
    (hrows : ∀ row ∈ c.ugrid,
      row.length = c.bMax + 1 ∧ ∀ v ∈ row, v.length = c.rank ∧ ∀ x ∈ v, x < 1048576) :
    let pgrid := c.ugrid.map (fun row => row.map packBiasedVec)
    ∀ (n : ℕ), n ≤ 8 →
      ((targetResidualPackedSum c.rank (kroneckerBase ^ (c.rank - 1))
          (c.u : ℤ) ((c.scale : ℤ) * (c.scale : ℤ)) pgrid (pgrid.drop 1) n : ℤ) : ℝ) =
        (((laguerreScaleW : ℤ) : ℝ) * (c.scale : ℝ) ^ 2) *
          ∑ k ∈ Finset.Icc 1 n,
            |laguerreP k ((c.u : ℝ) / 400) +
              bidiskOffCorr c.mMax c.bMax c.rank (certRealA c) 1 k| := by
  intro pgrid
  have hs_pos : 0 < (c.scale : ℝ) ^ 2 := by
    have : (0 : ℝ) < (c.scale : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hWs_pos : 0 < ((laguerreScaleW : ℤ) : ℝ) * (c.scale : ℝ) ^ 2 :=
    mul_pos laguerreScaleW_pos hs_pos
  intro n
  induction n with
  | zero =>
      intro _
      simp [targetResidualPackedSum]
  | succ k ih =>
      intro hk8
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : (k + 1) ∉ Finset.Icc 1 k := by
        simp only [Finset.mem_Icc]; omega
      simp only [targetResidualPackedSum, Int.cast_add, intAbs_cast_real,
        ih (by omega), hIcc, Finset.sum_insert hnotmem, mul_add]
      congr 1
      push_cast
      rw [laguerreIntP_eq_real (k + 1) hk8 (c.u : ℤ),
        sumPackedRowsAtShift_real_eq c hM_len hR1 hR16 hS1 hrows (by omega) (by omega)]
      have hfac :
          (c.scale : ℝ) * (c.scale : ℝ) *
              (((laguerreScaleW : ℤ) : ℝ) * laguerreP (k + 1) (((c.u : ℤ) : ℝ) / 400)) +
            ((laguerreScaleW : ℤ) : ℝ) *
              ((c.scale : ℝ) ^ 2 * bidiskOffCorr c.mMax c.bMax c.rank (certRealA c) 1 (k + 1)) =
          (((laguerreScaleW : ℤ) : ℝ) * (c.scale : ℝ) ^ 2) *
            (laguerreP (k + 1) ((c.u : ℝ) / 400) +
              bidiskOffCorr c.mMax c.bMax c.rank (certRealA c) 1 (k + 1)) := by
        simp only [Int.cast_natCast]
        ring
      rw [hfac, abs_mul, abs_of_pos hWs_pos]

private lemma higherForbiddenPackedDbSum_real_eq (c : BidiskNodeCert)
    (hM_len : c.ugrid.length = c.mMax + 1)
    (hR1 : 1 ≤ c.rank) (hR16 : c.rank ≤ 16) (hS1 : 1 ≤ c.scale)
    (hrows : ∀ row ∈ c.ugrid,
      row.length = c.bMax + 1 ∧ ∀ v ∈ row, v.length = c.rank ∧ ∀ x ∈ v, x < 1048576)
    {dm : ℕ} (hdm : dm ≤ c.mMax + 1) :
    let pgrid := c.ugrid.map (fun row => row.map packBiasedVec)
    ∀ (n : ℕ), n ≤ c.bMax →
      ((higherForbiddenPackedDbSum c.rank (kroneckerBase ^ (c.rank - 1))
          pgrid (pgrid.drop dm) n : ℤ) : ℝ) =
        (((laguerreScaleW : ℤ) : ℝ) * (c.scale : ℝ) ^ 2) *
          ∑ db ∈ Finset.Icc 1 n,
            |bidiskOffCorr c.mMax c.bMax c.rank (certRealA c) dm db| := by
  intro pgrid
  have hs_pos : 0 < (c.scale : ℝ) ^ 2 := by
    have : (0 : ℝ) < (c.scale : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hWs_pos : 0 < ((laguerreScaleW : ℤ) : ℝ) * (c.scale : ℝ) ^ 2 :=
    mul_pos laguerreScaleW_pos hs_pos
  intro n
  induction n with
  | zero =>
      intro _
      simp [higherForbiddenPackedDbSum]
  | succ db ih =>
      intro hdb_le
      have hIcc : Finset.Icc 1 (db + 1) = insert (db + 1) (Finset.Icc 1 db) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : (db + 1) ∉ Finset.Icc 1 db := by
        simp only [Finset.mem_Icc]; omega
      simp only [higherForbiddenPackedDbSum, Int.cast_add, intAbs_cast_real,
        ih (by omega), hIcc, Finset.sum_insert hnotmem, mul_add]
      congr 1
      push_cast
      rw [sumPackedRowsAtShift_real_eq c hM_len hR1 hR16 hS1 hrows hdm (by omega)]
      rw [← mul_assoc, abs_mul, abs_of_pos hWs_pos]

private lemma higherForbiddenPackedDmSum_real_eq (c : BidiskNodeCert)
    (hM_len : c.ugrid.length = c.mMax + 1)
    (hR1 : 1 ≤ c.rank) (hR16 : c.rank ≤ 16) (hS1 : 1 ≤ c.scale)
    (hrows : ∀ row ∈ c.ugrid,
      row.length = c.bMax + 1 ∧ ∀ v ∈ row, v.length = c.rank ∧ ∀ x ∈ v, x < 1048576) :
    let pgrid := c.ugrid.map (fun row => row.map packBiasedVec)
    ∀ (m : ℕ), m ≤ c.mMax →
      ((higherForbiddenPackedDmSum c.rank (kroneckerBase ^ (c.rank - 1)) c.bMax
          pgrid m : ℤ) : ℝ) =
        (((laguerreScaleW : ℤ) : ℝ) * (c.scale : ℝ) ^ 2) *
          ∑ dm ∈ Finset.Icc 2 m,
            ∑ db ∈ Finset.Icc 1 (min c.bMax (8 * dm)),
              |bidiskOffCorr c.mMax c.bMax c.rank (certRealA c) dm db| := by
  intro pgrid m
  induction m with
  | zero =>
      intro _
      simp [higherForbiddenPackedDmSum]
  | succ m1 ih =>
      cases m1 with
      | zero =>
          intro _
          simp [higherForbiddenPackedDmSum]
      | succ d =>
          intro hd_le
          have hIcc : Finset.Icc 2 (d + 2) = insert (d + 2) (Finset.Icc 2 (d + 1)) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnotmem : (d + 2) ∉ Finset.Icc 2 (d + 1) := by
            simp only [Finset.mem_Icc]; omega
          simp only [higherForbiddenPackedDmSum, Int.cast_add, ih (by omega),
            hIcc, Finset.sum_insert hnotmem, mul_add]
          congr 1
          exact higherForbiddenPackedDbSum_real_eq c hM_len hR1 hR16 hS1 hrows
            (by omega) (min c.bMax (8 * (d + 2))) (Nat.min_le_left _ _)

/-- **Soundness of `checkBidiskNode`**: If `checkBidiskNode c = true`, then for every holomorphic
`ω : 𝔻 → 𝔻` with `ω 0 = 0`, setting `c_ω k = Re ([z^8] (ω z)^k)`:
1. `phiLaguerre c_ω (c.u / 400) ≤ c.bNum / 100000`, and
2. `∀ y ≥ c.u / 400, |phiLaguerreDeriv2 c_ω y| ≤ c.m2Num / 1000`. -/
theorem checkBidiskNode_sound
    (c : BidiskNodeCert) (hvalid : checkBidiskNode c = true)
    (ω : ℂ → ℂ) (hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1))
    (hω0 : ω 0 = 0) (hω_lt : ∀ z ∈ Metric.ball 0 1, ‖ω z‖ < 1) :
    let c_ω : ℕ → ℝ := fun k => (taylorCoeffAtZero 8 (fun z => (ω z) ^ k)).re
    phiLaguerre c_ω ((c.u : ℝ) / 400) ≤ (c.bNum : ℝ) / 100000 ∧
      ∀ y : ℝ, (c.u : ℝ) / 400 ≤ y → |phiLaguerreDeriv2 c_ω y| ≤ (c.m2Num : ℝ) / 1000 := by
  intro c_ω
  have hshape : checkBiasedGridShape c = true := by
    unfold checkBidiskNode at hvalid
    cases hs : checkBiasedGridShape c
    · simp [hs] at hvalid
    · rfl
  unfold checkBidiskNode at hvalid
  simp only [hshape, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    withStrictNat_eq, withStrictPackedGrid_eq] at hvalid
  simp only [checkBiasedGridShape, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hshape
  rcases hshape with ⟨⟨⟨⟨⟨⟨hM1, hB8⟩, hR1⟩, hR16⟩, hS1⟩, hM_len⟩, hrows⟩
  simp only [checkPackedBidiskMajorant, Bool.and_eq_true, decide_eq_true_eq] at hvalid
  rcases hvalid with ⟨hokB, hokM2⟩
  let x : ℝ := (c.u : ℝ) / 400
  have he28_le : Real.exp (-x) * ((exp28Int (c.u : ℤ) : ℤ) : ℝ) ≤ exp28Scale :=
    exp_neg_mul_exp28Int_le c.u
  have hs_pos : 0 < (c.scale : ℝ) ^ 2 := by
    have : (0 : ℝ) < (c.scale : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hWs_pos : 0 < ((laguerreScaleW : ℤ) : ℝ) * (c.scale : ℝ) ^ 2 :=
    mul_pos laguerreScaleW_pos hs_pos
  have hexp28_pos : 0 < exp28Scale := exp28Scale_pos
  constructor
  · -- Part 1: `phiLaguerre c_ω x ≤ c.bNum / 100000`.
    have hokB_real :
        ((nodeBoundScale : ℤ) : ℝ) *
          ((((laguerreScaleW : ℤ) : ℝ) *
              ((diagPackedGridSum c.rank (kroneckerBase ^ (c.rank - 1))
                (c.ugrid.map (fun row => row.map packBiasedVec)) : ℤ) : ℝ)) +
            ((targetResidualPackedSum c.rank (kroneckerBase ^ (c.rank - 1)) (c.u : ℤ)
              ((c.scale : ℤ) * (c.scale : ℤ))
              (c.ugrid.map (fun row => row.map packBiasedVec))
              ((c.ugrid.map (fun row => row.map packBiasedVec)).drop 1) 8 : ℤ) : ℝ) +
            ((higherForbiddenPackedDmSum c.rank (kroneckerBase ^ (c.rank - 1)) c.bMax
              (c.ugrid.map (fun row => row.map packBiasedVec)) c.mMax : ℤ) : ℝ)) ≤
        (c.bNum : ℝ) * ((laguerreScaleW : ℤ) : ℝ) * ((c.scale : ℝ) * (c.scale : ℝ)) *
          ((exp28Int (c.u : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast hokB
    rw [nodeBoundScale_eq,
      diagPackedGridSum_real_eq c hM_len hR1 hR16 hS1 hrows,
      targetResidualPackedSum_real_eq c hM1 hB8 hM_len hR1 hR16 hS1 hrows 8 le_rfl,
      higherForbiddenPackedDmSum_real_eq c hM_len hR1 hR16 hS1 hrows c.mMax le_rfl] at hokB_real
    let U_maj := bidiskMajorant c.mMax c.bMax c.rank (fun k => laguerreP k x) (certRealA c)
    have hmaj_factor :
        (((laguerreScaleW : ℤ) : ℝ) * ((c.scale : ℝ) ^ 2 * bidiskDiag c.mMax c.bMax c.rank (certRealA c))) +
          ((((laguerreScaleW : ℤ) : ℝ) * (c.scale : ℝ) ^ 2) *
            ∑ k ∈ Finset.Icc 1 8, |laguerreP k x + bidiskOffCorr c.mMax c.bMax c.rank (certRealA c) 1 k|) +
          ((((laguerreScaleW : ℤ) : ℝ) * (c.scale : ℝ) ^ 2) *
            ∑ dm ∈ Finset.Icc 2 c.mMax,
              ∑ db ∈ Finset.Icc 1 (min c.bMax (8 * dm)),
                |bidiskOffCorr c.mMax c.bMax c.rank (certRealA c) dm db|) =
        (((laguerreScaleW : ℤ) : ℝ) * (c.scale : ℝ) ^ 2) * U_maj := by
      dsimp [U_maj, bidiskMajorant]
      ring
    dsimp only [x] at hmaj_factor
    rw [hmaj_factor] at hokB_real
    have hU_le_e28 :
        100000 * exp28Scale * U_maj ≤ (c.bNum : ℝ) * ((exp28Int (c.u : ℤ) : ℤ) : ℝ) := by
      apply le_of_mul_le_mul_right _ hWs_pos
      calc
        (100000 * exp28Scale * U_maj) * (((laguerreScaleW : ℤ) : ℝ) * (c.scale : ℝ) ^ 2)
            = (100000 * exp28Scale) * ((((laguerreScaleW : ℤ) : ℝ) * (c.scale : ℝ) ^ 2) * U_maj) := by ring
        _ ≤ (c.bNum : ℝ) * ((laguerreScaleW : ℤ) : ℝ) * ((c.scale : ℝ) * (c.scale : ℝ)) *
              ((exp28Int (c.u : ℤ) : ℤ) : ℝ) := hokB_real
        _ = ((c.bNum : ℝ) * ((exp28Int (c.u : ℤ) : ℤ) : ℝ)) *
              (((laguerreScaleW : ℤ) : ℝ) * (c.scale : ℝ) ^ 2) := by ring
    have hexpU :
        100000 * exp28Scale * (Real.exp (-x) * U_maj) ≤ (c.bNum : ℝ) * exp28Scale := by
      calc
        100000 * exp28Scale * (Real.exp (-x) * U_maj)
            = Real.exp (-x) * (100000 * exp28Scale * U_maj) := by ring
        _ ≤ Real.exp (-x) * ((c.bNum : ℝ) * ((exp28Int (c.u : ℤ) : ℤ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hU_le_e28 (Real.exp_pos _).le
        _ = (c.bNum : ℝ) * (Real.exp (-x) * ((exp28Int (c.u : ℤ) : ℤ) : ℝ)) := by ring
        _ ≤ (c.bNum : ℝ) * exp28Scale :=
              mul_le_mul_of_nonneg_left he28_le (Nat.cast_nonneg _)
    have hUmaj_bound : Real.exp (-x) * U_maj ≤ (c.bNum : ℝ) / 100000 := by
      have hpos : 0 < 100000 * exp28Scale := by positivity
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 100000)]
      apply le_of_mul_le_mul_right _ hexp28_pos
      linarith
    have hphi_le : phiLaguerre c_ω x ≤ Real.exp (-x) * U_maj := by
      unfold phiLaguerre
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      simpa only [mul_comm (laguerreP _ x), U_maj] using
        sum_gamma_re_eighth_coeff_le_bidiskMajorant ω hω_diff hω0 hω_lt hM1 hB8
          (fun k => laguerreP k x) (certRealA c)
    exact le_trans hphi_le hUmaj_bound
  · -- Part 2: `∀ y ≥ x, |phiLaguerreDeriv2 c_ω y| ≤ c.m2Num / 1000`.
    intro y hy
    have hokM2_real :
        ((derivBoundScaleSq : ℤ) : ℝ) * ((sumLaguerreIntD2Sq (c.u : ℤ) : ℤ) : ℝ) ≤
          ((c.m2Num : ℝ) * ((laguerreScaleW : ℤ) : ℝ) * ((exp28Int (c.u : ℤ) : ℤ) : ℝ)) ^ 2 := by
      have hcast :
          ((derivBoundScaleSq : ℤ) : ℝ) * ((sumLaguerreIntD2Sq (c.u : ℤ) : ℤ) : ℝ) ≤
            ((c.m2Num : ℝ) * ((laguerreScaleW : ℤ) : ℝ) * ((exp28Int (c.u : ℤ) : ℤ) : ℝ)) *
              ((c.m2Num : ℝ) * ((laguerreScaleW : ℤ) : ℝ) * ((exp28Int (c.u : ℤ) : ℤ) : ℝ)) := by
        exact_mod_cast hokM2
      simpa only [sq] using hcast
    rw [derivBoundScaleSq_eq, sumLaguerreIntD2Sq_eq_real (c.u : ℤ)] at hokM2_real
    simp only [Int.cast_natCast] at hokM2_real
    have hW_pos : 0 < ((laguerreScaleW : ℤ) : ℝ) := laguerreScaleW_pos
    have hD2_e28 :
        (1000 * exp28Scale) ^ 2 * (∑ k ∈ Finset.range 9, laguerreD2 k x ^ 2) ≤
          ((c.m2Num : ℝ) * ((exp28Int (c.u : ℤ) : ℤ) : ℝ)) ^ 2 := by
      apply le_of_mul_le_mul_right _ (sq_pos_of_pos hW_pos)
      calc
        ((1000 * exp28Scale) ^ 2 * ∑ k ∈ Finset.range 9, laguerreD2 k x ^ 2) *
            ((laguerreScaleW : ℤ) : ℝ) ^ 2
            = (1000 * exp28Scale) ^ 2 *
                (((laguerreScaleW : ℤ) : ℝ) ^ 2 * ∑ k ∈ Finset.range 9, laguerreD2 k x ^ 2) := by ring
        _ ≤ ((c.m2Num : ℝ) * ((laguerreScaleW : ℤ) : ℝ) * ((exp28Int (c.u : ℤ) : ℤ) : ℝ)) ^ 2 := hokM2_real
        _ = ((c.m2Num : ℝ) * ((exp28Int (c.u : ℤ) : ℤ) : ℝ)) ^ 2 *
              ((laguerreScaleW : ℤ) : ℝ) ^ 2 := by ring
    have hexp2x : Real.exp (-2 * x) = Real.exp (-x) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hB2_x :
        Real.exp (-2 * x) * (∑ k ∈ Finset.range 9, laguerreD2 k x ^ 2) ≤
          ((c.m2Num : ℝ) / 1000) ^ 2 := by
      have hmul_exp :
          (1000 * exp28Scale) ^ 2 *
              (Real.exp (-2 * x) * ∑ k ∈ Finset.range 9, laguerreD2 k x ^ 2) ≤
            ((c.m2Num : ℝ) * exp28Scale) ^ 2 := by
        have hbase_le :
            (c.m2Num : ℝ) * (Real.exp (-x) * ((exp28Int (c.u : ℤ) : ℤ) : ℝ)) ≤
              (c.m2Num : ℝ) * exp28Scale :=
          mul_le_mul_of_nonneg_left he28_le (Nat.cast_nonneg _)
        have hbase_nn : 0 ≤ (c.m2Num : ℝ) * (Real.exp (-x) * ((exp28Int (c.u : ℤ) : ℤ) : ℝ)) :=
          mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Real.exp_pos _).le (exp28Int_pos c.u).le)
        calc
          (1000 * exp28Scale) ^ 2 *
              (Real.exp (-2 * x) * ∑ k ∈ Finset.range 9, laguerreD2 k x ^ 2)
              = Real.exp (-x) ^ 2 *
                  ((1000 * exp28Scale) ^ 2 * ∑ k ∈ Finset.range 9, laguerreD2 k x ^ 2) := by
                rw [hexp2x]; ring
          _ ≤ Real.exp (-x) ^ 2 * ((c.m2Num : ℝ) * ((exp28Int (c.u : ℤ) : ℤ) : ℝ)) ^ 2 :=
                mul_le_mul_of_nonneg_left hD2_e28 (sq_nonneg _)
          _ = ((c.m2Num : ℝ) * (Real.exp (-x) * ((exp28Int (c.u : ℤ) : ℤ) : ℝ))) ^ 2 := by ring
          _ ≤ ((c.m2Num : ℝ) * exp28Scale) ^ 2 := pow_le_pow_left₀ hbase_nn hbase_le 2
      apply le_of_mul_le_mul_left _ (sq_pos_of_pos (by positivity : 0 < 1000 * exp28Scale))
      calc
        (1000 * exp28Scale) ^ 2 *
            (Real.exp (-2 * x) * ∑ k ∈ Finset.range 9, laguerreD2 k x ^ 2)
            ≤ ((c.m2Num : ℝ) * exp28Scale) ^ 2 := hmul_exp
        _ = (1000 * exp28Scale) ^ 2 * ((c.m2Num : ℝ) / 1000) ^ 2 := by ring
    have hB2_y :
        Real.exp (-2 * y) * (∑ k ∈ Finset.range 9, laguerreD2 k y ^ 2) ≤
          ((c.m2Num : ℝ) / 1000) ^ 2 :=
      le_trans (antitone_B2Sq hy) hB2_x
    have hexp2y : Real.exp (-2 * y) = Real.exp (-y) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hsqrt := Real.sqrt_le_sqrt hB2_y
    rw [hexp2y, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le,
      Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (c.m2Num : ℝ) / 1000)] at hsqrt
    exact le_trans (abs_phiLaguerreDeriv2_le_B2 ω hω_diff hω0 hω_lt y) hsqrt

private lemma checkIntervalStep_sound
    {targetB : ℕ} {c1 c2 : BidiskNodeCert}
    (hc1 : checkBidiskNode c1 = true) (hc2 : checkBidiskNode c2 = true)
    (hu_lt : c1.u < c2.u)
    (hstep : 8 * 160000 * Nat.max c1.bNum c2.bNum + 100 * c1.m2Num * (c2.u - c1.u) * (c2.u - c1.u) <
      8 * 160000 * targetB)
    (ω : ℂ → ℂ) (hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1))
    (hω0 : ω 0 = 0) (hω_lt : ∀ z ∈ Metric.ball 0 1, ‖ω z‖ < 1)
    {x : ℝ} (hx1 : (c1.u : ℝ) / 400 ≤ x) (hx2 : x ≤ (c2.u : ℝ) / 400) :
    phiLaguerre (fun k => (taylorCoeffAtZero 8 (fun z => (ω z) ^ k)).re) x <
      (targetB : ℝ) / 100000 := by
  let c_ω : ℕ → ℝ := fun k => (taylorCoeffAtZero 8 (fun z => (ω z) ^ k)).re
  obtain ⟨hb1, hm1⟩ := checkBidiskNode_sound c1 hc1 ω hω_diff hω0 hω_lt
  obtain ⟨hb2, _⟩ := checkBidiskNode_sound c2 hc2 ω hω_diff hω0 hω_lt
  let a : ℝ := (c1.u : ℝ) / 400
  let b : ℝ := (c2.u : ℝ) / 400
  have hab : a < b := by
    dsimp [a, b]
    have : (c1.u : ℝ) < (c2.u : ℝ) := Nat.cast_lt.mpr hu_lt
    linarith
  have hquad := quad_interp_upper_bound
    (phiLaguerre c_ω) (phiLaguerreDeriv1 c_ω) (phiLaguerreDeriv2 c_ω)
    (hasDerivAt_phiLaguerre c_ω) (hasDerivAt_phiLaguerreDeriv1 c_ω)
    hab hx1 hx2 (by positivity : (0 : ℝ) ≤ (c1.m2Num : ℝ) / 1000)
    (fun y hy => hm1 y hy.1)
  have hmax_le : max (phiLaguerre c_ω a) (phiLaguerre c_ω b) ≤
      ((Nat.max c1.bNum c2.bNum : ℕ) : ℝ) / 100000 := by
    rw [Nat.cast_max]
    refine max_le ?_ ?_
    · exact le_trans hb1 (div_le_div_of_nonneg_right (le_max_left _ _) (by norm_num))
    · exact le_trans hb2 (div_le_div_of_nonneg_right (le_max_right _ _) (by norm_num))
  have hba_eq : b - a = ((c2.u - c1.u : ℕ) : ℝ) / 400 := by
    dsimp [a, b]
    rw [Nat.cast_sub hu_lt.le]
    ring
  have hstep_real :
      8 * 160000 * ((Nat.max c1.bNum c2.bNum : ℕ) : ℝ) +
        100 * (c1.m2Num : ℝ) * ((c2.u - c1.u : ℕ) : ℝ) * ((c2.u - c1.u : ℕ) : ℝ) <
      8 * 160000 * (targetB : ℝ) := by
    exact_mod_cast hstep
  calc
    phiLaguerre c_ω x
        ≤ max (phiLaguerre c_ω a) (phiLaguerre c_ω b) + (((c1.m2Num : ℝ) / 1000) / 8) * (b - a) ^ 2 := hquad
    _ ≤ ((Nat.max c1.bNum c2.bNum : ℕ) : ℝ) / 100000 +
          (((c1.m2Num : ℝ) / 1000) / 8) * (((c2.u - c1.u : ℕ) : ℝ) / 400) ^ 2 := by
          rw [hba_eq]
          exact add_le_add hmax_le le_rfl
    _ < (targetB : ℝ) / 100000 := by linarith

/-- **Soundness of `checkIntervalChain`**: For any certificate chain `certs` of length `≥ 2` whose
nodes pass `checkBidiskNode` and whose summary list passes `checkIntervalChain targetB`,
`phiLaguerre c_ω x < targetB / 100000` across the entire interval `[uStart / 400, uEnd / 400]`. -/
theorem checkIntervalChain_sound
    {targetB uStart uEnd : ℕ} :
    ∀ (certs : List BidiskNodeCert),
      2 ≤ certs.length →
      (∀ c ∈ certs, checkBidiskNode c = true) →
      checkIntervalChain targetB (certs.map BidiskNodeCert.summary) = true →
      certs.head?.map BidiskNodeCert.u = some uStart →
      certs.getLast?.map BidiskNodeCert.u = some uEnd →
      ∀ (ω : ℂ → ℂ), DifferentiableOn ℂ ω (Metric.ball 0 1) →
        ω 0 = 0 → (∀ z ∈ Metric.ball 0 1, ‖ω z‖ < 1) →
        ∀ x : ℝ, (uStart : ℝ) / 400 ≤ x → x ≤ (uEnd : ℝ) / 400 →
          phiLaguerre (fun k => (taylorCoeffAtZero 8 (fun z => (ω z) ^ k)).re) x <
            (targetB : ℝ) / 100000
  | [], hlen, _, _, _, _ => by simp at hlen
  | [_], hlen, _, _, _, _ => by simp at hlen
  | [c1, c2], _, hvalid, hchain, hhead, hlast => by
      intro ω hω_diff hω0 hω_lt x hx1 hx2
      simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hhead
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.map_some,
        Option.some.injEq] at hlast
      subst hhead; subst hlast
      simp only [List.map_cons, List.map_nil, BidiskNodeCert.summary, checkIntervalChain,
        Bool.and_eq_true, decide_eq_true_eq] at hchain
      exact checkIntervalStep_sound
        (hvalid c1 List.mem_cons_self)
        (hvalid c2 (List.mem_cons_of_mem _ List.mem_cons_self))
        hchain.1.1 hchain.1.2 ω hω_diff hω0 hω_lt hx1 hx2
  | c1 :: c2 :: c3 :: rest, _, hvalid, hchain, hhead, hlast => by
      intro ω hω_diff hω0 hω_lt x hx1 hx2
      simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hhead
      subst hhead
      have hlast_tail : ((c2 :: c3 :: rest).getLast?.map BidiskNodeCert.u) = some uEnd := by
        simpa only [List.getLast?_cons_cons] using hlast
      have hchain_unfold :
          (c1.u < c2.u ∧
            8 * 160000 * Nat.max c1.bNum c2.bNum +
                100 * c1.m2Num * (c2.u - c1.u) * (c2.u - c1.u) <
              8 * 160000 * targetB) ∧
          checkIntervalChain targetB ((c2 :: c3 :: rest).map BidiskNodeCert.summary) = true := by
        simpa only [List.map_cons, BidiskNodeCert.summary, checkIntervalChain,
          Bool.and_eq_true, decide_eq_true_eq] using hchain
      by_cases hx_mid : x ≤ (c2.u : ℝ) / 400
      · exact checkIntervalStep_sound
          (hvalid c1 List.mem_cons_self)
          (hvalid c2 (List.mem_cons_of_mem _ List.mem_cons_self))
          hchain_unfold.1.1 hchain_unfold.1.2 ω hω_diff hω0 hω_lt hx1 hx_mid
      · push Not at hx_mid
        exact checkIntervalChain_sound (c2 :: c3 :: rest) (by simp)
          (fun c hc => hvalid c (List.mem_cons_of_mem _ hc))
          hchain_unfold.2 rfl hlast_tail ω hω_diff hω0 hω_lt x hx_mid.le hx2

/-- **Soundness of `tailB0At2820_valid`**: For every holomorphic `ω : 𝔻 → 𝔻` (`ω 0 = 0`) and every
`x ≥ 2820 / 400 = 141 / 20`, `phiLaguerre c_ω x < 147 / 200`. -/
theorem tailB0At2820_sound
    (ω : ℂ → ℂ) (hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1))
    (hω0 : ω 0 = 0) (hω_lt : ∀ z ∈ Metric.ball 0 1, ‖ω z‖ < 1)
    {x : ℝ} (hx : (2820 : ℝ) / 400 ≤ x) :
    phiLaguerre (fun k => (taylorCoeffAtZero 8 (fun z => (ω z) ^ k)).re) x < (147 : ℝ) / 200 := by
  have htv :
      (10000 : ℤ) * derivBoundScaleSq * sumLaguerreIntPSq 2820 <
        (73500 * laguerreScaleW * exp28Int 2820) *
          (73500 * laguerreScaleW * exp28Int 2820) := by
    have hv := tailB0At2820_valid
    unfold checkTailB0At2820 at hv
    simpa only [decide_eq_true_eq] using hv
  have htv_real :
      (100000 * 100000 : ℝ) * exp28Scale ^ 2 * ((sumLaguerreIntPSq 2820 : ℤ) : ℝ) <
        ((73500 : ℝ) * ((laguerreScaleW : ℤ) : ℝ) * ((exp28Int 2820 : ℤ) : ℝ)) ^ 2 := by
    have hcast :
        (10000 : ℝ) * ((derivBoundScaleSq : ℤ) : ℝ) * ((sumLaguerreIntPSq 2820 : ℤ) : ℝ) <
          ((73500 : ℝ) * ((laguerreScaleW : ℤ) : ℝ) * ((exp28Int 2820 : ℤ) : ℝ)) *
            ((73500 : ℝ) * ((laguerreScaleW : ℤ) : ℝ) * ((exp28Int 2820 : ℤ) : ℝ)) := by
      exact_mod_cast htv
    rw [derivBoundScaleSq_eq] at hcast
    linarith
  rw [sumLaguerreIntPSq_eq_real 2820] at htv_real
  let x0 : ℝ := (2820 : ℝ) / 400
  have hP_e28 :
      (100000 * exp28Scale) ^ 2 * (∑ k ∈ Finset.range 9, laguerreP k x0 ^ 2) <
        ((73500 : ℝ) * ((exp28Int (2820 : ℕ) : ℤ) : ℝ)) ^ 2 := by
    apply lt_of_mul_lt_mul_right _ (sq_pos_of_pos laguerreScaleW_pos).le
    calc
      ((100000 * exp28Scale) ^ 2 * ∑ k ∈ Finset.range 9, laguerreP k x0 ^ 2) *
          ((laguerreScaleW : ℤ) : ℝ) ^ 2
          = (100000 * 100000 : ℝ) * exp28Scale ^ 2 *
              (((laguerreScaleW : ℤ) : ℝ) ^ 2 * ∑ k ∈ Finset.range 9, laguerreP k ((2820 : ℝ) / 400) ^ 2) := by
            dsimp [x0]; ring
      _ < ((73500 : ℝ) * ((laguerreScaleW : ℤ) : ℝ) * ((exp28Int 2820 : ℤ) : ℝ)) ^ 2 := by
            simpa using htv_real
      _ = ((73500 : ℝ) * ((exp28Int (2820 : ℕ) : ℤ) : ℝ)) ^ 2 *
            ((laguerreScaleW : ℤ) : ℝ) ^ 2 := by
            push_cast; ring
  have he28_le : Real.exp (-x0) * ((exp28Int (2820 : ℕ) : ℤ) : ℝ) ≤ exp28Scale :=
    exp_neg_mul_exp28Int_le 2820
  have hexp2x0 : Real.exp (-2 * x0) = Real.exp (-x0) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hB0_x0 :
      Real.exp (-2 * x0) * (∑ k ∈ Finset.range 9, laguerreP k x0 ^ 2) <
        ((147 : ℝ) / 200) ^ 2 := by
    have hmul_exp :
        (100000 * exp28Scale) ^ 2 *
            (Real.exp (-2 * x0) * ∑ k ∈ Finset.range 9, laguerreP k x0 ^ 2) <
          ((73500 : ℝ) * exp28Scale) ^ 2 := by
      have hbase_le :
          (73500 : ℝ) * (Real.exp (-x0) * ((exp28Int (2820 : ℕ) : ℤ) : ℝ)) ≤
            (73500 : ℝ) * exp28Scale :=
        mul_le_mul_of_nonneg_left he28_le (by norm_num)
      have hbase_nn : 0 ≤ (73500 : ℝ) * (Real.exp (-x0) * ((exp28Int (2820 : ℕ) : ℤ) : ℝ)) :=
        mul_nonneg (by norm_num) (mul_nonneg (Real.exp_pos _).le (exp28Int_pos 2820).le)
      calc
        (100000 * exp28Scale) ^ 2 *
            (Real.exp (-2 * x0) * ∑ k ∈ Finset.range 9, laguerreP k x0 ^ 2)
            = Real.exp (-x0) ^ 2 *
                ((100000 * exp28Scale) ^ 2 * ∑ k ∈ Finset.range 9, laguerreP k x0 ^ 2) := by
              rw [hexp2x0]; ring
        _ < Real.exp (-x0) ^ 2 * ((73500 : ℝ) * ((exp28Int (2820 : ℕ) : ℤ) : ℝ)) ^ 2 :=
              mul_lt_mul_of_pos_left hP_e28 (sq_pos_of_pos (Real.exp_pos _))
        _ = ((73500 : ℝ) * (Real.exp (-x0) * ((exp28Int (2820 : ℕ) : ℤ) : ℝ))) ^ 2 := by ring
        _ ≤ ((73500 : ℝ) * exp28Scale) ^ 2 := pow_le_pow_left₀ hbase_nn hbase_le 2
    have h100k_pos : 0 < 100000 * exp28Scale := mul_pos (by norm_num) exp28Scale_pos
    apply lt_of_mul_lt_mul_left _ (sq_pos_of_pos h100k_pos).le
    calc
      (100000 * exp28Scale) ^ 2 *
          (Real.exp (-2 * x0) * ∑ k ∈ Finset.range 9, laguerreP k x0 ^ 2)
          < ((73500 : ℝ) * exp28Scale) ^ 2 := hmul_exp
      _ = (100000 * exp28Scale) ^ 2 * ((147 : ℝ) / 200) ^ 2 := by ring
  have hB0_x :
      Real.exp (-2 * x) * (∑ k ∈ Finset.range 9, laguerreP k x ^ 2) <
        ((147 : ℝ) / 200) ^ 2 :=
    lt_of_le_of_lt (antitone_B0Sq hx) hB0_x0
  have hexp2x : Real.exp (-2 * x) = Real.exp (-x) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hnn : 0 ≤ Real.exp (-2 * x) * (∑ k ∈ Finset.range 9, laguerreP k x ^ 2) :=
    mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun k _ => sq_nonneg _)
  have hsqrt :
      Real.sqrt (Real.exp (-2 * x) * ∑ k ∈ Finset.range 9, laguerreP k x ^ 2) <
        Real.sqrt (((147 : ℝ) / 200) ^ 2) :=
    Real.sqrt_lt_sqrt hnn hB0_x
  rw [hexp2x, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ (147 : ℝ) / 200)] at hsqrt
  exact lt_of_le_of_lt (phiLaguerre_le_B0 ω hω_diff hω0 hω_lt x) hsqrt


/-! ## 4. Phase-Rotation Alignment and Eighth-Coefficient Main Theorems -/

private lemma eighth_coeff_eq_of_eqOn_ball {g₁ g₂ : ℂ → ℂ}
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, g₁ z = g₂ z) :
    taylorCoeffAtZero 8 g₁ = taylorCoeffAtZero 8 g₂ := by
  have hev : g₁ =ᶠ[nhds (0 : ℂ)] g₂ :=
    Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one) h
  unfold taylorCoeffAtZero
  rw [hev.iteratedDeriv_eq 8]

private lemma eighth_coeff_const_mul (ζ : ℂ) (g : ℂ → ℂ)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) :
    taylorCoeffAtZero 8 (fun z => ζ * g z) = ζ * taylorCoeffAtZero 8 g := by
  have hfun : (fun z => ζ * g z) =
      (fun z => (0 : ℂ) + ∑ _i ∈ ({0} : Finset ℕ), ζ * g z) := by
    ext z; simp
  rw [hfun, eighth_coeff_const_add_sum ({0} : Finset ℕ) 0 (fun _ => ζ) (fun _ => g)
    (fun _ _ => hg)]
  simp

private lemma eighth_coeff_phase_rotate (g : ℂ → ℂ)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (φ : ℝ) :
    taylorCoeffAtZero 8 (fun z => g (Complex.exp ((φ : ℂ) * Complex.I) * z)) =
      (Complex.exp ((φ : ℂ) * Complex.I)) ^ 8 * taylorCoeffAtZero 8 g := by
  let ξ : ℂ := Complex.exp ((φ : ℂ) * Complex.I)
  have hξ_norm : ‖ξ‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
  have hξ_mem : ∀ {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 → ξ * z ∈ Metric.ball (0 : ℂ) 1 := by
    intro z hz
    simpa [Metric.mem_ball, dist_zero_right, norm_mul, hξ_norm] using hz
  let g_rot : ℂ → ℂ := fun z => g (ξ * z)
  have hg_rot : DifferentiableOn ℂ g_rot (Metric.ball 0 1) :=
    hg.comp ((differentiableOn_const ξ).mul differentiableOn_id) fun _ hz => hξ_mem hz
  let r : ℝ := 1 / 2
  have hr0 : 0 < r := by norm_num
  have hr1 : r < 1 := by norm_num
  have hci_rot := cauchy_circle_eighth_coeff_integral g_rot hg_rot hr0 hr1
  have hci_g := cauchy_circle_eighth_coeff_integral g hg hr0 hr1
  let F_g : ℝ → ℂ := fun θ =>
    g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
      Complex.exp (-(8 : ℂ) * (θ : ℂ) * Complex.I)
  have hper : Function.Periodic F_g (2 * Real.pi) := by
    intro θ
    dsimp [F_g]
    have he1 :
        Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((θ : ℂ) * Complex.I) := by
      have : ((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
          (θ : ℂ) * Complex.I + 2 * (Real.pi : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have he8 :
        Complex.exp (-(8 : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
          Complex.exp (-(8 : ℂ) * (θ : ℂ) * Complex.I) := by
      have : -(8 : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
          -(8 : ℂ) * (θ : ℂ) * Complex.I + ((-8 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [he1, he8]
  have hmatch :
      ∀ θ : ℝ,
        g_rot ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            Complex.exp (-(8 : ℂ) * (θ : ℂ) * Complex.I) =
          ξ ^ 8 * F_g (θ + φ) := by
    intro θ
    dsimp [g_rot, F_g, ξ]
    have hexp1 :
        Complex.exp ((φ : ℂ) * Complex.I) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
          (r : ℂ) * Complex.exp (((θ + φ : ℝ) : ℂ) * Complex.I) := by
      calc
        Complex.exp ((φ : ℂ) * Complex.I) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
            = (r : ℂ) * (Complex.exp ((φ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I)) := by ring
        _ = (r : ℂ) * Complex.exp (((θ + φ : ℝ) : ℂ) * Complex.I) := by
              rw [← Complex.exp_add]
              congr 2; push_cast; ring
    have hexp8 :
        Complex.exp ((φ : ℂ) * Complex.I) ^ 8 *
            Complex.exp (-(8 : ℂ) * ((θ + φ : ℝ) : ℂ) * Complex.I) =
          Complex.exp (-(8 : ℂ) * (θ : ℂ) * Complex.I) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hexp1]
    calc
      g ((r : ℂ) * Complex.exp (((θ + φ : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (-(8 : ℂ) * (θ : ℂ) * Complex.I)
          = g ((r : ℂ) * Complex.exp (((θ + φ : ℝ) : ℂ) * Complex.I)) *
              (Complex.exp ((φ : ℂ) * Complex.I) ^ 8 *
                Complex.exp (-(8 : ℂ) * ((θ + φ : ℝ) : ℂ) * Complex.I)) := by rw [hexp8]
      _ = Complex.exp ((φ : ℂ) * Complex.I) ^ 8 *
            (g ((r : ℂ) * Complex.exp (((θ + φ : ℝ) : ℂ) * Complex.I)) *
              Complex.exp (-(8 : ℂ) * ((θ + φ : ℝ) : ℂ) * Complex.I)) := by ring
  have hint_eq :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        g_rot ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          Complex.exp (-(8 : ℂ) * (θ : ℂ) * Complex.I)) =
      ξ ^ 8 * ∫ θ in (0 : ℝ)..(2 * Real.pi), F_g θ := by
    calc
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
          g_rot ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            Complex.exp (-(8 : ℂ) * (θ : ℂ) * Complex.I))
          = ∫ θ in (0 : ℝ)..(2 * Real.pi), ξ ^ 8 * F_g (θ + φ) :=
              intervalIntegral.integral_congr fun θ _ => hmatch θ
      _ = ξ ^ 8 * ∫ θ in (0 : ℝ)..(2 * Real.pi), F_g (θ + φ) :=
            intervalIntegral.integral_const_mul _ _
      _ = ξ ^ 8 * ∫ θ in φ..(φ + 2 * Real.pi), F_g θ := by
            rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm]
      _ = ξ ^ 8 * ∫ θ in (0 : ℝ)..(0 + 2 * Real.pi), F_g θ := by
            rw [hper.intervalIntegral_add_eq φ 0]
      _ = ξ ^ 8 * ∫ θ in (0 : ℝ)..(2 * Real.pi), F_g θ := by rw [zero_add]
  dsimp [F_g] at hint_eq
  rw [← hci_rot, ← hci_g] at hint_eq
  have hpi_ne : (2 * Real.pi : ℂ) ≠ 0 := by
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hr_ne : (r : ℂ) ^ 8 ≠ 0 := pow_ne_zero 8 (Complex.ofReal_ne_zero.mpr hr0.ne')
  apply mul_left_cancel₀ hr_ne
  apply mul_left_cancel₀ hpi_ne
  calc
    (2 * Real.pi : ℂ) * ((r : ℂ) ^ 8 * taylorCoeffAtZero 8 g_rot)
        = ξ ^ 8 * ((2 * Real.pi : ℂ) * ((r : ℂ) ^ 8 * taylorCoeffAtZero 8 g)) := hint_eq
    _ = (2 * Real.pi : ℂ) * ((r : ℂ) ^ 8 * (ξ ^ 8 * taylorCoeffAtZero 8 g)) := by ring

private lemma exists_cayley_schwarz_phiLaguerre_eq_norm
    (p : ℂ → ℂ) (hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1))
    (hp0_im : (p 0).im = 0) (hp_re : ∀ z ∈ Metric.ball 0 1, 0 < (p z).re) :
    ∃ ω : ℂ → ℂ,
      DifferentiableOn ℂ ω (Metric.ball 0 1) ∧
      ω 0 = 0 ∧
      (∀ z ∈ Metric.ball 0 1, ‖ω z‖ < 1) ∧
      ‖taylorCoeffAtZero 8 (fun z => Complex.exp (-p z))‖ =
        phiLaguerre (fun k => (taylorCoeffAtZero 8 (fun z => (ω z) ^ k)).re) (p 0).re := by
  let g : ℂ → ℂ := fun z => Complex.exp (-p z)
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := hp_diff.neg.cexp
  let v : ℂ := taylorCoeffAtZero 8 g
  let φ : ℝ := -v.arg / 8
  let ξ : ℂ := Complex.exp ((φ : ℂ) * Complex.I)
  have hξ_norm : ‖ξ‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
  have hξ_mem : ∀ {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 → ξ * z ∈ Metric.ball (0 : ℂ) 1 := by
    intro z hz
    simpa [Metric.mem_ball, dist_zero_right, norm_mul, hξ_norm] using hz
  let p_rot : ℂ → ℂ := fun z => p (ξ * z)
  have hp_rot_diff : DifferentiableOn ℂ p_rot (Metric.ball 0 1) :=
    hp_diff.comp ((differentiableOn_const ξ).mul differentiableOn_id) fun _ hz => hξ_mem hz
  have hp_rot0 : p_rot 0 = p 0 := by simp [p_rot]
  have hp_rot_im : (p_rot 0).im = 0 := by rw [hp_rot0]; exact hp0_im
  have hp_rot_re : ∀ z ∈ Metric.ball 0 1, 0 < (p_rot z).re :=
    fun z hz => hp_re (ξ * z) (hξ_mem hz)
  have hcs := cayley_schwarz_reduction p_rot hp_rot_diff hp_rot_im hp_rot_re
  let t : ℝ := (p_rot 0).re
  let ω : ℂ → ℂ := fun z => (p_rot z - (t : ℂ)) / (p_rot z + (t : ℂ))
  rcases hcs with ⟨_, hω_diff, hω0, hω_lt, hneg_p⟩
  refine ⟨ω, hω_diff, hω0, hω_lt, ?_⟩
  have hrot_coeff :
      taylorCoeffAtZero 8 (fun z => Complex.exp (-p_rot z)) = (‖v‖ : ℂ) := by
    have h1 := eighth_coeff_phase_rotate g hg_diff φ
    dsimp [g, p_rot, v, ξ] at h1 ⊢
    rw [h1]
    have harg_id : (‖v‖ : ℂ) * Complex.exp ((v.arg : ℂ) * Complex.I) = v :=
      Complex.norm_mul_exp_arg_mul_I v
    calc
      Complex.exp ((φ : ℂ) * Complex.I) ^ 8 * v
          = Complex.exp ((φ : ℂ) * Complex.I) ^ 8 *
              ((‖v‖ : ℂ) * Complex.exp ((v.arg : ℂ) * Complex.I)) := by rw [harg_id]
      _ = (‖v‖ : ℂ) *
            (Complex.exp ((8 : ℕ) * ((φ : ℂ) * Complex.I)) *
              Complex.exp ((v.arg : ℂ) * Complex.I)) := by
            rw [← Complex.exp_nat_mul]; ring
      _ = (‖v‖ : ℂ) * Complex.exp 0 := by
            rw [← Complex.exp_add]
            congr 2; dsimp [φ]; push_cast; ring
      _ = (‖v‖ : ℂ) := by rw [Complex.exp_zero, mul_one]
  have hcayley_eq :
      taylorCoeffAtZero 8 (fun z => Complex.exp (-p_rot z)) =
        taylorCoeffAtZero 8 (fun z => Complex.exp (-(t : ℂ) * ((1 + ω z) / (1 - ω z)))) :=
    eighth_coeff_eq_of_eqOn_ball fun z hz => by rw [hneg_p z hz]
  rw [hcayley_eq, cayley_laguerre_eighth_coeff ω hω_diff hω0 hω_lt t] at hrot_coeff
  have hre := congrArg Complex.re hrot_coeff
  simp only [Complex.ofReal_re] at hre
  rw [← hre]
  have ht_eq : t = (p 0).re := by dsimp [t]; rw [hp_rot0]
  rw [ht_eq]
  unfold phiLaguerre
  rw [Complex.re_ofReal_mul, Complex.re_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ => Complex.re_ofReal_mul _ _

/-- **Eighth-Coefficient Upper Bound for Krzyż's Conjecture (`n = 8`, `< 19 / 25 = 0.76`)**:
For every holomorphic function `f : 𝔻 → ℂ` satisfying `f z ≠ 0` and `‖f z‖ ≤ 1` on `Metric.ball 0 1`,
the eighth Taylor coefficient `a_8(f) = iteratedDeriv 8 f 0 / 8!` satisfies
`‖iteratedDeriv 8 f 0 / 8!‖ < 19 / 25`. -/
theorem krzyz_eighth_coefficient_lt_nineteen_twentyfifths
    (f : ℂ → ℂ)
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf_nz : ∀ z ∈ Metric.ball 0 1, f z ≠ 0)
    (hf_le : ∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ 1) :
    ‖iteratedDeriv 8 f 0 / (Nat.factorial 8 : ℂ)‖ < (19 : ℝ) / 25 := by
  rcases exists_holomorphic_neg_log f hf_diff hf_nz hf_le with hconst | ⟨ζ, p, hζ_norm, hp_diff, hp0_im, hp_re, hrep⟩
  · rw [hconst 8 (by decide), zero_div, norm_zero]
    norm_num
  · let t : ℝ := (p 0).re
    have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
    have hf0_norm : ‖f 0‖ = Real.exp (-t) := by
      rw [hrep 0 h0_mem, norm_mul, hζ_norm, one_mul, Complex.norm_exp, Complex.neg_re]
    by_cases ht_low : t ≤ 33 / 50
    · have hf0_ge : Real.exp (-(33 / 50 : ℝ)) ≤ ‖f 0‖ := by
        rw [hf0_norm]
        exact Real.exp_le_exp.mpr (by linarith)
      exact lt_trans (wiener_eighth_lt_147_div_200 f hf_diff hf_le hf0_ge) (by norm_num)
    · push Not at ht_low
      have hg_diff : DifferentiableOn ℂ (fun z => Complex.exp (-p z)) (Metric.ball 0 1) :=
        hp_diff.neg.cexp
      have hf_coeff :
          taylorCoeffAtZero 8 f = ζ * taylorCoeffAtZero 8 (fun z => Complex.exp (-p z)) := by
        rw [eighth_coeff_eq_of_eqOn_ball hrep, eighth_coeff_const_mul ζ _ hg_diff]
      have hnorm_eq :
          ‖iteratedDeriv 8 f 0 / (Nat.factorial 8 : ℂ)‖ =
            ‖taylorCoeffAtZero 8 (fun z => Complex.exp (-p z))‖ := by
        change ‖taylorCoeffAtZero 8 f‖ = _
        rw [hf_coeff, norm_mul, hζ_norm, one_mul]
      obtain ⟨ω, hω_diff, hω0, hω_lt, hphi_eq⟩ :=
        exists_cayley_schwarz_phiLaguerre_eq_norm p hp_diff hp0_im hp_re
      rw [hnorm_eq, hphi_eq]
      change phiLaguerre (fun k => (taylorCoeffAtZero 8 (fun z => (ω z) ^ k)).re) t < (19 : ℝ) / 25
      by_cases ht_mid : t ≤ (2820 : ℝ) / 400
      · have h264 : ((264 : ℕ) : ℝ) / 400 ≤ t := by norm_num at ht_low ⊢; linarith
        have hchain := checkIntervalChain_sound allEighthCerts (by decide)
          allEighthCerts_valid allEighthChain_lt_76000 allEighthCerts_head_u allEighthCerts_last_u
          ω hω_diff hω0 hω_lt t h264 (by simpa using ht_mid)
        exact lt_of_lt_of_eq hchain (by norm_num)
      · push Not at ht_mid
        exact lt_trans (tailB0At2820_sound ω hω_diff hω0 hω_lt ht_mid.le) (by norm_num)

/-- Non-strict corollary `‖iteratedDeriv 8 f 0 / 8!‖ ≤ 19 / 25`. -/
theorem krzyz_eighth_coefficient_le_nineteen_twentyfifths
    (f : ℂ → ℂ)
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf_nz : ∀ z ∈ Metric.ball 0 1, f z ≠ 0)
    (hf_le : ∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ 1) :
    ‖iteratedDeriv 8 f 0 / (Nat.factorial 8 : ℂ)‖ ≤ (19 : ℝ) / 25 :=
  le_of_lt (krzyz_eighth_coefficient_lt_nineteen_twentyfifths f hf_diff hf_nz hf_le)

/-- **Rational Sub-`2 / e` Eighth-Coefficient Bound (`< 147 / 200 = 0.735`) Outside the Narrow
Origin-Modulus Window**: Whenever `‖f 0‖ ≤ exp(-27 / 8)` or `exp(-181 / 200) ≤ ‖f 0‖`,
`‖iteratedDeriv 8 f 0 / 8!‖ < 147 / 200`. -/
theorem krzyz_eighth_coefficient_lt_147_div_200_outside_window
    (f : ℂ → ℂ)
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf_nz : ∀ z ∈ Metric.ball 0 1, f z ≠ 0)
    (hf_le : ∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ 1)
    (hwin : ‖f 0‖ ≤ Real.exp (-(27 / 8 : ℝ)) ∨ Real.exp (-(181 / 200 : ℝ)) ≤ ‖f 0‖) :
    ‖iteratedDeriv 8 f 0 / (Nat.factorial 8 : ℂ)‖ < (147 : ℝ) / 200 := by
  rcases exists_holomorphic_neg_log f hf_diff hf_nz hf_le with hconst | ⟨ζ, p, hζ_norm, hp_diff, hp0_im, hp_re, hrep⟩
  · rw [hconst 8 (by decide), zero_div, norm_zero]
    norm_num
  · let t : ℝ := (p 0).re
    have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
    have hf0_norm : ‖f 0‖ = Real.exp (-t) := by
      rw [hrep 0 h0_mem, norm_mul, hζ_norm, one_mul, Complex.norm_exp, Complex.neg_re]
    have hg_diff : DifferentiableOn ℂ (fun z => Complex.exp (-p z)) (Metric.ball 0 1) :=
      hp_diff.neg.cexp
    have hf_coeff :
        taylorCoeffAtZero 8 f = ζ * taylorCoeffAtZero 8 (fun z => Complex.exp (-p z)) := by
      rw [eighth_coeff_eq_of_eqOn_ball hrep, eighth_coeff_const_mul ζ _ hg_diff]
    have hnorm_eq :
        ‖iteratedDeriv 8 f 0 / (Nat.factorial 8 : ℂ)‖ =
          ‖taylorCoeffAtZero 8 (fun z => Complex.exp (-p z))‖ := by
      change ‖taylorCoeffAtZero 8 f‖ = _
      rw [hf_coeff, norm_mul, hζ_norm, one_mul]
    obtain ⟨ω, hω_diff, hω0, hω_lt, hphi_eq⟩ :=
      exists_cayley_schwarz_phiLaguerre_eq_norm p hp_diff hp0_im hp_re
    rcases hwin with hsmall_f0 | hlarge_f0
    · -- `‖f 0‖ ≤ exp(-27 / 8)` means `t ≥ 27 / 8 = 1350 / 400`.
      have ht_ge : (1350 : ℝ) / 400 ≤ t := by
        rw [hf0_norm] at hsmall_f0
        have := Real.exp_le_exp.mp hsmall_f0
        linarith
      rw [hnorm_eq, hphi_eq]
      change phiLaguerre (fun k => (taylorCoeffAtZero 8 (fun z => (ω z) ^ k)).re) t < (147 : ℝ) / 200
      by_cases ht_le : t ≤ (2820 : ℝ) / 400
      · have hchain := checkIntervalChain_sound upperWindowCerts (by decide)
          upperWindowCerts_valid upperWindowChain_lt_73500
          upperWindowCerts_endpoints.1 upperWindowCerts_endpoints.2
          ω hω_diff hω0 hω_lt t (by simpa using ht_ge) (by simpa using ht_le)
        exact lt_of_lt_of_eq hchain (by norm_num)
      · push Not at ht_le
        exact tailB0At2820_sound ω hω_diff hω0 hω_lt ht_le.le
    · -- `exp(-181 / 200) ≤ ‖f 0‖` means `t ≤ 181 / 200 = 362 / 400`.
      have ht_le : t ≤ (362 : ℝ) / 400 := by
        rw [hf0_norm] at hlarge_f0
        have := Real.exp_le_exp.mp hlarge_f0
        linarith
      by_cases ht_low : t ≤ 33 / 50
      · have hf0_ge : Real.exp (-(33 / 50 : ℝ)) ≤ ‖f 0‖ := by
          rw [hf0_norm]
          exact Real.exp_le_exp.mpr (by linarith)
        exact wiener_eighth_lt_147_div_200 f hf_diff hf_le hf0_ge
      · push Not at ht_low
        rw [hnorm_eq, hphi_eq]
        change phiLaguerre (fun k => (taylorCoeffAtZero 8 (fun z => (ω z) ^ k)).re) t < (147 : ℝ) / 200
        have h264 : ((264 : ℕ) : ℝ) / 400 ≤ t := by norm_num at ht_low ⊢; linarith
        have hchain := checkIntervalChain_sound lowerWindowCerts (by decide)
          lowerWindowCerts_valid lowerWindowChain_lt_73500
          lowerWindowCerts_endpoints.1 lowerWindowCerts_endpoints.2
          ω hω_diff hω0 hω_lt t h264 (by simpa using ht_le)
        exact lt_of_lt_of_eq hchain (by norm_num)

/-- **Strict `< 2 / e` Resolution of Krzyż's Eighth-Coefficient Conjecture Outside the Narrow
Origin-Modulus Window `(exp(-27 / 8), exp(-181 / 200))`**:
For every holomorphic `f : 𝔻 → ℂ` satisfying `f z ≠ 0` and `‖f z‖ ≤ 1` on `Metric.ball 0 1`,
whenever `‖f 0‖ ≤ exp(-27 / 8)` or `exp(-181 / 200) ≤ ‖f 0‖`,
`‖iteratedDeriv 8 f 0 / 8!‖ < 2 / Real.exp 1`. -/
theorem krzyz_eighth_coefficient_lt_two_div_exp_one_outside_window
    (f : ℂ → ℂ)
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf_nz : ∀ z ∈ Metric.ball 0 1, f z ≠ 0)
    (hf_le : ∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ 1)
    (hwin : ‖f 0‖ ≤ Real.exp (-(27 / 8 : ℝ)) ∨ Real.exp (-(181 / 200 : ℝ)) ≤ ‖f 0‖) :
    ‖iteratedDeriv 8 f 0 / (Nat.factorial 8 : ℂ)‖ < 2 / Real.exp 1 :=
  lt_trans
    (krzyz_eighth_coefficient_lt_147_div_200_outside_window f hf_diff hf_nz hf_le hwin)
    rat_147_div_200_lt_two_div_exp_one

end TruthMines.KrzyzUniformBound
