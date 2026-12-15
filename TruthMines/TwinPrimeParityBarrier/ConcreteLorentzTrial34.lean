module

public import Mathlib.Tactic.NormNum.Prime
public import TruthMines.TwinPrimeParityBarrier.DivisorAlgebraCRT

/-!
# Concrete Fixed-Wheel `k = 34` (`H₁ ≤ 156`) Divisor Trial Weights and Unconditional Depth-2 Separation

To test `PrimeBlindDivisorSieve` and `LorentzProbedOneHitSieve` on a concrete, prime-blind,
fixed-wheel configuration at the first open prime-gap tuple threshold `k = 34` (`narrowTuple34Vec`,
diameter `g = 156`), this module fixes:

- Small admissible wheel `W = 210 = 2 · 3 · 5 · 7` (`φ(210) = 48`) and unique mod-`210` admissible
  residue `b₀ = 167` (`∀ i : Fin 34, Coprime 210 (167 + narrowTuple34Vec i)`);
- Outer piecewise-linear divisor weight `F(n) = 1 - (1 / 2) S_{163}(n)` (`35` tuples, cap `163`);
- Inner truncated-Möbius divisor weight `U(n) = 1 - S_{157}(n)` (`35` tuples, cap `157`);
- Short ordinary divisor probe `V(n) = (1 / 2) S_{157}(n)` (`34` tuples, cap `157`),

where `S_p(n) = ∑_{i : Fin 34} 1_{p ∣ (n + h_i)}` for primes `p ∈ {157, 163}` strictly exceeding the
tuple diameter `156`.

On `wheelWindow 210 167 N = [N, 2N) ∩ (167 mod 210)`, we evaluate **all** quantities unconditionally
on the same canonical scale:
1. **Window size**: `|(wheelWindow 210 167 N).card - N / 210| ≤ 1`;
2. **Exact unit-CRT prime-erased return**: every erased pair satisfies `unitCrtResidues = crtResidues`,
   and for every shift `i₀ : Fin 34`,
   `2 * primeErasedBilinearForm(F, U) - primeErasedBilinearForm(U, U) = 1763 / 2808`
   (summing across all `34` shifts to `29971 / 1404 > 21.34`);
3. **Exact ordinary CRT forms & explicit finite CRT error bounds**:
   - Depth-0 (Maynard–Tao `F^2`): `210 * Q₀ = 275 / 326` (`≈ 0.84356`), error `≤ 53 / 2`;
   - Depth-1 (concrete `V = (1/2) S_{157}`): `210 * Q₁ = 19250 / 25591` (`≈ 0.75222`), error `≤ 477`;
   - **Universal Depth-1 Oracle Floor** (over *every* function `V_any : ℕ → ℝ`, even prime-peeking):
     `≥ (N / 210) * (74909 / 102364) - 2503 / 4` (`74909 / 102364 ≈ 0.73179`);
   - **Depth-2 (`singleProbeTree 2 V`, degree-6 coordinate cap `163 * 157^2 = 4017787`)**:
     `210 * depthTwoOrdinaryLorentzForm = 72325 / 102364` (`≈ 0.70655`), tight error `≤ 2809 / 4`;
4. **Unconditional Finite-`N` Strict Variational Separation (`concreteTrial34_depthTwo_lt_any_depthOne`)**:
   With **zero** assumptions on prime distribution or `P_ret`, for every `N ≥ 11048016` and **every**
   arbitrary level-1 probe function `V_any : ℕ → ℝ`, the finite Depth-2 Lorentz divisor sum over
   `wheelWindow 210 167 N` is strictly smaller than the finite Depth-1 Lorentz cost of `V_any`.
-/

@[expose] public section

namespace TruthMines.TwinPrimeParityBarrier

open scoped BigOperators

/-! ### Part 1: Fixed Small Admissible Wheel `(W, b₀) = (210, 167)` for `narrowTuple34Vec` -/

lemma admissible_wheel210_narrowTuple34Vec :
    ∀ i : Fin 34, Nat.Coprime 210 (167 + narrowTuple34Vec i) := by
  decide

lemma abs_wheelWindow_210_167_card_sub_le_one (N : ℕ) :
    |((wheelWindow 210 167 N).card : ℝ) - (N : ℝ) / 210| ≤ 1 :=
  abs_apWindow_card_sub_div_le_one (by decide : 1 ≤ 210) 167 N N

/-! ### Part 2: Single-Coordinate Prime-Band Divisor Sums Above Diameter `156` -/

/-- Divisor tuple placing `p` at coordinate `i₀` and `1` at all other coordinates. -/
def singleCoordTuple {k : ℕ} (p : ℕ) (i₀ : Fin k) : Fin k → ℕ :=
  fun i => if i = i₀ then p else 1

lemma singleCoordTuple_injective {k p : ℕ} (hp : 1 < p) :
    Function.Injective (singleCoordTuple (k := k) p) := by
  intro i₁ i₂ heq
  by_contra hne
  have hval := congrFun heq i₁
  simp only [singleCoordTuple, ↓reduceIte, hne] at hval
  omega

lemma constTuple_ne_singleCoordTuple {k p : ℕ} (hp : 1 < p) (i₀ : Fin k) :
    constTuple k ≠ singleCoordTuple p i₀ := by
  intro heq
  have hval := congrFun heq i₀
  simp only [constTuple, singleCoordTuple, ↓reduceIte] at hval
  omega

/-- Coordinate-symmetric `k`-element support `{singleCoordTuple p i | i : Fin k}`. -/
def primeBandSupport {k : ℕ} (p : ℕ) : Finset (Fin k → ℕ) :=
  Finset.univ.image (singleCoordTuple p)

lemma constTuple_notMem_primeBandSupport {k p : ℕ} (hp : 1 < p) :
    constTuple k ∉ primeBandSupport (k := k) p := by
  intro hmem
  rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
  exact constTuple_ne_singleCoordTuple hp i hi.symm

/-- Symmetric prime-band indicator sum `S_p(n) = ∑_{i : Fin 34} 1_{p ∣ (n + h_i)}`. -/
def primeBandExpr34 (p : ℕ) : DivisorExpr 34 :=
  ⟨primeBandSupport p, fun _ => 1⟩

lemma primeBandExpr34_eval_eq (p : ℕ) (hp : 1 < p) (n : ℕ) :
    (primeBandExpr34 p).eval narrowTuple34Vec n =
      ∑ i : Fin 34, if p ∣ (n + narrowTuple34Vec i) then (1 : ℝ) else 0 := by
  unfold primeBandExpr34 DivisorExpr.eval tupleDivisorSum primeBandSupport
  rw [Finset.sum_image (fun i _ j _ hij => singleCoordTuple_injective hp hij)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hiff : (∀ u : Fin 34, singleCoordTuple p i u ∣ (n + narrowTuple34Vec u)) ↔
      p ∣ (n + narrowTuple34Vec i) := by
    constructor
    · intro hall
      simpa [singleCoordTuple] using hall i
    · intro hdvd u
      by_cases hu : u = i
      · subst hu; simpa [singleCoordTuple] using hdvd
      · simp [singleCoordTuple, hu]
  by_cases hdvd : p ∣ (n + narrowTuple34Vec i)
  · rw [(ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr hdvd))),
      (ite_eq_left_of_eq_true _ _ (eq_true hdvd))]
  · have hnh : ¬ (∀ u : Fin 34, singleCoordTuple p i u ∣ (n + narrowTuple34Vec u)) :=
      fun hall => hdvd (hiff.mp hall)
    rw [(ite_eq_right_of_eq_false _ _ (eq_false hnh)),
      (ite_eq_right_of_eq_false _ _ (eq_false hdvd))]

/-- Because `narrowTuple34Vec` is injective with diameter `156`, no integer `p > 156` can divide
`n + narrowTuple34Vec i` at two distinct coordinates `i ≠ j`. -/
lemma not_both_dvd_narrowTuple34Vec_of_gt_156 {p n : ℕ} (hp : 156 < p)
    {i j : Fin 34} (hij : i ≠ j)
    (hi : p ∣ (n + narrowTuple34Vec i)) (hj : p ∣ (n + narrowTuple34Vec j)) : False := by
  have hne : narrowTuple34Vec i ≠ narrowTuple34Vec j :=
    fun heq => hij (injective_narrowTuple34Vec heq)
  have hbi := narrowTuple34Vec_le_156 i
  have hbj := narrowTuple34Vec_le_156 j
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : (n + narrowTuple34Vec j) - (n + narrowTuple34Vec i) =
        narrowTuple34Vec j - narrowTuple34Vec i := by omega
    have hdvd : p ∣ narrowTuple34Vec j - narrowTuple34Vec i := hsub ▸ Nat.dvd_sub hj hi
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  · have hsub : (n + narrowTuple34Vec i) - (n + narrowTuple34Vec j) =
        narrowTuple34Vec i - narrowTuple34Vec j := by omega
    have hdvd : p ∣ narrowTuple34Vec i - narrowTuple34Vec j := hsub ▸ Nat.dvd_sub hi hj
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega

/-- **Pointwise `{0, 1}` Idempotence of Above-Diameter Prime-Band Divisor Sums**:
For every `p > 156` and every `n : ℕ`, `S_p(n) ∈ {0, 1}`, hence `S_p(n)^2 = S_p(n)` identically. -/
lemma primeBandExpr34_eval_zero_or_one {p : ℕ} (hp : 156 < p) (n : ℕ) :
    (primeBandExpr34 p).eval narrowTuple34Vec n = 0 ∨
      (primeBandExpr34 p).eval narrowTuple34Vec n = 1 := by
  rw [primeBandExpr34_eval_eq p (by omega) n]
  by_cases hex : ∃ i : Fin 34, p ∣ (n + narrowTuple34Vec i)
  · right
    rcases hex with ⟨i₀, hi₀⟩
    rw [Finset.sum_eq_single i₀]
    · simp [hi₀]
    · intro j _ hji
      have hndvd : ¬ (p ∣ (n + narrowTuple34Vec j)) :=
        fun hj => not_both_dvd_narrowTuple34Vec_of_gt_156 hp (Ne.symm hji) hi₀ hj
      simp [hndvd]
    · intro hnot
      exact absurd (Finset.mem_univ i₀) hnot
  · left
    simp only [not_exists] at hex
    exact Finset.sum_eq_zero fun i _ => by simp [hex i]

/-! ### Part 3: Concrete `k = 34` Piecewise-Linear Trial Weights & Short Divisor Probe -/

/-- Short ordinary divisor probe `V(n) = (1/2) S_{157}(n)` (`34` tuples, cap `157`). -/
noncomputable def trialV34 : DivisorExpr 34 := ⟨primeBandSupport 157, fun _ => 1 / 2⟩

/-- Outer piecewise-linear divisor weight `F(n) = 1 - (1/2) S_{163}(n)` (`35` tuples, cap `163`). -/
noncomputable def trialF34 : DivisorExpr 34 :=
  DivisorExpr.linComb 1 (-1 / 2) (DivisorExpr.const 1) (primeBandExpr34 163)

/-- Inner truncated-Möbius divisor weight `U(n) = 1 - S_{157}(n)` (`35` tuples, cap `157`). -/
noncomputable def trialU34 : DivisorExpr 34 :=
  DivisorExpr.linComb 1 (-1) (DivisorExpr.const 1) (primeBandExpr34 157)

lemma trialF34_eval_eq (n : ℕ) :
    trialF34.eval narrowTuple34Vec n =
      1 - (1 / 2 : ℝ) * (primeBandExpr34 163).eval narrowTuple34Vec n := by
  unfold trialF34
  rw [DivisorExpr.eval_linComb, DivisorExpr.eval_const]
  ring

lemma trialU34_eval_eq (n : ℕ) :
    trialU34.eval narrowTuple34Vec n =
      1 - (primeBandExpr34 157).eval narrowTuple34Vec n := by
  unfold trialU34
  rw [DivisorExpr.eval_linComb, DivisorExpr.eval_const]
  ring

lemma trialV34_eval_eq (n : ℕ) :
    trialV34.eval narrowTuple34Vec n =
      (1 / 2 : ℝ) * (primeBandExpr34 157).eval narrowTuple34Vec n := by
  unfold trialV34 DivisorExpr.eval tupleDivisorSum primeBandExpr34
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases hdvd : ∀ i : Fin 34, d i ∣ (n + narrowTuple34Vec i) <;> simp [hdvd]

lemma wellFormed_primeBandExpr34 {q : ℕ} (hq1 : 1 ≤ q) (hqcop : Nat.Coprime 210 q) :
    DivisorExpr.WellFormed 210 q (primeBandExpr34 q) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro d hd i <;>
    (rcases Finset.mem_image.mp hd with ⟨j, _, rfl⟩;
     by_cases hij : i = j)
  · subst hij; simpa [singleCoordTuple] using hq1
  · simp [singleCoordTuple, hij]
  · subst hij; simpa [singleCoordTuple] using hqcop
  · simp [singleCoordTuple, hij]
  · subst hij; simp [singleCoordTuple]
  · simp [singleCoordTuple, hij]; exact hq1

lemma wellFormed_trialV34 : DivisorExpr.WellFormed 210 157 trialV34 :=
  have hw := wellFormed_primeBandExpr34 (q := 157) (by decide) (by decide)
  ⟨hw.1, hw.2.1, hw.2.2⟩

lemma wellFormed_trialF34 : DivisorExpr.WellFormed 210 163 trialF34 := by
  unfold trialF34
  simpa using DivisorExpr.wellFormed_linComb 1 (-1 / 2)
    (DivisorExpr.wellFormed_const 210 1)
    (wellFormed_primeBandExpr34 (q := 163) (by decide) (by decide))

lemma wellFormed_trialU34 : DivisorExpr.WellFormed 210 163 trialU34 := by
  unfold trialU34
  have h157 : DivisorExpr.WellFormed 210 (max 1 157)
      (DivisorExpr.linComb 1 (-1) (DivisorExpr.const 1) (primeBandExpr34 157)) :=
    DivisorExpr.wellFormed_linComb 1 (-1)
      (DivisorExpr.wellFormed_const 210 1)
      (wellFormed_primeBandExpr34 (q := 157) (by decide) (by decide))
  exact DivisorExpr.wellFormed_mono h157 (by decide : max 1 157 ≤ 163)

/-! ### Part 4: Exact CRT Progression Evaluations for `S_{157}`, `S_{163}`, and `S_{157} · S_{163}` -/

lemma tupleLcm_constTuple (k : ℕ) : tupleLcm (constTuple k) = 1 :=
  Nat.dvd_antisymm (tupleLcm_dvd _ fun _ => dvd_refl 1) (one_dvd _)

lemma tupleLcm_singleCoordTuple {k p : ℕ} (i₀ : Fin k) :
    tupleLcm (singleCoordTuple p i₀) = p :=
  Nat.dvd_antisymm
    (tupleLcm_dvd _ fun j => by
      by_cases hj : j = i₀
      · subst hj; simp [singleCoordTuple]
      · simp [singleCoordTuple, hj])
    (by simpa [singleCoordTuple] using dvd_tupleLcm (singleCoordTuple p i₀) i₀)

lemma tupleLcm_lcm_157_163 {k : ℕ} (i₁ i₂ : Fin k) :
    tupleLcm (lcmTuple (singleCoordTuple 157 i₁) (singleCoordTuple 163 i₂)) = 157 * 163 := by
  let m := lcmTuple (singleCoordTuple 157 i₁) (singleCoordTuple 163 i₂)
  refine Nat.dvd_antisymm (tupleLcm_dvd m fun j => ?_) ?_
  · dsimp [m, lcmTuple]
    have ha : singleCoordTuple 157 i₁ j ∣ 157 := by
      by_cases h1 : j = i₁ <;> simp [singleCoordTuple, h1]
    have hb : singleCoordTuple 163 i₂ j ∣ 163 := by
      by_cases h2 : j = i₂ <;> simp [singleCoordTuple, h2]
    exact dvd_trans (Nat.lcm_dvd_mul _ _) (Nat.mul_dvd_mul ha hb)
  · have h157 : 157 ∣ tupleLcm m := by
      refine dvd_trans ?_ (dvd_tupleLcm m i₁)
      dsimp [m, lcmTuple, singleCoordTuple]
      simp [Nat.dvd_lcm_left]
    have h163 : 163 ∣ tupleLcm m := by
      refine dvd_trans ?_ (dvd_tupleLcm m i₂)
      dsimp [m, lcmTuple, singleCoordTuple]
      simp [Nat.dvd_lcm_right]
    exact (by decide : Nat.Coprime 157 163).mul_dvd_of_dvd_of_dvd h157 h163

private lemma crtResidues_210_167_157_nonempty (i₀ : Fin 34) :
    (crtResidues 210 167 narrowTuple34Vec (singleCoordTuple 157 i₀)).Nonempty := by
  let a := narrowTuple34Vec i₀
  let r := (167 * 16171 + (157 - a % 157) * 16800) % 32970
  have ha_lt : a % 157 < 157 := Nat.mod_lt a (by decide)
  refine ⟨r, Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩⟩
  · rw [Finset.mem_range, tupleLcm_singleCoordTuple]
    exact Nat.mod_lt _ (by decide)
  · have h1 : r % 210 = (167 * 16171 + (157 - a % 157) * 16800) % 210 :=
      Nat.mod_mod_of_dvd _ (by decide : 210 ∣ 32970)
    rw [h1, Nat.add_mod, Nat.mul_mod (157 - a % 157)]
    norm_num
  · intro j
    by_cases hj : j = i₀
    · subst hj
      simp only [singleCoordTuple, ↓reduceIte]
      refine Nat.dvd_of_mod_eq_zero ?_
      have h2 : r % 157 = (157 - a % 157) % 157 := by
        rw [Nat.mod_mod_of_dvd _ (by decide : 157 ∣ 32970),
          Nat.add_mod, Nat.mul_mod (157 - a % 157)]
        norm_num
      rw [Nat.add_mod, h2]
      dsimp [a] at ha_lt
      omega
    · simp [singleCoordTuple, hj]

private lemma crtResidues_210_167_163_nonempty (i₀ : Fin 34) :
    (crtResidues 210 167 narrowTuple34Vec (singleCoordTuple 163 i₀)).Nonempty := by
  let a := narrowTuple34Vec i₀
  let r := (167 * 10921 + (163 - a % 163) * 23310) % 34230
  have ha_lt : a % 163 < 163 := Nat.mod_lt a (by decide)
  refine ⟨r, Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩⟩
  · rw [Finset.mem_range, tupleLcm_singleCoordTuple]
    exact Nat.mod_lt _ (by decide)
  · have h1 : r % 210 = (167 * 10921 + (163 - a % 163) * 23310) % 210 :=
      Nat.mod_mod_of_dvd _ (by decide : 210 ∣ 34230)
    rw [h1, Nat.add_mod, Nat.mul_mod (163 - a % 163)]
    norm_num
  · intro j
    by_cases hj : j = i₀
    · subst hj
      simp only [singleCoordTuple, ↓reduceIte]
      refine Nat.dvd_of_mod_eq_zero ?_
      have h2 : r % 163 = (163 - a % 163) % 163 := by
        rw [Nat.mod_mod_of_dvd _ (by decide : 163 ∣ 34230),
          Nat.add_mod, Nat.mul_mod (163 - a % 163)]
        norm_num
      rw [Nat.add_mod, h2]
      dsimp [a] at ha_lt
      omega
    · simp [singleCoordTuple, hj]

private lemma crtResidues_210_167_157_163_nonempty (i₁ i₂ : Fin 34) :
    (crtResidues 210 167 narrowTuple34Vec
      (lcmTuple (singleCoordTuple 157 i₁) (singleCoordTuple 163 i₂))).Nonempty := by
  let a := narrowTuple34Vec i₁
  let b := narrowTuple34Vec i₂
  let r := (167 * 4631971 + (157 - a % 157) * 4039140 + (163 - b % 163) * 2077110) % 5374110
  have ha_lt : a % 157 < 157 := Nat.mod_lt a (by decide)
  have hb_lt : b % 163 < 163 := Nat.mod_lt b (by decide)
  refine ⟨r, Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩⟩
  · rw [Finset.mem_range, tupleLcm_lcm_157_163]
    exact Nat.mod_lt _ (by decide)
  · have h1 : r % 210 =
        (167 * 4631971 + (157 - a % 157) * 4039140 + (163 - b % 163) * 2077110) % 210 :=
      Nat.mod_mod_of_dvd _ (by decide : 210 ∣ 5374110)
    rw [h1, Nat.add_mod, Nat.add_mod (167 * 4631971),
      Nat.mul_mod (157 - a % 157), Nat.mul_mod (163 - b % 163)]
    norm_num
  · intro j
    have hd157 : 157 ∣ (r + narrowTuple34Vec i₁) := by
      refine Nat.dvd_of_mod_eq_zero ?_
      have h2 : r % 157 = (157 - a % 157) % 157 := by
        rw [Nat.mod_mod_of_dvd _ (by decide : 157 ∣ 5374110),
          Nat.add_mod, Nat.add_mod (167 * 4631971),
          Nat.mul_mod (157 - a % 157), Nat.mul_mod (163 - b % 163)]
        norm_num
      rw [Nat.add_mod, h2]
      dsimp [a] at ha_lt
      omega
    have hd163 : 163 ∣ (r + narrowTuple34Vec i₂) := by
      refine Nat.dvd_of_mod_eq_zero ?_
      have h3 : r % 163 = (163 - b % 163) % 163 := by
        rw [Nat.mod_mod_of_dvd _ (by decide : 163 ∣ 5374110),
          Nat.add_mod, Nat.add_mod (167 * 4631971),
          Nat.mul_mod (157 - a % 157), Nat.mul_mod (163 - b % 163)]
        norm_num
      rw [Nat.add_mod, h3]
      dsimp [b] at hb_lt
      omega
    dsimp [lcmTuple]
    refine Nat.lcm_dvd ?_ ?_
    · by_cases h1 : j = i₁
      · subst h1; simpa [singleCoordTuple] using hd157
      · simp [singleCoordTuple, h1]
    · by_cases h2 : j = i₂
      · subst h2; simpa [singleCoordTuple] using hd163
      · simp [singleCoordTuple, h2]

lemma abs_sum_wheelWindow_primeBand157_sub_le (N : ℕ) :
    |(∑ n ∈ wheelWindow 210 167 N, (primeBandExpr34 157).eval narrowTuple34Vec n) -
      (N : ℝ) * (34 / (210 * 157))| ≤ 34 := by
  have hw1 : DivisorExpr.WellFormed 210 1 (DivisorExpr.const (k := 34) 1) :=
    DivisorExpr.wellFormed_const 210 1
  have hw2 : (∀ d ∈ primeBandSupport (k := 34) 157, ∀ i : Fin 34, 1 ≤ d i) ∧
      (∀ d ∈ primeBandSupport (k := 34) 157, ∀ i : Fin 34, Nat.Coprime 210 (d i)) :=
    ⟨wellFormed_trialV34.1, wellFormed_trialV34.2.1⟩
  have hbil := abs_sum_wheelWindow_mul_tupleDivisorSum_sub_ordinaryBilinearForm_le
    (by decide : 1 ≤ 210) 167 N narrowTuple34Vec
    {constTuple 34} (primeBandSupport 157) (fun _ => 1) (fun _ => 1)
    hw1.1 hw2.1 hw1.2.1 hw2.2
  have hmul1 : ∀ n : ℕ,
      tupleDivisorSum narrowTuple34Vec {constTuple 34} (fun _ => 1) n *
        tupleDivisorSum narrowTuple34Vec (primeBandSupport 157) (fun _ => 1) n =
      (primeBandExpr34 157).eval narrowTuple34Vec n := fun n => by
    rw [tupleDivisorSum_singleton_constTuple, one_mul]; rfl
  simp_rw [hmul1] at hbil
  have hform : ordinaryBilinearForm 210 167 narrowTuple34Vec
      {constTuple 34} (primeBandSupport 157) (fun _ => 1) (fun _ => 1) =
      34 / (210 * 157) := by
    unfold ordinaryBilinearForm primeBandSupport
    rw [Finset.sum_singleton, Finset.sum_image (fun i _ j _ hij =>
      singleCoordTuple_injective (by decide) hij)]
    have hterm : ∀ i : Fin 34,
        (1 : ℝ) * 1 * ordinaryCrtDensity 210 167 narrowTuple34Vec
          (fun u => Nat.lcm (constTuple 34 u) (singleCoordTuple 157 i u)) =
        1 / (210 * 157) := fun i => by
      have hlcm : (fun u => Nat.lcm (constTuple 34 u) (singleCoordTuple 157 i u)) =
          singleCoordTuple 157 i := by
        ext u; simp [constTuple]
      rw [hlcm]
      unfold ordinaryCrtDensity
      rw [(ite_eq_left_of_eq_true _ _ (eq_true (crtResidues_210_167_157_nonempty i))),
        tupleLcm_singleCoordTuple]
      norm_num
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  have hcard : (∑ _d ∈ ({constTuple 34} : Finset (Fin 34 → ℕ)), |(1 : ℝ)|) *
      (∑ _d ∈ primeBandSupport (k := 34) 157, |(1 : ℝ)|) = 34 := by
    unfold primeBandSupport
    rw [Finset.sum_singleton, Finset.sum_image (fun i _ j _ hij =>
      singleCoordTuple_injective (by decide) hij), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin]
    norm_num
  rw [hform, hcard] at hbil
  exact hbil

lemma abs_sum_wheelWindow_primeBand163_sub_le (N : ℕ) :
    |(∑ n ∈ wheelWindow 210 167 N, (primeBandExpr34 163).eval narrowTuple34Vec n) -
      (N : ℝ) * (34 / (210 * 163))| ≤ 34 := by
  have hw1 : DivisorExpr.WellFormed 210 1 (DivisorExpr.const (k := 34) 1) :=
    DivisorExpr.wellFormed_const 210 1
  have hw163 := wellFormed_primeBandExpr34 (q := 163) (by decide) (by decide)
  have hw2 : (∀ d ∈ primeBandSupport (k := 34) 163, ∀ i : Fin 34, 1 ≤ d i) ∧
      (∀ d ∈ primeBandSupport (k := 34) 163, ∀ i : Fin 34, Nat.Coprime 210 (d i)) :=
    ⟨hw163.1, hw163.2.1⟩
  have hbil := abs_sum_wheelWindow_mul_tupleDivisorSum_sub_ordinaryBilinearForm_le
    (by decide : 1 ≤ 210) 167 N narrowTuple34Vec
    {constTuple 34} (primeBandSupport 163) (fun _ => 1) (fun _ => 1)
    hw1.1 hw2.1 hw1.2.1 hw2.2
  have hmul1 : ∀ n : ℕ,
      tupleDivisorSum narrowTuple34Vec {constTuple 34} (fun _ => 1) n *
        tupleDivisorSum narrowTuple34Vec (primeBandSupport 163) (fun _ => 1) n =
      (primeBandExpr34 163).eval narrowTuple34Vec n := fun n => by
    rw [tupleDivisorSum_singleton_constTuple, one_mul]; rfl
  simp_rw [hmul1] at hbil
  have hform : ordinaryBilinearForm 210 167 narrowTuple34Vec
      {constTuple 34} (primeBandSupport 163) (fun _ => 1) (fun _ => 1) =
      34 / (210 * 163) := by
    unfold ordinaryBilinearForm primeBandSupport
    rw [Finset.sum_singleton, Finset.sum_image (fun i _ j _ hij =>
      singleCoordTuple_injective (by decide) hij)]
    have hterm : ∀ i : Fin 34,
        (1 : ℝ) * 1 * ordinaryCrtDensity 210 167 narrowTuple34Vec
          (fun u => Nat.lcm (constTuple 34 u) (singleCoordTuple 163 i u)) =
        1 / (210 * 163) := fun i => by
      have hlcm : (fun u => Nat.lcm (constTuple 34 u) (singleCoordTuple 163 i u)) =
          singleCoordTuple 163 i := by
        ext u; simp [constTuple]
      rw [hlcm]
      unfold ordinaryCrtDensity
      rw [(ite_eq_left_of_eq_true _ _ (eq_true (crtResidues_210_167_163_nonempty i))),
        tupleLcm_singleCoordTuple]
      norm_num
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  have hcard : (∑ _d ∈ ({constTuple 34} : Finset (Fin 34 → ℕ)), |(1 : ℝ)|) *
      (∑ _d ∈ primeBandSupport (k := 34) 163, |(1 : ℝ)|) = 34 := by
    unfold primeBandSupport
    rw [Finset.sum_singleton, Finset.sum_image (fun i _ j _ hij =>
      singleCoordTuple_injective (by decide) hij), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin]
    norm_num
  rw [hform, hcard] at hbil
  exact hbil

lemma abs_sum_wheelWindow_primeBand157_mul_163_sub_le (N : ℕ) :
    |(∑ n ∈ wheelWindow 210 167 N,
        (primeBandExpr34 157).eval narrowTuple34Vec n *
          (primeBandExpr34 163).eval narrowTuple34Vec n) -
      (N : ℝ) * (1156 / (210 * 157 * 163))| ≤ 1156 := by
  have hw1 : (∀ d ∈ primeBandSupport (k := 34) 157, ∀ i : Fin 34, 1 ≤ d i) ∧
      (∀ d ∈ primeBandSupport (k := 34) 157, ∀ i : Fin 34, Nat.Coprime 210 (d i)) :=
    ⟨wellFormed_trialV34.1, wellFormed_trialV34.2.1⟩
  have hw163 := wellFormed_primeBandExpr34 (q := 163) (by decide) (by decide)
  have hw2 : (∀ d ∈ primeBandSupport (k := 34) 163, ∀ i : Fin 34, 1 ≤ d i) ∧
      (∀ d ∈ primeBandSupport (k := 34) 163, ∀ i : Fin 34, Nat.Coprime 210 (d i)) :=
    ⟨hw163.1, hw163.2.1⟩
  have hbil := abs_sum_wheelWindow_mul_tupleDivisorSum_sub_ordinaryBilinearForm_le
    (by decide : 1 ≤ 210) 167 N narrowTuple34Vec
    (primeBandSupport 157) (primeBandSupport 163) (fun _ => 1) (fun _ => 1)
    hw1.1 hw2.1 hw1.2 hw2.2
  have hform : ordinaryBilinearForm 210 167 narrowTuple34Vec
      (primeBandSupport 157) (primeBandSupport 163) (fun _ => 1) (fun _ => 1) =
      1156 / (210 * 157 * 163) := by
    unfold ordinaryBilinearForm primeBandSupport
    rw [Finset.sum_image (fun i _ j _ hij => singleCoordTuple_injective (by decide) hij)]
    have hinner : ∀ i₁ : Fin 34,
        (∑ d₂ ∈ Finset.univ.image (singleCoordTuple 163),
          (1 : ℝ) * 1 * ordinaryCrtDensity 210 167 narrowTuple34Vec
            (fun u => Nat.lcm (singleCoordTuple 157 i₁ u) (d₂ u))) =
        34 / (210 * 157 * 163) := fun i₁ => by
      rw [Finset.sum_image (fun i _ j _ hij => singleCoordTuple_injective (by decide) hij)]
      have hterm : ∀ i₂ : Fin 34,
          (1 : ℝ) * 1 * ordinaryCrtDensity 210 167 narrowTuple34Vec
            (fun u => Nat.lcm (singleCoordTuple 157 i₁ u) (singleCoordTuple 163 i₂ u)) =
          1 / (210 * 157 * 163) := fun i₂ => by
        change (1 : ℝ) * 1 * ordinaryCrtDensity 210 167 narrowTuple34Vec
          (lcmTuple (singleCoordTuple 157 i₁) (singleCoordTuple 163 i₂)) = _
        unfold ordinaryCrtDensity
        rw [(ite_eq_left_of_eq_true _ _ (eq_true (crtResidues_210_167_157_163_nonempty i₁ i₂))),
          tupleLcm_lcm_157_163]
        norm_num
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      norm_num
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  have hcard : (∑ _d ∈ primeBandSupport (k := 34) 157, |(1 : ℝ)|) *
      (∑ _d ∈ primeBandSupport (k := 34) 163, |(1 : ℝ)|) = 1156 := by
    unfold primeBandSupport
    rw [Finset.sum_image (fun i _ j _ hij => singleCoordTuple_injective (by decide) hij),
      Finset.sum_image (fun i _ j _ hij => singleCoordTuple_injective (by decide) hij),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  rw [hform, hcard] at hbil
  exact hbil

/-- Unified 4-state bilinear CRT evaluator on `wheelWindow 210 167 N`. -/
private lemma abs_sum_wheelWindow_fourState_sub_le
    (c₀ c₁ c₂ c₃ : ℝ) (N : ℕ) (Φ : ℕ → ℝ)
    (hpt : ∀ n : ℕ, Φ n =
      c₀ + c₁ * (primeBandExpr34 157).eval narrowTuple34Vec n +
        c₂ * (primeBandExpr34 163).eval narrowTuple34Vec n +
        c₃ * ((primeBandExpr34 157).eval narrowTuple34Vec n *
          (primeBandExpr34 163).eval narrowTuple34Vec n)) :
    |(∑ n ∈ wheelWindow 210 167 N, Φ n) -
      (N : ℝ) * ((1 / 210 : ℝ) *
        (c₀ + c₁ * (34 / 157) + c₂ * (34 / 163) + c₃ * (1156 / (157 * 163))))| ≤
      |c₀| + 34 * |c₁| + 34 * |c₂| + 1156 * |c₃| := by
  simp_rw [hpt]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have e0 := mul_le_mul_of_nonneg_left (abs_wheelWindow_210_167_card_sub_le_one N) (abs_nonneg c₀)
  have e1 := mul_le_mul_of_nonneg_left (abs_sum_wheelWindow_primeBand157_sub_le N) (abs_nonneg c₁)
  have e2 := mul_le_mul_of_nonneg_left (abs_sum_wheelWindow_primeBand163_sub_le N) (abs_nonneg c₂)
  have e3 := mul_le_mul_of_nonneg_left (abs_sum_wheelWindow_primeBand157_mul_163_sub_le N) (abs_nonneg c₃)
  rw [← abs_mul] at e0 e1 e2 e3
  let δ₀ := c₀ * (((wheelWindow 210 167 N).card : ℝ) - (N : ℝ) / 210)
  let δ₁ := c₁ * ((∑ n ∈ wheelWindow 210 167 N, (primeBandExpr34 157).eval narrowTuple34Vec n) -
    (N : ℝ) * (34 / (210 * 157)))
  let δ₂ := c₂ * ((∑ n ∈ wheelWindow 210 167 N, (primeBandExpr34 163).eval narrowTuple34Vec n) -
    (N : ℝ) * (34 / (210 * 163)))
  let δ₃ := c₃ * ((∑ n ∈ wheelWindow 210 167 N,
      (primeBandExpr34 157).eval narrowTuple34Vec n *
        (primeBandExpr34 163).eval narrowTuple34Vec n) -
    (N : ℝ) * (1156 / (210 * 157 * 163)))
  have hrew : (((wheelWindow 210 167 N).card : ℝ) * c₀ +
        c₁ * (∑ x ∈ wheelWindow 210 167 N, (primeBandExpr34 157).eval narrowTuple34Vec x) +
        c₂ * (∑ x ∈ wheelWindow 210 167 N, (primeBandExpr34 163).eval narrowTuple34Vec x) +
        c₃ * (∑ x ∈ wheelWindow 210 167 N,
          (primeBandExpr34 157).eval narrowTuple34Vec x *
            (primeBandExpr34 163).eval narrowTuple34Vec x)) -
      (N : ℝ) * ((1 / 210 : ℝ) *
        (c₀ + c₁ * (34 / 157) + c₂ * (34 / 163) + c₃ * (1156 / (157 * 163)))) =
      δ₀ + δ₁ + δ₂ + δ₃ := by
    dsimp [δ₀, δ₁, δ₂, δ₃]; ring
  rw [hrew]
  change |δ₀| ≤ |c₀| * 1 at e0
  change |δ₁| ≤ |c₁| * 34 at e1
  change |δ₂| ≤ |c₂| * 34 at e2
  change |δ₃| ≤ |c₃| * 1156 at e3
  have ht1 := abs_add_le (δ₀ + δ₁ + δ₂) δ₃
  have ht2 := abs_add_le (δ₀ + δ₁) δ₂
  have ht3 := abs_add_le δ₀ δ₁
  linarith

/-! ### Part 5: Exact Depth-0, Depth-1, Depth-2 Ordinary Costs & Unconditional Finite-`N` Separation -/

/-- Tight finite-`N` CRT evaluation of Depth-2 Lorentz cost on `wheelWindow 210 167 N`. -/
theorem abs_sum_wheelWindow_trial34_depthTwo_sub_le (N : ℕ) :
    |(∑ n ∈ wheelWindow 210 167 N,
        lorentzTreeCost (singleProbeTree 2 (trialV34.eval narrowTuple34Vec n))
          (trialF34.eval narrowTuple34Vec n)
          (trialF34.eval narrowTuple34Vec n - trialU34.eval narrowTuple34Vec n)) -
      (N : ℝ) * ((1 / 210 : ℝ) * (72325 / 102364))| ≤ 2809 / 4 := by
  have h4 := abs_sum_wheelWindow_fourState_sub_le 1 (-3 / 4) (-3 / 4) (9 / 16) N
    (fun n => lorentzTreeCost (singleProbeTree 2 (trialV34.eval narrowTuple34Vec n))
      (trialF34.eval narrowTuple34Vec n)
      (trialF34.eval narrowTuple34Vec n - trialU34.eval narrowTuple34Vec n))
    (fun n => by
      rw [lorentzTreeCost_singleProbe_two_eq, trialF34_eval_eq, trialU34_eval_eq, trialV34_eval_eq]
      rcases primeBandExpr34_eval_zero_or_one (p := 157) (by decide) n with h1 | h1 <;>
        rcases primeBandExpr34_eval_zero_or_one (p := 163) (by decide) n with h2 | h2 <;>
        rw [h1, h2] <;> norm_num)
  convert h4 using 2 <;> norm_num

/-- **Exact Symbolic Value of the Degree-6 `depthTwoOrdinaryLorentzForm` at `k = 34`**:
`210 * depthTwoOrdinaryLorentzForm 210 167 narrowTuple34Vec trialF34 trialU34 trialV34 = 72325 / 102364`. -/
theorem depthTwoOrdinaryLorentzForm_trial34_eq :
    depthTwoOrdinaryLorentzForm 210 167 narrowTuple34Vec trialF34 trialU34 trialV34 =
      (1 / 210 : ℝ) * (72325 / 102364) := by
  let C_gen := ((1 + trialV34.l1Norm ^ 2) * trialF34.l1Norm +
      2 * trialV34.l1Norm * (trialF34.l1Norm + trialU34.l1Norm)) ^ 2 +
    2 * (trialV34.l1Norm * trialF34.l1Norm +
      trialV34.l1Norm ^ 2 * (trialF34.l1Norm + trialU34.l1Norm)) ^ 2 +
    (trialV34.l1Norm ^ 2 * trialF34.l1Norm) ^ 2
  refine eq_of_forall_nat_mul_abs_sub_le (C := C_gen + 2809 / 4) fun N => ?_
  have hgen := (abs_sum_wheelWindow_depthTwoLorentz_sub_main_le
    (by decide : 1 ≤ 210) (by decide : 1 ≤ 163) (by decide : 1 ≤ 157)
    167 N narrowTuple34Vec trialF34 trialU34 trialV34
    wellFormed_trialF34 wellFormed_trialU34 wellFormed_trialV34).2
  have htight := abs_sum_wheelWindow_trial34_depthTwo_sub_le N
  let S := ∑ n ∈ wheelWindow 210 167 N,
    lorentzTreeCost (singleProbeTree 2 (trialV34.eval narrowTuple34Vec n))
      (trialF34.eval narrowTuple34Vec n)
      (trialF34.eval narrowTuple34Vec n - trialU34.eval narrowTuple34Vec n)
  have hrew : (N : ℝ) * depthTwoOrdinaryLorentzForm 210 167 narrowTuple34Vec trialF34 trialU34 trialV34 -
      (N : ℝ) * ((1 / 210 : ℝ) * (72325 / 102364)) =
      (S - (N : ℝ) * ((1 / 210 : ℝ) * (72325 / 102364))) -
        (S - (N : ℝ) * depthTwoOrdinaryLorentzForm 210 167 narrowTuple34Vec trialF34 trialU34 trialV34) := by
    ring
  rw [hrew]
  have htri := abs_sub_le (S - (N : ℝ) * ((1 / 210 : ℝ) * (72325 / 102364))) 0
    (S - (N : ℝ) * depthTwoOrdinaryLorentzForm 210 167 narrowTuple34Vec trialF34 trialU34 trialV34)
  rw [sub_zero, zero_sub, abs_neg] at htri
  linarith

/-- Exact CRT evaluation of classical Maynard–Tao Depth-0 cost `F(n)^2` (`275 / 326 ≈ 0.84356`). -/
theorem abs_sum_wheelWindow_trial34_depthZero_sub_le (N : ℕ) :
    |(∑ n ∈ wheelWindow 210 167 N, (trialF34.eval narrowTuple34Vec n) ^ 2) -
      (N : ℝ) * ((1 / 210 : ℝ) * (275 / 326))| ≤ 53 / 2 := by
  have h4 := abs_sum_wheelWindow_fourState_sub_le 1 0 (-3 / 4) 0 N
    (fun n => (trialF34.eval narrowTuple34Vec n) ^ 2)
    (fun n => by
      rw [trialF34_eval_eq]
      rcases primeBandExpr34_eval_zero_or_one (p := 163) (by decide) n with h2 | h2 <;>
        rw [h2] <;> norm_num)
  convert h4 using 2 <;> norm_num

/-- Exact CRT evaluation of concrete Depth-1 cost `(F - V R)^2 + (V F)^2` (`19250 / 25591 ≈ 0.75222`). -/
theorem abs_sum_wheelWindow_trial34_depthOneConcrete_sub_le (N : ℕ) :
    |(∑ n ∈ wheelWindow 210 167 N,
        lorentzTreeCost (singleProbeTree 1 (trialV34.eval narrowTuple34Vec n))
          (trialF34.eval narrowTuple34Vec n)
          (trialF34.eval narrowTuple34Vec n - trialU34.eval narrowTuple34Vec n)) -
      (N : ℝ) * ((1 / 210 : ℝ) * (19250 / 25591))| ≤ 477 := by
  have h4 := abs_sum_wheelWindow_fourState_sub_le 1 (-1 / 2) (-3 / 4) (3 / 8) N
    (fun n => lorentzTreeCost (singleProbeTree 1 (trialV34.eval narrowTuple34Vec n))
      (trialF34.eval narrowTuple34Vec n)
      (trialF34.eval narrowTuple34Vec n - trialU34.eval narrowTuple34Vec n))
    (fun n => by
      rw [lorentzTreeCost_singleProbe_one, trialF34_eval_eq, trialU34_eval_eq, trialV34_eval_eq]
      rcases primeBandExpr34_eval_zero_or_one (p := 157) (by decide) n with h1 | h1 <;>
        rcases primeBandExpr34_eval_zero_or_one (p := 163) (by decide) n with h2 | h2 <;>
        rw [h1, h2] <;> norm_num)
  convert h4 using 2 <;> norm_num

/-- Universal finite-`N` CRT lower bound across **all** arbitrary Depth-1 probe functions
`V_any : ℕ → ℝ` (`210 * main ≥ 74909 / 102364 ≈ 0.73179`). -/
theorem sum_wheelWindow_trial34_any_depthOne_ge (N : ℕ) (V_any : ℕ → ℝ) :
    (N : ℝ) * ((1 / 210 : ℝ) * (74909 / 102364)) - 2503 / 4 ≤
      ∑ n ∈ wheelWindow 210 167 N,
        lorentzTreeCost (singleProbeTree 1 (V_any n))
          (trialF34.eval narrowTuple34Vec n)
          (trialF34.eval narrowTuple34Vec n - trialU34.eval narrowTuple34Vec n) := by
  have hq := sum_levelOne_cost_ge_quartic_envelope (wheelWindow 210 167 N) (fun _ => 1)
    (trialF34.eval narrowTuple34Vec)
    (fun n => trialF34.eval narrowTuple34Vec n - trialU34.eval narrowTuple34Vec n)
    V_any (fun _ _ => zero_le_one)
  simp only [one_mul] at hq
  have h4 := abs_sum_wheelWindow_fourState_sub_le 1 (-1 / 2) (-7 / 8) (1 / 2) N
    (fun n => (trialF34.eval narrowTuple34Vec n) ^ 4 /
      ((trialF34.eval narrowTuple34Vec n) ^ 2 +
        (trialF34.eval narrowTuple34Vec n - trialU34.eval narrowTuple34Vec n) ^ 2))
    (fun n => by
      rw [trialF34_eval_eq, trialU34_eval_eq]
      rcases primeBandExpr34_eval_zero_or_one (p := 157) (by decide) n with h1 | h1 <;>
        rcases primeBandExpr34_eval_zero_or_one (p := 163) (by decide) n with h2 | h2 <;>
        rw [h1, h2] <;> norm_num)
  have hmain : ((1 / 210 : ℝ) *
      (1 + (-1 / 2) * (34 / 157) + (-7 / 8) * (34 / 163) + (1 / 2) * (1156 / (157 * 163)))) =
      (1 / 210 : ℝ) * (74909 / 102364) := by norm_num
  have herr : |(1 : ℝ)| + 34 * |(-1 / 2 : ℝ)| + 34 * |(-7 / 8 : ℝ)| + 1156 * |(1 / 2 : ℝ)| =
      2503 / 4 := by norm_num
  rw [hmain, herr] at h4
  have hlo := (abs_le.mp h4).1
  linarith

/-- **Unconditional Finite-`N` Strict Separation at `k = 34` (`H₁ ≤ 156` Tuple)**:
With **zero** assumptions on prime distribution or `P_ret`, for every `N ≥ 11048016` and **every**
arbitrary level-1 probe function `V_any : ℕ → ℝ` (even a prime-peeking pointwise oracle), our
concrete prime-blind divisor-summed Depth-2 Lorentz probe `trialV34` achieves a strictly smaller
finite ordinary cost sum on `wheelWindow 210 167 N`. -/
theorem concreteTrial34_depthTwo_lt_any_depthOne
    {N : ℕ} (hN : 11048016 ≤ N) (V_any : ℕ → ℝ) :
    (∑ n ∈ wheelWindow 210 167 N,
        lorentzTreeCost (singleProbeTree 2 (trialV34.eval narrowTuple34Vec n))
          (trialF34.eval narrowTuple34Vec n)
          (trialF34.eval narrowTuple34Vec n - trialU34.eval narrowTuple34Vec n)) <
      ∑ n ∈ wheelWindow 210 167 N,
        lorentzTreeCost (singleProbeTree 1 (V_any n))
          (trialF34.eval narrowTuple34Vec n)
          (trialF34.eval narrowTuple34Vec n - trialU34.eval narrowTuple34Vec n) := by
  have hd2 := (abs_le.mp (abs_sum_wheelWindow_trial34_depthTwo_sub_le N)).2
  have hd1 := sum_wheelWindow_trial34_any_depthOne_ge N V_any
  have hN_cast : (11048016 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  linarith

/-! ### Part 6: Exact Unit-CRT Prime-Erased Bilinear Return on `narrowTuple34Vec` -/

private lemma totient_210_eq : Nat.totient 210 = 48 := by
  have hsplit : (210 : ℕ) = 2 * (3 * (5 * 7)) := by norm_num
  rw [hsplit, Nat.totient_mul (by decide), Nat.totient_mul (by decide),
    Nat.totient_mul (by decide), Nat.totient_prime (by norm_num),
    Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num),
    Nat.totient_prime (by norm_num)]

private lemma totient_210_mul_157 : Nat.totient (210 * 157) = 48 * 156 := by
  rw [Nat.totient_mul (by decide : Nat.Coprime 210 157), totient_210_eq,
    Nat.totient_prime (by norm_num : Nat.Prime 157)]

private lemma totient_210_mul_163 : Nat.totient (210 * 163) = 48 * 162 := by
  rw [Nat.totient_mul (by decide : Nat.Coprime 210 163), totient_210_eq,
    Nat.totient_prime (by norm_num : Nat.Prime 163)]

private lemma totient_210_mul_157_163 : Nat.totient (210 * (157 * 163)) = 48 * (156 * 162) := by
  rw [Nat.totient_mul (by decide : Nat.Coprime 210 (157 * 163)),
    Nat.totient_mul (by decide : Nat.Coprime 157 163), totient_210_eq,
    Nat.totient_prime (by norm_num : Nat.Prime 157),
    Nat.totient_prime (by norm_num : Nat.Prime 163)]

private lemma erasedSupport_primeBandSupport {p : ℕ} (hp : 1 < p) (i₀ : Fin 34) :
    erasedSupport i₀ (primeBandSupport p) =
      (Finset.univ.erase i₀).image (singleCoordTuple p) := by
  ext d
  simp only [erasedSupport, primeBandSupport, Finset.mem_filter, Finset.mem_image,
    Finset.mem_univ, true_and, Finset.mem_erase]
  constructor
  · rintro ⟨⟨j, rfl⟩, hd1⟩
    refine ⟨j, ⟨?_, trivial⟩, rfl⟩
    intro hji
    subst hji
    simp only [singleCoordTuple, ↓reduceIte] at hd1
    omega
  · rintro ⟨j, ⟨hji, _⟩, rfl⟩
    refine ⟨⟨j, rfl⟩, ?_⟩
    have hne : i₀ ≠ j := Ne.symm hji
    simp [singleCoordTuple, hne]

/-- **Exact Per-Shift Unit-CRT Prime-Erased Return on `narrowTuple34Vec` (`1763 / 2808`)**:
For every shift `i₀ : Fin 34`, `unitCrtResidues` coincides with `crtResidues` on all compatible
erased pairs, and `2 * primeErasedBilinearForm(F, U) - primeErasedBilinearForm(U, U) = 1763 / 2808`
(giving total 34-shift prime return coefficient `34 * (1763 / 2808) = 29971 / 1404`). -/
theorem primeErasedReturn_trial34_eq (i₀ : Fin 34) :
    2 * primeErasedBilinearForm 210 167 narrowTuple34Vec i₀
        trialF34.supp trialU34.supp trialF34.coeff trialU34.coeff -
      primeErasedBilinearForm 210 167 narrowTuple34Vec i₀
        trialU34.supp trialU34.supp trialU34.coeff trialU34.coeff =
      1763 / 2808 := by
  let S163 := (Finset.univ.erase i₀).image (singleCoordTuple 163)
  let S157 := (Finset.univ.erase i₀).image (singleCoordTuple 157)
  have hsub163 : erasedSupport i₀ (primeBandSupport 163) = S163 :=
    erasedSupport_primeBandSupport (p := 163) (by decide) i₀
  have hsub157 : erasedSupport i₀ (primeBandSupport 157) = S157 :=
    erasedSupport_primeBandSupport (p := 157) (by decide) i₀
  have heF : erasedSupport i₀ trialF34.supp = ({constTuple 34} : Finset (Fin 34 → ℕ)) ∪ S163 := by
    ext d
    change d ∈ erasedSupport i₀ ({constTuple 34} ∪ primeBandSupport 163) ↔ _
    rw [← hsub163]
    simp only [erasedSupport, Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | hm, hd1⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hm, hd1⟩
    · rintro (rfl | ⟨hm, hd1⟩)
      · exact ⟨Or.inl rfl, rfl⟩
      · exact ⟨Or.inr hm, hd1⟩
  have heU : erasedSupport i₀ trialU34.supp = ({constTuple 34} : Finset (Fin 34 → ℕ)) ∪ S157 := by
    ext d
    change d ∈ erasedSupport i₀ ({constTuple 34} ∪ primeBandSupport 157) ↔ _
    rw [← hsub157]
    simp only [erasedSupport, Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | hm, hd1⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hm, hd1⟩
    · rintro (rfl | ⟨hm, hd1⟩)
      · exact ⟨Or.inl rfl, rfl⟩
      · exact ⟨Or.inr hm, hd1⟩
  have hdisj163 : Disjoint ({constTuple 34} : Finset (Fin 34 → ℕ)) S163 :=
    Finset.disjoint_singleton_left.mpr fun hm =>
      constTuple_notMem_primeBandSupport (p := 163) (by decide)
        (Finset.image_subset_image (Finset.erase_subset _ _) hm)
  have hdisj157 : Disjoint ({constTuple 34} : Finset (Fin 34 → ℕ)) S157 :=
    Finset.disjoint_singleton_left.mpr fun hm =>
      constTuple_notMem_primeBandSupport (p := 157) (by decide)
        (Finset.image_subset_image (Finset.erase_subset _ _) hm)
  have hcF0 : trialF34.coeff (constTuple 34) = 1 := by
    change linCombCoeff 1 (-1 / 2) {constTuple 34} (primeBandSupport 163)
      (fun _ => 1) (fun _ => 1) (constTuple 34) = 1
    unfold linCombCoeff
    rw [(ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_singleton_self _))),
      (ite_eq_right_of_eq_false _ _
        (eq_false (constTuple_notMem_primeBandSupport (p := 163) (by decide))))]
    ring
  have hcU0 : trialU34.coeff (constTuple 34) = 1 := by
    change linCombCoeff 1 (-1) {constTuple 34} (primeBandSupport 157)
      (fun _ => 1) (fun _ => 1) (constTuple 34) = 1
    unfold linCombCoeff
    rw [(ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_singleton_self _))),
      (ite_eq_right_of_eq_false _ _
        (eq_false (constTuple_notMem_primeBandSupport (p := 157) (by decide))))]
    ring
  have hcF1 : ∀ j : Fin 34, trialF34.coeff (singleCoordTuple 163 j) = -1 / 2 := fun j => by
    change linCombCoeff 1 (-1 / 2) {constTuple 34} (primeBandSupport 163)
      (fun _ => 1) (fun _ => 1) (singleCoordTuple 163 j) = -1 / 2
    unfold linCombCoeff
    have hnot : singleCoordTuple 163 j ∉ ({constTuple 34} : Finset (Fin 34 → ℕ)) := by
      rw [Finset.mem_singleton]
      exact Ne.symm (constTuple_ne_singleCoordTuple (p := 163) (by decide) j)
    have hin : singleCoordTuple 163 j ∈ primeBandSupport 163 :=
      Finset.mem_image_of_mem _ (Finset.mem_univ j)
    rw [(ite_eq_right_of_eq_false _ _ (eq_false hnot)),
      (ite_eq_left_of_eq_true _ _ (eq_true hin))]
    ring
  have hcU1 : ∀ j : Fin 34, trialU34.coeff (singleCoordTuple 157 j) = -1 := fun j => by
    change linCombCoeff 1 (-1) {constTuple 34} (primeBandSupport 157)
      (fun _ => 1) (fun _ => 1) (singleCoordTuple 157 j) = -1
    unfold linCombCoeff
    have hnot : singleCoordTuple 157 j ∉ ({constTuple 34} : Finset (Fin 34 → ℕ)) := by
      rw [Finset.mem_singleton]
      exact Ne.symm (constTuple_ne_singleCoordTuple (p := 157) (by decide) j)
    have hin : singleCoordTuple 157 j ∈ primeBandSupport 157 :=
      Finset.mem_image_of_mem _ (Finset.mem_univ j)
    rw [(ite_eq_right_of_eq_false _ _ (eq_false hnot)),
      (ite_eq_left_of_eq_true _ _ (eq_true hin))]
    ring
  have hped_const : primeErasedDensity 210 167 narrowTuple34Vec i₀ (constTuple 34) = 1 := by
    unfold primeErasedDensity
    have hne : (unitCrtResidues 210 167 narrowTuple34Vec i₀ (constTuple 34)).Nonempty := by
      refine ⟨167, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, rfl, fun _ => one_dvd _⟩, ?_⟩⟩
      · rw [Finset.mem_range, tupleLcm_constTuple]; decide
      · rw [tupleLcm_constTuple, mul_one]
        exact (admissible_wheel210_narrowTuple34Vec i₀).symm
    rw [(ite_eq_left_of_eq_true _ _ (eq_true hne)), tupleLcm_constTuple, mul_one, totient_210_eq]
    norm_num
  have hped_157 : ∀ j ∈ Finset.univ.erase i₀,
      primeErasedDensity 210 167 narrowTuple34Vec i₀ (singleCoordTuple 157 j) = 1 / 156 := by
    intro j hj
    have hji : j ≠ i₀ := (Finset.mem_erase.mp hj).1
    unfold primeErasedDensity
    rw [unitCrtResidues_eq_crtResidues_of_admissible_gt_diam 210 167 narrowTuple34Vec
      injective_narrowTuple34Vec narrowTuple34Vec_le_156 admissible_wheel210_narrowTuple34Vec i₀ _
      (by simp [singleCoordTuple, (Ne.symm hji)])
      (fun u _ p hp hdvd => by
        by_cases huj : u = j
        · subst huj
          simp only [singleCoordTuple, ↓reduceIte] at hdvd
          rcases (Nat.dvd_prime (by norm_num : Nat.Prime 157)).mp hdvd with rfl | rfl
          · exact absurd rfl hp.ne_one
          · decide
        · simp only [singleCoordTuple, huj, ↓reduceIte] at hdvd
          exact absurd hdvd hp.not_dvd_one)]
    rw [(ite_eq_left_of_eq_true _ _ (eq_true (crtResidues_210_167_157_nonempty j))),
      tupleLcm_singleCoordTuple, totient_210_eq, totient_210_mul_157]
    norm_num
  have hped_163 : ∀ j ∈ Finset.univ.erase i₀,
      primeErasedDensity 210 167 narrowTuple34Vec i₀ (singleCoordTuple 163 j) = 1 / 162 := by
    intro j hj
    have hji : j ≠ i₀ := (Finset.mem_erase.mp hj).1
    unfold primeErasedDensity
    rw [unitCrtResidues_eq_crtResidues_of_admissible_gt_diam 210 167 narrowTuple34Vec
      injective_narrowTuple34Vec narrowTuple34Vec_le_156 admissible_wheel210_narrowTuple34Vec i₀ _
      (by simp [singleCoordTuple, (Ne.symm hji)])
      (fun u _ p hp hdvd => by
        by_cases huj : u = j
        · subst huj
          simp only [singleCoordTuple, ↓reduceIte] at hdvd
          rcases (Nat.dvd_prime (by norm_num : Nat.Prime 163)).mp hdvd with rfl | rfl
          · exact absurd rfl hp.ne_one
          · decide
        · simp only [singleCoordTuple, huj, ↓reduceIte] at hdvd
          exact absurd hdvd hp.not_dvd_one)]
    rw [(ite_eq_left_of_eq_true _ _ (eq_true (crtResidues_210_167_163_nonempty j))),
      tupleLcm_singleCoordTuple, totient_210_eq, totient_210_mul_163]
    norm_num
  have hped_163_157 : ∀ j₁ ∈ Finset.univ.erase i₀, ∀ j₂ ∈ Finset.univ.erase i₀,
      primeErasedDensity 210 167 narrowTuple34Vec i₀
        (fun u => Nat.lcm (singleCoordTuple 163 j₁ u) (singleCoordTuple 157 j₂ u)) =
      1 / (156 * 162) := by
    intro j₁ hj₁ j₂ hj₂
    have hj₁i : j₁ ≠ i₀ := (Finset.mem_erase.mp hj₁).1
    have hj₂i : j₂ ≠ i₀ := (Finset.mem_erase.mp hj₂).1
    have hcomm : (fun u => Nat.lcm (singleCoordTuple 163 j₁ u) (singleCoordTuple 157 j₂ u)) =
        lcmTuple (singleCoordTuple 157 j₂) (singleCoordTuple 163 j₁) := by
      ext u; exact Nat.lcm_comm _ _
    rw [hcomm]
    unfold primeErasedDensity
    rw [unitCrtResidues_eq_crtResidues_of_admissible_gt_diam 210 167 narrowTuple34Vec
      injective_narrowTuple34Vec narrowTuple34Vec_le_156 admissible_wheel210_narrowTuple34Vec i₀ _
      (by simp [lcmTuple, singleCoordTuple, (Ne.symm hj₁i), (Ne.symm hj₂i)])
      (fun u _ p hp hdvd => by
        have hmul : p ∣ singleCoordTuple 157 j₂ u * singleCoordTuple 163 j₁ u :=
          dvd_trans hdvd (Nat.lcm_dvd_mul _ _)
        rcases hp.dvd_mul.mp hmul with h1 | h2
        · by_cases hu2 : u = j₂
          · subst hu2; simp only [singleCoordTuple, ↓reduceIte] at h1
            rcases (Nat.dvd_prime (by norm_num : Nat.Prime 157)).mp h1 with rfl | rfl
            · exact absurd rfl hp.ne_one
            · decide
          · simp only [singleCoordTuple, hu2, ↓reduceIte] at h1; exact absurd h1 hp.not_dvd_one
        · by_cases hu1 : u = j₁
          · subst hu1; simp only [singleCoordTuple, ↓reduceIte] at h2
            rcases (Nat.dvd_prime (by norm_num : Nat.Prime 163)).mp h2 with rfl | rfl
            · exact absurd rfl hp.ne_one
            · decide
          · simp only [singleCoordTuple, hu1, ↓reduceIte] at h2; exact absurd h2 hp.not_dvd_one)]
    rw [(ite_eq_left_of_eq_true _ _ (eq_true (crtResidues_210_167_157_163_nonempty j₂ j₁))),
      tupleLcm_lcm_157_163, totient_210_eq, totient_210_mul_157_163]
    norm_num
  have hped_157_157 : ∀ j₁ ∈ Finset.univ.erase i₀, ∀ j₂ ∈ Finset.univ.erase i₀,
      primeErasedDensity 210 167 narrowTuple34Vec i₀
        (fun u => Nat.lcm (singleCoordTuple 157 j₁ u) (singleCoordTuple 157 j₂ u)) =
      if j₁ = j₂ then (1 / 156 : ℝ) else 0 := by
    intro j₁ hj₁ j₂ hj₂
    by_cases hjj : j₁ = j₂
    · subst hjj
      rw [(ite_eq_left_of_eq_true _ _ (eq_true rfl))]
      have hself : (fun u => Nat.lcm (singleCoordTuple 157 j₁ u) (singleCoordTuple 157 j₁ u)) =
          singleCoordTuple 157 j₁ := by ext u; exact Nat.lcm_self _
      rw [hself]
      exact hped_157 j₁ hj₁
    · rw [(ite_eq_right_of_eq_false _ _ (eq_false hjj))]
      unfold primeErasedDensity
      have hemp : ¬ (unitCrtResidues 210 167 narrowTuple34Vec i₀
          (fun u => Nat.lcm (singleCoordTuple 157 j₁ u) (singleCoordTuple 157 j₂ u))).Nonempty := by
        rintro ⟨r, hr⟩
        have hrc := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2.2
        have hd1 : 157 ∣ r + narrowTuple34Vec j₁ := by
          have := hrc j₁; simp only [singleCoordTuple, ↓reduceIte] at this
          exact dvd_trans (Nat.dvd_lcm_left _ _) this
        have hd2 : 157 ∣ r + narrowTuple34Vec j₂ := by
          have := hrc j₂; simp only [singleCoordTuple, ↓reduceIte] at this
          exact dvd_trans (Nat.dvd_lcm_right _ _) this
        exact not_both_dvd_narrowTuple34Vec_of_gt_156 (by decide : 156 < 157) hjj hd1 hd2
      rw [(ite_eq_right_of_eq_false _ _ (eq_false hemp))]
  have hl00 : (fun u => Nat.lcm (constTuple 34 u) (constTuple 34 u)) = constTuple 34 := by
    ext u; simp [constTuple]
  have hl01 : ∀ j, (fun u => Nat.lcm (constTuple 34 u) (singleCoordTuple 157 j u)) =
      singleCoordTuple 157 j := fun j => by ext u; simp [constTuple]
  have hl10_163 : ∀ j, (fun u => Nat.lcm (singleCoordTuple 163 j u) (constTuple 34 u)) =
      singleCoordTuple 163 j := fun j => by ext u; simp [constTuple]
  have hl10_157 : ∀ j, (fun u => Nat.lcm (singleCoordTuple 157 j u) (constTuple 34 u)) =
      singleCoordTuple 157 j := fun j => by ext u; simp [constTuple]
  have hFU : primeErasedBilinearForm 210 167 narrowTuple34Vec i₀
      trialF34.supp trialU34.supp trialF34.coeff trialU34.coeff =
      1 - 33 / 156 - (1 / 2) * (33 / 162) + (1 / 2) * (1089 / (156 * 162)) := by
    unfold primeErasedBilinearForm
    rw [heF, heU, Finset.sum_union hdisj163, Finset.sum_singleton,
      Finset.sum_union hdisj157, Finset.sum_singleton]
    dsimp [S163, S157]
    rw [Finset.sum_image (fun a _ b _ hab => singleCoordTuple_injective (by decide) hab),
      Finset.sum_image (fun a _ b _ hab => singleCoordTuple_injective (by decide) hab)]
    simp_rw [hcF0, hcU0, hcF1, hcU1, hl00, hl01, hped_const]
    have hs1 : (∑ j ∈ Finset.univ.erase i₀,
        (1 : ℝ) * (-1) * primeErasedDensity 210 167 narrowTuple34Vec i₀ (singleCoordTuple 157 j)) =
        -(33 / 156) := by
      calc
        _ = ∑ _j ∈ Finset.univ.erase i₀, (-1 / 156 : ℝ) :=
            Finset.sum_congr rfl fun j hj => by rw [hped_157 j hj]; ring
        _ = -(33 / 156) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
              Finset.card_univ, Fintype.card_fin]
            norm_num
    have hs2 : (∑ j₁ ∈ Finset.univ.erase i₀,
        ∑ d₂ ∈ ({constTuple 34} : Finset (Fin 34 → ℕ)) ∪ S157,
          (-1 / 2 : ℝ) * trialU34.coeff d₂ *
            primeErasedDensity 210 167 narrowTuple34Vec i₀
              (fun u => Nat.lcm (singleCoordTuple 163 j₁ u) (d₂ u))) =
        -(1 / 2) * (33 / 162) + (1 / 2) * (1089 / (156 * 162)) := by
      calc
        _ = ∑ _j₁ ∈ Finset.univ.erase i₀,
              ((-1 / 2 : ℝ) * (1 / 162) + 33 * ((1 / 2 : ℝ) * (1 / (156 * 162)))) := by
            refine Finset.sum_congr rfl fun j₁ hj₁ => ?_
            rw [Finset.sum_union hdisj157, Finset.sum_singleton]
            dsimp [S157]
            rw [Finset.sum_image (fun a _ b _ hab => singleCoordTuple_injective (by decide) hab),
              hcU0, hl10_163, hped_163 j₁ hj₁]
            simp_rw [hcU1]
            have hsub2 : (∑ j₂ ∈ Finset.univ.erase i₀,
                (-1 / 2 : ℝ) * (-1) *
                  primeErasedDensity 210 167 narrowTuple34Vec i₀
                    (fun u => Nat.lcm (singleCoordTuple 163 j₁ u) (singleCoordTuple 157 j₂ u))) =
                33 * ((1 / 2 : ℝ) * (1 / (156 * 162))) := by
              calc
                _ = ∑ _j₂ ∈ Finset.univ.erase i₀, ((1 / 2 : ℝ) * (1 / (156 * 162))) :=
                    Finset.sum_congr rfl fun j₂ hj₂ => by rw [hped_163_157 j₁ hj₁ j₂ hj₂]; ring
                _ = _ := by
                    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
                      Finset.card_univ, Fintype.card_fin]
                    norm_num
            rw [hsub2]; ring
        _ = _ := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
              Finset.card_univ, Fintype.card_fin]
            norm_num
    dsimp [S157] at hs2
    rw [hs1, hs2]; ring
  have hUU : primeErasedBilinearForm 210 167 narrowTuple34Vec i₀
      trialU34.supp trialU34.supp trialU34.coeff trialU34.coeff = 1 - 33 / 156 := by
    unfold primeErasedBilinearForm
    rw [heU, Finset.sum_union hdisj157, Finset.sum_singleton,
      Finset.sum_union hdisj157, Finset.sum_singleton]
    dsimp [S157]
    rw [Finset.sum_image (fun a _ b _ hab => singleCoordTuple_injective (by decide) hab),
      Finset.sum_image (fun a _ b _ hab => singleCoordTuple_injective (by decide) hab)]
    simp_rw [hcU0, hcU1, hl00, hl01, hped_const]
    have hs1 : (∑ j ∈ Finset.univ.erase i₀,
        (1 : ℝ) * (-1) * primeErasedDensity 210 167 narrowTuple34Vec i₀ (singleCoordTuple 157 j)) =
        -(33 / 156) := by
      calc
        _ = ∑ _j ∈ Finset.univ.erase i₀, (-1 / 156 : ℝ) :=
            Finset.sum_congr rfl fun j hj => by rw [hped_157 j hj]; ring
        _ = -(33 / 156) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
              Finset.card_univ, Fintype.card_fin]
            norm_num
    have hs2 : (∑ j₁ ∈ Finset.univ.erase i₀,
        ∑ d₂ ∈ ({constTuple 34} : Finset (Fin 34 → ℕ)) ∪ S157,
          (-1 : ℝ) * trialU34.coeff d₂ *
            primeErasedDensity 210 167 narrowTuple34Vec i₀
              (fun u => Nat.lcm (singleCoordTuple 157 j₁ u) (d₂ u))) = 0 := by
      refine Finset.sum_eq_zero fun j₁ hj₁ => ?_
      rw [Finset.sum_union hdisj157, Finset.sum_singleton]
      dsimp [S157]
      rw [Finset.sum_image (fun a _ b _ hab => singleCoordTuple_injective (by decide) hab),
        hcU0, hl10_157, hped_157 j₁ hj₁]
      simp_rw [hcU1]
      have hdiag : (∑ j₂ ∈ Finset.univ.erase i₀,
          (-1 : ℝ) * (-1) *
            primeErasedDensity 210 167 narrowTuple34Vec i₀
              (fun u => Nat.lcm (singleCoordTuple 157 j₁ u) (singleCoordTuple 157 j₂ u))) =
          1 / 156 := by
        rw [Finset.sum_eq_single j₁]
        · rw [hped_157_157 j₁ hj₁ j₁ hj₁]; simp
        · intro j₂ hj₂ hne
          rw [hped_157_157 j₁ hj₁ j₂ hj₂]
          simp [(Ne.symm hne)]
        · intro hnot; exact absurd hj₁ hnot
      rw [hdiag]; ring
    dsimp [S157] at hs2
    rw [hs1, hs2]; ring
  rw [hFU, hUU]
  norm_num

end TruthMines.TwinPrimeParityBarrier
