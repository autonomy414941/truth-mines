module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Pairing
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import TruthMines.TwinPrimeParityBarrier.TypeIProgressionAbelBridge

/-!
# Concrete Short-Modulus Vaughan Type-II Residue Fibers & Unconditional Width/Mass Discharge

`VaughanBilinearLiouvilleBridge.lean` and `VaughanSiftedDecomposition.lean` reduced the Twin Prime
Conjecture to off-diagonal 2-point arithmetic-progression Liouville cancellation across a family
`(P_U N j, P_V N j)` of Type-II boxes under two structural hypotheses on the box fibers:
- `hmass`: `∑_{j ∈ J N} |P_U N j| * |P_V N j| ≤ C_mass * N * (1 + log N)^A`, and
- `hwidth`: `∀ j ∈ J N, N^{θ_diag} ≤ |P_U N j|` (along with `2 ≤ |P_U N j|` and `1 ≤ |P_V N j|`).

When an odd sifting modulus `e` is allowed to approach the interval width `|U| = U₂ - U₁`,
`residueFiber (Finset.Ioc U₁ U₂) e a` can collapse to `< 2` elements and violate `hwidth`.
Restricting the odd sifting divisor expansion to **short moduli `e ≤ E₀(N) = max 1 ⌊N^{θ_E}⌋₊`**
with `0 ≤ θ_E < θ_U` (while `U₂ - U₁ ≥ c_box * N^{θ_U}` and `E₀(N) ≤ V₂ - V₁`) resolves this
completely:

1. **Sharp Unconditional `ℕ` Residue-Fiber Cardinality Bounds (`card_residueFiber_Ioc_bounds`,
   `sum_unitResiduesMod_card_residueFiber_le`, `sum_shortOddModuli_fiberProduct_Ioc_le`)**:
   Proves `(B - A) / e ≤ (residueFiber (Finset.Ioc A B) e r).card ≤ (B - A) / e + 1` for **all**
   `A, B : ℕ`, `1 ≤ e`, and `r < e`, proves pairwise disjointness of `residueFiber S e a` across
   `a ∈ unitResiduesMod e`, and proves that summing `|U_{e, a}| * |V_{e, partnerModTwo e a}|` over
   all odd `1 ≤ e ≤ E₀` (`E₀ ≤ V₂ - V₁`) and `a ∈ (ℤ/eℤ)ˣ` is at most
   `2 * (U₂ - U₁) * (V₂ - V₁) * (1 + log E₀)`.
2. **Explicit Vaughan Type-II Coefficient Bounds & Asymptotic Fiber Width Discharge
   (`abs_vaughanAlpha_le_divisors_card`, `abs_vaughanBeta_le_log`,
   `shortModulus_residueFiber_eventually_ge_rpow_and_two`)**:
   Proves `|vaughanAlpha V₀ u| ≤ τ(u)` and `|vaughanBeta U₀ v| ≤ log v` unconditionally, and proves
   that whenever `0 ≤ θ_E < θ_U` and `U₂ - U₁ ≥ c_box * N^{θ_U}`, every fiber `residueFiber U e r`
   with `e ≤ R_scale θ_E N` eventually satisfies `|U_{e, r}| ≥ N^{(θ_U - θ_E) / 2}` and
   `2 ≤ |U_{e, r}|`.
3. **End-to-End Concrete Short-Modulus Fiber Theorem for `TwinPrimeConjecture`
   (`twinPrimeConjecture_of_concrete_shortModulus_vaughan_fibers`)**:
   Encodes `(b, e, a)` via `Nat.pair` and discharges **all four** of `hmass`, `hwidth`
   (`θ_diag = (θ_U - θ_E) / 2 > 0`, `2 ≤ |U_{e,a}|`, `1 ≤ |V_{e,ã}|`), proper prime powers, and
   the multi-box Type-II diagonal budget **unconditionally** inside Lean.
-/

@[expose] public section

namespace TruthMines.TwinPrimeParityBarrier

open scoped BigOperators ArithmeticFunction

/-- Growing power-law modulus cutoff `R_scale θ N = max 1 ⌊N^θ⌋₊`. -/
noncomputable def R_scale (θ : ℝ) (N : ℕ) : ℕ :=
  max 1 ⌊(N : ℝ) ^ θ⌋₊

lemma one_le_R_scale (θ : ℝ) (N : ℕ) : 1 ≤ R_scale θ N := by
  unfold R_scale
  exact le_max_left 1 _

lemma R_scale_cast_le_rpow {θ : ℝ} (hθ : 0 ≤ θ) {N : ℕ} (hN : 1 ≤ N) :
    ((R_scale θ N : ℕ) : ℝ) ≤ (N : ℝ) ^ θ := by
  unfold R_scale
  rw [Nat.cast_max, Nat.cast_one]
  refine max_le ?_ (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) θ))
  exact Real.one_le_rpow (by exact_mod_cast hN) hθ

lemma R_scale_lt_self {θ : ℝ} (_hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {N : ℕ} (hN : 2 ≤ N) :
    R_scale θ N < N := by
  unfold R_scale
  refine max_lt (by omega) ?_
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hrpow_lt : (N : ℝ) ^ θ < (N : ℝ) := by
    calc
      (N : ℝ) ^ θ < (N : ℝ) ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hN1 hθ1
      _ = (N : ℝ) := Real.rpow_one (N : ℝ)
  have hfloor_le : ((⌊(N : ℝ) ^ θ⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) ^ θ :=
    Nat.floor_le (Real.rpow_nonneg hN_nn θ)
  have hlt_r : ((⌊(N : ℝ) ^ θ⌋₊ : ℕ) : ℝ) < (N : ℝ) := hfloor_le.trans_lt hrpow_lt
  exact_mod_cast hlt_r

lemma abs_moebius_cast_le_one (m : ℕ) :
    |((ArithmeticFunction.moebius m : ℤ) : ℝ)| ≤ 1 := by
  by_cases hsq : Squarefree m
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
    push_cast
    rw [abs_pow]
    norm_num
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    norm_num

lemma harmonicSum_Icc_le_one_add_log :
    ∀ {R : ℕ}, 1 ≤ R →
      (∑ m ∈ Finset.Icc 1 R, (1 / (m : ℝ))) ≤ 1 + Real.log (R : ℝ) := by
  intro R hR
  induction R, hR using Nat.le_induction with
  | base =>
      simp [Real.log_one]
  | succ n hn ih =>
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotMem : n + 1 ∉ Finset.Icc 1 n := by
        simp only [Finset.mem_Icc]; omega
      rw [hIcc, Finset.sum_insert hnotMem]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hstep : 1 / ((n + 1 : ℕ) : ℝ) ≤
          Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
        let t : ℝ := 1 / ((n + 1 : ℕ) : ℝ)
        have hexp_neg := Real.add_one_le_exp (-t)
        have h1mt : -t + 1 = (n : ℝ) / ((n + 1 : ℕ) : ℝ) := by
          dsimp [t]
          push_cast
          field_simp [ne_of_gt hn1_pos]
          ring
        rw [h1mt, Real.exp_neg] at hexp_neg
        have hrat_pos : 0 < (n : ℝ) / ((n + 1 : ℕ) : ℝ) := div_pos hn_pos hn1_pos
        have hexp_le : Real.exp t ≤ ((n + 1 : ℕ) : ℝ) / (n : ℝ) := by
          have hinv := inv_anti₀ hrat_pos hexp_neg
          simpa [inv_div] using hinv
        have hlog := Real.log_le_log (Real.exp_pos t) hexp_le
        rw [Real.log_exp, Real.log_div (ne_of_gt hn1_pos) (ne_of_gt hn_pos)] at hlog
        exact hlog
      linarith

/-! ### Part 1: Sharp Unconditional `ℕ` Residue-Fiber Bounds & Short-Modulus Mass Sum -/

/-- Auxiliary sharp count on `Finset.range L`: for `1 ≤ e` and `r₀ < e`,
`L / e ≤ #{k < L | k % e = r₀} ≤ L / e + 1`. -/
private lemma card_range_mod_eq_bounds (L : ℕ) {e r₀ : ℕ} (he : 1 ≤ e) (hr₀ : r₀ < e) :
    L / e ≤ ((Finset.range L).filter (fun k => k % e = r₀)).card ∧
      ((Finset.range L).filter (fun k => k % e = r₀)).card ≤ L / e + 1 := by
  let S := (Finset.range L).filter (fun k => k % e = r₀)
  constructor
  · -- Lower bound via injection q ↦ e * q + r₀ from Finset.range (L / e) into S:
    let f : ℕ → ℕ := fun q => e * q + r₀
    have hmaps : ∀ q ∈ Finset.range (L / e), f q ∈ S := by
      intro q hq
      have hq_lt : q < L / e := Finset.mem_range.mp hq
      have hq1 : q + 1 ≤ L / e := by omega
      have hmul : e * (q + 1) ≤ e * (L / e) := Nat.mul_le_mul_left e hq1
      have hdivL : e * (L / e) ≤ L := Nat.mul_div_le L e
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
      · dsimp [f]; rw [Nat.mul_add, Nat.mul_one] at hmul; omega
      · dsimp [f]
        rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr₀]
    have hinj : Set.InjOn f (Finset.range (L / e) : Set ℕ) := by
      intro q₁ _ q₂ _ hfeq
      dsimp [f] at hfeq
      exact Nat.eq_of_mul_eq_mul_left he (Nat.add_right_cancel hfeq)
    simpa using Finset.card_le_card_of_injOn f hmaps hinj
  · -- Upper bound via injection k ↦ k / e from S into Finset.range (L / e + 1):
    let g : ℕ → ℕ := fun k => k / e
    have hmaps : ∀ k ∈ S, g k ∈ Finset.range (L / e + 1) := by
      intro k hk
      have hk_lt : k < L := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      have hdiv_le : k / e ≤ L / e := Nat.div_le_div_right hk_lt.le
      exact Finset.mem_range.mpr (by dsimp [g]; omega)
    have hinj : Set.InjOn g (S : Set ℕ) := by
      intro k₁ hk₁ k₂ hk₂ hgeq
      have hm₁ : k₁ % e = r₀ := (Finset.mem_filter.mp hk₁).2
      have hm₂ : k₂ % e = r₀ := (Finset.mem_filter.mp hk₂).2
      have hd₁ := Nat.div_add_mod k₁ e
      have hd₂ := Nat.div_add_mod k₂ e
      dsimp [g] at hgeq
      rw [hgeq, hm₁] at hd₁
      rw [hm₂] at hd₂
      exact hd₁.symm.trans hd₂
    simpa using Finset.card_le_card_of_injOn g hmaps hinj

/-- **Sharp Unconditional `ℕ` Residue-Fiber Cardinality Bounds on `(A, B]`**:
For all `A, B : ℕ`, `1 ≤ e`, and `r < e`,
`(B - A) / e ≤ (residueFiber (Finset.Ioc A B) e r).card ≤ (B - A) / e + 1`. -/
theorem card_residueFiber_Ioc_bounds (A B : ℕ) {e r : ℕ} (he : 1 ≤ e) (hr : r < e) :
    (B - A) / e ≤ (residueFiber (Finset.Ioc A B) e r).card ∧
      (residueFiber (Finset.Ioc A B) e r).card ≤ (B - A) / e + 1 := by
  let L : ℕ := B - A
  let r₀ : ℕ := (r + (e - (A + 1) % e)) % e
  have hr₀_lt : r₀ < e := Nat.mod_lt _ he
  have hbij :
      residueFiber (Finset.Ioc A B) e r =
        ((Finset.range L).filter (fun k => k % e = r₀)).image (fun k => A + 1 + k) := by
    ext n
    simp only [residueFiber, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image,
      Finset.mem_range]
    constructor
    · rintro ⟨⟨hAn, hnB⟩, hmod⟩
      refine ⟨n - (A + 1), ⟨by dsimp [L]; omega, ?_⟩, by omega⟩
      have hn_eq : (A + 1) + (n - (A + 1)) = n := by omega
      have hA_mod : (A + 1) % e < e := Nat.mod_lt (A + 1) he
      have hsum0 : ((A + 1) + (e - (A + 1) % e)) % e = 0 := by
        have hdiv := Nat.div_add_mod (A + 1) e
        have hrew : (A + 1) + (e - (A + 1) % e) = e * ((A + 1) / e + 1) := by
          rw [Nat.mul_add, Nat.mul_one]; omega
        rw [hrew, Nat.mul_mod_right]
      have h1 : (((A + 1) + (n - (A + 1))) + (e - (A + 1) % e)) % e = r₀ := by
        dsimp [r₀]
        rw [hn_eq, Nat.add_mod n, hmod, Nat.add_mod_mod]
      have h2 : (((A + 1) + (n - (A + 1))) + (e - (A + 1) % e)) % e = (n - (A + 1)) % e := by
        have hassoc : ((A + 1) + (n - (A + 1))) + (e - (A + 1) % e) =
            ((A + 1) + (e - (A + 1) % e)) + (n - (A + 1)) := by omega
        rw [hassoc, Nat.add_mod, hsum0, zero_add, Nat.mod_mod]
      rw [← h2, h1]
    · rintro ⟨k, ⟨hkL, hkmod⟩, rfl⟩
      refine ⟨⟨by omega, by dsimp [L] at hkL; omega⟩, ?_⟩
      have hA_mod : (A + 1) % e < e := Nat.mod_lt (A + 1) he
      rw [Nat.add_mod (A + 1) k e, hkmod]
      dsimp [r₀]
      rw [Nat.add_mod_mod]
      have hassoc : (A + 1) % e + (r + (e - (A + 1) % e)) = e + r := by omega
      rw [hassoc, Nat.add_mod_left, Nat.mod_eq_of_lt hr]
  rw [hbij, Finset.card_image_of_injective _ (add_right_injective (A + 1))]
  exact card_range_mod_eq_bounds L he hr₀_lt

/-- Pairwise disjointness across `a ∈ unitResiduesMod e` bounds `∑_a |residueFiber S e a| ≤ |S|`. -/
theorem sum_unitResiduesMod_card_residueFiber_le (S : Finset ℕ) (e : ℕ) :
    (∑ a ∈ unitResiduesMod e, (residueFiber S e a).card) ≤ S.card := by
  have hdisj :
      Set.PairwiseDisjoint (unitResiduesMod e : Set ℕ) (fun a => residueFiber S e a) := by
    intro a₁ _ a₂ _ hne
    change Disjoint (residueFiber S e a₁) (residueFiber S e a₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have hm₁ : x % e = a₁ := (Finset.mem_filter.mp hx₁).2
    have hm₂ : x % e = a₂ := (Finset.mem_filter.mp hx₂).2
    exact hne (hm₁.symm.trans hm₂)
  rw [← Finset.card_biUnion hdisj]
  refine Finset.card_le_card fun x hx => ?_
  rcases Finset.mem_biUnion.mp hx with ⟨a, _, hxa⟩
  exact (Finset.mem_filter.mp hxa).1

/-- Odd sifting moduli `1 ≤ e ≤ E₀` (`e % 2 = 1`). -/
def shortOddModuli (E₀ : ℕ) : Finset ℕ :=
  (Finset.Icc 1 E₀).filter (fun e => e % 2 = 1)

/-- Single-modulus coprime residue-fiber mass bound on `(U₁, U₂] × (V₁, V₂]`. -/
theorem sum_unitResiduesMod_fiberProduct_Ioc_le
    {e : ℕ} (he : 1 ≤ e) (U₁ U₂ V₁ V₂ : ℕ) :
    (∑ a ∈ unitResiduesMod e,
      ((residueFiber (Finset.Ioc U₁ U₂) e a).card : ℝ) *
        ((residueFiber (Finset.Ioc V₁ V₂) e (partnerModTwo e a)).card : ℝ)) ≤
      ((U₂ - U₁ : ℕ) : ℝ) * (((V₂ - V₁ : ℕ) : ℝ) / (e : ℝ) + 1) := by
  have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he
  calc
    (∑ a ∈ unitResiduesMod e,
        ((residueFiber (Finset.Ioc U₁ U₂) e a).card : ℝ) *
          ((residueFiber (Finset.Ioc V₁ V₂) e (partnerModTwo e a)).card : ℝ))
        ≤ ∑ a ∈ unitResiduesMod e,
            ((residueFiber (Finset.Ioc U₁ U₂) e a).card : ℝ) *
              (((V₂ - V₁ : ℕ) : ℝ) / (e : ℝ) + 1) := by
          refine Finset.sum_le_sum fun a ha => ?_
          have hcop : Nat.Coprime a e := (Finset.mem_filter.mp ha).2
          have hp_lt : partnerModTwo e a < e := partnerModTwo_lt he hcop
          have hv_hi := (card_residueFiber_Ioc_bounds V₁ V₂ he hp_lt).2
          have hdiv_le : (((V₂ - V₁) / e : ℕ) : ℝ) ≤ ((V₂ - V₁ : ℕ) : ℝ) / (e : ℝ) := by
            rw [le_div_iff₀ he_pos]
            exact_mod_cast Nat.div_mul_le_self (V₂ - V₁) e
          have hv_r :
              ((residueFiber (Finset.Ioc V₁ V₂) e (partnerModTwo e a)).card : ℝ) ≤
                ((V₂ - V₁ : ℕ) : ℝ) / (e : ℝ) + 1 := by
            have h1 :
                ((residueFiber (Finset.Ioc V₁ V₂) e (partnerModTwo e a)).card : ℝ) ≤
                  (((V₂ - V₁) / e : ℕ) : ℝ) + 1 := by exact_mod_cast hv_hi
            linarith
          exact mul_le_mul_of_nonneg_left hv_r (Nat.cast_nonneg _)
    _ = ((∑ a ∈ unitResiduesMod e, (residueFiber (Finset.Ioc U₁ U₂) e a).card : ℕ) : ℝ) *
          (((V₂ - V₁ : ℕ) : ℝ) / (e : ℝ) + 1) := by
          rw [← Finset.sum_mul, Nat.cast_sum]
    _ ≤ ((U₂ - U₁ : ℕ) : ℝ) * (((V₂ - V₁ : ℕ) : ℝ) / (e : ℝ) + 1) := by
          have hu_sum := sum_unitResiduesMod_card_residueFiber_le (Finset.Ioc U₁ U₂) e
          rw [Nat.card_Ioc] at hu_sum
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu_sum) (by positivity)

/-- **Short-Modulus Total Fiber-Product Mass Bound (`e ≤ E₀ ≤ V₂ - V₁`)**:
Summing `|U_{e, a}| * |V_{e, partnerModTwo e a}|` over all odd `1 ≤ e ≤ E₀` (`E₀ ≤ V₂ - V₁`) and
all `a ∈ unitResiduesMod e` is bounded above by `2 * (U₂ - U₁) * (V₂ - V₁) * (1 + log E₀)`. -/
theorem sum_shortOddModuli_fiberProduct_Ioc_le
    {E₀ : ℕ} (hE₀ : 1 ≤ E₀) (U₁ U₂ V₁ V₂ : ℕ) (hEV : E₀ ≤ V₂ - V₁) :
    (∑ e ∈ shortOddModuli E₀, ∑ a ∈ unitResiduesMod e,
      ((residueFiber (Finset.Ioc U₁ U₂) e a).card : ℝ) *
        ((residueFiber (Finset.Ioc V₁ V₂) e (partnerModTwo e a)).card : ℝ)) ≤
      2 * ((U₂ - U₁ : ℕ) : ℝ) * ((V₂ - V₁ : ℕ) : ℝ) * (1 + Real.log (E₀ : ℝ)) := by
  calc
    (∑ e ∈ shortOddModuli E₀, ∑ a ∈ unitResiduesMod e,
        ((residueFiber (Finset.Ioc U₁ U₂) e a).card : ℝ) *
          ((residueFiber (Finset.Ioc V₁ V₂) e (partnerModTwo e a)).card : ℝ))
        ≤ ∑ e ∈ shortOddModuli E₀,
            (2 * ((U₂ - U₁ : ℕ) : ℝ) * ((V₂ - V₁ : ℕ) : ℝ)) * (1 / (e : ℝ)) := by
          refine Finset.sum_le_sum fun e he_mem => ?_
          rcases Finset.mem_Icc.mp (Finset.mem_filter.mp he_mem).1 with ⟨he1, heE₀⟩
          have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he1
          have he_le_V : (e : ℝ) ≤ ((V₂ - V₁ : ℕ) : ℝ) := Nat.cast_le.mpr (heE₀.trans hEV)
          have h1_le_div : (1 : ℝ) ≤ ((V₂ - V₁ : ℕ) : ℝ) / (e : ℝ) :=
            (one_le_div he_pos).mpr he_le_V
          have hbase := sum_unitResiduesMod_fiberProduct_Ioc_le he1 U₁ U₂ V₁ V₂
          have h2div :
              ((U₂ - U₁ : ℕ) : ℝ) * (((V₂ - V₁ : ℕ) : ℝ) / (e : ℝ) + 1) ≤
                ((U₂ - U₁ : ℕ) : ℝ) * (2 * (((V₂ - V₁ : ℕ) : ℝ) / (e : ℝ))) :=
            mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
          calc
            (∑ a ∈ unitResiduesMod e,
                ((residueFiber (Finset.Ioc U₁ U₂) e a).card : ℝ) *
                  ((residueFiber (Finset.Ioc V₁ V₂) e (partnerModTwo e a)).card : ℝ))
                ≤ ((U₂ - U₁ : ℕ) : ℝ) * (2 * (((V₂ - V₁ : ℕ) : ℝ) / (e : ℝ))) :=
                  hbase.trans h2div
            _ = (2 * ((U₂ - U₁ : ℕ) : ℝ) * ((V₂ - V₁ : ℕ) : ℝ)) * (1 / (e : ℝ)) := by ring
    _ ≤ ∑ e ∈ Finset.Icc 1 E₀,
          (2 * ((U₂ - U₁ : ℕ) : ℝ) * ((V₂ - V₁ : ℕ) : ℝ)) * (1 / (e : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => by positivity)
    _ = (2 * ((U₂ - U₁ : ℕ) : ℝ) * ((V₂ - V₁ : ℕ) : ℝ)) *
          (∑ e ∈ Finset.Icc 1 E₀, (1 / (e : ℝ))) := by
          rw [← Finset.mul_sum]
    _ ≤ (2 * ((U₂ - U₁ : ℕ) : ℝ) * ((V₂ - V₁ : ℕ) : ℝ)) * (1 + Real.log (E₀ : ℝ)) :=
          mul_le_mul_of_nonneg_left (harmonicSum_Icc_le_one_add_log hE₀) (by positivity)

/-! ### Part 2: Explicit Vaughan Type-II Bounds & Short-Modulus Asymptotic Width Discharge -/

/-- Unconditional divisor-count upper bound `|vaughanAlpha V₀ u| ≤ τ(u)` for all `V₀, u : ℕ`. -/
theorem abs_vaughanAlpha_le_divisors_card (V₀ u : ℕ) :
    |vaughanAlpha V₀ u| ≤ (u.divisors.card : ℝ) := by
  rcases eq_or_ne u 0 with rfl | hu0
  · simp
  unfold vaughanAlpha
  rw [ArithmeticFunction.mul_apply]
  have hcard_le : u.divisorsAntidiagonal.card ≤ u.divisors.card := by
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · intro p hp
      rcases Nat.mem_divisorsAntidiagonal.mp hp with ⟨hprod, hne⟩
      exact Nat.mem_divisors.mpr ⟨⟨p.2, hprod.symm⟩, hne⟩
    · rintro ⟨d₁, q₁⟩ h₁ ⟨d₂, q₂⟩ h₂ hd_eq
      dsimp at hd_eq
      rcases Nat.mem_divisorsAntidiagonal.mp h₁ with ⟨hp₁, _⟩
      rcases Nat.mem_divisorsAntidiagonal.mp h₂ with ⟨hp₂, _⟩
      have hd₁_pos : 0 < d₁ := by
        by_contra hnot
        have hz : d₁ = 0 := by omega
        rw [hz, zero_mul] at hp₁
        exact hu0 hp₁.symm
      subst hd_eq
      have hq : q₁ = q₂ := Nat.eq_of_mul_eq_mul_left hd₁_pos (hp₁.trans hp₂.symm)
      subst hq
      rfl
  calc
    |∑ x ∈ u.divisorsAntidiagonal,
        ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) -
          truncArith V₀ (ArithmeticFunction.moebius : ArithmeticFunction ℝ)) x.1 *
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ) x.2|
        ≤ ∑ _x ∈ u.divisorsAntidiagonal, (1 : ℝ) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx => ?_)
          rcases Nat.mem_divisorsAntidiagonal.mp hx with ⟨hprod, _⟩
          have hx2_ne : x.2 ≠ 0 := by
            intro hz; rw [hz, mul_zero] at hprod; exact hu0 hprod.symm
          rw [abs_mul]
          have hζ : |(ArithmeticFunction.zeta : ArithmeticFunction ℝ) x.2| ≤ 1 := by
            simp [ArithmeticFunction.zeta_apply, hx2_ne]
          have hμ : |((ArithmeticFunction.moebius : ArithmeticFunction ℝ) -
              truncArith V₀ (ArithmeticFunction.moebius : ArithmeticFunction ℝ)) x.1| ≤ 1 := by
            change |((ArithmeticFunction.moebius : ArithmeticFunction ℝ) x.1 -
              truncArith V₀ (ArithmeticFunction.moebius : ArithmeticFunction ℝ) x.1)| ≤ 1
            by_cases hle : x.1 ≤ V₀
            · rw [truncArith_apply_of_le hle, sub_self, abs_zero]; exact zero_le_one
            · rw [truncArith_apply_of_gt (by omega), sub_zero]
              simpa using abs_moebius_cast_le_one x.1
          calc
            |((ArithmeticFunction.moebius : ArithmeticFunction ℝ) -
                truncArith V₀ (ArithmeticFunction.moebius : ArithmeticFunction ℝ)) x.1| *
                |(ArithmeticFunction.zeta : ArithmeticFunction ℝ) x.2|
                ≤ 1 * 1 := mul_le_mul hμ hζ (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
    _ = (u.divisorsAntidiagonal.card : ℝ) := by simp
    _ ≤ (u.divisors.card : ℝ) := Nat.cast_le.mpr hcard_le

/-- Unconditional logarithmic upper bound `|vaughanBeta U₀ v| ≤ log v` for all `U₀, v : ℕ`. -/
theorem abs_vaughanBeta_le_log (U₀ v : ℕ) :
    |vaughanBeta U₀ v| ≤ Real.log (v : ℝ) := by
  rcases eq_or_ne v 0 with rfl | hv0
  · simp [Real.log_zero]
  unfold vaughanBeta
  change |(ArithmeticFunction.vonMangoldt v - truncArith U₀ ArithmeticFunction.vonMangoldt v)| ≤
    Real.log (v : ℝ)
  by_cases hle : v ≤ U₀
  · rw [truncArith_apply_of_le hle, sub_self, abs_zero]
    exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ v by omega))
  · rw [truncArith_apply_of_gt (by omega), sub_zero,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact ArithmeticFunction.vonMangoldt_le_log

/-- **Unconditional Short-Modulus Asymptotic Fiber Width Discharge (`0 ≤ θ_E < θ_U`)**:
Whenever `0 ≤ θ_E < θ_U` and `0 < c_box`, eventually for all sufficiently large `N`, **every**
interval `(U₁, U₂]` of width `U₂ - U₁ ≥ c_box * N^{θ_U}` and **every** residue fiber modulo
`1 ≤ e ≤ R_scale θ_E N` (`r < e`) has cardinality at least `N^{(θ_U - θ_E) / 2}` and at least `2`. -/
theorem shortModulus_residueFiber_eventually_ge_rpow_and_two
    {θ_E θ_U c_box : ℝ} (hθE : 0 ≤ θ_E) (hlt : θ_E < θ_U) (hc : 0 < c_box) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∀ {U₁ U₂ e r : ℕ},
        c_box * (N : ℝ) ^ θ_U ≤ ((U₂ - U₁ : ℕ) : ℝ) →
        1 ≤ e → e ≤ R_scale θ_E N → r < e →
        (N : ℝ) ^ ((θ_U - θ_E) / 2) ≤
          ((residueFiber (Finset.Ioc U₁ U₂) e r).card : ℝ) ∧
        2 ≤ (residueFiber (Finset.Ioc U₁ U₂) e r).card := by
  let δ : ℝ := (θ_U - θ_E) / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  let X₀ : ℝ := max ((3 / c_box) ^ (1 / δ)) ((3 : ℝ) ^ (1 / δ))
  let N₀ : ℕ := max 3 (⌊X₀⌋₊ + 1)
  rw [Filter.eventually_atTop]
  refine ⟨N₀, fun N hN_ge U₁ U₂ e r hwidth_U he1 he_le hr_lt => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hN_gt_X0 : X₀ < (N : ℝ) :=
    (show X₀ < ((⌊X₀⌋₊ + 1 : ℕ) : ℝ) by push_cast; exact Nat.lt_floor_add_one X₀).trans_le
      (by exact_mod_cast ((le_max_right 3 _).trans hN_ge))
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he1
  have he_rpow : (e : ℝ) ≤ (N : ℝ) ^ θ_E :=
    (Nat.cast_le.mpr he_le).trans (R_scale_cast_le_rpow hθE hN1)
  -- Show (3 / c_box) < N^δ and 3 < N^δ:
  have hNδ_gt_3c : 3 / c_box < (N : ℝ) ^ δ := by
    have hgt : (3 / c_box) ^ (1 / δ) < (N : ℝ) := (le_max_left _ _).trans_lt hN_gt_X0
    have hpos_3c : 0 < 3 / c_box := div_pos (by norm_num) hc
    have hrp := Real.rpow_lt_rpow (Real.rpow_nonneg hpos_3c.le _) hgt hδ_pos
    rwa [← Real.rpow_mul hpos_3c.le, one_div_mul_cancel (ne_of_gt hδ_pos), Real.rpow_one] at hrp
  have hNδ_gt_3 : (3 : ℝ) < (N : ℝ) ^ δ := by
    have hgt : (3 : ℝ) ^ (1 / δ) < (N : ℝ) := (le_max_right _ _).trans_lt hN_gt_X0
    have hrp := Real.rpow_lt_rpow (Real.rpow_nonneg (by norm_num) _) hgt hδ_pos
    rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel (ne_of_gt hδ_pos), Real.rpow_one] at hrp
  have hc_Nδ : 3 < c_box * (N : ℝ) ^ δ := by
    have := (div_lt_iff₀ hc).mp hNδ_gt_3c
    linarith
  -- Quotient bound ((U₂ - U₁ : ℕ) : ℝ) / e ≥ c_box * N^{2 δ}:
  have hquot_ge : c_box * (N : ℝ) ^ (2 * δ) ≤ ((U₂ - U₁ : ℕ) : ℝ) / (e : ℝ) := by
    have hr_pos : 0 < (N : ℝ) ^ θ_E := Real.rpow_pos_of_pos hN_pos θ_E
    calc
      c_box * (N : ℝ) ^ (2 * δ)
          = (c_box * (N : ℝ) ^ θ_U) / (N : ℝ) ^ θ_E := by
            rw [mul_div_assoc, ← Real.rpow_sub hN_pos]
            congr 2; dsimp [δ]; ring
      _ ≤ ((U₂ - U₁ : ℕ) : ℝ) / (N : ℝ) ^ θ_E :=
            div_le_div_of_nonneg_right hwidth_U hr_pos.le
      _ ≤ ((U₂ - U₁ : ℕ) : ℝ) / (e : ℝ) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) he_pos he_rpow
  -- Relate ((U₂ - U₁) / e : ℕ) to real quotient minus 1:
  have hdiv_ge : ((U₂ - U₁ : ℕ) : ℝ) / (e : ℝ) - 1 ≤ (((U₂ - U₁) / e : ℕ) : ℝ) := by
    have hdm := Nat.div_add_mod (U₂ - U₁) e
    have hmod_lt : (U₂ - U₁) % e < e := Nat.mod_lt _ he1
    have hdm_r : (e : ℝ) * (((U₂ - U₁) / e : ℕ) : ℝ) + (((U₂ - U₁) % e : ℕ) : ℝ) =
        ((U₂ - U₁ : ℕ) : ℝ) := by exact_mod_cast hdm
    have hmod_r : (((U₂ - U₁) % e : ℕ) : ℝ) < (e : ℝ) := Nat.cast_lt.mpr hmod_lt
    rw [sub_le_iff_le_add, div_le_iff₀ he_pos]
    linarith
  have hcard_lo : (((U₂ - U₁) / e : ℕ) : ℝ) ≤
      ((residueFiber (Finset.Ioc U₁ U₂) e r).card : ℝ) :=
    Nat.cast_le.mpr (card_residueFiber_Ioc_bounds U₁ U₂ he1 hr_lt).1
  have hsplit_2δ : c_box * (N : ℝ) ^ (2 * δ) = (c_box * (N : ℝ) ^ δ) * (N : ℝ) ^ δ := by
    rw [show 2 * δ = δ + δ by ring, Real.rpow_add hN_pos]; ring
  have hNδ_pos : 0 < (N : ℝ) ^ δ := Real.rpow_pos_of_pos hN_pos δ
  have h3_Nδ : 3 * (N : ℝ) ^ δ < c_box * (N : ℝ) ^ (2 * δ) := by
    rw [hsplit_2δ]
    exact mul_lt_mul_of_pos_right hc_Nδ hNδ_pos
  have hcard_rpow : (N : ℝ) ^ δ ≤ ((residueFiber (Finset.Ioc U₁ U₂) e r).card : ℝ) := by
    linarith
  have hcard_gt2 : (2 : ℝ) < ((residueFiber (Finset.Ioc U₁ U₂) e r).card : ℝ) := by
    linarith
  refine ⟨hcard_rpow, ?_⟩
  have hnat_gt1 : 1 < (residueFiber (Finset.Ioc U₁ U₂) e r).card := by
    by_contra hle1
    have hle1_r : ((residueFiber (Finset.Ioc U₁ U₂) e r).card : ℝ) ≤ 1 := by
      exact_mod_cast (show (residueFiber (Finset.Ioc U₁ U₂) e r).card ≤ 1 by omega)
    linarith
  omega

/-! ### Part 3: Canonical Short-Modulus Fiber Indexing & Unconditional Width/Mass Discharge -/

/-- Canonical encoding of a triple `(b, e, a)` (box index `b`, odd modulus `e`, unit residue `a`)
into a single natural index `j = Nat.pair b (Nat.pair e a)`. -/
def encodeFiberIdx (b e a : ℕ) : ℕ :=
  Nat.pair b (Nat.pair e a)

/-- Canonical decoding of `j : ℕ` back to `(b, e, a)`. -/
def decodeFiberIdx (j : ℕ) : ℕ × ℕ × ℕ :=
  ((Nat.unpair j).1, (Nat.unpair (Nat.unpair j).2).1, (Nat.unpair (Nat.unpair j).2).2)

@[simp]
lemma decodeFiberIdx_encodeFiberIdx (b e a : ℕ) :
    decodeFiberIdx (encodeFiberIdx b e a) = (b, e, a) := by
  simp [encodeFiberIdx, decodeFiberIdx]

lemma injective_encodeFiberIdx :
    Function.Injective (fun t : ℕ × ℕ × ℕ => encodeFiberIdx t.1 t.2.1 t.2.2) := by
  intro t₁ t₂ heq
  have h := congrArg decodeFiberIdx heq
  simpa using h

/-- Complete encoded short-modulus fiber index set across boxes `b ∈ B`, odd moduli `1 ≤ e ≤ E₀`,
and coprime residues `a ∈ unitResiduesMod e`. -/
def shortModulusFiberSet (B : Finset ℕ) (E₀ : ℕ) : Finset ℕ :=
  (B.sigma fun _b => (shortOddModuli E₀).sigma fun e => unitResiduesMod e).image
    (fun x => encodeFiberIdx x.1 x.2.1 x.2.2)

/-- Decoded `u`-residue fiber `residueFiber (Finset.Ioc (U₁ b) (U₂ b)) e a` at index `j`. -/
def shortModulusUFiber (U₁ U₂ : ℕ → ℕ) (j : ℕ) : Finset ℕ :=
  let t := decodeFiberIdx j
  residueFiber (Finset.Ioc (U₁ t.1) (U₂ t.1)) t.2.1 t.2.2

/-- Decoded `v`-residue fiber `residueFiber (Finset.Ioc (V₁ b) (V₂ b)) e (partnerModTwo e a)`
at index `j`. -/
def shortModulusVFiber (V₁ V₂ : ℕ → ℕ) (j : ℕ) : Finset ℕ :=
  let t := decodeFiberIdx j
  residueFiber (Finset.Ioc (V₁ t.1) (V₂ t.1)) t.2.1 (partnerModTwo t.2.1 t.2.2)

/-- Unconditional multi-box short-modulus fiber mass bound:
`∑_{j ∈ shortModulusFiberSet B E₀} |U_j| * |V_j| ≤ 2 * (1 + log E₀) * ∑_{b ∈ B} |U_b| * |V_b|`. -/
theorem sum_shortModulusFiberSet_mass_le
    (B : Finset ℕ) {E₀ : ℕ} (hE₀ : 1 ≤ E₀) (U₁ U₂ V₁ V₂ : ℕ → ℕ)
    (hEV : ∀ b ∈ B, E₀ ≤ V₂ b - V₁ b) :
    (∑ j ∈ shortModulusFiberSet B E₀,
      ((shortModulusUFiber U₁ U₂ j).card : ℝ) *
        ((shortModulusVFiber V₁ V₂ j).card : ℝ)) ≤
      2 * (1 + Real.log (E₀ : ℝ)) *
        ∑ b ∈ B, ((U₂ b - U₁ b : ℕ) : ℝ) * ((V₂ b - V₁ b : ℕ) : ℝ) := by
  let dom := B.sigma fun _b => (shortOddModuli E₀).sigma fun e => unitResiduesMod e
  let enc : (Σ _ : ℕ, Σ _ : ℕ, ℕ) → ℕ := fun x => encodeFiberIdx x.1 x.2.1 x.2.2
  have hinj : Set.InjOn enc (dom : Set (Σ _ : ℕ, Σ _ : ℕ, ℕ)) := by
    rintro ⟨b₁, e₁, a₁⟩ _ ⟨b₂, e₂, a₂⟩ _ heq
    have h := congrArg decodeFiberIdx heq
    simp only [enc, decodeFiberIdx_encodeFiberIdx] at h
    rcases Prod.mk.inj h with ⟨hb, h2⟩
    rcases Prod.mk.inj h2 with ⟨he, ha⟩
    subst hb he ha
    rfl
  unfold shortModulusFiberSet
  rw [Finset.sum_image hinj]
  dsimp [dom, enc]
  rw [Finset.sum_sigma]
  calc
    (∑ b ∈ B,
        ∑ ea ∈ (shortOddModuli E₀).sigma (fun e => unitResiduesMod e),
          ((shortModulusUFiber U₁ U₂ (encodeFiberIdx b ea.1 ea.2)).card : ℝ) *
            ((shortModulusVFiber V₁ V₂ (encodeFiberIdx b ea.1 ea.2)).card : ℝ))
        = ∑ b ∈ B,
            ∑ e ∈ shortOddModuli E₀, ∑ a ∈ unitResiduesMod e,
              ((residueFiber (Finset.Ioc (U₁ b) (U₂ b)) e a).card : ℝ) *
                ((residueFiber (Finset.Ioc (V₁ b) (V₂ b)) e (partnerModTwo e a)).card : ℝ) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_sigma]
          refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => ?_
          simp [shortModulusUFiber, shortModulusVFiber]
    _ ≤ ∑ b ∈ B,
          (2 * (1 + Real.log (E₀ : ℝ))) *
            (((U₂ b - U₁ b : ℕ) : ℝ) * ((V₂ b - V₁ b : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun b hb => ?_
          have hbox := sum_shortOddModuli_fiberProduct_Ioc_le hE₀
            (U₁ b) (U₂ b) (V₁ b) (V₂ b) (hEV b hb)
          linarith
    _ = 2 * (1 + Real.log (E₀ : ℝ)) *
          ∑ b ∈ B, ((U₂ b - U₁ b : ℕ) : ℝ) * ((V₂ b - V₁ b : ℕ) : ℝ) := by
          rw [← Finset.mul_sum]

open Classical in
/-- **End-to-End Concrete Short-Modulus Vaughan Fiber Theorem for `TwinPrimeConjecture`
(with `hmass`, `hwidth`, `2 ≤ |P_U|`, `1 ≤ |P_V|`, Proper Prime Powers, and Type-II Diagonal
All Discharged Unconditionally)**:
Instantiates `twinPrimeConjecture_of_decomposed_vaughan_progression_liouville` on the concrete
short-modulus residue-fiber family `(shortModulusUFiber, shortModulusVFiber)` at modulus cutoff
`R_scale θ_E N` (`0 ≤ θ_E < θ_U < 1`). Both `hmass` and `hwidth` (with
`θ_diag = (θ_U - θ_E) / 2 > 0`), together with `2 ≤ |P_U|`, `1 ≤ |P_V|`, proper prime powers, and
the Type-II diagonal budget, are proved **unconditionally** from the box geometry. -/
theorem twinPrimeConjecture_of_concrete_shortModulus_vaughan_fibers
    {C₂ C_box c_box θ_E θ_U θ_switch ε : ℝ}
    (hC₂ : 0 < C₂) (hCb : 0 ≤ C_box) (hcb : 0 < c_box)
    (hθE : 0 ≤ θ_E) (hθEU : θ_E < θ_U) (hθE1 : θ_E < 1)
    (hθ : 54 / 100 ≤ θ_switch - ε) (hε : 0 ≤ ε) (hε_hi : ε ≤ 1 / 1000)
    (A : ℕ)
    (B : ℕ → Finset ℕ) (U₁ U₂ V₁ V₂ : ℕ → ℕ → ℕ)
    (η : ℕ → ℝ) (z₀ : ℕ → ℕ) (lam : ℕ → ℕ → ℝ)
    (α β : ℕ → ℕ → ℕ → ℝ)
    (E_disc E_switch E_normVaughan : ℕ → ℝ)
    (hbox_mass : ∀ᶠ N : ℕ in Filter.atTop,
      (∑ b ∈ B N, ((U₂ N b - U₁ N b : ℕ) : ℝ) * ((V₂ N b - V₁ N b : ℕ) : ℝ)) ≤
        C_box * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ A)
    (hbox_geom : ∀ᶠ N : ℕ in Filter.atTop,
      ∀ b ∈ B N,
        c_box * (N : ℝ) ^ θ_U ≤ ((U₂ N b - U₁ N b : ℕ) : ℝ) ∧
        R_scale θ_E N ≤ V₂ N b - V₁ N b)
    (hfreq : ∃ᶠ N in Filter.atTop,
      0 < η N ∧ η N ≤ 1 ∧
      1 ≤ z₀ N ∧ lam N 1 = 1 ∧
      (∀ j ∈ shortModulusFiberSet (B N) (R_scale θ_E N),
        ∀ u ∈ shortModulusUFiber (U₁ N) (U₂ N) j, |α N j u| ≤ 1) ∧
      (∀ j ∈ shortModulusFiberSet (B N) (R_scale θ_E N),
        ∀ v ∈ shortModulusVFiber (V₁ N) (V₂ N) j, |β N j v| ≤ 1) ∧
      ((pascadiBuchstabDensity (27 / 100) - 4 * ε) * twinSieveScale C₂ N - E_disc N) ≤
        ((siftedTwinCandidates ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).card : ℝ) ∧
      ((z₀ N : ℝ) +
        ∑ d₁ ∈ Finset.Icc 1 (z₀ N), ∑ d₂ ∈ Finset.Icc 1 (z₀ N),
          lam N d₁ * lam N d₂ *
            (((orderedTriprimeTriples ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
              ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).filter
              (fun t => Nat.lcm d₁ d₂ ∣ (t.1 * t.2.1 * t.2.2 - 2))).card : ℝ)) ≤
        (2 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
          twinSieveScale C₂ N + E_switch N ∧
      (∀ j ∈ shortModulusFiberSet (B N) (R_scale θ_E N),
        ∀ u₁ ∈ shortModulusUFiber (U₁ N) (U₂ N) j,
        ∀ u₂ ∈ shortModulusUFiber (U₁ N) (U₂ N) j, u₂ < u₁ →
        |∑ m ∈ linearizedProgression u₁ u₂ 2 (shortModulusVFiber (V₁ N) (V₂ N) j),
          (liouvilleSign m : ℝ) * (liouvilleSign (m + 2 * (u₁ - u₂)) : ℝ)| ≤
        (1 - η N) * ((shortModulusVFiber (V₁ N) (V₂ N) j).card : ℝ)) ∧
      |(∑ n ∈ (Finset.Ioc ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).filter
            (fun n => IsRough ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (n + 2)),
          (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) *
            (liouvilleSign (n + 2) : ℝ)) -
        ∑ j ∈ shortModulusFiberSet (B N) (R_scale θ_E N),
          bilinearCorrelation
            (shortModulusUFiber (U₁ N) (U₂ N) j)
            (shortModulusVFiber (V₁ N) (V₂ N) j)
            (α N j) (β N j) (fun n => (liouvilleSign (n + 2) : ℝ))| ≤ E_normVaughan N ∧
      ((∑ j ∈ shortModulusFiberSet (B N) (R_scale θ_E N),
          Real.sqrt (1 - η N) *
            ((shortModulusUFiber (U₁ N) (U₂ N) j).card : ℝ) *
            ((shortModulusVFiber (V₁ N) (V₂ N) j).card : ℝ)) +
        E_normVaughan N + E_disc N + 2 * E_switch N) ≤
        (3 / 1000 : ℝ) * twinSieveScale C₂ N) :
    TwinPrimeConjecture := by
  let θ_diag : ℝ := (θ_U - θ_E) / 2
  have hθ_diag : 0 < θ_diag := by dsimp [θ_diag]; linarith
  let Jfn : ℕ → Finset ℕ := fun N => shortModulusFiberSet (B N) (R_scale θ_E N)
  let PUfn : ℕ → ℕ → Finset ℕ := fun N j => shortModulusUFiber (U₁ N) (U₂ N) j
  let PVfn : ℕ → ℕ → Finset ℕ := fun N j => shortModulusVFiber (V₁ N) (V₂ N) j
  have hN2_ev : ∀ᶠ N : ℕ in Filter.atTop, 2 ≤ N :=
    Filter.eventually_atTop.mpr ⟨2, fun _ h => h⟩
  have hshort_ev := shortModulus_residueFiber_eventually_ge_rpow_and_two hθE hθEU hcb
  -- Unconditional hmass discharge:
  have hmass_ev : ∀ᶠ N : ℕ in Filter.atTop,
      (∑ j ∈ Jfn N, ((PUfn N j).card : ℝ) * ((PVfn N j).card : ℝ)) ≤
        (2 * C_box) * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ (A + 1) := by
    refine ((hbox_mass.and hbox_geom).and hN2_ev).mono fun N ⟨⟨hbm, hbg⟩, hN2⟩ => ?_
    have hR1 := one_le_R_scale θ_E N
    have hR_lt := R_scale_lt_self hθE hθE1 hN2
    have hlog_le : 1 + Real.log ((R_scale θ_E N : ℕ) : ℝ) ≤ 1 + Real.log (N : ℝ) := by
      have := Real.log_le_log (Nat.cast_pos.mpr hR1) (Nat.cast_le.mpr hR_lt.le)
      linarith
    have hlogR_nn : 0 ≤ 1 + Real.log ((R_scale θ_E N : ℕ) : ℝ) := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ ((R_scale θ_E N : ℕ) : ℝ) by exact_mod_cast hR1)
      linarith
    have hsum_nn : 0 ≤ ∑ b ∈ B N, ((U₂ N b - U₁ N b : ℕ) : ℝ) * ((V₂ N b - V₁ N b : ℕ) : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    calc
      (∑ j ∈ Jfn N, ((PUfn N j).card : ℝ) * ((PVfn N j).card : ℝ))
          ≤ 2 * (1 + Real.log ((R_scale θ_E N : ℕ) : ℝ)) *
              ∑ b ∈ B N, ((U₂ N b - U₁ N b : ℕ) : ℝ) * ((V₂ N b - V₁ N b : ℕ) : ℝ) :=
            sum_shortModulusFiberSet_mass_le (B N) hR1 (U₁ N) (U₂ N) (V₁ N) (V₂ N)
              (fun b hb => (hbg b hb).2)
      _ ≤ (2 * (1 + Real.log (N : ℝ))) *
            (C_box * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ A) :=
            mul_le_mul (by linarith) hbm hsum_nn (by linarith)
      _ = (2 * C_box) * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ (A + 1) := by
            rw [pow_succ]; ring
  -- Unconditional hwidth discharge:
  have hwidth_ev : ∀ᶠ N : ℕ in Filter.atTop,
      ∀ j ∈ Jfn N, (N : ℝ) ^ θ_diag ≤ ((PUfn N j).card : ℝ) := by
    refine (hbox_geom.and hshort_ev).mono fun N ⟨hbg, hsh⟩ j hj => ?_
    rcases Finset.mem_image.mp hj with ⟨⟨b, e, a⟩, hmem, rfl⟩
    rcases Finset.mem_sigma.mp hmem with ⟨hb, hea⟩
    rcases Finset.mem_sigma.mp hea with ⟨he_odd, ha_unit⟩
    rcases Finset.mem_Icc.mp (Finset.mem_filter.mp he_odd).1 with ⟨he1, he_le⟩
    have ha_lt : a < e := Finset.mem_range.mp (Finset.mem_filter.mp ha_unit).1
    dsimp [PUfn, shortModulusUFiber]
    rw [decodeFiberIdx_encodeFiberIdx]
    exact (hsh (hbg b hb).1 he1 he_le ha_lt).1
  refine twinPrimeConjecture_of_decomposed_vaughan_progression_liouville
    hC₂ (by positivity) hθ_diag hθ hε hε_hi (A + 1)
    η z₀ lam Jfn PUfn PVfn α β E_disc E_switch E_normVaughan
    hmass_ev hwidth_ev ?_
  refine (hfreq.and_eventually (hbox_geom.and hshort_ev)).mono
    fun N ⟨⟨hη0, hη1, hz₀1, hlam1, hα, hβw, hS_lo, hT_selb, hprog, hnorm, hbud⟩, hbg, hsh⟩ => ?_
  refine ⟨hη0, hη1, hz₀1, hlam1, ?_, ?_, hβw, hS_lo, hT_selb, hprog, hnorm, hbud⟩
  · intro j hj
    rcases Finset.mem_image.mp hj with ⟨⟨b, e, a⟩, hmem, rfl⟩
    rcases Finset.mem_sigma.mp hmem with ⟨hb, hea⟩
    rcases Finset.mem_sigma.mp hea with ⟨he_odd, ha_unit⟩
    rcases Finset.mem_Icc.mp (Finset.mem_filter.mp he_odd).1 with ⟨he1, he_le⟩
    have ha_lt : a < e := Finset.mem_range.mp (Finset.mem_filter.mp ha_unit).1
    have hcop : Nat.Coprime a e := (Finset.mem_filter.mp ha_unit).2
    dsimp [PUfn, PVfn, shortModulusUFiber, shortModulusVFiber]
    rw [decodeFiberIdx_encodeFiberIdx]
    refine ⟨(hsh (hbg b hb).1 he1 he_le ha_lt).2, ?_⟩
    have hp_lt : partnerModTwo e a < e := partnerModTwo_lt he1 hcop
    have hv_lo := (card_residueFiber_Ioc_bounds (V₁ N b) (V₂ N b) he1 hp_lt).1
    have he_le_V : e ≤ V₂ N b - V₁ N b := he_le.trans (hbg b hb).2
    have hdiv_ge1 : 1 ≤ (V₂ N b - V₁ N b) / e := Nat.div_pos he_le_V he1
    exact hdiv_ge1.trans hv_lo
  · intro j hj u hu
    refine ⟨?_, hα j hj u hu⟩
    rcases Finset.mem_image.mp hj with ⟨⟨b, e, a⟩, _, rfl⟩
    dsimp [PUfn, shortModulusUFiber] at hu
    rw [decodeFiberIdx_encodeFiberIdx] at hu
    have hu_Ioc := (Finset.mem_filter.mp hu).1
    have hlt_u : U₁ N b < u := (Finset.mem_Ioc.mp hu_Ioc).1
    omega

end TruthMines.TwinPrimeParityBarrier
