import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.RingTheory.DedekindDomain.Different
import TruthMines.NumberFieldNonWieferich.CyclotomicPlaceOrder
import TruthMines.NumberFieldSubexponentialAbc.Questions

/-!
# Adelic Product-Formula Height Bounds, Masser `abc` Equivalence, and Cyclotomic Unitary Mass

For an arbitrary algebraic number field `K` (`[Field K] [NumberField K]`, with **no** Galois
hypothesis), this module builds directly on the ported `TruthMines.NumberFieldNonWieferich.Arith`
place/product-formula/height-budget core (`FinPlace.abv`, `FinPlace.abv_eq_step`,
`FinPlace.step_pow_deg`, `FinPlace.mem_pow_iff`, `Place.product_formula`, `Place.finsum_split`,
`Place.logHeight_eq_finsum`) to establish four main components:

1. **Kronecker's Theorem over Number Fields (`absoluteLogHeight_pos_iff`)**:
   `0 < absoluteLogHeight x ↔ x ≠ 0 ∧ ¬ IsOfFinOrder x` via Northcott finiteness
   (`NumberField.finite_setOfPred_logHeight₁_le`) and power homogeneity (`Height.logHeight₁_pow`).
2. **Adelic Logarithmic Norm & Unitary/Powerful Place Decomposition (`logNormInt`,
   `unitaryPlaces`, `powerfulPlaces`)**:
   Expresses `logNormInt β = ∑ᶠ v : FinPlace K, -(v.deg : ℝ) * log (v.abv β)` for algebraic
   integers `β : 𝓞 K`, proves exact additivity on products (`logNormInt_prod`), proves
   `logNormInt β ≤ Height.logHeight₁ (β : K)` from `Place.product_formula` and
   `Place.logHeight_eq_finsum`, and evaluates `localLogVal` on `unitaryPlaces β` (`= log N(v)`)
   versus `powerfulPlaces β` (`≥ 2 log N(v)`).
3. **Dedekind-Different Equivalence of Fixed-Field Number-Field `abc` Formulations
   (`numberFieldAbcOn_iff_masserNumberFieldAbcOn`)**:
   Proves via `pow_sub_one_dvd_differentIdeal` and `differentIdeal_ne_bot` that only finitely many
   places of `K` are ramified (`{v : FinPlace K | 1 < v.e}.Finite`), and deduces that
   Oesterlé–Masser–Vojta's unramified-radical `abc` conjecture on `K` (`NumberFieldAbcOn K`) is
   equivalent to Masser's ramified-support homogeneous `abc` conjecture on `K`
   (`MasserNumberFieldAbcOn K`, used verbatim in Fellini–Murty, *J. Number Theory* 278 (2026)).
4. **Siegel-Free Cyclotomic Unitary Mass Lower Bound (`sum_unitary_cyclotomicEval_ge`)**:
   Under `NumberFieldAbcOn K`, proves for every nonzero non-root-of-unity `α : 𝓞 K` and every
   `ε ∈ (0, 1)` an explicit uniform lower bound
   `∑ v ∈ unitaryPlaces (α ^ m - 1), localLogVal v (cyclotomicEval α m) ≥
     (φ(m) - 2 * ε * σ₁(m)) * logHeight₁ (α : K) - A_ε * (τ(m) + 1)`
   for all `m ≥ 1`, without invoking Siegel's theorem or Baker's linear forms in logarithms.
-/

set_option autoImplicit false

namespace TruthMines.NumberFieldNonWieferich

open NumberField
open TruthMines.NumberFieldNonWieferich.Arith
open TruthMines.NumberFieldSubexponentialAbc
open scoped Classical BigOperators ArithmeticFunction.Moebius

/-! ## Section 1: Kronecker's Theorem over Algebraic Number Fields -/

section Kronecker

variable {K : Type*} [Field K] [NumberField K]

lemma logHeight₁_eq_zero_of_isOfFinOrder {x : K} (hx : IsOfFinOrder x) :
    Height.logHeight₁ x = 0 := by
  obtain ⟨m, hm, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
  have h1 : (m : ℝ) * Height.logHeight₁ x = 0 := by
    rw [← Height.logHeight₁_pow, hpow, Height.logHeight₁_one]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  exact (mul_eq_zero.mp h1).resolve_left hm_ne

lemma logHeight₁_pos_of_ne_zero_of_not_isOfFinOrder {x : K}
    (hx0 : x ≠ 0) (hord : ¬ IsOfFinOrder x) :
    0 < Height.logHeight₁ x := by
  by_contra hnot
  have hle : Height.logHeight₁ x ≤ 0 := not_lt.mp hnot
  have heq : Height.logHeight₁ x = 0 := le_antisymm hle (Height.zero_le_logHeight₁ x)
  have hsub : Set.range (fun n : ℕ => x ^ n) ⊆ {y : K | Height.logHeight₁ y ≤ 0} := by
    rintro _ ⟨n, rfl⟩
    rw [Set.mem_ofPred_eq, Height.logHeight₁_pow, heq, mul_zero]
  have hfin : (Set.range (fun n : ℕ => x ^ n)).Finite :=
    (NumberField.finite_setOfPred_logHeight₁_le (K := K) 0).subset hsub
  have _ : Finite (Set.range (fun n : ℕ => x ^ n)) := hfin.to_subtype
  obtain ⟨i, j, hij_ne, hij_eq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (⟨x ^ n, ⟨n, rfl⟩⟩ : Set.range fun n : ℕ => x ^ n))
  have hpow_eq : x ^ i = x ^ j := congrArg Subtype.val hij_eq
  rcases lt_or_gt_of_ne hij_ne with hlt | hgt
  · have hdiff : x ^ (j - i) = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero i hx0)
      rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one, hpow_eq]
    exact hord (isOfFinOrder_iff_pow_eq_one.mpr ⟨j - i, Nat.sub_pos_of_lt hlt, hdiff⟩)
  · have hdiff : x ^ (i - j) = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero j hx0)
      rw [← pow_add, Nat.add_sub_of_le hgt.le, mul_one, hpow_eq.symm]
    exact hord (isOfFinOrder_iff_pow_eq_one.mpr ⟨i - j, Nat.sub_pos_of_lt hgt, hdiff⟩)

/-- **Kronecker's Theorem on `absoluteLogHeight` over Arbitrary Number Fields**:
For any `x : K`, `0 < absoluteLogHeight x` if and only if `x ≠ 0` and `¬ IsOfFinOrder x`. -/
theorem absoluteLogHeight_pos_iff (x : K) :
    0 < absoluteLogHeight x ↔ x ≠ 0 ∧ ¬ IsOfFinOrder x := by
  unfold absoluteLogHeight
  rw [div_pos_iff_of_pos_right (finrank_rat_cast_pos K)]
  refine ⟨fun hpos => ⟨?_, ?_⟩, fun ⟨hx0, hord⟩ =>
    logHeight₁_pos_of_ne_zero_of_not_isOfFinOrder hx0 hord⟩
  · rintro rfl
    simp [Height.logHeight₁_zero] at hpos
  · intro hfin
    rw [logHeight₁_eq_zero_of_isOfFinOrder hfin] at hpos
    exact lt_irrefl 0 hpos

end Kronecker

/-! ## Section 2: Local & Global Logarithmic Ideal Norm via Ported `Arith.Place` -/

section AdelicLogNorm

variable {K : Type*} [Field K] [NumberField K]

/-- Local logarithmic valuation `-(v.deg : ℝ) * log (v.abv β)` of `β : 𝓞 K` at `v : FinPlace K`. -/
noncomputable def localLogVal (v : FinPlace K) (β : 𝓞 K) : ℝ :=
  -(v.deg : ℝ) * Real.log (v.abv (β : K))

lemma localLogVal_zero (v : FinPlace K) : localLogVal v (0 : 𝓞 K) = 0 := by
  simp [localLogVal]

lemma localLogVal_nonneg (v : FinPlace K) (β : 𝓞 K) : 0 ≤ localLogVal v β := by
  by_cases hβ : β = 0
  · subst hβ; simp [localLogVal]
  · have hK : (β : K) ≠ 0 := by
      intro h0
      exact hβ (FaithfulSMul.algebraMap_injective (𝓞 K) K (by simpa using h0))
    have hpos : 0 < v.abv (β : K) := v.abv.pos hK
    have hle1 : v.abv (β : K) ≤ 1 := v.abv_le_one β
    have hlog : Real.log (v.abv (β : K)) ≤ 0 := Real.log_nonpos hpos.le hle1
    unfold localLogVal
    nlinarith [show (0 : ℝ) ≤ (v.deg : ℝ) by positivity]

lemma localLogVal_pos_iff (v : FinPlace K) {β : 𝓞 K} (hβ : β ≠ 0) :
    0 < localLogVal v β ↔ β ∈ v.asIdeal := by
  have hK : (β : K) ≠ 0 := by
    intro h0
    exact hβ (FaithfulSMul.algebraMap_injective (𝓞 K) K (by simpa using h0))
  have hpos : 0 < v.abv (β : K) := v.abv.pos hK
  have hdeg_pos : (0 : ℝ) < (v.deg : ℝ) := by exact_mod_cast v.deg_pos
  unfold localLogVal
  rw [← v.abv_lt_one_iff β]
  constructor
  · intro h
    have hlog_neg : Real.log (v.abv (β : K)) < 0 := by nlinarith
    by_contra hge
    have h1 : 1 ≤ v.abv (β : K) := not_lt.mp hge
    linarith [Real.log_nonneg h1]
  · intro hlt1
    have hlog_neg : Real.log (v.abv (β : K)) < 0 := Real.log_neg hpos hlt1
    nlinarith

lemma localLogVal_ne_zero_iff (v : FinPlace K) (β : 𝓞 K) :
    localLogVal v β ≠ 0 ↔ β ≠ 0 ∧ β ∈ v.asIdeal := by
  by_cases hβ : β = 0
  · subst hβ
    constructor
    · intro h
      exfalso
      apply h
      unfold localLogVal
      rw [show ((0 : 𝓞 K) : K) = 0 from rfl, map_zero, Real.log_zero, mul_zero]
    · rintro ⟨h0, _⟩
      exact absurd rfl h0
  · rw [← localLogVal_pos_iff v hβ]
    exact ⟨fun hne => ⟨hβ, lt_of_le_of_ne (localLogVal_nonneg v β) hne.symm⟩,
      fun ⟨_, hpos⟩ => hpos.ne'⟩

lemma hasFiniteSupport_localLogVal (β : 𝓞 K) :
    Function.HasFiniteSupport fun v : FinPlace K => localLogVal v β := by
  have hlog : {w : Place K | Real.log (w.abv (β : K)) ≠ 0}.Finite :=
    Place.hasFiniteSupport_log (β : K)
  refine (hlog.preimage Place.fin_injective.injOn).subset ?_
  intro v hv
  rw [Function.mem_support] at hv
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Place.abv_fin]
  intro h0
  apply hv
  simp [localLogVal, h0]

/-- Finite set of places dividing a nonzero algebraic integer `β : 𝓞 K` (`∅` when `β = 0`). -/
noncomputable def activePlaces (β : 𝓞 K) : Finset (FinPlace K) :=
  (hasFiniteSupport_localLogVal β).toFinset

lemma mem_activePlaces_iff {β : 𝓞 K} {v : FinPlace K} :
    v ∈ activePlaces β ↔ β ≠ 0 ∧ β ∈ v.asIdeal := by
  unfold activePlaces
  exact (Set.Finite.mem_toFinset (hasFiniteSupport_localLogVal β)).trans
    (Function.mem_support.trans (localLogVal_ne_zero_iff v β))

/-- Unitary places of `β : 𝓞 K`: finite places `v` with `β ∈ v.asIdeal` and `β ∉ v.asIdeal ^ 2`. -/
noncomputable def unitaryPlaces (β : 𝓞 K) : Finset (FinPlace K) :=
  (activePlaces β).filter fun v => β ∉ v.asIdeal ^ 2

/-- Powerful places of `β : 𝓞 K`: finite places `v` with `β ∈ v.asIdeal ^ 2`. -/
noncomputable def powerfulPlaces (β : 𝓞 K) : Finset (FinPlace K) :=
  (activePlaces β).filter fun v => β ∈ v.asIdeal ^ 2

lemma mem_unitaryPlaces_iff {β : 𝓞 K} (hβ : β ≠ 0) {v : FinPlace K} :
    v ∈ unitaryPlaces β ↔ β ∈ v.asIdeal ∧ β ∉ v.asIdeal ^ 2 := by
  simp [unitaryPlaces, mem_activePlaces_iff, hβ]

lemma mem_powerfulPlaces_iff {β : 𝓞 K} (hβ : β ≠ 0) {v : FinPlace K} :
    v ∈ powerfulPlaces β ↔ β ∈ v.asIdeal ^ 2 := by
  rw [powerfulPlaces, Finset.mem_filter, mem_activePlaces_iff]
  exact ⟨fun h => h.2, fun hsq => ⟨⟨hβ, Ideal.pow_le_self (by decide) hsq⟩, hsq⟩⟩

lemma localLogVal_mul {β₁ β₂ : 𝓞 K} (h₁ : β₁ ≠ 0) (h₂ : β₂ ≠ 0) (v : FinPlace K) :
    localLogVal v (β₁ * β₂) = localLogVal v β₁ + localLogVal v β₂ := by
  have hK1 : (β₁ : K) ≠ 0 := fun h0 =>
    h₁ (FaithfulSMul.algebraMap_injective (𝓞 K) K (by simpa using h0))
  have hK2 : (β₂ : K) ≠ 0 := fun h0 =>
    h₂ (FaithfulSMul.algebraMap_injective (𝓞 K) K (by simpa using h0))
  unfold localLogVal
  push_cast
  rw [map_mul, Real.log_mul (v.abv.pos hK1).ne' (v.abv.pos hK2).ne']
  ring

lemma log_step_mul_deg (v : FinPlace K) :
    (v.deg : ℝ) * Real.log v.step = Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
  rw [← Real.log_pow, v.step_pow_deg]

lemma one_lt_absNorm_of_finPlace (v : FinPlace K) :
    1 < Ideal.absNorm v.asIdeal := by
  rw [v.absNorm_eq]
  exact one_lt_pow₀ v.resPrime.property.one_lt v.f_pos.ne'

lemma log_absNorm_pos (v : FinPlace K) :
    0 < Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
  Real.log_pos (by exact_mod_cast one_lt_absNorm_of_finPlace v)

lemma localLogVal_eq_log_absNorm_of_mem_unitaryPlaces {β : 𝓞 K} {v : FinPlace K}
    (hv : v ∈ unitaryPlaces β) :
    localLogVal v β = Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
  simp only [unitaryPlaces, Finset.mem_filter, mem_activePlaces_iff] at hv
  obtain ⟨⟨hβ, hmem⟩, hnotsq⟩ := hv
  have hK : (β : K) ≠ 0 := fun h0 =>
    hβ (FaithfulSMul.algebraMap_injective (𝓞 K) K (by simpa using h0))
  have habv_step := v.abv_eq_step hK
  set z : ℤ := WithZero.log (v.valuation K (β : K))
  have h1 : v.abv (β : K) ≤ v.step ^ (-(1 : ℤ)) := by
    simpa using (v.mem_pow_iff β 1).mp (by simpa using hmem)
  have h2 : ¬ v.abv (β : K) ≤ v.step ^ (-(2 : ℤ)) := by
    simpa using mt (v.mem_pow_iff β 2).mpr hnotsq
  rw [habv_step] at h1 h2
  have hz_le : z ≤ -1 := (zpow_le_zpow_iff_right₀ v.one_lt_step).mp h1
  have hz_gt : -2 < z := not_le.mp fun hle => h2 ((zpow_le_zpow_iff_right₀ v.one_lt_step).mpr hle)
  have hz_eq : z = -1 := by omega
  unfold localLogVal
  rw [habv_step, hz_eq, zpow_neg_one, Real.log_inv]
  linarith [log_step_mul_deg v]

lemma two_mul_log_absNorm_le_localLogVal_of_mem_powerfulPlaces {β : 𝓞 K} {v : FinPlace K}
    (hv : v ∈ powerfulPlaces β) :
    2 * Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ localLogVal v β := by
  simp only [powerfulPlaces, Finset.mem_filter, mem_activePlaces_iff] at hv
  obtain ⟨⟨hβ, _⟩, hsq⟩ := hv
  have hK : (β : K) ≠ 0 := fun h0 =>
    hβ (FaithfulSMul.algebraMap_injective (𝓞 K) K (by simpa using h0))
  have hpos : 0 < v.abv (β : K) := v.abv.pos hK
  have h2 : v.abv (β : K) ≤ v.step ^ (-(2 : ℤ)) := (v.mem_pow_iff β 2).mp hsq
  have hlog : Real.log (v.abv (β : K)) ≤ -(2 : ℝ) * Real.log v.step := by
    have h := Real.log_le_log hpos h2
    rw [Real.log_zpow] at h
    push_cast at h
    linarith
  have hdeg_nn : (0 : ℝ) ≤ (v.deg : ℝ) := by positivity
  unfold localLogVal
  nlinarith [log_step_mul_deg v]

/-- Global logarithmic norm `∑ᶠ v : FinPlace K, localLogVal v β` of an algebraic integer `β : 𝓞 K`. -/
noncomputable def logNormInt (β : 𝓞 K) : ℝ :=
  ∑ᶠ v : FinPlace K, localLogVal v β

lemma logNormInt_eq_sum_activePlaces (β : 𝓞 K) :
    logNormInt β = ∑ v ∈ activePlaces β, localLogVal v β :=
  finsum_eq_sum _ (hasFiniteSupport_localLogVal β)

lemma logNormInt_eq_unitary_add_powerful (β : 𝓞 K) :
    logNormInt β =
      (∑ v ∈ unitaryPlaces β, localLogVal v β) +
        ∑ v ∈ powerfulPlaces β, localLogVal v β := by
  rw [logNormInt_eq_sum_activePlaces]
  unfold unitaryPlaces powerfulPlaces
  rw [add_comm, Finset.sum_filter_add_sum_filter_not]

lemma logNormInt_nonneg (β : 𝓞 K) : 0 ≤ logNormInt β := by
  rw [logNormInt_eq_sum_activePlaces]
  exact Finset.sum_nonneg fun v _ => localLogVal_nonneg v β

lemma logNormInt_mul {β₁ β₂ : 𝓞 K} (h₁ : β₁ ≠ 0) (h₂ : β₂ ≠ 0) :
    logNormInt (β₁ * β₂) = logNormInt β₁ + logNormInt β₂ := by
  unfold logNormInt
  have hcongr : (fun v : FinPlace K => localLogVal v (β₁ * β₂)) =
      fun v : FinPlace K => localLogVal v β₁ + localLogVal v β₂ := by
    ext v; exact localLogVal_mul h₁ h₂ v
  rw [hcongr, finsum_add_distrib (hasFiniteSupport_localLogVal β₁) (hasFiniteSupport_localLogVal β₂)]

lemma logNormInt_one : logNormInt (1 : 𝓞 K) = 0 := by
  unfold logNormInt localLogVal
  simp

lemma logNormInt_prod {ι : Type*} (s : Finset ι) (f : ι → 𝓞 K)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    logNormInt (∏ i ∈ s, f i) = ∑ i ∈ s, logNormInt (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp [logNormInt_one]
  | @insert a s ha ih =>
    have ha_ne : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs_ne : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hprod_ne : ∏ i ∈ s, f i ≠ 0 := Finset.prod_ne_zero_iff.mpr hs_ne
    rw [Finset.prod_insert ha, logNormInt_mul ha_ne hprod_ne, Finset.sum_insert ha, ih hs_ne]

/-- Product-formula & height-budget upper bound: for every nonzero `β : 𝓞 K`,
`logNormInt β ≤ Height.logHeight₁ (β : K)`. -/
theorem logNormInt_le_logHeight₁ {β : 𝓞 K} (hβ : β ≠ 0) :
    logNormInt β ≤ Height.logHeight₁ (β : K) := by
  have hK : (β : K) ≠ 0 := fun h0 =>
    hβ (FaithfulSMul.algebraMap_injective (𝓞 K) K (by simpa using h0))
  -- 1. Product formula identity `logNormInt β = ∑ w : InfinitePlace K, w.mult * log (w β)`
  have hsupp_all : Function.HasFiniteSupport
      (fun v : Place K => (v.deg : ℝ) * Real.log (v.abv (β : K))) :=
    (Place.hasFiniteSupport_log (β : K)).subset fun v hv h0 => hv (by simp [h0])
  have hpf_wt := Place.product_formula (β : K)
  have hpf_deg : ∑ᶠ v : Place K, (v.deg : ℝ) * Real.log (v.abv (β : K)) = 0 := by
    have hmul : (Module.finrank ℚ K : ℝ) *
        (∑ᶠ v : Place K, v.weight * Real.log (v.abv (β : K))) =
          ∑ᶠ v : Place K, (v.deg : ℝ) * Real.log (v.abv (β : K)) := by
      rw [mul_finsum]
      refine finsum_congr fun v => ?_
      unfold Place.weight
      have hfr_ne : (Module.finrank ℚ K : ℝ) ≠ 0 := (finrank_rat_cast_pos K).ne'
      field_simp [hfr_ne]
    rw [hpf_wt, mul_zero] at hmul
    exact hmul.symm
  rw [Place.finsum_split hsupp_all] at hpf_deg
  have hfin_neg :
      (∑ᶠ w : FinPlace K, ((Place.fin w).deg : ℝ) * Real.log ((Place.fin w).abv (β : K))) =
        -logNormInt β := by
    unfold logNormInt localLogVal
    rw [← finsum_neg_distrib]
    refine finsum_congr fun w => ?_
    simp [Place.deg_fin, Place.abv_fin]
  have hlogNorm_arch :
      logNormInt β = ∑ z : InfinitePlace K, (z.mult : ℝ) * Real.log (z (β : K)) := by
    rw [hfin_neg] at hpf_deg
    have hinf_eq :
        (∑ w : InfinitePlace K, ((Place.inf w).deg : ℝ) * Real.log ((Place.inf w).abv (β : K))) =
          ∑ z : InfinitePlace K, (z.mult : ℝ) * Real.log (z (β : K)) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      simp [Place.deg_inf, Place.abv_inf]
      rfl
    linarith
  -- 2. Height budget expansion of `Height.logHeight₁ (β : K) = Height.logHeight ![(β : K), 1]`
  let tup : Fin 2 → K := ![(β : K), 1]
  have htup_fin : (Set.range tup).Finite := Set.finite_range tup
  have hH_eq : Height.logHeight₁ (β : K) =
      ∑ᶠ v : Place K, (v.deg : ℝ) * Real.log (v.abvMax tup) := by
    rw [Height.logHeight₁_eq_logHeight, Place.logHeight_eq_finsum htup_fin]
  have hsupp_H : Function.HasFiniteSupport
      (fun v : Place K => (v.deg : ℝ) * Real.log (v.abvMax tup)) :=
    (Place.hasFiniteSupport_log_abvMax htup_fin).subset fun v hv h0 => hv (by simp [h0])
  rw [Place.finsum_split hsupp_H] at hH_eq
  -- At every finite place `w`, `(Place.fin w).abvMax tup = 1`, so `log = 0`
  have hH_fin_zero :
      (∑ᶠ w : FinPlace K, ((Place.fin w).deg : ℝ) * Real.log ((Place.fin w).abvMax tup)) = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun w => ?_
    have hle1 : (Place.fin w).abvMax tup ≤ 1 := by
      refine Place.abvMax_le (Place.fin w) zero_le_one fun i => ?_
      fin_cases i
      · simpa [tup, Place.abv_fin] using w.abv_le_one β
      · simp [tup]
    have hge1 : 1 ≤ (Place.fin w).abvMax tup := by
      have h := Place.le_abvMax (Place.fin w) htup_fin (1 : Fin 2)
      simpa [tup] using h
    rw [le_antisymm hle1 hge1, Real.log_one, mul_zero]
  rw [hH_fin_zero, add_zero] at hH_eq
  -- Compare archimedean terms pointwise
  rw [hlogNorm_arch, hH_eq]
  refine Finset.sum_le_sum fun z _ => ?_
  have hz_pos : 0 < z (β : K) := z.pos_iff.mpr hK
  have hz_le : z (β : K) ≤ (Place.inf z).abvMax tup := by
    have h := Place.le_abvMax (Place.inf z) htup_fin (0 : Fin 2)
    change (Place.inf z).abv (tup 0) ≤ (Place.inf z).abvMax tup at h
    rw [Place.abv_inf] at h
    exact h
  simp only [Place.deg_inf]
  exact mul_le_mul_of_nonneg_left (Real.log_le_log hz_pos hz_le) (by positivity)

lemma log_absNorm_le_logNormInt_of_mem_unitaryPlaces {β : 𝓞 K} {v : FinPlace K}
    (hv : v ∈ unitaryPlaces β) :
    Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ logNormInt β := by
  rw [← localLogVal_eq_log_absNorm_of_mem_unitaryPlaces hv, logNormInt_eq_sum_activePlaces]
  have hmem_act : v ∈ activePlaces β := (Finset.mem_filter.mp hv).1
  exact Finset.single_le_sum (fun w _ => localLogVal_nonneg w β) hmem_act

end AdelicLogNorm

/-! ## Section 3: Dedekind-Different Ramification Bound & Masser `abc` Equivalence -/

section MasserAbcEquivalence

/-- Fixed-field Oesterlé–Masser–Vojta unramified-radical `abc` conjecture on a number field `K`. -/
def NumberFieldAbcOn (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ x : K, x ≠ 0 → x ≠ 1 →
        absoluteLogHeight x ≤ (1 + ε) * logarithmicRadical x + C

lemma NumberFieldAbcOn.of_global (K : Type) [Field K] [NumberField K]
    (h : NumberFieldAbcConjecture) : NumberFieldAbcOn K :=
  fun ε hε => h K ε hε

/-- Masser's ramified support `𝒬_K(a, b, c) = ∏_{𝔭 : not all ‖a‖_𝔭, ‖b‖_𝔭, ‖c‖_𝔭 equal} N(𝔭)^{e_𝔭}`
of a nonzero triple `(a, b, c) ∈ (Kˣ)³` (Masser 2002; Fellini–Murty, *J. Number Theory* 278 (2026),
§3). -/
noncomputable def masserRamifiedSupport {K : Type*} [Field K] [NumberField K]
    (a b c : K) : ℝ :=
  ∏ᶠ (v : FinPlace K),
    if ¬ (v.abv a = v.abv b ∧ v.abv b = v.abv c) then
      (Ideal.absNorm v.asIdeal : ℝ) ^ v.e
    else 1

/-- Fixed-field Masser `abc` conjecture on `K` (Masser 2002; Fellini–Murty 2026, §3):
for every `ε > 0`, there exists `C_ε > 0` such that for all `a, b, c ∈ K \ {0}` with `a + b = c`,
`Height.mulHeight ![a, b, c] ≤ C_ε * (|(NumberField.discr K : ℝ)| * masserRamifiedSupport a b c) ^ (1 + ε)`. -/
def MasserNumberFieldAbcOn (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ a b c : K, a ≠ 0 → b ≠ 0 → c ≠ 0 → a + b = c →
        Height.mulHeight ![a, b, c] ≤
          C * (|(NumberField.discr K : ℝ)| * masserRamifiedSupport a b c) ^ (1 + ε)

/-- Only finitely many finite places of a number field `K` are ramified (`1 < v.e`), proved via
Dedekind's different ideal (`pow_sub_one_dvd_differentIdeal` and `differentIdeal_ne_bot`). -/
theorem finite_ramified_finPlaces (K : Type*) [Field K] [NumberField K] :
    {v : FinPlace K | 1 < v.e}.Finite := by
  have hdiff_ne : differentIdeal ℤ (𝓞 K) ≠ ⊥ := differentIdeal_ne_bot
  set D : ℕ := Ideal.absNorm (differentIdeal ℤ (𝓞 K))
  have hD_pos : 0 < D :=
    Nat.pos_of_ne_zero ((Ideal.absNorm_eq_zero_iff).not.mpr hdiff_ne)
  have hfin_id : {I : Ideal (𝓞 K) | Ideal.absNorm I ≤ D}.Finite :=
    Ideal.finite_setOfPred_absNorm_le D
  refine (hfin_id.preimage (fun (v₁ : FinPlace K) _ (v₂ : FinPlace K) _ h =>
    IsDedekindDomain.HeightOneSpectrum.ext h)).subset ?_
  intro (v : FinPlace K) hv
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hv ⊢
  set pZ : Ideal ℤ := v.asIdeal.under ℤ
  have hpZ_eq : pZ = Ideal.span {((FinPlace.resPrime v).val : ℤ)} := by
    simpa using FinPlace.under_int v
  have hp_prime_Z : Prime ((FinPlace.resPrime v).val : ℤ) :=
    Nat.prime_iff_prime_int.mp (FinPlace.resPrime v).property
  have hpZ_ne_bot : pZ ≠ ⊥ := by
    rw [hpZ_eq]
    simp [(FinPlace.resPrime v).property.ne_zero]
  have hpZ_prime : pZ.IsPrime := by
    rw [hpZ_eq, Ideal.span_singleton_prime (by exact_mod_cast (FinPlace.resPrime v).property.ne_zero)]
    exact hp_prime_Z
  have _ : pZ.IsMaximal := hpZ_prime.isMaximal hpZ_ne_bot
  have hmap_ne_bot : pZ.map (algebraMap ℤ (𝓞 K)) ≠ ⊥ :=
    Ideal.map_ne_bot_of_ne_bot hpZ_ne_bot
  have he_mult : v.e = multiplicity v.asIdeal (pZ.map (algebraMap ℤ (𝓞 K))) :=
    Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity pZ v.asIdeal hmap_ne_bot
  have hdvd_map : v.asIdeal ^ v.e ∣ pZ.map (algebraMap ℤ (𝓞 K)) := by
    rw [he_mult]
    exact pow_multiplicity_dvd v.asIdeal (pZ.map (algebraMap ℤ (𝓞 K)))
  have hdvd_diff : v.asIdeal ^ (v.e - 1) ∣ differentIdeal ℤ (𝓞 K) :=
    pow_sub_one_dvd_differentIdeal ℤ v.asIdeal v.e hpZ_ne_bot hdvd_map
  have h1_dvd : v.asIdeal ∣ v.asIdeal ^ (v.e - 1) := by
    simpa only [pow_one] using pow_dvd_pow v.asIdeal (show 1 ≤ v.e - 1 by omega)
  have hdvd_N : Ideal.absNorm v.asIdeal ∣ D :=
    map_dvd Ideal.absNorm (h1_dvd.trans hdvd_diff)
  exact Nat.le_of_dvd hD_pos hdvd_N

/-- Comparison between `Height.logHeight₁ (a / c)` and `Height.logHeight ![a, b, c]` when
`a + b = c` (`a, b, c ∈ K \ {0}`):
`Height.logHeight₁ (a / c) ≤ Height.logHeight ![a, b, c]` and
`Height.logHeight ![a, b, c] ≤ Height.logHeight₁ (a / c) + [K : ℚ] * log 2`. -/
lemma logHeight_abc_triple_bounds {K : Type*} [Field K] [NumberField K]
    {a b c : K} (_ha : a ≠ 0) (_hb : b ≠ 0) (hc : c ≠ 0) (habc : a + b = c) :
    Height.logHeight₁ (a / c) ≤ Height.logHeight ![a, b, c] ∧
      Height.logHeight ![a, b, c] ≤
        Height.logHeight₁ (a / c) + (Module.finrank ℚ K : ℝ) * Real.log 2 := by
  set x : K := a / c
  have h1x : 1 - x = b / c := by
    dsimp only [x]
    have hb_eq : b = c - a := eq_sub_of_add_eq' habc
    rw [hb_eq, sub_div, div_self hc]
  let t2 : Fin 2 → K := ![x, 1]
  let t3 : Fin 3 → K := ![x, 1 - x, 1]
  have ht2_fin : (Set.range t2).Finite := Set.finite_range t2
  have ht3_fin : (Set.range t3).Finite := Set.finite_range t3
  have hsmul : c • t3 = ![a, b, c] := by
    ext i
    fin_cases i
    · dsimp only [Pi.smul_apply, smul_eq_mul, t3, x]
      simp [mul_div_cancel₀ a hc]
    · dsimp only [Pi.smul_apply, smul_eq_mul, t3]
      simp [h1x, mul_div_cancel₀ b hc]
    · dsimp only [Pi.smul_apply, smul_eq_mul, t3]
      simp
  have hH3_eq : Height.logHeight ![a, b, c] = Height.logHeight t3 := by
    rw [← hsmul, Height.logHeight_smul_eq_logHeight t3 hc]
  rw [hH3_eq, Height.logHeight₁_eq_logHeight x]
  change Height.logHeight t2 ≤ Height.logHeight t3 ∧
    Height.logHeight t3 ≤ Height.logHeight t2 + (Module.finrank ℚ K : ℝ) * Real.log 2
  rw [Place.logHeight_eq_finsum ht2_fin, Place.logHeight_eq_finsum ht3_fin]
  have hs2 : Function.HasFiniteSupport
      (fun v : Place K => (v.deg : ℝ) * Real.log (v.abvMax t2)) :=
    (Place.hasFiniteSupport_log_abvMax ht2_fin).subset fun v hv h0 => hv (by simp [h0])
  have hs3 : Function.HasFiniteSupport
      (fun v : Place K => (v.deg : ℝ) * Real.log (v.abvMax t3)) :=
    (Place.hasFiniteSupport_log_abvMax ht3_fin).subset fun v hv h0 => hv (by simp [h0])
  -- At every place `v`, `1 ≤ v.abvMax t2 ≤ v.abvMax t3`
  have h1_le_t2 : ∀ v : Place K, 1 ≤ v.abvMax t2 := by
    intro v
    simpa [t2] using v.le_abvMax ht2_fin (1 : Fin 2)
  have ht2_le_t3 : ∀ v : Place K, v.abvMax t2 ≤ v.abvMax t3 := by
    intro v
    refine v.abvMax_le (zero_le_one.trans (by simpa [t3] using v.le_abvMax ht3_fin (2 : Fin 3)))
      fun i => ?_
    fin_cases i
    · simpa [t2, t3] using v.le_abvMax ht3_fin (0 : Fin 3)
    · simpa [t2, t3] using v.le_abvMax ht3_fin (2 : Fin 3)
  -- At every finite place `w`, `(Place.fin w).abvMax t3 = (Place.fin w).abvMax t2`
  have hfin_eq : ∀ w : FinPlace K, (Place.fin w).abvMax t3 = (Place.fin w).abvMax t2 := by
    intro w
    refine le_antisymm ?_ (ht2_le_t3 (Place.fin w))
    refine (Place.fin w).abvMax_le (zero_le_one.trans (h1_le_t2 (Place.fin w))) fun i => ?_
    fin_cases i
    · simpa [t3, t2] using (Place.fin w).le_abvMax ht2_fin (0 : Fin 2)
    · -- Ultrametric: `w.abv (1 - x) ≤ max (w.abv 1) (w.abv x)`
      have hna : w.abv (1 - x) ≤ max (w.abv 1) (w.abv x) := by
        rw [sub_eq_add_neg]
        simpa [w.abv.map_neg] using w.isNonarchimedean 1 (-x)
      have hm1 : w.abv 1 ≤ (Place.fin w).abvMax t2 := by
        simpa [t2, Place.abv_fin] using (Place.fin w).le_abvMax ht2_fin (1 : Fin 2)
      have hmx : w.abv x ≤ (Place.fin w).abvMax t2 := by
        simpa [t2, Place.abv_fin] using (Place.fin w).le_abvMax ht2_fin (0 : Fin 2)
      simpa [t3, Place.abv_fin] using hna.trans (max_le hm1 hmx)
    · simpa [t3, t2] using (Place.fin w).le_abvMax ht2_fin (1 : Fin 2)
  -- At every infinite place `z`, `(Place.inf z).abvMax t3 ≤ 2 * (Place.inf z).abvMax t2`
  have hinf_le : ∀ z : InfinitePlace K,
      (Place.inf z).abvMax t3 ≤ 2 * (Place.inf z).abvMax t2 := by
    intro z
    have hM_ge1 : 1 ≤ (Place.inf z).abvMax t2 := h1_le_t2 (Place.inf z)
    refine (Place.inf z).abvMax_le (by linarith) fun i => ?_
    fin_cases i
    · have h0 : z.val x ≤ (Place.inf z).abvMax t2 := by
        have h := (Place.inf z).le_abvMax ht2_fin (0 : Fin 2)
        simpa [t2, Place.abv_inf] using h
      change z.val x ≤ 2 * (Place.inf z).abvMax t2
      linarith
    · have htri : z.val (1 - x) ≤ z.val 1 + z.val x := by
        rw [sub_eq_add_neg, ← z.val.map_neg x]
        exact z.val.add_le 1 (-x)
      have h0 : z.val x ≤ (Place.inf z).abvMax t2 := by
        have h := (Place.inf z).le_abvMax ht2_fin (0 : Fin 2)
        simpa [t2, Place.abv_inf] using h
      rw [map_one] at htri
      change z.val (1 - x) ≤ 2 * (Place.inf z).abvMax t2
      linarith
    · simpa [t3, Place.abv_inf] using by linarith
  rw [Place.finsum_split hs2, Place.finsum_split hs3]
  have hfin_sum_eq :
      (∑ᶠ w : FinPlace K, ((Place.fin w).deg : ℝ) * Real.log ((Place.fin w).abvMax t3)) =
        ∑ᶠ w : FinPlace K, ((Place.fin w).deg : ℝ) * Real.log ((Place.fin w).abvMax t2) := by
    refine finsum_congr fun w => ?_
    rw [hfin_eq w]
  rw [hfin_sum_eq]
  constructor
  · refine add_le_add_left (Finset.sum_le_sum fun z _ => ?_) _
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Real.log_le_log (zero_lt_one.trans_le (h1_le_t2 (Place.inf z))) (ht2_le_t3 (Place.inf z))
  · have hsum_deg :
        (∑ z : InfinitePlace K, ((Place.inf z).deg : ℝ)) = (Module.finrank ℚ K : ℝ) := by
      have hw := Place.sum_weight_inf K
      have hmul : (Module.finrank ℚ K : ℝ) * (∑ v : InfinitePlace K, (Place.inf v).weight) =
          ∑ z : InfinitePlace K, ((Place.inf z).deg : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        unfold Place.weight
        field_simp [(finrank_rat_cast_pos K).ne']
      rw [hw, mul_one] at hmul
      exact hmul.symm
    have harch :
        (∑ z : InfinitePlace K, ((Place.inf z).deg : ℝ) * Real.log ((Place.inf z).abvMax t3)) ≤
          (∑ z : InfinitePlace K, ((Place.inf z).deg : ℝ) * Real.log ((Place.inf z).abvMax t2)) +
            (Module.finrank ℚ K : ℝ) * Real.log 2 := by
      rw [← hsum_deg, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun z _ => ?_
      have hpos2 : 0 < (Place.inf z).abvMax t2 := zero_lt_one.trans_le (h1_le_t2 (Place.inf z))
      have hpos3 : 0 < (Place.inf z).abvMax t3 := hpos2.trans_le (ht2_le_t3 (Place.inf z))
      have hlog : Real.log ((Place.inf z).abvMax t3) ≤
          Real.log ((Place.inf z).abvMax t2) + Real.log 2 := by
        have h1 := Real.log_le_log hpos3 (hinf_le z)
        rw [Real.log_mul two_ne_zero hpos2.ne'] at h1
        linarith
      have hd_nn : (0 : ℝ) ≤ ((Place.inf z).deg : ℝ) := by positivity
      nlinarith
    linarith

/-- Comparison between `masserRamifiedSupport a b c` and `[K : ℚ] * logarithmicRadical (a / c)`
when `a + b = c` (`a, b, c ∈ K \ {0}`): their logarithms agree up to the fixed ramification
constant `R_K = ∑_{v : 1 < v.e} (v.e - 1) * log N(v)` of the field `K`. -/
lemma log_masserRamifiedSupport_bounds {K : Type*} [Field K] [NumberField K] :
    ∃ R_K : ℝ, 0 ≤ R_K ∧
      ∀ {a b c : K}, a ≠ 0 → b ≠ 0 → c ≠ 0 → a + b = c →
        0 < masserRamifiedSupport a b c ∧
        (Module.finrank ℚ K : ℝ) * logarithmicRadical (a / c) ≤
          Real.log (masserRamifiedSupport a b c) ∧
        Real.log (masserRamifiedSupport a b c) ≤
          (Module.finrank ℚ K : ℝ) * logarithmicRadical (a / c) + R_K := by
  have hram_fin := finite_ramified_finPlaces K
  let R_set : Finset (FinPlace K) := hram_fin.toFinset
  let R_K : ℝ :=
    ∑ v ∈ R_set, ((v.e - 1 : ℕ) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)
  have hRK_nn : 0 ≤ R_K :=
    Finset.sum_nonneg fun v _ => mul_nonneg (by positivity) (log_absNorm_pos v).le
  refine ⟨R_K, hRK_nn, ?_⟩
  intro a b c ha hb hc habc
  set x : K := a / c
  have hx0 : x ≠ 0 := div_ne_zero ha hc
  have hx1 : x ≠ 1 := by
    intro h1
    have hac : a = c := (div_eq_one_iff_eq hc).mp h1
    have hb0 : b = 0 := by linear_combination habc - hac
    exact hb hb0
  have h1x : 1 - x = b / c := by
    dsimp only [x]
    have hb_eq : b = c - a := eq_sub_of_add_eq' habc
    rw [hb_eq, sub_div, div_self hc]
  -- Identify the support condition at each `v : FinPlace K` with `v.mathlib ∈ abcFinSupport x hx0 hx1`
  have hcond_iff : ∀ v : FinPlace K,
      ¬ (v.abv a = v.abv b ∧ v.abv b = v.abv c) ↔ v.mathlib ∈ abcFinSupport x hx0 hx1 := by
    intro v
    rw [mem_abcFinSupport_iff hx0 hx1 v.mathlib]
    have hv_x : v.mathlib x = 1 ↔ v.abv a = v.abv c := by
      rw [← v.abv_pow_deg x, pow_eq_one_iff_of_nonneg (v.abv.nonneg x) v.deg_pos.ne']
      dsimp only [x]
      rw [map_div₀, div_eq_one_iff_eq (v.abv.pos hc).ne']
    have hv_1x : v.mathlib (1 - x) = 1 ↔ v.abv b = v.abv c := by
      rw [← v.abv_pow_deg (1 - x), pow_eq_one_iff_of_nonneg (v.abv.nonneg _) v.deg_pos.ne', h1x,
        map_div₀, div_eq_one_iff_eq (v.abv.pos hc).ne']
    rw [ne_eq, ne_eq, hv_x, hv_1x]
    constructor
    · intro h
      by_contra hboth
      push Not at hboth
      exact h ⟨hboth.1.trans hboth.2.symm, hboth.2⟩
    · rintro (hna | hnb) ⟨hab, hbc⟩
      · exact hna (hab.trans hbc)
      · exact hnb hbc
  let S_place : Finset (FinPlace K) :=
    (abcFinSupport x hx0 hx1).map FinitePlace.equivHeightOneSpectrum.toEmbedding
  have hmem_S_place : ∀ v : FinPlace K, v ∈ S_place ↔ v.mathlib ∈ abcFinSupport x hx0 hx1 := by
    intro v
    simp only [S_place, Finset.mem_map, Equiv.coe_toEmbedding]
    refine ⟨fun ⟨w, hw, heq⟩ => ?_, fun hv => ⟨v.mathlib, hv, ?_⟩⟩
    · subst heq
      change FinitePlace.equivHeightOneSpectrum.symm (FinitePlace.equivHeightOneSpectrum w) ∈ _
      rwa [Equiv.symm_apply_apply]
    · simp [FinPlace.mathlib]
  have hmasser_eq :
      masserRamifiedSupport a b c =
        ∏ v ∈ S_place, (Ideal.absNorm v.asIdeal : ℝ) ^ v.e := by
    unfold masserRamifiedSupport
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := S_place)]
    · refine Finset.prod_congr rfl fun v hv => ?_
      have hc1 : ¬ (v.abv a = v.abv b ∧ v.abv b = v.abv c) :=
        (hcond_iff v).mpr ((hmem_S_place v).mp hv)
      simp [hc1]
    · intro v hv
      rw [Function.mem_mulSupport] at hv
      rw [Finset.mem_coe, hmem_S_place, ← hcond_iff]
      intro hfalse
      exact hv (if_neg (not_not.mpr hfalse))
  have hmasser_pos : 0 < masserRamifiedSupport a b c := by
    rw [hmasser_eq]
    refine Finset.prod_pos fun v _ => pow_pos ?_ _
    exact_mod_cast (zero_lt_one.trans (one_lt_absNorm_of_finPlace v))
  have hlog_masser :
      Real.log (masserRamifiedSupport a b c) =
        ∑ v ∈ S_place, (v.e : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
    rw [hmasser_eq, Real.log_prod]
    · refine Finset.sum_congr rfl fun v _ => Real.log_pow _ _
    · intro v _
      exact (pow_pos (by exact_mod_cast (zero_lt_one.trans (one_lt_absNorm_of_finPlace v))) _).ne'
  have hrad_eq :
      (Module.finrank ℚ K : ℝ) * logarithmicRadical x =
        ∑ v ∈ S_place, Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
    rw [finrank_mul_logarithmicRadical_eq hx0 hx1]
    simp only [S_place, Finset.sum_map, Equiv.coe_toEmbedding,
      FinitePlace.equivHeightOneSpectrum_apply]
  refine ⟨hmasser_pos, ?_, ?_⟩
  · rw [hrad_eq, hlog_masser]
    refine Finset.sum_le_sum fun v _ => ?_
    have he1 : (1 : ℝ) ≤ (v.e : ℝ) := by exact_mod_cast v.e_pos
    exact le_mul_of_one_le_left (log_absNorm_pos v).le he1
  · rw [hrad_eq, hlog_masser]
    have hsplit_sum :
        (∑ v ∈ S_place, (v.e : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) =
          (∑ v ∈ S_place, Real.log (Ideal.absNorm v.asIdeal : ℝ)) +
            ∑ v ∈ S_place, ((v.e - 1 : ℕ) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      have he_pos := v.e_pos
      have hcast : (v.e : ℝ) = 1 + ((v.e - 1 : ℕ) : ℝ) := by
        have : v.e = 1 + (v.e - 1) := by omega
        exact_mod_cast this
      rw [hcast]
      ring
    rw [hsplit_sum]
    have hextra_le :
        (∑ v ∈ S_place, ((v.e - 1 : ℕ) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) ≤ R_K := by
      have hfilt :
          (∑ v ∈ S_place, ((v.e - 1 : ℕ) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) =
            ∑ v ∈ S_place ∩ R_set, ((v.e - 1 : ℕ) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
        symm
        refine Finset.sum_subset Finset.inter_subset_left fun v hv hnot => ?_
        have hnotR : v ∉ R_set := fun hR => hnot (Finset.mem_inter.mpr ⟨hv, hR⟩)
        have hle1 : v.e ≤ 1 := by
          simp only [R_set, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_lt] at hnotR
          exact hnotR
        have he1 : v.e - 1 = 0 := by omega
        simp [he1]
      rw [hfilt]
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        fun v _ _ => mul_nonneg (by positivity) (log_absNorm_pos v).le
    linarith

/-- **Equivalence of Fixed-Field Oesterlé–Masser–Vojta and Masser `abc` Conjectures**:
For every algebraic number field `K`, `NumberFieldAbcOn K ↔ MasserNumberFieldAbcOn K`. -/
theorem numberFieldAbcOn_iff_masserNumberFieldAbcOn (K : Type*) [Field K] [NumberField K] :
    NumberFieldAbcOn K ↔ MasserNumberFieldAbcOn K := by
  obtain ⟨R_K, hRK_nn, hR_bounds⟩ := log_masserRamifiedSupport_bounds (K := K)
  set d_r : ℝ := (Module.finrank ℚ K : ℝ)
  have hd_pos : 0 < d_r := finrank_rat_cast_pos K
  have hdiscr_ne : (NumberField.discr K : ℝ) ≠ 0 :=
    Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K)
  have hdiscr_pos : 0 < |(NumberField.discr K : ℝ)| := abs_pos.mpr hdiscr_ne
  constructor
  · intro habc ε hε
    obtain ⟨C₀, hC₀_pos, hC₀⟩ := habc ε hε
    -- Multiply `absoluteLogHeight x ≤ (1 + ε) * logarithmicRadical x + C₀` by `d_r`
    let B : ℝ := d_r * C₀ + d_r * Real.log 2 + (1 + ε) * |Real.log (|(NumberField.discr K : ℝ)|)|
    refine ⟨Real.exp B, Real.exp_pos B, ?_⟩
    intro a b c ha hb hc habc
    set x : K := a / c
    have hx0 : x ≠ 0 := div_ne_zero ha hc
    have hx1 : x ≠ 1 := by
      intro h1
      have hac : a = c := (div_eq_one_iff_eq hc).mp h1
      exact hb (by linear_combination habc - hac)
    have hH_bounds := logHeight_abc_triple_bounds ha hb hc habc
    have hM_bounds := hR_bounds ha hb hc habc
    have habc_x := hC₀ x hx0 hx1
    have hlogH1 : Height.logHeight₁ x ≤ (1 + ε) * (d_r * logarithmicRadical x) + d_r * C₀ := by
      have hmul := mul_le_mul_of_nonneg_left habc_x hd_pos.le
      rw [← logHeight₁_eq_finrank_mul_absoluteLogHeight] at hmul
      dsimp only [d_r] at hmul ⊢
      linarith
    have hprod_pos : 0 < |(NumberField.discr K : ℝ)| * masserRamifiedSupport a b c :=
      mul_pos hdiscr_pos hM_bounds.1
    have hlog_le :
        Height.logHeight ![a, b, c] ≤
          B + (1 + ε) * Real.log (|(NumberField.discr K : ℝ)| * masserRamifiedSupport a b c) := by
      rw [Real.log_mul hdiscr_pos.ne' hM_bounds.1.ne']
      have hneg_abs : -|Real.log (|(NumberField.discr K : ℝ)|)| ≤
          Real.log |(NumberField.discr K : ℝ)| := neg_abs_le _
      dsimp only [B]
      nlinarith [hH_bounds.2, hM_bounds.2.1]
    rw [← Real.exp_log (Height.mulHeight_pos ![a, b, c]), ← Height.logHeight_eq_log_mulHeight,
      ← Real.exp_log (Real.rpow_pos_of_pos hprod_pos (1 + ε)),
      Real.log_rpow hprod_pos, ← Real.exp_add]
    exact Real.exp_le_exp.mpr hlog_le
  · intro hmasser ε hε
    obtain ⟨C₀, hC₀_pos, hC₀⟩ := hmasser ε hε
    let B : ℝ :=
      (|Real.log C₀| + (1 + ε) * (|Real.log (|(NumberField.discr K : ℝ)|)| + R_K)) / d_r + 1
    have hB_pos : 0 < B := by
      dsimp only [B]
      positivity
    refine ⟨B, hB_pos, ?_⟩
    intro x hx0 hx1
    have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
    have habc : x + (1 - x) = (1 : K) := add_sub_cancel x 1
    have hH_bounds := logHeight_abc_triple_bounds hx0 h1x one_ne_zero habc
    have hM_bounds := hR_bounds hx0 h1x one_ne_zero habc
    have hm_inst := hC₀ x (1 - x) 1 hx0 h1x one_ne_zero habc
    have hprod_pos : 0 < |(NumberField.discr K : ℝ)| * masserRamifiedSupport x (1 - x) 1 :=
      mul_pos hdiscr_pos hM_bounds.1
    have hlog_inst :
        Height.logHeight ![x, 1 - x, 1] ≤
          Real.log C₀ +
            (1 + ε) * (Real.log |(NumberField.discr K : ℝ)| +
              Real.log (masserRamifiedSupport x (1 - x) 1)) := by
      have h1 := Real.log_le_log (Height.mulHeight_pos ![x, 1 - x, 1]) hm_inst
      rw [← Height.logHeight_eq_log_mulHeight,
        Real.log_mul hC₀_pos.ne' (Real.rpow_pos_of_pos hprod_pos _).ne',
        Real.log_rpow hprod_pos, Real.log_mul hdiscr_pos.ne' hM_bounds.1.ne'] at h1
      exact h1
    have hdiv1 : x / 1 = x := div_one x
    rw [hdiv1] at hH_bounds hM_bounds
    have hle_d :
        Height.logHeight₁ x ≤
          (1 + ε) * (d_r * logarithmicRadical x) +
            (|Real.log C₀| + (1 + ε) * (|Real.log (|(NumberField.discr K : ℝ)|)| + R_K)) := by
      have hc1 : Real.log C₀ ≤ |Real.log C₀| := le_abs_self _
      have hc2 : Real.log |(NumberField.discr K : ℝ)| ≤ |Real.log (|(NumberField.discr K : ℝ)|)| :=
        le_abs_self _
      nlinarith [hH_bounds.1, hM_bounds.2.2]
    unfold absoluteLogHeight
    rw [div_le_iff₀ hd_pos]
    dsimp only [B, d_r] at hle_d ⊢
    have hcancel :
        ((|Real.log C₀| + (1 + ε) * (|Real.log (|(NumberField.discr K : ℝ)|)| + R_K)) /
          (Module.finrank ℚ K : ℝ) + 1) * (Module.finrank ℚ K : ℝ) =
        (|Real.log C₀| + (1 + ε) * (|Real.log (|(NumberField.discr K : ℝ)|)| + R_K)) +
          (Module.finrank ℚ K : ℝ) := by
      rw [add_mul, div_mul_cancel₀ _ hd_pos.ne', one_mul]
    linarith

end MasserAbcEquivalence

/-! ## Section 4: Siegel-Free Cyclotomic Unitary Mass Lower Bound under `NumberFieldAbcOn K` -/

section CyclotomicUnitaryMass

variable {K : Type*} [Field K] [NumberField K]

/-- Divisor sum `σ₁(m) = ∑_{d ∣ m} d`. -/
def sigmaOne (m : ℕ) : ℕ :=
  ∑ d ∈ m.divisors, d

/-- Divisor count `τ(m) = #m.divisors`. -/
def tauCount (m : ℕ) : ℕ :=
  m.divisors.card

lemma self_le_sigmaOne {m : ℕ} (hm : 0 < m) : m ≤ sigmaOne m := by
  unfold sigmaOne
  exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors_self m hm.ne')

lemma moebius_id_eq_totient {m : ℕ} (hm : 0 < m) :
    ∑ x ∈ m.divisorsAntidiagonal, (μ x.1 : ℝ) * (x.2 : ℝ) = (Nat.totient m : ℝ) := by
  have hinv :=
    (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
      (f := fun i => (Nat.totient i : ℝ)) (g := fun n => (n : ℝ))).mp
  refine hinv (fun n _ => ?_) m hm
  exact_mod_cast Nat.sum_totient n

/-- Under `NumberFieldAbcOn K`, for every nonzero non-root-of-unity `α : 𝓞 K` and every `ε > 0`,
there exists `A > 0` such that for all `m ≥ 1`, both
`|logNormInt (α ^ m - 1) - m * logHeight₁ (α : K)| ≤ ε * m * logHeight₁ (α : K) + A` and
`∑ v ∈ powerfulPlaces (α ^ m - 1), localLogVal v (α ^ m - 1) ≤ ε * m * logHeight₁ (α : K) + A`. -/
lemma logNormInt_pow_sub_one_and_powerful_bounds (habc : NumberFieldAbcOn K)
    {α : 𝓞 K} (hα0 : α ≠ 0) (hord : ¬ IsOfFinOrder α)
    {ε : ℝ} (hε : 0 < ε) :
    let h0 : ℝ := Height.logHeight₁ (α : K)
    ∃ A : ℝ, 0 < A ∧
      ∀ {m : ℕ}, 0 < m →
        |logNormInt (α ^ m - 1) - (m : ℝ) * h0| ≤ ε * (m : ℝ) * h0 + A ∧
        (∑ v ∈ powerfulPlaces (α ^ m - 1), localLogVal v (α ^ m - 1)) ≤
          ε * (m : ℝ) * h0 + A := by
  intro h0
  have ha0 : (α : K) ≠ 0 := fun h =>
    hα0 (FaithfulSMul.algebraMap_injective (𝓞 K) K (by simpa using h))
  have ha_ord : ¬ IsOfFinOrder (α : K) := by
    intro hfin
    obtain ⟨m, hm, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    apply hord
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, ?_⟩
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    simpa [← RingOfIntegers.coe_eq_algebraMap] using hpow
  have hh0_pos : 0 < h0 := logHeight₁_pos_of_ne_zero_of_not_isOfFinOrder ha0 ha_ord
  set d_r : ℝ := (Module.finrank ℚ K : ℝ)
  have hd_pos : 0 < d_r := finrank_rat_cast_pos K
  -- Choose `δ = min (ε / 2) (1 / 2) > 0`
  set δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have h2δ_le_ε : 2 * δ ≤ ε := by
    have : δ ≤ ε / 2 := min_le_left _ _
    linarith
  obtain ⟨C_δ, hC_pos, hC_δ⟩ := habc δ hδ_pos
  -- Fixed finite contribution from places dividing `α`
  let C_α : ℝ := ∑ v ∈ activePlaces α, Real.log (Ideal.absNorm v.asIdeal : ℝ)
  have hCα_nn : 0 ≤ C_α := Finset.sum_nonneg fun v _ => (log_absNorm_pos v).le
  let A : ℝ := 2 * ((1 + δ) * (C_α + d_r * Real.log 2) + d_r * C_δ) + d_r * Real.log 2 + 1
  have hA_pos : 0 < A := by
    dsimp only [A]
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  refine ⟨A, hA_pos, ?_⟩
  intro m hm
  set β : 𝓞 K := α ^ m - 1
  have hβ_ne : β ≠ 0 := by
    intro h0_β
    have hpow1 : α ^ m = 1 := sub_eq_zero.mp h0_β
    exact hord (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, hpow1⟩)
  -- Upper bound `logNormInt β ≤ m * h0 + d_r * log 2`
  have hupper : logNormInt β ≤ (m : ℝ) * h0 + d_r * Real.log 2 := by
    have h1 : logNormInt β ≤ Height.logHeight₁ (β : K) := logNormInt_le_logHeight₁ hβ_ne
    have hcoe : (β : K) = (α : K) ^ m - 1 := by simp [β]
    rw [hcoe] at h1
    have h2 := Height.logHeight₁_sub_le ((α : K) ^ m) 1
    rw [Height.logHeight₁_pow, Height.logHeight₁_one, add_zero,
      NumberField.totalWeight_eq_finrank] at h2
    dsimp only [h0, d_r] at h1 h2 ⊢
    linarith
  -- Decompose `logNormInt β = u_m + w_m`
  set u_m : ℝ := ∑ v ∈ unitaryPlaces β, localLogVal v β
  set w_m : ℝ := ∑ v ∈ powerfulPlaces β, localLogVal v β
  have huw_eq : logNormInt β = u_m + w_m := logNormInt_eq_unitary_add_powerful β
  have hu_nn : 0 ≤ u_m := Finset.sum_nonneg fun v _ => localLogVal_nonneg v β
  have hw_nn : 0 ≤ w_m := Finset.sum_nonneg fun v _ => localLogVal_nonneg v β
  -- Bound `[K : ℚ] * logarithmicRadical ((α : K) ^ m) ≤ C_α + u_m + w_m / 2`
  set x : K := (α : K) ^ m
  have hx0 : x ≠ 0 := pow_ne_zero m ha0
  have hx1 : x ≠ 1 := by
    intro h1
    apply hβ_ne
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    simpa [β, x, ← RingOfIntegers.coe_eq_algebraMap] using sub_eq_zero.mpr h1
  have hrad_le : d_r * logarithmicRadical x ≤ C_α + u_m + w_m / 2 := by
    dsimp only [d_r]
    rw [finrank_mul_logarithmicRadical_eq hx0 hx1]
    -- Map `abcFinSupport x hx0 hx1` to `FinPlace K` and cover by `activePlaces α ∪ unitaryPlaces β ∪ powerfulPlaces β`
    let S_x : Finset (FinPlace K) :=
      (abcFinSupport x hx0 hx1).map FinitePlace.equivHeightOneSpectrum.toEmbedding
    have hsum_map :
        (∑ v ∈ abcFinSupport x hx0 hx1, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) =
          ∑ v ∈ S_x, Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
      simp [S_x, Finset.sum_map, FinitePlace.equivHeightOneSpectrum_apply]
    rw [hsum_map]
    have hcov : S_x ⊆ activePlaces α ∪ (unitaryPlaces β ∪ powerfulPlaces β) := by
      intro v hv
      have hmem_abc : v.mathlib ∈ abcFinSupport x hx0 hx1 := by
        rcases Finset.mem_map.mp hv with ⟨w, hw, heq⟩
        subst heq
        change FinitePlace.equivHeightOneSpectrum.symm (FinitePlace.equivHeightOneSpectrum w) ∈ _
        rwa [Equiv.symm_apply_apply]
      rw [mem_abcFinSupport_iff hx0 hx1] at hmem_abc
      simp only [Finset.mem_union]
      rcases hmem_abc with hvx | hv1x
      · left
        rw [mem_activePlaces_iff]
        refine ⟨hα0, ?_⟩
        have hpow_ne1 : v.abv ((α : K) ^ m) ≠ 1 := by
          intro h1
          apply hvx
          rw [← v.abv_pow_deg x]
          dsimp only [x]
          rw [h1, one_pow]
        have hα_ne1 : v.abv (α : K) ≠ 1 := by
          intro h1
          apply hpow_ne1
          rw [map_pow, h1, one_pow]
        exact not_not.mp (mt (v.abv_eq_one_iff α).mpr hα_ne1)
      · right
        have h1x_eq : 1 - x = -((β : K)) := by simp [x, β]
        have hβ_ne1 : v.abv (β : K) ≠ 1 := by
          intro h1
          apply hv1x
          rw [← v.abv_pow_deg (1 - x), h1x_eq, v.abv.map_neg, h1, one_pow]
        have hβ_mem : β ∈ v.asIdeal := not_not.mp (mt (v.abv_eq_one_iff β).mpr hβ_ne1)
        by_cases hsq : β ∈ v.asIdeal ^ 2
        · exact Or.inr ((mem_powerfulPlaces_iff hβ_ne).mpr hsq)
        · exact Or.inl ((mem_unitaryPlaces_iff hβ_ne).mpr ⟨hβ_mem, hsq⟩)
    have h1 :
        (∑ v ∈ S_x, Real.log (Ideal.absNorm v.asIdeal : ℝ)) ≤
          ∑ v ∈ activePlaces α ∪ (unitaryPlaces β ∪ powerfulPlaces β),
            Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hcov fun v _ _ => (log_absNorm_pos v).le
    have hsum_un : ∀ (s₁ s₂ : Finset (FinPlace K)),
        (∑ v ∈ s₁ ∪ s₂, Real.log (Ideal.absNorm v.asIdeal : ℝ)) ≤
          (∑ v ∈ s₁, Real.log (Ideal.absNorm v.asIdeal : ℝ)) +
            ∑ v ∈ s₂, Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
      intro s₁ s₂
      have hu := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂)
        (f := fun v => Real.log (Ideal.absNorm v.asIdeal : ℝ))
      have hi : 0 ≤ ∑ v ∈ s₁ ∩ s₂, Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
        Finset.sum_nonneg fun v _ => (log_absNorm_pos v).le
      linarith
    have h2 :
        (∑ v ∈ activePlaces α ∪ (unitaryPlaces β ∪ powerfulPlaces β),
            Real.log (Ideal.absNorm v.asIdeal : ℝ)) ≤
          (∑ v ∈ activePlaces α, Real.log (Ideal.absNorm v.asIdeal : ℝ)) +
            ((∑ v ∈ unitaryPlaces β, Real.log (Ideal.absNorm v.asIdeal : ℝ)) +
              ∑ v ∈ powerfulPlaces β, Real.log (Ideal.absNorm v.asIdeal : ℝ)) := by
      linarith [hsum_un (activePlaces α) (unitaryPlaces β ∪ powerfulPlaces β),
        hsum_un (unitaryPlaces β) (powerfulPlaces β)]
    have hu_eq :
        (∑ v ∈ unitaryPlaces β, Real.log (Ideal.absNorm v.asIdeal : ℝ)) = u_m := by
      dsimp only [u_m]
      exact Finset.sum_congr rfl fun v hv => (localLogVal_eq_log_absNorm_of_mem_unitaryPlaces hv).symm
    have hw_half :
        (∑ v ∈ powerfulPlaces β, Real.log (Ideal.absNorm v.asIdeal : ℝ)) ≤ w_m / 2 := by
      have h2w :
          2 * (∑ v ∈ powerfulPlaces β, Real.log (Ideal.absNorm v.asIdeal : ℝ)) ≤ w_m := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun v hv => two_mul_log_absNorm_le_localLogVal_of_mem_powerfulPlaces hv
      linarith
    linarith
  -- Apply `NumberFieldAbcOn K` at `x = (α : K) ^ m`
  have habc_inst := hC_δ x hx0 hx1
  have habc_d : (m : ℝ) * h0 ≤ (1 + δ) * (C_α + u_m + w_m / 2) + d_r * C_δ := by
    have hmul := mul_le_mul_of_nonneg_left habc_inst hd_pos.le
    rw [← logHeight₁_eq_finrank_mul_absoluteLogHeight] at hmul
    have hpow_h : Height.logHeight₁ x = (m : ℝ) * h0 := Height.logHeight₁_pow (α : K) m
    rw [hpow_h] at hmul
    dsimp only [d_r] at hmul
    nlinarith
  -- Deduce both `w_m ≤ ε * m * h0 + A` and `|logNormInt β - m * h0| ≤ ε * m * h0 + A`
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hdr_log2 : 0 ≤ d_r * Real.log 2 := mul_nonneg hd_pos.le hlog2_nn
  have hdr_Cδ : 0 ≤ d_r * C_δ := mul_nonneg hd_pos.le hC_pos.le
  have h1δ_Cα : 0 ≤ (1 + δ) * (C_α + d_r * Real.log 2) := by positivity
  have hw_le : w_m ≤ ε * (m : ℝ) * h0 + A := by
    -- From `u_m + w_m ≤ m * h0 + d_r * log 2`, `u_m + w_m / 2 ≤ m * h0 + d_r * log 2 - w_m / 2`
    have hhalf_w : (1 + δ) * (w_m / 2) ≤
        δ * (m : ℝ) * h0 + (1 + δ) * (C_α + d_r * Real.log 2) + d_r * C_δ := by
      nlinarith
    have hw_2δ : w_m ≤ 2 * δ * (m : ℝ) * h0 +
        2 * ((1 + δ) * (C_α + d_r * Real.log 2) + d_r * C_δ) := by
      nlinarith
    have h2δ_m : 2 * δ * (m : ℝ) * h0 ≤ ε * (m : ℝ) * h0 := by
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) * h0 := by positivity
      nlinarith
    dsimp only [A]
    linarith
  have habs_le : |logNormInt β - (m : ℝ) * h0| ≤ ε * (m : ℝ) * h0 + A := by
    rw [abs_le]
    constructor
    · -- Lower bound `logNormInt β - m * h0 ≥ -(ε * m * h0 + A)`
      -- Since `(1 + δ) * logNormInt β ≥ (1 + δ) * (u_m + w_m / 2) ≥ m * h0 - (1 + δ) * C_α - d_r * C_δ`
      have h1 : (m : ℝ) * h0 ≤ (1 + δ) * logNormInt β + (1 + δ) * C_α + d_r * C_δ := by
        nlinarith [logNormInt_nonneg β]
      -- Multiply by `1`: `(m * h0 - logNormInt β) ≤ δ * logNormInt β + ... ≤ δ * (m * h0 + d_r * log 2) + ...`
      have h2 : (m : ℝ) * h0 - logNormInt β ≤
          δ * ((m : ℝ) * h0 + d_r * Real.log 2) + (1 + δ) * C_α + d_r * C_δ := by
        nlinarith
      have hδ_le_ε : δ ≤ ε := by linarith
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) * h0 := by positivity
      have hδ_m : δ * ((m : ℝ) * h0) ≤ ε * (m : ℝ) * h0 := by nlinarith
      dsimp only [A]
      nlinarith
    · -- Upper bound `logNormInt β - m * h0 ≤ d_r * log 2 ≤ ε * m * h0 + A`
      have hm_nn : (0 : ℝ) ≤ ε * (m : ℝ) * h0 := by positivity
      dsimp only [A]
      linarith
  exact ⟨habs_le, hw_le⟩

/-- **Siegel-Free Cyclotomic Unitary Mass Lower Bound**:
Under `NumberFieldAbcOn K`, for every nonzero non-root-of-unity `α : 𝓞 K` and every `ε > 0`,
there exists `A > 0` such that for all `m ≥ 1`,
`((Nat.totient m : ℝ) - 2 * ε * (sigmaOne m : ℝ)) * Height.logHeight₁ (α : K) -
    A * ((tauCount m : ℝ) + 1) ≤
  ∑ v ∈ unitaryPlaces (α ^ m - 1), localLogVal v (cyclotomicEval α m)`. -/
theorem sum_unitary_cyclotomicEval_ge (habc : NumberFieldAbcOn K)
    {α : 𝓞 K} (hα0 : α ≠ 0) (hord : ¬ IsOfFinOrder α)
    {ε : ℝ} (hε : 0 < ε) :
    let h0 : ℝ := Height.logHeight₁ (α : K)
    ∃ A : ℝ, 0 < A ∧
      ∀ {m : ℕ}, 0 < m →
        ((Nat.totient m : ℝ) - 2 * ε * (sigmaOne m : ℝ)) * h0 -
            A * ((tauCount m : ℝ) + 1) ≤
          ∑ v ∈ unitaryPlaces (α ^ m - 1), localLogVal v (cyclotomicEval α m) := by
  intro h0
  obtain ⟨A, hA_pos, hbounds⟩ :=
    logNormInt_pow_sub_one_and_powerful_bounds habc hα0 hord hε
  refine ⟨A, hA_pos, ?_⟩
  intro m hm
  -- 1. Möbius inversion on `g n = logNormInt (α ^ n - 1)` and `f r = logNormInt (cyclotomicEval α r)`
  let f : ℕ → ℝ := fun r => if r = 0 then 0 else logNormInt (cyclotomicEval α r)
  let g : ℕ → ℝ := fun n => if n = 0 then 0 else logNormInt (α ^ n - 1)
  have hsum_fg : ∀ n > 0, ∑ r ∈ n.divisors, f r = g n := by
    intro n hn
    dsimp only [f, g]
    rw [if_neg hn.ne', ← prod_cyclotomicEval_eq_pow_sub_one hn α,
      logNormInt_prod n.divisors (fun r => cyclotomicEval α r)]
    · refine Finset.sum_congr rfl fun r hr => ?_
      have hr_pos : 0 < r := Nat.pos_of_mem_divisors hr
      rw [if_neg hr_pos.ne']
    · intro r hr
      exact cyclotomicEval_ne_zero_of_not_isOfFinOrder hord (Nat.pos_of_mem_divisors hr)
  have hmoeb :
      ∑ x ∈ m.divisorsAntidiagonal, (μ x.1 : ℝ) * g x.2 = logNormInt (cyclotomicEval α m) := by
    have h1 := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f := f) (g := g)).mp hsum_fg m hm
    simpa [f, hm.ne'] using h1
  -- 2. Approximate `g x.2 = x.2 * h0 + E x.2`
  let E : ℕ → ℝ := fun n => g n - (n : ℝ) * h0
  have hg_split : ∀ x ∈ m.divisorsAntidiagonal,
      (μ x.1 : ℝ) * g x.2 = (μ x.1 : ℝ) * (x.2 : ℝ) * h0 + (μ x.1 : ℝ) * E x.2 := by
    intro x _
    dsimp only [E]
    ring
  have hcyc_expand :
      logNormInt (cyclotomicEval α m) =
        (Nat.totient m : ℝ) * h0 + ∑ x ∈ m.divisorsAntidiagonal, (μ x.1 : ℝ) * E x.2 := by
    rw [← hmoeb, Finset.sum_congr rfl hg_split, Finset.sum_add_distrib, ← Finset.sum_mul,
      moebius_id_eq_totient hm]
  -- Bound the error sum over `m.divisorsAntidiagonal`
  have herr_le :
      |(∑ x ∈ m.divisorsAntidiagonal, (μ x.1 : ℝ) * E x.2)| ≤
        ε * (sigmaOne m : ℝ) * h0 + A * (tauCount m : ℝ) := by
    calc
      |(∑ x ∈ m.divisorsAntidiagonal, (μ x.1 : ℝ) * E x.2)|
        ≤ ∑ x ∈ m.divisorsAntidiagonal, |(μ x.1 : ℝ) * E x.2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x ∈ m.divisorsAntidiagonal, (ε * (x.2 : ℝ) * h0 + A) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hx2_mem : x.2 ∈ m.divisors := Nat.snd_mem_divisors_of_mem_antidiagonal hx
          have hx2_pos : 0 < x.2 := Nat.pos_of_mem_divisors hx2_mem
          have hE_le : |E x.2| ≤ ε * (x.2 : ℝ) * h0 + A := by
            dsimp only [E, g]
            rw [if_neg hx2_pos.ne']
            exact (hbounds hx2_pos).1
          rw [abs_mul]
          have hmu_le : |(μ x.1 : ℝ)| ≤ 1 := by
            have hInt : |μ x.1| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
            exact_mod_cast hInt
          calc
            |(μ x.1 : ℝ)| * |E x.2| ≤ 1 * |E x.2| :=
              mul_le_mul_of_nonneg_right hmu_le (abs_nonneg _)
            _ = |E x.2| := one_mul _
            _ ≤ ε * (x.2 : ℝ) * h0 + A := hE_le
      _ = ∑ d ∈ m.divisors, (ε * (d : ℝ) * h0 + A) := by
          rw [Nat.sum_divisorsAntidiagonal' (f := fun _ d => ε * (d : ℝ) * h0 + A)]
      _ = ε * (sigmaOne m : ℝ) * h0 + A * (tauCount m : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          have h1 : (∑ d ∈ m.divisors, ε * (d : ℝ) * h0) = ε * (sigmaOne m : ℝ) * h0 := by
            unfold sigmaOne
            push_cast
            simp only [Finset.mul_sum, Finset.sum_mul]
          rw [h1, mul_comm (m.divisors.card : ℝ) A]
          rfl
  have hcyc_lower :
      ((Nat.totient m : ℝ) - ε * (sigmaOne m : ℝ)) * h0 - A * (tauCount m : ℝ) ≤
        logNormInt (cyclotomicEval α m) := by
    have hneg := neg_le_of_abs_le herr_le
    linarith [hcyc_expand]
  -- 3. Subtract powerful places of `α ^ m - 1`
  set γ_m := cyclotomicEval α m
  set β_m := α ^ m - 1
  have hγ_ne : γ_m ≠ 0 := cyclotomicEval_ne_zero_of_not_isOfFinOrder hord hm
  let δ_m : 𝓞 K := ∏ r ∈ m.divisors.erase m, cyclotomicEval α r
  have hδ_ne : δ_m ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r hr =>
    cyclotomicEval_ne_zero_of_not_isOfFinOrder hord
      (Nat.pos_of_mem_divisors (Finset.mem_of_mem_erase hr))
  have hβ_fac : β_m = γ_m * δ_m := by
    dsimp only [β_m, γ_m, δ_m]
    rw [← prod_cyclotomicEval_eq_pow_sub_one hm α,
      ← Finset.mul_prod_erase _ _ (Nat.mem_divisors_self m hm.ne')]
  have hβ_ne : β_m ≠ 0 := hβ_fac ▸ mul_ne_zero hγ_ne hδ_ne
  -- Every active place of `γ_m` is an active place of `β_m = γ_m * δ_m`
  have hact_sub : activePlaces γ_m ⊆ activePlaces β_m := by
    intro v hv
    rw [mem_activePlaces_iff] at hv ⊢
    refine ⟨hβ_ne, ?_⟩
    rw [hβ_fac]
    exact Ideal.mul_mem_right δ_m _ hv.2
  have hγ_on_β :
      logNormInt γ_m =
        (∑ v ∈ unitaryPlaces β_m, localLogVal v γ_m) +
          ∑ v ∈ powerfulPlaces β_m, localLogVal v γ_m := by
    rw [logNormInt_eq_sum_activePlaces γ_m]
    have hext :
        ∑ v ∈ activePlaces γ_m, localLogVal v γ_m =
          ∑ v ∈ activePlaces β_m, localLogVal v γ_m := by
      refine Finset.sum_subset hact_sub fun v _ hnot => ?_
      by_contra hnz
      exact hnot ((Set.Finite.mem_toFinset _).mpr (Function.mem_support.mpr hnz))
    rw [hext]
    unfold unitaryPlaces powerfulPlaces
    rw [add_comm, Finset.sum_filter_add_sum_filter_not]
  -- Pointwise on `powerfulPlaces β_m`, `localLogVal v γ_m ≤ localLogVal v β_m`
  have hpow_le :
      (∑ v ∈ powerfulPlaces β_m, localLogVal v γ_m) ≤
        ∑ v ∈ powerfulPlaces β_m, localLogVal v β_m := by
    refine Finset.sum_le_sum fun v _ => ?_
    rw [hβ_fac, localLogVal_mul hγ_ne hδ_ne v]
    linarith [localLogVal_nonneg v δ_m]
  have hw_m_le : (∑ v ∈ powerfulPlaces β_m, localLogVal v β_m) ≤ ε * (m : ℝ) * h0 + A := by
    simpa only [β_m, h0] using (hbounds hm).2
  have hm_le_sig : (m : ℝ) ≤ (sigmaOne m : ℝ) := by exact_mod_cast self_le_sigmaOne hm
  have hh0_nn : 0 ≤ h0 := Height.zero_le_logHeight₁ (α : K)
  have hεm_le : ε * (m : ℝ) * h0 ≤ ε * (sigmaOne m : ℝ) * h0 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_le_sig hε.le) hh0_nn
  linarith

end CyclotomicUnitaryMass

end TruthMines.NumberFieldNonWieferich
