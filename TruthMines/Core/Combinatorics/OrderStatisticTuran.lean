module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Lemmas
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Order-Statistic Hypergraph Turán Engine

Reusable pure-kernel combinatorics infrastructure for hypergraph Turán
`(n, s, r)`-systems (`IsTuranSystem`, `turanNumber`, `turanDensity`),
Katona–Nemetz–Simonovits monotonicity (`turanRatio_mono`,
`tendsto_turanRatio_turanDensity`), order-statistic initial and final segments
(`initialSegment`, `finalSegment`) with cut-uniqueness surgery lemmas, and the
calibrated bipartite order-statistic double-counting engine
(`calibratedOrderGraph`, `isTuranSystem_calibratedOrderGraph`,
`turanRatio_le_calibrated_discrete`).
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.Core.Combinatorics.OrderStatisticTuran

/-! ## Section 1: Hypergraph Turán `(n, s, r)`-Systems and Turán Density -/

/-- An `r`-uniform hypergraph `G` on `Fin n` is a Turán `(n, s, r)`-system if
every edge of `G` has cardinality `r` and every `s`-subset of `Fin n` contains
at least one edge of `G`. -/
def IsTuranSystem (n s r : ℕ) (G : Finset (Finset (Fin n))) : Prop :=
  (∀ e ∈ G, e.card = r) ∧
    ∀ X : Finset (Fin n), X.card = s → ∃ e ∈ G, e ⊆ X

lemma isTuranSystem_empty_of_lt {n s r : ℕ} (hns : n < s) :
    IsTuranSystem n s r ∅ := by
  refine ⟨by simp, fun X hX => ?_⟩
  have hle : X.card ≤ n := by
    simpa [Fintype.card_fin] using (Finset.card_le_univ X)
  omega

lemma isTuranSystem_powersetCard {n s r : ℕ} (hrs : r ≤ s) :
    IsTuranSystem n s r ((Finset.univ : Finset (Fin n)).powersetCard r) := by
  refine ⟨fun e he => (Finset.mem_powersetCard.mp he).2, fun X hX => ?_⟩
  obtain ⟨e, heX, her⟩ := Finset.exists_subset_card_eq (s := X) (n := r) (by omega)
  exact ⟨e, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, her⟩, heX⟩

lemma exists_isTuranSystem {n s r : ℕ} (hrs : r ≤ s) :
    ∃ G : Finset (Finset (Fin n)), IsTuranSystem n s r G :=
  ⟨(Finset.univ : Finset (Fin n)).powersetCard r, isTuranSystem_powersetCard hrs⟩

/-- The minimum number of edges `T(n, s, r)` in a Turán `(n, s, r)`-system. -/
noncomputable def turanNumber (n s r : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ G : Finset (Finset (Fin n)), IsTuranSystem n s r G ∧ G.card = m}

lemma exists_isTuranSystem_card_eq {n s r : ℕ} (hrs : r ≤ s) :
    ∃ G : Finset (Finset (Fin n)), IsTuranSystem n s r G ∧ G.card = turanNumber n s r := by
  have hne : {m : ℕ | ∃ G : Finset (Finset (Fin n)),
      IsTuranSystem n s r G ∧ G.card = m}.Nonempty :=
    ⟨((Finset.univ : Finset (Fin n)).powersetCard r).card,
      (Finset.univ : Finset (Fin n)).powersetCard r, isTuranSystem_powersetCard hrs, rfl⟩
  exact Nat.sInf_mem hne

lemma turanNumber_le_of_isTuranSystem {n s r : ℕ}
    {G : Finset (Finset (Fin n))} (hG : IsTuranSystem n s r G) :
    turanNumber n s r ≤ G.card :=
  Nat.sInf_le ⟨G, hG, rfl⟩

lemma turanNumber_eq_zero_of_lt {n s r : ℕ} (hns : n < s) :
    turanNumber n s r = 0 :=
  Nat.eq_zero_of_le_zero (turanNumber_le_of_isTuranSystem (isTuranSystem_empty_of_lt hns))

lemma turanNumber_le_choose {n s r : ℕ} (hrs : r ≤ s) :
    turanNumber n s r ≤ n.choose r := by
  have h := turanNumber_le_of_isTuranSystem (n := n) (isTuranSystem_powersetCard hrs)
  simpa [Finset.card_powersetCard, Fintype.card_fin] using h

/-- Normalized edge density `T(n, s, r) / C(n, r)` of minimum Turán `(n, s, r)`-systems. -/
noncomputable def turanRatio (n s r : ℕ) : ℝ :=
  (turanNumber n s r : ℝ) / (n.choose r : ℝ)

lemma turanRatio_nonneg (n s r : ℕ) : 0 ≤ turanRatio n s r := by
  unfold turanRatio
  positivity

lemma turanRatio_le_one {n s r : ℕ} (hrs : r ≤ s) (hrn : r ≤ n) :
    turanRatio n s r ≤ 1 := by
  unfold turanRatio
  have hpos : (0 : ℝ) < (n.choose r : ℝ) := by
    exact_mod_cast Nat.choose_pos hrn
  rw [div_le_one hpos]
  exact_mod_cast turanNumber_le_choose hrs

/-! ## Section 2: Katona–Nemetz–Simonovits Monotonicity and Turán Density -/

lemma choose_succ_mul_sub (n r : ℕ) (hrn : r ≤ n) :
    (n + 1 - r) * (n + 1).choose r = (n + 1) * n.choose r := by
  have hsub : n + 1 - r = (n - r) + 1 := by omega
  rw [hsub]
  have h1 := Nat.choose_succ_right_eq (n + 1) (n - r)
  have h2 : n + 1 - (n - r) = r + 1 := by omega
  have h3 : (n + 1).choose (n - r + 1) = (n + 1).choose r := by
    rw [← Nat.choose_symm (by omega : r ≤ n + 1), hsub]
  have h4 : (n + 1).choose (n - r) = (n + 1).choose (r + 1) := by
    rw [← Nat.choose_symm (by omega : r + 1 ≤ n + 1)]
    congr 1
    omega
  rw [h2, h3, h4] at h1
  have h5 := Nat.choose_succ_right_eq n r
  have h6 : (n + 1).choose (r + 1) = n.choose r + n.choose (r + 1) :=
    Nat.choose_succ_succ n r
  have h7 : (r + 1) + (n - r) = n + 1 := by omega
  calc (n - r + 1) * (n + 1).choose r
      = (n + 1).choose r * (n - r + 1) := by ring
    _ = (n + 1).choose (r + 1) * (r + 1) := h1
    _ = (n.choose r + n.choose (r + 1)) * (r + 1) := by rw [h6]
    _ = n.choose r * (r + 1) + n.choose (r + 1) * (r + 1) := by ring
    _ = n.choose r * (r + 1) + n.choose r * (n - r) := by rw [h5]
    _ = n.choose r * ((r + 1) + (n - r)) := by ring
    _ = (n + 1) * n.choose r := by rw [h7]; ring

/-- Vertex-deletion step: `(n + 1) * T(n, s, r) ≤ (n + 1 - r) * T(n + 1, s, r)`
for all `r ≤ s`. -/
lemma mul_turanNumber_le_sub_mul_succ {n s r : ℕ} (hrs : r ≤ s) :
    (n + 1) * turanNumber n s r ≤ (n + 1 - r) * turanNumber (n + 1) s r := by
  obtain ⟨G, hG, hGcard⟩ := exists_isTuranSystem_card_eq (n := n + 1) hrs
  let restrictGraph : Fin (n + 1) → Finset (Finset (Fin n)) := fun x =>
    ((Finset.univ : Finset (Fin n)).powersetCard r).filter
      (fun e => e.map x.succAboveEmb ∈ G)
  have hTuran : ∀ x : Fin (n + 1), IsTuranSystem n s r (restrictGraph x) := by
    intro x
    refine ⟨fun e he => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2,
      fun X hX => ?_⟩
    have hXmap : (X.map x.succAboveEmb).card = s := by
      rw [Finset.card_map, hX]
    obtain ⟨E, hEG, hEX⟩ := hG.2 (X.map x.succAboveEmb) hXmap
    let e : Finset (Fin n) := Finset.univ.filter (fun i => x.succAboveEmb i ∈ E)
    have he_map : e.map x.succAboveEmb = E := by
      ext y
      simp only [e, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hy
        rcases Finset.mem_map.mp (hEX hy) with ⟨i, _, rfl⟩
        exact ⟨i, hy, rfl⟩
    have he_sub : e ⊆ X := by
      intro i hi
      have hmem : x.succAboveEmb i ∈ X.map x.succAboveEmb :=
        hEX ((Finset.mem_filter.mp hi).2)
      rcases Finset.mem_map.mp hmem with ⟨j, hj, hij⟩
      exact x.succAboveEmb.injective hij ▸ hj
    have he_card : e.card = r := by
      have := hG.1 E hEG
      rw [← he_map, Finset.card_map] at this
      exact this
    refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, he_card⟩,
      by simpa [he_map] using hEG⟩, he_sub⟩
  have hsum_lb : (n + 1) * turanNumber n s r ≤
      ∑ x : Fin (n + 1), (restrictGraph x).card := by
    calc (n + 1) * turanNumber n s r
        = ∑ _x : Fin (n + 1), turanNumber n s r := by simp
      _ ≤ ∑ x : Fin (n + 1), (restrictGraph x).card :=
          Finset.sum_le_sum (fun x _ => turanNumber_le_of_isTuranSystem (hTuran x))
  have hcard_bij : ∀ x : Fin (n + 1),
      (restrictGraph x).card = (G.filter (fun E => x ∉ E)).card := by
    intro x
    refine Finset.card_bij (fun e _ => e.map x.succAboveEmb) ?_ ?_ ?_
    · intro e he
      have hEG : e.map x.succAboveEmb ∈ G := (Finset.mem_filter.mp he).2
      refine Finset.mem_filter.mpr ⟨hEG, ?_⟩
      intro hx
      rcases Finset.mem_map.mp hx with ⟨i, _, hi⟩
      exact Fin.succAbove_ne x i hi
    · intro e₁ _ e₂ _ hmap
      ext i
      have : x.succAboveEmb i ∈ e₁.map x.succAboveEmb ↔
          x.succAboveEmb i ∈ e₂.map x.succAboveEmb := by rw [hmap]
      simpa using this
    · intro E hE
      rcases Finset.mem_filter.mp hE with ⟨hEG, hxE⟩
      let e : Finset (Fin n) := Finset.univ.filter (fun i => x.succAboveEmb i ∈ E)
      have he_map : e.map x.succAboveEmb = E := by
        ext y
        simp only [e, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hy
          have hyx : y ≠ x := fun h => hxE (h ▸ hy)
          obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hyx
          exact ⟨i, hy, rfl⟩
      have he_card : e.card = r := by
        have := hG.1 E hEG
        rw [← he_map, Finset.card_map] at this
        exact this
      refine ⟨e, Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, he_card⟩,
          by simpa [he_map] using hEG⟩, he_map⟩
  have hdouble : ∑ x : Fin (n + 1), (restrictGraph x).card = (n + 1 - r) * G.card := by
    simp_rw [hcard_bij, Finset.card_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ E ∈ G, (∑ x : Fin (n + 1), if x ∉ E then (1 : ℕ) else 0) = n + 1 - r := by
      intro E hE
      rw [← Finset.card_filter]
      have hcompl : (Finset.univ.filter (fun x : Fin (n + 1) => x ∉ E)) = Eᶜ := by
        ext x; simp
      rw [hcompl, Finset.card_compl, Fintype.card_fin, hG.1 E hE]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← hGcard]
  exact hsum_lb.trans (le_of_eq hdouble)

/-- Katona–Nemetz–Simonovits monotonicity: `T(n, s, r) / C(n, r)` is non-decreasing
in `n` for all `r ≤ n` and `r ≤ s`. -/
lemma turanRatio_step_le {n s r : ℕ} (hrs : r ≤ s) (hrn : r ≤ n) :
    turanRatio n s r ≤ turanRatio (n + 1) s r := by
  unfold turanRatio
  have hc1 : (0 : ℝ) < (n.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hrn
  have hc2 : (0 : ℝ) < ((n + 1).choose r : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_succ_of_le hrn)
  rw [div_le_div_iff₀ hc1 hc2]
  have hmul : (n + 1) * (turanNumber n s r * (n + 1).choose r) ≤
      (n + 1) * (turanNumber (n + 1) s r * n.choose r) := by
    calc (n + 1) * (turanNumber n s r * (n + 1).choose r)
        = ((n + 1) * turanNumber n s r) * (n + 1).choose r := by ring
      _ ≤ ((n + 1 - r) * turanNumber (n + 1) s r) * (n + 1).choose r :=
          Nat.mul_le_mul_right _ (mul_turanNumber_le_sub_mul_succ hrs)
      _ = turanNumber (n + 1) s r * ((n + 1 - r) * (n + 1).choose r) := by ring
      _ = turanNumber (n + 1) s r * ((n + 1) * n.choose r) := by
          rw [choose_succ_mul_sub n r hrn]
      _ = (n + 1) * (turanNumber (n + 1) s r * n.choose r) := by ring
  have hnat : turanNumber n s r * (n + 1).choose r ≤
      turanNumber (n + 1) s r * n.choose r :=
    Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos n)
  exact_mod_cast hnat

lemma turanRatio_mono_on {s r : ℕ} (hrs : r ≤ s) :
    MonotoneOn (fun n => turanRatio n s r) (Set.Ici r) := by
  intro m hm n hn hmn
  simp only [Set.mem_Ici] at hm hn
  induction hmn with
  | refl => exact le_rfl
  | @step k hmk ih =>
      exact (ih (le_trans hm hmk)).trans (turanRatio_step_le hrs (le_trans hm hmk))

/-- The asymptotic Turán density `t(s, r) = lim_{n → ∞} T(n, s, r) / C(n, r)`. -/
noncomputable def turanDensity (s r : ℕ) : ℝ :=
  ⨆ k : ℕ, turanRatio (r + k) s r

lemma bddAbove_range_shifted_turanRatio {s r : ℕ} (hrs : r ≤ s) :
    BddAbove (Set.range (fun k : ℕ => turanRatio (r + k) s r)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact turanRatio_le_one hrs (Nat.le_add_right r k)

lemma monotone_shifted_turanRatio {s r : ℕ} (hrs : r ≤ s) :
    Monotone (fun k : ℕ => turanRatio (r + k) s r) := by
  intro a b hab
  exact turanRatio_mono_on hrs (Nat.le_add_right r a) (Nat.le_add_right r b) (by omega)

/-- For every `n ≥ r` and `r ≤ s`, `T(n, s, r) / C(n, r) ≤ t(s, r)`. -/
lemma turanRatio_le_turanDensity {n s r : ℕ} (hrs : r ≤ s) (hrn : r ≤ n) :
    turanRatio n s r ≤ turanDensity s r := by
  have heq : n = r + (n - r) := by omega
  rw [heq]
  exact le_ciSup (bddAbove_range_shifted_turanRatio hrs) (n - r)

/-- For every `n ≥ r` and `r ≤ s`, `T(n, s, r) ≤ t(s, r) * C(n, r)`. -/
lemma turanNumber_le_turanDensity_mul_choose {n s r : ℕ} (hrs : r ≤ s) (hrn : r ≤ n) :
    (turanNumber n s r : ℝ) ≤ turanDensity s r * (n.choose r : ℝ) := by
  have hpos : (0 : ℝ) < (n.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hrn
  exact (div_le_iff₀ hpos).mp (turanRatio_le_turanDensity hrs hrn)

/-- `T(n, s, r) / C(n, r)` converges to `turanDensity s r` as `n → ∞`. -/
theorem tendsto_turanRatio_turanDensity {s r : ℕ} (hrs : r ≤ s) :
    Filter.Tendsto (fun n : ℕ => turanRatio n s r) Filter.atTop
      (nhds (turanDensity s r)) := by
  have hshift : Filter.Tendsto (fun k : ℕ => turanRatio (r + k) s r) Filter.atTop
      (nhds (turanDensity s r)) :=
    tendsto_atTop_ciSup (monotone_shifted_turanRatio hrs)
      (bddAbove_range_shifted_turanRatio hrs)
  rw [Metric.tendsto_atTop] at hshift ⊢
  intro ε hε
  obtain ⟨K, hK⟩ := hshift ε hε
  refine ⟨r + K, fun n hn => ?_⟩
  have heq : n = r + (n - r) := by omega
  rw [heq]
  exact hK (n - r) (by omega)

/-- If every `T(n, s, r) / C(n, r) ≤ B` for sufficiently large `n`, then `t(s, r) ≤ B`. -/
lemma turanDensity_le_of_eventually_le {s r : ℕ} (hrs : r ≤ s) {B : ℝ}
    (N₀ : ℕ) (hB : ∀ n ≥ N₀, turanRatio n s r ≤ B) :
    turanDensity s r ≤ B := by
  refine ciSup_le fun k => ?_
  let M := max k N₀
  have h1 : turanRatio (r + k) s r ≤ turanRatio (r + M) s r :=
    (monotone_shifted_turanRatio hrs) (le_max_left k N₀)
  exact h1.trans (hB (r + M) (le_trans (le_max_right k N₀) (Nat.le_add_left M r)))

/-! ## Section 3: Order-Statistic Initial and Final Segments -/

section OrderSegments

variable {α : Type*} [LinearOrder α]

/-- Uniqueness of an initial order cut of prescribed cardinality inside `X`. -/
lemma eq_of_initial_cut {X L₁ L₂ : Finset α}
    (hL₁ : L₁ ⊆ X) (hL₂ : L₂ ⊆ X) (hcard : L₁.card = L₂.card)
    (hcut₁ : ∀ a ∈ L₁, ∀ b ∈ X \ L₁, a < b)
    (hcut₂ : ∀ a ∈ L₂, ∀ b ∈ X \ L₂, a < b) :
    L₁ = L₂ := by
  by_contra hne
  have hnot₁ : ¬ L₁ ⊆ L₂ := fun hsub => hne (Finset.eq_of_subset_of_card_le hsub (by omega))
  have hnot₂ : ¬ L₂ ⊆ L₁ := fun hsub => hne (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  obtain ⟨x, hx₁, hx₂⟩ := Finset.not_subset.mp hnot₁
  obtain ⟨y, hy₂, hy₁⟩ := Finset.not_subset.mp hnot₂
  have hxy : x < y := hcut₁ x hx₁ y (Finset.mem_sdiff.mpr ⟨hL₂ hy₂, hy₁⟩)
  have hyx : y < x := hcut₂ y hy₂ x (Finset.mem_sdiff.mpr ⟨hL₁ hx₁, hx₂⟩)
  exact lt_asymm hxy hyx

/-- Uniqueness of a final order cut of prescribed cardinality inside `X`. -/
lemma eq_of_final_cut {X R₁ R₂ : Finset α}
    (hR₁ : R₁ ⊆ X) (hR₂ : R₂ ⊆ X) (hcard : R₁.card = R₂.card)
    (hcut₁ : ∀ a ∈ X \ R₁, ∀ b ∈ R₁, a < b)
    (hcut₂ : ∀ a ∈ X \ R₂, ∀ b ∈ R₂, a < b) :
    R₁ = R₂ := by
  by_contra hne
  have hnot₁ : ¬ R₁ ⊆ R₂ := fun hsub => hne (Finset.eq_of_subset_of_card_le hsub (by omega))
  have hnot₂ : ¬ R₂ ⊆ R₁ := fun hsub => hne (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  obtain ⟨x, hx₁, hx₂⟩ := Finset.not_subset.mp hnot₁
  obtain ⟨y, hy₂, hy₁⟩ := Finset.not_subset.mp hnot₂
  have hyx : y < x := hcut₁ y (Finset.mem_sdiff.mpr ⟨hR₂ hy₂, hy₁⟩) x hx₁
  have hxy : x < y := hcut₂ x (Finset.mem_sdiff.mpr ⟨hR₁ hx₁, hx₂⟩) y hy₂
  exact lt_asymm hxy hyx

/-- The initial `ℓ`-segment `L_ℓ(X)` of a finite set `X` in a linear order,
consisting of its `ℓ` smallest elements (when `ℓ ≤ X.card`). -/
def initialSegment (ℓ : ℕ) (X : Finset α) : Finset α :=
  ((Finset.univ : Finset (Fin X.card)).filter (fun i => i.1 < ℓ)).map
    (X.orderEmbOfFin rfl).toEmbedding

/-- The final `ℓ`-segment `R_ℓ(X)` of a finite set `X` in a linear order,
consisting of its `ℓ` largest elements (when `ℓ ≤ X.card`). -/
def finalSegment (ℓ : ℕ) (X : Finset α) : Finset α :=
  ((Finset.univ : Finset (Fin X.card)).filter (fun i => X.card - ℓ ≤ i.1)).map
    (X.orderEmbOfFin rfl).toEmbedding

lemma initialSegment_subset (ℓ : ℕ) (X : Finset α) :
    initialSegment ℓ X ⊆ X := by
  intro x hx
  rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
  exact Finset.orderEmbOfFin_mem X rfl i

lemma finalSegment_subset (ℓ : ℕ) (X : Finset α) :
    finalSegment ℓ X ⊆ X := by
  intro x hx
  rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
  exact Finset.orderEmbOfFin_mem X rfl i

lemma card_initialSegment {ℓ : ℕ} {X : Finset α} (hℓ : ℓ ≤ X.card) :
    (initialSegment ℓ X).card = ℓ := by
  unfold initialSegment
  rw [Finset.card_map]
  have hbij : ((Finset.univ : Finset (Fin X.card)).filter (fun i => i.1 < ℓ)).card =
      (Finset.range ℓ).card := by
    refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro i₁ _ i₂ _ h; exact Fin.ext h
    · intro m hm
      have hmℓ : m < ℓ := Finset.mem_range.mp hm
      refine ⟨⟨m, lt_of_lt_of_le hmℓ hℓ⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmℓ⟩
  rw [hbij, Finset.card_range]

lemma card_finalSegment {ℓ : ℕ} {X : Finset α} (hℓ : ℓ ≤ X.card) :
    (finalSegment ℓ X).card = ℓ := by
  unfold finalSegment
  rw [Finset.card_map]
  have hbij : ((Finset.univ : Finset (Fin X.card)).filter (fun i => X.card - ℓ ≤ i.1)).card =
      (Finset.range ℓ).card := by
    refine Finset.card_bij (fun i _ => i.1 - (X.card - ℓ)) ?_ ?_ ?_
    · intro i hi
      have hge : X.card - ℓ ≤ i.1 := (Finset.mem_filter.mp hi).2
      have hlt : i.1 < X.card := i.2
      exact Finset.mem_range.mpr (by omega)
    · intro i₁ hi₁ i₂ hi₂ h
      have hge₁ : X.card - ℓ ≤ i₁.1 := (Finset.mem_filter.mp hi₁).2
      have hge₂ : X.card - ℓ ≤ i₂.1 := (Finset.mem_filter.mp hi₂).2
      exact Fin.ext (by omega)
    · intro m hm
      have hmℓ : m < ℓ := Finset.mem_range.mp hm
      refine ⟨⟨(X.card - ℓ) + m, by omega⟩, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
      · dsimp only; omega
  rw [hbij, Finset.card_range]

lemma initialSegment_lt_sdiff (ℓ : ℕ) (X : Finset α) :
    ∀ a ∈ initialSegment ℓ X, ∀ b ∈ X \ initialSegment ℓ X, a < b := by
  intro a ha b hb
  rcases Finset.mem_map.mp ha with ⟨i, hi, rfl⟩
  rcases Finset.mem_sdiff.mp hb with ⟨hbX, hbnot⟩
  have hrange : b ∈ Set.range (X.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact hbX
  rcases hrange with ⟨j, rfl⟩
  have hij : i < j := by
    have hi_lt : i.1 < ℓ := (Finset.mem_filter.mp hi).2
    have hj_ge : ℓ ≤ j.1 := by
      by_contra hlt
      have hlt' : j.1 < ℓ := Nat.lt_of_not_le hlt
      apply hbnot
      exact Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt'⟩, rfl⟩
    exact Fin.lt_def.mpr (lt_of_lt_of_le hi_lt hj_ge)
  exact (X.orderEmbOfFin rfl).strictMono hij

lemma sdiff_lt_finalSegment (ℓ : ℕ) (X : Finset α) :
    ∀ a ∈ X \ finalSegment ℓ X, ∀ b ∈ finalSegment ℓ X, a < b := by
  intro a ha b hb
  rcases Finset.mem_map.mp hb with ⟨j, hj, rfl⟩
  rcases Finset.mem_sdiff.mp ha with ⟨haX, hanot⟩
  have hrange : a ∈ Set.range (X.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact haX
  rcases hrange with ⟨i, rfl⟩
  have hij : i < j := by
    have hj_ge : X.card - ℓ ≤ j.1 := (Finset.mem_filter.mp hj).2
    have hi_lt : i.1 < X.card - ℓ := by
      by_contra hge
      have hge' : X.card - ℓ ≤ i.1 := Nat.le_of_not_lt hge
      apply hanot
      exact Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hge'⟩, rfl⟩
    exact Fin.lt_def.mpr (lt_of_lt_of_le hi_lt hj_ge)
  exact (X.orderEmbOfFin rfl).strictMono hij

lemma disjoint_initialSegment_finalSegment {a b : ℕ} {X : Finset α}
    (hab : a + b ≤ X.card) :
    Disjoint (initialSegment a X) (finalSegment b X) := by
  rw [Finset.disjoint_left]
  intro x hxa hxb
  rcases Finset.mem_map.mp hxa with ⟨i, hi, rfl⟩
  rcases Finset.mem_map.mp hxb with ⟨j, hj, heq⟩
  have hij : i = j := (X.orderEmbOfFin rfl).injective heq.symm
  subst hij
  have h1 : i.1 < a := (Finset.mem_filter.mp hi).2
  have h2 : X.card - b ≤ i.1 := (Finset.mem_filter.mp hj).2
  omega

lemma initialSegment_subset_of_le {a b : ℕ} (X : Finset α) (hab : a ≤ b) :
    initialSegment a X ⊆ initialSegment b X := by
  intro x hx
  rcases Finset.mem_map.mp hx with ⟨i, hi, rfl⟩
  have hlt : i.1 < a := (Finset.mem_filter.mp hi).2
  exact Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_of_lt_of_le hlt hab⟩, rfl⟩

lemma finalSegment_subset_of_le {a b : ℕ} (X : Finset α) (hab : a ≤ b) :
    finalSegment a X ⊆ finalSegment b X := by
  intro x hx
  rcases Finset.mem_map.mp hx with ⟨i, hi, rfl⟩
  have hge : X.card - a ≤ i.1 := (Finset.mem_filter.mp hi).2
  exact Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩, rfl⟩

/-- Left-deletion surgery: replacing `L_{k₁}(X)` by a subset `W ⊆ L_{k₁}(X)` of
size `m` yields a set `e ⊆ X` of size `X.card - k₁ + m` whose initial `m`-segment
is `W` and (when `k₁ + k₂ ≤ X.card`) whose final `k₂`-segment is `R_{k₂}(X)`. -/
lemma left_segment_surgery {k₁ k₂ m : ℕ} {X W : Finset α}
    (hk₁ : k₁ ≤ X.card) (hsum : k₁ + k₂ ≤ X.card)
    (hW : W ⊆ initialSegment k₁ X) (hWcard : W.card = m) :
    let e := W ∪ (X \ initialSegment k₁ X)
    e ⊆ X ∧ e.card = X.card - k₁ + m ∧
      initialSegment m e = W ∧ finalSegment k₂ e = finalSegment k₂ X := by
  intro e
  have hLsub : initialSegment k₁ X ⊆ X := initialSegment_subset k₁ X
  have hLcard : (initialSegment k₁ X).card = k₁ := card_initialSegment hk₁
  have hdisjW : Disjoint W (X \ initialSegment k₁ X) :=
    Finset.disjoint_of_subset_left hW disjoint_sdiff_self_right
  have he_sub : e ⊆ X :=
    Finset.union_subset (hW.trans hLsub) Finset.sdiff_subset
  have he_card : e.card = X.card - k₁ + m := by
    rw [Finset.card_union_of_disjoint hdisjW, Finset.card_sdiff,
      Finset.inter_eq_left.mpr hLsub, hLcard, hWcard]
    omega
  have hm_le : m ≤ e.card := by omega
  have hk₂_le_X : k₂ ≤ X.card := by omega
  have hk₂_le_e : k₂ ≤ e.card := by
    have : W.card ≤ (initialSegment k₁ X).card := Finset.card_le_card hW
    omega
  have hinit : initialSegment m e = W := by
    refine eq_of_initial_cut (initialSegment_subset m e) Finset.subset_union_left
      (by rw [card_initialSegment hm_le, hWcard])
      (initialSegment_lt_sdiff m e) ?_
    intro a ha b hb
    have hb_sdiff : b ∈ X \ initialSegment k₁ X := by
      rcases Finset.mem_sdiff.mp hb with ⟨hbe, hbW⟩
      rcases Finset.mem_union.mp hbe with hbW' | hbR
      · exact False.elim (hbW hbW')
      · exact hbR
    exact initialSegment_lt_sdiff k₁ X a (hW ha) b hb_sdiff
  have hR_sub_e : finalSegment k₂ X ⊆ e := by
    intro x hx
    apply Finset.mem_union_right
    exact Finset.mem_sdiff.mpr ⟨finalSegment_subset k₂ X hx,
      Finset.disjoint_right.mp (disjoint_initialSegment_finalSegment hsum) hx⟩
  have hfinal : finalSegment k₂ e = finalSegment k₂ X := by
    refine eq_of_final_cut (finalSegment_subset k₂ e) hR_sub_e
      (by rw [card_finalSegment hk₂_le_e, card_finalSegment hk₂_le_X])
      (sdiff_lt_finalSegment k₂ e) ?_
    intro a ha b hb
    rcases Finset.mem_sdiff.mp ha with ⟨hae, haR⟩
    exact sdiff_lt_finalSegment k₂ X a (Finset.mem_sdiff.mpr ⟨he_sub hae, haR⟩) b hb
  exact ⟨he_sub, he_card, hinit, hfinal⟩

/-- Right-deletion surgery: replacing `R_{k₂}(X)` by a subset `W ⊆ R_{k₂}(X)` of
size `m` yields a set `e ⊆ X` of size `X.card - k₂ + m` whose final `m`-segment
is `W` and (when `k₁ + k₂ ≤ X.card`) whose initial `k₁`-segment is `L_{k₁}(X)`. -/
lemma right_segment_surgery {k₁ k₂ m : ℕ} {X W : Finset α}
    (hk₂ : k₂ ≤ X.card) (hsum : k₁ + k₂ ≤ X.card)
    (hW : W ⊆ finalSegment k₂ X) (hWcard : W.card = m) :
    let e := (X \ finalSegment k₂ X) ∪ W
    e ⊆ X ∧ e.card = X.card - k₂ + m ∧
      finalSegment m e = W ∧ initialSegment k₁ e = initialSegment k₁ X := by
  intro e
  have hRsub : finalSegment k₂ X ⊆ X := finalSegment_subset k₂ X
  have hRcard : (finalSegment k₂ X).card = k₂ := card_finalSegment hk₂
  have hdisjW : Disjoint (X \ finalSegment k₂ X) W :=
    Finset.disjoint_of_subset_right hW disjoint_sdiff_self_left
  have he_sub : e ⊆ X :=
    Finset.union_subset Finset.sdiff_subset (hW.trans hRsub)
  have he_card : e.card = X.card - k₂ + m := by
    rw [Finset.card_union_of_disjoint hdisjW, Finset.card_sdiff,
      Finset.inter_eq_left.mpr hRsub, hRcard, hWcard]
  have hm_le : m ≤ e.card := by omega
  have hk₁_le_X : k₁ ≤ X.card := by omega
  have hk₁_le_e : k₁ ≤ e.card := by omega
  have hfinal : finalSegment m e = W := by
    refine eq_of_final_cut (finalSegment_subset m e) Finset.subset_union_right
      (by rw [card_finalSegment hm_le, hWcard])
      (sdiff_lt_finalSegment m e) ?_
    intro a ha b hb
    have ha_sdiff : a ∈ X \ finalSegment k₂ X := by
      rcases Finset.mem_sdiff.mp ha with ⟨hae, haW⟩
      rcases Finset.mem_union.mp hae with haL | haW'
      · exact haL
      · exact False.elim (haW haW')
    exact sdiff_lt_finalSegment k₂ X a ha_sdiff b (hW hb)
  have hL_sub_e : initialSegment k₁ X ⊆ e := by
    intro x hx
    apply Finset.mem_union_left
    exact Finset.mem_sdiff.mpr ⟨initialSegment_subset k₁ X hx,
      Finset.disjoint_left.mp (disjoint_initialSegment_finalSegment hsum) hx⟩
  have hinit : initialSegment k₁ e = initialSegment k₁ X := by
    refine eq_of_initial_cut (initialSegment_subset k₁ e) hL_sub_e
      (by rw [card_initialSegment hk₁_le_e, card_initialSegment hk₁_le_X])
      (initialSegment_lt_sdiff k₁ e) ?_
    intro a ha b hb
    rcases Finset.mem_sdiff.mp hb with ⟨hbe, hbL⟩
    exact initialSegment_lt_sdiff k₁ X a ha b (Finset.mem_sdiff.mpr ⟨he_sub hbe, hbL⟩)
  exact ⟨he_sub, he_card, hfinal, hinit⟩

end OrderSegments

/-! ## Section 4: Calibrated Bipartite Order-Statistic Turán Engine -/

section CalibratedEngine

/-- Counting functions `f : α → Fin Q` satisfying a pointwise predicate `P` on
a given subset `B : Finset α`. -/
lemma card_pi_restrict_pred {α : Type*} [Fintype α] [DecidableEq α]
    (B : Finset α) (Q : ℕ) (P : Fin Q → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun f : α → Fin Q => ∀ b ∈ B, P (f b))).card =
      (Finset.univ.filter P).card ^ B.card * Q ^ (Fintype.card α - B.card) := by
  rw [← Fintype.card_subtype]
  let e : {f : α → Fin Q // ∀ b ∈ B, P (f b)} ≃
      ({b : α // b ∈ B} → {v : Fin Q // P v}) × ({b : α // b ∉ B} → Fin Q) :=
    { toFun := fun f =>
        (fun b => ⟨f.1 b.1, f.2 b.1 b.2⟩, fun b => f.1 b.1)
      invFun := fun g =>
        ⟨fun a => if h : a ∈ B then (g.1 ⟨a, h⟩).1 else g.2 ⟨a, h⟩,
          fun b hb => by simp [hb, (g.1 ⟨b, hb⟩).2]⟩
      left_inv := by
        rintro ⟨f, hf⟩
        ext a
        by_cases h : a ∈ B <;> simp [h]
      right_inv := by
        rintro ⟨g₁, g₂⟩
        apply Prod.ext
        · ext ⟨b, hb⟩; simp [hb]
        · ext ⟨b, hb⟩; simp [hb] }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fun, Fintype.card_subtype, Fintype.card_coe,
    Fintype.card_fin]
  have hcompl : Fintype.card {b : α // b ∉ B} = Fintype.card α - B.card := by
    have h1 : Fintype.card {b : α // b ∉ B} = (Bᶜ : Finset α).card :=
      Fintype.card_of_subtype Bᶜ (by simp)
    rw [h1, Finset.card_compl]
  rw [hcompl]

lemma card_fin_ge (Q m : ℕ) (hm : m ≤ Q) :
    (Finset.univ.filter (fun v : Fin Q => m ≤ v.1)).card = Q - m := by
  rw [← Finset.card_range (Q - m)]
  refine Finset.card_bij (fun v _ => v.1 - m) ?_ ?_ ?_
  · intro v hv
    have hge : m ≤ v.1 := (Finset.mem_filter.mp hv).2
    have hlt : v.1 < Q := v.2
    exact Finset.mem_range.mpr (by omega)
  · intro v₁ hv₁ v₂ hv₂ h
    have hge₁ : m ≤ v₁.1 := (Finset.mem_filter.mp hv₁).2
    have hge₂ : m ≤ v₂.1 := (Finset.mem_filter.mp hv₂).2
    exact Fin.ext (by omega)
  · intro d hd
    have hdlt : d < Q - m := Finset.mem_range.mp hd
    refine ⟨⟨m + d, by omega⟩, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
    · dsimp only; omega

/-- Left calibrated acceptance condition on an `r`-subset `e ⊆ Fin n`:
`τ(f₁(L_{k₁ - ρ}(e))) ≤ f₂(Y)` for every `(k₂ - ρ)`-subset `Y` of `R_{k₂}(e)`. -/
def CalibratedLeftCond {n Q₁ Q₂ : ℕ} (k₁ k₂ ρ : ℕ) (τ : ℕ → ℕ)
    (f₁ : Finset (Fin n) → Fin Q₁) (f₂ : Finset (Fin n) → Fin Q₂)
    (e : Finset (Fin n)) : Prop :=
  ∀ Y ∈ (finalSegment k₂ e).powersetCard (k₂ - ρ),
    τ (f₁ (initialSegment (k₁ - ρ) e)).1 ≤ (f₂ Y).1

/-- Right calibrated acceptance condition on an `r`-subset `e ⊆ Fin n`:
`f₂(R_{k₂ - ρ}(e)) < τ(f₁(Z))` for every `(k₁ - ρ)`-subset `Z` of `L_{k₁}(e)`. -/
def CalibratedRightCond {n Q₁ Q₂ : ℕ} (k₁ k₂ ρ : ℕ) (τ : ℕ → ℕ)
    (f₁ : Finset (Fin n) → Fin Q₁) (f₂ : Finset (Fin n) → Fin Q₂)
    (e : Finset (Fin n)) : Prop :=
  ∀ Z ∈ (initialSegment k₁ e).powersetCard (k₁ - ρ),
    (f₂ (finalSegment (k₂ - ρ) e)).1 < τ (f₁ Z).1

instance instDecidablePredCalibratedLeftCond {n Q₁ Q₂ : ℕ} (k₁ k₂ ρ : ℕ) (τ : ℕ → ℕ)
    (f₁ : Finset (Fin n) → Fin Q₁) (f₂ : Finset (Fin n) → Fin Q₂) :
    DecidablePred (CalibratedLeftCond k₁ k₂ ρ τ f₁ f₂) := by
  intro e; unfold CalibratedLeftCond; infer_instance

instance instDecidablePredCalibratedRightCond {n Q₁ Q₂ : ℕ} (k₁ k₂ ρ : ℕ) (τ : ℕ → ℕ)
    (f₁ : Finset (Fin n) → Fin Q₁) (f₂ : Finset (Fin n) → Fin Q₂) :
    DecidablePred (CalibratedRightCond k₁ k₂ ρ τ f₁ f₂) := by
  intro e; unfold CalibratedRightCond; infer_instance

/-- The calibrated bipartite order-statistic `r`-uniform hypergraph on `Fin n`. -/
def calibratedOrderGraph (n r k₁ k₂ ρ : ℕ) {Q₁ Q₂ : ℕ} (τ : ℕ → ℕ)
    (f₁ : Finset (Fin n) → Fin Q₁) (f₂ : Finset (Fin n) → Fin Q₂) :
    Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard r).filter (fun e =>
    CalibratedLeftCond k₁ k₂ ρ τ f₁ f₂ e ∨
      CalibratedRightCond k₁ k₂ ρ τ f₁ f₂ e)

/-- Deterministic covering theorem: for EVERY monotone threshold calibration `τ`
and EVERY pair of labelings `(f₁, f₂)`, `calibratedOrderGraph` is a valid
Turán `(n, r + ρ, r)`-system whenever `ρ ≤ k₁`, `ρ ≤ k₂`, and `k₁ + k₂ ≤ r + ρ`. -/
theorem isTuranSystem_calibratedOrderGraph {n r k₁ k₂ ρ Q₁ Q₂ : ℕ}
    (hk₁ : ρ ≤ k₁) (hk₂ : ρ ≤ k₂) (hsum : k₁ + k₂ ≤ r + ρ)
    {τ : ℕ → ℕ} (hτ : Monotone τ)
    (f₁ : Finset (Fin n) → Fin Q₁) (f₂ : Finset (Fin n) → Fin Q₂) :
    IsTuranSystem n (r + ρ) r (calibratedOrderGraph n r k₁ k₂ ρ τ f₁ f₂) := by
  refine ⟨fun e he => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2,
    fun X hX => ?_⟩
  have hk₁X : k₁ ≤ X.card := by omega
  have hk₂X : k₂ ≤ X.card := by omega
  have hsumX : k₁ + k₂ ≤ X.card := by omega
  let fam₁ := (initialSegment k₁ X).powersetCard (k₁ - ρ)
  let fam₂ := (finalSegment k₂ X).powersetCard (k₂ - ρ)
  have hne₁ : fam₁.Nonempty := by
    rw [Finset.powersetCard_nonempty, card_initialSegment hk₁X]; omega
  have hne₂ : fam₂.Nonempty := by
    rw [Finset.powersetCard_nonempty, card_finalSegment hk₂X]; omega
  obtain ⟨W₁, hW₁mem, hW₁min⟩ :=
    fam₁.exists_min_image (fun Z => (f₁ Z).1) hne₁
  obtain ⟨W₂, hW₂mem, hW₂min⟩ :=
    fam₂.exists_min_image (fun Y => (f₂ Y).1) hne₂
  rcases Finset.mem_powersetCard.mp hW₁mem with ⟨hW₁sub, hW₁card⟩
  rcases Finset.mem_powersetCard.mp hW₂mem with ⟨hW₂sub, hW₂card⟩
  by_cases hcmp : τ (f₁ W₁).1 ≤ (f₂ W₂).1
  · obtain ⟨he_sub, he_card, hinit, hfinal⟩ :=
      left_segment_surgery (k₁ := k₁) (k₂ := k₂) (m := k₁ - ρ)
        hk₁X hsumX hW₁sub hW₁card
    have her : (W₁ ∪ (X \ initialSegment k₁ X)).card = r := by omega
    refine ⟨W₁ ∪ (X \ initialSegment k₁ X), ?_, he_sub⟩
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, her⟩, Or.inl ?_⟩
    intro Y hY
    rw [hinit]
    rw [hfinal] at hY
    exact le_trans hcmp (hW₂min Y hY)
  · have hcmp' : (f₂ W₂).1 < τ (f₁ W₁).1 := Nat.lt_of_not_le hcmp
    obtain ⟨he_sub, he_card, hfinal, hinit⟩ :=
      right_segment_surgery (k₁ := k₁) (k₂ := k₂) (m := k₂ - ρ)
        hk₂X hsumX hW₂sub hW₂card
    have her : ((X \ finalSegment k₂ X) ∪ W₂).card = r := by omega
    refine ⟨(X \ finalSegment k₂ X) ∪ W₂, ?_, he_sub⟩
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, her⟩, Or.inr ?_⟩
    intro Z hZ
    rw [hfinal]
    rw [hinit] at hZ
    exact lt_of_lt_of_le hcmp' (hτ (hW₁min Z hZ))

lemma sum_eval_at_point {α : Type*} [Fintype α] [DecidableEq α]
    (a₀ : α) (Q : ℕ) (g : Fin Q → ℕ) :
    (∑ f : α → Fin Q, g (f a₀)) =
      Q ^ (Fintype.card α - 1) * ∑ i : Fin Q, g i := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := fun f : α → Fin Q => f a₀) (fun _ _ => Finset.mem_univ _)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcongr :
      ∑ f ∈ Finset.univ.filter (fun f : α → Fin Q => f a₀ = i), g (f a₀) =
        ∑ _f ∈ Finset.univ.filter (fun f : α → Fin Q => f a₀ = i), g i := by
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [(Finset.mem_filter.mp hf).2]
  rw [hcongr, Finset.sum_const, smul_eq_mul]
  have hfib :
      (Finset.univ.filter (fun f : α → Fin Q => f a₀ = i)).card =
        Q ^ (Fintype.card α - 1) := by
    have h1 := card_pi_restrict_pred ({a₀} : Finset α) Q (fun v => v = i)
    have hfilt : (Finset.univ.filter (fun v : Fin Q => v = i)).card = 1 := by
      have : Finset.univ.filter (fun v : Fin Q => v = i) = {i} := by
        ext v; simp
      rw [this, Finset.card_singleton]
    have heq : (Finset.univ.filter (fun f : α → Fin Q => f a₀ = i)) =
        (Finset.univ.filter (fun f : α → Fin Q => ∀ b ∈ ({a₀} : Finset α), f b = i)) := by
      ext f; simp
    rw [heq, h1, hfilt, Finset.card_singleton, one_pow, one_mul]
  rw [hfib]

lemma card_filter_leftCond {n Q₁ Q₂ k₁ k₂ ρ : ℕ}
    (hk₂ : ρ ≤ k₂) {e : Finset (Fin n)} (hk₂e : k₂ ≤ e.card)
    {τ : ℕ → ℕ} (hτ_bound : ∀ i < Q₁, τ i ≤ Q₂) :
    let M := Fintype.card (Finset (Fin n))
    let N₂ := k₂.choose ρ
    (Finset.univ.filter (fun p : (Finset (Fin n) → Fin Q₁) × (Finset (Fin n) → Fin Q₂) =>
        CalibratedLeftCond k₁ k₂ ρ τ p.1 p.2 e)).card =
      Q₁ ^ (M - 1) * Q₂ ^ (M - N₂) *
        ∑ i : Fin Q₁, (Q₂ - τ i.1) ^ N₂ := by
  intro M N₂
  let u₀ := initialSegment (k₁ - ρ) e
  let B₂ := (finalSegment k₂ e).powersetCard (k₂ - ρ)
  have hB₂card : B₂.card = N₂ := by
    rw [Finset.card_powersetCard, card_finalSegment hk₂e]
    exact Nat.choose_symm hk₂
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have hinner : ∀ f₁ : Finset (Fin n) → Fin Q₁,
      (∑ f₂ : Finset (Fin n) → Fin Q₂,
        if CalibratedLeftCond k₁ k₂ ρ τ f₁ f₂ e then (1 : ℕ) else 0) =
        (Q₂ - τ (f₁ u₀).1) ^ N₂ * Q₂ ^ (M - N₂) := by
    intro f₁
    rw [← Finset.card_filter]
    have h1 := card_pi_restrict_pred B₂ Q₂ (fun v => τ (f₁ u₀).1 ≤ v.1)
    change (Finset.univ.filter (fun f₂ : Finset (Fin n) → Fin Q₂ =>
      ∀ Y ∈ B₂, τ (f₁ u₀).1 ≤ (f₂ Y).1)).card = _
    rw [h1, hB₂card, card_fin_ge Q₂ (τ (f₁ u₀).1) (hτ_bound _ (f₁ u₀).2)]
  simp_rw [hinner]
  have hpull :
      (∑ f₁ : Finset (Fin n) → Fin Q₁,
        (Q₂ - τ (f₁ u₀).1) ^ N₂ * Q₂ ^ (M - N₂)) =
        (∑ f₁ : Finset (Fin n) → Fin Q₁, (Q₂ - τ (f₁ u₀).1) ^ N₂) * Q₂ ^ (M - N₂) := by
    rw [← Finset.sum_mul]
  rw [hpull, sum_eval_at_point u₀ Q₁ (fun i => (Q₂ - τ i.1) ^ N₂)]
  ring

lemma card_filter_rightCond {n Q₁ Q₂ k₁ k₂ ρ : ℕ}
    (hk₁ : ρ ≤ k₁) {e : Finset (Fin n)} (hk₁e : k₁ ≤ e.card) (τ : ℕ → ℕ) :
    let M := Fintype.card (Finset (Fin n))
    let N₁ := k₁.choose ρ
    (Finset.univ.filter (fun p : (Finset (Fin n) → Fin Q₁) × (Finset (Fin n) → Fin Q₂) =>
        CalibratedRightCond k₁ k₂ ρ τ p.1 p.2 e)).card =
      Q₂ ^ (M - 1) * Q₁ ^ (M - N₁) *
        ∑ v : Fin Q₂,
          (Finset.univ.filter (fun i : Fin Q₁ => v.1 < τ i.1)).card ^ N₁ := by
  intro M N₁
  let v₀ := finalSegment (k₂ - ρ) e
  let B₁ := (initialSegment k₁ e).powersetCard (k₁ - ρ)
  have hB₁card : B₁.card = N₁ := by
    rw [Finset.card_powersetCard, card_initialSegment hk₁e]
    exact Nat.choose_symm hk₁
  rw [Finset.card_filter, Fintype.sum_prod_type_right]
  have hinner : ∀ f₂ : Finset (Fin n) → Fin Q₂,
      (∑ f₁ : Finset (Fin n) → Fin Q₁,
        if CalibratedRightCond k₁ k₂ ρ τ f₁ f₂ e then (1 : ℕ) else 0) =
        (Finset.univ.filter (fun i : Fin Q₁ => (f₂ v₀).1 < τ i.1)).card ^ N₁ *
          Q₁ ^ (M - N₁) := by
    intro f₂
    rw [← Finset.card_filter]
    have h1 := card_pi_restrict_pred B₁ Q₁ (fun i => (f₂ v₀).1 < τ i.1)
    change (Finset.univ.filter (fun f₁ : Finset (Fin n) → Fin Q₁ =>
      ∀ Z ∈ B₁, (f₂ v₀).1 < τ (f₁ Z).1)).card = _
    rw [h1, hB₁card]
  simp_rw [hinner]
  have hpull :
      (∑ f₂ : Finset (Fin n) → Fin Q₂,
        (Finset.univ.filter (fun i : Fin Q₁ => (f₂ v₀).1 < τ i.1)).card ^ N₁ *
          Q₁ ^ (M - N₁)) =
        (∑ f₂ : Finset (Fin n) → Fin Q₂,
          (Finset.univ.filter (fun i : Fin Q₁ => (f₂ v₀).1 < τ i.1)).card ^ N₁) *
          Q₁ ^ (M - N₁) := by
    rw [← Finset.sum_mul]
  rw [hpull, sum_eval_at_point v₀ Q₂
    (fun v => (Finset.univ.filter (fun i : Fin Q₁ => v.1 < τ i.1)).card ^ N₁)]
  ring

/-- Core discrete calibrated bipartite order-statistic upper bound:
for any `n ≥ r + ρ`, `ρ ≤ k₁ ≤ r`, `ρ ≤ k₂ ≤ r` with `k₁ + k₂ ≤ r + ρ`,
positive integers `Q₁, Q₂ ≥ 1`, and monotone threshold map `τ : ℕ → ℕ` with
`τ(i) ≤ Q₂` for `i < Q₁`, the normalized Turán ratio `T(n, r + ρ, r) / C(n, r)`
is bounded above by the exact discrete bipartite calibration sum. -/
theorem turanRatio_le_calibrated_discrete {n r k₁ k₂ ρ Q₁ Q₂ : ℕ}
    (hn : r + ρ ≤ n) (hk₁ : ρ ≤ k₁) (hk₁r : k₁ ≤ r)
    (hk₂ : ρ ≤ k₂) (hk₂r : k₂ ≤ r) (hsum : k₁ + k₂ ≤ r + ρ)
    (hQ₁ : 0 < Q₁) (hQ₂ : 0 < Q₂)
    {τ : ℕ → ℕ} (hτ : Monotone τ) (hτ_bound : ∀ i < Q₁, τ i ≤ Q₂) :
    turanRatio n (r + ρ) r ≤
      (∑ i : Fin Q₁, ((Q₂ - τ i.1 : ℕ) : ℝ) ^ (k₂.choose ρ)) /
        ((Q₁ : ℝ) * (Q₂ : ℝ) ^ (k₂.choose ρ)) +
      (∑ v : Fin Q₂,
        (((Finset.univ.filter (fun i : Fin Q₁ => v.1 < τ i.1)).card : ℕ) : ℝ) ^
          (k₁.choose ρ)) /
        ((Q₂ : ℝ) * (Q₁ : ℝ) ^ (k₁.choose ρ)) := by
  let Ω := (Finset (Fin n) → Fin Q₁) × (Finset (Fin n) → Fin Q₂)
  let M := Fintype.card (Finset (Fin n))
  let N₁ := k₁.choose ρ
  let N₂ := k₂.choose ρ
  have hM : M = 2 ^ n := by
    simp [M, Fintype.card_finset, Fintype.card_fin]
  have h1M : 1 ≤ M := by
    rw [hM]; exact Nat.one_le_two_pow
  have hN₁M : N₁ ≤ M := by
    have : N₁ = ((initialSegment k₁ (Finset.univ : Finset (Fin n))).powersetCard (k₁ - ρ)).card := by
      rw [Finset.card_powersetCard, card_initialSegment (by simpa [Fintype.card_fin] using le_trans hk₁r (by omega : r ≤ n))]
      exact (Nat.choose_symm hk₁).symm
    rw [this]
    exact Finset.card_le_univ _
  have hN₂M : N₂ ≤ M := by
    have : N₂ = ((finalSegment k₂ (Finset.univ : Finset (Fin n))).powersetCard (k₂ - ρ)).card := by
      rw [Finset.card_powersetCard, card_finalSegment (by simpa [Fintype.card_fin] using le_trans hk₂r (by omega : r ≤ n))]
      exact (Nat.choose_symm hk₂).symm
    rw [this]
    exact Finset.card_le_univ _
  have hcardΩ : Fintype.card Ω = Q₁ ^ M * Q₂ ^ M := by
    simp [Ω, M, Fintype.card_prod, Fintype.card_fin]
  have hsum_lb : Fintype.card Ω * turanNumber n (r + ρ) r ≤
      ∑ p : Ω, (calibratedOrderGraph n r k₁ k₂ ρ τ p.1 p.2).card := by
    calc Fintype.card Ω * turanNumber n (r + ρ) r
        = ∑ _p : Ω, turanNumber n (r + ρ) r := by simp
      _ ≤ ∑ p : Ω, (calibratedOrderGraph n r k₁ k₂ ρ τ p.1 p.2).card :=
          Finset.sum_le_sum (fun p _ =>
            turanNumber_le_of_isTuranSystem
              (isTuranSystem_calibratedOrderGraph hk₁ hk₂ hsum hτ p.1 p.2))
  have hsum_ub :
      (∑ p : Ω, (calibratedOrderGraph n r k₁ k₂ ρ τ p.1 p.2).card) ≤
      n.choose r *
        (Q₁ ^ (M - 1) * Q₂ ^ (M - N₂) * ∑ i : Fin Q₁, (Q₂ - τ i.1) ^ N₂ +
          Q₂ ^ (M - 1) * Q₁ ^ (M - N₁) *
            ∑ v : Fin Q₂,
              (Finset.univ.filter (fun i : Fin Q₁ => v.1 < τ i.1)).card ^ N₁) := by
    unfold calibratedOrderGraph
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have hper_e : ∀ e ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        (∑ p : Ω,
          if CalibratedLeftCond k₁ k₂ ρ τ p.1 p.2 e ∨
              CalibratedRightCond k₁ k₂ ρ τ p.1 p.2 e then (1 : ℕ) else 0) ≤
        Q₁ ^ (M - 1) * Q₂ ^ (M - N₂) * ∑ i : Fin Q₁, (Q₂ - τ i.1) ^ N₂ +
          Q₂ ^ (M - 1) * Q₁ ^ (M - N₁) *
            ∑ v : Fin Q₂,
              (Finset.univ.filter (fun i : Fin Q₁ => v.1 < τ i.1)).card ^ N₁ := by
      intro e he
      have her : e.card = r := (Finset.mem_powersetCard.mp he).2
      have hk₁e : k₁ ≤ e.card := by omega
      have hk₂e : k₂ ≤ e.card := by omega
      calc (∑ p : Ω,
              if CalibratedLeftCond k₁ k₂ ρ τ p.1 p.2 e ∨
                  CalibratedRightCond k₁ k₂ ρ τ p.1 p.2 e then (1 : ℕ) else 0)
          ≤ (∑ p : Ω, if CalibratedLeftCond k₁ k₂ ρ τ p.1 p.2 e then (1 : ℕ) else 0) +
              (∑ p : Ω, if CalibratedRightCond k₁ k₂ ρ τ p.1 p.2 e then (1 : ℕ) else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun p _ => ?_
            by_cases hL : CalibratedLeftCond k₁ k₂ ρ τ p.1 p.2 e <;>
              by_cases hR : CalibratedRightCond k₁ k₂ ρ τ p.1 p.2 e <;> simp [hL, hR]
        _ = (Finset.univ.filter (fun p : Ω => CalibratedLeftCond k₁ k₂ ρ τ p.1 p.2 e)).card +
              (Finset.univ.filter (fun p : Ω => CalibratedRightCond k₁ k₂ ρ τ p.1 p.2 e)).card := by
            rw [← Finset.card_filter, ← Finset.card_filter]
        _ = Q₁ ^ (M - 1) * Q₂ ^ (M - N₂) * ∑ i : Fin Q₁, (Q₂ - τ i.1) ^ N₂ +
              Q₂ ^ (M - 1) * Q₁ ^ (M - N₁) *
                ∑ v : Fin Q₂,
                  (Finset.univ.filter (fun i : Fin Q₁ => v.1 < τ i.1)).card ^ N₁ := by
            rw [card_filter_leftCond hk₂ hk₂e hτ_bound, card_filter_rightCond hk₁ hk₁e τ]
    calc ∑ x ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
            ∑ p : Ω,
              (if CalibratedLeftCond k₁ k₂ ρ τ p.1 p.2 x ∨
                  CalibratedRightCond k₁ k₂ ρ τ p.1 p.2 x then 1 else 0)
        ≤ ∑ _x ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
            (Q₁ ^ (M - 1) * Q₂ ^ (M - N₂) * ∑ i : Fin Q₁, (Q₂ - τ i.1) ^ N₂ +
              Q₂ ^ (M - 1) * Q₁ ^ (M - N₁) *
                ∑ v : Fin Q₂,
                  (Finset.univ.filter (fun i : Fin Q₁ => v.1 < τ i.1)).card ^ N₁) :=
          Finset.sum_le_sum hper_e
      _ = n.choose r * _ := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul]
          simp_rw [Finset.card_filter]
  have hcomb : (Q₁ ^ M * Q₂ ^ M) * turanNumber n (r + ρ) r ≤
      n.choose r *
        (Q₁ ^ (M - 1) * Q₂ ^ (M - N₂) * ∑ i : Fin Q₁, (Q₂ - τ i.1) ^ N₂ +
          Q₂ ^ (M - 1) * Q₁ ^ (M - N₁) *
            ∑ v : Fin Q₂,
              (Finset.univ.filter (fun i : Fin Q₁ => v.1 < τ i.1)).card ^ N₁) := by
    rw [← hcardΩ]
    exact hsum_lb.trans hsum_ub
  have hcombR : ((Q₁ : ℝ) ^ M * (Q₂ : ℝ) ^ M) * (turanNumber n (r + ρ) r : ℝ) ≤
      (n.choose r : ℝ) *
        ((Q₁ : ℝ) ^ (M - 1) * (Q₂ : ℝ) ^ (M - N₂) *
            (∑ i : Fin Q₁, ((Q₂ - τ i.1 : ℕ) : ℝ) ^ N₂) +
          (Q₂ : ℝ) ^ (M - 1) * (Q₁ : ℝ) ^ (M - N₁) *
            (∑ v : Fin Q₂,
              (((Finset.univ.filter (fun i : Fin Q₁ => v.1 < τ i.1)).card : ℕ) : ℝ) ^ N₁)) := by
    exact_mod_cast hcomb
  have hQ₁R : (0 : ℝ) < (Q₁ : ℝ) := by exact_mod_cast hQ₁
  have hQ₂R : (0 : ℝ) < (Q₂ : ℝ) := by exact_mod_cast hQ₂
  have hchooseR : (0 : ℝ) < (n.choose r : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : r ≤ n)
  have hpow₁_1 : (Q₁ : ℝ) ^ M = (Q₁ : ℝ) * (Q₁ : ℝ) ^ (M - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel h1M]
  have hpow₂_1 : (Q₂ : ℝ) ^ M = (Q₂ : ℝ) * (Q₂ : ℝ) ^ (M - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel h1M]
  have hpow₁_N : (Q₁ : ℝ) ^ M = (Q₁ : ℝ) ^ N₁ * (Q₁ : ℝ) ^ (M - N₁) := by
    rw [← pow_add, Nat.add_sub_of_le hN₁M]
  have hpow₂_N : (Q₂ : ℝ) ^ M = (Q₂ : ℝ) ^ N₂ * (Q₂ : ℝ) ^ (M - N₂) := by
    rw [← pow_add, Nat.add_sub_of_le hN₂M]
  unfold turanRatio
  rw [div_le_iff₀ hchooseR]
  have hΩR_pos : (0 : ℝ) < (Q₁ : ℝ) ^ M * (Q₂ : ℝ) ^ M := by positivity
  rw [← mul_le_mul_iff_right₀ hΩR_pos]
  have hrhs_eq :
      ((Q₁ : ℝ) ^ M * (Q₂ : ℝ) ^ M) *
        (((∑ i : Fin Q₁, ((Q₂ - τ i.1 : ℕ) : ℝ) ^ N₂) / ((Q₁ : ℝ) * (Q₂ : ℝ) ^ N₂) +
          (∑ v : Fin Q₂,
            (((Finset.univ.filter (fun i : Fin Q₁ => v.1 < τ i.1)).card : ℕ) : ℝ) ^ N₁) /
            ((Q₂ : ℝ) * (Q₁ : ℝ) ^ N₁)) *
          (n.choose r : ℝ)) =
      (n.choose r : ℝ) *
        ((Q₁ : ℝ) ^ (M - 1) * (Q₂ : ℝ) ^ (M - N₂) *
            (∑ i : Fin Q₁, ((Q₂ - τ i.1 : ℕ) : ℝ) ^ N₂) +
          (Q₂ : ℝ) ^ (M - 1) * (Q₁ : ℝ) ^ (M - N₁) *
            (∑ v : Fin Q₂,
              (((Finset.univ.filter (fun i : Fin Q₁ => v.1 < τ i.1)).card : ℕ) : ℝ) ^ N₁)) := by
    have hterm1 :
        ((∑ i : Fin Q₁, ((Q₂ - τ i.1 : ℕ) : ℝ) ^ N₂) / ((Q₁ : ℝ) * (Q₂ : ℝ) ^ N₂)) *
          ((Q₁ : ℝ) ^ M * (Q₂ : ℝ) ^ M) =
        (Q₁ : ℝ) ^ (M - 1) * (Q₂ : ℝ) ^ (M - N₂) *
          (∑ i : Fin Q₁, ((Q₂ - τ i.1 : ℕ) : ℝ) ^ N₂) := by
      rw [hpow₁_1, hpow₂_N]
      have hne : (Q₁ : ℝ) * (Q₂ : ℝ) ^ N₂ ≠ 0 := by positivity
      field_simp [hne]
    have hterm2 :
        ((∑ v : Fin Q₂,
          (((Finset.univ.filter (fun i : Fin Q₁ => v.1 < τ i.1)).card : ℕ) : ℝ) ^ N₁) /
          ((Q₂ : ℝ) * (Q₁ : ℝ) ^ N₁)) *
          ((Q₁ : ℝ) ^ M * (Q₂ : ℝ) ^ M) =
        (Q₂ : ℝ) ^ (M - 1) * (Q₁ : ℝ) ^ (M - N₁) *
          (∑ v : Fin Q₂,
            (((Finset.univ.filter (fun i : Fin Q₁ => v.1 < τ i.1)).card : ℕ) : ℝ) ^ N₁) := by
      rw [hpow₂_1, hpow₁_N]
      have hne : (Q₂ : ℝ) * (Q₁ : ℝ) ^ N₁ ≠ 0 := by positivity
      field_simp [hne]
    calc ((Q₁ : ℝ) ^ M * (Q₂ : ℝ) ^ M) *
            (((∑ i : Fin Q₁, ((Q₂ - τ i.1 : ℕ) : ℝ) ^ N₂) / ((Q₁ : ℝ) * (Q₂ : ℝ) ^ N₂) +
              (∑ v : Fin Q₂,
                (((Finset.univ.filter (fun i : Fin Q₁ => v.1 < τ i.1)).card : ℕ) : ℝ) ^ N₁) /
                ((Q₂ : ℝ) * (Q₁ : ℝ) ^ N₁)) * (n.choose r : ℝ))
        = (n.choose r : ℝ) *
            ((((∑ i : Fin Q₁, ((Q₂ - τ i.1 : ℕ) : ℝ) ^ N₂) / ((Q₁ : ℝ) * (Q₂ : ℝ) ^ N₂)) *
                ((Q₁ : ℝ) ^ M * (Q₂ : ℝ) ^ M)) +
              (((∑ v : Fin Q₂,
                (((Finset.univ.filter (fun i : Fin Q₁ => v.1 < τ i.1)).card : ℕ) : ℝ) ^ N₁) /
                ((Q₂ : ℝ) * (Q₁ : ℝ) ^ N₁)) *
                ((Q₁ : ℝ) ^ M * (Q₂ : ℝ) ^ M))) := by ring
      _ = _ := by rw [hterm1, hterm2]
  linarith [hcombR, hrhs_eq]

end CalibratedEngine

end TruthMines.Core.Combinatorics.OrderStatisticTuran
