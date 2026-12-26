module

public import TruthMines.Results.MetricTSPOneTwoGap.OneTwoMetricReduction
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Constructive Balinski Half-Integrality for Fractional `2`-Matchings

Proves constructively over `ℝ`—without simplex or polyhedral black boxes—that for `3 ≤ N`, every
`x ∈ subtourLP N` dominates a half-integral fractional `2`-matching `y` (`IsF2M y`,
`lpCost c y ≤ lpCost c x`) whose fractional support `{e ∈ edgeFinset N | 0 < y e ∧ y e < 1}`
consists of vertex-disjoint odd simple cycles (length `≥ 3`) of uniform weight `1 / 2`, while all
other off-diagonal edges have weight `0` or `1`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.MetricTSPOneTwoGap

open Finset

/-- A fractional `2`-matching on `Fin N`: zero on diagonal pairs, bounded in `[0, 1]` everywhere,
and total incident weight `2` at every vertex. -/
def IsF2M {N : ℕ} (y : Sym2 (Fin N) → ℝ) : Prop :=
  (∀ u : Fin N, y s(u, u) = 0) ∧
  (∀ e : Sym2 (Fin N), 0 ≤ y e ∧ y e ≤ 1) ∧
  (∀ v : Fin N, cutSum y {v} = 2)

/-- Zeroing diagonal entries of any `x ∈ subtourLP N` (`3 ≤ N`) produces an `IsF2M` of identical
`lpCost`. -/
noncomputable def zeroDiag {N : ℕ} (x : Sym2 (Fin N) → ℝ) (e : Sym2 (Fin N)) : ℝ :=
  open Classical in
  if e ∈ edgeFinset N then x e else 0

lemma isF2M_zeroDiag_of_mem_subtourLP {N : ℕ} (hN : 3 ≤ N) {x : Sym2 (Fin N) → ℝ}
    (hx : x ∈ subtourLP N) :
    IsF2M (zeroDiag x) ∧ ∀ c : Sym2 (Fin N) → ℝ, lpCost c (zeroDiag x) = lpCost c x := by
  classical
  refine ⟨⟨?_, ?_, ?_⟩, fun c => ?_⟩
  · intro u
    have hnot : s(u, u) ∉ edgeFinset N := by simp [mem_edgeFinset_iff]
    simp [zeroDiag, hnot]
  · intro e
    dsimp [zeroDiag]
    by_cases he : e ∈ edgeFinset N
    · simp only [he, ↓reduceIte]
      exact ⟨hx.1 e, edge_le_one_of_mem_subtourLP hN hx he⟩
    · simp [he]
  · intro v
    rw [← hx.2.1 v]
    dsimp [cutSum]
    refine Finset.sum_congr rfl fun e he => ?_
    have heEdge : e ∈ edgeFinset N := cutEdges_subset_edgeFinset {v} he
    simp [zeroDiag, heEdge]
  · dsimp [lpCost]
    refine Finset.sum_congr rfl fun e he => by simp [zeroDiag, he]

/-- Strictly fractional off-diagonal edges `{e ∈ edgeFinset N | 0 < y e ∧ y e < 1}`. -/
noncomputable def fracEdges {N : ℕ} (y : Sym2 (Fin N) → ℝ) : Finset (Sym2 (Fin N)) :=
  open Classical in
  (edgeFinset N).filter fun e => 0 < y e ∧ y e < 1

/-- Fractional edges incident to vertex `v`. -/
noncomputable def fracInc {N : ℕ} (y : Sym2 (Fin N) → ℝ) (v : Fin N) : Finset (Sym2 (Fin N)) :=
  open Classical in
  (fracEdges y).filter fun e => e ∈ cutEdges ({v} : Finset (Fin N))

/-- Active vertices incident to at least one fractional edge. -/
noncomputable def fracVerts {N : ℕ} (y : Sym2 (Fin N) → ℝ) : Finset (Fin N) :=
  open Classical in
  Finset.univ.filter fun v => (fracInc y v).Nonempty

lemma mem_fracEdges_iff {N : ℕ} {y : Sym2 (Fin N) → ℝ} {e : Sym2 (Fin N)} :
    e ∈ fracEdges y ↔ (e ∈ edgeFinset N ∧ 0 < y e ∧ y e < 1) := by
  classical
  simp [fracEdges]

lemma eq_zero_or_one_of_not_mem_fracEdges {N : ℕ} {y : Sym2 (Fin N) → ℝ} (hy : IsF2M y)
    {e : Sym2 (Fin N)} (he : e ∈ edgeFinset N) (hnot : e ∉ fracEdges y) :
    y e = 0 ∨ y e = 1 := by
  rw [mem_fracEdges_iff] at hnot
  have hb := hy.2.1 e
  by_cases h0 : y e = 0
  · exact Or.inl h0
  · right
    have hpos : 0 < y e := lt_of_le_of_ne hb.1 (Ne.symm h0)
    have hge1 : 1 ≤ y e := by
      by_contra hlt1
      exact hnot ⟨he, hpos, not_le.mp hlt1⟩
    linarith [hb.2]

/-- Every vertex incident to at least one fractional edge is incident to at least `2` fractional
edges (otherwise degree `2` forces an integer value in `(0, 1)`). -/
lemma two_le_card_fracInc {N : ℕ} {y : Sym2 (Fin N) → ℝ} (hy : IsF2M y)
    {v : Fin N} (hv : v ∈ fracVerts y) :
    2 ≤ (fracInc y v).card := by
  classical
  have hne : (fracInc y v).Nonempty := (mem_filter.mp hv).2
  have hpos : 1 ≤ (fracInc y v).card := Finset.Nonempty.card_pos hne
  by_contra hlt2
  have hcard1 : (fracInc y v).card = 1 := by omega
  obtain ⟨e₀, he₀_eq⟩ := Finset.card_eq_one.mp hcard1
  have he₀_mem : e₀ ∈ fracInc y v := he₀_eq ▸ mem_singleton_self e₀
  have he₀_frac : e₀ ∈ fracEdges y := (mem_filter.mp he₀_mem).1
  have he₀_cut : e₀ ∈ cutEdges ({v} : Finset (Fin N)) := (mem_filter.mp he₀_mem).2
  have he₀_bounds : 0 < y e₀ ∧ y e₀ < 1 := (mem_fracEdges_iff.mp he₀_frac).2
  let rem := (cutEdges ({v} : Finset (Fin N))).erase e₀
  have hsplit : cutSum y {v} = y e₀ + ∑ e ∈ rem, y e := by
    dsimp [cutSum, rem]
    rw [← Finset.add_sum_erase _ _ he₀_cut]
  let ones := rem.filter fun e => y e = 1
  have hrem_sum : (∑ e ∈ rem, y e) = (ones.card : ℝ) := by
    have hcongr :
        (∑ e ∈ rem, y e) = ∑ e ∈ rem, if y e = 1 then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun e he => ?_
      have he_ne : e ≠ e₀ := (mem_erase.mp he).1
      have he_cut : e ∈ cutEdges ({v} : Finset (Fin N)) := (mem_erase.mp he).2
      have he_not_frac : e ∉ fracEdges y := by
        intro hfr
        have : e ∈ fracInc y v := mem_filter.mpr ⟨hfr, he_cut⟩
        rw [he₀_eq, mem_singleton] at this
        exact he_ne this
      rcases eq_zero_or_one_of_not_mem_fracEdges hy
          (cutEdges_subset_edgeFinset {v} he_cut) he_not_frac with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hcongr, ← Finset.sum_filter]
    change (∑ _e ∈ ones, (1 : ℝ)) = (ones.card : ℝ)
    simp
  have hdeg := hy.2.2 v
  rw [hsplit, hrem_sum] at hdeg
  rcases lt_trichotomy ones.card 1 with h0 | h1 | hge2
  · have hc0 : ones.card = 0 := by omega
    rw [hc0] at hdeg
    push_cast at hdeg
    linarith [he₀_bounds.2]
  · rw [h1] at hdeg
    push_cast at hdeg
    linarith [he₀_bounds.2]
  · have hge2_real : (2 : ℝ) ≤ (ones.card : ℝ) := by exact_mod_cast hge2
    linarith [he₀_bounds.1]

/-- Perturbation step Lemma: given any nonzero zero-degree-sum perturbation `Δ` supported inside
`fracEdges y`, shifting `y` along `±Δ` preserves `IsF2M`, does not increase `lpCost c`, and
strictly shrinks `(fracEdges y).card`. -/
lemma step_shrink_fracEdges_of_perturbation {N : ℕ} (c : Sym2 (Fin N) → ℝ)
    {y : Sym2 (Fin N) → ℝ} (hy : IsF2M y)
    (Δ : Sym2 (Fin N) → ℝ)
    (hSupp : ∀ e, e ∉ fracEdges y → Δ e = 0)
    (hNz : ∃ e ∈ fracEdges y, Δ e ≠ 0)
    (hZeroDeg : ∀ v : Fin N, cutSum Δ {v} = 0) :
    ∃ y' : Sym2 (Fin N) → ℝ,
      IsF2M y' ∧ lpCost c y' ≤ lpCost c y ∧ (fracEdges y').card < (fracEdges y).card := by
  classical
  -- Orient `Δ` so `lpCost c Δ' ≤ 0`:
  let Δ' : Sym2 (Fin N) → ℝ := if lpCost c Δ ≤ 0 then Δ else fun e => - Δ e
  have hSupp' : ∀ e, e ∉ fracEdges y → Δ' e = 0 := by
    intro e he; dsimp [Δ']; split_ifs <;> simp [hSupp e he]
  have hNz' : ∃ e ∈ fracEdges y, Δ' e ≠ 0 := by
    rcases hNz with ⟨e₀, he₀, hne⟩
    refine ⟨e₀, he₀, ?_⟩
    dsimp [Δ']; split_ifs <;> simp [hne]
  have hZeroDeg' : ∀ v : Fin N, cutSum Δ' {v} = 0 := by
    intro v
    dsimp [Δ']
    split_ifs
    · exact hZeroDeg v
    · dsimp [cutSum]
      rw [Finset.sum_neg_distrib]
      change - cutSum Δ {v} = 0
      simp [hZeroDeg v]
  have hCostLe0 : lpCost c Δ' ≤ 0 := by
    dsimp [Δ']
    split_ifs with hle
    · exact hle
    · have hneg : lpCost c (fun e => - Δ e) = - lpCost c Δ := by
        dsimp [lpCost]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun e _ => by ring
      linarith
  let Snz := (fracEdges y).filter fun e => Δ' e ≠ 0
  have hSnz_ne : Snz.Nonempty := by
    rcases hNz' with ⟨e₀, he₀, hne⟩
    exact ⟨e₀, mem_filter.mpr ⟨he₀, hne⟩⟩
  let cap : Sym2 (Fin N) → ℝ := fun e =>
    if 0 < Δ' e then (1 - y e) / Δ' e else y e / (- Δ' e)
  have hcap_pos : ∀ e ∈ Snz, 0 < cap e := by
    intro e he
    rcases mem_filter.mp he with ⟨heF, hne⟩
    obtain ⟨_, hy0, hy1⟩ := mem_fracEdges_iff.mp heF
    dsimp [cap]
    split_ifs with hpos
    · exact div_pos (by linarith) hpos
    · have hneg : Δ' e < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne
      exact div_pos hy0 (by linarith)
  let imgs := Snz.image cap
  have himgs_ne : imgs.Nonempty := hSnz_ne.image cap
  let t : ℝ := imgs.min' himgs_ne
  have ht_mem : t ∈ imgs := Finset.min'_mem imgs himgs_ne
  rcases mem_image.mp ht_mem with ⟨e_star, he_star_Snz, hcap_eq⟩
  have ht_pos : 0 < t := hcap_eq ▸ hcap_pos e_star he_star_Snz
  have ht_le : ∀ e ∈ Snz, t ≤ cap e :=
    fun e he => Finset.min'_le imgs (cap e) (mem_image.mpr ⟨e, he, rfl⟩)
  let y' : Sym2 (Fin N) → ℝ := fun e => y e + t * Δ' e
  have hy'_bounds : ∀ e : Sym2 (Fin N), 0 ≤ y' e ∧ y' e ≤ 1 := by
    intro e
    dsimp [y']
    by_cases heF : e ∈ fracEdges y
    · obtain ⟨_, hy0, hy1⟩ := mem_fracEdges_iff.mp heF
      by_cases hne : Δ' e = 0
      · simp [hne]; exact ⟨le_of_lt hy0, le_of_lt hy1⟩
      · have heS : e ∈ Snz := mem_filter.mpr ⟨heF, hne⟩
        have htle := ht_le e heS
        dsimp [cap] at htle
        by_cases hpos : 0 < Δ' e
        · simp only [hpos, ↓reduceIte] at htle
          have h1 : t * Δ' e ≤ 1 - y e := (le_div_iff₀ hpos).mp htle
          have h2 : 0 ≤ t * Δ' e := mul_nonneg (le_of_lt ht_pos) (le_of_lt hpos)
          exact ⟨by linarith, by linarith⟩
        · simp only [hpos, ↓reduceIte] at htle
          have hneg : 0 < - Δ' e := by
            have : Δ' e < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne
            linarith
          have h1 : t * (- Δ' e) ≤ y e := by
            have := (le_div_iff₀ hneg).mp htle
            linarith
          have h2 : 0 ≤ t * (- Δ' e) := mul_nonneg (le_of_lt ht_pos) (le_of_lt hneg)
          exact ⟨by linarith, by linarith⟩
    · rw [hSupp' e heF, mul_zero, add_zero]
      exact hy.2.1 e
  have hy'_f2m : IsF2M y' := by
    refine ⟨?_, hy'_bounds, ?_⟩
    · intro u
      have hnot : s(u, u) ∉ fracEdges y := by
        intro h; exact (mem_edgeFinset_iff.mp (mem_fracEdges_iff.mp h).1) rfl
      dsimp [y']
      rw [hy.1 u, hSupp' _ hnot]
      ring
    · intro v
      have hlin : cutSum y' {v} = cutSum y {v} + t * cutSum Δ' {v} := by
        dsimp [cutSum, y']
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      rw [hlin, hy.2.2 v, hZeroDeg' v]
      ring
  have hy'_cost : lpCost c y' ≤ lpCost c y := by
    have hlin : lpCost c y' = lpCost c y + t * lpCost c Δ' := by
      dsimp [lpCost, y']
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => by ring
    have hnonpos : t * lpCost c Δ' ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht_pos) hCostLe0
    linarith
  have he_star_not : e_star ∉ fracEdges y' := by
    rcases mem_filter.mp he_star_Snz with ⟨heF, hne⟩
    rw [mem_fracEdges_iff]
    rintro ⟨_, hy'0, hy'1⟩
    dsimp [y'] at hy'0 hy'1
    rw [← hcap_eq] at hy'0 hy'1
    dsimp [cap] at hy'0 hy'1
    by_cases hpos : 0 < Δ' e_star
    · simp only [hpos, ↓reduceIte] at hy'1
      have hmul : (1 - y e_star) / Δ' e_star * Δ' e_star = 1 - y e_star :=
        div_mul_cancel₀ _ (ne_of_gt hpos)
      linarith
    · simp only [hpos, ↓reduceIte] at hy'0
      have hneg : - Δ' e_star ≠ 0 := by
        have : Δ' e_star < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne
        linarith
      have hmul : y e_star / (- Δ' e_star) * Δ' e_star = - y e_star := by
        have h1 : y e_star / (- Δ' e_star) * (- Δ' e_star) = y e_star :=
          div_mul_cancel₀ _ hneg
        linarith
      linarith
  have hSubErase : fracEdges y' ⊆ (fracEdges y).erase e_star := by
    intro e he'
    have heF : e ∈ fracEdges y := by
      by_contra hnot
      obtain ⟨_, hy'0, hy'1⟩ := mem_fracEdges_iff.mp he'
      dsimp [y'] at hy'0 hy'1
      rw [hSupp' e hnot, mul_zero, add_zero] at hy'0 hy'1
      rcases eq_zero_or_one_of_not_mem_fracEdges hy (mem_fracEdges_iff.mp he').1 hnot with h0 | h1
      · linarith
      · linarith
    have he_ne : e ≠ e_star := fun hEq => he_star_not (hEq ▸ he')
    exact mem_erase.mpr ⟨he_ne, heF⟩
  have he_star_in : e_star ∈ fracEdges y := (mem_filter.mp he_star_Snz).1
  have hlt_card : (fracEdges y').card < (fracEdges y).card :=
    lt_of_le_of_lt (Finset.card_le_card hSubErase) (Finset.card_erase_lt_of_mem he_star_in)
  exact ⟨y', hy'_f2m, hy'_cost, hlt_card⟩
/-- Double-counting incidence between `fracVerts y` and `fracEdges y`:
`∑ v ∈ fracVerts y, (fracInc y v).card = 2 * (fracEdges y).card`. -/
lemma sum_card_fracInc_eq_two_mul_card_fracEdges {N : ℕ} (y : Sym2 (Fin N) → ℝ) :
    (∑ v ∈ fracVerts y, (fracInc y v).card) = 2 * (fracEdges y).card := by
  classical
  have hAll :
      (∑ v ∈ fracVerts y, (fracInc y v).card) = ∑ v : Fin N, (fracInc y v).card := by
    refine Finset.sum_subset (Finset.subset_univ (fracVerts y)) fun v _ hvNot => ?_
    have hEmpty : ¬(fracInc y v).Nonempty := fun hne =>
      hvNot (by simp [fracVerts, hne])
    rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    simp [hEmpty]
  rw [hAll]
  have hCardSum :
      (∑ v : Fin N, (fracInc y v).card) =
        ∑ v : Fin N, ∑ e ∈ fracEdges y, if e ∈ cutEdges ({v} : Finset (Fin N)) then 1 else 0 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp [fracInc]
    rw [← Finset.sum_filter]
    simp
  have hTwoCard : 2 * (fracEdges y).card = ∑ _e ∈ fracEdges y, 2 := by
    simp [Nat.mul_comm]
  rw [hCardSum, Finset.sum_comm, hTwoCard]
  refine Finset.sum_congr rfl fun e he => ?_
  have heEdge : e ∈ edgeFinset N := (mem_fracEdges_iff.mp he).1
  have hReal :
      ((∑ v : Fin N, if e ∈ cutEdges ({v} : Finset (Fin N)) then (1 : ℕ) else 0) : ℝ) = 2 := by
    push_cast
    have h1 :
        (∑ v : Fin N, (if e ∈ cutEdges ({v} : Finset (Fin N)) then (1 : ℝ) else (0 : ℝ))) =
          Sym2.lift ⟨fun _ _ => (1 : ℝ) + 1, fun _ _ => add_comm _ _⟩ e :=
      sum_singleton_cut_potentials (fun _ => (1 : ℝ)) heEdge
    rw [h1]
    induction e using Sym2.ind with
    | _ a b => norm_num
  exact_mod_cast hReal

/-- **Kernel Perturbation Lemma (Degree `≥ 3` Elimination)**:
Whenever any vertex `v₀ ∈ fracVerts y` has degree at least `3` in `fracEdges y`, dimension counting
(`|fracVerts y| < |fracEdges y|`) produces a nonzero zero-degree-sum perturbation shrinking
`(fracEdges y).card` without increasing `lpCost c`. -/
theorem step_shrink_of_deg_ge_three {N : ℕ} (c : Sym2 (Fin N) → ℝ)
    {y : Sym2 (Fin N) → ℝ} (hy : IsF2M y)
    {v₀ : Fin N} (hv₀ : v₀ ∈ fracVerts y) (hdeg3 : 3 ≤ (fracInc y v₀).card) :
    ∃ y' : Sym2 (Fin N) → ℝ,
      IsF2M y' ∧ lpCost c y' ≤ lpCost c y ∧ (fracEdges y').card < (fracEdges y).card := by
  classical
  have hCardLt : (fracVerts y).card < (fracEdges y).card := by
    have hsum := sum_card_fracInc_eq_two_mul_card_fracEdges y
    have hsplit :
        (∑ v ∈ fracVerts y, (fracInc y v).card) =
          (fracInc y v₀).card + ∑ v ∈ (fracVerts y).erase v₀, (fracInc y v).card := by
      rw [← Finset.add_sum_erase _ _ hv₀]
    have herase_ge :
        2 * ((fracVerts y).erase v₀).card ≤
          ∑ v ∈ (fracVerts y).erase v₀, (fracInc y v).card := by
      calc
        2 * ((fracVerts y).erase v₀).card = ∑ _v ∈ (fracVerts y).erase v₀, 2 := by
          simp [Nat.mul_comm]
        _ ≤ ∑ v ∈ (fracVerts y).erase v₀, (fracInc y v).card :=
          Finset.sum_le_sum fun v hv => two_le_card_fracInc hy (erase_subset v₀ _ hv)
    have hcard_erase : ((fracVerts y).erase v₀).card + 1 = (fracVerts y).card :=
      Finset.card_erase_add_one hv₀
    omega
  let E := fracEdges y
  let V := fracVerts y
  let incMap : (↥E → ℝ) →ₗ[ℝ] (↥V → ℝ) :=
    { toFun := fun w v =>
        ∑ e : ↥E, if e.1 ∈ cutEdges ({v.1} : Finset (Fin N)) then w e else 0
      map_add' := fun w₁ w₂ => by
        funext v
        dsimp
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
      map_smul' := fun r w => by
        funext v
        dsimp
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring }
  have hfinE : Module.finrank ℝ (↥E → ℝ) = E.card := by
    rw [Module.finrank_pi, Fintype.card_coe]
  have hfinV : Module.finrank ℝ (↥V → ℝ) = V.card := by
    rw [Module.finrank_pi, Fintype.card_coe]
  have hrk := LinearMap.finrank_range_add_finrank_ker incMap
  have hrange_le : Module.finrank ℝ ↥incMap.range ≤ V.card := by
    rw [← hfinV]
    exact Submodule.finrank_le incMap.range
  have hker_pos : 0 < Module.finrank ℝ ↥incMap.ker := by
    rw [hfinE] at hrk
    change V.card < E.card at hCardLt
    omega
  obtain ⟨w₀, hw₀_nz⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ)).mp hker_pos
  have hw₀_val_nz : (w₀ : ↥E → ℝ) ≠ 0 := fun h => hw₀_nz (Subtype.ext h)
  have hex_e : ∃ e : ↥E, (w₀ : ↥E → ℝ) e ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hw₀_val_nz (funext hall)
  rcases hex_e with ⟨⟨e₀, he₀⟩, he₀_nz⟩
  let Δ : Sym2 (Fin N) → ℝ := fun e => if h : e ∈ E then (w₀ : ↥E → ℝ) ⟨e, h⟩ else 0
  have hSupp : ∀ e, e ∉ fracEdges y → Δ e = 0 := by
    intro e he; simp [Δ, E, he]
  have hNz : ∃ e ∈ fracEdges y, Δ e ≠ 0 :=
    ⟨e₀, he₀, by simp [Δ, he₀, he₀_nz]⟩
  have hZeroDeg : ∀ v : Fin N, cutSum Δ {v} = 0 := by
    intro v
    by_cases hvV : v ∈ V
    · have hker_v : incMap (w₀ : ↥E → ℝ) ⟨v, hvV⟩ = 0 := by
        have h1 : incMap (w₀ : ↥E → ℝ) = 0 := w₀.2
        exact congrFun h1 ⟨v, hvV⟩
      dsimp [incMap] at hker_v
      rw [← hker_v]
      dsimp [cutSum]
      have hcut_eq :
          (∑ e ∈ cutEdges ({v} : Finset (Fin N)), Δ e) =
            ∑ e ∈ E, if e ∈ cutEdges ({v} : Finset (Fin N)) then Δ e else 0 := by
        have h1 :
            (∑ e ∈ cutEdges ({v} : Finset (Fin N)), Δ e) =
              ∑ e ∈ cutEdges ({v} : Finset (Fin N)), if e ∈ E then Δ e else 0 := by
          refine Finset.sum_congr rfl fun e _ => ?_
          by_cases heE : e ∈ E <;> simp [Δ, heE]
        rw [h1, ← Finset.sum_filter, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext e; simp [and_comm]
      rw [hcut_eq, ← Finset.sum_attach E]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp [Δ, e.2]
    · dsimp [cutSum]
      refine Finset.sum_eq_zero fun e he => ?_
      have hnotE : e ∉ E := by
        intro heE
        have hinc : e ∈ fracInc y v := mem_filter.mpr ⟨heE, he⟩
        exact hvV (mem_filter.mpr ⟨mem_univ v, ⟨e, hinc⟩⟩)
      simp [Δ, hnotE]
  exact step_shrink_fracEdges_of_perturbation c hy Δ hSupp hNz hZeroDeg

end TruthMines.Results.MetricTSPOneTwoGap
