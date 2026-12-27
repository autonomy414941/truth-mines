module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Topology.Algebra.Star.Unitary
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNHaar
public import TruthMines.Core.MeasureTheory.GaugeTheory.Lattice4DWilson
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonBlockHeatBath

/-!
# Local `4⁴`-Window Polymer Percolation Obstruction & First-Exit Crossing-Strip Structure

This module establishes the non-perturbative local-window rare-event bounds and dynamic
first-exit crossing-strip identities governing the intermediate-coupling bridge `[2.50, b_c]`
in 4D `SU(2)` Wilson lattice gauge theory:

1. **Multi-Block `PlaquetteSeparated` Exterior-Conditioned Factorization & Exit Lower Bound**:
   - `blockHeatBath_biUnion_prod_of_plaquetteSeparated`: for any finite family `{B i}_{i ∈ s}` of
     pairwise `PlaquetteSeparated` link blocks and continuous `[0, 1]`-valued block-safe factors
     `g i` that may depend arbitrarily on `B i` and on the shared exterior `(⋃_{j ∈ s} B j)ᶜ`
     (allowing arbitrary exterior-dependent cap centers `Q_i(U_{Bᶜ}) ∈ SU(N)`), the joint block
     heat-bath factorizes identically into `∏ i ∈ s, blockHeatBath N β (B i) (g i) U`.
   - `wilsonMeasure_exists_exit_ge_of_plaquetteSeparated`: whenever each single-block conditional
     safe expectation satisfies `blockHeatBath N β (B i) (g i) U ≤ 1 - p₀` (`0 ≤ p₀ ≤ 1`), the
     true unmodified `wilsonMeasure N L β` probability of at least one exit satisfies
     `1 - (1 - p₀) ^ s.card ≤ ∫ (1 - ∏ i ∈ s, g i U) ∂(wilsonMeasure N L β)`.
   - `plaquetteSeparated_singleton_of_evenSite` & `card_evenSites_box4_eq_128`: on any even 4D
     periodic torus (`∀ μ, Even (L μ)` and `2 ≤ L μ`), all even-parity sites in any fixed
     direction `d : Fin 4` define pairwise `PlaquetteSeparated` singleton link blocks, providing
     `128` conditionally independent links inside every embedded `4⁴` window (`L μ ≥ 4`).

2. **Exact `SU(2)` Quaternion Staple Closure (`κ ≤ 6`), Optimal-Center Rearrangement, and
   `4⁴`-Window Polymer Percolation Lower Bound**:
   - `su2_sum_eq_norm_smul`: every finite sum `∑ k ∈ S, (F k).1` of `SU(2)` matrices equals
     `(κ : ℂ) • V.1` for an explicit `V : SUN 2` and real norm `0 ≤ κ ≤ S.card`.
   - `card_incidentPlaquettes_le_six` & `trace_re_plaquetteHolonomy_update`: every link
     `e : Link4D L` touches at most `6` elementary 4D plaquettes, and when `∀ μ, 2 ≤ L μ`, the
     conditional single-link `SU(2)` Wilson weight reduces to `exp(β * κ(U) * ½ Re Tr(g * V⁻¹))`
     with `0 ≤ κ(U) ≤ 6`.
   - `su2AxialExit_antitone`, `su2CapTail_ge_axialCapTail`, `su2Exit_ge_su2AxialExit`,
     `su2_singleton_blockHeatBath_exit_ge`, & `su2_wilsonMeasure_window_exit_ge`: Chebyshev
     double-integral monotonicity in concentration `0 ≤ β * κ(U) ≤ 6 * β` and Hardy–Littlewood
     level-set rearrangement on `sunHaar 2` prove that no exterior-chosen cap center `Q ∈ SU(2)`
     has smaller exit probability than the axial vMF tail at maximum concentration `6 * β`,
     yielding the volume-independent `4⁴`-window lower bound
     `1 - (1 - su2AxialExit (6 * β) ψ) ^ s.card ≤ ∫ (1 - ∏ x ∈ s, ...) ∂(wilsonMeasure 2 L β)`.

3. **Dynamic First-Exit Crossing-Strip Spectral Covariance Inequality & Two-Phase Coexistence
   Obstruction**:
   - `spectral_slice_cov_ge_antipode`: for any nonnegative transfer spectrum `λ_i ≥ 0` and
     symmetric nonnegative couplings `w_{ij} = w_{ji} ≥ 0`, every intermediate slice lag
     `1 ≤ s ≤ 2k - 1` dominates the antipodal covariance at `s = k`.
   - `twoPhase_doublingDefect_at_coexistence`, `twoPhase_doublingDefect_le_off_coexistence`, and
     `twoPhase_crossing_secant_sq_ge`: in any two-phase coexistence family with latent heat
     `Δs > 0`, every `β ≠ c` has exponential doubling-defect decay `≤ 2 exp(-V |f₊ - f₋|) → 0`,
     yet `A_V(c) = ½ log 2 > 3 / 200` for all `V > 0` and the crossing-strip average squared
     secant slope diverges linearly in volume `> (V Δs) / 225`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Set Finset Matrix
open scoped BigOperators Matrix

/-! ## Section 1: Multi-Block `PlaquetteSeparated` Exterior-Conditioned Exit Lower Bound -/

section MultiBlockPercolation

theorem PlaquetteSeparated.biUnion_right {ι : Type*} [DecidableEq ι] {L : Fin 4 → ℕ}
    {A : Finset (Link4D L)} {t : Finset ι} {B : ι → Finset (Link4D L)}
    (h : ∀ j ∈ t, PlaquetteSeparated A (B j)) :
    PlaquetteSeparated A (t.biUnion B) := by
  refine ⟨Finset.disjoint_left.mpr fun e heA heU => ?_, fun p => ?_⟩
  · obtain ⟨j, hj, hej⟩ := Finset.mem_biUnion.mp heU
    exact Finset.disjoint_left.mp (h j hj).1 heA hej
  · by_cases hA : Disjoint (plaquetteEdgeSet p) A
    · exact Or.inl hA
    · refine Or.inr (Finset.disjoint_left.mpr fun e hep heU => ?_)
      obtain ⟨j, hj, hej⟩ := Finset.mem_biUnion.mp heU
      rcases (h j hj).2 p with h1 | h2
      · exact hA h1
      · exact Finset.disjoint_left.mp h2 hep hej

/-- **Exact Multi-Block Conditional Expectation Factorization with Shared-Exterior Dependence**:
If `{B i}_{i ∈ s}` is a finite family of pairwise `PlaquetteSeparated` link blocks and each
continuous observable `g i` is invariant under resampling all *other* blocks `B j` (`j ∈ s`,
`j ≠ i`) — while permitted to depend arbitrarily on `B i` and on the shared exterior
`(⋃_{k ∈ s} B k)ᶜ` — then `blockHeatBath` over `s.biUnion B` factorizes identically into the
product of individual block heat-baths `∏ i ∈ s, blockHeatBath N β (B i) (g i) U`. -/
theorem blockHeatBath_biUnion_prod_of_plaquetteSeparated
    {ι : Type*} [DecidableEq ι] (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (s : Finset ι) (B : ι → Finset (Link4D L))
    (g : ι → GaugeConfig N L → ℝ)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → PlaquetteSeparated (B i) (B j))
    (hcont : ∀ i ∈ s, Continuous (g i))
    (hindep : ∀ i ∈ s, ∀ U V : GaugeConfig N L,
      (∀ e : Link4D L, (∀ j ∈ s, j ≠ i → e ∉ B j) → U e = V e) → g i U = g i V)
    (U : GaugeConfig N L) :
    blockHeatBath N β (s.biUnion B) (fun X => ∏ i ∈ s, g i X) U =
      ∏ i ∈ s, blockHeatBath N β (B i) (g i) U := by
  induction s using Finset.induction_on generalizing U with
  | empty =>
    simp only [Finset.biUnion_empty, Finset.prod_empty]
    unfold blockHeatBath
    simp only [mul_one]
    exact div_self (blockPartition_pos N β ∅ U).ne'
  | @insert a t ha ih =>
    have hsep_t : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → PlaquetteSeparated (B i) (B j) :=
      fun i hi j hj hij => hsep i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have hcont_t : ∀ i ∈ t, Continuous (g i) :=
      fun i hi => hcont i (Finset.mem_insert_of_mem hi)
    have hindep_t : ∀ i ∈ t, ∀ U₁ V₁ : GaugeConfig N L,
        (∀ e : Link4D L, (∀ j ∈ t, j ≠ i → e ∉ B j) → U₁ e = V₁ e) → g i U₁ = g i V₁ := by
      intro i hi U₁ V₁ hUV
      refine hindep i (Finset.mem_insert_of_mem hi) U₁ V₁ fun e he => hUV e fun j hj hji => ?_
      exact he j (Finset.mem_insert_of_mem hj) hji
    have hsep_at : PlaquetteSeparated (B a) (t.biUnion B) :=
      PlaquetteSeparated.biUnion_right fun j hj =>
        hsep a (Finset.mem_insert_self a t) j (Finset.mem_insert_of_mem hj)
          (fun h => ha (h ▸ hj))
    have hcont_a : Continuous (g a) := hcont a (Finset.mem_insert_self a t)
    have hcont_prod : Continuous (fun X : GaugeConfig N L => ∏ i ∈ t, g i X) :=
      continuous_finsetProd t fun i hi => hcont_t i hi
    have hΦ_ind : ∀ W X : GaugeConfig N L, g a (spliceConfig (t.biUnion B) W X) = g a X := by
      intro W X
      refine hindep a (Finset.mem_insert_self a t) _ _ fun e he => ?_
      have hnot : e ∉ t.biUnion B := by
        rw [Finset.mem_biUnion]; push Not
        intro j hj
        exact he j (Finset.mem_insert_of_mem hj) (fun h => ha (h ▸ hj))
      simp [spliceConfig, hnot]
    have hΨ_ind : ∀ W X : GaugeConfig N L,
        (∏ i ∈ t, g i (spliceConfig (B a) W X)) = ∏ i ∈ t, g i X := by
      intro W X
      refine Finset.prod_congr rfl fun i hi => ?_
      refine hindep i (Finset.mem_insert_of_mem hi) _ _ fun e he => ?_
      have hnot : e ∉ B a :=
        he a (Finset.mem_insert_self a t) (fun h => ha (h ▸ hi))
      simp [spliceConfig, hnot]
    rw [Finset.biUnion_insert]
    have hprod_eq : (fun X : GaugeConfig N L => ∏ i ∈ insert a t, g i X) =
        fun X => g a X * (∏ i ∈ t, g i X) := by
      funext X; exact Finset.prod_insert ha
    rw [hprod_eq,
      blockHeatBath_union_mul_of_plaquetteSeparated N β hsep_at hcont_a hcont_prod hΦ_ind hΨ_ind U,
      blockHeatBath_union_of_indep_right N β hsep_at hcont_a hΦ_ind U,
      blockHeatBath_union_of_indep_left N β hsep_at hcont_prod hΨ_ind U,
      ih hsep_t hcont_t hindep_t U,
      Finset.prod_insert ha]

/-- **Unconditional `wilsonMeasure N L β` Multi-Block Window-Exit Probability Lower Bound**:
If `{B i}_{i ∈ s}` are pairwise `PlaquetteSeparated` link blocks and `0 ≤ g i U ≤ 1` are continuous
exterior-dependent safe-event weights satisfying `blockHeatBath N β (B i) (g i) U ≤ 1 - p₀`
(`0 ≤ p₀ ≤ 1`) for every `i ∈ s` and `U`, then
`1 - (1 - p₀) ^ s.card ≤ ∫ (1 - ∏ i ∈ s, g i U) ∂(wilsonMeasure N L β)`. -/
theorem wilsonMeasure_exists_exit_ge_of_plaquetteSeparated
    {ι : Type*} [DecidableEq ι] (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (s : Finset ι) (B : ι → Finset (Link4D L))
    (g : ι → GaugeConfig N L → ℝ) {p₀ : ℝ}
    (_hp₀_nn : 0 ≤ p₀) (hp₀_le : p₀ ≤ 1)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → PlaquetteSeparated (B i) (B j))
    (hcont : ∀ i ∈ s, Continuous (g i))
    (hg_nn : ∀ i ∈ s, ∀ U, 0 ≤ g i U)
    (hindep : ∀ i ∈ s, ∀ U V : GaugeConfig N L,
      (∀ e : Link4D L, (∀ j ∈ s, j ≠ i → e ∉ B j) → U e = V e) → g i U = g i V)
    (hub : ∀ i ∈ s, ∀ U, blockHeatBath N β (B i) (g i) U ≤ 1 - p₀) :
    1 - (1 - p₀) ^ s.card ≤
      ∫ U, (1 - ∏ i ∈ s, g i U) ∂(wilsonMeasure N L β) := by
  have hcont_P : Continuous (fun U : GaugeConfig N L => ∏ i ∈ s, g i U) :=
    continuous_finsetProd s fun i hi => hcont i hi
  have hint_P : Integrable (fun U : GaugeConfig N L => ∏ i ∈ s, g i U) (wilsonMeasure N L β) :=
    hcont_P.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_HB : Integrable
      (blockHeatBath N β (s.biUnion B) (fun X => ∏ i ∈ s, g i X)) (wilsonMeasure N L β) :=
    (continuous_blockHeatBath N β (s.biUnion B) hcont_P).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpoint : ∀ U : GaugeConfig N L,
      blockHeatBath N β (s.biUnion B) (fun X => ∏ i ∈ s, g i X) U ≤ (1 - p₀) ^ s.card := by
    intro U
    rw [blockHeatBath_biUnion_prod_of_plaquetteSeparated N β s B g hsep hcont hindep U]
    have hbh_nn : ∀ i ∈ s, 0 ≤ blockHeatBath N β (B i) (g i) U := by
      intro i hi
      unfold blockHeatBath
      refine div_nonneg (integral_nonneg fun W => ?_) (blockPartition_pos N β (B i) U).le
      exact mul_nonneg (boltzmannWeight_pos β _).le (hg_nn i hi _)
    have hprod_nn : ∀ t : Finset ι, t ⊆ s → 0 ≤ ∏ i ∈ t, blockHeatBath N β (B i) (g i) U := by
      intro t ht
      induction t using Finset.induction_on with
      | empty => simp
      | @insert b q hb ihq =>
        rw [Finset.prod_insert hb]
        exact mul_nonneg (hbh_nn b (ht (Finset.mem_insert_self b q)))
          (ihq ((Finset.subset_insert b q).trans ht))
    have hprod_le : ∀ t : Finset ι, t ⊆ s →
        ∏ i ∈ t, blockHeatBath N β (B i) (g i) U ≤ ∏ _i ∈ t, (1 - p₀) := by
      intro t ht
      induction t using Finset.induction_on with
      | empty => simp
      | @insert a r ha ihr =>
        have has : a ∈ s := ht (Finset.mem_insert_self a r)
        have hrs : r ⊆ s := (Finset.subset_insert a r).trans ht
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hub a has U) (ihr hrs) (hprod_nn r hrs) (by linarith)
    calc
      ∏ i ∈ s, blockHeatBath N β (B i) (g i) U
          ≤ ∏ _i ∈ s, (1 - p₀) := hprod_le s Finset.Subset.rfl
      _ = (1 - p₀) ^ s.card := Finset.prod_const (1 - p₀)
  have hint_le : ∫ U, (∏ i ∈ s, g i U) ∂(wilsonMeasure N L β) ≤ (1 - p₀) ^ s.card := by
    rw [← integral_wilsonMeasure_blockHeatBath N β (s.biUnion B) hcont_P]
    calc
      ∫ U, blockHeatBath N β (s.biUnion B) (fun X => ∏ i ∈ s, g i X) U ∂(wilsonMeasure N L β)
          ≤ ∫ _U, (1 - p₀) ^ s.card ∂(wilsonMeasure N L β) :=
            integral_mono hint_HB (integrable_const _) hpoint
      _ = (1 - p₀) ^ s.card := by simp
  rw [integral_sub (integrable_const 1) hint_P]
  simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
  linarith [ hp₀_le, hint_le ]

/-- Even-parity sites `(∑ μ, (x μ).val) % 2 = 0` on a 4D periodic torus `Site4D L`. -/
def isEvenSite4D {L : Fin 4 → ℕ} (x : Site4D L) : Prop :=
  (∑ μ : Fin 4, (x μ).val) % 2 = 0

/-- Shifting any site by one lattice unit along axis `ρ` on an even torus (`Even (L ρ)`, `2 ≤ L ρ`)
flips site parity mod `2`. -/
theorem shiftSite_mod_two_ne {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (heven : ∀ μ, Even (L μ)) (hge2 : ∀ μ, 2 ≤ L μ)
    (z : Site4D L) (ρ : Fin 4) :
    (∑ μ : Fin 4, ((shiftSite z ρ) μ).val) % 2 ≠ (∑ μ : Fin 4, (z μ).val) % 2 := by
  have hL2 : L ρ % 2 = 0 := Nat.even_iff.mp (heven ρ)
  have hz_lt : (z ρ).val < L ρ := ZMod.val_lt (z ρ)
  have hge : 2 ≤ L ρ := hge2 ρ
  have hval_mod : ((shiftSite z ρ) ρ).val % 2 ≠ (z ρ).val % 2 := by
    by_cases hlt : (z ρ).val + 1 < L ρ
    · rw [val_shiftSite_self_of_lt hlt]
      omega
    · have htop : (z ρ).val + 1 = L ρ := by omega
      have h0 : (shiftSite z ρ) ρ = 0 := by
        unfold shiftSite
        rw [Function.update_self]
        have hc : (z ρ : ZMod (L ρ)) + 1 = (((z ρ).val + 1 : ℕ) : ZMod (L ρ)) := by
          push_cast; simp
        rw [hc, htop, ZMod.natCast_self]
      rw [h0, ZMod.val_zero]
      omega
  have hsum_rest :
      (∑ μ : Fin 4, ((shiftSite z ρ) μ).val) + (z ρ).val =
        (∑ μ : Fin 4, (z μ).val) + ((shiftSite z ρ) ρ).val := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ρ),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ ρ)]
    have hrest : ∑ μ ∈ Finset.univ.erase ρ, ((shiftSite z ρ) μ).val =
        ∑ μ ∈ Finset.univ.erase ρ, (z μ).val := by
      refine Finset.sum_congr rfl fun μ hμ => ?_
      have hne : μ ≠ ρ := Finset.ne_of_mem_erase hμ
      simp [shiftSite, Function.update_of_ne hne]
    rw [hrest]
    omega
  omega

/-- **Pairwise `PlaquetteSeparated` Property of Even-Parity Single-Direction Links**:
On any even 4D torus (`∀ μ, Even (L μ)` and `2 ≤ L μ`), for any fixed direction `d : Fin 4` and any
two distinct even-parity sites `x ≠ y`, the singleton link blocks `{(x, d)}` and `{(y, d)}` share
no elementary 4D plaquette. -/
theorem plaquetteSeparated_singleton_of_evenSite {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (heven : ∀ μ, Even (L μ)) (hge2 : ∀ μ, 2 ≤ L μ)
    (d : Fin 4) {x y : Site4D L} (hx : isEvenSite4D x) (hy : isEvenSite4D y) (hxy : x ≠ y) :
    PlaquetteSeparated ({(x, d)} : Finset (Link4D L)) ({(y, d)} : Finset (Link4D L)) := by
  have hdisj : Disjoint ({(x, d)} : Finset (Link4D L)) ({(y, d)} : Finset (Link4D L)) := by
    rw [Finset.disjoint_singleton]
    intro h
    exact hxy (Prod.mk.inj h).1
  refine ⟨hdisj, fun p => ?_⟩
  by_contra! hnot
  rcases hnot with ⟨h1, h2⟩
  have hx_mem : (x, d) ∈ plaquetteEdgeSet p := by
    by_contra hmem; exact h1 (Finset.disjoint_singleton_right.mpr hmem)
  have hy_mem : (y, d) ∈ plaquetteEdgeSet p := by
    by_contra hmem; exact h2 (Finset.disjoint_singleton_right.mpr hmem)
  rcases p with ⟨⟨z, μ, ν⟩, hlt⟩
  have hμν : μ ≠ ν := ne_of_lt hlt
  simp only [plaquetteEdgeSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hx_mem hy_mem
  have hpar_z_ν := shiftSite_mod_two_ne heven hge2 z ν
  have hpar_z_μ := shiftSite_mod_two_ne heven hge2 z μ
  unfold isEvenSite4D at hx hy
  rcases hx_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hy_mem with ⟨h1y, h2y⟩ | ⟨h1y, h2y⟩ | ⟨h1y, h2y⟩ | ⟨h1y, h2y⟩
  all_goals
    try (subst h1y; exact hxy rfl)
    try (exact hμν h2y)
    try (exact hμν h2y.symm)
    try (subst h1y; omega)

/-- Every `4⁴` window (`Fin 4 × Fin 4 × Fin 4 × Fin 4`) contains `128` even-parity sites, hence
`128` pairwise `PlaquetteSeparated` single-direction links on any even 4D torus with `L μ ≥ 4`. -/
theorem card_evenSites_box4_eq_128 :
    ((Finset.univ : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4)).filter
      (fun w => (w.1.val + w.2.1.val + w.2.2.1.val + w.2.2.2.val) % 2 = 0)).card = 128 := by
  rw [Finset.card_filter]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_four]
  rfl

end MultiBlockPercolation

/-! ## Section 2: `SU(2)` Quaternion Staple Closure (`κ ≤ 6`), Rearrangement & Window Percolation -/

section SU2WindowPercolation

/-- `2 × 2` complex matrix representation `!![a, b; -star b, star a]` of a quaternion `(a, b) ∈ ℂ²`. -/
def quatMatrix2 (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![a, b; -star b, star a]

private theorem mul_star_self_eq_norm_sq (z : ℂ) :
    z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  change z * (starRingEnd ℂ) z = _
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Every `U : SUN 2` has quaternion entries `U₁₁ = star U₀₀`, `U₁₀ = -star U₀₁`, and
`‖U₀₀‖² + ‖U₀₁‖² = 1`. -/
theorem sun2_entries_eq (U : SUN 2) :
    U.1 1 1 = star (U.1 0 0) ∧ U.1 1 0 = -star (U.1 0 1) ∧
      ‖U.1 0 0‖ ^ 2 + ‖U.1 0 1‖ ^ 2 = 1 := by
  have hU := Matrix.mem_specialUnitaryGroup_iff.mp U.2
  have hstar_mul : star U.1 * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp hU.1
  have hmul_adj : U.1 * Matrix.adjugate U.1 = 1 := by
    rw [Matrix.mul_adjugate, hU.2, one_smul]
  have hadj_eq : star U.1 = Matrix.adjugate U.1 := by
    calc
      star U.1 = star U.1 * (U.1 * Matrix.adjugate U.1) := by rw [hmul_adj, mul_one]
      _ = (star U.1 * U.1) * Matrix.adjugate U.1 := by rw [Matrix.mul_assoc]
      _ = Matrix.adjugate U.1 := by rw [hstar_mul, one_mul]
  have h00 := congrFun (congrFun hadj_eq 0) 0
  have h01 := congrFun (congrFun hadj_eq 0) 1
  simp only [Matrix.star_apply, Matrix.adjugate_fin_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h01
  have h11 : U.1 1 1 = star (U.1 0 0) := h00.symm
  have h10 : U.1 1 0 = -star (U.1 0 1) := by
    have hs := congrArg star h01
    simpa only [star_star, star_neg] using hs
  have hdet : (U.1).det = 1 := hU.2
  rw [Matrix.det_fin_two, h11, h10] at hdet
  have hdet' : U.1 0 0 * star (U.1 0 0) + U.1 0 1 * star (U.1 0 1) = 1 := by
    linear_combination hdet
  rw [mul_star_self_eq_norm_sq, mul_star_self_eq_norm_sq] at hdet'
  have hre := congrArg Complex.re hdet'
  simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re] at hre
  exact ⟨h11, h10, hre⟩

theorem sun2_eq_quatMatrix2 (U : SUN 2) :
    U.1 = quatMatrix2 (U.1 0 0) (U.1 0 1) := by
  obtain ⟨h11, h10, -⟩ := sun2_entries_eq U
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quatMatrix2, h11, h10]

/-- Unit-norm quaternion `(a, b) ∈ ℂ²` (`‖a‖² + ‖b‖² = 1`) defines an element of `SUN 2`. -/
def quatToSUN2 (a b : ℂ) (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) : SUN 2 :=
  ⟨quatMatrix2 a b, by
    have hconj_sum : a * star a + b * star b = 1 := by
      rw [mul_star_self_eq_norm_sq, mul_star_self_eq_norm_sq]
      exact_mod_cast h
    rw [Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [quatMatrix2, Matrix.mul_apply, Fin.sum_univ_two]
      · exact hconj_sum
      · ring
      · ring
      · change star b * b + star a * a = 1
        linear_combination hconj_sum
    · rw [Matrix.det_fin_two]
      simp only [quatMatrix2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      change a * star a - b * (-star b) = 1
      linear_combination hconj_sum⟩

private theorem hypot_add_le (x₁ y₁ x₂ y₂ : ℝ) :
    Real.sqrt ((x₁ + x₂) ^ 2 + (y₁ + y₂) ^ 2) ≤
      Real.sqrt (x₁ ^ 2 + y₁ ^ 2) + Real.sqrt (x₂ ^ 2 + y₂ ^ 2) := by
  have hcross : x₁ * x₂ + y₁ * y₂ ≤
      Real.sqrt (x₁ ^ 2 + y₁ ^ 2) * Real.sqrt (x₂ ^ 2 + y₂ ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [sq_nonneg (x₁ * y₂ - x₂ * y₁)]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hs1 : Real.sqrt (x₁ ^ 2 + y₁ ^ 2) ^ 2 = x₁ ^ 2 + y₁ ^ 2 := Real.sq_sqrt (by positivity)
  have hs2 : Real.sqrt (x₂ ^ 2 + y₂ ^ 2) ^ 2 = x₂ ^ 2 + y₂ ^ 2 := Real.sq_sqrt (by positivity)
  nlinarith

private theorem finset_hypot_sum_le {α : Type*} (S : Finset α) (a b : α → ℂ) :
    Real.sqrt (‖∑ k ∈ S, a k‖ ^ 2 + ‖∑ k ∈ S, b k‖ ^ 2) ≤
      ∑ k ∈ S, Real.sqrt (‖a k‖ ^ 2 + ‖b k‖ ^ 2) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x t hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, Finset.sum_insert hx]
    have hna : ‖a x + ∑ k ∈ t, a k‖ ≤ ‖a x‖ + ‖∑ k ∈ t, a k‖ := norm_add_le _ _
    have hnb : ‖b x + ∑ k ∈ t, b k‖ ≤ ‖b x‖ + ‖∑ k ∈ t, b k‖ := norm_add_le _ _
    have hmono : Real.sqrt (‖a x + ∑ k ∈ t, a k‖ ^ 2 + ‖b x + ∑ k ∈ t, b k‖ ^ 2) ≤
        Real.sqrt ((‖a x‖ + ‖∑ k ∈ t, a k‖) ^ 2 + (‖b x‖ + ‖∑ k ∈ t, b k‖) ^ 2) := by
      refine Real.sqrt_le_sqrt ?_
      nlinarith [norm_nonneg (a x + ∑ k ∈ t, a k), norm_nonneg (b x + ∑ k ∈ t, b k)]
    exact (hmono.trans (hypot_add_le _ _ _ _)).trans (by linarith [ih])

/-- **Exact `SU(2)` Quaternion Sum Closure**:
Any finite sum `∑ k ∈ S, (F k).1` of `SU(2)` matrices equals `(κ : ℂ) • V.1` for some `V : SUN 2`
and scalar `0 ≤ κ ≤ S.card`. -/
theorem su2_sum_eq_norm_smul {α : Type*} (S : Finset α) (F : α → SUN 2) :
    ∃ (κ : ℝ) (V : SUN 2), 0 ≤ κ ∧ κ ≤ (S.card : ℝ) ∧
      (∑ k ∈ S, (F k).1) = (κ : ℂ) • V.1 := by
  let a : ℂ := ∑ k ∈ S, (F k).1 0 0
  let b : ℂ := ∑ k ∈ S, (F k).1 0 1
  let κ : ℝ := Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2)
  have hκ_nn : 0 ≤ κ := Real.sqrt_nonneg _
  have hκ_le : κ ≤ (S.card : ℝ) := by
    calc
      κ ≤ ∑ k ∈ S, Real.sqrt (‖(F k).1 0 0‖ ^ 2 + ‖(F k).1 0 1‖ ^ 2) :=
        finset_hypot_sum_le S (fun k => (F k).1 0 0) (fun k => (F k).1 0 1)
      _ = ∑ _k ∈ S, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [(sun2_entries_eq (F k)).2.2, Real.sqrt_one]
      _ = (S.card : ℝ) := by simp
  have hM_eq : (∑ k ∈ S, (F k).1) = quatMatrix2 a b := by
    have hq : ∀ k ∈ S, (F k).1 = quatMatrix2 ((F k).1 0 0) ((F k).1 0 1) :=
      fun k _ => sun2_eq_quatMatrix2 (F k)
    rw [Finset.sum_congr rfl hq]
    ext i j
    rw [Matrix.sum_apply]
    fin_cases i <;> fin_cases j
    · simp [quatMatrix2, a]
    · simp [quatMatrix2, b]
    · simp [quatMatrix2, b, Finset.sum_neg_distrib]
    · simp [quatMatrix2, a]
  by_cases hκ0 : κ = 0
  · refine ⟨0, 1, le_rfl, Nat.cast_nonneg _, ?_⟩
    have hsq0 : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 0 := by
      have hnn : 0 ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by positivity
      nlinarith [Real.sq_sqrt hnn, hκ0]
    have ha0 : a = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖b‖, norm_nonneg a])
    have hb0 : b = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖b‖, norm_nonneg b])
    rw [hM_eq, ha0, hb0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [quatMatrix2]
  · have hκ_pos : 0 < κ := lt_of_le_of_ne hκ_nn (Ne.symm hκ0)
    have hκ_c_ne : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ0
    have hnorm_unit : ‖a / (κ : ℂ)‖ ^ 2 + ‖b / (κ : ℂ)‖ ^ 2 = 1 := by
      rw [norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hκ_nn,
        div_pow, div_pow, ← add_div]
      have hsq : κ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := Real.sq_sqrt (by positivity)
      rw [← hsq]
      exact div_self (pow_ne_zero 2 hκ0)
    let V : SUN 2 := quatToSUN2 (a / (κ : ℂ)) (b / (κ : ℂ)) hnorm_unit
    refine ⟨κ, V, hκ_nn, hκ_le, ?_⟩
    rw [hM_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [V, quatToSUN2, quatMatrix2, Matrix.smul_apply, Matrix.of_apply,
        Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    · exact (mul_div_cancel₀ a hκ_c_ne).symm
    · exact (mul_div_cancel₀ b hκ_c_ne).symm
    · rw [star_div₀, Complex.star_def, Complex.conj_ofReal]
      field_simp [hκ_c_ne]
    · rw [star_div₀, Complex.star_def, Complex.conj_ofReal]
      exact (mul_div_cancel₀ (star a) hκ_c_ne).symm

/-- Elementary 4D plaquettes incident to a given link `e : Link4D L`. -/
def incidentPlaquettes {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (e : Link4D L) :
    Finset (Plaquette4D L) :=
  Finset.univ.filter (fun p => e ∈ plaquetteEdgeSet p)

/-- Every link `e : Link4D L` on a 4D periodic torus belongs to **at most `6`** elementary
plaquettes (`3` orthogonal axes `ν ≠ e.2` times `2` forward/backward positions). -/
theorem card_incidentPlaquettes_le_six {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (e : Link4D L) :
    (incidentPlaquettes e).card ≤ 6 := by
  classical
  rcases e with ⟨x_e, μ_e⟩
  let S : Finset ({ ν : Fin 4 // ν ≠ μ_e } × Bool) := Finset.univ
  have hS_card : S.card = 6 := by
    have hcard_sub : Fintype.card { ν : Fin 4 // ν ≠ μ_e } = 3 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    change Fintype.card ({ ν : Fin 4 // ν ≠ μ_e } × Bool) = 6
    rw [Fintype.card_prod, hcard_sub, Fintype.card_bool]
  let mkCand : { ν : Fin 4 // ν ≠ μ_e } × Bool → Plaquette4D L := fun ⟨⟨ν, hν⟩, b⟩ =>
    let y : Site4D L := if b then Function.update x_e ν (x_e ν - 1) else x_e
    if hlt : μ_e < ν then ⟨(y, μ_e, ν), hlt⟩
    else ⟨(y, ν, μ_e), lt_of_le_of_ne (not_lt.mp hlt) hν⟩
  have hsub : incidentPlaquettes (x_e, μ_e) ⊆ S.image mkCand := by
    intro p hp
    rw [incidentPlaquettes, Finset.mem_filter] at hp
    have hp_mem := hp.2
    rcases p with ⟨⟨z, α, γ⟩, hlt⟩
    have hαγ : α ≠ γ := ne_of_lt hlt
    simp only [plaquetteEdgeSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp_mem
    have hunshift (ρ : Fin 4) : Function.update (shiftSite z ρ) ρ ((shiftSite z ρ) ρ - 1) = z := by
      ext τ
      by_cases hτ : τ = ρ
      · subst hτ; simp [shiftSite]
      · simp [shiftSite, Function.update_of_ne hτ]
    rcases hp_mem with ⟨hx, hμ⟩ | ⟨hx, hμ⟩ | ⟨hx, hμ⟩ | ⟨hx, hμ⟩
    · subst hx; subst hμ
      refine Finset.mem_image.mpr ⟨⟨⟨γ, hαγ.symm⟩, false⟩, Finset.mem_univ _, ?_⟩
      simp [mkCand, hlt]
    · subst hx; subst hμ
      refine Finset.mem_image.mpr ⟨⟨⟨α, hαγ⟩, true⟩, Finset.mem_univ _, ?_⟩
      have hnot : ¬ μ_e < α := not_lt.mpr hlt.le
      simp [mkCand, hnot, hunshift]
    · subst hx; subst hμ
      refine Finset.mem_image.mpr ⟨⟨⟨γ, hαγ.symm⟩, true⟩, Finset.mem_univ _, ?_⟩
      simp [mkCand, hlt, hunshift]
    · subst hx; subst hμ
      refine Finset.mem_image.mpr ⟨⟨⟨α, hαγ⟩, false⟩, Finset.mem_univ _, ?_⟩
      have hnot : ¬ μ_e < α := not_lt.mpr hlt.le
      simp [mkCand, hnot]
  exact (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans hS_card.le)

private theorem shiftSite_ne_self {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hge2 : ∀ μ, 2 ≤ L μ) (z : Site4D L) (ρ : Fin 4) :
    shiftSite z ρ ≠ z := by
  intro h
  have h1 := congrFun h ρ
  simp only [shiftSite, Function.update_self] at h1
  have h0 : (1 : ZMod (L ρ)) = 0 := by linear_combination h1
  have hv := congrArg ZMod.val h0
  have hlt : 1 < L ρ := lt_of_lt_of_le (by decide : 1 < 2) (hge2 ρ)
  rw [ZMod.val_one'' (ne_of_gt hlt), ZMod.val_zero] at hv
  omega

/-- Staple holonomy of an elementary plaquette `p` with respect to link `e`, oriented so that
`Re Tr(plaquetteHolonomy (update U e g) p) = Re Tr(g * stapleOfPlaquette U e p)`. -/
def stapleOfPlaquette {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) (e : Link4D L) (p : Plaquette4D L) : SUN N :=
  let z := p.1.1; let α := p.1.2.1; let γ := p.1.2.2
  if e = (z, α) then
    U (shiftSite z α, γ) * (U (shiftSite z γ, α))⁻¹ * (U (z, γ))⁻¹
  else if e = (shiftSite z α, γ) then
    (U (shiftSite z γ, α))⁻¹ * (U (z, γ))⁻¹ * U (z, α)
  else if e = (shiftSite z γ, α) then
    (U (shiftSite z α, γ))⁻¹ * (U (z, α))⁻¹ * U (z, γ)
  else
    U (shiftSite z γ, α) * (U (shiftSite z α, γ))⁻¹ * (U (z, α))⁻¹

theorem trace_re_plaquetteHolonomy_update {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hge2 : ∀ μ, 2 ≤ L μ) (U : GaugeConfig N L) (e : Link4D L) (g : SUN N)
    {p : Plaquette4D L} (hp : p ∈ incidentPlaquettes e) :
    (plaquetteHolonomy (Function.update U e g) p).1.trace.re =
      (g.1 * (stapleOfPlaquette U e p).1).trace.re := by
  rw [incidentPlaquettes, Finset.mem_filter] at hp
  have hp_mem := hp.2
  rcases p with ⟨⟨z, α, γ⟩, hlt⟩
  have hαγ : α ≠ γ := ne_of_lt hlt
  have hsh_α : shiftSite z α ≠ z := shiftSite_ne_self hge2 z α
  have hsh_γ : shiftSite z γ ≠ z := shiftSite_ne_self hge2 z γ
  have h12 : ((z, α) : Link4D L) ≠ (shiftSite z α, γ) := fun h => hαγ (Prod.mk.inj h).2
  have h13 : ((z, α) : Link4D L) ≠ (shiftSite z γ, α) := fun h => hsh_γ (Prod.mk.inj h).1.symm
  have h14 : ((z, α) : Link4D L) ≠ (z, γ) := fun h => hαγ (Prod.mk.inj h).2
  have h23 : ((shiftSite z α, γ) : Link4D L) ≠ (shiftSite z γ, α) :=
    fun h => hαγ.symm (Prod.mk.inj h).2
  have h24 : ((shiftSite z α, γ) : Link4D L) ≠ (z, γ) := fun h => hsh_α (Prod.mk.inj h).1
  have h34 : ((shiftSite z γ, α) : Link4D L) ≠ (z, γ) := fun h => hαγ (Prod.mk.inj h).2
  have htr_star (M : Matrix (Fin N) (Fin N) ℂ) : (star M).trace.re = M.trace.re := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.star_apply, Complex.star_def,
      Complex.re_sum, Complex.conj_re]
  simp only [plaquetteEdgeSet, Finset.mem_insert, Finset.mem_singleton] at hp_mem
  rcases hp_mem with rfl | rfl | rfl | rfl
  · unfold plaquetteHolonomy stapleOfPlaquette
    dsimp only
    simp only [↓reduceIte]
    rw [Function.update_self,
      Function.update_of_ne h12.symm, Function.update_of_ne h13.symm,
      Function.update_of_ne h14.symm]
    change (g.1 * (U (shiftSite z α, γ)).1 * ((U (shiftSite z γ, α))⁻¹).1 *
        ((U (z, γ))⁻¹).1).trace.re =
      (g.1 * ((U (shiftSite z α, γ)).1 * ((U (shiftSite z γ, α))⁻¹).1 *
        ((U (z, γ))⁻¹).1)).trace.re
    simp only [Matrix.mul_assoc]
  · unfold plaquetteHolonomy stapleOfPlaquette
    dsimp only
    simp only [h12.symm, ↓reduceIte]
    rw [Function.update_of_ne h12, Function.update_self,
      Function.update_of_ne h23.symm, Function.update_of_ne h24.symm]
    change ((U (z, α)).1 * g.1 * ((U (shiftSite z γ, α))⁻¹).1 * ((U (z, γ))⁻¹).1).trace.re =
      (g.1 * (((U (shiftSite z γ, α))⁻¹).1 * ((U (z, γ))⁻¹).1 * (U (z, α)).1)).trace.re
    have htr : ((U (z, α)).1 * (g.1 * (((U (shiftSite z γ, α))⁻¹).1 * ((U (z, γ))⁻¹).1))).trace =
        (g.1 * (((U (shiftSite z γ, α))⁻¹).1 * ((U (z, γ))⁻¹).1) * (U (z, α)).1).trace :=
      Matrix.trace_mul_comm (U (z, α)).1 _
    simpa only [Matrix.mul_assoc] using congrArg Complex.re htr
  · unfold plaquetteHolonomy stapleOfPlaquette
    dsimp only
    simp only [h13.symm, h23.symm, ↓reduceIte]
    rw [Function.update_of_ne h13, Function.update_of_ne h23,
      Function.update_self, Function.update_of_ne h34.symm]
    rw [← htr_star ((U (z, α) * U (shiftSite z α, γ) * g⁻¹ * (U (z, γ))⁻¹).1)]
    change (star ((U (z, α)).1 * (U (shiftSite z α, γ)).1 * (star g.1) *
        (star (U (z, γ)).1))).trace.re =
      (g.1 * ((star (U (shiftSite z α, γ)).1) * (star (U (z, α)).1) * (U (z, γ)).1)).trace.re
    simp only [star_mul, star_star]
    have htr : ((U (z, γ)).1 * (g.1 * (star (U (shiftSite z α, γ)).1 *
          star (U (z, α)).1))).trace =
        (g.1 * (star (U (shiftSite z α, γ)).1 * star (U (z, α)).1) * (U (z, γ)).1).trace :=
      Matrix.trace_mul_comm (U (z, γ)).1 _
    simpa only [Matrix.mul_assoc] using congrArg Complex.re htr
  · unfold plaquetteHolonomy stapleOfPlaquette
    dsimp only
    simp only [h14.symm, h24.symm, h34.symm, ↓reduceIte]
    rw [Function.update_of_ne h14, Function.update_of_ne h24,
      Function.update_of_ne h34, Function.update_self]
    rw [← htr_star ((U (z, α) * U (shiftSite z α, γ) * (U (shiftSite z γ, α))⁻¹ * g⁻¹).1)]
    change (star ((U (z, α)).1 * (U (shiftSite z α, γ)).1 * (star (U (shiftSite z γ, α)).1) *
        (star g.1))).trace.re =
      (g.1 * ((U (shiftSite z γ, α)).1 * (star (U (shiftSite z α, γ)).1) *
        (star (U (z, α)).1))).trace.re
    simp only [star_mul, star_star, Matrix.mul_assoc]

/-- Normalized quaternion real part `½ Re Tr(g)` on `SUN 2`. -/
noncomputable def su2HalfReTr (g : SUN 2) : ℝ :=
  g.1.trace.re / 2

theorem continuous_su2HalfReTr : Continuous su2HalfReTr := by
  unfold su2HalfReTr
  have hentry (i : Fin 2) : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℂ => M i i) := by
    change Continuous (fun M : Fin 2 → Fin 2 → ℂ => M i i)
    exact (continuous_apply i).comp (continuous_apply i)
  have htr : Continuous (fun g : SUN 2 => g.1.trace.re) := by
    have hsum : (fun g : SUN 2 => g.1.trace.re) = fun g => (g.1 0 0).re + (g.1 1 1).re := by
      funext g; simp [Matrix.trace, Fin.sum_univ_two]
    rw [hsum]
    exact (Complex.continuous_re.comp ((hentry 0).comp continuous_subtype_val)).add
      (Complex.continuous_re.comp ((hentry 1).comp continuous_subtype_val))
  exact htr.div_const 2

/-- Axial `SU(2)` von Mises–Fisher expectation of an exit profile `ψ : ℝ → ℝ` at concentration `K`. -/
noncomputable def su2AxialExit (K : ℝ) (ψ : ℝ → ℝ) : ℝ :=
  (∫ h : SUN 2, Real.exp (K * su2HalfReTr h) * ψ (su2HalfReTr h) ∂(sunHaar 2)) /
    (∫ h : SUN 2, Real.exp (K * su2HalfReTr h) ∂(sunHaar 2))

private theorem su2AxialDenom_pos (K : ℝ) :
    0 < ∫ h : SUN 2, Real.exp (K * su2HalfReTr h) ∂(sunHaar 2) := by
  have hcont : Continuous (fun h : SUN 2 => Real.exp (K * su2HalfReTr h)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_su2HalfReTr)
  have hint : Integrable (fun h : SUN 2 => Real.exp (K * su2HalfReTr h)) (sunHaar 2) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨h₀, -, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty hcont.continuousOn
  have hle := integral_mono (integrable_const (Real.exp (K * su2HalfReTr h₀))) hint
    (fun h => hmin (mem_univ h))
  simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul,
    one_mul] at hle
  exact lt_of_lt_of_le (Real.exp_pos _) hle

/-- **Chebyshev Monotonicity of Axial `SU(2)` Exit Expectation in Concentration `K`**:
For any continuous antitone exit profile `ψ : ℝ → ℝ` (`Antitone ψ`) and `K₁ ≤ K₂`,
`su2AxialExit K₂ ψ ≤ su2AxialExit K₁ ψ`. -/
theorem su2AxialExit_antitone {K₁ K₂ : ℝ} (hK : K₁ ≤ K₂)
    {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ_anti : Antitone ψ) :
    su2AxialExit K₂ ψ ≤ su2AxialExit K₁ ψ := by
  unfold su2AxialExit
  have hd1 : 0 < ∫ h : SUN 2, Real.exp (K₁ * su2HalfReTr h) ∂(sunHaar 2) := su2AxialDenom_pos K₁
  have hd2 : 0 < ∫ h : SUN 2, Real.exp (K₂ * su2HalfReTr h) ∂(sunHaar 2) := su2AxialDenom_pos K₂
  rw [div_le_div_iff₀ hd2 hd1]
  let e1 : SUN 2 → ℝ := fun x => Real.exp (K₁ * su2HalfReTr x)
  let e2 : SUN 2 → ℝ := fun x => Real.exp (K₂ * su2HalfReTr x)
  let p : SUN 2 → ℝ := fun x => ψ (su2HalfReTr x)
  have he1_c : Continuous e1 := Real.continuous_exp.comp (continuous_const.mul continuous_su2HalfReTr)
  have he2_c : Continuous e2 := Real.continuous_exp.comp (continuous_const.mul continuous_su2HalfReTr)
  have hp_c : Continuous p := hψ_cont.comp continuous_su2HalfReTr
  have hi_e1 : Integrable e1 (sunHaar 2) :=
    he1_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi_e2 : Integrable e2 (sunHaar 2) :=
    he2_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi_e1p : Integrable (fun x => e1 x * p x) (sunHaar 2) :=
    (he1_c.mul hp_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi_e2p : Integrable (fun x => e2 x * p x) (sunHaar 2) :=
    (he2_c.mul hp_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpoint : ∀ x y : SUN 2,
      e2 x * p x * e1 y + e2 y * p y * e1 x ≤ e1 x * p x * e2 y + e1 y * p y * e2 x := by
    intro x y
    have hdiff : (e2 x * p x * e1 y + e2 y * p y * e1 x) -
        (e1 x * p x * e2 y + e1 y * p y * e2 x) =
        e1 x * e1 y * ((p x - p y) *
          (Real.exp ((K₂ - K₁) * su2HalfReTr x) - Real.exp ((K₂ - K₁) * su2HalfReTr y))) := by
      have hx_split : e2 x = e1 x * Real.exp ((K₂ - K₁) * su2HalfReTr x) := by
        dsimp only [e1, e2]; rw [← Real.exp_add]; congr 1; ring
      have hy_split : e2 y = e1 y * Real.exp ((K₂ - K₁) * su2HalfReTr y) := by
        dsimp only [e1, e2]; rw [← Real.exp_add]; congr 1; ring
      rw [hx_split, hy_split]; ring
    have hprod_nonpos : (p x - p y) *
        (Real.exp ((K₂ - K₁) * su2HalfReTr x) - Real.exp ((K₂ - K₁) * su2HalfReTr y)) ≤ 0 := by
      rcases le_total (su2HalfReTr x) (su2HalfReTr y) with hxy | hyx
      · have hp_ge : 0 ≤ p x - p y := sub_nonneg.mpr (hψ_anti hxy)
        have he_le : Real.exp ((K₂ - K₁) * su2HalfReTr x) -
            Real.exp ((K₂ - K₁) * su2HalfReTr y) ≤ 0 :=
          sub_nonpos.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy (sub_nonneg.mpr hK)))
        exact mul_nonpos_of_nonneg_of_nonpos hp_ge he_le
      · have hp_le : p x - p y ≤ 0 := sub_nonpos.mpr (hψ_anti hyx)
        have he_ge : 0 ≤ Real.exp ((K₂ - K₁) * su2HalfReTr x) -
            Real.exp ((K₂ - K₁) * su2HalfReTr y) :=
          sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hyx (sub_nonneg.mpr hK)))
        exact mul_nonpos_of_nonpos_of_nonneg hp_le he_ge
    have he1_nn : 0 ≤ e1 x * e1 y := mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
    linarith [mul_nonpos_of_nonneg_of_nonpos he1_nn hprod_nonpos]
  have hint_y : ∀ x : SUN 2,
      (e2 x * p x) * (∫ y, e1 y ∂(sunHaar 2)) + (∫ y, e2 y * p y ∂(sunHaar 2)) * (e1 x) ≤
        (e1 x * p x) * (∫ y, e2 y ∂(sunHaar 2)) + (∫ y, e1 y * p y ∂(sunHaar 2)) * (e2 x) := by
    intro x
    have hL : (e2 x * p x) * (∫ y, e1 y ∂(sunHaar 2)) + (∫ y, e2 y * p y ∂(sunHaar 2)) * (e1 x) =
        ∫ y, (e2 x * p x * e1 y + e2 y * p y * e1 x) ∂(sunHaar 2) := by
      rw [integral_add (hi_e1.const_mul _) (hi_e2p.mul_const _),
        integral_const_mul, integral_mul_const]
    have hR : (e1 x * p x) * (∫ y, e2 y ∂(sunHaar 2)) + (∫ y, e1 y * p y ∂(sunHaar 2)) * (e2 x) =
        ∫ y, (e1 x * p x * e2 y + e1 y * p y * e2 x) ∂(sunHaar 2) := by
      rw [integral_add (hi_e2.const_mul _) (hi_e1p.mul_const _),
        integral_const_mul, integral_mul_const]
    rw [hL, hR]
    exact integral_mono ((hi_e1.const_mul _).add (hi_e2p.mul_const _))
      ((hi_e2.const_mul _).add (hi_e1p.mul_const _)) (hpoint x)
  have hi_LHS : Integrable (fun x : SUN 2 =>
      (e2 x * p x) * (∫ y, e1 y ∂(sunHaar 2)) +
        (∫ y, e2 y * p y ∂(sunHaar 2)) * (e1 x)) (sunHaar 2) :=
    Integrable.add (hi_e2p.mul_const _) (hi_e1.const_mul _)
  have hi_RHS : Integrable (fun x : SUN 2 =>
      (e1 x * p x) * (∫ y, e2 y ∂(sunHaar 2)) +
        (∫ y, e1 y * p y ∂(sunHaar 2)) * (e2 x)) (sunHaar 2) :=
    Integrable.add (hi_e1p.mul_const _) (hi_e2.const_mul _)
  have hint_xy := integral_mono hi_LHS hi_RHS hint_y
  rw [integral_add (hi_e2p.mul_const _) (hi_e1.const_mul _),
    integral_add (hi_e1p.mul_const _) (hi_e2.const_mul _),
    integral_mul_const, integral_const_mul, integral_mul_const, integral_const_mul] at hint_xy
  linarith

/-- Axial `SU(2)` von Mises–Fisher indicator cap-exit probability `P_K(½ Re Tr(h) ≤ c)`. -/
noncomputable def su2AxialCapTail (K c : ℝ) : ℝ :=
  (∫ h in {h : SUN 2 | su2HalfReTr h ≤ c}, Real.exp (K * su2HalfReTr h) ∂(sunHaar 2)) /
    (∫ h : SUN 2, Real.exp (K * su2HalfReTr h) ∂(sunHaar 2))

/-- **Hardy–Littlewood Optimal-Center Rearrangement & Concentration Monotonicity on `SU(2)`**:
For any `0 ≤ K₁ ≤ K₂`, threshold `c : ℝ`, mode orientation `V : SUN 2`, and **arbitrary** center
`Q : SUN 2`, the `K₁`-concentrated cap-exit probability around `Q` is bounded below by the axial
`K₂`-concentrated cap-exit probability `su2AxialCapTail K₂ c`. -/
theorem su2CapTail_ge_axialCapTail {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK : K₁ ≤ K₂)
    (c : ℝ) (V Q : SUN 2) :
    su2AxialCapTail K₂ c ≤
      (∫ g in {g : SUN 2 | su2HalfReTr (g * Q⁻¹) ≤ c},
          Real.exp (K₁ * su2HalfReTr (g * V⁻¹)) ∂(sunHaar 2)) /
        (∫ g : SUN 2, Real.exp (K₁ * su2HalfReTr (g * V⁻¹)) ∂(sunHaar 2)) := by
  -- Step 1: Right-translate `h = g * V⁻¹` (`g * Q⁻¹ = h * (V * Q⁻¹)`).
  let W : SUN 2 := Q * V⁻¹
  have hden_eq : (∫ g : SUN 2, Real.exp (K₁ * su2HalfReTr (g * V⁻¹)) ∂(sunHaar 2)) =
      ∫ h : SUN 2, Real.exp (K₁ * su2HalfReTr h) ∂(sunHaar 2) :=
    integral_mul_right_eq_self (fun h : SUN 2 => Real.exp (K₁ * su2HalfReTr h)) V⁻¹
  let E_W : Set (SUN 2) := {h : SUN 2 | su2HalfReTr (h * W⁻¹) ≤ c}
  let E_1 : Set (SUN 2) := {h : SUN 2 | su2HalfReTr h ≤ c}
  have hm_E1 : MeasurableSet E_1 := measurableSet_le continuous_su2HalfReTr.measurable measurable_const
  have hm_EW : MeasurableSet E_W :=
    measurableSet_le (continuous_su2HalfReTr.comp (continuous_mul_const W⁻¹)).measurable
      measurable_const
  have hnum_eq : (∫ g in {g : SUN 2 | su2HalfReTr (g * Q⁻¹) ≤ c},
        Real.exp (K₁ * su2HalfReTr (g * V⁻¹)) ∂(sunHaar 2)) =
      ∫ h in E_W, Real.exp (K₁ * su2HalfReTr h) ∂(sunHaar 2) := by
    have hset : {g : SUN 2 | su2HalfReTr (g * Q⁻¹) ≤ c} = (fun g : SUN 2 => g * V⁻¹) ⁻¹' E_W := by
      ext g
      have hmul : g * V⁻¹ * W⁻¹ = g * Q⁻¹ := by
        dsimp only [W]
        rw [_root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
      change su2HalfReTr (g * Q⁻¹) ≤ c ↔ su2HalfReTr (g * V⁻¹ * W⁻¹) ≤ c
      rw [hmul]
    rw [hset, ← integral_indicator (hm_EW.preimage (measurable_mul_const V⁻¹)),
      ← integral_indicator hm_EW]
    have hind_comp : ((fun g : SUN 2 => g * V⁻¹) ⁻¹' E_W).indicator
        (fun g : SUN 2 => Real.exp (K₁ * su2HalfReTr (g * V⁻¹))) =
        fun g : SUN 2 => (E_W.indicator fun h : SUN 2 => Real.exp (K₁ * su2HalfReTr h)) (g * V⁻¹) := by
      funext g; by_cases hg : g * V⁻¹ ∈ E_W <;> simp [Set.indicator, hg]
    rw [hind_comp]
    exact integral_mul_right_eq_self
      (E_W.indicator fun h : SUN 2 => Real.exp (K₁ * su2HalfReTr h)) V⁻¹
  rw [hden_eq, hnum_eq]
  -- Step 2: Rearrangement `∫_{E_1} exp(K₁ f) ≤ ∫_{E_W} exp(K₁ f)` via equal Haar measure.
  have hmeas_eq : (sunHaar 2) E_W = (sunHaar 2) E_1 := by
    change (sunHaar 2) ((fun h : SUN 2 => h * W⁻¹) ⁻¹' E_1) = (sunHaar 2) E_1
    exact measure_preimage_mul_right (sunHaar 2) W⁻¹ E_1
  have hcont_f : Continuous (fun h : SUN 2 => Real.exp (K₁ * su2HalfReTr h)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_su2HalfReTr)
  have hint_f : Integrable (fun h : SUN 2 => Real.exp (K₁ * su2HalfReTr h)) (sunHaar 2) :=
    hcont_f.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hrearr : (∫ h in E_1, Real.exp (K₁ * su2HalfReTr h) ∂(sunHaar 2)) ≤
      ∫ h in E_W, Real.exp (K₁ * su2HalfReTr h) ∂(sunHaar 2) := by
    have hpt : ∀ h : SUN 2,
        E_1.indicator (fun x => Real.exp (K₁ * su2HalfReTr x)) h -
          E_W.indicator (fun x => Real.exp (K₁ * su2HalfReTr x)) h ≤
        Real.exp (K₁ * c) *
          (E_1.indicator (fun _ => (1 : ℝ)) h - E_W.indicator (fun _ => (1 : ℝ)) h) := by
      intro h
      by_cases h1 : h ∈ E_1 <;> by_cases hW : h ∈ E_W
      · simp [h1, hW]
      · simp only [Set.indicator_of_mem h1, Set.indicator_of_notMem hW, sub_zero, mul_one]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h1 hK₁)
      · simp only [Set.indicator_of_notMem h1, Set.indicator_of_mem hW, zero_sub, mul_neg, mul_one,
          neg_le_neg_iff]
        have hgt : c < su2HalfReTr h := not_le.mp h1
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hgt.le hK₁)
      · simp [h1, hW]
    have hi1 : Integrable (E_1.indicator fun x : SUN 2 => Real.exp (K₁ * su2HalfReTr x)) (sunHaar 2) :=
      hint_f.indicator hm_E1
    have hiW : Integrable (E_W.indicator fun x : SUN 2 => Real.exp (K₁ * su2HalfReTr x)) (sunHaar 2) :=
      hint_f.indicator hm_EW
    have hc1 : Integrable (E_1.indicator fun _ : SUN 2 => (1 : ℝ)) (sunHaar 2) :=
      (integrable_const 1).indicator hm_E1
    have hcW : Integrable (E_W.indicator fun _ : SUN 2 => (1 : ℝ)) (sunHaar 2) :=
      (integrable_const 1).indicator hm_EW
    have hint_diff := integral_mono (hi1.sub hiW) ((hc1.sub hcW).const_mul _) hpt
    simp only [Pi.sub_apply] at hint_diff
    rw [integral_sub hi1 hiW, integral_const_mul, integral_sub hc1 hcW,
      integral_indicator hm_E1, integral_indicator hm_EW,
      integral_indicator hm_E1, integral_indicator hm_EW] at hint_diff
    simp only [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul, mul_one,
      hmeas_eq, sub_self, mul_zero] at hint_diff
    linarith
  -- Step 3: Monotonicity in concentration `K₁ ≤ K₂` at `E_1`.
  have hmono_K : su2AxialCapTail K₂ c ≤ su2AxialCapTail K₁ c := by
    unfold su2AxialCapTail
    have hd1 := su2AxialDenom_pos K₁
    have hd2 := su2AxialDenom_pos K₂
    rw [div_le_div_iff₀ hd2 hd1]
    let EC : Set (SUN 2) := E_1ᶜ
    have hm_EC : MeasurableSet EC := hm_E1.compl
    have hi_exp (K : ℝ) : Integrable (fun h : SUN 2 => Real.exp (K * su2HalfReTr h)) (sunHaar 2) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_su2HalfReTr)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi_shift (K : ℝ) :
        Integrable (fun h : SUN 2 => Real.exp (K * (su2HalfReTr h - c))) (sunHaar 2) :=
      (Real.continuous_exp.comp (continuous_const.mul
        (continuous_su2HalfReTr.sub continuous_const))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsplit (K : ℝ) :
        (∫ h : SUN 2, Real.exp (K * su2HalfReTr h) ∂(sunHaar 2)) =
          (∫ h in E_1, Real.exp (K * su2HalfReTr h) ∂(sunHaar 2)) +
            (∫ h in EC, Real.exp (K * su2HalfReTr h) ∂(sunHaar 2)) :=
      (integral_add_compl hm_E1 (hi_exp K)).symm
    have hscale (K : ℝ) (S : Set (SUN 2)) :
        Real.exp (-K * c) * (∫ h in S, Real.exp (K * su2HalfReTr h) ∂(sunHaar 2)) =
          ∫ h in S, Real.exp (K * (su2HalfReTr h - c)) ∂(sunHaar 2) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
      dsimp only
      rw [← Real.exp_add]; congr 1; ring
    let A₁ := ∫ h in E_1, Real.exp (K₁ * (su2HalfReTr h - c)) ∂(sunHaar 2)
    let B₁ := ∫ h in EC, Real.exp (K₁ * (su2HalfReTr h - c)) ∂(sunHaar 2)
    let A₂ := ∫ h in E_1, Real.exp (K₂ * (su2HalfReTr h - c)) ∂(sunHaar 2)
    let B₂ := ∫ h in EC, Real.exp (K₂ * (su2HalfReTr h - c)) ∂(sunHaar 2)
    have hA_ge : A₂ ≤ A₁ := by
      refine setIntegral_mono_on (hi_shift K₂).integrableOn (hi_shift K₁).integrableOn hm_E1 ?_
      intro h hh
      have hle : su2HalfReTr h - c ≤ 0 := sub_nonpos.mpr hh
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hK hle)
    have hB_le : B₁ ≤ B₂ := by
      refine setIntegral_mono_on (hi_shift K₁).integrableOn (hi_shift K₂).integrableOn hm_EC ?_
      intro h hh
      have hh' : ¬ su2HalfReTr h ≤ c := hh
      have hgt : 0 ≤ su2HalfReTr h - c := sub_nonneg.mpr (not_le.mp hh').le
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hK hgt)
    have hA₂_nn : 0 ≤ A₂ := setIntegral_nonneg hm_E1 fun _ _ => Real.exp_nonneg _
    have hB₁_nn : 0 ≤ B₁ := setIntegral_nonneg hm_EC fun _ _ => Real.exp_nonneg _
    have hcross : A₂ * (A₁ + B₁) ≤ A₁ * (A₂ + B₂) := by nlinarith
    have he_pos : 0 < Real.exp (-K₂ * c) * Real.exp (-K₁ * c) :=
      mul_pos (Real.exp_pos _) (Real.exp_pos _)
    rw [hsplit K₁, hsplit K₂]
    have hrew : Real.exp (-K₂ * c) * Real.exp (-K₁ * c) *
        ((∫ h in E_1, Real.exp (K₂ * su2HalfReTr h) ∂(sunHaar 2)) *
          ((∫ h in E_1, Real.exp (K₁ * su2HalfReTr h) ∂(sunHaar 2)) +
            (∫ h in EC, Real.exp (K₁ * su2HalfReTr h) ∂(sunHaar 2)))) =
        A₂ * (A₁ + B₁) := by
      dsimp only [A₁, B₁, A₂]
      rw [← hscale K₂ E_1, ← hscale K₁ E_1, ← hscale K₁ EC]
      ring
    have hrew2 : Real.exp (-K₂ * c) * Real.exp (-K₁ * c) *
        ((∫ h in E_1, Real.exp (K₁ * su2HalfReTr h) ∂(sunHaar 2)) *
          ((∫ h in E_1, Real.exp (K₂ * su2HalfReTr h) ∂(sunHaar 2)) +
            (∫ h in EC, Real.exp (K₂ * su2HalfReTr h) ∂(sunHaar 2)))) =
        A₁ * (A₂ + B₂) := by
      dsimp only [A₁, A₂, B₂]
      rw [← hscale K₁ E_1, ← hscale K₂ E_1, ← hscale K₂ EC]
      ring
    exact le_of_mul_le_mul_left (by linarith [hrew, hrew2, hcross]) he_pos
  have hd1_pos := su2AxialDenom_pos K₁
  have hstep2 : su2AxialCapTail K₁ c ≤
      (∫ h in E_W, Real.exp (K₁ * su2HalfReTr h) ∂(sunHaar 2)) /
        (∫ h : SUN 2, Real.exp (K₁ * su2HalfReTr h) ∂(sunHaar 2)) :=
    div_le_div_of_nonneg_right hrearr hd1_pos.le
  exact hmono_K.trans hstep2

theorem abs_su2HalfReTr_le_one (g : SUN 2) :
    |su2HalfReTr g| ≤ 1 := by
  unfold su2HalfReTr
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h := abs_re_trace_le_dim_of_mem_unitaryGroup
    ((Matrix.mem_specialUnitaryGroup_iff.mp g.2).1)
  norm_num at h
  linarith

private theorem step_approx_antitone {ψ : ℝ → ℝ} (hanti : Antitone ψ)
    {h ε : ℝ} (hh : 0 ≤ h) (hε : 0 ≤ ε) :
    ∀ (m : ℕ),
      (∀ k < m, ψ (-1 + (k : ℝ) * h) - ψ (-1 + ((k + 1 : ℕ) : ℝ) * h) ≤ ε) →
      ∀ u : ℝ, -1 ≤ u → u ≤ -1 + (m : ℝ) * h →
        let c : ℕ → ℝ := fun k => -1 + (k : ℝ) * h
        let s_lo := ψ (c m) + ∑ k ∈ Finset.range m,
          (ψ (c k) - ψ (c (k + 1))) * (if u ≤ c k then (1 : ℝ) else 0)
        let s_hi := ψ (c m) + ∑ k ∈ Finset.range m,
          (ψ (c k) - ψ (c (k + 1))) * (if u ≤ c (k + 1) then (1 : ℝ) else 0)
        s_lo ≤ ψ u ∧ ψ u ≤ s_hi ∧ s_hi - s_lo ≤ ε := by
  intro m
  induction m with
  | zero =>
    intro _ u hu1 hu2
    have hu : u = -1 := by simp at hu2; linarith
    subst hu
    simp [hε]
  | succ m ih =>
    intro hstep u hu1 hu2
    let c : ℕ → ℝ := fun k => -1 + (k : ℝ) * h
    have hc_mono : ∀ a b : ℕ, a ≤ b → c a ≤ c b := by
      intro a b hab
      dsimp only [c]
      have hab' : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
      nlinarith
    by_cases hum : u ≤ c m
    · have hum1 : u ≤ c (m + 1) := hum.trans (hc_mono m (m + 1) (Nat.le_succ m))
      have hih := ih (fun k hk => hstep k (Nat.lt_succ_of_lt hk)) u hu1 hum
      dsimp only [c] at hih hum hum1 ⊢
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [hum, hum1, ↓reduceIte]
      refine ⟨?_, ?_, ?_⟩ <;> linarith [hih.1, hih.2.1, hih.2.2]
    · have hgt : c m < u := lt_of_not_ge hum
      have hlo_zero : ∑ k ∈ Finset.range (m + 1),
          (ψ (c k) - ψ (c (k + 1))) * (if u ≤ c k then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hck : c k ≤ c m := hc_mono k m (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
        have hnu : ¬ u ≤ c k := not_le.mpr (lt_of_le_of_lt hck hgt)
        simp [hnu]
      have hhi_eval : ∑ k ∈ Finset.range (m + 1),
          (ψ (c k) - ψ (c (k + 1))) * (if u ≤ c (k + 1) then (1 : ℝ) else 0) =
          ψ (c m) - ψ (c (m + 1)) := by
        rw [Finset.sum_range_succ]
        have hprev : ∑ k ∈ Finset.range m,
            (ψ (c k) - ψ (c (k + 1))) * (if u ≤ c (k + 1) then (1 : ℝ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hck1 : c (k + 1) ≤ c m := hc_mono (k + 1) m (Finset.mem_range.mp hk)
          have hnu : ¬ u ≤ c (k + 1) := not_le.mpr (lt_of_le_of_lt hck1 hgt)
          simp [hnu]
        have hu2' : u ≤ c (m + 1) := hu2
        rw [hprev, zero_add]
        simp only [hu2', ↓reduceIte, mul_one]
      dsimp only [c] at hlo_zero hhi_eval hgt hu2 ⊢
      rw [hlo_zero, hhi_eval]
      have h1 : ψ (-1 + ((m + 1 : ℕ) : ℝ) * h) ≤ ψ u := hanti hu2
      have h2 : ψ u ≤ ψ (-1 + (m : ℝ) * h) := hanti hgt.le
      have h3 : ψ (-1 + (m : ℝ) * h) - ψ (-1 + ((m + 1 : ℕ) : ℝ) * h) ≤ ε :=
        hstep m (Nat.lt_succ_self m)
      refine ⟨by linarith, by linarith, by linarith⟩

/-- **Smooth Optimal-Center Rearrangement & Concentration Monotonicity on `SU(2)`**:
For any `0 ≤ K₁ ≤ K₂`, any continuous antitone exit profile `ψ : ℝ → ℝ`, and arbitrary matrices
`V Q : SUN 2`,
`su2AxialExit K₂ ψ ≤ (∫ g, exp(K₁ * ½ Re Tr(g V⁻¹)) * ψ(½ Re Tr(g Q⁻¹))) / (∫ g, exp(K₁ * ½ Re Tr(g V⁻¹)))`. -/
theorem su2Exit_ge_su2AxialExit {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK : K₁ ≤ K₂)
    {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ_anti : Antitone ψ) (V Q : SUN 2) :
    su2AxialExit K₂ ψ ≤
      (∫ g : SUN 2, Real.exp (K₁ * su2HalfReTr (g * V⁻¹)) *
          ψ (su2HalfReTr (g * Q⁻¹)) ∂(sunHaar 2)) /
        (∫ g : SUN 2, Real.exp (K₁ * su2HalfReTr (g * V⁻¹)) ∂(sunHaar 2)) := by
  have hmono := su2AxialExit_antitone hK hψ_cont hψ_anti
  let W : SUN 2 := Q * V⁻¹
  have hden_eq : (∫ g : SUN 2, Real.exp (K₁ * su2HalfReTr (g * V⁻¹)) ∂(sunHaar 2)) =
      ∫ h : SUN 2, Real.exp (K₁ * su2HalfReTr h) ∂(sunHaar 2) :=
    integral_mul_right_eq_self (fun h : SUN 2 => Real.exp (K₁ * su2HalfReTr h)) V⁻¹
  have hnum_eq : (∫ g : SUN 2, Real.exp (K₁ * su2HalfReTr (g * V⁻¹)) *
        ψ (su2HalfReTr (g * Q⁻¹)) ∂(sunHaar 2)) =
      ∫ h : SUN 2, Real.exp (K₁ * su2HalfReTr h) *
        ψ (su2HalfReTr (h * W⁻¹)) ∂(sunHaar 2) := by
    have hrew : (fun g : SUN 2 => Real.exp (K₁ * su2HalfReTr (g * V⁻¹)) *
          ψ (su2HalfReTr (g * Q⁻¹))) =
        fun g : SUN 2 => (fun h : SUN 2 => Real.exp (K₁ * su2HalfReTr h) *
          ψ (su2HalfReTr (h * W⁻¹))) (g * V⁻¹) := by
      funext g
      have hmul : g * V⁻¹ * W⁻¹ = g * Q⁻¹ := by
        dsimp only [W]
        rw [_root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
      dsimp only
      rw [hmul]
    rw [hrew]
    exact integral_mul_right_eq_self
      (fun h : SUN 2 => Real.exp (K₁ * su2HalfReTr h) * ψ (su2HalfReTr (h * W⁻¹))) V⁻¹
  rw [hden_eq, hnum_eq]
  refine hmono.trans ?_
  unfold su2AxialExit
  have hd_pos := su2AxialDenom_pos K₁
  refine div_le_div_of_nonneg_right ?_ hd_pos.le
  -- Prove `∫ exp(K₁ f h) * ψ(f h) ≤ ∫ exp(K₁ f h) * ψ(f(h W⁻¹))` within arbitrary `ε' > 0`.
  refine le_of_forall_pos_le_add fun ε' hε' => ?_
  set D := ∫ h : SUN 2, Real.exp (K₁ * su2HalfReTr h) ∂(sunHaar 2)
  set ε := ε' / D
  have hε_pos : 0 < ε := div_pos hε' hd_pos
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous
    (s := Set.Icc (-1 : ℝ) 1) hψ_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc ε hε_pos
  obtain ⟨n, hn_gt⟩ := exists_nat_gt (2 / δ)
  have hn_pos : 0 < n := by
    by_contra! hn0
    have h0 : n = 0 := Nat.le_zero.mp hn0
    subst h0
    simp at hn_gt
    linarith [div_pos (by norm_num : (0 : ℝ) < 2) hδ_pos]
  have hn_r_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  let hstep_sz : ℝ := 2 / (n : ℝ)
  have hh_nn : 0 ≤ hstep_sz := div_nonneg (by norm_num) hn_r_pos.le
  have hh_lt_δ : hstep_sz < δ := by
    dsimp only [hstep_sz]
    rw [div_lt_iff₀ hn_r_pos]
    have h1 := (div_lt_iff₀ hδ_pos).mp hn_gt
    linarith
  let c : ℕ → ℝ := fun k => -1 + (k : ℝ) * hstep_sz
  have hcn : c n = 1 := by
    dsimp only [c, hstep_sz]; field_simp [hn_r_pos.ne']; ring
  have hstep_eps : ∀ k < n, ψ (c k) - ψ (c (k + 1)) ≤ ε := by
    intro k hk
    have hck_mem : c k ∈ Set.Icc (-1 : ℝ) 1 := by
      refine ⟨?_, ?_⟩
      · have hknn : 0 ≤ (k : ℝ) * hstep_sz := mul_nonneg (Nat.cast_nonneg k) hh_nn
        dsimp only [c]; linarith
      · have hle : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk.le
        have : c k ≤ c n := by dsimp [c]; nlinarith
        linarith [hcn]
    have hck1_mem : c (k + 1) ∈ Set.Icc (-1 : ℝ) 1 := by
      refine ⟨?_, ?_⟩
      · have hknn : 0 ≤ ((k + 1 : ℕ) : ℝ) * hstep_sz := mul_nonneg (Nat.cast_nonneg _) hh_nn
        dsimp only [c]; linarith
      · have hle : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk
        have : c (k + 1) ≤ c n := by dsimp [c]; nlinarith
        linarith [hcn]
    have hdist : dist (c k) (c (k + 1)) < δ := by
      rw [Real.dist_eq]
      have hd_eq : c k - c (k + 1) = -hstep_sz := by dsimp [c]; push_cast; ring
      rw [hd_eq, abs_neg, abs_of_nonneg hh_nn]
      exact hh_lt_δ
    have hd_ψ := hδ (c k) hck_mem (c (k + 1)) hck1_mem hdist
    rw [Real.dist_eq] at hd_ψ
    exact (le_abs_self _).trans hd_ψ.le
  let ψ_lo : ℝ → ℝ := fun u => ψ (c n) + ∑ k ∈ Finset.range n,
    (ψ (c k) - ψ (c (k + 1))) * (if u ≤ c k then (1 : ℝ) else 0)
  have happrox : ∀ u : ℝ, -1 ≤ u → u ≤ 1 → ψ_lo u ≤ ψ u ∧ ψ u ≤ ψ_lo u + ε := by
    intro u hu1 hu2
    rw [← hcn] at hu2
    have h3 := step_approx_antitone hψ_anti hh_nn hε_pos.le n hstep_eps u hu1 hu2
    exact ⟨h3.1, by linarith [h3.2.1, h3.2.2]⟩
  have he_c : Continuous (fun h : SUN 2 => Real.exp (K₁ * su2HalfReTr h)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_su2HalfReTr)
  have hi_e : Integrable (fun h : SUN 2 => Real.exp (K₁ * su2HalfReTr h)) (sunHaar 2) :=
    he_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi_L : Integrable (fun h : SUN 2 =>
      Real.exp (K₁ * su2HalfReTr h) * ψ (su2HalfReTr h)) (sunHaar 2) :=
    (he_c.mul (hψ_cont.comp continuous_su2HalfReTr)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi_R : Integrable (fun h : SUN 2 =>
      Real.exp (K₁ * su2HalfReTr h) * ψ (su2HalfReTr (h * W⁻¹))) (sunHaar 2) :=
    (he_c.mul (hψ_cont.comp (continuous_su2HalfReTr.comp
      (continuous_mul_const W⁻¹)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hm_ind1 (k : ℕ) : MeasurableSet {h : SUN 2 | su2HalfReTr h ≤ c k} :=
    measurableSet_le continuous_su2HalfReTr.measurable measurable_const
  have hm_indW (k : ℕ) : MeasurableSet {h : SUN 2 | su2HalfReTr (h * W⁻¹) ≤ c k} :=
    measurableSet_le (continuous_su2HalfReTr.comp (continuous_mul_const W⁻¹)).measurable
      measurable_const
  have hi_lo1 : Integrable (fun h : SUN 2 =>
      Real.exp (K₁ * su2HalfReTr h) * ψ_lo (su2HalfReTr h)) (sunHaar 2) := by
    dsimp only [ψ_lo]
    simp_rw [mul_add, Finset.mul_sum]
    refine (hi_e.mul_const _).add (integrable_finsetSum _ fun k _ => ?_)
    have heq_ind : (fun h : SUN 2 => Real.exp (K₁ * su2HalfReTr h) *
          ((ψ (c k) - ψ (c (k + 1))) * if su2HalfReTr h ≤ c k then 1 else 0)) =
        fun h => (ψ (c k) - ψ (c (k + 1))) *
          ({x : SUN 2 | su2HalfReTr x ≤ c k}.indicator
            (fun x => Real.exp (K₁ * su2HalfReTr x)) h) := by
      funext h
      by_cases hh : su2HalfReTr h ≤ c k
      · simp [Set.indicator, hh]; ring
      · simp [Set.indicator, hh]
    rw [heq_ind]
    exact (hi_e.indicator (hm_ind1 k)).const_mul _
  have hi_loW : Integrable (fun h : SUN 2 =>
      Real.exp (K₁ * su2HalfReTr h) * ψ_lo (su2HalfReTr (h * W⁻¹))) (sunHaar 2) := by
    dsimp only [ψ_lo]
    simp_rw [mul_add, Finset.mul_sum]
    refine (hi_e.mul_const _).add (integrable_finsetSum _ fun k _ => ?_)
    have heq_ind : (fun h : SUN 2 => Real.exp (K₁ * su2HalfReTr h) *
          ((ψ (c k) - ψ (c (k + 1))) * if su2HalfReTr (h * W⁻¹) ≤ c k then 1 else 0)) =
        fun h => (ψ (c k) - ψ (c (k + 1))) *
          ({x : SUN 2 | su2HalfReTr (x * W⁻¹) ≤ c k}.indicator
            (fun x => Real.exp (K₁ * su2HalfReTr x)) h) := by
      funext h
      by_cases hh : su2HalfReTr (h * W⁻¹) ≤ c k
      · simp [Set.indicator, hh]; ring
      · simp [Set.indicator, hh]
    rw [heq_ind]
    exact (hi_e.indicator (hm_indW k)).const_mul _
  -- Step inequality on `ψ_lo`:
  have hlo_step : (∫ h : SUN 2, Real.exp (K₁ * su2HalfReTr h) * ψ_lo (su2HalfReTr h) ∂(sunHaar 2)) ≤
      ∫ h : SUN 2, Real.exp (K₁ * su2HalfReTr h) * ψ_lo (su2HalfReTr (h * W⁻¹)) ∂(sunHaar 2) := by
    have hsplit_int (f_arg : SUN 2 → ℝ)
        (hm_k : ∀ k, MeasurableSet {h : SUN 2 | f_arg h ≤ c k}) :
        (∫ h : SUN 2, Real.exp (K₁ * su2HalfReTr h) * ψ_lo (f_arg h) ∂(sunHaar 2)) =
          D * ψ (c n) + ∑ k ∈ Finset.range n, (ψ (c k) - ψ (c (k + 1))) *
            (∫ h in {x : SUN 2 | f_arg x ≤ c k}, Real.exp (K₁ * su2HalfReTr h) ∂(sunHaar 2)) := by
      dsimp only [ψ_lo]
      simp_rw [mul_add, Finset.mul_sum]
      have heq_fn : ∀ k, (fun h : SUN 2 => Real.exp (K₁ * su2HalfReTr h) *
            ((ψ (c k) - ψ (c (k + 1))) * if f_arg h ≤ c k then 1 else 0)) =
          fun h => (ψ (c k) - ψ (c (k + 1))) *
            ({x : SUN 2 | f_arg x ≤ c k}.indicator
              (fun x => Real.exp (K₁ * su2HalfReTr x)) h) := by
        intro k; funext h
        by_cases hh : f_arg h ≤ c k
        · simp [Set.indicator, hh]; ring
        · simp [Set.indicator, hh]
      have hsum_int : Integrable (fun h : SUN 2 => ∑ k ∈ Finset.range n,
          Real.exp (K₁ * su2HalfReTr h) *
            ((ψ (c k) - ψ (c (k + 1))) * if f_arg h ≤ c k then 1 else 0)) (sunHaar 2) := by
        refine integrable_finsetSum _ fun k _ => ?_
        rw [heq_fn k]; exact (hi_e.indicator (hm_k k)).const_mul _
      rw [integral_add (hi_e.mul_const _) hsum_int, integral_mul_const, integral_finsetSum]
      · congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [heq_fn k, integral_const_mul, integral_indicator (hm_k k)]
      · intro k _
        rw [heq_fn k]; exact (hi_e.indicator (hm_k k)).const_mul _
    rw [hsplit_int su2HalfReTr hm_ind1, hsplit_int (fun h => su2HalfReTr (h * W⁻¹)) hm_indW]
    refine add_le_add le_rfl (Finset.sum_le_sum fun k _ => ?_)
    have hw_nn : 0 ≤ ψ (c k) - ψ (c (k + 1)) :=
      sub_nonneg.mpr (hψ_anti (by dsimp [c]; push_cast; linarith))
    have hcap := su2CapTail_ge_axialCapTail hK₁ le_rfl (c k) (1 : SUN 2) W
    unfold su2AxialCapTail at hcap
    simp only [inv_one, mul_one] at hcap
    have hcap' := (div_le_div_iff_of_pos_right hd_pos).mp hcap
    exact mul_le_mul_of_nonneg_left hcap' hw_nn
  -- Combine `ψ ≤ ψ_lo + ε` on left and `ψ_lo ≤ ψ` on right:
  have hL_le : (∫ h : SUN 2, Real.exp (K₁ * su2HalfReTr h) * ψ (su2HalfReTr h) ∂(sunHaar 2)) ≤
      (∫ h : SUN 2, Real.exp (K₁ * su2HalfReTr h) * ψ_lo (su2HalfReTr h) ∂(sunHaar 2)) + ε' := by
    have hεD : ε * D = ε' := div_mul_cancel₀ ε' hd_pos.ne'
    rw [← hεD, mul_comm ε D]
    have hpt : ∀ h : SUN 2, Real.exp (K₁ * su2HalfReTr h) * ψ (su2HalfReTr h) ≤
        Real.exp (K₁ * su2HalfReTr h) * ψ_lo (su2HalfReTr h) +
          Real.exp (K₁ * su2HalfReTr h) * ε := by
      intro h
      have hb := abs_le.mp (abs_su2HalfReTr_le_one h)
      have hap := (happrox (su2HalfReTr h) hb.1 hb.2).2
      have hmul := mul_le_mul_of_nonneg_left hap (Real.exp_nonneg (K₁ * su2HalfReTr h))
      linarith
    calc
      (∫ h : SUN 2, Real.exp (K₁ * su2HalfReTr h) * ψ (su2HalfReTr h) ∂(sunHaar 2))
          ≤ ∫ h : SUN 2, (Real.exp (K₁ * su2HalfReTr h) * ψ_lo (su2HalfReTr h) +
              Real.exp (K₁ * su2HalfReTr h) * ε) ∂(sunHaar 2) :=
            integral_mono hi_L (hi_lo1.add (hi_e.mul_const ε)) hpt
      _ = (∫ h : SUN 2, Real.exp (K₁ * su2HalfReTr h) * ψ_lo (su2HalfReTr h) ∂(sunHaar 2)) +
            D * ε := by
            rw [integral_add hi_lo1 (hi_e.mul_const ε), integral_mul_const]
  have hR_ge : (∫ h : SUN 2, Real.exp (K₁ * su2HalfReTr h) *
        ψ_lo (su2HalfReTr (h * W⁻¹)) ∂(sunHaar 2)) ≤
      ∫ h : SUN 2, Real.exp (K₁ * su2HalfReTr h) *
        ψ (su2HalfReTr (h * W⁻¹)) ∂(sunHaar 2) := by
    refine integral_mono hi_loW hi_R fun h => ?_
    have hb := abs_le.mp (abs_su2HalfReTr_le_one (h * W⁻¹))
    exact mul_le_mul_of_nonneg_left (happrox _ hb.1 hb.2).1 (Real.exp_nonneg _)
  linarith

/-- **Exact Single-Link `SU(2)` Conditional Cap-Exit Lower Bound (`≥ su2AxialExit (6 * β) ψ`)**:
On any 4D periodic torus with `∀ μ, 2 ≤ L μ` and coupling `0 ≤ β`, for any link `e : Link4D L`,
any continuous antitone exit profile `ψ : ℝ → ℝ`, and **any** exterior-chosen reference center
`Q : SUN 2`, the conditional single-link Wilson expectation satisfies
`su2AxialExit (6 * β) ψ ≤ blockHeatBath 2 β {e} (fun X => ψ (su2HalfReTr (X e * Q⁻¹))) U`. -/
theorem su2_singleton_blockHeatBath_exit_ge {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hge2 : ∀ μ, 2 ≤ L μ) {β : ℝ} (hβ : 0 ≤ β)
    (e : Link4D L) {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ_anti : Antitone ψ)
    (Q : SUN 2) (U : GaugeConfig 2 L) :
    su2AxialExit (6 * β) ψ ≤
      blockHeatBath 2 β {e} (fun X => ψ (su2HalfReTr (X e * Q⁻¹))) U := by
  -- Decompose the `≤ 6` incident staples of `e` in `U` as `(κ : ℂ) • M_dir.1` (`0 ≤ κ ≤ 6`).
  obtain ⟨κ, M_dir, hκ_nn, hκ_card, hstaple_sum⟩ :=
    su2_sum_eq_norm_smul (incidentPlaquettes e) (stapleOfPlaquette U e)
  have hκ_le6 : κ ≤ 6 := hκ_card.trans (Nat.cast_le.mpr (card_incidentPlaquettes_le_six e))
  let V_mode : SUN 2 := M_dir⁻¹
  -- Factor `boltzmannWeight β (spliceConfig {e} W U)` into exterior constant times single-link vMF.
  let S_ext : ℝ := -β * ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D L => p ∉ incidentPlaquettes e),
    (1 - (plaquetteHolonomy U p).1.trace.re / (2 : ℝ)) -
    β * ((incidentPlaquettes e).card : ℝ)
  have hsplice_eq : ∀ W : GaugeConfig 2 L, spliceConfig {e} W U = Function.update U e (W e) := by
    intro W; funext e'
    by_cases h : e' = e
    · subst h; simp [spliceConfig]
    · simp [spliceConfig, h]
  have hboltz : ∀ g : SUN 2,
      boltzmannWeight β (Function.update U e g) =
        Real.exp S_ext * Real.exp ((β * κ) * su2HalfReTr (g * V_mode⁻¹)) := by
    intro g
    unfold boltzmannWeight wilsonAction
    simp only [Nat.cast_ofNat]
    rw [← Real.exp_add]
    congr 1
    have hsplit := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Plaquette4D L)))
      (p := fun p => p ∈ incidentPlaquettes e)
      (f := fun p => 1 - (plaquetteHolonomy (Function.update U e g) p).1.trace.re / (2 : ℝ))).symm
    have hfilt_inc : Finset.univ.filter (fun p => p ∈ incidentPlaquettes e) = incidentPlaquettes e := by
      ext p; simp
    rw [hfilt_inc] at hsplit
    rw [hsplit]
    have hnon_inc : ∑ p ∈ Finset.univ.filter (fun p => p ∉ incidentPlaquettes e),
        (1 - (plaquetteHolonomy (Function.update U e g) p).1.trace.re / (2 : ℝ)) =
        ∑ p ∈ Finset.univ.filter (fun p => p ∉ incidentPlaquettes e),
        (1 - (plaquetteHolonomy U p).1.trace.re / (2 : ℝ)) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mem_filter] at hp
      have hnot : e ∉ plaquetteEdgeSet p := by
        intro he; exact hp.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ p, he⟩)
      have hph : plaquetteHolonomy (Function.update U e g) p = plaquetteHolonomy U p :=
        plaquetteHolonomy_congr p fun e' he' => by
          have hne : e' ≠ e := fun h => hnot (h ▸ he')
          simp [Function.update_of_ne hne]
      rw [hph]
    have hinc : ∑ p ∈ incidentPlaquettes e,
        (1 - (plaquetteHolonomy (Function.update U e g) p).1.trace.re / (2 : ℝ)) =
        ((incidentPlaquettes e).card : ℝ) -
          κ * su2HalfReTr (g * V_mode⁻¹) := by
      have hrew : ∑ p ∈ incidentPlaquettes e,
          (1 - (plaquetteHolonomy (Function.update U e g) p).1.trace.re / (2 : ℝ)) =
          ((incidentPlaquettes e).card : ℝ) -
            (∑ p ∈ incidentPlaquettes e, (g.1 * (stapleOfPlaquette U e p).1).trace.re) / 2 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_div]
        congr 2
        refine Finset.sum_congr rfl fun p hp => ?_
        exact trace_re_plaquetteHolonomy_update hge2 U e g hp
      rw [hrew]
      congr 1
      have htr_sum : (∑ p ∈ incidentPlaquettes e, (g.1 * (stapleOfPlaquette U e p).1).trace.re) =
          (g.1 * ∑ p ∈ incidentPlaquettes e, (stapleOfPlaquette U e p).1).trace.re := by
        rw [Matrix.mul_sum]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.sum_apply, Complex.re_sum]
        rw [Finset.sum_comm]
      rw [htr_sum, hstaple_sum]
      have hvm : M_dir = V_mode⁻¹ := by simp [V_mode]
      rw [hvm, Matrix.mul_smul, Matrix.trace_smul]
      unfold su2HalfReTr
      change ((κ : ℂ) * ((g * V_mode⁻¹).1).trace).re / 2 = κ * (((g * V_mode⁻¹).1).trace.re / 2)
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      ring
    rw [hnon_inc, hinc]
    dsimp only [S_ext]
    ring
  -- Reduce `configHaar 2 L` integral to `sunHaar 2` via `measurePreserving_eval`:
  have hmp_ev : MeasurePreserving (fun W : GaugeConfig 2 L => W e) (configHaar 2 L) (sunHaar 2) :=
    MeasureTheory.measurePreserving_eval (fun _ : Link4D L => sunHaar 2) e
  unfold blockHeatBath blockPartition
  simp_rw [hsplice_eq]
  have hnum_pi : (∫ W : GaugeConfig 2 L,
        boltzmannWeight β (Function.update U e (W e)) *
          ψ (su2HalfReTr ((Function.update U e (W e)) e * Q⁻¹)) ∂(configHaar 2 L)) =
      Real.exp S_ext * ∫ g : SUN 2,
        Real.exp ((β * κ) * su2HalfReTr (g * V_mode⁻¹)) *
          ψ (su2HalfReTr (g * Q⁻¹)) ∂(sunHaar 2) := by
    simp only [Function.update_self]
    have hboltz_mul : ∀ g : SUN 2,
        boltzmannWeight β (Function.update U e g) * ψ (su2HalfReTr (g * Q⁻¹)) =
          Real.exp S_ext * (Real.exp ((β * κ) * su2HalfReTr (g * V_mode⁻¹)) *
            ψ (su2HalfReTr (g * Q⁻¹))) := fun g => by rw [hboltz g, mul_assoc]
    simp_rw [hboltz_mul]
    rw [integral_const_mul]
    congr 1
    have hc_num : Continuous (fun g : SUN 2 =>
        Real.exp ((β * κ) * su2HalfReTr (g * V_mode⁻¹)) * ψ (su2HalfReTr (g * Q⁻¹))) :=
      (Real.continuous_exp.comp (continuous_const.mul
        (continuous_su2HalfReTr.comp (continuous_mul_const V_mode⁻¹)))).mul
        (hψ_cont.comp (continuous_su2HalfReTr.comp (continuous_mul_const Q⁻¹)))
    rw [← hmp_ev.map_eq, integral_map (measurable_pi_apply e).aemeasurable
      hc_num.aestronglyMeasurable]
  have hden_pi : (∫ W : GaugeConfig 2 L,
        boltzmannWeight β (Function.update U e (W e)) ∂(configHaar 2 L)) =
      Real.exp S_ext * ∫ g : SUN 2,
        Real.exp ((β * κ) * su2HalfReTr (g * V_mode⁻¹)) ∂(sunHaar 2) := by
    simp_rw [hboltz]
    rw [integral_const_mul]
    congr 1
    have hc_den : Continuous (fun g : SUN 2 =>
        Real.exp ((β * κ) * su2HalfReTr (g * V_mode⁻¹))) :=
      Real.continuous_exp.comp (continuous_const.mul
        (continuous_su2HalfReTr.comp (continuous_mul_const V_mode⁻¹)))
    rw [← hmp_ev.map_eq, integral_map (measurable_pi_apply e).aemeasurable
      hc_den.aestronglyMeasurable]
  rw [hnum_pi, hden_pi, mul_div_mul_left _ _ (Real.exp_pos S_ext).ne']
  exact su2Exit_ge_su2AxialExit (mul_nonneg hβ hκ_nn)
    (by nlinarith [hβ, hκ_le6]) hψ_cont hψ_anti V_mode Q

/-- **Master Volume-Independent `4D SU(2)` Window Polymer-Percolation Lower Bound**:
On any even 4D periodic torus `L` (`∀ μ, Even (L μ)` and `2 ≤ L μ`) at coupling `0 ≤ β`, let
`s : Finset (Site4D L)` be any set of even-parity sites (for instance the `128` even-parity sites
inside a single `4⁴` window when `4 ≤ L μ`), `d : Fin 4` a fixed link direction, `ψ : ℝ → ℝ` any
continuous antitone `[0, 1]`-valued link-exit profile (`0 ≤ ψ u ≤ 1`), and
`Q : Site4D L → GaugeConfig 2 L → SUN 2` **any** family of continuous exterior-measurable cap
centers (`Q x` independent of `{(y, d) : y ∈ s}`). Then under the true unmodified
`wilsonMeasure 2 L β`,
`1 - (1 - su2AxialExit (6 * β) ψ) ^ s.card ≤
  ∫ U, (1 - ∏ x ∈ s, (1 - ψ (su2HalfReTr (U (x, d) * (Q x U)⁻¹)))) ∂(wilsonMeasure 2 L β)`. -/
theorem su2_wilsonMeasure_window_exit_ge {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (heven : ∀ μ, Even (L μ)) (hge2 : ∀ μ, 2 ≤ L μ)
    {β : ℝ} (hβ : 0 ≤ β) (d : Fin 4)
    (s : Finset (Site4D L)) (hs_even : ∀ x ∈ s, isEvenSite4D x)
    {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ_anti : Antitone ψ)
    (hψ_nn : ∀ u, 0 ≤ ψ u) (hψ_le1 : ∀ u, ψ u ≤ 1)
    (Q : Site4D L → GaugeConfig 2 L → SUN 2)
    (hQ_cont : ∀ x ∈ s, Continuous (Q x))
    (hQ_ext : ∀ x ∈ s, ∀ U V : GaugeConfig 2 L,
      (∀ e : Link4D L, (∀ y ∈ s, e ≠ (y, d)) → U e = V e) → Q x U = Q x V) :
    1 - (1 - su2AxialExit (6 * β) ψ) ^ s.card ≤
      ∫ U, (1 - ∏ x ∈ s, (1 - ψ (su2HalfReTr (U (x, d) * (Q x U)⁻¹))))
        ∂(wilsonMeasure 2 L β) := by
  let B : Site4D L → Finset (Link4D L) := fun x => {(x, d)}
  let g : Site4D L → GaugeConfig 2 L → ℝ := fun x U =>
    1 - ψ (su2HalfReTr (U (x, d) * (Q x U)⁻¹))
  have hp₀_nn : 0 ≤ su2AxialExit (6 * β) ψ := by
    unfold su2AxialExit
    refine div_nonneg (integral_nonneg fun h => ?_) (su2AxialDenom_pos (6 * β)).le
    exact mul_nonneg (Real.exp_nonneg _) (hψ_nn _)
  have hp₀_le1 : su2AxialExit (6 * β) ψ ≤ 1 := by
    unfold su2AxialExit
    rw [div_le_one (su2AxialDenom_pos (6 * β))]
    have he_c : Continuous (fun h : SUN 2 => Real.exp ((6 * β) * su2HalfReTr h)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_su2HalfReTr)
    have hi_e : Integrable (fun h : SUN 2 => Real.exp ((6 * β) * su2HalfReTr h)) (sunHaar 2) :=
      he_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi_ep : Integrable (fun h : SUN 2 =>
        Real.exp ((6 * β) * su2HalfReTr h) * ψ (su2HalfReTr h)) (sunHaar 2) :=
      (he_c.mul (hψ_cont.comp continuous_su2HalfReTr)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    refine integral_mono hi_ep hi_e fun h => ?_
    exact mul_le_of_le_one_right (Real.exp_nonneg _) (hψ_le1 _)
  have hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → PlaquetteSeparated (B x) (B y) :=
    fun x hx y hy hxy =>
      plaquetteSeparated_singleton_of_evenSite heven hge2 d (hs_even x hx) (hs_even y hy) hxy
  have hg_cont : ∀ x ∈ s, Continuous (g x) := by
    intro x hx
    exact continuous_const.sub (hψ_cont.comp (continuous_su2HalfReTr.comp
      ((continuous_apply (x, d)).mul (hQ_cont x hx).inv)))
  have hg_nn : ∀ x ∈ s, ∀ U, 0 ≤ g x U := fun _ _ _ => sub_nonneg.mpr (hψ_le1 _)
  have hg_indep : ∀ x ∈ s, ∀ U V : GaugeConfig 2 L,
      (∀ e : Link4D L, (∀ y ∈ s, y ≠ x → e ∉ B y) → U e = V e) → g x U = g x V := by
    intro x hx U V hUV
    have hUxd : U (x, d) = V (x, d) := by
      refine hUV (x, d) fun y _ hyx => ?_
      simp only [B, Finset.mem_singleton, Prod.mk.injEq, and_true]
      exact hyx.symm
    have hQx : Q x U = Q x V := by
      refine hQ_ext x hx U V fun e he => hUV e fun y hy _ => ?_
      simp only [B, Finset.mem_singleton]
      exact he y hy
    dsimp only [g]
    rw [hUxd, hQx]
  have hub : ∀ x ∈ s, ∀ U, blockHeatBath 2 β (B x) (g x) U ≤ 1 - su2AxialExit (6 * β) ψ := by
    intro x hx U
    let ψ_x : GaugeConfig 2 L → ℝ := fun X => ψ (su2HalfReTr (X (x, d) * (Q x U)⁻¹))
    have hgx_eq : blockHeatBath 2 β (B x) (g x) U = 1 - blockHeatBath 2 β (B x) ψ_x U := by
      unfold blockHeatBath
      have hsame : ∀ W : GaugeConfig 2 L,
          g x (spliceConfig (B x) W U) = 1 - ψ_x (spliceConfig (B x) W U) := by
        intro W
        dsimp only [g, ψ_x]
        have hQW : Q x (spliceConfig (B x) W U) = Q x U := by
          refine hQ_ext x hx _ _ fun e he => ?_
          have hnot : e ∉ B x := by
            simp only [B, Finset.mem_singleton]; exact he x hx
          simp [spliceConfig, hnot]
        rw [hQW]
      simp_rw [hsame, mul_sub, mul_one]
      have hi1 : Integrable (fun W : GaugeConfig 2 L =>
          boltzmannWeight β (spliceConfig (B x) W U)) (configHaar 2 L) :=
        ((continuous_boltzmannWeight β).comp
          ((continuous_spliceConfig (B x)).comp
            (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable (fun W : GaugeConfig 2 L =>
          boltzmannWeight β (spliceConfig (B x) W U) * ψ_x (spliceConfig (B x) W U))
          (configHaar 2 L) := by
        have hcW : Continuous (fun W : GaugeConfig 2 L => spliceConfig (B x) W U) :=
          (continuous_spliceConfig (B x)).comp (continuous_id.prodMk continuous_const)
        have hcψ : Continuous ψ_x :=
          hψ_cont.comp (continuous_su2HalfReTr.comp
            ((continuous_apply (x, d)).mul continuous_const))
        exact (((continuous_boltzmannWeight β).comp hcW).mul
          (hcψ.comp hcW)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [integral_sub hi1 hi2, sub_div]
      have hdiv1 : (∫ W : GaugeConfig 2 L,
            boltzmannWeight β (spliceConfig (B x) W U) ∂(configHaar 2 L)) /
          blockPartition 2 β (B x) U = 1 :=
        div_self (blockPartition_pos 2 β (B x) U).ne'
      rw [hdiv1]
    rw [hgx_eq]
    have hge := su2_singleton_blockHeatBath_exit_ge hge2 hβ (x, d) hψ_cont hψ_anti (Q x U) U
    linarith
  exact wilsonMeasure_exists_exit_ge_of_plaquetteSeparated 2 β s B g hp₀_nn hp₀_le1
    hsep hg_cont hg_nn hg_indep hub

end SU2WindowPercolation

/-! ## Section 3: First-Exit Spectral Slice Dominance & Two-Phase Coexistence Obstruction -/

section FirstExitStructure

/-- **Spectral Slice-Covariance Dominance Over the Antipode (`G_L(s) ≥ G_L(L/2)`)**:
For any nonnegative transfer eigenvalues `λ : ι → ℝ` (`0 ≤ λ i`), symmetric nonnegative matrix
weights `w : ι → ι → ℝ` (`0 ≤ w i j`, `w i j = w j i`), half-period `k ≥ 1` (`L = 2 k`), and any
lag `1 ≤ s ≤ 2 k - 1`,
`∑ i ∈ F, ∑ j ∈ F, w i j * λ i ^ (k - 1) * λ j ^ (k - 1) ≤
  ∑ i ∈ F, ∑ j ∈ F, w i j * λ i ^ (s - 1) * λ j ^ (2 * k - s - 1)`. -/
theorem spectral_slice_cov_ge_antipode {ι : Type*} (F : Finset ι)
    (lam : ι → ℝ) (w : ι → ι → ℝ)
    (hlam : ∀ i ∈ F, 0 ≤ lam i)
    (hw_nn : ∀ i ∈ F, ∀ j ∈ F, 0 ≤ w i j)
    (hw_symm : ∀ i ∈ F, ∀ j ∈ F, w i j = w j i)
    {k s : ℕ} (hs1 : 1 ≤ s) (hs2 : s ≤ 2 * k - 1) :
    (∑ i ∈ F, ∑ j ∈ F, w i j * lam i ^ (k - 1) * lam j ^ (k - 1)) ≤
      ∑ i ∈ F, ∑ j ∈ F, w i j * lam i ^ (s - 1) * lam j ^ (2 * k - s - 1) := by
  have hk1 : 1 ≤ k := by omega
  have hpair : ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b →
      2 * (a ^ (k - 1) * b ^ (k - 1)) ≤
        a ^ (s - 1) * b ^ (2 * k - s - 1) + b ^ (s - 1) * a ^ (2 * k - s - 1) := by
    intro a b ha hb
    by_cases hsk : k ≤ s
    · let d := s - k
      let q := k - 1 - d
      have hp : s - 1 = q + 2 * d := by omega
      have hq : 2 * k - s - 1 = q := by omega
      have hm : k - 1 = q + d := by omega
      rw [hp, hq, hm]
      have hdiff : (a ^ (q + 2 * d) * b ^ q + b ^ (q + 2 * d) * a ^ q) -
          2 * (a ^ (q + d) * b ^ (q + d)) =
          a ^ q * b ^ q * (a ^ d - b ^ d) ^ 2 := by
        simp only [pow_add, pow_mul]; ring
      have hnn : 0 ≤ a ^ q * b ^ q * (a ^ d - b ^ d) ^ 2 := by positivity
      linarith
    · let d := k - s
      let q := k - 1 - d
      have hp : s - 1 = q := by omega
      have hq : 2 * k - s - 1 = q + 2 * d := by omega
      have hm : k - 1 = q + d := by omega
      rw [hp, hq, hm]
      have hdiff : (a ^ q * b ^ (q + 2 * d) + b ^ q * a ^ (q + 2 * d)) -
          2 * (a ^ (q + d) * b ^ (q + d)) =
          a ^ q * b ^ q * (a ^ d - b ^ d) ^ 2 := by
        simp only [pow_add, pow_mul]; ring
      have hnn : 0 ≤ a ^ q * b ^ q * (a ^ d - b ^ d) ^ 2 := by positivity
      linarith
  have hswap : (∑ i ∈ F, ∑ j ∈ F, w i j * lam i ^ (s - 1) * lam j ^ (2 * k - s - 1)) =
      ∑ i ∈ F, ∑ j ∈ F, w i j * lam j ^ (s - 1) * lam i ^ (2 * k - s - 1) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    rw [hw_symm j hj i hi]
  have h2le : 2 * (∑ i ∈ F, ∑ j ∈ F, w i j * lam i ^ (k - 1) * lam j ^ (k - 1)) ≤
      (∑ i ∈ F, ∑ j ∈ F, w i j * lam i ^ (s - 1) * lam j ^ (2 * k - s - 1)) +
        (∑ i ∈ F, ∑ j ∈ F, w i j * lam j ^ (s - 1) * lam i ^ (2 * k - s - 1)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    have hp := hpair (lam i) (lam j) (hlam i hi) (hlam j hj)
    have hwij := hw_nn i hi j hj
    calc
      2 * (w i j * lam i ^ (k - 1) * lam j ^ (k - 1))
          = w i j * (2 * (lam i ^ (k - 1) * lam j ^ (k - 1))) := by ring
      _ ≤ w i j * (lam i ^ (s - 1) * lam j ^ (2 * k - s - 1) +
            lam j ^ (s - 1) * lam i ^ (2 * k - s - 1)) :=
          mul_le_mul_of_nonneg_left hp hwij
      _ = w i j * lam i ^ (s - 1) * lam j ^ (2 * k - s - 1) +
            w i j * lam j ^ (s - 1) * lam i ^ (2 * k - s - 1) := by ring
  linarith

/-- Two-phase bulk coexistence model partition functions `Z₁(V) = e^{-V f₊} + e^{-V f₋}` and
`Z₂(V) = e^{-2 V f₊} + e^{-2 V f₋}`. -/
noncomputable def twoPhaseZ1 (V f_plus f_minus : ℝ) : ℝ :=
  Real.exp (-V * f_plus) + Real.exp (-V * f_minus)

noncomputable def twoPhaseZ2 (V f_plus f_minus : ℝ) : ℝ :=
  Real.exp (-2 * V * f_plus) + Real.exp (-2 * V * f_minus)

/-- **Two-Phase Coexistence Failure of the Doubling Threshold (`defect = 1 > 1/16`,
`log-defect = ½ log 2 > 3 / 200`)**:
Whenever two bulk phases have equal free-energy density `f₊ = f₋`, the periodic doubling defect
equals `1` and the logarithmic defect `A_V = log Z₁ - ½ log Z₂` equals `½ log 2 > 3 / 200` for
**every** volume `V ∈ ℝ`. -/
theorem twoPhase_doublingDefect_at_coexistence (V f : ℝ) :
    twoPhaseZ1 V f f ^ 2 / twoPhaseZ2 V f f - 1 = 1 ∧
      (3 : ℝ) / 200 < Real.log (twoPhaseZ1 V f f) - Real.log (twoPhaseZ2 V f f) / 2 := by
  unfold twoPhaseZ1 twoPhaseZ2
  have he1 : Real.exp (-V * f) > 0 := Real.exp_pos _
  have he2_eq : Real.exp (-2 * V * f) = Real.exp (-V * f) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [he2_eq]
  have hrat : (Real.exp (-V * f) + Real.exp (-V * f)) ^ 2 /
      (Real.exp (-V * f) ^ 2 + Real.exp (-V * f) ^ 2) = 2 := by
    field_simp [he1.ne']; ring
  constructor
  · linarith
  · have hlog_diff : Real.log (Real.exp (-V * f) + Real.exp (-V * f)) -
        Real.log (Real.exp (-V * f) ^ 2 + Real.exp (-V * f) ^ 2) / 2 =
        Real.log 2 / 2 := by
      have h1 : Real.exp (-V * f) + Real.exp (-V * f) = 2 * Real.exp (-V * f) := by ring
      have h2 : Real.exp (-V * f) ^ 2 + Real.exp (-V * f) ^ 2 = 2 * Real.exp (-V * f) ^ 2 := by ring
      rw [h1, h2, Real.log_mul (by norm_num) he1.ne',
        Real.log_mul (by norm_num) (pow_ne_zero 2 he1.ne'), Real.log_pow]
      push_cast; ring
    rw [hlog_diff]
    -- `3 / 200 < log 2 / 2` since `exp (3 / 100) < 2`:
    have hexp_lt : Real.exp (3 / 100 : ℝ) < 2 := by
      have hle : (3 / 100 : ℝ) ≤ 1 := by norm_num
      -- `exp x ≤ 1 / (1 - x)` on `x < 1` via `1 - x ≤ exp (-x)`:
      have h1 : 1 - (3 / 100 : ℝ) ≤ Real.exp (-(3 / 100 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(3 / 100 : ℝ))]
      have hmul : (97 / 100 : ℝ) * Real.exp (3 / 100 : ℝ) ≤ 1 := by
        calc
          (97 / 100 : ℝ) * Real.exp (3 / 100 : ℝ)
              ≤ Real.exp (-(3 / 100 : ℝ)) * Real.exp (3 / 100 : ℝ) :=
                mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
          _ = Real.exp 0 := by rw [← Real.exp_add]; norm_num
          _ = 1 := Real.exp_zero
      linarith
    have hlog2 : (3 / 100 : ℝ) < Real.log 2 := by
      rw [← Real.log_exp (3 / 100 : ℝ)]
      exact Real.log_lt_log (Real.exp_pos _) hexp_lt
    linarith

/-- **Exponential Doubling-Defect Decay Strictly Away from Coexistence (`f₊ ≠ f₋`)**:
For every `V`, `f₊`, `f₋ : ℝ`, the two-phase doubling defect satisfies
`twoPhaseZ1 V f₊ f₋ ^ 2 / twoPhaseZ2 V f₊ f₋ - 1 ≤ 2 * exp (-V * |f₊ - f₋|)`. -/
theorem twoPhase_doublingDefect_le_off_coexistence (V f_plus f_minus : ℝ) :
    twoPhaseZ1 V f_plus f_minus ^ 2 / twoPhaseZ2 V f_plus f_minus - 1 ≤
      2 * Real.exp (-V * |f_plus - f_minus|) := by
  unfold twoPhaseZ1 twoPhaseZ2
  let a := Real.exp (-V * f_plus)
  let b := Real.exp (-V * f_minus)
  have ha : 0 < a := Real.exp_pos _
  have hb : 0 < b := Real.exp_pos _
  have ha2 : Real.exp (-2 * V * f_plus) = a ^ 2 := by
    dsimp only [a]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hb2 : Real.exp (-2 * V * f_minus) = b ^ 2 := by
    dsimp only [b]; rw [← Real.exp_nat_mul]; congr 1; ring
  rw [ha2, hb2]
  have hden : 0 < a ^ 2 + b ^ 2 := by positivity
  have halg : (a + b) ^ 2 / (a ^ 2 + b ^ 2) - 1 = 2 * a * b / (a ^ 2 + b ^ 2) := by
    field_simp [hden.ne']; ring
  rw [halg]
  rcases le_total f_plus f_minus with hle | hge
  · have habs : |f_plus - f_minus| = f_minus - f_plus := by
      rw [abs_of_nonpos (sub_nonpos.mpr hle)]; ring
    rw [habs]
    have hba : b / a = Real.exp (-V * (f_minus - f_plus)) := by
      dsimp only [a, b]; rw [← Real.exp_sub]; congr 1; ring
    rw [← hba]
    rw [div_le_iff₀ hden]
    have hmul : (2 * (b / a)) * a ^ 2 = 2 * a * b := by field_simp [ha.ne']
    nlinarith [sq_nonneg b, div_pos hb ha, hmul]
  · have habs : |f_plus - f_minus| = f_plus - f_minus := abs_of_nonneg (sub_nonneg.mpr hge)
    rw [habs]
    have hab : a / b = Real.exp (-V * (f_plus - f_minus)) := by
      dsimp only [a, b]; rw [← Real.exp_sub]; congr 1; ring
    rw [← hab]
    rw [div_le_iff₀ hden]
    have hmul : (2 * (a / b)) * b ^ 2 = 2 * a * b := by field_simp [hb.ne']
    nlinarith [sq_nonneg a, div_pos ha hb, hmul]

/-- **Linear-in-Volume Divergence of the First-Exit Crossing-Strip Drop Rate Under
Latent Heat `Δs > 0`**:
For linear free-energy crossing `f₋(β) - f₊(β) = Δs * (c - β)` (`Δs > 0`, `V > 0`), across the
micro-strip `[c - 1 / (V * Δs), c]` of width `w = 1 / (V * Δs)`, the logarithmic doubling defect
`A_V(β) = log Z₁(V, β) - ½ log Z₂(V, β)` drops by strictly more than `1 / 15`, forcing the average
squared secant slope `(A_V(c) - A_V(c - w))² / w` (which lower-bounds `∫_{c - w}^c (A'_V(β))² dβ`
by Cauchy–Schwarz) to exceed `(V * Δs) / 225 → +∞` as `V → ∞`. -/
theorem twoPhase_crossing_secant_sq_ge {V Δs c f₀ : ℝ} (hV : 0 < V) (hΔs : 0 < Δs) :
    let w := 1 / (V * Δs)
    let A : ℝ → ℝ := fun β =>
      Real.log (twoPhaseZ1 V f₀ (f₀ + Δs * (c - β))) -
        Real.log (twoPhaseZ2 V f₀ (f₀ + Δs * (c - β))) / 2
    (1 : ℝ) / 15 < A c - A (c - w) ∧
      (V * Δs) / 225 < (A c - A (c - w)) ^ 2 / w := by
  intro w A
  have hVΔ : 0 < V * Δs := mul_pos hV hΔs
  have hw_pos : 0 < w := div_pos one_pos hVΔ
  have hAc : A c = Real.log 2 / 2 := by
    dsimp only [A, twoPhaseZ1, twoPhaseZ2]
    simp only [sub_self, mul_zero, add_zero]
    have he1 : 0 < Real.exp (-V * f₀) := Real.exp_pos _
    have he2 : Real.exp (-2 * V * f₀) = Real.exp (-V * f₀) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [he2]
    have h1 : Real.exp (-V * f₀) + Real.exp (-V * f₀) = 2 * Real.exp (-V * f₀) := by ring
    have h2 : Real.exp (-V * f₀) ^ 2 + Real.exp (-V * f₀) ^ 2 = 2 * Real.exp (-V * f₀) ^ 2 := by
      ring
    rw [h1, h2, Real.log_mul (by norm_num) he1.ne',
      Real.log_mul (by norm_num) (pow_ne_zero 2 he1.ne'), Real.log_pow]
    push_cast; ring
  have hAcw : A (c - w) =
      Real.log ((1 + Real.exp (-1)) ^ 2 / (1 + Real.exp (-2))) / 2 := by
    dsimp only [A, twoPhaseZ1, twoPhaseZ2, w]
    have harg1 : -V * (f₀ + Δs * (c - (c - 1 / (V * Δs)))) = -V * f₀ + (-1 : ℝ) := by
      field_simp [hVΔ.ne']; ring
    have harg2 : -2 * V * (f₀ + Δs * (c - (c - 1 / (V * Δs)))) = -2 * V * f₀ + (-2 : ℝ) := by
      field_simp [hVΔ.ne']; ring
    rw [harg1, harg2, Real.exp_add, Real.exp_add]
    have he1 : 0 < Real.exp (-V * f₀) := Real.exp_pos _
    have he2 : Real.exp (-2 * V * f₀) = Real.exp (-V * f₀) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [he2]
    have hf1 : Real.exp (-V * f₀) + Real.exp (-V * f₀) * Real.exp (-1) =
        Real.exp (-V * f₀) * (1 + Real.exp (-1)) := by ring
    have hf2 : Real.exp (-V * f₀) ^ 2 + Real.exp (-V * f₀) ^ 2 * Real.exp (-2) =
        Real.exp (-V * f₀) ^ 2 * (1 + Real.exp (-2)) := by ring
    have hp1 : 0 < 1 + Real.exp (-1) := by positivity
    have hp2 : 0 < 1 + Real.exp (-2) := by positivity
    rw [hf1, hf2, Real.log_mul he1.ne' hp1.ne',
      Real.log_mul (pow_ne_zero 2 he1.ne') hp2.ne',
      Real.log_div (pow_ne_zero 2 hp1.ne') hp2.ne',
      Real.log_pow, Real.log_pow]
    push_cast; ring
  have hdrop : (1 : ℝ) / 15 < A c - A (c - w) := by
    rw [hAc, hAcw]
    have hrat_pos : 0 < (1 + Real.exp (-1)) ^ 2 / (1 + Real.exp (-2)) := by positivity
    have hdiff_log : Real.log 2 / 2 -
        Real.log ((1 + Real.exp (-1)) ^ 2 / (1 + Real.exp (-2))) / 2 =
        Real.log (2 / ((1 + Real.exp (-1)) ^ 2 / (1 + Real.exp (-2)))) / 2 := by
      rw [Real.log_div (by norm_num) hrat_pos.ne']; ring
    rw [hdiff_log]
    have hexp1_ge : (5 / 2 : ℝ) ≤ Real.exp 1 := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
      simp [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have hexpm1_le : Real.exp (-1) ≤ 2 / 5 := by
      rw [Real.exp_neg]
      exact (inv_le_comm₀ (Real.exp_pos 1) (by norm_num)).mpr (by norm_num; exact hexp1_ge)
    have hexpm2_eq : Real.exp (-2) = Real.exp (-1) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hrat_le : (1 + Real.exp (-1)) ^ 2 / (1 + Real.exp (-2)) ≤ 49 / 29 := by
      rw [hexpm2_eq, div_le_iff₀ (by positivity)]
      have hfactor : (49 : ℝ) / 29 * (1 + Real.exp (-1) ^ 2) - (1 + Real.exp (-1)) ^ 2 =
          (2 / 29) * (5 - 2 * Real.exp (-1)) * (2 - 5 * Real.exp (-1)) := by ring
      have hf_nn : 0 ≤ (2 / 29) * (5 - 2 * Real.exp (-1)) * (2 - 5 * Real.exp (-1)) :=
        mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
      linarith
    have hquot_ge : (58 / 49 : ℝ) ≤ 2 / ((1 + Real.exp (-1)) ^ 2 / (1 + Real.exp (-2))) := by
      have h58 : (58 / 49 : ℝ) = 2 / (49 / 29 : ℝ) := by norm_num
      rw [h58]
      exact div_le_div_of_nonneg_left (by norm_num) hrat_pos hrat_le
    have hexp_2_15 : Real.exp (2 / 15 : ℝ) < 58 / 49 := by
      have h13 : (13 / 15 : ℝ) ≤ Real.exp (-(2 / 15 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(2 / 15 : ℝ))]
      have hmul : (13 / 15 : ℝ) * Real.exp (2 / 15 : ℝ) ≤ 1 := by
        calc
          (13 / 15 : ℝ) * Real.exp (2 / 15 : ℝ)
              ≤ Real.exp (-(2 / 15 : ℝ)) * Real.exp (2 / 15 : ℝ) :=
                mul_le_mul_of_nonneg_right h13 (Real.exp_nonneg _)
          _ = Real.exp 0 := by rw [← Real.exp_add]; norm_num
          _ = 1 := Real.exp_zero
      linarith
    have hlt_exp : Real.exp (2 / 15 : ℝ) <
        2 / ((1 + Real.exp (-1)) ^ 2 / (1 + Real.exp (-2))) :=
      lt_of_lt_of_le hexp_2_15 hquot_ge
    have hlog_gt : (2 / 15 : ℝ) <
        Real.log (2 / ((1 + Real.exp (-1)) ^ 2 / (1 + Real.exp (-2)))) := by
      rw [← Real.log_exp (2 / 15 : ℝ)]
      exact Real.log_lt_log (Real.exp_pos _) hlt_exp
    linarith
  refine ⟨hdrop, ?_⟩
  have hsq : ((1 : ℝ) / 15) ^ 2 < (A c - A (c - w)) ^ 2 :=
    sq_lt_sq' (by linarith) hdrop
  have hdiv : ((1 : ℝ) / 15) ^ 2 / w < (A c - A (c - w)) ^ 2 / w :=
    div_lt_div_of_pos_right hsq hw_pos
  have hrew : ((1 : ℝ) / 15) ^ 2 / w = (V * Δs) / 225 := by
    dsimp only [w]; field_simp [hVΔ.ne']; ring
  rwa [hrew] at hdiv

end FirstExitStructure

end TruthMines.Core.MeasureTheory.GaugeTheory
