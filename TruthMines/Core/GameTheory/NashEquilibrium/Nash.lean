/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import TruthMines.Core.GameTheory.NashEquilibrium.Kakutani
import Mathlib.Tactic.Linarith

/-!
# The Debreu–Glicksberg–Fan Theorem and Nash's Equilibrium Existence Theorem

This module proves the two central equilibrium existence theorems of non-cooperative game theory:

1. **The Debreu–Glicksberg–Fan Theorem** (`debreu_glicksberg_fan`, and its concave-payoff
   specialization `debreu_glicksberg_fan_concave`; Debreu 1952; Glicksberg 1952; Fan 1952):
   In a strategic-form game with finitely many players `ι`, nonempty compact convex strategy sets
   `K i ⊆ E i` in real normed spaces `E i`, and payoff functions `u i : (∀ j, E j) → ℝ` that are
   continuous on `Set.univ.pi K` and quasiconcave in player `i`'s own strategy on `K i`, there
   exists a Nash equilibrium `x ∈ Set.univ.pi K`.
2. **Nash's Equilibrium Existence Theorem** (`nash_equilibrium_exists`; Nash 1950, 1951):
   Every finite strategic-form game with finitely many players `ι`, finite nonempty pure strategy
   sets `S i`, and real payoff functions `u : ι → (∀ j, S j) → ℝ` admits a mixed-strategy Nash
   equilibrium `σ : ∀ i, Convexity.StdSimplex ℝ (S i)`. We also establish the standard
   pure-strategy deviation characterization (`isMixedNashEquilibrium_iff_forall_pure`).

## References

* J. F. Nash, *Equilibrium points in n-person games*, Proc. Natl. Acad. Sci. USA 36 (1950),
  48–49.
* J. F. Nash, *Non-cooperative games*, Ann. of Math. (2) 54 (1951), 286–295.
* G. Debreu, *A social equilibrium existence theorem*, Proc. Natl. Acad. Sci. USA 38 (1952),
  886–893.
* K. Fan, *Fixed-point and minimax theorems in locally convex topological linear spaces*,
  Proc. Natl. Acad. Sci. USA 38 (1952), 121–126.
* I. L. Glicksberg, *A further generalization of the Kakutani fixed point theorem, with
  application to Nash equilibrium points*, Proc. Amer. Math. Soc. 3 (1952), 170–174.
* K. C. Border, *Fixed Point Theorems with Applications to Economics and Game Theory*,
  Cambridge University Press (1985), Chapter 19.
* C. D. Aliprantis and K. C. Border, *Infinite Dimensional Analysis: A Hitchhiker's Guide*,
  3rd ed., Springer (2006), Chapter 17 and Chapter 20.
-/

@[expose] public section

set_option autoImplicit false

open scoped Topology
open Filter Set

namespace TruthMines.Core.GameTheory.NashEquilibrium

section DebreuGlicksbergFan

/-- A strategy profile `x` is a Nash equilibrium of the strategic-form game with strategy sets `K`
and payoff functions `u` if `x ∈ Set.univ.pi K` and no player can strictly increase their payoff
by a unilateral deviation within `K i`. -/
def IsNashEquilibrium {ι : Type*} [DecidableEq ι] {E : ι → Type*}
    (K : ∀ i, Set (E i)) (u : ι → (∀ j, E j) → ℝ) (x : ∀ i, E i) : Prop :=
  x ∈ Set.univ.pi K ∧ ∀ i, ∀ y ∈ K i, u i (Function.update x i y) ≤ u i x

/-- Player `i`'s best-response set against a strategy profile `x` in the game `(K, u)`. -/
def bestResponse {ι : Type*} [DecidableEq ι] {E : ι → Type*}
    (K : ∀ i, Set (E i)) (u : ι → (∀ j, E j) → ℝ) (i : ι) (x : ∀ j, E j) : Set (E i) :=
  {y ∈ K i | ∀ z ∈ K i, u i (Function.update x i z) ≤ u i (Function.update x i y)}

/-- **Debreu–Glicksberg–Fan Equilibrium Existence Theorem (1952):**
Let `ι` be a finite player set, `E i` real normed spaces, `K i ⊆ E i` nonempty compact convex
strategy sets, and `u i : (∀ j, E j) → ℝ` payoff functions that are continuous on `Set.univ.pi K`
and quasiconcave in player `i`'s own strategy on `K i` for each opponent profile in
`Set.univ.pi K`. Then the game admits a Nash equilibrium `x ∈ Set.univ.pi K`. -/
theorem debreu_glicksberg_fan
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {K : ∀ i, Set (E i)}
    (hK_ne : ∀ i, (K i).Nonempty)
    (hK_comp : ∀ i, IsCompact (K i))
    (hK_conv : ∀ i, Convex ℝ (K i))
    {u : ι → (∀ j, E j) → ℝ}
    (hu_cont : ∀ i, ContinuousOn (u i) (Set.univ.pi K))
    (hu_qconc : ∀ i, ∀ x ∈ Set.univ.pi K,
      QuasiconcaveOn ℝ (K i) (fun y => u i (Function.update x i y))) :
    ∃ x, IsNashEquilibrium K u x := by
  let Kprod : Set (∀ i, E i) := Set.univ.pi K
  have hKprod_ne : Kprod.Nonempty :=
    ⟨fun i => (hK_ne i).choose, fun i _ => (hK_ne i).choose_spec⟩
  have hKprod_comp : IsCompact Kprod := isCompact_univ_pi hK_comp
  have hKprod_conv : Convex ℝ Kprod := convex_pi fun i _ => hK_conv i
  -- Analyze each player's best-response correspondence via Berge's Maximum Theorem on `K i`.
  have hBR_props : ∀ i,
      UpperHemicontinuousOn (bestResponse K u i) Kprod ∧
      (∀ x ∈ Kprod, (bestResponse K u i x).Nonempty) ∧
      (∀ x ∈ Kprod, IsCompact (bestResponse K u i x)) ∧
      (∀ x ∈ Kprod, Convex ℝ (bestResponse K u i x)) := by
    intro i
    let v : (∀ j, E j) × K i → ℝ := fun p => u i (Function.update p.1 i p.2.1)
    have hupd_cont : Continuous (fun p : (∀ j, E j) × K i => Function.update p.1 i p.2.1) := by
      refine continuous_pi fun j => ?_
      by_cases hji : j = i
      · subst hji
        simpa [Function.comp_def] using continuous_subtype_val.comp continuous_snd
      · simpa [hji, Function.comp_def] using (continuous_apply j).comp continuous_fst
    have hv_cont : ContinuousOn v (Kprod ×ˢ Set.univ) := by
      refine (hu_cont i).comp hupd_cont.continuousOn ?_
      rintro ⟨x, ⟨y, hy⟩⟩ ⟨hx, -⟩ j _
      by_cases hji : j = i
      · subst hji
        simpa using hy
      · simpa [hji] using hx j trivial
    let Φ : (∀ j, E j) → Set (K i) := fun _ => Set.univ
    have hΦ_uhc : UpperHemicontinuousOn Φ Kprod := by
      rw [upperHemicontinuousOn_iff_forall_isOpen]
      intro _ _ U _ hU
      exact Filter.Eventually.of_forall fun _ => hU
    have hΦ_lhc : LowerHemicontinuousOn Φ Kprod := by
      rw [lowerHemicontinuousOn_iff]
      intro x _
      rw [lowerHemicontinuousWithinAt_iff]
      intro U _ hU
      exact Filter.Eventually.of_forall fun _ => hU
    have hΦ_ne : ∀ x ∈ Kprod, (Φ x).Nonempty := fun _ _ => by
      obtain ⟨y₀, hy₀⟩ := hK_ne i
      exact ⟨⟨y₀, hy₀⟩, trivial⟩
    have hΦ_comp : ∀ x ∈ Kprod, IsCompact (Φ x) := fun _ _ =>
      isCompact_iff_isCompact_univ.mp (hK_comp i)
    obtain ⟨hM_ne_comp, _, hM_uhc⟩ :=
      berge_maximum_theorem hv_cont hΦ_uhc hΦ_lhc hΦ_ne hΦ_comp
    -- Identify `Subtype.val '' argmaxCorrespondence v Φ x` with `bestResponse K u i x` for `x ∈ Kprod`.
    have hBR_eq : ∀ x ∈ Kprod,
        bestResponse K u i x = Subtype.val '' argmaxCorrespondence v Φ x := by
      intro x hx
      ext y
      simp only [bestResponse, argmaxCorrespondence, IsMaxOn, IsMaxFilter, Filter.eventually_principal,
        mem_image, mem_ofPred_eq, Φ, mem_univ, true_and, Subtype.exists, exists_and_right,
        exists_eq_right, v]
      constructor
      · rintro ⟨hyK, hmax⟩
        exact ⟨hyK, fun z _ => hmax z.1 z.2⟩
      · rintro ⟨hyK, hmax⟩
        exact ⟨hyK, fun z hzK => hmax ⟨z, hzK⟩ trivial⟩
    have hBR_uhc : UpperHemicontinuousOn (bestResponse K u i) Kprod := by
      have himg_uhc : UpperHemicontinuousOn (fun x => Subtype.val '' argmaxCorrespondence v Φ x) Kprod :=
        upperHemicontinuousOn_image hM_uhc continuous_subtype_val
      rw [upperHemicontinuousOn_iff_forall_isOpen] at himg_uhc ⊢
      intro x hx U hU hsub
      have h_ev := himg_uhc x hx U hU (hBR_eq x hx ▸ hsub)
      filter_upwards [h_ev, self_mem_nhdsWithin] with x' hx' hx'K
      rwa [hBR_eq x' hx'K]
    refine ⟨hBR_uhc, ?_, ?_, ?_⟩
    · intro x hx
      rw [hBR_eq x hx]
      exact (hM_ne_comp x hx).1.image Subtype.val
    · intro x hx
      rw [hBR_eq x hx]
      exact (hM_ne_comp x hx).2.image continuous_subtype_val
    · intro x hx
      -- Express `bestResponse K u i x` as a superlevel set of the quasiconcave unilateral payoff.
      let m : ℝ := optimalValue v Φ x
      have hsuper : bestResponse K u i x = {y ∈ K i | m ≤ u i (Function.update x i y)} := by
        have hslice : Continuous (fun y' : K i => v (x, y')) :=
          hv_cont.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hx, trivial⟩)
        have hbdd : BddAbove ((fun y' : K i => v (x, y')) '' Φ x) :=
          ((hΦ_comp x hx).image hslice).bddAbove
        ext y
        rw [hBR_eq x hx, argmaxCorrespondence_eq_of_bddAbove hbdd]
        simp only [mem_image, mem_ofPred_eq, Φ, mem_univ, true_and,
          Subtype.exists, exists_and_right, exists_eq_right, v]
        constructor
        · rintro ⟨hyK, heq⟩
          exact ⟨hyK, le_of_eq heq.symm⟩
        · rintro ⟨hyK, hge⟩
          have hle : u i (Function.update x i y) ≤ m :=
            le_optimalValue_of_continuousOn hv_cont hx (hΦ_comp x hx) (y := ⟨y, hyK⟩) trivial
          exact ⟨hyK, le_antisymm hle hge⟩
      rw [hsuper]
      exact hu_qconc i x hx m
  -- Apply the Kakutani–Fan–Glicksberg theorem to the product best-response correspondence.
  let B : (∀ i, E i) → Set (∀ i, E i) := fun x => Set.univ.pi fun i => bestResponse K u i x
  have hB_uhc : UpperHemicontinuousOn B Kprod :=
    upperHemicontinuousOn_pi (fun i => (hBR_props i).1) (fun i => (hBR_props i).2.2.1)
  have hB_ne : ∀ x ∈ Kprod, (B x).Nonempty := fun x hx =>
    ⟨fun i => ((hBR_props i).2.1 x hx).choose, fun i _ => ((hBR_props i).2.1 x hx).choose_spec⟩
  have hB_conv : ∀ x ∈ Kprod, Convex ℝ (B x) := fun x hx =>
    convex_pi fun i _ => (hBR_props i).2.2.2 x hx
  have hB_closed : ∀ x ∈ Kprod, IsClosed (B x) := fun x hx =>
    isClosed_set_pi fun i _ => ((hBR_props i).2.2.1 x hx).isClosed
  have hB_sub : ∀ x ∈ Kprod, B x ⊆ Kprod := fun x _ y hy i _ => (hy i trivial).1
  obtain ⟨x, hxK, hxB⟩ :=
    kakutani_fan_glicksberg hKprod_ne hKprod_comp hKprod_conv hB_uhc hB_ne hB_conv hB_closed hB_sub
  refine ⟨x, hxK, fun i y hy => ?_⟩
  have hxi : x i ∈ bestResponse K u i x := hxB i trivial
  simpa [Function.update_eq_self] using hxi.2 y hy

/-- Specialization of the Debreu–Glicksberg–Fan theorem to games whose unilateral payoffs are
concave on each player's strategy set. -/
theorem debreu_glicksberg_fan_concave
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {K : ∀ i, Set (E i)}
    (hK_ne : ∀ i, (K i).Nonempty)
    (hK_comp : ∀ i, IsCompact (K i))
    (hK_conv : ∀ i, Convex ℝ (K i))
    {u : ι → (∀ j, E j) → ℝ}
    (hu_cont : ∀ i, ContinuousOn (u i) (Set.univ.pi K))
    (hu_conc : ∀ i, ∀ x ∈ Set.univ.pi K,
      ConcaveOn ℝ (K i) (fun y => u i (Function.update x i y))) :
    ∃ x, IsNashEquilibrium K u x :=
  debreu_glicksberg_fan hK_ne hK_comp hK_conv hu_cont fun i x hx => (hu_conc i x hx).quasiconcaveOn

end DebreuGlicksbergFan

section NashTheorem

/-- A mixed strategy profile assigns to each player `i` a probability distribution
`Convexity.StdSimplex ℝ (S i)` over their pure strategy set `S i`. -/
abbrev MixedProfile {ι : Type*} (S : ι → Type*) := ∀ i, Convexity.StdSimplex ℝ (S i)

/-- Expected payoff to player `i` under a mixed strategy profile `σ`, computed under independent
mixing across players:
`expectedPayoff u i σ = ∑_{s : ∀ j, S j} (∏_j (σ j).weights (s j)) * u i s`. -/
noncomputable def expectedPayoff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ i, Fintype (S i)]
    (u : ι → (∀ j, S j) → ℝ) (i : ι) (σ : MixedProfile S) : ℝ :=
  ∑ s : ∀ j, S j, (∏ j, (σ j).weights (s j)) * u i s

/-- A mixed strategy profile `σ` is a mixed Nash equilibrium if no player can strictly increase
their expected payoff by unilaterally switching to any other mixed strategy. -/
def IsMixedNashEquilibrium {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ i, Fintype (S i)]
    (u : ι → (∀ j, S j) → ℝ) (σ : MixedProfile S) : Prop :=
  ∀ i (τ : Convexity.StdSimplex ℝ (S i)),
    expectedPayoff u i (Function.update σ i τ) ≤ expectedPayoff u i σ

/-- Multilinearity of expected payoff in player `i`'s mixed strategy: deviating to a mixed strategy
`τ` yields the `τ`-weighted average of the payoffs from pure-strategy deviations. -/
theorem expectedPayoff_update_eq_sum_pure
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ i, Fintype (S i)]
    (u : ι → (∀ j, S j) → ℝ) (σ : MixedProfile S) (i : ι)
    (τ : Convexity.StdSimplex ℝ (S i)) :
    expectedPayoff u i (Function.update σ i τ) =
      ∑ a : S i, τ.weights a *
        expectedPayoff u i (Function.update σ i (Convexity.StdSimplex.single a)) := by
  classical
  simp only [expectedPayoff, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hprod_factor : ∀ (ρ : Convexity.StdSimplex ℝ (S i)),
      ∏ j, (Function.update σ i ρ j).weights (s j) =
        ρ.weights (s i) * ∏ j ∈ Finset.univ.erase i, (σ j).weights (s j) := by
    intro ρ
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      simp [hji]
  have hsingle : ∀ a : S i,
      (Convexity.StdSimplex.single (R := ℝ) a).weights (s i) = if a = s i then 1 else 0 := by
    intro a
    simp [Convexity.StdSimplex.single, Finsupp.single_apply]
  rw [hprod_factor τ]
  simp_rw [hprod_factor (Convexity.StdSimplex.single _), hsingle]
  have hsum : ∑ a : S i,
      τ.weights a * ((if a = s i then (1 : ℝ) else 0) *
        (∏ j ∈ Finset.univ.erase i, (σ j).weights (s j)) * u i s) =
      τ.weights (s i) * (∏ j ∈ Finset.univ.erase i, (σ j).weights (s j)) * u i s := by
    rw [Finset.sum_eq_single (s i)]
    · simp [mul_assoc]
    · intro a _ hne
      simp [hne]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  exact hsum.symm

/-- **Pure-Strategy Deviation Characterization of Mixed Nash Equilibria:**
A mixed strategy profile `σ` is a mixed Nash equilibrium if and only if no player can strictly
improve their expected payoff by deviating to any pure strategy `a : S i`. -/
theorem isMixedNashEquilibrium_iff_forall_pure
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ i, Fintype (S i)]
    (u : ι → (∀ j, S j) → ℝ) (σ : MixedProfile S) :
    IsMixedNashEquilibrium u σ ↔
      ∀ i (a : S i),
        expectedPayoff u i (Function.update σ i (Convexity.StdSimplex.single a)) ≤
          expectedPayoff u i σ := by
  constructor
  · intro h i a
    exact h i (Convexity.StdSimplex.single a)
  · intro h i τ
    rw [expectedPayoff_update_eq_sum_pure]
    calc ∑ a : S i, τ.weights a *
            expectedPayoff u i (Function.update σ i (Convexity.StdSimplex.single a))
        ≤ ∑ a : S i, τ.weights a * expectedPayoff u i σ :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h i a) (τ.weights_nonneg a)
      _ = (∑ a : S i, τ.weights a) * expectedPayoff u i σ := (Finset.sum_mul ..).symm
      _ = expectedPayoff u i σ := by rw [τ.total_of_fintype, one_mul]

/-- **Nash's Equilibrium Existence Theorem (Nash 1950, 1951):**
Every finite strategic-form game with finitely many players and finite nonempty pure strategy sets
admits a mixed-strategy Nash equilibrium. -/
theorem nash_equilibrium_exists
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
    (u : ι → (∀ j, S j) → ℝ) :
    ∃ σ : MixedProfile S, IsMixedNashEquilibrium u σ := by
  -- Embed each player's standard simplex into the finite-dimensional normed space `S i → ℝ`.
  let K : ∀ i, Set (S i → ℝ) := fun i =>
    Set.range (fun t : Convexity.StdSimplex ℝ (S i) => (t.weights : S i → ℝ))
  have hK_ne : ∀ i, (K i).Nonempty := fun i =>
    ⟨_, Convexity.StdSimplex.single (Classical.arbitrary (S i)), rfl⟩
  have hK_comp : ∀ i, IsCompact (K i) := fun i =>
    isCompact_range (Convexity.StdSimplex.isClosedEmbedding_toFun_comp_weights ℝ (S i)).continuous
  have hK_conv : ∀ i, Convex ℝ (K i) := by
    intro i
    rw [show K i = (⋂ (a : S i), {f : S i → ℝ | 0 ≤ f a}) ∩ {f : S i → ℝ | ∑ a, f a = 1} from
      Convexity.StdSimplex.range_toFun_comp_weights]
    intro f hf g hg a b ha hb hab
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq] at hf hg ⊢
    refine ⟨fun s => add_nonneg (mul_nonneg ha (hf.1 s)) (mul_nonneg hb (hg.1 s)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hf.2, hg.2, mul_one, hab]
  -- Define the multilinear payoff extension on `∀ j, S j → ℝ`.
  let U : ι → (∀ j, S j → ℝ) → ℝ := fun i x =>
    ∑ s : ∀ j, S j, (∏ j, x j (s j)) * u i s
  have hU_cont : ∀ i, ContinuousOn (U i) (Set.univ.pi K) := by
    intro i
    have hcont : Continuous (U i) := by
      refine continuous_finsetSum Finset.univ fun s _ => ?_
      refine Continuous.mul ?_ continuous_const
      refine continuous_finsetProd Finset.univ fun j _ => ?_
      exact (continuous_apply (s j)).comp (continuous_apply j)
    exact hcont.continuousOn
  have hU_conc : ∀ i, ∀ x ∈ Set.univ.pi K,
      ConcaveOn ℝ (K i) (fun y => U i (Function.update x i y)) := by
    intro i x _
    refine ⟨hK_conv i, fun y₁ _ y₂ _ a b _ _ _ => ?_⟩
    have hlin : U i (Function.update x i (a • y₁ + b • y₂)) =
        a * U i (Function.update x i y₁) + b * U i (Function.update x i y₂) := by
      simp only [U, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hfactor : ∀ y : S i → ℝ,
          ∏ j, Function.update x i y j (s j) =
            y (s i) * ∏ j ∈ Finset.univ.erase i, x j (s j) := by
        intro y
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        congr 1
        · simp
        · refine Finset.prod_congr rfl fun j hj => ?_
          have hji : j ≠ i := Finset.ne_of_mem_erase hj
          simp [hji]
      rw [hfactor (a • y₁ + b • y₂), hfactor y₁, hfactor y₂]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    dsimp only
    rw [hlin]
    simp [smul_eq_mul]
  -- Apply the Debreu–Glicksberg–Fan theorem to obtain an equilibrium in `Set.univ.pi K`.
  obtain ⟨x, hxK, hxEq⟩ :=
    debreu_glicksberg_fan_concave hK_ne hK_comp hK_conv hU_cont hU_conc
  have hex : ∀ i, ∃ t : Convexity.StdSimplex ℝ (S i), (t.weights : S i → ℝ) = x i :=
    fun i => hxK i trivial
  choose σ hσ using hex
  refine ⟨σ, fun i τ => ?_⟩
  have hmem : (τ.weights : S i → ℝ) ∈ K i := ⟨τ, rfl⟩
  have hle := hxEq i (τ.weights : S i → ℝ) hmem
  have heq_left : expectedPayoff u i (Function.update σ i τ) =
      U i (Function.update x i (τ.weights : S i → ℝ)) := by
    simp only [expectedPayoff, U]
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hji : j = i
    · subst hji
      simp
    · simp [hji, hσ j]
  have heq_right : expectedPayoff u i σ = U i x := by
    simp only [expectedPayoff, U]
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun j _ => by rw [hσ j]
  rw [heq_left, heq_right]
  exact hle

end NashTheorem

end TruthMines.Core.GameTheory.NashEquilibrium
