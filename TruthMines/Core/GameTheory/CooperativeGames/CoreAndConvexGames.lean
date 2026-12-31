/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Convex.Hull
public import TruthMines.Core.GameTheory.CooperativeGames.ShapleyValue
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Sequences
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Balanced Games, the Bondareva–Shapley Theorem, and Convex Cooperative Games

This module proves three cornerstone theorems on the core of finite cooperative TU games:

1. **Bondareva–Shapley Theorem** (`bondareva_shapley`; Bondareva 1963; Shapley 1967; Peleg &
   Sudhölter 2007, Theorem 3.1.4; Maschler, Solan & Zamir 2013, Section 17.3):
   A TU game `v` has a nonempty core if and only if it is balanced (`IsBalancedGame v`).
   The sufficiency direction is proved directly via Mathlib's Hahn–Banach separation theorem
   `geometric_hahn_banach_point_closed` applied to the closed convex positive cone
   `{(∑_{S ∋ ·} δ S, ∑_S δ S * v S - r) | δ ≥ 0, δ ∅ = 0, r ≥ 0}` in `(N → ℝ) × ℝ`, followed
   by compactness in the core bounding box.
2. **Shapley's Convex-Game Theorem (1971) & Ichiishi's Converse (1981)**
   (`isConvexGame_iff_forall_marginalVector_mem_core`; Shapley 1971; Ichiishi 1981; Peleg &
   Sudhölter 2007, Section 3.5):
   A TU game `v` is convex (supermodular) if and only if every marginal contribution vector
   `marginalVector v σ` lies in `core v`. Immediate corollaries include nonemptiness of the core
   (`core_nonempty_of_isConvex`), balancedness (`isBalancedGame_of_isConvex`), and membership of
   the Shapley value in the core (`shapleyValue_mem_core_of_isConvex`).
3. **Edmonds–Shapley Core Vertex Theorem** (`core_eq_convexHull_marginalVector`; Edmonds 1970;
   Shapley 1971; Peleg & Sudhölter 2007, Chapter 3):
   For any convex TU game `v`, the core is exactly the convex hull of its marginal contribution
   vectors: `core v = convexHull ℝ (Set.range (marginalVector v))`. The nontrivial inclusion is
   proved via `Set.Finite.isClosed_convexHull`, `geometric_hahn_banach_closed_point`, and Abel
   summation along `Tuple.sort` of the separating functional.

## References

* O. N. Bondareva, *Some applications of linear programming methods to the theory of cooperative
  games*, Problemy Kibernetiki 10 (1963), 119–139.
* L. S. Shapley, *On balanced sets and cores*, Naval Res. Logist. Quart. 14 (1967), 453–460.
* J. Edmonds, *Submodular functions, matroids, and certain polyhedra*, in Combinatorial
  Structures and Their Applications (1970), 69–87.
* L. S. Shapley, *Cores of convex games*, Internat. J. Game Theory 1 (1971), 11–26.
* T. Ichiishi, *Super-modularity: applications to convex games and to the greedy algorithm for LP*,
  J. Econom. Theory 25 (1981), 283–286.
* B. Peleg and P. Sudhölter, *Introduction to the Theory of Cooperative Games*, 2nd ed.,
  Springer (2007), Chapter 3 (Theorem 3.1.4 and Section 3.5).
* M. Maschler, E. Solan, and S. Zamir, *Game Theory*, Cambridge University Press (2013),
  Chapter 17 (Section 17.3).
-/

@[expose] public section

namespace TruthMines.Core.GameTheory.CooperativeGames

section BondarevaShapley

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- A coalition weight function `δ : Finset N → ℝ` is balanced if its weights are nonnegative,
`δ ∅ = 0`, and the weights of coalitions containing each player `i` sum to `1`. -/
def IsBalanced (δ : Finset N → ℝ) : Prop :=
  (∀ S : Finset N, 0 ≤ δ S) ∧ δ ∅ = 0 ∧
    ∀ i : N, ∑ S ∈ Finset.univ.filter (i ∈ ·), δ S = 1

/-- A TU game `v` is balanced if every balanced weight function `δ` satisfies
`∑ S, δ S * v S ≤ v Finset.univ`. -/
def IsBalancedGame (v : TUGame N) : Prop :=
  ∀ δ : Finset N → ℝ, IsBalanced δ → ∑ S : Finset N, δ S * v S ≤ v Finset.univ

private def balancedCone (v : TUGame N) : Set ((N → ℝ) × ℝ) :=
  {p | ∃ (δ : Finset N → ℝ) (r : ℝ),
    (∀ S : Finset N, 0 ≤ δ S) ∧ δ ∅ = 0 ∧ 0 ≤ r ∧
    p.1 = (fun i => ∑ S ∈ Finset.univ.filter (i ∈ ·), δ S) ∧
    p.2 = (∑ S : Finset N, δ S * v S) - r}

private theorem zero_mem_balancedCone (v : TUGame N) : (0 : (N → ℝ) × ℝ) ∈ balancedCone v := by
  refine ⟨0, 0, fun _ => le_rfl, rfl, le_rfl, ?_, ?_⟩
  · ext i; simp
  · simp

private theorem smul_mem_balancedCone {v : TUGame N} {t : ℝ} (ht : 0 ≤ t)
    {p : (N → ℝ) × ℝ} (hp : p ∈ balancedCone v) :
    t • p ∈ balancedCone v := by
  rcases hp with ⟨δ, r, hδ0, hδe, hr0, hp1, hp2⟩
  refine ⟨fun S => t * δ S, t * r, fun S => mul_nonneg ht (hδ0 S), by simp [hδe],
    mul_nonneg ht hr0, ?_, ?_⟩
  · ext i
    change t * p.1 i = _
    rw [hp1, Finset.mul_sum]
  · change t * p.2 = _
    rw [hp2, mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun S _ => ?_
    ring

private theorem convex_balancedCone (v : TUGame N) : Convex ℝ (balancedCone v) := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb _
  rcases hp₁ with ⟨δ₁, r₁, hδ₁, he₁, hr₁, h11, h12⟩
  rcases hp₂ with ⟨δ₂, r₂, hδ₂, he₂, hr₂, h21, h22⟩
  refine ⟨fun S => a * δ₁ S + b * δ₂ S, a * r₁ + b * r₂,
    fun S => add_nonneg (mul_nonneg ha (hδ₁ S)) (mul_nonneg hb (hδ₂ S)),
    by simp [he₁, he₂], add_nonneg (mul_nonneg ha hr₁) (mul_nonneg hb hr₂), ?_, ?_⟩
  · ext i
    change a * p₁.1 i + b * p₂.1 i = _
    rw [h11, h21, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  · change a * p₁.2 + b * p₂.2 = _
    rw [h12, h22]
    have hsum :
        ∑ S : Finset N, (a * δ₁ S + b * δ₂ S) * v S =
          a * ∑ S : Finset N, δ₁ S * v S + b * ∑ S : Finset N, δ₂ S * v S := by
      simp_rw [add_mul, mul_assoc]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hsum]
    ring

private theorem isClosed_balancedCone (v : TUGame N) : IsClosed (balancedCone v) := by
  refine IsSeqClosed.isClosed fun p q hp htend => ?_
  choose δ r hδ0 hδe hr0 hp1 hp2 using hp
  have htend1 : Filter.Tendsto (fun n => (p n).1) Filter.atTop (nhds q.1) :=
    (continuous_fst.tendsto q).comp htend
  have htend2 : Filter.Tendsto (fun n => (p n).2) Filter.atTop (nhds q.2) :=
    (continuous_snd.tendsto q).comp htend
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp htend1 1 zero_lt_one
  let M : ℝ := ‖q.1‖ + 1 + ∑ k ∈ Finset.range K, ‖(p k).1‖
  have hM_nonneg : 0 ≤ M := by
    have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range K, ‖(p k).1‖ :=
      Finset.sum_nonneg fun k _ => norm_nonneg _
    have hq_nonneg : 0 ≤ ‖q.1‖ := norm_nonneg _
    linarith
  have hp1_le : ∀ n : ℕ, ∀ i : N, (p n).1 i ≤ M := by
    intro n i
    by_cases hn : n < K
    · have h1 : (p n).1 i ≤ ‖(p n).1‖ := (le_abs_self _).trans (norm_le_pi_norm (p n).1 i)
      have h2 : ‖(p n).1‖ ≤ ∑ k ∈ Finset.range K, ‖(p k).1‖ :=
        Finset.single_le_sum (f := fun k => ‖(p k).1‖) (fun k _ => norm_nonneg _)
          (Finset.mem_range.mpr hn)
      have hq_nonneg : 0 ≤ ‖q.1‖ := norm_nonneg _
      linarith
    · have hge : K ≤ n := Nat.le_of_not_lt hn
      have hdist : dist (p n).1 q.1 < 1 := hK n hge
      have hdiff : |(p n).1 i - q.1 i| ≤ ‖(p n).1 - q.1‖ := norm_le_pi_norm ((p n).1 - q.1) i
      have hdist_eq : ‖(p n).1 - q.1‖ = dist (p n).1 q.1 := (dist_eq_norm _ _).symm
      have hq : q.1 i ≤ ‖q.1‖ := (le_abs_self _).trans (norm_le_pi_norm q.1 i)
      have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range K, ‖(p k).1‖ :=
        Finset.sum_nonneg fun k _ => norm_nonneg _
      have habs : (p n).1 i - q.1 i ≤ 1 := by
        have := (le_abs_self ((p n).1 i - q.1 i)).trans hdiff
        linarith
      linarith
  have hδ_mem : ∀ n : ℕ, δ n ∈ Set.pi Set.univ fun _ : Finset N => Set.Icc (0 : ℝ) M := by
    intro n S _
    refine ⟨hδ0 n S, ?_⟩
    by_cases hS : S.Nonempty
    · rcases hS with ⟨i, hiS⟩
      have hle1 : δ n S ≤ ∑ T ∈ Finset.univ.filter (i ∈ ·), δ n T :=
        Finset.single_le_sum (fun T _ => hδ0 n T)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hiS⟩)
      have hle2 : ∑ T ∈ Finset.univ.filter (i ∈ ·), δ n T = (p n).1 i := (congr_fun (hp1 n) i).symm
      exact (hle1.trans_eq hle2).trans (hp1_le n i)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS, hδe n]
      exact hM_nonneg
  have hbox_compact : IsCompact (Set.pi Set.univ fun _ : Finset N => Set.Icc (0 : ℝ) M) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨δLim, hδLim_mem, φ, hφ_mono, hδ_tend⟩ := hbox_compact.tendsto_subseq hδ_mem
  have hδ_coord : ∀ S : Finset N, Filter.Tendsto (fun n => δ (φ n) S) Filter.atTop (nhds (δLim S)) :=
    fun S => (tendsto_pi_nhds.mp hδ_tend) S
  have hδLim0 : ∀ S : Finset N, 0 ≤ δLim S := fun S => (hδLim_mem S trivial).1
  have hδLime : δLim ∅ = 0 := by
    have hconst : Filter.Tendsto (fun n => δ (φ n) ∅) Filter.atTop (nhds (0 : ℝ)) := by
      simp_rw [hδe]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique (hδ_coord ∅) hconst
  have hq1 : q.1 = fun i => ∑ S ∈ Finset.univ.filter (i ∈ ·), δLim S := by
    ext i
    have hlim1 : Filter.Tendsto (fun n => (p (φ n)).1 i) Filter.atTop (nhds (q.1 i)) :=
      ((continuous_apply i).tendsto q.1).comp (htend1.comp hφ_mono.tendsto_atTop)
    have hlim2 :
        Filter.Tendsto (fun n => ∑ S ∈ Finset.univ.filter (i ∈ ·), δ (φ n) S) Filter.atTop
          (nhds (∑ S ∈ Finset.univ.filter (i ∈ ·), δLim S)) :=
      tendsto_finsetSum _ fun S _ => hδ_coord S
    have hEq : (fun n => (p (φ n)).1 i) = fun n => ∑ S ∈ Finset.univ.filter (i ∈ ·), δ (φ n) S :=
      funext fun n => congr_fun (hp1 (φ n)) i
    rw [hEq] at hlim1
    exact tendsto_nhds_unique hlim1 hlim2
  let rLim : ℝ := (∑ S : Finset N, δLim S * v S) - q.2
  have hr_tend : Filter.Tendsto (fun n => r (φ n)) Filter.atTop (nhds rLim) := by
    have hEq : (fun n => r (φ n)) = fun n => (∑ S : Finset N, δ (φ n) S * v S) - (p (φ n)).2 := by
      funext n
      linarith [hp2 (φ n)]
    rw [hEq]
    refine Filter.Tendsto.sub ?_ (htend2.comp hφ_mono.tendsto_atTop)
    exact tendsto_finsetSum _ fun S _ => (hδ_coord S).mul tendsto_const_nhds
  have hrLim0 : 0 ≤ rLim := ge_of_tendsto' hr_tend fun n => hr0 (φ n)
  exact ⟨δLim, rLim, hδLim0, hδLime, hrLim0, hq1, by simp [rLim]⟩

private theorem strongDual_prod_apply (f : StrongDual ℝ ((N → ℝ) × ℝ)) (y : N → ℝ) (t : ℝ) :
    f (y, t) = (∑ i : N, y i * f (Pi.single i 1, 0)) + t * f (0, 1) := by
  have hdecomp :
      (y, t) = (∑ i : N, y i • (Pi.single i (1 : ℝ), (0 : ℝ))) + t • ((0 : N → ℝ), (1 : ℝ)) := by
    apply Prod.ext
    · ext j
      simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · simp [Prod.snd_sum]
  conv_lhs => rw [hdecomp]
  rw [map_add, map_sum, map_smul, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul]

private theorem exists_approx_core_of_isBalancedGame [Nonempty N] {v : TUGame N}
    (hv : IsBalancedGame v) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : N → ℝ, (∀ S : Finset N, v S ≤ ∑ i ∈ S, x i) ∧ ∑ i : N, x i ≤ v Finset.univ + ε := by
  let q : (N → ℝ) × ℝ := (fun _ => (1 : ℝ), v Finset.univ + ε)
  have hq_notMem : q ∉ balancedCone v := by
    rintro ⟨δ, r, hδ0, hδe, hr0, hq1, hq2⟩
    have hbal : IsBalanced δ := ⟨hδ0, hδe, fun i => (congr_fun hq1 i).symm⟩
    have hle : ∑ S : Finset N, δ S * v S ≤ v Finset.univ := hv δ hbal
    change v Finset.univ + ε = (∑ S : Finset N, δ S * v S) - r at hq2
    linarith
  obtain ⟨f, c, hfq, hfc⟩ :=
    geometric_hahn_banach_point_closed (convex_balancedCone v) (isClosed_balancedCone v) hq_notMem
  have hc_neg : c < 0 := by
    have h0 := hfc 0 (zero_mem_balancedCone v)
    simpa using h0
  have hf_nonneg : ∀ p ∈ balancedCone v, 0 ≤ f p := by
    intro p hp
    by_contra hlt
    push Not at hlt
    let t : ℝ := (c - 1) / f p
    have ht_pos : 0 < t := div_pos_of_neg_of_neg (by linarith) hlt
    have htp : t • p ∈ balancedCone v := smul_mem_balancedCone ht_pos.le hp
    have hval : f (t • p) = c - 1 := by
      rw [map_smul, smul_eq_mul]
      have hne : f p ≠ 0 := hlt.ne
      dsimp only [t]
      field_simp [hne]
    linarith [hfc (t • p) htp]
  let a : N → ℝ := fun i => f (Pi.single i 1, 0)
  let b : ℝ := f (0, 1)
  have hmem_coal : ∀ S : Finset N, S.Nonempty →
      ((fun i => if i ∈ S then (1 : ℝ) else 0), v S) ∈ balancedCone v := by
    intro S hS
    refine ⟨fun T => if T = S then 1 else 0, 0,
      fun T => by dsimp only; split_ifs <;> norm_num,
      by simp [hS.ne_empty.symm], le_rfl, ?_, ?_⟩
    · ext i
      simp only [Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
    · simp
  have huniv_mem : ((fun _ : N => (1 : ℝ)), v Finset.univ) ∈ balancedCone v := by
    simpa using hmem_coal Finset.univ Finset.univ_nonempty
  have huniv_nonneg : 0 ≤ (∑ i : N, a i) + v Finset.univ * b := by
    have h := hf_nonneg _ huniv_mem
    rw [strongDual_prod_apply] at h
    simpa [a, b] using h
  have hfq_neg : (∑ i : N, a i) + (v Finset.univ + ε) * b < 0 := by
    have h : f q < 0 := hfq.trans hc_neg
    rw [strongDual_prod_apply] at h
    simpa [q, a, b] using h
  have hb_neg : b < 0 := by
    have hmul : ε * b < 0 := by linarith
    exact (mul_neg_iff.mp hmul).resolve_right (fun h => by linarith) |>.2
  have hneg_b_pos : 0 < -b := by linarith
  let x : N → ℝ := fun i => a i / (-b)
  refine ⟨x, fun S => ?_, ?_⟩
  · by_cases hS : S.Nonempty
    · have h := hf_nonneg _ (hmem_coal S hS)
      rw [strongDual_prod_apply] at h
      have hsum :
          ∑ i : N, (if i ∈ S then (1 : ℝ) else 0) * a i = ∑ i ∈ S, a i := by
        simp
      rw [hsum] at h
      have hle : (-b) * v S ≤ ∑ i ∈ S, a i := by linarith
      have hdiv : ∑ i ∈ S, x i = (∑ i ∈ S, a i) / (-b) := by
        simp_rw [x, div_eq_mul_inv]
        rw [← Finset.sum_mul]
      rw [hdiv, le_div_iff₀ hneg_b_pos]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
      simp
  · have hdiv : ∑ i : N, x i = (∑ i : N, a i) / (-b) := by
      simp_rw [x, div_eq_mul_inv]
      rw [← Finset.sum_mul]
    rw [hdiv, div_le_iff₀ hneg_b_pos]
    linarith

/-- **Bondareva–Shapley Theorem** (Bondareva 1963; Shapley 1967; Peleg & Sudhölter 2007,
Theorem 3.1.4; Maschler, Solan & Zamir 2013, Section 17.3):
a finite cooperative TU game `v` has a nonempty core if and only if `v` is balanced. -/
theorem bondareva_shapley (v : TUGame N) :
    (core v).Nonempty ↔ IsBalancedGame v := by
  constructor
  · rintro ⟨x, hx⟩ δ ⟨hδ0, _, hδ1⟩
    calc
      ∑ S : Finset N, δ S * v S
          ≤ ∑ S : Finset N, δ S * ∑ i ∈ S, x i :=
            Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hx.2 S) (hδ0 S)
      _ = ∑ S : Finset N, ∑ i : N, if i ∈ S then δ S * x i else 0 := by
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [Finset.mul_sum, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext i; simp
      _ = ∑ i : N, ∑ S : Finset N, if i ∈ S then δ S * x i else 0 := Finset.sum_comm
      _ = ∑ i : N, (∑ S ∈ Finset.univ.filter (i ∈ ·), δ S) * x i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_filter, Finset.sum_mul]
      _ = ∑ i : N, x i := by simp [hδ1]
      _ = v Finset.univ := hx.1
  · intro hv
    by_cases hN : IsEmpty N
    · refine ⟨fun _ => 0, ?_, fun S => ?_⟩
      · simp
      · have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
        simp [hS]
    · rw [not_isEmpty_iff] at hN
      have hex : ∀ k : ℕ, ∃ x : N → ℝ,
          (∀ S : Finset N, v S ≤ ∑ i ∈ S, x i) ∧
          ∑ i : N, x i ≤ v Finset.univ + 1 / ((k : ℝ) + 1) :=
        fun k => exists_approx_core_of_isBalancedGame hv (by positivity)
      choose x hx_coal hx_sum using hex
      let B : Set (N → ℝ) :=
        Set.pi Set.univ fun i =>
          Set.Icc (v {i}) (v Finset.univ + 1 - ∑ j ∈ Finset.univ.erase i, v {j})
      have hx_mem : ∀ k : ℕ, x k ∈ B := by
        intro k i _
        have hlow : v {i} ≤ x k i := by simpa using hx_coal k {i}
        have hsum_eq : x k i + ∑ j ∈ Finset.univ.erase i, x k j = ∑ j : N, x k j :=
          Finset.add_sum_erase _ _ (Finset.mem_univ i)
        have hothers : ∑ j ∈ Finset.univ.erase i, v {j} ≤ ∑ j ∈ Finset.univ.erase i, x k j :=
          Finset.sum_le_sum fun j _ => by simpa using hx_coal k {j}
        have hinv_le : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith [Nat.cast_nonneg (α := ℝ) k]
        exact ⟨hlow, by linarith [hx_sum k]⟩
      have hB_compact : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
      obtain ⟨u, _, φ, hφ_mono, hu_tend⟩ := hB_compact.tendsto_subseq hx_mem
      have hu_coord : ∀ i : N, Filter.Tendsto (fun k => x (φ k) i) Filter.atTop (nhds (u i)) :=
        fun i => (tendsto_pi_nhds.mp hu_tend) i
      have hu_coal : ∀ S : Finset N, v S ≤ ∑ i ∈ S, u i := by
        intro S
        have hlim :
            Filter.Tendsto (fun k => ∑ i ∈ S, x (φ k) i) Filter.atTop (nhds (∑ i ∈ S, u i)) :=
          tendsto_finsetSum S fun i _ => hu_coord i
        exact ge_of_tendsto' hlim fun k => hx_coal (φ k) S
      have hu_sum_le : ∑ i : N, u i ≤ v Finset.univ := by
        have hlim1 :
            Filter.Tendsto (fun k => ∑ i : N, x (φ k) i) Filter.atTop (nhds (∑ i : N, u i)) :=
          tendsto_finsetSum Finset.univ fun i _ => hu_coord i
        have hlim2 :
            Filter.Tendsto (fun k => v Finset.univ + 1 / (((φ k : ℕ) : ℝ) + 1)) Filter.atTop
              (nhds (v Finset.univ)) := by
          have h0 :
              Filter.Tendsto (fun k : ℕ => (1 : ℝ) / (((φ k : ℕ) : ℝ) + 1)) Filter.atTop
                (nhds (0 : ℝ)) :=
            tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
          simpa using tendsto_const_nhds.add h0
        exact le_of_tendsto_of_tendsto' hlim1 hlim2 fun k => hx_sum (φ k)
      exact ⟨u, le_antisymm hu_sum_le (hu_coal Finset.univ), hu_coal⟩

end BondarevaShapley

section ConvexGames

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- A TU game `v` is convex (supermodular) if `v S + v T ≤ v (S ∪ T) + v (S ∩ T)` for all
coalitions `S` and `T`. -/
def IsConvexGame (v : TUGame N) : Prop :=
  ∀ S T : Finset N, v S + v T ≤ v (S ∪ T) + v (S ∩ T)

/-- Characterization of convex games via increasing marginal contributions (snowballing):
`v` is convex iff adding `i` to a larger coalition yields a weakly larger marginal gain. -/
theorem isConvexGame_iff_marginal_mono (v : TUGame N) :
    IsConvexGame v ↔
      ∀ S T : Finset N, S ⊆ T → ∀ i : N, i ∉ T → v (insert i S) - v S ≤ v (insert i T) - v T := by
  constructor
  · intro hv S T hST i hiT
    have hunion : insert i S ∪ T = insert i T := by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro ((rfl | hxS) | hxT)
        · exact Or.inl rfl
        · exact Or.inr (hST hxS)
        · exact Or.inr hxT
      · rintro (rfl | hxT)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr hxT
    have hinter : insert i S ∩ T = S := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hxS, hxT⟩
        · exact absurd hxT hiT
        · exact hxS
      · exact fun hxS => ⟨Or.inr hxS, hST hxS⟩
    have h := hv (insert i S) T
    rw [hunion, hinter] at h
    linarith
  · intro hmono
    have hadd : ∀ U A B : Finset N, A ⊆ B → Disjoint U B →
        v (A ∪ U) - v A ≤ v (B ∪ U) - v B := by
      intro U
      induction U using Finset.induction_on with
      | empty => intro A B _ _; simp
      | insert i U hiU ih =>
        intro A B hAB hdisj
        have hiB : i ∉ B := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self i U)
        have hdisjU : Disjoint U B := hdisj.mono_left (Finset.subset_insert i U)
        have hstep1 := ih A B hAB hdisjU
        have hsub : A ∪ U ⊆ B ∪ U := Finset.union_subset_union_left hAB
        have hiBU : i ∉ B ∪ U := by
          simp [hiB, hiU]
        have hstep2 := hmono (A ∪ U) (B ∪ U) hsub i hiBU
        rw [Finset.union_insert, Finset.union_insert]
        linarith
    intro S T
    have h := hadd (S \ T) (S ∩ T) T Finset.inter_subset_right Finset.sdiff_disjoint
    have h1 : (S ∩ T) ∪ (S \ T) = S := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      by_cases hxT : x ∈ T <;> simp [hxT]
    have h2 : T ∪ (S \ T) = S ∪ T := by
      rw [Finset.union_comm, Finset.sdiff_union_self_eq_union]
    rw [h1, h2] at h
    linarith

/-- **Shapley's Convex-Game Theorem (1971)**: in a convex TU game, every marginal contribution
vector belongs to the core. -/
theorem marginalVector_mem_core_of_isConvex {v : TUGame N} (hv : IsConvexGame v)
    (σ : Fin (Fintype.card N) ≃ N) :
    marginalVector v σ ∈ core v := by
  have hmono := (isConvexGame_iff_marginal_mono v).mp hv
  refine ⟨sum_marginalVector v σ, fun S => ?_⟩
  have hind : ∀ m : ℕ, m ≤ Fintype.card N →
      v (S ∩ initialSegment σ m) ≤ ∑ i ∈ S ∩ initialSegment σ m, marginalVector v σ i := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hmLt : m < Fintype.card N := Nat.lt_of_succ_le hm
      let k : Fin (Fintype.card N) := ⟨m, hmLt⟩
      have hins : initialSegment σ (m + 1) = insert (σ k) (initialSegment σ m) :=
        (insert_initialSegment σ k).symm
      have hnotMem : σ k ∉ initialSegment σ m := notMem_initialSegment_apply σ k
      have hih := ih (Nat.le_of_lt hmLt)
      rw [hins]
      by_cases hpS : σ k ∈ S
      · have hinter :
            S ∩ insert (σ k) (initialSegment σ m) = insert (σ k) (S ∩ initialSegment σ m) := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨hxS, rfl | hxI⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hxS, hxI⟩
          · rintro (rfl | ⟨hxS, hxI⟩)
            · exact ⟨hpS, Or.inl rfl⟩
            · exact ⟨hxS, Or.inr hxI⟩
        have hnotMem' : σ k ∉ S ∩ initialSegment σ m := fun h => hnotMem (Finset.mem_inter.mp h).2
        rw [hinter, Finset.sum_insert hnotMem']
        have hmarg_le := hmono (S ∩ initialSegment σ m) (initialSegment σ m)
          Finset.inter_subset_right (σ k) hnotMem
        have hmv : marginalVector v σ (σ k) =
            v (insert (σ k) (initialSegment σ m)) - v (initialSegment σ m) := by
          rw [marginalVector_apply v σ k, hins]
        linarith
      · have hinter :
            S ∩ insert (σ k) (initialSegment σ m) = S ∩ initialSegment σ m := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨hxS, rfl | hxI⟩
            · exact absurd hxS hpS
            · exact ⟨hxS, hxI⟩
          · exact fun ⟨hxS, hxI⟩ => ⟨hxS, Or.inr hxI⟩
        rw [hinter]
        exact hih
  simpa using hind (Fintype.card N) le_rfl

/-- **Shapley (1971) & Ichiishi (1981) Characterization of Convex Games**:
a TU game `v` is convex if and only if every marginal contribution vector `marginalVector v σ`
lies in `core v`. -/
theorem isConvexGame_iff_forall_marginalVector_mem_core (v : TUGame N) :
    IsConvexGame v ↔ ∀ σ : Fin (Fintype.card N) ≃ N, marginalVector v σ ∈ core v := by
  constructor
  · exact marginalVector_mem_core_of_isConvex
  · intro hcore S T
    let n : ℕ := Fintype.card N
    let e : Fin n ≃ N := (Fintype.equivFin N).symm
    let rank : N → ℕ :=
      fun i => if i ∈ S ∩ T then 0 else if i ∈ S then 1 else if i ∈ T then 2 else 3
    let σ : Fin n ≃ N := (Tuple.sort (rank ∘ e)).trans e
    have hmono : Monotone (rank ∘ σ) := by
      have hcomp : rank ∘ σ = (rank ∘ e) ∘ Tuple.sort (rank ∘ e) := rfl
      rw [hcomp]
      exact Tuple.monotone_sort (rank ∘ e)
    have hseg : ∀ (A : Finset N) (t : ℕ), (∀ i : N, i ∈ A ↔ rank i ≤ t) →
        initialSegment σ A.card = A := by
      intro A t hA
      have hcard : (Finset.univ.filter (fun k : Fin n => (rank ∘ σ) k ≤ t)).card = A.card := by
        refine Finset.card_bij (fun k _ => σ k) ?_ ?_ ?_
        · intro k hk
          exact (hA (σ k)).mpr (Finset.mem_filter.mp hk).2
        · intro k₁ _ k₂ _ hEq; exact σ.injective hEq
        · intro i hi
          refine ⟨σ.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, σ.apply_symm_apply i⟩
          simpa [Function.comp] using (hA i).mp hi
      ext i
      rw [mem_initialSegment, hA i]
      have hlt := Tuple.lt_card_le_iff_apply_le_of_monotone (j := σ.symm i) (a := t) hmono
      rw [hcard] at hlt
      simpa [Function.comp, Fin.lt_def] using hlt
    have hST_inter : initialSegment σ (S ∩ T).card = S ∩ T := by
      refine hseg (S ∩ T) 0 fun i => ?_
      simp only [rank]
      split_ifs <;> simp_all
    have hS_seg : initialSegment σ S.card = S := by
      refine hseg S 1 fun i => ?_
      simp only [rank, Finset.mem_inter]
      split_ifs <;> simp_all
    have hST_union : initialSegment σ (S ∪ T).card = S ∪ T := by
      refine hseg (S ∪ T) 2 fun i => ?_
      simp only [rank, Finset.mem_inter, Finset.mem_union]
      split_ifs <;> simp_all
    have hsum_inter : ∑ i ∈ S ∩ T, marginalVector v σ i = v (S ∩ T) := by
      rw [← hST_inter, sum_marginalVector_initialSegment v σ (Finset.card_le_univ _)]
    have hsum_S : ∑ i ∈ S, marginalVector v σ i = v S := by
      rw [← hS_seg, sum_marginalVector_initialSegment v σ (Finset.card_le_univ _)]
    have hsum_union : ∑ i ∈ S ∪ T, marginalVector v σ i = v (S ∪ T) := by
      rw [← hST_union, sum_marginalVector_initialSegment v σ (Finset.card_le_univ _)]
    have hT_le : v T ≤ ∑ i ∈ T, marginalVector v σ i := (hcore σ).2 T
    have hinc := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := marginalVector v σ)
    linarith

/-- Every convex TU game has a nonempty core. -/
theorem core_nonempty_of_isConvex {v : TUGame N} (hv : IsConvexGame v) :
    (core v).Nonempty :=
  ⟨marginalVector v (Fintype.equivFin N).symm,
    marginalVector_mem_core_of_isConvex hv (Fintype.equivFin N).symm⟩

/-- Every convex TU game is balanced. -/
theorem isBalancedGame_of_isConvex {v : TUGame N} (hv : IsConvexGame v) :
    IsBalancedGame v :=
  (bondareva_shapley v).mp (core_nonempty_of_isConvex hv)

/-- **Shapley (1971)**: the Shapley value of a convex TU game lies in the core. -/
theorem shapleyValue_mem_core_of_isConvex {v : TUGame N} (hv : IsConvexGame v) :
    shapleyValue v ∈ core v := by
  refine ⟨isEfficient_shapleyValue v, fun S => ?_⟩
  by_cases hN : IsEmpty N
  · have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
    simp [hS]
  · rw [not_isEmpty_iff] at hN
    have hsum :
        ∑ i ∈ S, shapleyValue v i =
          (1 / ((Fintype.card N).factorial : ℝ)) *
            ∑ σ : Fin (Fintype.card N) ≃ N, ∑ i ∈ S, marginalVector v σ i := by
      simp_rw [shapleyValue_eq_avg_marginalVector]
      rw [← Finset.mul_sum, Finset.sum_comm]
    rw [hsum]
    have hle :
        ∑ σ : Fin (Fintype.card N) ≃ N, v S ≤
          ∑ σ : Fin (Fintype.card N) ≃ N, ∑ i ∈ S, marginalVector v σ i :=
      Finset.sum_le_sum fun σ _ => (marginalVector_mem_core_of_isConvex hv σ).2 S
    have hconst :
        (1 / ((Fintype.card N).factorial : ℝ)) *
          ∑ _σ : Fin (Fintype.card N) ≃ N, v S = v S := by
      have hcard : Fintype.card (Fin (Fintype.card N) ≃ N) = (Fintype.card N).factorial := by
        rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) (Fintype.equivFin N)),
          Fintype.card_perm, Fintype.card_fin]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      have hne : ((Fintype.card N).factorial : ℝ) ≠ 0 := by positivity
      field_simp [hne]
    have hpos : (0 : ℝ) ≤ 1 / ((Fintype.card N).factorial : ℝ) := by positivity
    calc
      v S = (1 / ((Fintype.card N).factorial : ℝ)) *
          ∑ _σ : Fin (Fintype.card N) ≃ N, v S := hconst.symm
      _ ≤ (1 / ((Fintype.card N).factorial : ℝ)) *
          ∑ σ : Fin (Fintype.card N) ≃ N, ∑ i ∈ S, marginalVector v σ i :=
        mul_le_mul_of_nonneg_left hle hpos

private theorem strongDual_pi_apply (f : StrongDual ℝ (N → ℝ)) (y : N → ℝ) :
    f y = ∑ i : N, y i * f (Pi.single i 1) := by
  have hdecomp : y = ∑ i : N, y i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hdecomp]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul]

private theorem abel_summation (r : ℕ) (a Y : ℕ → ℝ) (hY0 : Y 0 = 0) :
    ∑ k ∈ Finset.range (r + 1), a k * (Y (k + 1) - Y k) =
      a r * Y (r + 1) - ∑ k ∈ Finset.range r, (a (k + 1) - a k) * Y (k + 1) := by
  induction r with
  | zero =>
    simp [hY0]
  | succ r ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

/-- **Edmonds–Shapley Core Vertex Theorem** (Edmonds 1970; Shapley 1971; Peleg & Sudhölter 2007,
Chapter 3): for a convex TU game `v`, the core is equal to the convex hull of the set of all
marginal contribution vectors `marginalVector v σ`. -/
theorem core_eq_convexHull_marginalVector {v : TUGame N} (hv : IsConvexGame v) :
    core v = convexHull ℝ (Set.range (marginalVector v)) := by
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    by_contra hx_notMem
    have hfin : (Set.range (marginalVector v)).Finite := Set.finite_range _
    have hclosed : IsClosed (convexHull ℝ (Set.range (marginalVector v))) :=
      hfin.isClosed_convexHull ℝ
    obtain ⟨f, u, hfu_lt, hux⟩ :=
      geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hclosed hx_notMem
    by_cases hN : IsEmpty N
    · let σ : Fin (Fintype.card N) ≃ N := (Fintype.equivFin N).symm
      have hEq : x = marginalVector v σ := funext fun i => IsEmpty.elim hN i
      have hmem : marginalVector v σ ∈ convexHull ℝ (Set.range (marginalVector v)) :=
        subset_convexHull ℝ _ ⟨σ, rfl⟩
      exact hx_notMem (hEq ▸ hmem)
    · rw [not_isEmpty_iff] at hN
      let n : ℕ := Fintype.card N
      have hn_pos : 0 < n := Fintype.card_pos
      obtain ⟨r, hr⟩ : ∃ r : ℕ, n = r + 1 := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
      let c : N → ℝ := fun i => f (Pi.single i 1)
      let e : Fin n ≃ N := (Fintype.equivFin N).symm
      let σ : Fin n ≃ N := (Tuple.sort (c ∘ e)).trans e
      have hc_mono : Monotone (c ∘ σ) := by
        have hcomp : c ∘ σ = (c ∘ e) ∘ Tuple.sort (c ∘ e) := rfl
        rw [hcomp]
        exact Tuple.monotone_sort (c ∘ e)
      let a : ℕ → ℝ := fun k => if hk : k < n then c (σ ⟨k, hk⟩) else 0
      let evalPartial : (N → ℝ) → ℕ → ℝ := fun y k => ∑ i ∈ initialSegment σ k, y i
      have hfy : ∀ y : N → ℝ,
          f y = a r * evalPartial y (r + 1) -
            ∑ k ∈ Finset.range r, (a (k + 1) - a k) * evalPartial y (k + 1) := by
        intro y
        rw [strongDual_pi_apply]
        have hreindex :
            ∑ i : N, y i * c i = ∑ k : Fin n, y (σ k) * c (σ k) :=
          (Equiv.sum_comp σ fun i => y i * c i).symm
        have hrange :
            ∑ k : Fin n, y (σ k) * c (σ k) =
              ∑ k ∈ Finset.range (r + 1), a k * (evalPartial y (k + 1) - evalPartial y k) := by
          rw [← Fin.sum_univ_eq_sum_range (n := r + 1)]
          let eFin : Fin n ≃ Fin (r + 1) := finCongr hr
          rw [← Equiv.sum_comp eFin.symm]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hkLt : k.1 < n := by omega
          have hfin_eq : eFin.symm k = ⟨k.1, hkLt⟩ := by ext; simp [eFin]
          have ha_k : a k.1 = c (σ ⟨k.1, hkLt⟩) := by simp [a, hkLt]
          have hdiff : evalPartial y (k.1 + 1) - evalPartial y k.1 = y (σ ⟨k.1, hkLt⟩) := by
            dsimp only [evalPartial]
            rw [← insert_initialSegment σ ⟨k.1, hkLt⟩,
              Finset.sum_insert (notMem_initialSegment_apply σ ⟨k.1, hkLt⟩)]
            ring
          rw [hfin_eq, ha_k, hdiff, mul_comm]
        rw [hreindex, hrange]
        exact abel_summation r a (evalPartial y) (by simp [evalPartial])
      have hfx_le : f x ≤ f (marginalVector v σ) := by
        rw [hfy x, hfy (marginalVector v σ)]
        have htop_x : evalPartial x (r + 1) = v Finset.univ := by
          dsimp only [evalPartial]
          rw [← hr, initialSegment_card σ, hx.1]
        have htop_m : evalPartial (marginalVector v σ) (r + 1) = v Finset.univ := by
          dsimp only [evalPartial]
          rw [← hr, initialSegment_card σ, sum_marginalVector v σ]
        rw [htop_x, htop_m]
        have hsum_le :
            ∑ k ∈ Finset.range r, (a (k + 1) - a k) * evalPartial (marginalVector v σ) (k + 1) ≤
              ∑ k ∈ Finset.range r, (a (k + 1) - a k) * evalPartial x (k + 1) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkLt : k < r := Finset.mem_range.mp hk
          have hk1_lt : k + 1 < n := by omega
          have hk_lt : k < n := by omega
          have hda_nonneg : 0 ≤ a (k + 1) - a k := by
            simp only [a, hk1_lt, hk_lt, ↓reduceDIte]
            have hle : (⟨k, hk_lt⟩ : Fin n) ≤ ⟨k + 1, hk1_lt⟩ := by
              simp [Fin.le_def]
            have hc_le : c (σ ⟨k, hk_lt⟩) ≤ c (σ ⟨k + 1, hk1_lt⟩) := hc_mono hle
            linarith
          have hY_le : evalPartial (marginalVector v σ) (k + 1) ≤ evalPartial x (k + 1) := by
            dsimp only [evalPartial]
            rw [sum_marginalVector_initialSegment v σ (by omega)]
            exact hx.2 (initialSegment σ (k + 1))
          exact mul_le_mul_of_nonneg_left hY_le hda_nonneg
        linarith
      have hm_lt : f (marginalVector v σ) < f x :=
        (hfu_lt (marginalVector v σ) (subset_convexHull ℝ _ ⟨σ, rfl⟩)).trans hux
      linarith
  · refine convexHull_min ?_ (convex_core v)
    rintro y ⟨σ, rfl⟩
    exact marginalVector_mem_core_of_isConvex hv σ

end ConvexGames

end TruthMines.Core.GameTheory.CooperativeGames
