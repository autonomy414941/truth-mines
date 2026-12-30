module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import TruthMines.Core.Combinatorics.AhlswedeKatona
public import TruthMines.Core.Combinatorics.LovaszLocalLemma
public import TruthMines.Results.ReedLocalSparsity.Defs

/-!
# Priority Independent-Set Sampler and Uniform Local-Sparsity Ratio Theorem

Finite-product formalization of priority independent-set sampling on `Δ`-regular locally `σ`-sparse
graphs, resolving the pair/triple priority-direction and triple-intersection issues in Claims 2.4
and 2.5 of Hurley, de Joannis de Verclos, and Kang (`arXiv:2007.07874`) and combining `Δ₈`
triple-to-pair cancellation with `AhlswedeKatona.lean` to achieve `prioSaving σ`:

* `PrioritySpace W k Q`: finite uniform product space `Π _ : W, Fin k × Fin Q` with activation
  probability `1 / k` (`γ = Δ / k`) and discrete priority resolution `Q`.
* `inIndepSet H ω v`: vertex `v` is activated and strictly out-prioritizes every activated
  neighbor in `H`.
* `exists_noOutsideCommonNeighbor_regular`: exact bijective coordinate-swap reduction (Claim 2.3)
  eliminating external common neighbors of `N_H(r)` while preserving `Δ`-regularity, neighborhood
  edge count, `𝔼[|I ∩ N_H(r)|]`, and non-decreasing `ℙ(I ∩ N_H(r) ≠ ∅)` with zero approximation
  error.
* `single_vertex_inIndepSet_prob_bounds`, `pair_inIndepSet_prob_ge`, `triple_inIndepSet_prob_le`:
  calculus-free finite-`γ`, discrete-`Q` moment bounds proved via telescoping exponential sums.
* `delta8_triple_to_pair_le` and `priority_indep_nhbd_ratio_le_uniform`: `σ`-uniform independent
  set ratio bound `ℙ(I ∩ N_H(r) ≠ ∅) ≤ (1 - prioSaving σ + ι) * 𝔼[|I ∩ N_H(r)|]`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.ReedLocalSparsity

open Finset
open scoped Classical
open TruthMines.Core.Combinatorics.ProbabilisticCombinatorics
open TruthMines.Core.Combinatorics.ExtremalGraphTheory

private lemma mul_le_one_of_le_one {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    a * b ≤ 1 := by
  nlinarith

private lemma sq_le_sq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a ^ 2 ≤ b ^ 2 := by
  nlinarith

section PriorityModel

/-- Per-vertex random coordinate `(activation, priority) ∈ Fin k × Fin Q`. -/
abbrev PriorityCoord (k Q : ℕ) : Type := Fin k × Fin Q

/-- Uniform finite product space over `W` for priority independent-set sampling. -/
abbrev PrioritySpace (W : Type*) (k Q : ℕ) : Type _ := Π _ : W, PriorityCoord k Q

theorem nonempty_priorityCoord {k Q : ℕ} (hk : 0 < k) (hQ : 0 < Q) :
    Nonempty (PriorityCoord k Q) :=
  ⟨(⟨0, hk⟩, ⟨0, hQ⟩)⟩

/-- Vertex `v` is activated in `ω` when its `Fin k` coordinate has value `0`. -/
def isAct {W : Type*} {k Q : ℕ} (ω : PrioritySpace W k Q) (v : W) : Prop :=
  (ω v).1.1 = 0

/-- Priority value `prio ω v ∈ {0, ..., Q - 1}` of vertex `v` in `ω`. -/
def prio {W : Type*} {k Q : ℕ} (ω : PrioritySpace W k Q) (v : W) : ℕ :=
  (ω v).2.1

/-- Vertex `v` enters the sampled independent set `I(H, ω)` iff `v` is activated and has strictly
larger priority than every activated neighbor of `v` in `H`. -/
def inIndepSet {W : Type*} (H : SimpleGraph W) {k Q : ℕ}
    (ω : PrioritySpace W k Q) (v : W) : Prop :=
  isAct ω v ∧ ∀ u : W, H.Adj v u → isAct ω u → prio ω u < prio ω v

/-- `inIndepSet H ω` always defines an independent set of `H`. -/
lemma inIndepSet_not_adj {W : Type*} (H : SimpleGraph W) {k Q : ℕ}
    (ω : PrioritySpace W k Q) {u v : W}
    (hu : inIndepSet H ω u) (hv : inIndepSet H ω v) : ¬ H.Adj u v := by
  intro hadj
  have h1 : prio ω v < prio ω u := hu.2 v hadj hv.1
  have h2 : prio ω u < prio ω v := hv.2 u (H.adj_symm hadj) hu.1
  omega

/-- Locality of `inIndepSet H ω v`: depends only on `insert v (H.neighborFinset v)`. -/
lemma inIndepSet_dependsOnCoords {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {k Q : ℕ} (v : W) :
    DependsOn (fun ω : PrioritySpace W k Q => inIndepSet H ω v)
      (insert v (H.neighborFinset v) : Finset W) := by
  intro ω₁ ω₂ hω
  have hv : ω₁ v = ω₂ v := hω v (Finset.mem_insert_self v _)
  have hN : ∀ u : W, H.Adj v u → ω₁ u = ω₂ u := fun u hadj =>
    hω u (Finset.mem_insert_of_mem ((H.mem_neighborFinset v u).mpr hadj))
  apply propext
  dsimp only
  unfold inIndepSet isAct prio
  rw [hv]
  exact and_congr_right fun _ => forall_congr' fun u => imp_congr_right fun hadj => by
    rw [hN u hadj]

/-- Number of sampled independent-set vertices in `N_H(r)`, as a real random variable. -/
noncomputable def indepNhbdCount {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {k Q : ℕ} (r : W)
    (ω : PrioritySpace W k Q) : ℝ :=
  (((H.neighborFinset r).filter (fun v => inIndepSet H ω v)).card : ℝ)

/-- Event `I(H, ω) ∩ N_H(r) ≠ ∅`. -/
def indepNhbdNonempty {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {k Q : ℕ} (r : W)
    (ω : PrioritySpace W k Q) : Prop :=
  ∃ v ∈ H.neighborFinset r, inIndepSet H ω v

/-- Degree-3 Bonferroni upper bound for any natural number `m`:
`1_{m ≥ 1} ≤ m - m(m - 1)/2 + m(m - 1)(m - 2)/6`. -/
private lemma ind_pos_le_bonferroni3 (m : ℕ) :
    (if 1 ≤ m then (1 : ℝ) else 0) ≤
      (m : ℝ) - (m : ℝ) * ((m : ℝ) - 1) / 2 +
        (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / 6 := by
  rcases lt_or_ge m 3 with hlt | hge
  · interval_cases m <;> norm_num
  · rw [ite_eq_left (by omega)]
    have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hge
    have hid :
        (m : ℝ) - (m : ℝ) * ((m : ℝ) - 1) / 2 +
          (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / 6 - 1 =
        ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3) / 6 := by ring
    have hnn : 0 ≤ ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3) / 6 := by
      have : 0 ≤ (m : ℝ) - 1 := by linarith
      have : 0 ≤ (m : ℝ) - 2 := by linarith
      have : 0 ≤ (m : ℝ) - 3 := by linarith
      positivity
    linarith

/-- Ordered-sum Bonferroni inequality for `indepNhbdNonempty H r`:
since `inIndepSet H ω` is an independent set, every pair/triple of distinct elements in
`N_H(r) ∩ I(H, ω)` is automatically pairwise non-adjacent in `H`. -/
lemma unifProb_indepNhbdNonempty_le_bonferroni {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {k Q : ℕ} (r : W) :
    let Nr := H.neighborFinset r
    unifProb (fun ω : PrioritySpace W k Q => indepNhbdNonempty H r ω) ≤
      Finset.expect Finset.univ (fun ω : PrioritySpace W k Q => indepNhbdCount H r ω) -
      (1 / 2 : ℝ) * ∑ u ∈ Nr, ∑ v ∈ Nr,
        (if u ≠ v ∧ ¬ H.Adj u v then (1 : ℝ) else 0) *
          unifProb (fun ω : PrioritySpace W k Q => inIndepSet H ω u ∧ inIndepSet H ω v) +
      (1 / 6 : ℝ) * ∑ u ∈ Nr, ∑ v ∈ Nr, ∑ w ∈ Nr,
        (if u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ ¬ H.Adj u v ∧ ¬ H.Adj u w ∧ ¬ H.Adj v w then (1 : ℝ) else 0) *
          unifProb (fun ω : PrioritySpace W k Q =>
            inIndepSet H ω u ∧ inIndepSet H ω v ∧ inIndepSet H ω w) := by
  intro Nr
  have hpoint : ∀ ω : PrioritySpace W k Q,
      (if indepNhbdNonempty H r ω then (1 : ℝ) else 0) ≤
        indepNhbdCount H r ω -
        (1 / 2 : ℝ) * ∑ u ∈ Nr, ∑ v ∈ Nr,
          (if u ≠ v ∧ ¬ H.Adj u v then (1 : ℝ) else 0) *
            (if inIndepSet H ω u ∧ inIndepSet H ω v then 1 else 0) +
        (1 / 6 : ℝ) * ∑ u ∈ Nr, ∑ v ∈ Nr, ∑ w ∈ Nr,
          (if u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ ¬ H.Adj u v ∧ ¬ H.Adj u w ∧ ¬ H.Adj v w then (1 : ℝ) else 0) *
            (if inIndepSet H ω u ∧ inIndepSet H ω v ∧ inIndepSet H ω w then 1 else 0) := by
    intro ω
    let F : Finset W := Nr.filter (fun v => inIndepSet H ω v)
    let m : ℕ := F.card
    have hF_sub : F ⊆ Nr := Finset.filter_subset _ _
    have hsub_in : ∀ S : Finset W, S ⊆ Nr →
        (∑ x ∈ Nr, if x ∈ S then (1 : ℝ) else 0) = (S.card : ℝ) := by
      intro S hS
      rw [Finset.sum_boole]
      have hfil : Nr.filter (fun x => x ∈ S) = S := by
        ext x; simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hS h, h⟩⟩
      rw [hfil]
    have hnonempty_iff : indepNhbdNonempty H r ω ↔ 1 ≤ m := by
      dsimp only [indepNhbdNonempty, m, F, Nr]
      rw [Finset.one_le_card, Finset.Nonempty]
      simp only [Finset.mem_filter]
    have hlhs : (if indepNhbdNonempty H r ω then (1 : ℝ) else 0) =
        (if 1 ≤ m then (1 : ℝ) else 0) := by
      by_cases h : 1 ≤ m
      · rw [ite_eq_left (hnonempty_iff.mpr h), ite_eq_left h]
      · rw [ite_eq_right (fun hc => h (hnonempty_iff.mp hc)), ite_eq_right h]
    have hm1 : indepNhbdCount H r ω = (m : ℝ) := rfl
    have hpair :
        (∑ u ∈ Nr, ∑ v ∈ Nr,
          (if u ≠ v ∧ ¬ H.Adj u v then (1 : ℝ) else 0) *
            (if inIndepSet H ω u ∧ inIndepSet H ω v then 1 else 0)) =
        (m : ℝ) * ((m : ℝ) - 1) := by
      have hterm2 : ∀ u ∈ Nr, ∀ v ∈ Nr,
          (if u ≠ v ∧ ¬ H.Adj u v then (1 : ℝ) else 0) *
            (if inIndepSet H ω u ∧ inIndepSet H ω v then 1 else 0) =
          if u ∈ F ∧ v ∈ F.erase u then 1 else 0 := by
        intro u hu v hv
        by_cases hI : inIndepSet H ω u ∧ inIndepSet H ω v
        · have hnadj : ¬ H.Adj u v := inIndepSet_not_adj H ω hI.1 hI.2
          have huF : u ∈ F := Finset.mem_filter.mpr ⟨hu, hI.1⟩
          have hvF : v ∈ F := Finset.mem_filter.mpr ⟨hv, hI.2⟩
          by_cases hne : u = v
          · subst hne; simp [Finset.mem_erase]
          · have hv_er : v ∈ F.erase u := Finset.mem_erase.mpr ⟨Ne.symm hne, hvF⟩
            simp only [hne, ne_eq, not_false_eq_true, hnadj, and_self, hI.1, hI.2,
              huF, hv_er, ↓reduceIte, mul_one]
        · have hnotF : ¬ (u ∈ F ∧ v ∈ F.erase u) := by
            rintro ⟨huF, hv_er⟩
            have hvF := (Finset.mem_erase.mp hv_er).2
            exact hI ⟨(Finset.mem_filter.mp huF).2, (Finset.mem_filter.mp hvF).2⟩
          simp only [hI, hnotF, ↓reduceIte, mul_zero]
      calc
        (∑ u ∈ Nr, ∑ v ∈ Nr,
            (if u ≠ v ∧ ¬ H.Adj u v then (1 : ℝ) else 0) *
              (if inIndepSet H ω u ∧ inIndepSet H ω v then 1 else 0))
            = ∑ u ∈ Nr, ∑ v ∈ Nr, if u ∈ F ∧ v ∈ F.erase u then (1 : ℝ) else 0 :=
              Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => hterm2 u hu v hv
        _ = ∑ u ∈ F, ((F.erase u).card : ℝ) := by
              have h1 : ∀ u ∈ Nr,
                  (∑ v ∈ Nr, if u ∈ F ∧ v ∈ F.erase u then (1 : ℝ) else 0) =
                    if u ∈ F then ((F.erase u).card : ℝ) else 0 := by
                intro u _
                by_cases huF : u ∈ F
                · simp only [huF, true_and, ↓reduceIte]
                  exact hsub_in _ (Finset.Subset.trans (Finset.erase_subset _ _) hF_sub)
                · simp only [huF, false_and, ↓reduceIte, Finset.sum_const_zero]
              rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
              have hfil : Nr.filter (fun u => u ∈ F) = F := by
                ext x; simp only [Finset.mem_filter]
                exact ⟨fun h => h.2, fun h => ⟨hF_sub h, h⟩⟩
              rw [hfil]
        _ = (m : ℝ) * ((m : ℝ) - 1) := by
              have hm_eq : F.card = m := rfl
              rcases Nat.eq_zero_or_pos m with hm0 | hmpos
              · have hF0 : F = ∅ := Finset.card_eq_zero.mp (hm_eq.trans hm0)
                simp [hF0, hm0]
              · have hinner : ∀ u ∈ F, ((F.erase u).card : ℝ) = (m : ℝ) - 1 := by
                  intro u hu
                  rw [Finset.card_erase_of_mem hu, hm_eq]
                  rw [Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one]
                rw [Finset.sum_congr rfl hinner, Finset.sum_const, hm_eq, nsmul_eq_mul]
    have htriple :
        (∑ u ∈ Nr, ∑ v ∈ Nr, ∑ w ∈ Nr,
          (if u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ ¬ H.Adj u v ∧ ¬ H.Adj u w ∧ ¬ H.Adj v w then (1 : ℝ) else 0) *
            (if inIndepSet H ω u ∧ inIndepSet H ω v ∧ inIndepSet H ω w then 1 else 0)) =
        (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) := by
      have hterm3 : ∀ u ∈ Nr, ∀ v ∈ Nr, ∀ w ∈ Nr,
          (if u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ ¬ H.Adj u v ∧ ¬ H.Adj u w ∧ ¬ H.Adj v w then (1 : ℝ) else 0) *
            (if inIndepSet H ω u ∧ inIndepSet H ω v ∧ inIndepSet H ω w then 1 else 0) =
          if u ∈ F ∧ v ∈ F.erase u ∧ w ∈ (F.erase u).erase v then 1 else 0 := by
        intro u hu v hv w hw
        by_cases hI : inIndepSet H ω u ∧ inIndepSet H ω v ∧ inIndepSet H ω w
        · rcases hI with ⟨hIu, hIv, hIw⟩
          have h12 : ¬ H.Adj u v := inIndepSet_not_adj H ω hIu hIv
          have h13 : ¬ H.Adj u w := inIndepSet_not_adj H ω hIu hIw
          have h23 : ¬ H.Adj v w := inIndepSet_not_adj H ω hIv hIw
          have huF : u ∈ F := Finset.mem_filter.mpr ⟨hu, hIu⟩
          have hvF : v ∈ F := Finset.mem_filter.mpr ⟨hv, hIv⟩
          have hwF : w ∈ F := Finset.mem_filter.mpr ⟨hw, hIw⟩
          by_cases huv : u = v
          · subst huv; simp [Finset.mem_erase]
          · by_cases huw : u = w
            · subst huw; simp [Finset.mem_erase]
            · by_cases hvw : v = w
              · subst hvw; simp [Finset.mem_erase]
              · have hv_er : v ∈ F.erase u := Finset.mem_erase.mpr ⟨Ne.symm huv, hvF⟩
                have hw_er : w ∈ (F.erase u).erase v :=
                  Finset.mem_erase.mpr ⟨Ne.symm hvw, Finset.mem_erase.mpr ⟨Ne.symm huw, hwF⟩⟩
                simp only [huv, huw, hvw, ne_eq, not_false_eq_true, h12, h13, h23, and_self,
                  hIu, hIv, hIw, huF, hv_er, hw_er, ↓reduceIte, mul_one]
        · have hnotF : ¬ (u ∈ F ∧ v ∈ F.erase u ∧ w ∈ (F.erase u).erase v) := by
            rintro ⟨huF, hv_er, hw_er⟩
            have hvF := (Finset.mem_erase.mp hv_er).2
            have hwF := (Finset.mem_erase.mp (Finset.mem_erase.mp hw_er).2).2
            exact hI ⟨(Finset.mem_filter.mp huF).2, (Finset.mem_filter.mp hvF).2,
              (Finset.mem_filter.mp hwF).2⟩
          simp only [hI, hnotF, ↓reduceIte, mul_zero]
      calc
        (∑ u ∈ Nr, ∑ v ∈ Nr, ∑ w ∈ Nr,
            (if u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ ¬ H.Adj u v ∧ ¬ H.Adj u w ∧ ¬ H.Adj v w then (1 : ℝ) else 0) *
              (if inIndepSet H ω u ∧ inIndepSet H ω v ∧ inIndepSet H ω w then 1 else 0))
            = ∑ u ∈ Nr, ∑ v ∈ Nr, ∑ w ∈ Nr,
                if u ∈ F ∧ v ∈ F.erase u ∧ w ∈ (F.erase u).erase v then (1 : ℝ) else 0 :=
              Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv =>
                Finset.sum_congr rfl fun w hw => hterm3 u hu v hv w hw
        _ = ∑ u ∈ F, ∑ v ∈ F.erase u, (((F.erase u).erase v).card : ℝ) := by
              have h1 : ∀ u ∈ Nr, (∑ v ∈ Nr, ∑ w ∈ Nr,
                  if u ∈ F ∧ v ∈ F.erase u ∧ w ∈ (F.erase u).erase v then (1 : ℝ) else 0) =
                  if u ∈ F then ∑ v ∈ F.erase u, (((F.erase u).erase v).card : ℝ) else 0 := by
                intro u _
                by_cases huF : u ∈ F
                · rw [ite_eq_left huF]
                  have h2 : ∀ v ∈ Nr, (∑ w ∈ Nr,
                      if u ∈ F ∧ v ∈ F.erase u ∧ w ∈ (F.erase u).erase v then (1 : ℝ) else 0) =
                      if v ∈ F.erase u then (((F.erase u).erase v).card : ℝ) else 0 := by
                    intro v _
                    by_cases hvF : v ∈ F.erase u
                    · simp only [huF, hvF, true_and, ↓reduceIte]
                      exact hsub_in _ (Finset.Subset.trans (Finset.erase_subset _ _)
                        (Finset.Subset.trans (Finset.erase_subset _ _) hF_sub))
                    · simp only [huF, hvF, true_and, false_and, ↓reduceIte, Finset.sum_const_zero]
                  rw [Finset.sum_congr rfl h2, ← Finset.sum_filter]
                  have hfil : Nr.filter (fun v => v ∈ F.erase u) = F.erase u := by
                    ext x; simp only [Finset.mem_filter]
                    exact ⟨fun h => h.2, fun h => ⟨hF_sub (Finset.erase_subset _ _ h), h⟩⟩
                  rw [hfil]
                · simp only [huF, false_and, ↓reduceIte, Finset.sum_const_zero]
              rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
              have hfil : Nr.filter (fun u => u ∈ F) = F := by
                ext x; simp only [Finset.mem_filter]
                exact ⟨fun h => h.2, fun h => ⟨hF_sub h, h⟩⟩
              rw [hfil]
        _ = (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) := by
              have hm_eq : F.card = m := rfl
              rcases lt_or_ge m 2 with hm2 | hm2
              · interval_cases m
                · have hF0 : F = ∅ := Finset.card_eq_zero.mp hm_eq
                  simp [hF0]
                · rcases Finset.card_eq_one.mp hm_eq with ⟨x, hFx⟩
                  simp [hFx]
              · have h_w : ∀ u ∈ F, ∀ v ∈ F.erase u,
                    (((F.erase u).erase v).card : ℝ) = (m : ℝ) - 2 := by
                  intro u hu v hv
                  rw [Finset.card_erase_of_mem hv, Finset.card_erase_of_mem hu, hm_eq]
                  rw [Nat.cast_sub (show 1 ≤ m - 1 by omega), Nat.cast_sub (show 1 ≤ m by omega),
                    Nat.cast_one]
                  ring
                have h_v : ∀ u ∈ F, (∑ v ∈ F.erase u, (((F.erase u).erase v).card : ℝ)) =
                    ((m : ℝ) - 1) * ((m : ℝ) - 2) := by
                  intro u hu
                  rw [Finset.sum_congr rfl (h_w u hu), Finset.sum_const,
                    Finset.card_erase_of_mem hu, hm_eq, nsmul_eq_mul,
                    Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one]
                rw [Finset.sum_congr rfl h_v, Finset.sum_const, hm_eq, nsmul_eq_mul]
                ring
    rw [hlhs, hm1, hpair, htriple]
    linarith [ind_pos_le_bonferroni3 m]
  have hexp := Finset.expect_le_expect (s := (Finset.univ : Finset (PrioritySpace W k Q)))
    (fun ω _ => hpoint ω)
  rw [expect_indicator] at hexp
  refine le_trans hexp (le_of_eq ?_)
  rw [Finset.expect_add_distrib, Finset.expect_sub_distrib, ← Finset.mul_expect, ← Finset.mul_expect]
  congr 1
  · congr 2
    rw [Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.mul_expect, expect_indicator]
  · congr 1
    rw [Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.mul_expect, expect_indicator]

end PriorityModel

section SingletonProductAndTelescoping

/-- Projection invariance of `unifProb` along an injection `f : α → β` on homogeneous product
spaces `Π _ : α, Ω₀` and `Π _ : β, Ω₀`. -/
lemma unifProb_comp_inj {α β Ω₀ : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype Ω₀] [Nonempty Ω₀]
    (f : α → β) (hf : Function.Injective f) (E : (α → Ω₀) → Prop) :
    unifProb (fun ω : β → Ω₀ => E (fun a => ω (f a))) = unifProb E := by
  let S : Finset β := Finset.univ.image f
  let eS := Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun _ : β => Ω₀)
  let eα : {b : β // b ∈ S} ≃ α :=
    Equiv.symm (Equiv.ofBijective (fun a : α => ⟨f a, Finset.mem_image_of_mem f (Finset.mem_univ a)⟩)
      ⟨fun a₁ a₂ h => hf (congrArg Subtype.val h), fun ⟨b, hb⟩ => by
        rcases Finset.mem_image.mp hb with ⟨a, -, rfl⟩
        exact ⟨a, rfl⟩⟩)
  let eU : ((b : {b : β // b ∈ S}) → Ω₀) ≃ (α → Ω₀) := Equiv.piCongrLeft' (fun _ => Ω₀) eα
  have hval : ∀ u v, E (fun a => (eS.symm (u, v)) (f a)) ↔ E (eU u) := by
    intro u v
    have hfun : (fun a => (eS.symm (u, v)) (f a)) = eU u := by
      funext a
      have hmem : f a ∈ S := Finset.mem_image_of_mem f (Finset.mem_univ a)
      simp only [eS, Equiv.piEquivPiSubtypeProd, Equiv.coe_fn_symm_mk, dite_eq_left hmem]
      exact rfl
    rw [hfun]
  let cU : ℝ := (Fintype.card (α → Ω₀) : ℝ)
  let cV : ℝ := (Fintype.card ({b : β // b ∉ S} → Ω₀) : ℝ)
  have hcard : (Fintype.card (β → Ω₀) : ℝ) = cU * cV := by
    have hc : Fintype.card (β → Ω₀) =
        Fintype.card ({b : β // b ∈ S} → Ω₀) * Fintype.card ({b : β // b ∉ S} → Ω₀) := by
      rw [Fintype.card_congr eS, Fintype.card_prod]
    rw [Fintype.card_congr eU] at hc
    dsimp only [cU, cV]
    exact_mod_cast hc
  have hsum :
      (∑ ω : β → Ω₀, if E (fun a => ω (f a)) then (1 : ℝ) else 0) =
        (∑ ω' : α → Ω₀, if E ω' then (1 : ℝ) else 0) * cV := by
    rw [← eS.symm.sum_comp, Fintype.sum_prod_type]
    have hinner : ∀ u, (∑ v : ({b : β // b ∉ S} → Ω₀),
        if E (fun a => (eS.symm (u, v)) (f a)) then (1 : ℝ) else 0) =
        (if E (eU u) then (1 : ℝ) else 0) * cV := by
      intro u
      have hcongr : ∀ v, (if E (fun a => (eS.symm (u, v)) (f a)) then (1 : ℝ) else 0) =
          if E (eU u) then 1 else 0 := by
        intro v
        by_cases h : E (eU u)
        · rw [ite_eq_left ((hval u v).mpr h), ite_eq_left h]
        · rw [ite_eq_right (fun hc => h ((hval u v).mp hc)), ite_eq_right h]
      simp_rw [hcongr]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    simp_rw [hinner, ← Finset.sum_mul]
    rw [Equiv.sum_comp eU (fun ω' => if E ω' then (1 : ℝ) else 0)]
  have hcV_ne : cV ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)
  unfold unifProb
  simp only [Fintype.expect_eq_sum_div_card]
  rw [hcard, hsum, mul_div_mul_right _ _ hcV_ne]

/-- Bijection invariance of `unifProb`: if `Ψ : Ω₁ ≃ Ω₂` is an equivalence of finite product
spaces and `E ω → F (Ψ ω)` for all `ω`, then `unifProb E ≤ unifProb F`. -/
lemma unifProb_le_of_bijective_imp {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {Ω₁ : ι₁ → Type*} {Ω₂ : ι₂ → Type*} [∀ i, Fintype (Ω₁ i)] [∀ j, Fintype (Ω₂ j)]
    (Ψ : (Π i : ι₁, Ω₁ i) ≃ (Π j : ι₂, Ω₂ j))
    {E : (Π i : ι₁, Ω₁ i) → Prop} {F : (Π j : ι₂, Ω₂ j) → Prop}
    (himp : ∀ ω, E ω → F (Ψ ω)) :
    unifProb E ≤ unifProb F := by
  unfold unifProb
  calc
    _ ≤ Finset.expect Finset.univ (fun ω => if F (Ψ ω) then (1 : ℝ) else 0) := by
      apply Finset.expect_le_expect
      intro ω _
      by_cases hE : E ω
      · simp [hE, himp ω hE]
      · by_cases hF : F (Ψ ω) <;> simp [hE, hF]
    _ = _ := Fintype.expect_equiv Ψ _ _ (fun _ => rfl)

/-- Exact independence across a `Finset` of distinct single-coordinate events. -/
lemma unifProb_forall_singleton {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)]
    (S : Finset ι) (P : ∀ i : ι, Ω i → Prop) :
    unifProb (fun ω : Π i : ι, Ω i => ∀ i ∈ S, P i (ω i)) =
      ∏ i ∈ S, unifProb (fun ω : Π j : ι, Ω j => P i (ω i)) := by
  induction S using Finset.cons_induction with
  | empty =>
    simpa using unifProb_true (Ω := Ω)
  | cons a S ha ih =>
    have heq : unifProb (fun ω : Π i : ι, Ω i => ∀ i ∈ Finset.cons a S ha, P i (ω i)) =
        unifProb (fun ω : Π i : ι, Ω i => P a (ω a) ∧ ∀ i ∈ S, P i (ω i)) := by
      apply unifProb_congr
      intro ω
      simp
    have hdep1 : DependsOn (fun ω : Π i : ι, Ω i => P a (ω a)) (({a} : Finset ι) : Set ι) := by
      intro ω₁ ω₂ h
      dsimp only
      rw [h a (Finset.mem_singleton_self a)]
    have hdep2 : DependsOn (fun ω : Π i : ι, Ω i => ∀ i ∈ S, P i (ω i)) (S : Set ι) := by
      intro ω₁ ω₂ h
      dsimp only
      apply propext
      exact forall₂_congr fun i hi => by rw [h i hi]
    have hdisj : Disjoint ({a} : Finset ι) S := Finset.disjoint_singleton_left.mpr ha
    rw [heq, unifProb_and_eq_mul_of_disjoint hdep1 hdep2 hdisj, ih, Finset.prod_cons]

/-- Single-coordinate uniform probability `unifProb (fun ω => P (ω i)) = card(filter P) / card(Ω i)`. -/
lemma unifProb_coord_pred {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)]
    (i : ι) (P : Ω i → Prop) [DecidablePred P] :
    unifProb (fun ω : Π j : ι, Ω j => P (ω i)) =
      ((Finset.univ.filter P).card : ℝ) / (Fintype.card (Ω i) : ℝ) := by
  let e := Equiv.piEquivPiSubtypeProd (fun j => j ∈ ({i} : Finset ι)) Ω
  let e1 : (Π j : {j // j ∈ ({i} : Finset ι)}, Ω j.1) ≃ Ω i :=
    { toFun := fun u => u ⟨i, Finset.mem_singleton_self i⟩
      invFun := fun x j => (Finset.mem_singleton.mp j.2).symm ▸ x
      left_inv := fun u => by
        funext ⟨j, hj⟩
        have hji : j = i := Finset.mem_singleton.mp hj
        subst hji
        rfl
      right_inv := fun _ => rfl }
  have hval : ∀ u v, P ((e.symm (u, v)) i) ↔ P (e1 u) := by
    intro u v
    simp [e, e1, Equiv.piEquivPiSubtypeProd]
  let cV : ℝ := (Fintype.card (Π j : {j // j ∉ ({i} : Finset ι)}, Ω j.1) : ℝ)
  have hcard : (Fintype.card (Π j : ι, Ω j) : ℝ) = (Fintype.card (Ω i) : ℝ) * cV := by
    have hc : Fintype.card (Π j : ι, Ω j) =
        Fintype.card (Π j : {j // j ∈ ({i} : Finset ι)}, Ω j.1) *
        Fintype.card (Π j : {j // j ∉ ({i} : Finset ι)}, Ω j.1) := by
      rw [Fintype.card_congr e, Fintype.card_prod]
    rw [Fintype.card_congr e1] at hc
    dsimp only [cV]
    exact_mod_cast hc
  have hsum : (∑ ω : Π j : ι, Ω j, if P (ω i) then (1 : ℝ) else 0) =
      ((Finset.univ.filter P).card : ℝ) * cV := by
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    have hinner : ∀ u, (∑ v, if P ((e.symm (u, v)) i) then (1 : ℝ) else 0) =
        (if P (e1 u) then (1 : ℝ) else 0) * cV := by
      intro u
      have hc : ∀ v, (if P ((e.symm (u, v)) i) then (1 : ℝ) else 0) =
          if P (e1 u) then 1 else 0 := fun v => by
        by_cases h : P (e1 u)
        · rw [ite_eq_left ((hval u v).mpr h), ite_eq_left h]
        · rw [ite_eq_right (fun h' => h ((hval u v).mp h')), ite_eq_right h]
      simp_rw [hc]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    simp_rw [hinner, ← Finset.sum_mul]
    rw [Equiv.sum_comp e1 (fun x => if P x then (1 : ℝ) else 0), Finset.sum_boole]
  have hcV_ne : cV ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)
  unfold unifProb
  simp only [Fintype.expect_eq_sum_div_card]
  have hsum' : (∑ ω : Π j : ι, Ω j,
      @ite ℝ (P (ω i)) (Classical.propDecidable (P (ω i))) 1 0) =
      ((Finset.univ.filter P).card : ℝ) * cV := by
    rw [← hsum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h : P (ω i) <;> simp [h]
  rw [hcard, hsum', mul_div_mul_right _ _ hcV_ne]

lemma unifProb_coord_pred_const {ι Ω₀ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype Ω₀] (hΩ : Nonempty Ω₀) (i : ι) (P : Ω₀ → Prop) [DecidablePred P] :
    unifProb (fun ω : ι → Ω₀ => P (ω i)) =
      ((Finset.univ.filter P).card : ℝ) / (Fintype.card Ω₀ : ℝ) := by
  let _ := hΩ
  exact unifProb_coord_pred (Ω := fun _ => Ω₀) i P

/-- Exact finite additivity of `unifProb` for pairwise disjoint events. -/
lemma unifProb_disjoint_biUnion {ι α : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    (s : Finset α) (E : α → (Π i : ι, Ω i) → Prop)
    (hdisj : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∀ ω, ¬ (E a ω ∧ E b ω)) :
    unifProb (fun ω => ∃ a ∈ s, E a ω) = ∑ a ∈ s, unifProb (E a) := by
  unfold unifProb
  rw [← Finset.expect_sum_comm]
  apply Finset.expect_congr rfl
  intro ω _
  by_cases hex : ∃ a ∈ s, E a ω
  · rcases hex with ⟨a₀, ha₀, hEa₀⟩
    rw [ite_eq_left ⟨a₀, ha₀, hEa₀⟩, ← Finset.add_sum_erase s _ ha₀, ite_eq_left hEa₀]
    have hzero : ∑ b ∈ s.erase a₀, (if E b ω then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun b hb => ?_
      rcases Finset.mem_erase.mp hb with ⟨hne, hbs⟩
      exact ite_eq_right (fun hEb => hdisj a₀ ha₀ b hbs (Ne.symm hne) ω ⟨hEa₀, hEb⟩)
    rw [hzero, add_zero]
  · rw [ite_eq_right hex]
    refine (Finset.sum_eq_zero fun a ha => ?_).symm
    exact ite_eq_right (fun hEa => hex ⟨a, ha, hEa⟩)

/-- Single-coordinate survival count on `PriorityCoord k Q`:
`card {(a, b) : Fin k × Fin Q | a.1 ≠ 0 ∨ b.1 < j} = k * Q - (Q - j)` for `j < Q` and `k ≥ 1`. -/
lemma priorityCoord_survive_prob {W : Type*} [Fintype W] [DecidableEq W]
    {k Q : ℕ} (hk : 0 < k) (hQ : 0 < Q) (z : W) (j : Fin Q) :
    unifProb (fun ω : PrioritySpace W k Q => ¬ isAct ω z ∨ prio ω z < j.1) =
      1 - ((Q - j.1 : ℕ) : ℝ) / ((k : ℝ) * (Q : ℝ)) := by
  let P : PriorityCoord k Q → Prop := fun p => p.1.1 ≠ 0 ∨ p.2.1 < j.1
  have hprob : unifProb (fun ω : PrioritySpace W k Q => ¬ isAct ω z ∨ prio ω z < j.1) =
      unifProb (fun ω : PrioritySpace W k Q => P (ω z)) := rfl
  rw [hprob, unifProb_coord_pred_const (nonempty_priorityCoord hk hQ) z P]
  -- Complement `¬ P p ↔ p.1.1 = 0 ∧ j.1 ≤ p.2.1` has size `1 * (Q - j.1)`:
  have hcompl : (Finset.univ.filter P).card + (Finset.univ.filter (fun p => ¬ P p)).card =
      Fintype.card (PriorityCoord k Q) := by
    simpa using (Finset.card_filter_add_card_filter_not (s := Finset.univ) P)
  have hneg_card : (Finset.univ.filter (fun p : PriorityCoord k Q => ¬ P p)).card = Q - j.1 := by
    let S_neg : Finset (PriorityCoord k Q) :=
      ({⟨0, hk⟩} : Finset (Fin k)) ×ˢ (Finset.univ.filter (fun b : Fin Q => j.1 ≤ b.1))
    have heq_set : Finset.univ.filter (fun p : PriorityCoord k Q => ¬ P p) = S_neg := by
      ext ⟨a, b⟩
      dsimp only [S_neg, P]
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Finset.mem_filter]
      constructor
      · rintro ⟨-, hnp⟩
        have h1 : a.1 = 0 := by
          by_contra h
          exact hnp (Or.inl h)
        have h2 : j.1 ≤ b.1 := by
          by_contra h
          exact hnp (Or.inr (lt_of_not_ge h))
        exact ⟨Fin.ext h1, Finset.mem_univ b, h2⟩
      · rintro ⟨ha, -, hb⟩
        refine ⟨Finset.mem_univ _, ?_⟩
        rintro (h1 | h2)
        · exact h1 (congrArg Fin.val ha)
        · omega
    rw [heq_set, Finset.card_product, Finset.card_singleton, one_mul]
    have hlt_add : (Finset.univ.filter (fun b : Fin Q => j.1 ≤ b.1)).card +
        (Finset.univ.filter (fun b : Fin Q => b.1 < j.1)).card = Q := by
      have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin Q)))
        (fun b : Fin Q => j.1 ≤ b.1)
      simp only [not_le, Finset.card_univ, Fintype.card_fin] at h1
      exact h1
    have hlt_card : (Finset.univ.filter (fun b : Fin Q => b.1 < j.1)).card = j.1 := by
      refine Eq.trans (Finset.card_bij (fun (b : Fin Q) _ => b.1)
        (fun b hb => Finset.mem_range.mpr (Finset.mem_filter.mp hb).2)
        (fun b₁ _ b₂ _ h => Fin.ext h)
        (fun m hm => ⟨⟨m, lt_trans (Finset.mem_range.mp hm) j.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)) ?_
      exact Finset.card_range j.1
    omega
  have htot : Fintype.card (PriorityCoord k Q) = k * Q := by
    simp [PriorityCoord, Fintype.card_prod, Fintype.card_fin]
  have hpos_card : ((Finset.univ.filter P).card : ℝ) = (k : ℝ) * (Q : ℝ) - ((Q - j.1 : ℕ) : ℝ) := by
    have : (Finset.univ.filter P).card = k * Q - (Q - j.1) := by omega
    have hle : Q - j.1 ≤ k * Q := by
      have : Q - j.1 ≤ 1 * Q := by omega
      exact le_trans this (Nat.mul_le_mul_right Q hk)
    rw [this, Nat.cast_sub hle, Nat.cast_mul]
  have htot_r : (Fintype.card (PriorityCoord k Q) : ℝ) = (k : ℝ) * (Q : ℝ) := by
    rw [htot, Nat.cast_mul]
  have hne : (k : ℝ) * (Q : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (ne_of_gt hk)) (Nat.cast_ne_zero.mpr (ne_of_gt hQ))
  rw [hpos_card, htot_r, sub_div, div_self hne]

/-- Exact single-coordinate point probability `unifProb (fun ω => ω v = c) = 1 / (k * Q)`. -/
lemma priorityCoord_eq_prob {W : Type*} [Fintype W] [DecidableEq W]
    {k Q : ℕ} (hk : 0 < k) (hQ : 0 < Q) (v : W) (c : PriorityCoord k Q) :
    unifProb (fun ω : PrioritySpace W k Q => ω v = c) = 1 / ((k : ℝ) * (Q : ℝ)) := by
  rw [unifProb_coord_pred_const (nonempty_priorityCoord hk hQ) v (fun x => x = c)]
  have hfil : Finset.univ.filter (fun x : PriorityCoord k Q => x = c) = {c} := by
    ext x; simp
  rw [hfil, Finset.card_singleton, Nat.cast_one]
  simp [PriorityCoord, Fintype.card_prod, Fintype.card_fin]

/-- Elementary lower bound `exp (-(x + 2 * x²)) ≤ 1 - x` for `0 ≤ x ≤ 1 / 2`, proved directly
from `Real.add_one_le_exp`. -/
lemma exp_neg_add_two_sq_le_one_sub {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-(x + 2 * x ^ 2)) ≤ 1 - x := by
  have h1 : 1 ≤ (1 - x) * (1 + (x + 2 * x ^ 2)) := by
    have : (1 - x) * (1 + (x + 2 * x ^ 2)) - 1 = x ^ 2 * (1 - 2 * x) := by ring
    have : 0 ≤ x ^ 2 * (1 - 2 * x) := mul_nonneg (sq_nonneg x) (by linarith)
    linarith
  have h2 : 1 + (x + 2 * x ^ 2) ≤ Real.exp (x + 2 * x ^ 2) := by
    linarith [Real.add_one_le_exp (x + 2 * x ^ 2)]
  have h3 : 1 ≤ (1 - x) * Real.exp (x + 2 * x ^ 2) :=
    le_trans h1 (mul_le_mul_of_nonneg_left h2 (by linarith))
  have hmul := mul_le_mul_of_nonneg_right h3 (le_of_lt (Real.exp_pos (-(x + 2 * x ^ 2))))
  rw [one_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
  exact hmul

/-- Telescoping exponential upper bound: for `u > 0` and `Q : ℕ`,
`∑ i ∈ range Q, exp (- u * (i + 1)) ≤ (1 - exp (- u * Q)) / u`. -/
lemma sum_range_exp_neg_succ_le {u : ℝ} (hu : 0 < u) (Q : ℕ) :
    (∑ i ∈ Finset.range Q, Real.exp (-(u * ((i : ℝ) + 1)))) ≤
      (1 - Real.exp (-(u * (Q : ℝ)))) / u := by
  rw [le_div_iff₀ hu, Finset.sum_mul]
  have hterm : ∀ i : ℕ,
      Real.exp (-(u * ((i : ℝ) + 1))) * u ≤
        Real.exp (-(u * (i : ℝ))) - Real.exp (-(u * ((i : ℝ) + 1))) := by
    intro i
    have hexp_u : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    have hmul := mul_le_mul_of_nonneg_left hexp_u (le_of_lt (Real.exp_pos (-(u * ((i : ℝ) + 1)))))
    have hadd : -(u * ((i : ℝ) + 1)) + u = -(u * (i : ℝ)) := by ring
    rw [mul_add, mul_one, ← Real.exp_add, hadd] at hmul
    linarith
  calc
    (∑ i ∈ Finset.range Q, Real.exp (-(u * ((i : ℝ) + 1))) * u)
        ≤ ∑ i ∈ Finset.range Q, (Real.exp (-(u * (i : ℝ))) - Real.exp (-(u * ((i : ℝ) + 1)))) :=
          Finset.sum_le_sum fun i _ => hterm i
    _ = 1 - Real.exp (-(u * (Q : ℝ))) := by
          induction Q with
          | zero => simp
          | succ n ih =>
            rw [Finset.sum_range_succ, ih]
            push_cast
            ring

/-- Telescoping exponential lower bound: for `0 < u ≤ 1` and `M : ℕ`,
`(1 - u) * (1 - exp (- u * M)) / u ≤ ∑ i ∈ range M, exp (- u * (i + 1))`. -/
lemma sum_range_exp_neg_succ_ge {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (M : ℕ) :
    (1 - u) * (1 - Real.exp (-(u * (M : ℝ)))) / u ≤
      ∑ i ∈ Finset.range M, Real.exp (-(u * ((i : ℝ) + 1))) := by
  rw [div_le_iff₀ hu0, Finset.sum_mul]
  have hterm : ∀ i : ℕ,
      (1 - u) * (Real.exp (-(u * (i : ℝ))) - Real.exp (-(u * ((i : ℝ) + 1)))) ≤
        Real.exp (-(u * ((i : ℝ) + 1))) * u := by
    intro i
    have hexp_nu : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
    have hm1 := mul_le_mul_of_nonneg_right hexp_nu (le_of_lt (Real.exp_pos u))
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm1
    have h_eu : (1 - u) * (Real.exp u - 1) ≤ u := by linarith
    have hm2 := mul_le_mul_of_nonneg_right h_eu (le_of_lt (Real.exp_pos (-(u * ((i : ℝ) + 1)))))
    have hrewrite :
        (1 - u) * (Real.exp u - 1) * Real.exp (-(u * ((i : ℝ) + 1))) =
          (1 - u) * (Real.exp (-(u * (i : ℝ))) - Real.exp (-(u * ((i : ℝ) + 1)))) := by
      have hadd : u + -(u * ((i : ℝ) + 1)) = -(u * (i : ℝ)) := by ring
      calc
        (1 - u) * (Real.exp u - 1) * Real.exp (-(u * ((i : ℝ) + 1)))
            = (1 - u) * (Real.exp u * Real.exp (-(u * ((i : ℝ) + 1))) -
                Real.exp (-(u * ((i : ℝ) + 1)))) := by ring
        _ = (1 - u) * (Real.exp (-(u * (i : ℝ))) - Real.exp (-(u * ((i : ℝ) + 1)))) := by
              rw [← Real.exp_add, hadd]
    rw [hrewrite] at hm2
    linarith
  have htelescope :
      (∑ i ∈ Finset.range M, (Real.exp (-(u * (i : ℝ))) - Real.exp (-(u * ((i : ℝ) + 1))))) =
        1 - Real.exp (-(u * (M : ℝ))) := by
    induction M with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast; ring
  have _ := hu1
  calc
    (1 - u) * (1 - Real.exp (-(u * (M : ℝ))))
        = ∑ i ∈ Finset.range M,
            (1 - u) * (Real.exp (-(u * (i : ℝ))) - Real.exp (-(u * ((i : ℝ) + 1)))) := by
          rw [← Finset.mul_sum, htelescope]
    _ ≤ ∑ i ∈ Finset.range M, Real.exp (-(u * ((i : ℝ) + 1))) * u :=
          Finset.sum_le_sum fun i _ => hterm i

end SingletonProductAndTelescoping

section OutsideCommonNeighborReduction

/-- `H` has no external common neighbors of `N_H(r)` (HJK Claim 2.3): every vertex `w ∉ N_H[r]`
is adjacent to at most one vertex of `N_H(r)`. -/
def NoOutsideCommonNeighbor {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (r : W) : Prop :=
  ∀ w : W, w ≠ r → ¬ H.Adj r w → ((H.neighborFinset w) ∩ (H.neighborFinset r)).card ≤ 1

/-- Under `NoOutsideCommonNeighbor H r`, for any distinct `u, v ∈ N_H(r)`, their common
neighborhood in `H` consists of `{r}` disjointly united with `N_H(r) ∩ N_H(u) ∩ N_H(v)`. -/
lemma common_neighbors_eq_insert_of_noOutside {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {r u v : W}
    (hno : NoOutsideCommonNeighbor H r)
    (hu : u ∈ H.neighborFinset r) (hv : v ∈ H.neighborFinset r) (huv : u ≠ v) :
    H.neighborFinset u ∩ H.neighborFinset v =
      insert r (H.neighborFinset r ∩ (H.neighborFinset u ∩ H.neighborFinset v)) ∧
    r ∉ H.neighborFinset r ∩ (H.neighborFinset u ∩ H.neighborFinset v) := by
  have hr_nmem : r ∉ H.neighborFinset r ∩ (H.neighborFinset u ∩ H.neighborFinset v) := by
    intro hmem
    exact H.loopless.irrefl r ((H.mem_neighborFinset r r).mp (Finset.mem_inter.mp hmem).1)
  refine ⟨?_, hr_nmem⟩
  ext q
  simp only [Finset.mem_inter, Finset.mem_insert, H.mem_neighborFinset]
  constructor
  · rintro ⟨huq, hvq⟩
    by_cases hqr : q = r
    · exact Or.inl hqr
    · right
      refine ⟨?_, huq, hvq⟩
      by_contra hnrq
      have hcard_le := hno q hqr hnrq
      have hu_in : u ∈ H.neighborFinset q ∩ H.neighborFinset r :=
        Finset.mem_inter.mpr ⟨(H.mem_neighborFinset q u).mpr (H.adj_symm huq), hu⟩
      have hv_in : v ∈ H.neighborFinset q ∩ H.neighborFinset r :=
        Finset.mem_inter.mpr ⟨(H.mem_neighborFinset q v).mpr (H.adj_symm hvq), hv⟩
      have htwo : 2 ≤ (H.neighborFinset q ∩ H.neighborFinset r).card :=
        Finset.one_lt_card.mpr ⟨u, hu_in, v, hv_in, huv⟩
      omega
  · rintro (hqr | ⟨_, huq, hvq⟩)
    · rw [hqr]
      exact ⟨H.adj_symm ((H.mem_neighborFinset r u).mp hu),
        H.adj_symm ((H.mem_neighborFinset r v).mp hv)⟩
    · exact ⟨huq, hvq⟩

/-- Potential function `Φ(H, r) = ∑_{w ∉ N_H[r]} c * (c - 1) / 2` where `c = |N_H(w) ∩ N_H(r)|`. -/
private def outsideCommonPotential {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (r : W) : ℕ :=
  ∑ w ∈ Finset.univ.filter (fun w => w ≠ r ∧ ¬ H.Adj r w),
    let c := (H.neighborFinset w ∩ H.neighborFinset r).card
    c * (c - 1) / 2

private lemma noOutsideCommonNeighbor_of_potential_zero {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (r : W)
    (h0 : outsideCommonPotential H r = 0) : NoOutsideCommonNeighbor H r := by
  intro w hwr hnrw
  have hw_mem : w ∈ Finset.univ.filter (fun w => w ≠ r ∧ ¬ H.Adj r w) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwr, hnrw⟩
  have hterm0 :
      (let c := (H.neighborFinset w ∩ H.neighborFinset r).card; c * (c - 1) / 2) = 0 :=
    (Finset.sum_eq_zero_iff.mp h0) w hw_mem
  dsimp only at hterm0
  set c := (H.neighborFinset w ∩ H.neighborFinset r).card
  by_contra hgt
  have hc2 : 2 ≤ c := by omega
  have hprod : 2 ≤ c * (c - 1) := by
    have h1 : 1 ≤ c - 1 := by omega
    nlinarith
  omega

/-- One-step vertex split of a violating external vertex `w₀ ∉ N_H[r]` on
`W₁ = W ⊕ (Fin (Δ - 1) ⊕ Fin (Δ - 1))`, keeping `w₀` as the `none` branch of `X` and adjoining
`Δ - 1` additional `X`-vertices plus `Δ - 1` `Y`-vertices (`K_{Δ, Δ - 1}`). -/
private def splitStepGraph {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (Δ : ℕ) (w₀ : W)
    (φ : {z : W // z ∈ H.neighborFinset w₀} ≃ Option (Fin (Δ - 1))) :
    SimpleGraph (W ⊕ (Fin (Δ - 1) ⊕ Fin (Δ - 1))) where
  Adj x y :=
    match x, y with
    | Sum.inl a, Sum.inl b =>
        (a ≠ w₀ ∧ b ≠ w₀ ∧ H.Adj a b) ∨
        (a = w₀ ∧ ∃ hb : b ∈ H.neighborFinset w₀, φ ⟨b, hb⟩ = none) ∨
        (b = w₀ ∧ ∃ ha : a ∈ H.neighborFinset w₀, φ ⟨a, ha⟩ = none)
    | Sum.inl a, Sum.inr (Sum.inl i) =>
        ∃ ha : a ∈ H.neighborFinset w₀, φ ⟨a, ha⟩ = some i
    | Sum.inr (Sum.inl i), Sum.inl a =>
        ∃ ha : a ∈ H.neighborFinset w₀, φ ⟨a, ha⟩ = some i
    | Sum.inl a, Sum.inr (Sum.inr _) => a = w₀
    | Sum.inr (Sum.inr _), Sum.inl a => a = w₀
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => True
    | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => True
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _) => False
    | Sum.inr (Sum.inr _), Sum.inr (Sum.inr _) => False
  symm := ⟨fun x y h => by
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        rcases h with ⟨h1, h2, h3⟩ | h2 | h3
        · exact Or.inl ⟨h2, h1, H.adj_symm h3⟩
        · exact Or.inr (Or.inr h2)
        · exact Or.inr (Or.inl h3)
      | inr s => cases s <;> exact h
    | inr s =>
      cases s <;> (cases y with | inl _ => exact h | inr t => cases t <;> exact h)⟩
  loopless := ⟨fun x h => by
    cases x with
    | inl a =>
      rcases h with ⟨_, _, hadj⟩ | ⟨rfl, hb, _⟩ | ⟨rfl, ha, _⟩
      · exact H.loopless.irrefl a hadj
      · exact H.loopless.irrefl a ((H.mem_neighborFinset a a).mp hb)
      · exact H.loopless.irrefl a ((H.mem_neighborFinset a a).mp ha)
    | inr s => cases s <;> exact h⟩

private lemma induce_neighborSet_edgeFinset_card_eq {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj] (r₁ : V₁)
    (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj] (r₂ : V₂)
    (eN : G₁.neighborSet r₁ ≃ G₂.neighborSet r₂)
    (hadj : ∀ u v : G₁.neighborSet r₁, G₂.Adj (eN u).1 (eN v).1 ↔ G₁.Adj u.1 v.1) :
    (G₂.induce (G₂.neighborSet r₂)).edgeFinset.card =
      (G₁.induce (G₁.neighborSet r₁)).edgeFinset.card := by
  symm
  refine Finset.card_bij (fun e _ => Sym2.map eN e)
    (fun e he => ?_)
    (fun _ _ _ _ h => (Sym2.map.injective eN.injective) h)
    (fun e' he' => ⟨Sym2.map eN.symm e', ?_, ?_⟩)
  · induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset] at he ⊢
      exact (hadj u v).mpr he
  · induction e' using Sym2.ind with
    | _ u' v' =>
      rw [SimpleGraph.mem_edgeFinset] at he' ⊢
      have h := hadj (eN.symm u') (eN.symm v')
      rw [eN.apply_symm_apply, eN.apply_symm_apply] at h
      exact h.mp he'
  · induction e' using Sym2.ind with
    | _ u' v' =>
      simp [eN.apply_symm_apply]

private lemma induce_neighborSet_edgeFinset_card_eq_of_iso {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj] {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj]
    (iso : G₁ ≃g G₂) (r₁ : V₁) :
    (G₂.induce (G₂.neighborSet (iso r₁))).edgeFinset.card =
      (G₁.induce (G₁.neighborSet r₁)).edgeFinset.card := by
  let eN : G₁.neighborSet r₁ ≃ G₂.neighborSet (iso r₁) :=
    { toFun := fun u => ⟨iso u.1, iso.map_adj_iff.mpr u.2⟩
      invFun := fun v => ⟨iso.symm v.1, by
        have hv : G₂.Adj (iso r₁) (iso (iso.symm v.1)) := by
          rw [iso.apply_symm_apply]; exact v.2
        exact iso.map_adj_iff.mp hv⟩
      left_inv := fun u => Subtype.ext (iso.symm_apply_apply u.1)
      right_inv := fun v => Subtype.ext (iso.apply_symm_apply v.1) }
  exact induce_neighborSet_edgeFinset_card_eq G₁ r₁ G₂ (iso r₁) eN
    (fun _ _ => iso.map_adj_iff)

/-- One-step reduction lemma: if `outsideCommonPotential H r > 0` on a `Δ`-regular graph `H` on
`Fin n`, there exists `m : ℕ`, a `Δ`-regular graph `H₁` on `Fin m`, and `r₁ : Fin m` preserving
neighborhood edge count and single-vertex degree, strictly decreasing `outsideCommonPotential`,
and non-decreasing `unifProb (indepNhbdNonempty)`. -/
private lemma split_step_regular_fin {n Δ k Q : ℕ} (hk : 0 < k) (hQ : 0 < Q)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (r : Fin n)
    (hreg : H.IsRegularOfDegree Δ)
    (hpot : 0 < outsideCommonPotential H r) :
    ∃ (m : ℕ) (H₁ : SimpleGraph (Fin m)) (_ : DecidableRel H₁.Adj) (r₁ : Fin m),
      H₁.IsRegularOfDegree Δ ∧
      (H₁.induce (H₁.neighborSet r₁)).edgeFinset.card =
        (H.induce (H.neighborSet r)).edgeFinset.card ∧
      outsideCommonPotential H₁ r₁ < outsideCommonPotential H r ∧
      unifProb (fun ω : PrioritySpace (Fin n) k Q => indepNhbdNonempty H r ω) ≤
        unifProb (fun ω : PrioritySpace (Fin m) k Q => indepNhbdNonempty H₁ r₁ ω) := by
  have _ : Nonempty (PriorityCoord k Q) := nonempty_priorityCoord hk hQ
  have hex_w₀ : ∃ w₀ ∈ Finset.univ.filter (fun w : Fin n => w ≠ r ∧ ¬ H.Adj r w),
      2 ≤ (H.neighborFinset w₀ ∩ H.neighborFinset r).card := by
    by_contra hnone
    push Not at hnone
    have h0 : outsideCommonPotential H r = 0 := by
      unfold outsideCommonPotential
      refine Finset.sum_eq_zero fun w hw => ?_
      have hle1 : (H.neighborFinset w ∩ H.neighborFinset r).card ≤ 1 := by
        have := hnone w hw
        omega
      interval_cases (H.neighborFinset w ∩ H.neighborFinset r).card <;> rfl
    omega
  rcases hex_w₀ with ⟨w₀, hw₀_fil, hw₀_card2⟩
  rcases (Finset.mem_filter.mp hw₀_fil).2 with ⟨hw₀_ne, hw₀_nadj⟩
  have hΔ_ge2 : 2 ≤ Δ := by
    have hsub : (H.neighborFinset w₀ ∩ H.neighborFinset r).card ≤ (H.neighborFinset w₀).card :=
      Finset.card_le_card Finset.inter_subset_left
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg w₀] at hsub
    omega
  have hcard_Nw₀ : Fintype.card {z : Fin n // z ∈ H.neighborFinset w₀} =
      Fintype.card (Option (Fin (Δ - 1))) := by
    rw [Fintype.card_coe, SimpleGraph.card_neighborFinset_eq_degree, hreg w₀,
      Fintype.card_option, Fintype.card_fin]
    omega
  let φ : {z : Fin n // z ∈ H.neighborFinset w₀} ≃ Option (Fin (Δ - 1)) :=
    Fintype.equivOfCardEq hcard_Nw₀
  let W₁ := Fin n ⊕ (Fin (Δ - 1) ⊕ Fin (Δ - 1))
  let H' : SimpleGraph W₁ := splitStepGraph H Δ w₀ φ
  let r' : W₁ := Sum.inl r
  let embInl : Fin n ↪ W₁ := ⟨Sum.inl, Sum.inl_injective⟩
  let embInrL : Fin (Δ - 1) ↪ W₁ :=
    ⟨fun i => Sum.inr (Sum.inl i), fun _ _ h => Sum.inl.inj (Sum.inr.inj h)⟩
  let embInrR : Fin (Δ - 1) ↪ W₁ :=
    ⟨fun j => Sum.inr (Sum.inr j), fun _ _ h => Sum.inr.inj (Sum.inr.inj h)⟩
  let xOf : {z : Fin n // z ∈ H.neighborFinset w₀} → W₁ := fun z =>
    match φ z with
    | none => Sum.inl w₀
    | some i => Sum.inr (Sum.inl i)
  have hH'_reg : H'.IsRegularOfDegree Δ := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    cases v with
    | inl a =>
      by_cases haw₀ : a = w₀
      · rw [haw₀]
        let z0 := φ.symm none
        have hN_w₀ : H'.neighborFinset (Sum.inl w₀) =
            insert (Sum.inl z0.1) ((Finset.univ : Finset (Fin (Δ - 1))).map embInrR) := by
          ext y
          rw [H'.mem_neighborFinset, Finset.mem_insert]
          cases y with
          | inl b =>
            have hnot_map : Sum.inl b ∉ (Finset.univ : Finset (Fin (Δ - 1))).map embInrR := by
              rw [Finset.mem_map]; rintro ⟨_, -, h⟩; cases h
            rw [or_iff_left hnot_map, Sum.inl.injEq]
            dsimp only [H', splitStepGraph]
            constructor
            · rintro (⟨h1, _⟩ | ⟨_, hb, hφb⟩ | ⟨_, hw, _⟩)
              · exact (h1 rfl).elim
              · exact congrArg Subtype.val (φ.injective (hφb.trans (φ.apply_symm_apply none).symm))
              · exact (H.loopless.irrefl w₀ ((H.mem_neighborFinset w₀ w₀).mp hw)).elim
            · rintro rfl
              exact Or.inr (Or.inl ⟨rfl, z0.2, φ.apply_symm_apply none⟩)
          | inr s =>
            cases s with
            | inl i =>
              have hnot_map : Sum.inr (Sum.inl i) ∉ (Finset.univ : Finset (Fin (Δ - 1))).map embInrR := by
                rw [Finset.mem_map]; rintro ⟨_, -, h⟩; cases h
              simp only [hnot_map, or_false, reduceCtorEq]
              dsimp only [H', splitStepGraph]
              exact ⟨fun ⟨hw, _⟩ => H.loopless.irrefl w₀ ((H.mem_neighborFinset w₀ w₀).mp hw),
                False.elim⟩
            | inr j =>
              have hmem_map : embInrR j ∈ (Finset.univ : Finset (Fin (Δ - 1))).map embInrR :=
                (Finset.mem_map' embInrR).mpr (Finset.mem_univ j)
              change H'.Adj (Sum.inl w₀) (embInrR j) ↔
                embInrR j = Sum.inl z0.1 ∨ embInrR j ∈ (Finset.univ : Finset (Fin (Δ - 1))).map embInrR
              simp only [hmem_map, or_true, iff_true]
              trivial
        have hnot_z0 : Sum.inl z0.1 ∉ (Finset.univ : Finset (Fin (Δ - 1))).map embInrR := by
          rw [Finset.mem_map]; rintro ⟨_, -, h⟩; cases h
        rw [hN_w₀, Finset.card_insert_of_notMem hnot_z0, Finset.card_map,
          Finset.card_univ, Fintype.card_fin]
        omega
      · by_cases haN : a ∈ H.neighborFinset w₀
        · have hw₀_in_Na : w₀ ∈ H.neighborFinset a :=
            (H.mem_neighborFinset a w₀).mpr (H.adj_symm ((H.mem_neighborFinset w₀ a).mp haN))
          have hN_a : H'.neighborFinset (Sum.inl a) =
              insert (xOf ⟨a, haN⟩) (((H.neighborFinset a).erase w₀).map embInl) := by
            ext y
            rw [H'.mem_neighborFinset, Finset.mem_insert]
            cases y with
            | inl b =>
              have hmap_iff : Sum.inl b ∈ ((H.neighborFinset a).erase w₀).map embInl ↔
                  b ≠ w₀ ∧ H.Adj a b := by
                change embInl b ∈ ((H.neighborFinset a).erase w₀).map embInl ↔ _
                rw [Finset.mem_map', Finset.mem_erase, H.mem_neighborFinset]
              rw [hmap_iff]
              dsimp only [H', splitStepGraph, xOf]
              cases hφ : φ ⟨a, haN⟩ with
              | none =>
                rw [Sum.inl.injEq]
                constructor
                · rintro (⟨_, hbw₀, hadj⟩ | ⟨h1, _⟩ | ⟨hbw₀, _⟩)
                  · exact Or.inr ⟨hbw₀, hadj⟩
                  · exact (haw₀ h1).elim
                  · exact Or.inl hbw₀
                · rintro (hbw₀ | ⟨hbw₀, hadj⟩)
                  · exact Or.inr (Or.inr ⟨hbw₀, haN, hφ⟩)
                  · exact Or.inl ⟨haw₀, hbw₀, hadj⟩
              | some i =>
                have hne_ctor : Sum.inl b ≠ (Sum.inr (Sum.inl i) : W₁) := by intro h; cases h
                simp only [hne_ctor, false_or]
                constructor
                · rintro (⟨_, hbw₀, hadj⟩ | ⟨h1, _⟩ | ⟨_, ha', hφ'⟩)
                  · exact ⟨hbw₀, hadj⟩
                  · exact (haw₀ h1).elim
                  · have hsub : (⟨a, ha'⟩ : {z // z ∈ H.neighborFinset w₀}) = ⟨a, haN⟩ := rfl
                    rw [hsub, hφ] at hφ'
                    cases hφ'
                · rintro ⟨hbw₀, hadj⟩
                  exact Or.inl ⟨haw₀, hbw₀, hadj⟩
            | inr s =>
              have hnot_inl : (Sum.inr s : W₁) ∉ ((H.neighborFinset a).erase w₀).map embInl := by
                rw [Finset.mem_map]; rintro ⟨_, -, h⟩; cases h
              rw [or_iff_left hnot_inl]
              cases s with
              | inl i =>
                dsimp only [H', splitStepGraph, xOf]
                cases hφ : φ ⟨a, haN⟩ with
                | none =>
                  constructor
                  · rintro ⟨ha', hφ'⟩
                    have hsub : (⟨a, ha'⟩ : {z // z ∈ H.neighborFinset w₀}) = ⟨a, haN⟩ := rfl
                    rw [hsub, hφ] at hφ'
                    cases hφ'
                  · intro h; cases h
                | some i' =>
                  constructor
                  · rintro ⟨ha', hφ'⟩
                    have hsub : (⟨a, ha'⟩ : {z // z ∈ H.neighborFinset w₀}) = ⟨a, haN⟩ := rfl
                    rw [hsub, hφ] at hφ'
                    exact congrArg (fun k => Sum.inr (Sum.inl k)) (Option.some.inj hφ').symm
                  · intro h
                    have hii' : i = i' := Sum.inl.inj (Sum.inr.inj h)
                    subst hii'
                    exact ⟨haN, hφ⟩
              | inr j =>
                dsimp only [H', splitStepGraph, xOf]
                cases φ ⟨a, haN⟩
                · exact ⟨fun h => (haw₀ h).elim, fun h => by cases h⟩
                · exact ⟨fun h => (haw₀ h).elim, fun h => by cases Sum.inr.inj h⟩
          have hnot_in : xOf ⟨a, haN⟩ ∉ ((H.neighborFinset a).erase w₀).map embInl := by
            dsimp only [xOf]
            cases φ ⟨a, haN⟩ with
            | none =>
              change embInl w₀ ∉ ((H.neighborFinset a).erase w₀).map embInl
              rw [Finset.mem_map', Finset.mem_erase]
              exact fun h => h.1 rfl
            | some i =>
              rw [Finset.mem_map]; rintro ⟨_, -, h⟩; cases h
          rw [hN_a, Finset.card_insert_of_notMem hnot_in, Finset.card_map,
            Finset.card_erase_of_mem hw₀_in_Na, SimpleGraph.card_neighborFinset_eq_degree, hreg a]
          omega
        · have hN_a : H'.neighborFinset (Sum.inl a) = (H.neighborFinset a).map embInl := by
            ext y
            rw [H'.mem_neighborFinset]
            cases y with
            | inl b =>
              change H'.Adj (Sum.inl a) (Sum.inl b) ↔ embInl b ∈ (H.neighborFinset a).map embInl
              rw [Finset.mem_map', H.mem_neighborFinset]
              dsimp only [H', splitStepGraph]
              constructor
              · rintro (⟨_, _, hadj⟩ | ⟨h1, _⟩ | ⟨_, ha', _⟩)
                · exact hadj
                · exact (haw₀ h1).elim
                · exact (haN ha').elim
              · intro hadj
                refine Or.inl ⟨haw₀, ?_, hadj⟩
                intro hbw₀
                rw [hbw₀] at hadj
                exact haN ((H.mem_neighborFinset w₀ a).mpr (H.adj_symm hadj))
            | inr s =>
              have hnot_inl : (Sum.inr s : W₁) ∉ (H.neighborFinset a).map embInl := by
                rw [Finset.mem_map]; rintro ⟨_, -, h⟩; cases h
              simp only [hnot_inl, iff_false]
              cases s with
              | inl i => exact fun ⟨ha', _⟩ => haN ha'
              | inr j => exact haw₀
          rw [hN_a, Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree, hreg a]
    | inr s =>
      cases s with
      | inl i =>
        let zi := φ.symm (some i)
        have hN_i : H'.neighborFinset (Sum.inr (Sum.inl i)) =
            insert (Sum.inl zi.1) ((Finset.univ : Finset (Fin (Δ - 1))).map embInrR) := by
          ext y
          rw [H'.mem_neighborFinset, Finset.mem_insert]
          cases y with
          | inl a =>
            have hnot_map : Sum.inl a ∉ (Finset.univ : Finset (Fin (Δ - 1))).map embInrR := by
              rw [Finset.mem_map]; rintro ⟨_, -, h⟩; cases h
            rw [or_iff_left hnot_map, Sum.inl.injEq]
            dsimp only [H', splitStepGraph]
            constructor
            · rintro ⟨ha, hφa⟩
              exact congrArg Subtype.val (φ.injective (hφa.trans (φ.apply_symm_apply (some i)).symm))
            · rintro rfl
              exact ⟨zi.2, φ.apply_symm_apply (some i)⟩
          | inr t =>
            cases t with
            | inl i' =>
              have hnot_map : Sum.inr (Sum.inl i') ∉ (Finset.univ : Finset (Fin (Δ - 1))).map embInrR := by
                rw [Finset.mem_map]; rintro ⟨_, -, h⟩; cases h
              simp only [hnot_map, or_false, reduceCtorEq]
              exact Iff.rfl
            | inr j =>
              have hmem_map : embInrR j ∈ (Finset.univ : Finset (Fin (Δ - 1))).map embInrR :=
                (Finset.mem_map' embInrR).mpr (Finset.mem_univ j)
              change H'.Adj (Sum.inr (Sum.inl i)) (embInrR j) ↔
                embInrR j = Sum.inl zi.1 ∨ embInrR j ∈ (Finset.univ : Finset (Fin (Δ - 1))).map embInrR
              simp only [hmem_map, or_true, iff_true]
              trivial
        have hnot_zi : Sum.inl zi.1 ∉ (Finset.univ : Finset (Fin (Δ - 1))).map embInrR := by
          rw [Finset.mem_map]; rintro ⟨_, -, h⟩; cases h
        rw [hN_i, Finset.card_insert_of_notMem hnot_zi, Finset.card_map,
          Finset.card_univ, Fintype.card_fin]
        omega
      | inr j =>
        have hN_j : H'.neighborFinset (Sum.inr (Sum.inr j)) =
            insert (Sum.inl w₀) ((Finset.univ : Finset (Fin (Δ - 1))).map embInrL) := by
          ext y
          rw [H'.mem_neighborFinset, Finset.mem_insert]
          cases y with
          | inl a =>
            have hnot_map : Sum.inl a ∉ (Finset.univ : Finset (Fin (Δ - 1))).map embInrL := by
              rw [Finset.mem_map]; rintro ⟨_, -, h⟩; cases h
            rw [or_iff_left hnot_map, Sum.inl.injEq]
            rfl
          | inr t =>
            cases t with
            | inl i =>
              have hmem_map : embInrL i ∈ (Finset.univ : Finset (Fin (Δ - 1))).map embInrL :=
                (Finset.mem_map' embInrL).mpr (Finset.mem_univ i)
              change H'.Adj (Sum.inr (Sum.inr j)) (embInrL i) ↔
                embInrL i = Sum.inl w₀ ∨ embInrL i ∈ (Finset.univ : Finset (Fin (Δ - 1))).map embInrL
              simp only [hmem_map, or_true, iff_true]
              trivial
            | inr j' =>
              have hnot_map : Sum.inr (Sum.inr j') ∉ (Finset.univ : Finset (Fin (Δ - 1))).map embInrL := by
                rw [Finset.mem_map]; rintro ⟨_, -, h⟩; cases h
              simp only [hnot_map, or_false, reduceCtorEq]
              exact Iff.rfl
        have hnot_w₀ : Sum.inl w₀ ∉ (Finset.univ : Finset (Fin (Δ - 1))).map embInrL := by
          rw [Finset.mem_map]; rintro ⟨_, -, h⟩; cases h
        rw [hN_j, Finset.card_insert_of_notMem hnot_w₀, Finset.card_map,
          Finset.card_univ, Fintype.card_fin]
        omega
  have hr_not_Nw₀ : r ∉ H.neighborFinset w₀ := by
    rw [H.mem_neighborFinset]
    exact fun h => hw₀_nadj (H.adj_symm h)
  have hNr' : H'.neighborFinset r' = (H.neighborFinset r).map embInl := by
    ext y
    rw [H'.mem_neighborFinset]
    cases y with
    | inl b =>
      change H'.Adj r' (Sum.inl b) ↔ embInl b ∈ (H.neighborFinset r).map embInl
      rw [Finset.mem_map', H.mem_neighborFinset]
      dsimp only [H', splitStepGraph, r']
      constructor
      · rintro (⟨_, _, hadj⟩ | ⟨h1, _⟩ | ⟨_, hr', _⟩)
        · exact hadj
        · exact (hw₀_ne h1.symm).elim
        · exact (hr_not_Nw₀ hr').elim
      · intro hadj
        refine Or.inl ⟨hw₀_ne.symm, ?_, hadj⟩
        rintro rfl
        exact hw₀_nadj hadj
    | inr s =>
      have hnot_inl : (Sum.inr s : W₁) ∉ (H.neighborFinset r).map embInl := by
        rw [Finset.mem_map]; rintro ⟨_, -, h⟩; cases h
      simp only [hnot_inl, iff_false]
      cases s with
      | inl i => exact fun ⟨hr', _⟩ => hr_not_Nw₀ hr'
      | inr j => exact hw₀_ne.symm
  have hNr'_adj : ∀ u ∈ H.neighborFinset r, ∀ v ∈ H.neighborFinset r,
      H'.Adj (Sum.inl u) (Sum.inl v) ↔ H.Adj u v := by
    intro u hu v hv
    have hu_ne : u ≠ w₀ := fun h => by
      have hrw : H.Adj r u := (H.mem_neighborFinset r u).mp hu
      rw [h] at hrw; exact hw₀_nadj hrw
    have hv_ne : v ≠ w₀ := fun h => by
      have hrw : H.Adj r v := (H.mem_neighborFinset r v).mp hv
      rw [h] at hrw; exact hw₀_nadj hrw
    dsimp only [H', splitStepGraph]
    simp [hu_ne, hv_ne]
  have hedge_preserved :
      (H'.induce (H'.neighborSet r')).edgeFinset.card =
        (H.induce (H.neighborSet r)).edgeFinset.card := by
    let eN : H.neighborSet r ≃ H'.neighborSet r' :=
      { toFun := fun u => ⟨Sum.inl u.1, by
          change H'.Adj r' (Sum.inl u.1)
          rw [← H'.mem_neighborFinset, hNr']
          exact (Finset.mem_map' embInl).mpr ((H.mem_neighborFinset r u.1).mpr u.2)⟩
        invFun := fun u' => by
          have hmem : u'.1 ∈ (H.neighborFinset r).map embInl := by
            rw [← hNr', H'.mem_neighborFinset]; exact u'.2
          exact ⟨Classical.choose (Finset.mem_map.mp hmem),
            (H.mem_neighborFinset r _).mp (Classical.choose_spec (Finset.mem_map.mp hmem)).1⟩
        left_inv := fun u => by
          ext1
          dsimp only
          have hmem : embInl u.1 ∈ (H.neighborFinset r).map embInl :=
            (Finset.mem_map' embInl).mpr ((H.mem_neighborFinset r u.1).mpr u.2)
          exact Sum.inl_injective (Classical.choose_spec (Finset.mem_map.mp hmem)).2
        right_inv := fun u' => by
          ext1
          dsimp only
          have hmem : u'.1 ∈ (H.neighborFinset r).map embInl := by
            rw [← hNr', H'.mem_neighborFinset]; exact u'.2
          exact (Classical.choose_spec (Finset.mem_map.mp hmem)).2 }
    exact induce_neighborSet_edgeFinset_card_eq H r H' r' eN (fun u v =>
      hNr'_adj u.1 ((H.mem_neighborFinset r u.1).mpr u.2)
        v.1 ((H.mem_neighborFinset r v.1).mpr v.2))
  have hpot_lt : outsideCommonPotential H' r' < outsideCommonPotential H r := by
    unfold outsideCommonPotential
    let F_H := Finset.univ.filter (fun w : Fin n => w ≠ r ∧ ¬ H.Adj r w)
    let F_H' := Finset.univ.filter (fun y : W₁ => y ≠ r' ∧ ¬ H'.Adj r' y)
    have hzero_new : ∀ y ∈ F_H',
        (¬ ∃ w ∈ F_H.erase w₀, y = Sum.inl w) →
          (let c := (H'.neighborFinset y ∩ H'.neighborFinset r').card; c * (c - 1) / 2) = 0 := by
      intro y hy hnot
      dsimp only
      suffices hle1 : (H'.neighborFinset y ∩ H'.neighborFinset r').card ≤ 1 by
        interval_cases (H'.neighborFinset y ∩ H'.neighborFinset r').card <;> rfl
      cases y with
      | inl w =>
        by_cases hww₀ : w = w₀
        · rw [hww₀]
          refine Finset.card_le_one.mpr fun p hp q hq => ?_
          rcases Finset.mem_inter.mp hp with ⟨hp1, hp2⟩
          rcases Finset.mem_inter.mp hq with ⟨hq1, hq2⟩
          rw [hNr', Finset.mem_map] at hp2 hq2
          rcases hp2 with ⟨u, -, rfl⟩
          rcases hq2 with ⟨v, -, rfl⟩
          have hp1' : H'.Adj (Sum.inl w₀) (Sum.inl u) := (H'.mem_neighborFinset _ _).mp hp1
          have hq1' : H'.Adj (Sum.inl w₀) (Sum.inl v) := (H'.mem_neighborFinset _ _).mp hq1
          dsimp only [H', splitStepGraph] at hp1' hq1'
          have hu_z0 : u = (φ.symm none).1 := by
            rcases hp1' with ⟨h1, _⟩ | ⟨_, huw, hφu⟩ | ⟨_, ha, _⟩
            · exact (h1 rfl).elim
            · exact congrArg Subtype.val (φ.injective (hφu.trans (φ.apply_symm_apply none).symm))
            · exact (H.loopless.irrefl w₀ ((H.mem_neighborFinset w₀ w₀).mp ha)).elim
          have hv_z0 : v = (φ.symm none).1 := by
            rcases hq1' with ⟨h1, _⟩ | ⟨_, hvw, hφv⟩ | ⟨_, ha, _⟩
            · exact (h1 rfl).elim
            · exact congrArg Subtype.val (φ.injective (hφv.trans (φ.apply_symm_apply none).symm))
            · exact (H.loopless.irrefl w₀ ((H.mem_neighborFinset w₀ w₀).mp ha)).elim
          change Sum.inl u = Sum.inl v
          rw [hu_z0, hv_z0]
        · exfalso
          apply hnot
          rcases (Finset.mem_filter.mp hy).2 with ⟨hwr', hnadj'⟩
          have hwr : w ≠ r := fun h => hwr' (congrArg Sum.inl h)
          have hnadj : ¬ H.Adj r w := by
            intro hadj
            apply hnadj'
            dsimp only [H', splitStepGraph, r']
            exact Or.inl ⟨hw₀_ne.symm, hww₀, hadj⟩
          exact ⟨w, Finset.mem_erase.mpr ⟨hww₀, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwr, hnadj⟩⟩, rfl⟩
      | inr s =>
        cases s with
        | inl i =>
          refine Finset.card_le_one.mpr fun p hp q hq => ?_
          rcases Finset.mem_inter.mp hp with ⟨hp1, hp2⟩
          rcases Finset.mem_inter.mp hq with ⟨hq1, hq2⟩
          rw [hNr', Finset.mem_map] at hp2 hq2
          rcases hp2 with ⟨u, -, rfl⟩
          rcases hq2 with ⟨v, -, rfl⟩
          have hp1' := (H'.mem_neighborFinset _ _).mp hp1
          have hq1' := (H'.mem_neighborFinset _ _).mp hq1
          rcases hp1' with ⟨huw, hφu⟩
          rcases hq1' with ⟨hvw, hφv⟩
          have : (⟨u, huw⟩ : {z // z ∈ H.neighborFinset w₀}) = ⟨v, hvw⟩ :=
            φ.injective (hφu.trans hφv.symm)
          exact congrArg (fun z => Sum.inl z.1) this
        | inr j =>
          have hemp : H'.neighborFinset (Sum.inr (Sum.inr j)) ∩ H'.neighborFinset r' = ∅ := by
            ext p
            simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
            intro hp1 hp2
            rw [hNr', Finset.mem_map] at hp2
            rcases hp2 with ⟨u, hu_Nr, rfl⟩
            have hu_w₀ : u = w₀ := (H'.mem_neighborFinset _ _).mp hp1
            have hrw : H.Adj r u := (H.mem_neighborFinset r u).mp hu_Nr
            rw [hu_w₀] at hrw
            exact hw₀_nadj hrw
          rw [hemp, Finset.card_empty]
          omega
    have hcard_same' : ∀ w ∈ F_H.erase w₀,
        (H'.neighborFinset (Sum.inl w) ∩ H'.neighborFinset r').card =
          (H.neighborFinset w ∩ H.neighborFinset r).card := by
      intro w hw
      have hww₀ : w ≠ w₀ := (Finset.mem_erase.mp hw).1
      have hset_eq : H'.neighborFinset (Sum.inl w) ∩ H'.neighborFinset r' =
          (H.neighborFinset w ∩ H.neighborFinset r).map embInl := by
        ext p
        rw [Finset.mem_inter, hNr']
        cases p with
        | inl u =>
          rw [H'.mem_neighborFinset]
          change H'.Adj (Sum.inl w) (Sum.inl u) ∧ embInl u ∈ (H.neighborFinset r).map embInl ↔
            embInl u ∈ (H.neighborFinset w ∩ H.neighborFinset r).map embInl
          rw [Finset.mem_map', Finset.mem_map', Finset.mem_inter,
            H.mem_neighborFinset, H.mem_neighborFinset]
          dsimp only [H', splitStepGraph]
          constructor
          · rintro ⟨hpw, hur⟩
            refine ⟨?_, hur⟩
            rcases hpw with ⟨_, _, h⟩ | ⟨h1, _⟩ | ⟨hu_eq, _⟩
            · exact h
            · exact (hww₀ h1).elim
            · rw [hu_eq] at hur; exact (hw₀_nadj hur).elim
          · rintro ⟨hwu, hur⟩
            have hu_ne : u ≠ w₀ := fun h => by rw [h] at hur; exact hw₀_nadj hur
            exact ⟨Or.inl ⟨hww₀, hu_ne, hwu⟩, hur⟩
        | inr s =>
          have h1 : (Sum.inr s : W₁) ∉ (H.neighborFinset r).map embInl := by
            rw [Finset.mem_map]; rintro ⟨_, -, h⟩; cases h
          have h2 : (Sum.inr s : W₁) ∉ (H.neighborFinset w ∩ H.neighborFinset r).map embInl := by
            rw [Finset.mem_map]; rintro ⟨_, -, h⟩; cases h
          simp [h1, h2]
      rw [hset_eq, Finset.card_map]
    let M_old := (F_H.erase w₀).map embInl
    have hM_sub : M_old ⊆ F_H' := by
      intro y hy
      rcases Finset.mem_map.mp hy with ⟨w, hw, rfl⟩
      rcases Finset.mem_erase.mp hw with ⟨hww₀, hwF⟩
      rcases (Finset.mem_filter.mp hwF).2 with ⟨hwr, hnadj⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hwr (Sum.inl_injective h), ?_⟩
      dsimp only [H', splitStepGraph, r']
      rintro (⟨_, _, h⟩ | ⟨h1, _⟩ | ⟨h2, _⟩)
      · exact hnadj h
      · exact hw₀_ne h1.symm
      · exact hww₀ h2
    have hsum_H' :
        (∑ y ∈ F_H',
          let c := (H'.neighborFinset y ∩ H'.neighborFinset r').card; c * (c - 1) / 2) =
        ∑ w ∈ F_H.erase w₀,
          (let c := (H.neighborFinset w ∩ H.neighborFinset r).card; c * (c - 1) / 2) := by
      rw [← Finset.sum_subset hM_sub]
      · rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun w hw => ?_
        change (let c := (H'.neighborFinset (Sum.inl w) ∩ H'.neighborFinset r').card; c * (c - 1) / 2) = _
        rw [hcard_same' w hw]
      · intro y hy hynot
        apply hzero_new y hy
        rintro ⟨w, hw, rfl⟩
        exact hynot (Finset.mem_map.mpr ⟨w, hw, rfl⟩)
    rw [hsum_H', ← Finset.add_sum_erase F_H _ hw₀_fil]
    have hw₀_pos : 0 < (let c := (H.neighborFinset w₀ ∩ H.neighborFinset r).card; c * (c - 1) / 2) := by
      dsimp only
      set c := (H.neighborFinset w₀ ∩ H.neighborFinset r).card
      have : 2 ≤ c * (c - 1) := by
        have : 1 ≤ c - 1 := by omega
        nlinarith
      omega
    omega
  have hprob_le :
      unifProb (fun ω : PrioritySpace (Fin n) k Q => indepNhbdNonempty H r ω) ≤
        unifProb (fun ω₁ : PrioritySpace W₁ k Q => indepNhbdNonempty H' r' ω₁) := by
    rw [← unifProb_comp_inj (Ω₀ := PriorityCoord k Q)
      (Sum.inl : Fin n → W₁) Sum.inl_injective (indepNhbdNonempty H r)]
    let candPred (ω₁ : PrioritySpace W₁ k Q) (z : {z : Fin n // z ∈ H.neighborFinset w₀}) : Prop :=
      z.1 ∈ H.neighborFinset r ∧
      isAct ω₁ (Sum.inl z.1) ∧
      ∀ y : Fin n, y ≠ w₀ → H.Adj z.1 y → isAct ω₁ (Sum.inl y) →
        prio ω₁ (Sum.inl y) < prio ω₁ (Sum.inl z.1)
    let candSet (ω₁ : PrioritySpace W₁ k Q) : Finset {z : Fin n // z ∈ H.neighborFinset w₀} :=
      Finset.univ.filter (candPred ω₁)
    let score (ω₁ : PrioritySpace W₁ k Q) (z : {z : Fin n // z ∈ H.neighborFinset w₀}) : ℕ :=
      prio ω₁ (Sum.inl z.1) * (n + 1) + z.1.1
    have hscore_inj : ∀ ω₁, Function.Injective (score ω₁) := by
      intro ω₁ z₁ z₂ h
      have h1 : z₁.1.1 < n + 1 := Nat.lt_succ_of_lt z₁.1.2
      have h2 : z₂.1.1 < n + 1 := Nat.lt_succ_of_lt z₂.1.2
      have hrem : z₁.1.1 = z₂.1.1 := by
        have := congrArg (· % (n + 1)) h
        simpa [score, Nat.mul_add_mod, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] using this
      exact Subtype.ext (Fin.ext hrem)
    let targetX (ω₁ : PrioritySpace W₁ k Q) : W₁ :=
      if hne : (candSet ω₁).Nonempty then
        let m_val := ((candSet ω₁).image (score ω₁)).max' (hne.image _)
        have hex : ∃ z ∈ candSet ω₁, score ω₁ z = m_val :=
          Finset.mem_image.mp (Finset.max'_mem _ _)
        xOf (Classical.choose hex)
      else
        Sum.inl w₀
    have htarget_not_inl_ne : ∀ ω₁ (v : Fin n), v ≠ w₀ → targetX ω₁ ≠ Sum.inl v := by
      intro ω₁ v hvw₀
      dsimp only [targetX]
      split_ifs with hne
      · dsimp only [xOf]
        cases φ _ with
        | none => exact fun h => hvw₀ (Sum.inl_injective h).symm
        | some i => exact fun h => by cases h
      · exact fun h => hvw₀ (Sum.inl_injective h).symm
    let ψFun (ω₁ : PrioritySpace W₁ k Q) : PrioritySpace W₁ k Q :=
      fun z => ω₁ (Equiv.swap (Sum.inl w₀) (targetX ω₁) z)
    have hψ_inl_ne : ∀ ω₁ (v : Fin n), v ≠ w₀ → ψFun ω₁ (Sum.inl v) = ω₁ (Sum.inl v) := by
      intro ω₁ v hvw₀
      dsimp only [ψFun]
      rw [Equiv.swap_apply_of_ne_of_ne (fun h => hvw₀ (Sum.inl_injective h))
        (Ne.symm (htarget_not_inl_ne ω₁ v hvw₀))]
    have htarget_psi : ∀ ω₁, targetX (ψFun ω₁) = targetX ω₁ := by
      intro ω₁
      have hcand_eq : candSet (ψFun ω₁) = candSet ω₁ := by
        ext z
        have hzw₀ : z.1 ≠ w₀ := fun h => by
          have hz := (H.mem_neighborFinset w₀ z.1).mp z.2
          rw [h] at hz
          exact H.loopless.irrefl w₀ hz
        simp only [candSet, Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [candPred, isAct, prio]
        rw [hψ_inl_ne ω₁ z.1 hzw₀]
        exact and_congr_right fun _ => and_congr_right fun _ =>
          forall_congr' fun y => imp_congr_right fun hyw₀ => by rw [hψ_inl_ne ω₁ y hyw₀]
      have hscore_eq : ∀ z, score (ψFun ω₁) z = score ω₁ z := by
        intro z
        have hzw₀ : z.1 ≠ w₀ := fun h => by
          have hz := (H.mem_neighborFinset w₀ z.1).mp z.2
          rw [h] at hz
          exact H.loopless.irrefl w₀ hz
        simp only [score, prio, hψ_inl_ne ω₁ z.1 hzw₀]
      dsimp only [targetX]
      by_cases hne : (candSet ω₁).Nonempty
      · have hne' : (candSet (ψFun ω₁)).Nonempty := by rwa [hcand_eq]
        rw [dite_eq_left hne', dite_eq_left hne]
        congr 1
        apply hscore_inj ω₁
        have hspec1 := Classical.choose_spec
          (Finset.mem_image.mp (Finset.max'_mem ((candSet (ψFun ω₁)).image (score (ψFun ω₁))) (hne'.image _)))
        have hspec2 := Classical.choose_spec
          (Finset.mem_image.mp (Finset.max'_mem ((candSet ω₁).image (score ω₁)) (hne.image _)))
        have himg_eq : (candSet (ψFun ω₁)).image (score (ψFun ω₁)) = (candSet ω₁).image (score ω₁) := by
          rw [hcand_eq]
          ext m; simp [hscore_eq]
        rw [← hscore_eq, hspec1.2, hspec2.2]
        congr 1
      · have hne' : ¬ (candSet (ψFun ω₁)).Nonempty := by rwa [hcand_eq]
        rw [dite_eq_right hne', dite_eq_right hne]
    have hψ_invol : Function.Involutive ψFun := by
      intro ω₁
      funext z
      dsimp only [ψFun]
      rw [htarget_psi ω₁, Equiv.swap_apply_self]
    let Ψ : PrioritySpace W₁ k Q ≃ PrioritySpace W₁ k Q := hψ_invol.toPerm
    apply unifProb_le_of_bijective_imp Ψ
    intro ω₁ ⟨u, hu_Nr, hu_I⟩
    have hu_ne_w₀ : u ≠ w₀ := fun h => by
      have hrw := (H.mem_neighborFinset r u).mp hu_Nr
      rw [h] at hrw; exact hw₀_nadj hrw
    by_cases hu_Nw₀ : u ∈ H.neighborFinset w₀
    · let zu : {z : Fin n // z ∈ H.neighborFinset w₀} := ⟨u, hu_Nw₀⟩
      have hzu_cand : zu ∈ candSet ω₁ := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ zu, hu_Nr, hu_I.1, ?_⟩
        intro y _ hadj hy_act
        exact hu_I.2 y hadj hy_act
      have hne : (candSet ω₁).Nonempty := ⟨zu, hzu_cand⟩
      let hex := Finset.mem_image.mp (Finset.max'_mem ((candSet ω₁).image (score ω₁)) (hne.image _))
      let zStar := Classical.choose hex
      have hzStar_spec := Classical.choose_spec hex
      have hzStar_cand : zStar ∈ candSet ω₁ := hzStar_spec.1
      have htarget_eq : targetX ω₁ = xOf zStar := by
        dsimp only [targetX]; rw [dite_eq_left hne]
      rcases (Finset.mem_filter.mp hzStar_cand).2 with ⟨hzStar_Nr, hzStar_act, hzStar_surv⟩
      have hzStar_ne_w₀ : zStar.1 ≠ w₀ := fun h => by
        have hz := (H.mem_neighborFinset w₀ zStar.1).mp zStar.2
        rw [h] at hz; exact H.loopless.irrefl w₀ hz
      have hprio_ge : prio ω₁ (Sum.inl u) ≤ prio ω₁ (Sum.inl zStar.1) := by
        have hsc_le : score ω₁ zu ≤ score ω₁ zStar := by
          rw [hzStar_spec.2]
          exact Finset.le_max' _ _ (Finset.mem_image_of_mem (score ω₁) hzu_cand)
        dsimp only [score] at hsc_le
        have h1 : zu.1.1 < n + 1 := Nat.lt_succ_of_lt zu.1.2
        have h2 : zStar.1.1 < n + 1 := Nat.lt_succ_of_lt zStar.1.2
        by_contra hlt
        have : prio ω₁ (Sum.inl zStar.1) + 1 ≤ prio ω₁ (Sum.inl u) := by omega
        nlinarith
      refine ⟨Sum.inl zStar.1, ?_, ?_⟩
      · rw [hNr', Finset.mem_map]
        exact ⟨zStar.1, hzStar_Nr, rfl⟩
      · refine ⟨?_, ?_⟩
        · change isAct (ψFun ω₁) (Sum.inl zStar.1)
          unfold isAct; rw [hψ_inl_ne ω₁ zStar.1 hzStar_ne_w₀]; exact hzStar_act
        · intro y' hadj' hy'_act
          change prio (ψFun ω₁) y' < prio (ψFun ω₁) (Sum.inl zStar.1)
          have hprio_zStar : prio (ψFun ω₁) (Sum.inl zStar.1) = prio ω₁ (Sum.inl zStar.1) := by
            unfold prio; rw [hψ_inl_ne ω₁ zStar.1 hzStar_ne_w₀]
          rw [hprio_zStar]
          have hy'_cases :
              (∃ y : Fin n, y ≠ w₀ ∧ H.Adj zStar.1 y ∧ y' = Sum.inl y) ∨ y' = xOf zStar := by
            cases y' with
            | inl y =>
              dsimp only [H', splitStepGraph] at hadj'
              rcases hadj' with ⟨_, hyw₀, hadj_y⟩ | ⟨h1, _⟩ | ⟨hy_eq, hz', hφz'⟩
              · exact Or.inl ⟨y, hyw₀, hadj_y, rfl⟩
              · exact (hzStar_ne_w₀ h1).elim
              · right
                rw [hy_eq]
                have hsub_eq : (⟨zStar.1, hz'⟩ : {z // z ∈ H.neighborFinset w₀}) = zStar := rfl
                rw [hsub_eq] at hφz'
                dsimp only [xOf]; rw [hφz']
            | inr s =>
              cases s with
              | inl i =>
                dsimp only [H', splitStepGraph] at hadj'
                rcases hadj' with ⟨hz', hφz'⟩
                right
                have hsub_eq : (⟨zStar.1, hz'⟩ : {z // z ∈ H.neighborFinset w₀}) = zStar := rfl
                rw [hsub_eq] at hφz'
                dsimp only [xOf]; rw [hφz']
              | inr j =>
                dsimp only [H', splitStepGraph] at hadj'
                exact (hzStar_ne_w₀ hadj').elim
          rcases hy'_cases with ⟨y, hyw₀, hadj_y, rfl⟩ | rfl
          · have hy_act_orig : isAct ω₁ (Sum.inl y) := by
              change isAct (ψFun ω₁) (Sum.inl y) at hy'_act
              unfold isAct at hy'_act ⊢
              rwa [hψ_inl_ne ω₁ y hyw₀] at hy'_act
            have hprio_y : prio (ψFun ω₁) (Sum.inl y) = prio ω₁ (Sum.inl y) := by
              unfold prio; rw [hψ_inl_ne ω₁ y hyw₀]
            rw [hprio_y]
            exact hzStar_surv y hyw₀ hadj_y hy_act_orig
          · have hswap_val : ψFun ω₁ (xOf zStar) = ω₁ (Sum.inl w₀) := by
              dsimp only [ψFun]
              rw [← htarget_eq, Equiv.swap_apply_right]
            have hw₀_act : isAct ω₁ (Sum.inl w₀) := by
              change isAct (ψFun ω₁) (xOf zStar) at hy'_act
              unfold isAct at hy'_act ⊢
              rwa [hswap_val] at hy'_act
            have hprio_x : prio (ψFun ω₁) (xOf zStar) = prio ω₁ (Sum.inl w₀) := by
              unfold prio; rw [hswap_val]
            rw [hprio_x]
            have hadj_uw₀ : H.Adj u w₀ :=
              H.adj_symm ((H.mem_neighborFinset w₀ u).mp hu_Nw₀)
            have hw₀_lt_u : prio ω₁ (Sum.inl w₀) < prio ω₁ (Sum.inl u) :=
              hu_I.2 w₀ hadj_uw₀ hw₀_act
            exact lt_of_lt_of_le hw₀_lt_u hprio_ge
    · refine ⟨Sum.inl u, ?_, ?_⟩
      · rw [hNr', Finset.mem_map]
        exact ⟨u, hu_Nr, rfl⟩
      · refine ⟨?_, ?_⟩
        · change isAct (ψFun ω₁) (Sum.inl u)
          unfold isAct; rw [hψ_inl_ne ω₁ u hu_ne_w₀]; exact hu_I.1
        · intro y' hadj' hy'_act
          change prio (ψFun ω₁) y' < prio (ψFun ω₁) (Sum.inl u)
          have hprio_u : prio (ψFun ω₁) (Sum.inl u) = prio ω₁ (Sum.inl u) := by
            unfold prio; rw [hψ_inl_ne ω₁ u hu_ne_w₀]
          rw [hprio_u]
          cases y' with
          | inl y =>
            dsimp only [H', splitStepGraph] at hadj'
            rcases hadj' with ⟨_, hyw₀, hadj_y⟩ | ⟨h1, _⟩ | ⟨_, hu', _⟩
            · have hy_act_orig : isAct ω₁ (Sum.inl y) := by
                change isAct (ψFun ω₁) (Sum.inl y) at hy'_act
                unfold isAct at hy'_act ⊢
                rwa [hψ_inl_ne ω₁ y hyw₀] at hy'_act
              have hprio_y : prio (ψFun ω₁) (Sum.inl y) = prio ω₁ (Sum.inl y) := by
                unfold prio; rw [hψ_inl_ne ω₁ y hyw₀]
              rw [hprio_y]
              exact hu_I.2 y hadj_y hy_act_orig
            · exact (hu_ne_w₀ h1).elim
            · exact (hu_Nw₀ hu').elim
          | inr s =>
            cases s with
            | inl i =>
              dsimp only [H', splitStepGraph] at hadj'
              exact (hu_Nw₀ hadj'.1).elim
            | inr j =>
              dsimp only [H', splitStepGraph] at hadj'
              exact (hu_ne_w₀ hadj').elim
  let m : ℕ := Fintype.card W₁
  let eFin : W₁ ≃ Fin m := Fintype.equivFin W₁
  let H₁ : SimpleGraph (Fin m) := H'.map eFin.toEmbedding
  let r₁ : Fin m := eFin r'
  let iso : H' ≃g H₁ := SimpleGraph.Iso.map eFin H'
  refine ⟨m, H₁, inferInstance, r₁, ?_, ?_, ?_, ?_⟩
  · intro x
    have := iso.symm.degree_eq x
    rw [← this]
    exact hH'_reg (iso.symm x)
  · rw [← hedge_preserved]
    exact induce_neighborSet_edgeFinset_card_eq_of_iso iso r'
  · refine lt_of_eq_of_lt ?_ hpot_lt
    unfold outsideCommonPotential
    refine (Finset.sum_bij (fun y _ => eFin y)
      (fun y hy => ?_) (fun _ _ _ _ h => eFin.injective h) (fun z hz => ?_) (fun y _ => ?_)).symm
    · rcases (Finset.mem_filter.mp hy).2 with ⟨hyr, hnr⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun h => hyr (eFin.injective h), fun h => hnr (iso.map_adj_iff.mp h)⟩
    · rcases (Finset.mem_filter.mp hz).2 with ⟨hzr, hnr⟩
      refine ⟨eFin.symm z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, eFin.apply_symm_apply z⟩
      · intro h; apply hzr; dsimp only [r₁]; rw [← h, eFin.apply_symm_apply]
      · intro h; apply hnr
        have hadj := iso.map_adj_iff.mpr h
        change H₁.Adj r₁ (eFin (eFin.symm z)) at hadj
        rwa [eFin.apply_symm_apply] at hadj
    · dsimp only
      have hcard_eq : (H'.neighborFinset y ∩ H'.neighborFinset r').card =
          (H₁.neighborFinset (eFin y) ∩ H₁.neighborFinset r₁).card := by
        refine Finset.card_bij (fun u _ => eFin u)
          (fun u hu => ?_) (fun _ _ _ _ h => eFin.injective h) (fun v hv => ?_)
        · rcases Finset.mem_inter.mp hu with ⟨h1, h2⟩
          exact Finset.mem_inter.mpr
            ⟨(H₁.mem_neighborFinset _ _).mpr (iso.map_adj_iff.mpr ((H'.mem_neighborFinset _ _).mp h1)),
             (H₁.mem_neighborFinset _ _).mpr (iso.map_adj_iff.mpr ((H'.mem_neighborFinset _ _).mp h2))⟩
        · rcases Finset.mem_inter.mp hv with ⟨h1, h2⟩
          refine ⟨eFin.symm v, Finset.mem_inter.mpr ⟨?_, ?_⟩, eFin.apply_symm_apply v⟩
          · rw [H'.mem_neighborFinset]
            have hv_eq : v = eFin (eFin.symm v) := (eFin.apply_symm_apply v).symm
            have h1' := (H₁.mem_neighborFinset _ _).mp h1
            rw [hv_eq] at h1'
            exact iso.map_adj_iff.mp h1'
          · rw [H'.mem_neighborFinset]
            have hv_eq : v = eFin (eFin.symm v) := (eFin.apply_symm_apply v).symm
            have h2' := (H₁.mem_neighborFinset _ _).mp h2
            rw [hv_eq] at h2'
            exact iso.map_adj_iff.mp h2'
      rw [hcard_eq]
  · refine le_trans hprob_le ?_
    let Ψ_fin : PrioritySpace W₁ k Q ≃ PrioritySpace (Fin m) k Q :=
      Equiv.piCongrLeft' (fun _ => PriorityCoord k Q) eFin
    apply unifProb_le_of_bijective_imp Ψ_fin
    intro ω₁ ⟨u, hu_Nr, hu_I⟩
    refine ⟨eFin u, ?_, ?_⟩
    · rw [H₁.mem_neighborFinset]
      exact iso.map_adj_iff.mpr ((H'.mem_neighborFinset _ _).mp hu_Nr)
    · refine ⟨?_, ?_⟩
      · change (ω₁ (eFin.symm (eFin u))).1.1 = 0
        rw [eFin.symm_apply_apply]
        exact hu_I.1
      · intro v' hadj' hv'_act
        have hadj_orig : H'.Adj u (eFin.symm v') := by
          have hv'_eq : v' = eFin (eFin.symm v') := (eFin.apply_symm_apply v').symm
          rw [hv'_eq] at hadj'
          exact iso.map_adj_iff.mp hadj'
        have hv_act_orig : isAct ω₁ (eFin.symm v') := hv'_act
        have hlt := hu_I.2 (eFin.symm v') hadj_orig hv_act_orig
        unfold prio at hlt ⊢
        change (ω₁ (eFin.symm v')).2.1 < (ω₁ (eFin.symm (eFin u))).2.1
        rwa [eFin.symm_apply_apply]

/-- **Claim 2.3 (Exact Bijective Outside-Common-Neighbor Reduction)**:
For any `Δ`-regular simple graph `H` on a finite type `W` and any `r : W`, there exist `m : ℕ`, a
`Δ`-regular simple graph `H₀` on `Fin m`, and `r₀ : Fin m` satisfying `NoOutsideCommonNeighbor H₀ r₀`,
with identical neighborhood edge count and `unifProb_H(I_r ≠ ∅) ≤ unifProb_{H₀}(I_{r₀} ≠ ∅)`. -/
theorem exists_noOutsideCommonNeighbor_regular {W : Type*} [Fintype W] [DecidableEq W]
    {Δ k Q : ℕ} (hk : 0 < k) (hQ : 0 < Q)
    (H : SimpleGraph W) [DecidableRel H.Adj] (r : W)
    (hreg : H.IsRegularOfDegree Δ) :
    ∃ (m : ℕ) (H₀ : SimpleGraph (Fin m)) (_ : DecidableRel H₀.Adj) (r₀ : Fin m),
      H₀.IsRegularOfDegree Δ ∧
      NoOutsideCommonNeighbor H₀ r₀ ∧
      (H₀.induce (H₀.neighborSet r₀)).edgeFinset.card =
        (H.induce (H.neighborSet r)).edgeFinset.card ∧
      unifProb (fun ω : PrioritySpace W k Q => indepNhbdNonempty H r ω) ≤
        unifProb (fun ω : PrioritySpace (Fin m) k Q => indepNhbdNonempty H₀ r₀ ω) := by
  have _ : Nonempty (PriorityCoord k Q) := nonempty_priorityCoord hk hQ
  let n₀ := Fintype.card W
  let e₀ : W ≃ Fin n₀ := Fintype.equivFin W
  let H_init : SimpleGraph (Fin n₀) := H.map e₀.toEmbedding
  let r_init : Fin n₀ := e₀ r
  let iso₀ : H ≃g H_init := SimpleGraph.Iso.map e₀ H
  have hreg_init : H_init.IsRegularOfDegree Δ := fun x => by
    rw [← iso₀.symm.degree_eq x]; exact hreg _
  have hedge_init :
      (H_init.induce (H_init.neighborSet r_init)).edgeFinset.card =
        (H.induce (H.neighborSet r)).edgeFinset.card :=
    induce_neighborSet_edgeFinset_card_eq_of_iso iso₀ r
  have hprob_init :
      unifProb (fun ω : PrioritySpace W k Q => indepNhbdNonempty H r ω) ≤
        unifProb (fun ω : PrioritySpace (Fin n₀) k Q => indepNhbdNonempty H_init r_init ω) := by
    let Ψ₀ : PrioritySpace W k Q ≃ PrioritySpace (Fin n₀) k Q :=
      Equiv.piCongrLeft' (fun _ => PriorityCoord k Q) e₀
    apply unifProb_le_of_bijective_imp Ψ₀
    intro ω ⟨u, hu_Nr, hu_I⟩
    refine ⟨e₀ u, (H_init.mem_neighborFinset _ _).mpr
      (iso₀.map_adj_iff.mpr ((H.mem_neighborFinset _ _).mp hu_Nr)), ?_⟩
    refine ⟨?_, ?_⟩
    · change (ω (e₀.symm (e₀ u))).1.1 = 0
      rw [e₀.symm_apply_apply]; exact hu_I.1
    · intro v' hadj' hv'_act
      have hadj_orig : H.Adj u (e₀.symm v') := by
        have hv'_eq : v' = e₀ (e₀.symm v') := (e₀.apply_symm_apply v').symm
        rw [hv'_eq] at hadj'
        exact iso₀.map_adj_iff.mp hadj'
      have hlt := hu_I.2 (e₀.symm v') hadj_orig hv'_act
      unfold prio at hlt ⊢
      change (ω (e₀.symm v')).2.1 < (ω (e₀.symm (e₀ u))).2.1
      rwa [e₀.symm_apply_apply]
  suffices hind : ∀ P : ℕ, ∀ (n : ℕ) (Hn : SimpleGraph (Fin n)) [DecidableRel Hn.Adj] (rn : Fin n),
      outsideCommonPotential Hn rn ≤ P →
      Hn.IsRegularOfDegree Δ →
      ∃ (m : ℕ) (H₀ : SimpleGraph (Fin m)) (_ : DecidableRel H₀.Adj) (r₀ : Fin m),
        H₀.IsRegularOfDegree Δ ∧
        NoOutsideCommonNeighbor H₀ r₀ ∧
        (H₀.induce (H₀.neighborSet r₀)).edgeFinset.card =
          (Hn.induce (Hn.neighborSet rn)).edgeFinset.card ∧
        unifProb (fun ω : PrioritySpace (Fin n) k Q => indepNhbdNonempty Hn rn ω) ≤
          unifProb (fun ω : PrioritySpace (Fin m) k Q => indepNhbdNonempty H₀ r₀ ω) by
    rcases hind (outsideCommonPotential H_init r_init) n₀ H_init r_init (le_refl _) hreg_init with
      ⟨m, H₀, inst₀, r₀, h1, h2, h3, h4⟩
    exact ⟨m, H₀, inst₀, r₀, h1, h2, h3.trans hedge_init, le_trans hprob_init h4⟩
  intro P
  induction P with
  | zero =>
    intro n Hn _ rn hP0 hreg_n
    exact ⟨n, Hn, inferInstance, rn, hreg_n,
      noOutsideCommonNeighbor_of_potential_zero Hn rn (Nat.eq_zero_of_le_zero hP0), rfl, le_refl _⟩
  | succ P' ih =>
    intro n Hn _ rn hP hreg_n
    rcases Nat.eq_zero_or_pos (outsideCommonPotential Hn rn) with h0 | hpos
    · exact ⟨n, Hn, inferInstance, rn, hreg_n,
        noOutsideCommonNeighbor_of_potential_zero Hn rn h0, rfl, le_refl _⟩
    · rcases split_step_regular_fin hk hQ Hn rn hreg_n hpos with
        ⟨m₁, H₁, inst₁, r₁, hreg₁, hedge₁, hpot₁, hprob₁⟩
      let _ : DecidableRel H₁.Adj := inst₁
      rcases ih m₁ H₁ r₁ (by omega) hreg₁ with ⟨m, H₀, inst₀, r₀, hreg₀, hno₀, hedge₀, hprob₀⟩
      exact ⟨m, H₀, inst₀, r₀, hreg₀, hno₀, hedge₀.trans hedge₁, le_trans hprob₁ hprob₀⟩

end OutsideCommonNeighborReduction

section FiniteMomentBounds

private lemma sum_fin_sub_eq_sum_range_succ (Q : ℕ) (g : ℝ → ℝ) :
    (∑ j : Fin Q, g ((Q - j.1 : ℕ) : ℝ)) =
      ∑ i ∈ Finset.range Q, g ((i : ℝ) + 1) := by
  refine Finset.sum_bij (fun (j : Fin Q) _ => Q - 1 - j.1)
    (fun j _ => Finset.mem_range.mpr (by omega))
    (fun j₁ _ j₂ _ h => Fin.ext (by omega))
    (fun i hi => ⟨⟨Q - 1 - i, by have := Finset.mem_range.mp hi; omega⟩, Finset.mem_univ _, by
      dsimp only
      have := Finset.mem_range.mp hi
      omega⟩)
    (fun j _ => ?_)
  have h1 : Q - j.1 = (Q - 1 - j.1) + 1 := by omega
  rw [h1, Nat.cast_add, Nat.cast_one]

/-- Exact discrete single-vertex retention probability in any simple graph `H`:
`ℙ(v ∈ I) = (1 / (k * Q)) * ∑ i ∈ range Q, (1 - (i + 1) / (k * Q))^(H.degree v)`. -/
theorem single_vertex_inIndepSet_prob_eq {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {k Q : ℕ} (hk : 0 < k) (hQ : 0 < Q) (v : W) :
    unifProb (fun ω : PrioritySpace W k Q => inIndepSet H ω v) =
      (1 / ((k : ℝ) * (Q : ℝ))) *
        ∑ i ∈ Finset.range Q, (1 - ((i : ℝ) + 1) / ((k : ℝ) * (Q : ℝ))) ^ (H.degree v) := by
  have _ : Nonempty (PriorityCoord k Q) := nonempty_priorityCoord hk hQ
  let E_j (j : Fin Q) (ω : PrioritySpace W k Q) : Prop :=
    ω v = (⟨0, hk⟩, j) ∧ ∀ u ∈ H.neighborFinset v, ¬ isAct ω u ∨ prio ω u < j.1
  have heq : unifProb (fun ω : PrioritySpace W k Q => inIndepSet H ω v) =
      unifProb (fun ω : PrioritySpace W k Q => ∃ j ∈ (Finset.univ : Finset (Fin Q)), E_j j ω) := by
    apply unifProb_congr
    intro ω
    constructor
    · rintro ⟨hact, hsurv⟩
      have hfirst : (ω v).1 = ⟨0, hk⟩ := Fin.ext hact
      refine ⟨(ω v).2, Finset.mem_univ _, Prod.ext hfirst rfl, ?_⟩
      intro u hu
      by_cases hu_act : isAct ω u
      · exact Or.inr (hsurv u ((H.mem_neighborFinset v u).mp hu) hu_act)
      · exact Or.inl hu_act
    · rintro ⟨j, -, hv_eq, hsurv⟩
      have hact : isAct ω v := by unfold isAct; rw [hv_eq]
      have hprio : prio ω v = j.1 := by unfold prio; rw [hv_eq]
      refine ⟨hact, fun u hadj hu_act => ?_⟩
      rw [hprio]
      rcases hsurv u ((H.mem_neighborFinset v u).mpr hadj) with hn | hlt
      · exact (hn hu_act).elim
      · exact hlt
  rw [heq, unifProb_disjoint_biUnion Finset.univ E_j (fun j₁ _ j₂ _ hne ω ⟨h1, h2⟩ =>
    hne (Prod.mk.inj (h1.1.symm.trans h2.1)).2)]
  have hEach : ∀ j : Fin Q,
      unifProb (E_j j) =
        (1 / ((k : ℝ) * (Q : ℝ))) * (1 - ((Q - j.1 : ℕ) : ℝ) / ((k : ℝ) * (Q : ℝ))) ^ (H.degree v) := by
    intro j
    have hnotMem : v ∉ H.neighborFinset v := by
      rw [H.mem_neighborFinset]; exact H.loopless.irrefl v
    let P_coord (x : W) (c : PriorityCoord k Q) : Prop :=
      if x = v then c = (⟨0, hk⟩, j) else (c.1.1 ≠ 0 ∨ c.2.1 < j.1)
    have hEj_eq : unifProb (E_j j) =
        unifProb (fun ω : PrioritySpace W k Q =>
          ∀ x ∈ insert v (H.neighborFinset v), P_coord x (ω x)) := by
      apply unifProb_congr
      intro ω
      simp only [Finset.mem_insert, forall_eq_or_imp, P_coord, ↓reduceIte]
      refine and_congr_right fun _ => forall₂_congr fun u hu => ?_
      have huv : u ≠ v := fun h => hnotMem (h ▸ hu)
      simp [huv, isAct, prio]
    rw [hEj_eq, unifProb_forall_singleton (insert v (H.neighborFinset v)) P_coord,
      Finset.prod_insert hnotMem]
    have hv_p : unifProb (fun ω : PrioritySpace W k Q => P_coord v (ω v)) =
        1 / ((k : ℝ) * (Q : ℝ)) := by
      simpa [P_coord] using priorityCoord_eq_prob hk hQ v (⟨0, hk⟩, j)
    have hu_p : ∀ u ∈ H.neighborFinset v,
        unifProb (fun ω : PrioritySpace W k Q => P_coord u (ω u)) =
          1 - ((Q - j.1 : ℕ) : ℝ) / ((k : ℝ) * (Q : ℝ)) := by
      intro u hu
      have huv : u ≠ v := fun h => hnotMem (h ▸ hu)
      have hcongr : unifProb (fun ω : PrioritySpace W k Q => P_coord u (ω u)) =
          unifProb (fun ω : PrioritySpace W k Q => ¬ isAct ω u ∨ prio ω u < j.1) :=
        unifProb_congr fun ω => by simp [P_coord, huv, isAct, prio]
      rw [hcongr]
      exact priorityCoord_survive_prob hk hQ u j
    rw [hv_p, Finset.prod_congr rfl hu_p, Finset.prod_const,
      SimpleGraph.card_neighborFinset_eq_degree]
  simp_rw [hEach, ← Finset.mul_sum]
  congr 1
  exact sum_fin_sub_eq_sum_range_succ Q (fun x => (1 - x / ((k : ℝ) * (Q : ℝ))) ^ H.degree v)

/-- On any `Δ`-regular simple graph `H`, `Finset.expect Finset.univ (indepNhbdCount H r)` depends only on
`(Δ, k, Q)` and is therefore preserved identically under Claim 2.3 reductions. -/
lemma unifExpect_indepNhbdCount_regular {W : Type*} [Fintype W] [DecidableEq W]
    {Δ k Q : ℕ} (hk : 0 < k) (hQ : 0 < Q)
    (H : SimpleGraph W) [DecidableRel H.Adj] (r : W) (hreg : H.IsRegularOfDegree Δ) :
    Finset.expect Finset.univ (fun ω : PrioritySpace W k Q => indepNhbdCount H r ω) =
      (Δ : ℝ) * ((1 / ((k : ℝ) * (Q : ℝ))) *
        ∑ i ∈ Finset.range Q, (1 - ((i : ℝ) + 1) / ((k : ℝ) * (Q : ℝ))) ^ Δ) := by
  have hcount : ∀ ω : PrioritySpace W k Q,
      indepNhbdCount H r ω =
        ∑ v ∈ H.neighborFinset r, if inIndepSet H ω v then (1 : ℝ) else 0 := by
    intro ω
    unfold indepNhbdCount
    rw [Finset.sum_boole]
  rw [Finset.expect_congr rfl (fun ω _ => hcount ω), Finset.expect_sum_comm]
  have hterm : ∀ v ∈ H.neighborFinset r,
      Finset.expect Finset.univ (fun ω : PrioritySpace W k Q => if inIndepSet H ω v then (1 : ℝ) else 0) =
        (1 / ((k : ℝ) * (Q : ℝ))) *
          ∑ i ∈ Finset.range Q, (1 - ((i : ℝ) + 1) / ((k : ℝ) * (Q : ℝ))) ^ Δ := by
    intro v _
    rw [expect_indicator, single_vertex_inIndepSet_prob_eq H hk hQ v, hreg v]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree,
    hreg r, nsmul_eq_mul]

lemma unifExpect_indepNhbdCount_regular_eq {W₁ W₂ : Type*}
    [Fintype W₁] [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂]
    {Δ k Q : ℕ} (hk : 0 < k) (hQ : 0 < Q)
    (H₁ : SimpleGraph W₁) [DecidableRel H₁.Adj] (r₁ : W₁) (hreg₁ : H₁.IsRegularOfDegree Δ)
    (H₂ : SimpleGraph W₂) [DecidableRel H₂.Adj] (r₂ : W₂) (hreg₂ : H₂.IsRegularOfDegree Δ) :
    Finset.expect Finset.univ (fun ω : PrioritySpace W₁ k Q => indepNhbdCount H₁ r₁ ω) =
      Finset.expect Finset.univ (fun ω : PrioritySpace W₂ k Q => indepNhbdCount H₂ r₂ ω) := by
  rw [unifExpect_indepNhbdCount_regular hk hQ H₁ r₁ hreg₁,
      unifExpect_indepNhbdCount_regular hk hQ H₂ r₂ hreg₂]

/-- Quantitative single-vertex retention bounds on a vertex `v` of degree `Δ ≥ 1` when `k ≥ 2` and
`γ = Δ / k ≤ Q`:
`(1 - exp(-γ)) / Δ - (2 * γ² / Δ² + γ / (Δ * Q)) ≤ ℙ(v ∈ I) ≤ (1 - exp(-γ)) / Δ`. -/
theorem single_vertex_inIndepSet_prob_bounds {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {Δ k Q : ℕ}
    (hΔ : 1 ≤ Δ) (hk : 2 ≤ k) (hQ : 1 ≤ Q) (v : W) (hdeg : H.degree v = Δ)
    (hγQ : ((Δ : ℝ) / (k : ℝ)) ≤ (Q : ℝ)) :
    let γ : ℝ := (Δ : ℝ) / (k : ℝ)
    (1 - Real.exp (-γ)) / (Δ : ℝ) - (2 * γ ^ 2 / (Δ : ℝ) ^ 2 + γ / ((Δ : ℝ) * (Q : ℝ))) ≤
      unifProb (fun ω : PrioritySpace W k Q => inIndepSet H ω v) ∧
    unifProb (fun ω : PrioritySpace W k Q => inIndepSet H ω v) ≤
      (1 - Real.exp (-γ)) / (Δ : ℝ) := by
  have _ : Nonempty (PriorityCoord k Q) := nonempty_priorityCoord (by omega) (by omega)
  intro γ
  have hk_pos : 0 < k := by omega
  have hQ_pos : 0 < Q := by omega
  have hΔ_r : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ
  have hk_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hQ_r : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ_pos
  have hγ_pos : 0 < γ := div_pos hΔ_r hk_r
  let u : ℝ := γ / (Q : ℝ)
  have hu_pos : 0 < u := div_pos hγ_pos hQ_r
  have hu_le1 : u ≤ 1 := (div_le_one hQ_r).mpr hγQ
  rw [single_vertex_inIndepSet_prob_eq H hk_pos hQ_pos v, hdeg]
  -- Upper bound: `(1 - x)^Δ ≤ exp (- Δ * x)`:
  have hupper_term : ∀ i ∈ Finset.range Q,
      (1 - ((i : ℝ) + 1) / ((k : ℝ) * (Q : ℝ))) ^ Δ ≤ Real.exp (-(u * ((i : ℝ) + 1))) := by
    intro i hi
    have hi_le : (i : ℝ) + 1 ≤ (Q : ℝ) := by
      have : i + 1 ≤ Q := Finset.mem_range.mp hi
      exact_mod_cast this
    have hx_nn : 0 ≤ ((i : ℝ) + 1) / ((k : ℝ) * (Q : ℝ)) := by positivity
    have hx_le1 : ((i : ℝ) + 1) / ((k : ℝ) * (Q : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
      nlinarith
    have h1 : 1 - ((i : ℝ) + 1) / ((k : ℝ) * (Q : ℝ)) ≤
        Real.exp (-(((i : ℝ) + 1) / ((k : ℝ) * (Q : ℝ)))) := by
      linarith [Real.add_one_le_exp (-(((i : ℝ) + 1) / ((k : ℝ) * (Q : ℝ))))]
    calc
      (1 - ((i : ℝ) + 1) / ((k : ℝ) * (Q : ℝ))) ^ Δ
          ≤ (Real.exp (-(((i : ℝ) + 1) / ((k : ℝ) * (Q : ℝ))))) ^ Δ :=
            pow_le_pow_left₀ (by linarith) h1 Δ
      _ = Real.exp (-((Δ : ℝ) * (((i : ℝ) + 1) / ((k : ℝ) * (Q : ℝ))))) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
      _ = Real.exp (-(u * ((i : ℝ) + 1))) := by
            congr 1; unfold u γ; ring
  -- Lower bound: `(1 - x)^Δ ≥ exp (-2 * γ² / Δ) * exp (- u * (i + 1))` since `0 ≤ x ≤ 1 / k ≤ 1 / 2`:
  have hlower_term : ∀ i ∈ Finset.range Q,
      Real.exp (-(2 * γ ^ 2 / (Δ : ℝ))) * Real.exp (-(u * ((i : ℝ) + 1))) ≤
        (1 - ((i : ℝ) + 1) / ((k : ℝ) * (Q : ℝ))) ^ Δ := by
    intro i hi
    set x : ℝ := ((i : ℝ) + 1) / ((k : ℝ) * (Q : ℝ))
    have hi_le : (i : ℝ) + 1 ≤ (Q : ℝ) := by
      have : i + 1 ≤ Q := Finset.mem_range.mp hi
      exact_mod_cast this
    have hx0 : 0 ≤ x := by unfold x; positivity
    have hx_le_inv_k : x ≤ 1 / (k : ℝ) := by
      dsimp only [x]
      have : ((i : ℝ) + 1) / ((k : ℝ) * (Q : ℝ)) = (((i : ℝ) + 1) / (Q : ℝ)) * (1 / (k : ℝ)) := by
        ring
      rw [this]
      have hq1 : ((i : ℝ) + 1) / (Q : ℝ) ≤ 1 := (div_le_one hQ_r).mpr hi_le
      nlinarith [one_div_nonneg.mpr (le_of_lt hk_r)]
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hx_half : x ≤ 1 / 2 := le_trans hx_le_inv_k ((one_div_le_one_div hk_r (by norm_num)).mpr hk2)
    have hexp_x := exp_neg_add_two_sq_le_one_sub hx0 hx_half
    have hpow := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hexp_x Δ
    rw [← Real.exp_nat_mul] at hpow
    refine le_trans ?_ hpow
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hux : u * ((i : ℝ) + 1) = (Δ : ℝ) * x := by
      unfold u γ x; ring
    have hx2 : (Δ : ℝ) * (2 * x ^ 2) ≤ 2 * γ ^ 2 / (Δ : ℝ) := by
      have hsq : x ^ 2 ≤ (1 / (k : ℝ)) ^ 2 := by nlinarith
      have h1 : (Δ : ℝ) * (2 * x ^ 2) ≤ (Δ : ℝ) * (2 * (1 / (k : ℝ)) ^ 2) := by nlinarith
      have h2 : (Δ : ℝ) * (2 * (1 / (k : ℝ)) ^ 2) = 2 * γ ^ 2 / (Δ : ℝ) := by
        unfold γ
        have hΔ_ne : (Δ : ℝ) ≠ 0 := ne_of_gt hΔ_r
        have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_r
        field_simp [hΔ_ne, hk_ne]
      linarith
    linarith
  have huQ : u * (Q : ℝ) = γ := by
    dsimp only [u]; exact div_mul_cancel₀ γ (ne_of_gt hQ_r)
  have hfactor_cancel : (1 / ((k : ℝ) * (Q : ℝ))) * ((1 - Real.exp (-γ)) / u) =
      (1 - Real.exp (-γ)) / (Δ : ℝ) := by
    unfold u γ
    have hΔ_ne : (Δ : ℝ) ≠ 0 := ne_of_gt hΔ_r
    have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_r
    have hQ_ne : (Q : ℝ) ≠ 0 := ne_of_gt hQ_r
    field_simp [hΔ_ne, hk_ne, hQ_ne]
  refine ⟨?_, ?_⟩
  · -- Lower bound:
    have hsum_ge := sum_range_exp_neg_succ_ge hu_pos hu_le1 Q
    rw [huQ] at hsum_ge
    calc
      (1 - Real.exp (-γ)) / (Δ : ℝ) - (2 * γ ^ 2 / (Δ : ℝ) ^ 2 + γ / ((Δ : ℝ) * (Q : ℝ)))
          ≤ ((1 - Real.exp (-γ)) / (Δ : ℝ)) * (1 - 2 * γ ^ 2 / (Δ : ℝ) - u) := by
            have h1me : 0 ≤ 1 - Real.exp (-γ) := by
              have : Real.exp (-γ) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
              rw [Real.exp_zero] at this; linarith
            have h1me_le1 : 1 - Real.exp (-γ) ≤ 1 := by
              linarith [Real.exp_pos (-γ)]
            have hsub1 : ((1 - Real.exp (-γ)) / (Δ : ℝ)) * (2 * γ ^ 2 / (Δ : ℝ)) ≤
                2 * γ ^ 2 / (Δ : ℝ) ^ 2 := by
              have : ((1 - Real.exp (-γ)) / (Δ : ℝ)) * (2 * γ ^ 2 / (Δ : ℝ)) =
                  (1 - Real.exp (-γ)) * (2 * γ ^ 2 / (Δ : ℝ) ^ 2) := by ring
              rw [this]
              exact le_trans (mul_le_mul_of_nonneg_right h1me_le1 (by positivity)) (by linarith)
            have hsub2 : ((1 - Real.exp (-γ)) / (Δ : ℝ)) * u ≤ γ / ((Δ : ℝ) * (Q : ℝ)) := by
              dsimp only [u]
              have : ((1 - Real.exp (-γ)) / (Δ : ℝ)) * (γ / (Q : ℝ)) =
                  (1 - Real.exp (-γ)) * (γ / ((Δ : ℝ) * (Q : ℝ))) := by ring
              rw [this]
              exact le_trans (mul_le_mul_of_nonneg_right h1me_le1 (by positivity)) (by linarith)
            linarith
      _ ≤ ((1 - Real.exp (-γ)) / (Δ : ℝ)) * (Real.exp (-(2 * γ ^ 2 / (Δ : ℝ))) * (1 - u)) := by
            apply mul_le_mul_of_nonneg_left _ (by
              have : Real.exp (-γ) ≤ 1 := by
                simpa using Real.exp_le_exp.mpr (show -γ ≤ 0 by linarith)
              positivity)
            have hexp_a : 1 - 2 * γ ^ 2 / (Δ : ℝ) ≤ Real.exp (-(2 * γ ^ 2 / (Δ : ℝ))) := by
              linarith [Real.add_one_le_exp (-(2 * γ ^ 2 / (Δ : ℝ)))]
            have hprod_ab : 1 - 2 * γ ^ 2 / (Δ : ℝ) - u ≤
                (1 - 2 * γ ^ 2 / (Δ : ℝ)) * (1 - u) := by
              have : (1 - 2 * γ ^ 2 / (Δ : ℝ)) * (1 - u) - (1 - 2 * γ ^ 2 / (Δ : ℝ) - u) =
                  (2 * γ ^ 2 / (Δ : ℝ)) * u := by ring
              have : 0 ≤ (2 * γ ^ 2 / (Δ : ℝ)) * u := by positivity
              linarith
            exact le_trans hprod_ab (mul_le_mul_of_nonneg_right hexp_a (by linarith))
      _ = (1 / ((k : ℝ) * (Q : ℝ))) *
            (Real.exp (-(2 * γ ^ 2 / (Δ : ℝ))) * ((1 - u) * (1 - Real.exp (-γ)) / u)) := by
            rw [← hfactor_cancel]; ring
      _ ≤ (1 / ((k : ℝ) * (Q : ℝ))) *
            (Real.exp (-(2 * γ ^ 2 / (Δ : ℝ))) *
              ∑ i ∈ Finset.range Q, Real.exp (-(u * ((i : ℝ) + 1)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsum_ge (le_of_lt (Real.exp_pos _))) (by positivity)
      _ ≤ (1 / ((k : ℝ) * (Q : ℝ))) *
            ∑ i ∈ Finset.range Q, (1 - ((i : ℝ) + 1) / ((k : ℝ) * (Q : ℝ))) ^ Δ := by
            rw [Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hlower_term) (by positivity)
  · -- Upper bound:
    have hsum_le := sum_range_exp_neg_succ_le hu_pos Q
    rw [huQ] at hsum_le
    calc
      (1 / ((k : ℝ) * (Q : ℝ))) *
          ∑ i ∈ Finset.range Q, (1 - ((i : ℝ) + 1) / ((k : ℝ) * (Q : ℝ))) ^ Δ
          ≤ (1 / ((k : ℝ) * (Q : ℝ))) *
              ∑ i ∈ Finset.range Q, Real.exp (-(u * ((i : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hupper_term) (by positivity)
      _ ≤ (1 / ((k : ℝ) * (Q : ℝ))) * ((1 - Real.exp (-γ)) / u) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (1 - Real.exp (-γ)) / (Δ : ℝ) := hfactor_cancel

/-- Pair retention probability lower bound (corrected HJK Claim 2.4):
for distinct non-adjacent `u, v ∈ N_H(r)` in a `Δ`-regular graph `H` satisfying
`NoOutsideCommonNeighbor H r`, with `k ≥ 2`, `Q ≥ 4`, `2 * γ ≤ Q` (`γ = Δ / k`), and internal
codegree `c_uv = |N_H(r) ∩ N_H(u) ∩ N_H(v)| / Δ`,
`ℙ(u ∈ I ∧ v ∈ I) ≥ (1 / Δ²) * (2 / (2 - c_uv) - (8 * γ² / Δ + 6 * γ / Q + 4 * exp(- γ / 3)))`. -/
theorem pair_inIndepSet_prob_ge {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {Δ k Q : ℕ}
    (hΔ : 2 ≤ Δ) (hk : 2 ≤ k) (hQ : 4 ≤ Q)
    (r u v : W) (hreg : H.IsRegularOfDegree Δ) (hno : NoOutsideCommonNeighbor H r)
    (hu_Nr : u ∈ H.neighborFinset r) (hv_Nr : v ∈ H.neighborFinset r)
    (huv_ne : u ≠ v) (huv_nadj : ¬ H.Adj u v)
    (h2γQ : 2 * ((Δ : ℝ) / (k : ℝ)) ≤ (Q : ℝ)) :
    let γ : ℝ := (Δ : ℝ) / (k : ℝ)
    let c_uv : ℝ :=
      (((H.neighborFinset r ∩ (H.neighborFinset u ∩ H.neighborFinset v)).card : ℕ) : ℝ) / (Δ : ℝ)
    (1 / (Δ : ℝ) ^ 2) *
        (2 / (2 - c_uv) - (8 * γ ^ 2 / (Δ : ℝ) + 6 * γ / (Q : ℝ) + 4 * Real.exp (-(γ / 3)))) ≤
      unifProb (fun ω : PrioritySpace W k Q => inIndepSet H ω u ∧ inIndepSet H ω v) := by
  have _ : Nonempty (PriorityCoord k Q) := nonempty_priorityCoord (by omega) (by omega)
  intro γ c_uv
  have hk_pos : 0 < k := by omega
  have hQ_pos : 0 < Q := by omega
  have hΔ_r : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  have hk_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hQ_r : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ_pos
  have hγ_pos : 0 < γ := div_pos hΔ_r hk_r
  -- Common neighbor decomposition: `|N_H(v) \ N_H(u)| = Δ - (a_uv + 1)`:
  have ⟨hinter_eq, hr_nmem⟩ := common_neighbors_eq_insert_of_noOutside H hno hu_Nr hv_Nr huv_ne
  let a_uv : ℕ := (H.neighborFinset r ∩ (H.neighborFinset u ∩ H.neighborFinset v)).card
  have hc_uv_nn : 0 ≤ c_uv := div_nonneg (Nat.cast_nonneg _) (le_of_lt hΔ_r)
  have hc_uv_le1 : c_uv ≤ 1 := by
    dsimp only [c_uv]
    rw [div_le_one hΔ_r]
    have hsub : H.neighborFinset r ∩ (H.neighborFinset u ∩ H.neighborFinset v) ⊆
        H.neighborFinset r := Finset.inter_subset_left
    have hle := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg r] at hle
    exact_mod_cast hle
  have hcard_sdiff_le : (((H.neighborFinset v \ H.neighborFinset u).card : ℕ) : ℝ) ≤
      (Δ : ℝ) * (1 - c_uv) := by
    have h1 : (H.neighborFinset v \ H.neighborFinset u).card +
        (H.neighborFinset v ∩ H.neighborFinset u).card = (H.neighborFinset v).card :=
      Finset.card_sdiff_add_card_inter _ _
    rw [Finset.inter_comm, hinter_eq, Finset.card_insert_of_notMem hr_nmem,
      SimpleGraph.card_neighborFinset_eq_degree, hreg v] at h1
    have h2 : ((H.neighborFinset v \ H.neighborFinset u).card : ℝ) + ((a_uv : ℝ) + 1) = (Δ : ℝ) := by
      exact_mod_cast h1
    have ha_eq : (a_uv : ℝ) = (Δ : ℝ) * c_uv := by
      dsimp only [c_uv, a_uv]
      exact (mul_div_cancel₀ _ (ne_of_gt hΔ_r)).symm
    linarith
  -- Ordered strict-priority lower bound helper for any ordered non-adjacent pair `(x, y)`:
  have h_half_pair : ∀ (x y : W), x ≠ y → ¬ H.Adj x y →
      H.degree x = Δ → (((H.neighborFinset y \ H.neighborFinset x).card : ℕ) : ℝ) ≤ (Δ : ℝ) * (1 - c_uv) →
      (1 / (Δ : ℝ) ^ 2) *
          (1 / (2 - c_uv) - (4 * γ ^ 2 / (Δ : ℝ) + 3 * γ / (Q : ℝ) + 2 * Real.exp (-(γ / 3)))) ≤
        unifProb (fun ω : PrioritySpace W k Q =>
          inIndepSet H ω x ∧ inIndepSet H ω y ∧ prio ω x < prio ω y) := by
    intro x y hxy_ne hxy_nadj hdeg_x hsdiff_yx
    let M : ℕ := Q / 2
    have hM_pos : 1 ≤ M := by omega
    have h2M_le : 2 * M ≤ Q := Nat.mul_div_le Q 2
    -- Index over `(d, m₂) ∈ range M ×ˢ range M`, setting `j_x = Q - (m₂ + 1 + d + 1)`, `j_y = Q - (m₂ + 1)`:
    let S_idx : Finset (ℕ × ℕ) := Finset.range M ×ˢ Finset.range M
    let jxOf (p : ℕ × ℕ) (hp : p ∈ S_idx) : Fin Q :=
      ⟨Q - (p.2 + 1 + (p.1 + 1)), by
        rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
        have := Finset.mem_range.mp h1; have := Finset.mem_range.mp h2; omega⟩
    let jyOf (p : ℕ × ℕ) (hp : p ∈ S_idx) : Fin Q :=
      ⟨Q - (p.2 + 1), by
        rcases Finset.mem_product.mp hp with ⟨_, h2⟩
        have := Finset.mem_range.mp h2; omega⟩
    let E_p (p : {p : ℕ × ℕ // p ∈ S_idx}) (ω : PrioritySpace W k Q) : Prop :=
      ω x = (⟨0, hk_pos⟩, jxOf p.1 p.2) ∧
      ω y = (⟨0, hk_pos⟩, jyOf p.1 p.2) ∧
      (∀ z ∈ H.neighborFinset x, ¬ isAct ω z ∨ prio ω z < (jxOf p.1 p.2).1) ∧
      (∀ z ∈ H.neighborFinset y \ H.neighborFinset x, ¬ isAct ω z ∨ prio ω z < (jyOf p.1 p.2).1)
    have himp_union : ∀ ω : PrioritySpace W k Q,
        (∃ p ∈ (Finset.univ : Finset {p // p ∈ S_idx}), E_p p ω) →
          (inIndepSet H ω x ∧ inIndepSet H ω y ∧ prio ω x < prio ω y) := by
      rintro ω ⟨p, -, hwx, hwy, hNx, hNyx⟩
      rcases Finset.mem_product.mp p.2 with ⟨hdM, hmM⟩
      have hd_lt := Finset.mem_range.mp hdM
      have hm_lt := Finset.mem_range.mp hmM
      have hjx_lt_jy : (jxOf p.1 p.2).1 < (jyOf p.1 p.2).1 := by
        dsimp only [jxOf, jyOf]; omega
      have hpx : prio ω x = (jxOf p.1 p.2).1 := by unfold prio; rw [hwx]
      have hpy : prio ω y = (jyOf p.1 p.2).1 := by unfold prio; rw [hwy]
      refine ⟨⟨by unfold isAct; rw [hwx], fun z hadj hz_act => ?_⟩,
              ⟨by unfold isAct; rw [hwy], fun z hadj hz_act => ?_⟩,
              by rw [hpx, hpy]; exact hjx_lt_jy⟩
      · rw [hpx]
        rcases hNx z ((H.mem_neighborFinset x z).mpr hadj) with hn | hlt
        · exact (hn hz_act).elim
        · exact hlt
      · rw [hpy]
        by_cases hz_Nx : z ∈ H.neighborFinset x
        · rcases hNx z hz_Nx with hn | hlt
          · exact (hn hz_act).elim
          · exact lt_trans hlt hjx_lt_jy
        · rcases hNyx z (Finset.mem_sdiff.mpr ⟨(H.mem_neighborFinset y z).mpr hadj, hz_Nx⟩) with
            hn | hlt
          · exact (hn hz_act).elim
          · exact hlt
    have hdisj_Ep : ∀ p₁ ∈ (Finset.univ : Finset {p // p ∈ S_idx}),
        ∀ p₂ ∈ (Finset.univ : Finset {p // p ∈ S_idx}), p₁ ≠ p₂ → ∀ ω, ¬ (E_p p₁ ω ∧ E_p p₂ ω) := by
      intro p₁ _ p₂ _ hne ω ⟨h1, h2⟩
      apply hne
      have hjx_eq : (jxOf p₁.1 p₁.2).1 = (jxOf p₂.1 p₂.2).1 :=
        congrArg Fin.val (Prod.mk.inj (h1.1.symm.trans h2.1)).2
      have hjy_eq : (jyOf p₁.1 p₁.2).1 = (jyOf p₂.1 p₂.2).1 :=
        congrArg Fin.val (Prod.mk.inj (h1.2.1.symm.trans h2.2.1)).2
      rcases Finset.mem_product.mp p₁.2 with ⟨hd1, hm1⟩
      rcases Finset.mem_product.mp p₂.2 with ⟨hd2, hm2⟩
      have := Finset.mem_range.mp hd1; have := Finset.mem_range.mp hm1
      have := Finset.mem_range.mp hd2; have := Finset.mem_range.mp hm2
      dsimp only [jxOf, jyOf] at hjx_eq hjy_eq
      apply Subtype.ext
      apply Prod.ext <;> omega
    have hprob_ge_sum :
        (∑ p : {p // p ∈ S_idx}, unifProb (E_p p)) ≤
          unifProb (fun ω : PrioritySpace W k Q =>
            inIndepSet H ω x ∧ inIndepSet H ω y ∧ prio ω x < prio ω y) := by
      rw [← unifProb_disjoint_biUnion Finset.univ E_p hdisj_Ep]
      exact unifProb_mono himp_union
    -- Evaluate `unifProb (E_p p)` via `unifProb_forall_singleton` on `{x} ∪ {y} ∪ N(x) ∪ (N(y) \ N(x))`:
    have hEp_eval : ∀ p : {p // p ∈ S_idx},
        unifProb (E_p p) =
          (1 / ((k : ℝ) * (Q : ℝ))) ^ 2 *
            (1 - ((p.1.2 + 1 + (p.1.1 + 1) : ℕ) : ℝ) / ((k : ℝ) * (Q : ℝ))) ^ Δ *
            (1 - ((p.1.2 + 1 : ℕ) : ℝ) / ((k : ℝ) * (Q : ℝ))) ^
              (H.neighborFinset y \ H.neighborFinset x).card := by
      intro p
      let jx := jxOf p.1 p.2
      let jy := jyOf p.1 p.2
      let Nx := H.neighborFinset x
      let Nyx := H.neighborFinset y \ H.neighborFinset x
      have hx_nNx : x ∉ Nx := fun h => H.loopless.irrefl x ((H.mem_neighborFinset x x).mp h)
      have hy_nNx : y ∉ Nx := fun h => hxy_nadj ((H.mem_neighborFinset x y).mp h)
      have hx_nNyx : x ∉ Nyx := fun h =>
        hxy_nadj (H.adj_symm ((H.mem_neighborFinset y x).mp (Finset.mem_sdiff.mp h).1))
      have hy_nNyx : y ∉ Nyx := fun h =>
        H.loopless.irrefl y ((H.mem_neighborFinset y y).mp (Finset.mem_sdiff.mp h).1)
      have hdisj_N : Disjoint Nx Nyx := Finset.disjoint_sdiff
      let S_all : Finset W := insert x (insert y (Nx ∪ Nyx))
      let P_c (z : W) (c : PriorityCoord k Q) : Prop :=
        if z = x then c = (⟨0, hk_pos⟩, jx)
        else if z = y then c = (⟨0, hk_pos⟩, jy)
        else if z ∈ Nx then (c.1.1 ≠ 0 ∨ c.2.1 < jx.1)
        else (c.1.1 ≠ 0 ∨ c.2.1 < jy.1)
      have hEp_congr : unifProb (E_p p) =
          unifProb (fun ω : PrioritySpace W k Q => ∀ z ∈ S_all, P_c z (ω z)) := by
        apply unifProb_congr
        intro ω
        simp only [S_all, Finset.mem_insert, Finset.mem_union, forall_eq_or_imp, P_c, ↓reduceIte,
          hxy_ne.symm]
        refine and_congr_right fun _ => and_congr_right fun _ => ?_
        constructor
        · rintro ⟨h1, h2⟩ z (hzNx | hzNyx)
          · have hzx : z ≠ x := fun h => by rw [h] at hzNx; exact hx_nNx hzNx
            have hzy : z ≠ y := fun h => by rw [h] at hzNx; exact hy_nNx hzNx
            rw [ite_eq_right hzx, ite_eq_right hzy, ite_eq_left hzNx]
            exact h1 z hzNx
          · have hzx : z ≠ x := fun h => by rw [h] at hzNyx; exact hx_nNyx hzNyx
            have hzy : z ≠ y := fun h => by rw [h] at hzNyx; exact hy_nNyx hzNyx
            have hznNx : z ∉ Nx := (Finset.mem_sdiff.mp hzNyx).2
            rw [ite_eq_right hzx, ite_eq_right hzy, ite_eq_right hznNx]
            exact h2 z hzNyx
        · intro hall
          refine ⟨fun z hzNx => ?_, fun z hzNyx => ?_⟩
          · have hzx : z ≠ x := fun h => by rw [h] at hzNx; exact hx_nNx hzNx
            have hzy : z ≠ y := fun h => by rw [h] at hzNx; exact hy_nNx hzNx
            have hz := hall z (Or.inl hzNx)
            rwa [ite_eq_right hzx, ite_eq_right hzy, ite_eq_left hzNx] at hz
          · have hzx : z ≠ x := fun h => by rw [h] at hzNyx; exact hx_nNyx hzNyx
            have hzy : z ≠ y := fun h => by rw [h] at hzNyx; exact hy_nNyx hzNyx
            have hznNx : z ∉ Nx := (Finset.mem_sdiff.mp hzNyx).2
            have hz := hall z (Or.inr hzNyx)
            rwa [ite_eq_right hzx, ite_eq_right hzy, ite_eq_right hznNx] at hz
      have hx_not_rest : x ∉ insert y (Nx ∪ Nyx) := by
        simp [hxy_ne, hx_nNx, hx_nNyx]
      have hy_not_rest : y ∉ Nx ∪ Nyx := by
        simp [hy_nNx, hy_nNyx]
      rw [hEp_congr, unifProb_forall_singleton S_all P_c,
        Finset.prod_insert hx_not_rest, Finset.prod_insert hy_not_rest,
        Finset.prod_union hdisj_N]
      have hpx_val : unifProb (fun ω : PrioritySpace W k Q => P_c x (ω x)) =
          1 / ((k : ℝ) * (Q : ℝ)) := by
        simpa [P_c] using priorityCoord_eq_prob hk_pos hQ_pos x (⟨0, hk_pos⟩, jx)
      have hpy_val : unifProb (fun ω : PrioritySpace W k Q => P_c y (ω y)) =
          1 / ((k : ℝ) * (Q : ℝ)) := by
        have hc : unifProb (fun ω : PrioritySpace W k Q => P_c y (ω y)) =
            unifProb (fun ω : PrioritySpace W k Q => ω y = (⟨0, hk_pos⟩, jy)) :=
          unifProb_congr fun ω => by simp [P_c, hxy_ne.symm]
        rw [hc]; exact priorityCoord_eq_prob hk_pos hQ_pos y (⟨0, hk_pos⟩, jy)
      rcases Finset.mem_product.mp p.2 with ⟨hdM, hmM⟩
      have := Finset.mem_range.mp hdM; have := Finset.mem_range.mp hmM
      have hsub_jx : Q - jx.1 = p.1.2 + 1 + (p.1.1 + 1) := by dsimp [jx, jxOf]; omega
      have hsub_jy : Q - jy.1 = p.1.2 + 1 := by dsimp [jy, jyOf]; omega
      have hNx_val : ∀ z ∈ Nx, unifProb (fun ω : PrioritySpace W k Q => P_c z (ω z)) =
          1 - ((p.1.2 + 1 + (p.1.1 + 1) : ℕ) : ℝ) / ((k : ℝ) * (Q : ℝ)) := by
        intro z hz
        have hzx : z ≠ x := fun h => by rw [h] at hz; exact hx_nNx hz
        have hzy : z ≠ y := fun h => by rw [h] at hz; exact hy_nNx hz
        have hc : unifProb (fun ω : PrioritySpace W k Q => P_c z (ω z)) =
            unifProb (fun ω : PrioritySpace W k Q => ¬ isAct ω z ∨ prio ω z < jx.1) :=
          unifProb_congr fun ω => by
            dsimp only [P_c, isAct, prio]
            rw [ite_eq_right hzx, ite_eq_right hzy, ite_eq_left hz]
        rw [hc, priorityCoord_survive_prob hk_pos hQ_pos z jx, hsub_jx]
      have hNyx_val : ∀ z ∈ Nyx, unifProb (fun ω : PrioritySpace W k Q => P_c z (ω z)) =
          1 - ((p.1.2 + 1 : ℕ) : ℝ) / ((k : ℝ) * (Q : ℝ)) := by
        intro z hz
        have hzx : z ≠ x := fun h => by rw [h] at hz; exact hx_nNyx hz
        have hzy : z ≠ y := fun h => by rw [h] at hz; exact hy_nNyx hz
        have hznNx : z ∉ Nx := (Finset.mem_sdiff.mp hz).2
        have hc : unifProb (fun ω : PrioritySpace W k Q => P_c z (ω z)) =
            unifProb (fun ω : PrioritySpace W k Q => ¬ isAct ω z ∨ prio ω z < jy.1) :=
          unifProb_congr fun ω => by
            dsimp only [P_c, isAct, prio]
            rw [ite_eq_right hzx, ite_eq_right hzy, ite_eq_right hznNx]
        rw [hc, priorityCoord_survive_prob hk_pos hQ_pos z jy, hsub_jy]
      rw [hpx_val, hpy_val, Finset.prod_congr rfl hNx_val, Finset.prod_congr rfl hNyx_val,
        Finset.prod_const, Finset.prod_const]
      have hcard_Nx : Nx.card = Δ := by
        change (H.neighborFinset x).card = Δ
        rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg_x]
      rw [hcard_Nx]
      ring
    -- Lower bound each term by `exp (- 4 * γ² / Δ) * exp (- u₁ * (d + 1)) * exp (- u₂ * (m₂ + 1))`:
    let u₁ : ℝ := γ / (Q : ℝ)
    let u₂ : ℝ := γ * (2 - c_uv) / (Q : ℝ)
    have hu₁_pos : 0 < u₁ := div_pos hγ_pos hQ_r
    have hu₂_pos : 0 < u₂ := div_pos (mul_pos hγ_pos (by linarith)) hQ_r
    have hu₁_le1 : u₁ ≤ 1 := (div_le_one hQ_r).mpr (by linarith)
    have hu₂_le1 : u₂ ≤ 1 := (div_le_one hQ_r).mpr <| by
      calc γ * (2 - c_uv) ≤ γ * 2 := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hγ_pos)
        _ ≤ (Q : ℝ) := by linarith
    have hEp_ge : ∀ p : {p // p ∈ S_idx},
        (1 / ((k : ℝ) * (Q : ℝ))) ^ 2 * Real.exp (-(4 * γ ^ 2 / (Δ : ℝ))) *
          Real.exp (-(u₁ * ((p.1.1 : ℝ) + 1))) * Real.exp (-(u₂ * ((p.1.2 : ℝ) + 1))) ≤
        unifProb (E_p p) := by
      intro p
      rw [hEp_eval p]
      rcases Finset.mem_product.mp p.2 with ⟨hdM, hmM⟩
      have hd_lt := Finset.mem_range.mp hdM
      have hm_lt := Finset.mem_range.mp hmM
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      -- Bound factor 1 (`^ Δ`):
      set x₁ : ℝ := ((p.1.2 + 1 + (p.1.1 + 1) : ℕ) : ℝ) / ((k : ℝ) * (Q : ℝ))
      have hx₁_nn : 0 ≤ x₁ := div_nonneg (Nat.cast_nonneg _) (by positivity)
      have hx₁_k : x₁ ≤ 1 / (k : ℝ) := by
        dsimp only [x₁]
        have hm1_le : ((p.1.2 + 1 + (p.1.1 + 1) : ℕ) : ℝ) ≤ (Q : ℝ) := by
          exact_mod_cast (show p.1.2 + 1 + (p.1.1 + 1) ≤ Q by omega)
        have : ((p.1.2 + 1 + (p.1.1 + 1) : ℕ) : ℝ) / ((k : ℝ) * (Q : ℝ)) =
            (((p.1.2 + 1 + (p.1.1 + 1) : ℕ) : ℝ) / (Q : ℝ)) * (1 / (k : ℝ)) := by ring
        rw [this]
        exact mul_le_of_le_one_left (by positivity) ((div_le_one hQ_r).mpr hm1_le)
      have hx₁_half : x₁ ≤ 1 / 2 :=
        le_trans hx₁_k ((one_div_le_one_div hk_r (by norm_num)).mpr hk2)
      have hf1 := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _))
        (exp_neg_add_two_sq_le_one_sub hx₁_nn hx₁_half) Δ
      rw [← Real.exp_nat_mul] at hf1
      -- Bound factor 2 (`^ |N(y) \ N(x)|`):
      let d_yx : ℕ := (H.neighborFinset y \ H.neighborFinset x).card
      set x₂ : ℝ := ((p.1.2 + 1 : ℕ) : ℝ) / ((k : ℝ) * (Q : ℝ))
      have hx₂_nn : 0 ≤ x₂ := div_nonneg (Nat.cast_nonneg _) (by positivity)
      have hx₂_k : x₂ ≤ 1 / (k : ℝ) := by
        dsimp only [x₂]
        have hm2_le : ((p.1.2 + 1 : ℕ) : ℝ) ≤ (Q : ℝ) := by
          exact_mod_cast (show p.1.2 + 1 ≤ Q by omega)
        have : ((p.1.2 + 1 : ℕ) : ℝ) / ((k : ℝ) * (Q : ℝ)) =
            (((p.1.2 + 1 : ℕ) / (Q : ℝ))) * (1 / (k : ℝ)) := by ring
        rw [this]
        exact mul_le_of_le_one_left (by positivity) ((div_le_one hQ_r).mpr hm2_le)
      have hx₂_half : x₂ ≤ 1 / 2 :=
        le_trans hx₂_k ((one_div_le_one_div hk_r (by norm_num)).mpr hk2)
      have hf2 := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _))
        (exp_neg_add_two_sq_le_one_sub hx₂_nn hx₂_half) d_yx
      rw [← Real.exp_nat_mul] at hf2
      have hprod12 := mul_le_mul hf1 hf2 (le_of_lt (Real.exp_pos _)) (pow_nonneg (by linarith) Δ)
      rw [← Real.exp_add] at hprod12
      have hd_yx_le_Δ : (d_yx : ℝ) ≤ (Δ : ℝ) :=
        le_trans hsdiff_yx (mul_le_of_le_one_right (le_of_lt hΔ_r) (by linarith))
      have hexp_cmp :
          -(4 * γ ^ 2 / (Δ : ℝ)) + (-(u₁ * ((p.1.1 : ℝ) + 1)) + -(u₂ * ((p.1.2 : ℝ) + 1))) ≤
            (Δ : ℝ) * -(x₁ + 2 * x₁ ^ 2) + (d_yx : ℝ) * -(x₂ + 2 * x₂ ^ 2) := by
        have h_lin : (Δ : ℝ) * x₁ + (d_yx : ℝ) * x₂ ≤
            u₁ * ((p.1.1 : ℝ) + 1) + u₂ * ((p.1.2 : ℝ) + 1) := by
          have h1 : (d_yx : ℝ) * x₂ ≤ ((Δ : ℝ) * (1 - c_uv)) * x₂ :=
            mul_le_mul_of_nonneg_right hsdiff_yx hx₂_nn
          have h2 : (Δ : ℝ) * x₁ + ((Δ : ℝ) * (1 - c_uv)) * x₂ =
              u₁ * ((p.1.1 : ℝ) + 1) + u₂ * ((p.1.2 : ℝ) + 1) := by
            dsimp only [x₁, x₂, u₁, u₂, γ]
            push_cast
            ring
          linarith
        have h_sq1 : (Δ : ℝ) * (2 * x₁ ^ 2) ≤ 2 * γ ^ 2 / (Δ : ℝ) := by
          have hsq := sq_le_sq_of_nonneg hx₁_nn hx₁_k
          have h1 : (Δ : ℝ) * (2 * x₁ ^ 2) ≤ (Δ : ℝ) * (2 * (1 / (k : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq zero_le_two) (le_of_lt hΔ_r)
          have h2 : (Δ : ℝ) * (2 * (1 / (k : ℝ)) ^ 2) = 2 * γ ^ 2 / (Δ : ℝ) := by
            dsimp only [γ]
            field_simp [ne_of_gt hΔ_r, ne_of_gt hk_r]
          linarith
        have h_sq2 : (d_yx : ℝ) * (2 * x₂ ^ 2) ≤ 2 * γ ^ 2 / (Δ : ℝ) := by
          have hsq := sq_le_sq_of_nonneg hx₂_nn hx₂_k
          have h1 : (d_yx : ℝ) * (2 * x₂ ^ 2) ≤ (Δ : ℝ) * (2 * (1 / (k : ℝ)) ^ 2) := by
            calc (d_yx : ℝ) * (2 * x₂ ^ 2) ≤ (Δ : ℝ) * (2 * x₂ ^ 2) :=
                  mul_le_mul_of_nonneg_right hd_yx_le_Δ (by positivity)
              _ ≤ (Δ : ℝ) * (2 * (1 / (k : ℝ)) ^ 2) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq zero_le_two) (le_of_lt hΔ_r)
          have h2 : (Δ : ℝ) * (2 * (1 / (k : ℝ)) ^ 2) = 2 * γ ^ 2 / (Δ : ℝ) := by
            dsimp only [γ]
            field_simp [ne_of_gt hΔ_r, ne_of_gt hk_r]
          linarith
        have hexp_id : (Δ : ℝ) * -(x₁ + 2 * x₁ ^ 2) + (d_yx : ℝ) * -(x₂ + 2 * x₂ ^ 2) =
            -((Δ : ℝ) * x₁ + (d_yx : ℝ) * x₂) - (Δ : ℝ) * (2 * x₁ ^ 2) -
              (d_yx : ℝ) * (2 * x₂ ^ 2) := by ring
        have h4_id : 2 * γ ^ 2 / (Δ : ℝ) + 2 * γ ^ 2 / (Δ : ℝ) = 4 * γ ^ 2 / (Δ : ℝ) := by ring
        linarith
      have hexp_le := le_trans (Real.exp_le_exp.mpr hexp_cmp) hprod12
      rw [Real.exp_add, Real.exp_add] at hexp_le
      have hmul_c := mul_le_mul_of_nonneg_left hexp_le (show 0 ≤ (1 / ((k : ℝ) * (Q : ℝ))) ^ 2 by positivity)
      linarith [show (1 / ((k : ℝ) * (Q : ℝ))) ^ 2 * Real.exp (-(4 * γ ^ 2 / (Δ : ℝ))) *
          Real.exp (-(u₁ * ((p.1.1 : ℝ) + 1))) * Real.exp (-(u₂ * ((p.1.2 : ℝ) + 1))) =
        (1 / ((k : ℝ) * (Q : ℝ))) ^ 2 *
          (Real.exp (-(4 * γ ^ 2 / (Δ : ℝ))) *
            (Real.exp (-(u₁ * ((p.1.1 : ℝ) + 1))) * Real.exp (-(u₂ * ((p.1.2 : ℝ) + 1))))) by ring,
        show (1 / ((k : ℝ) * (Q : ℝ))) ^ 2 *
          ((1 - x₁) ^ Δ * (1 - x₂) ^ d_yx) =
        (1 / ((k : ℝ) * (Q : ℝ))) ^ 2 * (1 - x₁) ^ Δ * (1 - x₂) ^ d_yx by ring]
    -- Factor sum over `S_idx = range M ×ˢ range M` and apply `sum_range_exp_neg_succ_ge`:
    have hsum_prod :
        (∑ p : {p // p ∈ S_idx},
          (1 / ((k : ℝ) * (Q : ℝ))) ^ 2 * Real.exp (-(4 * γ ^ 2 / (Δ : ℝ))) *
            Real.exp (-(u₁ * ((p.1.1 : ℝ) + 1))) * Real.exp (-(u₂ * ((p.1.2 : ℝ) + 1)))) =
        (1 / ((k : ℝ) * (Q : ℝ))) ^ 2 * Real.exp (-(4 * γ ^ 2 / (Δ : ℝ))) *
          (∑ d ∈ Finset.range M, Real.exp (-(u₁ * ((d : ℝ) + 1)))) *
          (∑ m₂ ∈ Finset.range M, Real.exp (-(u₂ * ((m₂ : ℝ) + 1)))) := by
      rw [Finset.univ_eq_attach, Finset.sum_attach S_idx (fun p =>
        (1 / ((k : ℝ) * (Q : ℝ))) ^ 2 * Real.exp (-(4 * γ ^ 2 / (Δ : ℝ))) *
          Real.exp (-(u₁ * ((p.1 : ℝ) + 1))) * Real.exp (-(u₂ * ((p.2 : ℝ) + 1))))]
      dsimp only [S_idx]
      rw [Finset.sum_product]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    have hg1 := sum_range_exp_neg_succ_ge hu₁_pos hu₁_le1 M
    have hg2 := sum_range_exp_neg_succ_ge hu₂_pos hu₂_le1 M
    have hM_ge_third : (Q : ℝ) / 3 ≤ (M : ℝ) := by
      have : Q ≤ 3 * M := by dsimp [M]; omega
      have hc : (Q : ℝ) ≤ 3 * (M : ℝ) := by exact_mod_cast this
      linarith
    have hu₁M : γ / 3 ≤ u₁ * (M : ℝ) := by
      dsimp only [u₁]
      have := mul_le_mul_of_nonneg_left hM_ge_third (le_of_lt (div_pos hγ_pos hQ_r))
      have hq : (γ / (Q : ℝ)) * ((Q : ℝ) / 3) = γ / 3 := by field_simp [ne_of_gt hQ_r]
      linarith
    have hu₂M : γ / 3 ≤ u₂ * (M : ℝ) := by
      have hu₁_le_u₂ : u₁ ≤ u₂ := by
        dsimp only [u₁, u₂]
        apply div_le_div_of_nonneg_right _ (le_of_lt hQ_r)
        calc γ = γ * 1 := (mul_one γ).symm
          _ ≤ γ * (2 - c_uv) := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hγ_pos)
      exact le_trans hu₁M (mul_le_mul_of_nonneg_right hu₁_le_u₂ (Nat.cast_nonneg M))
    have hexp_m1 : 1 - Real.exp (-(γ / 3)) ≤ 1 - Real.exp (-(u₁ * (M : ℝ))) := by
      have := Real.exp_le_exp.mpr (show -(u₁ * (M : ℝ)) ≤ -(γ / 3) by linarith)
      linarith
    have hexp_m2 : 1 - Real.exp (-(γ / 3)) ≤ 1 - Real.exp (-(u₂ * (M : ℝ))) := by
      have := Real.exp_le_exp.mpr (show -(u₂ * (M : ℝ)) ≤ -(γ / 3) by linarith)
      linarith
    have h1me_nn : 0 ≤ 1 - Real.exp (-(γ / 3)) := by
      have : Real.exp (-(γ / 3)) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
      rw [Real.exp_zero] at this; linarith
    have hg1' : (1 - u₁) * (1 - Real.exp (-(γ / 3))) / u₁ ≤
        ∑ d ∈ Finset.range M, Real.exp (-(u₁ * ((d : ℝ) + 1))) :=
      le_trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp_m1 (by linarith)) (le_of_lt hu₁_pos)) hg1
    have hg2' : (1 - u₂) * (1 - Real.exp (-(γ / 3))) / u₂ ≤
        ∑ m₂ ∈ Finset.range M, Real.exp (-(u₂ * ((m₂ : ℝ) + 1))) :=
      le_trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp_m2 (by linarith)) (le_of_lt hu₂_pos)) hg2
    have hprod_ge :
        (1 / ((k : ℝ) * (Q : ℝ))) ^ 2 * Real.exp (-(4 * γ ^ 2 / (Δ : ℝ))) *
          ((1 - u₁) * (1 - Real.exp (-(γ / 3))) / u₁) *
          ((1 - u₂) * (1 - Real.exp (-(γ / 3))) / u₂) ≤
        unifProb (fun ω : PrioritySpace W k Q =>
          inIndepSet H ω x ∧ inIndepSet H ω y ∧ prio ω x < prio ω y) := by
      refine le_trans ?_ (le_trans (Finset.sum_le_sum fun p _ => hEp_ge p) hprob_ge_sum)
      rw [hsum_prod]
      have h_ab := mul_le_mul hg1' hg2'
        (div_nonneg (mul_nonneg (by linarith) h1me_nn) (le_of_lt hu₂_pos))
        (Finset.sum_nonneg fun _ _ => le_of_lt (Real.exp_pos _))
      have h_c := mul_le_mul_of_nonneg_left h_ab
        (show 0 ≤ (1 / ((k : ℝ) * (Q : ℝ))) ^ 2 * Real.exp (-(4 * γ ^ 2 / (Δ : ℝ))) by positivity)
      linarith [show (1 / ((k : ℝ) * (Q : ℝ))) ^ 2 * Real.exp (-(4 * γ ^ 2 / (Δ : ℝ))) *
          (((1 - u₁) * (1 - Real.exp (-(γ / 3))) / u₁) *
            ((1 - u₂) * (1 - Real.exp (-(γ / 3))) / u₂)) =
        (1 / ((k : ℝ) * (Q : ℝ))) ^ 2 * Real.exp (-(4 * γ ^ 2 / (Δ : ℝ))) *
          ((1 - u₁) * (1 - Real.exp (-(γ / 3))) / u₁) *
          ((1 - u₂) * (1 - Real.exp (-(γ / 3))) / u₂) by ring,
        show (1 / ((k : ℝ) * (Q : ℝ))) ^ 2 * Real.exp (-(4 * γ ^ 2 / (Δ : ℝ))) *
          ((∑ d ∈ Finset.range M, Real.exp (-(u₁ * ((d : ℝ) + 1)))) *
            (∑ m₂ ∈ Finset.range M, Real.exp (-(u₂ * ((m₂ : ℝ) + 1))))) =
        (1 / ((k : ℝ) * (Q : ℝ))) ^ 2 * Real.exp (-(4 * γ ^ 2 / (Δ : ℝ))) *
          (∑ d ∈ Finset.range M, Real.exp (-(u₁ * ((d : ℝ) + 1)))) *
          (∑ m₂ ∈ Finset.range M, Real.exp (-(u₂ * ((m₂ : ℝ) + 1)))) by ring]
    refine le_trans ?_ hprod_ge
    -- Simplify `(1 / (k Q))² / (u₁ * u₂) = 1 / (Δ² * (2 - c_uv))`:
    have hcoeff_id :
        (1 / ((k : ℝ) * (Q : ℝ))) ^ 2 *
          Real.exp (-(4 * γ ^ 2 / (Δ : ℝ))) *
          ((1 - u₁) * (1 - Real.exp (-(γ / 3))) / u₁) *
          ((1 - u₂) * (1 - Real.exp (-(γ / 3))) / u₂) =
        (1 / ((Δ : ℝ) ^ 2 * (2 - c_uv))) *
          (Real.exp (-(4 * γ ^ 2 / (Δ : ℝ))) * (1 - u₁) * (1 - u₂) *
            (1 - Real.exp (-(γ / 3))) ^ 2) := by
      dsimp only [u₁, u₂, γ]
      have hΔ_ne := ne_of_gt hΔ_r; have hk_ne := ne_of_gt hk_r; have hQ_ne := ne_of_gt hQ_r
      have h2mc_ne : 2 - c_uv ≠ 0 := by linarith
      field_simp [hΔ_ne, hk_ne, hQ_ne, h2mc_ne]
    rw [hcoeff_id]
    have hfive :
        1 - (4 * γ ^ 2 / (Δ : ℝ) + u₁ + u₂ + 2 * Real.exp (-(γ / 3))) ≤
          Real.exp (-(4 * γ ^ 2 / (Δ : ℝ))) * (1 - u₁) * (1 - u₂) *
            (1 - Real.exp (-(γ / 3))) ^ 2 := by
      set e1 := Real.exp (-(4 * γ ^ 2 / (Δ : ℝ)))
      set e3 := Real.exp (-(γ / 3))
      have he1_ge : 1 - 4 * γ ^ 2 / (Δ : ℝ) ≤ e1 := by
        dsimp only [e1]; linarith [Real.add_one_le_exp (-(4 * γ ^ 2 / (Δ : ℝ)))]
      have he3_pos : 0 ≤ e3 := le_of_lt (Real.exp_pos _)
      have he3_le1 : e3 ≤ 1 := by
        dsimp only [e3]; simpa using Real.exp_le_exp.mpr (show -(γ / 3) ≤ 0 by linarith)
      have hstep : ∀ {A B P : ℝ}, 0 ≤ A → 0 ≤ B → B ≤ 1 → 1 - A ≤ P → 1 - (A + B) ≤ P * (1 - B) := by
        intro A B P hA0 hB0 hB1 hAP
        have hAB : 0 ≤ A * B := mul_nonneg hA0 hB0
        have hid : (1 - A) * (1 - B) - (1 - (A + B)) = A * B := by ring
        have hPB : (1 - A) * (1 - B) ≤ P * (1 - B) := mul_le_mul_of_nonneg_right hAP (by linarith)
        linarith
      have hA1 : 0 ≤ 4 * γ ^ 2 / (Δ : ℝ) := by positivity
      have hs1 : 1 - (4 * γ ^ 2 / (Δ : ℝ) + u₁) ≤ e1 * (1 - u₁) :=
        hstep hA1 (le_of_lt hu₁_pos) hu₁_le1 he1_ge
      have hs2 : 1 - (4 * γ ^ 2 / (Δ : ℝ) + u₁ + u₂) ≤ e1 * (1 - u₁) * (1 - u₂) :=
        hstep (by positivity) (le_of_lt hu₂_pos) hu₂_le1 hs1
      have hs3 : 1 - (4 * γ ^ 2 / (Δ : ℝ) + u₁ + u₂ + e3) ≤
          e1 * (1 - u₁) * (1 - u₂) * (1 - e3) :=
        hstep (by positivity) he3_pos he3_le1 hs2
      have hs4 : 1 - (4 * γ ^ 2 / (Δ : ℝ) + u₁ + u₂ + e3 + e3) ≤
          (e1 * (1 - u₁) * (1 - u₂) * (1 - e3)) * (1 - e3) :=
        hstep (by positivity) he3_pos he3_le1 hs3
      linarith [show (e1 * (1 - u₁) * (1 - u₂) * (1 - e3)) * (1 - e3) =
        e1 * (1 - u₁) * (1 - u₂) * (1 - e3) ^ 2 by ring]
    have hu₁₂_le : u₁ + u₂ ≤ 3 * γ / (Q : ℝ) := by
      dsimp only [u₁, u₂]
      have : γ / (Q : ℝ) + γ * (2 - c_uv) / (Q : ℝ) = γ * (3 - c_uv) / (Q : ℝ) := by ring
      rw [this]
      apply div_le_div_of_nonneg_right _ (le_of_lt hQ_r)
      calc γ * (3 - c_uv) ≤ γ * 3 := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hγ_pos)
        _ = 3 * γ := by ring
    have h2mc_ge1 : 1 ≤ 2 - c_uv := by linarith
    have hinv_le1 : 1 / (2 - c_uv) ≤ 1 := (div_le_one (by linarith)).mpr h2mc_ge1
    have herr_nn : 0 ≤ 4 * γ ^ 2 / (Δ : ℝ) + 3 * γ / (Q : ℝ) + 2 * Real.exp (-(γ / 3)) := by
      positivity
    calc
      (1 / (Δ : ℝ) ^ 2) *
          (1 / (2 - c_uv) - (4 * γ ^ 2 / (Δ : ℝ) + 3 * γ / (Q : ℝ) + 2 * Real.exp (-(γ / 3))))
          ≤ (1 / (Δ : ℝ) ^ 2) * ((1 / (2 - c_uv)) *
              (1 - (4 * γ ^ 2 / (Δ : ℝ) + 3 * γ / (Q : ℝ) + 2 * Real.exp (-(γ / 3))))) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have := mul_le_of_le_one_left herr_nn hinv_le1
            linarith
      _ ≤ (1 / ((Δ : ℝ) ^ 2 * (2 - c_uv))) *
            (1 - (4 * γ ^ 2 / (Δ : ℝ) + u₁ + u₂ + 2 * Real.exp (-(γ / 3)))) := by
            have hid : (1 / (Δ : ℝ) ^ 2) * ((1 / (2 - c_uv)) *
                (1 - (4 * γ ^ 2 / (Δ : ℝ) + 3 * γ / (Q : ℝ) + 2 * Real.exp (-(γ / 3))))) =
              (1 / ((Δ : ℝ) ^ 2 * (2 - c_uv))) *
                (1 - (4 * γ ^ 2 / (Δ : ℝ) + 3 * γ / (Q : ℝ) + 2 * Real.exp (-(γ / 3)))) := by
              field_simp [ne_of_gt hΔ_r, show 2 - c_uv ≠ 0 by linarith]
            rw [hid]
            apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (1 / ((Δ : ℝ) ^ 2 * (2 - c_uv))) *
            (Real.exp (-(4 * γ ^ 2 / (Δ : ℝ))) * (1 - u₁) * (1 - u₂) *
              (1 - Real.exp (-(γ / 3))) ^ 2) :=
            mul_le_mul_of_nonneg_left hfive (by positivity)
  -- Apply `h_half_pair` to `(u, v)` and `(v, u)` (disjoint strict priority events!):
  have hsdiff_vu : (((H.neighborFinset u \ H.neighborFinset v).card : ℕ) : ℝ) ≤
      (Δ : ℝ) * (1 - c_uv) := by
    have ⟨hinter_vu, hr_nmem_vu⟩ :=
      common_neighbors_eq_insert_of_noOutside H hno hv_Nr hu_Nr huv_ne.symm
    have h1 : (H.neighborFinset u \ H.neighborFinset v).card +
        (H.neighborFinset u ∩ H.neighborFinset v).card = (H.neighborFinset u).card :=
      Finset.card_sdiff_add_card_inter _ _
    rw [Finset.inter_comm, hinter_vu, Finset.card_insert_of_notMem hr_nmem_vu,
      SimpleGraph.card_neighborFinset_eq_degree, hreg u] at h1
    have hcomm : H.neighborFinset v ∩ H.neighborFinset u = H.neighborFinset u ∩ H.neighborFinset v :=
      Finset.inter_comm _ _
    rw [hcomm] at h1
    have h2 : ((H.neighborFinset u \ H.neighborFinset v).card : ℝ) + ((a_uv : ℝ) + 1) = (Δ : ℝ) := by
      exact_mod_cast h1
    have ha_eq : (a_uv : ℝ) = (Δ : ℝ) * c_uv := by
      dsimp only [c_uv, a_uv]; exact (mul_div_cancel₀ _ (ne_of_gt hΔ_r)).symm
    linarith
  have hb_uv := h_half_pair u v huv_ne huv_nadj (hreg u) hcard_sdiff_le
  have hb_vu := h_half_pair v u huv_ne.symm (fun h => huv_nadj (H.adj_symm h)) (hreg v) hsdiff_vu
  have hsum_two :
      unifProb (fun ω : PrioritySpace W k Q =>
        inIndepSet H ω u ∧ inIndepSet H ω v ∧ prio ω u < prio ω v) +
      unifProb (fun ω : PrioritySpace W k Q =>
        inIndepSet H ω v ∧ inIndepSet H ω u ∧ prio ω v < prio ω u) ≤
      unifProb (fun ω : PrioritySpace W k Q => inIndepSet H ω u ∧ inIndepSet H ω v) := by
    let E_b (b : Bool) (ω : PrioritySpace W k Q) : Prop :=
      if b then (inIndepSet H ω u ∧ inIndepSet H ω v ∧ prio ω u < prio ω v)
      else (inIndepSet H ω v ∧ inIndepSet H ω u ∧ prio ω v < prio ω u)
    have hdisj_b : ∀ b₁ ∈ (Finset.univ : Finset Bool), ∀ b₂ ∈ (Finset.univ : Finset Bool),
        b₁ ≠ b₂ → ∀ ω, ¬ (E_b b₁ ω ∧ E_b b₂ ω) := by
      intro b₁ _ b₂ _ hne ω ⟨h1, h2⟩
      cases b₁ <;> cases b₂
      · exact hne rfl
      · dsimp [E_b] at h1 h2; omega
      · dsimp [E_b] at h1 h2; omega
      · exact hne rfl
    have heq_b : unifProb (fun ω => ∃ b ∈ (Finset.univ : Finset Bool), E_b b ω) =
        unifProb (fun ω : PrioritySpace W k Q =>
          inIndepSet H ω u ∧ inIndepSet H ω v ∧ prio ω u < prio ω v) +
        unifProb (fun ω : PrioritySpace W k Q =>
          inIndepSet H ω v ∧ inIndepSet H ω u ∧ prio ω v < prio ω u) := by
      rw [unifProb_disjoint_biUnion Finset.univ E_b hdisj_b]
      have : (Finset.univ : Finset Bool) = {true, false} := by decide
      rw [this, Finset.sum_pair (by decide : true ≠ false)]
      rfl
    rw [← heq_b]
    apply unifProb_mono
    rintro ω ⟨b, -, hb⟩
    cases b <;> [exact ⟨hb.2.1, hb.1⟩; exact ⟨hb.1, hb.2.1⟩]
  have h2_alg :
      2 * ((1 / (Δ : ℝ) ^ 2) *
        (1 / (2 - c_uv) - (4 * γ ^ 2 / (Δ : ℝ) + 3 * γ / (Q : ℝ) + 2 * Real.exp (-(γ / 3))))) =
      (1 / (Δ : ℝ) ^ 2) *
        (2 / (2 - c_uv) - (8 * γ ^ 2 / (Δ : ℝ) + 6 * γ / (Q : ℝ) + 4 * Real.exp (-(γ / 3)))) := by
    ring
  linarith

private lemma ordered_triple_inIndepSet_prob_le {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {Δ k Q : ℕ}
    (hΔ : 4 ≤ Δ) (hk : 4 ≤ k) (hQ : 1 ≤ Q)
    (r v₁ v₂ v₃ : W) (hreg : H.IsRegularOfDegree Δ) (hno : NoOutsideCommonNeighbor H r)
    (hv₁ : v₁ ∈ H.neighborFinset r) (hv₂ : v₂ ∈ H.neighborFinset r)
    (hv₃ : v₃ ∈ H.neighborFinset r)
    (h12_ne : v₁ ≠ v₂) (h13_ne : v₁ ≠ v₃) (h23_ne : v₂ ≠ v₃)
    (h12_na : ¬ H.Adj v₁ v₂) (h13_na : ¬ H.Adj v₁ v₃) (h23_na : ¬ H.Adj v₂ v₃) :
    let γ : ℝ := (Δ : ℝ) / (k : ℝ)
    let Nr := H.neighborFinset r
    let c12 : ℝ := (((Nr ∩ (H.neighborFinset v₁ ∩ H.neighborFinset v₂)).card : ℕ) : ℝ) / (Δ : ℝ)
    let c13 : ℝ := (((Nr ∩ (H.neighborFinset v₁ ∩ H.neighborFinset v₃)).card : ℕ) : ℝ) / (Δ : ℝ)
    let c23 : ℝ := (((Nr ∩ (H.neighborFinset v₂ ∩ H.neighborFinset v₃)).card : ℕ) : ℝ) / (Δ : ℝ)
    let c123 : ℝ :=
      (((Nr ∩ (H.neighborFinset v₁ ∩ H.neighborFinset v₂ ∩ H.neighborFinset v₃)).card : ℕ) : ℝ) /
        (Δ : ℝ)
    let D123 : ℝ := 3 - c12 - c13 - c23 + c123
    1 ≤ 2 - c12 ∧ 1 ≤ D123 ∧
    unifProb (fun ω : PrioritySpace W k Q =>
      inIndepSet H ω v₁ ∧ inIndepSet H ω v₂ ∧ inIndepSet H ω v₃ ∧
        prio ω v₁ < prio ω v₂ ∧ prio ω v₂ < prio ω v₃) ≤
      (1 / (Δ : ℝ) ^ 3) * (1 / ((2 - c12) * D123) + 4 * γ / (Δ : ℝ)) := by
  have _ : Nonempty (PriorityCoord k Q) := nonempty_priorityCoord (by omega) (by omega)
  intro γ Nr c12 c13 c23 c123 D123
  have hk_pos : 0 < k := by omega
  have hQ_pos : 0 < Q := by omega
  have hΔ_r : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  have hk_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hQ_r : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ_pos
  have hγ_pos : 0 < γ := div_pos hΔ_r hk_r
  let N1 := H.neighborFinset v₁
  let N2_s := H.neighborFinset v₂ \ N1
  let N3_s := H.neighborFinset v₃ \ (N1 ∪ H.neighborFinset v₂)
  have ⟨hi12, hr12⟩ := common_neighbors_eq_insert_of_noOutside H hno hv₁ hv₂ h12_ne
  have ⟨hi13, hr13⟩ := common_neighbors_eq_insert_of_noOutside H hno hv₁ hv₃ h13_ne
  have ⟨hi23, hr23⟩ := common_neighbors_eq_insert_of_noOutside H hno hv₂ hv₃ h23_ne
  have hi123 :
      (H.neighborFinset v₃ ∩ N1) ∩ (H.neighborFinset v₃ ∩ H.neighborFinset v₂) =
        insert r (Nr ∩ (N1 ∩ H.neighborFinset v₂ ∩ H.neighborFinset v₃)) ∧
      r ∉ Nr ∩ (N1 ∩ H.neighborFinset v₂ ∩ H.neighborFinset v₃) := by
    have hr_n : r ∉ Nr ∩ (N1 ∩ H.neighborFinset v₂ ∩ H.neighborFinset v₃) := fun h =>
      H.loopless.irrefl r ((H.mem_neighborFinset r r).mp (Finset.mem_inter.mp h).1)
    refine ⟨?_, hr_n⟩
    ext q
    have hcomm13 : H.neighborFinset v₃ ∩ N1 = N1 ∩ H.neighborFinset v₃ := Finset.inter_comm _ _
    rw [hcomm13, hi13]
    simp only [Finset.mem_inter, Finset.mem_insert, Nr, N1, H.mem_neighborFinset]
    constructor
    · rintro ⟨hqr | ⟨hrq, h1q, h3q⟩, _, h2q⟩
      · exact Or.inl hqr
      · exact Or.inr ⟨hrq, ⟨h1q, h2q⟩, h3q⟩
    · rintro (hqr | ⟨hrq, ⟨h1q, h2q⟩, h3q⟩)
      · rw [hqr]
        exact ⟨Or.inl rfl, H.adj_symm ((H.mem_neighborFinset r v₃).mp hv₃),
          H.adj_symm ((H.mem_neighborFinset r v₂).mp hv₂)⟩
      · exact ⟨Or.inr ⟨hrq, h1q, h3q⟩, h3q, h2q⟩
  have hc12_le1 : c12 ≤ 1 := by
    dsimp only [c12]
    rw [div_le_one hΔ_r]
    have hle : (Nr ∩ (H.neighborFinset v₁ ∩ H.neighborFinset v₂)).card ≤ Nr.card :=
      Finset.card_le_card Finset.inter_subset_left
    dsimp only [Nr] at hle
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg r] at hle
    exact_mod_cast hle
  have hcard_N2s : ((N2_s.card : ℝ) + 1) = (Δ : ℝ) * (1 - c12) := by
    have h1 : N2_s.card + (H.neighborFinset v₂ ∩ N1).card = (H.neighborFinset v₂).card :=
      Finset.card_sdiff_add_card_inter _ _
    dsimp only [N1] at h1
    rw [Finset.inter_comm, hi12, Finset.card_insert_of_notMem hr12,
      SimpleGraph.card_neighborFinset_eq_degree, hreg v₂] at h1
    have h2 : (N2_s.card : ℝ) + ((((Nr ∩ (N1 ∩ H.neighborFinset v₂)).card : ℕ) : ℝ) + 1) = (Δ : ℝ) := by
      dsimp only [Nr, N1]; exact_mod_cast h1
    have h3 : (((Nr ∩ (N1 ∩ H.neighborFinset v₂)).card : ℕ) : ℝ) = (Δ : ℝ) * c12 := by
      dsimp only [c12, N1]; exact (mul_div_cancel₀ _ (ne_of_gt hΔ_r)).symm
    linarith
  have hcard_N3s : ((N3_s.card : ℝ) + 1) = (Δ : ℝ) * (1 - c13 - c23 + c123) := by
    have h1 : N3_s.card + (H.neighborFinset v₃ ∩ (N1 ∪ H.neighborFinset v₂)).card =
        (H.neighborFinset v₃).card := Finset.card_sdiff_add_card_inter _ _
    have hunion : H.neighborFinset v₃ ∩ (N1 ∪ H.neighborFinset v₂) =
        (H.neighborFinset v₃ ∩ N1) ∪ (H.neighborFinset v₃ ∩ H.neighborFinset v₂) :=
      Finset.inter_union_distrib_left _ _ _
    have hu_ie := Finset.card_union_add_card_inter
      (H.neighborFinset v₃ ∩ N1) (H.neighborFinset v₃ ∩ H.neighborFinset v₂)
    rw [← hunion, hi123.1, Finset.card_insert_of_notMem hi123.2] at hu_ie
    have hc13_card : (H.neighborFinset v₃ ∩ N1).card =
        (Nr ∩ (N1 ∩ H.neighborFinset v₃)).card + 1 := by
      conv_lhs =>
        dsimp only [N1]
        rw [Finset.inter_comm, hi13, Finset.card_insert_of_notMem hr13]
    have hc23_card : (H.neighborFinset v₃ ∩ H.neighborFinset v₂).card =
        (Nr ∩ (H.neighborFinset v₂ ∩ H.neighborFinset v₃)).card + 1 := by
      conv_lhs =>
        rw [Finset.inter_comm, hi23, Finset.card_insert_of_notMem hr23]
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg v₃] at h1
    have h_nat : N3_s.card + (Nr ∩ (N1 ∩ H.neighborFinset v₃)).card +
        (Nr ∩ (H.neighborFinset v₂ ∩ H.neighborFinset v₃)).card + 1 =
        Δ + (Nr ∩ (N1 ∩ H.neighborFinset v₂ ∩ H.neighborFinset v₃)).card := by omega
    have h_real : (N3_s.card : ℝ) + (((Nr ∩ (N1 ∩ H.neighborFinset v₃)).card : ℕ) : ℝ) +
        (((Nr ∩ (H.neighborFinset v₂ ∩ H.neighborFinset v₃)).card : ℕ) : ℝ) + 1 =
        (Δ : ℝ) + (((Nr ∩ (N1 ∩ H.neighborFinset v₂ ∩ H.neighborFinset v₃)).card : ℕ) : ℝ) := by
      exact_mod_cast h_nat
    have e13 : (((Nr ∩ (N1 ∩ H.neighborFinset v₃)).card : ℕ) : ℝ) = (Δ : ℝ) * c13 := by
      dsimp only [c13, N1]; exact (mul_div_cancel₀ _ (ne_of_gt hΔ_r)).symm
    have e23 : (((Nr ∩ (H.neighborFinset v₂ ∩ H.neighborFinset v₃)).card : ℕ) : ℝ) = (Δ : ℝ) * c23 := by
      dsimp only [c23]; exact (mul_div_cancel₀ _ (ne_of_gt hΔ_r)).symm
    have e123 : (((Nr ∩ (N1 ∩ H.neighborFinset v₂ ∩ H.neighborFinset v₃)).card : ℕ) : ℝ) =
        (Δ : ℝ) * c123 := by
      dsimp only [c123, N1]; exact (mul_div_cancel₀ _ (ne_of_gt hΔ_r)).symm
    linarith
  have h1mc12_pos : 0 < 1 - c12 := by
    have hpos : (0 : ℝ) < (Δ : ℝ) * (1 - c12) := by
      rw [← hcard_N2s]; exact Nat.cast_add_one_pos _
    exact pos_of_mul_pos_right hpos (le_of_lt hΔ_r)
  have h3_coeff_pos : 0 < 1 - c13 - c23 + c123 := by
    have hpos : (0 : ℝ) < (Δ : ℝ) * (1 - c13 - c23 + c123) := by
      rw [← hcard_N3s]; exact Nat.cast_add_one_pos _
    exact pos_of_mul_pos_right hpos (le_of_lt hΔ_r)
  have hD123_ge1 : 1 ≤ D123 := by
    dsimp only [D123]; linarith
  refine ⟨by linarith, hD123_ge1, ?_⟩
  let T_strict : Finset (Fin Q × Fin Q × Fin Q) :=
    Finset.univ.filter (fun t => t.1.1 < t.2.1.1 ∧ t.2.1.1 < t.2.2.1)
  let E_t (t : Fin Q × Fin Q × Fin Q) (ω : PrioritySpace W k Q) : Prop :=
    ω v₁ = (⟨0, hk_pos⟩, t.1) ∧
    ω v₂ = (⟨0, hk_pos⟩, t.2.1) ∧
    ω v₃ = (⟨0, hk_pos⟩, t.2.2) ∧
    (∀ z ∈ N1, ¬ isAct ω z ∨ prio ω z < t.1.1) ∧
    (∀ z ∈ N2_s, ¬ isAct ω z ∨ prio ω z < t.2.1.1) ∧
    (∀ z ∈ N3_s, ¬ isAct ω z ∨ prio ω z < t.2.2.1)
  have hcov : unifProb (fun ω : PrioritySpace W k Q =>
      inIndepSet H ω v₁ ∧ inIndepSet H ω v₂ ∧ inIndepSet H ω v₃ ∧
        prio ω v₁ < prio ω v₂ ∧ prio ω v₂ < prio ω v₃) ≤
      ∑ t ∈ T_strict, unifProb (E_t t) := by
    refine le_trans (unifProb_mono (F := fun ω => ∃ t ∈ T_strict, E_t t ω) ?_)
      (unifProb_biUnion_le T_strict E_t)
    rintro ω ⟨hI1, hI2, hI3, hp12, hp23⟩
    let t : Fin Q × Fin Q × Fin Q := ((ω v₁).2, (ω v₂).2, (ω v₃).2)
    refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hp12, hp23⟩,
      Prod.ext (Fin.ext hI1.1) rfl, Prod.ext (Fin.ext hI2.1) rfl,
      Prod.ext (Fin.ext hI3.1) rfl, ?_, ?_, ?_⟩
    · intro z hz
      by_cases ha : isAct ω z
      · exact Or.inr (hI1.2 z ((H.mem_neighborFinset v₁ z).mp hz) ha)
      · exact Or.inl ha
    · intro z hz
      by_cases ha : isAct ω z
      · exact Or.inr (hI2.2 z ((H.mem_neighborFinset v₂ z).mp (Finset.mem_sdiff.mp hz).1) ha)
      · exact Or.inl ha
    · intro z hz
      by_cases ha : isAct ω z
      · exact Or.inr (hI3.2 z ((H.mem_neighborFinset v₃ z).mp (Finset.mem_sdiff.mp hz).1) ha)
      · exact Or.inl ha
  let u₁ : ℝ := γ / (Q : ℝ)
  let u₂ : ℝ := γ * (2 - c12) / (Q : ℝ)
  let u₃ : ℝ := γ * D123 / (Q : ℝ)
  have hu₁_pos : 0 < u₁ := div_pos hγ_pos hQ_r
  have hu₂_pos : 0 < u₂ := div_pos (mul_pos hγ_pos (by linarith)) hQ_r
  have hu₃_pos : 0 < u₃ := div_pos (mul_pos hγ_pos (by linarith)) hQ_r
  have hEt_le : ∀ t ∈ T_strict,
      unifProb (E_t t) ≤
        (1 / ((k : ℝ) * (Q : ℝ))) ^ 3 * (1 / (1 - 1 / (k : ℝ)) ^ 2) *
          (Real.exp (-(u₁ * (((t.2.1.1 - t.1.1 - 1 : ℕ) : ℝ) + 1))) *
           Real.exp (-(u₂ * (((t.2.2.1 - t.2.1.1 - 1 : ℕ) : ℝ) + 1))) *
           Real.exp (-(u₃ * (((Q - 1 - t.2.2.1 : ℕ) : ℝ) + 1)))) := by
    intro t ht
    rcases (Finset.mem_filter.mp ht).2 with ⟨ht12, ht23⟩
    have ht3_lt : t.2.2.1 < Q := t.2.2.2
    have hv1_nN1 : v₁ ∉ N1 := fun h => H.loopless.irrefl v₁ ((H.mem_neighborFinset _ _).mp h)
    have hv2_nN1 : v₂ ∉ N1 := fun h => h12_na ((H.mem_neighborFinset _ _).mp h)
    have hv3_nN1 : v₃ ∉ N1 := fun h => h13_na ((H.mem_neighborFinset _ _).mp h)
    have hv1_nN2s : v₁ ∉ N2_s := fun h =>
      h12_na (H.adj_symm ((H.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp h).1))
    have hv2_nN2s : v₂ ∉ N2_s := fun h =>
      H.loopless.irrefl v₂ ((H.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp h).1)
    have hv3_nN2s : v₃ ∉ N2_s := fun h =>
      h23_na ((H.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp h).1)
    have hv1_nN3s : v₁ ∉ N3_s := fun h =>
      h13_na (H.adj_symm ((H.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp h).1))
    have hv2_nN3s : v₂ ∉ N3_s := fun h =>
      h23_na (H.adj_symm ((H.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp h).1))
    have hv3_nN3s : v₃ ∉ N3_s := fun h =>
      H.loopless.irrefl v₃ ((H.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp h).1)
    have hdisj_1_2 : Disjoint N1 N2_s := Finset.disjoint_sdiff
    have hdisj_12_3 : Disjoint (N1 ∪ N2_s) N3_s := by
      refine Finset.disjoint_left.mpr fun z hz12 hz3 => ?_
      have hnot := (Finset.mem_sdiff.mp hz3).2
      rcases Finset.mem_union.mp hz12 with h1 | h2
      · exact hnot (Finset.mem_union_left _ h1)
      · exact hnot (Finset.mem_union_right _ (Finset.mem_sdiff.mp h2).1)
    let S_all : Finset W := insert v₁ (insert v₂ (insert v₃ ((N1 ∪ N2_s) ∪ N3_s)))
    let P_c (z : W) (c : PriorityCoord k Q) : Prop :=
      if z = v₁ then c = (⟨0, hk_pos⟩, t.1)
      else if z = v₂ then c = (⟨0, hk_pos⟩, t.2.1)
      else if z = v₃ then c = (⟨0, hk_pos⟩, t.2.2)
      else if z ∈ N1 then (c.1.1 ≠ 0 ∨ c.2.1 < t.1.1)
      else if z ∈ N2_s then (c.1.1 ≠ 0 ∨ c.2.1 < t.2.1.1)
      else (c.1.1 ≠ 0 ∨ c.2.1 < t.2.2.1)
    have hEt_eq : unifProb (E_t t) =
        unifProb (fun ω : PrioritySpace W k Q => ∀ z ∈ S_all, P_c z (ω z)) := by
      apply unifProb_congr
      intro ω
      dsimp only [S_all, P_c, E_t]
      simp only [Finset.mem_insert, Finset.mem_union, forall_eq_or_imp, ↓reduceIte,
        h12_ne.symm, h13_ne.symm, h23_ne.symm]
      refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
      constructor
      · rintro ⟨h1, h2, h3⟩ z ((hz1 | hz2) | hz3)
        · have n1 : z ≠ v₁ := fun h => hv1_nN1 (h ▸ hz1)
          have n2 : z ≠ v₂ := fun h => hv2_nN1 (h ▸ hz1)
          have n3 : z ≠ v₃ := fun h => hv3_nN1 (h ▸ hz1)
          simpa [n1, n2, n3, hz1, isAct, prio] using h1 z hz1
        · have n1 : z ≠ v₁ := fun h => hv1_nN2s (h ▸ hz2)
          have n2 : z ≠ v₂ := fun h => hv2_nN2s (h ▸ hz2)
          have n3 : z ≠ v₃ := fun h => hv3_nN2s (h ▸ hz2)
          have nn1 : z ∉ N1 := (Finset.mem_sdiff.mp hz2).2
          simpa [n1, n2, n3, nn1, hz2, isAct, prio] using h2 z hz2
        · have n1 : z ≠ v₁ := fun h => hv1_nN3s (h ▸ hz3)
          have n2 : z ≠ v₂ := fun h => hv2_nN3s (h ▸ hz3)
          have n3 : z ≠ v₃ := fun h => hv3_nN3s (h ▸ hz3)
          have nn1 : z ∉ N1 := fun h => (Finset.mem_sdiff.mp hz3).2 (Finset.mem_union_left _ h)
          have nn2 : z ∉ N2_s := fun h =>
            (Finset.mem_sdiff.mp hz3).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp h).1)
          simpa [n1, n2, n3, nn1, nn2, isAct, prio] using h3 z hz3
      · intro hall
        refine ⟨fun z hz1 => ?_, fun z hz2 => ?_, fun z hz3 => ?_⟩
        · have n1 : z ≠ v₁ := fun h => hv1_nN1 (h ▸ hz1)
          have n2 : z ≠ v₂ := fun h => hv2_nN1 (h ▸ hz1)
          have n3 : z ≠ v₃ := fun h => hv3_nN1 (h ▸ hz1)
          simpa [n1, n2, n3, hz1, isAct, prio] using hall z (Or.inl (Or.inl hz1))
        · have n1 : z ≠ v₁ := fun h => hv1_nN2s (h ▸ hz2)
          have n2 : z ≠ v₂ := fun h => hv2_nN2s (h ▸ hz2)
          have n3 : z ≠ v₃ := fun h => hv3_nN2s (h ▸ hz2)
          have nn1 : z ∉ N1 := (Finset.mem_sdiff.mp hz2).2
          simpa [n1, n2, n3, nn1, hz2, isAct, prio] using hall z (Or.inl (Or.inr hz2))
        · have n1 : z ≠ v₁ := fun h => hv1_nN3s (h ▸ hz3)
          have n2 : z ≠ v₂ := fun h => hv2_nN3s (h ▸ hz3)
          have n3 : z ≠ v₃ := fun h => hv3_nN3s (h ▸ hz3)
          have nn1 : z ∉ N1 := fun h => (Finset.mem_sdiff.mp hz3).2 (Finset.mem_union_left _ h)
          have nn2 : z ∉ N2_s := fun h =>
            (Finset.mem_sdiff.mp hz3).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp h).1)
          simpa [n1, n2, n3, nn1, nn2, isAct, prio] using hall z (Or.inr hz3)
    have hn_v1 : v₁ ∉ insert v₂ (insert v₃ ((N1 ∪ N2_s) ∪ N3_s)) := by
      simp [h12_ne, h13_ne, hv1_nN1, hv1_nN2s, hv1_nN3s]
    have hn_v2 : v₂ ∉ insert v₃ ((N1 ∪ N2_s) ∪ N3_s) := by
      simp [h23_ne, hv2_nN1, hv2_nN2s, hv2_nN3s]
    have hn_v3 : v₃ ∉ (N1 ∪ N2_s) ∪ N3_s := by
      simp [hv3_nN1, hv3_nN2s, hv3_nN3s]
    rw [hEt_eq, unifProb_forall_singleton S_all P_c,
      Finset.prod_insert hn_v1, Finset.prod_insert hn_v2, Finset.prod_insert hn_v3,
      Finset.prod_union hdisj_12_3, Finset.prod_union hdisj_1_2]
    have hp1 : unifProb (fun ω : PrioritySpace W k Q => P_c v₁ (ω v₁)) = 1 / ((k : ℝ) * (Q : ℝ)) := by
      simpa [P_c] using priorityCoord_eq_prob hk_pos hQ_pos v₁ (⟨0, hk_pos⟩, t.1)
    have hp2 : unifProb (fun ω : PrioritySpace W k Q => P_c v₂ (ω v₂)) = 1 / ((k : ℝ) * (Q : ℝ)) := by
      have hc : unifProb (fun ω : PrioritySpace W k Q => P_c v₂ (ω v₂)) =
          unifProb (fun ω : PrioritySpace W k Q => ω v₂ = (⟨0, hk_pos⟩, t.2.1)) :=
        unifProb_congr fun ω => by simp [P_c, h12_ne.symm]
      rw [hc]; exact priorityCoord_eq_prob hk_pos hQ_pos v₂ (⟨0, hk_pos⟩, t.2.1)
    have hp3 : unifProb (fun ω : PrioritySpace W k Q => P_c v₃ (ω v₃)) = 1 / ((k : ℝ) * (Q : ℝ)) := by
      have hc : unifProb (fun ω : PrioritySpace W k Q => P_c v₃ (ω v₃)) =
          unifProb (fun ω : PrioritySpace W k Q => ω v₃ = (⟨0, hk_pos⟩, t.2.2)) :=
        unifProb_congr fun ω => by simp [P_c, h13_ne.symm, h23_ne.symm]
      rw [hc]; exact priorityCoord_eq_prob hk_pos hQ_pos v₃ (⟨0, hk_pos⟩, t.2.2)
    have hN1_p : ∀ z ∈ N1, unifProb (fun ω : PrioritySpace W k Q => P_c z (ω z)) =
        1 - ((Q - t.1.1 : ℕ) : ℝ) / ((k : ℝ) * (Q : ℝ)) := by
      intro z hz
      have n1 : z ≠ v₁ := fun h => hv1_nN1 (h ▸ hz)
      have n2 : z ≠ v₂ := fun h => hv2_nN1 (h ▸ hz)
      have n3 : z ≠ v₃ := fun h => hv3_nN1 (h ▸ hz)
      have hc : unifProb (fun ω : PrioritySpace W k Q => P_c z (ω z)) =
          unifProb (fun ω : PrioritySpace W k Q => ¬ isAct ω z ∨ prio ω z < t.1.1) :=
        unifProb_congr fun ω => by dsimp only [P_c]; simp [n1, n2, n3, hz, isAct, prio]
      rw [hc]; exact priorityCoord_survive_prob hk_pos hQ_pos z t.1
    have hN2_p : ∀ z ∈ N2_s, unifProb (fun ω : PrioritySpace W k Q => P_c z (ω z)) =
        1 - ((Q - t.2.1.1 : ℕ) : ℝ) / ((k : ℝ) * (Q : ℝ)) := by
      intro z hz
      have n1 : z ≠ v₁ := fun h => hv1_nN2s (h ▸ hz)
      have n2 : z ≠ v₂ := fun h => hv2_nN2s (h ▸ hz)
      have n3 : z ≠ v₃ := fun h => hv3_nN2s (h ▸ hz)
      have nn1 : z ∉ N1 := (Finset.mem_sdiff.mp hz).2
      have hc : unifProb (fun ω : PrioritySpace W k Q => P_c z (ω z)) =
          unifProb (fun ω : PrioritySpace W k Q => ¬ isAct ω z ∨ prio ω z < t.2.1.1) :=
        unifProb_congr fun ω => by dsimp only [P_c]; simp [n1, n2, n3, nn1, hz, isAct, prio]
      rw [hc]; exact priorityCoord_survive_prob hk_pos hQ_pos z t.2.1
    have hN3_p : ∀ z ∈ N3_s, unifProb (fun ω : PrioritySpace W k Q => P_c z (ω z)) =
        1 - ((Q - t.2.2.1 : ℕ) : ℝ) / ((k : ℝ) * (Q : ℝ)) := by
      intro z hz
      have n1 : z ≠ v₁ := fun h => hv1_nN3s (h ▸ hz)
      have n2 : z ≠ v₂ := fun h => hv2_nN3s (h ▸ hz)
      have n3 : z ≠ v₃ := fun h => hv3_nN3s (h ▸ hz)
      have nn1 : z ∉ N1 := fun h => (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_left _ h)
      have nn2 : z ∉ N2_s := fun h =>
        (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp h).1)
      have hc : unifProb (fun ω : PrioritySpace W k Q => P_c z (ω z)) =
          unifProb (fun ω : PrioritySpace W k Q => ¬ isAct ω z ∨ prio ω z < t.2.2.1) :=
        unifProb_congr fun ω => by dsimp only [P_c]; simp [n1, n2, n3, nn1, nn2, isAct, prio]
      rw [hc]; exact priorityCoord_survive_prob hk_pos hQ_pos z t.2.2
    rw [hp1, hp2, hp3, Finset.prod_congr rfl hN1_p, Finset.prod_congr rfl hN2_p,
      Finset.prod_congr rfl hN3_p, Finset.prod_const, Finset.prod_const, Finset.prod_const]
    have hN1_card : N1.card = Δ := by
      change (H.neighborFinset v₁).card = Δ
      rw [SimpleGraph.card_neighborFinset_eq_degree, hreg v₁]
    rw [hN1_card]
    have h_pow_exp : ∀ (m_nat d : ℕ), 1 ≤ m_nat → m_nat ≤ Q →
        (1 - (m_nat : ℝ) / ((k : ℝ) * (Q : ℝ))) ^ d ≤
          Real.exp (-((d : ℝ) * ((m_nat : ℝ) / ((k : ℝ) * (Q : ℝ))))) := by
      intro m_nat d _ hmQ
      have hx_le1 : (m_nat : ℝ) / ((k : ℝ) * (Q : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have hm_r : (m_nat : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hmQ
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
        calc (m_nat : ℝ) ≤ 1 * (Q : ℝ) := by linarith
          _ ≤ (k : ℝ) * (Q : ℝ) := mul_le_mul_of_nonneg_right hk1 (le_of_lt hQ_r)
      have h1 : 1 - (m_nat : ℝ) / ((k : ℝ) * (Q : ℝ)) ≤
          Real.exp (-((m_nat : ℝ) / ((k : ℝ) * (Q : ℝ)))) := by
        linarith [Real.add_one_le_exp (-((m_nat : ℝ) / ((k : ℝ) * (Q : ℝ))))]
      calc (1 - (m_nat : ℝ) / ((k : ℝ) * (Q : ℝ))) ^ d
          ≤ (Real.exp (-((m_nat : ℝ) / ((k : ℝ) * (Q : ℝ))))) ^ d :=
            pow_le_pow_left₀ (by linarith) h1 d
        _ = Real.exp (-((d : ℝ) * ((m_nat : ℝ) / ((k : ℝ) * (Q : ℝ))))) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
    have h_pow_exp_plus1 : ∀ (m_nat d : ℕ), 1 ≤ m_nat → m_nat ≤ Q →
        (1 - (m_nat : ℝ) / ((k : ℝ) * (Q : ℝ))) ^ d ≤
          (1 / (1 - 1 / (k : ℝ))) *
            Real.exp (-(((d : ℝ) + 1) * ((m_nat : ℝ) / ((k : ℝ) * (Q : ℝ))))) := by
      intro m_nat d hm1 hmQ
      set x := (m_nat : ℝ) / ((k : ℝ) * (Q : ℝ))
      have hx_k : x ≤ 1 / (k : ℝ) := by
        dsimp only [x]
        have hm_r : (m_nat : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hmQ
        have : (m_nat : ℝ) / ((k : ℝ) * (Q : ℝ)) = ((m_nat : ℝ) / (Q : ℝ)) * (1 / (k : ℝ)) := by ring
        rw [this]
        exact mul_le_of_le_one_left (by positivity) ((div_le_one hQ_r).mpr hm_r)
      have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h1mk_pos : 0 < 1 - 1 / (k : ℝ) := by
        have : 1 / (k : ℝ) ≤ 1 / 4 := (one_div_le_one_div hk_r (by norm_num)).mpr hk4
        linarith
      have h1mx_pos : 0 < 1 - x := by linarith
      have h_eq : (1 - x) ^ d = (1 / (1 - x)) * (1 - x) ^ (d + 1) := by
        rw [pow_succ']
        field_simp [ne_of_gt h1mx_pos]
      have h_inv : 1 / (1 - x) ≤ 1 / (1 - 1 / (k : ℝ)) :=
        one_div_le_one_div_of_le h1mk_pos (by linarith)
      have h_p := h_pow_exp m_nat (d + 1) hm1 hmQ
      push_cast at h_p
      rw [h_eq]
      exact mul_le_mul h_inv h_p (pow_nonneg (le_of_lt h1mx_pos) _) (by positivity)
    have hb1 := h_pow_exp (Q - t.1.1) Δ (by omega) (by omega)
    have hb2 := h_pow_exp_plus1 (Q - t.2.1.1) N2_s.card (by omega) (by omega)
    have hb3 := h_pow_exp_plus1 (Q - t.2.2.1) N3_s.card (by omega) (by omega)
    rw [hcard_N2s] at hb2
    rw [hcard_N3s] at hb3
    have hexp_split :
        Real.exp (-((Δ : ℝ) * (((Q - t.1.1 : ℕ) : ℝ) / ((k : ℝ) * (Q : ℝ))))) *
        Real.exp (-(((Δ : ℝ) * (1 - c12)) * (((Q - t.2.1.1 : ℕ) : ℝ) / ((k : ℝ) * (Q : ℝ))))) *
        Real.exp (-(((Δ : ℝ) * (1 - c13 - c23 + c123)) *
          (((Q - t.2.2.1 : ℕ) : ℝ) / ((k : ℝ) * (Q : ℝ))))) =
        Real.exp (-(u₁ * (((t.2.1.1 - t.1.1 - 1 : ℕ) : ℝ) + 1))) *
        Real.exp (-(u₂ * (((t.2.2.1 - t.2.1.1 - 1 : ℕ) : ℝ) + 1))) *
        Real.exp (-(u₃ * (((Q - 1 - t.2.2.1 : ℕ) : ℝ) + 1))) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      have hm3 : ((Q - t.2.2.1 : ℕ) : ℝ) = ((Q - 1 - t.2.2.1 : ℕ) : ℝ) + 1 := by
        have : Q - t.2.2.1 = (Q - 1 - t.2.2.1) + 1 := by omega
        exact_mod_cast this
      have hm2 : ((Q - t.2.1.1 : ℕ) : ℝ) =
          (((Q - 1 - t.2.2.1 : ℕ) : ℝ) + 1) + (((t.2.2.1 - t.2.1.1 - 1 : ℕ) : ℝ) + 1) := by
        have : Q - t.2.1.1 = (Q - 1 - t.2.2.1) + 1 + ((t.2.2.1 - t.2.1.1 - 1) + 1) := by omega
        exact_mod_cast this
      have hm1 : ((Q - t.1.1 : ℕ) : ℝ) =
          (((Q - 1 - t.2.2.1 : ℕ) : ℝ) + 1) + (((t.2.2.1 - t.2.1.1 - 1 : ℕ) : ℝ) + 1) +
            (((t.2.1.1 - t.1.1 - 1 : ℕ) : ℝ) + 1) := by
        have : Q - t.1.1 = (Q - 1 - t.2.2.1) + 1 + ((t.2.2.1 - t.2.1.1 - 1) + 1) +
            ((t.2.1.1 - t.1.1 - 1) + 1) := by omega
        exact_mod_cast this
      rw [hm1, hm2, hm3]
      dsimp only [u₁, u₂, u₃, D123, γ]
      ring
    have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h1mk_pos : 0 ≤ 1 / (1 - 1 / (k : ℝ)) := by
      have : 1 / (k : ℝ) ≤ 1 / 4 := (one_div_le_one_div hk_r (by norm_num)).mpr hk4
      have : 0 < 1 - 1 / (k : ℝ) := by linarith
      positivity
    have hbase_nn : ∀ m_nat : ℕ, m_nat ≤ Q →
        0 ≤ 1 - (m_nat : ℝ) / ((k : ℝ) * (Q : ℝ)) := by
      intro m_nat hmQ
      have hm_r : (m_nat : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hmQ
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
      have h1 : (m_nat : ℝ) / ((k : ℝ) * (Q : ℝ)) ≤ 1 :=
        (div_le_one (by positivity)).mpr (le_trans (by linarith)
          (mul_le_mul_of_nonneg_right hk1 (le_of_lt hQ_r)))
      linarith
    have hprod23 := mul_le_mul hb2 hb3
      (pow_nonneg (hbase_nn _ (by omega)) _) (by positivity)
    have hprod123 := mul_le_mul hb1 hprod23
      (mul_nonneg (pow_nonneg (hbase_nn _ (by omega)) _) (pow_nonneg (hbase_nn _ (by omega)) _))
      (le_of_lt (Real.exp_pos _))
    calc
      (1 / ((k : ℝ) * (Q : ℝ))) *
        ((1 / ((k : ℝ) * (Q : ℝ))) *
          ((1 / ((k : ℝ) * (Q : ℝ))) *
            (((1 - ((Q - t.1.1 : ℕ) : ℝ) / ((k : ℝ) * (Q : ℝ))) ^ Δ *
              (1 - ((Q - t.2.1.1 : ℕ) : ℝ) / ((k : ℝ) * (Q : ℝ))) ^ N2_s.card) *
              (1 - ((Q - t.2.2.1 : ℕ) : ℝ) / ((k : ℝ) * (Q : ℝ))) ^ N3_s.card)))
          = (1 / ((k : ℝ) * (Q : ℝ))) ^ 3 *
              ((1 - ((Q - t.1.1 : ℕ) : ℝ) / ((k : ℝ) * (Q : ℝ))) ^ Δ *
               ((1 - ((Q - t.2.1.1 : ℕ) : ℝ) / ((k : ℝ) * (Q : ℝ))) ^ N2_s.card *
                (1 - ((Q - t.2.2.1 : ℕ) : ℝ) / ((k : ℝ) * (Q : ℝ))) ^ N3_s.card)) := by ring
      _ ≤ (1 / ((k : ℝ) * (Q : ℝ))) ^ 3 *
            (Real.exp (-((Δ : ℝ) * (((Q - t.1.1 : ℕ) : ℝ) / ((k : ℝ) * (Q : ℝ))))) *
             (((1 / (1 - 1 / (k : ℝ))) *
                Real.exp (-(((Δ : ℝ) * (1 - c12)) * (((Q - t.2.1.1 : ℕ) : ℝ) / ((k : ℝ) * (Q : ℝ)))))) *
              ((1 / (1 - 1 / (k : ℝ))) *
                Real.exp (-(((Δ : ℝ) * (1 - c13 - c23 + c123)) *
                  (((Q - t.2.2.1 : ℕ) : ℝ) / ((k : ℝ) * (Q : ℝ)))))))) :=
            mul_le_mul_of_nonneg_left hprod123 (by positivity)
      _ = (1 / ((k : ℝ) * (Q : ℝ))) ^ 3 * (1 / (1 - 1 / (k : ℝ)) ^ 2) *
            (Real.exp (-((Δ : ℝ) * (((Q - t.1.1 : ℕ) : ℝ) / ((k : ℝ) * (Q : ℝ))))) *
             Real.exp (-(((Δ : ℝ) * (1 - c12)) * (((Q - t.2.1.1 : ℕ) : ℝ) / ((k : ℝ) * (Q : ℝ))))) *
             Real.exp (-(((Δ : ℝ) * (1 - c13 - c23 + c123)) *
               (((Q - t.2.2.1 : ℕ) : ℝ) / ((k : ℝ) * (Q : ℝ)))))) := by
            have hsq_inv : (1 / (1 - 1 / (k : ℝ))) * (1 / (1 - 1 / (k : ℝ))) =
                1 / (1 - 1 / (k : ℝ)) ^ 2 := by
              rw [one_div_mul_one_div, sq]
            linear_combination
              (1 / ((k : ℝ) * (Q : ℝ))) ^ 3 *
              (Real.exp (-((Δ : ℝ) * (((Q - t.1.1 : ℕ) : ℝ) / ((k : ℝ) * (Q : ℝ))))) *
               Real.exp (-(((Δ : ℝ) * (1 - c12)) * (((Q - t.2.1.1 : ℕ) : ℝ) / ((k : ℝ) * (Q : ℝ))))) *
               Real.exp (-(((Δ : ℝ) * (1 - c13 - c23 + c123)) *
                 (((Q - t.2.2.1 : ℕ) : ℝ) / ((k : ℝ) * (Q : ℝ)))))) * hsq_inv
      _ = _ := by rw [hexp_split]
  let map3 (t : Fin Q × Fin Q × Fin Q) : ℕ × ℕ × ℕ :=
    (t.2.1.1 - t.1.1 - 1, t.2.2.1 - t.2.1.1 - 1, Q - 1 - t.2.2.1)
  have hmap3_mem : ∀ t ∈ T_strict,
      map3 t ∈ Finset.range Q ×ˢ (Finset.range Q ×ˢ Finset.range Q) := by
    intro t ht
    rcases (Finset.mem_filter.mp ht).2 with ⟨h12, h23⟩
    have h3 := t.2.2.2
    simp only [map3, Finset.mem_product, Finset.mem_range]
    omega
  have hmap3_inj : ∀ t₁ ∈ T_strict, ∀ t₂ ∈ T_strict, map3 t₁ = map3 t₂ → t₁ = t₂ := by
    intro t₁ ht₁ t₂ ht₂ heq
    rcases (Finset.mem_filter.mp ht₁).2 with ⟨h12_1, h23_1⟩
    rcases (Finset.mem_filter.mp ht₂).2 with ⟨h12_2, h23_2⟩
    have h3_1 := t₁.2.2.2; have h3_2 := t₂.2.2.2
    dsimp only [map3] at heq
    have eq3 : Q - 1 - t₁.2.2.1 = Q - 1 - t₂.2.2.1 := (Prod.mk.inj (Prod.mk.inj heq).2).2
    have eq2 : t₁.2.2.1 - t₁.2.1.1 - 1 = t₂.2.2.1 - t₂.2.1.1 - 1 := (Prod.mk.inj (Prod.mk.inj heq).2).1
    have eq1 : t₁.2.1.1 - t₁.1.1 - 1 = t₂.2.1.1 - t₂.1.1 - 1 := (Prod.mk.inj heq).1
    rcases t₁ with ⟨a1, b1, c1⟩
    rcases t₂ with ⟨a2, b2, c2⟩
    dsimp only at *
    have hc : c1 = c2 := Fin.ext (by omega)
    have hb : b1 = b2 := Fin.ext (by omega)
    have ha : a1 = a2 := Fin.ext (by omega)
    rw [ha, hb, hc]
  have hsum_cube :
      (∑ t ∈ T_strict,
        Real.exp (-(u₁ * (((t.2.1.1 - t.1.1 - 1 : ℕ) : ℝ) + 1))) *
        Real.exp (-(u₂ * (((t.2.2.1 - t.2.1.1 - 1 : ℕ) : ℝ) + 1))) *
        Real.exp (-(u₃ * (((Q - 1 - t.2.2.1 : ℕ) : ℝ) + 1)))) ≤
      (1 / u₁) * (1 / u₂) * (1 / u₃) := by
    let g3 (p : ℕ × ℕ × ℕ) : ℝ :=
      Real.exp (-(u₁ * ((p.1 : ℝ) + 1))) *
      Real.exp (-(u₂ * ((p.2.1 : ℝ) + 1))) *
      Real.exp (-(u₃ * ((p.2.2 : ℝ) + 1)))
    have hinj_sum : (∑ t ∈ T_strict, g3 (map3 t)) =
        ∑ p ∈ T_strict.image map3, g3 p :=
      (Finset.sum_image (fun t₁ ht₁ t₂ ht₂ h => hmap3_inj t₁ ht₁ t₂ ht₂ h)).symm
    have hsub_cube : T_strict.image map3 ⊆
        Finset.range Q ×ˢ (Finset.range Q ×ˢ Finset.range Q) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨t, ht, rfl⟩
      exact hmap3_mem t ht
    have hle_full : (∑ p ∈ T_strict.image map3, g3 p) ≤
        ∑ p ∈ Finset.range Q ×ˢ (Finset.range Q ×ˢ Finset.range Q), g3 p :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_cube fun _ _ _ => by dsimp only [g3]; positivity
    have hfactor_cube :
        (∑ p ∈ Finset.range Q ×ˢ (Finset.range Q ×ˢ Finset.range Q), g3 p) =
          (∑ i ∈ Finset.range Q, Real.exp (-(u₁ * ((i : ℝ) + 1)))) *
          (∑ j ∈ Finset.range Q, Real.exp (-(u₂ * ((j : ℝ) + 1)))) *
          (∑ m ∈ Finset.range Q, Real.exp (-(u₃ * ((m : ℝ) + 1)))) := by
      dsimp only [g3]
      rw [Finset.sum_product]
      have hinner : ∀ i : ℕ,
          (∑ y ∈ Finset.range Q ×ˢ Finset.range Q,
            Real.exp (-(u₁ * ((i : ℝ) + 1))) *
            Real.exp (-(u₂ * ((y.1 : ℝ) + 1))) *
            Real.exp (-(u₃ * ((y.2 : ℝ) + 1)))) =
          Real.exp (-(u₁ * ((i : ℝ) + 1))) *
            ((∑ j ∈ Finset.range Q, Real.exp (-(u₂ * ((j : ℝ) + 1)))) *
             (∑ m ∈ Finset.range Q, Real.exp (-(u₃ * ((m : ℝ) + 1))))) := by
        intro i
        rw [Finset.sum_product]
        simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      simp_rw [hinner, ← Finset.sum_mul]
      ring
    have hs1 : (∑ i ∈ Finset.range Q, Real.exp (-(u₁ * ((i : ℝ) + 1)))) ≤ 1 / u₁ := by
      refine le_trans (sum_range_exp_neg_succ_le hu₁_pos Q) ?_
      exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-(u₁ * (Q : ℝ)))]) (le_of_lt hu₁_pos)
    have hs2 : (∑ j ∈ Finset.range Q, Real.exp (-(u₂ * ((j : ℝ) + 1)))) ≤ 1 / u₂ := by
      refine le_trans (sum_range_exp_neg_succ_le hu₂_pos Q) ?_
      exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-(u₂ * (Q : ℝ)))]) (le_of_lt hu₂_pos)
    have hs3 : (∑ m ∈ Finset.range Q, Real.exp (-(u₃ * ((m : ℝ) + 1)))) ≤ 1 / u₃ := by
      refine le_trans (sum_range_exp_neg_succ_le hu₃_pos Q) ?_
      exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-(u₃ * (Q : ℝ)))]) (le_of_lt hu₃_pos)
    calc
      (∑ t ∈ T_strict, g3 (map3 t)) ≤ _ := by rw [hinj_sum]; exact hle_full
      _ = _ := hfactor_cube
      _ ≤ (1 / u₁) * (1 / u₂) * (1 / u₃) := by
            have h12 := mul_le_mul hs1 hs2 (Finset.sum_nonneg fun _ _ => le_of_lt (Real.exp_pos _)) (by positivity)
            exact mul_le_mul h12 hs3 (Finset.sum_nonneg fun _ _ => le_of_lt (Real.exp_pos _)) (by positivity)
  have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h1mk_ge : (3 / 4 : ℝ) ≤ 1 - 1 / (k : ℝ) := by
    have : 1 / (k : ℝ) ≤ 1 / 4 := (one_div_le_one_div hk_r (by norm_num)).mpr hk4
    linarith
  have h1mk_inv_le : 1 / (1 - 1 / (k : ℝ)) ^ 2 ≤ 1 + 4 / (k : ℝ) := by
    have hpos : 0 < (1 - 1 / (k : ℝ)) ^ 2 := by positivity
    rw [div_le_iff₀ hpos]
    set p : ℝ := 1 / (k : ℝ)
    have hp0 : 0 ≤ p := by dsimp only [p]; positivity
    have hp4 : p ≤ 1 / 4 := (one_div_le_one_div hk_r (by norm_num)).mpr hk4
    have hid : (1 + 4 * p) * (1 - p) ^ 2 - 1 = p * ((2 - 7 * p) + 4 * p ^ 2) := by ring
    have h27 : 0 ≤ (2 - 7 * p) + 4 * p ^ 2 := add_nonneg (by linarith) (by positivity)
    have hprod_nn : 0 ≤ p * ((2 - 7 * p) + 4 * p ^ 2) := mul_nonneg hp0 h27
    have h4p : (1 + 4 / (k : ℝ)) * (1 - p) ^ 2 = (1 + 4 * p) * (1 - p) ^ 2 := by
      dsimp only [p]; ring
    rw [h4p]
    linarith
  have h2mc12_pos : 0 < 2 - c12 := by linarith
  have hD123_pos : 0 < D123 := by linarith
  calc
    unifProb (fun ω : PrioritySpace W k Q =>
        inIndepSet H ω v₁ ∧ inIndepSet H ω v₂ ∧ inIndepSet H ω v₃ ∧
          prio ω v₁ < prio ω v₂ ∧ prio ω v₂ < prio ω v₃)
        ≤ ∑ t ∈ T_strict, unifProb (E_t t) := hcov
    _ ≤ (1 / ((k : ℝ) * (Q : ℝ))) ^ 3 * (1 / (1 - 1 / (k : ℝ)) ^ 2) *
          ((1 / u₁) * (1 / u₂) * (1 / u₃)) := by
          refine le_trans (Finset.sum_le_sum hEt_le) ?_
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left hsum_cube (by positivity)
    _ = (1 / (Δ : ℝ) ^ 3) * ((1 / (1 - 1 / (k : ℝ)) ^ 2) * (1 / ((2 - c12) * D123))) := by
          dsimp only [u₁, u₂, u₃, γ]
          have hΔ_ne := ne_of_gt hΔ_r; have hk_ne := ne_of_gt hk_r; have hQ_ne := ne_of_gt hQ_r
          have h2_ne : 2 - c12 ≠ 0 := ne_of_gt h2mc12_pos
          have hD_ne : D123 ≠ 0 := ne_of_gt hD123_pos
          field_simp [hΔ_ne, hk_ne, hQ_ne, h2_ne, hD_ne]
    _ ≤ (1 / (Δ : ℝ) ^ 3) * ((1 + 4 / (k : ℝ)) * (1 / ((2 - c12) * D123))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h1mk_inv_le (by positivity)) (by positivity)
    _ ≤ (1 / (Δ : ℝ) ^ 3) * (1 / ((2 - c12) * D123) + 4 * γ / (Δ : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have h_prod_le1 : 1 / ((2 - c12) * D123) ≤ 1 := by
            rw [div_le_one (by positivity)]
            calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
              _ ≤ (2 - c12) * D123 := mul_le_mul (by linarith) hD123_ge1 zero_le_one (by linarith)
          have h4k : 4 / (k : ℝ) = 4 * γ / (Δ : ℝ) := by
            dsimp only [γ]; field_simp [ne_of_gt hΔ_r, ne_of_gt hk_r]
          rw [h4k, add_mul, one_mul]
          have := mul_le_of_le_one_right (show 0 ≤ 4 * γ / (Δ : ℝ) by positivity) h_prod_le1
          linarith

private lemma triple_priority_tie_prob_le {W : Type*} [Fintype W] [DecidableEq W]
    {Δ k Q : ℕ} (hΔ : 4 ≤ Δ) (hk : 4 ≤ k) (hQ : 1 ≤ Q)
    (u v w : W) (huv_ne : u ≠ v) (huw_ne : u ≠ w) (hvw_ne : v ≠ w) :
    unifProb (fun ω : PrioritySpace W k Q =>
      isAct ω u ∧ isAct ω v ∧ isAct ω w ∧
        (prio ω u = prio ω v ∨ prio ω u = prio ω w ∨ prio ω v = prio ω w)) ≤
      (1 / (Δ : ℝ) ^ 3) * (3 * ((Δ : ℝ) / (k : ℝ)) ^ 3 / (Q : ℝ)) := by
  have _ : Nonempty (PriorityCoord k Q) := nonempty_priorityCoord (by omega) (by omega)
  have hk_pos : 0 < k := by omega
  have hQ_pos : 0 < Q := by omega
  have hΔ_r : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  have hk_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hQ_r : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ_pos
  have hpair_tie : ∀ (x y z : W), x ≠ y → x ≠ z → y ≠ z →
      unifProb (fun ω : PrioritySpace W k Q =>
        isAct ω x ∧ isAct ω y ∧ isAct ω z ∧ prio ω x = prio ω y) ≤
      (1 / (k : ℝ) ^ 3) * (1 / (Q : ℝ)) := by
    intro x y z hxy hxz hyz
    let Ej (j : Fin Q) (ω : PrioritySpace W k Q) : Prop :=
      ω x = (⟨0, hk_pos⟩, j) ∧ ω y = (⟨0, hk_pos⟩, j) ∧ isAct ω z
    have hsub : unifProb (fun ω : PrioritySpace W k Q =>
        isAct ω x ∧ isAct ω y ∧ isAct ω z ∧ prio ω x = prio ω y) ≤
        ∑ j : Fin Q, unifProb (Ej j) := by
      refine le_trans (unifProb_mono (F := fun ω => ∃ j ∈ (Finset.univ : Finset (Fin Q)), Ej j ω) ?_)
        (unifProb_biUnion_le (Ω := fun _ : W => PriorityCoord k Q) Finset.univ Ej)
      rintro ω ⟨hx, hy, hz, hp⟩
      exact ⟨(ω x).2, Finset.mem_univ _, Prod.ext (Fin.ext hx) rfl,
        Prod.ext (Fin.ext hy) (Fin.ext hp.symm), hz⟩
    have heach : ∀ j : Fin Q,
        unifProb (fun ω : PrioritySpace W k Q =>
          ω x = (⟨0, hk_pos⟩, j) ∧ ω y = (⟨0, hk_pos⟩, j) ∧ isAct ω z) =
        (1 / ((k : ℝ) * (Q : ℝ))) * (1 / ((k : ℝ) * (Q : ℝ))) * (1 / (k : ℝ)) := by
      intro j
      let S3 : Finset W := {x, y, z}
      let P3 (a : W) (c : PriorityCoord k Q) : Prop :=
        if a = x then c = (⟨0, hk_pos⟩, j)
        else if a = y then c = (⟨0, hk_pos⟩, j)
        else c.1.1 = 0
      have hc : unifProb (fun ω : PrioritySpace W k Q =>
          ω x = (⟨0, hk_pos⟩, j) ∧ ω y = (⟨0, hk_pos⟩, j) ∧ isAct ω z) =
          unifProb (fun ω : PrioritySpace W k Q => ∀ a ∈ S3, P3 a (ω a)) := by
        apply unifProb_congr
        intro ω
        simp only [S3, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
        dsimp only [P3, isAct]
        rw [ite_eq_left rfl, ite_eq_right hxy.symm, ite_eq_left rfl,
          ite_eq_right hxz.symm, ite_eq_right hyz.symm]
      have hx_n : x ∉ ({y, z} : Finset W) := by simp [hxy, hxz]
      have hy_n : y ∉ ({z} : Finset W) := by simp [hyz]
      rw [hc, unifProb_forall_singleton S3 P3, Finset.prod_insert hx_n,
        Finset.prod_insert hy_n, Finset.prod_singleton]
      have h1 : unifProb (fun ω : PrioritySpace W k Q => P3 x (ω x)) = 1 / ((k : ℝ) * (Q : ℝ)) := by
        simpa [P3] using priorityCoord_eq_prob hk_pos hQ_pos x (⟨0, hk_pos⟩, j)
      have h2 : unifProb (fun ω : PrioritySpace W k Q => P3 y (ω y)) = 1 / ((k : ℝ) * (Q : ℝ)) := by
        have : unifProb (fun ω : PrioritySpace W k Q => P3 y (ω y)) =
            unifProb (fun ω : PrioritySpace W k Q => ω y = (⟨0, hk_pos⟩, j)) :=
          unifProb_congr fun ω => by simp [P3, hxy.symm]
        rw [this]; exact priorityCoord_eq_prob hk_pos hQ_pos y (⟨0, hk_pos⟩, j)
      have h3 : unifProb (fun ω : PrioritySpace W k Q => P3 z (ω z)) = 1 / (k : ℝ) := by
        have : unifProb (fun ω : PrioritySpace W k Q => P3 z (ω z)) =
            unifProb (fun ω : PrioritySpace W k Q => (ω z).1.1 = 0) :=
          unifProb_congr fun ω => by simp [P3, hxz.symm, hyz.symm]
        rw [this, unifProb_coord_pred_const (nonempty_priorityCoord hk_pos hQ_pos) z
          (fun c : PriorityCoord k Q => c.1.1 = 0)]
        have hfil : Finset.univ.filter (fun c : PriorityCoord k Q => c.1.1 = 0) =
            ({⟨0, hk_pos⟩} : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin Q)) := by
          ext ⟨a, b⟩; simp [Fin.ext_iff]; omega
        rw [hfil, Finset.card_product, Finset.card_singleton, Finset.card_univ,
          Fintype.card_fin, one_mul]
        simp only [PriorityCoord, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
        field_simp [ne_of_gt hk_r, ne_of_gt hQ_r]
      rw [h1, h2, h3]; ring
    refine le_trans hsub ?_
    dsimp only [Ej]
    simp_rw [heach]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    apply le_of_eq
    field_simp [ne_of_gt hk_r, ne_of_gt hQ_r]
  have ht1 := hpair_tie u v w huv_ne huw_ne hvw_ne
  have ht2 := hpair_tie u w v huw_ne huv_ne hvw_ne.symm
  have ht3 := hpair_tie v w u hvw_ne huv_ne.symm huw_ne.symm
  calc
    unifProb (fun ω : PrioritySpace W k Q =>
        isAct ω u ∧ isAct ω v ∧ isAct ω w ∧
          (prio ω u = prio ω v ∨ prio ω u = prio ω w ∨ prio ω v = prio ω w))
        ≤ unifProb (fun ω => isAct ω u ∧ isAct ω v ∧ isAct ω w ∧ prio ω u = prio ω v) +
          (unifProb (fun ω => isAct ω u ∧ isAct ω w ∧ isAct ω v ∧ prio ω u = prio ω w) +
           unifProb (fun ω => isAct ω v ∧ isAct ω w ∧ isAct ω u ∧ prio ω v = prio ω w)) := by
          refine le_trans (unifProb_mono (F := fun ω =>
            (isAct ω u ∧ isAct ω v ∧ isAct ω w ∧ prio ω u = prio ω v) ∨
            ((isAct ω u ∧ isAct ω w ∧ isAct ω v ∧ prio ω u = prio ω w) ∨
             (isAct ω v ∧ isAct ω w ∧ isAct ω u ∧ prio ω v = prio ω w))) ?_)
            (le_trans (unifProb_or_le _ _) (add_le_add_right (unifProb_or_le _ _) _))
          rintro ω ⟨h1, h2, h3, h4 | h5 | h6⟩
          · exact Or.inl ⟨h1, h2, h3, h4⟩
          · exact Or.inr (Or.inl ⟨h1, h3, h2, h5⟩)
          · exact Or.inr (Or.inr ⟨h2, h3, h1, h6⟩)
    _ ≤ 3 * ((1 / (k : ℝ) ^ 3) * (1 / (Q : ℝ))) := by linarith
    _ = (1 / (Δ : ℝ) ^ 3) * (3 * ((Δ : ℝ) / (k : ℝ)) ^ 3 / (Q : ℝ)) := by
          field_simp [ne_of_gt hΔ_r, ne_of_gt hk_r, ne_of_gt hQ_r]

private lemma card_inter_three_neighbors_perm {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (Nr : Finset W) (u v w a b c : W)
    (hset : ({a, b, c} : Finset W) = {u, v, w}) :
    (Nr ∩ (H.neighborFinset a ∩ H.neighborFinset b ∩ H.neighborFinset c)).card =
      (Nr ∩ (H.neighborFinset u ∩ H.neighborFinset v ∩ H.neighborFinset w)).card := by
  apply congrArg Finset.card
  ext q
  simp only [Finset.mem_inter, H.mem_neighborFinset]
  have hmem : ∀ x, x ∈ ({a, b, c} : Finset W) ↔ x ∈ ({u, v, w} : Finset W) := fun x => by rw [hset]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  have ha := (hmem a).mp (Or.inl rfl)
  have hb := (hmem b).mp (Or.inr (Or.inl rfl))
  have hc := (hmem c).mp (Or.inr (Or.inr rfl))
  have hu := (hmem u).mpr (Or.inl rfl)
  have hv := (hmem v).mpr (Or.inr (Or.inl rfl))
  have hw := (hmem w).mpr (Or.inr (Or.inr rfl))
  constructor
  · rintro ⟨hq, ⟨hqa, hqb⟩, hqc⟩
    refine ⟨hq, ⟨?_, ?_⟩, ?_⟩
    · rcases hu with rfl | rfl | rfl <;> assumption
    · rcases hv with rfl | rfl | rfl <;> assumption
    · rcases hw with rfl | rfl | rfl <;> assumption
  · rintro ⟨hq, ⟨hqu, hqv⟩, hqw⟩
    refine ⟨hq, ⟨?_, ?_⟩, ?_⟩
    · rcases ha with rfl | rfl | rfl <;> assumption
    · rcases hb with rfl | rfl | rfl <;> assumption
    · rcases hc with rfl | rfl | rfl <;> assumption

private lemma triple_indep_le_tie_add_six_perms {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) {k Q : ℕ} (u v w : W) :
    unifProb (fun ω : PrioritySpace W k Q =>
      inIndepSet H ω u ∧ inIndepSet H ω v ∧ inIndepSet H ω w) ≤
    unifProb (fun ω : PrioritySpace W k Q => isAct ω u ∧ isAct ω v ∧ isAct ω w ∧
      (prio ω u = prio ω v ∨ prio ω u = prio ω w ∨ prio ω v = prio ω w)) +
    unifProb (fun ω : PrioritySpace W k Q => inIndepSet H ω u ∧ inIndepSet H ω v ∧ inIndepSet H ω w ∧
      prio ω u < prio ω v ∧ prio ω v < prio ω w) +
    unifProb (fun ω : PrioritySpace W k Q => inIndepSet H ω v ∧ inIndepSet H ω u ∧ inIndepSet H ω w ∧
      prio ω v < prio ω u ∧ prio ω u < prio ω w) +
    unifProb (fun ω : PrioritySpace W k Q => inIndepSet H ω u ∧ inIndepSet H ω w ∧ inIndepSet H ω v ∧
      prio ω u < prio ω w ∧ prio ω w < prio ω v) +
    unifProb (fun ω : PrioritySpace W k Q => inIndepSet H ω w ∧ inIndepSet H ω u ∧ inIndepSet H ω v ∧
      prio ω w < prio ω u ∧ prio ω u < prio ω v) +
    unifProb (fun ω : PrioritySpace W k Q => inIndepSet H ω v ∧ inIndepSet H ω w ∧ inIndepSet H ω u ∧
      prio ω v < prio ω w ∧ prio ω w < prio ω u) +
    unifProb (fun ω : PrioritySpace W k Q => inIndepSet H ω w ∧ inIndepSet H ω v ∧ inIndepSet H ω u ∧
      prio ω w < prio ω v ∧ prio ω v < prio ω u) := by
  let G0 := fun ω : PrioritySpace W k Q => isAct ω u ∧ isAct ω v ∧ isAct ω w ∧
    (prio ω u = prio ω v ∨ prio ω u = prio ω w ∨ prio ω v = prio ω w)
  let G1 := fun ω : PrioritySpace W k Q => inIndepSet H ω u ∧ inIndepSet H ω v ∧ inIndepSet H ω w ∧
    prio ω u < prio ω v ∧ prio ω v < prio ω w
  let G2 := fun ω : PrioritySpace W k Q => inIndepSet H ω v ∧ inIndepSet H ω u ∧ inIndepSet H ω w ∧
    prio ω v < prio ω u ∧ prio ω u < prio ω w
  let G3 := fun ω : PrioritySpace W k Q => inIndepSet H ω u ∧ inIndepSet H ω w ∧ inIndepSet H ω v ∧
    prio ω u < prio ω w ∧ prio ω w < prio ω v
  let G4 := fun ω : PrioritySpace W k Q => inIndepSet H ω w ∧ inIndepSet H ω u ∧ inIndepSet H ω v ∧
    prio ω w < prio ω u ∧ prio ω u < prio ω v
  let G5 := fun ω : PrioritySpace W k Q => inIndepSet H ω v ∧ inIndepSet H ω w ∧ inIndepSet H ω u ∧
    prio ω v < prio ω w ∧ prio ω w < prio ω u
  let G6 := fun ω : PrioritySpace W k Q => inIndepSet H ω w ∧ inIndepSet H ω v ∧ inIndepSet H ω u ∧
    prio ω w < prio ω v ∧ prio ω v < prio ω u
  have hcov7 : ∀ ω, (inIndepSet H ω u ∧ inIndepSet H ω v ∧ inIndepSet H ω w) →
      G0 ω ∨ G1 ω ∨ G2 ω ∨ G3 ω ∨ G4 ω ∨ G5 ω ∨ G6 ω := by
    rintro ω ⟨hIu, hIv, hIw⟩
    by_cases htie : prio ω u = prio ω v ∨ prio ω u = prio ω w ∨ prio ω v = prio ω w
    · exact Or.inl ⟨hIu.1, hIv.1, hIw.1, htie⟩
    · right
      push Not at htie
      rcases htie with ⟨hne12, hne13, hne23⟩
      rcases lt_or_gt_of_ne hne12 with h12 | h21 <;>
      rcases lt_or_gt_of_ne hne13 with h13 | h31 <;>
      rcases lt_or_gt_of_ne hne23 with h23 | h32
      · exact Or.inl ⟨hIu, hIv, hIw, h12, h23⟩
      · exact Or.inr (Or.inr (Or.inl ⟨hIu, hIw, hIv, h13, h32⟩))
      · omega
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hIw, hIu, hIv, h31, h12⟩)))
      · exact Or.inr (Or.inl ⟨hIv, hIu, hIw, h21, h13⟩)
      · omega
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hIv, hIw, hIu, h23, h31⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hIw, hIv, hIu, h32, h21⟩))))
  have u1 := unifProb_or_le G0 (fun ω => G1 ω ∨ G2 ω ∨ G3 ω ∨ G4 ω ∨ G5 ω ∨ G6 ω)
  have u2 := unifProb_or_le G1 (fun ω => G2 ω ∨ G3 ω ∨ G4 ω ∨ G5 ω ∨ G6 ω)
  have u3 := unifProb_or_le G2 (fun ω => G3 ω ∨ G4 ω ∨ G5 ω ∨ G6 ω)
  have u4 := unifProb_or_le G3 (fun ω => G4 ω ∨ G5 ω ∨ G6 ω)
  have u5 := unifProb_or_le G4 (fun ω => G5 ω ∨ G6 ω)
  have u6 := unifProb_or_le G5 G6
  have u0 := unifProb_mono hcov7
  have s56 := add_le_add (le_refl (unifProb G4)) u6
  have s46 := le_trans u5 s56
  have s36 := le_trans u4 (add_le_add (le_refl (unifProb G3)) s46)
  have s26 := le_trans u3 (add_le_add (le_refl (unifProb G2)) s36)
  have s16 := le_trans u2 (add_le_add (le_refl (unifProb G1)) s26)
  have s06 := le_trans u1 (add_le_add (le_refl (unifProb G0)) s16)
  refine le_trans u0 (le_trans s06 (le_of_eq ?_))
  dsimp only [G0, G1, G2, G3, G4, G5, G6]
  ring

/-- Triple retention probability upper bound (corrected HJK Claim 2.5):
for pairwise distinct, pairwise non-adjacent `u, v, w ∈ N_H(r)` in a `Δ`-regular graph `H`
satisfying `NoOutsideCommonNeighbor H r`, with `Δ ≥ 4`, `k ≥ 4`, `Q ≥ 1`, and internal densities
`c_uv, c_uw, c_vw, c_uvw` (`D_int = 3 - c_uv - c_uw - c_vw + c_uvw ≥ 1`),
`ℙ(u ∈ I ∧ v ∈ I ∧ w ∈ I) ≤ (1 / Δ³) * ((2 / D_int) * (1/(2 - c_uv) + 1/(2 - c_uw) + 1/(2 - c_vw)) + 24 * γ / Δ + 3 * γ³ / Q)`. -/
theorem triple_inIndepSet_prob_le {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {Δ k Q : ℕ}
    (hΔ : 4 ≤ Δ) (hk : 4 ≤ k) (hQ : 1 ≤ Q)
    (r u v w : W) (hreg : H.IsRegularOfDegree Δ) (hno : NoOutsideCommonNeighbor H r)
    (hu_Nr : u ∈ H.neighborFinset r) (hv_Nr : v ∈ H.neighborFinset r)
    (hw_Nr : w ∈ H.neighborFinset r)
    (huv_ne : u ≠ v) (huw_ne : u ≠ w) (hvw_ne : v ≠ w)
    (huv_nadj : ¬ H.Adj u v) (huw_nadj : ¬ H.Adj u w) (hvw_nadj : ¬ H.Adj v w) :
    let γ : ℝ := (Δ : ℝ) / (k : ℝ)
    let Nr := H.neighborFinset r
    let c_uv : ℝ := (((Nr ∩ (H.neighborFinset u ∩ H.neighborFinset v)).card : ℕ) : ℝ) / (Δ : ℝ)
    let c_uw : ℝ := (((Nr ∩ (H.neighborFinset u ∩ H.neighborFinset w)).card : ℕ) : ℝ) / (Δ : ℝ)
    let c_vw : ℝ := (((Nr ∩ (H.neighborFinset v ∩ H.neighborFinset w)).card : ℕ) : ℝ) / (Δ : ℝ)
    let c_uvw : ℝ :=
      (((Nr ∩ (H.neighborFinset u ∩ H.neighborFinset v ∩ H.neighborFinset w)).card : ℕ) : ℝ) / (Δ : ℝ)
    let D_int : ℝ := 3 - c_uv - c_uw - c_vw + c_uvw
    unifProb (fun ω : PrioritySpace W k Q =>
      inIndepSet H ω u ∧ inIndepSet H ω v ∧ inIndepSet H ω w) ≤
      (1 / (Δ : ℝ) ^ 3) *
        ((2 / D_int) * (1 / (2 - c_uv) + 1 / (2 - c_uw) + 1 / (2 - c_vw)) +
          24 * γ / (Δ : ℝ) + 3 * γ ^ 3 / (Q : ℝ)) := by
  intro γ Nr c_uv c_uw c_vw c_uvw D_int
  have hγ_def : (Δ : ℝ) / (k : ℝ) = γ := rfl
  have htie_prob :
      unifProb (fun ω : PrioritySpace W k Q =>
        isAct ω u ∧ isAct ω v ∧ isAct ω w ∧
          (prio ω u = prio ω v ∨ prio ω u = prio ω w ∨ prio ω v = prio ω w)) ≤
      (1 / (Δ : ℝ) ^ 3) * (3 * γ ^ 3 / (Q : ℝ)) := by
    have h0 := triple_priority_tie_prob_le (k := k) (Q := Q) hΔ hk hQ u v w huv_ne huw_ne hvw_ne
    rwa [hγ_def] at h0
  have h123 := (ordered_triple_inIndepSet_prob_le (k := k) (Q := Q) H hΔ hk hQ r u v w hreg hno
    hu_Nr hv_Nr hw_Nr huv_ne huw_ne hvw_ne huv_nadj huw_nadj hvw_nadj).2.2
  have h213 := (ordered_triple_inIndepSet_prob_le (k := k) (Q := Q) H hΔ hk hQ r v u w hreg hno
    hv_Nr hu_Nr hw_Nr huv_ne.symm hvw_ne huw_ne
    (fun h => huv_nadj (H.adj_symm h)) hvw_nadj huw_nadj).2.2
  have h132 := (ordered_triple_inIndepSet_prob_le (k := k) (Q := Q) H hΔ hk hQ r u w v hreg hno
    hu_Nr hw_Nr hv_Nr huw_ne huv_ne hvw_ne.symm huw_nadj huv_nadj
    (fun h => hvw_nadj (H.adj_symm h))).2.2
  have h312 := (ordered_triple_inIndepSet_prob_le (k := k) (Q := Q) H hΔ hk hQ r w u v hreg hno
    hw_Nr hu_Nr hv_Nr huw_ne.symm hvw_ne.symm huv_ne
    (fun h => huw_nadj (H.adj_symm h)) (fun h => hvw_nadj (H.adj_symm h)) huv_nadj).2.2
  have h231 := (ordered_triple_inIndepSet_prob_le (k := k) (Q := Q) H hΔ hk hQ r v w u hreg hno
    hv_Nr hw_Nr hu_Nr hvw_ne huv_ne.symm huw_ne.symm hvw_nadj
    (fun h => huv_nadj (H.adj_symm h)) (fun h => huw_nadj (H.adj_symm h))).2.2
  have h321 := (ordered_triple_inIndepSet_prob_le (k := k) (Q := Q) H hΔ hk hQ r w v u hreg hno
    hw_Nr hv_Nr hu_Nr hvw_ne.symm huw_ne.symm huv_ne.symm
    (fun h => hvw_nadj (H.adj_symm h)) (fun h => huw_nadj (H.adj_symm h))
    (fun h => huv_nadj (H.adj_symm h))).2.2
  have hNr_def : H.neighborFinset r = Nr := rfl
  have hc_uv_def : (((Nr ∩ (H.neighborFinset u ∩ H.neighborFinset v)).card : ℕ) : ℝ) / (Δ : ℝ) = c_uv := rfl
  have hc_uw_def : (((Nr ∩ (H.neighborFinset u ∩ H.neighborFinset w)).card : ℕ) : ℝ) / (Δ : ℝ) = c_uw := rfl
  have hc_vw_def : (((Nr ∩ (H.neighborFinset v ∩ H.neighborFinset w)).card : ℕ) : ℝ) / (Δ : ℝ) = c_vw := rfl
  have hc_uvw_def :
      (((Nr ∩ (H.neighborFinset u ∩ H.neighborFinset v ∩ H.neighborFinset w)).card : ℕ) : ℝ) / (Δ : ℝ) =
        c_uvw := rfl
  have hc_vu : (((Nr ∩ (H.neighborFinset v ∩ H.neighborFinset u)).card : ℕ) : ℝ) / (Δ : ℝ) = c_uv := by
    rw [Finset.inter_comm (H.neighborFinset v) (H.neighborFinset u), hc_uv_def]
  have hc_wu : (((Nr ∩ (H.neighborFinset w ∩ H.neighborFinset u)).card : ℕ) : ℝ) / (Δ : ℝ) = c_uw := by
    rw [Finset.inter_comm (H.neighborFinset w) (H.neighborFinset u), hc_uw_def]
  have hc_wv : (((Nr ∩ (H.neighborFinset w ∩ H.neighborFinset v)).card : ℕ) : ℝ) / (Δ : ℝ) = c_vw := by
    rw [Finset.inter_comm (H.neighborFinset w) (H.neighborFinset v), hc_vw_def]
  have s213 : ({v, u, w} : Finset W) = {u, v, w} := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have s132 : ({u, w, v} : Finset W) = {u, v, w} := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have s312 : ({w, u, v} : Finset W) = {u, v, w} := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have s231 : ({v, w, u} : Finset W) = {u, v, w} := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have s321 : ({w, v, u} : Finset W) = {u, v, w} := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have c3_213 : (((Nr ∩ (H.neighborFinset v ∩ H.neighborFinset u ∩ H.neighborFinset w)).card : ℕ) : ℝ) / (Δ : ℝ) = c_uvw := by
    rw [card_inter_three_neighbors_perm H Nr u v w v u w s213, hc_uvw_def]
  have c3_132 : (((Nr ∩ (H.neighborFinset u ∩ H.neighborFinset w ∩ H.neighborFinset v)).card : ℕ) : ℝ) / (Δ : ℝ) = c_uvw := by
    rw [card_inter_three_neighbors_perm H Nr u v w u w v s132, hc_uvw_def]
  have c3_312 : (((Nr ∩ (H.neighborFinset w ∩ H.neighborFinset u ∩ H.neighborFinset v)).card : ℕ) : ℝ) / (Δ : ℝ) = c_uvw := by
    rw [card_inter_three_neighbors_perm H Nr u v w w u v s312, hc_uvw_def]
  have c3_231 : (((Nr ∩ (H.neighborFinset v ∩ H.neighborFinset w ∩ H.neighborFinset u)).card : ℕ) : ℝ) / (Δ : ℝ) = c_uvw := by
    rw [card_inter_three_neighbors_perm H Nr u v w v w u s231, hc_uvw_def]
  have c3_321 : (((Nr ∩ (H.neighborFinset w ∩ H.neighborFinset v ∩ H.neighborFinset u)).card : ℕ) : ℝ) / (Δ : ℝ) = c_uvw := by
    rw [card_inter_three_neighbors_perm H Nr u v w w v u s321, hc_uvw_def]
  rw [hNr_def, hγ_def, hc_uv_def, hc_uw_def, hc_vw_def, hc_uvw_def] at h123
  rw [hNr_def, hγ_def, hc_vu, hc_vw_def, hc_uw_def, c3_213] at h213
  rw [hNr_def, hγ_def, hc_uw_def, hc_uv_def, hc_wv, c3_132] at h132
  rw [hNr_def, hγ_def, hc_wu, hc_wv, hc_uv_def, c3_312] at h312
  rw [hNr_def, hγ_def, hc_vw_def, hc_vu, hc_wu, c3_231] at h231
  rw [hNr_def, hγ_def, hc_wv, hc_wu, hc_vu, c3_321] at h321
  have hD_123 : 3 - c_uv - c_uw - c_vw + c_uvw = D_int := rfl
  have hD_213 : 3 - c_uv - c_vw - c_uw + c_uvw = D_int := by unfold D_int; ring
  have hD_132 : 3 - c_uw - c_uv - c_vw + c_uvw = D_int := by unfold D_int; ring
  have hD_312 : 3 - c_uw - c_vw - c_uv + c_uvw = D_int := by unfold D_int; ring
  have hD_231 : 3 - c_vw - c_uv - c_uw + c_uvw = D_int := by unfold D_int; ring
  have hD_321 : 3 - c_vw - c_uw - c_uv + c_uvw = D_int := by unfold D_int; ring
  rw [hD_123] at h123
  rw [hD_213] at h213
  rw [hD_132] at h132
  rw [hD_312] at h312
  rw [hD_231] at h231
  rw [hD_321] at h321
  have hsum_alg :
      (1 / (Δ : ℝ) ^ 3) * (3 * γ ^ 3 / (Q : ℝ)) +
      (1 / (Δ : ℝ) ^ 3) * (1 / ((2 - c_uv) * D_int) + 4 * γ / (Δ : ℝ)) +
      (1 / (Δ : ℝ) ^ 3) * (1 / ((2 - c_uv) * D_int) + 4 * γ / (Δ : ℝ)) +
      (1 / (Δ : ℝ) ^ 3) * (1 / ((2 - c_uw) * D_int) + 4 * γ / (Δ : ℝ)) +
      (1 / (Δ : ℝ) ^ 3) * (1 / ((2 - c_uw) * D_int) + 4 * γ / (Δ : ℝ)) +
      (1 / (Δ : ℝ) ^ 3) * (1 / ((2 - c_vw) * D_int) + 4 * γ / (Δ : ℝ)) +
      (1 / (Δ : ℝ) ^ 3) * (1 / ((2 - c_vw) * D_int) + 4 * γ / (Δ : ℝ)) =
      (1 / (Δ : ℝ) ^ 3) *
        ((2 / D_int) * (1 / (2 - c_uv) + 1 / (2 - c_uw) + 1 / (2 - c_vw)) +
          24 * γ / (Δ : ℝ) + 3 * γ ^ 3 / (Q : ℝ)) := by
    simp only [div_eq_mul_inv, mul_inv]
    ring
  refine le_trans (triple_indep_le_tie_add_six_perms H u v w) ?_
  rw [← hsum_alg]
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    htie_prob h123) h213) h132) h312) h231) h321
end FiniteMomentBounds

section Delta8AndPrioSavingTheorem

private lemma engel_three_two_sub_ge {l1 l2 l3 S : ℝ}
    (hl1 : l1 ≤ 1) (hl2 : l2 ≤ 1) (hl3 : l3 ≤ 1)
    (hS : l1 + l2 + l3 = S) (h6mS : 0 < 6 - S) :
    3 * S / (6 - S) ≤ l1 / (2 - l1) + l2 / (2 - l2) + l3 / (2 - l3) := by
  have a1_pos : 0 < 2 - l1 := by linarith
  have a2_pos : 0 < 2 - l2 := by linarith
  have a3_pos : 0 < 2 - l3 := by linarith
  have hcs9 : 9 ≤ ((2 - l1) + (2 - l2) + (2 - l3)) *
      (1 / (2 - l1) + 1 / (2 - l2) + 1 / (2 - l3)) := by
    have hid : ((2 - l1) + (2 - l2) + (2 - l3)) *
        (1 / (2 - l1) + 1 / (2 - l2) + 1 / (2 - l3)) - 9 =
        (l1 - l2) ^ 2 / ((2 - l1) * (2 - l2)) +
        (l1 - l3) ^ 2 / ((2 - l1) * (2 - l3)) +
        (l2 - l3) ^ 2 / ((2 - l2) * (2 - l3)) := by
      field_simp [ne_of_gt a1_pos, ne_of_gt a2_pos, ne_of_gt a3_pos]
      ring
    have : 0 ≤ (l1 - l2) ^ 2 / ((2 - l1) * (2 - l2)) +
        (l1 - l3) ^ 2 / ((2 - l1) * (2 - l3)) +
        (l2 - l3) ^ 2 / ((2 - l2) * (2 - l3)) := by positivity
    linarith
  have hsum_a : (2 - l1) + (2 - l2) + (2 - l3) = 6 - S := by linarith
  rw [hsum_a] at hcs9
  have hsum_inv : 9 / (6 - S) ≤ 1 / (2 - l1) + 1 / (2 - l2) + 1 / (2 - l3) :=
    (div_le_iff₀ h6mS).mpr (by linarith)
  have hW_rel : l1 / (2 - l1) + l2 / (2 - l2) + l3 / (2 - l3) =
      2 * (1 / (2 - l1) + 1 / (2 - l2) + 1 / (2 - l3)) - 3 := by
    field_simp [ne_of_gt a1_pos, ne_of_gt a2_pos, ne_of_gt a3_pos]
    ring
  have h3S : 2 * (9 / (6 - S)) - 3 = 3 * S / (6 - S) := by
    field_simp [ne_of_gt h6mS]; ring
  linarith

private lemma delta8_reduced_tzq_le {T Z q W D : ℝ}
    (hT_pos : 0 < T) (hZ_nn : 0 ≤ Z) (hq_nn : 0 ≤ q)
    (hTZq : T + Z + q = 1) (hD_eq : D = 3 * T + 2 * Z + q)
    (hW_ge : 3 * (Z + 3 * q) / (6 - (Z + 3 * q)) ≤ W) :
    (W + Z + 2 * q) / D ≤ W * ((2 + 29 * T - 4 * T ^ 2) / (27 * T)) := by
  have hD_pos : 0 < D := by rw [hD_eq]; positivity
  set S : ℝ := Z + 3 * q
  have hcoeff_W_nn : 1 / D ≤ (2 + 29 * T - 4 * T ^ 2) / (27 * T) := by
    rw [div_le_div_iff₀ hD_pos (by positivity)]
    have h2 : 2 = 2 * (T + Z + q) ^ 2 := by rw [hTZq]; norm_num
    have h29 : 29 * T = 29 * T * (T + Z + q) := by rw [hTZq]; ring
    have hnum_id :
        (2 * (T + Z + q) ^ 2 + 29 * T * (T + Z + q) - 4 * T ^ 2) * (3 * T + 2 * Z + q) -
          1 * (27 * T) * (T + Z + q) ^ 2 =
        54 * T ^ 3 + 99 * T ^ 2 * Z + 72 * T ^ 2 * q + 45 * T * Z ^ 2 + 57 * T * Z * q +
          12 * T * q ^ 2 + 4 * Z ^ 3 + 10 * Z ^ 2 * q + 8 * Z * q ^ 2 + 2 * q ^ 3 := by ring
    have h1_one : 1 * (27 * T) = 1 * (27 * T) * (T + Z + q) ^ 2 := by rw [hTZq]; ring
    rw [hD_eq, h1_one]
    have hlhs_rw : (2 + 29 * T - 4 * T ^ 2) * (3 * T + 2 * Z + q) =
        (2 * (T + Z + q) ^ 2 + 29 * T * (T + Z + q) - 4 * T ^ 2) * (3 * T + 2 * Z + q) := by
      rw [← h2, ← h29]
    rw [hlhs_rw]
    have hnn : 0 ≤ 54 * T ^ 3 + 99 * T ^ 2 * Z + 72 * T ^ 2 * q + 45 * T * Z ^ 2 +
        57 * T * Z * q + 12 * T * q ^ 2 + 4 * Z ^ 3 + 10 * Z ^ 2 * q + 8 * Z * q ^ 2 +
        2 * q ^ 3 := by positivity
    linarith
  have hstep_W :
      W * ((2 + 29 * T - 4 * T ^ 2) / (27 * T)) - (W + Z + 2 * q) / D ≥
        (3 * S / (6 - S)) * ((2 + 29 * T - 4 * T ^ 2) / (27 * T)) -
          ((3 * S / (6 - S)) + Z + 2 * q) / D := by
    have hdiff :
        (W * ((2 + 29 * T - 4 * T ^ 2) / (27 * T)) - (W + Z + 2 * q) / D) -
          ((3 * S / (6 - S)) * ((2 + 29 * T - 4 * T ^ 2) / (27 * T)) -
            ((3 * S / (6 - S)) + Z + 2 * q) / D) =
        (W - 3 * S / (6 - S)) * ((2 + 29 * T - 4 * T ^ 2) / (27 * T) - 1 / D) := by
      field_simp [ne_of_gt hD_pos]; ring
    have : 0 ≤ (W - 3 * S / (6 - S)) * ((2 + 29 * T - 4 * T ^ 2) / (27 * T) - 1 / D) :=
      mul_nonneg (sub_nonneg.mpr hW_ge) (sub_nonneg.mpr hcoeff_W_nn)
    linarith
  suffices h0 : 0 ≤ (3 * S / (6 - S)) * ((2 + 29 * T - 4 * T ^ 2) / (27 * T)) -
      ((3 * S / (6 - S)) + Z + 2 * q) / D by linarith
  have h6_eq : 6 - S = 6 * T + 5 * Z + 3 * q := by
    have : 6 = 6 * (T + Z + q) := by rw [hTZq]; ring
    dsimp only [S]; linarith
  have h2_eq : 2 + 29 * T - 4 * T ^ 2 =
      (2 * (T + Z + q) ^ 2 + 29 * T * (T + Z + q) - 4 * T ^ 2) / (T + Z + q) := by
    rw [hTZq]; ring
  rw [h6_eq, hD_eq, h2_eq]
  dsimp only [S]
  have hden1 : 6 * T + 5 * Z + 3 * q ≠ 0 := by positivity
  have hden2 : T + Z + q ≠ 0 := by positivity
  have hden3 : 27 * T ≠ 0 := by positivity
  have hden4 : 3 * T + 2 * Z + q ≠ 0 := by positivity
  have hclear :
      (3 * (Z + 3 * q) / (6 * T + 5 * Z + 3 * q)) *
        (((2 * (T + Z + q) ^ 2 + 29 * T * (T + Z + q) - 4 * T ^ 2) / (T + Z + q)) / (27 * T)) -
        ((3 * (Z + 3 * q) / (6 * T + 5 * Z + 3 * q)) + Z + 2 * q) / (3 * T + 2 * Z + q) =
      (3 * (54 * T ^ 3 * q + 90 * T ^ 2 * Z * q + 30 * T * Z ^ 2 * q + 12 * T * Z * q ^ 2 +
        4 * Z ^ 4 + 22 * Z ^ 3 * q + 38 * Z ^ 2 * q ^ 2 + 26 * Z * q ^ 3 +
        6 * q ^ 2 * (2 * T - q) ^ 2 + 30 * T ^ 2 * q ^ 2 + 6 * T * q ^ 3)) /
      (27 * T * (T + Z + q) * (6 * T + 5 * Z + 3 * q) * (3 * T + 2 * Z + q)) := by
    have h3S_one : 3 * (Z + 3 * q) = 3 * (Z + 3 * q) * (T + Z + q) := by rw [hTZq]; ring
    have hsecond : (3 * (Z + 3 * q) / (6 * T + 5 * Z + 3 * q)) + Z + 2 * q =
        (3 * (Z + 3 * q) * (T + Z + q) + (Z + 2 * q) * (6 * T + 5 * Z + 3 * q)) /
          (6 * T + 5 * Z + 3 * q) := by
      rw [← h3S_one]
      field_simp [hden1]
      ring
    have hD_all : 27 * T * (T + Z + q) * (6 * T + 5 * Z + 3 * q) * (3 * T + 2 * Z + q) ≠ 0 := by
      positivity
    rw [eq_div_iff hD_all]
    have ht1 :
        (3 * (Z + 3 * q) / (6 * T + 5 * Z + 3 * q)) *
          (((2 * (T + Z + q) ^ 2 + 29 * T * (T + Z + q) - 4 * T ^ 2) / (T + Z + q)) / (27 * T)) *
          (27 * T * (T + Z + q) * (6 * T + 5 * Z + 3 * q) * (3 * T + 2 * Z + q)) =
        3 * (Z + 3 * q) * (2 * (T + Z + q) ^ 2 + 29 * T * (T + Z + q) - 4 * T ^ 2) *
          (3 * T + 2 * Z + q) := by
      field_simp [hden1, hden2, hden3]
    have ht2 :
        ((3 * (Z + 3 * q) / (6 * T + 5 * Z + 3 * q)) + Z + 2 * q) / (3 * T + 2 * Z + q) *
          (27 * T * (T + Z + q) * (6 * T + 5 * Z + 3 * q) * (3 * T + 2 * Z + q)) =
        (3 * (Z + 3 * q) * (T + Z + q) + (Z + 2 * q) * (6 * T + 5 * Z + 3 * q)) *
          (27 * T * (T + Z + q)) := by
      rw [hsecond]
      field_simp [hden1, hden4]
    rw [sub_mul, ht1, ht2]
    ring
  rw [hclear]
  positivity

/-- **Universal `Δ₈` Triple-to-Pair Separation Inequality**:
For any 8 non-negative reals `(p000, p001, p010, p011, p100, p101, p110, p111)` summing to `1`
with `p000 > 0`, letting `ℓ₁ = p110 + p111`, `ℓ₂ = p101 + p111`, `ℓ₃ = p011 + p111`,
`t₁ = p000 + p001`, `t₂ = p000 + p010`, `t₃ = p000 + p100`, `wᵢ = ℓᵢ / (2 - ℓᵢ)`, and
`D = 3 - ℓ₁ - ℓ₂ - ℓ₃ + p111`, we have:
`(2 / D) * (1 / (2 - ℓ₁) + 1 / (2 - ℓ₂) + 1 / (2 - ℓ₃)) - 1 ≤ ∑ᵢ wᵢ * (2 + 29 * tᵢ - 4 * tᵢ²) / (27 * tᵢ)`. -/
theorem delta8_triple_to_pair_le
    {p000 p001 p010 p011 p100 p101 p110 p111 : ℝ}
    (h000 : 0 < p000) (h001 : 0 ≤ p001) (h010 : 0 ≤ p010) (h011 : 0 ≤ p011)
    (h100 : 0 ≤ p100) (h101 : 0 ≤ p101) (h110 : 0 ≤ p110) (h111 : 0 ≤ p111)
    (hsum1 : p000 + p001 + p010 + p011 + p100 + p101 + p110 + p111 = 1) :
    let l1 := p110 + p111
    let l2 := p101 + p111
    let l3 := p011 + p111
    let t1 := p000 + p001
    let t2 := p000 + p010
    let t3 := p000 + p100
    let w1 := l1 / (2 - l1)
    let w2 := l2 / (2 - l2)
    let w3 := l3 / (2 - l3)
    let D := 3 - l1 - l2 - l3 + p111
    (2 / D) * (1 / (2 - l1) + 1 / (2 - l2) + 1 / (2 - l3)) - 1 ≤
      w1 * (2 + 29 * t1 - 4 * t1 ^ 2) / (27 * t1) +
      w2 * (2 + 29 * t2 - 4 * t2 ^ 2) / (27 * t2) +
      w3 * (2 + 29 * t3 - 4 * t3 ^ 2) / (27 * t3) := by
  intro l1 l2 l3 t1 t2 t3 w1 w2 w3 D
  set T : ℝ := p000 + p001 + p010 + p100
  set Z : ℝ := p011 + p101 + p110
  set q : ℝ := p111
  have hT_pos : 0 < T := by unfold T; linarith
  have hZ_nn : 0 ≤ Z := by unfold Z; linarith
  have hq_nn : 0 ≤ q := h111
  have hTZq : T + Z + q = 1 := by unfold T Z q; linarith
  have hl1_le1 : l1 ≤ 1 := by unfold l1; linarith
  have hl2_le1 : l2 ≤ 1 := by unfold l2; linarith
  have hl3_le1 : l3 ≤ 1 := by unfold l3; linarith
  have hl1_nn : 0 ≤ l1 := by unfold l1; linarith
  have hl2_nn : 0 ≤ l2 := by unfold l2; linarith
  have hl3_nn : 0 ≤ l3 := by unfold l3; linarith
  have hw1_nn : 0 ≤ w1 := div_nonneg hl1_nn (by linarith)
  have hw2_nn : 0 ≤ w2 := div_nonneg hl2_nn (by linarith)
  have hw3_nn : 0 ≤ w3 := div_nonneg hl3_nn (by linarith)
  -- Step 1: For `0 < tᵢ ≤ T`, `(2 + 29 * T - 4 * T²) / (27 * T) ≤ (2 + 29 * tᵢ - 4 * tᵢ²) / (27 * tᵢ)`:
  have hmono_g : ∀ {t : ℝ}, 0 < t → t ≤ T →
      (2 + 29 * T - 4 * T ^ 2) / (27 * T) ≤ (2 + 29 * t - 4 * t ^ 2) / (27 * t) := by
    intro t ht htT
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hid : (2 + 29 * t - 4 * t ^ 2) * (27 * T) - (2 + 29 * T - 4 * T ^ 2) * (27 * t) =
        27 * (T - t) * (2 + 4 * t * T) := by ring
    have : 0 ≤ 27 * (T - t) * (2 + 4 * t * T) :=
      mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr htT)) (by positivity)
    linarith
  have hg1 := mul_le_mul_of_nonneg_left (hmono_g (t := t1) (by unfold t1; linarith) (by unfold t1 T; linarith)) hw1_nn
  have hg2 := mul_le_mul_of_nonneg_left (hmono_g (t := t2) (by unfold t2; linarith) (by unfold t2 T; linarith)) hw2_nn
  have hg3 := mul_le_mul_of_nonneg_left (hmono_g (t := t3) (by unfold t3; linarith) (by unfold t3 T; linarith)) hw3_nn
  set W : ℝ := w1 + w2 + w3
  have hrhs_ge : W * ((2 + 29 * T - 4 * T ^ 2) / (27 * T)) ≤
      w1 * (2 + 29 * t1 - 4 * t1 ^ 2) / (27 * t1) +
      w2 * (2 + 29 * t2 - 4 * t2 ^ 2) / (27 * t2) +
      w3 * (2 + 29 * t3 - 4 * t3 ^ 2) / (27 * t3) := by
    dsimp only [W]
    have : (w1 + w2 + w3) * ((2 + 29 * T - 4 * T ^ 2) / (27 * T)) =
        w1 * ((2 + 29 * T - 4 * T ^ 2) / (27 * T)) +
        w2 * ((2 + 29 * T - 4 * T ^ 2) / (27 * T)) +
        w3 * ((2 + 29 * T - 4 * T ^ 2) / (27 * T)) := by ring
    rw [this]
    linarith [show w1 * ((2 + 29 * T - 4 * T ^ 2) / (27 * T)) ≤ w1 * (2 + 29 * t1 - 4 * t1 ^ 2) / (27 * t1) by
        simpa [mul_div_assoc] using hg1,
      show w2 * ((2 + 29 * T - 4 * T ^ 2) / (27 * T)) ≤ w2 * (2 + 29 * t2 - 4 * t2 ^ 2) / (27 * t2) by
        simpa [mul_div_assoc] using hg2,
      show w3 * ((2 + 29 * T - 4 * T ^ 2) / (27 * T)) ≤ w3 * (2 + 29 * t3 - 4 * t3 ^ 2) / (27 * t3) by
        simpa [mul_div_assoc] using hg3]
  -- Step 2: Rewrite LHS `= (W + Z + 2 * q) / D`:
  have hD_eq : D = 3 * T + 2 * Z + q := by
    dsimp only [D, l1, l2, l3, T, Z, q]; linarith
  have hD_pos : 0 < D := by rw [hD_eq]; positivity
  have hlhs_eq : (2 / D) * (1 / (2 - l1) + 1 / (2 - l2) + 1 / (2 - l3)) - 1 =
      (W + Z + 2 * q) / D := by
    have hw_id : ∀ {l : ℝ}, 2 - l ≠ 0 → 2 / (2 - l) = 1 + l / (2 - l) := by
      intro l hne; field_simp [hne]; ring
    have h2_sum : 2 * (1 / (2 - l1) + 1 / (2 - l2) + 1 / (2 - l3)) = 3 + W := by
      dsimp only [W, w1, w2, w3]
      have h1 := hw_id (show 2 - l1 ≠ 0 by linarith)
      have h2 := hw_id (show 2 - l2 ≠ 0 by linarith)
      have h3 := hw_id (show 2 - l3 ≠ 0 by linarith)
      linarith [show 2 * (1 / (2 - l1)) = 2 / (2 - l1) by ring,
        show 2 * (1 / (2 - l2)) = 2 / (2 - l2) by ring,
        show 2 * (1 / (2 - l3)) = 2 / (2 - l3) by ring]
    have h3mD : 3 - D = Z + 2 * q := by unfold D l1 l2 l3 Z q; ring
    calc
      (2 / D) * (1 / (2 - l1) + 1 / (2 - l2) + 1 / (2 - l3)) - 1
          = (2 * (1 / (2 - l1) + 1 / (2 - l2) + 1 / (2 - l3)) - D) / D := by
            field_simp [ne_of_gt hD_pos]
      _ = (W + Z + 2 * q) / D := by rw [h2_sum]; congr 1; linarith [h3mD]
  rw [hlhs_eq]
  refine le_trans ?_ hrhs_ge
  -- Step 3: Jensen lower bound `W ≥ 3 * (Z + 3 * q) / (6 - (Z + 3 * q))`:
  -- By Engel's Cauchy–Schwarz: `∑ᵢ (2 / (2 - lᵢ)) ≥ 9 / (6 - (l₁ + l₂ + l₃))`, subtract `3`!
  set S : ℝ := Z + 3 * q
  have hS_eq : l1 + l2 + l3 = S := by unfold l1 l2 l3 S Z q; ring
  have h6mS_pos : 0 < 6 - S := by
    have : S ≤ 3 * (T + Z + q) := by unfold S; linarith
    linarith
  have hW_ge : 3 * S / (6 - S) ≤ W :=
    engel_three_two_sub_ge hl1_le1 hl2_le1 hl3_le1 hS_eq h6mS_pos
  exact delta8_reduced_tzq_le hT_pos hZ_nn hq_nn hTZq hD_eq hW_ge

/-- Pointwise triangle-domain lower bounds on
`F(τ, ℓ) = ((25 - 29 * τ + 4 * τ²) / 27) * (ℓ / (2 - ℓ))` for `τ ≥ 0`, `ℓ ≥ 0`, `τ + ℓ ≤ 1`:
1. `F(τ, ℓ) ≥ (1 / 3) * ℓ - (121 / 378) * τ²` (induced-cherry cancellation),
2. `F(τ, ℓ) ≥ (-13 + 138 * τ + 575 * ℓ - 371 * τ²) / 2000` (Reed `1/8`-barrier branch),
3. `F(τ, ℓ) ≥ (7 / 18) * ℓ²` (Cauchy–Schwarz cherry-square branch). -/
lemma pointwise_pair_kernel_bounds {τ l : ℝ}
    (hτ0 : 0 ≤ τ) (hl0 : 0 ≤ l) (hsum : τ + l ≤ 1) :
    let F : ℝ := ((25 - 29 * τ + 4 * τ ^ 2) / 27) * (l / (2 - l))
    (1 / 3 : ℝ) * l - (121 / 378 : ℝ) * τ ^ 2 ≤ F ∧
    (-13 + 138 * τ + 575 * l - 371 * τ ^ 2) / 2000 ≤ F ∧
    (7 / 18 : ℝ) * l ^ 2 ≤ F := by
  intro F
  set u : ℝ := 1 - τ - l
  have hu0 : 0 ≤ u := by unfold u; linarith
  have h1 : 1 = τ + l + u := by unfold u; ring
  have h2ml_pos : 0 < 2 - l := by linarith
  have h2ml_le2 : 2 - l ≤ 2 := by linarith
  have hpoly_nn : 0 ≤ 25 - 29 * τ + 4 * τ ^ 2 := by
    have : 25 - 29 * τ + 4 * τ ^ 2 = (1 - τ) * (25 - 4 * τ) := by ring
    rw [this]
    exact mul_nonneg (by linarith) (by linarith)
  have hF_half : ((25 - 29 * τ + 4 * τ ^ 2) / 54) * l ≤ F := by
    dsimp only [F]
    have hl_div : l / 2 ≤ l / (2 - l) := by
      rw [div_le_div_iff₀ (by norm_num) h2ml_pos]
      nlinarith
    have := mul_le_mul_of_nonneg_left hl_div (show 0 ≤ (25 - 29 * τ + 4 * τ ^ 2) / 27 by positivity)
    linarith
  refine ⟨?_, ?_, ?_⟩
  · -- 1. `(1 / 3) * l - (121 / 378) * τ² ≤ F`:
    refine le_trans ?_ hF_half
    rcases le_or_gt (29 * τ) 7 with hle | hgt
    · have : (1 / 3 : ℝ) * l ≤ ((25 - 29 * τ + 4 * τ ^ 2) / 54) * l := by
        apply mul_le_mul_of_nonneg_right _ hl0
        nlinarith [sq_nonneg τ]
      have : 0 ≤ (121 / 378 : ℝ) * τ ^ 2 := by positivity
      linarith
    · have hl_le : l ≤ 1 - τ := by linarith
      have h1 : ((29 * τ - 7) / 54) * l ≤ ((29 * τ - 7) / 54) * (1 - τ) :=
        mul_le_mul_of_nonneg_left hl_le (by linarith)
      have h2 : (121 / 378 : ℝ) * τ ^ 2 - ((29 * τ - 7) / 54) * (1 - τ) =
          (18 * τ - 7) ^ 2 / 378 - 14 * τ ^ 2 / 378 + 14 * τ ^ 2 / 378 := by
        --Wait: check `378 / 54 = 7`, `7 * (29 τ - 7)(1 - τ) = 7 * (-29 τ² + 36 τ - 7) = -203 τ² + 252 τ - 49`!
        --And `121 τ² - (-203 τ² + 252 τ - 49) = 324 τ² - 252 τ + 49 = (18 τ - 7)²`!
        ring
      have h2' : (121 / 378 : ℝ) * τ ^ 2 - ((29 * τ - 7) / 54) * (1 - τ) =
          (18 * τ - 7) ^ 2 / 378 := by ring
      have : 0 ≤ (18 * τ - 7) ^ 2 / 378 := by positivity
      have : 0 ≤ (4 * τ ^ 2 / 54) * l := by positivity
      linarith
  · -- 2. `(-13 + 138 * τ + 575 * l - 371 * τ²) / 2000 ≤ F` via exact homogeneous integer SOS:
    dsimp only [F]
    rw [div_mul_div_comm, div_le_div_iff₀ (by norm_num) (by positivity)]
    -- Multiply both sides by `16 > 0` and substitute `1 = τ + l + u`:
    suffices hsos : 0 ≤ 16 * ((25 - 29 * τ + 4 * τ ^ 2) * l * 2000 -
        (-13 + 138 * τ + 575 * l - 371 * τ ^ 2) * (27 * (2 - l))) by linarith
    have hid :
        16 * ((25 - 29 * τ + 4 * τ ^ 2) * l * 2000 -
          (-13 + 138 * τ + 575 * l - 371 * τ ^ 2) * (27 * (2 - l))) =
        τ * (315 * τ - 515 * l - 75 * u) ^ 2 +
        l * (-456 * τ + 746 * l - 230 * u) ^ 2 +
        u * (-442 * τ + 1006 * l + 101 * u) ^ 2 +
        τ * (-336 * τ + 552 * l + 75 * u) ^ 2 +
        u * (-119 * τ + 398 * l + 32 * u) ^ 2 +
        (423 * τ ^ 3 + 162 * τ ^ 2 * l + 3901 * τ ^ 2 * u + 71 * τ * l ^ 2 +
          169930 * τ * l * u + 114 * τ * u ^ 2 + 700 * l ^ 3 + 49984 * l ^ 2 * u +
          49696 * l * u ^ 2 + 7 * u ^ 3) := by
      dsimp only [u]
      ring
    rw [hid]
    positivity
  · -- 3. `(7 / 18) * l² ≤ F`:
    refine le_trans ?_ hF_half
    have h21 : 21 * (1 - τ) ≤ 25 - 29 * τ + 4 * τ ^ 2 := by
      have : (25 - 29 * τ + 4 * τ ^ 2) - 21 * (1 - τ) = 4 * (1 - τ) ^ 2 := by ring
      have : 0 ≤ 4 * (1 - τ) ^ 2 := by positivity
      linarith
    have hl_le : l ≤ 1 - τ := by linarith
    have : 21 * l ≤ 25 - 29 * τ + 4 * τ ^ 2 := le_trans (by linarith) h21
    have hmul := mul_le_mul_of_nonneg_right this hl0
    linarith

private def complSimpleGraph {α : Type*} (G_A : SimpleGraph α) : SimpleGraph α where
  Adj u v := u ≠ v ∧ ¬ G_A.Adj u v
  symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, fun h => h2 (G_A.adj_symm h)⟩⟩
  loopless := ⟨fun _ ⟨h1, _⟩ => h1 rfl⟩

private instance instDecidableRelComplSimpleGraph {α : Type*} [DecidableEq α]
    (G_A : SimpleGraph α) [DecidableRel G_A.Adj] :
    DecidableRel (complSimpleGraph G_A).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ¬ G_A.Adj u v))

private def finsetInducedGraph {W : Type*} (H : SimpleGraph W) (S : Finset W) :
    SimpleGraph {u : W // u ∈ S} where
  Adj u v := H.Adj u.1 v.1
  symm := ⟨fun _ _ h => H.adj_symm h⟩
  loopless := ⟨fun u h => H.loopless.irrefl u.1 h⟩

private instance instDecidableRelFinsetInducedGraph {W : Type*}
    (H : SimpleGraph W) [DecidableRel H.Adj] (S : Finset W) :
    DecidableRel (finsetInducedGraph H S).Adj :=
  fun u v => inferInstanceAs (Decidable (H.Adj u.1 v.1))

private lemma neighborhood_complement_kernel_ge_prioSaving
    {α : Type*} [Fintype α] [DecidableEq α]
    (G_A : SimpleGraph α) [DecidableRel G_A.Adj] {Δ : ℕ} (hΔ : 4 ≤ Δ)
    (hα_card : Fintype.card α = Δ) :
    let A : α → α → ℝ := fun u v => if G_A.Adj u v then 1 else 0
    let B : α → α → ℝ := fun u v => if u ≠ v ∧ ¬ G_A.Adj u v then 1 else 0
    let c : α → α → ℝ := fun u v => (∑ q : α, A u q * A v q) / (Δ : ℝ)
    let τ : α → α → ℝ := fun u v => (∑ q : α, B u q * B v q) / (Δ : ℝ)
    let s : ℝ := (∑ u : α, ∑ v : α, B u v) / (Δ : ℝ) ^ 2
    let tB : ℝ := (∑ u : α, ∑ v : α, B u v * τ u v) / (Δ : ℝ) ^ 2
    let F_ker : α → α → ℝ := fun u v =>
      ((25 - 29 * τ u v + 4 * (τ u v) ^ 2) / 27) * (c u v / (2 - c u v))
    prioSaving s - 1 / (Δ : ℝ) ≤
      s / 2 - tB / 6 + (1 / (2 * (Δ : ℝ) ^ 2)) * ∑ u : α, ∑ v : α, B u v * F_ker u v := by
  intro A B c τ s tB F_ker
  let C : ℝ := (∑ u : α, ∑ v : α, B u v * c u v) / (Δ : ℝ) ^ 2
  let st2 : ℝ := (∑ u : α, ∑ v : α, B u v * (τ u v) ^ 2) / (Δ : ℝ) ^ 2
  let sl2 : ℝ := (∑ u : α, ∑ v : α, B u v * (c u v) ^ 2) / (Δ : ℝ) ^ 2
  have hΔ_r : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  have hΔ2_r : (0 : ℝ) < (Δ : ℝ) ^ 2 := by positivity
  have hΔ3_r : (0 : ℝ) < (Δ : ℝ) ^ 3 := by positivity
  have hA01 : ∀ u v, 0 ≤ A u v ∧ A u v ≤ 1 := fun u v => by
    dsimp only [A]; split_ifs <;> constructor <;> norm_num
  have hB01 : ∀ u v, 0 ≤ B u v ∧ B u v ≤ 1 := fun u v => by
    dsimp only [B]; split_ifs <;> constructor <;> norm_num
  have hB_symm : ∀ u v, B u v = B v u := fun u v => by
    dsimp only [B]
    by_cases hne : u = v
    · subst hne; simp
    · have hne' : v ≠ u := Ne.symm hne
      by_cases hadj : G_A.Adj u v
      · have hadj' : G_A.Adj v u := G_A.adj_symm hadj
        simp [hne, hne', hadj, hadj']
      · have hnadj' : ¬ G_A.Adj v u := fun h => hadj (G_A.adj_symm h)
        simp [hne, hne', hadj, hnadj']
  have hs_nn : 0 ≤ s := div_nonneg
    (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => (hB01 u v).1) (le_of_lt hΔ2_r)
  have hs_le1 : s ≤ 1 - 1 / (Δ : ℝ) := by
    dsimp only [s]
    rw [div_le_iff₀ hΔ2_r]
    have hdiag0 : ∀ u : α, B u u = 0 := fun u => by simp [B]
    have hsum_le : (∑ u : α, ∑ v : α, B u v) ≤ (Δ : ℝ) * ((Δ : ℝ) - 1) := by
      calc (∑ u : α, ∑ v : α, B u v)
          ≤ ∑ u : α, ∑ v ∈ Finset.univ.erase u, (1 : ℝ) := by
            refine Finset.sum_le_sum fun u _ => ?_
            rw [← Finset.add_sum_erase Finset.univ (fun v => B u v) (Finset.mem_univ u),
              hdiag0 u, zero_add]
            exact Finset.sum_le_sum fun v _ => (hB01 u v).2
        _ = (Δ : ℝ) * ((Δ : ℝ) - 1) := by
            have hinner : ∀ u : α, (∑ _v ∈ Finset.univ.erase u, (1 : ℝ)) = (Δ : ℝ) - 1 := by
              intro u
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u),
                Finset.card_univ, hα_card, nsmul_eq_mul, mul_one,
                Nat.cast_sub (show 1 ≤ Δ by omega), Nat.cast_one]
            simp_rw [hinner, Finset.sum_const, Finset.card_univ, hα_card, nsmul_eq_mul]
    have : (1 - 1 / (Δ : ℝ)) * (Δ : ℝ) ^ 2 = (Δ : ℝ) * ((Δ : ℝ) - 1) := by
      field_simp [ne_of_gt hΔ_r]
    linarith
  have h1ms_pos : 0 < 1 - s := by linarith [div_pos zero_lt_one hΔ_r]
  -- Step 3: Graph identities on `α`:
  -- Build complement simple graph `G_B` on `α` with adjacency `u ≠ v ∧ ¬ G_A.Adj u v`:
  let G_B : SimpleGraph α := complSimpleGraph G_A
  have hGB_deg : ∀ u : α, (G_B.degree u : ℝ) = ∑ v : α, B u v := by
    intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    dsimp only [B]
    rw [Finset.sum_boole]
    congr 2
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, G_B.mem_neighborFinset]
    rfl
  have hGB_edges : 2 * (G_B.edgeFinset.card : ℝ) = s * (Δ : ℝ) ^ 2 := by
    have h1 := G_B.sum_degrees_eq_twice_card_edges
    have h2 : (∑ u : α, (G_B.degree u : ℝ)) = 2 * (G_B.edgeFinset.card : ℝ) := by
      exact_mod_cast h1
    rw [← h2]
    simp_rw [hGB_deg]
    dsimp [s]
    exact (div_mul_cancel₀ _ (ne_of_gt hΔ2_r)).symm
  -- Ahlswede–Katona on `G_B`: `P₂ := (∑ u, (G_B.degree u)²) / Δ³ ≤ akDensityEnv s`:
  let P2 : ℝ := (∑ u : α, ((G_B.degree u : ℝ) ^ 2)) / (Δ : ℝ) ^ 3
  have hP2_le_AK : P2 ≤ akDensityEnv s := by
    have hak := sum_degree_sq_le_ahlswedeKatona G_B
    rw [hα_card, hGB_edges] at hak
    dsimp [P2]
    rw [div_le_iff₀ hΔ3_r]
    refine le_trans hak (le_of_eq ?_)
    unfold ahlswedeKatonaBound akComplBranch akDensityEnv
    have hsΔ_nn : 0 ≤ s * (Δ : ℝ) ^ 2 := by positivity
    have h1msΔ_nn : 0 ≤ (Δ : ℝ) ^ 2 - s * (Δ : ℝ) ^ 2 := by
      have : (Δ : ℝ) ^ 2 - s * (Δ : ℝ) ^ 2 = (1 - s) * (Δ : ℝ) ^ 2 := by ring
      rw [this]; exact mul_nonneg (le_of_lt h1ms_pos) (le_of_lt hΔ2_r)
    rw [rpow_three_halves_eq_mul_sqrt hsΔ_nn, rpow_three_halves_eq_mul_sqrt h1msΔ_nn,
      rpow_three_halves_eq_mul_sqrt hs_nn, rpow_three_halves_eq_mul_sqrt (le_of_lt h1ms_pos)]
    have hsqrt1 : Real.sqrt (s * (Δ : ℝ) ^ 2) = Real.sqrt s * (Δ : ℝ) := by
      rw [Real.sqrt_mul hs_nn, Real.sqrt_sq (le_of_lt hΔ_r)]
    have hsub_fac : (Δ : ℝ) ^ 2 - s * (Δ : ℝ) ^ 2 = (1 - s) * (Δ : ℝ) ^ 2 := by ring
    have hsqrt2 : Real.sqrt ((1 - s) * (Δ : ℝ) ^ 2) = Real.sqrt (1 - s) * (Δ : ℝ) := by
      rw [Real.sqrt_mul (le_of_lt h1ms_pos), Real.sqrt_sq (le_of_lt hΔ_r)]
    rw [hsub_fac, hsqrt1, hsqrt2]
    have hmax_mul :
        max ((s * (Δ : ℝ) ^ 2) * (Real.sqrt s * (Δ : ℝ)))
          (2 * (Δ : ℝ) * (s * (Δ : ℝ) ^ 2) - (Δ : ℝ) ^ 3 +
            ((1 - s) * (Δ : ℝ) ^ 2) * (Real.sqrt (1 - s) * (Δ : ℝ))) =
        max ((s * Real.sqrt s) * (Δ : ℝ) ^ 3)
          ((2 * s - 1 + (1 - s) * Real.sqrt (1 - s)) * (Δ : ℝ) ^ 3) := by
      congr 1 <;> ring
    rw [hmax_mul]
    rcases le_total (s * Real.sqrt s) (2 * s - 1 + (1 - s) * Real.sqrt (1 - s)) with hle | hge
    · rw [max_eq_right hle, max_eq_right (mul_le_mul_of_nonneg_right hle (le_of_lt hΔ3_r))]
    · rw [max_eq_left hge, max_eq_left (mul_le_mul_of_nonneg_right hge (le_of_lt hΔ3_r))]
  -- Exact identity `C = s - 2 * P2 + tB` (`B u v * A u q * A v q = B u v * (1 - B u q) * (1 - B v q)`!):
  have hC_ident : C = s - 2 * P2 + tB := by
    have hpoint_C : ∀ u v q : α,
        B u v * (A u q * A v q) = B u v * ((1 - B u q) * (1 - B v q)) := by
      intro u v q
      by_cases hBuv : u ≠ v ∧ ¬ G_A.Adj u v
      · have hB1 : B u v = 1 := ite_eq_left hBuv
        rw [hB1, one_mul, one_mul]
        by_cases huq : u = q
        · subst huq
          have hAu : A u u = 0 := ite_eq_right (G_A.loopless.irrefl u)
          have hBu : B u u = 0 := by simp [B]
          have hBv1 : B v u = 1 := ite_eq_left ⟨hBuv.1.symm, fun h => hBuv.2 (G_A.adj_symm h)⟩
          rw [hAu, hBu, hBv1]; ring
        · by_cases hvq : v = q
          · subst hvq
            have hAv : A v v = 0 := ite_eq_right (G_A.loopless.irrefl v)
            have hBv : B v v = 0 := by simp [B]
            have hBu1 : B u v = 1 := hB1
            rw [hAv, hBv, hBu1]; ring
          · dsimp [A, B]
            by_cases a1 : G_A.Adj u q <;> by_cases a2 : G_A.Adj v q <;>
              simp [huq, hvq, a1, a2]
      · have hB0 : B u v = 0 := ite_eq_right hBuv
        rw [hB0, zero_mul, zero_mul]
    have hC_sum : (Δ : ℝ) ^ 3 * C =
        ∑ u : α, ∑ v : α, ∑ q : α, B u v * ((1 - B u q) * (1 - B v q)) := by
      dsimp [C, c]
      have h1 : (Δ : ℝ) ^ 3 * ((∑ u : α, ∑ v : α, B u v * ((∑ q : α, A u q * A v q) / (Δ : ℝ))) /
          (Δ : ℝ) ^ 2) =
          (Δ : ℝ) * ∑ u : α, ∑ v : α, B u v * ((∑ q : α, A u q * A v q) / (Δ : ℝ)) := by
        field_simp [ne_of_gt hΔ_r]
      rw [h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      have h2 : (Δ : ℝ) * (B u v * ((∑ q : α, A u q * A v q) / (Δ : ℝ))) =
          B u v * ∑ q : α, A u q * A v q := by field_simp [ne_of_gt hΔ_r]
      rw [h2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => hpoint_C u v q
    have hexp_q : ∀ u v q : α,
        B u v * ((1 - B u q) * (1 - B v q)) =
          B u v - B u v * B u q - B u v * B v q + B u v * (B u q * B v q) := fun _ _ _ => by ring
    simp_rw [hexp_q, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hC_sum
    have hs1 : (∑ u : α, ∑ v : α, ∑ _q : α, B u v) = (Δ : ℝ) ^ 3 * s := by
      dsimp only [s]
      simp_rw [Finset.sum_const, Finset.card_univ, hα_card, nsmul_eq_mul, ← Finset.mul_sum]
      field_simp [ne_of_gt hΔ_r]
    have hs2 : (∑ u : α, ∑ v : α, ∑ q : α, B u v * B u q) = (Δ : ℝ) ^ 3 * P2 := by
      dsimp [P2]
      have : ∀ u : α, (∑ v : α, ∑ q : α, B u v * B u q) = (G_B.degree u : ℝ) ^ 2 := by
        intro u
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hGB_deg u, sq]
      simp_rw [this]
      field_simp [ne_of_gt hΔ_r]
    have hs3 : (∑ u : α, ∑ v : α, ∑ q : α, B u v * B v q) = (Δ : ℝ) ^ 3 * P2 := by
      rw [Finset.sum_comm]
      dsimp [P2]
      have : ∀ v : α, (∑ u : α, ∑ q : α, B u v * B v q) = (G_B.degree v : ℝ) ^ 2 := by
        intro v
        have hsym : ∀ u q : α, B u v * B v q = B v u * B v q := fun u q => by rw [hB_symm u v]
        simp_rw [hsym, ← Finset.mul_sum, ← Finset.sum_mul, hGB_deg v, sq]
      simp_rw [this]
      field_simp [ne_of_gt hΔ_r]
    have hs4 : (∑ u : α, ∑ v : α, ∑ q : α, B u v * (B u q * B v q)) = (Δ : ℝ) ^ 3 * tB := by
      dsimp [tB, τ]
      have : ∀ u v : α, (∑ q : α, B u v * (B u q * B v q)) =
          (Δ : ℝ) * (B u v * ((∑ q : α, B u q * B v q) / (Δ : ℝ))) := by
        intro u v; rw [← Finset.mul_sum]; field_simp [ne_of_gt hΔ_r]
      simp_rw [this, ← Finset.mul_sum]
      field_simp [ne_of_gt hΔ_r]
    rw [hs1, hs2, hs3, hs4] at hC_sum
    have : (Δ : ℝ) ^ 3 * C = (Δ : ℝ) ^ 3 * (s - 2 * P2 + tB) := by linarith
    exact mul_left_cancel₀ (ne_of_gt hΔ3_r) this
  -- Upper bound on `st2` via `B`'s degree-square bound + Cauchy–Schwarz on `A`:
  -- `st2 ≤ s² - (s - P2 - C)² / (1 - s) + 2 / Δ`:
  have hst2_le : st2 ≤ s ^ 2 - (s - P2 - C) ^ 2 / (1 - s) + 2 / (Δ : ℝ) := by
    let D_ind : ℝ := (∑ u : α, ∑ v : α, A u v * τ u v) / (Δ : ℝ) ^ 2
    -- 1) `∑ u, ∑ v, (τ u v)² ≤ Δ² * s²`:
    have hsum_τ_sq : (∑ u : α, ∑ v : α, (τ u v) ^ 2) ≤ (Δ : ℝ) ^ 2 * s ^ 2 := by
      have hτ_le_deg : ∀ u v : α, (τ u v) ^ 2 ≤
          ((∑ q : α, B u q) / (Δ : ℝ)) * ((∑ q : α, B v q) / (Δ : ℝ)) := by
        intro u v
        have h1 : τ u v ≤ (∑ q : α, B u q) / (Δ : ℝ) := by
          dsimp [τ]; apply div_le_div_of_nonneg_right _ (le_of_lt hΔ_r)
          refine Finset.sum_le_sum fun q _ => ?_
          exact le_trans (mul_le_mul_of_nonneg_left (hB01 v q).2 (hB01 u q).1) (le_of_eq (mul_one _))
        have h2 : τ u v ≤ (∑ q : α, B v q) / (Δ : ℝ) := by
          dsimp [τ]; apply div_le_div_of_nonneg_right _ (le_of_lt hΔ_r)
          refine Finset.sum_le_sum fun q _ => ?_
          exact le_trans (mul_le_mul_of_nonneg_right (hB01 u q).2 (hB01 v q).1) (le_of_eq (one_mul _))
        have h0 : 0 ≤ τ u v := div_nonneg
          (Finset.sum_nonneg fun q _ => mul_nonneg (hB01 u q).1 (hB01 v q).1) (le_of_lt hΔ_r)
        rw [sq]
        exact mul_le_mul h1 h2 h0
          (div_nonneg (Finset.sum_nonneg fun q _ => (hB01 u q).1) (le_of_lt hΔ_r))
      calc (∑ u : α, ∑ v : α, (τ u v) ^ 2)
          ≤ ∑ u : α, ∑ v : α, ((∑ q : α, B u q) / (Δ : ℝ)) * ((∑ q : α, B v q) / (Δ : ℝ)) :=
            Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hτ_le_deg u v
        _ = (∑ u : α, ((∑ q : α, B u q) / (Δ : ℝ))) * (∑ v : α, ((∑ q : α, B v q) / (Δ : ℝ))) := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        _ = ((∑ u : α, ∑ q : α, B u q) / (Δ : ℝ)) * ((∑ v : α, ∑ q : α, B v q) / (Δ : ℝ)) := by
            simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
        _ = (Δ : ℝ) ^ 2 * s ^ 2 := by
            dsimp [s]; field_simp [ne_of_gt hΔ_r]
    -- 2) Since `A u v + B u v ≤ 1`, `st2 + (∑ A u v * (τ u v)²) / Δ² ≤ s²`:
    have hAB_le1 : ∀ u v : α, A u v + B u v ≤ 1 := by
      intro u v; dsimp [A, B]
      by_cases h1 : G_A.Adj u v <;> by_cases h2 : u = v <;> simp [h1, h2]
    have hsplit_AB : st2 + (∑ u : α, ∑ v : α, A u v * (τ u v) ^ 2) / (Δ : ℝ) ^ 2 ≤ s ^ 2 := by
      dsimp [st2]
      rw [← add_div, div_le_iff₀ hΔ2_r, ← Finset.sum_add_distrib]
      refine le_trans (Finset.sum_le_sum fun u _ => ?_) (by linarith)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun v _ => ?_
      have : B u v * (τ u v) ^ 2 + A u v * (τ u v) ^ 2 = (A u v + B u v) * (τ u v) ^ 2 := by ring
      rw [this]
      exact le_trans (mul_le_mul_of_nonneg_right (hAB_le1 u v) (sq_nonneg _)) (le_of_eq (one_mul _))
    -- 3) Weighted Cauchy–Schwarz on `A`: `D_ind² ≤ ((∑ A) / Δ²) * ((∑ A * τ²) / Δ²) ≤ (1 - s) * ((∑ A * τ²) / Δ²)`:
    have hsum_A_eq : (∑ u : α, ∑ v : α, A u v) / (Δ : ℝ) ^ 2 = 1 - s - 1 / (Δ : ℝ) := by
      have hAB_off : ∀ u v : α, A u v + B u v = if u = v then 0 else 1 := by
        intro u v; dsimp [A, B]
        by_cases h2 : u = v
        · subst h2; simp
        · by_cases h1 : G_A.Adj u v <;> simp [h1, h2]
      have htot_AB : (∑ u : α, ∑ v : α, (A u v + B u v)) = (Δ : ℝ) * ((Δ : ℝ) - 1) := by
        simp_rw [hAB_off]
        have : ∀ u : α, (∑ v : α, if u = v then (0 : ℝ) else 1) = (Δ : ℝ) - 1 := by
          intro u
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u), ite_eq_left rfl, zero_add]
          have hc : ∀ v ∈ Finset.univ.erase u, (if u = v then (0 : ℝ) else 1) = 1 := fun v hv =>
            ite_eq_right (Ne.symm (Finset.mem_erase.mp hv).1)
          rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u),
            Finset.card_univ, hα_card, nsmul_eq_mul, mul_one,
            Nat.cast_sub (show 1 ≤ Δ by omega), Nat.cast_one]
        simp_rw [this, Finset.sum_const, Finset.card_univ, hα_card, nsmul_eq_mul]
      simp_rw [Finset.sum_add_distrib] at htot_AB
      dsimp [s]
      field_simp [ne_of_gt hΔ_r]
      linarith
    have hcs_A : D_ind ^ 2 / (1 - s) ≤ (∑ u : α, ∑ v : α, A u v * (τ u v) ^ 2) / (Δ : ℝ) ^ 2 := by
      rw [div_le_iff₀ h1ms_pos]
      -- Lagrange identity on `V × V` with weight `A p.1 p.2 ≥ 0`:
      let S_p := (Finset.univ : Finset (α × α))
      have hlag : 0 ≤ ∑ p ∈ S_p, ∑ q ∈ S_p,
          A p.1 p.2 * A q.1 q.2 * (τ p.1 p.2 - τ q.1 q.2) ^ 2 :=
        Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ =>
          mul_nonneg (mul_nonneg (hA01 p.1 p.2).1 (hA01 q.1 q.2).1) (sq_nonneg _)
      have hexp_l : (∑ p ∈ S_p, ∑ q ∈ S_p,
          A p.1 p.2 * A q.1 q.2 * (τ p.1 p.2 - τ q.1 q.2) ^ 2) =
          2 * ((∑ p ∈ S_p, A p.1 p.2) * (∑ q ∈ S_p, A q.1 q.2 * (τ q.1 q.2) ^ 2) -
            (∑ p ∈ S_p, A p.1 p.2 * τ p.1 p.2) ^ 2) := by
        have ht : ∀ p q : α × α,
            A p.1 p.2 * A q.1 q.2 * (τ p.1 p.2 - τ q.1 q.2) ^ 2 =
              (A p.1 p.2 * (τ p.1 p.2) ^ 2) * A q.1 q.2 +
              A p.1 p.2 * (A q.1 q.2 * (τ q.1 q.2) ^ 2) -
              2 * ((A p.1 p.2 * τ p.1 p.2) * (A q.1 q.2 * τ q.1 q.2)) := fun _ _ => by ring
        simp_rw [ht, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul]
        ring
      have hprod_p : ∀ f : α → α → ℝ, (∑ p ∈ S_p, f p.1 p.2) = ∑ u : α, ∑ v : α, f u v :=
        fun f => Fintype.sum_prod_type _
      rw [hprod_p (fun u v => A u v), hprod_p (fun u v => A u v * (τ u v) ^ 2),
        hprod_p (fun u v => A u v * τ u v)] at hexp_l
      have hcs_raw : (∑ u : α, ∑ v : α, A u v * τ u v) ^ 2 ≤
          (∑ u : α, ∑ v : α, A u v) * (∑ u : α, ∑ v : α, A u v * (τ u v) ^ 2) := by linarith
      have hA_le_1ms : (∑ u : α, ∑ v : α, A u v) / (Δ : ℝ) ^ 2 ≤ 1 - s := by
        rw [hsum_A_eq]; linarith [div_pos zero_lt_one hΔ_r]
      dsimp [D_ind]
      have hdiv4 : ((∑ u : α, ∑ v : α, A u v * τ u v) / (Δ : ℝ) ^ 2) ^ 2 ≤
          ((∑ u : α, ∑ v : α, A u v) / (Δ : ℝ) ^ 2) *
            ((∑ u : α, ∑ v : α, A u v * (τ u v) ^ 2) / (Δ : ℝ) ^ 2) := by
        have h4 : 0 < (Δ : ℝ) ^ 4 := by positivity
        rw [div_pow, div_mul_div_comm, show ((Δ : ℝ) ^ 2) ^ 2 = (Δ : ℝ) ^ 2 * (Δ : ℝ) ^ 2 by ring]
        exact div_le_div_of_nonneg_right hcs_raw (by positivity)
      refine le_trans hdiv4 ?_
      rw [mul_comm _ (1 - s)]
      exact mul_le_mul_of_nonneg_right hA_le_1ms
        (div_nonneg (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
          mul_nonneg (hA01 u v).1 (sq_nonneg _)) (le_of_lt hΔ2_r))
    -- 4) Relate `D_ind` and `u_val := s - P2 - C`: `D_ind + s / Δ = s - P2 - C` and `0 ≤ D_ind ≤ 1 - s - 1 / Δ`!
    have hD_ind_eq : D_ind + s / (Δ : ℝ) = s - P2 - C := by
      -- `tB + D_ind = P2 - s / Δ`, and `C = s - 2 * P2 + tB` => `P2 - tB = s - P2 - C`!
      have htB_D : tB + D_ind = P2 - s / (Δ : ℝ) := by
        dsimp [tB, D_ind, P2, s]
        have hAB_off : ∀ u v : α, A u v + B u v = 1 - if u = v then 1 else 0 := by
          intro u v; dsimp [A, B]
          by_cases h2 : u = v
          · subst h2; simp
          · by_cases h1 : G_A.Adj u v <;> simp [h1, h2]
        have hsum_all : (∑ u : α, ∑ v : α, (B u v * τ u v + A u v * τ u v)) =
            (∑ u : α, ∑ v : α, τ u v) - ∑ u : α, τ u u := by
          have : ∀ u v : α, B u v * τ u v + A u v * τ u v =
              τ u v - (if u = v then 1 else 0) * τ u v := fun u v => by
            calc B u v * τ u v + A u v * τ u v = (A u v + B u v) * τ u v := by ring
              _ = _ := by rw [hAB_off u v]; ring
          have hdiag_pick : ∀ u : α, (∑ v : α, (if u = v then (1 : ℝ) else 0) * τ u v) = τ u u := by
            intro u
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u), ite_eq_left rfl, one_mul]
            have h0 : ∑ v ∈ Finset.univ.erase u, (if u = v then (1 : ℝ) else 0) * τ u v = 0 :=
              Finset.sum_eq_zero fun v hv => by
                rw [ite_eq_right (Ne.symm (Finset.mem_erase.mp hv).1), zero_mul]
            rw [h0, add_zero]
          simp_rw [this, Finset.sum_sub_distrib, hdiag_pick]
        have hsum_τ : (∑ u : α, ∑ v : α, τ u v) = (∑ q : α, (G_B.degree q : ℝ) ^ 2) / (Δ : ℝ) := by
          dsimp [τ]
          simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
          congr 1

          calc (∑ u : α, ∑ v : α, ∑ q : α, B u q * B v q)
              = ∑ u : α, ∑ q : α, ∑ v : α, B u q * B v q :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ q : α, ∑ u : α, ∑ v : α, B u q * B v q := Finset.sum_comm
            _ = ∑ q : α, (G_B.degree q : ℝ) ^ 2 := by
                refine Finset.sum_congr rfl fun q _ => ?_
                have hsym : ∀ u v : α, B u q * B v q = B q u * B q v := fun u v => by
                  rw [hB_symm u q, hB_symm v q]
                simp_rw [hsym, ← Finset.mul_sum, ← Finset.sum_mul, hGB_deg q, sq]
        have hdiag_τ : (∑ u : α, τ u u) = (∑ u : α, ∑ q : α, B u q) / (Δ : ℝ) := by
          dsimp [τ]
          simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun q _ => ?_
          dsimp [B]; split_ifs <;> norm_num
        rw [← add_div, ← Finset.sum_add_distrib]
        simp_rw [← Finset.sum_add_distrib]
        rw [hsum_all, hsum_τ, hdiag_τ]
        field_simp [ne_of_gt hΔ_r]
      linarith [hC_ident]
    have hD_ind_nn : 0 ≤ D_ind := div_nonneg
      (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
        mul_nonneg (hA01 u v).1 (div_nonneg
          (Finset.sum_nonneg fun q _ => mul_nonneg (hB01 u q).1 (hB01 v q).1) (le_of_lt hΔ_r)))
      (le_of_lt hΔ2_r)
    have hD_ind_le : D_ind ≤ 1 - s - 1 / (Δ : ℝ) := by
      rw [← hsum_A_eq]
      dsimp [D_ind]
      apply div_le_div_of_nonneg_right _ (le_of_lt hΔ2_r)
      refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
      have hτ1 : τ u v ≤ 1 := by
        dsimp [τ]; rw [div_le_one hΔ_r]
        calc (∑ q : α, B u q * B v q) ≤ ∑ _q : α, (1 : ℝ) :=
              Finset.sum_le_sum fun q _ => mul_le_one_of_le_one (hB01 u q).2 (hB01 v q).1 (hB01 v q).2
          _ = (Δ : ℝ) := by rw [Finset.sum_const, Finset.card_univ, hα_card, nsmul_eq_mul, mul_one]
      exact le_trans (mul_le_mul_of_nonneg_left hτ1 (hA01 u v).1) (le_of_eq (mul_one _))
    have hu_diff_le : ((s - P2 - C) ^ 2 - D_ind ^ 2) / (1 - s) ≤ 2 / (Δ : ℝ) := by
      rw [← hD_ind_eq]
      have hnum : (D_ind + s / (Δ : ℝ)) ^ 2 - D_ind ^ 2 =
          (2 * D_ind + s / (Δ : ℝ)) * (s / (Δ : ℝ)) := by ring
      rw [hnum]
      have h2D_le : 2 * D_ind + s / (Δ : ℝ) ≤ 2 * (1 - s) := by
        have hs1 : s ≤ 1 := by linarith [div_pos zero_lt_one hΔ_r]
        have : s / (Δ : ℝ) ≤ 2 / (Δ : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) (le_of_lt hΔ_r)
        have h21 : 2 * (1 / (Δ : ℝ)) = 2 / (Δ : ℝ) := by ring
        linarith
      calc ((2 * D_ind + s / (Δ : ℝ)) * (s / (Δ : ℝ))) / (1 - s)
          ≤ ((2 * (1 - s)) * (s / (Δ : ℝ))) / (1 - s) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right h2D_le (by positivity)) (le_of_lt h1ms_pos)
        _ = 2 * s / (Δ : ℝ) := by field_simp [ne_of_gt h1ms_pos]
        _ ≤ 2 / (Δ : ℝ) := div_le_div_of_nonneg_right (by linarith [div_pos zero_lt_one hΔ_r]) (le_of_lt hΔ_r)
    have hst2_D : st2 ≤ s ^ 2 - D_ind ^ 2 / (1 - s) := by linarith
    have : s ^ 2 - D_ind ^ 2 / (1 - s) =
        s ^ 2 - (s - P2 - C) ^ 2 / (1 - s) + ((s - P2 - C) ^ 2 - D_ind ^ 2) / (1 - s) := by ring
    linarith
  -- Also `tB² ≤ s * st2 ≤ s³`, so `tB ≤ s^(3/2)`:
  have htB_rpow : tB ≤ s ^ ((3 : ℝ) / 2) := by
    rw [rpow_three_halves_eq_mul_sqrt hs_nn]
    -- Lagrange Cauchy–Schwarz `(∑ B * τ)² ≤ (∑ B) * (∑ B * τ²)`:
    let S_p := (Finset.univ : Finset (α × α))
    have hlag : 0 ≤ ∑ p ∈ S_p, ∑ q ∈ S_p,
        B p.1 p.2 * B q.1 q.2 * (τ p.1 p.2 - τ q.1 q.2) ^ 2 :=
      Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ =>
        mul_nonneg (mul_nonneg (hB01 p.1 p.2).1 (hB01 q.1 q.2).1) (sq_nonneg _)
    have hexp_l : (∑ p ∈ S_p, ∑ q ∈ S_p,
        B p.1 p.2 * B q.1 q.2 * (τ p.1 p.2 - τ q.1 q.2) ^ 2) =
        2 * ((∑ p ∈ S_p, B p.1 p.2) * (∑ q ∈ S_p, B q.1 q.2 * (τ q.1 q.2) ^ 2) -
          (∑ p ∈ S_p, B p.1 p.2 * τ p.1 p.2) ^ 2) := by
      have ht : ∀ p q : α × α,
          B p.1 p.2 * B q.1 q.2 * (τ p.1 p.2 - τ q.1 q.2) ^ 2 =
            (B p.1 p.2 * (τ p.1 p.2) ^ 2) * B q.1 q.2 +
            B p.1 p.2 * (B q.1 q.2 * (τ q.1 q.2) ^ 2) -
            2 * ((B p.1 p.2 * τ p.1 p.2) * (B q.1 q.2 * τ q.1 q.2)) := fun _ _ => by ring
      simp_rw [ht, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul]
      ring
    have hprod_p : ∀ f : α → α → ℝ, (∑ p ∈ S_p, f p.1 p.2) = ∑ u : α, ∑ v : α, f u v :=
      fun f => Fintype.sum_prod_type _
    rw [hprod_p (fun u v => B u v), hprod_p (fun u v => B u v * (τ u v) ^ 2),
      hprod_p (fun u v => B u v * τ u v)] at hexp_l
    have hcs_B : tB ^ 2 ≤ s * st2 := by
      dsimp [tB, s, st2]
      rw [div_pow, div_mul_div_comm, show ((Δ : ℝ) ^ 2) ^ 2 = (Δ : ℝ) ^ 2 * (Δ : ℝ) ^ 2 by ring]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    -- Also `st2 ≤ s²` (from `hst2_le` without `2/Δ` — wait: `hsplit_AB` inside `hst2_le` directly gave `st2 ≤ s²`! Let's prove `st2 ≤ s²` in 5 lines or note `(∑ τ²) ≤ Δ² s²`!):
    have hst2_s2 : st2 ≤ s ^ 2 := by
      have hτ_le_deg : ∀ u v : α, (τ u v) ^ 2 ≤
          ((∑ q : α, B u q) / (Δ : ℝ)) * ((∑ q : α, B v q) / (Δ : ℝ)) := by
        intro u v
        have h1 : τ u v ≤ (∑ q : α, B u q) / (Δ : ℝ) := by
          dsimp [τ]; apply div_le_div_of_nonneg_right _ (le_of_lt hΔ_r)
          refine Finset.sum_le_sum fun q _ => le_trans (mul_le_mul_of_nonneg_left (hB01 v q).2 (hB01 u q).1) (le_of_eq (mul_one _))
        have h2 : τ u v ≤ (∑ q : α, B v q) / (Δ : ℝ) := by
          dsimp [τ]; apply div_le_div_of_nonneg_right _ (le_of_lt hΔ_r)
          refine Finset.sum_le_sum fun q _ => le_trans (mul_le_mul_of_nonneg_right (hB01 u q).2 (hB01 v q).1) (le_of_eq (one_mul _))
        have h0 : 0 ≤ τ u v := div_nonneg (Finset.sum_nonneg fun q _ => mul_nonneg (hB01 u q).1 (hB01 v q).1) (le_of_lt hΔ_r)
        rw [sq]; exact mul_le_mul h1 h2 h0 (div_nonneg (Finset.sum_nonneg fun q _ => (hB01 u q).1) (le_of_lt hΔ_r))
      dsimp [st2]
      rw [div_le_iff₀ hΔ2_r]
      calc (∑ u : α, ∑ v : α, B u v * (τ u v) ^ 2)
          ≤ ∑ u : α, ∑ v : α, (τ u v) ^ 2 :=
            Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
              le_trans (mul_le_mul_of_nonneg_right (hB01 u v).2 (sq_nonneg _)) (le_of_eq (one_mul _))
        _ ≤ ∑ u : α, ∑ v : α, ((∑ q : α, B u q) / (Δ : ℝ)) * ((∑ q : α, B v q) / (Δ : ℝ)) :=
            Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hτ_le_deg u v
        _ = (∑ u : α, ((∑ q : α, B u q) / (Δ : ℝ))) * (∑ v : α, ((∑ q : α, B v q) / (Δ : ℝ))) := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        _ = ((∑ u : α, ∑ q : α, B u q) / (Δ : ℝ)) * ((∑ v : α, ∑ q : α, B v q) / (Δ : ℝ)) := by
            simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
        _ = s ^ 2 * (Δ : ℝ) ^ 2 := by dsimp [s]; field_simp [ne_of_gt hΔ_r]
    have htB_sq_le : tB ^ 2 ≤ (s * Real.sqrt s) ^ 2 := by
      have hrhs : (s * Real.sqrt s) ^ 2 = s ^ 3 := by
        calc (s * Real.sqrt s) ^ 2 = s ^ 2 * (Real.sqrt s) ^ 2 := by ring
          _ = s ^ 3 := by rw [Real.sq_sqrt hs_nn]; ring
      rw [hrhs]
      calc tB ^ 2 ≤ s * st2 := hcs_B
        _ ≤ s * s ^ 2 := mul_le_mul_of_nonneg_left hst2_s2 hs_nn
        _ = s ^ 3 := by ring
    by_contra hnot
    have hgt : s * Real.sqrt s < tB := lt_of_not_ge hnot
    have hnn : 0 ≤ s * Real.sqrt s := mul_nonneg hs_nn (Real.sqrt_nonneg s)
    have hle_abs : tB ≤ s * Real.sqrt s := by
      have htB_nn : 0 ≤ tB := div_nonneg
        (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
          mul_nonneg (hB01 u v).1
            (div_nonneg (Finset.sum_nonneg fun q _ => mul_nonneg (hB01 u q).1 (hB01 v q).1) (le_of_lt hΔ_r)))
        (le_of_lt hΔ2_r)
      have := Real.sqrt_le_sqrt htB_sq_le
      rwa [Real.sqrt_sq htB_nn, Real.sqrt_sq hnn] at this
    linarith
  -- Also Cauchy–Schwarz `C² ≤ s * sl2`:
  have hC_sq_le : C ^ 2 ≤ s * sl2 := by
    let S_p := (Finset.univ : Finset (α × α))
    have hlag : 0 ≤ ∑ p ∈ S_p, ∑ q ∈ S_p,
        B p.1 p.2 * B q.1 q.2 * (c p.1 p.2 - c q.1 q.2) ^ 2 :=
      Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ =>
        mul_nonneg (mul_nonneg (hB01 p.1 p.2).1 (hB01 q.1 q.2).1) (sq_nonneg _)
    have hexp_l : (∑ p ∈ S_p, ∑ q ∈ S_p,
        B p.1 p.2 * B q.1 q.2 * (c p.1 p.2 - c q.1 q.2) ^ 2) =
        2 * ((∑ p ∈ S_p, B p.1 p.2) * (∑ q ∈ S_p, B q.1 q.2 * (c q.1 q.2) ^ 2) -
          (∑ p ∈ S_p, B p.1 p.2 * c p.1 p.2) ^ 2) := by
      have ht : ∀ p q : α × α,
          B p.1 p.2 * B q.1 q.2 * (c p.1 p.2 - c q.1 q.2) ^ 2 =
            (B p.1 p.2 * (c p.1 p.2) ^ 2) * B q.1 q.2 +
            B p.1 p.2 * (B q.1 q.2 * (c q.1 q.2) ^ 2) -
            2 * ((B p.1 p.2 * c p.1 p.2) * (B q.1 q.2 * c q.1 q.2)) := fun _ _ => by ring
      simp_rw [ht, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul]
      ring
    have hprod_p : ∀ f : α → α → ℝ, (∑ p ∈ S_p, f p.1 p.2) = ∑ u : α, ∑ v : α, f u v :=
      fun f => Fintype.sum_prod_type _
    rw [hprod_p (fun u v => B u v), hprod_p (fun u v => B u v * (c u v) ^ 2),
      hprod_p (fun u v => B u v * c u v)] at hexp_l
    dsimp [C, s, sl2]
    rw [div_pow, div_mul_div_comm, show ((Δ : ℝ) ^ 2) ^ 2 = (Δ : ℝ) ^ 2 * (Δ : ℝ) ^ 2 by ring]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  -- Step 4: Verify `(τ u v, c u v) ∈ T` (`τ ≥ 0`, `c ≥ 0`, `τ + c ≤ 1`) for every `u, v : α`:
  have hτ_c_in_T : ∀ u v : α, 0 ≤ τ u v ∧ 0 ≤ c u v ∧ τ u v + c u v ≤ 1 := by
    intro u v
    refine ⟨div_nonneg (Finset.sum_nonneg fun q _ => mul_nonneg (hB01 u q).1 (hB01 v q).1) (le_of_lt hΔ_r),
            div_nonneg (Finset.sum_nonneg fun q _ => mul_nonneg (hA01 u q).1 (hA01 v q).1) (le_of_lt hΔ_r), ?_⟩
    dsimp [τ, c]
    rw [← add_div, div_le_one hΔ_r, ← Finset.sum_add_distrib]
    calc (∑ q : α, (B u q * B v q + A u q * A v q))
        ≤ ∑ _q : α, (1 : ℝ) := by
          refine Finset.sum_le_sum fun q _ => ?_
          dsimp [A, B]
          by_cases a1 : G_A.Adj u q <;> by_cases a2 : G_A.Adj v q <;>
          by_cases e1 : u = q <;> by_cases e2 : v = q <;> simp [a1, a2, e1, e2]
      _ = (Δ : ℝ) := by rw [Finset.sum_const, Finset.card_univ, hα_card, nsmul_eq_mul, mul_one]
  -- Deduce `s / 2 - tB / 6 + (1 / (2 Δ²)) ∑ B * F_ker ≥ prioSaving s - 1 / Δ`:
  let LHS_main : ℝ := s / 2 - tB / 6 + (1 / (2 * (Δ : ℝ) ^ 2)) * ∑ u : α, ∑ v : α, B u v * F_ker u v
  have hmain_ge_prio_s : prioSaving s - 1 / (Δ : ℝ) ≤ LHS_main := by
    unfold prioSaving
    have h1Δ_pos : 0 ≤ 1 / (Δ : ℝ) := by positivity
    have hLHS_half :
        LHS_main = s / 2 - tB / 6 + (1 / 2 : ℝ) * ((1 / (Δ : ℝ) ^ 2) * ∑ u : α, ∑ v : α, B u v * F_ker u v) := by
      dsimp only [LHS_main]; field_simp [ne_of_gt hΔ_r]
    have h2_1Δ : 2 / (Δ : ℝ) = 2 * (1 / (Δ : ℝ)) := by ring
    -- Branch 1: `cherryCancelBranch s ≤ LHS_main`:
    have hb1 : cherryCancelBranch s - 1 / (Δ : ℝ) ≤ LHS_main := by
      have hF1 : (1 / 3 : ℝ) * C - (121 / 378 : ℝ) * st2 ≤
          (1 / (Δ : ℝ) ^ 2) * ∑ u : α, ∑ v : α, B u v * F_ker u v := by
        dsimp [C, st2]
        have : (1 / 3 : ℝ) * ((∑ u : α, ∑ v : α, B u v * c u v) / (Δ : ℝ) ^ 2) -
            (121 / 378 : ℝ) * ((∑ u : α, ∑ v : α, B u v * (τ u v) ^ 2) / (Δ : ℝ) ^ 2) =
            (1 / (Δ : ℝ) ^ 2) * ∑ u : α, ∑ v : α,
              B u v * ((1 / 3 : ℝ) * c u v - (121 / 378 : ℝ) * (τ u v) ^ 2) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, mul_comm (B _ _) (1 / 3 : ℝ),
            mul_comm (B _ _) (121 / 378 : ℝ), mul_assoc, ← Finset.mul_sum]
          ring
        rw [this]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
        have ⟨h1, h2, h3⟩ := hτ_c_in_T u v
        exact mul_le_mul_of_nonneg_left (pointwise_pair_kernel_bounds h1 h2 h3).1 (hB01 u v).1
      -- Recall `st2 ≤ s²` (or `st2 ≤ s² + 2 / Δ` from `hst2_le`, where `(121 / 756) * (2 / Δ) < 1 / Δ`!):
      have hst2_easy : st2 ≤ s ^ 2 + 2 / (Δ : ℝ) := by
        have : 0 ≤ (s - P2 - C) ^ 2 / (1 - s) := div_nonneg (sq_nonneg _) (le_of_lt h1ms_pos)
        linarith [hst2_le]
      unfold cherryCancelBranch
      have htB_eq : tB = 2 * P2 - s + C := by linarith [hC_ident]
      linarith [hP2_le_AK, hLHS_half, h2_1Δ, h1Δ_pos]
    -- Branch 2: `reedBarrierBranch s - 1 / Δ ≤ LHS_main`:
    have hb2 : reedBarrierBranch s - 1 / (Δ : ℝ) ≤ LHS_main := by
      have hF2 : (-13 / 2000 : ℝ) * s + (138 / 2000 : ℝ) * tB + (575 / 2000 : ℝ) * C -
          (371 / 2000 : ℝ) * st2 ≤
          (1 / (Δ : ℝ) ^ 2) * ∑ u : α, ∑ v : α, B u v * F_ker u v := by
        dsimp [s, tB, C, st2]
        have hlhs_r : (-13 / 2000 : ℝ) * ((∑ u : α, ∑ v : α, B u v) / (Δ : ℝ) ^ 2) +
            (138 / 2000 : ℝ) * ((∑ u : α, ∑ v : α, B u v * τ u v) / (Δ : ℝ) ^ 2) +
            (575 / 2000 : ℝ) * ((∑ u : α, ∑ v : α, B u v * c u v) / (Δ : ℝ) ^ 2) -
            (371 / 2000 : ℝ) * ((∑ u : α, ∑ v : α, B u v * (τ u v) ^ 2) / (Δ : ℝ) ^ 2) =
            (1 / (Δ : ℝ) ^ 2) * ∑ u : α, ∑ v : α,
              B u v * ((-13 + 138 * τ u v + 575 * c u v - 371 * (τ u v) ^ 2) / 2000) := by
          have ht : ∀ u v : α,
              B u v * ((-13 + 138 * τ u v + 575 * c u v - 371 * (τ u v) ^ 2) / 2000) =
                (-13 / 2000 : ℝ) * B u v + (138 / 2000 : ℝ) * (B u v * τ u v) +
                (575 / 2000 : ℝ) * (B u v * c u v) - (371 / 2000 : ℝ) * (B u v * (τ u v) ^ 2) :=
            fun _ _ => by ring
          simp_rw [ht, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
          ring
        rw [hlhs_r]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
        have ⟨h1, h2, h3⟩ := hτ_c_in_T u v
        exact mul_le_mul_of_nonneg_left (pointwise_pair_kernel_bounds h1 h2 h3).2.1 (hB01 u v).1
      -- Substitute `u_val = s - P2 - C`, `tB = P2 - u_val`, `C = s - P2 - u_val`, and `st2 ≤ s² - u_val² / (1 - s) + 2 / Δ`:
      set u_val : ℝ := s - P2 - C
      have htB_u : tB = P2 - u_val := by unfold u_val; linarith [hC_ident]
      have hC_u : C = s - P2 - u_val := by unfold u_val; ring
      -- Complete the square in `u_val`:
      -- `-(139 / 12000) * u_val + (371 / 4000) * u_val² / (1 - s) ≥ -(19321 / 53424000) * (1 - s)`:
      have hsq_u : -(19321 / 53424000 : ℝ) * (1 - s) ≤
          -(139 / 12000 : ℝ) * u_val + (371 / 4000 : ℝ) * (u_val ^ 2 / (1 - s)) := by
        have h1ms_ne := ne_of_gt h1ms_pos
        have hid : (-(139 / 12000 : ℝ) * u_val + (371 / 4000 : ℝ) * (u_val ^ 2 / (1 - s))) -
            (-(19321 / 53424000 : ℝ) * (1 - s)) =
            ((371 / 4000 : ℝ) / (1 - s)) * (u_val - (139 / 2226 : ℝ) * (1 - s)) ^ 2 := by
          field_simp [h1ms_ne]; ring
        have : 0 ≤ ((371 / 4000 : ℝ) / (1 - s)) * (u_val - (139 / 2226 : ℝ) * (1 - s)) ^ 2 := by
          positivity
        linarith
      have hst2_u : st2 ≤ s ^ 2 - u_val ^ 2 / (1 - s) + 2 / (Δ : ℝ) := hst2_le
      unfold reedBarrierBranch
      linarith [hP2_le_AK, hLHS_half, h2_1Δ, h1Δ_pos]
    -- Branch 3: `hjkPlusBranch s - 1 / Δ ≤ LHS_main`:
    have hb3 : hjkPlusBranch s - 1 / (Δ : ℝ) ≤ LHS_main := by
      have hF3 : (7 / 18 : ℝ) * sl2 ≤ (1 / (Δ : ℝ) ^ 2) * ∑ u : α, ∑ v : α, B u v * F_ker u v := by
        dsimp [sl2]
        have : (7 / 18 : ℝ) * ((∑ u : α, ∑ v : α, B u v * (c u v) ^ 2) / (Δ : ℝ) ^ 2) =
            (1 / (Δ : ℝ) ^ 2) * ∑ u : α, ∑ v : α, B u v * ((7 / 18 : ℝ) * (c u v) ^ 2) := by
          simp_rw [← mul_assoc, mul_comm (B _ _) (7 / 18 : ℝ), mul_assoc, ← Finset.mul_sum]; ring
        rw [this]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
        have ⟨h1, h2, h3⟩ := hτ_c_in_T u v
        exact mul_le_mul_of_nonneg_left (pointwise_pair_kernel_bounds h1 h2 h3).2.2 (hB01 u v).1
      -- Note `s ≤ 1 → C² ≤ s * sl2 ≤ sl2`!
      have hs_le_one : s ≤ 1 := by linarith [div_pos zero_lt_one hΔ_r]
      have hsl2_nn : 0 ≤ sl2 := div_nonneg
        (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
          mul_nonneg (hB01 u v).1 (sq_nonneg _)) (le_of_lt hΔ2_r)
      have hC2_le_sl2 : C ^ 2 ≤ sl2 :=
        le_trans hC_sq_le (le_trans (mul_le_mul_of_nonneg_right hs_le_one hsl2_nn) (le_of_eq (one_mul _)))
      -- Let `g_C := max 0 (s - 2 * akDensityEnv s + s^(3/2))`:
      set g_C : ℝ := max 0 (s - 2 * akDensityEnv s + s ^ ((3 : ℝ) / 2))
      have hg_C_nn : 0 ≤ g_C := le_max_left _ _
      have hg_C_le1 : g_C ≤ 1 := by
        dsimp only [g_C]; apply max_le (by norm_num)
        have : s ^ ((3 : ℝ) / 2) ≤ akDensityEnv s := le_max_left _ _
        have : 0 ≤ s ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hs_nn _
        linarith
      -- Split on `δ := s^(3/2) - tB ≥ g_C / 2` vs `δ ≤ g_C / 2`:
      have hboost : (7 / 144 : ℝ) * g_C ^ 2 ≤ (s ^ ((3 : ℝ) / 2) - tB) / 6 + (7 / 36 : ℝ) * C ^ 2 := by
        rcases le_total (g_C / 2) (s ^ ((3 : ℝ) / 2) - tB) with hbig | hsmall
        · have h1 : (7 / 144 : ℝ) * g_C ^ 2 ≤ g_C / 12 := by
            have hsq_le : g_C ^ 2 ≤ g_C := by
              rw [sq]; exact mul_le_of_le_one_right hg_C_nn hg_C_le1
            have : (7 / 144 : ℝ) * g_C ^ 2 ≤ (7 / 144 : ℝ) * g_C :=
              mul_le_mul_of_nonneg_left hsq_le (by norm_num)
            linarith
          have h2 : 0 ≤ (7 / 36 : ℝ) * C ^ 2 := by positivity
          linarith
        · have hC_ge : g_C / 2 ≤ C := by
            dsimp only [g_C] at hsmall ⊢
            rcases le_or_gt (s - 2 * akDensityEnv s + s ^ ((3 : ℝ) / 2)) 0 with hnp | hp
            · rw [max_eq_left hnp]
              have : 0 ≤ C := div_nonneg (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
                mul_nonneg (hB01 u v).1 (hτ_c_in_T u v).2.1) (le_of_lt hΔ2_r)
              linarith
            · rw [max_eq_right (le_of_lt hp)] at hsmall ⊢
              linarith [hC_ident, hP2_le_AK]
          have hC_sq_ge : (g_C / 2) ^ 2 ≤ C ^ 2 := sq_le_sq_of_nonneg (by positivity) hC_ge
          have : 0 ≤ (s ^ ((3 : ℝ) / 2) - tB) / 6 := by linarith [htB_rpow]
          linarith
      unfold hjkPlusBranch hjkSaving
      change s / 2 - s ^ ((3 : ℝ) / 2) / 6 + (7 / 144 : ℝ) * g_C ^ 2 - 1 / (Δ : ℝ) ≤ LHS_main
      linarith [hLHS_half, hF3, hC2_le_sl2, hboost, h1Δ_pos]
    have hmax123 : max (cherryCancelBranch s) (max (reedBarrierBranch s) (hjkPlusBranch s)) ≤
        LHS_main + 1 / (Δ : ℝ) :=
      max_le (by linarith) (max_le (by linarith) (by linarith))
    linarith
  exact hmain_ge_prio_s

private lemma ep_minus_et_ge_kernel
    {α : Type*} [Fintype α] [DecidableEq α]
    (G_A : SimpleGraph α) [DecidableRel G_A.Adj] {Δ : ℕ} (hΔ : 4 ≤ Δ)
    (hα_card : Fintype.card α = Δ) {err_pair err_trip : ℝ}
    (herr_p_nn : 0 ≤ err_pair) (herr_t_nn : 0 ≤ err_trip) :
    let A : α → α → ℝ := fun u v => if G_A.Adj u v then 1 else 0
    let B : α → α → ℝ := fun u v => if u ≠ v ∧ ¬ G_A.Adj u v then 1 else 0
    let c : α → α → ℝ := fun u v => (∑ q : α, A u q * A v q) / (Δ : ℝ)
    let τ : α → α → ℝ := fun u v => (∑ q : α, B u q * B v q) / (Δ : ℝ)
    let s : ℝ := (∑ u : α, ∑ v : α, B u v) / (Δ : ℝ) ^ 2
    let tB : ℝ := (∑ u : α, ∑ v : α, B u v * τ u v) / (Δ : ℝ) ^ 2
    let F_ker : α → α → ℝ := fun u v =>
      ((25 - 29 * τ u v + 4 * (τ u v) ^ 2) / 27) * (c u v / (2 - c u v))
    (s / 2 - tB / 6 + (1 / (2 * (Δ : ℝ) ^ 2)) * ∑ u : α, ∑ v : α, B u v * F_ker u v) -
      (err_pair / 2 + err_trip / 6 + 3 / (2 * (Δ : ℝ))) ≤
      (1 / 2 : ℝ) * (∑ u : α, ∑ v : α, B u v * ((1 / (Δ : ℝ) ^ 2) * (2 / (2 - c u v) - err_pair))) -
      (1 / 6 : ℝ) * ((1 / (Δ : ℝ) ^ 2) * ∑ u : α, ∑ v : α, B u v *
        (τ u v * (1 + err_trip) +
          3 * (c u v / (2 - c u v)) * ((2 + 29 * τ u v - 4 * (τ u v) ^ 2) / 27 + 3 / (Δ : ℝ)))) := by
  intro A B c τ s tB F_ker
  have hΔ_r : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  have hΔ2_r : (0 : ℝ) < (Δ : ℝ) ^ 2 := by positivity
  have hA01 : ∀ u v, 0 ≤ A u v ∧ A u v ≤ 1 := fun u v => by
    dsimp only [A]; split_ifs <;> constructor <;> norm_num
  have hB01 : ∀ u v, 0 ≤ B u v ∧ B u v ≤ 1 := fun u v => by
    dsimp only [B]; split_ifs <;> constructor <;> norm_num
  have hs_le1 : s ≤ 1 := by
    dsimp only [s]; rw [div_le_one hΔ2_r]
    calc (∑ u : α, ∑ v : α, B u v)
        ≤ ∑ _u : α, ∑ _v : α, (1 : ℝ) :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => (hB01 u v).2
      _ = (Δ : ℝ) ^ 2 := by simp [Finset.sum_const, Finset.card_univ, hα_card, nsmul_eq_mul, sq]
  have htB_le1 : tB ≤ 1 := by
    dsimp only [tB]; rw [div_le_one hΔ2_r]
    calc (∑ u : α, ∑ v : α, B u v * τ u v)
        ≤ ∑ _u : α, ∑ _v : α, (1 : ℝ) := by
          refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
          have hτ1 : τ u v ≤ 1 := by
            dsimp only [τ]; rw [div_le_one hΔ_r]
            calc (∑ q : α, B u q * B v q) ≤ ∑ _q : α, (1 : ℝ) :=
                  Finset.sum_le_sum fun q _ => mul_le_one_of_le_one (hB01 u q).2 (hB01 v q).1 (hB01 v q).2
              _ = (Δ : ℝ) := by rw [Finset.sum_const, Finset.card_univ, hα_card, nsmul_eq_mul, mul_one]
          have hτ0 : 0 ≤ τ u v := div_nonneg
            (Finset.sum_nonneg fun q _ => mul_nonneg (hB01 u q).1 (hB01 v q).1) (le_of_lt hΔ_r)
          exact mul_le_one_of_le_one (hB01 u v).2 hτ0 hτ1
      _ = (Δ : ℝ) ^ 2 := by simp [Finset.sum_const, Finset.card_univ, hα_card, nsmul_eq_mul, sq]
  have hpoint_alg : ∀ u v : α,
      (1 / 2 : ℝ) * (B u v * ((1 / (Δ : ℝ) ^ 2) * (2 / (2 - c u v) - err_pair))) -
      (1 / 6 : ℝ) * ((1 / (Δ : ℝ) ^ 2) * (B u v *
        (τ u v * (1 + err_trip) +
          3 * (c u v / (2 - c u v)) * ((2 + 29 * τ u v - 4 * (τ u v) ^ 2) / 27 + 3 / (Δ : ℝ))))) =
      (1 / (2 * (Δ : ℝ) ^ 2)) * B u v -
      (1 / (6 * (Δ : ℝ) ^ 2)) * (B u v * τ u v) +
      (1 / (2 * (Δ : ℝ) ^ 2)) * (B u v * F_ker u v) -
      ((err_pair / (2 * (Δ : ℝ) ^ 2)) * B u v +
       (err_trip / (6 * (Δ : ℝ) ^ 2)) * (B u v * τ u v) +
       (3 / (2 * (Δ : ℝ) ^ 3)) * (B u v * (c u v / (2 - c u v)))) := by
    intro u v
    have hc_le1 : c u v ≤ 1 := by
      dsimp only [c]; rw [div_le_one hΔ_r]
      calc (∑ q : α, A u q * A v q) ≤ ∑ _q : α, (1 : ℝ) :=
            Finset.sum_le_sum fun q _ => mul_le_one_of_le_one (hA01 u q).2 (hA01 v q).1 (hA01 v q).2
        _ = (Δ : ℝ) := by rw [Finset.sum_const, Finset.card_univ, hα_card, nsmul_eq_mul, mul_one]
    have h2mc_ne : 2 - c u v ≠ 0 := by linarith
    dsimp only [F_ker]
    field_simp [ne_of_gt hΔ_r, h2mc_ne]
    ring
  have herr1 : (err_pair / (2 * (Δ : ℝ) ^ 2)) * (∑ u : α, ∑ v : α, B u v) ≤ err_pair / 2 := by
    have hsumB : (∑ u : α, ∑ v : α, B u v) = s * (Δ : ℝ) ^ 2 := by
      dsimp only [s]; exact (div_mul_cancel₀ _ (ne_of_gt hΔ2_r)).symm
    rw [hsumB]
    have : (err_pair / (2 * (Δ : ℝ) ^ 2)) * (s * (Δ : ℝ) ^ 2) = (err_pair / 2) * s := by
      field_simp [ne_of_gt hΔ2_r]
    rw [this]
    exact mul_le_of_le_one_right (div_nonneg herr_p_nn zero_le_two) hs_le1
  have herr2 : (err_trip / (6 * (Δ : ℝ) ^ 2)) * (∑ u : α, ∑ v : α, B u v * τ u v) ≤ err_trip / 6 := by
    have hsum_tB : (∑ u : α, ∑ v : α, B u v * τ u v) = tB * (Δ : ℝ) ^ 2 := by
      dsimp only [tB]; exact (div_mul_cancel₀ _ (ne_of_gt hΔ2_r)).symm
    rw [hsum_tB]
    have : (err_trip / (6 * (Δ : ℝ) ^ 2)) * (tB * (Δ : ℝ) ^ 2) = (err_trip / 6) * tB := by
      field_simp [ne_of_gt hΔ2_r]
    rw [this]
    exact mul_le_of_le_one_right (div_nonneg herr_t_nn (by norm_num)) htB_le1
  have herr3 : (3 / (2 * (Δ : ℝ) ^ 3)) * (∑ u : α, ∑ v : α, B u v * (c u v / (2 - c u v))) ≤
      3 / (2 * (Δ : ℝ)) := by
    have hw_le1 : ∀ u v : α, B u v * (c u v / (2 - c u v)) ≤ 1 := by
      intro u v
      have hc1 : c u v ≤ 1 := by
        dsimp only [c]; rw [div_le_one hΔ_r]
        calc (∑ q : α, A u q * A v q) ≤ ∑ _q : α, (1 : ℝ) :=
              Finset.sum_le_sum fun q _ => mul_le_one_of_le_one (hA01 u q).2 (hA01 v q).1 (hA01 v q).2
          _ = (Δ : ℝ) := by rw [Finset.sum_const, Finset.card_univ, hα_card, nsmul_eq_mul, mul_one]
      have hw1 : c u v / (2 - c u v) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hc0 : 0 ≤ c u v / (2 - c u v) :=
        div_nonneg (div_nonneg (Finset.sum_nonneg fun q _ => mul_nonneg (hA01 u q).1 (hA01 v q).1) (le_of_lt hΔ_r)) (by linarith)
      exact mul_le_one_of_le_one (hB01 u v).2 hc0 hw1
    have hsum_w1 : (∑ u : α, ∑ v : α, B u v * (c u v / (2 - c u v))) ≤ (Δ : ℝ) ^ 2 := by
      calc (∑ u : α, ∑ v : α, B u v * (c u v / (2 - c u v)))
          ≤ ∑ _u : α, ∑ _v : α, (1 : ℝ) :=
            Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hw_le1 u v
        _ = (Δ : ℝ) ^ 2 := by simp [Finset.sum_const, Finset.card_univ, hα_card, nsmul_eq_mul, sq]
    calc (3 / (2 * (Δ : ℝ) ^ 3)) * (∑ u : α, ∑ v : α, B u v * (c u v / (2 - c u v)))
        ≤ (3 / (2 * (Δ : ℝ) ^ 3)) * (Δ : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hsum_w1 (by positivity)
      _ = 3 / (2 * (Δ : ℝ)) := by field_simp [ne_of_gt hΔ_r]
  have hlhs_expand :
      (1 / 2 : ℝ) * (∑ u : α, ∑ v : α, B u v * ((1 / (Δ : ℝ) ^ 2) * (2 / (2 - c u v) - err_pair))) -
      (1 / 6 : ℝ) * ((1 / (Δ : ℝ) ^ 2) * ∑ u : α, ∑ v : α, B u v *
        (τ u v * (1 + err_trip) +
          3 * (c u v / (2 - c u v)) * ((2 + 29 * τ u v - 4 * (τ u v) ^ 2) / 27 + 3 / (Δ : ℝ)))) =
      (s / 2 - tB / 6 + (1 / (2 * (Δ : ℝ) ^ 2)) * ∑ u : α, ∑ v : α, B u v * F_ker u v) -
      ((err_pair / (2 * (Δ : ℝ) ^ 2)) * (∑ u : α, ∑ v : α, B u v) +
       (err_trip / (6 * (Δ : ℝ) ^ 2)) * (∑ u : α, ∑ v : α, B u v * τ u v) +
       (3 / (2 * (Δ : ℝ) ^ 3)) * (∑ u : α, ∑ v : α, B u v * (c u v / (2 - c u v)))) := by
    dsimp only [s, tB]
    have h1 :
        (1 / 2 : ℝ) * (∑ u : α, ∑ v : α, B u v * ((1 / (Δ : ℝ) ^ 2) * (2 / (2 - c u v) - err_pair))) -
        (1 / 6 : ℝ) * ((1 / (Δ : ℝ) ^ 2) * ∑ u : α, ∑ v : α, B u v *
          (τ u v * (1 + err_trip) +
            3 * (c u v / (2 - c u v)) * ((2 + 29 * τ u v - 4 * (τ u v) ^ 2) / 27 + 3 / (Δ : ℝ)))) =
        ∑ u : α, ∑ v : α,
          ((1 / 2 : ℝ) * (B u v * ((1 / (Δ : ℝ) ^ 2) * (2 / (2 - c u v) - err_pair))) -
           (1 / 6 : ℝ) * ((1 / (Δ : ℝ) ^ 2) * (B u v *
             (τ u v * (1 + err_trip) +
               3 * (c u v / (2 - c u v)) * ((2 + 29 * τ u v - 4 * (τ u v) ^ 2) / 27 + 3 / (Δ : ℝ)))))) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have h2 :
        ((∑ u : α, ∑ v : α, B u v) / (Δ : ℝ) ^ 2 / 2 -
         (∑ u : α, ∑ v : α, B u v * τ u v) / (Δ : ℝ) ^ 2 / 6 +
         (1 / (2 * (Δ : ℝ) ^ 2)) * ∑ u : α, ∑ v : α, B u v * F_ker u v) -
        ((err_pair / (2 * (Δ : ℝ) ^ 2)) * (∑ u : α, ∑ v : α, B u v) +
         (err_trip / (6 * (Δ : ℝ) ^ 2)) * (∑ u : α, ∑ v : α, B u v * τ u v) +
         (3 / (2 * (Δ : ℝ) ^ 3)) * (∑ u : α, ∑ v : α, B u v * (c u v / (2 - c u v)))) =
        ∑ u : α, ∑ v : α,
          ((1 / (2 * (Δ : ℝ) ^ 2)) * B u v -
           (1 / (6 * (Δ : ℝ) ^ 2)) * (B u v * τ u v) +
           (1 / (2 * (Δ : ℝ) ^ 2)) * (B u v * F_ker u v) -
           ((err_pair / (2 * (Δ : ℝ) ^ 2)) * B u v +
            (err_trip / (6 * (Δ : ℝ) ^ 2)) * (B u v * τ u v) +
            (3 / (2 * (Δ : ℝ) ^ 3)) * (B u v * (c u v / (2 - c u v))))) := by
      have div_eq1 : (∑ u : α, ∑ v : α, B u v) / (Δ : ℝ) ^ 2 / 2 =
          (1 / (2 * (Δ : ℝ) ^ 2)) * ∑ u : α, ∑ v : α, B u v := by ring
      have div_eq2 : (∑ u : α, ∑ v : α, B u v * τ u v) / (Δ : ℝ) ^ 2 / 6 =
          (1 / (6 * (Δ : ℝ) ^ 2)) * ∑ u : α, ∑ v : α, B u v * τ u v := by ring
      rw [div_eq1, div_eq2]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    rw [h1, h2]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hpoint_alg u v
  rw [hlhs_expand]
  linarith

private lemma sparse_compl_density_ge
    {α : Type*} [Fintype α] [DecidableEq α]
    (G_A : SimpleGraph α) [DecidableRel G_A.Adj] {Δ : ℕ} (hΔ : 4 ≤ Δ)
    (hα_card : Fintype.card α = Δ) {σ : ℝ} (hσ1 : σ ≤ 1)
    (hA_le : (∑ u : α, ∑ v : α, (if G_A.Adj u v then (1 : ℝ) else 0)) ≤
      (1 - σ) * ((Δ : ℝ) * ((Δ : ℝ) - 1))) :
    let B : α → α → ℝ := fun u v => if u ≠ v ∧ ¬ G_A.Adj u v then 1 else 0
    let s : ℝ := (∑ u : α, ∑ v : α, B u v) / (Δ : ℝ) ^ 2
    σ - 1 / (Δ : ℝ) ≤ s := by
  intro B s
  let A : α → α → ℝ := fun u v => if G_A.Adj u v then 1 else 0
  have hΔ_r : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  have hΔ2_r : (0 : ℝ) < (Δ : ℝ) ^ 2 := by positivity
  have hAB_tot : (∑ u : α, ∑ v : α, A u v) + s * (Δ : ℝ) ^ 2 = (Δ : ℝ) * ((Δ : ℝ) - 1) := by
    have hs_mul : s * (Δ : ℝ) ^ 2 = ∑ u : α, ∑ v : α, B u v := by
      dsimp only [s]; exact div_mul_cancel₀ _ (ne_of_gt hΔ2_r)
    rw [hs_mul, ← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib]
    have hAB_off : ∀ u v : α, A u v + B u v = if u = v then 0 else 1 := by
      intro u v; dsimp only [A, B]
      by_cases h2 : u = v
      · subst h2; simp
      · by_cases h1 : G_A.Adj u v <;> simp [h1, h2]
    simp_rw [hAB_off]
    have : ∀ u : α, (∑ v : α, if u = v then (0 : ℝ) else 1) = (Δ : ℝ) - 1 := by
      intro u
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u), ite_eq_left rfl, zero_add]
      have hc : ∀ v ∈ Finset.univ.erase u, (if u = v then (0 : ℝ) else 1) = 1 := fun v hv =>
        ite_eq_right (Ne.symm (Finset.mem_erase.mp hv).1)
      rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u),
        Finset.card_univ, hα_card, nsmul_eq_mul, mul_one,
        Nat.cast_sub (show 1 ≤ Δ by omega), Nat.cast_one]
    simp_rw [this, Finset.sum_const, Finset.card_univ, hα_card, nsmul_eq_mul]
  change (∑ u : α, ∑ v : α, A u v) ≤ _ at hA_le
  have hs_prod : σ * ((Δ : ℝ) * ((Δ : ℝ) - 1)) ≤ s * (Δ : ℝ) ^ 2 := by linarith
  rw [← div_le_iff₀ hΔ2_r] at hs_prod
  have hdiv_eq : σ * ((Δ : ℝ) * ((Δ : ℝ) - 1)) / (Δ : ℝ) ^ 2 = σ * (1 - 1 / (Δ : ℝ)) := by
    field_simp [ne_of_gt hΔ_r]
  rw [hdiv_eq] at hs_prod
  have : σ - 1 / (Δ : ℝ) ≤ σ * (1 - 1 / (Δ : ℝ)) := by
    have h1 : σ * (1 - 1 / (Δ : ℝ)) - (σ - 1 / (Δ : ℝ)) = (1 - σ) / (Δ : ℝ) := by ring
    have h2 : 0 ≤ (1 - σ) / (Δ : ℝ) := div_nonneg (by linarith) (le_of_lt hΔ_r)
    linarith
  linarith

private lemma triple_sum_le_pair_kernel
    {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {Δ k Q : ℕ}
    (hΔ : 4 ≤ Δ) (hk : 4 ≤ k) (hQ : 4 ≤ Q)
    (r : W) (hreg : H.IsRegularOfDegree Δ) (hno : NoOutsideCommonNeighbor H r) :
    let γ : ℝ := (Δ : ℝ) / (k : ℝ)
    let Nr : Finset W := H.neighborFinset r
    let Vr := {u : W // u ∈ Nr}
    let A : Vr → Vr → ℝ := fun u v => if H.Adj u.1 v.1 then 1 else 0
    let B : Vr → Vr → ℝ := fun u v => if u ≠ v ∧ ¬ H.Adj u.1 v.1 then 1 else 0
    let c : Vr → Vr → ℝ := fun u v => (∑ q : Vr, A u q * A v q) / (Δ : ℝ)
    let τ : Vr → Vr → ℝ := fun u v => (∑ q : Vr, B u q * B v q) / (Δ : ℝ)
    let err_trip : ℝ := 24 * γ / (Δ : ℝ) + 3 * γ ^ 3 / (Q : ℝ)
    (∑ u ∈ Nr, ∑ v ∈ Nr, ∑ w ∈ Nr,
      (if u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ ¬ H.Adj u v ∧ ¬ H.Adj u w ∧ ¬ H.Adj v w then (1 : ℝ) else 0) *
        unifProb (fun ω : PrioritySpace W k Q =>
          inIndepSet H ω u ∧ inIndepSet H ω v ∧ inIndepSet H ω w)) ≤
      (1 / (Δ : ℝ) ^ 2) * ∑ u : Vr, ∑ v : Vr, B u v *
        (τ u v * (1 + err_trip) +
          3 * (c u v / (2 - c u v)) * ((2 + 29 * τ u v - 4 * (τ u v) ^ 2) / 27 + 3 / (Δ : ℝ))) := by
  have _ : Nonempty (PriorityCoord k Q) := nonempty_priorityCoord (by omega) (by omega)
  intro γ Nr Vr A B c τ err_trip
  have hNr_card : Nr.card = Δ := by
    change (H.neighborFinset r).card = Δ
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg r]
  have hΔ_r : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  have hVr_card : Fintype.card Vr = Δ := by rw [Fintype.card_coe, hNr_card]
  have hA01 : ∀ u v, 0 ≤ A u v ∧ A u v ≤ 1 := fun u v => by
    dsimp only [A]; split_ifs <;> constructor <;> norm_num
  have hB01 : ∀ u v, 0 ≤ B u v ∧ B u v ≤ 1 := fun u v => by
    dsimp only [B]; split_ifs <;> constructor <;> norm_num
  have hB_symm : ∀ u v, B u v = B v u := fun u v => by
    dsimp only [B]
    by_cases hne : u = v
    · subst hne; simp
    · have hne' : v ≠ u := Ne.symm hne
      by_cases hadj : H.Adj u.1 v.1
      · have hadj' : H.Adj v.1 u.1 := H.adj_symm hadj
        simp [hne, hne', hadj, hadj']
      · have hnadj' : ¬ H.Adj v.1 u.1 := fun h => hadj (H.adj_symm h)
        simp [hne, hne', hadj, hnadj']
  have hc_eq_card : ∀ u v : Vr,
      c u v = (((Nr ∩ (H.neighborFinset u.1 ∩ H.neighborFinset v.1)).card : ℕ) : ℝ) / (Δ : ℝ) := by
    intro u v
    dsimp only [c]
    congr 1
    have hterm : ∀ q : Vr, A u q * A v q =
        if q.1 ∈ H.neighborFinset u.1 ∩ H.neighborFinset v.1 then 1 else 0 := by
      intro q
      dsimp only [A]
      by_cases h1 : H.Adj u.1 q.1 <;> by_cases h2 : H.Adj v.1 q.1 <;>
        simp [h1, h2, H.mem_neighborFinset]
    simp_rw [hterm]
    rw [Finset.sum_boole]
    congr 1
    refine Finset.card_bij (fun (q : Vr) _ => q.1)
      (fun q hq => Finset.mem_inter.mpr ⟨q.2, (Finset.mem_filter.mp hq).2⟩)
      (fun a _ b _ h => Subtype.ext h)
      (fun x hx => ⟨⟨x, (Finset.mem_inter.mp hx).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp hx).2⟩, rfl⟩)
  -- Triple sum upper bound via `triple_inIndepSet_prob_le` + `delta8_triple_to_pair_le`:
  have htriple_each : ∀ u v w : Vr,
      B u v * B u w * B v w *
        unifProb (fun ω : PrioritySpace W k Q =>
          inIndepSet H ω u.1 ∧ inIndepSet H ω v.1 ∧ inIndepSet H ω w.1) ≤
      B u v * B u w * B v w * ((1 / (Δ : ℝ) ^ 3) *
        (1 +
          (c u v / (2 - c u v)) * (2 + 29 * (τ u v + 2 / (Δ : ℝ)) - 4 * (τ u v + 2 / (Δ : ℝ)) ^ 2) /
            (27 * (τ u v + 2 / (Δ : ℝ))) +
          (c u w / (2 - c u w)) * (2 + 29 * (τ u w + 2 / (Δ : ℝ)) - 4 * (τ u w + 2 / (Δ : ℝ)) ^ 2) /
            (27 * (τ u w + 2 / (Δ : ℝ))) +
          (c v w / (2 - c v w)) * (2 + 29 * (τ v w + 2 / (Δ : ℝ)) - 4 * (τ v w + 2 / (Δ : ℝ)) ^ 2) /
            (27 * (τ v w + 2 / (Δ : ℝ))) +
          err_trip)) := by
    intro u v w
    by_cases h3 : (u ≠ v ∧ ¬ H.Adj u.1 v.1) ∧ (u ≠ w ∧ ¬ H.Adj u.1 w.1) ∧ (v ≠ w ∧ ¬ H.Adj v.1 w.1)
    · rcases h3 with ⟨⟨huv, hna_uv⟩, ⟨huw, hna_uw⟩, ⟨hvw, hna_vw⟩⟩
      have hB_prod : B u v * B u w * B v w = 1 := by
        dsimp [B]; rw [ite_eq_left ⟨huv, hna_uv⟩, ite_eq_left ⟨huw, hna_uw⟩, ite_eq_left ⟨hvw, hna_vw⟩]; ring
      rw [hB_prod, one_mul, one_mul]
      have htr_le := triple_inIndepSet_prob_le (Q := Q) H hΔ hk (by omega) r u.1 v.1 w.1 hreg hno
        u.2 v.2 w.2 (fun h => huv (Subtype.ext h)) (fun h => huw (Subtype.ext h))
        (fun h => hvw (Subtype.ext h)) hna_uv hna_uw hna_vw
      dsimp only at htr_le
      -- Build the 8 atom proportions of `Vr` according to `(H.Adj u.1 q.1, H.Adj v.1 q.1, H.Adj w.1 q.1)`:
      let atom (bu bv bw : Bool) : ℝ :=
        (((Finset.univ.filter (fun q : Vr =>
          decide (H.Adj u.1 q.1) = bu ∧ decide (H.Adj v.1 q.1) = bv ∧
            decide (H.Adj w.1 q.1) = bw)).card : ℕ) : ℝ) / (Δ : ℝ)
      have hatom_nn : ∀ b1 b2 b3, 0 ≤ atom b1 b2 b3 := fun _ _ _ => by dsimp [atom]; positivity
      have hatom000_pos : 0 < atom false false false := by
        dsimp [atom]
        apply div_pos _ hΔ_r
        rw [Nat.cast_pos, Finset.card_pos]
        refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩⟩
        have h2 : ¬ H.Adj v.1 u.1 := fun h => hna_uv (H.adj_symm h)
        have h3' : ¬ H.Adj w.1 u.1 := fun h => hna_uw (H.adj_symm h)
        simp [h2, h3']
      have hatom_sum :
          atom false false false + atom false false true + atom false true false +
          atom false true true + atom true false false + atom true false true +
          atom true true false + atom true true true = 1 := by
        have hpoint8 : ∀ q : Vr,
            (if decide (H.Adj u.1 q.1) = false ∧ decide (H.Adj v.1 q.1) = false ∧ decide (H.Adj w.1 q.1) = false then (1 : ℝ) else 0) +
            (if decide (H.Adj u.1 q.1) = false ∧ decide (H.Adj v.1 q.1) = false ∧ decide (H.Adj w.1 q.1) = true then (1 : ℝ) else 0) +
            (if decide (H.Adj u.1 q.1) = false ∧ decide (H.Adj v.1 q.1) = true ∧ decide (H.Adj w.1 q.1) = false then (1 : ℝ) else 0) +
            (if decide (H.Adj u.1 q.1) = false ∧ decide (H.Adj v.1 q.1) = true ∧ decide (H.Adj w.1 q.1) = true then (1 : ℝ) else 0) +
            (if decide (H.Adj u.1 q.1) = true ∧ decide (H.Adj v.1 q.1) = false ∧ decide (H.Adj w.1 q.1) = false then (1 : ℝ) else 0) +
            (if decide (H.Adj u.1 q.1) = true ∧ decide (H.Adj v.1 q.1) = false ∧ decide (H.Adj w.1 q.1) = true then (1 : ℝ) else 0) +
            (if decide (H.Adj u.1 q.1) = true ∧ decide (H.Adj v.1 q.1) = true ∧ decide (H.Adj w.1 q.1) = false then (1 : ℝ) else 0) +
            (if decide (H.Adj u.1 q.1) = true ∧ decide (H.Adj v.1 q.1) = true ∧ decide (H.Adj w.1 q.1) = true then (1 : ℝ) else 0) = 1 := by
          intro q
          cases decide (H.Adj u.1 q.1) <;>
          cases decide (H.Adj v.1 q.1) <;>
          cases decide (H.Adj w.1 q.1) <;> simp
        dsimp [atom]
        simp_rw [← Finset.sum_boole, ← add_div, ← Finset.sum_add_distrib, hpoint8]
        rw [Finset.sum_const, Finset.card_univ, hVr_card, nsmul_eq_mul, mul_one,
          div_self (ne_of_gt hΔ_r)]
      -- Match `l1, l2, l3, p111, t1, t2, t3` with `c` and `τ + 2/Δ`:
      have hl_match :
          atom true true false + atom true true true = c u v ∧
          atom true false true + atom true true true = c u w ∧
          atom false true true + atom true true true = c v w ∧
          atom true true true =
            (((Nr ∩ (H.neighborFinset u.1 ∩ H.neighborFinset v.1 ∩ H.neighborFinset w.1)).card : ℕ) : ℝ) /
              (Δ : ℝ) := by
        have hpoint_l1 : ∀ q : Vr,
            (if decide (H.Adj u.1 q.1) = true ∧ decide (H.Adj v.1 q.1) = true ∧
              decide (H.Adj w.1 q.1) = false then (1 : ℝ) else 0) +
            (if decide (H.Adj u.1 q.1) = true ∧ decide (H.Adj v.1 q.1) = true ∧
              decide (H.Adj w.1 q.1) = true then (1 : ℝ) else 0) = A u q * A v q := by
          intro q; dsimp [A]
          by_cases h1 : H.Adj u.1 q.1 <;> by_cases h2 : H.Adj v.1 q.1 <;>
          by_cases h3' : H.Adj w.1 q.1 <;> simp [h1, h2, h3']
        have hpoint_l2 : ∀ q : Vr,
            (if decide (H.Adj u.1 q.1) = true ∧ decide (H.Adj v.1 q.1) = false ∧
              decide (H.Adj w.1 q.1) = true then (1 : ℝ) else 0) +
            (if decide (H.Adj u.1 q.1) = true ∧ decide (H.Adj v.1 q.1) = true ∧
              decide (H.Adj w.1 q.1) = true then (1 : ℝ) else 0) = A u q * A w q := by
          intro q; dsimp [A]
          by_cases h1 : H.Adj u.1 q.1 <;> by_cases h2 : H.Adj v.1 q.1 <;>
          by_cases h3' : H.Adj w.1 q.1 <;> simp [h1, h2, h3']
        have hpoint_l3 : ∀ q : Vr,
            (if decide (H.Adj u.1 q.1) = false ∧ decide (H.Adj v.1 q.1) = true ∧
              decide (H.Adj w.1 q.1) = true then (1 : ℝ) else 0) +
            (if decide (H.Adj u.1 q.1) = true ∧ decide (H.Adj v.1 q.1) = true ∧
              decide (H.Adj w.1 q.1) = true then (1 : ℝ) else 0) = A v q * A w q := by
          intro q; dsimp [A]
          by_cases h1 : H.Adj u.1 q.1 <;> by_cases h2 : H.Adj v.1 q.1 <;>
          by_cases h3' : H.Adj w.1 q.1 <;> simp [h1, h2, h3']
        refine ⟨?_, ?_, ?_, ?_⟩
        · dsimp [atom, c]
          simp_rw [← Finset.sum_boole, ← add_div, ← Finset.sum_add_distrib, hpoint_l1]
        · dsimp [atom, c]
          simp_rw [← Finset.sum_boole, ← add_div, ← Finset.sum_add_distrib, hpoint_l2]
        · dsimp [atom, c]
          simp_rw [← Finset.sum_boole, ← add_div, ← Finset.sum_add_distrib, hpoint_l3]
        · dsimp [atom]
          congr 1; congr 1
          refine Finset.card_bij (fun (q : Vr) _ => q.1)
            (fun q hq => by
              rcases (Finset.mem_filter.mp hq).2 with ⟨h1, h2, h3'⟩
              simp only [decide_eq_true_eq] at h1 h2 h3'
              exact Finset.mem_inter.mpr ⟨q.2, Finset.mem_inter.mpr
                ⟨Finset.mem_inter.mpr ⟨(H.mem_neighborFinset _ _).mpr h1,
                  (H.mem_neighborFinset _ _).mpr h2⟩, (H.mem_neighborFinset _ _).mpr h3'⟩⟩)
            (fun a _ b _ h => Subtype.ext h)
            (fun x hx => by
              rcases Finset.mem_inter.mp hx with ⟨hxNr, hx123⟩
              rcases Finset.mem_inter.mp hx123 with ⟨hx12, hx3⟩
              rcases Finset.mem_inter.mp hx12 with ⟨hx1, hx2⟩
              refine ⟨⟨x, hxNr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
              simp [(H.mem_neighborFinset _ _).mp hx1, (H.mem_neighborFinset _ _).mp hx2,
                (H.mem_neighborFinset _ _).mp hx3])
      have ht_match : ∀ (a b : Vr), a ≠ b → ¬ H.Adj a.1 b.1 →
          (∑ q : Vr, if ¬ H.Adj a.1 q.1 ∧ ¬ H.Adj b.1 q.1 then (1 : ℝ) else 0) / (Δ : ℝ) =
            τ a b + 2 / (Δ : ℝ) := by
        intro a b hab_ne hab_na
        dsimp [τ]
        rw [← add_div]
        congr 1
        have hsplit_ab : ∀ q : Vr,
            (if ¬ H.Adj a.1 q.1 ∧ ¬ H.Adj b.1 q.1 then (1 : ℝ) else 0) =
              B a q * B b q + (if q = a then 1 else 0) + (if q = b then 1 else 0) := by
          intro q
          dsimp [B]
          by_cases hqa : q = a
          · subst hqa
            have h2 : ¬ H.Adj b.1 q.1 := fun h => hab_na (H.adj_symm h)
            simp [h2, hab_ne]
          · by_cases hqb : q = b
            · subst hqb
              have h1 : ¬ H.Adj a.1 q.1 := hab_na
              simp [h1, hqa]
            · have haq : a ≠ q := Ne.symm hqa
              have hbq : b ≠ q := Ne.symm hqb
              by_cases h1 : H.Adj a.1 q.1 <;> by_cases h2 : H.Adj b.1 q.1 <;>
                simp [hqa, hqb, haq, hbq, h1, h2]
        have hsum_single : ∀ x : Vr, (∑ q : Vr, if q = x then (1 : ℝ) else 0) = 1 := by
          intro x
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x), ite_eq_left rfl]
          have h0 : ∑ q ∈ Finset.univ.erase x, (if q = x then (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun q hq => ite_eq_right (Finset.mem_erase.mp hq).1
          rw [h0, add_zero]
        simp_rw [hsplit_ab, Finset.sum_add_distrib, hsum_single a, hsum_single b]
        ring
      have ht1_eq : atom false false false + atom false false true = τ u v + 2 / (Δ : ℝ) := by
        rw [← ht_match u v huv hna_uv]
        dsimp [atom]
        simp_rw [← Finset.sum_boole, ← add_div, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases h1 : H.Adj u.1 q.1 <;> by_cases h2 : H.Adj v.1 q.1 <;>
        by_cases h3' : H.Adj w.1 q.1 <;> simp [h1, h2, h3']
      have ht2_eq : atom false false false + atom false true false = τ u w + 2 / (Δ : ℝ) := by
        rw [← ht_match u w huw hna_uw]
        dsimp [atom]
        simp_rw [← Finset.sum_boole, ← add_div, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases h1 : H.Adj u.1 q.1 <;> by_cases h2 : H.Adj v.1 q.1 <;>
        by_cases h3' : H.Adj w.1 q.1 <;> simp [h1, h2, h3']
      have ht3_eq : atom false false false + atom true false false = τ v w + 2 / (Δ : ℝ) := by
        rw [← ht_match v w hvw hna_vw]
        dsimp [atom]
        simp_rw [← Finset.sum_boole, ← add_div, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases h1 : H.Adj u.1 q.1 <;> by_cases h2 : H.Adj v.1 q.1 <;>
        by_cases h3' : H.Adj w.1 q.1 <;> simp [h1, h2, h3']
      have hdelta8 := delta8_triple_to_pair_le hatom000_pos (hatom_nn _ _ _) (hatom_nn _ _ _)
        (hatom_nn _ _ _) (hatom_nn _ _ _) (hatom_nn _ _ _) (hatom_nn _ _ _) (hatom_nn _ _ _)
        hatom_sum
      dsimp only at hdelta8
      rw [hl_match.1, hl_match.2.1, hl_match.2.2.1, hl_match.2.2.2, ht1_eq, ht2_eq, ht3_eq] at hdelta8
      rw [← hc_eq_card u v, ← hc_eq_card u w, ← hc_eq_card v w] at htr_le
      refine le_trans htr_le ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      dsimp only [err_trip]
      linarith
    · have hB0 : B u v * B u w * B v w = 0 := by
        dsimp [B]
        by_cases h1 : u ≠ v ∧ ¬ H.Adj u.1 v.1
        · by_cases h2 : u ≠ w ∧ ¬ H.Adj u.1 w.1
          · have h3' : ¬ (v ≠ w ∧ ¬ H.Adj v.1 w.1) := fun hc => h3 ⟨h1, h2, hc⟩
            simp [h1, h2, h3']
          · simp [h1, h2]
        · simp [h1]
      rw [hB0, zero_mul, zero_mul]
  -- Sum `htriple_each` over `(u, v, w) : Vr × Vr × Vr` and simplify by symmetry across the 3 pairs!
  have htriple_sum_le :
      (∑ u ∈ Nr, ∑ v ∈ Nr, ∑ w ∈ Nr,
        (if u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ ¬ H.Adj u v ∧ ¬ H.Adj u w ∧ ¬ H.Adj v w then (1 : ℝ) else 0) *
          unifProb (fun ω : PrioritySpace W k Q =>
            inIndepSet H ω u ∧ inIndepSet H ω v ∧ inIndepSet H ω w)) ≤
      (1 / (Δ : ℝ) ^ 2) * ∑ u : Vr, ∑ v : Vr, B u v *
        (τ u v * (1 + err_trip) +
          3 * (c u v / (2 - c u v)) *
            ((2 + 29 * τ u v - 4 * (τ u v) ^ 2) / 27 + 3 / (Δ : ℝ))) := by
    have hlhs_Vr :
        (∑ u ∈ Nr, ∑ v ∈ Nr, ∑ w ∈ Nr,
          (if u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ ¬ H.Adj u v ∧ ¬ H.Adj u w ∧ ¬ H.Adj v w then (1 : ℝ) else 0) *
            unifProb (fun ω : PrioritySpace W k Q =>
              inIndepSet H ω u ∧ inIndepSet H ω v ∧ inIndepSet H ω w)) =
        ∑ u : Vr, ∑ v : Vr, ∑ w : Vr,
          B u v * B u w * B v w *
            unifProb (fun ω : PrioritySpace W k Q =>
              inIndepSet H ω u.1 ∧ inIndepSet H ω v.1 ∧ inIndepSet H ω w.1) := by
      rw [← Finset.sum_attach Nr, ← Finset.univ_eq_attach]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_attach Nr, ← Finset.univ_eq_attach]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.sum_attach Nr, ← Finset.univ_eq_attach]
      refine Finset.sum_congr rfl fun w _ => ?_
      congr 1
      dsimp [B]
      have he1 : (u ≠ v) ↔ (u.1 ≠ v.1) := not_congr Subtype.ext_iff
      have he2 : (u ≠ w) ↔ (u.1 ≠ w.1) := not_congr Subtype.ext_iff
      have he3 : (v ≠ w) ↔ (v.1 ≠ w.1) := not_congr Subtype.ext_iff
      simp only [he1, he2, he3]
      by_cases p1 : u.1 ≠ v.1 ∧ ¬ H.Adj u.1 v.1
      · by_cases p2 : u.1 ≠ w.1 ∧ ¬ H.Adj u.1 w.1
        · by_cases p3 : v.1 ≠ w.1 ∧ ¬ H.Adj v.1 w.1
          · rw [ite_eq_left ⟨p1.1, p2.1, p3.1, p1.2, p2.2, p3.2⟩,
              ite_eq_left p1, ite_eq_left p2, ite_eq_left p3]; ring
          · rw [ite_eq_right (fun h => p3 ⟨h.2.2.1, h.2.2.2.2.2⟩), ite_eq_right p3, mul_zero]
        · rw [ite_eq_right (fun h => p2 ⟨h.2.1, h.2.2.2.2.1⟩), ite_eq_right p2, mul_zero, zero_mul]
      · rw [ite_eq_right (fun h => p1 ⟨h.1, h.2.2.2.1⟩), ite_eq_right p1, zero_mul, zero_mul]
    rw [hlhs_Vr]
    refine le_trans (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
      Finset.sum_le_sum fun w _ => htriple_each u v w) ?_
    -- Symmetrize the 3 pair terms `(u, v)`, `(u, w)`, `(v, w)` under `∑ u, ∑ v, ∑ w, B u v * B u w * B v w * ...`:
    let φ_pair (a b : Vr) : ℝ :=
      (c a b / (2 - c a b)) *
        (2 + 29 * (τ a b + 2 / (Δ : ℝ)) - 4 * (τ a b + 2 / (Δ : ℝ)) ^ 2) /
          (27 * (τ a b + 2 / (Δ : ℝ)))
    have hsymm_uw :
        (∑ u : Vr, ∑ v : Vr, ∑ w : Vr, B u v * B u w * B v w * φ_pair u w) =
          ∑ u : Vr, ∑ v : Vr, ∑ w : Vr, B u v * B u w * B v w * φ_pair u v := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => ?_
      rw [hB_symm w v]; ring
    have hsymm_vw :
        (∑ u : Vr, ∑ v : Vr, ∑ w : Vr, B u v * B u w * B v w * φ_pair v w) =
          ∑ u : Vr, ∑ v : Vr, ∑ w : Vr, B u v * B u w * B v w * φ_pair u v := by
      rw [Finset.sum_comm]
      calc
        (∑ v : Vr, ∑ u : Vr, ∑ w : Vr, B u v * B u w * B v w * φ_pair v w)
            = ∑ v : Vr, ∑ w : Vr, ∑ u : Vr, B u v * B u w * B v w * φ_pair v w :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ u : Vr, ∑ v : Vr, ∑ w : Vr, B u v * B u w * B v w * φ_pair u v := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
                Finset.sum_congr rfl fun q _ => ?_
              rw [hB_symm q a, hB_symm q b]; ring
    have hsum_w : ∀ u v : Vr, (∑ w : Vr, B u w * B v w) = (Δ : ℝ) * τ u v := by
      intro u v; dsimp [τ]; exact (mul_div_cancel₀ _ (ne_of_gt hΔ_r)).symm
    have hexpand_rhs :
        (∑ u : Vr, ∑ v : Vr, ∑ w : Vr,
          B u v * B u w * B v w * ((1 / (Δ : ℝ) ^ 3) *
            (1 + φ_pair u v + φ_pair u w + φ_pair v w + err_trip))) =
        (1 / (Δ : ℝ) ^ 2) * ∑ u : Vr, ∑ v : Vr, B u v *
          (τ u v * (1 + err_trip) + 3 * τ u v * φ_pair u v) := by
      have hlin : ∀ u v w : Vr,
          B u v * B u w * B v w * ((1 / (Δ : ℝ) ^ 3) *
            (1 + φ_pair u v + φ_pair u w + φ_pair v w + err_trip)) =
          (1 / (Δ : ℝ) ^ 3) * (B u v * B u w * B v w * (1 + err_trip)) +
          (1 / (Δ : ℝ) ^ 3) * (B u v * B u w * B v w * φ_pair u v) +
          (1 / (Δ : ℝ) ^ 3) * (B u v * B u w * B v w * φ_pair u w) +
          (1 / (Δ : ℝ) ^ 3) * (B u v * B u w * B v w * φ_pair v w) := fun _ _ _ => by ring
      simp_rw [hlin, Finset.sum_add_distrib, ← Finset.mul_sum, hsymm_uw, hsymm_vw]
      have hcoll : ∀ (f : Vr → Vr → ℝ),
          (∑ u : Vr, ∑ v : Vr, ∑ w : Vr, B u v * B u w * B v w * f u v) =
            (Δ : ℝ) * ∑ u : Vr, ∑ v : Vr, B u v * τ u v * f u v := by
        intro f
        have : ∀ u v : Vr,
            (∑ w : Vr, B u v * B u w * B v w * f u v) =
              (Δ : ℝ) * (B u v * τ u v * f u v) := by
          intro u v
          calc (∑ w : Vr, B u v * B u w * B v w * f u v)
              = (B u v * f u v) * ∑ w : Vr, B u w * B v w := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => by ring
            _ = (Δ : ℝ) * (B u v * τ u v * f u v) := by rw [hsum_w u v]; ring
        simp_rw [this, ← Finset.mul_sum]
      rw [hcoll (fun _ _ => 1 + err_trip), hcoll φ_pair]
      have hΔ_ne := ne_of_gt hΔ_r
      have hcombine : ∀ u v : Vr,
          B u v * (τ u v * (1 + err_trip) + 3 * τ u v * φ_pair u v) =
            B u v * τ u v * (1 + err_trip) + 3 * (B u v * τ u v * φ_pair u v) := fun _ _ => by ring
      simp_rw [hcombine, Finset.sum_add_distrib, ← Finset.mul_sum]
      field_simp [hΔ_ne]
      have hcomm1 : (∑ x : Vr, ∑ x_1 : Vr, (1 + err_trip) * B x x_1 * τ x x_1) =
          ∑ x : Vr, ∑ x_1 : Vr, B x x_1 * τ x x_1 * (1 + err_trip) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [hcomm1]
      ring
    rw [hexpand_rhs]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    apply mul_le_mul_of_nonneg_left _ (hB01 u v).1
    -- Bound `τ u v * φ_pair u v ≤ (c u v / (2 - c u v)) * ((2 + 29 * τ u v - 4 * τ u v ^ 2) / 27 + 3 / Δ)`:
    have hτ_nn : 0 ≤ τ u v := div_nonneg
      (Finset.sum_nonneg fun q _ => mul_nonneg (hB01 u q).1 (hB01 v q).1) (le_of_lt hΔ_r)
    have hτ_le1 : τ u v ≤ 1 := by
      dsimp [τ]
      rw [div_le_one hΔ_r]
      calc (∑ q : Vr, B u q * B v q) ≤ ∑ _q : Vr, (1 : ℝ) :=
            Finset.sum_le_sum fun q _ => mul_le_one_of_le_one (hB01 u q).2 (hB01 v q).1 (hB01 v q).2
        _ = (Δ : ℝ) := by rw [Finset.sum_const, Finset.card_univ, hVr_card, nsmul_eq_mul, mul_one]
    have hc_nn : 0 ≤ c u v := div_nonneg
      (Finset.sum_nonneg fun q _ => mul_nonneg (hA01 u q).1 (hA01 v q).1) (le_of_lt hΔ_r)
    have hc_le1 : c u v ≤ 1 := by
      dsimp [c]
      rw [div_le_one hΔ_r]
      calc (∑ q : Vr, A u q * A v q) ≤ ∑ _q : Vr, (1 : ℝ) :=
            Finset.sum_le_sum fun q _ => mul_le_one_of_le_one (hA01 u q).2 (hA01 v q).1 (hA01 v q).2
        _ = (Δ : ℝ) := by rw [Finset.sum_const, Finset.card_univ, hVr_card, nsmul_eq_mul, mul_one]
    have hw_nn : 0 ≤ c u v / (2 - c u v) := div_nonneg hc_nn (by linarith)
    have ht_pos : 0 < τ u v + 2 / (Δ : ℝ) := by positivity
    have hg_pos : 0 ≤ 2 + 29 * (τ u v + 2 / (Δ : ℝ)) - 4 * (τ u v + 2 / (Δ : ℝ)) ^ 2 := by
      have ht_le2 : τ u v + 2 / (Δ : ℝ) ≤ 2 := by
        have : 2 / (Δ : ℝ) ≤ 1 := (div_le_one hΔ_r).mpr (by exact_mod_cast (show 2 ≤ Δ by omega))
        linarith
      set t := τ u v + 2 / (Δ : ℝ)
      have hid : 2 + 29 * t - 4 * t ^ 2 = 2 + t * (29 - 4 * t) := by ring
      rw [hid]
      exact add_nonneg zero_le_two (mul_nonneg (le_of_lt ht_pos) (by linarith))
    have hratio_le1 : τ u v / (τ u v + 2 / (Δ : ℝ)) ≤ 1 :=
      (div_le_one ht_pos).mpr (by linarith [div_pos ( zero_lt_two ) hΔ_r])
    have hg_shift :
        (2 + 29 * (τ u v + 2 / (Δ : ℝ)) - 4 * (τ u v + 2 / (Δ : ℝ)) ^ 2) / 27 ≤
          (2 + 29 * τ u v - 4 * (τ u v) ^ 2) / 27 + 3 / (Δ : ℝ) := by
      have hdiff : (2 + 29 * (τ u v + 2 / (Δ : ℝ)) - 4 * (τ u v + 2 / (Δ : ℝ)) ^ 2) -
          (2 + 29 * τ u v - 4 * (τ u v) ^ 2) =
          (58 - 16 * τ u v - 16 / (Δ : ℝ)) / (Δ : ℝ) := by ring
      have hnum58 : 58 - 16 * τ u v - 16 / (Δ : ℝ) ≤ 81 := by
        have : 0 ≤ 16 / (Δ : ℝ) := by positivity
        linarith
      have h58 : (58 - 16 * τ u v - 16 / (Δ : ℝ)) / (Δ : ℝ) ≤ 81 / (Δ : ℝ) :=
        div_le_div_of_nonneg_right hnum58 (le_of_lt hΔ_r)
      have h81 : (81 / (Δ : ℝ)) / 27 = 3 / (Δ : ℝ) := by ring
      linarith
    have hphi_bound : τ u v * φ_pair u v ≤
        (c u v / (2 - c u v)) * ((2 + 29 * τ u v - 4 * (τ u v) ^ 2) / 27 + 3 / (Δ : ℝ)) := by
      dsimp [φ_pair]
      have hrew : τ u v * ((c u v / (2 - c u v)) *
          (2 + 29 * (τ u v + 2 / (Δ : ℝ)) - 4 * (τ u v + 2 / (Δ : ℝ)) ^ 2) /
            (27 * (τ u v + 2 / (Δ : ℝ)))) =
          (c u v / (2 - c u v)) *
            ((τ u v / (τ u v + 2 / (Δ : ℝ))) *
              ((2 + 29 * (τ u v + 2 / (Δ : ℝ)) - 4 * (τ u v + 2 / (Δ : ℝ)) ^ 2) / 27)) := by
        field_simp [ne_of_gt ht_pos]
      rw [hrew]
      apply mul_le_mul_of_nonneg_left _ hw_nn
      calc
        (τ u v / (τ u v + 2 / (Δ : ℝ))) *
            ((2 + 29 * (τ u v + 2 / (Δ : ℝ)) - 4 * (τ u v + 2 / (Δ : ℝ)) ^ 2) / 27)
            ≤ 1 * ((2 + 29 * (τ u v + 2 / (Δ : ℝ)) - 4 * (τ u v + 2 / (Δ : ℝ)) ^ 2) / 27) :=
              mul_le_mul_of_nonneg_right hratio_le1 (by positivity)
        _ ≤ (2 + 29 * τ u v - 4 * (τ u v) ^ 2) / 27 + 3 / (Δ : ℝ) := by linarith
    linarith
  exact htriple_sum_le

/-- Core graph-moment assembly: on any `Δ`-regular graph `H` (`Δ ≥ 4`) satisfying
`NoOutsideCommonNeighbor H r` whose neighborhood `H[N_H(r)]` has at most
`(1 - σ) * Δ * (Δ - 1) / 2` edges (`σ ∈ [0, 1]`), for `k ≥ 4`, `Q ≥ 4` with `2 * γ ≤ Q`
(`γ = Δ / k`),
`unifProb (indepNhbdNonempty H r) ≤ Finset.expect Finset.univ (indepNhbdCount H r) - prioSaving σ + err`,
where `err = 4 * γ² / Δ + 3 * γ / Q + 2 * exp(-γ / 3) + 4 * γ / Δ + γ³ / (2 * Q) + 6 / Δ`. -/
theorem indepNhbdNonempty_le_expect_sub_prioSaving_of_noOutside
    {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {Δ k Q : ℕ} {σ : ℝ}
    (hΔ : 4 ≤ Δ) (hk : 4 ≤ k) (hQ : 4 ≤ Q)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (r : W) (hreg : H.IsRegularOfDegree Δ) (hno : NoOutsideCommonNeighbor H r)
    (hsparse : (((H.induce (H.neighborSet r)).edgeFinset.card : ℕ) : ℝ) ≤
      (1 - σ) * ((Δ : ℝ) * ((Δ : ℝ) - 1) / 2))
    (h2γQ : 2 * ((Δ : ℝ) / (k : ℝ)) ≤ (Q : ℝ)) :
    let γ : ℝ := (Δ : ℝ) / (k : ℝ)
    unifProb (fun ω : PrioritySpace W k Q => indepNhbdNonempty H r ω) ≤
      Finset.expect Finset.univ (fun ω : PrioritySpace W k Q => indepNhbdCount H r ω) -
        prioSaving σ +
        (4 * γ ^ 2 / (Δ : ℝ) + 3 * γ / (Q : ℝ) + 2 * Real.exp (-(γ / 3)) +
          4 * γ / (Δ : ℝ) + γ ^ 3 / (2 * (Q : ℝ)) + 6 / (Δ : ℝ)) := by
  have _ : Nonempty (PriorityCoord k Q) := nonempty_priorityCoord (by omega) (by omega)
  intro γ
  let Nr : Finset W := H.neighborFinset r
  have hNr_card : Nr.card = Δ := by
    change (H.neighborFinset r).card = Δ
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg r]
  have hΔ_r : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  have hΔ2_r : (0 : ℝ) < (Δ : ℝ) ^ 2 := by positivity
  have hΔ3_r : (0 : ℝ) < (Δ : ℝ) ^ 3 := by positivity
  -- Work on the finite type `Vr := {u : W // u ∈ Nr}` of cardinality `Δ ≥ 4`:
  let Vr := {u : W // u ∈ Nr}
  have hVr_card : Fintype.card Vr = Δ := by
    rw [Fintype.card_coe, hNr_card]
  have hVr_nonempty : Nonempty Vr := by
    rcases Finset.card_pos.mp (by rw [hNr_card]; omega) with ⟨u0, hu0⟩
    exact ⟨⟨u0, hu0⟩⟩
  -- Kernels `A` (edges in `H[Nr]`) and `B` (distinct non-edges in `H[Nr]`):
  let A : Vr → Vr → ℝ := fun u v => if H.Adj u.1 v.1 then 1 else 0
  let B : Vr → Vr → ℝ := fun u v => if u ≠ v ∧ ¬ H.Adj u.1 v.1 then 1 else 0
  let c : Vr → Vr → ℝ := fun u v => (∑ q : Vr, A u q * A v q) / (Δ : ℝ)
  let τ : Vr → Vr → ℝ := fun u v => (∑ q : Vr, B u q * B v q) / (Δ : ℝ)
  have hA01 : ∀ u v, 0 ≤ A u v ∧ A u v ≤ 1 := fun u v => by
    dsimp [A]; split_ifs <;> constructor <;> norm_num
  have hB01 : ∀ u v, 0 ≤ B u v ∧ B u v ≤ 1 := fun u v => by
    dsimp [B]; split_ifs <;> constructor <;> norm_num
  have hB_symm : ∀ u v, B u v = B v u := fun u v => by
    dsimp [B]
    by_cases hne : u = v
    · subst hne; simp
    · have hne' : v ≠ u := Ne.symm hne
      by_cases hadj : H.Adj u.1 v.1
      · have hadj' : H.Adj v.1 u.1 := H.adj_symm hadj
        simp [hne, hne', hadj, hadj']
      · have hnadj' : ¬ H.Adj v.1 u.1 := fun h => hadj (H.adj_symm h)
        simp [hne, hne', hadj, hnadj']
  have hc_eq_card : ∀ u v : Vr,
      c u v = (((Nr ∩ (H.neighborFinset u.1 ∩ H.neighborFinset v.1)).card : ℕ) : ℝ) / (Δ : ℝ) := by
    intro u v
    dsimp [c]
    congr 1
    have hterm : ∀ q : Vr, A u q * A v q =
        if q.1 ∈ H.neighborFinset u.1 ∩ H.neighborFinset v.1 then 1 else 0 := by
      intro q
      dsimp [A]
      by_cases h1 : H.Adj u.1 q.1 <;> by_cases h2 : H.Adj v.1 q.1 <;>
        simp [h1, h2, H.mem_neighborFinset]
    simp_rw [hterm]
    rw [Finset.sum_boole]
    congr 1
    refine Finset.card_bij (fun (q : Vr) _ => q.1)
      (fun q hq => Finset.mem_inter.mpr ⟨q.2, (Finset.mem_filter.mp hq).2⟩)
      (fun a _ b _ h => Subtype.ext h)
      (fun x hx => ⟨⟨x, (Finset.mem_inter.mp hx).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp hx).2⟩, rfl⟩)
  -- Step 1: Apply Bonferroni + finite pair/triple moment bounds:
  have hbonf := unifProb_indepNhbdNonempty_le_bonferroni (k := k) (Q := Q) H r
  dsimp only at hbonf
  change unifProb (fun ω : PrioritySpace W k Q => indepNhbdNonempty H r ω) ≤
      Finset.expect Finset.univ (fun ω : PrioritySpace W k Q => indepNhbdCount H r ω) -
      (1 / 2 : ℝ) * ∑ u ∈ Nr, ∑ v ∈ Nr, _ +
      (1 / 6 : ℝ) * ∑ u ∈ Nr, ∑ v ∈ Nr, ∑ w ∈ Nr, _ at hbonf
  -- Rewrite sums over `Nr` as sums over `Vr`:
  let err_pair : ℝ := 8 * γ ^ 2 / (Δ : ℝ) + 6 * γ / (Q : ℝ) + 4 * Real.exp (-(γ / 3))
  let err_trip : ℝ := 24 * γ / (Δ : ℝ) + 3 * γ ^ 3 / (Q : ℝ)
  have hpair_sum_ge :
      (∑ u : Vr, ∑ v : Vr, B u v * ((1 / (Δ : ℝ) ^ 2) * (2 / (2 - c u v) - err_pair))) ≤
        ∑ u ∈ Nr, ∑ v ∈ Nr,
          (if u ≠ v ∧ ¬ H.Adj u v then (1 : ℝ) else 0) *
            unifProb (fun ω : PrioritySpace W k Q => inIndepSet H ω u ∧ inIndepSet H ω v) := by
    rw [← Finset.sum_attach Nr, ← Finset.univ_eq_attach]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [← Finset.sum_attach Nr, ← Finset.univ_eq_attach]
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases hB : u ≠ v ∧ ¬ H.Adj u.1 v.1
    · have hu_ne_v : u.1 ≠ v.1 := fun h => hB.1 (Subtype.ext h)
      have hB1 : B u v = 1 := ite_eq_left hB
      have hif1 : (if u.1 ≠ v.1 ∧ ¬ H.Adj u.1 v.1 then (1 : ℝ) else 0) = 1 :=
        ite_eq_left ⟨hu_ne_v, hB.2⟩
      rw [hB1, hif1, one_mul, one_mul, hc_eq_card u v]
      exact pair_inIndepSet_prob_ge H (by omega) (by omega) hQ r u.1 v.1 hreg hno u.2 v.2
        hu_ne_v hB.2 h2γQ
    · have hB0 : B u v = 0 := ite_eq_right hB
      have hif0 : (if u.1 ≠ v.1 ∧ ¬ H.Adj u.1 v.1 then (1 : ℝ) else 0) = 0 :=
        ite_eq_right (fun ⟨h1, h2⟩ => hB ⟨fun h => h1 (congrArg Subtype.val h), h2⟩)
      rw [hB0, hif0, zero_mul, zero_mul]
  have htriple_sum_le :
      (∑ u ∈ Nr, ∑ v ∈ Nr, ∑ w ∈ Nr,
        (if u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ ¬ H.Adj u v ∧ ¬ H.Adj u w ∧ ¬ H.Adj v w then (1 : ℝ) else 0) *
          unifProb (fun ω : PrioritySpace W k Q =>
            inIndepSet H ω u ∧ inIndepSet H ω v ∧ inIndepSet H ω w)) ≤
        (1 / (Δ : ℝ) ^ 2) * ∑ u : Vr, ∑ v : Vr, B u v *
          (τ u v * (1 + err_trip) +
            3 * (c u v / (2 - c u v)) * ((2 + 29 * τ u v - 4 * (τ u v) ^ 2) / 27 + 3 / (Δ : ℝ))) :=
    triple_sum_le_pair_kernel H hΔ hk hQ r hreg hno
  -- Step 2-4: Apply `ep_minus_et_ge_kernel` and `neighborhood_complement_kernel_ge_prioSaving` on `G_Vr`:
  let G_Vr : SimpleGraph Vr := finsetInducedGraph H Nr
  let s : ℝ := (∑ u : Vr, ∑ v : Vr, B u v) / (Δ : ℝ) ^ 2
  let tB : ℝ := (∑ u : Vr, ∑ v : Vr, B u v * τ u v) / (Δ : ℝ) ^ 2
  let F_ker (u v : Vr) : ℝ :=
    ((25 - 29 * τ u v + 4 * (τ u v) ^ 2) / 27) * (c u v / (2 - c u v))
  have hs_nn : 0 ≤ s := div_nonneg
    (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => (hB01 u v).1) (le_of_lt hΔ2_r)
  have hs_le1_sub : s ≤ 1 - 1 / (Δ : ℝ) := by
    dsimp only [s]; rw [div_le_iff₀ hΔ2_r]
    have hdiag0 : ∀ u : Vr, B u u = 0 := fun u => by simp [B]
    have hsum_le : (∑ u : Vr, ∑ v : Vr, B u v) ≤ (Δ : ℝ) * ((Δ : ℝ) - 1) := by
      calc (∑ u : Vr, ∑ v : Vr, B u v)
          ≤ ∑ u : Vr, ∑ v ∈ Finset.univ.erase u, (1 : ℝ) := by
            refine Finset.sum_le_sum fun u _ => ?_
            rw [← Finset.add_sum_erase Finset.univ (fun v => B u v) (Finset.mem_univ u),
              hdiag0 u, zero_add]
            exact Finset.sum_le_sum fun v _ => (hB01 u v).2
        _ = (Δ : ℝ) * ((Δ : ℝ) - 1) := by
            have hinner : ∀ u : Vr, (∑ _v ∈ Finset.univ.erase u, (1 : ℝ)) = (Δ : ℝ) - 1 := by
              intro u
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u),
                Finset.card_univ, hVr_card, nsmul_eq_mul, mul_one,
                Nat.cast_sub (show 1 ≤ Δ by omega), Nat.cast_one]
            simp_rw [hinner, Finset.sum_const, Finset.card_univ, hVr_card, nsmul_eq_mul]
    have : (1 - 1 / (Δ : ℝ)) * (Δ : ℝ) ^ 2 = (Δ : ℝ) * ((Δ : ℝ) - 1) := by
      field_simp [ne_of_gt hΔ_r]
    linarith
  let LHS_main : ℝ :=
    s / 2 - tB / 6 + (1 / (2 * (Δ : ℝ) ^ 2)) * ∑ u : Vr, ∑ v : Vr, B u v * F_ker u v
  have herr_p_nn : 0 ≤ err_pair := by dsimp only [err_pair, γ]; positivity
  have herr_t_nn : 0 ≤ err_trip := by dsimp only [err_trip, γ]; positivity
  have hEP_minus_ET :
      LHS_main - (err_pair / 2 + err_trip / 6 + 3 / (2 * (Δ : ℝ))) ≤
        (1 / 2 : ℝ) * (∑ u : Vr, ∑ v : Vr, B u v * ((1 / (Δ : ℝ) ^ 2) * (2 / (2 - c u v) - err_pair))) -
        (1 / 6 : ℝ) * ((1 / (Δ : ℝ) ^ 2) * ∑ u : Vr, ∑ v : Vr, B u v *
          (τ u v * (1 + err_trip) +
            3 * (c u v / (2 - c u v)) * ((2 + 29 * τ u v - 4 * (τ u v) ^ 2) / 27 + 3 / (Δ : ℝ)))) :=
    ep_minus_et_ge_kernel G_Vr hΔ hVr_card herr_p_nn herr_t_nn
  have hmain_ge_prio_s : prioSaving s - 1 / (Δ : ℝ) ≤ LHS_main :=
    neighborhood_complement_kernel_ge_prioSaving G_Vr hΔ hVr_card
  -- Step 5: Relate `s` to `σ` via `hsparse` (`σ - 1 / Δ ≤ s`) and `prioSaving_lipschitz` / `prioSaving_mono`:
  have hs_ge_σ : σ - 1 / (Δ : ℝ) ≤ s := by
    let Gr := H.induce (H.neighborSet r)
    let eVr : Vr ≃ H.neighborSet r :=
      { toFun := fun u => ⟨u.1, (H.mem_neighborFinset r u.1).mp u.2⟩
        invFun := fun u => ⟨u.1, (H.mem_neighborFinset r u.1).mpr u.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hGr_deg : ∀ u : Vr, (Gr.degree (eVr u) : ℝ) = ∑ v : Vr, A u v := by
      intro u
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      dsimp only [A]
      rw [Finset.sum_boole]
      congr 1
      refine Finset.card_bij (fun (v : H.neighborSet r) _ => eVr.symm v)
        (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Gr.mem_neighborFinset _ _).mp hv⟩)
        (fun _ _ _ _ h => eVr.symm.injective h)
        (fun v hv => ⟨eVr v, (Gr.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp hv).2,
          eVr.symm_apply_apply v⟩)
    have hsum_A_edges : (∑ u : Vr, ∑ v : Vr, A u v) = 2 * ((Gr.edgeFinset.card : ℕ) : ℝ) := by
      have h1 := Gr.sum_degrees_eq_twice_card_edges
      have h2 : (∑ x : H.neighborSet r, (Gr.degree x : ℝ)) = 2 * ((Gr.edgeFinset.card : ℕ) : ℝ) := by
        exact_mod_cast h1
      rw [← h2, ← eVr.sum_comp (fun x => (Gr.degree x : ℝ))]
      exact Finset.sum_congr rfl fun u _ => (hGr_deg u).symm
    have hA_le : (∑ u : Vr, ∑ v : Vr, (if G_Vr.Adj u v then (1 : ℝ) else 0)) ≤
        (1 - σ) * ((Δ : ℝ) * ((Δ : ℝ) - 1)) := by
      change (∑ u : Vr, ∑ v : Vr, A u v) ≤ _
      rw [hsum_A_edges]; linarith
    exact sparse_compl_density_ge G_Vr hΔ hVr_card hσ1 hA_le
  have hprio_σ_le : prioSaving σ - 1 / (Δ : ℝ) ≤ prioSaving s := by
    let σ' : ℝ := max 0 (σ - 1 / (Δ : ℝ))
    have hσ'0 : 0 ≤ σ' := le_max_left _ _
    have hσ's : σ' ≤ s := max_le hs_nn hs_ge_σ
    have hs1 : s ≤ 1 := by linarith [hs_le1_sub, div_pos zero_lt_one hΔ_r]
    have hmono := prioSaving_mono hσ'0 hσ's hs1
    have hσ'1 : σ' ≤ 1 := le_trans hσ's hs1
    have hlip := prioSaving_lipschitz hσ0 hσ1 hσ'0 hσ'1
    have hdiff_σ : |σ - σ'| ≤ 1 / (Δ : ℝ) := by
      dsimp [σ']
      rcases le_or_gt 0 (σ - 1 / (Δ : ℝ)) with hge | hlt
      · rw [max_eq_right hge, show σ - (σ - 1 / (Δ : ℝ)) = 1 / (Δ : ℝ) by ring,
          abs_of_nonneg (by positivity)]
      · rw [max_eq_left (le_of_lt hlt), sub_zero, abs_of_nonneg hσ0]
        linarith
    have : prioSaving σ - prioSaving σ' ≤ |prioSaving σ - prioSaving σ'| := le_abs_self _
    linarith
  -- Final assembly:
  have h1 : (1 / 2 : ℝ) * (∑ u : Vr, ∑ v : Vr, B u v * ((1 / (Δ : ℝ) ^ 2) * (2 / (2 - c u v) - err_pair))) ≤
      (1 / 2 : ℝ) * ∑ u ∈ Nr, ∑ v ∈ Nr,
        (if u ≠ v ∧ ¬ H.Adj u v then (1 : ℝ) else 0) *
          unifProb (fun ω : PrioritySpace W k Q => inIndepSet H ω u ∧ inIndepSet H ω v) :=
    mul_le_mul_of_nonneg_left hpair_sum_ge (by norm_num)
  have h2 : (1 / 6 : ℝ) * ∑ u ∈ Nr, ∑ v ∈ Nr, ∑ w ∈ Nr,
      (if u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ ¬ H.Adj u v ∧ ¬ H.Adj u w ∧ ¬ H.Adj v w then (1 : ℝ) else 0) *
        unifProb (fun ω : PrioritySpace W k Q =>
          inIndepSet H ω u ∧ inIndepSet H ω v ∧ inIndepSet H ω w) ≤
      (1 / 6 : ℝ) * ((1 / (Δ : ℝ) ^ 2) * ∑ u : Vr, ∑ v : Vr, B u v *
        (τ u v * (1 + err_trip) +
          3 * (c u v / (2 - c u v)) * ((2 + 29 * τ u v - 4 * (τ u v) ^ 2) / 27 + 3 / (Δ : ℝ)))) :=
    mul_le_mul_of_nonneg_left htriple_sum_le (by norm_num)
  have hQ_r : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have herr_expand :
      err_pair / 2 + err_trip / 6 + 3 / (2 * (Δ : ℝ)) + 2 / (Δ : ℝ) ≤
        4 * γ ^ 2 / (Δ : ℝ) + 3 * γ / (Q : ℝ) + 2 * Real.exp (-(γ / 3)) +
          4 * γ / (Δ : ℝ) + γ ^ 3 / (2 * (Q : ℝ)) + 6 / (Δ : ℝ) := by
    have hpt1 : err_pair / 2 + err_trip / 6 =
        4 * γ ^ 2 / (Δ : ℝ) + 3 * γ / (Q : ℝ) + 2 * Real.exp (-(γ / 3)) +
          4 * γ / (Δ : ℝ) + γ ^ 3 / (2 * (Q : ℝ)) := by
      dsimp only [err_pair, err_trip]
      field_simp [ne_of_gt hΔ_r, ne_of_gt hQ_r]
      ring
    have hpt2 : 3 / (2 * (Δ : ℝ)) + 2 / (Δ : ℝ) ≤ 6 / (Δ : ℝ) := by
      have hid : 3 / (2 * (Δ : ℝ)) + 2 / (Δ : ℝ) = (7 / 2) / (Δ : ℝ) := by
        field_simp [ne_of_gt hΔ_r]; ring
      rw [hid]
      exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hΔ_r)
    linarith
  have h11_2 : 1 / (Δ : ℝ) + 1 / (Δ : ℝ) = 2 / (Δ : ℝ) := by ring
  linarith [hbonf, h1, h2, hEP_minus_ET, hmain_ge_prio_s, hprio_σ_le, herr_expand, h11_2]

/-- **Uniform-in-`σ` Priority Independent-Set Ratio Theorem** (superseding HJK Theorem 2.1):
For every `ι > 0`, there exist `γ₀ ≥ 2` and `Δ₀ : ℕ` (depending **only** on `ι`, uniform across all
`σ ∈ [0, 1]`) such that for every `Δ ≥ Δ₀`, every `k ≥ 4` with `γ₀ ≤ Δ / k ≤ 2 * γ₀`, every
`Q ≥ Δ³`, every `σ ∈ [0, 1]`, every `Δ`-regular simple graph `H` on a finite type `W`, and every
vertex `r : W` whose open neighborhood induces at most `(1 - σ) * Δ * (Δ - 1) / 2` edges:
1. For every `v : W`, `|ℙ(v ∈ I) - (1 - exp(-(Δ / k))) / Δ| ≤ 9 * γ₀² / Δ²`,
2. `(1 - exp(-(Δ / k))) / 2 ≤ 𝔼[|I ∩ N_H(r)|] ≤ 1`, and
3. `ℙ(I ∩ N_H(r) ≠ ∅) ≤ (1 - prioSaving σ + ι) * 𝔼[|I ∩ N_H(r)|]`. -/
theorem priority_indep_nhbd_ratio_le_uniform {ι : ℝ} (hι : 0 < ι) :
    ∃ (γ₀ : ℝ) (Δ₀ : ℕ),
      2 ≤ γ₀ ∧ 16 ≤ Δ₀ ∧
      ∀ {W : Type*} [Fintype W] [DecidableEq W]
        (H : SimpleGraph W) [DecidableRel H.Adj]
        {Δ k Q : ℕ} {σ : ℝ},
        Δ₀ ≤ Δ → 4 ≤ k → Δ ^ 3 ≤ Q →
        γ₀ ≤ (Δ : ℝ) / (k : ℝ) → (Δ : ℝ) / (k : ℝ) ≤ 2 * γ₀ →
        0 ≤ σ → σ ≤ 1 →
        H.IsRegularOfDegree Δ →
        (∀ v : W,
          |unifProb (fun ω : PrioritySpace W k Q => inIndepSet H ω v) -
            (1 - Real.exp (-((Δ : ℝ) / (k : ℝ)))) / (Δ : ℝ)| ≤
            9 * γ₀ ^ 2 / (Δ : ℝ) ^ 2) ∧
        (∀ r : W,
          (((H.induce (H.neighborSet r)).edgeFinset.card : ℕ) : ℝ) ≤
            (1 - σ) * ((Δ : ℝ) * ((Δ : ℝ) - 1) / 2) →
          (1 - Real.exp (-((Δ : ℝ) / (k : ℝ)))) / 2 ≤
            Finset.expect Finset.univ (fun ω : PrioritySpace W k Q => indepNhbdCount H r ω) ∧
          Finset.expect Finset.univ (fun ω : PrioritySpace W k Q => indepNhbdCount H r ω) ≤ 1 ∧
          unifProb (fun ω : PrioritySpace W k Q => indepNhbdNonempty H r ω) ≤
            (1 - prioSaving σ + ι) *
              Finset.expect Finset.univ (fun ω : PrioritySpace W k Q => indepNhbdCount H r ω)) := by
  let γ₀ : ℝ := max 6 (24 / ι)
  have hγ₀_ge6 : 6 ≤ γ₀ := le_max_left _ _
  have hγ₀_ge_ι : 24 / ι ≤ γ₀ := le_max_right _ _
  have hγ₀_pos : 0 < γ₀ := by linarith
  have hexp_γ₀3 : Real.exp (-(γ₀ / 3)) ≤ 3 / γ₀ := by
    have h1 : 1 + γ₀ / 3 ≤ Real.exp (γ₀ / 3) := by linarith [Real.add_one_le_exp (γ₀ / 3)]
    have h2 : γ₀ / 3 ≤ Real.exp (γ₀ / 3) := by linarith
    have hm := mul_le_mul_of_nonneg_right h2 (le_of_lt (Real.exp_pos (-(γ₀ / 3))))
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm
    rw [le_div_iff₀ hγ₀_pos]
    linarith
  have h3_div_γ₀ : 3 / γ₀ ≤ ι / 8 := by
    rw [div_le_iff₀ hγ₀_pos]
    have : (24 / ι) * ι = 24 := div_mul_cancel₀ 24 (ne_of_gt hι)
    have hm := mul_le_mul_of_nonneg_right hγ₀_ge_ι (le_of_lt hι)
    linarith
  have hexp_third_ι : Real.exp (-(γ₀ / 3)) ≤ ι / 8 := le_trans hexp_γ₀3 h3_div_γ₀
  let B_real : ℝ := max 16 ((800 * γ₀ ^ 3) / min 1 ι + 4 * γ₀)
  let Δ₀ : ℕ := Nat.ceil B_real + 16
  refine ⟨γ₀, Δ₀, by linarith, by omega, ?_⟩
  intro W _ _ H _ Δ k Q σ hΔ₀ hk hQ hγ_lo hγ_hi hσ0 hσ1 hreg
  have hΔ_ge16 : 16 ≤ Δ := le_trans (by omega : 16 ≤ Δ₀) hΔ₀
  have hΔ3_ge16 : 16 ≤ Δ ^ 3 := by
    calc 16 ≤ Δ * 1 * 1 := by omega
      _ ≤ Δ * Δ * Δ := Nat.mul_le_mul (Nat.mul_le_mul_left Δ (by omega)) (by omega)
      _ = Δ ^ 3 := by ring
  have hQ_ge16 : 16 ≤ Q := le_trans hΔ3_ge16 hQ
  have hQ_pos : 0 < Q := by omega
  have _ : Nonempty (PriorityCoord k Q) := nonempty_priorityCoord (by omega) hQ_pos
  set γ : ℝ := (Δ : ℝ) / (k : ℝ)
  have hΔ_r : (16 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ_ge16
  have hΔ_B : B_real ≤ (Δ : ℝ) :=
    le_trans (Nat.le_ceil B_real) (by exact_mod_cast (le_trans (by omega : Nat.ceil B_real ≤ Δ₀) hΔ₀))
  have hQ_r : (Δ : ℝ) ^ 3 ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hΔ_le_cube : (Δ : ℝ) ≤ (Δ : ℝ) ^ 3 := by
    have : 0 ≤ (Δ : ℝ) ^ 2 * ((Δ : ℝ) - 1) := mul_nonneg (sq_nonneg _) (by linarith)
    nlinarith [sq_nonneg (Δ : ℝ)]
  have hΔ_le_Q : (Δ : ℝ) ≤ (Q : ℝ) := le_trans hΔ_le_cube hQ_r
  have h2γQ : 2 * γ ≤ (Q : ℝ) := by
    have h1 : 2 * γ ≤ 4 * γ₀ := by linarith
    have h2 : 4 * γ₀ ≤ B_real := le_trans (by linarith [show 0 ≤ (800 * γ₀ ^ 3) / min 1 ι by positivity])
      (le_max_right _ _)
    linarith
  have hγQ : γ ≤ (Q : ℝ) := by linarith
  have hsingle_part : ∀ v : W,
      |unifProb (fun ω : PrioritySpace W k Q => inIndepSet H ω v) -
        (1 - Real.exp (-γ)) / (Δ : ℝ)| ≤ 9 * γ₀ ^ 2 / (Δ : ℝ) ^ 2 := by
    intro v
    have ⟨hlo, hhi⟩ := single_vertex_inIndepSet_prob_bounds H (by omega) (by omega)
      (by omega : 1 ≤ Q) v (hreg v) hγQ
    change (1 - Real.exp (-γ)) / (Δ : ℝ) - (2 * γ ^ 2 / (Δ : ℝ) ^ 2 + γ / ((Δ : ℝ) * (Q : ℝ))) ≤
      unifProb (fun ω : PrioritySpace W k Q => inIndepSet H ω v) at hlo
    change unifProb (fun ω : PrioritySpace W k Q => inIndepSet H ω v) ≤
      (1 - Real.exp (-γ)) / (Δ : ℝ) at hhi
    rw [abs_sub_le_iff]
    refine ⟨by linarith [show 0 ≤ 9 * γ₀ ^ 2 / (Δ : ℝ) ^ 2 by positivity], ?_⟩
    have hγ_nn : 0 ≤ γ := le_trans (le_of_lt hγ₀_pos) hγ_lo
    have h1 : 2 * γ ^ 2 / (Δ : ℝ) ^ 2 ≤ 8 * γ₀ ^ 2 / (Δ : ℝ) ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hsq := sq_le_sq_of_nonneg hγ_nn hγ_hi
      linarith [show (2 * γ₀) ^ 2 = 4 * γ₀ ^ 2 by ring]
    have h2 : γ / ((Δ : ℝ) * (Q : ℝ)) ≤ γ₀ ^ 2 / (Δ : ℝ) ^ 2 := by
      have hΔQ : (Δ : ℝ) ^ 2 ≤ (Δ : ℝ) * (Q : ℝ) := by
        rw [sq]; exact mul_le_mul_of_nonneg_left hΔ_le_Q (by positivity)
      have h2g : 2 * γ₀ ≤ γ₀ ^ 2 := by
        calc 2 * γ₀ ≤ 6 * γ₀ := by linarith
          _ ≤ γ₀ * γ₀ := mul_le_mul_of_nonneg_right hγ₀_ge6 (le_of_lt hγ₀_pos)
          _ = γ₀ ^ 2 := (sq γ₀).symm
      calc γ / ((Δ : ℝ) * (Q : ℝ)) ≤ (2 * γ₀) / (Δ : ℝ) ^ 2 :=
            div_le_div₀ (by positivity) hγ_hi (by positivity) hΔQ
        _ ≤ γ₀ ^ 2 / (Δ : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right h2g (by positivity)
    have h819 : 8 * γ₀ ^ 2 / (Δ : ℝ) ^ 2 + γ₀ ^ 2 / (Δ : ℝ) ^ 2 = 9 * γ₀ ^ 2 / (Δ : ℝ) ^ 2 := by
      ring
    linarith
  refine ⟨hsingle_part, ?_⟩
  intro r hsparse
  set E_r : ℝ := Finset.expect Finset.univ (fun ω : PrioritySpace W k Q => indepNhbdCount H r ω)
  have hEr_sum : E_r = ∑ v ∈ H.neighborFinset r,
      unifProb (fun ω : PrioritySpace W k Q => inIndepSet H ω v) := by
    dsimp only [E_r]; unfold indepNhbdCount
    have hc : ∀ ω : PrioritySpace W k Q,
        (((H.neighborFinset r).filter (fun v => inIndepSet H ω v)).card : ℝ) =
          ∑ v ∈ H.neighborFinset r, if inIndepSet H ω v then 1 else 0 :=
      fun _ => by rw [Finset.sum_boole]
    rw [Finset.expect_congr rfl (fun ω _ => hc ω), Finset.expect_sum_comm]
    rfl
  have hNr_card : (H.neighborFinset r).card = Δ := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg r]
  have hEr_hi : E_r ≤ 1 - Real.exp (-γ) := by
    rw [hEr_sum]
    calc (∑ v ∈ H.neighborFinset r, unifProb (fun ω : PrioritySpace W k Q => inIndepSet H ω v))
        ≤ ∑ _v ∈ H.neighborFinset r, ((1 - Real.exp (-γ)) / (Δ : ℝ)) :=
          Finset.sum_le_sum fun v _ =>
            (single_vertex_inIndepSet_prob_bounds H (by omega) (by omega) (by omega) v (hreg v) hγQ).2
      _ = 1 - Real.exp (-γ) := by
          rw [Finset.sum_const, hNr_card, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]
  have hEr_le1 : E_r ≤ 1 := le_trans hEr_hi (by linarith [Real.exp_pos (-γ)])
  have hEr_lo_exact : (1 - Real.exp (-γ)) - 9 * γ₀ ^ 2 / (Δ : ℝ) ≤ E_r := by
    rw [hEr_sum]
    calc (1 - Real.exp (-γ)) - 9 * γ₀ ^ 2 / (Δ : ℝ)
        = (Δ : ℝ) * ((1 - Real.exp (-γ)) / (Δ : ℝ) - 9 * γ₀ ^ 2 / (Δ : ℝ) ^ 2) := by
          field_simp [show (Δ : ℝ) ≠ 0 by positivity]
      _ = ∑ _v ∈ H.neighborFinset r,
            ((1 - Real.exp (-γ)) / (Δ : ℝ) - 9 * γ₀ ^ 2 / (Δ : ℝ) ^ 2) := by
          rw [Finset.sum_const, hNr_card, nsmul_eq_mul]
      _ ≤ ∑ v ∈ H.neighborFinset r, unifProb (fun ω : PrioritySpace W k Q => inIndepSet H ω v) :=
          Finset.sum_le_sum fun v _ => by
            have := (abs_sub_le_iff.mp (hsingle_part v)).2
            linarith
  have hmin_pos : 0 < min 1 ι := lt_min zero_lt_one hι
  have h800_le : 800 * γ₀ ^ 3 ≤ (Δ : ℝ) * min 1 ι := by
    have : (800 * γ₀ ^ 3) / min 1 ι ≤ (Δ : ℝ) :=
      le_trans (by linarith [show 0 ≤ 4 * γ₀ by positivity]) (le_trans (le_max_right _ _) hΔ_B)
    exact (div_le_iff₀ hmin_pos).mp this
  have h800_1 : 800 * γ₀ ^ 3 ≤ (Δ : ℝ) :=
    le_trans h800_le (le_trans (mul_le_mul_of_nonneg_left (min_le_left 1 ι) (by positivity))
      (le_of_eq (mul_one _)))
  have h800_ι : 800 * γ₀ ^ 3 ≤ (Δ : ℝ) * ι :=
    le_trans h800_le (mul_le_mul_of_nonneg_left (min_le_right 1 ι) (by positivity))
  have h9_le : 9 * γ₀ ^ 2 / (Δ : ℝ) ≤ 1 / 8 := by
    rw [div_le_iff₀ (by positivity)]
    have : 0 ≤ γ₀ ^ 2 * (γ₀ - 6) := mul_nonneg (sq_nonneg γ₀) (by linarith)
    linarith
  have hexp_γ_le : Real.exp (-γ) ≤ 1 / 2 := by
    have h1 : Real.exp (-γ) ≤ Real.exp (-(γ₀ / 3)) := Real.exp_le_exp.mpr (by linarith)
    have h2 : 3 / γ₀ ≤ 1 / 2 := (div_le_iff₀ hγ₀_pos).mpr (by linarith)
    linarith
  have hEr_ge_half : (1 - Real.exp (-γ)) / 2 ≤ E_r := by
    have : 1 / 2 ≤ 1 - Real.exp (-γ) := by linarith
    linarith
  have hEr_ge_three_eighths : (3 / 8 : ℝ) ≤ E_r := by linarith
  refine ⟨hEr_ge_half, hEr_le1, ?_⟩
  rcases exists_noOutsideCommonNeighbor_regular (by omega : 0 < k) hQ_pos H r hreg with
    ⟨m, H₀, inst₀, r₀, hreg₀, hno₀, hedge₀, hprob_le₀⟩
  let _ : DecidableRel H₀.Adj := inst₀
  have hEr_eq₀ : E_r = Finset.expect Finset.univ (fun ω : PrioritySpace (Fin m) k Q => indepNhbdCount H₀ r₀ ω) :=
    unifExpect_indepNhbdCount_regular_eq (by omega) hQ_pos H r hreg H₀ r₀ hreg₀
  have hsparse₀ : (((H₀.induce (H₀.neighborSet r₀)).edgeFinset.card : ℕ) : ℝ) ≤
      (1 - σ) * ((Δ : ℝ) * ((Δ : ℝ) - 1) / 2) := by
    rw [hedge₀]; exact hsparse
  have hno_bound := indepNhbdNonempty_le_expect_sub_prioSaving_of_noOutside H₀
    (by omega) hk (by omega) hσ0 hσ1 r₀ hreg₀ hno₀ hsparse₀ h2γQ
  dsimp only at hno_bound
  rw [← hEr_eq₀] at hno_bound
  have hprio_nn : 0 ≤ prioSaving σ := (prioSaving_bounds hσ0 hσ1).1
  have hprio_slack : 0 ≤ prioSaving σ * (1 - E_r) := mul_nonneg hprio_nn (by linarith)
  have hγ_nn : 0 ≤ γ := le_trans (le_of_lt hγ₀_pos) hγ_lo
  have herr_le :
      4 * γ ^ 2 / (Δ : ℝ) + 3 * γ / (Q : ℝ) + 2 * Real.exp (-(γ / 3)) +
        4 * γ / (Δ : ℝ) + γ ^ 3 / (2 * (Q : ℝ)) + 6 / (Δ : ℝ) ≤
      (3 / 8 : ℝ) * ι := by
    have he1 : 2 * Real.exp (-(γ / 3)) ≤ ι / 4 := by
      have : Real.exp (-(γ / 3)) ≤ Real.exp (-(γ₀ / 3)) := Real.exp_le_exp.mpr (by linarith)
      linarith
    have ht1 : 4 * γ ^ 2 / (Δ : ℝ) ≤ 16 * γ₀ ^ 2 / (Δ : ℝ) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hsq := sq_le_sq_of_nonneg hγ_nn hγ_hi
      linarith [show (2 * γ₀) ^ 2 = 4 * γ₀ ^ 2 by ring]
    have ht2 : 3 * γ / (Q : ℝ) ≤ 6 * γ₀ / (Δ : ℝ) :=
      div_le_div₀ (by positivity) (by linarith) (by positivity) hΔ_le_Q
    have ht3 : 4 * γ / (Δ : ℝ) ≤ 8 * γ₀ / (Δ : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have ht4 : γ ^ 3 / (2 * (Q : ℝ)) ≤ 4 * γ₀ ^ 3 / (Δ : ℝ) := by
      have h1 : γ ^ 3 ≤ 8 * γ₀ ^ 3 := by
        have hmul : 0 ≤ (2 * γ₀ - γ) * ((2 * γ₀) ^ 2 + 2 * γ₀ * γ + γ ^ 2) :=
          mul_nonneg (by linarith) (by positivity)
        have hid : 8 * γ₀ ^ 3 - γ ^ 3 = (2 * γ₀ - γ) * ((2 * γ₀) ^ 2 + 2 * γ₀ * γ + γ ^ 2) := by ring
        linarith
      have h2 : 2 * (Δ : ℝ) ≤ 2 * (Q : ℝ) := by linarith
      calc γ ^ 3 / (2 * (Q : ℝ)) ≤ (8 * γ₀ ^ 3) / (2 * (Δ : ℝ)) :=
            div_le_div₀ (by positivity) h1 (by positivity) h2
        _ = 4 * γ₀ ^ 3 / (Δ : ℝ) := by ring
    have hsum_Δ : (16 * γ₀ ^ 2 + 6 * γ₀ + 8 * γ₀ + 4 * γ₀ ^ 3 + 6) / (Δ : ℝ) ≤ ι / 8 := by
      rw [div_le_iff₀ (by positivity)]
      have hcube1 : 6 * γ₀ ^ 2 ≤ γ₀ ^ 3 := by
        have hm := mul_le_mul_of_nonneg_left hγ₀_ge6 (sq_nonneg γ₀)
        linarith [show γ₀ ^ 2 * 6 = 6 * γ₀ ^ 2 by ring, show γ₀ ^ 2 * γ₀ = γ₀ ^ 3 by ring]
      have hsq1 : 6 * γ₀ ≤ γ₀ ^ 2 := by
        have hm := mul_le_mul_of_nonneg_right hγ₀_ge6 (le_of_lt hγ₀_pos)
        linarith [show γ₀ * γ₀ = γ₀ ^ 2 by ring]
      have h100 : (16 * γ₀ ^ 2 + 6 * γ₀ + 8 * γ₀ + 4 * γ₀ ^ 3 + 6) * 8 ≤ 800 * γ₀ ^ 3 := by
        linarith
      linarith [h800_ι]
    have hcomb_div :
        16 * γ₀ ^ 2 / (Δ : ℝ) + 6 * γ₀ / (Δ : ℝ) + 8 * γ₀ / (Δ : ℝ) +
          4 * γ₀ ^ 3 / (Δ : ℝ) + 6 / (Δ : ℝ) =
        (16 * γ₀ ^ 2 + 6 * γ₀ + 8 * γ₀ + 4 * γ₀ ^ 3 + 6) / (Δ : ℝ) := by ring
    have hcomb_ι : ι / 4 + ι / 8 = (3 / 8 : ℝ) * ι := by ring
    linarith
  have h_ι_Er : (3 / 8 : ℝ) * ι ≤ ι * E_r := by
    have hm := mul_le_mul_of_nonneg_left hEr_ge_three_eighths (le_of_lt hι)
    linarith [show ι * (3 / 8 : ℝ) = (3 / 8 : ℝ) * ι by ring]
  have hstep1 := le_trans hprob_le₀ hno_bound
  have hno_γ : 4 * ((Δ : ℝ) / (k : ℝ)) ^ 2 / (Δ : ℝ) + 3 * ((Δ : ℝ) / (k : ℝ)) / (Q : ℝ) +
      2 * Real.exp (-(((Δ : ℝ) / (k : ℝ)) / 3)) + 4 * ((Δ : ℝ) / (k : ℝ)) / (Δ : ℝ) +
      ((Δ : ℝ) / (k : ℝ)) ^ 3 / (2 * (Q : ℝ)) + 6 / (Δ : ℝ) =
      4 * γ ^ 2 / (Δ : ℝ) + 3 * γ / (Q : ℝ) + 2 * Real.exp (-(γ / 3)) +
        4 * γ / (Δ : ℝ) + γ ^ 3 / (2 * (Q : ℝ)) + 6 / (Δ : ℝ) := rfl
  rw [hno_γ] at hstep1
  have hprod_id : (1 - prioSaving σ + ι) * E_r - (E_r - prioSaving σ) =
      prioSaving σ * (1 - E_r) + ι * E_r := by ring
  linarith

end Delta8AndPrioSavingTheorem

end TruthMines.Results.ReedLocalSparsity
