module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import TruthMines.Core.Combinatorics.LovaszLocalLemma
public import TruthMines.Core.Combinatorics.Talagrand
public import TruthMines.Results.ReedLocalSparsity.Defs
public import TruthMines.Results.ReedLocalSparsity.PrioritySampler

/-!
# Iterated Priority Nibble and Chromatic Number of Locally Sparse Graphs

Complete formalization of the multi-stage color-reservoir iterated priority nibble, establishing
an unconditional upper bound on the chromatic number of locally `σ`-sparse graphs with our
3-branch priority saving function `prioSaving σ` (improving the `O(σ^(3/2))` small-`σ` error of
`hjkSaving σ = σ / 2 - σ^(3/2) / 6` from Hurley, de Joannis de Verclos, and Kang,
`arXiv:2007.07874`, Theorem 1.2, to `O(σ²)`):

* `IsLocallySparseAt G D σ`: scale-explicit local `σ`-sparsity (`∀ v, G.degree v ≤ D` and every
  open neighborhood induces at most `(1 - σ) * D * (D - 1) / 2` edges).
* `colorable_succ_of_degree_le`: greedy `(D + 1)`-coloring of any finite simple graph of maximum
  degree at most `D`.
* `exists_regular_locallySparse_supergraph`: embeds any graph satisfying `IsLocallySparseAt G D σ`
  (`D ≥ 1`) as an induced subgraph of a `D`-regular graph on `Bool × Fin D × V` with identical
  neighborhood edge counts.
* `isLocallySparseAt_induce_of_quasirandom`: deterministic stability of local sparsity on
  `μ`-quasirandom induced subgraphs (Bonamy–Perrett–Postle Lemma 3.20).
* `exists_nibble_step_of_isLocallySparseAt`: single-step priority list-coloring nibble proved by
  combining the color-regular blowup (Claim 2.6), `priority_indep_nhbd_ratio_le_uniform`
  (`PrioritySampler.lean`), Bruhn–Joos upward `(s, c)`-certificate concentration (`Talagrand.lean`),
  and the symmetric Lovász Local Lemma (`LovaszLocalLemma.lean`).
* `colorable_of_isLocallySparse` and `chromaticNumber_le_of_isLocallySparse`: for every `ι > 0`,
  there exists `Δ₀ : ℕ` (depending **only** on `ι`, uniform across all `σ ∈ [0, 1]`) such that
  every locally `σ`-sparse finite simple graph `G` with `G.maxDegree ≥ Δ₀` satisfies
  `G.Colorable (Nat.ceil ((1 - prioSaving σ + ι) * (G.maxDegree : ℝ)))` and
  `G.chromaticNumber ≤ Nat.ceil ((1 - prioSaving σ + ι) * (G.maxDegree : ℝ))`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.ReedLocalSparsity

open Finset
open scoped Classical
open TruthMines.Core.Combinatorics.ProbabilisticCombinatorics

/-! ## Elementary Arithmetic and Exponential Bounds -/

section ArithmeticHelpers

/-- Elementary factorial lower bound: `b ^ r ≤ (b + r).factorial` for all `b r : ℕ`. -/
private lemma pow_le_add_factorial (b : ℕ) : ∀ r : ℕ, b ^ r ≤ (b + r).factorial
  | 0 => Nat.succ_le_of_lt (Nat.factorial_pos b)
  | r + 1 => by
      rw [pow_succ', ← Nat.add_assoc, Nat.factorial_succ]
      have hb : b ≤ b + r + 1 := by omega
      exact Nat.mul_le_mul hb (pow_le_add_factorial b r)

/-- Elementary polynomial lower bound on `Real.exp`: for `0 ≤ x` and `0 < n`,
`(x / n) ^ n ≤ Real.exp x`. -/
private lemma div_pow_le_exp {x : ℝ} {n : ℕ} (hx : 0 ≤ x) (hn : 0 < n) :
    (x / (n : ℝ)) ^ n ≤ Real.exp x := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 : x / (n : ℝ) ≤ x / (n : ℝ) + 1 := by linarith
  have h2 : x / (n : ℝ) + 1 ≤ Real.exp (x / (n : ℝ)) := Real.add_one_le_exp (x / (n : ℝ))
  have hpow : (x / (n : ℝ)) ^ n ≤ (Real.exp (x / (n : ℝ))) ^ n :=
    pow_le_pow_left₀ (div_nonneg hx (le_of_lt hn_pos)) (le_trans h1 h2) n
  rwa [← Real.exp_nat_mul, mul_div_cancel₀ x (ne_of_gt hn_pos)] at hpow

/-- Reciprocal exponential upper bound: for `0 < x` and `0 < n`,
`Real.exp (-x) ≤ ((n : ℝ) / x) ^ n`. -/
private lemma exp_neg_le_div_pow {x : ℝ} {n : ℕ} (hx : 0 < x) (hn : 0 < n) :
    Real.exp (-x) ≤ ((n : ℝ) / x) ^ n := by
  have hlo := div_pow_le_exp (le_of_lt hx) hn
  have hpos : 0 < (x / (n : ℝ)) ^ n := pow_pos (div_pos hx (Nat.cast_pos.mpr hn)) n
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos x)]
  have hinv : ((n : ℝ) / x) ^ n = ((x / (n : ℝ)) ^ n)⁻¹ := by
    rw [← inv_pow, inv_div]
  rw [hinv]
  calc
    (1 : ℝ) = ((x / (n : ℝ)) ^ n)⁻¹ * (x / (n : ℝ)) ^ n := (inv_mul_cancel₀ (ne_of_gt hpos)).symm
    _ ≤ ((x / (n : ℝ)) ^ n)⁻¹ * Real.exp x :=
        mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr (le_of_lt hpos))

/-- Threefold `Nat.sqrt` integer eighth-root bounds: `q = ((D.sqrt).sqrt).sqrt` satisfies
`q ^ 8 ≤ D` and `D < (q + 1) ^ 8`. -/
private lemma eighthRoot_bounds (D : ℕ) :
    let q := Nat.sqrt (Nat.sqrt (Nat.sqrt D))
    q ^ 8 ≤ D ∧ D < (q + 1) ^ 8 := by
  dsimp only
  set s₁ := Nat.sqrt D
  set s₂ := Nat.sqrt s₁
  set q := Nat.sqrt s₂
  have hq2 : q * q ≤ s₂ := Nat.sqrt_le s₂
  have hs₂2 : s₂ * s₂ ≤ s₁ := Nat.sqrt_le s₁
  have hs₁2 : s₁ * s₁ ≤ D := Nat.sqrt_le D
  have hlo : q ^ 8 ≤ D := by
    have h4 : q ^ 4 ≤ s₁ := by
      calc q ^ 4 = (q * q) * (q * q) := by ring
        _ ≤ s₂ * s₂ := Nat.mul_le_mul hq2 hq2
        _ ≤ s₁ := hs₂2
    calc q ^ 8 = q ^ 4 * q ^ 4 := by ring
      _ ≤ s₁ * s₁ := Nat.mul_le_mul h4 h4
      _ ≤ D := hs₁2
  have hq_hi : s₂ + 1 ≤ (q + 1) ^ 2 := by
    have hlt : s₂ < (q + 1) * (q + 1) := Nat.lt_succ_sqrt s₂
    have hsq : (q + 1) * (q + 1) = (q + 1) ^ 2 := by ring
    rw [hsq] at hlt
    exact hlt
  have hs₁_hi : s₁ + 1 ≤ (q + 1) ^ 4 := by
    have hlt : s₁ < (s₂ + 1) * (s₂ + 1) := Nat.lt_succ_sqrt s₁
    have hmul : (s₂ + 1) * (s₂ + 1) ≤ (q + 1) ^ 2 * (q + 1) ^ 2 := Nat.mul_le_mul hq_hi hq_hi
    have h4 : (q + 1) ^ 2 * (q + 1) ^ 2 = (q + 1) ^ 4 := by ring
    rw [h4] at hmul
    exact lt_of_lt_of_le hlt hmul
  have hhi : D < (q + 1) ^ 8 := by
    have hlt : D < (s₁ + 1) * (s₁ + 1) := Nat.lt_succ_sqrt D
    have hmul : (s₁ + 1) * (s₁ + 1) ≤ (q + 1) ^ 4 * (q + 1) ^ 4 := Nat.mul_le_mul hs₁_hi hs₁_hi
    have h8 : (q + 1) ^ 4 * (q + 1) ^ 4 = (q + 1) ^ 8 := by ring
    rw [h8] at hmul
    exact lt_of_lt_of_le hlt hmul
  exact ⟨hlo, hhi⟩

private lemma eighthRoot_ge_of_pow_le {D M : ℕ} (h : M ^ 8 ≤ D) :
    M ≤ Nat.sqrt (Nat.sqrt (Nat.sqrt D)) := by
  by_contra hlt
  replace hlt : Nat.sqrt (Nat.sqrt (Nat.sqrt D)) < M := Nat.lt_of_not_le hlt
  have hle : Nat.sqrt (Nat.sqrt (Nat.sqrt D)) + 1 ≤ M := hlt
  have hhi := (eighthRoot_bounds D).2
  have hpow : (Nat.sqrt (Nat.sqrt (Nat.sqrt D)) + 1) ^ 8 ≤ M ^ 8 := Nat.pow_le_pow_left hle 8
  omega

end ArithmeticHelpers

/-! ## Scale-Explicit Local Sparsity and Greedy Coloring -/

section ScaleSparsityAndGreedy

/-- Scale-explicit local `σ`-sparsity at degree bound `D`: every vertex of `G` has degree at most
`D`, and every open neighborhood induces at most `(1 - σ) * (D * (D - 1) / 2)` edges. -/
def IsLocallySparseAt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (σ : ℝ) : Prop :=
  (∀ v : V, G.degree v ≤ D) ∧
  (∀ v : V,
    (((G.induce (G.neighborSet v)).edgeFinset.card : ℕ) : ℝ) ≤
      (1 - σ) * ((D : ℝ) * ((D : ℝ) - 1) / 2))

lemma IsLocallySparse.toIsLocallySparseAt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {σ : ℝ} (hG : IsLocallySparse G σ) :
    IsLocallySparseAt G G.maxDegree σ :=
  ⟨fun v => G.degree_le_maxDegree v, hG⟩

lemma IsLocallySparseAt.mono_sigma {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ} {σ₁ σ₂ : ℝ}
    (hσ : σ₁ ≤ σ₂) (hG : IsLocallySparseAt G D σ₂) :
    IsLocallySparseAt G D σ₁ := by
  refine ⟨hG.1, fun v => le_trans (hG.2 v) ?_⟩
  have hprod_nn : 0 ≤ (D : ℝ) * ((D : ℝ) - 1) / 2 := by
    rcases Nat.eq_zero_or_pos D with rfl | hpos
    · simp
    · have h1 : (1 : ℝ) ≤ (D : ℝ) := Nat.one_le_cast.mpr hpos
      have : 0 ≤ (D : ℝ) - 1 := sub_nonneg.mpr h1
      positivity
  exact mul_le_mul_of_nonneg_right (by linarith) hprod_nn

/-- Greedy `(D + 1)`-coloring of any subset `S : Finset V` whose induced subgraph has maximum
degree at most `D`: if every vertex in `S` has at most `D` neighbors in `S`, then `S` admits a
proper coloring into `Fin (D + 1)`. -/
lemma exists_greedy_coloring_on_finset {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ} (S : Finset V)
    (hdeg : ∀ v ∈ S, (S.filter (G.Adj v)).card ≤ D) :
    ∃ c : V → Fin (D + 1), ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v := by
  induction S using Finset.induction_on with
  | empty =>
      exact ⟨fun _ => ⟨0, Nat.succ_pos D⟩, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
  | @insert w T hw ih =>
      have hdeg_T : ∀ v ∈ T, (T.filter (G.Adj v)).card ≤ D := by
        intro v hv
        exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _
          (Finset.subset_insert w T))) (hdeg v (Finset.mem_insert_of_mem hv))
      rcases ih hdeg_T with ⟨c₀, hc₀⟩
      let used : Finset (Fin (D + 1)) := (T.filter (G.Adj w)).image c₀
      have hused_card : used.card ≤ D := by
        calc
          used.card ≤ (T.filter (G.Adj w)).card := Finset.card_image_le
          _ ≤ ((insert w T).filter (G.Adj w)).card :=
              Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert w T))
          _ ≤ D := hdeg w (Finset.mem_insert_self w T)
      have havail : ((Finset.univ : Finset (Fin (D + 1))) \ used).Nonempty := by
        apply Finset.nonempty_of_ne_empty
        intro hemp
        have hsub : (Finset.univ : Finset (Fin (D + 1))) ⊆ used :=
          Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hlt : (Finset.univ : Finset (Fin (D + 1))).card ≤ used.card :=
          Finset.card_le_card hsub
        simp only [Finset.card_univ, Fintype.card_fin] at hlt
        omega
      rcases havail with ⟨col_w, hcol_w⟩
      have hnot_used : col_w ∉ used := (Finset.mem_sdiff.mp hcol_w).2
      refine ⟨fun x => if x = w then col_w else c₀ x, ?_⟩
      intro u hu v hv hadj
      rcases Finset.mem_insert.mp hu with rfl | huT <;>
        rcases Finset.mem_insert.mp hv with rfl | hvT
      · exact False.elim (G.ne_of_adj hadj rfl)
      · have hne : v ≠ u := fun h => hw (h ▸ hvT)
        simp only [↓reduceIte, hne]
        intro heq
        apply hnot_used
        exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hvT, hadj⟩, heq.symm⟩
      · have hne : u ≠ v := fun h => hw (h ▸ huT)
        simp only [↓reduceIte, hne]
        intro heq
        apply hnot_used
        exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨huT, G.adj_symm hadj⟩, heq⟩
      · have hneu : u ≠ w := fun h => hw (h ▸ huT)
        have hnev : v ≠ w := fun h => hw (h ▸ hvT)
        simp only [hneu, hnev, ↓reduceIte]
        exact hc₀ u huT v hvT hadj

/-- Every finite simple graph whose vertex degrees are all at most `D` is `(D + 1)`-colorable. -/
theorem colorable_succ_of_degree_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ}
    (hdeg : ∀ v : V, G.degree v ≤ D) : G.Colorable (D + 1) := by
  have hU : ∀ v ∈ (Finset.univ : Finset V), ((Finset.univ : Finset V).filter (G.Adj v)).card ≤ D := by
    intro v _
    have hflt : (Finset.univ : Finset V).filter (G.Adj v) = G.neighborFinset v := by
      ext u; simp [SimpleGraph.mem_neighborFinset]
    rw [hflt, SimpleGraph.card_neighborFinset_eq_degree]
    exact hdeg v
  rcases exists_greedy_coloring_on_finset G Finset.univ hU with ⟨c, hc⟩
  exact ⟨SimpleGraph.Coloring.mk c (fun {u v} hadj =>
    hc u (Finset.mem_univ u) v (Finset.mem_univ v) hadj)⟩

end ScaleSparsityAndGreedy

/-! ## Regular Locally Sparse Supergraph Construction (Claim 2.6, Part 1) -/

section RegularSupergraph

/-- Modular difference bijection on `Fin D` (`j ↦ (j + D - a) % D`, with `a < D`). -/
private def modSubEquiv {D : ℕ} (hD : 0 < D) (a : Fin D) : Fin D ≃ Fin D where
  toFun j := ⟨(j.1 + D - a.1) % D, Nat.mod_lt _ hD⟩
  invFun r := ⟨(r.1 + a.1) % D, Nat.mod_lt _ hD⟩
  left_inv j := by
    ext
    dsimp only
    have ha : a.1 < D := a.2
    have hj : j.1 < D := j.2
    rcases le_or_gt a.1 j.1 with hle | hgt
    · have h1 : (j.1 + D - a.1) % D = j.1 - a.1 := by
        have : j.1 + D - a.1 = (j.1 - a.1) + 1 * D := by omega
        rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1, show j.1 - a.1 + a.1 = j.1 by omega, Nat.mod_eq_of_lt hj]
    · have h1 : (j.1 + D - a.1) % D = j.1 + D - a.1 := Nat.mod_eq_of_lt (by omega)
      rw [h1]
      have : j.1 + D - a.1 + a.1 = j.1 + 1 * D := by omega
      rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  right_inv r := by
    ext
    dsimp only
    have ha : a.1 < D := a.2
    have hr : r.1 < D := r.2
    rcases lt_or_ge (r.1 + a.1) D with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt]
      have : r.1 + a.1 + D - a.1 = r.1 + 1 * D := by omega
      rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
    · have h1 : (r.1 + a.1) % D = r.1 + a.1 - D := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      have h2 : r.1 + a.1 - D + D - a.1 = r.1 := by omega
      rw [h1, h2, Nat.mod_eq_of_lt hr]

/-- Symmetric modular difference bijection `j₁ ↦ (b + D - j₁) % D` on `Fin D`. -/
private def modSubLeftEquiv {D : ℕ} (hD : 0 < D) (b : Fin D) : Fin D ≃ Fin D where
  toFun j := ⟨(b.1 + D - j.1) % D, Nat.mod_lt _ hD⟩
  invFun r := ⟨(b.1 + D - r.1) % D, Nat.mod_lt _ hD⟩
  left_inv j := by
    ext
    dsimp only
    have hb : b.1 < D := b.2
    have hj : j.1 < D := j.2
    rcases le_or_gt j.1 b.1 with hle | hgt
    · have h1 : (b.1 + D - j.1) % D = b.1 - j.1 := by
        have : b.1 + D - j.1 = (b.1 - j.1) + 1 * D := by omega
        rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      have : b.1 + D - (b.1 - j.1) = j.1 + 1 * D := by omega
      rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
    · have h1 : (b.1 + D - j.1) % D = b.1 + D - j.1 := Nat.mod_eq_of_lt (by omega)
      rw [h1, show b.1 + D - (b.1 + D - j.1) = j.1 by omega, Nat.mod_eq_of_lt hj]
  right_inv r := by
    ext
    dsimp only
    have hb : b.1 < D := b.2
    have hr : r.1 < D := r.2
    rcases le_or_gt r.1 b.1 with hle | hgt
    · have h1 : (b.1 + D - r.1) % D = b.1 - r.1 := by
        have : b.1 + D - r.1 = (b.1 - r.1) + 1 * D := by omega
        rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      have : b.1 + D - (b.1 - r.1) = r.1 + 1 * D := by omega
      rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
    · have h1 : (b.1 + D - r.1) % D = b.1 + D - r.1 := Nat.mod_eq_of_lt (by omega)
      rw [h1, show b.1 + D - (b.1 + D - r.1) = r.1 by omega, Nat.mod_eq_of_lt hr]

private lemma card_fin_filter_lt {D c : ℕ} (hc : c ≤ D) :
    ((Finset.univ : Finset (Fin D)).filter (fun r : Fin D => r.1 < c)).card = c := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · have : c = 0 := by omega
    subst this; simp
  · have heq : ((Finset.univ : Finset (Fin D)).filter (fun r : Fin D => r.1 < c)).image Fin.val =
        Finset.range c := by
      ext m
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      constructor
      · rintro ⟨r, hr, rfl⟩; exact hr
      · intro hm; exact ⟨⟨m, lt_of_lt_of_le hm hc⟩, hm, rfl⟩
    have hinj : Set.InjOn (Fin.val : Fin D → ℕ)
        ↑((Finset.univ : Finset (Fin D)).filter (fun r : Fin D => r.1 < c)) :=
      fun _ _ _ _ h => Fin.ext h
    rw [← Finset.card_image_of_injOn hinj, heq, Finset.card_range]

/-- Adjacency predicate of the `D`-regularized supergraph on `Bool × Fin D × V`. -/
def regSuperAdj {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (D : ℕ) (x y : Bool × Fin D × V) : Prop :=
  (x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ G.Adj x.2.2 y.2.2) ∨
  (x.1 = false ∧ y.1 = true ∧ x.2.2 = y.2.2 ∧
    (y.2.1.1 + D - x.2.1.1) % D < D - G.degree x.2.2) ∨
  (x.1 = true ∧ y.1 = false ∧ x.2.2 = y.2.2 ∧
    (x.2.1.1 + D - y.2.1.1) % D < D - G.degree x.2.2)

/-- `D`-regular locally `σ`-sparse supergraph `regSuperGraph G D` on `Bool × Fin D × V`. -/
noncomputable def regSuperGraph {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : ℕ) : SimpleGraph (Bool × Fin D × V) where
  Adj := regSuperAdj G D
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · exact Or.inl ⟨h1.symm, h2.symm, G.adj_symm h3⟩
    · exact Or.inr (Or.inr ⟨h2, h1, h3.symm, h3 ▸ h4⟩)
    · exact Or.inr (Or.inl ⟨h2, h1, h3.symm, h3 ▸ h4⟩)⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨_, _, h3⟩ | ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩
    · exact G.ne_of_adj h3 rfl
    · rw [h1] at h2; cases h2
    · rw [h1] at h2; cases h2⟩

@[simp] lemma regSuperGraph_adj {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : ℕ) (x y : Bool × Fin D × V) :
    (regSuperGraph G D).Adj x y ↔ regSuperAdj G D x y := Iff.rfl

/-- Embedding `v ↦ (false, 0, v)` identifies `G` with an induced subgraph of `regSuperGraph G D`
while making `regSuperGraph G D` `D`-regular with identical neighborhood edge counts. -/
theorem regSuperGraph_properties {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ} {σ : ℝ}
    (hD : 0 < D) (hG : IsLocallySparseAt G D σ) :
    let H := regSuperGraph G D
    let emb : V → Bool × Fin D × V := fun v => (false, ⟨0, hD⟩, v)
    Function.Injective emb ∧
    (∀ u v : V, H.Adj (emb u) (emb v) ↔ G.Adj u v) ∧
    H.IsRegularOfDegree D ∧
    (∀ x : Bool × Fin D × V,
      (((H.induce (H.neighborSet x)).edgeFinset.card : ℕ) : ℝ) ≤
        (1 - σ) * ((D : ℝ) * ((D : ℝ) - 1) / 2)) := by
  intro H emb
  refine ⟨fun u v h => by simpa [emb] using h, ?_, ?_, ?_⟩
  · intro u v
    dsimp only [H, emb]
    simp [regSuperAdj]
  · intro x
    rcases x with ⟨b, j, v⟩
    have hdeg_le : G.degree v ≤ D := hG.1 v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    cases b with
    | false =>
        let S_same : Finset (Bool × Fin D × V) :=
          (G.neighborFinset v).image (fun u => (false, j, u))
        let S_cross : Finset (Bool × Fin D × V) :=
          ((Finset.univ : Finset (Fin D)).filter
            (fun j₂ : Fin D => (j₂.1 + D - j.1) % D < D - G.degree v)).image
            (fun j₂ => (true, j₂, v))
        have hN_eq : H.neighborFinset (false, j, v) = S_same ∪ S_cross := by
          ext ⟨by_, jy, vy⟩
          cases by_ <;>
            simp [SimpleGraph.mem_neighborFinset, H, regSuperGraph_adj, regSuperAdj,
              S_same, S_cross, eq_comm, and_comm]
        have hdisj : Disjoint S_same S_cross := by
          rw [Finset.disjoint_left]
          intro y hy1 hy2
          rcases Finset.mem_image.mp hy1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hy2 with ⟨_, _, h2⟩
          cases h2
        have hcard_same : S_same.card = G.degree v := by
          rw [Finset.card_image_of_injective _ (fun u₁ u₂ h => by simpa using h),
            SimpleGraph.card_neighborFinset_eq_degree]
        have hcard_cross : S_cross.card = D - G.degree v := by
          rw [Finset.card_image_of_injective _ (fun j₁ j₂ h => by simpa using h)]
          let e := modSubEquiv hD j
          have hbij : ((Finset.univ : Finset (Fin D)).filter
              (fun j₂ : Fin D => (j₂.1 + D - j.1) % D < D - G.degree v)).card =
              ((Finset.univ : Finset (Fin D)).filter
                (fun r : Fin D => r.1 < D - G.degree v)).card := by
            refine Finset.card_bij (fun j₂ _ => e j₂) ?_ ?_ ?_
            · intro j₂ hj₂
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, e, modSubEquiv,
                Equiv.coe_fn_mk] at hj₂ ⊢
              exact hj₂
            · intro a₁ _ a₂ _ h; exact e.injective h
            · intro r hr
              refine ⟨e.symm r, ?_, e.apply_symm_apply r⟩
              have hr' := (Finset.mem_filter.mp hr).2
              have he : (e (e.symm r)).1 < D - G.degree v := by simpa [e.apply_symm_apply] using hr'
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
          rw [hbij, card_fin_filter_lt (by omega)]
        rw [hN_eq, Finset.card_union_of_disjoint hdisj, hcard_same, hcard_cross]
        omega
    | true =>
        let S_same : Finset (Bool × Fin D × V) :=
          (G.neighborFinset v).image (fun u => (true, j, u))
        let S_cross : Finset (Bool × Fin D × V) :=
          ((Finset.univ : Finset (Fin D)).filter
            (fun j₁ : Fin D => (j.1 + D - j₁.1) % D < D - G.degree v)).image
            (fun j₁ => (false, j₁, v))
        have hN_eq : H.neighborFinset (true, j, v) = S_same ∪ S_cross := by
          ext ⟨by_, jy, vy⟩
          cases by_ <;>
            simp [SimpleGraph.mem_neighborFinset, H, regSuperGraph_adj, regSuperAdj,
              S_same, S_cross, eq_comm, and_comm]
        have hdisj : Disjoint S_same S_cross := by
          rw [Finset.disjoint_left]
          intro y hy1 hy2
          rcases Finset.mem_image.mp hy1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hy2 with ⟨_, _, h2⟩
          cases h2
        have hcard_same : S_same.card = G.degree v := by
          rw [Finset.card_image_of_injective _ (fun u₁ u₂ h => by simpa using h),
            SimpleGraph.card_neighborFinset_eq_degree]
        have hcard_cross : S_cross.card = D - G.degree v := by
          rw [Finset.card_image_of_injective _ (fun j₁ j₂ h => by simpa using h)]
          let e := modSubLeftEquiv hD j
          have hbij : ((Finset.univ : Finset (Fin D)).filter
              (fun j₁ : Fin D => (j.1 + D - j₁.1) % D < D - G.degree v)).card =
              ((Finset.univ : Finset (Fin D)).filter
                (fun r : Fin D => r.1 < D - G.degree v)).card := by
            refine Finset.card_bij (fun j₁ _ => e j₁) ?_ ?_ ?_
            · intro j₁ hj₁
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, e, modSubLeftEquiv,
                Equiv.coe_fn_mk] at hj₁ ⊢
              exact hj₁
            · intro a₁ _ a₂ _ h; exact e.injective h
            · intro r hr
              refine ⟨e.symm r, ?_, e.apply_symm_apply r⟩
              have hr' := (Finset.mem_filter.mp hr).2
              have he : (e (e.symm r)).1 < D - G.degree v := by simpa [e.apply_symm_apply] using hr'
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
          rw [hbij, card_fin_filter_lt (by omega)]
        rw [hN_eq, Finset.card_union_of_disjoint hdisj, hcard_same, hcard_cross]
        omega
  · -- Neighborhood edge count of `x = (b, j, v)` in `H` equals that of `v` in `G`:
    intro x
    rcases x with ⟨b, j, v⟩
    suffices hcard_eq : (H.induce (H.neighborSet (b, j, v))).edgeFinset.card ≤
        (G.induce (G.neighborSet v)).edgeFinset.card by
      exact le_trans (Nat.cast_le.mpr hcard_eq) (hG.2 v)
    -- Every edge in `H[N_H(b, j, v)]` connects two same-fiber neighbors `(b, j, u₁)` and `(b, j, u₂)`:
    have hsame_fiber : ∀ y z : H.neighborSet (b, j, v),
        (H.induce (H.neighborSet (b, j, v))).Adj y z →
        y.1.1 = b ∧ y.1.2.1 = j ∧ G.Adj v y.1.2.2 ∧
        z.1.1 = b ∧ z.1.2.1 = j ∧ G.Adj v z.1.2.2 ∧ G.Adj y.1.2.2 z.1.2.2 := by
      intro y z hadj
      have hy : H.Adj (b, j, v) y.1 := y.2
      have hz : H.Adj (b, j, v) z.1 := z.2
      have hyz : H.Adj y.1 z.1 := hadj
      change regSuperAdj G D (b, j, v) y.1 at hy
      change regSuperAdj G D (b, j, v) z.1 at hz
      change regSuperAdj G D y.1 z.1 at hyz
      unfold regSuperAdj at hy hz hyz
      rcases hy with ⟨hy1, hy2, hy3⟩ | ⟨hbf_y, hy1, hyv, _⟩ | ⟨hbt_y, hy1, hyv, _⟩
      · rcases hz with ⟨hz1, hz2, hz3⟩ | ⟨hbf_z, hz1, hzv, _⟩ | ⟨hbt_z, hz1, hzv, _⟩
        · rcases hyz with ⟨_, _, hyz3⟩ | ⟨hyf, hzt, _, _⟩ | ⟨hyt, hzf, _, _⟩
          · exact ⟨hy1.symm, hy2.symm, hy3, hz1.symm, hz2.symm, hz3, hyz3⟩
          · rw [← hy1] at hyf; rw [← hz1] at hzt; rw [hyf] at hzt; cases hzt
          · rw [← hy1] at hyt; rw [← hz1] at hzf; rw [hyt] at hzf; cases hzf
        · have hvy_ne : y.1.2.2 ≠ z.1.2.2 := by
            intro heq; rw [heq, ← hzv] at hy3; exact G.ne_of_adj hy3 rfl
          rcases hyz with ⟨hbool, _, _⟩ | ⟨_, _, heq, _⟩ | ⟨_, _, heq, _⟩
          · rw [← hy1, hz1, hbf_z] at hbool; cases hbool
          · exact False.elim (hvy_ne heq)
          · exact False.elim (hvy_ne heq)
        · have hvy_ne : y.1.2.2 ≠ z.1.2.2 := by
            intro heq; rw [heq, ← hzv] at hy3; exact G.ne_of_adj hy3 rfl
          rcases hyz with ⟨hbool, _, _⟩ | ⟨_, _, heq, _⟩ | ⟨_, _, heq, _⟩
          · rw [← hy1, hz1, hbt_z] at hbool; cases hbool
          · exact False.elim (hvy_ne heq)
          · exact False.elim (hvy_ne heq)
      · rcases hz with ⟨hz1, _, hz3⟩ | ⟨_, hz1, hzv, _⟩ | ⟨hbt_z, _, _, _⟩
        · have hzy_ne : y.1.2.2 ≠ z.1.2.2 := by
            intro heq; rw [← heq, ← hyv] at hz3; exact G.ne_of_adj hz3 rfl
          rcases hyz with ⟨hbool, _, _⟩ | ⟨_, _, heq, _⟩ | ⟨_, _, heq, _⟩
          · rw [hy1, ← hz1, hbf_y] at hbool; cases hbool
          · exact False.elim (hzy_ne heq)
          · exact False.elim (hzy_ne heq)
        · rcases hyz with ⟨_, _, hadj_vv⟩ | ⟨hyf, _, _, _⟩ | ⟨_, hzf, _, _⟩
          · rw [← hyv, ← hzv] at hadj_vv; exact False.elim (G.ne_of_adj hadj_vv rfl)
          · rw [hy1] at hyf; cases hyf
          · rw [hz1] at hzf; cases hzf
        · rw [hbf_y] at hbt_z; cases hbt_z
      · rcases hz with ⟨hz1, _, hz3⟩ | ⟨hbf_z, _, _, _⟩ | ⟨_, hz1, hzv, _⟩
        · have hzy_ne : y.1.2.2 ≠ z.1.2.2 := by
            intro heq; rw [← heq, ← hyv] at hz3; exact G.ne_of_adj hz3 rfl
          rcases hyz with ⟨hbool, _, _⟩ | ⟨_, _, heq, _⟩ | ⟨_, _, heq, _⟩
          · rw [hy1, ← hz1, hbt_y] at hbool; cases hbool
          · exact False.elim (hzy_ne heq)
          · exact False.elim (hzy_ne heq)
        · rw [hbt_y] at hbf_z; cases hbf_z
        · rcases hyz with ⟨_, _, hadj_vv⟩ | ⟨_, hzt, _, _⟩ | ⟨hyt, _, _, _⟩
          · rw [← hyv, ← hzv] at hadj_vv; exact False.elim (G.ne_of_adj hadj_vv rfl)
          · rw [hz1] at hzt; cases hzt
          · rw [hy1] at hyt; cases hyt
    -- Map `(G.induce (G.neighborSet v)).edgeFinset` surjectively onto `(H.induce ...).edgeFinset`:
    let g_vert : G.neighborSet v → H.neighborSet (b, j, v) := fun u =>
      ⟨(b, j, u.1), (H.mem_neighborSet (b, j, v) (b, j, u.1)).mpr (Or.inl ⟨rfl, rfl, u.2⟩)⟩
    have hsub : (H.induce (H.neighborSet (b, j, v))).edgeFinset ⊆
        (G.induce (G.neighborSet v)).edgeFinset.image (Sym2.map g_vert) := by
      intro e he
      induction e using Sym2.ind with
      | _ y z =>
          have hadj : (H.induce (H.neighborSet (b, j, v))).Adj y z :=
            (SimpleGraph.mem_edgeFinset.mp he)
          rcases hsame_fiber y z hadj with ⟨hy1, hy2, hy3, hz1, hz2, hz3, hyz⟩
          refine Finset.mem_image.mpr ⟨s(⟨y.1.2.2, hy3⟩, ⟨z.1.2.2, hz3⟩), ?_, ?_⟩
          · exact SimpleGraph.mem_edgeFinset.mpr hyz
          · change s(g_vert ⟨y.1.2.2, hy3⟩, g_vert ⟨z.1.2.2, hz3⟩) = s(y, z)
            congr 1
            · apply Subtype.ext
              rcases y with ⟨⟨by_, jy, uy⟩, _⟩
              dsimp only at hy1 hy2 ⊢
              subst hy1 hy2; rfl
            · apply Subtype.ext
              rcases z with ⟨⟨bz_, jz, uz⟩, _⟩
              dsimp only at hz1 hz2 ⊢
              subst hz1 hz2; rfl
    exact le_trans (Finset.card_le_card hsub) Finset.card_image_le

end RegularSupergraph

/-! ## Stability of Local Sparsity Under `μ`-Quasirandomness (BPP Lemma 3.20) -/

section SparsityStability

/-- Twice the number of edges in an induced neighborhood `(G.induce (G.neighborSet v))` equals
`∑ w ∈ G.neighborFinset v, (G.neighborFinset v ∩ G.neighborFinset w).card`. -/
private lemma two_mul_card_nhbd_edges_eq_sum_common {α : Type*} [Fintype α] [DecidableEq α]
    (J : SimpleGraph α) [DecidableRel J.Adj] (v : α) :
    2 * (J.induce (J.neighborSet v)).edgeFinset.card =
      ∑ w ∈ J.neighborFinset v, (J.neighborFinset v ∩ J.neighborFinset w).card := by
  let H_v := J.induce (J.neighborSet v)
  have hdeg_sum := SimpleGraph.sum_degrees_eq_twice_card_edges H_v
  rw [← hdeg_sum]
  -- Sum over `x : J.neighborSet v` equals sum over `w ∈ J.neighborFinset v`:
  have hdeg_x : ∀ x : J.neighborSet v,
      H_v.degree x = (J.neighborFinset v ∩ J.neighborFinset x.1).card := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun y _ => y.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro y hy
      have hadj : J.Adj x.1 y.1 := (SimpleGraph.mem_neighborFinset H_v x y).mp hy
      exact Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset J v y.1).mpr y.2,
         (SimpleGraph.mem_neighborFinset J x.1 y.1).mpr hadj⟩
    · intro w hw
      rcases Finset.mem_inter.mp hw with ⟨hwv, hwx⟩
      exact ⟨⟨w, (SimpleGraph.mem_neighborFinset J v w).mp hwv⟩,
        (SimpleGraph.mem_neighborFinset H_v x _).mpr
          ((SimpleGraph.mem_neighborFinset J x.1 w).mp hwx), rfl⟩
  simp_rw [hdeg_x]
  refine Finset.sum_bij (fun (x : J.neighborSet v) _ => x.1) ?_
    (fun _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
  · intro x _; exact (SimpleGraph.mem_neighborFinset J v x.1).mpr x.2
  · intro w hw
    exact ⟨⟨w, (SimpleGraph.mem_neighborFinset J v w).mp hw⟩, Finset.mem_univ _, rfl⟩

/-- Deterministic stability of scale-explicit local sparsity on a `μ`-quasirandom induced subgraph
(`1810.06704`, Lemma 3.20): if `IsLocallySparseAt G D σ` (`0 ≤ σ ≤ 1`, `8 ≤ D`), `1 / 2 ≤ μ ≤ 1`,
`1 ≤ δ`, `32 * δ ≤ ι'' * (D : ℝ)` (`0 < ι''`), and every pair `u, v : V` satisfies
`|N_G(u) ∩ N_G(v) ∩ U| ≤ μ * |N_G(u) ∩ N_G(v)| + δ`, then `G.induce (U : Set V)` satisfies
`IsLocallySparseAt (G.induce (U : Set V)) (Nat.floor (μ * (D : ℝ) + δ)) (σ - ι'')`. -/
theorem isLocallySparseAt_induce_of_quasirandom {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ} {σ μ δ ι'' : ℝ}
    (U : Finset V)
    (hD : 8 ≤ D) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hμ_lo : 1 / 2 ≤ μ) (hμ_hi : μ ≤ 1)
    (hδ1 : 1 ≤ δ) (hι'' : 0 < ι'') (hδ_small : 32 * δ ≤ ι'' * (D : ℝ))
    (hG : IsLocallySparseAt G D σ)
    (hdeg_U : ∀ u : V, (((G.neighborFinset u ∩ U).card : ℕ) : ℝ) ≤ μ * (D : ℝ) + δ)
    (hqr : ∀ u v : V, u ≠ v →
      (((G.neighborFinset u ∩ G.neighborFinset v ∩ U).card : ℕ) : ℝ) ≤
        μ * (((G.neighborFinset u ∩ G.neighborFinset v).card : ℕ) : ℝ) + δ) :
    IsLocallySparseAt (G.induce (U : Set V)) (Nat.floor (μ * (D : ℝ) + δ)) (σ - ι'') := by
  set D' : ℕ := Nat.floor (μ * (D : ℝ) + δ)
  let G' := G.induce (U : Set V)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
  have hμD_nn : 0 ≤ μ * (D : ℝ) + δ := by positivity
  have hD'_le : (D' : ℝ) ≤ μ * (D : ℝ) + δ := Nat.floor_le hμD_nn
  have hD'_gt : μ * (D : ℝ) + δ - 1 < (D' : ℝ) := by
    have := Nat.lt_floor_add_one (μ * (D : ℝ) + δ)
    linarith
  have hμD_le_D' : μ * (D : ℝ) ≤ (D' : ℝ) := by linarith
  have hN'_eq : ∀ x : (U : Set V),
      (G'.neighborFinset x).card = (G.neighborFinset x.1 ∩ U).card := by
    intro x
    refine Finset.card_bij (fun y _ => y.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro y hy
      have hadj : G.Adj x.1 y.1 := (SimpleGraph.mem_neighborFinset G' x y).mp hy
      exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G x.1 y.1).mpr hadj, y.2⟩
    · intro w hw
      rcases Finset.mem_inter.mp hw with ⟨hwx, hwU⟩
      exact ⟨⟨w, hwU⟩,
        (SimpleGraph.mem_neighborFinset G' x _).mpr ((SimpleGraph.mem_neighborFinset G x.1 w).mp hwx),
        rfl⟩
  refine ⟨?_, ?_⟩
  · -- Maximum degree bound `≤ D'`:
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hN'_eq x]
    exact Nat.le_floor (hdeg_U x.1)
  · -- Neighborhood edge bound in `G'`:
    intro x
    have h2E' : (2 : ℝ) * (((G'.induce (G'.neighborSet x)).edgeFinset.card : ℕ) : ℝ) =
        ∑ v ∈ G.neighborFinset x.1 ∩ U,
          (((G.neighborFinset x.1 ∩ G.neighborFinset v ∩ U).card : ℕ) : ℝ) := by
      have hnat := two_mul_card_nhbd_edges_eq_sum_common G' x
      have hcast : (2 : ℝ) * (((G'.induce (G'.neighborSet x)).edgeFinset.card : ℕ) : ℝ) =
          ∑ y ∈ G'.neighborFinset x,
            (((G'.neighborFinset x ∩ G'.neighborFinset y).card : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [hcast]
      refine Finset.sum_bij (fun y _ => y.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_ ?_
      · intro y hy
        have hadj : G.Adj x.1 y.1 := (SimpleGraph.mem_neighborFinset G' x y).mp hy
        exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G x.1 y.1).mpr hadj, y.2⟩
      · intro v hv
        rcases Finset.mem_inter.mp hv with ⟨hvx, hvU⟩
        exact ⟨⟨v, hvU⟩, (SimpleGraph.mem_neighborFinset G' x _).mpr
          ((SimpleGraph.mem_neighborFinset G x.1 v).mp hvx), rfl⟩
      · intro y _
        congr 1
        refine Finset.card_bij (fun z _ => z.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
        · intro z hz
          rcases Finset.mem_inter.mp hz with ⟨hzx, hzy⟩
          exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
            ⟨(SimpleGraph.mem_neighborFinset G x.1 z.1).mpr ((SimpleGraph.mem_neighborFinset G' x z).mp hzx),
             (SimpleGraph.mem_neighborFinset G y.1 z.1).mpr ((SimpleGraph.mem_neighborFinset G' y z).mp hzy)⟩,
            z.2⟩
        · intro w hw
          rcases Finset.mem_inter.mp hw with ⟨hwxy, hwU⟩
          rcases Finset.mem_inter.mp hwxy with ⟨hwx, hwy⟩
          exact ⟨⟨w, hwU⟩, Finset.mem_inter.mpr
            ⟨(SimpleGraph.mem_neighborFinset G' x _).mpr ((SimpleGraph.mem_neighborFinset G x.1 w).mp hwx),
             (SimpleGraph.mem_neighborFinset G' y _).mpr ((SimpleGraph.mem_neighborFinset G y.1 w).mp hwy)⟩,
            rfl⟩
    have h2E : (2 : ℝ) * (((G.induce (G.neighborSet x.1)).edgeFinset.card : ℕ) : ℝ) =
        ∑ w ∈ G.neighborFinset x.1,
          (((G.neighborFinset x.1 ∩ G.neighborFinset w).card : ℕ) : ℝ) := by
      exact_mod_cast two_mul_card_nhbd_edges_eq_sum_common G x.1
    have hNx_le : ((G.neighborFinset x.1).card : ℝ) ≤ (D : ℝ) := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact Nat.cast_le.mpr (hG.1 x.1)
    have hNxU_le : ((G.neighborFinset x.1 ∩ U).card : ℝ) ≤ (D : ℝ) :=
      le_trans (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)) hNx_le
    -- First application of `hqr`:
    have hstep1 :
        (∑ v ∈ G.neighborFinset x.1 ∩ U,
          (((G.neighborFinset x.1 ∩ G.neighborFinset v ∩ U).card : ℕ) : ℝ)) ≤
          μ * (∑ v ∈ G.neighborFinset x.1 ∩ U,
            (((G.neighborFinset x.1 ∩ G.neighborFinset v).card : ℕ) : ℝ)) + (D : ℝ) * δ := by
      calc
        (∑ v ∈ G.neighborFinset x.1 ∩ U,
            (((G.neighborFinset x.1 ∩ G.neighborFinset v ∩ U).card : ℕ) : ℝ))
            ≤ ∑ v ∈ G.neighborFinset x.1 ∩ U,
                (μ * (((G.neighborFinset x.1 ∩ G.neighborFinset v).card : ℕ) : ℝ) + δ) :=
              Finset.sum_le_sum fun v hv =>
                hqr x.1 v (G.ne_of_adj ((SimpleGraph.mem_neighborFinset G x.1 v).mp
                  (Finset.mem_inter.mp hv).1))
        _ = μ * (∑ v ∈ G.neighborFinset x.1 ∩ U,
              (((G.neighborFinset x.1 ∩ G.neighborFinset v).card : ℕ) : ℝ)) +
              ((G.neighborFinset x.1 ∩ U).card : ℝ) * δ := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        _ ≤ μ * (∑ v ∈ G.neighborFinset x.1 ∩ U,
              (((G.neighborFinset x.1 ∩ G.neighborFinset v).card : ℕ) : ℝ)) + (D : ℝ) * δ :=
              add_le_add_right (mul_le_mul_of_nonneg_right hNxU_le (le_trans zero_le_one hδ1)) _
    -- Double-counting swap on `(v, w) ∈ (N(x) ∩ U) × N(x)` with `G.Adj v w`:
    have hswap :
        (∑ v ∈ G.neighborFinset x.1 ∩ U,
          (((G.neighborFinset x.1 ∩ G.neighborFinset v).card : ℕ) : ℝ)) =
        ∑ w ∈ G.neighborFinset x.1,
          (((G.neighborFinset x.1 ∩ G.neighborFinset w ∩ U).card : ℕ) : ℝ) := by
      have hL : ∀ v, (((G.neighborFinset x.1 ∩ G.neighborFinset v).card : ℕ) : ℝ) =
          ∑ w ∈ G.neighborFinset x.1, if G.Adj v w then (1 : ℝ) else 0 := by
        intro v
        have hflt : G.neighborFinset x.1 ∩ G.neighborFinset v =
            (G.neighborFinset x.1).filter (G.Adj v) := by
          ext w; simp [SimpleGraph.mem_neighborFinset]
        rw [hflt, Finset.sum_boole]
      have hR : ∀ w, (((G.neighborFinset x.1 ∩ G.neighborFinset w ∩ U).card : ℕ) : ℝ) =
          ∑ v ∈ G.neighborFinset x.1 ∩ U, if G.Adj v w then (1 : ℝ) else 0 := by
        intro w
        have hflt : G.neighborFinset x.1 ∩ G.neighborFinset w ∩ U =
            (G.neighborFinset x.1 ∩ U).filter (fun v => G.Adj v w) := by
          ext v
          simp only [Finset.mem_inter, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
          rw [G.adj_comm w v]
          tauto
        rw [hflt, Finset.sum_boole]
      simp_rw [hL, hR]
      exact Finset.sum_comm
    -- Second application of `hqr`:
    have hstep2 :
        (∑ w ∈ G.neighborFinset x.1,
          (((G.neighborFinset x.1 ∩ G.neighborFinset w ∩ U).card : ℕ) : ℝ)) ≤
          μ * (2 * (((G.induce (G.neighborSet x.1)).edgeFinset.card : ℕ) : ℝ)) + (D : ℝ) * δ := by
      rw [h2E]
      calc
        (∑ w ∈ G.neighborFinset x.1,
            (((G.neighborFinset x.1 ∩ G.neighborFinset w ∩ U).card : ℕ) : ℝ))
            ≤ ∑ w ∈ G.neighborFinset x.1,
                (μ * (((G.neighborFinset x.1 ∩ G.neighborFinset w).card : ℕ) : ℝ) + δ) :=
              Finset.sum_le_sum fun w hw =>
                hqr x.1 w (G.ne_of_adj ((SimpleGraph.mem_neighborFinset G x.1 w).mp hw))
        _ = μ * (∑ w ∈ G.neighborFinset x.1,
              (((G.neighborFinset x.1 ∩ G.neighborFinset w).card : ℕ) : ℝ)) +
              ((G.neighborFinset x.1).card : ℝ) * δ := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        _ ≤ μ * (∑ w ∈ G.neighborFinset x.1,
              (((G.neighborFinset x.1 ∩ G.neighborFinset w).card : ℕ) : ℝ)) + (D : ℝ) * δ :=
              add_le_add_right (mul_le_mul_of_nonneg_right hNx_le (le_trans zero_le_one hδ1)) _
    have hμ_nn : 0 ≤ μ := by linarith
    have hE'_le1 :
        (((G'.induce (G'.neighborSet x)).edgeFinset.card : ℕ) : ℝ) ≤
          μ ^ 2 * (((G.induce (G.neighborSet x.1)).edgeFinset.card : ℕ) : ℝ) + (D : ℝ) * δ := by
      have hcomb := mul_le_mul_of_nonneg_left (hswap ▸ hstep2) hμ_nn
      have hμDδ : μ * ((D : ℝ) * δ) ≤ 1 * ((D : ℝ) * δ) :=
        mul_le_mul_of_nonneg_right hμ_hi (by positivity)
      linarith [h2E', hstep1, hcomb, hμDδ]
    have hE_orig := hG.2 x.1
    have hE'_le2 :
        (((G'.induce (G'.neighborSet x)).edgeFinset.card : ℕ) : ℝ) ≤
          (1 - σ) * (μ ^ 2 * ((D : ℝ) * ((D : ℝ) - 1) / 2)) + (D : ℝ) * δ := by
      have hm := mul_le_mul_of_nonneg_left hE_orig (sq_nonneg μ)
      linarith
    have hbinom_μ :
        μ ^ 2 * ((D : ℝ) * ((D : ℝ) - 1) / 2) ≤
          (D' : ℝ) * ((D' : ℝ) - 1) / 2 + (D' : ℝ) / 2 := by
      have hμD_nn0 : 0 ≤ μ * (D : ℝ) := mul_nonneg hμ_nn (le_of_lt hD_pos)
      have hsq : μ ^ 2 * (D : ℝ) ^ 2 ≤ (D' : ℝ) ^ 2 := by
        have := mul_self_le_mul_self hμD_nn0 hμD_le_D'
        linarith [show (μ * (D : ℝ)) * (μ * (D : ℝ)) = μ ^ 2 * (D : ℝ) ^ 2 by ring,
          show (D' : ℝ) * (D' : ℝ) = (D' : ℝ) ^ 2 by ring]
      have hμ2D : 0 ≤ μ ^ 2 * (D : ℝ) := by positivity
      linarith
    have hD'_half_le : (1 - σ) * ((D' : ℝ) / 2) ≤ (D : ℝ) * δ := by
      have h1mσ : 1 - σ ≤ 1 := by linarith
      have hD'_nn : 0 ≤ (D' : ℝ) / 2 := by positivity
      have h1 : (1 - σ) * ((D' : ℝ) / 2) ≤ 1 * ((D' : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right h1mσ hD'_nn
      have hD_ge8 : (8 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      have h2 : (D' : ℝ) ≤ (D : ℝ) + δ := by nlinarith [hD'_le, hμ_hi, hD_pos]
      nlinarith [hδ1, hD_ge8]
    have hD'_binom_lo : (D : ℝ) ^ 2 / 16 ≤ (D' : ℝ) * ((D' : ℝ) - 1) / 2 := by
      have hD_ge8 : (8 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      have hD'_ge : (D : ℝ) / 2 ≤ (D' : ℝ) := by nlinarith [hμD_le_D', hμ_lo, hD_ge8]
      have hD'_ge4 : (4 : ℝ) ≤ (D' : ℝ) := by linarith
      have hD'm1 : (D : ℝ) / 4 ≤ (D' : ℝ) - 1 := by linarith
      nlinarith
    have h2Dδ_le : 2 * (D : ℝ) * δ ≤ ι'' * ((D' : ℝ) * ((D' : ℝ) - 1) / 2) := by
      calc
        2 * (D : ℝ) * δ = (32 * δ * (D : ℝ)) / 16 := by ring
        _ ≤ (ι'' * (D : ℝ) * (D : ℝ)) / 16 := by
              apply div_le_div_of_nonneg_right _ (by positivity)
              exact mul_le_mul_of_nonneg_right hδ_small (le_of_lt hD_pos)
        _ = ι'' * ((D : ℝ) ^ 2 / 16) := by ring
        _ ≤ ι'' * ((D' : ℝ) * ((D' : ℝ) - 1) / 2) :=
              mul_le_mul_of_nonneg_left hD'_binom_lo (le_of_lt hι'')
    have h1mσ_nn : 0 ≤ 1 - σ := by linarith
    have hm_binom := mul_le_mul_of_nonneg_left hbinom_μ h1mσ_nn
    linarith

end SparsityStability

/-! ## Color-Regular Blowup and Exact Measure-Preserving Priority Coupling (Claim 2.6, Part 2) -/

section ColorRegularBlowup

/-- General Fubini projection lemma for `unifProb`: if `Ψ : (Π i : ι₁, Ω₁ i) ≃ (Π j : ι₂, Ω₂ j) × γ`
with `Nonempty γ` satisfies `∀ ω, E₁ ω ↔ E₂ (Ψ ω).1`, then `unifProb E₁ = unifProb E₂`. -/
private lemma unifProb_eq_of_equiv_prod_fst
    {α β δ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype δ] [DecidableEq δ]
    {k Q : ℕ} (hk : 0 < k) (hQ : 0 < Q)
    (Ψ : PrioritySpace α k Q ≃ PrioritySpace β k Q × PrioritySpace δ k Q)
    {E₁ : PrioritySpace α k Q → Prop} {E₂ : PrioritySpace β k Q → Prop}
    (hiff : ∀ ω, E₁ ω ↔ E₂ (Ψ ω).1) :
    unifProb E₁ = unifProb E₂ := by
  let γ := PrioritySpace δ k Q
  have hne_coord : Nonempty (PriorityCoord k Q) := nonempty_priorityCoord hk hQ
  have hne_γ : Nonempty γ := ⟨fun _ => (⟨0, hk⟩, ⟨0, hQ⟩)⟩
  have hcard_tot : Fintype.card (PrioritySpace α k Q) =
      Fintype.card (PrioritySpace β k Q) * Fintype.card γ := by
    rw [Fintype.card_congr Ψ, Fintype.card_prod]
  let dec₁ : DecidablePred E₁ := Classical.decPred E₁
  let dec₂ : DecidablePred E₂ := Classical.decPred E₂
  have hcard_flt : (@Finset.filter _ E₁ dec₁ Finset.univ).card =
      (@Finset.filter _ E₂ dec₂ Finset.univ).card * Fintype.card γ := by
    have hprod_card : ((@Finset.filter _ E₂ dec₂ Finset.univ) ×ˢ
        (Finset.univ : Finset γ)).card =
        (@Finset.filter _ E₂ dec₂ Finset.univ).card * Fintype.card γ := by
      rw [Finset.card_product, Finset.card_univ]
    rw [← hprod_card]
    refine Finset.card_bij (fun ω _ => Ψ ω) ?_ (fun _ _ _ _ h => Ψ.injective h) ?_
    · intro ω hω
      have hE₁ : E₁ ω := (@Finset.mem_filter _ E₁ dec₁ _ _).mp hω |>.2
      exact Finset.mem_product.mpr
        ⟨(@Finset.mem_filter _ E₂ dec₂ _ _).mpr ⟨Finset.mem_univ _, (hiff ω).mp hE₁⟩,
         Finset.mem_univ _⟩
    · intro p hp
      have hE₂ : E₂ p.1 := (@Finset.mem_filter _ E₂ dec₂ _ _).mp (Finset.mem_product.mp hp).1 |>.2
      refine ⟨Ψ.symm p, (@Finset.mem_filter _ E₁ dec₁ _ _).mpr ⟨Finset.mem_univ _, ?_⟩,
        Ψ.apply_symm_apply p⟩
      rw [hiff, Ψ.apply_symm_apply]
      exact hE₂
  rw [unifProb_eq_card_filter_div E₁ dec₁, unifProb_eq_card_filter_div E₂ dec₂,
    hcard_flt, hcard_tot]
  push_cast
  have hγ_ne : (Fintype.card γ : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (@Fintype.card_pos γ _ hne_γ))
  have hne_β : Nonempty (PrioritySpace β k Q) := ⟨fun _ => (⟨0, hk⟩, ⟨0, hQ⟩)⟩
  have hΩ₂_ne : (Fintype.card (PrioritySpace β k Q) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (@Fintype.card_pos (PrioritySpace β k Q) _ hne_β))
  field_simp [hγ_ne, hΩ₂_ne]

private lemma mul_sub_one_mul {m k : ℕ} (hm : 0 < m) : m * k - k = (m - 1) * k := by
  cases m with
  | zero => omega
  | succ m' => simp [Nat.succ_mul]

/-- Enumeration of the complement `Finset.univ \ L w` of a `k`-element list inside `Fin (m * k)`. -/
noncomputable def complListEquiv {W : Type*} {m k : ℕ} (hm : 0 < m)
    (L : W → Finset (Fin (m * k))) (hL : ∀ w, (L w).card = k) (w : W) :
    Fin ((m - 1) * k) ≃ ↑((Finset.univ : Finset (Fin (m * k))) \ L w) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, hL w, mul_sub_one_mul hm])

/-- Block list assignment on `W × Fin m` extending `L` on fiber `0` and partitioning `Fin (m * k)`
into `m` blocks of size `k` at every vertex `w : W`. -/
lemma blockList_compl_idx_lt {m k : ℕ} (i : Fin m) (hi0 : i.1 ≠ 0) (t : Fin k) :
    (i.1 - 1) * k + t.1 < (m - 1) * k := by
  have hx : i.1 < m := i.2
  have h1 : i.1 - 1 + 1 ≤ m - 1 := by omega
  calc (i.1 - 1) * k + t.1 < (i.1 - 1) * k + k := Nat.add_lt_add_left t.2 _
    _ = (i.1 - 1 + 1) * k := by ring
    _ ≤ (m - 1) * k := Nat.mul_le_mul_right k h1

noncomputable def blockList {W : Type*} {m k : ℕ} (hm : 0 < m)
    (L : W → Finset (Fin (m * k))) (hL : ∀ w, (L w).card = k) (x : W × Fin m) :
    Finset (Fin (m * k)) :=
  if h0 : x.2.1 = 0 then
    L x.1
  else
    (Finset.univ : Finset (Fin k)).image (fun t : Fin k =>
      (complListEquiv hm L hL x.1 ⟨(x.2.1 - 1) * k + t.1, blockList_compl_idx_lt x.2 h0 t⟩).1)

lemma blockList_zero {W : Type*} {m k : ℕ} (hm : 0 < m)
    (L : W → Finset (Fin (m * k))) (hL : ∀ w, (L w).card = k) (w : W) :
    blockList hm L hL (w, ⟨0, hm⟩) = L w := by
  unfold blockList
  simp

lemma blockList_card {W : Type*} {m k : ℕ} (hm : 0 < m)
    (L : W → Finset (Fin (m * k))) (hL : ∀ w, (L w).card = k) (x : W × Fin m) :
    (blockList hm L hL x).card = k := by
  unfold blockList
  split_ifs with h0
  · exact hL x.1
  · rw [Finset.card_image_of_injective]
    · simp
    · intro t₁ t₂ heq
      have hsub : complListEquiv hm L hL x.1 ⟨(x.2.1 - 1) * k + t₁.1, blockList_compl_idx_lt x.2 h0 t₁⟩ =
          complListEquiv hm L hL x.1 ⟨(x.2.1 - 1) * k + t₂.1, blockList_compl_idx_lt x.2 h0 t₂⟩ :=
        Subtype.ext heq
      have hinj := (complListEquiv hm L hL x.1).injective hsub
      have hval : (x.2.1 - 1) * k + t₁.1 = (x.2.1 - 1) * k + t₂.1 := congrArg Fin.val hinj
      exact Fin.ext (by omega)

lemma existsUnique_blockList_mem {W : Type*} {m k : ℕ} (hk : 0 < k) (hm : 0 < m)
    (L : W → Finset (Fin (m * k))) (hL : ∀ w, (L w).card = k) (w : W) (a : Fin (m * k)) :
    ∃! i : Fin m, a ∈ blockList hm L hL (w, i) := by
  by_cases ha : a ∈ L w
  · refine ⟨⟨0, hm⟩, ?_, ?_⟩
    · simpa [blockList_zero] using ha
    · intro i hi
      unfold blockList at hi
      dsimp only at hi
      by_cases hi0 : i.1 = 0
      · exact Fin.ext hi0
      · simp only [hi0, ↓reduceDIte] at hi
        rcases Finset.mem_image.mp hi with ⟨t, _, ht⟩
        have hmem := (complListEquiv hm L hL w ⟨(i.1 - 1) * k + t.1, blockList_compl_idx_lt i hi0 t⟩).2
        rw [ht] at hmem
        exact False.elim ((Finset.mem_sdiff.mp hmem).2 ha)
  · have ha_compl : a ∈ (Finset.univ : Finset (Fin (m * k))) \ L w :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩
    let r : Fin ((m - 1) * k) := (complListEquiv hm L hL w).symm ⟨a, ha_compl⟩
    have hr_lt : r.1 / k < m - 1 := Nat.div_lt_of_lt_mul (by
      have := r.2; linarith [show (m - 1) * k = k * (m - 1) by ring])
    have hidx_lt : r.1 / k + 1 < m := by omega
    let idx : Fin m := ⟨r.1 / k + 1, hidx_lt⟩
    let rem : Fin k := ⟨r.1 % k, Nat.mod_lt _ hk⟩
    have hidx_ne0 : idx.1 ≠ 0 := Nat.succ_ne_zero (r.1 / k)
    have hr_eq : (idx.1 - 1) * k + rem.1 = r.1 := by
      change (r.1 / k + 1 - 1) * k + r.1 % k = r.1
      rw [Nat.add_sub_cancel, mul_comm, Nat.div_add_mod]
    refine ⟨idx, ?_, ?_⟩
    · unfold blockList
      dsimp only
      simp only [hidx_ne0, ↓reduceDIte]
      refine Finset.mem_image.mpr ⟨rem, Finset.mem_univ _, ?_⟩
      have hfin : (⟨(idx.1 - 1) * k + rem.1, blockList_compl_idx_lt idx hidx_ne0 rem⟩ :
          Fin ((m - 1) * k)) = r := Fin.ext hr_eq
      rw [hfin, (complListEquiv hm L hL w).apply_symm_apply]
    · intro i hi
      unfold blockList at hi
      dsimp only at hi
      by_cases hi0 : i.1 = 0
      · simp only [hi0, ↓reduceDIte] at hi
        exact False.elim (ha hi)
      · simp only [hi0, ↓reduceDIte] at hi
        rcases Finset.mem_image.mp hi with ⟨t, _, ht⟩
        have hsub : complListEquiv hm L hL w
            ⟨(i.1 - 1) * k + t.1, blockList_compl_idx_lt i hi0 t⟩ = ⟨a, ha_compl⟩ :=
          Subtype.ext ht
        have hsymm : (⟨(i.1 - 1) * k + t.1, blockList_compl_idx_lt i hi0 t⟩ : Fin ((m - 1) * k)) = r := by
          simpa [r] using congrArg (complListEquiv hm L hL w).symm hsub
        have hval : (i.1 - 1) * k + t.1 = r.1 := congrArg Fin.val hsymm
        have hdiv : r.1 / k = i.1 - 1 := by
          rw [← hval, mul_comm (i.1 - 1) k, Nat.mul_add_div hk, Nat.div_eq_of_lt t.2, add_zero]
        apply Fin.ext
        dsimp only [idx]
        omega

/-- Unique block index `i : Fin m` at vertex `w` whose block list contains color `a`. -/
noncomputable def blockIdx {W : Type*} {m k : ℕ} (hk : 0 < k) (hm : 0 < m)
    (L : W → Finset (Fin (m * k))) (hL : ∀ w, (L w).card = k) (w : W) (a : Fin (m * k)) :
    Fin m :=
  Classical.choose (existsUnique_blockList_mem hk hm L hL w a).exists

lemma mem_blockList_iff_eq_blockIdx {W : Type*} {m k : ℕ} (hk : 0 < k) (hm : 0 < m)
    (L : W → Finset (Fin (m * k))) (hL : ∀ w, (L w).card = k)
    (w : W) (i : Fin m) (a : Fin (m * k)) :
    a ∈ blockList hm L hL (w, i) ↔ i = blockIdx hk hm L hL w a := by
  have hspec : a ∈ blockList hm L hL (w, blockIdx hk hm L hL w a) :=
    Classical.choose_spec (existsUnique_blockList_mem hk hm L hL w a).exists
  constructor
  · intro hi; exact (existsUnique_blockList_mem hk hm L hL w a).unique hi hspec
  · rintro rfl; exact hspec

/-- Bijection `Fin k ≃ blockList hm L hL x` used to sample a uniform tentative color from each
vertex's block list. -/
noncomputable def blockListEquiv {W : Type*} {m k : ℕ} (hm : 0 < m)
    (L : W → Finset (Fin (m * k))) (hL : ∀ w, (L w).card = k) (x : W × Fin m) :
    Fin k ≃ ↑(blockList hm L hL x) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, blockList_card hm L hL x])

/-- Tentative color `tentColor ∈ blockList x` chosen at `x : W × Fin m` in outcome `ω`. -/
noncomputable def tentColor {W : Type*} {m k Q : ℕ} (hm : 0 < m)
    (L : W → Finset (Fin (m * k))) (hL : ∀ w, (L w).card = k)
    (ω : PrioritySpace (W × Fin m) k Q) (x : W × Fin m) : Fin (m * k) :=
  (blockListEquiv hm L hL x (ω x).1).1

lemma tentColor_mem_blockList {W : Type*} {m k Q : ℕ} (hm : 0 < m)
    (L : W → Finset (Fin (m * k))) (hL : ∀ w, (L w).card = k)
    (ω : PrioritySpace (W × Fin m) k Q) (x : W × Fin m) :
    tentColor hm L hL ω x ∈ blockList hm L hL x :=
  (blockListEquiv hm L hL x (ω x).1).2

/-- Vertex `x : W × Fin m` retains its tentative color in the `m`-blowup of `H` iff `x` strictly
out-prioritizes every blowup neighbor `y` (`H.Adj x.1 y.1`) assigned the same tentative color. -/
def isRetained {W : Type*} (H : SimpleGraph W) {m k Q : ℕ} (hm : 0 < m)
    (L : W → Finset (Fin (m * k))) (hL : ∀ w, (L w).card = k)
    (ω : PrioritySpace (W × Fin m) k Q) (x : W × Fin m) : Prop :=
  ∀ y : W × Fin m, H.Adj x.1 y.1 →
    tentColor hm L hL ω y = tentColor hm L hL ω x → prio ω y < prio ω x

lemma isRetained_proper {W : Type*} (H : SimpleGraph W) {m k Q : ℕ} (hm : 0 < m)
    (L : W → Finset (Fin (m * k))) (hL : ∀ w, (L w).card = k)
    (ω : PrioritySpace (W × Fin m) k Q) {x y : W × Fin m}
    (hx : isRetained H hm L hL ω x) (hy : isRetained H hm L hL ω y) (hadj : H.Adj x.1 y.1) :
    tentColor hm L hL ω x ≠ tentColor hm L hL ω y := by
  intro heq
  have h1 : prio ω y < prio ω x := hx y hadj heq.symm
  have h2 : prio ω x < prio ω y := hy x (H.adj_symm hadj) heq
  omega

/-- Exact measure-preserving coupling from `PrioritySpace (W × Fin m) k Q` to `PrioritySpace W k Q`
for any fixed color `a : Fin (m * k)`: the color class `{w : W | (w, blockIdx w a)` retains `a}`
has the exact same joint distribution as `inIndepSet H ·` on `PrioritySpace W k Q`. -/
private def finPunchOut {m : ℕ} (i₀ i : Fin m) (hne : i ≠ i₀) : Fin (m - 1) :=
  if hlt : i.1 < i₀.1 then
    ⟨i.1, by have := i₀.2; omega⟩
  else
    ⟨i.1 - 1, by
      have hi : i.1 < m := i.2
      have hne_val : i.1 ≠ i₀.1 := fun h => hne (Fin.ext h)
      omega⟩

private def finPunchIn {m : ℕ} (i₀ : Fin m) (j : Fin (m - 1)) : Fin m :=
  if j.1 < i₀.1 then
    ⟨j.1, by have := i₀.2; omega⟩
  else
    ⟨j.1 + 1, by have := j.2; omega⟩

private lemma finPunchIn_ne {m : ℕ} (i₀ : Fin m) (j : Fin (m - 1)) :
    finPunchIn i₀ j ≠ i₀ := by
  unfold finPunchIn
  split_ifs with hlt
  · intro h; have : j.1 = i₀.1 := congrArg Fin.val h; omega
  · intro h; have : j.1 + 1 = i₀.1 := congrArg Fin.val h; omega

private lemma finPunchIn_punchOut {m : ℕ} (i₀ i : Fin m) (hne : i ≠ i₀) :
    finPunchIn i₀ (finPunchOut i₀ i hne) = i := by
  have hne_val : i.1 ≠ i₀.1 := fun h => hne (Fin.ext h)
  unfold finPunchOut finPunchIn
  by_cases hlt : i.1 < i₀.1
  · simp only [hlt, ↓reduceDIte, ↓reduceIte]
  · have hge : ¬ (i.1 - 1 < i₀.1) := by omega
    simp only [hlt, ↓reduceDIte, hge, ↓reduceIte]
    apply Fin.ext; dsimp only; omega

private lemma finPunchOut_punchIn {m : ℕ} (i₀ : Fin m) (j : Fin (m - 1)) :
    finPunchOut i₀ (finPunchIn i₀ j) (finPunchIn_ne i₀ j) = j := by
  unfold finPunchIn finPunchOut
  by_cases hlt : j.1 < i₀.1
  · simp only [hlt, ↓reduceIte, ↓reduceDIte]
  · have hge : ¬ (j.1 + 1 < i₀.1) := by omega
    simp only [hlt, ↓reduceIte, hge, ↓reduceDIte]
    apply Fin.ext; dsimp only; omega

private noncomputable def colorClassCouplingEquiv {W : Type*}
    {m k Q : ℕ} (hk : 0 < k) (hm : 0 < m)
    (L : W → Finset (Fin (m * k))) (hL : ∀ w, (L w).card = k) (a : Fin (m * k)) :
    PrioritySpace (W × Fin m) k Q ≃
      PrioritySpace W k Q × PrioritySpace (W × Fin (m - 1)) k Q := by
  let idx : W → Fin m := fun w => blockIdx hk hm L hL w a
  have hmem : ∀ w : W, a ∈ blockList hm L hL (w, idx w) := fun w =>
    (mem_blockList_iff_eq_blockIdx hk hm L hL w (idx w) a).mpr rfl
  let pos : ∀ w : W, Fin k := fun w =>
    (blockListEquiv hm L hL (w, idx w)).symm ⟨a, hmem w⟩
  let swapCoord : W → PriorityCoord k Q ≃ PriorityCoord k Q := fun w =>
    Equiv.prodCongr (Equiv.swap (pos w) ⟨0, hk⟩) (Equiv.refl (Fin Q))
  exact
    { toFun := fun ω =>
        (fun w => swapCoord w (ω (w, idx w)),
         fun y => ω (y.1, finPunchIn (idx y.1) y.2))
      invFun := fun p x =>
        if h : x.2 = idx x.1 then
          (swapCoord x.1).symm (p.1 x.1)
        else
          p.2 (x.1, finPunchOut (idx x.1) x.2 h)
      left_inv := fun ω => by
        funext x
        dsimp only
        by_cases h : x.2 = idx x.1
        · simp only [h, ↓reduceDIte]
          have hx : (x.1, idx x.1) = x := Prod.ext rfl h.symm
          rw [Equiv.symm_apply_apply, hx]
        · simp only [h, ↓reduceDIte, finPunchIn_punchOut]
      right_inv := fun p => by
        rcases p with ⟨ω₁, ω₂⟩
        apply Prod.ext
        · funext w
          dsimp only
          simp only [↓reduceDIte, Equiv.apply_symm_apply]
        · funext y
          dsimp only
          have hne : finPunchIn (idx y.1) y.2 ≠ idx y.1 := finPunchIn_ne (idx y.1) y.2
          simp only [hne, ↓reduceDIte, finPunchOut_punchIn] }

private lemma colorClassCoupling_spec {W : Type*}
    (H : SimpleGraph W) {m k Q : ℕ} (hk : 0 < k) (hm : 0 < m)
    (L : W → Finset (Fin (m * k))) (hL : ∀ w, (L w).card = k) (a : Fin (m * k))
    (ω : PrioritySpace (W × Fin m) k Q) (w : W) :
    (isRetained H hm L hL ω (w, blockIdx hk hm L hL w a) ∧
      tentColor hm L hL ω (w, blockIdx hk hm L hL w a) = a) ↔
    inIndepSet H (colorClassCouplingEquiv hk hm L hL a ω).1 w := by
  let idx : W → Fin m := fun u => blockIdx hk hm L hL u a
  have hmem : ∀ u : W, a ∈ blockList hm L hL (u, idx u) := fun u =>
    (mem_blockList_iff_eq_blockIdx hk hm L hL u (idx u) a).mpr rfl
  let pos : ∀ u : W, Fin k := fun u =>
    (blockListEquiv hm L hL (u, idx u)).symm ⟨a, hmem u⟩
  have hfst_eq : ∀ u : W,
      ((colorClassCouplingEquiv hk hm L hL a ω).1 u).1 =
        Equiv.swap (pos u) ⟨0, hk⟩ (ω (u, idx u)).1 := fun _ => rfl
  have htent_iff : ∀ u : W,
      tentColor hm L hL ω (u, idx u) = a ↔
        isAct (colorClassCouplingEquiv hk hm L hL a ω).1 u := by
    intro u
    unfold isAct
    rw [hfst_eq u]
    constructor
    · intro hcol
      have hsub : blockListEquiv hm L hL (u, idx u) (ω (u, idx u)).1 = ⟨a, hmem u⟩ :=
        Subtype.ext hcol
      have heq : (ω (u, idx u)).1 = pos u := by
        dsimp only [pos]
        rw [← hsub, Equiv.symm_apply_apply]
      rw [heq, Equiv.swap_apply_left]
    · intro hact
      have hfin : Equiv.swap (pos u) ⟨0, hk⟩ (ω (u, idx u)).1 = ⟨0, hk⟩ := Fin.ext hact
      have heq : (ω (u, idx u)).1 = pos u := by
        have h1 := congrArg (Equiv.swap (pos u) ⟨0, hk⟩) hfin
        rw [Equiv.swap_apply_self, Equiv.swap_apply_right] at h1
        exact h1
      unfold tentColor
      rw [heq]
      dsimp only [pos]
      rw [(blockListEquiv hm L hL (u, idx u)).apply_symm_apply]
  have hprio_eq : ∀ u : W,
      prio (colorClassCouplingEquiv hk hm L hL a ω).1 u = prio ω (u, idx u) := fun _ => rfl
  constructor
  · rintro ⟨hret, hcol⟩
    refine ⟨(htent_iff w).mp hcol, ?_⟩
    intro u hadj hu_act
    rw [hprio_eq u, hprio_eq w]
    apply hret (u, idx u) hadj
    rw [(htent_iff u).mpr hu_act, hcol]
  · rintro ⟨hw_act, hindep⟩
    have hw_col : tentColor hm L hL ω (w, idx w) = a := (htent_iff w).mpr hw_act
    refine ⟨?_, hw_col⟩
    intro y hadj hy_col
    rw [hw_col] at hy_col
    have hy_mem : a ∈ blockList hm L hL y := hy_col ▸ tentColor_mem_blockList hm L hL ω y
    have hy_idx : y.2 = idx y.1 :=
      (mem_blockList_iff_eq_blockIdx hk hm L hL y.1 y.2 a).mp hy_mem
    have hy_eq : y = (y.1, idx y.1) := Prod.ext rfl hy_idx
    rw [hy_eq] at hy_col ⊢
    have hy_act : isAct (colorClassCouplingEquiv hk hm L hL a ω).1 y.1 :=
      (htent_iff y.1).mp hy_col
    simpa [hprio_eq y.1, hprio_eq w] using hindep y.1 hadj hy_act

/-- Exact single-vertex retention probability on fiber `0`:
`ℙ(isRetained H hm L hL · (w, 0)) = k * ℙ(inIndepSet H · w)`. -/
lemma unifProb_isRetained_eq {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {m k Q : ℕ}
    (hk : 0 < k) (hm : 0 < m) (hQ : 0 < Q)
    (L : W → Finset (Fin (m * k))) (hL : ∀ w, (L w).card = k) (w : W) :
    unifProb (fun ω : PrioritySpace (W × Fin m) k Q => isRetained H hm L hL ω (w, ⟨0, hm⟩)) =
      (k : ℝ) * unifProb (fun ω : PrioritySpace W k Q => inIndepSet H ω w) := by
  have hne_pc : Nonempty (PriorityCoord k Q) := nonempty_priorityCoord hk hQ
  -- Decompose indicator of `isRetained (w, 0)` over `a ∈ L w`:
  have hind : ∀ ω : PrioritySpace (W × Fin m) k Q,
      (if isRetained H hm L hL ω (w, ⟨0, hm⟩) then (1 : ℝ) else 0) =
        ∑ a ∈ L w,
          if isRetained H hm L hL ω (w, ⟨0, hm⟩) ∧ tentColor hm L hL ω (w, ⟨0, hm⟩) = a
          then (1 : ℝ) else 0 := by
    intro ω
    have hmem : tentColor hm L hL ω (w, ⟨0, hm⟩) ∈ L w := by
      simpa [blockList_zero] using tentColor_mem_blockList hm L hL ω (w, ⟨0, hm⟩)
    by_cases hret : isRetained H hm L hL ω (w, ⟨0, hm⟩)
    · simp only [hret, ↓reduceIte, true_and]
      rw [Finset.sum_ite_eq (L w) (tentColor hm L hL ω (w, ⟨0, hm⟩)) (fun _ => (1 : ℝ))]
      simp [hmem]
    · simp [hret]
  have hexp : unifProb (fun ω : PrioritySpace (W × Fin m) k Q =>
      isRetained H hm L hL ω (w, ⟨0, hm⟩)) =
      ∑ a ∈ L w, unifProb (fun ω : PrioritySpace (W × Fin m) k Q =>
        isRetained H hm L hL ω (w, ⟨0, hm⟩) ∧ tentColor hm L hL ω (w, ⟨0, hm⟩) = a) := by
    unfold unifProb
    rw [Finset.expect_congr rfl (fun ω _ => hind ω), Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.expect_congr rfl fun ω _ => ?_
    by_cases h1 : isRetained H hm L hL ω (w, ⟨0, hm⟩) <;>
      by_cases h2 : tentColor hm L hL ω (w, ⟨0, hm⟩) = a <;>
      simp [h1, h2]
  rw [hexp]
  have hterm : ∀ a ∈ L w,
      unifProb (fun ω : PrioritySpace (W × Fin m) k Q =>
        isRetained H hm L hL ω (w, ⟨0, hm⟩) ∧ tentColor hm L hL ω (w, ⟨0, hm⟩) = a) =
      unifProb (fun ω : PrioritySpace W k Q => inIndepSet H ω w) := by
    intro a ha
    have hidx0 : blockIdx hk hm L hL w a = ⟨0, hm⟩ := by
      have ha' : a ∈ blockList hm L hL (w, ⟨0, hm⟩) := by simpa [blockList_zero] using ha
      exact ((mem_blockList_iff_eq_blockIdx hk hm L hL w ⟨0, hm⟩ a).mp ha').symm
    refine unifProb_eq_of_equiv_prod_fst hk hQ (colorClassCouplingEquiv hk hm L hL a) ?_
    intro ω
    rw [← hidx0]
    exact colorClassCoupling_spec H hk hm L hL a ω w
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, hL w, nsmul_eq_mul]

/-- Set of colors in `L v` used on retained fiber-`0` neighbors of `v` in `H`. -/
noncomputable def deletedColors {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {m k Q : ℕ} (hm : 0 < m)
    (L : W → Finset (Fin (m * k))) (hL : ∀ w, (L w).card = k)
    (ω : PrioritySpace (W × Fin m) k Q) (v : W) : Finset (Fin (m * k)) :=
  (L v).filter (fun a =>
    ∃ u ∈ H.neighborFinset v,
      isRetained H hm L hL ω (u, ⟨0, hm⟩) ∧ tentColor hm L hL ω (u, ⟨0, hm⟩) = a)

/-- Probability that color `a ∈ L v` enters `deletedColors` is bounded above by
`unifProb (indepNhbdNonempty H v)`. -/
lemma unifProb_mem_deletedColors_le {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {m k Q : ℕ}
    (hk : 0 < k) (hm : 0 < m) (hQ : 0 < Q)
    (L : W → Finset (Fin (m * k))) (hL : ∀ w, (L w).card = k)
    (v : W) {a : Fin (m * k)} (ha : a ∈ L v) :
    unifProb (fun ω : PrioritySpace (W × Fin m) k Q =>
      a ∈ deletedColors H hm L hL ω v) ≤
      unifProb (fun ω : PrioritySpace W k Q => indepNhbdNonempty H v ω) := by
  have hne_pc : Nonempty (PriorityCoord k Q) := nonempty_priorityCoord hk hQ
  let E_coupled : PrioritySpace (W × Fin m) k Q → Prop := fun ω =>
    ∃ u ∈ H.neighborFinset v,
      isRetained H hm L hL ω (u, blockIdx hk hm L hL u a) ∧
        tentColor hm L hL ω (u, blockIdx hk hm L hL u a) = a
  have hmono : unifProb (fun ω : PrioritySpace (W × Fin m) k Q =>
      a ∈ deletedColors H hm L hL ω v) ≤ unifProb E_coupled := by
    apply unifProb_mono
    intro ω hmem
    rcases (Finset.mem_filter.mp hmem).2 with ⟨u, huN, hret, hcol⟩
    have ha_u : a ∈ blockList hm L hL (u, ⟨0, hm⟩) :=
      hcol ▸ tentColor_mem_blockList hm L hL ω (u, ⟨0, hm⟩)
    have hidx0 : ⟨0, hm⟩ = blockIdx hk hm L hL u a :=
      (mem_blockList_iff_eq_blockIdx hk hm L hL u ⟨0, hm⟩ a).mp ha_u
    exact ⟨u, huN, hidx0 ▸ hret, hidx0 ▸ hcol⟩
  have heq : unifProb E_coupled =
      unifProb (fun ω : PrioritySpace W k Q => indepNhbdNonempty H v ω) := by
    refine unifProb_eq_of_equiv_prod_fst hk hQ (colorClassCouplingEquiv hk hm L hL a) ?_
    intro ω
    dsimp only [E_coupled, indepNhbdNonempty]
    exact exists_congr fun u => and_congr_right fun _ =>
      colorClassCoupling_spec H hk hm L hL a ω u
  have _ := ha
  linarith

end ColorRegularBlowup

/-! ## Upward Certificates, Talagrand Concentration, and Single-Step Priority Nibble -/

section ConcentrationAndSingleStep

/-- Bijection invariance of `unifProb` on a single `PrioritySpace`. -/
private lemma unifProb_equiv_self {α : Type*} [Fintype α] [DecidableEq α] {k Q : ℕ}
    (Ψ : PrioritySpace α k Q ≃ PrioritySpace α k Q)
    {E₁ E₂ : PrioritySpace α k Q → Prop} (hiff : ∀ ω, E₁ ω ↔ E₂ (Ψ ω)) :
    unifProb E₁ = unifProb E₂ := by
  let dec₁ : DecidablePred E₁ := Classical.decPred E₁
  let dec₂ : DecidablePred E₂ := Classical.decPred E₂
  have hflt : (@Finset.filter _ E₁ dec₁ Finset.univ).card =
      (@Finset.filter _ E₂ dec₂ Finset.univ).card := by
    refine Finset.card_bij (fun ω _ => Ψ ω) ?_ (fun _ _ _ _ h => Ψ.injective h) ?_
    · intro ω hω
      have hE₁ := (@Finset.mem_filter _ E₁ dec₁ _ _).mp hω |>.2
      exact (@Finset.mem_filter _ E₂ dec₂ _ _).mpr ⟨Finset.mem_univ _, (hiff ω).mp hE₁⟩
    · intro ω' hω'
      have hE₂ := (@Finset.mem_filter _ E₂ dec₂ _ _).mp hω' |>.2
      refine ⟨Ψ.symm ω', (@Finset.mem_filter _ E₁ dec₁ _ _).mpr ⟨Finset.mem_univ _, ?_⟩,
        Ψ.apply_symm_apply ω'⟩
      rw [hiff, Ψ.apply_symm_apply]; exact hE₂
  rw [unifProb_eq_card_filter_div E₁ dec₁, unifProb_eq_card_filter_div E₂ dec₂, hflt]

/-- Single-coordinate marginal probability `ℙ((ω x₀).1 = t₀) = 1 / k`. -/
private lemma unifProb_coord_fst_eq {α : Type*} [Fintype α] [DecidableEq α] {k Q : ℕ}
    (hk : 0 < k) (hQ : 0 < Q) (x₀ : α) (t₀ : Fin k) :
    unifProb (fun ω : PrioritySpace α k Q => (ω x₀).1 = t₀) = 1 / (k : ℝ) := by
  have hne_pc : Nonempty (PriorityCoord k Q) := nonempty_priorityCoord hk hQ
  have hsymm : ∀ t : Fin k,
      unifProb (fun ω : PrioritySpace α k Q => (ω x₀).1 = t) =
        unifProb (fun ω : PrioritySpace α k Q => (ω x₀).1 = t₀) := by
    intro t
    let Ψ : PrioritySpace α k Q ≃ PrioritySpace α k Q :=
      { toFun := fun ω x =>
          if x = x₀ then (Equiv.swap t t₀ (ω x).1, (ω x).2) else ω x
        invFun := fun ω x =>
          if x = x₀ then (Equiv.swap t t₀ (ω x).1, (ω x).2) else ω x
        left_inv := fun ω => by
          funext x; dsimp only
          by_cases hx : x = x₀ <;> simp [hx]
        right_inv := fun ω => by
          funext x; dsimp only
          by_cases hx : x = x₀ <;> simp [hx] }
    refine unifProb_equiv_self Ψ fun ω => ?_
    dsimp only [Ψ, Equiv.coe_fn_mk]
    simp only [↓reduceIte]
    constructor
    · intro h; rw [h]; exact Equiv.swap_apply_left t t₀
    · intro h
      have h1 := congrArg (Equiv.swap t t₀) h
      simpa using h1
  have hind : ∀ ω : PrioritySpace α k Q,
      (1 : ℝ) = ∑ t : Fin k, if (ω x₀).1 = t then (1 : ℝ) else 0 := by
    intro ω
    rw [Finset.sum_ite_eq Finset.univ (ω x₀).1 (fun _ => (1 : ℝ))]
    simp
  have hsum : (1 : ℝ) = ∑ t : Fin k,
      unifProb (fun ω : PrioritySpace α k Q => (ω x₀).1 = t) := by
    let : Nonempty (PrioritySpace α k Q) := ⟨fun _ => Classical.choice hne_pc⟩
    calc
      (1 : ℝ) = Finset.expect Finset.univ (fun _ : PrioritySpace α k Q => (1 : ℝ)) :=
        (Fintype.expect_const (ι := PrioritySpace α k Q) (1 : ℝ)).symm
      _ = Finset.expect Finset.univ (fun ω : PrioritySpace α k Q =>
            ∑ t : Fin k, if (ω x₀).1 = t then (1 : ℝ) else 0) := Finset.expect_congr rfl (fun ω _ => hind ω)
      _ = ∑ t : Fin k, unifProb (fun ω : PrioritySpace α k Q => (ω x₀).1 = t) := by
            rw [Finset.expect_sum_comm]
            refine Finset.sum_congr rfl fun t _ => Finset.expect_congr rfl fun ω _ => ?_
            by_cases h : (ω x₀).1 = t <;> simp [h]
  rw [Finset.sum_congr rfl (fun t _ => hsymm t), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hk)
  exact eq_div_of_mul_eq hk_ne (by linarith)

/-- Probability that every vertex in `T : Finset W` chooses tentative color `a` on fiber `0` is at
most `(1 / k) ^ T.card`. -/
private lemma unifProb_forall_tentColor_eq_le {W : Type*} [Fintype W] [DecidableEq W]
    {m k Q : ℕ} (hk : 0 < k) (hm : 0 < m) (hQ : 0 < Q)
    (L : W → Finset (Fin (m * k))) (hL : ∀ w, (L w).card = k)
    (a : Fin (m * k)) (T : Finset W) :
    unifProb (fun ω : PrioritySpace (W × Fin m) k Q =>
      ∀ w ∈ T, tentColor hm L hL ω (w, ⟨0, hm⟩) = a) ≤
      (1 / (k : ℝ)) ^ T.card := by
  have hne_pc : Nonempty (PriorityCoord k Q) := nonempty_priorityCoord hk hQ
  induction T using Finset.induction_on with
  | empty =>
      simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.card_empty, pow_zero]
      exact @unifProb_le_one _ _ _ _ _ (fun _ => hne_pc) _
  | @insert w₀ T₀ hw₀ ih =>
      rw [Finset.card_insert_of_notMem hw₀, pow_succ']
      let E₁ : PrioritySpace (W × Fin m) k Q → Prop :=
        fun ω => tentColor hm L hL ω (w₀, ⟨0, hm⟩) = a
      let E₂ : PrioritySpace (W × Fin m) k Q → Prop :=
        fun ω => ∀ w ∈ T₀, tentColor hm L hL ω (w, ⟨0, hm⟩) = a
      have heq_ev : unifProb (fun ω : PrioritySpace (W × Fin m) k Q =>
          ∀ w ∈ insert w₀ T₀, tentColor hm L hL ω (w, ⟨0, hm⟩) = a) =
          unifProb (fun ω => E₁ ω ∧ E₂ ω) := by
        apply unifProb_congr
        intro ω; simp [E₁, E₂]
      rw [heq_ev]
      have hS₁ : DependsOn E₁ (({(w₀, (⟨0, hm⟩ : Fin m))} : Finset (W × Fin m)) : Set (W × Fin m)) := by
        intro ω₁ ω₂ h
        dsimp only [E₁, tentColor]
        rw [h _ (Finset.mem_singleton_self _)]
      have hS₂ : DependsOn E₂ (T₀.image (fun w => (w, (⟨0, hm⟩ : Fin m))) : Set (W × Fin m)) := by
        intro ω₁ ω₂ h
        dsimp only [E₂, tentColor]
        apply propext
        exact forall_congr' fun w => imp_congr_right fun hw => by
          rw [h _ (Finset.mem_image.mpr ⟨w, hw, rfl⟩)]
      have hdisj : Disjoint ({(w₀, (⟨0, hm⟩ : Fin m))} : Finset (W × Fin m))
          (T₀.image (fun w => (w, (⟨0, hm⟩ : Fin m)))) := by
        rw [Finset.disjoint_singleton_left]
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨w, hw, hpair⟩
        have : w = w₀ := (Prod.mk.inj hpair).1
        exact hw₀ (this ▸ hw)
      rw [@unifProb_and_eq_mul_of_disjoint _ _ _ _ _ (fun _ => hne_pc) _ _ _ _ hS₁ hS₂ hdisj]
      have hp₁ : unifProb E₁ ≤ 1 / (k : ℝ) := by
        by_cases ha : a ∈ L w₀
        · have ha' : a ∈ blockList hm L hL (w₀, ⟨0, hm⟩) := by simpa [blockList_zero] using ha
          let t₀ : Fin k := (blockListEquiv hm L hL (w₀, ⟨0, hm⟩)).symm ⟨a, ha'⟩
          have hiff : ∀ ω : PrioritySpace (W × Fin m) k Q, E₁ ω ↔ (ω (w₀, ⟨0, hm⟩)).1 = t₀ := by
            intro ω
            dsimp only [E₁, tentColor, t₀]
            constructor
            · intro h
              have hsub : blockListEquiv hm L hL (w₀, ⟨0, hm⟩) (ω (w₀, ⟨0, hm⟩)).1 = ⟨a, ha'⟩ :=
                Subtype.ext h
              rw [← hsub, Equiv.symm_apply_apply]
            · intro h; rw [h, Equiv.apply_symm_apply]
          rw [unifProb_congr hiff, unifProb_coord_fst_eq hk hQ (w₀, (⟨0, hm⟩ : Fin m)) t₀]
        · have h0 : unifProb E₁ = 0 := by
            rw [← unifProb_false (ι := W × Fin m) (Ω := fun _ => PriorityCoord k Q)]
            apply unifProb_congr
            intro ω
            simp only [iff_false, E₁]
            intro h
            have := h ▸ tentColor_mem_blockList hm L hL ω (w₀, ⟨0, hm⟩)
            rw [blockList_zero] at this
            exact ha this
          rw [h0]; positivity
      exact mul_le_mul hp₁ ih (unifProb_nonneg _) (by positivity)

/-- Exceptional color-multiplicity event on `S : Finset W`: some color appears more than `q` times
among `{tentColor ω (w, 0) | w ∈ S}`. -/
def excColorMult {W : Type*} [DecidableEq W] {m k Q : ℕ} (hm : 0 < m)
    (L : W → Finset (Fin (m * k))) (hL : ∀ w, (L w).card = k)
    (S : Finset W) (q : ℕ) (ω : PrioritySpace (W × Fin m) k Q) : Prop :=
  ∃ a : Fin (m * k), q + 1 ≤ (S.filter (fun w => tentColor hm L hL ω (w, ⟨0, hm⟩) = a)).card

/-- Factorial-tail upper bound on `ℙ(excColorMult)`: independent of the blowup factor `m`,
`ℙ(excColorMult S q) ≤ D² * (D / k)^(q + 1) / (q + 1)!` whenever `S.card ≤ D` and `k ≤ D`. -/
lemma unifProb_excColorMult_le {W : Type*} [Fintype W] [DecidableEq W]
    {m k Q D q : ℕ} (hk : 0 < k) (hm : 0 < m) (hQ : 0 < Q) (hkD : k ≤ D)
    (L : W → Finset (Fin (m * k))) (hL : ∀ w, (L w).card = k)
    (S : Finset W) (hS : S.card ≤ D) :
    unifProb (excColorMult hm L hL S q (Q := Q)) ≤
      (D : ℝ) ^ 2 * (((D : ℝ) / (k : ℝ)) ^ (q + 1) / ((q + 1).factorial : ℝ)) := by
  have hne_pc : Nonempty (PriorityCoord k Q) := nonempty_priorityCoord hk hQ
  let colors : Finset (Fin (m * k)) := S.biUnion L
  have hcov_colors : ∀ ω : PrioritySpace (W × Fin m) k Q,
      excColorMult hm L hL S q ω →
        ∃ a ∈ colors, ∃ T ∈ S.powersetCard (q + 1),
          ∀ w ∈ T, tentColor hm L hL ω (w, ⟨0, hm⟩) = a := by
    intro ω ⟨a, hcard⟩
    rcases Finset.exists_subset_card_eq hcard with ⟨T, hT_sub, hT_card⟩
    have hT_nonempty : T.Nonempty := Finset.card_pos.mp (by omega)
    rcases hT_nonempty with ⟨w₀, hw₀T⟩
    rcases Finset.mem_filter.mp (hT_sub hw₀T) with ⟨hw₀S, hw₀col⟩
    have ha_mem : a ∈ colors := by
      refine Finset.mem_biUnion.mpr ⟨w₀, hw₀S, ?_⟩
      have := hw₀col ▸ tentColor_mem_blockList hm L hL ω (w₀, ⟨0, hm⟩)
      simpa [blockList_zero] using this
    have hT_S : T ⊆ S := fun w hw => (Finset.mem_filter.mp (hT_sub hw)).1
    refine ⟨a, ha_mem, T, Finset.mem_powersetCard.mpr ⟨hT_S, hT_card⟩, ?_⟩
    intro w hw
    exact (Finset.mem_filter.mp (hT_sub hw)).2
  have hprob_per_color : ∀ a ∈ colors,
      unifProb (fun ω : PrioritySpace (W × Fin m) k Q =>
        ∃ T ∈ S.powersetCard (q + 1), ∀ w ∈ T, tentColor hm L hL ω (w, ⟨0, hm⟩) = a) ≤
        ((D : ℝ) / (k : ℝ)) ^ (q + 1) / ((q + 1).factorial : ℝ) := by
    intro a _
    calc
      unifProb (fun ω : PrioritySpace (W × Fin m) k Q =>
          ∃ T ∈ S.powersetCard (q + 1), ∀ w ∈ T, tentColor hm L hL ω (w, ⟨0, hm⟩) = a)
          ≤ ∑ T ∈ S.powersetCard (q + 1),
              unifProb (fun ω : PrioritySpace (W × Fin m) k Q =>
                ∀ w ∈ T, tentColor hm L hL ω (w, ⟨0, hm⟩) = a) :=
            unifProb_biUnion_le _ _
      _ ≤ ∑ T ∈ S.powersetCard (q + 1), (1 / (k : ℝ)) ^ T.card :=
            Finset.sum_le_sum fun T _ => unifProb_forall_tentColor_eq_le hk hm hQ L hL a T
      _ = ∑ _T ∈ S.powersetCard (q + 1), (1 / (k : ℝ)) ^ (q + 1) :=
            Finset.sum_congr rfl fun T hT => by rw [(Finset.mem_powersetCard.mp hT).2]
      _ = ((S.card.choose (q + 1) : ℕ) : ℝ) * (1 / (k : ℝ)) ^ (q + 1) := by
            rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
      _ ≤ ((D.choose (q + 1) : ℕ) : ℝ) * (1 / (k : ℝ)) ^ (q + 1) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.choose_le_choose (q + 1) hS))
              (by positivity)
      _ ≤ ((D : ℝ) / (k : ℝ)) ^ (q + 1) / ((q + 1).factorial : ℝ) := by
            have hfact_nat : (q + 1).factorial * D.choose (q + 1) ≤ D ^ (q + 1) := by
              rw [← Nat.descFactorial_eq_factorial_mul_choose]
              exact Nat.descFactorial_le_pow D (q + 1)
            have hfact_real :
                ((q + 1).factorial : ℝ) * (D.choose (q + 1) : ℝ) ≤ (D : ℝ) ^ (q + 1) := by
              exact_mod_cast hfact_nat
            have hchoose_le :
                (D.choose (q + 1) : ℝ) ≤ (D : ℝ) ^ (q + 1) / ((q + 1).factorial : ℝ) := by
              rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))]
              linarith
            calc
              ((D.choose (q + 1) : ℕ) : ℝ) * (1 / (k : ℝ)) ^ (q + 1)
                  ≤ ((D : ℝ) ^ (q + 1) / ((q + 1).factorial : ℝ)) * (1 / (k : ℝ)) ^ (q + 1) :=
                    mul_le_mul_of_nonneg_right hchoose_le (by positivity)
              _ = ((D : ℝ) / (k : ℝ)) ^ (q + 1) / ((q + 1).factorial : ℝ) := by
                    rw [div_pow, one_pow, div_pow]
                    ring
  have hcolors_card : (colors.card : ℝ) ≤ (D : ℝ) ^ 2 := by
    have h1 : colors.card ≤ S.card * k := by
      have hbi : colors.card ≤ ∑ w ∈ S, (L w).card := Finset.card_biUnion_le
      simpa [hL] using hbi
    have h2 : S.card * k ≤ D * D := Nat.mul_le_mul hS hkD
    have h3 : (colors.card : ℝ) ≤ ((D * D : ℕ) : ℝ) := Nat.cast_le.mpr (le_trans h1 h2)
    simpa [sq] using h3
  calc
    unifProb (excColorMult hm L hL S q (Q := Q))
        ≤ unifProb (fun ω : PrioritySpace (W × Fin m) k Q =>
            ∃ a ∈ colors, ∃ T ∈ S.powersetCard (q + 1),
              ∀ w ∈ T, tentColor hm L hL ω (w, ⟨0, hm⟩) = a) :=
          unifProb_mono hcov_colors
    _ ≤ ∑ a ∈ colors, unifProb (fun ω : PrioritySpace (W × Fin m) k Q =>
          ∃ T ∈ S.powersetCard (q + 1), ∀ w ∈ T, tentColor hm L hL ω (w, ⟨0, hm⟩) = a) :=
          unifProb_biUnion_le _ _
    _ ≤ ∑ _a ∈ colors, (((D : ℝ) / (k : ℝ)) ^ (q + 1) / ((q + 1).factorial : ℝ)) :=
          Finset.sum_le_sum hprob_per_color
    _ = (colors.card : ℝ) * (((D : ℝ) / (k : ℝ)) ^ (q + 1) / ((q + 1).factorial : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (D : ℝ) ^ 2 * (((D : ℝ) / (k : ℝ)) ^ (q + 1) / ((q + 1).factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right hcolors_card (by positivity)

/-- Witness selector for uncolored fiber-`0` vertices: if `(u, 0)` is uncolored in `ω`, returns a
blowup neighbor `y` of `(u, 0)` with matching tentative color and `prio ω (u, 0) ≤ prio ω y`;
otherwise returns `(u, 0)`. -/
private noncomputable def uncolorWitness {W : Type*} (H : SimpleGraph W) {m k Q : ℕ} (hm : 0 < m)
    (L : W → Finset (Fin (m * k))) (hL : ∀ w, (L w).card = k)
    (ω : PrioritySpace (W × Fin m) k Q) (u : W) : W × Fin m :=
  if h : ∃ y : W × Fin m, H.Adj u y.1 ∧
      tentColor hm L hL ω y = tentColor hm L hL ω (u, ⟨0, hm⟩) ∧
      prio ω (u, ⟨0, hm⟩) ≤ prio ω y then
    Classical.choose h
  else
    (u, ⟨0, hm⟩)

private lemma uncolorWitness_spec {W : Type*} (H : SimpleGraph W) {m k Q : ℕ} (hm : 0 < m)
    (L : W → Finset (Fin (m * k))) (hL : ∀ w, (L w).card = k)
    (ω : PrioritySpace (W × Fin m) k Q) {u : W}
    (hnot : ¬ isRetained H hm L hL ω (u, ⟨0, hm⟩)) :
    let y := uncolorWitness H hm L hL ω u
    H.Adj u y.1 ∧
    tentColor hm L hL ω y = tentColor hm L hL ω (u, ⟨0, hm⟩) ∧
    prio ω (u, ⟨0, hm⟩) ≤ prio ω y := by
  have hex : ∃ y : W × Fin m, H.Adj u y.1 ∧
      tentColor hm L hL ω y = tentColor hm L hL ω (u, ⟨0, hm⟩) ∧
      prio ω (u, ⟨0, hm⟩) ≤ prio ω y := by
    by_contra hno
    apply hnot
    intro y hadj hcol
    by_contra hle
    exact hno ⟨y, hadj, hcol, Nat.le_of_not_lt hle⟩
  dsimp only [uncolorWitness]
  simp only [hex, ↓reduceDIte]
  exact Classical.choose_spec hex

/-- Number of surviving colors `|L v \ deletedColors ω v|` at vertex `v`. -/
noncomputable def survivingCount {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {m k Q : ℕ} (hm : 0 < m)
    (L : W → Finset (Fin (m * k))) (hL : ∀ w, (L w).card = k)
    (v : W) (ω : PrioritySpace (W × Fin m) k Q) : ℝ :=
  (((L v) \ deletedColors H hm L hL ω v).card : ℝ)

lemma survivingCount_eq_sub {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {m k Q : ℕ} (hm : 0 < m)
    (L : W → Finset (Fin (m * k))) (hL : ∀ w, (L w).card = k)
    (v : W) (ω : PrioritySpace (W × Fin m) k Q) :
    survivingCount H hm L hL v ω = (k : ℝ) - ((deletedColors H hm L hL ω v).card : ℝ) := by
  unfold survivingCount
  have hsub : deletedColors H hm L hL ω v ⊆ L v := Finset.filter_subset _ _
  have hcard : ((L v) \ deletedColors H hm L hL ω v).card + (deletedColors H hm L hL ω v).card =
      (L v).card := Finset.card_sdiff_add_card_eq_card hsub
  rw [hL v] at hcard
  have hreal : (((L v) \ deletedColors H hm L hL ω v).card : ℝ) +
      ((deletedColors H hm L hL ω v).card : ℝ) = (k : ℝ) := by exact_mod_cast hcard
  linarith

/-- `survivingCount` has exact upward `(2 * D, 2)`-certificates with empty exceptional set. -/
lemma hasUpwardCertificates_survivingCount {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {m k Q D : ℕ} (hm : 0 < m)
    (L : W → Finset (Fin (m * k))) (hL : ∀ w, (L w).card = k)
    (v : W) (hdeg : H.degree v ≤ D) :
    HasUpwardCertificates (survivingCount H hm L hL v (Q := Q)) (fun _ => False) (2 * D) 2 := by
  intro ω _
  let Nv := H.neighborFinset v
  let I : Finset (W × Fin m) :=
    Nv.image (fun u => (u, (⟨0, hm⟩ : Fin m))) ∪ Nv.image (uncolorWitness H hm L hL ω)
  have hNv_card : Nv.card ≤ D := by
    simpa [Nv, SimpleGraph.card_neighborFinset_eq_degree] using hdeg
  have hI_card : I.card ≤ 2 * D := by
    calc
      I.card ≤ (Nv.image (fun u => (u, (⟨0, hm⟩ : Fin m)))).card +
          (Nv.image (uncolorWitness H hm L hL ω)).card := Finset.card_union_le _ _
      _ ≤ Nv.card + Nv.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ D + D := Nat.add_le_add hNv_card hNv_card
      _ = 2 * D := by ring
  refine ⟨I, hI_card, ?_⟩
  intro ω' u _ hu hdrop
  let Diff : Finset (W × Fin m) := I.filter (fun x => ω x ≠ ω' x)
  let Lost : Finset (Fin (m * k)) :=
    ((L v) \ deletedColors H hm L hL ω v) ∩ deletedColors H hm L hL ω' v
  have hdrop_le_lost : survivingCount H hm L hL v ω - survivingCount H hm L hL v ω' ≤
      (Lost.card : ℝ) := by
    unfold survivingCount
    let A := (L v) \ deletedColors H hm L hL ω v
    let B := (L v) \ deletedColors H hm L hL ω' v
    have hA_sub : A ⊆ B ∪ Lost := by
      intro a ha
      by_cases ha' : a ∈ deletedColors H hm L hL ω' v
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨ha, ha'⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp ha).1, ha'⟩)
    have hnat : A.card ≤ B.card + Lost.card :=
      le_trans (Finset.card_le_card hA_sub) (Finset.card_union_le B Lost)
    have hreal : (A.card : ℝ) ≤ (B.card : ℝ) + (Lost.card : ℝ) := by exact_mod_cast hnat
    linarith
  have hLost_sub : Lost ⊆
      Diff.image (tentColor hm L hL ω) ∪ Diff.image (tentColor hm L hL ω') := by
    intro a ha
    rcases Finset.mem_inter.mp ha with ⟨ha_surv, ha_del'⟩
    rcases Finset.mem_sdiff.mp ha_surv with ⟨ha_Lv, ha_ndel⟩
    rcases (Finset.mem_filter.mp ha_del').2 with ⟨w, hwN, hret', hcol'⟩
    have hwI : (w, (⟨0, hm⟩ : Fin m)) ∈ I :=
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w, hwN, rfl⟩)
    by_cases hchg_w : ω (w, ⟨0, hm⟩) ≠ ω' (w, ⟨0, hm⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(w, ⟨0, hm⟩), ?_, hcol'⟩)
      exact Finset.mem_filter.mpr ⟨hwI, hchg_w⟩
    · push Not at hchg_w
      have hcol_ω : tentColor hm L hL ω (w, ⟨0, hm⟩) = a := by
        unfold tentColor at hcol' ⊢; rwa [hchg_w]
      have hnot_ret : ¬ isRetained H hm L hL ω (w, ⟨0, hm⟩) := by
        intro hret_ω
        exact ha_ndel (Finset.mem_filter.mpr ⟨ha_Lv, w, hwN, hret_ω, hcol_ω⟩)
      let y := uncolorWitness H hm L hL ω w
      have hyI : y ∈ I :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w, hwN, rfl⟩)
      rcases uncolorWitness_spec H hm L hL ω hnot_ret with ⟨hadj_wy, hcol_y, hprio_y⟩
      have hchg_y : ω y ≠ ω' y := by
        intro heq_y
        have hcol_y' : tentColor hm L hL ω' y = a := by
          calc
            tentColor hm L hL ω' y = tentColor hm L hL ω y := by
              unfold tentColor; rw [← heq_y]
            _ = tentColor hm L hL ω (w, ⟨0, hm⟩) := hcol_y
            _ = a := hcol_ω
        have hlt_prio : prio ω' y < prio ω' (w, ⟨0, hm⟩) :=
          hret' y hadj_wy (hcol_y'.trans hcol'.symm)
        have heq_pw : prio ω' (w, ⟨0, hm⟩) = prio ω (w, ⟨0, hm⟩) := by
          unfold prio; rw [hchg_w]
        have heq_py : prio ω' y = prio ω y := by
          unfold prio; rw [heq_y]
        dsimp only [y] at hlt_prio heq_py
        omega
      refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y, ?_, hcol_y.trans hcol_ω⟩)
      exact Finset.mem_filter.mpr ⟨hyI, hchg_y⟩
  have hLost_card : Lost.card ≤ 2 * Diff.card := by
    calc
      Lost.card ≤ (Diff.image (tentColor hm L hL ω) ∪ Diff.image (tentColor hm L hL ω')).card :=
        Finset.card_le_card hLost_sub
      _ ≤ (Diff.image (tentColor hm L hL ω)).card + (Diff.image (tentColor hm L hL ω')).card :=
        Finset.card_union_le _ _
      _ ≤ Diff.card + Diff.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * Diff.card := by ring
  have hLost_real : (Lost.card : ℝ) ≤ 2 * (Diff.card : ℝ) := by exact_mod_cast hLost_card
  have hhalf_le : u / 2 ≤ (Diff.card : ℝ) := by
    linarith only [hu, hdrop, hdrop_le_lost, hLost_real]
  refine le_trans hhalf_le (le_of_eq ?_)
  exact congrArg (fun inst => ((@Finset.filter _ (fun i => ω i ≠ ω' i) inst I).card : ℝ))
    (Subsingleton.elim _ _)

/-- Number of uncolored fiber-`0` vertices inside `S : Finset W`. -/
noncomputable def uncoloredCount {W : Type*} [DecidableEq W]
    (H : SimpleGraph W) {m k Q : ℕ} (hm : 0 < m)
    (L : W → Finset (Fin (m * k))) (hL : ∀ w, (L w).card = k)
    (S : Finset W) (ω : PrioritySpace (W × Fin m) k Q) : ℝ :=
  ((S.filter (fun w => ¬ isRetained H hm L hL ω (w, ⟨0, hm⟩))).card : ℝ)

/-- `uncoloredCount` has upward `(2 * D, q + 1)`-certificates outside `excColorMult S q`. -/
lemma hasUpwardCertificates_uncoloredCount {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) {m k Q D q : ℕ} (hm : 0 < m)
    (L : W → Finset (Fin (m * k))) (hL : ∀ w, (L w).card = k)
    (S : Finset W) (hS : S.card ≤ D) :
    HasUpwardCertificates (uncoloredCount H hm L hL S (Q := Q))
      (excColorMult hm L hL S q) (2 * D) ((q : ℝ) + 1) := by
  intro ω hne_exc
  have hmult_le : ∀ a : Fin (m * k),
      (S.filter (fun w => tentColor hm L hL ω (w, ⟨0, hm⟩) = a)).card ≤ q := by
    intro a
    by_contra hgt
    exact hne_exc ⟨a, Nat.lt_of_not_le hgt⟩
  let I : Finset (W × Fin m) :=
    S.image (fun w => (w, (⟨0, hm⟩ : Fin m))) ∪ S.image (uncolorWitness H hm L hL ω)
  have hI_card : I.card ≤ 2 * D := by
    calc
      I.card ≤ (S.image (fun w => (w, (⟨0, hm⟩ : Fin m)))).card +
          (S.image (uncolorWitness H hm L hL ω)).card := Finset.card_union_le _ _
      _ ≤ S.card + S.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ D + D := Nat.add_le_add hS hS
      _ = 2 * D := by ring
  refine ⟨I, hI_card, ?_⟩
  intro ω' u _ hu hdrop
  let Diff : Finset (W × Fin m) := I.filter (fun x => ω x ≠ ω' x)
  let Lost : Finset W := S.filter (fun w =>
    ¬ isRetained H hm L hL ω (w, ⟨0, hm⟩) ∧ isRetained H hm L hL ω' (w, ⟨0, hm⟩))
  have hdrop_le : uncoloredCount H hm L hL S ω - uncoloredCount H hm L hL S ω' ≤
      (Lost.card : ℝ) := by
    unfold uncoloredCount
    let A := S.filter (fun w => ¬ isRetained H hm L hL ω (w, ⟨0, hm⟩))
    let B := S.filter (fun w => ¬ isRetained H hm L hL ω' (w, ⟨0, hm⟩))
    have hA_sub : A ⊆ B ∪ Lost := by
      intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hwS, hnw⟩
      by_cases hret' : isRetained H hm L hL ω' (w, ⟨0, hm⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwS, hnw, hret'⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwS, hret'⟩)
    have hnat : A.card ≤ B.card + Lost.card :=
      le_trans (Finset.card_le_card hA_sub) (Finset.card_union_le B Lost)
    have hreal : (A.card : ℝ) ≤ (B.card : ℝ) + (Lost.card : ℝ) := by exact_mod_cast hnat
    linarith
  let Lost₁ : Finset W := Lost.filter (fun w => (w, (⟨0, hm⟩ : Fin m)) ∈ Diff)
  let Lost₂ : Finset W := Lost.filter (fun w => uncolorWitness H hm L hL ω w ∈ Diff)
  have hLost_union : Lost ⊆ Lost₁ ∪ Lost₂ := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hwS, hnw, hret'⟩
    by_cases hchg_w : ω (w, ⟨0, hm⟩) ≠ ω' (w, ⟨0, hm⟩)
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, Finset.mem_filter.mpr ⟨?_, hchg_w⟩⟩)
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w, hwS, rfl⟩)
    · push Not at hchg_w
      let y := uncolorWitness H hm L hL ω w
      rcases uncolorWitness_spec H hm L hL ω hnw with ⟨hadj_wy, hcol_y, hprio_y⟩
      have hchg_y : ω y ≠ ω' y := by
        intro heq_y
        have hcol_eq' : tentColor hm L hL ω' y = tentColor hm L hL ω' (w, ⟨0, hm⟩) := by
          unfold tentColor at hcol_y ⊢; rwa [← heq_y, ← hchg_w]
        have hlt_p : prio ω' y < prio ω' (w, ⟨0, hm⟩) := hret' y hadj_wy hcol_eq'
        have hp1 : prio ω' (w, ⟨0, hm⟩) = prio ω (w, ⟨0, hm⟩) := by unfold prio; rw [hchg_w]
        have hp2 : prio ω' y = prio ω y := by unfold prio; rw [heq_y]
        dsimp only [y] at hlt_p hp2
        omega
      refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, Finset.mem_filter.mpr ⟨?_, hchg_y⟩⟩)
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w, hwS, rfl⟩)
  have hLost₁_card : Lost₁.card ≤ Diff.card := by
    have hsub : Lost₁.image (fun w => (w, (⟨0, hm⟩ : Fin m))) ⊆ Diff := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨w, hw, rfl⟩
      exact (Finset.mem_filter.mp hw).2
    rw [← Finset.card_image_of_injective Lost₁ (fun (w₁ w₂ : W) (h : (w₁, (⟨0, hm⟩ : Fin m)) = (w₂, (⟨0, hm⟩ : Fin m))) => (Prod.mk.inj h).1)]
    exact Finset.card_le_card hsub
  have hLost₂_card : Lost₂.card ≤ Diff.card * q := by
    have hsub : Lost₂ ⊆ Diff.biUnion (fun x =>
        S.filter (fun w => tentColor hm L hL ω (w, ⟨0, hm⟩) = tentColor hm L hL ω x)) := by
      intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hwLost, hyDiff⟩
      rcases Finset.mem_filter.mp hwLost with ⟨hwS, hnw, _⟩
      rcases uncolorWitness_spec H hm L hL ω hnw with ⟨_, hcol_y, _⟩
      exact Finset.mem_biUnion.mpr ⟨uncolorWitness H hm L hL ω w, hyDiff,
        Finset.mem_filter.mpr ⟨hwS, hcol_y.symm⟩⟩
    calc
      Lost₂.card ≤ (Diff.biUnion (fun x =>
          S.filter (fun w => tentColor hm L hL ω (w, ⟨0, hm⟩) = tentColor hm L hL ω x))).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ x ∈ Diff,
          (S.filter (fun w => tentColor hm L hL ω (w, ⟨0, hm⟩) = tentColor hm L hL ω x)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ Diff, q := Finset.sum_le_sum fun x _ => hmult_le (tentColor hm L hL ω x)
      _ = Diff.card * q := by rw [Finset.sum_const, smul_eq_mul]
  have hLost_card : Lost.card ≤ (q + 1) * Diff.card := by
    calc
      Lost.card ≤ (Lost₁ ∪ Lost₂).card := Finset.card_le_card hLost_union
      _ ≤ Lost₁.card + Lost₂.card := Finset.card_union_le _ _
      _ ≤ Diff.card + Diff.card * q := Nat.add_le_add hLost₁_card hLost₂_card
      _ = (q + 1) * Diff.card := by ring
  have hLost_real : (Lost.card : ℝ) ≤ ((q : ℝ) + 1) * (Diff.card : ℝ) := by
    exact_mod_cast hLost_card
  have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hq1_pos]
  have hu_le : u ≤ (Diff.card : ℝ) * ((q : ℝ) + 1) := by
    have hcomm : ((q : ℝ) + 1) * (Diff.card : ℝ) = (Diff.card : ℝ) * ((q : ℝ) + 1) := by ring
    linarith only [hu, hdrop, hdrop_le, hLost_real, hcomm]
  refine le_trans hu_le (mul_le_mul_of_nonneg_right (le_of_eq ?_) (le_of_lt hq1_pos))
  exact congrArg (fun inst => ((@Finset.filter _ (fun i => ω i ≠ ω' i) inst I).card : ℝ))
    (Subsingleton.elim _ _)

end ConcentrationAndSingleStep

/-! ## Symmetric LLL Application and Single-Step Priority Nibble -/

section SingleNibbleLLL

/-- Closed radius-`2` ball around `u` in `H`: `{u} ∪ N_H(u) ∪ ⋃_{w ∈ N_H(u)} N_H(w)`. -/
def ball₂ {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (u : W) : Finset W :=
  insert u (H.neighborFinset u ∪ (H.neighborFinset u).biUnion (fun w => H.neighborFinset w))

lemma mem_ball₂_self {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (u : W) : u ∈ ball₂ H u :=
  Finset.mem_insert_self u _

lemma mem_ball₂_of_adj {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {u v : W} (h : H.Adj u v) : v ∈ ball₂ H u :=
  Finset.mem_insert_of_mem (Finset.mem_union_left _ ((H.mem_neighborFinset u v).mpr h))

lemma mem_ball₂_of_adj_adj {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {u w v : W}
    (h1 : H.Adj u w) (h2 : H.Adj w v) : v ∈ ball₂ H u :=
  Finset.mem_insert_of_mem (Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨w, (H.mem_neighborFinset u w).mpr h1,
      (H.mem_neighborFinset w v).mpr h2⟩))

lemma mem_ball₂_comm {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (u v : W) :
    v ∈ ball₂ H u ↔ u ∈ ball₂ H v := by
  suffices h : ∀ a b : W, b ∈ ball₂ H a → a ∈ ball₂ H b from ⟨h u v, h v u⟩
  intro a b hb
  unfold ball₂ at hb
  rcases Finset.mem_insert.mp hb with rfl | hrest
  · exact mem_ball₂_self H b
  · rcases Finset.mem_union.mp hrest with hadj | hbi
    · exact mem_ball₂_of_adj H (H.adj_symm ((H.mem_neighborFinset a b).mp hadj))
    · rcases Finset.mem_biUnion.mp hbi with ⟨w, h1, h2⟩
      exact mem_ball₂_of_adj_adj H
        (H.adj_symm ((H.mem_neighborFinset w b).mp h2))
        (H.adj_symm ((H.mem_neighborFinset a w).mp h1))

lemma card_ball₂_le {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {D : ℕ} (hD : 2 ≤ D)
    (hreg : H.IsRegularOfDegree D) (u : W) :
    (ball₂ H u).card ≤ 2 * D ^ 2 := by
  have hdeg : ∀ x : W, (H.neighborFinset x).card = D := fun x => by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg x]
  have hbi : ((H.neighborFinset u).biUnion (fun w => H.neighborFinset w)).card ≤ D ^ 2 := by
    calc
      ((H.neighborFinset u).biUnion (fun w => H.neighborFinset w)).card
          ≤ ∑ w ∈ H.neighborFinset u, (H.neighborFinset w).card := Finset.card_biUnion_le
      _ = ∑ _w ∈ H.neighborFinset u, D := Finset.sum_congr rfl fun w _ => hdeg w
      _ = D ^ 2 := by rw [Finset.sum_const, hdeg u, smul_eq_mul, sq]
  calc
    (ball₂ H u).card
        ≤ 1 + ((H.neighborFinset u).card + ((H.neighborFinset u).biUnion (fun w => H.neighborFinset w)).card) := by
          unfold ball₂
          have h1 := Finset.card_insert_le u
            (H.neighborFinset u ∪ (H.neighborFinset u).biUnion (fun w => H.neighborFinset w))
          have h2 := Finset.card_union_le (H.neighborFinset u)
            ((H.neighborFinset u).biUnion (fun w => H.neighborFinset w))
          omega
    _ ≤ 1 + (D + D ^ 2) := by rw [hdeg u]; omega
    _ ≤ 2 * D ^ 2 := by nlinarith

/-- Locality of fiber-`0` retention and tentative color on `ball₂ H u ×ˢ Finset.univ` for every
`w ∈ H.neighborFinset u`. -/
private lemma isRetained_eq_of_eq_on_ball₂ {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {m k Q : ℕ} (hm : 0 < m)
    (L : W → Finset (Fin (m * k))) (hL : ∀ w, (L w).card = k)
    {u w : W} (hw : w ∈ H.neighborFinset u)
    {ω₁ ω₂ : PrioritySpace (W × Fin m) k Q}
    (hω : ∀ x ∈ ball₂ H u ×ˢ (Finset.univ : Finset (Fin m)), ω₁ x = ω₂ x) :
    tentColor hm L hL ω₁ (w, ⟨0, hm⟩) = tentColor hm L hL ω₂ (w, ⟨0, hm⟩) ∧
    (isRetained H hm L hL ω₁ (w, ⟨0, hm⟩) ↔ isRetained H hm L hL ω₂ (w, ⟨0, hm⟩)) := by
  have hadj_uw : H.Adj u w := (H.mem_neighborFinset u w).mp hw
  have hw_mem : (w, (⟨0, hm⟩ : Fin m)) ∈ ball₂ H u ×ˢ (Finset.univ : Finset (Fin m)) :=
    Finset.mem_product.mpr ⟨mem_ball₂_of_adj H hadj_uw, Finset.mem_univ _⟩
  have hcol_w : tentColor hm L hL ω₁ (w, ⟨0, hm⟩) = tentColor hm L hL ω₂ (w, ⟨0, hm⟩) := by
    unfold tentColor; rw [hω _ hw_mem]
  have hprio_w : prio ω₁ (w, ⟨0, hm⟩) = prio ω₂ (w, ⟨0, hm⟩) := by
    unfold prio; rw [hω _ hw_mem]
  refine ⟨hcol_w, ?_⟩
  unfold isRetained
  refine forall_congr' fun y => imp_congr_right fun hadj_wy => ?_
  have hy_mem : y ∈ ball₂ H u ×ˢ (Finset.univ : Finset (Fin m)) :=
    Finset.mem_product.mpr ⟨mem_ball₂_of_adj_adj H hadj_uw hadj_wy, Finset.mem_univ _⟩
  have hcol_y : tentColor hm L hL ω₁ y = tentColor hm L hL ω₂ y := by
    unfold tentColor; rw [hω _ hy_mem]
  have hprio_y : prio ω₁ y = prio ω₂ y := by
    unfold prio; rw [hω _ hy_mem]
  rw [hcol_y, hcol_w, hprio_y, hprio_w]

set_option exponentiation.threshold 1024 in
/-- Polynomial bound for the Talagrand exponential tail at `t = q ^ 6`, `c ≤ q + 1`, `s = 2 * D`:
when `2 ^ 100 ≤ q`, `q ^ 8 ≤ D`, and `D < (q + 1) ^ 8`,
`8 * exp(- t² / (64 * c² * (2 * D))) ≤ 1 / (64 * D ^ 7)`. -/
private lemma talagrand_exp_tail_le {D q : ℕ} {c : ℝ}
    (hq1 : 1 ≤ q) (hq : (2 : ℝ) ^ 100 ≤ (q : ℝ)) (hD_lo : q ^ 8 ≤ D) (hD_hi : D < (q + 1) ^ 8)
    (hc_pos : 0 < c) (hc_hi : c ≤ (q : ℝ) + 1) :
    8 * Real.exp (-(((q : ℝ) ^ 6) ^ 2 / (64 * c ^ 2 * ((2 * D : ℕ) : ℝ)))) ≤
      1 / (64 * (D : ℝ) ^ 7) := by
  have hq_ge1 : 1 ≤ q := hq1
  have hq_r : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq_ge1
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hD_ge1 : 1 ≤ D := le_trans (Nat.one_le_pow 8 q hq_ge1) hD_lo
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_ge1
  have hc_le_2q : c ≤ 2 * (q : ℝ) := by linarith
  have hD_le_256 : (D : ℝ) ≤ 256 * (q : ℝ) ^ 8 := by
    have h1 : (D : ℝ) ≤ ((q : ℝ) + 1) ^ 8 := by exact_mod_cast (le_of_lt hD_hi)
    have h2 : ((q : ℝ) + 1) ^ 8 ≤ (2 * (q : ℝ)) ^ 8 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 8
    calc (D : ℝ) ≤ (2 * (q : ℝ)) ^ 8 := le_trans h1 h2
      _ = 256 * (q : ℝ) ^ 8 := by ring
  -- Lower bound the exponent by `(q : ℝ) ^ 2 / 131072`:
  have hdenom_le : 64 * c ^ 2 * ((2 * D : ℕ) : ℝ) ≤ 131072 * (q : ℝ) ^ 10 := by
    have hc2 : c ^ 2 ≤ (2 * (q : ℝ)) ^ 2 := by
      have := mul_self_le_mul_self (le_of_lt hc_pos) hc_le_2q
      linarith [show c * c = c ^ 2 by ring, show (2 * (q : ℝ)) * (2 * (q : ℝ)) = (2 * (q : ℝ)) ^ 2 by ring]
    have h2D : ((2 * D : ℕ) : ℝ) ≤ 512 * (q : ℝ) ^ 8 := by
      push_cast; linarith
    calc
      64 * c ^ 2 * ((2 * D : ℕ) : ℝ)
          ≤ 64 * (2 * (q : ℝ)) ^ 2 * (512 * (q : ℝ) ^ 8) := by
            have hm1 : 64 * c ^ 2 ≤ 64 * (2 * (q : ℝ)) ^ 2 := by linarith
            exact mul_le_mul hm1 h2D (by positivity) (by positivity)
      _ = 131072 * (q : ℝ) ^ 10 := by ring
  have hexp_arg_lo : (q : ℝ) ^ 2 / 131072 ≤
      ((q ^ 6 : ℝ)) ^ 2 / (64 * c ^ 2 * ((2 * D : ℕ) : ℝ)) := by
    have hnum : ((q ^ 6 : ℝ)) ^ 2 = (q : ℝ) ^ 12 := by ring
    rw [hnum]
    calc
      (q : ℝ) ^ 2 / 131072 = (q : ℝ) ^ 12 / (131072 * (q : ℝ) ^ 10) := by
        field_simp [ne_of_gt hq_pos]
      _ ≤ (q : ℝ) ^ 12 / (64 * c ^ 2 * ((2 * D : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hdenom_le
  have hexp_le1 :
      Real.exp (-(((q ^ 6 : ℝ)) ^ 2 / (64 * c ^ 2 * ((2 * D : ℕ) : ℝ)))) ≤
        Real.exp (-((q : ℝ) ^ 2 / 131072)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hexp_le2 :
      Real.exp (-((q : ℝ) ^ 2 / 131072)) ≤ (2048 / (q : ℝ)) ^ 64 := by
    have h32 := exp_neg_le_div_pow (x := (q : ℝ) ^ 2 / 131072) (n := 32) (by positivity) (by omega)
    have hbase : ((32 : ℕ) : ℝ) / ((q : ℝ) ^ 2 / 131072) = (2048 / (q : ℝ)) ^ 2 := by
      push_cast
      field_simp [ne_of_gt hq_pos]
      norm_num
    rw [hbase, ← pow_mul] at h32
    exact h32
  -- Show `8 * (2048 / q) ^ 64 ≤ 1 / (64 * (256 * q ^ 8) ^ 7) ≤ 1 / (64 * D ^ 7)`:
  have hD7_le : 64 * (D : ℝ) ^ 7 ≤ (2 : ℝ) ^ 62 * (q : ℝ) ^ 56 := by
    have hpow7 : (D : ℝ) ^ 7 ≤ (256 * (q : ℝ) ^ 8) ^ 7 :=
      pow_le_pow_left₀ (le_of_lt hD_pos) hD_le_256 7
    calc
      64 * (D : ℝ) ^ 7 ≤ 64 * (256 * (q : ℝ) ^ 8) ^ 7 := by linarith
      _ = (2 : ℝ) ^ 62 * (q : ℝ) ^ 56 := by ring
  have hq8_ge : (2 : ℝ) ^ 800 ≤ (q : ℝ) ^ 8 := by
    have h800 : ((2 : ℝ) ^ 100) ^ 8 = (2 : ℝ) ^ 800 := by rw [← pow_mul]
    rw [← h800]
    exact pow_le_pow_left₀ (by positivity) hq 8
  have hpoly_bound : 8 * (2048 / (q : ℝ)) ^ 64 * ((2 : ℝ) ^ 62 * (q : ℝ) ^ 56) ≤ 1 := by
    have h2_8 : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
    have h2_2048 : (2048 : ℝ) = (2 : ℝ) ^ 11 := by norm_num
    have hpow_769 : (2 : ℝ) ^ 3 * ((2 : ℝ) ^ 11) ^ 64 * (2 : ℝ) ^ 62 = (2 : ℝ) ^ 769 := by
      rw [← pow_mul, ← pow_add, ← pow_add]
    have hq_cancel : (q : ℝ) ^ 56 / (q : ℝ) ^ 64 = 1 / (q : ℝ) ^ 8 := by
      have hsplit : (q : ℝ) ^ 64 = (q : ℝ) ^ 56 * (q : ℝ) ^ 8 := by rw [← pow_add]
      rw [hsplit]
      field_simp [ne_of_gt hq_pos]
    have hsimp :
        8 * (2048 / (q : ℝ)) ^ 64 * ((2 : ℝ) ^ 62 * (q : ℝ) ^ 56) =
          (2 : ℝ) ^ 769 / (q : ℝ) ^ 8 := by
      rw [div_pow, h2_8, h2_2048]
      calc
        (2 : ℝ) ^ 3 * (((2 : ℝ) ^ 11) ^ 64 / (q : ℝ) ^ 64) * ((2 : ℝ) ^ 62 * (q : ℝ) ^ 56)
            = ((2 : ℝ) ^ 3 * ((2 : ℝ) ^ 11) ^ 64 * (2 : ℝ) ^ 62) * ((q : ℝ) ^ 56 / (q : ℝ) ^ 64) := by ring
        _ = (2 : ℝ) ^ 769 * (1 / (q : ℝ) ^ 8) := by rw [hpow_769, hq_cancel]
        _ = (2 : ℝ) ^ 769 / (q : ℝ) ^ 8 := by ring
    rw [hsimp, div_le_one (by positivity)]
    have h769_800 : (2 : ℝ) ^ 769 ≤ (2 : ℝ) ^ 800 :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    exact le_trans h769_800 hq8_ge
  have hdiv_le : 8 * (2048 / (q : ℝ)) ^ 64 ≤ 1 / ((2 : ℝ) ^ 62 * (q : ℝ) ^ 56) := by
    rw [le_div_iff₀ (by positivity)]
    exact hpoly_bound
  have hD7_inv : 1 / ((2 : ℝ) ^ 62 * (q : ℝ) ^ 56) ≤ 1 / (64 * (D : ℝ) ^ 7) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) hD7_le
  linarith [hexp_le1, hexp_le2]

/-- Polynomial bound for the exceptional color-multiplicity tail:
when `200 ≤ q`, `4096 * (12 * γ₀ ^ 2) ^ 10 ≤ (q : ℝ)`, `2 ≤ γ₀`, `0 ≤ γ ≤ 2 * γ₀`,
`q ^ 8 ≤ D`, and `D < (q + 1) ^ 8`,
`2 * (D ^ 2 * (γ ^ (q + 1) / (q + 1)!)) ≤ 2 / (64 * D ^ 7)`. -/
private lemma exc_factorial_tail_le {D q : ℕ} {γ γ₀ : ℝ}
    (hq200 : 200 ≤ q) (hq_γ : 4096 * (12 * γ₀ ^ 2) ^ 10 ≤ (q : ℝ))
    (hγ₀ : 2 ≤ γ₀) (hγ0 : 0 ≤ γ) (hγ_hi : γ ≤ 2 * γ₀)
    (hD_lo : q ^ 8 ≤ D) (hD_hi : D < (q + 1) ^ 8) :
    2 * ((D : ℝ) ^ 2 * (γ ^ (q + 1) / ((q + 1).factorial : ℝ))) ≤
      2 / (64 * (D : ℝ) ^ 7) := by
  have hq_ge1 : 1 ≤ q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hD_ge1 : 1 ≤ D := le_trans (Nat.one_le_pow 8 q hq_ge1) hD_lo
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_ge1
  have hD_le_256 : (D : ℝ) ≤ 256 * (q : ℝ) ^ 8 := by
    have h1 : (D : ℝ) ≤ ((q : ℝ) + 1) ^ 8 := by exact_mod_cast (le_of_lt hD_hi)
    have h2 : ((q : ℝ) + 1) ^ 8 ≤ (2 * (q : ℝ)) ^ 8 :=
      pow_le_pow_left₀ (by positivity) (by have : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq_ge1; linarith) 8
    calc (D : ℝ) ≤ (2 * (q : ℝ)) ^ 8 := le_trans h1 h2
      _ = 256 * (q : ℝ) ^ 8 := by ring
  -- Lower bound `(q + 1)!` via `b ^ r ≤ (b + r)!` with `b = q / 2`, `r = q + 1 - q / 2`:
  let b : ℕ := q / 2
  let r : ℕ := q + 1 - b
  have hbr : b + r = q + 1 := by dsimp [b, r]; omega
  have hr80 : 80 ≤ r := by dsimp [b, r]; omega
  have h2r : q + 1 ≤ 2 * r := by dsimp [b, r]; omega
  have hb_lo_real : (q : ℝ) / 3 ≤ (b : ℝ) := by
    have hnat : q ≤ 3 * b := by dsimp [b]; omega
    have hreal : (q : ℝ) ≤ 3 * (b : ℝ) := by exact_mod_cast hnat
    linarith
  have hfact_lo : (b : ℝ) ^ r ≤ ((q + 1).factorial : ℝ) := by
    have hnat : b ^ r ≤ (q + 1).factorial := by
      rw [← hbr]; exact pow_le_add_factorial b r
    exact_mod_cast hnat
  have h12γ_pos : 0 < 12 * γ₀ ^ 2 := by positivity
  have hquot_ge1 : 1 ≤ (q : ℝ) / (12 * γ₀ ^ 2) := by
    rw [ one_le_div h12γ_pos]
    have hpow1 : 12 * γ₀ ^ 2 ≤ (12 * γ₀ ^ 2) ^ 10 := by
      have h12_ge1 : (1 : ℝ) ≤ 12 * γ₀ ^ 2 := by nlinarith
      calc 12 * γ₀ ^ 2 = (12 * γ₀ ^ 2) ^ 1 := (pow_one _).symm
        _ ≤ (12 * γ₀ ^ 2) ^ 10 := pow_le_pow_right₀ h12_ge1 (by omega)
    linarith [show 0 ≤ 4095 * (12 * γ₀ ^ 2) ^ 10 by positivity]
  have hquot_r : ((q : ℝ) / (12 * γ₀ ^ 2)) ^ 80 ≤ ((q : ℝ) / (12 * γ₀ ^ 2)) ^ r :=
    pow_le_pow_right₀ hquot_ge1 hr80
  have h2γ₀_ge1 : (1 : ℝ) ≤ 2 * γ₀ := by linarith
  have hγ_pow : γ ^ (q + 1) ≤ (4 * γ₀ ^ 2) ^ r := by
    calc
      γ ^ (q + 1) ≤ (2 * γ₀) ^ (q + 1) := pow_le_pow_left₀ hγ0 hγ_hi (q + 1)
      _ ≤ (2 * γ₀) ^ (2 * r) := pow_le_pow_right₀ h2γ₀_ge1 h2r
      _ = ((2 * γ₀) ^ 2) ^ r := pow_mul (2 * γ₀) 2 r
      _ = (4 * γ₀ ^ 2) ^ r := by ring
  have hb_pow_lo : (4 * γ₀ ^ 2) ^ r * ((q : ℝ) / (12 * γ₀ ^ 2)) ^ 80 ≤ (b : ℝ) ^ r := by
    calc
      (4 * γ₀ ^ 2) ^ r * ((q : ℝ) / (12 * γ₀ ^ 2)) ^ 80
          ≤ (4 * γ₀ ^ 2) ^ r * ((q : ℝ) / (12 * γ₀ ^ 2)) ^ r :=
            mul_le_mul_of_nonneg_left hquot_r (by positivity)
      _ = ((4 * γ₀ ^ 2) * ((q : ℝ) / (12 * γ₀ ^ 2))) ^ r := (mul_pow _ _ r).symm
      _ = ((q : ℝ) / 3) ^ r := by
            congr 1
            field_simp [ne_of_gt (show (0 : ℝ) < γ₀ by linarith)]; ring
      _ ≤ (b : ℝ) ^ r := pow_le_pow_left₀ (by positivity) hb_lo_real r
  have hratio_le : γ ^ (q + 1) / ((q + 1).factorial : ℝ) ≤
      ((12 * γ₀ ^ 2) / (q : ℝ)) ^ 80 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))]
    have hinv : ((12 * γ₀ ^ 2) / (q : ℝ)) ^ 80 * ((q : ℝ) / (12 * γ₀ ^ 2)) ^ 80 = 1 := by
      have hbase1 : ((12 * γ₀ ^ 2) / (q : ℝ)) * ((q : ℝ) / (12 * γ₀ ^ 2)) = 1 := by
        field_simp [ne_of_gt h12γ_pos, ne_of_gt hq_pos]
      rw [← mul_pow, hbase1, one_pow]
    calc
      γ ^ (q + 1) = (γ ^ (q + 1) * (((12 * γ₀ ^ 2) / (q : ℝ)) ^ 80 *
          ((q : ℝ) / (12 * γ₀ ^ 2)) ^ 80)) := by rw [hinv, mul_one]
      _ = ((12 * γ₀ ^ 2) / (q : ℝ)) ^ 80 * (γ ^ (q + 1) * ((q : ℝ) / (12 * γ₀ ^ 2)) ^ 80) := by
          ring
      _ ≤ ((12 * γ₀ ^ 2) / (q : ℝ)) ^ 80 *
            ((4 * γ₀ ^ 2) ^ r * ((q : ℝ) / (12 * γ₀ ^ 2)) ^ 80) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hγ_pow (by positivity)) (by positivity)
      _ ≤ ((12 * γ₀ ^ 2) / (q : ℝ)) ^ 80 * ((q + 1).factorial : ℝ) :=
          mul_le_mul_of_nonneg_left (le_trans hb_pow_lo hfact_lo) (by positivity)
  have hD9 : 64 * (D : ℝ) ^ 9 ≤ (2 : ℝ) ^ 78 * (q : ℝ) ^ 72 := by
    have hpow9 : (D : ℝ) ^ 9 ≤ (256 * (q : ℝ) ^ 8) ^ 9 :=
      pow_le_pow_left₀ (le_of_lt hD_pos) hD_le_256 9
    calc
      64 * (D : ℝ) ^ 9 ≤ 64 * (256 * (q : ℝ) ^ 8) ^ 9 := by linarith
      _ = (2 : ℝ) ^ 78 * (q : ℝ) ^ 72 := by ring
  have hq8_γ : 4096 ^ 8 * (12 * γ₀ ^ 2) ^ 80 ≤ (q : ℝ) ^ 8 := by
    calc
      (4096 : ℝ) ^ 8 * (12 * γ₀ ^ 2) ^ 80
          = (4096 * (12 * γ₀ ^ 2) ^ 10) ^ 8 := by ring
      _ ≤ (q : ℝ) ^ 8 := pow_le_pow_left₀ (by positivity) hq_γ 8
  have hprod_le1 : ((12 * γ₀ ^ 2) / (q : ℝ)) ^ 80 * ((2 : ℝ) ^ 78 * (q : ℝ) ^ 72) ≤ 1 := by
    have hq_cancel72 : (q : ℝ) ^ 72 / (q : ℝ) ^ 80 = 1 / (q : ℝ) ^ 8 := by
      have hsplit : (q : ℝ) ^ 80 = (q : ℝ) ^ 72 * (q : ℝ) ^ 8 := by rw [← pow_add]
      rw [hsplit]; field_simp [ne_of_gt hq_pos]
    have hsimp : ((12 * γ₀ ^ 2) / (q : ℝ)) ^ 80 * ((2 : ℝ) ^ 78 * (q : ℝ) ^ 72) =
        ((2 : ℝ) ^ 78 * (12 * γ₀ ^ 2) ^ 80) / (q : ℝ) ^ 8 := by
      rw [div_pow]
      calc
        ((12 * γ₀ ^ 2) ^ 80 / (q : ℝ) ^ 80) * ((2 : ℝ) ^ 78 * (q : ℝ) ^ 72)
            = ((2 : ℝ) ^ 78 * (12 * γ₀ ^ 2) ^ 80) * ((q : ℝ) ^ 72 / (q : ℝ) ^ 80) := by ring
        _ = ((2 : ℝ) ^ 78 * (12 * γ₀ ^ 2) ^ 80) * (1 / (q : ℝ) ^ 8) := by rw [hq_cancel72]
        _ = ((2 : ℝ) ^ 78 * (12 * γ₀ ^ 2) ^ 80) / (q : ℝ) ^ 8 := by ring
    rw [hsimp, div_le_one (by positivity)]
    have h78_96 : (2 : ℝ) ^ 78 ≤ (4096 : ℝ) ^ 8 := by norm_num
    calc
      (2 : ℝ) ^ 78 * (12 * γ₀ ^ 2) ^ 80
          ≤ (4096 : ℝ) ^ 8 * (12 * γ₀ ^ 2) ^ 80 :=
            mul_le_mul_of_nonneg_right h78_96 (by positivity)
      _ ≤ (q : ℝ) ^ 8 := hq8_γ
  have hD2_7 : (D : ℝ) ^ 2 * (γ ^ (q + 1) / ((q + 1).factorial : ℝ)) * (64 * (D : ℝ) ^ 7) ≤ 1 := by
    calc
      (D : ℝ) ^ 2 * (γ ^ (q + 1) / ((q + 1).factorial : ℝ)) * (64 * (D : ℝ) ^ 7)
          = (γ ^ (q + 1) / ((q + 1).factorial : ℝ)) * (64 * (D : ℝ) ^ 9) := by ring
      _ ≤ ((12 * γ₀ ^ 2) / (q : ℝ)) ^ 80 * ((2 : ℝ) ^ 78 * (q : ℝ) ^ 72) :=
          mul_le_mul hratio_le hD9 (by positivity) (by positivity)
      _ ≤ 1 := hprod_le1
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- **Single-Step Priority List-Coloring Nibble Theorem** (`arXiv:2007.07874`, Lemma 2.5 with
`prioSaving σ`):
for every `ι₀ > 0`, there exist `γ₀ ≥ 2` and `D_nibble ≥ 16` (depending **only** on `ι₀`, uniform
across all `σ ∈ [0, 1]`) such that for any finite simple graph `G : SimpleGraph V` satisfying
`IsLocallySparseAt G D σ` with `D ≥ D_nibble`, `k ≥ 4`, `γ₀ ≤ D / k ≤ 2 * γ₀`, `0 ≤ σ ≤ 1`, and
any `k`-uniform list assignment `L : V → Finset ℕ` (`L v ⊆ Finset.range K`, `(L v).card = k`),
there exist an uncolored subset `U : Finset V` and a partial proper coloring `c : V → ℕ` on `V \ U`
such that:
1. `∀ v, v ∉ U → c v ∈ L v`,
2. `∀ u v, u ∉ U → v ∉ U → G.Adj u v → c u ≠ c v`,
3. for every `v ∈ U`, at least `(k : ℝ) - (1 - prioSaving σ + ι₀) * (1 - μ) * (D : ℝ) - q ^ 6`
   colors in `L v` do not appear on `(G.neighborFinset v \ U).image c`,
4. `∀ u : V, |(G.neighborFinset u ∩ U).card| ≤ μ * D + (q ^ 6 + 9 * γ₀)`, and
5. `∀ u v : V, u ≠ v → |(G.neighborFinset u ∩ G.neighborFinset v ∩ U).card| ≤
     μ * |(G.neighborFinset u ∩ G.neighborFinset v).card| + (q ^ 6 + 9 * γ₀)`,
where `μ = 1 - (1 - exp(-(D / k))) / (D / k)` and `q = Nat.sqrt (Nat.sqrt (Nat.sqrt D))`. -/
theorem exists_nibble_step_of_isLocallySparseAt {ι₀ : ℝ} (hι₀ : 0 < ι₀) :
    ∃ (γ₀ : ℝ) (D_nibble : ℕ), 2 ≤ γ₀ ∧ 16 ≤ D_nibble ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj]
        {D k K : ℕ} {σ : ℝ} (L : V → Finset ℕ),
        D_nibble ≤ D → 4 ≤ k →
        γ₀ ≤ (D : ℝ) / (k : ℝ) → (D : ℝ) / (k : ℝ) ≤ 2 * γ₀ →
        0 ≤ σ → σ ≤ 1 →
        IsLocallySparseAt G D σ →
        (∀ v : V, L v ⊆ Finset.range K) →
        (∀ v : V, (L v).card = k) →
        let γ : ℝ := (D : ℝ) / (k : ℝ)
        let μ : ℝ := 1 - (1 - Real.exp (-γ)) / γ
        let q : ℕ := Nat.sqrt (Nat.sqrt (Nat.sqrt D))
        ∃ (U : Finset V) (c : V → ℕ),
          (∀ v : V, v ∉ U → c v ∈ L v) ∧
          (∀ u v : V, u ∉ U → v ∉ U → G.Adj u v → c u ≠ c v) ∧
          (∀ v : V,
            (k : ℝ) - (1 - prioSaving σ + ι₀) * (1 - μ) * (D : ℝ) - ((q ^ 6 : ℕ) : ℝ) ≤
              (((L v) \ ((G.neighborFinset v \ U).image c)).card : ℝ)) ∧
          (∀ u : V,
            (((G.neighborFinset u ∩ U).card : ℕ) : ℝ) ≤
              μ * (D : ℝ) + (((q ^ 6 : ℕ) : ℝ) + 9 * γ₀)) ∧
          (∀ u v : V, u ≠ v →
            (((G.neighborFinset u ∩ G.neighborFinset v ∩ U).card : ℕ) : ℝ) ≤
              μ * (((G.neighborFinset u ∩ G.neighborFinset v).card : ℕ) : ℝ) +
                (((q ^ 6 : ℕ) : ℝ) + 9 * γ₀)) := by
  rcases priority_indep_nhbd_ratio_le_uniform hι₀ with ⟨γ₀, Δ_ps, hγ₀_ge2, hΔ_ps_ge16, hps⟩
  let Q_min : ℕ := max (Nat.ceil ((2 : ℝ) ^ 100))
    (max Δ_ps (Nat.ceil (4096 * (12 * γ₀ ^ 2) ^ 10) + 200))
  let D_nibble : ℕ := Nat.ceil ((Q_min : ℝ) ^ 8)
  have hQ_min_ge16 : 16 ≤ Q_min := le_trans hΔ_ps_ge16 (le_trans (le_max_left _ _) (le_max_right _ _))
  have hD_nibble_ge16 : 16 ≤ D_nibble := by
    have h1 : (16 : ℝ) ≤ (Q_min : ℝ) := by exact_mod_cast hQ_min_ge16
    have h2 : (16 : ℝ) ≤ (Q_min : ℝ) ^ 8 := by
      calc (16 : ℝ) ≤ (Q_min : ℝ) ^ 1 := by simpa using h1
        _ ≤ (Q_min : ℝ) ^ 8 := pow_le_pow_right₀ (by linarith) (by omega)
    have h3 : (16 : ℝ) ≤ (D_nibble : ℝ) := le_trans h2 (Nat.le_ceil _)
    exact_mod_cast h3
  refine ⟨γ₀, D_nibble, hγ₀_ge2, hD_nibble_ge16, ?_⟩
  intro V _ _ G _ D k K σ L hD_min hk hγ_lo hγ_hi hσ0 hσ1 hG hL_sub hL_card γ μ q
  have hD_ge16 : 16 ≤ D := le_trans hD_nibble_ge16 hD_min
  have hD_pos : 0 < D := by omega
  have hk_pos : 0 < k := by omega
  have hk_le_D : k ≤ D := by
    have hk_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    have : 2 * (k : ℝ) ≤ (D : ℝ) := by
      have := (le_div_iff₀ hk_r).mp (le_trans hγ₀_ge2 hγ_lo)
      linarith
    have hkr : (k : ℝ) ≤ (D : ℝ) := by linarith
    exact_mod_cast hkr
  have hQ_pow_le_D : Q_min ^ 8 ≤ D := by
    have h1 : ((Q_min ^ 8 : ℕ) : ℝ) = (Q_min : ℝ) ^ 8 := by push_cast; rfl
    have h2 : (Q_min : ℝ) ^ 8 ≤ (D_nibble : ℝ) := Nat.le_ceil ((Q_min : ℝ) ^ 8)
    have h3 : (D_nibble : ℝ) ≤ (D : ℝ) := Nat.cast_le.mpr hD_min
    have h4 : ((Q_min ^ 8 : ℕ) : ℝ) ≤ (D : ℝ) := by linarith
    exact Nat.cast_le.mp h4
  have hq_ge : Q_min ≤ q := eighthRoot_ge_of_pow_le hQ_pow_le_D
  have hq_2_100 : (2 : ℝ) ^ 100 ≤ (q : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast (le_trans (le_max_left _ _) hq_ge))
  have hq_200 : 200 ≤ q := by
    have : 200 ≤ Q_min := le_trans (by omega) (le_trans (le_max_right _ _) (le_max_right _ _))
    exact le_trans this hq_ge
  have hq_γ : 4096 * (12 * γ₀ ^ 2) ^ 10 ≤ (q : ℝ) := by
    have h1 : 4096 * (12 * γ₀ ^ 2) ^ 10 ≤ (Nat.ceil (4096 * (12 * γ₀ ^ 2) ^ 10) : ℝ) :=
      Nat.le_ceil _
    have h2 : Nat.ceil (4096 * (12 * γ₀ ^ 2) ^ 10) ≤ q :=
      le_trans (by omega) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hq_ge))
    exact le_trans h1 (by exact_mod_cast h2)
  have hD_ps : Δ_ps ≤ D := by
    have h1 : Δ_ps ≤ q := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hq_ge)
    have h2 : q ≤ D := le_trans (by
      calc q = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)) (eighthRoot_bounds D).1
    exact le_trans h1 h2
  rcases eighthRoot_bounds D with ⟨hq8_le_D, hD_lt_q1⟩
  -- Step 1: Embed `G` into `H := regSuperGraph G D` on `W := Bool × Fin D × V`:
  let W := Bool × Fin D × V
  let H := regSuperGraph G D
  let emb : V → W := fun v => (false, ⟨0, hD_pos⟩, v)
  rcases regSuperGraph_properties G hD_pos hG with ⟨hemb_inj, hemb_adj, hH_reg, hH_sparse⟩
  -- Step 2: Embed lists `L` into `Fin (m * k)` with `m := K / k + 1`:
  let m : ℕ := K / k + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hK_lt_mk : K < m * k := by
    dsimp only [m]
    rw [mul_comm]
    have := Nat.lt_mul_div_succ K hk_pos
    simpa [mul_comm] using this
  let toFinMK : ∀ {v : V} (a : ℕ), a ∈ L v → Fin (m * k) := fun {v} a ha =>
    ⟨a, lt_trans (Finset.mem_range.mp (hL_sub v ha)) hK_lt_mk⟩
  let L_H : W → Finset (Fin (m * k)) := fun x =>
    (L x.2.2).attach.image (fun p => toFinMK p.1 p.2)
  have hL_H_card : ∀ x : W, (L_H x).card = k := by
    intro x
    dsimp only [L_H]
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_attach, hL_card x.2.2]
    · intro p₁ p₂ h
      exact Subtype.ext (congrArg Fin.val h)
  -- Step 3: Set discrete priority space `Q := D ^ 3` and instantiate `priority_indep_nhbd_ratio_le_uniform`:
  let Q : ℕ := D ^ 3
  have hQ_pos : 0 < Q := Nat.pow_pos hD_pos
  have hne_pc : Nonempty (PriorityCoord k Q) := nonempty_priorityCoord hk_pos hQ_pos
  rcases hps H hD_ps hk (le_refl Q) hγ_lo hγ_hi hσ0 hσ1 hH_reg with ⟨hsingle_H, hratio_H⟩
  -- Expectation bounds on `survivingCount` and `uncoloredCount`:
  have hγ_pos : 0 < γ := lt_of_lt_of_le (by linarith) hγ_lo
  have h1mμ_D : (1 - μ) * (D : ℝ) = (k : ℝ) * (1 - Real.exp (-γ)) := by
    dsimp only [μ, γ]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hk_pos)
    have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hD_pos)
    field_simp [hk_ne, hD_ne]
    ring
  have hexp_surv_lo : ∀ w : W,
      (k : ℝ) - (1 - prioSaving σ + ι₀) * (1 - μ) * (D : ℝ) ≤
        Finset.expect Finset.univ (survivingCount H hm_pos L_H hL_H_card w (Q := Q)) := by
    intro w
    have hsub_eq : Finset.expect Finset.univ (survivingCount H hm_pos L_H hL_H_card w (Q := Q)) =
        (k : ℝ) - Finset.expect Finset.univ (fun ω : PrioritySpace (W × Fin m) k Q =>
          ((deletedColors H hm_pos L_H hL_H_card ω w).card : ℝ)) := by
      let : Nonempty (PrioritySpace (W × Fin m) k Q) := ⟨fun _ => Classical.choice hne_pc⟩
      rw [Finset.expect_congr rfl (fun ω _ => survivingCount_eq_sub H hm_pos L_H hL_H_card w ω),
        Finset.expect_sub_distrib, Fintype.expect_const]
    rw [hsub_eq]
    have hdel_exp : Finset.expect Finset.univ (fun ω : PrioritySpace (W × Fin m) k Q =>
        ((deletedColors H hm_pos L_H hL_H_card ω w).card : ℝ)) =
        ∑ a ∈ L_H w, unifProb (fun ω : PrioritySpace (W × Fin m) k Q =>
          a ∈ deletedColors H hm_pos L_H hL_H_card ω w) := by
      have hcard_sum : ∀ ω : PrioritySpace (W × Fin m) k Q,
          ((deletedColors H hm_pos L_H hL_H_card ω w).card : ℝ) =
            ∑ a ∈ L_H w, if a ∈ deletedColors H hm_pos L_H hL_H_card ω w then (1 : ℝ) else 0 := by
        intro ω
        have hflt : (L_H w).filter (fun a => a ∈ deletedColors H hm_pos L_H hL_H_card ω w) =
            deletedColors H hm_pos L_H hL_H_card ω w := by
          ext a
          simp only [Finset.mem_filter]
          exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_filter.mp h).1, h⟩⟩
        have hboole := (Finset.sum_boole (R := ℝ)
          (fun a => a ∈ deletedColors H hm_pos L_H hL_H_card ω w) (L_H w)).symm
        rwa [hflt] at hboole
      rw [Finset.expect_congr rfl (fun ω _ => hcard_sum ω), Finset.expect_sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.expect_congr rfl fun ω _ => ?_
      by_cases ha : a ∈ deletedColors H hm_pos L_H hL_H_card ω w <;>
        simp only [ha, ↓reduceIte]
    rcases hratio_H w (hH_sparse w) with ⟨_, _, hprob_nonempty⟩
    have hEr_le : Finset.expect Finset.univ (fun ω : PrioritySpace W k Q => indepNhbdCount H w ω) ≤
        1 - Real.exp (-γ) := by
      have hEr_sum : Finset.expect Finset.univ (fun ω : PrioritySpace W k Q => indepNhbdCount H w ω) =
          ∑ u ∈ H.neighborFinset w, unifProb (fun ω : PrioritySpace W k Q => inIndepSet H ω u) := by
        unfold indepNhbdCount
        have hc : ∀ ω : PrioritySpace W k Q,
            (((H.neighborFinset w).filter (fun v => inIndepSet H ω v)).card : ℝ) =
              ∑ u ∈ H.neighborFinset w, if inIndepSet H ω u then (1 : ℝ) else 0 := fun ω =>
          (Finset.sum_boole (R := ℝ) (fun v => inIndepSet H ω v) (H.neighborFinset w)).symm
        rw [Finset.expect_congr rfl (fun ω _ => hc ω), Finset.expect_sum_comm]
        refine Finset.sum_congr rfl fun u _ => Finset.expect_congr rfl fun ω _ => ?_
        by_cases hu : inIndepSet H ω u <;> simp only [hu, ↓reduceIte]
      rw [hEr_sum]
      have h2γ_le_Q : γ ≤ (Q : ℝ) := by
        have h1 : γ ≤ 2 * γ₀ := hγ_hi
        have h2 : 2 * γ₀ ≤ (D : ℝ) := by
          have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ))).mp hγ_lo
          nlinarith
        have h3 : (D : ℝ) ≤ (Q : ℝ) := by
          dsimp only [Q]; push_cast
          have hD1 : (1 : ℝ) ≤ (D : ℝ) := Nat.one_le_cast.mpr hD_pos
          nlinarith [sq_nonneg (D : ℝ)]
        linarith
      calc
        (∑ u ∈ H.neighborFinset w, unifProb (fun ω : PrioritySpace W k Q => inIndepSet H ω u))
            ≤ ∑ _u ∈ H.neighborFinset w, ((1 - Real.exp (-γ)) / (D : ℝ)) :=
              Finset.sum_le_sum fun u _ =>
                (single_vertex_inIndepSet_prob_bounds H hD_pos (by omega) hQ_pos u (hH_reg u) h2γ_le_Q).2
        _ = 1 - Real.exp (-γ) := by
              rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, hH_reg w,
                nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]
    have hprio_coef_nn : 0 ≤ 1 - prioSaving σ + ι₀ := by
      have := (prioSaving_bounds hσ0 hσ1).2
      linarith
    have hper_a : ∀ a ∈ L_H w,
        unifProb (fun ω : PrioritySpace (W × Fin m) k Q =>
          a ∈ deletedColors H hm_pos L_H hL_H_card ω w) ≤
          (1 - prioSaving σ + ι₀) * (1 - Real.exp (-γ)) := fun a ha =>
      le_trans (unifProb_mem_deletedColors_le H hk_pos hm_pos hQ_pos L_H hL_H_card w ha)
        (le_trans hprob_nonempty (mul_le_mul_of_nonneg_left hEr_le hprio_coef_nn))
    have hdel_le : Finset.expect Finset.univ (fun ω : PrioritySpace (W × Fin m) k Q =>
        ((deletedColors H hm_pos L_H hL_H_card ω w).card : ℝ)) ≤
        (1 - prioSaving σ + ι₀) * (1 - μ) * (D : ℝ) := by
      rw [hdel_exp]
      calc
        (∑ a ∈ L_H w, unifProb (fun ω : PrioritySpace (W × Fin m) k Q =>
            a ∈ deletedColors H hm_pos L_H hL_H_card ω w))
            ≤ ∑ _a ∈ L_H w, ((1 - prioSaving σ + ι₀) * (1 - Real.exp (-γ))) :=
              Finset.sum_le_sum hper_a
        _ = (k : ℝ) * ((1 - prioSaving σ + ι₀) * (1 - Real.exp (-γ))) := by
              rw [Finset.sum_const, hL_H_card w, nsmul_eq_mul]
        _ = (1 - prioSaving σ + ι₀) * ((k : ℝ) * (1 - Real.exp (-γ))) := by ring
        _ = (1 - prioSaving σ + ι₀) * (1 - μ) * (D : ℝ) := by rw [← h1mμ_D]; ring
    linarith
  have hexp_uncol_hi : ∀ S : Finset W, S.card ≤ D →
      Finset.expect Finset.univ (uncoloredCount H hm_pos L_H hL_H_card S (Q := Q)) ≤
        μ * (S.card : ℝ) + 9 * γ₀ := by
    intro S hS_card
    have hsum_eq : Finset.expect Finset.univ (uncoloredCount H hm_pos L_H hL_H_card S (Q := Q)) =
        ∑ w ∈ S, unifProb (fun ω : PrioritySpace (W × Fin m) k Q =>
          ¬ isRetained H hm_pos L_H hL_H_card ω (w, ⟨0, hm_pos⟩)) := by
      unfold uncoloredCount
      have hc : ∀ ω : PrioritySpace (W × Fin m) k Q,
          ((S.filter (fun w => ¬ isRetained H hm_pos L_H hL_H_card ω (w, ⟨0, hm_pos⟩))).card : ℝ) =
            ∑ w ∈ S, if ¬ isRetained H hm_pos L_H hL_H_card ω (w, ⟨0, hm_pos⟩) then (1 : ℝ) else 0 :=
        fun ω => (Finset.sum_boole (R := ℝ)
          (fun w => ¬ isRetained H hm_pos L_H hL_H_card ω (w, ⟨0, hm_pos⟩)) S).symm
      rw [Finset.expect_congr rfl (fun ω _ => hc ω), Finset.expect_sum_comm]
      refine Finset.sum_congr rfl fun w _ => Finset.expect_congr rfl fun ω _ => ?_
      by_cases hw : ¬ isRetained H hm_pos L_H hL_H_card ω (w, ⟨0, hm_pos⟩) <;>
        simp only [hw, ↓reduceIte]
    rw [hsum_eq]
    have hper_w : ∀ w : W,
        unifProb (fun ω : PrioritySpace (W × Fin m) k Q =>
          ¬ isRetained H hm_pos L_H hL_H_card ω (w, ⟨0, hm_pos⟩)) ≤
          μ + 9 * γ₀ / (D : ℝ) := by
      intro w
      rw [@unifProb_not _ _ _ _ _ (fun _ => hne_pc), unifProb_isRetained_eq H hk_pos hm_pos hQ_pos L_H hL_H_card w]
      have hlo := (abs_sub_le_iff.mp (hsingle_H w)).2
      have h1mμ : (k : ℝ) * ((1 - Real.exp (-γ)) / (D : ℝ)) = 1 - μ := by
        dsimp only [μ, γ]
        have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hk_pos)
        have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hD_pos)
        field_simp [hk_ne, hD_ne]
        ring
      have herr : (k : ℝ) * (9 * γ₀ ^ 2 / (D : ℝ) ^ 2) ≤ 9 * γ₀ / (D : ℝ) := by
        have hk_div : (k : ℝ) / (D : ℝ) ≤ 1 / γ₀ := by
          rw [div_le_div_iff₀ (by positivity) (by linarith)]
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ))).mp hγ_lo
          linarith
        calc
          (k : ℝ) * (9 * γ₀ ^ 2 / (D : ℝ) ^ 2)
              = ((k : ℝ) / (D : ℝ)) * (9 * γ₀ ^ 2 / (D : ℝ)) := by ring
          _ ≤ (1 / γ₀) * (9 * γ₀ ^ 2 / (D : ℝ)) :=
              mul_le_mul_of_nonneg_right hk_div (by positivity)
          _ = 9 * γ₀ / (D : ℝ) := by
              field_simp [show γ₀ ≠ 0 by linarith, show (D : ℝ) ≠ 0 by positivity]
      have hmul := mul_le_mul_of_nonneg_left hlo (by positivity : (0 : ℝ) ≤ (k : ℝ))
      linarith
    calc
      (∑ w ∈ S, unifProb (fun ω : PrioritySpace (W × Fin m) k Q =>
          ¬ isRetained H hm_pos L_H hL_H_card ω (w, ⟨0, hm_pos⟩)))
          ≤ ∑ _w ∈ S, (μ + 9 * γ₀ / (D : ℝ)) := Finset.sum_le_sum fun w _ => hper_w w
      _ = μ * (S.card : ℝ) + (S.card : ℝ) * (9 * γ₀ / (D : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ μ * (S.card : ℝ) + (D : ℝ) * (9 * γ₀ / (D : ℝ)) :=
            add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS_card) (by positivity)) _
      _ = μ * (S.card : ℝ) + 9 * γ₀ := by
            congr 1; exact mul_div_cancel₀ _ (by positivity)
  -- Step 4: Apply Symmetric Lovász Local Lemma on `W ⊕ Pairs₂(H)`:
  let Pairs₂ := {p : W × W // (H.neighborFinset p.1 ∩ H.neighborFinset p.2).Nonempty}
  let BadIdx := W ⊕ Pairs₂
  let t : ℝ := (q : ℝ) ^ 6
  have ht_nat_eq : ((q ^ 6 : ℕ) : ℝ) = t := by dsimp [t]; push_cast; rfl
  have ht_pos : 0 < t := by
    rw [← ht_nat_eq]; exact Nat.cast_pos.mpr (Nat.pow_pos (by omega))
  let BadEvent : BadIdx → PrioritySpace (W × Fin m) k Q → Prop
    | Sum.inl w => fun ω =>
        t ≤ |survivingCount H hm_pos L_H hL_H_card w ω -
          Finset.expect Finset.univ (survivingCount H hm_pos L_H hL_H_card w (Q := Q))|
    | Sum.inr p => fun ω =>
        t ≤ |uncoloredCount H hm_pos L_H hL_H_card
          (H.neighborFinset p.1.1 ∩ H.neighborFinset p.1.2) ω -
          Finset.expect Finset.univ (uncoloredCount H hm_pos L_H hL_H_card
            (H.neighborFinset p.1.1 ∩ H.neighborFinset p.1.2) (Q := Q))|
  let center : BadIdx → W
    | Sum.inl w => w
    | Sum.inr p => p.1.1
  let supp : BadIdx → Finset (W × Fin m) := fun b =>
    ball₂ H (center b) ×ˢ (Finset.univ : Finset (Fin m))
  have hsupp : ∀ b : BadIdx, DependsOn (BadEvent b) (supp b : Set (W × Fin m)) := by
    intro b ω₁ ω₂ hω
    cases b with
    | inl w =>
        have hdel_eq : deletedColors H hm_pos L_H hL_H_card ω₁ w =
            deletedColors H hm_pos L_H hL_H_card ω₂ w := by
          unfold deletedColors
          refine Finset.filter_congr fun a _ => exists_congr fun u => and_congr_right fun hu => ?_
          rcases isRetained_eq_of_eq_on_ball₂ H hm_pos L_H hL_H_card hu hω with ⟨hc, hr⟩
          rw [hc, hr]
        have hsurv_eq : survivingCount H hm_pos L_H hL_H_card w ω₁ =
            survivingCount H hm_pos L_H hL_H_card w ω₂ := by
          unfold survivingCount; rw [hdel_eq]
        dsimp only [BadEvent]; rw [hsurv_eq]
    | inr p =>
        have huncol_eq : uncoloredCount H hm_pos L_H hL_H_card
            (H.neighborFinset p.1.1 ∩ H.neighborFinset p.1.2) ω₁ =
            uncoloredCount H hm_pos L_H hL_H_card
              (H.neighborFinset p.1.1 ∩ H.neighborFinset p.1.2) ω₂ := by
          unfold uncoloredCount
          congr 2
          refine Finset.filter_congr fun u hu => ?_
          have hu1 : u ∈ H.neighborFinset p.1.1 := (Finset.mem_inter.mp hu).1
          exact not_congr (isRetained_eq_of_eq_on_ball₂ H hm_pos L_H hL_H_card hu1 hω).2
        dsimp only [BadEvent]; rw [huncol_eq]
  -- Bad-event probability `≤ 3 / (64 * D ^ 7)`:
  let p_lll : ℝ := 3 / (64 * (D : ℝ) ^ 7)
  have hp_prob : ∀ b : BadIdx, unifProb (BadEvent b) ≤ p_lll := by
    intro b
    have hs_pos : 0 < 2 * D := by omega
    have hD_ge1_r : (1 : ℝ) ≤ (D : ℝ) := Nat.one_le_cast.mpr hD_pos
    have hD7_ge_D : (D : ℝ) ≤ (D : ℝ) ^ 7 := by
      calc (D : ℝ) = (D : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (D : ℝ) ^ 7 := pow_le_pow_right₀ hD_ge1_r (by omega)
    have ht_ge1 : (1 : ℝ) ≤ t := by
      rw [← ht_nat_eq]; exact Nat.one_le_cast.mpr (Nat.pow_pos (by omega))
    cases b with
    | inl w =>
        have hcert := hasUpwardCertificates_survivingCount (Q := Q) H hm_pos L_H hL_H_card w
          (le_of_eq (hH_reg w))
        have hexp64 := talagrand_exp_tail_le (c := 2) (by omega) hq_2_100 hq8_le_D hD_lt_q1
          (by norm_num) (by have : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr (by omega); linarith)
        have hprob_false : unifProb (fun _ : PrioritySpace (W × Fin m) k Q => False) = 0 :=
          unifProb_false
        have hslack : (D : ℝ) * (8 * Real.exp (-(t ^ 2 / (64 * 2 ^ 2 * ((2 * D : ℕ) : ℝ)))) +
            2 * unifProb (fun _ : PrioritySpace (W × Fin m) k Q => False)) ≤ t / 4 := by
          rw [hprob_false, mul_zero, add_zero]
          have h1 : (D : ℝ) * (8 * Real.exp (-(t ^ 2 / (64 * 2 ^ 2 * ((2 * D : ℕ) : ℝ))))) ≤
              (D : ℝ) * (1 / (64 * (D : ℝ) ^ 7)) :=
            mul_le_mul_of_nonneg_left hexp64 (by positivity)
          have h2 : (D : ℝ) * (1 / (64 * (D : ℝ) ^ 7)) ≤ 1 / 64 := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
          linarith
        have hX_hi : ∀ ω : PrioritySpace (W × Fin m) k Q, survivingCount H hm_pos L_H hL_H_card w ω ≤ (D : ℝ) := by
          intro ω
          unfold survivingCount
          exact le_trans (Nat.cast_le.mpr (le_trans (Finset.card_le_card Finset.sdiff_subset)
            (le_of_eq (hL_H_card w)))) (Nat.cast_le.mpr hk_le_D)
        have htal := unifProb_abs_sub_expect_ge_le_of_upwardCertificates hs_pos (by norm_num : (0 : ℝ) < 2)
          ht_pos (fun _ => Nat.cast_nonneg _) hX_hi hcert (by rw [hprob_false]; norm_num) hslack
        have hexp16_le_64 :
            Real.exp (-(t ^ 2 / (16 * 2 ^ 2 * ((2 * D : ℕ) : ℝ)))) ≤
              Real.exp (-(t ^ 2 / (64 * 2 ^ 2 * ((2 * D : ℕ) : ℝ)))) := by
          apply Real.exp_le_exp.mpr
          have h2D_nn : (0 : ℝ) ≤ ((2 * D : ℕ) : ℝ) := Nat.cast_nonneg _
          have : t ^ 2 / (64 * 2 ^ 2 * ((2 * D : ℕ) : ℝ)) ≤
              t ^ 2 / (16 * 2 ^ 2 * ((2 * D : ℕ) : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [h2D_nn])
          linarith
        dsimp only [BadEvent, p_lll]
        rw [hprob_false, mul_zero, add_zero] at htal
        calc
          unifProb (BadEvent (Sum.inl w))
              ≤ 8 * Real.exp (-(t ^ 2 / (64 * 2 ^ 2 * ((2 * D : ℕ) : ℝ)))) :=
                le_trans htal (by linarith)
          _ ≤ 1 / (64 * (D : ℝ) ^ 7) := hexp64
          _ ≤ 3 / (64 * (D : ℝ) ^ 7) :=
                div_le_div_of_nonneg_right (by norm_num) (by positivity)
    | inr p =>
        let S := H.neighborFinset p.1.1 ∩ H.neighborFinset p.1.2
        have hS_card : S.card ≤ D :=
          le_trans (Finset.card_le_card Finset.inter_subset_left)
            (by rw [SimpleGraph.card_neighborFinset_eq_degree, hH_reg p.1.1])
        have hcert := hasUpwardCertificates_uncoloredCount (Q := Q) (q := q)
          H hm_pos L_H hL_H_card S hS_card
        have hexp64 := talagrand_exp_tail_le (c := (q : ℝ) + 1) (by omega) hq_2_100 hq8_le_D hD_lt_q1
          (by positivity) (le_refl _)
        have hexc_raw := unifProb_excColorMult_le (Q := Q) (q := q)
          hk_pos hm_pos hQ_pos hk_le_D L_H hL_H_card S hS_card
        have hexc_2 := le_trans (mul_le_mul_of_nonneg_left hexc_raw (by norm_num : (0 : ℝ) ≤ 2))
          (exc_factorial_tail_le hq_200 hq_γ hγ₀_ge2 (le_of_lt hγ_pos) hγ_hi hq8_le_D hD_lt_q1)
        have hexc_quarter : unifProb (excColorMult hm_pos L_H hL_H_card S q (Q := Q)) ≤ 1 / 4 := by
          have h1 : 2 / (64 * (D : ℝ) ^ 7) ≤ 2 / 64 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num)
              (by linarith [show (1 : ℝ) ≤ (D : ℝ) ^ 7 from le_trans hD_ge1_r hD7_ge_D])
          linarith
        have hslack : (D : ℝ) * (8 * Real.exp (-(t ^ 2 / (64 * ((q : ℝ) + 1) ^ 2 * ((2 * D : ℕ) : ℝ)))) +
            2 * unifProb (excColorMult hm_pos L_H hL_H_card S q (Q := Q))) ≤ t / 4 := by
          have hsum3 : 8 * Real.exp (-(t ^ 2 / (64 * ((q : ℝ) + 1) ^ 2 * ((2 * D : ℕ) : ℝ)))) +
              2 * unifProb (excColorMult hm_pos L_H hL_H_card S q (Q := Q)) ≤
              3 / (64 * (D : ℝ) ^ 7) := by
            have : 1 / (64 * (D : ℝ) ^ 7) + 2 / (64 * (D : ℝ) ^ 7) = 3 / (64 * (D : ℝ) ^ 7) := by ring
            linarith [hexp64, hexc_2]
          have h1 := mul_le_mul_of_nonneg_left hsum3 (by positivity : (0 : ℝ) ≤ (D : ℝ))
          have h2 : (D : ℝ) * (3 / (64 * (D : ℝ) ^ 7)) ≤ 3 / 64 := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
          linarith
        have hX_hi : ∀ ω : PrioritySpace (W × Fin m) k Q,
            uncoloredCount H hm_pos L_H hL_H_card S ω ≤ (D : ℝ) := fun ω =>
          Nat.cast_le.mpr (le_trans (Finset.card_le_card (Finset.filter_subset _ S)) hS_card)
        have htal := unifProb_abs_sub_expect_ge_le_of_upwardCertificates hs_pos
          (by positivity : (0 : ℝ) < (q : ℝ) + 1) ht_pos (fun _ => Nat.cast_nonneg _)
          hX_hi hcert hexc_quarter hslack
        have hexp16_le_64 :
            Real.exp (-(t ^ 2 / (16 * ((q : ℝ) + 1) ^ 2 * ((2 * D : ℕ) : ℝ)))) ≤
              Real.exp (-(t ^ 2 / (64 * ((q : ℝ) + 1) ^ 2 * ((2 * D : ℕ) : ℝ)))) := by
          apply Real.exp_le_exp.mpr
          have hden_nn : 0 ≤ ((q : ℝ) + 1) ^ 2 * ((2 * D : ℕ) : ℝ) := by positivity
          have : t ^ 2 / (64 * ((q : ℝ) + 1) ^ 2 * ((2 * D : ℕ) : ℝ)) ≤
              t ^ 2 / (16 * ((q : ℝ) + 1) ^ 2 * ((2 * D : ℕ) : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hden_nn])
          linarith
        dsimp only [BadEvent, p_lll]
        calc
          unifProb (fun ω => t ≤ |uncoloredCount H hm_pos L_H hL_H_card S ω -
              Finset.expect Finset.univ (uncoloredCount H hm_pos L_H hL_H_card S)|)
              ≤ 8 * Real.exp (-(t ^ 2 / (16 * ((q : ℝ) + 1) ^ 2 * ((2 * D : ℕ) : ℝ)))) +
                  2 * unifProb (excColorMult hm_pos L_H hL_H_card S q) := htal
          _ ≤ 8 * Real.exp (-(t ^ 2 / (64 * ((q : ℝ) + 1) ^ 2 * ((2 * D : ℕ) : ℝ)))) +
                  2 * unifProb (excColorMult hm_pos L_H hL_H_card S q) := by
                linarith only [hexp16_le_64]
          _ ≤ 1 / (64 * (D : ℝ) ^ 7) + 2 / (64 * (D : ℝ) ^ 7) :=
                add_le_add hexp64 hexc_2
          _ = 3 / (64 * (D : ℝ) ^ 7) := by ring
  -- Dependency degree `≤ 8 * D ^ 6`:
  let d_lll : ℕ := 8 * D ^ 6
  have hdeg_lll : ∀ a : BadIdx,
      ((Finset.univ : Finset BadIdx).filter
        (fun b => b ≠ a ∧ ¬ Disjoint (supp a) (supp b))).card ≤ d_lll := by
    intro a
    let reachCenters : Finset W := (ball₂ H (center a)).biUnion (ball₂ H)
    have hreach_card : reachCenters.card ≤ 4 * D ^ 4 := by
      calc
        reachCenters.card ≤ ∑ z ∈ ball₂ H (center a), (ball₂ H z).card := Finset.card_biUnion_le
        _ ≤ ∑ _z ∈ ball₂ H (center a), (2 * D ^ 2) :=
              Finset.sum_le_sum fun z _ => card_ball₂_le H (by omega) hH_reg z
        _ = (ball₂ H (center a)).card * (2 * D ^ 2) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (2 * D ^ 2) * (2 * D ^ 2) :=
              Nat.mul_le_mul_right _ (card_ball₂_le H (by omega) hH_reg (center a))
        _ = 4 * D ^ 4 := by ring
    -- Every `b` with `¬ Disjoint (supp a) (supp b)` has `center b ∈ reachCenters`:
    have hcenter_mem : ∀ b : BadIdx, ¬ Disjoint (supp a) (supp b) → center b ∈ reachCenters := by
      intro b hnd
      rw [Finset.not_disjoint_iff] at hnd
      rcases hnd with ⟨x, hxa, hxb⟩
      have hza : x.1 ∈ ball₂ H (center a) := (Finset.mem_product.mp hxa).1
      have hzb : x.1 ∈ ball₂ H (center b) := (Finset.mem_product.mp hxb).1
      exact Finset.mem_biUnion.mpr ⟨x.1, hza, (mem_ball₂_comm H (center b) x.1).mp hzb⟩
    -- Bound fiber `{b : BadIdx | center b = u'}` by `2 * D ^ 2` for each `u' : W`:
    have hfiber_le : ∀ u' : W,
        ((Finset.univ : Finset BadIdx).filter (fun b => center b = u')).card ≤ 2 * D ^ 2 := by
      intro u'
      let s_inl : Finset BadIdx := {Sum.inl u'}
      let N2_u' : Finset W := (H.neighborFinset u').biUnion (fun w => H.neighborFinset w)
      -- Map `(Finset.univ.filter (fun p : Pairs₂ => p.1.1 = u'))` injectively into `N2_u'`:
      let s_inr : Finset BadIdx :=
        ((Finset.univ : Finset Pairs₂).filter (fun p => p.1.1 = u')).image Sum.inr
      have hsub_fib : (Finset.univ : Finset BadIdx).filter (fun b => center b = u') ⊆
          s_inl ∪ s_inr := by
        intro b hb
        have hc : center b = u' := (Finset.mem_filter.mp hb).2
        cases b with
        | inl w =>
            dsimp only [center] at hc; subst hc
            exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
        | inr p =>
            dsimp only [center] at hc
            exact Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hc⟩, rfl⟩)
      have hs_inr_card : s_inr.card ≤ D ^ 2 := by
        rw [Finset.card_image_of_injective _ Sum.inr_injective]
        have hinj_v : ((Finset.univ : Finset Pairs₂).filter (fun p => p.1.1 = u')).card ≤
            N2_u'.card := by
          refine Finset.card_le_card_of_injOn (fun p => p.1.2) ?_ ?_
          · intro p hp
            have h1 : p.1.1 = u' := (Finset.mem_filter.mp hp).2
            rcases p.2 with ⟨z, hz⟩
            rcases Finset.mem_inter.mp hz with ⟨hz1, hz2⟩
            rw [h1] at hz1
            exact Finset.mem_biUnion.mpr ⟨z, hz1, (H.mem_neighborFinset z p.1.2).mpr
              (H.adj_symm ((H.mem_neighborFinset p.1.2 z).mp hz2))⟩
          · intro p₁ hp₁ p₂ hp₂ hv_eq
            have h1 : p₁.1.1 = u' := (Finset.mem_filter.mp hp₁).2
            have h2 : p₂.1.1 = u' := (Finset.mem_filter.mp hp₂).2
            exact Subtype.ext (Prod.ext (h1.trans h2.symm) hv_eq)
        have hN2_card : N2_u'.card ≤ D ^ 2 := by
          calc
            N2_u'.card ≤ ∑ z ∈ H.neighborFinset u', (H.neighborFinset z).card :=
              Finset.card_biUnion_le
            _ = ∑ _z ∈ H.neighborFinset u', D := Finset.sum_congr rfl fun z _ => by
                  rw [SimpleGraph.card_neighborFinset_eq_degree, hH_reg z]
            _ = D ^ 2 := by
                  rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, hH_reg u',
                    smul_eq_mul, sq]
        exact le_trans hinj_v hN2_card
      calc
        ((Finset.univ : Finset BadIdx).filter (fun b => center b = u')).card
            ≤ (s_inl ∪ s_inr).card := Finset.card_le_card hsub_fib
        _ ≤ s_inl.card + s_inr.card := Finset.card_union_le _ _
        _ ≤ 1 + D ^ 2 := by simp [s_inl, hs_inr_card]
        _ ≤ 2 * D ^ 2 := by nlinarith
    have hsub_all : (Finset.univ : Finset BadIdx).filter
        (fun b => b ≠ a ∧ ¬ Disjoint (supp a) (supp b)) ⊆
        reachCenters.biUnion (fun u' =>
          (Finset.univ : Finset BadIdx).filter (fun b => center b = u')) := by
      intro b hb
      rcases (Finset.mem_filter.mp hb).2 with ⟨_, hnd⟩
      exact Finset.mem_biUnion.mpr ⟨center b, hcenter_mem b hnd,
        Finset.mem_filter.mpr ⟨Finset.mem_univ b, rfl⟩⟩
    calc
      ((Finset.univ : Finset BadIdx).filter
          (fun b => b ≠ a ∧ ¬ Disjoint (supp a) (supp b))).card
          ≤ (reachCenters.biUnion (fun u' =>
              (Finset.univ : Finset BadIdx).filter (fun b => center b = u'))).card :=
            Finset.card_le_card hsub_all
      _ ≤ ∑ u' ∈ reachCenters,
            ((Finset.univ : Finset BadIdx).filter (fun b => center b = u')).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _u' ∈ reachCenters, (2 * D ^ 2) := Finset.sum_le_sum fun u' _ => hfiber_le u'
      _ = reachCenters.card * (2 * D ^ 2) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (4 * D ^ 4) * (2 * D ^ 2) := Nat.mul_le_mul_right _ hreach_card
      _ = d_lll := by dsimp [d_lll]; ring
  have hp_lt1 : p_lll < 1 := by
    dsimp only [p_lll]
    rw [div_lt_one (by positivity)]
    have : (1 : ℝ) ≤ (D : ℝ) ^ 7 := one_le_pow₀ (Nat.one_le_cast.mpr hD_pos)
    linarith
  have hlll_cond : 4 * p_lll * (d_lll : ℝ) ≤ 1 := by
    dsimp only [p_lll, d_lll]
    push_cast
    have hD16 : (16 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_ge16
    have hsimp : 4 * (3 / (64 * (D : ℝ) ^ 7)) * (8 * (D : ℝ) ^ 6) = 3 / (2 * (D : ℝ)) := by
      field_simp [show (D : ℝ) ≠ 0 by positivity]
      ring
    rw [hsimp, div_le_one (by positivity)]
    linarith
  rcases exists_avoiding_of_symmetric_lll BadEvent supp p_lll d_lll hsupp hp_prob hdeg_lll
    hp_lt1 hlll_cond with ⟨ω₀, hω₀⟩
  -- Step 5: Pull back `ω₀` along `emb : V → W` (`v ↦ (false, 0, v)`):
  let U : Finset V :=
    (Finset.univ : Finset V).filter (fun v =>
      ¬ isRetained H hm_pos L_H hL_H_card ω₀ (emb v, ⟨0, hm_pos⟩))
  let c : V → ℕ := fun v => (tentColor hm_pos L_H hL_H_card ω₀ (emb v, ⟨0, hm_pos⟩)).1
  refine ⟨U, c, ?_, ?_, ?_, ?_, ?_⟩
  · -- `c v ∈ L v`:
    intro v _
    have hmem := tentColor_mem_blockList hm_pos L_H hL_H_card ω₀ (emb v, ⟨0, hm_pos⟩)
    rw [blockList_zero] at hmem
    dsimp only [L_H, emb] at hmem
    rcases Finset.mem_image.mp hmem with ⟨p, _, hp⟩
    have hval : (toFinMK p.1 p.2).1 = c v := congrArg Fin.val hp
    dsimp only [toFinMK] at hval
    rw [← hval]; exact p.2
  · -- Properness of `c` on `V \ U`:
    intro u v hu hv hadj
    have hret_u : isRetained H hm_pos L_H hL_H_card ω₀ (emb u, ⟨0, hm_pos⟩) := by
      by_contra hnu; exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hnu⟩)
    have hret_v : isRetained H hm_pos L_H hL_H_card ω₀ (emb v, ⟨0, hm_pos⟩) := by
      by_contra hnv; exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hnv⟩)
    have hne_fin := isRetained_proper H hm_pos L_H hL_H_card ω₀ hret_u hret_v
      ((hemb_adj u v).mpr hadj)
    intro heq_val
    exact hne_fin (Fin.ext heq_val)
  · -- Surviving colors in `L v \ ((G.neighborFinset v \ U).image c)`:
    intro v
    have hgood_v := lt_of_not_ge (hω₀ (Sum.inl (emb v)))
    rw [ht_nat_eq]
    have hsurv_lo :
        (k : ℝ) - (1 - prioSaving σ + ι₀) * (1 - μ) * (D : ℝ) - t ≤
          survivingCount H hm_pos L_H hL_H_card (emb v) ω₀ := by
      have habs := (abs_sub_le_iff.mp (le_of_lt hgood_v)).2
      linarith [hexp_surv_lo (emb v)]
    suffices hcard_ge :
        ((L_H (emb v)) \ deletedColors H hm_pos L_H hL_H_card ω₀ (emb v)).card ≤
          ((L v) \ ((G.neighborFinset v \ U).image c)).card by
      exact le_trans hsurv_lo (Nat.cast_le.mpr hcard_ge)
    refine Finset.card_le_card_of_injOn Fin.val ?_ (fun _ _ _ _ h => Fin.ext h)
    intro a ha
    rcases Finset.mem_sdiff.mp ha with ⟨ha_LH, ha_ndel⟩
    dsimp only [L_H, emb] at ha_LH
    rcases Finset.mem_image.mp ha_LH with ⟨p, _, hp_eq⟩
    have ha_Lv : a.1 ∈ L v := by
      have : p.1 = a.1 := congrArg Fin.val hp_eq
      rw [← this]; exact p.2
    refine Finset.mem_sdiff.mpr ⟨ha_Lv, ?_⟩
    intro hmem_used
    rcases Finset.mem_image.mp hmem_used with ⟨u, hu_sdiff, hcu⟩
    rcases Finset.mem_sdiff.mp hu_sdiff with ⟨huN, hu_notU⟩
    have hret_u : isRetained H hm_pos L_H hL_H_card ω₀ (emb u, ⟨0, hm_pos⟩) := by
      by_contra hnu; exact hu_notU (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hnu⟩)
    have hadj_H : H.Adj (emb v) (emb u) :=
      (hemb_adj v u).mpr ((G.mem_neighborFinset v u).mp huN)
    have hcol_u : tentColor hm_pos L_H hL_H_card ω₀ (emb u, ⟨0, hm_pos⟩) = a := Fin.ext hcu
    apply ha_ndel
    exact Finset.mem_filter.mpr
      ⟨hp_eq ▸ Finset.mem_image.mpr ⟨p, Finset.mem_attach _ p, rfl⟩,
       emb u, (H.mem_neighborFinset (emb v) (emb u)).mpr hadj_H, hret_u, hcol_u⟩
  · -- Single-neighborhood uncolored count `|N_G(u) ∩ U| ≤ μ * D + (q^6 + 9 * γ₀)`:
    intro u
    -- Note `(H.neighborFinset (emb u) ∩ H.neighborFinset (emb u)) = H.neighborFinset (emb u)` is nonempty since `D > 0`:
    have hNu_card : (H.neighborFinset (emb u)).card = D := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hH_reg (emb u)]
    have hNu_ne : (H.neighborFinset (emb u) ∩ H.neighborFinset (emb u)).Nonempty := by
      rw [Finset.inter_self]; exact Finset.card_pos.mp (by omega)
    let p_uu : Pairs₂ := ⟨(emb u, emb u), hNu_ne⟩
    have hgood_uu := lt_of_not_ge (hω₀ (Sum.inr p_uu))
    have habs := (abs_sub_le_iff.mp (le_of_lt hgood_uu)).1
    have hexp_hi := hexp_uncol_hi (H.neighborFinset (emb u)) (le_of_eq hNu_card)
    have hself_inter : H.neighborFinset (emb u) ∩ H.neighborFinset (emb u) =
        H.neighborFinset (emb u) := Finset.inter_self _
    dsimp only [BadEvent, p_uu] at hgood_uu habs
    rw [hself_inter] at habs
    have hNu_real : ((H.neighborFinset (emb u)).card : ℝ) = (D : ℝ) := by exact_mod_cast hNu_card
    rw [hNu_real] at hexp_hi
    have hsub_card : (G.neighborFinset u ∩ U).card ≤
        ((H.neighborFinset (emb u)).filter (fun w =>
          ¬ isRetained H hm_pos L_H hL_H_card ω₀ (w, ⟨0, hm_pos⟩))).card := by
      refine Finset.card_le_card_of_injOn emb ?_ (fun _ _ _ _ h => hemb_inj h)
      intro w hw
      rcases Finset.mem_inter.mp hw with ⟨hwN, hwU⟩
      have hnw : ¬ isRetained H hm_pos L_H hL_H_card ω₀ (emb w, ⟨0, hm_pos⟩) :=
        (Finset.mem_filter.mp hwU).2
      exact Finset.mem_filter.mpr
        ⟨(H.mem_neighborFinset (emb u) (emb w)).mpr
          ((hemb_adj u w).mpr ((G.mem_neighborFinset u w).mp hwN)), hnw⟩
    have hsub_real : (((G.neighborFinset u ∩ U).card : ℕ) : ℝ) ≤
        uncoloredCount H hm_pos L_H hL_H_card (H.neighborFinset (emb u)) ω₀ :=
      Nat.cast_le.mpr hsub_card
    rw [ht_nat_eq]; linarith
  · -- Common-neighborhood uncolored count for `u ≠ v`:
    intro u v huv
    -- When `u ≠ v`, `H.neighborFinset (emb u) ∩ H.neighborFinset (emb v) = (G.neighborFinset u ∩ G.neighborFinset v).image emb`:
    have hinter_eq : H.neighborFinset (emb u) ∩ H.neighborFinset (emb v) =
        (G.neighborFinset u ∩ G.neighborFinset v).image emb := by
      ext ⟨by_, jy, wy⟩
      cases by_ with
      | false =>
          simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_image,
            H, regSuperGraph_adj, regSuperAdj, emb]
          constructor
          · rintro ⟨h1, h2⟩
            rcases h1 with ⟨_, hj1, hadj1⟩ | ⟨_, hbad, _, _⟩ | ⟨hbad, _, _, _⟩
            · rcases h2 with ⟨_, _, hadj2⟩ | ⟨_, hbad2, _, _⟩ | ⟨hbad2, _, _, _⟩
              · exact ⟨wy, ⟨hadj1, hadj2⟩, by rw [← hj1]⟩
              · cases hbad2
              · cases hbad2
            · cases hbad
            · cases hbad
          · rintro ⟨w, ⟨hadj1, hadj2⟩, htuple⟩
            injection htuple with _ hrest
            injection hrest with hj_eq hw_eq
            subst hj_eq hw_eq
            exact ⟨Or.inl ⟨ trivial, rfl, hadj1⟩, Or.inl ⟨trivial, rfl, hadj2⟩⟩
      | true =>
          simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_image,
            H, regSuperGraph_adj, regSuperAdj, emb]
          constructor
          · rintro ⟨h1, h2⟩
            rcases h1 with ⟨hbad, _, _⟩ | ⟨_, _, huw, _⟩ | ⟨hbad, _, _, _⟩
            · cases hbad
            · rcases h2 with ⟨hbad2, _, _⟩ | ⟨_, _, hvw, _⟩ | ⟨hbad2, _, _, _⟩
              · cases hbad2
              · exact False.elim (huv (huw.trans hvw.symm))
              · cases hbad2
            · cases hbad
          · rintro ⟨_, _, htuple⟩; cases htuple
    by_cases hne_inter : (G.neighborFinset u ∩ G.neighborFinset v).Nonempty
    · have hH_ne : (H.neighborFinset (emb u) ∩ H.neighborFinset (emb v)).Nonempty := by
        rw [hinter_eq]; exact hne_inter.image emb
      let p_uv : Pairs₂ := ⟨(emb u, emb v), hH_ne⟩
      have hgood_uv := lt_of_not_ge (hω₀ (Sum.inr p_uv))
      have habs := (abs_sub_le_iff.mp (le_of_lt hgood_uv)).1
      let S_uv := H.neighborFinset (emb u) ∩ H.neighborFinset (emb v)
      have hS_uv_card : S_uv.card = (G.neighborFinset u ∩ G.neighborFinset v).card := by
        dsimp only [S_uv]; rw [hinter_eq, Finset.card_image_of_injective _ hemb_inj]
      have hS_uv_le_D : S_uv.card ≤ D :=
        le_trans (Finset.card_le_card Finset.inter_subset_left)
          (by rw [SimpleGraph.card_neighborFinset_eq_degree, hH_reg (emb u)])
      have hexp_hi := hexp_uncol_hi S_uv hS_uv_le_D
      rw [hS_uv_card] at hexp_hi
      have hU_card : (G.neighborFinset u ∩ G.neighborFinset v ∩ U).card ≤
          (S_uv.filter (fun w =>
            ¬ isRetained H hm_pos L_H hL_H_card ω₀ (w, ⟨0, hm_pos⟩))).card := by
        refine Finset.card_le_card_of_injOn emb ?_ (fun _ _ _ _ h => hemb_inj h)
        intro w hw
        rcases Finset.mem_inter.mp hw with ⟨hwuv, hwU⟩
        have hmem_S : emb w ∈ S_uv := by
          dsimp only [S_uv]; rw [hinter_eq]; exact Finset.mem_image_of_mem emb hwuv
        exact Finset.mem_filter.mpr ⟨hmem_S, (Finset.mem_filter.mp hwU).2⟩
      have hU_real : (((G.neighborFinset u ∩ G.neighborFinset v ∩ U).card : ℕ) : ℝ) ≤
          uncoloredCount H hm_pos L_H hL_H_card S_uv ω₀ := Nat.cast_le.mpr hU_card
      dsimp only [BadEvent, p_uv] at habs
      rw [ht_nat_eq]; linarith
    · have hemp : G.neighborFinset u ∩ G.neighborFinset v = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hne_inter
      rw [hemp, Finset.empty_inter, Finset.card_empty]
      push_cast; rw [mul_zero, zero_add]
      positivity

end SingleNibbleLLL

/-! ## Multi-Stage Color-Reservoir Iterated Nibble and Main Coloring Theorem -/

section MultiStepNibble

private lemma sub_le_add_of_sub_sub_le {a b c x : ℝ} (h : a - b - c ≤ x) :
    a - x ≤ b + c := by linarith

private lemma one_sub_mul_le_drop_add {μ D D' δ : ℝ} (h : D' ≤ μ * D + δ) :
    (1 - μ) * D ≤ (D - D') + δ := by linarith

private lemma coef_le_alpha_of_lip {p p_cur ι₁ α : ℝ}
    (hlip : p - p_cur ≤ ι₁ / 4) (hι : 0 < ι₁) (hα : α = 1 - p + (5 / 12) * ι₁) :
    1 - p_cur + ι₁ / 12 ≤ α := by linarith

private lemma nibble_budget_step_le
    {K_end K K' k k' k'' α D D' fuel fuel1 step_err rem err_lhs : ℝ}
    (hK' : K' - K = k'' - k')
    (hsub : (K_end - K') + k'' ≤ α * D' + fuel * step_err + rem)
    (hk : k - k' ≤ α * (D - D') + err_lhs)
    (herr : err_lhs ≤ step_err)
    (hfuel : fuel1 = fuel + 1) :
    (K_end - K) + k ≤ α * D + fuel1 * step_err + rem := by
  subst hfuel
  linarith

private lemma nibble_final_budget_le
    {K_end k₀ α Δ n_max step_err D_stop p ι₁ ι : ℝ}
    (htot : (K_end - k₀) + k₀ ≤ α * Δ + n_max * step_err + (2 * D_stop + 4))
    (hα : α = 1 - p + (5 / 12) * ι₁)
    (herr : n_max * step_err = (ι₁ / 8) * Δ)
    (hstop : D_stop ≤ (ι₁ / 12) * Δ)
    (h4 : 4 ≤ (7 / 24) * ι₁ * Δ)
    (hι : ι₁ ≤ ι) (hΔ : 0 ≤ Δ) :
    K_end ≤ (1 - p + ι) * Δ := by
  subst hα
  have hsum : (1 - p + (5 / 12) * ι₁) * Δ + (ι₁ / 8) * Δ +
      2 * ((ι₁ / 12) * Δ) + (7 / 24) * ι₁ * Δ = (1 - p + ι₁) * Δ := by ring
  have h1 : K_end ≤ (1 - p + ι₁) * Δ := by linarith
  have h2 : (1 - p + ι₁) * Δ ≤ (1 - p + ι) * Δ :=
    mul_le_mul_of_nonneg_right (by linarith) hΔ
  exact le_trans h1 h2

private lemma nibble_err_step_le
    {α δ ι₁ γ₀ : ℝ} {q n_max D Δ_orig : ℕ}
    (hγ₀ : 2 ≤ γ₀) (hι₁ : 0 < ι₁) (hn_max : 0 < n_max)
    (hq64 : 64 ≤ q) (hα : α ≤ 2) (hδ1 : 1 ≤ δ) (hδ_2q6 : δ ≤ 2 * (q : ℝ) ^ 6)
    (hq_nmax : 32 * γ₀ * (n_max : ℝ) / ι₁ ≤ (q : ℝ))
    (hq8_D : (q : ℝ) ^ 8 ≤ (D : ℝ)) (hD_orig : D ≤ Δ_orig) :
    α * δ + ((q ^ 6 : ℕ) : ℝ) ≤ (ι₁ / (8 * (n_max : ℝ))) * (Δ_orig : ℝ) := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) :=
    Nat.one_le_cast.mpr (le_trans (by norm_num : 1 ≤ 64) hq64)
  have hq_nn : (0 : ℝ) ≤ (q : ℝ) := le_trans zero_le_one hq1
  have hq6_nn : (0 : ℝ) ≤ (q : ℝ) ^ 6 := pow_nonneg hq_nn 6
  have hδ_nn : 0 ≤ δ := le_trans zero_le_one hδ1
  have h5q6 : α * δ + ((q ^ 6 : ℕ) : ℝ) ≤ 5 * (q : ℝ) ^ 6 := by
    have hαδ : α * δ ≤ 2 * (2 * (q : ℝ) ^ 6) :=
      mul_le_mul hα hδ_2q6 hδ_nn zero_le_two
    have hq6_cast : ((q ^ 6 : ℕ) : ℝ) = (q : ℝ) ^ 6 := Nat.cast_pow q 6
    linarith
  have h40_nmax : 40 * (n_max : ℝ) / ι₁ ≤ (q : ℝ) ^ 2 := by
    have h40_le : 40 * (n_max : ℝ) / ι₁ ≤ 32 * γ₀ * (n_max : ℝ) / ι₁ := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hι₁)
      exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    have hqq2 : (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
    linarith
  have hcoef_nn : 0 ≤ ι₁ / (8 * (n_max : ℝ)) := by positivity
  have h5_q8 : 5 * (q : ℝ) ^ 6 ≤ (ι₁ / (8 * (n_max : ℝ))) * (q : ℝ) ^ 8 := by
    have hm := mul_le_mul_of_nonneg_right h40_nmax (mul_nonneg hcoef_nn hq6_nn)
    have hn_ne : (n_max : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn_max)
    have hsimp : (40 * (n_max : ℝ) / ι₁) * ((ι₁ / (8 * (n_max : ℝ))) * (q : ℝ) ^ 6) =
        5 * (q : ℝ) ^ 6 := by
      field_simp [ne_of_gt hι₁, hn_ne]; ring
    have hrhs : (q : ℝ) ^ 2 * ((ι₁ / (8 * (n_max : ℝ))) * (q : ℝ) ^ 6) =
        (ι₁ / (8 * (n_max : ℝ))) * (q : ℝ) ^ 8 := by ring
    linarith
  have hq8_orig : (q : ℝ) ^ 8 ≤ (Δ_orig : ℝ) :=
    le_trans hq8_D (Nat.cast_le.mpr hD_orig)
  exact le_trans h5q6 (le_trans h5_q8 (mul_le_mul_of_nonneg_left hq8_orig hcoef_nn))

private lemma nibble_trim_le_pad
    {D D' q : ℕ} {γ₀ γ_target μ δ p_cur ι₁ : ℝ}
    (hγ₀ : 2 ≤ γ₀) (hγt : 3 ≤ γ_target) (hι₁ : 0 < ι₁)
    (hp : p_cur ≤ 1 / 2) (hμ1 : μ ≤ 1) (hμ_hi : μ ≤ 1 - 1 / (4 * γ₀))
    (hδ1 : 1 ≤ δ) (hD'_gt : μ * (D : ℝ) + δ - 1 < (D' : ℝ))
    (hq64 : 64 ≤ q) (h18γ : 18 * γ₀ ≤ (q : ℝ)) (hq8_D : (q : ℝ) ^ 8 ≤ (D : ℝ)) :
    Nat.ceil (max 0
      ((Nat.ceil ((D : ℝ) / γ_target) : ℝ) - (1 - p_cur + ι₁ / 12) * (1 - μ) * (D : ℝ) -
        ((q ^ 6 : ℕ) : ℝ))) ≤
      Nat.ceil ((D' : ℝ) / γ_target) := by
  have hγt_pos : 0 < γ_target := by linarith
  set k : ℕ := Nat.ceil ((D : ℝ) / γ_target)
  set k'' : ℕ := Nat.ceil ((D' : ℝ) / γ_target)
  set k'_real : ℝ := (k : ℝ) - (1 - p_cur + ι₁ / 12) * (1 - μ) * (D : ℝ) - ((q ^ 6 : ℕ) : ℝ)
  rcases le_or_gt k'_real 0 with hneg | hpos
  · rw [max_eq_left hneg, Nat.ceil_zero]; exact Nat.zero_le _
  · apply Nat.ceil_le.mpr
    rw [max_eq_right (le_of_lt hpos)]
    have hk_hi : (k : ℝ) < (D : ℝ) / γ_target + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg D) (le_of_lt hγt_pos))
    have hk''_lo : (D' : ℝ) / γ_target ≤ (k'' : ℝ) := Nat.le_ceil _
    have hD'_lo : μ * (D : ℝ) ≤ (D' : ℝ) := by linarith
    have hsub_DD' : (D : ℝ) - (D' : ℝ) ≤ (1 - μ) * (D : ℝ) := by linarith
    have hdiff_k : (k : ℝ) - (k'' : ℝ) ≤ ((1 - μ) * (D : ℝ)) / γ_target + 1 := by
      have hdiv : ((D : ℝ) - (D' : ℝ)) / γ_target ≤ ((1 - μ) * (D : ℝ)) / γ_target :=
        div_le_div_of_nonneg_right hsub_DD' (le_of_lt hγt_pos)
      have hsplit : (D : ℝ) / γ_target - (D' : ℝ) / γ_target =
          ((D : ℝ) - (D' : ℝ)) / γ_target := (sub_div _ _ _).symm
      linarith
    have h1mμ_lo : (D : ℝ) / (4 * γ₀) ≤ (1 - μ) * (D : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right (show 1 / (4 * γ₀) ≤ 1 - μ by linarith) (Nat.cast_nonneg D)
      have hid : (1 / (4 * γ₀)) * (D : ℝ) = (D : ℝ) / (4 * γ₀) := by ring
      linarith
    have hcoef_gap : 1 / γ_target ≤ (1 - p_cur + ι₁ / 12) - 1 / 6 := by
      have h1 : 1 / γ_target ≤ 1 / 3 :=
        div_le_div_of_nonneg_left zero_le_one (by norm_num) hγt
      linarith
    have hgap_D : (1 : ℝ) ≤ (1 / 6 : ℝ) * ((1 - μ) * (D : ℝ)) := by
      have hq64_r : (64 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq64
      have hq2_lo : 64 * (18 * γ₀) ≤ (q : ℝ) ^ 2 := by nlinarith
      have hq8_lo : (q : ℝ) ^ 2 ≤ (q : ℝ) ^ 8 :=
        pow_le_pow_right₀ (by linarith) (by norm_num)
      have h24γ_D : 24 * γ₀ ≤ (D : ℝ) := by linarith
      have h6 : (6 : ℝ) ≤ (D : ℝ) / (4 * γ₀) := by
        rw [le_div_iff₀ (by linarith)]; linarith
      have h6' : (6 : ℝ) ≤ (1 - μ) * (D : ℝ) := le_trans h6 h1mμ_lo
      linarith
    have hq6_nn : (0 : ℝ) ≤ ((q ^ 6 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hm_gap : ((1 - μ) * (D : ℝ)) / γ_target ≤
        ((1 - p_cur + ι₁ / 12) - 1 / 6) * ((1 - μ) * (D : ℝ)) := by
      have := mul_le_mul_of_nonneg_right hcoef_gap
        (mul_nonneg (sub_nonneg.mpr hμ1) (Nat.cast_nonneg D))
      have hid : (1 / γ_target) * ((1 - μ) * (D : ℝ)) = ((1 - μ) * (D : ℝ)) / γ_target :=
        one_div_mul_eq_div _ _
      linarith
    have hexp_gap : ((1 - p_cur + ι₁ / 12) - 1 / 6) * ((1 - μ) * (D : ℝ)) =
        (1 - p_cur + ι₁ / 12) * (1 - μ) * (D : ℝ) - (1 / 6 : ℝ) * ((1 - μ) * (D : ℝ)) := by ring
    dsimp only [k'_real]
    linarith

private lemma rho_pow_nmax_lt {γ₀ ι₁ : ℝ} (hγ₀ : 2 ≤ γ₀) (hι₁ : 0 < ι₁) :
    (1 - 1 / (8 * γ₀)) ^ (Nat.ceil (8 * γ₀ * (24 / ι₁)) + 1) < ι₁ / 24 := by
  let ρ : ℝ := 1 - 1 / (8 * γ₀)
  let n_max : ℕ := Nat.ceil (8 * γ₀ * (24 / ι₁)) + 1
  have hρ_nn : 0 ≤ ρ := by
    dsimp [ρ]
    have : 1 / (8 * γ₀) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith
  have hexp1 : ρ ≤ Real.exp (-(1 / (8 * γ₀))) := by
    dsimp [ρ]
    have := Real.add_one_le_exp (-(1 / (8 * γ₀)))
    linarith
  have hpow_exp : ρ ^ n_max ≤ Real.exp (-((n_max : ℝ) / (8 * γ₀))) := by
    calc ρ ^ n_max ≤ (Real.exp (-(1 / (8 * γ₀)))) ^ n_max :=
          pow_le_pow_left₀ hρ_nn hexp1 n_max
      _ = Real.exp (-((n_max : ℝ) / (8 * γ₀))) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  have harg_gt : 24 / ι₁ < (n_max : ℝ) / (8 * γ₀) := by
    rw [lt_div_iff₀ (by positivity)]
    have h1 : 8 * γ₀ * (24 / ι₁) ≤ (Nat.ceil (8 * γ₀ * (24 / ι₁)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (8 * γ₀ * (24 / ι₁)) : ℝ) < (n_max : ℝ) := by
      dsimp [n_max]; push_cast; linarith
    linarith [show (24 / ι₁) * (8 * γ₀) = 8 * γ₀ * (24 / ι₁) by ring]
  have hexp2 : Real.exp (-((n_max : ℝ) / (8 * γ₀))) ≤ Real.exp (-(24 / ι₁)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hexp3 : Real.exp (-(24 / ι₁)) < ι₁ / 24 := by
    have hlo : 24 / ι₁ < Real.exp (24 / ι₁) := by
      have := Real.add_one_le_exp (24 / ι₁); linarith
    rw [Real.exp_neg]
    have hinv := inv_strictAnti₀ (by positivity : (0 : ℝ) < 24 / ι₁) hlo
    rwa [inv_div] at hinv
  exact lt_of_le_of_lt (le_trans hpow_exp hexp2) hexp3

private lemma mu_delta_contraction_bounds
    {γ₀ γ ι'' : ℝ} {D q : ℕ}
    (hγ₀ : 2 ≤ γ₀) (hγ_lo : γ₀ ≤ γ) (hγ_hi : γ ≤ 2 * γ₀)
    (hι'' : 0 < ι'') (hq64 : 64 ≤ q)
    (hq_ι'' : 64 / ι'' ≤ (q : ℝ)) (h18γ : 18 * γ₀ ≤ (q : ℝ))
    (hq8_D : (q : ℝ) ^ 8 ≤ (D : ℝ)) :
    let μ := 1 - (1 - Real.exp (-γ)) / γ
    let δ := ((q ^ 6 : ℕ) : ℝ) + 9 * γ₀
    1 ≤ δ ∧
    1 / 2 ≤ μ ∧
    μ ≤ 1 - 1 / (4 * γ₀) ∧
    μ ≤ 1 ∧
    δ ≤ 2 * (q : ℝ) ^ 6 ∧
    32 * δ ≤ ι'' * (D : ℝ) ∧
    δ ≤ (D : ℝ) / (8 * γ₀) := by
  dsimp only
  set μ : ℝ := 1 - (1 - Real.exp (-γ)) / γ
  set δ : ℝ := ((q ^ 6 : ℕ) : ℝ) + 9 * γ₀
  have hδ1 : 1 ≤ δ := by
    dsimp [δ]
    have : (0 : ℝ) ≤ ((q ^ 6 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hμ_lo : 1 / 2 ≤ μ := by
    dsimp [μ]
    have h1 : 1 - Real.exp (-γ) ≤ 1 := by linarith [Real.exp_pos (-γ)]
    have h2 : (1 - Real.exp (-γ)) / γ ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hμ_hi : μ ≤ 1 - 1 / (4 * γ₀) := by
    dsimp [μ]
    have hexp_γ : Real.exp (-γ) ≤ 1 / 2 := by
      have hlo : (2 : ℝ) ≤ Real.exp γ := by have := Real.add_one_le_exp γ; linarith
      rw [Real.exp_neg]
      exact (inv_le_iff_one_le_mul₀ (Real.exp_pos γ)).mpr (by linarith)
    have hdiv_lo : 1 / (4 * γ₀) ≤ (1 - Real.exp (-γ)) / γ := by
      calc 1 / (4 * γ₀) = (1 / 2) / (2 * γ₀) := by ring
        _ ≤ (1 - Real.exp (-γ)) / γ :=
            div_le_div₀ (by linarith) (by linarith) (by linarith) hγ_hi
    linarith
  have hμ1 : μ ≤ 1 := by linarith [show 0 < 1 / (4 * γ₀) by positivity]
  have hq1 : (1 : ℝ) ≤ (q : ℝ) :=
    Nat.one_le_cast.mpr (le_trans (by norm_num : 1 ≤ 64) hq64)
  have hqq2 : (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
  have h9γ_q6 : 9 * γ₀ ≤ ((q ^ 6 : ℕ) : ℝ) := by
    have h2 : (q : ℝ) ≤ ((q ^ 6 : ℕ) : ℝ) := by
      push_cast
      calc (q : ℝ) = (q : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (q : ℝ) ^ 6 := pow_le_pow_right₀ hq1 (by norm_num)
    linarith
  have hδ_2q6 : δ ≤ 2 * (q : ℝ) ^ 6 := by
    dsimp [δ]; push_cast at h9γ_q6 ⊢; linarith
  have h32δ : 32 * δ ≤ ι'' * (D : ℝ) := by
    have h64_le : 64 ≤ ι'' * (q : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hq_ι'' (le_of_lt hι'')
      rwa [mul_div_cancel₀ 64 (ne_of_gt hι'')] at hm
    have h64_q2 : 64 ≤ ι'' * (q : ℝ) ^ 2 :=
      le_trans h64_le (mul_le_mul_of_nonneg_left hqq2 (le_of_lt hι''))
    calc 32 * δ ≤ 64 * (q : ℝ) ^ 6 := by linarith
      _ ≤ (ι'' * (q : ℝ) ^ 2) * (q : ℝ) ^ 6 := mul_le_mul_of_nonneg_right h64_q2 (by positivity)
      _ = ι'' * (q : ℝ) ^ 8 := by ring
      _ ≤ ι'' * (D : ℝ) := mul_le_mul_of_nonneg_left hq8_D (le_of_lt hι'')
  have hδ_D8γ : δ ≤ (D : ℝ) / (8 * γ₀) := by
    rw [le_div_iff₀ (by positivity)]
    have h16γ_q2 : 16 * γ₀ ≤ (q : ℝ) ^ 2 := by linarith
    calc δ * (8 * γ₀) ≤ (2 * (q : ℝ) ^ 6) * (8 * γ₀) :=
          mul_le_mul_of_nonneg_right hδ_2q6 (by positivity)
      _ = (16 * γ₀) * (q : ℝ) ^ 6 := by ring
      _ ≤ (q : ℝ) ^ 2 * (q : ℝ) ^ 6 := mul_le_mul_of_nonneg_right h16γ_q2 (by positivity)
      _ = (q : ℝ) ^ 8 := by ring
      _ ≤ (D : ℝ) := hq8_D
  exact ⟨hδ1, hμ_lo, hμ_hi, hμ1, hδ_2q6, h32δ, hδ_D8γ⟩

/-- **Main Local-Sparsity Coloring Theorem with `prioSaving σ`** (improving Theorem 1.2 of Hurley,
de Joannis de Verclos, and Kang, `arXiv:2007.07874`, uniformly in `σ ∈ [0, 1]`):
for every `ι > 0`, there exists `Δ₀ : ℕ` (depending **only** on `ι`, independent of `σ`) such that
for every `0 ≤ σ ≤ 1` and every finite simple graph `G` with `Δ₀ ≤ G.maxDegree` and
`IsLocallySparse G σ`, `G` is `Nat.ceil ((1 - prioSaving σ + ι) * G.maxDegree)`-colorable. -/
theorem colorable_of_isLocallySparse_aux {ι : ℝ} (hι : 0 < ι) :
    ∃ Δ₀ : ℕ, 16 ≤ Δ₀ ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj] {σ : ℝ},
        Δ₀ ≤ G.maxDegree → 0 ≤ σ → σ ≤ 1 →
        IsLocallySparse G σ →
        G.Colorable (Nat.ceil ((1 - prioSaving σ + ι) * (G.maxDegree : ℝ))) := by
  -- Clamp `ι₁ := min ι (1 / 3)` so `0 < ι₁ ≤ 1 / 3`:
  let ι₁ : ℝ := min ι (1 / 3)
  have hι₁_pos : 0 < ι₁ := lt_min hι (by norm_num)
  have hι₁_le_ι : ι₁ ≤ ι := min_le_left _ _
  have hι₀_pos : 0 < ι₁ / 12 := by positivity
  rcases exists_nibble_step_of_isLocallySparseAt hι₀_pos with
    ⟨γ₀, D_nibble, hγ₀_ge2, hD_nibble_ge16, hnibble⟩
  let γ_target : ℝ := 3 * γ₀ / 2
  have hγ_target_ge3 : 3 ≤ γ_target := by dsimp [γ_target]; linarith
  have hγ_target_pos : 0 < γ_target := by linarith only [hγ_target_ge3]
  -- Contraction rate `ρ := 1 - 1 / (8 * γ₀)` and explicit iteration cap `n_max`:
  let ρ : ℝ := 1 - 1 / (8 * γ₀)
  have hρ_nn : 0 ≤ ρ := by
    dsimp [ρ]
    have : 1 / (8 * γ₀) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith
  let n_max : ℕ := Nat.ceil (8 * γ₀ * (24 / ι₁)) + 1
  have hn_max_pos : 0 < n_max := Nat.succ_pos _
  have hρ_nmax : ρ ^ n_max < ι₁ / 24 := rho_pow_nmax_lt hγ₀_ge2 hι₁_pos
  -- Per-step sparsity loss `ι'' := ι₁ / (4 * (n_max : ℝ))`:
  let ι'' : ℝ := ι₁ / (4 * (n_max : ℝ))
  have hι''_pos : 0 < ι'' := by dsimp [ι'']; positivity
  -- Threshold `D_min_loop` for every active step `D ≥ D_stop`:
  let q_loop_min : ℕ := Nat.ceil (max 64 (max (64 / ι'') (max (18 * γ₀) (32 * γ₀ * (n_max : ℝ) / ι₁))))
  let D_min_loop : ℕ := max D_nibble (max (Nat.ceil (16 * γ₀) + 16) (Nat.ceil ((q_loop_min : ℝ) ^ 8)))
  let Δ₀ : ℕ := max 16 (Nat.ceil (max (4 / ι₁) ((24 / ι₁) * ((D_min_loop : ℝ) + 2) + 240 / ι₁)))
  refine ⟨Δ₀, le_max_left _ _, ?_⟩
  intro V _ _ G _ σ hΔ_ge hσ0 hσ1 hG_sparse
  set Δ_orig : ℕ := G.maxDegree
  have hΔ_r_ge : max (4 / ι₁) ((24 / ι₁) * ((D_min_loop : ℝ) + 2) + 240 / ι₁) ≤ (Δ_orig : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast (le_trans (le_max_right _ _) hΔ_ge))
  have hΔ_ge_4_ι : 4 / ι₁ ≤ (Δ_orig : ℝ) := le_trans (le_max_left _ _) hΔ_r_ge
  have hΔ_ge_loop : (24 / ι₁) * ((D_min_loop : ℝ) + 2) + 240 / ι₁ ≤ (Δ_orig : ℝ) :=
    le_trans (le_max_right _ _) hΔ_r_ge
  have hΔ_orig_pos : 0 < (Δ_orig : ℝ) := lt_of_lt_of_le (by positivity) hΔ_ge_4_ι
  -- Small-`σ` regime `σ ≤ ι₁`: greedy `(Δ_orig + 1)`-coloring already suffices!
  rcases le_or_gt σ ι₁ with hσ_small | hσ_gt_ι₁
  · have hprio_le : prioSaving σ ≤ ι₁ / 2 :=
      le_trans (prioSaving_bounds hσ0 hσ1).2 (by linarith)
    have h1 : (Δ_orig : ℝ) + 1 ≤ (1 - prioSaving σ + ι₁) * (Δ_orig : ℝ) := by
      have : 2 ≤ (ι₁ / 2) * (Δ_orig : ℝ) := by
        have hm := mul_le_mul_of_nonneg_left hΔ_ge_4_ι (by positivity : (0 : ℝ) ≤ ι₁ / 2)
        have h4 : (ι₁ / 2) * (4 / ι₁) = 2 := by field_simp [ne_of_gt hι₁_pos]; ring
        linarith
      nlinarith
    have h2 : (1 - prioSaving σ + ι₁) * (Δ_orig : ℝ) ≤ (1 - prioSaving σ + ι) * (Δ_orig : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hΔ_orig_pos)
    have hceil_ge : Δ_orig + 1 ≤ Nat.ceil ((1 - prioSaving σ + ι) * (Δ_orig : ℝ)) := by
      have := Nat.le_ceil ((1 - prioSaving σ + ι) * (Δ_orig : ℝ))
      have hcast : ((Δ_orig + 1 : ℕ) : ℝ) ≤ (Nat.ceil ((1 - prioSaving σ + ι) * (Δ_orig : ℝ)) : ℝ) := by
        push_cast; linarith
      exact_mod_cast hcast
    exact (colorable_succ_of_degree_le G (fun v => G.degree_le_maxDegree v)).mono hceil_ge
  -- Main regime `ι₁ < σ ≤ 1`: multi-step priority nibble down to `D_stop`:
  let D_stop : ℕ := Nat.floor ((ι₁ / 12) * (Δ_orig : ℝ))
  have hD_stop_hi : (D_stop : ℝ) ≤ (ι₁ / 12) * (Δ_orig : ℝ) := Nat.floor_le (by positivity)
  have hD_stop_gt : (ι₁ / 24) * (Δ_orig : ℝ) < (D_stop : ℝ) := by
    have hfl := Nat.lt_floor_add_one ((ι₁ / 12) * (Δ_orig : ℝ))
    have h240_le : 240 ≤ ι₁ * (Δ_orig : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hΔ_ge_loop (le_of_lt hι₁_pos)
      have h240 : ι₁ * (240 / ι₁) = 240 := mul_div_cancel₀ 240 (ne_of_gt hι₁_pos)
      have hnn : 0 ≤ ι₁ * ((24 / ι₁) * ((D_min_loop : ℝ) + 2)) := by positivity
      linarith
    linarith
  have hD_min_le_stop : D_min_loop ≤ D_stop := by
    apply Nat.le_floor
    have hm := mul_le_mul_of_nonneg_left hΔ_ge_loop (by positivity : (0 : ℝ) ≤ ι₁ / 12)
    have hsimp : (ι₁ / 12) * ((24 / ι₁) * ((D_min_loop : ℝ) + 2) + 240 / ι₁) =
        2 * ((D_min_loop : ℝ) + 2) + 20 := by
      field_simp [ne_of_gt hι₁_pos]; ring
    linarith
  rcases (⟨1 - prioSaving σ + (5 / 12) * ι₁, rfl⟩ :
      ∃ x : ℝ, x = 1 - prioSaving σ + (5 / 12) * ι₁) with ⟨α_coef, hα_def⟩
  have hα_half : 1 / 2 ≤ α_coef := by
    rw [hα_def]
    have := (prioSaving_bounds hσ0 hσ1).2
    linarith
  have hα_nn : 0 ≤ α_coef := by linarith only [hα_half]
  have hα_le2 : α_coef ≤ 2 := by
    rw [hα_def]
    have := (prioSaving_bounds hσ0 hσ1).1
    linarith
  rcases (⟨(ι₁ / (8 * (n_max : ℝ))) * (Δ_orig : ℝ), rfl⟩ :
      ∃ x : ℝ, x = (ι₁ / (8 * (n_max : ℝ))) * (Δ_orig : ℝ)) with ⟨step_err, hstep_def⟩
  have hstep_err_nn : 0 ≤ step_err := by rw [hstep_def]; positivity
  -- Polymorphic recursive nibble loop over `fuel ≤ n_max`:
  have hloop :
      ∀ (fuel : ℕ), fuel ≤ n_max →
        ∀ {U_type : Type _} [Fintype U_type] [DecidableEq U_type]
          (Γ : SimpleGraph U_type) [DecidableRel Γ.Adj]
          (D K : ℕ) (σ_cur : ℝ) (L : U_type → Finset ℕ),
          D ≤ Δ_orig →
          (D : ℝ) ≤ ρ ^ (n_max - fuel) * (Δ_orig : ℝ) →
          σ - ((n_max - fuel : ℕ) : ℝ) * ι'' ≤ σ_cur →
          σ_cur ≤ σ →
          IsLocallySparseAt Γ D σ_cur →
          (∀ x : U_type, L x ⊆ Finset.range K) →
          (∀ x : U_type, (L x).card = Nat.ceil ((D : ℝ) / γ_target)) →
          Nat.ceil ((D : ℝ) / γ_target) ≤ K →
          ∃ (K_end : ℕ) (φ : U_type → ℕ),
            K ≤ K_end ∧
            (∀ x : U_type, φ x < K_end) ∧
            (∀ x y : U_type, Γ.Adj x y → φ x ≠ φ y) ∧
            (∀ x : U_type, φ x ∈ L x ∨ K ≤ φ x) ∧
            ((K_end : ℝ) - (K : ℝ)) + (Nat.ceil ((D : ℝ) / γ_target) : ℝ) ≤
              α_coef * (D : ℝ) + (fuel : ℝ) * step_err + (2 * (D_stop : ℝ) + 4) := by
    intro fuel
    induction fuel with
    | zero =>
        intro _ U_type _ _ Γ _ D K σ_cur L _ hD_ρ _ _ hΓ _ _ _
        -- At `fuel = 0`, `(D : ℝ) ≤ ρ ^ n_max * Δ_orig < (ι₁ / 24) * Δ_orig < D_stop`:
        have hD_lt_stop : (D : ℝ) < (D_stop : ℝ) := by
          rw [Nat.sub_zero] at hD_ρ
          have h1 : ρ ^ n_max * (Δ_orig : ℝ) < (ι₁ / 24) * (Δ_orig : ℝ) :=
            mul_lt_mul_of_pos_right hρ_nmax hΔ_orig_pos
          linarith
        rcases colorable_succ_of_degree_le Γ hΓ.1 with ⟨C_greedy⟩
        refine ⟨K + D + 1, fun x => K + (C_greedy x).1, Nat.le_add_right K (D + 1),
          fun x => by
            dsimp only
            have hlt : (C_greedy x).1 < D + 1 := (C_greedy x).2
            exact Nat.add_lt_add_left hlt K,
          fun x y hadj h => by
            dsimp only at h
            exact (C_greedy.valid hadj) (Fin.ext (Nat.add_left_cancel h)),
          fun _ => Or.inr (Nat.le_add_right K _), ?_⟩
        have hk_le : (Nat.ceil ((D : ℝ) / γ_target) : ℝ) ≤ (D : ℝ) + 1 := by
          have h1 : (D : ℝ) / γ_target ≤ (D : ℝ) :=
            div_le_self (Nat.cast_nonneg D) (by linarith)
          have hnn : 0 ≤ (D : ℝ) / γ_target := div_nonneg (Nat.cast_nonneg D) (by linarith)
          exact le_trans (le_of_lt (Nat.ceil_lt_add_one hnn)) (by linarith)
        have hαD_nn : 0 ≤ α_coef * (D : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg D)
        have hsub_K : (((K + D + 1 : ℕ) : ℝ) - (K : ℝ)) = (D : ℝ) + 1 := by push_cast; ring
        rw [hsub_K]
        push_cast
        linarith
    | succ fuel ih =>
        intro hfuel_le U_type _ _ Γ _ D K σ_cur L hD_le_orig hD_ρ hσ_lo hσ_hi hΓ hL_sub hL_card hk_le_K
        -- Case 1: `D < D_stop` -> finish immediately by greedy `(D + 1)`-coloring:
        rcases lt_or_ge D D_stop with hD_lt | hD_ge_stop
        · rcases colorable_succ_of_degree_le Γ hΓ.1 with ⟨C_greedy⟩
          refine ⟨K + D + 1, fun x => K + (C_greedy x).1, Nat.le_add_right K (D + 1),
            fun x => by
              dsimp only
              have hlt : (C_greedy x).1 < D + 1 := (C_greedy x).2
              exact Nat.add_lt_add_left hlt K,
            fun x y hadj h => by
              dsimp only at h
              exact (C_greedy.valid hadj) (Fin.ext (Nat.add_left_cancel h)),
            fun _ => Or.inr (Nat.le_add_right K _), ?_⟩
          have hD_lt_r : (D : ℝ) < (D_stop : ℝ) := Nat.cast_lt.mpr hD_lt
          have hk_le : (Nat.ceil ((D : ℝ) / γ_target) : ℝ) ≤ (D : ℝ) + 1 := by
            have h1 : (D : ℝ) / γ_target ≤ (D : ℝ) :=
              div_le_self (Nat.cast_nonneg D) (by linarith)
            have hnn : 0 ≤ (D : ℝ) / γ_target := div_nonneg (Nat.cast_nonneg D) (by linarith)
            exact le_trans (le_of_lt (Nat.ceil_lt_add_one hnn)) (by linarith)
          have hαD_nn : 0 ≤ α_coef * (D : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg D)
          have herr_nn : 0 ≤ ((fuel + 1 : ℕ) : ℝ) * step_err := mul_nonneg (Nat.cast_nonneg _) hstep_err_nn
          have hsub_K : (((K + D + 1 : ℕ) : ℝ) - (K : ℝ)) = (D : ℝ) + 1 := by push_cast; ring
          rw [hsub_K]
          linarith
        -- Case 2: `D_stop ≤ D` -> run one priority nibble step!
        · have hD_min : D_min_loop ≤ D := le_trans hD_min_le_stop hD_ge_stop
          have hD_nibble : D_nibble ≤ D := le_trans (le_max_left _ _) hD_min
          have hD_16γ : 16 * γ₀ + 16 ≤ (D : ℝ) := by
            have h1 : Nat.ceil (16 * γ₀) + 16 ≤ D :=
              le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hD_min)
            have h2 := Nat.le_ceil (16 * γ₀)
            have h1r : ((Nat.ceil (16 * γ₀) + 16 : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast h1
            push_cast at h1r; linarith
          let q : ℕ := Nat.sqrt (Nat.sqrt (Nat.sqrt D))
          have hq_min : q_loop_min ≤ q := by
            apply eighthRoot_ge_of_pow_le
            have h1 : ((q_loop_min ^ 8 : ℕ) : ℝ) = (q_loop_min : ℝ) ^ 8 := by push_cast; rfl
            have h2 : (q_loop_min : ℝ) ^ 8 ≤ (Nat.ceil ((q_loop_min : ℝ) ^ 8) : ℝ) :=
              Nat.le_ceil ((q_loop_min : ℝ) ^ 8)
            have h3 : (Nat.ceil ((q_loop_min : ℝ) ^ 8) : ℝ) ≤ (D : ℝ) :=
              Nat.cast_le.mpr (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hD_min))
            have h4 : ((q_loop_min ^ 8 : ℕ) : ℝ) ≤ (D : ℝ) := by linarith
            exact Nat.cast_le.mp h4
          have hq_r_all : max 64 (max (64 / ι'') (max (18 * γ₀) (32 * γ₀ * (n_max : ℝ) / ι₁))) ≤ (q : ℝ) :=
            le_trans (Nat.le_ceil _) (by exact_mod_cast hq_min)
          have hq_ge64 : 64 ≤ q := by
            have : (64 : ℝ) ≤ (q : ℝ) := le_trans (le_max_left _ _) hq_r_all
            exact_mod_cast this
          have hq_bounds := eighthRoot_bounds D
          have hq8_D : (q : ℝ) ^ 8 ≤ (D : ℝ) := by exact_mod_cast hq_bounds.1
          let k : ℕ := Nat.ceil ((D : ℝ) / γ_target)
          have hk_ge4 : 4 ≤ k := by
            have h1 : (4 : ℝ) ≤ (D : ℝ) / γ_target := by
              rw [le_div_iff₀ hγ_target_pos]
              have hγt_eq : γ_target = 3 * γ₀ / 2 := rfl
              linarith only [hD_16γ, hγ₀_ge2, hγt_eq]
            have h2 : (4 : ℝ) ≤ (k : ℝ) := le_trans h1 (Nat.le_ceil _)
            exact_mod_cast h2
          have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) hk_ge4)
          have hγ_hi : (D : ℝ) / (k : ℝ) ≤ 2 * γ₀ := by
            rw [div_le_iff₀ hk_pos]
            have h1 : (D : ℝ) / γ_target ≤ (k : ℝ) := Nat.le_ceil _
            have h2 : (D : ℝ) ≤ (k : ℝ) * γ_target := (div_le_iff₀ hγ_target_pos).mp h1
            have hγt_le : γ_target ≤ 2 * γ₀ := by
              have hγt_eq : γ_target = 3 * γ₀ / 2 := rfl
              linarith only [hγ₀_ge2, hγt_eq]
            have h3 : (k : ℝ) * γ_target ≤ (k : ℝ) * (2 * γ₀) :=
              mul_le_mul_of_nonneg_left hγt_le (le_of_lt hk_pos)
            have hcomm : (k : ℝ) * (2 * γ₀) = 2 * γ₀ * (k : ℝ) := by ring
            linarith only [h2, h3, hcomm]
          have hγ_lo : γ₀ ≤ (D : ℝ) / (k : ℝ) := by
            rw [le_div_iff₀ hk_pos]
            have h1 : (k : ℝ) < (D : ℝ) / γ_target + 1 :=
              Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg D) (le_of_lt hγ_target_pos))
            have hγ₀_pos : (0 : ℝ) < γ₀ := by linarith only [hγ₀_ge2]
            have hm := mul_lt_mul_of_pos_left h1 hγ₀_pos
            have hsimp : γ₀ * ((D : ℝ) / γ_target + 1) = (2 / 3 : ℝ) * (D : ℝ) + γ₀ := by
              dsimp [γ_target]; field_simp [ne_of_gt hγ₀_pos]
            linarith only [hm, hsimp, hD_16γ, hγ₀_ge2]
          -- Verify `0 < σ_cur ≤ 1` and Lipschitz proximity `prioSaving σ - prioSaving σ_cur ≤ ι₁ / 4`:
          have hstep_idx_le : ((n_max - (fuel + 1) : ℕ) : ℝ) * ι'' ≤ ι₁ / 4 := by
            dsimp [ι'']
            have hle : ((n_max - (fuel + 1) : ℕ) : ℝ) ≤ (n_max : ℝ) :=
              Nat.cast_le.mpr (Nat.sub_le _ _)
            calc
              ((n_max - (fuel + 1) : ℕ) : ℝ) * (ι₁ / (4 * (n_max : ℝ)))
                  ≤ (n_max : ℝ) * (ι₁ / (4 * (n_max : ℝ))) :=
                    mul_le_mul_of_nonneg_right hle (by positivity)
              _ = ι₁ / 4 := by
                    field_simp [show (n_max : ℝ) ≠ 0 by exact_mod_cast (ne_of_gt hn_max_pos)]
          have hσ_cur_pos : (3 / 4 : ℝ) * ι₁ < σ_cur := by
            linarith only [hσ_gt_ι₁, hσ_lo, hstep_idx_le]
          have hσ_cur0 : 0 ≤ σ_cur := by linarith only [hι₁_pos, hσ_cur_pos]
          have hσ_cur1 : σ_cur ≤ 1 := le_trans hσ_hi hσ1
          have hprio_lip : prioSaving σ - prioSaving σ_cur ≤ ι₁ / 4 := by
            have hlip := prioSaving_lipschitz hσ0 hσ1 hσ_cur0 hσ_cur1
            rw [abs_of_nonneg (sub_nonneg.mpr (prioSaving_mono hσ_cur0 hσ_hi hσ1)),
              abs_of_nonneg (sub_nonneg.mpr hσ_hi)] at hlip
            linarith only [hlip, hσ_lo, hstep_idx_le]
          -- Run `hnibble`:
          rcases hnibble Γ L hD_nibble hk_ge4 hγ_lo hγ_hi hσ_cur0 hσ_cur1 hΓ hL_sub hL_card with
            ⟨U, c_step, hc_mem, hc_proper, hsurv, hdeg_U, hqr_U⟩
          set γ : ℝ := (D : ℝ) / (k : ℝ)
          set μ : ℝ := 1 - (1 - Real.exp (-γ)) / γ
          let δ : ℝ := ((q ^ 6 : ℕ) : ℝ) + 9 * γ₀
          have hq_r_ge : max (64 / ι'') (max (18 * γ₀) (32 * γ₀ * (n_max : ℝ) / ι₁)) ≤ (q : ℝ) :=
            le_trans (le_max_right _ _) hq_r_all
          rcases mu_delta_contraction_bounds hγ₀_ge2 hγ_lo hγ_hi hι''_pos hq_ge64
            (le_trans (le_max_left _ _) hq_r_ge)
            (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hq_r_ge)) hq8_D with
            ⟨hδ_ge1, hμ_lo, hμ_hi_strict, hμ_le1, hδ_le_2q6, h32δ_small, hδ_le_D8γ⟩
          -- Preserved scale-explicit local sparsity on `Γ' := Γ.induce (U : Set U_type)`:
          have hΓ'_sparse_raw : IsLocallySparseAt (Γ.induce (U : Set U_type))
              (Nat.floor (μ * (D : ℝ) + δ)) (σ_cur - ι'') :=
            isLocallySparseAt_induce_of_quasirandom Γ U (le_trans (by norm_num : 8 ≤ 16) (le_trans hD_nibble_ge16 hD_nibble)) hσ_cur0 hσ_cur1
              hμ_lo hμ_le1 hδ_ge1 hι''_pos h32δ_small hΓ hdeg_U hqr_U
          rcases (⟨Nat.floor (μ * (D : ℝ) + δ), rfl⟩ : ∃ d : ℕ, d = Nat.floor (μ * (D : ℝ) + δ)) with ⟨D', hD'_def⟩
          have hΓ'_sparse : IsLocallySparseAt (Γ.induce (U : Set U_type)) D' (σ_cur - ι'') := by
            rwa [hD'_def]
          have hD'_floor_le : (D' : ℝ) ≤ μ * (D : ℝ) + δ := by
            rw [hD'_def]; exact Nat.floor_le (by positivity)
          have hD'_floor_gt : μ * (D : ℝ) + δ - 1 < (D' : ℝ) := by
            rw [hD'_def]; have := Nat.lt_floor_add_one (μ * (D : ℝ) + δ); linarith
          -- Contraction `D' ≤ ρ * D`:
          have hD'_le_ρD : (D' : ℝ) ≤ ρ * (D : ℝ) := by
            have h1 : (D' : ℝ) ≤ μ * (D : ℝ) + δ := hD'_floor_le
            have h2 : μ * (D : ℝ) ≤ (1 - 1 / (4 * γ₀)) * (D : ℝ) :=
              mul_le_mul_of_nonneg_right hμ_hi_strict (Nat.cast_nonneg D)
            dsimp [ρ]
            have hsimp : (1 - 1 / (4 * γ₀)) * (D : ℝ) + (D : ℝ) / (8 * γ₀) =
                (1 - 1 / (8 * γ₀)) * (D : ℝ) := by
              field_simp [show γ₀ ≠ 0 by linarith]; ring
            linarith
          have hD'_le_D : D' ≤ D := by
            have hρ_le1 : ρ ≤ 1 := by dsimp [ρ]; linarith [show 0 < 1 / (8 * γ₀) by positivity]
            have : (D' : ℝ) ≤ (D : ℝ) := le_trans hD'_le_ρD
              (le_trans (mul_le_mul_of_nonneg_right hρ_le1 (Nat.cast_nonneg D)) (le_of_eq (one_mul _)))
            exact_mod_cast this
          have hD'_ρ_step : (D' : ℝ) ≤ ρ ^ (n_max - fuel) * (Δ_orig : ℝ) := by
            have hsub_eq : n_max - fuel = (n_max - (fuel + 1)) + 1 := by omega
            rw [hsub_eq, pow_succ']
            calc
              (D' : ℝ) ≤ ρ * (D : ℝ) := hD'_le_ρD
              _ ≤ ρ * (ρ ^ (n_max - (fuel + 1)) * (Δ_orig : ℝ)) :=
                  mul_le_mul_of_nonneg_left hD_ρ hρ_nn
              _ = ρ * ρ ^ (n_max - (fuel + 1)) * (Δ_orig : ℝ) := by ring
          -- Trim surviving lists to `k'` and pad to `k'' := Nat.ceil (D' / γ_target)`:
          let k'' : ℕ := Nat.ceil ((D' : ℝ) / γ_target)
          let k'_real : ℝ :=
            (k : ℝ) - (1 - prioSaving σ_cur + ι₁ / 12) * (1 - μ) * (D : ℝ) - ((q ^ 6 : ℕ) : ℝ)
          let k' : ℕ := Nat.ceil (max 0 k'_real)
          -- Show `k' ≤ ((L v) \ ((Γ.neighborFinset v \ U).image c_step)).card` for all `v`:
          have hk'_le_surv : ∀ v : U_type,
              k' ≤ ((L v) \ ((Γ.neighborFinset v \ U).image c_step)).card := by
            intro v
            have hmax_le : max 0 k'_real ≤
                (((L v) \ ((Γ.neighborFinset v \ U).image c_step)).card : ℝ) :=
              max_le (Nat.cast_nonneg _) (hsurv v)
            exact Nat.ceil_le.mpr hmax_le
          -- Show `k' ≤ k''` (`1 / γ_target ≤ 1 / 3 < 1 / 2 ≤ 1 - prioSaving σ_cur`):
          have hp_cur_half : prioSaving σ_cur ≤ 1 / 2 :=
            le_trans (prioSaving_bounds hσ_cur0 hσ_cur1).2 (by linarith only [hσ_cur1])
          have hk'_le_k'' : k' ≤ k'' :=
            nibble_trim_le_pad hγ₀_ge2 hγ_target_ge3 hι₁_pos hp_cur_half hμ_le1 hμ_hi_strict
              hδ_ge1 hD'_floor_gt hq_ge64
              (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hq_r_ge)) hq8_D
          -- Build `L' : (U : Set U_type) → Finset ℕ` of uniform size `k''` inside `Finset.range K'`:
          rcases (⟨K + (k'' - k'), rfl⟩ : ∃ x : ℕ, x = K + (k'' - k')) with ⟨K', hK'_def⟩
          have hK_le_K' : K ≤ K' := by
            rw [hK'_def]; exact Nat.le_add_right K (k'' - k')
          let U_sub : Type _ := (U : Set U_type)
          have hL_surv_exists : ∀ y : U_sub,
              ∃ A : Finset ℕ, A ⊆ (L y.1) \ ((Γ.neighborFinset y.1 \ U).image c_step) ∧
                A.card = k' := fun y =>
            Finset.exists_subset_card_eq (hk'_le_surv y.1)
          let L_surv : U_sub → Finset ℕ := fun y =>
            Classical.choose (hL_surv_exists y)
          have hL_surv_spec : ∀ y : U_sub,
              L_surv y ⊆ (L y.1) \ ((Γ.neighborFinset y.1 \ U).image c_step) ∧
                (L_surv y).card = k' := fun y =>
            Classical.choose_spec (hL_surv_exists y)
          let padSet : Finset ℕ := Finset.Ico K K'
          have hpad_card : padSet.card = k'' - k' := by
            change (Finset.Ico K K').card = k'' - k'
            rw [hK'_def, Nat.card_Ico, Nat.add_sub_cancel_left]
          let L' : U_sub → Finset ℕ := fun y => L_surv y ∪ padSet
          have hL'_sub : ∀ y : U_sub, L' y ⊆ Finset.range K' := by
            intro y a ha
            rcases Finset.mem_union.mp ha with ha1 | ha2
            · have haK : a < K := Finset.mem_range.mp
                (hL_sub y.1 ((Finset.mem_sdiff.mp ((hL_surv_spec y).1 ha1)).1))
              exact Finset.mem_range.mpr (lt_of_lt_of_le haK hK_le_K')
            · exact Finset.mem_range.mpr (Finset.mem_Ico.mp ha2).2
          have hL'_card : ∀ y : U_sub, (L' y).card = k'' := by
            intro y
            have hdisj : Disjoint (L_surv y) padSet := by
              rw [Finset.disjoint_left]
              intro a ha1 ha2
              have haK : a < K := Finset.mem_range.mp
                (hL_sub y.1 ((Finset.mem_sdiff.mp ((hL_surv_spec y).1 ha1)).1))
              have hgeK : K ≤ a := (Finset.mem_Ico.mp ha2).1
              exact absurd haK (not_lt_of_ge hgeK)
            rw [Finset.card_union_of_disjoint hdisj, (hL_surv_spec y).2, hpad_card]
            exact Nat.add_sub_of_le hk'_le_k''
          have hk''_le_K' : k'' ≤ K' := by
            have hk'_le_k : k' ≤ k := by
              rcases (Finset.univ : Finset U_type).eq_empty_or_nonempty with _ | ⟨v₀, _⟩
              · -- Even if `U_type` is empty, `k'_real ≤ k`:
                have hnn : 0 ≤ (1 - prioSaving σ_cur + ι₁ / 12) * (1 - μ) * (D : ℝ) + ((q ^ 6 : ℕ) : ℝ) := by
                  have hp : prioSaving σ_cur ≤ 1 / 2 :=
                    le_trans (prioSaving_bounds hσ_cur0 hσ_cur1).2 (by linarith only [hσ_cur1])
                  have h1 : 0 ≤ 1 - prioSaving σ_cur + ι₁ / 12 := by linarith only [hp, hι₁_pos]
                  have h2 : 0 ≤ 1 - μ := by linarith only [hμ_le1]
                  have hD_nn : 0 ≤ (D : ℝ) := Nat.cast_nonneg D
                  have hq6_nn : (0 : ℝ) ≤ ((q ^ 6 : ℕ) : ℝ) := Nat.cast_nonneg _
                  exact add_nonneg (mul_nonneg (mul_nonneg h1 h2) hD_nn) hq6_nn
                have hk'_le_r : k'_real ≤ (k : ℝ) := by
                  have hk'_def : k'_real = (k : ℝ) -
                      (1 - prioSaving σ_cur + ι₁ / 12) * (1 - μ) * (D : ℝ) - ((q ^ 6 : ℕ) : ℝ) := rfl
                  linarith only [hk'_def, hnn]
                exact Nat.ceil_le.mpr (max_le (Nat.cast_nonneg k) hk'_le_r)
              · exact le_trans (hk'_le_surv v₀)
                  (le_trans (Finset.card_le_card Finset.sdiff_subset) (le_of_eq (hL_card v₀)))
            rw [hK'_def]
            calc k'' = k' + (k'' - k') := (Nat.add_sub_of_le hk'_le_k'').symm
              _ ≤ k + (k'' - k') := Nat.add_le_add_right hk'_le_k _
              _ ≤ K + (k'' - k') := Nat.add_le_add_right hk_le_K _
          -- Apply inductive hypothesis `ih` on `Γ.induce (U : Set U_type)`:
          have hσ'_lo : σ - ((n_max - fuel : ℕ) : ℝ) * ι'' ≤ σ_cur - ι'' := by
            have hsub_nat : n_max - fuel = (n_max - (fuel + 1)) + 1 :=
              Nat.sub_eq_of_eq_add
                (by rw [Nat.add_assoc, Nat.add_comm 1 fuel, Nat.sub_add_cancel hfuel_le])
            have hsub_eq : ((n_max - fuel : ℕ) : ℝ) = ((n_max - (fuel + 1) : ℕ) : ℝ) + 1 := by
              rw [hsub_nat, Nat.cast_add, Nat.cast_one]
            have hdist : ((n_max - fuel : ℕ) : ℝ) * ι'' =
                ((n_max - (fuel + 1) : ℕ) : ℝ) * ι'' + ι'' := by
              rw [hsub_eq, add_mul, one_mul]
            linarith only [hσ_lo, hdist]
          have hσ'_hi : σ_cur - ι'' ≤ σ := by linarith only [hσ_hi, hι''_pos]
          rcases ih (Nat.le_of_succ_le hfuel_le) (Γ.induce (U : Set U_type)) D' K' (σ_cur - ι'') L'
            (le_trans hD'_le_D hD_le_orig) hD'_ρ_step hσ'_lo hσ'_hi hΓ'_sparse
            hL'_sub hL'_card hk''_le_K' with
            ⟨K_end, φ_sub, hK'_le_end, hφ_sub_lt, hφ_sub_prop, hφ_sub_allow, hbudget_sub⟩
          -- Combine `c_step` on `U_type \ U` with `φ_sub` on `U`:
          let φ : U_type → ℕ := fun x =>
            if hx : x ∈ U then φ_sub ⟨x, hx⟩ else c_step x
          refine ⟨K_end, φ, le_trans hK_le_K' hK'_le_end, ?_, ?_, ?_, ?_⟩
          · intro x
            dsimp only [φ]
            by_cases hx : x ∈ U
            · simp only [hx, ↓reduceDIte]; exact hφ_sub_lt ⟨x, hx⟩
            · simp only [hx, ↓reduceDIte]
              have hcK : c_step x < K := Finset.mem_range.mp (hL_sub x (hc_mem x hx))
              exact lt_of_lt_of_le hcK (le_trans hK_le_K' hK'_le_end)
          · -- Properness across all edges of `Γ`:
            intro x y hadj
            dsimp only [φ]
            by_cases hx : x ∈ U <;> by_cases hy : y ∈ U
            · simp only [hx, hy, ↓reduceDIte]
              exact hφ_sub_prop ⟨x, hx⟩ ⟨y, hy⟩ hadj
            · simp only [hx, hy, ↓reduceDIte]
              have hcK : c_step y < K := Finset.mem_range.mp (hL_sub y (hc_mem y hy))
              have hc_used : c_step y ∈ (Γ.neighborFinset x \ U).image c_step :=
                Finset.mem_image.mpr ⟨y, Finset.mem_sdiff.mpr
                  ⟨(Γ.mem_neighborFinset x y).mpr hadj, hy⟩, rfl⟩
              rcases hφ_sub_allow ⟨x, hx⟩ with hmem_L' | hge_K'
              · rcases Finset.mem_union.mp hmem_L' with hmem_surv | hmem_pad
                · have hnot_used := (Finset.mem_sdiff.mp ((hL_surv_spec ⟨x, hx⟩).1 hmem_surv)).2
                  intro heq; exact hnot_used (heq ▸ hc_used)
                · have hgeK : K ≤ φ_sub ⟨x, hx⟩ := (Finset.mem_Ico.mp hmem_pad).1
                  exact ne_of_gt (lt_of_lt_of_le hcK hgeK)
              · exact ne_of_gt (lt_of_lt_of_le hcK (le_trans hK_le_K' hge_K'))
            · simp only [hx, hy, ↓reduceDIte]
              have hcK : c_step x < K := Finset.mem_range.mp (hL_sub x (hc_mem x hx))
              have hc_used : c_step x ∈ (Γ.neighborFinset y \ U).image c_step :=
                Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr
                  ⟨(Γ.mem_neighborFinset y x).mpr (Γ.adj_symm hadj), hx⟩, rfl⟩
              rcases hφ_sub_allow ⟨y, hy⟩ with hmem_L' | hge_K'
              · rcases Finset.mem_union.mp hmem_L' with hmem_surv | hmem_pad
                · have hnot_used := (Finset.mem_sdiff.mp ((hL_surv_spec ⟨y, hy⟩).1 hmem_surv)).2
                  intro heq; exact hnot_used (heq.symm ▸ hc_used)
                · have hgeK : K ≤ φ_sub ⟨y, hy⟩ := (Finset.mem_Ico.mp hmem_pad).1
                  exact ne_of_lt (lt_of_lt_of_le hcK hgeK)
              · exact ne_of_lt (lt_of_lt_of_le hcK (le_trans hK_le_K' hge_K'))
            · simp only [hx, hy, ↓reduceDIte]
              exact hc_proper x y hx hy hadj
          · -- `φ x ∈ L x ∨ K ≤ φ x`:
            intro x
            dsimp only [φ]
            by_cases hx : x ∈ U
            · simp only [hx, ↓reduceDIte]
              rcases hφ_sub_allow ⟨x, hx⟩ with hmem_L' | hge_K'
              · rcases Finset.mem_union.mp hmem_L' with hmem_surv | hmem_pad
                · exact Or.inl (Finset.mem_sdiff.mp ((hL_surv_spec ⟨x, hx⟩).1 hmem_surv)).1
                · exact Or.inr (Finset.mem_Ico.mp hmem_pad).1
              · exact Or.inr (le_trans hK_le_K' hge_K')
            · simp only [hx, ↓reduceDIte]
              exact Or.inl (hc_mem x hx)
          · -- Telescoping color budget:
            have hK'_diff : (K' : ℝ) - (K : ℝ) = (k'' : ℝ) - (k' : ℝ) := by
              rw [hK'_def, Nat.cast_add, Nat.cast_sub hk'_le_k'', add_sub_cancel_left]
            have hk'_ge_real : k'_real ≤ (k' : ℝ) :=
              le_trans (le_max_right 0 k'_real) (Nat.le_ceil _)
            have hcoef_le_α : 1 - prioSaving σ_cur + ι₁ / 12 ≤ α_coef :=
              coef_le_alpha_of_lip hprio_lip hι₁_pos hα_def
            have h1mμD_nn : 0 ≤ (1 - μ) * (D : ℝ) :=
              mul_nonneg (sub_nonneg.mpr hμ_le1) (Nat.cast_nonneg D)
            have h1mμD_le_drop : (1 - μ) * (D : ℝ) ≤ ((D : ℝ) - (D' : ℝ)) + δ :=
              one_sub_mul_le_drop_add hD'_floor_le
            have hk_sub_k' :
                (k : ℝ) - (k' : ℝ) ≤ α_coef * ((D : ℝ) - (D' : ℝ)) + (α_coef * δ + ((q ^ 6 : ℕ) : ℝ)) := by
              calc
                (k : ℝ) - (k' : ℝ)
                    ≤ (1 - prioSaving σ_cur + ι₁ / 12) * (1 - μ) * (D : ℝ) + ((q ^ 6 : ℕ) : ℝ) :=
                      sub_le_add_of_sub_sub_le hk'_ge_real
                _ = (1 - prioSaving σ_cur + ι₁ / 12) * ((1 - μ) * (D : ℝ)) + ((q ^ 6 : ℕ) : ℝ) := by
                      rw [mul_assoc]
                _ ≤ α_coef * ((1 - μ) * (D : ℝ)) + ((q ^ 6 : ℕ) : ℝ) :=
                      add_le_add (mul_le_mul_of_nonneg_right hcoef_le_α h1mμD_nn) (le_refl _)
                _ ≤ α_coef * (((D : ℝ) - (D' : ℝ)) + δ) + ((q ^ 6 : ℕ) : ℝ) :=
                      add_le_add (mul_le_mul_of_nonneg_left h1mμD_le_drop hα_nn) (le_refl _)
                _ = α_coef * ((D : ℝ) - (D' : ℝ)) + (α_coef * δ + ((q ^ 6 : ℕ) : ℝ)) := by
                      rw [mul_add, add_assoc]
            -- Bound `α_coef * δ + q ^ 6 ≤ 5 * q ^ 6 ≤ step_err`:
            have herr_step_le : α_coef * δ + ((q ^ 6 : ℕ) : ℝ) ≤ step_err := by
              rw [hstep_def]
              exact nibble_err_step_le hγ₀_ge2 hι₁_pos hn_max_pos hq_ge64 hα_le2 hδ_ge1 hδ_le_2q6
                (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hq_r_ge)) hq8_D hD_le_orig
            exact nibble_budget_step_le hK'_diff hbudget_sub hk_sub_k' herr_step_le
              (by rw [Nat.cast_add, Nat.cast_one])
  -- Instantiate `hloop` at `fuel = n_max`, `Γ = G`, `D = Δ_orig`, `K = k₀`, `L _ = Finset.range k₀`:
  let k₀ : ℕ := Nat.ceil ((Δ_orig : ℝ) / γ_target)
  rcases hloop n_max (le_refl n_max) G Δ_orig k₀ σ (fun _ => Finset.range k₀)
    (le_refl Δ_orig)
    (by simp)
    (by simp)
    (le_refl σ)
    hG_sparse.toIsLocallySparseAt
    (fun _ => Finset.Subset.refl _)
    (fun _ => Finset.card_range k₀)
    (le_refl k₀) with
    ⟨K_end, φ, _, hφ_lt, hφ_prop, _, hbudget_tot⟩
  have hnmax_err : (n_max : ℝ) * step_err = (ι₁ / 8) * (Δ_orig : ℝ) := by
    rw [hstep_def]
    have hn_ne : (n_max : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn_max_pos)
    field_simp [hn_ne]
  have h4_le : (4 : ℝ) ≤ (7 / 24 : ℝ) * ι₁ * (Δ_orig : ℝ) := by
    have h20 : (20 : ℝ) ≤ ι₁ * (Δ_orig : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hΔ_ge_loop (le_of_lt hι₁_pos)
      rw [mul_add, mul_div_cancel₀ 240 (ne_of_gt hι₁_pos)] at hm
      have hnn : 0 ≤ ι₁ * ((24 / ι₁) * ((D_min_loop : ℝ) + 2)) :=
        mul_nonneg (le_of_lt hι₁_pos)
          (mul_nonneg (div_nonneg (by norm_num) (le_of_lt hι₁_pos))
            (add_nonneg (Nat.cast_nonneg _) (by norm_num)))
      calc (20 : ℝ) ≤ 0 + 240 := by norm_num
        _ ≤ ι₁ * ((24 / ι₁) * ((D_min_loop : ℝ) + 2)) + 240 := add_le_add hnn (le_refl 240)
        _ ≤ ι₁ * (Δ_orig : ℝ) := hm
    calc (4 : ℝ) ≤ (7 / 24 : ℝ) * 20 := by norm_num
      _ ≤ (7 / 24 : ℝ) * (ι₁ * (Δ_orig : ℝ)) := mul_le_mul_of_nonneg_left h20 (by norm_num)
      _ = (7 / 24 : ℝ) * ι₁ * (Δ_orig : ℝ) := (mul_assoc _ _ _).symm
  have hKend_le_target : (K_end : ℝ) ≤ (1 - prioSaving σ + ι) * (Δ_orig : ℝ) :=
    nibble_final_budget_le hbudget_tot hα_def hnmax_err hD_stop_hi h4_le hι₁_le_ι
      (le_of_lt hΔ_orig_pos)
  have hKend_nat : K_end ≤ Nat.ceil ((1 - prioSaving σ + ι) * (Δ_orig : ℝ)) :=
    Nat.cast_le.mp (le_trans hKend_le_target (Nat.le_ceil _))
  have hcol_Kend : G.Colorable K_end :=
    ⟨SimpleGraph.Coloring.mk (fun v => ⟨φ v, hφ_lt v⟩)
      (fun {u v} hadj h => hφ_prop u v hadj (congrArg Fin.val h))⟩
  exact hcol_Kend.mono hKend_nat

/-- `chromaticNumber` corollary of `colorable_of_isLocallySparse` (`σ`-uniform threshold `Δ₀(ι)`). -/
theorem chromaticNumber_le_of_isLocallySparse_aux {ι : ℝ} (hι : 0 < ι) :
    ∃ Δ₀ : ℕ, 16 ≤ Δ₀ ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj] {σ : ℝ},
        Δ₀ ≤ G.maxDegree → 0 ≤ σ → σ ≤ 1 →
        IsLocallySparse G σ →
        G.chromaticNumber ≤ (Nat.ceil ((1 - prioSaving σ + ι) * (G.maxDegree : ℝ)) : ℕ∞) := by
  rcases colorable_of_isLocallySparse_aux hι with ⟨Δ₀, hΔ₀, hcol⟩
  refine ⟨Δ₀, hΔ₀, ?_⟩
  intro V _ _ G _ σ hdeg hσ0 hσ1 hsparse
  exact (hcol G hdeg hσ0 hσ1 hsparse).chromaticNumber_le

/-- Every finite simple graph `G` is trivially `0`-locally sparse (`e(G[N(v)]) ≤ Δ(G)(Δ(G)-1)/2`). -/
lemma isLocallySparse_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : IsLocallySparse G 0 := by
  intro v
  let H := G.induce (G.neighborSet v)
  have hcard_N : Fintype.card (G.neighborSet v) = G.degree v := by
    rw [← Set.toFinset_card, ← SimpleGraph.neighborFinset_def,
      SimpleGraph.card_neighborFinset_eq_degree]
  have hdeg_v : G.degree v ≤ G.maxDegree := G.degree_le_maxDegree v
  have h2e : 2 * H.edgeFinset.card ≤ Fintype.card (G.neighborSet v) *
      (Fintype.card (G.neighborSet v) - 1) := by
    rw [← H.sum_degrees_eq_twice_card_edges]
    calc
      ∑ u : G.neighborSet v, H.degree u
          ≤ ∑ _u : G.neighborSet v, (Fintype.card (G.neighborSet v) - 1) :=
            Finset.sum_le_sum fun u _ => Nat.le_sub_one_of_lt (H.degree_lt_card_verts u)
      _ = Fintype.card (G.neighborSet v) * (Fintype.card (G.neighborSet v) - 1) := by
            simp [Finset.sum_const, smul_eq_mul]
  rw [hcard_N] at h2e
  have hmono : G.degree v * (G.degree v - 1) ≤ G.maxDegree * (G.maxDegree - 1) :=
    Nat.mul_le_mul hdeg_v (Nat.sub_le_sub_right hdeg_v 1)
  have hnat : 2 * H.edgeFinset.card ≤ G.maxDegree * (G.maxDegree - 1) := le_trans h2e hmono
  have hcast : (2 : ℝ) * (H.edgeFinset.card : ℝ) ≤
      (G.maxDegree : ℝ) * ((G.maxDegree : ℝ) - 1) := by
    rcases Nat.eq_zero_or_pos G.maxDegree with h0 | hpos
    · rw [h0] at hnat
      have : H.edgeFinset.card = 0 := by omega
      simp [h0, this]
    · have hsub : ((G.maxDegree - 1 : ℕ) : ℝ) = (G.maxDegree : ℝ) - 1 := by
        rw [Nat.cast_sub hpos, Nat.cast_one]
      have hr : ((2 * H.edgeFinset.card : ℕ) : ℝ) ≤
          ((G.maxDegree * (G.maxDegree - 1) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      push_cast [hsub] at hr
      linarith
  linarith

/-- Reduction from the `(1 - σ) * Δ² / 2` local-sparsity convention (`IsLocallySparseSq`) to
`IsLocallySparse` at shifted parameter `max 0 (σ - 1 / (Δ - 1))` for `Δ ≥ 2`. -/
lemma IsLocallySparseSq.toIsLocallySparse_shift {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {σ : ℝ}
    (hΔ : 2 ≤ G.maxDegree) (_hσ1 : σ ≤ 1) (hG : IsLocallySparseSq G σ) :
    IsLocallySparse G (max 0 (σ - 1 / ((G.maxDegree : ℝ) - 1))) := by
  rcases le_or_gt (σ - 1 / ((G.maxDegree : ℝ) - 1)) 0 with hle0 | hgt0
  · rw [max_eq_left hle0]
    exact isLocallySparse_zero G
  · rw [max_eq_right (le_of_lt hgt0)]
    intro v
    refine le_trans (hG v) ?_
    have hD_ge2_raw : (2 : ℝ) ≤ (G.maxDegree : ℝ) := by exact_mod_cast hΔ
    set D : ℝ := (G.maxDegree : ℝ)
    have hD_ge2 : (2 : ℝ) ≤ D := hD_ge2_raw
    have hDm1_pos : 0 < D - 1 := by linarith
    have hDm1_ne : D - 1 ≠ 0 := ne_of_gt hDm1_pos
    have hid :
        (1 - (σ - 1 / (D - 1))) * (D * (D - 1) / 2) - (1 - σ) * (D ^ 2 / 2) = σ * D / 2 := by
      field_simp [hDm1_ne]
      ring
    have hσ_pos : 0 < σ := by
      have : 0 < 1 / (D - 1) := div_pos zero_lt_one hDm1_pos
      linarith
    have hnn : 0 ≤ σ * D / 2 := by positivity
    linarith

/-- Quadratic small-`σ` coloring bound (`O(σ²)` second-order error) under `IsLocallySparse`:
for every `ι > 0`, there exists `Δ₀(ι)` independent of `σ` such that every `σ`-locally sparse
graph `G` (`0 ≤ σ ≤ 1`) with `Δ(G) ≥ Δ₀` satisfies
`χ(G) ≤ ⌈(1 - σ / 2 + (1 / 3) * σ² + ι) * Δ(G)⌉` (and with `(431 / 1512) * σ² + (1 / 24) * σ³`
when `σ ≤ 1 / 2`). -/
theorem chromaticNumber_le_quadratic_of_isLocallySparse_aux {ι : ℝ} (hι : 0 < ι) :
    ∃ Δ₀ : ℕ, 16 ≤ Δ₀ ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj] {σ : ℝ},
        Δ₀ ≤ G.maxDegree → 0 ≤ σ → σ ≤ 1 →
        IsLocallySparse G σ →
        G.chromaticNumber ≤
          (Nat.ceil ((1 - σ / 2 + (1 / 3 : ℝ) * σ ^ 2 + ι) * (G.maxDegree : ℝ)) : ℕ∞) ∧
        (σ ≤ 1 / 2 →
          G.chromaticNumber ≤
            (Nat.ceil ((1 - σ / 2 + (431 / 1512 : ℝ) * σ ^ 2 +
              (1 / 24 : ℝ) * σ ^ 3 + ι) * (G.maxDegree : ℝ)) : ℕ∞)) := by
  rcases colorable_of_isLocallySparse_aux hι with ⟨Δ₀, hΔ₀, hcol⟩
  refine ⟨Δ₀, hΔ₀, ?_⟩
  intro V _ _ G _ σ hdeg hσ0 hσ1 hsparse
  have hc := hcol G hdeg hσ0 hσ1 hsparse
  have hD_nn : 0 ≤ (G.maxDegree : ℝ) := Nat.cast_nonneg _
  refine ⟨?_, fun hhalf => ?_⟩
  · have hq := prioSaving_ge_half_sub_quadratic hσ0 hσ1
    have hle : Nat.ceil ((1 - prioSaving σ + ι) * (G.maxDegree : ℝ)) ≤
        Nat.ceil ((1 - σ / 2 + (1 / 3 : ℝ) * σ ^ 2 + ι) * (G.maxDegree : ℝ)) :=
      Nat.ceil_mono (mul_le_mul_of_nonneg_right (by linarith) hD_nn)
    exact (hc.mono hle).chromaticNumber_le
  · have hq := prioSaving_ge_half_sub_431_1512_sq_on_half hσ0 hhalf
    have hle : Nat.ceil ((1 - prioSaving σ + ι) * (G.maxDegree : ℝ)) ≤
        Nat.ceil ((1 - σ / 2 + (431 / 1512 : ℝ) * σ ^ 2 +
          (1 / 24 : ℝ) * σ ^ 3 + ι) * (G.maxDegree : ℝ)) :=
      Nat.ceil_mono (mul_le_mul_of_nonneg_right (by linarith) hD_nn)
    exact (hc.mono hle).chromaticNumber_le

/-- Coloring theorem under the `(1 - σ) * Δ(G)² / 2` local-sparsity convention (`IsLocallySparseSq`),
via `IsLocallySparseSq.toIsLocallySparse_shift` and `1`-Lipschitz continuity of `prioSaving`. -/
theorem colorable_of_isLocallySparseSq_aux {ι : ℝ} (hι : 0 < ι) :
    ∃ Δ₀ : ℕ, 16 ≤ Δ₀ ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj] {σ : ℝ},
        Δ₀ ≤ G.maxDegree → 0 ≤ σ → σ ≤ 1 →
        IsLocallySparseSq G σ →
        G.Colorable (Nat.ceil ((1 - prioSaving σ + ι) * (G.maxDegree : ℝ))) := by
  have hι2 : 0 < ι / 2 := half_pos hι
  rcases colorable_of_isLocallySparse_aux hι2 with ⟨Δ₁, hΔ₁, hcol₁⟩
  let Δ₀ : ℕ := max Δ₁ (Nat.ceil (2 / ι) + 2)
  refine ⟨Δ₀, le_trans hΔ₁ (le_max_left _ _), ?_⟩
  intro V _ _ G _ σ hdeg hσ0 hσ1 hsparseSq
  have hdeg₁ : Δ₁ ≤ G.maxDegree := le_trans (le_max_left _ _) hdeg
  have hdeg₂ : Nat.ceil (2 / ι) + 2 ≤ G.maxDegree := le_trans (le_max_right _ _) hdeg
  have hΔ_ge2 : 2 ≤ G.maxDegree := by omega
  have h1_raw : (Nat.ceil (2 / ι) : ℝ) + 2 ≤ (G.maxDegree : ℝ) := by exact_mod_cast hdeg₂
  set D : ℝ := (G.maxDegree : ℝ)
  set σ' : ℝ := max 0 (σ - 1 / (D - 1))
  have hDm1_ge : 2 / ι ≤ D - 1 := by
    have h1 : (Nat.ceil (2 / ι) : ℝ) + 2 ≤ D := h1_raw
    have h2 : 2 / ι ≤ (Nat.ceil (2 / ι) : ℝ) := Nat.le_ceil _
    linarith
  have hDm1_pos : 0 < D - 1 := lt_of_lt_of_le (div_pos (by norm_num) hι) hDm1_ge
  have hinv_le : 1 / (D - 1) ≤ ι / 2 := by
    rw [div_le_div_iff₀ hDm1_pos (by norm_num : (0 : ℝ) < 2)]
    have hm := mul_le_mul_of_nonneg_left hDm1_ge (le_of_lt hι)
    rw [mul_div_cancel₀ 2 (ne_of_gt hι)] at hm
    linarith
  have hσ'0 : 0 ≤ σ' := le_max_left _ _
  have hσ'_le_σ : σ' ≤ σ := max_le hσ0 (by linarith [div_pos zero_lt_one hDm1_pos])
  have hσ'1 : σ' ≤ 1 := le_trans hσ'_le_σ hσ1
  have hsp' : IsLocallySparse G σ' := hsparseSq.toIsLocallySparse_shift hΔ_ge2 hσ1
  have hc' := hcol₁ G hdeg₁ hσ'0 hσ'1 hsp'
  have hlip := prioSaving_lipschitz hσ'0 hσ'1 hσ0 hσ1
  rw [abs_of_nonpos (sub_nonpos.mpr (prioSaving_mono hσ'0 hσ'_le_σ hσ1)),
    abs_of_nonpos (sub_nonpos.mpr hσ'_le_σ)] at hlip
  have hdiff_σ : σ - σ' ≤ 1 / (D - 1) := by
    have : σ - 1 / (D - 1) ≤ σ' := le_max_right _ _
    linarith
  have hprio_diff : prioSaving σ - prioSaving σ' ≤ ι / 2 := by linarith
  have hceil : Nat.ceil ((1 - prioSaving σ' + ι / 2) * D) ≤
      Nat.ceil ((1 - prioSaving σ + ι) * D) :=
    Nat.ceil_mono (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  exact hc'.mono hceil

/-- `chromaticNumber` and quadratic small-`σ` bounds under the `(1 - σ) * Δ(G)² / 2` local-sparsity
convention (`IsLocallySparseSq`). -/
theorem chromaticNumber_le_of_isLocallySparseSq_aux {ι : ℝ} (hι : 0 < ι) :
    ∃ Δ₀ : ℕ, 16 ≤ Δ₀ ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj] {σ : ℝ},
        Δ₀ ≤ G.maxDegree → 0 ≤ σ → σ ≤ 1 →
        IsLocallySparseSq G σ →
        G.chromaticNumber ≤ (Nat.ceil ((1 - prioSaving σ + ι) * (G.maxDegree : ℝ)) : ℕ∞) ∧
        G.chromaticNumber ≤
          (Nat.ceil ((1 - σ / 2 + (1 / 3 : ℝ) * σ ^ 2 + ι) * (G.maxDegree : ℝ)) : ℕ∞) := by
  rcases colorable_of_isLocallySparseSq_aux hι with ⟨Δ₀, hΔ₀, hcol⟩
  refine ⟨Δ₀, hΔ₀, ?_⟩
  intro V _ _ G _ σ hdeg hσ0 hσ1 hsparseSq
  have hc := hcol G hdeg hσ0 hσ1 hsparseSq
  refine ⟨hc.chromaticNumber_le, ?_⟩
  have hq := prioSaving_ge_half_sub_quadratic hσ0 hσ1
  have hle : Nat.ceil ((1 - prioSaving σ + ι) * (G.maxDegree : ℝ)) ≤
      Nat.ceil ((1 - σ / 2 + (1 / 3 : ℝ) * σ ^ 2 + ι) * (G.maxDegree : ℝ)) :=
    Nat.ceil_mono (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  exact (hc.mono hle).chromaticNumber_le

end MultiStepNibble

end TruthMines.Results.ReedLocalSparsity
