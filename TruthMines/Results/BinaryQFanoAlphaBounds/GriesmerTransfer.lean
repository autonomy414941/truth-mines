module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import TruthMines.Results.BinaryQFanoAlphaBounds.ShadowDefectCertificates

/-!
# Binary Griesmer Bound and Hyperplane-to-Global Transfer on `PG(6, 2)`

This module gives a self-contained pure-kernel proof of:

1. **The Binary Griesmer Bound** (`binary_griesmer_bound`): for any finite-dimensional
   `(ZMod 2)`-vector space `W` of dimension `k` and any family of `m` linear functionals
   `f : Fin m → (W →ₗ[ZMod 2] ZMod 2)` whose nonzero vectors all have Hamming weight at least
   `d ≥ 1`,
   `∑ i ∈ Finset.range k, (d + 2 ^ i - 1) / 2 ^ i ≤ m`.
2. **Hyperplane Intersection to Global Cardinality Transfer on `𝔽_2^7`**
   (`card_ge_griesmerThreshold7_of_hyperplane_inter`, cf. S. Kurz, `arXiv:2611.30333v1`,
   Lemma 6.11): any subset `𝒩` of nonzero vectors of `Fin 7 → ZMod 2` meeting every hyperplane
   `{x | ∑ i, u i * x i = 0}` (`u ≠ 0`) in at least `t` points has `griesmerThreshold7 t ≤ 𝒩.card`
   (yielding `92 ≤ 𝒩.card` for `t = 44`, `93 ≤ 𝒩.card` for `t = 45`, `94 ≤ 𝒩.card` for `t = 46`,
   and `100 ≤ 𝒩.card` for `t = 48`).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.BinaryQFanoAlphaBounds

open scoped BigOperators
open Classical

/-- Ceiling division halving step: `⌈⌈d / 2⌉ / 2^i⌉ = ⌈d / 2^(i+1)⌉` for `d ≥ 1`. -/
lemma ceil_div_two_pow_succ {d : ℕ} (_hd : 1 ≤ d) (i : ℕ) :
    ((d + 1) / 2 + 2 ^ i - 1) / 2 ^ i = (d + 2 ^ (i + 1) - 1) / 2 ^ (i + 1) := by
  let p := 2 ^ i
  have hp : 1 ≤ p := Nat.one_le_pow i 2 (by decide)
  have hhalf : (d + 1) / 2 + p - 1 = (d + 2 * p - 1) / 2 := by omega
  have hpow : 2 ^ (i + 1) = 2 * p := by
    dsimp [p]
    rw [pow_succ']
  rw [hpow, ← Nat.div_div_eq_div_mul, ← hhalf]

/-- Pointwise `ZMod 2` residual weight identity: for any `a, b : ZMod 2`, the sum of `[a ≠ 0]` and
`[a + b ≠ 0]` equals `[b ≠ 0] + 2 · [b = 0 ∧ a ≠ 0]`. -/
lemma zmod2_residual_weight_step (a b : ZMod 2) :
    (if a ≠ 0 then 1 else 0) + (if a + b ≠ 0 then 1 else 0) =
      (if b ≠ 0 then 1 else 0) + 2 * (if b = 0 ∧ a ≠ 0 then 1 else 0) := by
  revert a b
  decide

/-- Over `ZMod 2`, any vector `w` outside `Submodule.span (ZMod 2) {w₀}` satisfies both `w ≠ 0`
and `w + w₀ ≠ 0`. -/
lemma ne_zero_and_add_ne_zero_of_not_mem_span_zmod2 {W : Type*}
    [AddCommGroup W] [Module (ZMod 2) W] {w w₀ : W}
    (hw : w ∉ Submodule.span (ZMod 2) ({w₀} : Set W)) :
    w ≠ 0 ∧ w + w₀ ≠ 0 := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    exact hw (Submodule.zero_mem _)
  · intro hadd
    have h2 : (1 + 1 : ZMod 2) = 0 := by decide
    have hw_eq : w = w₀ := by
      have h0 : w + w₀ + w₀ = 0 + w₀ := congrArg (· + w₀) hadd
      have hww : w₀ + w₀ = 0 := by
        calc w₀ + w₀ = (1 : ZMod 2) • w₀ + (1 : ZMod 2) • w₀ := by simp
          _ = (1 + 1 : ZMod 2) • w₀ := (add_smul 1 1 w₀).symm
          _ = 0 := by rw [h2, zero_smul]
      rw [add_assoc, hww, add_zero, zero_add] at h0
      exact h0
    rw [hw_eq] at hw
    exact hw (Submodule.subset_span (Set.mem_singleton w₀))

/-- Hamming weight of `w : W` under `m` linear functionals `f : Fin m → (W →ₗ[ZMod 2] ZMod 2)`. -/
def codeWeight {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] {m : ℕ}
    (f : Fin m → (W →ₗ[ZMod 2] ZMod 2)) (w : W) : ℕ :=
  (Finset.univ.filter (fun j : Fin m => f j w ≠ 0)).card

lemma codeWeight_add_eq {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] {m : ℕ}
    (f : Fin m → (W →ₗ[ZMod 2] ZMod 2)) (w w₀ : W) :
    codeWeight f w + codeWeight f (w + w₀) =
      codeWeight f w₀ +
        2 * (Finset.univ.filter (fun j : Fin m => f j w₀ = 0 ∧ f j w ≠ 0)).card := by
  simp only [codeWeight, Finset.card_filter]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [map_add]
  exact zmod2_residual_weight_step (f j w) (f j w₀)

/-- **The Binary Griesmer Bound**: a `k`-dimensional `(ZMod 2)`-space equipped with `m` linear
functionals of minimum nonzero Hamming weight `≥ d` (`d ≥ 1`) satisfies
`∑ i ∈ Finset.range k, (d + 2 ^ i - 1) / 2 ^ i ≤ m`. -/
theorem binary_griesmer_bound :
    ∀ (k : ℕ) {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] [Fintype W]
      {m d : ℕ} (f : Fin m → (W →ₗ[ZMod 2] ZMod 2)),
      Module.finrank (ZMod 2) W = k →
      1 ≤ d →
      (∀ w : W, w ≠ 0 → d ≤ codeWeight f w) →
      ∑ i ∈ Finset.range k, (d + 2 ^ i - 1) / 2 ^ i ≤ m
  | 0, _, _, _, _, _, _, _, _, _, _ => by simp
  | k + 1, W, _, _, _, m, d, f, hdim, hd, hmin => by
      have hnt : Nontrivial W := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank (ZMod 2) W)
      let nonzeros : Finset W := Finset.univ.erase 0
      have hnz_ne : nonzeros.Nonempty := by
        obtain ⟨x, hx⟩ := exists_ne (0 : W)
        exact ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩⟩
      let weights : Finset ℕ := nonzeros.image (codeWeight f)
      let d₀ : ℕ := weights.min' (hnz_ne.image _)
      have hd₀_mem : d₀ ∈ weights := Finset.min'_mem weights (hnz_ne.image _)
      obtain ⟨w₀, hw₀_mem, hw₀_wt⟩ := Finset.mem_image.mp hd₀_mem
      have hw₀_ne : w₀ ≠ 0 := (Finset.mem_erase.mp hw₀_mem).1
      have hd_le_d₀ : d ≤ d₀ := by
        rw [← hw₀_wt]
        exact hmin w₀ hw₀_ne
      have hd₀_min : ∀ w : W, w ≠ 0 → d₀ ≤ codeWeight f w := by
        intro w hw
        exact Finset.min'_le weights (codeWeight f w)
          (Finset.mem_image_of_mem (codeWeight f) (Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩))
      let C : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => f j w₀ = 0)
      have hm_split : d₀ + C.card = m := by
        rw [← hw₀_wt]
        dsimp [codeWeight, C]
        have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
          (p := fun j : Fin m => f j w₀ ≠ 0)
        simpa [Fintype.card_fin] using hcomp
      by_cases hk0 : k = 0
      · subst hk0
        have h1 : ∑ i ∈ Finset.range 1, (d + 2 ^ i - 1) / 2 ^ i = d := by
          simp
        rw [h1]
        omega
      · let S₀ : Submodule (ZMod 2) W := Submodule.span (ZMod 2) ({w₀} : Set W)
        have hS₀_dim : Module.finrank (ZMod 2) S₀ = 1 := finrank_span_singleton hw₀_ne
        have hQ_dim : Module.finrank (ZMod 2) (W ⧸ S₀) = k := by
          have hadd := Submodule.finrank_quotient_add_finrank S₀
          omega
        let eC : Fin C.card ≃ {j // j ∈ C} := (Finset.equivFin C).symm
        let f' : Fin C.card → ((W ⧸ S₀) →ₗ[ZMod 2] ZMod 2) := fun idx =>
          Submodule.liftQ S₀ (f (eC idx).1) (by
            rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
            exact (Finset.mem_filter.mp (eC idx).2).2)
        have hd'_pos : 1 ≤ (d + 1) / 2 := by omega
        have hf'_min : ∀ q : W ⧸ S₀, q ≠ 0 → (d + 1) / 2 ≤ codeWeight f' q := by
          intro q hq
          obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective S₀ q
          have hw_not : w ∉ S₀ := by
            intro hmem
            apply hq
            exact (Submodule.Quotient.mk_eq_zero S₀).mpr hmem
          obtain ⟨hw_ne, hwadd_ne⟩ := ne_zero_and_add_ne_zero_of_not_mem_span_zmod2 hw_not
          have hsum := codeWeight_add_eq f w w₀
          have hge1 : d₀ ≤ codeWeight f w := hd₀_min w hw_ne
          have hge2 : d₀ ≤ codeWeight f (w + w₀) := hd₀_min (w + w₀) hwadd_ne
          have hcard_eq :
              codeWeight f' (Submodule.Quotient.mk w) =
                (Finset.univ.filter (fun j : Fin m => f j w₀ = 0 ∧ f j w ≠ 0)).card := by
            dsimp only [codeWeight]
            apply Finset.card_bij (fun idx _ => (eC idx).1)
            · intro idx hidx
              have hne : f (eC idx).1 w ≠ 0 := by
                simpa [f'] using (Finset.mem_filter.mp hidx).2
              have hz : f (eC idx).1 w₀ = 0 := (Finset.mem_filter.mp (eC idx).2).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz, hne⟩
            · intro i₁ _ i₂ _ heq
              exact eC.injective (Subtype.ext heq)
            · intro j hj
              obtain ⟨_, hz, hne⟩ := Finset.mem_filter.mp hj
              have hjC : j ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hz⟩
              refine ⟨eC.symm ⟨j, hjC⟩, ?_, by simp⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [f'] using hne⟩
          rw [← hcard_eq, hw₀_wt] at hsum
          omega
        have ih := binary_griesmer_bound k f' hQ_dim hd'_pos hf'_min
        have hrange :
            ∑ i ∈ Finset.range (k + 1), (d + 2 ^ i - 1) / 2 ^ i =
              d + ∑ i ∈ Finset.range k, ((d + 1) / 2 + 2 ^ i - 1) / 2 ^ i := by
          rw [Finset.sum_range_succ']
          have h0 : (d + 2 ^ 0 - 1) / 2 ^ 0 = d := by simp
          rw [h0, add_comm]
          congr 1
          refine Finset.sum_congr rfl (fun i _ => ?_)
          exact (ceil_div_two_pow_succ hd i).symm
        rw [hrange]
        omega

/-- Equivalence between `griesmerSum7 d` and the `Finset.range 7` Griesmer sum. -/
lemma griesmerSum7_eq_finset_sum (d : ℕ) :
    griesmerSum7 d = ∑ i ∈ Finset.range 7, (d + 2 ^ i - 1) / 2 ^ i := by
  unfold griesmerSum7
  have hshift : ∀ i : ℕ, (1 <<< i) = 2 ^ i := fun i => by
    rw [Nat.shiftLeft_eq, one_mul]
  simp only [hshift]
  have hgen : ∀ r : ℕ,
      (List.range r).foldl (fun acc i => acc + (d + 2 ^ i - 1) / 2 ^ i) 0 =
        ∑ i ∈ Finset.range r, (d + 2 ^ i - 1) / 2 ^ i := by
    intro r
    induction r with
    | zero => rfl
    | succ r ihr =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          Finset.sum_range_succ, ihr]
  exact hgen 7

/-- For every nonzero covector `u : Fin 7 → ZMod 2`, exactly `64` vectors `x : Fin 7 → ZMod 2`
satisfy `∑ i, u i * x i ≠ 0`. -/
lemma card_hyperplane_complement_v7 {u : Fin 7 → ZMod 2} (hu : u ≠ 0) :
    (Finset.univ.filter (fun x : Fin 7 → ZMod 2 => ∑ i : Fin 7, u i * x i ≠ 0)).card = 64 := by
  have hex : ∃ i₀ : Fin 7, u i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hu (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  have hui₀ : u i₀ = 1 := by
    have : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
    exact this (u i₀) hi₀
  let S_ne := Finset.univ.filter (fun x : Fin 7 → ZMod 2 => ∑ i : Fin 7, u i * x i ≠ 0)
  let S_eq := Finset.univ.filter (fun x : Fin 7 → ZMod 2 => ¬ (∑ i : Fin 7, u i * x i ≠ 0))
  have htot : S_ne.card + S_eq.card = 128 := by
    have hc := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 7 → ZMod 2)))
      (p := fun x : Fin 7 → ZMod 2 => ∑ i : Fin 7, u i * x i ≠ 0)
    have h128 : Fintype.card (Fin 7 → ZMod 2) = 128 := by simp [Fintype.card_pi, ZMod.card]
    simpa [S_ne, S_eq, h128] using hc
  have hbij : S_ne.card = S_eq.card := by
    apply Finset.card_bij (fun x _ => Function.update x i₀ (x i₀ + 1))
    · intro x hx
      have hx_ne : ∑ i : Fin 7, u i * x i ≠ 0 := (Finset.mem_filter.mp hx).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      push Not
      have hdiff :
          (∑ i : Fin 7, u i * Function.update x i₀ (x i₀ + 1) i) =
            (∑ i : Fin 7, u i * x i) + 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        have her :
            ∑ i ∈ Finset.univ.erase i₀, u i * Function.update x i₀ (x i₀ + 1) i =
              ∑ i ∈ Finset.univ.erase i₀, u i * x i := by
          refine Finset.sum_congr rfl (fun i hi => ?_)
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        rw [her, Function.update_self, hui₀, one_mul, one_mul]
        ring
      rw [hdiff]
      have : ∀ z : ZMod 2, z ≠ 0 → z + 1 = 0 := by decide
      exact this _ hx_ne
    · intro x₁ _ x₂ _ heq
      funext i
      by_cases hi : i = i₀
      · subst hi
        have h1 := congrFun heq i
        simp only [Function.update_self] at h1
        exact add_right_cancel h1
      · have h1 := congrFun heq i
        simpa [Function.update_of_ne hi] using h1
    · intro y hy
      have hy_eq : ∑ i : Fin 7, u i * y i = 0 := by
        have h := (Finset.mem_filter.mp hy).2
        push Not at h
        exact h
      refine ⟨Function.update y i₀ (y i₀ + 1), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hdiff :
            (∑ i : Fin 7, u i * Function.update y i₀ (y i₀ + 1) i) =
              (∑ i : Fin 7, u i * y i) + 1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          have her :
              ∑ i ∈ Finset.univ.erase i₀, u i * Function.update y i₀ (y i₀ + 1) i =
                ∑ i ∈ Finset.univ.erase i₀, u i * y i := by
            refine Finset.sum_congr rfl (fun i hi => ?_)
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
          rw [her, Function.update_self, hui₀, one_mul, one_mul]
          ring
        rw [hdiff, hy_eq, zero_add]
        exact one_ne_zero
      · funext i
        by_cases hi : i = i₀
        · subst hi
          simp only [Function.update_self, add_assoc]
          have h2 : (1 + 1 : ZMod 2) = 0 := by decide
          rw [h2, add_zero]
        · simp [Function.update_of_ne hi]
  change S_ne.card = 64
  omega

/-- **Lemma 6.11 (Hyperplane-to-Global Griesmer Transfer on `PG(6, 2)`)**:
if `𝒩` is a set of nonzero vectors in `Fin 7 → ZMod 2` (`0 ∉ 𝒩`) such that every hyperplane
`{x | ∑ i, u i * x i = 0}` (`u ≠ 0`) contains at least `t` elements of `𝒩`, then
`griesmerThreshold7 t ≤ 𝒩.card`. -/
theorem card_ge_griesmerThreshold7_of_hyperplane_inter
    (𝒩 : Finset (Fin 7 → ZMod 2)) (h0 : (0 : Fin 7 → ZMod 2) ∉ 𝒩)
    (t : ℕ)
    (hinter : ∀ u : Fin 7 → ZMod 2, u ≠ 0 →
      t ≤ (𝒩.filter (fun x => ∑ i : Fin 7, u i * x i = 0)).card) :
    griesmerThreshold7 t ≤ 𝒩.card := by
  let P7 : Finset (Fin 7 → ZMod 2) := Finset.univ.erase 0
  have hP7_card : P7.card = 127 := by
    have h128 : Fintype.card (Fin 7 → ZMod 2) = 128 := by simp [Fintype.card_pi, ZMod.card]
    simp [P7, h128]
  have h𝒩_sub : 𝒩 ⊆ P7 := by
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun h => h0 (h ▸ hx), Finset.mem_univ x⟩
  let 𝒜 : Finset (Fin 7 → ZMod 2) := P7 \ 𝒩
  have hcard_sum : 𝒩.card + 𝒜.card = 127 := by
    rw [add_comm, ← hP7_card]
    exact Finset.card_sdiff_add_card_eq_card h𝒩_sub
  have h𝒩_le : 𝒩.card < 128 := by omega
  have hpred : (if 64 + t ≤ 𝒩.card then true
      else decide (griesmerSum7 (64 + t - 𝒩.card) ≤ 127 - 𝒩.card)) = true := by
    by_cases h64 : 64 + t ≤ 𝒩.card
    · simp [h64]
    · simp only [h64, ↓reduceIte, decide_eq_true_eq]
      let d := 64 + t - 𝒩.card
      have hd1 : 1 ≤ d := by omega
      let eA : Fin 𝒜.card ≃ {x // x ∈ 𝒜} := (Finset.equivFin 𝒜).symm
      let f : Fin 𝒜.card → ((Fin 7 → ZMod 2) →ₗ[ZMod 2] ZMod 2) := fun idx =>
        { toFun := fun u => ∑ i : Fin 7, u i * (eA idx).1 i
          map_add' := fun u v => by
            simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
          map_smul' := fun c u => by
            simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
              RingHom.id_apply] }
      have hf_min : ∀ u : Fin 7 → ZMod 2, u ≠ 0 → d ≤ codeWeight f u := by
        intro u hu
        have h64_ne := card_hyperplane_complement_v7 hu
        let p_ne : (Fin 7 → ZMod 2) → Prop := fun x => ∑ i : Fin 7, u i * x i ≠ 0
        have hsub_ne : Finset.univ.filter p_ne = P7.filter p_ne := by
          ext x
          simp only [P7, p_ne, Finset.mem_filter, Finset.mem_univ, Finset.mem_erase, true_and, and_true]
          constructor
          · intro hne
            refine ⟨?_, hne⟩
            rintro rfl
            simp at hne
          · exact And.right
        have hP7_union : P7 = 𝒩 ∪ 𝒜 := (Finset.union_sdiff_of_subset h𝒩_sub).symm
        have hdisj : Disjoint 𝒩 𝒜 := Finset.disjoint_sdiff
        have hsplit64 : (𝒩.filter p_ne).card + (𝒜.filter p_ne).card = 64 := by
          rw [← h64_ne, hsub_ne, hP7_union, Finset.filter_union,
            Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
        have hsplit𝒩 :
            (𝒩.filter p_ne).card + (𝒩.filter (fun x => ∑ i : Fin 7, u i * x i = 0)).card =
              𝒩.card := by
          have hc := Finset.card_filter_add_card_filter_not (s := 𝒩) p_ne
          simp only [p_ne, ne_eq, Classical.not_not] at hc
          exact hc
        have ht_u := hinter u hu
        have hwt_eq : codeWeight f u = (𝒜.filter p_ne).card := by
          dsimp [codeWeight]
          apply Finset.card_bij (fun idx _ => (eA idx).1)
          · intro idx hidx
            exact Finset.mem_filter.mpr ⟨(eA idx).2, (Finset.mem_filter.mp hidx).2⟩
          · intro i₁ _ i₂ _ heq
            exact eA.injective (Subtype.ext heq)
          · intro x hx
            obtain ⟨hxA, hxne⟩ := Finset.mem_filter.mp hx
            refine ⟨eA.symm ⟨x, hxA⟩, ?_, by simp⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [f, p_ne, hxne]⟩
        rw [hwt_eq]
        omega
      have hdim7 : Module.finrank (ZMod 2) (Fin 7 → ZMod 2) = 7 := by
        simp
      have hg := binary_griesmer_bound 7 f hdim7 hd1 hf_min
      change griesmerSum7 d ≤ 127 - 𝒩.card
      rw [griesmerSum7_eq_finset_sum]
      omega
  unfold griesmerThreshold7
  let pFind : ℕ → Bool := fun n =>
    if 64 + t ≤ n then true else decide (griesmerSum7 (64 + t - n) ≤ 127 - n)
  have hmem : 𝒩.card ∈ List.range 128 := List.mem_range.mpr h𝒩_le
  cases hfind : (List.range 128).find? pFind with
  | none =>
      exact absurd hpred (List.find?_eq_none.mp hfind 𝒩.card hmem)
  | some m =>
      simp only [Option.getD_some]
      by_contra hlt
      push Not at hlt
      obtain ⟨_, as, bs, hrange_eq, hnot_as⟩ := List.find?_eq_some_iff_append.mp hfind
      have hmem2 : 𝒩.card ∈ as ++ m :: bs := hrange_eq ▸ hmem
      rcases List.mem_append.mp hmem2 with has | hmbs
      · have hf := hnot_as 𝒩.card has
        have hp1 : pFind 𝒩.card = true := hpred
        simp [hp1] at hf
      · rcases List.mem_cons.mp hmbs with rfl | hbs
        · omega
        · -- Show every element of `bs` is `> m` using `List.Pairwise (· < ·) (List.range 128)`!
          have hpw : List.Pairwise (· < ·) (List.range 128) := List.pairwise_lt_range
          rw [hrange_eq, List.pairwise_append] at hpw
          have hgt : m < 𝒩.card := (List.pairwise_cons.mp hpw.2.1).1 𝒩.card hbs
          omega

end TruthMines.Results.BinaryQFanoAlphaBounds
