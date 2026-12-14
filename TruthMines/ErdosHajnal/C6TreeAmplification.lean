/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.ErdosHajnal.C6SupersaturatedWagon

/-!
# Complete-Pair / Pure-Pair Tree Amplification, Exponential `2^(p/2)` Sublinear-Loss Recovery, and Global Constant-Fraction Slice Packing for Single-Forbidden `C_6`

This module addresses the sublinear vertex-shrinkage barrier (`|Z| ≪ |W|`) across single-branch
multiplicative `α`-drops isolated in `C6SupersaturatedWagon.lean` through two complementary global
mechanisms:

1. **Internal Complete-Pair & Two-Color Pure-Pair Tree Amplification (`2^(p/2)` Sublinear-Loss
   Recovery)**
   (`completePairTree_or_completePairFree_subcore`,
   `scaleFree_rpow_sum_ge_of_completePairTree`,
   `purePairTree_amplified_completeBlockade_or_purePairFree_subcore`):
   * In lexicographic-product / hidden-quotient `C_6`-free constructions `H = B₁[H_inner]` (where
     `B₁` is the complement of a triangle-free graph of edge density `p = m^(-ε₁)` on `m^(2 ε₁)`
     vertices and `α(H) = m^(ε₂)` with `ε₂ ≪ ε₁ ≪ 1`), `H` has **no** `(1 / K)`-linear pure pair
     and **no** `(1 / K)`-linear multiplicative `α`-drop, yet stepping into a sublinear slice
     `Z ⊆ W` (`|Z| ≈ p |W|`) exposes an internal binary tree of `(1 / K)`-complete pairs.
   * Choosing `0 < c ≤ Real.log 2 / (2 * Real.log K)` so that `K ^ c ≤ √2` and `2 / K ^ c ≥ √2`,
     every depth-`p` `(1 / K)`-complete-pair tree inside `Z` produces `r = 2 ^ p` pairwise-complete
     blocks `D' : Fin (2 ^ p) → Finset V` inside `W` whose `c`-power sum gains an **exponential
     factor `(√2) ^ p`**:
     `(∑ s : Fin (2 ^ p), |D' s| ^ c) ≥ (√2) ^ p * |Z| ^ c ≥ |W| ^ c` whenever
     `|W| ^ c ≤ (√2) ^ p * |Z| ^ c`, recovering the entire sublinear `(|W| / |Z|) ^ c` loss and
     feeding directly into `subCliqueNum_rpow_of_scaleFree_completeBlockade_or_indepDrop`.
   * Extending to two-color `(1 / K)`-pure-pair trees via `exists_dyadic_pureBlockade_or_fallback`
     at `a_Z < 2 ^ q ≤ 2 * a_Z` eliminates the anticomplete branch and either recovers
     `|W| ^ c ≤ ∑ s, |D' s| ^ c` or isolates a genuinely **`(1 / K)`-pure-pair-free** multiplicative
     `α`-drop subcore `Z' ⊆ Z`.
2. **Global Constant-Fraction (`|W| < 2 * |⋃ Z_j|`) Disjoint Multiplicative-Drop Slice Packing &
   Pure-Pair-Free Union-Drop Closure**
   (`global_halfCovering_mulDrop_packing_of_inducedFree_cycleGraph_six`,
   `hasErdosHajnalProperty_cycleGraph_six_of_halfCovering_sliceUnion_drop`):
   * Iterates `global_supersaturated_dichotomy_of_inducedFree_cycleGraph_six` across `R₀ = W`,
     `R_{j+1} = R_j \ Z_{j+1}` as long as `|W| ≤ 2 * |R_j|` (preserving `4 * a ^ 2 * |R_j| ≤ D ^ 2`
     by monotonicity!) until either a polynomial co-degeneracy clique emerges, an `r`-block
     complete blockade emerges, a constant-fraction (`|W| ≤ 2 * |R_j|`) bounded-`α` remainder
     emerges, or pairwise disjoint multiplicative/deep-drop slices `Z₁, …, Z_M ⊆ W` cover **more
     than half of `W`** (`|W| < 2 * |(⋃ j, Z_j)|`), reducing `HasErdosHajnalProperty (cycleGraph 6)`
     to cross-slice independence growth across `> 1/2`-covering disjoint `(3 / 4)`-drop packings.
-/

@[expose] public section

set_option autoImplicit false

open Finset SimpleGraph

namespace TruthMines.ErdosHajnal

/-! ## Part 1: Complete-Pair & Two-Color Pure-Pair Tree Amplification (`2^(p/2)` Recovery) -/

/-- **Depth-`p` `(1 / K)`-Complete-Pair Tree Extraction vs. `(1 / K)`-Complete-Pair-Free Subcore**:
For every graph `G`, scale `K ≥ 2`, depth `p : ℕ`, and nonempty `Z : Finset V`, **either**:
1. `Z` contains a nonempty `(1 / K)`-complete-pair-free subcore `Z' ⊆ Z` with
   `Z.card ≤ K ^ p * Z'.card`, **or**
2. `Z` contains a `(2 ^ p)`-block complete blockade `D' : Fin (2 ^ p) → Finset V`
   (`IsCompleteBlockade G D'`) such that every block satisfies
   `D' s ⊆ Z ∧ (D' s).Nonempty ∧ Z.card ≤ K ^ p * (D' s).card`. -/
theorem completePairTree_or_completePairFree_subcore
    {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {K : ℕ} (hK : 2 ≤ K) :
    ∀ (p : ℕ) {Z : Finset V}, Z.Nonempty →
      (∃ Z' ⊆ Z, Z'.Nonempty ∧ Z.card ≤ K ^ p * Z'.card ∧
        ¬ ∃ X ⊆ Z', ∃ Y ⊆ Z', Z'.card ≤ K * X.card ∧ Z'.card ≤ K * Y.card ∧
          IsCompletePair G X Y) ∨
      (∃ D' : Fin (2 ^ p) → Finset V,
        (∀ s : Fin (2 ^ p), D' s ⊆ Z ∧ (D' s).Nonempty ∧ Z.card ≤ K ^ p * (D' s).card) ∧
        IsCompleteBlockade G D') := by
  intro p
  induction p with
  | zero =>
    intro Z hZ
    right
    refine ⟨fun _ => Z, fun _ => ⟨Subset.rfl, hZ, by simp⟩, ?_⟩
    intro i j hij
    exact (hij (Fin.ext (by have := i.2; have := j.2; omega))).elim
  | succ p ih =>
    intro Z hZ
    by_cases hsplit : ∃ X ⊆ Z, ∃ Y ⊆ Z,
        Z.card ≤ K * X.card ∧ Z.card ≤ K * Y.card ∧ IsCompletePair G X Y
    · obtain ⟨X, hXZ, Y, hYZ, hZX, hZY, hcompXY⟩ := hsplit
      have hX_ne : X.Nonempty := by
        refine Finset.card_pos.mp ?_
        by_contra h0; have hc0 : X.card = 0 := by omega
        have hZ_pos := hZ.card_pos
        rw [hc0, mul_zero] at hZX; omega
      have hY_ne : Y.Nonempty := by
        refine Finset.card_pos.mp ?_
        by_contra h0; have hc0 : Y.card = 0 := by omega
        have hZ_pos := hZ.card_pos
        rw [hc0, mul_zero] at hZY; omega
      have hscaleX : ∀ {m : ℕ}, X.card ≤ K ^ p * m → Z.card ≤ K ^ (p + 1) * m := by
        intro m hm
        calc
          Z.card ≤ K * X.card := hZX
          _ ≤ K * (K ^ p * m) := Nat.mul_le_mul_left K hm
          _ = K ^ (p + 1) * m := by rw [pow_succ']; ring
      have hscaleY : ∀ {m : ℕ}, Y.card ≤ K ^ p * m → Z.card ≤ K ^ (p + 1) * m := by
        intro m hm
        calc
          Z.card ≤ K * Y.card := hZY
          _ ≤ K * (K ^ p * m) := Nat.mul_le_mul_left K hm
          _ = K ^ (p + 1) * m := by rw [pow_succ']; ring
      rcases ih hX_ne with ⟨Z', hZ'X, hZ'_ne, hXZ', hnoZ'⟩ | ⟨DX, hDX_props, hDX_comp⟩
      · exact Or.inl ⟨Z', hZ'X.trans hXZ, hZ'_ne, hscaleX hXZ', hnoZ'⟩
      · rcases ih hY_ne with ⟨Z', hZ'Y, hZ'_ne, hYZ', hnoZ'⟩ | ⟨DY, hDY_props, hDY_comp⟩
        · exact Or.inl ⟨Z', hZ'Y.trans hYZ, hZ'_ne, hscaleY hYZ', hnoZ'⟩
        · right
          let outer : Fin 2 → Finset V := fun r => if r.1 = 0 then X else Y
          let inner : Fin 2 → Fin (2 ^ p) → Finset V :=
            fun r j => if r.1 = 0 then DX j else DY j
          have houter_comp : IsCompleteBlockade G outer := by
            intro r₁ r₂ hne
            fin_cases r₁ <;> fin_cases r₂ <;> try contradiction
            · simpa [outer] using hcompXY
            · exact ⟨hcompXY.1.symm, fun b hb a ha => (hcompXY.2 a ha b hb).symm⟩
          have hinner_sub : ∀ (r : Fin 2) (j : Fin (2 ^ p)), inner r j ⊆ outer r := by
            intro r j
            fin_cases r
            · exact (hDX_props j).1
            · exact (hDY_props j).1
          have hinner_comp : ∀ r : Fin 2, IsCompleteBlockade G (inner r) := by
            intro r
            fin_cases r
            · exact hDX_comp
            · exact hDY_comp
          obtain ⟨F₀, hF₀_rep, _, hF₀_comp⟩ :=
            exists_flattened_completeBlockade (Nat.pos_of_ne_zero (by positivity))
              houter_comp hinner_sub hinner_comp
          let e : Fin (2 ^ (p + 1)) ≃ Fin (2 * 2 ^ p) := finCongr (by rw [pow_succ'])
          let D' : Fin (2 ^ (p + 1)) → Finset V := fun idx => F₀ (e idx)
          refine ⟨D', fun idx => ?_, fun i₁ i₂ hne =>
            hF₀_comp (e i₁) (e i₂) (fun h => hne (e.injective h))⟩
          obtain ⟨r, j, hrj⟩ := hF₀_rep (e idx)
          change F₀ (e idx) ⊆ Z ∧ (F₀ (e idx)).Nonempty ∧
            Z.card ≤ K ^ (p + 1) * (F₀ (e idx)).card
          rw [hrj]
          fin_cases r
          · dsimp only [inner]; simp only [↓reduceIte]
            exact ⟨(hDX_props j).1.trans hXZ, (hDX_props j).2.1, hscaleX (hDX_props j).2.2⟩
          · dsimp only [inner]; simp only [Nat.one_ne_zero, ↓reduceIte]
            exact ⟨(hDY_props j).1.trans hYZ, (hDY_props j).2.1, hscaleY (hDY_props j).2.2⟩
    · left
      have h1 : 1 ≤ K ^ (p + 1) := Nat.one_le_pow _ K (by omega)
      exact ⟨Z, Subset.rfl, hZ, Nat.le_mul_of_pos_left Z.card h1, hsplit⟩

/-- **Exponential `2 ^ (p / 2)` Scale-Free Potential Recovery Lemma**:
Let `K ≥ 2` and `0 < c ≤ Real.log 2 / (2 * Real.log (K : ℝ))` (so `(K : ℝ) ^ (2 * c) ≤ 2`).
Whenever a family `D' : Fin (2 ^ p) → Finset V` satisfies `Z.card ≤ K ^ p * (D' s).card` for all
`s : Fin (2 ^ p)` and `(W.card : ℝ) ^ (2 * c) ≤ (2 : ℝ) ^ p * (Z.card : ℝ) ^ (2 * c)`, we have
`(W.card : ℝ) ^ c ≤ ∑ s : Fin (2 ^ p), ((D' s).card : ℝ) ^ c`. -/
theorem scaleFree_rpow_sum_ge_of_completePairTree
    {V : Type*} {K p : ℕ} (hK : 2 ≤ K)
    {c : ℝ} (hc_pos : 0 < c) (hc_le : c ≤ Real.log 2 / (2 * Real.log (K : ℝ)))
    {W Z : Finset V} {D' : Fin (2 ^ p) → Finset V}
    (hD'_size : ∀ s : Fin (2 ^ p), Z.card ≤ K ^ p * (D' s).card)
    (hdepth : (W.card : ℝ) ^ (2 * c) ≤ (2 : ℝ) ^ p * (Z.card : ℝ) ^ (2 * c)) :
    (W.card : ℝ) ^ c ≤ ∑ s : Fin (2 ^ p), ((D' s).card : ℝ) ^ c := by
  have hK_gt1 : (1 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 1 < K)
  have hlogK_pos : 0 < Real.log (K : ℝ) := Real.log_pos hK_gt1
  have h2c_le : 2 * c ≤ Real.log 2 / Real.log (K : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hc_le (by norm_num : (0 : ℝ) ≤ 2)
    have hrew : 2 * (Real.log 2 / (2 * Real.log (K : ℝ))) = Real.log 2 / Real.log (K : ℝ) := by
      field_simp [hlogK_pos.ne']
    rwa [hrew] at h1
  have hK2c_le2 : (K : ℝ) ^ (2 * c) ≤ 2 := by
    calc
      (K : ℝ) ^ (2 * c) ≤ (K : ℝ) ^ (Real.log 2 / Real.log (K : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hK_gt1.le h2c_le
      _ = 2 := by
        rw [Real.rpow_def_of_pos (by positivity),
          mul_div_cancel₀ _ hlogK_pos.ne', Real.exp_log (by norm_num)]
  have hKp_sq : (((K ^ p : ℕ) : ℝ) ^ c) ^ 2 ≤ (2 : ℝ) ^ p := by
    have h1 : (((K ^ p : ℕ) : ℝ) ^ c) ^ 2 = ((K : ℝ) ^ (2 * c)) ^ p := by
      push_cast
      rw [← Real.rpow_natCast (((K : ℝ) ^ p) ^ c) 2, ← Real.rpow_natCast (K : ℝ) p,
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast ((K : ℝ) ^ (2 * c)) p, ← Real.rpow_mul (by positivity)]
      congr 1
      push_cast
      ring
    rw [h1]
    exact pow_le_pow_left₀ (by positivity) hK2c_le2 p
  have hpt_W : ∀ s : Fin (2 ^ p), (W.card : ℝ) ^ c ≤ (2 : ℝ) ^ p * ((D' s).card : ℝ) ^ c := by
    intro s
    have hZ_le_s : (Z.card : ℝ) ^ c ≤ ((K ^ p : ℕ) : ℝ) ^ c * ((D' s).card : ℝ) ^ c := by
      have hnat : (Z.card : ℝ) ≤ ((K ^ p : ℕ) : ℝ) * ((D' s).card : ℝ) := by
        exact_mod_cast hD'_size s
      calc
        (Z.card : ℝ) ^ c ≤ (((K ^ p : ℕ) : ℝ) * ((D' s).card : ℝ)) ^ c :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hnat hc_pos.le
        _ = ((K ^ p : ℕ) : ℝ) ^ c * ((D' s).card : ℝ) ^ c :=
          Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hW_sq : ((W.card : ℝ) ^ c) ^ 2 ≤ ((2 : ℝ) ^ p * ((D' s).card : ℝ) ^ c) ^ 2 := by
      have hWc2 : ((W.card : ℝ) ^ c) ^ 2 = (W.card : ℝ) ^ (2 * c) := by
        rw [← Real.rpow_natCast ((W.card : ℝ) ^ c) 2, ← Real.rpow_mul (Nat.cast_nonneg _)]
        congr 1; push_cast; ring
      have hZc2 : (Z.card : ℝ) ^ (2 * c) = ((Z.card : ℝ) ^ c) ^ 2 := by
        rw [← Real.rpow_natCast ((Z.card : ℝ) ^ c) 2, ← Real.rpow_mul (Nat.cast_nonneg _)]
        congr 1; push_cast; ring
      calc
        ((W.card : ℝ) ^ c) ^ 2 = (W.card : ℝ) ^ (2 * c) := hWc2
        _ ≤ (2 : ℝ) ^ p * ((Z.card : ℝ) ^ c) ^ 2 := by rwa [← hZc2]
        _ ≤ (2 : ℝ) ^ p * (((K ^ p : ℕ) : ℝ) ^ c * ((D' s).card : ℝ) ^ c) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hZ_le_s 2) (by positivity)
        _ = (2 : ℝ) ^ p * ((((K ^ p : ℕ) : ℝ) ^ c) ^ 2 * (((D' s).card : ℝ) ^ c) ^ 2) := by ring
        _ ≤ (2 : ℝ) ^ p * ((2 : ℝ) ^ p * (((D' s).card : ℝ) ^ c) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hKp_sq (by positivity)) (by positivity)
        _ = ((2 : ℝ) ^ p * ((D' s).card : ℝ) ^ c) ^ 2 := by ring
    exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by rw [← sq, ← sq]; exact hW_sq)
  have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  have hsum_mul : (2 : ℝ) ^ p * (W.card : ℝ) ^ c ≤
      (2 : ℝ) ^ p * ∑ s : Fin (2 ^ p), ((D' s).card : ℝ) ^ c := by
    calc
      (2 : ℝ) ^ p * (W.card : ℝ) ^ c
          = ∑ _s : Fin (2 ^ p), (W.card : ℝ) ^ c := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
              Nat.cast_ofNat]
      _ ≤ ∑ s : Fin (2 ^ p), (2 : ℝ) ^ p * ((D' s).card : ℝ) ^ c :=
        Finset.sum_le_sum (fun s _ => hpt_W s)
      _ = (2 : ℝ) ^ p * ∑ s : Fin (2 ^ p), ((D' s).card : ℝ) ^ c := by
        rw [← Finset.mul_sum]
  exact le_of_mul_le_mul_left hsum_mul h2p_pos

/-- **Two-Color Dyadic Pure-Pair Tree Amplification on Bounded-`α` Sublinear Slices**:
Let `G` be any finite graph, `K ≥ 2`, `0 < c ≤ Real.log 2 / (2 * Real.log (K : ℝ))`, and let
`Z ⊆ W` be nonempty with `subIndepNum G Z ≤ a_Z` (`1 ≤ a_Z`). For any target complete-tree depth
`1 ≤ p` satisfying `(W.card : ℝ) ^ (2 * c) * (2 * (a_Z : ℝ)) ≤ (2 : ℝ) ^ p * (Z.card : ℝ) ^ (2 * c)`,
running two-color `(1 / K)`-pure-pair splitting inside `Z` eliminates the anticomplete branch and
produces **either**:
1. **Amplified `(2 ^ p)`-Block Complete Blockade Recovering `(W.card : ℝ) ^ c`**:
   there exists `D' : Fin (2 ^ p) → Finset V` inside `Z ⊆ W` (`2 ≤ 2 ^ p`, `IsCompleteBlockade G D'`,
   all blocks nonempty) such that `(W.card : ℝ) ^ c ≤ ∑ s : Fin (2 ^ p), ((D' s).card : ℝ) ^ c`, **or**
2. **Genuine `(1 / K)`-Pure-Pair-Free Subcore Inside `Z`**:
   there exist `q : ℕ` (`2 ^ q ≤ 2 * a_Z`) and a nonempty `Z' ⊆ Z` (`Z.card ≤ K ^ (p + q) * Z'.card`,
   `subIndepNum G Z' ≤ subIndepNum G Z`) that contains **no** `(1 / K)`-linear pure pair. -/
theorem purePairTree_amplified_completeBlockade_or_purePairFree_subcore
    {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {K p a_Z : ℕ} (hK : 2 ≤ K) (hp : 1 ≤ p) (ha_Z : 1 ≤ a_Z)
    {c : ℝ} (hc_pos : 0 < c) (hc_le : c ≤ Real.log 2 / (2 * Real.log (K : ℝ)))
    {W Z : Finset V} (hZW : Z ⊆ W) (hZ_ne : Z.Nonempty)
    (hZ_ind : subIndepNum G Z ≤ a_Z)
    (hdepth : (W.card : ℝ) ^ (2 * c) * (2 * (a_Z : ℝ)) ≤
      (2 : ℝ) ^ p * (Z.card : ℝ) ^ (2 * c)) :
    (∃ D' : Fin (2 ^ p) → Finset V,
      2 ≤ 2 ^ p ∧
      (∀ s : Fin (2 ^ p), D' s ⊆ W ∧ (D' s).Nonempty) ∧
      IsCompleteBlockade G D' ∧
      (W.card : ℝ) ^ c ≤ ∑ s : Fin (2 ^ p), ((D' s).card : ℝ) ^ c) ∨
    (∃ (q : ℕ) (Z' : Finset V),
      2 ^ q ≤ 2 * a_Z ∧
      Z' ⊆ Z ∧
      Z'.Nonempty ∧
      Z.card ≤ K ^ (p + q) * Z'.card ∧
      subIndepNum G Z' ≤ subIndepNum G Z ∧
      ¬ ∃ X ⊆ Z', ∃ Y ⊆ Z', Z'.card ≤ K * X.card ∧ Z'.card ≤ K * Y.card ∧
        IsPurePair G X Y) := by
  obtain ⟨q, hgt_q, hle_2a⟩ := exists_pow_two_gt_and_le_two_mul ha_Z
  let P_noPure : Finset V → Prop := fun U =>
    ¬ ∃ X ⊆ U, ∃ Y ⊆ U, U.card ≤ K * X.card ∧ U.card ≤ K * Y.card ∧ IsPurePair G X Y
  have htaut : ∀ U ⊆ Z, U.Nonempty → Z.card ≤ K ^ (p + q) * U.card →
      P_noPure U ∨
      ∃ A ⊆ U, ∃ B ⊆ U, A.Nonempty ∧ B.Nonempty ∧
        U.card ≤ K * A.card ∧ U.card ≤ K * B.card ∧ IsPurePair G A B := by
    intro U _ hU_ne _
    by_cases hP : P_noPure U
    · exact Or.inl hP
    · right
      dsimp only [P_noPure] at hP
      push Not at hP
      obtain ⟨A, hAU, B, hBU, hUA, hUB, hpure⟩ := hP
      have hA_ne : A.Nonempty := by
        refine Finset.card_pos.mp ?_
        by_contra h0; have hc0 : A.card = 0 := by omega
        have := hU_ne.card_pos; rw [hc0, mul_zero] at hUA; omega
      have hB_ne : B.Nonempty := by
        refine Finset.card_pos.mp ?_
        by_contra h0; have hc0 : B.card = 0 := by omega
        have := hU_ne.card_pos; rw [hc0, mul_zero] at hUB; omega
      exact ⟨A, hAU, B, hBU, hA_ne, hB_ne, hUA, hUB, hpure⟩
  rcases exists_dyadic_pureBlockade_or_fallback hK P_noPure p q hZ_ne htaut with
    ⟨Z', hZ'Z, hZ'_ne, hZZ', hnoPureZ'⟩ |
    ⟨D', hD'_props, hD'_comp⟩ |
    ⟨F_anti, hF_anti_props, hF_anti⟩
  · exact Or.inr ⟨q, Z', hle_2a, hZ'Z, hZ'_ne, hZZ', subIndepNum_mono hZ'Z, hnoPureZ'⟩
  · left
    have h2_le_2p : 2 ≤ 2 ^ p := by
      calc
        2 = 2 ^ 1 := by ring
        _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
    -- Verify `(W.card : ℝ) ^ c ≤ ∑ s, ((D' s).card : ℝ) ^ c`
    have hK_gt1 : (1 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 1 < K)
    have hlogK_pos : 0 < Real.log (K : ℝ) := Real.log_pos hK_gt1
    have h2c_le : 2 * c ≤ Real.log 2 / Real.log (K : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hc_le (by norm_num : (0 : ℝ) ≤ 2)
      have hrew : 2 * (Real.log 2 / (2 * Real.log (K : ℝ))) = Real.log 2 / Real.log (K : ℝ) := by
        field_simp [hlogK_pos.ne']
      rwa [hrew] at h1
    have hK2c_le2 : (K : ℝ) ^ (2 * c) ≤ 2 := by
      calc
        (K : ℝ) ^ (2 * c) ≤ (K : ℝ) ^ (Real.log 2 / Real.log (K : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hK_gt1.le h2c_le
        _ = 2 := by
          rw [Real.rpow_def_of_pos (by positivity),
            mul_div_cancel₀ _ hlogK_pos.ne', Real.exp_log (by norm_num)]
    have hKpq_sq : (((K ^ (p + q) : ℕ) : ℝ) ^ c) ^ 2 ≤ (2 : ℝ) ^ p * (2 * (a_Z : ℝ)) := by
      have hid : (((K ^ (p + q) : ℕ) : ℝ) ^ c) ^ 2 = ((K : ℝ) ^ (2 * c)) ^ (p + q) := by
        push_cast
        rw [← Real.rpow_natCast (((K : ℝ) ^ (p + q)) ^ c) 2,
          ← Real.rpow_natCast (K : ℝ) (p + q),
          ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
          ← Real.rpow_natCast ((K : ℝ) ^ (2 * c)) (p + q),
          ← Real.rpow_mul (by positivity)]
        congr 1; push_cast; ring
      rw [hid, pow_add]
      have h2q_r : (2 : ℝ) ^ q ≤ 2 * (a_Z : ℝ) := by exact_mod_cast hle_2a
      calc
        ((K : ℝ) ^ (2 * c)) ^ p * ((K : ℝ) ^ (2 * c)) ^ q
            ≤ (2 : ℝ) ^ p * (2 : ℝ) ^ q :=
              mul_le_mul (pow_le_pow_left₀ (by positivity) hK2c_le2 p)
                (pow_le_pow_left₀ (by positivity) hK2c_le2 q) (by positivity) (by positivity)
        _ ≤ (2 : ℝ) ^ p * (2 * (a_Z : ℝ)) :=
          mul_le_mul_of_nonneg_left h2q_r (by positivity)
    have h2a_pos : (0 : ℝ) < 2 * (a_Z : ℝ) := by positivity
    have hpt_W : ∀ s : Fin (2 ^ p), (W.card : ℝ) ^ c ≤ (2 : ℝ) ^ p * ((D' s).card : ℝ) ^ c := by
      intro s
      have hZ_le_s : (Z.card : ℝ) ^ c ≤ ((K ^ (p + q) : ℕ) : ℝ) ^ c * ((D' s).card : ℝ) ^ c := by
        have hnat : (Z.card : ℝ) ≤ ((K ^ (p + q) : ℕ) : ℝ) * ((D' s).card : ℝ) := by
          exact_mod_cast (hD'_props s).2.2
        calc
          (Z.card : ℝ) ^ c ≤ (((K ^ (p + q) : ℕ) : ℝ) * ((D' s).card : ℝ)) ^ c :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hnat hc_pos.le
          _ = ((K ^ (p + q) : ℕ) : ℝ) ^ c * ((D' s).card : ℝ) ^ c :=
            Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hWc2 : ((W.card : ℝ) ^ c) ^ 2 = (W.card : ℝ) ^ (2 * c) := by
        rw [← Real.rpow_natCast ((W.card : ℝ) ^ c) 2, ← Real.rpow_mul (Nat.cast_nonneg _)]
        congr 1; push_cast; ring
      have hZc2 : (Z.card : ℝ) ^ (2 * c) = ((Z.card : ℝ) ^ c) ^ 2 := by
        rw [← Real.rpow_natCast ((Z.card : ℝ) ^ c) 2, ← Real.rpow_mul (Nat.cast_nonneg _)]
        congr 1; push_cast; ring
      have hmul_sq : (2 * (a_Z : ℝ)) * ((W.card : ℝ) ^ c) ^ 2 ≤
          (2 * (a_Z : ℝ)) * ((2 : ℝ) ^ p * ((D' s).card : ℝ) ^ c) ^ 2 := by
        calc
          (2 * (a_Z : ℝ)) * ((W.card : ℝ) ^ c) ^ 2
              = (W.card : ℝ) ^ (2 * c) * (2 * (a_Z : ℝ)) := by rw [hWc2]; ring
          _ ≤ (2 : ℝ) ^ p * ((Z.card : ℝ) ^ c) ^ 2 := by rwa [← hZc2]
          _ ≤ (2 : ℝ) ^ p * (((K ^ (p + q) : ℕ) : ℝ) ^ c * ((D' s).card : ℝ) ^ c) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) hZ_le_s 2) (by positivity)
          _ = (2 : ℝ) ^ p * ((((K ^ (p + q) : ℕ) : ℝ) ^ c) ^ 2 * (((D' s).card : ℝ) ^ c) ^ 2) := by
            ring
          _ ≤ (2 : ℝ) ^ p * (((2 : ℝ) ^ p * (2 * (a_Z : ℝ))) * (((D' s).card : ℝ) ^ c) ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hKpq_sq (by positivity)) (by positivity)
          _ = (2 * (a_Z : ℝ)) * ((2 : ℝ) ^ p * ((D' s).card : ℝ) ^ c) ^ 2 := by ring
      have hW_sq := le_of_mul_le_mul_left hmul_sq h2a_pos
      exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by rw [← sq, ← sq]; exact hW_sq)
    have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
    have hsum_mul : (2 : ℝ) ^ p * (W.card : ℝ) ^ c ≤
        (2 : ℝ) ^ p * ∑ s : Fin (2 ^ p), ((D' s).card : ℝ) ^ c := by
      calc
        (2 : ℝ) ^ p * (W.card : ℝ) ^ c
            = ∑ _s : Fin (2 ^ p), (W.card : ℝ) ^ c := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
                Nat.cast_ofNat]
        _ ≤ ∑ s : Fin (2 ^ p), (2 : ℝ) ^ p * ((D' s).card : ℝ) ^ c :=
          Finset.sum_le_sum (fun s _ => hpt_W s)
        _ = (2 : ℝ) ^ p * ∑ s : Fin (2 ^ p), ((D' s).card : ℝ) ^ c := by rw [← Finset.mul_sum]
    exact ⟨D', h2_le_2p, fun s => ⟨(hD'_props s).1.trans hZW, (hD'_props s).2.1⟩,
      hD'_comp, le_of_mul_le_mul_left hsum_mul h2p_pos⟩
  · -- Anticomplete blockade of length `2 ^ q > a_Z ≥ subIndepNum G Z` is impossible!
    exfalso
    have hF_ind_ex : ∀ j : Fin (2 ^ q),
        ∃ I_j ⊆ F_anti j, G.IsIndepSet (I_j : Set V) ∧ I_j.card = 1 := by
      intro j
      obtain ⟨v, hv⟩ := (hF_anti_props j).2.1
      exact ⟨{v}, Finset.singleton_subset_iff.mpr hv, by simp, by simp⟩
    choose I_sub hI_sub hI_ind hI_card using hF_ind_ex
    let I_all : Finset V := Finset.univ.biUnion I_sub
    have hdisj : ((Finset.univ : Finset (Fin (2 ^ q))) : Set (Fin (2 ^ q))).PairwiseDisjoint I_sub :=
      fun j₁ _ j₂ _ hne => (hF_anti j₁ j₂ hne).1.mono (hI_sub j₁) (hI_sub j₂)
    have hI_all_card : I_all.card = 2 ^ q := by
      rw [Finset.card_biUnion hdisj]
      simp [hI_card]
    have hI_all_Z : I_all ⊆ Z :=
      Finset.biUnion_subset.mpr (fun j _ => (hI_sub j).trans (hF_anti_props j).1)
    have hI_all_ind : G.IsIndepSet (I_all : Set V) := by
      intro x hx y hy hxy
      rw [Finset.mem_coe] at hx hy
      obtain ⟨j₁, _, hxj₁⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨j₂, _, hyj₂⟩ := Finset.mem_biUnion.mp hy
      by_cases hj : j₁ = j₂
      · subst hj; exact (hI_ind j₁) hxj₁ hyj₂ hxy
      · exact (hF_anti j₁ j₂ hj).2 x (hI_sub j₁ hxj₁) y (hI_sub j₂ hyj₂)
    have h2q_le : 2 ^ q ≤ subIndepNum G Z := by
      rw [← hI_all_card]
      exact card_le_subIndepNum_of_subset hI_all_Z hI_all_ind
    omega

/-! ## Part 2: Global Constant-Fraction (`> |W| / 2`) Disjoint Multiplicative/Deep-Drop Slice Packing -/

/-- **Global `> 1/2`-Covering Disjoint Slice Packing vs. Co-Degeneracy Clique / `r`-Block Complete Blockade**:
Let `G` satisfy `InducedFree (cycleGraph 6) G`, and let `W : Finset V` be nonempty with
`subIndepNum G W ≤ a` (`1 ≤ a`). For any core non-degree threshold `D` satisfying `2 * a ≤ D` and
`4 * a ^ 2 * W.card ≤ D ^ 2`, any co-degree cutoff `2 ≤ d₀`, and any target block count `1 ≤ r`,
iterating `global_supersaturated_dichotomy_of_inducedFree_cycleGraph_six` across `W \ ⋃_{i ≤ j} Z_i`
until fewer than `W.card / 2` vertices remain proves that **at least one** of the following four
global outcomes holds unconditionally on `W`:
1. **Co-Degeneracy Polynomial Clique**: `W.card ≤ 4 * (D + 1) * subCliqueNum G W`,
2. **Constant-Fraction (`K = 2`) Small-`α` Remainder**:
   there exists `R ⊆ W` with `W.card ≤ 2 * R.card` and `subIndepNum G R < 16 * (d₀ - 1) ^ 2 * r`
   (an immediate `(1 / 2)`-linear `(1 / 2)`-multiplicative `α`-drop whenever
   `32 * (d₀ - 1) ^ 2 * r ≤ subIndepNum G W`!),
3. **Coalesced `r`-Block Complete Blockade in `W`**:
   there exist `Δ ≥ 1`, `1 ≤ d < d₀`, and `X : Fin r → Finset V` inside `W` with
   `D ^ 3 ≤ 16 * a ^ 3 * W.card ^ 2 * Δ`, `IsCompleteBlockade G X`, and
   `∀ s, Δ ≤ (X s).card ∧ subIndepNum G (X s) + d ≤ subIndepNum G W`, **or**
4. **Global `> 1/2`-Covering Disjoint Packing of Multiplicative/Deep-Drop Slices**:
   there exist `M : ℕ` (`1 ≤ M`) and pairwise-disjoint nonempty slices `Z : Fin M → Finset V`
   inside `W` covering **more than half of `W`** (`W.card < 2 * (Finset.univ.biUnion Z).card`)
   such that every slice `Z j` satisfies
   `D ^ 3 ≤ 64 * a ^ 3 * (Nat.log 2 W.card + 1) * W.card ^ 2 * (Z j).card` **and**
   `(2 * subIndepNum G (Z j) ≤ subIndepNum G W ∨ subIndepNum G (Z j) + d₀ ≤ subIndepNum G W)`. -/
theorem global_halfCovering_mulDrop_packing_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W : Finset V} (hW_ne : W.Nonempty)
    {a D d₀ r : ℕ} (ha_pos : 1 ≤ a) (hW_ind : subIndepNum G W ≤ a)
    (h2a_le_D : 2 * a ≤ D) (h4a2W_le_D2 : 4 * a ^ 2 * W.card ≤ D ^ 2)
    (hd₀_ge2 : 2 ≤ d₀) (hr_pos : 1 ≤ r) :
    W.card ≤ 4 * (D + 1) * subCliqueNum G W ∨
    (∃ R ⊆ W, W.card ≤ 2 * R.card ∧ subIndepNum G R < 16 * (d₀ - 1) ^ 2 * r) ∨
    (∃ (Δ d : ℕ) (X : Fin r → Finset V),
      1 ≤ Δ ∧ D ^ 3 ≤ 16 * a ^ 3 * W.card ^ 2 * Δ ∧
      1 ≤ d ∧ d < d₀ ∧
      (∀ s : Fin r, X s ⊆ W ∧ Δ ≤ (X s).card ∧ subIndepNum G (X s) + d ≤ subIndepNum G W) ∧
      IsCompleteBlockade G X) ∨
    (∃ (M : ℕ) (Z : Fin M → Finset V),
      1 ≤ M ∧
      ((Finset.univ : Finset (Fin M)) : Set (Fin M)).PairwiseDisjoint Z ∧
      W.card < 2 * (Finset.univ.biUnion Z).card ∧
      ∀ j : Fin M,
        Z j ⊆ W ∧ (Z j).Nonempty ∧
        D ^ 3 ≤ 64 * a ^ 3 * (Nat.log 2 W.card + 1) * W.card ^ 2 * (Z j).card ∧
        (2 * subIndepNum G (Z j) ≤ subIndepNum G W ∨
          subIndepNum G (Z j) + d₀ ≤ subIndepNum G W)) := by
  have hW_pos : 1 ≤ W.card := hW_ne.card_pos
  have hD_pos : 1 ≤ D := by omega
  -- Strong induction on the remaining uncovered set `R ⊆ W`
  have hpack : ∀ (n : ℕ) (R : Finset V), R.card = n → R ⊆ W →
      W.card ≤ 4 * (D + 1) * subCliqueNum G W ∨
      (∃ R' ⊆ W, W.card ≤ 2 * R'.card ∧ subIndepNum G R' < 16 * (d₀ - 1) ^ 2 * r) ∨
      (∃ (Δ d : ℕ) (X : Fin r → Finset V),
        1 ≤ Δ ∧ D ^ 3 ≤ 16 * a ^ 3 * W.card ^ 2 * Δ ∧
        1 ≤ d ∧ d < d₀ ∧
        (∀ s : Fin r, X s ⊆ W ∧ Δ ≤ (X s).card ∧ subIndepNum G (X s) + d ≤ subIndepNum G W) ∧
        IsCompleteBlockade G X) ∨
      (∃ (M : ℕ) (Z : Fin M → Finset V),
        ((Finset.univ : Finset (Fin M)) : Set (Fin M)).PairwiseDisjoint Z ∧
        (∀ j : Fin M,
          Z j ⊆ R ∧ (Z j).Nonempty ∧
          D ^ 3 ≤ 64 * a ^ 3 * (Nat.log 2 W.card + 1) * W.card ^ 2 * (Z j).card ∧
          (2 * subIndepNum G (Z j) ≤ subIndepNum G W ∨
            subIndepNum G (Z j) + d₀ ≤ subIndepNum G W)) ∧
        2 * (R \ Finset.univ.biUnion Z).card < W.card) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro R hRn hRW
      by_cases hR_large : W.card ≤ 2 * R.card
      · have hR_ne : R.Nonempty := Finset.card_pos.mp (by omega)
        have hR_le_W : R.card ≤ W.card := Finset.card_le_card hRW
        have hR_ind : subIndepNum G R ≤ a := (subIndepNum_mono hRW).trans hW_ind
        have h4a2R : 4 * a ^ 2 * R.card ≤ D ^ 2 :=
          (Nat.mul_le_mul_left (4 * a ^ 2) hR_le_W).trans h4a2W_le_D2
        -- Helper to append one slice `Z₀ ⊆ R` and recurse on `R \ Z₀`
        have hstep_slice :
            ∀ (Z₀ : Finset V), Z₀ ⊆ R → Z₀.Nonempty →
              D ^ 3 ≤ 64 * a ^ 3 * (Nat.log 2 W.card + 1) * W.card ^ 2 * Z₀.card →
              (2 * subIndepNum G Z₀ ≤ subIndepNum G W ∨
                subIndepNum G Z₀ + d₀ ≤ subIndepNum G W) →
              W.card ≤ 4 * (D + 1) * subCliqueNum G W ∨
              (∃ R' ⊆ W, W.card ≤ 2 * R'.card ∧ subIndepNum G R' < 16 * (d₀ - 1) ^ 2 * r) ∨
              (∃ (Δ d : ℕ) (X : Fin r → Finset V),
                1 ≤ Δ ∧ D ^ 3 ≤ 16 * a ^ 3 * W.card ^ 2 * Δ ∧
                1 ≤ d ∧ d < d₀ ∧
                (∀ s : Fin r, X s ⊆ W ∧ Δ ≤ (X s).card ∧
                  subIndepNum G (X s) + d ≤ subIndepNum G W) ∧
                IsCompleteBlockade G X) ∨
              (∃ (M : ℕ) (Z : Fin M → Finset V),
                ((Finset.univ : Finset (Fin M)) : Set (Fin M)).PairwiseDisjoint Z ∧
                (∀ j : Fin M,
                  Z j ⊆ R ∧ (Z j).Nonempty ∧
                  D ^ 3 ≤ 64 * a ^ 3 * (Nat.log 2 W.card + 1) * W.card ^ 2 * (Z j).card ∧
                  (2 * subIndepNum G (Z j) ≤ subIndepNum G W ∨
                    subIndepNum G (Z j) + d₀ ≤ subIndepNum G W)) ∧
                2 * (R \ Finset.univ.biUnion Z).card < W.card) := by
          intro Z₀ hZ₀R hZ₀_ne hZ₀_size hZ₀_drop
          let R₁ := R \ Z₀
          have hR₁_lt : R₁.card < n := by
            rw [← hRn]
            obtain ⟨z₀, hz₀⟩ := hZ₀_ne
            refine Finset.card_lt_card ⟨Finset.sdiff_subset, fun hsub => ?_⟩
            exact (Finset.mem_sdiff.mp (hsub (hZ₀R hz₀))).2 hz₀
          rcases ih R₁.card hR₁_lt R₁ rfl (Finset.sdiff_subset.trans hRW) with
            h1 | h2 | h3 | ⟨M, Z_tail, hdisj_tail, hprops_tail, hrem_lt⟩
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (Or.inl h3))
          · right; right; right
            let Z_all : Fin (M + 1) → Finset V := Fin.cases Z₀ Z_tail
            have hdisj_head : ∀ j : Fin M, Disjoint Z₀ (Z_tail j) := by
              intro j
              refine Finset.disjoint_left.mpr (fun x hx0 hxj => ?_)
              exact (Finset.mem_sdiff.mp ((hprops_tail j).1 hxj)).2 hx0
            have hdisj_all :
                ((Finset.univ : Finset (Fin (M + 1))) : Set (Fin (M + 1))).PairwiseDisjoint Z_all := by
              intro i₁ _ i₂ _ hne
              rw [Function.onFun]
              revert hne
              refine Fin.cases ?_ (fun j₁ => ?_) i₁
              · refine Fin.cases (fun h => (h rfl).elim) (fun j₂ _ => hdisj_head j₂) i₂
              · refine Fin.cases (fun _ => (hdisj_head j₁).symm) (fun j₂ hne12 => ?_) i₂
                exact hdisj_tail (Finset.mem_univ _) (Finset.mem_univ _)
                  (fun h => hne12 (congr_arg Fin.succ h))
            have hprops_all : ∀ idx : Fin (M + 1),
                Z_all idx ⊆ R ∧ (Z_all idx).Nonempty ∧
                D ^ 3 ≤ 64 * a ^ 3 * (Nat.log 2 W.card + 1) * W.card ^ 2 * (Z_all idx).card ∧
                (2 * subIndepNum G (Z_all idx) ≤ subIndepNum G W ∨
                  subIndepNum G (Z_all idx) + d₀ ≤ subIndepNum G W) := by
              intro idx
              refine Fin.cases ?_ (fun j => ?_) idx
              · exact ⟨hZ₀R, hZ₀_ne, hZ₀_size, hZ₀_drop⟩
              · exact ⟨((hprops_tail j).1).trans Finset.sdiff_subset,
                  (hprops_tail j).2.1, (hprops_tail j).2.2.1, (hprops_tail j).2.2.2⟩
            have hsdiff_eq : R \ Finset.univ.biUnion Z_all = R₁ \ Finset.univ.biUnion Z_tail := by
              ext x
              simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and, R₁]
              constructor
              · rintro ⟨hxR, hnot_all⟩
                refine ⟨⟨hxR, fun hx0 => hnot_all ⟨0, hx0⟩⟩, fun ⟨j, hxj⟩ => hnot_all ⟨j.succ, hxj⟩⟩
              · rintro ⟨⟨hxR, hnot0⟩, hnot_tail⟩
                refine ⟨hxR, ?_⟩
                rintro ⟨idx, hx_idx⟩
                refine Fin.cases (fun h => hnot0 h) (fun j h => hnot_tail ⟨j, h⟩) idx hx_idx
            rw [← hsdiff_eq] at hrem_lt
            exact ⟨M + 1, Z_all, hdisj_all, hprops_all, hrem_lt⟩
        rcases global_supersaturated_dichotomy_of_inducedFree_cycleGraph_six
          hfree hR_ne ha_pos hR_ind h2a_le_D h4a2R hd₀_ge2 hr_pos with
          hcl_R | ⟨A_star, hA_star_R, hA_star_ne, hA_star_size, hA_star_drop⟩ |
          hR_small | ⟨Δ, hΔ_pos, hD3_Δ, hblock_or_Z⟩
        · left
          have hcl_RW : subCliqueNum G R ≤ subCliqueNum G W := subCliqueNum_mono hRW
          calc
            W.card ≤ 2 * R.card := hR_large
            _ ≤ 2 * (2 * (D + 1) * subCliqueNum G R) := Nat.mul_le_mul_left 2 hcl_R
            _ ≤ 2 * (2 * (D + 1) * subCliqueNum G W) :=
              Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hcl_RW)
            _ = 4 * (D + 1) * subCliqueNum G W := by ring
        · refine hstep_slice A_star hA_star_R hA_star_ne ?_
            (Or.inl (hA_star_drop.trans (subIndepNum_mono hRW)))
          have hlog_mono : Nat.log 2 R.card + 1 ≤ Nat.log 2 W.card + 1 :=
            Nat.add_le_add_right (Nat.log_mono_right hR_le_W) 1
          have hR2_le : R.card ^ 2 ≤ W.card ^ 2 := Nat.pow_le_pow_left hR_le_W 2
          calc
            D ^ 3 ≤ 32 * a ^ 3 * (Nat.log 2 R.card + 1) * R.card ^ 2 * A_star.card := hA_star_size
            _ ≤ 32 * a ^ 3 * (Nat.log 2 W.card + 1) * W.card ^ 2 * A_star.card := by
              refine Nat.mul_le_mul_right A_star.card ?_
              exact Nat.mul_le_mul (Nat.mul_le_mul_left (32 * a ^ 3) hlog_mono) hR2_le
            _ ≤ 64 * a ^ 3 * (Nat.log 2 W.card + 1) * W.card ^ 2 * A_star.card :=
              Nat.mul_le_mul_right A_star.card (Nat.mul_le_mul_right (W.card ^ 2)
                (Nat.mul_le_mul_right (Nat.log 2 W.card + 1)
                  (Nat.mul_le_mul_right (a ^ 3) (by norm_num : 32 ≤ 64))))
        · exact Or.inr (Or.inl ⟨R, hRW, hR_large, hR_small⟩)
        · rcases hblock_or_Z with ⟨d, X, hd1, hdd₀, hX_props, hX_comp⟩ |
            ⟨Z₀, hZ₀R, hΔ_le_4Z₀, hZ₀_drop⟩
          · right; right; left
            have hR2_le : R.card ^ 2 ≤ W.card ^ 2 := Nat.pow_le_pow_left hR_le_W 2
            have hD3_W : D ^ 3 ≤ 16 * a ^ 3 * W.card ^ 2 * Δ :=
              hD3_Δ.trans (Nat.mul_le_mul_right Δ (Nat.mul_le_mul_left (16 * a ^ 3) hR2_le))
            refine ⟨Δ, d, X, hΔ_pos, hD3_W, hd1, hdd₀, fun s => ?_, hX_comp⟩
            exact ⟨(hX_props s).1.trans hRW, (hX_props s).2.1,
              (hX_props s).2.2.trans (subIndepNum_mono hRW)⟩
          · have hZ₀_ne : Z₀.Nonempty := by
              refine Finset.card_pos.mp ?_
              omega
            have hR2_le : R.card ^ 2 ≤ W.card ^ 2 := Nat.pow_le_pow_left hR_le_W 2
            have h1_le_log : 1 ≤ Nat.log 2 W.card + 1 := by omega
            have hZ₀_size : D ^ 3 ≤
                64 * a ^ 3 * (Nat.log 2 W.card + 1) * W.card ^ 2 * Z₀.card := by
              calc
                D ^ 3 ≤ 16 * a ^ 3 * R.card ^ 2 * Δ := hD3_Δ
                _ ≤ 16 * a ^ 3 * W.card ^ 2 * (4 * Z₀.card) :=
                  Nat.mul_le_mul (Nat.mul_le_mul_left (16 * a ^ 3) hR2_le) hΔ_le_4Z₀
                _ = 64 * a ^ 3 * 1 * W.card ^ 2 * Z₀.card := by ring
                _ ≤ 64 * a ^ 3 * (Nat.log 2 W.card + 1) * W.card ^ 2 * Z₀.card := by
                  refine Nat.mul_le_mul_right Z₀.card (Nat.mul_le_mul_right (W.card ^ 2) ?_)
                  exact Nat.mul_le_mul_left (64 * a ^ 3) h1_le_log
            exact hstep_slice Z₀ hZ₀R hZ₀_ne hZ₀_size
              (Or.inr (hZ₀_drop.trans (subIndepNum_mono hRW)))
      · -- `2 * R.card < W.card`: empty family `Fin 0 → Finset V` already leaves `< W.card / 2`!
        right; right; right
        refine ⟨0, Fin.elim0, fun i => Fin.elim0 i, fun j => Fin.elim0 j, ?_⟩
        have hempty : (Finset.univ : Finset (Fin 0)).biUnion Fin.elim0 = (∅ : Finset V) := by simp
        rw [hempty, Finset.sdiff_empty]
        omega
  rcases hpack W.card W rfl Subset.rfl with
    h1 | h2 | h3 | ⟨M, Z, hdisj, hprops, hrem_lt⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · right; right; right
    have hbi_sub : Finset.univ.biUnion Z ⊆ W :=
      Finset.biUnion_subset.mpr (fun j _ => (hprops j).1)
    have hcard_split : (W \ Finset.univ.biUnion Z).card + (Finset.univ.biUnion Z).card = W.card :=
      Finset.card_sdiff_add_card_eq_card hbi_sub
    have hbi_gt : W.card < 2 * (Finset.univ.biUnion Z).card := by omega
    have hM_pos : 1 ≤ M := by
      by_contra h0
      have hM0 : M = 0 := by omega
      subst hM0
      have : (Finset.univ.biUnion Z).card = 0 := by simp
      omega
    exact ⟨M, Z, hM_pos, hdisj, hbi_gt, fun j => (hprops j)⟩

/-- **Constant-Ratio `(K = 2)` Potential Step for Any `> 1/2`-Covering Union**:
Let `0 < c` and `0 < ρ < 1`, and set `E = (c * Real.log 2) / (- Real.log ρ)` so `(2 : ℝ) ^ c * ρ ^ E = 1`.
Whenever a subset `U_cov ⊆ W` covers at least half of `W` (`W.card ≤ 2 * U_cov.card`) and achieves a
`ρ`-multiplicative independence drop `(subIndepNum G U_cov : ℝ) ≤ ρ * (subIndepNum G W : ℝ)`, it
satisfies the exact scale-free potential step
`(W.card : ℝ) ^ c * (subIndepNum G U_cov : ℝ) ^ E ≤ (U_cov.card : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E`. -/
theorem scaleFree_potential_step_of_halfCovering_mulIndepDrop
    {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {c ρ : ℝ} (hc_pos : 0 < c) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {W U_cov : Finset V} (hhalf : W.card ≤ 2 * U_cov.card)
    (hdrop : (subIndepNum G U_cov : ℝ) ≤ ρ * (subIndepNum G W : ℝ)) :
    let E : ℝ := (c * Real.log 2) / (- Real.log ρ)
    (W.card : ℝ) ^ c * (subIndepNum G U_cov : ℝ) ^ E ≤
      (U_cov.card : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E := by
  intro E
  have hlogρ_neg : Real.log ρ < 0 := Real.log_neg hρ0 hρ1
  have hE_pos : 0 < E := div_pos (mul_pos hc_pos (Real.log_pos (by norm_num))) (neg_pos.mpr hlogρ_neg)
  have h2ρ : (2 : ℝ) ^ c * ρ ^ E = 1 := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hρ0, ← Real.exp_add]
    have hne : Real.log ρ ≠ 0 := hlogρ_neg.ne
    have hcancel : Real.log 2 * c + Real.log ρ * E = 0 := by
      dsimp only [E]; field_simp [hne]; ring
    rw [hcancel, Real.exp_zero]
  have hW_le : (W.card : ℝ) ^ c ≤ (2 : ℝ) ^ c * (U_cov.card : ℝ) ^ c := by
    have hnat : (W.card : ℝ) ≤ 2 * (U_cov.card : ℝ) := by exact_mod_cast hhalf
    calc
      (W.card : ℝ) ^ c ≤ (2 * (U_cov.card : ℝ)) ^ c :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hnat hc_pos.le
      _ = (2 : ℝ) ^ c * (U_cov.card : ℝ) ^ c :=
        Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)
  have hα_le : (subIndepNum G U_cov : ℝ) ^ E ≤ ρ ^ E * (subIndepNum G W : ℝ) ^ E := by
    calc
      (subIndepNum G U_cov : ℝ) ^ E ≤ (ρ * (subIndepNum G W : ℝ)) ^ E :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hdrop hE_pos.le
      _ = ρ ^ E * (subIndepNum G W : ℝ) ^ E :=
        Real.mul_rpow hρ0.le (Nat.cast_nonneg _)
  calc
    (W.card : ℝ) ^ c * (subIndepNum G U_cov : ℝ) ^ E
        ≤ ((2 : ℝ) ^ c * (U_cov.card : ℝ) ^ c) * (ρ ^ E * (subIndepNum G W : ℝ) ^ E) :=
          mul_le_mul hW_le hα_le (by positivity) (by positivity)
    _ = ((2 : ℝ) ^ c * ρ ^ E) * ((U_cov.card : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E) := by ring
    _ = (U_cov.card : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E := by rw [h2ρ, one_mul]

/-- **Unconditional Closure of `HasErdosHajnalProperty (cycleGraph 6)` from Half-CoveringMultiplicative-Drop Union**:
Combining `scaleFree_potential_step_of_halfCovering_mulIndepDrop` with
`hasErdosHajnalProperty_cycleGraph_six_of_scaleFree_completeBlockade_or_indepDrop` (designed to pair
directly with `global_halfCovering_mulDrop_packing_of_inducedFree_cycleGraph_six` and
`purePairTree_amplified_completeBlockade_or_purePairFree_subcore`):
if there exist `K ≥ 2`, `M₁ ≥ 3`, `0 < c ≤ 1 / 3`, and `0 < ρ < 1` (with
`E = (c * Real.log 2) / (- Real.log ρ)` and `δ = min (1 / 4) (c / (2 * E))`, where `c / (2 * E) =
(- Real.log ρ) / (2 * Real.log 2)` is independent of `c`!) such that on every `(1 / K)`-pure-pair-free
`P_4 ∧ 2K_2 ∧ C_4` core `H` (`H.indepNum ≤ m ^ δ`), every subset `W` (`M₁ ≤ W.card`,
`3 ≤ subIndepNum H W`) satisfies **at least one** of:
1. `(W.card : ℝ) ^ c ≤ (subCliqueNum H W : ℝ)`,
2. a scale-free `r`-block complete blockade (`2 ≤ r`, `IsCompleteBlockade H D'`,
   `(W.card : ℝ) ^ c ≤ ∑ s, ((D' s).card : ℝ) ^ c`), or
3. a `ρ`-multiplicative independence drop `(subIndepNum H U' : ℝ) ≤ ρ * (subIndepNum H W : ℝ)` on
   some half-covering proper subset `U' ⊂ W` (`U'.card < W.card`, `W.card ≤ 2 * U'.card`),
then **`HasErdosHajnalProperty (cycleGraph 6)` holds unconditionally for all finite graphs**. -/
theorem hasErdosHajnalProperty_cycleGraph_six_of_halfCovering_sliceUnion_drop
    {K M₁ : ℕ} (hK : 2 ≤ K) (hM₁ : 3 ≤ M₁)
    {c ρ : ℝ} (hc_pos : 0 < c) (hc_le : c ≤ 1 / 3) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hunion :
      let E : ℝ := (c * Real.log 2) / (- Real.log ρ)
      let δ : ℝ := min (1 / 4) (c / (2 * E))
      ∀ (m : ℕ), 1 ≤ m → ∀ (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
        InducedFree (cycleGraph 6) H →
        (H.indepNum : ℝ) ≤ (m : ℝ) ^ δ →
        (¬ ∃ A B : Finset (Fin m),
          m ≤ K * A.card ∧ m ≤ K * B.card ∧ IsPurePair H A B) →
        HasInducedP4 H (Finset.univ : Finset (Fin m)) →
        HasInducedTwoK2 H (Finset.univ : Finset (Fin m)) →
        ¬ InducedFree (cycleGraph 4) H →
        ∀ W : Finset (Fin m), M₁ ≤ W.card → 3 ≤ subIndepNum H W →
          (W.card : ℝ) ^ c ≤ (subCliqueNum H W : ℝ) ∨
          (∃ (r : ℕ) (D' : Fin r → Finset (Fin m)),
            2 ≤ r ∧
            (∀ s : Fin r, D' s ⊆ W ∧ (D' s).Nonempty) ∧
            IsCompleteBlockade H D' ∧
            (W.card : ℝ) ^ c ≤ ∑ s : Fin r, ((D' s).card : ℝ) ^ c) ∨
          (∃ U' ⊆ W, U'.card < W.card ∧ W.card ≤ 2 * U'.card ∧
            (subIndepNum H U' : ℝ) ≤ ρ * (subIndepNum H W : ℝ))) :
    HasErdosHajnalProperty (cycleGraph 6) := by
  let E : ℝ := (c * Real.log 2) / (- Real.log ρ)
  have hlogρ_neg : Real.log ρ < 0 := Real.log_neg hρ0 hρ1
  have hE_pos : 0 < E :=
    div_pos (mul_pos hc_pos (Real.log_pos (by norm_num))) (neg_pos.mpr hlogρ_neg)
  refine hasErdosHajnalProperty_cycleGraph_six_of_scaleFree_completeBlockade_or_indepDrop
    hK hM₁ hc_pos hc_le hE_pos ?_
  dsimp only
  intro m hm H _ hfreeH hindH hnopureH hp4H h2k2H hc4H W hW_M₁ hW_α3
  rcases hunion m hm H hfreeH hindH hnopureH hp4H h2k2H hc4H W hW_M₁ hW_α3 with
    hcl | hblock | ⟨U', hU'W, hU'_lt, hW_2U', hU'_drop⟩
  · exact Or.inl hcl
  · exact Or.inr (Or.inl hblock)
  · right; right
    have hU'_ne : U'.Nonempty := by
      refine Finset.card_pos.mp ?_
      omega
    exact ⟨U', hU'W, hU'_ne, hU'_lt,
      scaleFree_potential_step_of_halfCovering_mulIndepDrop H hc_pos hρ0 hρ1 hW_2U' hU'_drop⟩

end TruthMines.ErdosHajnal
