/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FrobeniusJordanCrossingWires.BallotSliceDimension
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-!
# Exact Chunk Filtration Dimension and Non-Asymptotic `⌈(4 - (3/2) log₂ 3) w⌉₊`-Bit Crossing-Wire Cut

Completes the machine-checked proof of `Claim.frobeniusJordanCrossingFiltrationAndCut`:
1. **`finrank_crossingRowFiltration` (`Claim 1.1`)**: Conjugating `crossingRowFiltration b r` by
   `jordanPinvw b` and `jordanPw b * activeU b` decomposes the filtration across pairwise disjoint
   column fibers `(K, u_K, δ)` (`|K| ≤ r`, `u_K : K → ZMod 2`, `0 ≤ δ ≤ r - |K|`), each linearly
   isomorphic to `sliceSpace (b - |K|) δ (min δ (r - |K| - δ))`. Applying `finrank_sliceSpace` and
   `sum_filtration_blocks_eq_choose_sum` yields `∑_{j = 0}^r C(2b + 1, j)`.
2. **`claim1_part3_holds` (`Claim 1.3`)**: Establishes the rank upper bounds on
   `crossingRowOp w 𝓕_half` and `crossingColOp w 𝓕_half`, proves the exact `2`-step ratio
   `27 * S(w + 2) ≤ 256 * S(w)` and `27 ^ w * S(w) ^ 2 ≤ 256 ^ w` for all `w ≥ 1`, deduces
   `S(w) ≤ 2 ^ ⌈(4 - (3/2) log₂ 3) w⌉₊`, and extracts `HasCrossingWireSplit`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.FrobeniusJordanCrossingWires

open scoped BigOperators

private lemma zmod2_eq_one_of_ne_zero {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact False.elim (h rfl)
  · rfl

/-! ## Disjoint-Fiber Direct-Sum Dimension Lemma -/

/-- If a subspace `V ≤ (Col → ZMod 2)` vanishes outside `tag c = some α` and coincides fiberwise
with a family `W : (α : I) → Submodule (ZMod 2) ({c // tag c = some α} → ZMod 2)`, then
`V ≃ₗ[ZMod 2] Π α : I, W α` and `finrank V = ∑ α : I, finrank (W α)`. -/
private lemma finrank_eq_sum_of_disjoint_fibers
    {Col I : Type*} [Fintype Col] [DecidableEq Col] [Fintype I] [DecidableEq I]
    (tag : Col → Option I)
    (V : Submodule (ZMod 2) (Col → ZMod 2))
    (W : (α : I) → Submodule (ZMod 2) ({c : Col // tag c = some α} → ZMod 2))
    (hext : ∀ (α : I) (g : {c : Col // tag c = some α} → ZMod 2),
      g ∈ W α → (fun c : Col => if h : tag c = some α then g ⟨c, h⟩ else 0) ∈ V)
    (hnone : ∀ f ∈ V, ∀ c : Col, tag c = none → f c = 0)
    (hrest : ∀ f ∈ V, ∀ α : I, (fun c : {c : Col // tag c = some α} => f c.1) ∈ W α) :
    Module.finrank (ZMod 2) V = ∑ α : I, Module.finrank (ZMod 2) (W α) := by
  let extFn (α : I) (g : {c : Col // tag c = some α} → ZMod 2) : Col → ZMod 2 :=
    fun c => if h : tag c = some α then g ⟨c, h⟩ else 0
  let toV (w : ∀ α : I, W α) : V :=
    ⟨∑ α : I, extFn α (w α).1,
      Submodule.sum_mem V fun α _ => hext α (w α).1 (w α).2⟩
  let fromV (f : V) : ∀ α : I, W α :=
    fun α => ⟨fun c => f.1 c.1, hrest f.1 f.2 α⟩
  let e : (∀ α : I, W α) ≃ₗ[ZMod 2] V :=
    { toFun := toV
      invFun := fromV
      map_add' := fun w₁ w₂ => by
        apply Subtype.ext
        ext c
        simp only [toV, Pi.add_apply, Finset.sum_apply, extFn, Submodule.coe_add]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun α _ => ?_
        by_cases h : tag c = some α <;> simp [h]
      map_smul' := fun r w => by
        apply Subtype.ext
        ext c
        simp only [toV, Pi.smul_apply, Finset.sum_apply, extFn, Submodule.coe_smul_of_tower,
          RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        by_cases h : tag c = some α <;> simp [h]
      left_inv := fun w => by
        ext α c
        simp only [fromV, toV, Finset.sum_apply, extFn]
        rw [Finset.sum_eq_single α]
        · exact dite_eq_left_of_eq_true (eq_true c.2)
        · intro α' _ hne
          have hfalse : ¬ (tag c.1 = some α') := by
            rw [c.2]; exact fun h => hne (Option.some.inj h).symm
          exact dite_eq_right_of_eq_false (eq_false hfalse)
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ α))
      right_inv := fun f => by
        apply Subtype.ext
        ext c
        simp only [toV, fromV, Finset.sum_apply, extFn]
        cases htc : tag c with
        | none =>
          simp [hnone f.1 f.2 c htc]
        | some α₀ =>
          rw [Finset.sum_eq_single α₀]
          · simp
          · intro α' _ hne
            have hfalse : ¬ (some α₀ = some α') := fun h => hne (Option.some.inj h).symm
            exact dite_eq_right_of_eq_false (eq_false hfalse)
          · intro hnot
            exact False.elim (hnot (Finset.mem_univ α₀)) }
  rw [← e.finrank_eq, Module.finrank_pi_fintype]

/-! ## Involutive Active-Coordinate Post-Multiplier `activeU` -/

/-- Involutive matrix applying `jordanU1` on `outerSupp st.1` and the identity on its complement,
diagonalizing the active `K`-coordinates of `jordanPinvw b * crossingTermMatrix b S * jordanPw b`. -/
private def activeU (b : ℕ) :
    Matrix ((Fin b → ZMod 2) × (Fin b → ZMod 2))
      ((Fin b → ZMod 2) × (Fin b → ZMod 2)) (ZMod 2) :=
  Matrix.of fun st st' =>
    (if st.1 = st'.1 then 1 else 0) *
      (∏ i ∈ outerSupp st.1, jordanU1 (st.2 i) (st'.2 i)) *
      (∏ i ∈ Finset.univ \ outerSupp st.1, if st.2 i = st'.2 i then 1 else 0)

private lemma activeU_mul_self (b : ℕ) : activeU b * activeU b = 1 := by
  ext st st''
  rw [Matrix.mul_apply, Matrix.one_apply]
  -- Collapse sum over m = (s', t') to s' = st.1
  have hsum :
      (∑ m : (Fin b → ZMod 2) × (Fin b → ZMod 2), activeU b st m * activeU b m st'') =
        ∑ t' : Fin b → ZMod 2, activeU b st (st.1, t') * activeU b (st.1, t') st'' := by
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single st.1]
    · intro s' _ hne
      apply Finset.sum_eq_zero
      intro t' _
      have hne' : st.1 ≠ s' := Ne.symm hne
      have hz : activeU b st (s', t') = 0 := by
        simp [activeU, hne']
      rw [hz, zero_mul]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ st.1))
  rw [hsum]
  by_cases hs : st.1 = st''.1
  · let K := outerSupp st.1
    let cell (i : Fin b) : Matrix (ZMod 2) (ZMod 2) (ZMod 2) :=
      Matrix.of fun a c => if i ∈ K then jordanU1 a c else (if a = c then 1 else 0)
    have hcell_sq : ∀ i : Fin b, cell i * cell i = 1 := by
      intro i
      by_cases hi : i ∈ K
      · have hci : cell i = jordanU1 := by ext a c; simp [cell, hi]
        rw [hci, jordanU1_mul_self]
      · have hci : cell i = 1 := by ext a c; simp [cell, hi, Matrix.one_apply]
        rw [hci, Matrix.mul_one]
    have hprod_eq : ∀ u v : Fin b → ZMod 2,
        (∏ i ∈ K, jordanU1 (u i) (v i)) *
            (∏ i ∈ Finset.univ \ K, if u i = v i then (1 : ZMod 2) else 0) =
          ∏ i : Fin b, cell i (u i) (v i) := by
      intro u v
      rw [← Finset.prod_sdiff (Finset.subset_univ K)]
      conv_lhs => rw [mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hnot : i ∉ K := (Finset.mem_sdiff.mp hi).2
        simp [cell, hnot]
      · refine Finset.prod_congr rfl fun i hi => ?_
        simp [cell, hi]
    -- Wait: prod_sdiff puts (univ \ K) * K, so mul_comm on RHS makes RHS K * (univ \ K), matching LHS!
    have hterm : ∀ t' : Fin b → ZMod 2,
        activeU b st (st.1, t') * activeU b (st.1, t') st'' =
          ∏ i : Fin b, (cell i (st.2 i) (t' i) * cell i (t' i) (st''.2 i)) := by
      intro t'
      dsimp [activeU]
      rw [ite_eq_left_of_eq_true _ _ (eq_true (rfl : st.1 = st.1)),
        ite_eq_left_of_eq_true _ _ (eq_true hs), one_mul, one_mul]
      change ((∏ i ∈ K, jordanU1 (st.2 i) (t' i)) *
          (∏ i ∈ Finset.univ \ K, if st.2 i = t' i then 1 else 0)) *
        ((∏ i ∈ K, jordanU1 (t' i) (st''.2 i)) *
          (∏ i ∈ Finset.univ \ K, if t' i = st''.2 i then 1 else 0)) = _
      rw [hprod_eq st.2 t', hprod_eq t' st''.2, ← Finset.prod_mul_distrib]
    simp_rw [hterm]
    have hpsum :
        (∑ t' : Fin b → ZMod 2,
            ∏ i : Fin b, (cell i (st.2 i) (t' i) * cell i (t' i) (st''.2 i))) =
          ∏ i : Fin b, ∑ a : ZMod 2, (cell i (st.2 i) a * cell i a (st''.2 i)) :=
      (Fintype.prod_sum (fun (i : Fin b) (a : ZMod 2) =>
        cell i (st.2 i) a * cell i a (st''.2 i))).symm
    rw [hpsum]
    have hdiag : ∀ i : Fin b,
        (∑ a : ZMod 2, cell i (st.2 i) a * cell i a (st''.2 i)) =
          if st.2 i = st''.2 i then 1 else 0 := by
      intro i
      have := congrFun (congrFun (hcell_sq i) (st.2 i)) (st''.2 i)
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    simp_rw [hdiag]
    by_cases ht : st.2 = st''.2
    · have hst : st = st'' := Prod.ext hs ht
      subst hst; simp
    · have hst : st ≠ st'' := fun h => ht (congrArg Prod.snd h)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hst)]
      have hex : ∃ i : Fin b, st.2 i ≠ st''.2 i := by
        by_contra hall; push Not at hall; exact ht (funext hall)
      rcases hex with ⟨i₀, hi₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i₀)
        (ite_eq_right_of_eq_false _ _ (eq_false hi₀))
  · have hst : st ≠ st'' := fun h => hs (congrArg Prod.fst h)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hst)]
    apply Finset.sum_eq_zero
    intro t' _
    have hz : activeU b (st.1, t') st'' = 0 := by
      simp [activeU, hs]
    rw [hz, mul_zero]

/-- Exact entry of `(jordanPinvw b * crossingTermMatrix b S * jordanPw b) * activeU b`:
the active coordinates `i ∈ K = outerSupp st.1` become `[st.2 i = st'.2 i]`. -/
private lemma jordan_conj_term_mul_activeU (b : ℕ) (S : Finset (Fin b))
    (st st'' : (Fin b → ZMod 2) × (Fin b → ZMod 2)) :
    (((jordanPinvw b * crossingTermMatrix b S * jordanPw b) * activeU b) st st'') =
      (if st.1 = st''.1 ∧ outerSupp st.1 ⊆ S then 1 else 0) *
        (∏ i ∈ outerSupp st.1, if st.2 i = st''.2 i then 1 else 0) *
        (∏ i ∈ S \ outerSupp st.1, jordanU1 (st.2 i) (st''.2 i)) *
        (∏ i ∈ Finset.univ \ S, jordanJ (st.2 i) (st''.2 i)) := by
  rw [Matrix.mul_apply]
  have hcollapse :
      (∑ m : (Fin b → ZMod 2) × (Fin b → ZMod 2),
          (jordanPinvw b * crossingTermMatrix b S * jordanPw b) st m * activeU b m st'') =
        ∑ t' : Fin b → ZMod 2,
          (jordanPinvw b * crossingTermMatrix b S * jordanPw b) st (st.1, t') *
            activeU b (st.1, t') st'' := by
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single st.1]
    · intro s' _ hne
      apply Finset.sum_eq_zero
      intro t' _
      have hne' : st.1 ≠ s' := Ne.symm hne
      rw [jordan_conj_crossingTermMatrix]
      simp [hne']
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ st.1))
  rw [hcollapse]
  let K := outerSupp st.1
  by_cases hcond : st.1 = st''.1 ∧ K ⊆ S
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), one_mul]
    rcases hcond with ⟨hs, hKS⟩
    let L1 : Fin b → Matrix (ZMod 2) (ZMod 2) (ZMod 2) :=
      fun i => if i ∈ S then jordanU1 else jordanJ
    let L2 : Fin b → Matrix (ZMod 2) (ZMod 2) (ZMod 2) :=
      fun i => if i ∈ K then jordanU1 else 1
    have hL1 : ∀ t' : Fin b → ZMod 2,
        (∏ i ∈ S, jordanU1 (st.2 i) (t' i)) *
            (∏ i ∈ Finset.univ \ S, jordanJ (st.2 i) (t' i)) =
          ∏ i : Fin b, L1 i (st.2 i) (t' i) := by
      intro t'
      rw [← Finset.prod_sdiff (Finset.subset_univ S)]
      conv_lhs => rw [mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hnot : i ∉ S := (Finset.mem_sdiff.mp hi).2
        simp only [L1, hnot, ↓reduceIte]
      · refine Finset.prod_congr rfl fun i hi => ?_
        simp only [L1, hi, ↓reduceIte]
    have hL2 : ∀ t' : Fin b → ZMod 2,
        (∏ i ∈ K, jordanU1 (t' i) (st''.2 i)) *
            (∏ i ∈ Finset.univ \ K, if t' i = st''.2 i then (1 : ZMod 2) else 0) =
          ∏ i : Fin b, L2 i (t' i) (st''.2 i) := by
      intro t'
      rw [← Finset.prod_sdiff (Finset.subset_univ K)]
      conv_lhs => rw [mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hnot : i ∉ K := (Finset.mem_sdiff.mp hi).2
        simp only [L2, hnot, ↓reduceIte, Matrix.one_apply]
      · refine Finset.prod_congr rfl fun i hi => ?_
        simp only [L2, hi, ↓reduceIte]
    have hterm : ∀ t' : Fin b → ZMod 2,
        (jordanPinvw b * crossingTermMatrix b S * jordanPw b) st (st.1, t') *
            activeU b (st.1, t') st'' =
          ∏ i : Fin b, (L1 i (st.2 i) (t' i) * L2 i (t' i) (st''.2 i)) := by
      intro t'
      rw [jordan_conj_crossingTermMatrix]
      have hc1 : st.1 = st.1 ∧ outerSupp st.1 ⊆ S := ⟨rfl, hKS⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true hc1), one_mul]
      dsimp [activeU]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hs), one_mul]
      change ((∏ i ∈ S, jordanU1 (st.2 i) (t' i)) *
          (∏ i ∈ Finset.univ \ S, jordanJ (st.2 i) (t' i))) *
        ((∏ i ∈ K, jordanU1 (t' i) (st''.2 i)) *
          (∏ i ∈ Finset.univ \ K, if t' i = st''.2 i then 1 else 0)) = _
      rw [hL1 t', hL2 t', ← Finset.prod_mul_distrib]
    simp_rw [hterm]
    have hpsum :
        (∑ t' : Fin b → ZMod 2,
            ∏ i : Fin b, (L1 i (st.2 i) (t' i) * L2 i (t' i) (st''.2 i))) =
          ∏ i : Fin b, ∑ a : ZMod 2, (L1 i (st.2 i) a * L2 i a (st''.2 i)) :=
      (Fintype.prod_sum (fun (i : Fin b) (a : ZMod 2) =>
        L1 i (st.2 i) a * L2 i a (st''.2 i))).symm
    rw [hpsum]
    have hmul_i : ∀ i : Fin b,
        (∑ a : ZMod 2, L1 i (st.2 i) a * L2 i a (st''.2 i)) =
          ((L1 i * L2 i) (st.2 i) (st''.2 i)) := fun _ => rfl
    simp_rw [hmul_i]
    -- Split Finset.univ into (Finset.univ \ S) ⊔ (K ⊔ (S \ K))
    rw [← Finset.prod_sdiff (Finset.subset_univ S), mul_comm]
    have hSK : (∏ i ∈ S, ((L1 i * L2 i) (st.2 i) (st''.2 i))) =
        (∏ i ∈ K, if st.2 i = st''.2 i then (1 : ZMod 2) else 0) *
          (∏ i ∈ S \ K, jordanU1 (st.2 i) (st''.2 i)) := by
      rw [← Finset.prod_sdiff hKS, mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hiS : i ∈ S := hKS hi
        have hEq : L1 i * L2 i = 1 := by
          simp only [L1, L2, hiS, hi, ↓reduceIte, jordanU1_mul_self]
        rw [hEq, Matrix.one_apply]
      · refine Finset.prod_congr rfl fun i hi => ?_
        rcases Finset.mem_sdiff.mp hi with ⟨hiS, hinotK⟩
        have hEq : L1 i * L2 i = jordanU1 := by
          simp only [L1, L2, hiS, hinotK, ↓reduceIte, Matrix.mul_one]
        rw [hEq]
    have hOut : (∏ i ∈ Finset.univ \ S, ((L1 i * L2 i) (st.2 i) (st''.2 i))) =
        ∏ i ∈ Finset.univ \ S, jordanJ (st.2 i) (st''.2 i) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hinotS : i ∉ S := (Finset.mem_sdiff.mp hi).2
      have hinotK : i ∉ K := fun h => hinotS (hKS h)
      have hEq : L1 i * L2 i = jordanJ := by
        simp only [L1, L2, hinotS, hinotK, ↓reduceIte, Matrix.mul_one]
      rw [hEq]
    rw [hSK, hOut]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond), zero_mul, zero_mul, zero_mul]
    apply Finset.sum_eq_zero
    intro t' _
    by_cases hKS : K ⊆ S
    · have hsne : st.1 ≠ st''.1 := fun h => hcond ⟨h, hKS⟩
      have hz : activeU b (st.1, t') st'' = 0 := by simp [activeU, hsne]
      rw [hz, mul_zero]
    · rw [jordan_conj_crossingTermMatrix]
      have hfalse : ¬ (st.1 = st.1 ∧ outerSupp st.1 ⊆ S) := fun h => hKS h.2
      rw [ite_eq_right_of_eq_false _ _ (eq_false hfalse), zero_mul, zero_mul, zero_mul]

/-! ## Inner Homogeneous Jordan Matrix `E(m, v)` Identity -/

/-- For any finite index set `M_bar` of size `m` and degree `0 ≤ s_deg ≤ m`, expanding
`∑_{T ⊆ M_bar, |T| = s_deg} (∏_{i ∈ T} (I + J)) (∏_{i ∈ M_bar \ T} J)` in terms of `I` and `J`
yields `∑_{v = 0}^{s_deg} C(m - v, s_deg - v) · [Y ∩ Z = ∅ ∧ |Y| + |Z| = v]`, where
`Y = {i ∈ M_bar | y i = 1}` and `Z = {i ∈ M_bar | x i = 0}`. -/
private lemma inner_jordan_homog_eval {b : ℕ} (M_bar : Finset (Fin b)) (s_deg : ℕ)
    (y x : Fin b → ZMod 2) :
    let Y := M_bar.filter (fun i => y i = 1)
    let Z := M_bar.filter (fun i => x i = 0)
    (∑ T ∈ M_bar.powersetCard s_deg,
        (∏ i ∈ T, jordanU1 (y i) (x i)) * (∏ i ∈ M_bar \ T, jordanJ (y i) (x i))) =
      if Y.card + Z.card ≤ s_deg ∧ Y ∩ Z = ∅ then
        (((M_bar.card - (Y.card + Z.card)).choose (s_deg - (Y.card + Z.card)) : ℕ) : ZMod 2)
      else 0 := by
  intro Y Z
  -- Expand jordanU1 (y i) (x i) = I (y i) (x i) + jordanJ (y i) (x i) on each T via Finset.prod_add
  let I1 (a c : ZMod 2) : ZMod 2 := if a = c then 1 else 0
  have hUeq : ∀ i : Fin b, jordanU1 (y i) (x i) = I1 (y i) (x i) + jordanJ (y i) (x i) :=
    fun _ => rfl
  have hexp : ∀ T ∈ M_bar.powersetCard s_deg,
      (∏ i ∈ T, jordanU1 (y i) (x i)) * (∏ i ∈ M_bar \ T, jordanJ (y i) (x i)) =
        ∑ V ∈ T.powerset,
          (∏ i ∈ V, I1 (y i) (x i)) * (∏ i ∈ M_bar \ V, jordanJ (y i) (x i)) := by
    intro T hT
    have hTsub : T ⊆ M_bar := (Finset.mem_powersetCard.mp hT).1
    simp_rw [hUeq]
    rw [Finset.prod_add, Finset.sum_mul]
    refine Finset.sum_congr rfl fun V hV => ?_
    have hVsub : V ⊆ T := Finset.mem_powerset.mp hV
    rw [mul_assoc]
    congr 1
    -- (T \ V) ⊔ (M_bar \ T) = M_bar \ V
    have hunion : (T \ V) ∪ (M_bar \ T) = M_bar \ V := by
      ext i
      simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro (⟨hiT, hinotV⟩ | ⟨hiM, hinotT⟩)
        · exact ⟨hTsub hiT, hinotV⟩
        · exact ⟨hiM, fun hiV => hinotT (hVsub hiV)⟩
      · rintro ⟨hiM, hinotV⟩
        by_cases hiT : i ∈ T
        · exact Or.inl ⟨hiT, hinotV⟩
        · exact Or.inr ⟨hiM, hiT⟩
    have hdisj : Disjoint (T \ V) (M_bar \ T) := by
      rw [Finset.disjoint_iff_ne]
      intro a ha c hc hEq
      exact (Finset.mem_sdiff.mp hc).2 (hEq ▸ (Finset.mem_sdiff.mp ha).1)
    rw [← Finset.prod_union hdisj, hunion]
  -- Evaluate the single-V term: non-zero (= 1) iff Y ∩ Z = ∅ ∧ V = Y ∪ Z!
  have hV_eval : ∀ V ⊆ M_bar,
      (∏ i ∈ V, I1 (y i) (x i)) * (∏ i ∈ M_bar \ V, jordanJ (y i) (x i)) =
        if Y ∩ Z = ∅ ∧ V = Y ∪ Z then 1 else 0 := by
    intro V hVM
    by_cases hgood : Y ∩ Z = ∅ ∧ V = Y ∪ Z
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hgood)]
      rcases hgood with ⟨hdisjYZ, rfl⟩
      have hp1 : (∏ i ∈ Y ∪ Z, I1 (y i) (x i)) = 1 := by
        apply Finset.prod_eq_one
        intro i hi
        rcases Finset.mem_union.mp hi with hiY | hiZ
        · have hy1 : y i = 1 := (Finset.mem_filter.mp hiY).2
          have hinotZ : i ∉ Z := fun hZ => by
            have : i ∈ Y ∩ Z := Finset.mem_inter.mpr ⟨hiY, hZ⟩
            rw [hdisjYZ] at this; exact Finset.notMem_empty i this
          have hxnot0 : x i ≠ 0 := fun hx0 =>
            hinotZ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hiY).1, hx0⟩)
          have hx1 : x i = 1 := zmod2_eq_one_of_ne_zero hxnot0
          simp [I1, hy1, hx1]
        · have hx0 : x i = 0 := (Finset.mem_filter.mp hiZ).2
          have hinotY : i ∉ Y := fun hY => by
            have : i ∈ Y ∩ Z := Finset.mem_inter.mpr ⟨hY, hiZ⟩
            rw [hdisjYZ] at this; exact Finset.notMem_empty i this
          have hynot1 : y i ≠ 1 := fun hy1 =>
            hinotY (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hiZ).1, hy1⟩)
          have hy0 : y i = 0 := zmod2_eq_zero_of_ne_one hynot1
          simp [I1, hy0, hx0]
      have hp2 : (∏ i ∈ M_bar \ (Y ∪ Z), jordanJ (y i) (x i)) = 1 := by
        apply Finset.prod_eq_one
        intro i hi
        rcases Finset.mem_sdiff.mp hi with ⟨hiM, hinotYZ⟩
        have hinotY : i ∉ Y := fun h => hinotYZ (Finset.mem_union_left _ h)
        have hinotZ : i ∉ Z := fun h => hinotYZ (Finset.mem_union_right _ h)
        have hy0 : y i = 0 :=
          zmod2_eq_zero_of_ne_one (fun hy1 => hinotY (Finset.mem_filter.mpr ⟨hiM, hy1⟩))
        have hxnot0 : x i ≠ 0 := fun hx0 => hinotZ (Finset.mem_filter.mpr ⟨hiM, hx0⟩)
        have hx1 : x i = 1 := zmod2_eq_one_of_ne_zero hxnot0
        simp [jordanJ, hy0, hx1]
      rw [hp1, hp2, mul_one]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hgood)]
      by_cases hYZ : Y ∩ Z = ∅
      · have hVne : V ≠ Y ∪ Z := fun h => hgood ⟨hYZ, h⟩
        have hex : ∃ i ∈ M_bar, (i ∈ V) ≠ (i ∈ Y ∪ Z) := by
          by_contra hall
          push Not at hall
          apply hVne
          ext i
          by_cases hiM : i ∈ M_bar
          · exact ⟨fun h => (hall i hiM).mp h, fun h => (hall i hiM).mpr h⟩
          · have hnV : i ∉ V := fun h => hiM (hVM h)
            have hnYZ : i ∉ Y ∪ Z := by
              intro h
              rcases Finset.mem_union.mp h with h1 | h2
              · exact hiM (Finset.mem_filter.mp h1).1
              · exact hiM (Finset.mem_filter.mp h2).1
            simp [hnV, hnYZ]
        rcases hex with ⟨i₀, hi₀M, hdiff⟩
        by_cases hi₀V : i₀ ∈ V
        · have hinotYZ : i₀ ∉ Y ∪ Z := by simpa [hi₀V] using hdiff
          have hy0 : y i₀ = 0 := zmod2_eq_zero_of_ne_one
            (fun hy1 => hinotYZ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi₀M, hy1⟩)))
          have hxnot0 : x i₀ ≠ 0 :=
            fun hx0 => hinotYZ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi₀M, hx0⟩))
          have hne : y i₀ ≠ x i₀ := fun h => hxnot0 (h ▸ hy0)
          have hz : (∏ i ∈ V, I1 (y i) (x i)) = 0 :=
            Finset.prod_eq_zero hi₀V (by simp [I1, hne])
          rw [hz, zero_mul]
        · have hiYZ : i₀ ∈ Y ∪ Z := by
            by_contra hn; exact hdiff (by simp [hi₀V, hn])
          have hbadJ : jordanJ (y i₀) (x i₀) = 0 := by
            rcases Finset.mem_union.mp hiYZ with hY | hZ
            · have hy1 : y i₀ = 1 := (Finset.mem_filter.mp hY).2
              simp [jordanJ, hy1]
            · have hx0 : x i₀ = 0 := (Finset.mem_filter.mp hZ).2
              simp [jordanJ, hx0]
          have hz : (∏ i ∈ M_bar \ V, jordanJ (y i) (x i)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨hi₀M, hi₀V⟩) hbadJ
          rw [hz, mul_zero]
      · -- Y ∩ Z ≠ ∅: pick i₀ ∈ Y ∩ Z, so y i₀ = 1 and x i₀ = 0, killing BOTH I1 and jordanJ!
        rcases Finset.nonempty_iff_ne_empty.mpr hYZ with ⟨i₀, hi₀⟩
        rcases Finset.mem_inter.mp hi₀ with ⟨hi₀Y, hi₀Z⟩
        have hi₀M : i₀ ∈ M_bar := (Finset.mem_filter.mp hi₀Y).1
        have hy1 : y i₀ = 1 := (Finset.mem_filter.mp hi₀Y).2
        have hx0 : x i₀ = 0 := (Finset.mem_filter.mp hi₀Z).2
        by_cases hi₀V : i₀ ∈ V
        · have hz : (∏ i ∈ V, I1 (y i) (x i)) = 0 :=
            Finset.prod_eq_zero hi₀V (by simp [I1, hy1, hx0])
          rw [hz, zero_mul]
        · have hz : (∏ i ∈ M_bar \ V, jordanJ (y i) (x i)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨hi₀M, hi₀V⟩) (by simp [jordanJ, hy1])
          rw [hz, mul_zero]
  rw [Finset.sum_congr rfl hexp]
  have hinner : ∀ T ∈ M_bar.powersetCard s_deg,
      (∑ V ∈ T.powerset,
          (∏ i ∈ V, I1 (y i) (x i)) * (∏ i ∈ M_bar \ V, jordanJ (y i) (x i))) =
        if Y ∩ Z = ∅ ∧ Y ∪ Z ⊆ T then 1 else 0 := by
    intro T hT
    have hTsub : T ⊆ M_bar := (Finset.mem_powersetCard.mp hT).1
    have hcongr : ∀ V ∈ T.powerset,
        (∏ i ∈ V, I1 (y i) (x i)) * (∏ i ∈ M_bar \ V, jordanJ (y i) (x i)) =
          if Y ∩ Z = ∅ ∧ V = Y ∪ Z then 1 else 0 :=
      fun V hV => hV_eval V ((Finset.mem_powerset.mp hV).trans hTsub)
    rw [Finset.sum_congr rfl hcongr]
    by_cases hc : Y ∩ Z = ∅ ∧ Y ∪ Z ⊆ T
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
      rw [Finset.sum_eq_single (Y ∪ Z)]
      · exact ite_eq_left_of_eq_true _ _ (eq_true ⟨hc.1, rfl⟩)
      · intro V _ hne
        exact ite_eq_right_of_eq_false _ _ (eq_false (fun h => hne h.2))
      · intro hnot
        exact False.elim (hnot (Finset.mem_powerset.mpr hc.2))
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
      apply Finset.sum_eq_zero
      intro V hV
      have hfalse : ¬ (Y ∩ Z = ∅ ∧ V = Y ∪ Z) := fun ⟨h1, h2⟩ =>
        hc ⟨h1, h2 ▸ Finset.mem_powerset.mp hV⟩
      exact ite_eq_right_of_eq_false _ _ (eq_false hfalse)
  rw [Finset.sum_congr rfl hinner]
  by_cases hYZ : Y ∩ Z = ∅
  · have hYZ_sub : Y ∪ Z ⊆ M_bar :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hYZ_card : (Y ∪ Z).card = Y.card + Z.card :=
      Finset.card_union_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mpr hYZ)
    by_cases hle : Y.card + Z.card ≤ s_deg
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hle, hYZ⟩)]
      -- Count {T ∈ M_bar.powersetCard s_deg | Y ∪ Z ⊆ T} via E = T \ (Y ∪ Z) ∈ (M_bar \ (Y ∪ Z)).powersetCard (s_deg - |Y ∪ Z|)
      have hsimp : ∀ T ∈ M_bar.powersetCard s_deg,
          (if Y ∩ Z = ∅ ∧ Y ∪ Z ⊆ T then (1 : ZMod 2) else 0) =
            if Y ∪ Z ⊆ T then 1 else 0 := fun T _ => by simp [hYZ]
      rw [Finset.sum_congr rfl hsimp, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      have hcard_sdiff : (M_bar \ (Y ∪ Z)).card = M_bar.card - (Y.card + Z.card) := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hYZ_sub, hYZ_card]
      rw [← hcard_sdiff, ← Finset.card_powersetCard]
      refine Finset.card_bij (fun T _ => T \ (Y ∪ Z)) ?_ ?_ ?_
      · intro T hT
        rcases Finset.mem_filter.mp hT with ⟨hTpow, hsubT⟩
        rcases Finset.mem_powersetCard.mp hTpow with ⟨hTM, hTc⟩
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.sdiff_subset_sdiff hTM (Finset.Subset.refl _), ?_⟩
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsubT, hTc, hYZ_card]
      · intro T₁ hT₁ T₂ hT₂ hEq
        have hs₁ : Y ∪ Z ⊆ T₁ := (Finset.mem_filter.mp hT₁).2
        have hs₂ : Y ∪ Z ⊆ T₂ := (Finset.mem_filter.mp hT₂).2
        rw [← Finset.sdiff_union_of_subset hs₁, ← Finset.sdiff_union_of_subset hs₂, hEq]
      · intro E hE
        rcases Finset.mem_powersetCard.mp hE with ⟨hEsub, hEcard⟩
        have hdisjE : Disjoint E (Y ∪ Z) :=
          Disjoint.mono_left hEsub Finset.sdiff_disjoint
        refine ⟨E ∪ (Y ∪ Z), ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_powersetCard]
          refine ⟨⟨Finset.union_subset (hEsub.trans Finset.sdiff_subset) hYZ_sub, ?_⟩,
            Finset.subset_union_right⟩
          rw [Finset.card_union_of_disjoint hdisjE, hEcard, hYZ_card]
          omega
        · ext i
          simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨h1 | h2, hn⟩
            · exact h1
            · exact False.elim (hn h2)
          · intro hiE
            exact ⟨Or.inl hiE, fun hiYZ =>
              Finset.disjoint_left.mp hdisjE hiE (Finset.mem_union.mpr hiYZ)⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hle h.1))]
      apply Finset.sum_eq_zero
      intro T hT
      have hTc : T.card = s_deg := (Finset.mem_powersetCard.mp hT).2
      have hnsub : ¬ (Y ∪ Z ⊆ T) := fun hsub =>
        hle (by rw [← hYZ_card, ← hTc]; exact Finset.card_le_card hsub)
      exact ite_eq_right_of_eq_false _ _ (eq_false (fun h => hnsub h.2))
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hYZ h.2))]
    apply Finset.sum_eq_zero
    intro T _
    exact ite_eq_right_of_eq_false _ _ (eq_false (fun h => hYZ h.1))

/-! ## Proof of `Claim 1.1`: Exact Filtration Dimension `∑_{j = 0}^r C(2b + 1, j)` -/

private abbrev PairIdx (b : ℕ) : Type :=
  (Fin b → ZMod 2) × (Fin b → ZMod 2)

private def jordanHomogU (b d : ℕ) : Matrix (PairIdx b) (PairIdx b) (ZMod 2) :=
  (jordanPinvw b * crossingHomogMatrix b d * jordanPw b) * activeU b

private def conjFiltration (b r : ℕ) : Submodule (ZMod 2) (PairIdx b → ZMod 2) :=
  ⨆ d ∈ Finset.range (r + 1), Submodule.span (ZMod 2) (Set.range (jordanHomogU b d))

private lemma finrank_crossingRowFiltration_eq_conj (b r : ℕ) :
    Module.finrank (ZMod 2) (crossingRowFiltration b r) =
      Module.finrank (ZMod 2) (conjFiltration b r) := by
  let Qmat := jordanPw b * activeU b
  let Qinv := activeU b * jordanPinvw b
  have hQ1 : Qmat * Qinv = 1 := by
    calc
      (jordanPw b * activeU b) * (activeU b * jordanPinvw b)
          = jordanPw b * (activeU b * activeU b) * jordanPinvw b := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [activeU_mul_self, Matrix.mul_one, jordanPw_mul_jordanPinvw]
  have hQ2 : Qinv * Qmat = 1 := by
    calc
      (activeU b * jordanPinvw b) * (jordanPw b * activeU b)
          = activeU b * (jordanPinvw b * jordanPw b) * activeU b := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [jordanPinvw_mul_jordanPw, Matrix.mul_one, activeU_mul_self]
  let ΦQ : (PairIdx b → ZMod 2) ≃ₗ[ZMod 2] (PairIdx b → ZMod 2) :=
    { toFun := fun v => Matrix.vecMul v Qmat
      invFun := fun v => Matrix.vecMul v Qinv
      map_add' := fun u v => by
        ext c; simp [Matrix.vecMul, dotProduct, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a v => by
        ext c; simp [Matrix.vecMul, dotProduct, mul_assoc, Finset.mul_sum]
      left_inv := fun v => by dsimp; rw [Matrix.vecMul_vecMul, hQ1, Matrix.vecMul_one]
      right_inv := fun v => by dsimp; rw [Matrix.vecMul_vecMul, hQ2, Matrix.vecMul_one] }
  have hmap_homog : ∀ d : ℕ,
      Submodule.map (ΦQ : (PairIdx b → ZMod 2) →ₗ[ZMod 2] (PairIdx b → ZMod 2))
        (Submodule.span (ZMod 2) (Set.range (crossingHomogMatrix b d))) =
      Submodule.span (ZMod 2) (Set.range (jordanHomogU b d)) := by
    intro d
    let H := crossingHomogMatrix b d
    have hleft : Submodule.span (ZMod 2) (Set.range (jordanPinvw b * H)) =
        Submodule.span (ZMod 2) (Set.range H) := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨p, rfl⟩
        have hrow : (jordanPinvw b * H) p = ∑ q : PairIdx b, jordanPinvw b p q • H q := by
          ext c; simp only [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [hrow]
        exact Submodule.sum_mem _ fun q _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩)
      · rw [Submodule.span_le]
        rintro _ ⟨p, rfl⟩
        have hH : H = jordanPw b * (jordanPinvw b * H) := by
          rw [← Matrix.mul_assoc, jordanPw_mul_jordanPinvw, Matrix.one_mul]
        have hrow : H p = ∑ q : PairIdx b, jordanPw b p q • (jordanPinvw b * H) q := by
          conv_lhs => rw [hH]
          ext c; simp only [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [hrow]
        exact Submodule.sum_mem _ fun q _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩)
    have hvec_mul : ∀ p : PairIdx b, ΦQ ((jordanPinvw b * H) p) = jordanHomogU b d p := by
      intro p
      have hassoc : (jordanPinvw b * H) * Qmat = jordanHomogU b d := by
        simp only [Qmat, jordanHomogU, H, Matrix.mul_assoc]
      rw [← hassoc]
      ext c
      simp only [ΦQ, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.vecMul, dotProduct, Matrix.mul_apply]
    rw [← hleft, LinearMap.map_span]
    congr 1
    ext v
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
      exact ⟨p, (hvec_mul p).symm⟩
    · rintro ⟨p, rfl⟩
      exact ⟨(jordanPinvw b * H) p, ⟨p, rfl⟩, hvec_mul p⟩
  have hVJ_eq : Submodule.map (ΦQ : (PairIdx b → ZMod 2) →ₗ[ZMod 2] (PairIdx b → ZMod 2))
      (crossingRowFiltration b r) = conjFiltration b r := by
    dsimp [crossingRowFiltration, conjFiltration]
    rw [Submodule.map_iSup]
    refine iSup_congr fun d => ?_
    rw [Submodule.map_iSup]
    exact iSup_congr fun _ => hmap_homog d
  rw [← hVJ_eq]
  exact (LinearEquiv.finrank_map_eq ΦQ _).symm

private lemma jordanHomogU_entry (b d : ℕ) (st c : PairIdx b) :
    let K := outerSupp st.1
    let Y := (Finset.univ \ K).filter (fun i => st.2 i = 1)
    let Z := (Finset.univ \ K).filter (fun i => c.2 i = 0)
    jordanHomogU b d st c =
      if st.1 = c.1 ∧ (∀ i ∈ K, st.2 i = c.2 i) ∧
          K.card + Y.card + Z.card ≤ d ∧ Y ∩ Z = ∅ then
        (((b - K.card - (Y.card + Z.card)).choose
            (d - K.card - (Y.card + Z.card)) : ℕ) : ZMod 2)
      else 0 := by
  intro K Y Z
  dsimp [jordanHomogU, crossingHomogMatrix]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
  simp_rw [jordan_conj_term_mul_activeU]
  by_cases hbase : st.1 = c.1 ∧ (∀ i ∈ K, st.2 i = c.2 i) ∧ K.card ≤ d
  · rcases hbase with ⟨hsEq, huEq, hKd⟩
    have huProd : (∏ i ∈ K, if st.2 i = c.2 i then (1 : ZMod 2) else 0) = 1 :=
      Finset.prod_eq_one fun i hi => ite_eq_left_of_eq_true _ _ (eq_true (huEq i hi))
    have hsum_sub :
        (∑ S ∈ (Finset.univ : Finset (Finset (Fin b))).filter (fun S => S.card = d),
            (if st.1 = c.1 ∧ K ⊆ S then (1 : ZMod 2) else 0) *
              (∏ i ∈ K, if st.2 i = c.2 i then 1 else 0) *
              (∏ i ∈ S \ K, jordanU1 (st.2 i) (c.2 i)) *
              (∏ i ∈ Finset.univ \ S, jordanJ (st.2 i) (c.2 i))) =
          ∑ T ∈ (Finset.univ \ K).powersetCard (d - K.card),
            (∏ i ∈ T, jordanU1 (st.2 i) (c.2 i)) *
              (∏ i ∈ (Finset.univ \ K) \ T, jordanJ (st.2 i) (c.2 i)) := by
      have hfilt :
          (∑ S ∈ (Finset.univ : Finset (Finset (Fin b))).filter (fun S => S.card = d),
              (if st.1 = c.1 ∧ K ⊆ S then (1 : ZMod 2) else 0) *
                (∏ i ∈ K, if st.2 i = c.2 i then 1 else 0) *
                (∏ i ∈ S \ K, jordanU1 (st.2 i) (c.2 i)) *
                (∏ i ∈ Finset.univ \ S, jordanJ (st.2 i) (c.2 i))) =
            ∑ S ∈ (Finset.univ : Finset (Finset (Fin b))).filter
                (fun S => S.card = d ∧ K ⊆ S),
              (∏ i ∈ S \ K, jordanU1 (st.2 i) (c.2 i)) *
                (∏ i ∈ Finset.univ \ S, jordanJ (st.2 i) (c.2 i)) := by
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun S _ => ?_
        by_cases hSc : S.card = d
        · by_cases hKS : K ⊆ S
          · simp [hSc, hKS, hsEq, huProd]
          · simp [hSc, hKS]
        · simp [hSc]
      rw [hfilt]
      refine Finset.sum_bij (fun S _ => S \ K) ?_ ?_ ?_ ?_
      · intro S hS
        rcases (Finset.mem_filter.mp hS).2 with ⟨hSc, hKS⟩
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ S) (Finset.Subset.refl K), ?_⟩
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hKS, hSc]
      · intro S₁ hS₁ S₂ hS₂ hEq
        have h₁ := (Finset.mem_filter.mp hS₁).2.2
        have h₂ := (Finset.mem_filter.mp hS₂).2.2
        rw [← Finset.sdiff_union_of_subset h₁, ← Finset.sdiff_union_of_subset h₂, hEq]
      · intro T hT
        rcases Finset.mem_powersetCard.mp hT with ⟨hTsub, hTc⟩
        have hdisj : Disjoint T K := Disjoint.mono_left hTsub Finset.sdiff_disjoint
        refine ⟨T ∪ K, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, Finset.subset_union_right⟩⟩
          rw [Finset.card_union_of_disjoint hdisj, hTc]
          omega
        · ext i
          simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨h1 | h2, hn⟩
            · exact h1
            · exact False.elim (hn h2)
          · intro hiT
            exact ⟨Or.inl hiT, fun hiK => Finset.disjoint_left.mp hdisj hiT hiK⟩
      · intro S hS
        have hKS := (Finset.mem_filter.mp hS).2.2
        have hsdiffEq : (Finset.univ \ K) \ (S \ K) = Finset.univ \ S := by
          ext i
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hinotK, hnotSK⟩ hiS
            exact hnotSK ⟨hiS, hinotK⟩
          · intro hinotS
            exact ⟨fun hiK => hinotS (hKS hiK), fun ⟨hiS, _⟩ => hinotS hiS⟩
        rw [hsdiffEq]
    rw [hsum_sub, inner_jordan_homog_eval (Finset.univ \ K) (d - K.card) st.2 c.2]
    have hMK : (Finset.univ \ K).card = b - K.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ K),
        Finset.card_univ, Fintype.card_fin]
    rw [hMK]
    by_cases hYZ : Y.card + Z.card ≤ d - K.card ∧ Y ∩ Z = ∅
    · have hfull : st.1 = c.1 ∧ (∀ i ∈ K, st.2 i = c.2 i) ∧
          K.card + Y.card + Z.card ≤ d ∧ Y ∩ Z = ∅ :=
        ⟨hsEq, huEq, by omega, hYZ.2⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true hYZ),
        ite_eq_left_of_eq_true _ _ (eq_true hfull)]
    · have hfull : ¬ (st.1 = c.1 ∧ (∀ i ∈ K, st.2 i = c.2 i) ∧
          K.card + Y.card + Z.card ≤ d ∧ Y ∩ Z = ∅) :=
        fun ⟨_, _, h1, h2⟩ => hYZ ⟨by omega, h2⟩
      rw [ite_eq_right_of_eq_false _ _ (eq_false hYZ),
        ite_eq_right_of_eq_false _ _ (eq_false hfull)]
  · have hfull : ¬ (st.1 = c.1 ∧ (∀ i ∈ K, st.2 i = c.2 i) ∧
        K.card + Y.card + Z.card ≤ d ∧ Y ∩ Z = ∅) :=
      fun ⟨h1, h2, h3, _⟩ => hbase ⟨h1, h2, by omega⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false hfull)]
    apply Finset.sum_eq_zero
    intro S hS
    have hSc : S.card = d := (Finset.mem_filter.mp hS).2
    by_cases hsEq : st.1 = c.1
    · by_cases hKS : K ⊆ S
      · have hKcard : K.card ≤ d := hSc ▸ Finset.card_le_card hKS
        have hnotu : ¬ (∀ i ∈ K, st.2 i = c.2 i) := fun hu => hbase ⟨hsEq, hu, hKcard⟩
        push Not at hnotu
        rcases hnotu with ⟨i₀, hi₀K, hne₀⟩
        have hz : (∏ i ∈ K, if st.2 i = c.2 i then (1 : ZMod 2) else 0) = 0 :=
          Finset.prod_eq_zero hi₀K (ite_eq_right_of_eq_false _ _ (eq_false hne₀))
        change (if st.1 = c.1 ∧ K ⊆ S then (1 : ZMod 2) else 0) *
            (∏ i ∈ K, if st.2 i = c.2 i then 1 else 0) * _ * _ = 0
        rw [hz, mul_zero, zero_mul, zero_mul]
      · have hfalse : ¬ (st.1 = c.1 ∧ outerSupp st.1 ⊆ S) := fun h => hKS h.2
        rw [ite_eq_right_of_eq_false _ _ (eq_false hfalse), zero_mul, zero_mul, zero_mul]
    · have hfalse : ¬ (st.1 = c.1 ∧ outerSupp st.1 ⊆ S) := fun h => hsEq h.1
      rw [ite_eq_right_of_eq_false _ _ (eq_false hfalse), zero_mul, zero_mul, zero_mul]

private abbrev KSet (b r : ℕ) : Finset (Finset (Fin b)) :=
  (Finset.univ : Finset (Finset (Fin b))).filter (fun K => K.card ≤ r)

private abbrev BlockIdx (b r : ℕ) : Type :=
  Σ K : KSet b r, ({i : Fin b // i ∈ K.1} → ZMod 2) × Fin (r - K.1.card + 1)

private def colZeroCount {b : ℕ} (c : PairIdx b) : ℕ :=
  ((Finset.univ \ outerSupp c.1).filter (fun i => c.2 i = 0)).card

private def fiberTag (b r : ℕ) (c : PairIdx b) : Option (BlockIdx b r) :=
  let K := outerSupp c.1
  if hK : K.card ≤ r then
    if hδ : colZeroCount c < r - K.card + 1 then
      some ⟨⟨K, Finset.mem_filter.mpr ⟨Finset.mem_univ K, hK⟩⟩,
        ((fun i => c.2 i.1), ⟨colZeroCount c, hδ⟩)⟩
    else none
  else none

private lemma mk_BlockIdx_eq {b r : ℕ} {K₁ K₂ : KSet b r}
    {u₁ : {i : Fin b // i ∈ K₁.1} → ZMod 2} {u₂ : {i : Fin b // i ∈ K₂.1} → ZMod 2}
    {δ₁ : Fin (r - K₁.1.card + 1)} {δ₂ : Fin (r - K₂.1.card + 1)}
    (hKval : K₁.1 = K₂.1)
    (hu : ∀ i (h₁ : i ∈ K₁.1) (h₂ : i ∈ K₂.1), u₁ ⟨i, h₁⟩ = u₂ ⟨i, h₂⟩)
    (hδ : δ₁.1 = δ₂.1) :
    (⟨K₁, (u₁, δ₁)⟩ : BlockIdx b r) = ⟨K₂, (u₂, δ₂)⟩ := by
  have hK : K₁ = K₂ := Subtype.ext hKval
  subst hK
  congr 1
  exact Prod.ext (funext fun ⟨i, hi⟩ => hu i hi hi) (Fin.ext hδ)

private lemma fiberTag_K {b r : ℕ} {c : PairIdx b} {α : BlockIdx b r}
    (hc : fiberTag b r c = some α) : outerSupp c.1 = α.1.1 := by
  dsimp [fiberTag] at hc
  split_ifs at hc with hK hδ
  exact congrArg (fun β : BlockIdx b r => β.1.1) (Option.some.inj hc)

private lemma fiberTag_δ {b r : ℕ} {c : PairIdx b} {α : BlockIdx b r}
    (hc : fiberTag b r c = some α) : colZeroCount c = α.2.2.1 := by
  dsimp [fiberTag] at hc
  split_ifs at hc with hK hδ
  exact congrArg (fun β : BlockIdx b r => β.2.2.1) (Option.some.inj hc)

private lemma fiberTag_u {b r : ℕ} {c : PairIdx b} {α : BlockIdx b r}
    (hc : fiberTag b r c = some α) (i : {i : Fin b // i ∈ α.1.1}) :
    c.2 i.1 = α.2.1 i := by
  rcases i with ⟨i, hi⟩
  dsimp [fiberTag] at hc
  split_ifs at hc with hK hδ
  have hinj := Option.some.inj hc
  have hfun := congrFun
    (congrArg (fun β : BlockIdx b r => fun j : Fin b =>
      if h : j ∈ β.1.1 then β.2.1 ⟨j, h⟩ else 0) hinj) i
  dsimp at hfun
  have hiL : i ∈ outerSupp c.1 := by
    have hKeq : outerSupp c.1 = α.1.1 := congrArg (fun β : BlockIdx b r => β.1.1) hinj
    rwa [hKeq]
  rw [ite_eq_left_of_eq_true _ _ (eq_true hiL), dite_eq_left_of_eq_true (eq_true hi)] at hfun
  exact hfun

private lemma card_compl_sub {b : ℕ} (K : Finset (Fin b)) :
    Fintype.card {i : Fin b // i ∉ K} = b - K.card := by
  have hEq : (Finset.univ : Finset (Fin b)).filter (fun i => i ∉ K) = Kᶜ := by
    ext i; simp
  rw [Fintype.card_subtype, hEq, Finset.card_compl, Fintype.card_fin]

private noncomputable def eCompl {b : ℕ} (K : Finset (Fin b)) :
    Fin (b - K.card) ≃ {i : Fin b // i ∉ K} :=
  (Fintype.equivFinOfCardEq (card_compl_sub K)).symm

private def sVec {b : ℕ} (K : Finset (Fin b)) : Fin b → ZMod 2 :=
  fun i => if i ∈ K then 1 else 0

private lemma outerSupp_sVec {b : ℕ} (K : Finset (Fin b)) : outerSupp (sVec K) = K := by
  ext i; simp [outerSupp, sVec]

private noncomputable def toSlice {b r : ℕ} (α : BlockIdx b r)
    (c : {c : PairIdx b // fiberTag b r c = some α}) :
    HammingSlice (b - α.1.1.card) α.2.2.1 :=
  ⟨Finset.univ.filter (fun j : Fin (b - α.1.1.card) => c.1.2 (eCompl α.1.1 j).1 = 0), by
    have hKeq := fiberTag_K c.2
    have hδeq := fiberTag_δ c.2
    rw [← hδeq]
    dsimp [colZeroCount]
    rw [hKeq]
    refine Finset.card_bij (fun j _ => (eCompl α.1.1 j).1) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (eCompl α.1.1 j).2⟩, hj⟩
    · intro j₁ _ j₂ _ hEq
      exact (eCompl α.1.1).injective (Subtype.ext hEq)
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hisdiff, hi0⟩
      have hinot : i ∉ α.1.1 := (Finset.mem_sdiff.mp hisdiff).2
      let j := (eCompl α.1.1).symm ⟨i, hinot⟩
      refine ⟨j, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, j, Equiv.apply_symm_apply, hi0]
      · simp [j]⟩

private noncomputable def fromSliceRaw {b r : ℕ} (α : BlockIdx b r)
    (Z : HammingSlice (b - α.1.1.card) α.2.2.1) : PairIdx b :=
  (sVec α.1.1, fun i =>
    if h : i ∈ α.1.1 then α.2.1 ⟨i, h⟩
    else if (eCompl α.1.1).symm ⟨i, h⟩ ∈ Z.1 then 0 else 1)

private lemma fromSliceRaw_tag {b r : ℕ} (α : BlockIdx b r)
    (Z : HammingSlice (b - α.1.1.card) α.2.2.1) :
    fiberTag b r (fromSliceRaw α Z) = some α := by
  have hKr : α.1.1.card ≤ r := (Finset.mem_filter.mp α.1.2).2
  have hcz : colZeroCount (fromSliceRaw α Z) = α.2.2.1 := by
    dsimp [colZeroCount, fromSliceRaw]
    rw [outerSupp_sVec α.1.1]
    trans Z.1.card
    · refine Finset.card_bij
        (fun i hi => (eCompl α.1.1).symm
          ⟨i, (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).1).2⟩)
        ?_ ?_ ?_
      · intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hisdiff, hi0⟩
        have hinot : i ∉ α.1.1 := (Finset.mem_sdiff.mp hisdiff).2
        simp only [hinot, ↓reduceDIte] at hi0
        by_cases hmem : (eCompl α.1.1).symm ⟨i, hinot⟩ ∈ Z.1
        · exact hmem
        · simp [hmem] at hi0
      · intro i₁ _ i₂ _ hEq
        have := congrArg (eCompl α.1.1) hEq
        simp only [Equiv.apply_symm_apply] at this
        exact congrArg Subtype.val this
      · intro j hj
        let iSub := eCompl α.1.1 j
        refine ⟨iSub.1, ?_, (eCompl α.1.1).symm_apply_apply j⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, iSub.2⟩, ?_⟩
        simp only [iSub.2, ↓reduceDIte]
        have hsym : (eCompl α.1.1).symm ⟨iSub.1, iSub.2⟩ = j := (eCompl α.1.1).symm_apply_apply j
        rw [hsym, ite_eq_left_of_eq_true _ _ (eq_true hj)]
    · exact Z.2
  dsimp [fiberTag]
  have hK_fs : outerSupp (fromSliceRaw α Z).1 = α.1.1 := outerSupp_sVec α.1.1
  have hK_le : (outerSupp (fromSliceRaw α Z).1).card ≤ r := by
    rw [hK_fs]; exact hKr
  have hδ_lt : colZeroCount (fromSliceRaw α Z) <
      r - (outerSupp (fromSliceRaw α Z).1).card + 1 := by
    rw [hcz, hK_fs]; exact α.2.2.2
  rw [dite_eq_left_of_eq_true (eq_true hK_le), dite_eq_left_of_eq_true (eq_true hδ_lt)]
  congr 1
  cases α with | mk Kα pα =>
  rcases pα with ⟨uα, δα⟩
  refine mk_BlockIdx_eq hK_fs (fun i _ hi₂ => ?_) hcz
  dsimp [fromSliceRaw]
  exact dite_eq_left_of_eq_true (eq_true hi₂)

private noncomputable def eFiber {b r : ℕ} (α : BlockIdx b r) :
    {c : PairIdx b // fiberTag b r c = some α} ≃ HammingSlice (b - α.1.1.card) α.2.2.1 where
  toFun := toSlice α
  invFun Z := ⟨fromSliceRaw α Z, fromSliceRaw_tag α Z⟩
  left_inv c := by
    apply Subtype.ext
    have hKeq := fiberTag_K c.2
    have huEq := fiberTag_u c.2
    refine Prod.ext ?_ ?_
    · ext i
      dsimp [fromSliceRaw, sVec]
      by_cases hi : i ∈ α.1.1
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hi)]
        rw [← hKeq] at hi
        exact ((Finset.mem_filter.mp hi).2).symm
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hi)]
        rw [← hKeq] at hi
        have hne1 : c.1.1 i ≠ 1 := fun h1 => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)
        exact (zmod2_eq_zero_of_ne_one hne1).symm
    · ext i
      dsimp [fromSliceRaw]
      by_cases hi : i ∈ α.1.1
      · rw [dite_eq_left_of_eq_true (eq_true hi)]
        exact (huEq ⟨i, hi⟩).symm
      · rw [dite_eq_right_of_eq_false (eq_false hi)]
        have hmem_iff : ((eCompl α.1.1).symm ⟨i, hi⟩ ∈ (toSlice α c).1) ↔ (c.1.2 i = 0) := by
          dsimp [toSlice]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
        by_cases h0 : c.1.2 i = 0
        · rw [ite_eq_left_of_eq_true _ _ (eq_true (hmem_iff.mpr h0)), h0]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => h0 (hmem_iff.mp h)))]
          exact (zmod2_eq_one_of_ne_zero h0).symm
  right_inv Z := by
    apply Subtype.ext
    ext j
    dsimp [toSlice, fromSliceRaw]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hinot : (eCompl α.1.1 j).1 ∉ α.1.1 := (eCompl α.1.1 j).2
    rw [dite_eq_right_of_eq_false (eq_false hinot)]
    have hsym : (eCompl α.1.1).symm ⟨(eCompl α.1.1 j).1, hinot⟩ = j :=
      (eCompl α.1.1).symm_apply_apply j
    rw [hsym]
    by_cases hj : j ∈ Z.1 <;> simp [hj]

private def κOf {b r : ℕ} (α : BlockIdx b r) : ℕ :=
  min α.2.2.1 (r - α.1.1.card - α.2.2.1)

private noncomputable def ΦFiber {b r : ℕ} (α : BlockIdx b r) :
    (HammingSlice (b - α.1.1.card) α.2.2.1 → ZMod 2) ≃ₗ[ZMod 2]
      ({c : PairIdx b // fiberTag b r c = some α} → ZMod 2) :=
  LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (eFiber α)

private noncomputable def fiberSubspace (b r : ℕ) (α : BlockIdx b r) :
    Submodule (ZMod 2) ({c : PairIdx b // fiberTag b r c = some α} → ZMod 2) :=
  Submodule.map (ΦFiber α : _ →ₗ[ZMod 2] _)
    (sliceSpace (b - α.1.1.card) α.2.2.1 (κOf α))

private lemma disj_indicator_in_sliceSpace (m d₀ t₀ : ℕ) (Y₀ : Finset (Fin m))
    (hY₀ : Y₀.card ≤ t₀ - d₀) :
    (fun Z : HammingSlice m d₀ => if Y₀ ∩ Z.1 = ∅ then (1 : ZMod 2) else 0) ∈
      sliceSpace m d₀ (min d₀ (t₀ - d₀)) := by
  have hEq : (fun Z : HammingSlice m d₀ => if Y₀ ∩ Z.1 = ∅ then (1 : ZMod 2) else 0) =
      ∑ S ∈ Y₀.powerset.filter (fun S => S.card ≤ d₀), sliceMonomial m d₀ S := by
    ext Z
    simp only [Finset.sum_apply, sliceMonomial]
    have hdrop : (∑ S ∈ Y₀.powerset.filter (fun S => S.card ≤ d₀),
          if S ⊆ Z.1 then (1 : ZMod 2) else 0) =
        ∑ S ∈ Y₀.powerset, if S ⊆ Z.1 then (1 : ZMod 2) else 0 := by
      rw [← Finset.sum_filter_add_sum_filter_not Y₀.powerset (fun S => S.card ≤ d₀)]
      have hz : (∑ S ∈ Y₀.powerset.filter (fun S => ¬ (S.card ≤ d₀)),
          if S ⊆ Z.1 then (1 : ZMod 2) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro S hS
        have hgt : ¬ (S.card ≤ d₀) := (Finset.mem_filter.mp hS).2
        have hnsub : ¬ (S ⊆ Z.1) := fun hsub => hgt (Z.2 ▸ Finset.card_le_card hsub)
        exact ite_eq_right_of_eq_false _ _ (eq_false hnsub)
      rw [hz, add_zero]
    rw [hdrop]
    have hpow : (∑ S ∈ Y₀.powerset, if S ⊆ Z.1 then (1 : ZMod 2) else 0) =
        ∑ _S ∈ (Y₀ ∩ Z.1).powerset, (1 : ZMod 2) := by
      rw [← Finset.sum_filter]
      congr 1; ext S; simp [Finset.subset_inter_iff]
    rw [hpow, sum_powerset_one_zmod2]
  rw [hEq]
  refine Submodule.sum_mem _ fun S hS => ?_
  rcases Finset.mem_filter.mp hS with ⟨hSpow, hSd₀⟩
  have hSY : S.card ≤ Y₀.card := Finset.card_le_card (Finset.mem_powerset.mp hSpow)
  apply Submodule.subset_span
  exact ⟨S, le_min hSd₀ (hSY.trans hY₀), rfl⟩

private lemma conjFiltration_none_and_rest (b r : ℕ) :
    (∀ f ∈ conjFiltration b r, ∀ c : PairIdx b, fiberTag b r c = none → f c = 0) ∧
    (∀ f ∈ conjFiltration b r, ∀ α : BlockIdx b r,
      (fun c : {c : PairIdx b // fiberTag b r c = some α} => f c.1) ∈ fiberSubspace b r α) := by
  let VGood : Submodule (ZMod 2) (PairIdx b → ZMod 2) :=
    { carrier := {f | (∀ c : PairIdx b, fiberTag b r c = none → f c = 0) ∧
        (∀ α : BlockIdx b r,
          (fun c : {c : PairIdx b // fiberTag b r c = some α} => f c.1) ∈ fiberSubspace b r α)}
      zero_mem' := ⟨fun _ _ => rfl, fun α => Submodule.zero_mem (fiberSubspace b r α)⟩
      add_mem' := fun {f₁ f₂} h₁ h₂ =>
        ⟨fun c hc => by simp [h₁.1 c hc, h₂.1 c hc],
         fun α => Submodule.add_mem (fiberSubspace b r α) (h₁.2 α) (h₂.2 α)⟩
      smul_mem' := fun a {f} hf =>
        ⟨fun c hc => by simp [hf.1 c hc],
         fun α => Submodule.smul_mem (fiberSubspace b r α) a (hf.2 α)⟩ }
  suffices hle : conjFiltration b r ≤ VGood by
    exact ⟨fun f hf => (hle hf).1, fun f hf => (hle hf).2⟩
  dsimp [conjFiltration]
  refine iSup_le fun d => iSup_le fun hd => ?_
  have hdr : d ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  rw [Submodule.span_le]
  rintro _ ⟨st, rfl⟩
  refine ⟨?_, ?_⟩
  · intro c htag
    rw [jordanHomogU_entry b d st c]
    refine ite_eq_right_of_eq_false _ _ (eq_false ?_)
    rintro ⟨hsEq, _, hsum_le, _⟩
    have hKc : outerSupp c.1 = outerSupp st.1 := by rw [hsEq]
    have hKr : (outerSupp c.1).card ≤ r := by rw [hKc]; omega
    have hδlt : colZeroCount c < r - (outerSupp c.1).card + 1 := by
      dsimp [colZeroCount]; rw [hKc]; omega
    dsimp [fiberTag] at htag
    rw [dite_eq_left_of_eq_true (eq_true hKr), dite_eq_left_of_eq_true (eq_true hδlt)] at htag
    exact Option.some_ne_none _ htag
  · intro α
    let K := outerSupp st.1
    let Yraw := (Finset.univ \ K).filter (fun i => st.2 i = 1)
    by_cases hmatch : K = α.1.1 ∧ (∀ i : {i : Fin b // i ∈ α.1.1}, st.2 i.1 = α.2.1 i) ∧
        K.card + Yraw.card + α.2.2.1 ≤ d
    · rcases hmatch with ⟨hKα, huα, hsum_le⟩
      let Yfin : Finset (Fin (b - α.1.1.card)) :=
        Finset.univ.filter (fun j => st.2 (eCompl α.1.1 j).1 = 1)
      have hYfin_card : Yfin.card = Yraw.card := by
        dsimp [Yfin, Yraw]
        rw [hKα]
        refine Finset.card_bij (fun j _ => (eCompl α.1.1 j).1) ?_ ?_ ?_
        · intro j hj
          have hj1 := (Finset.mem_filter.mp hj).2
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (eCompl α.1.1 j).2⟩, hj1⟩
        · intro j₁ _ j₂ _ h; exact (eCompl α.1.1).injective (Subtype.ext h)
        · intro i hi
          rcases Finset.mem_filter.mp hi with ⟨his, hi1⟩
          have hinot : i ∉ α.1.1 := (Finset.mem_sdiff.mp his).2
          refine ⟨(eCompl α.1.1).symm ⟨i, hinot⟩, ?_, by simp⟩
          simp [hi1]
      let coeff : ZMod 2 :=
        (((b - K.card - (Yraw.card + α.2.2.1)).choose
            (d - K.card - (Yraw.card + α.2.2.1)) : ℕ) : ZMod 2)
      let gSlice : HammingSlice (b - α.1.1.card) α.2.2.1 → ZMod 2 :=
        coeff • fun Z => if Yfin ∩ Z.1 = ∅ then (1 : ZMod 2) else 0
      have hg_in : gSlice ∈ sliceSpace (b - α.1.1.card) α.2.2.1 (κOf α) := by
        apply Submodule.smul_mem
        apply disj_indicator_in_sliceSpace
        have hKc_eq : K.card = α.1.1.card := congrArg Finset.card hKα
        rw [hYfin_card]
        omega
      refine ⟨gSlice, hg_in, ?_⟩
      ext c
      change gSlice (eFiber α c) = jordanHomogU b d st c.1
      rw [jordanHomogU_entry b d st c.1]
      have hKc_eq : outerSupp c.1.1 = K := (fiberTag_K c.2).trans hKα.symm
      have hsEq : st.1 = c.1.1 := by
        ext i
        by_cases hi : i ∈ K
        · have hi1 : st.1 i = 1 := (Finset.mem_filter.mp hi).2
          have hic : i ∈ outerSupp c.1.1 := by rw [hKc_eq]; exact hi
          have hi2 : c.1.1 i = 1 := (Finset.mem_filter.mp hic).2
          rw [hi1, hi2]
        · have hn1 : st.1 i ≠ 1 := fun h1 => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)
          have hn2 : c.1.1 i ≠ 1 := fun h1 =>
            hi (hKc_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)
          rw [zmod2_eq_zero_of_ne_one hn1, zmod2_eq_zero_of_ne_one hn2]
      have huEq : ∀ i ∈ K, st.2 i = c.1.2 i := by
        intro i hi
        have hiα : i ∈ α.1.1 := hKα ▸ hi
        rw [huα ⟨i, hiα⟩, (fiberTag_u c.2 ⟨i, hiα⟩).symm]
      let Zraw := (Finset.univ \ K).filter (fun i => c.1.2 i = 0)
      have hZraw_card : Zraw.card = α.2.2.1 := by
        have h1 : colZeroCount c.1 = α.2.2.1 := fiberTag_δ c.2
        dsimp [Zraw, colZeroCount] at h1 ⊢
        rw [← hsEq] at h1
        exact h1
      have hYZ_iff : (Yfin ∩ (eFiber α c).1 = ∅) ↔ (Yraw ∩ Zraw = ∅) := by
        have hce : (eFiber α c) = toSlice α c := rfl
        rw [hce]
        constructor
        · intro hemp
          ext i
          simp only [Finset.mem_inter, Finset.notMem_empty, iff_false]
          rintro ⟨hiY, hiZ⟩
          have hinot : i ∉ α.1.1 := hKα ▸ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hiY).1).2
          let j := (eCompl α.1.1).symm ⟨i, hinot⟩
          have hj1 : (eCompl α.1.1 j).1 = i := by simp [j]
          have hjY : j ∈ Yfin := Finset.mem_filter.mpr
            ⟨Finset.mem_univ j, by rw [hj1]; exact (Finset.mem_filter.mp hiY).2⟩
          have hjZ : j ∈ (toSlice α c).1 := Finset.mem_filter.mpr
            ⟨Finset.mem_univ j, by rw [hj1]; exact (Finset.mem_filter.mp hiZ).2⟩
          have : j ∈ Yfin ∩ (toSlice α c).1 := Finset.mem_inter.mpr ⟨hjY, hjZ⟩
          rw [hemp] at this
          exact Finset.notMem_empty j this
        · intro hemp
          ext j
          simp only [Finset.mem_inter, Finset.notMem_empty, iff_false]
          rintro ⟨hjY, hjZ⟩
          let iSub := eCompl α.1.1 j
          have hiK : iSub.1 ∉ K := hKα.symm ▸ iSub.2
          have hiY : iSub.1 ∈ Yraw := Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiK⟩, (Finset.mem_filter.mp hjY).2⟩
          have hiZ : iSub.1 ∈ Zraw := Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiK⟩, (Finset.mem_filter.mp hjZ).2⟩
          have : iSub.1 ∈ Yraw ∩ Zraw := Finset.mem_inter.mpr ⟨hiY, hiZ⟩
          rw [hemp] at this
          exact Finset.notMem_empty iSub.1 this
      change coeff * (if Yfin ∩ (eFiber α c).1 = ∅ then (1 : ZMod 2) else 0) = _
      by_cases hYZ : Yraw ∩ Zraw = ∅
      · have hYZ' : Yfin ∩ (eFiber α c).1 = ∅ := hYZ_iff.mpr hYZ
        have hcond_c : st.1 = c.1.1 ∧ (∀ i ∈ K, st.2 i = c.1.2 i) ∧
            K.card + Yraw.card + Zraw.card ≤ d ∧ Yraw ∩ Zraw = ∅ :=
          ⟨hsEq, huEq, hZraw_card ▸ hsum_le, hYZ⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hYZ'), mul_one,
          ite_eq_left_of_eq_true _ _ (eq_true hcond_c)]
        dsimp [coeff]
        rw [hZraw_card]
      · have hYZ' : Yfin ∩ (eFiber α c).1 ≠ ∅ := fun h => hYZ (hYZ_iff.mp h)
        have hcond_c : ¬ (st.1 = c.1.1 ∧ (∀ i ∈ K, st.2 i = c.1.2 i) ∧
            K.card + Yraw.card + Zraw.card ≤ d ∧ Yraw ∩ Zraw = ∅) := fun h => hYZ h.2.2.2
        rw [ite_eq_right_of_eq_false _ _ (eq_false hYZ'), mul_zero,
          ite_eq_right_of_eq_false _ _ (eq_false hcond_c)]
    · refine ⟨0, Submodule.zero_mem _, ?_⟩
      ext c
      change (0 : ZMod 2) = jordanHomogU b d st c.1
      rw [jordanHomogU_entry b d st c.1]
      symm
      refine ite_eq_right_of_eq_false _ _ (eq_false ?_)
      rintro ⟨hsEq, huEq, hsum_le, _⟩
      have hKα : K = α.1.1 := by
        dsimp [K]; rw [hsEq]; exact fiberTag_K c.2
      have huα : ∀ i : {i : Fin b // i ∈ α.1.1}, st.2 i.1 = α.2.1 i := by
        intro i
        have hiK : i.1 ∈ outerSupp st.1 := by
          have hEq : outerSupp st.1 = α.1.1 := hKα
          rw [hEq]; exact i.2
        rw [huEq i.1 hiK]
        exact fiberTag_u c.2 i
      have hZcard : ((Finset.univ \ outerSupp st.1).filter (fun i => c.1.2 i = 0)).card = α.2.2.1 := by
        have h1 : colZeroCount c.1 = α.2.2.1 := fiberTag_δ c.2
        dsimp [colZeroCount] at h1
        rw [← hsEq] at h1
        exact h1
      rw [hZcard] at hsum_le
      exact hmatch ⟨hKα, huα, hsum_le⟩

private noncomputable def basisEVec {b r : ℕ} (α : BlockIdx b r)
    (Y : Finset (Fin (b - α.1.1.card))) (v : ℕ) : PairIdx b → ZMod 2 :=
  let K := α.1.1
  let uK := α.2.1
  fun c =>
    if outerSupp c.1 = K ∧ (∀ i : {i : Fin b // i ∈ K}, c.2 i.1 = uK i) ∧
        Y.card + colZeroCount c = v ∧
        ((Finset.univ \ K).filter (fun i =>
          if hnot : i ∉ K then (eCompl K).symm ⟨i, hnot⟩ ∈ Y else False)) ∩
          ((Finset.univ \ K).filter (fun i => c.2 i = 0)) = ∅ then 1
    else 0

private lemma basisEVec_mem_conjFiltration {b r : ℕ} (α : BlockIdx b r)
    (v : ℕ) (hv : v ≤ r - α.1.1.card) (Y : Finset (Fin (b - α.1.1.card))) :
    basisEVec α Y v ∈ conjFiltration b r := by
  let K := α.1.1
  let uK := α.2.1
  have hKr : K.card ≤ r := (Finset.mem_filter.mp α.1.2).2
  induction v using Nat.strong_induction_on with
  | h v ihv =>
    by_cases hYv : Y.card ≤ v
    · let st : PairIdx b :=
        (sVec K, fun i =>
          if h : i ∈ K then uK ⟨i, h⟩
          else if (eCompl K).symm ⟨i, h⟩ ∈ Y then 1 else 0)
      have hst_K : outerSupp st.1 = K := outerSupp_sVec K
      let Yraw := (Finset.univ \ K).filter (fun i => st.2 i = 1)
      have hYraw_eq : Yraw = (Finset.univ \ K).filter (fun i =>
          if hnot : i ∉ K then (eCompl K).symm ⟨i, hnot⟩ ∈ Y else False) := by
        ext i
        simp only [Yraw, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
        constructor <;> rintro ⟨hinot, h1⟩ <;> refine ⟨hinot, ?_⟩
        · dsimp [st] at h1
          rw [dite_eq_right_of_eq_false (eq_false hinot)] at h1
          rw [dite_eq_left_of_eq_true (eq_true hinot)]
          by_cases hm : (eCompl K).symm ⟨i, hinot⟩ ∈ Y
          · exact hm
          · simp [hm] at h1
        · rw [dite_eq_left_of_eq_true (eq_true hinot)] at h1
          dsimp [st]
          rw [dite_eq_right_of_eq_false (eq_false hinot),
            ite_eq_left_of_eq_true _ _ (eq_true h1)]
      have hYraw_card : Yraw.card = Y.card := by
        rw [hYraw_eq]
        refine Finset.card_bij
          (fun i hi => (eCompl K).symm ⟨i, (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).1).2⟩)
          ?_ ?_ ?_
        · intro i hi
          rcases Finset.mem_filter.mp hi with ⟨his, hmem⟩
          have hinot : i ∉ K := (Finset.mem_sdiff.mp his).2
          simpa [hinot] using hmem
        · intro i₁ _ i₂ _ hEq
          have := congrArg (eCompl K) hEq
          simpa using congrArg Subtype.val this
        · intro j hj
          let iSub := eCompl K j
          refine ⟨iSub.1, ?_, (eCompl K).symm_apply_apply j⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, iSub.2⟩, ?_⟩
          rw [dite_eq_left_of_eq_true (eq_true iSub.2), (eCompl K).symm_apply_apply j]
          exact hj
      have hrow_in_VJ : jordanHomogU b (K.card + v) st ∈ conjFiltration b r := by
        dsimp [conjFiltration]
        refine Submodule.mem_iSup_of_mem (K.card + v) ?_
        refine Submodule.mem_iSup_of_mem (Finset.mem_range.mpr (by dsimp [K] at *; omega)) ?_
        exact Submodule.subset_span ⟨st, rfl⟩
      have hrow_decomp :
          basisEVec α Y v = jordanHomogU b (K.card + v) st +
            ∑ u ∈ Finset.range v,
              (((b - K.card - u).choose (v - u) : ℕ) : ZMod 2) • basisEVec α Y u := by
        ext c
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [jordanHomogU_entry b (K.card + v) st c]
        have hs_iff : (st.1 = c.1) ↔ (outerSupp c.1 = K) := by
          constructor
          · intro h; rw [← h]; exact hst_K
          · intro h
            ext i
            dsimp [st, sVec]
            by_cases hi : i ∈ K
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hi)]
              rw [← h] at hi
              exact ((Finset.mem_filter.mp hi).2).symm
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hi)]
              rw [← h] at hi
              exact (zmod2_eq_zero_of_ne_one
                (fun h1 => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩))).symm
        have hu_iff : (∀ i ∈ outerSupp st.1, st.2 i = c.2 i) ↔
            (∀ i : {i : Fin b // i ∈ K}, c.2 i.1 = uK i) := by
          rw [hst_K]
          constructor
          · intro h ⟨i, hi⟩
            have := (h i hi).symm
            dsimp [st] at this
            rwa [dite_eq_left_of_eq_true (eq_true hi)] at this
          · intro h i hi
            dsimp [st]
            rw [dite_eq_left_of_eq_true (eq_true hi)]
            exact (h ⟨i, hi⟩).symm
        let Zc := (Finset.univ \ K).filter (fun i => c.2 i = 0)
        by_cases hBc : outerSupp c.1 = K ∧
            (∀ i : {i : Fin b // i ∈ K}, c.2 i.1 = uK i) ∧ Yraw ∩ Zc = ∅
        · rcases hBc with ⟨hKc, huc, hdisjc⟩
          have hZcc : Zc.card = colZeroCount c := by dsimp [Zc, colZeroCount]; rw [hKc]
          let u₀ := Y.card + colZeroCount c
          by_cases hu₀_le : u₀ ≤ v
          · have hMJU_c :
                (if st.1 = c.1 ∧ (∀ i ∈ outerSupp st.1, st.2 i = c.2 i) ∧
                    (outerSupp st.1).card +
                      ((Finset.univ \ outerSupp st.1).filter (fun i => st.2 i = 1)).card +
                      ((Finset.univ \ outerSupp st.1).filter (fun i => c.2 i = 0)).card ≤
                        K.card + v ∧
                    ((Finset.univ \ outerSupp st.1).filter (fun i => st.2 i = 1)) ∩
                      ((Finset.univ \ outerSupp st.1).filter (fun i => c.2 i = 0)) = ∅ then
                  (((b - (outerSupp st.1).card -
                      (((Finset.univ \ outerSupp st.1).filter (fun i => st.2 i = 1)).card +
                        ((Finset.univ \ outerSupp st.1).filter (fun i => c.2 i = 0)).card)).choose
                    (K.card + v - (outerSupp st.1).card -
                      (((Finset.univ \ outerSupp st.1).filter (fun i => st.2 i = 1)).card +
                        ((Finset.univ \ outerSupp st.1).filter (fun i => c.2 i = 0)).card)) : ℕ) :
                    ZMod 2)
                else 0) =
                  (((b - K.card - u₀).choose (v - u₀) : ℕ) : ZMod 2) := by
              have htrue : st.1 = c.1 ∧ (∀ i ∈ outerSupp st.1, st.2 i = c.2 i) ∧
                  (outerSupp st.1).card +
                    ((Finset.univ \ outerSupp st.1).filter (fun i => st.2 i = 1)).card +
                    ((Finset.univ \ outerSupp st.1).filter (fun i => c.2 i = 0)).card ≤
                      K.card + v ∧
                  ((Finset.univ \ outerSupp st.1).filter (fun i => st.2 i = 1)) ∩
                    ((Finset.univ \ outerSupp st.1).filter (fun i => c.2 i = 0)) = ∅ := by
                refine ⟨hs_iff.mpr hKc, hu_iff.mpr huc, ?_, ?_⟩
                · simp only [hst_K]
                  change K.card + Yraw.card + Zc.card ≤ K.card + v
                  rw [hYraw_card, hZcc]; dsimp [u₀] at hu₀_le; omega
                · simp only [hst_K]; exact hdisjc
              rw [ite_eq_left_of_eq_true _ _ (eq_true htrue)]
              simp only [hst_K]
              change (((b - K.card - (Yraw.card + Zc.card)).choose
                (K.card + v - K.card - (Yraw.card + Zc.card)) : ℕ) : ZMod 2) = _
              rw [hYraw_card, hZcc, Nat.add_sub_cancel_left]
            rw [hMJU_c]
            have heVec_eval : ∀ u : ℕ,
                basisEVec α Y u c = if u₀ = u then 1 else 0 := by
              intro u
              dsimp [basisEVec]
              have hdisjc' : ((Finset.univ \ α.1.1).filter (fun i =>
                  if hnot : i ∉ α.1.1 then (eCompl α.1.1).symm ⟨i, hnot⟩ ∈ Y else False)) ∩
                  Zc = ∅ := by
                rw [← hYraw_eq]; exact hdisjc
              have hP : (outerSupp c.1 = α.1.1 ∧
                  (∀ i : {i : Fin b // i ∈ α.1.1}, c.2 i.1 = α.2.1 i) ∧
                  Y.card + colZeroCount c = u ∧
                  ((Finset.univ \ α.1.1).filter (fun i =>
                    if hnot : i ∉ α.1.1 then (eCompl α.1.1).symm ⟨i, hnot⟩ ∈ Y else False)) ∩
                    ((Finset.univ \ α.1.1).filter (fun i => c.2 i = 0)) = ∅) ↔ (u₀ = u) :=
                ⟨fun h => h.2.2.1, fun hu => ⟨hKc, huc, hu, hdisjc'⟩⟩
              by_cases hu : u₀ = u
              · rw [ite_eq_left_of_eq_true _ _ (eq_true hu)]
                exact ite_eq_left_of_eq_true _ _ (eq_true (hP.mpr hu))
              · rw [ite_eq_right_of_eq_false _ _ (eq_false hu)]
                exact ite_eq_right_of_eq_false _ _ (eq_false fun h => hu (hP.mp h))
            simp_rw [heVec_eval]
            by_cases huv : u₀ = v
            · subst huv
              simp only [↓reduceIte, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one]
              have hz : (∑ u ∈ Finset.range u₀,
                  (((b - K.card - u).choose (u₀ - u) : ℕ) : ZMod 2) *
                    (if u₀ = u then 1 else 0)) = 0 := by
                apply Finset.sum_eq_zero
                intro u hu
                have hne : u₀ ≠ u := ne_of_gt (Finset.mem_range.mp hu)
                rw [ite_eq_right_of_eq_false _ _ (eq_false hne), mul_zero]
              rw [hz, add_zero]
            · have hult : u₀ < v := lt_of_le_of_ne hu₀_le huv
              rw [ite_eq_right_of_eq_false _ _ (eq_false huv)]
              rw [Finset.sum_eq_single u₀]
              · simp only [↓reduceIte, mul_one, zmod2_add_self]
              · intro u _ hne
                rw [ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm hne)), mul_zero]
              · intro hnot
                exact False.elim (hnot (Finset.mem_range.mpr hult))
          · have he0 : ∀ u ≤ v, basisEVec α Y u c = 0 := by
              intro u hu
              dsimp [basisEVec]
              refine ite_eq_right_of_eq_false (1 : ZMod 2) 0 (eq_false fun h => ?_)
              have hEq : u₀ = u := h.2.2.1
              exact hu₀_le (hEq ▸ hu)
            rw [he0 v (le_refl v)]
            have hm0 :
                (if st.1 = c.1 ∧ (∀ i ∈ outerSupp st.1, st.2 i = c.2 i) ∧
                    (outerSupp st.1).card +
                      ((Finset.univ \ outerSupp st.1).filter (fun i => st.2 i = 1)).card +
                      ((Finset.univ \ outerSupp st.1).filter (fun i => c.2 i = 0)).card ≤
                        K.card + v ∧
                    ((Finset.univ \ outerSupp st.1).filter (fun i => st.2 i = 1)) ∩
                      ((Finset.univ \ outerSupp st.1).filter (fun i => c.2 i = 0)) = ∅ then
                  (((b - (outerSupp st.1).card -
                      (((Finset.univ \ outerSupp st.1).filter (fun i => st.2 i = 1)).card +
                        ((Finset.univ \ outerSupp st.1).filter (fun i => c.2 i = 0)).card)).choose
                    (K.card + v - (outerSupp st.1).card -
                      (((Finset.univ \ outerSupp st.1).filter (fun i => st.2 i = 1)).card +
                        ((Finset.univ \ outerSupp st.1).filter (fun i => c.2 i = 0)).card)) : ℕ) :
                    ZMod 2)
                else 0) = 0 := by
              refine ite_eq_right_of_eq_false _ _ (eq_false ?_)
              simp only [hst_K]
              rintro ⟨_, _, hle_sum, _⟩
              change K.card + Yraw.card + Zc.card ≤ K.card + v at hle_sum
              rw [hYraw_card, hZcc] at hle_sum
              exact hu₀_le (by dsimp [u₀]; omega)
            rw [hm0, zero_add]
            symm
            apply Finset.sum_eq_zero
            intro u hu
            rw [he0 u (le_of_lt (Finset.mem_range.mp hu)), mul_zero]
        · have he0 : ∀ u : ℕ, basisEVec α Y u c = 0 := by
            intro u
            dsimp [basisEVec]
            refine ite_eq_right_of_eq_false (1 : ZMod 2) 0 (eq_false fun ⟨h1, h2, _, h4⟩ => ?_)
            rw [← hYraw_eq] at h4
            exact hBc ⟨h1, h2, h4⟩
          simp_rw [he0, mul_zero, Finset.sum_const_zero, add_zero]
          symm
          refine ite_eq_right_of_eq_false _ _ (eq_false ?_)
          rintro ⟨h1, h2, _, h4⟩
          have hKc : outerSupp c.1 = K := hs_iff.mp h1
          have huc : ∀ i : {i : Fin b // i ∈ K}, c.2 i.1 = uK i := hu_iff.mp h2
          simp only [hst_K] at h4
          exact hBc ⟨hKc, huc, h4⟩
      rw [hrow_decomp]
      refine Submodule.add_mem _ hrow_in_VJ (Submodule.sum_mem _ fun u hu => ?_)
      have hult : u < v := Finset.mem_range.mp hu
      exact Submodule.smul_mem _ _ (ihv u hult (le_of_lt (lt_of_lt_of_le hult hv)))
    · have hzero : basisEVec α Y v = 0 := by
        ext c
        dsimp [basisEVec]
        exact ite_eq_right_of_eq_false (1 : ZMod 2) 0 (eq_false fun h => hYv (by have := h.2.2.1; omega))
      rw [hzero]
      exact Submodule.zero_mem _

private lemma conjFiltration_ext (b r : ℕ) (α : BlockIdx b r)
    (g : {c : PairIdx b // fiberTag b r c = some α} → ZMod 2)
    (hg : g ∈ fiberSubspace b r α) :
    (fun c : PairIdx b => if h : fiberTag b r c = some α then g ⟨c, h⟩ else 0) ∈
      conjFiltration b r := by
  let K := α.1.1
  let uK := α.2.1
  have hKr : K.card ≤ r := (Finset.mem_filter.mp α.1.2).2
  let extMap : ({c : PairIdx b // fiberTag b r c = some α} → ZMod 2) →ₗ[ZMod 2]
      (PairIdx b → ZMod 2) :=
    { toFun := fun f c => if h : fiberTag b r c = some α then f ⟨c, h⟩ else 0
      map_add' := fun f₁ f₂ => by
        ext c; by_cases h : fiberTag b r c = some α <;> simp [h]
      map_smul' := fun a f => by
        ext c; by_cases h : fiberTag b r c = some α <;> simp [h] }
  suffices hle : Submodule.map (extMap ∘ₗ (ΦFiber α : _ →ₗ[ZMod 2] _))
      (sliceSpace (b - K.card) α.2.2.1 (κOf α)) ≤ conjFiltration b r by
    rcases hg with ⟨g₀, hg₀, rfl⟩
    exact hle ⟨g₀, hg₀, rfl⟩
  rw [Submodule.map_le_iff_le_comap, sliceSpace, Submodule.span_le]
  rintro _ ⟨S, hScard, rfl⟩
  change extMap (ΦFiber α (sliceMonomial (b - K.card) α.2.2.1 S)) ∈ conjFiltration b r
  have hS_le_t : S.card ≤ r - K.card - α.2.2.1 :=
    (hScard : S.card ≤ min α.2.2.1 (r - K.card - α.2.2.1)).trans (min_le_right _ _)
  have hmono_eq :
      extMap (ΦFiber α (sliceMonomial (b - K.card) α.2.2.1 S)) =
        ∑ Y ∈ S.powerset, basisEVec α Y (Y.card + α.2.2.1) := by
    ext c
    simp only [Finset.sum_apply, extMap, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hc : fiberTag b r c = some α
    · rw [dite_eq_left_of_eq_true (eq_true hc)]
      have hKc : outerSupp c.1 = K := fiberTag_K hc
      have huc : ∀ i : {i : Fin b // i ∈ K}, c.2 i.1 = uK i := fiberTag_u hc
      have hcz : colZeroCount c = α.2.2.1 := fiberTag_δ hc
      have heY : ∀ Y : Finset (Fin (b - K.card)),
          basisEVec α Y (Y.card + α.2.2.1) c =
            if Y ∩ (eFiber α ⟨c, hc⟩).1 = ∅ then 1 else 0 := by
        intro Y
        dsimp [basisEVec]
        have hdisj_iff :
            (((Finset.univ \ K).filter (fun i =>
              if hnot : i ∉ K then (eCompl K).symm ⟨i, hnot⟩ ∈ Y else False)) ∩
              ((Finset.univ \ K).filter (fun i => c.2 i = 0)) = ∅) ↔
            (Y ∩ (eFiber α ⟨c, hc⟩).1 = ∅) := by
          have hce : (eFiber α ⟨c, hc⟩) = toSlice α ⟨c, hc⟩ := rfl
          rw [hce]
          constructor
          · intro hemp
            ext j
            simp only [Finset.mem_inter, Finset.notMem_empty, iff_false]
            rintro ⟨hjY, hjZ⟩
            let iSub := eCompl K j
            have hiL : iSub.1 ∈ (Finset.univ \ K).filter (fun i =>
                if hnot : i ∉ K then (eCompl K).symm ⟨i, hnot⟩ ∈ Y else False) := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, iSub.2⟩, ?_⟩
              rw [dite_eq_left_of_eq_true (eq_true iSub.2), (eCompl K).symm_apply_apply j]
              exact hjY
            have hiR : iSub.1 ∈ (Finset.univ \ K).filter (fun i => c.2 i = 0) :=
              Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, iSub.2⟩,
                (Finset.mem_filter.mp hjZ).2⟩
            have : iSub.1 ∈ _ := Finset.mem_inter.mpr ⟨hiL, hiR⟩
            rw [hemp] at this
            exact Finset.notMem_empty iSub.1 this
          · intro hemp
            ext i
            simp only [Finset.mem_inter, Finset.notMem_empty, iff_false]
            rintro ⟨hiL, hiR⟩
            rcases Finset.mem_filter.mp hiL with ⟨his, hmemY⟩
            have hinot : i ∉ K := (Finset.mem_sdiff.mp his).2
            rw [dite_eq_left_of_eq_true (eq_true hinot)] at hmemY
            let j := (eCompl K).symm ⟨i, hinot⟩
            have hjZ : j ∈ (toSlice α ⟨c, hc⟩).1 := by
              dsimp [toSlice]
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
              have hj1 : (eCompl K j).1 = i := by simp [j]
              rw [hj1]; exact (Finset.mem_filter.mp hiR).2
            have : j ∈ Y ∩ (toSlice α ⟨c, hc⟩).1 := Finset.mem_inter.mpr ⟨hmemY, hjZ⟩
            rw [hemp] at this
            exact Finset.notMem_empty j this
        by_cases hYZ : Y ∩ (eFiber α ⟨c, hc⟩).1 = ∅
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hYZ)]
          exact ite_eq_left_of_eq_true (1 : ZMod 2) 0
            (eq_true ⟨hKc, huc, by rw [hcz], hdisj_iff.mpr hYZ⟩)
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hYZ)]
          exact ite_eq_right_of_eq_false (1 : ZMod 2) 0
            (eq_false fun h => hYZ (hdisj_iff.mp h.2.2.2))
      simp_rw [heY]
      let Z₀ := (eFiber α ⟨c, hc⟩).1
      change sliceMonomial (b - K.card) α.2.2.1 S (eFiber α ⟨c, hc⟩) =
        ∑ Y ∈ S.powerset, if Y ∩ Z₀ = ∅ then (1 : ZMod 2) else 0
      have hpow : (∑ Y ∈ S.powerset, if Y ∩ Z₀ = ∅ then (1 : ZMod 2) else 0) =
          ∑ _Y ∈ (S \ Z₀).powerset, (1 : ZMod 2) := by
        rw [← Finset.sum_filter]
        congr 1; ext Y
        simp only [Finset.mem_filter, Finset.mem_powerset]
        constructor
        · rintro ⟨hYS, hemp⟩ x hxY
          refine Finset.mem_sdiff.mpr ⟨hYS hxY, fun hxZ => ?_⟩
          have : x ∈ Y ∩ Z₀ := Finset.mem_inter.mpr ⟨hxY, hxZ⟩
          rw [hemp] at this; exact Finset.notMem_empty x this
        · intro hsub
          refine ⟨hsub.trans Finset.sdiff_subset, ?_⟩
          ext x
          simp only [Finset.mem_inter, Finset.notMem_empty, iff_false]
          rintro ⟨hxY, hxZ⟩
          exact (Finset.mem_sdiff.mp (hsub hxY)).2 hxZ
      rw [hpow, sum_powerset_one_zmod2]
      dsimp [sliceMonomial]
      by_cases hsub : S ⊆ Z₀
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hsub),
          ite_eq_left_of_eq_true _ _ (eq_true (Finset.sdiff_eq_empty_iff_subset.mpr hsub))]
      · have hne : S \ Z₀ ≠ ∅ := fun h => hsub (Finset.sdiff_eq_empty_iff_subset.mp h)
        rw [ite_eq_right_of_eq_false _ _ (eq_false hsub),
          ite_eq_right_of_eq_false _ _ (eq_false hne)]
    · rw [dite_eq_right_of_eq_false (eq_false hc)]
      symm
      apply Finset.sum_eq_zero
      intro Y _
      dsimp [basisEVec]
      refine ite_eq_right_of_eq_false (1 : ZMod 2) 0 (eq_false ?_)
      rintro ⟨hKc, huc, hczY, _⟩
      have hcz : colZeroCount c = α.2.2.1 := by omega
      have hδlt : colZeroCount c < r - (outerSupp c.1).card + 1 := by
        rw [hcz, hKc]; exact α.2.2.2
      have hK_le : (outerSupp c.1).card ≤ r := by rw [hKc]; exact hKr
      have htag_c : fiberTag b r c = some α := by
        dsimp [fiberTag]
        rw [dite_eq_left_of_eq_true (eq_true hK_le), dite_eq_left_of_eq_true (eq_true hδlt)]
        congr 1
        cases α with | mk Kα pα =>
        rcases pα with ⟨uα, δα⟩
        exact mk_BlockIdx_eq hKc (fun i _ hi₂ => huc ⟨i, hi₂⟩) hcz
      exact hc htag_c
  rw [hmono_eq]
  refine Submodule.sum_mem _ fun Y hY => ?_
  have hYS : Y.card ≤ S.card := Finset.card_le_card (Finset.mem_powerset.mp hY)
  have hδle : α.2.2.1 ≤ r - K.card := Nat.lt_succ_iff.mp α.2.2.2
  exact basisEVec_mem_conjFiltration α (Y.card + α.2.2.1) (by dsimp [K] at *; omega) Y

theorem finrank_crossingRowFiltration {b r : ℕ} (_hb : 1 ≤ b) (hr : r ≤ b) :
    Module.finrank (ZMod 2) (crossingRowFiltration b r) =
      ∑ j ∈ Finset.range (r + 1), (2 * b + 1).choose j := by
  rw [finrank_crossingRowFiltration_eq_conj]
  have hnr := conjFiltration_none_and_rest b r
  rw [finrank_eq_sum_of_disjoint_fibers (fiberTag b r) (conjFiltration b r)
    (fiberSubspace b r) (conjFiltration_ext b r) hnr.1 hnr.2]
  have hW_finrank : ∀ α : BlockIdx b r,
      Module.finrank (ZMod 2) (fiberSubspace b r α) = (b - α.1.1.card).choose (κOf α) := by
    intro α
    unfold fiberSubspace
    rw [LinearEquiv.finrank_map_eq]
    have hKr : α.1.1.card ≤ r := (Finset.mem_filter.mp α.1.2).2
    have hδt : α.2.2.1 ≤ r - α.1.1.card := Nat.lt_succ_iff.mp α.2.2.2
    exact finrank_sliceSpace (b - α.1.1.card) α.2.2.1 (κOf α)
      (min_le_left _ _) (by dsimp [κOf]; omega)
  simp_rw [hW_finrank]
  rw [Fintype.sum_sigma]
  have hinner_K : ∀ K ∈ (Finset.univ : Finset (KSet b r)),
      (∑ p : ({i : Fin b // i ∈ K.1} → ZMod 2) × Fin (r - K.1.card + 1),
          (b - (⟨K, p⟩ : BlockIdx b r).1.1.card).choose (κOf ⟨K, p⟩)) =
        2 ^ K.1.card * halfChooseSum (b - K.1.card) (r - K.1.card) := by
    intro K _
    rw [Fintype.sum_prod_type]
    have hinner_u : ∀ u ∈ (Finset.univ : Finset ({i : Fin b // i ∈ K.1} → ZMod 2)),
        (∑ δ : Fin (r - K.1.card + 1),
            (b - K.1.card).choose (min δ.1 (r - K.1.card - δ.1))) =
          halfChooseSum (b - K.1.card) (r - K.1.card) := by
      intro _ _
      rw [Fin.sum_univ_eq_sum_range (fun d => (b - K.1.card).choose (min d (r - K.1.card - d))),
        sum_min_choose_eq_halfChooseSum]
    dsimp [κOf]
    rw [Finset.sum_congr rfl hinner_u, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, ZMod.card, Fintype.card_coe, smul_eq_mul]
  rw [Finset.sum_congr rfl hinner_K]
  rw [Finset.sum_coe_sort (KSet b r)
    (fun K => 2 ^ K.card * halfChooseSum (b - K.card) (r - K.card))]
  have hpartition : KSet b r = (Finset.range (r + 1)).biUnion
      (fun k => (Finset.univ : Finset (Fin b)).powersetCard k) := by
    ext K
    simp only [KSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard]
    constructor
    · intro hle
      exact ⟨K.card, Nat.lt_succ_of_le hle, Finset.subset_univ K, rfl⟩
    · rintro ⟨k, hkr, _, rfl⟩
      exact Nat.lt_succ_iff.mp hkr
  have hdisj_k : (Finset.range (r + 1) : Set ℕ).PairwiseDisjoint
      (fun k => (Finset.univ : Finset (Fin b)).powersetCard k) := by
    intro k₁ _ k₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro K h₁ h₂
    exact hne ((Finset.mem_powersetCard.mp h₁).2.symm.trans (Finset.mem_powersetCard.mp h₂).2)
  rw [hpartition, Finset.sum_biUnion hdisj_k]
  have hk_term : ∀ k ∈ Finset.range (r + 1),
      (∑ K ∈ (Finset.univ : Finset (Fin b)).powersetCard k,
          2 ^ K.card * halfChooseSum (b - K.card) (r - K.card)) =
        b.choose k * 2 ^ k * halfChooseSum (b - k) (r - k) := by
    intro k _
    have hconst : ∀ K ∈ (Finset.univ : Finset (Fin b)).powersetCard k,
        2 ^ K.card * halfChooseSum (b - K.card) (r - K.card) =
          2 ^ k * halfChooseSum (b - k) (r - k) := by
      intro K hK
      rw [(Finset.mem_powersetCard.mp hK).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]
  rw [Finset.sum_congr rfl hk_term, sum_filtration_blocks_eq_choose_sum]

/-! ## Proof of `Claim 1.3`: Non-Asymptotic `27^w * S(w)^2 ≤ 256^w` and Crossing-Wire Cut -/

private def halfBinomSum (w : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (w / 2 + 1), (2 * w + 1).choose j

private lemma two_step_choose (N j : ℕ) :
    (N + 2).choose (j + 2) =
      N.choose (j + 2) + 2 * N.choose (j + 1) + N.choose j := by
  rw [show N + 2 = (N + 1) + 1 by omega,
    Nat.choose_succ_succ (N + 1) (j + 1),
    Nat.choose_succ_succ N (j + 1),
    Nat.choose_succ_succ N j]
  simp only [Nat.succ_eq_add_one]
  have h1 : j + 1 + 1 = j + 2 := rfl
  rw [h1]
  omega

private lemma four_step_choose (N j : ℕ) :
    (N + 4).choose (j + 4) =
      N.choose (j + 4) + 4 * N.choose (j + 3) + 6 * N.choose (j + 2) +
        4 * N.choose (j + 1) + N.choose j := by
  rw [show N + 4 = (N + 2) + 2 by omega,
    show j + 4 = (j + 2) + 2 by omega,
    two_step_choose (N + 2) (j + 2)]
  have hj1 : j + 2 + 1 = (j + 1) + 2 := by omega
  rw [two_step_choose N (j + 2), hj1, two_step_choose N (j + 1), two_step_choose N j]
  have ha : j + 2 + 2 = j + 4 := rfl
  have hb : (j + 1) + 2 = j + 3 := by omega
  have hc : j + 1 + 1 = j + 2 := rfl
  rw [ha, hb, hc]
  omega

private lemma four_step_sum_identity :
    ∀ (N m : ℕ),
      (∑ j ∈ Finset.range (m + 4), (N + 4).choose j) +
          11 * N.choose (m + 2) + 5 * N.choose (m + 1) + N.choose m =
        16 * (∑ j ∈ Finset.range (m + 3), N.choose j) + N.choose (m + 3)
  | N, 0 => by
      have h01g : 0 + 1 = 1 := rfl
      have h02g : 0 + 2 = 2 := rfl
      have h03g : 0 + 3 = 3 := rfl
      have h04g : 0 + 4 = 4 := rfl
      rw [h04g, h03g, h02g, h01g]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.choose_zero_right, Nat.choose_one_right]
      have h2 : (N + 4).choose 2 = N.choose 2 + 4 * N + 6 := by
        have a1 := two_step_choose (N + 2) 0
        have a2 := two_step_choose N 0
        have h02 : 0 + 2 = 2 := rfl
        have h01 : 0 + 1 = 1 := rfl
        rw [h02, h01] at a1 a2
        simp only [Nat.choose_zero_right, Nat.choose_one_right] at a1 a2
        have hN4 : N + 2 + 2 = N + 4 := rfl
        rw [← hN4, a1, a2]
        omega
      have h3 : (N + 4).choose 3 = N.choose 3 + 4 * N.choose 2 + 6 * N + 4 := by
        have b1 := two_step_choose (N + 2) 1
        have b2 := two_step_choose N 1
        have b3 := two_step_choose N 0
        have h12 : 1 + 2 = 3 := rfl
        have h11 : 1 + 1 = 2 := rfl
        have h02 : 0 + 2 = 2 := rfl
        have h01 : 0 + 1 = 1 := rfl
        have hN4 : N + 2 + 2 = N + 4 := rfl
        rw [hN4, h12, h11] at b1
        rw [h12, h11] at b2
        rw [h02, h01] at b3
        simp only [Nat.choose_zero_right, Nat.choose_one_right] at b1 b2 b3
        rw [b1, b2, b3]
        omega
      rw [h2, h3]
      omega
  | N, m + 1 => by
      have ih := four_step_sum_identity N m
      have hm4 : m + 1 + 4 = (m + 4) + 1 := by omega
      have hm3 : m + 1 + 3 = (m + 3) + 1 := by omega
      have hm2 : m + 1 + 2 = m + 3 := by omega
      have hm1 : m + 1 + 1 = m + 2 := by omega
      rw [hm4, hm3, hm2, hm1,
        Finset.sum_range_succ _ (m + 4),
        Finset.sum_range_succ (fun j => N.choose j) (m + 3),
        show m + 4 = m + 4 from rfl,
        four_step_choose N m]
      have h4 : m + 3 + 1 = m + 4 := rfl
      rw [h4]
      omega

private lemma three_mul_choose_le {N j : ℕ} (hj : 3 * (j + 1) ≤ N - j) :
    3 * N.choose j ≤ N.choose (j + 1) := by
  have hmul : 3 * (j + 1) * N.choose j ≤ (j + 1) * N.choose (j + 1) := by
    calc
      3 * (j + 1) * N.choose j ≤ (N - j) * N.choose j := Nat.mul_le_mul_right _ hj
      _ = (j + 1) * N.choose (j + 1) := by
        -- Use Nat.choose_succ_right_eq: N.choose (j + 1) * (j + 1) = N.choose j * (N - j)
        have h := Nat.choose_succ_right_eq N j
        nlinarith
  have hpos : 0 < j + 1 := Nat.succ_pos j
  nlinarith

private lemma geometric_tail_choose_le (N : ℕ) :
    ∀ (r : ℕ), (∀ j ≤ r, 3 * (j + 1) ≤ N - j) →
      2 * (∑ j ∈ Finset.range (r + 1), N.choose j) ≤ N.choose (r + 1)
  | 0, h => by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.choose_zero_right, mul_one]
      have h0 := three_mul_choose_le (h 0 (le_refl 0))
      have h01 : 0 + 1 = 1 := rfl
      rw [Nat.choose_zero_right, mul_one, h01] at h0
      omega
  | r + 1, h => by
      have ih := geometric_tail_choose_le N r (fun j hj => h j (Nat.le_succ_of_le hj))
      have htop := three_mul_choose_le (h (r + 1) (le_refl (r + 1)))
      rw [Finset.sum_range_succ]
      omega

private lemma ratio_step_halfBinomSum (w : ℕ) (hw : 1 ≤ w) :
    27 * halfBinomSum (w + 2) ≤ 256 * halfBinomSum w := by
  by_cases hsmall : w ≤ 5
  · interval_cases w <;> decide
  · have hw6 : 6 ≤ w := by omega
    let k := w / 2
    have hk3 : 3 ≤ k := by dsimp [k]; omega
    let m := k - 3
    have hkm : k = m + 3 := by omega
    let N := 2 * w + 1
    have hN_lo : 4 * k + 1 ≤ N := by dsimp [N, k]; omega
    have hN_hi : N ≤ 4 * k + 3 := by dsimp [N, k]; omega

    -- Shift m' = m + 1 so m' + 3 = k + 1 = (w + 2) / 2, range (m' + 4) = range (k + 2)!
    let m' := k - 2
    have hkm' : k = m' + 2 := by omega
    have hSw2' : halfBinomSum (w + 2) = ∑ j ∈ Finset.range (m' + 4), (N + 4).choose j := by
      dsimp [halfBinomSum, N]
      have h1 : (w + 2) / 2 + 1 = m' + 4 := by omega
      have h2 : 2 * (w + 2) + 1 = 2 * w + 1 + 4 := by omega
      rw [h1, h2]
    have hSw' : halfBinomSum w = ∑ j ∈ Finset.range (m' + 3), N.choose j := by
      dsimp [halfBinomSum, N]
      have h1 : w / 2 + 1 = m' + 3 := by omega
      rw [h1]
    have h4id := four_step_sum_identity N m'
    rw [← hSw2', ← hSw'] at h4id
    -- Decompose halfBinomSum w = T + C(N, m') + C(N, m'+1) + C(N, m'+2) where m' = m + 1
    have hm'_eq : m' = m + 1 := by omega
    have hSw_decomp :
        halfBinomSum w =
          (∑ j ∈ Finset.range (m + 1), N.choose j) +
            N.choose m' + N.choose (m' + 1) + N.choose (m' + 2) := by
      rw [hSw', hm'_eq]
      have h1 : m + 1 + 3 = m + 4 := by omega
      rw [h1, Finset.sum_range_succ _ (m + 3), Finset.sum_range_succ _ (m + 2),
        Finset.sum_range_succ _ (m + 1)]
    have htail : 2 * (∑ j ∈ Finset.range (m + 1), N.choose j) ≤ N.choose m' := by
      rw [hm'_eq]
      exact geometric_tail_choose_le N m (fun j hj => by omega)
    have hc1 : 3 * N.choose m' ≤ N.choose (m' + 1) :=
      three_mul_choose_le (by omega)
    have hc2 : 3 * N.choose (m' + 1) ≤ N.choose (m' + 2) :=
      three_mul_choose_le (by omega)
    have hc3 : N.choose (m' + 3) ≤ 3 * N.choose (m' + 2) := by
      have hrec := Nat.choose_succ_right_eq N (m' + 2)
      have hle : N - (m' + 2) ≤ 3 * (m' + 3) := by omega
      have hmul : N.choose (m' + 3) * (m' + 3) ≤ 3 * N.choose (m' + 2) * (m' + 3) := by
        calc
          N.choose (m' + 3) * (m' + 3) = N.choose (m' + 2) * (N - (m' + 2)) := hrec
          _ ≤ N.choose (m' + 2) * (3 * (m' + 3)) := Nat.mul_le_mul_left _ hle
          _ = 3 * N.choose (m' + 2) * (m' + 3) := by ring
      have hpos : 0 < m' + 3 := by omega
      nlinarith
    omega

private lemma pow27_mul_halfBinomSum_sq_le (w : ℕ) (hw : 1 ≤ w) :
    27 ^ w * (halfBinomSum w) ^ 2 ≤ 256 ^ w := by
  -- Strong induction with 2-step jump from w to w + 2
  induction w using Nat.strong_induction_on with
  | h w ih =>
    by_cases hw1 : w = 1
    · subst hw1; decide
    · by_cases hw2 : w = 2
      · subst hw2; decide
      · have hw3 : 3 ≤ w := by omega
        let w₀ := w - 2
        have hwEq : w = w₀ + 2 := by omega
        have hw₀1 : 1 ≤ w₀ := by omega
        have ih0 := ih w₀ (by omega) hw₀1
        have hstep := ratio_step_halfBinomSum w₀ hw₀1
        rw [hwEq]
        have hsq : (27 * halfBinomSum (w₀ + 2)) ^ 2 ≤ (256 * halfBinomSum w₀) ^ 2 :=
          Nat.pow_le_pow_left hstep 2
        calc
          27 ^ (w₀ + 2) * halfBinomSum (w₀ + 2) ^ 2
              = 27 ^ w₀ * (27 * halfBinomSum (w₀ + 2)) ^ 2 := by ring
          _ ≤ 27 ^ w₀ * (256 * halfBinomSum w₀) ^ 2 := Nat.mul_le_mul_left _ hsq
          _ = 256 ^ 2 * (27 ^ w₀ * halfBinomSum w₀ ^ 2) := by ring
          _ ≤ 256 ^ 2 * 256 ^ w₀ := Nat.mul_le_mul_left _ ih0
          _ = 256 ^ (w₀ + 2) := by ring

private lemma halfBinomSum_le_two_pow_ceil (w : ℕ) (hw : 1 ≤ w) :
    halfBinomSum w ≤ 2 ^ ⌈(4 - (3 / 2 : ℝ) * Real.logb 2 3) * (w : ℝ)⌉₊ := by
  let L := ⌈(4 - (3 / 2 : ℝ) * Real.logb 2 3) * (w : ℝ)⌉₊
  have hnat := pow27_mul_halfBinomSum_sq_le w hw
  have hreal : ((27 : ℝ) ^ w) * ((halfBinomSum w : ℝ) ^ 2) ≤ (256 : ℝ) ^ w := by
    exact_mod_cast hnat
  have h27 : (27 : ℝ) ^ w = (2 : ℝ) ^ ((3 * Real.logb 2 3) * (w : ℝ)) := by
    have h3 : (3 : ℝ) = (2 : ℝ) ^ (Real.logb 2 3) :=
      (Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)).symm
    calc
      (27 : ℝ) ^ w = ((3 : ℝ) ^ (3 : ℕ)) ^ w := by norm_num
      _ = (3 : ℝ) ^ (3 * w) := by rw [← pow_mul]
      _ = ((2 : ℝ) ^ (Real.logb 2 3)) ^ (3 * w) := by
            conv_lhs => rw [h3]
      _ = ((2 : ℝ) ^ (Real.logb 2 3)) ^ ((3 * w : ℕ) : ℝ) :=
            (Real.rpow_natCast _ _).symm
      _ = (2 : ℝ) ^ (Real.logb 2 3 * ((3 * w : ℕ) : ℝ)) :=
            (Real.rpow_mul (by norm_num) (Real.logb 2 3) ((3 * w : ℕ) : ℝ)).symm
      _ = (2 : ℝ) ^ ((3 * Real.logb 2 3) * (w : ℝ)) := by push_cast; ring_nf
  have h256 : (256 : ℝ) ^ w = (2 : ℝ) ^ ((8 : ℝ) * (w : ℝ)) := by
    calc
      (256 : ℝ) ^ w = ((2 : ℝ) ^ (8 : ℕ)) ^ w := by norm_num
      _ = (2 : ℝ) ^ (8 * w) := by rw [← pow_mul]
      _ = (2 : ℝ) ^ ((8 : ℝ) * (w : ℝ)) := by
            rw [← Real.rpow_natCast]; push_cast; rfl
  rw [h27, h256] at hreal
  have hpos : 0 < (2 : ℝ) ^ ((3 * Real.logb 2 3) * (w : ℝ)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hdiv : ((halfBinomSum w : ℝ) ^ 2) ≤
      (2 : ℝ) ^ ((8 - 3 * Real.logb 2 3) * (w : ℝ)) := by
    have hmul_eq :
        (2 : ℝ) ^ ((3 * Real.logb 2 3) * (w : ℝ)) *
            (2 : ℝ) ^ ((8 - 3 * Real.logb 2 3) * (w : ℝ)) =
          (2 : ℝ) ^ ((8 : ℝ) * (w : ℝ)) := by
      rw [← Real.rpow_add (by norm_num)]
      ring_nf
    rw [← hmul_eq] at hreal
    exact le_of_mul_le_mul_left hreal hpos
  have hexp_le : (8 - 3 * Real.logb 2 3) * (w : ℝ) ≤ (2 * L : ℕ) := by
    have hceil : (4 - (3 / 2 : ℝ) * Real.logb 2 3) * (w : ℝ) ≤ (L : ℝ) := Nat.le_ceil _
    push_cast
    linarith
  have hsq_le : ((halfBinomSum w : ℝ) ^ 2) ≤ (((2 ^ L : ℕ) : ℝ) ^ 2) := by
    calc
      ((halfBinomSum w : ℝ) ^ 2) ≤ (2 : ℝ) ^ ((8 - 3 * Real.logb 2 3) * (w : ℝ)) := hdiv
      _ ≤ (2 : ℝ) ^ ((2 * L : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      _ = (2 : ℝ) ^ (2 * L) := Real.rpow_natCast _ _
      _ = (((2 ^ L : ℕ) : ℝ) ^ 2) := by push_cast; ring
  have hle_real : (halfBinomSum w : ℝ) ≤ ((2 ^ L : ℕ) : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (halfBinomSum w),
      Nat.cast_nonneg (α := ℝ) (2 ^ L)]
  exact_mod_cast hle_real

/-- Any `𝔽₂`-matrix `M` of rank `≤ 2 ^ L` factors as `M p q = ∑_{z : Fin L → ZMod 2} F₁ p z * F₂ q z`. -/
private lemma matrix_factor_of_rank_le_two_pow {α : Type*} [Fintype α]
    (L : ℕ) (M : Matrix α α (ZMod 2)) (hrk : M.rank ≤ 2 ^ L) :
    ∃ F₁ F₂ : α → (Fin L → ZMod 2) → ZMod 2,
      ∀ p q : α, M p q = ∑ z : Fin L → ZMod 2, F₁ p z * F₂ q z := by
  let V := Submodule.span (ZMod 2) (Set.range M.row)
  have hV_rk : Module.finrank (ZMod 2) V = M.rank :=
    (Matrix.rank_eq_finrank_span_row M).symm
  let r := Module.finrank (ZMod 2) V
  let B : Module.Basis (Fin r) (ZMod 2) V := Module.finBasis (ZMod 2) V
  have hcard_le : Fintype.card (Fin r) ≤ Fintype.card (Fin L → ZMod 2) := by
    rw [Fintype.card_fin, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    dsimp [r]; omega
  rcases Function.Embedding.nonempty_of_card_le hcard_le with ⟨emb⟩
  classical
  let F₁ (p : α) (z : Fin L → ZMod 2) : ZMod 2 :=
    if h : ∃ k : Fin r, emb k = z then
      B.repr ⟨M p, Submodule.subset_span ⟨p, rfl⟩⟩ h.choose
    else 0
  let F₂ (q : α) (z : Fin L → ZMod 2) : ZMod 2 :=
    if h : ∃ k : Fin r, emb k = z then
      (B h.choose).1 q
    else 0
  refine ⟨F₁, F₂, fun p q => ?_⟩
  -- Collapse sum over z : Fin L → ZMod 2 to Finset.univ.image emb
  have hsum_img :
      (∑ z : Fin L → ZMod 2, F₁ p z * F₂ q z) =
        ∑ k : Fin r, F₁ p (emb k) * F₂ q (emb k) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
    · rw [Finset.sum_image (fun _ _ _ _ h => emb.injective h)]
    · intro z _ hznot
      have hno : ¬ (∃ k : Fin r, emb k = z) := by
        rintro ⟨k, rfl⟩
        exact hznot (Finset.mem_image_of_mem emb (Finset.mem_univ k))
      dsimp [F₁]
      rw [dite_eq_right_of_eq_false (eq_false hno), zero_mul]
  rw [hsum_img]
  have hterm : ∀ k : Fin r,
      F₁ p (emb k) * F₂ q (emb k) =
        (B.repr ⟨M p, Submodule.subset_span ⟨p, rfl⟩⟩ k) * (B k).1 q := by
    intro k
    have hex : ∃ k' : Fin r, emb k' = emb k := ⟨k, rfl⟩
    have hch : hex.choose = k := emb.injective hex.choose_spec
    dsimp [F₁, F₂]
    rw [dite_eq_left_of_eq_true (eq_true hex), dite_eq_left_of_eq_true (eq_true hex), hch]
  simp_rw [hterm]
  have hrepr := B.sum_repr ⟨M p, Submodule.subset_span ⟨p, rfl⟩⟩
  have hval := congrFun (congrArg Subtype.val hrepr) q
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul] at hval
  exact hval.symm

private lemma crossingRowOp_le_filtration (w r : ℕ) :
    (crossingRowOp w ((Finset.univ : Finset (Finset (Fin w))).filter (fun S => S.card ≤ r))).rank ≤
      Module.finrank (ZMod 2) (crossingRowFiltration w r) := by
  let 𝓕_r := (Finset.univ : Finset (Finset (Fin w))).filter (fun S => S.card ≤ r)
  rw [Matrix.rank_eq_finrank_span_row]
  apply Submodule.finrank_mono
  rw [Submodule.span_le]
  rintro _ ⟨p, rfl⟩
  -- Decompose 𝓕_r = biUnion_{d ≤ r} {S | S.card = d}
  have hpart : 𝓕_r = (Finset.range (r + 1)).biUnion
      (fun d => (Finset.univ : Finset (Finset (Fin w))).filter (fun S => S.card = d)) := by
    ext S
    simp only [𝓕_r, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range]
    exact ⟨fun h => ⟨S.card, Nat.lt_succ_of_le h, rfl⟩,
      fun ⟨d, hd, hSd⟩ => hSd ▸ Nat.lt_succ_iff.mp hd⟩
  have hdisj : (Finset.range (r + 1) : Set ℕ).PairwiseDisjoint
      (fun d => (Finset.univ : Finset (Finset (Fin w))).filter (fun S => S.card = d)) := by
    intro d₁ _ d₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro S h₁ h₂
    exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  have hrow : (crossingRowOp w 𝓕_r).row p =
      ∑ d ∈ Finset.range (r + 1), (crossingHomogMatrix w d) p := by
    ext q
    simp only [Matrix.row_apply, crossingRowOp, crossingHomogMatrix, Finset.sum_apply,
      Matrix.sum_apply]
    rw [hpart, Finset.sum_biUnion hdisj]
  rw [hrow]
  refine Submodule.sum_mem (crossingRowFiltration w r) fun d hd => ?_
  dsimp [crossingRowFiltration]
  refine Submodule.mem_iSup_of_mem d ?_
  refine Submodule.mem_iSup_of_mem hd ?_
  exact Submodule.subset_span ⟨p, rfl⟩

/-- Complete proof of part 3 of `Claim.frobeniusJordanCrossingFiltrationAndCut`. -/
theorem claim1_part3_holds {w : ℕ} (hw : 1 ≤ w) :
    let 𝓕_half := (Finset.univ : Finset (Finset (Fin w))).filter (fun S => S.card ≤ w / 2)
    (crossingRowOp w 𝓕_half).rank ≤
        ∑ j ∈ Finset.range (w / 2 + 1), Nat.choose (2 * w + 1) j ∧
      (crossingColOp w 𝓕_half).rank ≤
        ∑ j ∈ Finset.range ((w - 1) / 2 + 1), Nat.choose (2 * w + 1) j ∧
      27 ^ w * (∑ j ∈ Finset.range (w / 2 + 1), Nat.choose (2 * w + 1) j) ^ 2 ≤ 256 ^ w ∧
      HasCrossingWireSplit w ⌈(4 - (3 / 2 : ℝ) * Real.logb 2 3) * (w : ℝ)⌉₊ := by
  intro 𝓕_half
  have hrkA : (crossingRowOp w 𝓕_half).rank ≤
      ∑ j ∈ Finset.range (w / 2 + 1), (2 * w + 1).choose j := by
    calc
      (crossingRowOp w 𝓕_half).rank
          ≤ Module.finrank (ZMod 2) (crossingRowFiltration w (w / 2)) :=
            crossingRowOp_le_filtration w (w / 2)
      _ = ∑ j ∈ Finset.range (w / 2 + 1), (2 * w + 1).choose j :=
            finrank_crossingRowFiltration hw (Nat.div_le_self w 2)
  have hrkC : (crossingColOp w 𝓕_half).rank ≤
      ∑ j ∈ Finset.range ((w - 1) / 2 + 1), (2 * w + 1).choose j := by
    rw [crossingColOp_rank_eq_dual, dualFamily_half w hw]
    calc
      (crossingRowOp w ((Finset.univ : Finset (Finset (Fin w))).filter
          (fun T => T.card ≤ (w - 1) / 2))).rank
          ≤ Module.finrank (ZMod 2) (crossingRowFiltration w ((w - 1) / 2)) :=
            crossingRowOp_le_filtration w ((w - 1) / 2)
      _ = ∑ j ∈ Finset.range ((w - 1) / 2 + 1), (2 * w + 1).choose j :=
            finrank_crossingRowFiltration hw (by omega)
  have hpow := pow27_mul_halfBinomSum_sq_le w hw
  let L := ⌈(4 - (3 / 2 : ℝ) * Real.logb 2 3) * (w : ℝ)⌉₊
  have hSw_le : halfBinomSum w ≤ 2 ^ L := halfBinomSum_le_two_pow_ceil w hw
  have hCol_le_Row :
      (∑ j ∈ Finset.range ((w - 1) / 2 + 1), (2 * w + 1).choose j) ≤ halfBinomSum w := by
    dsimp [halfBinomSum]
    apply Finset.sum_le_sum_of_subset
    exact Finset.range_mono (by omega)
  rcases matrix_factor_of_rank_le_two_pow L (crossingRowOp w 𝓕_half)
    (hrkA.trans hSw_le) with ⟨FA₁, FA₂, hFA⟩
  rcases matrix_factor_of_rank_le_two_pow L (crossingColOp w 𝓕_half)
    ((hrkC.trans hCol_le_Row).trans hSw_le) with ⟨FC₁, FC₂, hFC⟩
  refine ⟨hrkA, hrkC, hpow, ?_⟩
  refine ⟨fun x y u v => crossingRowOp w 𝓕_half (x, y) (u, v),
    fun x y u v => crossingColOp w 𝓕_half (x, u) (y, v), ?_, ?_, ?_⟩
  · exact ⟨fun x y z => FA₁ (x, y) z, fun u v z => FA₂ (u, v) z,
      fun x y u v => hFA (x, y) (u, v)⟩
  · exact ⟨fun x u z => FC₁ (x, u) z, fun y v z => FC₂ (y, v) z,
      fun x y u v => hFC (x, u) (y, v)⟩
  · intro x y u v
    dsimp [crossingColOp]
    rw [← add_assoc, add_comm (crossingRowOp w 𝓕_half (x, y) (u, v)),
      add_assoc, zmod2_add_self, add_zero]

/-- Complete machine-checked proof of `Claim.frobeniusJordanCrossingFiltrationAndCut`. -/
public theorem frobenius_jordan_crossing_filtration_and_cut_holds :
    Claim.frobeniusJordanCrossingFiltrationAndCut :=
  ⟨fun hb hr => finrank_crossingRowFiltration hb hr,
   fun hw => claim1_part2_holds hw,
   fun hw => claim1_part3_holds hw⟩

end TruthMines.Results.FrobeniusJordanCrossingWires
