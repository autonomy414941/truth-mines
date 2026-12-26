module

public import TruthMines.Results.LogicalVertexCoverSubgraph.Pattern
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Univariate Lagrange Interpolation Identity and `C^3` Counting Width Upper Bound

Proves:
1. The univariate Lagrange interpolation identity expressing `targetSubPoly n m` as a sum over
   `jStar : Fin m` and `t : Fin (n + 1)` of products of `n` linear combinations at rational
   evaluation nodes `aPt t = t + 1 ∈ ℚ`; and
2. `HasEdgeWeightedCountingWidthLe 3 ((counterexamplePattern n m).subPoly n m)` for all `n, m : ℕ`
   via a 3-round bijective pebble game argument on the Lagrange-interpolated closed form.
-/

@[expose] public section

namespace TruthMines.Results.LogicalVertexCoverSubgraph

/-! ## 1. Rational evaluation nodes and Lagrange interpolation of `targetSubPoly` -/

/-- Distinct rational evaluation nodes `a_t = t + 1 ∈ ℚ` for `t : Fin (n + 1)`. -/
def aPt {n : ℕ} (t : Fin (n + 1)) : ℚ :=
  (t.1 : ℚ) + 1

lemma aPt_injective (n : ℕ) : Function.Injective (@aPt n) := by
  intro t₁ t₂ h
  dsimp [aPt] at h
  have hcast : (t₁.1 : ℚ) = (t₂.1 : ℚ) := add_right_cancel h
  exact Fin.ext (Nat.cast_injective hcast)

/-- Coefficient of `X^r` in the `t`-th univariate Lagrange basis polynomial on `{a_0, ..., a_n}`. -/
noncomputable def lagrangeCoeff (n r : ℕ) (t : Fin (n + 1)) : ℚ :=
  (Lagrange.basis (Finset.univ : Finset (Fin (n + 1))) (@aPt n) t).coeff r

lemma sum_lagrangeCoeff_mul_aPt_pow (n r : ℕ) {k : ℕ} (hk : k ≤ n) :
    (∑ t : Fin (n + 1), lagrangeCoeff n r t * (@aPt n t) ^ k) =
      if k = r then 1 else 0 := by
  let s : Finset (Fin (n + 1)) := Finset.univ
  have hvs : Set.InjOn (@aPt n) s := (aPt_injective n).injOn
  have hdeg : ((Polynomial.X : Polynomial ℚ) ^ k).degree < (s.card : WithBot ℕ) := by
    rw [Polynomial.degree_X_pow]
    have hcard : s.card = n + 1 := by simp [s]
    rw [hcard]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hk)
  have hEq :
      (Polynomial.X : Polynomial ℚ) ^ k =
        Lagrange.interpolate s (@aPt n)
          (fun t => ((Polynomial.X : Polynomial ℚ) ^ k).eval (@aPt n t)) :=
    Lagrange.eq_interpolate hvs hdeg
  have hcoeff := congrArg (fun p : Polynomial ℚ => p.coeff r) hEq
  rw [Polynomial.coeff_X_pow] at hcoeff
  rw [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff] at hcoeff
  have hrhs :
      (∑ t ∈ s,
        (Polynomial.C (((Polynomial.X : Polynomial ℚ) ^ k).eval (@aPt n t)) *
          Lagrange.basis s (@aPt n) t).coeff r) =
      ∑ t : Fin (n + 1), lagrangeCoeff n r t * (@aPt n t) ^ k := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.coeff_C_mul, mul_comm]
    rfl
  rw [hrhs] at hcoeff
  rw [← hcoeff]
  by_cases hkr : r = k
  · subst hkr; simp
  · have hkr' : k ≠ r := fun h => hkr h.symm
    simp [hkr, hkr']

theorem targetSubPoly_eq_lagrange (n m : ℕ) :
    targetSubPoly n m =
      ∑ jStar : Fin m,
        ∑ t : Fin (n + 1),
          MvPolynomial.C (lagrangeCoeff n (n / 2) t) *
            ∏ i : Fin n,
              (MvPolynomial.X (i, jStar) +
                MvPolynomial.C (@aPt n t) *
                  ∏ j ∈ Finset.univ.erase jStar, MvPolynomial.X (i, j)) := by
  classical
  unfold targetSubPoly
  refine Finset.sum_congr rfl fun jStar _ => ?_
  let u : Fin n → MvPolynomial (Fin n × Fin m) ℚ := fun i => MvPolynomial.X (i, jStar)
  let w : Fin n → MvPolynomial (Fin n × Fin m) ℚ :=
    fun i => ∏ j ∈ Finset.univ.erase jStar, MvPolynomial.X (i, j)
  have hexpand : ∀ t : Fin (n + 1),
      (∏ i : Fin n, (u i + MvPolynomial.C (@aPt n t) * w i)) =
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
          MvPolynomial.C ((@aPt n t) ^ S.card) * ((∏ i ∈ S, w i) * (∏ i ∈ Finset.univ \ S, u i)) := by
    intro t
    have hcomm :
        (∏ i : Fin n, (u i + MvPolynomial.C (@aPt n t) * w i)) =
          ∏ i ∈ (Finset.univ : Finset (Fin n)), (MvPolynomial.C (@aPt n t) * w i + u i) := by
      refine Finset.prod_congr rfl fun i _ => add_comm _ _
    rw [hcomm, Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_pow, mul_assoc]
  have hrhs :
      (∑ t : Fin (n + 1),
        MvPolynomial.C (lagrangeCoeff n (n / 2) t) *
          ∏ i : Fin n, (u i + MvPolynomial.C (@aPt n t) * w i)) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
        MvPolynomial.C (∑ t : Fin (n + 1), lagrangeCoeff n (n / 2) t * (@aPt n t) ^ S.card) *
          ((∏ i ∈ S, w i) * (∏ i ∈ Finset.univ \ S, u i)) := by
    simp_rw [hexpand, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hterm : ∀ t : Fin (n + 1),
        MvPolynomial.C (lagrangeCoeff n (n / 2) t) *
          (MvPolynomial.C ((@aPt n t) ^ S.card) * ((∏ i ∈ S, w i) * (∏ i ∈ Finset.univ \ S, u i))) =
        MvPolynomial.C (lagrangeCoeff n (n / 2) t * (@aPt n t) ^ S.card) *
          ((∏ i ∈ S, w i) * (∏ i ∈ Finset.univ \ S, u i)) := by
      intro t
      rw [← mul_assoc, ← map_mul]
    simp_rw [hterm]
    rw [← Finset.sum_mul, ← map_sum]
  change (∑ S ∈ Finset.powersetCard (n / 2) (Finset.univ : Finset (Fin n)),
      (∏ i ∈ S, w i) * (∏ i ∈ Finset.univ \ S, u i)) =
    ∑ t : Fin (n + 1),
      MvPolynomial.C (lagrangeCoeff n (n / 2) t) *
        ∏ i : Fin n, (u i + MvPolynomial.C (@aPt n t) * w i)
  rw [hrhs, Finset.powersetCard_eq_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hScard : S.card ≤ n := by
    calc
      S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ S
      _ = n := by simp
  rw [sum_lagrangeCoeff_mul_aPt_pow n (n / 2) hScard]
  by_cases hEq : S.card = n / 2
  · simp [hEq]
  · simp [hEq]

/-! ## 2. Counting width `≤ 3` on `ℚ`-edge-weighted bipartite graphs -/

private def extractLeftFun {n m : ℕ} (f : (Fin n ⊕ Fin m) ≃ (Fin n ⊕ Fin m))
    (hf : ∀ u : Fin n ⊕ Fin m, u.isLeft = (f u).isLeft) (i : Fin n) : Fin n :=
  match h : f (.inl i) with
  | .inl i' => i'
  | .inr _ => False.elim (by
      have hL := hf (.inl i)
      rw [h] at hL
      exact Bool.noConfusion hL)

private lemma extractLeftFun_spec {n m : ℕ} (f : (Fin n ⊕ Fin m) ≃ (Fin n ⊕ Fin m))
    (hf : ∀ u : Fin n ⊕ Fin m, u.isLeft = (f u).isLeft) (i : Fin n) :
    f (.inl i) = .inl (extractLeftFun f hf i) := by
  unfold extractLeftFun
  split
  · rename_i i' h
    exact h
  · rename_i j' h
    have hL := hf (.inl i)
    rw [h] at hL
    exact Bool.noConfusion hL

private noncomputable def extractLeftPerm {n m : ℕ} (f : (Fin n ⊕ Fin m) ≃ (Fin n ⊕ Fin m))
    (hf : ∀ u : Fin n ⊕ Fin m, u.isLeft = (f u).isLeft) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (extractLeftFun f hf) <|
    (Finite.injective_iff_bijective).mp fun i₁ i₂ hEq => by
      have h1 := extractLeftFun_spec f hf i₁
      have h2 := extractLeftFun_spec f hf i₂
      rw [hEq] at h1
      exact Sum.inl.inj (f.injective (h1.trans h2.symm))

private lemma extractLeftPerm_spec {n m : ℕ} (f : (Fin n ⊕ Fin m) ≃ (Fin n ⊕ Fin m))
    (hf : ∀ u : Fin n ⊕ Fin m, u.isLeft = (f u).isLeft) (i : Fin n) :
    f (.inl i) = .inl (extractLeftPerm f hf i) :=
  extractLeftFun_spec f hf i

private def extractRightFun {n m : ℕ} (f : (Fin n ⊕ Fin m) ≃ (Fin n ⊕ Fin m))
    (hf : ∀ u : Fin n ⊕ Fin m, u.isLeft = (f u).isLeft) (j : Fin m) : Fin m :=
  match h : f (.inr j) with
  | .inr j' => j'
  | .inl _ => False.elim (by
      have hR := hf (.inr j)
      rw [h] at hR
      exact Bool.noConfusion hR)

private lemma extractRightFun_spec {n m : ℕ} (f : (Fin n ⊕ Fin m) ≃ (Fin n ⊕ Fin m))
    (hf : ∀ u : Fin n ⊕ Fin m, u.isLeft = (f u).isLeft) (j : Fin m) :
    f (.inr j) = .inr (extractRightFun f hf j) := by
  unfold extractRightFun
  split
  · rename_i j' h
    exact h
  · rename_i i' h
    have hR := hf (.inr j)
    rw [h] at hR
    exact Bool.noConfusion hR

private noncomputable def extractRightPerm {n m : ℕ} (f : (Fin n ⊕ Fin m) ≃ (Fin n ⊕ Fin m))
    (hf : ∀ u : Fin n ⊕ Fin m, u.isLeft = (f u).isLeft) : Equiv.Perm (Fin m) :=
  Equiv.ofBijective (extractRightFun f hf) <|
    (Finite.injective_iff_bijective).mp fun j₁ j₂ hEq => by
      have h1 := extractRightFun_spec f hf j₁
      have h2 := extractRightFun_spec f hf j₂
      rw [hEq] at h1
      exact Sum.inr.inj (f.injective (h1.trans h2.symm))

private lemma extractRightPerm_spec {n m : ℕ} (f : (Fin n ⊕ Fin m) ≃ (Fin n ⊕ Fin m))
    (hf : ∀ u : Fin n ⊕ Fin m, u.isLeft = (f u).isLeft) (j : Fin m) :
    f (.inr j) = .inr (extractRightPerm f hf j) :=
  extractRightFun_spec f hf j

lemma targetSubPoly_countingWidth (n m : ℕ) :
    HasEdgeWeightedCountingWidthLe 3 (targetSubPoly n m) := by
  classical
  intro G H ⟨W, hinit, hiso, hstep⟩
  rw [targetSubPoly_eq_lagrange]
  simp only [map_sum, map_mul, map_prod, map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
  let s0 : Fin 3 := 0
  let s1 : Fin 3 := 1
  let s2 : Fin 3 := 2
  let pos0 : PebbleConfig 3 n m := fun _ => none
  obtain ⟨f0, -, hupd0⟩ := hstep pos0 hinit s0
  have hf0_part : ∀ u : Fin n ⊕ Fin m, u.isLeft = (f0 u).isLeft := fun u =>
    (hiso _ (hupd0 u)).1 s0 u (f0 u) (Function.update_self s0 _ pos0)
  let σ : Equiv.Perm (Fin m) := extractRightPerm f0 hf0_part
  conv_rhs => rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun jStar _ => ?_
  let pos1 : PebbleConfig 3 n m :=
    Function.update pos0 s0 (some (.inr jStar, .inr (σ jStar)))
  have hpos1 : pos1 ∈ W := by
    have h := hupd0 (.inr jStar)
    rw [extractRightPerm_spec f0 hf0_part jStar] at h
    exact h
  have hpos1_s0 : pos1 s0 = some (.inr jStar, .inr (σ jStar)) :=
    Function.update_self s0 _ pos0
  obtain ⟨f1, -, hupd1⟩ := hstep pos1 hpos1 s1
  have hf1_part : ∀ u : Fin n ⊕ Fin m, u.isLeft = (f1 u).isLeft := fun u =>
    (hiso _ (hupd1 u)).1 s1 u (f1 u) (Function.update_self s1 _ pos1)
  let π : Equiv.Perm (Fin n) := extractLeftPerm f1 hf1_part
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 1
  conv_rhs => rw [← Equiv.prod_comp π]
  refine Finset.prod_congr rfl fun i _ => ?_
  let pos2 : PebbleConfig 3 n m :=
    Function.update pos1 s1 (some (.inl i, .inl (π i)))
  have hpos2 : pos2 ∈ W := by
    have h := hupd1 (.inl i)
    rw [extractLeftPerm_spec f1 hf1_part i] at h
    exact h
  have hpos2_s1 : pos2 s1 = some (.inl i, .inl (π i)) :=
    Function.update_self s1 _ pos1
  have hpos2_s0 : pos2 s0 = some (.inr jStar, .inr (σ jStar)) := by
    dsimp [pos2]
    rw [Function.update_of_ne (by decide : s0 ≠ s1)]
    exact hpos1_s0
  have hG_jStar : G (i, jStar) = H (π i, σ jStar) :=
    (hiso pos2 hpos2).2.2 s1 s0 i (π i) jStar (σ jStar) hpos2_s1 hpos2_s0
  rw [hG_jStar]
  congr 1
  congr 1
  obtain ⟨f2, hpres2, hupd2⟩ := hstep pos2 hpos2 s2
  have hf2_part : ∀ u : Fin n ⊕ Fin m, u.isLeft = (f2 u).isLeft := fun u =>
    (hiso _ (hupd2 u)).1 s2 u (f2 u) (Function.update_self s2 _ pos2)
  let σ' : Equiv.Perm (Fin m) := extractRightPerm f2 hf2_part
  have hσ'_fix : σ' jStar = σ jStar := by
    have h1 := extractRightPerm_spec f2 hf2_part jStar
    have h2 := hpres2 s0 (by decide : s0 ≠ s2) (.inr jStar) (.inr (σ jStar)) hpos2_s0
    exact Sum.inr.inj (h1.symm.trans h2)
  refine Finset.prod_bij (fun (j : Fin m) _ => σ' j) ?_ ?_ ?_ ?_
  · intro j hj
    have hj_ne : j ≠ jStar := (Finset.mem_erase.mp hj).1
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro hEq
    exact hj_ne (σ'.injective (hEq.trans hσ'_fix.symm))
  · intro j₁ _ j₂ _ hEq
    exact σ'.injective hEq
  · intro j' hj'
    have hj'_ne : j' ≠ σ jStar := (Finset.mem_erase.mp hj').1
    refine ⟨σ'.symm j', Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, σ'.apply_symm_apply j'⟩
    intro hEq
    apply hj'_ne
    rw [← σ'.apply_symm_apply j', hEq, hσ'_fix]
  · intro j _
    let pos3 : PebbleConfig 3 n m :=
      Function.update pos2 s2 (some (.inr j, .inr (σ' j)))
    have hpos3 : pos3 ∈ W := by
      have h := hupd2 (.inr j)
      rw [extractRightPerm_spec f2 hf2_part j] at h
      exact h
    have hpos3_s2 : pos3 s2 = some (.inr j, .inr (σ' j)) :=
      Function.update_self s2 _ pos2
    have hpos3_s1 : pos3 s1 = some (.inl i, .inl (π i)) := by
      dsimp [pos3]
      rw [Function.update_of_ne (by decide : s1 ≠ s2)]
      exact hpos2_s1
    exact (hiso pos3 hpos3).2.2 s1 s2 i (π i) j (σ' j) hpos3_s1 hpos3_s2

lemma counterexamplePattern_countingWidth (n m : ℕ) :
    HasEdgeWeightedCountingWidthLe 3 ((counterexamplePattern n m).subPoly n m) := by
  unfold counterexamplePattern
  split_ifs with h
  · rw [activePattern_subPoly h.1 h.2]
    exact targetSubPoly_countingWidth n m
  · rw [emptyPattern_subPoly]
    intro G H _
    simp

end TruthMines.Results.LogicalVertexCoverSubgraph
