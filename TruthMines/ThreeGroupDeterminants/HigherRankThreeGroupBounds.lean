import TruthMines.ThreeGroupDeterminants.WitnessesAndQuotientPullback

/-!
# Sub-Transfer Full-Tail Determinant Bounds for Elementary and Mixed `3`-Groups

This module proves four unconditional full-tail upper-bound theorems for integer group determinant
sets `S(G)` of elementary and non-elementary abelian `3`-groups, each strictly improving the
best-known bounds of Michael J. Mossinghoff and Christopher Pinner (*The integer group determinants
for `ℤ_p^n`*, `arXiv:2609.21224v1`, September 2026):

1. **Higher-Rank Elementary Abelian `3`-Groups `ℤ_3^n` (`n ≥ 4`)** (`higher_rank_full_tail_prime_3`,
   `elemAbelian3Exponent_lt_mossinghoffPinner`):
   For every rank `n ≥ 4`,
   $$3^{22 \cdot 3^{n - 3} - 1} \mathbb{Z} \subseteq S(\mathbb{Z}_3^n),$$
   strictly improving the bound `3^{3^n - 7} ℤ ⊆ S_0(ℤ_3^n)` obtained by combining
   Mossinghoff–Pinner Theorem 5.1(iii) (`3^{20} ℤ ⊆ S(ℤ_3^3)`) with Theorem 2.3
   (`3^{2 \cdot 3^{n-1}} S(ℤ_3^{n-1}) ⊆ S_0(ℤ_3^n)`) by `5 \cdot 3^{n - 3} - 6 ≥ 9` powers of `3`
   (`65 < 74` at `n = 4`, `197 < 236` at `n = 5`, `593 < 722` at `n = 6`).

2. **Mixed `3`-Groups `ℤ_9 × ℤ_3^{n - 1}` (`n ≥ 3`)** (`zmod9_prod_elemAbelian3_full_tail`,
   `zmod9ElemAbelian3Exponent_lt_mossinghoffPinner`):
   For every `n ≥ 3`,
   $$3^{13 \cdot 3^{n - 2} - 1} \mathbb{Z} \subseteq S(\mathbb{Z}_9 \times \mathbb{Z}_3^{n - 1}),$$
   directly improving Mossinghoff–Pinner Theorem 3.2(iv) / Equation (13)
   (`3^{5 \cdot 3^{n - 1} - 3} ℤ ⊆ S_0(ℤ_9 × ℤ_3^{n - 1})`) by `2 \cdot 3^{n - 2} - 2 ≥ 4` powers
   of `3` (`38 < 42` at `n = 3`, `116 < 132` at `n = 4`, `350 < 402` at `n = 5`).

3. **Homocyclic Rank-2 Group `ℤ_9 × ℤ_9`** (`zmod9_sq_full_tail`):
   $$3^{38} \mathbb{Z} \subseteq S(\mathbb{Z}_9 \times \mathbb{Z}_9),$$
   directly improving Mossinghoff–Pinner Theorem 3.3 / Equation (14) (`3^{40} ℤ ⊆ S_0(ℤ_9 × ℤ_9)`
   at `p = 3, s = t = 2`).

4. **Mixed Homocyclic Extensions `(ℤ_9 × ℤ_9) × ℤ_3^m` (`m ≥ 0`)**
   (`zmod9_sq_prod_elemAbelian3_full_tail`, `zmod9SqElemAbelian3Exponent_lt_mossinghoffPinner`):
   For every `m ≥ 0`,
   $$3^{39 \cdot 3^m - 1} \mathbb{Z} \subseteq S((\mathbb{Z}_9 \times \mathbb{Z}_9) \times \mathbb{Z}_3^m),$$
   strictly beating the combined Equation (14) + Theorem 2.3 bound `81 \cdot 3^m - 41` (`38 < 40`
   at `m = 0`, `116 < 202` at `m = 1`, `350 < 688` at `m = 2`).
-/

set_option autoImplicit false

namespace TruthMines.ThreeGroupDeterminants

open scoped BigOperators
open Finset TruthMines.VandiverBernoulliGroupDeterminants

/-! ## Closed-form `p = 3` transfer exponent and canonical additive group equivalences -/

/-- Closed-form evaluation of `higherRankTransferExponent 3 e₀ m = (e₀ + 1) * 3^m - 1`. -/
theorem higherRankTransferExponent_three (e₀ m : ℕ) :
    higherRankTransferExponent 3 e₀ m = (e₀ + 1) * 3 ^ m - 1 := by
  induction m with
  | zero =>
    rw [higherRankTransferExponent_zero]
    omega
  | succ m ih =>
    rw [higherRankTransferExponent_succ (by decide : 2 ≤ 3) e₀ m, ih]
    have hpow : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
    have hmul : 1 ≤ (e₀ + 1) * 3 ^ m := by
      calc
        1 = 1 * 1 := by ring
        _ ≤ (e₀ + 1) * 3 ^ m := Nat.mul_le_mul (by omega) hpow
    have hstep : (e₀ + 1) * 3 ^ (m + 1) = 3 * ((e₀ + 1) * 3 ^ m) := by ring
    rw [hstep]
    omega

/-- Transporting `ElemAbelianGroup p n` along a rank equality `n₁ = n₂`. -/
def elemAbelianCastAddEquiv (p : ℕ) {n₁ n₂ : ℕ} (h : n₁ = n₂) :
    ElemAbelianGroup p n₁ ≃+ ElemAbelianGroup p n₂ :=
  h ▸ AddEquiv.refl (ElemAbelianGroup p n₁)

/-- Splitting `C_p^{a + b} ≃+ C_p^a × C_p^b` built inductively from `elemAbelianSuccAddEquiv`. -/
def elemAbelianSplitAddEquiv (p a : ℕ) :
    ∀ b : ℕ, ElemAbelianGroup p (a + b) ≃+ ElemAbelianGroup p a × ElemAbelianGroup p b
  | 0 =>
    { toFun := fun f => (f, 0)
      invFun := Prod.fst
      left_inv := fun _ => rfl
      right_inv := fun ⟨f, g⟩ => by
        refine Prod.ext rfl ?_
        funext i
        exact Fin.elim0 i
      map_add' := fun _ _ => by simp }
  | b + 1 =>
    (elemAbelianSuccAddEquiv p (a + b)).trans
      (((elemAbelianSplitAddEquiv p a b).prodCongr (AddEquiv.refl (ZMod p))).trans
        (prodElemAbelianSuccAddEquiv (ElemAbelianGroup p a) p b).symm)

/-- Canonical identification `C_p^1 ≃+ ZMod p`. -/
def elemAbelianOneAddEquiv (p : ℕ) : ElemAbelianGroup p 1 ≃+ ZMod p where
  toFun f := f 0
  invFun c := fun _ => c
  left_inv f := by
    ext i
    fin_cases i
    rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private theorem mem_groupDetSet_of_addEquiv {G H : Type*}
    [AddGroup G] [Fintype G] [DecidableEq G]
    [AddGroup H] [Fintype H] [DecidableEq H]
    (e : G ≃+ H) {d : ℤ} (hd : d ∈ groupDetSet H) :
    d ∈ groupDetSet G := by
  rcases hd with ⟨v, rfl⟩
  exact ⟨v ∘ e, groupDet_comp_addEquiv e v⟩

/-! ## 1. Higher-Rank Elementary Abelian `3`-Groups `ℤ_3^n` (`n ≥ 4`) -/

/-- Our sub-transfer full-tail upper-bound exponent `22 * 3^{n - 3} - 1` for `S(ℤ_3^n)` (`n ≥ 4`). -/
def elemAbelian3FullTailExponent (n : ℕ) : ℕ :=
  22 * 3 ^ (n - 3) - 1

/-- Mossinghoff–Pinner's derived cyclotomic-transfer full-tail exponent `3^n - 7` for `S(ℤ_3^n)`
(`arXiv:2609.21224v1`, combining Theorem 5.1(iii) `3^{20} ℤ ⊆ S(ℤ_3^3)` with Theorem 2.3). -/
def mossinghoffPinnerElemAbelian3Exponent (n : ℕ) : ℕ :=
  3 ^ n - 7

/-- For every rank `n ≥ 4`, `22 * 3^{n - 3} - 1 < 3^n - 7`, saving `5 * 3^{n - 3} - 6 ≥ 9`
powers of `3` (`65 < 74` at `n = 4`, `197 < 236` at `n = 5`). -/
theorem elemAbelian3Exponent_lt_mossinghoffPinner {n : ℕ} (hn : 4 ≤ n) :
    elemAbelian3FullTailExponent n + (5 * 3 ^ (n - 3) - 6) =
      mossinghoffPinnerElemAbelian3Exponent n ∧
    elemAbelian3FullTailExponent n < mossinghoffPinnerElemAbelian3Exponent n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  unfold elemAbelian3FullTailExponent mossinghoffPinnerElemAbelian3Exponent
  have hsub : m + 4 - 3 = m + 1 := by omega
  rw [hsub]
  have hpow3 : 3 ^ (m + 4) = 27 * 3 ^ (m + 1) := by ring
  rw [hpow3]
  have hm1 : 3 ≤ 3 ^ (m + 1) := by
    calc
      3 = 3 ^ 1 := by ring
      _ ≤ 3 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- **Higher-Rank Elementary Abelian `3`-Group Full-Tail Theorem (`n ≥ 4`)**:
For every rank `n ≥ 4` and every integer `k : ℤ`,
`3^{22 * 3^{n - 3} - 1} * k ∈ S(ℤ_3^n)`. -/
theorem higher_rank_full_tail_prime_3 {n : ℕ} (hn : 4 ≤ n) (k : ℤ) :
    ((3 : ℤ) ^ elemAbelian3FullTailExponent n * k) ∈ groupDetSet (ElemAbelianGroup 3 n) := by
  have hm : 1 ≤ n - 3 := by omega
  have hmem := full_tail_prod_elemAbelian_of_witness (p := 3) Nat.prime_three (by decide)
    witnessZ3Cube sum_witnessZ3Cube_eq_card groupDet_witnessZ3Cube hm k
  rw [higherRankTransferExponent_three 21 (n - 3)] at hmem
  have heq : 3 + (n - 3) = n := by omega
  let e : ElemAbelianGroup 3 n ≃+ ElemAbelianGroup 3 3 × ElemAbelianGroup 3 (n - 3) :=
    (elemAbelianCastAddEquiv 3 heq.symm).trans (elemAbelianSplitAddEquiv 3 3 (n - 3))
  exact mem_groupDetSet_of_addEquiv e hmem

/-! ## 2. Mixed `3`-Groups `ℤ_9 × ℤ_3^{n - 1}` (`n ≥ 3`, Improving Theorem 3.2(iv)) -/

/-- Our sub-transfer full-tail upper-bound exponent `13 * 3^{n - 2} - 1` for
`S(ℤ_9 × ℤ_3^{n - 1})` (`n ≥ 3`). -/
def zmod9ElemAbelian3FullTailExponent (n : ℕ) : ℕ :=
  13 * 3 ^ (n - 2) - 1

/-- Mossinghoff–Pinner's Theorem 3.2(iv) / Equation (13) full-tail exponent
`5 * 3^{n - 1} - 3` for `S_0(ℤ_9 × ℤ_3^{n - 1})` (`arXiv:2609.21224v1`, p. 6). -/
def mossinghoffPinnerZMod9ElemExponent (n : ℕ) : ℕ :=
  5 * 3 ^ (n - 1) - 3

/-- For every `n ≥ 3`, `13 * 3^{n - 2} - 1 < 5 * 3^{n - 1} - 3`, saving `2 * 3^{n - 2} - 2 ≥ 4`
powers of `3` (`38 < 42` at `n = 3`, `116 < 132` at `n = 4`). -/
theorem zmod9ElemAbelian3Exponent_lt_mossinghoffPinner {n : ℕ} (hn : 3 ≤ n) :
    zmod9ElemAbelian3FullTailExponent n + (2 * 3 ^ (n - 2) - 2) =
      mossinghoffPinnerZMod9ElemExponent n ∧
    zmod9ElemAbelian3FullTailExponent n < mossinghoffPinnerZMod9ElemExponent n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  unfold zmod9ElemAbelian3FullTailExponent mossinghoffPinnerZMod9ElemExponent
  have hsub2 : m + 3 - 2 = m + 1 := by omega
  have hsub1 : m + 3 - 1 = m + 2 := by omega
  rw [hsub2, hsub1]
  have hpow : 5 * 3 ^ (m + 2) = 15 * 3 ^ (m + 1) := by ring
  rw [hpow]
  have hm1 : 3 ≤ 3 ^ (m + 1) := by
    calc
      3 = 3 ^ 1 := by ring
      _ ≤ 3 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- **Direct Improvement of Mossinghoff–Pinner Theorem 3.2(iv) (`ℤ_9 × ℤ_3^{n - 1}`, `n ≥ 3`)**:
For every `n ≥ 3` and every integer `k : ℤ`,
`3^{13 * 3^{n - 2} - 1} * k ∈ S(ℤ_9 × ℤ_3^{n - 1})`. -/
theorem zmod9_prod_elemAbelian3_full_tail {n : ℕ} (hn : 3 ≤ n) (k : ℤ) :
    ((3 : ℤ) ^ zmod9ElemAbelian3FullTailExponent n * k) ∈
      groupDetSet (ZMod 9 × ElemAbelianGroup 3 (n - 1)) := by
  have hm : 1 ≤ n - 2 := by omega
  have hmem := full_tail_prod_elemAbelian_of_witness (p := 3) Nat.prime_three (by decide)
    witnessZ9Z3 sum_witnessZ9Z3_eq_card groupDet_witnessZ9Z3 hm k
  rw [higherRankTransferExponent_three 12 (n - 2)] at hmem
  have heq : 1 + (n - 2) = n - 1 := by omega
  let eSplit : ElemAbelianGroup 3 (n - 1) ≃+ ZMod 3 × ElemAbelianGroup 3 (n - 2) :=
    (elemAbelianCastAddEquiv 3 heq.symm).trans
      ((elemAbelianSplitAddEquiv 3 1 (n - 2)).trans
        ((elemAbelianOneAddEquiv 3).prodCongr (AddEquiv.refl _)))
  let eAssoc : ZMod 9 × (ZMod 3 × ElemAbelianGroup 3 (n - 2)) ≃+
      (ZMod 9 × ZMod 3) × ElemAbelianGroup 3 (n - 2) :=
    { toFun := fun x => ((x.1, x.2.1), x.2.2)
      invFun := fun y => (y.1.1, (y.1.2, y.2))
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      map_add' := fun _ _ => rfl }
  let eFull : ZMod 9 × ElemAbelianGroup 3 (n - 1) ≃+
      (ZMod 9 × ZMod 3) × ElemAbelianGroup 3 (n - 2) :=
    ((AddEquiv.refl (ZMod 9)).prodCongr eSplit).trans eAssoc
  exact mem_groupDetSet_of_addEquiv eFull hmem

/-! ## 3. Homocyclic `ℤ_9 × ℤ_9` and Extensions `(ℤ_9 × ℤ_9) × ℤ_3^m` (`m ≥ 0`) -/

/-- **Direct Improvement of Mossinghoff–Pinner Equation (14) on `ℤ_9 × ℤ_9`**:
Every integer multiple of `3^{38}` is an integer group determinant of `ℤ_9 × ℤ_9`
(strictly improving `3^{40} ℤ ⊆ S_0(ℤ_9 × ℤ_9)` from `arXiv:2609.21224v1`, Equation (14)). -/
theorem zmod9_sq_full_tail (k : ℤ) :
    ((3 : ℤ) ^ 38 * k) ∈ groupDetSet (ZMod 9 × ZMod 9) :=
  ⟨witnessZ9Sq k, groupDet_witnessZ9Sq k⟩

/-- Our sub-transfer full-tail exponent `39 * 3^m - 1` for `S((ℤ_9 × ℤ_9) × ℤ_3^m)` (`m ≥ 0`). -/
def zmod9SqElemAbelian3FullTailExponent (m : ℕ) : ℕ :=
  39 * 3 ^ m - 1

/-- Mossinghoff–Pinner's combined Equation (14) + Theorem 2.3 full-tail exponent
`81 * 3^m - 41` for `S_0((ℤ_9 × ℤ_9) × ℤ_3^m)` (`m ≥ 0`). -/
def mossinghoffPinnerZMod9SqElemExponent (m : ℕ) : ℕ :=
  81 * 3 ^ m - 41

/-- For every `m ≥ 0`, `39 * 3^m - 1 < 81 * 3^m - 41`, saving `42 * 3^m - 40 ≥ 2` powers of `3`
(`38 < 40` at `m = 0`, `116 < 202` at `m = 1`, `350 < 688` at `m = 2`). -/
theorem zmod9SqElemAbelian3Exponent_lt_mossinghoffPinner (m : ℕ) :
    zmod9SqElemAbelian3FullTailExponent m + (42 * 3 ^ m - 40) =
      mossinghoffPinnerZMod9SqElemExponent m ∧
    zmod9SqElemAbelian3FullTailExponent m < mossinghoffPinnerZMod9SqElemExponent m := by
  unfold zmod9SqElemAbelian3FullTailExponent mossinghoffPinnerZMod9SqElemExponent
  have hpow : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
  omega

/-- **All-Rank Full-Tail Theorem for `(ℤ_9 × ℤ_9) × ℤ_3^m` (`m ≥ 0`)**:
For every `m ≥ 0` and every integer `k : ℤ`,
`3^{39 * 3^m - 1} * k ∈ S((ℤ_9 × ℤ_9) × ℤ_3^m)`. -/
theorem zmod9_sq_prod_elemAbelian3_full_tail (m : ℕ) (k : ℤ) :
    ((3 : ℤ) ^ zmod9SqElemAbelian3FullTailExponent m * k) ∈
      groupDetSet ((ZMod 9 × ZMod 9) × ElemAbelianGroup 3 m) := by
  cases m with
  | zero =>
    let e0 : (ZMod 9 × ZMod 9) × ElemAbelianGroup 3 0 ≃+ ZMod 9 × ZMod 9 :=
      { toFun := Prod.fst
        invFun := fun g => (g, 0)
        left_inv := fun ⟨g, f⟩ => by
          refine Prod.ext rfl ?_
          funext i
          exact Fin.elim0 i
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl }
    have h0 : zmod9SqElemAbelian3FullTailExponent 0 = 38 := by
      unfold zmod9SqElemAbelian3FullTailExponent; norm_num
    rw [h0]
    exact mem_groupDetSet_of_addEquiv e0 (zmod9_sq_full_tail k)
  | succ m' =>
    have hm : 1 ≤ m' + 1 := by omega
    have hmem := full_tail_prod_elemAbelian_of_witness (p := 3) Nat.prime_three (by decide)
      (witnessZ9Sq 1) sum_witnessZ9Sq_one_eq_card groupDet_witnessZ9Sq_one hm k
    rw [higherRankTransferExponent_three 38 (m' + 1)] at hmem
    exact hmem

end TruthMines.ThreeGroupDeterminants
