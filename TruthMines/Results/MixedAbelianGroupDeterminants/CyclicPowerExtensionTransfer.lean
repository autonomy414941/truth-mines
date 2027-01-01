module

public import TruthMines.Core.GroupTheory.AugmentationTransfer
public import TruthMines.Results.VandiverBernoulliGroupDeterminants.Statement

/-!
# Universal Index-`p` Cyclic-Power Extension Transfer for Integer Group Determinants

For an odd prime `p` and integers `t ≥ s ≥ 1`, Michael J. Mossinghoff and Christopher Pinner
(*The integer group determinants for `ℤ_p^n`*, `arXiv:2609.21224v1`, September 2026, Theorem 3.3,
Equation (14)) proved the two-factor full-tail inclusion
`p^{2 t p^s + 2 s} ℤ ⊆ S_0(ℤ_{p^t} × ℤ_{p^s})` by iterating a cyclotomic norm step along
`ℤ_{p^r} → ℤ_{p^{r + 1}}` that adds `2 t p^r + 2` at each step.

This module establishes an **augmentation-matched cyclic-power extension transfer** along the
non-split index-`p` subgroup `G₀ × p ℤ_{p^{r + 1}} ⊆ G₀ × ℤ_{p^{r + 1}}` for **any** finite
additive group `G₀`, any odd prime `p ≥ 3`, and any `r : ℕ`:

* Even though `G₀ × ℤ_{p^{r + 1}}` is **not** isomorphic to `(G₀ × ℤ_{p^r}) × ℤ_p` when `r ≥ 1`,
  because `transferVec` is constant on every non-zero coset of `G₀ × p ℤ_{p^{r + 1}}`, the
  extension carry cocycle vanishes on every off-diagonal coset block. Consequently, under the
  `(p * u + c)` coset bijection `cyclicPowerStepEquiv`, the group matrix of
  `cyclicPowerStepVec p r v₁ k` on `G₀ × ZMod (p ^ (r + 1))` is **permutation-similar** to the
  group matrix of `transferVec p v₁ k` on `(G₀ × ZMod (p ^ r)) × ZMod p`.
* Whenever `v₁ : G₀ × ZMod (p ^ r) → ℤ` satisfies `∑ z, v₁ z = |G₀ × ZMod (p ^ r)|`, every
  `k : ℤ` satisfies
  `groupDet (cyclicPowerStepVec p r v₁ k) = k * p^2 * (groupDet v₁)^p`
  (`groupDet_cyclicPowerStepVec_eq`), while `k = 1` preserves augmentation matching
  `∑ z, cyclicPowerStepVec p r v₁ 1 z = |G₀ × ZMod (p ^ (r + 1))|`
  (`sum_cyclicPowerStepVec_one`).
* Iterating from an augmentation-matched `G₀ × ZMod p` witness with determinant `p^{e₁}` yields
  `p^{p^{s - 1} e₁ + 2 (p^{s - 1} - 1) / (p - 1)} ℤ ⊆ S(G₀ × ZMod (p^s))` for every `s ≥ 2`
  (`full_tail_prod_zmod_pow_of_witness`), scaling any saving `Δ = (2 t p + 2) - e₁` on
  `ℤ_{p^t} × ℤ_p` to `p^{s - 1} Δ` on `ℤ_{p^t} × ℤ_{p^s}` (`2 ≤ s ≤ t`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.MixedAbelianGroupDeterminants

open scoped BigOperators
open TruthMines.Core.GroupTheory (transferVec sum_transferVec_one det_circulant_transferVec_eq det_circulant_comp_addEquiv augmentationTransferExponent_zero augmentationTransferExponent_succ)
open Finset Matrix TruthMines.VandiverBernoulliGroupDeterminants

/-! ## Coset Bijection `(G₀ × ZMod (p^r)) × ZMod p ≃ G₀ × ZMod (p^(r + 1))` -/

/-- Set bijection `((g, u), c) ↦ (g, p * u.val + c.val)` between `(G₀ × ZMod (p ^ r)) × ZMod p`
and `G₀ × ZMod (p ^ (r + 1))` decomposing `ZMod (p ^ (r + 1))` into `ZMod p`-cosets of the
index-`p` subgroup `p ZMod (p ^ (r + 1)) ≅ ZMod (p ^ r)`. -/
def cyclicPowerStepEquiv (G₀ : Type*) (p r : ℕ) [NeZero p] :
    (G₀ × ZMod (p ^ r)) × ZMod p ≃ G₀ × ZMod (p ^ (r + 1)) where
  toFun x := (x.1.1, ((p * x.1.2.val + x.2.val : ℕ) : ZMod (p ^ (r + 1))))
  invFun z :=
    ((z.1, ((z.2.val / p : ℕ) : ZMod (p ^ r))), ((z.2.val % p : ℕ) : ZMod p))
  left_inv := by
    rintro ⟨⟨g, u⟩, c⟩
    have hp_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
    have hu_lt : u.val < p ^ r := ZMod.val_lt u
    have hc_lt : c.val < p := ZMod.val_lt c
    have hsum_lt : p * u.val + c.val < p ^ (r + 1) := by
      have hle : u.val + 1 ≤ p ^ r := Nat.succ_le_of_lt hu_lt
      calc
        p * u.val + c.val < p * u.val + p := Nat.add_lt_add_left hc_lt _
        _ = p * (u.val + 1) := by ring
        _ ≤ p * p ^ r := Nat.mul_le_mul_left p hle
        _ = p ^ (r + 1) := (pow_succ' p r).symm
    have hval : (((p * u.val + c.val : ℕ) : ZMod (p ^ (r + 1)))).val = p * u.val + c.val :=
      ZMod.val_natCast_of_lt hsum_lt
    have hdiv : (p * u.val + c.val) / p = u.val := by
      rw [Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hc_lt, add_zero]
    have hmod : (p * u.val + c.val) % p = c.val := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hc_lt]
    ext
    · rfl
    · dsimp only
      rw [hval, hdiv, ZMod.natCast_zmod_val]
    · dsimp only
      rw [hval, hmod, ZMod.natCast_zmod_val]
  right_inv := by
    rintro ⟨g, y⟩
    have hp_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
    have hy_lt : y.val < p ^ (r + 1) := ZMod.val_lt y
    have hq_lt : y.val / p < p ^ r := by
      rw [Nat.div_lt_iff_lt_mul hp_pos, mul_comm, ← pow_succ']
      exact hy_lt
    have hr_lt : y.val % p < p := Nat.mod_lt y.val hp_pos
    have hq_val : (((y.val / p : ℕ) : ZMod (p ^ r))).val = y.val / p :=
      ZMod.val_natCast_of_lt hq_lt
    have hr_val : (((y.val % p : ℕ) : ZMod p)).val = y.val % p :=
      ZMod.val_natCast_of_lt hr_lt
    ext
    · rfl
    · dsimp only
      rw [hq_val, hr_val, Nat.div_add_mod, ZMod.natCast_zmod_val]

/-! ## Cyclic-Power Extension Transfer Vector and Permutation Similarity -/

/-- Augmentation-matched extension transfer vector on `G₀ × ZMod (p ^ (r + 1))` lifted from
`v₁ : G₀ × ZMod (p ^ r) → ℤ` along the index-`p` subgroup `G₀ × p ZMod (p ^ (r + 1))`:
* `(g, y)` with `y ≡ 0 (mod p)` (`y = p * u`) maps to `v₁ (g, u) + (k - 2)`,
* `(g, y)` with `y ≡ 1 (mod p)` maps to `k + 1`,
* `(g, y)` with `y ≢ 0, 1 (mod p)` maps to `k`. -/
def cyclicPowerStepVec {G₀ : Type*} (p r : ℕ) [NeZero p]
    (v₁ : G₀ × ZMod (p ^ r) → ℤ) (k : ℤ) : G₀ × ZMod (p ^ (r + 1)) → ℤ :=
  fun z =>
    let c : ZMod p := (z.2.val : ZMod p)
    if c = 0 then v₁ (z.1, ((z.2.val / p : ℕ) : ZMod (p ^ r))) + (k - 2)
    else if c = 1 then k + 1
    else k

/-- Key carry-cancellation lemma: evaluating `cyclicPowerStepVec` on any difference
`e x₁ - e x₂` in `G₀ × ZMod (p ^ (r + 1))` coincides identically with `transferVec` on
`x₁ - x₂` in `(G₀ × ZMod (p ^ r)) × ZMod p`. -/
theorem cyclicPowerStepVec_sub_equiv {G₀ : Type*} [AddGroup G₀] (p r : ℕ) [NeZero p]
    (v₁ : G₀ × ZMod (p ^ r) → ℤ) (k : ℤ)
    (x₁ x₂ : (G₀ × ZMod (p ^ r)) × ZMod p) :
    cyclicPowerStepVec p r v₁ k
      (cyclicPowerStepEquiv G₀ p r x₁ - cyclicPowerStepEquiv G₀ p r x₂) =
      transferVec p v₁ k (x₁ - x₂) := by
  rcases x₁ with ⟨⟨g₁, u₁⟩, c₁⟩
  rcases x₂ with ⟨⟨g₂, u₂⟩, c₂⟩
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  let π : ZMod (p ^ (r + 1)) →+* ZMod p :=
    ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero r)) (ZMod p)
  have hπ_val : ∀ z : ZMod (p ^ (r + 1)), (z.val : ZMod p) = π z := by
    intro z
    conv_rhs => rw [← ZMod.natCast_zmod_val z, map_natCast]
  let y₁ : ZMod (p ^ (r + 1)) := ((p * u₁.val + c₁.val : ℕ) : ZMod (p ^ (r + 1)))
  let y₂ : ZMod (p ^ (r + 1)) := ((p * u₂.val + c₂.val : ℕ) : ZMod (p ^ (r + 1)))
  have hπ_y₁ : π y₁ = c₁ := by
    dsimp only [y₁]
    rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add,
      ZMod.natCast_zmod_val]
  have hπ_y₂ : π y₂ = c₂ := by
    dsimp only [y₂]
    rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add,
      ZMod.natCast_zmod_val]
  have hmod_diff : ((y₁ - y₂).val : ZMod p) = c₁ - c₂ := by
    rw [hπ_val (y₁ - y₂), map_sub, hπ_y₁, hπ_y₂]
  change cyclicPowerStepVec p r v₁ k (g₁ - g₂, y₁ - y₂) =
    transferVec p v₁ k ((g₁ - g₂, u₁ - u₂), c₁ - c₂)
  unfold cyclicPowerStepVec transferVec
  dsimp only
  rw [hmod_diff]
  by_cases hc0 : c₁ - c₂ = 0
  · simp only [hc0, ↓reduceIte]
    have hc_eq : c₁ = c₂ := sub_eq_zero.mp hc0
    have hy_diff : y₁ - y₂ = ((p * (u₁ - u₂).val : ℕ) : ZMod (p ^ (r + 1))) := by
      have hu_eq : (((u₁.val : ℤ) - (u₂.val : ℤ) : ℤ) : ZMod (p ^ r)) =
          (((u₁ - u₂).val : ℤ) : ZMod (p ^ r)) := by
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      have hdvd : ((p ^ r : ℕ) : ℤ) ∣
          (((u₁.val : ℤ) - (u₂.val : ℤ)) - ((u₁ - u₂).val : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        rw [Int.cast_sub, hu_eq, sub_self]
      rcases hdvd with ⟨q, hq⟩
      have hmul_p :
          ((p * u₁.val : ℕ) : ℤ) - ((p * u₂.val : ℕ) : ℤ) -
            ((p * (u₁ - u₂).val : ℕ) : ℤ) = ((p ^ (r + 1) : ℕ) : ℤ) * q := by
        rw [pow_succ']
        push_cast at hq ⊢
        calc
          (p : ℤ) * (u₁.val : ℤ) - (p : ℤ) * (u₂.val : ℤ) -
              (p : ℤ) * ((u₁ - u₂).val : ℤ)
            = (p : ℤ) * (((u₁.val : ℤ) - (u₂.val : ℤ)) - ((u₁ - u₂).val : ℤ)) := by ring
          _ = (p : ℤ) * ((p : ℤ) ^ r * q) := by rw [hq]
          _ = (p : ℤ) * (p : ℤ) ^ r * q := by ring
      have hy_sub : y₁ - y₂ =
          (((p * u₁.val : ℕ) : ℤ) - ((p * u₂.val : ℕ) : ℤ) : ZMod (p ^ (r + 1))) := by
        dsimp only [y₁, y₂]
        rw [hc_eq]
        push_cast
        ring
      rw [hy_sub]
      apply sub_eq_zero.mp
      have hcast0 :
          ((((p * u₁.val : ℕ) : ℤ) - ((p * u₂.val : ℕ) : ℤ) -
            ((p * (u₁ - u₂).val : ℕ) : ℤ) : ℤ) : ZMod (p ^ (r + 1))) = 0 := by
        rw [hmul_p, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
      simpa using hcast0
    have hmul_lt : p * (u₁ - u₂).val < p ^ (r + 1) := by
      rw [pow_succ']
      exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt (u₁ - u₂)) hp_pos
    rw [hy_diff, ZMod.val_natCast_of_lt hmul_lt, Nat.mul_div_right _ hp_pos,
      ZMod.natCast_zmod_val]
  · simp only [hc0, ↓reduceIte]

theorem cyclicPowerStepVec_equiv {G₀ : Type*} [AddGroup G₀] (p r : ℕ) [NeZero p]
    (v₁ : G₀ × ZMod (p ^ r) → ℤ) (k : ℤ)
    (x : (G₀ × ZMod (p ^ r)) × ZMod p) :
    cyclicPowerStepVec p r v₁ k (cyclicPowerStepEquiv G₀ p r x) =
      transferVec p v₁ k x := by
  have h0 : cyclicPowerStepEquiv G₀ p r 0 = 0 := by
    simp [cyclicPowerStepEquiv]
  simpa [h0] using cyclicPowerStepVec_sub_equiv p r v₁ k x 0

/-- At `k = 1`, `cyclicPowerStepVec p r v₁ 1` preserves the augmentation-matching invariant
`∑ z, w z = |G₀ × ZMod (p ^ (r + 1))|` whenever `∑ u, v₁ u = |G₀ × ZMod (p ^ r)|` and `p ≥ 3`. -/
theorem sum_cyclicPowerStepVec_one {G₀ : Type*} [AddGroup G₀] [Fintype G₀]
    (p r : ℕ) [NeZero p] (hp_odd : 3 ≤ p)
    (v₁ : G₀ × ZMod (p ^ r) → ℤ)
    (hsum : ∑ u : G₀ × ZMod (p ^ r), v₁ u = (Fintype.card (G₀ × ZMod (p ^ r)) : ℤ)) :
    ∑ z : G₀ × ZMod (p ^ (r + 1)), cyclicPowerStepVec p r v₁ 1 z =
      (Fintype.card (G₀ × ZMod (p ^ (r + 1))) : ℤ) := by
  let e := cyclicPowerStepEquiv G₀ p r
  have heq : ∑ z : G₀ × ZMod (p ^ (r + 1)), cyclicPowerStepVec p r v₁ 1 z =
      ∑ x : (G₀ × ZMod (p ^ r)) × ZMod p, transferVec p v₁ 1 x := by
    rw [← Equiv.sum_comp e (cyclicPowerStepVec p r v₁ 1)]
    exact Finset.sum_congr rfl fun x _ => cyclicPowerStepVec_equiv p r v₁ 1 x
  rw [heq, sum_transferVec_one p hp_odd v₁ hsum, Fintype.card_congr e]

/-- **Exact Cyclic-Power Extension Group Determinant Transfer Theorem**:
For any finite additive group `G₀`, odd prime `p ≥ 3`, `r : ℕ`, augmentation-matched vector
`v₁ : G₀ × ZMod (p ^ r) → ℤ` (`∑ u, v₁ u = |G₀ × ZMod (p ^ r)|`), and `k : ℤ`,
`groupDet (cyclicPowerStepVec p r v₁ k) = k * p^2 * (groupDet v₁)^p`. -/
theorem groupDet_cyclicPowerStepVec_eq {G₀ : Type*} [AddGroup G₀] [Fintype G₀] [DecidableEq G₀]
    {p : ℕ} [NeZero p] (hp : p.Prime) (hp_odd : 3 ≤ p) (r : ℕ)
    (v₁ : G₀ × ZMod (p ^ r) → ℤ)
    (hsum : ∑ u : G₀ × ZMod (p ^ r), v₁ u = (Fintype.card (G₀ × ZMod (p ^ r)) : ℤ))
    (k : ℤ) :
    groupDet (cyclicPowerStepVec p r v₁ k) = k * (p : ℤ) ^ 2 * (groupDet v₁) ^ p := by
  let e := cyclicPowerStepEquiv G₀ p r
  have hmat : Matrix.reindex e.symm e.symm (groupMatrix (cyclicPowerStepVec p r v₁ k)) =
      groupMatrix (transferVec p v₁ k) := by
    ext x₁ x₂
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, groupMatrix, Matrix.circulant_apply]
    exact cyclicPowerStepVec_sub_equiv p r v₁ k x₁ x₂
  have hdet_eq : groupDet (cyclicPowerStepVec p r v₁ k) = groupDet (transferVec p v₁ k) := by
    unfold groupDet
    rw [← Matrix.det_reindex_self e.symm (groupMatrix (cyclicPowerStepVec p r v₁ k)), hmat]
  rw [hdet_eq, (show groupDet (transferVec p v₁ k) = k * (p : ℤ) ^ 2 * (groupDet v₁) ^ p from
        det_circulant_transferVec_eq hp hp_odd v₁ hsum k)]

/-! ## Inductive Propagation Along `G₀ × ZMod (p^s)` for All `s ≥ 1` -/

/-- Canonical additive equivalence `G₀ × ZMod m ≃+ G₀ × ZMod n` when `m = n`. -/
def prodZModCongrAddEquiv (G₀ : Type*) [AddGroup G₀] {m n : ℕ} (h : m = n) :
    G₀ × ZMod m ≃+ G₀ × ZMod n :=
  h ▸ AddEquiv.refl (G₀ × ZMod m)

/-- Inductive propagation of an augmentation-matched `G₀ × ZMod p` witness (`∑ v₁ = |G₀ × ZMod p|`,
`groupDet v₁ = p^{e₁}`) to augmentation-matched `G₀ × ZMod (p ^ (m + 1))` witnesses with
determinant `p^{higherRankTransferExponent p e₁ m}` for all `m : ℕ`. -/
theorem exists_augmentation_matched_witness_prod_zmod_pow {G₀ : Type*}
    [AddGroup G₀] [Fintype G₀] [DecidableEq G₀] {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp_odd : 3 ≤ p) {e₁ : ℕ}
    (v₁ : G₀ × ZMod p → ℤ)
    (hsum₁ : ∑ x : G₀ × ZMod p, v₁ x = (Fintype.card (G₀ × ZMod p) : ℤ))
    (hdet₁ : groupDet v₁ = (p : ℤ) ^ e₁) :
    ∀ m : ℕ, ∃ v : G₀ × ZMod (p ^ (m + 1)) → ℤ,
      (∑ x : G₀ × ZMod (p ^ (m + 1)), v x =
        (Fintype.card (G₀ × ZMod (p ^ (m + 1))) : ℤ)) ∧
      groupDet v = (p : ℤ) ^ higherRankTransferExponent p e₁ m := by
  intro m
  induction m with
  | zero =>
    let e0 := prodZModCongrAddEquiv G₀ (pow_one p)
    refine ⟨v₁ ∘ e0, ?_, ?_⟩
    · have heq : ∑ x : G₀ × ZMod (p ^ 1), (v₁ ∘ e0) x = ∑ y : G₀ × ZMod p, v₁ y :=
        Fintype.sum_equiv e0.toEquiv (fun x => v₁ (e0 x)) v₁ (fun _ => rfl)
      rw [heq, hsum₁, Fintype.card_congr e0.toEquiv]
    · rw [(show groupDet (v₁ ∘ e0) = groupDet v₁ from det_circulant_comp_addEquiv e0 v₁), (show higherRankTransferExponent p e₁ 0 = e₁ from augmentationTransferExponent_zero p e₁), hdet₁]
  | succ m ih =>
    rcases ih with ⟨vm, hsum_m, hdet_m⟩
    refine ⟨cyclicPowerStepVec p (m + 1) vm 1,
      sum_cyclicPowerStepVec_one p (m + 1) hp_odd vm hsum_m, ?_⟩
    rw [groupDet_cyclicPowerStepVec_eq hp hp_odd (m + 1) vm hsum_m 1, hdet_m, one_mul,
      ← pow_mul, mul_comm (higherRankTransferExponent p e₁ m) p, ← pow_add, add_comm 2,
      ← (show higherRankTransferExponent p e₁ (m + 1) = p * higherRankTransferExponent p e₁ m + 2 from
        augmentationTransferExponent_succ (by omega) e₁ m)]

/-- **Universal Full-Tail Realization for `G₀ × ZMod (p^s)` (`s ≥ 2`) from a `G₀ × ZMod p`
Augmentation-Matched Witness**:
Whenever `v₁ : G₀ × ZMod p → ℤ` satisfies `∑ v₁ = |G₀ × ZMod p|` and `groupDet v₁ = p^{e₁}` for an
odd prime `p`, every `s ≥ 2` and every `k : ℤ` satisfies
`p^{p^{s - 1} * e₁ + 2 * ((p^{s - 1} - 1) / (p - 1))} * k ∈ S(G₀ × ZMod (p^s))`. -/
theorem full_tail_prod_zmod_pow_of_witness {G₀ : Type*}
    [AddGroup G₀] [Fintype G₀] [DecidableEq G₀] {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp_odd : 3 ≤ p) {e₁ : ℕ}
    (v₁ : G₀ × ZMod p → ℤ)
    (hsum₁ : ∑ x : G₀ × ZMod p, v₁ x = (Fintype.card (G₀ × ZMod p) : ℤ))
    (hdet₁ : groupDet v₁ = (p : ℤ) ^ e₁)
    {s : ℕ} (hs : 2 ≤ s) (k : ℤ) :
    ((p : ℤ) ^ higherRankTransferExponent p e₁ (s - 1) * k) ∈
      groupDetSet (G₀ × ZMod (p ^ s)) := by
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 2 := ⟨s - 2, by omega⟩
  obtain ⟨vm, hsum_m, hdet_m⟩ :=
    exists_augmentation_matched_witness_prod_zmod_pow hp hp_odd v₁ hsum₁ hdet₁ m
  refine ⟨cyclicPowerStepVec p (m + 1) vm k, ?_⟩
  have hsub : m + 2 - 1 = m + 1 := by omega
  rw [hsub, groupDet_cyclicPowerStepVec_eq hp hp_odd (m + 1) vm hsum_m k, hdet_m,
    ← pow_mul, mul_comm (higherRankTransferExponent p e₁ m) p]
  calc
    k * (p : ℤ) ^ 2 * (p : ℤ) ^ (p * higherRankTransferExponent p e₁ m)
      = ((p : ℤ) ^ (p * higherRankTransferExponent p e₁ m) * (p : ℤ) ^ 2) * k := by ring
    _ = (p : ℤ) ^ higherRankTransferExponent p e₁ (m + 1) * k := by
        rw [← pow_add, ← (show higherRankTransferExponent p e₁ (m + 1) = p * higherRankTransferExponent p e₁ m + 2 from
        augmentationTransferExponent_succ (by omega) e₁ m)]

end TruthMines.MixedAbelianGroupDeterminants
