module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import TruthMines.Results.ShannonCapacityComputability.FourChromaticAuxiliaryFactor

/-!
# Odd-Rank Polynomial-Shift Ordered Fitting on the Grötzsch Graph `μ(C_5)`

Acín, Duan, Roberson, Sainz, & Winter (*Discrete Applied Mathematics* **216**, 2017, 489–501, §6;
`arXiv:1505.01265`) ask whether the auxiliary-channel Shannon-capacity factor
`Λ(G) := sup_{H ≠ ∅} Θ(G ⊠ H) / Θ(H)` can ever be strictly smaller than the fractional
independence number `α_f(G)` (see also Lavi & Sason 2026, `arXiv:2509.24600`, §8 Question 4, and
Chen, Chen, Liang, Mao, & Zuoning, `arXiv:2612.24294v1`, §§25–27, Theorem 27.2).

In `arXiv:2612.24294v1` (Lemma 26.2 & Theorem 26.1), Chen et al. establish `Λ(G) = α_f(G)` for the
circular-graph families `G_near` and `G_far` (where pulling back the dimension-`2` `G_far`
certificate reaches only graphs of circular chromatic number `χ_c < 3`, while higher-dimension
`G_near` certificates certify `|V| / r` with `r ≥ 3`). In `FourChromaticAuxiliaryFactor.lean`,
uniform two-block monochromatic cross-split certificates (`MonoCrossSplitCert` of even dimension
`2(m + 1)` on `G ∘ K_m`) resolved cycle Mycielskians `μ(C_m)` for `m ≥ 6`, while leaving the
`11`-vertex Grötzsch graph `μ(C_5)` (Mycielski 1955; the smallest triangle-free `4`-chromatic
graph, where `m - 1 = 4 ∈ {0, 2, 4}` breaks monochromatic cross-splitting) open. Heuristically,
symmetric complementary fractional Haemers representations (`TruthMines.MycielskiHaemers.Rep`,
conjectured by Csonka, `arXiv:2507.09811`, p. 6, to satisfy `t + 1 / t` and proved in full
generality in `TruthMines/MycielskiHaemers/Formula.lean`) satisfy `t + 1 / t > 2` whenever `t > 1`
(equality holds at `t = 1` on nonempty edgeless graphs, whereas on `C_5`, `α(C_5) = 2` forces
`t ≥ 2 > 1`), motivating an asymmetric odd-rank blowup construction.

This module constructs an explicit **odd-rank (`2m + 1`) `8`-block polynomial-shift `OrderedFit`**
over `ℚ` on the lexicographic clique blowups `μ(C_5) ∘ K_m` (`lexProd (mycielskian (cycleGraph 5)) m`)
for every `m ≥ 1` and proves exact auxiliary-factor multiplicativity on the Grötzsch graph:

1. **`grotzsch_lexProd_orderedFit`**:
   Working in `ℚ^m ⊕ ℚ^{m+1}` (dimension `2m + 1`) with inclusion `B(P) = P`, shift `C(P) = t P`,
   and shifted-monomial Pascal biorthogonality on `(1 - t)^k` (`(B - C)((1 - t)^k) = (1 - t)^{k+1}`,
   `grotzschBC_u_eq_g_succ`, `sum_grotzschGDual_mul_grotzschG`), orders the `11m` vertices of
   `μ(C_5) ∘ K_m` top-to-bottom (`rankTop = 0 .. 11m - 1`, `score = 11m - rankTop`) into `8` blocks:
   `Y_0`, `z`, `Y_4`, alternating `(Y_1, X_0)`, alternating `(Y_3, X_4)`, alternating `(X_2, X_3)`,
   `X_1`, and `Y_2`, yielding an `OrderedFit` of dimension `2m + 1` and score bound `11m + 1`.
2. **`grotzsch_auxiliaryFactor_eq` & `grotzsch_auxiliaryFactor_eq_fractionalIndependenceNumber`**:
   Passing to the `m → ∞` limit via `auxiliaryFactor_ge_half_of_lexProd_orderedFit_offset`
   (`11m / (2m + 1) → 11 / 2`) and pairing with `mycielskianCycleWeights_isFractionalPerfectMatching`
   proves `Λ(μ(C_5)) = 11 / 2 = α_f(μ(C_5))`.
3. **`auxiliaryFactor_ge_half_card_of_hom_grotzsch` &
   `auxiliaryFactor_eq_fractionalIndependenceNumber_of_hom_grotzsch_fractionalPerfectMatching`**:
   Pulling back `grotzsch_lexProd_orderedFit` along `OrderedFit.pullback (lexProdHom φ m)` proves
   `|V(H)| / 2 ≤ Λ(H)` for every finite graph `H` admitting a homomorphism `φ : H →g μ(C_5)` (and
   `Λ(H) = |V(H)| / 2 = α_f(H)` whenever `H` is triangle-free and admits a symmetric fractional
   perfect matching).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.ShannonCapacityComputability

open SimpleGraph BigOperators
open TruthMines.Core.Combinatorics

section GrotzschPolynomialShift

/-- Reindex the ambient coordinate type of an `OrderedFit` along an equivalence `ι ≃ Fin r`. -/
def OrderedFit.ofEquiv {V ι F : Type*} [Fintype ι] [Field F]
    {G : SimpleGraph V} {r B : ℕ} (e : ι ≃ Fin r)
    (U : V → ι → F) (V_vec : V → ι → F) (score : V → Fin (B + 1))
    (hdiag : ∀ x, ∑ i : ι, U x i * V_vec x i ≠ 0)
    (hadj : ∀ x y, G.Adj x y → (score y).1 ≤ (score x).1 → ∑ i : ι, U x i * V_vec y i = 0) :
    OrderedFit G F r B where
  U x j := U x (e.symm j)
  V_vec x j := V_vec x (e.symm j)
  score := score
  diag x := by
    have hsum : (∑ j : Fin r, U x (e.symm j) * V_vec x (e.symm j)) =
        ∑ i : ι, U x i * V_vec x i :=
      Equiv.sum_comp e.symm (fun i => U x i * V_vec x i)
    dsimp [dotProd]
    rw [hsum]
    exact hdiag x
  adj_zero x y hxy hsc := by
    have hsum : (∑ j : Fin r, U x (e.symm j) * V_vec y (e.symm j)) =
        ∑ i : ι, U x i * V_vec y i :=
      Equiv.sum_comp e.symm (fun i => U x i * V_vec y i)
    dsimp [dotProd]
    rw [hsum]
    exact hadj x y hxy hsc

abbrev GrotzschVert := Fin 5 ⊕ Fin 5 ⊕ Unit

/-- Inclusion operator `B : ℚ^m → ℚ^{m+1}` (`t^i ↦ t^i`). -/
def grotzschB {m : ℕ} (w : Fin m → ℚ) : Fin (m + 1) → ℚ :=
  fun j => if h : j.1 < m then w ⟨j.1, h⟩ else 0

/-- Adjoint `B^T : ℚ^{m+1} → ℚ^m`. -/
def grotzschBT {m : ℕ} (η : Fin (m + 1) → ℚ) : Fin m → ℚ :=
  fun i => η ⟨i.1, Nat.lt_succ_of_lt i.2⟩

/-- Shift operator `C : ℚ^m → ℚ^{m+1}` (`t^i ↦ t^{i+1}`). -/
def grotzschC {m : ℕ} (w : Fin m → ℚ) : Fin (m + 1) → ℚ :=
  fun j => if h : j.1 = 0 then 0 else w ⟨j.1 - 1, by omega⟩

/-- Adjoint `C^T : ℚ^{m+1} → ℚ^m`. -/
def grotzschCT {m : ℕ} (η : Fin (m + 1) → ℚ) : Fin m → ℚ :=
  fun i => η ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩

lemma sum_grotzschBT_mul {m : ℕ} (η : Fin (m + 1) → ℚ) (w : Fin m → ℚ) :
    (∑ i : Fin m, grotzschBT η i * w i) = ∑ j : Fin (m + 1), η j * grotzschB w j := by
  rw [Fin.sum_univ_castSucc]
  simp only [grotzschB, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta,
    Fin.val_last, lt_self_iff_false, mul_zero, add_zero]
  rfl

lemma sum_grotzschCT_mul {m : ℕ} (η : Fin (m + 1) → ℚ) (w : Fin m → ℚ) :
    (∑ i : Fin m, grotzschCT η i * w i) = ∑ j : Fin (m + 1), η j * grotzschC w j := by
  rw [Fin.sum_univ_succ]
  simp only [grotzschC, Fin.val_zero, ↓reduceDIte, mul_zero, zero_add,
    Fin.val_succ, Nat.succ_ne_zero, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : (⟨i.1, by omega⟩ : Fin m) = i := Fin.ext rfl
  rw [hi]
  rfl

/-- Subspace annihilator helper `⟨(0, η), (w, 0)⟩ = 0` (`E_1^\perp ⊥ E_1`). -/
lemma sum_elim_zero_left_zero_right {m : ℕ} (η : Fin (m + 1) → ℚ) (w : Fin m → ℚ) :
    (∑ p : Fin m ⊕ Fin (m + 1),
      (Sum.elim (0 : Fin m → ℚ) η) p * (Sum.elim w (0 : Fin (m + 1) → ℚ)) p) = 0 := by
  simp [Fintype.sum_sum_type]

/-- Subspace annihilator helper `⟨(ξ, 0), (0, y)⟩ = 0` (`K_z^\perp ⊥ K_z`). -/
lemma sum_elim_zero_right_zero_left {m : ℕ} (ξ : Fin m → ℚ) (y : Fin (m + 1) → ℚ) :
    (∑ p : Fin m ⊕ Fin (m + 1),
      (Sum.elim ξ (0 : Fin (m + 1) → ℚ)) p * (Sum.elim (0 : Fin m → ℚ) y) p) = 0 := by
  simp [Fintype.sum_sum_type]

/-- Subspace annihilator helper `⟨(-B^T η, η), (w, B w)⟩ = 0` (`K_{Y_4}^\perp ⊥ K_{Y_4}`). -/
lemma sum_elim_neg_BT_B {m : ℕ} (η : Fin (m + 1) → ℚ) (w : Fin m → ℚ) :
    (∑ p : Fin m ⊕ Fin (m + 1),
      (Sum.elim (- grotzschBT η) η) p * (Sum.elim w (grotzschB w)) p) = 0 := by
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, neg_mul,
    Finset.sum_neg_distrib]
  rw [sum_grotzschBT_mul]
  ring

/-- Subspace annihilator helper `⟨(-C^T η, η), (w, C w)⟩ = 0` (`A_{X_2}^\perp ⊥ A_{X_2}`). -/
lemma sum_elim_neg_CT_C {m : ℕ} (η : Fin (m + 1) → ℚ) (w : Fin m → ℚ) :
    (∑ p : Fin m ⊕ Fin (m + 1),
      (Sum.elim (- grotzschCT η) η) p * (Sum.elim w (grotzschC w)) p) = 0 := by
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, neg_mul,
    Finset.sum_neg_distrib]
  rw [sum_grotzschCT_mul]
  ring

/-- Standard-basis dot-product helper on `Fin d → ℚ`. -/
lemma sum_single_mul_apply {d : ℕ} (i : Fin d) (v : Fin d → ℚ) :
    (∑ x : Fin d, (Pi.single i (1 : ℚ) : Fin d → ℚ) x * v x) = v i := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro x _ hxi; simp [Pi.single_eq_of_ne hxi]
  · simp

lemma sum_apply_mul_single {d : ℕ} (u : Fin d → ℚ) (i : Fin d) :
    (∑ x : Fin d, u x * (Pi.single i (1 : ℚ) : Fin d → ℚ) x) = u i := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro x _ hxi; simp [Pi.single_eq_of_ne hxi]
  · simp

/-- Shifted-monomial coefficients `g_k(j) = (-1)^j C(k, j)` of `(1 - t)^k` in `ℚ^{m+1}`. -/
def grotzschG (m k : ℕ) : Fin (m + 1) → ℚ :=
  fun j => (-1 : ℚ) ^ j.1 * (Nat.choose k j.1 : ℚ)

/-- Truncated shifted-monomial coefficients `u_k(i) = (-1)^i C(k, i)` in `ℚ^m` (`k < m`). -/
def grotzschU (m : ℕ) (k : Fin m) : Fin m → ℚ :=
  fun i => (-1 : ℚ) ^ i.1 * (Nat.choose k.1 i.1 : ℚ)

/-- Dual Taylor-functional coefficients `g_k^*(j) = (-1)^k C(j, k)` in `ℚ^{m+1}`. -/
def grotzschGDual (m k : ℕ) : Fin (m + 1) → ℚ :=
  fun j => (-1 : ℚ) ^ k * (Nat.choose j.1 k : ℚ)

lemma grotzschB_u_eq_g {m : ℕ} (k : Fin m) :
    grotzschB (grotzschU m k) = grotzschG m k.1 := by
  ext j
  simp only [grotzschB, grotzschU, grotzschG]
  by_cases hj : j.1 < m
  · simp [hj]
  · have hch : Nat.choose k.1 j.1 = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [hj, hch]

lemma grotzschBC_u_eq_g_succ {m : ℕ} (k : Fin m) (j : Fin (m + 1)) :
    grotzschB (grotzschU m k) j - grotzschC (grotzschU m k) j = grotzschG m (k.1 + 1) j := by
  rw [congrFun (grotzschB_u_eq_g k) j]
  by_cases hj0 : j.1 = 0
  · simp [grotzschC, grotzschG, hj0]
  · obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    have him : i < m := by omega
    have hcz : grotzschC (grotzschU m k) j = (-1 : ℚ) ^ i * (Nat.choose k.1 i : ℚ) := by
      simp only [grotzschC, hj0, ↓reduceDIte, grotzschU]
      have hval : j.1 - 1 = i := by omega
      simp [hval]
    rw [hcz]
    simp only [grotzschG, hi]
    have hpasc : (Nat.choose (k.1 + 1) (i + 1) : ℚ) =
        (Nat.choose k.1 i : ℚ) + (Nat.choose k.1 (i + 1) : ℚ) := by
      exact_mod_cast Nat.choose_succ_succ k.1 i
    have hi1 : i.succ = i + 1 := rfl
    rw [hi1, hpasc, pow_succ (-1 : ℚ) i]
    ring

/-- Upper-triangular biorthogonality `⟨g_k^*, g_{k'}⟩ = δ_{k, k'}` for `k ≤ k' ≤ m`. -/
lemma sum_grotzschGDual_mul_grotzschG {m k k' : ℕ} (hkk' : k ≤ k') (hk'm : k' ≤ m) :
    (∑ j : Fin (m + 1), grotzschGDual m k j * grotzschG m k' j) = if k = k' then 1 else 0 := by
  have hfin_range : (∑ j : Fin (m + 1), grotzschGDual m k j * grotzschG m k' j) =
      ∑ j ∈ Finset.range (m + 1),
        (-1 : ℚ) ^ k * (Nat.choose j k : ℚ) * ((-1 : ℚ) ^ j * (Nat.choose k' j : ℚ)) :=
    Fin.sum_univ_eq_sum_range
      (fun j => (-1 : ℚ) ^ k * (Nat.choose j k : ℚ) * ((-1 : ℚ) ^ j * (Nat.choose k' j : ℚ)))
      (m + 1)
  rw [hfin_range]
  have hsub_range :
      ∑ j ∈ Finset.range (m + 1),
        (-1 : ℚ) ^ k * (Nat.choose j k : ℚ) * ((-1 : ℚ) ^ j * (Nat.choose k' j : ℚ)) =
      ∑ j ∈ Finset.range (k' + 1),
        (-1 : ℚ) ^ k * (Nat.choose j k : ℚ) * ((-1 : ℚ) ^ j * (Nat.choose k' j : ℚ)) := by
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
    intro j _ hj_not
    have hgt : k' < j := by simp only [Finset.mem_range, not_lt] at hj_not; omega
    simp [Nat.choose_eq_zero_of_lt hgt]
  rw [hsub_range]
  by_cases heq : k = k'
  · subst heq
    rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), Finset.sum_eq_single k]
    · have hpow : (-1 : ℚ) ^ k * (-1 : ℚ) ^ k = 1 := by
        rw [← mul_pow]; norm_num
      simp only [Nat.choose_self, Nat.cast_one, mul_one]
      exact hpow
    · intro j hj hjk
      have hj_le : j ≤ k := by simp only [Finset.mem_range] at hj; omega
      have hlt : j < k := lt_of_le_of_ne hj_le hjk
      simp [Nat.choose_eq_zero_of_lt hlt]
    · intro hk_not
      exfalso
      exact hk_not (Finset.mem_range.mpr (Nat.lt_succ_self k))
  · rw [ite_eq_right_iff.mpr (fun h => absurd h heq)]
    have hlt : k < k' := lt_of_le_of_ne hkk' heq
    set d := k' - k
    have hd_pos : 0 < d := by omega
    have hk'_eq : k' = k + d := by omega
    rw [hk'_eq]
    have hsplit : k + d + 1 = k + (d + 1) := by omega
    rw [hsplit, Finset.sum_range_add]
    have hleft_zero : ∑ j ∈ Finset.range k,
        (-1 : ℚ) ^ k * (Nat.choose j k : ℚ) * ((-1 : ℚ) ^ j * (Nat.choose (k + d) j : ℚ)) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hj)]
    rw [hleft_zero, zero_add]
    have hterm_eq : ∀ r ∈ Finset.range (d + 1),
        (-1 : ℚ) ^ k * (Nat.choose (k + r) k : ℚ) *
          ((-1 : ℚ) ^ (k + r) * (Nat.choose (k + d) (k + r) : ℚ)) =
        (Nat.choose (k + d) k : ℚ) * ((-1 : ℚ) ^ r * (Nat.choose d r : ℚ)) := by
      intro r _
      have hmul_nat : Nat.choose (k + d) (k + r) * Nat.choose (k + r) k =
          Nat.choose (k + d) k * Nat.choose d r := by
        have h := Nat.choose_mul (n := k + d) (k := k + r) (s := k) (by omega)
        have hsub : k + d - k = d := by omega
        have hsub2 : k + r - k = r := by omega
        rw [hsub, hsub2] at h
        exact h
      have hmul_q : (Nat.choose (k + d) (k + r) : ℚ) * (Nat.choose (k + r) k : ℚ) =
          (Nat.choose (k + d) k : ℚ) * (Nat.choose d r : ℚ) := by
        exact_mod_cast hmul_nat
      have hpow : (-1 : ℚ) ^ k * (-1 : ℚ) ^ (k + r) = (-1 : ℚ) ^ r := by
        rw [pow_add (-1 : ℚ) k r, ← mul_assoc]
        have hkk : (-1 : ℚ) ^ k * (-1 : ℚ) ^ k = 1 := by rw [← mul_pow]; norm_num
        rw [hkk, one_mul]
      calc
        (-1 : ℚ) ^ k * (Nat.choose (k + r) k : ℚ) *
            ((-1 : ℚ) ^ (k + r) * (Nat.choose (k + d) (k + r) : ℚ))
            = ((-1 : ℚ) ^ k * (-1 : ℚ) ^ (k + r)) *
                ((Nat.choose (k + d) (k + r) : ℚ) * (Nat.choose (k + r) k : ℚ)) := by ring
        _ = (-1 : ℚ) ^ r * ((Nat.choose (k + d) k : ℚ) * (Nat.choose d r : ℚ)) := by
            rw [hpow, hmul_q]
        _ = (Nat.choose (k + d) k : ℚ) * ((-1 : ℚ) ^ r * (Nat.choose d r : ℚ)) := by ring
    rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum]
    have halt_int : (∑ r ∈ Finset.range (d + 1), (-1 : ℤ) ^ r * (Nat.choose d r : ℤ)) = 0 := by
      rw [Int.alternating_sum_range_choose]
      simp [hd_pos.ne']
    have halt_q : (∑ r ∈ Finset.range (d + 1), (-1 : ℚ) ^ r * (Nat.choose d r : ℚ)) = 0 := by
      exact_mod_cast halt_int
    rw [halt_q, mul_zero]

/-- Top-to-bottom total ordering rank (`0 ≤ rankTop < 11m`) across the `8` blocks of `μ(C_5) ∘ K_m`:
1. `Y_0` (`0 .. m - 1`)
2. `z` (`m .. 2m - 1`)
3. `Y_4` (`2m .. 3m - 1`)
4. `(Y_1, X_0)` alternating (`3m .. 5m - 1`)
5. `(Y_3, X_4)` alternating (`5m .. 7m - 1`)
6. `(X_2, X_3)` alternating (`7m .. 9m - 1`)
7. `X_1` (`9m .. 10m - 1`)
8. `Y_2` (`10m .. 11m - 1`). -/
def grotzschRankTop (m : ℕ) : GrotzschVert × Fin m → ℕ
  | (Sum.inr (Sum.inl 0), k) => k.1
  | (Sum.inr (Sum.inr ()), k) => m + k.1
  | (Sum.inr (Sum.inl 4), k) => 2 * m + k.1
  | (Sum.inr (Sum.inl 1), k) => 3 * m + 2 * k.1
  | (Sum.inl 0, k) => 3 * m + 2 * k.1 + 1
  | (Sum.inr (Sum.inl 3), k) => 5 * m + 2 * k.1
  | (Sum.inl 4, k) => 5 * m + 2 * k.1 + 1
  | (Sum.inl 2, k) => 7 * m + 2 * k.1
  | (Sum.inl 3, k) => 7 * m + 2 * k.1 + 1
  | (Sum.inl 1, k) => 9 * m + k.1
  | (Sum.inr (Sum.inl 2), k) => 10 * m + k.1

lemma grotzschRankTop_lt {m : ℕ} (p : GrotzschVert × Fin m) :
    grotzschRankTop m p < 11 * m := by
  rcases p with ⟨v, k⟩
  have hk := k.2
  rcases v with i | (j | ⟨⟩)
  · fin_cases i <;> dsimp [grotzschRankTop] <;> omega
  · fin_cases j <;> dsimp [grotzschRankTop] <;> omega
  · dsimp [grotzschRankTop]; omega

lemma grotzschRankTop_injective (m : ℕ) : Function.Injective (grotzschRankTop m) := by
  rintro ⟨v₁, k₁⟩ ⟨v₂, k₂⟩ heq
  have hk₁ := k₁.2
  have hk₂ := k₂.2
  rcases v₁ with i₁ | (j₁ | ⟨⟩) <;> rcases v₂ with i₂ | (j₂ | ⟨⟩)
  · fin_cases i₁ <;> fin_cases i₂ <;> dsimp [grotzschRankTop] at heq <;>
      first | omega | exact Prod.ext rfl (Fin.ext (by dsimp; omega))
  · fin_cases i₁ <;> fin_cases j₂ <;> dsimp [grotzschRankTop] at heq <;> omega
  · fin_cases i₁ <;> dsimp [grotzschRankTop] at heq <;> omega
  · fin_cases j₁ <;> fin_cases i₂ <;> dsimp [grotzschRankTop] at heq <;> omega
  · fin_cases j₁ <;> fin_cases j₂ <;> dsimp [grotzschRankTop] at heq <;>
      first | omega | exact Prod.ext rfl (Fin.ext (by dsimp; omega))
  · fin_cases j₁ <;> dsimp [grotzschRankTop] at heq <;> omega
  · fin_cases i₂ <;> dsimp [grotzschRankTop] at heq <;> omega
  · fin_cases j₂ <;> dsimp [grotzschRankTop] at heq <;> omega
  · dsimp [grotzschRankTop] at heq; exact Prod.ext rfl (Fin.ext (by dsimp; omega))

/-- Score function `11m - rankTop` in `Fin (11m + 1)`. -/
def grotzschScore (m : ℕ) (p : GrotzschVert × Fin m) : Fin (11 * m + 1) :=
  ⟨11 * m - grotzschRankTop m p, by
    have := grotzschRankTop_lt p
    omega⟩

lemma grotzschRankTop_lt_of_ne_score_le {m : ℕ} {p q : GrotzschVert × Fin m}
    (hne : p ≠ q) (hsc : (grotzschScore m q).1 ≤ (grotzschScore m p).1) :
    grotzschRankTop m p < grotzschRankTop m q := by
  have hp := grotzschRankTop_lt p
  have hq := grotzschRankTop_lt q
  have hne_rk : grotzschRankTop m p ≠ grotzschRankTop m q :=
    fun h => hne (grotzschRankTop_injective m h)
  dsimp [grotzschScore] at hsc
  omega

/-- Column vectors `V_vec` in `ℚ^m ⊕ ℚ^{m+1}` for the `8`-block polynomial-shift certificate. -/
def grotzschV (m : ℕ) : GrotzschVert × Fin m → (Fin m ⊕ Fin (m + 1)) → ℚ
  | (Sum.inr (Sum.inl 0), k) => Sum.elim 0 (Pi.single ⟨k.1, Nat.lt_succ_of_lt k.2⟩ 1)
  | (Sum.inr (Sum.inr ()), k) => Sum.elim (Pi.single k 1) 0
  | (Sum.inr (Sum.inl 4), k) => Sum.elim 0 (Pi.single ⟨k.1, Nat.lt_succ_of_lt k.2⟩ 1)
  | (Sum.inr (Sum.inl 1), k) => Sum.elim 0 (grotzschG m k.1)
  | (Sum.inl 0, k) => Sum.elim (grotzschU m k) (grotzschB (grotzschU m k))
  | (Sum.inr (Sum.inl 3), k) => Sum.elim 0 (Pi.single ⟨k.1, Nat.lt_succ_of_lt k.2⟩ 1)
  | (Sum.inl 4, k) => Sum.elim (Pi.single k 1) 0
  | (Sum.inl 2, k) =>
      let rev : Fin m := ⟨m - 1 - k.1, by have := k.2; omega⟩
      Sum.elim (Pi.single rev 1) (grotzschC (Pi.single rev 1))
  | (Sum.inl 3, k) =>
      let rev : Fin m := ⟨m - 1 - k.1, by have := k.2; omega⟩
      Sum.elim (Pi.single rev 1) (grotzschB (Pi.single rev 1))
  | (Sum.inl 1, k) => Sum.elim (Pi.single k 1) 0
  | (Sum.inr (Sum.inl 2), k) => Sum.elim 0 (Pi.single ⟨k.1, Nat.lt_succ_of_lt k.2⟩ 1)

/-- Dual row functionals `U` in `ℚ^m ⊕ ℚ^{m+1}` for the `8`-block polynomial-shift certificate. -/
def grotzschDual (m : ℕ) : GrotzschVert × Fin m → (Fin m ⊕ Fin (m + 1)) → ℚ
  | (Sum.inr (Sum.inl 0), k) => Sum.elim 0 (Pi.single ⟨k.1, Nat.lt_succ_of_lt k.2⟩ 1)
  | (Sum.inr (Sum.inr ()), k) => Sum.elim (Pi.single k 1) 0
  | (Sum.inr (Sum.inl 4), k) =>
      let fk : Fin (m + 1) → ℚ := Pi.single ⟨k.1, Nat.lt_succ_of_lt k.2⟩ 1
      Sum.elim (- grotzschBT fk) fk
  | (Sum.inr (Sum.inl 1), k) =>
      Sum.elim (- grotzschCT (grotzschGDual m k.1)) (grotzschGDual m k.1)
  | (Sum.inl 0, k) => Sum.elim 0 (grotzschGDual m k.1)
  | (Sum.inr (Sum.inl 3), k) =>
      let fk : Fin (m + 1) → ℚ := Pi.single ⟨k.1, Nat.lt_succ_of_lt k.2⟩ 1
      Sum.elim (- grotzschCT fk) fk
  | (Sum.inl 4, k) =>
      let fk : Fin (m + 1) → ℚ := Pi.single ⟨k.1, Nat.lt_succ_of_lt k.2⟩ 1
      Sum.elim (- grotzschBT fk) fk
  | (Sum.inl 2, k) =>
      let sh : Fin (m + 1) := ⟨m - k.1, by have := k.2; omega⟩
      Sum.elim 0 (Pi.single sh 1)
  | (Sum.inl 3, k) =>
      let rev : Fin m := ⟨m - 1 - k.1, by have := k.2; omega⟩
      Sum.elim (Pi.single rev 1) 0
  | (Sum.inl 1, k) => Sum.elim (Pi.single k 1) 0
  | (Sum.inr (Sum.inl 2), k) => Sum.elim 0 (Pi.single ⟨k.1, Nat.lt_succ_of_lt k.2⟩ 1)


lemma grotzsch_diag {m : ℕ} (p : GrotzschVert × Fin m) :
    (∑ idx : Fin m ⊕ Fin (m + 1), grotzschDual m p idx * grotzschV m p idx) ≠ 0 := by
  rcases p with ⟨v, k⟩
  have hk := k.2
  rcases v with i | (j | ⟨⟩)
  · fin_cases i
    · -- X_0
      simp only [grotzschDual, grotzschV, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, grotzschB_u_eq_g]
      rw [sum_grotzschGDual_mul_grotzschG le_rfl (le_of_lt hk)]
      norm_num
    · -- X_1
      simp only [grotzschDual, grotzschV, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, sum_single_mul_apply]
      norm_num
    · -- X_2
      simp only [grotzschDual, grotzschV, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, sum_single_mul_apply, grotzschC]
      have hne : m - k.1 ≠ 0 := by omega
      have hrev : (⟨m - k.1 - 1, by omega⟩ : Fin m) = ⟨m - 1 - k.1, by omega⟩ := by
        apply Fin.ext; dsimp; omega
      simp [hne, hrev]
    · -- X_3
      simp only [grotzschDual, grotzschV, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, sum_single_mul_apply]
      norm_num
    · -- X_4
      simp only [grotzschDual, grotzschV, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, Pi.neg_apply, neg_mul,
        Finset.sum_neg_distrib, sum_apply_mul_single, grotzschBT]
      norm_num
  · fin_cases j
    · -- Y_0
      simp only [grotzschDual, grotzschV, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, sum_single_mul_apply]
      norm_num
    · -- Y_1
      simp only [grotzschDual, grotzschV, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
      rw [sum_grotzschGDual_mul_grotzschG le_rfl (le_of_lt hk)]
      norm_num
    · -- Y_2
      simp only [grotzschDual, grotzschV, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, sum_single_mul_apply]
      norm_num
    · -- Y_3
      simp only [grotzschDual, grotzschV, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, sum_single_mul_apply]
      norm_num
    · -- Y_4
      simp only [grotzschDual, grotzschV, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, sum_single_mul_apply]
      norm_num
  · -- z
    simp only [grotzschDual, grotzschV, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, sum_single_mul_apply]
    norm_num

lemma grotzsch_same_vertex_zero {m : ℕ} (v : GrotzschVert) {k₁ k₂ : Fin m} (hlt : k₁.1 < k₂.1) :
    (∑ idx : Fin m ⊕ Fin (m + 1),
      grotzschDual m (v, k₁) idx * grotzschV m (v, k₂) idx) = 0 := by
  have hk₁ := k₁.2; have hk₂ := k₂.2
  have hne_fin : k₁ ≠ k₂ := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
  have hne_m1 : (⟨k₁.1, Nat.lt_succ_of_lt hk₁⟩ : Fin (m + 1)) ≠
      ⟨k₂.1, Nat.lt_succ_of_lt hk₂⟩ := fun h => by
    have := congrArg Fin.val h; dsimp at this; omega
  rcases v with i | (j | ⟨⟩)
  · fin_cases i
    · -- X_0
      simp only [grotzschDual, grotzschV, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, grotzschB_u_eq_g]
      rw [sum_grotzschGDual_mul_grotzschG (le_of_lt hlt) (le_of_lt hk₂)]
      exact ite_eq_right_iff.mpr (fun h => absurd h (ne_of_lt hlt))
    · -- X_1
      simp only [grotzschDual, grotzschV, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, sum_single_mul_apply]
      simp [hne_fin]
    · -- X_2
      simp only [grotzschDual, grotzschV, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, sum_single_mul_apply, grotzschC]
      have hne0 : m - k₁.1 ≠ 0 := by omega
      have hne_rev : (⟨m - k₁.1 - 1, by omega⟩ : Fin m) ≠ ⟨m - 1 - k₂.1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp [hne0, hne_rev]
    · -- X_3
      simp only [grotzschDual, grotzschV, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, sum_single_mul_apply]
      have hne_rev : (⟨m - 1 - k₁.1, by omega⟩ : Fin m) ≠ ⟨m - 1 - k₂.1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp [hne_rev]
    · -- X_4
      simp only [grotzschDual, grotzschV, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, Pi.neg_apply, neg_mul,
        Finset.sum_neg_distrib, sum_apply_mul_single, grotzschBT]
      simp [hne_m1.symm]
  · fin_cases j
    · -- Y_0
      simp only [grotzschDual, grotzschV, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, sum_single_mul_apply]
      simp [hne_m1]
    · -- Y_1
      simp only [grotzschDual, grotzschV, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
      rw [sum_grotzschGDual_mul_grotzschG (le_of_lt hlt) (le_of_lt hk₂)]
      exact ite_eq_right_iff.mpr (fun h => absurd h (ne_of_lt hlt))
    · -- Y_2
      simp only [grotzschDual, grotzschV, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, sum_single_mul_apply]
      simp [hne_m1]
    · -- Y_3
      simp only [grotzschDual, grotzschV, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, sum_single_mul_apply]
      simp [hne_m1]
    · -- Y_4
      simp only [grotzschDual, grotzschV, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, sum_single_mul_apply]
      simp [hne_m1]
  · -- z
    simp only [grotzschDual, grotzschV, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, sum_single_mul_apply]
    simp [hne_fin]

lemma grotzsch_block4_Y1_X0 {m : ℕ} {k j : Fin m} (hle : k.1 ≤ j.1) :
    (∑ idx : Fin m ⊕ Fin (m + 1),
      grotzschDual m (Sum.inr (Sum.inl 1), k) idx * grotzschV m (Sum.inl 0, j) idx) = 0 := by
  have hj := j.2
  simp only [grotzschDual, grotzschV, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  rw [sum_grotzschCT_mul]
  have hcomb : - ∑ p : Fin (m + 1), grotzschGDual m k.1 p * grotzschC (grotzschU m j) p +
      ∑ p : Fin (m + 1), grotzschGDual m k.1 p * grotzschB (grotzschU m j) p =
      ∑ p : Fin (m + 1),
        grotzschGDual m k.1 p * (grotzschB (grotzschU m j) p - grotzschC (grotzschU m j) p) := by
    rw [neg_add_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [hcomb]
  simp_rw [grotzschBC_u_eq_g_succ]
  rw [sum_grotzschGDual_mul_grotzschG (by omega : k.1 ≤ j.1 + 1) (by omega : j.1 + 1 ≤ m)]
  exact ite_eq_right_iff.mpr (fun h => absurd h (by omega))

lemma grotzsch_block4_X0_Y1 {m : ℕ} {j k : Fin m} (hlt : j.1 < k.1) :
    (∑ idx : Fin m ⊕ Fin (m + 1),
      grotzschDual m (Sum.inl 0, j) idx * grotzschV m (Sum.inr (Sum.inl 1), k) idx) = 0 := by
  have hk := k.2
  simp only [grotzschDual, grotzschV, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
  rw [sum_grotzschGDual_mul_grotzschG (le_of_lt hlt) (le_of_lt hk)]
  exact ite_eq_right_iff.mpr (fun h => absurd h (ne_of_lt hlt))

lemma grotzsch_block5_Y3_X4 {m : ℕ} {k j : Fin m} (hle : k.1 ≤ j.1) :
    (∑ idx : Fin m ⊕ Fin (m + 1),
      grotzschDual m (Sum.inr (Sum.inl 3), k) idx * grotzschV m (Sum.inl 4, j) idx) = 0 := by
  have hk := k.2; have hj := j.2
  simp only [grotzschDual, grotzschV, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, Pi.neg_apply, neg_mul,
    Finset.sum_neg_distrib, sum_apply_mul_single, grotzschCT]
  have hne : (⟨j.1 + 1, Nat.succ_lt_succ hj⟩ : Fin (m + 1)) ≠
      ⟨k.1, Nat.lt_succ_of_lt hk⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  simp [hne]

lemma grotzsch_block5_X4_Y3 {m : ℕ} {j k : Fin m} (hlt : j.1 < k.1) :
    (∑ idx : Fin m ⊕ Fin (m + 1),
      grotzschDual m (Sum.inl 4, j) idx * grotzschV m (Sum.inr (Sum.inl 3), k) idx) = 0 := by
  have hj := j.2; have hk := k.2
  simp only [grotzschDual, grotzschV, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, sum_single_mul_apply]
  have hne : (⟨k.1, Nat.lt_succ_of_lt hk⟩ : Fin (m + 1)) ≠
      ⟨j.1, Nat.lt_succ_of_lt hj⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  simp [hne]

lemma grotzsch_block6_X2_X3 {m : ℕ} {j₁ j₂ : Fin m} (hle : j₁.1 ≤ j₂.1) :
    (∑ idx : Fin m ⊕ Fin (m + 1),
      grotzschDual m (Sum.inl 2, j₁) idx * grotzschV m (Sum.inl 3, j₂) idx) = 0 := by
  have hj₁ := j₁.2; have hj₂ := j₂.2
  simp only [grotzschDual, grotzschV, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, sum_single_mul_apply, grotzschB]
  by_cases hlt_m : m - j₁.1 < m
  · simp only [hlt_m, ↓reduceDIte]
    have hne : (⟨m - j₁.1, hlt_m⟩ : Fin m) ≠ ⟨m - 1 - j₂.1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    simp [hne]
  · simp [hlt_m]

lemma grotzsch_block6_X3_X2 {m : ℕ} {j₁ j₂ : Fin m} (hlt : j₁.1 < j₂.1) :
    (∑ idx : Fin m ⊕ Fin (m + 1),
      grotzschDual m (Sum.inl 3, j₁) idx * grotzschV m (Sum.inl 2, j₂) idx) = 0 := by
  have hj₁ := j₁.2; have hj₂ := j₂.2
  simp only [grotzschDual, grotzschV, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, sum_single_mul_apply]
  have hne : (⟨m - 1 - j₁.1, by omega⟩ : Fin m) ≠ ⟨m - 1 - j₂.1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  simp [hne]

lemma grotzsch_adj_zero {m : ℕ} (p q : GrotzschVert × Fin m)
    (hadj : (lexProd (mycielskian (SimpleGraph.cycleGraph 5)) m).Adj p q)
    (hsc : (grotzschScore m q).1 ≤ (grotzschScore m p).1) :
    (∑ idx : Fin m ⊕ Fin (m + 1), grotzschDual m p idx * grotzschV m q idx) = 0 := by
  have hne : p ≠ q := (lexProd (mycielskian (SimpleGraph.cycleGraph 5)) m).ne_of_adj hadj
  have hrk : grotzschRankTop m p < grotzschRankTop m q :=
    grotzschRankTop_lt_of_ne_score_le hne hsc
  rcases p with ⟨v₁, k₁⟩
  rcases q with ⟨v₂, k₂⟩
  have hk₁ := k₁.2; have hk₂ := k₂.2
  rcases hadj with hadjM | ⟨hveq, _⟩
  · dsimp only at hadjM
    rcases v₁ with i₁ | (j₁ | ⟨⟩) <;> rcases v₂ with i₂ | (j₂ | ⟨⟩)
    · -- X - X
      change (SimpleGraph.cycleGraph 5).Adj i₁ i₂ at hadjM
      fin_cases i₁ <;> fin_cases i₂ <;>
        (try exact absurd hadjM (by rw [SimpleGraph.cycleGraph_adj]; decide)) <;>
        dsimp [grotzschRankTop] at hrk <;>
        (try omega)
      · exact sum_elim_zero_left_zero_right _ _
      · exact sum_elim_zero_left_zero_right _ _
      · exact sum_elim_zero_left_zero_right _ _
      · exact grotzsch_block6_X2_X3 (by omega)
      · exact grotzsch_block6_X3_X2 (by omega)
      · exact sum_elim_neg_BT_B _ _
    · -- X - Y
      change (SimpleGraph.cycleGraph 5).Adj i₁ j₂ at hadjM
      fin_cases i₁ <;> fin_cases j₂ <;>
        (try exact absurd hadjM (by rw [SimpleGraph.cycleGraph_adj]; decide)) <;>
        dsimp [grotzschRankTop] at hrk <;>
        (try omega)
      · exact grotzsch_block4_X0_Y1 (by omega)
      · exact sum_elim_zero_right_zero_left _ _
      · exact sum_elim_zero_right_zero_left _ _
      · exact grotzsch_block5_X4_Y3 (by omega)
    · -- X - z
      exact False.elim hadjM
    · -- Y - X
      change (SimpleGraph.cycleGraph 5).Adj j₁ i₂ at hadjM
      fin_cases j₁ <;> fin_cases i₂ <;>
        (try exact absurd hadjM (by rw [SimpleGraph.cycleGraph_adj]; decide)) <;>
        dsimp [grotzschRankTop] at hrk <;>
        (try omega)
      · exact sum_elim_zero_left_zero_right _ _
      · exact sum_elim_zero_left_zero_right _ _
      · exact grotzsch_block4_Y1_X0 (by omega)
      · exact sum_elim_neg_CT_C _ _
      · exact sum_elim_neg_CT_C _ _
      · exact grotzsch_block5_Y3_X4 (by omega)
      · exact sum_elim_neg_BT_B _ _
      · exact sum_elim_neg_BT_B _ _
    · -- Y - Y
      exact False.elim hadjM
    · -- Y - z
      fin_cases j₁ <;> dsimp [grotzschRankTop] at hrk <;> (try omega)
      exact sum_elim_zero_left_zero_right _ _
    · -- z - X
      exact False.elim hadjM
    · -- z - Y
      fin_cases j₂ <;> dsimp [grotzschRankTop] at hrk <;> (try omega) <;>
        exact sum_elim_zero_right_zero_left _ _
    · -- z - z
      exact False.elim hadjM
  · dsimp only at hveq
    subst hveq
    have hlt : k₁.1 < k₂.1 := by
      rcases v₁ with i | (j | ⟨⟩)
      · fin_cases i <;> dsimp [grotzschRankTop] at hrk <;> omega
      · fin_cases j <;> dsimp [grotzschRankTop] at hrk <;> omega
      · dsimp [grotzschRankTop] at hrk; omega
    exact grotzsch_same_vertex_zero v₁ hlt

/-- **Explicit `8`-Block Polynomial-Shift Ordered Fitting Certificate on `μ(C_5) ∘ K_m`**:
for every `m ≥ 1`, `lexProd (mycielskian (SimpleGraph.cycleGraph 5)) m` admits a rational
`OrderedFit` of dimension `2m + 1` and score bound `11m + 1`. -/
def grotzsch_lexProd_orderedFit (m : ℕ) :
    OrderedFit (lexProd (mycielskian (SimpleGraph.cycleGraph 5)) m) ℚ (2 * m + 1) (11 * m + 1) :=
  let e : Fin m ⊕ Fin (m + 1) ≃ Fin (2 * m + 1) :=
    finSumFinEquiv.trans (finCongr (by omega))
  OrderedFit.ofEquiv e (grotzschDual m) (grotzschV m)
    (fun p => ⟨(grotzschScore m p).1, by have := (grotzschScore m p).2; omega⟩)
    grotzsch_diag
    (fun p q hadj hsc => grotzsch_adj_zero p q hadj hsc)

/-- For any triangle-free graph `G`, its Mycielskian `μ(G)` is also triangle-free (`CliqueFree 3`). -/
theorem mycielskian_cliqueFree_three {V : Type*} {G : SimpleGraph V}
    (hcf : G.CliqueFree 3) : (mycielskian G).CliqueFree 3 := by
  classical
  rintro T ⟨hclq, hcard⟩
  obtain ⟨a, b, c, hab, hac, hbc, hT⟩ := Finset.card_eq_three.mp hcard
  have ha : a ∈ T := by rw [hT]; simp
  have hb : b ∈ T := by rw [hT]; simp
  have hc : c ∈ T := by rw [hT]; simp
  have h12 := hclq ha hb hab
  have h13 := hclq ha hc hac
  have h23 := hclq hb hc hbc
  let π : V ⊕ V ⊕ Unit → Option V := fun
    | Sum.inl u => some u
    | Sum.inr (Sum.inl u) => some u
    | Sum.inr (Sum.inr ()) => none
  -- None of a, b, c can be the apex `inr (inr ())`, since all neighbors of the apex lie in the independent set `Y`
  have hno_apex : ∀ x y : V ⊕ V ⊕ Unit,
      (mycielskian G).Adj (Sum.inr (Sum.inr ())) x →
      (mycielskian G).Adj (Sum.inr (Sum.inr ())) y →
      ¬ (mycielskian G).Adj x y := by
    rintro (ix | (jx | ⟨⟩)) (iy | (jy | ⟨⟩)) hx hy hxy <;>
      dsimp [mycielskian] at hx hy hxy
  have ha_some : ∃ u, π a = some u := by
    rcases a with u | (u | ⟨⟩)
    · exact ⟨u, rfl⟩
    · exact ⟨u, rfl⟩
    · exact False.elim (hno_apex b c h12 h13 h23)
  have hb_some : ∃ v, π b = some v := by
    rcases b with v | (v | ⟨⟩)
    · exact ⟨v, rfl⟩
    · exact ⟨v, rfl⟩
    · exact False.elim (hno_apex a c h12.symm h23 h13)
  have hc_some : ∃ w, π c = some w := by
    rcases c with w | (w | ⟨⟩)
    · exact ⟨w, rfl⟩
    · exact ⟨w, rfl⟩
    · exact False.elim (hno_apex a b h13.symm h23.symm h12)
  obtain ⟨u, hu⟩ := ha_some
  obtain ⟨v, hv⟩ := hb_some
  obtain ⟨w, hw⟩ := hc_some
  have hπ_adj : ∀ x y : V ⊕ V ⊕ Unit, ∀ ux uy : V,
      π x = some ux → π y = some uy → (mycielskian G).Adj x y → G.Adj ux uy := by
    rintro (ix | (jx | ⟨⟩)) (iy | (jy | ⟨⟩)) ux uy hx hy hxy
    · injection hx with hx'; injection hy with hy'; subst hx'; subst hy'; exact hxy
    · injection hx with hx'; injection hy with hy'; subst hx'; subst hy'; exact hxy
    · simp [π] at hy
    · injection hx with hx'; injection hy with hy'; subst hx'; subst hy'; exact hxy
    · exact False.elim hxy
    · simp [π] at hy
    · simp [π] at hx
    · simp [π] at hx
    · simp [π] at hx
  have huv_adj := hπ_adj a b u v hu hv h12
  have huw_adj := hπ_adj a c u w hu hw h13
  have hvw_adj := hπ_adj b c v w hv hw h23
  have huv : u ≠ v := G.ne_of_adj huv_adj
  have huw : u ≠ w := G.ne_of_adj huw_adj
  have hvw : v ≠ w := G.ne_of_adj hvw_adj
  refine hcf {u, v, w} ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact absurd rfl hxy | exact huv_adj | exact huv_adj.symm
            | exact huw_adj | exact huw_adj.symm | exact hvw_adj | exact hvw_adj.symm
  · rw [Finset.card_insert_of_notMem (by simp [huv, huw]),
        Finset.card_insert_of_notMem (by simp [hvw]), Finset.card_singleton]

/-- The Grötzsch graph `μ(C_5)` is triangle-free (`CliqueFree 3`). -/
theorem grotzsch_cliqueFree_three :
    (mycielskian (SimpleGraph.cycleGraph 5)).CliqueFree 3 := by
  apply mycielskian_cliqueFree_three
  rintro S ⟨hclq, hcard⟩
  obtain ⟨u, v, w, huv, huw, hvw, hS⟩ := Finset.card_eq_three.mp hcard
  have h1 := hclq (by rw [hS]; simp) (by rw [hS]; simp) huv
  have h2 := hclq (by rw [hS]; simp) (by rw [hS]; simp) huw
  have h3 := hclq (by rw [hS]; simp) (by rw [hS]; simp) hvw
  revert h1 h2 h3 huv huw hvw
  (fin_cases u <;> fin_cases v <;> fin_cases w <;>
    simp only [SimpleGraph.cycleGraph_adj])
  all_goals decide

/-- Pulling back `grotzsch_lexProd_orderedFit` along any graph homomorphism `φ : H →g μ(C_5)`
certifies `|V(H)| / 2 ≤ Λ(H)`. -/
theorem auxiliaryFactor_ge_half_card_of_hom_grotzsch
    {α : Type*} [Fintype α] {H : SimpleGraph α}
    (φ : H →g mycielskian (SimpleGraph.cycleGraph 5)) :
    (Fintype.card α : ℝ) / 2 ≤ auxiliaryFactor H :=
  auxiliaryFactor_ge_half_of_lexProd_orderedFit_offset (F := ℚ) H 1
    (fun m _ => ⟨11 * m + 1, ⟨(grotzsch_lexProd_orderedFit m).pullback (lexProdHom φ m)⟩⟩)

/-- Any finite triangle-free graph `H` admitting a graph homomorphism `H →g μ(C_5)` and a symmetric
fractional perfect matching satisfies `Λ(H) = |V(H)| / 2` and `Λ(H) = α_f(H)`. -/
theorem auxiliaryFactor_eq_fractionalIndependenceNumber_of_hom_grotzsch_fractionalPerfectMatching
    {α : Type*} [Fintype α] {H : SimpleGraph α}
    (φ : H →g mycielskian (SimpleGraph.cycleGraph 5))
    (htf : H.CliqueFree 3)
    {w : α → α → ℝ} (hw : IsFractionalPerfectMatching H w) :
    auxiliaryFactor H = (Fintype.card α : ℝ) / 2 ∧
      auxiliaryFactor H = fractionalIndependenceNumber H := by
  have hhalf : auxiliaryFactor H = (Fintype.card α : ℝ) / 2 :=
    le_antisymm
      (auxiliaryFactor_le_half_card_of_fractionalPerfectMatching H hw)
      (auxiliaryFactor_ge_half_card_of_hom_grotzsch φ)
  refine ⟨hhalf, ?_⟩
  rw [hhalf,
      fractionalIndependenceNumber_eq_half_card_of_cliqueFree_fractionalPerfectMatching H htf hw]

/-- **Exact Auxiliary-Factor Capacity of the Grötzsch Graph `μ(C_5)`**:
`Λ(μ(C_5)) = 11 / 2`. -/
theorem grotzsch_auxiliaryFactor_eq :
    auxiliaryFactor (mycielskian (SimpleGraph.cycleGraph 5)) = 11 / 2 := by
  have hcard : (Fintype.card GrotzschVert : ℝ) / 2 = 11 / 2 := by
    simp [GrotzschVert]
  rw [← hcard]
  exact (auxiliaryFactor_eq_fractionalIndependenceNumber_of_hom_grotzsch_fractionalPerfectMatching
    SimpleGraph.Hom.id grotzsch_cliqueFree_three
    (mycielskianCycleWeights_isFractionalPerfectMatching 5 (by omega))).1

/-- **Exact Auxiliary-Factor Multiplicativity on the Grötzsch Graph `μ(C_5)`**:
`Λ(μ(C_5)) = α_f(μ(C_5))`. -/
theorem grotzsch_auxiliaryFactor_eq_fractionalIndependenceNumber :
    auxiliaryFactor (mycielskian (SimpleGraph.cycleGraph 5)) =
      fractionalIndependenceNumber (mycielskian (SimpleGraph.cycleGraph 5)) :=
  (auxiliaryFactor_eq_fractionalIndependenceNumber_of_hom_grotzsch_fractionalPerfectMatching
    SimpleGraph.Hom.id grotzsch_cliqueFree_three
    (mycielskianCycleWeights_isFractionalPerfectMatching 5 (by omega))).2

end GrotzschPolynomialShift

end TruthMines.Results.ShannonCapacityComputability
