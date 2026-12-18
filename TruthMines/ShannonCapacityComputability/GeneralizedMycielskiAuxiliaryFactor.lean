import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import TruthMines.MycielskiHaemers.Basic
import TruthMines.ShannonCapacityComputability.FourChromaticAuxiliaryFactor

/-!
# Asymptotic Polynomial-Shift Ordered Fitting on the Grötzsch Graph and Generalized Mycielskians

In `arXiv:2612.24294v1` (Lemma 26.2 & Theorem 26.1) and `FourChromaticAuxiliaryFactor.lean`,
exact auxiliary-factor Shannon capacity `Λ(G) = α_f(G)` was established via circular-graph
certificates and uniform two-block monochromatic cross-split decompositions (`MonoCrossSplitCert`
of dimension `2(m + 1)` on `G ∘ K_m`), covering cycle Mycielskians `μ(C_m)` for `m ≥ 6` while
leaving the Grötzsch graph `μ(C_5)` (Mycielski 1955; the smallest triangle-free `4`-chromatic
graph), `μ(C_4)`, `μ(C_3)`, and higher-cone generalized Mycielskians `M_{2s+2}(C_m)` open. Note
also that symmetric subspace representations (`TruthMines.MycielskiHaemers.Rep`) obey Csonka's
complementary fractional Haemers identity `H̄_f(μ(G); K) = t + 1 / t`
(`TruthMines.MycielskiHaemers.csonka`), which exceeds `2` whenever `t > 0` and therefore cannot
certify `Λ(μ(C_5)) ≥ 11 / 2`.

This module introduces **asymptotic odd-rank polynomial-shift ordered fitting** on lexicographic
clique blowups `G ∘ K_m` (`lexProd G m`, dimension `r = 2m + 1` as `m → ∞`) and proves exact
auxiliary-factor multiplicativity `Λ(G) = α_f(G)` across:

1. **Asymptotic Lexicographic-Blowup Pullback (`auxiliaryFactor_ge_half_card_of_hom_lexProd_fit`)**:
   If `K ∘ K_m` admits an `OrderedFit` of dimension `2m + c` for every `m ≥ 1` (with fixed
   additive rank offset `c : ℕ`), then every finite graph `H` admitting a graph homomorphism
   `H →g K` satisfies `|V(H)| / 2 ≤ Λ(H)` (and `Λ(H) = |V(H)| / 2 = α_f(H)` whenever `H` is
   triangle-free and admits a symmetric fractional perfect matching).
2. **The Grötzsch Graph `μ(C_5)` and Complete Cycle-Mycielskian Classification (`∀ m ≥ 3`)**:
   - `grotzsch_lexProd_orderedFit`: explicit `8`-block polynomial-shift `OrderedFit` of dimension
     `2m + 1` over `ℚ` on `μ(C_5) ∘ K_m` for every `m ≥ 1` (realizing `(B, C) = (id, t · -)` on
     `ℚ[t]_{< m} ⊕ ℚ[t]_{≤ m}` with shifted-monomial Pascal biorthogonality on `(1 - t)^k`),
   - `grotzsch_auxiliaryFactor_eq` & `grotzsch_auxiliaryFactor_eq_fractionalIndependenceNumber`:
     `Λ(μ(C_5)) = 11 / 2 = α_f(μ(C_5))`,
   - `mycielskian_cycleGraph_four_auxiliaryFactor_eq` (`Λ(μ(C_4)) = 9 / 2 = α_f(μ(C_4))`) and
     `mycielskian_cycleGraph_three_auxiliaryFactor_eq` (`Λ(μ(C_3)) = 3 = α_f(μ(C_3))`),
   - `mycielskian_cycleGraph_auxiliaryFactor_eq_all` (`Λ(μ(C_m)) = (2m + 1) / 2` for all `m ≥ 4`)
     and `mycielskian_cycleGraph_auxiliaryFactor_eq_fractionalIndependenceNumber_all`
     (`Λ(μ(C_m)) = α_f(μ(C_m))` for **all** `m ≥ 3`, completing every `4`-chromatic odd-cycle
     Mycielskian `μ(C_{2k+1})` for all `k ≥ 1`).
3. **All Odd-Cone Generalized Mycielskians `M_{2s+2}(C_m)` (`∀ s ≥ 0, ∀ m ≥ 4`)**:
   - `mycielskianIsoMycielskiOne`: explicit isomorphism `mycielskian G ≃g mycielski G 1` bridging
     `FourChromaticAuxiliaryFactor.mycielskian` with `TruthMines.MycielskiHaemers.mycielski`,
   - `mycielskiOddConeHomToMycielskian`: parity-folding homomorphism
     `mycielski G (2s + 1) →g mycielskian G`,
   - `mycielskiOddConeCycleWeights_isFractionalPerfectMatching`: explicit alternating-layer
     symmetric fractional perfect matching on `mycielski (cycleGraph m) (2s + 1)`,
   - `mycielski_oddCone_cycleGraph_auxiliaryFactor_eq` &
     `mycielski_oddCone_cycleGraph_auxiliaryFactor_eq_fractionalIndependenceNumber`:
     `Λ(M_{2s+2}(C_m)) = ((2s + 2)m + 1) / 2 = α_f(M_{2s+2}(C_m))` for all `s ≥ 0` and `m ≥ 4`
     (covering the Stiebitz–Tardif `4`-chromatic odd-cycle generalized Mycielskians
     `M_{2s+2}(C_{2k+1})`, `s ≥ 0`, `k ≥ 2`, of arbitrarily large odd girth `min(2k + 1, 4s + 5)`;
     general `4`-chromaticity for `s ≥ 1` holds classically by Stiebitz 1985 and Tardif 2001).
-/

namespace TruthMines.ShannonCapacityComputability

open SimpleGraph BigOperators
open TruthMines.ShannonCapacitySevenCycle

/-! ## Section 1: Asymptotic Lexicographic-Blowup Pullback -/

section AsymptoticLexProdPullback

/-- Pull back an `OrderedFit` along a graph homomorphism `φ : H →g K`. -/
def OrderedFit.ofHom {α β F : Type*} [Field F] {H : SimpleGraph α} {K : SimpleGraph β}
    {r B : ℕ} (φ : H →g K) (cert : OrderedFit K F r B) : OrderedFit H F r B where
  U x := cert.U (φ x)
  V_vec x := cert.V_vec (φ x)
  score x := cert.score (φ x)
  diag x := cert.diag (φ x)
  adj_zero x y hadj hsc := cert.adj_zero (φ x) (φ y) (φ.map_rel hadj) hsc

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

/-- **Asymptotic Lexicographic-Blowup Pullback Lower Bound**:
if `K ∘ K_m` admits an `OrderedFit` of dimension `2m + c` for every `m ≥ 1` (for some fixed `c`),
then every finite graph `H` with a homomorphism `φ : H →g K` satisfies `|V(H)| / 2 ≤ Λ(H)`. -/
theorem auxiliaryFactor_ge_half_card_of_hom_lexProd_fit
    {α β F : Type*} [Fintype α] [Field F]
    {H : SimpleGraph α} {K : SimpleGraph β} (φ : H →g K) (c : ℕ)
    (hfit : ∀ m : ℕ, 0 < m → ∃ B : ℕ, Nonempty (OrderedFit (lexProd K m) F (2 * m + c) B)) :
    (Fintype.card α : ℝ) / 2 ≤ auxiliaryFactor H := by
  classical
  by_cases hα : Nonempty α
  · have hstep : ∀ m : ℕ, 0 < m →
        ((Fintype.card α : ℝ) * (m : ℝ)) / (2 * (m : ℝ) + (c : ℝ)) ≤ auxiliaryFactor H := by
      intro m hm
      obtain ⟨B, ⟨certK⟩⟩ := hfit m hm
      have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      have : Nonempty (α × Fin m) := ⟨(Classical.arbitrary α, ⟨0, hm⟩)⟩
      let certH : OrderedFit (lexProd H m) F (2 * m + c) B := certK.ofHom (lexProdHom φ m)
      have hr : 0 < 2 * m + c := by omega
      have hge := certH.auxiliaryFactor_ge hr
      have hcard : (Fintype.card (α × Fin m) : ℝ) = (Fintype.card α : ℝ) * (m : ℝ) := by
        simp [Fintype.card_prod, Fintype.card_fin]
      have hdim : ((2 * m + c : ℕ) : ℝ) = 2 * (m : ℝ) + (c : ℝ) := by push_cast; ring
      rw [hcard, hdim] at hge
      exact le_trans hge (auxiliaryFactor_lexProd_le H m)
    by_contra hlt
    have hlt' : auxiliaryFactor H < (Fintype.card α : ℝ) / 2 := lt_of_not_ge hlt
    set L := auxiliaryFactor H
    set N := (Fintype.card α : ℝ)
    have hgap : 0 < N - 2 * L := by linarith
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt ((c : ℝ) * L / (N - 2 * L))
    let m : ℕ := max m₀ 1
    have hm_pos : 0 < m := by omega
    have hm_ge : (m₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_left m₀ 1
    have hgt : (c : ℝ) * L < (m : ℝ) * (N - 2 * L) :=
      (div_lt_iff₀ hgap).mp (lt_of_lt_of_le hm₀ hm_ge)
    have hle := hstep m hm_pos
    have hden_pos : (0 : ℝ) < 2 * (m : ℝ) + (c : ℝ) := by
      have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
      positivity
    rw [div_le_iff₀ hden_pos] at hle
    linarith
  · have hcard0 : Fintype.card α = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hα)
    rw [hcard0]
    simpa using auxiliaryFactor_nonneg H

/-- Exact auxiliary-factor theorem via asymptotic blowup ordered-fit pullback and a symmetric
fractional perfect matching. -/
theorem auxiliaryFactor_eq_half_card_of_hom_lexProd_fit_fractionalPerfectMatching
    {α β F : Type*} [Fintype α] [Field F]
    {H : SimpleGraph α} {K : SimpleGraph β} (φ : H →g K) (c : ℕ)
    (hfit : ∀ m : ℕ, 0 < m → ∃ B : ℕ, Nonempty (OrderedFit (lexProd K m) F (2 * m + c) B))
    {w : α → α → ℝ} (hw : IsFractionalPerfectMatching H w) :
    auxiliaryFactor H = (Fintype.card α : ℝ) / 2 :=
  le_antisymm
    (auxiliaryFactor_le_half_card_of_fractionalPerfectMatching H hw)
    (auxiliaryFactor_ge_half_card_of_hom_lexProd_fit φ c hfit)

/-- Exact `Λ(H) = α_f(H)` for any triangle-free graph `H` admitting a homomorphism to `K` (with
asymptotic `2m + c` blowup `OrderedFit`) and a symmetric fractional perfect matching. -/
theorem auxiliaryFactor_eq_fractionalIndependenceNumber_of_hom_lexProd_fit_fractionalPerfectMatching
    {α β F : Type*} [Fintype α] [Field F]
    {H : SimpleGraph α} {K : SimpleGraph β} (φ : H →g K) (c : ℕ)
    (hfit : ∀ m : ℕ, 0 < m → ∃ B : ℕ, Nonempty (OrderedFit (lexProd K m) F (2 * m + c) B))
    (htf : H.CliqueFree 3)
    {w : α → α → ℝ} (hw : IsFractionalPerfectMatching H w) :
    auxiliaryFactor H = fractionalIndependenceNumber H := by
  rw [auxiliaryFactor_eq_half_card_of_hom_lexProd_fit_fractionalPerfectMatching φ c hfit hw,
      fractionalIndependenceNumber_eq_half_card_of_cliqueFree_fractionalPerfectMatching H htf hw]

end AsymptoticLexProdPullback

/-! ## Section 2: Polynomial-Shift Ordered Fitting on the Grötzsch Graph `μ(C_5)` -/

section GrotzschPolynomialShift

private abbrev GrotzschVert := Fin 5 ⊕ Fin 5 ⊕ Unit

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

/-- Every cycle Mycielskian `μ(C_m)` with `m ≥ 4` is triangle-free (`CliqueFree 3`). -/
theorem mycielskian_cycleGraph_cliqueFree_three_of_four_le (m : ℕ) (hm : 4 ≤ m) :
    (mycielskian (SimpleGraph.cycleGraph m)).CliqueFree 3 := by
  by_cases hm6 : 6 ≤ m
  · exact mycielskian_cycleGraph_cliqueFree_three m hm6
  · have hm45 : m = 4 ∨ m = 5 := by omega
    rcases hm45 with rfl | rfl
    · apply mycielskian_cliqueFree_three
      rintro S ⟨hclq, hcard⟩
      obtain ⟨u, v, w, huv, huw, hvw, hS⟩ := Finset.card_eq_three.mp hcard
      have h1 := hclq (by rw [hS]; simp) (by rw [hS]; simp) huv
      have h2 := hclq (by rw [hS]; simp) (by rw [hS]; simp) huw
      have h3 := hclq (by rw [hS]; simp) (by rw [hS]; simp) hvw
      revert h1 h2 h3 huv huw hvw
      (fin_cases u <;> fin_cases v <;> fin_cases w <;>
        simp only [SimpleGraph.cycleGraph_adj])
      all_goals decide
    · apply mycielskian_cliqueFree_three
      rintro S ⟨hclq, hcard⟩
      obtain ⟨u, v, w, huv, huw, hvw, hS⟩ := Finset.card_eq_three.mp hcard
      have h1 := hclq (by rw [hS]; simp) (by rw [hS]; simp) huv
      have h2 := hclq (by rw [hS]; simp) (by rw [hS]; simp) huw
      have h3 := hclq (by rw [hS]; simp) (by rw [hS]; simp) hvw
      revert h1 h2 h3 huv huw hvw
      (fin_cases u <;> fin_cases v <;> fin_cases w <;>
        simp only [SimpleGraph.cycleGraph_adj])
      all_goals decide

/-- **Exact Auxiliary-Factor Capacity of the Grötzsch Graph `μ(C_5)`**:
`Λ(μ(C_5)) = 11 / 2`. -/
theorem grotzsch_auxiliaryFactor_eq :
    auxiliaryFactor (mycielskian (SimpleGraph.cycleGraph 5)) = 11 / 2 := by
  have hcard : (Fintype.card GrotzschVert : ℝ) / 2 = 11 / 2 := by
    simp [GrotzschVert]
  rw [← hcard]
  exact auxiliaryFactor_eq_half_card_of_hom_lexProd_fit_fractionalPerfectMatching
    SimpleGraph.Hom.id 1
    (fun m _ => ⟨11 * m + 1, ⟨grotzsch_lexProd_orderedFit m⟩⟩)
    (mycielskianCycleWeights_isFractionalPerfectMatching 5 (by omega))

/-- **Exact Auxiliary-Factor Multiplicativity on the Grötzsch Graph `μ(C_5)`**:
`Λ(μ(C_5)) = α_f(μ(C_5))`. -/
theorem grotzsch_auxiliaryFactor_eq_fractionalIndependenceNumber :
    auxiliaryFactor (mycielskian (SimpleGraph.cycleGraph 5)) =
      fractionalIndependenceNumber (mycielskian (SimpleGraph.cycleGraph 5)) :=
  auxiliaryFactor_eq_fractionalIndependenceNumber_of_hom_lexProd_fit_fractionalPerfectMatching
    SimpleGraph.Hom.id 1
    (fun m _ => ⟨11 * m + 1, ⟨grotzsch_lexProd_orderedFit m⟩⟩)
    (mycielskian_cycleGraph_cliqueFree_three_of_four_le 5 (by omega))
    (mycielskianCycleWeights_isFractionalPerfectMatching 5 (by omega))

end GrotzschPolynomialShift


/-! ## Section 3: Complete Cycle-Mycielskian Classification (`μ(C_m)` for All `m ≥ 3`) -/

section CompleteCycleMycielskian

/-- Explicit parity-folding homomorphism `μ(C_4) →g μ(C_5)` mapping `μ(C_4)` onto the base `5`-cycle
`X_0 - X_1 - X_2 - X_3 - X_4 - X_0` inside `μ(C_5)`. -/
def homMycielskianFourToGrotzsch :
    mycielskian (SimpleGraph.cycleGraph 4) →g mycielskian (SimpleGraph.cycleGraph 5) where
  toFun
    | Sum.inl i => if i.1 % 2 = 0 then Sum.inl 0 else Sum.inl 1
    | Sum.inr (Sum.inl j) => if j.1 % 2 = 0 then Sum.inl 2 else Sum.inl 4
    | Sum.inr (Sum.inr ()) => Sum.inl 3
  map_rel' := by
    rintro (ia | (ja | ⟨⟩)) (ib | (jb | ⟨⟩)) hadj
    · revert hadj
      (fin_cases ia <;> fin_cases ib <;> simp [mycielskian, SimpleGraph.cycleGraph_adj])
      all_goals decide
    · revert hadj
      (fin_cases ia <;> fin_cases jb <;> simp [mycielskian, SimpleGraph.cycleGraph_adj])
      all_goals decide
    · exact False.elim hadj
    · revert hadj
      (fin_cases ja <;> fin_cases ib <;> simp [mycielskian, SimpleGraph.cycleGraph_adj])
      all_goals decide
    · exact False.elim hadj
    · revert hadj; fin_cases ja <;>
        simp [mycielskian, SimpleGraph.cycleGraph_adj]
    · exact False.elim hadj
    · revert hadj; fin_cases jb <;>
        simp [mycielskian, SimpleGraph.cycleGraph_adj]
    · exact False.elim hadj

/-- **Exact Auxiliary-Factor Capacity of `μ(C_4)`**: `Λ(μ(C_4)) = 9 / 2`. -/
theorem mycielskian_cycleGraph_four_auxiliaryFactor_eq :
    auxiliaryFactor (mycielskian (SimpleGraph.cycleGraph 4)) = 9 / 2 := by
  have hcard : (Fintype.card (Fin 4 ⊕ Fin 4 ⊕ Unit) : ℝ) / 2 = 9 / 2 := by
    simp
  rw [← hcard]
  exact auxiliaryFactor_eq_half_card_of_hom_lexProd_fit_fractionalPerfectMatching
    homMycielskianFourToGrotzsch 1
    (fun m _ => ⟨11 * m + 1, ⟨grotzsch_lexProd_orderedFit m⟩⟩)
    (mycielskianCycleWeights_isFractionalPerfectMatching 4 (by omega))

/-- **Exact Auxiliary-Factor Multiplicativity on `μ(C_4)`**: `Λ(μ(C_4)) = α_f(μ(C_4))`. -/
theorem mycielskian_cycleGraph_four_auxiliaryFactor_eq_fractionalIndependenceNumber :
    auxiliaryFactor (mycielskian (SimpleGraph.cycleGraph 4)) =
      fractionalIndependenceNumber (mycielskian (SimpleGraph.cycleGraph 4)) :=
  auxiliaryFactor_eq_fractionalIndependenceNumber_of_hom_lexProd_fit_fractionalPerfectMatching
    homMycielskianFourToGrotzsch 1
    (fun m _ => ⟨11 * m + 1, ⟨grotzsch_lexProd_orderedFit m⟩⟩)
    (mycielskian_cycleGraph_cliqueFree_three_of_four_le 4 (by omega))
    (mycielskianCycleWeights_isFractionalPerfectMatching 4 (by omega))

/-- General independence-number lower bound `(G.indepNum : ℝ) ≤ Λ(G)` for any finite graph `G`. -/
theorem indepNum_le_auxiliaryFactor {α : Type*} [Fintype α] (G : SimpleGraph α) :
    (G.indepNum : ℝ) ≤ auxiliaryFactor G := by
  classical
  have hbot_cap : shannonCapacity (⊥ : SimpleGraph (Fin 1)) = 1 := by
    apply le_antisymm
    · apply shannonCapacity_le_of_pow_bound _ zero_le_one
      intro n _
      obtain ⟨S, _, hS_card⟩ := (strongPower (⊥ : SimpleGraph (Fin 1)) n).exists_isNIndepSet_indepNum
      have hle : S.card ≤ Fintype.card (Fin n → Fin 1) := S.card_le_univ
      simp only [Fintype.card_fun, Fintype.card_fin, one_pow] at hle
      have hnat : (strongPower (⊥ : SimpleGraph (Fin 1)) n).indepNum ≤ 1 := by omega
      simpa using (show ((strongPower (⊥ : SimpleGraph (Fin 1)) n).indepNum : ℝ) ≤ 1 by
        exact_mod_cast hnat)
    · exact one_le_shannonCapacity _
  have hiso : strongProd G (⊥ : SimpleGraph (Fin 1)) ≃g G :=
    { toEquiv :=
        { toFun := Prod.fst
          invFun := fun a => (a, 0)
          left_inv := fun ⟨_, _⟩ => Prod.ext rfl (Subsingleton.elim _ _)
          right_inv := fun _ => rfl }
      map_rel_iff' := by
        rintro ⟨a₁, i₁⟩ ⟨a₂, i₂⟩
        have hi : i₁ = i₂ := Subsingleton.elim _ _
        subst hi
        dsimp only [strongProd, Equiv.coe_fn_mk]
        constructor
        · intro h
          exact ⟨fun heq => G.ne_of_adj h (congrArg Prod.fst heq), Or.inr h, Or.inl rfl⟩
        · rintro ⟨hne, ha | ha, _⟩
          · exact False.elim (hne (Prod.ext ha rfl))
          · exact ha }
  have hcap_le : shannonCapacity G ≤ auxiliaryFactor G := by
    have hdiv := div_shannonCapacity_le_auxiliaryFactor G (⊥ : SimpleGraph (Fin 1))
    rwa [shannonCapacity_eq_of_iso hiso, hbot_cap, div_one] at hdiv
  have hind_le : (G.indepNum : ℝ) ≤ shannonCapacity G := by
    have h1 : G.indepNum = (strongPower G 1).indepNum :=
      (indepNum_eq_of_iso (strongPowerOneIso G)).symm
    have hle : ((strongPower G 1).indepNum : ℝ) ^ ((1 : ℝ) / ((1 : ℕ) : ℝ)) ≤
        shannonCapacity G :=
      le_ciSup (bddAbove_shannonCapacity_range G) ⟨1, Nat.one_pos⟩
    rw [← h1] at hle
    simpa using hle
  exact le_trans hind_le hcap_le

/-- General `$d$-fold clique cover` upper bound on `α(G ⊠ H)`: if `k` cliques of `G` cover every
vertex of `G` at least `d` times, then `d * α(G ⊠ H) ≤ k * α(H)`. -/
lemma mul_indepNum_strongProd_le_of_cliqueCover
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) {k d : ℕ}
    (C : Fin k → Finset α)
    (hclq : ∀ i : Fin k, G.IsClique (C i : Set α))
    (hcov : ∀ u : α, d ≤ ((Finset.univ : Finset (Fin k)).filter (fun i => u ∈ C i)).card) :
    d * (strongProd G H).indepNum ≤ k * H.indepNum := by
  classical
  obtain ⟨S, hS_ind, hS_card⟩ := (strongProd G H).exists_isNIndepSet_indepNum
  let f : α → ℕ := fun u => (S.filter (fun p => p.1 = u)).card
  have hclq_sum : ∀ i : Fin k, ∑ u ∈ C i, f u ≤ H.indepNum := by
    intro i
    let T : Finset β := (S.filter (fun p => p.1 ∈ C i)).image Prod.snd
    have hinj : Set.InjOn Prod.snd
        ((S.filter (fun p => p.1 ∈ C i) : Finset (α × β)) : Set (α × β)) := by
      rintro ⟨u₁, b₁⟩ h₁ ⟨u₂, b₂⟩ h₂ hbb
      simp only [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
      dsimp at hbb
      subst hbb
      by_cases hu : u₁ = u₂
      · subst hu; rfl
      · exfalso
        have hadjG : G.Adj u₁ u₂ := hclq i h₁.2 h₂.2 hu
        exact hS_ind h₁.1 h₂.1 (fun h => hu (congrArg Prod.fst h))
          ⟨fun h => hu (congrArg Prod.fst h), Or.inr hadjG, Or.inl rfl⟩
    have hT_ind : H.IsIndepSet (T : Set β) := by
      intro b₁ hb₁ b₂ hb₂ hne hadjH
      simp only [T, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter] at hb₁ hb₂
      rcases hb₁ with ⟨⟨u₁, b₁'⟩, ⟨hm₁, hc₁⟩, rfl⟩
      rcases hb₂ with ⟨⟨u₂, b₂'⟩, ⟨hm₂, hc₂⟩, rfl⟩
      by_cases hu : u₁ = u₂
      · subst hu
        exact hS_ind hm₁ hm₂ (fun h => hne (congrArg Prod.snd h))
          ⟨fun h => hne (congrArg Prod.snd h), Or.inl rfl, Or.inr hadjH⟩
      · have hadjG : G.Adj u₁ u₂ := hclq i hc₁ hc₂ hu
        exact hS_ind hm₁ hm₂ (fun h => hne (congrArg Prod.snd h))
          ⟨fun h => hne (congrArg Prod.snd h), Or.inr hadjG, Or.inr hadjH⟩
    have hpart : (S.filter (fun p => p.1 ∈ C i)).card = ∑ u ∈ C i, f u := by
      dsimp only [f]
      rw [← Finset.card_biUnion]
      · congr 1; ext ⟨u, b⟩; simp [and_comm]
      · intro u₁ _ u₂ _ hne
        show Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        simp only [Finset.mem_filter] at hp₁ hp₂
        exact hne (hp₁.2.symm.trans hp₂.2)
    calc
      ∑ u ∈ C i, f u = (S.filter (fun p => p.1 ∈ C i)).card := hpart.symm
      _ = T.card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ H.indepNum := hT_ind.card_le_indepNum
  have hS_tot : S.card = ∑ u : α, f u := by
    dsimp only [f]
    rw [← Finset.card_biUnion]
    · congr 1; ext ⟨u, b⟩; simp
    · intro u₁ _ u₂ _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [Finset.mem_filter] at hp₁ hp₂
      exact hne (hp₁.2.symm.trans hp₂.2)
  have hdouble : d * ∑ u : α, f u ≤ ∑ i : Fin k, ∑ u ∈ C i, f u := by
    calc
      d * ∑ u : α, f u = ∑ u : α, d * f u := by rw [Finset.mul_sum]
      _ ≤ ∑ u : α, ((Finset.univ : Finset (Fin k)).filter (fun i => u ∈ C i)).card * f u :=
          Finset.sum_le_sum fun u _ => Nat.mul_le_mul_right _ (hcov u)
      _ = ∑ u : α, ∑ i : Fin k, (if u ∈ C i then f u else 0) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          simp [Finset.sum_ite]
      _ = ∑ i : Fin k, ∑ u : α, (if u ∈ C i then f u else 0) := Finset.sum_comm
      _ = ∑ i : Fin k, ∑ u ∈ C i, f u := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_filter]
          congr 1; ext u; simp
  calc
    d * (strongProd G H).indepNum = d * S.card := by rw [hS_card]
    _ = d * ∑ u : α, f u := by rw [hS_tot]
    _ ≤ ∑ i : Fin k, ∑ u ∈ C i, f u := hdouble
    _ ≤ ∑ _i : Fin k, H.indepNum := Finset.sum_le_sum fun i _ => hclq_sum i
    _ = k * H.indepNum := by simp

/-- General `$d$-fold clique cover` upper bound on `Λ(G)`: `Λ(G) ≤ k / d`. -/
lemma auxiliaryFactor_le_of_cliqueCover
    {α : Type} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) {k d : ℕ} (hd : 0 < d)
    (C : Fin k → Finset α)
    (hclq : ∀ i : Fin k, G.IsClique (C i : Set α))
    (hcov : ∀ u : α, d ≤ ((Finset.univ : Finset (Fin k)).filter (fun i => u ∈ C i)).card) :
    auxiliaryFactor G ≤ (k : ℝ) / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  apply csSup_le
  · exact ⟨_, 1, Nat.one_pos, ⊥, rfl⟩
  · rintro _ ⟨m, hm, H, rfl⟩
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    rw [div_le_iff₀ (shannonCapacity_pos H)]
    apply shannonCapacity_le_of_pow_bound (strongProd G H)
      (mul_nonneg (by positivity) (le_of_lt (shannonCapacity_pos H)))
    intro n hn
    have hpow_bound : ∀ t : ℕ, ∀ (β : Type) [Fintype β] (K : SimpleGraph β),
        (d : ℝ) ^ t * ((strongProd (strongPower G t) K).indepNum : ℝ) ≤
          (k : ℝ) ^ t * (K.indepNum : ℝ) := by
      intro t
      induction t with
      | zero =>
          intro β _ K
          have hiso : strongProd (strongPower G 0) K ≃g K :=
            { toEquiv :=
                { toFun := Prod.snd
                  invFun := fun b => (Fin.elim0, b)
                  left_inv := fun ⟨f, b⟩ => Prod.ext (funext fun i => Fin.elim0 i) rfl
                  right_inv := fun _ => rfl }
              map_rel_iff' := by
                intro ⟨f₁, b₁⟩ ⟨f₂, b₂⟩
                have hf : f₁ = f₂ := funext fun i => Fin.elim0 i
                subst hf
                simp only [strongProd, Equiv.coe_fn_mk]
                exact ⟨fun h => ⟨fun heq => K.ne_of_adj h (congrArg Prod.snd heq),
                    Or.inl trivial, Or.inr h⟩,
                  fun ⟨hne, _, hb⟩ => hb.resolve_left (fun heq => hne (by subst heq; rfl))⟩ }
          classical
          rw [indepNum_eq_of_iso hiso]
          simp
      | succ t ih =>
          intro β _ K
          have hsplit : strongPower G (t + 1) ≃g strongProd (strongPower G t) G :=
            (strongPowerAddIso G t 1).trans (strongProdIso SimpleGraph.Iso.refl (strongPowerOneIso G))
          have hiso : strongProd (strongPower G (t + 1)) K ≃g
              strongProd (strongPower G t) (strongProd G K) :=
            (strongProdIso hsplit SimpleGraph.Iso.refl).trans (strongProdAssocIso _ G K)
          classical
          rw [indepNum_eq_of_iso hiso, pow_succ, pow_succ]
          have hstep_nat := mul_indepNum_strongProd_le_of_cliqueCover G K C hclq hcov
          have hstep : (d : ℝ) * ((strongProd G K).indepNum : ℝ) ≤ (k : ℝ) * (K.indepNum : ℝ) := by
            exact_mod_cast hstep_nat
          have hih := ih (α × β) (strongProd G K)
          calc
            (d : ℝ) ^ t * (d : ℝ) * ((strongProd (strongPower G t) (strongProd G K)).indepNum : ℝ)
                = (d : ℝ) * ((d : ℝ) ^ t *
                    ((strongProd (strongPower G t) (strongProd G K)).indepNum : ℝ)) := by ring
            _ ≤ (d : ℝ) * ((k : ℝ) ^ t * ((strongProd G K).indepNum : ℝ)) :=
                mul_le_mul_of_nonneg_left hih (le_of_lt hd_pos)
            _ = (k : ℝ) ^ t * ((d : ℝ) * ((strongProd G K).indepNum : ℝ)) := by ring
            _ ≤ (k : ℝ) ^ t * ((k : ℝ) * (K.indepNum : ℝ)) :=
                mul_le_mul_of_nonneg_left hstep (by positivity)
            _ = (k : ℝ) ^ t * (k : ℝ) * (K.indepNum : ℝ) := by ring
    classical
    have hiso := strongPowerStrongProdIso G H n
    have hreal : (d : ℝ) ^ n * ((strongPower (strongProd G H) n).indepNum : ℝ) ≤
        (k : ℝ) ^ n * ((strongPower H n).indepNum : ℝ) := by
      rw [indepNum_eq_of_iso hiso]
      exact hpow_bound n (Fin n → Fin m) (strongPower H n)
    have hH : ((strongPower H n).indepNum : ℝ) ≤ (shannonCapacity H) ^ n := by
      have hsup : ((strongPower H n).indepNum : ℝ) ^ ((1 : ℝ) / (n : ℝ)) ≤ shannonCapacity H :=
        le_ciSup (bddAbove_shannonCapacity_range H) ⟨n, hn⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hpow := pow_le_pow_left₀ (by positivity) hsup n
      rw [← Real.rpow_natCast _ n, ← Real.rpow_mul (Nat.cast_nonneg _),
          one_div_mul_cancel hn_pos.ne', Real.rpow_one] at hpow
      exact hpow
    have hdiv : ((strongPower (strongProd G H) n).indepNum : ℝ) ≤
        ((k : ℝ) / (d : ℝ)) ^ n * ((strongPower H n).indepNum : ℝ) := by
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hd_pos n)]
      linarith
    calc
      ((strongPower (strongProd G H) n).indepNum : ℝ)
          ≤ ((k : ℝ) / (d : ℝ)) ^ n * ((strongPower H n).indepNum : ℝ) := hdiv
      _ ≤ ((k : ℝ) / (d : ℝ)) ^ n * (shannonCapacity H) ^ n :=
          mul_le_mul_of_nonneg_left hH (by positivity)
      _ = ((k : ℝ) / (d : ℝ) * shannonCapacity H) ^ n := (mul_pow _ _ _).symm

/-- General `$d$-fold clique cover` upper bound on `α_f(G)`: `α_f(G) ≤ k / d`. -/
lemma fractionalIndependenceNumber_le_of_cliqueCover
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) {k d : ℕ} (hd : 0 < d)
    (C : Fin k → Finset α)
    (hclq : ∀ i : Fin k, G.IsClique (C i : Set α))
    (hcov : ∀ u : α, d ≤ ((Finset.univ : Finset (Fin k)).filter (fun i => u ∈ C i)).card) :
    fractionalIndependenceNumber G ≤ (k : ℝ) / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  apply csSup_le (fractionalIndependenceNumber_nonempty G)
  rintro s ⟨w, hw_nn, hw_clq, rfl⟩
  rw [le_div_iff₀ hd_pos]
  calc
    (∑ u : α, w u) * (d : ℝ) = ∑ u : α, (d : ℝ) * w u := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => by ring
    _ ≤ ∑ u : α, (((Finset.univ : Finset (Fin k)).filter (fun i => u ∈ C i)).card : ℝ) * w u := by
      refine Finset.sum_le_sum fun u _ =>
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcov u) (hw_nn u)
    _ = ∑ u : α, ∑ i : Fin k, (if u ∈ C i then w u else 0) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      simp [Finset.sum_ite]
    _ = ∑ i : Fin k, ∑ u : α, (if u ∈ C i then w u else 0) := Finset.sum_comm
    _ = ∑ i : Fin k, ∑ u ∈ C i, w u := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter]
      congr 1; ext u; simp
    _ ≤ ∑ _i : Fin k, (1 : ℝ) := Finset.sum_le_sum fun i _ => hw_clq (C i) (hclq i)
    _ = (k : ℝ) := by simp

/-- Explicit `6`-clique double-cover of `μ(C_3)` (`3` triangles `{Y_i, X_{i+1}, X_{i+2}}` and
`3` apex edges `{Y_i, z}`), covering every vertex at least twice (`z` three times, all others twice). -/
def mycielskianThreeCover : Fin 6 → Finset (Fin 3 ⊕ Fin 3 ⊕ Unit)
  | 0 => {Sum.inr (Sum.inl 0), Sum.inl 1, Sum.inl 2}
  | 1 => {Sum.inr (Sum.inl 1), Sum.inl 2, Sum.inl 0}
  | 2 => {Sum.inr (Sum.inl 2), Sum.inl 0, Sum.inl 1}
  | 3 => {Sum.inr (Sum.inl 0), Sum.inr (Sum.inr ())}
  | 4 => {Sum.inr (Sum.inl 1), Sum.inr (Sum.inr ())}
  | 5 => {Sum.inr (Sum.inl 2), Sum.inr (Sum.inr ())}

private lemma mycielskianThreeCover_isClique (c : Fin 6) :
    (mycielskian (SimpleGraph.cycleGraph 3)).IsClique (mycielskianThreeCover c : Set _) := by
  intro x hx y hy hxy
  revert hx hy hxy
  fin_cases c <;> fin_cases x <;> fin_cases y <;>
    simp only [mycielskianThreeCover, mycielskian, SimpleGraph.cycleGraph_adj, Finset.mem_coe] <;>
    (try decide)

private lemma two_le_mycielskianThreeCover_count (u : Fin 3 ⊕ Fin 3 ⊕ Unit) :
    2 ≤ ((Finset.univ : Finset (Fin 6)).filter (fun c => u ∈ mycielskianThreeCover c)).card := by
  fin_cases u <;> decide

/-- **Exact Auxiliary-Factor Capacity of `μ(C_3)`**: `Λ(μ(C_3)) = 3`. -/
theorem mycielskian_cycleGraph_three_auxiliaryFactor_eq :
    auxiliaryFactor (mycielskian (SimpleGraph.cycleGraph 3)) = 3 := by
  apply le_antisymm
  · have hle := auxiliaryFactor_le_of_cliqueCover (mycielskian (SimpleGraph.cycleGraph 3))
      (by omega : 0 < 2) mycielskianThreeCover mycielskianThreeCover_isClique
      two_le_mycielskianThreeCover_count
    norm_num at hle
    exact hle
  · let S : Finset (Fin 3 ⊕ Fin 3 ⊕ Unit) :=
      {Sum.inr (Sum.inl 0), Sum.inr (Sum.inl 1), Sum.inr (Sum.inl 2)}
    have hS_ind : (mycielskian (SimpleGraph.cycleGraph 3)).IsIndepSet (S : Set _) := by
      intro x hx y hy hxy
      revert hx hy hxy
      fin_cases x <;> fin_cases y <;>
        simp only [S, mycielskian, SimpleGraph.cycleGraph_adj, Finset.mem_coe] <;> (try decide)
    have hS_card : S.card = 3 := by decide
    have h3 : (3 : ℝ) ≤ ((mycielskian (SimpleGraph.cycleGraph 3)).indepNum : ℝ) := by
      have hnat : 3 ≤ (mycielskian (SimpleGraph.cycleGraph 3)).indepNum := by
        rw [← hS_card]
        exact hS_ind.card_le_indepNum
      exact_mod_cast hnat
    exact le_trans h3 (indepNum_le_auxiliaryFactor _)

/-- **Exact Fractional Independence Number of `μ(C_3)`**: `α_f(μ(C_3)) = 3`. -/
theorem mycielskian_cycleGraph_three_fractionalIndependenceNumber_eq :
    fractionalIndependenceNumber (mycielskian (SimpleGraph.cycleGraph 3)) = 3 := by
  apply le_antisymm
  · have hle := fractionalIndependenceNumber_le_of_cliqueCover
      (mycielskian (SimpleGraph.cycleGraph 3))
      (by omega : 0 < 2) mycielskianThreeCover mycielskianThreeCover_isClique
      two_le_mycielskianThreeCover_count
    norm_num at hle
    exact hle
  · apply le_csSup (fractionalIndependenceNumber_bddAbove _)
    let w : Fin 3 ⊕ Fin 3 ⊕ Unit → ℝ := fun
      | Sum.inr (Sum.inl _) => 1
      | _ => 0
    refine ⟨w, ?_, ?_, ?_⟩
    · rintro (i | (j | ⟨⟩)) <;> dsimp [w] <;> norm_num
    · intro C hC
      have hsub : C.filter (fun v => w v ≠ 0) ⊆
          {Sum.inr (Sum.inl 0), Sum.inr (Sum.inl 1), Sum.inr (Sum.inl 2)} := by
        intro v hv
        simp only [Finset.mem_filter] at hv
        rcases v with i | (j | ⟨⟩)
        · exact absurd rfl hv.2
        · fin_cases j <;> simp
        · exact absurd rfl hv.2
      have hle_one : (C.filter (fun v => w v ≠ 0)).card ≤ 1 := by
        by_contra hgt
        have hge2 : 2 ≤ (C.filter (fun v => w v ≠ 0)).card := by omega
        obtain ⟨P, hP_sub, hP_card⟩ := Finset.exists_subset_card_eq hge2
        obtain ⟨u, v, huv, hP_eq⟩ := Finset.card_eq_two.mp hP_card
        have huP : u ∈ P := by rw [hP_eq]; simp
        have hvP : v ∈ P := by rw [hP_eq]; simp
        have huC : u ∈ C := (Finset.mem_filter.mp (hP_sub huP)).1
        have hvC : v ∈ C := (Finset.mem_filter.mp (hP_sub hvP)).1
        have huY := hsub (hP_sub huP)
        have hvY := hsub (hP_sub hvP)
        have hadj := hC huC hvC huv
        revert huY hvY hadj
        fin_cases u <;> fin_cases v <;>
          simp only [mycielskian, SimpleGraph.cycleGraph_adj] <;> (try decide)
      have hsum_eq : ∑ v ∈ C, w v = ((C.filter (fun v => w v ≠ 0)).card : ℝ) := by
        rw [← Finset.sum_filter_ne_zero]
        have h1 : ∀ v ∈ C.filter (fun v => w v ≠ 0), w v = 1 := by
          intro v hv
          have hvY := hsub hv
          rcases v with i | (j | ⟨⟩) <;> simp at hvY
          rfl
        rw [Finset.sum_congr rfl h1]
        simp
      rw [hsum_eq]
      exact_mod_cast hle_one
    · simp [w, Fintype.sum_sum_type]

/-- **Exact Auxiliary-Factor Multiplicativity on `μ(C_3)`**: `Λ(μ(C_3)) = α_f(μ(C_3))`. -/
theorem mycielskian_cycleGraph_three_auxiliaryFactor_eq_fractionalIndependenceNumber :
    auxiliaryFactor (mycielskian (SimpleGraph.cycleGraph 3)) =
      fractionalIndependenceNumber (mycielskian (SimpleGraph.cycleGraph 3)) := by
  rw [mycielskian_cycleGraph_three_auxiliaryFactor_eq,
      mycielskian_cycleGraph_three_fractionalIndependenceNumber_eq]

/-- **Complete Exact Auxiliary-Factor Formula on Triangle-Free Cycle Mycielskians (`∀ m ≥ 4`)**:
`Λ(μ(C_m)) = (2m + 1) / 2` for every `m ≥ 4`. -/
theorem mycielskian_cycleGraph_auxiliaryFactor_eq_all (m : ℕ) (hm : 4 ≤ m) :
    auxiliaryFactor (mycielskian (SimpleGraph.cycleGraph m)) = (2 * (m : ℝ) + 1) / 2 := by
  by_cases hm6 : 6 ≤ m
  · exact mycielskian_cycleGraph_auxiliaryFactor_eq m hm6
  · have hm45 : m = 4 ∨ m = 5 := by omega
    rcases hm45 with rfl | rfl
    · rw [mycielskian_cycleGraph_four_auxiliaryFactor_eq]; norm_num
    · rw [grotzsch_auxiliaryFactor_eq]; norm_num

/-- **Complete Cycle-Mycielskian Auxiliary-Factor Multiplicativity (`∀ m ≥ 3`)**:
`Λ(μ(C_m)) = α_f(μ(C_m))` for **every** cycle `C_m` (`m ≥ 3`), without exception. -/
theorem mycielskian_cycleGraph_auxiliaryFactor_eq_fractionalIndependenceNumber_all
    (m : ℕ) (hm : 3 ≤ m) :
    auxiliaryFactor (mycielskian (SimpleGraph.cycleGraph m)) =
      fractionalIndependenceNumber (mycielskian (SimpleGraph.cycleGraph m)) := by
  by_cases hm6 : 6 ≤ m
  · exact mycielskian_cycleGraph_auxiliaryFactor_eq_fractionalIndependenceNumber m hm6
  · have hm345 : m = 3 ∨ m = 4 ∨ m = 5 := by omega
    rcases hm345 with rfl | rfl | rfl
    · exact mycielskian_cycleGraph_three_auxiliaryFactor_eq_fractionalIndependenceNumber
    · exact mycielskian_cycleGraph_four_auxiliaryFactor_eq_fractionalIndependenceNumber
    · exact grotzsch_auxiliaryFactor_eq_fractionalIndependenceNumber

end CompleteCycleMycielskian

/-! ## Section 4: All Odd-Cone Generalized Mycielskians `M_{2s+2}(C_m)` (`∀ s ≥ 0, ∀ m ≥ 4`) -/

section OddConeGeneralizedMycielskian

/-- Explicit graph isomorphism `mycielskian G ≃g TruthMines.MycielskiHaemers.mycielski G 1`
identifying `FourChromaticAuxiliaryFactor.mycielskian` with the `r = 1` (`2`-layer) case of
`TruthMines.MycielskiHaemers.mycielski`. -/
def mycielskianIsoMycielskiOne {V : Type} (G : SimpleGraph V) :
    mycielskian G ≃g TruthMines.MycielskiHaemers.mycielski G 1 where
  toEquiv :=
    { toFun := fun
        | Sum.inl v => some (1, v)
        | Sum.inr (Sum.inl v) => some (0, v)
        | Sum.inr (Sum.inr ()) => none
      invFun := fun
        | none => Sum.inr (Sum.inr ())
        | some (i, v) => if i.1 = 0 then Sum.inr (Sum.inl v) else Sum.inl v
      left_inv := by
        rintro (v | (v | ⟨⟩)) <;> rfl
      right_inv := by
        rintro (_ | ⟨i, v⟩)
        · rfl
        · fin_cases i <;> rfl }
  map_rel_iff' := by
    rintro (u | (u | ⟨⟩)) (v | (v | ⟨⟩)) <;>
      simp [mycielskian, TruthMines.MycielskiHaemers.mycielski]

/-- Parity-folding homomorphism `TruthMines.MycielskiHaemers.mycielski G (2s + 1) →g mycielskian G`:
apex `none ↦ z`, even layers `2t` (including layer `0` touching `none`) `↦ Y`, and odd layers
`2t + 1` (including bottom layer `2s + 1` inducing `G`) `↦ X`. -/
def mycielskiOddConeHomToMycielskian {V : Type} (G : SimpleGraph V) (s : ℕ) :
    TruthMines.MycielskiHaemers.mycielski G (2 * s + 1) →g mycielskian G where
  toFun
    | none => Sum.inr (Sum.inr ())
    | some (i, v) => if i.1 % 2 = 0 then Sum.inr (Sum.inl v) else Sum.inl v
  map_rel' := by
    rintro (_ | ⟨i, u⟩) (_ | ⟨j, v⟩) hadj
    · exact False.elim hadj
    · change j.1 = 0 at hadj
      simp [hadj, mycielskian]
    · change i.1 = 0 at hadj
      simp [hadj, mycielskian]
    · rcases hadj with ⟨huv, hij⟩
      rcases hij with h1 | h2 | ⟨hr1, hr2⟩
      · by_cases hi_even : i.1 % 2 = 0
        · have hj_odd : j.1 % 2 ≠ 0 := by omega
          simp [hi_even, hj_odd, mycielskian, huv]
        · have hj_even : j.1 % 2 = 0 := by omega
          simp [hi_even, hj_even, mycielskian, huv]
      · by_cases hi_even : i.1 % 2 = 0
        · have hj_odd : j.1 % 2 ≠ 0 := by omega
          simp [hi_even, hj_odd, mycielskian, huv]
        · have hj_even : j.1 % 2 = 0 := by omega
          simp [hi_even, hj_even, mycielskian, huv]
      · have hi_odd : i.1 % 2 ≠ 0 := by omega
        have hj_odd : j.1 % 2 ≠ 0 := by omega
        simp [hi_odd, hj_odd, mycielskian, huv]

/-- Every odd-cone generalized cycle Mycielskian `M_{2s+2}(C_m)` (`s ≥ 0, m ≥ 4`) is triangle-free. -/
theorem mycielski_oddCone_cycleGraph_cliqueFree_three (s m : ℕ) (hm : 4 ≤ m) :
    (TruthMines.MycielskiHaemers.mycielski (SimpleGraph.cycleGraph m) (2 * s + 1)).CliqueFree 3 :=
  cliqueFree_three_of_hom (mycielskiOddConeHomToMycielskian (SimpleGraph.cycleGraph m) s)
    (mycielskian_cycleGraph_cliqueFree_three_of_four_le m hm)

/-- Helper: in `C_m` (`m ≥ 3`), every vertex has degree `2`, so summing a constant `c` over
`C_m`-neighbors of `u` yields `2 * c`. -/
private lemma sum_cycleGraph_adj_const {m : ℕ} (hm : 3 ≤ m) (u : Fin m) (c : ℝ) :
    (∑ v : Fin m, if (SimpleGraph.cycleGraph m).Adj u v then c else 0) = 2 * c := by
  have hmatch := (mycielskianCycleWeights_isFractionalPerfectMatching m hm).2.2.2
    (Sum.inr (Sum.inl u))
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, mycielskianCycleWeights,
    Finset.sum_const_zero] at hmatch
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hfac : ∀ a : ℝ,
      (∑ v : Fin m, if (SimpleGraph.cycleGraph m).Adj u v then a else 0) =
        a * (∑ v : Fin m, if (SimpleGraph.cycleGraph m).Adj u v then (1 : ℝ) else 0) := by
    intro a
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  rw [hfac (((m : ℝ) - 1) / (2 * (m : ℝ)))] at hmatch
  have htwo : (∑ v : Fin m, if (SimpleGraph.cycleGraph m).Adj u v then (1 : ℝ) else 0) = 2 := by
    have hmul : (((m : ℝ) - 1) / (2 * (m : ℝ))) *
        ((∑ v : Fin m, if (SimpleGraph.cycleGraph m).Adj u v then (1 : ℝ) else 0) - 2) = 0 := by
      field_simp [hm_ne] at hmatch ⊢
      linarith
    rcases mul_eq_zero.mp hmul with h0 | h0
    · exfalso
      have hden_ne : (2 * (m : ℝ)) ≠ 0 := by positivity
      exact hm1_ne ((div_eq_zero_iff.mp h0).resolve_right hden_ne)
    · linarith
  rw [hfac c, htwo]
  ring

/-- Explicit alternating-layer symmetric fractional perfect matching on the odd-cone generalized
Mycielskian `TruthMines.MycielskiHaemers.mycielski (SimpleGraph.cycleGraph m) (2s + 1)` (`m ≥ 3`):
- `1 / m` on apex-to-layer-`0` edges,
- `(m - 1) / (2m)` between layers `2t` and `2t + 1` (`0 ≤ t ≤ s`),
- `1 / (2m)` between layers `2t + 1` and `2t + 2` (`0 ≤ t < s`) and within bottom layer `2s + 1`. -/
noncomputable def mycielskiOddConeCycleWeights (s m : ℕ) :
    Option (Fin (2 * s + 2) × Fin m) → Option (Fin (2 * s + 2) × Fin m) → ℝ
  | none, none => 0
  | none, some (j, _) => if j.1 = 0 then (1 : ℝ) / (m : ℝ) else 0
  | some (i, _), none => if i.1 = 0 then (1 : ℝ) / (m : ℝ) else 0
  | some (i, u), some (j, v) =>
      @ite ℝ ((SimpleGraph.cycleGraph m).Adj u v) (Classical.propDecidable _)
        (if (i.1 + 1 = j.1 ∧ i.1 % 2 = 0) ∨ (j.1 + 1 = i.1 ∧ j.1 % 2 = 0) then
          ((m : ℝ) - 1) / (2 * (m : ℝ))
        else if (i.1 + 1 = j.1 ∧ i.1 % 2 = 1) ∨ (j.1 + 1 = i.1 ∧ j.1 % 2 = 1) ∨
            (i.1 = 2 * s + 1 ∧ j.1 = 2 * s + 1) then
          (1 : ℝ) / (2 * (m : ℝ))
        else 0)
        0

theorem mycielskiOddConeCycleWeights_isFractionalPerfectMatching
    (s m : ℕ) (hm : 3 ≤ m) :
    IsFractionalPerfectMatching
      (TruthMines.MycielskiHaemers.mycielski (SimpleGraph.cycleGraph m) (2 * s + 1))
      (mycielskiOddConeCycleWeights s m) := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hm1_nn : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- nonneg
    rintro (_ | ⟨i, u⟩) (_ | ⟨j, v⟩) <;> dsimp only [mycielskiOddConeCycleWeights]
    · norm_num
    · split_ifs <;> positivity
    · split_ifs <;> positivity
    · split_ifs <;> positivity
  · -- support in edges
    rintro (_ | ⟨i, u⟩) (_ | ⟨j, v⟩) hnz <;>
      dsimp only [mycielskiOddConeCycleWeights] at hnz
    · exact absurd rfl hnz
    · by_cases hj0 : j.1 = 0
      · exact hj0
      · simp [hj0] at hnz
    · by_cases hi0 : i.1 = 0
      · exact hi0
      · simp [hi0] at hnz
    · by_cases hadj : (SimpleGraph.cycleGraph m).Adj u v
      · simp only [hadj, ↓reduceIte] at hnz
        refine ⟨hadj, ?_⟩
        by_cases hc1 : (i.1 + 1 = j.1 ∧ i.1 % 2 = 0) ∨ (j.1 + 1 = i.1 ∧ j.1 % 2 = 0)
        · rcases hc1 with ⟨h, _⟩ | ⟨h, _⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · simp only [hc1, ↓reduceIte] at hnz
          by_cases hc2 : (i.1 + 1 = j.1 ∧ i.1 % 2 = 1) ∨ (j.1 + 1 = i.1 ∧ j.1 % 2 = 1) ∨
              (i.1 = 2 * s + 1 ∧ j.1 = 2 * s + 1)
          · rcases hc2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h1, h2⟩
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr ⟨h1, h2⟩)
          · simp [hc2] at hnz
      · simp [hadj] at hnz
  · -- symmetric
    rintro (_ | ⟨i, u⟩) (_ | ⟨j, v⟩) <;> dsimp only [mycielskiOddConeCycleWeights]
    by_cases hadj : (SimpleGraph.cycleGraph m).Adj u v
    · simp only [hadj, hadj.symm, ↓reduceIte]
      have hiff1 : ((i.1 + 1 = j.1 ∧ i.1 % 2 = 0) ∨ (j.1 + 1 = i.1 ∧ j.1 % 2 = 0)) ↔
          ((j.1 + 1 = i.1 ∧ j.1 % 2 = 0) ∨ (i.1 + 1 = j.1 ∧ i.1 % 2 = 0)) := or_comm
      have hiff2 : ((i.1 + 1 = j.1 ∧ i.1 % 2 = 1) ∨ (j.1 + 1 = i.1 ∧ j.1 % 2 = 1) ∨
            (i.1 = 2 * s + 1 ∧ j.1 = 2 * s + 1)) ↔
          ((j.1 + 1 = i.1 ∧ j.1 % 2 = 1) ∨ (i.1 + 1 = j.1 ∧ i.1 % 2 = 1) ∨
            (j.1 = 2 * s + 1 ∧ i.1 = 2 * s + 1)) := by
        tauto
      by_cases h1 : (i.1 + 1 = j.1 ∧ i.1 % 2 = 0) ∨ (j.1 + 1 = i.1 ∧ j.1 % 2 = 0)
      · have h1' := hiff1.mp h1
        simp [h1, h1']
      · have h1' : ¬ ((j.1 + 1 = i.1 ∧ j.1 % 2 = 0) ∨ (i.1 + 1 = j.1 ∧ i.1 % 2 = 0)) :=
          fun h => h1 (hiff1.mpr h)
        by_cases h2 : (i.1 + 1 = j.1 ∧ i.1 % 2 = 1) ∨ (j.1 + 1 = i.1 ∧ j.1 % 2 = 1) ∨
            (i.1 = 2 * s + 1 ∧ j.1 = 2 * s + 1)
        · have h2' := hiff2.mp h2
          simp [h1, h1', h2, h2']
        · have h2' : ¬ ((j.1 + 1 = i.1 ∧ j.1 % 2 = 1) ∨ (i.1 + 1 = j.1 ∧ i.1 % 2 = 1) ∨
              (j.1 = 2 * s + 1 ∧ i.1 = 2 * s + 1)) := fun h => h2 (hiff2.mpr h)
          simp [h1, h1', h2, h2']
    · have hnot : ¬ (SimpleGraph.cycleGraph m).Adj v u := fun h => hadj h.symm
      simp [hadj, hnot]
  · -- vertex sum = 1
    rintro (_ | ⟨i, u⟩)
    · -- apex `none`
      rw [Fintype.sum_option, Fintype.sum_prod_type]
      dsimp only [mycielskiOddConeCycleWeights]
      rw [zero_add]
      let j₀ : Fin (2 * s + 2) := ⟨0, by omega⟩
      rw [Finset.sum_eq_single j₀]
      · simp [j₀, hm_ne]
      · intro j _ hne
        have hj0 : j.1 ≠ 0 := fun h => hne (Fin.ext h)
        simp [hj0]
      · simp
    · -- layer vertex `(i, u)`
      rw [Fintype.sum_option, Fintype.sum_prod_type]
      have hlayer : ∀ j : Fin (2 * s + 2),
          (∑ v : Fin m, mycielskiOddConeCycleWeights s m (some (i, u)) (some (j, v))) =
            if (i.1 + 1 = j.1 ∧ i.1 % 2 = 0) ∨ (j.1 + 1 = i.1 ∧ j.1 % 2 = 0) then
              ((m : ℝ) - 1) / (m : ℝ)
            else if (i.1 + 1 = j.1 ∧ i.1 % 2 = 1) ∨ (j.1 + 1 = i.1 ∧ j.1 % 2 = 1) ∨
                (i.1 = 2 * s + 1 ∧ j.1 = 2 * s + 1) then
              (1 : ℝ) / (m : ℝ)
            else 0 := by
        intro j
        dsimp only [mycielskiOddConeCycleWeights]
        by_cases h1 : (i.1 + 1 = j.1 ∧ i.1 % 2 = 0) ∨ (j.1 + 1 = i.1 ∧ j.1 % 2 = 0)
        · simp only [h1, ↓reduceIte]
          rw [sum_cycleGraph_adj_const hm u (((m : ℝ) - 1) / (2 * (m : ℝ)))]
          field_simp [hm_ne]
        · by_cases h2 : (i.1 + 1 = j.1 ∧ i.1 % 2 = 1) ∨ (j.1 + 1 = i.1 ∧ j.1 % 2 = 1) ∨
              (i.1 = 2 * s + 1 ∧ j.1 = 2 * s + 1)
          · simp only [h1, h2, ↓reduceIte]
            rw [sum_cycleGraph_adj_const hm u ((1 : ℝ) / (2 * (m : ℝ)))]
            field_simp [hm_ne]
          · simp [h1, h2]
      simp_rw [hlayer]
      dsimp only [mycielskiOddConeCycleWeights]
      have hi_lt := i.2
      by_cases hi0 : i.1 = 0
      · -- top layer `i = 0`
        simp only [hi0, ↓reduceIte]
        let j₁ : Fin (2 * s + 2) := ⟨1, by omega⟩
        rw [Finset.sum_eq_single j₁]
        · simp [j₁]
          field_simp [hm_ne]; ring
        · intro j _ hne
          have hj1 : 1 ≠ j.1 := fun h => hne (Fin.ext h.symm)
          simp [hj1]
        · simp
      · simp only [hi0, ↓reduceIte, zero_add]
        by_cases hi_last : i.1 = 2 * s + 1
        · -- bottom layer `i = 2s + 1`
          let j_prev : Fin (2 * s + 2) := ⟨2 * s, by omega⟩
          let j_self : Fin (2 * s + 2) := ⟨2 * s + 1, by omega⟩
          have hne_ps : j_prev ≠ j_self := by
            intro h; have := congrArg Fin.val h; dsimp [j_prev, j_self] at this; omega
          have hsub_sum : ∀ f : Fin (2 * s + 2) → ℝ,
              (∀ j, j ≠ j_prev → j ≠ j_self → f j = 0) →
              ∑ j : Fin (2 * s + 2), f j = f j_prev + f j_self := by
            intro f hzero
            rw [← Finset.sum_subset (show ({j_prev, j_self} : Finset _) ⊆ Finset.univ from
              Finset.subset_univ _)]
            · exact Finset.sum_pair hne_ps
            · intro j _ hj
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
              exact hzero j hj.1 hj.2
          rw [hsub_sum]
          · have hp1 : ((i.1 + 1 = j_prev.1 ∧ i.1 % 2 = 0) ∨
                (j_prev.1 + 1 = i.1 ∧ j_prev.1 % 2 = 0)) := by
              right; dsimp [j_prev]; omega
            have hs1 : ¬ ((i.1 + 1 = j_self.1 ∧ i.1 % 2 = 0) ∨
                (j_self.1 + 1 = i.1 ∧ j_self.1 % 2 = 0)) := by
              dsimp [j_self]; omega
            have hs2 : ((i.1 + 1 = j_self.1 ∧ i.1 % 2 = 1) ∨
                (j_self.1 + 1 = i.1 ∧ j_self.1 % 2 = 1) ∨
                (i.1 = 2 * s + 1 ∧ j_self.1 = 2 * s + 1)) := by
              exact Or.inr (Or.inr ⟨hi_last, rfl⟩)
            simp only [hp1, hs1, hs2, ↓reduceIte]
            field_simp [hm_ne]; ring
          · intro j h1 h2
            have hj_np : j.1 ≠ 2 * s := fun h => h1 (Fin.ext h)
            have hj_ns : j.1 ≠ 2 * s + 1 := fun h => h2 (Fin.ext h)
            have hf1 : ¬ ((i.1 + 1 = j.1 ∧ i.1 % 2 = 0) ∨ (j.1 + 1 = i.1 ∧ j.1 % 2 = 0)) := by
              omega
            have hf2 : ¬ ((i.1 + 1 = j.1 ∧ i.1 % 2 = 1) ∨ (j.1 + 1 = i.1 ∧ j.1 % 2 = 1) ∨
                (i.1 = 2 * s + 1 ∧ j.1 = 2 * s + 1)) := by
              omega
            simp [hf1, hf2]
        · -- interior layer `0 < i.1 < 2s + 1`
          let j_prev : Fin (2 * s + 2) := ⟨i.1 - 1, by omega⟩
          let j_next : Fin (2 * s + 2) := ⟨i.1 + 1, by omega⟩
          have hne_pn : j_prev ≠ j_next := by
            intro h; have := congrArg Fin.val h; dsimp [j_prev, j_next] at this; omega
          have hsub_sum : ∀ f : Fin (2 * s + 2) → ℝ,
              (∀ j, j ≠ j_prev → j ≠ j_next → f j = 0) →
              ∑ j : Fin (2 * s + 2), f j = f j_prev + f j_next := by
            intro f hzero
            rw [← Finset.sum_subset (show ({j_prev, j_next} : Finset _) ⊆ Finset.univ from
              Finset.subset_univ _)]
            · exact Finset.sum_pair hne_pn
            · intro j _ hj
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
              exact hzero j hj.1 hj.2
          rw [hsub_sum]
          · by_cases hi_even : i.1 % 2 = 0
            · have hp1 : ¬ ((i.1 + 1 = j_prev.1 ∧ i.1 % 2 = 0) ∨
                  (j_prev.1 + 1 = i.1 ∧ j_prev.1 % 2 = 0)) := by dsimp [j_prev]; omega
              have hp2 : ((i.1 + 1 = j_prev.1 ∧ i.1 % 2 = 1) ∨
                  (j_prev.1 + 1 = i.1 ∧ j_prev.1 % 2 = 1) ∨
                  (i.1 = 2 * s + 1 ∧ j_prev.1 = 2 * s + 1)) := by
                right; left; dsimp [j_prev]; omega
              have hn1 : ((i.1 + 1 = j_next.1 ∧ i.1 % 2 = 0) ∨
                  (j_next.1 + 1 = i.1 ∧ j_next.1 % 2 = 0)) := by
                left; dsimp [j_next]; omega
              simp only [hp1, hp2, hn1, ↓reduceIte]
              field_simp [hm_ne]; ring
            · have hp1 : ((i.1 + 1 = j_prev.1 ∧ i.1 % 2 = 0) ∨
                  (j_prev.1 + 1 = i.1 ∧ j_prev.1 % 2 = 0)) := by
                right; dsimp [j_prev]; omega
              have hn1 : ¬ ((i.1 + 1 = j_next.1 ∧ i.1 % 2 = 0) ∨
                  (j_next.1 + 1 = i.1 ∧ j_next.1 % 2 = 0)) := by dsimp [j_next]; omega
              have hn2 : ((i.1 + 1 = j_next.1 ∧ i.1 % 2 = 1) ∨
                  (j_next.1 + 1 = i.1 ∧ j_next.1 % 2 = 1) ∨
                  (i.1 = 2 * s + 1 ∧ j_next.1 = 2 * s + 1)) := by
                left; dsimp [j_next]; omega
              simp only [hp1, hn1, hn2, ↓reduceIte]
              field_simp [hm_ne]; ring
          · intro j h1 h2
            have hj_np : j.1 ≠ i.1 - 1 := fun h => h1 (Fin.ext h)
            have hj_nn : j.1 ≠ i.1 + 1 := fun h => h2 (Fin.ext h)
            have hf1 : ¬ ((i.1 + 1 = j.1 ∧ i.1 % 2 = 0) ∨ (j.1 + 1 = i.1 ∧ j.1 % 2 = 0)) := by
              omega
            have hf2 : ¬ ((i.1 + 1 = j.1 ∧ i.1 % 2 = 1) ∨ (j.1 + 1 = i.1 ∧ j.1 % 2 = 1) ∨
                (i.1 = 2 * s + 1 ∧ j.1 = 2 * s + 1)) := by
              omega
            simp [hf1, hf2]

/-- **Exact Auxiliary-Factor Capacity of All Odd-Cone Generalized Cycle Mycielskians
`M_{2s+2}(C_m)` (`∀ s ≥ 0, ∀ m ≥ 4`)**:
`Λ(M_{2s+2}(C_m)) = ((2s + 2)m + 1) / 2`. -/
theorem mycielski_oddCone_cycleGraph_auxiliaryFactor_eq (s m : ℕ) (hm : 4 ≤ m) :
    auxiliaryFactor
      (TruthMines.MycielskiHaemers.mycielski (SimpleGraph.cycleGraph m) (2 * s + 1)) =
      (((2 * s + 2 : ℕ) : ℝ) * (m : ℝ) + 1) / 2 := by
  have hcard : (Fintype.card (Option (Fin (2 * s + 2) × Fin m)) : ℝ) / 2 =
      (((2 * s + 2 : ℕ) : ℝ) * (m : ℝ) + 1) / 2 := by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Nat.cast_add,
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [← hcard]
  have hw := mycielskiOddConeCycleWeights_isFractionalPerfectMatching s m (by omega)
  let φ_fold := mycielskiOddConeHomToMycielskian (SimpleGraph.cycleGraph m) s
  by_cases hm6 : 6 ≤ m
  · let e := mycielskianCycleSplitEquiv m
    let ψ : mycielskian (SimpleGraph.cycleGraph m) →g
        (mycielskian (SimpleGraph.cycleGraph m)).comap e.symm :=
      { toFun := e
        map_rel' := fun {_ _} h => by simpa [SimpleGraph.comap_adj] using h }
    exact le_antisymm
      (auxiliaryFactor_le_half_card_of_fractionalPerfectMatching _ hw)
      (auxiliaryFactor_ge_half_of_hom_monoCrossSplit (ψ.comp φ_fold)
        (mycielskianCycleMonoCrossSplitCert m hm6))
  · have hm45 : m = 4 ∨ m = 5 := by omega
    rcases hm45 with rfl | rfl
    · exact auxiliaryFactor_eq_half_card_of_hom_lexProd_fit_fractionalPerfectMatching
        (homMycielskianFourToGrotzsch.comp φ_fold) 1
        (fun k _ => ⟨11 * k + 1, ⟨grotzsch_lexProd_orderedFit k⟩⟩) hw
    · exact auxiliaryFactor_eq_half_card_of_hom_lexProd_fit_fractionalPerfectMatching
        φ_fold 1
        (fun k _ => ⟨11 * k + 1, ⟨grotzsch_lexProd_orderedFit k⟩⟩) hw

/-- **Exact Auxiliary-Factor Multiplicativity on All Odd-Cone Generalized Cycle Mycielskians
`M_{2s+2}(C_m)` (`∀ s ≥ 0, ∀ m ≥ 4`)**:
`Λ(M_{2s+2}(C_m)) = α_f(M_{2s+2}(C_m))`. -/
theorem mycielski_oddCone_cycleGraph_auxiliaryFactor_eq_fractionalIndependenceNumber
    (s m : ℕ) (hm : 4 ≤ m) :
    auxiliaryFactor
      (TruthMines.MycielskiHaemers.mycielski (SimpleGraph.cycleGraph m) (2 * s + 1)) =
      fractionalIndependenceNumber
        (TruthMines.MycielskiHaemers.mycielski (SimpleGraph.cycleGraph m) (2 * s + 1)) := by
  have hw := mycielskiOddConeCycleWeights_isFractionalPerfectMatching s m (by omega)
  have htf := mycielski_oddCone_cycleGraph_cliqueFree_three s m hm
  rw [mycielski_oddCone_cycleGraph_auxiliaryFactor_eq s m hm,
      fractionalIndependenceNumber_eq_half_card_of_cliqueFree_fractionalPerfectMatching _ htf hw]
  simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Nat.cast_add,
    Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  ring

/-- Every odd-cone generalized Mycielskian `M_{2s+2}(C_{2k+1})` (`s ≥ 0, k ≥ 1`) is `4`-colorable
(via pullback along `mycielskiOddConeHomToMycielskian`). -/
theorem mycielski_oddCone_odd_cycleGraph_colorable_four (s k : ℕ) (hk : 1 ≤ k) :
    (TruthMines.MycielskiHaemers.mycielski
      (SimpleGraph.cycleGraph (2 * k + 1)) (2 * s + 1)).Colorable 4 := by
  obtain ⟨c⟩ := (mycielskian_odd_cycleGraph_fourChromatic k hk).1
  exact ⟨c.comp (mycielskiOddConeHomToMycielskian (SimpleGraph.cycleGraph (2 * k + 1)) s)⟩

/-- At `s = 0` (`r = 1`), `TruthMines.MycielskiHaemers.mycielski (SimpleGraph.cycleGraph (2k+1)) 1`
is not `3`-colorable for any `k ≥ 1` (transported along `mycielskianIsoMycielskiOne`; general
non-`3`-colorability for `s ≥ 1` holds classically by Stiebitz 1985 and Tardif 2001). -/
theorem mycielski_one_odd_cycleGraph_not_colorable_three (k : ℕ) (hk : 1 ≤ k) :
    ¬ (TruthMines.MycielskiHaemers.mycielski
      (SimpleGraph.cycleGraph (2 * k + 1)) 1).Colorable 3 := by
  rintro ⟨c⟩
  let iso := mycielskianIsoMycielskiOne (SimpleGraph.cycleGraph (2 * k + 1))
  let φ : mycielskian (SimpleGraph.cycleGraph (2 * k + 1)) →g
      TruthMines.MycielskiHaemers.mycielski (SimpleGraph.cycleGraph (2 * k + 1)) 1 :=
    { toFun := iso
      map_rel' := fun {_ _} h => iso.map_rel_iff.mpr h }
  exact (mycielskian_odd_cycleGraph_fourChromatic k hk).2 ⟨c.comp φ⟩

end OddConeGeneralizedMycielskian

end TruthMines.ShannonCapacityComputability
