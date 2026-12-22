module

public import Mathlib.Data.Nat.Log
public import TruthMines.FullBasisFormulaDegree.ProbabilisticDegree
public import TruthMines.FullBasisFormulaDegree.UniformDegreeError

/-!
# Unconditional Super-Quadratic `B₂`-Formula Depth-3 (`SUM ∘ MOD₂ ∘ AND`) Reduction and Correlation Bounds

Whereas De Morgan formulas enjoy shrinkage exponent `Γ = 2` (Håstad 1998; Tal 2014) and sublinear
`ℝ`-approximate degree `O(√s)` (Reichardt 2011), full-binary-basis (`B₂`) formulas compute parity
in linear leaf size and therefore have shrinkage exponent `Γ = 1` and linear `ℝ`-approximate degree
`Θ(s)`, blocking both random-restriction arguments above Nechiporuk's `Ω(n² / log n)` (`n^(2-o(1))`)
lower-bound barrier (Nechiporuk 1966; Seto–Tamaki 2013 for `s ≤ n^(2-ε)`) and Reichardt's
`O(√s)` `ℝ`-polynomial top-formula reduction used for conditional super-cubic De Morgan depth
reduction in Golovnev–Kulikov–Williams (*ITCS 2021*, Theorem 3.4).

As a direct application of our upgraded sublinear `𝔽₂`-probabilistic degree bound
`D^{𝔽₂}_{1/8}(G) ≤ 2 · |G|^(14/15)` (`B2Formula.probDegree_one_eighth_le_pow_14_15`, improving
`D^{𝔽₂}_{1/8}(G) ≤ 2^(1/8) |G|^(79/80)`), combining heavy-cut decomposition (`cutB2_functions`),
odd-majority amplification (`amplify`), Boolean Walsh–Fourier character expansion on `{0, 1}^K`,
and finite-product Hoeffding derandomization (`hoeffding_count`), we establish:

1. **Non-asymptotic depth-3 `SUM ∘ MOD₂ ∘ AND` reduction
   (`B2Formula.exists_paritySumApprox_of_cut_pow_14_15`)**:
   for every `B₂`-formula `F` on `n` variables, every cut threshold `t > 1/2`, and every majority
   parameter `u` satisfying `12 K ≤ 2^(u+2)` (where `1 ≤ K ≤ max 1 (6 |F| / t)`), `F` admits a
   deterministic uniform `±1/3` `{±1}`-approximation (hence `±1/6` `{0, 1}`-approximation) by
   `50 (n + 1) 2^K` parity-of-AND characters `(-1)^{q_k(x)}` of `𝔽₂`-degree at most
   `(2u + 1) · 2 · (2t)^(14/15)` and total `ℓ₁`-weight at most `2^(K/2)`.
2. **Non-asymptotic low-degree `𝔽₂`-polynomial Walsh correlation bound
   (`B2Formula.exists_f2PolyCorrelation_of_cut_pow_14_15`)**: under the same hypotheses, there exists
   an `𝔽₂`-polynomial `q` of total degree at most `(2u + 1) · 2 · (2t)^(14/15)` with
   `f2PolyCorrelation F.eval q ≥ (2 / 3) / 2^(K/2)`.
3. **Unconditional super-quadratic `B₂`-formula depth-3 reduction and correlation lower-bound
   criterion (`B2Formula.superquadratic_paritySumApprox_pow_14_15`,
   `B2Formula.superquadratic_f2PolyCorrelation_pow_14_15`,
   `B2Formula.superquadratic_size_gt_of_low_f2PolyCorrelation_pow_14_15`)**: for **every** exponent
   `0 ≤ α < 1 / 14` (expanding the `0 ≤ α < 1 / 79` super-quadratic regime by a factor of
   `79 / 14 > 5.64×`, e.g. up to `s ≤ n^(2.071)`), with explicit sublinear saving
   `γ = (1 / 14 - α) / 60 > 0`, every `n ≥ superquadThreshold14 α` and every `B₂`-formula `F` on
   `n` variables of size `|F| ≤ n^(2 + α)` has:
   - a uniform `±1/3` depth-3 `SUM ∘ MOD₂ ∘ AND` representation with at most `2^(n^(1-γ))` terms,
     `ℓ₁`-weight at most `2^(n^(1-γ))`, and `𝔽₂`-degree at most `n^(1-γ)`, and
   - Walsh correlation at least `2^(-n^(1-γ))` with some `𝔽₂`-polynomial of degree `≤ n^(1-γ)`
     (yielding super-quadratic `B₂`-formula size lower bounds `|F| > n^(2 + α)` from correlation
     bounds, beyond Nechiporuk's `Ω(n² / log n)` lower-bound barrier).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace TruthMines.FullBasisFormulaDegree

open MvPolynomial Finset Classical
open TruthMines.Core.ProbabilisticPolynomials

/-! ### Exact Boolean Walsh–Fourier expansion and `ℓ₁` spectral norm bound on `{0, 1}^K` -/

section WalshFourier

/-- Walsh character `χ_S(y) = ∏_{r ∈ S} (-1)^{y_r}` on `Fin K → Bool`. -/
def walshChar {K : ℕ} (S : Finset (Fin K)) (y : Fin K → Bool) : ℝ :=
  ∏ r ∈ S, boolSign (y r)

/-- Walsh–Fourier coefficient `Ĥ(S) = 2^(-K) ∑_{y ∈ {0,1}^K} (-1)^{H(y)} χ_S(y)`. -/
noncomputable def walshCoeff {K : ℕ} (H : (Fin K → Bool) → Bool) (S : Finset (Fin K)) : ℝ :=
  (∑ y : Fin K → Bool, boolSign (H y) * walshChar S y) / (2 ^ K : ℝ)

private lemma sum_powerset_prod_eq_prod_one_add {α : Type} [DecidableEq α]
    (s : Finset α) (f : α → ℝ) :
    ∑ T ∈ s.powerset, ∏ r ∈ T, f r = ∏ r ∈ s, (1 + f r) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.prod_insert ha, ← ih]
    · have himg : ∑ T ∈ s.powerset.image (insert a), ∏ r ∈ T, f r =
          f a * ∑ T ∈ s.powerset, ∏ r ∈ T, f r := by
        rw [Finset.sum_image]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun T hT => ?_
          have haT : a ∉ T := fun hmem => ha ((Finset.mem_powerset.mp hT) hmem)
          rw [Finset.prod_insert haT]
        · intro T₁ hT₁ T₂ hT₂ heq
          have ha₁ : a ∉ T₁ := fun hmem => ha ((Finset.mem_powerset.mp hT₁) hmem)
          have ha₂ : a ∉ T₂ := fun hmem => ha ((Finset.mem_powerset.mp hT₂) hmem)
          have h1 : (insert a T₁).erase a = T₁ := Finset.erase_insert ha₁
          have h2 : (insert a T₂).erase a = T₂ := Finset.erase_insert ha₂
          rw [← h1, ← h2, heq]
      rw [himg]
      ring
    · rw [Finset.disjoint_left]
      intro T hT₁ hT₂
      rcases Finset.mem_image.mp hT₂ with ⟨U, _, rfl⟩
      exact ha ((Finset.mem_powerset.mp hT₁) (Finset.mem_insert_self a U))

lemma sum_walshChar_mul {K : ℕ} (y z : Fin K → Bool) :
    ∑ S : Finset (Fin K), walshChar S y * walshChar S z =
      if z = y then (2 ^ K : ℝ) else 0 := by
  have hrew : ∑ S : Finset (Fin K), walshChar S y * walshChar S z =
      ∑ S ∈ (univ : Finset (Fin K)).powerset, ∏ r ∈ S, (boolSign (y r) * boolSign (z r)) := by
    rw [show (univ : Finset (Finset (Fin K))) = (univ : Finset (Fin K)).powerset by ext S; simp]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [walshChar, ← Finset.prod_mul_distrib]
  rw [hrew, sum_powerset_prod_eq_prod_one_add]
  by_cases hzy : z = y
  · subst hzy
    rw [ite_eq_left rfl]
    have hsq : ∀ r : Fin K, 1 + boolSign (z r) * boolSign (z r) = (2 : ℝ) := by
      intro r; rw [boolSign_sq]; norm_num
    simp [hsq]
  · rw [ite_eq_right hzy]
    have hex : ∃ r : Fin K, z r ≠ y r := by
      by_contra hall
      apply hzy
      funext r
      by_contra hne
      exact hall ⟨r, hne⟩
    rcases hex with ⟨r₀, hr₀⟩
    refine Finset.prod_eq_zero (mem_univ r₀) ?_
    cases hy : y r₀ <;> cases hz : z r₀ <;> simp_all [boolSign]

/-- Exact Boolean Walsh–Fourier inversion on `{0, 1}^K`. -/
lemma walsh_inversion {K : ℕ} (H : (Fin K → Bool) → Bool) (y : Fin K → Bool) :
    ∑ S : Finset (Fin K), walshCoeff H S * walshChar S y = boolSign (H y) := by
  have h2K : (2 ^ K : ℝ) ≠ 0 := by positivity
  unfold walshCoeff
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ z : Fin K → Bool,
      ∑ x : Finset (Fin K), boolSign (H z) * walshChar x z * walshChar x y =
        boolSign (H z) * ∑ x : Finset (Fin K), walshChar x y * walshChar x z := by
    intro z
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    ring
  simp_rw [hinner, sum_walshChar_mul, mul_ite, mul_zero]
  simp [h2K]

/-- Parseval's identity `∑_S Ĥ(S)² = 1` for `{±1}`-valued Boolean functions on `{0, 1}^K`. -/
lemma walsh_parseval {K : ℕ} (H : (Fin K → Bool) → Bool) :
    ∑ S : Finset (Fin K), (walshCoeff H S) ^ 2 = 1 := by
  have hcard : (Fintype.card (Fin K → Bool) : ℝ) = 2 ^ K := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]; push_cast; ring
  have h2K : (2 ^ K : ℝ) ≠ 0 := by positivity
  calc ∑ S : Finset (Fin K), (walshCoeff H S) ^ 2
      = ∑ S : Finset (Fin K), walshCoeff H S *
          ((∑ y : Fin K → Bool, boolSign (H y) * walshChar S y) / (2 ^ K : ℝ)) := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [sq]; rfl
    _ = (∑ y : Fin K → Bool, boolSign (H y) *
          (∑ S : Finset (Fin K), walshCoeff H S * walshChar S y)) / (2 ^ K : ℝ) := by
          simp_rw [mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
          rw [Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun y _ => ?_
          refine Finset.sum_congr rfl fun S _ => ?_
          ring
    _ = (∑ y : Fin K → Bool, boolSign (H y) * boolSign (H y)) / (2 ^ K : ℝ) := by
          simp_rw [walsh_inversion]
    _ = (∑ _y : Fin K → Bool, (1 : ℝ)) / (2 ^ K : ℝ) := by
          simp_rw [boolSign_sq]
    _ = 1 := by
          rw [Finset.sum_const, card_univ, nsmul_eq_mul, hcard, mul_one, div_self h2K]

/-- Spectral `ℓ₁` bound `∑_S |Ĥ(S)| ≤ 2^(K/2)` by Parseval and Cauchy–Schwarz. -/
lemma walsh_l1_le {K : ℕ} (H : (Fin K → Bool) → Bool) :
    ∑ S : Finset (Fin K), |walshCoeff H S| ≤ (2 : ℝ) ^ ((K : ℝ) / 2) := by
  set a : ℝ := (2 : ℝ) ^ (-(K : ℝ) / 2)
  have ha_pos : 0 < a := by positivity
  have ha_inv : a * (2 : ℝ) ^ ((K : ℝ) / 2) = 1 := by
    dsimp [a]
    rw [← Real.rpow_add (by norm_num)]
    have hz : -(K : ℝ) / 2 + (K : ℝ) / 2 = 0 := by ring
    rw [hz, Real.rpow_zero]
  have ha_sq : a ^ 2 * (2 ^ K : ℝ) = 1 := by
    have h1 : a ^ 2 = (2 : ℝ) ^ (-(K : ℝ)) := by
      dsimp [a]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    have h2 : (2 ^ K : ℝ) = (2 : ℝ) ^ (K : ℝ) := (Real.rpow_natCast 2 K).symm
    rw [h1, h2, ← Real.rpow_add (by norm_num)]
    norm_num
  have hcardS : (Fintype.card (Finset (Fin K)) : ℝ) = 2 ^ K := by
    rw [Fintype.card_finset, Fintype.card_fin]; push_cast; ring
  have hnonneg : 0 ≤ ∑ S : Finset (Fin K), (|walshCoeff H S| - a) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexpand : ∑ S : Finset (Fin K), (|walshCoeff H S| - a) ^ 2 =
      (∑ S : Finset (Fin K), (walshCoeff H S) ^ 2) -
        2 * a * (∑ S : Finset (Fin K), |walshCoeff H S|) +
        (2 ^ K : ℝ) * a ^ 2 := by
    have hterm : ∀ S : Finset (Fin K),
        (|walshCoeff H S| - a) ^ 2 =
          (walshCoeff H S) ^ 2 - 2 * a * |walshCoeff H S| + a ^ 2 := by
      intro S
      have hsq : |walshCoeff H S| ^ 2 = (walshCoeff H S) ^ 2 := sq_abs _
      linarith [show (|walshCoeff H S| - a) ^ 2 =
        |walshCoeff H S| ^ 2 - 2 * a * |walshCoeff H S| + a ^ 2 by ring]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, card_univ, nsmul_eq_mul, hcardS]
  rw [walsh_parseval, show (2 ^ K : ℝ) * a ^ 2 = 1 by linarith [ha_sq]] at hexpand
  have hmul : a * (∑ S : Finset (Fin K), |walshCoeff H S|) ≤ 1 := by linarith
  calc ∑ S : Finset (Fin K), |walshCoeff H S|
      = (a * ∑ S : Finset (Fin K), |walshCoeff H S|) * (2 : ℝ) ^ ((K : ℝ) / 2) := by
        calc ∑ S : Finset (Fin K), |walshCoeff H S|
            = 1 * ∑ S : Finset (Fin K), |walshCoeff H S| := (one_mul _).symm
          _ = (a * (2 : ℝ) ^ ((K : ℝ) / 2)) * ∑ S : Finset (Fin K), |walshCoeff H S| := by
              rw [ha_inv]
          _ = (a * ∑ S : Finset (Fin K), |walshCoeff H S|) * (2 : ℝ) ^ ((K : ℝ) / 2) := by ring
    _ ≤ 1 * (2 : ℝ) ^ ((K : ℝ) / 2) := by gcongr
    _ = (2 : ℝ) ^ ((K : ℝ) / 2) := one_mul _

end WalshFourier

/-! ### Non-asymptotic depth-3 `SUM ∘ MOD₂ ∘ AND` reduction and `𝔽₂` correlation bounds -/

/-- Maps `z : ZMod 2` to its corresponding `Bool` (`0 ↦ false`, `1 ↦ true`). -/
def zmod2ToBool (z : ZMod 2) : Bool := z.val == 1

private lemma bit_zmod2ToBool (z : ZMod 2) : bit (ZMod 2) (zmod2ToBool z) = z := by
  have hz : z.val < 2 := z.val_lt
  apply ZMod.val_injective
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  have hv0 : (0 : ZMod 2).val = 0 := rfl
  rcases (show z.val = 0 ∨ z.val = 1 by omega) with h | h <;>
    simp [zmod2ToBool, h, bit, hv0, hv1]

private lemma boolSign_zmod2ToBool (z : ZMod 2) : boolSign (zmod2ToBool z) = zmod2Sign z := by
  have hz : z.val < 2 := z.val_lt
  rcases (show z.val = 0 ∨ z.val = 1 by omega) with h | h <;>
    simp [zmod2ToBool, zmod2Sign, boolSign, h]

/-- Unconditional functional cut valid for *all* formula sizes `F.size ≥ 1` (without requiring
`t ≤ F.size`): produces `1 ≤ K ≤ max 1 (6 |F| / t)` subformulas of size `< 2t`. -/
theorem cutB2_any {n : ℕ} (t : ℝ) (ht : 1 / 2 < t) (F : B2Formula n) :
    ∃ (K : ℕ) (sub : Fin K → B2Formula n ⊕ Bool) (H : (Fin K → Bool) → Bool),
      0 < K ∧ (K : ℝ) ≤ max 1 (6 * (F.size : ℝ) / t) ∧
      (∀ r : Fin K, ∀ G, sub r = .inl G → (G.size : ℝ) < 2 * t) ∧
      (∀ x : Fin n → Bool, F.eval x = H (fun r => evalS (sub r) x)) := by
  have ht0 : 0 < t := by linarith
  by_cases hF : t ≤ (F.size : ℝ)
  · obtain ⟨K, sub, H, hK0, hKt, hsz, hev⟩ := cutB2_functions t ht F hF
    refine ⟨K, sub, H, hK0, ?_, hsz, hev⟩
    refine le_trans ?_ (le_max_right 1 _)
    rwa [le_div_iff₀ ht0]
  · have hlt : (F.size : ℝ) < t := lt_of_not_ge hF
    refine ⟨1, fun _ => .inl F, fun y => y 0, by omega, ?_, ?_, fun _ => rfl⟩
    · simp only [Nat.cast_one, le_max_iff, le_refl, true_or]
    · intro r G hG
      simp only [Sum.inl.injEq] at hG
      subst hG
      linarith

private lemma base_probPoly_F2_of_bound {n : ℕ} {c θ : ℝ} (hc : 0 ≤ c) (hθ : 0 ≤ θ)
    (hB : ∀ G : B2Formula n, ∃ P : ProbPoly (ZMod 2) n,
      P.Computes G.eval (1 / 8) ∧ (P.degree : ℝ) ≤ c * (G.size : ℝ) ^ θ)
    (t : ℝ) (ht : 0 < t)
    (s : B2Formula n ⊕ Bool) (hs : ∀ G, s = .inl G → (G.size : ℝ) < 2 * t) :
    ∃ P : ProbPoly (ZMod 2) n, P.Computes (evalS s) (1 / 8) ∧
      (P.degree : ℝ) ≤ c * (2 * t) ^ θ := by
  rcases s with G | b
  · obtain ⟨P, hP, hd⟩ := hB G
    refine ⟨P, hP, hd.trans ?_⟩
    have hle : (G.size : ℝ) ≤ 2 * t := (hs G rfl).le
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hle hθ) hc
  · refine ⟨ProbPoly.ofPoly (MvPolynomial.C (bit (ZMod 2) b)),
      ProbPoly.ofPoly_computes _ _ (fun x => by simp [evalS]) (by norm_num), ?_⟩
    rw [ProbPoly.ofPoly_degree, totalDegree_C]
    simp only [Nat.cast_zero]
    positivity

set_option maxHeartbeats 2000000 in
private theorem exists_paritySumApprox_of_cut_of_bound {n : ℕ} {c θ : ℝ}
    (hc : 0 ≤ c) (hθ : 0 ≤ θ)
    (hB : ∀ G : B2Formula n, ∃ P : ProbPoly (ZMod 2) n,
      P.Computes G.eval (1 / 8) ∧ (P.degree : ℝ) ≤ c * (G.size : ℝ) ^ θ)
    (F : B2Formula n) (t : ℝ) (ht : 1 / 2 < t) :
    ∃ K : ℕ, 0 < K ∧ (K : ℝ) ≤ max 1 (6 * (F.size : ℝ) / t) ∧
      ∀ u : ℕ, 12 * K ≤ 2 ^ (u + 2) →
        ∃ A : ParitySumApprox n,
          A.Approximates F.eval (1 / 3) ∧
          A.m = 50 * (n + 1) * 2 ^ K ∧
          (A.maxDegree : ℝ) ≤
            ((2 * u + 1 : ℕ) : ℝ) * c * (2 * t) ^ θ ∧
          A.l1Weight ≤ (2 : ℝ) ^ ((K : ℝ) / 2) := by
  have ht0 : 0 < t := by linarith
  obtain ⟨K, sub, H, hKpos, hKbound, hsubSz, hFeval⟩ := cutB2_any t ht F
  refine ⟨K, hKpos, hKbound, ?_⟩
  intro u hu
  set Dmax : ℝ := ((2 * u + 1 : ℕ) : ℝ) * c * (2 * t) ^ θ
  have hQ : ∀ r : Fin K, ∃ Q : ProbPoly (ZMod 2) n,
      Q.Computes (evalS (sub r)) (1 / (12 * (K : ℝ))) ∧ (Q.degree : ℝ) ≤ Dmax := by
    intro r
    obtain ⟨P0, hP0c, hP0d⟩ := base_probPoly_F2_of_bound hc hθ hB t ht0 (sub r) (hsubSz r)
    obtain ⟨Q, hQc, hQd⟩ := amplify P0 (evalS (sub r)) (1 / 8) (by norm_num) hP0c u
    refine ⟨Q, hQc.mono ?_, ?_⟩
    · have hpow : (2 : ℝ) ^ (2 * u + 1) * (1 / 8 : ℝ) ^ (u + 1) = 1 / (2 : ℝ) ^ (u + 2) := by
        have h8 : (1 / 8 : ℝ) ^ (u + 1) = 1 / ((2 : ℝ) ^ (2 * u + 1) * (2 : ℝ) ^ (u + 2)) := by
          rw [one_div, one_div, inv_pow, show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul, ← pow_add]
          congr 2; omega
        rw [h8]
        field_simp
      rw [hpow]
      have huR : (12 * (K : ℝ)) ≤ (2 : ℝ) ^ (u + 2) := by exact_mod_cast hu
      have hK0R : (0 : ℝ) < 12 * (K : ℝ) := by positivity
      exact one_div_le_one_div_of_le hK0R huR
    · calc (Q.degree : ℝ) ≤ ((2 * u + 1) * P0.degree : ℕ) := by exact_mod_cast hQd
        _ = ((2 * u + 1 : ℕ) : ℝ) * P0.degree := by push_cast; ring
        _ ≤ ((2 * u + 1 : ℕ) : ℝ) * (c * (2 * t) ^ θ) := by gcongr
        _ = Dmax := by dsimp [Dmax]; ring
  choose Q hQ using hQ
  -- Joint sample space over the K amplified polynomials
  let ΩJ : Type := ∀ r : Fin K, (Q r).Ω
  let ySample : ΩJ → (Fin n → Bool) → (Fin K → Bool) := fun ω x r =>
    zmod2ToBool (MvPolynomial.eval (fun i => bit (ZMod 2) (x i)) ((Q r).poly (ω r)))
  let badJ : (Fin n → Bool) → Finset ΩJ := fun x =>
    univ.filter fun ω => H (ySample ω x) ≠ F.eval x
  have hbadJ : ∀ x : Fin n → Bool, ((badJ x).card : ℝ) ≤ (1 / 12 : ℝ) * Fintype.card ΩJ := by
    intro x
    let Br : ∀ r : Fin K, Finset (Q r).Ω := fun r =>
      univ.filter fun ωr =>
        MvPolynomial.eval (fun i => bit (ZMod 2) (x i)) ((Q r).poly ωr) ≠
          bit (ZMod 2) (evalS (sub r) x)
    have hsub : badJ x ⊆ univ.biUnion fun r : Fin K => univ.filter fun ω : ΩJ => ω r ∈ Br r := by
      intro ω hω
      simp only [badJ, mem_filter, mem_univ, true_and] at hω
      by_contra hgood
      simp only [mem_biUnion, mem_univ, true_and, mem_filter, not_exists] at hgood
      apply hω
      rw [hFeval x]
      congr 1
      funext r
      have hr := hgood r
      simp only [Br, mem_filter, mem_univ, true_and, not_not] at hr
      dsimp only [ySample]
      rw [hr]
      cases evalS (sub r) x <;> rfl
    have hcard_le := (Finset.card_le_card hsub).trans
      (Finset.card_biUnion_le (s := univ) (t := fun r => univ.filter fun ω : ΩJ => ω r ∈ Br r))
    have hcoord : ∀ r : Fin K,
        ((univ.filter fun ω : ΩJ => ω r ∈ Br r).card : ℝ) ≤
          (1 / (12 * (K : ℝ))) * Fintype.card ΩJ := by
      intro r
      have e := card_filter_coord (Ω := fun i => (Q i).Ω) r (Br r)
      have eNat : (univ.filter fun ω : ΩJ => ω r ∈ Br r).card * Fintype.card (Q r).Ω =
          (Br r).card * Fintype.card ΩJ := by convert e
      have eR : ((univ.filter fun ω : ΩJ => ω r ∈ Br r).card : ℝ) * Fintype.card (Q r).Ω =
          (Br r).card * Fintype.card ΩJ := by exact_mod_cast eNat
      have hpos : (0 : ℝ) < Fintype.card (Q r).Ω := by exact_mod_cast Fintype.card_pos
      have hBr : ((Br r).card : ℝ) ≤ (1 / (12 * (K : ℝ))) * Fintype.card (Q r).Ω := by
        have hqr := (hQ r).1 x
        unfold ProbPoly.errCount at hqr
        convert hqr
      rw [← mul_le_mul_iff_left₀ hpos, eR]
      calc ((Br r).card : ℝ) * Fintype.card ΩJ
          ≤ ((1 / (12 * (K : ℝ))) * Fintype.card (Q r).Ω) * Fintype.card ΩJ := by gcongr
        _ = (1 / (12 * (K : ℝ))) * Fintype.card ΩJ * Fintype.card (Q r).Ω := by ring
    have hKR : (K : ℝ) ≠ 0 := by exact_mod_cast hKpos.ne'
    calc ((badJ x).card : ℝ)
        ≤ ∑ r : Fin K, ((univ.filter fun ω : ΩJ => ω r ∈ Br r).card : ℝ) := by
            exact_mod_cast hcard_le
      _ ≤ ∑ _r : Fin K, (1 / (12 * (K : ℝ))) * Fintype.card ΩJ :=
            Finset.sum_le_sum fun r _ => hcoord r
      _ = (K : ℝ) * ((1 / (12 * (K : ℝ))) * Fintype.card ΩJ) := by
            rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (1 / 12 : ℝ) * Fintype.card ΩJ := by field_simp
  -- Derandomize across all 2^n inputs using M0 = 50 * (n + 1) independent copies
  set M0 : ℕ := 50 * (n + 1) with hM0_def
  have hM0_pos : 0 < M0 := by omega
  have hM0R_pos : (0 : ℝ) < M0 := by exact_mod_cast hM0_pos
  let Tup : Type := Fin M0 → ΩJ
  let badTup : (Fin n → Bool) → Finset Tup := fun x =>
    univ.filter fun tup =>
      (M0 : ℝ) / 6 ≤ ((univ.filter fun ℓ : Fin M0 => tup ℓ ∈ badJ x).card : ℝ)
  have hbadTup : ∀ x : Fin n → Bool,
      ((badTup x).card : ℝ) ≤ (1 / 2 ^ (n + 1) : ℝ) * Fintype.card Tup := by
    intro x
    let g : Fin M0 → ΩJ → ℝ := fun _ ω => if ω ∈ badJ x then 1 else 0
    have hg : ∀ (ℓ : Fin M0) (ω : ΩJ), 0 ≤ g ℓ ω ∧ g ℓ ω ≤ 1 := by
      intro ℓ ω; dsimp [g]; split_ifs <;> norm_num
    have hmean_le : ∑ ℓ : Fin M0, (∑ ω : ΩJ, g ℓ ω) / Fintype.card ΩJ ≤ (M0 : ℝ) / 12 := by
      have h1 : ∀ ℓ : Fin M0, (∑ ω : ΩJ, g ℓ ω) / Fintype.card ΩJ ≤ 1 / 12 := by
        intro ℓ
        have hsumg : ∑ ω : ΩJ, g ℓ ω = ((badJ x).card : ℝ) := by
          dsimp [g]
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
            mul_one]
          simp
        rw [hsumg, div_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
        exact hbadJ x
      calc ∑ ℓ : Fin M0, (∑ ω : ΩJ, g ℓ ω) / Fintype.card ΩJ
          ≤ ∑ _ℓ : Fin M0, (1 / 12 : ℝ) := Finset.sum_le_sum fun ℓ _ => h1 ℓ
        _ = (M0 : ℝ) / 12 := by
          rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    set τ : ℝ := (M0 : ℝ) / 12
    have hV : ∑ _ℓ : Fin M0, (1 : ℝ) ^ 2 ≤ (M0 : ℝ) := by simp
    have hH := hoeffding_count g (fun _ => 1) hg τ (M0 : ℝ) (by positivity) hM0R_pos hV
    have hsub : badTup x ⊆ univ.filter (fun tup : Tup =>
        ∑ ℓ : Fin M0, (∑ ω : ΩJ, g ℓ ω) / Fintype.card ΩJ + τ ≤ ∑ ℓ : Fin M0, g ℓ (tup ℓ)) := by
      intro tup htup
      simp only [badTup, mem_filter, mem_univ, true_and] at htup ⊢
      have hsum_tup : ∑ ℓ : Fin M0, g ℓ (tup ℓ) =
          ((univ.filter fun ℓ : Fin M0 => tup ℓ ∈ badJ x).card : ℝ) := by
        dsimp [g]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          mul_one]
      rw [hsum_tup]
      have htau_val : τ = (M0 : ℝ) / 12 := rfl
      linarith [hmean_le, htup, htau_val]
    have h1 := (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hsub)
    have h2 : ((badTup x).card : ℝ) ≤ Fintype.card Tup * Real.exp (-2 * τ ^ 2 / (M0 : ℝ)) :=
      h1.trans (by convert hH)
    have hexp : Real.exp (-2 * τ ^ 2 / (M0 : ℝ)) ≤ 1 / 2 ^ (n + 1) := by
      have hlog : Real.log 2 < 0.6932 := by have := Real.log_two_lt_d9; linarith
      have e1 : -2 * τ ^ 2 / (M0 : ℝ) = -((M0 : ℝ) / 72) := by
        dsimp [τ]; field_simp; ring
      have e2 : (1 : ℝ) / 2 ^ (n + 1) = Real.exp (-(((n + 1 : ℕ) : ℝ) * Real.log 2)) := by
        rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]; simp
      rw [e1, e2, Real.exp_le_exp]
      have hM0_val : (M0 : ℝ) = 50 * ((n : ℝ) + 1) := by
        rw [hM0_def]; push_cast; ring
      rw [hM0_val]
      push_cast
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      nlinarith
    calc ((badTup x).card : ℝ)
        ≤ Fintype.card Tup * Real.exp (-2 * τ ^ 2 / (M0 : ℝ)) := h2
      _ ≤ Fintype.card Tup * (1 / 2 ^ (n + 1)) := by gcongr
      _ = (1 / 2 ^ (n + 1) : ℝ) * Fintype.card Tup := by ring
  -- Union bound over all 2^n inputs x : Fin n → Bool shows a universally good tuple exists
  have hex_tup : ∃ tup : Tup, ∀ x : Fin n → Bool, tup ∉ badTup x := by
    by_contra hall
    have hcover : (univ : Finset Tup) ⊆ univ.biUnion badTup := by
      intro tup _
      have hex : ∃ x : Fin n → Bool, tup ∈ badTup x := by
        by_contra hno
        apply hall
        refine ⟨tup, fun x hx => hno ⟨x, hx⟩⟩
      rcases hex with ⟨x, hx⟩
      exact Finset.mem_biUnion.mpr ⟨x, mem_univ x, hx⟩
    have hcard_le := (Finset.card_le_card hcover).trans
      (Finset.card_biUnion_le (s := (univ : Finset (Fin n → Bool))) (t := badTup))
    have hcardR : (Fintype.card Tup : ℝ) ≤ ∑ x : Fin n → Bool, ((badTup x).card : ℝ) := by
      rw [← card_univ]
      exact_mod_cast hcard_le
    have hcardX : (Fintype.card (Fin n → Bool) : ℝ) = 2 ^ n := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]; push_cast; ring
    have hsum_le : ∑ x : Fin n → Bool, ((badTup x).card : ℝ) ≤
        (1 / 2 : ℝ) * Fintype.card Tup := by
      calc ∑ x : Fin n → Bool, ((badTup x).card : ℝ)
          ≤ ∑ _x : Fin n → Bool, (1 / 2 ^ (n + 1) : ℝ) * Fintype.card Tup :=
            Finset.sum_le_sum fun x _ => hbadTup x
        _ = (2 ^ n : ℝ) * ((1 / 2 ^ (n + 1) : ℝ) * Fintype.card Tup) := by
            rw [Finset.sum_const, card_univ, nsmul_eq_mul, hcardX]
        _ = (1 / 2 : ℝ) * Fintype.card Tup := by
            rw [pow_succ]; field_simp
    have hTupPos : (0 : ℝ) < Fintype.card Tup := by exact_mod_cast Fintype.card_pos
    linarith
  obtain ⟨tup, htup_good⟩ := hex_tup
  -- Assemble the depth-3 ParitySumApprox of size M0 * 2^K via equivalence with Fin M0 × Finset (Fin K)
  let Idx := Fin M0 × Finset (Fin K)
  have hIdxCard : Fintype.card Idx = 50 * (n + 1) * 2 ^ K := by
    dsimp [Idx]
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_finset, Fintype.card_fin, hM0_def]
  let eqv : Fin (50 * (n + 1) * 2 ^ K) ≃ Idx := (Fintype.equivFinOfCardEq hIdxCard).symm
  let A : ParitySumApprox n :=
    { m := 50 * (n + 1) * 2 ^ K
      weight := fun k => walshCoeff H (eqv k).2 / (M0 : ℝ)
      poly := fun k => ∑ r ∈ (eqv k).2, (Q r).poly (tup (eqv k).1 r) }
  refine ⟨A, ?_, rfl, ?_, ?_⟩
  · -- Uniform ±1/3 approximation on all x : Fin n → Bool
    intro x
    have hnotbad := htup_good x
    simp only [badTup, mem_filter, mem_univ, true_and, not_le] at hnotbad
    have hevalA : A.eval x =
        (∑ ℓ : Fin M0, boolSign (H (ySample (tup ℓ) x))) / (M0 : ℝ) := by
      unfold ParitySumApprox.eval
      dsimp only [A]
      rw [Equiv.sum_comp eqv (fun p : Idx =>
        (walshCoeff H p.2 / (M0 : ℝ)) *
          zmod2Sign (MvPolynomial.eval (fun i => bit (ZMod 2) (x i))
            (∑ r ∈ p.2, (Q r).poly (tup p.1 r))))]
      rw [Fintype.sum_prod_type, Finset.sum_div]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      simp_rw [div_mul_eq_mul_div]
      rw [← Finset.sum_div, ← walsh_inversion H (ySample (tup ℓ) x)]
      congr 1
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [map_sum, zmod2Sign_sum]
      congr 1
      unfold walshChar
      refine Finset.prod_congr rfl fun r _ => ?_
      dsimp [ySample]
      rw [boolSign_zmod2ToBool]
    rw [hevalA]
    have hconst : boolSign (F.eval x) = (∑ _ℓ : Fin M0, boolSign (F.eval x)) / (M0 : ℝ) := by
      rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel_left₀ _ hM0R_pos.ne']
    rw [hconst, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hM0R_pos]
    have hterm_le : ∀ ℓ : Fin M0,
        |boolSign (H (ySample (tup ℓ) x)) - boolSign (F.eval x)| ≤
          if tup ℓ ∈ badJ x then (2 : ℝ) else 0 := by
      intro ℓ
      by_cases hb : tup ℓ ∈ badJ x
      · rw [ite_eq_left hb]
        cases H (ySample (tup ℓ) x) <;> cases F.eval x <;> norm_num [boolSign]
      · rw [ite_eq_right hb]
        simp only [badJ, mem_filter, mem_univ, true_and, not_not] at hb
        rw [hb]; simp
    have hsum_abs : |∑ ℓ : Fin M0, (boolSign (H (ySample (tup ℓ) x)) - boolSign (F.eval x))| ≤
        2 * ((univ.filter fun ℓ : Fin M0 => tup ℓ ∈ badJ x).card : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun ℓ _ => hterm_le ℓ).trans ?_
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      linarith
    rw [div_le_iff₀ hM0R_pos]
    linarith
  · -- Degree bound
    have hDmax0 : 0 ≤ Dmax := by positivity
    rw [ParitySumApprox.maxDegree]
    have hsup : ∀ k : Fin A.m, ((A.poly k).totalDegree : ℝ) ≤ Dmax := by
      intro k
      dsimp only [A]
      have hsumD : (∑ r ∈ (eqv k).2, (Q r).poly (tup (eqv k).1 r)).totalDegree ≤ ⌊Dmax⌋₊ := by
        apply totalDegree_finsetSum_le
        intro r _
        have hrD : (((Q r).poly (tup (eqv k).1 r)).totalDegree : ℝ) ≤ Dmax :=
          le_trans (by exact_mod_cast (Q r).totalDegree_le_degree _) (hQ r).2
        exact Nat.le_floor hrD
      exact le_trans (by exact_mod_cast hsumD) (Nat.floor_le hDmax0)
    have hAm_pos : 0 < A.m := by dsimp [A]; positivity
    obtain ⟨k₀, -, hk₀⟩ := Finset.exists_mem_eq_sup (univ : Finset (Fin A.m))
      ⟨⟨0, hAm_pos⟩, mem_univ _⟩ (fun k => (A.poly k).totalDegree)
    rw [hk₀]
    exact hsup k₀
  · -- ℓ₁-weight bound ≤ 2^(K / 2)
    unfold ParitySumApprox.l1Weight
    dsimp only [A]
    rw [Equiv.sum_comp eqv (fun p : Idx => |walshCoeff H p.2 / (M0 : ℝ)|)]
    rw [Fintype.sum_prod_type]
    have hrow : ∀ ℓ : Fin M0,
        ∑ S : Finset (Fin K), |walshCoeff H S / (M0 : ℝ)| =
          (∑ S : Finset (Fin K), |walshCoeff H S|) / (M0 : ℝ) := by
      intro ℓ
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [abs_div, abs_of_pos hM0R_pos]
    rw [Finset.sum_congr rfl fun ℓ _ => hrow ℓ,
      Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hM0R_pos.ne']
    exact walsh_l1_le H

private theorem exists_f2PolyCorrelation_of_cut_of_bound {n : ℕ} {c θ : ℝ}
    (hc : 0 ≤ c) (hθ : 0 ≤ θ)
    (hB : ∀ G : B2Formula n, ∃ P : ProbPoly (ZMod 2) n,
      P.Computes G.eval (1 / 8) ∧ (P.degree : ℝ) ≤ c * (G.size : ℝ) ^ θ)
    (F : B2Formula n) (t : ℝ) (ht : 1 / 2 < t) :
    ∃ K : ℕ, 0 < K ∧ (K : ℝ) ≤ max 1 (6 * (F.size : ℝ) / t) ∧
      ∀ u : ℕ, 12 * K ≤ 2 ^ (u + 2) →
        ∃ q : MvPolynomial (Fin n) (ZMod 2),
          (q.totalDegree : ℝ) ≤
            ((2 * u + 1 : ℕ) : ℝ) * c * (2 * t) ^ θ ∧
          (2 / 3 : ℝ) / (2 : ℝ) ^ ((K : ℝ) / 2) ≤ f2PolyCorrelation F.eval q := by
  obtain ⟨K, hKpos, hKbound, hApprox⟩ := exists_paritySumApprox_of_cut_of_bound hc hθ hB F t ht
  refine ⟨K, hKpos, hKbound, ?_⟩
  intro u hu
  obtain ⟨A, hAapprox, hAm, hAdeg, hAl1⟩ := hApprox u hu
  have hAm_pos : 0 < A.m := by rw [hAm]; positivity
  have hne : (univ : Finset (Fin A.m)).Nonempty := ⟨⟨0, hAm_pos⟩, mem_univ _⟩
  obtain ⟨k_max, -, hk_max⟩ := Finset.exists_max_image (univ : Finset (Fin A.m))
    (fun k => f2PolyCorrelation F.eval (A.poly k)) hne
  refine ⟨A.poly k_max, ?_, ?_⟩
  · have hle : (A.poly k_max).totalDegree ≤ A.maxDegree :=
      Finset.le_sup (f := fun k => (A.poly k).totalDegree) (mem_univ k_max)
    exact le_trans (by exact_mod_cast hle) hAdeg
  · have hpt : ∀ x : Fin n → Bool, (2 / 3 : ℝ) ≤ boolSign (F.eval x) * A.eval x := by
      intro x
      have hdiff := hAapprox x
      have hsq : boolSign (F.eval x) * boolSign (F.eval x) = 1 := boolSign_sq (F.eval x)
      have habs : |boolSign (F.eval x) * (boolSign (F.eval x) - A.eval x)| ≤ 1 / 3 := by
        rw [abs_mul, abs_boolSign, one_mul, abs_sub_comm]
        exact hdiff
      have hexp : 1 - boolSign (F.eval x) * A.eval x =
          boolSign (F.eval x) * (boolSign (F.eval x) - A.eval x) := by
        calc 1 - boolSign (F.eval x) * A.eval x
            = boolSign (F.eval x) * boolSign (F.eval x) - boolSign (F.eval x) * A.eval x := by
                rw [hsq]
          _ = boolSign (F.eval x) * (boolSign (F.eval x) - A.eval x) := by ring
      have hle_13 : 1 - boolSign (F.eval x) * A.eval x ≤ 1 / 3 := by
        rw [hexp]; exact (le_abs_self _).trans habs
      linarith
    have hcardX : (Fintype.card (Fin n → Bool) : ℝ) = 2 ^ n := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]; push_cast; ring
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    have havg : (2 / 3 : ℝ) ≤
        (∑ x : Fin n → Bool, boolSign (F.eval x) * A.eval x) / (2 ^ n : ℝ) := by
      rw [le_div_iff₀ h2n]
      calc (2 / 3 : ℝ) * 2 ^ n = ∑ _x : Fin n → Bool, (2 / 3 : ℝ) := by
            rw [Finset.sum_const, card_univ, nsmul_eq_mul, hcardX]; ring
        _ ≤ ∑ x : Fin n → Bool, boolSign (F.eval x) * A.eval x :=
            Finset.sum_le_sum fun x _ => hpt x
    have hswap : (∑ x : Fin n → Bool, boolSign (F.eval x) * A.eval x) / (2 ^ n : ℝ) ≤
        A.l1Weight * f2PolyCorrelation F.eval (A.poly k_max) := by
      unfold ParitySumApprox.eval ParitySumApprox.l1Weight
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm, Finset.sum_div]
      have hterm : ∀ k : Fin A.m,
          (∑ x : Fin n → Bool,
            boolSign (F.eval x) *
              (A.weight k *
                zmod2Sign (MvPolynomial.eval (fun i => bit (ZMod 2) (x i)) (A.poly k)))) /
            (2 ^ n : ℝ) ≤
          |A.weight k| * f2PolyCorrelation F.eval (A.poly k_max) := by
        intro k
        have hrew : (∑ x : Fin n → Bool,
            boolSign (F.eval x) *
              (A.weight k *
                zmod2Sign (MvPolynomial.eval (fun i => bit (ZMod 2) (x i)) (A.poly k)))) /
            (2 ^ n : ℝ) =
            A.weight k * ((∑ x : Fin n → Bool,
              boolSign (F.eval x) *
                zmod2Sign (MvPolynomial.eval (fun i => bit (ZMod 2) (x i)) (A.poly k))) /
              (2 ^ n : ℝ)) := by
          rw [mul_div_assoc', Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun x _ => ?_
          ring
        rw [hrew]
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        have hk : f2PolyCorrelation F.eval (A.poly k) ≤
            f2PolyCorrelation F.eval (A.poly k_max) := hk_max k (mem_univ k)
        unfold f2PolyCorrelation at hk ⊢
        gcongr
      refine (Finset.sum_le_sum fun k _ => hterm k).trans ?_
      rw [← Finset.sum_mul]
    have hcorr_nonneg : 0 ≤ f2PolyCorrelation F.eval (A.poly k_max) := abs_nonneg _
    have hchain : (2 / 3 : ℝ) ≤
        (2 : ℝ) ^ ((K : ℝ) / 2) * f2PolyCorrelation F.eval (A.poly k_max) :=
      havg.trans (hswap.trans (mul_le_mul_of_nonneg_right hAl1 hcorr_nonneg))
    rw [div_le_iff₀ (by positivity)]
    linarith [hchain]

/-- **Non-Asymptotic Depth-3 `SUM ∘ MOD₂ ∘ AND` Reduction for `B₂`-Formulas (`79 / 80` Baseline)**:
for every `B₂`-formula `F` on `n` variables and every cut threshold `t > 1/2`, there exists a
top fan-in `1 ≤ K ≤ max 1 (6 |F| / t)` such that for every majority parameter `u : ℕ` satisfying
`12 * K ≤ 2 ^ (u + 2)`, `F` admits a deterministic depth-3 representation `A : ParitySumApprox n`
with uniform `{±1}`-error `≤ 1 / 3`, `A.m = 50 * (n + 1) * 2 ^ K`, bottom `𝔽₂`-degree
`≤ (2 * u + 1) * 2^(1/8) * (2 * t)^(79/80)`, and total `ℓ₁`-weight `≤ 2^(K / 2)`. -/
theorem B2Formula.exists_paritySumApprox_of_cut {n : ℕ} (F : B2Formula n)
    (t : ℝ) (ht : 1 / 2 < t) :
    ∃ K : ℕ, 0 < K ∧ (K : ℝ) ≤ max 1 (6 * (F.size : ℝ) / t) ∧
      ∀ u : ℕ, 12 * K ≤ 2 ^ (u + 2) →
        ∃ A : ParitySumApprox n,
          A.Approximates F.eval (1 / 3) ∧
          A.m = 50 * (n + 1) * 2 ^ K ∧
          (A.maxDegree : ℝ) ≤
            ((2 * u + 1 : ℕ) : ℝ) * 2 ^ (1 / 8 : ℝ) * (2 * t) ^ (79 / 80 : ℝ) ∧
          A.l1Weight ≤ (2 : ℝ) ^ ((K : ℝ) / 2) :=
  exists_paritySumApprox_of_cut_of_bound (by positivity) (by norm_num)
    (fun G => B2Formula.probDegree_one_eighth_le (ZMod 2) G) F t ht

/-- **Non-Asymptotic Low-Degree `𝔽₂`-Polynomial Walsh Correlation Bound (`79 / 80` Baseline)**. -/
theorem B2Formula.exists_f2PolyCorrelation_of_cut {n : ℕ} (F : B2Formula n)
    (t : ℝ) (ht : 1 / 2 < t) :
    ∃ K : ℕ, 0 < K ∧ (K : ℝ) ≤ max 1 (6 * (F.size : ℝ) / t) ∧
      ∀ u : ℕ, 12 * K ≤ 2 ^ (u + 2) →
        ∃ q : MvPolynomial (Fin n) (ZMod 2),
          (q.totalDegree : ℝ) ≤
            ((2 * u + 1 : ℕ) : ℝ) * 2 ^ (1 / 8 : ℝ) * (2 * t) ^ (79 / 80 : ℝ) ∧
          (2 / 3 : ℝ) / (2 : ℝ) ^ ((K : ℝ) / 2) ≤ f2PolyCorrelation F.eval q :=
  exists_f2PolyCorrelation_of_cut_of_bound (by positivity) (by norm_num)
    (fun G => B2Formula.probDegree_one_eighth_le (ZMod 2) G) F t ht

/-- **Non-Asymptotic Depth-3 `SUM ∘ MOD₂ ∘ AND` Reduction for `B₂`-Formulas (`14 / 15` Exponent)**:
for every `B₂`-formula `F` on `n` variables and every cut threshold `t > 1/2`, there exists a
top fan-in `1 ≤ K ≤ max 1 (6 |F| / t)` such that for every majority parameter `u : ℕ` satisfying
`12 * K ≤ 2 ^ (u + 2)`, `F` admits a deterministic depth-3 representation `A : ParitySumApprox n`
with:
* uniform `{±1}`-error `≤ 1 / 3` across all `x ∈ {0, 1}^n` (hence `{0, 1}`-error `≤ 1 / 6`),
* `A.m = 50 * (n + 1) * 2 ^ K` parity-of-AND terms,
* bottom `𝔽₂`-degree `(A.maxDegree : ℝ) ≤ (2 * u + 1 : ℝ) * 2 * (2 * t) ^ (14 / 15 : ℝ)`,
* total `ℓ₁`-weight `A.l1Weight ≤ 2 ^ (K / 2)`. -/
theorem B2Formula.exists_paritySumApprox_of_cut_pow_14_15 {n : ℕ} (F : B2Formula n)
    (t : ℝ) (ht : 1 / 2 < t) :
    ∃ K : ℕ, 0 < K ∧ (K : ℝ) ≤ max 1 (6 * (F.size : ℝ) / t) ∧
      ∀ u : ℕ, 12 * K ≤ 2 ^ (u + 2) →
        ∃ A : ParitySumApprox n,
          A.Approximates F.eval (1 / 3) ∧
          A.m = 50 * (n + 1) * 2 ^ K ∧
          (A.maxDegree : ℝ) ≤
            ((2 * u + 1 : ℕ) : ℝ) * 2 * (2 * t) ^ (14 / 15 : ℝ) ∧
          A.l1Weight ≤ (2 : ℝ) ^ ((K : ℝ) / 2) :=
  exists_paritySumApprox_of_cut_of_bound (by norm_num) (by norm_num)
    (fun G => B2Formula.probDegree_one_eighth_le_pow_14_15 (ZMod 2) G) F t ht

/-- **Non-Asymptotic Low-Degree `𝔽₂`-Polynomial Walsh Correlation Bound (`14 / 15` Exponent)**:
for every `B₂`-formula `F` on `n` variables and cut threshold `t > 1/2`, there exists
`1 ≤ K ≤ max 1 (6 |F| / t)` such that for every `u : ℕ` with `12 * K ≤ 2 ^ (u + 2)`, some
`𝔽₂`-polynomial `q` of total degree at most `(2u + 1) · 2 · (2t)^(14/15)` achieves Walsh
correlation `f2PolyCorrelation F.eval q ≥ (2 / 3) / 2^(K/2)`. -/
theorem B2Formula.exists_f2PolyCorrelation_of_cut_pow_14_15 {n : ℕ} (F : B2Formula n)
    (t : ℝ) (ht : 1 / 2 < t) :
    ∃ K : ℕ, 0 < K ∧ (K : ℝ) ≤ max 1 (6 * (F.size : ℝ) / t) ∧
      ∀ u : ℕ, 12 * K ≤ 2 ^ (u + 2) →
        ∃ q : MvPolynomial (Fin n) (ZMod 2),
          (q.totalDegree : ℝ) ≤
            ((2 * u + 1 : ℕ) : ℝ) * 2 * (2 * t) ^ (14 / 15 : ℝ) ∧
          (2 / 3 : ℝ) / (2 : ℝ) ^ ((K : ℝ) / 2) ≤ f2PolyCorrelation F.eval q :=
  exists_f2PolyCorrelation_of_cut_of_bound (by norm_num) (by norm_num)
    (fun G => B2Formula.probDegree_one_eighth_le_pow_14_15 (ZMod 2) G) F t ht

/-! ### Explicit super-quadratic regime (`|F| ≤ n^(2 + α)` for `0 ≤ α < 1 / 79`) -/

/-- Explicit sublinear saving exponent `γ(α) = (1 / 79 - α) / 200 > 0` for `0 ≤ α < 1 / 79`. -/
noncomputable def superquadSaving (α : ℝ) : ℝ :=
  (1 / 79 - α) / 200

/-- Explicit variable threshold `N₀(α)` above which all sublinear power savings hold. -/
noncomputable def superquadThreshold (α : ℝ) : ℕ :=
  let γ := superquadSaving α
  10 ^ 6 + ⌈(10000 / γ) ^ (1 / (90 * γ))⌉₊

lemma superquadSaving_pos {α : ℝ} (hα : α < 1 / 79) : 0 < superquadSaving α := by
  unfold superquadSaving; linarith

lemma superquadSaving_lt_one {α : ℝ} (hα0 : 0 ≤ α) : superquadSaving α < 1 := by
  unfold superquadSaving; linarith

set_option maxHeartbeats 800000 in
private lemma superquad_numeric_bounds {α : ℝ} (hα0 : 0 ≤ α) (hα : α < 1 / 79)
    {n : ℕ} (hn : superquadThreshold α ≤ n)
    {s K : ℕ} (hKpos : 0 < K) (hs : (s : ℝ) ≤ (n : ℝ) ^ (2 + α))
    (hK : (K : ℝ) ≤ max 1 (6 * (s : ℝ) / (n : ℝ) ^ (1 + (α + 1 / 79) / 2))) :
    let γ := superquadSaving α
    let u := Nat.log 2 (12 * K)
    1 / 2 < (n : ℝ) ^ (1 + (α + 1 / 79) / 2) ∧
    12 * K ≤ 2 ^ (u + 2) ∧
    ((50 * (n + 1) * 2 ^ K : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ (1 - γ)) ∧
    ((2 * u + 1 : ℕ) : ℝ) * 2 ^ (1 / 8 : ℝ) *
        (2 * (n : ℝ) ^ (1 + (α + 1 / 79) / 2)) ^ (79 / 80 : ℝ) ≤ (n : ℝ) ^ (1 - γ) ∧
    (2 : ℝ) ^ ((K : ℝ) / 2) ≤ (2 : ℝ) ^ ((n : ℝ) ^ (1 - γ)) ∧
    (2 : ℝ) ^ (-((n : ℝ) ^ (1 - γ))) ≤ (2 / 3 : ℝ) / (2 : ℝ) ^ ((K : ℝ) / 2) := by
  set γ : ℝ := superquadSaving α with hγ_def
  set β : ℝ := (α + 1 / 79) / 2 with hβ_def
  set t : ℝ := (n : ℝ) ^ (1 + β) with ht_def
  set u : ℕ := Nat.log 2 (12 * K) with hu_def
  have hγ_pos : 0 < γ := superquadSaving_pos hα
  have hγ_ub : γ ≤ 1 / 15800 := by unfold superquadSaving at hγ_def; linarith
  have h1γ_half : (1 / 2 : ℝ) ≤ 1 - γ := by linarith
  have h12γ_half : (1 / 2 : ℝ) ≤ 1 - 2 * γ := by linarith
  have hn_unfold : 10 ^ 6 + ⌈(10000 / γ) ^ (1 / (90 * γ))⌉₊ ≤ n := hn
  have hn_ge_M1 : 10 ^ 6 ≤ n := le_trans (Nat.le_add_right _ _) hn_unfold
  have hn_ge_M2 : ⌈(10000 / γ) ^ (1 / (90 * γ))⌉₊ ≤ n := le_trans (Nat.le_add_left _ _) hn_unfold
  have hnR_1M : (1000000 : ℝ) ≤ n := by
    have hcast : ((10 ^ 6 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn_ge_M1
    norm_num at hcast
    exact_mod_cast hcast
  have hnR_pos : (0 : ℝ) < n := by linarith
  have hnR_ge1 : (1 : ℝ) ≤ n := by linarith
  have hn_90γ : 10000 / γ ≤ (n : ℝ) ^ (90 * γ) := by
    have hbase : (10000 / γ) ^ (1 / (90 * γ)) ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hn_ge_M2)
    have hpow := Real.rpow_le_rpow (by positivity) hbase (show (0 : ℝ) ≤ 90 * γ by positivity)
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity), Real.rpow_one] at hpow
    exact hpow
  have h10k_90γ : (10000 : ℝ) ≤ (n : ℝ) ^ (90 * γ) := by
    have : (10000 : ℝ) ≤ 10000 / γ := by
      rw [le_div_iff₀ hγ_pos]; linarith
    linarith
  have hn_99γ : (10000 : ℝ) ≤ (n : ℝ) ^ (99 * γ) :=
    h10k_90γ.trans (Real.rpow_le_rpow_of_exponent_le hnR_ge1 (by linarith))
  -- X = n^(1 - γ) ≥ 1000
  set X : ℝ := (n : ℝ) ^ (1 - γ) with hX_def
  have hX_ge_1000 : (1000 : ℝ) ≤ X := by
    have h1000 : (1000 : ℝ) = (1000000 : ℝ) ^ (1 / 2 : ℝ) := by
      have : (1000000 : ℝ) = (1000 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    calc (1000 : ℝ) = (1000000 : ℝ) ^ (1 / 2 : ℝ) := h1000
      _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) hnR_1M (by norm_num)
      _ ≤ (n : ℝ) ^ (1 - γ) := Real.rpow_le_rpow_of_exponent_le hnR_ge1 h1γ_half
  -- 1. 1 / 2 < t
  have ht_gt : 1 / 2 < t := by
    have h1β : (1 : ℝ) ≤ 1 + β := by dsimp [β]; linarith
    have ht1 : (1 : ℝ) ≤ t := Real.one_le_rpow hnR_ge1 (by linarith)
    linarith
  -- 2. 12 * K ≤ 2^(u + 2)
  have hu_pow : 12 * K ≤ 2 ^ (u + 2) := by
    have hlt : 12 * K < 2 ^ (u + 1) := Nat.lt_pow_succ_log_self (by norm_num) (12 * K)
    have hle : 2 ^ (u + 1) ≤ 2 ^ (u + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  -- Bound on K: K ≤ X / 4
  have hK_le_X4 : (K : ℝ) ≤ X / 4 := by
    have hdiv : 6 * (s : ℝ) / t ≤ X / 4 := by
      have hexp_eq : 2 + α - (1 + β) = (1 - γ) - 99 * γ := by
        dsimp [β, γ]; unfold superquadSaving; ring
      have hst : 6 * (s : ℝ) / t ≤ 6 * ((n : ℝ) ^ (2 + α) / (n : ℝ) ^ (1 + β)) := by
        rw [mul_div_assoc]; gcongr
      rw [← Real.rpow_sub hnR_pos, hexp_eq, Real.rpow_sub hnR_pos, ← hX_def] at hst
      have h99_pos : 0 < (n : ℝ) ^ (99 * γ) := Real.rpow_pos_of_pos hnR_pos _
      have hrat : 6 * (X / (n : ℝ) ^ (99 * γ)) ≤ X / 4 := by
        rw [mul_div_assoc', div_le_div_iff₀ h99_pos (by norm_num)]
        have hX0 : 0 ≤ X := by linarith
        nlinarith
      exact hst.trans hrat
    exact hK.trans (max_le (by linarith) hdiv)
  -- 3. 50 * (n + 1) * 2^K ≤ 2^X
  have hm_le : ((50 * (n + 1) * 2 ^ K : ℕ) : ℝ) ≤ (2 : ℝ) ^ X := by
    have hlog2 : (0.69 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    set y : ℝ := (3 / 4 * X) * Real.log 2
    have hy0 : 0 ≤ y / 2 := by positivity
    have hexp_half : y / 2 ≤ Real.exp (y / 2) :=
      (by linarith : y / 2 ≤ y / 2 + 1).trans (Real.add_one_le_exp (y / 2))
    have hsq_exp : (y / 2) ^ 2 ≤ Real.exp y := by
      calc (y / 2) ^ 2 = (y / 2) * (y / 2) := sq _
        _ ≤ Real.exp (y / 2) * Real.exp (y / 2) := mul_le_mul hexp_half hexp_half hy0 (Real.exp_nonneg _)
        _ = Real.exp (y / 2 + y / 2) := (Real.exp_add _ _).symm
        _ = Real.exp y := by congr 1; ring
    have hexp_eq : Real.exp y = (2 : ℝ) ^ (3 / 4 * X) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    have hX2 : (1000 : ℝ) * (n : ℝ) ≤ X ^ 2 := by
      have hsqX : X ^ 2 = (n : ℝ) * (n : ℝ) ^ (1 - 2 * γ) := by
        dsimp [X]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnR_pos.le]
        rw [show (1 - γ) * ((2 : ℕ) : ℝ) = 1 + (1 - 2 * γ) by push_cast; ring]
        rw [Real.rpow_add hnR_pos, Real.rpow_one]
      have hn12 : (1000 : ℝ) ≤ (n : ℝ) ^ (1 - 2 * γ) := by
        have h1000 : (1000 : ℝ) = (1000000 : ℝ) ^ (1 / 2 : ℝ) := by
          have : (1000000 : ℝ) = (1000 : ℝ) ^ (2 : ℕ) := by norm_num
          rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        calc (1000 : ℝ) = (1000000 : ℝ) ^ (1 / 2 : ℝ) := h1000
          _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) hnR_1M (by norm_num)
          _ ≤ (n : ℝ) ^ (1 - 2 * γ) := Real.rpow_le_rpow_of_exponent_le hnR_ge1 h12γ_half
      rw [hsqX]
      nlinarith
    have hy_ge : 50 * ((n : ℝ) + 1) ≤ (y / 2) ^ 2 := by
      have hc : (3 / 8 * (0.69 : ℝ)) ^ 2 * X ^ 2 ≤ (y / 2) ^ 2 := by
        dsimp [y]
        have h1 : 3 / 8 * (0.69 : ℝ) * X ≤ 3 / 4 * X * Real.log 2 / 2 := by
          have hX0 : 0 ≤ X := by linarith
          nlinarith
        have h0l : 0 ≤ 3 / 8 * (0.69 : ℝ) * X := by linarith
        have hsq := mul_le_mul h1 h1 h0l (by positivity)
        linarith [show (3 / 8 * (0.69 : ℝ)) ^ 2 * X ^ 2 =
            (3 / 8 * 0.69 * X) * (3 / 8 * 0.69 * X) by ring,
          show (3 / 4 * X * Real.log 2 / 2) ^ 2 =
            (3 / 4 * X * Real.log 2 / 2) * (3 / 4 * X * Real.log 2 / 2) by ring]
      nlinarith
    have h50_pow : 50 * ((n : ℝ) + 1) ≤ (2 : ℝ) ^ (3 / 4 * X) := by
      rw [← hexp_eq]; exact hy_ge.trans hsq_exp
    have h2K_pow : ((2 ^ K : ℕ) : ℝ) ≤ (2 : ℝ) ^ (1 / 4 * X) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    push_cast
    calc 50 * ((n : ℝ) + 1) * (2 : ℝ) ^ K
        = 50 * ((n : ℝ) + 1) * ((2 ^ K : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (2 : ℝ) ^ (3 / 4 * X) * (2 : ℝ) ^ (1 / 4 * X) := by gcongr
      _ = (2 : ℝ) ^ (3 / 4 * X + 1 / 4 * X) := (Real.rpow_add (by norm_num) _ _).symm
      _ = (2 : ℝ) ^ X := by congr 1; ring
  -- 4. Degree bound ≤ X
  have hdeg_le : ((2 * u + 1 : ℕ) : ℝ) * 2 ^ (1 / 8 : ℝ) * (2 * t) ^ (79 / 80 : ℝ) ≤ X := by
    have h12K_ne : 12 * K ≠ 0 := by omega
    have h2u_le : 2 ^ u ≤ 12 * K := Nat.pow_log_le_self 2 h12K_ne
    have hX_le_n : X ≤ (n : ℝ) := by
      calc X = (n : ℝ) ^ (1 - γ) := rfl
        _ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hnR_ge1 (by linarith)
        _ = (n : ℝ) := Real.rpow_one _
    have h2uR : (2 : ℝ) ^ u ≤ (n : ℝ) ^ (2 : ℕ) := by
      have h1 : (2 : ℝ) ^ u ≤ 12 * (K : ℝ) := by exact_mod_cast h2u_le
      have h2 : 12 * (K : ℝ) ≤ 3 * (n : ℝ) := by linarith
      nlinarith
    have hlog_u : (u : ℝ) * Real.log 2 ≤ 2 * Real.log (n : ℝ) := by
      have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ u) h2uR
      rwa [Real.log_pow, Real.log_pow, Nat.cast_ofNat] at hlog
    have hlog2_gt : (0.69 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hlogn_ge1 : 1 ≤ Real.log (n : ℝ) := by
      have he : Real.exp 1 ≤ (n : ℝ) := by
        have := Real.exp_one_lt_d9
        linarith
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) he
    have h2u1_log : ((2 * u + 1 : ℕ) : ℝ) ≤ 7 * Real.log (n : ℝ) := by
      push_cast
      have hu_pos : (0 : ℝ) ≤ u := Nat.cast_nonneg _
      nlinarith
    have hlog_rpow : (7 * γ) * Real.log (n : ℝ) ≤ (n : ℝ) ^ (7 * γ) := by
      rw [Real.rpow_def_of_pos hnR_pos]
      have h1 : (7 * γ) * Real.log (n : ℝ) ≤ Real.log (n : ℝ) * (7 * γ) + 1 := by linarith
      exact h1.trans (Real.add_one_le_exp _)
    have h2u1_rpow : ((2 * u + 1 : ℕ) : ℝ) ≤ (1 / γ) * (n : ℝ) ^ (7 * γ) := by
      have hdiv : Real.log (n : ℝ) ≤ (n : ℝ) ^ (7 * γ) / (7 * γ) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      calc ((2 * u + 1 : ℕ) : ℝ) ≤ 7 * Real.log (n : ℝ) := h2u1_log
        _ ≤ 7 * ((n : ℝ) ^ (7 * γ) / (7 * γ)) := by gcongr
        _ = (1 / γ) * (n : ℝ) ^ (7 * γ) := by field_simp
    have h2const : (2 : ℝ) ^ (1 / 8 : ℝ) * (2 : ℝ) ^ (79 / 80 : ℝ) ≤ 4 := by
      have h1 : (2 : ℝ) ^ (1 / 8 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have h2 : (2 : ℝ) ^ (79 / 80 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      rw [Real.rpow_one] at h1 h2
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (1 / 8 : ℝ) by positivity]
    have ht_pow : (2 * t) ^ (79 / 80 : ℝ) =
        (2 : ℝ) ^ (79 / 80 : ℝ) * (n : ℝ) ^ ((1 - γ) - (391 / 4) * γ) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ht_def, ← Real.rpow_mul hnR_pos.le]
      congr 2
      dsimp [β, γ]; unfold superquadSaving; ring
    have hn_363 : 4 / γ ≤ (n : ℝ) ^ ((363 / 4) * γ) := by
      have hle1 : 4 / γ ≤ 10000 / γ := by
        rw [div_le_div_iff₀ hγ_pos hγ_pos]; linarith
      have hle2 : (n : ℝ) ^ (90 * γ) ≤ (n : ℝ) ^ ((363 / 4) * γ) :=
        Real.rpow_le_rpow_of_exponent_le hnR_ge1 (by linarith)
      exact hle1.trans (hn_90γ.trans hle2)
    rw [ht_pow]
    calc ((2 * u + 1 : ℕ) : ℝ) * 2 ^ (1 / 8 : ℝ) *
          ((2 : ℝ) ^ (79 / 80 : ℝ) * (n : ℝ) ^ ((1 - γ) - (391 / 4) * γ))
        = ((2 * u + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (1 / 8 : ℝ) * (2 : ℝ) ^ (79 / 80 : ℝ)) *
          (n : ℝ) ^ ((1 - γ) - (391 / 4) * γ) := by ring
      _ ≤ ((1 / γ) * (n : ℝ) ^ (7 * γ)) * 4 *
          (n : ℝ) ^ ((1 - γ) - (391 / 4) * γ) := by gcongr
      _ = (4 / γ) * ((n : ℝ) ^ (7 * γ) * (n : ℝ) ^ ((1 - γ) - (391 / 4) * γ)) := by ring
      _ = (4 / γ) * (n : ℝ) ^ (7 * γ + ((1 - γ) - (391 / 4) * γ)) := by
          rw [← Real.rpow_add hnR_pos]
      _ = (4 / γ) * (n : ℝ) ^ ((1 - γ) - (363 / 4) * γ) := by
          congr 2; ring
      _ = ((4 / γ) / (n : ℝ) ^ ((363 / 4) * γ)) * X := by
          rw [Real.rpow_sub hnR_pos, ← hX_def]; ring
      _ ≤ 1 * X := by
          gcongr
          rw [div_le_one (Real.rpow_pos_of_pos hnR_pos _)]
          exact hn_363
      _ = X := one_mul X
  -- 5. 2^(K / 2) ≤ 2^X
  have hl1_le : (2 : ℝ) ^ ((K : ℝ) / 2) ≤ (2 : ℝ) ^ X :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  -- 6. 2^(-X) ≤ (2 / 3) / 2^(K / 2)
  have hcorr_ge : (2 : ℝ) ^ (-X) ≤ (2 / 3 : ℝ) / (2 : ℝ) ^ ((K : ℝ) / 2) := by
    have h23 : (2 : ℝ) ^ (-1 : ℝ) ≤ 2 / 3 := by
      rw [Real.rpow_neg_one]; norm_num
    have hexp_le : (2 : ℝ) ^ (-X) ≤ (2 : ℝ) ^ (-1 - (K : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    calc (2 : ℝ) ^ (-X) ≤ (2 : ℝ) ^ (-1 - (K : ℝ) / 2) := hexp_le
      _ = (2 : ℝ) ^ (-1 : ℝ) / (2 : ℝ) ^ ((K : ℝ) / 2) := by
          rw [Real.rpow_sub (by norm_num)]
      _ ≤ (2 / 3 : ℝ) / (2 : ℝ) ^ ((K : ℝ) / 2) := by gcongr
  exact ⟨ht_gt, hu_pow, hm_le, hdeg_le, hl1_le, hcorr_ge⟩

/-- **Unconditional Super-Quadratic `B₂`-Formula Depth-3 (`SUM ∘ MOD₂ ∘ AND`) Reduction**:
for every exponent `0 ≤ α < 1 / 79` (including the super-quadratic regime `0 < α < 1 / 79`),
let `γ = superquadSaving α = (1 / 79 - α) / 200 > 0`. For every `n ≥ superquadThreshold α` and
every full-binary-basis Boolean formula `F : B2Formula n` of size `(F.size : ℝ) ≤ n^(2 + α)`,
there exists a deterministic depth-3 `SUM ∘ MOD₂ ∘ AND` representation `A : ParitySumApprox n`
such that:
* `A.Approximates F.eval (1 / 3)` (uniform `{±1}`-error `≤ 1/3`, hence `{0, 1}`-error `≤ 1/6`),
* `(A.m : ℝ) ≤ 2^(n^(1 - γ))` parity-of-AND terms,
* `(A.maxDegree : ℝ) ≤ n^(1 - γ)` bottom `𝔽₂`-polynomial degree, and
* `A.l1Weight ≤ 2^(n^(1 - γ))` top `ℓ₁`-weight. -/
theorem B2Formula.superquadratic_paritySumApprox {α : ℝ} (hα0 : 0 ≤ α) (hα : α < 1 / 79)
    {n : ℕ} (hn : superquadThreshold α ≤ n)
    (F : B2Formula n) (hF : (F.size : ℝ) ≤ (n : ℝ) ^ (2 + α)) :
    let γ := superquadSaving α
    ∃ A : ParitySumApprox n,
      A.Approximates F.eval (1 / 3) ∧
      (A.m : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ (1 - γ)) ∧
      (A.maxDegree : ℝ) ≤ (n : ℝ) ^ (1 - γ) ∧
      A.l1Weight ≤ (2 : ℝ) ^ ((n : ℝ) ^ (1 - γ)) := by
  set t : ℝ := (n : ℝ) ^ (1 + (α + 1 / 79) / 2)
  have ht_gt : 1 / 2 < t := by
    have hn1 : (1 : ℝ) ≤ n := by
      have hge : 10 ^ 6 ≤ n := le_trans (Nat.le_add_right _ _) hn
      exact_mod_cast le_trans (by norm_num : 1 ≤ 10 ^ 6) hge
    have ht1 : (1 : ℝ) ≤ t := Real.one_le_rpow hn1 (by linarith)
    linarith
  obtain ⟨K, hKpos, hKbound, hApprox⟩ := F.exists_paritySumApprox_of_cut t ht_gt
  obtain ⟨_, hu_pow, hm_le, hdeg_le, hl1_le, _⟩ :=
    superquad_numeric_bounds hα0 hα hn hKpos hF hKbound
  obtain ⟨A, hAapp, hAm, hAdeg, hAl1⟩ := hApprox (Nat.log 2 (12 * K)) hu_pow
  refine ⟨A, hAapp, ?_, hAdeg.trans hdeg_le, hAl1.trans hl1_le⟩
  rw [hAm]
  exact hm_le

/-- **Unconditional Super-Quadratic `B₂`-Formula Low-Degree `𝔽₂`-Polynomial Walsh Correlation**:
for every `0 ≤ α < 1 / 79` (`γ = superquadSaving α > 0`), every `n ≥ superquadThreshold α`, and
every `B₂`-formula `F : B2Formula n` of leaf size `(F.size : ℝ) ≤ n^(2 + α)`, there exists an
`𝔽₂`-polynomial `q` of total degree at most `n^(1 - γ)` achieving Walsh correlation
`f2PolyCorrelation F.eval q ≥ 2^(-n^(1 - γ))`. -/
theorem B2Formula.superquadratic_f2PolyCorrelation {α : ℝ} (hα0 : 0 ≤ α) (hα : α < 1 / 79)
    {n : ℕ} (hn : superquadThreshold α ≤ n)
    (F : B2Formula n) (hF : (F.size : ℝ) ≤ (n : ℝ) ^ (2 + α)) :
    let γ := superquadSaving α
    ∃ q : MvPolynomial (Fin n) (ZMod 2),
      (q.totalDegree : ℝ) ≤ (n : ℝ) ^ (1 - γ) ∧
      (2 : ℝ) ^ (-((n : ℝ) ^ (1 - γ))) ≤ f2PolyCorrelation F.eval q := by
  set t : ℝ := (n : ℝ) ^ (1 + (α + 1 / 79) / 2)
  have ht_gt : 1 / 2 < t := by
    have hn1 : (1 : ℝ) ≤ n := by
      have hge : 10 ^ 6 ≤ n := le_trans (Nat.le_add_right _ _) hn
      exact_mod_cast le_trans (by norm_num : 1 ≤ 10 ^ 6) hge
    have ht1 : (1 : ℝ) ≤ t := Real.one_le_rpow hn1 (by linarith)
    linarith
  obtain ⟨K, hKpos, hKbound, hCorr⟩ := F.exists_f2PolyCorrelation_of_cut t ht_gt
  obtain ⟨_, hu_pow, _, hdeg_le, _, hcorr_ge⟩ :=
    superquad_numeric_bounds hα0 hα hn hKpos hF hKbound
  obtain ⟨q, hqdeg, hqcorr⟩ := hCorr (Nat.log 2 (12 * K)) hu_pow
  exact ⟨q, hqdeg.trans hdeg_le, hcorr_ge.trans hqcorr⟩

/-- **Super-Quadratic `B₂`-Formula Size Lower-Bound Criterion Beyond Nechiporuk's `n²` Barrier**:
for every `0 ≤ α < 1 / 79` (`γ = superquadSaving α > 0`) and `n ≥ superquadThreshold α`, if a
Boolean function `f : (Fin n → Bool) → Bool` has Walsh correlation strictly below `2^(-n^(1 - γ))`
with every `𝔽₂`-polynomial `q` of total degree at most `n^(1 - γ)`, then **every** full-binary-basis
(`B₂`) formula `F` computing `f` has super-quadratic leaf size `(F.size : ℝ) > n^(2 + α)`. -/
theorem B2Formula.superquadratic_size_gt_of_low_f2PolyCorrelation
    {α : ℝ} (hα0 : 0 ≤ α) (hα : α < 1 / 79)
    {n : ℕ} (hn : superquadThreshold α ≤ n)
    (f : (Fin n → Bool) → Bool)
    (hlow : ∀ q : MvPolynomial (Fin n) (ZMod 2),
      (q.totalDegree : ℝ) ≤ (n : ℝ) ^ (1 - superquadSaving α) →
      f2PolyCorrelation f q < (2 : ℝ) ^ (-((n : ℝ) ^ (1 - superquadSaving α))))
    (F : B2Formula n) (hf : F.eval = f) :
    (n : ℝ) ^ (2 + α) < (F.size : ℝ) := by
  by_contra hle
  have hFle : (F.size : ℝ) ≤ (n : ℝ) ^ (2 + α) := le_of_not_gt hle
  obtain ⟨q, hqdeg, hqcorr⟩ := F.superquadratic_f2PolyCorrelation hα0 hα hn hFle
  rw [hf] at hqcorr
  exact not_lt_of_ge hqcorr (hlow q hqdeg)

/-! ### Upgraded super-quadratic regime (`|F| ≤ n^(2 + α)` for `0 ≤ α < 1 / 14`) -/

/-- Explicit sublinear saving exponent `γ₁₄(α) = (1 / 14 - α) / 60 > 0` for `0 ≤ α < 1 / 14`. -/
noncomputable def superquadSaving14 (α : ℝ) : ℝ :=
  (1 / 14 - α) / 60

/-- Explicit variable threshold `N₀(α)` for the `0 ≤ α < 1 / 14` super-quadratic regime. -/
noncomputable def superquadThreshold14 (α : ℝ) : ℕ :=
  let γ := superquadSaving14 α
  10 ^ 6 + ⌈(10000 / γ) ^ (1 / (20 * γ))⌉₊

lemma superquadSaving14_pos {α : ℝ} (hα : α < 1 / 14) : 0 < superquadSaving14 α := by
  unfold superquadSaving14; linarith

lemma superquadSaving14_lt_one {α : ℝ} (hα0 : 0 ≤ α) : superquadSaving14 α < 1 := by
  unfold superquadSaving14; linarith

set_option maxHeartbeats 800000 in
private lemma superquad_numeric_bounds_14_15 {α : ℝ} (hα0 : 0 ≤ α) (hα : α < 1 / 14)
    {n : ℕ} (hn : superquadThreshold14 α ≤ n)
    {s K : ℕ} (hKpos : 0 < K) (hs : (s : ℝ) ≤ (n : ℝ) ^ (2 + α))
    (hK : (K : ℝ) ≤ max 1 (6 * (s : ℝ) / (n : ℝ) ^ (1 + (α + 1 / 14) / 2))) :
    let γ := superquadSaving14 α
    let u := Nat.log 2 (12 * K)
    1 / 2 < (n : ℝ) ^ (1 + (α + 1 / 14) / 2) ∧
    12 * K ≤ 2 ^ (u + 2) ∧
    ((50 * (n + 1) * 2 ^ K : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ (1 - γ)) ∧
    ((2 * u + 1 : ℕ) : ℝ) * 2 *
        (2 * (n : ℝ) ^ (1 + (α + 1 / 14) / 2)) ^ (14 / 15 : ℝ) ≤ (n : ℝ) ^ (1 - γ) ∧
    (2 : ℝ) ^ ((K : ℝ) / 2) ≤ (2 : ℝ) ^ ((n : ℝ) ^ (1 - γ)) ∧
    (2 : ℝ) ^ (-((n : ℝ) ^ (1 - γ))) ≤ (2 / 3 : ℝ) / (2 : ℝ) ^ ((K : ℝ) / 2) := by
  set γ : ℝ := superquadSaving14 α with hγ_def
  set β : ℝ := (α + 1 / 14) / 2 with hβ_def
  set t : ℝ := (n : ℝ) ^ (1 + β) with ht_def
  set u : ℕ := Nat.log 2 (12 * K) with hu_def
  have hγ_pos : 0 < γ := superquadSaving14_pos hα
  have hγ_ub : γ ≤ 1 / 840 := by unfold superquadSaving14 at hγ_def; linarith
  have h1γ_half : (1 / 2 : ℝ) ≤ 1 - γ := by linarith
  have h12γ_half : (1 / 2 : ℝ) ≤ 1 - 2 * γ := by linarith
  have hn_unfold : 10 ^ 6 + ⌈(10000 / γ) ^ (1 / (20 * γ))⌉₊ ≤ n := hn
  have hn_ge_M1 : 10 ^ 6 ≤ n := le_trans (Nat.le_add_right _ _) hn_unfold
  have hn_ge_M2 : ⌈(10000 / γ) ^ (1 / (20 * γ))⌉₊ ≤ n := le_trans (Nat.le_add_left _ _) hn_unfold
  have hnR_1M : (1000000 : ℝ) ≤ n := by
    have hcast : ((10 ^ 6 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn_ge_M1
    norm_num at hcast
    exact_mod_cast hcast
  have hnR_pos : (0 : ℝ) < n := by linarith
  have hnR_ge1 : (1 : ℝ) ≤ n := by linarith
  have hn_20γ : 10000 / γ ≤ (n : ℝ) ^ (20 * γ) := by
    have hbase : (10000 / γ) ^ (1 / (20 * γ)) ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hn_ge_M2)
    have hpow := Real.rpow_le_rpow (by positivity) hbase (show (0 : ℝ) ≤ 20 * γ by positivity)
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity), Real.rpow_one] at hpow
    exact hpow
  have h10k_20γ : (10000 : ℝ) ≤ (n : ℝ) ^ (20 * γ) := by
    have : (10000 : ℝ) ≤ 10000 / γ := by
      rw [le_div_iff₀ hγ_pos]; linarith
    linarith
  have hn_29γ : (10000 : ℝ) ≤ (n : ℝ) ^ (29 * γ) :=
    h10k_20γ.trans (Real.rpow_le_rpow_of_exponent_le hnR_ge1 (by linarith))
  -- X = n^(1 - γ) ≥ 1000
  set X : ℝ := (n : ℝ) ^ (1 - γ) with hX_def
  have hX_ge_1000 : (1000 : ℝ) ≤ X := by
    have h1000 : (1000 : ℝ) = (1000000 : ℝ) ^ (1 / 2 : ℝ) := by
      have : (1000000 : ℝ) = (1000 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    calc (1000 : ℝ) = (1000000 : ℝ) ^ (1 / 2 : ℝ) := h1000
      _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) hnR_1M (by norm_num)
      _ ≤ (n : ℝ) ^ (1 - γ) := Real.rpow_le_rpow_of_exponent_le hnR_ge1 h1γ_half
  -- 1. 1 / 2 < t
  have ht_gt : 1 / 2 < t := by
    have h1β : (1 : ℝ) ≤ 1 + β := by dsimp [β]; linarith
    have ht1 : (1 : ℝ) ≤ t := Real.one_le_rpow hnR_ge1 (by linarith)
    linarith
  -- 2. 12 * K ≤ 2^(u + 2)
  have hu_pow : 12 * K ≤ 2 ^ (u + 2) := by
    have hlt : 12 * K < 2 ^ (u + 1) := Nat.lt_pow_succ_log_self (by norm_num) (12 * K)
    have hle : 2 ^ (u + 1) ≤ 2 ^ (u + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  -- Bound on K: K ≤ X / 4
  have hK_le_X4 : (K : ℝ) ≤ X / 4 := by
    have hdiv : 6 * (s : ℝ) / t ≤ X / 4 := by
      have hexp_eq : 2 + α - (1 + β) = (1 - γ) - 29 * γ := by
        dsimp [β, γ]; unfold superquadSaving14; ring
      have hst : 6 * (s : ℝ) / t ≤ 6 * ((n : ℝ) ^ (2 + α) / (n : ℝ) ^ (1 + β)) := by
        rw [mul_div_assoc]; gcongr
      rw [← Real.rpow_sub hnR_pos, hexp_eq, Real.rpow_sub hnR_pos, ← hX_def] at hst
      have h29_pos : 0 < (n : ℝ) ^ (29 * γ) := Real.rpow_pos_of_pos hnR_pos _
      have hrat : 6 * (X / (n : ℝ) ^ (29 * γ)) ≤ X / 4 := by
        rw [mul_div_assoc', div_le_div_iff₀ h29_pos (by norm_num)]
        have hX0 : 0 ≤ X := by linarith
        nlinarith
      exact hst.trans hrat
    exact hK.trans (max_le (by linarith) hdiv)
  -- 3. 50 * (n + 1) * 2^K ≤ 2^X
  have hm_le : ((50 * (n + 1) * 2 ^ K : ℕ) : ℝ) ≤ (2 : ℝ) ^ X := by
    have hlog2 : (0.69 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    set y : ℝ := (3 / 4 * X) * Real.log 2
    have hy0 : 0 ≤ y / 2 := by positivity
    have hexp_half : y / 2 ≤ Real.exp (y / 2) :=
      (by linarith : y / 2 ≤ y / 2 + 1).trans (Real.add_one_le_exp (y / 2))
    have hsq_exp : (y / 2) ^ 2 ≤ Real.exp y := by
      calc (y / 2) ^ 2 = (y / 2) * (y / 2) := sq _
        _ ≤ Real.exp (y / 2) * Real.exp (y / 2) :=
          mul_le_mul hexp_half hexp_half hy0 (Real.exp_nonneg _)
        _ = Real.exp (y / 2 + y / 2) := (Real.exp_add _ _).symm
        _ = Real.exp y := by congr 1; ring
    have hexp_eq : Real.exp y = (2 : ℝ) ^ (3 / 4 * X) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    have hX2 : (1000 : ℝ) * (n : ℝ) ≤ X ^ 2 := by
      have hsqX : X ^ 2 = (n : ℝ) * (n : ℝ) ^ (1 - 2 * γ) := by
        dsimp [X]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnR_pos.le]
        rw [show (1 - γ) * ((2 : ℕ) : ℝ) = 1 + (1 - 2 * γ) by push_cast; ring]
        rw [Real.rpow_add hnR_pos, Real.rpow_one]
      have hn12 : (1000 : ℝ) ≤ (n : ℝ) ^ (1 - 2 * γ) := by
        have h1000 : (1000 : ℝ) = (1000000 : ℝ) ^ (1 / 2 : ℝ) := by
          have : (1000000 : ℝ) = (1000 : ℝ) ^ (2 : ℕ) := by norm_num
          rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        calc (1000 : ℝ) = (1000000 : ℝ) ^ (1 / 2 : ℝ) := h1000
          _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) hnR_1M (by norm_num)
          _ ≤ (n : ℝ) ^ (1 - 2 * γ) := Real.rpow_le_rpow_of_exponent_le hnR_ge1 h12γ_half
      rw [hsqX]
      nlinarith
    have hy_ge : 50 * ((n : ℝ) + 1) ≤ (y / 2) ^ 2 := by
      have hc : (3 / 8 * (0.69 : ℝ)) ^ 2 * X ^ 2 ≤ (y / 2) ^ 2 := by
        dsimp [y]
        have h1 : 3 / 8 * (0.69 : ℝ) * X ≤ 3 / 4 * X * Real.log 2 / 2 := by
          have hX0 : 0 ≤ X := by linarith
          nlinarith
        have h0l : 0 ≤ 3 / 8 * (0.69 : ℝ) * X := by linarith
        have hsq := mul_le_mul h1 h1 h0l (by positivity)
        linarith [show (3 / 8 * (0.69 : ℝ)) ^ 2 * X ^ 2 =
            (3 / 8 * 0.69 * X) * (3 / 8 * 0.69 * X) by ring,
          show (3 / 4 * X * Real.log 2 / 2) ^ 2 =
            (3 / 4 * X * Real.log 2 / 2) * (3 / 4 * X * Real.log 2 / 2) by ring]
      nlinarith
    have h50_pow : 50 * ((n : ℝ) + 1) ≤ (2 : ℝ) ^ (3 / 4 * X) := by
      rw [← hexp_eq]; exact hy_ge.trans hsq_exp
    have h2K_pow : ((2 ^ K : ℕ) : ℝ) ≤ (2 : ℝ) ^ (1 / 4 * X) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    push_cast
    calc 50 * ((n : ℝ) + 1) * (2 : ℝ) ^ K
        = 50 * ((n : ℝ) + 1) * ((2 ^ K : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (2 : ℝ) ^ (3 / 4 * X) * (2 : ℝ) ^ (1 / 4 * X) := by gcongr
      _ = (2 : ℝ) ^ (3 / 4 * X + 1 / 4 * X) := (Real.rpow_add (by norm_num) _ _).symm
      _ = (2 : ℝ) ^ X := by congr 1; ring
  -- 4. Degree bound ≤ X
  have hdeg_le : ((2 * u + 1 : ℕ) : ℝ) * 2 * (2 * t) ^ (14 / 15 : ℝ) ≤ X := by
    have h12K_ne : 12 * K ≠ 0 := by omega
    have h2u_le : 2 ^ u ≤ 12 * K := Nat.pow_log_le_self 2 h12K_ne
    have hX_le_n : X ≤ (n : ℝ) := by
      calc X = (n : ℝ) ^ (1 - γ) := rfl
        _ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hnR_ge1 (by linarith)
        _ = (n : ℝ) := Real.rpow_one _
    have h2uR : (2 : ℝ) ^ u ≤ (n : ℝ) ^ (2 : ℕ) := by
      have h1 : (2 : ℝ) ^ u ≤ 12 * (K : ℝ) := by exact_mod_cast h2u_le
      have h2 : 12 * (K : ℝ) ≤ 3 * (n : ℝ) := by linarith
      nlinarith
    have hlog_u : (u : ℝ) * Real.log 2 ≤ 2 * Real.log (n : ℝ) := by
      have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ u) h2uR
      rwa [Real.log_pow, Real.log_pow, Nat.cast_ofNat] at hlog
    have hlog2_gt : (0.69 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hlogn_ge1 : 1 ≤ Real.log (n : ℝ) := by
      have he : Real.exp 1 ≤ (n : ℝ) := by
        have := Real.exp_one_lt_d9
        linarith
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) he
    have h2u1_log : ((2 * u + 1 : ℕ) : ℝ) ≤ 7 * Real.log (n : ℝ) := by
      push_cast
      have hu_pos : (0 : ℝ) ≤ u := Nat.cast_nonneg _
      nlinarith
    have hlog_rpow : (7 * γ) * Real.log (n : ℝ) ≤ (n : ℝ) ^ (7 * γ) := by
      rw [Real.rpow_def_of_pos hnR_pos]
      have h1 : (7 * γ) * Real.log (n : ℝ) ≤ Real.log (n : ℝ) * (7 * γ) + 1 := by linarith
      exact h1.trans (Real.add_one_le_exp _)
    have h2u1_rpow : ((2 * u + 1 : ℕ) : ℝ) ≤ (1 / γ) * (n : ℝ) ^ (7 * γ) := by
      have hdiv : Real.log (n : ℝ) ≤ (n : ℝ) ^ (7 * γ) / (7 * γ) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      calc ((2 * u + 1 : ℕ) : ℝ) ≤ 7 * Real.log (n : ℝ) := h2u1_log
        _ ≤ 7 * ((n : ℝ) ^ (7 * γ) / (7 * γ)) := by gcongr
        _ = (1 / γ) * (n : ℝ) ^ (7 * γ) := by field_simp
    have h2const : (2 : ℝ) * (2 : ℝ) ^ (14 / 15 : ℝ) ≤ 4 := by
      have h2 : (2 : ℝ) ^ (14 / 15 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      rw [Real.rpow_one] at h2
      linarith
    have ht_pow : (2 * t) ^ (14 / 15 : ℝ) =
        (2 : ℝ) ^ (14 / 15 : ℝ) * (n : ℝ) ^ ((1 - γ) - 27 * γ) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ht_def, ← Real.rpow_mul hnR_pos.le]
      congr 2
      dsimp [β, γ]; unfold superquadSaving14; ring
    have hn_20 : 4 / γ ≤ (n : ℝ) ^ (20 * γ) := by
      have hle1 : 4 / γ ≤ 10000 / γ := by
        rw [div_le_div_iff₀ hγ_pos hγ_pos]; linarith
      exact hle1.trans hn_20γ
    rw [ht_pow]
    calc ((2 * u + 1 : ℕ) : ℝ) * 2 *
          ((2 : ℝ) ^ (14 / 15 : ℝ) * (n : ℝ) ^ ((1 - γ) - 27 * γ))
        = ((2 * u + 1 : ℕ) : ℝ) * ((2 : ℝ) * (2 : ℝ) ^ (14 / 15 : ℝ)) *
          (n : ℝ) ^ ((1 - γ) - 27 * γ) := by ring
      _ ≤ ((1 / γ) * (n : ℝ) ^ (7 * γ)) * 4 *
          (n : ℝ) ^ ((1 - γ) - 27 * γ) := by gcongr
      _ = (4 / γ) * ((n : ℝ) ^ (7 * γ) * (n : ℝ) ^ ((1 - γ) - 27 * γ)) := by ring
      _ = (4 / γ) * (n : ℝ) ^ (7 * γ + ((1 - γ) - 27 * γ)) := by
          rw [← Real.rpow_add hnR_pos]
      _ = (4 / γ) * (n : ℝ) ^ ((1 - γ) - 20 * γ) := by
          congr 2; ring
      _ = ((4 / γ) / (n : ℝ) ^ (20 * γ)) * X := by
          rw [Real.rpow_sub hnR_pos, ← hX_def]; ring
      _ ≤ 1 * X := by
          gcongr
          rw [div_le_one (Real.rpow_pos_of_pos hnR_pos _)]
          exact hn_20
      _ = X := one_mul X
  -- 5. 2^(K / 2) ≤ 2^X
  have hl1_le : (2 : ℝ) ^ ((K : ℝ) / 2) ≤ (2 : ℝ) ^ X :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  -- 6. 2^(-X) ≤ (2 / 3) / 2^(K / 2)
  have hcorr_ge : (2 : ℝ) ^ (-X) ≤ (2 / 3 : ℝ) / (2 : ℝ) ^ ((K : ℝ) / 2) := by
    have h23 : (2 : ℝ) ^ (-1 : ℝ) ≤ 2 / 3 := by
      rw [Real.rpow_neg_one]; norm_num
    have hexp_le : (2 : ℝ) ^ (-X) ≤ (2 : ℝ) ^ (-1 - (K : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    calc (2 : ℝ) ^ (-X) ≤ (2 : ℝ) ^ (-1 - (K : ℝ) / 2) := hexp_le
      _ = (2 : ℝ) ^ (-1 : ℝ) / (2 : ℝ) ^ ((K : ℝ) / 2) := by
          rw [Real.rpow_sub (by norm_num)]
      _ ≤ (2 / 3 : ℝ) / (2 : ℝ) ^ ((K : ℝ) / 2) := by gcongr
  exact ⟨ht_gt, hu_pow, hm_le, hdeg_le, hl1_le, hcorr_ge⟩

/-- **Unconditional Super-Quadratic `B₂`-Formula Depth-3 (`SUM ∘ MOD₂ ∘ AND`) Reduction
(`0 ≤ α < 1 / 14`)**:
for every exponent `0 ≤ α < 1 / 14` (expanding the super-quadratic regime from `1 / 79` to
`1 / 14`), let `γ = superquadSaving14 α = (1 / 14 - α) / 60 > 0`. For every
`n ≥ superquadThreshold14 α` and every full-binary-basis Boolean formula `F : B2Formula n` of size
`(F.size : ℝ) ≤ n^(2 + α)`, there exists a deterministic depth-3 `SUM ∘ MOD₂ ∘ AND` representation
`A : ParitySumApprox n` such that:
* `A.Approximates F.eval (1 / 3)` (uniform `{±1}`-error `≤ 1/3`, hence `{0, 1}`-error `≤ 1/6`),
* `(A.m : ℝ) ≤ 2^(n^(1 - γ))` parity-of-AND terms,
* `(A.maxDegree : ℝ) ≤ n^(1 - γ)` bottom `𝔽₂`-polynomial degree, and
* `A.l1Weight ≤ 2^(n^(1 - γ))` top `ℓ₁`-weight. -/
theorem B2Formula.superquadratic_paritySumApprox_pow_14_15 {α : ℝ}
    (hα0 : 0 ≤ α) (hα : α < 1 / 14)
    {n : ℕ} (hn : superquadThreshold14 α ≤ n)
    (F : B2Formula n) (hF : (F.size : ℝ) ≤ (n : ℝ) ^ (2 + α)) :
    let γ := superquadSaving14 α
    ∃ A : ParitySumApprox n,
      A.Approximates F.eval (1 / 3) ∧
      (A.m : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ (1 - γ)) ∧
      (A.maxDegree : ℝ) ≤ (n : ℝ) ^ (1 - γ) ∧
      A.l1Weight ≤ (2 : ℝ) ^ ((n : ℝ) ^ (1 - γ)) := by
  set t : ℝ := (n : ℝ) ^ (1 + (α + 1 / 14) / 2)
  have ht_gt : 1 / 2 < t := by
    have hn1 : (1 : ℝ) ≤ n := by
      have hge : 10 ^ 6 ≤ n := le_trans (Nat.le_add_right _ _) hn
      exact_mod_cast le_trans (by norm_num : 1 ≤ 10 ^ 6) hge
    have ht1 : (1 : ℝ) ≤ t := Real.one_le_rpow hn1 (by linarith)
    linarith
  obtain ⟨K, hKpos, hKbound, hApprox⟩ := F.exists_paritySumApprox_of_cut_pow_14_15 t ht_gt
  obtain ⟨_, hu_pow, hm_le, hdeg_le, hl1_le, _⟩ :=
    superquad_numeric_bounds_14_15 hα0 hα hn hKpos hF hKbound
  obtain ⟨A, hAapp, hAm, hAdeg, hAl1⟩ := hApprox (Nat.log 2 (12 * K)) hu_pow
  refine ⟨A, hAapp, ?_, hAdeg.trans hdeg_le, hAl1.trans hl1_le⟩
  rw [hAm]
  exact hm_le

/-- **Unconditional Super-Quadratic `B₂`-Formula Low-Degree `𝔽₂`-Polynomial Walsh Correlation
(`0 ≤ α < 1 / 14`)**:
for every `0 ≤ α < 1 / 14` (`γ = superquadSaving14 α > 0`), every `n ≥ superquadThreshold14 α`, and
every `B₂`-formula `F : B2Formula n` of leaf size `(F.size : ℝ) ≤ n^(2 + α)`, there exists an
`𝔽₂`-polynomial `q` of total degree at most `n^(1 - γ)` achieving Walsh correlation
`f2PolyCorrelation F.eval q ≥ 2^(-n^(1 - γ))`. -/
theorem B2Formula.superquadratic_f2PolyCorrelation_pow_14_15 {α : ℝ}
    (hα0 : 0 ≤ α) (hα : α < 1 / 14)
    {n : ℕ} (hn : superquadThreshold14 α ≤ n)
    (F : B2Formula n) (hF : (F.size : ℝ) ≤ (n : ℝ) ^ (2 + α)) :
    let γ := superquadSaving14 α
    ∃ q : MvPolynomial (Fin n) (ZMod 2),
      (q.totalDegree : ℝ) ≤ (n : ℝ) ^ (1 - γ) ∧
      (2 : ℝ) ^ (-((n : ℝ) ^ (1 - γ))) ≤ f2PolyCorrelation F.eval q := by
  set t : ℝ := (n : ℝ) ^ (1 + (α + 1 / 14) / 2)
  have ht_gt : 1 / 2 < t := by
    have hn1 : (1 : ℝ) ≤ n := by
      have hge : 10 ^ 6 ≤ n := le_trans (Nat.le_add_right _ _) hn
      exact_mod_cast le_trans (by norm_num : 1 ≤ 10 ^ 6) hge
    have ht1 : (1 : ℝ) ≤ t := Real.one_le_rpow hn1 (by linarith)
    linarith
  obtain ⟨K, hKpos, hKbound, hCorr⟩ := F.exists_f2PolyCorrelation_of_cut_pow_14_15 t ht_gt
  obtain ⟨_, hu_pow, _, hdeg_le, _, hcorr_ge⟩ :=
    superquad_numeric_bounds_14_15 hα0 hα hn hKpos hF hKbound
  obtain ⟨q, hqdeg, hqcorr⟩ := hCorr (Nat.log 2 (12 * K)) hu_pow
  exact ⟨q, hqdeg.trans hdeg_le, hcorr_ge.trans hqcorr⟩

/-- **Super-Quadratic `B₂`-Formula Size Lower-Bound Criterion (`0 ≤ α < 1 / 14`)**:
for every `0 ≤ α < 1 / 14` (`γ = superquadSaving14 α > 0`) and `n ≥ superquadThreshold14 α`, if a
Boolean function `f : (Fin n → Bool) → Bool` has Walsh correlation strictly below `2^(-n^(1 - γ))`
with every `𝔽₂`-polynomial `q` of total degree at most `n^(1 - γ)`, then **every** full-binary-basis
(`B₂`) formula `F` computing `f` has super-quadratic leaf size `(F.size : ℝ) > n^(2 + α)`. -/
theorem B2Formula.superquadratic_size_gt_of_low_f2PolyCorrelation_pow_14_15
    {α : ℝ} (hα0 : 0 ≤ α) (hα : α < 1 / 14)
    {n : ℕ} (hn : superquadThreshold14 α ≤ n)
    (f : (Fin n → Bool) → Bool)
    (hlow : ∀ q : MvPolynomial (Fin n) (ZMod 2),
      (q.totalDegree : ℝ) ≤ (n : ℝ) ^ (1 - superquadSaving14 α) →
      f2PolyCorrelation f q < (2 : ℝ) ^ (-((n : ℝ) ^ (1 - superquadSaving14 α))))
    (F : B2Formula n) (hf : F.eval = f) :
    (n : ℝ) ^ (2 + α) < (F.size : ℝ) := by
  by_contra hle
  have hFle : (F.size : ℝ) ≤ (n : ℝ) ^ (2 + α) := le_of_not_gt hle
  obtain ⟨q, hqdeg, hqcorr⟩ := F.superquadratic_f2PolyCorrelation_pow_14_15 hα0 hα hn hFle
  rw [hf] at hqcorr
  exact not_lt_of_ge hqcorr (hlow q hqdeg)

end TruthMines.FullBasisFormulaDegree
