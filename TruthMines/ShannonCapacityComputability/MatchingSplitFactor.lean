import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import TruthMines.ShannonCapacityComputability.OrderedFitFactor

/-!
# Monochromatic Cross-Split and Matching-Split Theorems for Auxiliary-Factor Shannon Capacity

This file proves an algebraic extension of ordered fitting certificates beyond the
dimension-`2` circular-graph certificates (`χ_c < 3` pullback reach) of
Chen–Chen–Liang–Mao–Zuoning (`arXiv:2612.24294v1`, Theorem 26.1 & Lemma 26.2):

- **Homomorphism pullback** (`OrderedFit.pullback`): any graph homomorphism `φ : G →g H`
  pulls back an `OrderedFit` of `H` to an `OrderedFit` of `G` with the same certificate
  dimension `r` (hence matrix rank `≤ r`).
- **Unified Polynomial Span-Avoidance Lemma** (`shiftedLinVec_notMem_span`): degree-`1`
  polynomial vectors `X^c · (a_i + X b_i)` in `ℚ[X]_{≤ m}^2 ≅ ℚ^{2(m+1)}` avoid the span
  of all earlier adjacent copies whenever `b` is a valid slope assignment for `(G, ord)`
  (verified by evaluating the leading degree-`(c + 1)` coefficient, with no degree bound on `G`).
- **Arbitrary-Degree Monochromatic-Cross-Split Theorem** (`MonoCrossSplitCert`, generalizing
  `MatchingSplitCert` by removing both the block degree cap `≤ 2` and the partial-matching
  cross-degree cap `≤ 1`):
  For every finite graph `H` on `A ⊕ B` equipped with arbitrary-degree `SlopeOrder` witnesses on
  both induced blocks `H[A]` and `H[B]` (proper slope coloring and earlier-neighbor slope merge,
  with unrestricted vertex degrees) together with monochromatic cross-neighborhoods (`crossSlopeA`,
  `crossSlopeB`, which automatically force `H.CliqueFree 3`, proved in
  `MonoCrossSplitCert.cliqueFree_three`):
  1. `lexProd H m` admits a rational `OrderedFit` of certificate dimension `2(m + 1)`
     (rank `≤ 2(m + 1)`) for every `m ≥ 1` (`MonoCrossSplitCert.orderedFit_lexProd`);
  2. For every nonempty finite graph `G` admitting a homomorphism `G →g H`,
     `auxiliaryFactor G ≥ |V(G)| / 2` (`auxiliaryFactor_ge_half_of_hom_monoCrossSplit`);
  3. Whenever `G` also admits a symmetric fractional perfect matching (`IsFractionalPerfectMatching`)
     or an adjacent permutation `π : V ≃ V` (`∀ v, G.Adj v (π v)`), combining this lower bound with
     the fractional-perfect-matching upper and packing identities yields
     `auxiliaryFactor G = |V(G)| / 2` and `auxiliaryFactor G = fractionalIndependenceNumber G`
     (`auxiliaryFactor_eq_half_of_hom_monoCrossSplit_fractionalPerfectMatching`,
      `auxiliaryFactor_eq_fractionalIndependenceNumber_of_hom_monoCrossSplit_fractionalPerfectMatching`,
      `auxiliaryFactor_eq_half_of_hom_monoCrossSplit_adjEquiv`,
      `auxiliaryFactor_eq_fractionalIndependenceNumber_of_hom_monoCrossSplit_adjEquiv`), with the
     partial-matching specialization `MatchingSplitCert` preserved via
     `MatchingSplitCert.toMonoCrossSplitCert`.
-/

namespace TruthMines.ShannonCapacityComputability

open SimpleGraph Polynomial BigOperators

section HomPullback

variable {α β : Type*} {F : Type*} [Field F]

/-- Pull back an ordered fitting certificate along any graph homomorphism `φ : G →g H`. -/
def OrderedFit.pullback {G : SimpleGraph α} {H : SimpleGraph β} {r B : ℕ}
    (φ : G →g H) (cert : OrderedFit H F r B) : OrderedFit G F r B where
  U x := cert.U (φ x)
  V_vec x := cert.V_vec (φ x)
  score x := cert.score (φ x)
  diag x := cert.diag (φ x)
  adj_zero x y hadj hsc := cert.adj_zero (φ x) (φ y) (φ.map_rel hadj) hsc

/-- A graph homomorphism `φ : G →g H` lifts to `G ∘ K_m →g H ∘ K_m`. -/
def lexProdHom {G : SimpleGraph α} {H : SimpleGraph β} (φ : G →g H) (m : ℕ) :
    lexProd G m →g lexProd H m where
  toFun p := (φ p.1, p.2)
  map_rel' := by
    rintro ⟨u, c⟩ ⟨v, c'⟩ (hadj | ⟨rfl, hne⟩)
    · exact Or.inl (φ.map_rel hadj)
    · exact Or.inr ⟨rfl, hne⟩

/-- If `G ∘ K_m` admits an ordered fitting certificate over a field `F` of dimension `2m + c`
(for a fixed additive rank offset `c : ℕ`) for every `m ≥ 1`, then `Λ(G) ≥ |V(G)| / 2`. -/
theorem auxiliaryFactor_ge_half_of_lexProd_orderedFit_offset [Fintype α]
    (G : SimpleGraph α) (c : ℕ)
    (hfit : ∀ m : ℕ, 0 < m → ∃ B : ℕ, Nonempty (OrderedFit (lexProd G m) F (2 * m + c) B)) :
    (Fintype.card α : ℝ) / 2 ≤ auxiliaryFactor G := by
  classical
  by_cases hα : Nonempty α
  · have hbound : ∀ m : ℕ, 0 < m →
        ((m : ℝ) / (2 * (m : ℝ) + (c : ℝ))) * (Fintype.card α : ℝ) ≤ auxiliaryFactor G := by
      intro m hm
      obtain ⟨B, ⟨cert⟩⟩ := hfit m hm
      have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      have h1 := cert.auxiliaryFactor_ge (by omega)
      have h2 := auxiliaryFactor_lexProd_le G m
      have h3 := le_trans h1 h2
      simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add,
        Nat.cast_ofNat] at h3
      calc
        ((m : ℝ) / (2 * (m : ℝ) + (c : ℝ))) * (Fintype.card α : ℝ)
            = (Fintype.card α : ℝ) * (m : ℝ) / (2 * (m : ℝ) + (c : ℝ)) := by ring
        _ ≤ auxiliaryFactor G := h3
    have htend : Filter.Tendsto
        (fun m : ℕ => ((m : ℝ) / (2 * (m : ℝ) + (c : ℝ))) * (Fintype.card α : ℝ))
        Filter.atTop (nhds ((Fintype.card α : ℝ) / 2)) := by
      have hfrac : Filter.Tendsto (fun m : ℕ => (m : ℝ) / (2 * (m : ℝ) + (c : ℝ)))
          Filter.atTop (nhds (1 / 2)) := by
        have hinv : Filter.Tendsto (fun m : ℕ => (c : ℝ) / (m : ℝ)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have hden : Filter.Tendsto (fun m : ℕ => 2 + (c : ℝ) / (m : ℝ))
            Filter.atTop (nhds 2) := by
          simpa using hinv.const_add 2
        have hdiv : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / (2 + (c : ℝ) / (m : ℝ)))
            Filter.atTop (nhds (1 / 2)) :=
          tendsto_const_nhds.div hden (by norm_num)
        refine hdiv.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop 0] with m hm
        have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
        field_simp [hm_ne]
      simpa [div_eq_mul_inv, mul_comm] using hfrac.mul_const (Fintype.card α : ℝ)
    exact le_of_tendsto htend (by
      filter_upwards [Filter.eventually_gt_atTop 0] with m hm
      exact hbound m hm)
  · have hcard0 : Fintype.card α = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hα)
    rw [hcard0]
    simpa using auxiliaryFactor_nonneg G

/-- If `G ∘ K_m` admits an ordered fitting certificate of dimension `2(m + 1)` (rank `≤ 2(m + 1)`) for every `m ≥ 1`,
then `Λ(G) ≥ |V(G)| / 2`. -/
theorem auxiliaryFactor_ge_half_of_lexProd_orderedFit [Fintype α] [Nonempty α]
    (G : SimpleGraph α)
    (hfit : ∀ m : ℕ, 0 < m → ∃ B : ℕ, Nonempty (OrderedFit (lexProd G m) ℚ (2 * (m + 1)) B)) :
    (Fintype.card α : ℝ) / 2 ≤ auxiliaryFactor G :=
  auxiliaryFactor_ge_half_of_lexProd_orderedFit_offset (F := ℚ) G 2 (by
    intro m hm
    obtain ⟨B, ⟨cert⟩⟩ := hfit m hm
    exact ⟨B, ⟨by simpa [Nat.mul_add] using cert⟩⟩)

end HomPullback

section PolyModule

/-- 2D determinant on `ℚ × ℚ`. -/
def det₂ (u v : ℚ × ℚ) : ℚ := u.1 * v.2 - u.2 * v.1

/-- 90-degree rotation `J (x, y) = (y, -x)` on `ℚ × ℚ`. -/
def rotJ (u : ℚ × ℚ) : ℚ × ℚ := (u.2, -u.1)

lemma det₂_rotJ (u v : ℚ × ℚ) : det₂ (rotJ u) (rotJ v) = det₂ u v := by
  simp [det₂, rotJ]; ring

/-- Linear polynomial vector `a + X · b ∈ ℚ[X]²`. -/
noncomputable def linPoly (a b : ℚ × ℚ) : Polynomial ℚ × Polynomial ℚ :=
  (C a.1 + C b.1 * X, C a.2 + C b.2 * X)

/-- Evaluate a pair of polynomials `(p, q)` of degree `≤ m` into `Fin (2 * (m + 1)) → ℚ`. -/
def evalPolyPair (m : ℕ) (p q : Polynomial ℚ) : Fin (2 * (m + 1)) → ℚ :=
  fun k => if k.1 < m + 1 then p.coeff k.1 else q.coeff (k.1 - (m + 1))

lemma evalPolyPair_zero (m : ℕ) : evalPolyPair m 0 0 = 0 := by
  ext k; simp [evalPolyPair]

lemma evalPolyPair_add (m : ℕ) (p₁ q₁ p₂ q₂ : Polynomial ℚ) :
    evalPolyPair m (p₁ + p₂) (q₁ + q₂) = evalPolyPair m p₁ q₁ + evalPolyPair m p₂ q₂ := by
  ext k; simp only [evalPolyPair, Pi.add_apply]; split_ifs <;> simp

lemma evalPolyPair_smul (m : ℕ) (c : ℚ) (p q : Polynomial ℚ) :
    evalPolyPair m (C c * p) (C c * q) = c • evalPolyPair m p q := by
  ext k; simp only [evalPolyPair, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

lemma evalPolyPair_sum {ι : Type*} (m : ℕ) (s : Finset ι) (p q : ι → Polynomial ℚ) :
    evalPolyPair m (∑ i ∈ s, p i) (∑ i ∈ s, q i) = ∑ i ∈ s, evalPolyPair m (p i) (q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalPolyPair_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, evalPolyPair_add, ih]

lemma evalPolyPair_eq_zero_iff (m : ℕ) {p q : Polynomial ℚ}
    (hp : ∀ d, m < d → p.coeff d = 0) (hq : ∀ d, m < d → q.coeff d = 0) :
    evalPolyPair m p q = 0 → p = 0 ∧ q = 0 := by
  intro h
  constructor
  · ext d
    by_cases hd : d < m + 1
    · have hk := congrFun h ⟨d, by omega⟩
      simpa [evalPolyPair, hd] using hk
    · exact hp d (by omega)
  · ext d
    by_cases hd : d < m + 1
    · have hk := congrFun h ⟨m + 1 + d, by omega⟩
      have hnot : ¬ (m + 1 + d < m + 1) := by omega
      simpa [evalPolyPair, hnot] using hk
    · exact hq d (by omega)

/-- Shifted degree-1 polynomial vector `X^c · (a + X b)` embedded in `ℚ^{2(m+1)}`. -/
noncomputable def shiftedLinVec (m : ℕ) (a b : ℚ × ℚ) (c : Fin m) : Fin (2 * (m + 1)) → ℚ :=
  evalPolyPair m (X ^ c.1 * (linPoly a b).1) (X ^ c.1 * (linPoly a b).2)

/-- Cross-orthogonality: `X^c (a + X b)` and `X^{c'} (J b + X J a)` are identically orthogonal
in `ℚ^{2(m+1)}` for ALL `a, b : ℚ × ℚ` and ALL `c, c' : Fin m`. -/
theorem dotProd_shiftedLinVec_rotJ (m : ℕ) (a b : ℚ × ℚ) (c c' : Fin m) :
    dotProd (shiftedLinVec m a b c) (shiftedLinVec m (rotJ b) (rotJ a) c') = 0 := by
  unfold dotProd shiftedLinVec evalPolyPair linPoly rotJ
  -- Split sum over Fin (2 * (m + 1)) into first (m + 1) and second (m + 1) coordinates
  have hsplit : ∀ f : Fin (2 * (m + 1)) → ℚ,
      ∑ k : Fin (2 * (m + 1)), f k =
        ∑ d : Fin (m + 1), (f ⟨d.1, by omega⟩ + f ⟨m + 1 + d.1, by omega⟩) := by
    intro f
    have heq : ∑ d : Fin (m + 1), (f ⟨d.1, by omega⟩ + f ⟨m + 1 + d.1, by omega⟩) =
        ∑ d : Fin (m + 1), f ⟨d.1, by omega⟩ + ∑ d : Fin (m + 1), f ⟨m + 1 + d.1, by omega⟩ :=
      Finset.sum_add_distrib
    rw [heq]
    let e : Fin (m + 1) ⊕ Fin (m + 1) ≃ Fin (2 * (m + 1)) :=
      { toFun := Sum.elim (fun d => ⟨d.1, by omega⟩) (fun d => ⟨m + 1 + d.1, by omega⟩)
        invFun := fun k => if h : k.1 < m + 1 then Sum.inl ⟨k.1, h⟩ else Sum.inr ⟨k.1 - (m + 1), by omega⟩
        left_inv := by
          rintro (d | d)
          · simp [d.2]
          · have h : ¬ (m + 1 + d.1 < m + 1) := by omega
            simp [h]
        right_inv := by
          intro k
          by_cases h : k.1 < m + 1
          · simp [h]
          · simp only [h, ↓reduceDIte, Sum.elim_inr]
            apply Fin.ext
            dsimp
            omega }
    rw [← Equiv.sum_comp e f, Fintype.sum_sum_type]
    rfl
  rw [hsplit]
  -- Evaluate each degree-d term explicitly
  have hcoeff : ∀ (x y : ℚ) (r d : ℕ),
      (X ^ r * (C x + C y * X)).coeff d =
        (if d = r then x else 0) + (if d = r + 1 then y else 0) := by
    intro x y r d
    rw [mul_add, coeff_add, coeff_X_pow_mul', ← mul_assoc, mul_comm (X ^ r) (C y), mul_assoc,
        ← pow_succ, mul_comm (C y), coeff_X_pow_mul']
    simp only [coeff_C]
    by_cases h1 : d = r
    · subst h1
      have h2 : ¬ (d + 1 ≤ d) := by omega
      have h3 : ¬ (d = d + 1) := by omega
      simp [h2, h3]
    · by_cases h2 : d = r + 1
      · subst h2
        have h3 : r ≤ r + 1 := by omega
        have h4 : r + 1 - r ≠ 0 := by omega
        simp [h1, h3, h4]
      · by_cases hr : r ≤ d
        · have hsub1 : d - r ≠ 0 := by omega
          by_cases hr1 : r + 1 ≤ d
          · have hsub2 : d - (r + 1) ≠ 0 := by omega
            simp [h1, h2, hr, hr1, hsub1, hsub2]
          · simp [h1, h2, hr, hr1, hsub1]
        · have hr1 : ¬ (r + 1 ≤ d) := by omega
          simp [h1, h2, hr, hr1]
  have hterm : ∀ d : Fin (m + 1),
      (if (⟨d.1, by omega⟩ : Fin (2 * (m + 1))).1 < m + 1 then
        (X ^ c.1 * (C a.1 + C b.1 * X)).coeff d.1 else
        (X ^ c.1 * (C a.2 + C b.2 * X)).coeff (d.1 - (m + 1))) *
      (if (⟨d.1, by omega⟩ : Fin (2 * (m + 1))).1 < m + 1 then
        (X ^ c'.1 * (C b.2 + C a.2 * X)).coeff d.1 else
        (X ^ c'.1 * (C (-b.1) + C (-a.1) * X)).coeff (d.1 - (m + 1))) +
      (if (⟨m + 1 + d.1, by omega⟩ : Fin (2 * (m + 1))).1 < m + 1 then
        (X ^ c.1 * (C a.1 + C b.1 * X)).coeff (m + 1 + d.1) else
        (X ^ c.1 * (C a.2 + C b.2 * X)).coeff (m + 1 + d.1 - (m + 1))) *
      (if (⟨m + 1 + d.1, by omega⟩ : Fin (2 * (m + 1))).1 < m + 1 then
        (X ^ c'.1 * (C b.2 + C a.2 * X)).coeff (m + 1 + d.1) else
        (X ^ c'.1 * (C (-b.1) + C (-a.1) * X)).coeff (m + 1 + d.1 - (m + 1))) =
      ((if d.1 = c.1 ∧ d.1 = c'.1 then det₂ a b else 0) +
       (if d.1 = c.1 + 1 ∧ d.1 = c'.1 + 1 then -det₂ a b else 0)) := by
    intro d
    have hlt : d.1 < m + 1 := d.2
    have hnot : ¬ (m + 1 + d.1 < m + 1) := by omega
    simp only [hlt, hnot, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [hcoeff a.1 b.1 c.1 d.1, hcoeff b.2 a.2 c'.1 d.1,
        hcoeff a.2 b.2 c.1 d.1, hcoeff (-b.1) (-a.1) c'.1 d.1]
    split_ifs <;> (try omega) <;> simp [det₂] <;> ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  by_cases hcc : c = c'
  · subst hcc
    have hc1 : c.1 < m + 1 := by omega
    have hc2 : c.1 + 1 < m + 1 := by omega
    have hs1 : ∑ d : Fin (m + 1), (if d.1 = c.1 ∧ d.1 = c.1 then det₂ a b else 0) = det₂ a b := by
      rw [Finset.sum_eq_single ⟨c.1, hc1⟩]
      · simp
      · intro d _ hne
        have : d.1 ≠ c.1 := fun h => hne (Fin.ext h)
        simp [this]
      · simp
    have hs2 : ∑ d : Fin (m + 1), (if d.1 = c.1 + 1 ∧ d.1 = c.1 + 1 then -det₂ a b else 0) =
        -det₂ a b := by
      rw [Finset.sum_eq_single ⟨c.1 + 1, hc2⟩]
      · simp
      · intro d _ hne
        have : d.1 ≠ c.1 + 1 := fun h => hne (Fin.ext h)
        simp [this]
      · simp
    rw [hs1, hs2, add_neg_cancel]
  · have hne : c.1 ≠ c'.1 := fun h => hcc (Fin.ext h)
    have hs1 : ∑ d : Fin (m + 1), (if d.1 = c.1 ∧ d.1 = c'.1 then det₂ a b else 0) = 0 :=
      Finset.sum_eq_zero fun d _ => by
        split_ifs with h
        · exact absurd (h.1.symm.trans h.2) hne
        · rfl
    have hs2 : ∑ d : Fin (m + 1), (if d.1 = c.1 + 1 ∧ d.1 = c'.1 + 1 then -det₂ a b else 0) = 0 :=
      Finset.sum_eq_zero fun d _ => by
        split_ifs with h
        · exact absurd (by omega : c.1 = c'.1) hne
        · rfl
    rw [hs1, hs2, add_zero]

/-- Coefficient formula for a shifted linear polynomial `X^r * (x + y X)`. -/
private lemma coeff_X_pow_mul_lin (x y : ℚ) (r d : ℕ) :
    (X ^ r * (C x + C y * X)).coeff d =
      (if d = r then x else 0) + (if d = r + 1 then y else 0) := by
  rw [mul_add, coeff_add, coeff_X_pow_mul', ← mul_assoc, mul_comm (X ^ r) (C y), mul_assoc,
      ← pow_succ, mul_comm (C y), coeff_X_pow_mul']
  simp only [coeff_C]
  by_cases h1 : d = r
  · subst h1
    have h2 : ¬ (d + 1 ≤ d) := by omega
    have h3 : ¬ (d = d + 1) := by omega
    simp [h2, h3]
  · by_cases h2 : d = r + 1
    · subst h2
      have h3 : r ≤ r + 1 := by omega
      have h4 : r + 1 - r ≠ 0 := by omega
      simp [h1, h3, h4]
    · by_cases hr : r ≤ d
      · have hsub1 : d - r ≠ 0 := by omega
        by_cases hr1 : r + 1 ≤ d
        · have hsub2 : d - (r + 1) ≠ 0 := by omega
          simp [h1, h2, hr, hr1, hsub1, hsub2]
        · simp [h1, h2, hr, hr1, hsub1]
      · have hr1 : ¬ (r + 1 ≤ d) := by omega
        simp [h1, h2, hr, hr1]

/-- **Arbitrary-Degree Polynomial Span-Avoidance Lemma (Degree-`(c₀ + 1)` Leading-Slope Determinant)**:
For any finite graph `G` on `ι` (of unrestricted vertex degree), linear score `ord : ι → ℕ`,
and vectors `v_i(X) = a_i + X b_i` such that:
- `b i₀ ≠ 0`,
- `det₂ (b u) (b i₀) ≠ 0` for every neighbor `u` of `i₀`,
- `det₂ (b u) (b w) = 0` whenever `u, w` are two earlier neighbors of `i₀`
  (`ord u < ord i₀` and `ord w < ord i₀`),
then for every copy `c₀ : Fin m`, `shiftedLinVec m (a i₀) (b i₀) c₀` lies outside the `ℚ`-span of
all earlier adjacent copies `(u, c')` in the copy-interleaved order `(c', ord u) < (c₀, ord i₀)`. -/
theorem shiftedLinVec_notMem_span {ι : Type*} [Fintype ι]
    (G : SimpleGraph ι) (ord : ι → ℕ) (a b : ι → ℚ × ℚ)
    (m : ℕ) (i₀ : ι) (c₀ : Fin m)
    (hb_ne : b i₀ ≠ 0)
    (hproper : ∀ u, G.Adj i₀ u → det₂ (b u) (b i₀) ≠ 0)
    (hmerge : ∀ u w, G.Adj i₀ u → G.Adj i₀ w → ord u < ord i₀ → ord w < ord i₀ → det₂ (b u) (b w) = 0) :
    shiftedLinVec m (a i₀) (b i₀) c₀ ∉
      Submodule.span ℚ { v : Fin (2 * (m + 1)) → ℚ |
        ∃ p : ι × Fin m,
          (p.2.1 < c₀.1 ∨ (p.2.1 = c₀.1 ∧ ord p.1 < ord i₀)) ∧
          (lexProd G m).Adj p (i₀, c₀) ∧
          v = shiftedLinVec m (a p.1) (b p.1) p.2 } := by
  classical
  intro hmem
  let S : Finset (ι × Fin m) := Finset.univ.filter fun p =>
    (p.2.1 < c₀.1 ∨ (p.2.1 = c₀.1 ∧ ord p.1 < ord i₀)) ∧ (lexProd G m).Adj p (i₀, c₀)
  have hsub : { v : Fin (2 * (m + 1)) → ℚ |
      ∃ p : ι × Fin m,
        (p.2.1 < c₀.1 ∨ (p.2.1 = c₀.1 ∧ ord p.1 < ord i₀)) ∧
        (lexProd G m).Adj p (i₀, c₀) ∧
        v = shiftedLinVec m (a p.1) (b p.1) p.2 } =
      Set.range (fun p : S => shiftedLinVec m (a p.1.1) (b p.1.1) p.1.2) := by
    ext v
    simp only [Set.mem_setOf_eq, Set.mem_range, Subtype.exists, S, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p, hord, hadj, rfl⟩; exact ⟨p, ⟨hord, hadj⟩, rfl⟩
    · rintro ⟨p, ⟨hord, hadj⟩, rfl⟩; exact ⟨p, hord, hadj, rfl⟩
  rw [hsub, Submodule.mem_span_range_iff_exists_fun] at hmem
  rcases hmem with ⟨α, hα⟩
  let coef : ι → Fin m → ℚ := fun u c' =>
    if h : (u, c') ∈ S then α ⟨(u, c'), h⟩ else 0
  let f : ι → Polynomial ℚ := fun u => ∑ c' : Fin m, C (coef u c') * X ^ c'.1
  have hsum_eq : ∑ p : S, α p • shiftedLinVec m (a p.1.1) (b p.1.1) p.1.2 =
      evalPolyPair m (∑ u : ι, f u * (linPoly (a u) (b u)).1)
                     (∑ u : ι, f u * (linPoly (a u) (b u)).2) := by
    rw [evalPolyPair_sum]
    have hinner : ∀ u : ι,
        evalPolyPair m (f u * (linPoly (a u) (b u)).1) (f u * (linPoly (a u) (b u)).2) =
          ∑ c' : Fin m, coef u c' • shiftedLinVec m (a u) (b u) c' := by
      intro u
      simp only [f, Finset.sum_mul, evalPolyPair_sum]
      refine Finset.sum_congr rfl fun c' _ => ?_
      simp only [mul_assoc, shiftedLinVec, evalPolyPair_smul]
    simp_rw [hinner]
    rw [← Fintype.sum_prod_type']
    symm
    calc
      ∑ p : ι × Fin m, coef p.1 p.2 • shiftedLinVec m (a p.1) (b p.1) p.2
          = ∑ p ∈ S, coef p.1 p.2 • shiftedLinVec m (a p.1) (b p.1) p.2 := by
            symm
            refine Finset.sum_subset (Finset.subset_univ S) fun p _ hp => ?_
            simp [coef, hp]
      _ = ∑ p : S, α p • shiftedLinVec m (a p.1.1) (b p.1.1) p.1.2 := by
            rw [← Finset.sum_coe_sort S]
            refine Finset.sum_congr rfl fun p _ => ?_
            simp [coef, p.2]
  rw [hsum_eq] at hα
  -- Evaluate coordinate `c₀.1 + 1 ≤ m` of `evalPolyPair m` in both polynomial slots directly!
  have hc_lt : c₀.1 + 1 < m + 1 := Nat.succ_lt_succ c₀.2
  have h1 := congrFun hα ⟨c₀.1 + 1, by omega⟩
  have h2 := congrFun hα ⟨(m + 1) + (c₀.1 + 1), by omega⟩
  have hnot_lt : ¬ ((m + 1) + (c₀.1 + 1) < m + 1) := by omega
  simp only [shiftedLinVec, evalPolyPair, hc_lt, hnot_lt, ↓reduceIte,
    Nat.add_sub_cancel_left] at h1 h2
  have hterm_coeff : ∀ (u : ι) (x y : ℚ),
      (f u * (C x + C y * X)).coeff (c₀.1 + 1) = coef u c₀ * y := by
    intro u x y
    simp only [f, Finset.sum_mul, finsetSum_coeff, mul_assoc, coeff_C_mul, coeff_X_pow_mul_lin]
    rw [Finset.sum_eq_single c₀]
    · simp
    · intro c' _ hc'
      by_cases hmemS : (u, c') ∈ S
      · have hord := (Finset.mem_filter.mp hmemS).2.1
        dsimp only at hord
        have hne1 : c₀.1 + 1 ≠ c'.1 := by rcases hord with h | ⟨h, _⟩ <;> omega
        have hne2 : c₀.1 ≠ c'.1 := fun heq => hc' (Fin.ext heq.symm)
        simp [hne1, hne2]
      · simp [coef, hmemS]
    · simp
  simp only [linPoly, finsetSum_coeff, coeff_X_pow_mul_lin, hterm_coeff] at h1 h2
  have hne0 : c₀.1 + 1 ≠ c₀.1 := by omega
  simp only [hne0, ↓reduceIte, zero_add] at h1 h2
  have hcoef_prop : ∀ u : ι, coef u c₀ ≠ 0 → G.Adj i₀ u ∧ ord u < ord i₀ := by
    intro u hnz
    have hmemS : (u, c₀) ∈ S := by
      by_contra hnot
      simp [coef, hnot] at hnz
    rcases (Finset.mem_filter.mp hmemS).2 with ⟨hord, hadj⟩
    dsimp only at hord
    have hlt : ord u < ord i₀ := by
      rcases hord with h | ⟨_, h⟩
      · omega
      · exact h
    have hadjG : G.Adj i₀ u := by
      rcases hadj with hG | ⟨_, hne_c⟩
      · exact hG.symm
      · exact absurd rfl hne_c
    exact ⟨hadjG, hlt⟩
  by_cases hex : ∃ u₀ : ι, coef u₀ c₀ ≠ 0
  · rcases hex with ⟨u₀, hu₀_nz⟩
    obtain ⟨hadj₀, hord₀⟩ := hcoef_prop u₀ hu₀_nz
    have hdet_ne : det₂ (b u₀) (b i₀) ≠ 0 := hproper u₀ hadj₀
    have hdet_zero : det₂ (b u₀) (b i₀) = 0 := by
      unfold det₂
      rw [← h1, ← h2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun u _ => ?_
      by_cases huz : coef u c₀ = 0
      · simp [huz]
      · obtain ⟨hadj_u, hord_u⟩ := hcoef_prop u huz
        have hm := hmerge u₀ u hadj₀ hadj_u hord₀ hord_u
        unfold det₂ at hm
        linear_combination coef u c₀ * hm
    exact hdet_ne hdet_zero
  · push Not at hex
    have hb1 : (b i₀).1 = 0 := by
      rw [← h1]
      exact Finset.sum_eq_zero fun u _ => by simp [hex u]
    have hb2 : (b i₀).2 = 0 := by
      rw [← h2]
      exact Finset.sum_eq_zero fun u _ => by simp [hex u]
    exact hb_ne (Prod.ext hb1 hb2)

end PolyModule

section MatchingSplitTheorem

/-- A valid slope-and-order assignment for an arbitrary-degree graph `G`:
- `ord : α → Fin (bound + 1)` separates adjacent vertices;
- `slope : α → ℚ` is a proper coloring of `G` (distinct on every edge);
- whenever `i` has two earlier neighbors `u, w` (`ord u < ord i` and `ord w < ord i`),
  `slope u = slope w`. -/
structure SlopeOrder {α : Type*} (G : SimpleGraph α) where
  bound : ℕ
  ord : α → Fin (bound + 1)
  slope : α → ℚ
  ord_ne : ∀ u v, G.Adj u v → ord u ≠ ord v
  proper : ∀ u v, G.Adj u v → slope u ≠ slope v
  merge : ∀ i u w, G.Adj i u → G.Adj i w → (ord u).1 < (ord i).1 → (ord w).1 < (ord i).1 →
    slope u = slope w

/-- **Monochromatic-Cross-Split Certificate**:
A graph `H` on `A ⊕ B` whose induced subgraphs `H[A]` and `H[B]` admit arbitrary-degree
`SlopeOrder`s and whose cross-edges `E(A, B)` have monochromatic cross-neighborhoods
(every `a ∈ A` sees at most one `B`-slope `crossSlopeA a` among its cross-neighbors in `B`,
and every `b ∈ B` sees at most one `A`-slope `crossSlopeB b` among its cross-neighbors in `A`). -/
structure MonoCrossSplitCert {A B : Type*} (H : SimpleGraph (A ⊕ B)) where
  slopeA : SlopeOrder (H.comap Sum.inl)
  slopeB : SlopeOrder (H.comap Sum.inr)
  crossSlopeA : A → ℚ
  crossSlopeB : B → ℚ
  cross_adj : ∀ a b, H.Adj (Sum.inl a) (Sum.inr b) →
    crossSlopeA a = slopeB.slope b ∧ crossSlopeB b = slopeA.slope a

/-- **Core Certificate-Dimension `2(m + 1)` Theorem for Monochromatic-Cross-Split Graphs**:
Every finite graph `H` with a `MonoCrossSplitCert` satisfies that `lexProd H m` admits
a rational `OrderedFit` of certificate dimension `2 * (m + 1)` (matrix rank `≤ 2 * (m + 1)`)
for every `m ≥ 1`. -/
noncomputable def MonoCrossSplitCert.orderedFit_lexProd {A B : Type*} [Fintype A] [Fintype B]
    {H : SimpleGraph (A ⊕ B)} (cert : MonoCrossSplitCert H) (m : ℕ) (_hm : 0 < m) :
    OrderedFit (lexProd H m) ℚ (2 * (m + 1))
      ((m * (cert.slopeA.bound + 1)) + (m * (cert.slopeB.bound + 1)) + 1) := by
  classical
  let e : (A ⊕ B) × Fin m ≃ (A × Fin m) ⊕ (B × Fin m) := Equiv.sumProdDistrib A B (Fin m)
  let H_m : SimpleGraph ((A × Fin m) ⊕ (B × Fin m)) := (lexProd H m).comap e.symm
  let vecA : A → ℚ × ℚ := fun a => (1, cert.crossSlopeA a)
  let slpA : A → ℚ × ℚ := fun a => (1, cert.slopeA.slope a)
  let vecB : B → ℚ × ℚ := fun b => (1, cert.slopeB.slope b)
  let slpB : B → ℚ × ℚ := fun b => (1, cert.crossSlopeB b)
  let R : A × Fin m → Fin (2 * (m + 1)) → ℚ := fun p =>
    shiftedLinVec m (vecA p.1) (slpA p.1) p.2
  let L : B × Fin m → Fin (2 * (m + 1)) → ℚ := fun q =>
    shiftedLinVec m (rotJ (slpB q.1)) (rotJ (vecB q.1)) q.2
  let bA : ℕ := m * (cert.slopeA.bound + 1)
  let bB : ℕ := m * (cert.slopeB.bound + 1)
  let sA : A × Fin m → Fin (bA + 1) := fun p =>
    ⟨p.2.1 * (cert.slopeA.bound + 1) + (cert.slopeA.ord p.1).1, by
      have hc : p.2.1 + 1 ≤ m := p.2.2
      have ho : (cert.slopeA.ord p.1).1 < cert.slopeA.bound + 1 := (cert.slopeA.ord p.1).2
      have hmul : p.2.1 * (cert.slopeA.bound + 1) + (cert.slopeA.bound + 1) ≤
          m * (cert.slopeA.bound + 1) := by
        calc
          p.2.1 * (cert.slopeA.bound + 1) + (cert.slopeA.bound + 1)
              = (p.2.1 + 1) * (cert.slopeA.bound + 1) := by ring
          _ ≤ m * (cert.slopeA.bound + 1) := Nat.mul_le_mul_right _ hc
      omega⟩
  let sB : B × Fin m → Fin (bB + 1) := fun q =>
    ⟨bB - (q.2.1 * (cert.slopeB.bound + 1) + (cert.slopeB.ord q.1).1), by omega⟩
  have hsB_le : ∀ q : B × Fin m,
      q.2.1 * (cert.slopeB.bound + 1) + (cert.slopeB.ord q.1).1 ≤ bB := by
    intro q
    have hc : q.2.1 + 1 ≤ m := q.2.2
    have ho : (cert.slopeB.ord q.1).1 < cert.slopeB.bound + 1 := (cert.slopeB.ord q.1).2
    have hmul : (q.2.1 + 1) * (cert.slopeB.bound + 1) ≤ m * (cert.slopeB.bound + 1) :=
      Nat.mul_le_mul_right _ hc
    dsimp only [bB]
    nlinarith
  have he_inl : ∀ (a : A) (c : Fin m), e.symm (Sum.inl (a, c)) = (Sum.inl a, c) := fun _ _ => rfl
  have he_inr : ∀ (b : B) (c : Fin m), e.symm (Sum.inr (b, c)) = (Sum.inr b, c) := fun _ _ => rfl
  have hfit_m : OrderedFit H_m ℚ (2 * (m + 1)) (bA + bB + 1) :=
    OrderedFit.of_twoBlock H_m R L sA sB
      (by
        rintro ⟨a₁, c₁⟩ ⟨a₂, c₂⟩ hadj heq
        have hval := congrArg Fin.val heq
        simp only [sA] at hval
        have ho1 := (cert.slopeA.ord a₁).2
        have ho2 := (cert.slopeA.ord a₂).2
        have hdiv : c₁.1 = c₂.1 ∧ (cert.slopeA.ord a₁).1 = (cert.slopeA.ord a₂).1 := by
          have hq1 : (c₁.1 * (cert.slopeA.bound + 1) + (cert.slopeA.ord a₁).1) /
              (cert.slopeA.bound + 1) = c₁.1 := by
            rw [mul_comm c₁.1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ho1, add_zero]
          have hq2 : (c₂.1 * (cert.slopeA.bound + 1) + (cert.slopeA.ord a₂).1) /
              (cert.slopeA.bound + 1) = c₂.1 := by
            rw [mul_comm c₂.1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ho2, add_zero]
          have hc : c₁.1 = c₂.1 := by rw [← hq1, ← hq2, hval]
          exact ⟨hc, by rw [hc] at hval; omega⟩
        simp only [H_m, SimpleGraph.comap_adj, he_inl, lexProd] at hadj
        rcases hadj with hG | ⟨ha, hc⟩
        · exact cert.slopeA.ord_ne a₁ a₂ hG (Fin.ext hdiv.2)
        · exact hc (Fin.ext hdiv.1))
      (by
        rintro ⟨b₁, c₁⟩ ⟨b₂, c₂⟩ hadj heq
        have hval := congrArg Fin.val heq
        simp only [sB] at hval
        have hle1 := hsB_le (b₁, c₁)
        have hle2 := hsB_le (b₂, c₂)
        simp only at hle1 hle2
        have hval' : c₁.1 * (cert.slopeB.bound + 1) + (cert.slopeB.ord b₁).1 =
            c₂.1 * (cert.slopeB.bound + 1) + (cert.slopeB.ord b₂).1 := by omega
        have ho1 := (cert.slopeB.ord b₁).2
        have ho2 := (cert.slopeB.ord b₂).2
        have hq1 : (c₁.1 * (cert.slopeB.bound + 1) + (cert.slopeB.ord b₁).1) /
            (cert.slopeB.bound + 1) = c₁.1 := by
          rw [mul_comm c₁.1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ho1, add_zero]
        have hq2 : (c₂.1 * (cert.slopeB.bound + 1) + (cert.slopeB.ord b₂).1) /
            (cert.slopeB.bound + 1) = c₂.1 := by
          rw [mul_comm c₂.1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ho2, add_zero]
        have hc : c₁.1 = c₂.1 := by rw [← hq1, ← hq2, hval']
        have ho : (cert.slopeB.ord b₁).1 = (cert.slopeB.ord b₂).1 := by rw [hc] at hval'; omega
        simp only [H_m, SimpleGraph.comap_adj, he_inr, lexProd] at hadj
        rcases hadj with hG | ⟨hb, hcn⟩
        · exact cert.slopeB.ord_ne b₁ b₂ hG (Fin.ext ho)
        · exact hcn (Fin.ext hc))
      (by
        rintro ⟨a, c⟩ ⟨b, c'⟩ hadj
        simp only [H_m, SimpleGraph.comap_adj, he_inl, he_inr, lexProd] at hadj
        have hcross : H.Adj (Sum.inl a) (Sum.inr b) := by
          rcases hadj with h | ⟨h, _⟩
          · exact h
          · exact absurd h (by simp)
        obtain ⟨hsA_eq, htB_eq⟩ := cert.cross_adj a b hcross
        have hvec : vecA a = vecB b := Prod.ext rfl hsA_eq
        have hslp : slpA a = slpB b := Prod.ext rfl htB_eq.symm
        simp only [R, L, hvec, hslp]
        exact dotProd_shiftedLinVec_rotJ m (vecB b) (slpB b) c c')
      (by
        rintro ⟨a₀, c₀⟩ hmem
        have hnot := shiftedLinVec_notMem_span (H.comap Sum.inl)
          (fun a => (cert.slopeA.ord a).1) vecA slpA m a₀ c₀
          (by simp [slpA])
          (by
            intro u hu
            simp only [det₂, slpA, one_mul, mul_one]
            exact sub_ne_zero.mpr (cert.slopeA.proper a₀ u hu))
          (by
            intro u w hu hw hord_u hord_w
            simp only [det₂, slpA, one_mul, mul_one]
            rw [cert.slopeA.merge a₀ u w hu hw hord_u hord_w, sub_self])
        apply hnot
        refine Submodule.span_mono ?_ hmem
        rintro v ⟨⟨a', c'⟩, hlt, hadj, rfl⟩
        refine ⟨(a', c'), ?_, ?_, rfl⟩
        · simp only [sA] at hlt
          have ho' := (cert.slopeA.ord a').2
          have ho0 := (cert.slopeA.ord a₀).2
          by_cases hc : c'.1 < c₀.1
          · exact Or.inl hc
          · right
            have hce : c'.1 = c₀.1 := by
              by_contra hne
              have hgt : c₀.1 + 1 ≤ c'.1 := by omega
              have hmul : (c₀.1 + 1) * (cert.slopeA.bound + 1) ≤
                  c'.1 * (cert.slopeA.bound + 1) :=
                Nat.mul_le_mul_right _ hgt
              nlinarith
            refine ⟨hce, ?_⟩
            dsimp only
            rw [hce] at hlt
            omega
        · simp only [H_m, SimpleGraph.comap_adj, he_inl, lexProd] at hadj
          rcases hadj with hG | ⟨ha, hc⟩
          · exact Or.inl hG
          · exact Or.inr ⟨Sum.inl.inj ha, hc⟩)
      (by
        rintro ⟨b₀, c₀⟩ hmem
        have hnot := shiftedLinVec_notMem_span (H.comap Sum.inr)
          (fun b => (cert.slopeB.ord b).1) (fun b => rotJ (slpB b)) (fun b => rotJ (vecB b)) m b₀ c₀
          (by simp [rotJ, vecB])
          (by
            intro u hu
            rw [det₂_rotJ]
            simp only [det₂, vecB, one_mul, mul_one]
            exact sub_ne_zero.mpr (cert.slopeB.proper b₀ u hu))
          (by
            intro u w hu hw hord_u hord_w
            rw [det₂_rotJ]
            simp only [det₂, vecB, one_mul, mul_one]
            rw [cert.slopeB.merge b₀ u w hu hw hord_u hord_w, sub_self])
        apply hnot
        refine Submodule.span_mono ?_ hmem
        rintro v ⟨⟨b', c'⟩, hlt, hadj, rfl⟩
        refine ⟨(b', c'), ?_, ?_, rfl⟩
        · simp only [sB] at hlt
          have hle0 := hsB_le (b₀, c₀)
          have hle' := hsB_le (b', c')
          simp only at hle0 hle'
          have hlt' : c'.1 * (cert.slopeB.bound + 1) + (cert.slopeB.ord b').1 <
              c₀.1 * (cert.slopeB.bound + 1) + (cert.slopeB.ord b₀).1 := by omega
          have ho' := (cert.slopeB.ord b').2
          have ho0 := (cert.slopeB.ord b₀).2
          by_cases hc : c'.1 < c₀.1
          · exact Or.inl hc
          · right
            have hce : c'.1 = c₀.1 := by
              by_contra hne
              have hgt : c₀.1 + 1 ≤ c'.1 := by omega
              have hmul : (c₀.1 + 1) * (cert.slopeB.bound + 1) ≤
                  c'.1 * (cert.slopeB.bound + 1) :=
                Nat.mul_le_mul_right _ hgt
              nlinarith
            refine ⟨hce, ?_⟩
            dsimp only
            rw [hce] at hlt'
            omega
        · simp only [H_m, SimpleGraph.comap_adj, he_inr, lexProd] at hadj
          rcases hadj with hG | ⟨hb, hc⟩
          · exact Or.inl hG.symm
          · exact Or.inr ⟨(Sum.inr.inj hb).symm, hc.symm⟩)
  exact hfit_m.pullback
    { toFun := e
      map_rel' := by
        intro x y h
        simp only [H_m, SimpleGraph.comap_adj, Equiv.symm_apply_apply]
        exact h }

/-- **Universal Homomorphism Pullback Theorem for Monochromatic-Cross-Split Graphs**:
For EVERY finite graph `G` admitting a homomorphism `φ : G →g H` into a graph `H`
with a `MonoCrossSplitCert`, `Λ(G) ≥ |V(G)| / 2`. -/
theorem auxiliaryFactor_ge_half_of_hom_monoCrossSplit {V A B : Type*}
    [Fintype V] [Nonempty V] [Fintype A] [Fintype B]
    {G : SimpleGraph V} {H : SimpleGraph (A ⊕ B)}
    (φ : G →g H) (cert : MonoCrossSplitCert H) :
    (Fintype.card V : ℝ) / 2 ≤ auxiliaryFactor G := by
  apply auxiliaryFactor_ge_half_of_lexProd_orderedFit G
  intro m hm
  exact ⟨_, ⟨(cert.orderedFit_lexProd m hm).pullback (lexProdHom φ m)⟩⟩

/-- Any graph admitting a `SlopeOrder` is triangle-free. -/
theorem SlopeOrder.cliqueFree_three {α : Type*} {G : SimpleGraph α} (so : SlopeOrder G) :
    G.CliqueFree 3 := by
  classical
  intro C hC
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hC.2
  have hclq := hC.1
  have hxy_adj : G.Adj x y := hclq (by simp) (by simp) hxy
  have hxz_adj : G.Adj x z := hclq (by simp) (by simp) hxz
  have hyz_adj : G.Adj y z := hclq (by simp) (by simp) hyz
  have hox : (so.ord x).1 ≠ (so.ord y).1 := fun h => so.ord_ne x y hxy_adj (Fin.ext h)
  have hoy : (so.ord y).1 ≠ (so.ord z).1 := fun h => so.ord_ne y z hyz_adj (Fin.ext h)
  have hoz : (so.ord x).1 ≠ (so.ord z).1 := fun h => so.ord_ne x z hxz_adj (Fin.ext h)
  by_cases h1 : (so.ord x).1 < (so.ord y).1
  · by_cases h2 : (so.ord y).1 < (so.ord z).1
    · exact so.proper x y hxy_adj (so.merge z x y hxz_adj.symm hyz_adj.symm (by omega) h2)
    · exact so.proper x z hxz_adj (so.merge y x z hxy_adj.symm hyz_adj h1 (by omega))
  · by_cases h2 : (so.ord x).1 < (so.ord z).1
    · exact so.proper x y hxy_adj (so.merge z x y hxz_adj.symm hyz_adj.symm h2 (by omega))
    · exact so.proper y z hyz_adj (so.merge x y z hxy_adj hxz_adj (by omega) (by omega))

/-- Any graph admitting a `MonoCrossSplitCert` is automatically triangle-free. -/
theorem MonoCrossSplitCert.cliqueFree_three {A B : Type*} {H : SimpleGraph (A ⊕ B)}
    (cert : MonoCrossSplitCert H) : H.CliqueFree 3 := by
  classical
  intro C hC
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hC.2
  have hclq := hC.1
  have hxy_adj : H.Adj x y := hclq (by simp) (by simp) hxy
  have hxz_adj : H.Adj x z := hclq (by simp) (by simp) hxz
  have hyz_adj : H.Adj y z := hclq (by simp) (by simp) hyz
  rcases x with a₁ | b₁ <;> rcases y with a₂ | b₂ <;> rcases z with a₃ | b₃
  · have hne12 : a₁ ≠ a₂ := fun h => hxy (congrArg Sum.inl h)
    have hne13 : a₁ ≠ a₃ := fun h => hxz (congrArg Sum.inl h)
    have hne23 : a₂ ≠ a₃ := fun h => hyz (congrArg Sum.inl h)
    refine cert.slopeA.cliqueFree_three ({a₁, a₂, a₃} : Finset A) ⟨?_, ?_⟩
    · intro u hu v hv huv
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · exact absurd rfl huv
      · exact hxy_adj
      · exact hxz_adj
      · exact hxy_adj.symm
      · exact absurd rfl huv
      · exact hyz_adj
      · exact hxz_adj.symm
      · exact hyz_adj.symm
      · exact absurd rfl huv
    · exact Finset.card_eq_three.mpr ⟨a₁, a₂, a₃, hne12, hne13, hne23, rfl⟩
  · have h1 := (cert.cross_adj a₁ b₃ hxz_adj).2
    have h2 := (cert.cross_adj a₂ b₃ hyz_adj).2
    exact cert.slopeA.proper a₁ a₂ hxy_adj (h1.symm.trans h2)
  · have h1 := (cert.cross_adj a₁ b₂ hxy_adj).2
    have h2 := (cert.cross_adj a₃ b₂ hyz_adj.symm).2
    exact cert.slopeA.proper a₁ a₃ hxz_adj (h1.symm.trans h2)
  · have h1 := (cert.cross_adj a₁ b₂ hxy_adj).1
    have h2 := (cert.cross_adj a₁ b₃ hxz_adj).1
    exact cert.slopeB.proper b₂ b₃ hyz_adj (h1.symm.trans h2)
  · have h1 := (cert.cross_adj a₂ b₁ hxy_adj.symm).2
    have h2 := (cert.cross_adj a₃ b₁ hxz_adj.symm).2
    exact cert.slopeA.proper a₂ a₃ hyz_adj (h1.symm.trans h2)
  · have h1 := (cert.cross_adj a₂ b₁ hxy_adj.symm).1
    have h2 := (cert.cross_adj a₂ b₃ hyz_adj).1
    exact cert.slopeB.proper b₁ b₃ hxz_adj (h1.symm.trans h2)
  · have h1 := (cert.cross_adj a₃ b₁ hxz_adj.symm).1
    have h2 := (cert.cross_adj a₃ b₂ hyz_adj.symm).1
    exact cert.slopeB.proper b₁ b₂ hxy_adj (h1.symm.trans h2)
  · have hne12 : b₁ ≠ b₂ := fun h => hxy (congrArg Sum.inr h)
    have hne13 : b₁ ≠ b₃ := fun h => hxz (congrArg Sum.inr h)
    have hne23 : b₂ ≠ b₃ := fun h => hyz (congrArg Sum.inr h)
    refine cert.slopeB.cliqueFree_three ({b₁, b₂, b₃} : Finset B) ⟨?_, ?_⟩
    · intro u hu v hv huv
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · exact absurd rfl huv
      · exact hxy_adj
      · exact hxz_adj
      · exact hxy_adj.symm
      · exact absurd rfl huv
      · exact hyz_adj
      · exact hxz_adj.symm
      · exact hyz_adj.symm
      · exact absurd rfl huv
    · exact Finset.card_eq_three.mpr ⟨b₁, b₂, b₃, hne12, hne13, hne23, rfl⟩

/-- Triangle-freeness pulls back along any graph homomorphism. -/
theorem cliqueFree_three_of_hom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G →g H) (htf : H.CliqueFree 3) : G.CliqueFree 3 := by
  classical
  intro C hC
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hC.2
  have hclq := hC.1
  have hxy' : H.Adj (φ x) (φ y) := φ.map_rel (hclq (by simp) (by simp) hxy)
  have hxz' : H.Adj (φ x) (φ z) := φ.map_rel (hclq (by simp) (by simp) hxz)
  have hyz' : H.Adj (φ y) (φ z) := φ.map_rel (hclq (by simp) (by simp) hyz)
  refine htf ({φ x, φ y, φ z} : Finset W) ⟨?_, ?_⟩
  · intro u hu v hv huv
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact absurd rfl huv
    · exact hxy'
    · exact hxz'
    · exact hxy'.symm
    · exact absurd rfl huv
    · exact hyz'
    · exact hxz'.symm
    · exact hyz'.symm
    · exact absurd rfl huv
  · exact Finset.card_eq_three.mpr ⟨φ x, φ y, φ z, hxy'.ne, hxz'.ne, hyz'.ne, rfl⟩

/-- **Exact Auxiliary-Factor Theorem via Fractional Perfect Matching (`Λ(G) = |V(G)| / 2`)**:
If `G` admits a homomorphism `φ : G →g H` into a `MonoCrossSplitCert` graph `H` AND admits a
symmetric fractional perfect matching, then `Λ(G) = |V(G)| / 2`. -/
theorem auxiliaryFactor_eq_half_of_hom_monoCrossSplit_fractionalPerfectMatching {V A B : Type*}
    [Fintype V] [Nonempty V] [Fintype A] [Fintype B]
    {G : SimpleGraph V} {H : SimpleGraph (A ⊕ B)}
    (φ : G →g H) (cert : MonoCrossSplitCert H)
    {w : V → V → ℝ} (hw : IsFractionalPerfectMatching G w) :
    auxiliaryFactor G = (Fintype.card V : ℝ) / 2 :=
  le_antisymm (auxiliaryFactor_le_half_card_of_fractionalPerfectMatching G hw)
    (auxiliaryFactor_ge_half_of_hom_monoCrossSplit φ cert)

/-- **Exact Auxiliary-Factor Equality with Fractional Independence (`Λ(G) = α_f(G)`)**:
If `G` admits a homomorphism `φ : G →g H` into a `MonoCrossSplitCert` graph `H` AND admits a
symmetric fractional perfect matching, then `Λ(G) = α_f(G)`. -/
theorem auxiliaryFactor_eq_fractionalIndependenceNumber_of_hom_monoCrossSplit_fractionalPerfectMatching
    {V A B : Type*} [Fintype V] [Nonempty V] [Fintype A] [Fintype B]
    {G : SimpleGraph V} {H : SimpleGraph (A ⊕ B)}
    (φ : G →g H) (cert : MonoCrossSplitCert H)
    {w : V → V → ℝ} (hw : IsFractionalPerfectMatching G w) :
    auxiliaryFactor G = fractionalIndependenceNumber G := by
  rw [auxiliaryFactor_eq_half_of_hom_monoCrossSplit_fractionalPerfectMatching φ cert hw,
    fractionalIndependenceNumber_eq_half_card_of_cliqueFree_fractionalPerfectMatching G
      (cliqueFree_three_of_hom φ cert.cliqueFree_three) hw]

/-- **Exact Auxiliary-Factor Theorem via Adjacent Bijection (`Λ(G) = |V(G)| / 2`)**:
If `G` admits a homomorphism `φ : G →g H` into a `MonoCrossSplitCert` graph `H` and a permutation
`π : V ≃ V` mapping every vertex to an adjacent vertex (`∀ v, G.Adj v (π v)`, which makes `π`
fixed-point-free by looplessness of `G` without requiring `π` to be an involution), then
`Λ(G) = |V(G)| / 2`. -/
theorem auxiliaryFactor_eq_half_of_hom_monoCrossSplit_adjEquiv {V A B : Type*}
    [Fintype V] [Nonempty V] [DecidableEq V] [Fintype A] [Fintype B]
    {G : SimpleGraph V} {H : SimpleGraph (A ⊕ B)}
    (φ : G →g H) (cert : MonoCrossSplitCert H)
    (π : V ≃ V) (hπ_adj : ∀ v, G.Adj v (π v)) :
    auxiliaryFactor G = (Fintype.card V : ℝ) / 2 :=
  auxiliaryFactor_eq_half_of_hom_monoCrossSplit_fractionalPerfectMatching φ cert
    (isFractionalPerfectMatching_of_adjEquiv G π hπ_adj)

/-- **Exact Auxiliary-Factor Equality with Fractional Independence via Adjacent Bijection
(`Λ(G) = α_f(G)`)**:
If `G` admits a homomorphism `φ : G →g H` into a `MonoCrossSplitCert` graph `H` and a permutation
`π : V ≃ V` mapping every vertex to an adjacent vertex (`∀ v, G.Adj v (π v)`, fixed-point-free and
not required to be an involution), then `Λ(G) = α_f(G)`. -/
theorem auxiliaryFactor_eq_fractionalIndependenceNumber_of_hom_monoCrossSplit_adjEquiv
    {V A B : Type*} [Fintype V] [Nonempty V] [DecidableEq V] [Fintype A] [Fintype B]
    {G : SimpleGraph V} {H : SimpleGraph (A ⊕ B)}
    (φ : G →g H) (cert : MonoCrossSplitCert H)
    (π : V ≃ V) (hπ_adj : ∀ v, G.Adj v (π v)) :
    auxiliaryFactor G = fractionalIndependenceNumber G :=
  auxiliaryFactor_eq_fractionalIndependenceNumber_of_hom_monoCrossSplit_fractionalPerfectMatching
    φ cert (isFractionalPerfectMatching_of_adjEquiv G π hπ_adj)

/-- **Partial-Matching Split Certificate** (special case of `MonoCrossSplitCert` where cross-edges
`E(A, B)` form a partial matching). -/
structure MatchingSplitCert {A B : Type*} (H : SimpleGraph (A ⊕ B)) where
  slopeA : SlopeOrder (H.comap Sum.inl)
  slopeB : SlopeOrder (H.comap Sum.inr)
  cross_right_unique : ∀ a b₁ b₂, H.Adj (Sum.inl a) (Sum.inr b₁) →
    H.Adj (Sum.inl a) (Sum.inr b₂) → b₁ = b₂
  cross_left_unique : ∀ a₁ a₂ b, H.Adj (Sum.inl a₁) (Sum.inr b) →
    H.Adj (Sum.inl a₂) (Sum.inr b) → a₁ = a₂

open Classical in
/-- Every `MatchingSplitCert` canonically induces a `MonoCrossSplitCert`. -/
noncomputable def MatchingSplitCert.toMonoCrossSplitCert {A B : Type*}
    {H : SimpleGraph (A ⊕ B)} (cert : MatchingSplitCert H) : MonoCrossSplitCert H where
  slopeA := cert.slopeA
  slopeB := cert.slopeB
  crossSlopeA a :=
    if h : ∃ b, H.Adj (Sum.inl a) (Sum.inr b) then cert.slopeB.slope (Classical.choose h) else 0
  crossSlopeB b :=
    if h : ∃ a, H.Adj (Sum.inl a) (Sum.inr b) then cert.slopeA.slope (Classical.choose h) else 0
  cross_adj a b hcross := by
    have hexB : ∃ b', H.Adj (Sum.inl a) (Sum.inr b') := ⟨b, hcross⟩
    have hexA : ∃ a', H.Adj (Sum.inl a') (Sum.inr b) := ⟨a, hcross⟩
    refine ⟨?_, ?_⟩
    · simp only [hexB, ↓reduceDIte]
      exact congrArg cert.slopeB.slope
        (cert.cross_right_unique a (Classical.choose hexB) b (Classical.choose_spec hexB) hcross)
    · simp only [hexA, ↓reduceDIte]
      exact congrArg cert.slopeA.slope
        (cert.cross_left_unique (Classical.choose hexA) a b (Classical.choose_spec hexA) hcross)

/-- Dimension-`2(m + 1)` rational `OrderedFit` on `lexProd H m` induced by a `MatchingSplitCert`. -/
noncomputable def MatchingSplitCert.orderedFit_lexProd {A B : Type*} [Fintype A] [Fintype B]
    {H : SimpleGraph (A ⊕ B)} (cert : MatchingSplitCert H) (m : ℕ) (hm : 0 < m) :
    OrderedFit (lexProd H m) ℚ (2 * (m + 1))
      ((m * (cert.slopeA.bound + 1)) + (m * (cert.slopeB.bound + 1)) + 1) :=
  cert.toMonoCrossSplitCert.orderedFit_lexProd m hm

theorem MatchingSplitCert.cliqueFree_three {A B : Type*} {H : SimpleGraph (A ⊕ B)}
    (cert : MatchingSplitCert H) : H.CliqueFree 3 :=
  cert.toMonoCrossSplitCert.cliqueFree_three

theorem auxiliaryFactor_ge_half_of_hom_matchingSplit {V A B : Type*}
    [Fintype V] [Nonempty V] [Fintype A] [Fintype B]
    {G : SimpleGraph V} {H : SimpleGraph (A ⊕ B)}
    (φ : G →g H) (cert : MatchingSplitCert H) :
    (Fintype.card V : ℝ) / 2 ≤ auxiliaryFactor G :=
  auxiliaryFactor_ge_half_of_hom_monoCrossSplit φ cert.toMonoCrossSplitCert

theorem auxiliaryFactor_eq_half_of_hom_matchingSplit_perfectMatching {V A B : Type*}
    [Fintype V] [Nonempty V] [Fintype A] [Fintype B]
    {G : SimpleGraph V} {H : SimpleGraph (A ⊕ B)}
    (φ : G →g H) (cert : MatchingSplitCert H)
    (σ : V → V) (hσ_inv : Function.Involutive σ) (hσ_adj : ∀ v, G.Adj v (σ v)) :
    auxiliaryFactor G = (Fintype.card V : ℝ) / 2 :=
  le_antisymm (auxiliaryFactor_le_half_card_of_perfectMatching G σ hσ_inv hσ_adj)
    (auxiliaryFactor_ge_half_of_hom_matchingSplit φ cert)

theorem auxiliaryFactor_eq_fractionalIndependenceNumber_of_hom_matchingSplit_perfectMatching
    {V A B : Type*} [Fintype V] [Nonempty V] [Fintype A] [Fintype B]
    {G : SimpleGraph V} {H : SimpleGraph (A ⊕ B)}
    (φ : G →g H) (cert : MatchingSplitCert H)
    (σ : V → V) (hσ_inv : Function.Involutive σ) (hσ_adj : ∀ v, G.Adj v (σ v)) :
    auxiliaryFactor G = fractionalIndependenceNumber G := by
  rw [auxiliaryFactor_eq_half_of_hom_matchingSplit_perfectMatching φ cert σ hσ_inv hσ_adj,
    fractionalIndependenceNumber_eq_half_card_of_cliqueFree_perfectMatching G
      (cliqueFree_three_of_hom φ cert.cliqueFree_three) σ hσ_inv hσ_adj]

end MatchingSplitTheorem

end TruthMines.ShannonCapacityComputability
