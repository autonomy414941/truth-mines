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
# Matching-Split Two-2-Factor Theorem for Auxiliary-Factor Shannon Capacity

This file proves an algebraic extension of ordered fitting certificates beyond the
dimension-`2` circular-graph certificates (`χ_c < 3` pullback reach) of
Chen–Chen–Liang–Mao–Zuoning (`arXiv:2612.24294v1`, Theorem 26.1 & Lemma 26.2):

- **Homomorphism pullback** (`OrderedFit.pullback`): any graph homomorphism `φ : G →g H`
  pulls back an `OrderedFit` of `H` to an `OrderedFit` of `G` with the same certificate
  dimension `r` (hence matrix rank `≤ r`).
- **Unified Polynomial Span-Avoidance Lemma** (`shiftedLinVec_notMem_span`): degree-`1`
  polynomial vectors `X^c · (a_i + X b_i)` in `ℚ[X]_{≤ m}^2 ≅ ℚ^{2(m+1)}` avoid the span
  of all earlier adjacent copies whenever `b` is a valid slope assignment for `(G, ord)`.
- **Matching-Split Theorem** (`MatchingSplitCert`):
  For every finite graph `H` on `A ⊕ B` equipped with a `MatchingSplitCert`—that is,
  `SlopeOrder` witnesses on both induced blocks `H[A]` and `H[B]` (maximum degree `≤ 2`,
  proper slope coloring, and earlier-neighbor slope merge) together with cross-edges
  `E(A, B)` forming a partial matching (which automatically forces `H.CliqueFree 3`,
  proved in `MatchingSplitCert.cliqueFree_three`):
  1. `lexProd H m` admits a rational `OrderedFit` of certificate dimension `2(m + 1)`
     (rank `≤ 2(m + 1)`) for every `m ≥ 1` (`MatchingSplitCert.orderedFit_lexProd`);
  2. For every finite graph `G` admitting a homomorphism `G →g H`,
     `auxiliaryFactor G ≥ |V(G)| / 2` (`auxiliaryFactor_ge_half_of_hom_matchingSplit`);
  3. Whenever `G` also has a perfect matching, combining this new lower bound with the
     classical upper/packing identities yields `auxiliaryFactor G = |V(G)| / 2` and
     `auxiliaryFactor G = fractionalIndependenceNumber G`
     (`auxiliaryFactor_eq_half_of_hom_matchingSplit_perfectMatching`,
      `auxiliaryFactor_eq_fractionalIndependenceNumber_of_hom_matchingSplit_perfectMatching`).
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

/-- If `G ∘ K_m` admits an ordered fitting certificate of dimension `2(m + 1)` (rank `≤ 2(m + 1)`) for every `m ≥ 1`,
then `Λ(G) ≥ |V(G)| / 2`. -/
theorem auxiliaryFactor_ge_half_of_lexProd_orderedFit [Fintype α] [Nonempty α]
    (G : SimpleGraph α)
    (hfit : ∀ m : ℕ, 0 < m → ∃ B : ℕ, Nonempty (OrderedFit (lexProd G m) ℚ (2 * (m + 1)) B)) :
    (Fintype.card α : ℝ) / 2 ≤ auxiliaryFactor G := by
  have hbound : ∀ m : ℕ, 0 < m →
      ((m : ℝ) / (2 * ((m : ℝ) + 1))) * (Fintype.card α : ℝ) ≤ auxiliaryFactor G := by
    intro m hm
    obtain ⟨B, ⟨cert⟩⟩ := hfit m hm
    haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    have h1 := cert.auxiliaryFactor_ge (by omega)
    have h2 := auxiliaryFactor_lexProd_le G m
    have h3 := le_trans h1 h2
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.cast_ofNat] at h3
    calc
      ((m : ℝ) / (2 * ((m : ℝ) + 1))) * (Fintype.card α : ℝ)
          = (Fintype.card α : ℝ) * (m : ℝ) / (2 * ((m : ℝ) + 1)) := by ring
      _ ≤ auxiliaryFactor G := h3
  have htend : Filter.Tendsto
      (fun m : ℕ => ((m : ℝ) / (2 * ((m : ℝ) + 1))) * (Fintype.card α : ℝ))
      Filter.atTop (nhds ((Fintype.card α : ℝ) / 2)) := by
    have hfrac : Filter.Tendsto (fun m : ℕ => (m : ℝ) / (2 * ((m : ℝ) + 1)))
        Filter.atTop (nhds (1 / 2)) := by
      have hinv : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / (m : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hden : Filter.Tendsto (fun m : ℕ => 2 * (1 + (1 : ℝ) / (m : ℝ)))
          Filter.atTop (nhds 2) := by
        simpa using (hinv.const_add 1).const_mul 2
      have hdiv : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / (2 * (1 + (1 : ℝ) / (m : ℝ))))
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

/-- Determinant polynomial `Δ_{u, w}(X) = det(v_u(X), v_w(X))` of two linear polynomial vectors. -/
noncomputable def detPoly (a₁ b₁ a₂ b₂ : ℚ × ℚ) : Polynomial ℚ :=
  (linPoly a₁ b₁).1 * (linPoly a₂ b₂).2 - (linPoly a₁ b₁).2 * (linPoly a₂ b₂).1

lemma detPoly_eq (a₁ b₁ a₂ b₂ : ℚ × ℚ) :
    detPoly a₁ b₁ a₂ b₂ =
      C (det₂ a₁ a₂) + C (det₂ a₁ b₂ + det₂ b₁ a₂) * X + C (det₂ b₁ b₂) * X ^ 2 := by
  unfold detPoly linPoly det₂
  simp only [map_sub, map_add, map_mul]
  ring

lemma detPoly_natDegree_le_two (a₁ b₁ a₂ b₂ : ℚ × ℚ) :
    (detPoly a₁ b₁ a₂ b₂).natDegree ≤ 2 := by
  rw [detPoly_eq]
  refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
  · refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
    · simp
    · exact le_trans (natDegree_mul_le) (by simp)
  · exact le_trans (natDegree_mul_le) (by simp)

lemma detPoly_natDegree_eq_two (a₁ b₁ a₂ b₂ : ℚ × ℚ) (h : det₂ b₁ b₂ ≠ 0) :
    (detPoly a₁ b₁ a₂ b₂).natDegree = 2 := by
  apply le_antisymm (detPoly_natDegree_le_two a₁ b₁ a₂ b₂)
  apply le_natDegree_of_ne_zero
  rw [detPoly_eq]
  simp only [coeff_add, coeff_C, coeff_C_mul, coeff_X, coeff_X_pow]
  simpa using h

lemma detPoly_natDegree_le_one (a₁ b₁ a₂ b₂ : ℚ × ℚ) (h : det₂ b₁ b₂ = 0) :
    (detPoly a₁ b₁ a₂ b₂).natDegree ≤ 1 := by
  rw [detPoly_eq, h, map_zero, zero_mul, add_zero]
  refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
  · simp
  · exact le_trans (natDegree_mul_le) (by simp)

/-- **Unified Polynomial Span-Avoidance Lemma (Cramer's Rule over `ℚ[X]`)**:
For a graph `G` on `ι`, vertex `i₀` with at most 2 neighbors `{j, k}` in `G`,
linear order `ord : ι → ℕ`, and vectors `v_i(X) = a_i + X b_i` such that:
- `b i₀ ≠ 0`,
- `det₂ (b u) (b i₀) ≠ 0` for every neighbor `u` of `i₀`,
- `det₂ (b u) (b w) = 0` whenever `u, w` are two earlier neighbors of `i₀` (`ord u < ord i₀` and `ord w < ord i₀`),
then for every copy `c₀ : Fin m`, `shiftedLinVec m (a i₀) (b i₀) c₀` lies outside the `ℚ`-span of
all earlier adjacent copies `(u, c')` in the copy-interleaved order `(c', ord u) < (c₀, ord i₀)`. -/
theorem shiftedLinVec_notMem_span {ι : Type*} [Fintype ι]
    (G : SimpleGraph ι) (ord : ι → ℕ) (a b : ι → ℚ × ℚ)
    (m : ℕ) (i₀ : ι) (c₀ : Fin m)
    (hdeg : ∃ j k : ι, ∀ u, G.Adj i₀ u → u = j ∨ u = k)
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
  -- Express as a finite linear combination over the finite set of earlier adjacent pairs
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
  -- Build polynomials f_u(X) = ∑_{c' : (u, c') ∈ S} α(u, c') X^{c'}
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
  -- Lift vector equality to polynomial pair equality using degree ≤ m
  let P1 : Polynomial ℚ := X ^ c₀.1 * (linPoly (a i₀) (b i₀)).1 - ∑ u : ι, f u * (linPoly (a u) (b u)).1
  let P2 : Polynomial ℚ := X ^ c₀.1 * (linPoly (a i₀) (b i₀)).2 - ∑ u : ι, f u * (linPoly (a u) (b u)).2
  have hdeg_lin : ∀ (x y : ℚ) (c' : Fin m) (d : ℕ), m < d →
      (X ^ c'.1 * (C x + C y * X)).coeff d = 0 := by
    intro x y c' d hd
    have hle : (X ^ c'.1 * (C x + C y * X)).natDegree ≤ m := by
      refine le_trans natDegree_mul_le ?_
      have h1 : (X ^ c'.1 : Polynomial ℚ).natDegree ≤ c'.1 := natDegree_X_pow_le c'.1
      have h2 : (C x + C y * X).natDegree ≤ 1 :=
        le_trans (natDegree_add_le _ _) (max_le (by simp) (le_trans natDegree_mul_le (by simp)))
      omega
    exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hle hd)
  have hP1_deg : ∀ d, m < d → P1.coeff d = 0 := by
    intro d hd
    simp only [P1, linPoly, coeff_sub, finsetSum_coeff]
    rw [hdeg_lin _ _ c₀ d hd, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun u _ => ?_
    simp only [f, Finset.sum_mul, finsetSum_coeff]
    refine Finset.sum_eq_zero fun c' _ => ?_
    rw [mul_assoc, coeff_C_mul, hdeg_lin _ _ c' d hd, mul_zero]
  have hP2_deg : ∀ d, m < d → P2.coeff d = 0 := by
    intro d hd
    simp only [P2, linPoly, coeff_sub, finsetSum_coeff]
    rw [hdeg_lin _ _ c₀ d hd, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun u _ => ?_
    simp only [f, Finset.sum_mul, finsetSum_coeff]
    refine Finset.sum_eq_zero fun c' _ => ?_
    rw [mul_assoc, coeff_C_mul, hdeg_lin _ _ c' d hd, mul_zero]
  have hP_eval : evalPolyPair m P1 P2 = 0 := by
    have hsub_eval : evalPolyPair m P1 P2 =
        shiftedLinVec m (a i₀) (b i₀) c₀ -
          evalPolyPair m (∑ u : ι, f u * (linPoly (a u) (b u)).1)
                         (∑ u : ι, f u * (linPoly (a u) (b u)).2) := by
      ext k; simp only [P1, P2, evalPolyPair, shiftedLinVec, Pi.sub_apply]; split_ifs <;> simp
    rw [hsub_eval, hα, sub_self]
  obtain ⟨hP1, hP2⟩ := evalPolyPair_eq_zero_iff m hP1_deg hP2_deg hP_eval
  -- Polynomials f u are zero for all non-neighbors u ≠ i₀
  have hf_zero_of_nadj : ∀ u, u ≠ i₀ → ¬ G.Adj i₀ u → f u = 0 := by
    intro u hne hnadj
    refine Finset.sum_eq_zero fun c' _ => ?_
    have hnot : (u, c') ∉ S := by
      intro hmemS
      have hadj : (lexProd G m).Adj (u, c') (i₀, c₀) := (Finset.mem_filter.mp hmemS).2.2
      rcases hadj with hG | ⟨heq, _⟩
      · exact hnadj hG.symm
      · exact hne heq
    simp [coef, hnot]
  -- Properties of f̃ = X^{c₀} - f i₀
  let ft : Polynomial ℚ := X ^ c₀.1 - f i₀
  have hf_i0_deg : ∀ d, c₀.1 ≤ d → (f i₀).coeff d = 0 := by
    intro d hd
    simp only [f, finset_sum_coeff, coeff_C_mul, coeff_X_pow]
    refine Finset.sum_eq_zero fun c' _ => ?_
    by_cases heq : d = c'.1
    · subst heq
      have hnot : (i₀, c') ∉ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        rintro ⟨hlt | ⟨_, hord⟩, _⟩ <;> omega
      simp [coef, hnot]
    · simp [heq]
  have hft_coeff : ft.coeff c₀.1 = 1 := by
    simp [ft, hf_i0_deg c₀.1 le_rfl]
  have hft_ne : ft ≠ 0 := by
    intro h; have := congrArg (fun p : Polynomial ℚ => p.coeff c₀.1) h; simp [hft_coeff] at this
  have hft_natDeg : ft.natDegree = c₀.1 := by
    apply le_antisymm
    · refine natDegree_le_iff_coeff_eq_zero.mpr fun d hd => ?_
      simp [ft, coeff_X_pow, Nat.ne_of_gt hd, hf_i0_deg d (le_of_lt hd)]
    · exact le_natDegree_of_ne_zero (by rw [hft_coeff]; exact one_ne_zero)
  -- Degree bounds on f u for any u
  have hf_deg_le : ∀ u, (f u).natDegree ≤ c₀.1 := by
    intro u
    refine natDegree_le_iff_coeff_eq_zero.mpr fun d hd => ?_
    simp only [f, finset_sum_coeff, coeff_C_mul, coeff_X_pow]
    refine Finset.sum_eq_zero fun c' _ => ?_
    by_cases heq : d = c'.1
    · subst heq
      have hnot : (u, c') ∉ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        rintro ⟨hlt | ⟨heq', _⟩, _⟩ <;> omega
      simp [coef, hnot]
    · simp [heq]
  have hf_deg_lt : ∀ u, ¬ (ord u < ord i₀) → f u ≠ 0 → (f u).natDegree < c₀.1 := by
    intro u hnot_ord hfu_ne
    have hcoeff_ge : ∀ d, c₀.1 ≤ d → (f u).coeff d = 0 := by
      intro d hd
      simp only [f, finset_sum_coeff, coeff_C_mul, coeff_X_pow]
      refine Finset.sum_eq_zero fun c' _ => ?_
      by_cases heq : d = c'.1
      · subst heq
        have hnot : (u, c') ∉ S := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          rintro ⟨hlt | ⟨_, hord⟩, _⟩
          · omega
          · exact hnot_ord hord
        simp [coef, hnot]
      · simp [heq]
    by_contra hge
    push Not at hge
    have hle := hf_deg_le u
    have heq : (f u).natDegree = c₀.1 := le_antisymm hle hge
    have hlc : (f u).coeff (f u).natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hfu_ne
    rw [heq] at hlc
    exact hlc (hcoeff_ge c₀.1 le_rfl)
  -- Restrict the sum to neighbors {j, k} of i₀
  rcases hdeg with ⟨j, k, hjk⟩
  -- Rewrite P1 = 0, P2 = 0 as ft * v_{i₀} = ∑_{u ∈ {j, k} \ {i₀}} f u * v_u
  have hlin1 : ft * (linPoly (a i₀) (b i₀)).1 =
      ∑ u ∈ (({j, k} : Finset ι).erase i₀), f u * (linPoly (a u) (b u)).1 := by
    have hsum_split : ∑ u : ι, f u * (linPoly (a u) (b u)).1 =
        f i₀ * (linPoly (a i₀) (b i₀)).1 +
          ∑ u ∈ (({j, k} : Finset ι).erase i₀), f u * (linPoly (a u) (b u)).1 := by
      have hsub_s : ∑ u : ι, f u * (linPoly (a u) (b u)).1 =
          ∑ u ∈ insert i₀ (({j, k} : Finset ι).erase i₀), f u * (linPoly (a u) (b u)).1 := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
        simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hu
        have hne : u ≠ i₀ := fun h => hu (Or.inl h)
        have hnadj : ¬ G.Adj i₀ u := fun hadj => by
          rcases hjk u hadj with rfl | rfl
          · exact hu (Or.inr ⟨hne, Or.inl rfl⟩)
          · exact hu (Or.inr ⟨hne, Or.inr rfl⟩)
        rw [hf_zero_of_nadj u hne hnadj, zero_mul]
      rw [hsub_s, Finset.sum_insert (Finset.notMem_erase i₀ _)]
    have hP1' := sub_eq_zero.mp hP1
    rw [hsum_split] at hP1'
    simp only [ft, sub_mul]
    linear_combination hP1'
  have hlin2 : ft * (linPoly (a i₀) (b i₀)).2 =
      ∑ u ∈ (({j, k} : Finset ι).erase i₀), f u * (linPoly (a u) (b u)).2 := by
    have hsum_split : ∑ u : ι, f u * (linPoly (a u) (b u)).2 =
        f i₀ * (linPoly (a i₀) (b i₀)).2 +
          ∑ u ∈ (({j, k} : Finset ι).erase i₀), f u * (linPoly (a u) (b u)).2 := by
      have hsub_s : ∑ u : ι, f u * (linPoly (a u) (b u)).2 =
          ∑ u ∈ insert i₀ (({j, k} : Finset ι).erase i₀), f u * (linPoly (a u) (b u)).2 := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
        simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hu
        have hne : u ≠ i₀ := fun h => hu (Or.inl h)
        have hnadj : ¬ G.Adj i₀ u := fun hadj => by
          rcases hjk u hadj with rfl | rfl
          · exact hu (Or.inr ⟨hne, Or.inl rfl⟩)
          · exact hu (Or.inr ⟨hne, Or.inr rfl⟩)
        rw [hf_zero_of_nadj u hne hnadj, zero_mul]
      rw [hsub_s, Finset.sum_insert (Finset.notMem_erase i₀ _)]
    have hP2' := sub_eq_zero.mp hP2
    rw [hsum_split] at hP2'
    simp only [ft, sub_mul]
    linear_combination hP2'
  -- Helper: if only one neighbor u has f u ≠ 0 (or zero neighbors), contradiction
  have hzero_case : (∀ u ∈ (({j, k} : Finset ι).erase i₀), f u = 0) → False := by
    intro hall
    have h1 : ft * (linPoly (a i₀) (b i₀)).1 = 0 := by
      rw [hlin1]; exact Finset.sum_eq_zero fun u hu => by rw [hall u hu, zero_mul]
    have h2 : ft * (linPoly (a i₀) (b i₀)).2 = 0 := by
      rw [hlin2]; exact Finset.sum_eq_zero fun u hu => by rw [hall u hu, zero_mul]
    have hv1 : (linPoly (a i₀) (b i₀)).1 = 0 := (mul_eq_zero.mp h1).resolve_left hft_ne
    have hv2 : (linPoly (a i₀) (b i₀)).2 = 0 := (mul_eq_zero.mp h2).resolve_left hft_ne
    have hb1 : (b i₀).1 = 0 := by
      have := congrArg (fun p : Polynomial ℚ => p.coeff 1) hv1
      simpa [linPoly] using this
    have hb2 : (b i₀).2 = 0 := by
      have := congrArg (fun p : Polynomial ℚ => p.coeff 1) hv2
      simpa [linPoly] using this
    exact hb_ne (Prod.ext hb1 hb2)
  -- Helper: Cramer's rule elimination of one neighbor u from {u, w}
  have hcramer : ∀ u w : ι,
      G.Adj i₀ u →
      ft * (linPoly (a i₀) (b i₀)).1 = f u * (linPoly (a u) (b u)).1 + f w * (linPoly (a w) (b w)).1 →
      ft * (linPoly (a i₀) (b i₀)).2 = f u * (linPoly (a u) (b u)).2 + f w * (linPoly (a w) (b w)).2 →
      ft * detPoly (a u) (b u) (a i₀) (b i₀) = f w * detPoly (a u) (b u) (a w) (b w) := by
    intro u w _ h1 h2
    unfold detPoly
    linear_combination (linPoly (a u) (b u)).1 * h2 - (linPoly (a u) (b u)).2 * h1
  -- Helper: single-neighbor contradiction
  have hsingle_contra : ∀ u : ι, G.Adj i₀ u →
      ft * (linPoly (a i₀) (b i₀)).1 = f u * (linPoly (a u) (b u)).1 →
      ft * (linPoly (a i₀) (b i₀)).2 = f u * (linPoly (a u) (b u)).2 → False := by
    intro u hadj h1 h2
    have hdet : ft * detPoly (a u) (b u) (a i₀) (b i₀) = 0 := by
      unfold detPoly
      linear_combination (linPoly (a u) (b u)).1 * h2 - (linPoly (a u) (b u)).2 * h1
    have hdet_ne : detPoly (a u) (b u) (a i₀) (b i₀) ≠ 0 := by
      intro h0
      have hdeg2 := detPoly_natDegree_eq_two (a u) (b u) (a i₀) (b i₀) (hproper u hadj)
      simp [h0] at hdeg2
    exact mul_ne_zero hft_ne hdet_ne hdet
  -- Now split on whether j = k, j = i₀, k = i₀
  by_cases hji : j = i₀
  · by_cases hki : k = i₀
    · exact hzero_case (by intro u hu; simp [hji, hki] at hu)
    · have hS : (({j, k} : Finset ι).erase i₀) = {k} := by
        ext u
        simp only [hji, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hne, rfl | rfl⟩
          · exact absurd rfl hne
          · rfl
        · rintro rfl; exact ⟨hki, Or.inr rfl⟩
      rw [hS, Finset.sum_singleton] at hlin1 hlin2
      by_cases hfk : f k = 0
      · exact hzero_case (by rw [hS]; simp [hfk])
      · have hk_adj : G.Adj i₀ k := by
          by_contra hnadj; exact hfk (hf_zero_of_nadj k hki hnadj)
        exact hsingle_contra k hk_adj hlin1 hlin2
  · by_cases hki : k = i₀
    · have hS : (({j, k} : Finset ι).erase i₀) = {j} := by
        ext u
        simp only [hki, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hne, rfl | rfl⟩
          · rfl
          · exact absurd rfl hne
        · rintro rfl; exact ⟨hji, Or.inl rfl⟩
      rw [hS, Finset.sum_singleton] at hlin1 hlin2
      by_cases hfj : f j = 0
      · exact hzero_case (by rw [hS]; simp [hfj])
      · have hj_adj : G.Adj i₀ j := by
          by_contra hnadj; exact hfj (hf_zero_of_nadj j hji hnadj)
        exact hsingle_contra j hj_adj hlin1 hlin2
    · by_cases hjk_eq : j = k
      · have hS : (({j, k} : Finset ι).erase i₀) = {j} := by
          ext u
          simp only [hjk_eq, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨_, rfl | rfl⟩ <;> rfl
          · rintro rfl; exact ⟨hki, Or.inl rfl⟩
        rw [hS, Finset.sum_singleton] at hlin1 hlin2
        by_cases hfj : f j = 0
        · exact hzero_case (by rw [hS]; simp [hfj])
        · have hj_adj : G.Adj i₀ j := by
            by_contra hnadj; exact hfj (hf_zero_of_nadj j hji hnadj)
          exact hsingle_contra j hj_adj hlin1 hlin2
      · -- Two distinct vertices j, k ≠ i₀
        have hS : (({j, k} : Finset ι).erase i₀) = {j, k} :=
          Finset.erase_eq_of_notMem (by simp [Ne.symm hji, Ne.symm hki])
        rw [hS, Finset.sum_pair hjk_eq] at hlin1 hlin2
        by_cases hfj : f j = 0
        · rw [hfj, zero_mul, zero_add] at hlin1 hlin2
          by_cases hfk : f k = 0
          · exact hzero_case (by rw [hS]; simp [hfj, hfk])
          · have hk_adj : G.Adj i₀ k := by
              by_contra hnadj; exact hfk (hf_zero_of_nadj k hki hnadj)
            exact hsingle_contra k hk_adj hlin1 hlin2
        · by_cases hfk : f k = 0
          · rw [hfk, zero_mul, add_zero] at hlin1 hlin2
            have hj_adj : G.Adj i₀ j := by
              by_contra hnadj; exact hfj (hf_zero_of_nadj j hji hnadj)
            exact hsingle_contra j hj_adj hlin1 hlin2
          · -- Both f j ≠ 0 and f k ≠ 0, so both j and k are adjacent to i₀!
            have hj_adj : G.Adj i₀ j := by
              by_contra hnadj; exact hfj (hf_zero_of_nadj j hji hnadj)
            have hk_adj : G.Adj i₀ k := by
              by_contra hnadj; exact hfk (hf_zero_of_nadj k hki hnadj)
            have hdet_ji_ne : detPoly (a j) (b j) (a i₀) (b i₀) ≠ 0 := by
              intro h0
              have hdeg2 := detPoly_natDegree_eq_two (a j) (b j) (a i₀) (b i₀) (hproper j hj_adj)
              simp [h0] at hdeg2
            have hdet_ki_ne : detPoly (a k) (b k) (a i₀) (b i₀) ≠ 0 := by
              intro h0
              have hdeg2 := detPoly_natDegree_eq_two (a k) (b k) (a i₀) (b i₀) (hproper k hk_adj)
              simp [h0] at hdeg2
            by_cases hk_ord : ord k < ord i₀
            · by_cases hj_ord : ord j < ord i₀
              · -- Both j and k are earlier than i₀: det₂ (b j) (b k) = 0, so deg Δ_{j,k} ≤ 1!
                have hcr := hcramer j k hj_adj hlin1 hlin2
                have hlhs : (ft * detPoly (a j) (b j) (a i₀) (b i₀)).natDegree = c₀.1 + 2 := by
                  rw [natDegree_mul hft_ne hdet_ji_ne, hft_natDeg,
                      detPoly_natDegree_eq_two _ _ _ _ (hproper j hj_adj)]
                have hrhs : (f k * detPoly (a j) (b j) (a k) (b k)).natDegree ≤ c₀.1 + 1 := by
                  refine le_trans natDegree_mul_le ?_
                  have h1 := hf_deg_le k
                  have h2 := detPoly_natDegree_le_one (a j) (b j) (a k) (b k)
                    (hmerge j k hj_adj hk_adj hj_ord hk_ord)
                  omega
                rw [hcr] at hlhs
                omega
              · -- j is later than i₀: eliminate k to get ft * Δ_{k,i₀} = f j * Δ_{k,j}
                have hcr := hcramer k j hk_adj (by rw [add_comm]; exact hlin1)
                  (by rw [add_comm]; exact hlin2)
                have hlhs : (ft * detPoly (a k) (b k) (a i₀) (b i₀)).natDegree = c₀.1 + 2 := by
                  rw [natDegree_mul hft_ne hdet_ki_ne, hft_natDeg,
                      detPoly_natDegree_eq_two _ _ _ _ (hproper k hk_adj)]
                have hrhs : (f j * detPoly (a k) (b k) (a j) (b j)).natDegree < c₀.1 + 2 := by
                  refine lt_of_le_of_lt natDegree_mul_le ?_
                  have h1 := hf_deg_lt j hj_ord hfj
                  have h2 := detPoly_natDegree_le_two (a k) (b k) (a j) (b j)
                  omega
                rw [hcr] at hlhs
                omega
            · -- k is later than i₀: eliminate j to get ft * Δ_{j,i₀} = f k * Δ_{j,k}
              have hcr := hcramer j k hj_adj hlin1 hlin2
              have hlhs : (ft * detPoly (a j) (b j) (a i₀) (b i₀)).natDegree = c₀.1 + 2 := by
                rw [natDegree_mul hft_ne hdet_ji_ne, hft_natDeg,
                    detPoly_natDegree_eq_two _ _ _ _ (hproper j hj_adj)]
              have hrhs : (f k * detPoly (a j) (b j) (a k) (b k)).natDegree < c₀.1 + 2 := by
                refine lt_of_le_of_lt natDegree_mul_le ?_
                have h1 := hf_deg_lt k hk_ord hfk
                have h2 := detPoly_natDegree_le_two (a j) (b j) (a k) (b k)
                omega
              rw [hcr] at hlhs
              omega

end PolyModule

section MatchingSplitTheorem

/-- A valid slope-and-order assignment for a max-degree-`≤ 2` graph `G`:
- `ord : α → Fin (bound + 1)` separates adjacent vertices;
- `slope : α → ℚ` is a proper coloring of `G` (distinct on every edge);
- whenever `i` has two earlier neighbors `u, w` (`ord u < ord i` and `ord w < ord i`),
  `slope u = slope w`;
- every vertex has at most 2 neighbors in `G`. -/
structure SlopeOrder {α : Type*} (G : SimpleGraph α) where
  bound : ℕ
  ord : α → Fin (bound + 1)
  slope : α → ℚ
  ord_ne : ∀ u v, G.Adj u v → ord u ≠ ord v
  deg_le_two : ∀ i, ∃ j k : α, ∀ u, G.Adj i u → u = j ∨ u = k
  proper : ∀ u v, G.Adj u v → slope u ≠ slope v
  merge : ∀ i u w, G.Adj i u → G.Adj i w → (ord u).1 < (ord i).1 → (ord w).1 < (ord i).1 →
    slope u = slope w

/-- **Two-2-Factor Matching-Split Certificate**:
A graph `H` on `A ⊕ B` whose induced subgraphs `H[A]` and `H[B]` admit `SlopeOrder`s
and whose cross-edges `E(A, B)` form a partial matching (each vertex has at most one
cross-neighbor). -/
structure MatchingSplitCert {A B : Type*} (H : SimpleGraph (A ⊕ B)) where
  slopeA : SlopeOrder (H.comap Sum.inl)
  slopeB : SlopeOrder (H.comap Sum.inr)
  cross_right_unique : ∀ a b₁ b₂, H.Adj (Sum.inl a) (Sum.inr b₁) →
    H.Adj (Sum.inl a) (Sum.inr b₂) → b₁ = b₂
  cross_left_unique : ∀ a₁ a₂ b, H.Adj (Sum.inl a₁) (Sum.inr b) →
    H.Adj (Sum.inl a₂) (Sum.inr b) → a₁ = a₂

/-- **Core Certificate-Dimension `2(m + 1)` Theorem for Matching-Split Graphs**:
Every finite graph `H` with a `MatchingSplitCert` satisfies that `lexProd H m` admits
a rational `OrderedFit` of certificate dimension `2 * (m + 1)` (matrix rank `≤ 2 * (m + 1)`)
for every `m ≥ 1`. -/
noncomputable def MatchingSplitCert.orderedFit_lexProd {A B : Type*} [Fintype A] [Fintype B]
    {H : SimpleGraph (A ⊕ B)} (cert : MatchingSplitCert H) (m : ℕ) (hm : 0 < m) :
    OrderedFit (lexProd H m) ℚ (2 * (m + 1))
      ((m * (cert.slopeA.bound + 1)) + (m * (cert.slopeB.bound + 1)) + 1) := by
  classical
  -- Transport `lexProd H m` to `(A × Fin m) ⊕ (B × Fin m)`
  let e : (A ⊕ B) × Fin m ≃ (A × Fin m) ⊕ (B × Fin m) := Equiv.sumProdDistrib A B (Fin m)
  let H_m : SimpleGraph ((A × Fin m) ⊕ (B × Fin m)) := (lexProd H m).comap e.symm
  -- Pair each `a ∈ A` with its unique cross-neighbor's `B`-slope (or 0 if unmatched),
  -- and each `b ∈ B` with its unique cross-neighbor's `A`-slope (or 0 if unmatched).
  let s_of_A : A → ℚ := fun a =>
    if h : ∃ b, H.Adj (Sum.inl a) (Sum.inr b) then cert.slopeB.slope (Classical.choose h) else 0
  let t_of_B : B → ℚ := fun b =>
    if h : ∃ a, H.Adj (Sum.inl a) (Sum.inr b) then cert.slopeA.slope (Classical.choose h) else 0
  let vecA : A → ℚ × ℚ := fun a => (1, s_of_A a)
  let slpA : A → ℚ × ℚ := fun a => (1, cert.slopeA.slope a)
  let vecB : B → ℚ × ℚ := fun b => (1, cert.slopeB.slope b)
  let slpB : B → ℚ × ℚ := fun b => (1, t_of_B b)
  let R : A × Fin m → Fin (2 * (m + 1)) → ℚ := fun p =>
    shiftedLinVec m (vecA p.1) (slpA p.1) p.2
  let L : B × Fin m → Fin (2 * (m + 1)) → ℚ := fun q =>
    shiftedLinVec m (rotJ (slpB q.1)) (rotJ (vecB q.1)) q.2
  let bA : ℕ := m * (cert.slopeA.bound + 1)
  let bB : ℕ := m * (cert.slopeB.bound + 1)
  -- Copy-interleaved score on A: c * (boundA + 1) + ordA a
  let sA : A × Fin m → Fin (bA + 1) := fun p =>
    ⟨p.2.1 * (cert.slopeA.bound + 1) + (cert.slopeA.ord p.1).1, by
      have hc : p.2.1 + 1 ≤ m := p.2.2
      have ho : (cert.slopeA.ord p.1).1 < cert.slopeA.bound + 1 := (cert.slopeA.ord p.1).2
      have hmul : p.2.1 * (cert.slopeA.bound + 1) + (cert.slopeA.bound + 1) ≤ m * (cert.slopeA.bound + 1) := by
        calc
          p.2.1 * (cert.slopeA.bound + 1) + (cert.slopeA.bound + 1)
              = (p.2.1 + 1) * (cert.slopeA.bound + 1) := by ring
          _ ≤ m * (cert.slopeA.bound + 1) := Nat.mul_le_mul_right _ hc
      omega⟩
  -- Reversed copy-interleaved score on B: so `sB q < sB q'` iff
  -- `(q'.2 < q.2) ∨ (q'.2 = q.2 ∧ ordB q' < ordB q)`!
  -- Specifically, set `sB q = bB - (q.2 * (boundB + 1) + ordB q)`.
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
          have hq1 : (c₁.1 * (cert.slopeA.bound + 1) + (cert.slopeA.ord a₁).1) / (cert.slopeA.bound + 1) = c₁.1 := by
            rw [mul_comm c₁.1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ho1, add_zero]
          have hq2 : (c₂.1 * (cert.slopeA.bound + 1) + (cert.slopeA.ord a₂).1) / (cert.slopeA.bound + 1) = c₂.1 := by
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
        have hq1 : (c₁.1 * (cert.slopeB.bound + 1) + (cert.slopeB.ord b₁).1) / (cert.slopeB.bound + 1) = c₁.1 := by
          rw [mul_comm c₁.1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ho1, add_zero]
        have hq2 : (c₂.1 * (cert.slopeB.bound + 1) + (cert.slopeB.ord b₂).1) / (cert.slopeB.bound + 1) = c₂.1 := by
          rw [mul_comm c₂.1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ho2, add_zero]
        have hc : c₁.1 = c₂.1 := by rw [← hq1, ← hq2, hval']
        have ho : (cert.slopeB.ord b₁).1 = (cert.slopeB.ord b₂).1 := by rw [hc] at hval'; omega
        simp only [H_m, SimpleGraph.comap_adj, he_inr, lexProd] at hadj
        rcases hadj with hG | ⟨hb, hcn⟩
        · exact cert.slopeB.ord_ne b₁ b₂ hG (Fin.ext ho)
        · exact hcn (Fin.ext hc))
      (by
        -- Cross-orthogonality
        rintro ⟨a, c⟩ ⟨b, c'⟩ hadj
        simp only [H_m, SimpleGraph.comap_adj, he_inl, he_inr, lexProd] at hadj
        have hcross : H.Adj (Sum.inl a) (Sum.inr b) := by
          rcases hadj with h | ⟨h, _⟩
          · exact h
          · exact absurd h (by simp)
        have hsA_eq : s_of_A a = cert.slopeB.slope b := by
          have hex : ∃ b', H.Adj (Sum.inl a) (Sum.inr b') := ⟨b, hcross⟩
          simp only [s_of_A, hex, ↓reduceDIte]
          congr 1
          exact cert.cross_right_unique a (Classical.choose hex) b (Classical.choose_spec hex) hcross
        have htB_eq : t_of_B b = cert.slopeA.slope a := by
          have hex : ∃ a', H.Adj (Sum.inl a') (Sum.inr b) := ⟨a, hcross⟩
          simp only [t_of_B, hex, ↓reduceDIte]
          congr 1
          exact cert.cross_left_unique (Classical.choose hex) a b (Classical.choose_spec hex) hcross
        have hvec : vecA a = vecB b := Prod.ext rfl hsA_eq
        have hslp : slpA a = slpB b := Prod.ext rfl htB_eq.symm
        simp only [R, L, hvec, hslp]
        exact dotProd_shiftedLinVec_rotJ m (vecB b) (slpB b) c c')
      (by
        -- Within-A span avoidance via unified lemma
        rintro ⟨a₀, c₀⟩ hmem
        have hnot := shiftedLinVec_notMem_span (H.comap Sum.inl)
          (fun a => (cert.slopeA.ord a).1) vecA slpA m a₀ c₀
          (cert.slopeA.deg_le_two a₀)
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
              have hmul : (c₀.1 + 1) * (cert.slopeA.bound + 1) ≤ c'.1 * (cert.slopeA.bound + 1) :=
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
        -- Within-B span avoidance via the EXACT SAME unified lemma!
        rintro ⟨b₀, c₀⟩ hmem
        have hnot := shiftedLinVec_notMem_span (H.comap Sum.inr)
          (fun b => (cert.slopeB.ord b).1) (fun b => rotJ (slpB b)) (fun b => rotJ (vecB b)) m b₀ c₀
          (cert.slopeB.deg_le_two b₀)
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
              have hmul : (c₀.1 + 1) * (cert.slopeB.bound + 1) ≤ c'.1 * (cert.slopeB.bound + 1) :=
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
  -- Pull back along `e : lexProd H m →g H_m`
  exact hfit_m.pullback
    { toFun := e
      map_rel' := by
        intro x y h
        simp only [H_m, SimpleGraph.comap_adj, Equiv.symm_apply_apply]
        exact h }

/-- **Universal Homomorphism Pullback Theorem**:
For EVERY finite graph `G` admitting a homomorphism `φ : G →g H` into a graph `H`
with a `MatchingSplitCert`, `Λ(G) ≥ |V(G)| / 2`. -/
theorem auxiliaryFactor_ge_half_of_hom_matchingSplit {V A B : Type*}
    [Fintype V] [Nonempty V] [Fintype A] [Fintype B]
    {G : SimpleGraph V} {H : SimpleGraph (A ⊕ B)}
    (φ : G →g H) (cert : MatchingSplitCert H) :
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

/-- Any graph admitting a `MatchingSplitCert` is automatically triangle-free. -/
theorem MatchingSplitCert.cliqueFree_three {A B : Type*} {H : SimpleGraph (A ⊕ B)}
    (cert : MatchingSplitCert H) : H.CliqueFree 3 := by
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
  · exact hxy (congrArg Sum.inl (cert.cross_left_unique a₁ a₂ b₃ hxz_adj hyz_adj))
  · exact hxz (congrArg Sum.inl (cert.cross_left_unique a₁ a₃ b₂ hxy_adj hyz_adj.symm))
  · exact hyz (congrArg Sum.inr (cert.cross_right_unique a₁ b₂ b₃ hxy_adj hxz_adj))
  · exact hyz (congrArg Sum.inl (cert.cross_left_unique a₂ a₃ b₁ hxy_adj.symm hxz_adj.symm))
  · exact hxz (congrArg Sum.inr (cert.cross_right_unique a₂ b₁ b₃ hxy_adj.symm hyz_adj))
  · exact hxy (congrArg Sum.inr (cert.cross_right_unique a₃ b₁ b₂ hxz_adj.symm hyz_adj.symm))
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

/-- **Exact Auxiliary-Factor Theorem (`Λ(G) = |V(G)| / 2`)**:
If `G` admits a homomorphism `φ : G →g H` into a `MatchingSplitCert` graph `H` AND has a
perfect matching, then `Λ(G) = |V(G)| / 2`. -/
theorem auxiliaryFactor_eq_half_of_hom_matchingSplit_perfectMatching {V A B : Type*}
    [Fintype V] [Nonempty V] [Fintype A] [Fintype B]
    {G : SimpleGraph V} {H : SimpleGraph (A ⊕ B)}
    (φ : G →g H) (cert : MatchingSplitCert H)
    (σ : V → V) (hσ_inv : Function.Involutive σ) (hσ_adj : ∀ v, G.Adj v (σ v)) :
    auxiliaryFactor G = (Fintype.card V : ℝ) / 2 :=
  le_antisymm (auxiliaryFactor_le_half_card_of_perfectMatching G σ hσ_inv hσ_adj)
    (auxiliaryFactor_ge_half_of_hom_matchingSplit φ cert)

/-- **Exact Auxiliary-Factor Equality with Fractional Independence (`Λ(G) = α_f(G)`)**:
If `G` admits a homomorphism `φ : G →g H` into a `MatchingSplitCert` graph `H` AND has a
perfect matching, then `Λ(G) = α_f(G)`. -/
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
