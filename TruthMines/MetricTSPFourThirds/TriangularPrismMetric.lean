import TruthMines.MetricTSPFourThirds.TriangularPrismSubtourLP

/-!
# LP-Optimal Shortest-Path Metric on Subdivided Triangular Prisms `𝓕₃(n)`

Constructs for every unequal spoke-length triple `(L₀, L₁, L₂) ∈ ℕ_{≥ 1}^3` the weighted
shortest-path metric `prism3Metric L₀ L₁ L₂` on `Fin (prism3Vertices L₀ L₁ L₂)` and proves:
1. `IsMetric (prism3Metric L₀ L₁ L₂)`.
2. `lpCost (prism3Metric L₀ L₁ L₂) (prism3Point L₀ L₁ L₂) = 3 + 2 * (1/L₀ + 1/L₁ + 1/L₂)`.
3. Dual subtour-LP optimality: every `y ∈ subtourLP (prism3Vertices L₀ L₁ L₂)` has LP cost at least
   `lpCost (prism3Metric L₀ L₁ L₂) (prism3Point L₀ L₁ L₂)`.
-/

set_option autoImplicit false

namespace TruthMines.MetricTSPFourThirds

open Finset

/-! ### Section 1: Coordinates and `prism3Metric L₀ L₁ L₂` -/

/-- Column index `i ∈ Fin 3` of a vertex `v ∈ Fin (prism3Vertices L₀ L₁ L₂)`. -/
def prism3Col (L₀ L₁ L₂ : ℕ) (v : Fin (prism3Vertices L₀ L₁ L₂)) : Fin 3 :=
  ((prism3Equiv L₀ L₁ L₂).symm v).1

/-- Spoke position `0 ≤ s ≤ L_i` of a vertex `v ∈ Fin (prism3Vertices L₀ L₁ L₂)`. -/
def prism3Pos (L₀ L₁ L₂ : ℕ) (v : Fin (prism3Vertices L₀ L₁ L₂)) : ℕ :=
  ((prism3Equiv L₀ L₁ L₂).symm v).2.1

lemma prism3Pos_le (L₀ L₁ L₂ : ℕ) (v : Fin (prism3Vertices L₀ L₁ L₂)) :
    prism3Pos L₀ L₁ L₂ v ≤ prism3Len L₀ L₁ L₂ (prism3Col L₀ L₁ L₂ v) := by
  have h := ((prism3Equiv L₀ L₁ L₂).symm v).2.2
  dsimp [prism3Pos, prism3Col]
  omega

@[simp]
lemma prism3Col_node (L₀ L₁ L₂ : ℕ) (i : Fin 3) (s : ℕ)
    (hs : s ≤ prism3Len L₀ L₁ L₂ i) :
    prism3Col L₀ L₁ L₂ (prism3Node L₀ L₁ L₂ i s hs) = i := by
  dsimp [prism3Col, prism3Node]
  rw [(prism3Equiv L₀ L₁ L₂).symm_apply_apply]

@[simp]
lemma prism3Pos_node (L₀ L₁ L₂ : ℕ) (i : Fin 3) (s : ℕ)
    (hs : s ≤ prism3Len L₀ L₁ L₂ i) :
    prism3Pos L₀ L₁ L₂ (prism3Node L₀ L₁ L₂ i s hs) = s := by
  dsimp [prism3Pos, prism3Node]
  rw [(prism3Equiv L₀ L₁ L₂).symm_apply_apply]

lemma eq_of_prism3Col_eq_of_prism3Pos_eq {L₀ L₁ L₂ : ℕ}
    {u v : Fin (prism3Vertices L₀ L₁ L₂)}
    (hc : prism3Col L₀ L₁ L₂ u = prism3Col L₀ L₁ L₂ v)
    (hp : prism3Pos L₀ L₁ L₂ u = prism3Pos L₀ L₁ L₂ v) : u = v := by
  apply (prism3Equiv L₀ L₁ L₂).symm.injective
  dsimp [prism3Col] at hc
  dsimp [prism3Pos] at hp
  rcases h1 : (prism3Equiv L₀ L₁ L₂).symm u with ⟨i₁, ⟨s₁, hs₁⟩⟩
  rcases h2 : (prism3Equiv L₀ L₁ L₂).symm v with ⟨i₂, ⟨s₂, hs₂⟩⟩
  rw [h1, h2] at hc hp
  dsimp at hc hp
  subst hc
  subst hp
  rfl

/-- Per-edge spoke weight `p_i = 1 / L_i` on column `i ∈ Fin 3`. -/
noncomputable def pCol (L₀ L₁ L₂ : ℕ) (i : Fin 3) : ℝ :=
  (1 : ℝ) / (prism3Len L₀ L₁ L₂ i : ℝ)

lemma pCol_pos {L₀ L₁ L₂ : ℕ} (h₀ : 1 ≤ L₀) (h₁ : 1 ≤ L₁) (h₂ : 1 ≤ L₂) (i : Fin 3) :
    0 < pCol L₀ L₁ L₂ i := by
  dsimp [pCol]
  refine div_pos one_pos (Nat.cast_pos.mpr ?_)
  fin_cases i <;> dsimp [prism3Len] <;> omega

lemma len_mul_pCol {L₀ L₁ L₂ : ℕ} (h₀ : 1 ≤ L₀) (h₁ : 1 ≤ L₁) (h₂ : 1 ≤ L₂) (i : Fin 3) :
    (prism3Len L₀ L₁ L₂ i : ℝ) * pCol L₀ L₁ L₂ i = 1 := by
  have hpos : (0 : ℝ) < (prism3Len L₀ L₁ L₂ i : ℝ) := by
    refine Nat.cast_pos.mpr ?_
    fin_cases i <;> dsimp [prism3Len] <;> omega
  dsimp [pCol]
  exact mul_one_div_cancel (ne_of_gt hpos)

/-- Normalized vertical coordinate `α(v) = s / L_i ∈ [0, 1]`. -/
noncomputable def alphaOf (L₀ L₁ L₂ : ℕ) (v : Fin (prism3Vertices L₀ L₁ L₂)) : ℝ :=
  (prism3Pos L₀ L₁ L₂ v : ℝ) * pCol L₀ L₁ L₂ (prism3Col L₀ L₁ L₂ v)

lemma alphaOf_nonneg {L₀ L₁ L₂ : ℕ} (h₀ : 1 ≤ L₀) (h₁ : 1 ≤ L₁) (h₂ : 1 ≤ L₂)
    (v : Fin (prism3Vertices L₀ L₁ L₂)) : 0 ≤ alphaOf L₀ L₁ L₂ v :=
  mul_nonneg (Nat.cast_nonneg _) (le_of_lt (pCol_pos h₀ h₁ h₂ _))

lemma alphaOf_le_one {L₀ L₁ L₂ : ℕ} (h₀ : 1 ≤ L₀) (h₁ : 1 ≤ L₁) (h₂ : 1 ≤ L₂)
    (v : Fin (prism3Vertices L₀ L₁ L₂)) : alphaOf L₀ L₁ L₂ v ≤ 1 := by
  dsimp [alphaOf]
  have hle : (prism3Pos L₀ L₁ L₂ v : ℝ) ≤
      (prism3Len L₀ L₁ L₂ (prism3Col L₀ L₁ L₂ v) : ℝ) :=
    Nat.cast_le.mpr (prism3Pos_le L₀ L₁ L₂ v)
  calc
    (prism3Pos L₀ L₁ L₂ v : ℝ) * pCol L₀ L₁ L₂ (prism3Col L₀ L₁ L₂ v)
        ≤ (prism3Len L₀ L₁ L₂ (prism3Col L₀ L₁ L₂ v) : ℝ) *
            pCol L₀ L₁ L₂ (prism3Col L₀ L₁ L₂ v) :=
          mul_le_mul_of_nonneg_right hle (le_of_lt (pCol_pos h₀ h₁ h₂ _))
    _ = 1 := len_mul_pCol h₀ h₁ h₂ _

/-- Ordered-pair shortest-path distance on the weighted subdivided triangular prism. -/
noncomputable def prism3Dist (L₀ L₁ L₂ : ℕ)
    (u v : Fin (prism3Vertices L₀ L₁ L₂)) : ℝ :=
  if prism3Col L₀ L₁ L₂ u = prism3Col L₀ L₁ L₂ v then
    |alphaOf L₀ L₁ L₂ u - alphaOf L₀ L₁ L₂ v|
  else
    pCol L₀ L₁ L₂ (prism3Col L₀ L₁ L₂ u) + pCol L₀ L₁ L₂ (prism3Col L₀ L₁ L₂ v) +
      min (alphaOf L₀ L₁ L₂ u + alphaOf L₀ L₁ L₂ v)
        (2 - (alphaOf L₀ L₁ L₂ u + alphaOf L₀ L₁ L₂ v))

lemma prism3Dist_symm (L₀ L₁ L₂ : ℕ)
    (u v : Fin (prism3Vertices L₀ L₁ L₂)) :
    prism3Dist L₀ L₁ L₂ u v = prism3Dist L₀ L₁ L₂ v u := by
  dsimp [prism3Dist]
  by_cases h : prism3Col L₀ L₁ L₂ u = prism3Col L₀ L₁ L₂ v
  · have h' : prism3Col L₀ L₁ L₂ v = prism3Col L₀ L₁ L₂ u := h.symm
    simp only [h, ↓reduceIte, abs_sub_comm]
  · have h' : prism3Col L₀ L₁ L₂ v ≠ prism3Col L₀ L₁ L₂ u := Ne.symm h
    simp only [h, h', ↓reduceIte]
    rw [add_comm (alphaOf L₀ L₁ L₂ u) (alphaOf L₀ L₁ L₂ v)]
    ring

/-- The LP-optimal shortest-path metric `prism3Metric L₀ L₁ L₂` on `Sym2 (Fin n)`. -/
noncomputable def prism3Metric (L₀ L₁ L₂ : ℕ) :
    Sym2 (Fin (prism3Vertices L₀ L₁ L₂)) → ℝ :=
  Sym2.lift ⟨prism3Dist L₀ L₁ L₂, prism3Dist_symm L₀ L₁ L₂⟩

@[simp]
lemma prism3Metric_mk (L₀ L₁ L₂ : ℕ) (u v : Fin (prism3Vertices L₀ L₁ L₂)) :
    prism3Metric L₀ L₁ L₂ s(u, v) = prism3Dist L₀ L₁ L₂ u v := rfl

private lemma circle_tri_same {a b c : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    |a - c| ≤ min (a + b) (2 - (a + b)) + min (b + c) (2 - (b + c)) := by
  rw [abs_le]
  rcases min_cases (a + b) (2 - (a + b)) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases min_cases (b + c) (2 - (b + c)) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    constructor <;> linarith

private lemma circle_tri_diff {a b c : ℝ}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hc0 : 0 ≤ c) :
    min (a + c) (2 - (a + c)) ≤ min (a + b) (2 - (a + b)) + min (b + c) (2 - (b + c)) := by
  rcases min_cases (a + b) (2 - (a + b)) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases min_cases (b + c) (2 - (b + c)) with ⟨h2, _⟩ | ⟨h2, _⟩
  · exact le_trans (min_le_left _ _) (by linarith)
  · exact le_trans (min_le_right _ _) (by linarith)
  · exact le_trans (min_le_right _ _) (by linarith)
  · exact le_trans (min_le_right _ _) (by linarith)

private lemma circle_step_same {a b c : ℝ} :
    min (a + c) (2 - (a + c)) ≤ |a - b| + min (b + c) (2 - (b + c)) := by
  have hab := le_abs_self (a - b)
  have hba := neg_le_abs (a - b)
  rcases min_cases (b + c) (2 - (b + c)) with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact le_trans (min_le_left _ _) (by linarith)
  · exact le_trans (min_le_right _ _) (by linarith)

/-- `prism3Metric L₀ L₁ L₂` satisfies nonnegativity and the triangle inequality. -/
theorem isMetric_prism3Metric {L₀ L₁ L₂ : ℕ} (h₀ : 1 ≤ L₀) (h₁ : 1 ≤ L₁) (h₂ : 1 ≤ L₂) :
    IsMetric (prism3Metric L₀ L₁ L₂) := by
  constructor
  · intro e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [prism3Metric_mk, prism3Dist]
      by_cases h : prism3Col L₀ L₁ L₂ u = prism3Col L₀ L₁ L₂ v
      · simp only [h, ↓reduceIte]; exact abs_nonneg _
      · simp only [h, ↓reduceIte]
        have hu0 := alphaOf_nonneg h₀ h₁ h₂ u
        have hu1 := alphaOf_le_one h₀ h₁ h₂ u
        have hv0 := alphaOf_nonneg h₀ h₁ h₂ v
        have hv1 := alphaOf_le_one h₀ h₁ h₂ v
        have hpu := pCol_pos h₀ h₁ h₂ (prism3Col L₀ L₁ L₂ u)
        have hpv := pCol_pos h₀ h₁ h₂ (prism3Col L₀ L₁ L₂ v)
        have hmin : 0 ≤ min (alphaOf L₀ L₁ L₂ u + alphaOf L₀ L₁ L₂ v)
            (2 - (alphaOf L₀ L₁ L₂ u + alphaOf L₀ L₁ L₂ v)) :=
          le_min (by linarith) (by linarith)
        linarith
  · intro u v w
    simp only [prism3Metric_mk, prism3Dist]
    have hu0 := alphaOf_nonneg h₀ h₁ h₂ u
    have hu1 := alphaOf_le_one h₀ h₁ h₂ u
    have hv0 := alphaOf_nonneg h₀ h₁ h₂ v
    have hv1 := alphaOf_le_one h₀ h₁ h₂ v
    have hw0 := alphaOf_nonneg h₀ h₁ h₂ w
    have hw1 := alphaOf_le_one h₀ h₁ h₂ w
    have hpu := pCol_pos h₀ h₁ h₂ (prism3Col L₀ L₁ L₂ u)
    have hpv := pCol_pos h₀ h₁ h₂ (prism3Col L₀ L₁ L₂ v)
    have hpw := pCol_pos h₀ h₁ h₂ (prism3Col L₀ L₁ L₂ w)
    by_cases huv : prism3Col L₀ L₁ L₂ u = prism3Col L₀ L₁ L₂ v <;>
      by_cases hvw : prism3Col L₀ L₁ L₂ v = prism3Col L₀ L₁ L₂ w
    · simp only [huv, hvw, ↓reduceIte]
      exact abs_sub_le _ _ _
    · simp only [huv, hvw, ↓reduceIte]
      have h1 := circle_step_same (a := alphaOf L₀ L₁ L₂ u)
        (b := alphaOf L₀ L₁ L₂ v) (c := alphaOf L₀ L₁ L₂ w)
      linarith
    · have huw : prism3Col L₀ L₁ L₂ u ≠ prism3Col L₀ L₁ L₂ w := fun h => huv (h.trans hvw.symm)
      simp only [hvw, huw, ↓reduceIte]
      have h1 := circle_step_same (a := alphaOf L₀ L₁ L₂ w)
        (b := alphaOf L₀ L₁ L₂ v) (c := alphaOf L₀ L₁ L₂ u)
      rw [abs_sub_comm (alphaOf L₀ L₁ L₂ w) (alphaOf L₀ L₁ L₂ v),
        add_comm (alphaOf L₀ L₁ L₂ w) (alphaOf L₀ L₁ L₂ u),
        add_comm (alphaOf L₀ L₁ L₂ v) (alphaOf L₀ L₁ L₂ u)] at h1
      linarith
    · by_cases huw : prism3Col L₀ L₁ L₂ u = prism3Col L₀ L₁ L₂ w
      · have hwv : prism3Col L₀ L₁ L₂ w ≠ prism3Col L₀ L₁ L₂ v := by rw [← huw]; exact huv
        simp only [hwv, hvw, huw, ↓reduceIte]
        have h1 := circle_tri_same hu0 hu1 hv0 hv1 hw0 hw1
        linarith
      · simp only [huv, hvw, huw, ↓reduceIte]
        have h1 := circle_tri_diff hu0 hv0 hv1 hw0
        linarith

/-! ### Section 2: Exact LP Value and Subtour-LP Optimality of `prism3Point` -/

/-- Column block `B_i = {(i, s) : 0 ≤ s ≤ L_i}` as a `Finset`. -/
def prism3ColBlock (L₀ L₁ L₂ : ℕ) (i : Fin 3) :
    Finset (Fin (prism3Vertices L₀ L₁ L₂)) :=
  Finset.univ.filter fun v => prism3Col L₀ L₁ L₂ v = i

lemma prism3Metric_spoke {L₀ L₁ L₂ : ℕ} (h₀ : 1 ≤ L₀) (h₁ : 1 ≤ L₁) (h₂ : 1 ≤ L₂)
    (i : Fin 3) (s : Fin (prism3Len L₀ L₁ L₂ i)) :
    prism3Metric L₀ L₁ L₂ (prism3SpokeMap L₀ L₁ L₂ i s) = pCol L₀ L₁ L₂ i := by
  dsimp only [prism3SpokeMap, prism3Metric_mk, prism3Dist]
  simp only [prism3Col_node, ↓reduceIte, alphaOf, prism3Pos_node]
  have hp := pCol_pos h₀ h₁ h₂ i
  have hsub :
      (s.1 : ℝ) * pCol L₀ L₁ L₂ i - ((s.1 + 1 : ℕ) : ℝ) * pCol L₀ L₁ L₂ i =
        -pCol L₀ L₁ L₂ i := by
    push_cast; ring
  rw [hsub, abs_neg, abs_of_pos hp]

lemma prism3Metric_rim {L₀ L₁ L₂ : ℕ} (h₀ : 1 ≤ L₀) (h₁ : 1 ≤ L₁) (h₂ : 1 ≤ L₂)
    (p : Fin 3 × Bool) :
    prism3Metric L₀ L₁ L₂ (prism3RimMap L₀ L₁ L₂ p) =
      pCol L₀ L₁ L₂ p.1 + pCol L₀ L₁ L₂ (nextCol3 p.1) := by
  rcases p with ⟨i, b⟩
  have hne : i ≠ nextCol3 i := by fin_cases i <;> decide
  cases b
  · dsimp only [prism3RimMap, prism3End, prism3Top, prism3Metric_mk, prism3Dist]
    simp only [Bool.false_eq_true, ↓reduceIte, prism3Col_node, hne, alphaOf, prism3Pos_node,
      Nat.cast_zero, zero_mul, add_zero]
    have hmin : min (0 : ℝ) (2 - 0) = 0 := min_eq_left (by norm_num)
    linarith
  · dsimp only [prism3RimMap, prism3End, prism3Bot, prism3Metric_mk, prism3Dist]
    simp only [↓reduceIte, prism3Col_node, hne, alphaOf, prism3Pos_node,
      len_mul_pCol h₀ h₁ h₂]
    have hmin : min ((1 : ℝ) + 1) (2 - (1 + 1)) = 0 := by norm_num
    linarith

/-- Exact LP cost of `prism3Point L₀ L₁ L₂` under `prism3Metric L₀ L₁ L₂`:
`3 + 2 * (1 / L₀ + 1 / L₁ + 1 / L₂)`. -/
theorem lpCost_prism3Metric_prism3Point {L₀ L₁ L₂ : ℕ}
    (h₀ : 1 ≤ L₀) (h₁ : 1 ≤ L₁) (h₂ : 1 ≤ L₂) :
    lpCost (prism3Metric L₀ L₁ L₂) (prism3Point L₀ L₁ L₂) =
      3 + 2 * ((1 : ℝ) / (L₀ : ℝ) + (1 : ℝ) / (L₁ : ℝ) + (1 : ℝ) / (L₂ : ℝ)) := by
  rw [lpCost_prism3Point h₀ h₁ h₂]
  have hsp :
      (∑ i : Fin 3, ∑ s : Fin (prism3Len L₀ L₁ L₂ i),
          prism3Metric L₀ L₁ L₂ (prism3SpokeMap L₀ L₁ L₂ i s)) = 3 := by
    rw [sum_fin3]
    simp only [prism3Metric_spoke h₀ h₁ h₂, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, len_mul_pCol h₀ h₁ h₂]
    norm_num
  have hrim :
      (∑ p : Fin 3 × Bool, prism3Metric L₀ L₁ L₂ (prism3RimMap L₀ L₁ L₂ p)) =
        4 * ((1 : ℝ) / (L₀ : ℝ) + (1 : ℝ) / (L₁ : ℝ) + (1 : ℝ) / (L₂ : ℝ)) := by
    simp only [prism3Metric_rim h₀ h₁ h₂]
    rw [Fintype.sum_prod_type_right, Fintype.sum_bool, sum_fin3]
    dsimp [pCol, prism3Len, nextCol3]
    ring
  rw [hsp, hrim]
  ring

/-- `prism3Point L₀ L₁ L₂` is an **optimal subtour-LP solution** under `prism3Metric L₀ L₁ L₂`:
every `y ∈ subtourLP (prism3Vertices L₀ L₁ L₂)` has LP cost at least that of `prism3Point`. -/
theorem lpCost_prism3Metric_le_of_mem_subtourLP {L₀ L₁ L₂ : ℕ}
    (h₀ : 1 ≤ L₀) (h₁ : 1 ≤ L₁) (h₂ : 1 ≤ L₂)
    {y : Sym2 (Fin (prism3Vertices L₀ L₁ L₂)) → ℝ}
    (hy : y ∈ subtourLP (prism3Vertices L₀ L₁ L₂)) :
    lpCost (prism3Metric L₀ L₁ L₂) (prism3Point L₀ L₁ L₂) ≤
      lpCost (prism3Metric L₀ L₁ L₂) y := by
  let π : Fin (prism3Vertices L₀ L₁ L₂) → ℝ :=
    fun v => pCol L₀ L₁ L₂ (prism3Col L₀ L₁ L₂ v) / 2
  let S : Fin 3 → Finset (Fin (prism3Vertices L₀ L₁ L₂)) := prism3ColBlock L₀ L₁ L₂
  let Y : Fin 3 → ℝ := fun i => pCol L₀ L₁ L₂ i / 2
  have hDual := lpCost_ge_of_dualPotentials (prism3Metric L₀ L₁ L₂) π Finset.univ S Y
    (fun i _ => le_of_lt (div_pos (pCol_pos h₀ h₁ h₂ i) two_pos))
    (fun i _ => ⟨prism3Top L₀ L₁ L₂ i, by simp [S, prism3ColBlock, prism3Top]⟩)
    (fun i _ hUniv => by
      have hmem : prism3Top L₀ L₁ L₂ (nextCol3 i) ∈ S i := by
        rw [hUniv]; exact mem_univ _
      have hcol : nextCol3 i = i := by
        simpa [S, prism3ColBlock, prism3Top] using hmem
      fin_cases i <;> revert hcol <;> decide)
    (fun u v huv => by
      simp only [prism3Metric_mk, prism3Dist]
      by_cases hcol : prism3Col L₀ L₁ L₂ u = prism3Col L₀ L₁ L₂ v
      · simp only [hcol, ↓reduceIte]
        have hCutZero :
            (∑ i : Fin 3, if s(u, v) ∈ cutEdges (S i) then Y i else 0) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          have hnot : s(u, v) ∉ cutEdges (S i) := by
            rw [mem_cutEdges_iff]
            simp [S, prism3ColBlock, hcol]
          simp [hnot]
        rw [hCutZero, add_zero]
        dsimp only [π]
        rw [hcol]
        have hpos_ne : prism3Pos L₀ L₁ L₂ u ≠ prism3Pos L₀ L₁ L₂ v :=
          fun hp => huv (eq_of_prism3Col_eq_of_prism3Pos_eq hcol hp)
        have hdiff_ge : (1 : ℝ) ≤ |(prism3Pos L₀ L₁ L₂ u : ℝ) - (prism3Pos L₀ L₁ L₂ v : ℝ)| := by
          by_cases hlt : prism3Pos L₀ L₁ L₂ u < prism3Pos L₀ L₁ L₂ v
          · have h1 : (prism3Pos L₀ L₁ L₂ u : ℝ) + 1 ≤ (prism3Pos L₀ L₁ L₂ v : ℝ) := by
              exact_mod_cast (Nat.succ_le_of_lt hlt)
            rw [abs_of_nonpos (by linarith)]; linarith
          · have hgt : prism3Pos L₀ L₁ L₂ v < prism3Pos L₀ L₁ L₂ u := by omega
            have h1 : (prism3Pos L₀ L₁ L₂ v : ℝ) + 1 ≤ (prism3Pos L₀ L₁ L₂ u : ℝ) := by
              exact_mod_cast (Nat.succ_le_of_lt hgt)
            rw [abs_of_nonneg (by linarith)]; linarith
        have hp_pos := pCol_pos h₀ h₁ h₂ (prism3Col L₀ L₁ L₂ v)
        have hsub_eq :
            |alphaOf L₀ L₁ L₂ u - alphaOf L₀ L₁ L₂ v| =
              |(prism3Pos L₀ L₁ L₂ u : ℝ) - (prism3Pos L₀ L₁ L₂ v : ℝ)| *
                pCol L₀ L₁ L₂ (prism3Col L₀ L₁ L₂ v) := by
          dsimp [alphaOf]
          rw [hcol, ← sub_mul, abs_mul, abs_of_pos hp_pos]
        rw [hsub_eq]
        have hmul := mul_le_mul_of_nonneg_right hdiff_ge (le_of_lt hp_pos)
        linarith
      · simp only [hcol, ↓reduceIte]
        have hCutSum :
            (∑ i : Fin 3, if s(u, v) ∈ cutEdges (S i) then Y i else 0) =
              pCol L₀ L₁ L₂ (prism3Col L₀ L₁ L₂ u) / 2 +
                pCol L₀ L₁ L₂ (prism3Col L₀ L₁ L₂ v) / 2 := by
          rw [sum_fin3]
          simp only [mem_cutEdges_iff, S, prism3ColBlock, Finset.mem_filter,
            Finset.mem_univ, true_and]
          generalize hcu : prism3Col L₀ L₁ L₂ u = cu at hcol ⊢
          generalize hcv : prism3Col L₀ L₁ L₂ v = cv at hcol ⊢
          fin_cases cu <;> fin_cases cv <;> (try exact absurd rfl hcol) <;>
            simp [Y] <;> ring
        rw [hCutSum]
        dsimp only [π]
        have hu0 := alphaOf_nonneg h₀ h₁ h₂ u
        have hu1 := alphaOf_le_one h₀ h₁ h₂ u
        have hv0 := alphaOf_nonneg h₀ h₁ h₂ v
        have hv1 := alphaOf_le_one h₀ h₁ h₂ v
        have hmin : 0 ≤ min (alphaOf L₀ L₁ L₂ u + alphaOf L₀ L₁ L₂ v)
            (2 - (alphaOf L₀ L₁ L₂ u + alphaOf L₀ L₁ L₂ v)) :=
          le_min (by linarith) (by linarith)
        linarith)
    hy
  have hNodeSum :
      2 * (∑ v : Fin (prism3Vertices L₀ L₁ L₂), π v) =
        3 + ((1 : ℝ) / (L₀ : ℝ) + (1 : ℝ) / (L₁ : ℝ) + (1 : ℝ) / (L₂ : ℝ)) := by
    rw [← Equiv.sum_comp (prism3Equiv L₀ L₁ L₂) π]
    have hcomp :
        (∑ x : (Σ i : Fin 3, Fin (prism3Len L₀ L₁ L₂ i + 1)), π (prism3Equiv L₀ L₁ L₂ x)) =
          ∑ i : Fin 3, ∑ _s : Fin (prism3Len L₀ L₁ L₂ i + 1), pCol L₀ L₁ L₂ i / 2 := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => ?_
      dsimp [π, prism3Col]
      rw [(prism3Equiv L₀ L₁ L₂).symm_apply_apply]
    rw [hcomp, sum_fin3]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    have e0 := len_mul_pCol h₀ h₁ h₂ 0
    have e1 := len_mul_pCol h₀ h₁ h₂ 1
    have e2 := len_mul_pCol h₀ h₁ h₂ 2
    dsimp [pCol, prism3Len] at e0 e1 e2 ⊢
    linarith
  have hYSum :
      2 * (∑ i : Fin 3, Y i) =
        (1 : ℝ) / (L₀ : ℝ) + (1 : ℝ) / (L₁ : ℝ) + (1 : ℝ) / (L₂ : ℝ) := by
    rw [sum_fin3]
    dsimp [Y, pCol, prism3Len]
    ring
  rw [lpCost_prism3Metric_prism3Point h₀ h₁ h₂]
  linarith

end TruthMines.MetricTSPFourThirds
