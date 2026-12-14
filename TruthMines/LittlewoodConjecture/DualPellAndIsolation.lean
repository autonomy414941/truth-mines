import TruthMines.LittlewoodConjecture.PellToralDynamics

/-!
# Symmetric Null-Plane Escape, Mahler Systole Bounds, and Anisotropic `SO(2, 1)(ℤ)` Dual-Pell Symmetry

This module establishes two complementary structural pillars connecting homogeneous dynamics on
`SL₃(ℝ) / SL₃(ℤ)` with the arithmetic of distinct quadratic irrational pairs `(√a, √b)`:

1. **Global Cubic-Product Gap, Symmetric Null-Plane Escape, and Limit-Lattice Separation**
   (`uniform_cubic_gap_of_not_littlewoodPair`, `symmetric_ray_uniform_mahler_systole`,
   `bounded_symmetric_ray_eventually_nonnull`):
   for any putative counterexample `(x, y) ∈ Bad(ℝ)²` to Littlewood's conjecture:
   - the cubic form `|q| · |p₁ - q x| · |p₂ - q y|` has a *global* uniform lower bound `δ > 0`
     across all `(q, p₁, p₂) ∈ ℤ³` with `q ≠ 0` (combining the `liminf` gap at `q ≥ N₀` with the
     `Bad(ℝ)²` floor on `1 ≤ q < N₀`);
   - pushing `u_{x,y} ℤ³` along the symmetric diagonal ray `a(t, t) = diag(e⁻²ᵗ, eᵗ, eᵗ)` (`t ≥ 0`)
     expands every nonzero vector in the rank-2 null sublattice `M₀ = {q = 0}` at rate `≥ eᵗ → ∞`
     while keeping the cube of the supremum norm of every nonzero vector in `a(t, t) u_{x,y} ℤ³`
     uniformly bounded below by `min 1 δ > 0` (Mahler compactness systole criterion);
   - consequently, any bounded sequence of nonzero rescaled lattice vectors along `t_k → +∞` is
     eventually strictly outside `M₀` (`q_k ≠ 0`) and satisfies `|w_{k,0} w_{k,1} w_{k,2}| ≥ δ`,
     eliminating the null sublattice in every sequential limit lattice `L_∞`.
2. **Non-Abelian Cocompact `SO(2, 1)(ℤ)` Dual-Pell Stabilizer for `(√a, √b)` and `(√2, √3)`**
   (`dualPellQuadForm_pellAutoLeft`, `dualPellQuadForm_pellAutoRight`,
   `pellAutoLeft_pellAutoRight_noncomm_two_three`, `dualPellQuadForm_two_three_eq_zero_iff`,
   `dualPellQuadForm_two_three_rat_anisotropic`):
   both embedded `SL₃(ℤ)` Pell automorphisms for `√a` and `√b` preserve the indefinite ternary
   integer quadratic form `Q_{a,b}(q, p₁, p₂) = b p₁² + a p₂² - a b q²`, generate a non-abelian
   subgroup of `SO_{Q_{2,3}}(ℤ) ⊂ SL₃(ℤ)` at `(a, b) = (2, 3)`, and `Q_{2,3} = 3 p₁² + 2 p₂² - 6 q²`
   is strictly anisotropic over `ℤ` and `ℚ` (`Q_{2,3}(q, p₁, p₂) = 0 ↔ q = p₁ = p₂ = 0`).
-/

set_option autoImplicit false

namespace TruthMines.LittlewoodConjecture

/-! ## Section 1: Global Cubic Gap on `Bad(ℝ)²`, Null-Plane Escape, and Mahler Systole Bounds -/

/-- For `(x, y) ∈ Bad(ℝ)²`, failure of `LittlewoodPair x y` yields a global uniform lower bound
`δ > 0` on `|q| · |p₁ - q x| · |p₂ - q y|` across *all* `(q, p₁, p₂) ∈ ℤ³` with `q ≠ 0`. -/
theorem uniform_cubic_gap_of_not_littlewoodPair {x y : ℝ}
    (hx : IsBadlyApproxReal x) (hy : IsBadlyApproxReal y)
    (hnot : ¬ LittlewoodPair x y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q p₁ p₂ : ℤ, q ≠ 0 →
      δ ≤ |(q : ℝ)| * |(p₁ : ℝ) - (q : ℝ) * x| * |(p₂ : ℝ) - (q : ℝ) * y| := by
  rcases hx with ⟨c₁, hc₁, hbad₁⟩
  rcases hy with ⟨c₂, hc₂, hbad₂⟩
  unfold LittlewoodPair at hnot
  push Not at hnot
  rcases hnot with ⟨ε, hε, N₀, hlow⟩
  let M : ℕ := max N₀ 1
  have hM1 : 1 ≤ M := le_max_right N₀ 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  let δ : ℝ := min ε ((c₁ * c₂) / (M : ℝ))
  have hδ_pos : 0 < δ := lt_min hε (div_pos (mul_pos hc₁ hc₂) hM_pos)
  refine ⟨δ, hδ_pos, fun q p₁ p₂ hq => ?_⟩
  let Q : ℕ := q.natAbs
  have hQ1 : 1 ≤ Q := Int.natAbs_pos.mpr hq
  have hQ_cast : (Q : ℝ) = |(q : ℝ)| := by
    dsimp [Q]
    rw [← Int.cast_natCast, ← Int.cast_abs]
    exact_mod_cast Int.natCast_natAbs q
  have hQx_le : nearestIntDist ((Q : ℝ) * x) ≤ |(p₁ : ℝ) - (q : ℝ) * x| := by
    dsimp [Q]
    rw [nearestIntDist_natAbs_mul, abs_sub_comm]
    exact nearestIntDist_le_abs_sub_int ((q : ℝ) * x) p₁
  have hQy_le : nearestIntDist ((Q : ℝ) * y) ≤ |(p₂ : ℝ) - (q : ℝ) * y| := by
    dsimp [Q]
    rw [nearestIntDist_natAbs_mul, abs_sub_comm]
    exact nearestIntDist_le_abs_sub_int ((q : ℝ) * y) p₂
  have hprod_ge_dist :
      (Q : ℝ) * nearestIntDist ((Q : ℝ) * x) * nearestIntDist ((Q : ℝ) * y) ≤
        |(q : ℝ)| * |(p₁ : ℝ) - (q : ℝ) * x| * |(p₂ : ℝ) - (q : ℝ) * y| := by
    have hm1 : (Q : ℝ) * nearestIntDist ((Q : ℝ) * x) ≤
        |(q : ℝ)| * |(p₁ : ℝ) - (q : ℝ) * x| := by
      nth_rw 1 [hQ_cast]
      exact mul_le_mul_of_nonneg_left hQx_le (abs_nonneg _)
    exact mul_le_mul hm1 hQy_le (nearestIntDist_nonneg _)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  by_cases hQN : N₀ ≤ Q
  · exact le_trans (min_le_left _ _) (le_trans (hlow Q hQN hQ1) hprod_ge_dist)
  · have hQM : (Q : ℝ) ≤ (M : ℝ) := by
      have : Q ≤ M := le_trans (Nat.le_of_lt (Nat.lt_of_not_le hQN)) (le_max_left N₀ 1)
      exact_mod_cast this
    have h1 := hbad₁ Q hQ1
    have h2 := hbad₂ Q hQ1
    have hc12 : c₁ * c₂ ≤
        (M : ℝ) * ((Q : ℝ) * nearestIntDist ((Q : ℝ) * x) * nearestIntDist ((Q : ℝ) * y)) := by
      calc c₁ * c₂
          ≤ ((Q : ℝ) * nearestIntDist ((Q : ℝ) * x)) *
              ((Q : ℝ) * nearestIntDist ((Q : ℝ) * y)) :=
            mul_le_mul h1 h2 hc₂.le (mul_nonneg (Nat.cast_nonneg Q) (nearestIntDist_nonneg _))
        _ = (Q : ℝ) * ((Q : ℝ) * nearestIntDist ((Q : ℝ) * x) *
              nearestIntDist ((Q : ℝ) * y)) := by ring
        _ ≤ (M : ℝ) * ((Q : ℝ) * nearestIntDist ((Q : ℝ) * x) *
              nearestIntDist ((Q : ℝ) * y)) :=
            mul_le_mul_of_nonneg_right hQM
              (mul_nonneg (mul_nonneg (Nat.cast_nonneg Q) (nearestIntDist_nonneg _))
                (nearestIntDist_nonneg _))
    have hdiv : (c₁ * c₂) / (M : ℝ) ≤
        (Q : ℝ) * nearestIntDist ((Q : ℝ) * x) * nearestIntDist ((Q : ℝ) * y) :=
      (div_le_iff₀' hM_pos).mpr hc12
    exact le_trans (min_le_right _ _) (le_trans hdiv hprod_ge_dist)

/-- Unipotent lattice image `u_{x,y} (q, p₁, p₂)ᵀ = (q, p₁ - q x, p₂ - q y)ᵀ ∈ ℝ³`. -/
def sl3UnipotentVec (x y : ℝ) (q p₁ p₂ : ℤ) : ℝ × ℝ × ℝ :=
  ((q : ℝ), (p₁ : ℝ) - (q : ℝ) * x, (p₂ : ℝ) - (q : ℝ) * y)

/-- Full two-parameter `SL₃(ℝ)` diagonal action `diag(e^{-(t₁+t₂)}, e^{t₁}, e^{t₂})`. -/
noncomputable def sl3DiagAct (t₁ t₂ : ℝ) (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (Real.exp (-(t₁ + t₂)) * v.1, Real.exp t₁ * v.2.1, Real.exp t₂ * v.2.2)

/-- Supremum norm `‖v‖_∞ = max(|v₀|, |v₁|, |v₂|)` on `ℝ³`. -/
def vecSupNorm3 (v : ℝ × ℝ × ℝ) : ℝ :=
  max |v.1| (max |v.2.1| |v.2.2|)

/-- Homogeneous cubic product `P(v) = |v₀| · |v₁| · |v₂|` on `ℝ³`. -/
def vecCubicProd3 (v : ℝ × ℝ × ℝ) : ℝ :=
  |v.1| * |v.2.1| * |v.2.2|

theorem vecSupNorm3_nonneg (v : ℝ × ℝ × ℝ) : 0 ≤ vecSupNorm3 v :=
  le_trans (abs_nonneg v.1) (le_max_left _ _)

/-- Exact invariance of `vecCubicProd3` under the full two-sided diagonal group `A ⊂ SL₃(ℝ)`. -/
theorem vecCubicProd3_sl3DiagAct (t₁ t₂ : ℝ) (v : ℝ × ℝ × ℝ) :
    vecCubicProd3 (sl3DiagAct t₁ t₂ v) = vecCubicProd3 v := by
  dsimp [vecCubicProd3, sl3DiagAct]
  rw [abs_mul, abs_mul, abs_mul,
    abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (-(t₁ + t₂)) * Real.exp t₁ * Real.exp t₂ = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]
    have : -(t₁ + t₂) + t₁ + t₂ = 0 := by ring
    rw [this, Real.exp_zero]
  calc (Real.exp (-(t₁ + t₂)) * |v.1|) * (Real.exp t₁ * |v.2.1|) * (Real.exp t₂ * |v.2.2|)
      = (Real.exp (-(t₁ + t₂)) * Real.exp t₁ * Real.exp t₂) * (|v.1| * |v.2.1| * |v.2.2|) := by
        ring
    _ = |v.1| * |v.2.1| * |v.2.2| := by rw [hexp, one_mul]

theorem vecCubicProd3_le_vecSupNorm3_cube (v : ℝ × ℝ × ℝ) :
    vecCubicProd3 v ≤ (vecSupNorm3 v) ^ 3 := by
  have h0 : |v.1| ≤ vecSupNorm3 v := le_max_left _ _
  have h1 : |v.2.1| ≤ vecSupNorm3 v := le_trans (le_max_left _ _) (le_max_right _ _)
  have h2 : |v.2.2| ≤ vecSupNorm3 v := le_trans (le_max_right _ _) (le_max_right _ _)
  have hnn : 0 ≤ vecSupNorm3 v := vecSupNorm3_nonneg v
  have h01 : |v.1| * |v.2.1| ≤ vecSupNorm3 v * vecSupNorm3 v :=
    mul_le_mul h0 h1 (abs_nonneg _) hnn
  calc vecCubicProd3 v
      = (|v.1| * |v.2.1|) * |v.2.2| := rfl
    _ ≤ (vecSupNorm3 v * vecSupNorm3 v) * vecSupNorm3 v :=
        mul_le_mul h01 h2 (abs_nonneg _) (mul_nonneg hnn hnn)
    _ = (vecSupNorm3 v) ^ 3 := by ring

/-- **Symmetric Null-Sublattice Escape**:
every nonzero vector `(0, p₁, p₂)ᵀ` in the rank-2 null sublattice `M₀` has supremum norm `≥ eᵗ`
under `a(t, t) = diag(e⁻²ᵗ, eᵗ, eᵗ)`. -/
theorem null_sublattice_escape_symmetric_ray (x y t : ℝ) {p₁ p₂ : ℤ}
    (hp : p₁ ≠ 0 ∨ p₂ ≠ 0) :
    Real.exp t ≤ vecSupNorm3 (sl3DiagAct t t (sl3UnipotentVec x y 0 p₁ p₂)) := by
  dsimp only [vecSupNorm3, sl3DiagAct, sl3UnipotentVec]
  rcases hp with hp₁ | hp₂
  · have h1 : (1 : ℝ) ≤ |(p₁ : ℝ)| := by
      have : (1 : ℤ) ≤ |p₁| := Int.one_le_abs hp₁
      exact_mod_cast this
    calc Real.exp t
        = Real.exp t * 1 := (mul_one _).symm
      _ ≤ Real.exp t * |(p₁ : ℝ)| := mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg t)
      _ = |Real.exp t * ((p₁ : ℝ) - ((0 : ℤ) : ℝ) * x)| := by
          rw [Int.cast_zero, zero_mul, sub_zero, abs_mul, abs_of_pos (Real.exp_pos t)]
      _ ≤ max |Real.exp (-(t + t)) * ((0 : ℤ) : ℝ)|
            (max |Real.exp t * ((p₁ : ℝ) - ((0 : ℤ) : ℝ) * x)|
              |Real.exp t * ((p₂ : ℝ) - ((0 : ℤ) : ℝ) * y)|) :=
          le_trans (le_max_left _ _) (le_max_right _ _)
  · have h2 : (1 : ℝ) ≤ |(p₂ : ℝ)| := by
      have : (1 : ℤ) ≤ |p₂| := Int.one_le_abs hp₂
      exact_mod_cast this
    calc Real.exp t
        = Real.exp t * 1 := (mul_one _).symm
      _ ≤ Real.exp t * |(p₂ : ℝ)| := mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg t)
      _ = |Real.exp t * ((p₂ : ℝ) - ((0 : ℤ) : ℝ) * y)| := by
          rw [Int.cast_zero, zero_mul, sub_zero, abs_mul, abs_of_pos (Real.exp_pos t)]
      _ ≤ max |Real.exp (-(t + t)) * ((0 : ℤ) : ℝ)|
            (max |Real.exp t * ((p₁ : ℝ) - ((0 : ℤ) : ℝ) * x)|
              |Real.exp t * ((p₂ : ℝ) - ((0 : ℤ) : ℝ) * y)|) :=
          le_trans (le_max_right _ _) (le_max_right _ _)

/-- **Uniform Mahler Compactness Systole along the Symmetric Null-Escape Ray**:
if `(x, y) ∈ Bad(ℝ)²` fails `LittlewoodPair x y`, there exists `η > 0` such that for *every*
`t ≥ 0` and *every* nonzero `(q, p₁, p₂) ∈ ℤ³ \ {(0, 0, 0)}`,
`η ≤ ‖a(t, t) u_{x,y} (q, p₁, p₂)ᵀ‖_∞³`. -/
theorem symmetric_ray_uniform_mahler_systole {x y : ℝ}
    (hx : IsBadlyApproxReal x) (hy : IsBadlyApproxReal y)
    (hnot : ¬ LittlewoodPair x y) :
    ∃ η : ℝ, 0 < η ∧ ∀ (t : ℝ), 0 ≤ t → ∀ (q p₁ p₂ : ℤ),
      (q ≠ 0 ∨ p₁ ≠ 0 ∨ p₂ ≠ 0) →
      η ≤ (vecSupNorm3 (sl3DiagAct t t (sl3UnipotentVec x y q p₁ p₂))) ^ 3 := by
  rcases uniform_cubic_gap_of_not_littlewoodPair hx hy hnot with ⟨δ, hδ_pos, hgap⟩
  refine ⟨min 1 δ, lt_min one_pos hδ_pos, fun t ht q p₁ p₂ hnz => ?_⟩
  by_cases hq : q = 0
  · subst hq
    have hp : p₁ ≠ 0 ∨ p₂ ≠ 0 := by
      rcases hnz with h | h | h
      · exact False.elim (h rfl)
      · exact Or.inl h
      · exact Or.inr h
    have hescape := null_sublattice_escape_symmetric_ray x y t hp
    have h1_le_exp : (1 : ℝ) ≤ Real.exp t := Real.one_le_exp ht
    have h1_le_norm : (1 : ℝ) ≤ vecSupNorm3 (sl3DiagAct t t (sl3UnipotentVec x y 0 p₁ p₂)) :=
      le_trans h1_le_exp hescape
    have h1_le_cube : (1 : ℝ) ≤
        (vecSupNorm3 (sl3DiagAct t t (sl3UnipotentVec x y 0 p₁ p₂))) ^ 3 := by
      calc (1 : ℝ) = 1 ^ 3 := by norm_num
        _ ≤ (vecSupNorm3 (sl3DiagAct t t (sl3UnipotentVec x y 0 p₁ p₂))) ^ 3 :=
          pow_le_pow_left₀ zero_le_one h1_le_norm 3
    exact le_trans (min_le_left _ _) h1_le_cube
  · have hprod_ge : δ ≤ vecCubicProd3 (sl3UnipotentVec x y q p₁ p₂) :=
      hgap q p₁ p₂ hq
    have hinv := vecCubicProd3_sl3DiagAct t t (sl3UnipotentVec x y q p₁ p₂)
    have hcube := vecCubicProd3_le_vecSupNorm3_cube
      (sl3DiagAct t t (sl3UnipotentVec x y q p₁ p₂))
    exact le_trans (min_le_right _ _) (le_trans (hinv ▸ hprod_ge) hcube)

/-- **Null-Sublattice Elimination Along Bounded Rescaled Sequences (`t_k → +∞`)**:
for any `(x, y) ∈ Bad(ℝ)²` failing `LittlewoodPair x y`, there exists `δ > 0` such that along
any sequence of nonzero integer triples `(q_k, p_{1,k}, p_{2,k})` whose symmetric-ray images
`w_k = a(t_k, t_k) u_{x,y} (q_k, p_{1,k}, p_{2,k})ᵀ` satisfy `‖w_k‖_∞ ≤ B` while `e^{t_k} > B`,
we have `q_k ≠ 0` and `δ ≤ P(w_k)` (whereas `u_{x,y} (0, 1, 0)ᵀ` has `P = 0`). -/
theorem bounded_symmetric_ray_eventually_nonnull {x y : ℝ}
    (hx : IsBadlyApproxReal x) (hy : IsBadlyApproxReal y)
    (hnot : ¬ LittlewoodPair x y) :
    vecCubicProd3 (sl3UnipotentVec x y 0 1 0) = 0 ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ (B t : ℝ) (q p₁ p₂ : ℤ),
        (q ≠ 0 ∨ p₁ ≠ 0 ∨ p₂ ≠ 0) →
        vecSupNorm3 (sl3DiagAct t t (sl3UnipotentVec x y q p₁ p₂)) ≤ B →
        B < Real.exp t →
        q ≠ 0 ∧ δ ≤ vecCubicProd3 (sl3DiagAct t t (sl3UnipotentVec x y q p₁ p₂)) := by
  refine ⟨by simp [vecCubicProd3, sl3UnipotentVec], ?_⟩
  rcases uniform_cubic_gap_of_not_littlewoodPair hx hy hnot with ⟨δ, hδ_pos, hgap⟩
  refine ⟨δ, hδ_pos, fun B t q p₁ p₂ hnz hnorm hBt => ?_⟩
  have hq : q ≠ 0 := by
    intro hq0
    subst hq0
    have hp : p₁ ≠ 0 ∨ p₂ ≠ 0 := by
      rcases hnz with h | h | h
      · exact False.elim (h rfl)
      · exact Or.inl h
      · exact Or.inr h
    have hescape := null_sublattice_escape_symmetric_ray x y t hp
    linarith
  refine ⟨hq, ?_⟩
  rw [vecCubicProd3_sl3DiagAct]
  exact hgap q p₁ p₂ hq

/-! ## Section 2: Anisotropic `SO(2, 1)(ℤ)` Dual-Pell Stabilizer for `(√a, √b)` and `(√2, √3)` -/

/-- Indefinite ternary integer quadratic form `Q_{a,b}(q, p₁, p₂) = b p₁² + a p₂² - a b q²`
simultaneously preserved by the Pell automorphisms of `√a` and `√b`. -/
def dualPellQuadForm (a b : ℤ) (v : ℤ × ℤ × ℤ) : ℤ :=
  b * v.2.1 ^ 2 + a * v.2.2 ^ 2 - a * b * v.1 ^ 2

/-- Embedded `SL₃(ℤ)` Pell automorphism for `√a` in the `(q, p₁)`-plane fixing `p₂`. -/
def pellAutoLeft (a u₁ v₁ : ℤ) (v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (u₁ * v.1 + v₁ * v.2.1, a * v₁ * v.1 + u₁ * v.2.1, v.2.2)

/-- Embedded `SL₃(ℤ)` Pell automorphism for `√b` in the `(q, p₂)`-plane fixing `p₁`. -/
def pellAutoRight (b u₂ v₂ : ℤ) (v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (u₂ * v.1 + v₂ * v.2.2, v.2.1, b * v₂ * v.1 + u₂ * v.2.2)

theorem pellAutoLeft_inv {a u₁ v₁ : ℤ} (hunit : u₁ ^ 2 - a * v₁ ^ 2 = 1)
    (v : ℤ × ℤ × ℤ) :
    pellAutoLeft a u₁ (-v₁) (pellAutoLeft a u₁ v₁ v) = v := by
  rcases v with ⟨q, p₁, p₂⟩
  dsimp [pellAutoLeft]
  have hq : u₁ * (u₁ * q + v₁ * p₁) + -v₁ * (a * v₁ * q + u₁ * p₁) =
      (u₁ ^ 2 - a * v₁ ^ 2) * q := by ring
  have hp₁ : a * -v₁ * (u₁ * q + v₁ * p₁) + u₁ * (a * v₁ * q + u₁ * p₁) =
      (u₁ ^ 2 - a * v₁ ^ 2) * p₁ := by ring
  rw [hq, hp₁, hunit, one_mul, one_mul]

theorem pellAutoRight_inv {b u₂ v₂ : ℤ} (hunit : u₂ ^ 2 - b * v₂ ^ 2 = 1)
    (v : ℤ × ℤ × ℤ) :
    pellAutoRight b u₂ (-v₂) (pellAutoRight b u₂ v₂ v) = v := by
  rcases v with ⟨q, p₁, p₂⟩
  dsimp [pellAutoRight]
  have hq : u₂ * (u₂ * q + v₂ * p₂) + -v₂ * (b * v₂ * q + u₂ * p₂) =
      (u₂ ^ 2 - b * v₂ ^ 2) * q := by ring
  have hp₂ : b * -v₂ * (u₂ * q + v₂ * p₂) + u₂ * (b * v₂ * q + u₂ * p₂) =
      (u₂ ^ 2 - b * v₂ ^ 2) * p₂ := by ring
  rw [hq, hp₂, hunit, one_mul, one_mul]

/-- Exact invariance of `dualPellQuadForm a b` under `pellAutoLeft` (`u₁² - a v₁² = 1`). -/
theorem dualPellQuadForm_pellAutoLeft {a b u₁ v₁ : ℤ}
    (hunit : u₁ ^ 2 - a * v₁ ^ 2 = 1) (v : ℤ × ℤ × ℤ) :
    dualPellQuadForm a b (pellAutoLeft a u₁ v₁ v) = dualPellQuadForm a b v := by
  dsimp [dualPellQuadForm, pellAutoLeft]
  calc b * (a * v₁ * v.1 + u₁ * v.2.1) ^ 2 + a * v.2.2 ^ 2 - a * b * (u₁ * v.1 + v₁ * v.2.1) ^ 2
      = (u₁ ^ 2 - a * v₁ ^ 2) * (b * v.2.1 ^ 2 - a * b * v.1 ^ 2) + a * v.2.2 ^ 2 := by ring
    _ = 1 * (b * v.2.1 ^ 2 - a * b * v.1 ^ 2) + a * v.2.2 ^ 2 := by rw [hunit]
    _ = b * v.2.1 ^ 2 + a * v.2.2 ^ 2 - a * b * v.1 ^ 2 := by ring

/-- Exact invariance of `dualPellQuadForm a b` under `pellAutoRight` (`u₂² - b v₂² = 1`). -/
theorem dualPellQuadForm_pellAutoRight {a b u₂ v₂ : ℤ}
    (hunit : u₂ ^ 2 - b * v₂ ^ 2 = 1) (v : ℤ × ℤ × ℤ) :
    dualPellQuadForm a b (pellAutoRight b u₂ v₂ v) = dualPellQuadForm a b v := by
  dsimp [dualPellQuadForm, pellAutoRight]
  calc b * v.2.1 ^ 2 + a * (b * v₂ * v.1 + u₂ * v.2.2) ^ 2 - a * b * (u₂ * v.1 + v₂ * v.2.2) ^ 2
      = b * v.2.1 ^ 2 + (u₂ ^ 2 - b * v₂ ^ 2) * (a * v.2.2 ^ 2 - a * b * v.1 ^ 2) := by ring
    _ = b * v.2.1 ^ 2 + 1 * (a * v.2.2 ^ 2 - a * b * v.1 ^ 2) := by rw [hunit]
    _ = b * v.2.1 ^ 2 + a * v.2.2 ^ 2 - a * b * v.1 ^ 2 := by ring

/-- The `√2` and `√3` Pell automorphisms `pellAutoLeft 2 3 2` and `pellAutoRight 3 2 1` do not
commute, generating a non-abelian discrete subgroup of `SO_{Q_{2,3}}(ℤ) ⊂ SL₃(ℤ)`. -/
theorem pellAutoLeft_pellAutoRight_noncomm_two_three :
    pellAutoLeft 2 3 2 (pellAutoRight 3 2 1 (1, 0, 0)) ≠
      pellAutoRight 3 2 1 (pellAutoLeft 2 3 2 (1, 0, 0)) := by
  decide

private lemma three_descent_dualPellQuadForm_two_three {q p₁ p₂ : ℤ}
    (h : 3 * p₁ ^ 2 + 2 * p₂ ^ 2 - 6 * q ^ 2 = 0) :
    ∃ q' p₁' p₂' : ℤ,
      q = 3 * q' ∧ p₁ = 3 * p₁' ∧ p₂ = 3 * p₂' ∧
        3 * (p₁') ^ 2 + 2 * (p₂') ^ 2 - 6 * (q') ^ 2 = 0 := by
  let p₂' : ℤ := p₂ / 3
  let r₂ : ℤ := p₂ % 3
  have hr₂_lo : 0 ≤ r₂ := Int.emod_nonneg p₂ (by norm_num)
  have hr₂_hi : r₂ < 3 := Int.emod_lt_of_pos p₂ (by norm_num)
  have hp₂_decomp : p₂ = 3 * p₂' + r₂ := by dsimp only [p₂', r₂]; omega
  have hr₂_zero : r₂ = 0 := by
    have hcases : r₂ = 0 ∨ r₂ = 1 ∨ r₂ = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · exact h0
    · have hcon : 3 * (p₁ ^ 2 + 6 * (p₂') ^ 2 + 4 * p₂' - 2 * q ^ 2) + 2 = 0 := by
        rw [hp₂_decomp, h1] at h; linarith
      omega
    · have hcon : 3 * (p₁ ^ 2 + 6 * (p₂') ^ 2 + 8 * p₂' - 2 * q ^ 2 + 2) + 2 = 0 := by
        rw [hp₂_decomp, h2] at h; linarith
      omega
  have hp₂_eq : p₂ = 3 * p₂' := by rw [hp₂_decomp, hr₂_zero, add_zero]
  have h1 : p₁ ^ 2 + 6 * (p₂') ^ 2 - 2 * q ^ 2 = 0 := by
    rw [hp₂_eq] at h; linarith
  let p₁' : ℤ := p₁ / 3
  let r₁ : ℤ := p₁ % 3
  let q' : ℤ := q / 3
  let r₀ : ℤ := q % 3
  have hr₁_lo : 0 ≤ r₁ := Int.emod_nonneg p₁ (by norm_num)
  have hr₁_hi : r₁ < 3 := Int.emod_lt_of_pos p₁ (by norm_num)
  have hr₀_lo : 0 ≤ r₀ := Int.emod_nonneg q (by norm_num)
  have hr₀_hi : r₀ < 3 := Int.emod_lt_of_pos q (by norm_num)
  have hp₁_decomp : p₁ = 3 * p₁' + r₁ := by dsimp only [p₁', r₁]; omega
  have hq_decomp : q = 3 * q' + r₀ := by dsimp only [q', r₀]; omega
  let K : ℤ := 3 * (p₁') ^ 2 + 2 * p₁' * r₁ + 2 * (p₂') ^ 2 - 6 * (q') ^ 2 - 4 * q' * r₀
  have hmod3 : 3 * K + (r₁ ^ 2 - 2 * r₀ ^ 2) = 0 := by
    dsimp [K]; rw [hp₁_decomp, hq_decomp] at h1; linarith
  have hr₁0 : r₁ = 0 ∧ r₀ = 0 := by
    have hc₁ : r₁ = 0 ∨ r₁ = 1 ∨ r₁ = 2 := by omega
    have hc₀ : r₀ = 0 ∨ r₀ = 1 ∨ r₀ = 2 := by omega
    rcases hc₁ with h10 | h11 | h12 <;> rcases hc₀ with h00 | h01 | h02
    · exact ⟨h10, h00⟩
    · rw [h10, h01] at hmod3; omega
    · rw [h10, h02] at hmod3; omega
    · rw [h11, h00] at hmod3; omega
    · rw [h11, h01] at hmod3; omega
    · rw [h11, h02] at hmod3; omega
    · rw [h12, h00] at hmod3; omega
    · rw [h12, h01] at hmod3; omega
    · rw [h12, h02] at hmod3; omega
  have hp₁_eq : p₁ = 3 * p₁' := by rw [hp₁_decomp, hr₁0.1, add_zero]
  have hq_eq : q = 3 * q' := by rw [hq_decomp, hr₁0.2, add_zero]
  refine ⟨q', p₁', p₂', hq_eq, hp₁_eq, hp₂_eq, ?_⟩
  rw [hq_eq, hp₁_eq, hp₂_eq] at h
  linarith

/-- **Strict `ℤ`-Anisotropy of the `(√2, √3)` Dual-Pell Form `3 p₁² + 2 p₂² - 6 q²`**:
`dualPellQuadForm 2 3 (q, p₁, p₂) = 0 ↔ q = 0 ∧ p₁ = 0 ∧ p₂ = 0`. -/
theorem dualPellQuadForm_two_three_eq_zero_iff (q p₁ p₂ : ℤ) :
    dualPellQuadForm 2 3 (q, p₁, p₂) = 0 ↔ q = 0 ∧ p₁ = 0 ∧ p₂ = 0 := by
  constructor
  · intro h
    have hmain : ∀ n : ℕ, ∀ a b c : ℤ,
        a.natAbs + b.natAbs + c.natAbs = n →
        3 * b ^ 2 + 2 * c ^ 2 - 6 * a ^ 2 = 0 →
        a = 0 ∧ b = 0 ∧ c = 0 := by
      intro n
      refine Nat.strong_induction_on n (fun m ih a b c hsum hzero => ?_)
      by_cases hm0 : m = 0
      · subst hm0
        have ha : a.natAbs = 0 := by omega
        have hb : b.natAbs = 0 := by omega
        have hc : c.natAbs = 0 := by omega
        exact ⟨Int.natAbs_eq_zero.mp ha, Int.natAbs_eq_zero.mp hb, Int.natAbs_eq_zero.mp hc⟩
      · rcases three_descent_dualPellQuadForm_two_three hzero with
          ⟨a', b', c', ha_eq, hb_eq, hc_eq, hzero'⟩
        have hsum3 : 3 * (a'.natAbs + b'.natAbs + c'.natAbs) = m := by
          rw [ha_eq, hb_eq, hc_eq] at hsum
          simp only [Int.natAbs_mul, show (3 : ℤ).natAbs = 3 from rfl] at hsum
          omega
        have hlt : a'.natAbs + b'.natAbs + c'.natAbs < m := by omega
        rcases ih _ hlt a' b' c' rfl hzero' with ⟨ha0, hb0, hc0⟩
        subst ha0; subst hb0; subst hc0
        simp at hsum3
        exact False.elim (hm0 hsum3.symm)
    have hform : 3 * p₁ ^ 2 + 2 * p₂ ^ 2 - 6 * q ^ 2 = 0 := by
      dsimp [dualPellQuadForm] at h; linarith
    exact hmain (q.natAbs + p₁.natAbs + p₂.natAbs) q p₁ p₂ rfl hform
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- **Strict `ℚ`-Anisotropy of `3 p₁² + 2 p₂² - 6 q²`**:
the rational orthogonal group `SO_{Q_{2,3}}(ℝ) / SO_{Q_{2,3}}(ℤ)` has no rational null rays. -/
theorem dualPellQuadForm_two_three_rat_anisotropic (q p₁ p₂ : ℚ) :
    3 * p₁ ^ 2 + 2 * p₂ ^ 2 - 6 * q ^ 2 = 0 ↔ q = 0 ∧ p₁ = 0 ∧ p₂ = 0 := by
  constructor
  · intro h
    let D : ℕ := q.den * p₁.den * p₂.den
    have hq_den : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
    have hp₁_den : (p₁.den : ℚ) ≠ 0 := by exact_mod_cast p₁.den_nz
    have hp₂_den : (p₂.den : ℚ) ≠ 0 := by exact_mod_cast p₂.den_nz
    let Q : ℤ := q.num * (p₁.den : ℤ) * (p₂.den : ℤ)
    let P₁ : ℤ := p₁.num * (q.den : ℤ) * (p₂.den : ℤ)
    let P₂ : ℤ := p₂.num * (q.den : ℤ) * (p₁.den : ℤ)
    have hQ_cast : (Q : ℚ) = q * (D : ℚ) := by
      rw [Rat.num_div_den q |>.symm]; dsimp [Q, D]; push_cast; field_simp [hq_den]
    have hP₁_cast : (P₁ : ℚ) = p₁ * (D : ℚ) := by
      rw [Rat.num_div_den p₁ |>.symm]; dsimp [P₁, D]; push_cast; field_simp [hp₁_den]
    have hP₂_cast : (P₂ : ℚ) = p₂ * (D : ℚ) := by
      rw [Rat.num_div_den p₂ |>.symm]; dsimp [P₂, D]; push_cast; field_simp [hp₂_den]
    have hint_cast : ((3 * P₁ ^ 2 + 2 * P₂ ^ 2 - 6 * Q ^ 2 : ℤ) : ℚ) = 0 := by
      push_cast
      rw [hQ_cast, hP₁_cast, hP₂_cast]
      calc 3 * (p₁ * (D : ℚ)) ^ 2 + 2 * (p₂ * (D : ℚ)) ^ 2 - 6 * (q * (D : ℚ)) ^ 2
          = (D : ℚ) ^ 2 * (3 * p₁ ^ 2 + 2 * p₂ ^ 2 - 6 * q ^ 2) := by ring
        _ = 0 := by rw [h, mul_zero]
    have hint : dualPellQuadForm 2 3 (Q, P₁, P₂) = 0 := by
      dsimp [dualPellQuadForm]
      have h0 : 3 * P₁ ^ 2 + 2 * P₂ ^ 2 - 6 * Q ^ 2 = 0 := by exact_mod_cast hint_cast
      linarith
    rcases (dualPellQuadForm_two_three_eq_zero_iff Q P₁ P₂).mp hint with ⟨hQ0, hP₁0, hP₂0⟩
    have hD_ne : (D : ℚ) ≠ 0 := by
      dsimp only [D]
      push_cast
      exact mul_ne_zero (mul_ne_zero hq_den hp₁_den) hp₂_den
    have hq0 : q = 0 := by
      have : q * (D : ℚ) = 0 := by rw [← hQ_cast]; exact_mod_cast hQ0
      exact (mul_eq_zero.mp this).resolve_right hD_ne
    have hp₁0 : p₁ = 0 := by
      have : p₁ * (D : ℚ) = 0 := by rw [← hP₁_cast]; exact_mod_cast hP₁0
      exact (mul_eq_zero.mp this).resolve_right hD_ne
    have hp₂0 : p₂ = 0 := by
      have : p₂ * (D : ℚ) = 0 := by rw [← hP₂_cast]; exact_mod_cast hP₂0
      exact (mul_eq_zero.mp this).resolve_right hD_ne
    exact ⟨hq0, hp₁0, hp₂0⟩
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num

end TruthMines.LittlewoodConjecture
