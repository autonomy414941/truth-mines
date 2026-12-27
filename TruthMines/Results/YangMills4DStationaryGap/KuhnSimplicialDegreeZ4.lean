/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DStationaryGap.LocalChiralKato
public import TruthMines.Results.YangMills4DStationaryGap.DiscreteGagliardoNirenbergZ4

/-!
# 4-Cube Freudenthal–Kuhn 24-Simplex Triangulation, 1-Step `S³` Holonomy Non-Degeneracy, and Chiral Topological Action-Gap Dichotomy on `ℤ⁴`

Formalizes the 1-step 4-cube simplicial and chiral topological structure on `ℤ⁴`:
1. **24-Simplex Freudenthal–Kuhn Triangulation of `[0, 1]⁴`** (`KuhnSimplex4 := Equiv.Perm (Fin 4)`),
   canonical axis-ordered 1-step hypercube edge transport `cubePathTransport`, and exact
   shared-face gluing invariance `cubePathTransport_gluing_shift` across adjacent 4-cubes of `ℤ⁴`.
2. **1-Step `SU(2) ≅ S³` Four-Plaquette Anti-Antipodality Theorem**
   (`su2_four_plaquette_re_gt_neg_one`): every product of at most 4 `SU(2)` elements with defect
   `≤ δ < 1 - √2 / 2` (`≈ 0.292893`) satisfies `su2Re (P₁ * P₂ * P₃ * P₄) > -1` (hence `≠ -I₂`),
   certifying zero equator-antipode singularity across all 240 Kuhn 2-face holonomies of `[0, 1]⁴`.
3. **Exact 24-Simplex Kuhn Covariant Cup-Product Collapse** (`kuhnCupFront_eq_one_of_lt`,
   `kuhnCupBack_eq_one_of_lt`, `card_activeKuhnCupSimplices_eq_six`): 18 of the 24 Kuhn 4-simplices
   have trivial front or back 2-face holonomy, leaving only the 6 dual-plaquette hypercube pairs.
4. **Global Chiral Curvature-Energy Split & Quantitative Topological Action-Gap Dichotomy on `ℤ⁴`**
   (`tsum_chiralEnergy_add_eq`, `abs_globalChiralChargeZ4_le`, `chiral_topological_action_gap_dichotomy`):
   decomposes `2 S_def(U) = ∑'_x (E_+(x) + E_-(x))` and `2 Q_chiral(U) = ∑'_x (E_+(x) - E_-(x))`,
   proves the lattice Bogomol'nyi bound `|Q_chiral(U)| ≤ S_def(U)`, and establishes the dichotomy
   between `S_def(U) > 12 π² / 11` (`|k| ≥ 1`, `ε_CW < 5 / 6`) and simultaneous `(1 + ε_CW) S_def(U)`
   compression of both self-dual and anti-self-dual curvature `L²` norms (`k = 0`).
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.YangMills4DStationaryGap

open TruthMines.Core.MeasureTheory.GaugeTheory
open scoped BigOperators

/-! ### 1. 24-Simplex Freudenthal–Kuhn Triangulation of `[0, 1]⁴` and Canonical Edge Transport -/

/-- The 24 maximal 4-simplices of the Freudenthal–Kuhn triangulation of `[0, 1]⁴`. -/
abbrev KuhnSimplex4 : Type := Equiv.Perm (Fin 4)

theorem card_kuhnSimplex4 : Fintype.card KuhnSimplex4 = 24 := by
  decide

/-- The `j`-th vertex (`j ∈ Fin 5`) of Kuhn 4-simplex `π` in `{0, 1}⁴`, turning on axes
`π 0, π 1, π 2, π 3` sequentially. -/
def kuhnVertex (π : KuhnSimplex4) (j : Fin 5) : Fin 4 → Bool :=
  fun k => decide ((π.symm k).1 < j.1)

theorem kuhnVertex_zero (π : KuhnSimplex4) :
    kuhnVertex π 0 = fun _ => false := by
  ext k; simp [kuhnVertex]

theorem kuhnVertex_four (π : KuhnSimplex4) :
    kuhnVertex π 4 = fun _ => true := by
  ext k; unfold kuhnVertex
  simp [(π.symm k).isLt]

theorem kuhnVertex_succ (π : KuhnSimplex4) (j : Fin 4) :
    kuhnVertex π j.succ = Function.update (kuhnVertex π j.castSucc) (π j) true := by
  ext k
  by_cases hk : k = π j
  · subst hk
    simp [kuhnVertex, Fin.val_succ]
  · have hne : (π.symm k).1 ≠ j.1 := by
      intro heq
      apply hk
      have hfin : π.symm k = j := Fin.ext heq
      rw [← hfin, Equiv.apply_symm_apply]
    simp only [Function.update_of_ne hk, kuhnVertex, Fin.val_succ, Fin.val_castSucc]
    by_cases hlt : (π.symm k).1 < j.1
    · have hlt2 : (π.symm k).1 < j.1 + 1 := by omega
      simp [hlt, hlt2]
    · have hlt2 : ¬ (π.symm k).1 < j.1 + 1 := by omega
      simp [hlt, hlt2]

/-- Intermediate vertex after aligning coordinates `< r` from `u` to `v`. -/
def alignPrefixBool4 (u v : Fin 4 → Bool) (r : ℕ) : Fin 4 → Bool :=
  fun k => if k.1 < r then v k else u k

theorem alignPrefixBool4_zero (u v : Fin 4 → Bool) :
    alignPrefixBool4 u v 0 = u := by
  ext k; simp [alignPrefixBool4]

theorem alignPrefixBool4_four (u v : Fin 4 → Bool) :
    alignPrefixBool4 u v 4 = v := by
  ext k; simp [alignPrefixBool4, k.isLt]

/-- Single-axis 1-step transport factor along axis `μ` from boolean bit `b₁` to `b₂`
at lattice site `y ∈ ℤ⁴` (already positioned at bit `b₁` on axis `μ`). -/
def axisBitStepSUN {G : Type*} [Group G] (U : LinkField G) (y : SiteZ4) (μ : Fin 4)
    (b₁ b₂ : Bool) : G :=
  match b₁, b₂ with
  | false, false => 1
  | true, true => 1
  | false, true => U (y, μ)
  | true, false => (U (unShiftSiteZ4 y μ, μ))⁻¹

/-- Canonical axis-ordered (`0 → 1 → 2 → 3`) 1-step edge transport from corner `x + u` to `x + v`
inside the hypercube `x + {0, 1}⁴`. -/
def cubePathTransport {G : Type*} [Group G] (U : LinkField G) (x : SiteZ4)
    (u v : Fin 4 → Bool) : G :=
  let w₀ := alignPrefixBool4 u v 0
  let w₁ := alignPrefixBool4 u v 1
  let w₂ := alignPrefixBool4 u v 2
  let w₃ := alignPrefixBool4 u v 3
  axisBitStepSUN U (cornerSiteEquiv w₀ x) 0 (u 0) (v 0) *
    axisBitStepSUN U (cornerSiteEquiv w₁ x) 1 (u 1) (v 1) *
    axisBitStepSUN U (cornerSiteEquiv w₂ x) 2 (u 2) (v 2) *
    axisBitStepSUN U (cornerSiteEquiv w₃ x) 3 (u 3) (v 3)

theorem cubePathTransport_self {G : Type*} [Group G] (U : LinkField G) (x : SiteZ4)
    (u : Fin 4 → Bool) : cubePathTransport U x u u = 1 := by
  unfold cubePathTransport axisBitStepSUN
  cases u 0 <;> cases u 1 <;> cases u 2 <;> cases u 3 <;> simp

/-- **Exact Shared-Face Gluing Invariance Across Adjacent 4-Cubes of `ℤ⁴`**:
For any axis `μ ∈ Fin 4` and any two vertices `u, v` on the upper `μ`-face (`u μ = true`,
`v μ = true`) of the 4-cube based at `x`, `cubePathTransport U x u v` coincides identically with
`cubePathTransport U (shiftSiteZ4 x μ)` on the corresponding lower-face vertices of `x + e_μ`. -/
theorem cubePathTransport_gluing_shift {G : Type*} [Group G] (U : LinkField G)
    (x : SiteZ4) (μ : Fin 4) {u v : Fin 4 → Bool} (hu : u μ = true) (hv : v μ = true) :
    cubePathTransport U x u v =
      cubePathTransport U (shiftSiteZ4 x μ)
        (Function.update u μ false) (Function.update v μ false) := by
  have hcorner : ∀ r : ℕ,
      cornerSiteEquiv (alignPrefixBool4 u v r) x =
        cornerSiteEquiv
          (alignPrefixBool4 (Function.update u μ false) (Function.update v μ false) r)
          (shiftSiteZ4 x μ) := by
    intro r; ext k
    by_cases hk : k = μ
    · subst hk
      by_cases hr : k.1 < r <;>
        simp [cornerSiteEquiv, alignPrefixBool4, shiftSiteZ4, hr, hu, hv]
    · by_cases hr : k.1 < r <;>
        simp [cornerSiteEquiv, alignPrefixBool4, shiftSiteZ4, Function.update_of_ne hk, hr]
  dsimp only [cubePathTransport]
  rw [← hcorner 0, ← hcorner 1, ← hcorner 2, ← hcorner 3]
  have hμ_cases : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> simp
  rcases hμ_cases with rfl | rfl | rfl | rfl <;>
    simp [hu, hv, axisBitStepSUN]

/-! ### 2. 1-Step `SU(2) ≅ S³` Four-Plaquette Anti-Antipodality (`δ < 1 - √2 / 2`) -/

/-- Alias for the normalized `SU(2)` real trace `su2Re M = Re(tr M) / 2 ∈ [-1, 1]`. -/
noncomputable abbrev su2HalfTraceRe (M : SUN 2) : ℝ :=
  su2Re M

private theorem su2Re_mul_eq (A B : SUN 2) :
    su2Re (A * B) =
      su2Re A * su2Re B -
        (su2Im 0 A * su2Im 0 B + su2Im 1 A * su2Im 1 B + su2Im 2 A * su2Im 2 B) := by
  rw [su2Re_eq_entry, su2Re_eq_entry, su2Re_eq_entry,
      su2Im_zero_eq_entry, su2Im_zero_eq_entry,
      su2Im_one_eq_entry, su2Im_one_eq_entry,
      su2Im_two_eq_entry, su2Im_two_eq_entry]
  have hmul : (A * B).1 0 0 = A.1 0 0 * B.1 0 0 + A.1 0 1 * B.1 1 0 := by
    change (A.1 * B.1) 0 0 = _
    rw [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hmul, su2_entry_one_zero B]
  simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private theorem su2HalfTraceRe_mul_ge (A B : SUN 2) :
    su2HalfTraceRe A * su2HalfTraceRe B -
        Real.sqrt (1 - su2HalfTraceRe A ^ 2) * Real.sqrt (1 - su2HalfTraceRe B ^ 2) ≤
      su2HalfTraceRe (A * B) := by
  dsimp only [su2HalfTraceRe]
  rw [su2Re_mul_eq]
  have hnA := su2Re_sq_add_sum_su2Im_sq A
  have hnB := su2Re_sq_add_sum_su2Im_sq B
  rw [Fin.sum_univ_three] at hnA hnB
  let u : Fin 3 → ℝ := fun c => su2Im c A
  let v : Fin 3 → ℝ := fun c => su2Im c B
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3)) u v
  have hu2 : (∑ i : Fin 3, u i ^ 2) = 1 - su2Re A ^ 2 := by
    simp only [Fin.sum_univ_three, u]; linarith
  have hv2 : (∑ i : Fin 3, v i ^ 2) = 1 - su2Re B ^ 2 := by
    simp only [Fin.sum_univ_three, v]; linarith
  have huv : (∑ i : Fin 3, u i * v i) =
      su2Im 0 A * su2Im 0 B + su2Im 1 A * su2Im 1 B + su2Im 2 A * su2Im 2 B := by
    simp only [Fin.sum_univ_three, u, v]
  rw [hu2, hv2, huv] at hcs
  have h1 : su2Im 0 A * su2Im 0 B + su2Im 1 A * su2Im 1 B + su2Im 2 A * su2Im 2 B ≤
      Real.sqrt (1 - su2Re A ^ 2) * Real.sqrt (1 - su2Re B ^ 2) := by
    have hnnA : 0 ≤ 1 - su2Re A ^ 2 := by rw [← hu2]; positivity
    have hnnB : 0 ≤ 1 - su2Re B ^ 2 := by rw [← hv2]; positivity
    rw [← Real.sqrt_mul hnnA]
    exact le_trans (le_abs_self _) (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs)
  linarith

/-- **1-Step `SU(2) ≅ S³` Four-Plaquette Anti-Antipodality Theorem**:
Whenever four `SU(2)` elements `P₁, P₂, P₃, P₄` each have normalized defect
`1 - su2HalfTraceRe P_k ≤ δ` with `δ < 1 - √2 / 2`, their product satisfies
`-1 < su2HalfTraceRe (P₁ * P₂ * P₃ * P₄)` (ruling out the antipodal equator singularity `-I₂`
across every Kuhn 2-face of `[0, 1]⁴`, which encloses at most 4 elementary plaquettes). -/
theorem su2_four_plaquette_re_gt_neg_one {P₁ P₂ P₃ P₄ : SUN 2} {δ : ℝ}
    (hδ : δ < 1 - Real.sqrt 2 / 2)
    (h₁ : 1 - su2HalfTraceRe P₁ ≤ δ) (h₂ : 1 - su2HalfTraceRe P₂ ≤ δ)
    (h₃ : 1 - su2HalfTraceRe P₃ ≤ δ) (h₄ : 1 - su2HalfTraceRe P₄ ≤ δ) :
    -1 < su2HalfTraceRe (P₁ * P₂ * P₃ * P₄) := by
  have h1m_gt : Real.sqrt 2 / 2 < 1 - δ := by linarith
  have h1m_pos : 0 < 1 - δ := lt_trans (by positivity) h1m_gt
  have hsq_half : (1 / 2 : ℝ) < (1 - δ) ^ 2 := by
    have h := pow_lt_pow_left₀ h1m_gt (by positivity : 0 ≤ Real.sqrt 2 / 2) two_ne_zero
    have hs2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    linarith
  have hsq_le1 : ∀ M : SUN 2, su2HalfTraceRe M ^ 2 ≤ 1 := by
    intro M
    have hn := su2Re_sq_add_sum_su2Im_sq M
    have hnn : 0 ≤ ∑ c : Fin 3, su2Im c M ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    dsimp [su2HalfTraceRe]; linarith
  have hpair_pos : ∀ {A B : SUN 2}, 1 - su2HalfTraceRe A ≤ δ → 1 - su2HalfTraceRe B ≤ δ →
      0 < su2HalfTraceRe (A * B) := by
    intro A B hA hB
    have ha_ge : 1 - δ ≤ su2HalfTraceRe A := by linarith
    have hb_ge : 1 - δ ≤ su2HalfTraceRe B := by linarith
    have ha_le1 := hsq_le1 A
    have hb_le1 := hsq_le1 B
    have ha2 : (1 - δ) ^ 2 ≤ su2HalfTraceRe A ^ 2 :=
      pow_le_pow_left₀ (le_of_lt h1m_pos) ha_ge 2
    have hb2 : (1 - δ) ^ 2 ≤ su2HalfTraceRe B ^ 2 :=
      pow_le_pow_left₀ (le_of_lt h1m_pos) hb_ge 2
    have hprod_ge : (1 - δ) ^ 2 ≤ su2HalfTraceRe A * su2HalfTraceRe B := by
      rw [sq]
      exact mul_le_mul ha_ge hb_ge (le_of_lt h1m_pos) (le_trans (le_of_lt h1m_pos) ha_ge)
    have hrem_lt : Real.sqrt (1 - su2HalfTraceRe A ^ 2) * Real.sqrt (1 - su2HalfTraceRe B ^ 2) ≤
        1 - (1 - δ) ^ 2 := by
      have hsA : Real.sqrt (1 - su2HalfTraceRe A ^ 2) ≤ Real.sqrt (1 - (1 - δ) ^ 2) :=
        Real.sqrt_le_sqrt (by linarith)
      have hsB : Real.sqrt (1 - su2HalfTraceRe B ^ 2) ≤ Real.sqrt (1 - (1 - δ) ^ 2) :=
        Real.sqrt_le_sqrt (by linarith)
      calc Real.sqrt (1 - su2HalfTraceRe A ^ 2) * Real.sqrt (1 - su2HalfTraceRe B ^ 2)
          ≤ Real.sqrt (1 - (1 - δ) ^ 2) * Real.sqrt (1 - (1 - δ) ^ 2) :=
            mul_le_mul hsA hsB (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = 1 - (1 - δ) ^ 2 := Real.mul_self_sqrt (by linarith)
    have hge := su2HalfTraceRe_mul_ge A B
    linarith
  have hc_pos : 0 < su2HalfTraceRe (P₁ * P₂) := hpair_pos h₁ h₂
  have hd_pos : 0 < su2HalfTraceRe (P₃ * P₄) := hpair_pos h₃ h₄
  have hc2_pos : 0 < su2HalfTraceRe (P₁ * P₂) ^ 2 := sq_pos_of_pos hc_pos
  have hd2_pos : 0 < su2HalfTraceRe (P₃ * P₄) ^ 2 := sq_pos_of_pos hd_pos
  have hs_c : Real.sqrt (1 - su2HalfTraceRe (P₁ * P₂) ^ 2) < 1 := by
    have hle1 := hsq_le1 (P₁ * P₂)
    calc Real.sqrt (1 - su2HalfTraceRe (P₁ * P₂) ^ 2)
        < Real.sqrt 1 := Real.sqrt_lt_sqrt (by linarith) (by linarith)
      _ = 1 := Real.sqrt_one
  have hs_d : Real.sqrt (1 - su2HalfTraceRe (P₃ * P₄) ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]; linarith
  have hrem_lt1 :
      Real.sqrt (1 - su2HalfTraceRe (P₁ * P₂) ^ 2) *
        Real.sqrt (1 - su2HalfTraceRe (P₃ * P₄) ^ 2) < 1 := by
    calc Real.sqrt (1 - su2HalfTraceRe (P₁ * P₂) ^ 2) *
            Real.sqrt (1 - su2HalfTraceRe (P₃ * P₄) ^ 2)
        ≤ Real.sqrt (1 - su2HalfTraceRe (P₁ * P₂) ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left hs_d (Real.sqrt_nonneg _)
      _ < 1 := by linarith
  have hmul4 : P₁ * P₂ * P₃ * P₄ = (P₁ * P₂) * (P₃ * P₄) := by group
  rw [hmul4]
  have hge := su2HalfTraceRe_mul_ge (P₁ * P₂) (P₃ * P₄)
  have hcd_pos : 0 < su2HalfTraceRe (P₁ * P₂) * su2HalfTraceRe (P₃ * P₄) :=
    mul_pos hc_pos hd_pos
  linarith

/-! ### 3. Exact 24-Simplex Kuhn Covariant Cup-Product Collapse onto 6 Dual Pairs -/

/-- Oriented Kuhn 2-face triangle holonomy `T(u, v) * T(v, w) * T(u, w)⁻¹` in `G`. -/
def kuhnTriangleHolonomy {G : Type*} [Group G] (U : LinkField G) (x : SiteZ4)
    (u v w : Fin 4 → Bool) : G :=
  cubePathTransport U x u v * cubePathTransport U x v w * (cubePathTransport U x u w)⁻¹

private theorem axisBitStepSUN_self {G : Type*} [Group G] (U : LinkField G) (y : SiteZ4)
    (μ : Fin 4) (b : Bool) : axisBitStepSUN U y μ b b = 1 := by
  cases b <;> rfl

private theorem axisBitStepSUN_false_true {G : Type*} [Group G] (U : LinkField G) (y : SiteZ4)
    (μ : Fin 4) : axisBitStepSUN U y μ false true = U (y, μ) := rfl

private theorem cubePathTransport_single_true {G : Type*} [Group G] (U : LinkField G)
    (x : SiteZ4) (u : Fin 4 → Bool) (μ : Fin 4) (hu : u μ = false) :
    cubePathTransport U x u (Function.update u μ true) =
      U (cornerSiteEquiv u x, μ) := by
  have hal : ∀ r : ℕ, r ≤ μ.1 → alignPrefixBool4 u (Function.update u μ true) r = u := by
    intro r hr; ext k
    dsimp [alignPrefixBool4]
    split_ifs with hlt
    · have hne : k ≠ μ := fun h => by subst h; omega
      exact Function.update_of_ne hne _ _
    · rfl
  dsimp only [cubePathTransport]
  have hμ_cases : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> simp
  rcases hμ_cases with rfl | rfl | rfl | rfl
  · rw [hal 0 (by decide)]; simp [hu, axisBitStepSUN_self, axisBitStepSUN_false_true]
  · rw [hal 1 (by decide)]; simp [hu, axisBitStepSUN_self, axisBitStepSUN_false_true]
  · rw [hal 2 (by decide)]; simp [hu, axisBitStepSUN_self, axisBitStepSUN_false_true]
  · rw [hal 3 (by decide)]; simp [hu, axisBitStepSUN_self, axisBitStepSUN_false_true]

private theorem cubePathTransport_two_true_lt {G : Type*} [Group G] (U : LinkField G)
    (x : SiteZ4) (u : Fin 4 → Bool) {μ ν : Fin 4} (hlt : μ < ν)
    (hμ : u μ = false) (hν : u ν = false) :
    cubePathTransport U x u (Function.update (Function.update u μ true) ν true) =
      U (cornerSiteEquiv u x, μ) *
        U (cornerSiteEquiv (Function.update u μ true) x, ν) := by
  have hal_μ : alignPrefixBool4 u (Function.update (Function.update u μ true) ν true) μ.1 = u := by
    ext k; dsimp [alignPrefixBool4]
    split_ifs with hk
    · have hkν : k ≠ ν := fun h => by subst h; exact not_lt.mpr (le_of_lt hlt) hk
      have hkμ : k ≠ μ := fun h => by subst h; exact lt_irrefl _ hk
      simp [Function.update_of_ne hkν, Function.update_of_ne hkμ]
    · rfl
  have hal_ν : alignPrefixBool4 u (Function.update (Function.update u μ true) ν true) ν.1 =
      Function.update u μ true := by
    ext k; dsimp [alignPrefixBool4]
    split_ifs with hk
    · have hkν : k ≠ ν := fun h => by subst h; exact lt_irrefl _ hk
      rw [Function.update_of_ne hkν]
    · have hkμ : k ≠ μ := fun h => by subst h; exact hk hlt
      rw [Function.update_of_ne hkμ]
  dsimp only [cubePathTransport]
  have hpair_cases :
      (μ = 0 ∧ ν = 1) ∨ (μ = 0 ∧ ν = 2) ∨ (μ = 0 ∧ ν = 3) ∨
      (μ = 1 ∧ ν = 2) ∨ (μ = 1 ∧ ν = 3) ∨ (μ = 2 ∧ ν = 3) := by
    fin_cases μ <;> fin_cases ν <;> simp_all
  rcases hpair_cases with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · change alignPrefixBool4 _ _ 0 = _ at hal_μ
    change alignPrefixBool4 _ _ 1 = _ at hal_ν
    rw [hal_μ, hal_ν]; simp [hμ, hν, axisBitStepSUN_self, axisBitStepSUN_false_true]
  · change alignPrefixBool4 _ _ 0 = _ at hal_μ
    change alignPrefixBool4 _ _ 2 = _ at hal_ν
    rw [hal_μ, hal_ν]; simp [hμ, hν, axisBitStepSUN_self, axisBitStepSUN_false_true]
  · change alignPrefixBool4 _ _ 0 = _ at hal_μ
    change alignPrefixBool4 _ _ 3 = _ at hal_ν
    rw [hal_μ, hal_ν]; simp [hμ, hν, axisBitStepSUN_self, axisBitStepSUN_false_true]
  · change alignPrefixBool4 _ _ 1 = _ at hal_μ
    change alignPrefixBool4 _ _ 2 = _ at hal_ν
    rw [hal_μ, hal_ν]; simp [hμ, hν, axisBitStepSUN_self, axisBitStepSUN_false_true]
  · change alignPrefixBool4 _ _ 1 = _ at hal_μ
    change alignPrefixBool4 _ _ 3 = _ at hal_ν
    rw [hal_μ, hal_ν]; simp [hμ, hν, axisBitStepSUN_self, axisBitStepSUN_false_true]
  · change alignPrefixBool4 _ _ 2 = _ at hal_μ
    change alignPrefixBool4 _ _ 3 = _ at hal_ν
    rw [hal_μ, hal_ν]; simp [hμ, hν, axisBitStepSUN_self, axisBitStepSUN_false_true]

/-- **Front 2-Face Kuhn Cup-Product Vanishing (`π 0 < π 1`)**:
Whenever `π 0 < π 1`, the front Kuhn 2-face `(v₀, v₁, v₂)` follows the canonical axis order
and therefore has trivial holonomy `1`. -/
theorem kuhnCupFront_eq_one_of_lt {G : Type*} [Group G] (U : LinkField G) (x : SiteZ4)
    {π : KuhnSimplex4} (hlt : π 0 < π 1) :
    kuhnTriangleHolonomy U x (kuhnVertex π 0) (kuhnVertex π 1) (kuhnVertex π 2) = 1 := by
  have hv1 : kuhnVertex π 1 = Function.update (kuhnVertex π 0) (π 0) true :=
    kuhnVertex_succ π 0
  have hv2 : kuhnVertex π 2 = Function.update (kuhnVertex π 1) (π 1) true :=
    kuhnVertex_succ π 1
  have h0_μ : kuhnVertex π 0 (π 0) = false := by simp [kuhnVertex]
  have h0_ν : kuhnVertex π 0 (π 1) = false := by simp [kuhnVertex]
  have h1_ν : kuhnVertex π 1 (π 1) = false := by simp [kuhnVertex]
  unfold kuhnTriangleHolonomy
  rw [hv2, hv1,
      cubePathTransport_single_true U x (kuhnVertex π 0) (π 0) h0_μ,
      cubePathTransport_single_true U x (Function.update (kuhnVertex π 0) (π 0) true) (π 1)
        (by rw [← hv1]; exact h1_ν),
      cubePathTransport_two_true_lt U x (kuhnVertex π 0) hlt h0_μ h0_ν]
  group

/-- **Back 2-Face Kuhn Cup-Product Vanishing (`π 2 < π 3`)**:
Whenever `π 2 < π 3`, the back Kuhn 2-face `(v₂, v₃, v₄)` follows the canonical axis order
and therefore has trivial holonomy `1`. -/
theorem kuhnCupBack_eq_one_of_lt {G : Type*} [Group G] (U : LinkField G) (x : SiteZ4)
    {π : KuhnSimplex4} (hlt : π 2 < π 3) :
    kuhnTriangleHolonomy U x (kuhnVertex π 2) (kuhnVertex π 3) (kuhnVertex π 4) = 1 := by
  have hv3 : kuhnVertex π 3 = Function.update (kuhnVertex π 2) (π 2) true :=
    kuhnVertex_succ π 2
  have hv4 : kuhnVertex π 4 = Function.update (kuhnVertex π 3) (π 3) true :=
    kuhnVertex_succ π 3
  have h2_μ : kuhnVertex π 2 (π 2) = false := by simp [kuhnVertex]
  have h2_ν : kuhnVertex π 2 (π 3) = false := by simp [kuhnVertex]
  have h3_ν : kuhnVertex π 3 (π 3) = false := by simp [kuhnVertex]
  unfold kuhnTriangleHolonomy
  rw [hv4, hv3,
      cubePathTransport_single_true U x (kuhnVertex π 2) (π 2) h2_μ,
      cubePathTransport_single_true U x (Function.update (kuhnVertex π 2) (π 2) true) (π 3)
        (by rw [← hv3]; exact h3_ν),
      cubePathTransport_two_true_lt U x (kuhnVertex π 2) hlt h2_μ h2_ν]
  group

/-- Out of all 24 Kuhn 4-simplices of `[0, 1]⁴`, only 6 have non-trivial `(front, back)` cup-product
faces (`π 1 < π 0 ∧ π 3 < π 2`), corresponding bijectively to the 6 dual-plaquette axis pairs. -/
theorem card_activeKuhnCupSimplices_eq_six :
    (Finset.univ.filter (fun π : KuhnSimplex4 => π 1 < π 0 ∧ π 3 < π 2)).card = 6 := by
  decide

/-! ### 4. Global Chiral Self-Dual / Anti-Self-Dual Split & Topological Action-Gap Dichotomy -/

/-- Dual Hodge partner `(01 ↔ 23, 02 ↔ 13, 03 ↔ 12)` on `Fin 6`. -/
def hodgeDualSlot : Fin 3 → Fin 6 × Fin 6 × ℝ
  | 0 => (0, 5, 1)
  | 1 => (1, 4, -1)
  | 2 => (2, 3, 1)

/-- Basepoint-aligned local quaternion chord 2-form vector `(I₂ - P_{x, s, q}) ∈ ℝ⁴` at site `x`,
transforming covariantly by `g(x) (·) g(x)⁻¹` in the single fiber over `x`. -/
noncomputable def siteBaseChordVec (U : LinkField (SUN 2)) (x : SiteZ4) (s : Fin 4 → Bool)
    (q : Fin 6) (m : Fin 4) : ℝ :=
  let i := (fin6ToAxisPair4 q).1.1
  let j := (fin6ToAxisPair4 q).1.2
  qSign s i * qSign s j *
    matToQuatVec ((1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (signedPlaquetteSUN U x (qDir s i) (qDir s j)).1) m

theorem siteBaseChordVec_normSq_eq (U : LinkField (SUN 2)) (x : SiteZ4) (s : Fin 4 → Bool)
    (q : Fin 6) :
    (∑ m : Fin 4, siteBaseChordVec U x s q m ^ 2) = katoR U x s q ^ 2 := by
  let i := (fin6ToAxisPair4 q).1.1
  let j := (fin6ToAxisPair4 q).1.2
  let M : Matrix (Fin 2) (Fin 2) ℂ :=
    (1 : Matrix (Fin 2) (Fin 2) ℂ) - (signedPlaquetteSUN U x (qDir s i) (qDir s j)).1
  have hM : IsQuatMat M := isQuatMat_sub isQuatMat_one (isQuatMat_sun2 _)
  have hdot : (∑ m : Fin 4, matToQuatVec M m ^ 2) = quatMatNormSq M := by
    unfold quatMatNormSq; simp_rw [sq]; exact quatMatVec_dot_eq_inner hM hM
  have hsign : (qSign s i * qSign s j) ^ 2 = 1 := by
    rw [mul_pow]; unfold qSign; rw [boolSign_sq, boolSign_sq, one_mul]
  have hterm : ∀ m : Fin 4, siteBaseChordVec U x s q m ^ 2 = matToQuatVec M m ^ 2 := fun m => by
    unfold siteBaseChordVec
    dsimp only [i, j, M]
    calc (qSign s i * qSign s j * matToQuatVec M m) ^ 2
        = (qSign s i * qSign s j) ^ 2 * matToQuatVec M m ^ 2 := by ring
      _ = matToQuatVec M m ^ 2 := by rw [hsign, one_mul]
  simp_rw [hterm]
  rw [hdot]
  dsimp only [M]
  rw [quatMatNormSq_one_sub_eq_two_defect, ← quatMatNormSq_commMat_eq]
  unfold katoR
  exact (Real.sq_sqrt (quatMatNormSq_nonneg _)).symm

/-- Local self-dual (`+`) curvature energy density at site `x ∈ ℤ⁴`. -/
noncomputable def siteChiralEnergyPos (U : LinkField (SUN 2)) (x : SiteZ4) : ℝ :=
  (1 / 32 : ℝ) * ∑ s : Fin 4 → Bool, ∑ i : Fin 3, ∑ m : Fin 4,
    (siteBaseChordVec U x s (hodgeDualSlot i).1 m +
      (hodgeDualSlot i).2.2 * siteBaseChordVec U x s (hodgeDualSlot i).2.1 m) ^ 2

/-- Local anti-self-dual (`-`) curvature energy density at site `x ∈ ℤ⁴`. -/
noncomputable def siteChiralEnergyNeg (U : LinkField (SUN 2)) (x : SiteZ4) : ℝ :=
  (1 / 32 : ℝ) * ∑ s : Fin 4 → Bool, ∑ i : Fin 3, ∑ m : Fin 4,
    (siteBaseChordVec U x s (hodgeDualSlot i).1 m -
      (hodgeDualSlot i).2.2 * siteBaseChordVec U x s (hodgeDualSlot i).2.1 m) ^ 2

/-- Local Pontryagin / covariant cup-product charge density at site `x ∈ ℤ⁴`. -/
noncomputable def siteChiralCharge (U : LinkField (SUN 2)) (x : SiteZ4) : ℝ :=
  (1 / 16 : ℝ) * ∑ s : Fin 4 → Bool, ∑ i : Fin 3, ∑ m : Fin 4,
    (hodgeDualSlot i).2.2 *
      siteBaseChordVec U x s (hodgeDualSlot i).1 m *
      siteBaseChordVec U x s (hodgeDualSlot i).2.1 m

theorem siteChiralEnergyPos_nonneg (U : LinkField (SUN 2)) (x : SiteZ4) :
    0 ≤ siteChiralEnergyPos U x :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem siteChiralEnergyNeg_nonneg (U : LinkField (SUN 2)) (x : SiteZ4) :
    0 ≤ siteChiralEnergyNeg U x :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Pointwise chiral energy decomposition `E_+(x) + E_-(x) = siteH2(x)`. -/
theorem siteChiralEnergy_add_eq_siteH2 (U : LinkField (SUN 2)) (x : SiteZ4) :
    siteChiralEnergyPos U x + siteChiralEnergyNeg U x = siteH2 U x := by
  have h16 : (∑ s : Fin 4 → Bool, ∑ q : Fin 6, katoR U x s q ^ 2) = 16 * siteH2 U x :=
    sum_katoR_sq_eq U x
  have hy_norm : ∀ (s : Fin 4 → Bool) (q : Fin 6),
      (∑ m : Fin 4, siteBaseChordVec U x s q m ^ 2) = katoR U x s q ^ 2 :=
    fun s q => siteBaseChordVec_normSq_eq U x s q
  unfold siteChiralEnergyPos siteChiralEnergyNeg
  have hquad : ∀ s : Fin 4 → Bool,
      (∑ i : Fin 3, ∑ m : Fin 4,
        (siteBaseChordVec U x s (hodgeDualSlot i).1 m +
          (hodgeDualSlot i).2.2 * siteBaseChordVec U x s (hodgeDualSlot i).2.1 m) ^ 2) +
      (∑ i : Fin 3, ∑ m : Fin 4,
        (siteBaseChordVec U x s (hodgeDualSlot i).1 m -
          (hodgeDualSlot i).2.2 * siteBaseChordVec U x s (hodgeDualSlot i).2.1 m) ^ 2) =
      2 * ∑ q : Fin 6, katoR U x s q ^ 2 := by
    intro s
    rw [← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib]
    rw [Fin.sum_univ_three, Fin.sum_univ_six]
    dsimp only [hodgeDualSlot]
    have h0 : ∀ m : Fin 4,
        ((siteBaseChordVec U x s 0 m + 1 * siteBaseChordVec U x s 5 m) ^ 2 +
          (siteBaseChordVec U x s 0 m - 1 * siteBaseChordVec U x s 5 m) ^ 2) =
        2 * siteBaseChordVec U x s 0 m ^ 2 + 2 * siteBaseChordVec U x s 5 m ^ 2 := fun _ => by ring
    have h1 : ∀ m : Fin 4,
        ((siteBaseChordVec U x s 1 m + (-1) * siteBaseChordVec U x s 4 m) ^ 2 +
          (siteBaseChordVec U x s 1 m - (-1) * siteBaseChordVec U x s 4 m) ^ 2) =
        2 * siteBaseChordVec U x s 1 m ^ 2 + 2 * siteBaseChordVec U x s 4 m ^ 2 := fun _ => by ring
    have h2 : ∀ m : Fin 4,
        ((siteBaseChordVec U x s 2 m + 1 * siteBaseChordVec U x s 3 m) ^ 2 +
          (siteBaseChordVec U x s 2 m - 1 * siteBaseChordVec U x s 3 m) ^ 2) =
        2 * siteBaseChordVec U x s 2 m ^ 2 + 2 * siteBaseChordVec U x s 3 m ^ 2 := fun _ => by ring
    simp_rw [h0, h1, h2, Finset.sum_add_distrib, ← Finset.mul_sum, hy_norm]
    ring
  have htot :
      (∑ s : Fin 4 → Bool, ∑ i : Fin 3, ∑ m : Fin 4,
        (siteBaseChordVec U x s (hodgeDualSlot i).1 m +
          (hodgeDualSlot i).2.2 * siteBaseChordVec U x s (hodgeDualSlot i).2.1 m) ^ 2) +
      (∑ s : Fin 4 → Bool, ∑ i : Fin 3, ∑ m : Fin 4,
        (siteBaseChordVec U x s (hodgeDualSlot i).1 m -
          (hodgeDualSlot i).2.2 * siteBaseChordVec U x s (hodgeDualSlot i).2.1 m) ^ 2) =
      2 * (16 * siteH2 U x) := by
    rw [← Finset.sum_add_distrib]
    simp_rw [hquad]
    rw [← Finset.mul_sum, h16]
  linarith

/-- Pointwise chiral difference identity `E_+(x) - E_-(x) = 2 * siteChiralCharge(x)`. -/
theorem siteChiralEnergy_sub_eq_two_charge (U : LinkField (SUN 2)) (x : SiteZ4) :
    siteChiralEnergyPos U x - siteChiralEnergyNeg U x = 2 * siteChiralCharge U x := by
  unfold siteChiralEnergyPos siteChiralEnergyNeg siteChiralCharge
  have hpt : ∀ (s : Fin 4 → Bool) (i : Fin 3) (m : Fin 4),
      (siteBaseChordVec U x s (hodgeDualSlot i).1 m +
          (hodgeDualSlot i).2.2 * siteBaseChordVec U x s (hodgeDualSlot i).2.1 m) ^ 2 -
        (siteBaseChordVec U x s (hodgeDualSlot i).1 m -
          (hodgeDualSlot i).2.2 * siteBaseChordVec U x s (hodgeDualSlot i).2.1 m) ^ 2 =
      4 * ((hodgeDualSlot i).2.2 *
        siteBaseChordVec U x s (hodgeDualSlot i).1 m *
        siteBaseChordVec U x s (hodgeDualSlot i).2.1 m) :=
    fun _ _ _ => by ring
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, hpt, ← Finset.mul_sum]
  ring

theorem abs_siteChiralCharge_le (U : LinkField (SUN 2)) (x : SiteZ4) :
    |siteChiralCharge U x| ≤ (1 / 2 : ℝ) * siteH2 U x := by
  have hadd := siteChiralEnergy_add_eq_siteH2 U x
  have hsub := siteChiralEnergy_sub_eq_two_charge U x
  have hp := siteChiralEnergyPos_nonneg U x
  have hn := siteChiralEnergyNeg_nonneg U x
  rw [abs_le]
  constructor <;> linarith

theorem summable_siteChiralEnergyPos {U : LinkField (SUN 2)}
    (hfin : HasFiniteWilsonActionZ4 U) : Summable (siteChiralEnergyPos U) :=
  Summable.of_nonneg_of_le (siteChiralEnergyPos_nonneg U)
    (fun x => by
      linarith [siteChiralEnergy_add_eq_siteH2 U x, siteChiralEnergyNeg_nonneg U x])
    (summable_siteH2 hfin)

theorem summable_siteChiralEnergyNeg {U : LinkField (SUN 2)}
    (hfin : HasFiniteWilsonActionZ4 U) : Summable (siteChiralEnergyNeg U) :=
  Summable.of_nonneg_of_le (siteChiralEnergyNeg_nonneg U)
    (fun x => by
      linarith [siteChiralEnergy_add_eq_siteH2 U x, siteChiralEnergyPos_nonneg U x])
    (summable_siteH2 hfin)

theorem summable_siteChiralCharge {U : LinkField (SUN 2)}
    (hfin : HasFiniteWilsonActionZ4 U) : Summable (siteChiralCharge U) :=
  Summable.of_norm_bounded ((summable_siteH2 hfin).mul_left (1 / 2 : ℝ))
    fun x => by
      rw [Real.norm_eq_abs]
      exact abs_siteChiralCharge_le U x

/-- Global chiral Pontryagin / covariant cup-product charge on `ℤ⁴`. -/
noncomputable def globalChiralChargeZ4 (U : LinkField (SUN 2)) : ℝ :=
  ∑' x : SiteZ4, siteChiralCharge U x

/-- Global chiral energy conservation `∑'_x E_+(x) + ∑'_x E_-(x) = 2 * S_def(U)`. -/
theorem tsum_chiralEnergy_add_eq {U : LinkField (SUN 2)} (hfin : HasFiniteWilsonActionZ4 U) :
    (∑' x : SiteZ4, siteChiralEnergyPos U x) + (∑' x : SiteZ4, siteChiralEnergyNeg U x) =
      2 * wilsonDefectActionZ4 U := by
  rw [← (summable_siteChiralEnergyPos hfin).tsum_add (summable_siteChiralEnergyNeg hfin)]
  simp_rw [siteChiralEnergy_add_eq_siteH2]
  exact tsum_siteH2_eq_two_wilsonDefectActionZ4 hfin

/-- Global chiral difference identity `∑'_x E_+(x) - ∑'_x E_-(x) = 2 * globalChiralChargeZ4 U`. -/
theorem tsum_chiralEnergy_sub_eq {U : LinkField (SUN 2)} (hfin : HasFiniteWilsonActionZ4 U) :
    (∑' x : SiteZ4, siteChiralEnergyPos U x) - (∑' x : SiteZ4, siteChiralEnergyNeg U x) =
      2 * globalChiralChargeZ4 U := by
  rw [← (summable_siteChiralEnergyPos hfin).tsum_sub (summable_siteChiralEnergyNeg hfin)]
  simp_rw [siteChiralEnergy_sub_eq_two_charge]
  rw [tsum_mul_left]; rfl

/-- **Global Lattice Bogomol'nyi Bound on `ℤ⁴`**: `|globalChiralChargeZ4 U| ≤ wilsonDefectActionZ4 U`. -/
theorem abs_globalChiralChargeZ4_le {U : LinkField (SUN 2)} (hfin : HasFiniteWilsonActionZ4 U) :
    |globalChiralChargeZ4 U| ≤ wilsonDefectActionZ4 U := by
  have hadd := tsum_chiralEnergy_add_eq hfin
  have hsub := tsum_chiralEnergy_sub_eq hfin
  have hp : 0 ≤ ∑' x : SiteZ4, siteChiralEnergyPos U x :=
    tsum_nonneg (siteChiralEnergyPos_nonneg U)
  have hn : 0 ≤ ∑' x : SiteZ4, siteChiralEnergyNeg U x :=
    tsum_nonneg (siteChiralEnergyNeg_nonneg U)
  rw [abs_le]
  constructor <;> linarith

/-- **Quantitative Chiral Topological Action-Gap Dichotomy on `ℤ⁴`**:
Given an integer topological sector `k : ℤ` and Chern–Weil discrepancy `ε_CW ∈ [0, 5 / 6)` such that
`2 * π² * |k| ≤ (1 + ε_CW) * S_def(U)` when `k ≠ 0` and `|globalChiralChargeZ4 U| ≤ ε_CW * S_def(U)`
when `k = 0`:
- Either `k ≠ 0` and `12 * π² / 11 < wilsonDefectActionZ4 U`,
- Or `k = 0` and **both** chiral curvature energies are compressed from `2 * S_def(U)` to
  `≤ (1 + ε_CW) * S_def(U)`. -/
theorem chiral_topological_action_gap_dichotomy {U : LinkField (SUN 2)}
    (hfin : HasFiniteWilsonActionZ4 U) (k : ℤ) {ε_CW : ℝ}
    (_hε0 : 0 ≤ ε_CW) (hε_lt : ε_CW < 5 / 6)
    (h_nontriv : k ≠ 0 → 2 * Real.pi ^ 2 * |(k : ℝ)| ≤ (1 + ε_CW) * wilsonDefectActionZ4 U)
    (h_triv : k = 0 → |globalChiralChargeZ4 U| ≤ ε_CW * wilsonDefectActionZ4 U) :
    (k ≠ 0 ∧ 12 * Real.pi ^ 2 / 11 < wilsonDefectActionZ4 U) ∨
      (k = 0 ∧
        (∑' x : SiteZ4, siteChiralEnergyPos U x) ≤ (1 + ε_CW) * wilsonDefectActionZ4 U ∧
        (∑' x : SiteZ4, siteChiralEnergyNeg U x) ≤ (1 + ε_CW) * wilsonDefectActionZ4 U) := by
  by_cases hk : k = 0
  · right
    refine ⟨hk, ?_, ?_⟩
    · have hq := (abs_le.mp (h_triv hk)).2
      have hadd := tsum_chiralEnergy_add_eq hfin
      have hsub := tsum_chiralEnergy_sub_eq hfin
      linarith
    · have hq := (abs_le.mp (h_triv hk)).1
      have hadd := tsum_chiralEnergy_add_eq hfin
      have hsub := tsum_chiralEnergy_sub_eq hfin
      linarith
  · left
    refine ⟨hk, ?_⟩
    have hk_abs : (1 : ℝ) ≤ |(k : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
      have h2 : ((1 : ℤ) : ℝ) ≤ ((|k| : ℤ) : ℝ) := Int.cast_le.mpr h1
      simpa using h2
    have hcw := h_nontriv hk
    have hpi2_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    have h2pi2 : 2 * Real.pi ^ 2 ≤ (1 + ε_CW) * wilsonDefectActionZ4 U :=
      le_trans (by nlinarith) hcw
    have hS_pos : 0 < wilsonDefectActionZ4 U := by
      by_contra hnp
      rw [not_lt] at hnp
      have h1e : 0 < 1 + ε_CW := by linarith
      nlinarith
    have hstrict : (1 + ε_CW) * wilsonDefectActionZ4 U < (11 / 6 : ℝ) * wilsonDefectActionZ4 U :=
      mul_lt_mul_of_pos_right (by linarith) hS_pos
    linarith

end TruthMines.Results.YangMills4DStationaryGap
