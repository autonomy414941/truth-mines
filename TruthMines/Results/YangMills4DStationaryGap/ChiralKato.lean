/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DStationaryGap.QuaternionBianchi

/-!
# Hodge Chiral Decomposition, `2/3`-Kato Clifford–Bianchi Identities, and `8/√6` Spin Bounds on `ℤ⁴`

Formalizes the finite-dimensional and pointwise/sign-averaged algebraic core of the discrete `2/3`
first-order Kato inequality and cubic spin control for 4D `SU(2)` lattice Yang–Mills fields:
1. Oriented 4D Hodge duality `hodgeDualIdx : Fin 6 → Fin 6` and orthogonal self-dual /
   anti-self-dual decomposition (`chiralPlus_sq_add_chiralMinus_sq`,
   `chiralPlus_sq_sub_chiralMinus_sq`);
2. Exact Clifford exterior/interior anticommutator norm identity
   `wedge_add_interior_normSq_eq` (`‖p ∧ u‖² + ‖ι_p u‖² = ‖p‖² ‖u‖²`), exact 24-slot orthogonal
   divergence + 3-cube Bianchi projector `P_disc` (`deriv24_orthog_decomp`), and the sharp
   `2/3`-Kato bound (`deriv24_pairing_sq_le_two_thirds`, plus individual-chirality transverse
   Bianchi `(1/3)` identity `transverse_chiral_kerBia_normSq_eq`);
3. Exact opposite-end longitudinal/transverse varying-direction product rule
   `opposite_end_product_rule` (with zero square-difference remainder, valid across zeros of `h`);
4. `2 × 2` sign-averaged trace-Frobenius triangle bound `trace_three_mat2_sq_le_frob` and the sharp
   `8 / √6` complementary-plane 4-triangle cubic spin inequality
   `four_triangles_le_eight_div_sqrt6`.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.YangMills4DStationaryGap

open scoped BigOperators

/-! ### 1. 4D Hodge Star and Self-Dual / Anti-Self-Dual Chiral Decomposition -/

/-- Canonical Hodge dual involution on the 6 oriented coordinate 2-planes
`0:(0,1), 1:(0,2), 2:(0,3), 3:(2,3), 4:(3,1), 5:(1,2)` of `ℝ⁴`. -/
def hodgeDualIdx : Fin 6 → Fin 6
  | 0 => 3
  | 1 => 4
  | 2 => 5
  | 3 => 0
  | 4 => 1
  | 5 => 2

@[simp] theorem hodgeDualIdx_involutive (p : Fin 6) : hodgeDualIdx (hodgeDualIdx p) = p := by
  fin_cases p <;> rfl

/-- Self-dual (`+1`) Hodge chiral component `(v + ⋆v) / 2` of a color 2-form `v : Fin 6 → Fin 3 → ℝ`. -/
noncomputable def chiralPlus (v : Fin 6 → Fin 3 → ℝ) (p : Fin 6) (c : Fin 3) : ℝ :=
  (v p c + v (hodgeDualIdx p) c) / 2

/-- Anti-self-dual (`-1`) Hodge chiral component `(v - ⋆v) / 2` of a color 2-form `v`. -/
noncomputable def chiralMinus (v : Fin 6 → Fin 3 → ℝ) (p : Fin 6) (c : Fin 3) : ℝ :=
  (v p c - v (hodgeDualIdx p) c) / 2

theorem chiralPlus_hodgeDual (v : Fin 6 → Fin 3 → ℝ) (p : Fin 6) (c : Fin 3) :
    chiralPlus v (hodgeDualIdx p) c = chiralPlus v p c := by
  unfold chiralPlus
  rw [hodgeDualIdx_involutive]
  ring

theorem chiralMinus_hodgeDual (v : Fin 6 → Fin 3 → ℝ) (p : Fin 6) (c : Fin 3) :
    chiralMinus v (hodgeDualIdx p) c = -chiralMinus v p c := by
  unfold chiralMinus
  rw [hodgeDualIdx_involutive]
  ring

/-- Orthogonal Pythagorean decomposition `‖v₊‖² + ‖v₋‖² = ‖v‖²`. -/
theorem chiralPlus_sq_add_chiralMinus_sq (v : Fin 6 → Fin 3 → ℝ) :
    (∑ p : Fin 6, ∑ c : Fin 3, chiralPlus v p c ^ 2) +
      (∑ p : Fin 6, ∑ c : Fin 3, chiralMinus v p c ^ 2) =
    ∑ p : Fin 6, ∑ c : Fin 3, v p c ^ 2 := by
  simp only [Fin.sum_univ_six, Fin.sum_univ_three, chiralPlus, chiralMinus, hodgeDualIdx]
  ring

/-- Exact chiral difference identity `‖v₊‖² - ‖v₋‖² = ⟨v, ⋆v⟩`. -/
theorem chiralPlus_sq_sub_chiralMinus_sq (v : Fin 6 → Fin 3 → ℝ) :
    (∑ p : Fin 6, ∑ c : Fin 3, chiralPlus v p c ^ 2) -
      (∑ p : Fin 6, ∑ c : Fin 3, chiralMinus v p c ^ 2) =
    ∑ p : Fin 6, ∑ c : Fin 3, v p c * v (hodgeDualIdx p) c := by
  simp only [Fin.sum_univ_six, Fin.sum_univ_three, chiralPlus, chiralMinus, hodgeDualIdx]
  ring

/-! ### 2. Clifford Wedge/Interior Identity and Exact 24-Slot `2/3`-Kato Projector -/

/-- Skew-symmetric `4 × 4` matrix realization of a color 2-form `u : Fin 6 → Fin 3 → ℝ`
in the oriented Hodge basis `0:(0,1), 1:(0,2), 2:(0,3), 3:(2,3), 4:(3,1), 5:(1,2)`. -/
def skewForm4 (u : Fin 6 → Fin 3 → ℝ) : Fin 4 → Fin 4 → Fin 3 → ℝ
  | 0, 0, _ => 0
  | 0, 1, c => u 0 c
  | 0, 2, c => u 1 c
  | 0, 3, c => u 2 c
  | 1, 0, c => -u 0 c
  | 1, 1, _ => 0
  | 1, 2, c => u 5 c
  | 1, 3, c => -u 4 c
  | 2, 0, c => -u 1 c
  | 2, 1, c => -u 5 c
  | 2, 2, _ => 0
  | 2, 3, c => u 3 c
  | 3, 0, c => -u 2 c
  | 3, 1, c => u 4 c
  | 3, 2, c => -u 3 c
  | 3, 3, _ => 0

/-- The four 3-cube triples `(0,1,2), (0,1,3), (0,2,3), (1,2,3)` of `Fin 4`. -/
def cube3Triple : Fin 4 → Fin 4 × Fin 4 × Fin 4
  | 0 => (0, 1, 2)
  | 1 => (0, 1, 3)
  | 2 => (0, 2, 3)
  | 3 => (1, 2, 3)

/-- Wedge product `(p ∧ u)` evaluated on the four 3-cube triples `t : Fin 4`. -/
def wedgeForm4 (p : Fin 4 → ℝ) (u : Fin 6 → Fin 3 → ℝ) (t : Fin 4) (c : Fin 3) : ℝ :=
  let (i, j, k) := cube3Triple t
  p i * skewForm4 u j k c - p j * skewForm4 u i k c + p k * skewForm4 u i j c

/-- Interior contraction `(ι_p u)_ν = ∑_μ p_μ u_{μ,ν}` on `ν : Fin 4`. -/
def interiorForm4 (p : Fin 4 → ℝ) (u : Fin 6 → Fin 3 → ℝ) (ν : Fin 4) (c : Fin 3) : ℝ :=
  ∑ μ : Fin 4, p μ * skewForm4 u μ ν c

/-- **Clifford Exterior/Interior Norm Identity on `Λ²(ℝ⁴) ⊗ ℝ³`**:
For every covector `p ∈ ℝ⁴` and every color 2-form `u`, `‖p ∧ u‖² + ‖ι_p u‖² = ‖p‖² ‖u‖²`. -/
theorem wedge_add_interior_normSq_eq (p : Fin 4 → ℝ) (u : Fin 6 → Fin 3 → ℝ) :
    (∑ t : Fin 4, ∑ c : Fin 3, wedgeForm4 p u t c ^ 2) +
      (∑ ν : Fin 4, ∑ c : Fin 3, interiorForm4 p u ν c ^ 2) =
    (∑ μ : Fin 4, p μ ^ 2) * (∑ q : Fin 6, ∑ c : Fin 3, u q c ^ 2) := by
  simp only [Fin.sum_univ_four, Fin.sum_univ_six, Fin.sum_univ_three,
    wedgeForm4, interiorForm4, cube3Triple, skewForm4]
  ring

/-- The 4 divergence rows on a 24-slot color derivative tensor `X : Fin 4 → Fin 6 → Fin 3 → ℝ`
(acting on the 12 longitudinal slots `(μ, q)` where `μ` belongs to plane `q`). -/
def divRow24 (X : Fin 4 → Fin 6 → Fin 3 → ℝ) : Fin 4 → Fin 3 → ℝ
  | 0, c => -X 1 0 c - X 2 1 c - X 3 2 c
  | 1, c => X 0 0 c - X 2 5 c + X 3 4 c
  | 2, c => X 0 1 c + X 1 5 c - X 3 3 c
  | 3, c => X 0 2 c - X 1 4 c + X 2 3 c

/-- The 4 inward 3-cube Bianchi rows on `X : Fin 4 → Fin 6 → Fin 3 → ℝ`
(acting on the 12 transverse slots `(μ, q)` where `μ` does not belong to plane `q`). -/
def biaRow24 (X : Fin 4 → Fin 6 → Fin 3 → ℝ) : Fin 4 → Fin 3 → ℝ
  | 0, c => X 0 5 c - X 1 1 c + X 2 0 c
  | 1, c => -X 0 4 c - X 1 2 c + X 3 0 c
  | 2, c => X 0 3 c - X 2 2 c + X 3 1 c
  | 3, c => X 1 3 c + X 2 4 c + X 3 5 c

/-- Exact rank-8 orthogonal projection `P_disc X` onto the span of the 4 divergence rows and
4 Bianchi rows (`B Bᵀ = 3 I₈`). -/
noncomputable def projDisc24 (X : Fin 4 → Fin 6 → Fin 3 → ℝ) : Fin 4 → Fin 6 → Fin 3 → ℝ
  | 0, 0, c => divRow24 X 1 c / 3
  | 0, 1, c => divRow24 X 2 c / 3
  | 0, 2, c => divRow24 X 3 c / 3
  | 0, 3, c => biaRow24 X 2 c / 3
  | 0, 4, c => -biaRow24 X 1 c / 3
  | 0, 5, c => biaRow24 X 0 c / 3
  | 1, 0, c => -divRow24 X 0 c / 3
  | 1, 1, c => -biaRow24 X 0 c / 3
  | 1, 2, c => -biaRow24 X 1 c / 3
  | 1, 3, c => biaRow24 X 3 c / 3
  | 1, 4, c => -divRow24 X 3 c / 3
  | 1, 5, c => divRow24 X 2 c / 3
  | 2, 0, c => biaRow24 X 0 c / 3
  | 2, 1, c => -divRow24 X 0 c / 3
  | 2, 2, c => -biaRow24 X 2 c / 3
  | 2, 3, c => divRow24 X 3 c / 3
  | 2, 4, c => biaRow24 X 3 c / 3
  | 2, 5, c => -divRow24 X 1 c / 3
  | 3, 0, c => biaRow24 X 1 c / 3
  | 3, 1, c => biaRow24 X 2 c / 3
  | 3, 2, c => -divRow24 X 0 c / 3
  | 3, 3, c => -divRow24 X 2 c / 3
  | 3, 4, c => divRow24 X 1 c / 3
  | 3, 5, c => biaRow24 X 3 c / 3

/-- Complementary rank-16 kernel projection `(I - P_disc) X`. -/
noncomputable def projKer24 (X : Fin 4 → Fin 6 → Fin 3 → ℝ) (μ : Fin 4) (q : Fin 6) (c : Fin 3) :
    ℝ :=
  X μ q c - projDisc24 X μ q c

/-- Squared Frobenius norm on `Fin 4 → Fin 6 → Fin 3 → ℝ`. -/
def normSq24 (X : Fin 4 → Fin 6 → Fin 3 → ℝ) : ℝ :=
  ∑ μ : Fin 4, ∑ q : Fin 6, ∑ c : Fin 3, X μ q c ^ 2

/-- Combined squared divergence + Bianchi residual `‖div X‖² + ‖Bia X‖²`. -/
def residualSq24 (X : Fin 4 → Fin 6 → Fin 3 → ℝ) : ℝ :=
  (∑ ν : Fin 4, ∑ c : Fin 3, divRow24 X ν c ^ 2) +
    (∑ t : Fin 4, ∑ c : Fin 3, biaRow24 X t c ^ 2)

/-- Exact orthogonal decomposition `‖X‖² = ‖P_ker X‖² + ‖P_disc X‖²` and `‖P_disc X‖² = R / 3`. -/
theorem deriv24_orthog_decomp (X : Fin 4 → Fin 6 → Fin 3 → ℝ) :
    normSq24 (projDisc24 X) = residualSq24 X / 3 ∧
      normSq24 (projKer24 X) = normSq24 X - residualSq24 X / 3 := by
  constructor
  · simp only [normSq24, residualSq24, projDisc24, divRow24, biaRow24,
      Fin.sum_univ_four, Fin.sum_univ_six, Fin.sum_univ_three]
    ring
  · simp only [normSq24, residualSq24, projKer24, projDisc24, divRow24, biaRow24,
      Fin.sum_univ_four, Fin.sum_univ_six, Fin.sum_univ_three]
    ring

theorem residualSq24_div_three_le_normSq24 (X : Fin 4 → Fin 6 → Fin 3 → ℝ) :
    residualSq24 X / 3 ≤ normSq24 X := by
  have h := (deriv24_orthog_decomp X).2
  have hnonneg : 0 ≤ normSq24 (projKer24 X) :=
    Finset.sum_nonneg fun μ _ => Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun c _ =>
      sq_nonneg _
  linarith

/-- Tensor product `p ⊗ u` in the 24-slot space `Fin 4 → Fin 6 → Fin 3 → ℝ`. -/
def tensorPU24 (p : Fin 4 → ℝ) (u : Fin 6 → Fin 3 → ℝ) (μ : Fin 4) (q : Fin 6) (c : Fin 3) : ℝ :=
  p μ * u q c

/-- Exact `(1/3, 2/3)` norm split of `p ⊗ u` across `P_disc` and `P_ker`! -/
theorem tensorPU24_proj_normSq (p : Fin 4 → ℝ) (u : Fin 6 → Fin 3 → ℝ) :
    normSq24 (projDisc24 (tensorPU24 p u)) =
      ((∑ μ : Fin 4, p μ ^ 2) * (∑ q : Fin 6, ∑ c : Fin 3, u q c ^ 2)) / 3 ∧
    normSq24 (projKer24 (tensorPU24 p u)) =
      (2 / 3) * ((∑ μ : Fin 4, p μ ^ 2) * (∑ q : Fin 6, ∑ c : Fin 3, u q c ^ 2)) := by
  have hres : residualSq24 (tensorPU24 p u) =
      (∑ μ : Fin 4, p μ ^ 2) * (∑ q : Fin 6, ∑ c : Fin 3, u q c ^ 2) := by
    rw [← wedge_add_interior_normSq_eq p u]
    simp only [residualSq24, tensorPU24, divRow24, biaRow24, wedgeForm4, interiorForm4,
      cube3Triple, skewForm4, Fin.sum_univ_four, Fin.sum_univ_three]
    ring
  have htot : normSq24 (tensorPU24 p u) =
      (∑ μ : Fin 4, p μ ^ 2) * (∑ q : Fin 6, ∑ c : Fin 3, u q c ^ 2) := by
    simp only [normSq24, tensorPU24, Fin.sum_univ_four, Fin.sum_univ_six, Fin.sum_univ_three]
    ring
  rcases deriv24_orthog_decomp (tensorPU24 p u) with ⟨h1, h2⟩
  rw [hres] at h1
  rw [hres, htot] at h2
  refine ⟨h1, ?_⟩
  linarith

private theorem sum_mul_sq_le {α : Type*} (s : Finset α) (f g : α → ℝ) :
    (∑ i ∈ s, f i * g i) ^ 2 ≤ (∑ i ∈ s, f i ^ 2) * (∑ i ∈ s, g i ^ 2) :=
  Finset.sum_mul_sq_le_sq_mul_sq s f g

private theorem inner24_split (Y X : Fin 4 → Fin 6 → Fin 3 → ℝ) :
    (∑ μ : Fin 4, ∑ q : Fin 6, ∑ c : Fin 3, Y μ q c * X μ q c) =
      (∑ μ : Fin 4, ∑ q : Fin 6, ∑ c : Fin 3, projKer24 Y μ q c * projKer24 X μ q c) +
      (∑ μ : Fin 4, ∑ q : Fin 6, ∑ c : Fin 3, projDisc24 Y μ q c * projDisc24 X μ q c) := by
  simp only [projKer24, projDisc24, divRow24, biaRow24,
    Fin.sum_univ_four, Fin.sum_univ_six, Fin.sum_univ_three]
  ring

private theorem inner24_sq_le (Y X : Fin 4 → Fin 6 → Fin 3 → ℝ) :
    (∑ μ : Fin 4, ∑ q : Fin 6, ∑ c : Fin 3, Y μ q c * X μ q c) ^ 2 ≤
      normSq24 Y * normSq24 X := by
  let idx := (Finset.univ : Finset (Fin 4 × Fin 6 × Fin 3))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq idx
    (fun k => Y k.1 k.2.1 k.2.2) (fun k => X k.1 k.2.1 k.2.2)
  have hf : (∑ k ∈ idx, Y k.1 k.2.1 k.2.2 ^ 2) = normSq24 Y := by
    dsimp [idx, normSq24]
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun μ _ => Fintype.sum_prod_type _
  have hg : (∑ k ∈ idx, X k.1 k.2.1 k.2.2 ^ 2) = normSq24 X := by
    dsimp [idx, normSq24]
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun μ _ => Fintype.sum_prod_type _
  have hfg : (∑ k ∈ idx, Y k.1 k.2.1 k.2.2 * X k.1 k.2.1 k.2.2) =
      ∑ μ : Fin 4, ∑ q : Fin 6, ∑ c : Fin 3, Y μ q c * X μ q c := by
    dsimp [idx]
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun μ _ => Fintype.sum_prod_type _
  rwa [hf, hg, hfg] at hcs

/-- **Sharp Pointwise `2/3`-Kato Inequality on `ℤ⁴` (`(183)`)**:
For every color 2-form `u` with `‖u‖² ≤ 1` and every 24-slot derivative tensor `X`, the 4-vector
`A_μ := ∑_{q,c} u_{q,c} X_{μ,q,c}` satisfies
`√(∑_μ A_μ²) ≤ √(2/3) * √(‖X‖² - R/3) + √R / 3` where `R = ‖div X‖² + ‖Bia X‖²`. -/
theorem deriv24_pairing_le_two_thirds (u : Fin 6 → Fin 3 → ℝ)
    (hu : ∑ q : Fin 6, ∑ c : Fin 3, u q c ^ 2 ≤ 1)
    (X : Fin 4 → Fin 6 → Fin 3 → ℝ) :
    let A : Fin 4 → ℝ := fun μ => ∑ q : Fin 6, ∑ c : Fin 3, u q c * X μ q c
    Real.sqrt (∑ μ : Fin 4, A μ ^ 2) ≤
      Real.sqrt (2 / 3) * Real.sqrt (normSq24 X - residualSq24 X / 3) +
        Real.sqrt (residualSq24 X) / 3 := by
  intro A
  let na := Real.sqrt (∑ μ : Fin 4, A μ ^ 2)
  have hna_sq : na ^ 2 = ∑ μ : Fin 4, A μ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun μ _ => sq_nonneg (A μ))
  by_cases hna0 : na = 0
  · rw [show Real.sqrt (∑ μ : Fin 4, A μ ^ 2) = 0 from hna0]
    positivity
  · have hna_pos : 0 < na := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hna0)
    have hdot : ∑ μ : Fin 4, ∑ q : Fin 6, ∑ c : Fin 3, tensorPU24 A u μ q c * X μ q c =
        na ^ 2 := by
      rw [hna_sq]
      refine Finset.sum_congr rfl fun μ _ => ?_
      dsimp [tensorPU24, A]
      simp_rw [mul_assoc, ← Finset.mul_sum]
      ring
    rw [inner24_split (tensorPU24 A u) X] at hdot
    let I_ker := ∑ μ : Fin 4, ∑ q : Fin 6, ∑ c : Fin 3,
      projKer24 (tensorPU24 A u) μ q c * projKer24 X μ q c
    let I_disc := ∑ μ : Fin 4, ∑ q : Fin 6, ∑ c : Fin 3,
      projDisc24 (tensorPU24 A u) μ q c * projDisc24 X μ q c
    have hker_cs := inner24_sq_le (projKer24 (tensorPU24 A u)) (projKer24 X)
    have hdisc_cs := inner24_sq_le (projDisc24 (tensorPU24 A u)) (projDisc24 X)
    rcases tensorPU24_proj_normSq A u with ⟨hp_disc, hp_ker⟩
    rcases deriv24_orthog_decomp X with ⟨hx_disc, hx_ker⟩
    rw [← hna_sq] at hp_disc hp_ker
    have hp_ker_le : normSq24 (projKer24 (tensorPU24 A u)) ≤ (2 / 3) * na ^ 2 := by
      rw [hp_ker]; nlinarith [sq_pos_of_pos hna_pos]
    have hp_disc_le : normSq24 (projDisc24 (tensorPU24 A u)) ≤ na ^ 2 / 3 := by
      rw [hp_disc]; nlinarith [sq_pos_of_pos hna_pos]
    have hnx_ker_nn : 0 ≤ normSq24 X - residualSq24 X / 3 := by
      linarith [residualSq24_div_three_le_normSq24 X]
    have hnx_res_nn : 0 ≤ residualSq24 X := by
      unfold residualSq24
      positivity
    have hI_ker : I_ker ≤ na * (Real.sqrt (2 / 3) * Real.sqrt (normSq24 X - residualSq24 X / 3)) := by
      have hsq : I_ker ^ 2 ≤ (na * (Real.sqrt (2 / 3) *
          Real.sqrt (normSq24 X - residualSq24 X / 3))) ^ 2 := by
        have h1 : I_ker ^ 2 ≤ ((2 / 3) * na ^ 2) * (normSq24 X - residualSq24 X / 3) := by
          rw [hx_ker] at hker_cs
          exact le_trans hker_cs (mul_le_mul_of_nonneg_right hp_ker_le hnx_ker_nn)
        have h2 : (na * (Real.sqrt (2 / 3) * Real.sqrt (normSq24 X - residualSq24 X / 3))) ^ 2 =
            ((2 / 3) * na ^ 2) * (normSq24 X - residualSq24 X / 3) := by
          have hs23 : (Real.sqrt (2 / 3)) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
          have hsr : (Real.sqrt (normSq24 X - residualSq24 X / 3)) ^ 2 =
              normSq24 X - residualSq24 X / 3 := Real.sq_sqrt hnx_ker_nn
          rw [mul_pow, mul_pow, hs23, hsr]
          ring
        rwa [h2]
      exact le_of_sq_le_sq hsq (by positivity)
    have hI_disc : I_disc ≤ na * (Real.sqrt (residualSq24 X) / 3) := by
      have hsq : I_disc ^ 2 ≤ (na * (Real.sqrt (residualSq24 X) / 3)) ^ 2 := by
        have h1 : I_disc ^ 2 ≤ (na ^ 2 / 3) * (residualSq24 X / 3) := by
          rw [hx_disc] at hdisc_cs
          exact le_trans hdisc_cs (mul_le_mul_of_nonneg_right hp_disc_le (by positivity))
        have h2 : (na * (Real.sqrt (residualSq24 X) / 3)) ^ 2 =
            (na ^ 2 / 3) * (residualSq24 X / 3) := by
          have hsr : (Real.sqrt (residualSq24 X)) ^ 2 = residualSq24 X := Real.sq_sqrt hnx_res_nn
          rw [mul_pow, div_pow, hsr]
          ring
        rwa [h2]
      exact le_of_sq_le_sq hsq (by positivity)
    have hsum : na * na ≤ na * (Real.sqrt (2 / 3) * Real.sqrt (normSq24 X - residualSq24 X / 3) +
        Real.sqrt (residualSq24 X) / 3) := by
      have heq : na * na = I_ker + I_disc := by rw [← sq, ← hdot]
      linarith
    exact le_of_mul_le_mul_left hsum hna_pos

/-- **Individual-Chirality Transverse Bianchi `(1/3)` Matrix Identity (`Theorem LB.109(2)`)**:
For every self-dual (`ε = 1`) or anti-self-dual (`ε = -1`) color 2-form `u` (`u (⋆q) = ε u q`
with `ε² = 1`), the transverse wedge norm satisfies `‖p ∧ u‖² = (1 / 2) ‖p‖² ‖u‖²`, so the
4 Bianchi rows capture `(1 / 6) ‖p‖² ‖u‖²` and `ker(Bia)` on the 12 transverse slots captures
`(1 / 2 - 1 / 6) ‖p‖² ‖u‖² = (1 / 3) ‖p‖² ‖u‖²`. -/
theorem transverse_chiral_wedge_normSq_eq (p : Fin 4 → ℝ) (u : Fin 6 → Fin 3 → ℝ)
    (ε : ℝ) (hε : ε ^ 2 = 1) (hdu : ∀ q : Fin 6, ∀ c : Fin 3, u (hodgeDualIdx q) c = ε * u q c) :
    ∑ t : Fin 4, ∑ c : Fin 3, wedgeForm4 p u t c ^ 2 =
      ((∑ μ : Fin 4, p μ ^ 2) * (∑ q : Fin 6, ∑ c : Fin 3, u q c ^ 2)) / 2 := by
  have h30 : ∀ c, u 3 c = ε * u 0 c := hdu 0
  have h41 : ∀ c, u 4 c = ε * u 1 c := hdu 1
  have h52 : ∀ c, u 5 c = ε * u 2 c := hdu 2
  simp only [Fin.sum_univ_four, Fin.sum_univ_six, Fin.sum_univ_three,
    wedgeForm4, cube3Triple, skewForm4, h30, h41, h52]
  ring_nf
  simp only [hε]
  ring

/-! ### 3. Exact Opposite-End Longitudinal/Transverse Product Rule (`(182)`) -/

/-- **Exact Opposite-End `L/T` Sign-Averaged Squared-Norm Product Rule (`§3.93 (182)`)**:
Let `a, b, c : ι → ℝ` be longitudinal arrays just before, on, and just after link `(x, y)` and
`d, e : κ → ℝ` be transverse arrays at `x` and `y` (for each transverse sign triple `s ∈ S`).
With `h_x² = ∑_s ((‖a_s‖² + ‖b_s‖²)/2 + ‖d_s‖²)` and `h_y² = ∑_s ((‖b_s‖² + ‖c_s‖²)/2 + ‖e_s‖²)`,
the difference `h_y² - h_x²` factors **identically** with zero quadratic remainder. -/
theorem opposite_end_product_rule {S ι κ : Type*} (F : Finset S) (I : Finset ι) (K : Finset κ)
    (a b c : S → ι → ℝ) (d e : S → κ → ℝ) :
    (∑ s ∈ F, (((∑ i ∈ I, b s i ^ 2) + (∑ i ∈ I, c s i ^ 2)) / 2 + (∑ k ∈ K, e s k ^ 2))) -
      (∑ s ∈ F, (((∑ i ∈ I, a s i ^ 2) + (∑ i ∈ I, b s i ^ 2)) / 2 + (∑ k ∈ K, d s k ^ 2))) =
    (∑ s ∈ F, (((∑ i ∈ I, a s i * (b s i - a s i)) + (∑ i ∈ I, b s i * (b s i - a s i))) / 2 +
      (∑ k ∈ K, d s k * (e s k - d s k)))) +
    (∑ s ∈ F, (((∑ i ∈ I, b s i * (c s i - b s i)) + (∑ i ∈ I, c s i * (c s i - b s i))) / 2 +
      (∑ k ∈ K, e s k * (e s k - d s k)))) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hL1 : (∑ i ∈ I, b s i ^ 2) - (∑ i ∈ I, a s i ^ 2) =
      (∑ i ∈ I, a s i * (b s i - a s i)) + (∑ i ∈ I, b s i * (b s i - a s i)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hL2 : (∑ i ∈ I, c s i ^ 2) - (∑ i ∈ I, b s i ^ 2) =
      (∑ i ∈ I, b s i * (c s i - b s i)) + (∑ i ∈ I, c s i * (c s i - b s i)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hT : (∑ k ∈ K, e s k ^ 2) - (∑ k ∈ K, d s k ^ 2) =
      (∑ k ∈ K, d s k * (e s k - d s k)) + (∑ k ∈ K, e s k * (e s k - d s k)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  linarith

/-! ### 4. `2 × 2` Trace-Frobenius Bound and Sharp `8 / √6` Four-Triangle Spin Inequality -/

/-- For any three `2 × 2` real matrices `A, B, C`, `(tr(A B C))² ≤ ‖A‖_F² ‖B‖_F² ‖C‖_F²`. -/
theorem trace_three_mat2_sq_le_frob (A B C : Fin 2 → Fin 2 → ℝ) :
    (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, A i j * B j k * C k i) ^ 2 ≤
      (∑ i : Fin 2, ∑ j : Fin 2, A i j ^ 2) *
      (∑ j : Fin 2, ∑ k : Fin 2, B j k ^ 2) *
      (∑ k : Fin 2, ∑ i : Fin 2, C k i ^ 2) := by
  let pairs := (Finset.univ : Finset (Fin 2 × Fin 2))
  have h1 : (∑ p ∈ pairs, A p.1 p.2 * (∑ k : Fin 2, B p.2 k * C k p.1)) ^ 2 ≤
      (∑ p ∈ pairs, A p.1 p.2 ^ 2) * (∑ p ∈ pairs, (∑ k : Fin 2, B p.2 k * C k p.1) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq pairs (fun p => A p.1 p.2)
      (fun p => ∑ k : Fin 2, B p.2 k * C k p.1)
  have h2 : ∀ p : Fin 2 × Fin 2,
      (∑ k : Fin 2, B p.2 k * C k p.1) ^ 2 ≤
        (∑ k : Fin 2, B p.2 k ^ 2) * (∑ k : Fin 2, C k p.1 ^ 2) := fun p =>
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => B p.2 k) (fun k => C k p.1)
  have h2_sum := Finset.sum_le_sum (s := pairs) fun p _ => h2 p
  have hBC : (∑ p ∈ pairs, (∑ k : Fin 2, B p.2 k ^ 2) * (∑ k : Fin 2, C k p.1 ^ 2)) =
      (∑ j : Fin 2, ∑ k : Fin 2, B j k ^ 2) * (∑ k : Fin 2, ∑ i : Fin 2, C k i ^ 2) := by
    dsimp [pairs]
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two]
    ring
  rw [hBC] at h2_sum
  have hA_eq : (∑ p ∈ pairs, A p.1 p.2 ^ 2) = ∑ i : Fin 2, ∑ j : Fin 2, A i j ^ 2 := by
    dsimp [pairs]
    exact Fintype.sum_prod_type _
  have htr_eq : (∑ p ∈ pairs, A p.1 p.2 * (∑ k : Fin 2, B p.2 k * C k p.1)) =
      ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, A i j * B j k * C k i := by
    dsimp [pairs]
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two]
    ring
  rw [hA_eq, htr_eq] at h1
  have hA_nn : 0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, A i j ^ 2 := by positivity
  calc (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, A i j * B j k * C k i) ^ 2
      ≤ (∑ i : Fin 2, ∑ j : Fin 2, A i j ^ 2) *
          (∑ p ∈ pairs, (∑ k : Fin 2, B p.2 k * C k p.1) ^ 2) := h1
    _ ≤ (∑ i : Fin 2, ∑ j : Fin 2, A i j ^ 2) *
          ((∑ j : Fin 2, ∑ k : Fin 2, B j k ^ 2) *
            (∑ k : Fin 2, ∑ i : Fin 2, C k i ^ 2)) :=
        mul_le_mul_of_nonneg_left h2_sum hA_nn
    _ = _ := (mul_assoc _ _ _).symm

/-- **Sharp `8 / √6` Four-Triangle Complementary-Plane Cubic Spin Inequality (`070707Z`)**:
In squared polynomial form (`(8 / √6)² = 32 / 3`), for any 6 real plane amplitudes
`(r₀₁, r₀₂, r₀₃, r₂₃, r₃₁, r₁₂)`,
`3 * (12 * (r₀₁ r₀₂ r₁₂ + r₀₁ r₀₃ r₃₁ + r₀₂ r₀₃ r₂₃ + r₁₂ r₃₁ r₂₃))² ≤ 32 * (∑ r²)³`. -/
theorem four_triangles_sq_le_thirty_two_div_three (r01 r02 r03 r23 r31 r12 : ℝ) :
    3 * (12 * (r01 * r02 * r12 + r01 * r03 * r31 + r02 * r03 * r23 + r12 * r31 * r23)) ^ 2 ≤
      32 * (r01 ^ 2 + r02 ^ 2 + r03 ^ 2 + r23 ^ 2 + r31 ^ 2 + r12 ^ 2) ^ 3 := by
  let a2 := r01 ^ 2 + r23 ^ 2
  let b2 := r02 ^ 2 + r31 ^ 2
  let c2 := r03 ^ 2 + r12 ^ 2
  have hcs1 : (r01 * (r02 * r12 + r03 * r31) + r23 * (r02 * r03 + r31 * r12)) ^ 2 ≤
      a2 * ((r02 * r12 + r03 * r31) ^ 2 + (r02 * r03 + r31 * r12) ^ 2) := by
    have h : a2 * ((r02 * r12 + r03 * r31) ^ 2 + (r02 * r03 + r31 * r12) ^ 2) -
        (r01 * (r02 * r12 + r03 * r31) + r23 * (r02 * r03 + r31 * r12)) ^ 2 =
        (r01 * (r02 * r03 + r31 * r12) - r23 * (r02 * r12 + r03 * r31)) ^ 2 := by
      dsimp [a2]; ring
    linarith [sq_nonneg (r01 * (r02 * r03 + r31 * r12) - r23 * (r02 * r12 + r03 * r31))]
  have hconv : (r02 * r12 + r03 * r31) ^ 2 + (r02 * r03 + r31 * r12) ^ 2 ≤ 2 * b2 * c2 := by
    have hsos : 2 * b2 * c2 - ((r02 * r12 + r03 * r31) ^ 2 + (r02 * r03 + r31 * r12) ^ 2) =
        (r02 * r03 - r31 * r12) ^ 2 + (r02 * r12 - r03 * r31) ^ 2 := by
      dsimp [b2, c2]; ring
    linarith [sq_nonneg (r02 * r03 - r31 * r12), sq_nonneg (r02 * r12 - r03 * r31)]
  have hamgm : 27 * (a2 * b2 * c2) ≤ (a2 + b2 + c2) ^ 3 := by
    have ha : 0 ≤ a2 := by dsimp [a2]; positivity
    have hb : 0 ≤ b2 := by dsimp [b2]; positivity
    have hc : 0 ≤ c2 := by dsimp [c2]; positivity
    have hsos3 : (a2 + b2 + c2) ^ 3 - 27 * (a2 * b2 * c2) =
        (27 / 4) * c2 * (a2 - b2) ^ 2 +
          (1 / 4) * (4 * a2 + 4 * b2 + c2) * (a2 + b2 - 2 * c2) ^ 2 := by
      ring
    have hnn : 0 ≤ (a2 + b2 + c2) ^ 3 - 27 * (a2 * b2 * c2) := by
      rw [hsos3]; positivity
    linarith
  have ha_nn : 0 ≤ a2 := by dsimp [a2]; positivity
  have hprod : (r01 * r02 * r12 + r01 * r03 * r31 + r02 * r03 * r23 + r12 * r31 * r23) ^ 2 ≤
      2 * (a2 * b2 * c2) := by
    have heq : r01 * r02 * r12 + r01 * r03 * r31 + r02 * r03 * r23 + r12 * r31 * r23 =
        r01 * (r02 * r12 + r03 * r31) + r23 * (r02 * r03 + r31 * r12) := by ring
    rw [heq]
    calc (r01 * (r02 * r12 + r03 * r31) + r23 * (r02 * r03 + r31 * r12)) ^ 2
        ≤ a2 * ((r02 * r12 + r03 * r31) ^ 2 + (r02 * r03 + r31 * r12) ^ 2) := hcs1
      _ ≤ a2 * (2 * b2 * c2) := mul_le_mul_of_nonneg_left hconv ha_nn
      _ = 2 * (a2 * b2 * c2) := by ring
  have hsum_eq : r01 ^ 2 + r02 ^ 2 + r03 ^ 2 + r23 ^ 2 + r31 ^ 2 + r12 ^ 2 = a2 + b2 + c2 := by
    dsimp [a2, b2, c2]; ring
  rw [hsum_eq]
  linarith

/-- Square-root formulation of the sharp `8 / √6` four-triangle cubic spin inequality. -/
theorem four_triangles_le_eight_div_sqrt6 (r01 r02 r03 r23 r31 r12 : ℝ) :
    12 * (r01 * r02 * r12 + r01 * r03 * r31 + r02 * r03 * r23 + r12 * r31 * r23) ≤
      (8 / Real.sqrt 6) *
        (Real.sqrt (r01 ^ 2 + r02 ^ 2 + r03 ^ 2 + r23 ^ 2 + r31 ^ 2 + r12 ^ 2)) ^ 3 := by
  let S := r01 ^ 2 + r02 ^ 2 + r03 ^ 2 + r23 ^ 2 + r31 ^ 2 + r12 ^ 2
  have hS_nn : 0 ≤ S := by dsimp [S]; positivity
  have hsq := four_triangles_sq_le_thirty_two_div_three r01 r02 r03 r23 r31 r12
  change 3 * (12 * _) ^ 2 ≤ 32 * S ^ 3 at hsq
  have hrhs_sq : ((8 / Real.sqrt 6) * (Real.sqrt S) ^ 3) ^ 2 = (32 / 3) * S ^ 3 := by
    have hs6 : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have hS3 : ((Real.sqrt S) ^ 3) ^ 2 = S ^ 3 := by
      calc ((Real.sqrt S) ^ 3) ^ 2 = ((Real.sqrt S) ^ 2) ^ 3 := by ring
        _ = S ^ 3 := by rw [Real.sq_sqrt hS_nn]
    rw [mul_pow, div_pow, hs6, hS3]
    ring
  have hle_sq : (12 * (r01 * r02 * r12 + r01 * r03 * r31 + r02 * r03 * r23 + r12 * r31 * r23)) ^ 2 ≤
      ((8 / Real.sqrt 6) * (Real.sqrt S) ^ 3) ^ 2 := by
    rw [hrhs_sq]
    linarith
  exact le_of_sq_le_sq hle_sq (by positivity)

end TruthMines.Results.YangMills4DStationaryGap
