module

public import TruthMines.Results.SubextremalKerrHorizonGluing.KerrPolarVacuum
public import TruthMines.BlackHoleUniqueness.TwiceContractedBianchi

/-!
# Double-Null 4D Metric Geometry, Finite-Regularity Bianchi Transfer, and Jet Congruence

Establishes the complete `0 sorry` 4D bridge between double-null sphere/collar data and
`CharacteristicVacuumBridge4` + `MatchesMetricTwoJetAlong4`:

1. **General 4D double-null metric builder (`doubleNullMetric4`)**:
   Constructs `g = -4 Ω² du dv + γ_{AB} (dθ^A - β^A dv) (dθ^B - β^B dv)` for general `C^r` lapse
   `Ω`, shift `β = (β₂, β₃)`, and `2 × 2` symmetric positive-definite sphere metric `γ`, proving
   symmetry, `C^r` regularity, `double_null_u`, `double_null_on_H`, Lorentzian signature
   `IsLorentzianMatrix4` (`(-, +, +, +)`), and the exact closed-form `4 × 4` inverse matrix
   `(doubleNullMetric4 Ω β₂ β₃ γ₂₂ γ₂₃ γ₃₃ z)⁻¹`.
2. **Pointwise 2-jet / 3-jet congruence of 4D curvature (`ricci4_eq_of_jet2_eq`,
   `covDerivRicci4_eq_of_jet3_eq`) and finite-regularity (`C^k`, `k ≥ 4`) transfer of
   `TwiceContractedBianchi.twice_contracted_native` (`twice_contracted_bianchi_c4`)** via symmetric
   degree-3 Taylor polynomial osculation (`taylorMetric3_4`).
3. **Null hierarchy reduction (`covDerivRicci4_zero_of_doubleNull_hierarchy`)**:
   Along `{u = 0}` where `β₂ = β₃ = 0` and all 10 components of `ricci4 g` vanish on `{u = 0}`,
   the 30 tangential components `covDerivRicci4 g z α μ ν` (`α ∈ {1, 2, 3}`) vanish identically,
   and the twice-contracted second Bianchi identity automatically forces `∂_u Ric_{11} = 0`,
   `∂_u Ric_{12} = 0`, `∂_u Ric_{13} = 0`, and `γ^{AB} ∂_u Ric_{AB} = 0`, reducing all 40
   components of `covDerivRicci4 g z = 0` to the 4 algebraic 3rd-`u`-jet equations
   `∂_u Ric_{0μ} = 0` (`μ ∈ Fin 4`) plus the 2 tracefree incoming null Bianchi transport equations!
4. **Finite-regularity `u^(m+1)` Fréchet-jet vanishing (`iteratedFDeriv_pow_coord0_mul_eq_zero`)**:
   Any `C^(m+1)` difference of the form `u^(m+1) * Rem(z)` has vanishing `j`-th 4D Fréchet
   derivative `iteratedFDeriv ℝ j` along `{u = 0}` for all `j ≤ m`, providing two-jet (`m = 2`)
   and three-jet (`m = 3`) spacetime matching cleanly at finite regularity `C^k` (`k ≥ 4`).
-/

@[expose] public section

noncomputable section

open Filter Finset Function Matrix Real Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness
open TruthMines.BlackHoleUniqueness.DifferentialBianchi4

set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-! ### 1. General 4D double-null metric builder, Lorentzian signature, and closed-form inverse -/

/-- General 4D double-null metric in coordinates `z = (u, v, X, Y)`:
`g = -2 Ω² (du ⊗ dv + dv ⊗ du) + γ_{AB} (dθ^A - β^A dv) ⊗ (dθ^B - β^B dv)`. -/
def doubleNullMetric4 (Ω β2 β3 γ22 γ23 γ33 : Vec4 → ℝ) (z : Vec4) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let om := -2 * (Ω z) ^ 2
  let b2 := β2 z
  let b3 := β3 z
  let g22 := γ22 z
  let g23 := γ23 z
  let g33 := γ33 z
  let s2 := -(g22 * b2 + g23 * b3)
  let s3 := -(g23 * b2 + g33 * b3)
  let g11 := g22 * b2 ^ 2 + 2 * g23 * b2 * b3 + g33 * b3 ^ 2
  !![0,  om,  0,   0;
     om, g11, s2,  s3;
     0,  s2,  g22, g23;
     0,  s3,  g23, g33]

lemma isSymm_doubleNullMetric4 (Ω β2 β3 γ22 γ23 γ33 : Vec4 → ℝ) (z : Vec4) :
    (doubleNullMetric4 Ω β2 β3 γ22 γ23 γ33 z).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma contDiffOn_doubleNullMetric4 {r : WithTop ℕ∞}
    {Ω β2 β3 γ22 γ23 γ33 : Vec4 → ℝ} {U : Set Vec4}
    (hΩ : ContDiffOn ℝ r Ω U)
    (hβ2 : ContDiffOn ℝ r β2 U) (hβ3 : ContDiffOn ℝ r β3 U)
    (hγ22 : ContDiffOn ℝ r γ22 U) (hγ23 : ContDiffOn ℝ r γ23 U) (hγ33 : ContDiffOn ℝ r γ33 U)
    (μ ν : Fin 4) :
    ContDiffOn ℝ r (fun z => doubleNullMetric4 Ω β2 β3 γ22 γ23 γ33 z μ ν) U := by
  fin_cases μ <;> fin_cases ν <;>
    simp only [doubleNullMetric4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  · exact contDiffOn_const
  · exact contDiffOn_const.mul (hΩ.pow 2)
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const.mul (hΩ.pow 2)
  · exact ((hγ22.mul (hβ2.pow 2)).add (((contDiffOn_const.mul hγ23).mul hβ2).mul hβ3)).add
      (hγ33.mul (hβ3.pow 2))
  · exact ((hγ22.mul hβ2).add (hγ23.mul hβ3)).neg
  · exact ((hγ23.mul hβ2).add (hγ33.mul hβ3)).neg
  · exact contDiffOn_const
  · exact ((hγ22.mul hβ2).add (hγ23.mul hβ3)).neg
  · exact hγ22
  · exact hγ23
  · exact contDiffOn_const
  · exact ((hγ23.mul hβ2).add (hγ33.mul hβ3)).neg
  · exact hγ23
  · exact hγ33

lemma doubleNullMetric4_double_null_u {Ω β2 β3 γ22 γ23 γ33 : Vec4 → ℝ} {z : Vec4}
    (hΩ : Ω z ≠ 0) :
    let g := doubleNullMetric4 Ω β2 β3 γ22 γ23 γ33
    g z 0 0 = 0 ∧ g z 0 2 = 0 ∧ g z 0 3 = 0 ∧ g z 0 1 < 0 := by
  have hsq : 0 < (Ω z) ^ 2 := sq_pos_of_ne_zero hΩ
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp only [doubleNullMetric4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Fin.isValue]
  linarith

lemma doubleNullMetric4_double_null_on_H {Ω β2 β3 γ22 γ23 γ33 : Vec4 → ℝ} {z : Vec4}
    (hβ2 : β2 z = 0) (hβ3 : β3 z = 0) :
    let g := doubleNullMetric4 Ω β2 β3 γ22 γ23 γ33
    g z 1 1 = 0 ∧ g z 1 2 = 0 ∧ g z 1 3 = 0 := by
  simp [doubleNullMetric4, hβ2, hβ3]

/-- Closed-form inverse matrix of `doubleNullMetric4 Ω β2 β3 γ22 γ23 γ33 z`. -/
def doubleNullInvMat4 (Ω β2 β3 γ22 γ23 γ33 : Vec4 → ℝ) (z : Vec4) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let c0 := -(1 / (2 * (Ω z) ^ 2))
  let b2 := β2 z
  let b3 := β3 z
  let detγ := γ22 z * γ33 z - (γ23 z) ^ 2
  let i22 := γ33 z / detγ
  let i23 := -(γ23 z) / detγ
  let i33 := γ22 z / detγ
  !![0,       c0, c0 * b2, c0 * b3;
     c0,      0,  0,       0;
     c0 * b2, 0,  i22,     i23;
     c0 * b3, 0,  i23,     i33]

lemma inv_doubleNullMetric4 {Ω β2 β3 γ22 γ23 γ33 : Vec4 → ℝ} {z : Vec4}
    (hΩ : Ω z ≠ 0) (hdetγ : γ22 z * γ33 z - (γ23 z) ^ 2 ≠ 0) :
    (doubleNullMetric4 Ω β2 β3 γ22 γ23 γ33 z)⁻¹ =
      doubleNullInvMat4 Ω β2 β3 γ22 γ23 γ33 z := by
  have hΩ2 : (Ω z) ^ 2 ≠ 0 := pow_ne_zero 2 hΩ
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [doubleNullMetric4, doubleNullInvMat4, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add] <;>
    (apply sub_eq_zero.mp; field_simp [hΩ2, hdetγ]; ring)

lemma isLorentzianMatrix4_doubleNullMetric4 {Ω β2 β3 γ22 γ23 γ33 : Vec4 → ℝ} {z : Vec4}
    (hΩ : Ω z ≠ 0) (hγ22 : 0 < γ22 z)
    (hdetγ : 0 < γ22 z * γ33 z - (γ23 z) ^ 2) :
    IsLorentzianMatrix4 (doubleNullMetric4 Ω β2 β3 γ22 γ23 γ33 z) := by
  set om := -2 * (Ω z) ^ 2
  set b2 := β2 z
  set b3 := β3 z
  set g22 := γ22 z
  set g23 := γ23 z
  set g33 := γ33 z
  set detγ := g22 * g33 - g23 ^ 2
  set s1 := Real.sqrt g22
  set s2 := Real.sqrt detγ
  have hs1_pos : 0 < s1 := Real.sqrt_pos.mpr hγ22
  have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr hdetγ
  have hs1_ne : s1 ≠ 0 := ne_of_gt hs1_pos
  have hs2_ne : s2 ≠ 0 := ne_of_gt hs2_pos
  have hs1_sq : s1 ^ 2 = g22 := Real.sq_sqrt (le_of_lt hγ22)
  have hs2_sq : s2 ^ 2 = detγ := Real.sq_sqrt (le_of_lt hdetγ)
  have hom_pos : 0 < om ^ 2 - 0 * 0 := by
    have hΩ2 : 0 < (Ω z) ^ 2 := sq_pos_of_ne_zero hΩ
    have hom_ne : om ≠ 0 := by dsimp [om]; linarith
    rw [mul_zero, sub_zero]; exact sq_pos_of_ne_zero hom_ne
  let J : Matrix (Fin 4) (Fin 4) ℝ :=
    !![1, 0,  0,       0;
       0, 1,  0,       0;
       0, b2, 1 / s1,  -g23 / (s1 * s2);
       0, b3, 0,       s1 / s2]
  have hJ_det : J.det = 1 / s2 := by
    rw [Matrix.det_succ_row_zero]
    simp [J, Fin.sum_univ_four, Fin.succAbove, Matrix.det_fin_three]
    field_simp [hs1_ne, hs2_ne]
  let Bmat : Matrix (Fin 4) (Fin 4) ℝ :=
    !![0,  om, 0, 0;
       om, 0,  0, 0;
       0,  0,  1, 0;
       0,  0,  0, 1]
  have hB_lor : IsLorentzianMatrix4 Bmat :=
    isLorentzianMatrix4_block2_diag2 hom_pos one_pos
  have hcong : Jᵀ * doubleNullMetric4 Ω β2 β3 γ22 γ23 γ33 z * J = Bmat := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [J, Bmat, doubleNullMetric4, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add]
    all_goals dsimp only [om, b2, b3, g22, g23, g33, detγ] at hs1_sq hs2_sq ⊢
    all_goals apply sub_eq_zero.mp
    all_goals field_simp [hs1_ne, hs2_ne]
    all_goals (try rw [hs1_sq]); (try rw [hs2_sq]); ring
  have hJ_unit : IsUnit J.det := by
    rw [hJ_det]; exact isUnit_iff_ne_zero.mpr (one_div_ne_zero hs2_ne)
  let Jinv := J⁻¹
  have hJinv_unit : IsUnit Jinv.det := by
    rw [Matrix.det_nonsing_inv, hJ_det]; simp [hs2_ne]
  have hback : Jinvᵀ * Bmat * Jinv = doubleNullMetric4 Ω β2 β3 γ22 γ23 γ33 z := by
    rw [← hcong]
    have h1 : J * Jinv = 1 := Matrix.mul_nonsing_inv J hJ_unit
    have h2 : Jinvᵀ * Jᵀ = 1 := by
      rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
    calc
      Jinvᵀ * (Jᵀ * doubleNullMetric4 Ω β2 β3 γ22 γ23 γ33 z * J) * Jinv
        = (Jinvᵀ * Jᵀ) * doubleNullMetric4 Ω β2 β3 γ22 γ23 γ33 z * (J * Jinv) := by
            simp only [Matrix.mul_assoc]
      _ = doubleNullMetric4 Ω β2 β3 γ22 γ23 γ33 z := by
            rw [h2, h1, Matrix.one_mul, Matrix.mul_one]
  rw [← hback]
  exact isLorentzianMatrix4_conj hB_lor hJinv_unit

/-! ### 2. Pointwise 2-jet and 3-jet congruence of `christoffel4`, `ricci4`, and `covDerivRicci4` -/

/-- Agreement of partial derivatives of order `≤ 2` of two `4 × 4` metric fields at a point `x`. -/
def MetricJet2EqAt4 (h₁ h₂ : Sym2Field4) (x : Vec4) : Prop :=
  h₁ x = h₂ x ∧
  (∀ a p q : Fin 4, pderiv4 a (fun z => h₁ z p q) x = pderiv4 a (fun z => h₂ z p q) x) ∧
  (∀ a b p q : Fin 4,
    pderiv4 a (pderiv4 b (fun z => h₁ z p q)) x = pderiv4 a (pderiv4 b (fun z => h₂ z p q)) x)

/-- Agreement of partial derivatives of order `≤ 3` of two `4 × 4` metric fields at a point `x`. -/
def MetricJet3EqAt4 (h₁ h₂ : Sym2Field4) (x : Vec4) : Prop :=
  MetricJet2EqAt4 h₁ h₂ x ∧
  (∀ a b c p q : Fin 4,
    pderiv4 a (pderiv4 b (pderiv4 c (fun z => h₁ z p q))) x =
      pderiv4 a (pderiv4 b (pderiv4 c (fun z => h₂ z p q))) x)

lemma christoffel4_eq_of_jet2_eq {h₁ h₂ : Sym2Field4} {x : Vec4}
    (hjet : MetricJet2EqAt4 h₁ h₂ x) (σ μ ν : Fin 4) :
    christoffel4 h₁ x σ μ ν = christoffel4 h₂ x σ μ ν := by
  unfold christoffel4
  rw [hjet.1]
  congr 1
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [hjet.2.1 μ ν ρ, hjet.2.1 ν μ ρ, hjet.2.1 ρ μ ν]

private lemma pderiv4_inv_eq_of_jet2_eq {h₁ h₂ : Sym2Field4} {x : Vec4}
    (hd₁ : ∀ p q : Fin 4, DifferentiableAt ℝ (fun z => h₁ z p q) x)
    (hd₂ : ∀ p q : Fin 4, DifferentiableAt ℝ (fun z => h₂ z p q) x)
    (hdet : (h₁ x).det ≠ 0)
    (hjet : MetricJet2EqAt4 h₁ h₂ x) (m i j : Fin 4) :
    pderiv4 m (fun z => (h₁ z)⁻¹ i j) x = pderiv4 m (fun z => (h₂ z)⁻¹ i j) x := by
  have hu₁ : IsUnit (h₁ x).det := isUnit_iff_ne_zero.mpr hdet
  have hu₂ : IsUnit (h₂ x).det := by rw [← hjet.1]; exact hu₁
  rw [pderiv4_matrix_inv_entry4 hu₁ hd₁ m i j, pderiv4_matrix_inv_entry4 hu₂ hd₂ m i j]
  congr 1
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [hjet.1, hjet.2.1 m p q]

lemma pderiv4_christoffel4_eq_of_jet2_eq {h₁ h₂ : Sym2Field4} {x : Vec4}
    (hc₁ : ∀ p q : Fin 4, ContDiffAt ℝ 2 (fun z => h₁ z p q) x)
    (hc₂ : ∀ p q : Fin 4, ContDiffAt ℝ 2 (fun z => h₂ z p q) x)
    (hdet : (h₁ x).det ≠ 0)
    (hjet : MetricJet2EqAt4 h₁ h₂ x) (α σ μ ν : Fin 4) :
    pderiv4 α (fun z => christoffel4 h₁ z σ μ ν) x =
      pderiv4 α (fun z => christoffel4 h₂ z σ μ ν) x := by
  have hd₁ : ∀ p q : Fin 4, DifferentiableAt ℝ (fun z => h₁ z p q) x :=
    fun p q => (hc₁ p q).differentiableAt (by norm_num)
  have hd₂ : ∀ p q : Fin 4, DifferentiableAt ℝ (fun z => h₂ z p q) x :=
    fun p q => (hc₂ p q).differentiableAt (by norm_num)
  have hu₁ : IsUnit (h₁ x).det := isUnit_iff_ne_zero.mpr hdet
  have hu₂ : IsUnit (h₂ x).det := by rw [← hjet.1]; exact hu₁
  have hpd₁ : ∀ u p q : Fin 4, DifferentiableAt ℝ (pderiv4 u (fun z => h₁ z p q)) x :=
    fun u p q => (contDiffAt_pderiv4 (n := 1) u (hc₁ p q) (by norm_num)).differentiableAt one_ne_zero
  have hpd₂ : ∀ u p q : Fin 4, DifferentiableAt ℝ (pderiv4 u (fun z => h₂ z p q)) x :=
    fun u p q => (contDiffAt_pderiv4 (n := 1) u (hc₂ p q) (by norm_num)).differentiableAt one_ne_zero
  unfold christoffel4
  rw [pderiv4_const_mul (DifferentiableAt.fun_sum fun ρ _ =>
      (differentiableAt_matrix_inv_entry4 hd₁ hu₁ σ ρ).fun_mul
        (((hpd₁ μ ν ρ).fun_add (hpd₁ ν μ ρ)).fun_sub (hpd₁ ρ μ ν))) (1 / 2 : ℝ) α,
    pderiv4_const_mul (DifferentiableAt.fun_sum fun ρ _ =>
      (differentiableAt_matrix_inv_entry4 hd₂ hu₂ σ ρ).fun_mul
        (((hpd₂ μ ν ρ).fun_add (hpd₂ ν μ ρ)).fun_sub (hpd₂ ρ μ ν))) (1 / 2 : ℝ) α]
  congr 1
  rw [pderiv4_sum Finset.univ (fun ρ _ =>
      (differentiableAt_matrix_inv_entry4 hd₁ hu₁ σ ρ).fun_mul
        (((hpd₁ μ ν ρ).fun_add (hpd₁ ν μ ρ)).fun_sub (hpd₁ ρ μ ν))) α,
    pderiv4_sum Finset.univ (fun ρ _ =>
      (differentiableAt_matrix_inv_entry4 hd₂ hu₂ σ ρ).fun_mul
        (((hpd₂ μ ν ρ).fun_add (hpd₂ ν μ ρ)).fun_sub (hpd₂ ρ μ ν))) α]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [pderiv4_mul (differentiableAt_matrix_inv_entry4 hd₁ hu₁ σ ρ)
      (((hpd₁ μ ν ρ).fun_add (hpd₁ ν μ ρ)).fun_sub (hpd₁ ρ μ ν)) α,
    pderiv4_mul (differentiableAt_matrix_inv_entry4 hd₂ hu₂ σ ρ)
      (((hpd₂ μ ν ρ).fun_add (hpd₂ ν μ ρ)).fun_sub (hpd₂ ρ μ ν)) α,
    pderiv4_sub ((hpd₁ μ ν ρ).fun_add (hpd₁ ν μ ρ)) (hpd₁ ρ μ ν) α,
    pderiv4_sub ((hpd₂ μ ν ρ).fun_add (hpd₂ ν μ ρ)) (hpd₂ ρ μ ν) α,
    pderiv4_add (hpd₁ μ ν ρ) (hpd₁ ν μ ρ) α,
    pderiv4_add (hpd₂ μ ν ρ) (hpd₂ ν μ ρ) α,
    pderiv4_inv_eq_of_jet2_eq hd₁ hd₂ hdet hjet α σ ρ,
    hjet.1, hjet.2.1 μ ν ρ, hjet.2.1 ν μ ρ, hjet.2.1 ρ μ ν,
    hjet.2.2 α μ ν ρ, hjet.2.2 α ν μ ρ, hjet.2.2 α ρ μ ν]

lemma riemann4_eq_of_jet2_eq {h₁ h₂ : Sym2Field4} {x : Vec4}
    (hc₁ : ∀ p q : Fin 4, ContDiffAt ℝ 2 (fun z => h₁ z p q) x)
    (hc₂ : ∀ p q : Fin 4, ContDiffAt ℝ 2 (fun z => h₂ z p q) x)
    (hdet : (h₁ x).det ≠ 0)
    (hjet : MetricJet2EqAt4 h₁ h₂ x) (σ ρ μ ν : Fin 4) :
    riemann4 h₁ x σ ρ μ ν = riemann4 h₂ x σ ρ μ ν := by
  unfold riemann4
  rw [pderiv4_christoffel4_eq_of_jet2_eq hc₁ hc₂ hdet hjet μ σ ν ρ,
    pderiv4_christoffel4_eq_of_jet2_eq hc₁ hc₂ hdet hjet ν σ μ ρ]
  congr 1
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [christoffel4_eq_of_jet2_eq hjet σ μ lam,
    christoffel4_eq_of_jet2_eq hjet lam ν ρ,
    christoffel4_eq_of_jet2_eq hjet σ ν lam,
    christoffel4_eq_of_jet2_eq hjet lam μ ρ]

lemma ricci4_eq_of_jet2_eq {h₁ h₂ : Sym2Field4} {x : Vec4}
    (hc₁ : ∀ p q : Fin 4, ContDiffAt ℝ 2 (fun z => h₁ z p q) x)
    (hc₂ : ∀ p q : Fin 4, ContDiffAt ℝ 2 (fun z => h₂ z p q) x)
    (hdet : (h₁ x).det ≠ 0)
    (hjet : MetricJet2EqAt4 h₁ h₂ x) (μ ν : Fin 4) :
    ricci4 h₁ x μ ν = ricci4 h₂ x μ ν :=
  Finset.sum_congr rfl fun σ _ => riemann4_eq_of_jet2_eq hc₁ hc₂ hdet hjet σ μ σ ν

private lemma pderiv4_two_inv_eq_of_jet3_eq {h₁ h₂ : Sym2Field4} {U₁ U₂ : Set Vec4} {x : Vec4}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hx₁ : x ∈ U₁) (hx₂ : x ∈ U₂)
    (hc₁ : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun z => h₁ z p q) U₁)
    (hc₂ : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun z => h₂ z p q) U₂)
    (hdet₁ : ∀ z ∈ U₁, (h₁ z).det ≠ 0) (hdet₂ : ∀ z ∈ U₂, (h₂ z).det ≠ 0)
    (hjet : MetricJet2EqAt4 h₁ h₂ x) (n m i j : Fin 4) :
    pderiv4 n (pderiv4 m (fun z => (h₁ z)⁻¹ i j)) x =
      pderiv4 n (pderiv4 m (fun z => (h₂ z)⁻¹ i j)) x := by
  have hev₁ : pderiv4 m (fun z => (h₁ z)⁻¹ i j) =ᶠ[𝓝 x]
      fun z => - ∑ p : Fin 4, ∑ q : Fin 4,
        (h₁ z)⁻¹ i p * pderiv4 m (fun w => h₁ w p q) z * (h₁ z)⁻¹ q j := by
    filter_upwards [hU₁.mem_nhds hx₁] with z hz
    exact pderiv4_matrix_inv_entry4 (isUnit_iff_ne_zero.mpr (hdet₁ z hz))
      (fun p q => ((hc₁ p q).contDiffAt (hU₁.mem_nhds hz)).differentiableAt (by norm_num)) m i j
  have hev₂ : pderiv4 m (fun z => (h₂ z)⁻¹ i j) =ᶠ[𝓝 x]
      fun z => - ∑ p : Fin 4, ∑ q : Fin 4,
        (h₂ z)⁻¹ i p * pderiv4 m (fun w => h₂ w p q) z * (h₂ z)⁻¹ q j := by
    filter_upwards [hU₂.mem_nhds hx₂] with z hz
    exact pderiv4_matrix_inv_entry4 (isUnit_iff_ne_zero.mpr (hdet₂ z hz))
      (fun p q => ((hc₂ p q).contDiffAt (hU₂.mem_nhds hz)).differentiableAt (by norm_num)) m i j
  rw [pderiv4_eq_of_eventuallyEq hev₁ n, pderiv4_eq_of_eventuallyEq hev₂ n, pderiv4_neg, pderiv4_neg]
  congr 1
  have hca₁ : ∀ p q : Fin 4, ContDiffAt ℝ 2 (fun z => h₁ z p q) x :=
    fun p q => (hc₁ p q).contDiffAt (hU₁.mem_nhds hx₁)
  have hca₂ : ∀ p q : Fin 4, ContDiffAt ℝ 2 (fun z => h₂ z p q) x :=
    fun p q => (hc₂ p q).contDiffAt (hU₂.mem_nhds hx₂)
  have hd₁ : ∀ p q : Fin 4, DifferentiableAt ℝ (fun z => h₁ z p q) x :=
    fun p q => (hca₁ p q).differentiableAt (by norm_num)
  have hd₂ : ∀ p q : Fin 4, DifferentiableAt ℝ (fun z => h₂ z p q) x :=
    fun p q => (hca₂ p q).differentiableAt (by norm_num)
  have hu₁ : IsUnit (h₁ x).det := isUnit_iff_ne_zero.mpr (hdet₁ x hx₁)
  have hu₂ : IsUnit (h₂ x).det := isUnit_iff_ne_zero.mpr (hdet₂ x hx₂)
  have dinv₁ : ∀ a b : Fin 4, DifferentiableAt ℝ (fun z => (h₁ z)⁻¹ a b) x :=
    fun a b => differentiableAt_matrix_inv_entry4 hd₁ hu₁ a b
  have dinv₂ : ∀ a b : Fin 4, DifferentiableAt ℝ (fun z => (h₂ z)⁻¹ a b) x :=
    fun a b => differentiableAt_matrix_inv_entry4 hd₂ hu₂ a b
  have dpd₁ : ∀ p q : Fin 4, DifferentiableAt ℝ (pderiv4 m (fun w => h₁ w p q)) x :=
    fun p q => (contDiffAt_pderiv4 (n := 1) m (hca₁ p q) (by norm_num)).differentiableAt one_ne_zero
  have dpd₂ : ∀ p q : Fin 4, DifferentiableAt ℝ (pderiv4 m (fun w => h₂ w p q)) x :=
    fun p q => (contDiffAt_pderiv4 (n := 1) m (hca₂ p q) (by norm_num)).differentiableAt one_ne_zero
  rw [pderiv4_sum Finset.univ (fun p _ => DifferentiableAt.fun_sum fun q _ =>
      ((dinv₁ i p).fun_mul (dpd₁ p q)).fun_mul (dinv₁ q j)) n,
    pderiv4_sum Finset.univ (fun p _ => DifferentiableAt.fun_sum fun q _ =>
      ((dinv₂ i p).fun_mul (dpd₂ p q)).fun_mul (dinv₂ q j)) n]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [pderiv4_sum Finset.univ (fun q _ => ((dinv₁ i p).fun_mul (dpd₁ p q)).fun_mul (dinv₁ q j)) n,
    pderiv4_sum Finset.univ (fun q _ => ((dinv₂ i p).fun_mul (dpd₂ p q)).fun_mul (dinv₂ q j)) n]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [pderiv4_mul ((dinv₁ i p).fun_mul (dpd₁ p q)) (dinv₁ q j) n,
    pderiv4_mul ((dinv₂ i p).fun_mul (dpd₂ p q)) (dinv₂ q j) n,
    pderiv4_mul (dinv₁ i p) (dpd₁ p q) n,
    pderiv4_mul (dinv₂ i p) (dpd₂ p q) n,
    pderiv4_inv_eq_of_jet2_eq hd₁ hd₂ (hdet₁ x hx₁) hjet n i p,
    pderiv4_inv_eq_of_jet2_eq hd₁ hd₂ (hdet₁ x hx₁) hjet n q j,
    hjet.1, hjet.2.1 m p q, hjet.2.2 n m p q]

lemma pderiv4_two_christoffel4_eq_of_jet3_eq {h₁ h₂ : Sym2Field4} {U₁ U₂ : Set Vec4} {x : Vec4}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hx₁ : x ∈ U₁) (hx₂ : x ∈ U₂)
    (hc₁ : ∀ p q : Fin 4, ContDiffOn ℝ 3 (fun z => h₁ z p q) U₁)
    (hc₂ : ∀ p q : Fin 4, ContDiffOn ℝ 3 (fun z => h₂ z p q) U₂)
    (hdet₁ : ∀ z ∈ U₁, (h₁ z).det ≠ 0) (hdet₂ : ∀ z ∈ U₂, (h₂ z).det ≠ 0)
    (hjet : MetricJet3EqAt4 h₁ h₂ x) (β α σ μ ν : Fin 4) :
    pderiv4 β (pderiv4 α (fun z => christoffel4 h₁ z σ μ ν)) x =
      pderiv4 β (pderiv4 α (fun z => christoffel4 h₂ z σ μ ν)) x := by
  have hc₁_2 : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun z => h₁ z p q) U₁ :=
    fun p q => (hc₁ p q).of_le (by norm_num)
  have hc₂_2 : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun z => h₂ z p q) U₂ :=
    fun p q => (hc₂ p q).of_le (by norm_num)
  have hca₁ : ∀ p q : Fin 4, ContDiffAt ℝ 3 (fun z => h₁ z p q) x :=
    fun p q => (hc₁ p q).contDiffAt (hU₁.mem_nhds hx₁)
  have hca₂ : ∀ p q : Fin 4, ContDiffAt ℝ 3 (fun z => h₂ z p q) x :=
    fun p q => (hc₂ p q).contDiffAt (hU₂.mem_nhds hx₂)
  have hd₁ : ∀ p q : Fin 4, DifferentiableAt ℝ (fun z => h₁ z p q) x :=
    fun p q => (hca₁ p q).differentiableAt (by norm_num)
  have hd₂ : ∀ p q : Fin 4, DifferentiableAt ℝ (fun z => h₂ z p q) x :=
    fun p q => (hca₂ p q).differentiableAt (by norm_num)
  have hu₁ : IsUnit (h₁ x).det := isUnit_iff_ne_zero.mpr (hdet₁ x hx₁)
  have hu₂ : IsUnit (h₂ x).det := isUnit_iff_ne_zero.mpr (hdet₂ x hx₂)
  have dinv₁ : ∀ ρ : Fin 4, DifferentiableAt ℝ (fun z => (h₁ z)⁻¹ σ ρ) x :=
    fun ρ => differentiableAt_matrix_inv_entry4 hd₁ hu₁ σ ρ
  have dinv₂ : ∀ ρ : Fin 4, DifferentiableAt ℝ (fun z => (h₂ z)⁻¹ σ ρ) x :=
    fun ρ => differentiableAt_matrix_inv_entry4 hd₂ hu₂ σ ρ
  have dpinv₁ : ∀ ρ : Fin 4, DifferentiableAt ℝ (pderiv4 α (fun z => (h₁ z)⁻¹ σ ρ)) x :=
    fun ρ => (contDiffAt_pderiv4 (n := 1) α
      (contDiffAt_matrix_inv_entry4 (n := 2)
        (fun a b => (hca₁ a b).of_le (by norm_num)) (hdet₁ x hx₁) σ ρ)
      (by norm_num)).differentiableAt one_ne_zero
  have dpinv₂ : ∀ ρ : Fin 4, DifferentiableAt ℝ (pderiv4 α (fun z => (h₂ z)⁻¹ σ ρ)) x :=
    fun ρ => (contDiffAt_pderiv4 (n := 1) α
      (contDiffAt_matrix_inv_entry4 (n := 2)
        (fun a b => (hca₂ a b).of_le (by norm_num)) (hdet₂ x hx₂) σ ρ)
      (by norm_num)).differentiableAt one_ne_zero
  have d1_1 : ∀ u p q : Fin 4, DifferentiableAt ℝ (pderiv4 u (fun z => h₁ z p q)) x :=
    fun u p q => (contDiffAt_pderiv4 (n := 1) u (hca₁ p q) (by norm_num)).differentiableAt one_ne_zero
  have d1_2 : ∀ u p q : Fin 4, DifferentiableAt ℝ (pderiv4 u (fun z => h₂ z p q)) x :=
    fun u p q => (contDiffAt_pderiv4 (n := 1) u (hca₂ p q) (by norm_num)).differentiableAt one_ne_zero
  have d2_1 : ∀ u p q : Fin 4, DifferentiableAt ℝ (pderiv4 α (pderiv4 u (fun z => h₁ z p q))) x :=
    fun u p q => (contDiffAt_pderiv4 (n := 1) α
      (contDiffAt_pderiv4 (n := 2) u (hca₁ p q) (by norm_num))
      (by norm_num)).differentiableAt one_ne_zero
  have d2_2 : ∀ u p q : Fin 4, DifferentiableAt ℝ (pderiv4 α (pderiv4 u (fun z => h₂ z p q))) x :=
    fun u p q => (contDiffAt_pderiv4 (n := 1) α
      (contDiffAt_pderiv4 (n := 2) u (hca₂ p q) (by norm_num))
      (by norm_num)).differentiableAt one_ne_zero
  let C₁ : Fin 4 → Vec4 → ℝ := fun ρ z =>
    pderiv4 μ (fun w => h₁ w ν ρ) z + pderiv4 ν (fun w => h₁ w μ ρ) z - pderiv4 ρ (fun w => h₁ w μ ν) z
  let C₂ : Fin 4 → Vec4 → ℝ := fun ρ z =>
    pderiv4 μ (fun w => h₂ w ν ρ) z + pderiv4 ν (fun w => h₂ w μ ρ) z - pderiv4 ρ (fun w => h₂ w μ ν) z
  let DC₁ : Fin 4 → Vec4 → ℝ := fun ρ z =>
    pderiv4 α (pderiv4 μ (fun w => h₁ w ν ρ)) z +
      pderiv4 α (pderiv4 ν (fun w => h₁ w μ ρ)) z -
      pderiv4 α (pderiv4 ρ (fun w => h₁ w μ ν)) z
  let DC₂ : Fin 4 → Vec4 → ℝ := fun ρ z =>
    pderiv4 α (pderiv4 μ (fun w => h₂ w ν ρ)) z +
      pderiv4 α (pderiv4 ν (fun w => h₂ w μ ρ)) z -
      pderiv4 α (pderiv4 ρ (fun w => h₂ w μ ν)) z
  have hev₁ : pderiv4 α (fun z => christoffel4 h₁ z σ μ ν) =ᶠ[𝓝 x]
      fun z => (1 / 2 : ℝ) * ∑ ρ : Fin 4,
        (pderiv4 α (fun w => (h₁ w)⁻¹ σ ρ) z * C₁ ρ z + (h₁ z)⁻¹ σ ρ * DC₁ ρ z) := by
    filter_upwards [hU₁.mem_nhds hx₁] with z hz
    have hcz : ∀ p q : Fin 4, ContDiffAt ℝ 3 (fun w => h₁ w p q) z :=
      fun p q => (hc₁ p q).contDiffAt (hU₁.mem_nhds hz)
    have hdz : ∀ p q : Fin 4, DifferentiableAt ℝ (fun w => h₁ w p q) z :=
      fun p q => (hcz p q).differentiableAt (by norm_num)
    have huz : IsUnit (h₁ z).det := isUnit_iff_ne_zero.mpr (hdet₁ z hz)
    have dinvz : ∀ ρ : Fin 4, DifferentiableAt ℝ (fun w => (h₁ w)⁻¹ σ ρ) z :=
      fun ρ => differentiableAt_matrix_inv_entry4 hdz huz σ ρ
    have d1z : ∀ u p q : Fin 4, DifferentiableAt ℝ (pderiv4 u (fun w => h₁ w p q)) z :=
      fun u p q => (contDiffAt_pderiv4 (n := 1) u (hcz p q) (by norm_num)).differentiableAt one_ne_zero
    unfold christoffel4
    rw [pderiv4_const_mul (DifferentiableAt.fun_sum fun ρ _ =>
        (dinvz ρ).fun_mul (((d1z μ ν ρ).fun_add (d1z ν μ ρ)).fun_sub (d1z ρ μ ν))) (1 / 2 : ℝ) α]
    congr 1
    rw [pderiv4_sum Finset.univ (fun ρ _ =>
        (dinvz ρ).fun_mul (((d1z μ ν ρ).fun_add (d1z ν μ ρ)).fun_sub (d1z ρ μ ν))) α]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [pderiv4_mul (dinvz ρ) (((d1z μ ν ρ).fun_add (d1z ν μ ρ)).fun_sub (d1z ρ μ ν)) α,
      pderiv4_sub ((d1z μ ν ρ).fun_add (d1z ν μ ρ)) (d1z ρ μ ν) α,
      pderiv4_add (d1z μ ν ρ) (d1z ν μ ρ) α]
  have hev₂ : pderiv4 α (fun z => christoffel4 h₂ z σ μ ν) =ᶠ[𝓝 x]
      fun z => (1 / 2 : ℝ) * ∑ ρ : Fin 4,
        (pderiv4 α (fun w => (h₂ w)⁻¹ σ ρ) z * C₂ ρ z + (h₂ z)⁻¹ σ ρ * DC₂ ρ z) := by
    filter_upwards [hU₂.mem_nhds hx₂] with z hz
    have hcz : ∀ p q : Fin 4, ContDiffAt ℝ 3 (fun w => h₂ w p q) z :=
      fun p q => (hc₂ p q).contDiffAt (hU₂.mem_nhds hz)
    have hdz : ∀ p q : Fin 4, DifferentiableAt ℝ (fun w => h₂ w p q) z :=
      fun p q => (hcz p q).differentiableAt (by norm_num)
    have huz : IsUnit (h₂ z).det := isUnit_iff_ne_zero.mpr (hdet₂ z hz)
    have dinvz : ∀ ρ : Fin 4, DifferentiableAt ℝ (fun w => (h₂ w)⁻¹ σ ρ) z :=
      fun ρ => differentiableAt_matrix_inv_entry4 hdz huz σ ρ
    have d1z : ∀ u p q : Fin 4, DifferentiableAt ℝ (pderiv4 u (fun w => h₂ w p q)) z :=
      fun u p q => (contDiffAt_pderiv4 (n := 1) u (hcz p q) (by norm_num)).differentiableAt one_ne_zero
    unfold christoffel4
    rw [pderiv4_const_mul (DifferentiableAt.fun_sum fun ρ _ =>
        (dinvz ρ).fun_mul (((d1z μ ν ρ).fun_add (d1z ν μ ρ)).fun_sub (d1z ρ μ ν))) (1 / 2 : ℝ) α]
    congr 1
    rw [pderiv4_sum Finset.univ (fun ρ _ =>
        (dinvz ρ).fun_mul (((d1z μ ν ρ).fun_add (d1z ν μ ρ)).fun_sub (d1z ρ μ ν))) α]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [pderiv4_mul (dinvz ρ) (((d1z μ ν ρ).fun_add (d1z ν μ ρ)).fun_sub (d1z ρ μ ν)) α,
      pderiv4_sub ((d1z μ ν ρ).fun_add (d1z ν μ ρ)) (d1z ρ μ ν) α,
      pderiv4_add (d1z μ ν ρ) (d1z ν μ ρ) α]
  have dC₁ : ∀ ρ : Fin 4, DifferentiableAt ℝ (C₁ ρ) x :=
    fun ρ => ((d1_1 μ ν ρ).fun_add (d1_1 ν μ ρ)).fun_sub (d1_1 ρ μ ν)
  have dC₂ : ∀ ρ : Fin 4, DifferentiableAt ℝ (C₂ ρ) x :=
    fun ρ => ((d1_2 μ ν ρ).fun_add (d1_2 ν μ ρ)).fun_sub (d1_2 ρ μ ν)
  have dDC₁ : ∀ ρ : Fin 4, DifferentiableAt ℝ (DC₁ ρ) x :=
    fun ρ => ((d2_1 μ ν ρ).fun_add (d2_1 ν μ ρ)).fun_sub (d2_1 ρ μ ν)
  have dDC₂ : ∀ ρ : Fin 4, DifferentiableAt ℝ (DC₂ ρ) x :=
    fun ρ => ((d2_2 μ ν ρ).fun_add (d2_2 ν μ ρ)).fun_sub (d2_2 ρ μ ν)
  rw [pderiv4_eq_of_eventuallyEq hev₁ β, pderiv4_eq_of_eventuallyEq hev₂ β,
    pderiv4_const_mul (DifferentiableAt.fun_sum fun ρ _ =>
      ((dpinv₁ ρ).fun_mul (dC₁ ρ)).fun_add ((dinv₁ ρ).fun_mul (dDC₁ ρ))) (1 / 2 : ℝ) β,
    pderiv4_const_mul (DifferentiableAt.fun_sum fun ρ _ =>
      ((dpinv₂ ρ).fun_mul (dC₂ ρ)).fun_add ((dinv₂ ρ).fun_mul (dDC₂ ρ))) (1 / 2 : ℝ) β]
  congr 1
  rw [pderiv4_sum Finset.univ (fun ρ _ =>
      ((dpinv₁ ρ).fun_mul (dC₁ ρ)).fun_add ((dinv₁ ρ).fun_mul (dDC₁ ρ))) β,
    pderiv4_sum Finset.univ (fun ρ _ =>
      ((dpinv₂ ρ).fun_mul (dC₂ ρ)).fun_add ((dinv₂ ρ).fun_mul (dDC₂ ρ))) β]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [pderiv4_add ((dpinv₁ ρ).fun_mul (dC₁ ρ)) ((dinv₁ ρ).fun_mul (dDC₁ ρ)) β,
    pderiv4_add ((dpinv₂ ρ).fun_mul (dC₂ ρ)) ((dinv₂ ρ).fun_mul (dDC₂ ρ)) β,
    pderiv4_mul (dpinv₁ ρ) (dC₁ ρ) β, pderiv4_mul (dpinv₂ ρ) (dC₂ ρ) β,
    pderiv4_mul (dinv₁ ρ) (dDC₁ ρ) β, pderiv4_mul (dinv₂ ρ) (dDC₂ ρ) β]
  have hC_eq : C₁ ρ x = C₂ ρ x := by
    dsimp [C₁, C₂]; rw [hjet.1.2.1 μ ν ρ, hjet.1.2.1 ν μ ρ, hjet.1.2.1 ρ μ ν]
  have hDC_eq : DC₁ ρ x = DC₂ ρ x := by
    dsimp [DC₁, DC₂]; rw [hjet.1.2.2 α μ ν ρ, hjet.1.2.2 α ν μ ρ, hjet.1.2.2 α ρ μ ν]
  have hpC_eq : pderiv4 β (C₁ ρ) x = pderiv4 β (C₂ ρ) x := by
    dsimp [C₁, C₂]
    rw [pderiv4_sub ((d1_1 μ ν ρ).fun_add (d1_1 ν μ ρ)) (d1_1 ρ μ ν) β,
      pderiv4_sub ((d1_2 μ ν ρ).fun_add (d1_2 ν μ ρ)) (d1_2 ρ μ ν) β,
      pderiv4_add (d1_1 μ ν ρ) (d1_1 ν μ ρ) β,
      pderiv4_add (d1_2 μ ν ρ) (d1_2 ν μ ρ) β,
      hjet.1.2.2 β μ ν ρ, hjet.1.2.2 β ν μ ρ, hjet.1.2.2 β ρ μ ν]
  have hpDC_eq : pderiv4 β (DC₁ ρ) x = pderiv4 β (DC₂ ρ) x := by
    dsimp [DC₁, DC₂]
    rw [pderiv4_sub ((d2_1 μ ν ρ).fun_add (d2_1 ν μ ρ)) (d2_1 ρ μ ν) β,
      pderiv4_sub ((d2_2 μ ν ρ).fun_add (d2_2 ν μ ρ)) (d2_2 ρ μ ν) β,
      pderiv4_add (d2_1 μ ν ρ) (d2_1 ν μ ρ) β,
      pderiv4_add (d2_2 μ ν ρ) (d2_2 ν μ ρ) β,
      hjet.2 β α μ ν ρ, hjet.2 β α ν μ ρ, hjet.2 β α ρ μ ν]
  rw [pderiv4_two_inv_eq_of_jet3_eq hU₁ hU₂ hx₁ hx₂ hc₁_2 hc₂_2 hdet₁ hdet₂ hjet.1 β α σ ρ,
    pderiv4_inv_eq_of_jet2_eq hd₁ hd₂ (hdet₁ x hx₁) hjet.1 α σ ρ,
    pderiv4_inv_eq_of_jet2_eq hd₁ hd₂ (hdet₁ x hx₁) hjet.1 β σ ρ,
    hjet.1.1, hC_eq, hDC_eq, hpC_eq, hpDC_eq]

private lemma contDiffAt_christoffel4_of_c3 {h : Sym2Field4} {U : Set Vec4} {x : Vec4}
    (hU : IsOpen U) (hx : x ∈ U)
    (hc : ∀ p q : Fin 4, ContDiffOn ℝ 3 (fun z => h z p q) U)
    (hdet : ∀ z ∈ U, (h z).det ≠ 0) (σ μ ν : Fin 4) :
    ContDiffAt ℝ 2 (fun z => christoffel4 h z σ μ ν) x := by
  have hca : ∀ a b : Fin 4, ContDiffAt ℝ 3 (fun z => h z a b) x :=
    fun a b => (hc a b).contDiffAt (hU.mem_nhds hx)
  have hdg : ∀ u a b : Fin 4, ContDiffAt ℝ 2 (pderiv4 u (fun z => h z a b)) x :=
    fun u a b => contDiffAt_pderiv4 (n := 2) u (hca a b) (by norm_num)
  unfold christoffel4
  refine contDiffAt_const.mul (ContDiffAt.sum fun ρ _ => ?_)
  exact (contDiffAt_matrix_inv_entry4 (n := 2)
    (fun a b => (hca a b).of_le (by norm_num)) (hdet x hx) σ ρ).mul
    (((hdg μ ν ρ).add (hdg ν μ ρ)).sub (hdg ρ μ ν))

lemma pderiv4_ricci4_eq_of_jet3_eq {h₁ h₂ : Sym2Field4} {U₁ U₂ : Set Vec4} {x : Vec4}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hx₁ : x ∈ U₁) (hx₂ : x ∈ U₂)
    (hc₁ : ∀ p q : Fin 4, ContDiffOn ℝ 3 (fun z => h₁ z p q) U₁)
    (hc₂ : ∀ p q : Fin 4, ContDiffOn ℝ 3 (fun z => h₂ z p q) U₂)
    (hdet₁ : ∀ z ∈ U₁, (h₁ z).det ≠ 0) (hdet₂ : ∀ z ∈ U₂, (h₂ z).det ≠ 0)
    (hjet : MetricJet3EqAt4 h₁ h₂ x) (α μ ν : Fin 4) :
    pderiv4 α (fun z => ricci4 h₁ z μ ν) x = pderiv4 α (fun z => ricci4 h₂ z μ ν) x := by
  have hch₁ : ∀ σ a b : Fin 4, ContDiffAt ℝ 2 (fun z => christoffel4 h₁ z σ a b) x :=
    fun σ a b => contDiffAt_christoffel4_of_c3 hU₁ hx₁ hc₁ hdet₁ σ a b
  have hch₂ : ∀ σ a b : Fin 4, ContDiffAt ℝ 2 (fun z => christoffel4 h₂ z σ a b) x :=
    fun σ a b => contDiffAt_christoffel4_of_c3 hU₂ hx₂ hc₂ hdet₂ σ a b
  have hdch₁ : ∀ σ a b : Fin 4, DifferentiableAt ℝ (fun z => christoffel4 h₁ z σ a b) x :=
    fun σ a b => (hch₁ σ a b).differentiableAt (by norm_num)
  have hdch₂ : ∀ σ a b : Fin 4, DifferentiableAt ℝ (fun z => christoffel4 h₂ z σ a b) x :=
    fun σ a b => (hch₂ σ a b).differentiableAt (by norm_num)
  have hdp₁ : ∀ u σ a b : Fin 4,
      DifferentiableAt ℝ (pderiv4 u (fun z => christoffel4 h₁ z σ a b)) x :=
    fun u σ a b =>
      (contDiffAt_pderiv4 (n := 1) u (hch₁ σ a b) (by norm_num)).differentiableAt one_ne_zero
  have hdp₂ : ∀ u σ a b : Fin 4,
      DifferentiableAt ℝ (pderiv4 u (fun z => christoffel4 h₂ z σ a b)) x :=
    fun u σ a b =>
      (contDiffAt_pderiv4 (n := 1) u (hch₂ σ a b) (by norm_num)).differentiableAt one_ne_zero
  have hca₁ : ∀ p q : Fin 4, ContDiffAt ℝ 2 (fun z => h₁ z p q) x :=
    fun p q => ((hc₁ p q).contDiffAt (hU₁.mem_nhds hx₁)).of_le (by norm_num)
  have hca₂ : ∀ p q : Fin 4, ContDiffAt ℝ 2 (fun z => h₂ z p q) x :=
    fun p q => ((hc₂ p q).contDiffAt (hU₂.mem_nhds hx₂)).of_le (by norm_num)
  unfold ricci4 riemann4
  rw [pderiv4_sum Finset.univ (fun σ _ =>
      (((hdp₁ σ σ ν μ).fun_sub (hdp₁ ν σ σ μ)).fun_add (DifferentiableAt.fun_sum fun lam _ =>
        ((hdch₁ σ σ lam).fun_mul (hdch₁ lam ν μ)).fun_sub ((hdch₁ σ ν lam).fun_mul (hdch₁ lam σ μ))))) α,
    pderiv4_sum Finset.univ (fun σ _ =>
      (((hdp₂ σ σ ν μ).fun_sub (hdp₂ ν σ σ μ)).fun_add (DifferentiableAt.fun_sum fun lam _ =>
        ((hdch₂ σ σ lam).fun_mul (hdch₂ lam ν μ)).fun_sub ((hdch₂ σ ν lam).fun_mul (hdch₂ lam σ μ))))) α]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [pderiv4_add ((hdp₁ σ σ ν μ).fun_sub (hdp₁ ν σ σ μ)) (DifferentiableAt.fun_sum fun lam _ =>
        ((hdch₁ σ σ lam).fun_mul (hdch₁ lam ν μ)).fun_sub ((hdch₁ σ ν lam).fun_mul (hdch₁ lam σ μ))) α,
    pderiv4_add ((hdp₂ σ σ ν μ).fun_sub (hdp₂ ν σ σ μ)) (DifferentiableAt.fun_sum fun lam _ =>
        ((hdch₂ σ σ lam).fun_mul (hdch₂ lam ν μ)).fun_sub ((hdch₂ σ ν lam).fun_mul (hdch₂ lam σ μ))) α,
    pderiv4_sub (hdp₁ σ σ ν μ) (hdp₁ ν σ σ μ) α,
    pderiv4_sub (hdp₂ σ σ ν μ) (hdp₂ ν σ σ μ) α,
    pderiv4_two_christoffel4_eq_of_jet3_eq hU₁ hU₂ hx₁ hx₂ hc₁ hc₂ hdet₁ hdet₂ hjet α σ σ ν μ,
    pderiv4_two_christoffel4_eq_of_jet3_eq hU₁ hU₂ hx₁ hx₂ hc₁ hc₂ hdet₁ hdet₂ hjet α ν σ σ μ]
  congr 1
  rw [pderiv4_sum Finset.univ (fun lam _ =>
      ((hdch₁ σ σ lam).fun_mul (hdch₁ lam ν μ)).fun_sub ((hdch₁ σ ν lam).fun_mul (hdch₁ lam σ μ))) α,
    pderiv4_sum Finset.univ (fun lam _ =>
      ((hdch₂ σ σ lam).fun_mul (hdch₂ lam ν μ)).fun_sub ((hdch₂ σ ν lam).fun_mul (hdch₂ lam σ μ))) α]
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [pderiv4_sub ((hdch₁ σ σ lam).fun_mul (hdch₁ lam ν μ)) ((hdch₁ σ ν lam).fun_mul (hdch₁ lam σ μ)) α,
    pderiv4_sub ((hdch₂ σ σ lam).fun_mul (hdch₂ lam ν μ)) ((hdch₂ σ ν lam).fun_mul (hdch₂ lam σ μ)) α,
    pderiv4_mul (hdch₁ σ σ lam) (hdch₁ lam ν μ) α,
    pderiv4_mul (hdch₂ σ σ lam) (hdch₂ lam ν μ) α,
    pderiv4_mul (hdch₁ σ ν lam) (hdch₁ lam σ μ) α,
    pderiv4_mul (hdch₂ σ ν lam) (hdch₂ lam σ μ) α]
  simp_rw [pderiv4_christoffel4_eq_of_jet2_eq hca₁ hca₂ (hdet₁ x hx₁) hjet.1,
    christoffel4_eq_of_jet2_eq hjet.1]

lemma covDerivRicci4_eq_of_jet3_eq {h₁ h₂ : Sym2Field4} {U₁ U₂ : Set Vec4} {x : Vec4}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hx₁ : x ∈ U₁) (hx₂ : x ∈ U₂)
    (hc₁ : ∀ p q : Fin 4, ContDiffOn ℝ 3 (fun z => h₁ z p q) U₁)
    (hc₂ : ∀ p q : Fin 4, ContDiffOn ℝ 3 (fun z => h₂ z p q) U₂)
    (hdet₁ : ∀ z ∈ U₁, (h₁ z).det ≠ 0) (hdet₂ : ∀ z ∈ U₂, (h₂ z).det ≠ 0)
    (hjet : MetricJet3EqAt4 h₁ h₂ x) (α μ ν : Fin 4) :
    covDerivRicci4 h₁ x α μ ν = covDerivRicci4 h₂ x α μ ν := by
  have hca₁ : ∀ p q : Fin 4, ContDiffAt ℝ 2 (fun z => h₁ z p q) x :=
    fun p q => ((hc₁ p q).contDiffAt (hU₁.mem_nhds hx₁)).of_le (by norm_num)
  have hca₂ : ∀ p q : Fin 4, ContDiffAt ℝ 2 (fun z => h₂ z p q) x :=
    fun p q => ((hc₂ p q).contDiffAt (hU₂.mem_nhds hx₂)).of_le (by norm_num)
  unfold covDerivRicci4
  rw [pderiv4_ricci4_eq_of_jet3_eq hU₁ hU₂ hx₁ hx₂ hc₁ hc₂ hdet₁ hdet₂ hjet α μ ν]
  simp_rw [christoffel4_eq_of_jet2_eq hjet.1,
    ricci4_eq_of_jet2_eq hca₁ hca₂ (hdet₁ x hx₁) hjet.1]

/-! ### 3. Symmetry of `ricci4` (`C^2`) and finite-regularity (`C^3`) twice-contracted Bianchi -/

private lemma christoffel4_trace_eq_half_inv_dmetric {h : Sym2Field4} {U : Set Vec4}
    (hU : IsOpen U) (hsy : ∀ z ∈ U, (h z).IsSymm) {x : Vec4} (hx : x ∈ U) (μ : Fin 4) :
    (∑ σ : Fin 4, christoffel4 h x σ σ μ) =
      (1 / 2 : ℝ) * ∑ σ : Fin 4, ∑ ρ : Fin 4,
        (h x)⁻¹ σ ρ * pderiv4 μ (fun z => h z ρ σ) x := by
  have hinv_symm : ∀ σ ρ : Fin 4, (h x)⁻¹ ρ σ = (h x)⁻¹ σ ρ :=
    fun σ ρ => ((hsy x hx).inv).apply σ ρ
  have hp_symm : ∀ a b c : Fin 4,
      pderiv4 a (fun z => h z b c) x = pderiv4 a (fun z => h z c b) x := by
    intro a b c
    refine pderiv4_eq_of_eventuallyEq ?_ a
    filter_upwards [hU.mem_nhds hx] with z hz
    exact (hsy z hz).apply c b
  have hskew : (∑ σ : Fin 4, ∑ ρ : Fin 4,
      (h x)⁻¹ σ ρ * (pderiv4 σ (fun z => h z ρ μ) x - pderiv4 ρ (fun z => h z σ μ) x)) = 0 := by
    set S := ∑ σ : Fin 4, ∑ ρ : Fin 4,
      (h x)⁻¹ σ ρ * (pderiv4 σ (fun z => h z ρ μ) x - pderiv4 ρ (fun z => h z σ μ) x)
    have hswap : S = -S := by
      calc
        S = ∑ ρ : Fin 4, ∑ σ : Fin 4,
            (h x)⁻¹ σ ρ * (pderiv4 σ (fun z => h z ρ μ) x - pderiv4 ρ (fun z => h z σ μ) x) :=
          Finset.sum_comm
        _ = ∑ σ : Fin 4, ∑ ρ : Fin 4,
            (h x)⁻¹ ρ σ * (pderiv4 ρ (fun z => h z σ μ) x - pderiv4 σ (fun z => h z ρ μ) x) :=
          rfl
        _ = -S := by
          dsimp [S]
          simp_rw [← Finset.sum_neg_distrib, hinv_symm]
          refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ρ _ => by ring
    linarith
  unfold christoffel4
  rw [← Finset.mul_sum]
  congr 1
  have hnorm : (∑ σ : Fin 4, ∑ ρ : Fin 4,
      (h x)⁻¹ σ ρ * (pderiv4 σ (fun z => h z μ ρ) x + pderiv4 μ (fun z => h z σ ρ) x -
        pderiv4 ρ (fun z => h z σ μ) x)) =
      (∑ σ : Fin 4, ∑ ρ : Fin 4,
        (h x)⁻¹ σ ρ * (pderiv4 σ (fun z => h z ρ μ) x + pderiv4 μ (fun z => h z ρ σ) x -
          pderiv4 ρ (fun z => h z σ μ) x)) := by
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ρ _ => ?_
    rw [hp_symm σ μ ρ, hp_symm μ σ ρ]
  rw [hnorm]
  have hsplit : (∑ σ : Fin 4, ∑ ρ : Fin 4,
      (h x)⁻¹ σ ρ * (pderiv4 σ (fun z => h z ρ μ) x + pderiv4 μ (fun z => h z ρ σ) x -
        pderiv4 ρ (fun z => h z σ μ) x)) =
      (∑ σ : Fin 4, ∑ ρ : Fin 4, (h x)⁻¹ σ ρ * pderiv4 μ (fun z => h z ρ σ) x) +
      (∑ σ : Fin 4, ∑ ρ : Fin 4,
        (h x)⁻¹ σ ρ * (pderiv4 σ (fun z => h z ρ μ) x - pderiv4 ρ (fun z => h z σ μ) x)) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ρ _ => by ring
  rw [hsplit, hskew, add_zero]

/-- Symmetry of `ricci4 h x μ ν = ricci4 h x ν μ` for any `C^2` symmetric nondegenerate metric. -/
lemma ricci4_symm_on {h : Sym2Field4} {U : Set Vec4}
    (hU : IsOpen U)
    (hc : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun z => h z p q) U)
    (hsy : ∀ z ∈ U, (h z).IsSymm)
    (hdet : ∀ z ∈ U, (h z).det ≠ 0)
    {x : Vec4} (hx : x ∈ U) (μ ν : Fin 4) :
    ricci4 h x μ ν = ricci4 h x ν μ := by
  have hca : ∀ p q : Fin 4, ContDiffAt ℝ 2 (fun z => h z p q) x :=
    fun p q => (hc p q).contDiffAt (hU.mem_nhds hx)
  have hd : ∀ p q : Fin 4, DifferentiableAt ℝ (fun z => h z p q) x :=
    fun p q => (hca p q).differentiableAt (by norm_num)
  have hu : IsUnit (h x).det := isUnit_iff_ne_zero.mpr (hdet x hx)
  have dinv : ∀ a b : Fin 4, DifferentiableAt ℝ (fun z => (h z)⁻¹ a b) x :=
    fun a b => differentiableAt_matrix_inv_entry4 hd hu a b
  have dpd : ∀ u a b : Fin 4, DifferentiableAt ℝ (pderiv4 u (fun z => h z a b)) x :=
    fun u a b => (contDiffAt_pderiv4 (n := 1) u (hca a b) (by norm_num)).differentiableAt one_ne_zero
  have dch : ∀ σ a b : Fin 4, DifferentiableAt ℝ (fun z => christoffel4 h z σ a b) x :=
    fun σ a b => differentiableAt_christoffel4_on hU hc hx hu σ a b
  have hterm1 : ∀ σ : Fin 4,
      pderiv4 σ (fun z => christoffel4 h z σ ν μ) x =
        pderiv4 σ (fun z => christoffel4 h z σ μ ν) x := by
    intro σ
    refine pderiv4_eq_of_eventuallyEq ?_ σ
    filter_upwards [hU.mem_nhds hx] with z hz
    exact christoffel4_symm_on hU hsy hz σ ν μ
  have htrace_deriv : ∀ a b : Fin 4,
      (∑ σ : Fin 4, pderiv4 b (fun z => christoffel4 h z σ σ a) x) =
        (1 / 2 : ℝ) * ∑ σ : Fin 4, ∑ ρ : Fin 4,
          ((- ∑ p : Fin 4, ∑ q : Fin 4,
              (h x)⁻¹ σ p * pderiv4 b (fun z => h z p q) x * (h x)⁻¹ q ρ) *
            pderiv4 a (fun z => h z ρ σ) x +
            (h x)⁻¹ σ ρ * pderiv4 b (pderiv4 a (fun z => h z ρ σ)) x) := by
    intro a b
    rw [← pderiv4_sum Finset.univ (fun σ _ => dch σ σ a) b]
    have hev : (fun z => ∑ σ : Fin 4, christoffel4 h z σ σ a) =ᶠ[𝓝 x]
        fun z => (1 / 2 : ℝ) * ∑ σ : Fin 4, ∑ ρ : Fin 4,
          (h z)⁻¹ σ ρ * pderiv4 a (fun w => h w ρ σ) z := by
      filter_upwards [hU.mem_nhds hx] with z hz
      exact christoffel4_trace_eq_half_inv_dmetric hU hsy hz a
    rw [pderiv4_eq_of_eventuallyEq hev b,
      pderiv4_const_mul (DifferentiableAt.fun_sum fun σ _ =>
        DifferentiableAt.fun_sum fun ρ _ => (dinv σ ρ).fun_mul (dpd a ρ σ)) (1 / 2 : ℝ) b]
    congr 1
    rw [pderiv4_sum Finset.univ (fun σ _ =>
      DifferentiableAt.fun_sum fun ρ _ => (dinv σ ρ).fun_mul (dpd a ρ σ)) b]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [pderiv4_sum Finset.univ (fun ρ _ => (dinv σ ρ).fun_mul (dpd a ρ σ)) b]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [pderiv4_mul (dinv σ ρ) (dpd a ρ σ) b, pderiv4_matrix_inv_entry4 hu hd b σ ρ]
  have hterm2 : (∑ σ : Fin 4, pderiv4 ν (fun z => christoffel4 h z σ σ μ) x) =
      (∑ σ : Fin 4, pderiv4 μ (fun z => christoffel4 h z σ σ ν) x) := by
    rw [htrace_deriv μ ν, htrace_deriv ν μ]
    congr 1
    simp_rw [Finset.sum_add_distrib]
    congr 1
    · simp_rw [neg_mul, Finset.sum_neg_distrib]
      congr 1
      simp_rw [Finset.sum_mul]
      have hpull_p : ∀ F : Fin 4 → Fin 4 → Fin 4 → ℝ,
          (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, F a b c) =
            (∑ c : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, F a b c) := fun F =>
        (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
      calc
        (∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
            (h x)⁻¹ σ p * pderiv4 ν (fun z => h z p q) x * (h x)⁻¹ q ρ *
              pderiv4 μ (fun z => h z ρ σ) x)
          = ∑ p : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ q : Fin 4,
              (h x)⁻¹ σ p * pderiv4 ν (fun z => h z p q) x * (h x)⁻¹ q ρ *
                pderiv4 μ (fun z => h z ρ σ) x :=
              hpull_p (fun σ ρ p => ∑ q : Fin 4,
                (h x)⁻¹ σ p * pderiv4 ν (fun z => h z p q) x * (h x)⁻¹ q ρ *
                  pderiv4 μ (fun z => h z ρ σ) x)
        _ = ∑ p : Fin 4, ∑ q : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4,
              (h x)⁻¹ σ p * pderiv4 ν (fun z => h z p q) x * (h x)⁻¹ q ρ *
                pderiv4 μ (fun z => h z ρ σ) x :=
              Finset.sum_congr rfl fun p _ => hpull_p (fun σ ρ q =>
                (h x)⁻¹ σ p * pderiv4 ν (fun z => h z p q) x * (h x)⁻¹ q ρ *
                  pderiv4 μ (fun z => h z ρ σ) x)
        _ = ∑ q : Fin 4, ∑ p : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
              (h x)⁻¹ σ p * pderiv4 ν (fun z => h z p q) x * (h x)⁻¹ q ρ *
                pderiv4 μ (fun z => h z ρ σ) x :=
              Finset.sum_comm.trans (Finset.sum_congr rfl fun q _ =>
                Finset.sum_congr rfl fun p _ => Finset.sum_comm)
        _ = ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
              (h x)⁻¹ σ p * pderiv4 μ (fun z => h z p q) x * (h x)⁻¹ q ρ *
                pderiv4 ν (fun z => h z ρ σ) x := by
              refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ =>
                Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => ?_
              have hi1 : (h x)⁻¹ q ρ = (h x)⁻¹ ρ q := (hsy x hx).inv.apply ρ q
              have hi2 : (h x)⁻¹ σ p = (h x)⁻¹ p σ := (hsy x hx).inv.apply p σ
              rw [hi1, hi2]; ring
    · refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ρ _ => ?_
      rw [pderiv4_comm ν μ (hca ρ σ)]
  have hterm3 : (∑ σ : Fin 4, ∑ lam : Fin 4,
      christoffel4 h x σ σ lam * christoffel4 h x lam ν μ) =
      (∑ σ : Fin 4, ∑ lam : Fin 4,
        christoffel4 h x σ σ lam * christoffel4 h x lam μ ν) := by
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun lam _ => ?_
    rw [christoffel4_symm_on hU hsy hx lam ν μ]
  have hterm4 : (∑ σ : Fin 4, ∑ lam : Fin 4,
      christoffel4 h x σ ν lam * christoffel4 h x lam σ μ) =
      (∑ σ : Fin 4, ∑ lam : Fin 4,
        christoffel4 h x σ μ lam * christoffel4 h x lam σ ν) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun lam _ => ?_
    rw [christoffel4_symm_on hU hsy hx lam ν σ, christoffel4_symm_on hU hsy hx σ lam μ]
    ring
  unfold ricci4 riemann4
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hs1 : (∑ σ : Fin 4, pderiv4 σ (fun z => christoffel4 h z σ ν μ) x) =
      (∑ σ : Fin 4, pderiv4 σ (fun z => christoffel4 h z σ μ ν) x) :=
    Finset.sum_congr rfl fun σ _ => hterm1 σ
  rw [hs1, hterm2, hterm3, hterm4]

/-- Degree-3 Taylor polynomial of `f : Vec4 → ℝ` around `x`. -/
private def taylorJet3_4 (f : Vec4 → ℝ) (x w : Vec4) : ℝ :=
  f x +
    (∑ i : Fin 4, pderiv4 i f x * (w i - x i)) +
    (1 / 2 : ℝ) * (∑ i : Fin 4, ∑ j : Fin 4,
      pderiv4 i (pderiv4 j f) x * (w i - x i) * (w j - x j)) +
    (1 / 6 : ℝ) * (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
      pderiv4 i (pderiv4 j (pderiv4 k f)) x * (w i - x i) * (w j - x j) * (w k - x k))

private lemma contDiff_taylorJet3_4 (f : Vec4 → ℝ) (x : Vec4) :
    ContDiff ℝ (⊤ : ℕ∞) (taylorJet3_4 f x) := by
  unfold taylorJet3_4
  have hd : ∀ i : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun w : Vec4 => w i - x i) :=
    fun i => (contDiff_coord4 i).sub contDiff_const
  refine (((contDiff_const.add (ContDiff.sum fun i _ => contDiff_const.mul (hd i))).add
    (contDiff_const.mul (ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
      (contDiff_const.mul (hd i)).mul (hd j)))).add
    (contDiff_const.mul (ContDiff.sum fun i _ => ContDiff.sum fun j _ => ContDiff.sum fun k _ =>
      ((contDiff_const.mul (hd i)).mul (hd j)).mul (hd k))))

private lemma pderiv4_sub_coord (a i : Fin 4) (x w : Vec4) :
    pderiv4 a (fun z : Vec4 => z i - x i) w = if a = i then 1 else 0 := by
  have hd : DifferentiableAt ℝ (fun z : Vec4 => z i) w := differentiableAt_coord4 i w
  have hc : DifferentiableAt ℝ (fun _ : Vec4 => x i) w := differentiableAt_const (x i)
  rw [pderiv4_sub hd hc a, pderiv4_const, sub_zero, pderiv4_coord a i w]
  fin_cases a <;> fin_cases i <;> rfl

private lemma pderiv3_symm_on {f : Vec4 → ℝ} {U : Set Vec4}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 3 f U) {x : Vec4} (hx : x ∈ U) (i j k : Fin 4) :
    pderiv4 i (pderiv4 j (pderiv4 k f)) x = pderiv4 j (pderiv4 i (pderiv4 k f)) x ∧
    pderiv4 i (pderiv4 j (pderiv4 k f)) x = pderiv4 i (pderiv4 k (pderiv4 j f)) x := by
  have hfx : ContDiffAt ℝ 3 f x := (hf.contDiffAt (hU.mem_nhds hx))
  refine ⟨pderiv4_comm i j (contDiffAt_pderiv4 (n := 2) k hfx (by norm_num)), ?_⟩
  refine pderiv4_eq_of_eventuallyEq ?_ i
  filter_upwards [hU.mem_nhds hx] with z hz
  exact pderiv4_comm j k (((hf.contDiffAt (hU.mem_nhds hz)).of_le (by norm_num)))

private lemma taylorJet3_4_pderiv1 {f : Vec4 → ℝ} {U : Set Vec4}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 3 f U) {x : Vec4} (hx : x ∈ U) (a : Fin 4) (w : Vec4) :
    pderiv4 a (taylorJet3_4 f x) w =
      pderiv4 a f x +
        (∑ j : Fin 4, pderiv4 a (pderiv4 j f) x * (w j - x j)) +
        (1 / 2 : ℝ) * (∑ j : Fin 4, ∑ k : Fin 4,
          pderiv4 a (pderiv4 j (pderiv4 k f)) x * (w j - x j) * (w k - x k)) := by
  have hd : ∀ i : Fin 4, DifferentiableAt ℝ (fun z : Vec4 => z i - x i) w :=
    fun i => (differentiableAt_coord4 i w).fun_sub (differentiableAt_const (x i))
  have hfx2 : ContDiffAt ℝ 2 f x := ((hf.contDiffAt (hU.mem_nhds hx)).of_le (by norm_num))
  unfold taylorJet3_4
  have h01 : DifferentiableAt ℝ (fun z : Vec4 =>
      f x + ∑ i : Fin 4, pderiv4 i f x * (z i - x i)) w :=
    (differentiableAt_const _).fun_add (DifferentiableAt.fun_sum fun i _ =>
      (hd i).const_mul _)
  have h2 : DifferentiableAt ℝ (fun z : Vec4 =>
      (1 / 2 : ℝ) * ∑ i : Fin 4, ∑ j : Fin 4,
        pderiv4 i (pderiv4 j f) x * (z i - x i) * (z j - x j)) w :=
    (DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
      ((hd i).const_mul _).fun_mul (hd j)).const_mul _
  have h3 : DifferentiableAt ℝ (fun z : Vec4 =>
      (1 / 6 : ℝ) * ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
        pderiv4 i (pderiv4 j (pderiv4 k f)) x * (z i - x i) * (z j - x j) * (z k - x k)) w :=
    (DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
      DifferentiableAt.fun_sum fun k _ =>
        (((hd i).const_mul _).fun_mul (hd j)).fun_mul (hd k)).const_mul _
  rw [pderiv4_add (h01.fun_add h2) h3 a, pderiv4_add h01 h2 a,
    pderiv4_add (differentiableAt_const _)
      (DifferentiableAt.fun_sum fun i _ => (hd i).const_mul _) a,
    pderiv4_const, zero_add]
  have hs1 : pderiv4 a (fun z : Vec4 => ∑ i : Fin 4, pderiv4 i f x * (z i - x i)) w =
      pderiv4 a f x := by
    rw [pderiv4_sum Finset.univ (fun i _ => (hd i).const_mul _) a]
    simp_rw [pderiv4_const_mul (hd _) _ a, pderiv4_sub_coord]
    simp [Fin.sum_univ_four]
  have hs2 : pderiv4 a (fun z : Vec4 =>
      (1 / 2 : ℝ) * ∑ i : Fin 4, ∑ j : Fin 4,
        pderiv4 i (pderiv4 j f) x * (z i - x i) * (z j - x j)) w =
      ∑ j : Fin 4, pderiv4 a (pderiv4 j f) x * (w j - x j) := by
    rw [pderiv4_const_mul (DifferentiableAt.fun_sum fun i _ =>
      DifferentiableAt.fun_sum fun j _ => ((hd i).const_mul _).fun_mul (hd j)) (1 / 2 : ℝ) a,
      pderiv4_sum Finset.univ (fun i _ =>
        DifferentiableAt.fun_sum fun j _ => ((hd i).const_mul _).fun_mul (hd j)) a]
    have hinner : ∀ i : Fin 4,
        pderiv4 a (fun z : Vec4 => ∑ j : Fin 4,
          pderiv4 i (pderiv4 j f) x * (z i - x i) * (z j - x j)) w =
        ∑ j : Fin 4, (pderiv4 i (pderiv4 j f) x * (if a = i then 1 else 0) * (w j - x j) +
          pderiv4 i (pderiv4 j f) x * (w i - x i) * (if a = j then 1 else 0)) := by
      intro i
      rw [pderiv4_sum Finset.univ (fun j _ => ((hd i).const_mul _).fun_mul (hd j)) a]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pderiv4_mul ((hd i).const_mul _) (hd j) a,
        pderiv4_const_mul (hd i) _ a, pderiv4_sub_coord, pderiv4_sub_coord]
    simp_rw [hinner, Finset.sum_add_distrib]
    have hleft : (∑ i : Fin 4, ∑ j : Fin 4,
        pderiv4 i (pderiv4 j f) x * (if a = i then 1 else 0) * (w j - x j)) =
        ∑ j : Fin 4, pderiv4 a (pderiv4 j f) x * (w j - x j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Fin.sum_univ_four]
    have hright : (∑ i : Fin 4, ∑ j : Fin 4,
        pderiv4 i (pderiv4 j f) x * (w i - x i) * (if a = j then 1 else 0)) =
        ∑ j : Fin 4, pderiv4 a (pderiv4 j f) x * (w j - x j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : (∑ j : Fin 4, pderiv4 i (pderiv4 j f) x * (w i - x i) * (if a = j then 1 else 0)) =
          pderiv4 i (pderiv4 a f) x * (w i - x i) := by
        simp [Fin.sum_univ_four]
      rw [h1, pderiv4_comm i a hfx2]
    rw [hleft, hright]; ring
  have hs3 : pderiv4 a (fun z : Vec4 =>
      (1 / 6 : ℝ) * ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
        pderiv4 i (pderiv4 j (pderiv4 k f)) x * (z i - x i) * (z j - x j) * (z k - x k)) w =
      (1 / 2 : ℝ) * ∑ j : Fin 4, ∑ k : Fin 4,
        pderiv4 a (pderiv4 j (pderiv4 k f)) x * (w j - x j) * (w k - x k) := by
    rw [pderiv4_const_mul (DifferentiableAt.fun_sum fun i _ =>
      DifferentiableAt.fun_sum fun j _ => DifferentiableAt.fun_sum fun k _ =>
        (((hd i).const_mul _).fun_mul (hd j)).fun_mul (hd k)) (1 / 6 : ℝ) a,
      pderiv4_sum Finset.univ (fun i _ =>
        DifferentiableAt.fun_sum fun j _ => DifferentiableAt.fun_sum fun k _ =>
          (((hd i).const_mul _).fun_mul (hd j)).fun_mul (hd k)) a]
    have hinner3 : ∀ i j k : Fin 4,
        pderiv4 a (fun z : Vec4 =>
          pderiv4 i (pderiv4 j (pderiv4 k f)) x * (z i - x i) * (z j - x j) * (z k - x k)) w =
        pderiv4 i (pderiv4 j (pderiv4 k f)) x * (if a = i then 1 else 0) * (w j - x j) * (w k - x k) +
        pderiv4 i (pderiv4 j (pderiv4 k f)) x * (w i - x i) * (if a = j then 1 else 0) * (w k - x k) +
        pderiv4 i (pderiv4 j (pderiv4 k f)) x * (w i - x i) * (w j - x j) * (if a = k then 1 else 0) := by
      intro i j k
      rw [pderiv4_mul (((hd i).const_mul _).fun_mul (hd j)) (hd k) a,
        pderiv4_mul ((hd i).const_mul _) (hd j) a,
        pderiv4_const_mul (hd i) _ a, pderiv4_sub_coord, pderiv4_sub_coord, pderiv4_sub_coord]
      ring
    have hsum_ij : ∀ i : Fin 4,
        pderiv4 a (fun z : Vec4 => ∑ j : Fin 4, ∑ k : Fin 4,
          pderiv4 i (pderiv4 j (pderiv4 k f)) x * (z i - x i) * (z j - x j) * (z k - x k)) w =
        ∑ j : Fin 4, ∑ k : Fin 4,
          (pderiv4 i (pderiv4 j (pderiv4 k f)) x * (if a = i then 1 else 0) * (w j - x j) * (w k - x k) +
           pderiv4 i (pderiv4 j (pderiv4 k f)) x * (w i - x i) * (if a = j then 1 else 0) * (w k - x k) +
           pderiv4 i (pderiv4 j (pderiv4 k f)) x * (w i - x i) * (w j - x j) * (if a = k then 1 else 0)) := by
      intro i
      rw [pderiv4_sum Finset.univ (fun j _ => DifferentiableAt.fun_sum fun k _ =>
        (((hd i).const_mul _).fun_mul (hd j)).fun_mul (hd k)) a]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pderiv4_sum Finset.univ (fun k _ =>
        (((hd i).const_mul _).fun_mul (hd j)).fun_mul (hd k)) a]
      exact Finset.sum_congr rfl fun k _ => hinner3 i j k
    simp_rw [hsum_ij, Finset.sum_add_distrib]
    set T := ∑ j : Fin 4, ∑ k : Fin 4,
      pderiv4 a (pderiv4 j (pderiv4 k f)) x * (w j - x j) * (w k - x k)
    have ht1 : (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
        pderiv4 i (pderiv4 j (pderiv4 k f)) x * (if a = i then 1 else 0) * (w j - x j) * (w k - x k)) = T := by
      dsimp [T]
      simp [Fin.sum_univ_four]
    have ht2 : (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
        pderiv4 i (pderiv4 j (pderiv4 k f)) x * (w i - x i) * (if a = j then 1 else 0) * (w k - x k)) = T := by
      dsimp [T]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hmid : (∑ j : Fin 4,
          pderiv4 i (pderiv4 j (pderiv4 k f)) x * (w i - x i) * (if a = j then 1 else 0) * (w k - x k)) =
          pderiv4 i (pderiv4 a (pderiv4 k f)) x * (w i - x i) * (w k - x k) := by
        simp [Fin.sum_univ_four]
      rw [hmid, (pderiv3_symm_on hU hf hx i a k).1]
    have ht3 : (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
        pderiv4 i (pderiv4 j (pderiv4 k f)) x * (w i - x i) * (w j - x j) * (if a = k then 1 else 0)) = T := by
      dsimp [T]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hend : (∑ k : Fin 4,
          pderiv4 i (pderiv4 j (pderiv4 k f)) x * (w i - x i) * (w j - x j) * (if a = k then 1 else 0)) =
          pderiv4 i (pderiv4 j (pderiv4 a f)) x * (w i - x i) * (w j - x j) := by
        simp [Fin.sum_univ_four]
      rw [hend, (pderiv3_symm_on hU hf hx i j a).2, (pderiv3_symm_on hU hf hx i a j).1]
    rw [ht1, ht2, ht3]; ring
  rw [hs1, hs2, hs3]

private lemma taylorJet3_4_pderiv2 {f : Vec4 → ℝ} {U : Set Vec4}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 3 f U) {x : Vec4} (hx : x ∈ U) (b a : Fin 4) (w : Vec4) :
    pderiv4 b (pderiv4 a (taylorJet3_4 f x)) w =
      pderiv4 b (pderiv4 a f) x +
        (∑ k : Fin 4, pderiv4 b (pderiv4 a (pderiv4 k f)) x * (w k - x k)) := by
  have hd : ∀ i : Fin 4, DifferentiableAt ℝ (fun z : Vec4 => z i - x i) w :=
    fun i => (differentiableAt_coord4 i w).fun_sub (differentiableAt_const (x i))
  have hfx2 : ContDiffAt ℝ 2 f x := ((hf.contDiffAt (hU.mem_nhds hx)).of_le (by norm_num))
  have heq : pderiv4 a (taylorJet3_4 f x) = fun z =>
      pderiv4 a f x +
        (∑ j : Fin 4, pderiv4 a (pderiv4 j f) x * (z j - x j)) +
        (1 / 2 : ℝ) * (∑ j : Fin 4, ∑ k : Fin 4,
          pderiv4 a (pderiv4 j (pderiv4 k f)) x * (z j - x j) * (z k - x k)) :=
    funext (taylorJet3_4_pderiv1 hU hf hx a)
  rw [heq]
  have h01 : DifferentiableAt ℝ (fun z : Vec4 =>
      pderiv4 a f x + ∑ j : Fin 4, pderiv4 a (pderiv4 j f) x * (z j - x j)) w :=
    (differentiableAt_const _).fun_add (DifferentiableAt.fun_sum fun j _ => (hd j).const_mul _)
  have h2 : DifferentiableAt ℝ (fun z : Vec4 =>
      (1 / 2 : ℝ) * ∑ j : Fin 4, ∑ k : Fin 4,
        pderiv4 a (pderiv4 j (pderiv4 k f)) x * (z j - x j) * (z k - x k)) w :=
    (DifferentiableAt.fun_sum fun j _ => DifferentiableAt.fun_sum fun k _ =>
      ((hd j).const_mul _).fun_mul (hd k)).const_mul _
  rw [pderiv4_add h01 h2 b,
    pderiv4_add (differentiableAt_const _)
      (DifferentiableAt.fun_sum fun j _ => (hd j).const_mul _) b,
    pderiv4_const, zero_add]
  have hs1 : pderiv4 b (fun z : Vec4 => ∑ j : Fin 4, pderiv4 a (pderiv4 j f) x * (z j - x j)) w =
      pderiv4 b (pderiv4 a f) x := by
    rw [pderiv4_sum Finset.univ (fun j _ => (hd j).const_mul _) b]
    simp_rw [pderiv4_const_mul (hd _) _ b, pderiv4_sub_coord]
    have h1 : (∑ j : Fin 4, pderiv4 a (pderiv4 j f) x * (if b = j then 1 else 0)) =
        pderiv4 a (pderiv4 b f) x := by
      simp [Fin.sum_univ_four]
    rw [h1, pderiv4_comm a b hfx2]
  have hs2 : pderiv4 b (fun z : Vec4 =>
      (1 / 2 : ℝ) * ∑ j : Fin 4, ∑ k : Fin 4,
        pderiv4 a (pderiv4 j (pderiv4 k f)) x * (z j - x j) * (z k - x k)) w =
      ∑ k : Fin 4, pderiv4 b (pderiv4 a (pderiv4 k f)) x * (w k - x k) := by
    rw [pderiv4_const_mul (DifferentiableAt.fun_sum fun j _ =>
      DifferentiableAt.fun_sum fun k _ => ((hd j).const_mul _).fun_mul (hd k)) (1 / 2 : ℝ) b,
      pderiv4_sum Finset.univ (fun j _ =>
        DifferentiableAt.fun_sum fun k _ => ((hd j).const_mul _).fun_mul (hd k)) b]
    have hinner : ∀ j : Fin 4,
        pderiv4 b (fun z : Vec4 => ∑ k : Fin 4,
          pderiv4 a (pderiv4 j (pderiv4 k f)) x * (z j - x j) * (z k - x k)) w =
        ∑ k : Fin 4, (pderiv4 a (pderiv4 j (pderiv4 k f)) x * (if b = j then 1 else 0) * (w k - x k) +
          pderiv4 a (pderiv4 j (pderiv4 k f)) x * (w j - x j) * (if b = k then 1 else 0)) := by
      intro j
      rw [pderiv4_sum Finset.univ (fun k _ => ((hd j).const_mul _).fun_mul (hd k)) b]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pderiv4_mul ((hd j).const_mul _) (hd k) b,
        pderiv4_const_mul (hd j) _ b, pderiv4_sub_coord, pderiv4_sub_coord]
    simp_rw [hinner, Finset.sum_add_distrib]
    have hl : (∑ j : Fin 4, ∑ k : Fin 4,
        pderiv4 a (pderiv4 j (pderiv4 k f)) x * (if b = j then 1 else 0) * (w k - x k)) =
        ∑ k : Fin 4, pderiv4 b (pderiv4 a (pderiv4 k f)) x * (w k - x k) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 : (∑ j : Fin 4, pderiv4 a (pderiv4 j (pderiv4 k f)) x * (if b = j then 1 else 0) * (w k - x k)) =
          pderiv4 a (pderiv4 b (pderiv4 k f)) x * (w k - x k) := by
        simp [Fin.sum_univ_four]
      rw [h1, (pderiv3_symm_on hU hf hx a b k).1]
    have hr : (∑ j : Fin 4, ∑ k : Fin 4,
        pderiv4 a (pderiv4 j (pderiv4 k f)) x * (w j - x j) * (if b = k then 1 else 0)) =
        ∑ k : Fin 4, pderiv4 b (pderiv4 a (pderiv4 k f)) x * (w k - x k) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : (∑ k : Fin 4, pderiv4 a (pderiv4 j (pderiv4 k f)) x * (w j - x j) * (if b = k then 1 else 0)) =
          pderiv4 a (pderiv4 j (pderiv4 b f)) x * (w j - x j) := by
        simp [Fin.sum_univ_four]
      rw [h1, (pderiv3_symm_on hU hf hx a j b).2, (pderiv3_symm_on hU hf hx a b j).1]
    rw [hl, hr]; ring
  rw [hs1, hs2]

private lemma taylorJet3_4_pderiv3 {f : Vec4 → ℝ} {U : Set Vec4}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 3 f U) {x : Vec4} (hx : x ∈ U)
    (c b a : Fin 4) (w : Vec4) :
    pderiv4 c (pderiv4 b (pderiv4 a (taylorJet3_4 f x))) w =
      pderiv4 c (pderiv4 b (pderiv4 a f)) x := by
  have hd : ∀ i : Fin 4, DifferentiableAt ℝ (fun z : Vec4 => z i - x i) w :=
    fun i => (differentiableAt_coord4 i w).fun_sub (differentiableAt_const (x i))
  have heq : pderiv4 b (pderiv4 a (taylorJet3_4 f x)) = fun z =>
      pderiv4 b (pderiv4 a f) x +
        (∑ k : Fin 4, pderiv4 b (pderiv4 a (pderiv4 k f)) x * (z k - x k)) :=
    funext (taylorJet3_4_pderiv2 hU hf hx b a)
  rw [heq, pderiv4_add (differentiableAt_const _)
      (DifferentiableAt.fun_sum fun k _ => (hd k).const_mul _) c,
    pderiv4_const, zero_add,
    pderiv4_sum Finset.univ (fun k _ => (hd k).const_mul _) c]
  simp_rw [pderiv4_const_mul (hd _) _ c, pderiv4_sub_coord]
  have h1 : (∑ k : Fin 4, pderiv4 b (pderiv4 a (pderiv4 k f)) x * (if c = k then 1 else 0)) =
      pderiv4 b (pderiv4 a (pderiv4 c f)) x := by
    simp [Fin.sum_univ_four]
  rw [h1, (pderiv3_symm_on hU hf hx b a c).2, (pderiv3_symm_on hU hf hx b c a).1]

/-- Symmetric degree-3 Taylor polynomial metric around `x`. -/
private def taylorMetric3_4 (h : Sym2Field4) (x : Vec4) : Sym2Field4 :=
  fun w => Matrix.of fun p q => taylorJet3_4 (fun z => h z p q) x w

private lemma metricJet3EqAt4_taylorMetric3_4 {h : Sym2Field4} {U : Set Vec4}
    (hU : IsOpen U) (hc : ∀ p q : Fin 4, ContDiffOn ℝ 3 (fun z => h z p q) U)
    {x : Vec4} (hx : x ∈ U) :
    MetricJet3EqAt4 h (taylorMetric3_4 h x) x := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · ext p q
    simp [taylorMetric3_4, taylorJet3_4]
  · intro a p q
    simp only [taylorMetric3_4, Matrix.of_apply]
    rw [taylorJet3_4_pderiv1 hU (hc p q) hx a x]
    simp
  · intro a b p q
    simp only [taylorMetric3_4, Matrix.of_apply]
    rw [taylorJet3_4_pderiv2 hU (hc p q) hx a b x]
    simp
  · intro a b c p q
    simp only [taylorMetric3_4, Matrix.of_apply]
    rw [taylorJet3_4_pderiv3 hU (hc p q) hx a b c x]

private lemma isSymm_taylorMetric3_4 {h : Sym2Field4} {U : Set Vec4}
    (hU : IsOpen U) (hsy : ∀ z ∈ U, (h z).IsSymm) {x : Vec4} (hx : x ∈ U) (w : Vec4) :
    (taylorMetric3_4 h x w).IsSymm := by
  have hev : ∀ p q : Fin 4, (fun z => h z q p) =ᶠ[𝓝 x] (fun z => h z p q) := by
    intro p q
    filter_upwards [hU.mem_nhds hx] with z hz
    exact (hsy z hz).apply p q
  have hp1 : ∀ i p q : Fin 4, pderiv4 i (fun z => h z q p) x = pderiv4 i (fun z => h z p q) x :=
    fun i p q => pderiv4_eq_of_eventuallyEq (hev p q) i
  have hp2 : ∀ i j p q : Fin 4,
      pderiv4 i (pderiv4 j (fun z => h z q p)) x = pderiv4 i (pderiv4 j (fun z => h z p q)) x := by
    intro i j p q
    refine pderiv4_eq_of_eventuallyEq ?_ i
    filter_upwards [hU.mem_nhds hx] with z hz
    have hevz : (fun u => h u q p) =ᶠ[𝓝 z] (fun u => h u p q) := by
      filter_upwards [hU.mem_nhds hz] with u hu using (hsy u hu).apply p q
    exact pderiv4_eq_of_eventuallyEq hevz j
  have hp3 : ∀ i j k p q : Fin 4,
      pderiv4 i (pderiv4 j (pderiv4 k (fun z => h z q p))) x =
        pderiv4 i (pderiv4 j (pderiv4 k (fun z => h z p q))) x := by
    intro i j k p q
    refine pderiv4_eq_of_eventuallyEq ?_ i
    filter_upwards [hU.mem_nhds hx] with z hz
    refine pderiv4_eq_of_eventuallyEq ?_ j
    filter_upwards [hU.mem_nhds hz] with y hy
    have hevy : (fun u => h u q p) =ᶠ[𝓝 y] (fun u => h u p q) := by
      filter_upwards [hU.mem_nhds hy] with u hu using (hsy u hu).apply p q
    exact pderiv4_eq_of_eventuallyEq hevy k
  ext p q
  simp only [Matrix.transpose_apply, taylorMetric3_4, Matrix.of_apply, taylorJet3_4]
  rw [(hsy x hx).apply p q]
  simp_rw [hp1, hp2, hp3]

/-- Finite-regularity (`C^3`) twice-contracted second Bianchi identity on any open domain `U ⊆ ℝ⁴`,
transferred from `HarmonicGauge.twice_contracted_native` via `taylorMetric3_4`. -/
theorem twice_contracted_bianchi_c3 {h : Sym2Field4} {U : Set Vec4}
    (hU : IsOpen U)
    (hc : ∀ p q : Fin 4, ContDiffOn ℝ 3 (fun z => h z p q) U)
    (hsy : ∀ z ∈ U, (h z).IsSymm)
    (hdet : ∀ z ∈ U, (h z).det ≠ 0)
    {x : Vec4} (hx : x ∈ U) (j : Fin 4) :
    2 * (∑ b : Fin 4, ∑ i : Fin 4, ((h x)⁻¹) b i * covDerivRicci4 h x i b j) =
      ∑ b : Fin 4, ∑ i : Fin 4, ((h x)⁻¹) b i * covDerivRicci4 h x j b i := by
  let T := taylorMetric3_4 h x
  have hT_cd : ∀ p q : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun w => T w p q) :=
    fun p q => contDiff_taylorJet3_4 (fun z => h z p q) x
  have hjet : MetricJet3EqAt4 h T x := metricJet3EqAt4_taylorMetric3_4 hU hc hx
  have hT_det_cont : Continuous (fun w => (T w).det) := by
    have heq : (fun w => (T w).det) =
        fun w => ∑ σ : Equiv.Perm (Fin 4),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            (T w (σ 0) 0 * T w (σ 1) 1 * T w (σ 2) 2 * T w (σ 3) 3) := by
      ext w
      simp [Matrix.det_apply, Fin.prod_univ_four, Units.smul_def, zsmul_eq_mul, mul_assoc]
    rw [heq]
    exact continuous_finsetSum _ fun σ _ =>
      continuous_const.mul
        (((((hT_cd (σ 0) 0).continuous.mul (hT_cd (σ 1) 1).continuous).mul
          (hT_cd (σ 2) 2).continuous).mul (hT_cd (σ 3) 3).continuous))
  let O : Set Vec4 := {w : Vec4 | (T w).det ≠ 0}
  have hO_open : IsOpen O := isOpen_ne_fun hT_det_cont continuous_const
  have hxO : x ∈ O := by
    show (T x).det ≠ 0
    rw [← hjet.1.1]; exact hdet x hx
  have hT_on : ∀ p q : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => T w p q) O :=
    fun p q => (hT_cd p q).contDiffOn
  have hT_on3 : ∀ p q : Fin 4, ContDiffOn ℝ 3 (fun w => T w p q) O :=
    fun p q => (hT_on p q).of_le (by simp)
  have hT_sy : ∀ w ∈ O, (T w).IsSymm :=
    fun w _ => isSymm_taylorMetric3_4 hU hsy hx w
  have hT_det : ∀ w ∈ O, (T w).det ≠ 0 := fun _ hw => hw
  have hbianchi :=
    TruthMines.BlackHoleUniqueness.HarmonicGauge.twice_contracted_native
      hO_open hT_on hT_sy hT_det hxO j
  have hric_eq : ∀ b i k : Fin 4, ricciDerivative T x b i k = covDerivRicci4 h x i b k := by
    intro b i k
    have hd : ricciDerivative T x b i k = covDerivRicci4 T x i b k := by
      unfold ricciDerivative covDerivRicci4
      rw [Finset.sum_add_distrib]; ring
    rw [hd]
    exact (covDerivRicci4_eq_of_jet3_eq hU hO_open hx hxO hc hT_on3 hdet hT_det hjet i b k).symm
  simp_rw [hric_eq, ← hjet.1.1] at hbianchi
  exact hbianchi

/-! ### 4. Double-null hierarchy reduction of all 40 components of `covDerivRicci4 = 0` -/

/-- Along `{z 0 = 0}` where `ricci4 g` vanishes identically, every tangential covariant derivative
`covDerivRicci4 g z α μ ν` (`α ∈ {1, 2, 3}`) vanishes automatically, and at `α = 0`
`covDerivRicci4 g z 0 μ ν = pderiv4 0 (fun w => ricci4 g w μ ν) z`. -/
lemma covDerivRicci4_tangential_zero_on_H {g : Sym2Field4} {U : Set Vec4}
    (hU : IsOpen U)
    (hric0 : ∀ w ∈ U, w 0 = 0 → ∀ p q : Fin 4, ricci4 g w p q = 0)
    {z : Vec4} (hz : z ∈ U) (hz0 : z 0 = 0) :
    (∀ μ ν : Fin 4, covDerivRicci4 g z 0 μ ν = pderiv4 0 (fun w => ricci4 g w μ ν) z) ∧
    (∀ α : Fin 4, α ≠ 0 → ∀ μ ν : Fin 4, covDerivRicci4 g z α μ ν = 0) := by
  refine ⟨?_, ?_⟩
  · intro μ ν
    unfold covDerivRicci4
    simp [hric0 z hz hz0]
  · intro α hα μ ν
    unfold covDerivRicci4
    have hsum0 : (∑ lam : Fin 4, christoffel4 g z lam α μ * ricci4 g z lam ν) = 0 := by
      simp [hric0 z hz hz0]
    have hsum1 : (∑ lam : Fin 4, christoffel4 g z lam α ν * ricci4 g z μ lam) = 0 := by
      simp [hric0 z hz hz0]
    rw [hsum0, hsum1, sub_zero, sub_zero]
    let γ : ℝ → Vec4 := fun t => z + t • basisVec4 α
    have hγ_cont : Continuous γ :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hγ0 : γ 0 = z := by simp [γ]
    have hopen_pre : IsOpen (γ ⁻¹' U) := hU.preimage hγ_cont
    have hev : (fun t : ℝ => ricci4 g (z + t • basisVec4 α) μ ν) =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := by
      filter_upwards [hopen_pre.mem_nhds (by simpa [hγ0] using hz)] with t ht
      have ht0 : (z + t • basisVec4 α) 0 = 0 := by
        fin_cases α
        · exact False.elim (hα rfl)
        · simp [hz0, basisVec4_apply]
        · simp [hz0, basisVec4_apply]
        · simp [hz0, basisVec4_apply]
      exact hric0 (z + t • basisVec4 α) ht ht0 μ ν
    unfold pderiv4
    by_cases hdiff : DifferentiableAt ℝ (fun w => ricci4 g w μ ν) z
    · exact pderiv4_eq_of_hasDerivAt hdiff ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev)
    · rw [fderiv_zero_of_not_differentiableAt hdiff]; simp

/-- **Master Double-Null Bianchi Reduction Theorem**:
For any `C^3` double-null metric `g = doubleNullMetric4 Ω β2 β3 γ22 γ23 γ33` on an open set `U`,
at any point `z ∈ U` with `z 0 = 0`, `β2 z = 0`, `β3 z = 0`, `Ω z ≠ 0`, `0 < γ22 z`, `0 < γ33 z`,
and `0 < γ22 z * γ33 z - (γ23 z)²`, if `ricci4 g w = 0` for all `w ∈ U` with `w 0 = 0` and only
the **6** equations
* `pderiv4 0 (ricci4 g · 0 0) z = 0`,
* `pderiv4 0 (ricci4 g · 0 1) z = 0`,
* `pderiv4 0 (ricci4 g · 0 2) z = 0`,
* `pderiv4 0 (ricci4 g · 0 3) z = 0`,
* `γ33 z * pderiv4 0 (ricci4 g · 2 2) z - γ22 z * pderiv4 0 (ricci4 g · 3 3) z = 0`,
* `(γ22 z + γ33 z) * pderiv4 0 (ricci4 g · 2 3) z -
     γ23 z * (pderiv4 0 (ricci4 g · 2 2) z + pderiv4 0 (ricci4 g · 3 3) z) = 0`
hold at `z`, then **all 40 components** `covDerivRicci4 g z α μ ν = 0` vanish at `z`! -/
theorem covDerivRicci4_zero_of_doubleNull_hierarchy
    {Ω β2 β3 γ22 γ23 γ33 : Vec4 → ℝ} {U : Set Vec4}
    (hU : IsOpen U)
    (hc : ∀ p q : Fin 4,
      ContDiffOn ℝ 3 (fun w => doubleNullMetric4 Ω β2 β3 γ22 γ23 γ33 w p q) U)
    (hlor : ∀ w ∈ U, IsLorentzianMatrix4 (doubleNullMetric4 Ω β2 β3 γ22 γ23 γ33 w))
    (hric0 : ∀ w ∈ U, w 0 = 0 → ∀ p q : Fin 4,
      ricci4 (doubleNullMetric4 Ω β2 β3 γ22 γ23 γ33) w p q = 0)
    {z : Vec4} (hz : z ∈ U) (hz0 : z 0 = 0)
    (hβ2 : β2 z = 0) (hβ3 : β3 z = 0)
    (hΩ : Ω z ≠ 0) (hγ22 : 0 < γ22 z) (hγ33 : 0 < γ33 z)
    (hdetγ : 0 < γ22 z * γ33 z - (γ23 z) ^ 2)
    (h00 : pderiv4 0 (fun w => ricci4 (doubleNullMetric4 Ω β2 β3 γ22 γ23 γ33) w 0 0) z = 0)
    (h01 : pderiv4 0 (fun w => ricci4 (doubleNullMetric4 Ω β2 β3 γ22 γ23 γ33) w 0 1) z = 0)
    (h02 : pderiv4 0 (fun w => ricci4 (doubleNullMetric4 Ω β2 β3 γ22 γ23 γ33) w 0 2) z = 0)
    (h03 : pderiv4 0 (fun w => ricci4 (doubleNullMetric4 Ω β2 β3 γ22 γ23 γ33) w 0 3) z = 0)
    (htf1 : γ33 z * pderiv4 0 (fun w => ricci4 (doubleNullMetric4 Ω β2 β3 γ22 γ23 γ33) w 2 2) z -
      γ22 z * pderiv4 0 (fun w => ricci4 (doubleNullMetric4 Ω β2 β3 γ22 γ23 γ33) w 3 3) z = 0)
    (htf2 : (γ22 z + γ33 z) *
        pderiv4 0 (fun w => ricci4 (doubleNullMetric4 Ω β2 β3 γ22 γ23 γ33) w 2 3) z -
      γ23 z * (pderiv4 0 (fun w => ricci4 (doubleNullMetric4 Ω β2 β3 γ22 γ23 γ33) w 2 2) z +
        pderiv4 0 (fun w => ricci4 (doubleNullMetric4 Ω β2 β3 γ22 γ23 γ33) w 3 3) z) = 0) :
    ∀ α μ ν : Fin 4, covDerivRicci4 (doubleNullMetric4 Ω β2 β3 γ22 γ23 γ33) z α μ ν = 0 := by
  set g := doubleNullMetric4 Ω β2 β3 γ22 γ23 γ33
  have hsy : ∀ w ∈ U, (g w).IsSymm := fun w _ => isSymm_doubleNullMetric4 _ _ _ _ _ _ w
  have hdet : ∀ w ∈ U, (g w).det ≠ 0 := fun w hw => ne_of_lt (hlor w hw).det_neg
  have hc2 : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun w => g w p q) U :=
    fun p q => (hc p q).of_le (by norm_num)
  rcases covDerivRicci4_tangential_zero_on_H hU hric0 hz hz0 with ⟨hcov0, hcov_tan⟩
  have hpsym : ∀ μ ν : Fin 4,
      pderiv4 0 (fun w => ricci4 g w ν μ) z = pderiv4 0 (fun w => ricci4 g w μ ν) z := by
    intro μ ν
    refine pderiv4_eq_of_eventuallyEq ?_ 0
    filter_upwards [hU.mem_nhds hz] with w hw
    exact ricci4_symm_on hU hc2 hsy hdet hw ν μ
  have hinv : (g z)⁻¹ = doubleNullInvMat4 Ω β2 β3 γ22 γ23 γ33 z :=
    inv_doubleNullMetric4 hΩ (ne_of_gt hdetγ)
  have hc0_ne : -(1 / (2 * (Ω z) ^ 2)) ≠ 0 := by
    have hΩ2 : (Ω z) ^ 2 ≠ 0 := pow_ne_zero 2 hΩ
    exact neg_ne_zero.mpr (one_div_ne_zero (mul_ne_zero two_ne_zero hΩ2))
  -- Apply twice-contracted Bianchi for j = 1, 2, 3 to get ∂_u Ric_{11} = ∂_u Ric_{12} = ∂_u Ric_{13} = 0
  have h1j : ∀ j : Fin 4, j ≠ 0 → pderiv4 0 (fun w => ricci4 g w 1 j) z = 0 := by
    intro j hj
    have hb := twice_contracted_bianchi_c3 hU hc hsy hdet hz j
    have hrhs : (∑ b : Fin 4, ∑ i : Fin 4, ((g z)⁻¹) b i * covDerivRicci4 g z j b i) = 0 := by
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun i _ => ?_
      rw [hcov_tan j hj b i, mul_zero]
    rw [hrhs, hinv] at hb
    simp only [Fin.sum_univ_four, doubleNullInvMat4, hβ2, hβ3, mul_zero,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.isValue,
      hcov_tan 1 (by decide), hcov_tan 2 (by decide), hcov_tan 3 (by decide),
      hcov0, zero_mul, add_zero, zero_add] at hb
    have hmul : 2 * (-(1 / (2 * (Ω z) ^ 2)) * pderiv4 0 (fun w => ricci4 g w 1 j) z) = 0 := hb
    rcases mul_eq_zero.mp hmul with h2 | hprod
    · norm_num at h2
    · exact (mul_eq_zero.mp hprod).resolve_left hc0_ne
  have h11 : pderiv4 0 (fun w => ricci4 g w 1 1) z = 0 := h1j 1 (by decide)
  have h12 : pderiv4 0 (fun w => ricci4 g w 1 2) z = 0 := h1j 2 (by decide)
  have h13 : pderiv4 0 (fun w => ricci4 g w 1 3) z = 0 := h1j 3 (by decide)
  -- Apply twice-contracted Bianchi for j = 0 to get γ^{AB} ∂_u Ric_{AB} = 0
  have hb0 := twice_contracted_bianchi_c3 hU hc hsy hdet hz 0
  rw [hinv] at hb0
  simp only [Fin.sum_univ_four, doubleNullInvMat4, hβ2, hβ3, mul_zero,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.isValue,
    hcov_tan 1 (by decide), hcov_tan 2 (by decide), hcov_tan 3 (by decide),
    hcov0, zero_mul, add_zero, zero_add] at hb0
  rw [hpsym 0 1, h01, hpsym 2 3] at hb0
  set R22 := pderiv4 0 (fun w => ricci4 g w 2 2) z
  set R23 := pderiv4 0 (fun w => ricci4 g w 2 3) z
  set R33 := pderiv4 0 (fun w => ricci4 g w 3 3) z
  set detγ := γ22 z * γ33 z - (γ23 z) ^ 2
  have hdetγ_ne : detγ ≠ 0 := ne_of_gt hdetγ
  have htr : γ33 z * R22 - 2 * γ23 z * R23 + γ22 z * R33 = 0 := by
    have hfrac : (γ33 z / detγ) * R22 + (-(γ23 z) / detγ) * R23 +
        ((-(γ23 z) / detγ) * R23 + (γ22 z / detγ) * R33) = 0 := by linarith [hb0]
    have hmul := congr_arg (fun t => t * detγ) hfrac
    field_simp [hdetγ_ne] at hmul
    linarith
  -- Combine trace = 0 (htr) with the 2 tracefree equations (htf1, htf2)
  have hR22_rel : γ33 z * R22 = γ23 z * R23 := by linarith [htr, htf1]
  have hR33_rel : γ22 z * R33 = γ23 z * R23 := by linarith [htr, htf1]
  have hR23_zero : R23 = 0 := by
    have hcomb : γ22 z * γ33 z * ((γ22 z + γ33 z) * R23 - γ23 z * (R22 + R33)) = 0 := by
      rw [htf2, mul_zero]
    have hexp : γ22 z * γ33 z * ((γ22 z + γ33 z) * R23 - γ23 z * (R22 + R33)) =
        (γ22 z + γ33 z) * detγ * R23 := by
      dsimp [detγ]
      calc
        γ22 z * γ33 z * ((γ22 z + γ33 z) * R23 - γ23 z * (R22 + R33))
          = γ22 z * γ33 z * (γ22 z + γ33 z) * R23 -
              γ23 z * γ22 z * (γ33 z * R22) - γ23 z * γ33 z * (γ22 z * R33) := by ring
        _ = γ22 z * γ33 z * (γ22 z + γ33 z) * R23 -
              γ23 z * γ22 z * (γ23 z * R23) - γ23 z * γ33 z * (γ23 z * R23) := by
              rw [hR22_rel, hR33_rel]
        _ = (γ22 z + γ33 z) * (γ22 z * γ33 z - (γ23 z) ^ 2) * R23 := by ring
    rw [hexp] at hcomb
    have hcoeff_pos : 0 < (γ22 z + γ33 z) * detγ := mul_pos (add_pos hγ22 hγ33) hdetγ
    exact (mul_eq_zero.mp hcomb).resolve_left (ne_of_gt hcoeff_pos)
  have hR22_zero : R22 = 0 := by
    rw [hR23_zero, mul_zero] at hR22_rel
    exact (mul_eq_zero.mp hR22_rel).resolve_left (ne_of_gt hγ33)
  have hR33_zero : R33 = 0 := by
    rw [hR23_zero, mul_zero] at hR33_rel
    exact (mul_eq_zero.mp hR33_rel).resolve_left (ne_of_gt hγ22)
  intro α μ ν
  by_cases hα : α = 0
  · subst hα
    rw [hcov0 μ ν]
    fin_cases μ <;> fin_cases ν <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    · exact h00
    · exact h01
    · exact h02
    · exact h03
    · rw [hpsym 0 1]; exact h01
    · exact h11
    · exact h12
    · exact h13
    · rw [hpsym 0 2]; exact h02
    · rw [hpsym 1 2]; exact h12
    · exact hR22_zero
    · exact hR23_zero
    · rw [hpsym 0 3]; exact h03
    · rw [hpsym 1 3]; exact h13
    · rw [hpsym 2 3]; exact hR23_zero
    · exact hR33_zero
  · exact hcov_tan α hα μ ν

/-! ### 5. Finite-regularity `u^(m+1)` Fréchet-jet vanishing along `{z 0 = 0}` -/

private def scaleCoord0CLM4 (μ : Fin 4) : ℝ →L[ℝ] (Vec4 →L[ℝ] ℝ) :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (coordCLM4 μ)

private lemma pderiv4_coord0_pow (m : ℕ) (w : Vec4) (μ : Fin 4) :
    pderiv4 μ (fun u : Vec4 => (u 0) ^ (m + 1)) w =
      if μ = 0 then ((m + 1 : ℝ) * (w 0) ^ m) else 0 := by
  refine pderiv4_eq_of_hasDerivAt ((differentiableAt_coord4 0 w).pow (m + 1)) ?_
  have hsh : (fun t : ℝ => ((w + t • basisVec4 μ) 0) ^ (m + 1)) =
      fun t : ℝ => (w 0 + t * (if μ = 0 then 1 else 0)) ^ (m + 1) := by
    ext t; fin_cases μ <;> simp [basisVec4_apply]
  rw [hsh]
  split_ifs with hμ
  · have hlin : HasDerivAt (fun t : ℝ => w 0 + t * 1) 1 0 :=
      (((hasDerivAt_id (0 : ℝ)).mul_const (1 : ℝ)).const_add (w 0)).congr_deriv (by ring)
    exact (hlin.pow (m + 1)).congr_deriv (by simp)
  · simp only [mul_zero, add_zero]
    exact hasDerivAt_const (0 : ℝ) ((w 0) ^ (m + 1))

private lemma contDiffOn_pderiv4_nat (m : ℕ) (μ : Fin 4) {f : Vec4 → ℝ} {Ω : Set Vec4}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ (((m + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) f Ω) :
    ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞) (pderiv4 μ f) Ω := by
  intro x hx
  have hfx := hf.contDiffAt (hΩ.mem_nhds hx)
  exact (contDiffAt_pderiv4 (n := (m : ℕ∞)) μ hfx (by norm_cast)).contDiffWithinAt

/-- Finite-regularity (`C^m`) Fréchet-jet vanishing along `{z 0 = 0}`:
if `F(w) = (w 0)^(m + 1) * Rem(w)` on an open set `Ω` with `Rem` of class `C^m` on `Ω`, then
`iteratedFDeriv ℝ j F z = 0` for all `z ∈ Ω` with `z 0 = 0` and all `j ≤ m`. -/
lemma iteratedFDeriv_pow_coord0_mul_eq_zero (m : ℕ) :
    ∀ {Ω : Set Vec4}, IsOpen Ω → ∀ {Rem : Vec4 → ℝ},
      ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞) Rem Ω → ∀ {F : Vec4 → ℝ},
      (∀ w ∈ Ω, F w = (w 0) ^ (m + 1) * Rem w) →
      ∀ {z : Vec4}, z ∈ Ω → z 0 = 0 → ∀ {j : ℕ}, j ≤ m →
      iteratedFDeriv ℝ j F z = 0 := by
  induction m with
  | zero =>
      intro Ω _ Rem _ F hF z hz_mem hz0 j hj
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst hj0; ext v; simp [hF z hz_mem, hz0]
  | succ m ih =>
      intro Ω hΩ Rem hRem F hF z hz_mem hz0 j hj
      cases j with
      | zero => ext v; simp [hF z hz_mem, hz0]
      | succ l =>
          have hl : l ≤ m := Nat.le_of_succ_le_succ hj
          let G : Fin 4 → Vec4 → ℝ := fun μ w =>
            (if μ = 0 then ((m + 2 : ℝ) * Rem w) else 0) + w 0 * pderiv4 μ Rem w
          have hG_cd : ∀ μ : Fin 4, ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞) (G μ) Ω := by
            intro μ
            have hp : ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞) (pderiv4 μ Rem) Ω :=
              contDiffOn_pderiv4_nat m μ hΩ hRem
            have h1 : ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞) (fun w : Vec4 =>
                if μ = 0 then ((m + 2 : ℝ) * Rem w) else 0) Ω := by
              by_cases hμ : μ = 0
              · simp only [hμ, ↓reduceIte]; exact contDiffOn_const.mul (hRem.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (Nat.le_succ m))))
              · simp only [hμ, ↓reduceIte]; exact contDiffOn_const
            exact h1.add ((contDiff_coord4 0).contDiffOn.mul hp)
          let H : Fin 4 → Vec4 → (Vec4 →L[ℝ] ℝ) :=
            fun μ => ⇑(scaleCoord0CLM4 μ) ∘ fun w : Vec4 => (w 0) ^ (m + 1) * G μ w
          have hfderiv_eq : ∀ w ∈ Ω, fderiv ℝ F w = (H 0 + H 1 + H 2 + H 3) w := by
            intro w hw
            have hev_w : F =ᶠ[𝓝 w] fun u : Vec4 => (u 0) ^ (m + 2) * Rem u := by
              filter_upwards [hΩ.mem_nhds hw] with u hu using hF u hu
            rw [hev_w.fderiv_eq]
            have hd_pow : DifferentiableAt ℝ (fun u : Vec4 => (u 0) ^ (m + 2)) w :=
              (differentiableAt_coord4 0 w).pow (m + 2)
            have hd_rem : DifferentiableAt ℝ Rem w :=
              (hRem.contDiffAt (hΩ.mem_nhds hw)).differentiableAt (by simp)
            ext v
            rw [fderiv_apply_eq_sum_pderiv4, Fin.sum_univ_four]
            simp only [Pi.add_apply, _root_.add_apply, H, Function.comp_apply,
              scaleCoord0CLM4, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
              _root_.smul_apply, coordCLM4_apply, smul_eq_mul]
            have hp : ∀ μ : Fin 4,
                pderiv4 μ (fun u : Vec4 => (u 0) ^ (m + 2) * Rem u) w =
                  (w 0) ^ (m + 1) * G μ w := by
              intro μ
              rw [pderiv4_mul hd_pow hd_rem μ, pderiv4_coord0_pow (m + 1) w μ]
              dsimp only [G]
              push_cast
              split_ifs <;> ring
            rw [hp 0, hp 1, hp 2, hp 3]
            ring
          have hterm_cd : ∀ μ : Fin 4,
              ContDiffAt ℝ ((m : ℕ∞) : WithTop ℕ∞)
                (fun w : Vec4 => (w 0) ^ (m + 1) * G μ w) z := fun μ =>
            (((contDiff_coord4 0).pow (m + 1)).contDiffAt).mul
              ((hG_cd μ).contDiffAt (hΩ.mem_nhds hz_mem))
          have hH_cd : ∀ μ : Fin 4, ContDiffAt ℝ ((l : ℕ∞) : WithTop ℕ∞) (H μ) z := fun μ =>
            (((scaleCoord0CLM4 μ).contDiff.contDiffAt.comp z (hterm_cd μ)).of_le
              (by norm_cast))
          have hH_zero : ∀ μ : Fin 4, iteratedFDeriv ℝ l (H μ) z = 0 := by
            intro μ
            dsimp only [H]
            rw [(scaleCoord0CLM4 μ).iteratedFDeriv_comp_left (hterm_cd μ) (by norm_cast),
              ih hΩ (hG_cd μ) (fun _ _ => rfl) hz_mem hz0 hl]
            ext; simp
          ext v
          rw [iteratedFDeriv_succ_apply_right]
          have hev_fd : (fun y => fderiv ℝ F y) =ᶠ[𝓝 z] H 0 + H 1 + H 2 + H 3 := by
            filter_upwards [hΩ.mem_nhds hz_mem] with w hw using hfderiv_eq w hw
          have h01 : ContDiffAt ℝ ((l : ℕ∞) : WithTop ℕ∞) (H 0 + H 1) z := (hH_cd 0).add (hH_cd 1)
          have h012 : ContDiffAt ℝ ((l : ℕ∞) : WithTop ℕ∞) (H 0 + H 1 + H 2) z := h01.add (hH_cd 2)
          rw [(hev_fd.iteratedFDeriv ℝ l).self_of_nhds,
            iteratedFDeriv_add_apply (f := H 0 + H 1 + H 2) (g := H 3) h012 (hH_cd 3),
            iteratedFDeriv_add_apply (f := H 0 + H 1) (g := H 2) h01 (hH_cd 2),
            iteratedFDeriv_add_apply (f := H 0) (g := H 1) (hH_cd 0) (hH_cd 1),
            hH_zero 0, hH_zero 1, hH_zero 2, hH_zero 3]
          simp

/-- Two `C^2` functions on an open neighborhood `Ω` of `z` (`z 0 = 0`) whose difference factors as
`(w 0)^3 * Rem(w)` with `Rem` of class `C^2` on `Ω` have identical `j`-th Fréchet derivatives
`iteratedFDeriv ℝ j` at `z` for all `j ≤ 2`. -/
lemma iteratedFDeriv_eq_of_sub_coord0_cube {F₁ F₂ Rem : Vec4 → ℝ} {Ω : Set Vec4}
    (hΩ : IsOpen Ω)
    (hF₁ : ContDiffOn ℝ 2 F₁ Ω) (hF₂ : ContDiffOn ℝ 2 F₂ Ω)
    (hRem : ContDiffOn ℝ 2 Rem Ω)
    (hsub : ∀ w ∈ Ω, F₁ w - F₂ w = (w 0) ^ 3 * Rem w)
    {z : Vec4} (hz : z ∈ Ω) (hz0 : z 0 = 0) {j : ℕ} (hj : j ≤ 2) :
    iteratedFDeriv ℝ j F₁ z = iteratedFDeriv ℝ j F₂ z := by
  have hzero : iteratedFDeriv ℝ j (F₁ - F₂) z = 0 :=
    iteratedFDeriv_pow_coord0_mul_eq_zero 2 hΩ hRem (fun w hw => hsub w hw) hz hz0 hj
  have hle : ((j : ℕ∞) : WithTop ℕ∞) ≤ ((2 : ℕ) : ℕ∞) := WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr hj)
  have hc₁ : ContDiffAt ℝ ((j : ℕ∞) : WithTop ℕ∞) F₁ z :=
    (hF₁.contDiffAt (hΩ.mem_nhds hz)).of_le hle
  have hc₂ : ContDiffAt ℝ ((j : ℕ∞) : WithTop ℕ∞) F₂ z :=
    (hF₂.contDiffAt (hΩ.mem_nhds hz)).of_le hle
  ext v
  have hdiff := congr_fun (congr_arg DFunLike.coe hzero) v
  rw [iteratedFDeriv_sub_apply hc₁ hc₂] at hdiff
  simpa [sub_eq_zero] using hdiff

end TruthMines.SubextremalKerrHorizonGluing
