module

public import TruthMines.Results.SubextremalKerrHorizonGluing.Defs
public import TruthMines.Results.BlackHoleUniqueness.TwiceContractedBianchi

/-!
# Double-null metrics, curvature and finite jets

The lapse, shift and angular metric determine a Lorentzian metric with an explicit
inverse. Equality of metric two-jets gives equality of the Ricci tensor. We also
prove the tangential Ricci identities and the finite-order vanishing needed to
compare metrics whose difference is divisible by a power of the normal coordinate.
-/

@[expose] public section

noncomputable section

open Filter Finset Function Matrix Real Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness
open TruthMines.BlackHoleUniqueness.DifferentialBianchi4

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
  simp only [doubleNullMetric4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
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

/-! ### Curvature depends on the metric two-jet -/

/-- Agreement of partial derivatives of order `≤ 2` of two `4 × 4` metric fields at a point `x`. -/
def MetricJet2EqAt4 (h₁ h₂ : Sym2Field4) (x : Vec4) : Prop :=
  h₁ x = h₂ x ∧
  (∀ a p q : Fin 4, pderiv4 a (fun z => h₁ z p q) x = pderiv4 a (fun z => h₂ z p q) x) ∧
  (∀ a b p q : Fin 4,
    pderiv4 a (pderiv4 b (fun z => h₁ z p q)) x = pderiv4 a (pderiv4 b (fun z => h₂ z p q)) x)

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

/-! ### Ricci symmetry at finite regularity -/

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

/-! ### Tangential differentiation on the null hypersurface -/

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

/-! ### Vanishing jets of powers of the transverse coordinate -/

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
