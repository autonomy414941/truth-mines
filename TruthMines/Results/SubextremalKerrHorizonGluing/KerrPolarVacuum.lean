module

public import TruthMines.Results.SubextremalKerrHorizonGluing.Defs

/-!
# Vacuum and half-turn symmetry of the ingoing Kerr metric

For all real mass and spin parameters, first compute the signature and
Ricci tensor on the positive-radius cylindrical chart. Then transfer the
vacuum equations to both stereographic charts, including their poles.
The last symmetry is used to restrict the construction to even modes.
-/

@[expose] public section

noncomputable section

open Filter Finset Function Matrix Real Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

/-! ## The cylindrical domain, signature and inverse metric -/

/-- Open cylindrical ingoing Kerr domain `{x = (v, r, y, φ) ∈ ℝ⁴ | 0 < r ∧ |y| < 1}`. -/
def kerrIngoingCylDomain4 : Set Vec4 :=
  {x : Vec4 | 0 < x 1 ∧ |x 2| < 1}

/-- Cylindrical 4D ingoing Kerr metric `cylSym2OfPolarData4 (kerrIngoingPolarData4 M a)`. -/
def kerrIngoingCylMetric4 (M a : ℝ) : Sym2Field4 :=
  cylSym2OfPolarData4 (kerrIngoingPolarData4 M a)

lemma isOpen_kerrIngoingCylDomain4 : IsOpen kerrIngoingCylDomain4 :=
  (isOpen_lt continuous_const (coordCLM4 1).continuous).inter
    (isOpen_lt (continuous_abs.comp (coordCLM4 2).continuous) continuous_const)

private lemma kerrCyl_denoms (a : ℝ) {x : Vec4} (hx : x ∈ kerrIngoingCylDomain4) :
    0 < 1 - (x 2) ^ 2 ∧ 0 < (x 1) ^ 2 + a ^ 2 * (x 2) ^ 2 ∧
    1 - (x 2) ^ 2 ≠ 0 ∧ (x 1) ^ 2 + a ^ 2 * (x 2) ^ 2 ≠ 0 := by
  have hlt := abs_lt.mp hx.2
  have hs : 0 < 1 - (x 2) ^ 2 := by nlinarith [hlt.1, hlt.2]
  have hSig : 0 < (x 1) ^ 2 + a ^ 2 * (x 2) ^ 2 := by
    nlinarith [sq_pos_of_pos hx.1, sq_nonneg (a * x 2)]
  exact ⟨hs, hSig, ne_of_gt hs, ne_of_gt hSig⟩

lemma isSymm_kerrIngoingCylMetric4 (M a : ℝ) (x : Vec4) :
    (kerrIngoingCylMetric4 M a x).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma contDiffOn_kerrIngoingCylMetric4 (M a : ℝ) (μ ν : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => kerrIngoingCylMetric4 M a x μ ν) kerrIngoingCylDomain4 := by
  have hs_ne : ∀ x ∈ kerrIngoingCylDomain4, 1 - (x 2) ^ 2 ≠ 0 :=
    fun _ hx => (kerrCyl_denoms a hx).2.2.1
  have hSig_ne : ∀ x ∈ kerrIngoingCylDomain4, kerrSigma a (x 1) (x 2) ≠ 0 :=
    fun _ hx => (kerrCyl_denoms a hx).2.2.2
  have cr := contDiffOn_coord4 (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) 1 kerrIngoingCylDomain4
  have cy := contDiffOn_coord4 (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) 2 kerrIngoingCylDomain4
  have cs : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec4 => 1 - (x 2) ^ 2) kerrIngoingCylDomain4 :=
    contDiffOn_const.sub (cy.pow 2)
  have cSig : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec4 => kerrSigma a (x 1) (x 2))
      kerrIngoingCylDomain4 :=
    (cr.pow 2).add (contDiffOn_const.mul (cy.pow 2))
  have cDel : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec4 => kerrDelta M a (x 1))
      kerrIngoingCylDomain4 :=
    ((cr.pow 2).sub (contDiffOn_const.mul cr)).add contDiffOn_const
  have hc0 : ContDiffOn ℝ (⊤ : ℕ∞) (fun _ : Vec4 => (0 : ℝ)) kerrIngoingCylDomain4 :=
    contDiffOn_const
  have hc1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun _ : Vec4 => (1 : ℝ)) kerrIngoingCylDomain4 :=
    contDiffOn_const
  fin_cases μ <;> fin_cases ν <;>
    simp only [kerrIngoingCylMetric4, cylSym2OfPolarData4, kerrIngoingPolarData4,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, mul_zero]
  · exact (hc1.sub ((contDiffOn_const.mul cr).div cSig hSig_ne)).neg
  · exact hc1
  · exact hc0
  · exact cs.mul ((contDiffOn_const.mul cr).div cSig hSig_ne)
  · exact hc1
  · exact hc0
  · exact hc0
  · exact cs.mul contDiffOn_const
  · exact hc0
  · exact hc0
  · exact cSig.div cs hs_ne
  · exact hc0
  · exact cs.mul ((contDiffOn_const.mul cr).div cSig hSig_ne)
  · exact cs.mul contDiffOn_const
  · exact hc0
  · exact cs.mul (((((cr.pow 2).add contDiffOn_const).pow 2).sub
      ((contDiffOn_const.mul cDel).mul cs)).div cSig hSig_ne)

/-- Exact congruence reduction of `kerrIngoingCylMetric4 M a x` (`0 < r`, `|y| < 1`) to the
canonical block-diagonal Lorentzian matrix `diag([[F00, 1], [1, 0]], Σ, Σ)` of determinant `-Σ²`. -/
lemma isLorentzianMetric4_kerrIngoingCylMetric4 (M a : ℝ) :
    IsLorentzianMetric4 (kerrIngoingCylMetric4 M a) kerrIngoingCylDomain4 := by
  intro x hx
  rcases kerrCyl_denoms a hx with ⟨hs_pos, hSig_pos, hs_ne, hSig_ne⟩
  set r := x 1
  set y := x 2
  set s := 1 - y ^ 2
  set Sig := r ^ 2 + a ^ 2 * y ^ 2
  set sqs := Real.sqrt s
  have hsqs_pos : 0 < sqs := Real.sqrt_pos.mpr hs_pos
  have hsqs_ne : sqs ≠ 0 := ne_of_gt hsqs_pos
  have hsqs_sq : sqs ^ 2 = s := Real.sq_sqrt (le_of_lt hs_pos)
  set A0 := -(1 - 2 * M * r / Sig)
  set B0 := -2 * M * a * r * s / Sig
  set C0 := -a * s
  let J : Matrix (Fin 4) (Fin 4) ℝ :=
    !![1, 0, 0,   -C0 / sqs;
       0, 1, 0,   -(B0 - A0 * C0) / sqs;
       0, 0, sqs, 0;
       0, 0, 0,   1 / sqs]
  have hJ_det : J.det = 1 := by
    rw [Matrix.det_succ_row_zero]
    simp [J, Fin.sum_univ_four, Fin.succAbove, Matrix.det_fin_three, hsqs_ne]
  let Bmat : Matrix (Fin 4) (Fin 4) ℝ :=
    !![A0, 1, 0,   0;
       1,  0, 0,   0;
       0,  0, Sig, 0;
       0,  0, 0,   Sig]
  have hB_lor : IsLorentzianMatrix4 Bmat :=
    isLorentzianMatrix4_block2_diag2 (by norm_num : (0 : ℝ) < 1 ^ 2 - A0 * 0) hSig_pos
  have hcong : Jᵀ * kerrIngoingCylMetric4 M a x * J = Bmat := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [J, Bmat, kerrIngoingCylMetric4, cylSym2OfPolarData4, kerrIngoingPolarData4,
        kerrSigma, kerrDelta, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add]
    all_goals dsimp only [A0, B0, C0, s, Sig, r, y] at hs_ne hSig_ne hsqs_ne hsqs_sq ⊢
    all_goals apply sub_eq_zero.mp
    all_goals field_simp [hs_ne, hSig_ne, hsqs_ne]
    all_goals try rw [hsqs_sq]
    all_goals ring
  have hJ_unit : IsUnit J.det := by rw [hJ_det]; exact isUnit_one
  let Jinv := J⁻¹
  have hJinv_unit : IsUnit Jinv.det := by
    rw [Matrix.det_nonsing_inv, hJ_det]; simp
  have hback : Jinvᵀ * Bmat * Jinv = kerrIngoingCylMetric4 M a x := by
    rw [← hcong]
    have h1 : J * Jinv = 1 := Matrix.mul_nonsing_inv J hJ_unit
    have h2 : Jinvᵀ * Jᵀ = 1 := by
      rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
    calc
      Jinvᵀ * (Jᵀ * kerrIngoingCylMetric4 M a x * J) * Jinv
        = (Jinvᵀ * Jᵀ) * kerrIngoingCylMetric4 M a x * (J * Jinv) := by
            simp only [Matrix.mul_assoc]
      _ = kerrIngoingCylMetric4 M a x := by rw [h2, h1, Matrix.one_mul, Matrix.mul_one]
  rw [← hback]
  exact isLorentzianMatrix4_conj hB_lor hJinv_unit

/-- Explicit inverse matrix `(kerrIngoingCylMetric4 M a x)⁻¹` on `kerrIngoingCylDomain4`. -/
private def kerrCylInvMat4 (M a : ℝ) (x : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let r := x 1
  let y := x 2
  let s := 1 - y ^ 2
  let Sig := kerrSigma a r y
  let Del := kerrDelta M a r
  Matrix.of fun i j =>
    if i = 0 ∧ j = 0 then a ^ 2 * s / Sig
    else if i = 0 ∧ j = 1 then (r ^ 2 + a ^ 2) / Sig
    else if i = 0 ∧ j = 3 then a / Sig
    else if i = 1 ∧ j = 0 then (r ^ 2 + a ^ 2) / Sig
    else if i = 1 ∧ j = 1 then Del / Sig
    else if i = 1 ∧ j = 3 then a / Sig
    else if i = 2 ∧ j = 2 then s / Sig
    else if i = 3 ∧ j = 0 then a / Sig
    else if i = 3 ∧ j = 1 then a / Sig
    else if i = 3 ∧ j = 3 then 1 / (Sig * s)
    else 0

private lemma inv_kerrIngoingCylMetric4 (M a : ℝ) {x : Vec4} (hx : x ∈ kerrIngoingCylDomain4) :
    (kerrIngoingCylMetric4 M a x)⁻¹ = kerrCylInvMat4 M a x := by
  rcases kerrCyl_denoms a hx with ⟨_, _, hs_ne, hSig_ne⟩
  have hS_ne : kerrSigma a (x 1) (x 2) ≠ 0 := hSig_ne
  have hS_def : kerrSigma a (x 1) (x 2) = (x 1) ^ 2 + a ^ 2 * (x 2) ^ 2 := rfl
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [kerrIngoingCylMetric4, cylSym2OfPolarData4, kerrIngoingPolarData4,
      kerrCylInvMat4, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, and_self,
      and_false, false_and, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add] <;>
    (apply sub_eq_zero.mp; field_simp [hs_ne, hS_ne]; (try rw [hS_def]); (try unfold kerrDelta); ring)

/-!
## Derivatives in the two active coordinates

Along each coordinate line only one of the radius and latitude varies.
Differentiate the displayed rational expression along this line and
use uniqueness of the derivative to compare with the corresponding entry.
-/

local macro "differentiate_kerr_entry" : tactic =>
  `(tactic|
    (refine pderiv4_eq_of_hasDerivAt (by fun_prop (disch := positivity)) ?_
     simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec4_apply, Fin.reduceEq,
       ↓reduceIte, mul_zero, mul_one, add_zero]
     apply HasDerivAt.congr_deriv
     · repeat' first
         | exact hasDerivAt_const 0 _
         | exact hasDerivAt_id' _
         | apply HasDerivAt.fun_sub
         | apply HasDerivAt.fun_add
         | apply HasDerivAt.fun_div
         | apply HasDerivAt.fun_pow
         | apply HasDerivAt.fun_mul
         | apply HasDerivAt.fun_neg
         | positivity
         | (simp only [add_zero]; positivity)
     · try simp only [Nat.reduceSub, Nat.cast_ofNat, pow_zero, pow_one, mul_one, one_mul,
         add_zero, zero_add, zero_mul, mul_zero, sub_zero, zero_sub]
       try field_simp
       all_goals ring))

/-!
## The two derivatives of the azimuthal metric coefficient

Write $s = 1-y^2$ and $S = r^2+a^2 y^2$. The same two numerators occur
in both the metric derivatives and all four connection matrices.
They satisfy $\partial_r g_{33}=2s R/S^2$ and $\partial_y g_{33}=-2y Y/S^2$.
-/

private def radialNumerator (M a r y : ℝ) : ℝ :=
  r * kerrSigma a r y ^ 2 - M * a^2 * (1 - y^2) * (r^2 - a^2 * y^2)

private def latitudeNumerator (M a r y : ℝ) : ℝ :=
  let S := kerrSigma a r y
  let A := r^2 + a^2
  A * S^2 + 2 * M * a^2 * r * (1 - y^2) * (A + S)

private def kerrMetricDeriv_1 (M a : ℝ) (x : Vec4) (i j : Fin 4) : ℝ :=
  let r := x 1
  let y := x 2
  let s := 1 - y^2
  let S := kerrSigma a r y
  let d00 := -2 * M * (r^2 - a^2 * y^2) / S^2
  let d03 := -a * s * d00
  let d22 := 2 * r / s
  let d33 := 2 * s * radialNumerator M a r y / S^2
  !![d00, 0,   0, d03;
       0, 0,   0,   0;
       0, 0, d22,   0;
     d03, 0,   0, d33] i j

private def kerrMetricDeriv_2 (M a : ℝ) (x : Vec4) (i j : Fin 4) : ℝ :=
  let r := x 1
  let y := x 2
  let S := kerrSigma a r y
  let A := r^2 + a^2
  let d00 := -4 * M * a^2 * r * y / S^2
  let d03 := 4 * M * a * r * y * A / S^2
  let d13 := 2 * a * y
  let d22 := 2 * y * A / (1 - y^2)^2
  let d33 := -2 * y * latitudeNumerator M a r y / S^2
  !![d00,   0,   0, d03;
       0,   0,   0, d13;
       0,   0, d22,   0;
     d03, d13,   0, d33] i j

private def kerrMetricDeriv (M a : ℝ) (x : Vec4) (lam i j : Fin 4) : ℝ :=
  if lam = 1 then kerrMetricDeriv_1 M a x i j
  else if lam = 2 then kerrMetricDeriv_2 M a x i j
  else 0

private lemma pderiv4_kerrIngoingCyl_le (M a : ℝ) {x : Vec4} (hx : x ∈ kerrIngoingCylDomain4)
    (lam μ ν : Fin 4) (hle : μ ≤ ν) :
    pderiv4 lam (fun w => kerrIngoingCylMetric4 M a w μ ν) x =
      kerrMetricDeriv M a x lam μ ν := by
  obtain ⟨hs, hSig, _, _⟩ := kerrCyl_denoms a hx
  have hd₁ := differentiableAt_coord4 1 x
  have hd₂ := differentiableAt_coord4 2 x
  fin_cases μ <;> fin_cases ν <;> try (exfalso; revert hle; decide)
  all_goals fin_cases lam
  all_goals
    simp only [kerrIngoingCylMetric4, cylSym2OfPolarData4, kerrIngoingPolarData4,
      kerrSigma, kerrDelta, kerrMetricDeriv, kerrMetricDeriv_1, kerrMetricDeriv_2,
      radialNumerator, latitudeNumerator,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte, pderiv4_const]
  all_goals differentiate_kerr_entry

private lemma pderiv4_kerrIngoingCylMetric4 (M a : ℝ) {x : Vec4} (hx : x ∈ kerrIngoingCylDomain4)
    (lam μ ν : Fin 4) :
    pderiv4 lam (fun w => kerrIngoingCylMetric4 M a w μ ν) x =
      kerrMetricDeriv M a x lam μ ν := by
  rcases le_total μ ν with hle | hge
  · exact pderiv4_kerrIngoingCyl_le M a hx lam μ ν hle
  · have hsym : (fun w => kerrIngoingCylMetric4 M a w μ ν) =
        (fun w => kerrIngoingCylMetric4 M a w ν μ) := by
      ext w; exact congr_fun (congr_fun (isSymm_kerrIngoingCylMetric4 M a w) ν) μ
    have hmsym : kerrMetricDeriv M a x lam μ ν = kerrMetricDeriv M a x lam ν μ := by
      fin_cases μ <;> fin_cases ν <;> rfl
    rw [hsym, hmsym, pderiv4_kerrIngoingCyl_le M a hx lam ν μ hge]

/-! ## The four connection matrices, indexed by the upper index -/

private def kerrChris_0 (M a : ℝ) (x : Vec4) (i j : Fin 4) : ℝ :=
  let r := x 1
  let y := x 2
  let s := 1 - y^2
  let S := kerrSigma a r y
  let A := r^2 + a^2
  let c00 := M * A * (r^2 - a^2 * y^2) / S^3
  let c02 := 2 * M * a^2 * r * y / S^2
  let c03 := -a * s * c00
  let c12 := a^2 * y / S
  let c13 := a * r * s / S
  let c22 := -r * A / (s * S)
  let c23 := -a * s * c02
  let c33 := -A * s * radialNumerator M a r y / S^3
  !![c00,   0, c02, c03;
       0,   0, c12, c13;
     c02, c12, c22, c23;
     c03, c13, c23, c33] i j

private def kerrChris_1 (M a : ℝ) (x : Vec4) (i j : Fin 4) : ℝ :=
  let r := x 1
  let y := x 2
  let s := 1 - y^2
  let S := kerrSigma a r y
  let D := kerrDelta M a r
  let T := r^2 - a^2 * y^2
  let c00 := M * D * T / S^3
  let c01 := -M * T / S^2
  let c03 := -a * s * c00
  let c12 := a^2 * y / S
  let c13 := a * s * (M * T + r * S) / S^2
  let c22 := -r * D / (s * S)
  let c33 := -s * D * radialNumerator M a r y / S^3
  !![c00, c01,   0, c03;
     c01,   0, c12, c13;
       0, c12, c22,   0;
     c03, c13,   0, c33] i j

private def kerrChris_2 (M a : ℝ) (x : Vec4) (i j : Fin 4) : ℝ :=
  let r := x 1
  let y := x 2
  let s := 1 - y^2
  let S := kerrSigma a r y
  let A := r^2 + a^2
  let c00 := 2 * M * a^2 * r * y * s / S^3
  let c03 := -2 * M * a * r * y * s * A / S^3
  let c12 := r / S
  let c13 := -a * y * s / S
  let c22 := y * A / (s * S)
  let c33 := y * s * latitudeNumerator M a r y / S^3
  !![c00,   0,   0, c03;
       0,   0, c12, c13;
       0, c12, c22,   0;
     c03, c13,   0, c33] i j

private def kerrChris_3 (M a : ℝ) (x : Vec4) (i j : Fin 4) : ℝ :=
  let r := x 1
  let y := x 2
  let s := 1 - y^2
  let S := kerrSigma a r y
  let c00 := M * a * (r^2 - a^2 * y^2) / S^3
  let c02 := 2 * M * a * r * y / (s * S^2)
  let c03 := -a * s * c00
  let c12 := a * y / (s * S)
  let c13 := r / S
  let c22 := -a * r / (s * S)
  let c23 := -y * (S^2 + 2 * M * a^2 * r * s) / (s * S^2)
  let c33 := -a * s * radialNumerator M a r y / S^3
  !![c00,   0, c02, c03;
       0,   0, c12, c13;
     c02, c12, c22, c23;
     c03, c13, c23, c33] i j

private def kerrChris (M a : ℝ) (x : Vec4) (σ i j : Fin 4) : ℝ :=
  if σ = 0 then kerrChris_0 M a x i j
  else if σ = 1 then kerrChris_1 M a x i j
  else if σ = 2 then kerrChris_2 M a x i j
  else kerrChris_3 M a x i j

private lemma christoffel4_kerrIngoingCylMetric4 (M a : ℝ) {x : Vec4}
    (hx : x ∈ kerrIngoingCylDomain4) (σ μ ν : Fin 4) :
    christoffel4 (kerrIngoingCylMetric4 M a) x σ μ ν = kerrChris M a x σ μ ν := by
  rcases kerrCyl_denoms a hx with ⟨_, _, hs_ne, hSig_ne⟩
  unfold christoffel4
  rw [inv_kerrIngoingCylMetric4 M a hx]
  simp_rw [pderiv4_kerrIngoingCylMetric4 M a hx]
  fin_cases σ <;> fin_cases μ <;> fin_cases ν
  all_goals
    rw [Fin.sum_univ_four]
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
      and_self, and_false, false_and, ↓reduceIte, Matrix.of_apply,
      kerrCylInvMat4, radialNumerator, latitudeNumerator,
      kerrMetricDeriv, kerrMetricDeriv_1, kerrMetricDeriv_2,
      kerrChris, kerrChris_0, kerrChris_1, kerrChris_2, kerrChris_3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, kerrSigma, kerrDelta]
    generalize hS : (x 1) ^ 2 + a ^ 2 * (x 2) ^ 2 = S at hSig_ne ⊢
    apply sub_eq_zero.mp; field_simp [hs_ne, hSig_ne]; try rw [← hS]
    ring

/-!
## The two nonzero terms in the coordinate divergence of the connection

The time and azimuthal derivatives vanish by symmetry. The radial and
latitude derivatives below keep a common power of $S$ in each entry.
In particular $\partial_y Y=4 a^2 y S \Delta$.
-/

private def kerrDChris_1 (M a : ℝ) (x : Vec4) (i j : Fin 4) : ℝ :=
  let r := x 1
  let y := x 2
  let s := 1 - y^2
  let S := kerrSigma a r y
  let D := kerrDelta M a r
  let T := r^2 - a^2 * y^2
  let R := radialNumerator M a r y
  let D' := 2 * (r - M)
  let R' := S^2 + 4 * r^2 * S - 2 * M * a^2 * r * s
  let d00 := M * ((D' * T + 2 * r * D) * S - 6 * r * D * T) / S^4
  let d01 := -2 * M * r * (S - 2 * T) / S^3
  let d03 := -a * s * d00
  let d12 := -2 * a^2 * r * y / S^2
  let d13 := a * s * ((2 * M * r + S + 2 * r^2) * S - 4 * r * (M * T + r * S)) / S^3
  let d22 := (2 * r^2 * D - (D + r * D') * S) / (s * S^2)
  let d33 := -s * ((D' * R + D * R') * S - 6 * r * D * R) / S^4
  !![d00, d01,   0, d03;
     d01,   0, d12, d13;
       0, d12, d22,   0;
     d03, d13,   0, d33] i j

private def kerrDChris_2 (M a : ℝ) (x : Vec4) (i j : Fin 4) : ℝ :=
  let r := x 1
  let y := x 2
  let s := 1 - y^2
  let S := kerrSigma a r y
  let A := r^2 + a^2
  let Y := latitudeNumerator M a r y
  let Y' := 4 * a^2 * y * S * kerrDelta M a r
  let L := (1 - 3 * y^2) * S - 6 * a^2 * y^2 * s
  let d00 := 2 * M * a^2 * r * L / S^4
  let d03 := -2 * M * a * r * A * L / S^4
  let d12 := -2 * a^2 * r * y / S^2
  let d13 := -a * ((1 - 3 * y^2) * S - 2 * a^2 * y^2 * s) / S^2
  let d22 := A * ((1 + y^2) * S - 2 * a^2 * y^2 * s) / (s^2 * S^2)
  let d33 := (L * Y + y * s * Y' * S) / S^4
  !![d00,   0,   0, d03;
       0,   0, d12, d13;
       0, d12, d22,   0;
     d03, d13,   0, d33] i j

private lemma pderiv4_1_kerrChris_1_le (M a : ℝ) {x : Vec4}
    (hx : x ∈ kerrIngoingCylDomain4) (μ ν : Fin 4) (hle : μ ≤ ν) :
    pderiv4 1 (fun w => christoffel4 (kerrIngoingCylMetric4 M a) w 1 μ ν) x =
      kerrDChris_1 M a x μ ν := by
  obtain ⟨hs, hSig, _, _⟩ := kerrCyl_denoms a hx
  have hd₁ := differentiableAt_coord4 1 x
  have hd₂ := differentiableAt_coord4 2 x
  have hev : (fun w => christoffel4 (kerrIngoingCylMetric4 M a) w 1 μ ν) =ᶠ[𝓝 x]
      (fun w => kerrChris_1 M a w μ ν) := by
    filter_upwards [isOpen_kerrIngoingCylDomain4.mem_nhds hx] with w hw
    exact christoffel4_kerrIngoingCylMetric4 M a hw 1 μ ν
  rw [pderiv4_eq_of_eventuallyEq hev 1]
  fin_cases μ <;> fin_cases ν <;> try (exfalso; revert hle; decide)
  all_goals
    simp only [kerrChris_1, kerrDChris_1, radialNumerator, kerrSigma, kerrDelta,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, pderiv4_const]
  all_goals differentiate_kerr_entry

private lemma pderiv4_1_kerrChris_1 (M a : ℝ) {x : Vec4}
    (hx : x ∈ kerrIngoingCylDomain4) (μ ν : Fin 4) :
    pderiv4 1 (fun w => christoffel4 (kerrIngoingCylMetric4 M a) w 1 μ ν) x =
      kerrDChris_1 M a x μ ν := by
  rcases le_total μ ν with hle | hge
  · exact pderiv4_1_kerrChris_1_le M a hx μ ν hle
  · have hev : (fun w => christoffel4 (kerrIngoingCylMetric4 M a) w 1 μ ν) =ᶠ[𝓝 x]
        (fun w => christoffel4 (kerrIngoingCylMetric4 M a) w 1 ν μ) := by
      filter_upwards [isOpen_kerrIngoingCylDomain4.mem_nhds hx] with w hw
      exact christoffel4_symm_on isOpen_kerrIngoingCylDomain4
        (fun z _ => isSymm_kerrIngoingCylMetric4 M a z) hw 1 μ ν
    have hmsym : kerrDChris_1 M a x μ ν = kerrDChris_1 M a x ν μ := by
      fin_cases μ <;> fin_cases ν <;> rfl
    rw [pderiv4_eq_of_eventuallyEq hev 1, hmsym]
    exact pderiv4_1_kerrChris_1_le M a hx ν μ hge

private lemma pderiv4_2_kerrChris_2_le (M a : ℝ) {x : Vec4}
    (hx : x ∈ kerrIngoingCylDomain4) (μ ν : Fin 4) (hle : μ ≤ ν) :
    pderiv4 2 (fun w => christoffel4 (kerrIngoingCylMetric4 M a) w 2 μ ν) x =
      kerrDChris_2 M a x μ ν := by
  obtain ⟨hs, hSig, _, _⟩ := kerrCyl_denoms a hx
  have hd₁ := differentiableAt_coord4 1 x
  have hd₂ := differentiableAt_coord4 2 x
  have hev : (fun w => christoffel4 (kerrIngoingCylMetric4 M a) w 2 μ ν) =ᶠ[𝓝 x]
      (fun w => kerrChris_2 M a w μ ν) := by
    filter_upwards [isOpen_kerrIngoingCylDomain4.mem_nhds hx] with w hw
    exact christoffel4_kerrIngoingCylMetric4 M a hw 2 μ ν
  rw [pderiv4_eq_of_eventuallyEq hev 2]
  fin_cases μ <;> fin_cases ν <;> try (exfalso; revert hle; decide)
  all_goals
    simp only [kerrChris_2, kerrDChris_2, latitudeNumerator, kerrSigma, kerrDelta,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, pderiv4_const]
  all_goals differentiate_kerr_entry

private lemma pderiv4_2_kerrChris_2 (M a : ℝ) {x : Vec4}
    (hx : x ∈ kerrIngoingCylDomain4) (μ ν : Fin 4) :
    pderiv4 2 (fun w => christoffel4 (kerrIngoingCylMetric4 M a) w 2 μ ν) x =
      kerrDChris_2 M a x μ ν := by
  rcases le_total μ ν with hle | hge
  · exact pderiv4_2_kerrChris_2_le M a hx μ ν hle
  · have hev : (fun w => christoffel4 (kerrIngoingCylMetric4 M a) w 2 μ ν) =ᶠ[𝓝 x]
        (fun w => christoffel4 (kerrIngoingCylMetric4 M a) w 2 ν μ) := by
      filter_upwards [isOpen_kerrIngoingCylDomain4.mem_nhds hx] with w hw
      exact christoffel4_symm_on isOpen_kerrIngoingCylDomain4
        (fun z _ => isSymm_kerrIngoingCylMetric4 M a z) hw 2 μ ν
    have hmsym : kerrDChris_2 M a x μ ν = kerrDChris_2 M a x ν μ := by
      fin_cases μ <;> fin_cases ν <;> rfl
    rw [pderiv4_eq_of_eventuallyEq hev 2, hmsym]
    exact pderiv4_2_kerrChris_2_le M a hx ν μ hge

private def kerrChrisTraceVec (a : ℝ) (x : Vec4) (μ : Fin 4) : ℝ :=
  if μ = 1 then 2 * x 1 / ((x 1) ^ 2 + a ^ 2 * (x 2) ^ 2)
  else if μ = 2 then 2 * a ^ 2 * x 2 / ((x 1) ^ 2 + a ^ 2 * (x 2) ^ 2)
  else 0

private lemma kerrChris_trace (M a : ℝ) {x : Vec4} (hx : x ∈ kerrIngoingCylDomain4)
    (μ : Fin 4) :
    (∑ σ : Fin 4, christoffel4 (kerrIngoingCylMetric4 M a) x σ σ μ) =
      kerrChrisTraceVec a x μ := by
  rcases kerrCyl_denoms a hx with ⟨_, _, hs_ne, hSig_ne⟩
  simp_rw [christoffel4_kerrIngoingCylMetric4 M a hx]
  fin_cases μ
  all_goals
    rw [Fin.sum_univ_four]
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      kerrChris, kerrChris_0, kerrChris_1, kerrChris_2, kerrChris_3, radialNumerator, latitudeNumerator, kerrSigma, kerrDelta,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, kerrChrisTraceVec]
    generalize hS : (x 1) ^ 2 + a ^ 2 * (x 2) ^ 2 = S at hSig_ne ⊢
    apply sub_eq_zero.mp; field_simp [hs_ne, hSig_ne]; try rw [← hS]
    ring

private def kerrDTraceMat (a : ℝ) (x : Vec4) (i j : Fin 4) : ℝ :=
  let r := x 1; let y := x 2
  let Sig := r ^ 2 + a ^ 2 * y ^ 2
  if i = 1 ∧ j = 1 then (2 * a ^ 2 * y ^ 2 - 2 * r ^ 2) / Sig ^ 2
  else if i = 1 ∧ j = 2 then (-4 * a ^ 2 * r * y) / Sig ^ 2
  else if i = 2 ∧ j = 1 then (-4 * a ^ 2 * r * y) / Sig ^ 2
  else if i = 2 ∧ j = 2 then (2 * a ^ 2 * r ^ 2 - 2 * a ^ 4 * y ^ 2) / Sig ^ 2
  else 0

private lemma pderiv4_kerrChris_trace (M a : ℝ) {x : Vec4} (hx : x ∈ kerrIngoingCylDomain4)
    (ν μ : Fin 4) :
    pderiv4 ν (fun w => ∑ σ : Fin 4, christoffel4 (kerrIngoingCylMetric4 M a) w σ σ μ) x =
      kerrDTraceMat a x ν μ := by
  obtain ⟨hs, hSig, _, _⟩ := kerrCyl_denoms a hx
  have hd₁ := differentiableAt_coord4 1 x
  have hd₂ := differentiableAt_coord4 2 x
  have hev : (fun w => ∑ σ : Fin 4, christoffel4 (kerrIngoingCylMetric4 M a) w σ σ μ) =ᶠ[𝓝 x]
      fun w : Vec4 => kerrChrisTraceVec a w μ := by
    filter_upwards [isOpen_kerrIngoingCylDomain4.mem_nhds hx] with w hw
    exact kerrChris_trace M a hw μ
  rw [pderiv4_eq_of_eventuallyEq hev ν]
  fin_cases μ <;> fin_cases ν
  all_goals
    simp only [kerrChrisTraceVec, kerrDTraceMat,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
      and_self, and_false, false_and, ↓reduceIte, pderiv4_const]
  all_goals differentiate_kerr_entry

private def kerrRicciAlg (M a : ℝ) (x : Vec4) (μ ν : Fin 4) : ℝ :=
  (kerrDChris_1 M a x ν μ + kerrDChris_2 M a x ν μ) - kerrDTraceMat a x ν μ +
    (∑ σ : Fin 4, ∑ lam : Fin 4, kerrChris M a x σ σ lam * kerrChris M a x lam ν μ) -
    (∑ σ : Fin 4, ∑ lam : Fin 4, kerrChris M a x σ ν lam * kerrChris M a x lam σ μ)

private lemma kerrRicciAlg_zero (M a : ℝ) {x : Vec4}
    (hs_ne : 1 - (x 2) ^ 2 ≠ 0) (hSig_ne : (x 1) ^ 2 + a ^ 2 * (x 2) ^ 2 ≠ 0)
    (μ ν : Fin 4) : kerrRicciAlg M a x μ ν = 0 := by
  unfold kerrRicciAlg
  fin_cases μ <;> fin_cases ν
  all_goals
    simp only [Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte,
      kerrDChris_1, kerrDChris_2, kerrDTraceMat, kerrChris, kerrChris_0, kerrChris_1,
      kerrChris_2, kerrChris_3, radialNumerator, latitudeNumerator, kerrSigma, kerrDelta,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    generalize hS : (x 1) ^ 2 + a ^ 2 * (x 2) ^ 2 = S at hSig_ne ⊢
    apply sub_eq_zero.mp
    field_simp [hs_ne, hSig_ne]
    try rw [← hS]
    ring

/-- Exact 4D pure-vacuum Einstein theorem on the cylindrical ingoing Kerr domain `{r > 0, |y| < 1}`. -/
theorem satisfiesEinsteinVacuum4_kerrIngoingCyl (M a : ℝ) :
    SatisfiesEinsteinVacuum4 (kerrIngoingCylMetric4 M a) kerrIngoingCylDomain4 where
  isOpen_domain := isOpen_kerrIngoingCylDomain4
  smooth := contDiffOn_kerrIngoingCylMetric4 M a
  lorentzian := isLorentzianMetric4_kerrIngoingCylMetric4 M a
  ricci_zero := by
    intro x hx μ ν
    rcases kerrCyl_denoms a hx with ⟨_, _, hs_ne, hSig_ne⟩
    have hdet : ∀ w ∈ kerrIngoingCylDomain4, (kerrIngoingCylMetric4 M a w).det ≠ 0 :=
      fun w hw => ne_of_lt (isLorentzianMetric4_kerrIngoingCylMetric4 M a w hw).det_neg
    have hchris_diff : ∀ σ a' b' : Fin 4,
        DifferentiableAt ℝ (fun w => christoffel4 (kerrIngoingCylMetric4 M a) w σ a' b') x :=
      fun σ a' b' =>
        ((contDiffOn_christoffel4 isOpen_kerrIngoingCylDomain4
          (contDiffOn_kerrIngoingCylMetric4 M a) hdet σ a' b').contDiffAt
          (isOpen_kerrIngoingCylDomain4.mem_nhds hx)).differentiableAt (by simp)
    have hpd0 : pderiv4 0 (fun w => christoffel4 (kerrIngoingCylMetric4 M a) w 0 ν μ) x = 0 := by
      have hev : (fun w => christoffel4 (kerrIngoingCylMetric4 M a) w 0 ν μ) =ᶠ[𝓝 x]
          (fun w => kerrChris_0 M a w ν μ) := by
        filter_upwards [isOpen_kerrIngoingCylDomain4.mem_nhds hx] with w hw
        simpa [kerrChris] using christoffel4_kerrIngoingCylMetric4 M a hw 0 ν μ
      have hd0 : DifferentiableAt ℝ (fun w => kerrChris_0 M a w ν μ) x :=
        (hchris_diff 0 ν μ).congr_of_eventuallyEq hev.symm
      rw [pderiv4_eq_of_eventuallyEq hev 0]
      exact pderiv4_eq_zero_of_indep hd0 fun t => by
        fin_cases ν <;> fin_cases μ <;> simp [kerrChris_0, basisVec4_apply]
    have hpd3 : pderiv4 3 (fun w => christoffel4 (kerrIngoingCylMetric4 M a) w 3 ν μ) x = 0 := by
      have hev : (fun w => christoffel4 (kerrIngoingCylMetric4 M a) w 3 ν μ) =ᶠ[𝓝 x]
          (fun w => kerrChris_3 M a w ν μ) := by
        filter_upwards [isOpen_kerrIngoingCylDomain4.mem_nhds hx] with w hw
        simpa [kerrChris] using christoffel4_kerrIngoingCylMetric4 M a hw 3 ν μ
      have hd3 : DifferentiableAt ℝ (fun w => kerrChris_3 M a w ν μ) x :=
        (hchris_diff 3 ν μ).congr_of_eventuallyEq hev.symm
      rw [pderiv4_eq_of_eventuallyEq hev 3]
      exact pderiv4_eq_zero_of_indep hd3 fun t => by
        fin_cases ν <;> fin_cases μ <;> simp [kerrChris_3, basisVec4_apply]
    have hsum_tr : (∑ σ : Fin 4, pderiv4 ν
        (fun w => christoffel4 (kerrIngoingCylMetric4 M a) w σ σ μ) x) =
        kerrDTraceMat a x ν μ := by
      rw [← pderiv4_sum Finset.univ (fun σ _ => hchris_diff σ σ μ) ν]
      exact pderiv4_kerrChris_trace M a hx ν μ
    unfold ricci4 riemann4
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hsum_tr]
    have hdiv_sum : (∑ σ : Fin 4, pderiv4 σ
        (fun w => christoffel4 (kerrIngoingCylMetric4 M a) w σ ν μ) x) =
        kerrDChris_1 M a x ν μ + kerrDChris_2 M a x ν μ := by
      rw [Fin.sum_univ_four, hpd0, hpd3,
        pderiv4_1_kerrChris_1 M a hx ν μ, pderiv4_2_kerrChris_2 M a hx ν μ]
      ring
    rw [hdiv_sum]
    simp_rw [christoffel4_kerrIngoingCylMetric4 M a hx]
    have halg_eq :
        kerrDChris_1 M a x ν μ + kerrDChris_2 M a x ν μ - kerrDTraceMat a x ν μ +
          ((∑ σ : Fin 4, ∑ lam : Fin 4, kerrChris M a x σ σ lam * kerrChris M a x lam ν μ) -
           (∑ σ : Fin 4, ∑ lam : Fin 4, kerrChris M a x σ ν lam * kerrChris M a x lam σ μ)) =
        kerrRicciAlg M a x μ ν := by
      unfold kerrRicciAlg; ring
    exact halg_eq.trans (kerrRicciAlg_zero M a hs_ne hSig_ne μ ν)

/-! ## Vacuum and symmetry in both stereographic charts -/

/-- **Global Two-Chart `S²` Polar 4D Pure-Vacuum Theorem for Ingoing Kerr**:
For all real parameters `(M, a) ∈ ℝ²`, both the North (`isNorth = true`) and South
(`isNorth = false`) stereographic polar 4D ingoing Kerr metrics `kerrIngoingPolarMetric4 isNorth M a`
satisfy `SatisfiesEinsteinVacuum4` (`C^∞`, Lorentzian signature `(-, +, +, +)`, `ricci4 = 0`)
on the entire positive-radius domain `kerrPositiveRadiusDomain4 = {z ∈ ℝ⁴ | 0 < z 1}`, including
across both poles `(X, Y) = (0, 0)` of `S²`. -/
theorem satisfiesEinsteinVacuum4_kerrIngoingPolarMetric4 (isNorth : Bool) (M a : ℝ) :
    SatisfiesEinsteinVacuum4 (kerrIngoingPolarMetric4 isNorth M a) kerrPositiveRadiusDomain4 := by
  let I : Set ℝ := Ioi (0 : ℝ)
  let S2 : Set (ℝ × ℝ) := I ×ˢ Ioo (-2 : ℝ) 2
  have hSig_ne : ∀ p ∈ S2, kerrSigma a p.1 p.2 ≠ 0 := by
    intro p hp
    have hr : 0 < p.1 := hp.1
    unfold kerrSigma
    exact ne_of_gt (by nlinarith [sq_pos_of_pos hr, sq_nonneg (a * p.2)])
  have hcSig : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => kerrSigma a p.1 p.2) S2 :=
    ((contDiff_fst.pow 2).add (contDiff_const.mul (contDiff_snd.pow 2))).contDiffOn
  have hcDel : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => kerrDelta M a p.1) S2 :=
    (((contDiff_fst.pow 2).sub (contDiff_const.mul contDiff_fst)).add contDiff_const).contDiffOn
  have hr : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.1) S2 := contDiff_fst.contDiffOn
  have hy : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.2) S2 := contDiff_snd.contDiffOn
  change SatisfiesEinsteinVacuum4 (stereoSym2OfPolarData4 isNorth (kerrIngoingPolarData4 M a))
    {z : Vec4 | z 1 ∈ I}
  refine satisfiesEinsteinVacuum4_stereoSym2OfPolarData4 isNorth (kerrIngoingPolarData4 M a)
    isOpen_Ioi
    ((contDiffOn_const.sub ((contDiffOn_const.mul hr).div hcSig hSig_ne)).neg)
    contDiffOn_const
    contDiffOn_const
    contDiffOn_const
    (((contDiffOn_const.mul hr).div hcSig hSig_ne))
    contDiffOn_const
    contDiffOn_const
    ((((((hr.pow 2).add contDiffOn_const).pow 2).sub
      ((contDiffOn_const.mul hcDel).mul (contDiffOn_const.sub (hy.pow 2)))).div hcSig hSig_ne))
    (((((contDiffOn_const.add hy).mul contDiffOn_const).mul
      (hcSig.add (contDiffOn_const.mul hr))).neg).div hcSig hSig_ne)
    (((((contDiffOn_const.sub hy).mul contDiffOn_const).mul
      (hcSig.add (contDiffOn_const.mul hr))).neg).div hcSig hSig_ne)
    (satisfiesEinsteinVacuum4_kerrIngoingCyl M a) ?_ ?_
  · intro r _
    simp [kerrIngoingPolarData4]
  · intro r hr
    have hr_pos : 0 < r := hr
    have hy0_sq : (poleSign isNorth) ^ 2 = 1 := poleSign_sq isNorth
    dsimp only [kerrIngoingPolarData4, kerrSigma]
    rw [hy0_sq, sub_self, mul_zero, sub_zero, mul_one]
    have hra_pos : 0 < r ^ 2 + a ^ 2 := by nlinarith [sq_pos_of_pos hr_pos, sq_nonneg a]
    exact div_pos (sq_pos_of_pos hra_pos) hra_pos

/-- Every `kerrIngoingPolarMetric4` is invariant under the half-turn `R_π` (`halfTurnPolar4`). -/
lemma pullback_halfTurnPolar4_kerrIngoingPolarMetric4 (isNorth : Bool) (M a : ℝ) (z : Vec4) :
    pullbackSym2_4 halfTurnPolar4 (kerrIngoingPolarMetric4 isNorth M a) z =
      kerrIngoingPolarMetric4 isNorth M a z := by
  have hJ : jacobianMat4 halfTurnPolar4 z =
      !![1, 0,  0,  0;
         0, 1,  0,  0;
         0, 0, -1,  0;
         0, 0,  0, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [jacobianMat4, halfTurnPolar4, mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    · exact pderiv4_coord 0 0 z
    · exact pderiv4_coord 1 0 z
    · exact pderiv4_coord 2 0 z
    · exact pderiv4_coord 3 0 z
    · exact pderiv4_coord 0 1 z
    · exact pderiv4_coord 1 1 z
    · exact pderiv4_coord 2 1 z
    · exact pderiv4_coord 3 1 z
    · rw [pderiv4_neg, pderiv4_coord 0 2 z]; simp
    · rw [pderiv4_neg, pderiv4_coord 1 2 z]; simp
    · rw [pderiv4_neg, pderiv4_coord 2 2 z]; simp
    · rw [pderiv4_neg, pderiv4_coord 3 2 z]; simp
    · rw [pderiv4_neg, pderiv4_coord 0 3 z]; simp
    · rw [pderiv4_neg, pderiv4_coord 1 3 z]; simp
    · rw [pderiv4_neg, pderiv4_coord 2 3 z]; simp
    · rw [pderiv4_neg, pderiv4_coord 3 3 z]; simp
  have hsy : stereoY isNorth (-z 2) (-z 3) = stereoY isNorth (z 2) (z 3) := by
    unfold stereoY; ring
  unfold pullbackSym2_4
  rw [hJ]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [kerrIngoingPolarMetric4, stereoSym2OfPolarData4, halfTurnPolar4,
      mkVec4_one, mkVec4_two, mkVec4_three, hsy, neg_sq, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add] <;>
    ring

/-- Levi-Civita covariant directional derivative `(∇_X Y)^σ(x) = X^μ ∂_μ Y^σ + Γ^σ_{μν} X^μ Y^ν`
of a 4D vector field `Y` along `X` with respect to `g`. -/
def covDerivVec4 (g : Sym2Field4) (X Y : Vec4 → Vec4) (x : Vec4) : Vec4 :=
  WithLp.toLp 2 fun σ : Fin 4 =>
    (∑ μ : Fin 4, X x μ * pderiv4 μ (fun w => Y w σ) x) +
      (∑ μ : Fin 4, ∑ ν : Fin 4, christoffel4 g x σ μ ν * X x μ * Y x ν)

end TruthMines.SubextremalKerrHorizonGluing
