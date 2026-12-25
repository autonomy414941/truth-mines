module

public import TruthMines.Results.SubextremalKerrHorizonGluing.Defs

/-!
# Global Two-Chart `S²` Polar 4D Pure-Vacuum Verification for Ingoing Kerr

Proves unconditionally (`0 sorry`) for all real mass and spin parameters `(M, a) ∈ ℝ²`:

1. `satisfiesEinsteinVacuum4_kerrIngoingCyl`: `cylSym2OfPolarData4 (kerrIngoingPolarData4 M a)`
   satisfies the exact 4D pure-vacuum Einstein equations (`C^∞`, Lorentzian signature `(-, +, +, +)`,
   `ricci4 = 0`) on `{x ∈ ℝ⁴ | 0 < x 1 ∧ |x 2| < 1}`.
2. `satisfiesEinsteinVacuum4_kerrIngoingPolarMetric4` & `covDerivRicci4_kerrIngoingPolarMetric4_eq_zero`:
   Both the North (`isNorth = true`) and South (`isNorth = false`) stereographic polar 4D ingoing
   Kerr metrics `kerrIngoingPolarMetric4 isNorth M a` satisfy `SatisfiesEinsteinVacuum4` and
   `covDerivRicci4 = 0` everywhere on `kerrPositiveRadiusDomain4 = {z ∈ ℝ⁴ | 0 < z 1}`, including
   across both poles `(X, Y) = (0, 0)` of `S²`, and are `R_π`-invariant
   (`pullback_halfTurnPolar4_kerrIngoingPolarMetric4`).
-/

@[expose] public section

noncomputable section

open Filter Finset Function Matrix Real Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

set_option linter.unusedSimpArgs false

/-! ### 1. Cylindrical ingoing Kerr domain, smoothness, Lorentzian signature, and inverse matrix -/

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

/-- Factored denominator `(1 - y²)^b * (r² + a² y²)^c` on `kerrIngoingCylDomain4`. -/
private def kerrDen (a : ℝ) (b c : ℕ) (r y : ℝ) : ℝ :=
  (1 - y ^ 2) ^ b * (r ^ 2 + a ^ 2 * y ^ 2) ^ c

private lemma kerrDen_ne_zero (a : ℝ) (b c : ℕ) {x : Vec4} (hx : x ∈ kerrIngoingCylDomain4) :
    kerrDen a b c (x 1) (x 2) ≠ 0 := by
  rcases kerrCyl_denoms a hx with ⟨_, _, hs, hSig⟩
  exact mul_ne_zero (pow_ne_zero b hs) (pow_ne_zero c hSig)

private lemma contDiffOn_kerrDen_vec4 (a : ℝ) (b c : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec4 => kerrDen a b c (x 1) (x 2)) kerrIngoingCylDomain4 := by
  unfold kerrDen
  have cr := contDiffOn_coord4 (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) 1 kerrIngoingCylDomain4
  have cy := contDiffOn_coord4 (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) 2 kerrIngoingCylDomain4
  exact ((contDiffOn_const.sub (cy.pow 2)).pow b).mul
    (((cr.pow 2).add (contDiffOn_const.mul (cy.pow 2))).pow c)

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

/-! ### 2. Rational partial-derivative engine, Christoffel symbols, and `ricci4 = 0` -/

private def kerrDenDerivR (a : ℝ) (b c : ℕ) (r y : ℝ) : ℝ :=
  (1 - y ^ 2) ^ b * ((c : ℝ) * (r ^ 2 + a ^ 2 * y ^ 2) ^ (c - 1) * (2 * r))

private def kerrDenDerivY (a : ℝ) (b c : ℕ) (r y : ℝ) : ℝ :=
  ((b : ℝ) * (1 - y ^ 2) ^ (b - 1) * (-2 * y)) * (r ^ 2 + a ^ 2 * y ^ 2) ^ c +
    (1 - y ^ 2) ^ b * ((c : ℝ) * (r ^ 2 + a ^ 2 * y ^ 2) ^ (c - 1) * (2 * a ^ 2 * y))

private lemma hasDerivAt_kerrDen_R (a : ℝ) (b c : ℕ) (r y : ℝ) :
    HasDerivAt (fun s => kerrDen a b c s y) (kerrDenDerivR a b c r y) r := by
  unfold kerrDen kerrDenDerivR
  have h1 : HasDerivAt (fun _ : ℝ => (1 - y ^ 2) ^ b) 0 r := hasDerivAt_const r _
  have h2_base : HasDerivAt (fun s : ℝ => s ^ 2 + a ^ 2 * y ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).add_const (a ^ 2 * y ^ 2)
  exact (h1.fun_mul (h2_base.fun_pow c)).congr_deriv (by ring)

private lemma hasDerivAt_kerrDen_Y (a : ℝ) (b c : ℕ) (r y : ℝ) :
    HasDerivAt (fun s => kerrDen a b c r s) (kerrDenDerivY a b c r y) y := by
  unfold kerrDen kerrDenDerivY
  have h1_base : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-2 * y) y := by
    simpa using (hasDerivAt_pow 2 y).const_sub (1 : ℝ)
  have h2_base : HasDerivAt (fun s : ℝ => r ^ 2 + a ^ 2 * s ^ 2) (2 * a ^ 2 * y) y := by
    have hm : HasDerivAt (fun s : ℝ => a ^ 2 * s ^ 2) (2 * a ^ 2 * y) y :=
      ((hasDerivAt_pow 2 y).const_mul (a ^ 2)).congr_deriv (by ring)
    simpa using hm.const_add (r ^ 2)
  exact ((h1_base.fun_pow b).fun_mul (h2_base.fun_pow c)).congr_deriv (by ring)

private def poly8 (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℝ) (s : ℝ) : ℝ :=
  c0 + c1 * s + c2 * s ^ 2 + c3 * s ^ 3 + c4 * s ^ 4 +
    c5 * s ^ 5 + c6 * s ^ 6 + c7 * s ^ 7 + c8 * s ^ 8

private def poly8' (c1 c2 c3 c4 c5 c6 c7 c8 : ℝ) (s : ℝ) : ℝ :=
  c1 + 2 * c2 * s + 3 * c3 * s ^ 2 + 4 * c4 * s ^ 3 +
    5 * c5 * s ^ 4 + 6 * c6 * s ^ 5 + 7 * c7 * s ^ 6 + 8 * c8 * s ^ 7

private lemma hasDerivAt_poly8 (c0 c1 c2 c3 c4 c5 c6 c7 c8 s : ℝ) :
    HasDerivAt (poly8 c0 c1 c2 c3 c4 c5 c6 c7 c8) (poly8' c1 c2 c3 c4 c5 c6 c7 c8 s) s := by
  unfold poly8 poly8'
  have h1 := (hasDerivAt_id s).const_mul c1
  have h2 := (hasDerivAt_pow 2 s).const_mul c2
  have h3 := (hasDerivAt_pow 3 s).const_mul c3
  have h4 := (hasDerivAt_pow 4 s).const_mul c4
  have h5 := (hasDerivAt_pow 5 s).const_mul c5
  have h6 := (hasDerivAt_pow 6 s).const_mul c6
  have h7 := (hasDerivAt_pow 7 s).const_mul c7
  have h8 := (hasDerivAt_pow 8 s).const_mul c8
  convert ((((((((hasDerivAt_const s c0).fun_add h1).fun_add h2).fun_add h3).fun_add h4).fun_add
    h5).fun_add h6).fun_add h7).fun_add h8 using 1
  norm_num; ring

private lemma pderiv4_one_kerrPoly8 (a : ℝ) (b c : ℕ)
    (c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ : ℝ → ℝ)
    (hc : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ =>
      poly8 (c₀ p.2) (c₁ p.2) (c₂ p.2) (c₃ p.2) (c₄ p.2) (c₅ p.2) (c₆ p.2) (c₇ p.2) (c₈ p.2) p.1))
    {x : Vec4} (hx : x ∈ kerrIngoingCylDomain4) :
    let P := fun r y => poly8 (c₀ y) (c₁ y) (c₂ y) (c₃ y) (c₄ y) (c₅ y) (c₆ y) (c₇ y) (c₈ y) r
    let PR := poly8' (c₁ (x 2)) (c₂ (x 2)) (c₃ (x 2)) (c₄ (x 2)) (c₅ (x 2))
      (c₆ (x 2)) (c₇ (x 2)) (c₈ (x 2)) (x 1)
    pderiv4 1 (fun w : Vec4 => P (w 1) (w 2) / kerrDen a b c (w 1) (w 2)) x =
      (PR * kerrDen a b c (x 1) (x 2) -
        P (x 1) (x 2) * kerrDenDerivR a b c (x 1) (x 2)) /
        (kerrDen a b c (x 1) (x 2)) ^ 2 := by
  dsimp only
  have hden0 := kerrDen_ne_zero a b c hx
  have hP_cd : ContDiff ℝ (⊤ : ℕ∞) (fun w : Vec4 =>
      poly8 (c₀ (w 2)) (c₁ (w 2)) (c₂ (w 2)) (c₃ (w 2)) (c₄ (w 2))
        (c₅ (w 2)) (c₆ (w 2)) (c₇ (w 2)) (c₈ (w 2)) (w 1)) :=
    hc.comp ((contDiff_coord4 1).prodMk (contDiff_coord4 2))
  have hD_cd := (contDiffOn_kerrDen_vec4 a b c).contDiffAt
    (isOpen_kerrIngoingCylDomain4.mem_nhds hx)
  have hdiff : DifferentiableAt ℝ (fun w : Vec4 =>
      poly8 (c₀ (w 2)) (c₁ (w 2)) (c₂ (w 2)) (c₃ (w 2)) (c₄ (w 2))
        (c₅ (w 2)) (c₆ (w 2)) (c₇ (w 2)) (c₈ (w 2)) (w 1) /
        kerrDen a b c (w 1) (w 2)) x :=
    (hP_cd.contDiffAt.div hD_cd hden0).differentiableAt (by simp)
  refine pderiv4_eq_of_hasDerivAt hdiff ?_
  have hsh : (fun t : ℝ =>
      poly8 (c₀ ((x + t • basisVec4 1) 2)) (c₁ ((x + t • basisVec4 1) 2))
        (c₂ ((x + t • basisVec4 1) 2)) (c₃ ((x + t • basisVec4 1) 2))
        (c₄ ((x + t • basisVec4 1) 2)) (c₅ ((x + t • basisVec4 1) 2))
        (c₆ ((x + t • basisVec4 1) 2)) (c₇ ((x + t • basisVec4 1) 2))
        (c₈ ((x + t • basisVec4 1) 2)) ((x + t • basisVec4 1) 1) /
      kerrDen a b c ((x + t • basisVec4 1) 1) ((x + t • basisVec4 1) 2)) =
      (fun s : ℝ => poly8 (c₀ (x 2)) (c₁ (x 2)) (c₂ (x 2)) (c₃ (x 2)) (c₄ (x 2))
        (c₅ (x 2)) (c₆ (x 2)) (c₇ (x 2)) (c₈ (x 2)) s / kerrDen a b c s (x 2)) ∘
        (fun t : ℝ => x 1 + t) := by
    ext t; simp [Function.comp, basisVec4_apply]
  rw [hsh]
  have hnum_hd := hasDerivAt_poly8 (c₀ (x 2)) (c₁ (x 2)) (c₂ (x 2)) (c₃ (x 2)) (c₄ (x 2))
    (c₅ (x 2)) (c₆ (x 2)) (c₇ (x 2)) (c₈ (x 2)) (x 1)
  have hden_hd := hasDerivAt_kerrDen_R a b c (x 1) (x 2)
  have hq := hnum_hd.div hden_hd hden0
  have hl : HasDerivAt (fun t : ℝ => x 1 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (x 1)
  have hq0 : HasDerivAt
      (fun s : ℝ => poly8 (c₀ (x 2)) (c₁ (x 2)) (c₂ (x 2)) (c₃ (x 2)) (c₄ (x 2))
        (c₅ (x 2)) (c₆ (x 2)) (c₇ (x 2)) (c₈ (x 2)) s / kerrDen a b c s (x 2))
      ((poly8' (c₁ (x 2)) (c₂ (x 2)) (c₃ (x 2)) (c₄ (x 2)) (c₅ (x 2))
          (c₆ (x 2)) (c₇ (x 2)) (c₈ (x 2)) (x 1) * kerrDen a b c (x 1) (x 2) -
        poly8 (c₀ (x 2)) (c₁ (x 2)) (c₂ (x 2)) (c₃ (x 2)) (c₄ (x 2))
          (c₅ (x 2)) (c₆ (x 2)) (c₇ (x 2)) (c₈ (x 2)) (x 1) *
          kerrDenDerivR a b c (x 1) (x 2)) /
        (kerrDen a b c (x 1) (x 2)) ^ 2) (x 1 + 0) := by
    rw [add_zero]; convert hq using 1
  exact (HasDerivAt.comp (0 : ℝ) hq0 hl).congr_deriv (mul_one _)

private lemma pderiv4_two_kerrPoly8 (a : ℝ) (b c : ℕ)
    (d₀ d₁ d₂ d₃ d₄ d₅ d₆ d₇ d₈ : ℝ → ℝ)
    (hd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ =>
      poly8 (d₀ p.1) (d₁ p.1) (d₂ p.1) (d₃ p.1) (d₄ p.1) (d₅ p.1) (d₆ p.1) (d₇ p.1) (d₈ p.1) p.2))
    {x : Vec4} (hx : x ∈ kerrIngoingCylDomain4) :
    let P := fun r y => poly8 (d₀ r) (d₁ r) (d₂ r) (d₃ r) (d₄ r) (d₅ r) (d₆ r) (d₇ r) (d₈ r) y
    let PY := poly8' (d₁ (x 1)) (d₂ (x 1)) (d₃ (x 1)) (d₄ (x 1)) (d₅ (x 1))
      (d₆ (x 1)) (d₇ (x 1)) (d₈ (x 1)) (x 2)
    pderiv4 2 (fun w : Vec4 => P (w 1) (w 2) / kerrDen a b c (w 1) (w 2)) x =
      (PY * kerrDen a b c (x 1) (x 2) -
        P (x 1) (x 2) * kerrDenDerivY a b c (x 1) (x 2)) /
        (kerrDen a b c (x 1) (x 2)) ^ 2 := by
  dsimp only
  have hden0 := kerrDen_ne_zero a b c hx
  have hP_cd : ContDiff ℝ (⊤ : ℕ∞) (fun w : Vec4 =>
      poly8 (d₀ (w 1)) (d₁ (w 1)) (d₂ (w 1)) (d₃ (w 1)) (d₄ (w 1))
        (d₅ (w 1)) (d₆ (w 1)) (d₇ (w 1)) (d₈ (w 1)) (w 2)) :=
    hd.comp ((contDiff_coord4 1).prodMk (contDiff_coord4 2))
  have hD_cd := (contDiffOn_kerrDen_vec4 a b c).contDiffAt
    (isOpen_kerrIngoingCylDomain4.mem_nhds hx)
  have hdiff : DifferentiableAt ℝ (fun w : Vec4 =>
      poly8 (d₀ (w 1)) (d₁ (w 1)) (d₂ (w 1)) (d₃ (w 1)) (d₄ (w 1))
        (d₅ (w 1)) (d₆ (w 1)) (d₇ (w 1)) (d₈ (w 1)) (w 2) /
        kerrDen a b c (w 1) (w 2)) x :=
    (hP_cd.contDiffAt.div hD_cd hden0).differentiableAt (by simp)
  refine pderiv4_eq_of_hasDerivAt hdiff ?_
  have hsh : (fun t : ℝ =>
      poly8 (d₀ ((x + t • basisVec4 2) 1)) (d₁ ((x + t • basisVec4 2) 1))
        (d₂ ((x + t • basisVec4 2) 1)) (d₃ ((x + t • basisVec4 2) 1))
        (d₄ ((x + t • basisVec4 2) 1)) (d₅ ((x + t • basisVec4 2) 1))
        (d₆ ((x + t • basisVec4 2) 1)) (d₇ ((x + t • basisVec4 2) 1))
        (d₈ ((x + t • basisVec4 2) 1)) ((x + t • basisVec4 2) 2) /
      kerrDen a b c ((x + t • basisVec4 2) 1) ((x + t • basisVec4 2) 2)) =
      (fun s : ℝ => poly8 (d₀ (x 1)) (d₁ (x 1)) (d₂ (x 1)) (d₃ (x 1)) (d₄ (x 1))
        (d₅ (x 1)) (d₆ (x 1)) (d₇ (x 1)) (d₈ (x 1)) s / kerrDen a b c (x 1) s) ∘
        (fun t : ℝ => x 2 + t) := by
    ext t; simp [Function.comp, basisVec4_apply]
  rw [hsh]
  have hnum_hd := hasDerivAt_poly8 (d₀ (x 1)) (d₁ (x 1)) (d₂ (x 1)) (d₃ (x 1)) (d₄ (x 1))
    (d₅ (x 1)) (d₆ (x 1)) (d₇ (x 1)) (d₈ (x 1)) (x 2)
  have hden_hd := hasDerivAt_kerrDen_Y a b c (x 1) (x 2)
  have hq := hnum_hd.div hden_hd hden0
  have hl : HasDerivAt (fun t : ℝ => x 2 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (x 2)
  have hq0 : HasDerivAt
      (fun s : ℝ => poly8 (d₀ (x 1)) (d₁ (x 1)) (d₂ (x 1)) (d₃ (x 1)) (d₄ (x 1))
        (d₅ (x 1)) (d₆ (x 1)) (d₇ (x 1)) (d₈ (x 1)) s / kerrDen a b c (x 1) s)
      ((poly8' (d₁ (x 1)) (d₂ (x 1)) (d₃ (x 1)) (d₄ (x 1)) (d₅ (x 1))
          (d₆ (x 1)) (d₇ (x 1)) (d₈ (x 1)) (x 2) * kerrDen a b c (x 1) (x 2) -
        poly8 (d₀ (x 1)) (d₁ (x 1)) (d₂ (x 1)) (d₃ (x 1)) (d₄ (x 1))
          (d₅ (x 1)) (d₆ (x 1)) (d₇ (x 1)) (d₈ (x 1)) (x 2) *
          kerrDenDerivY a b c (x 1) (x 2)) /
        (kerrDen a b c (x 1) (x 2)) ^ 2) (x 2 + 0) := by
    rw [add_zero]; convert hq using 1
  exact (HasDerivAt.comp (0 : ℝ) hq0 hl).congr_deriv (mul_one _)

private def kerrMetricDeriv_1 (M a : ℝ) (x : Vec4) (i j : Fin 4) : ℝ :=
  let r := x 1; let y := x 2
  if i = 0 ∧ j = 0 then (2*M*a ^ 2*y ^ 2 - 2*M*r ^ 2) / kerrDen a 0 2 r y
  else if i = 0 ∧ j = 3 then (2*M*a ^ 3*y ^ 4 - 2*M*a ^ 3*y ^ 2 - 2*M*a*r ^ 2*y ^ 2 + 2*M*a*r ^ 2) / kerrDen a 0 2 r y
  else if i = 2 ∧ j = 2 then (2*r) / kerrDen a 1 0 r y
  else if i = 3 ∧ j = 0 then (2*M*a ^ 3*y ^ 4 - 2*M*a ^ 3*y ^ 2 - 2*M*a*r ^ 2*y ^ 2 + 2*M*a*r ^ 2) / kerrDen a 0 2 r y
  else if i = 3 ∧ j = 3 then (2*M*a ^ 4*y ^ 6 - 4*M*a ^ 4*y ^ 4 + 2*M*a ^ 4*y ^ 2 - 2*M*a ^ 2*r ^ 2*y ^ 4 + 4*M*a ^ 2*r ^ 2*y ^ 2 - 2*M*a ^ 2*r ^ 2 - 2*a ^ 4*r*y ^ 6 + 2*a ^ 4*r*y ^ 4 - 4*a ^ 2*r ^ 3*y ^ 4 + 4*a ^ 2*r ^ 3*y ^ 2 - 2*r ^ 5*y ^ 2 + 2*r ^ 5) / kerrDen a 0 2 r y
  else 0

private def kerrMetricDeriv_2 (M a : ℝ) (x : Vec4) (i j : Fin 4) : ℝ :=
  let r := x 1; let y := x 2
  if i = 0 ∧ j = 0 then (-4*M*a ^ 2*r*y) / kerrDen a 0 2 r y
  else if i = 0 ∧ j = 3 then (4*M*a ^ 3*r*y + 4*M*a*r ^ 3*y) / kerrDen a 0 2 r y
  else if i = 1 ∧ j = 3 then (2*a*y) / kerrDen a 0 0 r y
  else if i = 2 ∧ j = 2 then (2*a ^ 2*y + 2*r ^ 2*y) / kerrDen a 2 0 r y
  else if i = 3 ∧ j = 0 then (4*M*a ^ 3*r*y + 4*M*a*r ^ 3*y) / kerrDen a 0 2 r y
  else if i = 3 ∧ j = 1 then (2*a*y) / kerrDen a 0 0 r y
  else if i = 3 ∧ j = 3 then (4*M*a ^ 4*r*y ^ 5 - 4*M*a ^ 4*r*y + 8*M*a ^ 2*r ^ 3*y ^ 3 - 8*M*a ^ 2*r ^ 3*y - 2*a ^ 6*y ^ 5 - 2*a ^ 4*r ^ 2*y ^ 5 - 4*a ^ 4*r ^ 2*y ^ 3 - 4*a ^ 2*r ^ 4*y ^ 3 - 2*a ^ 2*r ^ 4*y - 2*r ^ 6*y) / kerrDen a 0 2 r y
  else 0

private def kerrMetricDeriv (M a : ℝ) (x : Vec4) (lam i j : Fin 4) : ℝ :=
  if lam = 1 then kerrMetricDeriv_1 M a x i j
  else if lam = 2 then kerrMetricDeriv_2 M a x i j
  else 0

private lemma pderiv4_kerrIngoingCyl_le (M a : ℝ) {x : Vec4} (hx : x ∈ kerrIngoingCylDomain4)
    (lam μ ν : Fin 4) (hle : μ ≤ ν) :
    pderiv4 lam (fun w => kerrIngoingCylMetric4 M a w μ ν) x =
      kerrMetricDeriv M a x lam μ ν := by
  rcases kerrCyl_denoms a hx with ⟨_, _, hs_ne, hSig_ne⟩
  have hd_entry : DifferentiableAt ℝ (fun w => kerrIngoingCylMetric4 M a w μ ν) x :=
    ((contDiffOn_kerrIngoingCylMetric4 M a μ ν).contDiffAt
      (isOpen_kerrIngoingCylDomain4.mem_nhds hx)).differentiableAt (by simp)
  fin_cases lam <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at hd_entry ⊢
  · have h0 : pderiv4 0 (fun w => kerrIngoingCylMetric4 M a w μ ν) x = 0 :=
      pderiv4_eq_zero_of_indep hd_entry fun t => by
        fin_cases μ <;> fin_cases ν <;>
          simp [kerrIngoingCylMetric4, cylSym2OfPolarData4, kerrIngoingPolarData4, basisVec4_apply]
    rw [h0]; simp [kerrMetricDeriv]
  · fin_cases μ <;> fin_cases ν <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at hle hd_entry ⊢ <;>
      try (exfalso; revert hle; decide)
    · have hfn : (fun w : Vec4 => kerrIngoingCylMetric4 M a w 0 0) =ᶠ[𝓝 x]
          (fun w : Vec4 => poly8 ((fun y => (-a ^ 2*y ^ 2 : ℝ)) (w 2)) ((fun y => (2*M : ℝ)) (w 2)) ((fun y => (-1 : ℝ)) (w 2)) ((fun y => (0 : ℝ)) (w 2)) ((fun y => (0 : ℝ)) (w 2)) ((fun y => (0 : ℝ)) (w 2)) ((fun y => (0 : ℝ)) (w 2)) ((fun y => (0 : ℝ)) (w 2)) ((fun y => (0 : ℝ)) (w 2)) (w 1) / kerrDen a 0 1 (w 1) (w 2)) := by
        filter_upwards [isOpen_kerrIngoingCylDomain4.mem_nhds hx] with w hw
        rcases kerrCyl_denoms a hw with ⟨_, _, hs, hS⟩
        simp only [kerrIngoingCylMetric4, cylSym2OfPolarData4, kerrIngoingPolarData4, kerrSigma, kerrDelta, poly8, kerrDen, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
        apply sub_eq_zero.mp; field_simp [hs, hS]; ring
      rw [pderiv4_eq_of_eventuallyEq hfn 1]
      rw [pderiv4_one_kerrPoly8 a 0 1 (fun y => (-a ^ 2*y ^ 2 : ℝ)) (fun y => (2*M : ℝ)) (fun y => (-1 : ℝ)) (fun y => (0 : ℝ)) (fun y => (0 : ℝ)) (fun y => (0 : ℝ)) (fun y => (0 : ℝ)) (fun y => (0 : ℝ)) (fun y => (0 : ℝ)) (by dsimp [poly8]; fun_prop) hx]
      simp only [kerrMetricDeriv, kerrMetricDeriv_1, poly8, poly8', kerrDen, kerrDenDerivR, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]
      generalize hS : (x 1) ^ 2 + a ^ 2 * (x 2) ^ 2 = S at hSig_ne ⊢
      apply sub_eq_zero.mp; field_simp [hs_ne, hSig_ne]; try rw [← hS]
      ring
    · rw [pderiv4_eq_zero_of_indep hd_entry fun t => by
          simp [kerrIngoingCylMetric4, cylSym2OfPolarData4, kerrIngoingPolarData4, basisVec4_apply]]
      simp [kerrMetricDeriv, kerrMetricDeriv_1]
    · rw [pderiv4_eq_zero_of_indep hd_entry fun t => by
          simp [kerrIngoingCylMetric4, cylSym2OfPolarData4, kerrIngoingPolarData4, basisVec4_apply]]
      simp [kerrMetricDeriv, kerrMetricDeriv_1]
    · have hfn : (fun w : Vec4 => kerrIngoingCylMetric4 M a w 0 3) =ᶠ[𝓝 x]
          (fun w : Vec4 => poly8 ((fun y => (0 : ℝ)) (w 2)) ((fun y => (2*M*a*y ^ 2 - 2*M*a : ℝ)) (w 2)) ((fun y => (0 : ℝ)) (w 2)) ((fun y => (0 : ℝ)) (w 2)) ((fun y => (0 : ℝ)) (w 2)) ((fun y => (0 : ℝ)) (w 2)) ((fun y => (0 : ℝ)) (w 2)) ((fun y => (0 : ℝ)) (w 2)) ((fun y => (0 : ℝ)) (w 2)) (w 1) / kerrDen a 0 1 (w 1) (w 2)) := by
        filter_upwards [isOpen_kerrIngoingCylDomain4.mem_nhds hx] with w hw
        rcases kerrCyl_denoms a hw with ⟨_, _, hs, hS⟩
        simp only [kerrIngoingCylMetric4, cylSym2OfPolarData4, kerrIngoingPolarData4, kerrSigma, kerrDelta, poly8, kerrDen, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
        apply sub_eq_zero.mp; field_simp [hs, hS]; ring
      rw [pderiv4_eq_of_eventuallyEq hfn 1]
      rw [pderiv4_one_kerrPoly8 a 0 1 (fun y => (0 : ℝ)) (fun y => (2*M*a*y ^ 2 - 2*M*a : ℝ)) (fun y => (0 : ℝ)) (fun y => (0 : ℝ)) (fun y => (0 : ℝ)) (fun y => (0 : ℝ)) (fun y => (0 : ℝ)) (fun y => (0 : ℝ)) (fun y => (0 : ℝ)) (by dsimp [poly8]; fun_prop) hx]
      simp only [kerrMetricDeriv, kerrMetricDeriv_1, poly8, poly8', kerrDen, kerrDenDerivR, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]
      generalize hS : (x 1) ^ 2 + a ^ 2 * (x 2) ^ 2 = S at hSig_ne ⊢
      apply sub_eq_zero.mp; field_simp [hs_ne, hSig_ne]; try rw [← hS]
      ring
    · rw [pderiv4_eq_zero_of_indep hd_entry fun t => by
          simp [kerrIngoingCylMetric4, cylSym2OfPolarData4, kerrIngoingPolarData4, basisVec4_apply]]
      simp [kerrMetricDeriv, kerrMetricDeriv_1]
    · rw [pderiv4_eq_zero_of_indep hd_entry fun t => by
          simp [kerrIngoingCylMetric4, cylSym2OfPolarData4, kerrIngoingPolarData4, basisVec4_apply]]
      simp [kerrMetricDeriv, kerrMetricDeriv_1]
    · rw [pderiv4_eq_zero_of_indep hd_entry fun t => by
          simp [kerrIngoingCylMetric4, cylSym2OfPolarData4, kerrIngoingPolarData4, basisVec4_apply]]
      simp [kerrMetricDeriv, kerrMetricDeriv_1]
    · have hfn : (fun w : Vec4 => kerrIngoingCylMetric4 M a w 2 2) =ᶠ[𝓝 x]
          (fun w : Vec4 => poly8 ((fun y => (a ^ 2*y ^ 2 : ℝ)) (w 2)) ((fun y => (0 : ℝ)) (w 2)) ((fun y => (1 : ℝ)) (w 2)) ((fun y => (0 : ℝ)) (w 2)) ((fun y => (0 : ℝ)) (w 2)) ((fun y => (0 : ℝ)) (w 2)) ((fun y => (0 : ℝ)) (w 2)) ((fun y => (0 : ℝ)) (w 2)) ((fun y => (0 : ℝ)) (w 2)) (w 1) / kerrDen a 1 0 (w 1) (w 2)) := by
        filter_upwards [isOpen_kerrIngoingCylDomain4.mem_nhds hx] with w hw
        rcases kerrCyl_denoms a hw with ⟨_, _, hs, hS⟩
        simp only [kerrIngoingCylMetric4, cylSym2OfPolarData4, kerrIngoingPolarData4, kerrSigma, kerrDelta, poly8, kerrDen, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
        apply sub_eq_zero.mp; field_simp [hs, hS]; ring
      rw [pderiv4_eq_of_eventuallyEq hfn 1]
      rw [pderiv4_one_kerrPoly8 a 1 0 (fun y => (a ^ 2*y ^ 2 : ℝ)) (fun y => (0 : ℝ)) (fun y => (1 : ℝ)) (fun y => (0 : ℝ)) (fun y => (0 : ℝ)) (fun y => (0 : ℝ)) (fun y => (0 : ℝ)) (fun y => (0 : ℝ)) (fun y => (0 : ℝ)) (by dsimp [poly8]; fun_prop) hx]
      simp only [kerrMetricDeriv, kerrMetricDeriv_1, poly8, poly8', kerrDen, kerrDenDerivR, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]
      generalize hS : (x 1) ^ 2 + a ^ 2 * (x 2) ^ 2 = S at hSig_ne ⊢
      apply sub_eq_zero.mp; field_simp [hs_ne, hSig_ne]; try rw [← hS]
      ring
    · rw [pderiv4_eq_zero_of_indep hd_entry fun t => by
          simp [kerrIngoingCylMetric4, cylSym2OfPolarData4, kerrIngoingPolarData4, basisVec4_apply]]
      simp [kerrMetricDeriv, kerrMetricDeriv_1]
    · have hfn : (fun w : Vec4 => kerrIngoingCylMetric4 M a w 3 3) =ᶠ[𝓝 x]
          (fun w : Vec4 => poly8 ((fun y => (-a ^ 4*y ^ 4 + a ^ 4*y ^ 2 : ℝ)) (w 2)) ((fun y => (2*M*a ^ 2*y ^ 4 - 4*M*a ^ 2*y ^ 2 + 2*M*a ^ 2 : ℝ)) (w 2)) ((fun y => (-a ^ 2*y ^ 4 + a ^ 2 : ℝ)) (w 2)) ((fun y => (0 : ℝ)) (w 2)) ((fun y => (1 - y ^ 2 : ℝ)) (w 2)) ((fun y => (0 : ℝ)) (w 2)) ((fun y => (0 : ℝ)) (w 2)) ((fun y => (0 : ℝ)) (w 2)) ((fun y => (0 : ℝ)) (w 2)) (w 1) / kerrDen a 0 1 (w 1) (w 2)) := by
        filter_upwards [isOpen_kerrIngoingCylDomain4.mem_nhds hx] with w hw
        rcases kerrCyl_denoms a hw with ⟨_, _, hs, hS⟩
        simp only [kerrIngoingCylMetric4, cylSym2OfPolarData4, kerrIngoingPolarData4, kerrSigma, kerrDelta, poly8, kerrDen, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
        apply sub_eq_zero.mp; field_simp [hs, hS]; ring
      rw [pderiv4_eq_of_eventuallyEq hfn 1]
      rw [pderiv4_one_kerrPoly8 a 0 1 (fun y => (-a ^ 4*y ^ 4 + a ^ 4*y ^ 2 : ℝ)) (fun y => (2*M*a ^ 2*y ^ 4 - 4*M*a ^ 2*y ^ 2 + 2*M*a ^ 2 : ℝ)) (fun y => (-a ^ 2*y ^ 4 + a ^ 2 : ℝ)) (fun y => (0 : ℝ)) (fun y => (1 - y ^ 2 : ℝ)) (fun y => (0 : ℝ)) (fun y => (0 : ℝ)) (fun y => (0 : ℝ)) (fun y => (0 : ℝ)) (by dsimp [poly8]; fun_prop) hx]
      simp only [kerrMetricDeriv, kerrMetricDeriv_1, poly8, poly8', kerrDen, kerrDenDerivR, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]
      generalize hS : (x 1) ^ 2 + a ^ 2 * (x 2) ^ 2 = S at hSig_ne ⊢
      apply sub_eq_zero.mp; field_simp [hs_ne, hSig_ne]; try rw [← hS]
      ring
  · fin_cases μ <;> fin_cases ν <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at hle hd_entry ⊢ <;>
      try (exfalso; revert hle; decide)
    · have hfn : (fun w : Vec4 => kerrIngoingCylMetric4 M a w 0 0) =ᶠ[𝓝 x]
          (fun w : Vec4 => poly8 ((fun r => (2*M*r - r ^ 2 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) ((fun r => (-a ^ 2 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) (w 2) / kerrDen a 0 1 (w 1) (w 2)) := by
        filter_upwards [isOpen_kerrIngoingCylDomain4.mem_nhds hx] with w hw
        rcases kerrCyl_denoms a hw with ⟨_, _, hs, hS⟩
        simp only [kerrIngoingCylMetric4, cylSym2OfPolarData4, kerrIngoingPolarData4, kerrSigma, kerrDelta, poly8, kerrDen, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
        apply sub_eq_zero.mp; field_simp [hs, hS]; ring
      rw [pderiv4_eq_of_eventuallyEq hfn 2]
      rw [pderiv4_two_kerrPoly8 a 0 1 (fun r => (2*M*r - r ^ 2 : ℝ)) (fun r => (0 : ℝ)) (fun r => (-a ^ 2 : ℝ)) (fun r => (0 : ℝ)) (fun r => (0 : ℝ)) (fun r => (0 : ℝ)) (fun r => (0 : ℝ)) (fun r => (0 : ℝ)) (fun r => (0 : ℝ)) (by dsimp [poly8]; fun_prop) hx]
      simp only [kerrMetricDeriv, kerrMetricDeriv_2, poly8, poly8', kerrDen, kerrDenDerivY, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]
      generalize hS : (x 1) ^ 2 + a ^ 2 * (x 2) ^ 2 = S at hSig_ne ⊢
      apply sub_eq_zero.mp; field_simp [hs_ne, hSig_ne]; try rw [← hS]
      ring
    · rw [pderiv4_eq_zero_of_indep hd_entry fun t => by
          simp [kerrIngoingCylMetric4, cylSym2OfPolarData4, kerrIngoingPolarData4, basisVec4_apply]]
      simp [kerrMetricDeriv, kerrMetricDeriv_2]
    · rw [pderiv4_eq_zero_of_indep hd_entry fun t => by
          simp [kerrIngoingCylMetric4, cylSym2OfPolarData4, kerrIngoingPolarData4, basisVec4_apply]]
      simp [kerrMetricDeriv, kerrMetricDeriv_2]
    · have hfn : (fun w : Vec4 => kerrIngoingCylMetric4 M a w 0 3) =ᶠ[𝓝 x]
          (fun w : Vec4 => poly8 ((fun r => (-2*M*a*r : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) ((fun r => (2*M*a*r : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) (w 2) / kerrDen a 0 1 (w 1) (w 2)) := by
        filter_upwards [isOpen_kerrIngoingCylDomain4.mem_nhds hx] with w hw
        rcases kerrCyl_denoms a hw with ⟨_, _, hs, hS⟩
        simp only [kerrIngoingCylMetric4, cylSym2OfPolarData4, kerrIngoingPolarData4, kerrSigma, kerrDelta, poly8, kerrDen, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
        apply sub_eq_zero.mp; field_simp [hs, hS]; ring
      rw [pderiv4_eq_of_eventuallyEq hfn 2]
      rw [pderiv4_two_kerrPoly8 a 0 1 (fun r => (-2*M*a*r : ℝ)) (fun r => (0 : ℝ)) (fun r => (2*M*a*r : ℝ)) (fun r => (0 : ℝ)) (fun r => (0 : ℝ)) (fun r => (0 : ℝ)) (fun r => (0 : ℝ)) (fun r => (0 : ℝ)) (fun r => (0 : ℝ)) (by dsimp [poly8]; fun_prop) hx]
      simp only [kerrMetricDeriv, kerrMetricDeriv_2, poly8, poly8', kerrDen, kerrDenDerivY, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]
      generalize hS : (x 1) ^ 2 + a ^ 2 * (x 2) ^ 2 = S at hSig_ne ⊢
      apply sub_eq_zero.mp; field_simp [hs_ne, hSig_ne]; try rw [← hS]
      ring
    · rw [pderiv4_eq_zero_of_indep hd_entry fun t => by
          simp [kerrIngoingCylMetric4, cylSym2OfPolarData4, kerrIngoingPolarData4, basisVec4_apply]]
      simp [kerrMetricDeriv, kerrMetricDeriv_2]
    · rw [pderiv4_eq_zero_of_indep hd_entry fun t => by
          simp [kerrIngoingCylMetric4, cylSym2OfPolarData4, kerrIngoingPolarData4, basisVec4_apply]]
      simp [kerrMetricDeriv, kerrMetricDeriv_2]
    · have hfn : (fun w : Vec4 => kerrIngoingCylMetric4 M a w 1 3) =ᶠ[𝓝 x]
          (fun w : Vec4 => poly8 ((fun r => (-a : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) ((fun r => (a : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) (w 2) / kerrDen a 0 0 (w 1) (w 2)) := by
        filter_upwards [isOpen_kerrIngoingCylDomain4.mem_nhds hx] with w hw
        rcases kerrCyl_denoms a hw with ⟨_, _, hs, hS⟩
        simp only [kerrIngoingCylMetric4, cylSym2OfPolarData4, kerrIngoingPolarData4, kerrSigma, kerrDelta, poly8, kerrDen, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
        apply sub_eq_zero.mp; field_simp [hs, hS]; ring
      rw [pderiv4_eq_of_eventuallyEq hfn 2]
      rw [pderiv4_two_kerrPoly8 a 0 0 (fun r => (-a : ℝ)) (fun r => (0 : ℝ)) (fun r => (a : ℝ)) (fun r => (0 : ℝ)) (fun r => (0 : ℝ)) (fun r => (0 : ℝ)) (fun r => (0 : ℝ)) (fun r => (0 : ℝ)) (fun r => (0 : ℝ)) (by dsimp [poly8]; fun_prop) hx]
      simp only [kerrMetricDeriv, kerrMetricDeriv_2, poly8, poly8', kerrDen, kerrDenDerivY, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]
      generalize hS : (x 1) ^ 2 + a ^ 2 * (x 2) ^ 2 = S at hSig_ne ⊢
      apply sub_eq_zero.mp; field_simp [hs_ne, hSig_ne]; try rw [← hS]
      ring
    · have hfn : (fun w : Vec4 => kerrIngoingCylMetric4 M a w 2 2) =ᶠ[𝓝 x]
          (fun w : Vec4 => poly8 ((fun r => (r ^ 2 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) ((fun r => (a ^ 2 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) (w 2) / kerrDen a 1 0 (w 1) (w 2)) := by
        filter_upwards [isOpen_kerrIngoingCylDomain4.mem_nhds hx] with w hw
        rcases kerrCyl_denoms a hw with ⟨_, _, hs, hS⟩
        simp only [kerrIngoingCylMetric4, cylSym2OfPolarData4, kerrIngoingPolarData4, kerrSigma, kerrDelta, poly8, kerrDen, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
        apply sub_eq_zero.mp; field_simp [hs, hS]; ring
      rw [pderiv4_eq_of_eventuallyEq hfn 2]
      rw [pderiv4_two_kerrPoly8 a 1 0 (fun r => (r ^ 2 : ℝ)) (fun r => (0 : ℝ)) (fun r => (a ^ 2 : ℝ)) (fun r => (0 : ℝ)) (fun r => (0 : ℝ)) (fun r => (0 : ℝ)) (fun r => (0 : ℝ)) (fun r => (0 : ℝ)) (fun r => (0 : ℝ)) (by dsimp [poly8]; fun_prop) hx]
      simp only [kerrMetricDeriv, kerrMetricDeriv_2, poly8, poly8', kerrDen, kerrDenDerivY, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]
      generalize hS : (x 1) ^ 2 + a ^ 2 * (x 2) ^ 2 = S at hSig_ne ⊢
      apply sub_eq_zero.mp; field_simp [hs_ne, hSig_ne]; try rw [← hS]
      ring
    · rw [pderiv4_eq_zero_of_indep hd_entry fun t => by
          simp [kerrIngoingCylMetric4, cylSym2OfPolarData4, kerrIngoingPolarData4, basisVec4_apply]]
      simp [kerrMetricDeriv, kerrMetricDeriv_2]
    · have hfn : (fun w : Vec4 => kerrIngoingCylMetric4 M a w 3 3) =ᶠ[𝓝 x]
          (fun w : Vec4 => poly8 ((fun r => (2*M*a ^ 2*r + a ^ 2*r ^ 2 + r ^ 4 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) ((fun r => (-4*M*a ^ 2*r + a ^ 4 - r ^ 4 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) ((fun r => (2*M*a ^ 2*r - a ^ 4 - a ^ 2*r ^ 2 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) (w 2) / kerrDen a 0 1 (w 1) (w 2)) := by
        filter_upwards [isOpen_kerrIngoingCylDomain4.mem_nhds hx] with w hw
        rcases kerrCyl_denoms a hw with ⟨_, _, hs, hS⟩
        simp only [kerrIngoingCylMetric4, cylSym2OfPolarData4, kerrIngoingPolarData4, kerrSigma, kerrDelta, poly8, kerrDen, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
        apply sub_eq_zero.mp; field_simp [hs, hS]; ring
      rw [pderiv4_eq_of_eventuallyEq hfn 2]
      rw [pderiv4_two_kerrPoly8 a 0 1 (fun r => (2*M*a ^ 2*r + a ^ 2*r ^ 2 + r ^ 4 : ℝ)) (fun r => (0 : ℝ)) (fun r => (-4*M*a ^ 2*r + a ^ 4 - r ^ 4 : ℝ)) (fun r => (0 : ℝ)) (fun r => (2*M*a ^ 2*r - a ^ 4 - a ^ 2*r ^ 2 : ℝ)) (fun r => (0 : ℝ)) (fun r => (0 : ℝ)) (fun r => (0 : ℝ)) (fun r => (0 : ℝ)) (by dsimp [poly8]; fun_prop) hx]
      simp only [kerrMetricDeriv, kerrMetricDeriv_2, poly8, poly8', kerrDen, kerrDenDerivY, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]
      generalize hS : (x 1) ^ 2 + a ^ 2 * (x 2) ^ 2 = S at hSig_ne ⊢
      apply sub_eq_zero.mp; field_simp [hs_ne, hSig_ne]; try rw [← hS]
      ring
  · have h3 : pderiv4 3 (fun w => kerrIngoingCylMetric4 M a w μ ν) x = 0 :=
      pderiv4_eq_zero_of_indep hd_entry fun t => by
        fin_cases μ <;> fin_cases ν <;>
          simp [kerrIngoingCylMetric4, cylSym2OfPolarData4, kerrIngoingPolarData4, basisVec4_apply]
    rw [h3]; simp [kerrMetricDeriv]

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
      fin_cases lam <;> fin_cases μ <;> fin_cases ν <;>
        simp [kerrMetricDeriv, kerrMetricDeriv_1, kerrMetricDeriv_2]
    rw [hsym, hmsym, pderiv4_kerrIngoingCyl_le M a hx lam ν μ hge]

private def kerrChris_0_33 (M a r y : ℝ) : ℝ :=
  (-M*a ^ 6*y ^ 6 + 2*M*a ^ 6*y ^ 4 - M*a ^ 6*y ^ 2 - M*a ^ 4*r ^ 2*y ^ 6 + 3*M*a ^ 4*r ^ 2*y ^ 4 - 3*M*a ^ 4*r ^ 2*y ^ 2 + M*a ^ 4*r ^ 2 + M*a ^ 2*r ^ 4*y ^ 4 - 2*M*a ^ 2*r ^ 4*y ^ 2 + M*a ^ 2*r ^ 4 + a ^ 6*r*y ^ 6 - a ^ 6*r*y ^ 4 + a ^ 4*r ^ 3*y ^ 6 + a ^ 4*r ^ 3*y ^ 4 - 2*a ^ 4*r ^ 3*y ^ 2 + 2*a ^ 2*r ^ 5*y ^ 4 - a ^ 2*r ^ 5*y ^ 2 - a ^ 2*r ^ 5 + r ^ 7*y ^ 2 - r ^ 7) / kerrDen a 0 3 r y

private def kerrChris_0 (M a : ℝ) (x : Vec4) (i j : Fin 4) : ℝ :=
  let r := x 1; let y := x 2
  if i = 0 ∧ j = 0 then (-M*a ^ 4*y ^ 2 - M*a ^ 2*r ^ 2*y ^ 2 + M*a ^ 2*r ^ 2 + M*r ^ 4) / kerrDen a 0 3 r y
  else if i = 0 ∧ j = 2 then (2*M*a ^ 2*r*y) / kerrDen a 0 2 r y
  else if i = 0 ∧ j = 3 then (-M*a ^ 5*y ^ 4 + M*a ^ 5*y ^ 2 - M*a ^ 3*r ^ 2*y ^ 4 + 2*M*a ^ 3*r ^ 2*y ^ 2 - M*a ^ 3*r ^ 2 + M*a*r ^ 4*y ^ 2 - M*a*r ^ 4) / kerrDen a 0 3 r y
  else if i = 1 ∧ j = 2 then (a ^ 2*y) / kerrDen a 0 1 r y
  else if i = 1 ∧ j = 3 then (-a*r*y ^ 2 + a*r) / kerrDen a 0 1 r y
  else if i = 2 ∧ j = 0 then (2*M*a ^ 2*r*y) / kerrDen a 0 2 r y
  else if i = 2 ∧ j = 1 then (a ^ 2*y) / kerrDen a 0 1 r y
  else if i = 2 ∧ j = 2 then (-a ^ 2*r - r ^ 3) / kerrDen a 1 1 r y
  else if i = 2 ∧ j = 3 then (2*M*a ^ 3*r*y ^ 3 - 2*M*a ^ 3*r*y) / kerrDen a 0 2 r y
  else if i = 3 ∧ j = 0 then (-M*a ^ 5*y ^ 4 + M*a ^ 5*y ^ 2 - M*a ^ 3*r ^ 2*y ^ 4 + 2*M*a ^ 3*r ^ 2*y ^ 2 - M*a ^ 3*r ^ 2 + M*a*r ^ 4*y ^ 2 - M*a*r ^ 4) / kerrDen a 0 3 r y
  else if i = 3 ∧ j = 1 then (-a*r*y ^ 2 + a*r) / kerrDen a 0 1 r y
  else if i = 3 ∧ j = 2 then (2*M*a ^ 3*r*y ^ 3 - 2*M*a ^ 3*r*y) / kerrDen a 0 2 r y
  else if i = 3 ∧ j = 3 then kerrChris_0_33 M a r y
  else 0

private def kerrChris_1_33 (M a r y : ℝ) : ℝ :=
  (2*M ^ 2*a ^ 4*r*y ^ 6 - 4*M ^ 2*a ^ 4*r*y ^ 4 + 2*M ^ 2*a ^ 4*r*y ^ 2 - 2*M ^ 2*a ^ 2*r ^ 3*y ^ 4 + 4*M ^ 2*a ^ 2*r ^ 3*y ^ 2 - 2*M ^ 2*a ^ 2*r ^ 3 - M*a ^ 6*y ^ 6 + 2*M*a ^ 6*y ^ 4 - M*a ^ 6*y ^ 2 - 3*M*a ^ 4*r ^ 2*y ^ 6 + 5*M*a ^ 4*r ^ 2*y ^ 4 - 3*M*a ^ 4*r ^ 2*y ^ 2 + M*a ^ 4*r ^ 2 - 3*M*a ^ 2*r ^ 4*y ^ 4 + 2*M*a ^ 2*r ^ 4*y ^ 2 + M*a ^ 2*r ^ 4 - 2*M*r ^ 6*y ^ 2 + 2*M*r ^ 6 + a ^ 6*r*y ^ 6 - a ^ 6*r*y ^ 4 + a ^ 4*r ^ 3*y ^ 6 + a ^ 4*r ^ 3*y ^ 4 - 2*a ^ 4*r ^ 3*y ^ 2 + 2*a ^ 2*r ^ 5*y ^ 4 - a ^ 2*r ^ 5*y ^ 2 - a ^ 2*r ^ 5 + r ^ 7*y ^ 2 - r ^ 7) / kerrDen a 0 3 r y

private def kerrChris_1 (M a : ℝ) (x : Vec4) (i j : Fin 4) : ℝ :=
  let r := x 1; let y := x 2
  if i = 0 ∧ j = 0 then (2*M ^ 2*a ^ 2*r*y ^ 2 - 2*M ^ 2*r ^ 3 - M*a ^ 4*y ^ 2 - M*a ^ 2*r ^ 2*y ^ 2 + M*a ^ 2*r ^ 2 + M*r ^ 4) / kerrDen a 0 3 r y
  else if i = 0 ∧ j = 1 then (M*a ^ 2*y ^ 2 - M*r ^ 2) / kerrDen a 0 2 r y
  else if i = 0 ∧ j = 3 then (2*M ^ 2*a ^ 3*r*y ^ 4 - 2*M ^ 2*a ^ 3*r*y ^ 2 - 2*M ^ 2*a*r ^ 3*y ^ 2 + 2*M ^ 2*a*r ^ 3 - M*a ^ 5*y ^ 4 + M*a ^ 5*y ^ 2 - M*a ^ 3*r ^ 2*y ^ 4 + 2*M*a ^ 3*r ^ 2*y ^ 2 - M*a ^ 3*r ^ 2 + M*a*r ^ 4*y ^ 2 - M*a*r ^ 4) / kerrDen a 0 3 r y
  else if i = 1 ∧ j = 0 then (M*a ^ 2*y ^ 2 - M*r ^ 2) / kerrDen a 0 2 r y
  else if i = 1 ∧ j = 2 then (a ^ 2*y) / kerrDen a 0 1 r y
  else if i = 1 ∧ j = 3 then (M*a ^ 3*y ^ 4 - M*a ^ 3*y ^ 2 - M*a*r ^ 2*y ^ 2 + M*a*r ^ 2 - a ^ 3*r*y ^ 4 + a ^ 3*r*y ^ 2 - a*r ^ 3*y ^ 2 + a*r ^ 3) / kerrDen a 0 2 r y
  else if i = 2 ∧ j = 1 then (a ^ 2*y) / kerrDen a 0 1 r y
  else if i = 2 ∧ j = 2 then (2*M*r ^ 2 - a ^ 2*r - r ^ 3) / kerrDen a 1 1 r y
  else if i = 3 ∧ j = 0 then (2*M ^ 2*a ^ 3*r*y ^ 4 - 2*M ^ 2*a ^ 3*r*y ^ 2 - 2*M ^ 2*a*r ^ 3*y ^ 2 + 2*M ^ 2*a*r ^ 3 - M*a ^ 5*y ^ 4 + M*a ^ 5*y ^ 2 - M*a ^ 3*r ^ 2*y ^ 4 + 2*M*a ^ 3*r ^ 2*y ^ 2 - M*a ^ 3*r ^ 2 + M*a*r ^ 4*y ^ 2 - M*a*r ^ 4) / kerrDen a 0 3 r y
  else if i = 3 ∧ j = 1 then (M*a ^ 3*y ^ 4 - M*a ^ 3*y ^ 2 - M*a*r ^ 2*y ^ 2 + M*a*r ^ 2 - a ^ 3*r*y ^ 4 + a ^ 3*r*y ^ 2 - a*r ^ 3*y ^ 2 + a*r ^ 3) / kerrDen a 0 2 r y
  else if i = 3 ∧ j = 3 then kerrChris_1_33 M a r y
  else 0

private def kerrChris_2_33 (M a r y : ℝ) : ℝ :=
  (2*M*a ^ 4*r*y ^ 7 - 2*M*a ^ 4*r*y ^ 5 - 2*M*a ^ 4*r*y ^ 3 + 2*M*a ^ 4*r*y + 4*M*a ^ 2*r ^ 3*y ^ 5 - 8*M*a ^ 2*r ^ 3*y ^ 3 + 4*M*a ^ 2*r ^ 3*y - a ^ 6*y ^ 7 + a ^ 6*y ^ 5 - a ^ 4*r ^ 2*y ^ 7 - a ^ 4*r ^ 2*y ^ 5 + 2*a ^ 4*r ^ 2*y ^ 3 - 2*a ^ 2*r ^ 4*y ^ 5 + a ^ 2*r ^ 4*y ^ 3 + a ^ 2*r ^ 4*y - r ^ 6*y ^ 3 + r ^ 6*y) / kerrDen a 0 3 r y

private def kerrChris_2 (M a : ℝ) (x : Vec4) (i j : Fin 4) : ℝ :=
  let r := x 1; let y := x 2
  if i = 0 ∧ j = 0 then (-2*M*a ^ 2*r*y ^ 3 + 2*M*a ^ 2*r*y) / kerrDen a 0 3 r y
  else if i = 0 ∧ j = 3 then (2*M*a ^ 3*r*y ^ 3 - 2*M*a ^ 3*r*y + 2*M*a*r ^ 3*y ^ 3 - 2*M*a*r ^ 3*y) / kerrDen a 0 3 r y
  else if i = 1 ∧ j = 2 then (r) / kerrDen a 0 1 r y
  else if i = 1 ∧ j = 3 then (a*y ^ 3 - a*y) / kerrDen a 0 1 r y
  else if i = 2 ∧ j = 1 then (r) / kerrDen a 0 1 r y
  else if i = 2 ∧ j = 2 then (a ^ 2*y + r ^ 2*y) / kerrDen a 1 1 r y
  else if i = 3 ∧ j = 0 then (2*M*a ^ 3*r*y ^ 3 - 2*M*a ^ 3*r*y + 2*M*a*r ^ 3*y ^ 3 - 2*M*a*r ^ 3*y) / kerrDen a 0 3 r y
  else if i = 3 ∧ j = 1 then (a*y ^ 3 - a*y) / kerrDen a 0 1 r y
  else if i = 3 ∧ j = 3 then kerrChris_2_33 M a r y
  else 0

private def kerrChris_3_33 (M a r y : ℝ) : ℝ :=
  (-M*a ^ 5*y ^ 6 + 2*M*a ^ 5*y ^ 4 - M*a ^ 5*y ^ 2 + M*a ^ 3*r ^ 2*y ^ 4 - 2*M*a ^ 3*r ^ 2*y ^ 2 + M*a ^ 3*r ^ 2 + a ^ 5*r*y ^ 6 - a ^ 5*r*y ^ 4 + 2*a ^ 3*r ^ 3*y ^ 4 - 2*a ^ 3*r ^ 3*y ^ 2 + a*r ^ 5*y ^ 2 - a*r ^ 5) / kerrDen a 0 3 r y

private def kerrChris_3 (M a : ℝ) (x : Vec4) (i j : Fin 4) : ℝ :=
  let r := x 1; let y := x 2
  if i = 0 ∧ j = 0 then (-M*a ^ 3*y ^ 2 + M*a*r ^ 2) / kerrDen a 0 3 r y
  else if i = 0 ∧ j = 2 then (2*M*a*r*y) / kerrDen a 1 2 r y
  else if i = 0 ∧ j = 3 then (-M*a ^ 4*y ^ 4 + M*a ^ 4*y ^ 2 + M*a ^ 2*r ^ 2*y ^ 2 - M*a ^ 2*r ^ 2) / kerrDen a 0 3 r y
  else if i = 1 ∧ j = 2 then (a*y) / kerrDen a 1 1 r y
  else if i = 1 ∧ j = 3 then (r) / kerrDen a 0 1 r y
  else if i = 2 ∧ j = 0 then (2*M*a*r*y) / kerrDen a 1 2 r y
  else if i = 2 ∧ j = 1 then (a*y) / kerrDen a 1 1 r y
  else if i = 2 ∧ j = 2 then (-a*r) / kerrDen a 1 1 r y
  else if i = 2 ∧ j = 3 then (2*M*a ^ 2*r*y ^ 3 - 2*M*a ^ 2*r*y - a ^ 4*y ^ 5 - 2*a ^ 2*r ^ 2*y ^ 3 - r ^ 4*y) / kerrDen a 1 2 r y
  else if i = 3 ∧ j = 0 then (-M*a ^ 4*y ^ 4 + M*a ^ 4*y ^ 2 + M*a ^ 2*r ^ 2*y ^ 2 - M*a ^ 2*r ^ 2) / kerrDen a 0 3 r y
  else if i = 3 ∧ j = 1 then (r) / kerrDen a 0 1 r y
  else if i = 3 ∧ j = 2 then (2*M*a ^ 2*r*y ^ 3 - 2*M*a ^ 2*r*y - a ^ 4*y ^ 5 - 2*a ^ 2*r ^ 2*y ^ 3 - r ^ 4*y) / kerrDen a 1 2 r y
  else if i = 3 ∧ j = 3 then kerrChris_3_33 M a r y
  else 0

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
      kerrCylInvMat4, kerrMetricDeriv, kerrMetricDeriv_1, kerrMetricDeriv_2,
      kerrChris, kerrChris_0, kerrChris_0_33, kerrChris_1, kerrChris_1_33, kerrChris_2, kerrChris_2_33, kerrChris_3, kerrChris_3_33, kerrDen,
      kerrSigma, kerrDelta]
    generalize hS : (x 1) ^ 2 + a ^ 2 * (x 2) ^ 2 = S at hSig_ne ⊢
    apply sub_eq_zero.mp; field_simp [hs_ne, hSig_ne]; try rw [← hS]
    ring

private def kerrDChris_1_33 (M a r y : ℝ) : ℝ :=
  (2*M ^ 2*a ^ 6*y ^ 8 - 4*M ^ 2*a ^ 6*y ^ 6 + 2*M ^ 2*a ^ 6*y ^ 4 - 16*M ^ 2*a ^ 4*r ^ 2*y ^ 6 + 32*M ^ 2*a ^ 4*r ^ 2*y ^ 4 - 16*M ^ 2*a ^ 4*r ^ 2*y ^ 2 + 6*M ^ 2*a ^ 2*r ^ 4*y ^ 4 - 12*M ^ 2*a ^ 2*r ^ 4*y ^ 2 + 6*M ^ 2*a ^ 2*r ^ 4 - 6*M*a ^ 6*r*y ^ 8 + 16*M*a ^ 6*r*y ^ 6 - 18*M*a ^ 6*r*y ^ 4 + 8*M*a ^ 6*r*y ^ 2 - 12*M*a ^ 4*r ^ 3*y ^ 4 + 16*M*a ^ 4*r ^ 3*y ^ 2 - 4*M*a ^ 4*r ^ 3 - 6*M*a ^ 2*r ^ 5*y ^ 4 + 8*M*a ^ 2*r ^ 5*y ^ 2 - 2*M*a ^ 2*r ^ 5 + a ^ 8*y ^ 8 - a ^ 8*y ^ 6 + 3*a ^ 6*r ^ 2*y ^ 8 - 2*a ^ 6*r ^ 2*y ^ 6 - a ^ 6*r ^ 2*y ^ 4 + 7*a ^ 4*r ^ 4*y ^ 6 - 8*a ^ 4*r ^ 4*y ^ 4 + a ^ 4*r ^ 4*y ^ 2 + 5*a ^ 2*r ^ 6*y ^ 4 - 6*a ^ 2*r ^ 6*y ^ 2 + a ^ 2*r ^ 6 + r ^ 8*y ^ 2 - r ^ 8) / kerrDen a 0 4 r y

private def kerrDChris_1 (M a : ℝ) (x : Vec4) (i j : Fin 4) : ℝ :=
  let r := x 1; let y := x 2
  if i = 0 ∧ j = 0 then (2*M ^ 2*a ^ 4*y ^ 4 - 16*M ^ 2*a ^ 2*r ^ 2*y ^ 2 + 6*M ^ 2*r ^ 4 - 2*M*a ^ 4*r*y ^ 4 + 8*M*a ^ 4*r*y ^ 2 + 8*M*a ^ 2*r ^ 3*y ^ 2 - 4*M*a ^ 2*r ^ 3 - 2*M*r ^ 5) / kerrDen a 0 4 r y
  else if i = 0 ∧ j = 1 then (-6*M*a ^ 2*r*y ^ 2 + 2*M*r ^ 3) / kerrDen a 0 3 r y
  else if i = 0 ∧ j = 3 then (2*M ^ 2*a ^ 5*y ^ 6 - 2*M ^ 2*a ^ 5*y ^ 4 - 16*M ^ 2*a ^ 3*r ^ 2*y ^ 4 + 16*M ^ 2*a ^ 3*r ^ 2*y ^ 2 + 6*M ^ 2*a*r ^ 4*y ^ 2 - 6*M ^ 2*a*r ^ 4 - 2*M*a ^ 5*r*y ^ 6 + 10*M*a ^ 5*r*y ^ 4 - 8*M*a ^ 5*r*y ^ 2 + 8*M*a ^ 3*r ^ 3*y ^ 4 - 12*M*a ^ 3*r ^ 3*y ^ 2 + 4*M*a ^ 3*r ^ 3 - 2*M*a*r ^ 5*y ^ 2 + 2*M*a*r ^ 5) / kerrDen a 0 4 r y
  else if i = 1 ∧ j = 0 then (-6*M*a ^ 2*r*y ^ 2 + 2*M*r ^ 3) / kerrDen a 0 3 r y
  else if i = 1 ∧ j = 2 then (-2*a ^ 2*r*y) / kerrDen a 0 2 r y
  else if i = 1 ∧ j = 3 then (-6*M*a ^ 3*r*y ^ 4 + 6*M*a ^ 3*r*y ^ 2 + 2*M*a*r ^ 3*y ^ 2 - 2*M*a*r ^ 3 - a ^ 5*y ^ 6 + a ^ 5*y ^ 4 + a*r ^ 4*y ^ 2 - a*r ^ 4) / kerrDen a 0 3 r y
  else if i = 2 ∧ j = 1 then (-2*a ^ 2*r*y) / kerrDen a 0 2 r y
  else if i = 2 ∧ j = 2 then (4*M*a ^ 2*r*y ^ 2 - a ^ 4*y ^ 2 - 3*a ^ 2*r ^ 2*y ^ 2 + a ^ 2*r ^ 2 - r ^ 4) / kerrDen a 1 2 r y
  else if i = 3 ∧ j = 0 then (2*M ^ 2*a ^ 5*y ^ 6 - 2*M ^ 2*a ^ 5*y ^ 4 - 16*M ^ 2*a ^ 3*r ^ 2*y ^ 4 + 16*M ^ 2*a ^ 3*r ^ 2*y ^ 2 + 6*M ^ 2*a*r ^ 4*y ^ 2 - 6*M ^ 2*a*r ^ 4 - 2*M*a ^ 5*r*y ^ 6 + 10*M*a ^ 5*r*y ^ 4 - 8*M*a ^ 5*r*y ^ 2 + 8*M*a ^ 3*r ^ 3*y ^ 4 - 12*M*a ^ 3*r ^ 3*y ^ 2 + 4*M*a ^ 3*r ^ 3 - 2*M*a*r ^ 5*y ^ 2 + 2*M*a*r ^ 5) / kerrDen a 0 4 r y
  else if i = 3 ∧ j = 1 then (-6*M*a ^ 3*r*y ^ 4 + 6*M*a ^ 3*r*y ^ 2 + 2*M*a*r ^ 3*y ^ 2 - 2*M*a*r ^ 3 - a ^ 5*y ^ 6 + a ^ 5*y ^ 4 + a*r ^ 4*y ^ 2 - a*r ^ 4) / kerrDen a 0 3 r y
  else if i = 3 ∧ j = 3 then kerrDChris_1_33 M a r y
  else 0

private def kerrDChris_2_33 (M a r y : ℝ) : ℝ :=
  (2*M*a ^ 6*r*y ^ 8 + 2*M*a ^ 6*r*y ^ 6 + 6*M*a ^ 6*r*y ^ 4 - 10*M*a ^ 6*r*y ^ 2 + 10*M*a ^ 4*r ^ 3*y ^ 6 + 14*M*a ^ 4*r ^ 3*y ^ 4 - 26*M*a ^ 4*r ^ 3*y ^ 2 + 2*M*a ^ 4*r ^ 3 + 20*M*a ^ 2*r ^ 5*y ^ 4 - 24*M*a ^ 2*r ^ 5*y ^ 2 + 4*M*a ^ 2*r ^ 5 - a ^ 8*y ^ 8 - a ^ 8*y ^ 6 - a ^ 6*r ^ 2*y ^ 8 - 6*a ^ 6*r ^ 2*y ^ 6 - a ^ 6*r ^ 2*y ^ 4 - 5*a ^ 4*r ^ 4*y ^ 6 - 8*a ^ 4*r ^ 4*y ^ 4 + a ^ 4*r ^ 4*y ^ 2 - 7*a ^ 2*r ^ 6*y ^ 4 - 2*a ^ 2*r ^ 6*y ^ 2 + a ^ 2*r ^ 6 - 3*r ^ 8*y ^ 2 + r ^ 8) / kerrDen a 0 4 r y

private def kerrDChris_2 (M a : ℝ) (x : Vec4) (i j : Fin 4) : ℝ :=
  let r := x 1; let y := x 2
  if i = 0 ∧ j = 0 then (6*M*a ^ 4*r*y ^ 4 - 10*M*a ^ 4*r*y ^ 2 - 6*M*a ^ 2*r ^ 3*y ^ 2 + 2*M*a ^ 2*r ^ 3) / kerrDen a 0 4 r y
  else if i = 0 ∧ j = 3 then (-6*M*a ^ 5*r*y ^ 4 + 10*M*a ^ 5*r*y ^ 2 - 6*M*a ^ 3*r ^ 3*y ^ 4 + 16*M*a ^ 3*r ^ 3*y ^ 2 - 2*M*a ^ 3*r ^ 3 + 6*M*a*r ^ 5*y ^ 2 - 2*M*a*r ^ 5) / kerrDen a 0 4 r y
  else if i = 1 ∧ j = 2 then (-2*a ^ 2*r*y) / kerrDen a 0 2 r y
  else if i = 1 ∧ j = 3 then (a ^ 3*y ^ 4 + a ^ 3*y ^ 2 + 3*a*r ^ 2*y ^ 2 - a*r ^ 2) / kerrDen a 0 2 r y
  else if i = 2 ∧ j = 1 then (-2*a ^ 2*r*y) / kerrDen a 0 2 r y
  else if i = 2 ∧ j = 2 then (3*a ^ 4*y ^ 4 - a ^ 4*y ^ 2 + 3*a ^ 2*r ^ 2*y ^ 4 + a ^ 2*r ^ 2 + r ^ 4*y ^ 2 + r ^ 4) / kerrDen a 2 2 r y
  else if i = 3 ∧ j = 0 then (-6*M*a ^ 5*r*y ^ 4 + 10*M*a ^ 5*r*y ^ 2 - 6*M*a ^ 3*r ^ 3*y ^ 4 + 16*M*a ^ 3*r ^ 3*y ^ 2 - 2*M*a ^ 3*r ^ 3 + 6*M*a*r ^ 5*y ^ 2 - 2*M*a*r ^ 5) / kerrDen a 0 4 r y
  else if i = 3 ∧ j = 1 then (a ^ 3*y ^ 4 + a ^ 3*y ^ 2 + 3*a*r ^ 2*y ^ 2 - a*r ^ 2) / kerrDen a 0 2 r y
  else if i = 3 ∧ j = 3 then kerrDChris_2_33 M a r y
  else 0

private lemma pderiv4_1_kerrChris_1_le (M a : ℝ) {x : Vec4}
    (hx : x ∈ kerrIngoingCylDomain4) (μ ν : Fin 4) (hle : μ ≤ ν) :
    pderiv4 1 (fun w => christoffel4 (kerrIngoingCylMetric4 M a) w 1 μ ν) x =
      kerrDChris_1 M a x μ ν := by
  rcases kerrCyl_denoms a hx with ⟨_, _, hs_ne, hSig_ne⟩
  fin_cases μ <;> fin_cases ν <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at hle ⊢ <;>
    try (exfalso; revert hle; decide)
  · have hev : (fun w => christoffel4 (kerrIngoingCylMetric4 M a) w 1 0 0) =ᶠ[𝓝 x]
        (fun w : Vec4 => poly8 ((fun y => (-M*a ^ 4*y ^ 2 : ℝ)) (w 2)) ((fun y => (2*M ^ 2*a ^ 2*y ^ 2 : ℝ)) (w 2)) ((fun y => (-M*a ^ 2*y ^ 2 + M*a ^ 2 : ℝ)) (w 2)) ((fun y => (-2*M ^ 2 : ℝ)) (w 2)) ((fun y => (M : ℝ)) (w 2)) ((fun y => (0 : ℝ)) (w 2)) ((fun y => (0 : ℝ)) (w 2)) ((fun y => (0 : ℝ)) (w 2)) ((fun y => (0 : ℝ)) (w 2)) (w 1) / kerrDen a 0 3 (w 1) (w 2)) := by
      filter_upwards [isOpen_kerrIngoingCylDomain4.mem_nhds hx] with w hw
      rcases kerrCyl_denoms a hw with ⟨_, _, hs, hS⟩
      rw [christoffel4_kerrIngoingCylMetric4 M a hw]
      simp only [kerrChris, kerrChris_1, kerrChris_1_33, poly8, kerrDen, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]
      apply sub_eq_zero.mp; field_simp [hs, hS]; ring
    rw [pderiv4_eq_of_eventuallyEq hev 1, pderiv4_one_kerrPoly8 a 0 3 (fun y => (-M*a ^ 4*y ^ 2 : ℝ)) (fun y => (2*M ^ 2*a ^ 2*y ^ 2 : ℝ)) (fun y => (-M*a ^ 2*y ^ 2 + M*a ^ 2 : ℝ)) (fun y => (-2*M ^ 2 : ℝ)) (fun y => (M : ℝ)) (fun y => (0 : ℝ)) (fun y => (0 : ℝ)) (fun y => (0 : ℝ)) (fun y => (0 : ℝ)) (by dsimp [poly8]; fun_prop) hx]
    simp only [kerrDChris_1, kerrDChris_1_33, poly8, poly8', kerrDen, kerrDenDerivR, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]
    generalize hS : (x 1) ^ 2 + a ^ 2 * (x 2) ^ 2 = S at hSig_ne ⊢
    apply sub_eq_zero.mp; field_simp [hs_ne, hSig_ne]; try rw [← hS]
    ring
  · have hev : (fun w => christoffel4 (kerrIngoingCylMetric4 M a) w 1 0 1) =ᶠ[𝓝 x]
        (fun w : Vec4 => poly8 ((fun y => (M*a ^ 2*y ^ 2 : ℝ)) (w 2)) ((fun y => (0 : ℝ)) (w 2)) ((fun y => (-M : ℝ)) (w 2)) ((fun y => (0 : ℝ)) (w 2)) ((fun y => (0 : ℝ)) (w 2)) ((fun y => (0 : ℝ)) (w 2)) ((fun y => (0 : ℝ)) (w 2)) ((fun y => (0 : ℝ)) (w 2)) ((fun y => (0 : ℝ)) (w 2)) (w 1) / kerrDen a 0 2 (w 1) (w 2)) := by
      filter_upwards [isOpen_kerrIngoingCylDomain4.mem_nhds hx] with w hw
      rcases kerrCyl_denoms a hw with ⟨_, _, hs, hS⟩
      rw [christoffel4_kerrIngoingCylMetric4 M a hw]
      simp only [kerrChris, kerrChris_1, kerrChris_1_33, poly8, kerrDen, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]
      apply sub_eq_zero.mp; field_simp [hs, hS]; ring
    rw [pderiv4_eq_of_eventuallyEq hev 1, pderiv4_one_kerrPoly8 a 0 2 (fun y => (M*a ^ 2*y ^ 2 : ℝ)) (fun y => (0 : ℝ)) (fun y => (-M : ℝ)) (fun y => (0 : ℝ)) (fun y => (0 : ℝ)) (fun y => (0 : ℝ)) (fun y => (0 : ℝ)) (fun y => (0 : ℝ)) (fun y => (0 : ℝ)) (by dsimp [poly8]; fun_prop) hx]
    simp only [kerrDChris_1, kerrDChris_1_33, poly8, poly8', kerrDen, kerrDenDerivR, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]
    generalize hS : (x 1) ^ 2 + a ^ 2 * (x 2) ^ 2 = S at hSig_ne ⊢
    apply sub_eq_zero.mp; field_simp [hs_ne, hSig_ne]; try rw [← hS]
    ring
  · have hev : (fun w => christoffel4 (kerrIngoingCylMetric4 M a) w 1 0 2) =ᶠ[𝓝 x]
        fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_kerrIngoingCylDomain4.mem_nhds hx] with w hw
      rw [christoffel4_kerrIngoingCylMetric4 M a hw]
      simp [kerrChris, kerrChris_1, kerrChris_1_33]
    rw [pderiv4_eq_of_eventuallyEq hev 1, pderiv4_const]
    simp [kerrDChris_1, kerrDChris_1_33]
  · have hev : (fun w => christoffel4 (kerrIngoingCylMetric4 M a) w 1 0 3) =ᶠ[𝓝 x]
        (fun w : Vec4 => poly8 ((fun y => (-M*a ^ 5*y ^ 4 + M*a ^ 5*y ^ 2 : ℝ)) (w 2)) ((fun y => (2*M ^ 2*a ^ 3*y ^ 4 - 2*M ^ 2*a ^ 3*y ^ 2 : ℝ)) (w 2)) ((fun y => (-M*a ^ 3*y ^ 4 + 2*M*a ^ 3*y ^ 2 - M*a ^ 3 : ℝ)) (w 2)) ((fun y => (-2*M ^ 2*a*y ^ 2 + 2*M ^ 2*a : ℝ)) (w 2)) ((fun y => (M*a*y ^ 2 - M*a : ℝ)) (w 2)) ((fun y => (0 : ℝ)) (w 2)) ((fun y => (0 : ℝ)) (w 2)) ((fun y => (0 : ℝ)) (w 2)) ((fun y => (0 : ℝ)) (w 2)) (w 1) / kerrDen a 0 3 (w 1) (w 2)) := by
      filter_upwards [isOpen_kerrIngoingCylDomain4.mem_nhds hx] with w hw
      rcases kerrCyl_denoms a hw with ⟨_, _, hs, hS⟩
      rw [christoffel4_kerrIngoingCylMetric4 M a hw]
      simp only [kerrChris, kerrChris_1, kerrChris_1_33, poly8, kerrDen, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]
      apply sub_eq_zero.mp; field_simp [hs, hS]; ring
    rw [pderiv4_eq_of_eventuallyEq hev 1, pderiv4_one_kerrPoly8 a 0 3 (fun y => (-M*a ^ 5*y ^ 4 + M*a ^ 5*y ^ 2 : ℝ)) (fun y => (2*M ^ 2*a ^ 3*y ^ 4 - 2*M ^ 2*a ^ 3*y ^ 2 : ℝ)) (fun y => (-M*a ^ 3*y ^ 4 + 2*M*a ^ 3*y ^ 2 - M*a ^ 3 : ℝ)) (fun y => (-2*M ^ 2*a*y ^ 2 + 2*M ^ 2*a : ℝ)) (fun y => (M*a*y ^ 2 - M*a : ℝ)) (fun y => (0 : ℝ)) (fun y => (0 : ℝ)) (fun y => (0 : ℝ)) (fun y => (0 : ℝ)) (by dsimp [poly8]; fun_prop) hx]
    simp only [kerrDChris_1, kerrDChris_1_33, poly8, poly8', kerrDen, kerrDenDerivR, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]
    generalize hS : (x 1) ^ 2 + a ^ 2 * (x 2) ^ 2 = S at hSig_ne ⊢
    apply sub_eq_zero.mp; field_simp [hs_ne, hSig_ne]; try rw [← hS]
    ring
  · have hev : (fun w => christoffel4 (kerrIngoingCylMetric4 M a) w 1 1 1) =ᶠ[𝓝 x]
        fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_kerrIngoingCylDomain4.mem_nhds hx] with w hw
      rw [christoffel4_kerrIngoingCylMetric4 M a hw]
      simp [kerrChris, kerrChris_1, kerrChris_1_33]
    rw [pderiv4_eq_of_eventuallyEq hev 1, pderiv4_const]
    simp [kerrDChris_1, kerrDChris_1_33]
  · have hev : (fun w => christoffel4 (kerrIngoingCylMetric4 M a) w 1 1 2) =ᶠ[𝓝 x]
        (fun w : Vec4 => poly8 ((fun y => (a ^ 2*y : ℝ)) (w 2)) ((fun y => (0 : ℝ)) (w 2)) ((fun y => (0 : ℝ)) (w 2)) ((fun y => (0 : ℝ)) (w 2)) ((fun y => (0 : ℝ)) (w 2)) ((fun y => (0 : ℝ)) (w 2)) ((fun y => (0 : ℝ)) (w 2)) ((fun y => (0 : ℝ)) (w 2)) ((fun y => (0 : ℝ)) (w 2)) (w 1) / kerrDen a 0 1 (w 1) (w 2)) := by
      filter_upwards [isOpen_kerrIngoingCylDomain4.mem_nhds hx] with w hw
      rcases kerrCyl_denoms a hw with ⟨_, _, hs, hS⟩
      rw [christoffel4_kerrIngoingCylMetric4 M a hw]
      simp only [kerrChris, kerrChris_1, kerrChris_1_33, poly8, kerrDen, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]
      apply sub_eq_zero.mp; field_simp [hs, hS]; ring
    rw [pderiv4_eq_of_eventuallyEq hev 1, pderiv4_one_kerrPoly8 a 0 1 (fun y => (a ^ 2*y : ℝ)) (fun y => (0 : ℝ)) (fun y => (0 : ℝ)) (fun y => (0 : ℝ)) (fun y => (0 : ℝ)) (fun y => (0 : ℝ)) (fun y => (0 : ℝ)) (fun y => (0 : ℝ)) (fun y => (0 : ℝ)) (by dsimp [poly8]; fun_prop) hx]
    simp only [kerrDChris_1, kerrDChris_1_33, poly8, poly8', kerrDen, kerrDenDerivR, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]
    generalize hS : (x 1) ^ 2 + a ^ 2 * (x 2) ^ 2 = S at hSig_ne ⊢
    apply sub_eq_zero.mp; field_simp [hs_ne, hSig_ne]; try rw [← hS]
    ring
  · have hev : (fun w => christoffel4 (kerrIngoingCylMetric4 M a) w 1 1 3) =ᶠ[𝓝 x]
        (fun w : Vec4 => poly8 ((fun y => (M*a ^ 3*y ^ 4 - M*a ^ 3*y ^ 2 : ℝ)) (w 2)) ((fun y => (-a ^ 3*y ^ 4 + a ^ 3*y ^ 2 : ℝ)) (w 2)) ((fun y => (-M*a*y ^ 2 + M*a : ℝ)) (w 2)) ((fun y => (-a*y ^ 2 + a : ℝ)) (w 2)) ((fun y => (0 : ℝ)) (w 2)) ((fun y => (0 : ℝ)) (w 2)) ((fun y => (0 : ℝ)) (w 2)) ((fun y => (0 : ℝ)) (w 2)) ((fun y => (0 : ℝ)) (w 2)) (w 1) / kerrDen a 0 2 (w 1) (w 2)) := by
      filter_upwards [isOpen_kerrIngoingCylDomain4.mem_nhds hx] with w hw
      rcases kerrCyl_denoms a hw with ⟨_, _, hs, hS⟩
      rw [christoffel4_kerrIngoingCylMetric4 M a hw]
      simp only [kerrChris, kerrChris_1, kerrChris_1_33, poly8, kerrDen, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]
      apply sub_eq_zero.mp; field_simp [hs, hS]; ring
    rw [pderiv4_eq_of_eventuallyEq hev 1, pderiv4_one_kerrPoly8 a 0 2 (fun y => (M*a ^ 3*y ^ 4 - M*a ^ 3*y ^ 2 : ℝ)) (fun y => (-a ^ 3*y ^ 4 + a ^ 3*y ^ 2 : ℝ)) (fun y => (-M*a*y ^ 2 + M*a : ℝ)) (fun y => (-a*y ^ 2 + a : ℝ)) (fun y => (0 : ℝ)) (fun y => (0 : ℝ)) (fun y => (0 : ℝ)) (fun y => (0 : ℝ)) (fun y => (0 : ℝ)) (by dsimp [poly8]; fun_prop) hx]
    simp only [kerrDChris_1, kerrDChris_1_33, poly8, poly8', kerrDen, kerrDenDerivR, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]
    generalize hS : (x 1) ^ 2 + a ^ 2 * (x 2) ^ 2 = S at hSig_ne ⊢
    apply sub_eq_zero.mp; field_simp [hs_ne, hSig_ne]; try rw [← hS]
    ring
  · have hev : (fun w => christoffel4 (kerrIngoingCylMetric4 M a) w 1 2 2) =ᶠ[𝓝 x]
        (fun w : Vec4 => poly8 ((fun y => (0 : ℝ)) (w 2)) ((fun y => (-a ^ 2 : ℝ)) (w 2)) ((fun y => (2*M : ℝ)) (w 2)) ((fun y => (-1 : ℝ)) (w 2)) ((fun y => (0 : ℝ)) (w 2)) ((fun y => (0 : ℝ)) (w 2)) ((fun y => (0 : ℝ)) (w 2)) ((fun y => (0 : ℝ)) (w 2)) ((fun y => (0 : ℝ)) (w 2)) (w 1) / kerrDen a 1 1 (w 1) (w 2)) := by
      filter_upwards [isOpen_kerrIngoingCylDomain4.mem_nhds hx] with w hw
      rcases kerrCyl_denoms a hw with ⟨_, _, hs, hS⟩
      rw [christoffel4_kerrIngoingCylMetric4 M a hw]
      simp only [kerrChris, kerrChris_1, kerrChris_1_33, poly8, kerrDen, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]
      apply sub_eq_zero.mp; field_simp [hs, hS]; ring
    rw [pderiv4_eq_of_eventuallyEq hev 1, pderiv4_one_kerrPoly8 a 1 1 (fun y => (0 : ℝ)) (fun y => (-a ^ 2 : ℝ)) (fun y => (2*M : ℝ)) (fun y => (-1 : ℝ)) (fun y => (0 : ℝ)) (fun y => (0 : ℝ)) (fun y => (0 : ℝ)) (fun y => (0 : ℝ)) (fun y => (0 : ℝ)) (by dsimp [poly8]; fun_prop) hx]
    simp only [kerrDChris_1, kerrDChris_1_33, poly8, poly8', kerrDen, kerrDenDerivR, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]
    generalize hS : (x 1) ^ 2 + a ^ 2 * (x 2) ^ 2 = S at hSig_ne ⊢
    apply sub_eq_zero.mp; field_simp [hs_ne, hSig_ne]; try rw [← hS]
    ring
  · have hev : (fun w => christoffel4 (kerrIngoingCylMetric4 M a) w 1 2 3) =ᶠ[𝓝 x]
        fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_kerrIngoingCylDomain4.mem_nhds hx] with w hw
      rw [christoffel4_kerrIngoingCylMetric4 M a hw]
      simp [kerrChris, kerrChris_1, kerrChris_1_33]
    rw [pderiv4_eq_of_eventuallyEq hev 1, pderiv4_const]
    simp [kerrDChris_1, kerrDChris_1_33]
  · have hev : (fun w => christoffel4 (kerrIngoingCylMetric4 M a) w 1 3 3) =ᶠ[𝓝 x]
        (fun w : Vec4 => poly8 ((fun y => (-M*a ^ 6*y ^ 6 + 2*M*a ^ 6*y ^ 4 - M*a ^ 6*y ^ 2 : ℝ)) (w 2)) ((fun y => (2*M ^ 2*a ^ 4*y ^ 6 - 4*M ^ 2*a ^ 4*y ^ 4 + 2*M ^ 2*a ^ 4*y ^ 2 + a ^ 6*y ^ 6 - a ^ 6*y ^ 4 : ℝ)) (w 2)) ((fun y => (-3*M*a ^ 4*y ^ 6 + 5*M*a ^ 4*y ^ 4 - 3*M*a ^ 4*y ^ 2 + M*a ^ 4 : ℝ)) (w 2)) ((fun y => (-2*M ^ 2*a ^ 2*y ^ 4 + 4*M ^ 2*a ^ 2*y ^ 2 - 2*M ^ 2*a ^ 2 + a ^ 4*y ^ 6 + a ^ 4*y ^ 4 - 2*a ^ 4*y ^ 2 : ℝ)) (w 2)) ((fun y => (-3*M*a ^ 2*y ^ 4 + 2*M*a ^ 2*y ^ 2 + M*a ^ 2 : ℝ)) (w 2)) ((fun y => (2*a ^ 2*y ^ 4 - a ^ 2*y ^ 2 - a ^ 2 : ℝ)) (w 2)) ((fun y => (-2*M*y ^ 2 + 2*M : ℝ)) (w 2)) ((fun y => (y ^ 2 - 1 : ℝ)) (w 2)) ((fun y => (0 : ℝ)) (w 2)) (w 1) / kerrDen a 0 3 (w 1) (w 2)) := by
      filter_upwards [isOpen_kerrIngoingCylDomain4.mem_nhds hx] with w hw
      rcases kerrCyl_denoms a hw with ⟨_, _, hs, hS⟩
      rw [christoffel4_kerrIngoingCylMetric4 M a hw]
      simp only [kerrChris, kerrChris_1, kerrChris_1_33, poly8, kerrDen, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]
      apply sub_eq_zero.mp; field_simp [hs, hS]; ring
    rw [pderiv4_eq_of_eventuallyEq hev 1, pderiv4_one_kerrPoly8 a 0 3 (fun y => (-M*a ^ 6*y ^ 6 + 2*M*a ^ 6*y ^ 4 - M*a ^ 6*y ^ 2 : ℝ)) (fun y => (2*M ^ 2*a ^ 4*y ^ 6 - 4*M ^ 2*a ^ 4*y ^ 4 + 2*M ^ 2*a ^ 4*y ^ 2 + a ^ 6*y ^ 6 - a ^ 6*y ^ 4 : ℝ)) (fun y => (-3*M*a ^ 4*y ^ 6 + 5*M*a ^ 4*y ^ 4 - 3*M*a ^ 4*y ^ 2 + M*a ^ 4 : ℝ)) (fun y => (-2*M ^ 2*a ^ 2*y ^ 4 + 4*M ^ 2*a ^ 2*y ^ 2 - 2*M ^ 2*a ^ 2 + a ^ 4*y ^ 6 + a ^ 4*y ^ 4 - 2*a ^ 4*y ^ 2 : ℝ)) (fun y => (-3*M*a ^ 2*y ^ 4 + 2*M*a ^ 2*y ^ 2 + M*a ^ 2 : ℝ)) (fun y => (2*a ^ 2*y ^ 4 - a ^ 2*y ^ 2 - a ^ 2 : ℝ)) (fun y => (-2*M*y ^ 2 + 2*M : ℝ)) (fun y => (y ^ 2 - 1 : ℝ)) (fun y => (0 : ℝ)) (by dsimp [poly8]; fun_prop) hx]
    simp only [kerrDChris_1, kerrDChris_1_33, poly8, poly8', kerrDen, kerrDenDerivR, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]
    generalize hS : (x 1) ^ 2 + a ^ 2 * (x 2) ^ 2 = S at hSig_ne ⊢
    apply sub_eq_zero.mp; field_simp [hs_ne, hSig_ne]; try rw [← hS]
    ring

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
      fin_cases μ <;> fin_cases ν <;> simp [kerrDChris_1, kerrDChris_1_33]
    rw [pderiv4_eq_of_eventuallyEq hev 1, hmsym]
    exact pderiv4_1_kerrChris_1_le M a hx ν μ hge

private lemma pderiv4_2_kerrChris_2_le (M a : ℝ) {x : Vec4}
    (hx : x ∈ kerrIngoingCylDomain4) (μ ν : Fin 4) (hle : μ ≤ ν) :
    pderiv4 2 (fun w => christoffel4 (kerrIngoingCylMetric4 M a) w 2 μ ν) x =
      kerrDChris_2 M a x μ ν := by
  rcases kerrCyl_denoms a hx with ⟨_, _, hs_ne, hSig_ne⟩
  fin_cases μ <;> fin_cases ν <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at hle ⊢ <;>
    try (exfalso; revert hle; decide)
  · have hev : (fun w => christoffel4 (kerrIngoingCylMetric4 M a) w 2 0 0) =ᶠ[𝓝 x]
        (fun w : Vec4 => poly8 ((fun r => (0 : ℝ)) (w 1)) ((fun r => (2*M*a ^ 2*r : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) ((fun r => (-2*M*a ^ 2*r : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) (w 2) / kerrDen a 0 3 (w 1) (w 2)) := by
      filter_upwards [isOpen_kerrIngoingCylDomain4.mem_nhds hx] with w hw
      rcases kerrCyl_denoms a hw with ⟨_, _, hs, hS⟩
      rw [christoffel4_kerrIngoingCylMetric4 M a hw]
      simp only [kerrChris, kerrChris_2, kerrChris_2_33, poly8, kerrDen, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]
      apply sub_eq_zero.mp; field_simp [hs, hS]; ring
    rw [pderiv4_eq_of_eventuallyEq hev 2, pderiv4_two_kerrPoly8 a 0 3 (fun r => (0 : ℝ)) (fun r => (2*M*a ^ 2*r : ℝ)) (fun r => (0 : ℝ)) (fun r => (-2*M*a ^ 2*r : ℝ)) (fun r => (0 : ℝ)) (fun r => (0 : ℝ)) (fun r => (0 : ℝ)) (fun r => (0 : ℝ)) (fun r => (0 : ℝ)) (by dsimp [poly8]; fun_prop) hx]
    simp only [kerrDChris_2, kerrDChris_2_33, poly8, poly8', kerrDen, kerrDenDerivY, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]
    generalize hS : (x 1) ^ 2 + a ^ 2 * (x 2) ^ 2 = S at hSig_ne ⊢
    apply sub_eq_zero.mp; field_simp [hs_ne, hSig_ne]; try rw [← hS]
    ring
  · have hev : (fun w => christoffel4 (kerrIngoingCylMetric4 M a) w 2 0 1) =ᶠ[𝓝 x]
        fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_kerrIngoingCylDomain4.mem_nhds hx] with w hw
      rw [christoffel4_kerrIngoingCylMetric4 M a hw]
      simp [kerrChris, kerrChris_2, kerrChris_2_33]
    rw [pderiv4_eq_of_eventuallyEq hev 2, pderiv4_const]
    simp [kerrDChris_2, kerrDChris_2_33]
  · have hev : (fun w => christoffel4 (kerrIngoingCylMetric4 M a) w 2 0 2) =ᶠ[𝓝 x]
        fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_kerrIngoingCylDomain4.mem_nhds hx] with w hw
      rw [christoffel4_kerrIngoingCylMetric4 M a hw]
      simp [kerrChris, kerrChris_2, kerrChris_2_33]
    rw [pderiv4_eq_of_eventuallyEq hev 2, pderiv4_const]
    simp [kerrDChris_2, kerrDChris_2_33]
  · have hev : (fun w => christoffel4 (kerrIngoingCylMetric4 M a) w 2 0 3) =ᶠ[𝓝 x]
        (fun w : Vec4 => poly8 ((fun r => (0 : ℝ)) (w 1)) ((fun r => (-2*M*a ^ 3*r - 2*M*a*r ^ 3 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) ((fun r => (2*M*a ^ 3*r + 2*M*a*r ^ 3 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) (w 2) / kerrDen a 0 3 (w 1) (w 2)) := by
      filter_upwards [isOpen_kerrIngoingCylDomain4.mem_nhds hx] with w hw
      rcases kerrCyl_denoms a hw with ⟨_, _, hs, hS⟩
      rw [christoffel4_kerrIngoingCylMetric4 M a hw]
      simp only [kerrChris, kerrChris_2, kerrChris_2_33, poly8, kerrDen, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]
      apply sub_eq_zero.mp; field_simp [hs, hS]; ring
    rw [pderiv4_eq_of_eventuallyEq hev 2, pderiv4_two_kerrPoly8 a 0 3 (fun r => (0 : ℝ)) (fun r => (-2*M*a ^ 3*r - 2*M*a*r ^ 3 : ℝ)) (fun r => (0 : ℝ)) (fun r => (2*M*a ^ 3*r + 2*M*a*r ^ 3 : ℝ)) (fun r => (0 : ℝ)) (fun r => (0 : ℝ)) (fun r => (0 : ℝ)) (fun r => (0 : ℝ)) (fun r => (0 : ℝ)) (by dsimp [poly8]; fun_prop) hx]
    simp only [kerrDChris_2, kerrDChris_2_33, poly8, poly8', kerrDen, kerrDenDerivY, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]
    generalize hS : (x 1) ^ 2 + a ^ 2 * (x 2) ^ 2 = S at hSig_ne ⊢
    apply sub_eq_zero.mp; field_simp [hs_ne, hSig_ne]; try rw [← hS]
    ring
  · have hev : (fun w => christoffel4 (kerrIngoingCylMetric4 M a) w 2 1 1) =ᶠ[𝓝 x]
        fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_kerrIngoingCylDomain4.mem_nhds hx] with w hw
      rw [christoffel4_kerrIngoingCylMetric4 M a hw]
      simp [kerrChris, kerrChris_2, kerrChris_2_33]
    rw [pderiv4_eq_of_eventuallyEq hev 2, pderiv4_const]
    simp [kerrDChris_2, kerrDChris_2_33]
  · have hev : (fun w => christoffel4 (kerrIngoingCylMetric4 M a) w 2 1 2) =ᶠ[𝓝 x]
        (fun w : Vec4 => poly8 ((fun r => (r : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) (w 2) / kerrDen a 0 1 (w 1) (w 2)) := by
      filter_upwards [isOpen_kerrIngoingCylDomain4.mem_nhds hx] with w hw
      rcases kerrCyl_denoms a hw with ⟨_, _, hs, hS⟩
      rw [christoffel4_kerrIngoingCylMetric4 M a hw]
      simp only [kerrChris, kerrChris_2, kerrChris_2_33, poly8, kerrDen, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]
      apply sub_eq_zero.mp; field_simp [hs, hS]; ring
    rw [pderiv4_eq_of_eventuallyEq hev 2, pderiv4_two_kerrPoly8 a 0 1 (fun r => (r : ℝ)) (fun r => (0 : ℝ)) (fun r => (0 : ℝ)) (fun r => (0 : ℝ)) (fun r => (0 : ℝ)) (fun r => (0 : ℝ)) (fun r => (0 : ℝ)) (fun r => (0 : ℝ)) (fun r => (0 : ℝ)) (by dsimp [poly8]; fun_prop) hx]
    simp only [kerrDChris_2, kerrDChris_2_33, poly8, poly8', kerrDen, kerrDenDerivY, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]
    generalize hS : (x 1) ^ 2 + a ^ 2 * (x 2) ^ 2 = S at hSig_ne ⊢
    apply sub_eq_zero.mp; field_simp [hs_ne, hSig_ne]; try rw [← hS]
    ring
  · have hev : (fun w => christoffel4 (kerrIngoingCylMetric4 M a) w 2 1 3) =ᶠ[𝓝 x]
        (fun w : Vec4 => poly8 ((fun r => (0 : ℝ)) (w 1)) ((fun r => (-a : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) ((fun r => (a : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) (w 2) / kerrDen a 0 1 (w 1) (w 2)) := by
      filter_upwards [isOpen_kerrIngoingCylDomain4.mem_nhds hx] with w hw
      rcases kerrCyl_denoms a hw with ⟨_, _, hs, hS⟩
      rw [christoffel4_kerrIngoingCylMetric4 M a hw]
      simp only [kerrChris, kerrChris_2, kerrChris_2_33, poly8, kerrDen, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]
      apply sub_eq_zero.mp; field_simp [hs, hS]; ring
    rw [pderiv4_eq_of_eventuallyEq hev 2, pderiv4_two_kerrPoly8 a 0 1 (fun r => (0 : ℝ)) (fun r => (-a : ℝ)) (fun r => (0 : ℝ)) (fun r => (a : ℝ)) (fun r => (0 : ℝ)) (fun r => (0 : ℝ)) (fun r => (0 : ℝ)) (fun r => (0 : ℝ)) (fun r => (0 : ℝ)) (by dsimp [poly8]; fun_prop) hx]
    simp only [kerrDChris_2, kerrDChris_2_33, poly8, poly8', kerrDen, kerrDenDerivY, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]
    generalize hS : (x 1) ^ 2 + a ^ 2 * (x 2) ^ 2 = S at hSig_ne ⊢
    apply sub_eq_zero.mp; field_simp [hs_ne, hSig_ne]; try rw [← hS]
    ring
  · have hev : (fun w => christoffel4 (kerrIngoingCylMetric4 M a) w 2 2 2) =ᶠ[𝓝 x]
        (fun w : Vec4 => poly8 ((fun r => (0 : ℝ)) (w 1)) ((fun r => (a ^ 2 + r ^ 2 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) (w 2) / kerrDen a 1 1 (w 1) (w 2)) := by
      filter_upwards [isOpen_kerrIngoingCylDomain4.mem_nhds hx] with w hw
      rcases kerrCyl_denoms a hw with ⟨_, _, hs, hS⟩
      rw [christoffel4_kerrIngoingCylMetric4 M a hw]
      simp only [kerrChris, kerrChris_2, kerrChris_2_33, poly8, kerrDen, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]
      apply sub_eq_zero.mp; field_simp [hs, hS]; ring
    rw [pderiv4_eq_of_eventuallyEq hev 2, pderiv4_two_kerrPoly8 a 1 1 (fun r => (0 : ℝ)) (fun r => (a ^ 2 + r ^ 2 : ℝ)) (fun r => (0 : ℝ)) (fun r => (0 : ℝ)) (fun r => (0 : ℝ)) (fun r => (0 : ℝ)) (fun r => (0 : ℝ)) (fun r => (0 : ℝ)) (fun r => (0 : ℝ)) (by dsimp [poly8]; fun_prop) hx]
    simp only [kerrDChris_2, kerrDChris_2_33, poly8, poly8', kerrDen, kerrDenDerivY, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]
    generalize hS : (x 1) ^ 2 + a ^ 2 * (x 2) ^ 2 = S at hSig_ne ⊢
    apply sub_eq_zero.mp; field_simp [hs_ne, hSig_ne]; try rw [← hS]
    ring
  · have hev : (fun w => christoffel4 (kerrIngoingCylMetric4 M a) w 2 2 3) =ᶠ[𝓝 x]
        fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_kerrIngoingCylDomain4.mem_nhds hx] with w hw
      rw [christoffel4_kerrIngoingCylMetric4 M a hw]
      simp [kerrChris, kerrChris_2, kerrChris_2_33]
    rw [pderiv4_eq_of_eventuallyEq hev 2, pderiv4_const]
    simp [kerrDChris_2, kerrDChris_2_33]
  · have hev : (fun w => christoffel4 (kerrIngoingCylMetric4 M a) w 2 3 3) =ᶠ[𝓝 x]
        (fun w : Vec4 => poly8 ((fun r => (0 : ℝ)) (w 1)) ((fun r => (2*M*a ^ 4*r + 4*M*a ^ 2*r ^ 3 + a ^ 2*r ^ 4 + r ^ 6 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) ((fun r => (-2*M*a ^ 4*r - 8*M*a ^ 2*r ^ 3 + 2*a ^ 4*r ^ 2 + a ^ 2*r ^ 4 - r ^ 6 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) ((fun r => (-2*M*a ^ 4*r + 4*M*a ^ 2*r ^ 3 + a ^ 6 - a ^ 4*r ^ 2 - 2*a ^ 2*r ^ 4 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) ((fun r => (2*M*a ^ 4*r - a ^ 6 - a ^ 4*r ^ 2 : ℝ)) (w 1)) ((fun r => (0 : ℝ)) (w 1)) (w 2) / kerrDen a 0 3 (w 1) (w 2)) := by
      filter_upwards [isOpen_kerrIngoingCylDomain4.mem_nhds hx] with w hw
      rcases kerrCyl_denoms a hw with ⟨_, _, hs, hS⟩
      rw [christoffel4_kerrIngoingCylMetric4 M a hw]
      simp only [kerrChris, kerrChris_2, kerrChris_2_33, poly8, kerrDen, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]
      apply sub_eq_zero.mp; field_simp [hs, hS]; ring
    rw [pderiv4_eq_of_eventuallyEq hev 2, pderiv4_two_kerrPoly8 a 0 3 (fun r => (0 : ℝ)) (fun r => (2*M*a ^ 4*r + 4*M*a ^ 2*r ^ 3 + a ^ 2*r ^ 4 + r ^ 6 : ℝ)) (fun r => (0 : ℝ)) (fun r => (-2*M*a ^ 4*r - 8*M*a ^ 2*r ^ 3 + 2*a ^ 4*r ^ 2 + a ^ 2*r ^ 4 - r ^ 6 : ℝ)) (fun r => (0 : ℝ)) (fun r => (-2*M*a ^ 4*r + 4*M*a ^ 2*r ^ 3 + a ^ 6 - a ^ 4*r ^ 2 - 2*a ^ 2*r ^ 4 : ℝ)) (fun r => (0 : ℝ)) (fun r => (2*M*a ^ 4*r - a ^ 6 - a ^ 4*r ^ 2 : ℝ)) (fun r => (0 : ℝ)) (by dsimp [poly8]; fun_prop) hx]
    simp only [kerrDChris_2, kerrDChris_2_33, poly8, poly8', kerrDen, kerrDenDerivY, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]
    generalize hS : (x 1) ^ 2 + a ^ 2 * (x 2) ^ 2 = S at hSig_ne ⊢
    apply sub_eq_zero.mp; field_simp [hs_ne, hSig_ne]; try rw [← hS]
    ring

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
      fin_cases μ <;> fin_cases ν <;> simp [kerrDChris_2, kerrDChris_2_33]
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
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
      and_self, and_false, false_and, ↓reduceIte,
      kerrChris, kerrChris_0, kerrChris_0_33, kerrChris_1, kerrChris_1_33, kerrChris_2, kerrChris_2_33, kerrChris_3, kerrChris_3_33, kerrDen, kerrChrisTraceVec]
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
  rcases kerrCyl_denoms a hx with ⟨_, _, _, hSig_ne⟩
  have hev : (fun w => ∑ σ : Fin 4, christoffel4 (kerrIngoingCylMetric4 M a) w σ σ μ) =ᶠ[𝓝 x]
      fun w : Vec4 => kerrChrisTraceVec a w μ := by
    filter_upwards [isOpen_kerrIngoingCylDomain4.mem_nhds hx] with w hw
    exact kerrChris_trace M a hw μ
  rw [pderiv4_eq_of_eventuallyEq hev ν]
  fin_cases μ <;> fin_cases ν <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
      and_self, and_false, false_and, ↓reduceIte, kerrChrisTraceVec, kerrDTraceMat]
  all_goals try exact pderiv4_const _ 0 x
  · have hcd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun w : Vec4 => 2 * w 1 / ((w 1) ^ 2 + a ^ 2 * (w 2) ^ 2)) kerrIngoingCylDomain4 :=
      ((contDiff_const.mul (contDiff_coord4 1)).contDiffOn).div
        (by simpa [kerrDen] using contDiffOn_kerrDen_vec4 a 0 1)
        (fun w hw => (kerrCyl_denoms a hw).2.2.2)
    have hdiff : DifferentiableAt ℝ (fun w : Vec4 => 2 * w 1 / ((w 1) ^ 2 + a ^ 2 * (w 2) ^ 2)) x :=
      (hcd.contDiffAt (isOpen_kerrIngoingCylDomain4.mem_nhds hx)).differentiableAt (by simp)
    exact pderiv4_eq_zero_of_indep hdiff fun t => by simp [basisVec4_apply]
  · have hfn : (fun w : Vec4 => 2 * w 1 / ((w 1) ^ 2 + a ^ 2 * (w 2) ^ 2)) =
        fun w : Vec4 => poly8 0 2 0 0 0 0 0 0 0 (w 1) / kerrDen a 0 1 (w 1) (w 2) := by
      ext w; simp [poly8, kerrDen]
    rw [hfn, pderiv4_one_kerrPoly8 a 0 1 (fun _ => 0) (fun _ => 2) (fun _ => 0) (fun _ => 0)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (by dsimp [poly8]; fun_prop) hx]
    dsimp only [poly8, poly8', kerrDen, kerrDenDerivR]
    apply sub_eq_zero.mp; field_simp [hSig_ne]; ring
  · have hfn : (fun w : Vec4 => 2 * w 1 / ((w 1) ^ 2 + a ^ 2 * (w 2) ^ 2)) =
        fun w : Vec4 => poly8 (2 * w 1) 0 0 0 0 0 0 0 0 (w 2) / kerrDen a 0 1 (w 1) (w 2) := by
      ext w; simp [poly8, kerrDen]
    rw [hfn, pderiv4_two_kerrPoly8 a 0 1 (fun r => 2 * r) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (by dsimp [poly8]; fun_prop) hx]
    dsimp only [poly8, poly8', kerrDen, kerrDenDerivY]
    apply sub_eq_zero.mp; field_simp [hSig_ne]; ring
  · have hcd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun w : Vec4 => 2 * w 1 / ((w 1) ^ 2 + a ^ 2 * (w 2) ^ 2)) kerrIngoingCylDomain4 :=
      ((contDiff_const.mul (contDiff_coord4 1)).contDiffOn).div
        (by simpa [kerrDen] using contDiffOn_kerrDen_vec4 a 0 1)
        (fun w hw => (kerrCyl_denoms a hw).2.2.2)
    have hdiff : DifferentiableAt ℝ (fun w : Vec4 => 2 * w 1 / ((w 1) ^ 2 + a ^ 2 * (w 2) ^ 2)) x :=
      (hcd.contDiffAt (isOpen_kerrIngoingCylDomain4.mem_nhds hx)).differentiableAt (by simp)
    exact pderiv4_eq_zero_of_indep hdiff fun t => by simp [basisVec4_apply]
  · have hcd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun w : Vec4 => 2 * a ^ 2 * w 2 / ((w 1) ^ 2 + a ^ 2 * (w 2) ^ 2)) kerrIngoingCylDomain4 :=
      ((contDiff_const.mul (contDiff_coord4 2)).contDiffOn).div
        (by simpa [kerrDen] using contDiffOn_kerrDen_vec4 a 0 1)
        (fun w hw => (kerrCyl_denoms a hw).2.2.2)
    have hdiff : DifferentiableAt ℝ
        (fun w : Vec4 => 2 * a ^ 2 * w 2 / ((w 1) ^ 2 + a ^ 2 * (w 2) ^ 2)) x :=
      (hcd.contDiffAt (isOpen_kerrIngoingCylDomain4.mem_nhds hx)).differentiableAt (by simp)
    exact pderiv4_eq_zero_of_indep hdiff fun t => by simp [basisVec4_apply]
  · have hfn : (fun w : Vec4 => 2 * a ^ 2 * w 2 / ((w 1) ^ 2 + a ^ 2 * (w 2) ^ 2)) =
        fun w : Vec4 => poly8 (2 * a ^ 2 * w 2) 0 0 0 0 0 0 0 0 (w 1) / kerrDen a 0 1 (w 1) (w 2) := by
      ext w; simp [poly8, kerrDen]
    rw [hfn, pderiv4_one_kerrPoly8 a 0 1 (fun y => 2 * a ^ 2 * y) (fun _ => 0) (fun _ => 0)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (by dsimp [poly8]; fun_prop) hx]
    dsimp only [poly8, poly8', kerrDen, kerrDenDerivR]
    apply sub_eq_zero.mp; field_simp [hSig_ne]; ring
  · have hfn : (fun w : Vec4 => 2 * a ^ 2 * w 2 / ((w 1) ^ 2 + a ^ 2 * (w 2) ^ 2)) =
        fun w : Vec4 => poly8 0 (2 * a ^ 2) 0 0 0 0 0 0 0 (w 2) / kerrDen a 0 1 (w 1) (w 2) := by
      ext w; simp [poly8, kerrDen]
    rw [hfn, pderiv4_two_kerrPoly8 a 0 1 (fun _ => 0) (fun _ => 2 * a ^ 2) (fun _ => 0)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (by dsimp [poly8]; fun_prop) hx]
    dsimp only [poly8, poly8', kerrDen, kerrDenDerivY]
    apply sub_eq_zero.mp; field_simp [hSig_ne]; ring
  · have hcd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun w : Vec4 => 2 * a ^ 2 * w 2 / ((w 1) ^ 2 + a ^ 2 * (w 2) ^ 2)) kerrIngoingCylDomain4 :=
      ((contDiff_const.mul (contDiff_coord4 2)).contDiffOn).div
        (by simpa [kerrDen] using contDiffOn_kerrDen_vec4 a 0 1)
        (fun w hw => (kerrCyl_denoms a hw).2.2.2)
    have hdiff : DifferentiableAt ℝ
        (fun w : Vec4 => 2 * a ^ 2 * w 2 / ((w 1) ^ 2 + a ^ 2 * (w 2) ^ 2)) x :=
      (hcd.contDiffAt (isOpen_kerrIngoingCylDomain4.mem_nhds hx)).differentiableAt (by simp)
    exact pderiv4_eq_zero_of_indep hdiff fun t => by simp [basisVec4_apply]

private def kerrRicciAlg (M a : ℝ) (x : Vec4) (μ ν : Fin 4) : ℝ :=
  (kerrDChris_1 M a x ν μ + kerrDChris_2 M a x ν μ) - kerrDTraceMat a x ν μ +
    (∑ σ : Fin 4, ∑ lam : Fin 4, kerrChris M a x σ σ lam * kerrChris M a x lam ν μ) -
    (∑ σ : Fin 4, ∑ lam : Fin 4, kerrChris M a x σ ν lam * kerrChris M a x lam σ μ)

private lemma kerrRicciAlg_zero_0 (M a : ℝ) {x : Vec4}
    (hs_ne : 1 - (x 2) ^ 2 ≠ 0) (hSig_ne : (x 1) ^ 2 + a ^ 2 * (x 2) ^ 2 ≠ 0) (ν : Fin 4) :
    kerrRicciAlg M a x 0 ν = 0 := by
  unfold kerrRicciAlg
  fin_cases ν <;>
    (simp only [Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte,
      kerrDChris_1, kerrDChris_1_33, kerrDChris_2, kerrDChris_2_33, kerrDTraceMat, kerrChris,
      kerrChris_0, kerrChris_0_33, kerrChris_1, kerrChris_1_33, kerrChris_2, kerrChris_2_33,
      kerrChris_3, kerrChris_3_33, kerrDen]
     generalize hS : (x 1) ^ 2 + a ^ 2 * (x 2) ^ 2 = S at hSig_ne ⊢
     apply sub_eq_zero.mp; field_simp [hs_ne, hSig_ne]; try rw [← hS]
     ring)

private lemma kerrRicciAlg_zero_1 (M a : ℝ) {x : Vec4}
    (hs_ne : 1 - (x 2) ^ 2 ≠ 0) (hSig_ne : (x 1) ^ 2 + a ^ 2 * (x 2) ^ 2 ≠ 0) (ν : Fin 4) :
    kerrRicciAlg M a x 1 ν = 0 := by
  unfold kerrRicciAlg
  fin_cases ν <;>
    (simp only [Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte,
      kerrDChris_1, kerrDChris_1_33, kerrDChris_2, kerrDChris_2_33, kerrDTraceMat, kerrChris,
      kerrChris_0, kerrChris_0_33, kerrChris_1, kerrChris_1_33, kerrChris_2, kerrChris_2_33,
      kerrChris_3, kerrChris_3_33, kerrDen]
     generalize hS : (x 1) ^ 2 + a ^ 2 * (x 2) ^ 2 = S at hSig_ne ⊢
     apply sub_eq_zero.mp; field_simp [hs_ne, hSig_ne]; try rw [← hS]
     ring)

private lemma kerrRicciAlg_zero_2 (M a : ℝ) {x : Vec4}
    (hs_ne : 1 - (x 2) ^ 2 ≠ 0) (hSig_ne : (x 1) ^ 2 + a ^ 2 * (x 2) ^ 2 ≠ 0) (ν : Fin 4) :
    kerrRicciAlg M a x 2 ν = 0 := by
  unfold kerrRicciAlg
  fin_cases ν <;>
    (simp only [Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte,
      kerrDChris_1, kerrDChris_1_33, kerrDChris_2, kerrDChris_2_33, kerrDTraceMat, kerrChris,
      kerrChris_0, kerrChris_0_33, kerrChris_1, kerrChris_1_33, kerrChris_2, kerrChris_2_33,
      kerrChris_3, kerrChris_3_33, kerrDen]
     generalize hS : (x 1) ^ 2 + a ^ 2 * (x 2) ^ 2 = S at hSig_ne ⊢
     apply sub_eq_zero.mp; field_simp [hs_ne, hSig_ne]; try rw [← hS]
     ring)

private lemma kerrRicciAlg_zero_3_012 (M a : ℝ) {x : Vec4}
    (hs_ne : 1 - (x 2) ^ 2 ≠ 0) (hSig_ne : (x 1) ^ 2 + a ^ 2 * (x 2) ^ 2 ≠ 0)
    (ν : Fin 4) (hν : ν ≠ 3) :
    kerrRicciAlg M a x 3 ν = 0 := by
  unfold kerrRicciAlg
  fin_cases ν
  · simp only [Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte,
      kerrDChris_1, kerrDChris_1_33, kerrDChris_2, kerrDChris_2_33, kerrDTraceMat, kerrChris,
      kerrChris_0, kerrChris_0_33, kerrChris_1, kerrChris_1_33, kerrChris_2, kerrChris_2_33,
      kerrChris_3, kerrChris_3_33, kerrDen]
    generalize hS : (x 1) ^ 2 + a ^ 2 * (x 2) ^ 2 = S at hSig_ne ⊢
    apply sub_eq_zero.mp; field_simp [hs_ne, hSig_ne]; try rw [← hS]
    ring
  · simp only [Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte,
      kerrDChris_1, kerrDChris_1_33, kerrDChris_2, kerrDChris_2_33, kerrDTraceMat, kerrChris,
      kerrChris_0, kerrChris_0_33, kerrChris_1, kerrChris_1_33, kerrChris_2, kerrChris_2_33,
      kerrChris_3, kerrChris_3_33, kerrDen]
    generalize hS : (x 1) ^ 2 + a ^ 2 * (x 2) ^ 2 = S at hSig_ne ⊢
    apply sub_eq_zero.mp; field_simp [hs_ne, hSig_ne]; try rw [← hS]
    ring
  · simp only [Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte,
      kerrDChris_1, kerrDChris_1_33, kerrDChris_2, kerrDChris_2_33, kerrDTraceMat, kerrChris,
      kerrChris_0, kerrChris_0_33, kerrChris_1, kerrChris_1_33, kerrChris_2, kerrChris_2_33,
      kerrChris_3, kerrChris_3_33, kerrDen]
    generalize hS : (x 1) ^ 2 + a ^ 2 * (x 2) ^ 2 = S at hSig_ne ⊢
    apply sub_eq_zero.mp; field_simp [hs_ne, hSig_ne]; try rw [← hS]
    ring
  · exact False.elim (hν rfl)

private lemma kerrRicciAlg_zero_33 (M a : ℝ) {x : Vec4}
    (hs_ne : 1 - (x 2) ^ 2 ≠ 0) (hSig_ne : (x 1) ^ 2 + a ^ 2 * (x 2) ^ 2 ≠ 0) :
    kerrRicciAlg M a x 3 3 = 0 := by
  unfold kerrRicciAlg
  simp only [Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
    Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte,
    kerrDChris_1, kerrDChris_1_33, kerrDChris_2, kerrDChris_2_33, kerrDTraceMat, kerrChris,
    kerrChris_0, kerrChris_0_33, kerrChris_1, kerrChris_1_33, kerrChris_2, kerrChris_2_33,
    kerrChris_3, kerrChris_3_33, kerrDen]
  generalize hS : (x 1) ^ 2 + a ^ 2 * (x 2) ^ 2 = S at hSig_ne ⊢
  apply sub_eq_zero.mp; field_simp [hs_ne, hSig_ne]; try rw [← hS]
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
        fin_cases ν <;> fin_cases μ <;> simp [kerrChris_0, kerrChris_0_33, kerrDen, basisVec4_apply]
    have hpd3 : pderiv4 3 (fun w => christoffel4 (kerrIngoingCylMetric4 M a) w 3 ν μ) x = 0 := by
      have hev : (fun w => christoffel4 (kerrIngoingCylMetric4 M a) w 3 ν μ) =ᶠ[𝓝 x]
          (fun w => kerrChris_3 M a w ν μ) := by
        filter_upwards [isOpen_kerrIngoingCylDomain4.mem_nhds hx] with w hw
        simpa [kerrChris] using christoffel4_kerrIngoingCylMetric4 M a hw 3 ν μ
      have hd3 : DifferentiableAt ℝ (fun w => kerrChris_3 M a w ν μ) x :=
        (hchris_diff 3 ν μ).congr_of_eventuallyEq hev.symm
      rw [pderiv4_eq_of_eventuallyEq hev 3]
      exact pderiv4_eq_zero_of_indep hd3 fun t => by
        fin_cases ν <;> fin_cases μ <;> simp [kerrChris_3, kerrChris_3_33, kerrDen, basisVec4_apply]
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
    rw [halg_eq]
    fin_cases μ
    · exact kerrRicciAlg_zero_0 M a hs_ne hSig_ne ν
    · exact kerrRicciAlg_zero_1 M a hs_ne hSig_ne ν
    · exact kerrRicciAlg_zero_2 M a hs_ne hSig_ne ν
    · by_cases hν : ν = 3
      · subst hν; exact kerrRicciAlg_zero_33 M a hs_ne hSig_ne
      · exact kerrRicciAlg_zero_3_012 M a hs_ne hSig_ne ν hν

/-! ### 3. Global two-chart `S²` polar 4D Einstein vacuum and symmetries -/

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

/-- Vanishing of all 40 components of `covDerivRicci4` for `kerrIngoingPolarMetric4` across both
stereographic charts on `kerrPositiveRadiusDomain4`. -/
theorem covDerivRicci4_kerrIngoingPolarMetric4_eq_zero (isNorth : Bool) (M a : ℝ)
    {z : Vec4} (hz : z ∈ kerrPositiveRadiusDomain4) (α μ ν : Fin 4) :
    covDerivRicci4 (kerrIngoingPolarMetric4 isNorth M a) z α μ ν = 0 := by
  have hvac := satisfiesEinsteinVacuum4_kerrIngoingPolarMetric4 isNorth M a
  have hev : ∀ p q : Fin 4,
      (fun w => ricci4 (kerrIngoingPolarMetric4 isNorth M a) w p q) =ᶠ[𝓝 z] fun _ => 0 := by
    intro p q
    filter_upwards [hvac.isOpen_domain.mem_nhds hz] with w hw
    exact hvac.ricci_zero w hw p q
  unfold covDerivRicci4
  rw [pderiv4_eq_of_eventuallyEq (hev μ ν) α, pderiv4_const]
  simp [hvac.ricci_zero z hz]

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

/-- Cylindrical horizon Killing generator `ξ_ℋ = ∂_{v_K} + Ω_ℋ ∂_φ = (1, 0, 0, Ω_ℋ)`. -/
def horizonKillingCylVec4 (M a : ℝ) (_x : Vec4) : Vec4 :=
  mkVec4 1 0 0 (kerrHorizonAngularVelocity M a)

/-- **Geometric Surface-Gravity Theorem (`∇_{ξ_ℋ} ξ_ℋ = κ_ℋ ξ_ℋ`)**:
Along the outer Kerr event horizon `{r = r_+(M, a)}` (`0 < M`, `|a| ≤ M`) in ingoing Kerr
coordinates, the Levi-Civita covariant acceleration `covDerivVec4` of the horizon Killing
generator `ξ_ℋ = ∂_{v_K} + Ω_ℋ ∂_φ` equals `kerrSurfaceGravity M a • ξ_ℋ`, tying the algebraic
surface gravity `(r_+ - M) / (2 M r_+)` directly to true 4D Levi-Civita geometry. -/
theorem covDerivVec4_horizonKillingCylVec4_on_horizon {M a : ℝ}
    (hM : 0 < M) (ha : |a| ≤ M) {x : Vec4}
    (hx : x ∈ kerrIngoingCylDomain4) (hr : x 1 = kerrOuterHorizonRadius M a) :
    covDerivVec4 (kerrIngoingCylMetric4 M a)
      (horizonKillingCylVec4 M a) (horizonKillingCylVec4 M a) x =
      kerrSurfaceGravity M a • horizonKillingCylVec4 M a x := by
  rcases kerrCyl_denoms a hx with ⟨_, _, hs_ne, hSig_ne⟩
  set rP := kerrOuterHorizonRadius M a
  have hM_ne : M ≠ 0 := ne_of_gt hM
  have hrP_pos : 0 < rP := by
    dsimp [rP]; exact kerrOuterHorizonRadius_pos hM
  have hrP_ne : rP ≠ 0 := ne_of_gt hrP_pos
  have hDel : kerrDelta M a rP = 0 := kerrDelta_outerHorizonRadius ha
  have ha2 : a ^ 2 = 2 * M * rP - rP ^ 2 := by
    unfold kerrDelta at hDel; linarith
  have hkap : kerrSurfaceGravity M a = (rP - M) / (2 * M * rP) := by
    unfold kerrSurfaceGravity
    have hsqrt : Real.sqrt (M ^ 2 - a ^ 2) = rP - M := by
      dsimp [rP]; unfold kerrOuterHorizonRadius; ring
    rw [hsqrt]
  have hOmH : kerrHorizonAngularVelocity M a = a / (2 * M * rP) := rfl
  ext σ
  simp only [covDerivVec4, horizonKillingCylVec4, PiLp.smul_apply, smul_eq_mul]
  have hp0 : ∀ μ : Fin 4, pderiv4 μ (fun _ : Vec4 => mkVec4 1 0 0 (kerrHorizonAngularVelocity M a) σ) x = 0 :=
    fun μ => pderiv4_const μ _ x
  simp_rw [hp0, mul_zero, Finset.sum_const_zero, zero_add, christoffel4_kerrIngoingCylMetric4 M a hx]
  fin_cases σ
  all_goals
    simp only [Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte,
      mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three,
      mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add,
      kerrChris, kerrChris_0, kerrChris_0_33, kerrChris_1, kerrChris_1_33,
      kerrChris_2, kerrChris_2_33, kerrChris_3, kerrChris_3_33,
      kerrDen, hOmH, hkap]
    rw [hr] at hSig_ne ⊢
    change _ = _
    apply sub_eq_zero.mp
    field_simp [hs_ne, hSig_ne, hM_ne, hrP_ne]
    (try rw [show a ^ 6 = (a ^ 2) ^ 3 by ring])
    (try rw [show a ^ 4 = (a ^ 2) ^ 2 by ring])
    (try rw [ha2])
    ring

end TruthMines.SubextremalKerrHorizonGluing
