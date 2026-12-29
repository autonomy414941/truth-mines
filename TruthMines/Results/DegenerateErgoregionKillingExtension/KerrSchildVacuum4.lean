module

public import TruthMines.Results.DegenerateErgoregionKillingExtension.KerrSchildGeometry4

/-!
# Global Cartesian Kerr–Schild Geometry, Inverse Metric, Lorentzian Signature, and `Ric(g) = 0`

Establishes the smooth four-dimensional differential-geometric properties of the global Cartesian
Kerr–Schild metric `kerrSchildKerrMetric4 M a` across `kerrSchildRegDomain4 a` and
`stationaryCylinder4 (extremalKerrAmbient3 M)` (`M > 0`, `|a| = M`):
* Oblate spheroidal radius `r = kerrSchildRadius4 a x`: strict positivity `r > M / √2 > 0` and
  discriminant positivity `ρ₂² + 4 a² x₃² > M⁴ / 16 > 0` across `extremalKerrAmbient3 M`,
  exact level-set identity `r² (x₁² + x₂²) + (r² + a²) x₃² = r² (r² + a²)`, `C^∞` smoothness, and
  explicit partial derivatives `∂_μ r`.
* Null covector normalization `ℓ₁² + ℓ₂² + ℓ₃² = 1`, exact determinant `det(g_KS x) = -1`,
  exact inverse `(g_KS x)⁻¹ = kerrSchildInvMat4 M a x`, and `IsLorentzianMatrix4 (g_KS x)`.
* Exact pure-vacuum Einstein equations `ricci4 (kerrSchildKerrMetric4 M a) x μ ν = 0` across all
  of `kerrSchildRegDomain4 a` (and hence `stationaryCylinder4 (extremalKerrAmbient3 M)`).
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix Set Topology
open scoped ContDiff

namespace TruthMines.DegenerateErgoregionKillingExtension

private def efPoly7 (c0 c1 c2 c3 c4 c5 c6 c7 s : ℝ) : ℝ :=
  c0 + c1 * s + c2 * s ^ 2 + c3 * s ^ 3 + c4 * s ^ 4 + c5 * s ^ 5 + c6 * s ^ 6 + c7 * s ^ 7

private def efPoly7' (c1 c2 c3 c4 c5 c6 c7 s : ℝ) : ℝ :=
  c1 + 2 * c2 * s + 3 * c3 * s ^ 2 + 4 * c4 * s ^ 3 + 5 * c5 * s ^ 4 + 6 * c6 * s ^ 5 +
    7 * c7 * s ^ 6

private lemma hasDerivAt_efPoly7 (c0 c1 c2 c3 c4 c5 c6 c7 s : ℝ) :
    HasDerivAt (efPoly7 c0 c1 c2 c3 c4 c5 c6 c7) (efPoly7' c1 c2 c3 c4 c5 c6 c7 s) s := by
  unfold efPoly7 efPoly7'
  have h1 := (hasDerivAt_id s).const_mul c1
  have h2 := (hasDerivAt_pow 2 s).const_mul c2
  have h3 := (hasDerivAt_pow 3 s).const_mul c3
  have h4 := (hasDerivAt_pow 4 s).const_mul c4
  have h5 := (hasDerivAt_pow 5 s).const_mul c5
  have h6 := (hasDerivAt_pow 6 s).const_mul c6
  have h7 := (hasDerivAt_pow 7 s).const_mul c7
  convert (((((((hasDerivAt_const s c0).fun_add h1).fun_add h2).fun_add h3).fun_add h4).fun_add
    h5).fun_add h6).fun_add h7 using 1
  norm_num; ring

private lemma differentiableAt_efRat {a : ℝ} {z : Vec4} (hz : z ∈ ingoingEFDomain4)
    (b c : ℕ) (P : ℝ → ℝ → ℝ) (hP : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => P p.1 p.2)) :
    DifferentiableAt ℝ (fun w : Vec4 => P (w 1) (w 2) / efDen a b c (w 1) (w 2)) z := by
  have hpair : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : Vec4 => (w 1, w 2)) z :=
    (contDiffAt_coord4 1 z).prodMk (contDiffAt_coord4 2 z)
  have hnum : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : Vec4 => P (w 1) (w 2)) z :=
    hP.contDiffAt.comp z hpair
  have hden : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : Vec4 => efDen a b c (w 1) (w 2)) z := by
    unfold efDen
    have hc1 := contDiffAt_coord4 (n := (⊤ : ℕ∞)) 1 z
    have hc2 := contDiffAt_coord4 (n := (⊤ : ℕ∞)) 2 z
    exact ((contDiffAt_const.sub (hc2.pow 2)).pow b).mul
      (((hc1.pow 2).add (contDiffAt_const.mul (hc2.pow 2))).pow c)
  exact ((hnum.div hden (efDen_ne_zero a b c hz)).of_le (by simp)).differentiableAt one_ne_zero

private lemma pderiv4_zero_ry {F : ℝ → ℝ → ℝ} {z : Vec4}
    (hdiff : DifferentiableAt ℝ (fun w : Vec4 => F (w 1) (w 2)) z) :
    pderiv4 0 (fun w : Vec4 => F (w 1) (w 2)) z = 0 := by
  refine pderiv4_eq_zero_of_indep hdiff fun t => ?_
  simp only [shift_basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero]

private lemma pderiv4_three_ry {F : ℝ → ℝ → ℝ} {z : Vec4}
    (hdiff : DifferentiableAt ℝ (fun w : Vec4 => F (w 1) (w 2)) z) :
    pderiv4 3 (fun w : Vec4 => F (w 1) (w 2)) z = 0 := by
  refine pderiv4_eq_zero_of_indep hdiff fun t => ?_
  simp only [shift_basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero]

private lemma pderiv4_one_efRat {a : ℝ} {z : Vec4} (hz : z ∈ ingoingEFDomain4)
    (b c : ℕ) (P : ℝ → ℝ → ℝ) (hP : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => P p.1 p.2))
    (PR : ℝ) (hPR : HasDerivAt (fun r => P r (z 2)) PR (z 1)) :
    pderiv4 1 (fun w : Vec4 => P (w 1) (w 2) / efDen a b c (w 1) (w 2)) z =
      (PR * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - P (z 1) (z 2) * (2 * (c : ℝ) * z 1)) /
        efDen a b (c + 1) (z 1) (z 2) := by
  have hden_ne : efDen a b c (z 1) (z 2) ≠ 0 := efDen_ne_zero a b c hz
  refine pderiv4_eq_of_hasDerivAt (differentiableAt_efRat hz b c P hP) ?_
  have hsh : (fun t : ℝ => P ((z + t • basisVec4 1) 1) ((z + t • basisVec4 1) 2) /
      efDen a b c ((z + t • basisVec4 1) 1) ((z + t • basisVec4 1) 2)) =
      fun t : ℝ => P (z 1 + t) (z 2) / efDen a b c (z 1 + t) (z 2) := by
    ext t; simp only [shift_basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero]
  rw [hsh]
  have hr_hd : HasDerivAt (fun t : ℝ => z 1 + t) 1 0 := by
    simpa only [id_eq] using (hasDerivAt_id (0 : ℝ)).const_add (z 1)
  have hPR' : HasDerivAt (fun r => P r (z 2)) PR (z 1 + 0) := by simpa only [add_zero] using hPR
  have hnum_hd : HasDerivAt (fun t : ℝ => P (z 1 + t) (z 2)) PR 0 := by
    convert (HasDerivAt.comp (0 : ℝ) hPR' hr_hd) using 1
    · rfl
    · ring
  have hsig_hd : HasDerivAt (fun r : ℝ => (r ^ 2 + a ^ 2 * (z 2) ^ 2) ^ c)
      ((c : ℝ) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) ^ (c - 1) * (2 * z 1)) (z 1 + 0) := by
    rw [add_zero]
    have hbase : HasDerivAt (fun r : ℝ => r ^ 2 + a ^ 2 * (z 2) ^ 2) (2 * z 1) (z 1) := by
      convert (hasDerivAt_pow 2 (z 1)).add_const (a ^ 2 * (z 2) ^ 2) using 1; norm_num
    convert hbase.pow c using 1
  have hden_hd : HasDerivAt (fun t : ℝ => efDen a b c (z 1 + t) (z 2))
      ((1 - (z 2) ^ 2) ^ b * ((c : ℝ) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) ^ (c - 1) * (2 * z 1))) 0 := by
    unfold efDen
    convert ((HasDerivAt.comp (0 : ℝ) hsig_hd hr_hd).const_mul ((1 - (z 2) ^ 2) ^ b)) using 1
    · rfl
    · ring
  convert hnum_hd.div hden_hd (by simpa only [add_zero] using hden_ne) using 1
  simp only [add_zero]
  rw [div_eq_div_iff (efDen_ne_zero a b (c + 1) hz) (pow_ne_zero 2 hden_ne)]
  simp only [efDen]
  cases c with
  | zero =>
      simp only [CharP.cast_eq_zero, pow_zero, zero_add, pow_one]
      ring
  | succ c' =>
      simp only [Nat.add_sub_cancel, pow_succ]
      push_cast
      ring

private lemma pderiv4_two_efRat {a : ℝ} {z : Vec4} (hz : z ∈ ingoingEFDomain4)
    (b c : ℕ) (P : ℝ → ℝ → ℝ) (hP : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => P p.1 p.2))
    (PY : ℝ) (hPY : HasDerivAt (fun y => P (z 1) y) PY (z 2)) :
    pderiv4 2 (fun w : Vec4 => P (w 1) (w 2) / efDen a b c (w 1) (w 2)) z =
      (PY * (1 - (z 2) ^ 2) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) -
        P (z 1) (z 2) *
          (-2 * (b : ℝ) * z 2 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) +
           (1 - (z 2) ^ 2) * (2 * (c : ℝ) * a ^ 2 * z 2))) /
        efDen a (b + 1) (c + 1) (z 1) (z 2) := by
  have hden_ne : efDen a b c (z 1) (z 2) ≠ 0 := efDen_ne_zero a b c hz
  refine pderiv4_eq_of_hasDerivAt (differentiableAt_efRat hz b c P hP) ?_
  have hsh : (fun t : ℝ => P ((z + t • basisVec4 2) 1) ((z + t • basisVec4 2) 2) /
      efDen a b c ((z + t • basisVec4 2) 1) ((z + t • basisVec4 2) 2)) =
      fun t : ℝ => P (z 1) (z 2 + t) / efDen a b c (z 1) (z 2 + t) := by
    ext t; simp only [shift_basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero]
  rw [hsh]
  have hy_hd : HasDerivAt (fun t : ℝ => z 2 + t) 1 0 := by
    simpa only [id_eq] using (hasDerivAt_id (0 : ℝ)).const_add (z 2)
  have hPY' : HasDerivAt (fun y => P (z 1) y) PY (z 2 + 0) := by simpa only [add_zero] using hPY
  have hnum_hd : HasDerivAt (fun t : ℝ => P (z 1) (z 2 + t)) PY 0 := by
    convert (HasDerivAt.comp (0 : ℝ) hPY' hy_hd) using 1
    · rfl
    · ring
  have hom_hd : HasDerivAt (fun y : ℝ => (1 - y ^ 2) ^ b)
      ((b : ℝ) * (1 - (z 2) ^ 2) ^ (b - 1) * (-2 * z 2)) (z 2) := by
    have hbase : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-2 * z 2) (z 2) := by
      convert (hasDerivAt_const (z 2) (1 : ℝ)).sub (hasDerivAt_pow 2 (z 2)) using 1
      norm_num
    convert hbase.pow b using 1
  have hsig_hd : HasDerivAt (fun y : ℝ => ((z 1) ^ 2 + a ^ 2 * y ^ 2) ^ c)
      ((c : ℝ) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) ^ (c - 1) * (2 * a ^ 2 * z 2)) (z 2) := by
    have hbase : HasDerivAt (fun y : ℝ => (z 1) ^ 2 + a ^ 2 * y ^ 2) (2 * a ^ 2 * z 2) (z 2) := by
      convert ((hasDerivAt_pow 2 (z 2)).const_mul (a ^ 2)).const_add ((z 1) ^ 2) using 1
      norm_num; ring
    convert hbase.pow c using 1
  have hden_y : HasDerivAt (fun y : ℝ => efDen a b c (z 1) y)
      (((b : ℝ) * (1 - (z 2) ^ 2) ^ (b - 1) * (-2 * z 2)) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) ^ c +
       (1 - (z 2) ^ 2) ^ b *
         ((c : ℝ) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) ^ (c - 1) * (2 * a ^ 2 * z 2))) (z 2 + 0) := by
    rw [add_zero]; unfold efDen; exact hom_hd.mul hsig_hd
  have hden_hd : HasDerivAt (fun t : ℝ => efDen a b c (z 1) (z 2 + t))
      (((b : ℝ) * (1 - (z 2) ^ 2) ^ (b - 1) * (-2 * z 2)) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) ^ c +
       (1 - (z 2) ^ 2) ^ b *
         ((c : ℝ) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) ^ (c - 1) * (2 * a ^ 2 * z 2))) 0 := by
    convert (HasDerivAt.comp (0 : ℝ) hden_y hy_hd) using 1
    · rfl
    · ring
  convert hnum_hd.div hden_hd (by simpa only [add_zero] using hden_ne) using 1
  simp only [add_zero]
  rw [div_eq_div_iff (efDen_ne_zero a (b + 1) (c + 1) hz) (pow_ne_zero 2 hden_ne)]
  simp only [efDen]
  cases b <;> cases c <;>
  · simp only [Nat.add_sub_cancel, CharP.cast_eq_zero, pow_succ, pow_zero, zero_add]
    push_cast
    ring

/-- Closed-form Christoffel symbols `Γ^σ_{μν}(g_EF)` of `ingoingEFKerrMetric4 M a`. -/
def efChristoffel4_00 (M a r y : ℝ) : Fin 4 → ℝ :=
  tab4 ((M*r ^ 4 - M*r ^ 2*y ^ 2*a ^ 2 + M*r ^ 2*a ^ 2 - M*y ^ 2*a ^ 4 : ℝ) / efDen a 0 3 r y) (0) ((2*M*r*y*a ^ 2 : ℝ) / efDen a 0 2 r y) ((-M*r ^ 4*y ^ 2*a + M*r ^ 4*a + M*r ^ 2*y ^ 4*a ^ 3 - 2*M*r ^ 2*y ^ 2*a ^ 3 + M*r ^ 2*a ^ 3 + M*y ^ 4*a ^ 5 - M*y ^ 2*a ^ 5 : ℝ) / efDen a 0 3 r y)

def efChristoffel4_01 (_M a r y : ℝ) : Fin 4 → ℝ :=
  tab4 (0) (0) ((y*a ^ 2 : ℝ) / efDen a 0 1 r y) ((r*y ^ 2*a - r*a : ℝ) / efDen a 0 1 r y)

def efChristoffel4_02 (M a r y : ℝ) : Fin 4 → ℝ :=
  tab4 ((2*M*r*y*a ^ 2 : ℝ) / efDen a 0 2 r y) ((y*a ^ 2 : ℝ) / efDen a 0 1 r y) ((-r ^ 3 - r*a ^ 2 : ℝ) / efDen a 1 1 r y) ((-2*M*r*y ^ 3*a ^ 3 + 2*M*r*y*a ^ 3 : ℝ) / efDen a 0 2 r y)

def efChristoffel4_03 (M a r y : ℝ) : Fin 4 → ℝ :=
  tab4 ((-M*r ^ 4*y ^ 2*a + M*r ^ 4*a + M*r ^ 2*y ^ 4*a ^ 3 - 2*M*r ^ 2*y ^ 2*a ^ 3 + M*r ^ 2*a ^ 3 + M*y ^ 4*a ^ 5 - M*y ^ 2*a ^ 5 : ℝ) / efDen a 0 3 r y) ((r*y ^ 2*a - r*a : ℝ) / efDen a 0 1 r y) ((-2*M*r*y ^ 3*a ^ 3 + 2*M*r*y*a ^ 3 : ℝ) / efDen a 0 2 r y) ((M*r ^ 4*y ^ 4*a ^ 2 - 2*M*r ^ 4*y ^ 2*a ^ 2 + M*r ^ 4*a ^ 2 - M*r ^ 2*y ^ 6*a ^ 4 + 3*M*r ^ 2*y ^ 4*a ^ 4 - 3*M*r ^ 2*y ^ 2*a ^ 4 + M*r ^ 2*a ^ 4 - M*y ^ 6*a ^ 6 + 2*M*y ^ 4*a ^ 6 - M*y ^ 2*a ^ 6 + r ^ 7*y ^ 2 - r ^ 7 + 2*r ^ 5*y ^ 4*a ^ 2 - r ^ 5*y ^ 2*a ^ 2 - r ^ 5*a ^ 2 + r ^ 3*y ^ 6*a ^ 4 + r ^ 3*y ^ 4*a ^ 4 - 2*r ^ 3*y ^ 2*a ^ 4 + r*y ^ 6*a ^ 6 - r*y ^ 4*a ^ 6 : ℝ) / efDen a 0 3 r y)

def efChristoffel4_0 (M a r y : ℝ) : Fin 4 → Fin 4 → ℝ :=
  tab4 (efChristoffel4_00 M a r y) (efChristoffel4_01 M a r y)
    (efChristoffel4_02 M a r y) (efChristoffel4_03 M a r y)

def efChristoffel4_10 (M a r y : ℝ) : Fin 4 → ℝ :=
  tab4 ((-2*M ^ 2*r ^ 3 + 2*M ^ 2*r*y ^ 2*a ^ 2 + M*r ^ 4 - M*r ^ 2*y ^ 2*a ^ 2 + M*r ^ 2*a ^ 2 - M*y ^ 2*a ^ 4 : ℝ) / efDen a 0 3 r y) ((-M*r ^ 2 + M*y ^ 2*a ^ 2 : ℝ) / efDen a 0 2 r y) (0) ((2*M ^ 2*r ^ 3*y ^ 2*a - 2*M ^ 2*r ^ 3*a - 2*M ^ 2*r*y ^ 4*a ^ 3 + 2*M ^ 2*r*y ^ 2*a ^ 3 - M*r ^ 4*y ^ 2*a + M*r ^ 4*a + M*r ^ 2*y ^ 4*a ^ 3 - 2*M*r ^ 2*y ^ 2*a ^ 3 + M*r ^ 2*a ^ 3 + M*y ^ 4*a ^ 5 - M*y ^ 2*a ^ 5 : ℝ) / efDen a 0 3 r y)

def efChristoffel4_11 (M a r y : ℝ) : Fin 4 → ℝ :=
  tab4 ((-M*r ^ 2 + M*y ^ 2*a ^ 2 : ℝ) / efDen a 0 2 r y) (0) ((y*a ^ 2 : ℝ) / efDen a 0 1 r y) ((M*r ^ 2*y ^ 2*a - M*r ^ 2*a - M*y ^ 4*a ^ 3 + M*y ^ 2*a ^ 3 + r ^ 3*y ^ 2*a - r ^ 3*a + r*y ^ 4*a ^ 3 - r*y ^ 2*a ^ 3 : ℝ) / efDen a 0 2 r y)

def efChristoffel4_12 (M a r y : ℝ) : Fin 4 → ℝ :=
  tab4 (0) ((y*a ^ 2 : ℝ) / efDen a 0 1 r y) ((2*M*r ^ 2 - r ^ 3 - r*a ^ 2 : ℝ) / efDen a 1 1 r y) (0)

def efChristoffel4_13 (M a r y : ℝ) : Fin 4 → ℝ :=
  tab4 ((2*M ^ 2*r ^ 3*y ^ 2*a - 2*M ^ 2*r ^ 3*a - 2*M ^ 2*r*y ^ 4*a ^ 3 + 2*M ^ 2*r*y ^ 2*a ^ 3 - M*r ^ 4*y ^ 2*a + M*r ^ 4*a + M*r ^ 2*y ^ 4*a ^ 3 - 2*M*r ^ 2*y ^ 2*a ^ 3 + M*r ^ 2*a ^ 3 + M*y ^ 4*a ^ 5 - M*y ^ 2*a ^ 5 : ℝ) / efDen a 0 3 r y) ((M*r ^ 2*y ^ 2*a - M*r ^ 2*a - M*y ^ 4*a ^ 3 + M*y ^ 2*a ^ 3 + r ^ 3*y ^ 2*a - r ^ 3*a + r*y ^ 4*a ^ 3 - r*y ^ 2*a ^ 3 : ℝ) / efDen a 0 2 r y) (0) ((-2*M ^ 2*r ^ 3*y ^ 4*a ^ 2 + 4*M ^ 2*r ^ 3*y ^ 2*a ^ 2 - 2*M ^ 2*r ^ 3*a ^ 2 + 2*M ^ 2*r*y ^ 6*a ^ 4 - 4*M ^ 2*r*y ^ 4*a ^ 4 + 2*M ^ 2*r*y ^ 2*a ^ 4 - 2*M*r ^ 6*y ^ 2 + 2*M*r ^ 6 - 3*M*r ^ 4*y ^ 4*a ^ 2 + 2*M*r ^ 4*y ^ 2*a ^ 2 + M*r ^ 4*a ^ 2 - 3*M*r ^ 2*y ^ 6*a ^ 4 + 5*M*r ^ 2*y ^ 4*a ^ 4 - 3*M*r ^ 2*y ^ 2*a ^ 4 + M*r ^ 2*a ^ 4 - M*y ^ 6*a ^ 6 + 2*M*y ^ 4*a ^ 6 - M*y ^ 2*a ^ 6 + r ^ 7*y ^ 2 - r ^ 7 + 2*r ^ 5*y ^ 4*a ^ 2 - r ^ 5*y ^ 2*a ^ 2 - r ^ 5*a ^ 2 + r ^ 3*y ^ 6*a ^ 4 + r ^ 3*y ^ 4*a ^ 4 - 2*r ^ 3*y ^ 2*a ^ 4 + r*y ^ 6*a ^ 6 - r*y ^ 4*a ^ 6 : ℝ) / efDen a 0 3 r y)

def efChristoffel4_1 (M a r y : ℝ) : Fin 4 → Fin 4 → ℝ :=
  tab4 (efChristoffel4_10 M a r y) (efChristoffel4_11 M a r y)
    (efChristoffel4_12 M a r y) (efChristoffel4_13 M a r y)

def efChristoffel4_20 (M a r y : ℝ) : Fin 4 → ℝ :=
  tab4 ((-2*M*r*y ^ 3*a ^ 2 + 2*M*r*y*a ^ 2 : ℝ) / efDen a 0 3 r y) (0) (0) ((-2*M*r ^ 3*y ^ 3*a + 2*M*r ^ 3*y*a - 2*M*r*y ^ 3*a ^ 3 + 2*M*r*y*a ^ 3 : ℝ) / efDen a 0 3 r y)

def efChristoffel4_21 (_M a r y : ℝ) : Fin 4 → ℝ :=
  tab4 (0) (0) ((r : ℝ) / efDen a 0 1 r y) ((-y ^ 3*a + y*a : ℝ) / efDen a 0 1 r y)

def efChristoffel4_22 (_M a r y : ℝ) : Fin 4 → ℝ :=
  tab4 (0) ((r : ℝ) / efDen a 0 1 r y) ((r ^ 2*y + y*a ^ 2 : ℝ) / efDen a 1 1 r y) (0)

def efChristoffel4_23 (M a r y : ℝ) : Fin 4 → ℝ :=
  tab4 ((-2*M*r ^ 3*y ^ 3*a + 2*M*r ^ 3*y*a - 2*M*r*y ^ 3*a ^ 3 + 2*M*r*y*a ^ 3 : ℝ) / efDen a 0 3 r y) ((-y ^ 3*a + y*a : ℝ) / efDen a 0 1 r y) (0) ((4*M*r ^ 3*y ^ 5*a ^ 2 - 8*M*r ^ 3*y ^ 3*a ^ 2 + 4*M*r ^ 3*y*a ^ 2 + 2*M*r*y ^ 7*a ^ 4 - 2*M*r*y ^ 5*a ^ 4 - 2*M*r*y ^ 3*a ^ 4 + 2*M*r*y*a ^ 4 - r ^ 6*y ^ 3 + r ^ 6*y - 2*r ^ 4*y ^ 5*a ^ 2 + r ^ 4*y ^ 3*a ^ 2 + r ^ 4*y*a ^ 2 - r ^ 2*y ^ 7*a ^ 4 - r ^ 2*y ^ 5*a ^ 4 + 2*r ^ 2*y ^ 3*a ^ 4 - y ^ 7*a ^ 6 + y ^ 5*a ^ 6 : ℝ) / efDen a 0 3 r y)

def efChristoffel4_2 (M a r y : ℝ) : Fin 4 → Fin 4 → ℝ :=
  tab4 (efChristoffel4_20 M a r y) (efChristoffel4_21 M a r y)
    (efChristoffel4_22 M a r y) (efChristoffel4_23 M a r y)

def efChristoffel4_30 (M a r y : ℝ) : Fin 4 → ℝ :=
  tab4 ((-M*r ^ 2*a + M*y ^ 2*a ^ 3 : ℝ) / efDen a 0 3 r y) (0) ((-2*M*r*y*a : ℝ) / efDen a 1 2 r y) ((M*r ^ 2*y ^ 2*a ^ 2 - M*r ^ 2*a ^ 2 - M*y ^ 4*a ^ 4 + M*y ^ 2*a ^ 4 : ℝ) / efDen a 0 3 r y)

def efChristoffel4_31 (_M a r y : ℝ) : Fin 4 → ℝ :=
  tab4 (0) (0) ((-y*a : ℝ) / efDen a 1 1 r y) ((r : ℝ) / efDen a 0 1 r y)

def efChristoffel4_32 (M a r y : ℝ) : Fin 4 → ℝ :=
  tab4 ((-2*M*r*y*a : ℝ) / efDen a 1 2 r y) ((-y*a : ℝ) / efDen a 1 1 r y) ((r*a : ℝ) / efDen a 1 1 r y) ((2*M*r*y ^ 3*a ^ 2 - 2*M*r*y*a ^ 2 - r ^ 4*y - 2*r ^ 2*y ^ 3*a ^ 2 - y ^ 5*a ^ 4 : ℝ) / efDen a 1 2 r y)

def efChristoffel4_33 (M a r y : ℝ) : Fin 4 → ℝ :=
  tab4 ((M*r ^ 2*y ^ 2*a ^ 2 - M*r ^ 2*a ^ 2 - M*y ^ 4*a ^ 4 + M*y ^ 2*a ^ 4 : ℝ) / efDen a 0 3 r y) ((r : ℝ) / efDen a 0 1 r y) ((2*M*r*y ^ 3*a ^ 2 - 2*M*r*y*a ^ 2 - r ^ 4*y - 2*r ^ 2*y ^ 3*a ^ 2 - y ^ 5*a ^ 4 : ℝ) / efDen a 1 2 r y) ((-M*r ^ 2*y ^ 4*a ^ 3 + 2*M*r ^ 2*y ^ 2*a ^ 3 - M*r ^ 2*a ^ 3 + M*y ^ 6*a ^ 5 - 2*M*y ^ 4*a ^ 5 + M*y ^ 2*a ^ 5 - r ^ 5*y ^ 2*a + r ^ 5*a - 2*r ^ 3*y ^ 4*a ^ 3 + 2*r ^ 3*y ^ 2*a ^ 3 - r*y ^ 6*a ^ 5 + r*y ^ 4*a ^ 5 : ℝ) / efDen a 0 3 r y)

def efChristoffel4_3 (M a r y : ℝ) : Fin 4 → Fin 4 → ℝ :=
  tab4 (efChristoffel4_30 M a r y) (efChristoffel4_31 M a r y)
    (efChristoffel4_32 M a r y) (efChristoffel4_33 M a r y)

def efChristoffel4 (M a r y : ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  tab4 (efChristoffel4_0 M a r y) (efChristoffel4_1 M a r y)
    (efChristoffel4_2 M a r y) (efChristoffel4_3 M a r y)

lemma contDiffOn_ingoingEFKerrMetric4 (M a : ℝ) (i j : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun w => ingoingEFKerrMetric4 M a w i j) ingoingEFDomain4 := by
  have hr := contDiffOn_coord4 (n := (⊤ : ℕ∞)) 1 ingoingEFDomain4
  have hy := contDiffOn_coord4 (n := (⊤ : ℕ∞)) 2 ingoingEFDomain4
  have hsig : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun w : Vec4 => (w 1) ^ 2 + a ^ 2 * (w 2) ^ 2) ingoingEFDomain4 :=
    (hr.pow 2).add (contDiffOn_const.mul (hy.pow 2))
  have hom : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => 1 - (w 2) ^ 2) ingoingEFDomain4 :=
    contDiffOn_const.sub (hy.pow 2)
  have hsig_ne : ∀ w ∈ ingoingEFDomain4, (w 1) ^ 2 + a ^ 2 * (w 2) ^ 2 ≠ 0 :=
    fun _ hw => ne_of_gt (sigma_pos_of_ingoingEF a hw)
  have hom_ne : ∀ w ∈ ingoingEFDomain4, 1 - (w 2) ^ 2 ≠ 0 :=
    fun _ hw => ne_of_gt (one_sub_sq_pos_of_ingoingEF hw)
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ingoingEFKerrMetric4,
      Matrix.of_apply, tab4_zero, tab4_one, tab4_two, tab4_three]
  · exact (((hr.pow 2).neg.sub (contDiffOn_const.mul (hy.pow 2))).add
      ((contDiffOn_const.mul hr))).div hsig hsig_ne
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact (((contDiffOn_const.mul hr).mul hom)).div hsig hsig_ne
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const.mul hom
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact hsig.div hom hom_ne
  · exact contDiffOn_const
  · exact (((contDiffOn_const.mul hr).mul hom)).div hsig hsig_ne
  · exact contDiffOn_const.mul hom
  · exact contDiffOn_const
  · exact (hom.mul ((((hr.pow 2).add contDiffOn_const).mul hsig).add
      ((contDiffOn_const.mul hr).mul hom))).div hsig hsig_ne

private lemma ingoingEFKerrMetric4_eq_efRat (M a : ℝ) (w : Vec4) (i j : Fin 4) :
    ingoingEFKerrMetric4 M a w i j =
      tab4 (tab4 ((2*M*(w 1) - (w 1) ^ 2 - (w 2) ^ 2*a ^ 2 : ℝ) / efDen a 0 1 (w 1) (w 2)) (1) (0 : ℝ) ((-2*M*(w 1)*(w 2) ^ 2*a + 2*M*(w 1)*a : ℝ) / efDen a 0 1 (w 1) (w 2))) (tab4 (1) (0 : ℝ) (0 : ℝ) ((-(w 2) ^ 2*a + a : ℝ) / efDen a 0 0 (w 1) (w 2))) (tab4 (0 : ℝ) (0 : ℝ) (((w 1) ^ 2 + (w 2) ^ 2*a ^ 2 : ℝ) / efDen a 1 0 (w 1) (w 2)) (0 : ℝ)) (tab4 ((-2*M*(w 1)*(w 2) ^ 2*a + 2*M*(w 1)*a : ℝ) / efDen a 0 1 (w 1) (w 2)) ((-(w 2) ^ 2*a + a : ℝ) / efDen a 0 0 (w 1) (w 2)) (0 : ℝ) ((2*M*(w 1)*(w 2) ^ 4*a ^ 2 - 4*M*(w 1)*(w 2) ^ 2*a ^ 2 + 2*M*(w 1)*a ^ 2 - (w 1) ^ 4*(w 2) ^ 2 + (w 1) ^ 4 - (w 1) ^ 2*(w 2) ^ 4*a ^ 2 + (w 1) ^ 2*a ^ 2 - (w 2) ^ 4*a ^ 4 + (w 2) ^ 2*a ^ 4 : ℝ) / efDen a 0 1 (w 1) (w 2))) i j := by
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ingoingEFKerrMetric4, efDen,
      Matrix.of_apply, tab4_zero, tab4_one, tab4_two, tab4_three, pow_zero, pow_one,
      one_mul, mul_one, div_one] <;>
    ring


private def efMetricD1_0 (M a : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  tab4 ((efPoly7' (2*M : ℝ) (-1 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - (2*M*(z 1) - (z 1) ^ 2 - (z 2) ^ 2*a ^ 2 : ℝ) * (2 * (1 : ℝ) * z 1)) / efDen a 0 2 (z 1) (z 2)) (0 : ℝ) (0 : ℝ) ((efPoly7' (-2*M*(z 2) ^ 2*a + 2*M*a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - (-2*M*(z 1)*(z 2) ^ 2*a + 2*M*(z 1)*a : ℝ) * (2 * (1 : ℝ) * z 1)) / efDen a 0 2 (z 1) (z 2))

private def efMetricD1_1 (_M a : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  tab4 (0 : ℝ) (0 : ℝ) (0 : ℝ) ((efPoly7' (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - (-(z 2) ^ 2*a + a : ℝ) * (2 * (0 : ℝ) * z 1)) / efDen a 0 1 (z 1) (z 2))

private def efMetricD1_2 (_M a : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  tab4 (0 : ℝ) (0 : ℝ) ((efPoly7' (0 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - ((z 1) ^ 2 + (z 2) ^ 2*a ^ 2 : ℝ) * (2 * (0 : ℝ) * z 1)) / efDen a 1 1 (z 1) (z 2)) (0 : ℝ)

private def efMetricD1_3 (M a : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  tab4 ((efPoly7' (-2*M*(z 2) ^ 2*a + 2*M*a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - (-2*M*(z 1)*(z 2) ^ 2*a + 2*M*(z 1)*a : ℝ) * (2 * (1 : ℝ) * z 1)) / efDen a 0 2 (z 1) (z 2)) ((efPoly7' (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - (-(z 2) ^ 2*a + a : ℝ) * (2 * (0 : ℝ) * z 1)) / efDen a 0 1 (z 1) (z 2)) (0 : ℝ) ((efPoly7' (2*M*(z 2) ^ 4*a ^ 2 - 4*M*(z 2) ^ 2*a ^ 2 + 2*M*a ^ 2 : ℝ) (-(z 2) ^ 4*a ^ 2 + a ^ 2 : ℝ) (0 : ℝ) (1 - (z 2) ^ 2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - (2*M*(z 1)*(z 2) ^ 4*a ^ 2 - 4*M*(z 1)*(z 2) ^ 2*a ^ 2 + 2*M*(z 1)*a ^ 2 - (z 1) ^ 4*(z 2) ^ 2 + (z 1) ^ 4 - (z 1) ^ 2*(z 2) ^ 4*a ^ 2 + (z 1) ^ 2*a ^ 2 - (z 2) ^ 4*a ^ 4 + (z 2) ^ 2*a ^ 4 : ℝ) * (2 * (1 : ℝ) * z 1)) / efDen a 0 2 (z 1) (z 2))

private def efMetricD1 (M a : ℝ) (z : Vec4) : Fin 4 → Fin 4 → ℝ :=
  tab4 (efMetricD1_0 M a z) (efMetricD1_1 M a z) (efMetricD1_2 M a z) (efMetricD1_3 M a z)


private def efMetricD2_0 (M a : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  tab4 ((efPoly7' (0 : ℝ) (-a ^ 2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2) * (1 - (z 2) ^ 2) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - (2*M*(z 1) - (z 1) ^ 2 - (z 2) ^ 2*a ^ 2 : ℝ) * (-2 * (0 : ℝ) * z 2 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) + (1 - (z 2) ^ 2) * (2 * (1 : ℝ) * a ^ 2 * z 2))) / efDen a 1 2 (z 1) (z 2)) (0 : ℝ) (0 : ℝ) ((efPoly7' (0 : ℝ) (-2*M*(z 1)*a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2) * (1 - (z 2) ^ 2) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - (-2*M*(z 1)*(z 2) ^ 2*a + 2*M*(z 1)*a : ℝ) * (-2 * (0 : ℝ) * z 2 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) + (1 - (z 2) ^ 2) * (2 * (1 : ℝ) * a ^ 2 * z 2))) / efDen a 1 2 (z 1) (z 2))

private def efMetricD2_1 (_M a : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  tab4 (0 : ℝ) (0 : ℝ) (0 : ℝ) ((efPoly7' (0 : ℝ) (-a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2) * (1 - (z 2) ^ 2) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - (-(z 2) ^ 2*a + a : ℝ) * (-2 * (0 : ℝ) * z 2 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) + (1 - (z 2) ^ 2) * (2 * (0 : ℝ) * a ^ 2 * z 2))) / efDen a 1 1 (z 1) (z 2))

private def efMetricD2_2 (_M a : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  tab4 (0 : ℝ) (0 : ℝ) ((efPoly7' (0 : ℝ) (a ^ 2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2) * (1 - (z 2) ^ 2) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - ((z 1) ^ 2 + (z 2) ^ 2*a ^ 2 : ℝ) * (-2 * (1 : ℝ) * z 2 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) + (1 - (z 2) ^ 2) * (2 * (0 : ℝ) * a ^ 2 * z 2))) / efDen a 2 1 (z 1) (z 2)) (0 : ℝ)

private def efMetricD2_3 (M a : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  tab4 ((efPoly7' (0 : ℝ) (-2*M*(z 1)*a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2) * (1 - (z 2) ^ 2) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - (-2*M*(z 1)*(z 2) ^ 2*a + 2*M*(z 1)*a : ℝ) * (-2 * (0 : ℝ) * z 2 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) + (1 - (z 2) ^ 2) * (2 * (1 : ℝ) * a ^ 2 * z 2))) / efDen a 1 2 (z 1) (z 2)) ((efPoly7' (0 : ℝ) (-a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2) * (1 - (z 2) ^ 2) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - (-(z 2) ^ 2*a + a : ℝ) * (-2 * (0 : ℝ) * z 2 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) + (1 - (z 2) ^ 2) * (2 * (0 : ℝ) * a ^ 2 * z 2))) / efDen a 1 1 (z 1) (z 2)) (0 : ℝ) ((efPoly7' (0 : ℝ) (-4*M*(z 1)*a ^ 2 - (z 1) ^ 4 + a ^ 4 : ℝ) (0 : ℝ) (2*M*(z 1)*a ^ 2 - (z 1) ^ 2*a ^ 2 - a ^ 4 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2) * (1 - (z 2) ^ 2) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - (2*M*(z 1)*(z 2) ^ 4*a ^ 2 - 4*M*(z 1)*(z 2) ^ 2*a ^ 2 + 2*M*(z 1)*a ^ 2 - (z 1) ^ 4*(z 2) ^ 2 + (z 1) ^ 4 - (z 1) ^ 2*(z 2) ^ 4*a ^ 2 + (z 1) ^ 2*a ^ 2 - (z 2) ^ 4*a ^ 4 + (z 2) ^ 2*a ^ 4 : ℝ) * (-2 * (0 : ℝ) * z 2 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) + (1 - (z 2) ^ 2) * (2 * (1 : ℝ) * a ^ 2 * z 2))) / efDen a 1 2 (z 1) (z 2))

private def efMetricD2 (M a : ℝ) (z : Vec4) : Fin 4 → Fin 4 → ℝ :=
  tab4 (efMetricD2_0 M a z) (efMetricD2_1 M a z) (efMetricD2_2 M a z) (efMetricD2_3 M a z)

private lemma christoffel4_ef_alg_0 (M a : ℝ) {z : Vec4}
    (hom_ne : 1 - (z 2) ^ 2 ≠ 0) (hsig_ne : (z 1) ^ 2 + a ^ 2 * (z 2) ^ 2 ≠ 0)
    (μ ν : Fin 4) :
    (1 / 2 : ℝ) * ∑ ρ : Fin 4, ingoingEFKerrInvMat4 M a z 0 ρ *
      ((tab4 (fun _ _ => 0) (efMetricD1 M a z) (efMetricD2 M a z) (fun _ _ => 0) μ ν ρ) +
       (tab4 (fun _ _ => 0) (efMetricD1 M a z) (efMetricD2 M a z) (fun _ _ => 0) ν μ ρ) -
       (tab4 (fun _ _ => 0) (efMetricD1 M a z) (efMetricD2 M a z) (fun _ _ => 0) ρ μ ν)) =
    efChristoffel4 M a (z 1) (z 2) 0 μ ν := by
  simp only [Fin.sum_univ_four]
  fin_cases μ <;> fin_cases ν <;>
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      ingoingEFKerrInvMat4, efChristoffel4, efChristoffel4_0, efChristoffel4_1, efChristoffel4_2, efChristoffel4_3, efChristoffel4_00, efChristoffel4_01, efChristoffel4_02, efChristoffel4_03, efChristoffel4_10, efChristoffel4_11, efChristoffel4_12, efChristoffel4_13, efChristoffel4_20, efChristoffel4_21, efChristoffel4_22, efChristoffel4_23, efChristoffel4_30, efChristoffel4_31, efChristoffel4_32, efChristoffel4_33, efPoly7', efDen,
      Matrix.of_apply, efMetricD1, efMetricD1_0, efMetricD1_1, efMetricD1_2, efMetricD1_3, efMetricD2, efMetricD2_0, efMetricD2_1, efMetricD2_2, efMetricD2_3, tab4_zero, tab4_one, tab4_two, tab4_three]
    generalize hO : 1 - (z 2) ^ 2 = om at hom_ne ⊢
    generalize hS : (z 1) ^ 2 + a ^ 2 * (z 2) ^ 2 = sig at hsig_ne ⊢
    field_simp [hom_ne, hsig_ne]
    subst hO hS
    ring

private lemma christoffel4_ef_alg_1 (M a : ℝ) {z : Vec4}
    (hom_ne : 1 - (z 2) ^ 2 ≠ 0) (hsig_ne : (z 1) ^ 2 + a ^ 2 * (z 2) ^ 2 ≠ 0)
    (μ ν : Fin 4) :
    (1 / 2 : ℝ) * ∑ ρ : Fin 4, ingoingEFKerrInvMat4 M a z 1 ρ *
      ((tab4 (fun _ _ => 0) (efMetricD1 M a z) (efMetricD2 M a z) (fun _ _ => 0) μ ν ρ) +
       (tab4 (fun _ _ => 0) (efMetricD1 M a z) (efMetricD2 M a z) (fun _ _ => 0) ν μ ρ) -
       (tab4 (fun _ _ => 0) (efMetricD1 M a z) (efMetricD2 M a z) (fun _ _ => 0) ρ μ ν)) =
    efChristoffel4 M a (z 1) (z 2) 1 μ ν := by
  simp only [Fin.sum_univ_four]
  fin_cases μ <;> fin_cases ν <;>
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      ingoingEFKerrInvMat4, efChristoffel4, efChristoffel4_0, efChristoffel4_1, efChristoffel4_2, efChristoffel4_3, efChristoffel4_00, efChristoffel4_01, efChristoffel4_02, efChristoffel4_03, efChristoffel4_10, efChristoffel4_11, efChristoffel4_12, efChristoffel4_13, efChristoffel4_20, efChristoffel4_21, efChristoffel4_22, efChristoffel4_23, efChristoffel4_30, efChristoffel4_31, efChristoffel4_32, efChristoffel4_33, efPoly7', efDen,
      Matrix.of_apply, efMetricD1, efMetricD1_0, efMetricD1_1, efMetricD1_2, efMetricD1_3, efMetricD2, efMetricD2_0, efMetricD2_1, efMetricD2_2, efMetricD2_3, tab4_zero, tab4_one, tab4_two, tab4_three]
    generalize hO : 1 - (z 2) ^ 2 = om at hom_ne ⊢
    generalize hS : (z 1) ^ 2 + a ^ 2 * (z 2) ^ 2 = sig at hsig_ne ⊢
    field_simp [hom_ne, hsig_ne]
    subst hO hS
    ring

private lemma christoffel4_ef_alg_2 (M a : ℝ) {z : Vec4}
    (hom_ne : 1 - (z 2) ^ 2 ≠ 0) (hsig_ne : (z 1) ^ 2 + a ^ 2 * (z 2) ^ 2 ≠ 0)
    (μ ν : Fin 4) :
    (1 / 2 : ℝ) * ∑ ρ : Fin 4, ingoingEFKerrInvMat4 M a z 2 ρ *
      ((tab4 (fun _ _ => 0) (efMetricD1 M a z) (efMetricD2 M a z) (fun _ _ => 0) μ ν ρ) +
       (tab4 (fun _ _ => 0) (efMetricD1 M a z) (efMetricD2 M a z) (fun _ _ => 0) ν μ ρ) -
       (tab4 (fun _ _ => 0) (efMetricD1 M a z) (efMetricD2 M a z) (fun _ _ => 0) ρ μ ν)) =
    efChristoffel4 M a (z 1) (z 2) 2 μ ν := by
  simp only [Fin.sum_univ_four]
  fin_cases μ <;> fin_cases ν <;>
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      ingoingEFKerrInvMat4, efChristoffel4, efChristoffel4_0, efChristoffel4_1, efChristoffel4_2, efChristoffel4_3, efChristoffel4_00, efChristoffel4_01, efChristoffel4_02, efChristoffel4_03, efChristoffel4_10, efChristoffel4_11, efChristoffel4_12, efChristoffel4_13, efChristoffel4_20, efChristoffel4_21, efChristoffel4_22, efChristoffel4_23, efChristoffel4_30, efChristoffel4_31, efChristoffel4_32, efChristoffel4_33, efPoly7', efDen,
      Matrix.of_apply, efMetricD1, efMetricD1_0, efMetricD1_1, efMetricD1_2, efMetricD1_3, efMetricD2, efMetricD2_0, efMetricD2_1, efMetricD2_2, efMetricD2_3, tab4_zero, tab4_one, tab4_two, tab4_three]
    generalize hO : 1 - (z 2) ^ 2 = om at hom_ne ⊢
    generalize hS : (z 1) ^ 2 + a ^ 2 * (z 2) ^ 2 = sig at hsig_ne ⊢
    field_simp [hom_ne, hsig_ne]
    subst hO hS
    ring

private lemma christoffel4_ef_alg_3 (M a : ℝ) {z : Vec4}
    (hom_ne : 1 - (z 2) ^ 2 ≠ 0) (hsig_ne : (z 1) ^ 2 + a ^ 2 * (z 2) ^ 2 ≠ 0)
    (μ ν : Fin 4) :
    (1 / 2 : ℝ) * ∑ ρ : Fin 4, ingoingEFKerrInvMat4 M a z 3 ρ *
      ((tab4 (fun _ _ => 0) (efMetricD1 M a z) (efMetricD2 M a z) (fun _ _ => 0) μ ν ρ) +
       (tab4 (fun _ _ => 0) (efMetricD1 M a z) (efMetricD2 M a z) (fun _ _ => 0) ν μ ρ) -
       (tab4 (fun _ _ => 0) (efMetricD1 M a z) (efMetricD2 M a z) (fun _ _ => 0) ρ μ ν)) =
    efChristoffel4 M a (z 1) (z 2) 3 μ ν := by
  simp only [Fin.sum_univ_four]
  fin_cases μ <;> fin_cases ν <;>
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      ingoingEFKerrInvMat4, efChristoffel4, efChristoffel4_0, efChristoffel4_1, efChristoffel4_2, efChristoffel4_3, efChristoffel4_00, efChristoffel4_01, efChristoffel4_02, efChristoffel4_03, efChristoffel4_10, efChristoffel4_11, efChristoffel4_12, efChristoffel4_13, efChristoffel4_20, efChristoffel4_21, efChristoffel4_22, efChristoffel4_23, efChristoffel4_30, efChristoffel4_31, efChristoffel4_32, efChristoffel4_33, efPoly7', efDen,
      Matrix.of_apply, efMetricD1, efMetricD1_0, efMetricD1_1, efMetricD1_2, efMetricD1_3, efMetricD2, efMetricD2_0, efMetricD2_1, efMetricD2_2, efMetricD2_3, tab4_zero, tab4_one, tab4_two, tab4_three]
    generalize hO : 1 - (z 2) ^ 2 = om at hom_ne ⊢
    generalize hS : (z 1) ^ 2 + a ^ 2 * (z 2) ^ 2 = sig at hsig_ne ⊢
    field_simp [hom_ne, hsig_ne]
    subst hO hS
    ring

lemma christoffel4_ingoingEFKerrMetric4 (M a : ℝ) {z : Vec4} (hz : z ∈ ingoingEFDomain4)
    (σ μ ν : Fin 4) :
    christoffel4 (ingoingEFKerrMetric4 M a) z σ μ ν = efChristoffel4 M a (z 1) (z 2) σ μ ν := by
  have hom_ne : 1 - (z 2) ^ 2 ≠ 0 := ne_of_gt (one_sub_sq_pos_of_ingoingEF hz)
  have hsig_ne : (z 1) ^ 2 + a ^ 2 * (z 2) ^ 2 ≠ 0 := ne_of_gt (sigma_pos_of_ingoingEF a hz)
  have hg_diff : ∀ i j : Fin 4, DifferentiableAt ℝ (fun w => ingoingEFKerrMetric4 M a w i j) z :=
    fun i j => (((contDiffOn_ingoingEFKerrMetric4 M a i j).contDiffAt
      (isOpen_ingoingEFDomain4.mem_nhds hz)).of_le (by simp)).differentiableAt one_ne_zero
  have hd0 : ∀ i j : Fin 4, pderiv4 0 (fun w => ingoingEFKerrMetric4 M a w i j) z = 0 := by
    intro i j
    refine pderiv4_eq_zero_of_indep (hg_diff i j) fun t => ?_
    simp only [ingoingEFKerrMetric4, shift_basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero]
  have hd3 : ∀ i j : Fin 4, pderiv4 3 (fun w => ingoingEFKerrMetric4 M a w i j) z = 0 := by
    intro i j
    refine pderiv4_eq_zero_of_indep (hg_diff i j) fun t => ?_
    simp only [ingoingEFKerrMetric4, shift_basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero]
  have hd1 : ∀ i j : Fin 4,
      pderiv4 1 (fun w => ingoingEFKerrMetric4 M a w i j) z =
        efMetricD1 M a z i j := by
    intro i j
    simp_rw [ingoingEFKerrMetric4_eq_efRat M a _ i j]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        efMetricD1, efMetricD1_0, efMetricD1_1, efMetricD1_2, efMetricD1_3, tab4_zero, tab4_one, tab4_two, tab4_three]
    · exact (pderiv4_one_efRat hz 0 1 (fun r y => (2*M*r - r ^ 2 - y ^ 2*a ^ 2 : ℝ))
        (by fun_prop) (efPoly7' (2*M : ℝ) (-1 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1))
        (by convert hasDerivAt_efPoly7 (-(z 2) ^ 2*a ^ 2 : ℝ) (2*M : ℝ) (-1 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) using 1; ext r; unfold efPoly7; ring)).trans (by push_cast; ring)
    · exact pderiv4_const 1 1 z
    · exact pderiv4_const 1 0 z
    · exact (pderiv4_one_efRat hz 0 1 (fun r y => (-2*M*r*y ^ 2*a + 2*M*r*a : ℝ))
        (by fun_prop) (efPoly7' (-2*M*(z 2) ^ 2*a + 2*M*a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1))
        (by convert hasDerivAt_efPoly7 (0 : ℝ) (-2*M*(z 2) ^ 2*a + 2*M*a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) using 1; ext r; unfold efPoly7; ring)).trans (by push_cast; ring)
    · exact pderiv4_const 1 1 z
    · exact pderiv4_const 1 0 z
    · exact pderiv4_const 1 0 z
    · exact (pderiv4_one_efRat hz 0 0 (fun r y => (-y ^ 2*a + a : ℝ))
        (by fun_prop) (efPoly7' (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1))
        (by convert hasDerivAt_efPoly7 (-(z 2) ^ 2*a + a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) using 1; ext r; unfold efPoly7; ring)).trans (by push_cast; ring)
    · exact pderiv4_const 1 0 z
    · exact pderiv4_const 1 0 z
    · exact (pderiv4_one_efRat hz 1 0 (fun r y => (r ^ 2 + y ^ 2*a ^ 2 : ℝ))
        (by fun_prop) (efPoly7' (0 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1))
        (by convert hasDerivAt_efPoly7 ((z 2) ^ 2*a ^ 2 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) using 1; ext r; unfold efPoly7; ring)).trans (by push_cast; ring)
    · exact pderiv4_const 1 0 z
    · exact (pderiv4_one_efRat hz 0 1 (fun r y => (-2*M*r*y ^ 2*a + 2*M*r*a : ℝ))
        (by fun_prop) (efPoly7' (-2*M*(z 2) ^ 2*a + 2*M*a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1))
        (by convert hasDerivAt_efPoly7 (0 : ℝ) (-2*M*(z 2) ^ 2*a + 2*M*a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) using 1; ext r; unfold efPoly7; ring)).trans (by push_cast; ring)
    · exact (pderiv4_one_efRat hz 0 0 (fun r y => (-y ^ 2*a + a : ℝ))
        (by fun_prop) (efPoly7' (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1))
        (by convert hasDerivAt_efPoly7 (-(z 2) ^ 2*a + a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) using 1; ext r; unfold efPoly7; ring)).trans (by push_cast; ring)
    · exact pderiv4_const 1 0 z
    · exact (pderiv4_one_efRat hz 0 1 (fun r y => (2*M*r*y ^ 4*a ^ 2 - 4*M*r*y ^ 2*a ^ 2 + 2*M*r*a ^ 2 - r ^ 4*y ^ 2 + r ^ 4 - r ^ 2*y ^ 4*a ^ 2 + r ^ 2*a ^ 2 - y ^ 4*a ^ 4 + y ^ 2*a ^ 4 : ℝ))
        (by fun_prop) (efPoly7' (2*M*(z 2) ^ 4*a ^ 2 - 4*M*(z 2) ^ 2*a ^ 2 + 2*M*a ^ 2 : ℝ) (-(z 2) ^ 4*a ^ 2 + a ^ 2 : ℝ) (0 : ℝ) (1 - (z 2) ^ 2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1))
        (by convert hasDerivAt_efPoly7 (-(z 2) ^ 4*a ^ 4 + (z 2) ^ 2*a ^ 4 : ℝ) (2*M*(z 2) ^ 4*a ^ 2 - 4*M*(z 2) ^ 2*a ^ 2 + 2*M*a ^ 2 : ℝ) (-(z 2) ^ 4*a ^ 2 + a ^ 2 : ℝ) (0 : ℝ) (1 - (z 2) ^ 2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) using 1; ext r; unfold efPoly7; ring)).trans (by push_cast; ring)
  have hd2 : ∀ i j : Fin 4,
      pderiv4 2 (fun w => ingoingEFKerrMetric4 M a w i j) z =
        efMetricD2 M a z i j := by
    intro i j
    simp_rw [ingoingEFKerrMetric4_eq_efRat M a _ i j]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        efMetricD2, efMetricD2_0, efMetricD2_1, efMetricD2_2, efMetricD2_3, tab4_zero, tab4_one, tab4_two, tab4_three]
    · exact (pderiv4_two_efRat hz 0 1 (fun r y => (2*M*r - r ^ 2 - y ^ 2*a ^ 2 : ℝ))
        (by fun_prop) (efPoly7' (0 : ℝ) (-a ^ 2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2))
        (by convert hasDerivAt_efPoly7 (2*M*(z 1) - (z 1) ^ 2 : ℝ) (0 : ℝ) (-a ^ 2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2) using 1; ext y; unfold efPoly7; ring)).trans (by push_cast; ring)
    · exact pderiv4_const 2 1 z
    · exact pderiv4_const 2 0 z
    · exact (pderiv4_two_efRat hz 0 1 (fun r y => (-2*M*r*y ^ 2*a + 2*M*r*a : ℝ))
        (by fun_prop) (efPoly7' (0 : ℝ) (-2*M*(z 1)*a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2))
        (by convert hasDerivAt_efPoly7 (2*M*(z 1)*a : ℝ) (0 : ℝ) (-2*M*(z 1)*a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2) using 1; ext y; unfold efPoly7; ring)).trans (by push_cast; ring)
    · exact pderiv4_const 2 1 z
    · exact pderiv4_const 2 0 z
    · exact pderiv4_const 2 0 z
    · exact (pderiv4_two_efRat hz 0 0 (fun r y => (-y ^ 2*a + a : ℝ))
        (by fun_prop) (efPoly7' (0 : ℝ) (-a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2))
        (by convert hasDerivAt_efPoly7 (a : ℝ) (0 : ℝ) (-a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2) using 1; ext y; unfold efPoly7; ring)).trans (by push_cast; ring)
    · exact pderiv4_const 2 0 z
    · exact pderiv4_const 2 0 z
    · exact (pderiv4_two_efRat hz 1 0 (fun r y => (r ^ 2 + y ^ 2*a ^ 2 : ℝ))
        (by fun_prop) (efPoly7' (0 : ℝ) (a ^ 2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2))
        (by convert hasDerivAt_efPoly7 ((z 1) ^ 2 : ℝ) (0 : ℝ) (a ^ 2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2) using 1; ext y; unfold efPoly7; ring)).trans (by push_cast; ring)
    · exact pderiv4_const 2 0 z
    · exact (pderiv4_two_efRat hz 0 1 (fun r y => (-2*M*r*y ^ 2*a + 2*M*r*a : ℝ))
        (by fun_prop) (efPoly7' (0 : ℝ) (-2*M*(z 1)*a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2))
        (by convert hasDerivAt_efPoly7 (2*M*(z 1)*a : ℝ) (0 : ℝ) (-2*M*(z 1)*a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2) using 1; ext y; unfold efPoly7; ring)).trans (by push_cast; ring)
    · exact (pderiv4_two_efRat hz 0 0 (fun r y => (-y ^ 2*a + a : ℝ))
        (by fun_prop) (efPoly7' (0 : ℝ) (-a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2))
        (by convert hasDerivAt_efPoly7 (a : ℝ) (0 : ℝ) (-a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2) using 1; ext y; unfold efPoly7; ring)).trans (by push_cast; ring)
    · exact pderiv4_const 2 0 z
    · exact (pderiv4_two_efRat hz 0 1 (fun r y => (2*M*r*y ^ 4*a ^ 2 - 4*M*r*y ^ 2*a ^ 2 + 2*M*r*a ^ 2 - r ^ 4*y ^ 2 + r ^ 4 - r ^ 2*y ^ 4*a ^ 2 + r ^ 2*a ^ 2 - y ^ 4*a ^ 4 + y ^ 2*a ^ 4 : ℝ))
        (by fun_prop) (efPoly7' (0 : ℝ) (-4*M*(z 1)*a ^ 2 - (z 1) ^ 4 + a ^ 4 : ℝ) (0 : ℝ) (2*M*(z 1)*a ^ 2 - (z 1) ^ 2*a ^ 2 - a ^ 4 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2))
        (by convert hasDerivAt_efPoly7 (2*M*(z 1)*a ^ 2 + (z 1) ^ 4 + (z 1) ^ 2*a ^ 2 : ℝ) (0 : ℝ) (-4*M*(z 1)*a ^ 2 - (z 1) ^ 4 + a ^ 4 : ℝ) (0 : ℝ) (2*M*(z 1)*a ^ 2 - (z 1) ^ 2*a ^ 2 - a ^ 4 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2) using 1; ext y; unfold efPoly7; ring)).trans (by push_cast; ring)
  have hd_all : ∀ k i j : Fin 4,
      pderiv4 k (fun w => ingoingEFKerrMetric4 M a w i j) z =
        tab4 (fun _ _ => 0) (efMetricD1 M a z) (efMetricD2 M a z) (fun _ _ => 0) k i j := by
    intro k i j
    fin_cases k
    · exact hd0 i j
    · exact hd1 i j
    · exact hd2 i j
    · exact hd3 i j
  unfold christoffel4
  rw [inv_ingoingEFKerrMetric4 M a hz]
  simp_rw [hd_all]
  fin_cases σ
  · exact christoffel4_ef_alg_0 M a hom_ne hsig_ne μ ν
  · exact christoffel4_ef_alg_1 M a hom_ne hsig_ne μ ν
  · exact christoffel4_ef_alg_2 M a hom_ne hsig_ne μ ν
  · exact christoffel4_ef_alg_3 M a hom_ne hsig_ne μ ν

private lemma efChristoffel4_trace_eq (M a r y : ℝ) (h1 : 1 - y ^ 2 ≠ 0)
    (hs : r ^ 2 + a ^ 2 * y ^ 2 ≠ 0) (μ : Fin 4) :
    (∑ σ : Fin 4, efChristoffel4 M a r y σ σ μ) =
      tab4 0 ((2 * r : ℝ) / efDen a 0 1 r y) ((2 * a ^ 2 * y : ℝ) / efDen a 0 1 r y) 0 μ := by
  simp only [Fin.sum_univ_four]
  fin_cases μ <;>
  · dsimp only [efChristoffel4, efChristoffel4_0, efChristoffel4_1, efChristoffel4_2, efChristoffel4_3,
      efChristoffel4_00, efChristoffel4_11, efChristoffel4_22, efChristoffel4_33, efDen]
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, tab4_zero, tab4_one, tab4_two, tab4_three]
    generalize hO : 1 - y ^ 2 = om at h1 ⊢
    generalize hS : r ^ 2 + a ^ 2 * y ^ 2 = sig at hs ⊢
    field_simp [h1, hs]
    subst hO hS
    ring


private def efChris1D1_0 (M a : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  tab4 ((efPoly7' (2*M ^ 2*(z 2) ^ 2*a ^ 2 : ℝ) (-M*(z 2) ^ 2*a ^ 2 + M*a ^ 2 : ℝ) (-2*M ^ 2 : ℝ) (M : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - (-2*M ^ 2*(z 1) ^ 3 + 2*M ^ 2*(z 1)*(z 2) ^ 2*a ^ 2 + M*(z 1) ^ 4 - M*(z 1) ^ 2*(z 2) ^ 2*a ^ 2 + M*(z 1) ^ 2*a ^ 2 - M*(z 2) ^ 2*a ^ 4 : ℝ) * (2 * (3 : ℝ) * z 1)) / efDen a 0 4 (z 1) (z 2)) ((efPoly7' (0 : ℝ) (-M : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - (-M*(z 1) ^ 2 + M*(z 2) ^ 2*a ^ 2 : ℝ) * (2 * (2 : ℝ) * z 1)) / efDen a 0 3 (z 1) (z 2)) (0 : ℝ) ((efPoly7' (-2*M ^ 2*(z 2) ^ 4*a ^ 3 + 2*M ^ 2*(z 2) ^ 2*a ^ 3 : ℝ) (M*(z 2) ^ 4*a ^ 3 - 2*M*(z 2) ^ 2*a ^ 3 + M*a ^ 3 : ℝ) (2*M ^ 2*(z 2) ^ 2*a - 2*M ^ 2*a : ℝ) (-M*(z 2) ^ 2*a + M*a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - (2*M ^ 2*(z 1) ^ 3*(z 2) ^ 2*a - 2*M ^ 2*(z 1) ^ 3*a - 2*M ^ 2*(z 1)*(z 2) ^ 4*a ^ 3 + 2*M ^ 2*(z 1)*(z 2) ^ 2*a ^ 3 - M*(z 1) ^ 4*(z 2) ^ 2*a + M*(z 1) ^ 4*a + M*(z 1) ^ 2*(z 2) ^ 4*a ^ 3 - 2*M*(z 1) ^ 2*(z 2) ^ 2*a ^ 3 + M*(z 1) ^ 2*a ^ 3 + M*(z 2) ^ 4*a ^ 5 - M*(z 2) ^ 2*a ^ 5 : ℝ) * (2 * (3 : ℝ) * z 1)) / efDen a 0 4 (z 1) (z 2))

private def efChris1D1_1 (M a : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  tab4 ((efPoly7' (0 : ℝ) (-M : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - (-M*(z 1) ^ 2 + M*(z 2) ^ 2*a ^ 2 : ℝ) * (2 * (2 : ℝ) * z 1)) / efDen a 0 3 (z 1) (z 2)) (0 : ℝ) ((efPoly7' (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - ((z 2)*a ^ 2 : ℝ) * (2 * (1 : ℝ) * z 1)) / efDen a 0 2 (z 1) (z 2)) ((efPoly7' ((z 2) ^ 4*a ^ 3 - (z 2) ^ 2*a ^ 3 : ℝ) (M*(z 2) ^ 2*a - M*a : ℝ) ((z 2) ^ 2*a - a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - (M*(z 1) ^ 2*(z 2) ^ 2*a - M*(z 1) ^ 2*a - M*(z 2) ^ 4*a ^ 3 + M*(z 2) ^ 2*a ^ 3 + (z 1) ^ 3*(z 2) ^ 2*a - (z 1) ^ 3*a + (z 1)*(z 2) ^ 4*a ^ 3 - (z 1)*(z 2) ^ 2*a ^ 3 : ℝ) * (2 * (2 : ℝ) * z 1)) / efDen a 0 3 (z 1) (z 2))

private def efChris1D1_2 (M a : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  tab4 (0 : ℝ) ((efPoly7' (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - ((z 2)*a ^ 2 : ℝ) * (2 * (1 : ℝ) * z 1)) / efDen a 0 2 (z 1) (z 2)) ((efPoly7' (-a ^ 2 : ℝ) (2*M : ℝ) (-1 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - (2*M*(z 1) ^ 2 - (z 1) ^ 3 - (z 1)*a ^ 2 : ℝ) * (2 * (1 : ℝ) * z 1)) / efDen a 1 2 (z 1) (z 2)) (0 : ℝ)

private def efChris1D1_33_p (M a : ℝ) (z : Vec4) : ℝ :=
  efPoly7'
    (2*M ^ 2*(z 2) ^ 6*a ^ 4 - 4*M ^ 2*(z 2) ^ 4*a ^ 4 + 2*M ^ 2*(z 2) ^ 2*a ^ 4 + (z 2) ^ 6*a ^ 6 - (z 2) ^ 4*a ^ 6)
    (-3*M*(z 2) ^ 6*a ^ 4 + 5*M*(z 2) ^ 4*a ^ 4 - 3*M*(z 2) ^ 2*a ^ 4 + M*a ^ 4)
    (-2*M ^ 2*(z 2) ^ 4*a ^ 2 + 4*M ^ 2*(z 2) ^ 2*a ^ 2 - 2*M ^ 2*a ^ 2 + (z 2) ^ 6*a ^ 4 + (z 2) ^ 4*a ^ 4 - 2*(z 2) ^ 2*a ^ 4)
    (-3*M*(z 2) ^ 4*a ^ 2 + 2*M*(z 2) ^ 2*a ^ 2 + M*a ^ 2)
    (2*(z 2) ^ 4*a ^ 2 - (z 2) ^ 2*a ^ 2 - a ^ 2)
    (-2*M*(z 2) ^ 2 + 2*M)
    ((z 2) ^ 2 - 1) (z 1)

private def efChris1D1_33_q (M a : ℝ) (z : Vec4) : ℝ :=
  (-2*M ^ 2*(z 1) ^ 3*(z 2) ^ 4*a ^ 2 + 4*M ^ 2*(z 1) ^ 3*(z 2) ^ 2*a ^ 2 - 2*M ^ 2*(z 1) ^ 3*a ^ 2 + 2*M ^ 2*(z 1)*(z 2) ^ 6*a ^ 4 - 4*M ^ 2*(z 1)*(z 2) ^ 4*a ^ 4 + 2*M ^ 2*(z 1)*(z 2) ^ 2*a ^ 4 - 2*M*(z 1) ^ 6*(z 2) ^ 2 + 2*M*(z 1) ^ 6 - 3*M*(z 1) ^ 4*(z 2) ^ 4*a ^ 2 + 2*M*(z 1) ^ 4*(z 2) ^ 2*a ^ 2 + M*(z 1) ^ 4*a ^ 2) +
  (-3*M*(z 1) ^ 2*(z 2) ^ 6*a ^ 4 + 5*M*(z 1) ^ 2*(z 2) ^ 4*a ^ 4 - 3*M*(z 1) ^ 2*(z 2) ^ 2*a ^ 4 + M*(z 1) ^ 2*a ^ 4 - M*(z 2) ^ 6*a ^ 6 + 2*M*(z 2) ^ 4*a ^ 6 - M*(z 2) ^ 2*a ^ 6 + (z 1) ^ 7*(z 2) ^ 2 - (z 1) ^ 7 + 2*(z 1) ^ 5*(z 2) ^ 4*a ^ 2 - (z 1) ^ 5*(z 2) ^ 2*a ^ 2 - (z 1) ^ 5*a ^ 2 + (z 1) ^ 3*(z 2) ^ 6*a ^ 4 + (z 1) ^ 3*(z 2) ^ 4*a ^ 4 - 2*(z 1) ^ 3*(z 2) ^ 2*a ^ 4 + (z 1)*(z 2) ^ 6*a ^ 6 - (z 1)*(z 2) ^ 4*a ^ 6)

private def efChris1D1_3 (M a : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  tab4 (efChris1D1_0 M a z 3) (efChris1D1_1 M a z 3) (0 : ℝ)
    ((efChris1D1_33_p M a z * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) -
      efChris1D1_33_q M a z * (2 * (3 : ℝ) * z 1)) / efDen a 0 4 (z 1) (z 2))

private def efChris1D1 (M a : ℝ) (z : Vec4) : Fin 4 → Fin 4 → ℝ :=
  tab4 (efChris1D1_0 M a z) (efChris1D1_1 M a z) (efChris1D1_2 M a z) (efChris1D1_3 M a z)


private def efChris2D2_0 (M a : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  tab4 ((efPoly7' (2*M*(z 1)*a ^ 2 : ℝ) (0 : ℝ) (-2*M*(z 1)*a ^ 2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2) * (1 - (z 2) ^ 2) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - (-2*M*(z 1)*(z 2) ^ 3*a ^ 2 + 2*M*(z 1)*(z 2)*a ^ 2 : ℝ) * (-2 * (0 : ℝ) * z 2 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) + (1 - (z 2) ^ 2) * (2 * (3 : ℝ) * a ^ 2 * z 2))) / efDen a 1 4 (z 1) (z 2)) (0 : ℝ) (0 : ℝ) ((efPoly7' (2*M*(z 1) ^ 3*a + 2*M*(z 1)*a ^ 3 : ℝ) (0 : ℝ) (-2*M*(z 1) ^ 3*a - 2*M*(z 1)*a ^ 3 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2) * (1 - (z 2) ^ 2) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - (-2*M*(z 1) ^ 3*(z 2) ^ 3*a + 2*M*(z 1) ^ 3*(z 2)*a - 2*M*(z 1)*(z 2) ^ 3*a ^ 3 + 2*M*(z 1)*(z 2)*a ^ 3 : ℝ) * (-2 * (0 : ℝ) * z 2 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) + (1 - (z 2) ^ 2) * (2 * (3 : ℝ) * a ^ 2 * z 2))) / efDen a 1 4 (z 1) (z 2))

private def efChris2D2_1 (_M a : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  tab4 (0 : ℝ) (0 : ℝ) ((efPoly7' (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2) * (1 - (z 2) ^ 2) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - ((z 1) : ℝ) * (-2 * (0 : ℝ) * z 2 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) + (1 - (z 2) ^ 2) * (2 * (1 : ℝ) * a ^ 2 * z 2))) / efDen a 1 2 (z 1) (z 2)) ((efPoly7' (a : ℝ) (0 : ℝ) (-a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2) * (1 - (z 2) ^ 2) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - (-(z 2) ^ 3*a + (z 2)*a : ℝ) * (-2 * (0 : ℝ) * z 2 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) + (1 - (z 2) ^ 2) * (2 * (1 : ℝ) * a ^ 2 * z 2))) / efDen a 1 2 (z 1) (z 2))

private def efChris2D2_2 (_M a : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  tab4 (0 : ℝ) ((efPoly7' (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2) * (1 - (z 2) ^ 2) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - ((z 1) : ℝ) * (-2 * (0 : ℝ) * z 2 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) + (1 - (z 2) ^ 2) * (2 * (1 : ℝ) * a ^ 2 * z 2))) / efDen a 1 2 (z 1) (z 2)) ((efPoly7' ((z 1) ^ 2 + a ^ 2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2) * (1 - (z 2) ^ 2) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - ((z 1) ^ 2*(z 2) + (z 2)*a ^ 2 : ℝ) * (-2 * (1 : ℝ) * z 2 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) + (1 - (z 2) ^ 2) * (2 * (1 : ℝ) * a ^ 2 * z 2))) / efDen a 2 2 (z 1) (z 2)) (0 : ℝ)

private def efChris2D2_3 (M a : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  tab4 ((efPoly7' (2*M*(z 1) ^ 3*a + 2*M*(z 1)*a ^ 3 : ℝ) (0 : ℝ) (-2*M*(z 1) ^ 3*a - 2*M*(z 1)*a ^ 3 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2) * (1 - (z 2) ^ 2) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - (-2*M*(z 1) ^ 3*(z 2) ^ 3*a + 2*M*(z 1) ^ 3*(z 2)*a - 2*M*(z 1)*(z 2) ^ 3*a ^ 3 + 2*M*(z 1)*(z 2)*a ^ 3 : ℝ) * (-2 * (0 : ℝ) * z 2 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) + (1 - (z 2) ^ 2) * (2 * (3 : ℝ) * a ^ 2 * z 2))) / efDen a 1 4 (z 1) (z 2)) ((efPoly7' (a : ℝ) (0 : ℝ) (-a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2) * (1 - (z 2) ^ 2) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - (-(z 2) ^ 3*a + (z 2)*a : ℝ) * (-2 * (0 : ℝ) * z 2 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) + (1 - (z 2) ^ 2) * (2 * (1 : ℝ) * a ^ 2 * z 2))) / efDen a 1 2 (z 1) (z 2)) (0 : ℝ) ((efPoly7' (4*M*(z 1) ^ 3*a ^ 2 + 2*M*(z 1)*a ^ 4 + (z 1) ^ 6 + (z 1) ^ 4*a ^ 2 : ℝ) (0 : ℝ) (-8*M*(z 1) ^ 3*a ^ 2 - 2*M*(z 1)*a ^ 4 - (z 1) ^ 6 + (z 1) ^ 4*a ^ 2 + 2*(z 1) ^ 2*a ^ 4 : ℝ) (0 : ℝ) (4*M*(z 1) ^ 3*a ^ 2 - 2*M*(z 1)*a ^ 4 - 2*(z 1) ^ 4*a ^ 2 - (z 1) ^ 2*a ^ 4 + a ^ 6 : ℝ) (0 : ℝ) (2*M*(z 1)*a ^ 4 - (z 1) ^ 2*a ^ 4 - a ^ 6 : ℝ) (z 2) * (1 - (z 2) ^ 2) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - (4*M*(z 1) ^ 3*(z 2) ^ 5*a ^ 2 - 8*M*(z 1) ^ 3*(z 2) ^ 3*a ^ 2 + 4*M*(z 1) ^ 3*(z 2)*a ^ 2 + 2*M*(z 1)*(z 2) ^ 7*a ^ 4 - 2*M*(z 1)*(z 2) ^ 5*a ^ 4 - 2*M*(z 1)*(z 2) ^ 3*a ^ 4 + 2*M*(z 1)*(z 2)*a ^ 4 - (z 1) ^ 6*(z 2) ^ 3 + (z 1) ^ 6*(z 2) - 2*(z 1) ^ 4*(z 2) ^ 5*a ^ 2 + (z 1) ^ 4*(z 2) ^ 3*a ^ 2 + (z 1) ^ 4*(z 2)*a ^ 2 - (z 1) ^ 2*(z 2) ^ 7*a ^ 4 - (z 1) ^ 2*(z 2) ^ 5*a ^ 4 + 2*(z 1) ^ 2*(z 2) ^ 3*a ^ 4 - (z 2) ^ 7*a ^ 6 + (z 2) ^ 5*a ^ 6 : ℝ) * (-2 * (0 : ℝ) * z 2 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) + (1 - (z 2) ^ 2) * (2 * (3 : ℝ) * a ^ 2 * z 2))) / efDen a 1 4 (z 1) (z 2))

private def efChris2D2 (M a : ℝ) (z : Vec4) : Fin 4 → Fin 4 → ℝ :=
  tab4 (efChris2D2_0 M a z) (efChris2D2_1 M a z) (efChris2D2_2 M a z) (efChris2D2_3 M a z)

/-- Coordinate derivative of the trace of the connection in ingoing EF coordinates. -/
private def efTraceDeriv (a : ℝ) (z : Vec4) (ν μ : Fin 4) : ℝ :=
  tab4 0
    (tab4 0
      ((2 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - (2 * z 1) * (2 * (1 : ℝ) * z 1)) / efDen a 0 2 (z 1) (z 2))
      ((0 * (1 - (z 2) ^ 2) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) -
        (2 * z 1) * (-2 * (0 : ℝ) * z 2 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) +
          (1 - (z 2) ^ 2) * (2 * (1 : ℝ) * a ^ 2 * z 2))) / efDen a 1 2 (z 1) (z 2))
      0 ν)
    (tab4 0
      ((0 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) -
        (2 * a ^ 2 * z 2) * (2 * (1 : ℝ) * z 1)) / efDen a 0 2 (z 1) (z 2))
      (((2 * a ^ 2) * (1 - (z 2) ^ 2) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) -
        (2 * a ^ 2 * z 2) * (-2 * (0 : ℝ) * z 2 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) +
          (1 - (z 2) ^ 2) * (2 * (1 : ℝ) * a ^ 2 * z 2))) / efDen a 1 2 (z 1) (z 2))
      0 ν)
    0 μ

/-- The two active derivative directions, trace correction and quadratic connection term. -/
private def efRicciEntry (M a : ℝ) (z : Vec4) (ν μ : Fin 4) : ℝ :=
  efChris1D1 M a z ν μ + efChris2D2 M a z ν μ - efTraceDeriv a z ν μ +
  ∑ σ : Fin 4, ∑ τ : Fin 4,
    (efChristoffel4 M a (z 1) (z 2) σ σ τ * efChristoffel4 M a (z 1) (z 2) τ ν μ -
     efChristoffel4 M a (z 1) (z 2) σ ν τ * efChristoffel4 M a (z 1) (z 2) τ σ μ)

section

-- Unfold the finite tables after reducing each index. The ordinary arithmetic
-- simp rules discard zero factors before we clear denominators.
attribute [local simp]
  tab4_zero tab4_one tab4_two tab4_three efTraceDeriv efChristoffel4
  efChristoffel4_0 efChristoffel4_1 efChristoffel4_2 efChristoffel4_3 efChristoffel4_00
  efChristoffel4_01 efChristoffel4_02 efChristoffel4_03 efChristoffel4_10 efChristoffel4_11
  efChristoffel4_12 efChristoffel4_13 efChristoffel4_20 efChristoffel4_21 efChristoffel4_22
  efChristoffel4_23 efChristoffel4_30 efChristoffel4_31 efChristoffel4_32 efChristoffel4_33
  efDen efChris1D1 efChris1D1_0 efChris1D1_1 efChris1D1_2 efChris1D1_3 efChris1D1_33_p
  efChris1D1_33_q efChris2D2 efChris2D2_0 efChris2D2_1 efChris2D2_2 efChris2D2_3 efPoly7'

private lemma ricci4_ef_alg_0 (M a : ℝ) {z : Vec4}
    (hom_ne : 1 - (z 2) ^ 2 ≠ 0) (hsig_ne : (z 1) ^ 2 + a ^ 2 * (z 2) ^ 2 ≠ 0)
    (ν : Fin 4) : efRicciEntry M a z ν 0 = 0 := by
  simp only [efRicciEntry, Fin.sum_univ_four]
  fin_cases ν <;>
  · simp
    generalize hO : 1 - (z 2) ^ 2 = om at hom_ne ⊢
    generalize hS : (z 1) ^ 2 + a ^ 2 * (z 2) ^ 2 = sig at hsig_ne ⊢
    field_simp [hom_ne, hsig_ne]
    subst hO hS
    ring

private lemma ricci4_ef_alg_1 (M a : ℝ) {z : Vec4}
    (hom_ne : 1 - (z 2) ^ 2 ≠ 0) (hsig_ne : (z 1) ^ 2 + a ^ 2 * (z 2) ^ 2 ≠ 0)
    (ν : Fin 4) : efRicciEntry M a z ν 1 = 0 := by
  simp only [efRicciEntry, Fin.sum_univ_four]
  fin_cases ν <;>
  · simp
    generalize hO : 1 - (z 2) ^ 2 = om at hom_ne ⊢
    generalize hS : (z 1) ^ 2 + a ^ 2 * (z 2) ^ 2 = sig at hsig_ne ⊢
    field_simp [hom_ne, hsig_ne]
    subst hO hS
    ring

private lemma ricci4_ef_alg_2 (M a : ℝ) {z : Vec4}
    (hom_ne : 1 - (z 2) ^ 2 ≠ 0) (hsig_ne : (z 1) ^ 2 + a ^ 2 * (z 2) ^ 2 ≠ 0)
    (ν : Fin 4) : efRicciEntry M a z ν 2 = 0 := by
  simp only [efRicciEntry, Fin.sum_univ_four]
  fin_cases ν <;>
  · simp
    generalize hO : 1 - (z 2) ^ 2 = om at hom_ne ⊢
    generalize hS : (z 1) ^ 2 + a ^ 2 * (z 2) ^ 2 = sig at hsig_ne ⊢
    field_simp [hom_ne, hsig_ne]
    subst hO hS
    ring

private lemma ricci4_ef_alg_3 (M a : ℝ) {z : Vec4}
    (hom_ne : 1 - (z 2) ^ 2 ≠ 0) (hsig_ne : (z 1) ^ 2 + a ^ 2 * (z 2) ^ 2 ≠ 0)
    (ν : Fin 4) : efRicciEntry M a z ν 3 = 0 := by
  simp only [efRicciEntry, Fin.sum_univ_four]
  fin_cases ν <;>
  · simp
    generalize hO : 1 - (z 2) ^ 2 = om at hom_ne ⊢
    generalize hS : (z 1) ^ 2 + a ^ 2 * (z 2) ^ 2 = sig at hsig_ne ⊢
    field_simp [hom_ne, hsig_ne]
    subst hO hS
    ring

end

private lemma pderiv4_one_efChristoffel4 (M a : ℝ) {z : Vec4} (hz : z ∈ ingoingEFDomain4)
    (p q : Fin 4) :
    pderiv4 1 (fun w => efChristoffel4 M a (w 1) (w 2) 1 p q) z =
      efChris1D1 M a z p q := by
  fin_cases p <;> fin_cases q <;>
    (dsimp only [efChristoffel4, efChristoffel4_1, efChristoffel4_10, efChristoffel4_11, efChristoffel4_12, efChristoffel4_13,
      efChris1D1, efChris1D1_0, efChris1D1_1, efChris1D1_2, efChris1D1_3, efChris1D1_33_p, efChris1D1_33_q];
     simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, tab4_zero, tab4_one, tab4_two, tab4_three])
  · exact (pderiv4_one_efRat hz 0 3 (fun r y => (-2*M ^ 2*r ^ 3 + 2*M ^ 2*r*y ^ 2*a ^ 2 + M*r ^ 4 - M*r ^ 2*y ^ 2*a ^ 2 + M*r ^ 2*a ^ 2 - M*y ^ 2*a ^ 4 : ℝ))
      (by fun_prop) (efPoly7' (2*M ^ 2*(z 2) ^ 2*a ^ 2 : ℝ) (-M*(z 2) ^ 2*a ^ 2 + M*a ^ 2 : ℝ) (-2*M ^ 2 : ℝ) (M : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1))
      (by convert hasDerivAt_efPoly7 (-M*(z 2) ^ 2*a ^ 4 : ℝ) (2*M ^ 2*(z 2) ^ 2*a ^ 2 : ℝ) (-M*(z 2) ^ 2*a ^ 2 + M*a ^ 2 : ℝ) (-2*M ^ 2 : ℝ) (M : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) using 1; ext r; unfold efPoly7; ring)).trans (by push_cast; ring)
  · exact (pderiv4_one_efRat hz 0 2 (fun r y => (-M*r ^ 2 + M*y ^ 2*a ^ 2 : ℝ))
      (by fun_prop) (efPoly7' (0 : ℝ) (-M : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1))
      (by convert hasDerivAt_efPoly7 (M*(z 2) ^ 2*a ^ 2 : ℝ) (0 : ℝ) (-M : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) using 1; ext r; unfold efPoly7; ring)).trans (by push_cast; ring)
  · exact pderiv4_const 1 0 z
  · exact (pderiv4_one_efRat hz 0 3 (fun r y => (2*M ^ 2*r ^ 3*y ^ 2*a - 2*M ^ 2*r ^ 3*a - 2*M ^ 2*r*y ^ 4*a ^ 3 + 2*M ^ 2*r*y ^ 2*a ^ 3 - M*r ^ 4*y ^ 2*a + M*r ^ 4*a + M*r ^ 2*y ^ 4*a ^ 3 - 2*M*r ^ 2*y ^ 2*a ^ 3 + M*r ^ 2*a ^ 3 + M*y ^ 4*a ^ 5 - M*y ^ 2*a ^ 5 : ℝ))
      (by fun_prop) (efPoly7' (-2*M ^ 2*(z 2) ^ 4*a ^ 3 + 2*M ^ 2*(z 2) ^ 2*a ^ 3 : ℝ) (M*(z 2) ^ 4*a ^ 3 - 2*M*(z 2) ^ 2*a ^ 3 + M*a ^ 3 : ℝ) (2*M ^ 2*(z 2) ^ 2*a - 2*M ^ 2*a : ℝ) (-M*(z 2) ^ 2*a + M*a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1))
      (by convert hasDerivAt_efPoly7 (M*(z 2) ^ 4*a ^ 5 - M*(z 2) ^ 2*a ^ 5 : ℝ) (-2*M ^ 2*(z 2) ^ 4*a ^ 3 + 2*M ^ 2*(z 2) ^ 2*a ^ 3 : ℝ) (M*(z 2) ^ 4*a ^ 3 - 2*M*(z 2) ^ 2*a ^ 3 + M*a ^ 3 : ℝ) (2*M ^ 2*(z 2) ^ 2*a - 2*M ^ 2*a : ℝ) (-M*(z 2) ^ 2*a + M*a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) using 1; ext r; unfold efPoly7; ring)).trans (by push_cast; ring)
  · exact (pderiv4_one_efRat hz 0 2 (fun r y => (-M*r ^ 2 + M*y ^ 2*a ^ 2 : ℝ))
      (by fun_prop) (efPoly7' (0 : ℝ) (-M : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1))
      (by convert hasDerivAt_efPoly7 (M*(z 2) ^ 2*a ^ 2 : ℝ) (0 : ℝ) (-M : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) using 1; ext r; unfold efPoly7; ring)).trans (by push_cast; ring)
  · exact pderiv4_const 1 0 z
  · exact (pderiv4_one_efRat hz 0 1 (fun r y => (y*a ^ 2 : ℝ))
      (by fun_prop) (efPoly7' (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1))
      (by convert hasDerivAt_efPoly7 ((z 2)*a ^ 2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) using 1; ext r; unfold efPoly7; ring)).trans (by push_cast; ring)
  · exact (pderiv4_one_efRat hz 0 2 (fun r y => (M*r ^ 2*y ^ 2*a - M*r ^ 2*a - M*y ^ 4*a ^ 3 + M*y ^ 2*a ^ 3 + r ^ 3*y ^ 2*a - r ^ 3*a + r*y ^ 4*a ^ 3 - r*y ^ 2*a ^ 3 : ℝ))
      (by fun_prop) (efPoly7' ((z 2) ^ 4*a ^ 3 - (z 2) ^ 2*a ^ 3 : ℝ) (M*(z 2) ^ 2*a - M*a : ℝ) ((z 2) ^ 2*a - a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1))
      (by convert hasDerivAt_efPoly7 (-M*(z 2) ^ 4*a ^ 3 + M*(z 2) ^ 2*a ^ 3 : ℝ) ((z 2) ^ 4*a ^ 3 - (z 2) ^ 2*a ^ 3 : ℝ) (M*(z 2) ^ 2*a - M*a : ℝ) ((z 2) ^ 2*a - a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) using 1; ext r; unfold efPoly7; ring)).trans (by push_cast; ring)
  · exact pderiv4_const 1 0 z
  · exact (pderiv4_one_efRat hz 0 1 (fun r y => (y*a ^ 2 : ℝ))
      (by fun_prop) (efPoly7' (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1))
      (by convert hasDerivAt_efPoly7 ((z 2)*a ^ 2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) using 1; ext r; unfold efPoly7; ring)).trans (by push_cast; ring)
  · exact (pderiv4_one_efRat hz 1 1 (fun r y => (2*M*r ^ 2 - r ^ 3 - r*a ^ 2 : ℝ))
      (by fun_prop) (efPoly7' (-a ^ 2 : ℝ) (2*M : ℝ) (-1 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1))
      (by convert hasDerivAt_efPoly7 (0 : ℝ) (-a ^ 2 : ℝ) (2*M : ℝ) (-1 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) using 1; ext r; unfold efPoly7; ring)).trans (by push_cast; ring)
  · exact pderiv4_const 1 0 z
  · exact (pderiv4_one_efRat hz 0 3 (fun r y => (2*M ^ 2*r ^ 3*y ^ 2*a - 2*M ^ 2*r ^ 3*a - 2*M ^ 2*r*y ^ 4*a ^ 3 + 2*M ^ 2*r*y ^ 2*a ^ 3 - M*r ^ 4*y ^ 2*a + M*r ^ 4*a + M*r ^ 2*y ^ 4*a ^ 3 - 2*M*r ^ 2*y ^ 2*a ^ 3 + M*r ^ 2*a ^ 3 + M*y ^ 4*a ^ 5 - M*y ^ 2*a ^ 5 : ℝ))
      (by fun_prop) (efPoly7' (-2*M ^ 2*(z 2) ^ 4*a ^ 3 + 2*M ^ 2*(z 2) ^ 2*a ^ 3 : ℝ) (M*(z 2) ^ 4*a ^ 3 - 2*M*(z 2) ^ 2*a ^ 3 + M*a ^ 3 : ℝ) (2*M ^ 2*(z 2) ^ 2*a - 2*M ^ 2*a : ℝ) (-M*(z 2) ^ 2*a + M*a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1))
      (by convert hasDerivAt_efPoly7 (M*(z 2) ^ 4*a ^ 5 - M*(z 2) ^ 2*a ^ 5 : ℝ) (-2*M ^ 2*(z 2) ^ 4*a ^ 3 + 2*M ^ 2*(z 2) ^ 2*a ^ 3 : ℝ) (M*(z 2) ^ 4*a ^ 3 - 2*M*(z 2) ^ 2*a ^ 3 + M*a ^ 3 : ℝ) (2*M ^ 2*(z 2) ^ 2*a - 2*M ^ 2*a : ℝ) (-M*(z 2) ^ 2*a + M*a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) using 1; ext r; unfold efPoly7; ring)).trans (by push_cast; ring)
  · exact (pderiv4_one_efRat hz 0 2 (fun r y => (M*r ^ 2*y ^ 2*a - M*r ^ 2*a - M*y ^ 4*a ^ 3 + M*y ^ 2*a ^ 3 + r ^ 3*y ^ 2*a - r ^ 3*a + r*y ^ 4*a ^ 3 - r*y ^ 2*a ^ 3 : ℝ))
      (by fun_prop) (efPoly7' ((z 2) ^ 4*a ^ 3 - (z 2) ^ 2*a ^ 3 : ℝ) (M*(z 2) ^ 2*a - M*a : ℝ) ((z 2) ^ 2*a - a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1))
      (by convert hasDerivAt_efPoly7 (-M*(z 2) ^ 4*a ^ 3 + M*(z 2) ^ 2*a ^ 3 : ℝ) ((z 2) ^ 4*a ^ 3 - (z 2) ^ 2*a ^ 3 : ℝ) (M*(z 2) ^ 2*a - M*a : ℝ) ((z 2) ^ 2*a - a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) using 1; ext r; unfold efPoly7; ring)).trans (by push_cast; ring)
  · exact pderiv4_const 1 0 z
  · exact (pderiv4_one_efRat hz 0 3 (fun r y => (-2*M ^ 2*r ^ 3*y ^ 4*a ^ 2 + 4*M ^ 2*r ^ 3*y ^ 2*a ^ 2 - 2*M ^ 2*r ^ 3*a ^ 2 + 2*M ^ 2*r*y ^ 6*a ^ 4 - 4*M ^ 2*r*y ^ 4*a ^ 4 + 2*M ^ 2*r*y ^ 2*a ^ 4 - 2*M*r ^ 6*y ^ 2 + 2*M*r ^ 6 - 3*M*r ^ 4*y ^ 4*a ^ 2 + 2*M*r ^ 4*y ^ 2*a ^ 2 + M*r ^ 4*a ^ 2 - 3*M*r ^ 2*y ^ 6*a ^ 4 + 5*M*r ^ 2*y ^ 4*a ^ 4 - 3*M*r ^ 2*y ^ 2*a ^ 4 + M*r ^ 2*a ^ 4 - M*y ^ 6*a ^ 6 + 2*M*y ^ 4*a ^ 6 - M*y ^ 2*a ^ 6 + r ^ 7*y ^ 2 - r ^ 7 + 2*r ^ 5*y ^ 4*a ^ 2 - r ^ 5*y ^ 2*a ^ 2 - r ^ 5*a ^ 2 + r ^ 3*y ^ 6*a ^ 4 + r ^ 3*y ^ 4*a ^ 4 - 2*r ^ 3*y ^ 2*a ^ 4 + r*y ^ 6*a ^ 6 - r*y ^ 4*a ^ 6 : ℝ))
      (by fun_prop) (efPoly7' (2*M ^ 2*(z 2) ^ 6*a ^ 4 - 4*M ^ 2*(z 2) ^ 4*a ^ 4 + 2*M ^ 2*(z 2) ^ 2*a ^ 4 + (z 2) ^ 6*a ^ 6 - (z 2) ^ 4*a ^ 6 : ℝ) (-3*M*(z 2) ^ 6*a ^ 4 + 5*M*(z 2) ^ 4*a ^ 4 - 3*M*(z 2) ^ 2*a ^ 4 + M*a ^ 4 : ℝ) (-2*M ^ 2*(z 2) ^ 4*a ^ 2 + 4*M ^ 2*(z 2) ^ 2*a ^ 2 - 2*M ^ 2*a ^ 2 + (z 2) ^ 6*a ^ 4 + (z 2) ^ 4*a ^ 4 - 2*(z 2) ^ 2*a ^ 4 : ℝ) (-3*M*(z 2) ^ 4*a ^ 2 + 2*M*(z 2) ^ 2*a ^ 2 + M*a ^ 2 : ℝ) (2*(z 2) ^ 4*a ^ 2 - (z 2) ^ 2*a ^ 2 - a ^ 2 : ℝ) (-2*M*(z 2) ^ 2 + 2*M : ℝ) ((z 2) ^ 2 - 1 : ℝ) (z 1))
      (by convert hasDerivAt_efPoly7 (-M*(z 2) ^ 6*a ^ 6 + 2*M*(z 2) ^ 4*a ^ 6 - M*(z 2) ^ 2*a ^ 6 : ℝ) (2*M ^ 2*(z 2) ^ 6*a ^ 4 - 4*M ^ 2*(z 2) ^ 4*a ^ 4 + 2*M ^ 2*(z 2) ^ 2*a ^ 4 + (z 2) ^ 6*a ^ 6 - (z 2) ^ 4*a ^ 6 : ℝ) (-3*M*(z 2) ^ 6*a ^ 4 + 5*M*(z 2) ^ 4*a ^ 4 - 3*M*(z 2) ^ 2*a ^ 4 + M*a ^ 4 : ℝ) (-2*M ^ 2*(z 2) ^ 4*a ^ 2 + 4*M ^ 2*(z 2) ^ 2*a ^ 2 - 2*M ^ 2*a ^ 2 + (z 2) ^ 6*a ^ 4 + (z 2) ^ 4*a ^ 4 - 2*(z 2) ^ 2*a ^ 4 : ℝ) (-3*M*(z 2) ^ 4*a ^ 2 + 2*M*(z 2) ^ 2*a ^ 2 + M*a ^ 2 : ℝ) (2*(z 2) ^ 4*a ^ 2 - (z 2) ^ 2*a ^ 2 - a ^ 2 : ℝ) (-2*M*(z 2) ^ 2 + 2*M : ℝ) ((z 2) ^ 2 - 1 : ℝ) (z 1) using 1; ext r; unfold efPoly7; ring)).trans (by push_cast; ring)

private lemma pderiv4_two_efChristoffel4 (M a : ℝ) {z : Vec4} (hz : z ∈ ingoingEFDomain4)
    (p q : Fin 4) :
    pderiv4 2 (fun w => efChristoffel4 M a (w 1) (w 2) 2 p q) z =
      efChris2D2 M a z p q := by
  fin_cases p <;> fin_cases q <;>
    (dsimp only [efChristoffel4, efChristoffel4_2, efChristoffel4_20, efChristoffel4_21, efChristoffel4_22, efChristoffel4_23,
      efChris2D2, efChris2D2_0, efChris2D2_1, efChris2D2_2, efChris2D2_3];
     simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, tab4_zero, tab4_one, tab4_two, tab4_three])
  · exact (pderiv4_two_efRat hz 0 3 (fun r y => (-2*M*r*y ^ 3*a ^ 2 + 2*M*r*y*a ^ 2 : ℝ))
      (by fun_prop) (efPoly7' (2*M*(z 1)*a ^ 2 : ℝ) (0 : ℝ) (-2*M*(z 1)*a ^ 2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2))
      (by convert hasDerivAt_efPoly7 (0 : ℝ) (2*M*(z 1)*a ^ 2 : ℝ) (0 : ℝ) (-2*M*(z 1)*a ^ 2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2) using 1; ext y; unfold efPoly7; ring)).trans (by push_cast; ring)
  · exact pderiv4_const 2 0 z
  · exact pderiv4_const 2 0 z
  · exact (pderiv4_two_efRat hz 0 3 (fun r y => (-2*M*r ^ 3*y ^ 3*a + 2*M*r ^ 3*y*a - 2*M*r*y ^ 3*a ^ 3 + 2*M*r*y*a ^ 3 : ℝ))
      (by fun_prop) (efPoly7' (2*M*(z 1) ^ 3*a + 2*M*(z 1)*a ^ 3 : ℝ) (0 : ℝ) (-2*M*(z 1) ^ 3*a - 2*M*(z 1)*a ^ 3 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2))
      (by convert hasDerivAt_efPoly7 (0 : ℝ) (2*M*(z 1) ^ 3*a + 2*M*(z 1)*a ^ 3 : ℝ) (0 : ℝ) (-2*M*(z 1) ^ 3*a - 2*M*(z 1)*a ^ 3 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2) using 1; ext y; unfold efPoly7; ring)).trans (by push_cast; ring)
  · exact pderiv4_const 2 0 z
  · exact pderiv4_const 2 0 z
  · exact (pderiv4_two_efRat hz 0 1 (fun r y => (r : ℝ))
      (by fun_prop) (efPoly7' (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2))
      (by convert hasDerivAt_efPoly7 ((z 1) : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2) using 1; ext y; unfold efPoly7; ring)).trans (by push_cast; ring)
  · exact (pderiv4_two_efRat hz 0 1 (fun r y => (-y ^ 3*a + y*a : ℝ))
      (by fun_prop) (efPoly7' (a : ℝ) (0 : ℝ) (-a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2))
      (by convert hasDerivAt_efPoly7 (0 : ℝ) (a : ℝ) (0 : ℝ) (-a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2) using 1; ext y; unfold efPoly7; ring)).trans (by push_cast; ring)
  · exact pderiv4_const 2 0 z
  · exact (pderiv4_two_efRat hz 0 1 (fun r y => (r : ℝ))
      (by fun_prop) (efPoly7' (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2))
      (by convert hasDerivAt_efPoly7 ((z 1) : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2) using 1; ext y; unfold efPoly7; ring)).trans (by push_cast; ring)
  · exact (pderiv4_two_efRat hz 1 1 (fun r y => (r ^ 2*y + y*a ^ 2 : ℝ))
      (by fun_prop) (efPoly7' ((z 1) ^ 2 + a ^ 2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2))
      (by convert hasDerivAt_efPoly7 (0 : ℝ) ((z 1) ^ 2 + a ^ 2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2) using 1; ext y; unfold efPoly7; ring)).trans (by push_cast; ring)
  · exact pderiv4_const 2 0 z
  · exact (pderiv4_two_efRat hz 0 3 (fun r y => (-2*M*r ^ 3*y ^ 3*a + 2*M*r ^ 3*y*a - 2*M*r*y ^ 3*a ^ 3 + 2*M*r*y*a ^ 3 : ℝ))
      (by fun_prop) (efPoly7' (2*M*(z 1) ^ 3*a + 2*M*(z 1)*a ^ 3 : ℝ) (0 : ℝ) (-2*M*(z 1) ^ 3*a - 2*M*(z 1)*a ^ 3 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2))
      (by convert hasDerivAt_efPoly7 (0 : ℝ) (2*M*(z 1) ^ 3*a + 2*M*(z 1)*a ^ 3 : ℝ) (0 : ℝ) (-2*M*(z 1) ^ 3*a - 2*M*(z 1)*a ^ 3 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2) using 1; ext y; unfold efPoly7; ring)).trans (by push_cast; ring)
  · exact (pderiv4_two_efRat hz 0 1 (fun r y => (-y ^ 3*a + y*a : ℝ))
      (by fun_prop) (efPoly7' (a : ℝ) (0 : ℝ) (-a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2))
      (by convert hasDerivAt_efPoly7 (0 : ℝ) (a : ℝ) (0 : ℝ) (-a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2) using 1; ext y; unfold efPoly7; ring)).trans (by push_cast; ring)
  · exact pderiv4_const 2 0 z
  · exact (pderiv4_two_efRat hz 0 3 (fun r y => (4*M*r ^ 3*y ^ 5*a ^ 2 - 8*M*r ^ 3*y ^ 3*a ^ 2 + 4*M*r ^ 3*y*a ^ 2 + 2*M*r*y ^ 7*a ^ 4 - 2*M*r*y ^ 5*a ^ 4 - 2*M*r*y ^ 3*a ^ 4 + 2*M*r*y*a ^ 4 - r ^ 6*y ^ 3 + r ^ 6*y - 2*r ^ 4*y ^ 5*a ^ 2 + r ^ 4*y ^ 3*a ^ 2 + r ^ 4*y*a ^ 2 - r ^ 2*y ^ 7*a ^ 4 - r ^ 2*y ^ 5*a ^ 4 + 2*r ^ 2*y ^ 3*a ^ 4 - y ^ 7*a ^ 6 + y ^ 5*a ^ 6 : ℝ))
      (by fun_prop) (efPoly7' (4*M*(z 1) ^ 3*a ^ 2 + 2*M*(z 1)*a ^ 4 + (z 1) ^ 6 + (z 1) ^ 4*a ^ 2 : ℝ) (0 : ℝ) (-8*M*(z 1) ^ 3*a ^ 2 - 2*M*(z 1)*a ^ 4 - (z 1) ^ 6 + (z 1) ^ 4*a ^ 2 + 2*(z 1) ^ 2*a ^ 4 : ℝ) (0 : ℝ) (4*M*(z 1) ^ 3*a ^ 2 - 2*M*(z 1)*a ^ 4 - 2*(z 1) ^ 4*a ^ 2 - (z 1) ^ 2*a ^ 4 + a ^ 6 : ℝ) (0 : ℝ) (2*M*(z 1)*a ^ 4 - (z 1) ^ 2*a ^ 4 - a ^ 6 : ℝ) (z 2))
      (by convert hasDerivAt_efPoly7 (0 : ℝ) (4*M*(z 1) ^ 3*a ^ 2 + 2*M*(z 1)*a ^ 4 + (z 1) ^ 6 + (z 1) ^ 4*a ^ 2 : ℝ) (0 : ℝ) (-8*M*(z 1) ^ 3*a ^ 2 - 2*M*(z 1)*a ^ 4 - (z 1) ^ 6 + (z 1) ^ 4*a ^ 2 + 2*(z 1) ^ 2*a ^ 4 : ℝ) (0 : ℝ) (4*M*(z 1) ^ 3*a ^ 2 - 2*M*(z 1)*a ^ 4 - 2*(z 1) ^ 4*a ^ 2 - (z 1) ^ 2*a ^ 4 + a ^ 6 : ℝ) (0 : ℝ) (2*M*(z 1)*a ^ 4 - (z 1) ^ 2*a ^ 4 - a ^ 6 : ℝ) (z 2) using 1; ext y; unfold efPoly7; ring)).trans (by push_cast; ring)

lemma ricci4_ingoingEFKerrMetric4_eq_zero (M a : ℝ) {z : Vec4} (hz : z ∈ ingoingEFDomain4)
    (μ ν : Fin 4) :
    ricci4 (ingoingEFKerrMetric4 M a) z μ ν = 0 := by
  have hom_ne : 1 - (z 2) ^ 2 ≠ 0 := ne_of_gt (one_sub_sq_pos_of_ingoingEF hz)
  have hsig_ne : (z 1) ^ 2 + a ^ 2 * (z 2) ^ 2 ≠ 0 := ne_of_gt (sigma_pos_of_ingoingEF a hz)
  have hev : ∀ s p q : Fin 4,
      (fun w => christoffel4 (ingoingEFKerrMetric4 M a) w s p q) =ᶠ[nhds z]
      (fun w => efChristoffel4 M a (w 1) (w 2) s p q) := by
    intro s p q
    filter_upwards [isOpen_ingoingEFDomain4.mem_nhds hz] with w hw
    exact christoffel4_ingoingEFKerrMetric4 M a hw s p q
  have hdiv_diff : ∀ (b c : ℕ) (f : Vec4 → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) f →
      DifferentiableAt ℝ (fun w => f w / efDen a b c (w 1) (w 2)) z := by
    intro b c f hf
    have hden : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : Vec4 => efDen a b c (w 1) (w 2)) z := by
      unfold efDen
      have hc1 := contDiffAt_coord4 (n := (⊤ : ℕ∞)) 1 z
      have hc2 := contDiffAt_coord4 (n := (⊤ : ℕ∞)) 2 z
      exact ((contDiffAt_const.sub (hc2.pow 2)).pow b).mul
        (((hc1.pow 2).add (contDiffAt_const.mul (hc2.pow 2))).pow c)
    exact ((hf.contDiffAt.div hden (efDen_ne_zero a b c hz)).of_le (by simp)).differentiableAt one_ne_zero
  have hc_diff : ∀ s p q : Fin 4,
      DifferentiableAt ℝ (fun w => efChristoffel4 M a (w 1) (w 2) s p q) z := by
    intro s p q
    fin_cases s <;> fin_cases p <;> fin_cases q <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, efChristoffel4, efChristoffel4_0, efChristoffel4_1, efChristoffel4_2, efChristoffel4_3, efChristoffel4_00, efChristoffel4_01, efChristoffel4_02, efChristoffel4_03, efChristoffel4_10, efChristoffel4_11, efChristoffel4_12, efChristoffel4_13, efChristoffel4_20, efChristoffel4_21, efChristoffel4_22, efChristoffel4_23, efChristoffel4_30, efChristoffel4_31, efChristoffel4_32, efChristoffel4_33,
        tab4_zero, tab4_one, tab4_two, tab4_three] <;>
      first
      | exact differentiableAt_const (0 : ℝ)
      | exact hdiv_diff _ _ _ (by fun_prop)
  have hdc0 : ∀ p q : Fin 4,
      pderiv4 0 (fun w => efChristoffel4 M a (w 1) (w 2) 0 p q) z = 0 :=
    fun p q => pderiv4_zero_ry (F := fun r y => efChristoffel4 M a r y 0 p q) (hc_diff 0 p q)
  have hdc3 : ∀ p q : Fin 4,
      pderiv4 3 (fun w => efChristoffel4 M a (w 1) (w 2) 3 p q) z = 0 :=
    fun p q => pderiv4_three_ry (F := fun r y => efChristoffel4 M a r y 3 p q) (hc_diff 3 p q)
  have htr_ev : ∀ m : Fin 4,
      (fun w => ∑ σ : Fin 4, efChristoffel4 M a (w 1) (w 2) σ σ m) =ᶠ[nhds z]
      (fun w => tab4 0 ((2 * w 1 : ℝ) / efDen a 0 1 (w 1) (w 2)) ((2 * a ^ 2 * w 2 : ℝ) / efDen a 0 1 (w 1) (w 2)) 0 m) := by
    intro m
    filter_upwards [isOpen_ingoingEFDomain4.mem_nhds hz] with w hw
    exact efChristoffel4_trace_eq M a (w 1) (w 2)
      (ne_of_gt (one_sub_sq_pos_of_ingoingEF hw))
      (ne_of_gt (sigma_pos_of_ingoingEF a hw)) m
  have hd_sum : ∀ m r_idx : Fin 4,
      (∑ σ : Fin 4, pderiv4 r_idx (fun w => efChristoffel4 M a (w 1) (w 2) σ σ m) z) =
      pderiv4 r_idx (fun w => tab4 0 ((2 * w 1 : ℝ) / efDen a 0 1 (w 1) (w 2)) ((2 * a ^ 2 * w 2 : ℝ) / efDen a 0 1 (w 1) (w 2)) 0 m) z := by
    intro m r_idx
    rw [← pderiv4_sum univ (fun σ _ => hc_diff σ σ m) r_idx]
    exact pderiv4_eq_of_eventuallyEq (htr_ev m) r_idx
  -- Rewrite ricci4 directly in terms of ∂_1 Γ^1_{νμ} + ∂_2 Γ^2_{νμ} - ∂_ν (Trace_μ) + Γ*Γ:
  unfold ricci4 riemann4
  have h1 :
      (∑ σ : Fin 4,
        (pderiv4 σ (fun y => christoffel4 (ingoingEFKerrMetric4 M a) y σ ν μ) z -
         pderiv4 ν (fun y => christoffel4 (ingoingEFKerrMetric4 M a) y σ σ μ) z +
         ∑ τ : Fin 4,
           (christoffel4 (ingoingEFKerrMetric4 M a) z σ σ τ *
              christoffel4 (ingoingEFKerrMetric4 M a) z τ ν μ -
            christoffel4 (ingoingEFKerrMetric4 M a) z σ ν τ *
              christoffel4 (ingoingEFKerrMetric4 M a) z τ σ μ))) =
      pderiv4 1 (fun w => efChristoffel4 M a (w 1) (w 2) 1 ν μ) z +
      pderiv4 2 (fun w => efChristoffel4 M a (w 1) (w 2) 2 ν μ) z -
      pderiv4 ν (fun w => tab4 0 ((2 * w 1 : ℝ) / efDen a 0 1 (w 1) (w 2)) ((2 * a ^ 2 * w 2 : ℝ) / efDen a 0 1 (w 1) (w 2)) 0 μ) z +
      ∑ σ : Fin 4, ∑ τ : Fin 4,
        (efChristoffel4 M a (z 1) (z 2) σ σ τ * efChristoffel4 M a (z 1) (z 2) τ ν μ -
         efChristoffel4 M a (z 1) (z 2) σ ν τ * efChristoffel4 M a (z 1) (z 2) τ σ μ) := by
    have hrew : ∀ σ : Fin 4,
        pderiv4 σ (fun y => christoffel4 (ingoingEFKerrMetric4 M a) y σ ν μ) z =
        pderiv4 σ (fun w => efChristoffel4 M a (w 1) (w 2) σ ν μ) z ∧
        pderiv4 ν (fun y => christoffel4 (ingoingEFKerrMetric4 M a) y σ σ μ) z =
        pderiv4 ν (fun w => efChristoffel4 M a (w 1) (w 2) σ σ μ) z :=
      fun σ => ⟨pderiv4_eq_of_eventuallyEq (hev σ ν μ) σ,
                pderiv4_eq_of_eventuallyEq (hev σ σ μ) ν⟩
    simp_rw [christoffel4_ingoingEFKerrMetric4 M a hz]
    calc
      (∑ σ : Fin 4,
        (pderiv4 σ (fun y => christoffel4 (ingoingEFKerrMetric4 M a) y σ ν μ) z -
         pderiv4 ν (fun y => christoffel4 (ingoingEFKerrMetric4 M a) y σ σ μ) z +
         ∑ τ : Fin 4,
           (efChristoffel4 M a (z 1) (z 2) σ σ τ * efChristoffel4 M a (z 1) (z 2) τ ν μ -
            efChristoffel4 M a (z 1) (z 2) σ ν τ * efChristoffel4 M a (z 1) (z 2) τ σ μ)))
        = (∑ σ : Fin 4, pderiv4 σ (fun w => efChristoffel4 M a (w 1) (w 2) σ ν μ) z) -
          (∑ σ : Fin 4, pderiv4 ν (fun w => efChristoffel4 M a (w 1) (w 2) σ σ μ) z) +
          ∑ σ : Fin 4, ∑ τ : Fin 4,
            (efChristoffel4 M a (z 1) (z 2) σ σ τ * efChristoffel4 M a (z 1) (z 2) τ ν μ -
             efChristoffel4 M a (z 1) (z 2) σ ν τ * efChristoffel4 M a (z 1) (z 2) τ σ μ) := by
          simp_rw [(hrew _).1, (hrew _).2]
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = _ := by
          rw [hd_sum μ ν]
          simp only [Fin.sum_univ_four, hdc0, hdc3, zero_add, add_zero]
  rw [h1, pderiv4_one_efChristoffel4 M a hz ν μ, pderiv4_two_efChristoffel4 M a hz ν μ]
  have hd_tr1_0 : pderiv4 0 (fun w => (2 * w 1 : ℝ) / efDen a 0 1 (w 1) (w 2)) z = 0 :=
    pderiv4_zero_ry (F := fun r y => (2 * r : ℝ) / efDen a 0 1 r y)
      (differentiableAt_efRat hz 0 1 (fun r _ => 2 * r) (by fun_prop))
  have hd_tr1_3 : pderiv4 3 (fun w => (2 * w 1 : ℝ) / efDen a 0 1 (w 1) (w 2)) z = 0 :=
    pderiv4_three_ry (F := fun r y => (2 * r : ℝ) / efDen a 0 1 r y)
      (differentiableAt_efRat hz 0 1 (fun r _ => 2 * r) (by fun_prop))
  have hd_tr1_1 : pderiv4 1 (fun w => (2 * w 1 : ℝ) / efDen a 0 1 (w 1) (w 2)) z =
      (2 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - (2 * z 1) * (2 * (1 : ℝ) * z 1)) /
        efDen a 0 2 (z 1) (z 2) :=
    (pderiv4_one_efRat hz 0 1 (fun r _ => 2 * r) (by fun_prop) 2
      (by
        convert (hasDerivAt_id (z 1)).const_mul (2 : ℝ) using 1
        · ext r; dsimp only [id_eq]
        · ring)).trans (by push_cast; ring)
  have hd_tr1_2 : pderiv4 2 (fun w => (2 * w 1 : ℝ) / efDen a 0 1 (w 1) (w 2)) z =
      (0 * (1 - (z 2) ^ 2) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) -
        (2 * z 1) * (-2 * (0 : ℝ) * z 2 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) +
          (1 - (z 2) ^ 2) * (2 * (1 : ℝ) * a ^ 2 * z 2))) /
        efDen a 1 2 (z 1) (z 2) :=
    (pderiv4_two_efRat hz 0 1 (fun r _ => 2 * r) (by fun_prop) 0 (hasDerivAt_const (z 2) _)).trans (by push_cast; ring)
  have hd_tr2_0 : pderiv4 0 (fun w => (2 * a ^ 2 * w 2 : ℝ) / efDen a 0 1 (w 1) (w 2)) z = 0 :=
    pderiv4_zero_ry (F := fun r y => (2 * a ^ 2 * y : ℝ) / efDen a 0 1 r y)
      (differentiableAt_efRat hz 0 1 (fun _ y => 2 * a ^ 2 * y) (by fun_prop))
  have hd_tr2_3 : pderiv4 3 (fun w => (2 * a ^ 2 * w 2 : ℝ) / efDen a 0 1 (w 1) (w 2)) z = 0 :=
    pderiv4_three_ry (F := fun r y => (2 * a ^ 2 * y : ℝ) / efDen a 0 1 r y)
      (differentiableAt_efRat hz 0 1 (fun _ y => 2 * a ^ 2 * y) (by fun_prop))
  have hd_tr2_1 : pderiv4 1 (fun w => (2 * a ^ 2 * w 2 : ℝ) / efDen a 0 1 (w 1) (w 2)) z =
      (0 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) -
        (2 * a ^ 2 * z 2) * (2 * (1 : ℝ) * z 1)) / efDen a 0 2 (z 1) (z 2) :=
    (pderiv4_one_efRat hz 0 1 (fun _ y => 2 * a ^ 2 * y) (by fun_prop) 0 (hasDerivAt_const (z 1) _)).trans (by push_cast; ring)
  have hd_tr2_2 : pderiv4 2 (fun w => (2 * a ^ 2 * w 2 : ℝ) / efDen a 0 1 (w 1) (w 2)) z =
      ((2 * a ^ 2) * (1 - (z 2) ^ 2) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) -
        (2 * a ^ 2 * z 2) * (-2 * (0 : ℝ) * z 2 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) +
          (1 - (z 2) ^ 2) * (2 * (1 : ℝ) * a ^ 2 * z 2))) /
        efDen a 1 2 (z 1) (z 2) :=
    (pderiv4_two_efRat hz 0 1 (fun _ y => 2 * a ^ 2 * y) (by fun_prop) (2 * a ^ 2)
      (by
        convert (hasDerivAt_id (z 2)).const_mul (2 * a ^ 2) using 1
        · ext y; dsimp only [id_eq]
        · ring)).trans (by push_cast; ring)
  have hd_tr : ∀ ν_idx μ_idx : Fin 4,
      pderiv4 ν_idx (fun w => tab4 0 ((2 * w 1 : ℝ) / efDen a 0 1 (w 1) (w 2)) ((2 * a ^ 2 * w 2 : ℝ) / efDen a 0 1 (w 1) (w 2)) 0 μ_idx) z =
      efTraceDeriv a z ν_idx μ_idx := by
    intro ν_idx μ_idx
    fin_cases μ_idx <;> fin_cases ν_idx <;>
      simp only [efTraceDeriv, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        tab4_zero, tab4_one, tab4_two, tab4_three,
        pderiv4_const, hd_tr1_0, hd_tr1_1, hd_tr1_2, hd_tr1_3,
        hd_tr2_0, hd_tr2_1, hd_tr2_2, hd_tr2_3]
  rw [hd_tr ν μ]
  fin_cases μ
  · exact ricci4_ef_alg_0 M a hom_ne hsig_ne ν
  · exact ricci4_ef_alg_1 M a hom_ne hsig_ne ν
  · exact ricci4_ef_alg_2 M a hom_ne hsig_ne ν
  · exact ricci4_ef_alg_3 M a hom_ne hsig_ne ν

private lemma ricci4_congr_open {g₁ g₂ : Sym2Field4} {U : Set Vec4}
    (hU : IsOpen U) (heq : ∀ w ∈ U, g₁ w = g₂ w) {z : Vec4} (hz : z ∈ U) (i j : Fin 4) :
    ricci4 g₁ z i j = ricci4 g₂ z i j := by
  have hchris : ∀ w ∈ U, ∀ σ μ ν : Fin 4, christoffel4 g₁ w σ μ ν = christoffel4 g₂ w σ μ ν := by
    intro w hw σ μ ν
    unfold christoffel4
    rw [heq w hw]
    refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun ρ _ => ?_)
    have hev : ∀ a b : Fin 4, (fun y => g₁ y a b) =ᶠ[nhds w] (fun y => g₂ y a b) := by
      intro a b
      filter_upwards [hU.mem_nhds hw] with y hy
      exact congr_fun (congr_fun (heq y hy) a) b
    rw [pderiv4_eq_of_eventuallyEq (hev ν ρ) μ,
        pderiv4_eq_of_eventuallyEq (hev μ ρ) ν,
        pderiv4_eq_of_eventuallyEq (hev μ ν) ρ]
  unfold ricci4 riemann4
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hevc : ∀ a b c : Fin 4,
      (fun y => christoffel4 g₁ y a b c) =ᶠ[nhds z] (fun y => christoffel4 g₂ y a b c) := by
    intro a b c
    filter_upwards [hU.mem_nhds hz] with w hw
    exact hchris w hw a b c
  rw [pderiv4_eq_of_eventuallyEq (hevc σ j i) σ,
      pderiv4_eq_of_eventuallyEq (hevc σ σ i) j]
  simp_rw [hchris z hz]

/-- Exact 4D Einstein pure-vacuum equations `Ric(g_KS) = 0` across `kerrSchildRegDomain4 a`. -/
theorem ricci4_kerrSchildKerrMetric4_eq_zero (M a : ℝ) {x : Vec4}
    (hx : x ∈ kerrSchildRegDomain4 a) (μ ν : Fin 4) :
    ricci4 (kerrSchildKerrMetric4 M a) x μ ν = 0 := by
  have hcont : ContinuousOn (fun w => ricci4 (kerrSchildKerrMetric4 M a) w μ ν)
      (kerrSchildRegDomain4 a) :=
    (contDiffOn_ricci4 (isOpen_kerrSchildRegDomain4 a) (contDiffOn_kerrSchildKerrMetric4 M a)
      (fun _ hw => ne_of_eq_of_ne (det_kerrSchildKerrMetric4 hw) (by norm_num)) μ ν).continuousOn
  refine eq_zero_on_of_eq_zero_off_coord_zero4 1 (isOpen_kerrSchildRegDomain4 a) hcont ?_ x hx
  intro y hy hy1
  rcases efToKerrSchild4_surj_off_axis a hy
    (ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hy1) (sq_nonneg _))) with ⟨z, hz, rfl⟩
  refine ricci4_eq_zero_of_pullback_eq_zero
    isOpen_ingoingEFDomain4 (isOpen_kerrSchildRegDomain4 a) (mapsTo_efToKerrSchild4 a)
    ((contDiffOn_efToKerrSchild4 a).of_le (by simp))
    (fun p q => (contDiffOn_kerrSchildKerrMetric4 M a p q).of_le (by simp))
    (fun w _ => isSymm_kerrSchildKerrMetric4 M a w)
    hz
    (isUnit_iff_ne_zero.mpr (by
      rw [det_jacobianMat4_efToKerrSchild4 a hz]
      exact neg_ne_zero.mpr (ne_of_gt (sigma_pos_of_ingoingEF a hz))))
    (isUnit_iff_ne_zero.mpr (by
      rw [det_kerrSchildKerrMetric4 hy]
      norm_num))
    (fun i j => ?_) μ ν
  rw [ricci4_congr_open isOpen_ingoingEFDomain4
    (fun w hw => pullback_efToKerrSchild4_eq M a hw) hz i j]
  exact ricci4_ingoingEFKerrMetric4_eq_zero M a hz i j

/-- `kerrSchildKerrMetric4 M a` satisfies the smooth 4D pure-vacuum Einstein field equations
(`Ric(g) = 0`, `Λ = 0`) on `kerrSchildRegDomain4 a`. -/
theorem satisfiesEinsteinVacuum4_kerrSchildKerrMetric4 (M a : ℝ) :
    SatisfiesEinsteinVacuum4 (kerrSchildKerrMetric4 M a) (kerrSchildRegDomain4 a) :=
  { toIsSmoothLorentzianMetric4 := isSmoothLorentzianMetric4_kerrSchildKerrMetric4 M a
    ricci_zero := fun _ hx μ ν => ricci4_kerrSchildKerrMetric4_eq_zero M a hx μ ν }

/-- Restriction of `satisfiesEinsteinVacuum4_kerrSchildKerrMetric4` to any open subset
`U ⊆ kerrSchildRegDomain4 a`. -/
lemma satisfiesEinsteinVacuum4_kerrSchild_on_open (M a : ℝ) {U : Set Vec4}
    (hU : IsOpen U) (hsub : U ⊆ kerrSchildRegDomain4 a) :
    SatisfiesEinsteinVacuum4 (kerrSchildKerrMetric4 M a) U :=
  let hvac := satisfiesEinsteinVacuum4_kerrSchildKerrMetric4 M a
  { open_domain := hU
    smooth := fun μ ν => (hvac.smooth μ ν).mono hsub
    lorentzian := fun _ hx => hvac.lorentzian _ (hsub hx)
    ricci_zero := fun _ hx μ ν => hvac.ricci_zero _ (hsub hx) μ ν }

end TruthMines.DegenerateErgoregionKillingExtension
