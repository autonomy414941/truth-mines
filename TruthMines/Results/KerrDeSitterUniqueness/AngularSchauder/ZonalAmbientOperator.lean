/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder.ZonalLaplacian
public import TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder.ZonalLocalized
public import TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder.PolynomialSolves

/-! # Exact ambient elliptic operator on the product of round spheres -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set InnerProductSpace
open scoped ContDiff Laplacian NNReal

namespace TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder

open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

/-- Euclidean tangent coordinates perpendicular to the axial direction. -/
abbrev ZonalRadialSpace (i : ℕ) := EuclideanSpace ℝ (Fin (i+1))

abbrev AngularAmbient (i j : ℕ) := ZonalProduct (ZonalRadialSpace i) (ZonalRadialSpace j)

/-- Orthonormal basis with the genuine axial component and i+1 radial
coordinates, hence i+2 ambient dimensions. -/
def zonalBasis (i : ℕ) : OrthonormalBasis (Unit ⊕ Fin (i+1)) ℝ
    (ZonalSpace (ZonalRadialSpace i)) :=
  (FiniteDimensional.orthonormalBasisSingleton Unit ℝ (v := (1:ℝ)) (by simp) (by norm_num)).prod
    (EuclideanSpace.basisFun (Fin (i+1)) ℝ)

def angularLeftBasis (i j : ℕ) (s : Unit ⊕ Fin (i+1)) : AngularAmbient i j :=
  WithLp.toLp 2 (zonalBasis i s,0)

def angularRightBasis (i j : ℕ) (s : Unit ⊕ Fin (j+1)) : AngularAmbient i j :=
  WithLp.toLp 2 (0,zonalBasis j s)

def angularLapX {i j : ℕ} (f : AngularAmbient i j → ℝ) (z : AngularAmbient i j) : ℝ :=
  ∑ s, iteratedFDeriv ℝ 2 f z (fun _=>angularLeftBasis i j s)

def angularLapY {i j : ℕ} (f : AngularAmbient i j → ℝ) (z : AngularAmbient i j) : ℝ :=
  ∑ s, iteratedFDeriv ℝ 2 f z (fun _=>angularRightBasis i j s)

theorem angularLap_sum {i j : ℕ} (f : AngularAmbient i j → ℝ) (z : AngularAmbient i j) :
    Δ f z = angularLapX f z+angularLapY f z := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f ((zonalBasis i).prod (zonalBasis j))]
  simp only [angularLapX,angularLapY,Fintype.sum_sum_type,OrthonormalBasis.prod_apply,
    Sum.elim_inl,Sum.elim_inr,Function.comp_apply]
  congr 1 <;> congr 1 <;> apply Finset.sum_congr rfl <;> intro s hs <;>
    congr 1 <;> funext a <;> fin_cases a <;> rfl

theorem zonalLift_monomial {i j : ℕ} (a b : ℕ) (z : AngularAmbient i j) :
    zonalLift (cosineMonomial a b) z = zonalCos z.fst^a*zonalCos z.snd^b := by
  simp [cosineMonomial,zonalLift,zonalCos_arccos]

theorem IsCosinePolynomial.zonal_smooth {i j : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : IsCosinePolynomial f) {z : AngularAmbient i j} (hx : z.fst ≠ 0) (hy : z.snd ≠ 0) :
    ContDiffAt ℝ ∞ (zonalLift f) z := by
  apply hf.induction
  · intro a b
    rw [show zonalLift (cosineMonomial a b) = fun z : AngularAmbient i j=>zonalCos z.fst^a*zonalCos z.snd^b from
      funext (zonalLift_monomial a b)]
    exact ((zonalCos_smooth hx).comp z (WithLp.fstL 2 ℝ (ZonalSpace (ZonalRadialSpace i)) (ZonalSpace (ZonalRadialSpace j))).contDiff.contDiffAt).pow a |>.mul
      (((zonalCos_smooth hy).comp z (WithLp.sndL 2 ℝ (ZonalSpace (ZonalRadialSpace i)) (ZonalSpace (ZonalRadialSpace j))).contDiff.contDiffAt).pow b)
  · exact contDiffAt_const
  · intro f g hf hg
    exact hf.add hg
  · intro c f hf
    exact hf.const_smul c

private theorem leftLine_fst {i j : ℕ} (z : AngularAmbient i j) (s : Unit ⊕ Fin (i+1)) (t : ℝ) :
    (ambientLine z (angularLeftBasis i j s) t).fst = ambientLine z.fst (zonalBasis i s) t := by
  rfl

private theorem leftLine_snd {i j : ℕ} (z : AngularAmbient i j) (s : Unit ⊕ Fin (i+1)) (t : ℝ) :
    (ambientLine z (angularLeftBasis i j s) t).snd = z.snd := by
  change z.snd+t • (0 : ZonalSpace (ZonalRadialSpace j))=z.snd
  simp

private theorem rightLine_fst {i j : ℕ} (z : AngularAmbient i j) (s : Unit ⊕ Fin (j+1)) (t : ℝ) :
    (ambientLine z (angularRightBasis i j s) t).fst = z.fst := by
  change z.fst+t • (0 : ZonalSpace (ZonalRadialSpace i))=z.fst
  simp

private theorem rightLine_snd {i j : ℕ} (z : AngularAmbient i j) (s : Unit ⊕ Fin (j+1)) (t : ℝ) :
    (ambientLine z (angularRightBasis i j s) t).snd = ambientLine z.snd (zonalBasis j s) t := by
  rfl

theorem angularLapX_monomial {i j : ℕ} (a b : ℕ) {z : AngularAmbient i j}
    (hx : z.fst ≠ 0) (hy : z.snd ≠ 0) :
    ‖z.fst‖^2*angularLapX (zonalLift (cosineMonomial a b)) z =
      ((a:ℝ)*((a:ℝ)-1)*zonalCos z.fst^(a-2) -
        (a:ℝ)*((a:ℝ)+i)*zonalCos z.fst^a)*zonalCos z.snd^b := by
  have h : ContDiffAt ℝ 2 (zonalLift (cosineMonomial a b)) z :=
    ((cosineMonomial_mem a b).zonal_smooth hx hy).of_le (by simp)
  have hq : ContDiffAt ℝ 2 (fun x : ZonalSpace (ZonalRadialSpace i) => zonalCos x^a) z.fst :=
    ((zonalCos_smooth hx).pow a).of_le (by simp)
  unfold angularLapX
  simp_rw [← ambientLine_second h]
  have he (s : Unit ⊕ Fin (i+1)) :
      zonalLift (cosineMonomial a b) ∘ ambientLine z (angularLeftBasis i j s) =
        (fun t => ((fun x=>zonalCos x^a) ∘ ambientLine z.fst (zonalBasis i s)) t * zonalCos z.snd^b) := by
    funext t
    simp only [Function.comp_apply,zonalLift_monomial,leftLine_fst,leftLine_snd]
  simp_rw [he,iteratedDeriv_mul_const_field,ambientLine_second hq]
  rw [← Finset.sum_mul]
  have hw := zonalPow_laplacian (zonalBasis i) a hx
  simp only [Fintype.card_sum,Fintype.card_unit,Fintype.card_fin,Nat.cast_add,Nat.cast_one] at hw
  rw [show ‖z.fst‖ ^ 2 * ((∑ s, iteratedFDeriv ℝ 2 (fun x : ZonalSpace (ZonalRadialSpace i) =>
      zonalCos x^a) z.fst (fun _=>zonalBasis i s))*zonalCos z.snd^b) =
      (‖z.fst‖ ^ 2 * (∑ s, iteratedFDeriv ℝ 2 (fun x : ZonalSpace (ZonalRadialSpace i) =>
      zonalCos x^a) z.fst (fun _=>zonalBasis i s)))*zonalCos z.snd^b by ring,hw]
  ring

theorem angularLapY_monomial {i j : ℕ} (a b : ℕ) {z : AngularAmbient i j}
    (hx : z.fst ≠ 0) (hy : z.snd ≠ 0) :
    ‖z.snd‖^2*angularLapY (zonalLift (cosineMonomial a b)) z =
      zonalCos z.fst^a*((b:ℝ)*((b:ℝ)-1)*zonalCos z.snd^(b-2) -
        (b:ℝ)*((b:ℝ)+j)*zonalCos z.snd^b) := by
  have h : ContDiffAt ℝ 2 (zonalLift (cosineMonomial a b)) z :=
    ((cosineMonomial_mem a b).zonal_smooth hx hy).of_le (by simp)
  have hq : ContDiffAt ℝ 2 (fun x : ZonalSpace (ZonalRadialSpace j) => zonalCos x^b) z.snd :=
    ((zonalCos_smooth hy).pow b).of_le (by simp)
  unfold angularLapY
  simp_rw [← ambientLine_second h]
  have he (s : Unit ⊕ Fin (j+1)) :
      zonalLift (cosineMonomial a b) ∘ ambientLine z (angularRightBasis i j s) =
        (fun t=>zonalCos z.fst^a * ((fun x=>zonalCos x^b) ∘ ambientLine z.snd (zonalBasis j s)) t) := by
    funext t
    simp only [Function.comp_apply,zonalLift_monomial,rightLine_fst,rightLine_snd]
  simp_rw [he,iteratedDeriv_const_mul_field,ambientLine_second hq]
  rw [← Finset.mul_sum]
  have hw := zonalPow_laplacian (zonalBasis j) b hy
  simp only [Fintype.card_sum,Fintype.card_unit,Fintype.card_fin,Nat.cast_add,Nat.cast_one] at hw
  rw [show ‖z.snd‖ ^ 2 * (zonalCos z.fst^a*(∑ s, iteratedFDeriv ℝ 2
      (fun x : ZonalSpace (ZonalRadialSpace j)=>zonalCos x^b) z.snd (fun _=>zonalBasis j s))) =
      zonalCos z.fst^a*(‖z.snd‖ ^ 2*(∑ s, iteratedFDeriv ℝ 2
      (fun x : ZonalSpace (ZonalRadialSpace j)=>zonalCos x^b) z.snd (fun _=>zonalBasis j s))) by ring,hw]
  ring

end TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder
end
