import CasselsWeierstrassPointIdealNormScratch
import CasselsWeierstrassClosedPointEquivScratch
import Mathlib.RingTheory.Ideal.Norm.RelNorm

set_option autoImplicit false
noncomputable section

namespace CasselsWeierstrassPointIdealRelNormScratch

open WeierstrassCurve Affine Polynomial
open CasselsWeierstrassAffineDedekindScratch CasselsWeierstrassClosedPointEquivScratch
open CasselsWeierstrassGenericPointScratch CasselsWeierstrassPointIdealNormScratch

variable {F : Type} [Field F] [IsAlgClosed F]
variable (W : WeierstrassCurve.Affine F) [W.IsElliptic]
local notation "Crd" => W.CoordinateRing
local instance : IsDedekindDomain Crd := coordinateRing_isDedekindDomain W
local instance : Module.Finite F[X] Crd := Module.Finite.of_basis (CoordinateRing.basis W)

private theorem x_ideal_lies_below {a b : F} (h : W.Nonsingular a b) :
    Ideal.span ({X-C a} : Set F[X]) =
      (CoordinateRing.XYIdeal W a (C b)).comap (algebraMap F[X] Crd) := by
  let he : (W.baseChange F).Equation a b := h.1
  let e := coordinateEvaluation W a b he
  ext p
  rw [Ideal.mem_comap,← affineEvaluation_ker W h]
  change p ∈ Ideal.span ({X-C a} : Set F[X]) ↔ e (algebraMap F[X] Crd p) = 0
  have hev : e (algebraMap F[X] Crd p) = p.eval a :=
    (AdjoinRoot.liftAlgHom_of W.polynomial (aeval a) b ((equation_iff_eval₂ W a b).1 he) p).trans
      (show (Polynomial.aeval a : F[X] →ₐ[F] F) p = p.eval a from rfl)
  rw [hev,Ideal.mem_span_singleton,Polynomial.dvd_iff_isRoot]
  rfl

/-- The actual relative ideal norm of a smooth affine point's
height-one prime is the degree-one ideal of its x-coordinate. -/
theorem relNorm_XYIdeal {a b : F} (h : W.Nonsingular a b) :
    Ideal.relNorm F[X] (CoordinateRing.XYIdeal W a (C b)) = Ideal.span {X-C a} := by
  let P := CoordinateRing.XYIdeal W a (C b)
  let q : Ideal F[X] := Ideal.span {X-C a}
  have he : q = P.comap (algebraMap F[X] Crd) := x_ideal_lies_below W h
  letI : P.IsMaximal := Ideal.Quotient.maximal_of_isField P
    ((CoordinateRing.quotientXYIdealEquiv (show W.polynomial.evalEval a b = 0 from h.1)).toRingEquiv.isField
      (Field.toIsField F))
  letI : P.LiesOver q := (Ideal.liesOver_iff _ _).2 he
  have hq : q = RingHom.ker (Polynomial.evalRingHom a) := by
    ext p
    change p ∈ Ideal.span ({X-C a} : Set F[X]) ↔ p.eval a = 0
    rw [Ideal.mem_span_singleton,Polynomial.dvd_iff_isRoot]
    rfl
  letI : q.IsMaximal := hq.symm ▸ RingHom.ker_isMaximal_of_surjective (Polynomial.evalRingHom a)
    (fun t => ⟨C t,Polynomial.eval_C⟩)
  obtain ⟨n,hn⟩ := Ideal.exists_relNorm_eq_pow_of_isPrime P q
  have hn₀ : n ≠ 0 := by
    intro ez
    have hle := Ideal.relNorm_le_comap F[X] P
    rw [← he,hn,ez,pow_zero,Ideal.one_eq_top] at hle
    exact Ideal.IsMaximal.ne_top inferInstance (top_le_iff.mp hle)
  have hn₂ : ¬2 ≤ n := by
    intro h₂
    obtain ⟨s,hs⟩ := exists_norm_line_derivative_ne_zero W h
    let l := Affine.linePolynomial a b s
    have hl : CoordinateRing.YClass W l ∈ P := by
      change _ ∈ CoordinateRing.XYIdeal W a (C b)
      rw [CoordinateRing.XYIdeal_eq₁ (W' := W) a b s]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hm := Ideal.norm_mem_relNorm F[X] P hl
    rw [hn] at hm
    have hm₂ := (Ideal.pow_le_pow_right (I := q) h₂) hm
    change Algebra.norm F[X] (CoordinateRing.YClass W l) ∈
      (Ideal.span ({X-C a} : Set F[X]))^2 at hm₂
    have hn₂ : (X-C a)^2 ∣ Algebra.norm F[X] (CoordinateRing.YClass W l) := by
      rwa [Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hm₂
    obtain ⟨d,hd⟩ := hn₂
    apply hs
    change (Algebra.norm F[X] (CoordinateRing.YClass W l)).derivative.eval a = 0
    rw [hd,Polynomial.derivative_mul]
    simp [Polynomial.derivative_pow]
  have hn₁ : n = 1 := by omega
  change Ideal.relNorm F[X] P = q
  rw [hn,hn₁,pow_one]

#print axioms relNorm_XYIdeal

end CasselsWeierstrassPointIdealRelNormScratch
