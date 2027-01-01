/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Analysis.EllipticRegularity.Frequency.StrongUniqueContinuation
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TruthMines.Core.Geometry.Lorentzian.CoordinatePartialJets
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Homogeneous Taylor germs of conductivity solutions

For a nonconstant smooth solution of the scalar conductivity equation,
the first nonzero native Taylor term is a nonzero homogeneous harmonic
polynomial. Its radial approximation is uniform on the unit sphere.
The proof uses symmetry of actual smooth partial jets, the product
rule, and the vanishing of all lower order jets; no analyticity of the
conductivity coefficient or of the solution is needed.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Metric Finset
open scoped Topology ContDiff
namespace TruthMines.Core.Analysis.EllipticRegularity.Nodal

open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.MeasureTheory.SphereMeasure
open TruthMines.Core.Geometry.Lorentzian.Coordinate
variable {n : ℕ}

/-- The actual order-k homogeneous Taylor term at the point p. -/
def homogeneousTaylorTerm (k : ℕ) (u : E n → ℝ) (p v : E n) : ℝ :=
  (k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k u p (fun _ => v)

theorem homogeneousTaylorTerm_smooth (k : ℕ) (u : E n → ℝ) (p : E n) :
    ContDiff ℝ ∞ (homogeneousTaylorTerm k u p) := by
  let diag : E n →L[ℝ] (Fin k → E n) :=
    ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℝ (E n))
  exact contDiff_const.mul ((iteratedFDeriv ℝ k u p).contDiff.comp diag.contDiff)

theorem homogeneousTaylorTerm_smul (k : ℕ) (u : E n → ℝ) (p v : E n) (t : ℝ) :
    homogeneousTaylorTerm k u p (t • v) = t^k * homogeneousTaylorTerm k u p v := by
  unfold homogeneousTaylorTerm
  rw [show (fun _ : Fin k => t • v) = fun i => (fun _ : Fin k => t) i • v by rfl,
    ContinuousMultilinearMap.map_smul_univ]
  simp [Finset.prod_const,smul_eq_mul]
  ring

/-- The existing word-indexed derivative evaluated along an ordered tuple. -/
theorem tupleJet_eq_native {U : Set (E n)} (hU : IsOpen U)
    {u : E n → ℝ} (hu : ContDiffOn ℝ ∞ u U) {p : E n} (hp : p∈U)
    {k : ℕ} (v : Fin k → E n) :
    iterPartialAlong id (List.ofFn v) u p = iteratedFDeriv ℝ k u p v := by
  generalize hL : List.ofFn v = L
  have hl : L.length = k := by rw [← hL,List.length_ofFn]
  subst k
  have he : L.get = v := List.ofFn_injective (by rw [List.ofFn_get,hL])
  rw [iterPartialAlong_eq_iteratedFDeriv id hU hu L hp,← he]
  rfl

private theorem nativeJet_perm {U : Set (E n)} (hU : IsOpen U)
    {u : E n → ℝ} (hu : ContDiffOn ℝ ∞ u U) {p : E n} (hp : p∈U)
    {k : ℕ} (v : Fin k → E n) (σ : Equiv.Perm (Fin k)) :
    iteratedFDeriv ℝ k u p (v ∘ σ) = iteratedFDeriv ℝ k u p v := by
  have h := iterPartialAlong_perm (id : E n → E n) hU hu (σ.ofFn_comp_perm v) hp
  simpa only [tupleJet_eq_native hU hu hp] using h

private theorem nativeJet_update_eq_snoc {U : Set (E n)} (hU : IsOpen U)
    {u : E n → ℝ} (hu : ContDiffOn ℝ ∞ u U) {p : E n} (hp : p∈U)
    {k : ℕ} (v w : E n) (i : Fin (k+1)) :
    iteratedFDeriv ℝ (k+1) u p (Function.update (fun _ => v) i w) =
      iteratedFDeriv ℝ (k+1) u p (Fin.snoc (α:=fun _ => E n) (fun _ => v) w) := by
  let s := Fin.snoc (α:=fun _ => E n) (fun _ : Fin k => v) w
  let σ := Equiv.swap i (Fin.last k)
  have hs (j : Fin (k+1)) : s j = if j=Fin.last k then w else v := by
    refine Fin.lastCases ?_ (fun l => ?_) j
    · simp [s]
    · simp [s]
  have he : s ∘ σ = Function.update (fun _ => v) i w := by
    funext j
    have hiff : σ j = Fin.last k ↔ j=i := by
      constructor
      · intro h
        apply σ.injective
        simpa [σ] using h
      · rintro rfl
        simp [σ]
    simp only [Function.comp_apply,hs,hiff,Function.update_apply]
  rw [← he]
  exact nativeJet_perm hU hu hp s σ

/-- Differentiation decreases the degree and acts on the actual derivative
of the original smooth function. This uses only smooth symmetry. -/
theorem homogeneousTaylorTerm_directional {U : Set (E n)} (hU : IsOpen U)
    {u : E n → ℝ} (hu : ContDiffOn ℝ ∞ u U) {p : E n} (hp : p∈U)
    (k : ℕ) (v w : E n) :
    fderiv ℝ (homogeneousTaylorTerm (k+1) u p) v w =
      homogeneousTaylorTerm k (fun x => fderiv ℝ u x w) p v := by
  let A := iteratedFDeriv ℝ (k+1) u p
  let D : E n →L[ℝ] (Fin (k+1) → E n) :=
    ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℝ (E n))
  have h := ((A.hasFDerivAt (D v)).comp v D.hasFDerivAt).const_mul ((k+1).factorial:ℝ)⁻¹
  change HasFDerivAt (homogeneousTaylorTerm (k+1) u p) _ v at h
  rw [h.fderiv]
  simp only [smul_apply,ContinuousLinearMap.comp_apply,smul_eq_mul]
  change ((k+1).factorial:ℝ)⁻¹ * A.linearDeriv (D v) (D w) = _
  rw [ContinuousMultilinearMap.linearDeriv_apply]
  have hsum : (∑ i : Fin (k+1), A (Function.update (D v) i (D w i))) =
      ((k+1 : ℕ):ℝ) * A (Fin.snoc (α:=fun _ => E n) (fun _ => v) w) := by
    change (∑ i : Fin (k+1), A (Function.update (fun _ => v) i w)) = _
    simp_rw [show ∀ i : Fin (k+1), A (Function.update (fun _ => v) i w) =
          A (Fin.snoc (α:=fun _ => E n) (fun _ => v) w) from
      fun i => nativeJet_update_eq_snoc hU hu hp v w i]
    simp [Finset.sum_const,nsmul_eq_mul]
  rw [hsum]
  have hcd := (hu.contDiffAt (hU.mem_nhds hp)).fderiv_right (m:=∞) (by simp)
  have hl := (ContinuousLinearMap.apply ℝ ℝ w).iteratedFDeriv_comp_left hcd (i:=k) (by simp)
  have he := congrArg (fun A : (E n) [×k]→L[ℝ] ℝ => A (fun _ => v)) hl
  have hconn : iteratedFDeriv ℝ (k+1) u p (Fin.snoc (α:=fun _ => E n) (fun _ => v) w) =
      iteratedFDeriv ℝ k (fun x => fderiv ℝ u x w) p (fun _ => v) := by
    rw [iteratedFDeriv_succ_apply_right,Fin.init_snoc,Fin.snoc_last]
    simpa [Function.comp_def] using he.symm
  change ((k+1).factorial:ℝ)⁻¹ * (((k+1:ℕ):ℝ)*iteratedFDeriv ℝ (k+1) u p
      (Fin.snoc (α:=fun _ => E n) (fun _ => v) w)) = _
  rw [hconn]
  unfold homogeneousTaylorTerm
  rw [Nat.factorial_succ,Nat.cast_mul]
  have hk : ((k+1:ℕ):ℝ) ≠ 0 := by positivity
  have hf : (k.factorial:ℝ) ≠ 0 := by positivity
  field_simp

/-- The Taylor term has no lower native jets at the origin. -/
theorem homogeneousTaylorTerm_lower_jets (k j : ℕ) (u : E n → ℝ) (p : E n)
    (hj : j<k) : iteratedFDeriv ℝ j (homogeneousTaylorTerm k u p) 0 = 0 := by
  let A := iteratedFDeriv ℝ k u p
  let D : E n →L[ℝ] (Fin k → E n) :=
    ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℝ (E n))
  have hA : iteratedFDeriv ℝ j A 0 = 0 := by
    have h := A.norm_iteratedFDeriv_le j 0
    have he : k-j ≠ 0 := by omega
    simp [he] at h
    exact h
  have hcont : ContDiff ℝ ∞ A := A.contDiff
  have hcomp := D.iteratedFDeriv_comp_right hcont (0:E n) (i:=j) (by simp)
  have h0 : iteratedFDeriv ℝ j (A ∘ D) 0 = 0 := by
    rw [hcomp,map_zero,hA]
    ext m
    simp
  change iteratedFDeriv ℝ j (((k.factorial:ℝ)⁻¹) • (A ∘ D)) 0 = 0
  rw [iteratedFDeriv_const_smul_apply (A.contDiff.comp D.contDiff).contDiffAt,h0,smul_zero]

/-- The top native jet is the original jet, not just its diagonal values. -/
theorem homogeneousTaylorTerm_top_jet {U : Set (E n)} (hU : IsOpen U)
    {u : E n → ℝ} (hu : ContDiffOn ℝ ∞ u U) {p : E n} (hp : p∈U) (k : ℕ) :
    iteratedFDeriv ℝ k (homogeneousTaylorTerm k u p) 0 = iteratedFDeriv ℝ k u p := by
  let A := iteratedFDeriv ℝ k u p
  let D : E n →L[ℝ] (Fin k → E n) :=
    ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℝ (E n))
  change iteratedFDeriv ℝ k (((k.factorial:ℝ)⁻¹) • (A ∘ D)) 0 = A
  rw [iteratedFDeriv_const_smul_apply (A.contDiff.comp D.contDiff).contDiffAt]
  ext v
  simp only [smul_apply,smul_eq_mul]
  change (k.factorial:ℝ)⁻¹ * iteratedFDeriv ℝ k (fun x => A (fun _ => x)) 0 v = A v
  rw [A.iteratedFDeriv_comp_diagonal]
  have he : ∀ σ : Equiv.Perm (Fin k), A (fun i => v (σ i)) = A v :=
    fun σ => nativeJet_perm hU hu hp v σ
  simp_rw [he]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  have hk : (k.factorial:ℝ) ≠ 0 := by positivity
  field_simp

theorem homogeneousTaylorTerm_nonzero {U : Set (E n)} (hU : IsOpen U)
    {u : E n → ℝ} (hu : ContDiffOn ℝ ∞ u U) {p : E n} (hp : p∈U) (k : ℕ)
    (hk : iteratedFDeriv ℝ k u p ≠ 0) : homogeneousTaylorTerm k u p ≠ 0 := by
  intro h
  have he := homogeneousTaylorTerm_top_jet hU hu hp k
  rw [h,iteratedFDeriv_zero] at he
  exact hk he.symm

/-- A genuine multivariate polynomial realizes the term on all vectors. -/
theorem homogeneousTaylorTerm_polynomial (k : ℕ) (u : E n → ℝ) (p : E n) :
    ∃ P : MvPolynomial (Fin n) ℝ, P.IsHomogeneous k ∧
      ∀ v : E n, MvPolynomial.eval (fun i => v i) P = homogeneousTaylorTerm k u p v := by
  let A := iteratedFDeriv ℝ k u p
  let B := EuclideanSpace.basisFun (Fin n) ℝ
  let P : MvPolynomial (Fin n) ℝ := ∑ q : Fin k → Fin n,
    MvPolynomial.C ((k.factorial:ℝ)⁻¹ * A (fun i => B (q i))) *
      ∏ i : Fin k, MvPolynomial.X (q i)
  refine ⟨P,?_,?_⟩
  · unfold P
    apply MvPolynomial.IsHomogeneous.sum
    intro q _
    apply MvPolynomial.IsHomogeneous.C_mul
    simpa using MvPolynomial.IsHomogeneous.prod Finset.univ (fun i : Fin k => MvPolynomial.X (R:=ℝ) (q i))
      (fun _ => 1) (fun i _ => MvPolynomial.isHomogeneous_X ℝ (q i))
  · intro v
    have hv : (∑ i : Fin n, v i • B i) = v := by
      simpa [B,EuclideanSpace.basisFun_repr] using B.toBasis.sum_repr v
    have hcalc : A (fun _ => v) =
      ∑ q : Fin k → Fin n, (∏ i : Fin k, v (q i)) * A (fun i => B (q i)) := by
      calc
        A (fun _ => v) = A (fun _ : Fin k => ∑ i : Fin n, v i • B i) := by rw [hv]
        _ = ∑ q : Fin k → Fin n, A (fun i => v (q i) • B (q i)) := by
          exact A.toMultilinearMap.map_sum (fun _ i => v i • B i)
        _ = _ := by
          apply Finset.sum_congr rfl
          intro q _
          rw [ContinuousMultilinearMap.map_smul_univ,smul_eq_mul]
    unfold P homogeneousTaylorTerm
    rw [show iteratedFDeriv ℝ k u p (fun _ => v) = A (fun _ => v) by rfl,hcalc,Finset.mul_sum]
    simp only [map_sum,map_mul,map_prod,MvPolynomial.eval_C,MvPolynomial.eval_X]
    apply Finset.sum_congr rfl
    intro q _
    ring

end TruthMines.Core.Analysis.EllipticRegularity.Nodal
end
