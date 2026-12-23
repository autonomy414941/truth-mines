module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.Specification
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.JacquetTodaWeights
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.LinearAlgebra.Matrix.Block
/-! # Logarithmic simple-root coordinates and the real Weyl density

The tail-sum chart sends simple-root logarithms to the actual logarithms of
the diagonal matrix and has determinant one. The square of the half-modulus
cancels the quotient-Haar powers, including the last (central) coordinate. -/
@[expose] public noncomputable section
open Finset MeasureTheory Matrix
open TruthMines.Core.LinearAlgebra.GeneralLinear
open scoped BigOperators
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false
variable {n:ℕ}

def tailLog (t:Fin n→ℝ)(i:Fin n):ℝ:=∑j∈Finset.Ici i,t j

theorem tailLog_preserves_volume (n:ℕ):
    MeasurePreserving (@tailLog n) volume volume:=by
  classical
  let A:Matrix (Fin n) (Fin n) ℝ:=fun i j=>if i≤j then 1 else 0
  let L: (Fin n→ℝ) →ₗ[ℝ] (Fin n→ℝ):=A.toLin'
  have eq:(L:(Fin n→ℝ)→Fin n→ℝ)=tailLog:=by
    funext t i
    change (∑j:Fin n,(if i≤j then (1:ℝ) else 0)*t j)=∑j∈Finset.Ici i,t j
    have seteq:Finset.univ.filter (fun j:Fin n=>i≤j)=Finset.Ici i:=by ext j;simp
    rw [←seteq,Finset.sum_filter]
    apply Finset.sum_congr rfl;intro j _;split <;> simp
  have upper:A.IsUpperTriangular:=by intro i j h;exact if_neg (not_le.mpr h)
  have hd:L.det=1:=by
    rw [show L=A.toLin' from rfl,LinearMap.det_toLin',Matrix.det_of_isUpperTriangular upper];simp [A]
  rw [←eq]
  refine ⟨L.continuous_of_finiteDimensional.measurable,?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (hd ▸ one_ne_zero),hd];simp

private theorem weighted_tail (q:Fin n→ℂ)(t:Fin n→ℝ):
    (∑i:Fin n,q i*(tailLog t i:ℂ))=
      ∑j:Fin n,(∑i∈Finset.Iic j,q i)*(t j:ℂ):=by
  classical
  calc
    _=∑i:Fin n,∑j:Fin n,if i≤j then q i*(t j:ℂ) else 0:=by
      apply Finset.sum_congr rfl;intro i _
      have seteq:Finset.univ.filter (fun j:Fin n=>i≤j)=Finset.Ici i:=by ext j;simp
      rw [tailLog,Complex.ofReal_sum,Finset.mul_sum,←seteq,Finset.sum_filter]
    _=∑j:Fin n,∑i:Fin n,if i≤j then q i*(t j:ℂ) else 0:=Finset.sum_comm
    _=_:=by
      apply Finset.sum_congr rfl;intro j _
      have seteq:Finset.univ.filter (fun i:Fin n=>i≤j)=Finset.Iic j:=by ext i;simp
      rw [Finset.sum_mul,←seteq,Finset.sum_filter]

private theorem rootSlope (s:ℂ)(j:Fin n):
    (∑i∈Finset.Iic j,(s-2*rootShift i))=
      ((j.val:ℂ)+1)*(s-((n:ℂ)-((j.val:ℂ)+1))):=by
  have H (k:ℕ):(∑r∈Finset.range k,(s-2*(((n:ℂ)-1)/2-r)))=
      (k:ℂ)*(s-((n:ℂ)-k)):=by
    induction k with
    | zero=>simp
    | succ k ih=>rw [Finset.sum_range_succ,ih];push_cast;ring
  have hmap:(Finset.Iic j).map Fin.valEmbedding=Finset.range (j.val+1):=
    (Fin.map_valEmbedding_Iic j).trans (Nat.range_succ_eq_Iic _).symm
  have h:=H (j.val+1)
  rw [←hmap,Finset.sum_map] at h
  simpa only [rootShift,Fin.valEmbedding_apply,Nat.cast_add,Nat.cast_one] using h

private def quotientExponent (s:ℂ)(t:Fin n→ℝ):ℂ:=
  ∑j:Fin n,((j.val:ℂ)+1)*(s-((n:ℂ)-((j.val:ℂ)+1)))*(t j:ℂ)

private theorem simpleRoot_exponent (s:ℂ)(t:Fin n→ℝ):
    rhoPair (tailLog t)+rhoPair (tailLog t)+quotientExponent s t=
      ((∑i:Fin n,tailLog t i:ℝ):ℂ)*s:=by
  have h:=weighted_tail (fun i:Fin n=>s-2*rootShift i) t
  simp_rw [rootSlope s] at h
  change (∑i:Fin n,(s-2*rootShift i)*(tailLog t i:ℂ))=quotientExponent s t at h
  rw [←h,rhoPair,Complex.ofReal_sum,Finset.sum_mul,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro i _;ring

theorem simpleRoot_square_density (s:ℂ)(t:Fin n→ℝ):
    radialDelta (tailLog t)*radialDelta (tailLog t)*rootHaarWeight s t=
      Complex.exp (((∑i:Fin n,tailLog t i:ℝ):ℂ)*s):=by
  unfold radialDelta rootHaarWeight
  rw [←Complex.exp_add,←Complex.exp_add];exact congrArg Complex.exp (simpleRoot_exponent s t)

private theorem rho_snoc (x:Fin n→ℝ):rhoPair (Fin.snoc x 0)=rhoPair x+((∑i,x i:ℝ):ℂ)/2:=by
  have shift (i:Fin n):rootShift i.castSucc=rootShift i+1/2:=by
    simp [rootShift];ring
  unfold rhoPair;rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_last,Complex.ofReal_zero,mul_zero,add_zero,Fin.snoc_castSucc,shift,
    add_mul,Finset.sum_add_distrib,Complex.ofReal_sum]
  rw [←Finset.mul_sum];ring

theorem simpleRoot_adjacent_density (s:ℂ)(t:Fin n→ℝ):
    radialDelta (Fin.snoc (tailLog t) 0)*radialDelta (tailLog t)*rootHaarWeight (s-1/2) t=
      Complex.exp (((∑i:Fin n,tailLog t i:ℝ):ℂ)*s):=by
  unfold radialDelta rootHaarWeight
  rw [←Complex.exp_add,←Complex.exp_add,rho_snoc]
  apply congrArg Complex.exp
  change _+_+quotientExponent (s-1/2) t=_
  linear_combination simpleRoot_exponent (s-1/2) t

theorem logTorus_eq (t:Fin n→ℝ):logTorus t=positiveDiagonalGL (expPositive (tailLog t)):=rfl

@[simp] theorem tailLog_last (t:Fin (n+1)→ℝ):tailLog t (Fin.last n)=t (Fin.last n):=by
  have h:Finset.Ici (Fin.last n)={Fin.last n}:=by
    ext j
    rw [Finset.mem_Ici,Finset.mem_singleton]
    exact ⟨fun hj=>le_antisymm (Fin.le_last j) hj,fun hj=>hj ▸ le_rfl⟩
  simp [tailLog,h]

theorem tailLog_snoc (t:Fin n→ℝ):tailLog (Fin.snoc t 0)=Fin.snoc (tailLog t) 0:=by
  funext i
  induction i using Fin.lastCases with
  | last=>simp
  | cast j=>
    have S {k:ℕ}(r:Fin k)(f:Fin k→ℝ):
        tailLog f r=∑l:Fin k,if r≤l then f l else 0:=by
      unfold tailLog
      have eq:Finset.univ.filter (fun l:Fin k=>r≤l)=Finset.Ici r:=by ext l;simp
      rw [←eq,Finset.sum_filter]
    rw [Fin.snoc_castSucc,S,Fin.sum_univ_castSucc,S (f:=t) j]
    simp

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
