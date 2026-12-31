/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic

/-!
# Finite angular partition energy comparison

For nonnegative partition weights with sum one, the sum of their
squares is at least the reciprocal of the number of charts.
Uniform comparison of the true component energies on overlaps
therefore controls the unweighted energy on the chart supports
by the sum of the weighted energies. This is the finite
absorption used for derivatives of angular cutoffs and for the
inhomogeneous helical term.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Finset

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

lemma finite_abs_sum_sq_bound {ι:Type*} [Fintype ι] (f:ι→ℝ):
    (∑ i:ι,|f i|)^2≤(Fintype.card ι:ℝ)*∑ i:ι,(f i)^2 :=by
  have h:=Finset.sum_mul_sq_le_sq_mul_sq (R:=ℝ) (Finset.univ:Finset ι)
      (fun _=>1) (fun i=>|f i|)
  simpa only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,sq_abs] using h

theorem angular_partition_overlap_energy {ι:Type*} [Fintype ι]
    (χ energy:ι→ℝ) (support:ι→Prop) [DecidablePred support]
    {C:ℝ} (hC:0≤C) (hχ:∀ i,0≤χ i)
    (hχsum:∑ i:ι,χ i=1)
    (henergy:∀ i,0≤energy i)
    (hactive:∀ i,χ i≠0→support i)
    (hcomp:∀ i j,support i→support j→energy i≤C*energy j):
    (∑ i:ι,if support i then energy i else 0)≤
      (Fintype.card ι:ℝ)^2*C*(∑ i:ι,(χ i)^2*energy i) :=by
  let n:ℝ:=Fintype.card ι
  let Q:=∑ i:ι,(χ i)^2
  let E:=∑ i:ι,(χ i)^2*energy i
  have hn:0≤n:=Nat.cast_nonneg _
  have hE:0≤E:=Finset.sum_nonneg fun i _=>mul_nonneg (sq_nonneg _) (henergy i)
  have hq:1≤n*Q:=by
    have h:=finite_abs_sum_sq_bound χ
    simp only [abs_of_nonneg (hχ _),hχsum,one_pow] at h
    exact h
  have hi(i:ι)(hi:support i):energy i≤n*C*E:=by
    have hcmp:energy i*Q≤C*E:=by
      unfold Q E
      rw [Finset.mul_sum,Finset.mul_sum]
      exact Finset.sum_le_sum fun j _=>by
        by_cases hj:χ j=0
        · simp [hj]
        · have h:=mul_le_mul_of_nonneg_right (hcomp i j hi (hactive j hj)) (sq_nonneg (χ j))
          calc
            energy i*(χ j)^2=energy i*(χ j)^2:=rfl
            _≤(C*energy j)*(χ j)^2:=h
            _=C*((χ j)^2*energy j):=by ring
    calc
      energy i=energy i*1:=by ring
      _≤energy i*(n*Q):=mul_le_mul_of_nonneg_left hq (henergy i)
      _=n*(energy i*Q):=by ring
      _≤n*(C*E):=mul_le_mul_of_nonneg_left hcmp hn
      _=_:=by ring
  have hpiece(i:ι):(if support i then energy i else 0)≤n*C*E:=by
    split
    · exact hi i ‹_›
    · exact mul_nonneg (mul_nonneg hn hC) hE
  calc
    _≤∑ _i:ι,n*C*E:=Finset.sum_le_sum fun i _=>hpiece i
    _=_:=by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
            unfold n E
            ring

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
