module

public import TruthMines.Results.GeometricFractions.Chart

/-!
# Recovering the shape of the next relation at the origin
-/

@[expose] public section
noncomputable section

namespace TruthMines.GeometricFractions

open Filter Finset
open scoped Polynomial PowerSeries
open scoped Classical Topology

open MvPolynomial

variable {I K : Type} [Field K] [Fintype I] {o : Orbit I K}
    {n : ℕ} {P Q : Form I K} {d : I → ℕ} {i : I}

private theorem remove_one (d : I → ℕ) (u : I → K) (hi : 0 < d i) :
    (∏ j, u j ^ d j) = u i * ∏ j, u j ^ residual d i j := by
  calc
    _ = ∏ j, (if j = i then u j else 1) * u j ^ residual d i j := by
      refine prod_congr rfl fun j _ => ?_
      by_cases h : j = i
      · subst j
        simp only [residual,ite_true]
        rw [← pow_succ',Nat.sub_add_cancel hi]
      · simp [residual,h]
    _ = _ := by rw [prod_mul_distrib]; simp

private theorem term (t v : I → K) (hu : ∀ j, 1 + t j ≠ 0)
    (hv : ∀ j, (Frame.step (t j)).low (v j) ≠ 0) (hp : InBox d P) (i : I) :
    (∏ j, (Frame.step (t j)).low (v j) ^ d j) *
      (tip P i * (chart (t i) (v i) - chart (t i) 0)) =
    chartTip t d P i * (v i * eval v (others d (slope ∘ t) i)) := by
  by_cases hi : d i = 0
  · simp [tip_of_zero hp hi,chartTip]
  let u j := 1 + slope (t j) * v j
  have he (j : I) := low_normal (t j) (v j) (hu j)
  have hn := hv i
  rw [he] at hn
  have he' : (∏ j, (Frame.step (t j)).low (v j) ^ d j) =
      volume t d * (u i * ∏ j, u j ^ residual d i j) := by
    rw [← remove_one d u (Nat.pos_of_ne_zero hi)]
    simp only [he,mul_pow,prod_mul_distrib,volume,u]
  rw [he',chart_sub _ _ (hu i) (hv i),he]
  have hu' : u i ≠ 0 := (mul_ne_zero_iff.mp hn).2
  have hev : eval v (others d (slope ∘ t) i) = ∏ j, u j ^ residual d i j := by
    simp [others,u]
  rw [hev,chartTip]
  have hj := hu i
  unfold u at *
  field_simp

private theorem infinite_low (t : K) [Infinite K] :
    {z : K | (Frame.step t).low z ≠ 0}.Infinite := by
  apply Set.infinite_of_finite_compl
  apply Set.Subsingleton.finite
  intro a ha b hb
  have hea : 1+t+t*a = 0 := not_not.mp ha
  have heb : 1+t+t*b = 0 := not_not.mp hb
  have ht : t ≠ 0 := by
    intro ht
    simp [ht] at hea
  exact mul_left_cancel₀ ht (add_left_cancel (hea.trans heb.symm))

theorem shape_eq [Infinite K] (hp : Holds (o.y n) d P) (hq : Holds (o.y (n+1)) d Q)
    {c : K} (hc : start (o.transfer n 0 d P) = C c * start Q) :
    C c * start Q = shape d (slope ∘ o.t n) (chartTip (o.t n) d P) := by
  have hz : eval 0 (start Q) = 0 := by
    rw [eval_zero,constantCoeff_eq,start_coeff,← read_zero _ (o.origin (n+1)),hq.2.1,map_zero]
  have he := eval_transfer hp 0 (by simpa [Frame.low,Frame.step] using o.unit n)
  rw [hc,map_mul,hz,mul_zero] at he
  have h₀ : (P.coeff 0).coeff 1 + ∑ j, tip P j * chart (o.t n j) 0 = 0 := by
    apply (mul_eq_zero.mp he.symm).resolve_left
    simpa [Frame.low,Frame.step,volume] using volume_ne o n d
  rw [← hc]
  apply MvPolynomial.funext_set _ (fun j => infinite_low (o.t n j))
  intro v hv
  have hv' : ∀ j, (Frame.step (o.t n j)).low (v j) ≠ 0 := fun j => hv j (Set.mem_univ _)
  rw [eval_transfer hp v hv',add_eq_zero_iff_eq_neg.mp h₀,neg_add_eq_sub,← sum_sub_distrib,
    mul_sum,shape,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sub,map_mul,eval_C,map_mul,eval_X]
  exact term _ _ (o.unit n) hv' hp.2.2 i

end TruthMines.GeometricFractions
