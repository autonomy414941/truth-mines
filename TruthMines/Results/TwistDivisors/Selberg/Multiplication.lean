module

public import TruthMines.Results.TwistDivisors.Selberg.Arithmetic

/-! # The Selberg class is closed under Dirichlet convolution -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors.Selberg

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

open ArithmeticFunction

lemma FiniteOrder.one : FiniteOrder (fun _ => 1) := by
  exact ⟨1,0,one_pos,fun z => by simp⟩

lemma FiniteOrder.mul {u v : ℂ → ℂ} (hu : FiniteOrder u) (hv : FiniteOrder v) :
    FiniteOrder (fun s => u s * v s) := by
  obtain ⟨C,k,hC,hu⟩ := hu
  obtain ⟨D,m,hD,hv⟩ := hv
  refine ⟨C+D,k+m,add_pos hC hD,fun z => ?_⟩
  rw [norm_mul, add_mul, Real.exp_add]
  have hz : 1 ≤ 1 + ‖z‖ := by simp
  exact mul_le_mul ((hu z).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hz (by omega)) hC.le)))
    ((hv z).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hz (by omega)) hD.le))) (norm_nonneg _) (Real.exp_pos _).le

lemma inverse_mul {Q R : ℝ} (hQ : 0 < Q) (hR : 0 < R) (P T : List Parameter) (s : ℂ) :
    inverse (Q*R) (P++T) s = inverse Q P s * inverse R T s := by
  rw [inverse,inverse,inverse,List.map_append,List.prod_append,ofReal_mul,
    mul_cpow_ofReal_nonneg hQ.le hR.le,mul_mul_mul_comm]

variable {f g : Coeff}

lemma Continuation.converges (D : Continuation f) : Converges f :=
  fun s hs => (D.series s hs).1

def Continuation.mul (D : Continuation f) (E : Continuation g) : Continuation (f*g) where
  u s := D.u s * E.u s
  m := D.m + E.m
  Q := D.Q * E.Q
  P := D.P ++ E.P
  ε := D.ε * E.ε
  positive := mul_pos D.positive E.positive
  unit := by rw [norm_mul,D.unit,E.unit,one_mul]
  entire := D.entire.mul E.entire
  order := D.order.mul E.order
  series s hs := by
    obtain ⟨hx,hx'⟩ := D.series s hs
    obtain ⟨hy,hy'⟩ := E.series s hs
    exact ⟨LSeriesSummable_mul hx hy, by rw [hx',hy',LSeries_mul' hx hy,pow_add,mul_mul_mul_comm]⟩
  equation s := by
    have he := congrArg₂ (· * ·) (D.equation s) (E.equation s)
    rw [inverse_mul D.positive E.positive,inverse_mul D.positive E.positive,
      map_mul,map_mul,pow_add,pow_add]
    linear_combination he

lemma Member.mul (hf : Member f) (hg : Member g) : Member (f*g) := by
  obtain ⟨hf,he,⟨D⟩⟩ := hf
  obtain ⟨hg,he',⟨E⟩⟩ := hg
  exact ⟨hf.mul hg,he.mul he' D.converges E.converges,⟨D.mul E⟩⟩

lemma one_series (s : ℂ) :
    LSeriesSummable (1 : Coeff) s ∧ LSeries (1 : Coeff) s = 1 := by
  rw [show ⇑(1:Coeff) = LSeries.delta from ArithmeticFunction.one_eq_delta,LSeries_delta, Pi.one_apply]
  refine ⟨summable_of_ne_finset_zero (s := {1}) (fun n hn => ?_),rfl⟩
  have h : n ≠ 1 := by simpa using hn
  simp [LSeries.term_delta,h]

def Continuation.one : Continuation 1 where
  u _ := 1
  m := 0
  Q := 1
  P := []
  ε := 1
  positive := one_pos
  unit := norm_one
  entire := differentiable_const _
  order := FiniteOrder.one
  series s _ := ⟨(one_series s).1, by rw [pow_zero,one_mul,(one_series s).2]⟩
  equation s := by simp [inverse]

lemma ramanujan_one : Ramanujan 1 := by
  refine fun ε _ => ⟨1,one_pos,fun n _ => ?_⟩
  by_cases hn : n = 1
  · simp [hn]
  · rw [one_apply,ite_eq_right hn,norm_zero]
    positivity

lemma euler_one : Euler 1 := by
  refine ⟨one_one,0,0,1,by norm_num,one_pos,fun n h => (h rfl).elim,fun n _ => ?_,fun s _ => ?_⟩
  · simp
  · change LSeriesSummable 0 s ∧ LSeries (1:Coeff) s = cexp (LSeries 0 s)
    rw [LSeries_zero, Pi.zero_apply,exp_zero]
    exact ⟨LSeriesSummable_zero,(one_series s).2⟩

lemma member_one : Member 1 := ⟨ramanujan_one,euler_one,⟨Continuation.one⟩⟩

lemma member_prod (fs : List Coeff) (hf : ∀ f ∈ fs, Member f) : Member fs.prod := by
  induction fs with
  | nil => exact member_one
  | cons f fs ih =>
    rw [List.prod_cons]
    exact (hf f List.mem_cons_self).mul (ih (fun g hg => hf g (List.mem_cons_of_mem _ hg)))

end TruthMines.Results.TwistDivisors.Selberg
