/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Analysis.EllipticRegularity.Analyticity.HolderEstimate
public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform factorial bounds for a native analytic germ

Power-series change of origin on a strictly smaller ball gives uniform
factorial bounds for the coefficient derivatives. The mean-value theorem
then bounds the Hölder norms of these derivatives after composition with a
Hölder field whose values stay in that ball.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Filter Set Finset
open scoped NNReal ENNReal Topology ContDiff
namespace TruthMines.Core.Analysis.EllipticRegularity.Analyticity

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

private theorem norm_iteratedFDeriv_series {f : F→G} {x : F}
    {p : FormalMultilinearSeries ℝ F G} {r : ℝ≥0∞} (hp : HasFPowerSeriesOnBall f p x r) (n : ℕ) :
    ‖iteratedFDeriv ℝ n f x‖≤(n.factorial:ℝ)*‖p n‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  rw [hp.iteratedFDeriv_eq_sum_of_completeSpace]
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin n), ‖p n (fun i=>v (σ i))‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), ‖p n‖*(∏ i,‖v i‖) := by
      apply Finset.sum_le_sum
      intro σ _
      have h := (p n).le_opNorm (fun i=>v (σ i))
      rwa [← Equiv.prod_comp σ (fun i=>‖v i‖)]
    _ = _ := by simp [Fintype.card_perm,nsmul_eq_mul]; ring

/-- The derivative estimates are uniform on an actual closed ball in the
analytic neighborhood of a point. -/
theorem analyticAt_uniform_factorial {f : F→G} {p : F} (h : AnalyticAt ℝ f p) :
    ∃ R>0, ∃ A>0, ∃ B>0, ∀ x∈Metric.closedBall p R,
      AnalyticAt ℝ f x ∧ ∀ n, ‖iteratedFDeriv ℝ n f x‖≤A*B^n*(n.factorial:ℝ) := by
  obtain ⟨q,r,hq⟩ := h
  obtain ⟨s,hs0,hsr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hq.r_pos
  have hs : 0<s := by exact_mod_cast hs0
  let a : ℝ≥0 := s/2
  have ha : 0<a := by dsimp [a]; positivity
  have haa : (a:ℝ≥0∞)+(a:ℝ≥0∞) < r := by
    rw [← ENNReal.coe_add]
    have he : a+a=s := by dsimp [a]; ring
    rwa [he]
  have has : (a:ℝ≥0∞)+(a:ℝ≥0∞)<q.radius := haa.trans_le hq.r_le
  let I (k:ℕ) := Σ l : ℕ, {u : Finset (Fin (k+l)) // u.card=l}
  let P (k:ℕ) (i:I k) : ℝ≥0 := ‖q (k+i.1)‖₊ * a^i.1 * a^k
  have hp : Summable (fun z : Σ k : ℕ, I k => P z.1 z.2) := q.changeOriginSeries_summable_aux₁ has
  let S (k:ℕ) : ℝ≥0 := ∑' i:I k, P k i
  have hS : Summable S := (NNReal.summable_sigma.1 hp).2
  let T : ℝ≥0 := ∑' k, S k
  refine ⟨a,by exact_mod_cast ha,↑(T+1),(by positivity), (a:ℝ)⁻¹,by positivity,?_⟩
  intro x hx
  let y := x-p
  have hy : ‖y‖₊ ≤ a := by exact_mod_cast (show ‖y‖ ≤ (a:ℝ) by simpa only [Metric.mem_closedBall,dist_eq_norm] using hx)
  have hy' : (‖y‖₊:ℝ≥0∞)<r := (ENNReal.coe_le_coe.2 hy).trans_lt ((le_self_add.trans_lt haa))
  have hq' := hq.changeOrigin hy'
  have he : p+y=x := by dsimp [y]; abel
  rw [he] at hq'
  refine ⟨hq'.analyticAt,fun k=>?_⟩
  have hyq : (‖y‖₊:ℝ≥0∞)<q.radius := hy'.trans_le hq.r_le
  have hco : ‖q.changeOrigin y k‖₊*a^k ≤ T := by
    calc
      _ ≤ (∑' i:I k, ‖q (k+i.1)‖₊*‖y‖₊^i.1)*a^k := mul_le_mul_of_nonneg_right (q.nnnorm_changeOrigin_le k hyq) (by positivity)
      _ = ∑' i:I k, (‖q (k+i.1)‖₊*‖y‖₊^i.1)*a^k := (NNReal.tsum_mul_right _ _).symm
      _ ≤ S k := by
        apply Summable.tsum_le_tsum
        · intro i
          dsimp [P]
          gcongr
        · exact (q.changeOriginSeries_summable_aux₂ hyq k).mul_right _
        · exact (NNReal.summable_sigma.1 hp).1 k
      _ ≤ T := hS.le_tsum k (fun _ _ => by positivity)
  have hcore : ‖q.changeOrigin y k‖*(a:ℝ)^k ≤ (T:ℝ) := by exact_mod_cast hco
  have haq : 0<(a:ℝ)^k := by positivity
  have hcoef : ‖q.changeOrigin y k‖≤ ((T:ℝ)+1)*(a:ℝ)⁻¹^k := by
    have hh := (le_div_iff₀ haq).2 (hcore.trans (le_add_of_nonneg_right zero_le_one))
    simpa [div_eq_mul_inv,inv_pow] using hh
  exact (norm_iteratedFDeriv_series hq' k).trans ((mul_le_mul_of_nonneg_left hcoef (by positivity)).trans_eq (by push_cast; ring))

theorem succ_le_two_pow_real (n : ℕ) : (n:ℝ)+1≤2^n := by
  induction n with
  | zero => norm_num
  | succ n ih => push_cast; rw [pow_succ]; have hn : 1≤(2:ℝ)^n := one_le_pow₀ (by norm_num); linarith

omit [NormedSpace ℝ E] in
/-- A coefficient field along a Hölder function with image in a closed
analytic ball has a single factorial-geometric Hölder bound. -/
theorem analytic_coefficient_holder {f : F→G} {p : F} {R A B : ℝ}
    (hA : 0<A) (hB : 0<B)
    (hf : ∀x∈Metric.closedBall p R, AnalyticAt ℝ f x ∧ ∀k, ‖iteratedFDeriv ℝ k f x‖≤A*B^k*(k.factorial:ℝ))
    {g : E→F} {M : ℝ} (hg : HBound g M) (hrange : ∀x, g x∈Metric.closedBall p R) :
    ∃ K>0, ∃ L>0, ∀ k, HBound (fun x => iteratedFDeriv ℝ k f (g x)) (K*L^k*(k.factorial:ℝ)) := by
  let K := A*(1+B*M)
  let L := 2*B
  have hM := hg.1
  have hK : 0<K := by dsimp [K]; positivity
  have hL : 0<L := by dsimp [L]; positivity
  have hKA : A≤K := by dsimp [K]; nlinarith [mul_nonneg (mul_nonneg hA.le hB.le) hM]
  have hBL : B≤L := by dsimp [L]; linarith
  refine ⟨K,hK,L,hL,fun k=>⟨by positivity,fun x=>?_,?_⟩⟩
  · exact ((hf _ (hrange x)).2 k).trans (by gcongr)
  · intro x y
    have hdiff : ∀ z∈Metric.closedBall p R, DifferentiableAt ℝ (iteratedFDeriv ℝ k f) z := by
      intro z hz
      have hh : ContDiffAt ℝ ((k+1:ℕ):ℕ∞ω) f z := (hf z hz).1.contDiffAt
      exact hh.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self k)
    have hd : ∀ z∈Metric.closedBall p R, ‖fderiv ℝ (iteratedFDeriv ℝ k f) z‖≤A*B^(k+1)*((k+1).factorial:ℝ) := by
      intro z hz
      rw [norm_fderiv_iteratedFDeriv]
      exact (hf z hz).2 _
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hd (convex_closedBall p R) (hrange y) (hrange x)
    have hstep := (hmv.trans (mul_le_mul_of_nonneg_left (hg.2.2 x y) (by positivity)))
    refine hstep.trans ?_
    rw [pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    have hk := succ_le_two_pow_real k
    have hABM : A*B*M≤K := by dsimp [K]; nlinarith
    have hh : A*(B^k*B)*(((k:ℝ)+1)*(k.factorial:ℝ))*(M*dist x y ^ (halfHolder:ℝ)) =
         (A*B*M)*B^k*((k:ℝ)+1)*(k.factorial:ℝ)*dist x y ^ (halfHolder:ℝ) := by ring
    rw [hh]
    calc
      _ ≤ K*B^k*2^k*(k.factorial:ℝ)*dist x y ^ (halfHolder:ℝ) := by gcongr
      _ = _ := by dsimp [L]; rw [mul_pow]; ring

end TruthMines.Core.Analysis.EllipticRegularity.Analyticity
end
