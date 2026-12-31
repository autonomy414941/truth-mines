/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Cauchy majorants for the semilinear elliptic recurrence

The cutoff-derivative argument reduces to a scalar recurrence of Bell
polynomials. Instead of an implicit analytic ODE, the lower-order
semilinear recurrence is dominated by the explicit analytic small root
of a quadratic equation for a generating function.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open scoped Nat Topology NNReal ContDiff
open Filter Finset Function
namespace TruthMines.Core.Analysis.EllipticRegularity.Analyticity

/-- The nonnegative Faà di Bruno majorant, using the very same native
ordered partitions as the chain rule. -/
def bellMajorant (A B : ℝ) (m : ℕ→ℝ) (n : ℕ) : ℝ :=
  ∑ c : OrderedFinpartition n,
    A * B^c.length * (c.length.factorial:ℝ) * ∏ j, m (c.partSize j)

theorem bellMajorant_nonneg {A B : ℝ} (hA : 0≤A) (hB : 0≤B) {m : ℕ→ℝ} {n : ℕ}
    (hm : ∀ j≤n, 0≤m j) : 0≤bellMajorant A B m n := by
  unfold bellMajorant
  apply Finset.sum_nonneg
  intro c _
  exact mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => hm _ (c.partSize_le j))

theorem bellMajorant_mono {A B : ℝ} (hA : 0≤A) (hB : 0≤B) {m a : ℕ→ℝ} {n : ℕ}
    (hm : ∀ j≤n, 0≤m j) (hle : ∀ j≤n, m j≤a j) :
    bellMajorant A B m n≤bellMajorant A B a n := by
  unfold bellMajorant
  apply Finset.sum_le_sum
  intro c _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.prod_le_prod₀
  · intro j _
    exact hm _ (c.partSize_le j)
  · intro j _
    exact hle _ (c.partSize_le j)

private def geometricProfile (A B M : ℝ) (x : ℝ) : ℝ := A * (1-B*(x-M))⁻¹

private theorem geometricProfile_analytic (A B M : ℝ) : AnalyticAt ℝ (geometricProfile A B M) M := by
  have h : AnalyticAt ℝ (fun x : ℝ => 1-B*(x-M)) M := by fun_prop
  exact analyticAt_const.mul (h.inv (by simp))

private theorem geometricProfile_deriv (A B M : ℝ) (k : ℕ) :
    iteratedDeriv k (geometricProfile A B M) M = A*B^k*(k.factorial:ℝ) := by
  have h : geometricProfile A B M = fun x => A*((-B)*x+(1+B*M))⁻¹ := by
    funext x
    unfold geometricProfile
    congr 2
    ring
  rw [h,iteratedDeriv_const_mul_field,iteratedDeriv_eq_iterate,iter_deriv_inv_linear]
  have he : -B*M+(1+B*M)=1 := by ring
  dsimp only
  rw [he,one_zpow, mul_one,neg_pow]
  calc
    _ = A*(((-1:ℝ)^k)^2*(k.factorial:ℝ)*B^k) := by ring
    _ = _ := by
      have hs : ((-1:ℝ)^k)^2=1 := by rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num
      rw [hs]; ring

private theorem geometricProfile_comp (A B M : ℝ) {w : ℝ→ℝ}
    (hw : AnalyticAt ℝ w 0) (h0 : w 0=M) (n : ℕ) :
    iteratedDeriv n (geometricProfile A B M ∘ w) 0 =
      bellMajorant A B (fun j => iteratedDeriv j w 0) n := by
  have hg : AnalyticAt ℝ (geometricProfile A B M) (w 0) := by rw [h0]; exact geometricProfile_analytic A B M
  rw [iteratedDeriv_scomp_eq_sum_orderedFinpartition (n:=∞)
      hg.contDiffAt hw.contDiffAt (by simp)]
  unfold bellMajorant
  apply Finset.sum_congr rfl
  intro c _
  rw [h0,geometricProfile_deriv,smul_eq_mul]
  ring

/-- The derivatives at zero of multiplication by a monomial. -/
private theorem iteratedDeriv_monomial_mul {w : ℝ→ℝ} (hw : AnalyticAt ℝ w 0) (m n : ℕ) :
    iteratedDeriv n (fun t => t^m*w t) 0 =
      if m≤n then (n.choose m:ℝ)*(m.factorial:ℝ)*iteratedDeriv (n-m) w 0 else 0 := by
  change iteratedDeriv n ((fun t:ℝ => t^m)*w) 0 = _
  have hp : ContDiffAt ℝ (n:ℕ∞ω) (fun t:ℝ=>t^m) 0 := by fun_prop
  rw [iteratedDeriv_mul hp (hw.contDiffAt)]
  simp only [iteratedDeriv_fun_pow_zero]
  by_cases h : m≤n
  · rw [ite_eq_left h,Finset.sum_eq_single m]
    · simp
    · intro b _ hb
      simp [hb]
    · intro hm
      exact False.elim (hm (Finset.mem_range.mpr (Nat.lt_succ_of_le h)))
  · rw [ite_eq_right h,Finset.sum_eq_zero]
    intro b hb
    have hn : b≤n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have hb' : b≠m := by omega
    simp [hb']

/-- Existence of a real analytic scalar majorant satisfying the exact
lower-order algebraic generating-function identity near zero. -/
private theorem analyticMajorant_exists (A B C M : ℝ) :
    ∃ w : ℝ→ℝ, AnalyticAt ℝ w 0 ∧ w 0=M ∧
      w =ᶠ[𝓝 (0:ℝ)] (fun t => M+C*t*(geometricProfile A B M (w t)+w t+t*w t)) := by
  let a (t:ℝ) := 1-C*t*(1+t)
  let d (t:ℝ) := C*t*(1+t)*M
  let e (t:ℝ) := C*t*A
  let b (t:ℝ) := a t+B*d t
  let D (t:ℝ) := b t^2-4*a t*B*(d t+e t)
  let s (t:ℝ) := Real.exp ((1/2:ℝ)*Real.log (D t))
  let v (t:ℝ) := 2*(d t+e t)/(b t+s t)
  let w (t:ℝ) := M+v t
  have ha : AnalyticAt ℝ a 0 := by dsimp [a]; fun_prop
  have hd : AnalyticAt ℝ d 0 := by dsimp [d]; fun_prop
  have he : AnalyticAt ℝ e 0 := by dsimp [e]; fun_prop
  have hb : AnalyticAt ℝ b 0 := by dsimp [b]; fun_prop
  have hD : AnalyticAt ℝ D 0 := by dsimp [D]; fun_prop
  have hD0 : D 0=1 := by simp [D,b,a,d,e]
  have hs : AnalyticAt ℝ s 0 := by
    exact analyticAt_rexp.comp (analyticAt_const.mul ((analyticAt_log (by rw [hD0]; norm_num)).comp hD))
  have hb0 : b 0=1 := by simp [b,a,d]
  have hs0 : s 0=1 := by simp [s,hD0]
  have hv : AnalyticAt ℝ v 0 := (analyticAt_const.mul (hd.add he)).div (hb.add hs) (by rw [hb0,hs0]; norm_num)
  have hv0 : v 0=0 := by simp [v,d,e,hb0,hs0]
  have hw : AnalyticAt ℝ w 0 := analyticAt_const.add hv
  refine ⟨w,hw,by simp [w,hv0],?_⟩
  have hD0p : 0<D 0 := by rw [hD0]; norm_num
  have hpos : ∀ᶠ t in 𝓝 (0:ℝ), 0<D t := hD.continuousAt.eventually (lt_mem_nhds hD0p)
  have hden : ∀ᶠ t in 𝓝 (0:ℝ), b t+s t≠0 := (hb.add hs).continuousAt.eventually
    (isOpen_ne.mem_nhds (by change b 0+s 0≠0; rw [hb0,hs0]; norm_num))
  have hbv : AnalyticAt ℝ (fun t => 1-B*v t) 0 := by fun_prop
  have hden2 : ∀ᶠ t in 𝓝 (0:ℝ), 1-B*v t≠0 := hbv.continuousAt.eventually
    (isOpen_ne.mem_nhds (by change 1-B*v 0≠0; rw [hv0]; simp))
  filter_upwards [hpos,hden,hden2] with t hpt hdt hvnt
  have hs2 : (s t)^2=D t := by
    unfold s
    rw [← Real.exp_nat_mul]
    have hex : (2:ℝ)*((1/2:ℝ)*Real.log (D t))=Real.log (D t) := by ring
    norm_num only [Nat.cast_ofNat]
    rw [hex,Real.exp_log hpt]
  have hmul : v t*(b t+s t)=2*(d t+e t) := (div_mul_cancel₀ _ hdt)
  have hquad : a t*B*v t^2-b t*v t+d t+e t=0 := by
    have hz : (a t*B*v t^2-b t*v t+d t+e t)*(b t+s t)^2=0 := by
      have hcalc : (a t*B*v t^2-b t*v t+d t+e t)*(b t+s t)^2 =
          a t*B*(v t*(b t+s t))^2-b t*(v t*(b t+s t))*(b t+s t)+(d t+e t)*(b t+s t)^2 := by ring
      rw [hcalc,hmul]
      nlinarith [congrArg (fun u => u*(d t+e t)) (show (s t)^2 = b t^2-4*a t*B*(d t+e t) from hs2)]
    exact (mul_eq_zero.mp hz).resolve_right (pow_ne_zero _ hdt)
  have hq : (a t*v t-d t)*(1-B*v t)=e t := by
    unfold b at hquad
    linarith [hquad]
  change M+v t=M+C*t*(A*(1-B*((M+v t)-M))⁻¹+(M+v t)+t*(M+v t))
  rw [show M+v t-M=v t by ring]
  have hq' : a t*v t-d t=e t*(1-B*v t)⁻¹ := by
    rw [← div_eq_mul_inv,eq_div_iff hvnt]
    exact hq
  unfold a d e at hq'
  nlinarith [hq']

private theorem iteratedDeriv_linear_mul {w : ℝ→ℝ} (hw : AnalyticAt ℝ w 0) (n : ℕ) :
    iteratedDeriv (n+1) (fun t => t*w t) 0 = (n+1:ℕ)*iteratedDeriv n w 0 := by
  simpa [pow_one,Nat.choose_one_right] using iteratedDeriv_monomial_mul hw 1 (n+1)

private theorem iteratedDeriv_quadratic_mul {w : ℝ→ℝ} (hw : AnalyticAt ℝ w 0) (n : ℕ) :
    iteratedDeriv (n+1) (fun t => t^2*w t) 0 = (n+1:ℕ)*(n:ℝ)*iteratedDeriv (n-1) w 0 := by
  have h : (fun t => t^2*w t) = fun t => t*(t*w t) := by funext t; ring
  have htw : AnalyticAt ℝ (fun t => t*w t) 0 := analyticAt_id.mul hw
  rw [h,iteratedDeriv_linear_mul htw n]
  cases n with
  | zero => simp
  | succ n => rw [iteratedDeriv_linear_mul hw n]; push_cast; ring

private theorem analyticMajorant_rec {A B C M : ℝ} {w : ℝ→ℝ}
    (hw : AnalyticAt ℝ w 0) (h0 : w 0=M)
    (heq : w =ᶠ[𝓝 (0:ℝ)] (fun t => M+C*t*(geometricProfile A B M (w t)+w t+t*w t))) (n : ℕ) :
    iteratedDeriv (n+1) w 0 = C*(n+1:ℕ)*
      (bellMajorant A B (fun j => iteratedDeriv j w 0) n+iteratedDeriv n w 0+(n:ℝ)*iteratedDeriv (n-1) w 0) := by
  let g := geometricProfile A B M ∘ w
  have hg : AnalyticAt ℝ g 0 := by
    apply AnalyticAt.comp _ hw
    rw [h0]
    exact geometricProfile_analytic A B M
  have h1 : AnalyticAt ℝ (fun t => t*g t) 0 := analyticAt_id.mul hg
  have h2 : AnalyticAt ℝ (fun t => t*w t) 0 := analyticAt_id.mul hw
  have h3 : AnalyticAt ℝ (fun t => t^2*w t) 0 := (analyticAt_id.pow 2).mul hw
  have he : w =ᶠ[𝓝 (0:ℝ)] (fun t => M+C*(t*g t+t*w t+t^2*w t)) := by
    filter_upwards [heq] with t ht
    dsimp [g,Function.comp_apply]
    calc
      w t = M+C*t*(geometricProfile A B M (w t)+w t+t*w t) := ht
      _ = _ := by ring
  rw [he.iteratedDeriv_eq (n+1),iteratedDeriv_const_add (by omega : 0<n+1),iteratedDeriv_const_mul_field]
  have h1' : ContDiffAt ℝ ((n+1:ℕ):ℕ∞ω) (fun t=>t*g t) 0 := h1.contDiffAt
  have h2' : ContDiffAt ℝ ((n+1:ℕ):ℕ∞ω) (fun t=>t*w t) 0 := h2.contDiffAt
  have h3' : ContDiffAt ℝ ((n+1:ℕ):ℕ∞ω) (fun t=>t^2*w t) 0 := h3.contDiffAt
  have h12' : ContDiffAt ℝ ((n+1:ℕ):ℕ∞ω) (fun t=>t*g t+t*w t) 0 := h1'.add h2'
  have h12 : iteratedDeriv (n+1) (fun t=>t*g t+t*w t) 0 =
      iteratedDeriv (n+1) (fun t=>t*g t) 0+iteratedDeriv (n+1) (fun t=>t*w t) 0 := by
    have hh : (fun t=>t*g t+t*w t) = (fun t=>t*g t)+(fun t=>t*w t) := by
      funext t
      rw [Pi.add_apply]
    rw [hh]
    exact iteratedDeriv_add h1' h2' 
  have h123 : iteratedDeriv (n+1) (fun t=>t*g t+t*w t+t^2*w t) 0 =
      iteratedDeriv (n+1) (fun t=>t*g t+t*w t) 0+iteratedDeriv (n+1) (fun t=>t^2*w t) 0 := by
    have hh : (fun t=>t*g t+t*w t+t^2*w t) = (fun t=>t*g t+t*w t)+(fun t=>t^2*w t) := by
      funext t
      rw [Pi.add_apply]
    rw [hh]
    exact iteratedDeriv_add h12' h3' 
  rw [h123,h12]
  rw [iteratedDeriv_linear_mul hg,iteratedDeriv_linear_mul hw,iteratedDeriv_quadratic_mul hw]
  dsimp [g]
  rw [geometricProfile_comp A B M hw h0]
  ring

/-- At the center of an analytic germ, the actual scalar derivatives
have a uniform factorial-geometric bound. -/
theorem analytic_scalar_deriv_factorial {w : ℝ→ℝ} (hw : AnalyticAt ℝ w 0) :
    ∃ K>0, ∃ D>0, ∀ n, ‖iteratedDeriv n w 0‖≤K*D^n*(n.factorial:ℝ) := by
  obtain ⟨p,r,hp⟩ := hw
  obtain ⟨s,hs0,hsr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp.r_pos
  have hs : 0<s := by exact_mod_cast hs0
  obtain ⟨K,hK,hcoeff⟩ := p.norm_le_div_pow_of_pos_of_lt_radius hs (hsr.trans_le hp.r_le)
  refine ⟨K,hK,(s:ℝ)⁻¹,by positivity,fun n=>?_⟩
  change ‖iteratedFDeriv ℝ n w 0 (fun _=>1)‖≤_
  rw [hp.iteratedFDeriv_eq_sum_of_completeSpace]
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin n), ‖p n (fun _=>1)‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), ‖p n‖ := by
      apply Finset.sum_le_sum
      intro σ _
      simp
    _ = (n.factorial:ℝ)*‖p n‖ := by simp [nsmul_eq_mul,Fintype.card_perm]
    _ ≤ (n.factorial:ℝ)*(K/(s:ℝ)^n) := mul_le_mul_of_nonneg_left (hcoeff n) (by positivity)
    _ = _ := by rw [inv_pow,div_eq_mul_inv]; ring

/-- A nonnegative factorial-bounded majorant for every lower-order
semilinear cutoff recurrence. Its recurrence follows from the actual
analytic generating function and the native Faà di Bruno identity. -/
theorem exists_ellipticMajorant {A B C M : ℝ} (hA : 0≤A) (hB : 0≤B) (hC : 0≤C) (hM : 0≤M) :
    ∃ a : ℕ→ℝ, a 0=M ∧ (∀ n, 0≤a n) ∧
      (∀ n, a (n+1)=C*(n+1:ℕ)*(bellMajorant A B a n+a n+(n:ℝ)*a (n-1))) ∧
      ∃ K>0, ∃ D>0, ∀ n, a n≤K*D^n*(n.factorial:ℝ) := by
  obtain ⟨w,hw,h0,heq⟩ := analyticMajorant_exists A B C M
  let a (n:ℕ) := iteratedDeriv n w 0
  have ha0 : a 0=M := by simpa [a] using h0
  have hrec n : a (n+1)=C*(n+1:ℕ)*(bellMajorant A B a n+a n+(n:ℝ)*a (n-1)) :=
    analyticMajorant_rec hw h0 heq n
  have ha (n:ℕ) : 0≤a n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => simpa [ha0] using hM
      | succ n =>
        rw [hrec]
        have hb := bellMajorant_nonneg hA hB (m:=a) (n:=n) (fun j hj=>ih j (by omega))
        have h1 := ih n (by omega)
        have h2 := ih (n-1) (by omega)
        positivity
  obtain ⟨K,hK,D,hD,h⟩ := analytic_scalar_deriv_factorial hw
  exact ⟨a,ha0,ha,hrec,K,hK,D,hD,fun n=>(le_abs_self _).trans (by simpa [a,Real.norm_eq_abs] using h n)⟩

end TruthMines.Core.Analysis.EllipticRegularity.Analyticity
end
