module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube.Regulator
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Compact Fourier packets under real exponential transport

The unbounded multiplier is applied only to a compactly supported
Schwartz packet. The derivative is in the full Schwartz topology;
strictly negative momentum support gives decay faster than every
polynomial in that topology.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Complex Function Asymptotics
open scoped Topology ContDiff SchwartzMap FourierTransform BigOperators

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The full derivative is taken in real momentum coordinates. In
particular its bounds are on multilinear operator norms, not only on
coordinatewise values. -/
private theorem iteratedFDeriv_linear_exp_apply (v : E→L[ℝ]ℂ) (n : ℕ) (p : E)
    (u : Fin n→E) :
    iteratedFDeriv ℝ n (fun x=>Complex.exp (v x)) p u =
      Complex.exp (v p) * ∏ j, v (u j) := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    have hs : ContDiff ℝ ∞ (fun x=>Complex.exp (v x)) := v.contDiff.cexp
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ n (fun x=>Complex.exp (v x))) p :=
      (ContDiff.differentiable_iteratedFDeriv (m:=n) (WithTop.coe_lt_coe.mpr (ENat.coe_lt_top n)) hs) p
    rw [hd.iteratedFDeriv_succ_apply_left']
    simp_rw [ih _ (Fin.tail u)]
    have hE := ((v.hasFDerivAt (x:=p)).cexp.mul_const (∏ j, v (Fin.tail u j))).fderiv
    rw [hE,Fin.prod_univ_succ]
    simp only [smul_apply,smul_eq_mul,
      Fin.tail]
    ring

private theorem iteratedFDeriv_linear_exp_norm (v : E→L[ℝ]ℂ) (n : ℕ) (p : E) :
    ‖iteratedFDeriv ℝ n (fun x=>Complex.exp (v x)) p‖ ≤
      Real.exp (v p).re * ‖v‖^n := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro u
  rw [iteratedFDeriv_linear_exp_apply,norm_mul,Complex.norm_exp,norm_prod]
  calc
    _ ≤ Real.exp (v p).re * ∏ j, (‖v‖*‖u j‖) := by
      gcongr with j
      exact v.le_opNorm _
    _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_assoc]

/-- A uniform polynomial against a strictly decaying real exponential. -/
private theorem shifted_power_exp_decay {a : ℝ} (ha : 0<a) (m : ℕ) {r : ℝ} (hr : 0≤r) :
    (1+r)^m * Real.exp (-a*r) ≤ Real.exp a * (m.factorial:ℝ) / a^m := by
  have ht : 0≤ a*(1+r) := by positivity
  have h := Real.pow_div_factorial_le_exp (a*(1+r)) ht m
  have hf : 0<(m.factorial:ℝ) := by positivity
  have h' := (div_le_iff₀ hf).mp h
  rw [mul_pow] at h'
  apply (le_div_iff₀ (pow_pos ha _)).mpr
  calc
    _ = (a^m * (1+r)^m) * Real.exp (-a*r) := by ring
    _ ≤ (Real.exp (a*(1+r)) * (m.factorial:ℝ)) * Real.exp (-a*r) :=
      mul_le_mul_of_nonneg_right h' (Real.exp_nonneg _)
    _ = Real.exp a * (m.factorial:ℝ) := by
      have heq : a*(1+r)+(-a*r)=a := by ring
      rw [mul_comm _ (m.factorial:ℝ),mul_assoc,←Real.exp_add,heq,mul_comm]


private noncomputable def linearProd : (n : ℕ) → (Fin n→ℂ) → (Fin n→ℂ) → ℂ
  | 0, _, _ => 0
  | n+1, a, b => b 0*(∏ i : Fin n,a i.succ)+a 0*linearProd n (Fin.tail a) (Fin.tail b)

private theorem norm_prod_le_of_weight {n : ℕ} {a : Fin n→ℂ} {r : Fin n→ℝ} {V : ℝ}
    (ha : ∀ i, ‖a i‖≤V*r i) :
    ‖∏ i,a i‖ ≤ V^n * ∏ i,r i := by
  rw [norm_prod]
  calc
    _ ≤ ∏ i,V*r i := Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _) (fun i _=>ha i)
    _ = _ := by simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

private theorem linearProd_bounds (V : ℝ) (hV : 0≤V) (n : ℕ) :
    ∃ C D : ℝ, 0≤C ∧ 0≤D ∧
      ∀ (a b : Fin n→ℂ) (r : Fin n→ℝ) (H : ℝ), (∀ i, 0≤r i) → 0≤H → H≤1 →
      (∀ i, ‖a i‖≤V*r i) → (∀ i, ‖b i‖≤H*r i) →
      ‖linearProd n a b‖≤C*H*(∏ i,r i) ∧
      ‖(∏ i,(a i+b i))-(∏ i,a i)-linearProd n a b‖≤D*H^2*(∏ i,r i) := by
  induction n with
  | zero => exact ⟨0,0,le_rfl,le_rfl, by simp [linearProd]⟩
  | succ n ih =>
    obtain ⟨C,D,hC,hD,h⟩ := ih
    refine ⟨V^n+V*C,(V+1)*D+C,by positivity,by positivity,?_⟩
    intro a b r H hr hH hH₁ ha hb
    obtain ⟨hc,hd⟩ := h (Fin.tail a) (Fin.tail b) (Fin.tail r) H
      (fun i=>hr i.succ) hH hH₁ (fun i=>ha i.succ) (fun i=>hb i.succ)
    have hp := norm_prod_le_of_weight (r:=Fin.tail r) (fun i=>ha i.succ)
    have ha' : ‖a 0+b 0‖≤(V+1)*r 0 := by
      refine (norm_add_le _ _).trans ((add_le_add (ha 0) (hb 0)).trans ?_)
      rw [add_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hH₁ (hr 0))
    constructor
    · rw [linearProd,Fin.prod_univ_succ r]
      calc
        _ ≤ ‖b 0‖*‖∏ i : Fin n,a i.succ‖+‖a 0‖*‖linearProd n (Fin.tail a) (Fin.tail b)‖ := by
          simpa only [norm_mul] using norm_add_le (b 0*(∏ i : Fin n,a i.succ)) (a 0*linearProd n (Fin.tail a) (Fin.tail b))
        _ ≤ (H*r 0)*(V^n*∏ i : Fin n,r i.succ)+(V*r 0)*(C*H*∏ i : Fin n,r i.succ) := by
          exact add_le_add (mul_le_mul (hb 0) hp (norm_nonneg _) (mul_nonneg hH (hr 0)))
            (mul_le_mul (ha 0) hc (norm_nonneg _) (mul_nonneg hV (hr 0)))
        _ = _ := by ring
    · rw [Fin.prod_univ_succ r]
      rw [show (∏ i,(a i+b i))-(∏ i,a i)-linearProd (n+1) a b =
        (a 0+b 0)*((∏ i : Fin n,(a i.succ+b i.succ))-(∏ i : Fin n,a i.succ)-
          linearProd n (Fin.tail a) (Fin.tail b)) + b 0*linearProd n (Fin.tail a) (Fin.tail b) by
        rw [Fin.prod_univ_succ (fun i=>a i+b i),Fin.prod_univ_succ a,linearProd]; ring]
      calc
        _ ≤ ‖a 0+b 0‖*‖(∏ i : Fin n,(a i.succ+b i.succ))-(∏ i : Fin n,a i.succ)-
            linearProd n (Fin.tail a) (Fin.tail b)‖ + ‖b 0‖*‖linearProd n (Fin.tail a) (Fin.tail b)‖ := by
          simpa only [norm_mul] using (norm_add_le ((a 0+b 0)*_) (b 0*linearProd n (Fin.tail a) (Fin.tail b)))
        _ ≤ ((V+1)*r 0)*(D*H^2*(∏ i : Fin n,r i.succ))+(H*r 0)*(C*H*(∏ i : Fin n,r i.succ)) := by
          exact add_le_add (mul_le_mul ha' hd (norm_nonneg _) (mul_nonneg (by linarith) (hr 0)))
            (mul_le_mul (hb 0) hc (norm_nonneg _) (mul_nonneg hH (hr 0)))
        _ = _ := by ring


private theorem iteratedFDeriv_linear_mul_exp_apply (v h : E→L[ℝ]ℂ) (n : ℕ) (p : E)
    (u : Fin n→E) :
    iteratedFDeriv ℝ n (fun x=>h x*Complex.exp (v x)) p u =
      Complex.exp (v p) * ((h p)*(∏ j, v (u j))+linearProd n (fun i=>v (u i)) (fun i=>h (u i))) := by
  induction n generalizing p with
  | zero => simp [linearProd,mul_comm]
  | succ n ih =>
    have hs : ContDiff ℝ ∞ (fun x=>h x*Complex.exp (v x)) := h.contDiff.mul v.contDiff.cexp
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ n (fun x=>h x*Complex.exp (v x))) p :=
      (ContDiff.differentiable_iteratedFDeriv (m:=n) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n)) hs) p
    rw [hd.iteratedFDeriv_succ_apply_left']
    simp_rw [ih _ (Fin.tail u)]
    let Q : ℂ := ∏ j, v (Fin.tail u j)
    let L : ℂ := linearProd n (fun i=>v (Fin.tail u i)) (fun i=>h (Fin.tail u i))
    change (fderiv ℝ ((fun y=>Complex.exp (v y))*(fun y=>h y*Q+L)) p) (u 0)=_
    have hE := ((v.hasFDerivAt (x:=p)).cexp.mul (((h.hasFDerivAt (x:=p)).mul_const Q).add_const L)).fderiv
    rw [hE,Fin.prod_univ_succ,linearProd]
    have ea : Fin.tail (fun j=>v (u j))=(fun j=>v (u j.succ)) := rfl
    have eb : Fin.tail (fun j=>h (u j))=(fun j=>h (u j.succ)) := rfl
    rw [ea,eb]
    simp only [add_apply,smul_apply,smul_eq_mul,Fin.tail,Q,L]
    ring


private def exponentialRemainder (v h : E→L[ℝ]ℂ) (p : E) : ℂ :=
  Complex.exp ((v+h) p)-Complex.exp (v p)-h p*Complex.exp (v p)

private theorem exponentialRemainder_smooth (v h : E→L[ℝ]ℂ) :
    ContDiff ℝ ∞ (exponentialRemainder v h) := by
  unfold exponentialRemainder
  exact ((v+h).contDiff.cexp.sub v.contDiff.cexp).sub (h.contDiff.mul v.contDiff.cexp)

/-- A second-order remainder in the complex parameter in every real
momentum jet, with uniform exponential decay left over for Schwartz
seminorms. Operator norms, not separately chosen coordinate norms. -/
private theorem exponentialRemainder_jet_bound (v : E→L[ℝ]ℂ) (n : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ (h : E→L[ℝ]ℂ), ‖h‖≤1 → ∀ p : E,
      ‖iteratedFDeriv ℝ n (exponentialRemainder v h) p‖≤
        C*‖h‖^2*(1+‖p‖)^2*Real.exp ((v p).re+‖h‖*‖p‖) := by
  obtain ⟨A,B,hA,hB,hAB⟩ := linearProd_bounds ‖v‖ (norm_nonneg _) n
  refine ⟨‖v‖^n+A+B,by positivity,fun h hh p=>?_⟩
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro u
  let r := ‖p‖
  let H := ‖h‖
  let R := ∏ i, ‖u i‖
  let P : ℂ := ∏ i,v (u i)
  let L : ℂ := linearProd n (fun i=>v (u i)) (fun i=>h (u i))
  let Q : ℂ := (∏ i,(v (u i)+h (u i)))-P-L
  let X : ℝ := Real.exp (H*r)
  let t := Complex.exp (h p)
  have hr : 0≤r := norm_nonneg _
  have hH : 0≤H := norm_nonneg _
  have hR : 0≤R := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hX : 0≤X := Real.exp_nonneg _
  have hP : ‖P‖≤‖v‖^n*R := norm_prod_le_of_weight (r:=fun i=>‖u i‖) (fun i=>v.le_opNorm _)
  obtain ⟨hL,hQ⟩ := hAB (fun i=>v (u i)) (fun i=>h (u i)) (fun i=>‖u i‖) H
    (fun i=>norm_nonneg _) hH hh (fun i=>v.le_opNorm _) (fun i=>h.le_opNorm _)
  change ‖L‖≤A*H*R at hL
  change ‖Q‖≤B*H^2*R at hQ
  have hn : ‖h p‖≤H*r := h.le_opNorm p
  have hEt : Real.exp ‖h p‖≤ X := Real.exp_le_exp.mpr hn
  have ht : ‖t‖≤X := (Complex.norm_exp_le_exp_norm (h p)).trans hEt
  have ht₁ : ‖t-1‖≤(H*r)*X := by
    have he := Complex.norm_exp_sub_sum_le_norm_mul_exp (h p) 1
    have he' : ‖t-1‖≤‖h p‖*Real.exp ‖h p‖ := by simpa [t] using he
    exact he'.trans (mul_le_mul hn hEt (Real.exp_nonneg _) (mul_nonneg hH hr))
  have ht₂ : ‖t-1-h p‖≤(H*r)^2*X := by
    have he := Complex.norm_exp_sub_sum_le_norm_mul_exp (h p) 2
    have he' : ‖t-1-h p‖≤‖h p‖^2*Real.exp ‖h p‖ := by
      have e : t-1-h p = Complex.exp (h p)-(∑ j∈Finset.range 2,(h p)^j/(j.factorial:ℂ)) := by
        rw [Finset.sum_range_succ,Finset.sum_range_one]; norm_num [t]; ring
      rwa [e]
    exact he'.trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hn _) hEt (Real.exp_nonneg _) (by positivity))
  have he : iteratedFDeriv ℝ n (exponentialRemainder v h) p u =
      Complex.exp (v p)*((t-1-h p)*P+(t-1)*L+t*Q) := by
    have hs : ContDiff ℝ (n:ℕ) (fun x=>Complex.exp ((v+h) x)) := (v+h).contDiff.cexp
    have hv : ContDiff ℝ (n:ℕ) (fun x=>Complex.exp (v x)) := v.contDiff.cexp
    have hq : ContDiff ℝ (n:ℕ) (fun x=>h x*Complex.exp (v x)) := h.contDiff.mul hv
    change iteratedFDeriv ℝ n (((fun x=>Complex.exp ((v+h) x))-(fun x=>Complex.exp (v x)))-
      (fun x=>h x*Complex.exp (v x))) p u=_
    have hs' : ContDiffAt ℝ (n:ℕ) ((fun x=>Complex.exp ((v+h) x))-(fun x=>Complex.exp (v x))) p :=
      (hs.sub hv).contDiffAt
    have he1 := iteratedFDeriv_sub_apply hs' hq.contDiffAt
    have he2 := iteratedFDeriv_sub_apply (x:=p) hs.contDiffAt hv.contDiffAt
    rw [he1,he2]
    simp only [ContinuousMultilinearMap.sub_apply]
    rw [iteratedFDeriv_linear_exp_apply (v+h) n p u,iteratedFDeriv_linear_exp_apply v n p u,
      iteratedFDeriv_linear_mul_exp_apply v h n p u]
    simp only [add_apply,Complex.exp_add]
    dsimp [P,L,Q,t]
    ring
  rw [he,norm_mul,Complex.norm_exp]
  have hbnd : ‖(t-1-h p)*P+(t-1)*L+t*Q‖ ≤
      ((H*r)^2*X)*(‖v‖^n*R)+((H*r)*X)*(A*H*R)+X*(B*H^2*R) := by
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
    · rw [norm_mul,norm_mul]
      exact add_le_add (mul_le_mul ht₂ hP (norm_nonneg _) (by positivity))
        (mul_le_mul ht₁ hL (norm_nonneg _) (by positivity))
    · rw [norm_mul]
      exact mul_le_mul ht hQ (norm_nonneg _) hX
  apply (mul_le_mul_of_nonneg_left hbnd (Real.exp_nonneg _)).trans
  have hpoly : ‖v‖^n*r^2+A*r+B ≤ (‖v‖^n+A+B)*(1+r)^2 := by
    rw [add_mul,add_mul]
    have hr₂ : r^2≤(1+r)^2 := pow_le_pow_left₀ hr (by linarith) _
    have hr₁ : r≤(1+r)^2 := by nlinarith [sq_nonneg r]
    have h1 : 1≤(1+r)^2 := by nlinarith [sq_nonneg r]
    conv_lhs => rw [←mul_one B]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hr₂ (by positivity))
      (mul_le_mul_of_nonneg_left hr₁ hA)) (mul_le_mul_of_nonneg_left h1 hB)
  calc
    _ = ((‖v‖^n*r^2+A*r+B)*(H^2*Real.exp ((v p).re+H*r)))*R := by
      rw [Real.exp_add]
      dsimp [X]
      ring
    _ ≤ (((‖v‖^n+A+B)*(1+r)^2)*(H^2*Real.exp ((v p).re+H*r)))*R :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpoly (by positivity)) hR
    _ = _ := by ring


/-- In the distribution's actual test topology, the exponential
remainder after the complex-linear parameter term is quadratic.
The loss of half the exponential cone margin is uniform. -/
private theorem maskedRemainder_bound {χ : E→ℂ} (hχ : χ.HasTemperateGrowth) (v : E→L[ℝ]ℂ)
    {a : ℝ} (ha : 0<a) (b : ℝ) (hdec : ∀ p∈tsupport χ, (v p).re≤b-a*‖p‖)
    (k n : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ h : E→L[ℝ]ℂ, ‖h‖≤1 → ‖h‖≤a/2 →
      ∀ p, ‖p‖^k * ‖iteratedFDeriv ℝ n (fun x=>χ x*exponentialRemainder v h x) p‖ ≤
        C*‖h‖^2 := by
  classical
  choose m A hA using hχ.2
  choose B hB hBctrl using exponentialRemainder_jet_bound v
  let D (i : ℕ) : ℝ := (n.choose i:ℝ)*max 0 (A i)*B (n-i)*Real.exp b*
    (Real.exp (a/2)*((k+m i+2).factorial:ℝ)/(a/2)^(k+m i+2))
  have hD : ∀ i, 0≤D i := by
    intro i
    dsimp [D]
    have : 0≤B (n-i) := hB _
    positivity
  let C := ∑ i∈Finset.range (n+1),D i
  have hC : 0≤ C := Finset.sum_nonneg fun i _=>hD i
  refine ⟨C,hC,fun h hh hh' p=>?_⟩
  by_cases hp : p∈tsupport χ
  · have h_exp : Real.exp ((v p).re+‖h‖*‖p‖) ≤ Real.exp b*Real.exp (-(a/2)*‖p‖) := by
      rw [←Real.exp_add]
      apply Real.exp_le_exp.mpr
      have he := mul_le_mul_of_nonneg_right hh' (norm_nonneg p)
      linarith [hdec p hp]
    have hder := norm_iteratedFDeriv_mul_le hχ.1 (exponentialRemainder_smooth v h) p (n:=n) (by simp)
    apply (mul_le_mul_of_nonneg_left hder (by positivity)).trans
    rw [Finset.mul_sum]
    dsimp only [C]
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have hAi : ‖iteratedFDeriv ℝ i χ p‖ ≤ max 0 (A i)*(1+‖p‖)^m i :=
      (hA i p).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    have hBi : ‖iteratedFDeriv ℝ (n-i) (exponentialRemainder v h) p‖ ≤
        B (n-i)*‖h‖^2*(1+‖p‖)^2*(Real.exp b*Real.exp (-(a/2)*‖p‖)) :=
      (hBctrl (n-i) h hh p).trans (mul_le_mul_of_nonneg_left h_exp (by have := hB (n-i); positivity))
    have hr : ‖p‖^k ≤ (1+‖p‖)^k := pow_le_pow_left₀ (norm_nonneg _) (by linarith) _
    calc
      _ ≤ (1+‖p‖)^k*((n.choose i:ℝ)*(max 0 (A i)*(1+‖p‖)^m i)*
          (B (n-i)*‖h‖^2*(1+‖p‖)^2*(Real.exp b*Real.exp (-(a/2)*‖p‖)))) := by
        have := hB (n-i)
        gcongr
      _ = ((n.choose i:ℝ)*max 0 (A i)*B (n-i)*Real.exp b*‖h‖^2)*
          ((1+‖p‖)^(k+m i+2)*Real.exp (-(a/2)*‖p‖)) := by simp only [pow_add]; ring
      _ ≤ D i*‖h‖^2 := by
        have hb : 0≤(n.choose i:ℝ)*max 0 (A i)*B (n-i)*Real.exp b*‖h‖^2 := by
          have := hB (n-i); positivity
        exact (mul_le_mul_of_nonneg_left
          (shifted_power_exp_decay (show 0<a/2 by positivity) _ (norm_nonneg p)) hb).trans_eq
          (by dsimp [D]; ring)
  · have hU : ∀ᶠ x : E in 𝓝 p, x∉tsupport χ :=
      (isClosed_tsupport χ).isOpen_compl.mem_nhds hp
    have he : (fun x=>χ x*exponentialRemainder v h x)=ᶠ[𝓝 p] (fun _=>0) :=
      hU.mono fun x hx=>show χ x*exponentialRemainder v h x=0 by
        rw [image_eq_zero_of_notMem_tsupport hx,zero_mul]
    rw [(he.iteratedFDeriv (𝕜:=ℝ) n).eq_of_nhds]
    simp [iteratedFDeriv_fun_zero]
    exact mul_nonneg hC (sq_nonneg _)


/-- The first parameter derivative of an exponential packet. -/
def exponentialVariation (f : 𝓢(E,ℂ)) (d : E→L[ℝ]ℂ) : 𝓢(E,ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (d:E→ℂ) f

theorem exponentialVariation_apply (f : 𝓢(E,ℂ)) (d : E→L[ℝ]ℂ) (p : E) :
    exponentialVariation f d p=d p*f p :=
  SchwartzMap.smulLeftCLM_apply_apply d.hasTemperateGrowth f p

/-- Exponential parameter modulation of an honest compact Schwartz
packet. The unbounded multiplier is used only on its compact support. -/
def compactExp (q : 𝓢(E,ℂ)) (hq : HasCompactSupport (q:E→ℂ)) (d : E→L[ℝ]ℂ) (t : ℝ) : 𝓢(E,ℂ) :=
  hq.mul_right.toSchwartzMap (q.smooth'.mul (d.contDiff.const_smul t).cexp)

theorem compactExp_compact (q : 𝓢(E,ℂ)) (hq : HasCompactSupport (q:E→ℂ)) (d : E→L[ℝ]ℂ) (t : ℝ) :
    HasCompactSupport (compactExp q hq d t:E→ℂ) := hq.mul_right

@[simp] theorem compactExp_zero (q : 𝓢(E,ℂ)) (hq : HasCompactSupport (q:E→ℂ)) (d : E→L[ℝ]ℂ) :
    compactExp q hq d 0=q := by
  ext p
  change q p*Complex.exp ((0:ℝ) • d p)=q p
  simp

theorem compactExp_add (q : 𝓢(E,ℂ)) (hq : HasCompactSupport (q:E→ℂ)) (d : E→L[ℝ]ℂ) (s t : ℝ) :
    compactExp (compactExp q hq d s) (compactExp_compact q hq d s) d t=compactExp q hq d (s+t) := by
  ext p
  change q p*Complex.exp (s • d p)*Complex.exp (t • d p)=q p*Complex.exp ((s+t) • d p)
  simp only [add_smul,Complex.exp_add,mul_assoc]

/-- Difference quotient in the full Schwartz topology for a compact
frequency packet. In particular this permits a moving test through
the existing cutoff differentiations without a uniformity guess. -/
theorem compactExp_difference_quotient (q : 𝓢(E,ℂ)) (hq : HasCompactSupport (q:E→ℂ)) (d : E→L[ℝ]ℂ) (t : ℝ) :
    Tendsto (fun h : ℝ=> (h:ℂ)⁻¹ • (compactExp q hq d (t+h)-compactExp q hq d t -
      (h:ℂ) • exponentialVariation (compactExp q hq d t) d)) (𝓝 0) (𝓝 (0:𝓢(E,ℂ))) := by
  classical
  apply ((schwartz_withSeminorms ℂ E ℂ).tendsto_nhds _ 0).2
  rintro ⟨k,n⟩ ε hε
  obtain ⟨R,hR⟩ := (hq.isBounded.exists_norm_le)
  let v := t • d
  let b := (‖v‖+1)*R
  have hdec : ∀ p∈tsupport (q:E→ℂ), (v p).re≤b-1*‖p‖ := by
    intro p hp
    have hpR : ‖p‖≤R := hR p hp
    have he : (v p).re≤‖v‖*‖p‖ :=
      (le_trans (le_abs_self _) (Complex.abs_re_le_norm _)).trans (v.le_opNorm p)
    dsimp [b]
    have hmul := mul_le_mul_of_nonneg_left hpR (show 0≤‖v‖+1 by positivity)
    nlinarith only [he,hmul]
  obtain ⟨C,hC,hO⟩ := maskedRemainder_bound q.hasTemperateGrowth v one_pos b hdec k n
  let D := C*‖d‖^2
  have hSmall : ∀ᶠ h : ℝ in 𝓝 0, ‖h • d‖≤1 ∧ ‖h • d‖≤(1:ℝ)/2 := by
    have hc : Tendsto (fun h : ℝ=>‖h • d‖) (𝓝 0) (𝓝 (0:ℝ)) := by
      simp_rw [norm_smul]
      have hC : Tendsto (fun h : ℝ=>‖h‖) (𝓝 0) (𝓝 (0:ℝ)) := by
        simpa only [norm_zero] using continuous_norm.tendsto (0:ℝ)
      simpa only [zero_mul] using hC.mul_const ‖d‖
    exact (hc.eventually (Iio_mem_nhds (show (0:ℝ)<1/2 by norm_num))).mono fun _ h=>
      ⟨by linarith [show _ < (1:ℝ)/2 from h], le_of_lt h⟩
  have hT : Tendsto (fun h : ℝ=>D*‖h‖) (𝓝 0) (𝓝 (0:ℝ)) := by
    simpa using (continuous_norm.tendsto (0:ℝ)).const_mul D
  filter_upwards [hSmall,hT.eventually (Iio_mem_nhds hε)] with h hh hεh
  let rem := compactExp q hq d (t+h)-compactExp q hq d t -
    (h:ℂ) • exponentialVariation (compactExp q hq d t) d
  have hre : (rem:E→ℂ)=(fun p=>q p*exponentialRemainder v (h • d) p) := by
    funext p
    change q p*Complex.exp ((t+h) • d p)-q p*Complex.exp (t • d p)-
      (h:ℂ)*exponentialVariation (compactExp q hq d t) d p =
      q p*exponentialRemainder v (h • d) p
    rw [exponentialVariation_apply]
    change q p*Complex.exp ((t+h) • d p)-q p*Complex.exp (t • d p)-
      (h:ℂ)*(d p*(q p*Complex.exp (t • d p))) =
      q p*exponentialRemainder v (h • d) p
    simp only [exponentialRemainder,v,add_smul,add_apply,Complex.exp_add,smul_apply,Complex.real_smul]
    ring
  have hB : SchwartzMap.seminorm ℂ k n rem≤C*‖h • d‖^2 := by
    refine SchwartzMap.seminorm_le_bound ℂ k n rem (mul_nonneg hC (sq_nonneg _)) fun p=>?_
    rw [hre]
    exact hO (h • d) hh.1 hh.2 p
  change SchwartzMap.seminorm ℂ k n ((h:ℂ)⁻¹ • rem-0)<ε
  rw [sub_zero,map_smul_eq_mul]
  by_cases h0 : h=0
  · simp [h0,hε]
  · have he : ‖((h:ℂ)⁻¹)‖* (C*‖h • d‖^2) = D*‖h‖ := by
      rw [norm_inv,Complex.norm_real,norm_smul,mul_pow]
      have hn : ‖h‖≠0 := norm_ne_zero_iff.mpr h0
      dsimp [D]
      field_simp [hn]
    exact ((mul_le_mul_of_nonneg_left hB (norm_nonneg _)).trans_eq he).trans_lt hεh


theorem compactExp_continuousAt (q : 𝓢(E,ℂ)) (hq : HasCompactSupport (q:E→ℂ))
    (d : E→L[ℝ]ℂ) (t : ℝ) : ContinuousAt (compactExp q hq d) t := by
  let U (h : ℝ) := (h:ℂ)⁻¹ • (compactExp q hq d (t+h)-compactExp q hq d t-
    (h:ℂ) • exponentialVariation (compactExp q hq d t) d)
  let g := exponentialVariation (compactExp q hq d t) d
  have hu : Tendsto U (𝓝 0) (𝓝 0) := compactExp_difference_quotient q hq d t
  have hh : Tendsto (fun h : ℝ=>(h:ℂ)) (𝓝 0) (𝓝 (0:ℂ)) := by
    simpa only [ofReal_zero] using Complex.continuous_ofReal.tendsto (0:ℝ)
  have hlim : Tendsto (fun h : ℝ=>(h:ℂ) • (U h+g)) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul] using hh.smul (hu.add tendsto_const_nhds)
  have H : Tendsto (fun h : ℝ=>compactExp q hq d (t+h)-compactExp q hq d t) (𝓝 0) (𝓝 0) := by
    apply hlim.congr
    intro h
    by_cases h0 : h=0
    · simp [h0]
    · have hc : (h:ℂ)≠0 := Complex.ofReal_ne_zero.mpr h0
      change (h:ℂ) • ((h:ℂ)⁻¹ • (compactExp q hq d (t+h)-compactExp q hq d t-(h:ℂ) • g)+g)=_
      rw [smul_add,smul_smul,mul_inv_cancel₀ hc,one_smul,sub_add_cancel]
  have hsub : Tendsto (fun s : ℝ=>s-t) (𝓝 t) (𝓝 0) := by
    have hsc : Continuous (fun s : ℝ=>s-t) := continuous_id.sub continuous_const
    simpa only [sub_self] using hsc.tendsto t
  let f := compactExp q hq d t
  have hconst : Tendsto (fun _ : ℝ=>f) (𝓝 t) (𝓝 f) := tendsto_const_nhds
  simpa only [ContinuousAt,Function.comp_def,show ∀ s : ℝ,t+(s-t)=s from fun s=>by ring, f,
    sub_add_cancel,zero_add] using (H.comp hsub).add hconst

private theorem compactExp_seminorm_decay_bound (g : 𝓢(E,ℂ))
    (hg : HasCompactSupport (g:E→ℂ)) (d : E→L[ℝ]ℂ) {δ : ℝ} (hδ : 0<δ)
    (hneg : ∀ p∈tsupport (g:E→ℂ), (d p).re≤-δ) (a n : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ t≥(1:ℝ),
      SchwartzMap.seminorm ℂ a n (compactExp g hg d t) ≤ C*t^n*Real.exp (-δ*t) := by
  let A (i : ℕ) : ℝ := (n.choose i:ℝ)*SchwartzMap.seminorm ℂ a i g*‖d‖^(n-i)
  let C := ∑ i∈Finset.range (n+1), A i
  have hA (i : ℕ) : 0≤A i := by dsimp [A]; positivity
  have hC : 0≤C := Finset.sum_nonneg fun i _=>hA i
  refine ⟨C,hC,fun t ht=>?_⟩
  have ht0 : 0≤t := zero_le_one.trans ht
  apply SchwartzMap.seminorm_le_bound ℂ _ _ _ (by positivity)
  intro p
  have he : (compactExp g hg d t:E→ℂ) = fun x=>g x*Complex.exp ((t • d) x) := by
    funext x
    rfl
  rw [he]
  by_cases hp : p∈tsupport (g:E→ℂ)
  · have hder := norm_iteratedFDeriv_mul_le g.smooth' ((t • d).contDiff.cexp) p (n:=n) (by simp)
    refine (mul_le_mul_of_nonneg_left hder (by positivity)).trans ?_
    rw [Finset.mul_sum]
    dsimp only [C]
    rw [Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have hExpo : Real.exp ((t • d) p).re≤Real.exp (-δ*t) := by
      apply Real.exp_le_exp.mpr
      change (t • d p).re≤_
      rw [Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      nlinarith [mul_le_mul_of_nonneg_left (hneg p hp) ht0]
    have hNorm : ‖t • d‖ = t*‖d‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht0]
    have hD := iteratedFDeriv_linear_exp_norm (t • d) (n-i) p
    have hD' : ‖iteratedFDeriv ℝ (n-i) (fun x=>Complex.exp ((t • d) x)) p‖ ≤
        Real.exp (-δ*t)*(t*‖d‖)^(n-i) := by
      rw [←hNorm]
      exact hD.trans (mul_le_mul_of_nonneg_right hExpo (by positivity))
    have hpow : t^(n-i)≤t^n := pow_le_pow_right₀ ht (Nat.sub_le _ _)
    have hpoint := SchwartzMap.le_seminorm ℂ a i g p
    calc
      _ = (n.choose i:ℝ)*(‖p‖^a*‖iteratedFDeriv ℝ i g.toFun p‖)*
          ‖iteratedFDeriv ℝ (n-i) (fun x=>Complex.exp ((t • d) x)) p‖ := by ring
      _ ≤ (n.choose i:ℝ)*SchwartzMap.seminorm ℂ a i g*
          (Real.exp (-δ*t)*(t*‖d‖)^(n-i)) := by gcongr; exact hpoint
      _ = A i*t^(n-i)*Real.exp (-δ*t) := by dsimp [A]; rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (hA i)) (Real.exp_nonneg _)
  · have hU : ∀ᶠ x : E in 𝓝 p, x∉tsupport (g:E→ℂ) :=
      (isClosed_tsupport _).isOpen_compl.mem_nhds hp
    have he' : (fun x=>g x*Complex.exp ((t • d) x))=ᶠ[𝓝 p] (fun _=>0) :=
      hU.mono fun x hx=>show g x*Complex.exp ((t • d) x)=0 by
        rw [image_eq_zero_of_notMem_tsupport hx,zero_mul]
    rw [(he'.iteratedFDeriv (𝕜:=ℝ) n).eq_of_nhds]
    simp [iteratedFDeriv_fun_zero]
    positivity

/-- A packet in a strict negative exponent region converges to zero
faster than every polynomial in the actual Schwartz topology. -/
theorem compactExp_pow_atTop_zero (g : 𝓢(E,ℂ))
    (hg : HasCompactSupport (g:E→ℂ)) (d : E→L[ℝ]ℂ) {δ : ℝ} (hδ : 0<δ)
    (hneg : ∀ p∈tsupport (g:E→ℂ), (d p).re≤-δ) (M : ℕ) :
    Tendsto (fun t : ℝ => ((t:ℂ)^M) • compactExp g hg d t) atTop (𝓝 0) := by
  apply ((schwartz_withSeminorms ℂ E ℂ).tendsto_nhds _ 0).2
  rintro ⟨a,n⟩ ε hε
  obtain ⟨C,hC,hB⟩ := compactExp_seminorm_decay_bound g hg d hδ hneg a n
  have hT : Tendsto (fun t : ℝ => C*t^(M+n)*Real.exp (-δ*t)) atTop (𝓝 0) := by
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((M+n:ℕ):ℝ) δ hδ
    have h' : Tendsto (fun t : ℝ => t^(M+n)*Real.exp (-δ*t)) atTop (𝓝 0) := by
      simpa only [Real.rpow_natCast] using h
    simpa only [mul_zero,mul_assoc] using h'.const_mul C
  filter_upwards [eventually_ge_atTop (1:ℝ), hT.eventually (Iio_mem_nhds hε)] with t ht hεt
  change SchwartzMap.seminorm ℂ a n (((t:ℂ)^M) • compactExp g hg d t-0) < ε
  rw [sub_zero,map_smul_eq_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (zero_le_one.trans ht)]
  refine ((mul_le_mul_of_nonneg_left (hB t ht) (by positivity : 0≤t^M)).trans_eq ?_).trans_lt hεt
  rw [pow_add]
  ring

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube
