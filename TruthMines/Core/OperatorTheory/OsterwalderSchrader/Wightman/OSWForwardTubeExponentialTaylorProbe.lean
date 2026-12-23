import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeMaskedExponentialProbe

noncomputable section
open Filter Set Complex
open scoped ContDiff SchwartzMap BigOperators Topology

namespace OSWForwardTubeExponentialTaylor
open OSWForwardTubeExponentialJets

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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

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


def exponentialRemainder (v h : E→L[ℝ]ℂ) (p : E) : ℂ :=
  Complex.exp ((v+h) p)-Complex.exp (v p)-h p*Complex.exp (v p)

theorem exponentialRemainder_smooth (v h : E→L[ℝ]ℂ) :
    ContDiff ℝ ∞ (exponentialRemainder v h) := by
  unfold exponentialRemainder
  exact ((v+h).contDiff.cexp.sub v.contDiff.cexp).sub (h.contDiff.mul v.contDiff.cexp)

/-- A second-order remainder in the complex parameter in every real
momentum jet, with uniform exponential decay left over for Schwartz
seminorms. Operator norms, not separately chosen coordinate norms. -/
theorem exponentialRemainder_jet_bound (v : E→L[ℝ]ℂ) (n : ℕ) :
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

#print axioms exponentialRemainder_jet_bound
#print axioms iteratedFDeriv_linear_mul_exp_apply
#print axioms linearProd_bounds
end OSWForwardTubeExponentialTaylor
