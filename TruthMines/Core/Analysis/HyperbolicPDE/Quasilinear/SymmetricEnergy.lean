module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Exact cancellation of the symmetric principal energy on a noncompact spatial slice
-/
@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ENNReal
namespace TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear

variable {E V:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Integration by parts for a symmetric spatial coefficient eliminates the derivative of the
transported finite-energy field. -/
theorem symmetric_transport_work (e:E) (A:E→V→L[ℝ]V) (u:E→V)
    (sym : ∀ x, (A x).toLinearMap.IsSymmetric) (aD:Differentiable ℝ A) (uD:Differentiable ℝ u)
    (aInf:MemLp A ⊤ (volume:Measure E))
    (daInf:MemLp (fun x=>fderiv ℝ A x e) ⊤ (volume:Measure E))
    (u2:MemLp u 2 (volume:Measure E)) (du2:MemLp (fun x=>fderiv ℝ u x e) 2 (volume:Measure E)) :
    2*(∫ x, ⟪u x,A x (fderiv ℝ u x e)⟫_ℝ) =
      -(∫ x, ⟪u x,(fderiv ℝ A x e) (u x)⟫_ℝ) := by
  let Au := fun x => A x (u x)
  let Du := fun x => fderiv ℝ u x e
  let Q := fun x => (fderiv ℝ A x e) (u x)
  let P := fun x => A x (Du x)
  have action {C:E→V→L[ℝ]V} {w:E→V} (hc:MemLp C ⊤ (volume:Measure E))
      (hw:MemLp w 2 (volume:Measure E)) : MemLp (fun x=>C x (w x)) 2 (volume:Measure E) :=
    (ContinuousLinearMap.id ℝ (V→L[ℝ]V)).memLp_of_bilin 2 hc hw
  have pair {f g:E→V} (hf:MemLp f 2 (volume:Measure E)) (hg:MemLp g 2 (volume:Measure E)) :
      Integrable (fun x=>⟪f x,g x⟫_ℝ) (volume:Measure E) :=
    memLp_one_iff_integrable.1 ((innerSL ℝ (E:=V)).memLp_of_bilin 1 hf hg)
  have b2 : MemLp Au 2 (volume:Measure E) := action aInf u2
  have q2 : MemLp Q 2 (volume:Measure E) := action daInf u2
  have p2 : MemLp P 2 (volume:Measure E) := action aInf du2
  have dAu (x:E) : fderiv ℝ Au x e = P x+Q x := by
    rw [show fderiv ℝ Au x=(A x).comp (fderiv ℝ u x)+(fderiv ℝ A x).flip (u x) from fderiv_clm_apply (aD x) (uD x)]
    rfl
  have d2 : MemLp (fun x=>fderiv ℝ Au x e) 2 (volume:Measure E) := by
    simpa only [dAu,Pi.add_def] using (p2.add q2)
  have ibp := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (B:=(innerSL ℝ (E:=V))) (μ:=(volume:Measure E)) (v:=e) (f:=Au) (g:=u)
    (pair d2 u2) (pair b2 du2) (pair b2 u2)
    (fun x _=>(aD x).clm_apply (uD x)) (fun x _=>uD x)
  have left (x:E) : ⟪Au x,Du x⟫_ℝ=⟪u x,P x⟫_ℝ := sym x (u x) (Du x)
  have right (x:E) : ⟪fderiv ℝ Au x e,u x⟫_ℝ=⟪u x,P x⟫_ℝ+⟪u x,Q x⟫_ℝ := by
    rw [dAu,real_inner_comm,inner_add_right]
  change (∫ x, ⟪Au x,Du x⟫_ℝ) = -(∫ x,⟪fderiv ℝ Au x e,u x⟫_ℝ) at ibp
  simp only [left,right] at ibp
  rw [integral_add (pair u2 p2) (pair u2 q2)] at ibp
  change 2*(∫ x,⟪u x,P x⟫_ℝ) = -(∫ x,⟪u x,Q x⟫_ℝ)
  linarith
/-- Directional work costs at most half the essential bound on the coefficient derivative. -/
theorem symmetric_transport_bound (e:E) (A:E→V→L[ℝ]V) (u:E→V) (K:ℝ)
    (sym : ∀ x, (A x).toLinearMap.IsSymmetric) (aD:Differentiable ℝ A) (uD:Differentiable ℝ u)
    (aInf:MemLp A ⊤ (volume:Measure E))
    (daInf:MemLp (fun x=>fderiv ℝ A x e) ⊤ (volume:Measure E))
    (u2:MemLp u 2 (volume:Measure E)) (du2:MemLp (fun x=>fderiv ℝ u x e) 2 (volume:Measure E))
    (bound:∀ᵐ x ∂(volume:Measure E),‖fderiv ℝ A x e‖≤K) :
    |∫ x, ⟪u x,A x (fderiv ℝ u x e)⟫_ℝ| ≤ K/2 * ∫ x, ‖u x‖^2 := by
  let T:=fun x=>fderiv ℝ A x e
  have b : MemLp (fun x=>T x (u x)) 2 (volume:Measure E) :=
    (ContinuousLinearMap.id ℝ (V→L[ℝ]V)).memLp_of_bilin 2 daInf u2
  have ip : Integrable (fun x=>⟪u x,T x (u x)⟫_ℝ) (volume:Measure E) :=
    memLp_one_iff_integrable.1 ((innerSL ℝ (E:=V)).memLp_of_bilin 1 u2 b)
  have sqi := (memLp_two_iff_integrable_sq_norm u2.aestronglyMeasurable).1 u2
  have est : |∫ x,⟪u x,T x (u x)⟫_ℝ|≤ K*(∫ x,‖u x‖^2) := calc
    _ ≤ ∫ x, |⟪u x,T x (u x)⟫_ℝ| := abs_integral_le_integral_abs
    _ ≤ ∫ x, K*‖u x‖^2 := by
      apply integral_mono_ae ip.abs (sqi.const_mul K)
      filter_upwards [bound] with x hx
      have hop := (T x).le_opNorm (u x)
      have pair := abs_real_inner_le_norm (u x) (T x (u x))
      calc
        _ ≤ ‖u x‖ * (‖T x‖*‖u x‖) := pair.trans (mul_le_mul_of_nonneg_left hop (norm_nonneg _))
        _ ≤ K*‖u x‖^2 := by
          rw [show ‖u x‖*(‖T x‖*‖u x‖)=‖T x‖*‖u x‖^2 by ring]
          exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
    _ = _ := integral_const_mul _ _
  have heq:=congrArg abs (symmetric_transport_work e A u sym aD uD aInf daInf u2 du2)
  change |2*(∫ x,⟪u x,A x (fderiv ℝ u x e)⟫_ℝ)|=|-(∫ x,⟪u x,T x (u x)⟫_ℝ)| at heq
  rw [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)] at heq
  linarith

/-- Physical energy rate for `U' = ∑ j, J (Aⱼ ∂ⱼ (J U)) + f`: self-adjointness moves the outer
contraction to the test field. -/
theorem friedrichs_energy_rate {ι : Type*} [Fintype ι] (e : ι → E)
    (J : Lp V 2 (volume:Measure E) →L[ℝ] Lp V 2 (volume:Measure E))
    (symJ : ∀ a b, ⟪J a,b⟫_ℝ=⟪a,J b⟫_ℝ) (contrJ : ∀ a, ‖J a‖≤‖a‖)
    (A : ι → E → V →L[ℝ] V) (symA : ∀ j x, (A j x).toLinearMap.IsSymmetric)
    (ad : ∀ j, Differentiable ℝ (A j)) (aInf : ∀ j, MemLp (A j) ⊤ (volume:Measure E))
    (daInf : ∀ j, MemLp (fun x=>fderiv ℝ (A j) x (e j)) ⊤ (volume:Measure E))
    (K : ι → ℝ) (Kpos : ∀ j, 0≤K j)
    (Kbound : ∀ j, ∀ᵐ x ∂(volume:Measure E), ‖fderiv ℝ (A j) x (e j)‖≤K j)
    (U : ℝ → Lp V 2 (volume:Measure E)) (t : ℝ) (w : E → V)
    (wrep : ⇑(J (U t)) =ᵐ[volume] w) (wd : Differentiable ℝ w)
    (w2 : MemLp w 2 (volume:Measure E))
    (dw2 : ∀ j, MemLp (fun x=>fderiv ℝ w x (e j)) 2 (volume:Measure E))
    (P : ι → Lp V 2 (volume:Measure E))
    (prep : ∀ j, ⇑(P j) =ᵐ[volume] fun x=>A j x (fderiv ℝ w x (e j)))
    (f : Lp V 2 (volume:Measure E))
    (ode : HasDerivAt U ((∑ j, J (P j)) + f) t) :
    ∃ r : ℝ, HasDerivAt (fun s=>‖U s‖^2) r t ∧
      |r| ≤ ((∑ j, K j)+1)*‖U t‖^2 + ‖f‖^2 := by
  have energy : (∫ x, ‖w x‖^2)=‖J (U t)‖^2 := by
    rw [←real_inner_self_eq_norm_sq (J (U t)), L2.inner_def]
    apply integral_congr_ae
    filter_upwards [wrep] with x hx
    rw [hx,real_inner_self_eq_norm_sq]
  have energy' : ‖J (U t)‖^2≤‖U t‖^2 := by
    have c:=contrJ (U t)
    nlinarith [norm_nonneg (J (U t)),norm_nonneg (U t)]
  have single (j : ι) : |2*⟪U t,J (P j)⟫_ℝ|≤K j*‖U t‖^2 := by
    rw [←symJ, L2.inner_def]
    have eq : (∫ x, ⟪J (U t) x,P j x⟫_ℝ)=(∫ x, ⟪w x,A j x (fderiv ℝ w x (e j))⟫_ℝ) := by
      apply integral_congr_ae
      filter_upwards [wrep,prep j] with x hx hy
      rw [hx,hy]
    rw [eq]
    have work := symmetric_transport_bound (e j) (A j) w (K j) (symA j) (ad j) wd
      (aInf j) (daInf j) w2 (dw2 j) (Kbound j)
    rw [energy] at work
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have mono:=mul_le_mul_of_nonneg_left energy' (Kpos j); linarith
  refine ⟨_,ode.norm_sq,?_⟩
  rw [inner_add_right,inner_sum,mul_add,Finset.mul_sum]
  have principal : |∑ j, 2*⟪U t,J (P j)⟫_ℝ| ≤ (∑ j, K j)*‖U t‖^2 := by
    rw [Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _=>single j)
  have source : |2*⟪U t,f⟫_ℝ|≤‖U t‖^2+‖f‖^2 := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have ip:=abs_real_inner_le_norm (U t) f
    nlinarith [sq_nonneg (‖U t‖-‖f‖)]
  exact (abs_add_le _ _).trans ((add_le_add principal source).trans_eq (by ring))

open Set Filter in
/-- One two-sided first-exit time for every energy in the family; the derivative need only be
controlled below the barrier. -/
theorem common_energy_lifespan {ι:Type*} (T D C:ℝ) (ht:0<T) (c0:0≤C)
    (E V:ι→ℝ→ℝ) (d:∀i t,|t|<T→HasDerivAt (E i) (V i t) t)
    (data:∀i,E i 0≤D) (rate:∀i t,|t|<T→E i t≤D+1→|V i t|≤C) :
    ∃δ:ℝ,0<δ ∧ δ<T ∧ ∀i t,|t|≤δ→E i t≤D+3/4 := by
  let δ:=min (T/2) ((1/4)/(C+1))
  have δpos:0<δ:=lt_min (by positivity) (by positivity)
  have small:δ<T:=lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hC:0<C+1:=by linarith
  have cδ:C*δ≤1/4:=by
    have h:δ*(C+1)≤1/4:=(le_div_iff₀ hC).mp (min_le_right _ _)
    nlinarith
  refine ⟨δ,δpos,small,fun i t tr=>?_⟩
  let f:=fun s:ℝ=>E i (s*t)
  let v:=fun s:ℝ=>V i (s*t)*t
  have location (s:ℝ) (hs:s∈Icc (0:ℝ) 1):|s*t|<T:=by
    rw [abs_mul,abs_of_nonneg hs.1]
    exact lt_of_le_of_lt ((mul_le_of_le_one_left (abs_nonneg _) hs.2).trans tr) small
  have diff (s:ℝ) (hs:s∈Icc (0:ℝ) 1):HasDerivAt f (v s) s:=by
    simpa only [f,v,Function.comp_def,id_eq,one_mul] using (d i _ (location s hs)).comp s ((hasDerivAt_id s).mul_const t)
  let B:=fun s:ℝ=>D+1/4+s/2
  have db (s:ℝ):HasDerivAt B (1/2) s:=by
    simpa only [B,id_eq] using ((hasDerivAt_id s).div_const 2).const_add (D+1/4)
  have fence:∀s∈Ico (0:ℝ) 1,f s=B s→v s<1/2:=by
    intro s hs equal
    have ct:E i (s*t)≤D+1:=by change f s≤_;rw [equal];dsimp [B];linarith [hs.2]
    have pv:=rate i _ (location s ⟨hs.1,hs.2.le⟩) ct
    have bd:|v s|≤1/4:=by
      dsimp only [v]
      rw [abs_mul]
      exact (mul_le_mul pv tr (abs_nonneg _) c0).trans cδ
    linarith [le_abs_self (v s)]
  have h:=image_le_of_deriv_right_lt_deriv_boundary
    (fun s hs=>(diff s hs).continuousAt.continuousWithinAt)
    (fun s hs=>(diff s ⟨hs.1,hs.2.le⟩).hasDerivWithinAt)
    (show f 0≤B 0 from by simp [f,B];linarith [data i]) db fence
    (show (1:ℝ)∈Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩)
  simpa only [f,one_mul,B] using (h.trans_eq (by dsimp [B];ring : B 1=D+3/4))

open Set Filter in
/-- Two-sided Grönwall estimate with one uniform constant throughout the open time interval. -/
theorem common_energy_gronwall {H:Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (T K ε D:ℝ) (ht:0<T) (f df:ℝ→H)
    (der:∀t,|t|<T→HasDerivAt f (df t) t) (init:‖f 0‖≤D)
    (rate:∀t,|t|<T→‖df t‖≤K*‖f t‖+ε) :
    ∀t,|t|<T→‖f t‖≤gronwallBound D (K*T) (ε*T) 1 := by
  intro t ht'
  let g:=fun s:ℝ=>f (s*t)
  let dg:=fun s:ℝ=>t • df (s*t)
  have place (s:ℝ) (hs:s∈Icc (0:ℝ) 1):|s*t|<T:=by
    rw [abs_mul,abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans_lt ht'
  have dg' (s:ℝ) (hs:s∈Icc (0:ℝ) 1):HasDerivAt g (dg s) s:=by
    simpa only [g,dg,Function.comp_def,id_eq,one_mul] using (der _ (place _ hs)).scomp s ((hasDerivAt_id s).mul_const t)
  have rg (s:ℝ) (hs:s∈Ico (0:ℝ) 1):‖dg s‖≤K*T*‖g s‖+ε*T:=by
    have r:=rate _ (place s ⟨hs.1,hs.2.le⟩)
    dsimp only [dg,g]
    rw [norm_smul,Real.norm_eq_abs]
    calc
      _ ≤ T*(K*‖f (s*t)‖+ε):=mul_le_mul ht'.le r (norm_nonneg _) ht.le
      _ = _:=by ring
  have h:=norm_le_gronwallBound_of_norm_deriv_right_le
    (fun s hs=>(dg' s hs).continuousAt.continuousWithinAt)
    (fun s hs=>(dg' s ⟨hs.1,hs.2.le⟩).hasDerivWithinAt)
    (show ‖g 0‖≤D from by simpa [g] using init) rg 1 ⟨zero_le_one,le_rfl⟩
  simpa only [g,one_mul,sub_zero] using h

end TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
