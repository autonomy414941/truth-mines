module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.GiventalBounds
/-! # Positive-recursion family in all ranks and all complex spectra

The positive term refers to the Gaussian kernel at real spectral parameters.
For complex parameters the integral may oscillate. Every integral below is
absolutely convergent; the resulting radial function is continuous and has
an exponential-growth bound uniform over a whole real-part spectral strip. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false
variable {n:ℕ}

theorem continuous_logSize (n:ℕ):Continuous (@logSize n):=by
  unfold logSize;fun_prop

theorem continuous_rankToda (a:ℂ)(n:ℕ):
    Continuous (fun p:(Fin (n+1)→ℝ)×(Fin n→ℝ)=>rankTodaKernel a p.1 p.2):=by
  unfold rankTodaKernel rankEnergy logEdge;fun_prop

private theorem propagation_bound (n:ℕ){R K C:ℝ}(hR:0≤R)(hK:0≤K)(hC:0≤C):
    ∃M D:ℝ,0≤M ∧ 0≤D ∧ ∀(a:ℂ),|a.re|≤R → ∀(f:(Fin n→ℝ)→ℂ),
      Continuous f → (∀v,‖f v‖≤C*Real.exp (K*logSize v)) →
      (∀x,Integrable (fun v:Fin n→ℝ=>rankTodaKernel a x v*f v)) ∧
      Continuous (fun x:Fin (n+1)→ℝ=>∫v:Fin n→ℝ,rankTodaKernel a x v*f v) ∧
      ∀x,‖∫v:Fin n→ℝ,rankTodaKernel a x v*f v‖≤M*Real.exp (D*logSize x):=by
  obtain ⟨P,D,hP,hD,H⟩:=rankToda_uniform_bound n hR hK
  let J:=∫v:Fin n→ℝ,Real.exp (-logSize v)
  have hJ:0≤J:=integral_nonneg (fun v=>Real.exp_nonneg _)
  refine ⟨C*P*J,D,by positivity,hD,?_⟩
  intro a ha f hf hb
  let F:=fun (x:Fin (n+1)→ℝ)(v:Fin n→ℝ)=>rankTodaKernel a x v*f v
  have hc:Continuous (fun p:(Fin (n+1)→ℝ)×(Fin n→ℝ)=>F p.1 p.2):=
    (continuous_rankToda a n).mul (hf.comp continuous_snd)
  have envelope (x:Fin (n+1)→ℝ)(v:Fin n→ℝ):
      ‖F x v‖≤(C*P*Real.exp (D*logSize x))*Real.exp (-logSize v):=by
    change ‖rankTodaKernel a x v*f v‖≤_
    rw [norm_mul]
    calc
      _≤‖rankTodaKernel a x v‖*(C*Real.exp (K*logSize v)):=
        mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
      _=C*(‖rankTodaKernel a x v‖*Real.exp (K*logSize v)):=by ring
      _≤C*(P*Real.exp (D*logSize x)*Real.exp (-logSize v)):=
        mul_le_mul_of_nonneg_left (H a ha x v) hC
      _=_:=by ring
  have hi (x:Fin (n+1)→ℝ):Integrable (F x):=
    ((logDecay_integrable n).const_mul (C*P*Real.exp (D*logSize x))).mono'
      (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall (envelope x))
  refine ⟨hi,continuous_iff_continuousAt.mpr (fun x=>?_ ),?_⟩
  · let M:=C*P*Real.exp (D*(logSize x+1))
    apply continuousAt_of_dominated (F:=F) (bound:=fun v=>M*Real.exp (-logSize v))
    · exact Filter.Eventually.of_forall (fun z=>(hi z).aestronglyMeasurable)
    · have nh:∀ᶠ z in 𝓝 x,logSize z<logSize x+1:=
        (continuous_logSize (n+1)).continuousAt (Iio_mem_nhds (by linarith))
      filter_upwards [nh] with z hz
      apply Filter.Eventually.of_forall;intro v
      apply (envelope z v).trans
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz.le hD)) (mul_nonneg hC hP.le)
    · exact (logDecay_integrable n).const_mul M
    · exact Filter.Eventually.of_forall (fun v=>(hc.comp (continuous_id.prodMk continuous_const)).continuousAt)
  · intro x
    calc
      _≤∫v:Fin n→ℝ,‖F x v‖:=norm_integral_le_integral_norm _
      _≤∫v:Fin n→ℝ,(C*P*Real.exp (D*logSize x))*Real.exp (-logSize v):=
        integral_mono (hi x).norm ((logDecay_integrable n).const_mul _) (envelope x)
      _=_:=by rw [integral_const_mul];dsimp only [J];ring

def radialGivental : (k:ℕ)→(Fin k→ℂ)→(Fin k→ℝ)→ℂ
  | 0,_,_=>1
  | k+1,a,x=>∫v:Fin k→ℝ,rankTodaKernel (a 0) x v*radialGivental k (fun j=>a j.succ) v

/-- Each spectral strip has a uniform growth order on the *whole* real
torus, not just on its compact subsets. -/
theorem radialGivental_strip (n:ℕ){R:ℝ}(hR:0≤R):
    ∃C K:ℝ,0≤C ∧ 0≤K ∧ ∀a:Fin n→ℂ,(∀i,|(a i).re|≤R) →
      Continuous (radialGivental n a) ∧ ∀x,‖radialGivental n a x‖≤C*Real.exp (K*logSize x):=by
  induction n with
  | zero=>
    refine ⟨1,0,by norm_num,by norm_num,?_⟩
    intro a _;exact ⟨continuous_const,by simp [radialGivental]⟩
  | succ n ih=>
    obtain ⟨C,K,hC,hK,H⟩:=ih
    obtain ⟨M,D,hM,hD,S⟩:=propagation_bound n hR hK hC
    refine ⟨M,D,hM,hD,?_⟩
    intro a ha
    have F:=H (fun i:Fin n=>a i.succ) (fun i=>ha i.succ)
    exact (S (a 0) (ha 0) _ F.1 F.2).2

theorem radialGivental_rank_integrable (a:Fin (n+1)→ℂ)(x:Fin (n+1)→ℝ):
    Integrable (fun v:Fin n→ℝ=>rankTodaKernel (a 0) x v*radialGivental n (fun j=>a j.succ) v):=by
  let R:ℝ:=∑i,|(a i).re|
  have hR:0≤R:=Finset.sum_nonneg (fun _ _=>abs_nonneg _)
  have ha (i:Fin (n+1)):|(a i).re|≤R:=Finset.single_le_sum (f:=fun j:Fin (n+1)=>|(a j).re|)
    (fun _ _=>abs_nonneg _) (Finset.mem_univ i)
  obtain ⟨C,K,hC,hK,H⟩:=radialGivental_strip n hR
  obtain ⟨_,_,_,_,S⟩:=propagation_bound n hR hK hC
  have F:=H (fun i:Fin n=>a i.succ) (fun i=>ha i.succ)
  exact (S (a 0) (ha 0) _ F.1 F.2).1 x

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
end
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.radialGivental_rank_integrable
