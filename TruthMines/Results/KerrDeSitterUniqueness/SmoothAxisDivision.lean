module

public import TruthMines.Results.KerrDeSitterUniqueness.PeriodicPoissonFourier
public import TruthMines.Core.Geometry.Lorentzian.Ernst.CircularRicci
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic

/-! # Smooth sine factorization at the physical axes and horizons

The Hadamard quotients of reflected fields are smooth across every
zero of the signed sine. In particular the actual odd-odd Fourier
Poisson inverse factors by both signed radii. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Set Metric MeasureTheory
open scoped ContDiff Topology Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.SmoothAxisDivision

local notation "Plane" => (ℝ × ℝ)
abbrev orbitD (i : Fin 2) (f : Plane → ℝ) (p : Plane) :=
  (fderiv ℝ f p) (planarBasis i)

theorem compactInterval_fderiv {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {U:Set X} (hU:IsOpen U) {x:X} (hx:x∈U) {a b:ℝ} (hab:a≤b)
    {F:X→ℝ→Y} {D:X→ℝ→X→L[ℝ] Y}
    (cf:ContinuousOn (fun q:X×ℝ=>F q.1 q.2) (U ×ˢ Icc a b))
    (cd:ContinuousOn (fun q:X×ℝ=>D q.1 q.2) (U ×ˢ Icc a b))
    (hd:∀y∈U, ∀t∈Icc a b, HasFDerivAt (fun z=>F z t) (D y t) y) :
    HasFDerivAt (fun z=>∫ t in a..b,F z t) (∫ t in a..b,D x t) x := by
  obtain ⟨r,hr,hB⟩:=Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let S:=closedBall x (r/2)
  have SU:S⊆U := fun y hy=>hB (lt_of_le_of_lt hy (half_lt_self hr))
  have cx (y:X) (hy:y∈U) : ContinuousOn (F y) (Icc a b) :=
    cf.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht=>⟨hy,ht⟩)
  have dx (y:X) (hy:y∈U) : ContinuousOn (D y) (Icc a b) :=
    cd.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht=>⟨hy,ht⟩)
  have K:IsCompact (S ×ˢ Icc a b) := (isCompact_closedBall _ _).prod isCompact_Icc
  have Kn:(S ×ˢ Icc a b).Nonempty := ⟨(x,a),mem_closedBall_self (by positivity),le_rfl,hab⟩
  obtain ⟨z,hz,hmax⟩:=K.exists_isMaxOn Kn (cd.norm.mono (Set.prod_mono SU Subset.rfl))
  let C:=‖D z.1 z.2‖
  have intF(y:X)(hy:y∈U) : IntervalIntegrable (F y) volume a b :=
    (cx y hy).intervalIntegrable_of_Icc hab
  have intD(y:X)(hy:y∈U) : IntervalIntegrable (D y) volume a b :=
    (dx y hy).intervalIntegrable_of_Icc hab
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (μ:=volume)
    (s:=S) (bound:=fun _=>C) (closedBall_mem_nhds _ (by positivity)) ?_ (intF x hx)
    (intD x hx).aestronglyMeasurable_restrict_uIoc ?_ intervalIntegrable_const ?_
  · filter_upwards [hU.mem_nhds hx] with y hy
    exact (intF y hy).aestronglyMeasurable_restrict_uIoc
  · refine ae_of_all _ fun t ht y hy=>?_
    exact hmax (show (y,t)∈S ×ˢ Icc a b from ⟨hy,Ioc_subset_Icc_self (uIoc_of_le hab ▸ ht)⟩)
  · exact ae_of_all _ fun t ht y hy=>hd y (SU hy) t (Ioc_subset_Icc_self (uIoc_of_le hab ▸ ht))

universe u
variable {X:Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]

theorem compactIntegral_contDiff_nat (n:ℕ) {a b:ℝ} (hab:a≤b) :
    ∀ {Y:Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      {F:X×ℝ→Y},ContDiff ℝ n F→ContDiff ℝ n (fun x=>∫ t in a..b,F (x,t)) := by
  induction n with
  | zero =>
    intro Y _ _ _ F hF
    apply contDiff_zero.2
    have C:Continuous (fun x:X=>∫ t in Icc a b,F (x,t)) :=
      continuous_parametric_integral_of_continuous (f:=fun x t=>F (x,t)) hF.continuous isCompact_Icc
    convert C using 1
    funext x
    rw [intervalIntegral.integral_of_le hab,integral_Icc_eq_integral_Ioc]
  | succ n ih =>
    intro Y _ _ _ F hF
    have hf:ContDiff ℝ ((n:ℕ∞ω)+1) F:=by simpa only [Nat.cast_succ] using hF
    have d:=contDiff_succ_iff_fderiv.1 hf
    let H:=fun q:X×ℝ=>(fderiv ℝ F q).comp (ContinuousLinearMap.inl ℝ X ℝ)
    have hH:ContDiff ℝ n H := d.2.2.clm_comp contDiff_const
    have dir (x:X):HasFDerivAt (fun z=>∫ t in a..b,F (z,t)) (∫ t in a..b,H (x,t)) x := by
      apply compactInterval_fderiv (U:=univ) isOpen_univ (mem_univ x) hab
        hF.continuous.continuousOn hH.continuous.continuousOn
      intro y hy t ht
      have A:HasFDerivAt (fun z:X=>(z,t)) (ContinuousLinearMap.inl ℝ X ℝ) y :=
        (hasFDerivAt_id y).prodMk (hasFDerivAt_const t y)
      exact (d.1 (y,t)).hasFDerivAt.comp y A
    have e:fderiv ℝ (fun z=>∫t in a..b,F (z,t))=(fun z=>∫ t in a..b,H (z,t)) :=
      funext fun x=>(dir x).fderiv
    have HH:=ih hH
    rw [Nat.cast_succ]
    apply contDiff_succ_iff_fderiv.2
    refine ⟨fun x=>(dir x).differentiableAt,by simp,?_⟩
    rw [e]
    exact HH

theorem compactIntegral_contDiff_infty {Y:Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {a b:ℝ} (hab:a≤b) {F:X×ℝ→Y} (hF:ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun x=>∫ t in a..b,F (x,t)) :=
  contDiff_infty.2 fun n=>compactIntegral_contDiff_nat n hab (contDiff_infty.1 hF n)

def transverseFactor (n:ℕ) (G:Plane→ℝ) (q:Plane) :=
  ∫ t in (0:ℝ)..1,t^n*G (q.1,t*q.2)

theorem transverseFactor_smooth (n:ℕ) {G:Plane→ℝ} (hG:ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (transverseFactor n G) := by
  unfold transverseFactor
  apply compactIntegral_contDiff_infty (F:=fun z:Plane×ℝ=>z.2^n*G (z.1.1,z.2*z.1.2)) zero_le_one
  have hmap:ContDiff ℝ ∞ (fun z:Plane×ℝ=>(z.1.1,z.2*z.1.2)) :=
    (contDiff_fst.fst).prodMk (contDiff_snd.mul contDiff_fst.snd)
  exact (contDiff_snd.pow n).mul (hG.comp hmap)

/-- Integrating the true derivative of a scalar along the vertical
coordinate gives exact division by y^(n+1), including at y=0. -/
theorem transverse_factor_identity_along (n:ℕ) {f G:Plane→ℝ}
    (hf:ContDiff ℝ 1 f) (hG:Continuous G) (q:Plane)
    (equation:∀t∈Icc (0:ℝ) 1,orbitD 1 f (q.1,t*q.2)=(t*q.2)^n*G (q.1,t*q.2)):
    f q-f (q.1,0)=q.2^(n+1)*transverseFactor n G q := by
  let γ:=fun t:ℝ=>(q.1,t*q.2)
  let u:=fun t:ℝ=>f (γ t)
  have dγ(t:ℝ):HasDerivAt γ (0,q.2) t := by
    have H:HasDerivAt (fun t:ℝ=>t*q.2) q.2 t:=by simpa using (hasDerivAt_id t).mul_const q.2
    exact HasDerivAt.prodMk (hasDerivAt_const t q.1) H
  have du(t:ℝ)(ht:t∈Icc (0:ℝ) 1):HasDerivAt u (q.2^(n+1)*(t^n*G (γ t))) t := by
    have H:=((hf.differentiable (by norm_num) (γ t)).hasFDerivAt.comp_hasDerivAt t (dγ t))
    change HasDerivAt u _ t at H
    convert H using 1
    have v:((0,q.2):Plane)=q.2•planarBasis 1:=by ext <;> simp [planarBasis]
    rw [v]
    rw [map_smul]
    change _=q.2*orbitD 1 f (γ t)
    change _=q.2*orbitD 1 f (q.1,t*q.2)
    rw [equation t ht,mul_pow]
    simp only [γ]
    ring
  have cont:Continuous (fun t:ℝ=>q.2^(n+1)*(t^n*G (γ t))) :=
    continuous_const.mul ((continuous_id.pow n).mul (hG.comp (continuous_const.prodMk (continuous_id.mul continuous_const))))
  have I:=intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht=>du t (by simpa only [uIcc_of_le zero_le_one] using ht)) (cont.intervalIntegrable (μ:=volume) 0 1)
  rw [intervalIntegral.integral_const_mul] at I
  change q.2^(n+1)*transverseFactor n G q=u 1-u 0 at I
  simpa [u,γ] using I.symm

theorem transverse_factor_identity (n:ℕ) {f G:Plane→ℝ}
    (hf:ContDiff ℝ 1 f) (hG:Continuous G)
    (equation:∀q:Plane,orbitD 1 f q=q.2^n*G q) (q:Plane) :
    f q-f (q.1,0)=q.2^(n+1)*transverseFactor n G q :=
  transverse_factor_identity_along n hf hG q (fun t _=>equation (q.1,t*q.2))

theorem transverseFactor_value_zero (n:ℕ) (G:Plane→ℝ) (x:ℝ):
    transverseFactor n G (x,0)=G (x,0)/(n+1) := by
  unfold transverseFactor
  simp only [mul_zero]
  rw [intervalIntegral.integral_mul_const,integral_pow]
  norm_num
  ring

theorem smooth_transverse_division {f:Plane→ℝ} (hf:ContDiff ℝ ∞ f)
    (vanish:∀x:ℝ,f (x,0)=0) :
    ∃G:Plane→ℝ, ContDiff ℝ ∞ G ∧ (∀q:Plane,f q=q.2*G q) ∧
      ∀x:ℝ,G (x,0)=orbitD 1 f (x,0) := by
  let G:=orbitD 1 f
  have Gs:ContDiff ℝ ∞ G := by
    exact (hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
  refine ⟨transverseFactor 0 G,transverseFactor_smooth 0 Gs,?_,?_⟩
  · intro q
    have H:=transverse_factor_identity 0 (hf.of_le (by simp)) Gs.continuous
      (fun q=>by simp [G]) q
    simpa only [vanish q.1,sub_zero,zero_add,pow_one] using H
  · intro x
    simpa [G] using transverseFactor_value_zero 0 G x

theorem two_reflections_periodic {f:ℝ→ℝ}
    (left:∀x,f (-x)=f x)(right:∀x,f (2*Real.pi-x)=f x):
    Function.Periodic f (2*Real.pi):=by
  intro x
  calc f (x+2*Real.pi)=f (2*Real.pi-(-x)):=by congr 1;ring
       _=f (-x):=right (-x)
       _=f x:=left x

theorem reflected_fold {f:ℝ→ℝ}
    (left:∀x,f (-x)=f x)(right:∀x,f (2*Real.pi-x)=f x)(x:ℝ):
    ∃z∈Icc (0:ℝ) Real.pi,f z=f x := by
  let n:ℤ:=⌊x/(2*Real.pi)⌋
  let t:=x-n*(2*Real.pi)
  have p:0<2*Real.pi:=by positivity
  have lo:0≤t:=by
    have H:=mul_le_mul_of_nonneg_right (Int.floor_le (x/(2*Real.pi))) p.le
    dsimp [t,n] at *
    rw [div_mul_cancel₀ _ p.ne'] at H
    linarith only [H]
  have hi:t<2*Real.pi:=by
    have H:=mul_lt_mul_of_pos_right (Int.lt_floor_add_one (x/(2*Real.pi))) p
    dsimp [t,n] at *
    rw [div_mul_cancel₀ _ p.ne'] at H
    linarith only [H]
  have E:f t=f x:=(two_reflections_periodic left right).sub_int_mul_eq n
  by_cases h:t≤Real.pi
  · exact ⟨t,⟨lo,h⟩,E⟩
  · refine ⟨2*Real.pi-t,⟨by linarith only [hi],by linarith only [not_le.mp h]⟩,?_⟩
    rw [right,E]

def smoothSinQuotientX (f:Plane→ℝ)(p:Plane):ℝ :=
  if Real.sin p.1=0 then orbitD 0 f p/Real.cos p.1 else f p/Real.sin p.1

theorem smooth_sin_quotient_x {f:Plane→ℝ}(hf:ContDiff ℝ ∞ f)
    (vanish:∀p:Plane,Real.sin p.1=0→f p=0):
    ContDiff ℝ ∞ (smoothSinQuotientX f) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp:Real.sin p.1=0
  · let L:=fun z:Plane=>(p.1+z.2,z.1)
    let I:=fun z:Plane=>(z.2,z.1-p.1)
    let g:=fun z:Plane=>f (L z)
    let s:=fun z:Plane=>Real.sin (p.1+z.2)
    have Ls:ContDiff ℝ ∞ L:=(contDiff_const.add contDiff_snd).prodMk contDiff_fst
    have Is:ContDiff ℝ ∞ I:=contDiff_snd.prodMk (contDiff_fst.sub contDiff_const)
    have gs:ContDiff ℝ ∞ g:=hf.comp Ls
    have ss:ContDiff ℝ ∞ s:=Real.contDiff_sin.comp (contDiff_const.add contDiff_snd)
    obtain ⟨G,Gs,Ge,G0⟩:=smooth_transverse_division gs (fun x=>by simp [g,L,vanish (p.1,x) hp])
    obtain ⟨H,Hs,He,H0⟩:=smooth_transverse_division ss (fun x=>by simp [s,hp])
    have d1(y:ℝ):orbitD 1 g (y,0)=orbitD 0 f (p.1,y):=by
      have D:HasDerivAt (fun x:ℝ=>g (y,x)) (orbitD 1 g (y,0)) 0:=
        (gs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0
          (HasDerivAt.prodMk (hasDerivAt_const (0:ℝ) y) (hasDerivAt_id (0:ℝ)))
      have e: (fun x:ℝ=>g (y,x))=(fun x=>f (p.1+x,y)):=rfl
      rw [e] at D
      have A:HasDerivAt (fun x:ℝ=>f (p.1+x,y)) (orbitD 0 f (p.1,y)) 0:=
        (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt_of_eq 0
          (((hasDerivAt_id 0).const_add p.1).prodMk (hasDerivAt_const 0 y)) (by simp)
      exact D.unique A
    have d2(y:ℝ):orbitD 1 s (y,0)=Real.cos p.1:=by
      have D:HasDerivAt (fun x:ℝ=>s (y,x)) (orbitD 1 s (y,0)) 0:=
        (ss.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0
          (HasDerivAt.prodMk (hasDerivAt_const (0:ℝ) y) (hasDerivAt_id (0:ℝ)))
      have A:HasDerivAt (fun x:ℝ=>s (y,x)) (Real.cos p.1) 0:=by
        simpa only [s,Prod.snd_add,id_eq,add_zero,mul_one] using (((hasDerivAt_id (0:ℝ)).const_add p.1).sin)
      exact D.unique A
    have Gp(z:Plane):f z=(z.1-p.1)*G (I z):=by
      have h:=Ge (I z)
      simpa [g,L,I] using h
    have Hp(z:Plane):Real.sin z.1=(z.1-p.1)*H (I z):=by
      have h:=He (I z)
      simpa [s,I] using h
    have cosnz:Real.cos p.1≠0:=by
      rcases Real.sin_eq_zero_iff_cos_eq.mp hp with h|h <;> simp [h]
    have HI0:H (I p)≠0:=by simpa [I,H0,d2] using cosnz
    have hreg:ContDiffAt ℝ ∞ (fun z=>G (I z)/H (I z)) p:=
      (Gs.comp Is).contDiffAt.div (Hs.comp Is).contDiffAt HI0
    have E:smoothSinQuotientX f=ᶠ[𝓝 p] fun z=>G (I z)/H (I z):=by
      filter_upwards [(Hs.comp Is).continuous.continuousAt.eventually_ne HI0] with z hz
      by_cases hzsin:Real.sin z.1=0
      · have x:z.1=p.1:=by
          have h:=Hp z
          rw [hzsin] at h
          exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_right hz)
        rw [show z=(p.1,z.2) from Prod.ext x rfl]
        simp [smoothSinQuotientX,hp,I,G0,H0,d1,d2]
      · have x:z.1-p.1≠0:=by
          intro h
          have q:=Hp z
          rw [h,zero_mul] at q
          exact hzsin q
        rw [smoothSinQuotientX,ite_eq_right hzsin,Gp z,Hp z]
        exact mul_div_mul_left _ _ x
    exact hreg.congr_of_eventuallyEq E
  · have c:ContDiffAt ℝ ∞ (fun z:Plane=>f z/Real.sin z.1) p:=
      hf.contDiffAt.div (Real.contDiff_sin.comp contDiff_fst).contDiffAt hp
    have E:smoothSinQuotientX f=ᶠ[𝓝 p] fun z=>f z/Real.sin z.1:=by
      filter_upwards [(Real.continuous_sin.comp continuous_fst).continuousAt.eventually_ne hp] with z hz
      change Real.sin z.1≠0 at hz
      rw [smoothSinQuotientX,ite_eq_right hz]
    exact c.congr_of_eventuallyEq E


theorem smooth_sin_factor {f : Plane → ℝ}
    (vanish : ∀ p : Plane, Real.sin p.1 = 0 → f p = 0) (p : Plane) :
    f p = Real.sin p.1 * smoothSinQuotientX f p := by
  by_cases h : Real.sin p.1 = 0
  · simp [h, vanish p h]
  · rw [smoothSinQuotientX, if_neg h]
    field_simp

theorem odd_periodic_vanish {g : ℝ → ℝ}
    (hp : Function.Periodic g (2 * Real.pi))
    (ho : ∀ x, g (-x) = -g x) {x : ℝ} (hx : Real.sin x = 0) : g x = 0 := by
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hx
  have E := hp.int_mul n (-x)
  have e : -x + n * (2 * Real.pi) = x := by
    rw [← hn]
    ring
  rw [e, ho] at E
  linarith

theorem odd_odd_sine_factor {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    (px : Function.Periodic f (2 * Real.pi, 0))
    (py : Function.Periodic f (0, 2 * Real.pi))
    (ox : ∀ x y : ℝ, f (-x,y) = -f (x,y))
    (oy : ∀ x y : ℝ, f (x,-y) = -f (x,y)) :
    ∃ K : Plane → ℝ, ContDiff ℝ ∞ K ∧
      ∀ p : Plane, f p = Real.sin p.1 * Real.sin p.2 * K p := by
  have vx (p : Plane) (h : Real.sin p.1 = 0) : f p = 0 := by
    exact odd_periodic_vanish (g := fun x => f (x,p.2))
      (fun x => by simpa using px (x,p.2)) (fun x => ox x p.2) h
  have vy (p : Plane) (h : Real.sin p.2 = 0) : f p = 0 := by
    exact odd_periodic_vanish (g := fun y => f (p.1,y))
      (fun y => by simpa using py (p.1,y)) (fun y => oy p.1 y) h
  let Q := smoothSinQuotientX f
  have Qs : ContDiff ℝ ∞ Q := smooth_sin_quotient_x hf vx
  have Qy (p : Plane) (h : Real.sin p.2 = 0) : Q p = 0 := by
    by_cases hpx : Real.sin p.1 = 0
    · have D : HasDerivAt (fun x : ℝ => f (x,p.2)) (orbitD 0 f p) p.1 :=
        (hf.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1
          ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
      have E : (fun x : ℝ => f (x,p.2)) = fun _ => 0 := funext fun x => vy (x,p.2) h
      rw [E] at D
      have der : orbitD 0 f p = 0 := D.unique (hasDerivAt_const p.1 (0:ℝ))
      simp [Q, smoothSinQuotientX, hpx, der]
    · simp [Q, smoothSinQuotientX, hpx, vy p h]
  let swap := fun p : Plane => (p.2,p.1)
  have ss : ContDiff ℝ ∞ swap := contDiff_snd.prodMk contDiff_fst
  let G : Plane → ℝ := Q ∘ swap
  have Gs : ContDiff ℝ ∞ G := Qs.comp ss
  have Gv (p : Plane) (h : Real.sin p.1 = 0) : G p = 0 := Qy (p.2,p.1) h
  refine ⟨smoothSinQuotientX G ∘ swap,(smooth_sin_quotient_x Gs Gv).comp ss,?_⟩
  intro p
  have hq := smooth_sin_factor Gv (swap p)
  change Q p = Real.sin p.2 * smoothSinQuotientX G (swap p) at hq
  calc f p = Real.sin p.1 * Q p := smooth_sin_factor vx p
       _ = Real.sin p.1 * Real.sin p.2 * (smoothSinQuotientX G ∘ swap) p := by
          rw [hq]
          simp only [Function.comp_apply]
          ring

theorem odd_odd_poisson_factor {μ : ℝ} (hμ : 0 < μ)
    {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    (px : Function.Periodic f (2 * Real.pi, 0))
    (py : Function.Periodic f (0, 2 * Real.pi))
    (ox : ∀ x y : ℝ, f (-x,y) = -f (x,y))
    (oy : ∀ x y : ℝ, f (x,-y) = -f (x,y)) :
    ∃ lam K : Plane → ℝ, ContDiff ℝ ∞ lam ∧ ContDiff ℝ ∞ K ∧
      (∀ p : Plane, lam p = Real.sin p.1 * Real.sin p.2 * K p) ∧
      ∀ p : Plane, μ⁻¹^2 * orbitD 0 (orbitD 0 lam) p + orbitD 1 (orbitD 1 lam) p = f p := by
  obtain ⟨lam,ls,lpx,lpy,lox,loy,lEq⟩ :=
    PeriodicPoisson.odd_odd_periodic_poisson hμ hf px py ox oy
  obtain ⟨K,Ks,Ke⟩ := odd_odd_sine_factor ls lpx lpy lox loy
  refine ⟨lam,K,ls,Ks,Ke,?_⟩
  intro p
  exact lEq p

end TruthMines.Results.KerrDeSitterUniqueness.SmoothAxisDivision
