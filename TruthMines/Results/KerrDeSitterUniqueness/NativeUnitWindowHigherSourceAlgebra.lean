/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeUniformHolderPostcomposition
public import TruthMines.Results.KerrDeSitterUniqueness.NativeQuantitativeNormalDivision
import Mathlib.Tactic

/-! Quantitative finite-order source algebra for the unit-window bootstrap.
All input functions are actual bounded Hölder representatives. Normal
derivative quotients at the lower order are explicit input representatives;
the division lemma supplies those separately, after the relevant field has
gained a derivative. A coordinate occurring in the kinetic source has only
a fixed compact local range. No equation or estimate for a physical field is
asserted by this module. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Function
open scoped Topology ContDiff NNReal
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

local notation "Plane" => Euclidean 2
local notation "B" => fun m α => BoundedHolder Plane ℝ m α
private abbrev Rep {m:ℕ} {α:ℝ≥0} (K:Set Plane) (N:ℝ) (f:Plane→ℝ) : Prop :=
  ∃u:B m α, EqOn (u:Plane→ℝ) f K ∧ ‖u‖≤N

private def productCost (m:ℕ):ℝ := 4*2^m

variable {m:ℕ} {α:ℝ≥0} {K:Set Plane}

private theorem rep_nonneg {N:ℝ}{f:Plane→ℝ}
    (h:Rep (m:=m) (α:=α) K N f):0≤N := by
  obtain ⟨u,_,hu⟩ := h
  exact (norm_nonneg u).trans hu

private theorem rep_mono {N M:ℝ}{f:Plane→ℝ}
    (h:Rep (m:=m) (α:=α) K N f)(hNM:N≤M):Rep (m:=m) (α:=α) K M f := by
  obtain ⟨u,hu,hb⟩:=h
  exact ⟨u,hu,hb.trans hNM⟩

private theorem rep_congr {N:ℝ}{f g:Plane→ℝ}
    (h:Rep (m:=m) (α:=α) K N f)(he:EqOn f g K):Rep (m:=m) (α:=α) K N g := by
  obtain ⟨u,hu,hb⟩:=h
  exact ⟨u,hu.trans he,hb⟩

private theorem rep_add {N M:ℝ}{f g:Plane→ℝ}
    (h:Rep (m:=m) (α:=α) K N f)(h':Rep (m:=m) (α:=α) K M g):
    Rep (m:=m) (α:=α) K (N+M) (fun x=>f x+g x):=by
  obtain ⟨u,hu,hb⟩:=h
  obtain ⟨v,hv,hc⟩:=h'
  refine ⟨u+v,?_,(norm_add_le _ _).trans (add_le_add hb hc)⟩
  intro x hx
  change BoundedHolder.evalCLM (m:=m) (α:=α) x (u+v)=_
  simp only [map_add,BoundedHolder.evalCLM_apply,hu hx,hv hx]

private theorem rep_sub {N M:ℝ}{f g:Plane→ℝ}
    (h:Rep (m:=m) (α:=α) K N f)(h':Rep (m:=m) (α:=α) K M g):
    Rep (m:=m) (α:=α) K (N+M) (fun x=>f x-g x):=by
  obtain ⟨u,hu,hb⟩:=h
  obtain ⟨v,hv,hc⟩:=h'
  refine ⟨u-v,?_,(norm_sub_le _ _).trans (add_le_add hb hc)⟩
  intro x hx
  change BoundedHolder.evalCLM (m:=m) (α:=α) x (u-v)=_
  simp only [map_sub,BoundedHolder.evalCLM_apply,hu hx,hv hx]

private theorem rep_smul {N:ℝ}{f:Plane→ℝ}(a:ℝ)
    (h:Rep (m:=m) (α:=α) K N f):
    Rep (m:=m) (α:=α) K (|a| *N) (fun x=>a*f x):=by
  obtain ⟨u,hu,hb⟩:=h
  refine ⟨a•u,?_,?_⟩
  · intro x hx
    change BoundedHolder.evalCLM (m:=m) (α:=α) x (a•u)=_
    simp only [map_smul,BoundedHolder.evalCLM_apply,hu hx,smul_eq_mul]
  · rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)

private theorem rep_mul (hα:α≤1){N M:ℝ}{f g:Plane→ℝ}
    (h:Rep (m:=m) (α:=α) K N f)(h':Rep (m:=m) (α:=α) K M g):
    Rep (m:=m) (α:=α) K (productCost m*N*M) (fun x=>f x*g x):=by
  have hN:=rep_nonneg h
  obtain ⟨u,hu,hb⟩:=h
  obtain ⟨v,hv,hc⟩:=h'
  refine ⟨BoundedHolder.mulHolder hα u v,?_,?_⟩
  · intro x hx
    simp only [BoundedHolder.mulHolder_apply,hu hx,hv hx]
  · refine (BoundedHolder.norm_mulHolder_le hα u v).trans ?_
    unfold productCost
    gcongr

private theorem rep_high (hα:α≤1){N:ℝ}(u:B (m+1) α)(hu:‖u‖≤N):
    Rep (m:=m) (α:=α) K (2*N) u := by
  refine ⟨BoundedHolder.lowerHolder u (Nat.le_succ _) hα,?_,?_⟩
  · intro x _
    rw [BoundedHolder.coe_lowerHolder]
  · exact (BoundedHolder.lowerHolder_norm_le u _ hα).trans (by gcongr)

private theorem rep_input {N:ℝ}(u:B m α)(hu:‖u‖≤N):
    Rep (m:=m) (α:=α) K N u:=⟨u,fun _ _=>rfl,hu⟩

private theorem rep_derivative {N:ℝ}(u:B (m+1) α)(hu:‖u‖≤N)(i:Fin 2):
    Rep (m:=m) (α:=α) K N (partialDeriv i u):=by
  let D:=BoundedHolder.directionalCLM (stdBasis i) (m:=m) (α:=α) (F:=ℝ)
  refine ⟨D u,?_,?_⟩
  · intro x _
    exact BoundedHolder.directionalCLM_apply _ _ _
  · calc
      ‖D u‖≤‖D‖*‖u‖:=D.le_opNorm _
      _≤‖stdBasis i‖*‖u‖:=mul_le_mul_of_nonneg_right
        (BoundedHolder.norm_directionalCLM_le _) (norm_nonneg _)
      _≤N:=by rw [norm_stdBasis,one_mul];exact hu

/-- The actual two planar directional derivatives, in packed Euclidean
coordinates. -/
def unitWindowJetDot (f g:Euclidean 2→ℝ)(x:Euclidean 2):ℝ :=
  ∑i:Fin 2,partialDeriv i f x*partialDeriv i g x

private theorem rep_dot (hα:α≤1){N:ℝ}(u v:B (m+1) α)(hu:‖u‖≤N)(hv:‖v‖≤N):
    Rep (m:=m) (α:=α) K (2*(productCost m*N*N)) (unitWindowJetDot u v):=by
  have h0:=rep_mul hα (rep_derivative (K:=K) u hu 0) (rep_derivative (K:=K) v hv 0)
  have h1:=rep_mul hα (rep_derivative (K:=K) u hu 1) (rep_derivative (K:=K) v hv 1)
  have H:=rep_add h0 h1
  rw [←two_mul] at H
  exact rep_congr H (fun x _=>by simp [unitWindowJetDot,Fin.sum_univ_two])

private theorem range_of_norm {N:ℝ}(u:B (m+1) α)(hu:‖u‖≤N)(x:Plane):
    u x∈Icc (-N) N:=by
  have h:|u x|≤N:=by simpa only [Real.norm_eq_abs] using (u.norm_apply_le x).trans hu
  exact abs_le.mp h

private theorem exists_reciprocal_rep_uniform (hα:α≤1){N a:ℝ}(ha:0<a)(hN:0≤N):
    ∃C≥0,∀(q:B (m+1) α),‖q‖≤N→∀K:Set Plane,(∀x∈K,a≤q x)→
      Rep (m:=m) (α:=α) K C (fun x=>(q x)⁻¹):=by
  obtain ⟨C,hC,HC⟩:=positive_boundedHolder_reciprocal_fixed_range_uniform
    (n:=2) (m:=m+1) (by omega:0<m+1) hα (a:=a) (b:=N) ha hN
  refine ⟨2*C,by positivity,?_⟩
  intro q hq K hpos
  obtain ⟨V,hV,hb⟩:=HC q hq K (fun x hx=>⟨hpos x hx,(range_of_norm q hq x).2⟩)
  exact rep_congr (rep_high hα V hb) hV

/-- The potential and density Poisson source have a uniform lower-order
representative. The actual potential is not replaced by a bounded scalar
on the admitted set. -/
theorem unitWindow_potential_sources_uniform (hα:α≤1)(Λ:ℝ){N:ℝ}(hN:0≤N):
    ∃C≥0,∀(q σ:B (m+1) α),‖q‖≤N→‖σ‖≤N→∀K:Set Plane,
      (∃Q:B m α,EqOn (Q:Plane→ℝ) (fun x=>2*Λ*Real.exp (2*σ x)) K∧‖Q‖≤C)∧
      (∃F:B m α,EqOn (F:Plane→ℝ) (fun x=> -(2*Λ*Real.exp (2*σ x))*q x) K∧‖F‖≤C):=by
  obtain ⟨A,hA,HA⟩:=boundedHolder_exponential_fixed_range_uniform
    (n:=2) (m:=m+1) (by omega:0<m+1) hα (2*Λ) (a:= -N) (b:=N) hN
  let C:=max (2*A) (productCost m*(2*A)*(2*N))
  have hP:0≤productCost m:=by unfold productCost;positivity
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro q σ hq hσ K
  obtain ⟨V,hV,hb⟩:=HA σ hσ K (fun x _=>range_of_norm σ hσ x)
  have hQ:Rep (m:=m) (α:=α) K (2*A) (fun x=>2*Λ*Real.exp (2*σ x)):=
    rep_congr (rep_high hα V hb) hV
  refine ⟨rep_mono hQ (le_max_left _ _),?_⟩
  have H:=rep_mul hα (rep_smul (-1) hQ) (rep_high (K:=K) hα q hq)
  simp only [abs_neg,abs_one,one_mul] at H
  exact rep_mono (rep_congr H (fun x _=>by ring)) (le_max_right _ _)

/-- A fixed smooth compact coordinate representative, equal to the actual
coordinate on the unit ball. The bound is independent of any local field. -/
private theorem coordinate_rep (hα:α≤1)(i:Fin 2):
    ∃A≥0,∀K:Set Plane,K⊆closedBall 0 1→
      Rep (m:=m) (α:=α) K A (fun x=>x i):=by
  let b:ContDiffBump (0:Plane):=⟨1,2,by norm_num,by norm_num⟩
  let f:Plane→ℝ:=fun x=>b x*x i
  have hp:ContDiff ℝ ∞ (fun x:Plane=>x i):=(EuclideanSpace.proj i:Plane→L[ℝ]ℝ).contDiff
  have hf:ContDiff ℝ ∞ f:=b.contDiff.mul hp
  have hc:HasCompactSupport f:=b.hasCompactSupport.mul_right
  let U:B m α:=BoundedHolder.ofFun f (hasBoundedHolder_of_compactSupport hα hf hc)
  refine ⟨‖U‖,norm_nonneg _,fun K hK=>⟨U,?_,le_rfl⟩⟩
  intro x hx
  rw [show U x=f x from congrFun (BoundedHolder.coe_ofFun _ _) x]
  change b x*x i=x i
  rw [b.one_of_mem_closedBall (hK hx),one_mul]

/-- Kinetic energy in the actual regular fields: the active normal
coordinate case is the expanded fourth-order twist polynomial. Without
an angular axis, the second field is the twist itself. -/
def unitWindowKineticSource (axial:Bool)(i:Fin 2)(v z:Euclidean 2→ℝ)(x:Euclidean 2):ℝ :=
  (Real.exp (-4*v x)/4) *
    (if axial then (x i)^4*unitWindowJetDot z z x+
      8*(x i)^3*z x*partialDeriv i z x+16*(x i)^2*(z x)^2
    else unitWindowJetDot z z x)

/-- The literal polynomial kinetic term has a uniform lower-order
representative, including when the active angular coordinate vanishes. -/
theorem unitWindow_kinetic_source_uniform (hα:α≤1)(axial:Bool)(i:Fin 2){N:ℝ}(hN:0≤N):
    ∃C≥0,∀(v z:B (m+1) α),‖v‖≤N→‖z‖≤N→
      ∀K:Set Plane,K⊆closedBall 0 1→
        ∃T:B m α,EqOn (T:Plane→ℝ) (unitWindowKineticSource axial i v z) K∧‖T‖≤C:=by
  let E:ℝ→ℝ:=fun s=>Real.exp (-4*s)/4
  have hE:ContDiff ℝ ∞ E:=((contDiff_const.mul contDiff_id).exp).div_const _
  obtain ⟨A,hA,HA⟩:=exists_boundedHolder_smooth_postcomp_on_fixed_range_uniform
    (n:=2) (m:=m+1) (by omega:0<m+1) hα (K:=Icc (-N) N) isCompact_Icc
    isOpen_univ (subset_univ _) E hE.contDiffOn hN
  obtain ⟨d,hd,Hd⟩:=coordinate_rep (m:=m) hα i
  let P:=productCost m
  have hP:0≤P:=by dsimp [P,productCost];positivity
  let y2:=P*d*d
  let y3:=P*y2*d
  let y4:=P*y2*y2
  let Z2:=P*(2*N)*(2*N)
  let S:=2*(P*N*N)
  let K0:=P*y4*S
  let K1:=8*(P*(P*y3*(2*N))*N)
  let K2:=16*(P*y2*Z2)
  let C:=P*(2*A)*(max S (K0+K1+K2))
  refine ⟨C,by dsimp [C,K0,K1,K2,S,Z2,y4,y3,y2];positivity,?_⟩
  intro v z hv hz K hK
  obtain ⟨W,hW,hWb⟩:=HA v hv K (fun x _=>range_of_norm v hv x)
  have hW':Rep (m:=m) (α:=α) K (2*A) (fun x=>E (v x)):=
    rep_congr (rep_high hα W hWb) hW
  have hS:Rep (m:=m) (α:=α) K S (unitWindowJetDot z z):=rep_dot hα z z hz hz
  have hpoly:Rep (m:=m) (α:=α) K (max S (K0+K1+K2))
      (fun x=>if axial then (x i)^4*unitWindowJetDot z z x+
        8*(x i)^3*z x*partialDeriv i z x+16*(x i)^2*(z x)^2
        else unitWindowJetDot z z x):=by
    cases axial
    · exact rep_mono hS (le_max_left S (K0+K1+K2))
    · change Rep (m:=m) (α:=α) K (max S (K0+K1+K2))
        (fun x=>(x i)^4*unitWindowJetDot z z x+
          8*(x i)^3*z x*partialDeriv i z x+16*(x i)^2*(z x)^2)
      have hY:Rep (m:=m) (α:=α) K d (fun x=>x i):=Hd K hK
      have hY2:Rep (m:=m) (α:=α) K y2 (fun x=>(x i)^2):=
        rep_congr (rep_mul hα hY hY) (fun x _=>by ring)
      have hY3:Rep (m:=m) (α:=α) K y3 (fun x=>(x i)^3):=
        rep_congr (rep_mul hα hY2 hY) (fun x _=>by ring)
      have hY4:Rep (m:=m) (α:=α) K y4 (fun x=>(x i)^4):=
        rep_congr (rep_mul hα hY2 hY2) (fun x _=>by ring)
      have hz':Rep (m:=m) (α:=α) K (2*N) z:=rep_high hα z hz
      have hZ2:Rep (m:=m) (α:=α) K Z2 (fun x=>(z x)^2):=
        rep_congr (rep_mul hα hz' hz') (fun x _=>by ring)
      have h0:Rep (m:=m) (α:=α) K K0 (fun x=>(x i)^4*unitWindowJetDot z z x):=
        rep_mul hα hY4 hS
      have h1':Rep (m:=m) (α:=α) K K1
          (fun x=>8*((x i)^3*z x*partialDeriv i z x)):=by
        have H:=rep_smul 8 (rep_mul hα (rep_mul hα hY3 hz')
          (rep_derivative (K:=K) z hz i))
        simpa only [abs_of_nonneg (by norm_num:0≤(8:ℝ)),K1,P] using H
      have h2':Rep (m:=m) (α:=α) K K2 (fun x=>16*((x i)^2*(z x)^2)):=by
        have H:=rep_smul 16 (rep_mul hα hY2 hZ2)
        simpa only [abs_of_nonneg (by norm_num:0≤(16:ℝ)),K2,P] using H
      refine rep_mono (rep_congr (rep_add (rep_add h0 h1') h2') ?_) (le_max_right _ _)
      intro x _
      ring
  exact rep_congr (rep_mul hα hW' hpoly) (fun x _=>rfl)

/-- Actual lower-order drift/source in either the regular axial logarithm
or regular lapse logarithm. The normal quotient input is zero if that
normal is absent. Otherwise it denotes the true normal derivative of q
divided by its normal coordinate. -/
def unitWindowRegularLogSource (lapse:Bool)(q f Q T hq:Euclidean 2→ℝ)(x:Euclidean 2):ℝ :=
  -Q x/2+(if lapse then 2 else -2)*T x-unitWindowJetDot q f x/q x-hq x/q x

/-- Uniform source algebra for either regular logarithm, from actual
positive density and explicit lower-order normal quotient data. -/
theorem unitWindow_regular_log_source_uniform (hα:α≤1)(lapse:Bool){a N:ℝ}(ha:0<a)(hN:0≤N):
    ∃C≥0,∀(q f:B (m+1) α),‖q‖≤N→‖f‖≤N→
      ∀(Q T hq:B m α),‖Q‖≤N→‖T‖≤N→‖hq‖≤N→
      ∀K:Set Plane,(∀x∈K,a≤q x)→
        ∃F:B m α,EqOn (F:Plane→ℝ) (unitWindowRegularLogSource lapse q f Q T hq) K∧‖F‖≤C:=by
  obtain ⟨A,hA,HA⟩:=exists_reciprocal_rep_uniform (m:=m) hα ha hN
  let P:=productCost m
  have hP:0≤P:=by dsimp [P,productCost];positivity
  let L:ℝ:=if lapse then 2 else -2
  let C:=|-(1/2:ℝ)| *N+|L| *N+P*(2*(P*N*N))*A+P*N*A
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro q f hq hf Q T h hnQ hnT hnH K hpos
  have hrec:=HA q hq K hpos
  have hD:=rep_dot (K:=K) hα q f hq hf
  have h0:=rep_smul (-(1/2:ℝ)) (rep_input (K:=K) Q hnQ)
  have h1:=rep_smul L (rep_input (K:=K) T hnT)
  have h2:=rep_mul hα hD hrec
  have h3:=rep_mul hα (rep_input (K:=K) h hnH) hrec
  refine rep_congr (rep_sub (rep_sub (rep_add h0 h1) h2) h3) ?_
  intro x _
  unfold unitWindowRegularLogSource L
  simp only [div_eq_mul_inv]
  ring

/-- The literal fourth-twist source. At a chart without the angular
axis, both normal quotient inputs can instead be zero, with z then the
twist field itself. -/
def unitWindowFourthTwistSource (q v z hq hv:Euclidean 2→ℝ)(x:Euclidean 2):ℝ :=
  -unitWindowJetDot q z x/q x+4*unitWindowJetDot v z x-
    4*z x*(hq x/q x-4*hv x)

/-- Uniform lower-order fourth-twist (or unweighted twist) source. -/
theorem unitWindow_fourth_twist_source_uniform (hα:α≤1){a N:ℝ}(ha:0<a)(hN:0≤N):
    ∃C≥0,∀(q v z:B (m+1) α),‖q‖≤N→‖v‖≤N→‖z‖≤N→
      ∀(hq hv:B m α),‖hq‖≤N→‖hv‖≤N→
      ∀K:Set Plane,(∀x∈K,a≤q x)→
        ∃F:B m α,EqOn (F:Plane→ℝ) (unitWindowFourthTwistSource q v z hq hv) K∧‖F‖≤C:=by
  obtain ⟨A,hA,HA⟩:=exists_reciprocal_rep_uniform (m:=m) hα ha hN
  let P:=productCost m
  have hP:0≤P:=by dsimp [P,productCost];positivity
  let D:=2*(P*N*N)
  let C:=|- (1:ℝ)| *(P*D*A)+|(4:ℝ)| *D+|(4:ℝ)| *(P*(2*N)*(P*N*A+|(4:ℝ)| *N))
  refine ⟨C,by dsimp [C,D];positivity,?_⟩
  intro q v z hq hv hz hqc hvc hnQ hnV K hpos
  have hrec:=HA q hq K hpos
  have h0:=rep_smul (-1) (rep_mul hα (rep_dot (K:=K) hα q z hq hz) hrec)
  have h1:=rep_smul 4 (rep_dot (K:=K) hα v z hv hz)
  have h2:=rep_sub (rep_mul hα (rep_input (K:=K) hqc hnQ) hrec)
    (rep_smul 4 (rep_input (K:=K) hvc hnV))
  have h3:=rep_smul 4 (rep_mul hα (rep_high (K:=K) hα z hz) h2)
  refine rep_congr (rep_sub (rep_add h0 h1) h3) ?_
  intro x _
  unfold unitWindowFourthTwistSource
  simp only [div_eq_mul_inv]
  ring

/-- The ordinary signed conformal equation is formed only after the
regular fields have gained an order. Its two quotient inputs are the
actual active normal quotient derivatives of v and the lapse logarithm
respectively, or zero for an absent normal. -/
def unitWindowConformalSource (v l T hv hl:Euclidean 2→ℝ)(x:Euclidean 2):ℝ :=
  T x+hv x+hl x+unitWindowJetDot l v x

theorem unitWindow_conformal_source_uniform (hα:α≤1){N:ℝ}(hN:0≤N):
    ∃C≥0,∀(v l:B (m+1) α),‖v‖≤N→‖l‖≤N→
      ∀(T hv hl:B m α),‖T‖≤N→‖hv‖≤N→‖hl‖≤N→
      ∀K:Set Plane,
        ∃F:B m α,EqOn (F:Plane→ℝ) (unitWindowConformalSource v l T hv hl) K∧‖F‖≤C:=by
  let P:=productCost m
  have hP:0≤P:=by dsimp [P,productCost];positivity
  refine ⟨N+N+N+2*(P*N*N),by positivity,?_⟩
  intro v l hv hl T hvc hlc hT hnV hnL K
  exact rep_add (rep_add (rep_add (rep_input (K:=K) T hT)
    (rep_input (K:=K) hvc hnV)) (rep_input (K:=K) hlc hnL)) (rep_dot hα l v hl hv)

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
