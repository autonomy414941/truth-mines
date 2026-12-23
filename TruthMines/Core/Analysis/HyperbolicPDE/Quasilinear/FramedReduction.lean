module

public import TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.SymmetricPrincipal
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The framed first-order equation of the genuine quasilinear spacetime principal part
-/
@[expose] public section
set_option autoImplicit false
noncomputable section
open Matrix Set Filter
open scoped Matrix Matrix.Norms.Operator ContDiff Topology
namespace TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear

local notation "ST" => EuclideanSpace ℝ (Fin 4)
private abbrev ej (i:Fin 4) : ST := EuclideanSpace.single i (1:ℝ)
private abbrev part {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a:Fin 4) (f:ST→F) : ST→F := fun x=>chartJet f x a

private theorem normalized_principal_iff (M H:Matrix (Fin 4) (Fin 4) ℝ) (f:ℝ)
    (n : M 0 0≠0) (sm:M.IsSymm) (sh:∀ a b,H a b=H b a) :
    (∑ a,∑ b,M a b*H a b)=f ↔
      H 0 0=f/M 0 0+(∑ j,shiftSpeed M j*H j.succ 0)+
        ∑ j,∑ k,spatialBlock M j k*H j.succ k.succ := by
  let mixed := ∑ j:Fin 3,M 0 j.succ*H j.succ 0
  let spatial := ∑ j:Fin 3,∑ k:Fin 3,M j.succ k.succ*H j.succ k.succ
  have full : (∑ a,∑ b,M a b*H a b)=M 0 0*H 0 0+2*mixed+spatial := by
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
    have row (j:Fin 3) : (∑ b,M j.succ b*H j.succ b)=
        M j.succ 0*H j.succ 0+∑ k:Fin 3,M j.succ k.succ*H j.succ k.succ := Fin.sum_univ_succ _
    simp_rw [row,Finset.sum_add_distrib]
    have p : (∑ j:Fin 3, M 0 j.succ*H 0 j.succ)=mixed :=
      Finset.sum_congr rfl fun j _=>by rw [sh 0 j.succ]
    have q : (∑ j:Fin 3, M j.succ 0*H j.succ 0)=mixed :=
      Finset.sum_congr rfl fun j _=>by rw [sm.apply 0 j.succ]
    rw [p,q]
    dsimp only [spatial]
    ring
  have mixscale : M 0 0*(∑ j,shiftSpeed M j*H j.succ 0)= -(2*mixed) := by
    dsimp only [mixed]
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    unfold shiftSpeed
    field_simp
  have spatscale : M 0 0*(∑ j,∑ k,spatialBlock M j k*H j.succ k.succ)= -spatial := by
    dsimp only [spatial]
    rw [Finset.mul_sum,←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum,←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    change M 0 0*(M j.succ k.succ/(-M 0 0)*H j.succ k.succ)=_
    field_simp
  have source : M 0 0*(f/M 0 0)=f := by field_simp
  rw [full]
  constructor
  · intro hyp
    apply mul_left_cancel₀ n
    rw [mul_add,mul_add,source,mixscale,spatscale]
    linarith
  · intro hyp
    have eq:=congrArg (fun t:ℝ=>M 0 0*t) hyp
    rw [mul_add,mul_add,source,mixscale,spatscale] at eq
    linarith

/-- The scalar component of the honest framed spatial derivative `p=K∇u`. -/
def framedGradient (L:ST→SpatialFrame.Mat 3) (u:ST→ℝ) (i:Fin 3) (x:ST) : ℝ :=
  ∑ k:Fin 3,L x i k*chartJet u x k.succ

/-- Directional derivative of the coframe acting on an unframed spatial covector. -/
def frameVariation (L:ST→SpatialFrame.Mat 3) (a:Fin 4) (x:ST) (Z:Fin 3→ℝ) (i:Fin 3) : ℝ :=
  ∑ k:Fin 3,chartJet (fun y=>L y i k) x a*Z k

private theorem framedGradient_jet {L:ST→SpatialFrame.Mat 3} {u:ST→ℝ} {x:ST}
    (hL:∀ i k,DifferentiableAt ℝ (fun y=>L y i k) x) (hu:ContDiffAt ℝ 2 u x)
    (i:Fin 3) (a:Fin 4) :
    chartJet (framedGradient L u i) x a =
    frameVariation L a x (fun k=>chartJet u x k.succ) i+
      ∑ k:Fin 3, L x i k*chartJet (fun y=>chartJet u y k.succ) x a := by
  have fd := (hu.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero
  have dv (k:Fin 3) : DifferentiableAt ℝ (part k.succ u) x :=
    (ContinuousLinearMap.apply ℝ ℝ (ej k.succ)).differentiableAt.comp x fd
  have ds := HasFDerivAt.fun_sum (u:=Finset.univ) (fun (k:Fin 3) _=>
    ((hL i k).hasFDerivAt.mul (dv k).hasFDerivAt))
  change fderiv ℝ (fun y=>∑ k:Fin 3,L y i k*part k.succ u y) x (ej a)=_
  simp only [Pi.mul_apply] at ds
  rw [ds.fderiv, _root_.sum_apply]
  unfold frameVariation
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul]
  change L x i k*part a (part k.succ u) x+part k.succ u x*part a (fun y=>L y i k) x=_
  change _=part a (fun y=> L y i k) x*part k.succ u x+L x i k*part a (part k.succ u) x
  ring


/-- Velocity and the three framed gradient components of a scalar field. -/
def framedState (L:ST→SpatialFrame.Mat 3) (u:ST→ℝ) : Option (Fin 3)→ST→ℝ
  | none => fun x=>chartJet u x 0
  | some i => framedGradient L u i

/-- True first derivatives of a spacetime coframe, before any equation is imposed. -/
def coframeJet (L:ST→SpatialFrame.Mat 3) (x:ST) (a:Fin 4) : SpatialFrame.Mat 3 :=
  Matrix.of fun i k=>chartJet (fun y=>L y i k) x a

/-- Lower-order terms for one scalar component of the first-order system. The source
has the undivided nondivergence sign, and every correction differentiates the coframe,
never a component of the first-order unknown. -/
def framedSource (M:Matrix (Fin 4) (Fin 4) ℝ) (K:SpatialFrame.Mat 3)
    (dK:Fin 4→SpatialFrame.Mat 3) (Z:Fin 3→ℝ) (f:ℝ) : Option (Fin 3)→ℝ
  | none => f/M 0 0-∑ j,∑ i,K i j*(dK j.succ *ᵥ Z) i
  | some i => (dK 0 *ᵥ Z) i

/-- Nondivergence system in the framed state, evaluated with the actual differentiated
field. The original spatial gradient is recovered from `D p`; first derivatives on the
right of the principal term are of the first-order state alone. -/
def firstOrderRate (M:Matrix (Fin 4) (Fin 4) ℝ) (K D:SpatialFrame.Mat 3)
    (dK:Fin 4→SpatialFrame.Mat 3) (f:ℝ) (P:Option (Fin 3)→ST→ℝ) (x:ST) (a:Option (Fin 3)) : ℝ :=
  (∑ j, (principalFlux (shiftSpeed M) K j *ᵥ (fun b=>chartJet (P b) x j.succ)) a)+
    framedSource M K dK (D *ᵥ fun i=>P (some i) x) f a

/-- At every point where the coframe factors the true normalized spatial block,
the second-order scalar equation is equivalent to all four explicit symmetric
first-order equations for the velocity and framed gradient, including the coframe
derivative terms and arbitrary mixed time-space coefficients. -/
theorem principalValue_iff_framed (M:Matrix (Fin 4) (Fin 4) ℝ)
    (L:ST→SpatialFrame.Mat 3) (D:SpatialFrame.Mat 3) (u:ST→ℝ) (x:ST) (f:ℝ)
    (n:M 0 0≠0) (sm:M.IsSymm) (gram:(L x)ᵀ*L x=spatialBlock M) (inv:D*L x=1)
    (hL:∀ i k,DifferentiableAt ℝ (fun y=>L y i k) x) (hu:ContDiffAt ℝ 2 u x) :
    principalValue M u x=f ↔ ∀ a,
      chartJet (framedState L u a) x 0=
        firstOrderRate M (L x) D (coframeJet L x) f (framedState L u) x a := by
  let H : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun a b=>chartJet (fun y=>chartJet u y b) x a
  let Z := fun k:Fin 3=>chartJet u x k.succ
  let V := framedState L u
  have sh (a b:Fin 4) : H a b=H b a := chartJet_comm hu a b
  have eqnorm := normalized_principal_iff M H f n sm sh
  change principalValue M u x=f ↔ _ at eqnorm
  have recover : (D *ᵥ fun i=>V (some i) x)=Z := by
    change D *ᵥ ((L x) *ᵥ Z)=Z
    rw [Matrix.mulVec_mulVec,inv,Matrix.one_mulVec]
  have dj (a:Fin 4) (i:Fin 3) : (coframeJet L x a *ᵥ Z) i=frameVariation L a x Z i := rfl
  have gij (j k:Fin 3) : (∑ i,L x i j*L x i k)=spatialBlock M j k := by
    exact congrArg (fun B:SpatialFrame.Mat 3=>B j k) gram
  have sj (j:Fin 3) : (∑ i,L x i j*(∑ k:Fin 3,L x i k*H j.succ k.succ)) =
      ∑ k:Fin 3,spatialBlock M j k*H j.succ k.succ := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    simp_rw [←mul_assoc]
    rw [←Finset.sum_mul,gij]
  have product (j:Fin 3) :
      (∑ i,L x i j*chartJet (V (some i)) x j.succ)=
        (∑ i,L x i j*frameVariation L j.succ x Z i)+∑ k:Fin 3,spatialBlock M j k*H j.succ k.succ := by
    rw [←sj,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [←mul_add]
    exact congrArg (fun z:ℝ=>L x i j*z) (framedGradient_jet hL hu i j.succ)
  have vflux (j:Fin 3) :
      (principalFlux (shiftSpeed M) (L x) j *ᵥ (fun b=>chartJet (V b) x j.succ)) none =
      shiftSpeed M j*H j.succ 0+((∑ i,L x i j*frameVariation L j.succ x Z i)+
        ∑ k:Fin 3,spatialBlock M j k*H j.succ k.succ) := by
    rw [principalFlux_velocity,product]
    rfl
  have velRight : firstOrderRate M (L x) D (coframeJet L x) f V x none =
      f/M 0 0+(∑ j,shiftSpeed M j*H j.succ 0)+∑ j,∑ k,spatialBlock M j k*H j.succ k.succ := by
    unfold firstOrderRate
    simp_rw [vflux,Finset.sum_add_distrib]
    rw [recover]
    simp only [framedSource,dj]
    ring
  have grad (i:Fin 3) : chartJet (V (some i)) x 0=
      firstOrderRate M (L x) D (coframeJet L x) f V x (some i) := by
    unfold firstOrderRate
    simp_rw [principalFlux_gradient]
    rw [recover]
    change chartJet (framedGradient L u i) x 0 =
      (∑ j:Fin 3,L x i j*H j.succ 0)+(coframeJet L x 0 *ᵥ Z) i
    rw [framedGradient_jet hL hu,dj,add_comm]
    apply congrArg (fun z:ℝ=>z+frameVariation L 0 x Z i)
    exact Finset.sum_congr rfl fun j _=>congrArg (fun z:ℝ=>L x i j*z) (sh 0 j.succ)
  constructor
  · intro wave a
    cases a with
    | none => exact (eqnorm.1 wave).trans velRight.symm
    | some i => exact grad i
  · intro first
    exact eqnorm.2 ((first none).trans velRight)


local notation "FV" => EuclideanSpace ℝ

private theorem component_jet {m:ℕ} (u:ST→FV (Fin m)) {x:ST}
    (d:DifferentiableAt ℝ u x) (a:Fin 4) (i:Fin m) :
    chartJet (fun y=>u y i) x a = (chartJet u x a) i := by
  let l : FV (Fin m)→L[ℝ]ℝ := EuclideanSpace.proj i
  change fderiv ℝ (l ∘ u) x (ej a)=l (fderiv ℝ u x (ej a))
  rw [(l.hasFDerivAt.comp x d.hasFDerivAt).fderiv]
  rfl

/-- Framed Cauchy variables for every component of a vector field. -/
def waveFrame {m:ℕ} (K:ST×FV (Fin m)→SpatialFrame.Mat 3) (u:ST→FV (Fin m))
    (a:Option (Fin 3)) (x:ST) : FV (Fin m) :=
  WithLp.toLp 2 fun c=>framedState (fun y=>K (y,u y)) (fun y=>u y c) a x

/-- Reconstruct all four vector-valued first derivatives from velocity and a possibly
independent framed gradient field. -/
def recoveredJet {m:ℕ} (D:SpatialFrame.Mat 3) (P:Option (Fin 3)→ST→FV (Fin m))
    (x:ST) : Fin 4→FV (Fin m) :=
  Fin.cases (P none x) (fun k=>WithLp.toLp 2 (fun c=> (D *ᵥ fun i=>P (some i) x c) k))

private theorem recoveredJet_waveFrame {m:ℕ} (K:ST×FV (Fin m)→SpatialFrame.Mat 3)
    (u:ST→FV (Fin m)) (x:ST) (D:SpatialFrame.Mat 3) (inv:D*K (x,u x)=1)
    (d:DifferentiableAt ℝ u x) : recoveredJet D (waveFrame K u) x=chartJet u x := by
  funext a
  induction a using Fin.cases with
  | zero =>
    ext c
    exact component_jet u d 0 c
  | succ k =>
    ext c
    let grad:=fun j:Fin 3=>chartJet (fun y=>u y c) x j.succ
    change (D *ᵥ (K (x,u x) *ᵥ grad)) k=_
    rw [Matrix.mulVec_mulVec,inv,Matrix.one_mulVec]
    exact component_jet u d k.succ c

/-- Differentiate a state-dependent coefficient *as a coefficient field*, using the
reconstructed first jet. Thus the lower-order right-hand side needs no derivative
of the independent first-order unknown. -/
def phaseCoframeJet {m:ℕ} (K:ST×FV (Fin m)→SpatialFrame.Mat 3) (x:ST) (v:FV (Fin m))
    (J:Fin 4→FV (Fin m)) (a:Fin 4) : SpatialFrame.Mat 3 :=
  Matrix.of fun i k=>fderiv ℝ (fun z=>K z i k) (x,v) (EuclideanSpace.single a (1:ℝ), J a)

private theorem coframeJet_composition {m:ℕ} (K:ST×FV (Fin m)→SpatialFrame.Mat 3)
    (u:ST→FV (Fin m)) (x:ST) (hu:DifferentiableAt ℝ u x)
    (hk:∀ i k,DifferentiableAt ℝ (fun z=>K z i k) (x,u x)) :
    coframeJet (fun y=>K (y,u y)) x=phaseCoframeJet K x (u x) (chartJet u x) := by
  funext a
  ext i k
  have h := (hk i k).hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk hu.hasFDerivAt)
  change fderiv ℝ ((fun z:ST×FV (Fin m)=>K z i k) ∘ (fun y=>(id y,u y))) x (ej a)=_
  rw [h.fderiv]
  rfl

/-- The quasilinear symmetric first-order system, on the actual position, value and
independent framed state. Its coefficients and sources do not assume the compatibility
condition `p=K∇u` and the time-space coefficients remain unrestricted. -/
def FirstOrderWaveAt {m:ℕ} (A:Principal m) (F:Source m)
    (K D:ST×FV (Fin m)→SpatialFrame.Mat 3) (u:ST→FV (Fin m))
    (P:Option (Fin 3)→ST→FV (Fin m)) (x:ST) : Prop :=
  chartJet u x 0=P none x ∧
  let J:=recoveredJet (D (x,u x)) P x
  ∀ (c:Fin m) (a:Option (Fin 3)), chartJet (fun y=>P a y c) x 0=
    firstOrderRate (A (x,u x)) (K (x,u x)) (D (x,u x)) (phaseCoframeJet K x (u x) J)
      ((F (x,u x,J)) c) (fun b y=>P b y c) x a

/-- For actual C² vector-valued solutions the second-order quasilinear equation is
equivalent, component by component, to the symmetric first-order system. The coframe
and inverse here are precisely of the type furnished by `coefficient_frames`. -/
theorem waveEquation_iff_firstOrder {m:ℕ} (A:Principal m) (F:Source m)
    (K D:ST×FV (Fin m)→SpatialFrame.Mat 3) (u:ST→FV (Fin m)) (x:ST)
    (hu:ContDiffAt ℝ 2 u x) (hk:∀ i k,DifferentiableAt ℝ (fun z=>K z i k) (x,u x))
    (n:A (x,u x) 0 0≠0) (sm:(A (x,u x)).IsSymm)
    (gram:(K (x,u x))ᵀ*K (x,u x)=spatialBlock (A (x,u x))) (inv:D (x,u x)*K (x,u x)=1) :
    WaveEquation A F u x ↔ FirstOrderWaveAt A F K D u (waveFrame K u) x := by
  let L:=fun y=>K (y,u y)
  have du:=hu.differentiableAt (by norm_num)
  have dl (i k:Fin 3) : DifferentiableAt ℝ (fun y=>L y i k) x := by
    change DifferentiableAt ℝ ((fun z:ST×FV (Fin m)=>K z i k) ∘ (fun y=>(id y,u y))) x
    exact (hk i k).comp x (differentiableAt_id.prodMk du)
  have sj (c:Fin m) : ContDiffAt ℝ 2 (fun y=>u y c) x :=
    (EuclideanSpace.proj c : FV (Fin m)→L[ℝ]ℝ).contDiff.contDiffAt.comp x hu
  have jets:=recoveredJet_waveFrame K u x (D (x,u x)) inv du
  have dK:=coframeJet_composition K u x du hk
  have scalar (c:Fin m) := principalValue_iff_framed (A (x,u x)) L (D (x,u x))
    (fun y=>u y c) x (F (x,u x,chartJet u x) c) n sm gram inv dl (sj c)
  unfold FirstOrderWaveAt
  simp only [jets,←dK]
  constructor
  · intro h
    refine ⟨?_,fun c=> (scalar c).1 (h c)⟩
    ext c
    exact (component_jet u du 0 c).symm
  · intro h c
    exact (scalar c).2 (h.2 c)


/-- Spatial compatibility defect for one scalar wave component in an independently
evolved first-order field. -/
def componentDefect (L:ST→SpatialFrame.Mat 3) (u:ST→ℝ) (P:Option (Fin 3)→ST→ℝ)
    (x:ST) (i:Fin 3) : ℝ := P (some i) x-framedGradient L u i x

private theorem frameGradient_diff {L:ST→SpatialFrame.Mat 3} {u:ST→ℝ} {x:ST}
    (hL:∀ i k,DifferentiableAt ℝ (fun y=>L y i k) x) (hu:ContDiffAt ℝ 2 u x) (i:Fin 3) :
    DifferentiableAt ℝ (framedGradient L u i) x := by
  have fd := (hu.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero
  have dv (k:Fin 3) : DifferentiableAt ℝ (part k.succ u) x :=
    (ContinuousLinearMap.apply ℝ ℝ (ej k.succ)).differentiableAt.comp x fd
  exact DifferentiableAt.fun_sum fun k _ => (hL i k).fun_mul (dv k)

/-- The gradient constraint obeys an exact homogeneous pointwise ODE. Only the
time derivative `(dK)₀` needs to be evaluated on the true time velocity; the
unreconstructed spatial derivative of `u` is not an assumption on the evolved state. -/
theorem componentDefect_rate (M:Matrix (Fin 4) (Fin 4) ℝ) (L:ST→SpatialFrame.Mat 3)
    (D:SpatialFrame.Mat 3) (dK:Fin 4→SpatialFrame.Mat 3) (u:ST→ℝ)
    (P:Option (Fin 3)→ST→ℝ) (x:ST) (f:ℝ)
    (hu:ContDiffAt ℝ 2 u x) (hL:∀ i k,DifferentiableAt ℝ (fun y=>L y i k) x)
    (hp:∀ i,DifferentiableAt ℝ (P (some i)) x)
    (hv:P none =ᶠ[𝓝 x] fun y=>chartJet u y 0) (inv:D*L x=1) (d0:dK 0=coframeJet L x 0)
    (rate:∀ i,chartJet (P (some i)) x 0=firstOrderRate M (L x) D dK f P x (some i)) (i:Fin 3) :
    chartJet (fun y=>componentDefect L u P y i) x 0 =
      ((coframeJet L x 0*D) *ᵥ componentDefect L u P x) i := by
  let B:=coframeJet L x 0
  let G:=fun j:Fin 3=>chartJet u x j.succ
  let Gp:=fun i:Fin 3=>P (some i) x
  have rhs : ((B*D)*ᵥ (Gp-(L x)*ᵥ G)) i=(B*ᵥ(D*ᵥGp)) i-(B*ᵥG) i := by
    rw [←Matrix.mulVec_mulVec,Matrix.mulVec_sub,Matrix.mulVec_mulVec,inv,Matrix.one_mulVec,
      Matrix.mulVec_sub]
    rfl
  have vel (j:Fin 3) : chartJet (P none) x j.succ=chartJet (fun y=>chartJet u y j.succ) x 0 := by
    have e : chartJet (P none) x j.succ=chartJet (fun y=>chartJet u y 0) x j.succ :=
      congrArg (fun l:ST→L[ℝ]ℝ=>l (ej j.succ)) hv.fderiv_eq
    exact e.trans (chartJet_comm hu j.succ 0)
  have ds : chartJet (fun y=>componentDefect L u P y i) x 0=
      chartJet (P (some i)) x 0-chartJet (framedGradient L u i) x 0 := by
    change fderiv ℝ (fun y=>P (some i) y-framedGradient L u i y) x (ej 0)=_
    rw [fderiv_fun_sub (hp i) (frameGradient_diff hL hu i)]
    rfl
  rw [ds,rate i,framedGradient_jet hL hu i 0]
  change firstOrderRate M (L x) D dK f P x (some i)-
    (frameVariation L 0 x G i+_) = ((B*D)*ᵥ(Gp-(L x)*ᵥG)) i
  rw [rhs]
  unfold firstOrderRate
  simp_rw [principalFlux_gradient,vel]
  simp only [framedSource,d0]
  change _+ (B*ᵥ(D*ᵥGp)) i - ((B*ᵥG) i+_)=(B*ᵥ(D*ᵥGp)) i-(B*ᵥG) i
  ring


/-- The true gradient defect in the quasilinear vector system, as a spatial covector
for each wave component. -/
def waveDefect {m:ℕ} (K:ST×FV (Fin m)→SpatialFrame.Mat 3) (u:ST→FV (Fin m))
    (P:Option (Fin 3)→ST→FV (Fin m)) (c:Fin m) (x:ST) : Fin 3→ℝ :=
  componentDefect (fun y=>K (y,u y)) (fun y=>u y c) (fun a y=>P a y c) x

/-- An independent solution of the *actual nonlinear system* has constraint ODE
`∂ₜ(p-K∇u)=(∂ₜK)D(p-K∇u)`. This holds before assuming the constraint. -/
theorem firstOrderWaveAt_defect_rate {m:ℕ} (A:Principal m) (F:Source m)
    (K D:ST×FV (Fin m)→SpatialFrame.Mat 3) (u:ST→FV (Fin m))
    (P:Option (Fin 3)→ST→FV (Fin m)) {N:Set ST} (oN:IsOpen N) (x:ST) (hx:x∈N)
    (hu:ContDiffOn ℝ 2 u N) (hp:∀ i,DifferentiableAt ℝ (P (some i)) x)
    (hk:∀ i k,DifferentiableAt ℝ (fun z=>K z i k) (x,u x))
    (inv:D (x,u x)*K (x,u x)=1) (sys:∀ y∈N, FirstOrderWaveAt A F K D u P y)
    (c:Fin m) (i:Fin 3) :
    chartJet (fun y=>waveDefect K u P c y i) x 0=
      ((coframeJet (fun y=>K (y,u y)) x 0*D (x,u x))*ᵥ waveDefect K u P c x) i := by
  let L:=fun y=>K (y,u y)
  let J:=recoveredJet (D (x,u x)) P x
  let projc : FV (Fin m)→L[ℝ]ℝ := EuclideanSpace.proj c
  have smooth (y:ST) (hy:y∈N) : ContDiffAt ℝ 2 u y := hu.contDiffAt (oN.mem_nhds hy)
  have du (y:ST) (hy:y∈N) := (smooth y hy).differentiableAt (by norm_num)
  have hL (a k:Fin 3) : DifferentiableAt ℝ (fun y=>L y a k) x := by
    change DifferentiableAt ℝ ((fun z:ST×FV (Fin m)=>K z a k) ∘ (fun y=>(id y,u y))) x
    exact (hk a k).comp x (differentiableAt_id.prodMk (du x hx))
  have pc (a:Fin 3) : DifferentiableAt ℝ (fun y=>P (some a) y c) x :=
    projc.differentiableAt.comp x (hp a)
  have ev : (fun y=>P none y c) =ᶠ[𝓝 x] fun y=>chartJet (fun z=>u z c) y 0 := by
    filter_upwards [oN.mem_nhds hx] with y hy
    exact (congrArg projc (sys y hy).1.symm).trans (component_jet u (du y hy) 0 c).symm
  have cd : phaseCoframeJet K x (u x) J 0=coframeJet L x 0 := by
    rw [coframeJet_composition K u x (du x hx) hk]
    ext i k
    change fderiv ℝ (fun z=>K z i k) (x,u x) (ej 0,P none x)=_
    rw [←(sys x hx).1]
    rfl
  exact componentDefect_rate (A (x,u x)) L (D (x,u x)) (phaseCoframeJet K x (u x) J)
    (fun y=>u y c) (fun a y=>P a y c) x (F (x,u x,J) c) (projc.contDiff.contDiffAt.comp x (smooth x hx))
    hL pc ev inv cd (fun j=>(sys x hx).2 c (some j)) i

private def matrixOnCovectors : SpatialFrame.Mat 3→L[ℝ] (Fin 3→ℝ)→L[ℝ](Fin 3→ℝ) :=
  ((LinearMap.toContinuousLinearMap : ((Fin 3→ℝ)→ₗ[ℝ](Fin 3→ℝ))≃ₗ[ℝ]
    ((Fin 3→ℝ)→L[ℝ](Fin 3→ℝ))).toLinearMap.comp (Matrix.mulVecBilin ℝ ℝ)).toContinuousLinearMap

private theorem homogeneous_matrix_unique {a b t₀:ℝ} (ht:t₀∈Ioo a b)
    (Q:ℝ→Fin 3→ℝ) (B:ℝ→SpatialFrame.Mat 3) (hB:ContinuousOn B (Icc a b))
    (der:∀ t∈Icc a b,HasDerivAt Q (B t *ᵥ Q t) t) (ini:Q t₀=0) :
    ∀ t∈Icc a b,Q t=0 := by
  have cont := matrixOnCovectors.continuous.comp_continuousOn hB
  obtain ⟨C,hC⟩:=isCompact_Icc.bddAbove_image cont.norm
  let bound:=C.toNNReal
  have lip (t:ℝ) (ht:t∈Ioo a b) : LipschitzOnWith bound (fun q:Fin 3→ℝ=>B t *ᵥ q) univ := by
    have normB : ‖matrixOnCovectors (B t)‖≤C := hC (mem_image_of_mem _ (Ioo_subset_Icc_self ht))
    have cmp : ‖matrixOnCovectors (B t)‖₊≤bound := by
      change ‖matrixOnCovectors (B t)‖≤(C.toNNReal:ℝ)
      exact normB.trans (Real.le_coe_toNNReal C)
    exact ((matrixOnCovectors (B t)).lipschitzWith.weaken cmp).lipschitzOnWith
  have same : EqOn Q (fun _=>0) (Icc a b) := ODE_solution_unique_of_mem_Icc
    (v:=fun t q=>B t *ᵥ q) (s:=fun _=>univ) lip ht
    (fun t h=>(der t h).continuousAt.continuousWithinAt)
    (fun t h=>der t (Ioo_subset_Icc_self h)) (fun _ _=>mem_univ _)
    continuousOn_const (fun t _=>by simpa using hasDerivAt_const t (0:Fin 3→ℝ))
    (fun _ _=>mem_univ _) ini
  exact fun t h=>same h


private def entryOp (i k:Fin 3) : SpatialFrame.Mat 3→L[ℝ]ℝ :=
  (Matrix.entryLinearMap ℝ ℝ i k).toContinuousLinearMap

set_option backward.isDefEq.respectTransparency false in
/-- A defect initially zero remains zero along the whole two-sided time segment of
an independently evolved solution. The needed coefficient bound is derived from
smoothness on the actual compact segment, not postulated as a bound for the solution. -/
theorem waveDefect_zero_on_time_segment {m:ℕ} (A:Principal m) (F:Source m)
    (K D:ST×FV (Fin m)→SpatialFrame.Mat 3) (u:ST→FV (Fin m))
    (P:Option (Fin 3)→ST→FV (Fin m)) {N:Set ST} (oN:IsOpen N)
    (hu:ContDiffOn ℝ 2 u N) (hp:∀ x∈N,∀ i,DifferentiableAt ℝ (P (some i)) x)
    (hk:∀ x∈N,ContDiffAt ℝ 1 K (x,u x)) (hd:∀ x∈N,ContinuousAt D (x,u x))
    (inv:∀ x∈N,D (x,u x)*K (x,u x)=1) (sys:∀ y∈N,FirstOrderWaveAt A F K D u P y)
    (p:ST) {a b t₀:ℝ} (ht:t₀∈Ioo a b) (c:Fin m)
    (inside:∀ t∈Icc a b,p+t • EuclideanSpace.single 0 (1:ℝ)∈N)
    (ini:waveDefect K u P c (p+t₀ • EuclideanSpace.single 0 (1:ℝ))=0) :
    ∀ t∈Icc a b,waveDefect K u P c (p+t • EuclideanSpace.single 0 (1:ℝ))=0 := by
  let γ:=fun t:ℝ=>p+t • ej 0
  let L:=fun x=>K (x,u x)
  let B:=fun t=> (fderiv ℝ L (γ t) (ej 0))*D (γ t,u (γ t))
  let Q:=fun t=>waveDefect K u P c (γ t)
  have path (t:ℝ) : HasDerivAt γ (ej 0) t := by
    simpa [γ,Function.id_def] using ((hasDerivAt_id t).smul_const (ej 0)).const_add p
  have u2 (x:ST) (hx:x∈N) := hu.contDiffAt (oN.mem_nhds hx)
  have graph (x:ST) (hx:x∈N) : ContDiffAt ℝ 1 (fun y=>(y,u y)) x :=
    contDiffAt_id.prodMk ((u2 x hx).of_le (by norm_num))
  have L1 (x:ST) (hx:x∈N) : ContDiffAt ℝ 1 L x := (hk x hx).comp x (graph x hx)
  have entry (x:ST) (hx:x∈N) (i k:Fin 3) : DifferentiableAt ℝ (fun z=>K z i k) (x,u x) :=
    (entryOp i k).differentiableAt.comp _ ((hk x hx).differentiableAt one_ne_zero)
  have dL (x:ST) (hx:x∈N) (i k:Fin 3) : DifferentiableAt ℝ (fun y=>L y i k) x :=
    (entryOp i k).differentiableAt.comp x ((L1 x hx).differentiableAt one_ne_zero)
  have derivMatch (x:ST) (hx:x∈N) : coframeJet L x 0=fderiv ℝ L x (ej 0) := by
    ext i k
    change fderiv ℝ ((entryOp i k) ∘ L) x (ej 0)=(entryOp i k) (fderiv ℝ L x (ej 0))
    rw [((entryOp i k).hasFDerivAt.comp x ((L1 x hx).differentiableAt one_ne_zero).hasFDerivAt).fderiv]
    rfl
  have contB : ContinuousOn B (Icc a b) := by
    intro t h
    have xN:=inside t h
    have lcont := ((L1 (γ t) xN).continuousAt_fderiv one_ne_zero).clm_apply
      (continuousAt_const (y:=ej 0))
    have dcont : ContinuousAt (D ∘ (fun y:ST=>(y,u y))) (γ t) :=
      (hd (γ t) xN).comp (f:=fun y:ST=>(y,u y)) (graph (γ t) xN).continuousAt
    exact ((lcont.mul dcont).comp (path t).continuousAt).continuousWithinAt
  apply homogeneous_matrix_unique ht Q B contB _ ini
  intro t h
  have xN:=inside t h
  apply hasDerivAt_pi.2
  intro i
  let projc:FV (Fin m)→L[ℝ]ℝ:=EuclideanSpace.proj c
  have dP : DifferentiableAt ℝ (fun y=>P (some i) y c) (γ t) :=
    projc.differentiableAt.comp _ (hp _ xN i)
  have dG:=frameGradient_diff (dL (γ t) xN) (projc.contDiff.contDiffAt.comp _ (u2 (γ t) xN)) i
  have dQ : DifferentiableAt ℝ (fun x=>waveDefect K u P c x i) (γ t) := dP.fun_sub dG
  have ode := firstOrderWaveAt_defect_rate A F K D u P oN (γ t) xN hu (hp _ xN)
    (entry _ xN) (inv _ xN) sys c i
  rw [derivMatch _ xN] at ode
  change HasDerivAt (fun t=>waveDefect K u P c (γ t) i) ((B t*ᵥQ t) i) t
  rw [←show chartJet (fun y=>waveDefect K u P c y i) (γ t) 0=(B t*ᵥQ t) i from ode]
  exact dQ.hasFDerivAt.comp_hasDerivAt t (path t)

end TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
