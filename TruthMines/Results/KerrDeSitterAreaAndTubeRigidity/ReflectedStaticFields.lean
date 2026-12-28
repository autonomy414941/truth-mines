module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.ReflectedRadial
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.PhysicalHorizonRigidity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! # The two marked static solutions -/
@[expose] public noncomputable section
open Set Filter Real
open scoped Topology ContDiff
set_option linter.unusedSimpArgs false
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian.SdS

def flds (r u : ℝ→ℝ) : VacuumFields :=
  ⟨fun p=>u p.1,fun p=>r p.1*sin p.2,fun p=>log (r p.1),fun _=>0⟩

theorem lift1 {f : ℝ→ℝ} (df : Differentiable ℝ f) :
    dxConformal (fun p=>f p.1)=(fun p=>deriv f p.1) ∧
    dyConformal (fun p=>f p.1)=(fun _=>0) := by
  constructor <;> funext p
  · exact (slice_time ((df p.1).comp p differentiableAt_fst)).unique (df p.1).hasDerivAt
  · exact (slice_space ((df p.1).comp p differentiableAt_fst)).unique (hasDerivAt_const p.2 (f p.1))

theorem liftprod {f g : ℝ→ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    dxConformal (fun p=>f p.1*g p.2)=(fun p=>deriv f p.1*g p.2) ∧
    dyConformal (fun p=>f p.1*g p.2)=(fun p=>f p.1*deriv g p.2) := by
  constructor <;> funext p
  · exact (slice_time (((hf p.1).comp p differentiableAt_fst).mul
      ((hg p.2).comp p differentiableAt_snd))).unique ((hf p.1).hasDerivAt.mul_const (g p.2))
  · exact (slice_space (((hf p.1).comp p differentiableAt_fst).mul
      ((hg p.2).comp p differentiableAt_snd))).unique ((hg p.2).hasDerivAt.const_mul (f p.1))

private theorem cst0 : dxConformal (fun _ : OrbitPlane=>(0:ℝ))=(fun _=>0) ∧
    dyConformal (fun _ : OrbitPlane=>(0:ℝ))=(fun _=>0) :=
  ⟨funext fun _=>directional_const _,funext fun _=>directional_const _⟩

def endX (C : RadClock) := C.time π
def faceX (C : RadClock) (rev : Bool) (x : ℝ) := if rev then endX C-x else x
def sgn (rev : Bool) : ℝ := if rev then -1 else 1
def profile (C : RadClock) (rev : Bool) := flds (R C ∘ faceX C rev) (U C ∘ faceX C rev)

theorem faceX_in (C : RadClock) (j : Bool) {x : ℝ} (h : x∈Ioo 0 (endX C)) :
    faceX C j x∈Ioo (C.time 0) (C.time π) := by
  rw [C.zero]; cases j <;> simp only [faceX,Bool.false_eq_true,↓reduceIte] <;> dsimp [endX] at * <;> constructor <;> linarith [h.1,h.2]
private theorem faceX_deriv (C : RadClock) (j : Bool) (x : ℝ) : HasDerivAt (faceX C j) (sgn j) x := by
  cases j
  · exact hasDerivAt_id x
  · change HasDerivAt (fun z:ℝ=>endX C-z) (-1) x
    simpa using (hasDerivAt_id x).const_sub (endX C)
theorem faceX_smooth (C : RadClock) (j : Bool) (n : ℕ) : ContDiff ℝ n (faceX C j) := by
  cases j
  · exact contDiff_id
  · exact contDiff_const.sub contDiff_id
private theorem sgSq (j : Bool) : sgn j*sgn j=1 := by cases j <;> norm_num [sgn]

theorem jets (C : RadClock) (j : Bool) {x : ℝ} (hx : x∈Ioo 0 (endX C)) :
    let r:=R C ∘ faceX C j; let u:=U C ∘ faceX C j; let A:=fun x=>log (r x)
    deriv r x=sgn j*u x*r x ∧ deriv u x=sgn j*P (r x) ∧ deriv A x=sgn j*u x ∧
    deriv (deriv r) x=B (r x) ∧ deriv (deriv u) x= -(u x*r x)*(3/(7*(r x)^2)+2*r x/7) ∧
    deriv (deriv A) x=P (r x) := by
  intro r u A
  let T:=faceX C j
  let e:=sgn j
  have ix:=faceX_in C j hx
  have rn (z : ℝ) : R C (T z)≠0 := by linarith [(radius_bounds C (T z)).1]
  have dr (z) : HasDerivAt r (D C (T z)*e) z := (radDeriv C _).comp z (faceX_deriv C j z)
  have du {z} (iz:z∈Ioo 0 (endX C)) : HasDerivAt u (P (r z)*e) z :=
    (uDeriv C (faceX_in C j iz)).comp z (faceX_deriv C j z)
  have ud (z) : u z*r z=D C (T z) := div_mul_cancel₀ _ (rn z)
  have da (z) : HasDerivAt A (e*u z) z := by
    apply ((dr z).log (rn z)).congr_deriv
    change D C (T z)*e/R C (T z)=e*(D C (T z)/R C (T z));ring
  have ee : e*e=1 := sgSq j
  refine ⟨?_,(du hx).deriv.trans (mul_comm _ _),(da x).deriv,?_,?_,?_⟩
  · rw [(dr x).deriv,←ud];ring
  · rw [show deriv r=(fun z=>D C (T z)*e) from funext fun z=>(dr z).deriv]
    have dd : HasDerivAt (fun z=>D C (T z)*e) (B (r x)*e*e) x :=
      ((dDeriv C ix).comp x (faceX_deriv C j x)).mul_const e
    rw [dd.deriv]
    change B (r x)*e*e=B (r x);rw [mul_assoc,ee,mul_one]
  · have eq : deriv u=ᶠ[𝓝 x] fun z=>P (r z)*e := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with z iz using (du iz).deriv
    have dd : HasDerivAt (fun z=>P (r z)*e) ((-(D C (T x))*(3/(7*(r x)^2)+2*r x/7))*e*e) x :=
      ((pDeriv C (T x)).comp x (faceX_deriv C j x)).mul_const e
    rw [eq.deriv_eq,dd.deriv,ud]
    change -(D C (T x))*(3/(7*(r x)^2)+2*r x/7)*e*e=_
    rw [mul_assoc _ e e,ee,mul_one]
  · rw [show deriv A=(fun z=>e*u z) from funext fun z=>(da z).deriv,((du hx).const_mul e).deriv]
    change e*(P (r x)*e)=P (r x)
    calc _ = P (r x)*(e*e) := by ring
         _ = _ := by rw [ee,mul_one]

theorem profile_regular (C : RadClock) (j : Bool) :
    (profile C j).Solves 1 (3/7) (Rect 0 (endX C) 0 π) ∧
    (profile C j).ErnstRegular (Rect 0 (endX C) 0 π) := by
  let r:=R C ∘ faceX C j; let u:=U C ∘ faceX C j; let A:=fun x=>log (r x)
  have rh (n : ℕ) : ContDiff ℝ n r := (smoothR C n).comp (faceX_smooth C j n)
  have uh (n : ℕ) : ContDiff ℝ n u := (smoothU C n).comp (faceX_smooth C j n)
  have rp x : 0<r x := by change 0<R C (faceX C j x);linarith [(radius_bounds C (faceX C j x)).1]
  have ah (n : ℕ) : ContDiff ℝ n A := (rh n).log fun x => (rp x).ne'
  have vr (n : ℕ) : ContDiff ℝ n (fun p:OrbitPlane=>r p.1*sin p.2) :=
    ((rh n).comp contDiff_fst).mul contDiff_snd.sin
  change (flds r u).Solves 1 (3/7) _ ∧ _
  refine ⟨?_,⟨(vr 3).contDiffOn,contDiffOn_const⟩⟩
  refine ⟨((uh 2).comp contDiff_fst).contDiffOn,(vr 2).contDiffOn,((ah 2).comp contDiff_fst).contDiffOn,contDiffOn_const,?_,?_,?_,?_,?_⟩
  · intro p ip; exact ⟨div_pos (Dpos C (faceX_in C j ip.1)) (rp p.1),
      mul_pos (rp p.1) (sin_pos_of_pos_of_lt_pi ip.2.1 ip.2.2)⟩
  all_goals
    intro p ip
    have h:=jets C j ip.1
    change deriv r p.1=sgn j*u p.1*r p.1 ∧ deriv u p.1=sgn j*P (r p.1) ∧ deriv A p.1=sgn j*u p.1 ∧
      deriv (deriv r) p.1=B (r p.1) ∧ deriv (deriv u) p.1= -(u p.1*r p.1)*(3/(7*(r p.1)^2)+2*r p.1/7) ∧ deriv (deriv A) p.1=P (r p.1) at h
    obtain ⟨r1,u1,a1,r2,u2,a2⟩:=h
    have rd:=(rh 1).differentiable (by norm_num); have ud:=(uh 1).differentiable (by norm_num)
    have ad:=(ah 1).differentiable (by norm_num)
    have ax : dxConformal (fun q:OrbitPlane=>log (r q.1))=(fun q=>deriv A q.1) := (lift1 ad).1
    have ay : dyConformal (fun q:OrbitPlane=>log (r q.1))=(fun _=>0) := (lift1 ad).2
    have rdd:=(rh 2).differentiable_deriv_two
    have udd:=(uh 2).differentiable_deriv_two
    have add:=(ah 2).differentiable_deriv_two
    have u0 : u p.1≠0 := (div_pos (Dpos C (faceX_in C j ip.1)) (rp p.1)).ne'
    have sn := (sin_pos_of_pos_of_lt_pi ip.2.1 ip.2.2).ne'
    simp only [flds]
    simp only [conformalEqA,conformalEqU,conformalEqV,conformalEqY,conformalDiv,conformalDot,
      conformalLaplacian, (lift1 ud).1,(lift1 ud).2,ax,ay,
      (lift1 udd).1,(lift1 add).1,cst0.1,cst0.2,(liftprod rd differentiable_sin).1,(liftprod rd differentiable_sin).2,
      (liftprod rdd differentiable_sin).1,Real.deriv_sin,(liftprod rd differentiable_cos).2,Real.deriv_cos,
      r1,u1,a1,r2,u2,a2,inv_one,one_pow,zero_mul,mul_zero,zero_add,add_zero,one_mul,mul_one,sub_zero,zero_div]
    all_goals
      try rw [show exp (2*A p.1)=r p.1^2 by change exp (2*log (r p.1))=_; rw [two_mul,exp_add,exp_log (rp _)];ring]
      try simp only [B,P]
      field_simp [(rp _).ne',u0,sn]
      cases j <;> norm_num only [sgn,Bool.false_eq_true,↓reduceIte] <;> ring
end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian.SdS
