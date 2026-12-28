module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.ReflectedStaticFields
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! # Rod data for an explicit pair with strictly negative signed integral -/
@[expose] public noncomputable section
open Set Filter Real
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian.SdS

private def Cap (X N : ℝ) (f : ℝ→ℝ) := (∀x∈Icc 0 X, |f x|≤N) ∧
  ∀x∈Icc 0 X, ∀y∈Icc 0 X, |f x-f y|≤N*|x-y|
private theorem finite_caps {X : ℝ} (hp : 0<X) (S : Finset (ℝ→ℝ))
    (reg : ∀f∈S, ContDiff ℝ 1 f) : ∃N : ℝ, 1≤N ∧ ∀f∈S, Cap X N f := by
  classical
  have grow {n m} (h:n≤m) {f} (H:Cap X n f) : Cap X m f :=
    ⟨fun x ix => (H.1 x ix).trans h,fun x ix y iy => (H.2 x ix y iy).trans
      (mul_le_mul_of_nonneg_right h (abs_nonneg _))⟩
  induction S using Finset.induction_on with
  | empty => exact ⟨1,le_rfl,by simp⟩
  | @insert f s hs ih =>
    obtain ⟨M,hm,hM⟩:=ih (fun g ig=>reg g (Finset.mem_insert_of_mem ig))
    obtain ⟨K,hK⟩:=(reg f (Finset.mem_insert_self _ _)).contDiffOn.exists_lipschitzOnWith
      (by norm_num) (convex_Icc 0 X) isCompact_Icc
    let B:=|(f 0)|+(K:ℝ)*(1+X)+1
    have kb : (K:ℝ)≤B := by dsimp [B]; nlinarith [abs_nonneg (f 0),mul_nonneg K.coe_nonneg hp.le]
    have hB : Cap X B f := by
      constructor
      · intro x ix
        have e:=hK.dist_le_mul x ix 0 (show (0:ℝ)∈Icc 0 X from ⟨le_rfl,hp.le⟩)
        rw [Real.dist_eq,Real.dist_eq,sub_zero,abs_of_nonneg ix.1] at e
        dsimp [B]
        linarith [abs_sub_abs_le_abs_sub (f x) (f 0),mul_le_mul_of_nonneg_left ix.2 K.coe_nonneg,K.coe_nonneg]
      · intro x ix y iy
        exact (hK.dist_le_mul x ix y iy).trans (mul_le_mul_of_nonneg_right kb (abs_nonneg _))
    refine ⟨max M B,hm.trans (le_max_left _ _),?_⟩
    intro g ig
    rcases Finset.mem_insert.mp ig with rfl|i
    · exact grow (le_max_right _ _) hB
    · exact grow (le_max_left _ _) (hM _ i)

def left : HorizonFace := ⟨fun _=>2*log 2, sin, fun _=>2/7,continuous_const,continuous_sin,continuous_const⟩
def right : HorizonFace := ⟨fun _=>-(2*log 2), fun y=>2*sin y,fun _=>-(5/14),continuous_const,
  continuous_const.mul continuous_sin,continuous_const⟩

private abbrev rr (C : RadClock) (j : Bool) := R C ∘ faceX C j
private abbrev uu (C : RadClock) (j : Bool) := U C ∘ faceX C j
private def delta (C : RadClock) (z : ℝ) := 2*(log (rr C true z)-log (rr C false z))
private def slope (C : RadClock) (z : ℝ) := P (rr C false z)

private theorem rreg (C : RadClock) (j : Bool) (n : ℕ) : ContDiff ℝ n (rr C j) :=
  (smoothR C n).comp (faceX_smooth C j n)
private theorem ureg (C : RadClock) (j : Bool) (n : ℕ) : ContDiff ℝ n (uu C j) :=
  (smoothU C n).comp (faceX_smooth C j n)
private theorem rp (C : RadClock) (j : Bool) (z : ℝ) : 0<rr C j z := by
  exact lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (radius_bounds C (faceX C j z)).1
private theorem dreg (C : RadClock) (n : ℕ) : ContDiff ℝ n (delta C) :=
  contDiff_const.mul (((rreg C true n).log (fun z=>(rp C true z).ne')).sub
    ((rreg C false n).log (fun z=>(rp C false z).ne')))
private theorem sreg (C : RadClock) : ContDiff ℝ 1 (slope C) := by
  have r:=rreg C false 1
  have h : ∀z,7*rr C false z≠0 := fun z=>mul_ne_zero (by norm_num) (rp C false z).ne'
  exact (contDiff_const.div (contDiff_const.mul r) h).sub ((r.pow 2).div_const 7)

private theorem ends (C : RadClock) :
    rr C false 0=1 ∧ rr C false (endX C)=2 ∧ rr C true 0=2 ∧ rr C true (endX C)=1 ∧
    ∀j, uu C j 0=0 ∧ uu C j (endX C)=0 := by
  have h0 : C.time.symm 0=0 := (congrArg C.time.symm C.zero.symm).trans (C.time.symm_apply_apply _)
  have he : C.time.symm (endX C)=π := C.time.symm_apply_apply _
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals try (intro j;cases j <;> constructor)
  all_goals norm_num [rr,uu,Function.comp_apply,faceX,R,U,D,Background.angleR,h0,he]

private theorem offset_eq (C : RadClock) {p : OrbitPlane} (iy : p.2∈Ioo 0 π) :
    offset (profile C false) (profile C true) p=delta C p.1 ∧
    logAxial (profile C true).axial p-logAxial (profile C false).axial p=delta C p.1 := by
  have h:=(sin_pos_of_pos_of_lt_pi iy.1 iy.2).ne'
  constructor <;> simp only [offset,VacuumFields.k,logArea,logAxial,profile,flds,delta,
    log_mul (rp C true p.1).ne' h,log_mul (rp C false p.1).ne' h] <;> ring

private theorem trigm {x : ℝ} (i : x∈Ioo 0 π) : |sin x|≤min (x-0) (π-x) := by
  apply le_min
  · simpa [abs_of_pos i.1] using (abs_sin_le_abs (x:=x))
  · simpa only [sin_pi_sub,abs_of_pos (sub_pos.mpr i.2)] using (abs_sin_le_abs (x:=π-x))

private theorem edges_of_cap (C : RadClock) (j : Bool) {N : ℝ} (n : 1≤N)
    (hr : Cap (endX C) N (rr C j)) (hu : Cap (endX C) N (uu C j))
    (hdr : Cap (endX C) N (deriv (rr C j))) (hdu : Cap (endX C) N (deriv (uu C j))) :
    RegularEdges 0 (endX C) 0 π N (profile C j) := by
  have rd:=(rreg C j 1).differentiable (by norm_num)
  have ud:=(ureg C j 1).differentiable (by norm_num)
  have n0 : 0≤N := by linarith
  have bound {a b : ℝ} (ha : |a|≤N) (hb : |b|≤1) : |a*b|≤N := by
    rw [abs_mul];simpa using mul_le_mul ha hb (abs_nonneg _) n0
  constructor
  · intro p ip i
    have ix:=Ioo_subset_Icc_self ip.1
    refine ⟨hu.1 _ ix,bound (hr.1 _ ix) (abs_sin_le_one _),?_⟩
    fin_cases i
    · change |dxConformal (fun q=>uu C j q.1) p|≤N ∧ |dxConformal (fun q=>rr C j q.1*sin q.2) p|≤N
      rw [(lift1 ud).1,(liftprod rd differentiable_sin).1]
      exact ⟨hdu.1 _ ix,bound (hdr.1 _ ix) (abs_sin_le_one _)⟩
    · change |dyConformal (fun q=>uu C j q.1) p|≤N ∧ |dyConformal (fun q=>rr C j q.1*sin q.2) p|≤N
      rw [(lift1 ud).2,(liftprod rd differentiable_sin).2,Real.deriv_sin]
      exact ⟨by simpa using n0,bound (hr.1 _ ix) (abs_cos_le_one _)⟩
  · intro p ip
    have hX:=ip.1.1.trans ip.1.2
    have ix:=Ioo_subset_Icc_self ip.1
    have a:=hu.2 _ ix 0 ⟨le_rfl,hX.le⟩
    have b:=hu.2 _ ix (endX C) ⟨hX.le,le_rfl⟩
    have z:=(ends C).2.2.2.2 j
    rw [z.1,sub_zero,sub_zero,abs_of_pos ip.1.1] at a
    rw [z.2,sub_zero,abs_of_neg (sub_neg.mpr ip.1.2),neg_sub] at b
    change |uu C j p.1|≤N*min (p.1-0) (endX C-p.1)
    rw [sub_zero,mul_min_of_nonneg _ _ n0];exact le_min a b
  · intro p ip
    change |rr C j p.1*sin p.2|≤N*axisDist 0 π p
    rw [abs_mul]
    exact mul_le_mul (hr.1 _ (Ioo_subset_Icc_self ip.1)) (trigm ip.2) (abs_nonneg _) n0

private theorem pair_of_caps (C : RadClock) {N : ℝ} (hn:1≤N)
    (e : ∀j, RegularEdges 0 (endX C) 0 π N (profile C j))
    (hd : Cap (endX C) N (delta C)) (hd' : Cap (endX C) N (deriv (delta C))) :
    RegularRodPair 0 (endX C) 0 π N (profile C false) (profile C true) := by
  have n0 : 0≤N := by linarith
  refine ⟨e false,e true,?_,?_,?_,?_⟩
  · intro p ip i
    have oo:=offset_eq C ip.2
    have eq : offset (profile C false) (profile C true)=ᶠ[𝓝 p] (fun q=>delta C q.1) := by
      filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds ip] with q iq using (offset_eq C iq.2).1
    have dir : directional (directions i) (offset (profile C false) (profile C true)) p =
        directional (directions i) (fun q=>delta C q.1) p := congrArg (fun L : OrbitPlane →L[ℝ] ℝ=>L (directions i)) eq.fderiv_eq
    rw [oo.1,oo.2,dir]
    have ix:=Ioo_subset_Icc_self ip.1
    have dd:=(dreg C 1).differentiable (by norm_num)
    refine ⟨hd.1 _ ix,hd.1 _ ix,?_,by simpa [profile,flds,directional_const] using n0⟩
    fin_cases i
    · exact (show |dxConformal (fun q=>delta C q.1) p|≤N by rw [(lift1 dd).1];exact hd'.1 _ ix)
    · exact (show |dyConformal (fun q=>delta C q.1) p|≤N by rw [(lift1 dd).2];simpa using n0)
  · intro p ip
    change |(0:ℝ)-0|≤N*(rr C false p.1*sin p.2)^3
    rw [sub_self,abs_zero]
    exact mul_nonneg n0 (pow_nonneg (mul_nonneg (rp C false p.1).le (sin_pos_of_pos_of_lt_pi ip.2.1 ip.2.2).le) _)
  · intro p ip
    rw [(offset_eq C ip.2).1,(offset_eq C ip.2).2,sub_self,abs_zero]
    exact mul_nonneg n0 (le_min (sub_nonneg.mpr ip.2.1.le) (sub_nonneg.mpr ip.2.2.le))
  · intro p ip
    change |directional (directions 1) (fun _:OrbitPlane=>(0:ℝ)) p|≤_
    rw [directional_const,abs_zero]
    exact mul_nonneg n0 (le_min (sub_nonneg.mpr ip.2.1.le) (sub_nonneg.mpr ip.2.2.le))

private theorem traces (C : RadClock) {N : ℝ}
    (hr : Cap (endX C) N (rr C false)) (hd : Cap (endX C) N (delta C))
    (hv : Cap (endX C) N (slope C)) :
    HasHorizonTraces 0 (endX C) 0 π N (offset (profile C false) (profile C true))
      (profile C false).axial (profile C false).lapse left right := by
  obtain ⟨r0,rX,s0,sX,_⟩:=ends C
  have de0 : delta C 0=2*log 2 := by unfold delta; rw [s0,r0,log_one,sub_zero]
  have deX : delta C (endX C)= -(2*log 2) := by unfold delta; rw [sX,rX,log_one,zero_sub,mul_neg]
  have p0 : slope C 0=2/7 := by unfold slope; rw [r0];norm_num [P]
  have pX : slope C (endX C)= -(5/14) := by unfold slope; rw [rX];norm_num [P]
  intro p ip
  have hX:=ip.1.1.trans ip.1.2
  have ix:=Ioo_subset_Icc_self ip.1
  have ud:=(ureg C false 1).differentiable (by norm_num)
  have deriv_eq : directional (directions 0) (profile C false).lapse p=slope C p.1 := by
    change dxConformal (fun q=>uu C false q.1) p=_
    rw [(lift1 ud).1]
    exact (jets C false ip.1).2.1.trans (one_mul _)
  have bound (t : ℝ) (it:t∈Icc 0 (endX C)) :
      |delta C t|≤N ∧ |rr C false t*sin p.2|≤N ∧ |slope C t|≤N ∧
      |offset (profile C false) (profile C true) p-delta C t|≤N*|p.1-t| ∧
      |(profile C false).axial p-rr C false t*sin p.2|≤N*|p.1-t| ∧
      |directional (directions 0) (profile C false).lapse p-slope C t|≤N*|p.1-t| := by
    rw [(offset_eq C ip.2).1,deriv_eq]
    refine ⟨hd.1 _ it,?_,hv.1 _ it,hd.2 _ ix _ it,?_,hv.2 _ ix _ it⟩
    · rw [abs_mul];exact (mul_le_mul_of_nonneg_left (abs_sin_le_one _) (abs_nonneg _)).trans (by simpa using hr.1 t it)
    · change |rr C false p.1*sin p.2-rr C false t*sin p.2|≤_
      rw [←sub_mul,abs_mul]
      exact (mul_le_mul_of_nonneg_left (abs_sin_le_one _) (abs_nonneg _)).trans (by simpa using hr.2 _ ix _ it)
  dsimp only
  split
  · rename_i h
    have m : horizonDist 0 (endX C) p = p.1 := by change min (p.1-0) (endX C-p.1)=_; rw [min_eq_left (by linarith),sub_zero]
    simpa only [left,de0,r0,p0,one_mul,sub_zero,abs_of_pos ip.1.1,m] using bound 0 ⟨le_rfl,hX.le⟩
  · rename_i h
    have m : horizonDist 0 (endX C) p = endX C-p.1 := min_eq_right (by linarith)
    simpa only [right,deX,rX,pX,abs_of_neg (sub_neg.mpr ip.1.2),neg_sub,m] using bound (endX C) ⟨hX.le,le_rfl⟩

theorem actual_rods (C : RadClock) :
    ∃N : ℝ, 1≤N ∧ RegularRodPair 0 (endX C) 0 π N (profile C false) (profile C true) ∧
     HasHorizonTraces 0 (endX C) 0 π N (offset (profile C false) (profile C true))
      (profile C false).axial (profile C false).lapse left right := by
  classical
  let S : Finset (ℝ→ℝ) := {rr C false,rr C true,uu C false,uu C true,deriv (rr C false),deriv (rr C true),
    deriv (uu C false),deriv (uu C true),delta C,deriv (delta C),slope C}
  have reg (f) (i:f∈S) : ContDiff ℝ 1 f := by
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at i
    rcases i with h|h|h|h|h|h|h|h|h|h|h <;> subst f
    all_goals first | exact rreg C _ 1 | exact ureg C _ 1 | exact (rreg C _ 2).deriv' |
      exact (ureg C _ 2).deriv' | exact dreg C 1 | exact (dreg C 2).deriv' | exact sreg C
  have hx : 0<endX C := by simpa only [C.zero,endX] using C.time.strictMono pi_pos
  obtain ⟨N,n,h⟩:=finite_caps hx S reg
  have edges (j) := @edges_of_cap C j N n
  have e (j) : RegularEdges 0 (endX C) 0 π N (profile C j) := by
    cases j <;> apply edges <;> apply h <;> simp [S]
  refine ⟨N,n,pair_of_caps C n e (h _ (by simp [S])) (h _ (by simp [S])),traces C ?_ ?_ ?_⟩
  all_goals apply h; simp [S]

theorem reflected_integral : horizonEntropy 1 0 π left right= -(24/7)*log 2 := by
  have h : (fun y => right.current 1 y-left.current 1 y)=(fun y=> (-(12/7)*log 2)*sin y) := by
    funext y; unfold HorizonFace.current left right; norm_num; ring
  unfold horizonEntropy
  rw [h,intervalIntegral.integral_const_mul,integral_sin]
  simp; ring
end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian.SdS
