module

public import TruthMines.Results.SubextremalKerrHorizonGluing.CentralControlMoments
public import TruthMines.Results.SubextremalKerrHorizonGluing.ReservoirWindows

/-!
# The central control schedule and its quiet interval
-/

@[expose] public section
noncomputable section

open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization

/-!
## Intrinsic differential of the scalar window potential

Subtracting the exact scalar potential from the moment is a
covector operation. It removes all the optical-only reservoir
contributions once their total potential is constant.
-/

section CentralPotentialCovector

open Filter Set Topology MeasureTheory
open Superposition Collar Rotation Correction Pulse TruthMines.BlackHoleUniqueness

def covectorPull (p : Pt2) (u : Pt2) : Pt2 :=
  (stereoJac2D11 p*u.1+stereoJac2D12 p*u.2,
    stereoJac2D12 p*u.1-stereoJac2D11 p*u.2)

def dScalar (f : Pt2→ℝ) (p : Pt2) : Pt2 := (pderivX f p,pderivY f p)

lemma covectorPull_add (p u v : Pt2) : covectorPull p (u+v)=covectorPull p u+covectorPull p v := by
  ext <;> simp [covectorPull] <;> ring

lemma covectorPull_sub (p u v : Pt2) : covectorPull p (u-v)=covectorPull p u-covectorPull p v := by
  ext <;> simp [covectorPull] <;> ring

lemma covectorPull_smul (p u : Pt2) (a : ℝ) : covectorPull p (a•u)=a•covectorPull p u := by
  ext <;> simp [covectorPull] <;> ring

lemma covectorPull_zero (p : Pt2) : covectorPull p 0=0 := by simp [covectorPull]

lemma covectorPull_sum {ι : Type} (p : Pt2) (T : Finset ι) (F : ι→Pt2) :
    covectorPull p (∑ i∈T,F i)=∑ i∈T,covectorPull p (F i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [covectorPull_zero]
  | @insert i T hi ih => simp [Finset.sum_insert hi,covectorPull_add,ih]

lemma dScalar_add {f g : Pt2→ℝ} {p : Pt2} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    dScalar (fun q=>f q+g q) p=dScalar f p+dScalar g p := by
  ext <;> simp [dScalar,pderivX_add hf hg,pderivY_add hf hg]

lemma dScalar_germ {f g : Pt2→ℝ} {p : Pt2} (h : f=ᶠ[𝓝 p] g) : dScalar f p=dScalar g p := by
  simp only [dScalar,pderivX,pderivY,h.fderiv_eq (𝕜:=ℝ)]

lemma dScalar_pull {f g : Pt2→ℝ} {p : Pt2} (hp : normSq2 p≠0)
    (hf : DifferentiableAt ℝ g (stereoTransition2 p))
    (he : ∀ q,normSq2 q≠0→f q=g (stereoTransition2 q)) :
    dScalar f p=covectorPull p (dScalar g (stereoTransition2 p)) := by
  have hn : {q : Pt2|normSq2 q≠0}∈𝓝 p :=
    (isOpen_ne_fun Disk.norm_smooth.continuous continuous_const).mem_nhds hp
  have hev : f=ᶠ[𝓝 p] (g ∘ stereoTransition2) := by
    filter_upwards [hn] with q hq using he q hq
  rw [dScalar_germ hev]
  have h := hf.hasFDerivAt.comp p (hasFDerivAt_stereoTransition2 hp)
  let D := fderiv ℝ g (stereoTransition2 p)
  have hx : stereoTransition2CLM p (1,0)=stereoJac2D11 p•(1,0)+stereoJac2D12 p•(0,1) := by
    ext <;> simp [stereoTransition2CLM,mat2CLM,stereoJac2D11,stereoJac2D12]
  have hy : stereoTransition2CLM p (0,1)=stereoJac2D12 p•(1,0)+(-stereoJac2D11 p)•(0,1) := by
    ext <;> simp [stereoTransition2CLM,mat2CLM,stereoJac2D11,stereoJac2D12]; ring
  unfold dScalar pderivX pderivY covectorPull
  rw [h.fderiv]
  simp only [ContinuousLinearMap.comp_apply,hx,hy,map_add,map_smul,smul_eq_mul,neg_mul]
  ext <;> simp; ring

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {s n : ℕ}

namespace SphereWindow

variable (W : SphereWindow X s)

lemma potential_C2 (c : Bool) (x : X) : ContDiff ℝ 2 (W.potentialAt c x) :=
  (((contDiff_const.mul ((W.amplitude_C2 c x).pow 2)).div_const (2:ℝ)).add
    ((contDiff_const.mul ((W.quadrature_C2 c x).pow 2)).div_const (2:ℝ)))

lemma potential_covector (c : Bool) (x : X) {p : Pt2} (hp : normSq2 p≠0) :
    dScalar (W.potentialAt c x) p=covectorPull p (dScalar (W.potentialAt (!c) x) (stereoTransition2 p)) :=
  dScalar_pull hp ((W.potential_C2 (!c) x).differentiable (by norm_num) _) (fun q hq=>(W.potential_stereo c x hq).symm)

end SphereWindow

namespace WindowPack

variable (pack : WindowPack X s n)

def momentPair (a : X→ℝ) (C : Bool→Data X) (c : Bool) (x : X) (j : Fin n) (p : Pt2) : Pt2 :=
  (pack.windowMoment a C c x j 2 p,pack.windowMoment a C c x j 3 p)

def nonGradient (a : X→ℝ) (C : Bool→Data X) (c : Bool) (x : X) (j : Fin n) (p : Pt2) : Pt2 :=
  pack.momentPair a C c x j p-dScalar ((pack.W j).potentialAt c x) p

theorem nonGradient_stereo {a : X→ℝ} {C : Bool→Data X} {lo hi : ℝ} (c : Bool) (x : X)
    (ha : (pack.centralBase a C c x).Chart (cylH4 lo hi))
    (hb : (pack.centralBase a C (!c) x).Chart (cylH4 lo hi))
    (hta : ∀ z∈cylH4 lo hi,(pack.centralBase a C c x).tr 1 z=1)
    (htb : ∀ z∈cylH4 lo hi,(pack.centralBase a C (!c) x).tr 1 z=1)
    (hC : ∀ p,normSq2 p≠0→C (!c) x (stereoTransition2 p)=C c x p)
    (j : Fin n) {p : Pt2} (hp : normSq2 p<4) (hq : 1/4<normSq2 p)
    (hl : lo<(pack.W j).center-1/4) (hr : (pack.W j).center+1/4<hi) :
    pack.nonGradient a C c x j p=covectorPull p (pack.nonGradient a C (!c) x j (stereoTransition2 p)) := by
  have he := pack.moment_stereo c x ha hb hta htb hC j hp hq hl hr
  have hm : pack.momentPair a C c x j p=covectorPull p (pack.momentPair a C (!c) x j (stereoTransition2 p)) :=
    Prod.ext he.1 he.2
  rw [nonGradient,hm,(pack.W j).potential_covector c x (by linarith : normSq2 p≠0),← covectorPull_sub,nonGradient]

end WindowPack

end CentralPotentialCovector

/-!
## The closed quiet cap, including its boundary

Continuity on the actual regular chart extends the zero force
from the open quiet cap to its boundary. The intrinsic scalar
amplitudes also vanish there, so their quadratic budgets and
the scalar-potential differential vanish.
-/

section ClosedQuietCap

open Filter Set Topology MeasureTheory
open Superposition Collar Rotation Correction Pulse TruthMines.BlackHoleUniqueness

lemma normSq2_smul_real (t : ℝ) (p : Pt2) : normSq2 (t•p)=t^2*normSq2 p := by
  simp [normSq2,smul_eq_mul]
  ring

lemma closed_cap_zero {f : Pt2→ℝ} (hf : ContinuousOn f {p | normSq2 p≤1/4})
    (he : ∀ p,normSq2 p<1/4→f p=0) {p : Pt2} (hp : normSq2 p≤1/4) : f p=0 := by
  have hMaps : ∀ t∈Icc (0:ℝ) 1,normSq2 (t•p)≤1/4 := by
    intro t ht
    rw [normSq2_smul_real]
    have h := (sq_le_sq₀ ht.1 (by norm_num : (0:ℝ)≤1)).mpr ht.2
    calc
      _≤t^2*(1/4) := mul_le_mul_of_nonneg_left hp (sq_nonneg _)
      _≤1/4 := by nlinarith
  have hMaps' : ∀ t∈Ioo (0:ℝ) 1,normSq2 (t•p)<1/4 := by
    intro t ht
    rw [normSq2_smul_real]
    have h := (sq_lt_sq₀ ht.1.le (by norm_num : (0:ℝ)≤1)).mpr ht.2
    calc
      _≤t^2*(1/4) := mul_le_mul_of_nonneg_left hp (sq_nonneg _)
      _<1/4 := by nlinarith
  have hc : ContinuousOn (fun t : ℝ=>f (t•p)) (Icc 0 1) :=
    hf.comp (continuous_id.smul continuous_const).continuousOn hMaps
  have hz : EqOn (fun t : ℝ=>f (t•p)) (fun _=>0) (Ioo 0 1) := fun t ht=>he _ (hMaps' t ht)
  have he' : EqOn (fun t : ℝ=>f (t•p)) (fun _=>0) (Icc 0 1) :=
    hz.of_subset_closure hc continuousOn_const Ioo_subset_Icc_self (by rw [closure_Ioo (by norm_num : (0:ℝ)≠1)])
  simpa using he' (show (1:ℝ)∈Icc 0 1 by norm_num)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {s n : ℕ}

namespace SphereWindow

variable (W : SphereWindow X s)

lemma amplitude_quiet_closed (x : X) {p : Pt2} (hp : normSq2 p≤1/4) :
    W.amplitude (!W.source) x p=0 :=
  closed_cap_zero (W.amplitude_C2 _ x).continuous.continuousOn (W.quietA x) hp

lemma quadrature_quiet_closed (x : X) {p : Pt2} (hp : normSq2 p≤1/4) :
    W.quadrature (!W.source) x p=0 :=
  closed_cap_zero (W.quadrature_C2 _ x).continuous.continuousOn (W.quietB x) hp

theorem budget_quiet_closed (x : X) {p : Pt2} (hp : normSq2 p≤1/4) :
    W.costAt (!W.source) x p=0 ∧ W.potentialAt (!W.source) x p=0 ∧
      dScalar (W.potentialAt (!W.source) x) p=0 := by
  let c := !W.source
  have hA := W.amplitude_quiet_closed x hp
  have hB := W.quadrature_quiet_closed x hp
  constructor
  · rw [costAt,hA,hB,Waveform.cost_mix,Waveform.bill]
    ring
  constructor
  · simp [potentialAt,hA,hB]
  · have he : W.potentialAt c x=(fun q=>scalarFlux W.f W.center (W.amplitude c x) q+
        scalarFlux W.g W.center (W.quadrature c x) q) := rfl
    have ha : DifferentiableAt ℝ (scalarFlux W.f W.center (W.amplitude c x)) p := by
      have hc : DifferentiableAt ℝ (fun _ : Pt2=>Real.exp W.center*Waveform.flux W.f W.f/2) p := differentiableAt_const _
      have hd : DifferentiableAt ℝ (fun q=>W.amplitude c x q^2) p := ((W.amplitude_C2 c x).differentiable (by norm_num) p).pow 2
      unfold scalarFlux
      convert hc.fun_mul hd using 1
      funext q; ring
    have hb : DifferentiableAt ℝ (scalarFlux W.g W.center (W.quadrature c x)) p := by
      have hc : DifferentiableAt ℝ (fun _ : Pt2=>Real.exp W.center*Waveform.flux W.g W.g/2) p := differentiableAt_const _
      have hd : DifferentiableAt ℝ (fun q=>W.quadrature c x q^2) p := ((W.quadrature_C2 c x).differentiable (by norm_num) p).pow 2
      unfold scalarFlux
      convert hc.fun_mul hd using 1
      funext q; ring
    change dScalar (W.potentialAt c x) p=0
    rw [he,dScalar_add ha hb]
    ext <;> simp [dScalar,scalarFlux_x (W.amplitude_C2 c x),scalarFlux_y (W.amplitude_C2 c x),
      scalarFlux_x (W.quadrature_C2 c x),scalarFlux_y (W.quadrature_C2 c x),c,hA,hB]

end SphereWindow

namespace WindowPack

variable (pack : WindowPack X s n)

theorem quiet_force_closed {a : X→ℝ} {C : Bool→Data X} {lo hi : ℝ} (x : X) (j : Fin n)
    (hB : (pack.centralBase a C (!(pack.W j).source) x).Chart (cylH4 lo hi))
    (hlog : ∀ w∈cylH4 lo hi,(pack.centralBase a C (!(pack.W j).source) x).logD 1 w=
      pack.expense (!(pack.W j).source) x w)
    (htr : ∀ w∈cylH4 lo hi,(pack.centralBase a C (!(pack.W j).source) x).tr 1 w=1)
    {p : Pt2} (hp : normSq2 p≤1/4)
    (hl : lo<(pack.W j).center-1/4) (hr : (pack.W j).center+1/4<hi)
    {t : ℝ} (ht : t∈uIcc (-(1/4):ℝ) (1/4)) :
    pack.instantForce a C (!(pack.W j).source) x 2 (windowPoint (pack.W j).center t p)=0 ∧
      pack.instantForce a C (!(pack.W j).source) x 3 (windowPoint (pack.W j).center t p)=0 := by
  let c := !(pack.W j).source
  let o := (pack.W j).center
  have hcont : Continuous (fun q : Pt2=>windowPoint o t q) := by
    have he : (fun q : Pt2=>windowPoint o t q)=(fun q=>mkVec4 0 (o+t) 0 0+
        q.1•basisVec4 2+q.2•basisVec4 3) := by
      funext q; ext i; fin_cases i <;> simp [windowPoint,basisVec4_apply]
    rw [he]
    exact (continuous_const.add (continuous_fst.smul continuous_const)).add (continuous_snd.smul continuous_const)
  have ht' : |(windowPoint o t p) 1-(pack.W j).center|≤1/4 := by
    rw [uIcc_of_le (by norm_num : -(1/4:ℝ)≤1/4)] at ht
    simpa [windowPoint,o] using abs_le.mpr ht
  have hD : Continuous density := Real.continuous_exp.comp (coordCLM4 1).continuous
  have hc (i : Fin 4) : ContinuousOn (fun q=>pack.instantForce a C c x i (windowPoint o t q))
      {q | normSq2 q≤1/4} :=
    (hB.force_continuous htr (fun z _=>pack.metricField_pos c x z) i hD.continuousOn).comp
      hcont.continuousOn (fun q hq=>windowPoint_mem (by
        change normSq2 q≤1/4 at hq
        linarith : normSq2 q<4) hl hr ht)
  have hq (q : Pt2) (hq' : normSq2 q<1/4) :=
    pack.quiet_other_force x j hB hlog (windowPoint_mem (by linarith : normSq2 q<4) hl hr ht)
      (by simpa [windowPoint,o] using ht') (by simpa [windowPoint,angle] using hq')
  exact ⟨closed_cap_zero (hc 2) (fun q h=> (hq q h).1) hp,
    closed_cap_zero (hc 3) (fun q h=>(hq q h).2) hp⟩

theorem nonGradient_quiet_closed {a : X→ℝ} {C : Bool→Data X} {lo hi : ℝ} (x : X) (j : Fin n)
    (hB : (pack.centralBase a C (!(pack.W j).source) x).Chart (cylH4 lo hi))
    (hlog : ∀ w∈cylH4 lo hi,(pack.centralBase a C (!(pack.W j).source) x).logD 1 w=
      pack.expense (!(pack.W j).source) x w)
    (htr : ∀ w∈cylH4 lo hi,(pack.centralBase a C (!(pack.W j).source) x).tr 1 w=1)
    {p : Pt2} (hp : normSq2 p≤1/4)
    (hl : lo<(pack.W j).center-1/4) (hr : (pack.W j).center+1/4<hi) :
    pack.nonGradient a C (!(pack.W j).source) x j p=0 := by
  have he (t : ℝ) (ht : t∈uIcc (-(1/4):ℝ) (1/4)) := pack.quiet_force_closed x j hB hlog htr hp hl hr ht
  have hm : pack.momentPair a C (!(pack.W j).source) x j p=0 := by
    unfold momentPair windowMoment
    apply Prod.ext
    · change (∫ t in (-(1/4):ℝ)..1/4,pack.instantForce a C (!(pack.W j).source) x 2 (windowPoint (pack.W j).center t p))=0
      rw [intervalIntegral.integral_congr (fun t ht=>(he t ht).1)]
      simp
    · change (∫ t in (-(1/4):ℝ)..1/4,pack.instantForce a C (!(pack.W j).source) x 3 (windowPoint (pack.W j).center t p))=0
      rw [intervalIntegral.integral_congr (fun t ht=>(he t ht).2)]
      simp
  rw [nonGradient,hm,((pack.W j).budget_quiet_closed x hp).2.2,sub_zero]

end WindowPack

end ClosedQuietCap

/-!
## A fixed separated schedule of fourteen actual windows

Ten primary/correction windows are followed by four optical
reservoir windows. The early and late reservoir times straddle
a single common potential coefficient on both charts.
-/

open Filter Set Topology Finset
open Superposition Collar Rotation Correction Pulse Reservoir TruthMines.BlackHoleUniqueness
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : ℕ}

def localCenter (b : Bool) (j : Fin 5) : ℝ := if b then 5+j.val else j.val

def earlyCenter (b : Bool) : ℝ := if b then 11 else 10

def lateCenter (b : Bool) : ℝ := if b then 13 else 12

def localIndex (b : Bool) (j : Fin 5) : Fin 10 :=
  if b then Fin.natAdd 5 j else Fin.castAdd 5 j

def reserveIndex (b : Bool) (j : Fin 2) : Fin 4 :=
  if b then Fin.natAdd 2 j else Fin.castAdd 2 j

def primaryIndex (b : Bool) (j : Fin 5) : Fin 14 := Fin.castAdd 4 (localIndex b j)

def reservoirIndex (b : Bool) (j : Fin 2) : Fin 14 := Fin.natAdd 10 (reserveIndex b j)

def localArray (L : Bool→Fin 5→SphereWindow X s) : Fin 10→SphereWindow X s :=
  fun i=>Fin.addCases (m:=5) (n:=5) (motive:=fun _=>SphereWindow X s) (L false) (L true) i

def reserveArray (R : Bool→Fin 2→SphereWindow X s) : Fin 4→SphereWindow X s :=
  fun i=>Fin.addCases (m:=2) (n:=2) (motive:=fun _=>SphereWindow X s) (R false) (R true) i

def fullArray (L : Bool→Fin 5→SphereWindow X s) (R : Bool→Fin 2→SphereWindow X s) : Fin 14→SphereWindow X s :=
  fun i=>Fin.addCases (m:=10) (n:=4) (motive:=fun _=>SphereWindow X s) (localArray L) (reserveArray R) i

@[simp] lemma localArray_at (L : Bool→Fin 5→SphereWindow X s) (b : Bool) (j : Fin 5) :
    localArray L (localIndex b j)=L b j := by
  cases b
  · simp [localArray,localIndex]
  · change Fin.addCases (m:=5) (n:=5) (motive:=fun _=>SphereWindow X s) (L false) (L true) (Fin.natAdd 5 j)=_
    exact Fin.addCases_right j

@[simp] lemma fullArray_primary (L : Bool→Fin 5→SphereWindow X s) (R : Bool→Fin 2→SphereWindow X s)
    (b : Bool) (j : Fin 5) : fullArray L R (primaryIndex b j)=L b j := by
  simp [fullArray,primaryIndex]

@[simp] lemma fullArray_reservoir (L : Bool→Fin 5→SphereWindow X s) (R : Bool→Fin 2→SphereWindow X s)
    (b : Bool) (j : Fin 2) : fullArray L R (reservoirIndex b j)=R b j := by
  change Fin.addCases (m:=10) (n:=4) (motive:=fun _=>SphereWindow X s) (localArray L) (reserveArray R) (Fin.natAdd 10 (reserveIndex b j))=_
  rw [Fin.addCases_right]
  cases b
  · simp [reserveArray,reserveIndex]
  · change Fin.addCases (m:=2) (n:=2) (motive:=fun _=>SphereWindow X s) (R false) (R true) (Fin.natAdd 2 j)=_
    exact Fin.addCases_right j

lemma localArray_center (L : Bool→Fin 5→SphereWindow X s)
    (hL : ∀ b j,(L b j).center=localCenter b j) (i : Fin 10) :
    (localArray L i).center=i.val := by
  refine Fin.addCases (m:=5) (n:=5) ?_ ?_ i
  · intro j; simp [localArray,localCenter,hL]
  · intro j
    change (localArray L (localIndex true j)).center=(Fin.natAdd 5 j).val
    rw [localArray_at,hL]
    simp [localCenter]
    ring

lemma natural_separation {m : ℕ} {W : Fin m→SphereWindow X s} {f : Fin m→ℕ}
    (h : ∀ i,(W i).center=f i) (hf : Function.Injective f) :
    ∀ i j,i≠j→1/2≤|(W i).center-(W j).center| := by
  intro i j hij
  rw [h i,h j]
  have hn : f i≠f j := fun he=>hij (hf he)
  rcases lt_or_gt_of_ne hn with he|he
  · have hd : (f i:ℝ)+1≤f j := by exact_mod_cast Nat.succ_le_of_lt he
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hd : (f j:ℝ)+1≤f i := by exact_mod_cast Nat.succ_le_of_lt he
    rw [abs_of_nonneg (by linarith)]
    linarith

def localPack (L : Bool→Fin 5→SphereWindow X s)
    (hL : ∀ b j,(L b j).center=localCenter b j) : WindowPack X s 10 :=
  ⟨localArray L,natural_separation (localArray_center L hL) Fin.val_injective⟩

def fullCenterIndex : Fin 14→Fin 14 := ![0,1,2,3,4,5,6,7,8,9,10,12,11,13]

lemma fullCenterIndex_injective : Function.Injective fullCenterIndex := by decide

lemma fullArray_center (L : Bool→Fin 5→SphereWindow X s) (R : Bool→Fin 2→SphereWindow X s)
    (hL : ∀ b j,(L b j).center=localCenter b j)
    (hR : ∀ b j,(R b j).center=reservoirCenter earlyCenter lateCenter b j) (i : Fin 14) :
    (fullArray L R i).center=(fullCenterIndex i).val := by
  fin_cases i <;>
    simp [fullArray,localArray,reserveArray,Fin.addCases,localCenter,earlyCenter,lateCenter,reservoirCenter,
      fullCenterIndex,hL,hR] <;> norm_num

def fullPack (L : Bool→Fin 5→SphereWindow X s) (R : Bool→Fin 2→SphereWindow X s)
    (hL : ∀ b j,(L b j).center=localCenter b j)
    (hR : ∀ b j,(R b j).center=reservoirCenter earlyCenter lateCenter b j) : WindowPack X s 14 :=
  ⟨fullArray L R,natural_separation (fullArray_center L R hL hR)
    (Fin.val_injective.comp fullCenterIndex_injective)⟩

lemma fullPack_primary (L : Bool→Fin 5→SphereWindow X s) (R : Bool→Fin 2→SphereWindow X s)
    (hL : ∀ b j,(L b j).center=localCenter b j)
    (hR : ∀ b j,(R b j).center=reservoirCenter earlyCenter lateCenter b j) (b : Bool) (j : Fin 5) :
    (fullPack L R hL hR).W (primaryIndex b j)=L b j := fullArray_primary _ _ _ _

lemma fullPack_reservoir (L : Bool→Fin 5→SphereWindow X s) (R : Bool→Fin 2→SphereWindow X s)
    (hL : ∀ b j,(L b j).center=localCenter b j)
    (hR : ∀ b j,(R b j).center=reservoirCenter earlyCenter lateCenter b j) (b : Bool) (j : Fin 2) :
    (fullPack L R hL hR).W (reservoirIndex b j)=R b j := fullArray_reservoir _ _ _ _

lemma sum_localIndices {E : Type} [AddCommMonoid E] (f : Fin 10→E) :
    (∑ i,f i)=(∑ j,f (localIndex false j))+(∑ j,f (localIndex true j)) := by
  rw [Fin.sum_univ_add (a:=5) (b:=5) f]
  simp [localIndex]

lemma sum_fullIndices {E : Type} [AddCommMonoid E] (f : Fin 14→E) :
    (∑ i,f i)=((∑ j,f (primaryIndex false j))+(∑ j,f (primaryIndex true j)))+
      ((∑ j,f (reservoirIndex false j))+(∑ j,f (reservoirIndex true j))) := by
  change (∑ i : Fin (10+4),f i)=_
  rw [Fin.sum_univ_add (a:=10) (b:=4) f,
    Fin.sum_univ_add (a:=5) (b:=5) (fun i=>f (Fin.castAdd 4 i)),
    Fin.sum_univ_add (a:=2) (b:=2) (fun i=>f (Fin.natAdd 10 i))]
  simp [primaryIndex,reservoirIndex,localIndex,reserveIndex]

lemma fullPack_bounds (L : Bool→Fin 5→SphereWindow X s) (R : Bool→Fin 2→SphereWindow X s)
    (hL : ∀ b j,(L b j).center=localCenter b j)
    (hR : ∀ b j,(R b j).center=reservoirCenter earlyCenter lateCenter b j) (i : Fin 14) :
    -1≤((fullPack L R hL hR).W i).center-1/4 ∧ ((fullPack L R hL hR).W i).center+1/4≤14 := by
  change -1≤(fullArray L R i).center-1/4 ∧ (fullArray L R i).center+1/4≤14
  rw [fullArray_center L R hL hR]
  have hi : ((fullCenterIndex i).val:ℝ)≤13 := by exact_mod_cast Nat.le_of_lt_succ (fullCenterIndex i).isLt
  have h₀ : (0:ℝ)≤(fullCenterIndex i).val := by positivity
  constructor <;> linarith

end TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization
