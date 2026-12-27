module

public import TruthMines.Results.SubextremalKerrHorizonGluing.CentralRay
public import TruthMines.Results.SubextremalKerrHorizonGluing.LocalWindowAssembly

/-!
# Exact optical and scalar-potential budgets of the actual windows

The cost is invariant under translation of a compact time window.
The scalar-potential coefficient has the exponential position factor.
The angular budget functions are intrinsic scalars and retain the
Sobolev regularity of the amplitude families.
-/

@[expose] public section
noncomputable section

open Filter Set Topology MeasureTheory Finset
open scoped ContDiff BigOperators

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization

open Superposition Collar Rotation Correction Pulse TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : ℕ}

namespace SphereWindow

variable (W : SphereWindow X s)

def costAt (c : Bool) (x : X) (p : Pt2) :=
  Waveform.cost (Waveform.mix W.f W.g (W.amplitude c x p) (W.quadrature c x p))
    (Waveform.mix W.f W.g (W.amplitude c x p) (W.quadrature c x p))

def potentialAt (c : Bool) (x : X) (p : Pt2) :=
  Real.exp W.center*Waveform.flux W.f W.f*(W.amplitude c x p)^2/2+
    Real.exp W.center*Waveform.flux W.g W.g*(W.quadrature c x p)^2/2

lemma amplitude_cut (c : Bool) : CutRep c s (W.amplitude c) :=
  ⟨W.A,W.smoothA,Eventually.of_forall fun _ _ _=>rfl⟩

lemma quadrature_cut (c : Bool) : CutRep c s (W.quadrature c) :=
  ⟨W.B,W.smoothB,Eventually.of_forall fun _ _ _=>rfl⟩

theorem cost_cut (c : Bool) : CutRep c s (W.costAt c) := by
  have a := W.amplitude_cut c
  have b := W.quadrature_cut c
  refine (((a.pow 2).scale (Waveform.cost W.f W.f)).add
    (((a.mul b).scale (2*Waveform.cost W.f W.g)).add
      ((b.pow 2).scale (Waveform.cost W.g W.g)))).congr ?_
  intro x p
  rw [costAt,Waveform.cost_mix,Waveform.bill]
  ring

theorem potential_cut (c : Bool) : CutRep c s (W.potentialAt c) := by
  have a := W.amplitude_cut c
  have b := W.quadrature_cut c
  refine (((a.pow 2).scale (Real.exp W.center*Waveform.flux W.f W.f/2)).add
    ((b.pow 2).scale (Real.exp W.center*Waveform.flux W.g W.g/2))).congr ?_
  intro x p
  unfold potentialAt
  ring

lemma cost_stereo (c : Bool) (x : X) {p : Pt2} (hp : normSq2 p≠0) :
    W.costAt (!c) x (stereoTransition2 p)=W.costAt c x p := by
  simp [costAt,W.amplitude_stereo c x hp,W.quadrature_stereo c x hp]

lemma potential_stereo (c : Bool) (x : X) {p : Pt2} (hp : normSq2 p≠0) :
    W.potentialAt (!c) x (stereoTransition2 p)=W.potentialAt c x p := by
  simp [potentialAt,W.amplitude_stereo c x hp,W.quadrature_stereo c x hp]

lemma cost_even (he : W.EvenAmplitudes) (c : Bool) (x : X) (p : Pt2) :
    W.costAt c x (halfTurn2 p)=W.costAt c x p := by
  simp [costAt,(he c x p).1,(he c x p).2]

lemma potential_even (he : W.EvenAmplitudes) (c : Bool) (x : X) (p : Pt2) :
    W.potentialAt c x (halfTurn2 p)=W.potentialAt c x p := by
  simp [potentialAt,(he c x p).1,(he c x p).2]

lemma timeEnergy_cont (c : Bool) (x : X) (p : Pt2) :
    Continuous (fun t : ℝ=>(W.rhoV c x (mkVec4 0 t p.1 p.2))^2/4) := by
  have hf : Continuous (fun t : ℝ=>W.f.diff (t-W.center)) := W.f.diff.smooth.continuous.comp (continuous_id.sub continuous_const)
  have hg : Continuous (fun t : ℝ=>W.g.diff (t-W.center)) := W.g.diff.smooth.continuous.comp (continuous_id.sub continuous_const)
  simpa only [rhoV,angle,mkVec4_one,mkVec4_two,mkVec4_three,Prod.mk.eta,Pi.pow_apply,Pi.mul_apply,Pi.add_apply] using
    ((((continuous_const.mul hf).add (continuous_const.mul hg)).pow 2).div_const (4:ℝ) :
      Continuous (fun t : ℝ=>(W.amplitude c x p*W.f.diff (t-W.center)+
        W.quadrature c x p*W.g.diff (t-W.center))^2/4))

theorem cost_window (c : Bool) (x : X) (p : Pt2) :
    (∫ t in W.center-1/4..W.center+1/4,(W.rhoV c x (mkVec4 0 t p.1 p.2))^2/4)=W.costAt c x p := by
  let u := Waveform.mix W.f W.g (W.amplitude c x p) (W.quadrature c x p)
  let v := (u.diff.prod u.diff).scale (1/4)
  have he (t : ℝ) : (W.rhoV c x (mkVec4 0 t p.1 p.2))^2/4=v (t-W.center) := by
    unfold v u
    rw [Waveform.mix_diff]
    simp [rhoV,angle,Waveform.scale,Waveform.prod,Waveform.mix,Waveform.add]
    ring
  simp_rw [he]
  rw [Waveform.plain]
  unfold v costAt Waveform.cost Waveform.pair
  rw [Waveform.L_scale]
  ring

theorem cost_integral (c : Bool) (x : X) (p : Pt2) {a d : ℝ}
    (ha : a≤W.center-1/4) (hd : W.center+1/4≤d) :
    (∫ t in a..d,(W.rhoV c x (mkVec4 0 t p.1 p.2))^2/4)=W.costAt c x p := by
  let F (t : ℝ) := (W.rhoV c x (mkVec4 0 t p.1 p.2))^2/4
  have hF : Continuous F := W.timeEnergy_cont c x p
  have h₁ : (∫ t in a..W.center-1/4,F t)=0 := by
    rw [← intervalIntegral.integral_zero]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le ha] at ht
    have ht' : 1/16 < |(mkVec4 0 t p.1 p.2) 1-W.center| := by
      rw [mkVec4_one]
      exact lt_abs.mpr (Or.inr (by linarith [ht.2]))
    unfold F
    rw [W.rhoV_off c x ht']
    norm_num
  have h₂ : (∫ t in W.center+1/4..d,F t)=0 := by
    rw [← intervalIntegral.integral_zero]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hd] at ht
    have ht' : 1/16 < |(mkVec4 0 t p.1 p.2) 1-W.center| := by
      rw [mkVec4_one]
      exact lt_abs.mpr (Or.inl (by linarith [ht.1]))
    unfold F
    rw [W.rhoV_off c x ht']
    norm_num
  have h₃ := intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable (μ:=volume) a (W.center-1/4)) (hF.intervalIntegrable (μ:=volume) (W.center-1/4) (W.center+1/4))
  have h₄ := intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable (μ:=volume) a (W.center+1/4)) (hF.intervalIntegrable (μ:=volume) (W.center+1/4) d)
  change (∫ t in a..d,F t)=_
  have hwin : (∫ t in W.center-1/4..W.center+1/4,F t)=W.costAt c x p := W.cost_window c x p
  linarith

end SphereWindow

lemma cut_finset_sum {ι : Type} {c : Bool} (T : Finset ι) {F : ι→Data X}
    (h : ∀ i∈T,CutRep c s (F i)) :
    CutRep c s (fun x p=>∑ i∈T,F i x p) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp only [sum_empty]; exact CutRep.const 0
  | @insert i T hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj=>h j (mem_insert_of_mem hj)))

namespace WindowPack

variable {n : ℕ} (pack : WindowPack X s n)

def opticalBill (c : Bool) (x : X) (p : Pt2) := ∑ i : Fin n,(pack.W i).costAt c x p
def scalarPotential (c : Bool) (x : X) (p : Pt2) := ∑ i : Fin n,(pack.W i).potentialAt c x p

theorem opticalBill_cut (c : Bool) : CutRep c s (pack.opticalBill c) :=
  cut_finset_sum Finset.univ fun i _=>(pack.W i).cost_cut c

theorem scalarPotential_cut (c : Bool) : CutRep c s (pack.scalarPotential c) :=
  cut_finset_sum Finset.univ fun i _=>(pack.W i).potential_cut c

theorem opticalBill_stereo (c : Bool) (x : X) {p : Pt2} (hp : normSq2 p≠0) :
    pack.opticalBill (!c) x (stereoTransition2 p)=pack.opticalBill c x p := by
  simp [opticalBill,SphereWindow.cost_stereo _ c x hp]

theorem scalarPotential_stereo (c : Bool) (x : X) {p : Pt2} (hp : normSq2 p≠0) :
    pack.scalarPotential (!c) x (stereoTransition2 p)=pack.scalarPotential c x p := by
  simp [scalarPotential,SphereWindow.potential_stereo _ c x hp]

theorem expense_integral (c : Bool) (x : X) (p : Pt2) {a d : ℝ}
    (ha : ∀ i,a≤(pack.W i).center-1/4) (hd : ∀ i,(pack.W i).center+1/4≤d) :
    (∫ t in a..d,pack.expense c x (mkVec4 0 t p.1 p.2))=(d-a)/4+pack.opticalBill c x p := by
  let F (i : Fin n) (t : ℝ) := ((pack.W i).rhoV c x (mkVec4 0 t p.1 p.2))^2/4
  have hF (i : Fin n) : Continuous (F i) := (pack.W i).timeEnergy_cont c x p
  have hSum : Continuous (fun t=>∑ i : Fin n,F i t) := continuous_finset_sum _ fun i _=>hF i
  change (∫ t in a..d,(1/4:ℝ)+∑ i : Fin n,F i t)=_
  rw [intervalIntegral.integral_add intervalIntegrable_const (hSum.intervalIntegrable a d),
    intervalIntegral.integral_finset_sum (fun i _=>(hF i).intervalIntegrable a d),intervalIntegral.integral_const]
  simp_rw [show ∀ i,(∫ t in a..d,F i t)=(pack.W i).costAt c x p from
    fun i=>(pack.W i).cost_integral c x p (ha i) (hd i)]
  simp [opticalBill,smul_eq_mul]
  ring

end WindowPack

end TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization
