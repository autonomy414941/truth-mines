module

public import TruthMines.Results.SubextremalKerrHorizonGluing.CentralControlPack

/-!
# From local moments to global torsion control
-/

@[expose] public section
noncomputable section

open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization

/-!
## The five actual native moments give the prescribed localized covector

The exact source-chart moments of the two derivative-gaining primary
windows and the three annular correction windows, after subtracting
the scalar potentials, sum to the prescribed local Cartesian
covector. This uses the native compact windows and the geometric
force, not an imposed torsion endpoint.
-/

section LocalMomentAssembly

open Filter Set Topology Finset
open Superposition Collar Rotation Correction Pulse TruthMines.BlackHoleUniqueness

lemma weighted_germ {A B : Pt2→ℝ} {p : Pt2} (h : A=ᶠ[𝓝 p] B) :
    weightedX A p=weightedX B p ∧ weightedY A p=weightedY B p := by
  simp [weightedX,weightedY,pderivX,pderivY,h.fderiv_eq (𝕜:=ℝ),h.eq_of_nhds]

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {r n : ℕ}

namespace WindowPack

variable (pack : WindowPack X (r+1) n)

theorem local_moment_sum {a : X→ℝ} {C : Bool→Data X} {U : Set Vec4}
    (b : Bool) (x : X) (I : Fin 5→Fin n) (u : X→Disk.Pair (r+5)) (o : Fin 5→ℝ)
    (hB : (pack.centralBase a C b x).Chart U)
    (hlog : ∀ w∈U,(pack.centralBase a C b x).logD 1 w=pack.expense b x w)
    (hmeta : ∀ j,(pack.W (I j)).source=b ∧ (pack.W (I j)).pol=localPol j ∧
      (pack.W (I j)).center=o j ∧ (pack.W (I j)).f=localWave j ∧ (pack.W (I j)).g=localQuadWave j)
    (hdata : ∀ j p,normSq2 p<4→(pack.W (I j)).amplitude b x p=localA b u o j x p ∧
      (pack.W (I j)).quadrature b x p=localB b u o j x p)
    (hodd : OddInput (by omega) b (u x))
    {p : Pt2} (hp : normSq2 p<4)
    (hz : ∀ j t,t∈uIcc (-(1/4):ℝ) (1/4)→windowPoint (o j) t p∈U) :
    (∑ j : Fin 5,pack.nonGradient a C b x (I j) p)=
      (localCut p*eval (by omega) b p (u x).1,localCut p*eval (by omega) b p (u x).2) := by
  have hn := (Disk.isOpen 4).mem_nhds hp
  have hA (j : Fin 5) : (pack.W (I j)).amplitude b x=ᶠ[𝓝 p] localA b u o j x := by
    filter_upwards [hn] with q hq using (hdata j q hq).1
  have hQ (j : Fin 5) : (pack.W (I j)).quadrature b x=ᶠ[𝓝 p] localB b u o j x := by
    filter_upwards [hn] with q hq using (hdata j q hq).2
  have hB' (j : Fin 5) : (pack.centralBase a C (pack.W (I j)).source x).Chart U := by
    rw [(hmeta j).1]; exact hB
  have hlog' (j : Fin 5) : ∀ w∈U,(pack.centralBase a C (pack.W (I j)).source x).logD 1 w=
      pack.expense (pack.W (I j)).source x w := by rw [(hmeta j).1]; exact hlog
  have hz' (j : Fin 5) : ∀ t∈uIcc (-(1/4):ℝ) (1/4),windowPoint (pack.W (I j)).center t p∈U := by
    rw [(hmeta j).2.2.1]; exact hz j
  have hs (j : Fin 5) (hj : j.val<2) :
      pack.nonGradient a C b x (I j) p=
        gain Waveform.seed (o j)•((localPol j).x*weightedX (localA b u o j x) p+
          (localPol j).y*weightedY (localA b u o j x) p,
          (localPol j).y*weightedX (localA b u o j x) p-(localPol j).x*weightedY (localA b u o j x) p) := by
    have hzero : (pack.W (I j)).quadrature (pack.W (I j)).source x=ᶠ[𝓝 p] (fun _=>0) := by
      rw [(hmeta j).1]
      have hq : localB b u o j x=(fun _=>0) := by
        fin_cases j <;> simp [localB] at *
      rw [← hq]
      exact hQ j
    have he := pack.native_single x (I j) p (hB' j) (hlog' j) (hz' j) hzero
    dsimp only at he
    rw [(hmeta j).1,(hmeta j).2.1,(hmeta j).2.2.1,(hmeta j).2.2.2.1,
      show localWave j=Waveform.seed by simp [localWave,hj]] at he
    obtain ⟨hX,hY⟩ := he
    obtain ⟨hx,hy⟩ := weighted_germ (hA j)
    unfold nonGradient momentPair dScalar
    ext <;> simp [hX,hY,hx,hy,smul_eq_mul]
  have hq (j : Fin 5) (hj : 2≤j.val) :
      pack.nonGradient a C b x (I j) p=
        (-quadGain (o j)*localB b u o j x p)•
          (pderivX (localA b u o j x) p,pderivY (localA b u o j x) p) := by
    have hf : (pack.W (I j)).f=Waveform.loop := by rw [(hmeta j).2.2.2.1]; simp [localWave,not_lt.mpr hj]
    have hg : (pack.W (I j)).g=Waveform.loop.diff := by rw [(hmeta j).2.2.2.2]; simp [localQuadWave,not_lt.mpr hj]
    have he := pack.native_quad x (I j) p (hB' j) (hlog' j) (hz' j) hf hg
    dsimp only at he
    rw [(hmeta j).1,(hmeta j).2.2.1] at he
    obtain ⟨hX,hY⟩ := he
    have hx : pderivX ((pack.W (I j)).amplitude b x) p=pderivX (localA b u o j x) p := by
      unfold pderivX; rw [(hA j).fderiv_eq]
    have hy : pderivY ((pack.W (I j)).amplitude b x) p=pderivY (localA b u o j x) p := by
      unfold pderivY; rw [(hA j).fderiv_eq]
    unfold nonGradient momentPair dScalar
    ext <;> simp [hX,hY,hx,hy,(hQ j).eq_of_nhds,smul_eq_mul]
  have hsum : (∑ j : Fin 5,pack.nonGradient a C b x (I j) p)=
      pack.nonGradient a C b x (I 0) p+pack.nonGradient a C b x (I 1) p+
      pack.nonGradient a C b x (I 2) p+pack.nonGradient a C b x (I 3) p+
      pack.nonGradient a C b x (I 4) p := by
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    abel
  rw [hsum,hs 0 (by decide),hs 1 (by decide),hq 2 (by decide),hq 3 (by decide),hq 4 (by decide)]
  have h := five_window_force (by omega : 2≤r+5) b (u x) (by omega) hodd
    (o 0) (o 1) (o 2) (o 3) (o 4) hp
  dsimp only at h
  apply Prod.ext
  · simp [localA,localB,localPol,plus,cross,smul_eq_mul]
    linarith [h.1]
  · simp [localA,localB,localPol,plus,cross,smul_eq_mul]
    linarith [h.2]

end WindowPack

end LocalMomentAssembly

/-!
## Global two-chart optical and scalar-potential budget assembly

The squared partition of unity combines the true reservoir
costs and potentials. The final fourteen-window pack has the
prescribed optical budget plus one constant and a spatially
constant scalar potential.
-/

section CentralBudgetAssembly

open Filter Set Topology Finset
open Superposition Collar Rotation Correction Pulse Reservoir TruthMines.BlackHoleUniqueness
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {s n : ℕ}

namespace WindowPack

variable (pack : WindowPack X s n)

lemma opticalBill_even (h : ∀ i,(pack.W i).EvenAmplitudes) (c : Bool) (x : X) (p : Pt2) :
    pack.opticalBill c x (halfTurn2 p)=pack.opticalBill c x p := by
  simp [opticalBill,SphereWindow.cost_even _ (h _)]

lemma scalarPotential_even (h : ∀ i,(pack.W i).EvenAmplitudes) (c : Bool) (x : X) (p : Pt2) :
    pack.scalarPotential c x (halfTurn2 p)=pack.scalarPotential c x p := by
  simp [scalarPotential,SphereWindow.potential_even _ (h _)]

end WindowPack

def reserveCost (R : Bool→Fin 2→SphereWindow X s) (b c : Bool) (x : X) (p : Pt2) :=
  (R b 0).costAt c x p+(R b 1).costAt c x p

def reservePotential (R : Bool→Fin 2→SphereWindow X s) (b c : Bool) (x : X) (p : Pt2) :=
  (R b 0).potentialAt c x p+(R b 1).potentialAt c x p

theorem reserve_budget_total (R : Bool→Fin 2→SphereWindow X s)
    (hsrc : ∀ b j,(R b j).source=b) (x : X) (L M : ℝ) {C V : Bool→Data X}
    (hC : ∀ b p,normSq2 p<4→1/4<normSq2 p→C (!b) x (stereoTransition2 p)=C b x p)
    (hV : ∀ b p,normSq2 p<4→1/4<normSq2 p→V (!b) x (stereoTransition2 p)=V b x p)
    (hR : ∀ b p,normSq2 p<4 → reserveCost R b b x p=leftWeight p^2*(L+C b x p) ∧
      reservePotential R b b x p=leftWeight p^2*(M+V b x p))
    (b : Bool) {p : Pt2} (hp : normSq2 p<4) :
    reserveCost R false b x p+reserveCost R true b x p=L+C b x p ∧
      reservePotential R false b x p+reservePotential R true b x p=M+V b x p := by
  have h : reserveCost R b b x p+reserveCost R (!b) b x p=L+C b x p ∧
      reservePotential R b b x p+reservePotential R (!b) b x p=M+V b x p := by
    obtain ⟨hc,hv⟩ := hR b p hp
    by_cases hq : 1/4<normSq2 p
    · have hn : normSq2 p≠0 := by linarith
      have hq' : normSq2 (stereoTransition2 p)<4 := by
        rw [normSq2_stereoTransition2 hn,div_lt_iff₀ (by linarith : 0<normSq2 p)]
        linarith
      obtain ⟨hc',hv'⟩ := hR (!b) (stereoTransition2 p) hq'
      have hcost : reserveCost R (!b) (!b) x (stereoTransition2 p)=reserveCost R (!b) b x p := by
        simp [reserveCost,SphereWindow.cost_stereo _ b x hn]
      have hpot : reservePotential R (!b) (!b) x (stereoTransition2 p)=reservePotential R (!b) b x p := by
        simp [reservePotential,SphereWindow.potential_stereo _ b x hn]
      rw [hcost,hC b p hp hq] at hc'
      rw [hpot,hV b p hp hq] at hv'
      rw [hc,hv,hc',hv',← add_mul,← add_mul,leftWeight_partition hn,one_mul,one_mul]
      exact ⟨rfl,rfl⟩
    · have hq' : normSq2 p≤1/4 := le_of_not_gt hq
      have hweight : leftWeight p=1 := by
        unfold leftWeight
        rw [psiStereo2_eq_one_of_le (by linarith),mul_one,Real.sin_pi_div_two]
      have hquiet (j : Fin 2) : (R (!b) j).costAt b x p=0 ∧ (R (!b) j).potentialAt b x p=0 := by
        have he := (R (!b) j).budget_quiet_closed x hq'
        rw [hsrc (!b) j,Bool.not_not] at he
        exact ⟨he.1,he.2.1⟩
      rw [hc,hv,hweight]
      simp [reserveCost,reservePotential,(hquiet 0).1,(hquiet 1).1,(hquiet 0).2,(hquiet 1).2]
  cases b
  · exact h
  · simpa [add_comm] using h

theorem full_budget_split (L : Bool→Fin 5→SphereWindow X s) (R : Bool→Fin 2→SphereWindow X s)
    (hL : ∀ b j,(L b j).center=localCenter b j)
    (hR : ∀ b j,(R b j).center=reservoirCenter earlyCenter lateCenter b j)
    (b : Bool) (x : X) (p : Pt2) :
    (fullPack L R hL hR).opticalBill b x p=(localPack L hL).opticalBill b x p+
      (reserveCost R false b x p+reserveCost R true b x p) ∧
    (fullPack L R hL hR).scalarPotential b x p=(localPack L hL).scalarPotential b x p+
      (reservePotential R false b x p+reservePotential R true b x p) := by
  unfold WindowPack.opticalBill WindowPack.scalarPotential
  rw [sum_fullIndices,sum_fullIndices,sum_localIndices,sum_localIndices]
  constructor <;> simp [fullPack_primary,fullPack_reservoir,localPack,reserveCost,reservePotential,Fin.sum_univ_two]

end CentralBudgetAssembly

/-!
## Global exact torsion moment of the fourteen-window control

The covector-valued non-gradient moments combine using the
actual stereographic partition. The four optical reservoir
windows have no non-gradient force. The scalar gradient
remainder vanishes when the exact total potential is constant.
-/

open Filter Set Topology Finset MeasureTheory
open Superposition Collar Rotation Correction Pulse Reservoir TruthMines.BlackHoleUniqueness
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {r : ℕ}

def centerPatch (b : Bool) : Patch := ⟨b,-2,15⟩
def centerStart (X : Type) : X→ℝ := fun _=>-1

theorem global_nonGradient_sum (L : Bool→Fin 5→SphereWindow X (r+1))
    (R : Bool→Fin 2→SphereWindow X (r+1))
    (hL : ∀ b j,(L b j).center=localCenter b j)
    (hR : ∀ b j,(R b j).center=reservoirCenter earlyCenter lateCenter b j)
    (u : Bool→X→Disk.Pair (r+5)) (x : X) {C : Bool→Data X}
    (T : Bool→X→Pt2→Pt2)
    (hT : ∀ b p,normSq2 p<4→1/4<normSq2 p→T b x p=covectorPull p (T (!b) x (stereoTransition2 p)))
    (hpart : ∀ b p,normSq2 p<4→
      localCut p*eval (by omega) b p ((u b x).1)=psiStereo2 p*(T b x p).1 ∧
      localCut p*eval (by omega) b p ((u b x).2)=psiStereo2 p*(T b x p).2)
    (hodd : ∀ b,OddInput (by omega) b (u b x))
    (hmeta : ∀ b j,(L b j).source=b ∧ (L b j).pol=localPol j ∧
      (L b j).f=localWave j ∧ (L b j).g=localQuadWave j)
    (hdata : ∀ b j p,normSq2 p<4→(L b j).amplitude b x p=localA b (u b) (localCenter b) j x p ∧
      (L b j).quadrature b x p=localB b (u b) (localCenter b) j x p)
    (hRmeta : ∀ b j,(R b j).source=b ∧ (R b j).f=Waveform.loop)
    (hRzero : ∀ b j p,normSq2 p<4→(R b j).quadrature b x p=0)
    (hC : ∀ b p,normSq2 p≠0→C (!b) x (stereoTransition2 p)=C b x p)
    (hChart : ∀ b,((fullPack L R hL hR).centralBase (centerStart X) C b x).Chart (cylH4 (-2) 15))
    (hLog : ∀ b z,z∈cylH4 (-2) 15→
      ((fullPack L R hL hR).centralBase (centerStart X) C b x).logD 1 z=(fullPack L R hL hR).expense b x z)
    (hTr : ∀ b z,z∈cylH4 (-2) 15→
      ((fullPack L R hL hR).centralBase (centerStart X) C b x).tr 1 z=1)
    (b : Bool) {p : Pt2} (hp : normSq2 p<4) :
    ∑ i : Fin 14,(fullPack L R hL hR).nonGradient (centerStart X) C b x i p=T b x p := by
  let P := fullPack L R hL hR
  let a := centerStart X
  have hbounds (i : Fin 14) : -2<(P.W i).center-1/4 ∧ (P.W i).center+1/4<15 := by
    obtain ⟨h₁,h₂⟩ := fullPack_bounds L R hL hR i
    exact ⟨by linarith,by linarith⟩
  have hleft (b : Bool) (p : Pt2) (hp : normSq2 p<4) :
      (∑ j : Fin 5,P.nonGradient a C b x (primaryIndex b j) p)=psiStereo2 p•T b x p := by
    have hm (j : Fin 5) : (P.W (primaryIndex b j)).source=b ∧ (P.W (primaryIndex b j)).pol=localPol j ∧
        (P.W (primaryIndex b j)).center=localCenter b j ∧ (P.W (primaryIndex b j)).f=localWave j ∧
        (P.W (primaryIndex b j)).g=localQuadWave j := by
      rw [show P.W (primaryIndex b j)=L b j from fullPack_primary L R hL hR b j]
      exact ⟨(hmeta b j).1,(hmeta b j).2.1,hL b j,(hmeta b j).2.2.1,(hmeta b j).2.2.2⟩
    have hd (j : Fin 5) (q : Pt2) (hq : normSq2 q<4) :
        (P.W (primaryIndex b j)).amplitude b x q=localA b (u b) (localCenter b) j x q ∧
        (P.W (primaryIndex b j)).quadrature b x q=localB b (u b) (localCenter b) j x q := by
      rw [show P.W (primaryIndex b j)=L b j from fullPack_primary L R hL hR b j]
      exact hdata b j q hq
    have hz (j : Fin 5) (t : ℝ) (ht : t∈uIcc (-(1/4):ℝ) (1/4)) :
        windowPoint (localCenter b j) t p∈cylH4 (-2) 15 := by
      rw [← (hm j).2.2.1]
      exact WindowPack.windowPoint_mem hp (hbounds (primaryIndex b j)).1 (hbounds (primaryIndex b j)).2 ht
    rw [P.local_moment_sum b x (primaryIndex b) (u b) (localCenter b) (hChart b) (hLog b)
      hm hd (hodd b) hp hz]
    exact Prod.ext (hpart b p hp).1 (hpart b p hp).2
  have hres (b : Bool) (j : Fin 2) (p : Pt2) (hp : normSq2 p<4) :
      P.nonGradient a C b x (reservoirIndex b j) p=0 := by
    let i := reservoirIndex b j
    let W := P.W i
    have hW : W=R b j := fullPack_reservoir L R hL hR b j
    have hsrc : W.source=b := by rw [hW]; exact (hRmeta b j).1
    have hf : W.f=Waveform.loop := by rw [hW]; exact (hRmeta b j).2
    have hzero : W.quadrature W.source x=ᶠ[𝓝 p] (fun _=>0) := by
      rw [hsrc,hW]
      filter_upwards [(Disk.isOpen 4).mem_nhds hp] with q hq
      exact hRzero b j q hq
    have hB' : (P.centralBase a C W.source x).Chart (cylH4 (-2) 15) := by rw [hsrc]; exact hChart b
    have hLog' : ∀ z∈cylH4 (-2) 15,(P.centralBase a C W.source x).logD 1 z=P.expense W.source x z := by
      rw [hsrc]; exact hLog b
    have hz : ∀ t∈uIcc (-(1/4):ℝ) (1/4),windowPoint W.center t p∈cylH4 (-2) 15 :=
      fun _ ht=>WindowPack.windowPoint_mem hp (hbounds i).1 (hbounds i).2 ht
    have he := P.native_single x i p hB' hLog' hz hzero
    change P.windowMoment a C W.source x i 2 p=_ ∧ P.windowMoment a C W.source x i 3 p=_ at he
    rw [hsrc,hf] at he
    have hg : gain Waveform.loop W.center=0 := by simp [gain,Waveform.loop_zero]
    rw [hg] at he
    change P.nonGradient a C b x i p=0
    unfold WindowPack.nonGradient WindowPack.momentPair dScalar
    ext <;> simp [he.1,he.2]
  have hprimOther : (∑ j : Fin 5,P.nonGradient a C b x (primaryIndex (!b) j) p)=
      (1-psiStereo2 p)•T b x p := by
    by_cases hq : 1/4<normSq2 p
    · have hn : normSq2 p≠0 := by linarith
      have hq' : normSq2 (stereoTransition2 p)<4 := by
        rw [normSq2_stereoTransition2 hn,div_lt_iff₀ (by linarith : 0<normSq2 p)]
        linarith
      have he (j : Fin 5) : P.nonGradient a C b x (primaryIndex (!b) j) p=
          covectorPull p (P.nonGradient a C (!b) x (primaryIndex (!b) j) (stereoTransition2 p)) :=
        P.nonGradient_stereo b x (hChart b) (hChart (!b)) (hTr b) (hTr (!b)) (hC b)
          _ hp hq (hbounds _).1 (hbounds _).2
      simp_rw [he]
      rw [← covectorPull_sum,hleft (!b) _ hq',covectorPull_smul,← hT b p hp hq]
      have hψ := psiStereo2_partition hn
      rw [show psiStereo2 (stereoTransition2 p)=1-psiStereo2 p by linarith]
    · have hq' : normSq2 p≤1/4 := le_of_not_gt hq
      have he (j : Fin 5) : P.nonGradient a C b x (primaryIndex (!b) j) p=0 := by
        let i := primaryIndex (!b) j
        have hsrc : (P.W i).source= !b := by
          rw [show P.W i=L (!b) j from fullPack_primary L R hL hR (!b) j]
          exact (hmeta (!b) j).1
        have hh : (!(P.W i).source)=b := by rw [hsrc,Bool.not_not]
        have hB' : (P.centralBase a C (!(P.W i).source) x).Chart (cylH4 (-2) 15) := by rw [hh]; exact hChart b
        have hLog' : ∀ z∈cylH4 (-2) 15,(P.centralBase a C (!(P.W i).source) x).logD 1 z=P.expense (!(P.W i).source) x z := by
          rw [hh]; exact hLog b
        have hTr' : ∀ z∈cylH4 (-2) 15,(P.centralBase a C (!(P.W i).source) x).tr 1 z=1 := by
          rw [hh]; exact hTr b
        simpa only [hh] using P.nonGradient_quiet_closed x i hB' hLog' hTr' hq' (hbounds i).1 (hbounds i).2
      simp [he,psiStereo2_eq_one_of_le (by linarith : normSq2 p≤1/2)]
  have hresOther (j : Fin 2) : P.nonGradient a C b x (reservoirIndex (!b) j) p=0 := by
    by_cases hq : 1/4<normSq2 p
    · have hn : normSq2 p≠0 := by linarith
      have hq' : normSq2 (stereoTransition2 p)<4 := by
        rw [normSq2_stereoTransition2 hn,div_lt_iff₀ (by linarith : 0<normSq2 p)]
        linarith
      rw [P.nonGradient_stereo b x (hChart b) (hChart (!b)) (hTr b) (hTr (!b)) (hC b)
        _ hp hq (hbounds _).1 (hbounds _).2,hres (!b) j _ hq',covectorPull_zero]
    · let i := reservoirIndex (!b) j
      have hsrc : (P.W i).source= !b := by
        rw [show P.W i=R (!b) j from fullPack_reservoir L R hL hR (!b) j]
        exact (hRmeta (!b) j).1
      have hh : (!(P.W i).source)=b := by rw [hsrc,Bool.not_not]
      have hB' : (P.centralBase a C (!(P.W i).source) x).Chart (cylH4 (-2) 15) := by rw [hh]; exact hChart b
      have hLog' : ∀ z∈cylH4 (-2) 15,(P.centralBase a C (!(P.W i).source) x).logD 1 z=P.expense (!(P.W i).source) x z := by
        rw [hh]; exact hLog b
      have hTr' : ∀ z∈cylH4 (-2) 15,(P.centralBase a C (!(P.W i).source) x).tr 1 z=1 := by
        rw [hh]; exact hTr b
      simpa only [hh] using P.nonGradient_quiet_closed x i hB' hLog' hTr' (le_of_not_gt hq) (hbounds i).1 (hbounds i).2
  have hsum : (∑ j : Fin 5,P.nonGradient a C b x (primaryIndex b j) p)+
      (∑ j : Fin 5,P.nonGradient a C b x (primaryIndex (!b) j) p)=T b x p := by
    rw [hleft b p hp,hprimOther,← add_smul]
    simp
  change ∑ i : Fin 14,P.nonGradient a C b x i p=_
  have hr₀ : (∑ j : Fin 2,P.nonGradient a C b x (reservoirIndex b j) p)=0 :=
    Finset.sum_eq_zero fun j _=>hres b j p hp
  have hr₁ : (∑ j : Fin 2,P.nonGradient a C b x (reservoirIndex (!b) j) p)=0 :=
    Finset.sum_eq_zero fun j _=>hresOther j
  rw [sum_fullIndices]
  cases b
  · change _+((∑ j : Fin 2,P.nonGradient a C false x (reservoirIndex false j) p)+(∑ j : Fin 2,P.nonGradient a C false x (reservoirIndex true j) p))=_
    simp only [Bool.not_false] at hr₁ hsum
    rw [hr₀,hr₁,add_zero,add_zero]
    exact hsum
  · change _+((∑ j : Fin 2,P.nonGradient a C true x (reservoirIndex false j) p)+(∑ j : Fin 2,P.nonGradient a C true x (reservoirIndex true j) p))=_
    simp only [Bool.not_true] at hr₁ hsum
    rw [hr₀,hr₁,add_zero,add_zero,add_comm]
    exact hsum

end TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization
