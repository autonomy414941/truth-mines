module

public import TruthMines.Results.SubextremalKerrHorizonGluing.CentralBudgetAssembly

/-!
# Global exact torsion moment of the fourteen-window control

The covector-valued non-gradient moments combine using the
actual stereographic partition. The four optical reservoir
windows have no non-gradient force. The scalar gradient
remainder vanishes when the exact total potential is constant.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Finset MeasureTheory
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization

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
