/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicPointwiseTailVanishing
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogVanishingToMetric
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicFiniteCollarExtraction
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicCollarPackaging

/-!
# From actual almost-everywhere tail vanishing to the true collar

Every section point has an active angular partition chart, even at
a rotation axis. The true cross-chart transformed energy supplies
vanishing on all remaining support points, including their
boundaries. Periodicity removes the time restriction; the
already established exact normal-chart packaging then gives
stationarity of the original metric on one common collar.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset MeasureTheory
open scoped ContDiff Topology ENNReal

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

namespace HorizonShell4.AngularPartition
variable {S:HorizonShell4} (p:S.AngularPartition) {Ω:ℝ} {g:MetricField}
    (A:∀ i:Fin p.n,p.PreparedPiece (g:=g) Ω i)

theorem collar_time_zero_of_tail_ae {δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0) (T:ℝ)
    (hae:∀ sgn:ℝ,sgn=1∨sgn= -1→∀ i:Fin p.n,
      ∀ᵐ z∂(volume.restrict ((A i).tailRegion T)),T+1<z 1→(A i).P.logFieldEnergy Γ sgn z=0):
    ∃ ε:ℝ,0<ε∧ε≤S.r₀∧∀ x∈S.collar ε,∀ a b:I,D 0 (fun y=>g y a b) x=0:=by
  classical
  choose T₀ hT₀ hdom using fun i:Fin p.n=>(A i).tailRegion_logTail hg hΩ
  choose T₁ hT₁ C hC hcomp using fun i j:Fin p.n=>(A i).overlapRegion_energy_bound (A j) hg hΩ
  let Tfin:=max (T+1) (∑ i:Fin p.n,(T₀ i+∑ j:Fin p.n,T₁ i j))
  have hTf:T+1≤Tfin:=le_max_left _ _
  have hTi(i:Fin p.n):T₀ i≤Tfin:=by
    have hh:T₀ i≤T₀ i+∑ j:Fin p.n,T₁ i j:=
      le_add_of_nonneg_right (Finset.sum_nonneg fun j _=>hT₁ i j)
    exact hh.trans ((Finset.single_le_sum (fun x _=>add_nonneg (hT₀ x)
      (Finset.sum_nonneg fun y _=>hT₁ x y)) (Finset.mem_univ i)).trans (le_max_right _ _))
  have hTij(i j:Fin p.n):T₁ i j≤Tfin:=by
    refine (Finset.single_le_sum (fun x _=>hT₁ i x) (Finset.mem_univ j)).trans ?_
    exact ((le_add_of_nonneg_left (hT₀ i)).trans (Finset.single_le_sum
      (fun x _=>add_nonneg (hT₀ x) (Finset.sum_nonneg fun y _=>hT₁ x y))
      (Finset.mem_univ i))).trans (le_max_right _ _)
  have hpoint(i:Fin p.n)(sgn:ℝ)(hs:sgn=1∨sgn= -1)
      (z:E)(hz:z∈(A i).tailRegion Tfin)(ht:Tfin<z 1):
      (A i).P.logFieldEnergy Γ sgn z=0:=by
    let q:=(p.chart i).horizonSectionPoint z
    have hq:q∈p.supportSection i:=((A i).tailRegion_point hz).1
    obtain ⟨j,hj⟩:∃ j:Fin p.n,p.weight j q≠0:=by
      by_contra! h
      have hsum:=p.sum_one q hq.1
      simp [h] at hsum
    have ho:z∈(A i).overlapRegion (j:=j) Tfin:=(A i).tailRegion_overlap_active hz hj
    let w:=(p.chart i).helicalBlockMap (p.chart j) Ω 0 z
    have hw:w∈(A j).tailRegion Tfin:=(A j).overlapRegion_subset Tfin
      ((A i).overlapRegion_maps (A j) hg Tfin ho)
    have hw1:w 1=z 1:=rfl
    have hd:w∈(A j).P.logDomain Γ:=
      (hdom j w ⟨hw.1,hw.2.1,(hTi j).trans hw.2.2⟩ sgn hs).1
    have hvar:w∈(A j).P.logDomain Γ:=hd
    rw [(A j).P.logDomain_eq_preimage (A j).periodic Γ] at hvar
    have hχ:(A j).angularWeight w≠0:=
      ((A i).logOverlap_calibration (A j) hg ho.1 (p.weight j)).trans_ne hj
    have hχ':(A j).angularWeight (embed4 0 (proj4 w))≠0:=by
      have he: (A j).angularWeight (embed4 0 (proj4 w))=(A j).angularWeight w:=by
        have h:=(A j).angularWeight_time (embed4 0 (proj4 w)) (w 0)
        rw [←congrFun (HorizonShell4.vTranslationFlow_eq_add (w 0)) (embed4 0 (proj4 w)),
          HorizonShell4.vTranslationFlow,proj4_embed4,embed4_zero_coord,zero_add,embed4_proj4] at h
        exact h.symm
      rwa [he]
    have hwzero: (A j).P.logFieldEnergy Γ sgn w=0:=
      (A j).activeTail_field_zero hg hΩ hs T (hae sgn hs j) w
        ⟨⟨hvar,hχ'⟩,by change T+1<w 1;rw [hw1];exact hTf.trans_lt ht⟩
    have hle:=(hcomp i j z ⟨ho.1,ho.2.1,(hTij i j).trans ho.2.2⟩ sgn hs).1
    change (A i).P.logFieldEnergy Γ sgn z≤C i j*(A j).P.logFieldEnergy Γ sgn w at hle
    rw [hwzero,mul_zero] at hle
    exact le_antisymm hle ((A i).P.logFieldEnergy_nonneg Γ sgn z)
  have hall(i:Fin p.n)(b:E)(hb:b∈p.baseSpacetime i)(v t:ℝ)(ht:Tfin<t)
      (sgn:ℝ)(hs:sgn=1∨sgn= -1):
      (A i).P.logFieldEnergy Γ sgn (b+v • e 0+t • e 1)=0:=by
    let P:=HorizonShell4.period Ω
    have hP:0<P:=HorizonShell4.period_pos hΩ
    let v':=toIcoMod hP 0 v
    let n:=toIcoDiv hP 0 v
    have hv':v'∈Ico 0 P:=toIcoMod_mem_Ico' hP v
    let z:=b+v • e 0+t • e 1
    let z':=b+v' • e 0+t • e 1
    obtain ⟨hb0,hb1⟩:=p.baseSpacetime_zero i hb
    have hz':z'∈(A i).tailRegion Tfin:=by
      refine ⟨?_,?_,?_⟩
      · change (A i).logBase (b+v' • e 0+t • e 1)∈_
        rwa [(A i).logBase_reconstruct_coordinates hb]
      · simpa [z',cylStrip,hb0,e] using (show v'∈Icc 0 P from ⟨hv'.1,hv'.2.le⟩)
      · simpa [z',hb1,e] using ht.le
    have ht':Tfin<z' 1:=by simpa [z',hb1,e] using ht
    have hzero:=hpoint i sgn hs z' hz' ht'
    have hd:z'∈(A i).P.logDomain Γ:=
      (hdom i z' ⟨hz'.1,hz'.2.1,(hTi i).trans hz'.2.2⟩ sgn hs).1
    have hy:proj4 z'∈(A i).P.logSpatialDomain Γ:=by
      rwa [(A i).P.logDomain_eq_preimage (A i).periodic Γ] at hd
    have hp:Function.Periodic (fun v=> (A i).P.logFieldEnergy Γ sgn (embed4 v (proj4 z'))) P:=
      (A i).logField_periodic hg hΩ hs hy
    have hshift: v'=v-n • P:=rfl
    have hper:=hp.sub_zsmul_eq (x:=v) n
    have he₁:embed4 v' (proj4 z')=z':=by
      rw [←show z' 0=v' by simp [z',hb0,e],embed4_proj4]
    have he₂:embed4 v (proj4 z')=z:=by
      funext a
      refine Fin.cases ?_ (fun j=>?_) a
      · simp [z,hb0,e]
      · simp [z,z',proj4,e,Fin.succ_ne_zero]
    rw [←hshift,he₁,he₂,hzero] at hper
    exact hper.symm
  exact p.finiteCollar_time_zero hg hΩ
    (fun i=>p.logTail_to_piece_time_zero (A i) hg hΩ (fun b hb v t ht sgn hs=>hall i b hb v t ht sgn hs))

end HorizonShell4.AngularPartition
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
