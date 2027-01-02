/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticInteriorTimeBound
public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticCollarFlowAgreement

/-! # Actual finite maximal interior time intervals and local endpoint data -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric
open scoped Topology ContDiff Manifold
open TruthMines.Core.Geometry.Lorentzian.ManifoldFlow

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity.StaticEigenlineCover
variable {M : Type*} [TopologicalSpace M] [ChartedSpace HalfSpace3 M] [IsManifold I3 ∞ M]
  [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
variable (S : CompactOrientedStaticDeSitterTriple M) (hgap : HasSimpleLeastRicciSpectrum S)
local notation "C" => StaticEigenlineCover S hgap
local notation "A" => StaticInterior C
local notation "F" => interiorFlow S hgap
local notation "D" => timeDomain S hgap
local notation "ι" => (StaticInterior.val (N:=C))

def pastTime (p : A) : ℝ := sInf (D p)
def futureTime (p : A) : ℝ := sSup (D p)

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
theorem timeDomain_open (p : A) : IsOpen (D p) :=
  (F).open_domain.preimage (continuous_id.prodMk continuous_const)

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
theorem timeDomain_ordConnected' (p : A) : (D p).OrdConnected := (F).interval p

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
theorem timeDomain_zero (p : A) : 0∈D p := (F).zero_mem p

theorem timeDomain_bounds (p : A) :
    pastTime S hgap p<0 ∧ 0<futureTime S hgap p ∧
      D p=Ioo (pastTime S hgap p) (futureTime S hgap p) := by
  obtain ⟨R,hR,hRcap,hDiam⟩ := interiorFlow_timeDomain_diameter S hgap
  let K := Real.pi*R/min (S.Λ/3) 1
  have hzero : (0:ℝ)∈D p := timeDomain_zero S hgap p
  have hbounded : ∀ t∈D p, -K<t ∧ t<K := by
    intro t ht
    have h := hDiam p 0 t hzero ht
    rw [sub_zero] at h
    exact abs_lt.mp h
  have hAb : BddAbove (D p) := ⟨K,fun t ht=>(hbounded t ht).2.le⟩
  have hBe : BddBelow (D p) := ⟨-K,fun t ht=>(hbounded t ht).1.le⟩
  have hDsub : Ioo (pastTime S hgap p) (futureTime S hgap p)⊆D p :=
    (show IsConnected (D p) from ⟨⟨0,hzero⟩,((F).interval p).isPreconnected⟩).Ioo_csInf_csSup_subset hBe hAb
  have hDsup : D p⊆Ioo (pastTime S hgap p) (futureTime S hgap p) := by
    intro t ht
    obtain ⟨ε,hε,hεD⟩ := Metric.mem_nhds_iff.mp ((timeDomain_open S hgap p).mem_nhds ht)
    have h1 : t-ε/2∈D p := hεD (by
      rw [mem_ball,Real.dist_eq,show t-ε/2-t=-(ε/2) by ring,abs_neg,abs_of_pos (half_pos hε)]
      linarith)
    have h2 : t+ε/2∈D p := hεD (by
      rw [mem_ball,Real.dist_eq,show t+ε/2-t=ε/2 by ring,abs_of_pos (half_pos hε)]
      linarith)
    exact ⟨(csInf_le hBe h1).trans_lt (by linarith), (by linarith : t<t+ε/2).trans_le (le_csSup hAb h2)⟩
  have h0 := hDsup hzero
  exact ⟨h0.1,h0.2,Subset.antisymm hDsup hDsub⟩

theorem timeDomain_shift (p : A) (s : ℝ) (hs : s∈D p) :
    pastTime S hgap ((F).flow s p)=pastTime S hgap p-s ∧
    futureTime S hgap ((F).flow s p)=futureTime S hgap p-s := by
  have h := timeDomain_bounds S hgap p
  have h' := timeDomain_bounds S hgap ((F).flow s p)
  have hEq : Ioo (pastTime S hgap ((F).flow s p)) (futureTime S hgap ((F).flow s p)) =
      Ioo (pastTime S hgap p-s) (futureTime S hgap p-s) := by
    ext t
    rw [←h'.2.2]
    change (t,(F).flow s p)∈(F).domain↔_
    rw [(F).add_domain hs,show (s+t,p)∈(F).domain ↔ s+t∈D p from Iff.rfl,h.2.2]
    simp only [mem_Ioo]
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  have hab := h'.1.trans h'.2.1
  have hab' : pastTime S hgap p-s<futureTime S hgap p-s := by linarith [h.1,h.2.1]
  have h1 := (Ioo_subset_Ioo_iff hab).mp hEq.le
  have h2 := (Ioo_subset_Ioo_iff hab').mp hEq.ge
  exact ⟨le_antisymm h2.1 h1.1,le_antisymm h1.2 h2.2⟩

/-- A collar's actual face is precisely the corresponding finite end of
    the maximal interior interval. The limit is along the full interval,
    not just the local collar subinterval. -/
theorem collar_native_flow_endpoint {z : C} {s : Bool}
    (B : NativeBoundaryCollar z (inwardLine S hgap s)) {r a : ℝ}
    (hr : 0<r) (hrect : ball (0,B.b) r⊆B.model.source) {y : HalfSpaceTangentialEuc}
    (hy : y∈ball B.b r) (ha : 0<a) (har : a<r) (p : A) (hp : ι p=B.point (a,y)) :
    (if s then pastTime S hgap p else futureTime S hgap p)=collarFaceTime s a ∧
    Tendsto (coverTrajectory S hgap p)
      (𝓝[D p] (collarFaceTime s a)) (𝓝 (B.point (0,y))) := by
  have hD := timeDomain_bounds S hgap p
  have hface := collar_native_flow_face S hgap B hr hrect hy ha har p hp
  have hJ : collarShiftInterval s a r⊆D p :=
    fun t ht=>(collar_native_flow_agrees S hgap B hr hrect hy ha har p hp t ht).1
  rw [hD.2.2] at hJ
  have he : (if s then pastTime S hgap p else futureTime S hgap p)=collarFaceTime s a := by
    cases s
    · change Ioo (a-r) a⊆Ioo (pastTime S hgap p) (futureTime S hgap p) at hJ
      have h := (Ioo_subset_Ioo_iff (by linarith : a-r<a)).mp hJ
      change futureTime S hgap p=a
      apply le_antisymm _ h.2
      by_contra! hh
      apply hface.2
      rw [hD.2.2]
      change a∈Ioo (pastTime S hgap p) (futureTime S hgap p)
      exact ⟨h.1.trans_lt (by linarith),hh⟩
    · change Ioo (-a) (r-a)⊆Ioo (pastTime S hgap p) (futureTime S hgap p) at hJ
      have h := (Ioo_subset_Ioo_iff (by linarith : -a<r-a)).mp hJ
      change pastTime S hgap p=-a
      apply le_antisymm h.1 _
      by_contra! hh
      apply hface.2
      rw [hD.2.2]
      change -a∈Ioo (pastTime S hgap p) (futureTime S hgap p)
      exact ⟨hh,(by linarith : -a<r-a).trans_le h.2⟩
  refine ⟨he,hface.1.mono_left ?_⟩
  apply nhdsWithin_le_of_mem
  rw [hD.2.2]
  cases s
  · change futureTime S hgap p=a at he
    rw [he]
    change Ioo (a-r) a∈𝓝[Ioo (pastTime S hgap p) a] a
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Ioi_mem_nhds (by linarith : a-r<a))] with t ht ht'
    exact ⟨ht',ht.2⟩
  · change pastTime S hgap p=-a at he
    rw [he]
    change Ioo (-a) (r-a)∈𝓝[Ioo (-a) (futureTime S hgap p)] (-a)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (by linarith : -a<r-a))] with t ht ht'
    exact ⟨ht.1,ht'⟩

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity.StaticEigenlineCover
