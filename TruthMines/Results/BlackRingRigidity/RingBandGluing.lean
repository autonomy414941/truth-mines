/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.MyersPerryRigidity.BandGluing
public import TruthMines.Results.BlackRingRigidity.ToroidalBandTransport
import Mathlib.Order.Zorn

/-! Coherent Killing continuation over a bounded level interval.  This is
the same full-band maximal-family method as the spherical proof, but a
finite limiting level replaces the unbounded spherical radius.  The
limiting level itself is not assumed covered. -/

@[expose] public noncomputable section
open Set Filter Topology
open scoped ContDiff
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace TruthMines.Results.BlackRingRigidity.ToroidalSweep
open TruthMines.Results.MyersPerryRigidity (StationaryKilling stationaryOn translate coords)

def level (ν : ℝ) (y : Vec5) := rho ν (coords y)

def band (ν l r : ℝ) : Set Vec5 := {x | l<level ν x ∧ level ν x<r}

theorem level_continuous {ν : ℝ} (hν : 0<ν) : Continuous (level ν) :=
  (continuous_rho hν).comp coords.continuous

theorem level_translate (ν t : ℝ) (y : Vec5) : level ν (translate t y)=level ν y := by
  unfold level
  rw [TruthMines.Results.MyersPerryRigidity.coords_translate]
  exact rho_shift ν t (coords y)

theorem band_open {ν : ℝ} (hν : 0<ν) (l r : ℝ) : IsOpen (band ν l r) :=
  (isOpen_lt continuous_const (level_continuous hν)).inter
    (isOpen_lt (level_continuous hν) continuous_const)

theorem band_translate {ν l r : ℝ} {x : Vec5} (hx : x∈band ν l r) (t : ℝ) :
    translate t x∈band ν l r := by
  simpa [band,level_translate] using hx

theorem patching {ν : ℝ} {m : Sym2Field5} {S : Set Vec5} {Z : VecField5}
    (hν : 0<ν) (hc : ∀ x∈S, ∃ l r : ℝ, ∃ Y : VecField5, x∈band ν l r ∧
      StationaryKilling m (band ν l r) Y ∧ EqOn Z Y (band ν l r)) :
    StationaryKilling m S Z := by
  constructor
  · intro x hx
    obtain ⟨l,r,Y,hy,hk,he⟩ := hc x hx
    have hn := (band_open hν l r).mem_nhds hy
    exact ((hk.smooth.contDiffAt hn).congr_of_eventuallyEq
      (he.eventuallyEq_of_mem hn)).contDiffWithinAt
  · intro x hx t
    obtain ⟨l,r,Y,hy,hk,he⟩ := hc x hx
    rw [he (band_translate hy t),hk.stationary x hy,he hy]
  · intro x hx i j
    obtain ⟨l,r,Y,hy,hk,he⟩ := hc x hx
    have hd (k a : Fin 5) : pderiv5 k (fun z=>Z z a) x=pderiv5 k (fun z=>Y z a) x :=
      TruthMines.Results.MyersPerryRigidity.Multiplier.pd_congr (band_open hν l r) hy (fun _ hz=>by rw [he hz]) k
    simpa only [lieDerivMetric5,he hy,hd] using hk.killing x hy i j

abbrev Chart := ℝ × VecField5

/-- All actual levels in a compatible family lie below the finite outer
limiting level. -/
def coherent (ν : ℝ) (m : Sym2Field5) (C : Set Chart) : Prop :=
  (∀ p∈C, 1<p.1 ∧ p.1<ν⁻¹ ∧ StationaryKilling m (band ν 1 p.1) p.2) ∧
  ∀ p∈C, ∀ q∈C, ∀ y∈band ν 1 p.1, y∈band ν 1 q.1→p.2 y=q.2 y

theorem maximal_family {ν b : ℝ} {m : Sym2Field5} {Y : VecField5}
    (hb : 1<b) (hlim : b<ν⁻¹) (hY : StationaryKilling m (band ν 1 b) Y) :
    ∃ C : Set Chart, (b,Y)∈C ∧ Maximal (coherent ν m) C := by
  let p : Chart := (b,Y)
  have hp : coherent ν m {p} := by
    constructor
    · rintro q (rfl : q=p)
      exact ⟨hb,hlim,hY⟩
    · intro a ha c hc z _ _
      rw [mem_singleton_iff.mp ha,mem_singleton_iff.mp hc]
  have hc (D : Set (Set Chart)) (hd : D⊆{C | coherent ν m C})
      (ht : IsChain (· ⊆ ·) D) : coherent ν m (⋃₀ D) := by
    constructor
    · intro q hq
      obtain ⟨A,hA,ha⟩ := mem_sUnion.mp hq
      exact (hd hA).1 q ha
    intro q hq r hr
    obtain ⟨A,hA,ha⟩ := mem_sUnion.mp hq
    obtain ⟨B,hB,hb⟩ := mem_sUnion.mp hr
    rcases ht.total hA hB with h|h
    · exact (hd hB).2 q (h ha) r hb
    · exact (hd hA).2 q ha r (h hb)
  obtain ⟨C,hi,hmax⟩ := zorn_subset_nonempty {C | coherent ν m C}
    (fun D hd ht _=>⟨⋃₀ D,hc D hd ht,fun _ h=>subset_sUnion_of_mem h⟩) {p} hp
  exact ⟨C,hi (mem_singleton p),hmax⟩

theorem glue {ν : ℝ} {m : Sym2Field5} {C : Set Chart} (hc : coherent ν m C) :
    ∃ Z : VecField5, ∀ p∈C, EqOn Z p.2 (band ν 1 p.1) := by
  classical
  let occurs (x : Vec5) := ∃ p∈C, x∈band ν 1 p.1
  let Z : VecField5 := fun x=>if h : occurs x then h.choose.2 x else 0
  refine ⟨Z,fun p hp x hx=>?_⟩
  have he : occurs x := ⟨p,hp,hx⟩
  rw [show Z x=he.choose.2 x by unfold Z; rw [dite_eq_left he]]
  exact hc.2 _ he.choose_spec.1 p hp x he.choose_spec.2 hx

theorem join {ν l₀ l R S : ℝ} {m : Sym2Field5} {Z Y : VecField5}
    (hν : 0<ν) (hr : l<R) (hZ : StationaryKilling m (band ν l₀ R) Z)
    (hY : StationaryKilling m (band ν l S) Y) (he : EqOn Y Z (band ν l R)) :
    ∃ W, StationaryKilling m (band ν l₀ S) W ∧ EqOn W Z (band ν l₀ R) := by
  let W := fun x=>if level ν x<R then Z x else Y x
  have hw : EqOn W Z (band ν l₀ R) := fun _ hx=>ite_eq_left hx.2
  have hy : EqOn W Y (band ν l S) := by
    intro x hx
    unfold W
    split
    · exact (he (show x∈band ν l R from ⟨hx.1,by assumption⟩)).symm
    · rfl
  refine ⟨W,patching hν (fun x hx=>?_),hw⟩
  rcases lt_or_ge (level ν x) R with h|h
  · exact ⟨l₀,R,Z,⟨hx.1,h⟩,hZ,hw⟩
  · exact ⟨l,S,Y,⟨hr.trans_le h,hx.2⟩,hY,hy⟩

theorem add_chart {ν R : ℝ} {m : Sym2Field5} {C : Set Chart} {Z : VecField5}
    (hc : coherent ν m C) (hR : 1<R) (hlim : R<ν⁻¹)
    (hz : StationaryKilling m (band ν 1 R) Z)
    (he : ∀ p∈C, EqOn Z p.2 (band ν 1 p.1)) :
    coherent ν m (insert (R,Z) C) := by
  constructor
  · intro q hq
    rcases hq with rfl | hq
    · exact ⟨hR,hlim,hz⟩
    · exact hc.1 _ hq
  · intro p hp q hq y hy hy'
    rcases hp with rfl | hp <;> rcases hq with rfl | hq
    · rfl
    · exact he _ hq hy'
    · exact (he _ hp hy).symm
    · exact hc.2 p hp q hq y hy hy'

def canExtend (ν : ℝ) (m : Sym2Field5) :=
  ∀ R : ℝ, 1<R → R<ν⁻¹ → ∀ Z, StationaryKilling m (band ν 1 R) Z →
    ∃ S : ℝ, R<S ∧ S<ν⁻¹ ∧ ∃ W, StationaryKilling m (band ν 1 S) W ∧
      EqOn W Z (band ν 1 R)

/-- No uniform step size is required to sweep all finite toroidal
levels. The limiting axis is left for a separate removable-singularity
argument. -/
theorem global_field {ν b : ℝ} {m : Sym2Field5} {Y : VecField5}
    (hν : 0<ν) (hb : 1<b) (hlim : b<ν⁻¹) (hY : StationaryKilling m (band ν 1 b) Y)
    (he : canExtend ν m) :
    ∃ Z, StationaryKilling m (band ν 1 (ν⁻¹)) Z ∧ EqOn Z Y (band ν 1 b) := by
  obtain ⟨C,hi,hc,hmax⟩ := maximal_family hb hlim hY
  obtain ⟨Z,hZ⟩ := glue hc
  let D := Prod.fst '' C
  have h₀ : b∈D := ⟨_,hi,rfl⟩
  have hbdd : BddAbove D := ⟨ν⁻¹,by
    rintro R ⟨p,hp,rfl⟩
    exact (hc.1 p hp).2.1.le⟩
  have hne : D.Nonempty := ⟨_,h₀⟩
  have cover (S : Set Vec5) (hs : ∀ x∈S, 1<level ν x)
      (h : ∀ y∈S, ∃ R∈D, level ν y<R) : StationaryKilling m S Z := by
    refine patching hν (fun x hx=>?_)
    obtain ⟨_,⟨p,hp,rfl⟩,hr⟩ := h x hx
    exact ⟨1,p.1,p.2,⟨hs x hx,hr⟩,(hc.1 p hp).2.2,hZ p hp⟩
  have hsup : ν⁻¹≤sSup D := by
    by_contra! h
    have hr : 1<sSup D := hb.trans_le (le_csSup hbdd h₀)
    have hk := cover (band ν 1 (sSup D)) (fun _ hx=>hx.1)
      (fun _ hx=>exists_lt_of_lt_csSup hne hx.2)
    obtain ⟨R,hR,hRl,W,hw,ha⟩ := he _ hr h Z hk
    have hd (p) (hp : p∈C) : EqOn W p.2 (band ν 1 p.1) := by
      intro x hx
      have ht : p.1≤sSup D := le_csSup hbdd ⟨p,hp,rfl⟩
      exact (ha (show x∈band ν 1 (sSup D) from ⟨hx.1,hx.2.trans_le ht⟩)).trans (hZ p hp hx)
    have hmem : (R,W)∈C := hmax (add_chart hc (hr.trans hR) hRl hw hd) (subset_insert _ _)
      (mem_insert _ _)
    exact hR.not_ge (le_csSup hbdd ⟨(R,W),hmem,rfl⟩)
  exact ⟨Z,cover (band ν 1 (ν⁻¹)) (fun _ hx=>hx.1)
    (fun _ hx=>exists_lt_of_lt_csSup hne (hx.2.trans_le hsup)),hZ _ hi⟩

end TruthMines.Results.BlackRingRigidity.ToroidalSweep
