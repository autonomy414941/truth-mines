module
public import TruthMines.Results.MyersPerryRigidity.PeriodicGerm
import Mathlib.Order.Zorn
import Mathlib.Tactic.Linarith

/-! Compatible full bands suffice for global extension. No prior preservation of r, Killing transport or uniqueness of smooth continuation is used. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

open Filter Topology
namespace Sweep

variable {m : Sym2Field5} {Z : VecField5} {S : Set Vec5} {l R : ℝ}

theorem open_band (l R : ℝ) : IsOpen (band l R) :=
  (isOpen_lt continuous_const Optics.cont_radius).inter
    (isOpen_lt Optics.cont_radius continuous_const)

theorem translated {x : Vec5} (hx : x ∈ band l R) (t : ℝ) :
    translate t x ∈ band l R := by
  simp only [band,mem_ofPred_eq,Optics.radius_translate]
  exact hx

theorem patching (hc : ∀ x ∈ S, ∃ (l R : ℝ) (Y : VecField5), x ∈ band l R ∧
    StationaryKilling m (band l R) Y ∧ EqOn Z Y (band l R)) : StationaryKilling m S Z := by
  constructor
  · intro x hx
    obtain ⟨l,R,Y,hy,hk,he⟩ := hc x hx
    have hr := (open_band l R).mem_nhds hy
    exact ((hk.smooth.contDiffAt hr).congr_of_eventuallyEq
      (he.eventuallyEq_of_mem hr)).contDiffWithinAt
  · intro x hx t
    obtain ⟨l,R,Y,hy,hk,he⟩ := hc x hx
    rw [he (translated hy t),hk.stationary x hy,he hy]
  · intro x hx i j
    obtain ⟨l,R,Y,hy,hk,he⟩ := hc x hx
    have hd (k a : I) : pderiv5 k (fun z => Z z a) x = pderiv5 k (fun z => Y z a) x :=
      Multiplier.pd_congr (open_band l R) hy (fun _ hz => by rw [he hz]) k
    simpa only [lieDerivMetric5,he hy,hd] using hk.killing x hy i j

abbrev Chart := ℝ × VecField5

def coherent (m : Sym2Field5) (C : Set Chart) : Prop :=
  (∀ p ∈ C, StationaryKilling m (band 1 p.1) p.2) ∧
  ∀ p ∈ C, ∀ q ∈ C, ∀ y ∈ band 1 p.1, y ∈ band 1 q.1 → p.2 y = q.2 y

theorem maximal_family (P : PeriodicGerm m) :
    ∃ C : Set Chart, (1+P.width,P.field) ∈ C ∧ Maximal (coherent m) C := by
  let p : Chart := (1+P.width,P.field)
  have hp : coherent m {p} := by
    constructor
    · rintro q (rfl : q = p)
      exact P.on_band
    · intro a ha b hb y _ _
      rw [mem_singleton_iff.mp ha,mem_singleton_iff.mp hb]
  have hc (D : Set (Set Chart)) (hd : D ⊆ {C | coherent m C})
      (ht : IsChain (· ⊆ ·) D) : coherent m (⋃₀ D) := by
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
  obtain ⟨C,hi,hmax⟩ := zorn_subset_nonempty {C | coherent m C}
    (fun D hd ht _ => ⟨⋃₀ D,hc D hd ht,fun _ h => subset_sUnion_of_mem h⟩) {p} hp
  exact ⟨C,hi (mem_singleton p),hmax⟩

theorem glue {C : Set Chart} (hc : coherent m C) :
    ∃ Z : VecField5, ∀ p ∈ C, EqOn Z p.2 (band 1 p.1) := by
  classical
  let occurs (x : Vec5) := ∃ p ∈ C, x ∈ band 1 p.1
  let Z : VecField5 := fun x => if h : occurs x then h.choose.2 x else 0
  refine ⟨Z,fun p hp x hx => ?_⟩
  have he : occurs x := ⟨p,hp,hx⟩
  rw [show Z x = he.choose.2 x by unfold Z; rw [dite_eq_left he]]
  exact hc.2 _ he.choose_spec.1 p hp x he.choose_spec.2 hx

theorem join {l₀ S : ℝ} {Y : VecField5} (hr : l < R)
    (hZ : StationaryKilling m (band l₀ R) Z) (hY : StationaryKilling m (band l S) Y)
    (he : EqOn Y Z (band l R)) :
    ∃ W, StationaryKilling m (band l₀ S) W ∧ EqOn W Z (band l₀ R) := by
  let W := fun x => if radius x < R then Z x else Y x
  have hw : EqOn W Z (band l₀ R) := fun _ hx => ite_eq_left hx.2
  have hy : EqOn W Y (band l S) := by
    intro x hx
    unfold W
    split
    · exact (he (show x ∈ band l R from ⟨hx.1,by assumption⟩)).symm
    · rfl
  refine ⟨W,patching (fun x hx => ?_),hw⟩
  rcases lt_or_ge (radius x) R with h|h
  · exact ⟨l₀,R,Z,⟨hx.1,h⟩,hZ,hw⟩
  · exact ⟨l,S,Y,⟨hr.trans_le h,hx.2⟩,hY,hy⟩

theorem add_chart {C : Set Chart} (hc : coherent m C)
    (hz : StationaryKilling m (band 1 R) Z)
    (he : ∀ p ∈ C, EqOn Z p.2 (band 1 p.1)) :
    coherent m (insert (R,Z) C) := by
  constructor
  · intro q hq
    rcases hq with rfl | hq
    · exact hz
    · exact hc.1 _ hq
  · intro p hp q hq y hy hy'
    rcases hp with rfl | hp <;> rcases hq with rfl | hq
    · rfl
    · exact he _ hq hy'
    · exact (he _ hp hy).symm
    · exact hc.2 p hp q hq y hy hy'

/-- A full-shell continuation operator at every finite radius. -/
def canExtend (m : Sym2Field5) :=
  ∀ R : ℝ, 1 < R → ∀ Z, StationaryKilling m (band 1 R) Z →
    ∃ S : ℝ, R < S ∧ ∃ W, StationaryKilling m (band 1 S) W ∧ EqOn W Z (band 1 R)

theorem from_shell {g : MetricField} {U : Set E} (h : StationaryVacuum g U)
    (hs : ShellGoal) (hr : ∀ y, 1 < radius y → strictLevel (g ∘ coords) y) :
    canExtend (g ∘ coords) := by
  intro R hR Z hZ
  obtain ⟨l,hl,hl'⟩ := exists_between hR
  have hi : band l R ⊆ band 1 R := fun _ hx => ⟨hl.trans hx.1,hx.2⟩
  obtain ⟨S,hS,Y,hy,ht,hk,he⟩ := hs g U h l R hl hl'
    (fun y h => hr y (by rwa [h])) Z (hZ.smooth.mono hi)
    (fun _ hx => hZ.stationary _ (hi hx)) (fun _ hx => hZ.killing _ (hi hx))
  exact ⟨S,hS,join hl' hZ ⟨hy,ht,hk⟩ he⟩

end Sweep

end TruthMines.Results.MyersPerryRigidity
