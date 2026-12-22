module

public import TruthMines.Core.MeasureTheory.GaugeTheory.TimeZeroAlgebra
public import TruthMines.Core.MeasureTheory.GaugeTheory.LocalWilson.Separation

/-!
# Moving time-zero spatial links to the next slice

A temporal gauge on the bottom layer writes each gauge-invariant window
observable in terms of transported spatial links and the strict future.
The local change of variables below can replace one such link without
changing any of the others. No gauge choice on the rest of the lattice is used.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.LocalWilson

open _root_.MeasureTheory
open scoped Matrix

variable {N : ℕ}

/-- Spatial edges based on the initial slice. -/
abbrev Edge := ↥TimeZero.spatialLinks

namespace Edge

variable (e : Edge)

def tip : SiteZ4 := shiftSiteZ4 e.val.1 e.val.2

def upper : LinkZ4 := (shiftSiteZ4 e.val.1 0, e.val.2)

@[simp] theorem base_time : e.val.1 0 = 0 := e.property.2
@[simp] theorem tip_time : e.tip 0 = 0 := by
  simp [tip, shiftSiteZ4, Function.update_of_ne (Ne.symm e.property.1)]

@[simp] theorem upper_time : e.upper.1 0 = 1 := by simp [upper, shiftSiteZ4]
@[simp] theorem upper_dir : e.upper.2 = e.val.2 := rfl

/-- The lower spatial link expressed in the frames at the upper endpoints. -/
def carried {G : Type*} [Group G] (ω : LinkField G) : G :=
  (ω (e.val.1, 0))⁻¹ * ω e.val * ω (e.tip, 0)

variable {G : Type*} [Group G]

/-- Replace a single transported edge by `z` in the upper frames. -/
def put (ω : LinkField G) (z : G) : LinkField G :=
  Function.update ω e.val (ω (e.val.1, 0) * z * (ω (e.tip, 0))⁻¹)

theorem carried_put (ω : LinkField G) (z : G) : e.carried (e.put ω z) = z := by
  have h₁ : (e.val.1, (0 : Fin 4)) ≠ e.val := fun h => e.property.1 (congrArg Prod.snd h.symm)
  have h₂ : (e.tip, (0 : Fin 4)) ≠ e.val := fun h => e.property.1 (congrArg Prod.snd h.symm)
  simp [carried, put, Function.update_of_ne h₁, Function.update_of_ne h₂, mul_assoc]

theorem put_carried (ω : LinkField G) : e.put ω (e.carried ω) = ω := by
  simp [put, carried, mul_assoc]

theorem carried_other_put {d : Edge} (hne : d ≠ e) (ω : LinkField G) (z : G) :
    d.carried (e.put ω z) = d.carried ω := by
  have h₁ : (d.val.1, (0 : Fin 4)) ≠ e.val := fun h => e.property.1 (congrArg Prod.snd h.symm)
  have h₂ : (d.tip, (0 : Fin 4)) ≠ e.val := fun h => e.property.1 (congrArg Prod.snd h.symm)
  have h₃ : d.val ≠ e.val := fun h => hne (Subtype.ext h)
  simp [carried, put, Function.update_of_ne h₁, Function.update_of_ne h₂, Function.update_of_ne h₃]

theorem carried_update (d : Edge) (ω : LinkField G) (v : G) :
    d.carried (Function.update ω e.upper v) = d.carried ω := by
  have h : ∀ a : LinkZ4, a.1 0 = 0 → a ≠ e.upper := by
    rintro a ha rfl
    simp at ha
  simp only [carried, Function.update_of_ne (h (d.val.1, 0) d.base_time),
    Function.update_of_ne (h d.val d.base_time), Function.update_of_ne (h (d.tip, 0) d.tip_time)]

theorem put_later (ω : LinkField G) (z : G) {a : LinkZ4} (ha : 1 ≤ a.1 0) :
    e.put ω z a = ω a := by
  have hn : a ≠ e.val := by
    rintro rfl
    simp at ha
  exact Function.update_of_ne hn _ _

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem continuous_carried : Continuous (e.carried (G := G)) :=
  ((continuous_apply (e.val.1, (0 : Fin 4))).inv.mul (continuous_apply e.val)).mul
    (continuous_apply (e.tip, 0))

theorem continuous_put {X : Type*} [TopologicalSpace X] {ω : X → LinkField G}
    {z : X → G} (hω : Continuous ω) (hz : Continuous z) :
    Continuous fun x => e.put (ω x) (z x) := by
  refine continuous_pi fun a => ?_
  by_cases ha : a = e.val
  · subst a
    simp only [put, Function.update_self]
    exact (((continuous_apply _).comp hω).mul hz).mul ((continuous_apply _).comp hω).inv
  · simp only [put, Function.update_of_ne ha]
    exact (continuous_apply a).comp hω

end Edge

/-- Dependence on finitely many transported initial links, with arbitrary
spatial dependence at all later times up to `b`. -/
def Reads {G : Type*} [Group G] (S : Finset Edge) (b : ℕ) (F : LinkField G → ℂ) : Prop :=
  ∀ u v, (∀ e ∈ S, e.carried u = e.carried v) →
    (∀ a : LinkZ4, 1 ≤ a.1 0 → a.1 0 ≤ b → u a = v a) → F u = F v

variable {G : Type*} [Group G]

theorem Reads.window {S : Finset Edge} {b : ℕ} {F : LinkField G → ℂ} (h : Reads S b F) :
    DependsOnWindow 0 b F := by
  intro u v huv
  apply h u v
  · intro e _
    simp only [Edge.carried, huv (e.val.1, 0) (by simp) (by simp),
      huv e.val (by simp) (by simp), huv (e.tip, 0) (by simp) (by simp)]
  · exact fun a ha => huv a (by omega)

/-- Compactness makes an arbitrary continuous observable insensitive, to any
specified accuracy, to the links outside one fixed finite set. -/
theorem finite_control {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (F : C(LinkField X, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset LinkZ4, ∀ u v : LinkField X, (∀ a ∈ T, u a = v a) → ‖F u - F v‖ < ε := by
  let K := {p : LinkField X × LinkField X | ε ≤ ‖F p.1 - F p.2‖}
  have hc : IsCompact K := (isClosed_le continuous_const
    ((F.continuous.comp continuous_fst).sub (F.continuous.comp continuous_snd)).norm).isCompact
  let U := fun a : LinkZ4 => {p : LinkField X × LinkField X | p.1 a ≠ p.2 a}
  have ho (a : LinkZ4) : IsOpen (U a) :=
    isOpen_ne_fun ((continuous_apply a).comp continuous_fst) ((continuous_apply a).comp continuous_snd)
  have hu : K ⊆ ⋃ a, U a := by
    rintro ⟨u,v⟩ h
    change ε ≤ ‖F u - F v‖ at h
    by_contra hn
    have he : u = v := funext fun a => by
      by_contra hne
      exact hn (Set.mem_iUnion.mpr ⟨a, hne⟩)
    simp [he, hε.not_ge] at h
  obtain ⟨T, hT⟩ := hc.elim_finite_subcover U ho hu
  refine ⟨T, fun u v huv => lt_of_not_ge fun h => ?_⟩
  obtain ⟨a, ha, hn⟩ := Set.mem_iUnion₂.mp (hT (show (u,v) ∈ K from h))
  exact hn (huv a ha)

/-- Time-zero gauge selected from the temporal links of the first layer. -/
private def fixBottom (ω : LinkField G) (x : SiteZ4) : G :=
  if x 0 = 0 then (ω (x, 0))⁻¹ else 1

open scoped Classical in
private def restrictBottom (S : Finset Edge) (ω : LinkField G) : LinkField G :=
  fun a => if h : a ∈ TimeZero.spatialLinks then
      if (⟨a,h⟩ : Edge) ∈ S then Edge.carried ⟨a,h⟩ ω else 1
    else if a.1 0 = 0 then 1 else ω a

private theorem restrictBottom_eq (S : Finset Edge) (ω : LinkField G)
    (a : LinkZ4) (ha : 0 ≤ a.1 0) (hs : ∀ h, (⟨a,h⟩ : Edge) ∈ S) :
    restrictBottom S ω a = gaugeTransformZ4 (fixBottom ω) ω a := by
  by_cases hi : a.2 = 0
  · by_cases ht : a.1 0 = 0
    · simp [restrictBottom, TimeZero.spatialLinks, gaugeTransformZ4, fixBottom, shiftSiteZ4, hi, ht]
      rw [show (a.1, (0 : Fin 4)) = a from Prod.ext rfl hi.symm, inv_mul_cancel]
    · have hp : a.1 0 + 1 ≠ 0 := by omega
      simp [restrictBottom, TimeZero.spatialLinks, gaugeTransformZ4, fixBottom, shiftSiteZ4, hi, ht, hp]
  · by_cases ht : a.1 0 = 0
    · have h : a ∈ TimeZero.spatialLinks := ⟨hi, ht⟩
      rw [restrictBottom, dite_eq_left h, ite_eq_left (hs h)]
      simp [gaugeTransformZ4, fixBottom, Edge.carried, Edge.tip, shiftSiteZ4,
        Function.update_of_ne (Ne.symm hi), ht]
    · simp [restrictBottom, TimeZero.spatialLinks, gaugeTransformZ4, fixBottom, shiftSiteZ4,
        Function.update_of_ne (Ne.symm hi), ht]

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]

/-- In a bounded window the initial slice can be truncated without any
spatial truncation of the later layers. The approximant need not be invariant. -/
theorem exists_reads_approx (F : C(LinkField G, ℂ)) (hg : GaugeInvariant F)
    {b : ℕ} (hb : DependsOnWindow 0 b F) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset Edge) (B : C(LinkField G, ℂ)), Reads S b B ∧ ‖F - B‖ < ε := by
  classical
  obtain ⟨T, hT⟩ := finite_control F hε
  let S : Finset Edge := T.subtype (fun a => a ∈ TimeZero.spatialLinks)
  have hc : Continuous (restrictBottom (G := G) S) := by
    refine continuous_pi fun a => ?_
    by_cases h : a ∈ TimeZero.spatialLinks
    · simp only [restrictBottom, dite_eq_left h]
      split
      · exact Edge.continuous_carried (G := G) ⟨a,h⟩
      · exact continuous_const
    · simp only [restrictBottom, dite_eq_right h]
      split
      · exact continuous_const
      · exact continuous_apply _
  refine ⟨S, F.comp ⟨restrictBottom S, hc⟩, ?_, (ContinuousMap.norm_lt_iff _ hε).mpr ?_⟩
  · intro u v h0 h1
    change F (restrictBottom S u) = F (restrictBottom S v)
    apply hb
    intro a ha ha'
    by_cases h : a ∈ TimeZero.spatialLinks
    · simp only [restrictBottom, dite_eq_left h]
      split
      · exact h0 _ (by assumption)
      · rfl
    · simp only [restrictBottom, dite_eq_right h]
      split
      · rfl
      · exact h1 a (by omega) ha'
  · intro ω
    change ‖F ω - F (restrictBottom S ω)‖ < ε
    let u := gaugeTransformZ4 (fixBottom ω) ω
    let v : LinkField G := fun a => if 0 ≤ a.1 0 then restrictBottom S ω a else u a
    have he : F (restrictBottom S ω) = F v := hb _ _ fun a ha _ => (ite_eq_left ha).symm
    rw [he, ← hg (fixBottom ω) ω]
    apply hT u v
    intro a ha
    dsimp only [v]
    split
    · exact (restrictBottom_eq S ω a (by assumption) (fun h => by simpa [S] using ha)).symm
    · rfl

end TruthMines.Core.MeasureTheory.GaugeTheory.LocalWilson
