module

public import TruthMines.Core.Geometry.Lorentzian.CauchySplitting.CauchySections

/-! # Joint continuity of intersection with varying time levels

One continuous Cauchy time and the globally selected native timelike
maximal flow give a unique intersection with every level. For a fixed
parameter on either side of a crossing, its strict time inequality
persists under small changes of both initial event and target level.
The crossing parameter, and hence the projected event, is jointly
continuous. These facts give the genuine product homeomorphism.
-/

@[expose] public noncomputable section
open Set Filter Bundle
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.CauchySplitting
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open GeodesicExponential

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {G : LorentzianMetric 𝓘(ℝ,E) M} (T : TimeOrientation G)

/-- The actual native timelike maximal flow and one continuous strictly
causal time whose levels satisfy the original Cauchy condition. -/
structure CauchyTimeFlow where
  orbit : TimelikeMaximalFlow T
  strong : T.StronglyCausal
  time : M → ℝ
  continuous : Continuous time
  onto : Function.Surjective time
  strict : ∀ p q : M, p ≠ q → T.Causal p q → time p < time q
  levels : ∀ b : ℝ, T.IsCauchyOn {p | time p = b} univ
  levelCharts : ∀ b : ℝ, ∀ p ∈ {q | time q = b},
    Nonempty (LipschitzHypersurfaceChart (E := E) {q | time q = b} p)

variable {T}

namespace CauchyTimeFlow

variable (C : CauchyTimeFlow T)

/-- Intersection parameter on the level of the actual continuous time. -/
def timeParameter (b : ℝ) (p : M) : ℝ :=
  C.orbit.sectionParameter C.strong (C.levels b) p

/-- Actual event on the specified time level along the maximal orbit. -/
def timePoint (b : ℝ) (p : M) : M :=
  C.orbit.sectionPoint C.strong (C.levels b) p

theorem timeParameter_spec (b : ℝ) (p : M) :
    C.timeParameter b p ∈ C.orbit.orbitDomain p ∧
      C.time (C.orbit.native.flow (C.timeParameter b p) p) = b :=
  C.orbit.sectionParameter_spec C.strong (C.levels b) p

theorem timePoint_level (b : ℝ) (p : M) : C.time (C.timePoint b p) = b :=
  C.orbit.sectionPoint_mem C.strong (C.levels b) p

theorem timePoint_fixed (p : M) : C.timePoint (C.time p) p = p :=
  C.orbit.sectionPoint_fixed C.strong (C.levels (C.time p)) (show p ∈ {q | C.time q = C.time p} from rfl)

theorem timePoint_shift {p : M} {s : ℝ} (b : ℝ) (hs : s ∈ C.orbit.orbitDomain p) :
    C.timePoint b (C.orbit.native.flow s p) = C.timePoint b p :=
  C.orbit.sectionPoint_shift C.strong (C.levels b) hs

omit [T2Space M] in
/-- The continuous Cauchy time strictly increases along the actual
native timelike orbit. -/
theorem orbit_time_strict {p : M} {s t : ℝ}
    (hs : s ∈ C.orbit.orbitDomain p) (ht : t ∈ C.orbit.orbitDomain p) (st : s < t) :
    C.time (C.orbit.native.flow s p) < C.time (C.orbit.native.flow t p) := by
  have h := C.orbit.orbit_chronological hs ht st
  exact C.strict _ _ (stronglyCausal_chronological_ne C.strong h) h.causal

omit [T2Space M] in
theorem orbit_time_mono {p : M} {s t : ℝ}
    (hs : s ∈ C.orbit.orbitDomain p) (ht : t ∈ C.orbit.orbitDomain p) (st : s ≤ t) :
    C.time (C.orbit.native.flow s p) ≤ C.time (C.orbit.native.flow t p) := by
  rcases st.eq_or_lt with h | h
  · subst t; exact le_rfl
  · exact (C.orbit_time_strict hs ht h).le

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
/-- A fixed native time slice is continuous on its actual open domain.
Compose with the actual Cauchy time to test inequalities for nearby
initial events and nearby target levels simultaneously. -/
theorem nearby_time_test {p : M} {s : ℝ} (hs : s ∈ C.orbit.orbitDomain p) (b : ℝ) :
    (∀ᶠ w : ℝ × M in 𝓝 (b,p), s ∈ C.orbit.orbitDomain w.2) ∧
    ContinuousAt (fun w : ℝ × M => C.time (C.orbit.native.flow s w.2)) (b,p) := by
  have cs : ContinuousAt (fun w : ℝ × M => w.2) (b,p) := continuous_snd.continuousAt
  have hp := (C.orbit.native.smooth_slice s).continuousOn.continuousAt
    ((C.orbit.native.open_slice s).mem_nhds hs)
  have hcont : ContinuousAt (fun w : ℝ × M => C.orbit.native.flow s w.2) (b,p) := hp.comp cs
  exact ⟨cs.tendsto.eventually ((C.orbit.native.open_slice s).mem_nhds hs),C.continuous.continuousAt.comp hcont⟩

/-- The unique intersection parameter is jointly continuous in the
real target level and the actual starting event. -/
theorem timeParameter_continuous : Continuous (fun z : ℝ × M => C.timeParameter z.1 z.2) := by
  apply continuous_iff_continuousAt.2
  rintro ⟨b,p⟩
  have hx : ContinuousAt (fun w : ℝ × M => w.1) (b,p) := continuous_fst.continuousAt
  let r := C.timeParameter b p
  have hr := C.timeParameter_spec b p
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨s,hs,hsr⟩ := open_meets_between (C.orbit.orbitDomain_open p) ha (Or.inr hr.1)
    have test : C.time (C.orbit.native.flow s p) < b := (C.orbit_time_strict hs hr.1 hsr.2).trans_eq hr.2
    have near := C.nearby_time_test hs b
    have ev := near.2.eventually_lt hx test
    filter_upwards [near.1,ev] with w hw wt
    refine hsr.1.trans ?_
    by_contra h
    have spec := C.timeParameter_spec w.1 w.2
    have notlt := C.orbit_time_mono spec.1 hw (le_of_not_gt h)
    rw [spec.2] at notlt
    exact (not_lt_of_ge notlt) wt
  · intro a ha
    obtain ⟨s,hs,hrs⟩ := open_meets_between (C.orbit.orbitDomain_open p) ha (Or.inl hr.1)
    have test : b < C.time (C.orbit.native.flow s p) := hr.2.symm.trans_lt (C.orbit_time_strict hr.1 hs hrs.1)
    have near := C.nearby_time_test hs b
    have ev := hx.eventually_lt near.2 test
    filter_upwards [near.1,ev] with w hw wt
    refine lt_trans ?_ hrs.2
    by_contra h
    have spec := C.timeParameter_spec w.1 w.2
    have notlt := C.orbit_time_mono hw spec.1 (le_of_not_gt h)
    rw [spec.2] at notlt
    exact (not_lt_of_ge notlt) wt

/-- Intersection with varying Cauchy time levels gives a jointly
continuous event-valued function. -/
theorem timePoint_continuous : Continuous (fun z : ℝ × M => C.timePoint z.1 z.2) :=
  continuousOn_univ.mp (C.orbit.native.smooth.continuousOn.comp
    (C.timeParameter_continuous.prodMk continuous_snd).continuousOn
    (fun w _ => (C.timeParameter_spec w.1 w.2).1))

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
/-- No level contains two distinct points joined by an actual causal
chain. -/
theorem level_acausal (b : ℝ) :
    ∀ p ∈ {x | C.time x = b}, ∀ q ∈ {x | C.time x = b}, T.Causal p q → p = q := by
  intro p hp q hq causal
  by_contra neq
  have lt := C.strict p q neq causal
  change C.time p = b at hp
  change C.time q = b at hq
  rw [hp,hq] at lt
  exact (lt_irrefl b) lt

omit [T2Space M] in
/-- Every level is acausal, hence achronal for the original chronology. -/
theorem level_achronal (b : ℝ) : Achronal T {p | C.time p = b} := by
  intro p hp q hq h
  exact stronglyCausal_chronological_ne C.strong h (C.level_acausal b p hp q hq h.causal)

/-- The actual product homeomorphism with an arbitrary native achronal
Cauchy section. Its real coordinate is precisely the continuous Cauchy
time, even if the section is not a level of that time. -/
def productHomeomorph {A : Set M} (hA : T.IsCauchyOn A univ) (ach : Achronal T A) :
    (ℝ × A) ≃ₜ M where
  toFun z := C.timePoint z.1 z.2.1
  invFun p := (C.time p,⟨C.orbit.sectionPoint C.strong hA p,C.orbit.sectionPoint_mem C.strong hA p⟩)
  left_inv := by
    intro z
    apply Prod.ext
    · exact C.timePoint_level z.1 z.2.1
    · apply Subtype.ext
      change C.orbit.sectionPoint C.strong hA
        (C.orbit.native.flow (C.timeParameter z.1 z.2.1) z.2.1) = z.2.1
      rw [C.orbit.sectionPoint_shift C.strong hA (C.timeParameter_spec z.1 z.2.1).1,
        C.orbit.sectionPoint_fixed C.strong hA z.2.2]
  right_inv := by
    intro p
    change C.timePoint (C.time p)
      (C.orbit.native.flow (C.orbit.sectionParameter C.strong hA p) p) = p
    rw [C.timePoint_shift (C.time p) (C.orbit.sectionParameter_spec C.strong hA p).1,C.timePoint_fixed]
  continuous_toFun := C.timePoint_continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  continuous_invFun := C.continuous.prodMk
    ((C.orbit.sectionPoint_continuous C.strong hA ach).subtype_mk _)

/-- The real coordinate of the product homeomorphism is exactly the
given global Cauchy time. -/
theorem time_productHomeomorph {A : Set M} (hA : T.IsCauchyOn A univ) (ach : Achronal T A)
    (z : ℝ × A) : C.time (C.productHomeomorph hA ach z) = z.1 :=
  C.timePoint_level z.1 z.2.1

end CauchyTimeFlow
end TruthMines.Core.Geometry.Lorentzian.CauchySplitting
