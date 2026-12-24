module

public import TruthMines.Core.Geometry.Lorentzian.CauchySplitting.TimelikeOrbits

/-! # Continuous projection onto a native achronal Cauchy section

Every orbit has its unique genuine Cauchy intersection. The parameter
of intersection is continuous: two parameters on either side of it
lie chronologically before and after the section event; these strict
relations persist for nearby starting events. Achronality then
prevents their intersections from passing either bracket. This gives
actual homeomorphisms between arbitrary native achronal Cauchy sets.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.CauchySplitting
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I₀" => 𝓘(ℝ,E)
variable {G : LorentzianMetric 𝓘(ℝ,E) M} {T : TimeOrientation G}

/-- Achronality for the established native chronological relation. -/
def Achronal (T : TimeOrientation G) (A : Set M) : Prop :=
  ∀ p ∈ A, ∀ q ∈ A, ¬ T.Chronological p q

/-- Every open real interval-neighborhood of one endpoint of a
nondegenerate interval intersects its interior. -/
theorem open_meets_between {J : Set ℝ} (oJ : IsOpen J) {a b : ℝ} (ab : a < b)
    (end_mem : a ∈ J ∨ b ∈ J) : ∃ r ∈ J, r ∈ Ioo a b := by
  rcases end_mem with ha | hb
  · have cl : a ∈ closure (Ioo a b) := by rw [closure_Ioo ab.ne]; exact ⟨le_rfl,ab.le⟩
    exact mem_closure_iff_nhds.1 cl J (oJ.mem_nhds ha)
  · have cl : b ∈ closure (Ioo a b) := by rw [closure_Ioo ab.ne]; exact ⟨ab.le,le_rfl⟩
    exact mem_closure_iff_nhds.1 cl J (oJ.mem_nhds hb)

namespace TimelikeMaximalFlow

variable (F : TimelikeMaximalFlow T) (strong : T.StronglyCausal)
variable {A : Set M} (hA : T.IsCauchyOn A univ)

/-- The unique parameter at which the actual orbit meets the given
native Cauchy set. -/
def sectionParameter (p : M) : ℝ :=
  Classical.choose (F.cauchy_hit_existsUnique strong hA p).exists

theorem sectionParameter_spec (p : M) :
    F.sectionParameter strong hA p ∈ F.orbitDomain p ∧
      F.native.flow (F.sectionParameter strong hA p) p ∈ A :=
  Classical.choose_spec (F.cauchy_hit_existsUnique strong hA p).exists

theorem sectionParameter_unique {p : M} {t : ℝ}
    (ht : t ∈ F.orbitDomain p) (ha : F.native.flow t p ∈ A) :
    t = F.sectionParameter strong hA p :=
  (F.cauchy_hit_existsUnique strong hA p).unique ⟨ht,ha⟩ (F.sectionParameter_spec strong hA p)

/-- The actual Cauchy intersection point of an event's orbit. -/
def sectionPoint (p : M) : M := F.native.flow (F.sectionParameter strong hA p) p

theorem sectionPoint_mem (p : M) : F.sectionPoint strong hA p ∈ A :=
  (F.sectionParameter_spec strong hA p).2

/-- Starting on the section fixes its projected point. -/
theorem sectionPoint_fixed {p : M} (hp : p ∈ A) : F.sectionPoint strong hA p = p := by
  have h0 : F.native.flow 0 p ∈ A := by rwa [F.native.initial]
  have eq := F.sectionParameter_unique strong hA (F.orbitDomain_zero p) h0
  rw [sectionPoint,←eq,F.native.initial]

/-- The Cauchy intersection is independent of the starting event on
the same actual maximal orbit. -/
theorem sectionPoint_shift {p : M} {s : ℝ} (hs : s ∈ F.orbitDomain p) :
    F.sectionPoint strong hA (F.native.flow s p) = F.sectionPoint strong hA p := by
  let q := F.native.flow s p
  let t := F.sectionParameter strong hA q
  have ht := F.sectionParameter_spec strong hA q
  have dom := (F.native.add_domain hs).1 ht.1
  have value := F.native.add_value hs ht.1
  have hmem : F.native.flow (s+t) p ∈ A := by rw [value]; exact ht.2
  have teq := F.sectionParameter_unique strong hA dom hmem
  change F.native.flow t q = F.native.flow (F.sectionParameter strong hA p) p
  rw [←teq,value]

/-- Intersection parameters on an achronal native Cauchy section
depend continuously on the starting event. -/
theorem sectionParameter_continuous (ach : Achronal T A) :
    Continuous (F.sectionParameter strong hA) := by
  apply continuous_iff_continuousAt.2
  intro p
  let r := F.sectionParameter strong hA p
  let x := F.native.flow r p
  have hr := F.sectionParameter_spec strong hA p
  have xA : x ∈ A := hr.2
  apply tendsto_order.2
  constructor
  · intro b hb
    obtain ⟨s,hs,hsr⟩ := open_meets_between (F.orbitDomain_open p) hb (Or.inr hr.1)
    have ch : T.Chronological (F.native.flow s p) x := F.orbit_chronological hs hr.1 hsr.2
    have cont := (F.native.smooth_slice s).continuousOn.continuousAt ((F.native.open_slice s).mem_nhds hs)
    have nearby : ∀ᶠ q in 𝓝 p, T.Chronological (F.native.flow s q) x :=
      cont.tendsto.eventually ch.eventually_left
    filter_upwards [nearby,(F.native.open_slice s).mem_nhds hs] with q hq qdom
    refine hsr.1.trans ?_
    by_contra h
    have spec := F.sectionParameter_spec strong hA q
    have ca := F.orbit_causal spec.1 qdom (le_of_not_gt h)
    exact ach _ spec.2 x xA (ca.trans_chronological hq)
  · intro b hb
    obtain ⟨s,hs,hrs⟩ := open_meets_between (F.orbitDomain_open p) hb (Or.inl hr.1)
    have ch : T.Chronological x (F.native.flow s p) := F.orbit_chronological hr.1 hs hrs.1
    have cont := (F.native.smooth_slice s).continuousOn.continuousAt ((F.native.open_slice s).mem_nhds hs)
    have nearby : ∀ᶠ q in 𝓝 p, T.Chronological x (F.native.flow s q) :=
      cont.tendsto.eventually ch.eventually_right
    filter_upwards [nearby,(F.native.open_slice s).mem_nhds hs] with q hq qdom
    refine lt_trans ?_ hrs.2
    by_contra h
    have spec := F.sectionParameter_spec strong hA q
    have ca := F.orbit_causal qdom spec.1 (le_of_not_gt h)
    exact ach x xA _ spec.2 (hq.trans_causal ca)

/-- Projection along genuine timelike orbits onto an achronal Cauchy
section is continuous. -/
theorem sectionPoint_continuous (ach : Achronal T A) :
    Continuous (F.sectionPoint strong hA) :=
  continuousOn_univ.mp (F.native.smooth.continuousOn.comp
    ((F.sectionParameter_continuous strong hA ach).prodMk continuous_id).continuousOn
    (fun p _ => (F.sectionParameter_spec strong hA p).1))

/-- The actual embedded subspace topologies of any two native achronal
Cauchy sets are homeomorphic by unique intersection along the same
timelike maximal flow. -/
def sectionHomeomorph {B : Set M} (hB : T.IsCauchyOn B univ)
    (achA : Achronal T A) (achB : Achronal T B) : A ≃ₜ B where
  toFun x := ⟨F.sectionPoint strong hB x.1,F.sectionPoint_mem strong hB x.1⟩
  invFun y := ⟨F.sectionPoint strong hA y.1,F.sectionPoint_mem strong hA y.1⟩
  left_inv := by
    intro x
    apply Subtype.ext
    change F.sectionPoint strong hA (F.native.flow (F.sectionParameter strong hB x.1) x.1) = x.1
    rw [F.sectionPoint_shift strong hA (F.sectionParameter_spec strong hB x.1).1,
      F.sectionPoint_fixed strong hA x.2]
  right_inv := by
    intro y
    apply Subtype.ext
    change F.sectionPoint strong hB (F.native.flow (F.sectionParameter strong hA y.1) y.1) = y.1
    rw [F.sectionPoint_shift strong hB (F.sectionParameter_spec strong hA y.1).1,
      F.sectionPoint_fixed strong hB y.2]
  continuous_toFun := ((F.sectionPoint_continuous strong hB achB).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((F.sectionPoint_continuous strong hA achA).comp continuous_subtype_val).subtype_mk _

end TimelikeMaximalFlow
end TruthMines.Core.Geometry.Lorentzian.CauchySplitting
