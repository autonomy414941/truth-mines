module
public import WCCResearch.TailNorm

/-!
# The lifting hypothesis in explicit critical jet inequalities

The analytic premise uses a single finite jet order, one positive
tolerance and freedom to move the matching radius.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

open Set Bundle Filter Topology
open scoped Topology Manifold ContDiff BoundedContinuousFunction
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.WeakCosmicCensorship

namespace Weighted

open TopologicalSpace

theorem embedded_nhds {M : Type*} [TopologicalSpace M] {E : ℕ → Type*}
    [∀ n, MetricSpace (E n)] {f : M → ∀ n, E n} (hf : IsEmbedding f)
    {a : M} {V : Set M} (hv : V ∈ 𝓝 a) :
    ∃ m : ℕ, ∃ ε : ℝ, 0 < ε ∧
      ∀ b, (∀ i ≤ m, dist (f b i) (f a i) < ε) → b ∈ V := by
  rw [hf.toIsInducing.nhds_eq_comap,mem_comap] at hv
  obtain ⟨W,hw,hs⟩ := hv
  rw [nhds_pi,Filter.mem_pi'] at hw
  obtain ⟨I,t,ht,hi⟩ := hw
  choose δ hp hd using fun i => Metric.mem_nhds_iff.mp (ht i)
  let m := I.sup id
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image (Finset.range (m+1)) δ
    ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩
  refine ⟨m,δ j,hp j,?_⟩
  intro b hb
  apply hs
  apply hi
  intro i h
  have hle : i ≤ m := Finset.le_sup (f := id) (show i ∈ I from h)
  exact hd i ((hb i hle).trans_le (hj i (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))))

variable {U : Set Data}

theorem jetBall_basis {a : U} {V : Set U} (hv : V ∈ 𝓝 a) :
    ∃ m : ℕ, ∃ ε : ℝ, 0 < ε ∧
      ∀ b : U, b.val ∈ jetBall a.val m ε → b ∈ V := by
  obtain ⟨m,ε,he,h⟩ := embedded_nhds (E := Block)
    (f := fun a : U => jet a.val) (embedding_jet.comp IsEmbedding.subtypeVal) hv
  exact ⟨m,ε,he,fun b hb => h b ((mem_jetBall _ _ _ he).mp hb)⟩

theorem tailClose_basis {a : U} {V : Set (TailRange U)}
    (hv : V ∈ 𝓝 (classMap U a)) :
    ∃ m : ℕ, ∃ ε : ℝ, 0 < ε ∧
      ∀ b : U, TailClose b.val a.val m ε → classMap U b ∈ V := by
  obtain ⟨m,ε,he,h⟩ := embedded_nhds IsEmbedding.subtypeVal hv
  exact ⟨m,ε,he,fun b hb => h (classMap U b) ((tailClose_iff ..).mp hb)⟩

theorem eventually_tailClose (a : U) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 (classMap U a), ∀ b : U, classMap U b = y → TailClose b.val a.val m ε := by
  have aux (i : Fin (m+1)) :
      ∀ᶠ y : TailRange U in 𝓝 (classMap U a), dist (y.val i.val) (tailMap a.val i.val) < ε :=
    by
      have h : Continuous (fun y : TailRange U => y.val i.val) :=
        (continuous_apply i.val).comp continuous_subtype_val
      have ht : Tendsto (fun y : TailRange U => y.val i.val) (𝓝 (classMap U a))
          (𝓝 (tailMap a.val i.val)) := h.continuousAt
      exact Metric.tendsto_nhds.mp ht ε hε
  filter_upwards [eventually_all.mpr aux] with y hy
  rintro b rfl
  exact (tailClose_iff ..).mpr fun i hi => hy ⟨i,Nat.lt_succ_of_le hi⟩

def JetGluing (U : Set Data) : Prop :=
  ∀ a : U, ∀ m : ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ j : ℕ, ∃ η : ℝ, 0 < η ∧ ∀ b : U, TailClose b.val a.val j η →
      ∃ c : U, c.val ∈ jetBall a.val m ε ∧ SameEnd c.val b.val

theorem exactLift_iff_jetGluing : ExactLift U ↔ JetGluing U := by
  constructor
  · intro h a m ε he
    let V := (Subtype.val : U → Data) ⁻¹' jetBall a.val m ε
    have hv : IsOpen V := (jetBall_open _ _ he).preimage continuous_subtype_val
    have ha : a ∈ V := (mem_jetBall a.val a.val m he).mpr (by simp [he])
    obtain ⟨j,η,hp,hb⟩ := tailClose_basis (h a V hv ha)
    exact ⟨j,η,hp,fun b h' => hb b h' b rfl⟩
  · intro h a V hv ha
    obtain ⟨m,ε,he,hb⟩ := jetBall_basis (hv.mem_nhds ha)
    obtain ⟨j,η,hp,hc⟩ := h a m ε he
    filter_upwards [eventually_tailClose a j hp] with y hy
    intro b h'
    obtain ⟨c,hm,hs⟩ := hc b (hy b h')
    exact ⟨c,hb c hm,hs⟩


end Weighted
end TruthMines.Results.WeakCosmicCensorship
