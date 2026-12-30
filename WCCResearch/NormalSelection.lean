module
public import WCCResearch.GraphChanges

/-!
# From finite normal tests to full lifetime at a unique maximizing foot

Input includes the upper graph property of maximizing feet, lower
semicontinuity of lifetimes, and the ability to pass the finite tests
by the countable reversible changes. No completeness of all normal
geodesics is imposed.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open Set Filter Topology
namespace TruthMines.Results.WeakCosmicCensorship.Weighted.Flow

open TopologicalSpace

variable {X Y I : Type*} [TopologicalSpace X] [MetricSpace Y]

/-- The maximizing set is nonempty compact. At a good center
nearby maximizing sets lie inside any prescribed open enclosure. -/
structure NormalFamily (X Y : Type*) [TopologicalSpace X] [MetricSpace Y]
    (G : Set X) where
  foot : X → Set Y
  nonempty : ∀ x, (foot x).Nonempty
  compact : ∀ x, IsCompact (foot x)
  upper : ∀ x ∈ G, ∀ V : Set Y, IsOpen V → foot x ⊆ V →
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ z ∈ U, foot z ⊆ V
  height : X → ℝ
  height_cont : ∀ x ∈ G, ContinuousAt height x
  duration : X × Y → ℝ
  duration_lsc : LowerSemicontinuous duration
  bound : ∀ x, ∀ y ∈ foot x, duration (x,y) ≤ height x

namespace NormalFamily

variable {G : Set X} (B : NormalFamily X Y G)

def passes (r : ℝ) : Set X :=
  {x | ∀ y ∈ B.foot x, ∀ z ∈ B.foot x, dist y z < r ∧
    B.height x - B.duration (x,y) < r}

theorem passes_open {r : ℝ} {x : X} (hx : x ∈ G) (hc : x ∈ B.passes r) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ V ∩ G ⊆ B.passes r := by
  let W := {p : X × Y × Y | dist p.2.1 p.2.2 < r ∧
    B.height p.1 - B.duration (p.1,p.2.1) < r}
  have hs : ({x} : Set X) ×ˢ (B.foot x ×ˢ B.foot x) ⊆ interior W := by
    rintro ⟨a,y,z⟩ ⟨ha,hy,hz⟩
    change a = x at ha
    subst a
    obtain ⟨hd,hl⟩ := hc y hy z hz
    rw [mem_interior_iff_mem_nhds]
    have h1 : ∀ᶠ p : X × Y × Y in 𝓝 (x,y,z), dist p.2.1 p.2.2 < r :=
      (continuous_snd.fst.dist continuous_snd.snd).continuousAt.eventually (gt_mem_nhds hd)
    have ht : B.height x - r < B.duration (x,y) := by linarith
    obtain ⟨s,h1s,h2s⟩ := exists_between ht
    have h2 : ∀ᶠ p : X × Y × Y in 𝓝 (x,y,z), B.height p.1 < s+r :=
      ((B.height_cont _ hx).comp continuous_fst.continuousAt).eventually
        (gt_mem_nhds (by dsimp; linarith))
    have h3 : ∀ᶠ p : X × Y × Y in 𝓝 (x,y,z), s < B.duration (p.1,p.2.1) :=
      ((continuous_fst.prodMk continuous_snd.fst).continuousAt).eventually (B.duration_lsc _ _ h2s)
    filter_upwards [h1,h2,h3] with p hp hp' hp''
    exact ⟨hp,by linarith⟩
  obtain ⟨U,V,hu,hv,hxU,hfv,ht⟩ := generalized_tube_lemma isCompact_singleton
    ((B.compact x).prod (B.compact x)) isOpen_interior hs
  obtain ⟨P,Q,hp,hq,hP,hQ,hpq⟩ := generalized_tube_lemma (B.compact x) (B.compact x) hv hfv
  obtain ⟨O,ho,hxO,hfo⟩ := B.upper x hx (P ∩ Q) (hp.inter hq) (subset_inter hP hQ)
  refine ⟨U ∩ O,hu.inter ho,⟨hxU rfl,hxO⟩,?_⟩
  rintro a ⟨⟨ha,hO⟩,_⟩ y hy z hz
  have hf := hfo a hO
  change (a,y,z) ∈ W
  exact interior_subset (ht (show (a,y,z) ∈ U ×ˢ V from
    ⟨ha,hpq ⟨(hf hy).1,(hf hz).2⟩⟩))

theorem normal_selected [Countable I] [BaireSpace X]
    (e : I → OpenPartialHomeomorph X X) (hg : G ∈ residual X)
    (hc : ∀ r : ℝ, 0 < r → ∀ x ∈ G, ∀ U, IsOpen U → x ∈ U →
      ∃ i, x ∈ (e i).source ∧ e i x ∈ U ∩ B.passes r) :
    ∀ᶠ x in residual X, x ∈ G ∧
      ∃ y, B.foot x = {y} ∧ B.duration (x,y) = B.height x := by
  let r (n : ℕ) : ℝ := 1/((n : ℝ)+1)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h := residual_by_changes e (fun n => B.passes (r n)) hg
    (fun _ _ hx hp => B.passes_open hx hp) (fun n => hc (r n) (by unfold r; positivity))
  filter_upwards [h] with x hx
  obtain ⟨y,hy⟩ := B.nonempty x
  refine ⟨hx.1,y,?_,le_antisymm (B.bound x y hy) ?_⟩
  · apply Subset.antisymm _ (singleton_subset_iff.mpr hy)
    intro z hz
    apply mem_singleton_iff.mpr
    by_contra hn
    obtain ⟨n,hn'⟩ := (hr.eventually (gt_mem_nhds (dist_pos.mpr hn))).exists
    exact (not_lt_of_ge (hx.2 n z hz y hy).1.le) hn'
  · by_contra! ht
    obtain ⟨n,hn⟩ := (hr.eventually (gt_mem_nhds (sub_pos.mpr ht))).exists
    exact (not_lt_of_ge (hx.2 n y hy y hy).2.le) hn

end NormalFamily


end TruthMines.Results.WeakCosmicCensorship.Weighted.Flow
