/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Order.ContinuousDomains.ScottBasisAndHofmannMislove
public import Mathlib.Topology.ContinuousMap.T0Sierpinski

/-!
# Scott's Injective T₀-Space Theorem

This module formalizes **Scott's Injective `T₀`-Space Theorem** (Scott 1972;
Gierz–Hofmann–Keimel–Lawson–Mislove–Scott, *Continuous Lattices and Domains*, Cambridge University
Press, 2003, Theorem II-3.8):

- `IsInjectiveT0`: a `T₀`-space `X` is injective if every continuous map `f : Y → X` extends
  continuously along every topological embedding (`Topology.IsInducing` between `T₀`-spaces)
  `i : Y → Z`.
- `isInjectiveT0_withScott`: for every continuous lattice `L`, `WithScott L` is an injective
  `T₀`-space, with explicit continuous extension
  `g z = ⨆ (U ∈ 𝓝 z), ⨅ (y : Y) (_ : i y ∈ U), f y`.
- `pi_prop_topology_eq_scott`: on any Cartesian power `ι → Prop` of the Sierpiński space, the
  product topology coincides with the Scott topology.
- `exists_continuousLattice_of_isInjectiveT0` and `topology_eq_scott_of_isInjectiveT0`: every
  injective `T₀`-space `X` embeds via `TopologicalSpace.productOfMemOpens X` as a continuous
  retract of `Opens X → Prop`, so its specialization order is a complete continuous lattice whose
  Scott topology coincides with the original topology of `X`.
- `isInjectiveT0_iff_exists_continuousLattice_scott`: complete biconditional characterization of
  injective `T₀`-spaces as precisely the continuous lattices with their Scott topology.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Order.ContinuousDomains

open Topology TopologicalSpace

universe u

section Definition

/-- A topological space `X : Type u` is an *injective `T₀`-space* (Scott 1972; Gierz et al.,
Definition II-3.1) if it is `T₀` and every continuous map `f : Y → X` extends continuously along
every subspace embedding `i : Y → Z` (`Topology.IsInducing i`, which for `T₀`-spaces is equivalent
to `Topology.IsEmbedding i`) between `T₀`-spaces in `Type u`. -/
def IsInjectiveT0 (X : Type u) [TopologicalSpace X] : Prop :=
  T0Space X ∧
    ∀ (Y Z : Type u) [TopologicalSpace Y] [T0Space Y] [TopologicalSpace Z] [T0Space Z]
      (i : Y → Z), Topology.IsInducing i → ∀ (f : Y → X), Continuous f →
      ∃ g : Z → X, Continuous g ∧ g ∘ i = f

/-- Being an injective `T₀`-space is preserved under homeomorphisms. -/
theorem IsInjectiveT0.of_homeomorph {X₁ X₂ : Type u} [TopologicalSpace X₁] [TopologicalSpace X₂]
    (e : X₁ ≃ₜ X₂) (h : IsInjectiveT0 X₁) : IsInjectiveT0 X₂ := by
  have _ : T0Space X₁ := h.1
  refine ⟨e.symm.isEmbedding.t0Space, fun Y Z _ _ _ _ i hi f hf => ?_⟩
  obtain ⟨g, hg_cont, hg_ext⟩ := h.2 Y Z i hi (e.symm ∘ f) (e.symm.continuous.comp hf)
  refine ⟨e ∘ g, e.continuous.comp hg_cont, ?_⟩
  funext y
  have hy : g (i y) = e.symm (f y) := congrFun hg_ext y
  simp [hy]

end Definition

section ForwardDirection

/-- **Scott's Injective `T₀`-Space Theorem (Forward Direction)** (Scott 1972; Gierz et al.,
Theorem II-3.8): for every continuous lattice `L`, `WithScott L` is an injective `T₀`-space. -/
theorem isInjectiveT0_withScott {L : Type u} [CompleteLattice L]
    (hL : IsContinuousLattice L) : IsInjectiveT0 (WithScott L) := by
  refine ⟨t0Space_withScott, fun Y Z _ _ _ _ i hi f hf => ?_⟩
  let f₀ : Y → L := WithScott.ofScott ∘ f
  let g₀ : Z → L := fun z => ⨆ (U : Set Z) (_ : U ∈ 𝓝 z), ⨅ (y : Y) (_ : i y ∈ U), f₀ y
  let g : Z → WithScott L := WithScott.toScott ∘ g₀
  have hopen_wayAbove : ∀ w : L, IsOpen (g ⁻¹' (WithScott.ofScott ⁻¹' wayAboveSet w)) := by
    intro w
    refine isOpen_iff_forall_mem_open.mpr fun z₀ hz₀ => ?_
    have hwz₀ : WayBelow w (g₀ z₀) := hz₀
    let val : {U : Set Z // U ∈ 𝓝 z₀} → L := fun U => ⨅ (y : Y) (_ : i y ∈ U.1), f₀ y
    let D : Set L := Set.range val
    have hDne : D.Nonempty := ⟨val ⟨Set.univ, Filter.univ_mem⟩, ⟨Set.univ, Filter.univ_mem⟩, rfl⟩
    have hDdir : DirectedOn (· ≤ ·) D := by
      rintro _ ⟨U₁, rfl⟩ _ ⟨U₂, rfl⟩
      refine ⟨val ⟨U₁.1 ∩ U₂.1, Filter.inter_mem U₁.2 U₂.2⟩,
        ⟨⟨U₁.1 ∩ U₂.1, Filter.inter_mem U₁.2 U₂.2⟩, rfl⟩, ?_, ?_⟩
      · exact le_iInf₂ fun y hy => (iInf_le _ y).trans (iInf_le _ hy.1)
      · exact le_iInf₂ fun y hy => (iInf_le _ y).trans (iInf_le _ hy.2)
    have hg₀_le : g₀ z₀ ≤ sSup D := by
      refine iSup₂_le fun U hU => le_sSup ⟨⟨U, hU⟩, rfl⟩
    obtain ⟨v, hwv, hvz₀⟩ := wayBelow_interpolation hL hwz₀
    obtain ⟨_, ⟨⟨U, hU⟩, rfl⟩, hvU⟩ := hvz₀ D hDne hDdir hg₀_le
    obtain ⟨V, hVU, hVopen, hz₀V⟩ := mem_nhds_iff.mp hU
    refine ⟨V, fun z hzV => ?_, hVopen, hz₀V⟩
    have hv_le_g : v ≤ g₀ z := by
      refine le_trans hvU ?_
      refine le_trans (le_iInf₂ fun y hyV => (iInf_le _ y).trans (iInf_le _ (hVU hyV))) ?_
      exact le_iSup₂_of_le V (hVopen.mem_nhds hzV) le_rfl
    exact hwv.trans_le hv_le_g
  have hg_cont : Continuous g := by
    rw [continuous_def]
    intro W hW
    refine isOpen_iff_forall_mem_open.mpr fun z₀ hz₀ => ?_
    obtain ⟨w, hwg, hwW⟩ := exists_wayBelow_mem_of_isOpen_scott hL hW hz₀
    refine ⟨g ⁻¹' (WithScott.ofScott ⁻¹' wayAboveSet w), ?_, hopen_wayAbove w, hwg⟩
    intro z hz
    have hupper : IsUpperSet W := Topology.IsScott.isUpperSet_of_isOpen (D := Set.univ) hW
    exact hupper (show WithScott.toScott w ≤ g z from hz.le) hwW
  have hg_ext : g ∘ i = f := by
    funext y₀
    apply WithScott.ofScott.injective
    change g₀ (i y₀) = f₀ y₀
    apply le_antisymm
    · refine iSup₂_le fun U hU => (iInf_le _ y₀).trans (iInf_le _ (mem_of_mem_nhds hU))
    · rw [← hL (f₀ y₀)]
      refine sSup_le fun w hw => ?_
      let WY : Set Y := f ⁻¹' (WithScott.ofScott ⁻¹' wayAboveSet w)
      have hWYopen : IsOpen WY := (isOpen_scott_wayAbove hL w).preimage hf
      obtain ⟨U, hUopen, hUi⟩ := hi.isOpen_iff.mp hWYopen
      have hy₀U : i y₀ ∈ U := by
        change y₀ ∈ i ⁻¹' U
        rw [hUi]
        exact hw
      refine le_iSup₂_of_le U (hUopen.mem_nhds hy₀U) ?_
      refine le_iInf₂ fun y hyU => ?_
      have hyWY : y ∈ WY := hUi ▸ hyU
      exact hyWY.le
  exact ⟨g, hg_cont, hg_ext⟩

end ForwardDirection

section SierpinskiProduct

private theorem isOpen_scott_iff {α : Type*} [Preorder α] {U : Set α} :
    IsOpen[Topology.scott α Set.univ] U ↔ IsUpperSet U ∧ DirSupInaccOn Set.univ U := by
  let _ : TopologicalSpace α := Topology.scott α Set.univ
  have _ : Topology.IsScott α Set.univ := ⟨rfl⟩
  exact Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ)

/-- On any Cartesian power `ι → Prop` of the Sierpiński space, the product topology coincides with
the Scott topology of the pointwise order. -/
theorem pi_prop_topology_eq_scott (ι : Type*) :
    (Pi.topologicalSpace : TopologicalSpace (ι → Prop)) = Topology.scott (ι → Prop) Set.univ := by
  classical
  ext U
  rw [isOpen_scott_iff]
  constructor
  · intro hU
    refine ⟨?_, ?_⟩
    · intro f g hfg hfU
      have hspec : g ⤳ f := by
        rw [specializes_pi]
        intro i
        rw [specializes_iff_mem_closure, Topology.IsScott.closure_singleton]
        exact hfg i
      exact hspec.mem_open hU hfU
    · intro D _ hDne hDdir f hf hfU
      obtain ⟨I, u, hu, hIU⟩ := (isOpen_pi_iff.mp hU) f hfU
      have hcoord : ∀ i : ι, ∃ d ∈ D, d i = f i := by
        intro i
        by_cases hfi : f i
        · have hf_eq : f = sSup D := hf.sSup_eq.symm
          have hsi : (sSup D) i := hf_eq ▸ hfi
          have hex : ∃ d ∈ D, d i := by
            simpa [sSup_apply] using hsi
          obtain ⟨d, hdD, hdi⟩ := hex
          exact ⟨d, hdD, propext ⟨fun _ => hfi, fun _ => hdi⟩⟩
        · obtain ⟨d, hdD⟩ := hDne
          have hdi : ¬ d i := fun h => hfi (hf.1 hdD i h)
          exact ⟨d, hdD, propext ⟨fun h => absurd h hdi, fun h => absurd h hfi⟩⟩
      have hex_bound : ∀ F : Finset ι, ∃ d ∈ D, ∀ i ∈ F, d i = f i := by
        intro F
        induction F using Finset.induction with
        | empty =>
          obtain ⟨d, hdD⟩ := hDne
          exact ⟨d, hdD, by simp⟩
        | insert a s _ ih =>
          obtain ⟨d₁, hd₁D, hd₁⟩ := ih
          obtain ⟨d₂, hd₂D, hd₂⟩ := hcoord a
          obtain ⟨d, hdD, hd₁d, hd₂d⟩ := hDdir d₁ hd₁D d₂ hd₂D
          refine ⟨d, hdD, fun i hi => ?_⟩
          rcases Finset.mem_insert.mp hi with rfl | his
          · exact propext ⟨fun h => hf.1 hdD i h, fun h => hd₂d i (hd₂.mpr h)⟩
          · exact propext ⟨fun h => hf.1 hdD i h, fun h => hd₁d i ((hd₁ i his).mpr h)⟩
      obtain ⟨d, hdD, hdeq⟩ := hex_bound I
      refine ⟨d, hdD, hIU fun i hi => ?_⟩
      rw [hdeq i hi]
      exact (hu i hi).2
  · rintro ⟨hupper, hdir⟩
    refine isOpen_iff_forall_mem_open.mpr fun f hfU => ?_
    let cut : Finset ι → (ι → Prop) := fun F i => i ∈ F ∧ f i
    let D : Set (ι → Prop) := Set.range cut
    have hDne : D.Nonempty := ⟨cut ∅, ∅, rfl⟩
    have hDdir : DirectedOn (· ≤ ·) D := by
      rintro _ ⟨F₁, rfl⟩ _ ⟨F₂, rfl⟩
      refine ⟨cut (F₁ ∪ F₂), ⟨F₁ ∪ F₂, rfl⟩, ?_, ?_⟩
      · intro i ⟨hi, hfi⟩; exact ⟨Finset.mem_union_left F₂ hi, hfi⟩
      · intro i ⟨hi, hfi⟩; exact ⟨Finset.mem_union_right F₁ hi, hfi⟩
    have hDlub : IsLUB D f := by
      refine ⟨?_, ?_⟩
      · rintro _ ⟨F, rfl⟩ i ⟨_, hfi⟩
        exact hfi
      · intro g hg i hfi
        have hcut : cut {i} ≤ g := hg ⟨{i}, rfl⟩
        exact hcut i ⟨Finset.mem_singleton_self i, hfi⟩
    obtain ⟨_, ⟨F, rfl⟩, hFU⟩ := hdir (Set.mem_univ _) hDne hDdir hDlub hfU
    let V : Set (ι → Prop) := ⋂ i ∈ F, if f i then (fun g : ι → Prop => g i) ⁻¹' {True} else Set.univ
    have hVopen : IsOpen V := by
      refine isOpen_biInter_finset fun i _ => ?_
      by_cases hfi : f i
      · simp only [hfi, ↓reduceIte]
        exact isOpen_singleton_true.preimage (continuous_apply i)
      · simp only [hfi, ↓reduceIte]
        exact isOpen_univ
    refine ⟨V, ?_, hVopen, ?_⟩
    · intro g hgV
      refine hupper (fun i ⟨hiF, hfi⟩ => ?_) hFU
      have hgi := Set.mem_iInter₂.mp hgV i hiF
      simp only [hfi, ↓reduceIte, Set.mem_preimage, Set.mem_singleton_iff] at hgi
      exact hgi.symm ▸ trivial
    · refine Set.mem_iInter₂.mpr fun i _ => ?_
      by_cases hfi : f i
      · simp only [hfi, ↓reduceIte, Set.mem_preimage, Set.mem_singleton_iff]
      · simp only [hfi, ↓reduceIte, Set.mem_univ]

end SierpinskiProduct

section ConverseDirection

/-- A monotone retract of a complete lattice inherits a complete lattice structure extending its
given partial order. -/
@[instance_reducible]
private def completeLatticeOfRetract {α P : Type*} (p : PartialOrder α) [CompleteLattice P]
    {e : α → P} {r : P → α}
    (he : @Monotone α P p.toPreorder _ e)
    (hr : @Monotone P α _ p.toPreorder r)
    (hre : ∀ x : α, r (e x) = x) : CompleteLattice α where
  toPartialOrder := p
  sup x y := r (e x ⊔ e y)
  le_sup_left x y := by
    let _ := p
    simpa [hre x] using hr (le_sup_left : e x ≤ e x ⊔ e y)
  le_sup_right x y := by
    let _ := p
    simpa [hre y] using hr (le_sup_right : e y ≤ e x ⊔ e y)
  sup_le x y z hxz hyz := by
    let _ := p
    simpa [hre z] using hr (sup_le (he hxz) (he hyz))
  inf x y := r (e x ⊓ e y)
  inf_le_left x y := by
    let _ := p
    simpa [hre x] using hr (inf_le_left : e x ⊓ e y ≤ e x)
  inf_le_right x y := by
    let _ := p
    simpa [hre y] using hr (inf_le_right : e x ⊓ e y ≤ e y)
  le_inf x y z hxy hxz := by
    let _ := p
    simpa [hre x] using hr (le_inf (he hxy) (he hxz))
  sSup S := r (sSup (e '' S))
  isLUB_sSup S := by
    let _ := p
    refine ⟨fun x hx => ?_, fun z hz => ?_⟩
    · simpa [hre x] using hr (le_sSup (s := e '' S) ⟨x, hx, rfl⟩)
    · have h1 : sSup (e '' S) ≤ e z := sSup_le <| by
        rintro _ ⟨x, hx, rfl⟩
        exact he (hz hx)
      simpa [hre z] using hr h1
  sInf S := r (sInf (e '' S))
  isGLB_sInf S := by
    let _ := p
    refine ⟨fun x hx => ?_, fun z hz => ?_⟩
    · simpa [hre x] using hr (sInf_le (s := e '' S) ⟨x, hx, rfl⟩)
    · have h1 : e z ≤ sInf (e '' S) := le_sInf <| by
        rintro _ ⟨x, hx, rfl⟩
        exact he (hz hx)
      simpa [hre z] using hr h1
  top := r ⊤
  le_top x := by
    let _ := p
    simpa [hre x] using hr (le_top : e x ≤ ⊤)
  bot := r ⊥
  bot_le x := by
    let _ := p
    simpa [hre x] using hr (bot_le : ⊥ ≤ e x)

/-- **Scott's Injective `T₀`-Space Theorem (Converse Direction)** (Scott 1972; Gierz et al.,
Theorem II-3.8): every injective `T₀`-space `X` admits a complete continuous lattice structure
extending its specialization order whose Scott topology equals the original topology of `X`. -/
theorem exists_continuousLattice_of_isInjectiveT0 {X : Type u} [t : TopologicalSpace X]
    (hX : IsInjectiveT0 X) :
    ∃ inst : CompleteLattice X,
      @PartialOrder.toPreorder X inst.toPartialOrder = specializationPreorder X ∧
      @IsContinuousLattice X inst ∧
      t = @Topology.scott X Set.univ inst.toPreorder := by
  have _ : T0Space X := hX.1
  let P : Type u := Opens X → Prop
  let e : X → P := TopologicalSpace.productOfMemOpens X
  have he_ind : Topology.IsInducing e := TopologicalSpace.productOfMemOpens_isInducing X
  have he_cont : Continuous e := he_ind.continuous
  obtain ⟨r, hr_cont, hre_fun⟩ := hX.2 X P e he_ind id continuous_id
  have hre : ∀ x : X, r (e x) = x := fun x => congrFun hre_fun x
  have hP_scott : Topology.IsScott P Set.univ := ⟨pi_prop_topology_eq_scott (Opens X)⟩
  let p : PartialOrder X := specializationOrder X
  have hp_le : ∀ x y : X, @LE.le X p.toLE x y ↔ y ⤳ x := fun _ _ => Iff.rfl
  have hP_spec : ∀ a b : P, b ⤳ a ↔ a ≤ b := fun a b => by
    rw [specializes_iff_mem_closure, Topology.IsScott.closure_singleton]
    exact Iff.rfl
  have he_mono : @Monotone X P p.toPreorder _ e := by
    intro x y hxy
    have hspec : e y ⤳ e x := ((hp_le x y).mp hxy).map he_cont
    exact (hP_spec (e x) (e y)).mp hspec
  have hr_mono : @Monotone P X _ p.toPreorder r := by
    intro a b hab
    exact (hp_le (r a) (r b)).mpr (((hP_spec a b).mpr hab).map hr_cont)
  let inst : CompleteLattice X := completeLatticeOfRetract p he_mono hr_mono hre
  have hinst_pre : @PartialOrder.toPreorder X inst.toPartialOrder = specializationPreorder X := rfl
  have hr_scott : @ScottContinuous P X _ inst.toPreorder r := by
    intro E hEne hEdir a ha
    refine ⟨?_, ?_⟩
    · rintro _ ⟨q, hqE, rfl⟩
      exact hr_mono (ha.1 hqE)
    · intro b hb
      have hEsub : E ⊆ r ⁻¹' (closure ({b} : Set X)) := by
        intro q hqE
        have hqb : @LE.le X p.toLE (r q) b := hb ⟨q, hqE, rfl⟩
        exact specializes_iff_mem_closure.mp ((hp_le (r q) b).mp hqb)
      have hclosed : IsClosed (r ⁻¹' (closure ({b} : Set X))) :=
        isClosed_closure.preimage hr_cont
      have hdircl : DirSupClosed (r ⁻¹' (closure ({b} : Set X))) :=
        Topology.IsScott.dirSupClosed_of_isClosed hclosed
      have ha_mem : a ∈ r ⁻¹' (closure ({b} : Set X)) := hdircl hEsub hEne hEdir ha
      exact (hp_le (r a) b).mpr (specializes_iff_mem_closure.mpr ha_mem)
  have ht_eq : t = @Topology.scott X Set.univ inst.toPreorder := by
    ext U
    rw [@isOpen_scott_iff X inst.toPreorder U]
    constructor
    · intro hU
      refine ⟨?_, ?_⟩
      · intro x y hxy hxU
        exact ((hp_le x y).mp hxy).mem_open hU hxU
      · intro D _ hDne hDdir a ha haU
        have ha_eq : a = r (sSup (e '' D)) := by
          let _ : PartialOrder X := p
          exact ha.unique (inst.isLUB_sSup D)
        have hrU_open : IsOpen (r ⁻¹' U) := hU.preimage hr_cont
        have hrU_inacc : DirSupInaccOn Set.univ (r ⁻¹' U) :=
          (Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ).mp hrU_open).2
        have heD_dir : DirectedOn (· ≤ ·) (e '' D) := by
          rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
          obtain ⟨z, hz, hxz, hyz⟩ := hDdir x hx y hy
          exact ⟨e z, ⟨z, hz, rfl⟩, he_mono hxz, he_mono hyz⟩
        have hsup_mem : sSup (e '' D) ∈ r ⁻¹' U := by
          change r (sSup (e '' D)) ∈ U
          exact ha_eq ▸ haU
        obtain ⟨_, ⟨d, hdD, rfl⟩, hed⟩ :=
          hrU_inacc (Set.mem_univ _) (hDne.image e) heD_dir (isLUB_sSup (e '' D)) hsup_mem
        refine ⟨d, hdD, ?_⟩
        simpa [hre d] using hed
    · rintro ⟨hupper, hdir⟩
      have hrU_scott : IsOpen (r ⁻¹' U) := by
        rw [Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ)]
        refine ⟨fun a b hab ha => hupper (hr_mono hab) ha, ?_⟩
        intro E _ hEne hEdir a ha haU
        have hrE_lub : @IsLUB X inst.toLE (r '' E) (r a) := hr_scott hEne hEdir ha
        have hrE_dir : DirectedOn (@LE.le X inst.toLE) (r '' E) := by
          rintro _ ⟨q₁, hq₁, rfl⟩ _ ⟨q₂, hq₂, rfl⟩
          obtain ⟨q, hq, hq₁q, hq₂q⟩ := hEdir q₁ hq₁ q₂ hq₂
          exact ⟨r q, ⟨q, hq, rfl⟩, hr_mono hq₁q, hr_mono hq₂q⟩
        obtain ⟨_, ⟨q, hqE, rfl⟩, hrqU⟩ :=
          hdir (Set.mem_univ _) (hEne.image r) hrE_dir hrE_lub haU
        exact ⟨q, hqE, hrqU⟩
      have hU_eq : U = e ⁻¹' (r ⁻¹' U) := by
        ext x
        simp [hre x]
      rw [hU_eq]
      exact hrU_scott.preimage he_cont
  have he_scott : @ScottContinuous X P inst.toPreorder _ e := by
    have ht_scott : @Topology.IsScott X Set.univ inst.toPreorder t := ⟨ht_eq⟩
    exact (@scottContinuous_iff_continuous X P inst.toPreorder _ t _ ht_scott hP_scott e).mpr he_cont
  have hP_cont : IsContinuousLattice P :=
    isContinuousLattice_pi fun _ => isContinuousLattice_prop
  have hX_cont : @IsContinuousLattice X inst :=
    @isContinuousLattice_of_scottRetract P X _ inst hP_cont r e hr_scott he_scott hre
  exact ⟨inst, hinst_pre, hX_cont, ht_eq⟩

/-- The topology of every injective `T₀`-space coincides with the Scott topology of its
specialization preorder. -/
theorem topology_eq_scott_of_isInjectiveT0 {X : Type u} [t : TopologicalSpace X]
    (hX : IsInjectiveT0 X) :
    t = @Topology.scott X Set.univ (specializationPreorder X) := by
  obtain ⟨inst, hpre, _, ht_eq⟩ := exists_continuousLattice_of_isInjectiveT0 hX
  rwa [hpre] at ht_eq

/-- **Scott's Injective `T₀`-Space Theorem** (Scott 1972; Gierz et al., Theorem II-3.8):
a topological space `X` is an injective `T₀`-space if and only if it carries a complete continuous
lattice structure whose Scott topology equals the topology of `X`. -/
theorem isInjectiveT0_iff_exists_continuousLattice_scott {X : Type u} [t : TopologicalSpace X] :
    IsInjectiveT0 X ↔
      ∃ inst : CompleteLattice X,
        @IsContinuousLattice X inst ∧ t = @Topology.scott X Set.univ inst.toPreorder := by
  constructor
  · intro hX
    obtain ⟨inst, _, hcont, ht⟩ := exists_continuousLattice_of_isInjectiveT0 hX
    exact ⟨inst, hcont, ht⟩
  · rintro ⟨inst, hcont, ht⟩
    let _ : CompleteLattice X := inst
    have hscott : Topology.IsScott X Set.univ := ⟨ht⟩
    have hinj : IsInjectiveT0 (WithScott X) := isInjectiveT0_withScott hcont
    exact hinj.of_homeomorph (@Topology.IsScott.withScottHomeomorph X inst.toPreorder t hscott)

end ConverseDirection

end TruthMines.Core.Order.ContinuousDomains
