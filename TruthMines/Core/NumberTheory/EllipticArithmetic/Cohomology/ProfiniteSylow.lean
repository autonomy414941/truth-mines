/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.GroupTheory.Sylow
public import Mathlib.Topology.Algebra.ClopenNhdofOne
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ProfiniteCochainStages

/-!
# Sylow theory for profinite groups

The ambient group and its finite quotients are actual topological groups.
The proof forms compatible finite Sylow subgroups by compactness, then
realizes them as a closed subgroup of the original group. Finite-level
conjugating elements are realized by a second compactness argument.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ProfiniteSylow

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [ZeroDimensionalSpace G]

/-- An intrinsic pro-p group is a compact Hausdorff zero-dimensional
topological group all of whose open-normal quotients are p-groups.
The profiniteness conditions are part of the predicate itself, so
finite-quotient tests on non-profinite groups do not suffice. -/
def IsProPGroup (p : ℕ) (J : Type*) [Group J] [TopologicalSpace J] : Prop :=
  IsTopologicalGroup J ∧ CompactSpace J ∧ T2Space J ∧ ZeroDimensionalSpace J ∧
    ∀ U : OpenNormalSubgroup J, IsPGroup p (J ⧸ U.toSubgroup)

/-- A closed subgroup is pro-p if all its images in the finite continuous
quotients are finite p-groups. -/
def IsProPSubgroup {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [ZeroDimensionalSpace G]
    (p : ℕ) (H : Subgroup G) : Prop :=
  IsClosed (H : Set G) ∧
    ∀ U : OpenNormalSubgroup G,
      IsPGroup p (H.map (openNormalProjection U).toMonoidHom)

/-- A profinite Sylow subgroup realizes an ordinary Sylow subgroup in
each of the ambient finite continuous quotients. -/
def IsProfiniteSylow {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [ZeroDimensionalSpace G]
    (p : ℕ) (H : Subgroup G) : Prop :=
  IsClosed (H : Set G) ∧
    ∀ U : OpenNormalSubgroup G, ∃ S : Sylow p (G ⧸ U.toSubgroup),
      S.toSubgroup = H.map (openNormalProjection U).toMonoidHom

private theorem projection_surjective (U : OpenNormalSubgroup G) :
    Function.Surjective (openNormalProjection U) :=
  QuotientGroup.mk'_surjective U.toSubgroup

private theorem transition_surjective (U V : OpenNormalSubgroup G) (h : V ≤ U) :
    Function.Surjective (openNormalTransition U V h) := by
  intro q
  obtain ⟨g, rfl⟩ := projection_surjective U q
  exact ⟨openNormalProjection V g, rfl⟩

private theorem transition_comp (U V W : OpenNormalSubgroup G)
    (h : V ≤ U) (k : W ≤ V) :
    (openNormalTransition U V h).toMonoidHom.comp
      (openNormalTransition V W k).toMonoidHom =
      (openNormalTransition U W (k.trans h)).toMonoidHom := by
  apply MonoidHom.ext
  intro q
  obtain ⟨g, rfl⟩ := projection_surjective W q
  rfl

private theorem transition_id (U : OpenNormalSubgroup G) :
    (openNormalTransition U U le_rfl).toMonoidHom = MonoidHom.id _ := by
  apply MonoidHom.ext
  intro q
  obtain ⟨g, rfl⟩ := projection_surjective U q
  rfl

private theorem transition_projection_hom (U V : OpenNormalSubgroup G) (h : V ≤ U) :
    (openNormalTransition U V h).toMonoidHom.comp
      (openNormalProjection V).toMonoidHom = (openNormalProjection U).toMonoidHom := rfl

/-- The finite continuous images separate closed subgroups, not just points. -/
theorem closedSubgroup_eq_of_finite_images {H K : Subgroup G}
    (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))
    (h : ∀ U : OpenNormalSubgroup G,
      H.map (openNormalProjection U).toMonoidHom =
        K.map (openNormalProjection U).toMonoidHom) : H = K := by
  have detect (L : Subgroup G) (hL : IsClosed (L : Set G)) (g : G)
      (hg : ∀ U : OpenNormalSubgroup G,
        openNormalProjection U g ∈ L.map (openNormalProjection U).toMonoidHom) :
      g ∈ L := by
    by_contra hn
    let O : Set G := (fun x : G => g*x) ⁻¹' (L : Set G)ᶜ
    have hO : IsOpen O := hL.isOpen_compl.preimage (continuous_const.mul continuous_id)
    have h1 : (1:G) ∈ O := by simpa [O] using hn
    obtain ⟨U,hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO h1
    obtain ⟨l,hl,he⟩ := hg U
    have hu : g⁻¹*l ∈ U := by
      change (g⁻¹*l) ∈ U.toSubgroup
      apply (QuotientGroup.eq_one_iff _).mp
      change (openNormalProjection U) (g⁻¹*l) = 1
      change openNormalProjection U l = openNormalProjection U g at he
      rw [map_mul, map_inv, he]
      simp
    have hh := hU hu
    change g*(g⁻¹*l) ∉ L at hh
    exact hh (by simpa using hl)
  ext g
  constructor
  · intro hg
    apply detect K hK g
    intro U
    rw [← h U]
    exact ⟨g,hg,rfl⟩
  · intro hg
    apply detect H hH g
    intro U
    rw [h U]
    exact ⟨g,hg,rfl⟩

/-- The finite ambient image criterion is equivalent to the intrinsic
definition of a closed pro-p subgroup. In particular the ambient-group
formulation does not restrict the choice of continuous finite quotient. -/
theorem isProPSubgroup_iff_intrinsic (p : ℕ) (H : Subgroup G) :
    IsProPSubgroup p H ↔ IsClosed (H : Set G) ∧ IsProPGroup p H := by
  constructor
  · intro hH
    have hZ : ZeroDimensionalSpace H := by
      refine ZeroDimensionalSpace.of_isTopologicalBasis
        (u := (Set.preimage (Subtype.val : H → G)) '' {s : Set G | IsClopen s}) ?_
        (Topology.IsInducing.subtypeVal.isTopologicalBasis (isTopologicalBasis_isClopen (X := G)))
      rintro _ ⟨s,hs,rfl⟩
      exact hs.preimage continuous_subtype_val
    refine ⟨hH.1, inferInstance, isCompact_iff_compactSpace.mp hH.1.isCompact,
      inferInstance, hZ, ?_⟩
    intro V
    obtain ⟨O,hO,hVO⟩ := isOpen_induced_iff.mp V.toOpenSubgroup.isOpen
    have h1 : (1:G) ∈ O := by
      have hh : (1 : H) ∈ V := one_mem V
      change (1 : H) ∈ (V.toOpenSubgroup : Set H) at hh
      rw [← hVO] at hh
      exact hh
    obtain ⟨U,hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO h1
    let f : H →* G ⧸ U.toSubgroup := (openNormalProjection U).toMonoidHom.comp H.subtype
    have hker : f.ker ≤ V.toSubgroup := by
      intro x hx
      have hxU : (x:G) ∈ U := (QuotientGroup.eq_one_iff (x:G)).mp hx
      change x ∈ (V.toOpenSubgroup : Set H)
      rw [← hVO]
      exact hU hxU
    have hrange : IsPGroup p f.range := by
      change IsPGroup p (((openNormalProjection U).toMonoidHom.comp H.subtype).range)
      rw [MonoidHom.range_comp,Subgroup.range_subtype]
      exact hH.2 U
    have hk : IsPGroup p (H ⧸ f.ker) :=
      hrange.of_equiv (QuotientGroup.quotientKerEquivRange f).symm
    let q := QuotientGroup.map f.ker V.toSubgroup (MonoidHom.id H) hker
    exact hk.of_surjective q (by
      intro y
      obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective V.toSubgroup y
      exact ⟨QuotientGroup.mk' f.ker x,rfl⟩)
  · rintro ⟨hc,hH⟩
    refine ⟨hc,fun U => ?_⟩
    let f : H →* G ⧸ U.toSubgroup := (openNormalProjection U).toMonoidHom.comp H.subtype
    have hf : Continuous f := (openNormalProjection U).continuous.comp continuous_subtype_val
    let V : OpenNormalSubgroup H := ⟨⟨f.ker,
      (isOpen_discrete ({1}:Set (G ⧸ U.toSubgroup))).preimage hf⟩,inferInstance⟩
    have hp : IsPGroup p f.range := (hH.2.2.2.2 V).of_equiv
      (QuotientGroup.quotientKerEquivRange f)
    change IsPGroup p (((openNormalProjection U).toMonoidHom.comp H.subtype).range) at hp
    rw [MonoidHom.range_comp,Subgroup.range_subtype] at hp
    exact hp

private instance : Nonempty (OpenNormalSubgroup G) :=
  ⟨⟨⟨⊤, isOpen_univ⟩, inferInstance⟩⟩

section Sylow

variable (p : ℕ) [Fact p.Prime]

private abbrev Stage (H : Subgroup G) (U : OpenNormalSubgroup G) :=
  {S : Sylow p (G ⧸ U.toSubgroup) //
    H.map (openNormalProjection U).toMonoidHom ≤ S.toSubgroup}

private instance stageFinite (H : Subgroup G) (U : OpenNormalSubgroup G) :
    Finite (Stage p H U) := by
  letI := openNormalQuotient_finite U
  exact Finite.of_injective
    (fun S : Stage p H U => (S.val.toSubgroup : Set (G ⧸ U.toSubgroup)))
    (fun S T h => Subtype.ext (Sylow.ext (SetLike.coe_injective h)))

private instance stageTopology (H : Subgroup G) (U : OpenNormalSubgroup G) :
    TopologicalSpace (Stage p H U) := ⊥

private instance stageDiscrete (H : Subgroup G) (U : OpenNormalSubgroup G) :
    DiscreteTopology (Stage p H U) := ⟨rfl⟩

private def stageMap (H : Subgroup G) (U V : OpenNormalSubgroup G) (h : V ≤ U)
    (S : Stage p H V) : Stage p H U := by
  letI := openNormalQuotient_finite V
  refine ⟨S.val.mapSurjective (f := (openNormalTransition U V h).toMonoidHom)
    (transition_surjective U V h), ?_⟩
  change H.map (openNormalProjection U).toMonoidHom ≤
    S.val.toSubgroup.map (openNormalTransition U V h).toMonoidHom
  rw [← transition_projection_hom U V h, ← Subgroup.map_map]
  exact Subgroup.map_mono S.property

private theorem stageMap_id (H : Subgroup G) (U : OpenNormalSubgroup G)
    (S : Stage p H U) : stageMap p H U U le_rfl S = S := by
  apply Subtype.ext
  apply Sylow.ext
  change S.val.toSubgroup.map (openNormalTransition U U le_rfl).toMonoidHom =
    S.val.toSubgroup
  rw [transition_id, Subgroup.map_id]

private theorem stageMap_comp (H : Subgroup G) (U V W : OpenNormalSubgroup G)
    (h : V ≤ U) (k : W ≤ V) (S : Stage p H W) :
    stageMap p H U V h (stageMap p H V W k S) =
      stageMap p H U W (k.trans h) S := by
  apply Subtype.ext
  apply Sylow.ext
  change (S.val.toSubgroup.map (openNormalTransition V W k).toMonoidHom).map
    (openNormalTransition U V h).toMonoidHom =
    S.val.toSubgroup.map (openNormalTransition U W (k.trans h)).toMonoidHom
  rw [Subgroup.map_map, transition_comp U V W h k]

private theorem exists_coherent_sylow_stages (H : Subgroup G)
    (hH : IsProPSubgroup p H) :
    ∃ F : (U : OpenNormalSubgroup G) → Stage p H U,
      ∀ U V (h : V ≤ U), F U = stageMap p H U V h (F V) := by
  classical
  have hne (U : OpenNormalSubgroup G) : Nonempty (Stage p H U) := by
    obtain ⟨S,hS⟩ := (hH.2 U).exists_le_sylow
    exact ⟨⟨S,hS⟩⟩
  letI (U : OpenNormalSubgroup G) : Nonempty (Stage p H U) := hne U
  let D (V : OpenNormalSubgroup G) :
      Set ((U : OpenNormalSubgroup G) → Stage p H U) :=
    {F | ∀ U (h : V ≤ U), F U = stageMap p H U V h (F V)}
  have hD (V : OpenNormalSubgroup G) : IsClosed (D V) := by
    have e : D V = ⋂ U, ⋂ h : V ≤ U,
      {F : (U : OpenNormalSubgroup G) → Stage p H U |
        F U = stageMap p H U V h (F V)} := by
      ext F
      simp [D]
    rw [e]
    exact isClosed_iInter fun U => isClosed_iInter fun h => by
      have hc : Continuous (stageMap p H U V h) := continuous_of_discreteTopology
      exact isClosed_eq (continuous_apply U) (hc.comp (continuous_apply V))
  have hnon (V : OpenNormalSubgroup G) : (D V).Nonempty := by
    let S : Stage p H V := (hne V).some
    let F (U : OpenNormalSubgroup G) : Stage p H U :=
      if h : V ≤ U then stageMap p H U V h S else (hne U).some
    have hFV : F V = S := by simp [F, stageMap_id]
    refine ⟨F, ?_⟩
    intro U h
    rw [hFV]
    simp [F,h]
  have hmono {V W : OpenNormalSubgroup G} (h : V ≤ W) : D V ⊆ D W := by
    intro F hF U k
    rw [hF U (h.trans k), hF W h, stageMap_comp]
  obtain ⟨F,hF⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed D
    (fun U V => ⟨U ⊓ V,hmono inf_le_left,hmono inf_le_right⟩) hnon
    (fun U => (hD U).isCompact) hD
  exact ⟨F,fun U V h => Set.mem_iInter.mp hF V U h⟩

/-- Realization of a coherent family of actual finite Sylow subgroups by
a closed subgroup of the ambient profinite group. -/
private theorem exists_realization (H : Subgroup G)
    (F : (U : OpenNormalSubgroup G) → Stage p H U)
    (hF : ∀ U V (h : V ≤ U), F U = stageMap p H U V h (F V)) :
    ∃ P : Subgroup G, H ≤ P ∧ IsProfiniteSylow p P := by
  let P : Subgroup G := ⨅ U : OpenNormalSubgroup G,
    (F U).val.toSubgroup.comap (openNormalProjection U).toMonoidHom
  have hP (g : G) : g ∈ P ↔ ∀ U : OpenNormalSubgroup G,
      openNormalProjection U g ∈ (F U).val.toSubgroup := by
    change g ∈ (⨅ U : OpenNormalSubgroup G,
      (F U).val.toSubgroup.comap (openNormalProjection U).toMonoidHom) ↔ _
    rw [Subgroup.mem_iInf]
    rfl
  have hclosed : IsClosed (P : Set G) := by
    have e : (P : Set G) = ⋂ U : OpenNormalSubgroup G,
      (openNormalProjection U) ⁻¹' ((F U).val.toSubgroup : Set (G ⧸ U.toSubgroup)) := by
      ext g
      change g ∈ P ↔ _
      rw [hP]
      simp only [Set.mem_iInter, Set.mem_preimage]
      rfl
    rw [e]
    exact isClosed_iInter fun U => (isClosed_discrete _).preimage
      (openNormalProjection U).continuous
  have htransition (U V : OpenNormalSubgroup G) (h : V ≤ U) :
      (F V).val.toSubgroup.map (openNormalTransition U V h).toMonoidHom =
        (F U).val.toSubgroup := by
    exact congrArg (fun s : Stage p H U => s.val.toSubgroup) (hF U V h).symm
  refine ⟨P, ?_, hclosed, ?_⟩
  · intro g hg
    exact (hP g).mpr fun U => (F U).property ⟨g,hg,rfl⟩
  · intro U
    refine ⟨(F U).val, le_antisymm ?_ ?_⟩
    · intro y hy
      let C (V : OpenNormalSubgroup G) : Set G :=
        {g | openNormalProjection V g ∈ (F V).val.toSubgroup ∧
             openNormalProjection U g = y}
      have hc (V : OpenNormalSubgroup G) : IsClosed (C V) :=
        ((isClosed_discrete _).preimage (openNormalProjection V).continuous).inter
          (isClosed_eq (openNormalProjection U).continuous continuous_const)
      have hn (V : OpenNormalSubgroup G) : (C V).Nonempty := by
        have hy' : y ∈ (F (V ⊓ U)).val.toSubgroup.map
            (openNormalTransition U (V ⊓ U) inf_le_right).toMonoidHom := by
          rw [htransition]
          exact hy
        obtain ⟨z,hz,hzy⟩ := hy'
        obtain ⟨g,hg⟩ := projection_surjective (V ⊓ U) z
        refine ⟨g, ?_, ?_⟩
        · have hm : openNormalProjection V g ∈ (F (V ⊓ U)).val.toSubgroup.map
              (openNormalTransition V (V ⊓ U) inf_le_left).toMonoidHom :=
            ⟨z,hz,by rw [← hg]; rfl⟩
          rwa [htransition] at hm
        · rw [← hzy,← hg]
          rfl
      have hmono {V W : OpenNormalSubgroup G} (h : V ≤ W) : C V ⊆ C W := by
        intro g hg
        refine ⟨?_, hg.2⟩
        rw [← htransition W V h]
        exact ⟨openNormalProjection V g,hg.1,rfl⟩
      obtain ⟨g,hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C
        (fun V W => ⟨V ⊓ W,hmono inf_le_left,hmono inf_le_right⟩) hn
        (fun V => (hc V).isCompact) hc
      exact ⟨g,(hP g).mpr (fun V => (Set.mem_iInter.mp hg V).1),
        (Set.mem_iInter.mp hg U).2⟩
    · rintro y ⟨g,hg,rfl⟩
      exact (hP g).mp hg U

/-- The profinite Sylow containment and existence theorem: every closed
pro-p subgroup is contained in a closed subgroup whose images in all
finite continuous quotients are Sylow. -/
theorem exists_profiniteSylow_containing (H : Subgroup G) (hH : IsProPSubgroup p H) :
    ∃ P : Subgroup G, H ≤ P ∧ IsProfiniteSylow p P := by
  obtain ⟨F,hF⟩ := exists_coherent_sylow_stages p H hH
  exact exists_realization p H F hF

theorem IsProfiniteSylow.isProPSubgroup {P : Subgroup G} (hP : IsProfiniteSylow p P) :
    IsProPSubgroup p P := by
  exact ⟨hP.1,fun U => by obtain ⟨S,hS⟩ := hP.2 U; rw [← hS]; exact S.isPGroup'⟩

/-- Every profinite group has a profinite Sylow p-subgroup. -/
theorem exists_profiniteSylow : ∃ P : Subgroup G, IsProfiniteSylow p P := by
  have hbot : IsProPSubgroup p (⊥ : Subgroup G) :=
    ⟨by simpa using (isClosed_singleton : IsClosed ({1}:Set G)),
      fun U => by rw [Subgroup.map_bot]; exact IsPGroup.of_bot⟩
  obtain ⟨P,_,hP⟩ := exists_profiniteSylow_containing p ⊥ hbot
  exact ⟨P,hP⟩

/-- The finite-image definition agrees with maximality among closed
pro-p subgroups. -/
theorem isProfiniteSylow_iff_maximal {P : Subgroup G} :
    IsProfiniteSylow p P ↔
      IsProPSubgroup p P ∧ ∀ Q : Subgroup G, IsProPSubgroup p Q → P ≤ Q → P = Q := by
  constructor
  · intro hP
    refine ⟨hP.isProPSubgroup p, ?_⟩
    intro Q hQ hPQ
    apply closedSubgroup_eq_of_finite_images hP.1 hQ.1
    intro U
    obtain ⟨S,hS⟩ := hP.2 U
    rw [← hS]
    exact (S.is_maximal' (hQ.2 U) (by rw [hS]; exact Subgroup.map_mono hPQ)).symm
  · rintro ⟨hP,hmax⟩
    obtain ⟨Q,hPQ,hQ⟩ := exists_profiniteSylow_containing p P hP
    rw [hmax Q (hQ.isProPSubgroup p) hPQ]
    exact hQ

/-- A profinite Sylow subgroup is characterized among closed pro-p
subgroups by the prime-to-p indices of every open overgroup. -/
theorem isProfiniteSylow_iff_open_indices {P : Subgroup G} :
    IsProfiniteSylow p P ↔ IsProPSubgroup p P ∧
      ∀ S : OpenSubgroup G, P ≤ S.toSubgroup → ¬ p ∣ S.toSubgroup.index := by
  constructor
  · intro hP
    refine ⟨hP.isProPSubgroup p,fun S hPS => ?_⟩
    obtain ⟨U,hUS⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      S.isOpen (one_mem S)
    letI := openNormalQuotient_finite U
    obtain ⟨T,hT⟩ := hP.2 U
    let f := (openNormalProjection U).toMonoidHom
    have hk : f.ker ≤ S.toSubgroup := by
      change (QuotientGroup.mk' U.toSubgroup).ker ≤ S.toSubgroup
      rw [QuotientGroup.ker_mk']
      exact hUS
    have hd : (S.toSubgroup.map f).index ∣ T.toSubgroup.index :=
      Subgroup.index_dvd_of_le (by rw [hT]; exact Subgroup.map_mono hPS)
    rw [Subgroup.index_map_eq _ (projection_surjective U) hk] at hd
    exact fun hn => T.not_dvd_index (hn.trans hd)
  · rintro ⟨hP,hindex⟩
    refine ⟨hP.1,fun U => ?_⟩
    letI := openNormalQuotient_finite U
    let f := (openNormalProjection U).toMonoidHom
    let S : OpenSubgroup G :=
      ⟨(P.map f).comap f,(isOpen_discrete _).preimage (openNormalProjection U).continuous⟩
    have hPS : P ≤ S.toSubgroup := Subgroup.le_comap_map f P
    have hi : S.toSubgroup.index = (P.map f).index :=
      Subgroup.index_comap_of_surjective _ (projection_surjective U)
    exact ⟨(hP.2 U).toSylow (by intro hd; exact hindex S hPS (hi.symm ▸ hd)),rfl⟩

private theorem map_conj_commute {A B : Type*} [Group A] [Group B]
    (f : A →* B) (P : Subgroup A) (a : A) :
    (P.map (MulAut.conj a).toMonoidHom).map f =
      (P.map f).map (MulAut.conj (f a)).toMonoidHom := by
  rw [Subgroup.map_map,Subgroup.map_map]
  congr 1
  ext x
  simp [MulAut.conj_apply, map_mul]

/-- Any two profinite Sylow p-subgroups are conjugate by an actual
element of the ambient group. -/
theorem profiniteSylow_conjugate {P Q : Subgroup G}
    (hP : IsProfiniteSylow p P) (hQ : IsProfiniteSylow p Q) :
    ∃ g : G, P.map (MulAut.conj g).toMonoidHom = Q := by
  let C (U : OpenNormalSubgroup G) : Set G :=
    {g | (P.map (openNormalProjection U).toMonoidHom).map
      (MulAut.conj (openNormalProjection U g)).toMonoidHom =
        Q.map (openNormalProjection U).toMonoidHom}
  have hc (U : OpenNormalSubgroup G) : IsClosed (C U) := by
    change IsClosed ((openNormalProjection U) ⁻¹'
      {a : G ⧸ U.toSubgroup | (P.map (openNormalProjection U).toMonoidHom).map
        (MulAut.conj a).toMonoidHom = Q.map (openNormalProjection U).toMonoidHom})
    exact (isClosed_discrete _).preimage (openNormalProjection U).continuous
  have hn (U : OpenNormalSubgroup G) : (C U).Nonempty := by
    letI := openNormalQuotient_finite U
    letI : Finite (Sylow p (G ⧸ U.toSubgroup)) := Finite.of_injective
      (fun S : Sylow p (G ⧸ U.toSubgroup) => (S.toSubgroup : Set (G ⧸ U.toSubgroup)))
      (fun S T h => Sylow.ext (SetLike.coe_injective h))
    obtain ⟨S,hS⟩ := hP.2 U
    obtain ⟨T,hT⟩ := hQ.2 U
    obtain ⟨a,ha⟩ := MulAction.exists_smul_eq (G ⧸ U.toSubgroup) S T
    obtain ⟨g,hg⟩ := projection_surjective U a
    refine ⟨g,?_⟩
    change (P.map (openNormalProjection U).toMonoidHom).map
      (MulAut.conj (openNormalProjection U g)).toMonoidHom =
        Q.map (openNormalProjection U).toMonoidHom
    rw [← hS,← hT,hg]
    exact congrArg Sylow.toSubgroup ha
  have hmono {V W : OpenNormalSubgroup G} (h : V ≤ W) : C V ⊆ C W := by
    intro g hg
    change (P.map (openNormalProjection V).toMonoidHom).map
      (MulAut.conj (openNormalProjection V g)).toMonoidHom =
        Q.map (openNormalProjection V).toMonoidHom at hg
    have he := congrArg (fun S : Subgroup (G ⧸ V.toSubgroup) =>
      S.map (openNormalTransition W V h).toMonoidHom) hg
    have eP : (P.map (openNormalProjection V).toMonoidHom).map
        (openNormalTransition W V h).toMonoidHom =
        P.map (openNormalProjection W).toMonoidHom := by
      rw [Subgroup.map_map,transition_projection_hom]
    have eQ : (Q.map (openNormalProjection V).toMonoidHom).map
        (openNormalTransition W V h).toMonoidHom =
        Q.map (openNormalProjection W).toMonoidHom := by
      rw [Subgroup.map_map,transition_projection_hom]
    rw [map_conj_commute,eP,eQ] at he
    exact he
  obtain ⟨g,hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C
    (fun U V => ⟨U ⊓ V,hmono inf_le_left,hmono inf_le_right⟩) hn
    (fun U => (hc U).isCompact) hc
  refine ⟨g,?_⟩
  have hclosed : IsClosed ((P.map (MulAut.conj g).toMonoidHom : Subgroup G) : Set G) := by
    have e : ((P.map (MulAut.conj g).toMonoidHom : Subgroup G) : Set G) =
      (fun x : G => g⁻¹*x*g) ⁻¹' (P : Set G) := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        simpa [MulAut.conj_apply,mul_assoc] using hy
      · intro hx
        exact ⟨g⁻¹*x*g,hx,by simp [MulAut.conj_apply,mul_assoc]⟩
    rw [e]
    exact hP.1.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  apply closedSubgroup_eq_of_finite_images hclosed hQ.1
  intro U
  rw [map_conj_commute]
  exact Set.mem_iInter.mp hg U

end Sylow

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ProfiniteSylow
