module

public import Mathlib.RepresentationTheory.Coinvariants
public import Mathlib.RepresentationTheory.Stabilizer
public import Mathlib.Topology.Algebra.ClopenNhdofOne
public import TruthMines.Core.NumberTheory.Automorphic.CompactInvariants.Exactness
public import TruthMines.Core.NumberTheory.Automorphic.Spherical

/-!
# Smooth compact averages and exactness of coinvariants
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker

section

namespace CompactAveraging

open Set Representation
open TruthMines.Core.NumberTheory.Automorphic

variable {G V W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

private theorem isClopen_stabilizer (ρ : Representation ℂ G V)
    (hρ : IsSmooth ρ) (v : V) :
    IsClopen (ρ.stabilizer v : Set G) :=
  ⟨(ρ.stabilizer v).isClosed_of_isOpen (hρ v), hρ v⟩

/-- Choose a common open normal subgroup of a compact group fixing any
specified finite families of vectors. -/
theorem exists_openNormal_fixing [CompactSpace G] {ι ι' : Type*} [Finite ι] [Finite ι']
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    (hρ : IsSmooth ρ) (hσ : IsSmooth σ) (v : ι → V) (w : ι' → W) :
    ∃ H : OpenNormalSubgroup G, (∀ i, H.toSubgroup ≤ ρ.stabilizer (v i)) ∧
      (∀ i, H.toSubgroup ≤ σ.stabilizer (w i)) := by
  let S : Set G := (⋂ i, (ρ.stabilizer (v i) : Set G)) ∩
      (⋂ i, (σ.stabilizer (w i) : Set G))
  have hS : IsClopen S :=
    ⟨(isClosed_iInter (fun i => (isClopen_stabilizer ρ hρ (v i)).1)).inter
       (isClosed_iInter (fun i => (isClopen_stabilizer σ hσ (w i)).1)),
     (isOpen_iInter_of_finite (fun i => (hρ (v i)))).inter
       (isOpen_iInter_of_finite (fun i => (hσ (w i))))⟩
  have h1 : (1 : G) ∈ S := by
    simp [S,Set.mem_iInter]
  obtain ⟨H,hH⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one hS h1
  exact ⟨H, fun i _ hg => Set.mem_iInter.mp (hH hg).1 i,
     fun i _ hg => Set.mem_iInter.mp (hH hg).2 i⟩

/-- A finite average of representatives acts on the ambient module. On
vectors fixed by the normal subgroup, this is precisely the usual finite
quotient average, independently of the representatives. -/
def averageAlong {Q : Type*} [Fintype Q] (ρ : Representation ℂ G V) (s : Q → G) :
    V →ₗ[ℂ] V :=
  (Fintype.card Q : ℂ)⁻¹ • ∑ q : Q, ρ (s q)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem averageAlong_apply {Q : Type*} [Fintype Q] (ρ : Representation ℂ G V)
    (s : Q → G) (v : V) :
    averageAlong ρ s v = (Fintype.card Q : ℂ)⁻¹ • ∑ q : Q, ρ (s q) v := by
  simp [averageAlong,LinearMap.sum_apply]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem mk_averageAlong {Q : Type*} [Fintype Q] [Nonempty Q] (ρ : Representation ℂ G V)
    (s : Q → G) (v : V) :
    Coinvariants.mk ρ (averageAlong ρ s v) = Coinvariants.mk ρ v := by
  rw [averageAlong_apply,map_smul,map_sum]
  simp only [Coinvariants.mk_self_apply,Finset.sum_const,Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ,smul_smul,inv_mul_cancel₀,one_smul]
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem averageAlong_natural {Q : Type*} [Fintype Q] {ρ : Representation ℂ G V}
    {σ : Representation ℂ G W} (f : ρ.IntertwiningMap σ) (s : Q → G) (v : V) :
    f (averageAlong ρ s v) = averageAlong σ s (f v) := by
  rw [averageAlong_apply,averageAlong_apply]
  change f.toLinearMap (_ • _) = _
  rw [map_smul,map_sum]
  congr 1
  exact Finset.sum_congr rfl (fun q _ =>
    Representation.IntertwiningMap.isIntertwining ρ σ f (s q) v)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- Averaging on a finite quotient kills every subgroup relation on vectors
fixed by the open normal subgroup. The ambient group can be larger than
the subgroup over which the average is taken. -/
theorem averageAlong_quotient_action (ρ : Representation ℂ G V) (U : Subgroup G)
    (H : Subgroup U) [H.Normal] [Fintype (U ⧸ H)] (s : U ⧸ H → U)
    (hs : ∀ q, QuotientGroup.mk' H (s q) = q)
    (u : U) (v : V) (hv : H ≤ Representation.stabilizer (ρ.comp U.subtype) v) :
    averageAlong ρ (U.subtype ∘ s) (ρ (u : G) v) = averageAlong ρ (U.subtype ∘ s) v := by
  rw [averageAlong_apply,averageAlong_apply]
  congr 1
  let p := QuotientGroup.mk' H u
  let A : U ⧸ H → V := fun q => ρ ((s q : U) : G) v
  change (∑ q : U ⧸ H, ρ ((s q : U) : G) (ρ (u : G) v)) = ∑ q, A q
  calc
    _ = ∑ q, A (q * p) := by
      apply Finset.sum_congr rfl
      intro q _
      let h : U := (s (q * p))⁻¹ * (s q * u)
      have hhq : QuotientGroup.mk' H h = 1 := by
        change QuotientGroup.mk' H ((s (q * p))⁻¹ * (s q * u)) = 1
        rw [map_mul,map_inv,map_mul,hs,hs]
        exact inv_mul_cancel (q * p)
      have hh : h ∈ H := (QuotientGroup.eq_one_iff h).mp hhq
      have fixh : ρ (h : G) v = v := hv hh
      have hmul : s (q * p) * h = s q * u := by simp [h]
      have hG : ((s (q * p) : U) : G) * (h : G) = ((s q : U) : G) * (u : G) :=
        congrArg Subtype.val hmul
      change _ = ρ ((s (q * p) : U) : G) v
      calc
        _ = ρ (((s q : U) : G) * (u : G)) v := by rw [map_mul]; rfl
        _ = ρ (((s (q * p) : U) : G) * (h : G)) v := by rw [hG]
        _ = ρ ((s (q * p) : U) : G) (ρ (h : G) v) := by rw [map_mul]; rfl
        _ = _ := congrArg (ρ ((s (q * p) : U) : G)) fixh
    _ = ∑ q, A q := Function.Bijective.sum_comp (Group.mulRight_bijective p) A

/-- Smooth coinvariants preserve injections for a group exhausted by
increasing compact subgroups. Every finite collection of relations
is handled in one finite quotient, with no semisimplicity assumption on
the original representation. -/
theorem coinvariants_map_injective
    (U : ℕ → Subgroup G) (hmono : Monotone U) (hc : ∀ k, IsCompact (U k : Set G))
    (hU : ∀ g : G, ∃ k, g ∈ U k)
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (hρ : IsSmooth ρ) (hσ : IsSmooth σ) (f : ρ.IntertwiningMap σ) (hf : Function.Injective f) :
    Function.Injective (Coinvariants.map ρ σ f) := by
  classical
  apply (injective_iff_map_eq_zero _).mpr
  intro z
  obtain ⟨v,rfl⟩ := Coinvariants.mk_surjective ρ z
  intro hz
  have hv : f v ∈ Coinvariants.ker σ := (Coinvariants.mk_eq_zero σ).mp hz
  obtain ⟨T,hT,hvT⟩ := Submodule.mem_span_finite_of_mem_span hv
  have hW (t : T) : ∃ (g : G) (w : W), t.val = σ g w - w := by
    obtain ⟨⟨g,w⟩,heq⟩ := hT t.prop
    exact ⟨g,w,heq.symm⟩
  choose g w hw using hW
  choose k hk using fun t : T => hU (g t)
  let m := Finset.univ.sup k
  let J := U m
  have hg (t : T) : g t ∈ J := hmono (Finset.le_sup (Finset.mem_univ t)) (hk t)
  let _ : CompactSpace J := isCompact_iff_compactSpace.mp (hc m)
  let Vr : Representation ℂ J V := ρ.comp J.subtype
  let Wr : Representation ℂ J W := σ.comp J.subtype
  have hVr : IsSmooth Vr := fun x => (hρ x).preimage continuous_subtype_val
  have hWr : IsSmooth Wr := fun x => (hσ x).preimage continuous_subtype_val
  obtain ⟨H, hir, hjr⟩ :=
    exists_openNormal_fixing Vr Wr hVr hWr (fun _ : Unit => v) w
  let _ : Finite (J ⧸ H.toSubgroup) := H.toSubgroup.quotient_finite_of_isOpen H.toOpenSubgroup.isOpen
  let _ : Fintype (J ⧸ H.toSubgroup) := Fintype.ofFinite _
  obtain ⟨s,hs⟩ := (QuotientGroup.mk'_surjective H.toSubgroup).hasRightInverse
  let p : W →ₗ[ℂ] W := averageAlong σ (J.subtype ∘ s)
  have hker : Submodule.span ℂ (T : Set W) ≤ LinearMap.ker p := by
    apply Submodule.span_le.mpr
    intro t ht
    let t' : T := ⟨t,ht⟩
    change p t = 0
    rw [show t = σ (g t') (w t') - w t' from hw t',map_sub]
    exact sub_eq_zero.mpr
      (averageAlong_quotient_action σ J H.toSubgroup s hs ⟨g t',hg t'⟩ (w t') (hjr t'))
  have hp : p (f v) = 0 := hker hvT
  have hpv : averageAlong ρ (J.subtype ∘ s) v = 0 := by
    apply hf
    rw [averageAlong_natural]
    exact hp.trans (map_zero f).symm
  rw [← mk_averageAlong ρ (J.subtype ∘ s),hpv,map_zero]

end CompactAveraging

end

section

open Set Representation
open TruthMines.Core.NumberTheory.Automorphic
open CompactAveraging


namespace SmoothAveraging

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]

/-- Twist by the inverse character; ordinary coinvariants are the twisted
Jacquet quotient. -/
def inverseCharacterTwist (ψ : G →* ℂˣ) (ρ : Representation ℂ G V) :
    Representation ℂ G V where
  toFun g := ((ψ g)⁻¹ : ℂˣ).val • ρ g
  map_one' := by simp
  map_mul' g h := by
    ext v
    rw [map_mul ψ,map_mul ρ,_root_.mul_inv_rev,Units.val_mul]
    simp only [LinearMap.smul_apply,Module.End.mul_apply,map_smul,smul_smul]

@[simp] theorem inverseCharacterTwist_apply (ψ : G →* ℂˣ) (ρ : Representation ℂ G V)
    (g : G) (v : V) : inverseCharacterTwist ψ ρ g v = ((ψ g)⁻¹ : ℂˣ).val • ρ g v := rfl

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem isSmooth_inverseCharacterTwist (ψ : G →* ℂˣ) (ρ : Representation ℂ G V)
    (hψ : IsOpen (ψ.ker : Set G)) (hρ : IsSmooth ρ) : IsSmooth (inverseCharacterTwist ψ ρ) := by
  intro v
  change IsOpen ((inverseCharacterTwist ψ ρ).stabilizer v : Set G)
  apply Subgroup.isOpen_of_mem_nhds (g := 1)
  have ho : IsOpen ((ψ.ker : Set G) ∩ (ρ.stabilizer v : Set G)) :=
    hψ.inter (hρ v)
  have ho1 : (1 : G) ∈ (ψ.ker : Set G) ∩ (ρ.stabilizer v : Set G) :=
    ⟨ψ.ker.one_mem,(ρ.stabilizer v).one_mem⟩
  refine Filter.mem_of_superset (ho.mem_nhds ho1) ?_
  rintro g ⟨hg,hr⟩
  change ψ g = 1 at hg
  change ρ g v = v at hr
  change inverseCharacterTwist ψ ρ g v = v
  simp [hg,hr]

/-- The adopted compact fixed-vector theorem applied to the span of
the actual compact orbit and its image in the ambient coinvariants. -/
theorem exists_compact_average (ρ : Representation ℂ G V) (hρ : IsSmooth ρ)
    (U : Subgroup G) (hU : IsCompact (U : Set G)) (v : V) :
    ∃ z : V,
      z ∈ Submodule.span ℂ (Set.range fun u : U => ρ u.val v) ∧
      Coinvariants.mk ρ z = Coinvariants.mk ρ v ∧
      ∀ u : U, ρ u.val z = z := by
  let _ : CompactSpace U := isCompact_iff_compactSpace.mp hU
  let S := Submodule.span ℂ (Set.range fun u : U => ρ u.val v)
  let τ : Representation ℂ U V := ρ.comp U.subtype
  have hstable (u : U) : S ≤ S.comap (τ u) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    change τ u (ρ a.val v) ∈ S
    apply Submodule.subset_span
    refine ⟨u*a,?_⟩
    change ρ (u.val*a.val) v = ρ u.val (ρ a.val v)
    rw [map_mul]
    rfl
  let τS := τ.subrepresentation S hstable
  have hτS : IsSmooth (G := U) (V := ↥S) τS := by
    intro z
    have he : {u : U | τS u z = z} = {u : U | ρ u.val z.val = z.val} := by
      ext u
      exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
    rw [he]
    exact (hρ z.val).preimage continuous_subtype_val
  let W := Coinvariants ρ
  let W0 : Representation ℂ U W := Representation.trivial ℂ U W
  let m : τS.IntertwiningMap W0 :=
    ⟨Coinvariants.mk ρ ∘ₗ S.subtype,fun u => LinearMap.ext fun z =>
      Coinvariants.mk_self_apply ρ u.val z.val⟩
  have hvS : v ∈ S := Submodule.subset_span ⟨1,by simp⟩
  let y : Representation.invariants (W0.comp (⊤ : Subgroup U).subtype) :=
    ⟨Coinvariants.mk ρ v,fun _ => rfl⟩
  have htop : IsCompact ((⊤ : Subgroup U) : Set U) := by
    simpa only [Subgroup.coe_top] using (isCompact_univ : IsCompact (Set.univ : Set U))
  obtain ⟨z,hz⟩ := exists_fixed_preimage (⊤ : Subgroup U) htop m hτS y ⟨v,hvS⟩ rfl
  have hm := congrArg Subtype.val hz
  rw [fixedVectorMap_apply_val] at hm
  refine ⟨z.val.val,z.val.property,hm,fun u => ?_⟩
  exact congrArg Subtype.val (z.property ⟨u,trivial⟩)


/-- The compact average preserves every linear functional invariant under
the chosen compact subgroup, even when it is not invariant under the
whole group. -/
theorem exists_compact_average_preserving_linear (ρ : Representation ℂ G V) (hρ : IsSmooth ρ)
    (U : Subgroup G) (hU : IsCompact (U : Set G)) (v : V) :
    ∃ z : V,
      z ∈ Submodule.span ℂ (Set.range fun u : U => ρ u.val v) ∧
      (∀ A : V →ₗ[ℂ] ℂ, (∀ u : U, ∀ x : V, A (ρ u.val x) = A x) → A z = A v) ∧
      ∀ u : U, ρ u.val z = z := by
  let _ : CompactSpace U := isCompact_iff_compactSpace.mp hU
  let τ : Representation ℂ U V := ρ.comp U.subtype
  have hτ : IsSmooth τ := fun z => (hρ z).preimage continuous_subtype_val
  have htop : IsCompact ((⊤ : Subgroup U) : Set U) := by
    simpa only [Subgroup.coe_top] using (isCompact_univ : IsCompact (Set.univ : Set U))
  obtain ⟨z,hspan,hmk,hfix⟩ := exists_compact_average τ hτ ⊤ htop v
  refine ⟨z,?_,?_,fun u => hfix ⟨u,trivial⟩⟩
  · apply (Submodule.span_mono ?_) hspan
    rintro _ ⟨u,rfl⟩
    exact ⟨u.val,rfl⟩
  · intro A hA
    have hτA (u : U) : A.comp (τ u) = A := LinearMap.ext (hA u)
    exact congrArg (Coinvariants.lift τ A hτA) hmk

end SmoothAveraging

end

end TruthMines.Core.NumberTheory.Automorphic.Whittaker
