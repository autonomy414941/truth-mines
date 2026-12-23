import CasselsH2InflationCochainInjectiveScratch
import CasselsH2QuotientFactorScratch
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

set_option autoImplicit false
noncomputable section

namespace CasselsNativeH2ExactRepresentationScratch

open CategoryTheory Rep groupCohomology
open CasselsH2DescentCochainScratch CasselsH2MixedGaugeScratch
open CasselsH2QuotientFactorScratch CasselsH2InflationCochainInjectiveScratch

variable {G : Type} [Group G]

@[instance_reducible]
private def repAction (R : Rep ℤ G) : DistribMulAction G R where
  smul g a := R.ρ g a
  one_smul a := by change R.ρ 1 a = a; rw [map_one,Module.End.one_apply]
  mul_smul g h a := by change R.ρ (g*h) a = R.ρ g (R.ρ h a); rw [map_mul,Module.End.mul_apply]
  smul_zero g := map_zero _
  smul_add g a b := map_add _ _ _

/-- Native degree-two inflation–restriction with the ordinary pinned
invariant representation. The actual H¹ restriction target suffices,
so this can be applied directly to arithmetic idèle-class modules. -/
theorem H2InfRes_injective_exact (R : Rep ℤ G) (N : Subgroup G) [N.Normal]
    (h1 : Subsingleton (H1 (res N.subtype R))) :
    Function.Injective (HInfRes R N 2).f ∧
      Function.Exact (HInfRes R N 2).f (HInfRes R N 2).g := by
  let : DistribMulAction G R := repAction R
  let S := HInfRes R N 2
  let Q := R.quotientToInvariants N
  let B := res N.subtype R
  let f := QuotientGroup.mk' N
  let i : res f Q ⟶ R :=
    ConcreteCategory.ofHom (C := Rep ℤ G) (R.ρ.quotientToInvariants_lift N)
  have h90 (d : N → R) (hd : IsCocycle₁ d) : IsCoboundary₁ d := by
    let D : cocycles₁ B := ⟨d,(mem_cocycles₁_iff _).2 hd⟩
    obtain ⟨a,ha⟩ := (H1π_eq_zero_iff D).1 (h1.elim (H1π B D) 0)
    exact ⟨a,fun g => congrFun ha g⟩
  have hKer (x : H2 Q) (hx : S.f x = 0) : x = 0 := by
    revert hx
    refine H2_induction_on x fun d hz => ?_
    let z := mapCocycles₂ f i d
    have hz0 : H2π R z = 0 := (H2π_comp_map_apply f i d).symm.trans hz
    obtain ⟨b,hb⟩ := (H2π_eq_zero_iff z).1 hz0
    let c (p : (G ⧸ N) × (G ⧸ N)) : R := (show Q from d p).val
    have hFix (n : N) (u v : G ⧸ N) : n.val • c (u,v) = c (u,v) :=
      (show Q from d (u,v)).prop n
    have hδ (g h : G) : delta b (g,h) = c (f g,f h) := congrFun hb (g,h)
    obtain ⟨w,hw,hwδ⟩ := descend_coboundary_witness N c hFix b hδ h90
    let w₀ (q : G ⧸ N) : Q := ⟨w q,fun n => hw n q⟩
    apply (H2π_eq_zero_iff d).2
    refine ⟨w₀,funext fun ⟨s,t⟩ => ?_⟩
    obtain ⟨s,rfl⟩ := QuotientGroup.mk'_surjective N s
    obtain ⟨t,rfl⟩ := QuotientGroup.mk'_surjective N t
    apply Subtype.ext
    change s • w (f t) - w (f s*f t) + w (f s) = c (f s,f t)
    rw [← f.map_mul]
    exact hwδ s t
  have hLift (x : H2 R) (hx : S.g x = 0) : ∃ y : H2 Q, S.f y = x := by
    revert hx
    refine H2_induction_on x fun c hz => ?_
    let cN := mapCocycles₂ N.subtype (𝟙 B) c
    have hz0 : H2π B cN = 0 :=
      (H2π_comp_map_apply N.subtype (𝟙 B) c).symm.trans hz
    obtain ⟨b,hb⟩ := (H2π_eq_zero_iff cN).1 hz0
    let c₀ : G × G → R := c
    have hC : IsCocycle₂ c₀ := (mem_cocycles₂_iff _).1 c.prop
    have hNN : IsCoboundary₂ (fun p : N × N => c₀ (p.1.val,p.2.val)) :=
      ⟨b,fun u v => congrFun hb (u,v)⟩
    obtain ⟨w,d,hd,hD,hdc⟩ := relative_H2_kernel_at_cochain N c₀ hC hNN h90
    let d₀ (p : (G ⧸ N) × (G ⧸ N)) : Q := ⟨d p,fun n => hD n p.1 p.2⟩
    let D : cocycles₂ Q := ⟨d₀,(mem_cocycles₂_iff _).2 fun s t u => by
      obtain ⟨s,rfl⟩ := QuotientGroup.mk'_surjective N s
      obtain ⟨t,rfl⟩ := QuotientGroup.mk'_surjective N t
      obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective N u
      apply Subtype.ext
      exact hdc s t u⟩
    let z := mapCocycles₂ f i D
    have hq : H2π R c = H2π R z := by
      apply (H2π_eq_iff c z).2
      refine ⟨w,funext fun ⟨s,t⟩ => ?_⟩
      change delta w (s,t) = c₀ (s,t) - d (f s,f t)
      rw [hd]
      change delta w (s,t) = c₀ (s,t) - (c₀ (s,t) - delta w (s,t))
      abel
    exact ⟨H2π Q D,(H2π_comp_map_apply f i D).trans hq.symm⟩
  change Function.Injective S.f ∧ Function.Exact S.f S.g
  refine ⟨fun a b hab => sub_eq_zero.mp (hKer (a-b) ?_),?_⟩
  · rw [map_sub,hab,sub_self]
  · intro x
    refine ⟨hLift x,?_⟩
    rintro ⟨y,rfl⟩
    exact congrArg (fun k : S.X₁ ⟶ S.X₃ => k y) S.zero

#print axioms H2InfRes_injective_exact

end CasselsNativeH2ExactRepresentationScratch
