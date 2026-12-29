/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ClosedSubgroupRetract
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.FiniteInflation
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.NormalConjugation

@[expose] public noncomputable section

open CategoryTheory TopRep ContRepresentation groupCohomology Topology Filter Set
open _root_.ContinuousCohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
open NormalConjugation

set_option backward.isDefEq.respectTransparency false

private theorem locallyConstant_curry_compact {X Y A : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    (F : X × Y → A) (hF : IsLocallyConstant F) :
    IsLocallyConstant (fun x : X => fun y : Y => F (x,y)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x₀
  let f : Y × X → A := fun p => F (p.2,p.1)
  let g : Y × X → A := fun p => F (x₀,p.1)
  have hf : IsLocallyConstant f :=
    hF.comp_continuous (continuous_snd.prodMk continuous_fst)
  have hg : IsLocallyConstant g :=
    hF.comp_continuous (continuous_const.prodMk continuous_fst)
  let U : Set (Y × X) := {p | f p = g p}
  have hU : IsOpen U := by
    rw [show U = ⋃ a : A, {p : Y × X | f p = a} ∩ {p : Y × X | g p = a} from by
      ext p
      constructor
      · intro h
        exact mem_iUnion.mpr ⟨g p,⟨h,rfl⟩⟩
      · intro h
        obtain ⟨a,ha⟩ := mem_iUnion.mp h
        exact ha.1.trans ha.2.symm]
    exact isOpen_iUnion fun a => (hf.isOpen_fiber a).inter (hg.isOpen_fiber a)
  have hTube : U ∈ (𝓝ˢ (univ : Set Y)) ×ˢ 𝓝 x₀ :=
    isCompact_univ.mem_nhdsSet_prod_of_forall fun y _ => by
      rw [← nhds_prod_eq]
      exact hU.mem_nhds (show (y,x₀) ∈ U from rfl)
  obtain ⟨V,hV,W,hW,hVW⟩ := Filter.mem_prod_iff.mp hTube
  filter_upwards [hW] with x hx
  funext y
  exact hVW (show (y,x) ∈ V ×ˢ W from
    ⟨subset_of_mem_nhdsSet hV (mem_univ y),hx⟩)

section ContinuousExtensions
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [ZeroDimensionalSpace G]
    (N : Subgroup G) [N.Normal] [hN : IsClosed (N : Set G)]
    (A : Rep.{0,0,0} ℤ G)
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))

local instance : CompactSpace N := isCompact_iff_compactSpace.mp hN.isCompact

def conjugationDefect (z : N → A) (g : G) (n : N) : A :=
  A.ρ g (z (conjGroupHom N g n)) - z n

include hA hN

omit [T2Space G] [ZeroDimensionalSpace G] in
private theorem defect_locallyConstant (z : N → A)
    (hz : IsLocallyConstant z) :
    IsLocallyConstant (fun g => conjugationDefect N A z g) := by
  refine locallyConstant_curry_compact (fun p : G × N => conjugationDefect N A z p.1 p.2) ?_
  let t : G × N → N := fun p => conjGroupHom N p.1 p.2
  have ht : Continuous t := by
    apply continuous_induced_rng.2
    rw [show ((Subtype.val : N → G) ∘ t) =
      (fun p : G × N => p.1⁻¹*p.2.val*p.1) from
      funext fun p => conjGroupHom_coe N p.1 p.2]
    fun_prop
  have hz' := hz.comp_continuous ht
  have hu : IsLocallyConstant (fun p : G × N => A.ρ p.1 (z (t p))) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro p
    have h₁ := hz'.eventually_eq p
    have h₂ := ((hA (z (t p))).comp_continuous continuous_fst).eventually_eq p
    filter_upwards [h₁,h₂] with q hq hr
    change z (t q) = z (t p) at hq
    change A.ρ q.1 (z (t p)) = A.ρ p.1 (z (t p)) at hr
    rw [hq,hr]
  exact hu.sub (hz.comp_continuous continuous_snd)


omit [T2Space G] [ZeroDimensionalSpace G] in
/-- The orbit maps of the ordinary conjugation action on native H¹
are locally constant. In conjunction with quotient-coset invariance,
this proves continuity for the quotient action. -/
theorem nativeConjMap_locallyConstant
    (x : nativeH1 (Rep.res N.subtype A)) :
    IsLocallyConstant (fun g : G => nativeConjMap A N g x) := by
  let hAN := restricted_orbit_locallyConstant A N hA
  obtain ⟨z,hz,hclass⟩ := (mem_continuousClasses_iff _ _).mp
    (discreteH1Comparison _ hAN x).prop
  have hdef := defect_locallyConstant N A hA z hz
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g₀
  filter_upwards [hdef.eventually_eq g₀] with g hg
  apply (discreteH1Comparison _ hAN).injective
  apply Subtype.ext
  have hm (u : G) : discreteH1Comparison _ hAN (nativeConjMap A N u x) =
      mapContinuous (conjGroupHom N u : N →* N) (conjGroupHom N u).continuous_toFun
        (conjCoeffHom A N u) (discreteH1Comparison _ hAN x) :=
    discreteH1Comparison_map (conjGroupHom N u) (conjCoeffHom A N u) hAN hAN x
  rw [hm g,hm g₀]
  change (groupCohomology.map (conjGroupHom N g : N →* N) (conjCoeffHom A N g) 1)
      (discreteH1Comparison _ hAN x).val =
    (groupCohomology.map (conjGroupHom N g₀ : N →* N) (conjCoeffHom A N g₀) 1)
      (discreteH1Comparison _ hAN x).val
  rw [← hclass,H1π_comp_map_apply,H1π_comp_map_apply]
  congr 1
  ext n
  have hh := congrFun hg n
  change A.ρ g (z (conjGroupHom N g n))-z n =
    A.ρ g₀ (z (conjGroupHom N g₀ n))-z n at hh
  change A.ρ g (z (conjGroupHom N g n)) = A.ρ g₀ (z (conjGroupHom N g₀ n))
  calc
    _ = (A.ρ g (z (conjGroupHom N g n))-z n)+z n := (sub_add_cancel _ _).symm
    _ = _ := by rw [hh,sub_add_cancel]

omit [T2Space G] [ZeroDimensionalSpace G] in
/-- In particular, each orbit map descends to a locally constant
function on the genuine quotient topology. -/
theorem exists_nativeConjMap_quotientOrbit
    (x : nativeH1 (Rep.res N.subtype A)) :
    ∃ f : G ⧸ N → nativeH1 (Rep.res N.subtype A),
      IsLocallyConstant f ∧ ∀ g : G, f (QuotientGroup.mk g) = nativeConjMap A N g x := by
  let f : G ⧸ N → nativeH1 (Rep.res N.subtype A) :=
    Quotient.lift (fun g : G => nativeConjMap A N g x)
      (fun g h e => nativeConjMap_eq_of_quotient_eq A hA N g h (Quotient.sound e) x)
  have h : IsLocallyConstant (f ∘ (QuotientGroup.mk : G → G ⧸ N)) :=
    nativeConjMap_locallyConstant N A hA x
  refine ⟨f,?_,fun _ => rfl⟩
  intro S
  exact (QuotientGroup.isQuotientMap_mk N).isOpen_preimage.1 (h S)

omit [T2Space G] [ZeroDimensionalSpace G] in
private theorem defect_witness_locallyConstant (z : N → A)
    (hz : IsLocallyConstant z)
    (hfix : ∀ g : G, ∃ a : A, ∀ n : N,
      conjugationDefect N A z g n = A.ρ n.val a - a) :
    ∃ b : G → A, IsLocallyConstant b ∧ b 1 = 0 ∧
      ∀ g n, conjugationDefect N A z g n = A.ρ n.val (b g) - b g := by
  classical
  let f := conjugationDefect N A z
  have hf := defect_locallyConstant N A hA z hz
  let D := Set.range f
  have hex (v : D) : ∃ a : A, ∀ n, v.val n = A.ρ n.val a - a := by
    obtain ⟨g,hg⟩ := v.prop
    obtain ⟨a,ha⟩ := hfix g
    exact ⟨a,fun n => (congrFun hg n).symm.trans (ha n)⟩
  let b₀ : D → A := fun v =>
    if ∀ n, v.val n = 0 then 0 else (hex v).choose
  have hb₀ (v : D) (n : N) : v.val n = A.ρ n.val (b₀ v) - b₀ v := by
    dsimp [b₀]
    split_ifs with h
    · simp [h n]
    · exact (hex v).choose_spec n
  let u : G → D := fun g => ⟨f g,Set.mem_range_self g⟩
  let b := b₀ ∘ u
  have hu : IsLocallyConstant u :=
    IsLocallyConstant.desc _ Subtype.val hf Subtype.val_injective
  refine ⟨b,hu.comp b₀,?_,fun g n => hb₀ (u g) n⟩
  change b₀ (u 1) = 0
  apply ite_eq_left
  intro n
  change A.ρ (1:G) (z (conjGroupHom N 1 n)) - z n = 0
  rw [conjGroupHom_one,map_one,Module.End.one_apply,sub_self]

variable (z : groupCohomology.cocycles₁ (Rep.res N.subtype A))
  (hz : IsLocallyConstant (z : N → A))

include hz in
/-- Shape of the extending cochain; the elliptic-control mixed
identities are generalized to the actual continuous quotient section. -/
theorem exists_mixed_extension
    (hfix : ∀ g : G, ∃ a : A, ∀ n : N,
      conjugationDefect N A z g n = A.ρ n.val a - a) :
    ∃ y : G → A, IsLocallyConstant y ∧
      (∀ n : N, y n.val = z n) ∧
      (∀ (n : N) g, y (n.val*g) = A.ρ n.val (y g) + z n) ∧
      (∀ g (n : N), y (g*n.val) = A.ρ g (z n) + y g) := by
  classical
  obtain ⟨b,hb,hb1,hbdef⟩ := defect_witness_locallyConstant N A hA z hz hfix
  obtain ⟨s,hs,hs1⟩ := exists_closed_subgroup_quotient_section N hN
  let π : G → G ⧸ N := QuotientGroup.mk
  have hπs (q : G ⧸ N) : π (s q) = q := hs q
  let t : G → N := fun g => ⟨g*(s (π g))⁻¹, by
    apply (QuotientGroup.eq_one_iff _).mp
    change (QuotientGroup.mk' N) (g*(s (π g))⁻¹) = 1
    rw [map_mul,map_inv]
    change π g * (π (s (π g)))⁻¹ = 1
    rw [hπs,mul_inv_cancel]⟩
  have ht (g : G) : (t g).val * s (π g) = g := by
    dsimp [t]; group
  have hπn (n : N) : π n.val = 1 := (QuotientGroup.eq_one_iff _).mpr n.prop
  have htn (n : N) : t n.val = n := by
    apply Subtype.ext
    change n.val*(s (π n.val))⁻¹ = n.val
    rw [hπn,show s 1 = 1 from hs1,inv_one,mul_one]
  have hts (q : G ⧸ N) : t (s q) = 1 := by
    apply Subtype.ext
    change s q*(s (π (s q)))⁻¹ = 1
    rw [hπs,mul_inv_cancel]
  have hπng (n : N) (g : G) : π (n.val*g) = π g := by
    change (QuotientGroup.mk' N) (n.val*g) = _
    rw [map_mul,show (QuotientGroup.mk' N) n.val = 1 from hπn n,one_mul]
    rfl
  have htng (n : N) (g : G) : t (n.val*g) = n*t g := by
    apply Subtype.ext
    change (n.val*g)*(s (π (n.val*g)))⁻¹ = n.val*(g*(s (π g))⁻¹)
    rw [hπng,mul_assoc]
  have htc : Continuous t :=
    Continuous.subtype_mk (continuous_id.mul
      ((s.continuous.comp QuotientGroup.continuous_mk).inv)) _
  let y : G → A := fun g => A.ρ (t g).val (b (s (π g))) + z (t g)
  have hyc : IsLocallyConstant y := by
    have hbc : IsLocallyConstant (fun g => b (s (π g))) :=
      hb.comp_continuous (s.continuous.comp QuotientGroup.continuous_mk)
    have hr : IsLocallyConstant (fun g => A.ρ (t g).val (b (s (π g)))) := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro g₀
      have h₁ := hbc.eventually_eq g₀
      have h₂ := ((hA (b (s (π g₀)))).comp_continuous
        (continuous_subtype_val.comp htc)).eventually_eq g₀
      filter_upwards [h₁,h₂] with g h₁ h₂
      change A.ρ (t g).val (b (s (π g₀))) = A.ρ (t g₀).val (b (s (π g₀))) at h₂
      rw [h₁,h₂]
    exact hr.add (hz.comp_continuous htc)
  have hyn (n : N) : y n.val = z n := by
    dsimp [y]
    rw [hπn,show s 1 = 1 from hs1,hb1,map_zero,htn,zero_add]
  have hys (q : G ⧸ N) : y (s q) = b (s q) := by
    dsimp [y]
    rw [hπs,hts]
    change A.ρ (1:G) (b (s q)) + z (1 : N) = b (s q)
    have hz1 : z (1 : N) = 0 := groupCohomology.cocycles₁_map_one z
    rw [map_one,Module.End.one_apply,hz1,add_zero]
  have hyL (n : N) (g : G) : y (n.val*g) = A.ρ n.val (y g) + z n := by
    dsimp [y]
    rw [htng,hπng,(mem_cocycles₁_iff z).mp z.prop n (t g)]
    change A.ρ (n.val*(t g).val) (b (s (π g))) +
      (A.ρ n.val (z (t g)) + z n) = _
    rw [map_mul,Module.End.mul_apply,map_add]
    abel
  have hyRsec (q : G ⧸ N) (n : N) :
      y (s q*n.val) = A.ρ (s q) (z n) + y (s q) := by
    let n' : N := ⟨s q*n.val*(s q)⁻¹, by
      simpa using ‹N.Normal›.conj_mem n.val n.prop (s q)⟩
    have hsn : s q*n.val = n'.val*s q := by dsimp [n']; group
    rw [hsn,hyL,hys]
    have hb' := hbdef (s q) n'
    have hconj : conjGroupHom N (s q) n' = n := by
      apply Subtype.ext
      rw [conjGroupHom_coe]
      dsimp [n']; group
    change A.ρ (s q) (z (conjGroupHom N (s q) n')) - z n' =
      A.ρ n'.val (b (s q)) - b (s q) at hb'
    rw [hconj] at hb'
    calc
      A.ρ n'.val (b (s q)) + z n' =
          (A.ρ n'.val (b (s q)) - b (s q)) + (z n' + b (s q)) := by abel
      _ = (A.ρ (s q) (z n) - z n') + (z n' + b (s q)) := by rw [← hb']
      _ = _ := by abel
  have hyR (g : G) (n : N) : y (g*n.val) = A.ρ g (z n) + y g := by
    let q := π g
    have hg := ht g
    calc
      y (g*n.val) = y ((t g).val*(s q*n.val)) := by rw [← mul_assoc,hg]
      _ = A.ρ (t g).val (y (s q*n.val)) + z (t g) := hyL _ _
      _ = A.ρ (t g).val (A.ρ (s q) (z n) + y (s q)) + z (t g) := by rw [hyRsec]
      _ = A.ρ g (z n) + y g := by
        rw [map_add,add_assoc,← Module.End.mul_apply,← map_mul,hg,← hyL,hg]
  exact ⟨y,hyc,hyn,hyL,hyR⟩


/-- The actual quotient residual is locally constant because the
projection has the already-proved continuous section. All algebraic
factorization is reused from CochainDescent and QuotientDescent. -/
theorem mixed_residual_native (y : G → A)
    (hy : IsLocallyConstant y)
    (hL : ∀ (n : N) g,
      A.ρ n.val (y g) - y (n.val*g) + y n.val = 0)
    (hR : ∀ g (n : N),
      A.ρ g (y n.val) - y (g*n.val) + y g = 0) :
    ∃ d : (G ⧸ N) × (G ⧸ N) → A.quotientToInvariants N,
      IsLocallyConstant d ∧
      (∀ g h, (d (QuotientGroup.mk g,QuotientGroup.mk h)).val =
        A.ρ g (y h) - y (g*h) + y g) ∧
      (∀ g h k, (A.quotientToInvariants N).ρ g (d (h,k)) -
        d (g*h,k) + d (g,h*k) - d (g,h) = 0) := by
  classical
  let _ : DistribMulAction G A := DistribMulAction.compHom A A.ρ
  let c := CochainDescent.delta y
  have hc := CochainDescent.delta_isCocycle (G := G) (A := A) y
  have hLc : IsLocallyConstant c := by
    have hρ : IsLocallyConstant (fun p : G × G => A.ρ p.1 (y p.2)) := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro p
      have h₁ := (hy.comp_continuous continuous_snd).eventually_eq p
      have h₂ := ((hA (y p.2)).comp_continuous continuous_fst).eventually_eq p
      filter_upwards [h₁,h₂] with q h₁ h₂
      change y q.2 = y p.2 at h₁
      change A.ρ q.1 (y p.2) = A.ρ p.1 (y p.2) at h₂
      rw [h₁,h₂]
    exact (hρ.sub (hy.comp_continuous continuous_mul)).add
      (hy.comp_continuous continuous_fst)
  obtain ⟨d,hd,hfix,hcoc⟩ :=
    QuotientDescent.mixed_zero_quotient_factor N c hc hL hR
  let D : (G ⧸ N) × (G ⧸ N) → A.quotientToInvariants N :=
    fun q => ⟨d q,fun n => hfix n q.1 q.2⟩
  obtain ⟨s,hs,hs1⟩ := exists_closed_subgroup_quotient_section N hN
  have hdLc : IsLocallyConstant d := by
    have h : d = fun p => c (s p.1,s p.2) := by
      funext p
      have e := hd (s p.1) (s p.2)
      rw [show MixedGauge.quotientMap N (s p.1) = p.1 from hs p.1,
        show MixedGauge.quotientMap N (s p.2) = p.2 from hs p.2] at e
      exact e
    rw [h]
    exact hLc.comp_continuous
      ((s.continuous.comp continuous_fst).prodMk
        (s.continuous.comp continuous_snd))
  have hD : IsLocallyConstant D :=
    IsLocallyConstant.desc _ Subtype.val hdLc Subtype.val_injective
  refine ⟨D,hD,hd,?_⟩
  intro g h k
  induction g using Quotient.inductionOn with
  | _ g =>
    induction h using Quotient.inductionOn with
    | _ h =>
      induction k using Quotient.inductionOn with
      | _ k =>
        apply Subtype.ext
        have e := hcoc g h k
        change A.ρ g (d (QuotientGroup.mk h,QuotientGroup.mk k)) -
          d (QuotientGroup.mk g*QuotientGroup.mk h,QuotientGroup.mk k) +
          d (QuotientGroup.mk g,QuotientGroup.mk h*QuotientGroup.mk k) -
          d (QuotientGroup.mk g,QuotientGroup.mk h) = 0
        calc
          _ = (A.ρ g (d (QuotientGroup.mk h,QuotientGroup.mk k)) +
            d (QuotientGroup.mk g,QuotientGroup.mk h*QuotientGroup.mk k)) -
            (d (QuotientGroup.mk g*QuotientGroup.mk h,QuotientGroup.mk k) +
              d (QuotientGroup.mk g,QuotientGroup.mk h)) := by abel
          _ = 0 := sub_eq_zero.mpr e.symm



end ContinuousExtensions


end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
