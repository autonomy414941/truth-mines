/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ContinuousTransgressionExtension
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ContinuousTwoNaturality
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.QuotientDerivedInvariants

/-!
# The continuous five-term inflation–restriction sequence

Reference: Neukirch–Schmidt–Wingberg, Cohomology of Number Fields,
second edition, I §6, Proposition 1.6.6 (transgression) and the first
sequence of Proposition 1.6.7 (five-term exactness). The connecting map
is the cohomology class of the descending coboundary, with the positive
coboundary convention; all terms are the native continuous cohomology
objects. The normal subgroup can be any closed normal subgroup, not
necessarily open.
-/

@[expose] public noncomputable section

open CategoryTheory TopRep ContRepresentation groupCohomology Topology Filter Set
open _root_.ContinuousCohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
open NormalConjugation

set_option backward.isDefEq.respectTransparency false

open ContinuousCocycles ContinuousBoundaries ContinuousClassAdd
open ContinuousCoboundaryConverse ContinuousRepresentability

section NativeInflationDegreeTwo

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (A : Rep.{0,0,0} ℤ G) (N : Subgroup G) [N.Normal]

/-- Degree-two inflation is the native continuous cohomology map along the
quotient projection and the genuine inclusion of invariant coefficients,
provided by the existing quotient-invariants adjunction counit. -/
def nativeInflationTwo :
    continuousCohomology (k := ℤ) (G := G ⧸ N) 2 (discreteTopRep (A.quotientToInvariants N)) ⟶
      continuousCohomology (k := ℤ) (G := G) 2 (discreteTopRep A) :=
  _root_.ContinuousCohomology.map (k := ℤ) (G := G ⧸ N) (H := G)
    ⟨QuotientGroup.mk' N,QuotientGroup.continuous_mk⟩
    (discreteTopHom ((quotientInvariantsAdjunction (k := ℤ) N).counit.app A)) 2

end NativeInflationDegreeTwo

section Normalize
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] (A : Rep.{0,0,0} ℤ G)
    (ho : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))

/-- Every existing native continuous H² class admits a normalized
representative; subtraction is by a literal locally constant primitive. -/
private theorem normalized_nativeTwoClass
    (x : continuousCohomology 2 (discreteTopRep A)) :
    ∃ (r : G → G → A) (hr : IsLocallyConstant (fun p : G × G => r p.1 p.2))
      (hc : ∀ g h k, A.ρ g (r h k) - r (g*h) k + r g (h*k) - r g h = 0),
      (∀ g, r 1 g = 0 ∧ r g 1 = 0) ∧
      nativeTwoClass (discreteTopRep A) r hr ho hc = x := by
  obtain ⟨r₀,hr₀,hc₀,hx₀⟩ := nativeTwoClass_surjective (discreteTopRep A) ho x
  let r : G → G → A := r₀
  have hr : IsLocallyConstant (fun p : G × G => r p.1 p.2) := hr₀
  have hc (g h k : G) : A.ρ g (r h k) - r (g*h) k + r g (h*k) - r g h = 0 :=
    hc₀ g h k
  have hx : nativeTwoClass (discreteTopRep A) r hr ho hc = x := hx₀
  let c : A := r 1 1
  have hL (g : G) : r 1 g = c := by
    have e := hc 1 1 g
    dsimp [c]
    simpa only [one_mul,map_one,Module.End.one_apply,sub_self,zero_add,sub_eq_zero] using e
  have hR (g : G) : r g 1 = A.ρ g c := by
    have e := hc g 1 1
    simp only [mul_one,sub_add_cancel] at e
    exact (sub_eq_zero.mp e).symm
  let d : G → G → A := fun g _ => A.ρ g c
  have hd : IsLocallyConstant (fun p : G × G => d p.1 p.2) :=
    (ho c).comp_continuous continuous_fst
  have hdδ (g h k : G) : A.ρ g (d h k) - d (g*h) k + d g (h*k) - d g h = 0 := by
    dsimp [d]
    rw [map_mul,Module.End.mul_apply]
    abel
  have hd0 := nativeTwoClass_eq_zero_of_primitive (discreteTopRep A) d hd ho hdδ
    (fun _ => c) (IsLocallyConstant.const c) (fun g h => by
      change A.ρ g c - c + c = A.ρ g c
      exact sub_add_cancel _ _)
  let s : G → G → A := fun g h => r g h-d g h
  have hsc : IsLocallyConstant (fun p : G × G => s p.1 p.2) := by
    change IsLocallyConstant ((fun p : G × G => r p.1 p.2) - fun p => d p.1 p.2)
    exact hr.sub hd
  have hsδ (g h k : G) : A.ρ g (s h k) - s (g*h) k + s g (h*k) - s g h = 0 := by
    dsimp [s]
    rw [map_sub]
    calc
      _ = (A.ρ g (r h k) - r (g*h) k + r g (h*k) - r g h) -
        (A.ρ g (d h k) - d (g*h) k + d g (h*k) - d g h) := by abel
      _ = 0 := by rw [hc g h k,hdδ g h k,sub_zero]
  have hadd := nativeTwoClass_of_add (discreteTopRep A) s d r
    hsc hd hr ho hsδ hdδ hc (fun g h => by
      change r g h = r g h - d g h + d g h
      exact (sub_add_cancel _ _).symm)
  refine ⟨s,hsc,hsδ,fun g => ⟨?_,?_⟩,?_⟩
  · dsimp [s,d]; rw [hL,map_one,Module.End.one_apply,sub_self]
  · dsimp [s,d]; rw [hR,sub_self]
  · rw [hd0,add_zero] at hadd
    exact hadd.symm.trans hx

end Normalize

section NativeTransgressionData
open groupCohomology
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [ZeroDimensionalSpace G]
    (N : Subgroup G) [N.Normal] [hN : IsClosed (N : Set G)]
    (A : Rep.{0,0,0} ℤ G)
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))

include hA hN

namespace NativeTransgressionConstruction

abbrev representsNativeH1 (x : nativeRestrictionInvariants A N)
    (z : cocycles₁ (Rep.res N.subtype A)) :=
  H1π _ z =
    (discreteH1Comparison _ (restricted_orbit_locallyConstant A N hA) x.val).val

omit [CompactSpace G] [T2Space G] [ZeroDimensionalSpace G] hN in
private theorem representative_has_defect (x : nativeRestrictionInvariants A N)
    (z : cocycles₁ (Rep.res N.subtype A)) (hc : representsNativeH1 N A hA x z)
    (g : G) :
    ∃ a : A, ∀ n : N,
      conjugationDefect N A z g n = A.ρ n.val a - a := by
  let hAN := restricted_orbit_locallyConstant A N hA
  have hm : discreteH1Comparison _ hAN (nativeConjMap A N g x.val) =
      mapContinuous (conjGroupHom N g : N →* N) (conjGroupHom N g).continuous_toFun
        (conjCoeffHom A N g) (discreteH1Comparison _ hAN x.val) :=
    discreteH1Comparison_map (conjGroupHom N g) (conjCoeffHom A N g) hAN hAN x.val
  rw [x.prop g] at hm
  have hm' := congrArg Subtype.val hm
  have heq : (groupCohomology.map (conjGroupHom N g : N →* N)
      (conjCoeffHom A N g) 1) (H1π _ z) = H1π _ z := by
    unfold representsNativeH1 at hc
    rw [hc]
    exact hm'.symm
  rw [H1π_comp_map_apply,H1π_eq_iff] at heq
  obtain ⟨a,ha⟩ := heq
  refine ⟨a,fun n => ?_⟩
  exact (congrFun ha n).symm

/-- Every locally constant representative of an invariant first-cohomology
class extends to a locally constant cochain with descending coboundary.
The mixed identities certify compatibility with both coset coordinates. -/
theorem exists_nativeTransgression_extension
    (x : nativeRestrictionInvariants A N)
    (z : cocycles₁ (Rep.res N.subtype A)) (hz : IsLocallyConstant (z : N → A))
    (hclass : H1π _ z =
      (discreteH1Comparison _ (restricted_orbit_locallyConstant A N hA) x.val).val) :
    ∃ (y : G → A) (d : (G ⧸ N) × (G ⧸ N) → A.quotientToInvariants N),
      IsLocallyConstant y ∧ (∀ n : N, y n.val = z n) ∧
      (∀ (n : N) g, y (n.val*g) = A.ρ n.val (y g) + z n) ∧
      (∀ g (n : N), y (g*n.val) = A.ρ g (z n) + y g) ∧
      IsLocallyConstant d ∧
      (∀ g h, (d (QuotientGroup.mk g,QuotientGroup.mk h)).val =
        A.ρ g (y h) - y (g*h) + y g) ∧
      (∀ g h k, (A.quotientToInvariants N).ρ g (d (h,k)) -
        d (g*h,k) + d (g,h*k) - d (g,h) = 0) := by
  obtain ⟨y,hy,hNres,hL,hR⟩ := exists_mixed_extension N A hA z hz
    (representative_has_defect N A hA x z hclass)
  have hLzero (n : N) (g : G) : A.ρ n.val (y g) - y (n.val*g) + y n.val = 0 := by
    rw [hL,hNres]; abel
  have hRzero (g : G) (n : N) : A.ρ g (y n.val) - y (g*n.val) + y g = 0 := by
    rw [hR,hNres]; abel
  obtain ⟨d,hd,hfact,hcoc⟩ := mixed_residual_native N A hA y hy hLzero hRzero
  exact ⟨y,d,hy,hNres,hL,hR,hd,hfact,hcoc⟩

private theorem exists_transgression_data (x : nativeRestrictionInvariants A N) :
    ∃ (z : cocycles₁ (Rep.res N.subtype A)) (y : G → A)
      (d : (G ⧸ N) × (G ⧸ N) → A.quotientToInvariants N),
      IsLocallyConstant z ∧ representsNativeH1 N A hA x z ∧
      IsLocallyConstant y ∧ (∀ n : N, y n.val = z n) ∧
      (∀ (n : N) g, y (n.val*g) = A.ρ n.val (y g) + z n) ∧
      (∀ g (n : N), y (g*n.val) = A.ρ g (z n) + y g) ∧
      IsLocallyConstant d ∧
      (∀ g h, (d (QuotientGroup.mk g,QuotientGroup.mk h)).val =
        A.ρ g (y h) - y (g*h) + y g) ∧
      (∀ g h k, (A.quotientToInvariants N).ρ g (d (h,k)) -
        d (g*h,k) + d (g,h*k) - d (g,h) = 0) := by
  let hAN := restricted_orbit_locallyConstant A N hA
  obtain ⟨z,hz,hclass⟩ := (mem_continuousClasses_iff _ _).mp
    (discreteH1Comparison _ hAN x.val).prop
  obtain ⟨y,d,hy,hNres,hL,hR,hd,hfact,hcoc⟩ :=
    exists_nativeTransgression_extension N A hA x z hz hclass
  exact ⟨z,y,d,hz,hclass,hy,hNres,hL,hR,hd,hfact,hcoc⟩


/-- A difference of two extending cochains descends to a quotient
primitive when their restrictions represent the same H¹ class. -/
private theorem residual_difference_primitive
    (z z' : cocycles₁ (Rep.res N.subtype A))
    (y y' : G → A) (hy : IsLocallyConstant y) (hy' : IsLocallyConstant y')
    (_hyN : ∀ n : N, y n.val = z n) (_hyN' : ∀ n : N, y' n.val = z' n)
    (hyL : ∀ (n : N) g, y (n.val*g) = A.ρ n.val (y g) + z n)
    (hyL' : ∀ (n : N) g, y' (n.val*g) = A.ρ n.val (y' g) + z' n)
    (hyR : ∀ g (n : N), y (g*n.val) = A.ρ g (z n) + y g)
    (hyR' : ∀ g (n : N), y' (g*n.val) = A.ρ g (z' n) + y' g)
    (hclass : H1π _ z = H1π _ z')
    (d e : (G ⧸ N) × (G ⧸ N) → A.quotientToInvariants N)
    (hd : ∀ g h, (d (QuotientGroup.mk g,QuotientGroup.mk h)).val =
      A.ρ g (y h) - y (g*h) + y g)
    (he : ∀ g h, (e (QuotientGroup.mk g,QuotientGroup.mk h)).val =
      A.ρ g (y' h) - y' (g*h) + y' g) :
    ∃ u : G ⧸ N → A.quotientToInvariants N, IsLocallyConstant u ∧
      ∀ q r, (A.quotientToInvariants N).ρ q (u r) - u (q*r) + u q =
        d (q,r)-e (q,r) := by
  classical
  obtain ⟨a,ha⟩ := (H1π_eq_iff z z').mp hclass
  have ha' (n : N) : z n-z' n = A.ρ n.val a-a := (congrFun ha n).symm
  let w : G → A := fun g => y g-y' g-(A.ρ g a-a)
  have hwLC : IsLocallyConstant w := (hy.sub hy').sub
    ((hA a).sub (IsLocallyConstant.const a))
  have hwL (n : N) (g : G) : w (n.val*g) = A.ρ n.val (w g) := by
    dsimp [w]
    rw [hyL,hyL']
    simp only [map_mul,Module.End.mul_apply,map_sub]
    calc
      _ = A.ρ n.val (y g)-A.ρ n.val (y' g)+(z n-z' n) -
          (A.ρ n.val (A.ρ g a)-a) := by abel
      _ = _ := by rw [ha']; abel
  have hwR (g : G) (n : N) : w (g*n.val) = w g := by
    dsimp [w]
    rw [hyR,hyR',map_mul,Module.End.mul_apply]
    have e := congrArg (A.ρ g) (ha' n)
    rw [map_sub,map_sub] at e
    calc
      A.ρ g (z n) + y g - (A.ρ g (z' n) + y' g) -
          (A.ρ g (A.ρ n.val a)-a) =
        (A.ρ g (z n) - A.ρ g (z' n)) + y g-y' g -
          (A.ρ g (A.ρ n.val a)-a) := by abel
      _ = _ := by rw [e]; abel
  have hwfix (g : G) (n : N) : A.ρ n.val (w g) = w g := by
    let n' : N := ⟨g⁻¹*n.val*g,by
      simpa using ‹N.Normal›.conj_mem n.val n.prop g⁻¹⟩
    have e : g*n'.val = n.val*g := by dsimp [n']; group
    rw [← hwL,← e,hwR]
  obtain ⟨s,hs,hs1⟩ := exists_closed_subgroup_quotient_section N hN
  let u : G ⧸ N → A.quotientToInvariants N := fun q =>
    ⟨w (s q),fun n => hwfix (s q) n⟩
  have hu : IsLocallyConstant u :=
    IsLocallyConstant.desc _ Subtype.val
      (hwLC.comp_continuous s.continuous) Subtype.val_injective
  have hLift (g : G) : (u (QuotientGroup.mk g)).val = w g := by
    let n : N := ⟨(s (QuotientGroup.mk g))⁻¹*g,by
      apply (QuotientGroup.eq_one_iff _).mp
      change (QuotientGroup.mk' N) ((s (QuotientGroup.mk g))⁻¹*g) = 1
      rw [map_mul,map_inv]
      change (QuotientGroup.mk (s (QuotientGroup.mk g)) : G ⧸ N)⁻¹ *
        QuotientGroup.mk g = 1
      rw [hs,inv_mul_cancel]⟩
    change w (s (QuotientGroup.mk g)) = w g
    have e : s (QuotientGroup.mk g)*n.val = g := by dsimp [n]; group
    calc
      w (s (QuotientGroup.mk g)) = w (s (QuotientGroup.mk g)*n.val) := (hwR _ _).symm
      _ = w g := congrArg w e
  refine ⟨u,hu,?_⟩
  intro q r
  induction q using Quotient.inductionOn with
  | _ g =>
    induction r using Quotient.inductionOn with
    | _ h =>
      apply Subtype.ext
      change A.ρ g (u (QuotientGroup.mk h)).val -
        (u (QuotientGroup.mk g*QuotientGroup.mk h)).val +
        (u (QuotientGroup.mk g)).val =
        (d (QuotientGroup.mk g,QuotientGroup.mk h)).val -
          (e (QuotientGroup.mk g,QuotientGroup.mk h)).val
      have hπ : (QuotientGroup.mk (g*h) : G ⧸ N) =
          QuotientGroup.mk g*QuotientGroup.mk h := map_mul (QuotientGroup.mk' N) g h
      rw [← hπ]
      simp only [hLift,hd,he]
      dsimp [w]
      rw [map_sub,map_sub,map_sub,map_mul,Module.End.mul_apply]
      abel


/-- Exact cochain data for the classical transgression construction.
This carries representatives in the existing native cohomology groups,
not a new cohomology type. -/
structure TransgressionWitness (x : nativeRestrictionInvariants A N) where
  z : cocycles₁ (Rep.res N.subtype A)
  y : G → A
  d : (G ⧸ N) × (G ⧸ N) → A.quotientToInvariants N
  hz : IsLocallyConstant z
  hclass : representsNativeH1 N A hA x z
  hy : IsLocallyConstant y
  hyN : ∀ n : N, y n.val = z n
  hyL : ∀ (n : N) g, y (n.val*g) = A.ρ n.val (y g) + z n
  hyR : ∀ g (n : N), y (g*n.val) = A.ρ g (z n) + y g
  hd : IsLocallyConstant d
  factor : ∀ g h, (d (QuotientGroup.mk g,QuotientGroup.mk h)).val =
    A.ρ g (y h) - y (g*h) + y g
  cocycle : ∀ g h k, (A.quotientToInvariants N).ρ g (d (h,k)) -
    d (g*h,k) + d (g,h*k) - d (g,h) = 0

theorem witness_nonempty (x : nativeRestrictionInvariants A N) :
    Nonempty (TransgressionWitness N A hA x) := by
  obtain ⟨z,y,d,hz,hc,hy,hN,hL,hR,hd,hfact,hcoc⟩ :=
    exists_transgression_data N A hA x
  exact ⟨⟨z,y,d,hz,hc,hy,hN,hL,hR,hd,hfact,hcoc⟩⟩

open ContinuousCocycles ContinuousBoundaries ContinuousClassAdd
open ContinuousCoboundaryConverse ContinuousRepresentability

def witnessClass {x : nativeRestrictionInvariants A N}
    (w : TransgressionWitness N A hA x) :
    continuousCohomology 2 (discreteTopRep (A.quotientToInvariants N)) :=
  nativeTwoClass _ (fun g h => w.d (g,h)) w.hd
    (quotient_orbit_locallyConstant A N hA) w.cocycle

private theorem witnessClass_eq {x : nativeRestrictionInvariants A N}
    (v w : TransgressionWitness N A hA x) :
    witnessClass N A hA v = witnessClass N A hA w := by
  obtain ⟨u,hu,huδ⟩ := residual_difference_primitive N A hA
    v.z w.z v.y w.y v.hy w.hy v.hyN w.hyN v.hyL w.hyL v.hyR w.hyR
    (v.hclass.trans w.hclass.symm) v.d w.d v.factor w.factor
  let r : G ⧸ N → G ⧸ N → A.quotientToInvariants N := fun q t => v.d (q,t)-w.d (q,t)
  have hr : IsLocallyConstant (fun p : (G ⧸ N) × (G ⧸ N) => r p.1 p.2) :=
    v.hd.sub w.hd
  have hcoc (g h k : G ⧸ N) :
      (A.quotientToInvariants N).ρ g (r h k) -
        r (g*h) k + r g (h*k) - r g h = 0 := by
    dsimp [r]
    rw [map_sub]
    calc
      _ = ((A.quotientToInvariants N).ρ g (v.d (h,k)) -
        v.d (g*h,k) + v.d (g,h*k) - v.d (g,h)) -
        ((A.quotientToInvariants N).ρ g (w.d (h,k)) -
        w.d (g*h,k) + w.d (g,h*k) - w.d (g,h)) := by abel
      _ = 0 := by rw [v.cocycle,w.cocycle,sub_self]
  have hz := nativeTwoClass_eq_zero_of_primitive
    (discreteTopRep (A.quotientToInvariants N)) r hr
    (quotient_orbit_locallyConstant A N hA) hcoc u hu huδ
  have e := nativeTwoClass_of_add (discreteTopRep (A.quotientToInvariants N))
    (fun g h => w.d (g,h)) r (fun g h => v.d (g,h))
    w.hd hr v.hd (quotient_orbit_locallyConstant A N hA)
    w.cocycle hcoc v.cocycle (fun g h => by dsimp [r]; abel)
  rw [hz,add_zero] at e
  exact e

def transgressionValue (x : nativeRestrictionInvariants A N) :
    continuousCohomology 2 (discreteTopRep (A.quotientToInvariants N)) :=
  witnessClass N A hA (Classical.choice (witness_nonempty N A hA x))

theorem transgressionValue_eq {x : nativeRestrictionInvariants A N}
    (w : TransgressionWitness N A hA x) :
    transgressionValue N A hA x = witnessClass N A hA w :=
  witnessClass_eq N A hA _ _

def witnessZero : TransgressionWitness N A hA 0 where
  z := 0
  y := 0
  d := 0
  hz := IsLocallyConstant.const 0
  hclass := by simp [representsNativeH1]
  hy := IsLocallyConstant.const 0
  hyN := by intro n; rfl
  hyL := by
    intro n g
    change (0 : A) = A.ρ n.val 0 + 0
    rw [map_zero,add_zero]
  hyR := by
    intro g n
    change (0 : A) = A.ρ g 0 + 0
    rw [map_zero,add_zero]
  hd := IsLocallyConstant.const 0
  factor := by intros; simp
  cocycle := by intros; simp

def witnessAdd {x x' : nativeRestrictionInvariants A N}
    (a : TransgressionWitness N A hA x) (b : TransgressionWitness N A hA x') :
    TransgressionWitness N A hA (x+x') where
  z := a.z+b.z
  y := a.y+b.y
  d := a.d+b.d
  hz := a.hz.add b.hz
  hclass := by
    unfold representsNativeH1
    change H1π _ (a.z+b.z) =
      (discreteH1Comparison _ (restricted_orbit_locallyConstant A N hA)
        (x.val+x'.val)).val
    simp only [map_add,Submodule.coe_add]
    rw [a.hclass,b.hclass]
  hy := a.hy.add b.hy
  hyN n := by change a.y n.val+b.y n.val = a.z n+b.z n; rw [a.hyN,b.hyN]
  hyL n g := by
    change a.y (n.val*g)+b.y (n.val*g) =
      A.ρ n.val (a.y g+b.y g)+(a.z n+b.z n)
    rw [a.hyL,b.hyL,map_add]; abel
  hyR g n := by
    change a.y (g*n.val)+b.y (g*n.val) =
      A.ρ g (a.z n+b.z n)+(a.y g+b.y g)
    rw [a.hyR,b.hyR,map_add]; abel
  hd := a.hd.add b.hd
  factor g h := by
    change (a.d (QuotientGroup.mk g,QuotientGroup.mk h)).val +
      (b.d (QuotientGroup.mk g,QuotientGroup.mk h)).val =
      A.ρ g (a.y h+b.y h) - (a.y (g*h)+b.y (g*h)) + (a.y g+b.y g)
    rw [a.factor,b.factor,map_add]; abel
  cocycle g h k := by
    change (A.quotientToInvariants N).ρ g (a.d (h,k)+b.d (h,k)) -
      (a.d (g*h,k)+b.d (g*h,k)) + (a.d (g,h*k)+b.d (g,h*k)) -
      (a.d (g,h)+b.d (g,h)) = 0
    rw [map_add]
    calc
      _ = ((A.quotientToInvariants N).ρ g (a.d (h,k)) -
        a.d (g*h,k)+a.d (g,h*k)-a.d (g,h)) +
        ((A.quotientToInvariants N).ρ g (b.d (h,k)) -
        b.d (g*h,k)+b.d (g,h*k)-b.d (g,h)) := by abel
      _ = 0 := by rw [a.cocycle,b.cocycle,add_zero]

omit [T2Space G] [ZeroDimensionalSpace G] hN in
theorem witnessClass_zero :
    witnessClass N A hA (witnessZero N A hA) = 0 := by
  unfold witnessClass
  apply nativeTwoClass_eq_zero_of_primitive _ _ _ _ _ (fun _ => 0)
    (IsLocallyConstant.const _)
  intro g h; simp [witnessZero]

omit [T2Space G] [ZeroDimensionalSpace G] hN in
theorem witnessClass_add {x x' : nativeRestrictionInvariants A N}
    (a : TransgressionWitness N A hA x) (b : TransgressionWitness N A hA x') :
    witnessClass N A hA (witnessAdd N A hA a b) =
      witnessClass N A hA a + witnessClass N A hA b := by
  unfold witnessClass
  apply nativeTwoClass_of_add
  intro g h
  rfl

end NativeTransgressionConstruction

end NativeTransgressionData

open NativeTransgressionConstruction

section NativeTransgressionMap

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [ZeroDimensionalSpace G]
    (A : Rep.{0,0,0} ℤ G) (N : Subgroup G) [N.Normal] [hN : IsClosed (N : Set G)]
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))

include hA hN

/-- The canonical transgression on native continuous cohomology with the
positive coboundary sign: its value is the quotient class of `δy(g,h) =
A.ρ g (y h) - y (g*h) + y g` for an extending cochain. -/
def nativeTransgression :
    nativeRestrictionInvariants A N →+
      continuousCohomology 2 (discreteTopRep (A.quotientToInvariants N)) where
  toFun := transgressionValue N A hA
  map_zero' := (transgressionValue_eq N A hA (witnessZero N A hA)).trans
    (witnessClass_zero N A hA)
  map_add' x x' := by
    let a := Classical.choice (witness_nonempty N A hA x)
    let b := Classical.choice (witness_nonempty N A hA x')
    change transgressionValue N A hA (x+x') =
      transgressionValue N A hA x + transgressionValue N A hA x'
    rw [transgressionValue_eq N A hA (witnessAdd N A hA a b),
      transgressionValue_eq N A hA a,transgressionValue_eq N A hA b,
      witnessClass_add]

end NativeTransgressionMap

section NativeTransgressionData

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [ZeroDimensionalSpace G]
    (N : Subgroup G) [N.Normal] [hN : IsClosed (N : Set G)]
    (A : Rep.{0,0,0} ℤ G)
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))

include hA hN

/-- The transgression sends an invariant class represented by z to the
native degree-two class of the positive descending coboundary of any
locally constant cochain y extending z, whenever that coboundary descends
to the stated quotient cocycle d. The mixed identities follow from descent. -/
theorem nativeTransgression_eq_residual
    (x : nativeRestrictionInvariants A N)
    (z : cocycles₁ (Rep.res N.subtype A)) (y : G → A)
    (d : (G ⧸ N) × (G ⧸ N) → A.quotientToInvariants N)
    (hz : IsLocallyConstant (z : N → A))
    (hclass : H1π _ z =
      (discreteH1Comparison _ (restricted_orbit_locallyConstant A N hA) x.val).val)
    (hy : IsLocallyConstant y) (hyN : ∀ n : N, y n.val = z n)
    (hd : IsLocallyConstant d)
    (hfactor : ∀ g h, (d (QuotientGroup.mk g,QuotientGroup.mk h)).val =
      A.ρ g (y h)-y (g*h)+y g)
    (hcoc : ∀ g h k, (A.quotientToInvariants N).ρ g (d (h,k)) -
      d (g*h,k)+d (g,h*k)-d (g,h) = 0) :
    nativeTransgression A N hA x =
      nativeTwoClass (discreteTopRep (A.quotientToInvariants N))
        (fun g h => d (g,h)) hd (quotient_orbit_locallyConstant A N hA) hcoc := by

  have hy1 : y 1 = 0 := (hyN (1 : N)).trans (cocycles₁_map_one z)
  have hdL (g : G) : (d (1,QuotientGroup.mk g)).val = 0 := by
    simpa [hy1] using hfactor 1 g
  have hdR (g : G) : (d (QuotientGroup.mk g,1)).val = 0 := by
    simpa [hy1] using hfactor g 1
  have hπ (n : N) : (QuotientGroup.mk n.val : G ⧸ N) = 1 :=
    (QuotientGroup.eq_one_iff n.val).mpr n.prop
  have hyL (n : N) (g : G) : y (n.val*g) = A.ρ n.val (y g) + z n := by
    have e := hfactor n.val g
    rw [hπ,hdL,hyN] at e
    apply sub_eq_zero.mp
    calc
      _ = -(A.ρ n.val (y g)-y (n.val*g)+z n) := by abel
      _ = 0 := by rw [← e,neg_zero]
  have hyR (g : G) (n : N) : y (g*n.val) = A.ρ g (z n) + y g := by
    have e := hfactor g n.val
    rw [hπ,hdR,hyN] at e
    apply sub_eq_zero.mp
    calc
      _ = -(A.ρ g (z n)-y (g*n.val)+y g) := by abel
      _ = 0 := by rw [← e,neg_zero]
  let w : TransgressionWitness N A hA x :=
    ⟨z,y,d,hz,hclass,hy,hyN,hyL,hyR,hd,hfactor,hcoc⟩
  exact transgressionValue_eq N A hA w

private theorem transgression_zero_extends
    (x : nativeRestrictionInvariants A N)
    (hzero : nativeTransgression A N hA x = 0) :
    ∃ v : nativeH1 A, nativeRestriction A N v = x.val := by
  let w := Classical.choice (witness_nonempty N A hA x)
  have hw : witnessClass N A hA w = 0 := by
    rw [← transgressionValue_eq N A hA w]
    exact hzero
  obtain ⟨u,hu,huδ⟩ := exists_primitive_of_nativeTwoClass_eq_zero
    (discreteTopRep (A.quotientToInvariants N)) (fun g h => w.d (g,h)) w.hd
    (quotient_orbit_locallyConstant A N hA) w.cocycle hw
  let π : G → G ⧸ N := QuotientGroup.mk
  have hdy1 : w.y 1 = 0 := by
    simpa using (w.hyN (1:N)).trans (cocycles₁_map_one w.z)
  have hd1 : w.d (1,1) = 0 := by
    apply Subtype.ext
    have e := w.factor 1 1
    change (w.d (π 1,π 1)).val =
      A.ρ (1:G) (w.y 1) - w.y (1*1) + w.y 1 at e
    simpa [π,hdy1] using e
  have hu1 : u 1 = 0 := by
    have e := huδ 1 1
    simpa [hd1] using e
  let F : G → A := fun g => w.y g-(u (π g)).val
  have hF : IsLocallyConstant F := w.hy.sub
    ((hu.comp_continuous QuotientGroup.continuous_mk).comp Subtype.val)
  have hδ (g h : G) : A.ρ g (F h)-F (g*h)+F g = 0 := by
    have e := congrArg Subtype.val (huδ (π g) (π h))
    change A.ρ g (u (π h)).val - (u (π g*π h)).val + (u (π g)).val =
      (w.d (π g,π h)).val at e
    have hπ : π (g*h) = π g*π h := map_mul (QuotientGroup.mk' N) g h
    rw [← hπ,w.factor] at e
    dsimp [F]
    rw [map_sub]
    calc
        A.ρ g (w.y h) - A.ρ g (u (π h)).val -
          (w.y (g*h) - (u (π (g*h))).val) + (w.y g - (u (π g)).val) =
            (A.ρ g (w.y h)- w.y (g*h)+w.y g) -
            (A.ρ g (u (π h)).val-(u (π (g*h))).val+(u (π g)).val) := by abel
        _ = 0 := sub_eq_zero.mpr e.symm
  have hc : F ∈ cocycles₁ A := by
    rw [mem_cocycles₁_iff]
    intro g h
    have e := hδ g h
    apply sub_eq_zero.mp
    calc
      F (g*h) - (A.ρ g (F h) + F g) =
        -(A.ρ g (F h)-F (g*h)+F g) := by abel
      _ = 0 := by rw [e,neg_zero]
  let z : cocycles₁ A := ⟨F,hc⟩
  let v := (discreteH1Comparison A hA).symm
    ⟨H1π A z,⟨z,hF,rfl⟩⟩
  have hres (n : N) : z n.val = w.z n := by
    change w.y n.val-(u (π n.val)).val = w.z n
    rw [show π n.val = 1 from (QuotientGroup.eq_one_iff _).mpr n.prop,
      hu1,w.hyN]
    change w.z n - (0 : A) = w.z n
    exact sub_zero _
  refine ⟨v,?_⟩
  let hAN := restricted_orbit_locallyConstant A N hA
  apply (discreteH1Comparison _ hAN).injective
  apply Subtype.ext
  have hm : discreteH1Comparison _ hAN (nativeRestriction A N v) =
      mapContinuous N.subtype continuous_subtype_val
        (𝟙 (Rep.res N.subtype A)) (discreteH1Comparison A hA v) :=
    discreteH1Comparison_map
      (⟨N.subtype,continuous_subtype_val⟩ : N →ₜ* G)
      (𝟙 (Rep.res N.subtype A)) hA hAN v
  rw [hm]
  have hv : (discreteH1Comparison A hA v).val = H1π A z := by
    dsimp [v]
    rw [LinearEquiv.apply_symm_apply]
  change (groupCohomology.map N.subtype (𝟙 (Rep.res N.subtype A)) 1)
    ((discreteH1Comparison A hA v).val) = _
  rw [hv,H1π_comp_map_apply,← w.hclass]
  congr 1
  ext n
  exact hres n

omit [T2Space G] [ZeroDimensionalSpace G] hN in
set_option maxHeartbeats 500000 in
private theorem nativeInflationTwo_representation
    (r : G ⧸ N → G ⧸ N → A.quotientToInvariants N)
    (hr : IsLocallyConstant (fun p : (G ⧸ N) × (G ⧸ N) => r p.1 p.2))
    (hc : ∀ g h k, (A.quotientToInvariants N).ρ g (r h k) -
      r (g*h) k + r g (h*k) - r g h = 0) :
    ∃ hr' : IsLocallyConstant (fun p : G × G =>
      (r (QuotientGroup.mk p.1) (QuotientGroup.mk p.2)).val),
      ∃ hc' : ∀ g h k : G, A.ρ g (r (QuotientGroup.mk h) (QuotientGroup.mk k)).val -
        (r (QuotientGroup.mk (g*h)) (QuotientGroup.mk k)).val +
        (r (QuotientGroup.mk g) (QuotientGroup.mk (h*k))).val -
        (r (QuotientGroup.mk g) (QuotientGroup.mk h)).val = 0,
        nativeInflationTwo A N
          (nativeTwoClass (discreteTopRep (A.quotientToInvariants N)) r hr
            (quotient_orbit_locallyConstant A N hA) hc) =
          nativeTwoClass (discreteTopRep A)
            (fun g h => (r (QuotientGroup.mk g) (QuotientGroup.mk h)).val)
            hr' hA hc' := by
  let φ : G →ₜ* G ⧸ N := ⟨QuotientGroup.mk' N,QuotientGroup.continuous_mk⟩
  let f : Rep.res (φ : G →* G ⧸ N) (A.quotientToInvariants N) ⟶ A :=
    (quotientInvariantsAdjunction (k := ℤ) N).counit.app A
  have hr' : IsLocallyConstant (fun p : G × G => (r (φ p.1) (φ p.2)).val) :=
    (hr.comp_continuous ((φ.continuous_toFun.comp continuous_fst).prodMk
      (φ.continuous_toFun.comp continuous_snd))).comp Subtype.val
  have hc' (g h k : G) :
      A.ρ g (r (φ h) (φ k)).val - (r (φ (g*h)) (φ k)).val +
        (r (φ g) (φ (h*k))).val - (r (φ g) (φ h)).val = 0 := by
    have e₁ : φ (g*h) = φ g * φ h := map_mul φ.toMonoidHom _ _
    have e₂ : φ (h*k) = φ h * φ k := map_mul φ.toMonoidHom _ _
    rw [e₁,e₂]
    exact congrArg Subtype.val (hc (φ g) (φ h) (φ k))
  refine ⟨hr',hc',?_⟩
  exact nativeTwoClass_map φ f r
    (fun g h => (r (φ g) (φ h)).val) hr hr'
    (quotient_orbit_locallyConstant A N hA) hA hc hc' (fun _ _ => rfl)

private theorem nativeInflationTwo_transgression_zero
    (x : nativeRestrictionInvariants A N) :
    nativeInflationTwo A N (nativeTransgression A N hA x) = 0 := by
  let w := Classical.choice (witness_nonempty N A hA x)
  have hval := transgressionValue_eq N A hA w
  change nativeInflationTwo A N (transgressionValue N A hA x) = 0
  rw [hval]
  unfold witnessClass
  obtain ⟨hr,hc,he⟩ := nativeInflationTwo_representation N A hA
    (fun g h => w.d (g,h)) w.hd w.cocycle
  rw [he]
  exact nativeTwoClass_eq_zero_of_primitive
    (discreteTopRep A) _ hr hA hc w.y w.hy (fun g h => (w.factor g h).symm)

private theorem nativeInflationTwo_kernel_transgression
    (x : continuousCohomology 2 (discreteTopRep (A.quotientToInvariants N)))
    (hx : nativeInflationTwo A N x = 0) :
    ∃ v : nativeRestrictionInvariants A N, nativeTransgression A N hA v = x := by
  obtain ⟨d,hd,hc,hnorm,hclass⟩ := normalized_nativeTwoClass
    (A.quotientToInvariants N) (quotient_orbit_locallyConstant A N hA) x
  obtain ⟨hr,hc',he⟩ := nativeInflationTwo_representation N A hA d hd hc
  have hz : nativeTwoClass (discreteTopRep A)
      (fun g h => (d (QuotientGroup.mk g) (QuotientGroup.mk h)).val)
      hr hA hc' = 0 := by rw [← he,hclass,hx]
  obtain ⟨y₀,hy₀,hyδ₀⟩ := exists_primitive_of_nativeTwoClass_eq_zero
    (discreteTopRep A) _ hr hA hc' hz
  let y : G → A := y₀
  have hy : IsLocallyConstant y := hy₀
  have hyδ (g h : G) : A.ρ g (y h)-y (g*h)+y g =
      (d (QuotientGroup.mk g) (QuotientGroup.mk h)).val := hyδ₀ g h
  have hπ (n : N) : (QuotientGroup.mk n.val : G ⧸ N) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr n.prop
  have hyL (n : N) (g : G) : y (n.val*g) = A.ρ n.val (y g) + y n.val := by
    have e := hyδ n.val g
    rw [hπ,(hnorm _).1] at e
    change A.ρ n.val (y g)-y (n.val*g)+y n.val = 0 at e
    apply sub_eq_zero.mp
    calc
      y (n.val*g)-(A.ρ n.val (y g)+y n.val) =
        -(A.ρ n.val (y g)-y (n.val*g)+y n.val) := by abel
      _ = 0 := by rw [e,neg_zero]
  have hyR (g : G) (n : N) : y (g*n.val) = A.ρ g (y n.val) + y g := by
    have e := hyδ g n.val
    rw [hπ,(hnorm _).2] at e
    change A.ρ g (y n.val)-y (g*n.val)+y g = 0 at e
    apply sub_eq_zero.mp
    calc
      y (g*n.val)-(A.ρ g (y n.val)+y g) =
        -(A.ρ g (y n.val)-y (g*n.val)+y g) := by abel
      _ = 0 := by rw [e,neg_zero]
  let z : cocycles₁ (Rep.res N.subtype A) :=
    ⟨fun n : N => y n.val, (mem_cocycles₁_iff _).2 (fun n m => hyL n m.val)⟩
  have hzloc : IsLocallyConstant (z : N → A) := hy.comp_continuous continuous_subtype_val
  let hAN := restricted_orbit_locallyConstant A N hA
  let a := (discreteH1Comparison _ hAN).symm
    ⟨H1π _ z,⟨z,hzloc,rfl⟩⟩
  have ha : (discreteH1Comparison _ hAN a).val = H1π _ z := by
    dsimp [a]
    rw [LinearEquiv.apply_symm_apply]
  have hfix (g : G) : nativeConjMap A N g a = a := by
    apply (discreteH1Comparison _ hAN).injective
    apply Subtype.ext
    have hm : discreteH1Comparison _ hAN (nativeConjMap A N g a) =
        mapContinuous (conjGroupHom N g : N →* N) (conjGroupHom N g).continuous_toFun
          (conjCoeffHom A N g) (discreteH1Comparison _ hAN a) :=
      discreteH1Comparison_map (conjGroupHom N g) (conjCoeffHom A N g) hAN hAN a
    rw [hm]
    change (groupCohomology.map (conjGroupHom N g : N →* N)
      (conjCoeffHom A N g) 1) ((discreteH1Comparison _ hAN a).val) =
      (discreteH1Comparison _ hAN a).val
    rw [ha,H1π_comp_map_apply,H1π_eq_iff]
    refine ⟨y g,funext fun n => ?_⟩
    let t : N := conjGroupHom N g n
    have e : g*t.val = n.val*g := by
      change g*(conjGroupHom N g n).val = n.val*g
      rw [conjGroupHom_coe]
      group
    have e' := (hyR g t).symm.trans ((congrArg y e).trans (hyL n g))
    change A.ρ n.val (y g)-y g = A.ρ g (y t.val)-y n.val
    apply sub_eq_zero.mp
    calc
      _ = (A.ρ n.val (y g)+y n.val) - (A.ρ g (y t.val)+y g) := by abel
      _ = 0 := sub_eq_zero.mpr e'.symm
  let v : nativeRestrictionInvariants A N := ⟨a,hfix⟩
  let w : TransgressionWitness N A hA v := {
    z := z, y := y, d := fun p => d p.1 p.2,
    hz := hzloc, hclass := ha.symm, hy := hy,
    hyN := fun _ => rfl,
    hyL := hyL, hyR := hyR, hd := hd,
    factor := fun g h => (hyδ g h).symm, cocycle := hc }
  refine ⟨v,?_⟩
  change transgressionValue N A hA v = x
  rw [transgressionValue_eq N A hA w]
  exact hclass

private theorem restriction_transgression_zero (v : nativeH1 A) :
    nativeTransgression A N hA (nativeRestrictionToInvariants A hA N v) = 0 := by
  let hAN := restricted_orbit_locallyConstant A N hA
  obtain ⟨z,hz,hclass⟩ := (mem_continuousClasses_iff _ _).mp
    (discreteH1Comparison A hA v).prop
  let zN := mapCocycles₁ N.subtype (𝟙 (Rep.res N.subtype A)) z
  have hzn : ∀ n : N, zN n = z n.val := fun _ => rfl
  have hclassN : representsNativeH1 N A hA (nativeRestrictionToInvariants A hA N v) zN := by
    have e : discreteH1Comparison _ hAN (nativeRestriction A N v) =
        mapContinuous N.subtype continuous_subtype_val
          (𝟙 (Rep.res N.subtype A)) (discreteH1Comparison A hA v) :=
      discreteH1Comparison_map
        (⟨N.subtype,continuous_subtype_val⟩ : N →ₜ* G)
        (𝟙 (Rep.res N.subtype A)) hA hAN v
    unfold representsNativeH1
    change H1π _ zN = (discreteH1Comparison _ hAN (nativeRestriction A N v)).val
    rw [e]
    change H1π _ zN =
      (groupCohomology.map N.subtype (𝟙 (Rep.res N.subtype A)) 1)
        (discreteH1Comparison A hA v).val
    rw [← hclass,H1π_comp_map_apply]
  let w : TransgressionWitness N A hA (nativeRestrictionToInvariants A hA N v) := {
    z := zN, y := z, d := 0,
    hz := hz.comp_continuous continuous_subtype_val, hclass := hclassN,
    hy := hz, hyN := fun _ => rfl,
    hyL := fun n g => (mem_cocycles₁_iff z).mp z.prop n.val g,
    hyR := fun g n => (mem_cocycles₁_iff z).mp z.prop g n.val,
    hd := IsLocallyConstant.const 0,
    factor := by
      intro g h
      change 0 = A.ρ g (z h)-z (g*h)+z g
      rw [(mem_cocycles₁_iff z).mp z.prop g h]
      abel,
    cocycle := by intros; simp }
  change transgressionValue N A hA _ = 0
  rw [transgressionValue_eq N A hA w]
  unfold witnessClass
  apply nativeTwoClass_eq_zero_of_primitive _ _ _ _ _ (fun _ => 0)
    (IsLocallyConstant.const _)
  intro g h
  simp [w]

/-- The complete ordinary continuous five-term exact sequence, Neukirch–
Schmidt–Wingberg I §6, Proposition 1.6.7 (first sequence). We do not assert
identification with the spectral object's native d₂. -/
theorem native_five_term_exact :
    Function.Injective (nativeInflation A N) ∧
    Function.Exact (nativeInflation A N) (nativeRestrictionToInvariants A hA N) ∧
    Function.Exact (nativeRestrictionToInvariants A hA N) (nativeTransgression A N hA) ∧
    Function.Exact (nativeTransgression A N hA) (nativeInflationTwo A N) := by
  have e := native_inflation_restriction A N hA
  refine ⟨e.1,?_,?_,?_⟩
  · intro v
    constructor
    · intro h
      exact (e.2 v).mp (congrArg Subtype.val h)
    · intro h
      apply Subtype.ext
      exact (e.2 v).mpr h
  · intro x
    constructor
    · intro h
      obtain ⟨v,hv⟩ := transgression_zero_extends N A hA x h
      exact ⟨v,Subtype.ext hv⟩
    · rintro ⟨v,rfl⟩
      exact restriction_transgression_zero N A hA v
  · intro x
    constructor
    · exact nativeInflationTwo_kernel_transgression N A hA x
    · rintro ⟨v,rfl⟩
      exact nativeInflationTwo_transgression_zero N A hA v


end NativeTransgressionData

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
