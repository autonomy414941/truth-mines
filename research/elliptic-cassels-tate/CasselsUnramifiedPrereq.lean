import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.RepresentationTheory.Homological.ContCohomology.Basic
import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.LocallyConstant.Basic
import TruthMines.Core.NumberTheory.Arith.CFT.LocalIndex
import TruthMines.Core.NumberTheory.Arith.Galois
import TruthMines.Core.NumberTheory.Arith.Herbrand
import TruthMines.Core.NumberTheory.Arith.Local.Frob
import TruthMines.Core.NumberTheory.Arith.Local.ModCyc
import TruthMines.Core.NumberTheory.Arith.Local.PointedFrob
import TruthMines.Core.NumberTheory.Arith.Local.Unramified
import TruthMines.Core.NumberTheory.Arith.Place.LocalGlobal
import TruthMines.Core.NumberTheory.Arith.Place.RelativeLemmas
import TruthMines.Core.NumberTheory.Arith.Place.Unramified
import TruthMines.Core.NumberTheory.Arith.Relative
import TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
import TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer.Finite
import TruthMines.Core.NumberTheory.Transcendence.Shared.PadicSpread

open Set Filter
open scoped Topology
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer

noncomputable section

namespace CasselsInertiaSpreadScratch

attribute [local instance] qbAlg

variable (F : IntermediateField ℚ ℂ) [NumberField F]

/-- The actual completion embedding, for the place represented by the initial point. -/
def completionPadicEmbedding {p : ℕ} [Fact p.Prime] (i : qbar →+* Qpbar p) :
    (pPlace F i).place.Completion →ₐ[ℚ_[p]] Qpbar p :=
  (localField F i).val.comp (completionEquiv F i).toAlgHom

theorem exists_padicClosureEquiv {p : ℕ} [Fact p.Prime] (i : qbar →+* Qpbar p) :
    ∃ e : AlgebraicClosure (pPlace F i).place.Completion ≃+* Qpbar p,
      ∀ x : (pPlace F i).place.Completion,
        e (algebraMap (pPlace F i).place.Completion _ x) = completionPadicEmbedding F i x := by
  let L := (pPlace F i).place.Completion
  let j := completionPadicEmbedding F i
  let : Algebra L (Qpbar p) := j.toRingHom.toAlgebra
  have h : ∀ x : L, algebraMap L (Qpbar p) x = j x := fun _ => rfl
  let : IsScalarTower ℚ_[p] L (Qpbar p) :=
    IsScalarTower.of_algebraMap_eq fun x => (j.commutes x).symm
  let : Algebra.IsAlgebraic L (Qpbar p) := Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) _
  let : IsAlgClosure L (Qpbar p) := ⟨inferInstance,inferInstance⟩
  let e := IsAlgClosure.equiv L (AlgebraicClosure L) (Qpbar p)
  exact ⟨e.toRingEquiv, fun x => (e.commutes x).trans (h x)⟩

variable {p : ℕ} [Fact p.Prime] {i : qbar →+* Qpbar p}

def padicClosureAut
    (e : AlgebraicClosure (pPlace F i).place.Completion ≃+* Qpbar p)
    (he : ∀ x : (pPlace F i).place.Completion,
      e (algebraMap (pPlace F i).place.Completion _ x) = completionPadicEmbedding F i x)
    (s : Field.absoluteGaloisGroup (pPlace F i).place.Completion) : GQp p where
  toRingEquiv := (e.symm.trans (show AlgebraicClosure (pPlace F i).place.Completion ≃ₐ[
    (pPlace F i).place.Completion] AlgebraicClosure (pPlace F i).place.Completion from s).toRingEquiv).trans e
  commutes' x := by
    have h : e (algebraMap (pPlace F i).place.Completion _
        (algebraMap ℚ_[p] (pPlace F i).place.Completion x)) = algebraMap ℚ_[p] _ x :=
      (he _).trans ((completionPadicEmbedding F i).commutes x)
    let ss : AlgebraicClosure (pPlace F i).place.Completion ≃ₐ[
        (pPlace F i).place.Completion] AlgebraicClosure (pPlace F i).place.Completion := s
    change e (ss (e.symm (algebraMap ℚ_[p] (Qpbar p) x))) = _
    rw [← h, e.symm_apply_apply, ss.commutes]

def carriedPoint
    (e : AlgebraicClosure (pPlace F i).place.Completion ≃+* Qpbar p) :
    qbar →+* Qpbar p :=
  e.toRingHom.comp (placeQbarMap F (pPlace F i).place).toRingHom

theorem carriedPoint_emb
    (e : AlgebraicClosure (pPlace F i).place.Completion ≃+* Qpbar p)
    (he : ∀ x : (pPlace F i).place.Completion,
      e (algebraMap (pPlace F i).place.Completion _ x) = completionPadicEmbedding F i x)
    (x : F) : emb F (carriedPoint F e) x = emb F i x := by
  change e (placeQbarMap F (pPlace F i).place (algebraMap F qbar x)) = _
  rw [(placeQbarMap F (pPlace F i).place).commutes,
    IsScalarTower.algebraMap_apply F (pPlace F i).place.Completion, he]
  change ((completionEquiv F i (algebraMap F _ x) : localField F i) : Qpbar p) = _
  rw [completionEquiv_apply]
  rfl

theorem carriedPoint_place
    (e : AlgebraicClosure (pPlace F i).place.Completion ≃+* Qpbar p)
    (he : ∀ x : (pPlace F i).place.Completion,
      e (algebraMap (pPlace F i).place.Completion _ x) = completionPadicEmbedding F i x) :
    finPlace F (carriedPoint F e) = finPlace F i := by
  apply (finPlace_eq_iff ..).2
  apply (samePlace_iff ..).2
  intro x
  rw [carriedPoint_emb F e he]

theorem padicClosureAut_restriction
    (e : AlgebraicClosure (pPlace F i).place.Completion ≃+* Qpbar p)
    (he : ∀ x : (pPlace F i).place.Completion,
      e (algebraMap (pPlace F i).place.Completion _ x) = completionPadicEmbedding F i x)
    (s : Field.absoluteGaloisGroup (pPlace F i).place.Completion) :
    resQ (carriedPoint F e) (padicClosureAut F e he s) =
      (gkPlaceRestriction F (pPlace F i).place s : GQ) := by
  apply AlgEquiv.ext
  intro x
  apply (carriedPoint F e).injective
  rw [resQ_apply]
  change e (absAutOver F (pPlace F i).place.Completion s
      (e.symm (e (placeQbarMap F (pPlace F i).place x)))) =
    e (placeQbarMap F (pPlace F i).place ((gkPlaceRestriction F (pPlace F i).place s : GQ) x))
  rw [e.symm_apply_apply]
  have h := DFunLike.congr_fun (placeQbarMap_commutes F (pPlace F i).place s) x
  change placeQbarMap F (pPlace F i).place (GKEquiv F (gkPlaceRestriction F (pPlace F i).place s) x) = _ at h
  rw [GKEquiv_apply] at h
  exact (congrArg e h).symm

def padicClosureLocal
    (e : AlgebraicClosure (pPlace F i).place.Completion ≃+* Qpbar p)
    (he : ∀ x : (pPlace F i).place.Completion,
      e (algebraMap (pPlace F i).place.Completion _ x) = completionPadicEmbedding F i x)
    (s : Field.absoluteGaloisGroup (pPlace F i).place.Completion) :
    localGal F (carriedPoint F e) :=
  ⟨padicClosureAut F e he s, (mem_localGal ..).2 (by
    rw [padicClosureAut_restriction]
    exact (gkPlaceRestriction F (pPlace F i).place s).prop)⟩

theorem padicClosureLocal_res
    (e : AlgebraicClosure (pPlace F i).place.Completion ≃+* Qpbar p)
    (he : ∀ x : (pPlace F i).place.Completion,
      e (algebraMap (pPlace F i).place.Completion _ x) = completionPadicEmbedding F i x)
    (s : Field.absoluteGaloisGroup (pPlace F i).place.Completion) :
    resK F (carriedPoint F e) (padicClosureLocal F e he s) =
      gkPlaceRestriction F (pPlace F i).place s :=
  Subtype.ext (padicClosureAut_restriction F e he s)


end CasselsInertiaSpreadScratch
namespace FiniteCochainScratch

variable {G ι Y : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [ZeroDimensionalSpace G]

/-- A single open normal subgroup gives right invariance in every coordinate at once. -/
theorem locallyConstant_tuple_uniform (f : (ι → G) → Y) (hf : IsLocallyConstant f) :
    ∃ N : OpenNormalSubgroup G, ∀ x t : ι → G, (∀ i, t i ∈ N) → f (x*t) = f x := by
  let P := ι → G
  let S : Set (P × P) := {z | f (z.1 * z.2) = f z.1}
  have hS : IsOpen S := by
    rw [show S = ⋃ y : Y, {z : P × P | f (z.1*z.2) = y} ∩ {z : P × P | f z.1 = y} from by
      ext z
      constructor
      · intro hz
        exact Set.mem_iUnion.mpr ⟨f z.1, ⟨hz,rfl⟩⟩
      · intro hz
        obtain ⟨y,hy⟩ := Set.mem_iUnion.mp hz
        exact hy.1.trans hy.2.symm]
    exact isOpen_iUnion fun y =>
      ((hf.isOpen_fiber y).preimage (show Continuous fun z : P × P => z.1*z.2 from continuous_mul)).inter
        ((hf.isOpen_fiber y).preimage continuous_fst)
  have hTube : S ∈ (𝓝ˢ (univ : Set P)) ×ˢ 𝓝 (1 : P) :=
    isCompact_univ.mem_nhdsSet_prod_of_forall fun x _ => by
      rw [← nhds_prod_eq]
      apply hS.mem_nhds
      change f (x*1) = f x
      rw [mul_one]
  obtain ⟨U,hU,V,hV,hUV⟩ := Filter.mem_prod_iff.mp hTube
  rw [nhds_pi] at hV
  change V ∈ Filter.pi (fun _ : ι => 𝓝 (1 : G)) at hV
  have hB := (nhds_basis_opens (1 : G)).pi_self (ι := ι)
  obtain ⟨⟨I,W⟩,⟨hI,hW⟩,hWV⟩ := hB.mem_iff.mp hV
  obtain ⟨N,hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hW.2 hW.1
  refine ⟨N,fun x z hz => ?_⟩
  have hx : x ∈ U := subset_of_mem_nhdsSet hU (Set.mem_univ x)
  have hz' : z ∈ V := hWV (show z ∈ I.pi (fun _ => W) from fun i _ => hN (hz i))
  exact hUV (show (x,z) ∈ U ×ˢ V from ⟨hx,hz'⟩)

/-- The locally constant tuple function is constant on each fiber of one product quotient. -/
theorem locallyConstant_tuple_factors (f : (ι → G) → Y) (hf : IsLocallyConstant f) :
    ∃ N : OpenNormalSubgroup G, ∃ g : (ι → G ⧸ N.toSubgroup) → Y,
      ∀ x, g (fun i => QuotientGroup.mk' N.toSubgroup (x i)) = f x := by
  obtain ⟨N, hN⟩ := locallyConstant_tuple_uniform f hf
  let Q : (ι → G) → (ι → G ⧸ N.toSubgroup) := fun x i => QuotientGroup.mk' N.toSubgroup (x i)
  have hQ : Function.Surjective Q := fun u =>
    ⟨fun i => (QuotientGroup.mk'_surjective N.toSubgroup (u i)).choose,
      funext fun i => (QuotientGroup.mk'_surjective N.toSubgroup (u i)).choose_spec⟩
  refine ⟨N, fun z => f (hQ z).choose, fun x => ?_⟩
  let w := (hQ (Q x)).choose
  have hQw : Q w = Q x := (hQ (Q x)).choose_spec
  have h := hN x (x⁻¹*w) (fun i => ?_)
  · change f w = f x
    simpa only [mul_inv_cancel_left] using h
  · have hi := congrFun hQw i
    have hm : QuotientGroup.mk' N.toSubgroup (x i) =
      QuotientGroup.mk' N.toSubgroup (w i) := hi.symm
    change (x i)⁻¹ * w i ∈ N.toSubgroup
    exact (QuotientGroup.eq.mp hm)

/-- Equivariance forces the descended values to lie in the fixed coefficient module. -/
theorem locallyConstant_equivariant_tuple_factors [MulAction G Y]
    (f : (ι → G) → Y) (hf : IsLocallyConstant f)
    (he : ∀ (a : G) x, f (fun i => a * x i) = a • f x) :
    ∃ N : OpenNormalSubgroup G,
      ∃ g : (ι → G ⧸ N.toSubgroup) → {y : Y // ∀ u : N, (u : G) • y = y},
      ∀ x, (g (fun i => QuotientGroup.mk' N.toSubgroup (x i))).val = f x := by
  obtain ⟨N,g,hg⟩ := locallyConstant_tuple_factors f hf
  let Q : (ι → G) → (ι → G ⧸ N.toSubgroup) := fun x i => QuotientGroup.mk' N.toSubgroup (x i)
  have hQ : Function.Surjective Q := fun a =>
    ⟨fun i => (QuotientGroup.mk'_surjective N.toSubgroup (a i)).choose,
      funext fun i => (QuotientGroup.mk'_surjective N.toSubgroup (a i)).choose_spec⟩
  have hfix (q : ι → G ⧸ N.toSubgroup) (u : N) : (u : G) • g q = g q := by
    obtain ⟨x,rfl⟩ := hQ q
    have hu : QuotientGroup.mk' N.toSubgroup (u : G) = 1 := by
      change (u : G) ∈ (QuotientGroup.mk' N.toSubgroup).ker
      rw [QuotientGroup.ker_mk']
      exact u.prop
    have hxu : Q (fun i => (u : G) * x i) = Q x := by
      funext i
      change QuotientGroup.mk' N.toSubgroup ((u : G)*x i) = QuotientGroup.mk' N.toSubgroup (x i)
      rw [map_mul,hu,one_mul]
    calc
      (u : G) • g (Q x) = (u : G) • f x := congrArg (fun z : Y => (u : G) • z) (hg x)
      _ = f (fun i => (u : G) * x i) := (he (u : G) x).symm
      _ = g (Q (fun i => (u : G)*x i)) := (hg _).symm
      _ = g (Q x) := congrArg g hxu
  exact ⟨N,fun q => ⟨g q,hfix q⟩,hg⟩


end FiniteCochainScratch
namespace CasselsArithmeticSpreadScratch

theorem finite_globalUnits_eventually_unramified_units {S : Set qbarˣ} (hS : S.Finite) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ u ∈ S, ∀ ι : qbar →+* Qpbar p,
      ι u.val ∈ unram p ∧ ‖ι u.val‖ = 1 := by
  apply (Filter.eventually_all_finite hS).2
  intro u _
  have ha : IsAlgebraic ℚ u.val := Algebra.IsAlgebraic.isAlgebraic _
  filter_upwards [eventually_mem_unram u.val,primes_eventually_norm_eq_one ha u.ne_zero]
    with p hu hn ι
  exact ⟨hu ι, hn (Qpbar p) ι⟩

/-- All values of a locally constant global unit-valued cochain on a compact
domain are unramified units under every embedding away from finitely many primes. -/
theorem globalCochain_values_eventually_unramified_units {T : Type} [TopologicalSpace T]
    [CompactSpace T] (e : T → qbarˣ) (he : IsLocallyConstant e) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ t : T, ∀ ι : qbar →+* Qpbar p,
      ι (e t).val ∈ unram p ∧ ‖ι (e t).val‖ = 1 := by
  let : TopologicalSpace qbarˣ := ⊥
  let : DiscreteTopology qbarˣ := ⟨rfl⟩
  have hr : (Set.range e).Finite := (isCompact_range he.continuous).finite_of_discrete
  filter_upwards [finite_globalUnits_eventually_unramified_units hr] with p hp t ι
  exact hp (e t) ⟨t,rfl⟩ ι


end CasselsArithmeticSpreadScratch

namespace CasselsInertiaSpreadScratch

variable (F : IntermediateField ℚ ℂ) [NumberField F]

omit [NumberField F] in
/-- The arguments of a locally constant global cochain become invariant under
translated local inertia in every coordinate away from finitely many rational primes. -/
theorem globalCochain_arguments_eventually_invariant {D Y : Type}
    (f : (D → GK F) → Y) (hf : IsLocallyConstant f) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ i : qbar →+* Qpbar p,
      ∀ x t : D → localGal F i, (∀ k, (t k : GQp p) ∈ inertia p) →
        f (fun k => resK F i (x k * t k)) = f (fun k => resK F i (x k)) := by
  obtain ⟨N,hN⟩ := FiniteCochainScratch.locallyConstant_tuple_uniform f hf
  have hN₀ : (N : Set (GK F)) ∈ 𝓝 1 := N.isOpen'.mem_nhds N.one_mem
  filter_upwards [eventually_resK_mem F hN₀] with p hp i x t ht
  have hxt : (fun k => resK F i (x k * t k)) =
      (fun k => resK F i (x k)) * (fun k => resK F i (t k)) := by
    funext k
    exact map_mul (resK F i) (x k) (t k)
  rw [hxt]
  exact hN (fun k => resK F i (x k)) (fun k => resK F i (t k)) (fun k => hp i (t k) (ht k))

/-- The two uniform good-prime requirements for the actual localized correction
cochain: argument invariance under actual inertia, and unit values in the maximal
unramified field under the transported completion embedding. -/
theorem localizedCochain_eventually_unramified {D : Type}
    (f : (D → GK F) → qbarˣ) (hf : IsLocallyConstant f) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ i : qbar →+* Qpbar p,
      ∃ (e : AlgebraicClosure (pPlace F i).place.Completion ≃+* Qpbar p)
        (he : ∀ x : (pPlace F i).place.Completion,
          e (algebraMap (pPlace F i).place.Completion _ x) = completionPadicEmbedding F i x),
      (∀ x t : D → Field.absoluteGaloisGroup (pPlace F i).place.Completion,
        (∀ k, padicClosureAut F e he (t k) ∈ inertia p) →
        f (fun k => gkPlaceRestriction F (pPlace F i).place (x k * t k)) =
          f (fun k => gkPlaceRestriction F (pPlace F i).place (x k))) ∧
      (∀ x : D → Field.absoluteGaloisGroup (pPlace F i).place.Completion,
        let a := (f (fun k => gkPlaceRestriction F (pPlace F i).place (x k))).val
        carriedPoint F e a ∈ unram p ∧ ‖carriedPoint F e a‖ = 1) := by
  filter_upwards
    [globalCochain_arguments_eventually_invariant F f hf,
      CasselsArithmeticSpreadScratch.globalCochain_values_eventually_unramified_units f hf]
    with p hp hval i
  obtain ⟨e,he⟩ := exists_padicClosureEquiv F i
  refine ⟨e,he,?_ ,?_⟩
  · intro x t ht
    let j := carriedPoint F e
    let tr := padicClosureLocal F e he
    have h := hp j (fun k => tr (x k)) (fun k => tr (t k)) ht
    have hr (g : Field.absoluteGaloisGroup (pPlace F i).place.Completion) :
        resK F j (tr g) = gkPlaceRestriction F (pPlace F i).place g :=
      padicClosureLocal_res F e he g
    simpa only [map_mul, hr] using h
  · intro x
    exact hval (fun k => gkPlaceRestriction F (pPlace F i).place (x k)) (carriedPoint F e)



/-- One genuine finite Galois number field captures both the arguments (through
its fixing group) and values of a locally constant global unit cochain. -/
theorem globalCochain_finiteGaloisModel {D : Type}
    (f : (D → GK F) → qbarˣ) (hf : IsLocallyConstant f) :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ IsGalois ℚ L ∧ F ≤ L ∧
      (∀ x t : D → GK F, (∀ k, (t k : GQ) ∈ GK L) → f (x * t) = f x) ∧
      ∀ x, ((f x).val : ℂ) ∈ L := by
  obtain ⟨N,hN⟩ := FiniteCochainScratch.locallyConstant_tuple_uniform f hf
  let : TopologicalSpace qbarˣ := ⊥
  let : DiscreteTopology qbarˣ := ⟨rfl⟩
  have hr : (Set.range f).Finite := (isCompact_range hf.continuous).finite_of_discrete
  have hN₀ : (N : Set (GK F)) ∈ 𝓝 1 := N.isOpen'.mem_nhds N.one_mem
  have hval : ∀ᶠ g : GK F in 𝓝 1, ∀ a ∈ Set.range f, (g : GQ) a.val = a.val := by
    apply (Filter.eventually_all_finite hr).2
    intro a _
    have ha := eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic a.val) (1 : GQ)
    exact (continuous_subtype_val.continuousAt (x := (1 : GK F))).eventually
      (ha.mono fun s hs => hs)
  obtain ⟨L,hLF,hLG,hFL,hfix⟩ := exists_galois_GK_subset' F (inter_mem hN₀ hval)
  let : NumberField L := hLF
  refine ⟨L,hLF,hLG,hFL,?_ ,?_⟩
  · intro x t ht
    refine hN x t (fun k => ?_)
    let z : GK L := ⟨(t k : GQ),ht k⟩
    exact (hfix z).1
  · intro x
    apply (forall_GK_apply_eq_iff L).1
    intro s hs
    exact (hfix ⟨s,hs⟩).2 (f x) ⟨x,rfl⟩

/-- The single global model is unramified in all localizations away from finitely
many rational primes; its transported cochain values are units there. -/
theorem globalCochain_unramifiedFiniteModel {D : Type}
    (f : (D → GK F) → qbarˣ) (hf : IsLocallyConstant f) :
    ∃ L : IntermediateField ℚ ℂ, ∃ hL : NumberField L, IsGalois ℚ L ∧
      ∃ h : F ≤ L,
      (∀ x t : D → GK F, (∀ k, (t k : GQ) ∈ GK L) → f (x * t) = f x) ∧
      letI := hL
      ∀ᶠ p : Nat.Primes in cofinite, ∀ i : qbar →+* Qpbar p,
      (finPlace L i).relE (inc h) = 1 ∧
      ∀ x, i (f x).val ∈ localField L i ∧ ‖i (f x).val‖ = 1 := by
  obtain ⟨L,hLF,hLG,hFL,harg,hvalue⟩ := globalCochain_finiteGaloisModel F f hf
  let : NumberField L := hLF
  refine ⟨L,hLF,hLG,hFL,harg,?_⟩
  filter_upwards [eventually_inertia_le L,
    CasselsArithmeticSpreadScratch.globalCochain_values_eventually_unramified_units f hf]
    with p hp hunits i
  have hLe := (inertia_le_localGal_iff L i).1 (hp i)
  have hFe := (inertia_le_localGal_iff F i).1
    ((hp i).trans (localGal_antitone i hFL))
  have e := FinPlace.e_eq (comap_finPlace i hFL)
  rw [hLe,hFe,one_mul] at e
  exact ⟨e.symm,fun x => ⟨emb_mem_localField L i _ (hvalue x),(hunits x i).2⟩⟩


end CasselsInertiaSpreadScratch

open CategoryTheory
open TruthMines.Core.NumberTheory.Arith
open Place
open Rep.FiniteCyclicGroup
open Filter TruthMines.Core.NumberTheory.Transcendence
open scoped Classical Topology

noncomputable section

namespace CasselsUnitInflationScratch

section FiniteCyclic

variable (B T : Type) [Field B] [Field T] [Algebra B T]
  [FiniteDimensional B T] [IsGalois B T] [IsCyclic Gal(T/B)]

local instance : CommGroup Gal(T/B) := IsCyclic.commGroup

abbrev A := Rep.ofAlgebraAutOnUnits B T

abbrev GalFixed (g : Gal(T/B)) :=
  LinearMap.ker (Rep.applyAsHom (A B T) g - 𝟙 (A B T)).hom.toLinearMap

def baseCycle (g : Gal(T/B)) : Additive Bˣ →+ GalFixed B T g where
  toFun b := ⟨(show A B T from Additive.ofMul (Units.map (algebraMap B T).toMonoidHom b.toMul)), by
    apply LinearMap.mem_ker.mpr
    change ((A B T).ρ g _ - _) = 0
    apply sub_eq_zero.mpr
    apply congrArg Additive.ofMul
    apply Units.ext
    exact g.commutes b.toMul.val⟩
  map_zero' := Subtype.ext (congrArg Additive.ofMul (map_one (Units.map (algebraMap B T).toMonoidHom)))
  map_add' x y := Subtype.ext (congrArg Additive.ofMul
    (map_mul (Units.map (algebraMap B T).toMonoidHom) x.toMul y.toMul))

theorem baseCycle_surjective (g : Gal(T/B)) (hg : ∀ z, z ∈ Subgroup.zpowers g) :
    Function.Surjective (baseCycle B T g) := by
  intro z
  have hz := LinearMap.mem_ker.mp z.prop
  change (A B T).ρ g z.val - z.val = 0 at hz
  have hfix : z.val.toMul ∈ (MAction.field B T).fixed := by
    rw [← MAction.ker_D _ hg]
    let u : Additive Tˣ := z.val
    change (MAction.field B T).D g u.toMul = 1
    exact (MAction.D_apply (MAction.field B T) g u.toMul).trans
      (div_eq_one.mpr (congrArg Additive.toMul (sub_eq_zero.mp hz).symm))
  rw [MAction.field_fixed] at hfix
  obtain ⟨b,hb⟩ := hfix
  exact ⟨Additive.ofMul b, Subtype.ext (congrArg Additive.ofMul hb)⟩

omit [IsCyclic Gal(T/B)] in
theorem repNorm_units (x : A B T) :
    ((A B T).norm.asHom.hom x).toMul =
      Units.map (algebraMap B T).toMonoidHom (Units.map (Algebra.norm B) x.toMul) := by
  refine Eq.trans ?_ (MAction.field_N B T x.toMul)
  rw [Rep.norm_apply, Representation.norm, LinearMap.sum_apply]
  let f : Gal(T/B) → Additive Tˣ := fun d => (A B T).ρ d x
  change (∑ d, f d).toMul = (MAction.field B T).N (show Additive Tˣ from x).toMul
  rw [toMul_sum, MAction.N_apply]
  rfl

def localCyclicClass (g : Gal(T/B)) (hg : ∀ z, z ∈ Subgroup.zpowers g) :
    Additive Bˣ →+ groupCohomology (A B T) 2 :=
  (groupCohomologyπEven (A B T) g hg 2 (by decide)).hom.toAddMonoidHom.comp (baseCycle B T g)

theorem localCyclicClass_surjective (g : Gal(T/B)) (hg : ∀ z, z ∈ Subgroup.zpowers g) :
    Function.Surjective (localCyclicClass B T g hg) := by
  let S := Rep.FiniteCyclicGroup.normHomCompSub (A B T) g
  have h₁ := (ModuleCat.epi_iff_surjective (ShortComplex.moduleCatCyclesIso S).inv).mp
    (inferInstance : Epi (ShortComplex.moduleCatCyclesIso S).inv)
  have h₂ := (ModuleCat.epi_iff_surjective S.homologyπ).mp inferInstance
  let e := groupCohomologyIsoEven (A B T) g hg 2 (by decide : Even 2)
  have h₃ := (ModuleCat.epi_iff_surjective e.inv).mp inferInstance
  exact (h₃.comp (h₂.comp h₁)).comp (baseCycle_surjective B T g hg)

theorem localCyclicClass_eq_zero_iff (g : Gal(T/B)) (hg : ∀ z, z ∈ Subgroup.zpowers g)
    (x : Additive Bˣ) :
    localCyclicClass B T g hg x = 0 ↔
      x.toMul ∈ (Units.map (Algebra.norm B (S := T))).range := by
  change groupCohomologyπEven (A B T) g hg 2 (by decide) (baseCycle B T g x) = 0 ↔ _
  rw [groupCohomologyπEven_eq_zero_iff]
  change (∃ y : A B T, (A B T).norm.asHom.hom y =
    Additive.ofMul (Units.map (algebraMap B T).toMonoidHom x.toMul)) ↔ _
  constructor
  · rintro ⟨y,hy⟩
    have h := congrArg Additive.toMul hy
    rw [repNorm_units] at h
    exact ⟨y.toMul, Units.map_injective (algebraMap B T).injective h⟩
  · rintro ⟨y,hy⟩
    refine ⟨Additive.ofMul y, ?_⟩
    apply Additive.toMul.injective
    exact (repNorm_units B T (show A B T from Additive.ofMul y)).trans
      (congrArg (Units.map (algebraMap B T).toMonoidHom) hy)

end FiniteCyclic


section UnitCohomology

variable {G : Type} [CommGroup G] [Fintype G]
  (V : Rep ℤ G) (g : G)

theorem evenH2_subsingleton_of_norm (hg : ∀ z, z ∈ Subgroup.zpowers g)
    (hn : ∀ x : V, V.ρ g x = x → ∃ y : V, V.norm.asHom.hom y = x) :
    Subsingleton (groupCohomology V 2) := by
  let S := Rep.FiniteCyclicGroup.normHomCompSub V g
  have h₁ := (ModuleCat.epi_iff_surjective (ShortComplex.moduleCatCyclesIso S).inv).mp
    (inferInstance : Epi (ShortComplex.moduleCatCyclesIso S).inv)
  have h₂ := (ModuleCat.epi_iff_surjective S.homologyπ).mp inferInstance
  let e := groupCohomologyIsoEven V g hg 2 (by decide : Even 2)
  have h₃ := (ModuleCat.epi_iff_surjective e.inv).mp inferInstance
  have ht : Function.Surjective (groupCohomologyπEven V g hg 2 (by decide)) :=
    h₃.comp (h₂.comp h₁)
  have h0 (a : groupCohomology V 2) : a = 0 := by
    obtain ⟨x,rfl⟩ := ht a
    apply (groupCohomologyπEven_eq_zero_iff V g hg 2 (by decide) x).2
    have hx := LinearMap.mem_ker.mp x.prop
    change V.ρ g x.val - x.val = 0 at hx
    exact hn x.val (sub_eq_zero.mp hx)
  exact ⟨fun a b => (h0 a).trans (h0 b).symm⟩

end UnitCohomology


section FiniteInflation

variable (B T : Type) [Field B] [Field T] [Algebra B T]
  [FiniteDimensional B T] [IsGalois B T]

def restrictClosure (j : T →ₐ[B] AlgebraicClosure B) :
    Field.absoluteGaloisGroup B →* Gal(T/B) :=
  letI : Algebra T (AlgebraicClosure B) := j.toAlgebra
  letI : IsScalarTower B T (AlgebraicClosure B) := IsScalarTower.of_algebraMap_eq
    (fun x => (j.commutes x).symm)
  AlgEquiv.restrictNormalHom T

abbrev closureAut (s : Field.absoluteGaloisGroup B) :
    AlgebraicClosure B ≃ₐ[B] AlgebraicClosure B := s

omit [FiniteDimensional B T] in
theorem restrictClosure_commutes (j : T →ₐ[B] AlgebraicClosure B)
    (s : Field.absoluteGaloisGroup B) (x : T) :
    j (restrictClosure B T j s x) = closureAut B s (j x) := by
  let : Algebra T (AlgebraicClosure B) := j.toAlgebra
  let : IsScalarTower B T (AlgebraicClosure B) := IsScalarTower.of_algebraMap_eq
    (fun u => (j.commutes u).symm)
  exact (closureAut B s).restrictNormal_commutes T x

theorem restrictClosure_locallyConstant (j : T →ₐ[B] AlgebraicClosure B) :
    IsLocallyConstant (restrictClosure B T j) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro s
  let b := Module.finBasis B T
  have h (k : Fin (Module.finrank B T)) :
      ∀ᶠ t : Field.absoluteGaloisGroup B in 𝓝 s, closureAut B t (j (b k)) = closureAut B s (j (b k)) :=
    eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic (j (b k))) (closureAut B s)
  filter_upwards [Filter.eventually_all.mpr h] with t ht
  have hl : (restrictClosure B T j t).toLinearMap = (restrictClosure B T j s).toLinearMap := by
    apply b.ext
    intro k
    apply j.injective
    change j ((restrictClosure B T j t) (b k)) = j ((restrictClosure B T j s) (b k))
    rw [restrictClosure_commutes,restrictClosure_commutes]
    exact ht k
  exact AlgEquiv.ext fun x => LinearMap.congr_fun hl x

end FiniteInflation

section Place

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsGalois K L] {v : FinPlace K} {w : FinPlace L}
  (h : (fin w).comap (algebraMap K L) = fin v)

local notation "Bv" => Place.Completion (Place.fin v)
local notation "Tw" => Place.Completion (Place.fin w)

abbrev localRep :=
  letI := mapAlgebra _ h
  Rep.ofAlgebraAutOnUnits Bv Tw

/-- At an unramified finite place, the kernel of the natural finite cyclic degree-two
class map from the base-field units is exactly the valuation congruence. -/
theorem unramifiedFiniteClass (he : w.relE (algebraMap K L) = 1) :
    ∃ τ : Additive Bvˣ →+ groupCohomology (localRep h) 2,
      Function.Surjective τ ∧
      ∀ x, τ x = 0 ↔ (w.relF (algebraMap K L) : ℤ) ∣ v.ord x.toMul := by
  let := mapAlgebra _ h
  let := mapAlgebra_finite _ h
  let := mapAlgebra_isGalois h
  let : IsCyclic (MulAction.stabilizer Gal(L/K) (fin w)) := FinPlace.isCyclic_stabilizer he
  let : IsCyclic Gal(Tw/Bv) := isCyclic_of_surjective _ (stabilizerEquiv h).surjective
  obtain ⟨s,hs⟩ := FinPlace.exists_isArithFrobAt K w
  let sg : MulAction.stabilizer Gal(L/K) (fin w) := ⟨s,FinPlace.mem_stabilizer_of_isArithFrobAt hs⟩
  let g := stabilizerEquiv h sg
  have hg (z : Gal(Tw/Bv)) : z ∈ Subgroup.zpowers g := by
    obtain ⟨a,rfl⟩ := (stabilizerEquiv h).surjective z
    have ha : a.val ∈ Subgroup.zpowers s :=
      FinPlace.stabilizer_of_isArithFrobAt he hs ▸ a.prop
    obtain ⟨n,hn⟩ := ha
    refine ⟨n,?_⟩
    change (stabilizerEquiv h sg) ^ n = stabilizerEquiv h a
    rw [← map_zpow]
    exact congrArg (stabilizerEquiv h) (Subtype.ext hn)
  refine ⟨localCyclicClass Bv Tw g hg, localCyclicClass_surjective Bv Tw g hg,?_⟩
  intro x
  rw [localCyclicClass_eq_zero_iff]
  exact CFT.norm_iff_unram_of_isCyclic h he x.toMul

/-- The relative unramified finite-place group is exactly the residue-degree
valuation quotient. No absolute invariant or arithmetic Frobenius choice is
asserted in this finite-level bridge. -/
theorem unramifiedFiniteH2_zmod (he : w.relE (algebraMap K L) = 1) :
    ∃ (τ : Additive Bvˣ →+ groupCohomology (localRep h) 2)
      (e : groupCohomology (localRep h) 2 ≃+ ZMod (w.relF (algebraMap K L))),
      Function.Surjective τ ∧
      ∀ x : Additive Bvˣ, e (τ x) = (v.ord x.toMul : ℤ) := by
  obtain ⟨τ,hτ,hτ₀⟩ := unramifiedFiniteClass h he
  let f := w.relF (algebraMap K L)
  let t : Additive Bvˣ →+ ZMod f :=
    { toFun x := (v.ord x.toMul : ℤ)
      map_zero' := by change ((v.ord 1 : ℤ) : ZMod f) = 0; simp
      map_add' x y := by
        change ((v.ord (x.toMul * y.toMul) : ℤ) : ZMod f) =
          (v.ord x.toMul : ℤ) + (v.ord y.toMul : ℤ)
        rw [FinPlace.ord_mul, Int.cast_add] }
  have ht (x : Additive Bvˣ) : t x = 0 ↔ (f : ℤ) ∣ v.ord x.toMul :=
    ZMod.intCast_zmod_eq_zero_iff_dvd _ _
  have hk : τ.ker ≤ t.ker := fun x hx => (ht x).2 ((hτ₀ x).1 hx)
  let φ := τ.liftOfSurjective hτ ⟨t,hk⟩
  have hφ (x : Additive Bvˣ) : φ (τ x) = t x :=
    τ.liftOfRightInverse_comp_apply (Function.surjInv hτ) (Function.rightInverse_surjInv hτ) ⟨t,hk⟩ x
  have hbij : Function.Bijective φ := by
    constructor
    · apply (injective_iff_map_eq_zero φ).2
      intro y hy
      obtain ⟨x,rfl⟩ := hτ y
      rw [hφ] at hy
      exact (hτ₀ x).2 ((ht x).1 hy)
    · intro z
      obtain ⟨i,hi⟩ := ZMod.intCast_surjective z
      obtain ⟨a,ha⟩ := v.ord_surjective i
      refine ⟨τ (Additive.ofMul a),?_⟩
      rw [hφ]
      change (v.ord a : ZMod f) = z
      rw [ha]
      exact hi
  exact ⟨τ,AddEquiv.ofBijective φ hbij,hτ,hφ⟩


abbrev valuationUnits (u : FinPlace L) := u.ordHom.ker

theorem ord_galois_action
    (g : letI := mapAlgebra _ h; Gal(Tw/Bv)) (x : Twˣ) :
    letI := mapAlgebra _ h
    w.ord (MAction.field Bv Tw g x) = w.ord x := by
  let := mapAlgebra _ h
  obtain ⟨a,ha⟩ := (stabilizerEquiv h).surjective g
  rw [← ha]
  apply (w.ord_eq_iff ..).2
  rw [← w.norm_eq x]
  change ‖(stabilizerEquiv h a) x.val‖ = ‖x.val‖
  rw [stabilizerEquiv_apply]
  exact (map_isometry _ (stabilizer_comap a)).norm_map_of_map_zero (map_zero _) _

/-- The actual valuation-zero subgroup with its induced action. -/
abbrev valuationUnitAction :
    letI := mapAlgebra _ h
    MulDistribMulAction Gal(Tw/Bv) (valuationUnits w) := by
  let := mapAlgebra _ h
  let ρ := MAction.field Bv Tw
  exact
    { smul := fun g x => ⟨ρ g x.val, by
        change Multiplicative.ofAdd (w.ord (ρ g x.val)) = 1
        rw [ord_galois_action h g]
        exact x.prop⟩
      one_smul := fun x => Subtype.ext (congrArg (fun f : Monoid.End Twˣ => f x.val) (map_one ρ))
      mul_smul := fun g k x =>
        Subtype.ext (congrArg (fun f : Monoid.End Twˣ => f x.val) (map_mul ρ g k))
      smul_one := fun g => Subtype.ext (map_one (ρ g))
      smul_mul := fun g x y => Subtype.ext (map_mul (ρ g) x.val y.val) }

abbrev valuationUnitRep :
    letI := mapAlgebra _ h
    Rep ℤ Gal(Tw/Bv) :=
  letI := mapAlgebra _ h
  letI := valuationUnitAction h
  Rep.ofMulDistribMulAction Gal(Tw/Bv) (valuationUnits w)

def valuationUnitIncl :
    letI := mapAlgebra _ h
    valuationUnitRep h ⟶ localRep h :=
  letI := mapAlgebra _ h
  Rep.ofHom ⟨(valuationUnits w).subtype.toAdditive.toIntLinearMap,fun _ => rfl⟩

theorem unramified_norm_of_unit (he : w.relE (algebraMap K L) = 1)
    (x : Bvˣ) (hx : v.ord x = 0) :
    ∃ y : Twˣ, w.ord y = 0 ∧ normMap h y = x := by
  let : IsCyclic (MulAction.stabilizer Gal(L/K) (fin w)) := FinPlace.isCyclic_stabilizer he
  obtain ⟨y,hy⟩ := (CFT.norm_iff_unram_of_isCyclic h he x).2 (by rw [hx]; exact dvd_zero _)
  have h₀ : (w.relF (algebraMap K L) : ℤ) * w.ord y = 0 := by
    rw [← FinPlace.ord_normMap h y,hy,hx]
  exact ⟨y,(mul_eq_zero.mp h₀).resolve_left
    (Int.natCast_ne_zero.mpr (w.relF_pos (algebraMap K L)).ne'),hy⟩

/-- At a finite unramified completion extension, the genuine degree-two group
cohomology of valuation units vanishes. -/
theorem unramified_valuationUnit_H2_zero (he : w.relE (algebraMap K L) = 1) :
    Subsingleton (groupCohomology (valuationUnitRep h) 2) := by
  let := mapAlgebra _ h
  let := mapAlgebra_finite _ h
  let := mapAlgebra_isGalois h
  let : IsCyclic Gal(Tw/Bv) := FinPlace.isCyclic_localGal h he
  let : CommGroup Gal(Tw/Bv) := IsCyclic.commGroup
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := Gal(Tw/Bv))
  apply evenH2_subsingleton_of_norm (valuationUnitRep h) g hg
  intro x hx
  let x' : valuationUnits w := (show Additive (valuationUnits w) from x).toMul
  have hfixed : x'.val ∈ (MAction.field Bv Tw).fixed := by
    rw [← MAction.ker_D _ hg]
    change (MAction.field Bv Tw).D g x'.val = 1
    have hxe : (MAction.field Bv Tw) g x'.val = x'.val :=
      congrArg (fun a : valuationUnitRep h =>
        ((show Additive (valuationUnits w) from a).toMul : Twˣ)) hx
    exact (MAction.D_apply (MAction.field Bv Tw) g x'.val).trans (div_eq_one.mpr hxe.symm)
  rw [MAction.field_fixed] at hfixed
  obtain ⟨a,ha⟩ := hfixed
  change mapUnits h a = x'.val at ha
  have hw : w.ord (mapUnits h a) = 0 := by
    rw [ha]
    exact x'.prop
  rw [FinPlace.ord_mapUnits h,he,Nat.cast_one,one_mul] at hw
  obtain ⟨b,hb,hba⟩ := unramified_norm_of_unit h he a hw
  let b' : valuationUnitRep h := Additive.ofMul (⟨b,hb⟩ : valuationUnits w)
  refine ⟨b',?_⟩
  have hi : Function.Injective (valuationUnitIncl h).hom := fun y z hyz =>
    Additive.toMul.injective (Subtype.ext (congrArg Additive.toMul hyz))
  apply hi
  have hc : (localRep h).norm.asHom.hom ((valuationUnitIncl h).hom b') =
      (valuationUnitIncl h).hom ((valuationUnitRep h).norm.asHom.hom b') :=
    Rep.norm_comm_apply (valuationUnitIncl h) b'
  rw [← hc]
  apply Additive.toMul.injective
  change ((localRep h).norm.asHom.hom (Additive.ofMul b)).toMul = x'.val
  exact (repNorm_units Bv Tw (Additive.ofMul b)).trans
    ((congrArg (mapUnits h) hba).trans ha)

/-- A valuation-unit two-cocycle on a finite unramified group becomes a literal
locally constant coboundary on the actual absolute Galois group of the completion. -/
theorem unramified_unit_cocycle_inflation (he : w.relE (algebraMap K L) = 1)
    (j : letI := mapAlgebra _ h; Tw →ₐ[Bv] AlgebraicClosure Bv)
    (z : groupCohomology.cocycles₂ (valuationUnitRep h)) :
    ∃ u : Field.absoluteGaloisGroup Bv → Additive (AlgebraicClosure Bv)ˣ,
      IsLocallyConstant u ∧
      letI := mapAlgebra _ h
      letI := mapAlgebra_finite _ h
      letI := mapAlgebra_isGalois h
      let q := restrictClosure Bv Tw j
      let V : Rep ℤ (Field.absoluteGaloisGroup Bv) :=
        Rep.ofAlgebraAutOnUnits Bv (AlgebraicClosure Bv)
      let f := (Units.map j.toRingHom.toMonoidHom).comp (valuationUnits w).subtype
      ∀ s t : Field.absoluteGaloisGroup Bv,
        (show Additive (AlgebraicClosure Bv)ˣ from V.ρ s (u t)) - u (s * t) + u s =
        Additive.ofMul (f (show Additive (valuationUnits w) from z (q s,q t)).toMul) := by
  let := mapAlgebra _ h
  let := mapAlgebra_finite _ h
  let := mapAlgebra_isGalois h
  let : Subsingleton (groupCohomology (valuationUnitRep h) 2) :=
    unramified_valuationUnit_H2_zero h he
  obtain ⟨b,hb⟩ := (groupCohomology.H2π_eq_zero_iff z).1 (Subsingleton.elim _ _)
  let q := restrictClosure Bv Tw j
  let f : valuationUnitRep h →+ Additive (AlgebraicClosure Bv)ˣ :=
    ((Units.map j.toRingHom.toMonoidHom).comp (valuationUnits w).subtype).toAdditive
  let V : Rep ℤ (Field.absoluteGaloisGroup Bv) :=
    Rep.ofAlgebraAutOnUnits Bv (AlgebraicClosure Bv)
  let u (s) := f (b (q s))
  refine ⟨u,?_ ,?_⟩
  · have hq := restrictClosure_locallyConstant Bv Tw j
    rw [IsLocallyConstant.iff_eventually_eq] at hq ⊢
    intro s
    exact (hq s).mono fun t ht => congrArg (fun d => f (b d)) ht
  change ∀ s t : Field.absoluteGaloisGroup Bv,
    (show Additive (AlgebraicClosure Bv)ˣ from V.ρ s (f (b (q t)))) -
      f (b (q (s*t))) + f (b (q s)) = f (z (q s,q t))
  intro s t
  have hh : (show Additive (AlgebraicClosure Bv)ˣ from V.ρ s (f (b (q t)))) =
      f ((valuationUnitRep h).ρ (q s) (b (q t))) := by
    apply congrArg Additive.ofMul
    apply Units.ext
    exact (restrictClosure_commutes Bv Tw j s _).symm
  have hz := congrFun hb (q s,q t)
  change (valuationUnitRep h).ρ (q s) (b (q t)) - b (q s*q t) + b (q s) = z (q s,q t) at hz
  rw [hh,map_mul]
  exact ((map_add f _ _).trans
    (congrArg (fun y => y + f (b (q s))) (map_sub f _ _))).symm.trans (congrArg f hz)

end Place


end CasselsUnitInflationScratch
open CategoryTheory ContRepresentation TopRep ContinuousMap
open scoped BigOperators

noncomputable section

namespace NativeBarScratch

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def resolutionEval (X : TopRep ℤ G) :
    (n : ℕ) → (_ : resolutionX X n) → (Fin n → G) → X
  | 0, c, _ => c
  | n+1, c, q => resolutionEval X n (c (q 0)) (fun i => q i.succ)

theorem resolutionEval_sub (X : TopRep ℤ G) (n : ℕ) (a b : resolutionX X n) (q : Fin n → G) :
    resolutionEval X n (a - b) q = resolutionEval X n a q - resolutionEval X n b q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [resolutionEval, ContinuousMap.sub_apply, ih]

theorem resolutionEval_injective (X : TopRep ℤ G) (n : ℕ) :
    Function.Injective (resolutionEval X n) := by
  induction n with
  | zero =>
    intro a b h
    exact congrFun h (fun i => Fin.elim0 i)
  | succ n ih =>
    intro a b h
    apply ContinuousMap.ext
    intro x
    apply ih
    funext q
    simpa [resolutionEval, Fin.cons_zero, Fin.cons_succ] using congrFun h (Fin.cons x q)

theorem resolutionEval_action (X : TopRep ℤ G) (n : ℕ) (g : G)
    (a : resolutionX X n) (q : Fin n → G) :
    resolutionEval X n ((resolutionX X n).ρ g a) q =
      X.ρ g (resolutionEval X n a (fun i => g⁻¹ * q i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [resolutionEval]
    change resolutionEval X n ((resolutionX X n).ρ g (a (g⁻¹ * q 0))) (fun i => q i.succ) = _
    exact ih _ _

theorem resolutionEval_d_succ (X : TopRep ℤ G) (n : ℕ) (a : resolutionX X (n+1))
    (q : Fin (n+2) → G) :
    resolutionEval X (n+2) ((d X (n+1)).hom a) q =
      resolutionEval X (n+1) a (fun i => q i.succ) -
      resolutionEval X (n+1) ((d X n).hom (a (q 0))) (fun i => q i.succ) := by
  rw [hom_d_succ]
  change resolutionEval X (n+2)
    (ContinuousMap.const G a - ((d X n).hom : ContinuousMap _ _).comp a) q = _
  rw [resolutionEval_sub]
  rfl

theorem resolutionEval_d (X : TopRep ℤ G) (n : ℕ) (a : resolutionX X n)
    (q : Fin (n+1) → G) :
    resolutionEval X (n+1) ((d X n).hom a) q =
      ∑ i : Fin (n+1), (-1 : ℤ)^i.val • resolutionEval X n a (fun j => q (i.succAbove j)) := by
  induction n with
  | zero => simp [resolutionEval, d_zero]
  | succ n ih =>
    rw [resolutionEval_d_succ, ih]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.succAbove_zero]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
    congr 1
    simp only [resolutionEval, Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero i)]
    apply congrArg (fun t => (-1 : ℤ)^i.val • resolutionEval X n (a (q 0)) t)
    funext j
    by_cases h : i ≤ j.castSucc
    · rw [Fin.succAbove_of_le_castSucc _ _ h, Fin.succAbove_of_le_castSucc _ _
        ((Fin.succ_le_succ_iff).2 h)]
    · have h₁ : j.castSucc < i := lt_of_not_ge h
      rw [Fin.succAbove_of_castSucc_lt _ _ h₁, Fin.succAbove_of_castSucc_lt _ _
        ((Fin.succ_lt_succ_iff).2 h₁)]
      rfl

theorem continuous_resolutionEval [LocallyCompactSpace G] (X : TopRep ℤ G) (n : ℕ) :
    Continuous (fun z : (resolutionX X n) × (Fin n → G) => resolutionEval X n z.1 z.2) := by
  induction n with
  | zero => exact continuous_fst
  | succ n ih =>
    let T (z : (resolutionX X (n+1)) × (Fin (n+1) → G)) :
        (resolutionX X n) × (Fin n → G) := (z.1 (z.2 0), fun i => z.2 i.succ)
    have hT : Continuous T := by
      refine Continuous.prodMk ?_ ?_
      · exact continuous_eval.comp
          (continuous_fst.prodMk ((continuous_apply (0 : Fin (n+1))).comp continuous_snd))
      · exact continuous_pi (fun i => (continuous_apply i.succ).comp continuous_snd)
    exact ih.comp hT


variable {X₁ X₂ Y₁ Y₂ : Type} [TopologicalSpace X₁] [TopologicalSpace X₂]
    [TopologicalSpace Y₁] [TopologicalSpace Y₂]

def mapCongrHomeomorph (e : X₁ ≃ₜ X₂) (e' : Y₁ ≃ₜ Y₂) :
    C(X₁,Y₁) ≃ₜ C(X₂,Y₂) where
  toEquiv := e.continuousMapCongr e'
  continuous_toFun := by
    change Continuous fun f : C(X₁,Y₁) =>
      (⟨e',e'.continuous⟩ : C(Y₁,Y₂)).comp (f.comp ⟨e.symm,e.symm.continuous⟩)
    exact (continuous_postcomp _).comp (continuous_precomp _)
  continuous_invFun := by
    change Continuous fun f : C(X₂,Y₂) =>
      (⟨e'.symm,e'.symm.continuous⟩ : C(Y₂,Y₁)).comp (f.comp ⟨e,e.continuous⟩)
    exact (continuous_postcomp _).comp (continuous_precomp _)

def splitTuple (n : ℕ) : (Fin (n+1) → G) ≃ₜ G × (Fin n → G) where
  toFun q := (q 0, fun i => q i.succ)
  invFun q := Fin.cons q.1 q.2
  left_inv q := funext fun j => Fin.cases (by simp) (fun i => by simp) j
  right_inv q := Prod.ext (by simp) (funext fun i => by simp)
  continuous_toFun := (continuous_apply (0 : Fin (n+1))).prodMk
    (continuous_pi (fun j => continuous_apply j.succ))
  continuous_invFun := by
    apply continuous_pi
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa only [Fin.cons_zero] using
        (continuous_fst : Continuous (Prod.fst : G × (Fin n → G) → G))
    · simpa only [Fin.cons_succ, Function.comp_def] using
        ((continuous_apply i).comp (continuous_snd :
          Continuous (Prod.snd : G × (Fin n → G) → Fin n → G)))

/-- The finite product presentation of Mathlib's iterated coinduced coefficient object. -/
def resolutionHomeomorph [LocallyCompactSpace G] (X : TopRep ℤ G) :
    (n : ℕ) → ↥(resolutionX X n) ≃ₜ C(Fin n → G, X)
  | 0 => by
    letI : Unique (Fin 0 → G) := ⟨⟨fun i => Fin.elim0 i⟩,fun q => funext (fun i => Fin.elim0 i)⟩
    exact Homeomorph.continuousMapOfUnique
  | n+1 =>
    ((mapCongrHomeomorph (Homeomorph.refl G) (resolutionHomeomorph X n)).trans
      (Homeomorph.curry (X := G) (Y := Fin n → G) (Z := X)).symm).trans
        (mapCongrHomeomorph (splitTuple (G := G) n).symm (Homeomorph.refl X))

theorem resolutionHomeomorph_apply [LocallyCompactSpace G] (X : TopRep ℤ G) (n : ℕ)
    (c : resolutionX X n) (q : Fin n → G) :
    resolutionHomeomorph X n c q = resolutionEval X n c q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change resolutionHomeomorph X n (c (q 0)) (fun i => q i.succ) =
      resolutionEval X n (c (q 0)) (fun i => q i.succ)
    exact ih _ _

theorem homogeneousCochain_eval_surj [LocallyCompactSpace G] (X : TopRep.{0,0,0} ℤ G) (n : ℕ)
    (f : C(Fin (n+1) → G, X))
    (he : ∀ g q, X.ρ g (f (fun i => g⁻¹ * q i)) = f q) :
    ∃ c : (homogeneousCochains X).X n, ∀ q, resolutionEval X (n+1) c.val q = f q := by
  let e := resolutionHomeomorph X (n+1)
  let r := e.symm f
  have hr (q : Fin (n+1) → G) : resolutionEval X (n+1) r q = f q := by
    rw [← resolutionHomeomorph_apply]
    exact congrFun (congrArg (fun u : C(Fin (n+1) → G, X) => ⇑u) (e.apply_symm_apply f)) q
  refine ⟨⟨r,?_⟩,hr⟩
  intro g
  apply resolutionEval_injective X (n+1)
  funext q
  rw [resolutionEval_action,hr,hr]
  exact he g q


end NativeBarScratch

namespace CasselsNativeResidualScratch

open CategoryTheory TopRep ContinuousMap NativeBarScratch
open Filter
open scoped Topology BigOperators

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def barTwo (X : TopRep.{0,0,0} ℤ G) (r : G → G → X) (q : Fin 3 → G) : X :=
  X.ρ (q 0) (r ((q 0)⁻¹ * q 1) ((q 1)⁻¹ * q 2))

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem barTwo_equivariant (X : TopRep.{0,0,0} ℤ G) (r : G → G → X)
    (g : G) (q : Fin 3 → G) : X.ρ g (barTwo X r (fun i => g⁻¹ * q i)) = barTwo X r q := by
  have h01 : (g⁻¹ * q 0)⁻¹ * (g⁻¹ * q 1) = (q 0)⁻¹*q 1 := by group
  have h12 : (g⁻¹ * q 1)⁻¹ * (g⁻¹ * q 2) = (q 1)⁻¹*q 2 := by group
  have h0 : X.ρ g * X.ρ (g⁻¹*q 0) = X.ρ (q 0) := by
    rw [← map_mul,mul_inv_cancel_left]
  simp only [barTwo,h01,h12]
  change (X.ρ g * X.ρ (g⁻¹*q 0)) (r ((q 0)⁻¹*q 1) ((q 1)⁻¹*q 2)) = _
  rw [h0]

theorem barTwo_locallyConstant (X : TopRep.{0,0,0} ℤ G) (r : G → G → X)
    (hr : IsLocallyConstant (fun p : G × G => r p.1 p.2))
    (ho : ∀ y : X, IsLocallyConstant (fun g : G => X.ρ g y)) :
    IsLocallyConstant (barTwo X r) := by
  let k (q : Fin 3 → G) := ((q 0)⁻¹*q 1,(q 1)⁻¹*q 2)
  have hk : Continuous k :=
    ((continuous_apply 0).inv.mul (continuous_apply 1)).prodMk
      ((continuous_apply 1).inv.mul (continuous_apply 2))
  rw [IsLocallyConstant.iff_eventually_eq] at hr ⊢
  intro q
  have hloc := hk.continuousAt.eventually (hr (k q))
  have hact := ho (r (k q).1 (k q).2)
  rw [IsLocallyConstant.iff_eventually_eq] at hact
  have hgr := (continuous_apply (0 : Fin 3)).continuousAt.eventually (hact (q 0))
  filter_upwards [hloc,hgr] with z hz hz'
  change X.ρ (z 0) (r (k z).1 (k z).2) = X.ρ (q 0) (r (k q).1 (k q).2)
  rw [hz,hz']

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem barTwo_alternating_sum_zero (X : TopRep.{0,0,0} ℤ G) (r : G → G → X)
    (hd : ∀ g h k, X.ρ g (r h k) - r (g*h) k + r g (h*k) - r g h = 0)
    (q : Fin 4 → G) :
    ∑ i : Fin 4, (-1 : ℤ)^i.val • barTwo X r (fun j => q (i.succAbove j)) = 0 := by
  let g : G := (q 0)⁻¹*q 1
  let h : G := (q 1)⁻¹*q 2
  let k : G := (q 2)⁻¹*q 3
  have hg : q 0*g = q 1 := by dsimp [g]; group
  have hgh : g*h = (q 0)⁻¹*q 2 := by dsimp [g,h]; group
  have hhk : h*k = (q 1)⁻¹*q 3 := by dsimp [h,k]; group
  have hin : X.ρ (q 0) * X.ρ g = X.ρ (q 1) := by rw [← map_mul,hg]
  have h₀ : barTwo X r (fun j => q ((0 : Fin 4).succAbove j)) = X.ρ (q 0) (X.ρ g (r h k)) := by
    change X.ρ (q 1) (r h k) = X.ρ (q 0) (X.ρ g (r h k))
    change _ = (X.ρ (q 0) * X.ρ g) (r h k)
    rw [hin]
  have h₁ : barTwo X r (fun j => q ((1 : Fin 4).succAbove j)) = X.ρ (q 0) (r (g*h) k) := by
    change X.ρ (q 0) (r ((q 0)⁻¹*q 2) k) = _
    rw [hgh]
  have h₂ : barTwo X r (fun j => q ((2 : Fin 4).succAbove j)) = X.ρ (q 0) (r g (h*k)) := by
    change X.ρ (q 0) (r g ((q 1)⁻¹*q 3)) = _
    rw [hhk]
  have h₃ : barTwo X r (fun j => q ((3 : Fin 4).succAbove j)) = X.ρ (q 0) (r g h) := rfl
  rw [Fin.sum_univ_four,h₀,h₁,h₂,h₃]
  have hor := congrArg (fun y : X => X.ρ (q 0) y) (hd g h k)
  simp only [sub_eq_add_neg,map_add,map_neg,map_zero] at hor
  simpa only [Fin.val_zero,show (1 : Fin 4).val = 1 from rfl,show (2 : Fin 4).val = 2 from rfl,
    show (3 : Fin 4).val = 3 from rfl,pow_zero,pow_one,
    show (-1 : ℤ)^2 = 1 from by decide,show (-1 : ℤ)^3 = -1 from by decide,
    one_smul,neg_one_smul] using hor

theorem native_homogeneous_two_cycle_exists [LocallyCompactSpace G] (X : TopRep.{0,0,0} ℤ G) [DiscreteTopology X]
    (r : G → G → X)
    (hr : IsLocallyConstant (fun p : G × G => r p.1 p.2))
    (ho : ∀ y : X, IsLocallyConstant (fun g : G => X.ρ g y))
    (hd : ∀ g h k, X.ρ g (r h k) - r (g*h) k + r g (h*k) - r g h = 0) :
    ∃ c : (homogeneousCochains X).X 2,
      ((homogeneousCochains X).d 2 3).hom c = 0 ∧
      ∀ q, resolutionEval X 3 c.val q = barTwo X r q := by
  let f : C(Fin 3 → G,X) := ⟨barTwo X r,(barTwo_locallyConstant X r hr ho).continuous⟩
  obtain ⟨c,hc⟩ := homogeneousCochain_eval_surj X 2 f (barTwo_equivariant X r)
  refine ⟨c,?_,hc⟩
  apply Subtype.ext
  rw [homogeneousCochains.d_apply]
  apply resolutionEval_injective X 4
  funext q
  rw [resolutionEval_d]
  simp only [hc]
  change (∑ i : Fin 4, (-1 : ℤ)^i.val • barTwo X r (fun j => q (i.succAbove j))) = _
  rw [barTwo_alternating_sum_zero X r hd]
  rfl


/-- The actual Mathlib continuous H² class represented by the homogeneous residual. -/
def nativeTwoClass [LocallyCompactSpace G] (X : TopRep.{0,0,0} ℤ G) [DiscreteTopology X]
    (r : G → G → X)
    (hr : IsLocallyConstant (fun p : G × G => r p.1 p.2))
    (ho : ∀ y : X, IsLocallyConstant (fun g : G => X.ρ g y))
    (hd : ∀ g h k, X.ρ g (r h k) - r (g*h) k + r g (h*k) - r g h = 0) :
    continuousCohomology 2 X := by
  let hE := native_homogeneous_two_cycle_exists X r hr ho hd
  let D := homogeneousCochains X
  let iso := Limits.KernelFork.mapIsoOfIsLimit (D.cyclesIsKernel 2 3 (by simp))
    (TopModuleCat.isLimitKer (D.d 2 3)) (Iso.refl _)
  exact (ContinuousCohomology.π X 2).hom (iso.inv ⟨hE.choose,hE.choose_spec.1⟩)


end CasselsNativeResidualScratch

namespace CasselsNativeCoboundaryScratch

open Filter NativeBarScratch CasselsNativeResidualScratch
open scoped Topology BigOperators

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def barOne (X : TopRep.{0,0,0} ℤ G) (u : G → X) (q : Fin 2 → G) : X :=
  X.ρ (q 0) (u ((q 0)⁻¹ * q 1))

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem barOne_equivariant (X : TopRep.{0,0,0} ℤ G) (u : G → X)
    (g : G) (q : Fin 2 → G) :
    X.ρ g (barOne X u (fun i => g⁻¹ * q i)) = barOne X u q := by
  have h₀ : (g⁻¹*q 0)⁻¹*(g⁻¹*q 1) = (q 0)⁻¹*q 1 := by group
  have h₁ : X.ρ g * X.ρ (g⁻¹*q 0) = X.ρ (q 0) := by rw [← map_mul,mul_inv_cancel_left]
  simp only [barOne,h₀]
  change (X.ρ g * X.ρ (g⁻¹*q 0)) (u ((q 0)⁻¹*q 1)) = _
  rw [h₁]

theorem barOne_locallyConstant (X : TopRep.{0,0,0} ℤ G) (u : G → X)
    (hu : IsLocallyConstant u) (ho : ∀ z : X, IsLocallyConstant (fun g => X.ρ g z)) :
    IsLocallyConstant (barOne X u) := by
  let k (q : Fin 2 → G) := (q 0)⁻¹*q 1
  have hk : Continuous k := (continuous_apply 0).inv.mul (continuous_apply 1)
  rw [IsLocallyConstant.iff_eventually_eq] at hu ⊢
  intro q
  have hloc := hk.continuousAt.eventually (hu (k q))
  have hact := ho (u (k q))
  rw [IsLocallyConstant.iff_eventually_eq] at hact
  have hgr := (continuous_apply (0 : Fin 2)).continuousAt.eventually (hact (q 0))
  filter_upwards [hloc,hgr] with z hz hz'
  change X.ρ (z 0) (u (k z)) = X.ρ (q 0) (u (k q))
  rw [hz,hz']

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem barOne_alternating_sum (X : TopRep.{0,0,0} ℤ G) (u : G → X)
    (r : G → G → X) (hu : ∀ g h, X.ρ g (u h) - u (g*h) + u g = r g h)
    (q : Fin 3 → G) :
    (∑ i : Fin 3, (-1 : ℤ)^i.val • barOne X u (fun j => q (i.succAbove j))) = barTwo X r q := by
  let g : G := (q 0)⁻¹*q 1
  let h : G := (q 1)⁻¹*q 2
  have hg : q 0*g = q 1 := by dsimp [g]; group
  have hgh : g*h = (q 0)⁻¹*q 2 := by dsimp [g,h]; group
  have hin : X.ρ (q 0) * X.ρ g = X.ρ (q 1) := by rw [← map_mul,hg]
  have h₀ : barOne X u (fun j => q ((0 : Fin 3).succAbove j)) = X.ρ (q 0) (X.ρ g (u h)) := by
    change X.ρ (q 1) (u h) = (X.ρ (q 0) * X.ρ g) (u h)
    rw [hin]
  have h₁ : barOne X u (fun j => q ((1 : Fin 3).succAbove j)) = X.ρ (q 0) (u (g*h)) := by
    change X.ρ (q 0) (u ((q 0)⁻¹*q 2)) = _
    rw [hgh]
  have h₂ : barOne X u (fun j => q ((2 : Fin 3).succAbove j)) = X.ρ (q 0) (u g) := rfl
  rw [Fin.sum_univ_three,h₀,h₁,h₂]
  change _ = X.ρ (q 0) (r g h)
  rw [← hu g h,map_add,map_sub]
  simp only [Fin.val_zero,show (1 : Fin 3).val = 1 from rfl,show (2 : Fin 3).val = 2 from rfl,
    pow_zero,pow_one,show (-1 : ℤ)^2 = 1 from by decide,one_smul,neg_one_smul]
  abel

/-- Literal locally constant degree-one coboundaries give the zero class in
the actual Mathlib continuous degree-two group. -/
theorem nativeTwoClass_eq_zero_of_primitive [LocallyCompactSpace G]
    (X : TopRep.{0,0,0} ℤ G) [DiscreteTopology X] (r : G → G → X)
    (hr : IsLocallyConstant (fun p : G × G => r p.1 p.2))
    (ho : ∀ y : X, IsLocallyConstant (fun g : G => X.ρ g y))
    (hd : ∀ g h k, X.ρ g (r h k) - r (g*h) k + r g (h*k) - r g h = 0)
    (u : G → X) (hu : IsLocallyConstant u)
    (hdu : ∀ g h, X.ρ g (u h) - u (g*h) + u g = r g h) :
    nativeTwoClass X r hr ho hd = 0 := by
  let D := homogeneousCochains X
  let hE := native_homogeneous_two_cycle_exists X r hr ho hd
  let iso := Limits.KernelFork.mapIsoOfIsLimit (D.cyclesIsKernel 2 3 (by simp))
    (TopModuleCat.isLimitKer (D.d 2 3)) (Iso.refl _)
  let z₀ : TopModuleCat.ker (D.d 2 3) := ⟨hE.choose,hE.choose_spec.1⟩
  let z : D.cycles 2 := iso.inv z₀
  let f : C(Fin 2 → G,X) := ⟨barOne X u,(barOne_locallyConstant X u hu ho).continuous⟩
  obtain ⟨c,hc⟩ := homogeneousCochain_eval_surj X 1 f (barOne_equivariant X u)
  have hdc : (D.d 1 2).hom c = hE.choose := by
    apply Subtype.ext
    apply resolutionEval_injective X 3
    funext q
    rw [homogeneousCochains.d_apply,resolutionEval_d,hE.choose_spec.2]
    simp only [hc]
    exact barOne_alternating_sum X u r hdu q
  have hxι : iso.inv ≫ D.iCycles 2 = TopModuleCat.kerι (D.d 2 3) := by
    have hι := Limits.KernelFork.mapOfIsLimit_ι
      (Limits.KernelFork.ofι (TopModuleCat.kerι (D.d 2 3)) (TopModuleCat.kerι_comp _))
      (D.cyclesIsKernel 2 3 (by simp)) (𝟙 (CategoryTheory.Arrow.mk (D.d 2 3)))
    simpa [iso] using hι
  have hzι : (D.iCycles 2).hom z = hE.choose :=
    congrArg (fun u : TopModuleCat.ker (D.d 2 3) ⟶ D.X 2 => u.hom z₀) hxι
  have hi : D.iCycles 2 = iso.hom ≫ TopModuleCat.kerι (D.d 2 3) := by
    calc
      _ = iso.hom ≫ (iso.inv ≫ D.iCycles 2) := (Iso.hom_inv_id_assoc iso _).symm
      _ = _ := congrArg (fun m : TopModuleCat.ker (D.d 2 3) ⟶ D.X 2 => iso.hom ≫ m) hxι
  have hpair : (D.iCycles 2).hom ((D.toCycles 1 2).hom c) = (D.iCycles 2).hom z := by
    calc
      _ = (D.d 1 2).hom c :=
        congrArg (fun u : D.X 1 ⟶ D.X 2 => u.hom c) (D.toCycles_i 1 2)
      _ = hE.choose := hdc
      _ = _ := hzι.symm
  have hk (x : D.cycles 2) : (iso.hom x : TopModuleCat.ker (D.d 2 3)).val =
      (D.iCycles 2).hom x :=
    (congrArg (fun f : D.cycles 2 ⟶ D.X 2 => f.hom x) hi).symm
  have hz : (D.toCycles 1 2).hom c = z := by
    have hx : iso.hom ((D.toCycles 1 2).hom c) = iso.hom z :=
      Subtype.ext ((hk _).trans (hpair.trans (hk _).symm))
    have hl (x : D.cycles 2) : iso.inv (iso.hom x) = x :=
      congrArg (fun f : D.cycles 2 ⟶ D.cycles 2 => f.hom x) iso.hom_inv_id
    exact (hl _).symm.trans ((congrArg iso.inv hx).trans (hl _))
  change (D.homologyπ 2).hom z = 0
  rw [← hz]
  exact congrArg (fun u : D.X 1 ⟶ D.homology 2 => u.hom c) (D.toCycles_comp_homologyπ 1 2)


end CasselsNativeCoboundaryScratch

namespace CasselsFiniteNativeGlueScratch

open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open CasselsUnitInflationScratch CasselsNativeResidualScratch CasselsNativeCoboundaryScratch
open Filter TopRep
open scoped Topology

abbrev AbsoluteUnitRep (B : Type) [Field B] :
    Rep ℤ (Field.absoluteGaloisGroup B) :=
  Rep.ofAlgebraAutOnUnits B (AlgebraicClosure B)

abbrev AbsoluteUnitTop (B : Type) [Field B] :=
  discreteTopRep (AbsoluteUnitRep B)

theorem absoluteUnitOrbit (B : Type) [Field B] (a : AbsoluteUnitTop B) :
    IsLocallyConstant (fun s : Field.absoluteGaloisGroup B => (AbsoluteUnitTop B).ρ s a) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro s
  let u : (AlgebraicClosure B)ˣ := (show Additive (AlgebraicClosure B)ˣ from a).toMul
  filter_upwards [eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic u.val)
    (closureAut B s)] with t ht
  apply congrArg Additive.ofMul
  apply Units.ext
  exact ht

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsGalois K L] {v : FinPlace K} {w : FinPlace L}
  (h : (Place.fin w).comap (algebraMap K L) = Place.fin v)

local notation "Bv" => Place.Completion (Place.fin v)
local notation "Tw" => Place.Completion (Place.fin w)
local notation "Gv" => Field.absoluteGaloisGroup Bv

def unitInflatedCocycle
    (j : letI := Place.mapAlgebra _ h; Tw →ₐ[Bv] AlgebraicClosure Bv)
    (z : groupCohomology.cocycles₂ (valuationUnitRep h)) (s t : Gv) : AbsoluteUnitTop Bv :=
  letI := Place.mapAlgebra _ h
  letI := Place.mapAlgebra_finite _ h
  letI := Place.mapAlgebra_isGalois h
  let q := restrictClosure Bv Tw j
  let f := (Units.map j.toRingHom.toMonoidHom).comp (valuationUnits w).subtype
  Additive.ofMul (f (show Additive (valuationUnits w) from z (q s,q t)).toMul)

def nativeAbsoluteUnitClass {B : Type} [Field B] [CharZero B] (r : Field.absoluteGaloisGroup B →
    Field.absoluteGaloisGroup B → AbsoluteUnitTop B)
    (hr : IsLocallyConstant (fun p : Field.absoluteGaloisGroup B × Field.absoluteGaloisGroup B =>
      r p.1 p.2))
    (hd : ∀ s t u : Field.absoluteGaloisGroup B, (AbsoluteUnitTop B).ρ s (r t u) -
      r (s*t) u + r s (t*u) - r s t = 0) :
    continuousCohomology 2 (AbsoluteUnitTop B) := by
  let : IsGalois B (AlgebraicClosure B) := ⟨⟩
  let : CompactSpace (Field.absoluteGaloisGroup B) :=
    inferInstanceAs (CompactSpace (AlgebraicClosure B ≃ₐ[B] AlgebraicClosure B))
  exact nativeTwoClass (AbsoluteUnitTop B) r hr (absoluteUnitOrbit B) hd

/-- For actual unramified completion extensions, finite valuation-unit cocycles
have zero image in the genuine continuous absolute degree-two cohomology. -/
theorem nativeInflatedUnit_eq_zero (he : w.relE (algebraMap K L) = 1)
    (j : letI := Place.mapAlgebra _ h; Tw →ₐ[Bv] AlgebraicClosure Bv)
    (z : groupCohomology.cocycles₂ (valuationUnitRep h)) :
    ∃ (hr : IsLocallyConstant (fun p : Gv × Gv => unitInflatedCocycle h j z p.1 p.2))
      (hd : ∀ s t u : Gv, (AbsoluteUnitTop Bv).ρ s (unitInflatedCocycle h j z t u) -
        unitInflatedCocycle h j z (s*t) u + unitInflatedCocycle h j z s (t*u) -
          unitInflatedCocycle h j z s t = 0),
      nativeAbsoluteUnitClass (unitInflatedCocycle h j z) hr hd = 0 := by
  let := Place.mapAlgebra _ h
  let := Place.mapAlgebra_finite _ h
  let := Place.mapAlgebra_isGalois h
  let r := unitInflatedCocycle h j z
  let q := restrictClosure Bv Tw j
  obtain ⟨u,hu,hdu⟩ := unramified_unit_cocycle_inflation h he j z
  let a : Gv → AbsoluteUnitTop Bv := u
  have ha : IsLocallyConstant a := hu
  let X := AbsoluteUnitTop Bv
  have hda (s t : Gv) : X.ρ s (a t) - a (s*t) + a s = r s t := hdu s t
  have hr : IsLocallyConstant (fun p : Gv × Gv => r p.1 p.2) := by
    have hq : IsLocallyConstant q := restrictClosure_locallyConstant Bv Tw j
    rw [IsLocallyConstant.iff_eventually_eq] at hq ⊢
    intro p
    filter_upwards [continuous_fst.continuousAt.eventually (hq p.1),
      continuous_snd.continuousAt.eventually (hq p.2)] with p' hp₁ hp₂
    have hpair : (q p'.1,q p'.2) = (q p.1,q p.2) := Prod.ext hp₁ hp₂
    exact congrArg (fun x => Additive.ofMul
      (((Units.map j.toRingHom.toMonoidHom).comp (valuationUnits w).subtype)
        (show Additive (valuationUnits w) from z x).toMul)) hpair
  have hcomp (s t : Gv) (x : X) : X.ρ s (X.ρ t x) = X.ρ (s*t) x := by
    change (X.ρ s * X.ρ t) x = _
    rw [← map_mul]
  have hd (s t b : Gv) : X.ρ s (r t b) - r (s*t) b + r s (t*b) - r s t = 0 := by
    simp only [← hda, map_sub, map_add, hcomp, mul_assoc]
    abel
  refine ⟨hr,hd,?_⟩
  let : IsGalois Bv (AlgebraicClosure Bv) := ⟨⟩
  let : CompactSpace Gv :=
    inferInstanceAs (CompactSpace (AlgebraicClosure Bv ≃ₐ[Bv] AlgebraicClosure Bv))
  exact nativeTwoClass_eq_zero_of_primitive X r hr (absoluteUnitOrbit Bv) hd a ha hda


end CasselsFiniteNativeGlueScratch



open IntermediateField Polynomial
open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local TruthMines.Core.NumberTheory.Transcendence
open scoped Classical Topology

noncomputable section
namespace CasselsUnramifiedGlobalCoverScratch

variable {p : ℕ} [Fact p.Prime]

/-- A prime-to-residue-characteristic root of unity lies in the actual
completion of a finite Galois extension unramified at the chosen point. -/
theorem root_global_cover (F : IntermediateField ℚ ℂ) [NumberField F]
    (i : qbar →+* Qpbar p) (hF : localField F i ≤ unram p)
    (a : qbar) {n : ℕ} (hn : ¬ p ∣ n) (ha : a^n = 1) :
    ∃ L : IntermediateField ℚ ℂ, ∃ hL : NumberField L, ∃ h : F ≤ L,
      (letI := incAlg h; IsGalois F L) ∧
      (letI := hL; localField L i ≤ unram p ∧ i a ∈ localField L i) := by
  let : NeZero n := ⟨fun e => hn (e.symm ▸ dvd_zero p)⟩
  let C : GK F →* (ZMod n)ˣ := (modCyc n).comp (GK F).subtype
  have hC : IsOpen (C.ker : Set (GK F)) :=
    ((isLocallyConstant_modCyc n).isOpen_fiber 1).preimage continuous_subtype_val
  obtain ⟨L,hL,hFL,hker⟩ := exists_GKrel_eq (K := F) C.ker hC
  let : NumberField L := hL
  have hnorm : (GKrel F L).Normal := hker ▸ (inferInstance : C.ker.Normal)
  have hLG := (normal_GKrel_iff hFL).1 hnorm
  have hpl : localField L i ≤ unram p := (localField_le_unram L i).2 (by
    intro g hg
    have hgF : resQ i g ∈ GK F := ((localField_le_unram F i).1 hF) hg
    let s : GK F := ⟨resQ i g,hgF⟩
    have hc : s ∈ C.ker := (MonoidHom.mem_ker (f := C)).2 (modCyc_inertia i hg hn)
    exact (show s ∈ GKrel F L from hker ▸ hc))
  have haL : (a : ℂ) ∈ L := by
    apply (forall_GK_apply_eq_iff L).1
    intro s hs
    let s' : GK F := ⟨s,GK_antitone hFL hs⟩
    have hcs : modCyc n s = 1 :=
      (MonoidHom.mem_ker (f := C)).1 (hker ▸ (show s' ∈ GKrel F L from hs))
    by_cases h1 : n = 1
    · have h : a = 1 := by simpa [h1] using ha
      rw [h,map_one]
    · rw [modCyc_spec s ha,hcs]
      change a ^ (1 : ZMod n).val = a
      rw [ZMod.val_one'' h1,pow_one]
  exact ⟨L,hL,hFL,hLG,hpl,emb_mem_localField L i a haL⟩

theorem root_preimage (i : qbar →+* Qpbar p) {n : ℕ} (hn : n ≠ 0)
    (y : Qpbar p) (hy : y^n = 1) :
    ∃ a : qbar, a^n = 1 ∧ i a = y := by
  let : Algebra qbar (Qpbar p) := i.toAlgebra
  let : IsScalarTower ℚ qbar (Qpbar p) := IsScalarTower.of_algebraMap_eq
    (fun z => (map_ratCast i z).symm)
  have hAlg : IsAlgebraic ℚ y := by
    refine ⟨(X : ℚ[X]) ^ n - C 1, X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hn) _,?_⟩
    simp [hy]
  have hAlg' : IsAlgebraic qbar y := hAlg.tower_top _
  have hm : y ∈ algebraicClosure qbar (Qpbar p) := mem_algebraicClosure_iff.2 hAlg'
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure qbar (Qpbar p)),IntermediateField.mem_bot] at hm
  obtain ⟨a,ha⟩ := hm
  have ha' : i a = y := ha
  exact ⟨a,i.injective (by rw [map_pow,ha',hy,map_one]),ha'⟩

/-- Every finite family of elements in the integral unramified p-adic ring is
contained in one completion of a finite Galois number-field extension that
is still unramified at the chosen point. -/
theorem finite_unramified_units_global_cover (F : IntermediateField ℚ ℂ) [NumberField F]
    (i : qbar →+* Qpbar p) (hF : localField F i ≤ unram p)
    {S : Set (Qpbar p)} (hS : S.Finite) (hs : ∀ x ∈ S, x ∈ unram p ∧ ‖x‖ ≤ 1) :
    ∃ L : IntermediateField ℚ ℂ, ∃ hL : NumberField L, ∃ h : F ≤ L,
      (letI := incAlg h; IsGalois F L) ∧
      (letI := hL; localField L i ≤ unram p ∧ S ⊆ localField L i) := by
  let x₀ (x : S) : integers (unram p) := ⟨⟨x.val,(hs x.val x.prop).1⟩,(hs x.val x.prop).2⟩
  let : Finite S := hS
  have hS' : (Set.range x₀).Finite := Set.finite_range x₀
  obtain ⟨n,z,hn,hz,had⟩ := (unramNorm_unram p).exists_adjoin_cover (Set.range x₀) hS'
  let f := IsScalarTower.toAlgHom ℤ_[p] (integers (unram p)) (Qpbar p)
  have hzn : (f z)^n = 1 := by rw [← map_pow,hz,map_one]
  have hn0 : n ≠ 0 := fun h => hn (h.symm ▸ dvd_zero p)
  obtain ⟨a,ha,haz⟩ := root_preimage i hn0 (f z) hzn
  obtain ⟨L,hL,hFL,hLG,hLL,hza⟩ := root_global_cover F i hF a hn ha
  let : NumberField L := hL
  let U := ((localField L i).toSubalgebra.restrictScalars ℤ_[p]).comap f
  have hU : Algebra.adjoin ℤ_[p] {z} ≤ U := by
    apply Algebra.adjoin_le
    apply Set.singleton_subset_iff.2
    change f z ∈ localField L i
    rw [← haz]
    exact hza
  exact ⟨L,hL,hFL,hLG,hLL,fun x hx => hU (had ⟨⟨x,hx⟩,rfl⟩)⟩


/-- Clearing powers of the rational uniformizer extends the cover to a
finite family of arbitrary elements of the maximal unramified field. -/
theorem finite_unramified_elements_global_cover (F : IntermediateField ℚ ℂ) [NumberField F]
    (i : qbar →+* Qpbar p) (hF : localField F i ≤ unram p)
    {S : Set (Qpbar p)} (hS : S.Finite) (hs : S ⊆ unram p) :
    ∃ L : IntermediateField ℚ ℂ, ∃ hL : NumberField L, ∃ h : F ≤ L,
      (letI := incAlg h; IsGalois F L) ∧
      (letI := hL; localField L i ≤ unram p ∧ S ⊆ localField L i) := by
  have hp (V : IntermediateField ℚ_[p] (Qpbar p)) : (p : Qpbar p) ∈ V := by
    simpa only [map_natCast] using V.algebraMap_mem (p : ℚ_[p])
  have hscale (x : S) : ∃ n : ℕ, ‖(p : Qpbar p)^n * x.val‖ ≤ 1 := by
    by_cases hx : x.val = 0
    · exact ⟨0,by simp [hx]⟩
    · have hpos : 0 < ‖x.val‖ := norm_pos_iff.2 hx
      obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos zero_lt_one hpos)
        (norm_p_lt_one p (Qpbar p))
      rw [lt_div_iff₀ hpos] at hn
      exact ⟨n,by rw [norm_mul,norm_pow]; exact hn.le⟩
  choose n hn using hscale
  let y (x : S) := (p : Qpbar p) ^ n x * x.val
  let : Finite S := hS
  have hY : (Set.range y).Finite := Set.finite_range y
  have hYi (z : Qpbar p) (hz : z ∈ Set.range y) : z ∈ unram p ∧ ‖z‖ ≤ 1 := by
    obtain ⟨x,rfl⟩ := hz
    exact ⟨(unram p).mul_mem (_root_.pow_mem (hp (unram p)) (n x)) (hs x.prop),hn x⟩
  obtain ⟨L,hL,hFL,hLG,hLU,hcov⟩ := finite_unramified_units_global_cover F i hF hY hYi
  let : NumberField L := hL
  refine ⟨L,hL,hFL,hLG,hLU,?_⟩
  intro x hx
  let k := n ⟨x,hx⟩
  have hy : (p : Qpbar p)^k * x ∈ localField L i := hcov ⟨⟨x,hx⟩,rfl⟩
  have he : ((p : Qpbar p)^k * x) / (p : Qpbar p)^k = x :=
    mul_div_cancel_left₀ x (pow_ne_zero k (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))
  exact he ▸ (localField L i).div_mem hy (_root_.pow_mem (hp (localField L i)) k)

/-- A finite local subextension in the maximal unramified field lies in
one actual unramified completion of a finite Galois extension of F. -/
theorem finite_unramified_subfield_global_cover (F : IntermediateField ℚ ℂ) [NumberField F]
    (i : qbar →+* Qpbar p) (hF : localField F i ≤ unram p)
    (U : IntermediateField ℚ_[p] (Qpbar p)) [FiniteDimensional ℚ_[p] U]
    (hU : U ≤ unram p) :
    ∃ L : IntermediateField ℚ ℂ, ∃ hL : NumberField L, ∃ h : F ≤ L,
      (letI := incAlg h; IsGalois F L) ∧
      (letI := hL; localField L i ≤ unram p ∧ U ≤ localField L i) := by
  let b := Module.finBasis ℚ_[p] U
  let S := Set.range (fun k => (b k : Qpbar p))
  have hs : S ⊆ unram p := by
    rintro x ⟨k,rfl⟩
    exact hU (b k).prop
  obtain ⟨L,hL,hFL,hLG,hLU,hcover⟩ :=
    finite_unramified_elements_global_cover F i hF (Set.finite_range _) hs
  let : NumberField L := hL
  refine ⟨L,hL,hFL,hLG,hLU,?_⟩
  intro x hx
  let a : U := ⟨x,hx⟩
  have he := congrArg U.val (b.sum_repr a)
  rw [map_sum] at he
  change (∑ k, U.val ((b.repr a k : ℚ_[p]) • b k)) = x at he
  rw [← he]
  refine (localField L i).sum_mem (fun k _ => ?_)
  rw [Algebra.smul_def,map_mul,U.val.commutes]
  exact (localField L i).mul_mem ((localField L i).algebraMap_mem _) (hcover ⟨k,rfl⟩)



end CasselsUnramifiedGlobalCoverScratch
