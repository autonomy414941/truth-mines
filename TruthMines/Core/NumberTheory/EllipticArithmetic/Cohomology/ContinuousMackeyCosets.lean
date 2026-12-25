/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ContinuousCorestriction
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ContinuousInnerConjugation
public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# The double-coset decomposition for continuous cohomological transfer

The indexing set is the actual orbit quotient of the left cosets G/H
under K; its stabilizer is the open subgroup K ∩ tHt⁻¹. The coefficient
maps below restrict a coinduced function to each orbit, and the finite
trace is the sum of the genuine orbit traces.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (H : OpenSubgroup G) (K : Subgroup G)

/-- The actual double cosets K\G/H. -/
abbrev ContinuousDoubleCoset := MulAction.orbitRel.Quotient K (G ⧸ H.toSubgroup)

/-- A representative of a double coset, by the existing coset section. -/
def mackeyRepresentative (ω : ContinuousDoubleCoset H K) : G :=
  (rightCosetSection H ω.out)⁻¹

omit [IsTopologicalGroup G] in
theorem mackeyRepresentative_mk (ω : ContinuousDoubleCoset H K) :
    QuotientGroup.mk (mackeyRepresentative H K ω) = ω.out :=
  rightCosetProjection_section H ω.out

omit [IsTopologicalGroup G] in
/-- An element stabilizes the selected left coset exactly when its
conjugate by the inverse representative lies in H. -/
theorem mackeyStabilizer_mem (ω : ContinuousDoubleCoset H K) (x : K) :
    x ∈ MulAction.stabilizer K ω.out ↔
      (mackeyRepresentative H K ω)⁻¹ * (x : G) * mackeyRepresentative H K ω ∈ H := by
  change x • ω.out = ω.out ↔ _
  rw [← mackeyRepresentative_mk H K ω]
  change QuotientGroup.mk ((x : G)*mackeyRepresentative H K ω) =
    QuotientGroup.mk (mackeyRepresentative H K ω) ↔ _
  rw [eq_comm, QuotientGroup.eq]
  rw [mul_assoc]
  rfl

/-- The open intersection K ∩ tHt⁻¹ as a subgroup of K itself. -/
def mackeyIntersection (ω : ContinuousDoubleCoset H K) : OpenSubgroup K where
  toSubgroup := MulAction.stabilizer K ω.out
  isOpen' := by
    have h : (↑(MulAction.stabilizer K ω.out) : Set K) =
        (fun x : K => (mackeyRepresentative H K ω)⁻¹ * (x : G) *
          mackeyRepresentative H K ω) ⁻¹' (H : Set G) :=
      Set.ext (mackeyStabilizer_mem H K ω)
    change IsOpen (↑(MulAction.stabilizer K ω.out) : Set K)
    rw [h]
    exact H.isOpen.preimage ((continuous_const.mul continuous_subtype_val).mul continuous_const)

/-- Conjugation from the intersection into the original subgroup. -/
def mackeyConjugation (ω : ContinuousDoubleCoset H K) :
    mackeyIntersection H K ω →ₜ* H where
  toMonoidHom :=
    ((continuousConjugation (mackeyRepresentative H K ω)⁻¹ : G →* G).comp
      (K.subtype.comp (mackeyIntersection H K ω).toSubgroup.subtype)).codRestrict
      H.toSubgroup (fun x => by
        change (mackeyRepresentative H K ω)⁻¹ * (x.val : G) *
          ((mackeyRepresentative H K ω)⁻¹)⁻¹ ∈ H
        rw [inv_inv]
        exact (mackeyStabilizer_mem H K ω x.val).mp x.prop)
  continuous_toFun :=
    ((continuousConjugation (mackeyRepresentative H K ω)⁻¹).continuous_toFun.comp
      (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _

@[simp] theorem mackeyConjugation_val (ω : ContinuousDoubleCoset H K)
    (x : mackeyIntersection H K ω) :
    (mackeyConjugation H K ω x : G) =
      (mackeyRepresentative H K ω)⁻¹ * (x.val : G) * mackeyRepresentative H K ω := by
  change (mackeyRepresentative H K ω)⁻¹ * (x.val : G) *
    ((mackeyRepresentative H K ω)⁻¹)⁻¹ = _
  rw [inv_inv]

/-- The standard double-coset partition, with actual subgroup stabilizers. -/
abbrev mackeyOrbitEquiv :
    (G ⧸ H.toSubgroup) ≃
      Σ ω : ContinuousDoubleCoset H K, K ⧸ (mackeyIntersection H K ω).toSubgroup :=
  MulAction.selfEquivSigmaOrbitsQuotientStabilizer K (G ⧸ H.toSubgroup)

theorem mackeyOrbitEquiv_symm_apply (ω : ContinuousDoubleCoset H K)
    (x : K) :
    (mackeyOrbitEquiv H K).symm ⟨ω, QuotientGroup.mk x⟩ = x • ω.out := rfl

variable [CompactSpace G]

noncomputable instance continuousDoubleCosetFintype : Fintype (ContinuousDoubleCoset H K) := by
  letI := H.toSubgroup.quotient_finite_of_isOpen H.isOpen
  letI : Finite (ContinuousDoubleCoset H K) :=
    Finite.of_surjective _ Quotient.mk_surjective
  exact Fintype.ofFinite _

variable {k : Type u} [CommRing k]
variable (A : Rep.{u} k G)

set_option backward.isDefEq.respectTransparency false in
/-- Restrict a coinduced coefficient to the orbit represented by t.
The new coinduced function is k ↦ t · f(t⁻¹k). -/
def mackeyCoinducedMap (ω : ContinuousDoubleCoset H K) :
    Rep.res K.subtype (openCoinduced H (openSubgroupRestricted H A)) ⟶
      openCoinduced (mackeyIntersection H K ω)
        (openSubgroupRestricted (mackeyIntersection H K ω) (Rep.res K.subtype A)) := by
  let t := mackeyRepresentative H K ω
  refine Rep.ofHom {
    toLinearMap := {
      toFun := fun a => ⟨fun x : K => A.ρ t (a.val (t⁻¹*(x : G))), ?_⟩
      map_add' := ?_
      map_smul' := ?_ }
    isIntertwining' := ?_ }
  · intro s x
    change A.ρ t (a.val (t⁻¹*((s.val : G)*(x : G)))) =
      A.ρ (s.val : G) (A.ρ t (a.val (t⁻¹*(x : G))))
    have h : t⁻¹*((s.val : G)*(x : G)) =
        (mackeyConjugation H K ω s : G)*(t⁻¹*(x : G)) := by
      rw [mackeyConjugation_val]
      simp [t,mul_assoc]
    have ha := a.prop (mackeyConjugation H K ω s) (t⁻¹*(x : G))
    change a.val ((mackeyConjugation H K ω s : G)*(t⁻¹*(x : G))) =
      A.ρ (mackeyConjugation H K ω s : G) (a.val (t⁻¹*(x : G))) at ha
    rw [h,ha]
    change (A.ρ t * A.ρ (mackeyConjugation H K ω s : G)) _ = (A.ρ (s.val : G) * A.ρ t) _
    rw [← map_mul, ← map_mul,mackeyConjugation_val]
    simp [t,mul_assoc]
  · intro a b
    apply Subtype.ext
    funext x
    exact map_add (A.ρ t) _ _
  · intro r a
    apply Subtype.ext
    funext x
    exact map_smul (A.ρ t) _ _
  · intro y
    ext a x
    change A.ρ t (a.val ((t⁻¹*(x : G))*(y : G))) =
      A.ρ t (a.val (t⁻¹*((x : G)*(y : G))))
    rw [mul_assoc]

omit [CompactSpace G] in
@[simp] theorem mackeyCoinducedMap_apply (ω : ContinuousDoubleCoset H K)
    (a : openCoinduced H (openSubgroupRestricted H A)) (x : K) :
    ((mackeyCoinducedMap H K A ω).hom a).val x =
      A.ρ (mackeyRepresentative H K ω)
        (a.val ((mackeyRepresentative H K ω)⁻¹*(x : G))) := rfl

/-- The intertwiner for the conjugation from the intersection into H. -/
def mackeyCoefficient (ω : ContinuousDoubleCoset H K) :
    Rep.res (mackeyConjugation H K ω : mackeyIntersection H K ω →* H)
      (openSubgroupRestricted H A) ⟶
      openSubgroupRestricted (mackeyIntersection H K ω) (Rep.res K.subtype A) :=
  Rep.ofHom {
    toLinearMap := A.ρ (mackeyRepresentative H K ω)
    isIntertwining' := fun s => by
      ext x
      change (A.ρ (mackeyRepresentative H K ω) * A.ρ (mackeyConjugation H K ω s : G)) x =
        (A.ρ (s.val : G) * A.ρ (mackeyRepresentative H K ω)) x
      rw [← map_mul, ← map_mul,mackeyConjugation_val]
      simp [mul_assoc] }

omit [CompactSpace G] in
/-- The trace contribution on the orbit is the original contribution
on the represented right coset. -/
theorem mackeyTraceTerm (ω : ContinuousDoubleCoset H K)
    (a : openCoinduced H (openSubgroupRestricted H A)) (x : K) :
    openCoinducedTraceTerm (mackeyIntersection H K ω) (Rep.res K.subtype A)
        ((mackeyCoinducedMap H K A ω).hom a) x =
      openCoinducedTraceTerm H A a ((mackeyRepresentative H K ω)⁻¹*(x : G)) := by
  let t := mackeyRepresentative H K ω
  change (A.ρ (x : G)⁻¹ * A.ρ t) (a.val (t⁻¹*(x : G))) =
    A.ρ (t⁻¹*(x : G))⁻¹ (a.val (t⁻¹*(x : G)))
  rw [← map_mul,mul_inv_rev,inv_inv]

omit [CompactSpace G] in
theorem mackeyOrbitProjection (ω : ContinuousDoubleCoset H K) (x : K) :
    rightCosetProjection H ((mackeyRepresentative H K ω)⁻¹*(x : G)) =
      (mackeyOrbitEquiv H K).symm
        ⟨ω, rightCosetProjection (mackeyIntersection H K ω) x⟩ := by
  rw [mackeyOrbitEquiv_symm_apply]
  change QuotientGroup.mk ((mackeyRepresentative H K ω)⁻¹*(x : G))⁻¹ =
    x⁻¹ • ω.out
  rw [mul_inv_rev, inv_inv, ← mackeyRepresentative_mk H K ω]
  rfl

variable [CompactSpace K]

set_option backward.isDefEq.respectTransparency false in
/-- The genuine finite coinduced coefficient trace restricts as the sum
of the actual traces over the double-coset orbits. -/
theorem mackeyTrace_apply (a : openCoinduced H (openSubgroupRestricted H A)) :
    (openCoinducedTrace H A).hom a =
      ∑ ω : ContinuousDoubleCoset H K,
        (openCoinducedTrace (mackeyIntersection H K ω) (Rep.res K.subtype A)).hom
          ((mackeyCoinducedMap H K A ω).hom a) := by
  classical
  let := Fintype.ofFinite (G ⧸ H.toSubgroup)
  let (ω : ContinuousDoubleCoset H K) :=
    Fintype.ofFinite (K ⧸ (mackeyIntersection H K ω).toSubgroup)
  let F : G ⧸ H.toSubgroup → A := fun q =>
    openCoinducedTraceTerm H A a (rightCosetSection H q)
  change (∑ q, F q) = _
  calc
    _ = ∑ p : (Σ ω : ContinuousDoubleCoset H K,
        K ⧸ (mackeyIntersection H K ω).toSubgroup),
        F ((mackeyOrbitEquiv H K).symm p) :=
      (Equiv.sum_comp (mackeyOrbitEquiv H K).symm F).symm
    _ = ∑ ω : ContinuousDoubleCoset H K,
        ∑ q : K ⧸ (mackeyIntersection H K ω).toSubgroup,
          F ((mackeyOrbitEquiv H K).symm ⟨ω,q⟩) := Fintype.sum_sigma (fun p => _)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro ω _
      change (∑ q, F ((mackeyOrbitEquiv H K).symm ⟨ω,q⟩)) =
        ∑ q : K ⧸ (mackeyIntersection H K ω).toSubgroup,
          openCoinducedTraceTerm (mackeyIntersection H K ω) (Rep.res K.subtype A)
            ((mackeyCoinducedMap H K A ω).hom a) (rightCosetSection (mackeyIntersection H K ω) q)
      apply Finset.sum_congr rfl
      intro q _
      rw [mackeyTraceTerm, openCoinducedTraceTerm_decompose H A a
        ((mackeyRepresentative H K ω)⁻¹ * _), mackeyOrbitProjection,
        rightCosetProjection_section]


end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
