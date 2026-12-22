import CasselsAbsoluteFiniteTwoCocyclesScratch
import CasselsNativeTwoCochainRepresentabilityScratch

open CategoryTheory Rep groupCohomology Filter AlgEquiv
open CasselsNativeResidualScratch CasselsFiniteNativeGlueScratch
open CasselsAbsoluteFiniteTwoCocyclesScratch CasselsNativeTwoCochainRepresentabilityScratch
open scoped Topology

set_option autoImplicit false
noncomputable section

namespace CasselsAbsoluteFiniteH2RepresentationScratch

variable {B : Type} [Field B] [CharZero B]

abbrev Stage (B : Type) [Field B] := FiniteGaloisIntermediateField B (AlgebraicClosure B)
abbrev stageRestriction (E : Stage B) : GA B →* Gal(E/B) :=
  AlgEquiv.restrictNormalHom E.toIntermediateField

omit [CharZero B] in
theorem stageRestriction_locallyConstant (E : Stage B) : IsLocallyConstant (stageRestriction E) := by
  let q := stageRestriction E
  have hk : IsOpen (q.ker : Set (GA B)) := by
    change IsOpen ((AlgEquiv.restrictNormalHom E.toIntermediateField : GA B →* Gal(E/B)).ker :
      Set (GA B))
    rw [E.toIntermediateField.restrictNormalHom_ker]
    exact IntermediateField.fixingSubgroup_isOpen E.toIntermediateField
  rw [IsLocallyConstant.iff_eventually_eq]
  intro s
  have hok : Continuous fun t : GA B => s⁻¹ * t := continuous_const.mul continuous_id
  have hv : (1 : GA B) ∈ (q.ker : Set (GA B)) := q.ker.one_mem
  have ht : ∀ᶠ t in 𝓝 s, s⁻¹*t ∈ (q.ker : Set (GA B)) :=
    have hem : ∀ᶠ a in 𝓝 (s⁻¹ * s), a ∈ (q.ker : Set (GA B)) := by
      rw [inv_mul_cancel]
      exact hk.mem_nhds hv
    hok.continuousAt.eventually hem
  filter_upwards [ht] with t ht'
  have he : q (s⁻¹*t) = 1 := ht'
  have htt := congrArg q (mul_inv_cancel_left s t)
  rw [map_mul,he,mul_one] at htt
  exact htt.symm

abbrev finiteStageUnitRep (E : Stage B) : Rep ℤ Gal(E/B) := Rep.ofAlgebraAutOnUnits B E

def inflateStageTwo (E : Stage B) (z : cocycles₂ (finiteStageUnitRep E))
    (s t : GA B) : AbsoluteUnitTop B :=
  finiteStageUnitIncl E (z (stageRestriction E s,stageRestriction E t))

omit [CharZero B] in
theorem inflateStageTwo_locallyConstant (E : Stage B) (z : cocycles₂ (finiteStageUnitRep E)) :
    IsLocallyConstant (fun p : GA B × GA B => inflateStageTwo E z p.1 p.2) := by
  have hq := stageRestriction_locallyConstant E
  rw [IsLocallyConstant.iff_eventually_eq] at hq ⊢
  intro p
  filter_upwards [continuous_fst.continuousAt.eventually (hq p.1),
      continuous_snd.continuousAt.eventually (hq p.2)] with t h₁ h₂
  exact congrArg (fun x : Gal(E/B) × Gal(E/B) => finiteStageUnitIncl E (z x))
    (Prod.ext h₁ h₂)

omit [CharZero B] in
theorem inflateStageTwo_cocycle (E : Stage B) (z : cocycles₂ (finiteStageUnitRep E))
    (s t u : GA B) :
    (AbsoluteUnitTop B).ρ s (inflateStageTwo E z t u) - inflateStageTwo E z (s*t) u +
      inflateStageTwo E z s (t*u) - inflateStageTwo E z s t = 0 := by
  let q := stageRestriction E
  let φ := finiteStageUnitIncl E
  let Z (a : Gal(E/B) × Gal(E/B)) : Additive Eˣ := z a
  let a : Additive Eˣ := (finiteStageUnitRep E).ρ (q s) (Z (q t,q u))
  let b := Z (q s*q t,q u)
  let c := Z (q s,q t*q u)
  let d := Z (q s,q t)
  have h : a-b+c-d = 0 := (mem_cocycles₂_def (⇑z)).1 z.prop (q s) (q t) (q u)
  have hc : φ a - φ b + φ c - φ d = 0 := by
    simpa only [map_sub,map_add,map_zero] using congrArg φ h
  let aa : Additive (AlgebraicClosure B)ˣ := (AbsoluteUnitTop B).ρ s (φ (Z (q t,q u)))
  have ha : aa = φ a := (inclUnit_restrict_equivariant E s (Z (q t,q u))).symm
  have ht : aa - φ (Z (q (s*t),q u)) + φ (Z (q s,q (t*u))) - φ d = 0 := by
    rw [ha,q.map_mul,q.map_mul]
    exact hc
  exact ht

/-- The native absolute continuous H² class of an inflated finite-stage
cocycle, using the actual algebraic closure's units. -/
def finiteStageH2Class (E : Stage B) (z : cocycles₂ (finiteStageUnitRep E)) :
    continuousCohomology 2 (AbsoluteUnitTop B) :=
  nativeAbsoluteUnitClass (inflateStageTwo E z)
    (inflateStageTwo_locallyConstant E z) (inflateStageTwo_cocycle E z)

/-- Every native absolute H² class comes from an actual cocycle on a
finite Galois stage. This theorem concerns the standard continuous
cochain complex, not an assumed direct-limit model of Brauer groups. -/
theorem absoluteH2_has_finite_stage (x : continuousCohomology 2 (AbsoluteUnitTop B)) :
    ∃ (E : Stage B) (z : cocycles₂ (finiteStageUnitRep E)), finiteStageH2Class E z = x := by
  let : IsGalois B (AlgebraicClosure B) := ⟨⟩
  let : CompactSpace (Field.absoluteGaloisGroup B) :=
    inferInstanceAs (CompactSpace (AlgebraicClosure B ≃ₐ[B] AlgebraicClosure B))
  obtain ⟨r,hr,hd,hx⟩ := nativeTwoClass_surjective (AbsoluteUnitTop B) (absoluteUnitOrbit B) x
  obtain ⟨E,z,hz⟩ := absolute_two_cocycle_finite_stage r hr hd
  have he : inflateStageTwo E z = r := funext fun s => funext fun t => hz s t
  have hCongr (a b : GA B → GA B → AbsoluteUnitTop B)
      (ha : IsLocallyConstant (fun p : GA B × GA B => a p.1 p.2))
      (hb : IsLocallyConstant (fun p : GA B × GA B => b p.1 p.2))
      (hA : ∀ s t u : GA B, (AbsoluteUnitTop B).ρ s (a t u) - a (s*t) u + a s (t*u) - a s t = 0)
      (hB : ∀ s t u : GA B, (AbsoluteUnitTop B).ρ s (b t u) - b (s*t) u + b s (t*u) - b s t = 0)
      (hab : a = b) : nativeAbsoluteUnitClass a ha hA = nativeAbsoluteUnitClass b hb hB := by
    cases hab
    rfl
  exact ⟨E,z,(hCongr (inflateStageTwo E z) r (inflateStageTwo_locallyConstant E z) hr
    (inflateStageTwo_cocycle E z) hd he).trans hx⟩

#print axioms absoluteH2_has_finite_stage

end CasselsAbsoluteFiniteH2RepresentationScratch
