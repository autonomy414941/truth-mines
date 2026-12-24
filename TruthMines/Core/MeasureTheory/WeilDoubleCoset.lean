/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.WeilIntegration
public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.Tactic.Group
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
The genuine supported double-coset map and weighted quotient integration.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section
open scoped Classical ENNReal
open Set Function

namespace TruthMines.Core.MeasureTheory.Weil
variable {B G : Type*} [Group B] [Group G]

/-- The actual double-coset map for a homomorphism, with the image left
subgroup and reflected right subgroup. -/
def mapDoubleCoset (φ : B →* G) (C : Subgroup B) (H : Subgroup G) :
    DoubleCoset.Quotient (C : Set B) (H.comap φ) →
      DoubleCoset.Quotient (C.map φ : Set G) H :=
  Quotient.lift (fun a => DoubleCoset.mk (C.map φ) H (φ a)) (by
    intro a b hab
    have he : DoubleCoset.mk C (H.comap φ) a = DoubleCoset.mk C (H.comap φ) b :=
      Quotient.sound hab
    obtain ⟨c,hc,k,hk,h⟩ := DoubleCoset.eq.mp he
    apply DoubleCoset.eq.mpr
    exact ⟨φ c,⟨c,hc,rfl⟩,φ k,hk,by simpa only [map_mul] using congrArg φ h⟩)

@[simp] theorem mapDoubleCoset_mk (φ : B →* G) (C : Subgroup B) (H : Subgroup G)
    (a : B) :
    mapDoubleCoset φ C H (DoubleCoset.mk C (H.comap φ) a) =
      DoubleCoset.mk (C.map φ) H (φ a) := rfl

theorem mapDoubleCoset_injective (φ : B →* G) (C : Subgroup B) (H : Subgroup G) :
    Injective (mapDoubleCoset φ C H) := by
  intro a b h
  induction a using Quotient.inductionOn with
  | _ a =>
    induction b using Quotient.inductionOn with
    | _ b =>
      change DoubleCoset.mk (C.map φ) H (φ a) = DoubleCoset.mk (C.map φ) H (φ b) at h
      obtain ⟨c,⟨c₀,hc,rfl⟩,k,hk,he⟩ := DoubleCoset.eq.mp h
      let k₀ := (c₀*a)⁻¹*b
      have hk₀ : φ k₀=k := by
        dsimp only [k₀]
        rw [map_mul,map_inv,map_mul,he]
        group
      change DoubleCoset.mk C (H.comap φ) a = DoubleCoset.mk C (H.comap φ) b
      apply DoubleCoset.eq.mpr
      refine ⟨c₀,hc,k₀,?_ ,?_⟩
      · change φ k₀ ∈ H
        rwa [hk₀]
      · dsimp only [k₀]
        group

/-- A test function's nonzero double-coset support is a subtype of the
authentic double-coset quotient. -/
def supportDoubleCoset {G : Type*} [Group G] (C H : Subgroup G) (P : G→Prop) :=
  {q : DoubleCoset.Quotient (C : Set G) H // P q.out}

/-- A homomorphism whose supported target cosets have source
representatives gives a bijection of the actual supported double cosets. -/
def supportDoubleCosetEquiv (φ : B →* G) (C : Subgroup B) (H : Subgroup G)
    (P : B→Prop) (Q : G→Prop)
    (hP : ∀ a b, DoubleCoset.mk C (H.comap φ) a=DoubleCoset.mk C (H.comap φ) b → (P a ↔ P b))
    (hQ : ∀ a b, DoubleCoset.mk (C.map φ) H a=DoubleCoset.mk (C.map φ) H b → (Q a ↔ Q b))
    (hPQ : ∀ a, Q (φ a) ↔ P a)
    (hsur : ∀ g, Q g → ∃ a, g⁻¹ * φ a ∈ H) :
    supportDoubleCoset C (H.comap φ) P ≃ supportDoubleCoset (C.map φ) H Q := by
  let f := mapDoubleCoset φ C H
  have hf (a : DoubleCoset.Quotient (C : Set B) (H.comap φ)) : f a =
      DoubleCoset.mk (C.map φ) H (φ a.out) := by
    calc
      f a = f (DoubleCoset.mk C (H.comap φ) a.out) := congrArg f (DoubleCoset.out_eq' a).symm
      _ = _ := mapDoubleCoset_mk φ C H a.out
  let e : supportDoubleCoset C (H.comap φ) P → supportDoubleCoset (C.map φ) H Q :=
    fun a => ⟨f a.val,(hQ _ _ ((DoubleCoset.out_eq' (f a.val)).trans (hf a.val))).mpr
      ((hPQ _).mpr a.prop)⟩
  apply Equiv.ofBijective e
  constructor
  · intro a b hab
    apply Subtype.ext
    exact mapDoubleCoset_injective φ C H (congrArg Subtype.val hab)
  · intro g
    obtain ⟨a,ha⟩ := hsur g.val.out g.prop
    have hga : DoubleCoset.mk (C.map φ) H g.val.out=DoubleCoset.mk (C.map φ) H (φ a) := by
      apply DoubleCoset.eq.mpr
      exact ⟨1,(C.map φ).one_mem,_,ha,by group⟩
    have hPa := (hPQ a).mp ((hQ _ _ hga).mp g.prop)
    let q := DoubleCoset.mk C (H.comap φ) a
    let z : supportDoubleCoset C (H.comap φ) P :=
      ⟨q,(hP _ _ (DoubleCoset.out_eq' q)).mpr hPa⟩
    refine ⟨z,Subtype.ext ?_⟩
    exact hga.symm.trans (DoubleCoset.out_eq' g.val)

theorem supportDoubleCosetEquiv_val (φ : B →* G) (C : Subgroup B) (H : Subgroup G)
    (P : B→Prop) (Q : G→Prop)
    (hP : ∀ a b, DoubleCoset.mk C (H.comap φ) a=DoubleCoset.mk C (H.comap φ) b → (P a ↔ P b))
    (hQ : ∀ a b, DoubleCoset.mk (C.map φ) H a=DoubleCoset.mk (C.map φ) H b → (Q a ↔ Q b))
    (hPQ : ∀ a, Q (φ a) ↔ P a)
    (hsur : ∀ g, Q g → ∃ a, g⁻¹ * φ a ∈ H)
    (a : supportDoubleCoset C (H.comap φ) P) :
    (supportDoubleCosetEquiv φ C H P Q hP hQ hPQ hsur a).val =
      mapDoubleCoset φ C H a.val := rfl

end TruthMines.Core.MeasureTheory.Weil

noncomputable section
open scoped Classical ENNReal
open Set Function MeasureTheory MeasureTheory.Measure Topology
open TruthMines.Core.MeasureTheory.CompactOpenWeil
open TruthMines.Core.MeasureTheory.InverseCoset
open TruthMines.Core.MeasureTheory.Weil

namespace TruthMines.Core.MeasureTheory.Weil
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]

/-- A unit-like test on the actual quotient has precisely the weighted
sum of its supported double cosets. -/
theorem indicator_lintegral_eq_supported_tsum (C H : Subgroup G)
    (μ : Measure G) [IsMulLeftInvariant μ] (hμ : μ H=1)
    (η : Measure C) (ho : IsOpen (H : Set G))
    (P : G→Prop) (hm : MeasurableSet {g | P g})
    (hP : ∀ a b, DoubleCoset.mk C H a=DoubleCoset.mk C H b → (P a ↔ P b)) :
    (∫⁻ q : G ⧸ C, (if P q.out⁻¹ then 1 else 0 : ℝ≥0∞) ∂quotientMeasure C H μ η) =
      ∑' q : supportDoubleCoset C H P, (η (compactStabilizer C H q.val.out))⁻¹ := by
  let f (g : G) : ℝ≥0∞ := if P g then 1 else 0
  have hf : Measurable f := by
    change Measurable (fun g => if g∈{g | P g} then 1 else 0)
    exact measurable_const.indicator hm
  have hleft (c : C) (g : G) : f ((c:G)*g)=f g := by
    have he : DoubleCoset.mk C H g = DoubleCoset.mk C H ((c:G)*g) :=
      DoubleCoset.eq.mpr ⟨c,c.prop,1,H.one_mem,by simp⟩
    change (if P ((c:G)*g) then 1 else 0) = _
    rw [show P ((c:G)*g) = P g from propext (hP _ _ he).symm]
  have hright (h : H) (g : G) : f (g*(h:G))=f g := by
    have he : DoubleCoset.mk C H g = DoubleCoset.mk C H (g*(h:G)) :=
      DoubleCoset.eq.mpr ⟨1,C.one_mem,h,h.prop,by simp⟩
    change (if P (g*(h:G)) then 1 else 0) = _
    rw [show P (g*(h:G)) = P g from propext (hP _ _ he).symm]
  have he : (fun q : G ⧸ C => f q.out⁻¹) = descend C f hleft := by
    funext q
    rw [← descend_inverseCoset C f hleft q.out⁻¹, inverseCoset_out_inv C q]
  change (∫⁻ q : G ⧸ C, f q.out⁻¹ ∂quotientMeasure C H μ η) = _
  rw [he,lintegral_descend_eq_tsum μ η ho hf hleft hright]
  let S : Set (DoubleCoset.Quotient (C : Set G) H) := {q | P q.out}
  let w (q : DoubleCoset.Quotient (C : Set G) H) := (η (compactStabilizer C H q.out))⁻¹
  change (∑' i, w i * f i.out * μ H) = ∑' q : S, w q
  calc
    _ = ∑' i, S.indicator w i := by
      apply tsum_congr
      intro i
      by_cases hi : P i.out <;> simp [S,f,hi,hμ,Set.indicator]
    _ = _ := (tsum_subtype S w).symm

section TwoGroups
variable {B : Type*} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
  [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology B]
variable (φ : B →* G) (C : Subgroup B) (H : Subgroup G)
variable (e : C ≃ₜ* C.map φ) (he : ∀ c : C, (e c : G)=φ c.val)
include he

omit [SecondCountableTopology G] [IsTopologicalGroup B] [BorelSpace B] [SecondCountableTopology B] in
/-- Exact image of the compact stabilizer under the centralizer
homeomorphism, using the actual reflected right subgroup. -/
theorem map_compactStabilizer_mass (η₀ : Measure C) (η : Measure (C.map φ))
    (hη : MeasurePreserving e η₀ η) (ho : IsOpen (H : Set G)) (a : B) :
    η₀ (compactStabilizer C (H.comap φ) a) =
      η (compactStabilizer (C.map φ) H (φ a)) := by
  rw [← hη.map_eq,Measure.map_apply hη.measurable
    (isOpen_compactStabilizer (φ a) ho).measurableSet]
  congr 1
  ext c
  change φ (a⁻¹*(c:B)*a) ∈ H ↔ (φ a)⁻¹*(e c:G)*φ a∈H
  rw [map_mul,map_mul,map_inv,he]

/-- Actual normalized orbital integrals agree when supported double
cosets correspond and the centralizer Haar measures are carried by the
same group homeomorphism. No orbital-value identity is assumed. -/
theorem matched_lintegral (μ₀ : Measure B) [IsMulLeftInvariant μ₀]
    (μ : Measure G) [IsMulLeftInvariant μ]
    (hμ₀ : μ₀ (H.comap φ)=1) (hμ : μ H=1)
    (η₀ : Measure C) (η : Measure (C.map φ))
    [IsMulLeftInvariant η] [IsMulRightInvariant η]
    (hη : MeasurePreserving e η₀ η)
    (ho₀ : IsOpen (H.comap φ : Set B)) (ho : IsOpen (H : Set G))
    (P : B→Prop) (Q : G→Prop)
    (hm₀ : MeasurableSet {g | P g}) (hm : MeasurableSet {g | Q g})
    (hP : ∀ a b, DoubleCoset.mk C (H.comap φ) a=DoubleCoset.mk C (H.comap φ) b → (P a ↔ P b))
    (hQ : ∀ a b, DoubleCoset.mk (C.map φ) H a=DoubleCoset.mk (C.map φ) H b → (Q a ↔ Q b))
    (hPQ : ∀ a, Q (φ a) ↔ P a)
    (hsur : ∀ g, Q g → ∃ a, g⁻¹ * φ a∈H) :
    (∫⁻ q : B ⧸ C, (if P q.out⁻¹ then 1 else 0 : ℝ≥0∞) ∂quotientMeasure C (H.comap φ) μ₀ η₀) =
      ∫⁻ q : G ⧸ C.map φ, (if Q q.out⁻¹ then 1 else 0 : ℝ≥0∞) ∂quotientMeasure (C.map φ) H μ η := by
  rw [indicator_lintegral_eq_supported_tsum C (H.comap φ) μ₀ hμ₀ η₀ ho₀ P hm₀ hP,
    indicator_lintegral_eq_supported_tsum (C.map φ) H μ hμ η ho Q hm hQ]
  let E := supportDoubleCosetEquiv φ C H P Q hP hQ hPQ hsur
  let f (q : supportDoubleCoset (C.map φ) H Q) := (η (compactStabilizer (C.map φ) H q.val.out))⁻¹
  have hw (q : supportDoubleCoset C (H.comap φ) P) :
      DoubleCoset.mk (C.map φ) H (φ q.val.out) = DoubleCoset.mk (C.map φ) H (E q).val.out := by
    calc
      _ = mapDoubleCoset φ C H (DoubleCoset.mk C (H.comap φ) q.val.out) :=
        (mapDoubleCoset_mk φ C H q.val.out).symm
      _ = mapDoubleCoset φ C H q.val := congrArg (mapDoubleCoset φ C H) (DoubleCoset.out_eq' q.val)
      _ = (E q).val := (supportDoubleCosetEquiv_val _ _ _ _ _ _ _ _ _ q).symm
      _ = _ := (DoubleCoset.out_eq' (E q).val).symm
  calc
    _ = ∑' q, f (E q) := by
      apply tsum_congr
      intro q
      change (η₀ (compactStabilizer C (H.comap φ) q.val.out))⁻¹ =
        (η (compactStabilizer (C.map φ) H (E q).val.out))⁻¹
      rw [map_compactStabilizer_mass φ C H e he η₀ η hη ho,
        compactStabilizer_mass_eq η _ _ (hw q)]
    _ = _ := E.tsum_eq f

end TwoGroups
end TruthMines.Core.MeasureTheory.Weil
