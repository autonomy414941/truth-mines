-- SPDX-License-Identifier: MIT
module

public import TruthMines.Core.NumberTheory.Arith.Thesis.Poisson
import Mathlib.MeasureTheory.Constructions.Pi

/-! # Adelic coordinates and the product of the local vector measures

The two ways to order the entries and places give the same topology and the same
finite-block measures, calibrated by the existing scalar self-dual additive Haar.
-/

@[expose] public section

open MeasureTheory MeasureTheory.Measure Set Filter NumberField Topology
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Thesis
open scoped ENNReal RestrictedProduct Classical

namespace TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson

noncomputable section

variable (ι : Type*) [Fintype ι] (K : Type*) [Field K] [NumberField K]

def integerVec (v : Place K) : AddSubgroup (ι → v.Completion) :=
  AddSubgroup.pi Set.univ (fun _ => v.subring.toAddSubgroup)

abbrev RestrictedVec :=
  Πʳ v : Place K, [ι → v.Completion, (integerVec ι K v : Set (ι → v.Completion))]

def toLocal (x : ι → Adele K) : RestrictedVec ι K :=
  ⟨fun _v i => x i _v, (eventually_all.2 fun i : ι => (x i).eventually_mem).mono fun _v hv =>
    (AddSubgroup.mem_pi _).mpr fun i _ => hv i⟩

@[simp] theorem toLocal_apply (x : ι → Adele K) (v : Place K) :
    toLocal ι K x v = fun i => x i v := rfl

def fromLocal (x : RestrictedVec ι K) : ι → Adele K := fun i =>
  ⟨fun v => x v i, x.2.mono fun _v hv =>
    (AddSubgroup.mem_pi _).mp hv i (Set.mem_univ _)⟩

theorem integerVec_isOpen (v : Place K) :
    IsOpen (integerVec ι K v : Set (ι → v.Completion)) := by
  change IsOpen (Set.pi Set.univ fun _ : ι => (v.subring : Set v.Completion))
  exact isOpen_set_pi (Set.finite_univ) (fun _ _ => v.isOpen_subring)

theorem toLocal_continuous : Continuous (toLocal ι K) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have h (i : ι) := ((Adele.tendsto_iff).1 ((continuous_apply i).tendsto x)).2
  choose S hS hs using h
  apply (RProd.tendsto_iff (integerVec_isOpen ι K)).2
  refine ⟨fun v => ?_, ⋂ i, S i, Filter.iInter_mem.2 hS, ?_⟩
  · exact (continuous_pi (fun i => (Adele.continuous_eval v).comp (continuous_apply i))).tendsto x
  · have hAll : ∀ᶠ y in 𝓝 x, ∀ i : ι, ∀ v ∈ S i, y i v ∈ v.subring :=
      eventually_all.2 hs
    filter_upwards [hAll] with y hy v hv
    exact (AddSubgroup.mem_pi _).mpr fun i _ => hy i v (Set.mem_iInter.mp hv i)

theorem fromLocal_continuous : Continuous (fromLocal ι K) := by
  apply continuous_pi
  intro i
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨hc,S,hS,hs⟩ :=
    (RProd.tendsto_iff (integerVec_isOpen ι K)).1 (tendsto_id (x := 𝓝 x))
  apply (Adele.tendsto_iff).2
  refine ⟨fun v => ((continuous_apply i).tendsto (x v)).comp (hc v), S, hS, ?_⟩
  filter_upwards [hs] with y hy v hv
  exact (AddSubgroup.mem_pi _).mp (hy v hv) i (Set.mem_univ _)

def adelicVectorRestrictedEquiv : (ι → Adele K) ≃ₜ+ RestrictedVec ι K where
  toFun := toLocal ι K
  invFun := fromLocal ι K
  left_inv x := by funext i; rfl
  right_inv x := by cases x; rfl
  map_add' x y := rfl
  continuous_toFun := toLocal_continuous ι K
  continuous_invFun := fromLocal_continuous ι K

instance : MeasurableSpace (RestrictedVec ι K) := borel _
instance : BorelSpace (RestrictedVec ι K) := ⟨rfl⟩

def dxVec : Measure (ι → Adele K) := Measure.pi (fun _ => Adele.dx K)

abbrev localVectorMeasure (v : Place K) : Measure (ι → v.Completion) :=
  Measure.pi (fun _ => Place.dx v)

section SigmaMeasures

variable {A : Type*} {B : A → Type*} [Fintype A] [∀ a, Fintype (B a)]
  {X : (a : A) → B a → Type*} [∀ a b, MeasurableSpace (X a b)]
  (μ : ∀ a b, Measure (X a b)) [∀ a b, SigmaFinite (μ a b)]

theorem sigmaFlatten_preserving :
    MeasurePreserving (fun u : ((a : A) → (b : B a) → X a b) => Sigma.uncurry u)
      (Measure.pi fun a => Measure.pi (μ a)) (Measure.pi fun p : Sigma B => μ p.1 p.2) := by
  have hf : Measurable (fun u : ((a : A) → (b : B a) → X a b) => Sigma.uncurry u) :=
    measurable_pi_iff.mpr fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  refine ⟨hf, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hf (MeasurableSet.univ_pi hs)]
  have he : (fun u : ((a : A) → (b : B a) → X a b) => Sigma.uncurry u) ⁻¹'
      Set.pi Set.univ s = Set.pi Set.univ (fun a : A => Set.pi Set.univ (fun b => s ⟨a,b⟩)) := by
    ext u
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    exact ⟨fun h a b => h ⟨a,b⟩, fun h p => h p.1 p.2⟩
  rw [he, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  rw [Fintype.prod_sigma]

end SigmaMeasures

section PiMeasures

variable {I J : Type*} [Fintype I] [Fintype J]
  {α : J → Type*} [∀ j, MeasurableSpace (α j)]
  (μ : ∀ j, Measure (α j)) [∀ j, SigmaFinite (μ j)]

variable {β : I → J → Type*} [∀ i j, MeasurableSpace (β i j)]

def flatten : ((i : I) → (j : J) → β i j) ≃ᵐ ((p : I × J) → β p.1 p.2) where
  toFun x p := x p.1 p.2
  invFun x i j := x (i,j)
  left_inv x := rfl
  right_inv x := by funext p; cases p; rfl
  measurable_toFun := measurable_pi_iff.mpr fun p =>
    (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  measurable_invFun := measurable_pi_iff.mpr fun i =>
    measurable_pi_iff.mpr fun j => measurable_pi_apply (i,j)

theorem flatten_measurePreserving (ν : ∀ i j, Measure (β i j)) [∀ i j, SigmaFinite (ν i j)] :
    MeasurePreserving (flatten : ((i : I) → (j : J) → β i j) ≃ᵐ _)
      (Measure.pi fun i => Measure.pi (ν i)) (Measure.pi fun p : I × J => ν p.1 p.2) := by
  have h₁ := sigmaFlatten_preserving (B := fun _ : I => J) ν
  have h₂ := measurePreserving_piCongrLeft (fun p : I × J => ν p.1 p.2)
    (Equiv.sigmaEquivProd I J)
  exact h₂.comp h₁

theorem swap_measurePreserving :
    MeasurePreserving (fun (x : I → (j : J) → α j) (j : J) (i : I) => x i j)
      (Measure.pi fun _ : I => Measure.pi μ) (Measure.pi fun j : J => Measure.pi (fun _ : I => μ j)) := by
  have h₁ := flatten_measurePreserving (I := I) (J := J) (β := fun _ j => α j) (fun _ j => μ j)
  have h₂ := flatten_measurePreserving (I := J) (J := I) (β := fun j _ => α j) (fun j _ => μ j)
  have h₃ := measurePreserving_piCongrLeft (fun p : J × I => μ p.1) (Equiv.prodComm I J)
  exact (h₂.symm).comp (h₃.comp h₁)

end PiMeasures

section TransposeBlocks

variable {ι K}

theorem projective_map :
    RProd.Projective
      ((dxVec ι K).map (toLocal ι K)) (localVectorMeasure ι K) := by
  unfold dxVec
  have hs (S : Finset (Place K)) :
      MeasurableSet (RProd.slice (A := fun v => (integerVec ι K v : Set (ι → v.Completion))) S) :=
    (RestrictedProduct.isOpen_forall_imp_mem (integerVec_isOpen ι K)).measurableSet
  refine ⟨hs, ?_⟩
  have hp := (Adele.projective K).eventually
  filter_upwards [hp] with S hS
  have pre : (toLocal ι K) ⁻¹' RProd.slice S =
      Set.pi Set.univ (fun _ : ι => RProd.slice (X := fun v : Place K => v.Completion) (A := fun v => (v.subring : Set v.Completion)) S) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, RProd.slice, Set.mem_ofPred_eq]
    constructor
    · intro h i v hv
      exact (AddSubgroup.mem_pi _).mp (h v hv) i (Set.mem_univ _)
    · intro h v hv
      exact (AddSubgroup.mem_pi _).mpr fun i _ => h i v hv
  let f : (ι → Adele K) → RestrictedVec ι K := toLocal ι K
  have hf : Measurable f := (toLocal_continuous ι K).measurable
  rw [Measure.restrict_map hf (hs S), pre,
    Measure.restrict_pi_pi]
  have hpi := measurePreserving_pi
    (fun _ : ι => (Adele.dx K).restrict (RProd.slice S))
    (fun _ : ι => Measure.pi (fun v : S => (v : Place K).dx))
    (f := fun (_ : ι) (x : Adele K) (v : S) => x v) (fun _ => hS)
  have hb : Measurable (fun (x : RestrictedVec ι K) (v : S) => x (v : Place K)) :=
    measurable_pi_iff.mpr fun v => (RestrictedProduct.continuous_eval (v : Place K)).measurable
  refine ⟨hb, ?_⟩
  exact (Measure.map_map hb hf).trans
    (((swap_measurePreserving (I := ι) (fun v : S => (v : Place K).dx)).comp hpi).map_eq)

end TransposeBlocks


end

end TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson

end
