module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.DirectLimitFlat
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale

/-!
# Sequential ind-étale algebras and their actual affine schemes

The native weakly étale algebra condition passes to a sequential
ind-étale algebra. The tensor diagonal is checked by lifting finitely
many coefficients to one finite tensor stage, and then using
the actual flat diagonal at that stage. The affine scheme comparison
uses the native pullback-Spec isomorphism.

Reference: Stacks Project, Lemma 15.106.14 (Tag 092N), part (3).
-/

@[expose] public section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry TensorProduct

universe u
noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Sequential

variable {R : Type u} [CommRing R]
variable {G : ℕ → Type u} [∀ i, CommRing (G i)] [∀ i, Algebra R (G i)]
variable (f : ∀ i j, i ≤ j → G i →ₐ[R] G j) [DirectedSystem G (f · · ·)]

local notation "D" => DirectLimit G f
local notation "I" => DirectLimit.Algebra.of G f

/-- Map the actual tensor square of each stage into the tensor square
of the algebra limit. -/
def stageTensorTo (i : ℕ) : G i ⊗[R] G i →ₐ[R] D ⊗[R] D :=
  Algebra.TensorProduct.map (I i) (I i)

lemma stageTensorTo_transition (i j : ℕ) (h : i ≤ j) (z : G i ⊗[R] G i) :
    stageTensorTo f j (Algebra.TensorProduct.map (f i j h) (f i j h) z) =
      stageTensorTo f i z := by
  induction z using TensorProduct.inductionOn with
  | tmul a b => simp [stageTensorTo]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- A single tensor in the true tensor square of the colimit is in
the image of a stage above any fixed index. -/
theorem stageTensorTo_lift_ge (i : ℕ) (z : D ⊗[R] D) :
    ∃ j, i ≤ j ∧ ∃ w : G j ⊗[R] G j, stageTensorTo f j w = z := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
      let x : Fin 2 → D := fun t => if t = 0 then a else b
      obtain ⟨j,hij,y,hy⟩ := algebraDirectLimit_finite_lift_ge f i x
      refine ⟨j,hij,y 0 ⊗ₜ[R] y 1, ?_⟩
      have ha : I j (y 0) = a := by simpa [x] using hy 0
      have hb : I j (y 1) = b := by simpa [x] using hy 1
      rw [stageTensorTo, Algebra.TensorProduct.map_tmul, ha, hb]
  | add x y hx hy =>
      obtain ⟨j,hij,a,ha⟩ := hx
      obtain ⟨k,hik,b,hb⟩ := hy
      let m := max j k
      let hjm : j ≤ m := le_max_left _ _
      let hkm : k ≤ m := le_max_right _ _
      refine ⟨m, le_trans hij hjm,
        Algebra.TensorProduct.map (f j m hjm) (f j m hjm) a +
          Algebra.TensorProduct.map (f k m hkm) (f k m hkm) b, ?_⟩
      rw [map_add, stageTensorTo_transition, stageTensorTo_transition, ha, hb]

/-- Every finite coefficient tuple in the tensor square lifts to a
single actual finite tensor stage. -/
theorem stageTensorTo_finite_lift {n : ℕ} (z : Fin n → D ⊗[R] D) :
    ∃ j, ∃ w : Fin n → G j ⊗[R] G j, ∀ t, stageTensorTo f j (w t) = z t := by
  have h (t : Fin n) := stageTensorTo_lift_ge f 0 (z t)
  choose j hj w hw using h
  let m := Finset.univ.sup j
  have hm (t : Fin n) : j t ≤ m := Finset.le_sup (f := j) (Finset.mem_univ t)
  refine ⟨m, fun t => Algebra.TensorProduct.map (f (j t) m (hm t)) (f (j t) m (hm t)) (w t), ?_⟩
  intro t
  rw [stageTensorTo_transition, hw]

/-- The actual sequential colimit is weakly étale when the
components are weakly étale and the transition maps flat. -/
theorem weaklyEtale_sequential [∀ i, Algebra.WeaklyEtale R (G i)]
    (hf : ∀ i j h, (f i j h).toRingHom.Flat) : Algebra.WeaklyEtale R D := by
  let _ : ∀ i, Module.Flat R (G i) := fun i => inferInstance
  refine ⟨?_, ?_⟩
  · exact flat_algebraDirectLimit (R := R) (G := G) f
  let A := fun i => G i ⊗[R] G i
  let T := D ⊗[R] D
  let μ : T →ₐ[R] D := Algebra.TensorProduct.lmul' R
  let φ : ∀ i, A i →ₐ[R] T := stageTensorTo f
  let _ : Algebra T D := μ.toRingHom.toAlgebra
  change Module.Flat T D
  let instAT (i : ℕ) : Algebra (A i) T := (φ i).toRingHom.toAlgebra
  let instAD (i : ℕ) : Algebra (A i) D := (μ.comp (φ i)).toRingHom.toAlgebra
  let _ : ∀ i, Algebra (A i) T := instAT
  let _ : ∀ i, Algebra (A i) D := instAD
  let _ : ∀ i, SMul (A i) T := fun i => (instAT i).toSMul
  let _ : ∀ i, Module (A i) D := fun i => (instAD i).toModule
  let _ : ∀ i, IsScalarTower (A i) T D := fun i => ⟨by
    intro a b c
    change μ (φ i a * b) * c = μ (φ i a) * (μ b * c)
    rw [map_mul, mul_assoc]⟩
  let _ : ∀ i, Module.Flat (A i) D := fun i => by
    change (μ.comp (φ i)).toRingHom.Flat
    have e : μ.comp (φ i) =
        (I i).comp (Algebra.TensorProduct.lmul' R (S := G i)) := by
      apply AlgHom.ext
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul a b =>
          change (I i) a * (I i) b = (I i) (a*b)
          exact (map_mul (I i) a b).symm
      | add a b ha hb => simp only [map_add, ha, hb]
    rw [e]
    exact RingHom.Flat.comp (Algebra.WeaklyEtale.flat_lmul' R (G i))
      (flat_of_algebraDirectLimit f hf i)
  apply flat_of_finite_coefficient_lifts (A := A)
  intro n z
  exact stageTensorTo_finite_lift f z

/-- The ind-étale case: an actual sequential colimit of étale
algebras is weakly étale. -/
theorem weaklyEtale_sequential_of_etale [∀ i, Algebra.Etale R (G i)] :
    Algebra.WeaklyEtale R D := by
  apply weaklyEtale_sequential f
  intro i j h
  let _ : Algebra (G i) (G j) := (f i j h).toRingHom.toAlgebra
  let _ : IsScalarTower R (G i) (G j) := IsScalarTower.of_algebraMap_eq
    (fun r => ((f i j h).commutes r).symm)
  let _ : Algebra.Etale (G i) (G j) := Algebra.Etale.of_restrictScalars R _ _
  exact Algebra.Smooth.flat (G i) (G j)

end Sequential

/-- A native weakly étale algebra induces a weakly étale morphism of
the actual affine schemes. -/
theorem weaklyEtale_spec_of_algebra (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.WeaklyEtale R S] :
    WeaklyEtale (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
  refine ⟨?_, ?_⟩
  · rw [Flat.SpecMap_iff]
    change (algebraMap R S).Flat
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  · rw [diagonal_SpecMap]
    apply MorphismProperty.comp_mem @Flat
    · rw [Flat.SpecMap_iff]
      exact Algebra.WeaklyEtale.flat_lmul' R S
    · infer_instance

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
