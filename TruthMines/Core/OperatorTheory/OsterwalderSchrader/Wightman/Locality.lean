module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.Minkowski
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.Cyclicity

/-! # Spacelike locality on the common invariant Wightman domain -/

@[expose] public section

set_option autoImplicit false

open Set
open scoped SchwartzMap Topology

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman

open Schwinger

def SpacelikeSeparated (f g : Test 1) : Prop :=
  ∀ x ∈ tsupport (f : (Fin 1 → Euclidean4) → ℂ),
    ∀ y ∈ tsupport (g : (Fin 1 → Euclidean4) → ℂ), spacelike (x 0) (y 0)

private def localTest {m n : ℕ} (u : Test m) (f g : Test 1) (v : Test n) :
    Test (m+2+n) :=
  combineTests (m:=m+1+1) (n:=n) (combineTests (m:=m+1) (n:=1) (combineTests u f) g) v

private theorem localTest_apply {m n : ℕ} (u : Test m) (f g : Test 1) (v : Test n)
    (x : Fin (m+2+n) → Euclidean4) :
    localTest u f g v x =
      u (fun i => x (Fin.castAdd n (Fin.castAdd 2 i))) *
      f (fun _ => x (adjacentFirst m n)) *
      g (fun _ => x (adjacentSecond m n)) *
      v (fun i => x (Fin.natAdd (m+2) i)) := by
  have e₁ (i : Fin m) :
      Fin.castAdd n (Fin.castAdd 1 (Fin.castAdd 1 i)) = Fin.castAdd n (Fin.castAdd 2 i) := by
    apply Fin.ext
    rfl
  have e₂ (i : Fin 1) :
      Fin.castAdd n (Fin.castAdd 1 (Fin.natAdd m i)) = adjacentFirst m n := by
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    apply Fin.ext
    simp [adjacentFirst]
  have e₃ (i : Fin 1) :
      Fin.castAdd n (Fin.natAdd (m+1) i) = adjacentSecond m n := by
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    apply Fin.ext
    simp [adjacentSecond]
  simp only [localTest, combineTests_apply, e₁, e₂, e₃]

private theorem localTest_support {m n : ℕ} (u : Test m) (f g : Test 1) (v : Test n)
    (h : SpacelikeSeparated f g) :
    ∀ x ∈ tsupport (localTest u f g v : (Fin (m+2+n) → Euclidean4) → ℂ),
      spacelike (x (adjacentFirst m n)) (x (adjacentSecond m n)) := by
  let P : (Fin (m+2+n) → Euclidean4) → (Fin 1 → Euclidean4) :=
    fun x _ => x (adjacentFirst m n)
  let Q : (Fin (m+2+n) → Euclidean4) → (Fin 1 → Euclidean4) :=
    fun x _ => x (adjacentSecond m n)
  have hP : Continuous P := continuous_pi fun _ => continuous_apply _
  have hQ : Continuous Q := continuous_pi fun _ => continuous_apply _
  have hsP : Function.support (localTest u f g v : (Fin (m+2+n) → Euclidean4) → ℂ) ⊆
      P ⁻¹' tsupport (f : (Fin 1 → Euclidean4) → ℂ) := by
    intro x hx
    rw [mem_preimage]
    apply subset_closure
    rw [Function.mem_support] at hx ⊢
    rw [localTest_apply] at hx
    intro h0
    apply hx
    change f (fun _ => x (adjacentFirst m n)) = 0 at h0
    simp [h0]
  have hsQ : Function.support (localTest u f g v : (Fin (m+2+n) → Euclidean4) → ℂ) ⊆
      Q ⁻¹' tsupport (g : (Fin 1 → Euclidean4) → ℂ) := by
    intro x hx
    rw [mem_preimage]
    apply subset_closure
    rw [Function.mem_support] at hx ⊢
    rw [localTest_apply] at hx
    intro h0
    apply hx
    change g (fun _ => x (adjacentSecond m n)) = 0 at h0
    simp [h0]
  intro x hx
  exact h (P x) (closure_minimal hsP (isClosed_closure.preimage hP) hx)
    (Q x) (closure_minimal hsQ (isClosed_closure.preimage hQ) hx)

private theorem localTest_swap {m n : ℕ} (u : Test m) (f g : Test 1) (v : Test n) :
    permutationTest _ (Equiv.swap (adjacentFirst m n) (adjacentSecond m n))
      (localTest u f g v) = localTest u g f v := by
  ext x
  rw [permutationTest_apply, Equiv.symm_swap, localTest_apply, localTest_apply]
  have hi (i : Fin m) :
      Equiv.swap (adjacentFirst m n) (adjacentSecond m n) (Fin.castAdd n (Fin.castAdd 2 i)) =
        Fin.castAdd n (Fin.castAdd 2 i) := by
    apply Equiv.swap_apply_of_ne_of_ne
    · intro e
      have he := congrArg Fin.val e
      simp [adjacentFirst] at he
      omega
    · intro e
      have he := congrArg Fin.val e
      simp [adjacentSecond] at he
      omega
  have hj (i : Fin n) :
      Equiv.swap (adjacentFirst m n) (adjacentSecond m n) (Fin.natAdd (m+2) i) =
        Fin.natAdd (m+2) i := by
    apply Equiv.swap_apply_of_ne_of_ne
    · intro e
      have he := congrArg Fin.val e
      simp [adjacentFirst] at he
      omega
    · intro e
      have he := congrArg Fin.val e
      simp [adjacentSecond] at he
      omega
  simp only [hi, hj, Equiv.swap_apply_left, Equiv.swap_apply_right]
  ring

variable {W : DistributionFamily} (d : Axioms W)

include d in
private theorem local_kernel (f g : Test 1) (h : SpacelikeSeparated f g) (x y : Word) :
    kernel W x ((Word.mk 1 f).tensor ((Word.mk 1 g).tensor y)) =
      kernel W x ((Word.mk 1 g).tensor ((Word.mk 1 f).tensor y)) := by
  rcases x with ⟨m,u⟩
  rcases y with ⟨n,v⟩
  let ua := reflectedAdjoint (LinearIsometryEquiv.refl ℝ Euclidean4) u
  have he := d.locality m n (localTest ua f g v) (localTest_support ua f g v h)
  rw [localTest_swap] at he
  unfold kernel
  simp only [← Word.tensor_assoc]
  exact he

include d in
theorem local_pair (f g : Test 1) (h : SpacelikeSeparated f g) (p q : Polynomial) :
    pair W p (leftMultiply ⟨1,f⟩ (leftMultiply ⟨1,g⟩ q)) =
      pair W p (leftMultiply ⟨1,g⟩ (leftMultiply ⟨1,f⟩ q)) := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p r hp hr => rw [pair_add_left, pair_add_left, hp, hr]
  | single x a =>
      induction q using Finsupp.induction_linear with
      | zero => simp
      | add q r hq hr => simp only [map_add, pair_add_right, hq, hr]
      | single y b => simp [local_kernel d f g h]

/-- The actual smeared fields commute at spacelike separated supports
on the reconstructed common dense invariant domain. -/
theorem spacelike_commutativity (f g : Test 1) (h : SpacelikeSeparated f g) :
    (smearedField d.toPositiveData f).comp (smearedField d.toPositiveData g) =
      (smearedField d.toPositiveData g).comp (smearedField d.toPositiveData f) := by
  apply LinearMap.ext
  intro v
  obtain ⟨q,rfl⟩ := domainVector_surjective d.toPositiveData v
  apply Subtype.ext
  simp only [LinearMap.comp_apply, smearedField, field_domainVector, domainVector_coe]
  exact quantize_eq_of_pair d.toPositiveData _ _ (fun p => local_pair d f g h p q)

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman
