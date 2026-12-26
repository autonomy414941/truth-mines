/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ContinuousCupHomology

/-! Associativity and the degree-zero symmetry of the canonical
continuous cup product, proved on its actual cocycle representatives. -/

@[expose] public noncomputable section

open CategoryTheory TopRep ContRepresentation HomologicalComplex
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

universe u
set_option backward.isDefEq.respectTransparency false

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
variable {A B C D E F : Rep.{u} k G}

section Assoc

variable (P : A →ₗ[k] B →ₗ[k] D) (Q : D →ₗ[k] C →ₗ[k] F)
  (R : B →ₗ[k] C →ₗ[k] E) (T : A →ₗ[k] E →ₗ[k] F)
variable (hP : ∀ g a b, P (A.ρ g a) (B.ρ g b) = D.ρ g (P a b))
  (hQ : ∀ g a b, Q (D.ρ g a) (C.ρ g b) = F.ρ g (Q a b))
  (hR : ∀ g a b, R (B.ρ g a) (C.ρ g b) = E.ρ g (R a b))
  (hT : ∀ g a b, T (A.ρ g a) (E.ρ g b) = F.ρ g (T a b))
variable (hassoc : ∀ a b c, Q (P a b) c = T a (R b c))

include hassoc in
/-- NSW 1.4.4: associativity for compatible coefficient pairings in the
actual native continuous cohomology, in every nonnegative degree. -/
theorem nativeContinuousCup_associative (p q r n : ℕ) (h : p+q+r=n)
    (a : continuousCohomology p (discreteTopRep A))
    (b : continuousCohomology q (discreteTopRep B))
    (c : continuousCohomology r (discreteTopRep C)) :
    nativeContinuousCupAt Q hQ (p+q) r n h (nativeContinuousCup P hP p q a b) c =
      nativeContinuousCupAt T hT p (q+r) n (by omega) a (nativeContinuousCup R hR q r b c) := by
  obtain ⟨a,rfl⟩ := nativeTupleClass_surjective A p a
  obtain ⟨b,rfl⟩ := nativeTupleClass_surjective B q b
  obtain ⟨c,rfl⟩ := nativeTupleClass_surjective C r c
  unfold nativeContinuousCup
  rw [nativeContinuousCupAt_class,nativeContinuousCupAt_class,nativeContinuousCupAt_class,
    nativeContinuousCupAt_class]
  apply congrArg (nativeTupleClass F n)
  apply Subtype.ext
  apply Subtype.ext
  funext v
  change (continuousTupleCupAt Q hQ (p+q) r n h
      (continuousTupleCupAt P hP p q (p+q) rfl a.val b.val) c.val).val v =
    (continuousTupleCupAt T hT p (q+r) n (by omega) a.val
      (continuousTupleCupAt R hR q r (q+r) rfl b.val c.val)).val v
  rw [continuousTupleCupAt_eval,continuousTupleCupAt_eval,hassoc,
    continuousTupleCupAt_eval,continuousTupleCupAt_eval]
  simp only [Nat.add_assoc]

end Assoc

/-- A homogeneous degree-zero cocycle is constant across all singleton
tuples. -/
theorem tupleCycle_zero_constant (a : tupleCycles A G 0) (v w : Fin 1 → G) :
    a.val.val v = a.val.val w := by
  let u : Fin 2 → G := Fin.cons (v 0) (fun _ => w 0)
  have hd : (equivariantTupleComplex A G).d 0 1 a.val = 0 := a.prop
  have h := congrArg (fun z : equivariantTupleSubmodule A G 1 => z.val u) hd
  rw [equivariantTupleComplex_d_apply,Fin.sum_univ_two] at h
  have h₀ : u ∘ (0 : Fin 2).succAbove = w := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  have h₁ : u ∘ (1 : Fin 2).succAbove = v := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  rw [h₀,h₁] at h
  change (1 : ℤ) • a.val.val w + (-1 : ℤ) • a.val.val v = 0 at h
  simp only [one_zsmul,neg_one_zsmul] at h
  exact (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h)).symm

variable (P : A →ₗ[k] B →ₗ[k] C)
variable (hP : ∀ g a b, P (A.ρ g a) (B.ρ g b) = C.ρ g (P a b))

include hP in
theorem flippedCupPairing_equivariant (g : G) (b : B) (a : A) :
    P.flip (B.ρ g b) (A.ρ g a) = C.ρ g (P.flip b a) :=
  hP g a b

/-- Symmetry with a degree-zero input; no dimension shift is needed. -/
theorem nativeContinuousCup_zero_comm (q : ℕ)
    (a : continuousCohomology 0 (discreteTopRep A))
    (b : continuousCohomology q (discreteTopRep B)) :
    nativeContinuousCupAt P hP 0 q q (Nat.zero_add q) a b =
      nativeContinuousCupAt P.flip (flippedCupPairing_equivariant P hP) q 0 q rfl b a := by
  obtain ⟨a,rfl⟩ := nativeTupleClass_surjective A 0 a
  obtain ⟨b,rfl⟩ := nativeTupleClass_surjective B q b
  rw [nativeContinuousCupAt_class,nativeContinuousCupAt_class]
  apply congrArg (nativeTupleClass C q)
  apply Subtype.ext
  apply Subtype.ext
  funext v
  change (continuousTupleCupAt P hP 0 q q (Nat.zero_add q) a.val b.val).val v =
    (continuousTupleCupAt P.flip (flippedCupPairing_equivariant P hP) q 0 q rfl b.val a.val).val v
  change P (a.val.val (v ∘ cupFront 0 q q (Nat.zero_add q)))
    (b.val.val (v ∘ cupBack 0 q q (Nat.zero_add q))) =
    P (a.val.val (v ∘ cupBack q 0 q rfl)) (b.val.val (v ∘ cupFront q 0 q rfl))
  have hb : v ∘ cupBack 0 q q (Nat.zero_add q) = v ∘ cupFront q 0 q rfl := by
    funext i
    apply congrArg v
    apply Fin.ext
    simp [cupBack,cupFront]
  rw [hb]
  exact congrArg (fun x => P x (b.val.val (v ∘ cupFront q 0 q rfl)))
    (tupleCycle_zero_constant a _ _)


section Tensor

open MonoidalCategory
open scoped TensorProduct

/-- The actual tensor-product pairing for Mathlib's monoidal
category of representations. -/
def nativeTensorCupPairing (U V : Rep.{u} k G) : U →ₗ[k] V →ₗ[k] (MonoidalCategory.tensorObj U V : Rep.{u} k G) :=
  TensorProduct.mk k U V

theorem nativeTensorCupPairing_equivariant (U V : Rep.{u} k G) (g : G) (a : U) (b : V) :
    nativeTensorCupPairing U V (U.ρ g a) (V.ρ g b) =
      (MonoidalCategory.tensorObj U V : Rep.{u} k G).ρ g (nativeTensorCupPairing U V a b) := by
  change (U.ρ g a) ⊗ₜ[k] (V.ρ g b) = (U.ρ.tprod V.ρ) g (a ⊗ₜ[k] b)
  rw [Representation.tprod_apply,TensorProduct.map_tmul]

/-- The standard tensor-valued native continuous cup product
H^p(G,U) × H^q(G,V) → H^(p+q)(G,U ⊗ V). The previously proved
pairing-valued construction is its composition with the given
coefficient pairing. -/
def nativeContinuousTensorCup (U V : Rep.{u} k G) (p q : ℕ) :
    (continuousCohomology p (discreteTopRep U) : Type u) →ₗ[k]
      (continuousCohomology q (discreteTopRep V) : Type u) →ₗ[k]
      (continuousCohomology (p+q) (discreteTopRep (MonoidalCategory.tensorObj U V)) : Type u) :=
  nativeContinuousCup (nativeTensorCupPairing U V) (nativeTensorCupPairing_equivariant U V) p q

end Tensor

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
