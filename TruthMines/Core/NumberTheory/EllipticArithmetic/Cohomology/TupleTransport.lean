/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.NativeContinuousTupleComplex

/-!
# Transport of discrete continuous cohomology vanishing

The actual homogeneous cochains and their differentials depend on the
additive group of the coefficients and its action. An additive equivariant
isomorphism, even across coefficient rings and a topological group
isomorphism, preserves vanishing in every positive degree.
-/

@[expose] public noncomputable section

open CategoryTheory HomologicalComplex
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

set_option backward.isDefEq.respectTransparency false

universe u
variable {k l G H : Type u} [CommRing k] [CommRing l]
    [TopologicalSpace k] [DiscreteTopology k] [TopologicalSpace l] [DiscreteTopology l]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]

/-- In positive degree, triviality of actual native continuous cohomology
is equivalent to the homogeneous boundary criterion. -/
theorem nativeTupleBoundary_iff (A : Rep.{u} k G) (n : ℕ) :
    Subsingleton (continuousCohomology (n+1) (discreteTopRep A)) ↔
    (∀ c : equivariantTupleSubmodule A G (n+1),
      (equivariantTupleComplex A G).d (n+1) (n+2) c = 0 →
      ∃ b, (equivariantTupleComplex A G).d n (n+1) b = c) := by
  let C := equivariantTupleComplex A G
  let e := nativeContinuousTupleCohomologyEquiv A (n+1)
  have he : Subsingleton (continuousCohomology (n+1) (discreteTopRep A)) ↔
      (C.sc (n+1)).Exact := by
    rw [(C.sc (n+1)).exact_iff_isZero_homology, ModuleCat.isZero_iff_subsingleton]
    exact ⟨fun h => ⟨fun a b => e.symm.injective (h.elim _ _)⟩,
      fun h => ⟨fun a b => e.injective (h.elim _ _)⟩⟩
  rw [he]
  constructor
  · intro h c hc
    have he' := (ShortComplex.exact_iff_of_iso (C.isoSc' (i := n) (j := n+1) (k := n+2)
      (CochainComplex.prev_nat_succ n) (CochainComplex.next ℕ (n+1)))).1 h
    exact ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 he' c).1 hc
  · intro h
    apply (ShortComplex.exact_iff_of_iso (C.isoSc' (i := n) (j := n+1) (k := n+2)
      (CochainComplex.prev_nat_succ n) (CochainComplex.next ℕ (n+1)))).2
    apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
    intro c
    constructor
    · exact h c
    · rintro ⟨b,rfl⟩
      exact congrArg (fun f => f b) (C.d_comp_d n (n+1) (n+2))

variable (A : Rep.{u} k G) (B : Rep.{u} l H)
    (e : G ≃ₜ* H) (f : A ≃+ B)
    (hf : ∀ g a, f (A.ρ g a) = B.ρ (e g) (f a))

/-- The actual transport of a discrete homogeneous cochain along the
group and additive coefficient equivalences. -/
def equivariantTupleTransport (n : ℕ)
    (c : equivariantTupleSubmodule A G n) :
    equivariantTupleSubmodule B H n := by
  let ψ : (Fin (n+1) → H) → (Fin (n+1) → G) := fun v i => e.symm (v i)
  refine ⟨fun v => f (c.val (ψ v)),
    (c.prop.1.comp_continuous (continuous_pi fun i =>
      e.symm.continuous_toFun.comp (continuous_apply i))).comp f,?_⟩
  intro h v
  have hv : ψ (fun i => h • v i) = fun i => e.symm h • ψ v i := by
    funext i
    exact map_mul e.symm _ _
  change f (c.val (ψ (fun i => h • v i))) = B.ρ h (f (c.val (ψ v)))
  rw [hv,c.prop.2,hf,e.apply_symm_apply]

theorem equivariantTupleTransport_d (n : ℕ) (c : equivariantTupleSubmodule A G n) :
    (equivariantTupleComplex B H).d n (n+1)
      (equivariantTupleTransport A B e f hf n c) =
    equivariantTupleTransport A B e f hf (n+1)
      ((equivariantTupleComplex A G).d n (n+1) c) := by
  apply Subtype.ext
  funext v
  rw [equivariantTupleComplex_d_apply]
  change (∑ i : Fin (n+2), (-1 : ℤ)^(i:ℕ) • f (c.val (fun j => e.symm (v (i.succAbove j))))) =
    f (((equivariantTupleComplex A G).d n (n+1) c).val (fun j => e.symm (v j)))
  rw [equivariantTupleComplex_d_apply,map_sum]
  simp only [map_zsmul]
  rfl

theorem equivariantTupleTransport_zero (n : ℕ) :
    equivariantTupleTransport A B e f hf n 0 = 0 := by
  apply Subtype.ext
  funext v
  exact map_zero f

include hf in
theorem transport_inverse_intertwines (h : H) (b : B) :
    f.symm (B.ρ h b) = A.ρ (e.symm h) (f.symm b) := by
  apply f.injective
  rw [f.apply_symm_apply,hf,e.apply_symm_apply,f.apply_symm_apply]

theorem equivariantTupleTransport_symm_apply (n : ℕ)
    (c : equivariantTupleSubmodule A G n) :
    equivariantTupleTransport B A e.symm f.symm
      (transport_inverse_intertwines A B e f hf) n
      (equivariantTupleTransport A B e f hf n c) = c := by
  apply Subtype.ext
  funext v
  change f.symm (f (c.val (fun i => e.symm (e (v i))))) = c.val v
  simp only [e.symm_apply_apply,f.symm_apply_apply]

include hf in
/-- Vanishing of native continuous cohomology transports across actual
topological group and additive equivariant coefficient isomorphisms, with
no need for the coefficient rings to be the same. -/
theorem nativeContinuousCohomology_succ_subsingleton_transport (n : ℕ)
    (h : Subsingleton (continuousCohomology (n+1) (discreteTopRep B))) :
    Subsingleton (continuousCohomology (n+1) (discreteTopRep A)) := by
  apply (nativeTupleBoundary_iff A n).2
  intro c hc
  let c' := equivariantTupleTransport A B e f hf (n+1) c
  have hc' : (equivariantTupleComplex B H).d (n+1) (n+2) c' = 0 := by
    rw [equivariantTupleTransport_d,hc,equivariantTupleTransport_zero]
  obtain ⟨b,hb⟩ := (nativeTupleBoundary_iff B n).1 h c' hc'
  let hfi := transport_inverse_intertwines A B e f hf
  refine ⟨equivariantTupleTransport B A e.symm f.symm hfi n b,?_⟩
  rw [equivariantTupleTransport_d,hb]
  exact equivariantTupleTransport_symm_apply A B e f hf (n+1) c

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
