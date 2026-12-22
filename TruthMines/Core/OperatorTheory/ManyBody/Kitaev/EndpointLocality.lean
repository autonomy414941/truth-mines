/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.OperatorTheory.ManyBody.Kitaev.Endpoint

/-!
# Local support of the physical history Hamiltonian

Each guard difference uses at most three clock qubits and the two data qubits
of its gate. Taking its Gram matrix does not enlarge that tensor support.
Both families of diagonal penalties use at most two qubits.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix Kronecker

namespace TruthMines.Core.OperatorTheory.ManyBody.Kitaev

noncomputable section

variable {T n : ℕ}

private def center (k : Fin T) : {i // i ∈ guardSites k} :=
  ⟨k, by simp [guardSites]⟩

private def before (k : Fin T) : {i // i ∈ guardSites k} :=
  ⟨prevSite k, by simp [guardSites]⟩

private def after (k : Fin T) : {i // i ∈ guardSites k} :=
  ⟨nextSite k, by simp [guardSites]⟩

private def LocalGuard (k : Fin T) (a : On (guardSites k)) : Prop :=
  a (center k) = 0 ∧ (0 < k.val → a (before k) = 1) ∧
    (k.val + 1 < T → a (after k) = 0)

private theorem localGuard_restrict (k : Fin T) (x : Clock T) :
    LocalGuard k (splitSites (guardSites k) x).1 ↔ LowerGuard k x := Iff.rfl

private theorem restrict_raise (k : Fin T) (x : Clock T) :
    (splitSites (guardSites k) (raise k x)).1 =
      Function.update (splitSites (guardSites k) x).1 (center k) 1 := by
  funext i
  by_cases hi : i = center k
  · subst i
    change Function.update x k 1 k =
      Function.update (splitSites (guardSites k) x).1 (center k) 1 (center k)
    simp
  · have hv : i.val ≠ k := fun hv => hi (Subtype.ext hv)
    change Function.update x k 1 i.val =
      Function.update (splitSites (guardSites k) x).1 (center k) 1 i
    rw [Function.update_of_ne hv, Function.update_of_ne hi]
    rfl

private theorem spectators_raise (k : Fin T) (x : Clock T) :
    (splitSites (guardSites k) (raise k x)).2 = (splitSites (guardSites k) x).2 := by
  funext i
  have hv : i.val ≠ k := fun hv => i.property (hv.symm ▸ (center k).property)
  exact Function.update_of_ne hv ..

private def localLower (k : Fin T) : Op (On (guardSites k)) := by
  classical
  exact Matrix.diagonal fun a => if LocalGuard k a then 1 else 0

private def localPull (k : Fin T) : Op (On (guardSites k)) := by
  classical
  exact Matrix.of fun x y => if LocalGuard k x ∧ y = Function.update x (center k) 1 then 1 else 0

private theorem lowerProjector_lift (k : Fin T) :
    lowerProjector k = lift (guardSites k) (localLower k) := by
  classical
  unfold lowerProjector lift localLower
  rw [inflate_diagonal]
  congr 1

private theorem pullTransition_lift (k : Fin T) :
    pullTransition k = lift (guardSites k) (localPull k) := by
  classical
  ext x y
  simp only [pullTransition, lift, localPull, inflate_apply, Matrix.of_apply,
    localGuard_restrict, ← restrict_raise]
  let e := splitSites (guardSites k)
  by_cases h : (e x).2 = (e y).2
  · have hy : (e y).1 = (e (raise k x)).1 ↔ y = raise k x := by
      constructor
      · intro h₁
        exact e.injective (Prod.ext h₁ (h.symm.trans (spectators_raise k x).symm))
      · exact congrArg (fun z => (e z).1)
    change (if LowerGuard k x ∧ y = raise k x then (1 : ℂ) else 0) =
      if (e x).2 = (e y).2 then
        if LowerGuard k x ∧ (e y).1 = (e (raise k x)).1 then 1 else 0
      else 0
    rw [ite_eq_left h]
    simp only [hy]
  · have hy : y ≠ raise k x := fun hy => h (hy.symm ▸ (spectators_raise k x).symm)
    change (if LowerGuard k x ∧ y = raise k x then (1 : ℂ) else 0) =
      if (e x).2 = (e y).2 then _ else 0
    simp [h, hy]

private theorem propagation_local (G : Circuit T n) (k : Fin T) :
    IsLocal 5 (propagationTerm G k) := by
  let S := guardSites k
  let R := (G k).sites
  let d : Op (On S × On R) := localLower k ⊗ₖ 1 - localPull k ⊗ₖ (G k).matrix.valᴴ
  have hd : inflate (splitPair S R) d = propagationDifference G k := by
    unfold d
    rw [inflate_sub]
    change liftPair S R (localLower k ⊗ₖ 1) - liftPair S R (localPull k ⊗ₖ _) = _
    rw [liftPair_kronecker, liftPair_kronecker, ← lowerProjector_lift, ← pullTransition_lift]
    unfold propagationDifference Gate.onRegister
    have h₁ : lift R (1 : Op (On R)) = 1 := inflate_one (splitSites R)
    have h₂ : lift R (G k).matrix.valᴴ = (lift R (G k).matrix.val)ᴴ :=
      (inflate_adjoint (splitSites R) (G k).matrix.val).symm
    rw [h₁, h₂]
  refine ⟨S, R, (1 / 2 : ℂ) • (dᴴ * d), ?_, ?_⟩
  · exact (Nat.add_le_add (guardSites_card k) (G k).card_le).trans (by decide)
  · change _ = inflate (splitPair S R) _
    rw [inflate_smul, inflate_mul, ← inflate_adjoint, hd]
    rfl

private theorem clockPenalty_local (n : ℕ) (j : Fin (T - 1)) :
    IsLocal 5 (clockPenalty n j) := by
  classical
  let S : Finset (Fin T) := {leftSite j, rightSite j}
  let R : Finset (Fin n) := ∅
  let a : {i // i ∈ S} := ⟨leftSite j, by simp [S]⟩
  let b : {i // i ∈ S} := ⟨rightSite j, by simp [S]⟩
  let w : On S × On R → ℂ := fun x => if x.1 a = 0 ∧ x.1 b = 1 then 1 else 0
  refine ⟨S, R, Matrix.diagonal w, ?_, ?_⟩
  · have hc := Finset.card_insert_le (leftSite j) ({rightSite j} : Finset (Fin T))
    rw [Finset.card_singleton] at hc
    change S.card + 0 ≤ 5
    exact (Nat.add_zero S.card).le.trans (hc.trans (by decide))
  · unfold clockPenalty liftPair
    rw [inflate_diagonal]
    congr 1
    funext x
    by_cases h : Violation j x.1
    · have h' : ((splitPair S R x).1).1 a = 0 ∧ ((splitPair S R x).1).1 b = 1 := h
      simp [w, h, h']
    · have h' : ¬ (((splitPair S R x).1).1 a = 0 ∧ ((splitPair S R x).1).1 b = 1) := h
      simp [w, h, h']

theorem endpointBitPenalty_local (i : Fin T) (j : Fin n) (a b : Fin 2) :
    IsLocal 2 (endpointBitPenalty i j a b) := by
  classical
  let S : Finset (Fin T) := {i}
  let R : Finset (Fin n) := {j}
  let ia : {k // k ∈ S} := ⟨i, by simp [S]⟩
  let jb : {k // k ∈ R} := ⟨j, by simp [R]⟩
  let w : On S × On R → ℂ := fun x => if x.1 ia = a ∧ x.2 jb = b then 1 else 0
  refine ⟨S, R, Matrix.diagonal w, by simp [S, R], ?_⟩
  unfold endpointBitPenalty liftPair
  rw [inflate_diagonal]
  congr 1

private theorem inputPenalty_local (hT : 0 < T) (j : Fin n) :
    IsLocal 5 (inputPenalty hT j) := by
  obtain ⟨S, R, A, hA, h⟩ := endpointBitPenalty_local ⟨0, hT⟩ j 0 1
  exact ⟨S, R, A, hA.trans (by decide), h⟩

theorem endpointTerm_local (hT : 0 < T) (G : Circuit T n) (q : TermIndex T n) :
    IsLocal 5 (endpointTerm hT G q) := by
  rcases q with j | j | k
  · exact clockPenalty_local n j
  · exact inputPenalty_local hT j
  · exact propagation_local G k

end

end TruthMines.Core.OperatorTheory.ManyBody.Kitaev
