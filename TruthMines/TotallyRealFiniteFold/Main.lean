module

public import TruthMines.TotallyRealFiniteFold.Coordinates

/-!
# Finite-fold Diophantine representation over totally real integer rings

For any totally real number field and any integral basis, every computably
enumerable relation on its ring of integers has a single defining polynomial
whose entire solution set in the auxiliary variables is finite at each input.
-/

@[expose] public section

noncomputable section

namespace TruthMines.TotallyRealFiniteFold

open NumberField Module MvPolynomial

variable {K : Type*} [Field K] [NumberField K] [IsTotallyReal K] {n d : ℕ}

private theorem finite_representation (b : Basis (Fin d) ℤ (𝓞 K)) (S : Set (Fin n → 𝓞 K))
    (hS : REPred fun a => decode b a ∈ S) : FF fun x => x ∈ S := by
  let p := fun a : Fin (n * (d * 2)) → ℕ => decode b a ∈ S
  let s := fun (x : Fin n → 𝓞 K) (z : Fin (n * (d * 2)) → 𝓞 K) =>
    (∃ a, z = liftNat a ∧ p a) ∧
    (∀ i : Fin n, ∀ j : Fin d, z (slot i j 0) * z (slot i j 1) = 0) ∧
    ∀ i, assemble b z i = x i
  have inv (x : Fin n → 𝓞 K) (z : Fin (n * (d * 2)) → 𝓞 K) (h : s x z) :
      z = liftNat (encode b x) ∧ x ∈ S := by
    obtain ⟨⟨a, rfl, ha⟩, hr, he⟩ := h
    have he' : decode b a = x := (assemble_lift b a).symm.trans (funext he)
    subst x
    rw [encode_decode b ((reduced_lift (K := K) a).mp hr)]
    exact ⟨rfl, ha⟩
  have hh : FF fun x => ∃ z, s x z := by
    apply FF.project
    · refine FF.and ((FF.on_naturals K p hS).comp (f := fun z => z ∘ Sum.inr)
        (fun i => PolyFn.proj _)) (FF.and ?_ ?_)
      · apply FF.all
        intro i
        apply FF.all
        intro j
        exact FF.eq ((PolyFn.proj _).mul (PolyFn.proj _)) (PolyFn.const 0)
      · apply FF.all
        intro i
        apply FF.eq _ (PolyFn.proj _)
        unfold assemble
        apply PolyFn.sum
        intro j
        exact ((PolyFn.proj _).sub (PolyFn.proj _)).mul (PolyFn.const _)
    · intro x
      exact (Set.finite_singleton (liftNat (encode b x))).subset fun z hz => (inv x z hz).1
  apply hh.congr
  intro x
  constructor
  · exact fun ⟨z, hz⟩ => (inv x z hz).2
  · intro hx
    refine ⟨liftNat (encode b x), ⟨_, rfl, ?_⟩, (reduced_lift _).mpr (reduced_encode b x), ?_⟩
    · simpa only [p, decode_encode] using hx
    · rw [assemble_lift, decode_encode]
      exact fun _ => rfl

/-- Finite-fold representation for every computably enumerable relation
over a totally real integer ring. The hypothesis uses Mathlib's `REPred`
on the full inverse image in signed natural coordinates of the given
integral basis. No witness variable is excluded from the finiteness clause. -/
theorem finite_fold (b : Basis (Fin d) ℤ (𝓞 K)) (S : Set (Fin n → 𝓞 K))
    (hS : REPred fun a => decode b a ∈ S) :
    ∃ (m : ℕ) (P : MvPolynomial (Fin n ⊕ Fin m) (𝓞 K)), ∀ x : Fin n → 𝓞 K,
      (x ∈ S ↔ ∃ w : Fin m → 𝓞 K, eval (Sum.elim x w) P = 0) ∧
      {w : Fin m → 𝓞 K | eval (Sum.elim x w) P = 0}.Finite :=
  (finite_representation b S hS).polynomial

end TruthMines.TotallyRealFiniteFold
