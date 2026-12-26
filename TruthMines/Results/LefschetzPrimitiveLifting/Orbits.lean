module

public import Mathlib.Data.Sym.Card
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Fixed words and pairs of words

The square of the number of fixed words counts fixed words in the
product alphabet. Their orbits are controlled by multisets.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.LefschetzPrimitiveLifting
noncomputable section

open Equiv Fintype MulAction
variable {ι : Type*} [Fintype ι] {m : ℕ}

/-- The action on words, written as precomposition. -/
local instance wordAction (m : ℕ) (α : Type*) : MulAction (Perm (Fin m)) (Fin m → α) where
  smul g x := x ∘ g.symm
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private def bag (f : Fin m → ι) : Sym ι m :=
  ⟨Finset.univ.val.map f, by simp⟩

omit [Fintype ι] in
private theorem bag_fiber [DecidableEq ι] (a : ι) (f : Fin m → ι) :
    (bag f).val.count a = card {i // f i = a} := by
  rw [Fintype.card_subtype]
  simp only [bag, Multiset.count_map, ← Finset.filter_val, eq_comm (a := a)]
  rfl

omit [Fintype ι] in
private theorem bag_eq_orbit (f g : Fin m → ι) (h : bag f = bag g) :
    orbitRel (Perm (Fin m)) (Fin m → ι) f g := by
  classical
  let e (a : ι) : {i // f i = a} ≃ {i // g i = a} :=
    Fintype.equivOfCardEq (by rw [← bag_fiber a f, ← bag_fiber a g, h])
  rw [orbitRel_apply, mem_orbit_iff]
  refine ⟨(Equiv.ofFiberEquiv e).symm, ?_⟩
  funext i
  exact Equiv.ofFiberEquiv_map e i

private theorem orbits_bound (m : ℕ) (α : Type*) [Fintype α]
    [Fintype (Quotient (orbitRel (Perm (Fin m)) (Fin m → α)))] :
    card (Quotient (orbitRel (Perm (Fin m)) (Fin m → α))) ≤
    (card α + m - 1).choose m := by
  classical
  rw [← Sym.card_sym_eq_choose]
  apply Fintype.card_le_of_injective (fun q => bag q.out)
  intro x y h
  have eq := Quotient.sound (bag_eq_orbit x.out y.out h)
  exact x.out_eq.symm.trans (eq.trans y.out_eq)

/-- Number of words fixed by a permutation of their places. -/
def wordCount (α : Type*) (σ : Perm (Fin m)) : ℕ :=
  Nat.card {f : Fin m → α // f ∘ σ = f}

theorem wordCount_one (ι : Type*) [Fintype ι] (m : ℕ) :
    wordCount ι (1 : Perm (Fin m)) = card ι ^ m := by
  classical
  simp [wordCount, Nat.card_eq_fintype_card]

omit [Fintype ι] in
theorem wordCount_inv (ι : Type*) (σ : Perm (Fin m)) :
    wordCount ι σ⁻¹ = wordCount ι σ := by
  have h (f : Fin m → ι) : f ∘ (σ⁻¹ : Perm (Fin m)) = f ↔ f ∘ σ = f := by
    constructor
    · intro hf
      funext i
      simpa using (congrFun hf (σ i)).symm
    · intro hf
      funext i
      simpa using (congrFun hf (σ⁻¹ i)).symm
  simp only [wordCount, h]

theorem wordCount_prod (ι : Type*) [Fintype ι] (σ : Perm (Fin m)) :
    wordCount (ι × ι) σ = wordCount ι σ ^ 2 := by
  let T (a : Type _) := {f : Fin m → a // f ∘ σ = f}
  let w : T (ι × ι) ≃ T ι × T ι :=
    { toFun := fun f =>
        (⟨Prod.fst ∘ f.val, by rw [Function.comp_assoc, f.2]⟩,
         ⟨Prod.snd ∘ f.val, by rw [Function.comp_assoc, f.2]⟩)
      invFun := fun r =>
        ⟨fun i => (r.1.val i, r.2.val i), by
          funext i; exact Prod.ext (congrFun r.1.property i) (congrFun r.2.property i)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change Nat.card (T (ι × ι)) = (Nat.card (T ι)) ^ 2
  rw [Nat.card_congr w, Nat.card_prod, pow_two]

/-- Burnside on ordered pairs of words. The orbit records only the
multiplicities of the pairs of letters. -/
theorem sum_wordCount_sq (ι : Type*) [Fintype ι] (m : ℕ) :
    (∑ σ : Perm (Fin m), wordCount ι σ ^ 2) ≤
      (card ι ^ 2 + m - 1).choose m * card (Perm (Fin m)) := by
  classical
  let X := Fin m → ι × ι
  let G := Perm (Fin m)
  let : Fintype (Quotient (orbitRel G X)) := Fintype.ofFinite _
  have hs := sum_card_fixedBy_eq_card_orbits_mul_card_group G X
  have hc (σ : G) : wordCount ι σ ^ 2 = card (fixedBy X σ) := by
    rw [← wordCount_prod, ← wordCount_inv (ι × ι) σ, wordCount, Nat.card_eq_fintype_card]
    exact Fintype.card_congr (Equiv.refl _)
  rw [Finset.sum_congr rfl (fun σ _ => hc σ), hs]
  apply Nat.mul_le_mul_right
  simpa only [Fintype.card_prod, pow_two] using orbits_bound m (ι × ι)

end
end TruthMines.Results.LefschetzPrimitiveLifting
