module

public import TruthMines.Results.ZetaMultiplicity.Slices
public import TruthMines.Results.ZetaMultiplicity.PrincipalBound

/-!
# Principal series on a direct power

Linear Borel characters on the factors give product characters. A
nontrivial character in every coordinate costs at least the product
of the principal-series degrees, allowing for inversion in each factor.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence
open Finset
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Wreath

open Heilbronn Split

variable {F X : Type} [Field F] [Group X] {n : ℕ}

def join (X : Type) [Group X] (n : ℕ) :
    X × (Fin n → X) ≃* (Fin (n+1) → X) where
  toEquiv := Fin.consEquiv (fun _ => X)
  map_mul' x y := by
    funext j
    cases j using Fin.cases <;> simp [Fin.consEquiv_apply]

def incl (F : Type) [Field F] (n : ℕ) : (Fin n → borel F) →* (Fin n → SL(2,F)) where
  toFun g i := (g i).val
  map_one' := rfl
  map_mul' _ _ := rfl

theorem incl_injective : Function.Injective (incl F n) :=
  fun _ _ h => funext (fun j => Subtype.ext (congrFun h j))

def tensor (F : Type) [Field F] (n : ℕ) : (Fin n → Dual Fˣ) →* Dual (Fin n → borel F) where
  toFun x := {
    toFun g := ∏ j, (lift F (x j)) (g j)
    map_one' := by simp
    map_mul' g h := by simp [prod_mul_distrib] }
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [prod_mul_distrib]

theorem tensor_join (a : Dual Fˣ) (x : Fin n → Dual Fˣ) :
    ∀ g, ((lift F a).coprod (tensor F n x)) g =
      tensor F (n+1) (join _ n (a,x)) (join _ n g) := by
  rintro ⟨u,v⟩
  simp [join, tensor, Fin.prod_univ_succ, Fin.consEquiv_apply, MonoidHom.coprod_apply]

variable [Fintype F]

theorem weight_join (v : (Fin (n+1) → SL(2,F)) → qbar) (hv : Positive v)
    (a : Dual Fˣ) (x : Fin n → Dual Fˣ) :
    Heilbronn.weight (v ∘ incl F (n+1)) (tensor F (n+1) (join _ n (a,x))) =
    Heilbronn.weight (slice (v ∘ join _ n) (borel F).subtype (lift F a) ∘ incl F n)
      (tensor F n x) := by
  have hp : Positive (v ∘ (join SL(2,F) n).toMonoidHom) := hv.comp (join SL(2,F) n).toMonoidHom (join SL(2,F) n).injective
  change _ = Heilbronn.weight
    (slice (v ∘ (join SL(2,F) n).toMonoidHom) (borel F).subtype (lift F a) ∘ incl F n) _
  rw [weight_slice hp (borel F).subtype_injective _ incl_injective]
  symm
  refine weight_reindex (join (borel F) n).toEquiv _ _ _ _ ?_ (tensor_join _ _)
  rintro ⟨u,w⟩
  apply congrArg v
  funext j
  cases j using Fin.cases <;> simp [join, incl, Fin.consEquiv_apply]

variable [Fintype X]

def support (X : Type) [Group X] [Fintype X] (n : ℕ) : Finset (Fin n → X) :=
  univ.filter (fun x => ∀ i, x i ≠ 1)

theorem support_sum (f : (Fin (n+1) → X) → ℤ) :
    ∑ y ∈ support X (n+1), f y =
      ∑ a ∈ univ.erase 1, ∑ x ∈ support X n, f (join X n (a,x)) := by
  rw [support, sum_filter, ← (join X n).toEquiv.sum_comp, Fintype.sum_prod_type,
    ← filter_ne' _ 1, sum_filter]
  apply sum_congr rfl
  intro a _
  by_cases ha : a = 1 <;> simp [join, Fin.forall_fin_succ, Fin.consEquiv_apply,
    ha, support, sum_filter]

theorem tensor_bound [CharP F 2] (v : (Fin n → SL(2,F)) → qbar)
    (h : ∀ ⦃x y⦄, IsConj x y → v x = v y) (hv : Positive v)
    {m : ℤ} (hm : v 1 = (m : qbar)) :
    ((Fintype.card F : ℤ)+1)^n * ∑ x ∈ support (Dual Fˣ) n,
      Heilbronn.weight (v ∘ incl F n) (tensor F n x) ≤ 2^n*m := by
  induction n generalizing m with
  | zero =>
    have he : support (Dual Fˣ) 0 = {1} := by
      ext x
      rw [support, mem_filter, mem_singleton]
      exact iff_of_true ⟨mem_univ _, fun i => Fin.elim0 i⟩ (Subsingleton.elim _ _)
    rw [he, sum_singleton, pow_zero, pow_zero, one_mul, one_mul]
    apply le_of_eq
    apply Int.cast_injective (α := qbar)
    rw [weight_cast hv incl_injective]
    simpa [coeff, Subsingleton.elim (default : Fin 0 → borel F) 1] using hm
  | succ n ih =>
    let e := (join SL(2,F) n).toMonoidHom
    let j := MonoidHom.inl SL(2,F) (Fin n → SL(2,F))
    have hj : Function.Injective j := fun _ _ he => congrArg Prod.fst he
    have hp : Positive (v ∘ e) := hv.comp e (join SL(2,F) n).injective
    have hi : ∀ ⦃x y⦄, IsConj x y → (v ∘ e) x = (v ∘ e) y := by
      intro x y he
      apply h
      exact e.map_isConj he
    have ha := principal_bound ((v ∘ e) ∘ j) (fun _ _ hc => hi (j.map_isConj hc)) (hp.comp _ hj)
      (m := m) (by simp [hm])
    rw [support_sum, pow_succ', mul_assoc, mul_sum]
    refine le_trans (b := ((Fintype.card F : ℤ) + 1) * ∑ a ∈ univ.erase 1,
      2^n * Heilbronn.weight (((v ∘ e) ∘ j) ∘ (borel F).subtype) (lift F a))
      (mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by positivity)) ?_
    · intro a _
      simp_rw [weight_join v hv]
      exact ih _ (slice_invariant hi _ _) (hp.slice (borel F).subtype_injective _)
        (slice_one hp (borel F).subtype_injective (lift F a))
    · rw [← mul_sum, mul_left_comm, pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left ha (by positivity)

end TruthMines.ZetaMultiplicity.Wreath
