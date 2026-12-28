module
public import TruthMines.Results.LinearQuantumGV.FiniteCounting
public import TruthMines.Results.LinearQuantumGV.GateAlgebra
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section
namespace TruthMines.Results.LinearQuantumGV

open Finset

/-- A surjective additive map between finite groups has equal-size fibers. -/
theorem fraction_addHom_fiber {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Fintype A] [Fintype B] (f : A →+ B) (hf : Function.Surjective f) (b : B) :
    fraction (fun a : A => f a = b) = 1 / Fintype.card B := by
  classical
  let c := (univ.filter fun a : A => f a = b).card
  have hcard : ∀ b' : B, (univ.filter fun a : A => f a = b').card = c := by
    intro b'
    obtain ⟨t,ht⟩ := hf (b-b')
    unfold c
    apply Finset.card_bij (fun a _ => a+t)
    · intro a ha
      have ha' : f a = b' := (Finset.mem_filter.mp ha).2
      simp [map_add,ha',ht,sub_eq_add_neg,add_comm,add_left_comm,add_assoc]
    · intro a ha a' ha' h
      exact add_right_cancel h
    · intro a ha
      refine ⟨a-t,?_,sub_add_cancel a t⟩
      have ha' : f a = b := (Finset.mem_filter.mp ha).2
      simp [map_sub,ha',ht,sub_eq_add_neg,add_comm,add_left_comm,add_assoc]
  have hpartition : Fintype.card A = Fintype.card B * c := by
    calc
      Fintype.card A = ∑ b' : B, (univ.filter fun a : A => f a = b').card := by
        simpa using (Finset.card_eq_sum_card_fiberwise
          (f := fun a : A => f a) (s := Finset.univ) (t := Finset.univ)
          (by simp))
      _ = _ := by simp [hcard]
  have hB : (Fintype.card B : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hc : (c : ℝ) ≠ 0 := by
    intro hz
    have hz' : c=0 := by exact_mod_cast hz
    rw [hz',mul_zero] at hpartition
    exact Fintype.card_ne_zero hpartition
  rw [fraction_eq_filter]
  change (c : ℝ) / Fintype.card A = _
  rw [hpartition,Nat.cast_mul]
  field_simp [hB,hc]

/-- A uniformly drawn independent second parameter, with a fixed
conditional event fraction on a first-parameter predicate and no event
outside that predicate. -/
theorem fraction_conditional {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (P : A → Prop) [DecidablePred P] (Q : A × B → Prop) (c : ℝ)
    (h : ∀ a, fraction (fun b : B => Q (a,b)) = if P a then c else 0) :
    fraction Q = fraction P * c := by
  classical
  rw [fraction_prod_fiber]
  simp_rw [h]
  rw [fraction_eq_filter]
  have hsum : (∑ a : A, if P a then c else 0) =
      ((univ.filter P).card : ℝ) * c := by simp [← Finset.sum_filter]
  rw [hsum]
  ring

theorem fraction_false {A : Type*} [Fintype A] {P : A → Prop} (h : ∀ a, ¬P a) :
    fraction P = 0 := by
  classical
  simp [fraction,h]

theorem fraction_good_bad {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (bad : A → Prop) (Q : A × B → Prop) (c : ℝ)
    (hc : 0 ≤ c)
    (h : ∀ a, ¬bad a → fraction (fun b : B => Q (a,b)) ≤ c) :
    fraction Q ≤ fraction bad + c := by
  classical
  rw [fraction_prod_fiber]
  have hsum : (∑ a : A, fraction (fun b : B => Q (a,b))) ≤
      ∑ a : A, ((if bad a then (1 : ℝ) else 0) + c) := by
    apply Finset.sum_le_sum
    intro a _
    by_cases ha : bad a
    · simpa [ha] using (fraction_le_one (fun b : B => Q (a,b))).trans (by linarith : (1:ℝ) ≤ 1+c)
    · simpa [ha] using h a ha
  calc _ ≤ (∑ a : A, ((if bad a then (1 : ℝ) else 0) + c)) / Fintype.card A := by
        gcongr
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,
        nsmul_eq_mul,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,mul_one]
      rw [fraction_eq_filter]
      have hcA : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      field_simp [hcA]

/-- A binary linear range is all of the target if every nonzero dot
functional is nonzero on at least one image. -/
theorem surjective_of_separates {M : Type*} [AddCommMonoid M] [Module Bit M] {n : ℕ}
    (f : M →ₗ[Bit] Word n)
    (h : ∀ y : Word n, y≠0 → ∃ x : M, dotProduct y (f x) ≠ 0) :
    Function.Surjective f := by
  classical
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_contra hn
  have htop : LinearMap.range f < ⊤ := lt_top_iff_ne_top.mpr
    (fun hh => hn (LinearMap.range_eq_top.mp hh))
  obtain ⟨φ,hφ,hmap⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top htop inferInstance
  let y := (dotProductEquiv Bit (Fin n)).symm φ
  have hy : y ≠ 0 := by
    intro hz
    apply hφ
    calc φ = dotProductEquiv Bit (Fin n) y := (LinearEquiv.apply_symm_apply _ _).symm
         _ = 0 := by rw [hz,map_zero]
  obtain ⟨x,hx⟩ := h y hy
  have hh : φ (f x) ∈ (LinearMap.range f).map φ :=
    Submodule.mem_map.mpr ⟨f x,LinearMap.mem_range_self f x,rfl⟩
  rw [hmap,Submodule.mem_bot] at hh
  apply hx
  have he : dotProductEquiv Bit (Fin n) y = φ := LinearEquiv.apply_symm_apply _ _
  exact (congrArg (fun g : Module.Dual Bit (Word n) => g (f x)) he).trans hh

end TruthMines.Results.LinearQuantumGV
