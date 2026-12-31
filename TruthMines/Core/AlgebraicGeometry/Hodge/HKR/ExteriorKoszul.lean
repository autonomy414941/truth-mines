module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.StdBasis

/-!
# Homogeneous operations in the polynomial diagonal Koszul complex

These are restrictions of the existing Clifford contraction at quadratic form
zero and the existing exterior multiplication. They do not constitute a new
exterior algebra or change the grading of Mathlib's exterior powers.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.PolynomialHKR.Koszul

universe u v

variable {A : Type u} [CommRing A] {V : Type v} [AddCommGroup V] [Module A V]

/-- Contraction by a covector in the canonical ambient exterior algebra. -/
abbrev ambientContract (f : V →ₗ[A] A) :
    ExteriorAlgebra A V →ₗ[A] ExteriorAlgebra A V :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A V)) f

@[simp] theorem ambientContract_one (f : V →ₗ[A] A) :
    ambientContract f (1 : ExteriorAlgebra A V) = 0 :=
  CliffordAlgebra.contractLeft_one (0 : QuadraticForm A V) f

theorem ambientContract_mul (f : V →ₗ[A] A) (v : V) (x : ExteriorAlgebra A V) :
    ambientContract f (ExteriorAlgebra.ι A v * x) =
      f v • x - ExteriorAlgebra.ι A v * ambientContract f x :=
  CliffordAlgebra.contractLeft_ι_mul f v x

theorem ambientWedge_mem (v : V) {n : ℕ} {x : ExteriorAlgebra A V}
    (hx : x ∈ (⋀[A]^n V)) : ExteriorAlgebra.ι A v * x ∈ (⋀[A]^(n + 1) V) := by
  change _ ∈ (LinearMap.range (ExteriorAlgebra.ι A : V →ₗ[A] ExteriorAlgebra A V)) ^ (n + 1)
  rw [pow_succ']
  exact Submodule.mul_mem_mul ⟨v, rfl⟩ hx

private theorem ambientContract_generator_mem (f : V →ₗ[A] A) (n : ℕ)
    (v : Fin (n + 1) → V) :
    ambientContract f (ExteriorAlgebra.ιMulti A (n + 1) v) ∈ (⋀[A]^n V) := by
  induction n with
  | zero =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, ambientContract_mul]
    simp only [ExteriorAlgebra.ιMulti_zero_apply, ambientContract_one, mul_zero, sub_zero]
    have hOne : (1 : ExteriorAlgebra A V) ∈ (⋀[A]^0 V) := by
      have h := (exteriorPower.ιMulti A 0 (Fin.elim0 : Fin 0 → V)).2
      simpa only [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_zero_apply] using h
    exact Submodule.smul_mem _ _ hOne
  | succ n ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, ambientContract_mul]
    exact Submodule.sub_mem _
      (Submodule.smul_mem _ _ (ExteriorAlgebra.ιMulti_range A (n + 1) (Set.mem_range_self _)))
      (ambientWedge_mem (v 0) (ih (Matrix.vecTail v)))

theorem ambientContract_mem (f : V →ₗ[A] A) (n : ℕ)
    {x : ExteriorAlgebra A V} (hx : x ∈ (⋀[A]^(n + 1) V)) :
    ambientContract f x ∈ (⋀[A]^n V) := by
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree A (n + 1)] at hx
  refine Submodule.span_induction (p := fun x _ => ambientContract f x ∈ (⋀[A]^n V))
    ?_ (by simp) ?_ ?_ hx
  · rintro _ ⟨v, rfl⟩
    exact ambientContract_generator_mem f n v
  · intro x y _ _ hx hy
    simpa using Submodule.add_mem (⋀[A]^n V) hx hy
  · intro a x _ hx
    simpa using Submodule.smul_mem (⋀[A]^n V) a hx

theorem ambientContract_zeroDegree (f : V →ₗ[A] A) (x : ⋀[A]^0 V) :
    ambientContract f (x : ExteriorAlgebra A V) = 0 := by
  have hx : (x : ExteriorAlgebra A V) ∈
      Submodule.span A (Set.range (ExteriorAlgebra.ιMulti A 0)) :=
    (ExteriorAlgebra.ιMulti_span_fixedDegree A 0).ge x.2
  refine Submodule.span_induction (p := fun x _ => ambientContract f x = 0)
    ?_ (by simp) ?_ ?_ hx
  · rintro _ ⟨v, rfl⟩
    simp
  · intro x y _ _ hx hy
    simp [hx, hy]
  · intro a x _ hx
    simp [hx]

/-- The Koszul interior operator in consecutive exterior degrees. -/
def contract (f : V →ₗ[A] A) (n : ℕ) : (⋀[A]^(n + 1) V) →ₗ[A] (⋀[A]^n V) :=
  ((ambientContract f).domRestrict (⋀[A]^(n + 1) V)).codRestrict (⋀[A]^n V)
    (fun x => ambientContract_mem f n x.2)

/-- Wedge a vector on the left in the given exterior degree. -/
def wedge (v : V) (n : ℕ) : (⋀[A]^n V) →ₗ[A] (⋀[A]^(n + 1) V) :=
  ((LinearMap.mulLeft A (ExteriorAlgebra.ι A v)).domRestrict (⋀[A]^n V)).codRestrict
    (⋀[A]^(n + 1) V) (fun x => ambientWedge_mem v x.2)

@[simp] theorem contract_coe (f : V →ₗ[A] A) (n : ℕ) (x : ⋀[A]^(n + 1) V) :
    (contract f n x : ExteriorAlgebra A V) = ambientContract f x := rfl

@[simp] theorem wedge_coe (v : V) (n : ℕ) (x : ⋀[A]^n V) :
    (wedge v n x : ExteriorAlgebra A V) = ExteriorAlgebra.ι A v * x := rfl

theorem contract_contract (f : V →ₗ[A] A) (n : ℕ) (x : ⋀[A]^(n + 2) V) :
    contract f n (contract f (n + 1) x) = 0 := by
  apply Subtype.ext
  exact CliffordAlgebra.contractLeft_contractLeft f _

theorem contract_contract_swap (f g : V →ₗ[A] A) (n : ℕ) (x : ⋀[A]^(n + 2) V) :
    contract f n (contract g (n + 1) x) = -contract g n (contract f (n + 1) x) := by
  apply Subtype.ext
  exact CliffordAlgebra.contractLeft_comm f g _

theorem contract_wedge_zero (f : V →ₗ[A] A) (v : V) (x : ⋀[A]^0 V) :
    contract f 0 (wedge v 0 x) = f v • x := by
  apply Subtype.ext
  simp [ambientContract_mul, ambientContract_zeroDegree]

theorem contract_wedge_succ (f : V →ₗ[A] A) (v : V) (n : ℕ) (x : ⋀[A]^(n + 1) V) :
    contract f (n + 1) (wedge v (n + 1) x) =
      f v • x - wedge v n (contract f n x) := by
  apply Subtype.ext
  exact ambientContract_mul f v x


section Erase

variable {I : Type v} [DecidableEq I]

/-- Projection that omits specified coordinates from the free module. -/
def eraseSlots (s : Finset I) : (I → A) →ₗ[A] (I → A) where
  toFun x j := if j ∈ s then 0 else x j
  map_add' x y := by
    funext j
    by_cases hj : j ∈ s <;> simp [hj]
  map_smul' a x := by
    funext j
    by_cases hj : j ∈ s <;> simp [hj]

@[simp] theorem eraseSlots_apply (s : Finset I) (x : I → A) (j : I) :
    eraseSlots s x j = if j ∈ s then 0 else x j := rfl

@[simp] theorem eraseSlots_empty :
    eraseSlots (A := A) (∅ : Finset I) = LinearMap.id := by
  ext x j
  simp

theorem eraseSlots_insert (s : Finset I) (i : I) :
    eraseSlots (A := A) (insert i s) =
      eraseSlots {i} ∘ₗ eraseSlots s := by
  ext x j
  by_cases hi : j = i <;> by_cases hs : j ∈ s <;> simp [hi, hs]

private theorem eraseSlots_singleton [Finite I] (i : I) (x : I → A) :
    eraseSlots {i} x = x - (x i) • Pi.basisFun A I i := by
  funext j
  by_cases hj : j = i
  · subst j
    simp
  · simp [hj]

/-- The induced omission in a genuine exterior power. -/
def eraseWedge (s : Finset I) (n : ℕ) :
    (⋀[A]^n (I → A)) →ₗ[A] (⋀[A]^n (I → A)) :=
  exteriorPower.map n (eraseSlots s)

@[simp] theorem eraseWedge_empty (n : ℕ) :
    eraseWedge (A := A) (∅ : Finset I) n = LinearMap.id := by
  simp [eraseWedge]

theorem eraseWedge_insert (s : Finset I) (i : I) (n : ℕ) :
    eraseWedge (A := A) (insert i s) n =
      eraseWedge {i} n ∘ₗ eraseWedge s n := by
  simp only [eraseWedge, eraseSlots_insert, exteriorPower.map_comp]

theorem eraseWedge_univ_succ [Fintype I] (n : ℕ) :
    eraseWedge (A := A) (Finset.univ : Finset I) (n + 1) = 0 := by
  apply exteriorPower.linearMap_ext
  ext v
  simp only [eraseWedge, LinearMap.compAlternatingMap_apply, exteriorPower.map_apply_ιMulti,
    LinearMap.zero_apply]
  have h : eraseSlots (A := A) (Finset.univ : Finset I) ∘ v = (fun _ => (0 : I → A)) := by
    funext k j
    simp
  rw [h]
  exact congrArg Subtype.val ((exteriorPower.ιMulti A (n + 1)).map_coord_zero
    (m := fun _ : Fin (n + 1) => (0 : I → A)) 0 rfl)

/-- The omitted coordinate projection is identity minus exterior insertion
followed, on its input, by contraction with the dual coordinate. -/
private theorem ambientErase_singleton [Finite I] (i : I) (x : ExteriorAlgebra A (I → A)) :
    ExteriorAlgebra.map (eraseSlots {i}) x =
      x - ExteriorAlgebra.ι A (Pi.basisFun A I i) * ambientContract (LinearMap.proj i) x := by
  let e : I → A := Pi.basisFun A I i
  let W := ExteriorAlgebra.ι A e
  induction x using CliffordAlgebra.left_induction with
  | algebraMap a =>
    simp [ambientContract]
  | add x y hx hy =>
    rw [map_add, hx, hy, map_add, mul_add]
    abel
  | ι_mul x v hx =>
    change ExteriorAlgebra.map (eraseSlots {i}) (ExteriorAlgebra.ι A v * x) =
      ExteriorAlgebra.ι A v * x - W * ambientContract (LinearMap.proj i)
        (ExteriorAlgebra.ι A v * x)
    have hw (y : ExteriorAlgebra A (I → A)) : W * (W * y) = 0 := by
      rw [← mul_assoc]
      simp [W]
    have hc (y : ExteriorAlgebra A (I → A)) :
        ExteriorAlgebra.ι A v * (W * y) = -(W * (ExteriorAlgebra.ι A v * y)) := by
      have h : ExteriorAlgebra.ι A v * W = -(W * ExteriorAlgebra.ι A v) :=
        eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := A) v e)
      rw [← mul_assoc, h, neg_mul, mul_assoc]
    rw [map_mul, ExteriorAlgebra.map_apply_ι, eraseSlots_singleton, hx, ambientContract_mul]
    change (ExteriorAlgebra.ι A (v - (v i) • e)) *
        (x - W * ambientContract (LinearMap.proj i) x) =
      ExteriorAlgebra.ι A v * x -
        W * ((v i) • x - ExteriorAlgebra.ι A v * ambientContract (LinearMap.proj i) x)
    rw [map_sub, map_smul]
    change (ExteriorAlgebra.ι A v - (v i) • W) * (x - W * ambientContract (LinearMap.proj i) x) = _
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, hc, hw, smul_zero, sub_zero]
    abel_nf

@[simp] theorem eraseWedge_zero (s : Finset I) (x : ⋀[A]^0 (I → A)) :
    eraseWedge s 0 x = x := by
  apply (exteriorPower.zeroEquiv A (I → A)).injective
  exact LinearMap.congr_fun (exteriorPower.zeroEquiv_naturality (eraseSlots s)) x

theorem eraseWedge_singleton_succ [Finite I] (i : I) (n : ℕ)
    (x : ⋀[A]^(n + 1) (I → A)) :
    eraseWedge {i} (n + 1) x = x - wedge (Pi.basisFun A I i) n (contract (LinearMap.proj i) n x) := by
  apply Subtype.ext
  rw [eraseWedge, exteriorPower.coe_map, ambientErase_singleton]
  rfl

end Erase
end TruthMines.Core.AlgebraicGeometry.Hodge.PolynomialHKR.Koszul
