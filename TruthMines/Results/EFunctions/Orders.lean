module

public import TruthMines.Results.EFunctions.Statement
public import TruthMines.Results.EFunctions.InvariantLines
public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib.Data.Fintype.Order
public import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Uniform order comparison on invariant lines -/

@[expose] public section
noncomputable section

namespace TruthMines.EFunctions

open PowerSeries Module

def ord (f : Series) : ℕ := f.order.toNat

lemma ord_mul {f h : Series} (hf : f ≠ 0) (hh : h ≠ 0) :
    ord (f * h) = ord f + ord h := by
  rw [ord, order_mul, ENat.toNat_add (mt order_eq_top.mp hf) (mt order_eq_top.mp hh)]
  rfl

lemma le_ord {f : Series} {n : ℕ} (hf : f ≠ 0) :
    n ≤ ord f ↔ (X : Series) ^ n ∣ f := by
  rw [ord, ← ENat.natCast_le_natCast, coe_toNat_order hf, nat_le_order_iff, X_pow_dvd_iff]

lemma ord_poly {p : Poly} (hp : p ≠ 0) : ord p = p.rootMultiplicity 0 := by
  have h : ∀ n : ℕ, n ≤ ord p ↔ n ≤ p.rootMultiplicity 0 := by
    intro n
    rw [le_ord (mt Polynomial.coe_eq_zero_iff.mp hp), Polynomial.le_rootMultiplicity_iff hp,
      map_zero, sub_zero, X_pow_dvd_iff, Polynomial.X_pow_dvd_iff]
    simp only [Polynomial.coeff_coe]
  exact le_antisymm ((h _).mp le_rfl) ((h _).mpr le_rfl)

/-- Finitely many coefficient tests suffice on a finite rational space. -/
lemma order_bound {V : Type} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    (F : V →ₗ[ℚ] Series) :
    ∃ B : ℕ, ∀ v, F v ≠ 0 → ord (F v) ≤ B := by
  let f (n : ℕ) := (coeff n).comp F
  obtain ⟨I, a, -, he, hi⟩ := exists_linearIndependent' ℚ f
  have : Finite I := hi.finite
  obtain ⟨B,hB⟩ := Finite.exists_le a
  refine ⟨B, fun v hv => ?_⟩
  by_contra! h
  apply hv
  ext n
  let W := LinearMap.ker (Dual.eval ℚ V v)
  have hs : Submodule.span ℚ (Set.range f) ≤ W := by
    rw [← he]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact coeff_of_lt_order_toNat _ (lt_of_le_of_lt (hB i) h)
  rw [map_zero]
  exact hs (Submodule.subset_span (Set.mem_range_self n))

variable {V : Type} [AddCommGroup V] [Module ℚ V] [Module Poly V] [IsScalarTower ℚ Poly V]
    [Module.Finite Poly V] [IsTorsionFree Poly V] {g : Poly}

private lemma ord_scale {x y : Series} {p q : Poly} (hp : p ≠ 0) (hq : q ≠ 0)
    (hx : x ≠ 0) (he : p • x = q • y) :
    y ≠ 0 ∧ ord p + ord x = ord q + ord y := by
  have hp' : (p : Series) ≠ 0 := mt Polynomial.coe_eq_zero_iff.mp hp
  have hq' : (q : Series) ≠ 0 := mt Polynomial.coe_eq_zero_iff.mp hq
  change (p : Series) * x = (q : Series) * y at he
  have hy : y ≠ 0 := fun h => mul_ne_zero hp' hx (by rw [he, h, mul_zero])
  exact ⟨hy, by rw [← ord_mul hp' hx, he, ord_mul hq' hy]⟩

theorem Connection.order_le (D : Connection g V) (hg : g ≠ 0) (F : V →ₗ[Poly] Series) :
    ∃ B : ℕ, ∀ x, D.Invariant x → F x ≠ 0 → ∀ L : V →ₗ[Poly] Series,
      L x ≠ 0 → ord (F x) ≤ ord (L x) + B := by
  obtain ⟨U,hU,h⟩ := D.finite_model hg
  obtain ⟨B,hB⟩ := order_bound ((F.restrictScalars ℚ).comp U.subtype)
  refine ⟨B, fun x hi hx L hl => ?_⟩
  obtain ⟨y,hy,p,q,hp,hq,he⟩ := h x (by rintro rfl; simp at hx) hi
  obtain ⟨hne,hf⟩ := ord_scale hp hq hx (by rw [← map_smul, he, map_smul] : p • F x = q • F y)
  have hz := (ord_scale hp hq hl (by rw [← map_smul, he, map_smul] : p • L x = q • L y)).2
  have hh : ord (F y) ≤ B := hB ⟨y,hy⟩ hne
  omega

end TruthMines.EFunctions
