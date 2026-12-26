module

public import TruthMines.Results.MahlerExponent.Upper
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# Cyclotomic products give the matching power of the degree
-/

@[expose] public section

noncomputable section
namespace TruthMines.Results.MahlerExponent
open scoped Classical ComplexConjugate
open Finset PowerSeries Core.NumberTheory.MahlerMeasure.SeriesFilter TruthMines.Results.MahlerCount


variable {m : ℕ}

private theorem measure_prod {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ)
    (h : ∀ i ∈ s, (f i).mahlerMeasure = 1) :
    (∏ i ∈ s, f i).mahlerMeasure = 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, Polynomial.mahlerMeasure_mul, h a (mem_insert_self ..), one_mul]
    exact ih fun i hi => h i (mem_insert_of_mem hi)

private theorem measure_cyclo {n : ℕ} (hn : 0 < n) :
    (Polynomial.cyclotomic n ℂ).mahlerMeasure = 1 := by
  rw [Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots (Complex.isPrimitiveRoot_exp n hn.ne')]
  refine measure_prod _ _ (fun z hz => ?_)
  rw [Polynomial.mahlerMeasure_X_sub_C,
    ((mem_primitiveRoots hn).mp hz).norm'_eq_one hn.ne', max_self]

def examplePoly (s : Finset (Fin m)) : Polynomial ℤ :=
  ∏ i ∈ s, Polynomial.cyclotomic (i.val+1) ℤ

theorem example_map (s : Finset (Fin m)) :
    overC (examplePoly s) = ∏ i ∈ s, Polynomial.cyclotomic (i.val+1) ℂ := by
  simp only [examplePoly, overC, Polynomial.map_prod, Polynomial.map_cyclotomic_int]

theorem example_degree (s : Finset (Fin m)) : (examplePoly s).natDegree ≤ m^2 := by
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ s, m := by
      refine sum_le_sum fun i _ => ?_
      rw [Polynomial.natDegree_cyclotomic]
      exact (Nat.totient_le _).trans i.isLt
    _ ≤ m^2 := by
      rw [sum_const, smul_eq_mul, sq]
      exact Nat.mul_le_mul_right _ ((card_le_univ s).trans_eq (Fintype.card_fin m))

private theorem eval_iff {z : ℂ} {n : ℕ} (hn : 0 < n) :
    Polynomial.eval z (Polynomial.cyclotomic n ℂ) = 0 ↔ IsPrimitiveRoot z n := by
  rw [Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots (Complex.isPrimitiveRoot_exp n hn.ne'),
    Polynomial.eval_prod, prod_eq_zero_iff]
  simp [sub_eq_zero, mem_primitiveRoots hn]

theorem example_mem (s : Finset (Fin m)) (i : Fin m) {z : ℂ}
    (hz : IsPrimitiveRoot z (i.val+1)) :
    Polynomial.eval z (overC (examplePoly s)) = 0 ↔ i ∈ s := by
  rw [example_map, Polynomial.eval_prod, prod_eq_zero_iff]
  refine ⟨?_,fun h => ⟨i,h,(eval_iff (Nat.succ_pos i.val)).mpr hz⟩⟩
  rintro ⟨j,hj,h⟩
  have he : i = j := Fin.ext (Nat.succ.inj (hz.unique ((eval_iff (Nat.succ_pos j.val)).mp h)))
  rwa [he]

theorem example_ne (s : Finset (Fin m)) : examplePoly s ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => Polynomial.cyclotomic_ne_zero _ _

theorem example_measure (s : Finset (Fin m)) : (overC (examplePoly s)).mahlerMeasure = 1 := by
  rw [example_map]
  exact measure_prod _ _ fun i _ => measure_cyclo (Nat.succ_pos i.val)

def padded (D : ℕ) (s : Finset (Fin m)) :=
  examplePoly s * Polynomial.X^(D-(examplePoly s).natDegree)

theorem padded_eval (D : ℕ) (s : Finset (Fin m)) (i : Fin m) {z : ℂ}
    (hz : IsPrimitiveRoot z (i.val+1)) :
    Polynomial.eval z (overC (padded D s)) = 0 ↔ i ∈ s := by
  have hn := hz.ne_zero (by omega)
  rw [padded,overC,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_X,mul_eq_zero,or_iff_left (pow_ne_zero _ hn)]
  exact example_mem s i hz

theorem padded_injective (D : ℕ) : Function.Injective (padded (m := m) D) := by
  intro s t h
  ext i
  have hz := Complex.isPrimitiveRoot_exp (i.val+1) (by omega)
  rw [← padded_eval D s i hz,h,padded_eval D t i hz]

theorem padded_ne (D : ℕ) (s : Finset (Fin m)) : padded D s ≠ 0 :=
  mul_ne_zero (example_ne s) (pow_ne_zero _ Polynomial.X_ne_zero)

theorem padded_degree (D : ℕ) (s : Finset (Fin D.sqrt)) : (padded D s).natDegree = D := by
  rw [padded, Polynomial.natDegree_mul (example_ne s) (pow_ne_zero _ Polynomial.X_ne_zero),
    Polynomial.natDegree_X_pow,Nat.add_sub_of_le ((example_degree s).trans (Nat.sqrt_le' D))]

theorem padded_measure (D : ℕ) (s : Finset (Fin m)) : (overC (padded D s)).mahlerMeasure = 1 := by
  have hX (k : ℕ) : ((Polynomial.X : Polynomial ℂ)^k).mahlerMeasure = 1 := by
    have h1 : (Polynomial.X : Polynomial ℂ).mahlerMeasure = 1 := by
      simpa using Polynomial.mahlerMeasure_X_sub_C 0
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Polynomial.mahlerMeasure_mul, h1, ih, one_mul]
  rw [padded,overC,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,
    Polynomial.mahlerMeasure_mul,hX,mul_one]
  exact example_measure s

end TruthMines.Results.MahlerExponent
