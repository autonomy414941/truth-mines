module

public import TruthMines.Results.MahlerExponent.Allowance
public import TruthMines.Results.MahlerCount.Subexponential
public import Mathlib.FieldTheory.Perfect

/-!
# Counting all polynomials without repeated complex roots
-/

@[expose] public section

noncomputable section
namespace TruthMines.Results.MahlerExponent
open scoped Classical ComplexConjugate
open Finset PowerSeries Core.NumberTheory.MahlerMeasure.SeriesFilter TruthMines.Results.MahlerCount


open Real

variable {T : ℝ} {d D : ℕ}

def simple (d : ℕ) (T : ℝ) : Set (Polynomial ℤ) := {p ∈ upTo d T | (overC p).Separable}

theorem count_exact (hT : 1 ≤ T) (hd : d ≤ D) :
    let s := {p ∈ simple d T | p.natDegree = d}
    s.Finite ∧ (s.ncard:ℝ) ≤ exp (74*T^3*√(allowance T D)) := by
  apply count_budget hT (allowance_one hT D)
    ((Nat.cast_le.mpr hd).trans ((le_add_of_nonneg_right zero_le_one).trans (allowance_lower hT D)))
  rintro p ⟨⟨⟨hn,_,hm⟩,hs⟩,hp⟩
  obtain ⟨P,hz⟩ := root_data_with_roots hn hp hm
  have hh := Polynomial.nodup_roots hs
  rw [← hz, Multiset.nodup_map_iff_inj_on univ.nodup] at hh
  have hi : Function.Injective P.z := fun i j h =>
    hh i (mem_univ i) j (mem_univ j) h
  exact ⟨P,normalized_loss P hT (zero_le_one.trans (allowance_one hT D))
    (response_le P hz hi hT hd)⟩

private theorem count_range (hT : 1 ≤ T) (hd : d ≤ D) :
    (simple d T).Finite ∧
    ((simple d T).ncard:ℝ) ≤ (d+1:ℝ) * exp (74*T^3*√(allowance T D)) := by
  induction d with
  | zero =>
    have he : {p ∈ simple 0 T | p.natDegree = 0} = simple 0 T :=
      Set.ext fun p => ⟨fun h => h.1, fun h => ⟨h, Nat.eq_zero_of_le_zero h.1.2.1⟩⟩
    simpa only [he, Nat.cast_zero, zero_add, one_mul] using count_exact hT hd
  | succ d ih =>
    obtain ⟨hf,hc⟩ := ih (by omega)
    obtain ⟨hf',hc'⟩ := count_exact hT hd
    have hs : simple (d+1) T ⊆ simple d T ∪ {p ∈ simple (d+1) T | p.natDegree = d+1} := by
      intro p hp
      rcases lt_or_eq_of_le hp.1.2.1 with h | h
      · exact Or.inl ⟨⟨hp.1.1,Nat.le_of_lt_succ h,hp.1.2.2⟩,hp.2⟩
      exact Or.inr ⟨hp,h⟩
    have hu := hf.union hf'
    have hh := (Set.ncard_le_ncard hs hu).trans (Set.ncard_union_le _ _)
    refine ⟨hu.subset hs, (Nat.cast_le.mpr hh).trans ?_⟩
    rw [Nat.cast_add, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add hc hc'

theorem count_simple (hT : 1 ≤ T) (D : ℕ) :
    (simple D T).Finite ∧
    ((simple D T).ncard:ℝ) ≤ exp (76*T^3*√(allowance T D)) := by
  obtain ⟨hf,hc⟩ := count_range hT (le_refl D)
  have he : (D+1:ℝ) ≤ exp (2*T^3*√(allowance T D)) := by
    have h := le_mul_of_one_le_left (sqrt_nonneg (allowance T D)) (one_le_pow₀ hT (n := 3))
    have hh := add_one_le_exp (T^3*√(allowance T D))
    have hh' : √(allowance T D) ≤ exp (T^3*√(allowance T D)) := by linarith
    have hm := pow_le_pow_left₀ (sqrt_nonneg _) hh' 2
    rw [sq_sqrt (zero_le_one.trans (allowance_one hT D)), ← exp_nat_mul] at hm
    rw [mul_assoc, ← Nat.cast_ofNat (R := ℝ) (n := 2)]
    exact (allowance_lower hT D).trans hm
  refine ⟨hf,hc.trans ((mul_le_mul_of_nonneg_right he (exp_pos _).le).trans_eq ?_)⟩
  rw [← exp_add]
  congr 1; ring

end TruthMines.Results.MahlerExponent
