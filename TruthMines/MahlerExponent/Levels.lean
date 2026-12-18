module

public import TruthMines.MahlerExponent.Examples

/-!
# A common lower bound for all positive integral levels in the sublevel set
-/

@[expose] public section

noncomputable section
namespace TruthMines.MahlerExponent
open scoped Classical ComplexConjugate
open Finset PowerSeries Core.NumberTheory.MahlerMeasure.SeriesFilter TruthMines.MahlerCount


variable {m : ℕ} {T : ℝ}

/-- The exact-degree, exact-measure count in Dubickas (2024). -/
def level (D m : ℕ) : Set (Polynomial ℤ) :=
  {p | p.natDegree = D ∧ (overC p).mahlerMeasure = m}

theorem level_subset (hm : 0 < m) (hT : (m:ℝ) ≤ T) (D : ℕ) : level D m ⊆ upTo D T := by
  rintro p ⟨hd,h⟩
  refine ⟨?_,hd.le,h.le.trans hT⟩
  rintro rfl
  have hh : (overC 0).mahlerMeasure = 0 := by simp [overC, Polynomial.mahlerMeasure_zero]
  exact (by positivity : 0 < (m:ℝ)).ne' (h.symm.trans hh)

theorem level_lower (hm : 0 < m) (D : ℕ) :
    (level D m).Finite ∧ 2^D.sqrt ≤ (level D m).ncard := by
  have hf := (count_upper (T := m) (by exact_mod_cast hm) D).1.subset
    (level_subset hm le_rfl D)
  let f (s : Finset (Fin D.sqrt)) := Polynomial.C (m:ℤ) * padded D s
  have hn := Polynomial.C_ne_zero.mpr (by positivity : (m:ℤ) ≠ 0)
  have hi : Function.Injective f :=
    fun _ _ h => padded_injective D (mul_left_cancel₀ hn h)
  have h : Set.MapsTo f Set.univ (level D m) := by
    intro s _
    constructor
    · simp only [f,Polynomial.natDegree_mul hn (padded_ne D s),Polynomial.natDegree_C,
        padded_degree,zero_add]
    · have he := padded_measure D s
      unfold overC at he
      simp only [f,overC,Polynomial.map_mul,Polynomial.map_C,Polynomial.mahlerMeasure_mul,
        Polynomial.mahlerMeasure_const,he,mul_one]
      simp
  have hc := Set.ncard_le_ncard_of_injOn f (fun _ hx => h hx) hi.injOn hf
  exact ⟨hf,by simpa using hc⟩

theorem level_upper (hm : 0 < m) (hT : (m:ℝ) ≤ T) (D : ℕ) :
    (level D m).ncard ≤ (upTo D T).ncard :=
  Set.ncard_le_ncard (level_subset hm hT D)
    (count_upper ((show 1 ≤ (m:ℝ) by exact_mod_cast hm).trans hT) D).1

theorem count_lower (hT : 1 ≤ T) (D : ℕ) : 2^D.sqrt ≤ (upTo D T).ncard :=
  (level_lower (m := 1) (by decide) D).2.trans
    (level_upper (by decide) (by simpa using hT) D)

end TruthMines.MahlerExponent
