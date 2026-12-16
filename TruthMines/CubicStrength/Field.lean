import TruthMines.CubicStrength.Tower
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.Field.ZMod

/-! A fixed counterexample field in each characteristic. For a finite list
of rational functions, differentiate in a variable omitted by all of them. -/

open MvPolynomial Finset TruthMines.SliceBoundary

namespace TruthMines.CubicStrength

noncomputable section

abbrev Polys (p : ℕ) := MvPolynomial ℕ (ZMod p)
abbrev RationalField (p : ℕ) [Fact p.Prime] := FractionRing (Polys p)

variable {p : ℕ} [Fact p.Prime]

def inc (p : ℕ) [Fact p.Prime] := algebraMap (Polys p) (RationalField p)

theorem inc_injective : Function.Injective (inc p) := IsFractionRing.injective _ _

def constants (p : ℕ) [Fact p.Prime] (j : ℕ) : Subfield (RationalField p) where
  carrier := {x | ∃ a b : Polys p, pderiv j a = 0 ∧ pderiv j b = 0 ∧ inc p b ≠ 0 ∧
    inc p a / inc p b = x}
  zero_mem' := ⟨0,1,by simp⟩
  one_mem' := ⟨1,1,by simp⟩
  neg_mem' := by
    rintro _ ⟨a,b,ha,hb,hb',rfl⟩
    exact ⟨-a,b, by simp [ha,hb,hb',neg_div]⟩
  inv_mem' := by
    rintro _ ⟨a,b,ha,hb,hb',rfl⟩
    by_cases hz : inc p a = 0
    · exact ⟨0,1,by simp [hz]⟩
    exact ⟨b,a,hb,ha,hz,(inv_div _ _).symm⟩
  mul_mem' := by
    rintro _ _ ⟨a,b,ha,hb,hb',rfl⟩ ⟨c,d,hc,hd,hd',rfl⟩
    refine ⟨a*c,b*d,?_,?_,?_,?_⟩
    · simp [ha,hc]
    · simp [hb,hd]
    · rw [map_mul]; exact mul_ne_zero hb' hd'
    · simp [div_mul_div_comm]
  add_mem' := by
    rintro _ _ ⟨a,b,ha,hb,hb',rfl⟩ ⟨c,d,hc,hd,hd',rfl⟩
    refine ⟨a*d+b*c,b*d,?_,?_,?_,?_⟩
    · simp [ha,hb,hc,hd]
    · simp [hb,hd]
    · rw [map_mul]; exact mul_ne_zero hb' hd'
    · simp [div_add_div _ _ hb' hd']

theorem not_generated (p : ℕ) [Fact p.Prime] :
    ¬ ∃ b : List (RationalField p), Generates p b := by
  classical
  rintro ⟨l,hl⟩
  choose a b hb he using fun x : RationalField p => IsFractionRing.div_surjective (Polys p) x
  have hn (x) : inc p (b x) ≠ 0 :=
    (map_ne_zero_iff _ inc_injective).mpr (nonZeroDivisors.ne_zero (hb x))
  obtain ⟨j,hj⟩ := Infinite.exists_notMem_finset
    (l.toFinset.biUnion fun x => (a x).vars ∪ (b x).vars)
  have hs (x : RationalField p) : x ^ p ∈ constants p j := by
    refine ⟨(a x)^p,(b x)^p,?_,?_,?_,?_⟩
    · rw [pderiv_pow, CharP.cast_eq_zero (Polys p) p, zero_mul, zero_mul]
    · rw [pderiv_pow, CharP.cast_eq_zero (Polys p) p, zero_mul, zero_mul]
    · rw [map_pow]; exact pow_ne_zero p (hn x)
    · rw [map_pow, map_pow, ← div_pow]; exact congrArg (· ^ p) (he x)
  have hm (x) (hx : x ∈ l) : x ∈ constants p j := by
    have hh : j ∉ (a x).vars ∪ (b x).vars := fun h =>
      hj (mem_biUnion.mpr ⟨x,List.mem_toFinset.mpr hx,h⟩)
    rw [mem_union, not_or] at hh
    exact ⟨a x,b x,pderiv_eq_zero_of_notMem_vars hh.1,pderiv_eq_zero_of_notMem_vars hh.2,
      hn x, he x⟩
  obtain ⟨u,v,hu,hv,hv',he'⟩ := hl _ hs hm (inc p (X j))
  rw [div_eq_iff hv', ← map_mul] at he'
  have hu' := congrArg (pderiv j) (inc_injective he')
  rw [hu,pderiv_mul,pderiv_X_self,hv,mul_zero,one_mul,add_zero] at hu'
  exact hv' (by rw [← hu',map_zero])

end
end TruthMines.CubicStrength
