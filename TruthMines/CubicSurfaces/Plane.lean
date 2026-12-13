import TruthMines.CubicSurfaces.Relations
import Mathlib.Algebra.MvPolynomial.CommRing

/-! # Finite coefficient grids and plane interpolation -/

open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace CubicSurfaces

abbrev Plane := Fin 2 → ℚ
abbrev Curve := MvPolynomial (Fin 2) ℚ
abbrev Grid (d : ℕ) := Fin 2 → Fin (d+1)

def powerIndex {d : ℕ} (a : Grid d) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (a i).val)

lemma powerIndex_apply {d : ℕ} (a : Grid d) (i : Fin 2) : powerIndex a i = (a i).val :=
  rfl

lemma powerIndex_inj {d : ℕ} : Function.Injective (powerIndex (d := d)) := by
  intro a b h
  exact funext fun i => Fin.ext (congrArg (fun m : Fin 2 →₀ ℕ => m i) h)

lemma grid_covers {d : ℕ} {p : Curve} (hd : p.totalDegree ≤ d)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ p.support) :
    ∃ a : Grid d, powerIndex a = m := by
  have hb (i : Fin 2) : m i ≤ d :=
    (degreeOf_le_iff.mp (degreeOf_le_totalDegree p i) m hm).trans hd
  exact ⟨fun i => ⟨m i, Nat.lt_succ_of_le (hb i)⟩, Finsupp.ext fun _ => rfl⟩

lemma grid_ext {d : ℕ} {p : Curve} (hd : p.totalDegree ≤ d)
    (hz : ∀ a : Grid d, p.coeff (powerIndex a) = 0) : p = 0 := by
  apply MvPolynomial.ext
  intro m
  change p.coeff m = 0
  by_cases hm : m ∈ p.support
  · obtain ⟨a,rfl⟩ := grid_covers hd hm
    exact hz a
  exact notMem_support_iff.mp hm

lemma card_bound {ι : Type} [Fintype ι] {f : ι → Curve}
    (hi : LinearIndependent ℚ f) {d : ℕ} (hd : ∀ i, (f i).totalDegree ≤ d) :
    Fintype.card ι ≤ (d+1)^2 := by
  have h : LinearIndependent ℚ (fun i (a : Grid d) => (f i).coeff (powerIndex a)) := by
    refine Fintype.linearIndependent_iff.mpr fun g hg => Fintype.linearIndependent_iff.mp hi g ?_
    apply grid_ext (d := d)
    · apply totalDegree_finsetSum_le
      intro i _
      rw [smul_eq_C_mul]
      exact (totalDegree_mul _ _).trans (by simpa using hd i)
    intro a
    simpa only [coeff_sum, coeff_smul, sum_apply, Pi.smul_apply, Pi.zero_apply] using
      congrFun hg a
  simpa [Module.finrank_pi, Grid, Fintype.card_fun] using h.fintype_card_le_finrank

private def slope (x y : Plane) (i : Fin 2) : Curve :=
  C ((x i - y i)⁻¹) * (X i - C (y i))

lemma separator (x y : Plane) (h : x ≠ y) :
    ∃ p : Curve, p.totalDegree ≤ 1 ∧ eval x p = 1 ∧ eval y p = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  refine ⟨slope x y i, ?_, ?_, ?_⟩
  · apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, zero_add]
    simpa using totalDegree_sub_C_le (X i : Curve) (y i)
  · simp [slope, inv_mul_cancel₀ (sub_ne_zero.mpr hi)]
  · simp [slope]

lemma interpolate (s : Finset Plane) (x : s) :
    ∃ p : Curve, p.totalDegree ≤ #s ∧ ∀ y : s, eval y.val p = if y = x then 1 else 0 := by
  let t := s.erase x.val
  have hf (y : t) := separator x y (Ne.symm (mem_erase.mp y.property).1)
  choose f hd hx hy using hf
  refine ⟨∏ y : t, f y, (totalDegree_finsetProd _ _).trans ?_, fun y => ?_⟩
  · calc
      _ ≤ ∑ _ : t, 1 := sum_le_sum fun y _ => hd y
      _ ≤ #s := by simp [t]
  · rw [map_prod]
    by_cases h : y = x
    · simp [h, hx]
    · have hyt : y.val ∈ t := mem_erase.mpr ⟨fun e => h (Subtype.ext e),y.property⟩
      rw [ite_eq_right h]
      apply Finset.prod_eq_zero (mem_univ (⟨y.val,hyt⟩ : t))
      exact hy ⟨y.val,hyt⟩

end CubicSurfaces
