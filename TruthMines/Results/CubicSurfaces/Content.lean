module

public import TruthMines.Results.CubicSurfaces.TaxicabLines

@[expose] public section

/-! # From projective points to ordered positive quadruples -/

open Finset MvPolynomial TruthMines.Core.NumberTheory.SurfaceSieve
open scoped Classical
noncomputable section
namespace TruthMines.Results.CubicSurfaces

def content (x : Point) := univ.gcd fun i => (x i).natAbs

def reduce (g : ℕ) (x : Point) : Point := fun i => x i / g

variable {x y : Point} {g B : ℕ}

lemma Taxicab.content_bounds (hx : Taxicab x) (hb : Small B x) :
    0 < content x ∧ content x ≤ B := by
  have hp := Int.natAbs_pos.mpr (hx.pos 0).ne'
  have hd : content x ∣ (x 0).natAbs := gcd_dvd (mem_univ _)
  exact ⟨Nat.pos_of_dvd_of_pos hd hp,(Nat.le_of_dvd hp hd).trans (hb _)⟩

lemma undo (hg : content x = g) (i : Fin 4) : (g : ℤ)*reduce g x i = x i := by
  apply Int.mul_ediv_cancel'
  rw [Int.natCast_dvd,← hg]
  exact gcd_dvd (mem_univ _)

lemma reduced_small (hg : content x = g) (hp : 0 < g) (hb : Small B x) : Small (B/g) (reduce g x) := by
  intro i
  have hh := hb i
  rw [← undo hg i,Int.natAbs_mul,Int.natAbs_natCast] at hh
  exact (Nat.le_div_iff_mul_le hp).mpr (by rwa [mul_comm])

lemma Taxicab.reduced (hx : Taxicab x) (hg : content x = g) : Taxicab (reduce g x) := by
  have hp : 0 < (g : ℤ) := by
    have hh := hx.pos 0
    rw [← undo hg 0] at hh
    exact lt_of_le_of_ne (Int.natCast_nonneg g) (fun h => by rw [← h,zero_mul] at hh; exact lt_irrefl _ hh)
  constructor
  · intro j
    have hh := hx.pos j
    rw [← undo hg j] at hh
    exact pos_of_mul_pos_right hh hp.le
  · apply mul_left_cancel₀ (pow_ne_zero 3 hp.ne')
    simp only [mul_add,← mul_pow,undo hg]
    exact hx.eq
  · exact fun h => hx.first ((undo hg 0).symm.trans ((congrArg ((g:ℤ)*·) h).trans (undo hg 2)))
  · exact fun h => hx.second ((undo hg 0).symm.trans ((congrArg ((g:ℤ)*·) h).trans (undo hg 3)))

lemma same_ray (hx : Taxicab x) (hy : Taxicab y) (hh : content x = content y)
    (hp : 0 < content y) (hr : ∃ c : ℚ, ∀ i, (x i : ℚ) = c * y i) : x = y := by
  obtain ⟨c,hc⟩ := hr
  have he (j) : x 0 * y j = y 0 * x j := by
    suffices (x 0 : ℚ) * y j = (y 0 : ℚ)*x j by exact_mod_cast this
    rw [hc 0,hc j]
    ring
  have ha : (x 0).natAbs * content y = (y 0).natAbs * content x := by
    simpa only [content,Int.natAbs_mul,Finset.gcd_mul_left,normalize_eq] using
      gcd_congr (s₁ := univ) (s₂ := univ) (f := fun i => (x 0*y i).natAbs)
        (g := fun i => (y 0*x i).natAbs) rfl (fun i _ => congrArg Int.natAbs (he i))
  rw [hh] at ha
  have hz : x 0 = y 0 := by
    have hn := congrArg (Nat.cast : ℕ → ℤ) (mul_right_cancel₀ hp.ne' ha)
    simpa [abs_of_pos (hx.pos 0),abs_of_pos (hy.pos 0)] using hn
  ext j
  exact mul_left_cancel₀ (hy.pos 0).ne' (by rw [← hz,he j,hz])

end TruthMines.Results.CubicSurfaces
