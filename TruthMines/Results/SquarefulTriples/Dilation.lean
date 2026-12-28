module

public import TruthMines.Results.SquarefulTriples.Slopes

/-!
# Removing the common divisor of the slope pair

A dilation by d multiplies the height by d⁴. It preserves the
congruence conditions exactly when d is coprime to twice the
coefficient product.
-/

@[expose] public noncomputable section

namespace SquarefulTriples.Form

variable {f : Form} {X : ℝ} {d : ℕ}

lemma clear_scale (f : Form) (v : Coord) (d : ℕ) :
    f.Clear (v.scale ((d : ℤ)^2)) ↔ d.Coprime f.weight ∧ f.Clear v := by
  simp only [Clear,Coord.scale,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,
    Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (by decide : 0 < 2),
    TruthMines.Core.NumberTheory.Campana.Form.weight,Nat.coprime_mul_iff_right]
  tauto

namespace Slope

variable (h : f.Coprime) {a b : Slope f}

def mult (d : ℕ) (a : Slope f) : Slope f := ⟨a.roots,a.chart,dilate d a.w⟩

lemma mult_inj (hd : 0 < d) : Function.Injective (mult (f := f) d) := by
  intro a b he
  have hn : (d : ℤ) ≠ 0 := by positivity
  have hr := congrArg roots he
  have hc := congrArg chart he
  have hw := congrArg w he
  exact Slope.ext hr hc (dilate_inj hn hw)

lemma gcd_mult (d : ℕ) (a : Slope f) : (mult d a).gcd = d * a.gcd := by
  simp only [gcd,mult,dilate,Int.gcd_mul_left,Int.natAbs_natCast]

lemma split (a : Slope f) (hg : a.gcd = d) : ∃ b, mult d b = a := by
  have hx : (d : ℤ) ∣ a.w.1 := hg ▸ Int.gcd_dvd_left a.w.1 a.w.2
  have hy : (d : ℤ) ∣ a.w.2 := hg ▸ Int.gcd_dvd_right a.w.1 a.w.2
  obtain ⟨x,hx⟩ := hx
  obtain ⟨y,hy⟩ := hy
  exact ⟨⟨a.roots,a.chart,x,y⟩,Slope.ext rfl rfl (Prod.ext hx.symm hy.symm)⟩

lemma height_mult (d : ℕ) (a : Slope f) :
    f.height (point h (mult d a)) = f.height (point h a) * d^4 := by
  simp only [point,liftCone,mult,py_dilate,Roots.image_scale]
  simp only [height,Coord.scale,expand,
    Int.cast_mul,Int.cast_pow,Int.cast_natCast]
  ring

lemma mem_mult (hd : 0 < d) : mult d a ∈ all h X ↔ d.Coprime (2*f.weight) ∧ a ∈ all h (X/d) := by
  have hr : 0 < (d : ℝ) := by positivity
  have hp : (d : ℤ) % 2 = 1 ↔ d % 2 = 1 := by omega
  have ht : f.height (point h (mult d a)) ≤ X^4 ↔ f.height (point h a) ≤ (X/d)^4 := by
    rw [height_mult,div_pow,le_div_iff₀ (by positivity)]
  simp only [all,Set.mem_ofPred_eq,ht]
  simp only [mult,parity_dilate,hp,py_dilate,Roots.image_scale,clear_scale,
    Nat.coprime_mul_iff_right,Nat.coprime_two_right,Nat.odd_iff]
  tauto

lemma gcd_pos (ha : a ∈ all h X) : 0 < a.gcd := by
  have hp : mixedParity a.w := ha.1
  unfold mixedParity at hp
  by_cases hx : a.w.1 = 0
  · exact Int.gcd_pos_of_ne_zero_right _ (by omega)
  · exact Int.gcd_pos_of_ne_zero_left _ hx

end Slope
end SquarefulTriples.Form
