import TruthMines.SquarefulTriples.Sieve
import TruthMines.SquarefulTriples.Area
import Mathlib.Analysis.PSeries

/-!
# The cost of the primitive lattice restriction

A common divisor coprime to the modulus rescales both coordinates.
The other divisors give empty fibres for a primitive class.
-/

open Filter Finset Real ArithmeticFunction

noncomputable section

namespace SquarefulTriples.Form

variable (f : Form) {r : ℝ} {m d : ℕ} (z : ClassPair m)

def reduceClass (d : ℕ) (z : ClassPair m) : ClassPair m :=
  ((d : ZMod m)⁻¹ * z.1,(d : ZMod m)⁻¹ * z.2)

private lemma mul_class {x : ℕ} {a : ZMod m} (hc : Nat.Coprime d m) :
    (d : ZMod m) * (x : ZMod m) = a ↔ (x : ZMod m) = (d : ZMod m)⁻¹ * a := by
  have hd := (ZMod.isUnit_iff_coprime d m).mpr hc
  constructor
  · intro h
    rw [← h,← mul_assoc,ZMod.inv_mul_of_unit _ hd,one_mul]
  · intro h
    rw [h,← mul_assoc,ZMod.mul_inv_of_unit _ hd,one_mul]

lemma scale_mem (hr : 0 ≤ r) (hd : 0 < d) (hc : Nat.Coprime d m) (x y : ℕ) :
    (d*x,d*y) ∈ f.cell r z ↔ (x,y) ∈ f.cell (r/d) (reduceClass d z) := by
  have hp : 0 < (d : ℝ) := by positivity
  simp only [cell,mem_filter,f.mem_disc hr,f.mem_disc (div_nonneg hr hp.le),
    Nat.mul_pos_iff_of_pos_left hd,residue,reduceClass,Prod.ext_iff,
    mul_class hc,f.quad_scale,Nat.cast_mul,Nat.cast_pow,div_pow,
    le_div_iff₀ (sq_pos_of_pos hp),mul_comm ((d : ℝ) ^ 2)]

lemma multiples_eq (hr : 0 ≤ r) (hd : 0 < d) (hc : Nat.Coprime d m) :
    #(f.multiples r z d) = #(f.cell (r/d) (reduceClass d z)) := by
  symm
  apply card_bij (fun w _ => (d*w.1,d*w.2))
  · intro w hw
    exact mem_filter.mpr ⟨(f.scale_mem z hr hd hc _ _).mpr hw,dvd_mul_right _ _,dvd_mul_right _ _⟩
  · intro w _ u _ h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hd h₁) (Nat.eq_of_mul_eq_mul_left hd h₂)
  · rintro ⟨x,y⟩ h
    obtain ⟨h,⟨u,hu⟩,⟨v,hv⟩⟩ := mem_filter.mp h
    change x = _ at hu
    change y = _ at hv
    subst x y
    exact ⟨(u,v),(f.scale_mem z hr hd hc u v).mp h,rfl⟩

lemma refined_cell [NeZero m] (hr : 0 < r) :
    |(#(f.cell r z) : ℝ) - f.area * (r/m)^2| ≤ 4 * r ^ (3/2 : ℝ) := by
  rcases le_total 1 r with h|h
  · refine (f.cell_discrepancy hr z).trans ?_
    have h' := Real.self_le_rpow_of_one_le h (by norm_num : (1 : ℝ) ≤ 3/2)
    linarith
  · have hl : (#(f.cell r z) : ℝ) ≤ r^2 :=
      (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans (f.card_disc hr.le)
    have hm : (1 : ℝ) ≤ m := by exact_mod_cast NeZero.pos m
    have hu : f.area * (r/m)^2 ≤ r^2 := by
      exact (mul_le_of_le_one_left (by positivity) f.area_le_one).trans (by
        gcongr; exact div_le_self hr.le hm)
    have hr' : r^2 ≤ r ^ (3/2 : ℝ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hr h (by norm_num)
    have h₀ := mul_nonneg f.area_pos.le (sq_nonneg (r/(m : ℝ)))
    rw [abs_le]
    constructor <;> linarith [sq_nonneg r,Nat.cast_nonneg (α := ℝ) #(f.cell r z)]

end SquarefulTriples.Form
