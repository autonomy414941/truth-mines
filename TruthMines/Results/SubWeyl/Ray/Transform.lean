module

public import TruthMines.Results.SubWeyl.Ray.Pairing

/-!
# Finite Fourier analysis with the complete residue norm

The transform has the plus sign, since it records a translation of
the physical lattice. This proof includes nonprimitive moduli and
values supported at nonunits.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl.Ray

open Filter Topology Real DiscEight Finset
open scoped ComplexConjugate Classical

attribute [local instance] finiteRing

variable (q : NonzeroIdeal)

theorem orthogonal (r : Res q) :
    (∑ s, pairing q r s) = if r = 0 then (Q q:ℂ) else 0 := by
  by_cases hr : r = 0
  · subst r
    simp only [pairing_symm q 0,pairing_zero,ite_true,sum_const,card_univ,nsmul_eq_mul,
      mul_one]
    exact_mod_cast (card_Q q)
  · rw [ite_eq_right hr]
    obtain ⟨t,ht⟩ := not_forall.mp (mt (pairing_faithful q r) hr)
    have he := Equiv.sum_comp (Equiv.addLeft t) (pairing q r)
    simp only [Equiv.coe_addLeft,pairing_add,← mul_sum] at he
    exact (mul_eq_zero.mp (show (pairing q r t-1)*(∑ s, pairing q r s) = 0 by
      rw [sub_mul,he,one_mul,sub_self])).resolve_left (sub_ne_zero.mpr ht)

def raw (a : Res q → ℂ) (s : Res q) := ∑ r, a r * pairing q r s

theorem parseval (a : Res q → ℂ) :
    (∑ s, ‖raw q a s‖^2) = Q q * ∑ r, ‖a r‖^2 := by
  classical
  apply Complex.ofReal_injective
  simp only [raw,Complex.ofReal_sum,Complex.ofReal_mul,Complex.sq_norm,← Complex.mul_conj,
    map_sum,map_mul,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  have aux (s t : Res q) : a s * pairing q s t * (conj (a r) * conj (pairing q r t)) =
      a s * conj (a r) * pairing q (s-r) t := by rw [← pairing_sub]; ring
  simp_rw [aux,← mul_sum,orthogonal,sub_eq_zero]
  simp [mul_comm]

def fourier (a : Res q → ℂ) (s : Res q) := raw q a s / (√(Q q) : ℝ)

theorem isometry (a : Res q → ℂ) :
    (∑ s, ‖fourier q a s‖^2) = ∑ r, ‖a r‖^2 := by
  simp only [fourier,norm_div,div_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (Q_pos q).le,← sum_div,parseval]
  exact mul_div_cancel_left₀ _ (Q_pos q).ne'

structure Coeff where
  modl : NonzeroIdeal
  a : Res modl → ℂ
  energy : (∑ r, ‖a r‖^2) ≤ Q modl

namespace Coeff

variable (c : Coeff)

def star : Coeff where
  modl := c.modl
  a := fourier c.modl c.a
  energy := by rw [isometry]; exact c.energy

def val (z : Points) := c.a (residue c.modl z)

def avg := (∑ r, c.a r) / (Q c.modl : ℂ)

theorem bound (r : Res c.modl) : ‖c.a r‖ ≤ √(Q c.modl) := by
  apply Real.le_sqrt_of_sq_le
  exact (single_le_sum (f := fun s => ‖c.a s‖^2) (fun i _ => sq_nonneg _)
    (mem_univ r)).trans c.energy

theorem point_bound (z : Points) : ‖c.val z‖ ≤ √(Q c.modl) := c.bound _

theorem invariant (z w : Points) : c.val (z + lat c.modl w) = c.val z := by
  rw [val,map_add,lat_residue,add_zero]; rfl

theorem star_zero : c.star.val 0 = (↑(√(Q c.modl)):ℂ) * c.avg := by
  have hn : (↑(√(Q c.modl)):ℂ) ≠ 0 := by exact_mod_cast (sqrt_pos.mpr (Q_pos c.modl)).ne'
  have hq : (Q c.modl:ℂ) ≠ 0 := by exact_mod_cast (Q_pos c.modl).ne'
  have hh : (↑(√(Q c.modl)):ℂ)^2 = Q c.modl := by
    exact_mod_cast Real.sq_sqrt (Q_pos c.modl).le
  change fourier c.modl c.a (residue c.modl 0) = _
  simp only [fourier,raw,map_zero,pairing_zero,mul_one,avg]
  field_simp
  rw [hh]

theorem avg_bound : ‖c.avg‖ ≤ 1 := by
  have h := c.star.point_bound 0
  change _ ≤ √(Q c.modl) at h
  rw [star_zero,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)] at h
  exact (mul_le_mul_iff_right₀ (sqrt_pos.mpr (Q_pos c.modl))).mp (by rwa [mul_one])

end Coeff

end TruthMines.Results.SubWeyl.Ray
