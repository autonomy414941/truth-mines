module

public import TruthMines.BiquadraticDicksonK3.Pair
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Two independent ratios

Both rational subfields have transcendence degree two. Their coordinate
change is the product of two quotients by sign and inversion.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

variable {K L : Type*} [Field K] [Field L]

def folded (z : L) : L := z ^ 2 + (z ^ 2)⁻¹

theorem folded_add_two {z : L} (hz : z ≠ 0) :
    (z + z⁻¹) ^ 2 = folded z + 2 := by
  unfold folded
  field_simp
  ring

theorem folded_map (i : K →+* L) (z : K) : i (folded z) = folded (i z) := by
  simp [folded]

def foldSlope (z : L) : L := (z ^ 4 - 1) * 2 / z ^ 3

theorem derivative_folded (D : Tangent L) {z : L} (hz : z ≠ 0) :
    D (folded z) = foldSlope z * D z := by
  rw [folded, map_add, D.leibniz_inv, D.leibniz_pow, smul_eq_mul, nsmul_eq_mul, smul_eq_mul,
    foldSlope]
  norm_num
  field_simp
  ring

theorem derivative_square_sum (D : Tangent L) {z : L} (hz : z ≠ 0) :
    D ((z + z⁻¹) ^ 2) = foldSlope z * D z := by
  rw [folded_add_two hz, map_add, derivative_folded D hz]
  have h : D 2 = 0 := by rw [show (2 : L) = 1 + 1 by ring, map_add, D.map_one_eq_zero, add_zero]
  rw [h, add_zero]

theorem foldSlope_ne [CharZero L] {z : L} (hz : z ≠ 0) (hf : z ^ 4 ≠ 1) :
    foldSlope z ≠ 0 :=
  div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hf) (by norm_num)) (pow_ne_zero _ hz)

namespace Independent

variable {i : K →+* L} {x y u v a b : L}

theorem chain (h : Independent i x y) (ha : a ≠ 0) (hb : b ≠ 0)
    (hu : ∀ D : Tangent L, D u = a * D x) (hv : ∀ D : Tangent L, D v = b * D y) :
    Independent i u v := by
  obtain ⟨D, E, hd, he, ne⟩ := h
  have e : wedge u v D E = a * b * wedge x y D E := by
    rw [wedge, wedge, hu, hu, hv, hv]
    ring
  exact ⟨D, E, hd, he, e.symm ▸ mul_ne_zero (mul_ne_zero ha hb) ne⟩

theorem inner (h : Independent i u v)
    (hu : ∀ D : Tangent L, D u = a * D x) (hv : ∀ D : Tangent L, D v = b * D y) :
    Independent i x y := by
  obtain ⟨D, E, hd, he, ne⟩ := h
  have e : wedge u v D E = a * b * wedge x y D E := by
    rw [wedge, wedge, hu, hu, hv, hv]
    ring
  exact ⟨D, E, hd, he, fun eq => ne (by rw [e, eq, mul_zero])⟩

theorem folded_pair [CharZero K] [CharZero L] (h : Independent i x y) :
    Independent i (folded y) ((x + x⁻¹) ^ 2) :=
  h.swap.chain (foldSlope_ne h.swap.ne_zero h.swap.fourth_ne)
    (foldSlope_ne h.ne_zero h.fourth_ne) (fun D => derivative_folded D h.swap.ne_zero)
      (fun D => derivative_square_sum D h.ne_zero)

end Independent

namespace Parameters

variable [CharZero K] (p : Parameters K)

theorem ratios : Independent p.const p.generic.z p.generic.s :=
  p.independent.swap.inner (fun D => derivative_square_sum D p.generic.z_ne)
    (fun D => derivative_folded D p.generic.s_ne)

def ratioMap : PairMap p.const p.generic.z p.generic.s := .ofIndependent p.ratios

end Parameters

namespace Base

variable (K : Type*) [Field K] [CharZero K]

def folding : PairMap (ground : K →+* Base K) (folded (second : Base K))
    (((first : Base K) + (first : Base K)⁻¹) ^ 2) :=
  .ofIndependent (independent (K := K)).folded_pair

theorem tower (p : Parameters K) :
    p.projection.hom.comp (Plane.includeBase p.b p.c) =
      p.ratioMap.hom.comp (folding K).hom := by
  apply hom_ext
  · intro k
    rw [RingHom.comp_apply, RingHom.comp_apply, PairMap.constants, PairMap.constants]
    exact p.projection.constants k
  · rw [RingHom.comp_apply, RingHom.comp_apply, PairMap.first, folded_map, PairMap.second]
    exact p.projection.first
  · rw [RingHom.comp_apply, RingHom.comp_apply, PairMap.second, map_pow, map_add, map_inv₀,
      PairMap.first]
    exact p.projection.second

end Base


end TruthMines.BiquadraticDicksonK3
