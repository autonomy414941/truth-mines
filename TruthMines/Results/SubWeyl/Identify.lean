module

public import TruthMines.Results.SubWeyl.Action
public import TruthMines.Results.SubWeyl.Restore

/-!
# Identification with the fundamental-domain series

Split the band on the lower edge of the fundamental strip. Reindex only
the inner portion by the inverse unit. The choice of strict inequality
at the upper edge makes the partition exact even on boundary points.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl

open Filter Topology Real Set

variable (A : Angle) {u : ℝ} (hu : 1 < u) (e : UnitAction A.d u)
  (j : ℤ) (s : ℂ)

private def upper (d u : ℝ) := {z : Points | u⁻¹ ≤ |line d z|}

private theorem strip_eq (z : Points) :
    stripTerm A.d u j s z =
      if u⁻¹ ≤ |line A.d z| ∧ |line A.d z| < 1 then unitWeight A.d u j s z else 0 := by
  simp only [stripTerm,unitWeight,first,second,line,AddMonoidHom.coe_mk,
    ZeroHom.coe_mk,neg_mul,sub_eq_add_neg]

include e in
private theorem combine_bands (z : Points) :
    stripTerm A.d u j s z =
      (upper A.d u).indicator (withBand A hu j s) z +
      (upper A.d u)ᶜ.indicator (withBand A hu j s) (e.perm z) := by
  classical
  have hp := zero_lt_one.trans hu
  have hin : e.perm z ∈ (upper A.d u)ᶜ ↔ |line A.d z| < 1 := by
    change ¬ u⁻¹ ≤ |line A.d (e.perm z)| ↔ _
    rw [not_le,e.fst,abs_div,abs_of_pos hp,div_lt_iff₀ hp,inv_mul_cancel₀ hp.ne']
  have hout : z ∈ upper A.d u ↔ u⁻¹ ≤ |line A.d z| := Iff.rfl
  simp only [strip_eq,Set.indicator,hin,hout]
  simp only [withBand,e.fst,weight_invariant A hu e]
  by_cases hx : u⁻¹ ≤ |line A.d z|
  · by_cases hy : |line A.d z| < 1
    · simp only [hx,hy,and_self,ite_true,← add_mul,← Complex.ofReal_add,
        band_pair hu hx hy.le,Complex.ofReal_one,one_mul]
    · simp [hy,hx,band_out hu (not_lt.mp hy)]
  · simp [hx,(lt_of_not_ge hx).trans (inv_lt_one_of_one_lt₀ hu),
      band_far hu (lt_of_not_ge hx)]

open Ray DiscEight

def stripWeighted (c : Ray.Coeff) (j : ℤ) (s : ℂ) (z : Points) :=
  c.val z * stripTerm fieldAngle.d u₀ j s z

private theorem combine_weighted (c : Ray.Coeff) (hc : Invariant c.modl c.a) (z : Points) :
    stripWeighted c j s z =
      (upper fieldAngle.d u₀).indicator (bandWeighted c unit_gt s j) z +
      (upper fieldAngle.d u₀)ᶜ.indicator (bandWeighted c unit_gt s j) (moveUnit.perm z) := by
  classical
  have h : c.val (moveUnit.perm z) = c.val z := unit_fixed hc fundamental⁻¹ z
  rw [stripWeighted,combine_bands fieldAngle unit_gt moveUnit]
  simp only [Set.indicator,bandWeighted,h,mul_add,mul_ite,mul_zero]
  split_ifs <;> rfl

theorem unit_series (c : Ray.Coeff) (hc : Invariant c.modl c.a)
    (hj : j ≠ 0) (hs : 1 < s.re) :
    HasSum (stripWeighted c j s) (2*continuation c unit_gt j s) := by
  have h := band_series c unit_gt hj s hs
  let U := upper fieldAngle.d u₀
  have hf := (h.summable.indicator U).hasSum
  have hg := (h.summable.indicator Uᶜ).hasSum
  have hh := hf.add hg
  have he := (hf.add (moveUnit.perm.hasSum_iff.mpr hg)).congr_fun (combine_weighted j s c hc)
  have heq := hh.unique (h.congr_fun (g := fun z =>
      U.indicator (bandWeighted c unit_gt s j) z +
        Uᶜ.indicator (bandWeighted c unit_gt s j) z) (fun z => by
    by_cases hz : z ∈ U <;> simp [hz]))
  exact heq ▸ he

end TruthMines.Results.SubWeyl
