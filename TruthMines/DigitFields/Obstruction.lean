module

public import TruthMines.DigitFields.Positive

/-!
# No common algebraic element of strictly negative rate

Normalize an element by a power of each base at the same real rate.
Both normalized residues would be algebraic over the field of rate
zero. Their quotient is the residue of the ratio of the two powers,
which has strictly positive second rate in one orientation.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DigitFields

open Core.NumberTheory Arith Transcendence IndependentBases DigitIndependence LowComplexityNumbers MahlerPeriods Cobham PadicDynamics Filter Real Topology
open scoped Classical

open MahlerPeriods.Digits BetaExpansions

variable [Sampling] {a b p : ℕ} [Fact p.Prime] {C D : ℝ} {x : Limit}

private theorem fraction_residue (ha : 1 < a) (hc : |direction p a| ≤ C)
    (z : finiteRing) (hz : z.val ∈ fractions a) :
    reduce z ∈ basal (primePlace p) C := by
  obtain h|h := eq_or_ne (reduce z) 0
  · rw [h]; exact Subfield.zero_mem _
  obtain ⟨d,hd,hn,hz⟩ := hz
  obtain ⟨u,hu⟩ := exists_level hn
  have he : Level u (d*z.val) := by simpa using hu.mul (reduce_ne.mp h)
  exact (show Edge (primePlace p) C (reduce z) 0 0 from
    ⟨z,rfl,d,u,direction p a*u,hu,hd.good ha hc hu,by simpa using hz.good ha hc he⟩)

private theorem normalized (ha : 1 < a) (hc : |direction p a| ≤ C)
    (hx : IsAlgebraic (fractions a) x) {t : Limit} (ht : Raw a t)
    (z : finiteRing) (he : z.val = x/t) :
    IsAlgebraic (basal (primePlace p) C) (reduce z) := by
  apply Core.Valuation.algebraic_residue (K := fractions a) finiteRing _
    (fun q hq => fraction_residue ha hc ⟨_,hq⟩ q.2)
  change IsAlgebraic (fractions a) z.val
  rw [he,div_eq_mul_inv]
  exact hx.mul (isAlgebraic_algebraMap (A := Limit) (⟨t,ht.mem⟩ : fractions a)).inv

private theorem obstruction (ha : 1 < a) (hb : 1 < b) (hd : direction p a < direction p b)
    (hD : 0 < D) (hl : Level (-D) x) (hx : IsAlgebraic (fractions a) x)
    (hy : IsAlgebraic (fractions b) x) {t u : Limit}
    (ht : Raw a t) (hu : Raw b u) (hlt : Level (-D) t) (hlu : Level (-D) u) : False := by
  let C := max |direction p a| |direction p b|
  have hc : |direction p a| ≤ C := le_max_left ..
  have hc' : |direction p b| ≤ C := le_max_right ..
  have h₁ : Level 0 (x/t) := by simpa using hl.div hlt
  have h₂ : Level 0 (x/u) := by simpa using hl.div hlu
  have h₃ : Level 0 (t/u) := by simpa using hlt.div hlu
  let y : finiteRing := ⟨x/t,h₁.unit.1⟩
  let z : finiteRing := ⟨x/u,h₂.unit.1⟩
  let r : finiteRing := ⟨t/u,h₃.unit.1⟩
  have hy' := normalized ha hc hx ht y rfl
  have hz' := normalized hb hc' hy hu z rfl
  have he : y*r = z := Subtype.ext (div_mul_div_cancel₀ hlt.ne)
  have he' : reduce y * reduce r = reduce z := by rw [← map_mul,he]
  have hr : Positive (primePlace p) C (reduce r) := by
    let L := direction p a * (-D) - direction p b * (-D)
    have hL : 0 < L := sub_pos.mpr (mul_lt_mul_of_neg_right hd (neg_neg_of_pos hD))
    refine ⟨L,L,hL,r,rfl,u,-D,direction p b*(-D),hlu,hu.good hb hc' hlu,?_⟩
    change Good _ _ (u*(t/u)) _ _ _
    rw [mul_div_cancel₀ _ hlu.ne,show direction p b * (-D) + L = direction p a * (-D) by
      unfold L; ring]
    exact ht.good ha hc hlt
  apply hr.transcendental ((abs_nonneg _).trans hc) (reduce_ne.mpr h₃)
  have hn : reduce y ≠ 0 := reduce_ne.mpr h₁
  have halg := hy'.inv.mul hz'
  rwa [← he',inv_mul_cancel_left₀ hn] at halg

theorem no_common_level (ha : 1 < a) (hb : 1 < b) (hd : direction p a ≠ direction p b)
    (hD : 0 < D) (hl : Level (-D) x) (hx : IsAlgebraic (fractions a) x)
    (hy : IsAlgebraic (fractions b) x) : False := by
  have ht := Raw.power (firstPower_mem ha hD)
  have hu := Raw.power (firstPower_mem hb hD)
  have hlt := cutoff_level ha hD
  have hlu := cutoff_level hb hD
  rcases hd.lt_or_gt with h|h
  · exact obstruction ha hb h hD hl hx hy ht hu hlt hlu
  · exact obstruction hb ha h hD hl hy hx hu ht hlu hlt

end TruthMines.DigitFields
