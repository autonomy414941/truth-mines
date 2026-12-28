module

public import TruthMines.Results.PowerTwists.Labels
public import TruthMines.Results.PowerTwists.Slots

/-!
# The cost of a primitive rational argument

The natural homogeneous value times the denominator correction
represents the twist. For a monic polynomial the two factors are
coprime. Hence the full extraction from this product takes place
in the homogeneous value alone.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree
open scoped Classical Topology

noncomputable section

namespace PowerTwists

open RationalTwists

open IntegralTwists (free_ne_zero)

def magnitude (F : ℤ[X]) (p : Point) := (form F F.natDegree p).natAbs

variable {F : ℤ[X]} {m d : ℕ} {p : Point} {s : Fin m → ℕ}

lemma monic_coprime (hF : F.Monic) (hp : prim p) :
    (magnitude F p).Coprime p.2.natAbs := by
  apply Nat.coprime_of_dvd'
  intro q hq h₁ h₂
  have hb : (p.2 : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr
    (Int.natCast_dvd.mpr h₂)
  have he : (form F F.natDegree p : ZMod q) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (Int.natCast_dvd.mpr h₁)
  rw [cast_form,hb,bin_zero,coeff_natDegree,hF,Int.cast_one,one_mul,← Int.cast_pow,
    ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_dvd,Int.natAbs_pow] at he
  rw [← hp.2.gcd_eq_one]
  exact Nat.dvd_gcd (hq.dvd_of_dvd_pow he) h₂

lemma denominator_class (hp : prim p) (hs : ∀ i, 0 < s i) (hb : denom s = p.2.natAbs) :
    Related m |(ratPoly F).eval (ratio p)| (↑(magnitude F p * extra F.natDegree s)) := by
  obtain ⟨z,hz,he⟩ := complete_power F.natDegree hs
  rw [hb] at he
  have hu : (p.2.natAbs : ℚ)^F.natDegree * (extra F.natDegree s : ℚ) = (z:ℚ)^m := by
    exact_mod_cast he
  rw [Nat.cast_natAbs,Int.cast_abs] at hu
  apply Related.symm
  refine ⟨z,by positivity,?_⟩
  rw [Nat.cast_mul,magnitude,Nat.cast_natAbs,Int.cast_abs,form_eval le_rfl hp.1.ne',
    abs_mul,abs_pow,← hu]
  ring

/-- Extraction data at a primitive representative. The label is
the product of the two m-free factors. -/
structure Split (F : ℤ[X]) (p : Point) (s : Fin m → ℕ) (y l d : ℕ) : Prop where
  primitive : prim p
  positive : ∀ i, 0 < s i
  den : denom s = p.2.natAbs
  root : 0 < y
  part : 0 < l
  value : magnitude F p = l*y^m
  label : d = l*extra F.natDegree s

theorem choose_split (hm : 0 < m) (hF : F.Monic) (hd : Free m d)
    (h : represents F m d p) : ∃ (s : Fin m → ℕ) (y l : ℕ), Split F p s y l d := by
  obtain ⟨hp,hr⟩ := h
  obtain ⟨s,hs,hb,hw⟩ := decompose hm F.natDegree (Int.natAbs_ne_zero.mpr hp.1.ne')
  have hh := hr.symm.trans (denominator_class hp hs hb)
  have ha : magnitude F p ≠ 0 := by
    intro he
    obtain ⟨t,_,ht⟩ := hh
    simp [he,free_ne_zero hd] at ht
  obtain ⟨l,y,hl,hy,he⟩ := factor_out hm ha
  have hc : l.Coprime (extra F.natDegree s) := by
    have hu := extra_dvd F.natDegree s
    rw [hb] at hu
    exact Nat.Coprime.of_dvd_right hu ((Nat.Coprime.of_dvd_left (show l ∣ magnitude F p
      from ⟨_,he⟩) (monic_coprime hF hp)).pow_right _)
  refine ⟨s,y,l,hp,hs,hb,hy,Nat.pos_of_ne_zero (free_ne_zero hl),he,
    unique_label hd (free_mul hl hw hc) (hh.trans ?_)⟩
  exact related_nat hy (by rw [he]; ring)

lemma small_value {D : ℝ} (hm : 0 < m) (hp : prim p) (hs : ∀ i, 0 < s i)
    (hb : denom s = p.2.natAbs) (ha : magnitude F p ≠ 0)
    (h : (magnitude F p : ℝ) * extra F.natDegree s ≤ D) :
    ∃ d ∈ labels F m D, represents F m d p := by
  have ht := extra_pos F.natDegree hs
  obtain ⟨d,y,hd,hy,he⟩ := factor_out hm (show magnitude F p * extra F.natDegree s ≠ 0
    from mul_ne_zero ha ht.ne')
  have hr : represents F m d p := ⟨hp,(denominator_class hp hs hb).trans (related_nat hy he)⟩
  refine ⟨d,mem_labels.mpr ⟨?_,hd,p,hr⟩,hr⟩
  rw [← Nat.cast_mul] at h
  exact (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero ha) ht)
    ⟨_,he⟩)).trans h

end PowerTwists
