module

public import TruthMines.Results.FiveBody.SampleEnvelope

/-!
# Negative binding of the binary at a fast unit-size entry
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open PhaseChange

def otherPotential (m : Masses) (d : ℝ) :=
  let v (a b : ℝ) := a*b/d
  let a := m.pair.a
  let b := m.pair.b
  let c := m.third
  let l := m.outer.a
  let r := m.outer.b
  v a c + v b c + v a l + v b l + v c l + v a r + v b r + v c r + v l r

lemma other_lower {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (x y : PairPhase) (h : d ≤ ‖y.1-x.1‖) : -(a*b/d) ≤ potentialTerm a b x y := by
  rw [potentialTerm,newton,mul_neg,← mul_div_assoc,mul_one,neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (mul_pos ha hb).le hd h

variable {X : System} {m : Masses} {d Q : ℝ}

lemma unit_length {t : ℝ} (_hd : 0 < d) (he : (4*m.pair.μ+m.triple.μ)*(4*d)^2 ≤ 1)
    (hc : X.Closest m t) (hs : 1 ≤ X.size m t) : 4*d ≤ ‖(X.y m).q t‖ := by
  have ha := m.pair.μ_pos
  have hb := m.triple.μ_pos
  have hh := one_le_pow₀ (n := 2) hs
  rw [System.square_size,System.sizeSq] at hh
  have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (closest_span hc) 2) ha.le
  apply le_of_sq_le_sq _ (norm_nonneg _)
  apply le_of_mul_le_mul_left _ (show 0 < 4*m.pair.μ+m.triple.μ by positivity)
  linarith only [hu,hh,he]

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {t T A B U E C F K v k : ℝ}

set_option maxHeartbeats 600000 in
lemma slab_potential (hd : 0 < d) (hq : d ≤ Q/2)
    (hi : (labeled q u p).Isolated (labelMasses M hm p) Q t)
    (hc : (labeled q u p).Closest (labelMasses M hm p) t)
    (hy : 4*d ≤ ‖((labeled q u p).y (labelMasses M hm p)).q t‖) :
    let m := labelMasses M hm p
    m.pair.a*m.pair.b*newton ((labeled q u p).x.q t) - otherPotential m d ≤
      potential M (q t) := by
  let m := labelMasses M hm p
  let z := pack p (q t,u t)
  let a := z.1.1
  let b := z.1.2
  let c := z.2.1
  let l := z.2.2.1
  let r := z.2.2.2
  have hh : d ≤ ‖(q t (p 4)) - (q t (p 3))‖ :=
    (hq.trans (half_le_self hi.positive.le)).trans (le_min_iff.mp hi.gap).1
  rw [← potential_eq hm p (q t,u t)]
  change potentialTerm m.pair.a m.pair.b a b - otherPotential m d ≤
    tenTerms m ((a,b),c,l,r)
  simp only [tenTerms,otherPotential]
  have hx : d ≤ ‖((labeled q u p).y (labelMasses M hm p)).q t‖/2 := by linarith
  linarith only [
    other_lower m.pair.ha m.positive hd a c (hx.trans hc.sides.1),
    other_lower m.pair.hb m.positive hd b c (hx.trans hc.sides.2),
    other_lower m.pair.ha m.outer.ha hd a l (hq.trans (hi.between 0 0)),
    other_lower m.pair.hb m.outer.ha hd b l (hq.trans (hi.between 1 0)),
    other_lower m.positive m.outer.ha hd c l (hq.trans (hi.between 2 0)),
    other_lower m.pair.ha m.outer.hb hd a r (hq.trans (hi.between 0 1)),
    other_lower m.pair.hb m.outer.hb hd b r (hq.trans (hi.between 1 1)),
    other_lower m.positive m.outer.hb hd c r (hq.trans (hi.between 2 1)),
    other_lower m.outer.ha m.outer.hb hd l r hh]

lemma entry_binding (hd : 0 < d) (hq : d ≤ Q/2)
    (hi : (labeled q u p).Isolated (labelMasses M hm p) Q t)
    (hc : (labeled q u p).Closest (labelMasses M hm p) t)
    (hy : 4*d ≤ ‖((labeled q u p).y (labelMasses M hm p)).q t‖)
    (he : |totalEnergy M (q t) (u t)| ≤ E)
    (hbig : let m := labelMasses M hm p
            2*m.triple.μ*(E+otherPotential m d+2*C) ≤ k^2)
    (hk : 0 ≤ k) (hw : k ≤ ‖(labeled q u p).momentum (labelMasses M hm p) t‖) :
    (labeled q u p).energy (labelMasses M hm p) t ≤ -(2*C) := by
  let X := labeled q u p
  let m := labelMasses M hm p
  have hh : E+otherPotential m d+2*C ≤ ‖X.momentum m t‖^2 / (2*m.triple.μ) :=
    (le_div_iff₀' (mul_pos (by norm_num) m.triple.μ_pos)).mpr
      (hbig.trans (pow_le_pow_left₀ hk hw 2))
  have hz : X.energy m t = ‖X.innerMomentum m t‖^2 / (2*m.pair.μ) +
      m.pair.a*m.pair.b*newton (X.x.q t) :=
    (m.pair.relative_energy (X.first.q t,X.first.u t) (X.second.q t,X.second.u t)).symm
  have hu := (abs_le.mp he).2
  unfold totalEnergy at hu
  change X.energy m t ≤ _
  rw [hz]
  linarith only [hh,hu,slab_potential hd hq hi hc hy,labeled_kinetic hm p q u t]

end TruthMines.FiveBody
