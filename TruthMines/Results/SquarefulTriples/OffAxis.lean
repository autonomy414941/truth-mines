module

public import TruthMines.Results.SquarefulTriples.RawRadical
public import TruthMines.Results.SquarefulTriples.ConicScale
public import TruthMines.Results.SquarefulTriples.Evaluation

/-!
# Off-axis conics with a small integral point

A conic without coordinate points gives a positive primitive ABC triple
of controlled radical and height. The label is exactly the squarefree
part of the triple, so the passage to triples is injective on labels.
-/

open Finset TruthMines.Core.NumberTheory ABC.Effective TruthMines.Core.NumberTheory.AbcCounting Real

@[expose] public noncomputable section

namespace SquarefulTriples.Form

variable {f : Form} {R D : ℝ}

def OffAxis (f : Form) := ¬ (f.b = 1 ∧ f.c = 1) ∧ ¬ (f.a = 1 ∧ f.c = 1)

private lemma axis {a b x y : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (hc : a.Coprime b) (hy : 0 < y) (he : a^3*x^2 = b^3*y^2) :
    a = 1 ∧ b = 1 := by
  have ha' := Nat.pos_of_ne_zero ha.ne_zero
  have hb' := Nat.pos_of_ne_zero hb.ne_zero
  have hx : 0 < x := by
    by_contra! h
    have := Nat.mul_pos (pow_pos hb' 3) (pow_pos hy 2)
    rw [Nat.eq_zero_of_le_zero h] at he
    simp at he
    omega
  have he₁ := (identify ha (Nat.mul_pos ha' hx) (n := b^3*y^2)
    (by rw [← he]; ring)).1
  have he₂ := (identify hb (Nat.mul_pos hb' hy) (n := b^3*y^2) (by ring)).1
  have he₃ := he₁.symm.trans he₂
  exact ⟨hc.eq_one_of_dvd (dvd_of_eq he₃),hc.symm.eq_one_of_dvd (dvd_of_eq he₃.symm)⟩

lemma OffAxis.positive (ho : f.OffAxis) (hf : f.Reduced) (hc : f.Coprime)
    {p : Coord} (he : f.cube.value p = 0) (hz : 0 < p.z) :
    0 < p.x.natAbs ∧ 0 < p.y.natAbs := by
  have hs : f.a^3*p.x.natAbs^2 + f.b^3*p.y.natAbs^2 = f.c^3*p.z.natAbs^2 :=
    eqn_eval.mpr he
  have hp := Int.natAbs_pos.mpr hz.ne'
  constructor
  · apply Nat.pos_of_ne_zero
    intro hx
    apply ho.1
    apply axis hf.2.1 hf.2.2 hc.bc (x := p.y.natAbs) hp
    simpa [hx] using hs
  · apply Nat.pos_of_ne_zero
    intro hy
    apply ho.2
    apply axis hf.1 hf.2.2 hc.ac (x := p.x.natAbs) hp
    simpa [hy] using hs

theorem OffAxis.reduction (ho : f.OffAxis) (hf : f.Reduced) (hc : f.Coprime)
    (hm : ¬ f.Minimum R) (hD : 0 < D) (hw : D ≤ f.weight) :
    ∃ t : RawTriple, key t = f ∧ Admissible t ∧ (t.2.2 : ℝ) ≤ R^4 ∧
      (rad t : ℝ) ≤ R^2 / √D * t.2.2 := by
  unfold Minimum at hm
  push Not at hm
  obtain ⟨p,hp,hz,hH⟩ := hm
  obtain ⟨hx,hy⟩ := ho.positive hf hc hp hz
  have hz' := Int.natAbs_pos.mpr hz.ne'
  obtain ⟨g,t,hg,ht,ha,hb,hc'⟩ := divide_pair
    (Nat.mul_pos (pow_pos f.ha 3) (pow_pos hx 2))
    (Nat.mul_pos (pow_pos f.hb 3) (pow_pos hy 2))
  have hs : f.a^3*p.x.natAbs^2 + f.b^3*p.y.natAbs^2 = f.c^3*p.z.natAbs^2 :=
    eqn_eval.mpr hp
  rw [hs] at hc'
  have hg' := square_content hc hg ht hx hy hz' ha hb hc'
  have hi : ((root g)^2*t.2.2 : ℕ) = (f.cube.eval p).2.2 := by rw [hg']; exact hc'
  have hh : (((root g)^2*t.2.2 : ℕ) : ℝ) ≤ R^4 := by rw [hi,height_eval]; exact hH.le
  rw [← hg'] at ha hb hc'
  have hr := root_pos hg
  obtain ⟨ka,da⟩ := factor_after_division hr ht.1 hf.1 hx ha
  obtain ⟨kb,db⟩ := factor_after_division hr ht.2.1 hf.2.1 hy hb
  obtain ⟨kc,dc⟩ := factor_after_division hr (sum_pos ht) hf.2.2 hz' hc'
  have hk : key t = f := Form.ext ka kb kc
  refine ⟨t,hk,ht,?_,?_⟩
  · exact le_trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (pow_pos hr 2))) hh
  rw [div_mul_eq_mul_div,le_div_iff₀ (Real.sqrt_pos_of_pos hD)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hD.le,mul_pow,← pow_mul]
  rw [← hk] at hw
  calc
    _ ≤ ((key t).weight : ℝ) * (rad t : ℝ)^2 := by rw [mul_comm]; gcongr
    _ ≤ (((root g)^2*t.2.2 : ℕ) : ℝ) * (t.2.2 : ℝ)^2 := by
      exact_mod_cast raw_weight hr ht da db dc
    _ ≤ _ := mul_le_mul_of_nonneg_right hh (sq_nonneg _)

end SquarefulTriples.Form
