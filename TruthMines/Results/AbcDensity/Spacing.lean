module

public import TruthMines.Results.AbcDensity.Rectangle

/-!
# Spacing in the congruence lattice

For a nonzero lattice vector, either one coordinate vanishes and the
two remaining divisibilities give spacing directly, or abc applied after
division by the gcd supplies the spacing. The square of the height is
then at least the index divided by its radical and a small height loss.
-/

@[expose] public section

open Filter Real TruthMines.Core.NumberTheory.AbcCounting TruthMines.Core.NumberTheory

noncomputable section

namespace TruthMines.Results.AbcDensity

def Lower (ε C : ℝ) : Prop :=
  ∀ X : ℝ, 1 ≤ X → ∀ u : Signed, Primitive u → (peak u : ℝ) ≤ X →
    (peak u : ℝ) ≤ C * X^ε * productRad u

lemma lower_of_signed {ε : ℝ} (h : SignedBound ε) : ∃ C, 0 < C ∧ Lower ε C := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  intro X hx u hu hh
  have hp := peak_pos hu.1
  have hr : 0 < productRad u := by unfold productRad; rw [ABC.radical_eq]; exact Nat.radical_pos _
  have hp' : (0:ℝ) < peak u := by positivity
  have he := h X ((productRad u:ℝ)/peak u) hx (by positivity) {u} (by
    intro v hv
    obtain rfl := Finset.mem_singleton.mp hv
    exact ⟨hu,hh,(div_mul_cancel₀ _ hp'.ne').symm.le⟩)
  rw [Finset.card_singleton, Nat.cast_one, ← mul_div_assoc, le_div_iff₀ hp', one_mul] at he
  exact he

def triple (u : Point) : Signed := (u.1,u.2,-(u.1+u.2))

lemma peak_triple (u : Point) : peak (triple u) ≤ 2 * height u := by
  simp only [peak,triple,Int.natAbs_neg,two_mul]
  have ha : u.1.natAbs ≤ height u := le_max_left ..
  have hb : u.2.natAbs ≤ height u := le_max_right ..
  exact max_le (ha.trans (Nat.le_add_right ..)) (max_le (hb.trans (Nat.le_add_right ..))
    ((Int.natAbs_add_le ..).trans (Nat.add_le_add ha hb)))

namespace Level

def radical (M : Level) := ABC.radical M.a * ABC.radical M.b * ABC.radical M.c

def Divides (M : Level) (u : Signed) : Prop :=
  M.a ∣ u.1.natAbs ∧ M.b ∣ u.2.1.natAbs ∧ M.c ∣ u.2.2.natAbs

variable {M : Level} {u : Point} {g : ℕ} {w : Signed} {ε C X : ℝ}

lemma On.divides (h : M.On u) : M.Divides (triple u) :=
  ⟨Int.natCast_dvd.mp h.1, Int.natCast_dvd.mp h.2.1, Int.natCast_dvd.mp h.2.2⟩

private lemma rad_loss (h : M.Divides (dilate g w)) (hg : 0 < g) (hw : Solution w) :
    productRad w * M.index ≤ M.radical * Nat.gcd g M.index * peak w ^ 3 := by
  obtain ⟨ha,hb,hc⟩ := h
  simp only [dilate, Int.natAbs_mul, Int.natAbs_natCast] at ha hb hc
  obtain ⟨h₁,h₂,h₃⟩ := magnitude_pos hw
  have pa := radical_after_division hg h₁ ha le_rfl
  have pb := radical_after_division hg h₂ hb le_rfl
  have pc := radical_after_division hg h₃ hc le_rfl
  have hp : productRad w ≤
      ABC.radical w.1.natAbs * ABC.radical w.2.1.natAbs * ABC.radical w.2.2.natAbs := by
    exact_mod_cast productRad_le w
  have hp' : w.1.natAbs * w.2.1.natAbs * w.2.2.natAbs ≤ peak w ^ 3 := by
    rw [pow_succ, sq]
    exact Nat.mul_le_mul (Nat.mul_le_mul (le_max_left _ _)
      (le_max_of_le_right (le_max_left _ _))) (le_max_of_le_right (le_max_right _ _))
  apply (Nat.mul_le_mul_right M.index hp).trans
  apply le_trans _ (Nat.mul_le_mul_left _ hp')
  rw [radical, index, (M.ca.symm.mul_left M.bc).gcd_mul, M.ab.gcd_mul]
  convert Nat.mul_le_mul (Nat.mul_le_mul pa pb) pc using 1 <;> ring

private lemma loss (h : M.Divides (dilate g w)) (hg : 0 < g) (hw : Solution w) :
    productRad w * M.index ≤ M.radical * peak (dilate g w) ^ 2 * peak w := by
  rw [peak_dilate]
  apply (rad_loss h hg hw).trans
  have hd := (Nat.gcd_le_left M.index hg).trans (Nat.le_mul_of_pos_right g hg)
  convert Nat.mul_le_mul_right (peak w ^ 3) (Nat.mul_le_mul_left M.radical hd) using 1
  ring

lemma spacing (h : M.Divides w) (hw : Solution w) (hx : 1 ≤ X) (hh : (peak w:ℝ) ≤ X)
    (hC : 0 < C) (hl : Lower ε C) :
    (M.index:ℝ) ≤ C * X^ε * M.radical * (peak w:ℝ)^2 := by
  let v := reduce (common w) w
  have hv : Primitive v := primitive_reduce hw
  have hg := common_pos hw
  have he : dilate (common w) v = w := recover hw
  have hm := loss (M := M) (by rwa [he]) hg hv.1
  rw [he] at hm
  have hm' : (productRad v:ℝ) * M.index ≤ M.radical * (peak w:ℝ)^2 * peak v := by
    exact_mod_cast hm
  have hs : peak v ≤ peak w := (Nat.le_mul_of_pos_left _ hg).trans_eq
    ((peak_dilate (common w) v).symm.trans (congrArg peak he))
  have hb := hl X hx v hv ((Nat.cast_le.mpr hs).trans hh)
  have hp := peak_pos hv.1
  have hp' := zero_lt_one.trans_le hx
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < peak v by positivity)
  calc
    _ ≤ M.index * (C * X^ε * productRad v) := by gcongr
    _ = C * X^ε * ((productRad v:ℝ) * M.index) := by ring
    _ ≤ C * X^ε * (M.radical * (peak w:ℝ)^2 * peak v) := by gcongr
    _ = _ := by ring

/-- On one of the three coordinate lines a complementary pair of levels
divides a nonzero coordinate. -/
lemma on_line (h : M.On u) (hp : 0 < height u) (hs : ¬ Solution (triple u)) :
    M.index ≤ M.a * height u ∨ M.index ≤ M.b * height u ∨ M.index ≤ M.c * height u := by
  obtain ⟨ha,hb,hc⟩ := h
  simp only [Solution, triple, add_neg_cancel, true_and, ne_eq, neg_eq_zero,
    not_and_or, not_not] at hs
  rcases hs with hx | hy | hz
  · have hh : height u = u.2.natAbs := by simp [height,hx]
    rw [hx,zero_add] at hc
    have hd := M.bc.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp hb)
      (Int.natCast_dvd.mp (dvd_neg.mp hc))
    left
    rw [index,mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.le_of_dvd hp (hh.symm ▸ hd))
  · have hh : height u = u.1.natAbs := by simp [height,hy]
    rw [hy,add_zero] at hc
    have hd := M.ca.symm.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp ha)
      (Int.natCast_dvd.mp (dvd_neg.mp hc))
    right; left
    rw [index,mul_comm M.a, mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.le_of_dvd hp (hh.symm ▸ hd))
  · have he := eq_neg_of_add_eq_zero_right hz
    have hh : height u = u.1.natAbs := by simp [height,he]
    rw [he] at hb
    have hd := M.ab.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp ha)
      (Int.natCast_dvd.mp (dvd_neg.mp hb))
    right; right
    rw [index,mul_comm _ M.c]
    exact Nat.mul_le_mul_left _ (Nat.le_of_dvd hp (hh.symm ▸ hd))

end Level
end TruthMines.Results.AbcDensity
