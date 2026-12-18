import TruthMines.SquarefulTriples.OddObstruction

/-!
# The complete factor at two

This is the case distinction in Lemma 2 of Browning and
Van Valckenborgh, *Sums of three squareful numbers*.
-/

noncomputable section

namespace SquarefulTriples.Form

variable {f : Form}

def rawTwo (f : Form) : ℝ :=
  if 2 ∣ f.a then if (f.b : ZMod 8) = f.c then 2 else 0
  else if 2 ∣ f.b then if (f.a : ZMod 8) = f.c then 2 else 0
  else if 2 ∣ f.c then if (f.a : ZMod 8) = -f.b then 2 else 0
  else 1

def sigmaTwo (f : Form) : ℝ := by
  classical
  exact if (¬2 ∣ f.weight) ∧ f.Obstruction then 0 else f.rawTwo

private lemma unit_iff {a : ZMod 8} {b : ℕ} (h : ¬2 ∣ b) :
    a * (b : ZMod 8) = 1 ↔ a = b := by
  have hb : IsUnit (b : ZMod 8) := (ZMod.isUnit_iff_coprime _ _).mpr
    ((Nat.prime_two.coprime_iff_not_dvd.mpr h).symm.pow_right 3)
  have he : (b : ZMod 8)*(b : ZMod 8) = 1 := (sq _).symm.trans (unit_sq_eight hb)
  exact ⟨fun ht => hb.mul_right_cancel (ht.trans he.symm),by rintro rfl; exact he⟩

private lemma other {a b : ℕ} (h : a.Coprime b) (ha : 2 ∣ a) : ¬2 ∣ b :=
  fun hb => Nat.Prime.not_coprime_iff_dvd.mpr ⟨2,Nat.prime_two,ha,hb⟩ h

lemma two_factor (h : f.Coprime) :
    f.parityFactor * twoCount f.a ((f.b:ℤ)*f.c) * twoCount f.b ((f.a:ℤ)*f.c) *
      twoCount f.c (-(f.a:ℤ)*f.b) = f.rawTwo := by
  unfold parityFactor twoCount rawTwo TruthMines.Core.NumberTheory.Campana.Form.weight
  simp only [Nat.prime_two.dvd_mul]
  push_cast
  by_cases ha : 2 ∣ f.a
  · have hb := other h.ab ha
    have hc := other h.ac ha
    simp [ha,hb,hc,unit_iff hc]
    split <;> norm_num
  by_cases hb : 2 ∣ f.b
  · have hc := other h.bc hb
    simp [ha,hb,hc,unit_iff hc]
    split <;> norm_num
  by_cases hc : 2 ∣ f.c
  · have he : -(f.a : ZMod 8)*f.b = 1 ↔ (f.a : ZMod 8) = -f.b :=
      (unit_iff hb).trans neg_eq_iff_eq_neg
    rw [neg_mul] at he
    simp [ha,hb,hc,he]
    split <;> norm_num
  simp [ha,hb,hc]

def oddCounts (f : Form) :=
  oddCount f.a ((f.b:ℤ)*f.c) * oddCount f.b ((f.a:ℤ)*f.c) *
    oddCount f.c (-(f.a:ℤ)*f.b)

lemma dyadic (hf : f.Reduced) (h : f.Coprime) :
    (Nat.card (Roots f.cube) : ℝ) * f.parityFactor = f.sigmaTwo * f.oddCounts := by
  unfold sigmaTwo
  split
  next hb => rw [no_roots h hb.1 hb.2,Nat.cast_zero,zero_mul,zero_mul]
  next =>
    have hu : ((f.b:ℤ)*f.c).natAbs.Coprime f.a := by
      simpa [Int.natAbs_mul] using Nat.coprime_mul_iff_left.mpr ⟨h.ab.symm,h.ac.symm⟩
    have hv : ((f.a:ℤ)*f.c).natAbs.Coprime f.b := by
      simpa [Int.natAbs_mul] using Nat.coprime_mul_iff_left.mpr ⟨h.ab,h.bc.symm⟩
    have hw : (-(f.a:ℤ)*f.b).natAbs.Coprime f.c := by
      simpa [Int.natAbs_mul] using Nat.coprime_mul_iff_left.mpr ⟨h.ac,h.bc⟩
    rw [card_roots h,Nat.cast_mul,Nat.cast_mul,rootCount_formula hf.1 hu,
      rootCount_formula hf.2.1 hv,rootCount_formula hf.2.2 hw,← two_factor h,oddCounts]
    ring

end SquarefulTriples.Form
