import TruthMines.SquarefulTriples.Evaluation

/-!
# Four signed lifts of a positive squareful triple
-/

open Finset TruthMines.Core.NumberTheory ABC.Effective AbcCounting

noncomputable section

namespace SquarefulTriples

def signed (b : Bool) (x : ℕ) : ℤ := if b then -(x : ℤ) else x

lemma abs_signed (b : Bool) (x : ℕ) : (signed b x).natAbs = x := by
  cases b <;> simp [signed]

lemma signed_inj {x : ℕ} (h : 0 < x) {b c : Bool} (he : signed b x = signed c x) : b = c := by
  cases b <;> cases c <;> simp [signed] at he ⊢ <;> omega

lemma signed_abs (x : ℤ) : signed (decide (x < 0)) x.natAbs = x := by
  simp only [signed,decide_eq_true_eq]
  split <;> omega

abbrev Signs := Bool × Bool

def lift (t : RawTriple) (b : Signs) : Coord :=
  ⟨signed b.1 (root t.1),signed b.2 (root t.2.1),root t.2.2⟩

lemma eval_lift (t : RawTriple) (b : Signs) : (key t).eval (lift t b) = t := by
  simp only [Form.eval,key,lift,abs_signed,Int.natAbs_natCast,split]

lemma root_dvd (n : ℕ) : root n ∣ n :=
  (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) (part n)).trans (dvd_of_eq (split n))

variable {t : RawTriple} {f : Form} {X : ℝ} {p : Coord}

lemma lift_primitive (ht : Admissible t) (b : Signs) : (lift t b).content = 1 := by
  let d := (lift t b).content
  obtain ⟨h₁,h₂,_⟩ := Coord.content_dvd (lift t b)
  rw [Int.natCast_dvd] at h₁ h₂
  simp only [lift,abs_signed] at h₁ h₂
  have hd : Nat.Coprime d d := Nat.Coprime.of_dvd
    (h₁.trans (root_dvd t.1)) (h₂.trans (root_dvd t.2.1)) ht.2.2.2
  exact hd.eq_one_of_dvd dvd_rfl

lemma lift_valid (ht : Good t) (b : Signs) : (key t).Valid (lift t b) := by
  obtain ⟨ha,hx,hy,hz⟩ := ht
  have hc := sum_pos ha
  refine ⟨Form.eqn_eval.mp ?_,(by exact_mod_cast root_pos hc : (0 : ℤ) < root t.2.2),
    lift_primitive ha b,?_⟩
  · rw [eval_lift]
    exact ha.2.2.1
  · simp only [Form.divisible,Int.natCast_dvd,lift,abs_signed,key,Int.natAbs_natCast]
    exact ⟨part_dvd_root ha.1 hx,part_dvd_root ha.2.1 hy,part_dvd_root hc hz⟩

lemma lift_mem (h : t ∈ f.fiber (X^4)) (b : Signs) : lift t b ∈ f.points X := by
  obtain ⟨ht,hh,rfl⟩ := Form.mem_fiber.mp h
  rw [Form.mem_points,← Form.height_eval,eval_lift]
  exact ⟨lift_valid ht b,hh⟩

lemma lift_eval (hf : f.Reduced) (hz : 0 < p.z) (hx : p.x ≠ 0) (hy : p.y ≠ 0) :
    lift (f.eval p) (decide (p.x < 0),decide (p.y < 0)) = p := by
  unfold lift Form.eval
  simp only [(identify hf.1 (Int.natAbs_pos.mpr hx) rfl).2,
    (identify hf.2.1 (Int.natAbs_pos.mpr hy) rfl).2,
    (identify hf.2.2 (Int.natAbs_pos.mpr hz.ne') rfl).2,
    signed_abs,Int.natAbs_of_nonneg hz.le]

end SquarefulTriples
