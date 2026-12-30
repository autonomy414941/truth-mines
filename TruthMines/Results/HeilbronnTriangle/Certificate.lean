module

public import TruthMines.Core.Verification.IntervalBnB
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Beyleveld's fourteen points

Write `u = 2a`. Chappell's coordinates multiplied by 140 have integer
coefficients in the power basis `1, u, u²`, with `u³ = 3u² + 6u − 1`.
The bisection certificate first excludes intervals incompatible with that
equation, then checks the reduced determinants throughout a surviving interval.
-/

public section

set_option autoImplicit false

namespace TruthMines.Results.HeilbronnTriangle

open TruthMines.Core.Verification.IntervalBnB

private structure Quad where
  c : ℤ
  l : ℤ
  q : ℤ
  deriving DecidableEq

private def Quad.eval (p : Quad) (u : ℝ) : ℝ :=
  p.c + p.l * u + p.q * u^2

private def Quad.sub (p r : Quad) : Quad :=
  ⟨p.c - r.c, p.l - r.l, p.q - r.q⟩

private def Quad.neg (p : Quad) : Quad := ⟨-p.c, -p.l, -p.q⟩

/-- Multiplication reduced by the monic cubic. -/
private def Quad.mul (p r : Quad) : Quad :=
  let high := p.q * r.q
  let mid := p.q * r.l + p.l * r.q + 3 * high
  ⟨p.c * r.c - mid,
   p.l * r.c + p.c * r.l - high + 6 * mid,
   p.q * r.c + p.l * r.l + p.c * r.q + 6 * high + 3 * mid⟩

private theorem eval_sub (p r : Quad) (u : ℝ) :
    (p.sub r).eval u = p.eval u - r.eval u := by
  simp [Quad.eval, Quad.sub]
  ring

private theorem eval_neg (p : Quad) (u : ℝ) :
    p.neg.eval u = -p.eval u := by
  simp [Quad.eval, Quad.neg]
  ring

private theorem eval_mul (p r : Quad) (u : ℝ) (hu : u^3 - 3*u^2 - 6*u + 1 = 0) :
    (p.mul r).eval u = p.eval u * r.eval u := by
  simp only [Quad.eval, Quad.mul]
  push_cast
  linear_combination -((p.q : ℝ) * r.q * u + p.q * r.l + p.l * r.q + 3 * p.q * r.q) * hu

/-- Chappell's exact coordinates, scaled by 140. -/
private def coordinates : Fin 14 → Quad × Quad := ![
  (⟨0,70,0⟩, ⟨0,0,0⟩),         (⟨140,-70,0⟩, ⟨140,0,0⟩),
  (⟨140,-70,0⟩, ⟨0,0,0⟩),      (⟨0,70,0⟩, ⟨140,0,0⟩),
  (⟨0,0,0⟩, ⟨28,-14,14⟩),      (⟨140,0,0⟩, ⟨112,14,-14⟩),
  (⟨140,0,0⟩, ⟨28,-14,14⟩),    (⟨0,0,0⟩, ⟨112,14,-14⟩),
  (⟨50,-60,10⟩, ⟨36,52,38⟩),   (⟨90,60,-10⟩, ⟨104,-52,-38⟩),
  (⟨90,60,-10⟩, ⟨36,52,38⟩),   (⟨50,-60,10⟩, ⟨104,-52,-38⟩),
  (⟨70,0,0⟩, ⟨14,28,42⟩),      (⟨70,0,0⟩, ⟨126,-28,-42⟩)]

noncomputable def point (a : ℝ) (i : Fin 14) : ℝ × ℝ :=
  ((coordinates i).1.eval (2*a) / 140, (coordinates i).2.eval (2*a) / 140)

@[expose] noncomputable def det (p q r : ℝ × ℝ) : ℝ :=
  (q.1 - p.1) * (r.2 - p.2) - (r.1 - p.1) * (q.2 - p.2)

@[expose] noncomputable def target (a : ℝ) : ℝ := (1 - 6*a - 8*a^2) / 20

private def reducedDet (i j k : Fin 14) : Quad :=
  let (x, y) := coordinates i
  let (v, w) := coordinates j
  let (s, t) := coordinates k
  ((v.sub x).mul (t.sub y)).sub ((s.sub x).mul (w.sub y))

private theorem eval_det (a : ℝ) (hp : 8*a^3 - 12*a^2 - 12*a + 1 = 0) (i j k : Fin 14) :
    (reducedDet i j k).eval (2*a) = 19600 * det (point a i) (point a j) (point a k) := by
  have hu : (2*a)^3 - 3*(2*a)^2 - 6*(2*a) + 1 = 0 := by linarith only [hp]
  simp only [reducedDet, eval_sub, eval_mul _ _ _ hu, point, det]
  ring

private def threshold : Quad := ⟨1960, -5880, -3920⟩

private theorem eval_threshold (a : ℝ) : threshold.eval (2*a) = 39200 * target a := by
  norm_num [Quad.eval, threshold, target]
  ring

private def Quad.enclose (p : Quad) (I : Interval) : Interval :=
  ((Interval.point p.c).add ((Interval.point p.l).mul I)).add ((Interval.point p.q).mul I.sq)

private theorem Quad.contains_eval (p : Quad) {I : Interval} {u : ℝ} (h : I.Contains u) :
    (p.enclose I).Contains (p.eval u) := by
  unfold Quad.enclose Quad.eval
  simpa using Interval.contains_add
    (Interval.contains_add (Interval.contains_point (p.c : ℚ))
      (Interval.contains_mul (Interval.contains_point (p.l : ℚ)) h))
    (Interval.contains_mul (Interval.contains_point (p.q : ℚ)) (Interval.contains_sq h))

private def cubicRange (I : Interval) : Interval :=
  (I.sq.mul I).add ((⟨1, -6, -3⟩ : Quad).enclose I)

private theorem cubic_mem {I : Interval} {u : ℝ} (h : I.Contains u) :
    (cubicRange I).Contains (u^3 - 3*u^2 - 6*u + 1) := by
  have h' := Interval.contains_add (Interval.contains_mul (Interval.contains_sq h) h)
    ((⟨1, -6, -3⟩ : Quad).contains_eval h)
  unfold cubicRange
  convert h' using 1
  norm_num [Quad.eval]
  ring

private def rootBox : Box Unit := fun _ => ⟨7/50, 8/50⟩

/-- The cubic is positive on the first two leaves. The last leaf covers `31/200 ≤ u ≤ 4/25`. -/
private def branches : Tree Unit Bool :=
  .split () (.leaf false) (.split () (.leaf false) (.leaf true))

private def leafCheck (p : Quad) (B : Box Unit) (compare : Bool) : Bool :=
  let I := B ()
  if compare then decide (0 < (p.enclose I).lo) else decide (0 < (cubicRange I).lo)

private theorem pos_of_tree (p : Quad) (a : ℝ)
    (ha : 7/100 ≤ a ∧ a ≤ 8/100) (hp : 8*a^3 - 12*a^2 - 12*a + 1 = 0)
    (hc : branches.check (leafCheck p) rootBox = true) : 0 < p.eval (2*a) := by
  have hs := @Tree.sound Unit Bool _ (fun x => x () ^ 3 - 3 * x () ^ 2 - 6 * x () + 1 = 0 →
    0 < p.eval (x ())) (leafCheck p)
  have hleaf : ∀ B w, leafCheck p B w = true → ∀ x, B.Contains x →
      x () ^ 3 - 3 * x () ^ 2 - 6 * x () + 1 = 0 → 0 < p.eval (x ()) := by
    intro B w hw x hx hu
    cases w with
    | false =>
      have hpos : 0 < (cubicRange (B ())).lo := of_decide_eq_true hw
      have h := (cubic_mem (hx ())).1
      rw [hu] at h
      exact False.elim ((not_lt_of_ge h) (by exact_mod_cast hpos))
    | true =>
      have hpos : 0 < (p.enclose (B ())).lo := of_decide_eq_true hw
      exact (show (0:ℝ) < ((p.enclose (B ())).lo : ℝ) by exact_mod_cast hpos).trans_le
        (p.contains_eval (hx ())).1
  have hx : rootBox.Contains (fun _ => 2*a) := by
    intro i
    norm_num [rootBox, Interval.Contains]
    constructor <;> linarith [ha.1, ha.2]
  exact hs hleaf branches hc hx (by linarith only [hp])

private def zero : Quad := ⟨0,0,0⟩

private def nonnegCheck (p : Quad) : Bool :=
  decide (p = zero) || branches.check (leafCheck p) rootBox

private theorem zero_or_pos (p : Quad) (a : ℝ)
    (ha : 7/100 ≤ a ∧ a ≤ 8/100) (hp : 8*a^3 - 12*a^2 - 12*a + 1 = 0)
    (h : nonnegCheck p = true) : p = zero ∨ 0 < p.eval (2*a) := by
  rcases Bool.or_eq_true_iff.mp h with he | ht
  · exact Or.inl (of_decide_eq_true he)
  · exact Or.inr (pos_of_tree p a ha hp ht)

private theorem nonneg_of_check (p : Quad) (a : ℝ)
    (ha : 7/100 ≤ a ∧ a ≤ 8/100) (hp : 8*a^3 - 12*a^2 - 12*a + 1 = 0)
    (h : nonnegCheck p = true) : 0 ≤ p.eval (2*a) := by
  rcases zero_or_pos p a ha hp h with rfl | hl
  · norm_num [zero, Quad.eval]
  · exact hl.le

private def axisCheck (p : Quad) : Bool := nonnegCheck p && nonnegCheck ((⟨140,0,0⟩ : Quad).sub p)

private theorem point_checks : ∀ i : Fin 14,
    (axisCheck (coordinates i).1 && axisCheck (coordinates i).2) = true := by decide +kernel

theorem point_mem_square (a : ℝ) (ha : 7/100 ≤ a ∧ a ≤ 8/100)
    (hp : 8*a^3 - 12*a^2 - 12*a + 1 = 0) (i : Fin 14) :
    (point a i).1 ∈ Set.Icc 0 1 ∧ (point a i).2 ∈ Set.Icc 0 1 := by
  have axis (p : Quad) (h : axisCheck p = true) : p.eval (2*a) / 140 ∈ Set.Icc 0 1 := by
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
    have h1 := nonneg_of_check _ a ha hp hl
    have h2 := nonneg_of_check _ a ha hp hr
    rw [eval_sub] at h2
    have hc : (⟨140,0,0⟩ : Quad).eval (2*a) = 140 := by norm_num [Quad.eval]
    rw [hc] at h2
    constructor <;> linarith
  obtain ⟨hx, hy⟩ := Bool.and_eq_true_iff.mp (point_checks i)
  exact ⟨axis _ hx, axis _ hy⟩

private def detCheck (i j k : Fin 14) : Bool :=
  let d := reducedDet i j k
  nonnegCheck (d.sub threshold) || nonnegCheck (d.neg.sub threshold)

private theorem triangle_checks : ∀ i j k : Fin 14, i < j → j < k → detCheck i j k = true := by
  decide +kernel

theorem area_lower (a : ℝ) (ha : 7/100 ≤ a ∧ a ≤ 8/100)
    (hp : 8*a^3 - 12*a^2 - 12*a + 1 = 0)
    (i j k : Fin 14) (hij : i < j) (hjk : j < k) :
    target a ≤ |det (point a i) (point a j) (point a k)| / 2 := by
  have h := triangle_checks i j k hij hjk
  rcases Bool.or_eq_true_iff.mp h with h | h
  · have hd := nonneg_of_check _ a ha hp h
    rw [eval_sub, eval_det a hp, eval_threshold] at hd
    linarith [le_abs_self (det (point a i) (point a j) (point a k))]
  · have hd := nonneg_of_check _ a ha hp h
    rw [eval_sub, eval_neg, eval_det a hp, eval_threshold] at hd
    linarith [neg_le_abs (det (point a i) (point a j) (point a k))]

private def tight (i j k : Fin 14) : Bool :=
  let d := reducedDet i j k
  decide (d.sub threshold = zero) || decide (d.neg.sub threshold = zero)

private theorem target_nonneg (a : ℝ) (ha : 7/100 ≤ a ∧ a ≤ 8/100) : 0 ≤ target a := by
  unfold target
  nlinarith [ha.1, ha.2, mul_nonneg (sub_nonneg.mpr ha.2) (show 0 ≤ a + 8/100 by linarith [ha.1])]

private theorem tight_iff (a : ℝ) (ha : 7/100 ≤ a ∧ a ≤ 8/100)
    (hp : 8*a^3 - 12*a^2 - 12*a + 1 = 0)
    (i j k : Fin 14) (hij : i < j) (hjk : j < k) :
    tight i j k = true ↔ |det (point a i) (point a j) (point a k)| / 2 = target a := by
  let d := reducedDet i j k
  let D := det (point a i) (point a j) (point a k)
  have hd : (d.sub threshold).eval (2*a) = 19600 * D - 39200 * target a := by
    rw [eval_sub, eval_det a hp, eval_threshold]
  have hn : (d.neg.sub threshold).eval (2*a) = -(19600 * D) - 39200 * target a := by
    rw [eval_sub, eval_neg, eval_det a hp, eval_threshold]
  have hz : zero.eval (2*a) = 0 := by norm_num [Quad.eval, zero]
  have ht := target_nonneg a ha
  change (decide (d.sub threshold = zero) || decide (d.neg.sub threshold = zero)) = true ↔
    |D| / 2 = target a
  rw [Bool.or_eq_true_iff, decide_eq_true_eq, decide_eq_true_eq]
  constructor
  · rintro (h | h)
    · rw [h, hz] at hd
      rw [abs_of_nonneg (by linarith : 0 ≤ D)]
      linarith
    · rw [h, hz] at hn
      rw [abs_of_nonpos (by linarith : D ≤ 0)]
      linarith
  · intro h
    rcases Bool.or_eq_true_iff.mp (triangle_checks i j k hij hjk) with hcheck | hcheck
    · rcases zero_or_pos _ a ha hp hcheck with he | hpos
      · exact Or.inl he
      · rw [hd] at hpos
        linarith [le_abs_self D]
    · rcases zero_or_pos _ a ha hp hcheck with he | hpos
      · exact Or.inr he
      · rw [hn] at hpos
        linarith [neg_le_abs D]

/-- The index order counts each geometric triangle once. -/
@[expose] noncomputable def minimizingTriples (a : ℝ) : Finset (Fin 14 × Fin 14 × Fin 14) := by
  classical
  exact Finset.univ.filter fun (i,j,k) =>
    i < j ∧ j < k ∧ |det (point a i) (point a j) (point a k)| / 2 = target a

theorem minimizingTriples_card (a : ℝ) (ha : 7/100 ≤ a ∧ a ≤ 8/100)
    (hp : 8*a^3 - 12*a^2 - 12*a + 1 = 0) : (minimizingTriples a).card = 26 := by
  let cases := Finset.univ.filter fun (i,j,k) => i < j ∧ j < k ∧ tight i j k = true
  have hcases : minimizingTriples a = cases := by
    ext ⟨i,j,k⟩
    simp only [minimizingTriples, cases, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hij,hjk,h⟩ => ⟨hij,hjk,(tight_iff a ha hp i j k hij hjk).mpr h⟩,
      fun ⟨hij,hjk,h⟩ => ⟨hij,hjk,(tight_iff a ha hp i j k hij hjk).mp h⟩⟩
  rw [hcases]
  dsimp only [cases]
  decide +kernel

theorem area_attained (a : ℝ) (ha : 7/100 ≤ a ∧ a ≤ 8/100)
    (hp : 8*a^3 - 12*a^2 - 12*a + 1 = 0) :
    ∃ i j k : Fin 14, i < j ∧ j < k ∧ |det (point a i) (point a j) (point a k)| / 2 = target a := by
  exact ⟨0, 4, 7, by decide, by decide,
    (tight_iff a ha hp 0 4 7 (by decide) (by decide)).mp (by decide +kernel)⟩

end TruthMines.Results.HeilbronnTriangle
