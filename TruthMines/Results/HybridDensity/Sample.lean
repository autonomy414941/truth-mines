module

public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.VerticalContourBounds
public import TruthMines.Results.HybridDensity.Reflection
public import TruthMines.Results.HybridDensity.Jensen

/-!
# Finite samples and simultaneous reflection
-/

@[expose] public noncomputable section

namespace TruthMines.Results.HybridDensity

open TruthMines.Core.NumberTheory.Analytic.DirichletAFE.Contour (line line_re line_im height_add)

open Complex Finset
open scoped ComplexConjugate

variable {d : ℕ} {F : Family d} {S : Finset Mark} {T σ α R B : ℝ}

/-- No separation condition is required. -/
structure Sample (F : Family d) (S : Finset Mark) (T σ : ℝ) : Prop where
  height : 2 ≤ T
  member : ∀ p ∈ S, p.1 ∈ F.twists
  budget : ∀ p ∈ S, (p.1.q : ℝ) * (1 + |ordinate p|) ≤ T
  strip : ∀ p ∈ S, σ ≤ abscissa p ∧ abscissa p ≤ 1
  index : ∀ p ∈ S, p.2.2 < analyticOrderNatAt (F.L p.1) p.2.1

theorem Sample.level_le (h : Sample F S T σ) (p : Mark) (hp : p ∈ S) : (p.1.q : ℝ) ≤ T :=
  (le_mul_of_one_le_right (by positivity) (by simp : 1 ≤ 1 + |ordinate p|)).trans (h.budget p hp)

theorem Sample.height_le (h : Sample F S T σ) (p : Mark) (hp : p ∈ S) : |ordinate p| ≤ T := by
  have hq : (1:ℝ) ≤ p.1.q := by exact_mod_cast p.1.pos
  exact (le_add_of_nonneg_left zero_le_one).trans
    ((le_mul_of_one_le_left (by positivity) hq).trans (h.budget p hp))

theorem Sample.shift_le (h : Sample F S T σ) (p : Mark) (hp : p ∈ S) (v : ℝ) :
    (p.1.q : ℝ) * (1 + |ordinate p + v|) ≤ T * (1 + |v|) := by
  refine (mul_le_mul_of_nonneg_left (height_add _ _) (by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.budget p hp) (by positivity)

def moment (F : Family d) (S : Finset Mark) (α v : ℝ) : ℝ :=
  ∑ p ∈ S, ‖F.L p.1 (line α (ordinate p + v))‖

def momentBound (F : Family d) (S : Finset Mark) (α B : ℝ) : Prop :=
  ∀ v : ℝ, moment F S α v ≤ B * (1 + |v|) ^ (2 * d)

theorem Sample.initial (h : Sample F S T σ) (hg : hasGrowth F B) (hB : 1 ≤ B)
    (hα : 1 / 2 < α) (hα' : α ≤ 7 / 8) :
    ∃ A : ℝ, 0 ≤ A ∧ momentBound F S α A := by
  have ht := h.height
  refine ⟨S.card * (B * T ^ (2 * d)), by positivity, ?_⟩
  intro v
  rw [mul_assoc, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun p hp => ?_
  refine (hg _ (h.member _ hp) _ (by rw [line_re]; linarith)
    (by rw [line_re]; linarith)).trans ?_
  rw [line_im, mul_assoc B, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (h.shift_le _ hp v) _)
    (by positivity)

def reflectPower (d : ℕ) (α : ℝ) : ℝ := (d : ℝ) * (α - 1 / 2)

theorem Sample.reflected_moment (h : Sample F S T σ) {a : ℝ} (hr : reflects F R a) (hR : 1 ≤ R)
    (ha : 1 / 2 < a) (hα : a ≤ α) (hα' : α ≤ 7 / 8) (hm : momentBound F S α B)
    (v t : ℝ) :
    (∑ p ∈ S, ‖F.L p.1 (line (1 - α) (ordinate p + v + t))‖) ≤
      (R * (T * (1 + |v|)) ^ reflectPower d α * (B * (1 + |v|) ^ (2 * d))) *
        (1 + |t|) ^ (3 * d) := by
  have ht := h.height
  have ha : 0 ≤ α - 1 / 2 := by linarith
  have he : 0 ≤ reflectPower d α := by unfold reflectPower; positivity
  have hed : reflectPower d α ≤ d := by
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  let C := R * (T * (1 + |v|)) ^ reflectPower d α * (1 + |t|) ^ d
  have hC : 0 ≤ C := by unfold C; positivity
  have hb (p : Mark) (hp : p ∈ S) :
      ‖F.L p.1 (line (1 - α) (ordinate p + v + t))‖ ≤
      C * ‖F.L p.1 (line α (ordinate p + (v + t)))‖ := by
    let s := line (1 - α) (ordinate p + v + t)
    have hs : 1 - conj s = line α (ordinate p + (v + t)) := by
      apply Complex.ext <;> simp [s]
      ring
    have hpw : (d : ℝ) * (1 / 2 - s.re) = reflectPower d α := by
      rw [reflectPower, show s.re = 1 - α from line_re _ _]; ring
    have hi : (p.1.q : ℝ) * (1 + |s.im|) ≤ T * (1 + |v|) * (1 + |t|) := by
      rw [show s.im = ordinate p + v + t from line_im _ _]
      refine (mul_le_mul_of_nonneg_left (height_add _ _) (by positivity)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h.shift_le _ hp v) (by positivity)
    refine (hr _ (h.member _ hp) s (by simp [s]; linarith) (by simp [s]; linarith)).trans ?_
    rw [hs, hpw]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    unfold C
    rw [mul_assoc R]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (Real.rpow_le_rpow (by positivity) hi he).trans ?_
    rw [Real.mul_rpow (by positivity) (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by simp) hed
  have hB : 0 ≤ B := by
    have h0 := hm 0
    simp only [abs_zero, add_zero, one_pow, mul_one] at h0
    exact (sum_nonneg (fun _ _ => norm_nonneg _)).trans h0
  refine (sum_le_sum hb).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (hm (v + t)) hC).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (height_add _ _) _) hB) hC).trans ?_
  rw [mul_pow, show 3 * d = d + 2 * d by omega, pow_add]
  unfold C
  exact le_of_eq (by ring)

variable {L : ℝ}

theorem momentBound.mono (h : momentBound F S α B) (h' : B ≤ L) :
    momentBound F S α L :=
  fun v => (h v).trans (mul_le_mul_of_nonneg_right h' (by positivity))

theorem momentBound.halve (hL : 0 ≤ L) (h0 : ∃ B : ℝ, 0 ≤ B ∧ momentBound F S α B)
    (h : ∀ B : ℝ, 0 ≤ B → momentBound F S α B → momentBound F S α (L + B / 2)) :
    momentBound F S α (2 * L) := by
  let U := {B : ℝ | 0 ≤ B ∧ momentBound F S α B}
  have hne : U.Nonempty := h0
  have hb : BddBelow U := ⟨0, fun _ h' => h'.1⟩
  have hl : 0 ≤ sInf U := le_csInf hne (fun _ h' => h'.1)
  have hm : momentBound F S α (sInf U) := by
    intro v
    have hp : 0 < (1 + |v|) ^ (2 * d) := by positivity
    rw [← div_le_iff₀ hp]
    exact le_csInf hne fun B hB => (div_le_iff₀ hp).mpr (hB.2 v)
  have hstep : L + sInf U / 2 ∈ U := ⟨by positivity, h _ hl hm⟩
  exact hm.mono (by linarith [csInf_le hb hstep])

open scoped Classical

def copies (F : Family d) (p : Twist × ℂ) : Finset Mark :=
  (range (analyticOrderNatAt (F.Λ p.1) p.2)).image (fun i => (p.1, p.2, i))

theorem mem_copies (F : Family d) (p : Twist × ℂ) (m : Mark) :
    m ∈ copies F p ↔ (m.1, m.2.1) = p ∧ m.2.2 < analyticOrderNatAt (F.Λ p.1) p.2 := by
  rcases m with ⟨x,z,i⟩
  rcases p with ⟨y,w⟩
  simp only [copies, mem_image, mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨n, hn, rfl, rfl, rfl⟩
    exact ⟨⟨rfl, rfl⟩, hn⟩
  · rintro ⟨⟨rfl, rfl⟩, hi⟩
    exact ⟨i, hi, rfl, rfl, rfl⟩

theorem count_copies (F : Family d) (Z : Finset (Twist × ℂ)) :
    (∑ p ∈ Z, (analyticOrderNatAt (F.Λ p.1) p.2 : ℝ)) =
      ((Z.biUnion (copies F)).card : ℝ) := by
  have hdis : (Z : Set (Twist × ℂ)).PairwiseDisjoint (copies F) := by
    intro p _ q _ hpq
    refine disjoint_left.mpr (fun m hp hq => hpq ?_)
    exact ((mem_copies F p m).mp hp).1.symm.trans ((mem_copies F q m).mp hq).1
  rw [card_biUnion hdis, Nat.cast_sum]
  refine sum_congr rfl fun p _ => ?_
  have hi : Function.Injective (fun i : ℕ => (p.1, p.2, i)) := by
    intro i j h
    exact congrArg (fun m : Mark => m.2.2) h
  rw [copies, card_image_of_injective _ hi, card_range]

end TruthMines.Results.HybridDensity
