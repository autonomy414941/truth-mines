import TruthMines.SubcubicSynchronization.Game

/-!
# A cover by the fibers of the game

The slope of the expected utility with respect to the mass at a state
is its coverage by the fibers of the mixed reply. At an optimum the
coverage is at most one everywhere, with equality at every occupied state.
The loss upon transporting the row splits into two nonnegative parts,
the uncovered mass and a sum of tangent gaps.
-/

open Finset TruthMines.CernyCubicResetBound

namespace TruthMines.SubcubicSynchronization.Game

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α} {c : ℝ}

/-- Weight per unit of probability of the reply, for one output. -/
noncomputable def slope (b : ℝ) : ℝ := 100 * ((1+b)^2)⁻¹

/-- Total weight of the fibers containing `x`. -/
noncomputable def cover (D : Game A c) (x : Q) : ℝ :=
  ∑ i, D.weight i * slope (push A D.mass (D.word i) (A.eval x (D.word i)))

/-- Total weighted discrepancy under the mixed reply. -/
noncomputable def energy (D : Game A c) (q : Q → ℝ) : ℝ :=
  ∑ i, D.weight i * (100 * ∑ j, gap (push A q (D.word i) j) (push A D.mass (D.word i) j))

lemma cover_nonneg (D : Game A c) (x : Q) : 0 ≤ D.cover x :=
  sum_nonneg fun i _ => mul_nonneg (D.positive i) (by unfold slope; positivity)

lemma energy_nonneg (D : Game A c) {q : Q → ℝ} (hq : ∀ x, 0 ≤ q x) :
    0 ≤ D.energy q := by
  refine sum_nonneg fun i _ => mul_nonneg (D.positive i) (mul_nonneg (by norm_num) ?_)
  exact sum_nonneg fun j _ => gap_nonneg (push_nonneg hq A _ j)

private lemma regroup (A : Automaton Q α) (q : Q → ℝ) (w : List α) (g : Q → ℝ) :
    (∑ j, push A q w j * g j) = ∑ x, q x * g (A.eval x w) := by
  simp only [push, Finset.sum_mul]
  rw [sum_comm]
  simp [ite_mul]

private lemma score_difference (D : Game A c) (w : List α) {q : Q → ℝ} (hq : ∀ x, 0 ≤ q x) :
    score A c q w - score A c D.mass w +
      100 * (∑ j, gap (push A q w j) (push A D.mass w j)) =
      ∑ x, (q x - D.mass x) * (slope (push A D.mass w (A.eval x w)) - 1) := by
  let g (j : Q) := slope (push A D.mass w j)
  have he (j) : 100 * gap (push A q w j) (push A D.mass w j) =
      100 * utility (push A D.mass w j) - 100 * utility (push A q w j) +
      (push A q w j * g j - push A D.mass w j * g j) := by
    rw [gap_identity (push_nonneg hq _ _ _) (push_nonneg D.nonneg _ _ _)]
    unfold g slope
    ring
  unfold score potential total
  simp only [Finset.mul_sum, he, mul_sub, mul_one, sub_mul, sum_add_distrib, sum_sub_distrib,
    regroup]
  unfold g
  ring

lemma difference (D : Game A c) {q : Q → ℝ} (hq : ∀ x, 0 ≤ q x) :
    D.expected q - D.expected D.mass + D.energy q =
      ∑ x, (q x - D.mass x) * (D.cover x - 1) := by
  unfold expected energy
  simp only [← sum_sub_distrib, ← sum_add_distrib, ← mul_sub, ← mul_add,
    D.score_difference _ hq]
  simp only [Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp only [mul_left_comm (D.weight _) (q x - D.mass x), ← Finset.mul_sum, mul_sub,
    mul_one, sum_sub_distrib, ← Finset.sum_mul, D.unit, one_mul, cover]

private lemma move (D : Game A c) (x : Q) (t : ℝ)
    (ht : 0 ≤ D.mass x + t) (ht' : t ≤ 1) :
    t * (D.cover x - 1) ≤ 100 * t^2 := by
  let q (y : Q) := D.mass y + if x = y then t else 0
  have hq (y : Q) : 0 ≤ q y := by
    by_cases h : x = y
    · subst y
      simpa [q] using ht
    · simpa [q,h] using D.nonneg y
  have hm : total q ≤ 100 * Fintype.card Q + 1 := by
    simpa [total,q,sum_add_distrib] using add_le_add D.size ht'
  have he := D.difference hq
  have hs : (∑ y, (q y - D.mass y) * (D.cover y - 1)) = t * (D.cover x - 1) := by
    simp [q,ite_mul]
  rw [hs] at he
  have h (w : List α) :
      ∑ j, gap (push A q w j) (push A D.mass w j) ≤ t^2 := by
    have ep (j) : push A q w j = push A D.mass w j + if A.eval x w = j then t else 0 := by
      unfold q
      rw [push_add]
      congr 1
      unfold push
      rw [sum_eq_single x]
      · simp
      · intro y _ hne
        simp [Ne.symm hne]
      · simp
    calc
      _ ≤ ∑ j : Q, if A.eval x w = j then t^2 else 0 := by
        refine sum_le_sum fun j _ => ?_
        have h1 : 1 ≤ (1 + push A q w j) * (1 + push A D.mass w j)^2 :=
          one_le_mul_of_one_le_of_one_le (by simpa using push_nonneg hq A w j)
            (one_le_pow₀ (by simpa using push_nonneg D.nonneg A w j))
        apply (div_le_self (sq_nonneg _) h1).trans
        rw [ep, add_sub_cancel_left]
        split <;> simp
      _ = _ := by simp
  have hb : D.energy q ≤ 100 * t^2 := by
    calc
      _ ≤ ∑ i, D.weight i * (100 * t^2) := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h _) (by norm_num)) (D.positive i)
      _ = _ := by rw [← Finset.sum_mul,D.unit,one_mul]
  linarith only [he,hb,D.maximum q hq hm]

lemma cover_le (D : Game A c) (x : Q) : D.cover x ≤ 1 := by
  by_contra! h
  let t := min 1 ((D.cover x - 1)/200)
  have ht : 0 < t := lt_min (by norm_num) (by linarith)
  have hi := D.move x t (add_nonneg (D.nonneg _) ht.le) (min_le_left _ _)
  have hl : 100 * t < D.cover x - 1 := by
    linarith only [min_le_right (1:ℝ) ((D.cover x-1)/200), ht]
  nlinarith only [hi,mul_lt_mul_of_pos_left hl ht]

lemma cover_eq (D : Game A c) {x : Q} (hx : 0 < D.mass x) : D.cover x = 1 := by
  refine le_antisymm (D.cover_le x) ?_
  by_contra! h
  let t := min (D.mass x) ((1 - D.cover x)/200)
  have ht : 0 < t := lt_min hx (by linarith)
  have he : t ≤ D.mass x := min_le_left _ _
  have hi := D.move x (-t) (by linarith only [he]) (by linarith only [ht])
  have hl : 100 * t < 1 - D.cover x := by
    linarith only [min_le_right (D.mass x) ((1-D.cover x)/200), ht]
  nlinarith only [hi,mul_lt_mul_of_pos_left hl ht]


/-- Moving through a word leaves one common budget for the gaps on
all outputs and the uncovered part of the transported mass. -/
theorem budget (D : Game A c) (u : List α) :
    D.energy (push A D.mass u) + (∑ x, push A D.mass u x * (1 - D.cover x)) ≤ c * u.length := by
  let q := push A D.mass u
  have he (x : Q) : (q x - D.mass x) * (D.cover x - 1) = -(q x * (1 - D.cover x)) := by
    rcases (D.nonneg x).eq_or_lt with h|h
    · rw [← h]
      ring
    · simp [D.cover_eq h]
  have h := D.difference (show ∀ x, 0 ≤ q x from push_nonneg D.nonneg A u)
  simp only [he,sum_neg_distrib] at h
  change _ + (∑ x, q x * _) ≤ _
  linarith only [h, show D.expected D.mass - D.expected q ≤ c * u.length from D.shift u]

lemma energy_le (D : Game A c) (u : List α) :
    D.energy (push A D.mass u) ≤ c * u.length :=
  le_trans (le_add_of_nonneg_right (sum_nonneg fun x _ =>
    mul_nonneg (push_nonneg D.nonneg A u x) (sub_nonneg.mpr (D.cover_le x)))) (D.budget u)

lemma uncovered_le (D : Game A c) (u : List α) (x : Q) :
    D.mass x * (1 - D.cover (A.eval x u)) ≤ c * u.length := by
  refine le_trans ?_ (D.budget u)
  apply le_add_of_nonneg_of_le (D.energy_nonneg (push_nonneg D.nonneg A u))
  exact le_trans (mul_le_mul_of_nonneg_right (le_push D.nonneg A u x)
    (sub_nonneg.mpr (D.cover_le _))) (single_le_sum (fun y _ =>
      mul_nonneg (push_nonneg D.nonneg A u y) (sub_nonneg.mpr (D.cover_le y))) (mem_univ _))

end TruthMines.SubcubicSynchronization.Game
