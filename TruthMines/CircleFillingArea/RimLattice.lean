module

public import TruthMines.CircleFillingArea.SquareLattice

/-!
# Distances on the refined perimeter

The labels sample distances only at the old vertices of the perimeter.
Two adjacent samples suffice to recover distances up to truncation at
`t * n - t`. This loss near antipodes matters when we close the graph.
-/

@[expose] public noncomputable section

namespace TruthMines.CircleFillingArea.Rectangles.Lattice

variable {n t p i j k : ℕ}

/-- Distance on the integer cycle of length `2*p`, using representatives in `[0,2*p]`. -/
def arc (p i j : ℕ) : ℕ := min (Nat.dist i j) (2 * p - Nat.dist i j)

lemma arc_comm (p i j : ℕ) : arc p i j = arc p j i := by
  unfold arc
  rw [Nat.dist_comm]

lemma arc_le (p i j : ℕ) : arc p i j ≤ p := by
  unfold arc
  omega

lemma arc_opposite (hi : i ≤ p) (hj : j ≤ 2*p) :
    arc p (i+p) j + arc p i j = p := by
  unfold arc Nat.dist
  omega

private lemma arc_lip_line (i j k p : ℕ) :
    Nat.dist (arc p i k) (arc p j k) ≤ Nat.dist i j := by
  have ha := Nat.dist.triangle_inequality i j k
  have hb := Nat.dist.triangle_inequality j i k
  rw [Nat.dist_comm j i] at hb
  unfold arc
  generalize Nat.dist i k = a at *
  generalize Nat.dist j k = b at *
  generalize Nat.dist i j = c at *
  unfold Nat.dist
  omega

lemma arc_lip (hi : i ≤ 2*p) (hj : j ≤ 2*p) (hk : k ≤ 2*p) :
    Nat.dist (arc p i k) (arc p j k) ≤ arc p i j := by
  have h (a : ℕ) (ha : a ≤ 2*p) : arc p a k ≤ arc p 0 k + a ∧
      arc p 0 k ≤ arc p a k + a ∧ arc p a k ≤ arc p 0 k + (2*p-a) ∧
      arc p 0 k ≤ arc p a k + (2*p-a) := by
    have hu := arc_lip_line a 0 k p
    have hv := arc_lip_line a (2*p) k p
    rw [show arc p (2*p) k = arc p 0 k by unfold arc Nat.dist; omega] at hv
    unfold Nat.dist at *
    omega
  have ha := h _ hi
  have hb := h _ hj
  have hu := arc_lip_line i j k p
  apply le_min hu
  unfold Nat.dist
  omega

def rimPoint (t n i : ℕ) : Point n := fun j ↦ arc (t*n) i (t*j.val)

lemma rim_parity (hi : i ≤ 2*(t*n)) (hn : 0 < n) :
    rimPoint t n i ⟨0, hn⟩ % 2 = i % 2 := by
  simp only [rimPoint, arc, Nat.mul_zero, Nat.dist_zero_right]
  omega

private lemma twice_mul (t n : ℕ) : 2 * (t*n) = t * (2*n) := Nat.mul_left_comm _ _ _

private lemma rim_mul (t n i : ℕ) (k : Fin n) :
    rimPoint t n (t*i) k = t * (cycleWord n i k).val := by
  simp only [rimPoint, arc, cycleWord, Nat.dist_mul_left, twice_mul,
    ← Nat.mul_min_mul_left, Nat.mul_sub]

private lemma word_step (hi : i < 2*n) (k : Fin n) :
    Nat.dist (cycleWord n i k).val (cycleWord n (i+1) k).val = 1 := by
  simp only [cycleWord, Nat.dist]
  omega

lemma rim_side (hi : i < 2*n) (hj : j ≤ t) :
    rimPoint t n (t*i+j) = side t (cycleWord n i) (cycleWord n (i+1)) j := by
  funext k
  have ha := arc_lip_line (t*i+j) (t*i) (t*k.val) (t*n)
  have hb := arc_lip_line (t*i+j) (t*(i+1)) (t*k.val) (t*n)
  change Nat.dist (rimPoint t n (t*i+j) k) (rimPoint t n (t*i) k) ≤ _ at ha
  change Nat.dist (rimPoint t n (t*i+j) k) (rimPoint t n (t*(i+1)) k) ≤ _ at hb
  rw [rim_mul] at ha
  rw [rim_mul, Nat.mul_succ] at hb
  have he : Nat.dist (t * (cycleWord n i k).val) (t * (cycleWord n (i+1) k).val) = t := by
    rw [Nat.dist_mul_left, word_step hi k, Nat.mul_one]
  unfold side blend
  unfold Nat.dist at *
  omega

lemma next_rim (ht : t % 2 = 0) (ht' : 0 < t) (hi : i < 2*(t*n)) :
    Next (rimPoint t n i) (rimPoint t n (i+1)) := by
  have h : i / t < 2*n := (Nat.div_lt_iff_lt_mul ht').2 (by
    rw [Nat.mul_comm (2*n), ← twice_mul]
    exact hi)
  have hj := Nat.mod_lt i ht'
  have he := Nat.mod_add_div i t
  rw [Nat.add_comm] at he
  have hg := next_side ht hj (cycleWord n (i/t)) (cycleWord n (i/t+1))
  rwa [← rim_side h hj.le, ← rim_side h (show i%t+1 ≤ t from hj), ← Nat.add_assoc, he] at hg

private lemma anchor_bound {r : ℕ} (hi : i ≤ 2*(t*n)) (hj : j ≤ 2*(t*n))
    (h : ∀ k, Nat.dist (rimPoint t n i k) (rimPoint t n j k) ≤ r)
    (k : ℕ) (hk : k < 2*n) :
    Nat.dist (arc (t*n) i (t*k)) (arc (t*n) j (t*k)) ≤ r := by
  by_cases hu : k < n
  · exact h ⟨k, hu⟩
  let a := k - n
  have ha : a < n := by unfold a; omega
  have hb : t*a ≤ t*n := Nat.mul_le_mul_left _ ha.le
  have hm := h ⟨a, ha⟩
  change Nat.dist (arc (t*n) i (t*a)) (arc (t*n) j (t*a)) ≤ r at hm
  rw [show k = a+n by unfold a; omega, Nat.mul_add, arc_comm (t*n) i,
    arc_comm (t*n) j]
  rw [arc_comm (t*n) i, arc_comm (t*n) j] at hm
  have hx := arc_opposite hb hi
  have hy := arc_opposite hb hj
  unfold Nat.dist at *
  omega

private lemma two_anchors {a b r : ℕ} (ha : a ≤ i) (hb : i ≤ b) (hij : i ≤ j)
    (hj : j ≤ 2*p) (hp : b ≤ 2*p)
    (hu : Nat.dist (arc p i a) (arc p j a) ≤ r)
    (hv : Nat.dist (arc p i b) (arc p j b) ≤ r) :
    min (arc p i j) (p - (b-a)) ≤ r := by
  have hx : arc p j a ≤ i-a+r := by
    have hl : arc p i a ≤ i-a := by unfold arc Nat.dist; omega
    unfold Nat.dist at hu
    omega
  have hy : arc p j b ≤ b-i+r := by
    have hl : arc p i b ≤ b-i := by unfold arc Nat.dist; omega
    unfold Nat.dist at hv
    omega
  clear hu hv
  unfold arc Nat.dist at *
  omega

/-- Truncating by one sample spacing covers the possible shortcut when both
endpoints are between samples and nearly antipodal. -/
theorem rim_truncated {r : ℕ} (ht : 0 < t) (hi : i ≤ 2*(t*n)) (hj : j ≤ 2*(t*n))
    (h : ∀ k, Nat.dist (rimPoint t n i k) (rimPoint t n j k) ≤ r) :
    min (arc (t*n) i j) (t*n - t) ≤ r := by
  wlog hij : i ≤ j generalizing i j
  · rw [arc_comm]
    exact this hj hi (fun k ↦ (Nat.dist_comm _ _).trans_le (h k)) (by omega)
  by_cases he : i = j
  · simp [he, arc]
  have hk : i / t < 2*n := (Nat.div_lt_iff_lt_mul ht).2 (by
    rw [Nat.mul_comm (2*n), ← twice_mul]
    omega)
  have hl := Nat.mul_div_le i t
  have hr := Nat.lt_mul_div_succ i ht
  have hp := Nat.mul_le_mul_left t hk
  rw [← twice_mul] at hp
  have hu := anchor_bound hi hj h _ hk
  have hv : Nat.dist (arc (t*n) i (t*(i/t+1))) (arc (t*n) j (t*(i/t+1))) ≤ r := by
    by_cases hlt : i/t+1 < 2*n
    · exact anchor_bound hi hj h _ hlt
    rw [show i/t+1 = 2*n by omega, ← twice_mul]
    have hz := anchor_bound hi hj h 0 ((Nat.zero_le _).trans_lt hk)
    simp only [Nat.mul_zero] at hz
    rw [show arc (t*n) i (2*(t*n)) = arc (t*n) i 0 by unfold arc Nat.dist; omega,
      show arc (t*n) j (2*(t*n)) = arc (t*n) j 0 by unfold arc Nat.dist; omega]
    exact hz
  have he' := two_anchors hl hr.le hij hj hp hu hv
  rwa [Nat.mul_succ, Nat.add_sub_cancel_left] at he'

end TruthMines.CircleFillingArea.Rectangles.Lattice
