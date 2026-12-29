module

public import TruthMines.Results.FiveBody.Virial

/-!
# Kinetic energy before a stopping event

Small pairs form a matching. Assign to each ordered edge its potential
energy and, for a matched edge, the kinetic energies of its endpoints.
A uniform lower bound for each share gives upper bounds for every
unmatched speed and every matched center speed, even at the stop.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

variable {ι : Type*} {m : ι → ℝ} (hm : ∀ i, 0 < m i)

def massesAt (i j : ι) : PairMass := ⟨m i,m j,hm i,hm j⟩

def binding (q u : Config ι) (i j : ι) :=
  (massesAt hm i j).energy (q j - q i) (u j - u i)

def diameter (q : Config ι) (i j k : ι) :=
  max (max ‖q j-q i‖ ‖q k-q i‖) ‖q k-q j‖

variable [Fintype ι]

structure Guard (d B : ℝ) (q u : Config ι) : Prop where
  positive : 0 < d
  nonneg : 0 ≤ B
  mass : ∀ i j, m i*m j ≤ B*d
  free : Function.Injective q
  upper : totalEnergy m q u ≤ B
  lower : ∀ i j, i ≠ j → -B ≤ binding hm q u i j
  spread : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → 100*d ≤ diameter q i j k

def allowance (ι : Type*) [Fintype ι] (B : ℝ) : ℝ := (2+(Fintype.card ι : ℝ)^2)*B

namespace Guard
variable {hm} {d B : ℝ} {q u : Config ι} {i j k : ι}

lemma unique (h : Guard hm d B q u) (hij : i ≠ j) (hik : i ≠ k)
    (hj : ‖q j-q i‖ ≤ 42*d) (hk : ‖q k-q i‖ ≤ 42*d) : j = k := by
  by_contra hn
  have he := h.spread i j k hij hik hn
  have hd := h.positive
  have hkj := norm_sub_le_norm_sub_add_norm_sub (q k) (q i) (q j)
  rw [norm_sub_rev (q i) (q j)] at hkj
  simp only [diameter,le_max_iff] at he
  rcases he with (he|he)|he <;> linarith

def near (q : Config ι) (r : ℝ) (i j : ι) : Prop := i ≠ j ∧ ‖q j-q i‖ < r

omit [Fintype ι] in
lemma near_swap (q : Config ι) (r : ℝ) (i j : ι) : near q r i j ↔ near q r j i := by
  unfold near
  rw [ne_comm,norm_sub_rev]

open Classical in
def credit (m : ι → ℝ) (q u : Config ι) (r : ℝ) (i j : ι) :=
  if near q r i j then (m i/2)*‖u i‖^2 else 0

def single (m : ι → ℝ) (q u : Config ι) (r : ℝ) (i : ι) :=
  (m i/2)*‖u i‖^2 - ∑ j, credit m q u r i j

def share (m : ι → ℝ) (q u : Config ι) (r : ℝ) (i j : ι) :=
  credit m q u r i j + credit m q u r j i + m i*m j*newton (q j-q i)

variable {r : ℝ}

lemma singleton (hi : ∀ j, i ≠ j → r ≤ ‖q j-q i‖) :
    single m q u r i = (m i/2)*‖u i‖^2 := by
  have h : ∀ j, ¬near q r i j := fun j hj => (hi j hj.1).not_gt hj.2
  simp [single,credit,h]

lemma single_nonneg (h : Guard hm d B q u) (hr : r ≤ 42*d) (i : ι) :
    0 ≤ single m q u r i := by
  by_cases hs : ∀ j, i ≠ j → r ≤ ‖q j-q i‖
  · rw [singleton hs]
    exact mul_nonneg (half_pos (hm i)).le (sq_nonneg _)
  push Not at hs
  obtain ⟨j,hij,hj⟩ := hs
  have hn : near q r i j := ⟨hij,hj⟩
  unfold single
  rw [Finset.sum_eq_single j]
  · simp [credit,hn]
  · intro k _ hkj
    have hk : ¬near q r i k :=
      fun hk => hkj (h.unique hk.1 hij (hk.2.le.trans hr) (hj.le.trans hr))
    simp [credit,hk]
  · simp

omit [Fintype ι] in
lemma share_eq (hn : near q r i j) :
    share m q u r i j = (massesAt hm i j).total/2 *
      ‖(massesAt hm i j).center (u i) (u j)‖^2 + binding hm q u i j := by
  have hn' := (near_swap q r i j).mp hn
  have he := (massesAt hm i j).jacobi_norm (u i) (u j)
  simp only [credit,share,ite_eq_left hn,ite_eq_left hn',binding,PairMass.energy]
  simp only [massesAt] at he ⊢
  linarith only [he]

lemma share_lower (h : Guard hm d B q u) (hr : d ≤ r) (i j : ι) :
    -B ≤ share m q u r i j := by
  by_cases hn : near q r i j
  · rw [share_eq (hm := hm) hn]
    exact (h.lower i j hn.1).trans (le_add_of_nonneg_left
      (mul_nonneg (half_pos (massesAt hm i j).total_pos).le (sq_nonneg _)))
  have hn' := mt (near_swap q r j i).mp hn
  simp only [share,credit,ite_eq_right hn,ite_eq_right hn',zero_add,newton]
  by_cases hij : i = j
  · subst j
    simpa using h.nonneg
  have he : d ≤ ‖q j-q i‖ := hr.trans (le_of_not_gt fun h' => hn ⟨hij,h'⟩)
  rw [mul_neg,neg_le_neg_iff,← mul_div_assoc,mul_one,div_le_iff₀ (h.positive.trans_le he)]
  exact (h.mass i j).trans (mul_le_mul_of_nonneg_left he h.nonneg)

end Guard
end TruthMines.FiveBody
