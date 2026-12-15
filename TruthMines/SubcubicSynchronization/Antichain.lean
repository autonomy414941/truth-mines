import TruthMines.SubcubicSynchronization.Tests

/-!
# Exact restrictions from approximate balance

Steering one positive atom of the mass to a point of strict inequality
would detect that inequality. This rules out strict pointwise dominance
between *sums* of boundedly many short pullbacks with the same labels,
even when the words in the two sums are unrelated.
-/

open Matrix Finset TruthMines.CernyCubicResetBound

namespace TruthMines.SubcubicSynchronization

variable {Q α I : Type*} [Fintype Q] [DecidableEq Q] [Fintype I] {A : Automaton Q α}
    {k L T : ℕ} {p : Q → ℝ} {w : List α} {J : Finset Q}

/-- Multiplicity in a list of fibers, counted with repetitions. -/
def counts (A : Automaton Q α) (w : List α) (j : I → Q) (v : I → List α) (x : Q) : ℕ :=
  ∑ i, if A.eval x (v i ++ w) = j i then 1 else 0

lemma counts_pairing (A : Automaton Q α) (w : List α) (j : I → Q) (v : I → List α)
    (p : Q → ℝ) (u : List α) :
    ∑ x, p x * counts A w j v (A.eval x u) =
      ∑ i, push A p ((u ++ v i) ++ w) (j i) := by
  unfold counts push
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_one, Finset.mul_sum]
  rw [sum_comm]
  simp [mul_ite]

lemma Balanced.atom (H : Balanced A k L p w J) {j : Q} (hj : j ∈ J) :
    ∃ x ∈ A.preimage {j} w, 1 < 20 * (k:ℝ) * p x := by
  have hn : (A.preimage {j} w).Nonempty := by
    rcases (A.preimage {j} w).eq_empty_or_nonempty with h|h
    · have he : push A p w j = 0 := by
        have hno (x : Q) : A.eval x w ≠ j := by
          intro hx
          have hm : x ∈ A.preimage {j} w := A.mem_preimage.mpr (by simp [hx])
          simp [h] at hm
        simp [push, hno]
      linarith only [he, (H.load j hj).1]
    · exact h
  obtain ⟨x, hx, hmax⟩ := exists_max_image _ p hn
  refine ⟨x, hx, ?_⟩
  have ht : push A p w j ≤ 10 * k * p x := by
    calc
      _ = ∑ y ∈ A.preimage {j} w, p y := by
        simp [push, Automaton.preimage, sum_filter]
      _ ≤ ∑ _y ∈ A.preimage {j} w, p x := sum_le_sum hmax
      _ = (↑(#(A.preimage {j} w)) : ℝ) * p x := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast H.small j hj) (H.nonneg _)
  linarith only [ht, (H.load j hj).1]

lemma Balanced.error (H : Balanced A k L p w J) (hn : 0 < Fintype.card Q)
    {j : Q} (hj : j ∈ J) (v : List α) (hv : v.length ≤ L) {r : ℕ}
    (hr : r^2 * variationBound k * (v.length + 1) ≤ Fintype.card Q ^ 2) :
    |(r:ℝ) * (push A p (v ++ w) j - push A p w j)| ≤ 1 := by
  have h : (r:ℝ)^2 * variationBound k * ((v.length : ℝ)+1) ≤ (Fintype.card Q:ℝ)^2 :=
    by exact_mod_cast hr
  have hsq := mul_le_mul_of_nonneg_left (H.variation j hj v hv) (sq_nonneg (r:ℝ))
  have hh : ((r:ℝ) * (push A p (v ++ w) j - push A p w j))^2 ≤ 1 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos (show (0:ℝ) < Fintype.card Q by positivity))
    linarith only [hsq, h]
  exact abs_le.mpr ⟨by nlinarith only [hh], by nlinarith only [hh]⟩

omit [DecidableEq Q] in
private lemma strict_pairing (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (f g : Q → ℕ)
    (h : ∀ x, f x ≤ g x) {x : Q} (hx : f x < g x) :
    (∑ y, p y * f y) + p x ≤ ∑ y, p y * g y := by
  rw [← le_sub_iff_add_le', ← sum_sub_distrib]
  refine le_trans ?_ (single_le_sum (fun y _ => sub_nonneg.mpr
    (mul_le_mul_of_nonneg_left (by exact_mod_cast h y) (hp y))) (mem_univ x))
  have h' : (f x : ℝ) + 1 ≤ g x := by exact_mod_cast hx
  linarith only [mul_le_mul_of_nonneg_left h' (hp x)]


/-- For any fixed number of summands, pointwise comparison on a suitable
quadratic interval is necessarily equality. The same label may occur
more than once. -/
theorem Balanced.no_domination [Nonempty I] (H : Balanced A k L p w J)
    (hc : A.IsStronglyConnected) (hT : Fintype.card Q + T ≤ L)
    (hscale : (40*k*Fintype.card I)^2 * variationBound k * (Fintype.card Q + T + 1)
      ≤ Fintype.card Q ^ 2)
    (j : I → Q) (hj : ∀ i, j i ∈ J) (v z : I → List α)
    (hv : ∀ i, (v i).length ≤ T) (hz : ∀ i, (z i).length ≤ T)
    (hle : ∀ x, counts A w j v x ≤ counts A w j z x) :
    counts A w j v = counts A w j z := by
  ext q
  refine le_antisymm (hle q) ?_
  by_contra! hlt
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨x, _, hx⟩ := H.atom (hj i)
  have hn : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨x⟩
  obtain ⟨u, hu, he⟩ := A.exists_word_le_pred_card hc x q
  have h := strict_pairing p H.nonneg (fun a => counts A w j v (A.eval a u))
    (fun a => counts A w j z (A.eval a u)) (fun a => hle _) (x := x) (by rwa [he])
  rw [counts_pairing, counts_pairing] at h
  let r := 40*k*Fintype.card I
  have hb (l : I) (y : List α) (hy : y.length ≤ T) :
      |(r:ℝ) * (push A p ((u ++ y) ++ w) (j l) - push A p w (j l))| ≤ 1 := by
    have hu' : (u ++ y).length ≤ Fintype.card Q + T := by rw [List.length_append]; omega
    exact H.error hn (hj l) _ (hu'.trans hT) (le_trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right hu' 1)) hscale)
  have hd (l : I) : (r:ℝ) * (push A p ((u ++ z l) ++ w) (j l) -
      push A p ((u ++ v l) ++ w) (j l)) ≤ 2 := by
    linarith only [(abs_le.mp (hb l _ (hz l))).2, (abs_le.mp (hb l _ (hv l))).1]
  have hs := sum_le_sum (s := univ) (fun l _ => hd l)
  rw [← Finset.mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at hs
  have hg : (r:ℝ) * p x ≤ (Fintype.card I : ℝ) * 2 := by
    linarith only [hs, mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) r)]
  unfold r at hg
  push_cast at hg
  linarith only [hg, mul_lt_mul_of_pos_left hx
    (show (0:ℝ) < Fintype.card I by exact_mod_cast Fintype.card_pos)]

/-- In particular, two short pullbacks of the same fiber cannot be
strictly nested. -/
theorem Balanced.antichain (H : Balanced A k L p w J) (hc : A.IsStronglyConnected)
    (hT : Fintype.card Q + T ≤ L)
    (hscale : (40*k)^2 * variationBound k * (Fintype.card Q + T + 1)
      ≤ Fintype.card Q ^ 2)
    {j : Q} (hj : j ∈ J) {v z : List α} (hv : v.length ≤ T) (hz : z.length ≤ T)
    (hs : A.preimage {j} (v ++ w) ⊆ A.preimage {j} (z ++ w)) :
    A.preimage {j} (v ++ w) = A.preimage {j} (z ++ w) := by
  have hi (x) : A.eval x (v ++ w) = j → A.eval x (z ++ w) = j := by
    simpa using (fun h => hs (x := x) h)
  have ht := H.no_domination (I := Unit) hc hT (by simpa) (fun _ => j) (fun _ => hj)
    (fun _ => v) (fun _ => z) (fun _ => hv) (fun _ => hz) (by
      intro x
      simp only [counts, Fintype.sum_unique]
      by_cases h : A.eval x (v ++ w) = j
      · rw [ite_eq_left h, ite_eq_left (hi x h)]
      · rw [ite_eq_right h]; exact Nat.zero_le _)
  ext x
  have h := congrFun ht x
  simp only [counts, Fintype.sum_unique] at h
  simp only [Automaton.mem_preimage, mem_singleton]
  split_ifs at h <;> simp_all


/-- The antichain condition coexists with short changes of cardinality.
In particular, rank changes cannot all be one-sided inclusions. -/
theorem Balanced.incomparable (H : Balanced A k L p w J) (hc : A.IsStronglyConnected)
    (hs : A.IsSynchronizing) (hn : 10*k < Fintype.card Q)
    (hT : Fintype.card Q + Fintype.card Q ≤ L)
    (hscale : (40*k)^2 * variationBound k * (Fintype.card Q + Fintype.card Q + 1)
      ≤ Fintype.card Q ^ 2)
    {j : Q} (hj : j ∈ J) :
    ∃ v : List α, v.length ≤ Fintype.card Q ∧
      #(A.preimage {j} (v ++ w)) ≠ #(A.preimage {j} w) ∧
      ¬ A.preimage {j} (v ++ w) ⊆ A.preimage {j} w ∧
      ¬ A.preimage {j} w ⊆ A.preimage {j} (v ++ w) := by
  obtain ⟨x, hx, _⟩ := H.atom hj
  have hex : ∃ y, y ∉ A.preimage {j} w := by
    by_contra! h
    have hu : A.preimage {j} w = univ := eq_univ_iff_forall.mpr h
    have hh := H.small j hj
    rw [hu, card_univ] at hh
    omega
  obtain ⟨y, hy⟩ := hex
  obtain ⟨v, hv, he⟩ := short_preimage hc hs _ hx hy
  rw [show A.preimage (A.preimage {j} w) v = A.preimage {j} (v ++ w) by ext; simp] at he
  have h₀ : ([] : List α).length ≤ Fintype.card Q := by simp
  have ht := H.antichain hc hT hscale hj hv h₀
  have hr := H.antichain hc hT hscale hj h₀ hv
  rw [List.nil_append] at ht hr
  exact ⟨v, hv, he, fun h => he (congrArg card (ht h)), fun h => he (congrArg card (hr h).symm)⟩

end TruthMines.SubcubicSynchronization
