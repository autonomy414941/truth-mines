import TruthMines.GraphReconstruction.Tail

/-!
# Quadratic edit resilience for vertex reconstruction

Count all possible witnesses for a bad edit at once. The exponent in the
lower-tail bound pays for every ordered list of pairs and still leaves
an exponentially small probability on the scale of the edit radius.
-/

open SimpleGraph Finset
open scoped Classical

noncomputable section

namespace GraphReconstruction

private theorem union_bound {Ω I : Type*} [Fintype Ω] [Fintype I] {w : Ω → ℝ}
    (hw : ∀ a, 0 ≤ w a) (P : Ω → Prop) (Q : I → Ω → Prop)
    (hcover : ∀ a, P a → ∃ i, Q i a) {r k : ℕ} (hcard : Fintype.card I ≤ 2 ^ k)
    (htail : ∀ i, (2 : ℝ) ^ (r + k) * (∑ a with Q i a, w a) ≤ ∑ a, w a) :
    (2 : ℝ) ^ r * (∑ a with P a, w a) ≤ ∑ a, w a := by
  have hsum : (∑ a with P a, w a) ≤ ∑ i, ∑ a with Q i a, w a := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_le_sum fun a _ => ?_
    have hn (i : I) (_ : i ∈ univ) : 0 ≤ if Q i a then w a else 0 := by
      split <;> simp [hw]
    by_cases h : P a
    · obtain ⟨i, hi⟩ := hcover _ h
      simpa only [ite_eq_left h, ite_eq_left hi] using single_le_sum hn (mem_univ i)
    · rw [ite_eq_right h]
      exact sum_nonneg hn
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2 : ℝ) ^ k)
  calc
    _ = (2 : ℝ) ^ (r + k) * ∑ a with P a, w a := by rw [pow_add, mul_assoc, mul_left_comm]
    _ ≤ 2 ^ (r + k) * ∑ i, ∑ a with Q i a, w a :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ ∑ _i : I, ∑ a, w a := by
      rw [mul_sum]
      exact sum_le_sum fun i _ => htail i
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, card_univ]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sum_nonneg fun _ _ => hw _)

/-- The edit radius and the exponent of the exceptional probability bound. -/
def radius (n q : ℕ) : ℕ := n ^ 2 / (262144 * q)

private theorem test_budget {n q m e : ℕ} (hn : 4096 ≤ n)
    (hsize : 262144 * q * bits n ^ 2 ≤ n) (hm : m = n / 2048) (he : e ≤ 2 * m) :
    4 * q * (radius n q + 2 * m * bits n + (radius n q + m * (8192 * bits n ^ 2))) ≤
      m * (n - e) := by
  have hm1 : n ≤ 4096 * m := by omega
  have he1 : 2 * e ≤ n := by omega
  have hr : 8 * (8 * q * radius n q) ≤ m * n := by
    have hu : radius n q * (262144 * q) ≤ n ^ 2 := Nat.div_mul_le_self _ _
    have hl := Nat.mul_le_mul_right n hm1
    nlinarith only [hu, hl]
  have hl : bits n ≤ bits n ^ 2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ (bits_pos _)
  have hc : 4 * (4 * q * (2 * bits n + 8192 * bits n ^ 2)) ≤ n := by
    apply le_trans _ hsize
    nlinarith only [Nat.mul_le_mul_left q hl, Nat.zero_le (q * bits n ^ 2)]
  have he2 : m * n ≤ 2 * (m * (n - e)) := by
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left m (by omega)
  nlinarith only [hr, he2, Nat.mul_le_mul_left m hc, Nat.zero_le (m * n)]

variable {V : Type*} [Fintype V] {q : ℕ} {w : SimpleGraph V → ℝ}

/-- The adversary can overwrite a random set of locations and make further
arbitrary edits. The loss from the random overwrites is expressed through
the generating function of the number of surviving comparisons. -/
theorem masked_resilience {Ω : Type*} [Fintype Ω] (W : Ω → Finset (Sym2 V))
    (hw : BoundedOdds w q) (hq : 1 ≤ q) {Q : ℕ} (hQ : 1 ≤ Q)
    (hsize : 262144 * Q * bits (Fintype.card V) ^ 2 ≤ Fintype.card V)
    (hmask : ∀ x y : Fin (Fintype.card V / 2048) → V, DisjointPairs x y →
      (∑ z, decay q ^ (live (grid x y) (testEdges x y) (W z)).card) ≤
        Fintype.card Ω * decay Q ^ (grid x y).card) :
    (2 : ℝ) ^ radius (Fintype.card V) Q *
      (∑ a : Ω × SimpleGraph V with exposed a.2 (W a.1) (radius (Fintype.card V) Q), w a.2)
      ≤ ∑ a : Ω × SimpleGraph V, w a.2 := by
  let n := Fintype.card V
  let m := n / 2048
  let d := radius n Q + m * (8192 * bits n ^ 2)
  have hn : 4096 ≤ n := by
    have h := Nat.le_mul_of_pos_right (262144 * Q) (Nat.pow_pos (bits_pos n) (n := 2))
    exact (show 4096 ≤ 262144 * Q by omega).trans (h.trans hsize)
  let bad (p : (Fin m → V) × (Fin m → V)) (a : Ω × SimpleGraph V) :=
    DisjointPairs p.1 p.2 ∧ (mismatches p.1 p.2 (W a.1) a.2).card ≤ d
  refine union_bound (w := fun a => w a.2) (fun _ => hw.1 _) _ bad ?_ (k := 2 * m * bits n) ?_ ?_
  · intro G hg
    obtain ⟨x, y, hp⟩ := exposed.mismatches_le hg hn
    exact ⟨(x, y), hp⟩
  · rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_add,
      two_mul, Nat.mul_comm (m + m), pow_mul]
    exact Nat.pow_le_pow_left (le_two_pow_bits n) _
  · rintro ⟨x, y⟩
    by_cases hp : DisjointPairs x y
    · have hsize' := test_budget hn hsize (show m = n / 2048 from rfl) (endpoints_card x y)
      rw [← grid_card] at hsize'
      simpa only [bad, hp, true_and, d] using mismatch_tail W hw hq hp hQ hsize' (hmask x y hp)
    · simpa [bad, hp] using (sum_nonneg (s := univ) (fun (a : Ω × SimpleGraph V) _ => hw.1 a.2))

/-- Let every conditional edge probability be in [1/(q+1), q/(q+1)].
The total mass of graphs admitting any bad edit of size at most r is at
most 2^(-r) times the total mass, where r = floor(n²/(262144q)). -/
theorem reconstruction_resilience (hw : BoundedOdds w q) (hq : 1 ≤ q)
    (hsize : 262144 * q * bits (Fintype.card V) ^ 2 ≤ Fintype.card V) :
    (2 : ℝ) ^ radius (Fintype.card V) q *
      (∑ G with vulnerable G (radius (Fintype.card V) q), w G) ≤ ∑ G, w G := by
  have ht := masked_resilience (Ω := Unit) (fun _ => ∅) hw hq hq hsize
    (by intro x y _; simp [live])
  have hempty (G : SimpleGraph V) (r : ℕ) : exposed G ∅ r ↔ vulnerable G r := by
    simp only [exposed, charged, sdiff_empty, vulnerable, editDistance]
  rw [sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type] at ht
  simp only [Fintype.sum_unique, hempty] at ht
  rw [sum_filter]
  exact ht

private theorem uniform_size {n : ℕ} (hn : 2 ^ 32 ≤ n) : 262144 * 1 * bits n ^ 2 ≤ n := by
  have he (t : ℕ) (ht : 32 ≤ t) : 262144 * (t + 1) ^ 2 ≤ 2 ^ t := by
    induction t, ht using Nat.le_induction with
    | base => decide
    | succ t ht ih =>
      rw [pow_succ 2]
      nlinarith [Nat.mul_le_mul_right t ht]
  rw [mul_one]
  exact (he _ (Nat.le_log_of_pow_le (by decide : 1 < 2) hn)).trans
    (Nat.pow_log_le_self _ (by omega))

/-- Uniform labelled graphs. For every n ≥ 2^32, at most a fraction
2^(-r) of all graphs on n given vertices are within r unordered edge
edits of any failure of the ordinary Kelly–Ulam conjecture, with
r = floor(n² / 262144). -/
theorem uniform_reconstruction_resilience (hn : 2 ^ 32 ≤ Fintype.card V) :
    2 ^ (Fintype.card V ^ 2 / 262144) *
      (univ.filter fun G : SimpleGraph V => ∃ H : SimpleGraph V,
        editDistance G H ≤ Fintype.card V ^ 2 / 262144 ∧ ¬Reconstructible H).card ≤
        Fintype.card (SimpleGraph V) := by
  have hw : BoundedOdds (fun _ : SimpleGraph V => (1 : ℝ)) 1 :=
    ⟨fun _ => by norm_num, fun _ _ _ _ => by norm_num⟩
  have ht := reconstruction_resilience hw le_rfl (uniform_size hn)
  simp only [radius, mul_one, vulnerable, sum_const, nsmul_eq_mul, card_univ] at ht
  exact_mod_cast ht

end GraphReconstruction
