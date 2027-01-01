module

public import TruthMines.Results.BinaryMultiplyingChannel.GroupedRate

/-!
# Certifying information from lists of alternatives

Exhibit disjoint lists of samples. Each list has a fixed observation and
two possible outputs, in multiplicities `a` and `b`. Its contribution to
the information is at least the homogeneous binary entropy of `a` and
`b`. The bound holds even if the observation does not identify the list.
This lets us count by hidden positions without revealing them in the code.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC

open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel Finset Real
open scoped Classical

def ent (a b : ℝ) : ℝ :=
  a * (log (a + b) - log a) + b * (log (a + b) - log b)

private theorem divergence_term {a t n s : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hn : 0 < n) (hs : 0 < s) :
    a * (log s - log a) ≤ a * (log n - log t) + s * t / n - a := by
  have hh := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (show 0 < (s * t) / (a * n) by positivity)) ha.le
  rw [log_div (by positivity) (by positivity), log_mul hs.ne' ht.ne',
    log_mul ha.ne' hn.ne', mul_sub a (_ / _), mul_one,
    show a * (s * t / (a * n)) = s * t / n by field_simp] at hh
  linarith

private theorem ent_le {a b t u n : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : 0 < t) (hu : 0 < u) (h : t + u = n) :
    ent a b ≤ a * (log n - log t) + b * (log n - log u) := by
  have hn : 0 < n := h ▸ add_pos ht hu
  have he : (a + b) * t / n + (a + b) * u / n = a + b := by
    rw [← add_div, ← mul_add, h, mul_div_cancel_right₀ _ (show n ≠ 0 from ne_of_gt hn)]
  unfold ent
  linarith [divergence_term ha ht hn (add_pos ha hb), divergence_term hb hu hn (add_pos ha hb)]

variable {Ω X I A B : Type} [Fintype Ω] {f : Ω → Bool} {x : Ω → X}

private theorem split_count (f : Ω → Bool) (x : Ω → X) (c : X) :
    count (both f x) (true, c) + count (both f x) (false, c) = count x c := by
  have hh := card_filter_add_card_filter_not (s := {w : Ω | x w = c}) (fun w ↦ f w = true)
  simpa [filter_filter, count, both, and_comm] using hh

variable [Fintype I] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

private theorem list_bound (a : A → Ω) (b : B → Ω) (c : X)
    (ha : ∀ t, f (a t) = true) (hb : ∀ t, f (b t) = false)
    (hx : ∀ t, x (a t) = c) (hy : ∀ t, x (b t) = c) :
    ent (mass A) (mass B) ≤ (∑ t, surprise f x (a t)) + ∑ t, surprise f x (b t) := by
  have ht := count_pos (both f x) (a (Classical.arbitrary A))
  have hu := count_pos (both f x) (b (Classical.arbitrary B))
  change 0 < (count (both f x) (f _, x _) : ℝ) at ht hu
  rw [ha, hx] at ht
  rw [hb, hy] at hu
  have hh := ent_le (mass_pos A) (mass_pos B) ht hu
    (show (_ : ℝ) + _ = count x c by exact_mod_cast split_count f x c)
  simp only [surprise, logCount, both, ha, hb, hx, hy, sum_const, card_univ, nsmul_eq_mul]
  exact hh

theorem info_learn (f : Ω → Bool) (x : Ω → X) (a : I × A → Ω) (b : I × B → Ω)
    (c : I → X) (ia : Function.Injective a) (ib : Function.Injective b)
    (ha : ∀ z, f (a z) = true) (hb : ∀ z, f (b z) = false)
    (hx : ∀ z, x (a z) = c z.1) (hy : ∀ z, x (b z) = c z.1) :
    mass I * ent (mass A) (mass B) ≤ info f x := by
  let e : I × A ↪ Ω := ⟨a, ia⟩
  let g : I × B ↪ Ω := ⟨b, ib⟩
  have hd : Disjoint (univ.map e) (univ.map g) := by
    rw [disjoint_left]
    intro w hw hv
    obtain ⟨i, _, rfl⟩ := mem_map.mp hw
    obtain ⟨j, _, he⟩ := mem_map.mp hv
    exact Bool.false_ne_true ((hb j).symm.trans ((congrArg f he).trans (ha i)))
  have hh := sum_le_sum_of_subset_of_nonneg (subset_univ (univ.map e ∪ univ.map g))
    (fun w _ _ ↦ surprise_nonneg f x w)
  rw [sum_union hd, sum_map, sum_map, Fintype.sum_prod_type, Fintype.sum_prod_type,
    ← sum_add_distrib] at hh
  refine le_trans ?_ hh
  have he : mass I * ent (mass A) (mass B) = ∑ _ : I, ent (mass A) (mass B) := by
    simp [mass, nsmul_eq_mul]
  rw [he]
  exact sum_le_sum fun i _ ↦ list_bound (fun t ↦ a (i, t)) (fun t ↦ b (i, t)) (c i)
    (fun _ ↦ ha _) (fun _ ↦ hb _) (fun _ ↦ hx _) (fun _ ↦ hy _)

end TruthMines.BMC
