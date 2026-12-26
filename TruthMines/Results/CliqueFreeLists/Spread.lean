module

public import TruthMines.Results.CliqueFreeFractional.Main

/-!
# Thinning a graph before sampling an independent set
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.CliqueFreeLists

variable {V : Type*}

open CliqueFreeFractional

variable {G : SimpleGraph V} {S T U : Finset V} {x y z : V} {d r m : ℕ} {a b s : ℝ} {f : V → ℕ}

/-- Control pair probabilities even when the vertices are nonadjacent. -/
structure Spread (S : Finset V) (d m : ℕ) (b : ℝ)
    (L : Law (Independent G S)) : Prop where
  lower : ∀ x ∈ S, 4*b/d ≤ L.E (hit x)
  upper : ∀ x ∈ S, L.E (hit x) ≤ (m:ℝ)/d
  pair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
    L.E (allIn {x,y}) ≤ ((m:ℝ)/d)^2

variable {p : ℝ} {M : Law (Inside S)}

theorem top_pair (t : Thin ⊤ S p M) (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) :
    M.E (allIn {x,y}) ≤ p^2 := by
  have sub : {x,y} ⊆ S := insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩
  have h := t.clique _ sub fun _ _ _ _ e => (SimpleGraph.top_adj _ _).mpr e
  simpa only [card_pair ne] using h

private theorem top_trial (t : Thin ⊤ S p M) (G : SimpleGraph V) (f : V → ℕ) :
    Trial G f S p 0 M := by
  refine ⟨⟨t.single,fun A sub _ =>
    t.clique A sub fun _ _ _ _ e => (SimpleGraph.top_adj _ _).mpr e⟩,?_⟩
  intro y hy x hx
  obtain ⟨hx,e,_⟩ := mem_back.mp hx
  simpa using top_pair t hy hx e.ne

def keep (G : SimpleGraph V) (f : V → ℕ) (m : ℕ) (T : Finset V) :=
  T.filter fun y => #(back G f T y) ≤ 2*m

theorem keep_bound (G : SimpleGraph V) (f : V → ℕ) (m : ℕ) (T : Finset V) :
    Bound G f (keep G f m T) (2*m) :=
  fun y hy => (card_le_card (back_mono G f (filter_subset _ T) y)).trans (mem_filter.mp hy).2

private theorem keep_point (G : SimpleGraph V) (f : V → ℕ) (hm : 0 < m)
    (T : Finset V) (y : V) :
    hit y T - (1/(2*m)) * (hit y T * degree G f T y) ≤ hit y (keep G f m T) := by
  by_cases hy : y ∈ T
  · have eq : hit y T = 1 := ite_eq_left hy
    rw [eq,one_mul]
    by_cases small : #(back G f T y) ≤ 2*m
    · have h : y ∈ keep G f m T := mem_filter.mpr ⟨hy,small⟩
      rw [hit,ite_eq_left h]
      exact sub_le_self _ (by unfold degree; positivity)
    have le : 1 ≤ 1/(2*(m:ℝ)) * degree G f T y := by
      rw [one_div,inv_mul_eq_div,one_le_div (by positivity)]
      unfold degree
      exact_mod_cast show 2*m ≤ #(back G f T y) from (lt_of_not_ge small).le
    exact (sub_nonpos.mpr le).trans (hit_nn _ _)
  have he : hit y T = 0 := ite_eq_right hy
  rw [he,zero_mul,mul_zero,sub_zero]
  exact hit_nn _ _

/-- An inclusion followed by discarding excessive predecessor counts
loses at most half the marginal. -/
theorem keep_avg (t : Thin ⊤ S ((m:ℝ)/d) M) (bound : Bound G f S d)
    (hm : 0 < m) (hd : 0 < d) (hy : y ∈ S) :
    (m:ℝ)/(2*d) ≤ M.E (fun T => hit y (keep G f m T)) := by
  apply le_trans _ (M.mono fun T _ => keep_point G f hm T y)
  rw [M.sub,M.mul,t.single y hy]
  have h := (top_trial t G f).degree_avg hy
  simp only [zero_mul,sub_zero] at h
  have le : degree G f S y ≤ d := Nat.cast_le.mpr (bound _ hy)
  refine le_trans ?_ (sub_le_sub_left (mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_left le (sq_nonneg _))) (by positivity)) _)
  apply le_of_eq
  field_simp
  ring

end TruthMines.Results.CliqueFreeLists
