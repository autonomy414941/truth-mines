module
public import TruthMines.Results.WilsonAdjointEdge.Cells
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Selecting a large family of starts and a slightly larger set of targets. -/

open MeasureTheory Metric Filter Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace TruthMines.Results.WilsonAdjointEdge
@[expose] public section
noncomputable section

namespace Lattice


theorem some_drop (a : ℕ → ℝ) (n : ℕ) (hn : 0 < n) {K : ℝ} (h : a 0 - a n ≤ K) :
    ∃ j < n, a j ≤ a (j+1) + K / n := by
  by_contra! h'
  have hs : (∑ _ ∈ Finset.range n, K/n) < ∑ j ∈ Finset.range n, (a j - a (j+1)) := by
    exact Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hn.ne')
      fun j hj => by linarith [h' j (Finset.mem_range.mp hj)]
  have hn' : (n:ℝ) ≠ 0 := by positivity
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hn',
    Finset.sum_range_sub'] at hs
  exact h.not_gt hs

/-- Errors are squared lengths. The same two discard terms control the count
of usable starts and the number of extra target labels. -/
theorem select_stars {s : Finset Grid} {g : Grid → ℝ} {e : Errors} {Q t δ r : ℝ}
    (h : Control s g e Q) (hq : 0 < Q) (hd : 0 < δ) (ht : 0 < t)
    (hm : s.card * (2*t)^2 ≤ δ^2) (hp : 0 ≤ 1-3*δ-512*Q/δ)
    {n : ℕ} (hn : 0 < n) (hr : 0 < r) (hr' : 5*n*r < 1) :
    ∃ A Y : Finset Grid, A ⊆ Y ∧ Y ⊆ s ∧
      (∀ z ∈ Y, t < g z) ∧
      (∀ z ∈ A, ∀ i, z + step i ∈ Y ∧ e z i ≤ (t*r)^2) ∧
      ballConstant * (1-3*δ-512*Q/δ)^2 ≤
        (A.card + 16*Q/(t*r)^2) * Q^2 ∧
      (Y.card : ℝ) ≤ A.card + 16*Q/(t*r)^2 + 16*s.card/n := by
  let u := fun j : ℕ => t + (j:ℝ)*(t/n)
  let W := fun j => active s g (u j)
  obtain ⟨j,hj,hdp⟩ := some_drop (fun j => ((W j).card : ℝ)) n hn
    (K := 16*s.card) (by
      have h0 : (W 0).card ≤ 16*s.card := (Finset.card_filter_le _ _).trans (halo_card s)
      exact (sub_le_self _ (Nat.cast_nonneg _)).trans (by exact_mod_cast h0))
  have hn' : (0:ℝ) < n := by positivity
  have htu : t ≤ u j := by unfold u; exact le_add_of_nonneg_right (by positivity)
  have htu' : u (j+1) = u j + t/n := by unfold u; push_cast; ring
  have htu'' : 0 < u (j+1) := by rw [htu']; exact add_pos (ht.trans_le htu) (by positivity)
  have htop : u (j+1) ≤ 2*t := by
    have hnn : ((j+1:ℕ):ℝ) ≤ n := by exact_mod_cast hj
    have h1 := mul_le_mul_of_nonneg_right hnn (by positivity : 0 ≤ t/n)
    rw [mul_div_cancel₀ _ hn'.ne'] at h1
    unfold u
    linarith
  have hgap : 5*(t*r) < t/n := by
    apply (lt_div_iff₀ hn').mpr
    nlinarith [mul_lt_mul_of_pos_left hr' ht]
  let Y := s.filter (fun z => u j < g z)
  let A := (W (j+1)).filter (fun z => starCost e z ≤ (t*r)^2)
  have hY (z) : z ∈ Y ↔ u j < g z := by
    refine ⟨fun hz => (Finset.mem_filter.mp hz).2, fun hz => Finset.mem_filter.mpr ⟨?_,hz⟩⟩
    by_contra h'
    rw [h.support z h'] at hz
    linarith
  have hy : Y ⊆ W j := by
    intro z hz
    exact (active_iff (ht.le.trans htu) h.support z).mpr
      ⟨z,mem_corners.mpr (fun _ => Or.inl rfl), (hY z).mp hz⟩
  have hA (z) (hz : z ∈ A) :
      z ∈ Y ∧ ∀ i, z + step i ∈ Y ∧ e z i ≤ (t*r)^2 := by
    obtain ⟨hw,he⟩ := Finset.mem_filter.mp hz
    obtain ⟨y,hyy,hl⟩ := (active_iff htu''.le h.support z).mp hw
    have ho := (abs_le.mp (h.star_osc hyy (mul_pos ht hr) he)).2
    have hz0 : u j+t*r < g z := by rw [htu'] at hl; linarith
    refine ⟨(hY z).mpr (by linarith [mul_pos ht hr]), fun i => ?_⟩
    have he' := (h.star_ge ((mem_corners (z := z) (y := z)).mpr
      (fun _ => Or.inl rfl)) i).trans he
    refine ⟨(hY _).mpr ?_, he'⟩
    have hh := (h.diff z i).trans he'
    nlinarith [mul_pos ht hr]
  have hf : ((W (j+1)).card : ℝ) ≤ A.card + 16*Q/(t*r)^2 :=
    h.few_bad _ (mul_pos ht hr)
  refine ⟨A, Y, fun z hz => (hA z hz).1, Finset.filter_subset _ _,
    fun z hz => htu.trans_lt ((hY z).mp hz), fun z hz => (hA z hz).2, ?_, ?_⟩
  · exact (active_size h.nn h.support h.unit h.free_le hq hd htu''.le
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ htu''.le htop 2)
        (Nat.cast_nonneg s.card)).trans hm) hp).trans (mul_le_mul_of_nonneg_right hf (sq_nonneg _))
  · have hc : (Y.card : ℝ) ≤ (W j).card := by exact_mod_cast Finset.card_le_card hy
    linarith

end Lattice

end
end
end TruthMines.Results.WilsonAdjointEdge
