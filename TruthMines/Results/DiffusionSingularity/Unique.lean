module

public import TruthMines.Results.DiffusionSingularity.Comparison

@[expose] public noncomputable section

namespace TruthMines.Results.DiffusionSingularity

open Set Real

variable {J : Type} [DecidableEq J] [Fintype J]
  {d : J → ℝ} {L : List (Exchange J)} {T : ℝ} {u v : Evolution J}

/-- Classical uniqueness on every compact subinterval, without any
a priori bound at the final time. -/
theorem classical_unique (hu : ClassicalSolution d L T u) (hv : ClassicalSolution d L T v)
    (hd : ∀ i, 0 < d i) (h0 : ∀ i x, x ∈ Icc (-π) π → u i 0 x = v i 0 x)
    {t x : ℝ} (ht : t ∈ Ico 0 T) (hx : x ∈ Icc (-π) π) :
    state u t x = state v t x := by
  by_contra he
  obtain ⟨K,hk,hL⟩ := field_bound hu hv ht.2
  obtain ⟨D,hD⟩ := (finite_range d).bddAbove
  let rate := K + 2*D + 1
  have hr (i : J) : K + 2*d i < rate := by
    have hh : d i ≤ D := hD (mem_range_self i)
    unfold rate
    linarith
  let Q (p : ℝ × ℝ) := ‖snapshot u p - snapshot v p‖ / barrier rate p.1 p.2
  have hQ : ContinuousOn Q (slab t) := by
    apply ((hu.onSlab ht.2).sub (hv.onSlab ht.2)).norm.div
    · exact (show Continuous (fun p : ℝ × ℝ => barrier rate p.1 p.2) by
        unfold barrier
        fun_prop).continuousOn
    · exact fun p _ => (barrier_pos _ _ _).ne'
  have hp : (t,x) ∈ slab t := ⟨⟨ht.1,le_rfl⟩,hx⟩
  obtain ⟨⟨s,y⟩,hs,hm⟩ := (compact_slab t).exists_isMaxOn ⟨_,hp⟩ hQ
  let M := Q (s,y)
  have hM : 0 < M :=
    lt_of_lt_of_le (div_pos (norm_sub_pos_iff.mpr he) (barrier_pos rate t x)) (hm hp)
  have hb (p) (hp : p ∈ slab t) :
      ‖snapshot u p - snapshot v p‖ ≤ M*barrier rate p.1 p.2 :=
    (div_le_iff₀ (barrier_pos _ _ _)).mp (hm hp)
  have hnode : ‖snapshot u (s,y) - snapshot v (s,y)‖ = M*barrier rate s y :=
    (div_eq_iff (barrier_pos _ _ _).ne').mp rfl
  have hn := mul_pos hM (barrier_pos rate s y)
  obtain ⟨i,hi⟩ := component_eq _ (hnode.symm ▸ hn :
    0 < ‖snapshot u (s,y) - snapshot v (s,y)‖)
  change |u i s y - v i s y| = _ at hi
  rw [hnode] at hi
  rcases le_total (v i s y) (u i s y) with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hi
    exact exclude_contact hu hv hd h0 ht.2 hk hL hr hM hb hs.1 hs.2 i hi
  · rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub] at hi
    have hb' (p) (hp : p ∈ slab t) :
        ‖snapshot v p - snapshot u p‖ ≤ M*barrier rate p.1 p.2 := by
      rw [norm_sub_rev]
      exact hb p hp
    exact exclude_contact hv hu hd (fun j z hz => (h0 j z hz).symm)
      ht.2 hk hL.symm hr hM hb' hs.1 hs.2 i hi

end TruthMines.Results.DiffusionSingularity
