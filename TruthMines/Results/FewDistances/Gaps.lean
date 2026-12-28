module

public import TruthMines.Results.FewDistances.Scales

/-!
# Charging interference to gaps between consecutive distances

If a perturbation at scale s increases a distance in the t interval,
all the intervening consecutive gaps are small enough to be crossed.
We forbid a pair of scales if any such gap could also be large enough
to contribute appreciably after division by s.
-/

@[expose] public section

namespace TruthMines.FewDistances

open Finset
noncomputable section

def gap (D : Finset ℝ) (u : ℝ) : ℝ :=
  if h : (D.filter (· < u)).Nonempty then u - (D.filter (· < u)).max' h else 0

def lower (K : ℝ) (T : Finset ℝ) (g : ℝ) :=
  T.filter fun s => g ≤ K * base K * s ∧ s ≤ K ^ 4 * g

def forbidden (K : ℝ) (D T : Finset ℝ) (t : ℝ) :=
  (T.filter fun s => s < t ∧ t ≤ base K ^ 2 * s) ∪
    (near K D t).biUnion fun u => lower K T (gap D u)

variable {K : ℝ} {D T : Finset ℝ} {s t : ℝ}

theorem Scales.lower_card (a : Scales K D T) (hK : 2 ≤ K) (g : ℝ) :
    #(lower K T g) ≤ 2 := by
  have kp : 0 < K := by linarith
  apply a.two hK (filter_subset _ _)
  intro x hx y hy
  obtain ⟨hx', hg, _⟩ := mem_filter.mp hx
  have hyp := (mem_filter.mp hy).2.2
  calc
    y ≤ K ^ 4 * (K * base K * x) := hyp.trans (by gcongr)
    _ = K ^ 11 * x := by unfold base; ring
    _ ≤ base K ^ 2 * x := by
      rw [base, ← pow_mul]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by linarith : 1 ≤ K) (by decide)) (a.pos x hx').le

theorem Scales.forbidden_card (a : Scales K D T) (hK : 2 ≤ K) (t : ℝ) :
    #(forbidden K D T t) ≤ 2 + #(near K D t) * 2 := by
  apply (card_union_le _ _).trans
  apply Nat.add_le_add
  · apply a.two hK (filter_subset _ _)
    intro x hx y hy
    exact (mem_filter.mp hy).2.1.le.trans (mem_filter.mp hx).2.2
  · apply card_biUnion_le.trans
    exact (sum_le_card_nsmul _ _ 2 fun u _ => a.lower_card hK (gap D u)).trans
      (by simp)

private theorem preceding (D : Finset ℝ) (u x : ℝ) (hx : x ∈ D) (hxu : x < u) :
    ∃ z ∈ D, x ≤ z ∧ z < u ∧ gap D u = u - z := by
  let A := D.filter (· < u)
  have ha : x ∈ A := mem_filter.mpr ⟨hx, hxu⟩
  have ne : A.Nonempty := ⟨x, ha⟩
  obtain ⟨h₁, h₂⟩ := mem_filter.mp (A.max'_mem ne)
  exact ⟨A.max' ne, h₁, A.le_max' x ha, h₂, dite_eq_left ne⟩

private theorem sum_gaps (x y : ℝ) (hx : x ∈ D) (hy : y ∈ D) (hs : 0 < s)
    (tiny : ∀ u ∈ D, x < u → u ≤ y → K ^ 4 * gap D u < s) :
    K ^ 4 * (y - x) ≤ (#D : ℝ) * s := by
  suffices aux : ∀ n : ℕ, ∀ v ∈ D, v ≤ y → #(D.filter (· ≤ v)) ≤ n →
      K ^ 4 * (v - x) ≤ n * s from aux #D y hy le_rfl (card_filter_le _ _)
  intro n
  induction n with
  | zero =>
    intro v hv _ h
    have := card_pos.mpr (show (D.filter (· ≤ v)).Nonempty from
      ⟨v, mem_filter.mpr ⟨hv, le_rfl⟩⟩)
    omega
  | succ n ih =>
    intro v hv hvy h
    by_cases hle : v ≤ x
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (sub_nonpos.mpr hle)).trans (by positivity)
    obtain ⟨z, hz, _, hzv, he⟩ := preceding D v x hx (lt_of_not_ge hle)
    have hlt : #(D.filter (· ≤ z)) < #(D.filter (· ≤ v)) := by
      apply card_lt_card
      constructor
      · intro w hw
        obtain ⟨hw', hwz⟩ := mem_filter.mp hw
        exact mem_filter.mpr ⟨hw', hwz.trans hzv.le⟩
      · intro hh
        exact hzv.not_ge (mem_filter.mp (hh (mem_filter.mpr ⟨hv, le_rfl⟩))).2
    have step := tiny v hv (lt_of_not_ge hle) hvy
    rw [he] at step
    push_cast
    linarith [ih z hz (hzv.le.trans hvy) (by omega)]

/-- Distances after a center substitution at a compatible smaller scale
can increase by only a small fraction of that scale. -/
theorem perturb (hK : 2 ≤ K) (hs : 0 < s)
    (hsT : s ∈ T) (hst : s < t) (ok : s ∉ forbidden K D T t)
    {x y : ℝ} (hx : x ∈ D) (hy : y ∈ D)
    (htx : t ≤ x) (hxt : x ≤ base K * t) (hyx : y ≤ x + K * base K * s) :
    K ^ 4 * (y - x) ≤ (#D : ℝ) * s := by
  have far : base K ^ 2 * s < t :=
    lt_of_not_ge fun h => ok (mem_union_left _ (mem_filter.mpr ⟨hsT, hst, h⟩))
  have small : K * base K * s ≤ t := by
    refine le_trans ?_ far.le
    rw [sq]
    have hkb : K ≤ base K := by
      simpa only [base, pow_one] using (pow_le_pow_right₀ (by linarith : 1 ≤ K)
        (show 1 ≤ 6 by decide))
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hkb (base_pos hK).le) hs.le
  apply sum_gaps x y hx hy hs
  intro u hu hxu huy
  obtain ⟨z, _, hxz, _, he⟩ := preceding D u x hx hxu
  have hnear : u ∈ near K D t := by
    refine mem_filter.mpr ⟨hu, htx.trans hxu.le, ?_⟩
    linarith
  by_contra! h
  exact ok (mem_union_right _ (mem_biUnion.mpr
    ⟨u, hnear, mem_filter.mpr ⟨hsT, by linarith, h⟩⟩))

end
end TruthMines.FewDistances
