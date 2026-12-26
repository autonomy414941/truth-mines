module

public import TruthMines.Results.OrientedSiteSurvival.Sweep

/-!
# Upper bound on the critical probability for oriented site percolation

The finite hypotheses of `oriented_site_survival` are discharged by
the integer replay in certificates/oriented-site-survival.
-/

@[expose] public section

namespace TruthMines.Results.OrientedSiteSurvival

noncomputable section

variable {d : Table} {p : ℝ}

lemma empty_row (hb : d.Boundary) {w : Row} (hw : true ∉ w) :
    d.backward w = e 0 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp at hw
    rw [Table.backward, ih hw.2, hw.1, hb.dry]

lemma reaches_succ (n : ℕ) :
    reaches p (n+1) = fun v => generation p v (reaches p n) := by rfl

lemma reaches_decreasing (hp : 0 ≤ p) (hp' : p ≤ 1) (n : ℕ) (w : Row) :
    reaches p (n+1) w ≤ reaches p n w := by
  induction n generalizing w with
  | zero =>
    by_cases hw : true ∈ w
    · rw [reaches, reaches, ite_eq_left hw]
      apply le_trans _ (generation_const (p := p) w 1).le
      apply generation_le hp hp'
      intro v
      rw [reaches]
      split <;> norm_num
    have dry (u : Row) (hu : true ∉ u) (f : Row → ℝ)
        (hf : ∀ v, true ∉ v → f v = 0) : scan p false u f = 0 := by
      induction u generalizing f with
      | nil => exact hf [] (by simp)
      | cons b u ih =>
        simp at hu
        rw [scan, hu.1, Bool.or_self, coin_dry]
        exact ih hu.2 _ (fun v hv => hf _ (by simp [hv]))
    rw [reaches, reaches, ite_eq_right hw, generation,
      dry _ (by simp [hw]) _ (by intro v hv; simp [reaches, hv])]
  | succ n ih =>
    rw [reaches_succ, reaches_succ]
    exact generation_le hp hp' _ ih

lemma even_bound (h : d.Tests p) (m : ℕ) (w : Row) :
    1 - d.potential w ≤ reaches p (2*m) w := by
  induction m generalizing w with
  | zero =>
    rw [Nat.mul_zero, reaches]
    split
    · exact sub_le_self _ (Table.potential_nonneg h.cone w)
    · rename_i hw
      simp [Table.potential, empty_row h.bound hw]
  | succ m ih =>
    rw [Nat.mul_succ, reaches_succ, reaches_succ]
    calc
      _ ≤ 1 - generation p w (fun v => generation p v d.potential) :=
        sub_le_sub_left (Table.drift h w) _
      _ = generation p w (fun v => generation p v (fun z => 1 - d.potential z)) := by
        simp only [generation_sub, generation_const]
      _ ≤ _ := generation_le h.nonneg h.prob _ fun v => generation_le h.nonneg h.prob _ ih

theorem finite_survival (h : d.Tests p) (n : ℕ) :
    1 / 2 ≤ reaches p n [true] := by
  have ha : Antitone fun k => reaches p k [true] :=
    antitone_nat_of_succ_le fun k => reaches_decreasing h.nonneg h.prob k _
  have hw : d.potential [true] ≤ 1 / 2 := h.bound.wet
  exact le_trans (by linarith : 1 / 2 ≤ 1 - d.potential [true])
    ((even_bound h n _).trans (ha (by omega : n ≤ 2*n)))

/-- Conditional on a wet origin, survival at p = 577/800 is at least 1/2.
The critical site probability on the oriented square lattice is at most p. -/
theorem oriented_site_survival_proof (d : Table) (h : d.Tests (577 / 800)) :
    1 / 2 ≤ survival (577 / 800) ∧ critical ≤ 577 / 800 := by
  have hs : 1 / 2 ≤ survival (577 / 800) :=
    le_csInf (Set.range_nonempty _) (by
      rintro _ ⟨n, rfl⟩
      exact finite_survival h n)
  refine ⟨hs, csInf_le ?_ (show 577 / 800 ∈ {p : ℝ | 0 ≤ p ∧ p ≤ 1 ∧ 0 < survival p} from
    ⟨h.nonneg, h.prob, lt_of_lt_of_le (by norm_num) hs⟩)⟩
  exact ⟨0, fun _ hw => hw.1⟩

end

end TruthMines.Results.OrientedSiteSurvival
