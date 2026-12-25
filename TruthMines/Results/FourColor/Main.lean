module

public import TruthMines.Results.FourColor.Symmetry
public import TruthMines.Results.FourColor.Contraction

/-!
# An embedding of one-dependent four-colorings into two-dependent three-colorings

Holroyd and Liggett, *Finitely dependent coloring*, Forum Math. Pi 4
(2016), e9, open problem (i), ask whether each of these stationary laws
is unique. Their Theorem 4(v) relates the two specific examples by
conditioning. Here the domain consists of **all** one-dependent proper
four-coloring laws. Only stationarity, properness, one-dependence and
the usual probability axioms for word probabilities are assumed.

The map uses the slope of an avoidance weight. For injectivity, the
image fixes the probability of every word beginning in 0 and otherwise
avoiding 0, given the shorter probabilities. The gap equation eliminates
the avoidance restriction, and double-swap invariance allows every
starting color. Thus uniqueness for the second question would imply
uniqueness for the first.
-/

@[expose] public section


namespace TruthMines.Results.FourColor

variable {p r : List Color → ℝ}

private theorem lift_surj (w : List Color) (hw : 0 ∉ w) :
    ∃ v, liftWord v = w := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons i w ih =>
    simp only [List.mem_cons, not_or] at hw
    obtain ⟨v, rfl⟩ := ih hw.2
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero (Ne.symm hw.1)
    exact ⟨j :: v, rfl⟩

private theorem zero_start (hp : OneDependent p) (hr : OneDependent r)
    (e : contract p = contract r) (n : ℕ)
    (ih : ∀ w : List Color, w.length ≤ n → p w = r w)
    (w : List Color) (hw : w.length = n) : p (0 :: w) = r (0 :: w) := by
  apply sub_eq_zero.mp
  refine remove_letter (fun v => p (0 :: v) - r (0 :: v)) 0 n ?_ ?_ w hw
  · intro u v huv
    change ∑ j : Color, (p ((0 :: u) ++ j :: v) - r ((0 :: u) ++ j :: v)) = 0
    rw [Finset.sum_sub_distrib, hp.gap, hr.gap, ih (0 :: u) (by simp; omega),
      ih v (by omega), sub_self]
  · intro v hv h0
    obtain ⟨u, rfl⟩ := lift_surj v h0
    have same := congrFun e u
    rw [contract, contract] at same
    have diff := mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)) same
    linarith [ih _ hv.le]

private theorem all_starts (hp : OneDependent p) (hr : OneDependent r) (n : ℕ)
    (hz : ∀ w : List Color, w.length = n → p (0 :: w) = r (0 :: w))
    (i : Color) (w : List Color) (hw : w.length = n) : p (i :: w) = r (i :: w) := by
  by_cases hi : i = 0
  · exact hi ▸ hz w hw
  let q : Labeling := (Equiv.swap 1 i).trans (Equiv.swap 0 i)
  have e₀ : q 0 = i := by
    simp only [q, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne
      (show (0 : Color) ≠ 1 by decide) (Ne.symm hi), Equiv.swap_apply_left]
  have e₁ : flipPairs q 0 = 0 := by
    change q 1 = 0
    simp [q]
  have swap (f : List Color → ℝ) (hf : OneDependent f) :
      f (i :: w) = f (0 :: (w.map q.symm).map (flipPairs q)) := by
    simpa [e₀, e₁, List.map_map, Function.comp_def] using
      hf.double_swap q (0 :: w.map q.symm)
  rw [swap p hp, swap r hr, hz _ (by simpa using hw)]

theorem contract_injective (hp : OneDependent p) (hr : OneDependent r)
    (e : contract p = contract r) : p = r := by
  suffices eq : ∀ n : ℕ, ∀ w : List Color, w.length = n → p w = r w from
    funext fun w => eq _ w rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hw
    cases w with
    | nil => rw [hp.empty, hr.empty]
    | cons i w =>
      simp only [List.length_cons] at hw
      subst n
      exact all_starts hp hr w.length
        (zero_start hp hr e _ (fun u hu => ih u.length (by omega) u rfl)) i w rfl

/-- An injective map of the full stationary cylinder-law spaces in open
problem (i) of Holroyd and Liggett. In particular any two distinct laws
in the first question give two distinct laws in the second. -/
noncomputable def coloringEmbedding :
    {p // OneDependent p} ↪ {q // TwoDependent q} where
  toFun p := ⟨contract p.val, p.property.contract_law⟩
  inj' := by
    intro p r e
    exact Subtype.ext (contract_injective p.property r.property (congrArg Subtype.val e))

/-- The second uniqueness question implies the first. -/
theorem uniqueness_of_three (unique : ∀ a b, TwoDependent a → TwoDependent b → a = b)
    (hp : OneDependent p) (hr : OneDependent r) : p = r := by
  let x := coloringEmbedding ⟨p, hp⟩
  let y := coloringEmbedding ⟨r, hr⟩
  have e : x = y := Subtype.ext (unique _ _ x.property y.property)
  exact congrArg Subtype.val (coloringEmbedding.injective e)

end TruthMines.Results.FourColor
