import TruthMines.FourColor.Main

/-!
# Equivalence of the two critical coloring problems

Holroyd and Liggett, *Finitely dependent coloring*, open problem (i).
The inverse to `contract` starts with a uniform four-color state. At a
three-color symbol i, take a fair step along one of the two edges outside
matching i in the one-factorization of K₄. Two successive distinct symbols
give exactly one path to each endpoint, which shortens dependence by one.
-/

namespace TruthMines.FourColor
noncomputable section

/-- Each matching pairs 0 with i+1, and pairs the two remaining vertices.
Use the four-cycle complementary to that matching. -/
def allowed (a b : Color) (i : Tri) : ℕ :=
  if a ≠ b ∧ decide (a = 0 ∨ a = i.succ) ≠ decide (b = 0 ∨ b = i.succ) then 1 else 0

/-- Sum over input words compatible with the
specified four-color path, multiplying by 1/2 for each step. -/
def pathWeight : Color → List Color → (List Tri → ℝ) → ℝ
  | _, [], f => f []
  | a, b :: w, f => (∑ i : Tri, (allowed a b i : ℝ) *
      pathWeight b w (fun v => f (i :: v))) / 2

/-- The four-color law obtained by starting the walk uniformly. -/
def expand (q : List Tri → ℝ) : List Color → ℝ
  | [] => 1
  | a :: w => pathWeight a w q / 4

variable {q : List Tri → ℝ} {p : List Color → ℝ}

private theorem exits : ∀ a i, ∑ b : Color, allowed a b i = 2 := by decide
private theorem enters : ∀ b i, ∑ a : Color, allowed a b i = 2 := by decide

/-- Two distinct successive matchings give the uniform transition. -/
private theorem routes : ∀ a b i j, i ≠ j →
    ∑ c : Color, allowed a c i * allowed c b j = 1 := by decide

private theorem path_nonneg (a : Color) (w : List Color) (f : List Tri → ℝ)
    (hf : ∀ v, 0 ≤ f v) : 0 ≤ pathWeight a w f := by
  induction w generalizing a f with
  | nil => exact hf []
  | cons b w ih =>
    rw [pathWeight]
    exact div_nonneg (Finset.sum_nonneg fun i _ =>
      mul_nonneg (Nat.cast_nonneg _) (ih b _ fun v => hf (i :: v))) (by norm_num)

private theorem path_zero (a : Color) (w : List Color) :
    pathWeight a w (fun _ => 0) = 0 := by
  induction w generalizing a with
  | nil => rfl
  | cons => simp [pathWeight, *]

private theorem path_repeat (a : Color) (u v : List Color) (b : Color)
    (f : List Tri → ℝ) : pathWeight a (u ++ b :: b :: v) f = 0 := by
  induction u generalizing a f with
  | nil => simp [pathWeight, allowed]
  | cons c u ih =>
    rw [List.cons_append, pathWeight]
    simp only [ih, mul_zero, Finset.sum_const_zero, zero_div]

private theorem path_sum {α : Type} [Fintype α] (a : Color) (w : List Color)
    (f : α → List Tri → ℝ) :
    ∑ i, pathWeight a w (f i) = pathWeight a w (fun v => ∑ i, f i v) := by
  induction w generalizing a f with
  | nil => rfl
  | cons b w ih =>
    simp only [pathWeight, div_eq_mul_inv, ← Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, fun j => ih b (fun i v => f i (j :: v))]

private theorem path_mul (a : Color) (w : List Color) (x : ℝ)
    (f : List Tri → ℝ) :
    pathWeight a w (fun v => x * f v) = x * pathWeight a w f := by
  induction w generalizing a f with
  | nil => rfl
  | cons b w ih =>
    rw [pathWeight, pathWeight, ← mul_div_assoc, Finset.mul_sum]
    simp only [ih, mul_left_comm x]

private theorem two_step (a b : Color) (w : List Color) (f : List Tri → ℝ)
    (hf : ∀ i v, f (i :: i :: v) = 0) :
    ∑ c, pathWeight a (c :: b :: w) f =
      pathWeight b w (fun v => ∑ i, ∑ j, f (i :: j :: v)) / 4 := by
  simp only [pathWeight, div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]
  have entry (i j : Tri) :
      ∑ c, (allowed a c i : ℝ) *
        ((allowed c b j : ℝ) * pathWeight b w (fun v => f (i :: j :: v))) =
        pathWeight b w (fun v => f (i :: j :: v)) := by
    by_cases h : i = j
    · subst j
      simp only [hf, path_zero, mul_zero, Finset.sum_const_zero]
    · simp only [← mul_assoc, ← Finset.sum_mul, ← Nat.cast_mul, ← Nat.cast_sum,
        routes a b i j h, Nat.cast_one, one_mul]
  have row (i : Tri) :
      ∑ c, (allowed a c i : ℝ) *
        ((∑ j, (allowed c b j : ℝ) * pathWeight b w (fun v => f (i :: j :: v))) * 2⁻¹) =
        pathWeight b w (fun v => ∑ j, f (i :: j :: v)) * 2⁻¹ := by
    simp only [← mul_assoc, ← Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [entry, path_sum b w (fun j v => f (i :: j :: v))]
  simp only [row, ← Finset.sum_mul, path_sum b w (fun i v => ∑ j, f (i :: j :: v))]
  ring

private theorem close_left (h : TwoDependent q) (b : Color) (w : List Color) :
    ∑ a, pathWeight a (b :: w) q = pathWeight b w q := by
  have e : (fun v => ∑ i, q (i :: v)) = q := funext h.left
  simp only [pathWeight, div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← Nat.cast_sum, enters, Nat.cast_ofNat, ← Finset.mul_sum,
    path_sum b w (fun i v => q (i :: v)), e]
  ring

private theorem close_right (h : TwoDependent q) (u : List Tri) (a : Color) :
    ∑ b, pathWeight a [b] (fun v => q (u ++ v)) = q u := by
  simp only [pathWeight, div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← Nat.cast_sum, exits, Nat.cast_ofNat, ← Finset.mul_sum, h.right]
  ring

private theorem path_gap (h : TwoDependent q) (a : Color) (u v : List Color)
    (t : List Tri) :
    ∑ c, pathWeight a (u ++ c :: v) (fun w => q (t ++ w)) =
      pathWeight a u (fun w => q (t ++ w)) * expand q v := by
  induction u generalizing a t with
  | nil =>
    cases v with
    | nil => simpa [pathWeight, expand] using close_right h t a
    | cons b v =>
      simp only [List.nil_append]
      rw [two_step a b v (fun w => q (t ++ w)) (fun i w => h.proper t w i)]
      simp only [h.gap, path_mul, pathWeight, List.append_nil, expand]
      ring
  | cons b u ih =>
    simp only [List.cons_append, pathWeight, div_eq_mul_inv, ← Finset.sum_mul]
    rw [Finset.sum_comm]
    have step (i : Tri) :
        ∑ c, pathWeight b (u ++ c :: v) (fun w => q (t ++ i :: w)) =
          pathWeight b u (fun w => q (t ++ i :: w)) * expand q v := by
      simpa using ih b (t ++ [i])
    simp only [← Finset.mul_sum, step, ← mul_assoc, ← Finset.sum_mul]
    ring

theorem TwoDependent.expand_law (h : TwoDependent q) : OneDependent (expand q) where
  empty := rfl
  nonneg w := by
    cases w with
    | nil => exact zero_le_one
    | cons a w => exact div_nonneg (path_nonneg a w q h.nonneg) (by norm_num)
  proper u v i := by
    cases u with
    | nil => simp [expand, pathWeight, allowed]
    | cons a u => simp only [List.cons_append, expand, path_repeat, zero_div]
  gap u v := by
    cases u with
    | nil =>
      cases v with
      | nil => norm_num [expand, pathWeight, h.empty, Fin.sum_univ_four]
      | cons b v =>
        simp only [List.nil_append, expand, one_mul, div_eq_mul_inv, ← Finset.sum_mul,
          close_left h]
    | cons a u =>
      have e := path_gap h a u v []
      simp only [List.nil_append] at e
      simp only [List.cons_append, expand, div_eq_mul_inv, ← Finset.sum_mul, e]
      ring

/-- For distinct nonzero vertices i+1, j+1 the permitted symbols are i and j.
If i was just used, properness leaves only j. -/
private theorem follow (h : TwoDependent q) (i : Tri) (w t : List Tri) :
    2 ^ w.length * pathWeight i.succ (liftWord w) (fun v => q (t ++ i :: v)) =
      q (t ++ i :: w) := by
  induction w generalizing i t with
  | nil => simp [liftWord, pathWeight]
  | cons j w ih =>
    change 2 ^ (w.length + 1) *
      pathWeight i.succ (j.succ :: liftWord w) (fun v => q (t ++ i :: v)) = _
    by_cases hij : i = j
    · subst j
      simp [pathWeight, h.proper, allowed]
    have hj : allowed i.succ j.succ j = 1 :=
      (show ∀ i j : Tri, i ≠ j → allowed i.succ j.succ j = 1 by decide) i j hij
    have e (k : Tri) (_ : k ∈ Finset.univ) (hne : k ≠ j) :
        (allowed i.succ j.succ k : ℝ) *
          pathWeight j.succ (liftWord w) (fun v => q (t ++ i :: k :: v)) = 0 := by
      by_cases hk : k = i
      · subst k
        simp only [h.proper, path_zero, mul_zero]
      have hzero := (show ∀ i j k : Tri, k ≠ i → k ≠ j → allowed i.succ j.succ k = 0
        by decide) i j k hk hne
      rw [hzero, Nat.cast_zero, zero_mul]
    rw [pathWeight, Finset.sum_eq_single j e (by simp), hj, Nat.cast_one, one_mul, pow_succ]
    have step := ih j (t ++ [i])
    simp only [List.append_assoc, List.cons_append, List.nil_append] at step
    linarith

/-- Subtracting twice the weight with a preceding zero selects the first input
symbol. The remaining factors of two cancel along the path. -/
theorem TwoDependent.contract_expand (h : TwoDependent q) : contract (expand q) = q := by
  funext w
  cases w with
  | nil => norm_num [contract, expand, liftWord, pathWeight, h.empty]
  | cons i w =>
    let f := fun j : Tri => pathWeight i.succ (liftWord w) (fun v => q (j :: v))
    have full : ∑ j, f j = pathWeight i.succ (liftWord w) q := by
      unfold f
      rw [path_sum _ _ (fun j v => q (j :: v)), show (fun v => ∑ j, q (j :: v)) = q
        from funext h.left]
    have cut : ∑ j, (allowed 0 i.succ j : ℝ) * f j + f i = ∑ j, f j := by
      have hh : ∀ i j : Tri, allowed 0 i.succ j = if i = j then 0 else 1 := by decide
      have one (j : Tri) : (allowed 0 i.succ j : ℝ) * f j + (if i = j then f j else 0) = f j := by
        by_cases he : i = j <;> simp [hh, he]
      simpa only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        using Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => one j)
    have recover : 2 ^ w.length * f i = q (i :: w) := by
      simpa only [List.nil_append] using follow h i w []
    change 2 ^ (w.length + 1 + 1) *
      (pathWeight i.succ (liftWord w) q / 4 -
        2 * (((∑ j, (allowed 0 i.succ j : ℝ) * f j) / 2) / 4)) = _
    rw [← full, ← cut, pow_succ, pow_succ, ← recover]
    ring

theorem OneDependent.expand_contract (h : OneDependent p) : expand (contract p) = p :=
  contract_injective h.contract_law.expand_law h h.contract_law.contract_expand

/-- A bijection of the full stationary cylinder-law spaces. -/
def coloringEquiv : {p // OneDependent p} ≃ {q // TwoDependent q} where
  toFun p := ⟨contract p.val, p.property.contract_law⟩
  invFun q := ⟨expand q.val, q.property.expand_law⟩
  left_inv p := Subtype.ext p.property.expand_contract
  right_inv q := Subtype.ext q.property.contract_expand

/-- The two uniqueness questions in Holroyd–Liggett (i) are equivalent. -/
theorem uniqueness_iff :
    (∀ p r, OneDependent p → OneDependent r → p = r) ↔
    (∀ q s, TwoDependent q → TwoDependent s → q = s) := by
  constructor
  · intro hu q s hq hs
    simpa only [hq.contract_expand, hs.contract_expand] using
      congrArg contract (hu _ _ hq.expand_law hs.expand_law)
  · intro hu p r hp hr
    exact uniqueness_of_three hu hp hr

end
end TruthMines.FourColor
