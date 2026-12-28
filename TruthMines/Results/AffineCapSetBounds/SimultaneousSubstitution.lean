module

public import TruthMines.Results.AffineCapSetBounds.HillAndCalderbankIngredients

/-!
# Simultaneous substitution in ternary caps

Evaluate a separating list of linear forms on each point. For the first `k` forms,
replace the value by the corresponding part of the Hill triple, giving the large
part to value one. Keep the remaining values as single coordinates. The same
substitution on three sets preserves avoidance of mixed zero sums, so that one
can still assemble the three transformed layers into a cap.

The size is a sum over the original set. Each hit on a selected affine hyperplane
contributes a factor of 80, each miss a factor of 32. In particular it matters
how the hyperplanes intersect, even when they all have the same size.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.AffineCapSetBounds.Simultaneous

variable {n : ℕ}

def form (a x : TernarySpace n) : ZMod 3 := ∑ i, a i * x i

def Separates (rows : List (TernarySpace n)) : Prop :=
  ∀ x, (∀ a ∈ rows, form a x = 0) → x = 0

private lemma form_sum (a x y z : TernarySpace n) :
    form a (x + y + z) = form a x + form a y + form a z := by
  simp only [form, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- A positive budget spends one substitution on the current form. -/
abbrev blockWidth : ℕ → ℕ
  | 0 => 1
  | _ + 1 => 6

def block : (k : ℕ) → ZMod 3 → Finset (TernarySpace (blockWidth k))
  | 0, t => {scalarVec t}
  | _ + 1, t => selectTriple hillSparseSet evenCubeSet oddCubeSet (t - 1)

private lemma block_cap (k : ℕ) (t : ZMod 3) : IsCapSet (block k t) := by
  cases k with
  | zero =>
    intro x hx y hy z hz _
    simp only [block, Finset.mem_singleton] at hx hy hz
    exact ⟨hx.trans hy.symm, hy.trans hz.symm⟩
  | succ k => exact hill_isPairwiseCapTriple.cap_select (t - 1)

private lemma block_sum {k : ℕ} {a b c : ZMod 3}
    {u v w : TernarySpace (blockWidth k)}
    (hu : u ∈ block k a) (hv : v ∈ block k b) (hw : w ∈ block k c)
    (hs : u + v + w = 0) : a + b + c = 0 := by
  cases k with
  | zero =>
    simp only [block, Finset.mem_singleton] at hu hv hw
    subst u v w
    exact congrFun hs (0 : Fin 1)
  | succ k =>
    have h := hill_isPairwiseCapTriple.index_sum_eq_zero hu hv hw hs
    have e : ∀ i j l : ZMod 3, i - 1 + (j - 1) + (l - 1) = i + j + l := by decide
    rwa [e] at h

private lemma block_card (k : ℕ) (t : ZMod 3) :
    (block (k + 1) t).card = if t = 1 then 80 else 32 := by
  simp only [block, selectTriple, sub_eq_zero]
  split
  · exact card_hillSparseSet
  · split
    · exact card_evenCubeSet
    · exact card_oddCubeSet

abbrev width : List (TernarySpace n) → ℕ → ℕ
  | [], _ => 0
  | _ :: rows, k => blockWidth k + width rows (k - 1)

/-- All possible replacements of one source point. -/
def fiber (x : TernarySpace n) :
    (rows : List (TernarySpace n)) → (k : ℕ) → Finset (TernarySpace (width rows k))
  | [], _ => {0}
  | a :: rows, k => concatSet (block k (form a x)) (fiber x rows (k - 1))

lemma fiber_cap (x : TernarySpace n) (rows : List (TernarySpace n)) (k : ℕ) :
    IsCapSet (fiber x rows k) := by
  induction rows generalizing k with
  | nil =>
    intro u hu v hv w hw _
    simp only [fiber, Finset.mem_singleton] at hu hv hw
    exact ⟨hu.trans hv.symm, hv.trans hw.symm⟩
  | cons a rows ih => exact concatSet_isCapSet (block_cap k (form a x)) (ih (k - 1))

private lemma fiber_forms {x y z : TernarySpace n} {rows : List (TernarySpace n)} {k : ℕ}
    {u v w : TernarySpace (width rows k)}
    (hu : u ∈ fiber x rows k) (hv : v ∈ fiber y rows k) (hw : w ∈ fiber z rows k)
    (hs : u + v + w = 0) : ∀ a ∈ rows, form a (x + y + z) = 0 := by
  induction rows generalizing k with
  | nil => simp
  | cons a rows ih =>
    rcases mem_concatSet.mp hu with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    rcases mem_concatSet.mp hv with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
    rcases mem_concatSet.mp hw with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · rw [form_sum]
      exact block_sum hu₁ hv₁ hw₁ (by simpa using leftProj_zero_sum hs)
    · exact ih hu₂ hv₂ hw₂ (by simpa using rightProj_zero_sum hs) b hb

def weight (rows : List (TernarySpace n)) (k : ℕ) (x : TernarySpace n) : ℕ :=
  ((rows.take k).map fun a => if form a x = 1 then 80 else 32).prod

lemma fiber_card (x : TernarySpace n) (rows : List (TernarySpace n)) (k : ℕ) :
    (fiber x rows k).card = weight rows k x := by
  induction rows generalizing k with
  | nil => simp [fiber, weight]
  | cons a rows ih =>
    rw [fiber, card_concatSet, ih]
    cases k with
    | zero => simp [block, weight]
    | succ k => rw [block_card k (form a x)]; simp [weight]

def expand (rows : List (TernarySpace n)) (k : ℕ) (S : Finset (TernarySpace n)) :
    Finset (TernarySpace (width rows k)) :=
  S.biUnion fun x => fiber x rows k

variable {rows : List (TernarySpace n)} {S T U : Finset (TernarySpace n)}

theorem expand_cap (h : Separates rows) (k : ℕ) (hS : IsCapSet S) :
    IsCapSet (expand rows k S) := by
  intro u hu v hv w hw hs
  rcases Finset.mem_biUnion.mp hu with ⟨x, hx, hu⟩
  rcases Finset.mem_biUnion.mp hv with ⟨y, hy, hv⟩
  rcases Finset.mem_biUnion.mp hw with ⟨z, hz, hw⟩
  obtain ⟨rfl, rfl⟩ := hS x hx y hy z hz (h _ (fiber_forms hu hv hw hs))
  exact fiber_cap x rows k u hu v hv w hw hs

theorem expand_avoid (h : Separates rows) (k : ℕ)
    (hSTU : ∀ x ∈ S, ∀ y ∈ T, ∀ z ∈ U, x + y + z ≠ 0) :
    ∀ u ∈ expand rows k S, ∀ v ∈ expand rows k T, ∀ w ∈ expand rows k U, u + v + w ≠ 0 := by
  intro u hu v hv w hw hs
  rcases Finset.mem_biUnion.mp hu with ⟨x, hx, hu⟩
  rcases Finset.mem_biUnion.mp hv with ⟨y, hy, hv⟩
  rcases Finset.mem_biUnion.mp hw with ⟨z, hz, hw⟩
  exact hSTU x hx y hy z hz (h _ (fiber_forms hu hv hw hs))

theorem expand_card (h : Separates rows) (k : ℕ) (S : Finset (TernarySpace n)) :
    (expand rows k S).card = ∑ x ∈ S, weight rows k x := by
  rw [expand, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun x _ => fiber_card x rows k
  intro x _ y _ hxy
  apply Finset.disjoint_left.mpr
  intro u hu hv
  have hs : u + u + u = 0 := funext fun i => zmod3_add_self_three (u i)
  exact hxy (ternarySpace_eq_of_two_add_eq_zero (h _ (fiber_forms hu hu hv hs))).symm

end TruthMines.Results.AffineCapSetBounds.Simultaneous
