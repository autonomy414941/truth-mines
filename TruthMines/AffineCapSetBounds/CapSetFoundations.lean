import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Algebraic Foundations of Affine Ternary Cap Sets and Noncentral Coordinate Substitution

Pure-kernel algebraic foundations over `ZMod 3` for noncentral pairwise-cap coordinate
substitution, dual-factor hyperplane section tracking, and affine-centroid reflection-lift
rigidity in `AG(d, 3)`.
-/

set_option autoImplicit false

namespace TruthMines.AffineCapSetBounds

/-- The `d`-dimensional affine space `AG(d, 3) = (ZMod 3)^d`. -/
abbrev TernarySpace (d : ℕ) := Fin d → ZMod 3

/-- A finite subset `S ⊆ AG(d, 3)` is a **cap set** if every zero-sum triple in `S` is constant. -/
def IsCapSet {d : ℕ} (S : Finset (TernarySpace d)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x + y + z = 0 → x = y ∧ y = z

/-- Over `ZMod 3`, `a + a + b = 0` forces `b = a`. -/
lemma zmodThree_eq_of_two_add_eq_zero : ∀ a b : ZMod 3, a + a + b = 0 → b = a := by
  decide

/-- Over `ZMod 3`, `a + b + c = 0` implies `c = -(a + b)`. -/
lemma zmodThree_eq_neg_add_of_sum_eq_zero : ∀ a b c : ZMod 3, a + b + c = 0 → c = -(a + b) := by
  decide

/-- Over `ZMod 3`, three pairwise distinct scalars sum to `0`. -/
lemma zmodThree_sum_eq_zero_of_pairwise_ne :
    ∀ a b c : ZMod 3, a ≠ b → b ≠ c → a ≠ c → a + b + c = 0 := by
  decide

/-- Over `ZMod 3`, `b + b + b = 0` for every scalar `b`. -/
lemma zmodThree_add_self_three : ∀ b : ZMod 3, b + b + b = 0 := by
  decide

/-- Over `ZMod 3`, nonzero elements cancel by multiplication. -/
lemma zmodThree_mul_right_eq_zero : ∀ c b : ZMod 3, c ≠ 0 → c * b = 0 → b = 0 := by
  decide

/-- Over `ZMod 3`, three nonzero scalars summing to `0` must all be equal. -/
lemma zmodThree_all_eq_of_nonzero_sum_zero :
    ∀ a b c : ZMod 3, a ≠ 0 → b ≠ 0 → c ≠ 0 → a + b + c = 0 → a = b ∧ b = c := by
  decide

/-- Vector version: over `(Fin d → ZMod 3)`, `x + x + z = 0` forces `z = x`. -/
lemma ternarySpace_eq_of_two_add_eq_zero {d : ℕ} {x z : TernarySpace d}
    (h : x + x + z = 0) : z = x := by
  funext i
  exact zmodThree_eq_of_two_add_eq_zero (x i) (z i) (congrFun h i)

/-- `IsCapSet S` is equivalent to having no distinct pair `x ≠ y` in `S` with `-(x + y) ∈ S`. -/
theorem isCapSet_iff_forall_ne {d : ℕ} (S : Finset (TernarySpace d)) :
    IsCapSet S ↔ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → -(x + y) ∉ S := by
  constructor
  · intro hCap x hx y hy hne hneg
    have hsum : x + y + -(x + y) = 0 := add_neg_cancel (x + y)
    exact hne (hCap x hx y hy (-(x + y)) hneg hsum).1
  · intro hNo x hx y hy z hz hsum
    by_cases hxy : x = y
    · subst hxy
      exact ⟨rfl, (ternarySpace_eq_of_two_add_eq_zero hsum).symm⟩
    · exfalso
      have hz_eq : z = -(x + y) := by
        funext i
        exact zmodThree_eq_neg_add_of_sum_eq_zero (x i) (y i) (z i) (congrFun hsum i)
      rw [hz_eq] at hz
      exact hNo x hx y hy hxy hz

/-- Monotonicity of `IsCapSet` under subset inclusion. -/
lemma IsCapSet.subset {d : ℕ} {S T : Finset (TernarySpace d)}
    (hT : IsCapSet T) (hST : S ⊆ T) : IsCapSet S :=
  fun x hx y hy z hz hsum => hT x (hST hx) y (hST hy) z (hST hz) hsum

/-! ## Concatenation and Direct Products -/

/-- Concatenate `u ∈ AG(m, 3)` and `v ∈ AG(r, 3)` into `AG(m + r, 3)`. -/
def concatVec {m r : ℕ} (u : TernarySpace m) (v : TernarySpace r) : TernarySpace (m + r) :=
  Fin.addCases u v

/-- Project onto the first `m` coordinates of `AG(m + r, 3)`. -/
def leftProj {m r : ℕ} (w : TernarySpace (m + r)) : TernarySpace m :=
  fun i => w (Fin.castAdd r i)

/-- Project onto the last `r` coordinates of `AG(m + r, 3)`. -/
def rightProj {m r : ℕ} (w : TernarySpace (m + r)) : TernarySpace r :=
  fun j => w (Fin.natAdd m j)

@[simp]
lemma leftProj_concatVec {m r : ℕ} (u : TernarySpace m) (v : TernarySpace r) :
    leftProj (concatVec u v) = u := by
  funext i
  simp [leftProj, concatVec]

@[simp]
lemma rightProj_concatVec {m r : ℕ} (u : TernarySpace m) (v : TernarySpace r) :
    rightProj (concatVec u v) = v := by
  funext j
  simp [rightProj, concatVec]

lemma concatVec_injective {m r : ℕ} :
    Function.Injective (fun p : TernarySpace m × TernarySpace r => concatVec p.1 p.2) := by
  rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h
  have hu : u₁ = u₂ := by simpa using congrArg leftProj h
  have hv : v₁ = v₂ := by simpa using congrArg rightProj h
  exact Prod.ext hu hv

lemma leftProj_zero_sum {m r : ℕ} {w₁ w₂ w₃ : TernarySpace (m + r)}
    (h : w₁ + w₂ + w₃ = 0) : leftProj w₁ + leftProj w₂ + leftProj w₃ = 0 := by
  funext i
  exact congrFun h (Fin.castAdd r i)

lemma rightProj_zero_sum {m r : ℕ} {w₁ w₂ w₃ : TernarySpace (m + r)}
    (h : w₁ + w₂ + w₃ = 0) : rightProj w₁ + rightProj w₂ + rightProj w₃ = 0 := by
  funext j
  exact congrFun h (Fin.natAdd m j)

/-- Setwise concatenation `U × V ⊆ AG(m + r, 3)`. -/
def concatSet {m r : ℕ} (U : Finset (TernarySpace m)) (V : Finset (TernarySpace r)) :
    Finset (TernarySpace (m + r)) :=
  (U ×ˢ V).map ⟨fun p => concatVec p.1 p.2, concatVec_injective⟩

@[simp]
lemma card_concatSet {m r : ℕ} (U : Finset (TernarySpace m)) (V : Finset (TernarySpace r)) :
    (concatSet U V).card = U.card * V.card := by
  simp [concatSet, Finset.card_map, Finset.card_product]

lemma mem_concatSet {m r : ℕ} {U : Finset (TernarySpace m)} {V : Finset (TernarySpace r)}
    {w : TernarySpace (m + r)} :
    w ∈ concatSet U V ↔ ∃ u ∈ U, ∃ v ∈ V, concatVec u v = w := by
  simp only [concatSet, Finset.mem_map, Finset.mem_product, Function.Embedding.coeFn_mk, Prod.exists]
  tauto

/-- Mukhopadhyay's direct product theorem: the concatenation of two cap sets is a cap set. -/
theorem concatSet_isCapSet {m r : ℕ} {U : Finset (TernarySpace m)} {V : Finset (TernarySpace r)}
    (hU : IsCapSet U) (hV : IsCapSet V) : IsCapSet (concatSet U V) := by
  intro w₁ hw₁ w₂ hw₂ w₃ hw₃ hsum
  rcases mem_concatSet.mp hw₁ with ⟨u₁, hu₁, v₁, hv₁, rfl⟩
  rcases mem_concatSet.mp hw₂ with ⟨u₂, hu₂, v₂, hv₂, rfl⟩
  rcases mem_concatSet.mp hw₃ with ⟨u₃, hu₃, v₃, hv₃, rfl⟩
  have hl : u₁ + u₂ + u₃ = 0 := by simpa using leftProj_zero_sum hsum
  have hr : v₁ + v₂ + v₃ = 0 := by simpa using rightProj_zero_sum hsum
  obtain ⟨rfl, rfl⟩ := hU u₁ hu₁ u₂ hu₂ u₃ hu₃ hl
  obtain ⟨rfl, rfl⟩ := hV v₁ hv₁ v₂ hv₂ v₃ hv₃ hr
  exact ⟨rfl, rfl⟩

lemma filter_leftProj_concatSet {m r : ℕ} (U : Finset (TernarySpace m))
    (V : Finset (TernarySpace r)) (p : TernarySpace m → Prop) [DecidablePred p] :
    (concatSet U V).filter (fun w => p (leftProj w)) = concatSet (U.filter p) V := by
  ext w
  simp only [Finset.mem_filter, mem_concatSet]
  constructor
  · rintro ⟨⟨u, hu, v, hv, rfl⟩, hpw⟩
    simp only [leftProj_concatVec] at hpw
    exact ⟨u, ⟨hu, hpw⟩, v, hv, rfl⟩
  · rintro ⟨u, ⟨huU, hpu⟩, v, hv, rfl⟩
    exact ⟨⟨u, huU, v, hv, rfl⟩, by simpa using hpu⟩

lemma filter_rightProj_concatSet {m r : ℕ} (U : Finset (TernarySpace m))
    (V : Finset (TernarySpace r)) (q : TernarySpace r → Prop) [DecidablePred q] :
    (concatSet U V).filter (fun w => q (rightProj w)) = concatSet U (V.filter q) := by
  ext w
  simp only [Finset.mem_filter, mem_concatSet]
  constructor
  · rintro ⟨⟨u, hu, v, hv, rfl⟩, hqw⟩
    simp only [rightProj_concatVec] at hqw
    exact ⟨u, hu, v, ⟨hv, hqw⟩, rfl⟩
  · rintro ⟨u, hu, v, ⟨hvV, hqv⟩, rfl⟩
    exact ⟨⟨u, hu, v, hvV, rfl⟩, by simpa using hqv⟩

/-! ## Pairwise-Cap Triples and Affine Coordinate Splittings -/

/-- Three pairwise disjoint sets `(A₀, A₁, A₂)` in `AG(r, 3)` whose pairwise unions are cap sets. -/
structure IsPairwiseCapTriple {r : ℕ}
    (A₀ A₁ A₂ : Finset (TernarySpace r)) : Prop where
  disjoint_zero_one : Disjoint A₀ A₁
  disjoint_zero_two : Disjoint A₀ A₂
  disjoint_one_two : Disjoint A₁ A₂
  cap_zero_one : IsCapSet (A₀ ∪ A₁)
  cap_zero_two : IsCapSet (A₀ ∪ A₂)
  cap_one_two : IsCapSet (A₁ ∪ A₂)

/-- Select component `A_i` indexed by `i : ZMod 3`. -/
def selectTriple {r : ℕ} (A₀ A₁ A₂ : Finset (TernarySpace r)) (i : ZMod 3) :
    Finset (TernarySpace r) :=
  if i = 0 then A₀ else if i = 1 then A₁ else A₂

@[simp]
lemma selectTriple_zero {r : ℕ} (A₀ A₁ A₂ : Finset (TernarySpace r)) :
    selectTriple A₀ A₁ A₂ 0 = A₀ := rfl

@[simp]
lemma selectTriple_one {r : ℕ} (A₀ A₁ A₂ : Finset (TernarySpace r)) :
    selectTriple A₀ A₁ A₂ 1 = A₁ := rfl

@[simp]
lemma selectTriple_two {r : ℕ} (A₀ A₁ A₂ : Finset (TernarySpace r)) :
    selectTriple A₀ A₁ A₂ 2 = A₂ := by
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  have h21 : (2 : ZMod 3) ≠ 1 := by decide
  simp [selectTriple, h20, h21]

lemma IsPairwiseCapTriple.cap_select {r : ℕ} {A₀ A₁ A₂ : Finset (TernarySpace r)}
    (hT : IsPairwiseCapTriple A₀ A₁ A₂) (i : ZMod 3) :
    IsCapSet (selectTriple A₀ A₁ A₂ i) := by
  fin_cases i
  · exact hT.cap_zero_one.subset Finset.subset_union_left
  · exact hT.cap_zero_one.subset Finset.subset_union_right
  · change IsCapSet (selectTriple A₀ A₁ A₂ 2)
    rw [selectTriple_two]
    exact hT.cap_zero_two.subset Finset.subset_union_right

lemma IsPairwiseCapTriple.disjoint_select {r : ℕ} {A₀ A₁ A₂ : Finset (TernarySpace r)}
    (hT : IsPairwiseCapTriple A₀ A₁ A₂) {i j : ZMod 3} (hij : i ≠ j) :
    Disjoint (selectTriple A₀ A₁ A₂ i) (selectTriple A₀ A₁ A₂ j) := by
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact hT.disjoint_zero_one
  · change Disjoint A₀ (selectTriple A₀ A₁ A₂ 2)
    rw [selectTriple_two]; exact hT.disjoint_zero_two
  · exact hT.disjoint_zero_one.symm
  · exact (hij rfl).elim
  · change Disjoint A₁ (selectTriple A₀ A₁ A₂ 2)
    rw [selectTriple_two]; exact hT.disjoint_one_two
  · change Disjoint (selectTriple A₀ A₁ A₂ 2) A₀
    rw [selectTriple_two]; exact hT.disjoint_zero_two.symm
  · change Disjoint (selectTriple A₀ A₁ A₂ 2) A₁
    rw [selectTriple_two]; exact hT.disjoint_one_two.symm
  · exact (hij rfl).elim

lemma IsPairwiseCapTriple.union_of_two_indices {r : ℕ} {A₀ A₁ A₂ : Finset (TernarySpace r)}
    (hT : IsPairwiseCapTriple A₀ A₁ A₂) (i j : ZMod 3) :
    ∃ U : Finset (TernarySpace r),
      IsCapSet U ∧ selectTriple A₀ A₁ A₂ i ⊆ U ∧ selectTriple A₀ A₁ A₂ j ⊆ U := by
  fin_cases i <;> fin_cases j
  · exact ⟨A₀ ∪ A₁, hT.cap_zero_one, Finset.subset_union_left, Finset.subset_union_left⟩
  · exact ⟨A₀ ∪ A₁, hT.cap_zero_one, Finset.subset_union_left, Finset.subset_union_right⟩
  · refine ⟨A₀ ∪ A₂, hT.cap_zero_two, Finset.subset_union_left, ?_⟩
    change selectTriple A₀ A₁ A₂ 2 ⊆ A₀ ∪ A₂; rw [selectTriple_two]; exact Finset.subset_union_right
  · exact ⟨A₀ ∪ A₁, hT.cap_zero_one, Finset.subset_union_right, Finset.subset_union_left⟩
  · exact ⟨A₀ ∪ A₁, hT.cap_zero_one, Finset.subset_union_right, Finset.subset_union_right⟩
  · refine ⟨A₁ ∪ A₂, hT.cap_one_two, Finset.subset_union_left, ?_⟩
    change selectTriple A₀ A₁ A₂ 2 ⊆ A₁ ∪ A₂; rw [selectTriple_two]; exact Finset.subset_union_right
  · refine ⟨A₀ ∪ A₂, hT.cap_zero_two, ?_, Finset.subset_union_left⟩
    change selectTriple A₀ A₁ A₂ 2 ⊆ A₀ ∪ A₂; rw [selectTriple_two]; exact Finset.subset_union_right
  · refine ⟨A₁ ∪ A₂, hT.cap_one_two, ?_, Finset.subset_union_left⟩
    change selectTriple A₀ A₁ A₂ 2 ⊆ A₁ ∪ A₂; rw [selectTriple_two]; exact Finset.subset_union_right
  · refine ⟨A₀ ∪ A₂, hT.cap_zero_two, ?_, ?_⟩ <;>
      (change selectTriple A₀ A₁ A₂ 2 ⊆ A₀ ∪ A₂; rw [selectTriple_two]; exact Finset.subset_union_right)

/-- Label-forcing lemma: if `a_k ∈ selectTriple A₀ A₁ A₂ i_k` sum to `0`, then
`i₁ + i₂ + i₃ = 0` in `ZMod 3`. -/
lemma IsPairwiseCapTriple.index_sum_eq_zero {r : ℕ} {A₀ A₁ A₂ : Finset (TernarySpace r)}
    (hT : IsPairwiseCapTriple A₀ A₁ A₂)
    {i₁ i₂ i₃ : ZMod 3} {a₁ a₂ a₃ : TernarySpace r}
    (ha₁ : a₁ ∈ selectTriple A₀ A₁ A₂ i₁)
    (ha₂ : a₂ ∈ selectTriple A₀ A₁ A₂ i₂)
    (ha₃ : a₃ ∈ selectTriple A₀ A₁ A₂ i₃)
    (hsum : a₁ + a₂ + a₃ = 0) :
    i₁ + i₂ + i₃ = 0 := by
  by_cases h12 : i₁ = i₂
  · subst h12
    rcases hT.union_of_two_indices i₁ i₃ with ⟨U, hCapU, hSub1, hSub3⟩
    obtain ⟨_, rfl⟩ := hCapU a₁ (hSub1 ha₁) a₂ (hSub1 ha₂) a₃ (hSub3 ha₃) hsum
    by_cases h13 : i₁ = i₃
    · subst h13
      exact zmodThree_add_self_three i₁
    · exact (Finset.disjoint_left.mp (hT.disjoint_select h13) ha₂ ha₃).elim
  · by_cases h23 : i₂ = i₃
    · subst h23
      rcases hT.union_of_two_indices i₁ i₂ with ⟨U, hCapU, hSub1, hSub2⟩
      obtain ⟨rfl, _⟩ := hCapU a₁ (hSub1 ha₁) a₂ (hSub2 ha₂) a₃ (hSub2 ha₃) hsum
      exact (Finset.disjoint_left.mp (hT.disjoint_select h12) ha₁ ha₂).elim
    · by_cases h13 : i₁ = i₃
      · subst h13
        rcases hT.union_of_two_indices i₁ i₂ with ⟨U, hCapU, hSub1, hSub2⟩
        obtain ⟨rfl, _⟩ := hCapU a₁ (hSub1 ha₁) a₂ (hSub2 ha₂) a₃ (hSub1 ha₃) hsum
        exact (Finset.disjoint_left.mp (hT.disjoint_select h12) ha₁ ha₂).elim
      · exact zmodThree_sum_eq_zero_of_pairwise_ne i₁ i₂ i₃ h12 h23 h13

/-- An injective affine coordinate splitting `TernarySpace n → ZMod 3 × TernarySpace m` that
reflects ternary zero-sums back to `TernarySpace n`. -/
structure IsAffineSplit {n m : ℕ} (split : TernarySpace n → ZMod 3 × TernarySpace m) : Prop where
  injective : Function.Injective split
  reflect_zero_sum :
    ∀ x y z : TernarySpace n,
      (split x).1 + (split y).1 + (split z).1 = 0 →
      (split x).2 + (split y).2 + (split z).2 = 0 →
      x + y + z = 0

/-- Canonical affine coordinate splitting eliminating coordinate `k : Fin (m + 1)` via
`α(x) = x k + (∑ j : Fin m, w j * x (k.succAbove j)) + b`. -/
def unitCoordSplit {m : ℕ} (k : Fin (m + 1)) (w : Fin m → ZMod 3) (b : ZMod 3)
    (x : TernarySpace (m + 1)) : ZMod 3 × TernarySpace m :=
  (x k + (∑ j : Fin m, w j * x (k.succAbove j)) + b, k.removeNth x)

/-- Explicit affine inverse of `unitCoordSplit k w b`. -/
def unitCoordRecon {m : ℕ} (k : Fin (m + 1)) (w : Fin m → ZMod 3) (b : ZMod 3)
    (p : ZMod 3 × TernarySpace m) : TernarySpace (m + 1) :=
  k.insertNth (p.1 - b - ∑ j : Fin m, w j * p.2 j) p.2

lemma unitCoordRecon_leftInverse {m : ℕ} (k : Fin (m + 1)) (w : Fin m → ZMod 3) (b : ZMod 3) :
    Function.LeftInverse (unitCoordRecon k w b) (unitCoordSplit k w b) := by
  intro x
  simp only [unitCoordRecon, unitCoordSplit, Fin.removeNth]
  have hval : x k + (∑ j : Fin m, w j * x (k.succAbove j)) + b - b -
      ∑ j : Fin m, w j * x (k.succAbove j) = x k := by ring
  rw [hval]
  exact Fin.insertNth_self_removeNth k x

/-- Every `unitCoordSplit k w b` is a valid `IsAffineSplit`. -/
theorem unitCoordSplit_isAffineSplit {m : ℕ} (k : Fin (m + 1)) (w : Fin m → ZMod 3) (b : ZMod 3) :
    IsAffineSplit (unitCoordSplit k w b) := by
  refine ⟨(unitCoordRecon_leftInverse k w b).injective, ?_⟩
  intro x y z h1 h2
  have hrem : ∀ j : Fin m, x (k.succAbove j) + y (k.succAbove j) + z (k.succAbove j) = 0 :=
    fun j => congrFun h2 j
  have hsum_w :
      (∑ j : Fin m, w j * x (k.succAbove j)) +
      (∑ j : Fin m, w j * y (k.succAbove j)) +
      (∑ j : Fin m, w j * z (k.succAbove j)) = 0 := by
    calc
      (∑ j : Fin m, w j * x (k.succAbove j)) +
          (∑ j : Fin m, w j * y (k.succAbove j)) +
          (∑ j : Fin m, w j * z (k.succAbove j))
        = ∑ j : Fin m, w j * (x (k.succAbove j) + y (k.succAbove j) + z (k.succAbove j)) := by
            simp only [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun j _ => ?_)
            ring
      _ = ∑ _j : Fin m, (0 : ZMod 3) := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [hrem j, mul_zero]
      _ = 0 := Finset.sum_const_zero
  have hxk : x k + y k + z k = 0 := by
    simp only [unitCoordSplit] at h1
    have hb : b + b + b = 0 := zmodThree_add_self_three b
    calc
      x k + y k + z k
        = (x k + (∑ j : Fin m, w j * x (k.succAbove j)) + b +
           (y k + (∑ j : Fin m, w j * y (k.succAbove j)) + b) +
           (z k + (∑ j : Fin m, w j * z (k.succAbove j)) + b)) -
          ((∑ j : Fin m, w j * x (k.succAbove j)) +
           (∑ j : Fin m, w j * y (k.succAbove j)) +
           (∑ j : Fin m, w j * z (k.succAbove j))) -
          (b + b + b) := by ring
      _ = 0 - 0 - 0 := by rw [h1, hsum_w, hb]
      _ = 0 := by ring
  funext idx
  by_cases hidx : idx = k
  · subst hidx
    exact hxk
  · rcases Fin.exists_succAbove_eq hidx with ⟨j, rfl⟩
    exact hrem j

/-! ## Noncentral Coordinate Substitution `coordSubst` and Dual-Factor Section Tracking -/

/-- Fiber of `S` over label `i : ZMod 3` under `split`. -/
def splitFiber {n m : ℕ} (S : Finset (TernarySpace n))
    (split : TernarySpace n → ZMod 3 × TernarySpace m) (i : ZMod 3) :
    Finset (TernarySpace n) :=
  S.filter (fun x => (split x).1 = i)

/-- Projected fiber in `TernarySpace m` over label `i : ZMod 3`. -/
def splitProjFiber {n m : ℕ} (S : Finset (TernarySpace n))
    (split : TernarySpace n → ZMod 3 × TernarySpace m) (i : ZMod 3) :
    Finset (TernarySpace m) :=
  (splitFiber S split i).image (fun x => (split x).2)

lemma card_splitProjFiber {n m : ℕ} (S : Finset (TernarySpace n))
    {split : TernarySpace n → ZMod 3 × TernarySpace m} (hInj : Function.Injective split)
    (i : ZMod 3) :
    (splitProjFiber S split i).card = (splitFiber S split i).card := by
  refine Finset.card_image_of_injOn ?_
  intro x hx y hy hEq
  have hxi : (split x).1 = i := (Finset.mem_filter.mp hx).2
  have hyi : (split y).1 = i := (Finset.mem_filter.mp hy).2
  apply hInj
  exact Prod.ext (hxi.trans hyi.symm) hEq

lemma sum_card_splitFiber {n m : ℕ} (S : Finset (TernarySpace n))
    (split : TernarySpace n → ZMod 3 × TernarySpace m) :
    (splitFiber S split 0).card + (splitFiber S split 1).card + (splitFiber S split 2).card =
      S.card := by
  have hfib := Finset.card_eq_sum_card_fiberwise
    (s := S) (t := (Finset.univ : Finset (ZMod 3)))
    (f := fun x => (split x).1) (fun x _ => Finset.mem_univ _)
  have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  rw [hfib, huniv]
  have h01 : (0 : ZMod 3) ∉ ({1, 2} : Finset (ZMod 3)) := by decide
  have h12 : (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3)) := by decide
  simp only [Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_singleton, splitFiber]
  omega

/-- Coordinate substitution `Φ(S, split; A₀, A₁, A₂) ⊆ AG(m + r, 3)`. -/
def coordSubst {n m r : ℕ} (S : Finset (TernarySpace n))
    (split : TernarySpace n → ZMod 3 × TernarySpace m)
    (A₀ A₁ A₂ : Finset (TernarySpace r)) :
    Finset (TernarySpace (m + r)) :=
  (Finset.univ : Finset (ZMod 3)).biUnion (fun i =>
    concatSet (splitProjFiber S split i) (selectTriple A₀ A₁ A₂ i))

lemma disjoint_coordSubst_pieces {n m r : ℕ} (S : Finset (TernarySpace n))
    (split : TernarySpace n → ZMod 3 × TernarySpace m)
    {A₀ A₁ A₂ : Finset (TernarySpace r)} (hT : IsPairwiseCapTriple A₀ A₁ A₂)
    {i j : ZMod 3} (hij : i ≠ j) :
    Disjoint
      (concatSet (splitProjFiber S split i) (selectTriple A₀ A₁ A₂ i))
      (concatSet (splitProjFiber S split j) (selectTriple A₀ A₁ A₂ j)) := by
  rw [Finset.disjoint_left]
  intro w hwi hwj
  rcases mem_concatSet.mp hwi with ⟨_, _, ai, hai, rfl⟩
  rcases mem_concatSet.mp hwj with ⟨_, _, aj, haj, hEq⟩
  have haEq : aj = ai := by simpa using congrArg rightProj hEq
  rw [haEq] at haj
  exact Finset.disjoint_left.mp (hT.disjoint_select hij) hai haj

/-- **General Noncentral Coordinate Substitution Theorem**:
If `S ⊆ AG(n, 3)` is a cap set, `split` is an affine coordinate splitting onto `ZMod 3 × AG(m, 3)`,
and `(A₀, A₁, A₂)` is a pairwise-cap triple in `AG(r, 3)`, then `coordSubst S split A₀ A₁ A₂`
is a cap set in `AG(m + r, 3)`. -/
theorem coordSubst_isCapSet {n m r : ℕ} {S : Finset (TernarySpace n)}
    {split : TernarySpace n → ZMod 3 × TernarySpace m}
    {A₀ A₁ A₂ : Finset (TernarySpace r)}
    (hCapS : IsCapSet S) (hSplit : IsAffineSplit split)
    (hT : IsPairwiseCapTriple A₀ A₁ A₂) :
    IsCapSet (coordSubst S split A₀ A₁ A₂) := by
  intro w₁ hw₁ w₂ hw₂ w₃ hw₃ hsum
  simp only [coordSubst, Finset.mem_biUnion, Finset.mem_univ, true_and] at hw₁ hw₂ hw₃
  rcases hw₁ with ⟨i₁, hw₁⟩
  rcases hw₂ with ⟨i₂, hw₂⟩
  rcases hw₃ with ⟨i₃, hw₃⟩
  rcases mem_concatSet.mp hw₁ with ⟨y₁, hy₁, a₁, ha₁, rfl⟩
  rcases mem_concatSet.mp hw₂ with ⟨y₂, hy₂, a₂, ha₂, rfl⟩
  rcases mem_concatSet.mp hw₃ with ⟨y₃, hy₃, a₃, ha₃, rfl⟩
  simp only [splitProjFiber, splitFiber, Finset.mem_image, Finset.mem_filter] at hy₁ hy₂ hy₃
  rcases hy₁ with ⟨x₁, ⟨hx₁S, hi₁⟩, rfl⟩
  rcases hy₂ with ⟨x₂, ⟨hx₂S, hi₂⟩, rfl⟩
  rcases hy₃ with ⟨x₃, ⟨hx₃S, hi₃⟩, rfl⟩
  have ha_sum : a₁ + a₂ + a₃ = 0 := by simpa using rightProj_zero_sum hsum
  have hy_sum : (split x₁).2 + (split x₂).2 + (split x₃).2 = 0 := by
    simpa using leftProj_zero_sum hsum
  have hi_sum : (split x₁).1 + (split x₂).1 + (split x₃).1 = 0 := by
    rw [hi₁, hi₂, hi₃]
    exact hT.index_sum_eq_zero ha₁ ha₂ ha₃ ha_sum
  have hx_sum : x₁ + x₂ + x₃ = 0 := hSplit.reflect_zero_sum x₁ x₂ x₃ hi_sum hy_sum
  obtain ⟨rfl, rfl⟩ := hCapS x₁ hx₁S x₂ hx₂S x₃ hx₃S hx_sum
  have h12 : i₁ = i₂ := hi₁.symm.trans hi₂
  have h23 : i₂ = i₃ := hi₂.symm.trans hi₃
  subst h12; subst h23
  obtain ⟨rfl, rfl⟩ := (hT.cap_select i₁) a₁ ha₁ a₂ ha₂ a₃ ha₃ ha_sum
  exact ⟨rfl, rfl⟩

/-- Exact cardinality of `coordSubst S split A₀ A₁ A₂`. -/
theorem card_coordSubst_raw {n m r : ℕ} (S : Finset (TernarySpace n))
    {split : TernarySpace n → ZMod 3 × TernarySpace m}
    {A₀ A₁ A₂ : Finset (TernarySpace r)}
    (hSplit : IsAffineSplit split) (hT : IsPairwiseCapTriple A₀ A₁ A₂) :
    (coordSubst S split A₀ A₁ A₂).card =
      (splitFiber S split 0).card * A₀.card +
      (splitFiber S split 1).card * A₁.card +
      (splitFiber S split 2).card * A₂.card := by
  rw [coordSubst, Finset.card_biUnion]
  · have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
    rw [huniv]
    have h01 : (0 : ZMod 3) ∉ ({1, 2} : Finset (ZMod 3)) := by decide
    have h12 : (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3)) := by decide
    simp only [Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_singleton,
      card_concatSet, card_splitProjFiber S hSplit.injective,
      selectTriple_zero, selectTriple_one, selectTriple_two]
    omega
  · intro i _ j _ hij
    exact disjoint_coordSubst_pieces S split hT hij

/-- Balanced cardinality formula `|A₁| · |S| + (|A₀| - |A₁|) · |S₀|` when `|A₁| = |A₂| ≤ |A₀|`. -/
theorem card_coordSubst_balanced {n m r : ℕ} (S : Finset (TernarySpace n))
    {split : TernarySpace n → ZMod 3 × TernarySpace m}
    {A₀ A₁ A₂ : Finset (TernarySpace r)}
    (hSplit : IsAffineSplit split) (hT : IsPairwiseCapTriple A₀ A₁ A₂)
    (hBal : A₁.card = A₂.card) (hLe : A₁.card ≤ A₀.card) :
    (coordSubst S split A₀ A₁ A₂).card =
      A₁.card * S.card + (A₀.card - A₁.card) * (splitFiber S split 0).card := by
  rw [card_coordSubst_raw S hSplit hT]
  have hsum := sum_card_splitFiber S split
  rw [← hBal]
  have hA0 : A₀.card = (A₀.card - A₁.card) + A₁.card := (Nat.sub_add_cancel hLe).symm
  have hmul :
      (splitFiber S split 0).card * A₀.card +
        (splitFiber S split 1).card * A₁.card +
        (splitFiber S split 2).card * A₁.card =
      A₁.card * ((splitFiber S split 0).card + (splitFiber S split 1).card +
        (splitFiber S split 2).card) +
      (A₀.card - A₁.card) * (splitFiber S split 0).card := by
    conv_lhs => rw [hA0]
    ring
  rw [hmul, hsum]

/-- **First-Factor Section Formula**: filtering `coordSubst S split A₀ A₁ A₂` by a predicate
`p (leftProj w)` on the retained coordinates equals `coordSubst (S.filter (p ∘ Prod.snd ∘ split))`. -/
theorem filter_leftProj_coordSubst {n m r : ℕ} (S : Finset (TernarySpace n))
    (split : TernarySpace n → ZMod 3 × TernarySpace m)
    (A₀ A₁ A₂ : Finset (TernarySpace r))
    (p : TernarySpace m → Prop) [DecidablePred p] :
    (coordSubst S split A₀ A₁ A₂).filter (fun w => p (leftProj w)) =
      coordSubst (S.filter (fun x => p (split x).2)) split A₀ A₁ A₂ := by
  ext w
  simp only [coordSubst, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and,
    mem_concatSet, splitProjFiber, splitFiber, Finset.mem_image]
  constructor
  · rintro ⟨⟨i, y, ⟨x, ⟨hxS, hxi⟩, rfl⟩, a, ha, rfl⟩, hpw⟩
    simp only [leftProj_concatVec] at hpw
    exact ⟨i, (split x).2, ⟨x, ⟨⟨hxS, hpw⟩, hxi⟩, rfl⟩, a, ha, rfl⟩
  · rintro ⟨i, y, ⟨x, ⟨⟨hxS, hpx⟩, hxi⟩, rfl⟩, a, ha, rfl⟩
    exact ⟨⟨i, (split x).2, ⟨x, ⟨hxS, hxi⟩, rfl⟩, a, ha, rfl⟩, by simpa using hpx⟩

/-- **Second-Factor Section Formula**: filtering `coordSubst S split A₀ A₁ A₂` by a predicate
`q (rightProj w)` on the replacement factor yields exact cardinality
`s₁ · |S| + (s₀ - s₁) · |S₀|` when `|(A₁.filter q)| = |(A₂.filter q)| = s₁ ≤ s₀ = |(A₀.filter q)|`. -/
theorem card_filter_rightProj_coordSubst {n m r : ℕ} (S : Finset (TernarySpace n))
    {split : TernarySpace n → ZMod 3 × TernarySpace m}
    {A₀ A₁ A₂ : Finset (TernarySpace r)}
    (hSplit : IsAffineSplit split) (hT : IsPairwiseCapTriple A₀ A₁ A₂)
    (q : TernarySpace r → Prop) [DecidablePred q]
    (hBalQ : (A₁.filter q).card = (A₂.filter q).card)
    (hLeQ : (A₁.filter q).card ≤ (A₀.filter q).card) :
    ((coordSubst S split A₀ A₁ A₂).filter (fun w => q (rightProj w))).card =
      (A₁.filter q).card * S.card +
        ((A₀.filter q).card - (A₁.filter q).card) * (splitFiber S split 0).card := by
  have hT_filt : IsPairwiseCapTriple (A₀.filter q) (A₁.filter q) (A₂.filter q) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hT.disjoint_zero_one.mono (Finset.filter_subset q A₀) (Finset.filter_subset q A₁)
    · exact hT.disjoint_zero_two.mono (Finset.filter_subset q A₀) (Finset.filter_subset q A₂)
    · exact hT.disjoint_one_two.mono (Finset.filter_subset q A₁) (Finset.filter_subset q A₂)
    · exact hT.cap_zero_one.subset
        (Finset.union_subset_union (Finset.filter_subset q A₀) (Finset.filter_subset q A₁))
    · exact hT.cap_zero_two.subset
        (Finset.union_subset_union (Finset.filter_subset q A₀) (Finset.filter_subset q A₂))
    · exact hT.cap_one_two.subset
        (Finset.union_subset_union (Finset.filter_subset q A₁) (Finset.filter_subset q A₂))
  have hEq :
      (coordSubst S split A₀ A₁ A₂).filter (fun w => q (rightProj w)) =
        coordSubst S split (A₀.filter q) (A₁.filter q) (A₂.filter q) := by
    ext w
    simp only [coordSubst, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and,
      mem_concatSet]
    constructor
    · rintro ⟨⟨i, u, hu, v, hv, rfl⟩, hqw⟩
      simp only [rightProj_concatVec] at hqw
      refine ⟨i, u, hu, v, ?_, rfl⟩
      fin_cases i
      · exact Finset.mem_filter.mpr ⟨hv, hqw⟩
      · exact Finset.mem_filter.mpr ⟨hv, hqw⟩
      · change v ∈ selectTriple (A₀.filter q) (A₁.filter q) (A₂.filter q) 2
        change v ∈ selectTriple A₀ A₁ A₂ 2 at hv
        rw [selectTriple_two] at hv ⊢
        exact Finset.mem_filter.mpr ⟨hv, hqw⟩
    · rintro ⟨i, u, hu, v, hv, rfl⟩
      have hvPair : v ∈ selectTriple A₀ A₁ A₂ i ∧ q v := by
        fin_cases i
        · exact Finset.mem_filter.mp hv
        · exact Finset.mem_filter.mp hv
        · change v ∈ selectTriple (A₀.filter q) (A₁.filter q) (A₂.filter q) 2 at hv
          change v ∈ selectTriple A₀ A₁ A₂ 2 ∧ q v
          rw [selectTriple_two] at hv ⊢
          exact Finset.mem_filter.mp hv
      exact ⟨⟨i, u, hu, v, hvPair.1, rfl⟩, by simpa using hvPair.2⟩
  rw [hEq]
  exact card_coordSubst_balanced S hSplit hT_filt hBalQ hLeQ

/-! ## Affine-Centroid Rigidity over `ZMod 3` -/

/-- **Affine-Centroid Origin-Fixing Theorem**:
Let `S ⊆ AG(d, 3)` have `(S.card : ZMod 3) ≠ 0` and `∑ x ∈ S, x = 0`. Let `L` be an additive
map `TernarySpace d → TernarySpace d` (`L 0 = 0`, `L (x + y) = L x + L y`) and `b : TernarySpace d`.
If `g(x) = L x + b` is injective on `S` and maps `S` onto `S` (`S.image g = S`), then `b = 0`. -/
theorem affineMap_fixes_origin_of_zero_sum {d : ℕ} {S : Finset (TernarySpace d)}
    (hCard : (S.card : ZMod 3) ≠ 0) (hSum : ∑ x ∈ S, x = 0)
    {L : TernarySpace d → TernarySpace d}
    (hZero : L 0 = 0) (hAdd : ∀ x y, L (x + y) = L x + L y)
    {b : TernarySpace d}
    (hInj : Set.InjOn (fun x => L x + b) S)
    (hImg : S.image (fun x => L x + b) = S) :
    b = 0 := by
  have hL_sum : ∀ T : Finset (TernarySpace d), ∑ x ∈ T, L x = L (∑ x ∈ T, x) := by
    intro T
    induction T using Finset.cons_induction with
    | empty => simp [hZero]
    | cons a T ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, hAdd, ih]
  have hSumImg : ∑ y ∈ S.image (fun x => L x + b), y = 0 := by
    rw [hImg, hSum]
  rw [Finset.sum_image hInj] at hSumImg
  have hExpand :
      (∑ x ∈ S, (L x + b)) = L (∑ x ∈ S, x) + S.card • b := by
    rw [Finset.sum_add_distrib, hL_sum S, Finset.sum_const]
  rw [hExpand, hSum, hZero, zero_add] at hSumImg
  funext j
  have hj : (S.card : ZMod 3) * b j = 0 := by
    have hval := congrFun hSumImg j
    simpa [nsmul_eq_mul] using hval
  exact zmodThree_mul_right_eq_zero (S.card : ZMod 3) (b j) hCard hj

end TruthMines.AffineCapSetBounds
