module

public import TruthMines.Results.MaximumDualVC.Partitions

/-!
# Bilinear forms on disjoint chains

Starting at the empty cell, repeatedly take the strictly upper triangular
part of the coboundary of a form. On two subcomplexes sharing only the
empty cell, the coboundary is symmetric by induction and the boundary
squaring to zero. This supplies the recursion for the parity obstruction.
-/

@[expose] public section

namespace TruthMines.Results.MaximumDualVC.Parity

open Finset

/-- Chains indexed by a finite set of cells. -/
abbrev Chain (ι : Type) := ι → F

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Chain consisting of one cell. -/
def unitCell (i : ι) : Chain ι := Pi.single i 1

/-- Linear extension of a rule on cells. -/
def extend {M : Type} [AddCommGroup M] [Module F M] (f : ι → M) : Chain ι →ₗ[F] M where
  toFun x := ∑ i, x i • f i
  map_add' x y := by simp [add_smul, sum_add_distrib]
  map_smul' c x := by simp [smul_sum, smul_smul]

@[simp] theorem extend_cell {M : Type} [AddCommGroup M] [Module F M] (f : ι → M) (i : ι) :
    extend f (unitCell i) = f i := by
  change (∑ j, unitCell i j • f j) = f i
  simp [unitCell, Pi.single_apply, ite_smul]

/-- The support of the chain is contained in the indicated set of cells. -/
def On (K : ι → Prop) (x : Chain ι) : Prop := ∀ i, x i ≠ 0 → K i

variable {K L : ι → Prop} {x y : Chain ι}

omit [Fintype ι] [DecidableEq ι] in
theorem On.mono (hx : On K x) (h : ∀ i, K i → L i) : On L x :=
  fun i hi => h i (hx i hi)

omit [Fintype ι] [DecidableEq ι] in
theorem On.zero (K : ι → Prop) : On K 0 := by simp [On]

omit [Fintype ι] in
theorem On.cell {i : ι} (hi : K i) : On K (unitCell i) := by
  intro j hj
  by_cases h : j = i
  · exact h.symm ▸ hi
  · simp [unitCell, h] at hj

omit [Fintype ι] [DecidableEq ι] in
theorem On.add (hx : On K x) (hy : On K y) : On K (x + y) := by
  intro i hi
  by_cases h : x i = 0
  · exact hy i (by simpa [h] using hi)
  · exact hx i h

omit [Fintype ι] [DecidableEq ι] in
theorem On.sum {α : Type} {S : Finset α} {f : α → Chain ι} (h : ∀ i ∈ S, On K (f i)) :
    On K (∑ i ∈ S, f i) :=
  Finset.sum_induction f _ (fun _ _ => On.add) (On.zero _) h

theorem On.induct {P : Chain ι → Prop} (hx : On K x) (hz : P 0)
    (ha : ∀ a b, P a → P b → P (a + b)) (hc : ∀ i, K i → P (unitCell i)) : P x := by
  have he : x = ∑ i, x i • unitCell i := by
    ext j
    simp [Finset.sum_apply, unitCell, Pi.single_apply, mul_ite, smul_eq_mul]
  rw [he]
  refine Finset.sum_induction _ P ha hz fun i _ => ?_
  rcases (by decide : ∀ a : F, a = 0 ∨ a = 1) (x i) with h | h
  · simpa [h] using hz
  · rw [h, one_smul]
    exact hc i (hx i (by rw [h]; decide))

omit [Fintype ι] [DecidableEq ι] in
theorem On.eq_zero (hx : On K x) (h : ∀ i, ¬K i) : x = 0 := by
  ext i
  exact by_contra fun hn => h i (hx i hn)

variable (B : Chain ι →ₗ[F] Chain ι) (e : ι)

/-- The face relation preserves membership in this family of cells. -/
def Stable (K : ι → Prop) : Prop := ∀ i, K i → On K (B (unitCell i))

private def initialForm : Form (Chain ι) where
  toFun x := x e • (LinearMap.proj e : Chain ι →ₗ[F] F)
  map_add' _ _ := by simp [add_smul]
  map_smul' _ _ := by simp [smul_smul]

omit [Fintype ι] [DecidableEq ι] in
private theorem initialForm_apply (x y : Chain ι) : initialForm e x y = x e * y e := rfl

private def differential (b : Form (Chain ι)) (x y : Chain ι) : F :=
  b (B x) y + b x (B y)

private noncomputable def upper (b : Form (Chain ι)) : Form (Chain ι) :=
  extend fun i => extend fun j =>
    if Fintype.equivFin ι i < Fintype.equivFin ι j then
      differential B b (unitCell i) (unitCell j) else 0

private noncomputable def forms : ℕ → Form (Chain ι)
  | 0 => initialForm e
  | k + 1 => upper B (forms k)

private theorem symmetrize (b : Form (Chain ι))
    (h : ∀ i j, K i → L j → differential B b (unitCell i) (unitCell j) =
      differential B b (unitCell j) (unitCell i))
    (hz : ∀ i, K i → L i → B (unitCell i) = 0)
    (hx : On K x) (hy : On L y) :
    upper B b x y + upper B b y x = differential B b x y := by
  refine hx.induct (P := fun a => upper B b a y + upper B b y a = differential B b a y)
    (by simp [differential]) ?_ ?_
  · intro a a' ha ha'
    simp only [map_add, LinearMap.add_apply, differential] at *
    calc
      _ = (upper B b a y + upper B b y a) + (upper B b a' y + upper B b y a') := by ac_rfl
      _ = _ := by rw [ha, ha']; ac_rfl
  · intro i hi
    refine hy.induct (P := fun a => upper B b (unitCell i) a + upper B b a (unitCell i) =
      differential B b (unitCell i) a) (by simp [differential]) ?_ ?_
    · intro a a' ha ha'
      simp only [map_add, LinearMap.add_apply, differential] at *
      calc
        _ = (upper B b (unitCell i) a + upper B b a (unitCell i)) +
            (upper B b (unitCell i) a' + upper B b a' (unitCell i)) := by ac_rfl
        _ = _ := by rw [ha, ha']; ac_rfl
    · intro j hj
      simp only [upper, extend_cell]
      rcases lt_trichotomy (Fintype.equivFin ι i) (Fintype.equivFin ι j) with hl | he | hg
      · rw [ite_eq_left hl, ite_eq_right hl.not_gt, add_zero]
      · have : i = j := (Fintype.equivFin ι).injective he
        subst j
        simp [differential, hz i hi hj]
      · rw [ite_eq_right hg.not_gt, ite_eq_left hg, zero_add, h i j hi hj]

private theorem forms_step (hsq : ∀ c, B (B c) = 0)
    (hk : Stable B K) (hl : Stable B L) (hz : ∀ i, K i → L i → B (unitCell i) = 0)
    (k : ℕ) {x y : Chain ι} (hx : On K x) (hy : On L y) :
    forms B e (k + 1) x y + forms B e (k + 1) y x =
      differential B (forms B e k) x y := by
  induction k generalizing x y with
  | zero =>
    apply symmetrize B _ _ hz hx hy
    intro i j _ _
    simp only [differential, forms, initialForm_apply]
    ac_rfl
  | succ k ih =>
    apply symmetrize B _ _ hz hx hy
    intro i j hi hj
    have h₁ := ih (hk i hi) (On.cell hj)
    have h₂ := ih (On.cell hi) (hl j hj)
    simp only [differential, hsq, map_zero, LinearMap.zero_apply, zero_add, add_zero] at h₁ h₂
    have hsum : differential B (forms B e (k + 1)) (unitCell i) (unitCell j) +
        differential B (forms B e (k + 1)) (unitCell j) (unitCell i) = 0 := by
      unfold differential
      refine Eq.trans ?_ ((congrArg₂ (· + ·) h₁ h₂).trans (twice _))
      ac_rfl
    exact (add_eq_zero_iff_eq_neg.mp hsum).trans (neg_eq_iff_add_eq_zero.mpr (twice _))

/-- A chain map separating disjoint faces needs at most $2d+1$ vertices if
its values are zero on faces of dimension greater than $d$. -/
theorem chain_bound (hsq : ∀ c, B (B c) = 0) {α : Type} [DecidableEq α]
    {S : Finset α} (u : Finset α → Chain ι) (hu : ChainMap B u S) (he : u ∅ = unitCell e)
    (K : Finset α → ι → Prop) (hon : ∀ P ⊆ S, On (K P) (u P))
    (hst : ∀ P ⊆ S, Stable B (K P))
    (hsep : ∀ P Q, P ⊆ S → Q ⊆ S → Disjoint P Q →
      ∀ i, K P i → K Q i → B (unitCell i) = 0)
    {d : ℕ} (hd : ∀ A ⊆ S, d + 1 < A.card → u A = 0) : S.card ≤ 2 * d + 1 := by
  refine obstruction B u hu (forms B e) ?_ ?_ hd
  · simp [forms, initialForm_apply, he, unitCell]
  · intro k P Q hp hq h
    exact forms_step B e hsq (hst P hp) (hst Q hq) (hsep P Q hp hq h) k (hon P hp) (hon Q hq)

end TruthMines.Results.MaximumDualVC.Parity
