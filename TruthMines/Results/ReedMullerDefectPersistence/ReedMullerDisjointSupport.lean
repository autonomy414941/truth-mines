/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ReedMullerDefectPersistence.Statement
public import TruthMines.Results.ReedMullerDefectPersistence.MonomialBifurcation
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Dickson Weight Spectrum, 2-Adic Disjoint-Support Law, and Universal Degree-2 Product Extraction

Establishes the Reed–Muller `RM(2)` structural machinery underlying `Theorem 3AR.1`:
1. Exact characterization of `altMatrix f = 0` as affine Boolean functions (`AffineForm`),
   quadratic canonical reconstruction on `Fin N → ZMod 2`, and rank/weight invariance under
   invertible `𝔽₂`-affine coordinate transformations (`AffEquiv`).
2. Dickson's rank/Hamming-weight spectrum (`Proposition 3AR.0a`) on `RM(2, N) \ {0}`:
   `2 * wt(h) = 2^N + σ * 2^{N - r}` with `(altMatrix h).rank = 2 * r`, `σ ∈ {-1, 0, 1}`,
   and exact characterization of `(r = 1, σ = -1)` as products of independent affine forms.
3. The 2-adic Reed–Muller disjoint-support Diophantine classification (`Lemma 3AR.1a`) for pairs
   `kbar, F ∈ RM(2) \ {0}` with `kbar * F = 0`.
4. Universal degree-`2` product extraction (`Lemma 3AR.1b(1)`) and unrestricted-to-quadratic
   wire-flag circuit equivalence (`Lemma 3AR.1b(2)`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.ReedMullerDefectPersistence

open scoped BigOperators
open Matrix

/-! ## Affine Forms, Wedges, and Quadratic Characterization -/

/-- An affine-linear Boolean function `c₀ + ∑ᵢ aᵢ xᵢ` on `I → ZMod 2`. -/
structure AffineForm (I : Type) where
  const : ZMod 2
  lin : I → ZMod 2

/-- Evaluate an affine form on `x : I → ZMod 2`. -/
def AffineForm.eval {I : Type} [Fintype I] (ℓ : AffineForm I) (x : I → ZMod 2) : ZMod 2 :=
  ℓ.const + ∑ i : I, ℓ.lin i * x i

/-- Alternating rank-`≤ 2` wedge matrix `(a ∧ b)_{i, j} = aᵢ bⱼ + bᵢ aⱼ`. -/
def wedgeForm {I : Type} (a b : I → ZMod 2) : Matrix I I (ZMod 2) :=
  fun i j => a i * b j + b i * a j

/-- Hamming weight `|{x | f x = 1}|` of a Boolean function on a finite domain `I → ZMod 2`. -/
noncomputable def hammingWt {I : Type} [Fintype I] (f : (I → ZMod 2) → ZMod 2) : ℕ := by
  classical
  exact (Finset.univ.filter fun x : I → ZMod 2 => f x = 1).card

lemma hammingWt_eq_card {I : Type} [Fintype I] [DecidableEq I]
    (f : (I → ZMod 2) → ZMod 2) :
    hammingWt f = (Finset.univ.filter fun x : I → ZMod 2 => f x = 1).card := by
  unfold hammingWt
  congr 1
  ext x
  simp

lemma card_filter_comp_equiv {α β : Type} [Fintype α] [Fintype β]
    (e : α ≃ β) (P : β → Prop) [DecidablePred P] :
    (Finset.univ.filter fun a : α => P (e a)).card =
      (Finset.univ.filter fun b : β => P b).card := by
  refine Finset.card_bij (fun a _ => e a) ?_ ?_ ?_
  · intro a ha
    simpa using ha
  · intro a₁ _ a₂ _ hEq
    exact e.injective hEq
  · intro b hb
    refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
    simpa [e.apply_symm_apply] using hb

lemma sum_univ_eq_add_if {α : Type} [Fintype α] [DecidableEq α]
    (p₀ : α) (f : α → ZMod 2) :
    (∑ j : α, f j) = f p₀ + ∑ j : α, if j = p₀ then 0 else f j := by
  have hsplit : ∀ j : α,
      f j = (if j = p₀ then f j else 0) + (if j = p₀ then 0 else f j) := by
    intro j
    by_cases hj : j = p₀ <;> simp [hj]
  conv_lhs => enter [2, j]; rw [hsplit j]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Fintype.sum_eq_single p₀]
  · simp
  · intro j hj; simp [hj]

lemma hammingWt_pos_of_ne_zero {I : Type} [Fintype I]
    {f : (I → ZMod 2) → ZMod 2} (hf : f ≠ 0) : 0 < hammingWt f := by
  classical
  rw [hammingWt_eq_card, Finset.card_pos]
  have hex : ∃ x, f x ≠ 0 := by
    by_contra hall
    apply hf
    funext x
    by_contra hx
    exact hall ⟨x, hx⟩
  rcases hex with ⟨x, hx⟩
  exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, (zmod2_ne_zero_iff (f x)).mp hx⟩⟩

lemma hammingWt_add_of_mul_eq_zero {I : Type} [Fintype I]
    {f g : (I → ZMod 2) → ZMod 2} (hdisj : ∀ x, f x * g x = 0) :
    hammingWt (f + g) = hammingWt f + hammingWt g := by
  classical
  rw [hammingWt_eq_card, hammingWt_eq_card, hammingWt_eq_card]
  let Sf := Finset.univ.filter fun x : I → ZMod 2 => f x = 1
  let Sg := Finset.univ.filter fun x : I → ZMod 2 => g x = 1
  have hdisj_set : Disjoint Sf Sg := by
    rw [Finset.disjoint_left]
    intro x hxf hxg
    have hf1 : f x = 1 := (Finset.mem_filter.mp hxf).2
    have hg1 : g x = 1 := (Finset.mem_filter.mp hxg).2
    have h0 := hdisj x
    rw [hf1, hg1] at h0
    exact one_ne_zero h0
  have hunion : (Finset.univ.filter fun x : I → ZMod 2 => (f + g) x = 1) = Sf ∪ Sg := by
    ext x
    simp only [Sf, Sg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Pi.add_apply]
    have h0 := hdisj x
    rcases zmod2_eq_zero_or_one (f x) with hf0 | hf1 <;>
      rcases zmod2_eq_zero_or_one (g x) with hg0 | hg1
    · rw [hf0, hg0]; decide
    · rw [hf0, hg1]; decide
    · rw [hf1, hg0]; decide
    · rw [hf1, hg1] at h0; exact absurd h0 one_ne_zero
  rw [hunion, Finset.card_union_of_disjoint hdisj_set]

lemma hammingWt_comp_equiv {I J : Type} [Fintype I] [Fintype J]
    (e : (I → ZMod 2) ≃ (J → ZMod 2)) (f : (J → ZMod 2) → ZMod 2) :
    hammingWt (f ∘ e) = hammingWt f := by
  classical
  rw [hammingWt_eq_card, hammingWt_eq_card]
  exact card_filter_comp_equiv e (fun y => f y = 1)

lemma secondDiff_add {I : Type} (f g : (I → ZMod 2) → ZMod 2) (x u v : I → ZMod 2) :
    secondDiff (f + g) x u v = secondDiff f x u v + secondDiff g x u v := by
  unfold secondDiff
  simp only [Pi.add_apply]
  ring

lemma secondDiff_zero_fn {I : Type} (x u v : I → ZMod 2) :
    secondDiff (0 : (I → ZMod 2) → ZMod 2) x u v = 0 := by
  unfold secondDiff
  simp

lemma secondDiff_const {I : Type} (c : ZMod 2) (x u v : I → ZMod 2) :
    secondDiff (fun _ : I → ZMod 2 => c) x u v = 0 := by
  unfold secondDiff
  have hc : c + c = 0 := zmod2_add_self c
  calc
    c + c + c + c = (c + c) + (c + c) := by ring
    _ = 0 := by rw [hc, add_zero]

lemma secondDiff_comm {I : Type} (f : (I → ZMod 2) → ZMod 2) (x u v : I → ZMod 2) :
    secondDiff f x u v = secondDiff f x v u := by
  unfold secondDiff
  rw [add_assoc x u v, add_comm u v, ← add_assoc x v u]
  ring

lemma secondDiff_self {I : Type} (f : (I → ZMod 2) → ZMod 2) (x u : I → ZMod 2) :
    secondDiff f x u u = 0 := by
  unfold secondDiff
  have huu : u + u = 0 := by
    funext i
    exact zmod2_add_self (u i)
  rw [add_assoc x u u, huu, add_zero]
  have h1 : f (x + u) + f (x + u) = 0 := zmod2_add_self _
  have h2 : f x + f x = 0 := zmod2_add_self _
  calc
    f x + f (x + u) + f (x + u) + f x = (f x + f x) + (f (x + u) + f (x + u)) := by ring
    _ = 0 := by rw [h1, h2, add_zero]

lemma secondDiff_zero_right {I : Type} (f : (I → ZMod 2) → ZMod 2) (x u : I → ZMod 2) :
    secondDiff f x u 0 = 0 := by
  unfold secondDiff
  simp only [add_zero]
  have h1 : f (x + u) + f (x + u) = 0 := zmod2_add_self _
  have h2 : f x + f x = 0 := zmod2_add_self _
  calc
    f (x + u) + f (x + u) + f x + f x = (f (x + u) + f (x + u)) + (f x + f x) := by ring
    _ = 0 := by rw [h1, h2, add_zero]

lemma secondDiff_zero_left {I : Type} (f : (I → ZMod 2) → ZMod 2) (x v : I → ZMod 2) :
    secondDiff f x 0 v = 0 := by
  rw [secondDiff_comm, secondDiff_zero_right]

lemma isQuadraticFn_zero {I : Type} : IsQuadraticFn (0 : (I → ZMod 2) → ZMod 2) := by
  intro x u v
  simp [secondDiff_zero_fn]

lemma isQuadraticFn_const {I : Type} (c : ZMod 2) :
    IsQuadraticFn (fun _ : I → ZMod 2 => c) := by
  intro x u v
  simp [secondDiff_const]

lemma isQuadraticFn_add {I : Type} {f g : (I → ZMod 2) → ZMod 2}
    (hf : IsQuadraticFn f) (hg : IsQuadraticFn g) : IsQuadraticFn (f + g) := by
  intro x u v
  rw [secondDiff_add, secondDiff_add, hf x u v, hg x u v]

lemma isQuadraticFn_smul {I : Type} (c : ZMod 2) {f : (I → ZMod 2) → ZMod 2}
    (hf : IsQuadraticFn f) : IsQuadraticFn (fun x => c * f x) := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl
  · simpa using isQuadraticFn_const (I := I) 0
  · simpa using hf

lemma isQuadraticFn_sum {I α : Type} (s : Finset α) (F : α → (I → ZMod 2) → ZMod 2)
    (hF : ∀ a ∈ s, IsQuadraticFn (F a)) :
    IsQuadraticFn (fun x => ∑ a ∈ s, F a x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using isQuadraticFn_const (I := I) 0
  | @insert a₀ s' ha₀ ih =>
    have h1 : IsQuadraticFn (F a₀) := hF a₀ (Finset.mem_insert_self a₀ s')
    have h2 : IsQuadraticFn (fun x => ∑ a ∈ s', F a x) :=
      ih fun a ha => hF a (Finset.mem_insert_of_mem ha)
    have hEq : (fun x => ∑ a ∈ insert a₀ s', F a x) = F a₀ + (fun x => ∑ a ∈ s', F a x) := by
      funext x
      exact Finset.sum_insert ha₀
    rw [hEq]
    exact isQuadraticFn_add h1 h2

lemma AffineForm.secondDiff_eq_zero {I : Type} [Fintype I]
    (ℓ : AffineForm I) (x u v : I → ZMod 2) :
    secondDiff ℓ.eval x u v = 0 := by
  unfold secondDiff AffineForm.eval
  simp only [Pi.add_apply]
  have hc : ℓ.const + ℓ.const = 0 := zmod2_add_self ℓ.const
  have hsum :
      (∑ i : I, ℓ.lin i * (x i + u i + v i)) +
        (∑ i : I, ℓ.lin i * (x i + u i)) +
        (∑ i : I, ℓ.lin i * (x i + v i)) +
        (∑ i : I, ℓ.lin i * x i) = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 : ℓ.lin i * x i + ℓ.lin i * x i = 0 := zmod2_add_self _
    have h2 : ℓ.lin i * u i + ℓ.lin i * u i = 0 := zmod2_add_self _
    have h3 : ℓ.lin i * v i + ℓ.lin i * v i = 0 := zmod2_add_self _
    calc
      ℓ.lin i * (x i + u i + v i) + ℓ.lin i * (x i + u i) +
          ℓ.lin i * (x i + v i) + ℓ.lin i * x i
        = (ℓ.lin i * x i + ℓ.lin i * x i) + (ℓ.lin i * x i + ℓ.lin i * x i) +
            (ℓ.lin i * u i + ℓ.lin i * u i) + (ℓ.lin i * v i + ℓ.lin i * v i) := by ring
      _ = 0 := by rw [h1, h2, h3]; ring
  calc
    (ℓ.const + ∑ i, ℓ.lin i * (x i + u i + v i)) +
        (ℓ.const + ∑ i, ℓ.lin i * (x i + u i)) +
        (ℓ.const + ∑ i, ℓ.lin i * (x i + v i)) +
        (ℓ.const + ∑ i, ℓ.lin i * x i)
      = (ℓ.const + ℓ.const) + (ℓ.const + ℓ.const) +
          ((∑ i, ℓ.lin i * (x i + u i + v i)) +
            (∑ i, ℓ.lin i * (x i + u i)) +
            (∑ i, ℓ.lin i * (x i + v i)) +
            (∑ i, ℓ.lin i * x i)) := by ring
    _ = 0 := by rw [hc, hsum]; ring

lemma AffineForm.isQuadraticFn {I : Type} [Fintype I] (ℓ : AffineForm I) :
    IsQuadraticFn ℓ.eval := by
  intro x u v
  rw [ℓ.secondDiff_eq_zero, ℓ.secondDiff_eq_zero]

lemma AffineForm.altMatrix_eq_zero {I : Type} [Fintype I] [DecidableEq I] (ℓ : AffineForm I) :
    altMatrix ℓ.eval = 0 := by
  ext i j
  exact ℓ.secondDiff_eq_zero 0 (Pi.single i 1) (Pi.single j 1)

lemma altMatrix_zero {I : Type} [DecidableEq I] :
    altMatrix (0 : (I → ZMod 2) → ZMod 2) = 0 := by
  ext i j
  exact secondDiff_zero_fn 0 (Pi.single i 1) (Pi.single j 1)

lemma altMatrix_const {I : Type} [DecidableEq I] (c : ZMod 2) :
    altMatrix (fun _ : I → ZMod 2 => c) = 0 := by
  ext i j
  exact secondDiff_const c 0 (Pi.single i 1) (Pi.single j 1)

lemma altMatrix_add {I : Type} [DecidableEq I] (f g : (I → ZMod 2) → ZMod 2) :
    altMatrix (f + g) = altMatrix f + altMatrix g := by
  ext i j
  exact secondDiff_add f g 0 (Pi.single i 1) (Pi.single j 1)

lemma altMatrix_smul {I : Type} [DecidableEq I] (c : ZMod 2) (f : (I → ZMod 2) → ZMod 2) :
    altMatrix (fun x => c * f x) = c • altMatrix f := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl
  · simp [altMatrix_const]
  · simp

lemma altMatrix_sum {I α : Type} [DecidableEq I] (s : Finset α)
    (F : α → (I → ZMod 2) → ZMod 2) :
    altMatrix (fun x => ∑ a ∈ s, F a x) = ∑ a ∈ s, altMatrix (F a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using altMatrix_const (I := I) 0
  | @insert a₀ s' ha₀ ih =>
    have hEq : (fun x => ∑ a ∈ insert a₀ s', F a x) = F a₀ + (fun x => ∑ a ∈ s', F a x) := by
      funext x
      exact Finset.sum_insert ha₀
    rw [hEq, altMatrix_add, ih, Finset.sum_insert ha₀]

lemma altMatrix_diag_zero {I : Type} [DecidableEq I] (f : (I → ZMod 2) → ZMod 2) (i : I) :
    altMatrix f i i = 0 :=
  secondDiff_self f 0 (Pi.single i 1)

lemma altMatrix_symm {I : Type} [DecidableEq I] (f : (I → ZMod 2) → ZMod 2) (i j : I) :
    altMatrix f i j = altMatrix f j i :=
  secondDiff_comm f 0 (Pi.single i 1) (Pi.single j 1)

@[simp]
lemma altMatrix_transpose {I : Type} [DecidableEq I] (f : (I → ZMod 2) → ZMod 2) :
    (altMatrix f)ᵀ = altMatrix f := by
  ext i j
  exact altMatrix_symm f j i

/-- Product of two affine forms has constant second difference `(ℓ₁.lin u)(ℓ₂.lin v) + (ℓ₁.lin v)(ℓ₂.lin u)`. -/
lemma secondDiff_mul_affine {I : Type} [Fintype I]
    (ℓ₁ ℓ₂ : AffineForm I) (x u v : I → ZMod 2) :
    secondDiff (fun z => ℓ₁.eval z * ℓ₂.eval z) x u v =
      (∑ i : I, ℓ₁.lin i * u i) * (∑ j : I, ℓ₂.lin j * v j) +
      (∑ i : I, ℓ₁.lin i * v i) * (∑ j : I, ℓ₂.lin j * u j) := by
  have hlin : ∀ (ℓ : AffineForm I) (a b : I → ZMod 2),
      ℓ.eval (a + b) = ℓ.eval a + ∑ i : I, ℓ.lin i * b i := by
    intro ℓ a b
    unfold AffineForm.eval
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  unfold secondDiff
  dsimp only
  rw [hlin ℓ₁ (x + u) v, hlin ℓ₂ (x + u) v, hlin ℓ₁ x u, hlin ℓ₂ x u,
    hlin ℓ₁ x v, hlin ℓ₂ x v]
  set A₁ := ℓ₁.eval x
  set A₂ := ℓ₂.eval x
  set U₁ := ∑ i : I, ℓ₁.lin i * u i
  set U₂ := ∑ i : I, ℓ₂.lin i * u i
  set V₁ := ∑ i : I, ℓ₁.lin i * v i
  set V₂ := ∑ i : I, ℓ₂.lin i * v i
  have h1 : A₁ * A₂ + A₁ * A₂ = 0 := zmod2_add_self _
  have h2 : A₁ * U₂ + A₁ * U₂ = 0 := zmod2_add_self _
  have h3 : A₁ * V₂ + A₁ * V₂ = 0 := zmod2_add_self _
  have h4 : U₁ * A₂ + U₁ * A₂ = 0 := zmod2_add_self _
  have h5 : V₁ * A₂ + V₁ * A₂ = 0 := zmod2_add_self _
  have h6 : U₁ * U₂ + U₁ * U₂ = 0 := zmod2_add_self _
  have h7 : V₁ * V₂ + V₁ * V₂ = 0 := zmod2_add_self _
  calc
    (A₁ + U₁ + V₁) * (A₂ + U₂ + V₂) + (A₁ + U₁) * (A₂ + U₂) +
        (A₁ + V₁) * (A₂ + V₂) + A₁ * A₂
      = (U₁ * V₂ + V₁ * U₂) +
          ((A₁ * A₂ + A₁ * A₂) + (A₁ * A₂ + A₁ * A₂) +
            (A₁ * U₂ + A₁ * U₂) + (A₁ * V₂ + A₁ * V₂) +
            (U₁ * A₂ + U₁ * A₂) + (V₁ * A₂ + V₁ * A₂) +
            (U₁ * U₂ + U₁ * U₂) + (V₁ * V₂ + V₁ * V₂)) := by ring
    _ = U₁ * V₂ + V₁ * U₂ := by rw [h1, h2, h3, h4, h5, h6, h7]; ring

lemma isQuadraticFn_mul_affine {I : Type} [Fintype I] (ℓ₁ ℓ₂ : AffineForm I) :
    IsQuadraticFn (fun z => ℓ₁.eval z * ℓ₂.eval z) := by
  intro x u v
  rw [secondDiff_mul_affine, secondDiff_mul_affine]

lemma altMatrix_mul_affine {I : Type} [Fintype I] [DecidableEq I] (ℓ₁ ℓ₂ : AffineForm I) :
    altMatrix (fun z => ℓ₁.eval z * ℓ₂.eval z) = wedgeForm ℓ₁.lin ℓ₂.lin := by
  ext i j
  unfold altMatrix wedgeForm
  rw [secondDiff_mul_affine]
  simp [Pi.single_apply, mul_comm]

/-- Subadditivity of matrix rank over `ZMod 2`. -/
lemma matrix_rank_add_le {I J : Type} [Fintype I] [Fintype J]
    (A B : Matrix I J (ZMod 2)) : (A + B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank, Matrix.rank, Matrix.rank, Matrix.mulVecLin_add]
  have hmono := Submodule.finrank_mono (LinearMap.range_add_le A.mulVecLin B.mulVecLin)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  omega

lemma matrix_rank_sum_le {I J α : Type} [Fintype I] [Fintype J]
    (s : Finset α) (M : α → Matrix I J (ZMod 2)) :
    (∑ a ∈ s, M a).rank ≤ ∑ a ∈ s, (M a).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a₀ s' ha₀ ih =>
    rw [Finset.sum_insert ha₀, Finset.sum_insert ha₀]
    exact (matrix_rank_add_le _ _).trans (Nat.add_le_add_left ih _)

lemma wedgeForm_eq_vecMulVec_add {I : Type} (a b : I → ZMod 2) :
    wedgeForm a b = Matrix.vecMulVec a b + Matrix.vecMulVec b a := by
  ext i j
  rfl

lemma rank_wedgeForm_le_two {I : Type} [Fintype I] (a b : I → ZMod 2) :
    (wedgeForm a b).rank ≤ 2 := by
  rw [wedgeForm_eq_vecMulVec_add]
  calc
    (Matrix.vecMulVec a b + Matrix.vecMulVec b a).rank
      ≤ (Matrix.vecMulVec a b).rank + (Matrix.vecMulVec b a).rank := matrix_rank_add_le _ _
    _ ≤ 1 + 1 := Nat.add_le_add (Matrix.rank_vecMulVec_le a b) (Matrix.rank_vecMulVec_le b a)
    _ = 2 := rfl

/-! ## Bilinearity of `secondDiff f 0` and Exact Characterization of `altMatrix f = 0` -/

lemma secondDiff_add_left {I : Type} {f : (I → ZMod 2) → ZMod 2} (hf : IsQuadraticFn f)
    (u₁ u₂ v : I → ZMod 2) :
    secondDiff f 0 (u₁ + u₂) v = secondDiff f 0 u₁ v + secondDiff f 0 u₂ v := by
  have h1 := hf u₁ u₂ v
  unfold secondDiff at h1 ⊢
  simp only [zero_add] at h1 ⊢
  have ha : f (u₁ + v) + f (u₁ + v) = 0 := zmod2_add_self _
  have hb : f u₁ + f u₁ = 0 := zmod2_add_self _
  calc
    f (u₁ + u₂ + v) + f (u₁ + u₂) + f v + f 0
      = f (u₁ + u₂ + v) + f (u₁ + u₂) + f v + f 0 +
          (f (u₁ + v) + f (u₁ + v)) + (f u₁ + f u₁) := by
          rw [ha, hb, add_zero, add_zero]
    _ = (f (u₁ + u₂ + v) + f (u₁ + u₂) + f (u₁ + v) + f u₁) +
          (f (u₁ + v) + f u₁ + f v + f 0) := by ring
    _ = (f (u₁ + v) + f u₁ + f v + f 0) +
          (f (u₂ + v) + f u₂ + f v + f 0) := by rw [h1]; ring

lemma secondDiff_add_right {I : Type} {f : (I → ZMod 2) → ZMod 2} (hf : IsQuadraticFn f)
    (u v₁ v₂ : I → ZMod 2) :
    secondDiff f 0 u (v₁ + v₂) = secondDiff f 0 u v₁ + secondDiff f 0 u v₂ := by
  rw [secondDiff_comm f 0 u (v₁ + v₂), secondDiff_add_left hf v₁ v₂ u,
    secondDiff_comm f 0 v₁ u, secondDiff_comm f 0 v₂ u]

lemma secondDiff_smul_left {I : Type} (f : (I → ZMod 2) → ZMod 2)
    (c : ZMod 2) (u v : I → ZMod 2) :
    secondDiff f 0 (c • u) v = c * secondDiff f 0 u v := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl
  · simp [secondDiff_zero_left]
  · simp

lemma secondDiff_smul_right {I : Type} (f : (I → ZMod 2) → ZMod 2)
    (c : ZMod 2) (u v : I → ZMod 2) :
    secondDiff f 0 u (c • v) = c * secondDiff f 0 u v := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl
  · simp [secondDiff_zero_right]
  · simp

lemma secondDiff_sum_left {I α : Type} {f : (I → ZMod 2) → ZMod 2} (hf : IsQuadraticFn f)
    (s : Finset α) (U : α → I → ZMod 2) (v : I → ZMod 2) :
    secondDiff f 0 (∑ a ∈ s, U a) v = ∑ a ∈ s, secondDiff f 0 (U a) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [secondDiff_zero_left]
  | @insert a₀ s' ha₀ ih =>
    rw [Finset.sum_insert ha₀, secondDiff_add_left hf, ih, Finset.sum_insert ha₀]

lemma secondDiff_sum_right {I α : Type} {f : (I → ZMod 2) → ZMod 2} (hf : IsQuadraticFn f)
    (u : I → ZMod 2) (s : Finset α) (V : α → I → ZMod 2) :
    secondDiff f 0 u (∑ a ∈ s, V a) = ∑ a ∈ s, secondDiff f 0 u (V a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [secondDiff_zero_right]
  | @insert a₀ s' ha₀ ih =>
    rw [Finset.sum_insert ha₀, secondDiff_add_right hf, ih, Finset.sum_insert ha₀]

lemma pi_eq_sum_single {I : Type} [Fintype I] [DecidableEq I] (u : I → ZMod 2) :
    u = ∑ i : I, u i • Pi.single i (1 : ZMod 2) := by
  funext j
  simp [Pi.single_apply]

lemma secondDiff_eq_bilinear_altMatrix {I : Type} [Fintype I] [DecidableEq I]
    {f : (I → ZMod 2) → ZMod 2} (hf : IsQuadraticFn f) (u v : I → ZMod 2) :
    secondDiff f 0 u v = ∑ i : I, ∑ j : I, u i * altMatrix f i j * v j := by
  conv_lhs => rw [pi_eq_sum_single u, pi_eq_sum_single v]
  rw [secondDiff_sum_left hf]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [secondDiff_smul_left, secondDiff_sum_right hf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [secondDiff_smul_right]
  dsimp [altMatrix]
  ring

/-- A quadratic Boolean function whose alternating matrix vanishes is affine (`AffineForm`). -/
lemma eq_affineForm_of_altMatrix_eq_zero {I : Type} [Fintype I] [DecidableEq I]
    {f : (I → ZMod 2) → ZMod 2} (hf : IsQuadraticFn f) (hM : altMatrix f = 0) :
    ∀ x : I → ZMod 2,
      f x = (AffineForm.mk (f 0) (fun i => f (Pi.single i 1) + f 0)).eval x := by
  have hsd0 : ∀ u v : I → ZMod 2, secondDiff f 0 u v = 0 := by
    intro u v
    rw [secondDiff_eq_bilinear_altMatrix hf, hM]
    simp
  let L : (I → ZMod 2) → ZMod 2 := fun u => f u + f 0
  have hL0 : L 0 = 0 := zmod2_add_self (f 0)
  have hL_add : ∀ u v : I → ZMod 2, L (u + v) = L u + L v := by
    intro u v
    have h0 := hsd0 u v
    unfold secondDiff at h0
    simp only [zero_add] at h0
    dsimp [L]
    have hc : f 0 + f 0 = 0 := zmod2_add_self (f 0)
    have hsum : (f (u + v) + f 0) + ((f u + f 0) + (f v + f 0)) =
        f (u + v) + f u + f v + f 0 + (f 0 + f 0) := by ring
    have hzero : (f (u + v) + f 0) + ((f u + f 0) + (f v + f 0)) = 0 := by
      rw [hsum, h0, hc, add_zero]
    have hadd_eq : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
    exact hadd_eq _ _ hzero
  have hL_smul : ∀ (c : ZMod 2) (u : I → ZMod 2), L (c • u) = c * L u := by
    intro c u
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · simpa using hL0
    · simp
  have hL_sum : ∀ (s : Finset I) (U : I → I → ZMod 2),
      L (∑ i ∈ s, U i) = ∑ i ∈ s, L (U i) := by
    intro s U
    induction s using Finset.induction_on with
    | empty => simpa using hL0
    | @insert i₀ s' hi₀ ih =>
      rw [Finset.sum_insert hi₀, hL_add, ih, Finset.sum_insert hi₀]
  intro x
  have hx : L x = ∑ i : I, (f (Pi.single i 1) + f 0) * x i := by
    conv_lhs => rw [pi_eq_sum_single x]
    rw [hL_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hL_smul]
    dsimp [L]
    ring
  unfold AffineForm.eval
  dsimp only
  rw [← hx]
  dsimp [L]
  have hc : f 0 + f 0 = 0 := zmod2_add_self (f 0)
  calc
    f x = (f 0 + f 0) + f x := by rw [hc, zero_add]
    _ = f 0 + (f x + f 0) := by ring

/-! ## Canonical Upper-Triangular Quadratic Reconstruction on `Fin N` -/

/-- Upper-triangular quadratic form `∑_{i < j} M_{i, j} x_i x_j` on `Fin N → ZMod 2`. -/
def upperQuad {N : ℕ} (M : Matrix (Fin N) (Fin N) (ZMod 2)) (x : Fin N → ZMod 2) : ZMod 2 :=
  ∑ i : Fin N, ∑ j : Fin N, if i < j then M i j * (x i * x j) else 0

lemma isQuadraticFn_upperQuad {N : ℕ} (M : Matrix (Fin N) (Fin N) (ZMod 2)) :
    IsQuadraticFn (upperQuad M) := by
  unfold upperQuad
  refine isQuadraticFn_sum Finset.univ _ fun i _ => ?_
  refine isQuadraticFn_sum Finset.univ _ fun j _ => ?_
  by_cases hij : i < j
  · simp only [hij, ↓reduceIte]
    refine isQuadraticFn_smul (M i j) ?_
    let ℓi : AffineForm (Fin N) := { const := 0, lin := Pi.single i 1 }
    let ℓj : AffineForm (Fin N) := { const := 0, lin := Pi.single j 1 }
    have hprod : (fun x : Fin N → ZMod 2 => x i * x j) =
        fun x => ℓi.eval x * ℓj.eval x := by
      funext x
      simp [ℓi, ℓj, AffineForm.eval, Pi.single_apply]
    rw [hprod]
    exact isQuadraticFn_mul_affine ℓi ℓj
  · simp only [hij, ↓reduceIte]
    exact isQuadraticFn_const 0

lemma altMatrix_upperQuad {N : ℕ} (M : Matrix (Fin N) (Fin N) (ZMod 2))
    (hdiag : ∀ i, M i i = 0) (hsym : ∀ i j, M i j = M j i) :
    altMatrix (upperQuad M) = M := by
  unfold upperQuad
  rw [altMatrix_sum]
  ext p q
  rw [Matrix.sum_apply]
  have hrow : ∀ i : Fin N,
      altMatrix (fun x : Fin N → ZMod 2 =>
        ∑ j : Fin N, if i < j then M i j * (x i * x j) else 0) p q =
      ∑ j : Fin N, if i < j then M i j * (wedgeForm (Pi.single i 1) (Pi.single j 1) p q) else 0 := by
    intro i
    rw [altMatrix_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte]
      let ℓi : AffineForm (Fin N) := { const := 0, lin := Pi.single i 1 }
      let ℓj : AffineForm (Fin N) := { const := 0, lin := Pi.single j 1 }
      have hprod : (fun x : Fin N → ZMod 2 => M i j * (x i * x j)) =
          fun x => M i j * (ℓi.eval x * ℓj.eval x) := by
        funext x
        simp [ℓi, ℓj, AffineForm.eval, Pi.single_apply]
      rw [hprod, altMatrix_smul, altMatrix_mul_affine]
      rfl
    · simp only [hij, ↓reduceIte, altMatrix_const, Matrix.zero_apply]
  simp_rw [hrow]
  rcases lt_trichotomy p q with hpq | rfl | hqp
  · rw [Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single q]
      · simp [hpq, wedgeForm, ne_of_lt hpq, ne_comm.mpr (ne_of_lt hpq)]
      · intro j _ hjq
        by_cases hpj : p < j
        · simp [hpj, wedgeForm, Pi.single_apply, hjq.symm, ne_of_lt hpq]
        · simp [hpj]
      · intro h; exact absurd (Finset.mem_univ q) h
    · intro i _ hip
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hij : i < j
      · simp only [hij, ↓reduceIte, wedgeForm]
        rw [Pi.single_eq_of_ne hip.symm, zero_mul, zero_add]
        by_cases hpj : p = j
        · subst hpj
          have hqi : q ≠ i := ne_of_gt (hij.trans hpq)
          rw [Pi.single_eq_of_ne hqi, mul_zero, mul_zero]
        · rw [Pi.single_eq_of_ne hpj, zero_mul, mul_zero]
      · simp [hij]
    · intro h; exact absurd (Finset.mem_univ p) h
  · rw [hdiag p]
    refine Finset.sum_eq_zero fun i _ => ?_
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte, wedgeForm]
      rw [mul_comm ((Pi.single j (1 : ZMod 2) : Fin N → ZMod 2) p), zmod2_add_self, mul_zero]
    · simp [hij]
  · rw [Finset.sum_eq_single q]
    · rw [Finset.sum_eq_single p]
      · rw [hsym p q]
        simp [hqp, wedgeForm, ne_of_lt hqp, ne_comm.mpr (ne_of_lt hqp)]
      · intro j _ hjp
        by_cases hqj : q < j
        · simp [hqj, wedgeForm, Pi.single_apply, hjp.symm, ne_of_lt hqp]
        · simp [hqj]
      · intro h; exact absurd (Finset.mem_univ p) h
    · intro i _ hiq
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hij : i < j
      · simp only [hij, ↓reduceIte, wedgeForm]
        rw [Pi.single_eq_of_ne hiq.symm, mul_zero, add_zero]
        by_cases hqj : q = j
        · subst hqj
          have hpi : p ≠ i := ne_of_gt (hij.trans hqp)
          rw [Pi.single_eq_of_ne hpi, zero_mul, mul_zero]
        · rw [Pi.single_eq_of_ne hqj, mul_zero, mul_zero]
      · simp [hij]
    · intro h; exact absurd (Finset.mem_univ q) h

/-- Every quadratic Boolean function on `Fin N → ZMod 2` decomposes as `ℓ.eval x + upperQuad (altMatrix f) x`. -/
lemma eq_affine_add_upperQuad {N : ℕ} {f : (Fin N → ZMod 2) → ZMod 2}
    (hf : IsQuadraticFn f) :
    ∃ ℓ : AffineForm (Fin N), ∀ x : Fin N → ZMod 2,
      f x = ℓ.eval x + upperQuad (altMatrix f) x := by
  let d : (Fin N → ZMod 2) → ZMod 2 := f + upperQuad (altMatrix f)
  have hd_quad : IsQuadraticFn d := isQuadraticFn_add hf (isQuadraticFn_upperQuad _)
  have hd_alt : altMatrix d = 0 := by
    dsimp [d]
    rw [altMatrix_add,
      altMatrix_upperQuad (altMatrix f) (altMatrix_diag_zero f) (altMatrix_symm f)]
    ext i j
    exact zmod2_add_self _
  let ℓ : AffineForm (Fin N) :=
    { const := d 0, lin := fun i => d (Pi.single i 1) + d 0 }
  refine ⟨ℓ, fun x => ?_⟩
  have hdx : d x = ℓ.eval x := eq_affineForm_of_altMatrix_eq_zero hd_quad hd_alt x
  dsimp [d] at hdx
  have hu : upperQuad (altMatrix f) x + upperQuad (altMatrix f) x = 0 := zmod2_add_self _
  calc
    f x = (f x + upperQuad (altMatrix f) x) + upperQuad (altMatrix f) x := by
      calc
        f x = f x + (upperQuad (altMatrix f) x + upperQuad (altMatrix f) x) := by
          rw [hu, add_zero]
        _ = (f x + upperQuad (altMatrix f) x) + upperQuad (altMatrix f) x := by ring
    _ = ℓ.eval x + upperQuad (altMatrix f) x := by rw [hdx]

/-! ## Invertible `𝔽₂`-Affine Coordinate Transformations (`AffEquiv`) -/

/-- An invertible `𝔽₂`-affine coordinate map `x ↦ L x + shift` from `I → ZMod 2` to `J → ZMod 2`. -/
structure AffEquiv (I J : Type) where
  lin : (I → ZMod 2) ≃ₗ[ZMod 2] (J → ZMod 2)
  shift : J → ZMod 2

def AffEquiv.toFun {I J : Type} (Φ : AffEquiv I J) (x : I → ZMod 2) : J → ZMod 2 :=
  Φ.lin x + Φ.shift

def AffEquiv.toEquiv {I J : Type} (Φ : AffEquiv I J) : (I → ZMod 2) ≃ (J → ZMod 2) where
  toFun := Φ.toFun
  invFun y := Φ.lin.symm (y + Φ.shift)
  left_inv x := by
    dsimp [AffEquiv.toFun]
    have hs : Φ.shift + Φ.shift = 0 := by funext j; exact zmod2_add_self _
    have h1 : Φ.lin x + Φ.shift + Φ.shift = Φ.lin x := by
      rw [add_assoc, hs, add_zero]
    rw [h1]
    exact Φ.lin.symm_apply_apply x
  right_inv y := by
    dsimp [AffEquiv.toFun]
    rw [Φ.lin.apply_symm_apply]
    have hs : Φ.shift + Φ.shift = 0 := by funext j; exact zmod2_add_self _
    rw [add_assoc, hs, add_zero]

def AffEquiv.refl (I : Type) : AffEquiv I I where
  lin := LinearEquiv.refl (ZMod 2) (I → ZMod 2)
  shift := 0

def AffEquiv.symm {I J : Type} (Φ : AffEquiv I J) : AffEquiv J I where
  lin := Φ.lin.symm
  shift := Φ.lin.symm Φ.shift

def AffEquiv.trans {I J K : Type} (Φ₁ : AffEquiv I J) (Φ₂ : AffEquiv J K) : AffEquiv I K where
  lin := Φ₁.lin.trans Φ₂.lin
  shift := Φ₂.lin Φ₁.shift + Φ₂.shift

def AffEquiv.ofShift {I : Type} (s : I → ZMod 2) : AffEquiv I I where
  lin := LinearEquiv.refl (ZMod 2) (I → ZMod 2)
  shift := s

def AffEquiv.ofIndexEquiv {I J : Type} (e : I ≃ J) : AffEquiv I J where
  lin := LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm
  shift := 0

/-- Construct an `AffEquiv I I` from a self-inverse `𝔽₂`-linear map `T` (`T (T x) = x`). -/
def AffEquiv.ofLinearInvol {I : Type}
    (T : (I → ZMod 2) →ₗ[ZMod 2] (I → ZMod 2)) (hT : ∀ x, T (T x) = x) : AffEquiv I I where
  lin :=
    { toFun := T
      invFun := T
      map_add' := T.map_add'
      map_smul' := T.map_smul'
      left_inv := hT
      right_inv := hT }
  shift := 0

@[simp]
lemma AffEquiv.symm_toFun {I J : Type} (Φ : AffEquiv I J) (y : J → ZMod 2) :
    Φ.toFun (Φ.symm.toFun y) = y := by
  dsimp [AffEquiv.toFun, AffEquiv.symm]
  rw [← map_add, Φ.lin.apply_symm_apply]
  have hs : Φ.shift + Φ.shift = 0 := by funext j; exact zmod2_add_self _
  rw [add_assoc, hs, add_zero]

@[simp]
lemma AffEquiv.toFun_symm {I J : Type} (Φ : AffEquiv I J) (x : I → ZMod 2) :
    Φ.symm.toFun (Φ.toFun x) = x := by
  dsimp [AffEquiv.toFun, AffEquiv.symm]
  rw [← map_add]
  have hs : Φ.shift + Φ.shift = 0 := by funext j; exact zmod2_add_self _
  have h1 : Φ.lin x + Φ.shift + Φ.shift = Φ.lin x := by rw [add_assoc, hs, add_zero]
  rw [h1, Φ.lin.symm_apply_apply]

@[simp]
lemma AffEquiv.trans_toFun {I J K : Type} (Φ₁ : AffEquiv I J) (Φ₂ : AffEquiv J K)
    (x : I → ZMod 2) :
    (Φ₁.trans Φ₂).toFun x = Φ₂.toFun (Φ₁.toFun x) := by
  dsimp [AffEquiv.toFun, AffEquiv.trans]
  rw [map_add, add_assoc]

lemma secondDiff_comp_affEquiv {I J : Type} (Φ : AffEquiv I J)
    (f : (J → ZMod 2) → ZMod 2) (x u v : I → ZMod 2) :
    secondDiff (f ∘ Φ.toFun) x u v = secondDiff f (Φ.toFun x) (Φ.lin u) (Φ.lin v) := by
  unfold secondDiff AffEquiv.toFun
  dsimp only [Function.comp_apply]
  have h1 : Φ.lin (x + u + v) + Φ.shift = (Φ.lin x + Φ.shift) + Φ.lin u + Φ.lin v := by
    rw [map_add, map_add]; abel
  have h2 : Φ.lin (x + u) + Φ.shift = (Φ.lin x + Φ.shift) + Φ.lin u := by
    rw [map_add]; abel
  have h3 : Φ.lin (x + v) + Φ.shift = (Φ.lin x + Φ.shift) + Φ.lin v := by
    rw [map_add]; abel
  rw [h1, h2, h3]

lemma isQuadraticFn_comp_affEquiv {I J : Type} (Φ : AffEquiv I J)
    {f : (J → ZMod 2) → ZMod 2} (hf : IsQuadraticFn f) :
    IsQuadraticFn (f ∘ Φ.toFun) := by
  intro x u v
  rw [secondDiff_comp_affEquiv, secondDiff_comp_affEquiv,
    hf (Φ.toFun x) (Φ.lin u) (Φ.lin v), ← hf (Φ.toFun 0) (Φ.lin u) (Φ.lin v)]

lemma hammingWt_comp_affEquiv {I J : Type} [Fintype I] [Fintype J]
    (Φ : AffEquiv I J) (f : (J → ZMod 2) → ZMod 2) :
    hammingWt (f ∘ Φ.toFun) = hammingWt f :=
  hammingWt_comp_equiv Φ.toEquiv f

/-- Matrix of the linear part `Φ.lin` with respect to standard bases. -/
def AffEquiv.linMat {I J : Type} [DecidableEq I] (Φ : AffEquiv I J) : Matrix J I (ZMod 2) :=
  fun j i => Φ.lin (Pi.single i 1) j

lemma altMatrix_comp_affEquiv {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (Φ : AffEquiv I J) {f : (J → ZMod 2) → ZMod 2} (hf : IsQuadraticFn f) :
    altMatrix (f ∘ Φ.toFun) = Φ.linMatᵀ * altMatrix f * Φ.linMat := by
  ext i₁ i₂
  change secondDiff (f ∘ Φ.toFun) 0 (Pi.single i₁ 1) (Pi.single i₂ 1) =
    (Φ.linMatᵀ * altMatrix f * Φ.linMat) i₁ i₂
  rw [secondDiff_comp_affEquiv, hf (Φ.toFun 0), secondDiff_eq_bilinear_altMatrix hf]
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply, AffEquiv.linMat, Finset.sum_mul]
  rw [Finset.sum_comm]

lemma rank_altMatrix_comp_affEquiv {I J : Type}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (Φ : AffEquiv I J) {f : (J → ZMod 2) → ZMod 2} (hf : IsQuadraticFn f) :
    (altMatrix (f ∘ Φ.toFun)).rank = (altMatrix f).rank := by
  have h1 : (altMatrix (f ∘ Φ.toFun)).rank ≤ (altMatrix f).rank := by
    rw [altMatrix_comp_affEquiv Φ hf]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hf' : IsQuadraticFn (f ∘ Φ.toFun) := isQuadraticFn_comp_affEquiv Φ hf
  have hrestore : (f ∘ Φ.toFun) ∘ Φ.symm.toFun = f := by
    funext y
    simp
  have h2 : (altMatrix f).rank ≤ (altMatrix (f ∘ Φ.toFun)).rank := by
    conv_lhs => rw [← hrestore]
    rw [altMatrix_comp_affEquiv Φ.symm hf']
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  exact le_antisymm h1 h2

lemma AffineForm.comp_affEquiv {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (ℓ : AffineForm J) (Φ : AffEquiv I J) :
    ∃ ℓ' : AffineForm I, ∀ x : I → ZMod 2, ℓ'.eval x = ℓ.eval (Φ.toFun x) := by
  refine ⟨{ const := ℓ.eval Φ.shift
            lin := fun i => ∑ j : J, ℓ.lin j * Φ.lin (Pi.single i 1) j }, fun x => ?_⟩
  unfold AffineForm.eval AffEquiv.toFun
  dsimp only
  have hlin_x : Φ.lin x = ∑ i : I, x i • Φ.lin (Pi.single i 1) := by
    conv_lhs => rw [pi_eq_sum_single x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => map_smul Φ.lin (x i) (Pi.single i 1)
  rw [hlin_x]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib]
  have hswap :
      (∑ i : I, (∑ j : J, ℓ.lin j * Φ.lin (Pi.single i 1) j) * x i) =
      ∑ j : J, ℓ.lin j * (∑ i : I, x i * Φ.lin (Pi.single i 1) j) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hswap]
  ring

lemma wedgeForm_comp_matrix {I J : Type} [Fintype J]
    (P : Matrix J I (ZMod 2)) (a b : J → ZMod 2) :
    Pᵀ * wedgeForm a b * P =
      wedgeForm (fun i => ∑ j : J, P j i * a j) (fun i => ∑ j : J, P j i * b j) := by
  ext i₁ i₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, wedgeForm]
  have hL :
      (∑ x : J, ∑ y : J, P y i₁ * (a y * b x) * P x i₂) =
      (∑ j : J, P j i₁ * a j) * (∑ j : J, P j i₂ * b j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  have hR :
      (∑ x : J, ∑ y : J, P y i₁ * (b y * a x) * P x i₂) =
      (∑ j : J, P j i₁ * b j) * (∑ j : J, P j i₂ * a j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  calc
    (∑ x : J, (∑ y : J, P y i₁ * (a y * b x + b y * a x)) * P x i₂)
      = (∑ x : J, ∑ y : J, P y i₁ * (a y * b x) * P x i₂) +
          (∑ x : J, ∑ y : J, P y i₁ * (b y * a x) * P x i₂) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        ring
    _ = (∑ j : J, P j i₁ * a j) * (∑ j : J, P j i₂ * b j) +
          (∑ j : J, P j i₁ * b j) * (∑ j : J, P j i₂ * a j) := by rw [hL, hR]

/-! ## Dickson Symplectic Decoupling and Weight Spectrum (`Proposition 3AR.0a`) -/

/-- Rank of a block-diagonal matrix `[[0, 1; 1, 0], 0; 0, B']` on `Fin 2 ⊕ Fin M` equals `2 + B'.rank`. -/
lemma rank_symplectic_block {M : ℕ} (B' : Matrix (Fin M) (Fin M) (ZMod 2)) :
    let J₂ : Matrix (Fin 2) (Fin 2) (ZMod 2) := ![![0, 1], ![1, 0]]
    (Matrix.fromBlocks J₂ 0 0 B').rank = 2 + B'.rank := by
  intro J₂
  let A := Matrix.fromBlocks J₂ (0 : Matrix (Fin 2) (Fin M) (ZMod 2))
    (0 : Matrix (Fin M) (Fin 2) (ZMod 2)) B'
  change A.rank = 2 + B'.rank
  rw [Matrix.rank, Matrix.rank]
  have hJ₂_inv : ∀ u : Fin 2 → ZMod 2, J₂ *ᵥ (J₂ *ᵥ u) = u := by
    intro u
    funext i
    fin_cases i <;> simp [J₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hA_apply : ∀ v : Fin 2 ⊕ Fin M → ZMod 2,
      A *ᵥ v = Sum.elim (J₂ *ᵥ (v ∘ Sum.inl)) (B' *ᵥ (v ∘ Sum.inr)) := by
    intro v
    funext idx
    cases idx with
    | inl i =>
      simp [A, Matrix.fromBlocks, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    | inr k =>
      simp [A, Matrix.fromBlocks, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  let eRange : ((Fin 2 → ZMod 2) × LinearMap.range B'.mulVecLin) ≃ₗ[ZMod 2]
      LinearMap.range A.mulVecLin :=
    { toFun := fun p =>
        ⟨Sum.elim p.1 p.2.1, by
          rcases p.2.2 with ⟨w, hw⟩
          refine ⟨Sum.elim (J₂ *ᵥ p.1) w, ?_⟩
          change A *ᵥ Sum.elim (J₂ *ᵥ p.1) w = Sum.elim p.1 p.2.1
          rw [hA_apply]
          have h1 : (Sum.elim (J₂ *ᵥ p.1) w ∘ Sum.inl) = J₂ *ᵥ p.1 := rfl
          have h2 : (Sum.elim (J₂ *ᵥ p.1) w ∘ Sum.inr) = w := rfl
          rw [h1, h2, hJ₂_inv]
          change Sum.elim p.1 (B'.mulVecLin w) = Sum.elim p.1 p.2.1
          rw [hw]⟩
      invFun := fun q =>
        (q.1 ∘ Sum.inl, ⟨q.1 ∘ Sum.inr, by
          rcases q.2 with ⟨v, hv⟩
          refine ⟨v ∘ Sum.inr, ?_⟩
          have hv' : A *ᵥ v = q.1 := hv
          rw [← hv', hA_apply]
          rfl⟩)
      map_add' := fun p₁ p₂ => by
        ext idx
        cases idx <;> rfl
      map_smul' := fun c p => by
        ext idx
        cases idx <;> rfl
      left_inv := fun p => by
        ext
        · rfl
        · rfl
      right_inv := fun q => by
        ext idx
        cases idx <;> rfl }
  rw [← eRange.finrank_eq, Module.finrank_prod, Module.finrank_fin_fun]

/-- Split `Fin (M + 2) ≃ Fin 2 ⊕ Fin M`. -/
def finTwoAddEquiv (M : ℕ) : Fin 2 ⊕ Fin M ≃ Fin (M + 2) :=
  (finSumFinEquiv (m := 2) (n := M)).trans (finCongr (Nat.add_comm 2 M))

lemma finTwoAddEquiv_inl_zero (M : ℕ) :
    finTwoAddEquiv M (Sum.inl 0) = ⟨0, by omega⟩ := rfl

lemma finTwoAddEquiv_inl_one (M : ℕ) :
    finTwoAddEquiv M (Sum.inl 1) = ⟨1, by omega⟩ := rfl

lemma finTwoAddEquiv_inr (M : ℕ) (k : Fin M) :
    finTwoAddEquiv M (Sum.inr k) = ⟨k.1 + 2, by omega⟩ := by
  ext
  dsimp [finTwoAddEquiv, finSumFinEquiv, finCongr]
  omega

lemma fin_idx0_ne_idx1 (M : ℕ) :
    (⟨0, by omega⟩ : Fin (M + 2)) ≠ ⟨1, by omega⟩ := by
  intro h
  exact Nat.zero_ne_one (congrArg Fin.val h)

lemma fin_idx1_ne_idx0 (M : ℕ) :
    (⟨1, by omega⟩ : Fin (M + 2)) ≠ ⟨0, by omega⟩ :=
  (fin_idx0_ne_idx1 M).symm

lemma fin_idx0_lt_idx1 (M : ℕ) :
    (⟨0, by omega⟩ : Fin (M + 2)) < ⟨1, by omega⟩ := by
  simp

lemma fin_not_idx1_lt_idx0 (M : ℕ) :
    ¬ ((⟨1, by omega⟩ : Fin (M + 2)) < ⟨0, by omega⟩) := by
  simp

lemma fin_add_two_ne_idx0 (M : ℕ) (k : Fin M) :
    (⟨k.1 + 2, by omega⟩ : Fin (M + 2)) ≠ ⟨0, by omega⟩ := by
  intro h
  have hval : k.1 + 2 = 0 := congrArg Fin.val h
  omega

lemma fin_add_two_ne_idx1 (M : ℕ) (k : Fin M) :
    (⟨k.1 + 2, by omega⟩ : Fin (M + 2)) ≠ ⟨1, by omega⟩ := by
  intro h
  have hval : k.1 + 2 = 1 := congrArg Fin.val h
  omega

/-- One-step Dickson symplectic decoupling on `Fin (M + 2)`. -/
lemma dickson_step_decouple {M : ℕ} {h : (Fin (M + 2) → ZMod 2) → ZMod 2}
    (hh : IsQuadraticFn h) (hM_ne : altMatrix h ≠ 0) :
    ∃ (Φ : AffEquiv (Fin (M + 2)) (Fin (M + 2))) (h' : (Fin M → ZMod 2) → ZMod 2),
      IsQuadraticFn h' ∧
      (∀ z : Fin (M + 2) → ZMod 2,
        h (Φ.toFun z) = z ⟨0, by omega⟩ * z ⟨1, by omega⟩ +
          h' (fun k : Fin M => z ⟨k.1 + 2, by omega⟩)) ∧
      (altMatrix h).rank = 2 + (altMatrix h').rank ∧
      hammingWt h = 2 ^ M + 2 * hammingWt h' := by
  classical
  let idx0 : Fin (M + 2) := ⟨0, by omega⟩
  let idx1 : Fin (M + 2) := ⟨1, by omega⟩
  have hex_pair : ∃ i₁ i₂ : Fin (M + 2), i₁ ≠ i₂ ∧ altMatrix h i₁ i₂ = 1 := by
    by_contra hnone
    apply hM_ne
    ext i₁ i₂
    by_cases hEq : i₁ = i₂
    · subst hEq; exact altMatrix_diag_zero h i₁
    · by_contra h1
      exact hnone ⟨i₁, i₂, hEq, (zmod2_ne_zero_iff _).mp h1⟩
  rcases hex_pair with ⟨i₁, i₂, hi₁₂, hB₁₂⟩
  let σ₁ : Fin (M + 2) ≃ Fin (M + 2) := Equiv.swap idx0 i₁
  let i₂' : Fin (M + 2) := σ₁ i₂
  have hi₂'_ne0 : i₂' ≠ idx0 := by
    intro h0
    have : σ₁ i₂ = σ₁ i₁ := h0.trans (Equiv.swap_apply_right idx0 i₁).symm
    exact hi₁₂ (σ₁.injective this).symm
  let σ₂ : Fin (M + 2) ≃ Fin (M + 2) := Equiv.swap idx1 i₂'
  let σ : Fin (M + 2) ≃ Fin (M + 2) := σ₂.trans σ₁
  have hσ0 : σ idx0 = i₁ := by
    dsimp [σ]
    have h1 : σ₂ idx0 = idx0 :=
      Equiv.swap_apply_of_ne_of_ne (fin_idx0_ne_idx1 M) hi₂'_ne0.symm
    rw [h1, Equiv.swap_apply_left]
  have hσ1 : σ idx1 = i₂ := by
    dsimp [σ, i₂']
    rw [Equiv.swap_apply_left, Equiv.swap_apply_self]
  let Φ_perm : AffEquiv (Fin (M + 2)) (Fin (M + 2)) := AffEquiv.ofIndexEquiv σ
  let h₁ : (Fin (M + 2) → ZMod 2) → ZMod 2 := h ∘ Φ_perm.toFun
  have hh₁ : IsQuadraticFn h₁ := isQuadraticFn_comp_affEquiv Φ_perm hh
  have hB₁_01 : altMatrix h₁ idx0 idx1 = 1 := by
    have hsingle : ∀ p : Fin (M + 2), Φ_perm.lin (Pi.single p 1) = Pi.single (σ p) 1 := by
      intro p
      funext q
      change (Pi.single p (1 : ZMod 2) : Fin (M + 2) → ZMod 2) (σ.symm q) =
        (Pi.single (σ p) (1 : ZMod 2) : Fin (M + 2) → ZMod 2) q
      by_cases hqp : q = σ p
      · subst hqp; simp
      · have hne : σ.symm q ≠ p := fun h => hqp ((σ.apply_symm_apply q).symm.trans (congrArg σ h))
        simp [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hqp]
    unfold altMatrix
    dsimp [h₁]
    rw [secondDiff_comp_affEquiv]
    have h0 : Φ_perm.toFun 0 = 0 := by simp [Φ_perm, AffEquiv.toFun, AffEquiv.ofIndexEquiv]
    rw [h0, hsingle idx0, hsingle idx1, hσ0, hσ1]
    exact hB₁₂
  let B₁ := altMatrix h₁
  let T_shear : (Fin (M + 2) → ZMod 2) →ₗ[ZMod 2] (Fin (M + 2) → ZMod 2) :=
    { toFun := fun z p =>
        if p = idx0 then
          z idx0 + ∑ k : Fin M, B₁ idx1 ⟨k.1 + 2, by omega⟩ * z ⟨k.1 + 2, by omega⟩
        else if p = idx1 then
          z idx1 + ∑ k : Fin M, B₁ idx0 ⟨k.1 + 2, by omega⟩ * z ⟨k.1 + 2, by omega⟩
        else z p
      map_add' := fun z₁ z₂ => by
        funext p
        by_cases hp0 : p = idx0
        · simp only [hp0, ↓reduceIte, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
        · by_cases hp1 : p = idx1
          · subst hp1
            simp only [hp0, ↓reduceIte, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
          · simp [hp0, hp1]
      map_smul' := fun c z => by
        funext p
        rcases zmod2_eq_zero_or_one c with rfl | rfl
        · by_cases hp0 : p = idx0
          · simp [hp0]
          · by_cases hp1 : p = idx1 <;> simp [hp0, hp1]
        · by_cases hp0 : p = idx0
          · simp [hp0]
          · by_cases hp1 : p = idx1 <;> simp [hp0, hp1] }
  have hT_invol : ∀ z, T_shear (T_shear z) = z := by
    intro z
    have hzk : ∀ k : Fin M, T_shear z ⟨k.1 + 2, by omega⟩ = z ⟨k.1 + 2, by omega⟩ := by
      intro k
      have hk0 : (⟨k.1 + 2, by omega⟩ : Fin (M + 2)) ≠ idx0 := fin_add_two_ne_idx0 M k
      have hk1 : (⟨k.1 + 2, by omega⟩ : Fin (M + 2)) ≠ idx1 := fin_add_two_ne_idx1 M k
      dsimp [T_shear]
      simp [hk0, hk1]
    funext p
    by_cases hp0 : p = idx0
    · subst hp0
      change T_shear z idx0 + ∑ k : Fin M, B₁ idx1 ⟨k.1 + 2, by omega⟩ *
        T_shear z ⟨k.1 + 2, by omega⟩ = z idx0
      simp_rw [hzk]
      dsimp [T_shear]
      simp [add_assoc, zmod2_add_self]
    · by_cases hp1 : p = idx1
      · subst hp1
        have h10 : idx1 ≠ idx0 := fin_idx1_ne_idx0 M
        have hstep : T_shear (T_shear z) idx1 = T_shear z idx1 +
            ∑ k : Fin M, B₁ idx0 ⟨k.1 + 2, by omega⟩ * T_shear z ⟨k.1 + 2, by omega⟩ := by
          dsimp [T_shear]
          simp [h10]
        rw [hstep]
        simp_rw [hzk]
        dsimp [T_shear]
        simp [h10, add_assoc, zmod2_add_self]
      · dsimp [T_shear]
        simp [hp0, hp1]
  let Φ_shear : AffEquiv (Fin (M + 2)) (Fin (M + 2)) := AffEquiv.ofLinearInvol T_shear hT_invol
  let h₂ : (Fin (M + 2) → ZMod 2) → ZMod 2 := h₁ ∘ Φ_shear.toFun
  have hh₂ : IsQuadraticFn h₂ := isQuadraticFn_comp_affEquiv Φ_shear hh₁
  have he0_shear : T_shear (Pi.single idx0 1) = Pi.single idx0 1 := by
    funext p
    dsimp [T_shear]
    have hs : ∀ r, (∑ t : Fin M, B₁ r ⟨t.1 + 2, by omega⟩ *
        (Pi.single idx0 (1 : ZMod 2) : Fin (M + 2) → ZMod 2) ⟨t.1 + 2, by omega⟩) = 0 := fun r =>
      Finset.sum_eq_zero fun t _ => by
        have hne : (⟨t.1 + 2, by omega⟩ : Fin (M + 2)) ≠ idx0 := fin_add_two_ne_idx0 M t
        rw [Pi.single_eq_of_ne hne, mul_zero]
    rw [hs, hs, add_zero, add_zero]
    split_ifs with hp0 hp1
    · subst hp0; rfl
    · subst hp1; rfl
    · rfl
  have he1_shear : T_shear (Pi.single idx1 1) = Pi.single idx1 1 := by
    funext p
    dsimp [T_shear]
    have hs : ∀ r, (∑ t : Fin M, B₁ r ⟨t.1 + 2, by omega⟩ *
        (Pi.single idx1 (1 : ZMod 2) : Fin (M + 2) → ZMod 2) ⟨t.1 + 2, by omega⟩) = 0 := fun r =>
      Finset.sum_eq_zero fun t _ => by
        have hne : (⟨t.1 + 2, by omega⟩ : Fin (M + 2)) ≠ idx1 := fin_add_two_ne_idx1 M t
        rw [Pi.single_eq_of_ne hne, mul_zero]
    rw [hs, hs, add_zero, add_zero]
    split_ifs with hp0 hp1
    · subst hp0; rfl
    · subst hp1; rfl
    · rfl
  have hB₂_01 : altMatrix h₂ idx0 idx1 = 1 := by
    unfold altMatrix
    dsimp [h₂, Φ_shear, AffEquiv.ofLinearInvol]
    rw [secondDiff_comp_affEquiv]
    have h0 : Φ_shear.toFun 0 = 0 := by simp [Φ_shear, AffEquiv.toFun, AffEquiv.ofLinearInvol]
    change secondDiff h₁ (Φ_shear.toFun 0) (T_shear (Pi.single idx0 1))
      (T_shear (Pi.single idx1 1)) = 1
    rw [h0, he0_shear, he1_shear]
    exact hB₁_01
  have hB₂_cross : ∀ k : Fin M,
      altMatrix h₂ idx0 ⟨k.1 + 2, by omega⟩ = 0 ∧
      altMatrix h₂ idx1 ⟨k.1 + 2, by omega⟩ = 0 := by
    intro k
    let ik : Fin (M + 2) := ⟨k.1 + 2, by omega⟩
    have hek : T_shear (Pi.single ik 1) =
        Pi.single ik 1 + B₁ idx1 ik • Pi.single idx0 1 + B₁ idx0 ik • Pi.single idx1 1 := by
      funext p
      dsimp [T_shear]
      have hsum_k : ∀ r : Fin (M + 2),
          (∑ t : Fin M, B₁ r ⟨t.1 + 2, by omega⟩ *
            (Pi.single ik (1 : ZMod 2) : Fin (M + 2) → ZMod 2) ⟨t.1 + 2, by omega⟩) = B₁ r ik := by
        intro r
        rw [Fintype.sum_eq_single k]
        · simp [ik]
        · intro t htk
          have hne : (⟨t.1 + 2, by omega⟩ : Fin (M + 2)) ≠ ik := by
            intro hEq; apply htk; ext; have hval : t.1 + 2 = k.1 + 2 := congrArg Fin.val hEq; omega
          rw [Pi.single_eq_of_ne hne, mul_zero]
      rw [hsum_k idx1, hsum_k idx0]
      have hik0 : ik ≠ idx0 := fin_add_two_ne_idx0 M k
      have hik1 : ik ≠ idx1 := fin_add_two_ne_idx1 M k
      have h01 : idx0 ≠ idx1 := fin_idx0_ne_idx1 M
      have h10 : idx1 ≠ idx0 := fin_idx1_ne_idx0 M
      change _ = (Pi.single ik (1 : ZMod 2) : Fin (M + 2) → ZMod 2) p +
        B₁ idx1 ik * (Pi.single idx0 (1 : ZMod 2) : Fin (M + 2) → ZMod 2) p +
        B₁ idx0 ik * (Pi.single idx1 (1 : ZMod 2) : Fin (M + 2) → ZMod 2) p
      by_cases hp0 : p = idx0
      · subst hp0
        simp only [↓reduceIte]
        rw [Pi.single_eq_of_ne hik0.symm, Pi.single_eq_same, Pi.single_eq_of_ne h01]
        ring
      · by_cases hp1 : p = idx1
        · subst hp1
          simp only [hp0, ↓reduceIte]
          rw [Pi.single_eq_of_ne hik1.symm, Pi.single_eq_of_ne h10, Pi.single_eq_same]
          ring
        · simp only [hp0, hp1, ↓reduceIte]
          rw [Pi.single_eq_of_ne hp0, Pi.single_eq_of_ne hp1]
          ring
    have h0 : Φ_shear.toFun 0 = 0 := by simp [Φ_shear, AffEquiv.toFun, AffEquiv.ofLinearInvol]
    have hB₁_01' : B₁ idx0 idx1 = 1 := hB₁_01
    have hB₁_10 : B₁ idx1 idx0 = 1 := by dsimp [B₁]; rw [altMatrix_symm]; exact hB₁_01
    have hB₁_00 : B₁ idx0 idx0 = 0 := altMatrix_diag_zero h₁ idx0
    have hB₁_11 : B₁ idx1 idx1 = 0 := altMatrix_diag_zero h₁ idx1
    constructor
    · unfold altMatrix; dsimp [h₂]; rw [secondDiff_comp_affEquiv, h0]
      change secondDiff h₁ 0 (T_shear (Pi.single idx0 1)) (T_shear (Pi.single ik 1)) = 0
      rw [he0_shear, hek, secondDiff_add_right hh₁, secondDiff_add_right hh₁,
        secondDiff_smul_right, secondDiff_smul_right]
      change B₁ idx0 ik + B₁ idx1 ik * B₁ idx0 idx0 + B₁ idx0 ik * B₁ idx0 idx1 = 0
      rw [hB₁_00, hB₁_01', mul_zero, add_zero, mul_one, zmod2_add_self]
    · unfold altMatrix; dsimp [h₂]; rw [secondDiff_comp_affEquiv, h0]
      change secondDiff h₁ 0 (T_shear (Pi.single idx1 1)) (T_shear (Pi.single ik 1)) = 0
      rw [he1_shear, hek, secondDiff_add_right hh₁, secondDiff_add_right hh₁,
        secondDiff_smul_right, secondDiff_smul_right]
      change B₁ idx1 ik + B₁ idx1 ik * B₁ idx1 idx0 + B₁ idx0 ik * B₁ idx1 idx1 = 0
      rw [hB₁_10, hB₁_11, mul_one, mul_zero, add_zero, zmod2_add_self]
  rcases eq_affine_add_upperQuad hh₂ with ⟨ℓ₂, hℓ₂_eq⟩
  let s_shift : Fin (M + 2) → ZMod 2 :=
    ℓ₂.lin idx1 • Pi.single idx0 1 + ℓ₂.lin idx0 • Pi.single idx1 1
  let Φ_shift : AffEquiv (Fin (M + 2)) (Fin (M + 2)) := AffEquiv.ofShift s_shift
  let Φ_all : AffEquiv (Fin (M + 2)) (Fin (M + 2)) :=
    (Φ_shift.trans Φ_shear).trans Φ_perm
  let h₃ : (Fin (M + 2) → ZMod 2) → ZMod 2 := h ∘ Φ_all.toFun
  have hh₃_eq_shift : ∀ z, h₃ z = h₂ (z + s_shift) := by
    intro z
    change h (Φ_all.toFun z) = h₁ (Φ_shear.toFun (z + s_shift))
    dsimp only [Φ_all, h₁, Function.comp_apply]
    rw [AffEquiv.trans_toFun, AffEquiv.trans_toFun]
    rfl
  let h' : (Fin M → ZMod 2) → ZMod 2 := fun y =>
    (ℓ₂.const + ℓ₂.lin idx0 * ℓ₂.lin idx1) +
      (∑ k : Fin M, ℓ₂.lin ⟨k.1 + 2, by omega⟩ * y k) +
      upperQuad (fun a b : Fin M => altMatrix h₂ ⟨a.1 + 2, by omega⟩ ⟨b.1 + 2, by omega⟩) y
  have hh'_quad : IsQuadraticFn h' := by
    let ℓ' : AffineForm (Fin M) :=
      { const := ℓ₂.const + ℓ₂.lin idx0 * ℓ₂.lin idx1
        lin := fun k => ℓ₂.lin ⟨k.1 + 2, by omega⟩ }
    have hEq' : h' = ℓ'.eval +
        upperQuad (fun a b : Fin M => altMatrix h₂ ⟨a.1 + 2, by omega⟩ ⟨b.1 + 2, by omega⟩) := by
      funext y; rfl
    rw [hEq']
    exact isQuadraticFn_add ℓ'.isQuadraticFn (isQuadraticFn_upperQuad _)
  have hh'_alt : altMatrix h' =
      fun a b : Fin M => altMatrix h₂ ⟨a.1 + 2, by omega⟩ ⟨b.1 + 2, by omega⟩ := by
    let ℓ' : AffineForm (Fin M) :=
      { const := ℓ₂.const + ℓ₂.lin idx0 * ℓ₂.lin idx1
        lin := fun k => ℓ₂.lin ⟨k.1 + 2, by omega⟩ }
    let B' : Matrix (Fin M) (Fin M) (ZMod 2) :=
      fun a b => altMatrix h₂ ⟨a.1 + 2, by omega⟩ ⟨b.1 + 2, by omega⟩
    have hEq' : h' = ℓ'.eval + upperQuad B' := by funext y; rfl
    rw [hEq', altMatrix_add, ℓ'.altMatrix_eq_zero, zero_add]
    exact altMatrix_upperQuad B'
      (fun a => altMatrix_diag_zero h₂ _)
      (fun a b => altMatrix_symm h₂ _ _)
  have hdecouple : ∀ z : Fin (M + 2) → ZMod 2,
      h₃ z = z idx0 * z idx1 + h' (fun k : Fin M => z ⟨k.1 + 2, by omega⟩) := by
    intro z
    rw [hh₃_eq_shift z, hℓ₂_eq (z + s_shift)]
    let e2 := finTwoAddEquiv M
    have h01 : idx0 ≠ idx1 := fin_idx0_ne_idx1 M
    have h10 : idx1 ≠ idx0 := fin_idx1_ne_idx0 M
    have hs0 : s_shift ⟨0, by omega⟩ = ℓ₂.lin idx1 := by
      change ℓ₂.lin idx1 * (Pi.single idx0 (1 : ZMod 2) : Fin (M + 2) → ZMod 2) idx0 +
        ℓ₂.lin idx0 * (Pi.single idx1 (1 : ZMod 2) : Fin (M + 2) → ZMod 2) idx0 = ℓ₂.lin idx1
      rw [Pi.single_eq_same, Pi.single_eq_of_ne h01]
      ring
    have hs1 : s_shift ⟨1, by omega⟩ = ℓ₂.lin idx0 := by
      change ℓ₂.lin idx1 * (Pi.single idx0 (1 : ZMod 2) : Fin (M + 2) → ZMod 2) idx1 +
        ℓ₂.lin idx0 * (Pi.single idx1 (1 : ZMod 2) : Fin (M + 2) → ZMod 2) idx1 = ℓ₂.lin idx0
      rw [Pi.single_eq_of_ne h10, Pi.single_eq_same]
      ring
    have hsk : ∀ k : Fin M, s_shift ⟨k.1 + 2, by omega⟩ = 0 := by
      intro k
      have hk0 : (⟨k.1 + 2, by omega⟩ : Fin (M + 2)) ≠ idx0 := fin_add_two_ne_idx0 M k
      have hk1 : (⟨k.1 + 2, by omega⟩ : Fin (M + 2)) ≠ idx1 := fin_add_two_ne_idx1 M k
      simp only [s_shift, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Pi.single_eq_of_ne hk0, Pi.single_eq_of_ne hk1]
      ring
    have hlin_part :
        ℓ₂.eval (z + s_shift) =
          ℓ₂.const + ℓ₂.lin idx0 * (z idx0 + ℓ₂.lin idx1) +
            ℓ₂.lin idx1 * (z idx1 + ℓ₂.lin idx0) +
            ∑ k : Fin M, ℓ₂.lin ⟨k.1 + 2, by omega⟩ * z ⟨k.1 + 2, by omega⟩ := by
      unfold AffineForm.eval
      rw [← Equiv.sum_comp e2 (fun i => ℓ₂.lin i * (z + s_shift) i)]
      simp only [e2, Fintype.sum_sum_type, Fin.sum_univ_two, finTwoAddEquiv_inl_zero,
        finTwoAddEquiv_inl_one, finTwoAddEquiv_inr, Pi.add_apply, hsk, add_zero]
      dsimp only [idx0, idx1] at hs0 hs1 ⊢
      rw [hs0, hs1]
      ring
    have hquad_part :
        upperQuad (altMatrix h₂) (z + s_shift) =
          (z idx0 + ℓ₂.lin idx1) * (z idx1 + ℓ₂.lin idx0) +
            upperQuad (fun a b : Fin M => altMatrix h₂ ⟨a.1 + 2, by omega⟩ ⟨b.1 + 2, by omega⟩)
              (fun k : Fin M => z ⟨k.1 + 2, by omega⟩) := by
      unfold upperQuad
      rw [← Equiv.sum_comp e2]
      simp only [Fintype.sum_sum_type, Fin.sum_univ_two]
      have hrow0 :
          (∑ j : Fin (M + 2),
            if e2 (Sum.inl 0) < j then
              altMatrix h₂ (e2 (Sum.inl 0)) j *
                ((z + s_shift) (e2 (Sum.inl 0)) * (z + s_shift) j) else 0) =
          (z idx0 + ℓ₂.lin idx1) * (z idx1 + ℓ₂.lin idx0) := by
        rw [← Equiv.sum_comp e2]
        simp only [e2, Fintype.sum_sum_type, Fin.sum_univ_two, finTwoAddEquiv_inl_zero,
          finTwoAddEquiv_inl_one, finTwoAddEquiv_inr]
        have hlt00 : ¬ ((⟨0, by omega⟩ : Fin (M + 2)) < ⟨0, by omega⟩) := Nat.lt_irrefl _
        have hlt01 : (⟨0, by omega⟩ : Fin (M + 2)) < ⟨1, by omega⟩ := fin_idx0_lt_idx1 M
        have hsum_k0 :
            (∑ k : Fin M,
              if (⟨0, by omega⟩ : Fin (M + 2)) < ⟨k.1 + 2, by omega⟩ then
                altMatrix h₂ ⟨0, by omega⟩ ⟨k.1 + 2, by omega⟩ *
                  ((z + s_shift) ⟨0, by omega⟩ * (z + s_shift) ⟨k.1 + 2, by omega⟩)
              else 0) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          have hc0 := (hB₂_cross k).1
          dsimp only [idx0] at hc0
          rw [hc0]; simp
        simp only [hlt00, hlt01, ↓reduceIte, hsum_k0, add_zero, zero_add]
        simp only [Pi.add_apply]
        dsimp only [idx0, idx1] at hB₂_01 hs0 hs1 ⊢
        rw [hB₂_01, one_mul, hs0, hs1]
      have hrow1 :
          (∑ j : Fin (M + 2),
            if e2 (Sum.inl 1) < j then
              altMatrix h₂ (e2 (Sum.inl 1)) j *
                ((z + s_shift) (e2 (Sum.inl 1)) * (z + s_shift) j) else 0) = 0 := by
        rw [← Equiv.sum_comp e2]
        simp only [e2, Fintype.sum_sum_type, Fin.sum_univ_two, finTwoAddEquiv_inl_zero,
          finTwoAddEquiv_inl_one, finTwoAddEquiv_inr]
        have hlt10 : ¬ ((⟨1, by omega⟩ : Fin (M + 2)) < ⟨0, by omega⟩) := fin_not_idx1_lt_idx0 M
        have hlt11 : ¬ ((⟨1, by omega⟩ : Fin (M + 2)) < ⟨1, by omega⟩) := Nat.lt_irrefl _
        have hsum_k1 :
            (∑ k : Fin M,
              if (⟨1, by omega⟩ : Fin (M + 2)) < ⟨k.1 + 2, by omega⟩ then
                altMatrix h₂ ⟨1, by omega⟩ ⟨k.1 + 2, by omega⟩ *
                  ((z + s_shift) ⟨1, by omega⟩ * (z + s_shift) ⟨k.1 + 2, by omega⟩)
              else 0) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          have hc1 := (hB₂_cross k).2
          dsimp only [idx1] at hc1
          rw [hc1]; simp
        simp only [hlt10, hlt11, ↓reduceIte, add_zero, hsum_k1]
      have hrows_k :
          (∑ a : Fin M, ∑ j : Fin (M + 2),
            if e2 (Sum.inr a) < j then
              altMatrix h₂ (e2 (Sum.inr a)) j *
                ((z + s_shift) (e2 (Sum.inr a)) * (z + s_shift) j) else 0) =
          ∑ a : Fin M, ∑ b : Fin M,
            if a < b then
              altMatrix h₂ ⟨a.1 + 2, by omega⟩ ⟨b.1 + 2, by omega⟩ *
                (z ⟨a.1 + 2, by omega⟩ * z ⟨b.1 + 2, by omega⟩)
            else 0 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Equiv.sum_comp e2]
        simp only [e2, Fintype.sum_sum_type, Fin.sum_univ_two, finTwoAddEquiv_inl_zero,
          finTwoAddEquiv_inl_one, finTwoAddEquiv_inr]
        have hnot0 : ¬ ((⟨a.1 + 2, by omega⟩ : Fin (M + 2)) < ⟨0, by omega⟩) := by
          change ¬ (a.1 + 2 < 0); omega
        have hnot1 : ¬ ((⟨a.1 + 2, by omega⟩ : Fin (M + 2)) < ⟨1, by omega⟩) := by
          change ¬ (a.1 + 2 < 1); omega
        simp only [hnot0, hnot1, ↓reduceIte, add_zero, zero_add]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hlt_iff : ((⟨a.1 + 2, by omega⟩ : Fin (M + 2)) < ⟨b.1 + 2, by omega⟩) ↔ a < b := by
          change a.1 + 2 < b.1 + 2 ↔ a.1 < b.1; omega
        simp [hlt_iff, Pi.add_apply, hsk]
      rw [hrow0, hrow1, hrows_k, add_zero]
    rw [hlin_part, hquad_part]
    dsimp [h']
    set c0 := ℓ₂.lin idx0
    set c1 := ℓ₂.lin idx1
    have ha : c0 * z idx0 + c0 * z idx0 = 0 := zmod2_add_self _
    have hb : c1 * z idx1 + c1 * z idx1 = 0 := zmod2_add_self _
    have hc : c0 * c1 + c0 * c1 = 0 := zmod2_add_self _
    calc
      (ℓ₂.const + c0 * (z idx0 + c1) + c1 * (z idx1 + c0) +
          ∑ k : Fin M, ℓ₂.lin ⟨k.1 + 2, by omega⟩ * z ⟨k.1 + 2, by omega⟩) +
        ((z idx0 + c1) * (z idx1 + c0) +
          upperQuad (fun a b : Fin M => altMatrix h₂ ⟨a.1 + 2, by omega⟩ ⟨b.1 + 2, by omega⟩)
            (fun k => z ⟨k.1 + 2, by omega⟩))
        = z idx0 * z idx1 +
            ((ℓ₂.const + c0 * c1) +
              (∑ k : Fin M, ℓ₂.lin ⟨k.1 + 2, by omega⟩ * z ⟨k.1 + 2, by omega⟩) +
              upperQuad (fun a b : Fin M => altMatrix h₂ ⟨a.1 + 2, by omega⟩ ⟨b.1 + 2, by omega⟩)
                (fun k => z ⟨k.1 + 2, by omega⟩)) +
            ((c0 * z idx0 + c0 * z idx0) + (c1 * z idx1 + c1 * z idx1) +
              (c0 * c1 + c0 * c1)) := by ring
      _ = _ := by rw [ha, hb, hc]; ring
  have hrank : (altMatrix h).rank = 2 + (altMatrix h').rank := by
    rw [← rank_altMatrix_comp_affEquiv Φ_all hh]
    change (altMatrix h₃).rank = 2 + (altMatrix h').rank
    let e2 := finTwoAddEquiv M
    let J₂ : Matrix (Fin 2) (Fin 2) (ZMod 2) := ![![0, 1], ![1, 0]]
    have hsub : (altMatrix h₃).submatrix e2 e2 = Matrix.fromBlocks J₂ 0 0 (altMatrix h') := by
      have h₃_eq_h₂ : altMatrix h₃ = altMatrix h₂ := by
        ext p q
        unfold altMatrix secondDiff
        simp only [hh₃_eq_shift, zero_add]
        have hperm : ∀ u v : Fin (M + 2) → ZMod 2,
            h₂ (u + v + s_shift) + h₂ (u + s_shift) + h₂ (v + s_shift) + h₂ s_shift =
            secondDiff h₂ s_shift u v := by
          intro u v
          unfold secondDiff
          have h1 : u + v + s_shift = s_shift + u + v := by abel
          have h2 : u + s_shift = s_shift + u := by abel
          have h3 : v + s_shift = s_shift + v := by abel
          rw [h1, h2, h3]
        rw [hperm, hh₂ s_shift (Pi.single p 1) (Pi.single q 1)]
        unfold secondDiff
        simp only [zero_add]
      rw [h₃_eq_h₂, hh'_alt]
      ext u v
      rcases u with i | a <;> rcases v with j | b
      · fin_cases i <;> fin_cases j
        · simp [Matrix.fromBlocks, e2, finTwoAddEquiv_inl_zero, altMatrix_diag_zero, J₂]
        · dsimp [Matrix.submatrix_apply, Matrix.fromBlocks, e2, J₂]
          rw [finTwoAddEquiv_inl_zero, finTwoAddEquiv_inl_one]
          exact hB₂_01
        · dsimp [Matrix.submatrix_apply, Matrix.fromBlocks, e2, J₂]
          rw [finTwoAddEquiv_inl_one, finTwoAddEquiv_inl_zero, altMatrix_symm]
          exact hB₂_01
        · simp [Matrix.fromBlocks, e2, finTwoAddEquiv_inl_one, altMatrix_diag_zero, J₂]
      · fin_cases i
        · dsimp [Matrix.submatrix_apply, Matrix.fromBlocks, e2]
          rw [finTwoAddEquiv_inl_zero, finTwoAddEquiv_inr]
          exact (hB₂_cross b).1
        · dsimp [Matrix.submatrix_apply, Matrix.fromBlocks, e2]
          rw [finTwoAddEquiv_inl_one, finTwoAddEquiv_inr]
          exact (hB₂_cross b).2
      · fin_cases j
        · dsimp [Matrix.submatrix_apply, Matrix.fromBlocks, e2]
          rw [finTwoAddEquiv_inr, finTwoAddEquiv_inl_zero, altMatrix_symm]
          exact (hB₂_cross a).1
        · dsimp [Matrix.submatrix_apply, Matrix.fromBlocks, e2]
          rw [finTwoAddEquiv_inr, finTwoAddEquiv_inl_one, altMatrix_symm]
          exact (hB₂_cross a).2
      · simp [Matrix.fromBlocks, e2, finTwoAddEquiv_inr]
    rw [← Matrix.rank_submatrix (altMatrix h₃) e2 e2, hsub]
    exact rank_symplectic_block (altMatrix h')
  have hwt : hammingWt h = 2 ^ M + 2 * hammingWt h' := by
    rw [← hammingWt_comp_affEquiv Φ_all h]
    change hammingWt h₃ = 2 ^ M + 2 * hammingWt h'
    let eDom : ((Fin 2 → ZMod 2) × (Fin M → ZMod 2)) ≃ (Fin (M + 2) → ZMod 2) :=
      (Equiv.sumArrowEquivProdArrow (Fin 2) (Fin M) (ZMod 2)).symm.trans
        (Equiv.arrowCongr (finTwoAddEquiv M) (Equiv.refl (ZMod 2)))
    rw [hammingWt_eq_card h₃, hammingWt_eq_card h',
      ← card_filter_comp_equiv eDom (fun z => h₃ z = 1)]
    have hcomp_eval : ∀ p : (Fin 2 → ZMod 2) × (Fin M → ZMod 2),
        (h₃ ∘ eDom) p = p.1 0 * p.1 1 + h' p.2 := by
      intro p
      dsimp only [Function.comp_apply]
      rw [hdecouple (eDom p)]
      have he0 : eDom p idx0 = p.1 0 := by
        dsimp [eDom, idx0]
        change Sum.elim p.1 p.2 ((finTwoAddEquiv M).symm ⟨0, by omega⟩) = p.1 0
        have : (finTwoAddEquiv M).symm ⟨0, by omega⟩ = Sum.inl 0 :=
          (finTwoAddEquiv M).symm_apply_eq.mpr (finTwoAddEquiv_inl_zero M).symm
        rw [this]; rfl
      have he1 : eDom p idx1 = p.1 1 := by
        dsimp [eDom, idx1]
        change Sum.elim p.1 p.2 ((finTwoAddEquiv M).symm ⟨1, by omega⟩) = p.1 1
        have : (finTwoAddEquiv M).symm ⟨1, by omega⟩ = Sum.inl 1 :=
          (finTwoAddEquiv M).symm_apply_eq.mpr (finTwoAddEquiv_inl_one M).symm
        rw [this]; rfl
      have hek : (fun k : Fin M => eDom p ⟨k.1 + 2, by omega⟩) = p.2 := by
        funext k
        dsimp [eDom]
        change Sum.elim p.1 p.2 ((finTwoAddEquiv M).symm ⟨k.1 + 2, by omega⟩) = p.2 k
        have : (finTwoAddEquiv M).symm ⟨k.1 + 2, by omega⟩ = Sum.inr k :=
          (finTwoAddEquiv M).symm_apply_eq.mpr (finTwoAddEquiv_inr M k).symm
        rw [this]; rfl
      rw [he0, he1, hek]
    have hcard_split :
        (Finset.univ.filter fun p : (Fin 2 → ZMod 2) × (Fin M → ZMod 2) => (h₃ ∘ eDom) p = 1).card =
        ∑ u : Fin 2 → ZMod 2,
          (Finset.univ.filter fun y : Fin M → ZMod 2 => u 0 * u 1 + h' y = 1).card := by
      have hprod_univ : (Finset.univ : Finset ((Fin 2 → ZMod 2) × (Fin M → ZMod 2))) =
          Finset.univ ×ˢ Finset.univ := rfl
      rw [hprod_univ, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hcomp_eval (u, y)]
    dsimp only [Function.comp_apply] at hcard_split
    rw [hcard_split]
    let S1 := Finset.univ.filter fun y : Fin M → ZMod 2 => h' y = 1
    let S0 := Finset.univ.filter fun y : Fin M → ZMod 2 => h' y = 0
    have hS01 : S1.card + S0.card = 2 ^ M := by
      have hdisj : Disjoint S1 S0 := by
        rw [Finset.disjoint_left]
        intro y hy1 hy0
        exact one_ne_zero (((Finset.mem_filter.mp hy1).2).symm.trans (Finset.mem_filter.mp hy0).2)
      have hunion : S1 ∪ S0 = Finset.univ := by
        ext y
        simp only [S1, S0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact (zmod2_eq_zero_or_one (h' y)).symm
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ,
        Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have hval_u : ∀ u : Fin 2 → ZMod 2,
        (Finset.univ.filter fun y : Fin M → ZMod 2 => u 0 * u 1 + h' y = 1).card =
          if u 0 * u 1 = 0 then S1.card else S0.card := by
      intro u
      rcases zmod2_eq_zero_or_one (u 0 * u 1) with hu0 | hu1
      · simp only [hu0, ↓reduceIte, zero_add]; rfl
      · simp only [hu1, one_ne_zero, ↓reduceIte]
        congr 1
        ext y
        simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases zmod2_eq_zero_or_one (h' y) with hy0 | hy1
        · rw [hy0]; decide
        · rw [hy1]; decide
    simp_rw [hval_u]
    let eFin2 : ZMod 2 × ZMod 2 ≃ (Fin 2 → ZMod 2) :=
      { toFun := fun ab i => if i = 0 then ab.1 else ab.2
        invFun := fun u => (u 0, u 1)
        left_inv := fun ⟨a, b⟩ => by simp
        right_inv := fun u => by funext i; fin_cases i <;> rfl }
    let f2 (u : Fin 2 → ZMod 2) : ℕ := if u 0 * u 1 = 0 then S1.card else S0.card
    change (∑ u : Fin 2 → ZMod 2, f2 u) = 2 ^ M + 2 * S1.card
    rw [← Equiv.sum_comp eFin2 f2]
    simp only [Fintype.sum_prod_type]
    have hsumZ2 : ∀ g : ZMod 2 → ℕ, (∑ a : ZMod 2, g a) = g 0 + g 1 := by
      intro g
      have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
      rw [huniv, Finset.sum_pair zero_ne_one]
    rw [hsumZ2, hsumZ2, hsumZ2]
    have h00 : f2 (eFin2 (0, 0)) = S1.card := rfl
    have h01 : f2 (eFin2 (0, 1)) = S1.card := rfl
    have h10 : f2 (eFin2 (1, 0)) = S1.card := rfl
    have h11 : f2 (eFin2 (1, 1)) = S0.card := rfl
    rw [h00, h01, h10, h11]
    omega
  exact ⟨Φ_all, h', hh'_quad, hdecouple, hrank, hwt⟩

/-- Non-constant affine Boolean function on `Fin N → ZMod 2` is balanced (`2 * wt = 2^N`). -/
lemma two_mul_hammingWt_affine_nonconst {N : ℕ} (ℓ : AffineForm (Fin N))
    (hlin : ℓ.lin ≠ 0) :
    2 * hammingWt ℓ.eval = 2 ^ N := by
  classical
  have hex : ∃ i₀ : Fin N, ℓ.lin i₀ = 1 := by
    by_contra hall
    apply hlin
    funext i
    by_contra hi
    exact hall ⟨i, (zmod2_ne_zero_iff _).mp hi⟩
  rcases hex with ⟨i₀, hi₀⟩
  let eFlip : (Fin N → ZMod 2) ≃ (Fin N → ZMod 2) :=
    { toFun := fun x => x + Pi.single i₀ 1
      invFun := fun x => x + Pi.single i₀ 1
      left_inv := fun x => by
        funext i
        dsimp only [Pi.add_apply]
        rw [add_assoc, zmod2_add_self, add_zero]
      right_inv := fun x => by
        funext i
        dsimp only [Pi.add_apply]
        rw [add_assoc, zmod2_add_self, add_zero] }
  have hflip_eval : ∀ x, ℓ.eval (eFlip x) = ℓ.eval x + 1 := by
    intro x
    unfold AffineForm.eval
    change ℓ.const + (∑ i : Fin N, ℓ.lin i * (x i + (Pi.single i₀ (1 : ZMod 2) : Fin N → ZMod 2) i)) =
      (ℓ.const + ∑ i : Fin N, ℓ.lin i * x i) + 1
    simp only [mul_add, Finset.sum_add_distrib]
    have hsingle : (∑ i : Fin N, ℓ.lin i * (Pi.single i₀ (1 : ZMod 2) : Fin N → ZMod 2) i) = 1 := by
      rw [Fintype.sum_eq_single i₀]
      · simp [hi₀]
      · intro i hne; simp [hne]
    rw [hsingle, add_assoc]
  let S1 := Finset.univ.filter fun x : Fin N → ZMod 2 => ℓ.eval x = 1
  let S0 := Finset.univ.filter fun x : Fin N → ZMod 2 => ℓ.eval x = 0
  have hbij : S1.card = S0.card := by
    refine Finset.card_bij (fun x _ => eFlip x) ?_ ?_ ?_
    · intro x hx
      have hx1 : ℓ.eval x = 1 := (Finset.mem_filter.mp hx).2
      simp [S0, hflip_eval, hx1, zmod2_add_self]
    · intro x₁ _ x₂ _ hEq; exact eFlip.injective hEq
    · intro y hy
      have hy0 : ℓ.eval y = 0 := (Finset.mem_filter.mp hy).2
      refine ⟨eFlip y, ?_, eFlip.apply_symm_apply y⟩
      simp [S1, hflip_eval, hy0]
  have hsum : S1.card + S0.card = 2 ^ N := by
    have hdisj : Disjoint S1 S0 := by
      rw [Finset.disjoint_left]
      intro x hx1 hx0
      exact one_ne_zero (((Finset.mem_filter.mp hx1).2).symm.trans (Finset.mem_filter.mp hx0).2)
    have hunion : S1 ∪ S0 = Finset.univ := by
      ext x
      simp only [S1, S0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact (zmod2_eq_zero_or_one (ℓ.eval x)).symm
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ,
      Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [hammingWt_eq_card]
  change 2 * S1.card = 2 ^ N
  omega

/-- Dickson's rank and Hamming-weight spectrum (`Proposition 3AR.0a`) on `Fin N → ZMod 2`. -/
theorem dickson_weight_spectrum :
    ∀ (N : ℕ) (h : (Fin N → ZMod 2) → ZMod 2),
      IsQuadraticFn h → h ≠ 0 →
      ∃ (r : ℕ) (σ : ℤ),
        2 * r ≤ N ∧
        (altMatrix h).rank = 2 * r ∧
        (σ = -1 ∨ σ = 0 ∨ σ = 1) ∧
        (r = 0 → σ ≠ -1) ∧
        2 * (hammingWt h : ℤ) = (2 : ℤ) ^ N + σ * (2 : ℤ) ^ (N - r) ∧
        (r = 1 ∧ σ = -1 →
          ∃ ℓ₁ ℓ₂ : AffineForm (Fin N),
            ℓ₁.lin ≠ 0 ∧ ℓ₂.lin ≠ 0 ∧ ℓ₁.lin ≠ ℓ₂.lin ∧
            ∀ x : Fin N → ZMod 2, h x = ℓ₁.eval x * ℓ₂.eval x) := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro h hh hne
    by_cases hM0 : altMatrix h = 0
    · let ℓ : AffineForm (Fin N) :=
        { const := h 0, lin := fun i => h (Pi.single i 1) + h 0 }
      have hh_eq : h = ℓ.eval := funext (eq_affineForm_of_altMatrix_eq_zero hh hM0)
      by_cases hlin : ℓ.lin = 0
      · have hc1 : ℓ.const = 1 := by
          rcases zmod2_eq_zero_or_one ℓ.const with hc0 | hc1
          · exfalso; apply hne; funext x; rw [hh_eq]; simp [AffineForm.eval, hc0, hlin]
          · exact hc1
        have hwt : hammingWt h = 2 ^ N := by
          rw [hammingWt_eq_card]
          have hall : (Finset.univ.filter fun x : Fin N → ZMod 2 => h x = 1) = Finset.univ := by
            ext x; simp [hh_eq, AffineForm.eval, hc1, hlin]
          rw [hall, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
        refine ⟨0, 1, Nat.zero_le N, ?_, Or.inr (Or.inr rfl), by decide, ?_, ?_⟩
        · rw [hM0, Matrix.rank_zero]
        · rw [hwt, Nat.sub_zero]; push_cast; ring
        · rintro ⟨hr1, _⟩; omega
      · have hwt : 2 * hammingWt h = 2 ^ N := by
          rw [hh_eq]; exact two_mul_hammingWt_affine_nonconst ℓ hlin
        refine ⟨0, 0, Nat.zero_le N, ?_, Or.inr (Or.inl rfl), by decide, ?_, ?_⟩
        · rw [hM0, Matrix.rank_zero]
        · have hwtZ : 2 * (hammingWt h : ℤ) = (2 : ℤ) ^ N := by exact_mod_cast hwt
          rw [hwtZ]; ring
        · rintro ⟨hr1, _⟩; omega
    · have hN2 : 2 ≤ N := by
        by_contra hlt2
        apply hM0
        ext i j
        have hi := i.2; have hj := j.2
        have hEq : i = j := by ext; omega
        subst hEq; exact altMatrix_diag_zero h i
      obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
      rcases dickson_step_decouple hh hM0 with ⟨Φ, h', hh', hdec, hrank, hwt⟩
      by_cases hh'0 : h' = 0
      · have hwt' : hammingWt h' = 0 := by subst hh'0; rw [hammingWt_eq_card]; simp
        have hrank' : (altMatrix h').rank = 0 := by
          subst hh'0; rw [altMatrix_zero, Matrix.rank_zero]
        refine ⟨1, -1, by omega, by omega, Or.inl rfl, by omega, ?_, ?_⟩
        · rw [hwt, hwt', mul_zero, add_zero]
          have hexp : M + 2 - 1 = M + 1 := by omega
          rw [hexp]; push_cast; ring
        · intro _
          let z0_form : AffineForm (Fin (M + 2)) :=
            { const := 0, lin := Pi.single ⟨0, by omega⟩ 1 }
          let z1_form : AffineForm (Fin (M + 2)) :=
            { const := 0, lin := Pi.single ⟨1, by omega⟩ 1 }
          rcases z0_form.comp_affEquiv Φ.symm with ⟨ℓ₁, hℓ₁⟩
          rcases z1_form.comp_affEquiv Φ.symm with ⟨ℓ₂, hℓ₂⟩
          have hprod : ∀ x : Fin (M + 2) → ZMod 2, h x = ℓ₁.eval x * ℓ₂.eval x := by
            intro x
            rw [hℓ₁ x, hℓ₂ x]
            have h1 : z0_form.eval (Φ.symm.toFun x) = Φ.symm.toFun x ⟨0, by omega⟩ := by
              simp [z0_form, AffineForm.eval, Pi.single_apply]
            have h2 : z1_form.eval (Φ.symm.toFun x) = Φ.symm.toFun x ⟨1, by omega⟩ := by
              simp [z1_form, AffineForm.eval, Pi.single_apply]
            rw [h1, h2]
            have hd := hdec (Φ.symm.toFun x)
            rw [Φ.symm_toFun, hh'0] at hd
            simpa using hd
          have hw_eq : altMatrix h = wedgeForm ℓ₁.lin ℓ₂.lin := by
            have hfn : h = fun x => ℓ₁.eval x * ℓ₂.eval x := funext hprod
            rw [hfn, altMatrix_mul_affine]
          have hlin1 : ℓ₁.lin ≠ 0 := by
            intro h0; apply hM0; rw [hw_eq, h0]; ext i j; simp [wedgeForm]
          have hlin2 : ℓ₂.lin ≠ 0 := by
            intro h0; apply hM0; rw [hw_eq, h0]; ext i j; simp [wedgeForm]
          have hlin12 : ℓ₁.lin ≠ ℓ₂.lin := by
            intro hEq; apply hM0; rw [hw_eq, hEq]; ext i j
            simp [wedgeForm, zmod2_add_self]
          exact ⟨ℓ₁, ℓ₂, hlin1, hlin2, hlin12, hprod⟩
      · rcases ih M (by omega) h' hh' hh'0 with
          ⟨r', σ', hr'M, hrank', hσ'_set, hr'0_no_neg, hwt', _⟩
        refine ⟨r' + 1, σ', by omega, by omega, hσ'_set, by omega, ?_, ?_⟩
        · have hwtZ : 2 * (hammingWt h : ℤ) = 2 * (2 ^ M + 2 * (hammingWt h' : ℤ)) := by
            exact_mod_cast congrArg (2 * ·) hwt
          have hexp : M + 2 - (r' + 1) = (M - r') + 1 := by omega
          rw [hwtZ, hexp]
          calc
            2 * ((2 : ℤ) ^ M + 2 * (hammingWt h' : ℤ))
              = 2 * (2 : ℤ) ^ M + 2 * (2 * (hammingWt h' : ℤ)) := by ring
            _ = 2 * (2 : ℤ) ^ M + 2 * ((2 : ℤ) ^ M + σ' * (2 : ℤ) ^ (M - r')) := by rw [hwt']
            _ = (2 : ℤ) ^ (M + 2) + σ' * (2 : ℤ) ^ ((M - r') + 1) := by
              rw [pow_succ, pow_succ, pow_succ]; ring
        · rintro ⟨hr1, hσ_neg⟩
          have hr'0 : r' = 0 := by omega
          exact absurd hσ_neg (hr'0_no_neg hr'0)

/-- Any quadratic function `f` with `(altMatrix f).rank ≤ 2` has `altMatrix f = wedgeForm a b`
for some `a, b : I → ZMod 2`. -/
lemma exists_wedgeForm_of_rank_le_two {I : Type} [Fintype I] [DecidableEq I]
    {f : (I → ZMod 2) → ZMod 2} (hf : IsQuadraticFn f) (hrk : (altMatrix f).rank ≤ 2) :
    ∃ a b : I → ZMod 2, altMatrix f = wedgeForm a b := by
  classical
  by_cases hM0 : altMatrix f = 0
  · refine ⟨0, 0, ?_⟩
    rw [hM0]; ext i j; simp [wedgeForm]
  · let N := Fintype.card I
    let eI : Fin N ≃ I := (Fintype.equivFin I).symm
    let ΦI : AffEquiv (Fin N) I := AffEquiv.ofIndexEquiv eI
    let fN : (Fin N → ZMod 2) → ZMod 2 := f ∘ ΦI.toFun
    have hfN : IsQuadraticFn fN := isQuadraticFn_comp_affEquiv ΦI hf
    have hMN_ne : altMatrix fN ≠ 0 := by
      intro h0; apply hM0
      have hrestore : fN ∘ ΦI.symm.toFun = f := by funext x; simp [fN]
      rw [← hrestore, altMatrix_comp_affEquiv ΦI.symm hfN, h0]; simp
    have hN2 : 2 ≤ N := by
      by_contra hlt2; apply hMN_ne; ext i j
      have hi := i.2; have hj := j.2
      have hEq : i = j := by ext; omega
      subst hEq; exact altMatrix_diag_zero fN i
    let M := N - 2
    have hNM : M + 2 = N := by omega
    let ΦF : AffEquiv (Fin (M + 2)) I := (AffEquiv.ofIndexEquiv (finCongr hNM)).trans ΦI
    let g : (Fin (M + 2) → ZMod 2) → ZMod 2 := f ∘ ΦF.toFun
    have hg : IsQuadraticFn g := isQuadraticFn_comp_affEquiv ΦF hf
    have hrk_g : (altMatrix g).rank ≤ 2 := by
      rw [rank_altMatrix_comp_affEquiv ΦF hf]; exact hrk
    have hMg_ne : altMatrix g ≠ 0 := by
      intro h0; apply hM0
      have hrestore : g ∘ ΦF.symm.toFun = f := by funext x; simp [g]
      rw [← hrestore, altMatrix_comp_affEquiv ΦF.symm hg, h0]; simp
    rcases dickson_step_decouple hg hMg_ne with ⟨Ψ, h', hh', hdec, hrank_g, _⟩
    have hrk_h' : (altMatrix h').rank = 0 := by omega
    have hB'0 : altMatrix h' = 0 := by
      rw [Matrix.rank] at hrk_h'
      have hbot : LinearMap.range (altMatrix h').mulVecLin = ⊥ :=
        Submodule.finrank_eq_zero.mp hrk_h'
      ext a b
      have hv : (altMatrix h').mulVecLin (Pi.single b 1) ∈
          LinearMap.range (altMatrix h').mulVecLin := ⟨Pi.single b 1, rfl⟩
      rw [hbot, Submodule.mem_bot] at hv
      have hval := congrFun hv a
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hval
    let Θ : AffEquiv (Fin (M + 2)) I := Ψ.trans ΦF
    have hΘ_alt : altMatrix (f ∘ Θ.toFun) =
        wedgeForm (Pi.single ⟨0, by omega⟩ 1) (Pi.single ⟨1, by omega⟩ 1) := by
      have hcomp_eq : f ∘ Θ.toFun =
          (fun z : Fin (M + 2) → ZMod 2 => z ⟨0, by omega⟩ * z ⟨1, by omega⟩) +
          (fun z : Fin (M + 2) → ZMod 2 => h' (fun k : Fin M => z ⟨k.1 + 2, by omega⟩)) := by
        funext z; simpa [Θ, g] using hdec z
      rw [hcomp_eq, altMatrix_add]
      have hsecond0 :
          altMatrix (fun z : Fin (M + 2) → ZMod 2 =>
            h' (fun k : Fin M => z ⟨k.1 + 2, by omega⟩)) = 0 := by
        have h'_aff := eq_affineForm_of_altMatrix_eq_zero hh' hB'0
        let ℓh : AffineForm (Fin (M + 2)) :=
          { const := h' 0
            lin := fun p =>
              if hp : 2 ≤ p.1 then
                (h' (Pi.single ⟨p.1 - 2, by omega⟩ 1) + h' 0)
              else 0 }
        have hfn_eq :
            (fun z : Fin (M + 2) → ZMod 2 => h' (fun k : Fin M => z ⟨k.1 + 2, by omega⟩)) =
            ℓh.eval := by
          funext z
          rw [h'_aff]
          unfold AffineForm.eval
          dsimp [ℓh]
          congr 1
          rw [← Equiv.sum_comp (finTwoAddEquiv M)]
          simp only [Fintype.sum_sum_type, Fin.sum_univ_two, finTwoAddEquiv_inl_zero,
            finTwoAddEquiv_inl_one, finTwoAddEquiv_inr]
          have hn0 : ¬ (2 ≤ (0 : ℕ)) := by decide
          have hn1 : ¬ (2 ≤ (1 : ℕ)) := by decide
          simp only [hn0, hn1, ↓reduceDIte, zero_mul, add_zero, zero_add]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hk2 : 2 ≤ k.1 + 2 := by omega
          simp only [hk2, ↓reduceDIte]
          have hk_sub : (⟨k.1 + 2 - 2, by omega⟩ : Fin M) = k := by ext; dsimp; omega
          rw [hk_sub]
        rw [hfn_eq]
        exact ℓh.altMatrix_eq_zero
      rw [hsecond0, add_zero]
      let ℓ0 : AffineForm (Fin (M + 2)) := { const := 0, lin := Pi.single ⟨0, by omega⟩ 1 }
      let ℓ1 : AffineForm (Fin (M + 2)) := { const := 0, lin := Pi.single ⟨1, by omega⟩ 1 }
      have h01 : (fun z : Fin (M + 2) → ZMod 2 => z ⟨0, by omega⟩ * z ⟨1, by omega⟩) =
          fun z => ℓ0.eval z * ℓ1.eval z := by
        funext z; simp [ℓ0, ℓ1, AffineForm.eval, Pi.single_apply]
      rw [h01, altMatrix_mul_affine]
    have hrestore : (f ∘ Θ.toFun) ∘ Θ.symm.toFun = f := by funext x; simp
    have hfΘ : IsQuadraticFn (f ∘ Θ.toFun) := isQuadraticFn_comp_affEquiv Θ hf
    have hf_eq : altMatrix f =
        Θ.symm.linMatᵀ * wedgeForm (Pi.single ⟨0, by omega⟩ 1) (Pi.single ⟨1, by omega⟩ 1) *
          Θ.symm.linMat := by
      conv_lhs => rw [← hrestore]
      rw [altMatrix_comp_affEquiv Θ.symm hfΘ, hΘ_alt]
    rw [hf_eq, wedgeForm_comp_matrix]
    exact ⟨_, _, rfl⟩

/-! ## Dual-Pair Coordinate Normalization and 2-Adic Disjoint-Support Law (`Lemma 3AR.1a`) -/

/-- Any two affine forms `ℓ₁, ℓ₂` on `Fin (M + 2)` with linearly independent linear parts over `ZMod 2`
(`ℓ₁.lin ≠ 0`, `ℓ₂.lin ≠ 0`, `ℓ₁.lin ≠ ℓ₂.lin`) can be sent to coordinate projections `(z 0, z 1)`
by an invertible `AffEquiv`. -/
lemma exists_affEquiv_pair_coords {M : ℕ} (ℓ₁ ℓ₂ : AffineForm (Fin (M + 2)))
    (h1 : ℓ₁.lin ≠ 0) (h2 : ℓ₂.lin ≠ 0) (h12 : ℓ₁.lin ≠ ℓ₂.lin) :
    ∃ Φ : AffEquiv (Fin (M + 2)) (Fin (M + 2)),
      ∀ z : Fin (M + 2) → ZMod 2,
        ℓ₁.eval (Φ.toFun z) = z ⟨0, by omega⟩ ∧
        ℓ₂.eval (Φ.toFun z) = z ⟨1, by omega⟩ := by
  classical
  let idx0 : Fin (M + 2) := ⟨0, by omega⟩
  let idx1 : Fin (M + 2) := ⟨1, by omega⟩
  have hi₀ : ∃ i₀, ℓ₁.lin i₀ = 1 := by
    by_contra hall; apply h1; funext i; by_contra hi
    exact hall ⟨i, (zmod2_ne_zero_iff _).mp hi⟩
  rcases hi₀ with ⟨i₀, hi₀_eq⟩
  let Φ₁ : AffEquiv (Fin (M + 2)) (Fin (M + 2)) := AffEquiv.ofIndexEquiv (Equiv.swap idx0 i₀)
  rcases ℓ₁.comp_affEquiv Φ₁ with ⟨ℓ₁', hℓ₁'⟩
  rcases ℓ₂.comp_affEquiv Φ₁ with ⟨ℓ₂', hℓ₂'⟩
  have hlin_extract : ∀ (ℓ : AffineForm (Fin (M + 2))) (k : Fin (M + 2)),
      ℓ.eval (Pi.single k 1) + ℓ.eval 0 = ℓ.lin k := by
    intro ℓ k
    unfold AffineForm.eval
    have hs1 : (∑ i : Fin (M + 2), ℓ.lin i * (Pi.single k (1 : ZMod 2) : Fin (M + 2) → ZMod 2) i) =
        ℓ.lin k := by
      rw [Fintype.sum_eq_single k]
      · simp
      · intro i hik; simp [hik]
    have hs0 : (∑ i : Fin (M + 2), ℓ.lin i * (0 : Fin (M + 2) → ZMod 2) i) = 0 := by simp
    rw [hs1, hs0, add_zero]
    have hc : ℓ.const + ℓ.const = 0 := zmod2_add_self _
    calc
      (ℓ.const + ℓ.lin k) + ℓ.const = (ℓ.const + ℓ.const) + ℓ.lin k := by ring
      _ = ℓ.lin k := by rw [hc, zero_add]
  have hℓ₁'_0 : ℓ₁'.lin idx0 = 1 := by
    have hval := hℓ₁' (Pi.single idx0 1)
    have hval0 := hℓ₁' 0
    have hΦ0 : Φ₁.toFun 0 = 0 := by simp [Φ₁, AffEquiv.toFun, AffEquiv.ofIndexEquiv]
    have hΦe0 : Φ₁.toFun (Pi.single idx0 1) = Pi.single i₀ 1 := by
      funext q
      change (Pi.single idx0 (1 : ZMod 2) : Fin (M + 2) → ZMod 2) ((Equiv.swap idx0 i₀).symm q) + 0 =
        (Pi.single i₀ (1 : ZMod 2) : Fin (M + 2) → ZMod 2) q
      rw [add_zero, Equiv.symm_swap]
      by_cases hq : q = i₀
      · subst hq; simp
      · have hne : Equiv.swap idx0 i₀ q ≠ idx0 := fun h =>
          hq ((Equiv.swap_apply_self idx0 i₀ q).symm.trans (by rw [h, Equiv.swap_apply_left]))
        simp [hne, hq]
    rw [hΦ0] at hval0
    rw [hΦe0] at hval
    rw [← hlin_extract ℓ₁' idx0, hval, hval0, hlin_extract ℓ₁ i₀, hi₀_eq]
  let T₁ : (Fin (M + 2) → ZMod 2) →ₗ[ZMod 2] (Fin (M + 2) → ZMod 2) :=
    { toFun := fun z p =>
        if p = idx0 then
          z idx0 + ∑ j : Fin (M + 2), if j = idx0 then 0 else ℓ₁'.lin j * z j
        else z p
      map_add' := fun z₁ z₂ => by
        funext p
        by_cases hp : p = idx0
        · simp only [hp, ↓reduceIte, Pi.add_apply]
          have hs : (∑ j : Fin (M + 2), if j = idx0 then 0 else ℓ₁'.lin j * (z₁ j + z₂ j)) =
              (∑ j, if j = idx0 then 0 else ℓ₁'.lin j * z₁ j) +
              (∑ j, if j = idx0 then 0 else ℓ₁'.lin j * z₂ j) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs <;> ring
          rw [hs]; ring
        · simp [hp]
      map_smul' := fun c z => by
        funext p
        rcases zmod2_eq_zero_or_one c with rfl | rfl <;> (by_cases hp : p = idx0 <;> simp [hp]) }
  have hT₁_invol : ∀ z, T₁ (T₁ z) = z := by
    intro z
    have hs : (∑ j : Fin (M + 2), if j = idx0 then 0 else ℓ₁'.lin j * T₁ z j) =
        ∑ j : Fin (M + 2), if j = idx0 then 0 else ℓ₁'.lin j * z j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = idx0 <;> simp [T₁, hj]
    funext p
    by_cases hp : p = idx0
    · subst hp
      change T₁ z idx0 + (∑ j : Fin (M + 2), if j = idx0 then 0 else ℓ₁'.lin j * T₁ z j) = z idx0
      rw [hs]
      dsimp [T₁]
      simp [add_assoc, zmod2_add_self]
    · dsimp [T₁]; simp [hp]
  let Φ₂ : AffEquiv (Fin (M + 2)) (Fin (M + 2)) := AffEquiv.ofLinearInvol T₁ hT₁_invol
  have hℓ₁'_T₁ : ∀ z, ℓ₁'.eval (Φ₂.toFun z) = ℓ₁'.const + z idx0 := by
    intro z
    unfold AffineForm.eval
    have hto : Φ₂.toFun z = T₁ z := by
      funext p; simp [Φ₂, AffEquiv.toFun, AffEquiv.ofLinearInvol]
    rw [hto, sum_univ_eq_add_if idx0]
    have h0_val : ℓ₁'.lin idx0 * T₁ z idx0 =
        z idx0 + ∑ j : Fin (M + 2), if j = idx0 then 0 else ℓ₁'.lin j * z j := by
      dsimp [T₁]
      simp [hℓ₁'_0]
    have hrest :
        (∑ j : Fin (M + 2), if j = idx0 then 0 else ℓ₁'.lin j * T₁ z j) =
        ∑ j : Fin (M + 2), if j = idx0 then 0 else ℓ₁'.lin j * z j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = idx0 <;> simp [T₁, hj]
    rw [h0_val, hrest, add_assoc (z idx0), zmod2_add_self, add_zero]
  rcases ℓ₂'.comp_affEquiv Φ₂ with ⟨ℓ₂'', hℓ₂''⟩
  have hex_i₁ : ∃ i₁ : Fin (M + 2), i₁ ≠ idx0 ∧ ℓ₂''.lin i₁ = 1 := by
    by_contra hnone
    have hall0 : ∀ j ≠ idx0, ℓ₂''.lin j = 0 := by
      intro j hj
      by_contra hne0
      exact hnone ⟨j, hj, (zmod2_ne_zero_iff _).mp hne0⟩
    have hℓ₂''_form : ∀ z, ℓ₂''.eval z = ℓ₂''.const + ℓ₂''.lin idx0 * z idx0 := by
      intro z
      unfold AffineForm.eval
      rw [Fintype.sum_eq_single idx0]
      intro j hj; rw [hall0 j hj, zero_mul]
    let Ψ := Φ₂.trans Φ₁
    rcases zmod2_eq_zero_or_one (ℓ₂''.lin idx0) with hc0 | hc1
    · apply h2
      funext k
      change ℓ₂.lin k = 0
      rw [← hlin_extract ℓ₂ k]
      have hev : ∀ x, ℓ₂.eval x = ℓ₂''.const := by
        intro x
        have hx := hℓ₂'' (Ψ.symm.toFun x)
        rw [hℓ₂', ← AffEquiv.trans_toFun, Ψ.symm_toFun] at hx
        rw [← hx, hℓ₂''_form, hc0, zero_mul, add_zero]
      rw [hev, hev, zmod2_add_self]
    · apply h12
      funext k
      rw [← hlin_extract ℓ₁ k, ← hlin_extract ℓ₂ k]
      have hev1 : ∀ x, ℓ₁.eval x = ℓ₁'.const + Ψ.symm.toFun x idx0 := by
        intro x
        have hx := hℓ₁'_T₁ (Ψ.symm.toFun x)
        rw [hℓ₁'] at hx
        have htrans : Φ₁.toFun (Φ₂.toFun (Ψ.symm.toFun x)) = x := by
          rw [← AffEquiv.trans_toFun]
          exact Ψ.symm_toFun x
        rw [htrans] at hx
        exact hx
      have hev2 : ∀ x, ℓ₂.eval x = ℓ₂''.const + Ψ.symm.toFun x idx0 := by
        intro x
        have hx := hℓ₂'' (Ψ.symm.toFun x)
        rw [hℓ₂', ← AffEquiv.trans_toFun, Ψ.symm_toFun] at hx
        rw [← hx, hℓ₂''_form, hc1, one_mul]
      rw [hev1, hev1, hev2, hev2]
      have hc1' : ℓ₁'.const + ℓ₁'.const = 0 := zmod2_add_self _
      have hc2' : ℓ₂''.const + ℓ₂''.const = 0 := zmod2_add_self _
      calc
        (ℓ₁'.const + Ψ.symm.toFun (Pi.single k 1) idx0) + (ℓ₁'.const + Ψ.symm.toFun 0 idx0)
          = (ℓ₁'.const + ℓ₁'.const) +
              (Ψ.symm.toFun (Pi.single k 1) idx0 + Ψ.symm.toFun 0 idx0) := by ring
        _ = (ℓ₂''.const + ℓ₂''.const) +
              (Ψ.symm.toFun (Pi.single k 1) idx0 + Ψ.symm.toFun 0 idx0) := by rw [hc1', hc2']
        _ = (ℓ₂''.const + Ψ.symm.toFun (Pi.single k 1) idx0) +
              (ℓ₂''.const + Ψ.symm.toFun 0 idx0) := by ring
  rcases hex_i₁ with ⟨i₁, hi₁_ne0, hi₁_eq⟩
  let Φ₃ : AffEquiv (Fin (M + 2)) (Fin (M + 2)) := AffEquiv.ofIndexEquiv (Equiv.swap idx1 i₁)
  have hΦ₃_0 : ∀ z, Φ₃.toFun z idx0 = z idx0 := by
    intro z
    change z ((Equiv.swap idx1 i₁).symm idx0) + 0 = z idx0
    rw [add_zero, Equiv.symm_swap,
      Equiv.swap_apply_of_ne_of_ne (fin_idx0_ne_idx1 M) hi₁_ne0.symm]
  rcases ℓ₂''.comp_affEquiv Φ₃ with ⟨ℓ₂''', hℓ₂'''⟩
  have hℓ₂'''_1 : ℓ₂'''.lin idx1 = 1 := by
    have hval := hℓ₂''' (Pi.single idx1 1)
    have hval0 := hℓ₂''' 0
    have h0 : Φ₃.toFun 0 = 0 := by simp [Φ₃, AffEquiv.toFun, AffEquiv.ofIndexEquiv]
    have he1 : Φ₃.toFun (Pi.single idx1 1) = Pi.single i₁ 1 := by
      funext q
      change (Pi.single idx1 (1 : ZMod 2) : Fin (M + 2) → ZMod 2) ((Equiv.swap idx1 i₁).symm q) + 0 =
        (Pi.single i₁ (1 : ZMod 2) : Fin (M + 2) → ZMod 2) q
      rw [add_zero, Equiv.symm_swap]
      by_cases hq : q = i₁
      · subst hq; simp
      · have hne : Equiv.swap idx1 i₁ q ≠ idx1 := fun h =>
          hq ((Equiv.swap_apply_self idx1 i₁ q).symm.trans (by rw [h, Equiv.swap_apply_left]))
        simp [hne, hq]
    rw [h0] at hval0
    rw [he1] at hval
    rw [← hlin_extract ℓ₂''' idx1, hval, hval0, hlin_extract ℓ₂'' i₁, hi₁_eq]
  let T₂ : (Fin (M + 2) → ZMod 2) →ₗ[ZMod 2] (Fin (M + 2) → ZMod 2) :=
    { toFun := fun z p =>
        if p = idx1 then
          z idx1 + ∑ j : Fin (M + 2), if j = idx1 then 0 else ℓ₂'''.lin j * z j
        else z p
      map_add' := fun z₁ z₂ => by
        funext p
        by_cases hp : p = idx1
        · simp only [hp, ↓reduceIte, Pi.add_apply]
          have hs : (∑ j : Fin (M + 2), if j = idx1 then 0 else ℓ₂'''.lin j * (z₁ j + z₂ j)) =
              (∑ j, if j = idx1 then 0 else ℓ₂'''.lin j * z₁ j) +
              (∑ j, if j = idx1 then 0 else ℓ₂'''.lin j * z₂ j) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs <;> ring
          rw [hs]; ring
        · simp [hp]
      map_smul' := fun c z => by
        funext p
        rcases zmod2_eq_zero_or_one c with rfl | rfl <;> (by_cases hp : p = idx1 <;> simp [hp]) }
  have hT₂_invol : ∀ z, T₂ (T₂ z) = z := by
    intro z
    funext p
    have hs : (∑ j : Fin (M + 2), if j = idx1 then 0 else ℓ₂'''.lin j * T₂ z j) =
        ∑ j : Fin (M + 2), if j = idx1 then 0 else ℓ₂'''.lin j * z j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = idx1 <;> simp [T₂, hj]
    by_cases hp : p = idx1
    · subst hp
      change T₂ z idx1 + (∑ j : Fin (M + 2), if j = idx1 then 0 else ℓ₂'''.lin j * T₂ z j) = z idx1
      rw [hs]
      dsimp [T₂]
      simp [add_assoc, zmod2_add_self]
    · dsimp [T₂]; simp [hp]
  let Φ₄ : AffEquiv (Fin (M + 2)) (Fin (M + 2)) := AffEquiv.ofLinearInvol T₂ hT₂_invol
  have hΦ₄_0 : ∀ z, Φ₄.toFun z idx0 = z idx0 := by
    intro z
    have h01 : idx0 ≠ idx1 := fin_idx0_ne_idx1 M
    change T₂ z idx0 + 0 = z idx0
    rw [add_zero]
    dsimp [T₂]
    simp [h01]
  have hℓ₂'''_T₂ : ∀ z, ℓ₂'''.eval (Φ₄.toFun z) = ℓ₂'''.const + z idx1 := by
    intro z
    unfold AffineForm.eval
    have hto : Φ₄.toFun z = T₂ z := by
      funext p; simp [Φ₄, AffEquiv.toFun, AffEquiv.ofLinearInvol]
    rw [hto, sum_univ_eq_add_if idx1]
    have h1_val : ℓ₂'''.lin idx1 * T₂ z idx1 =
        z idx1 + ∑ j : Fin (M + 2), if j = idx1 then 0 else ℓ₂'''.lin j * z j := by
      dsimp [T₂]
      simp [hℓ₂'''_1]
    have hrest :
        (∑ j : Fin (M + 2), if j = idx1 then 0 else ℓ₂'''.lin j * T₂ z j) =
        ∑ j : Fin (M + 2), if j = idx1 then 0 else ℓ₂'''.lin j * z j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = idx1 <;> simp [T₂, hj]
    rw [h1_val, hrest, add_assoc (z idx1), zmod2_add_self, add_zero]
  let Φ₅ : AffEquiv (Fin (M + 2)) (Fin (M + 2)) :=
    AffEquiv.ofShift (ℓ₁'.const • Pi.single idx0 1 + ℓ₂'''.const • Pi.single idx1 1)
  let Φ := (((Φ₅.trans Φ₄).trans Φ₃).trans Φ₂).trans Φ₁
  refine ⟨Φ, fun z => ?_⟩
  have h01 : idx0 ≠ idx1 := fin_idx0_ne_idx1 M
  have h10 : idx1 ≠ idx0 := fin_idx1_ne_idx0 M
  have hz0 : Φ₅.toFun z idx0 = z idx0 + ℓ₁'.const := by
    dsimp [Φ₅, AffEquiv.toFun, AffEquiv.ofShift]
    rw [Pi.single_eq_same, Pi.single_eq_of_ne h01]
    ring
  have hz1 : Φ₅.toFun z idx1 = z idx1 + ℓ₂'''.const := by
    dsimp [Φ₅, AffEquiv.toFun, AffEquiv.ofShift]
    rw [Pi.single_eq_of_ne h10, Pi.single_eq_same]
    ring
  constructor
  · dsimp only [Φ]
    simp only [AffEquiv.trans_toFun]
    rw [← hℓ₁', hℓ₁'_T₁, hΦ₃_0, hΦ₄_0, hz0]
    rw [← add_assoc, add_comm ℓ₁'.const (z idx0), add_assoc, zmod2_add_self, add_zero]
  · dsimp only [Φ]
    simp only [AffEquiv.trans_toFun]
    rw [← hℓ₂', ← hℓ₂'', ← hℓ₂''', hℓ₂'''_T₂, hz1]
    rw [← add_assoc, add_comm ℓ₂'''.const (z idx1), add_assoc, zmod2_add_self, add_zero]

lemma diophantine_two_adic_branch {N r₁ r₂ r₃ : ℕ} {σ₁ σ₂ σ₃ : ℤ}
    (_hr₁N : 2 * r₁ ≤ N) (hr₂_ge : 2 ≤ r₂) (hr₂N : 2 * r₂ ≤ N)
    (hr₃_ge : 2 ≤ r₃) (_hr₃N : 2 * r₃ ≤ N)
    (hσ₁_set : σ₁ = -1 ∨ σ₁ = 0 ∨ σ₁ = 1)
    (hσ₂_set : σ₂ = -1 ∨ σ₂ = 0 ∨ σ₂ = 1)
    (hσ₃_set : σ₃ = -1 ∨ σ₃ = 0 ∨ σ₃ = 1)
    (hr₁0 : r₁ = 0 → σ₁ ≠ -1)
    (hdioph : (-σ₁) * (2 : ℤ) ^ (N - r₁) + (-σ₂) * (2 : ℤ) ^ (N - r₂) +
      σ₃ * (2 : ℤ) ^ (N - r₃) = (2 : ℤ) ^ N) :
    4 ≤ N ∧ r₁ = 1 ∧ σ₁ = -1 ∧ r₂ = 2 ∧ r₃ = 2 := by
  have hN4 : 4 ≤ N := by omega
  have hpow2 : (2 : ℤ) ^ (N - r₂) ≤ (2 : ℤ) ^ (N - 2) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : N - r₂ ≤ N - 2)
  have hpow3 : (2 : ℤ) ^ (N - r₃) ≤ (2 : ℤ) ^ (N - 2) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : N - r₃ ≤ N - 2)
  have hbd2 : (-σ₂) * (2 : ℤ) ^ (N - r₂) ≤ (2 : ℤ) ^ (N - 2) := by
    rcases hσ₂_set with rfl | rfl | rfl
    · simpa using hpow2
    · simp
    · have : (0 : ℤ) ≤ (2 : ℤ) ^ (N - r₂) + (2 : ℤ) ^ (N - 2) := by positivity
      linarith
  have hbd3 : σ₃ * (2 : ℤ) ^ (N - r₃) ≤ (2 : ℤ) ^ (N - 2) := by
    rcases hσ₃_set with rfl | rfl | rfl
    · have : (0 : ℤ) ≤ (2 : ℤ) ^ (N - r₃) + (2 : ℤ) ^ (N - 2) := by positivity
      linarith
    · simp
    · simpa using hpow3
  have h2N : (2 : ℤ) ^ N = 4 * (2 : ℤ) ^ (N - 2) := by
    have hN_eq : N = (N - 2) + 2 := by omega
    conv_lhs => rw [hN_eq, pow_add]
    ring
  have hpos_N2 : (0 : ℤ) < (2 : ℤ) ^ (N - 2) := by positivity
  have hterm1 : 2 * (2 : ℤ) ^ (N - 2) ≤ (-σ₁) * (2 : ℤ) ^ (N - r₁) := by linarith
  have hσ₁_neg : σ₁ = -1 := by
    have hpos1 : (0 : ℤ) ≤ (2 : ℤ) ^ (N - r₁) := by positivity
    rcases hσ₁_set with h1 | h0 | h1
    · exact h1
    · rw [h0] at hterm1; linarith
    · rw [h1] at hterm1; linarith
  have hr₁_ne0 : r₁ ≠ 0 := fun h0 => hr₁0 h0 hσ₁_neg
  have hr₁_eq1 : r₁ = 1 := by
    by_contra hne1
    have hpow1 : (2 : ℤ) ^ (N - r₁) ≤ (2 : ℤ) ^ (N - 2) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : N - r₁ ≤ N - 2)
    rw [hσ₁_neg] at hterm1
    linarith
  have h2N1 : (2 : ℤ) ^ (N - 1) = 2 * (2 : ℤ) ^ (N - 2) := by
    have h1 : N - 1 = (N - 2) + 1 := by omega
    rw [h1, pow_succ]; ring
  rw [hσ₁_neg, hr₁_eq1] at hdioph
  have hrem : (-σ₂) * (2 : ℤ) ^ (N - r₂) + σ₃ * (2 : ℤ) ^ (N - r₃) =
      2 * (2 : ℤ) ^ (N - 2) := by linarith
  have hr₂_eq2 : r₂ = 2 := by
    by_contra hne2
    have hpow2' : 2 * (2 : ℤ) ^ (N - r₂) ≤ (2 : ℤ) ^ (N - 2) := by
      have hsub : (N - r₂) + 1 ≤ N - 2 := by omega
      have hp : (2 : ℤ) ^ ((N - r₂) + 1) ≤ (2 : ℤ) ^ (N - 2) := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hsub
      rw [pow_succ] at hp; linarith
    have hpos2 : (0 : ℤ) < (2 : ℤ) ^ (N - r₂) := by positivity
    have hlt2 : (-σ₂) * (2 : ℤ) ^ (N - r₂) < (2 : ℤ) ^ (N - 2) := by
      rcases hσ₂_set with rfl | rfl | rfl <;> linarith
    linarith
  have hr₃_eq2 : r₃ = 2 := by
    by_contra hne2
    have hpow3' : 2 * (2 : ℤ) ^ (N - r₃) ≤ (2 : ℤ) ^ (N - 2) := by
      have hsub : (N - r₃) + 1 ≤ N - 2 := by omega
      have hp : (2 : ℤ) ^ ((N - r₃) + 1) ≤ (2 : ℤ) ^ (N - 2) := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hsub
      rw [pow_succ] at hp; linarith
    have hpos3 : (0 : ℤ) < (2 : ℤ) ^ (N - r₃) := by positivity
    have hlt3 : σ₃ * (2 : ℤ) ^ (N - r₃) < (2 : ℤ) ^ (N - 2) := by
      rcases hσ₃_set with rfl | rfl | rfl <;> linarith
    linarith
  exact ⟨hN4, hr₁_eq1, hσ₁_neg, hr₂_eq2, hr₃_eq2⟩

/-- 2-Adic Disjoint-Support Diophantine Law (`Lemma 3AR.1a`). -/
theorem disjoint_support_rm2_classification {I : Type} [Fintype I] [DecidableEq I]
    {kbar F : (I → ZMod 2) → ZMod 2}
    (hk : IsQuadraticFn kbar) (hF : IsQuadraticFn F)
    (hk_ne : kbar ≠ 0) (hF_ne : F ≠ 0)
    (hdisj : ∀ x : I → ZMod 2, kbar x * F x = 0) :
    (∃ a b : I → ZMod 2, altMatrix F = wedgeForm a b) ∨
    (∃ a b : I → ZMod 2, altMatrix F = altMatrix kbar + wedgeForm a b) ∨
    ((altMatrix kbar).rank = 2 ∧ (altMatrix F).rank = 4 ∧ (altMatrix (kbar + F)).rank = 4 ∧
      ∃ (M : ℕ) (Φ : AffEquiv (Fin (M + 2)) I) (α₀ α₁ γ₀₁ : ZMod 2)
        (p_y q_y : Fin M → ZMod 2),
        p_y ≠ 0 ∧ q_y ≠ 0 ∧ p_y ≠ q_y ∧
        ∀ z : Fin (M + 2) → ZMod 2,
          kbar (Φ.toFun z) = z ⟨0, by omega⟩ * z ⟨1, by omega⟩ ∧
          F (Φ.toFun z) =
            (1 + z ⟨0, by omega⟩) *
              (α₀ + ∑ t : Fin M, p_y t * z ⟨t.1 + 2, by omega⟩) +
            (1 + z ⟨1, by omega⟩) *
              (α₁ + ∑ t : Fin M, q_y t * z ⟨t.1 + 2, by omega⟩) +
            γ₀₁ * (1 + z ⟨0, by omega⟩ * z ⟨1, by omega⟩)) := by
  classical
  let N := Fintype.card I
  let ΦI : AffEquiv (Fin N) I := AffEquiv.ofIndexEquiv (Fintype.equivFin I).symm
  let kN : (Fin N → ZMod 2) → ZMod 2 := kbar ∘ ΦI.toFun
  let FN : (Fin N → ZMod 2) → ZMod 2 := F ∘ ΦI.toFun
  have hkN : IsQuadraticFn kN := isQuadraticFn_comp_affEquiv ΦI hk
  have hFN : IsQuadraticFn FN := isQuadraticFn_comp_affEquiv ΦI hF
  have hkN_ne : kN ≠ 0 := by
    intro h0; apply hk_ne; funext x
    have := congrFun h0 (ΦI.symm.toFun x); simpa [kN] using this
  have hFN_ne : FN ≠ 0 := by
    intro h0; apply hF_ne; funext x
    have := congrFun h0 (ΦI.symm.toFun x); simpa [FN] using this
  have hdisjN : ∀ y : Fin N → ZMod 2, kN y * FN y = 0 := fun y => hdisj (ΦI.toFun y)
  have hkFN_ne : kN + FN ≠ 0 := by
    intro h0
    have hwt0 : hammingWt (kN + FN) = 0 := by rw [h0, hammingWt_eq_card]; simp
    rw [hammingWt_add_of_mul_eq_zero hdisjN] at hwt0
    have h1 := hammingWt_pos_of_ne_zero hkN_ne
    omega
  rcases dickson_weight_spectrum N kN hkN hkN_ne with
    ⟨r₁, σ₁, hr₁N, hrk₁, hσ₁_set, hr₁0, hwt₁, hprod₁⟩
  rcases dickson_weight_spectrum N FN hFN hFN_ne with
    ⟨r₂, σ₂, hr₂N, hrk₂, hσ₂_set, _, hwt₂, _⟩
  rcases dickson_weight_spectrum N (kN + FN) (isQuadraticFn_add hkN hFN) hkFN_ne with
    ⟨r₃, σ₃, hr₃N, hrk₃, hσ₃_set, _, hwt₃, _⟩
  by_cases hr₂_le : r₂ ≤ 1
  · left
    apply exists_wedgeForm_of_rank_le_two hF
    rw [← rank_altMatrix_comp_affEquiv ΦI hF]
    change (altMatrix FN).rank ≤ 2
    omega
  · by_cases hr₃_le : r₃ ≤ 1
    · right; left
      have hrk_sum : (altMatrix (kbar + F)).rank ≤ 2 := by
        rw [← rank_altMatrix_comp_affEquiv ΦI (isQuadraticFn_add hk hF)]
        change (altMatrix (kN + FN)).rank ≤ 2
        omega
      rcases exists_wedgeForm_of_rank_le_two (isQuadraticFn_add hk hF) hrk_sum with ⟨a, b, hab⟩
      refine ⟨a, b, ?_⟩
      rw [altMatrix_add] at hab
      ext i j
      have hij := congrFun (congrFun hab i) j
      dsimp at hij
      have hself : altMatrix kbar i j + altMatrix kbar i j = 0 := zmod2_add_self _
      calc
        altMatrix F i j = (altMatrix kbar i j + altMatrix kbar i j) + altMatrix F i j := by
          rw [hself, zero_add]
        _ = altMatrix kbar i j + (altMatrix kbar i j + altMatrix F i j) := by ring
        _ = altMatrix kbar i j + wedgeForm a b i j := by rw [hij]
    · right; right
      have hwt_add : (hammingWt (kN + FN) : ℤ) = (hammingWt kN : ℤ) + (hammingWt FN : ℤ) := by
        exact_mod_cast hammingWt_add_of_mul_eq_zero hdisjN
      have hdioph : (-σ₁) * (2 : ℤ) ^ (N - r₁) + (-σ₂) * (2 : ℤ) ^ (N - r₂) +
          σ₃ * (2 : ℤ) ^ (N - r₃) = (2 : ℤ) ^ N := by
        have hsum2 : 2 * (hammingWt (kN + FN) : ℤ) = 2 * (hammingWt kN : ℤ) + 2 * (hammingWt FN : ℤ) := by
          rw [hwt_add]; ring
        rw [hwt₃, hwt₁, hwt₂] at hsum2
        linear_combination hsum2
      rcases diophantine_two_adic_branch hr₁N (by omega) hr₂N (by omega) hr₃N
        hσ₁_set hσ₂_set hσ₃_set hr₁0 hdioph with ⟨hN4, hr₁_eq1, hσ₁_neg, hr₂_eq2, hr₃_eq2⟩
      have hrk_k : (altMatrix kbar).rank = 2 := by
        rw [← rank_altMatrix_comp_affEquiv ΦI hk]; change (altMatrix kN).rank = 2; omega
      have hrk_F : (altMatrix F).rank = 4 := by
        rw [← rank_altMatrix_comp_affEquiv ΦI hF]; change (altMatrix FN).rank = 4; omega
      have hrk_kF : (altMatrix (kbar + F)).rank = 4 := by
        rw [← rank_altMatrix_comp_affEquiv ΦI (isQuadraticFn_add hk hF)]
        change (altMatrix (kN + FN)).rank = 4; omega
      refine ⟨hrk_k, hrk_F, hrk_kF, ?_⟩
      rcases hprod₁ ⟨hr₁_eq1, hσ₁_neg⟩ with ⟨ℓ₁, ℓ₂, hℓ₁_ne, hℓ₂_ne, hℓ₁₂_ne, hkN_prod⟩
      let M := N - 2
      have hMN : M + 2 = N := by omega
      let ΦMN : AffEquiv (Fin (M + 2)) (Fin N) := AffEquiv.ofIndexEquiv (finCongr hMN)
      rcases ℓ₁.comp_affEquiv ΦMN with ⟨ℓ₁', hℓ₁'⟩
      rcases ℓ₂.comp_affEquiv ΦMN with ⟨ℓ₂', hℓ₂'⟩
      have hlin_extN : ∀ (ℓ : AffineForm (Fin N)) (i : Fin N),
          ℓ.eval (Pi.single i 1) + ℓ.eval 0 = ℓ.lin i := by
        intro ℓ i
        unfold AffineForm.eval
        have hs1 : (∑ j : Fin N, ℓ.lin j * (Pi.single i (1 : ZMod 2) : Fin N → ZMod 2) j) = ℓ.lin i := by
          rw [Fintype.sum_eq_single i]
          · simp
          · intro j hji; simp [hji]
        have hs0 : (∑ j : Fin N, ℓ.lin j * (0 : Fin N → ZMod 2) j) = 0 := by simp
        rw [hs1, hs0, add_zero]
        have hc : ℓ.const + ℓ.const = 0 := zmod2_add_self _
        calc
          (ℓ.const + ℓ.lin i) + ℓ.const = (ℓ.const + ℓ.const) + ℓ.lin i := by ring
          _ = ℓ.lin i := by rw [hc, zero_add]
      have hℓ₁'_ne : ℓ₁'.lin ≠ 0 := by
        intro h0; apply hℓ₁_ne; funext i
        rw [← hlin_extN ℓ₁ i]
        have h2 := hℓ₁' (ΦMN.symm.toFun (Pi.single i 1))
        have h3 := hℓ₁' (ΦMN.symm.toFun 0)
        rw [ΦMN.symm_toFun] at h2 h3
        rw [← h2, ← h3]; unfold AffineForm.eval; simp [h0, zmod2_add_self]
      have hℓ₂'_ne : ℓ₂'.lin ≠ 0 := by
        intro h0; apply hℓ₂_ne; funext i
        rw [← hlin_extN ℓ₂ i]
        have h2 := hℓ₂' (ΦMN.symm.toFun (Pi.single i 1))
        have h3 := hℓ₂' (ΦMN.symm.toFun 0)
        rw [ΦMN.symm_toFun] at h2 h3
        rw [← h2, ← h3]; unfold AffineForm.eval; simp [h0, zmod2_add_self]
      have hℓ₁₂'_ne : ℓ₁'.lin ≠ ℓ₂'.lin := by
        intro hEq; apply hℓ₁₂_ne; funext i
        rw [← hlin_extN ℓ₁ i, ← hlin_extN ℓ₂ i]
        have he0 : ΦMN.symm.toFun 0 = 0 := by
          simp [ΦMN, AffEquiv.symm, AffEquiv.toFun, AffEquiv.ofIndexEquiv]
        have ha := hℓ₁' (ΦMN.symm.toFun (Pi.single i 1))
        have hb := hℓ₁' (ΦMN.symm.toFun 0)
        have hc := hℓ₂' (ΦMN.symm.toFun (Pi.single i 1))
        have hd := hℓ₂' (ΦMN.symm.toFun 0)
        rw [ΦMN.symm_toFun] at ha hb hc hd
        rw [← ha, ← hb, ← hc, ← hd, he0]
        unfold AffineForm.eval
        rw [hEq]
        simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
        have hc1 : ℓ₁'.const + ℓ₁'.const = 0 := zmod2_add_self _
        have hc2 : ℓ₂'.const + ℓ₂'.const = 0 := zmod2_add_self _
        set S := ∑ x : Fin (M + 2), ℓ₂'.lin x * ΦMN.symm.toFun (Pi.single i 1) x
        calc
          (ℓ₁'.const + S) + ℓ₁'.const = (ℓ₁'.const + ℓ₁'.const) + S := by ring
          _ = (ℓ₂'.const + ℓ₂'.const) + S := by rw [hc1, hc2]
          _ = (ℓ₂'.const + S) + ℓ₂'.const := by ring
      rcases exists_affEquiv_pair_coords ℓ₁' ℓ₂' hℓ₁'_ne hℓ₂'_ne hℓ₁₂'_ne with ⟨Ψ, hΨ⟩
      let Φ : AffEquiv (Fin (M + 2)) I := (Ψ.trans ΦMN).trans ΦI
      have hk_Φ : ∀ z : Fin (M + 2) → ZMod 2,
          kbar (Φ.toFun z) = z ⟨0, by omega⟩ * z ⟨1, by omega⟩ := by
        intro z
        have hΦz : kbar (Φ.toFun z) = kN (ΦMN.toFun (Ψ.toFun z)) := by
          dsimp [Φ, kN]
          simp only [AffEquiv.trans_toFun]
        rw [hΦz, hkN_prod, ← hℓ₁', ← hℓ₂', (hΨ z).1, (hΨ z).2]
      let F₀ : (Fin (M + 2) → ZMod 2) → ZMod 2 := F ∘ Φ.toFun
      have hF₀ : IsQuadraticFn F₀ := isQuadraticFn_comp_affEquiv Φ hF
      have hF₀_11 : ∀ y : Fin M → ZMod 2,
          F₀ (Sum.elim ![1, 1] y ∘ (finTwoAddEquiv M).symm) = 0 := by
        intro y
        let z := Sum.elim (![1, 1] : Fin 2 → ZMod 2) y ∘ (finTwoAddEquiv M).symm
        have hz0 : z ⟨0, by omega⟩ = 1 := by
          change Sum.elim (![1, 1] : Fin 2 → ZMod 2) y ((finTwoAddEquiv M).symm ⟨0, by omega⟩) = 1
          rw [(finTwoAddEquiv M).symm_apply_eq.mpr (finTwoAddEquiv_inl_zero M).symm]; rfl
        have hz1 : z ⟨1, by omega⟩ = 1 := by
          change Sum.elim (![1, 1] : Fin 2 → ZMod 2) y ((finTwoAddEquiv M).symm ⟨1, by omega⟩) = 1
          rw [(finTwoAddEquiv M).symm_apply_eq.mpr (finTwoAddEquiv_inl_one M).symm]; rfl
        have hd := hdisj (Φ.toFun z)
        rw [hk_Φ z, hz0, hz1, one_mul, one_mul] at hd
        exact hd
      rcases eq_affine_add_upperQuad hF₀ with ⟨ℓF, hℓF⟩
      let idx0 : Fin (M + 2) := ⟨0, by omega⟩
      let idx1 : Fin (M + 2) := ⟨1, by omega⟩
      let p_y : Fin M → ZMod 2 := fun t => altMatrix F₀ idx0 ⟨t.1 + 2, by omega⟩
      let q_y : Fin M → ZMod 2 := fun t => altMatrix F₀ idx1 ⟨t.1 + 2, by omega⟩
      let γ₀₁ : ZMod 2 := altMatrix F₀ idx0 idx1
      let α₀ : ZMod 2 := ℓF.lin idx0
      let α₁ : ZMod 2 := ℓF.lin idx1
      have hQy_zero : ∀ a b : Fin M,
          altMatrix F₀ ⟨a.1 + 2, by omega⟩ ⟨b.1 + 2, by omega⟩ = 0 := by
        intro a b
        let ea : Fin (M + 2) → ZMod 2 := Pi.single ⟨a.1 + 2, by omega⟩ 1
        let eb : Fin (M + 2) → ZMod 2 := Pi.single ⟨b.1 + 2, by omega⟩ 1
        let z00 : Fin (M + 2) → ZMod 2 :=
          Sum.elim (![1, 1] : Fin 2 → ZMod 2) 0 ∘ (finTwoAddEquiv M).symm
        change secondDiff F₀ 0 ea eb = 0
        rw [← hF₀ z00 ea eb]
        unfold secondDiff
        have hslice : ∀ y : Fin M → ZMod 2,
            z00 + (Sum.elim (0 : Fin 2 → ZMod 2) y ∘ (finTwoAddEquiv M).symm) =
            (Sum.elim (![1, 1] : Fin 2 → ZMod 2) y ∘ (finTwoAddEquiv M).symm) := by
          intro y; funext p; dsimp [z00]
          rcases (finTwoAddEquiv M).symm p with i | k <;> simp
        have he_inr : ∀ c : Fin M,
            (Pi.single (⟨c.1 + 2, by omega⟩ : Fin (M + 2)) (1 : ZMod 2)) =
            Sum.elim (0 : Fin 2 → ZMod 2) (Pi.single c (1 : ZMod 2) : Fin M → ZMod 2) ∘
              (finTwoAddEquiv M).symm := by
          intro c; funext p
          change (Pi.single (⟨c.1 + 2, by omega⟩ : Fin (M + 2)) (1 : ZMod 2) :
              Fin (M + 2) → ZMod 2) p =
            Sum.elim (0 : Fin 2 → ZMod 2) (Pi.single c (1 : ZMod 2) : Fin M → ZMod 2)
              ((finTwoAddEquiv M).symm p)
          rcases hp : (finTwoAddEquiv M).symm p with i | k
          · have hp' : p = finTwoAddEquiv M (Sum.inl i) :=
              (finTwoAddEquiv M).symm_apply_eq.mp hp
            subst hp'
            fin_cases i
            · change (Pi.single (⟨c.1 + 2, by omega⟩ : Fin (M + 2)) (1 : ZMod 2) :
                  Fin (M + 2) → ZMod 2) (finTwoAddEquiv M (Sum.inl 0)) = 0
              rw [finTwoAddEquiv_inl_zero, Pi.single_eq_of_ne (fin_add_two_ne_idx0 M c).symm]
            · change (Pi.single (⟨c.1 + 2, by omega⟩ : Fin (M + 2)) (1 : ZMod 2) :
                  Fin (M + 2) → ZMod 2) (finTwoAddEquiv M (Sum.inl 1)) = 0
              rw [finTwoAddEquiv_inl_one, Pi.single_eq_of_ne (fin_add_two_ne_idx1 M c).symm]
          · have hp' : p = finTwoAddEquiv M (Sum.inr k) :=
              (finTwoAddEquiv M).symm_apply_eq.mp hp
            subst hp'
            rw [finTwoAddEquiv_inr]
            dsimp only [Sum.elim_inr]
            by_cases hkc : k = c
            · subst hkc; simp
            · have hne : (⟨k.1 + 2, by omega⟩ : Fin (M + 2)) ≠ ⟨c.1 + 2, by omega⟩ := by
                intro hEq; apply hkc; ext; have hval : k.1 + 2 = c.1 + 2 := congrArg Fin.val hEq; omega
              rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hkc]
        have hea : ea = Sum.elim (0 : Fin 2 → ZMod 2)
            (Pi.single a (1 : ZMod 2) : Fin M → ZMod 2) ∘ (finTwoAddEquiv M).symm :=
          he_inr a
        have heb : eb = Sum.elim (0 : Fin 2 → ZMod 2)
            (Pi.single b (1 : ZMod 2) : Fin M → ZMod 2) ∘ (finTwoAddEquiv M).symm :=
          he_inr b
        have heab : ea + eb =
            Sum.elim (0 : Fin 2 → ZMod 2)
              ((Pi.single a (1 : ZMod 2) : Fin M → ZMod 2) +
                (Pi.single b (1 : ZMod 2) : Fin M → ZMod 2)) ∘
              (finTwoAddEquiv M).symm := by
          rw [hea, heb]; funext p
          change Sum.elim (0 : Fin 2 → ZMod 2) (Pi.single a (1 : ZMod 2) : Fin M → ZMod 2)
              ((finTwoAddEquiv M).symm p) +
            Sum.elim (0 : Fin 2 → ZMod 2) (Pi.single b (1 : ZMod 2) : Fin M → ZMod 2)
              ((finTwoAddEquiv M).symm p) =
            Sum.elim (0 : Fin 2 → ZMod 2)
              ((Pi.single a (1 : ZMod 2) : Fin M → ZMod 2) +
                (Pi.single b (1 : ZMod 2) : Fin M → ZMod 2))
              ((finTwoAddEquiv M).symm p)
          rcases (finTwoAddEquiv M).symm p with i | k <;> simp
        rw [add_assoc z00 ea eb, heab, hslice, hea, hslice, heb, hslice]
        have h00 := hF₀_11 0
        dsimp [z00]
        rw [hF₀_11, hF₀_11, hF₀_11, h00]; simp
      have hF₀_expand : ∀ z : Fin (M + 2) → ZMod 2,
          F₀ z = ℓF.const + α₀ * z idx0 + α₁ * z idx1 +
            (∑ t : Fin M, ℓF.lin ⟨t.1 + 2, by omega⟩ * z ⟨t.1 + 2, by omega⟩) +
            γ₀₁ * (z idx0 * z idx1) +
            z idx0 * (∑ t : Fin M, p_y t * z ⟨t.1 + 2, by omega⟩) +
            z idx1 * (∑ t : Fin M, q_y t * z ⟨t.1 + 2, by omega⟩) := by
        intro z
        rw [hℓF z]
        unfold AffineForm.eval upperQuad
        let e2 := finTwoAddEquiv M
        have hlin_split :
            (∑ i : Fin (M + 2), ℓF.lin i * z i) =
              α₀ * z idx0 + α₁ * z idx1 +
                ∑ t : Fin M, ℓF.lin ⟨t.1 + 2, by omega⟩ * z ⟨t.1 + 2, by omega⟩ := by
          rw [← Equiv.sum_comp e2]
          simp only [e2, Fintype.sum_sum_type, Fin.sum_univ_two, finTwoAddEquiv_inl_zero,
            finTwoAddEquiv_inl_one, finTwoAddEquiv_inr]
          rfl
        have hquad_split :
            (∑ i : Fin (M + 2), ∑ j : Fin (M + 2),
              if i < j then altMatrix F₀ i j * (z i * z j) else 0) =
            γ₀₁ * (z idx0 * z idx1) +
              z idx0 * (∑ t : Fin M, p_y t * z ⟨t.1 + 2, by omega⟩) +
              z idx1 * (∑ t : Fin M, q_y t * z ⟨t.1 + 2, by omega⟩) := by
          rw [← Equiv.sum_comp e2]
          simp only [Fintype.sum_sum_type, Fin.sum_univ_two]
          have hr0 :
              (∑ j : Fin (M + 2),
                if e2 (Sum.inl 0) < j then altMatrix F₀ (e2 (Sum.inl 0)) j *
                  (z (e2 (Sum.inl 0)) * z j) else 0) =
              γ₀₁ * (z idx0 * z idx1) + z idx0 * ∑ t : Fin M, p_y t * z ⟨t.1 + 2, by omega⟩ := by
            rw [← Equiv.sum_comp e2]
            simp only [e2, Fintype.sum_sum_type, Fin.sum_univ_two, finTwoAddEquiv_inl_zero,
              finTwoAddEquiv_inl_one, finTwoAddEquiv_inr]
            have h00 : ¬ ((⟨0, by omega⟩ : Fin (M + 2)) < ⟨0, by omega⟩) := lt_irrefl _
            have h01 : (⟨0, by omega⟩ : Fin (M + 2)) < ⟨1, by omega⟩ := fin_idx0_lt_idx1 M
            have hk : ∀ t : Fin M, (⟨0, by omega⟩ : Fin (M + 2)) < ⟨t.1 + 2, by omega⟩ := fun t => by
              rw [Fin.lt_def]; dsimp; omega
            simp only [h00, h01, hk, ↓reduceIte, zero_add, Finset.mul_sum]
            dsimp [γ₀₁, p_y, idx0, idx1]
            congr 1; refine Finset.sum_congr rfl fun t _ => by ring
          have hr1 :
              (∑ j : Fin (M + 2),
                if e2 (Sum.inl 1) < j then altMatrix F₀ (e2 (Sum.inl 1)) j *
                  (z (e2 (Sum.inl 1)) * z j) else 0) =
              z idx1 * ∑ t : Fin M, q_y t * z ⟨t.1 + 2, by omega⟩ := by
            rw [← Equiv.sum_comp e2]
            simp only [e2, Fintype.sum_sum_type, Fin.sum_univ_two, finTwoAddEquiv_inl_zero,
              finTwoAddEquiv_inl_one, finTwoAddEquiv_inr]
            have h10 : ¬ ((⟨1, by omega⟩ : Fin (M + 2)) < ⟨0, by omega⟩) := fin_not_idx1_lt_idx0 M
            have h11 : ¬ ((⟨1, by omega⟩ : Fin (M + 2)) < ⟨1, by omega⟩) := lt_irrefl _
            have hk : ∀ t : Fin M, (⟨1, by omega⟩ : Fin (M + 2)) < ⟨t.1 + 2, by omega⟩ := fun t =>
              Fin.lt_def.mpr (by change 1 < t.1 + 2; omega)
            simp only [h10, h11, hk, ↓reduceIte, add_zero, zero_add, Finset.mul_sum]
            dsimp [q_y, idx1]
            refine Finset.sum_congr rfl fun t _ => by ring
          have hrk_rest :
              (∑ a : Fin M, ∑ j : Fin (M + 2),
                if e2 (Sum.inr a) < j then altMatrix F₀ (e2 (Sum.inr a)) j *
                  (z (e2 (Sum.inr a)) * z j) else 0) = 0 := by
            refine Finset.sum_eq_zero fun a _ => ?_
            rw [← Equiv.sum_comp e2]
            simp only [e2, Fintype.sum_sum_type, Fin.sum_univ_two, finTwoAddEquiv_inl_zero,
              finTwoAddEquiv_inl_one, finTwoAddEquiv_inr]
            have hn0 : ¬ ((⟨a.1 + 2, by omega⟩ : Fin (M + 2)) < ⟨0, by omega⟩) := by
              change ¬ (a.1 + 2 < 0); omega
            have hn1 : ¬ ((⟨a.1 + 2, by omega⟩ : Fin (M + 2)) < ⟨1, by omega⟩) := by
              change ¬ (a.1 + 2 < 1); omega
            simp only [hn0, hn1, ↓reduceIte, add_zero, zero_add]
            refine Finset.sum_eq_zero fun b _ => ?_
            rw [hQy_zero a b]; simp
          rw [hr0, hr1, hrk_rest, add_zero]
        rw [hlin_split, hquad_split]; ring
      have hconst_rel : ℓF.const = α₀ + α₁ + γ₀₁ := by
        have h0 := hF₀_11 0
        rw [hF₀_expand] at h0
        let z00 := Sum.elim (![1, 1] : Fin 2 → ZMod 2) (0 : Fin M → ZMod 2) ∘
          (finTwoAddEquiv M).symm
        have hz0 : z00 idx0 = 1 := by
          change Sum.elim (![1, 1] : Fin 2 → ZMod 2) (0 : Fin M → ZMod 2)
            ((finTwoAddEquiv M).symm ⟨0, by omega⟩) = 1
          rw [(finTwoAddEquiv M).symm_apply_eq.mpr (finTwoAddEquiv_inl_zero M).symm]; rfl
        have hz1 : z00 idx1 = 1 := by
          change Sum.elim (![1, 1] : Fin 2 → ZMod 2) (0 : Fin M → ZMod 2)
            ((finTwoAddEquiv M).symm ⟨1, by omega⟩) = 1
          rw [(finTwoAddEquiv M).symm_apply_eq.mpr (finTwoAddEquiv_inl_one M).symm]; rfl
        have hzk : ∀ t : Fin M, z00 ⟨t.1 + 2, by omega⟩ = 0 := by
          intro t; dsimp [z00]
          have : (finTwoAddEquiv M).symm ⟨t.1 + 2, by omega⟩ = Sum.inr t :=
            (finTwoAddEquiv M).symm_apply_eq.mpr (finTwoAddEquiv_inr M t).symm
          rw [this]; rfl
        change ℓF.const + α₀ * z00 idx0 + α₁ * z00 idx1 +
            (∑ t : Fin M, ℓF.lin ⟨t.1 + 2, by omega⟩ * z00 ⟨t.1 + 2, by omega⟩) +
            γ₀₁ * (z00 idx0 * z00 idx1) +
            z00 idx0 * (∑ t : Fin M, p_y t * z00 ⟨t.1 + 2, by omega⟩) +
            z00 idx1 * (∑ t : Fin M, q_y t * z00 ⟨t.1 + 2, by omega⟩) = 0 at h0
        simp only [hz0, hz1, hzk, mul_one, mul_zero, Finset.sum_const_zero, add_zero] at h0
        have hadd0 : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
        exact hadd0 ℓF.const (α₀ + α₁ + γ₀₁) (by simpa [add_assoc] using h0)
      have hlin_rel : ∀ t : Fin M, ℓF.lin ⟨t.1 + 2, by omega⟩ = p_y t + q_y t := by
        intro t
        have ht := hF₀_11 (Pi.single t 1)
        rw [hF₀_expand, hconst_rel] at ht
        let zt := Sum.elim (![1, 1] : Fin 2 → ZMod 2) (Pi.single t 1) ∘ (finTwoAddEquiv M).symm
        have hz0 : zt idx0 = 1 := by
          change Sum.elim (![1, 1] : Fin 2 → ZMod 2)
            (Pi.single t (1 : ZMod 2) : Fin M → ZMod 2)
            ((finTwoAddEquiv M).symm ⟨0, by omega⟩) = 1
          rw [(finTwoAddEquiv M).symm_apply_eq.mpr (finTwoAddEquiv_inl_zero M).symm]; rfl
        have hz1 : zt idx1 = 1 := by
          change Sum.elim (![1, 1] : Fin 2 → ZMod 2)
            (Pi.single t (1 : ZMod 2) : Fin M → ZMod 2)
            ((finTwoAddEquiv M).symm ⟨1, by omega⟩) = 1
          rw [(finTwoAddEquiv M).symm_apply_eq.mpr (finTwoAddEquiv_inl_one M).symm]; rfl
        have hzk : ∀ s : Fin M,
            zt ⟨s.1 + 2, by omega⟩ = (Pi.single t (1 : ZMod 2) : Fin M → ZMod 2) s := by
          intro s
          change Sum.elim (![1, 1] : Fin 2 → ZMod 2)
            (Pi.single t (1 : ZMod 2) : Fin M → ZMod 2)
            ((finTwoAddEquiv M).symm ⟨s.1 + 2, by omega⟩) = _
          rw [(finTwoAddEquiv M).symm_apply_eq.mpr (finTwoAddEquiv_inr M s).symm]; rfl
        change α₀ + α₁ + γ₀₁ + α₀ * zt idx0 + α₁ * zt idx1 +
            (∑ s : Fin M, ℓF.lin ⟨s.1 + 2, by omega⟩ * zt ⟨s.1 + 2, by omega⟩) +
            γ₀₁ * (zt idx0 * zt idx1) +
            zt idx0 * (∑ s : Fin M, p_y s * zt ⟨s.1 + 2, by omega⟩) +
            zt idx1 * (∑ s : Fin M, q_y s * zt ⟨s.1 + 2, by omega⟩) = 0 at ht
        simp only [hz0, hz1, hzk, mul_one, one_mul, Pi.single_apply, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at ht
        have ha : α₀ + α₀ = 0 := zmod2_add_self _
        have hb : α₁ + α₁ = 0 := zmod2_add_self _
        have hc : γ₀₁ + γ₀₁ = 0 := zmod2_add_self _
        have ht' : ℓF.lin ⟨t.1 + 2, by omega⟩ + (p_y t + q_y t) = 0 := by
          calc
            ℓF.lin ⟨t.1 + 2, by omega⟩ + (p_y t + q_y t)
              = (ℓF.lin ⟨t.1 + 2, by omega⟩ + (p_y t + q_y t)) +
                  (α₀ + α₀) + (α₁ + α₁) + (γ₀₁ + γ₀₁) := by
                    rw [ha, hb, hc, add_zero, add_zero, add_zero]
            _ = α₀ + α₁ + γ₀₁ + α₀ + α₁ + ℓF.lin ⟨t.1 + 2, by omega⟩ + γ₀₁ + p_y t + q_y t := by
                  ring
            _ = 0 := ht
        have hadd0 : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
        exact hadd0 _ _ ht'
      have hF_Φ : ∀ z : Fin (M + 2) → ZMod 2,
          F (Φ.toFun z) =
            (1 + z idx0) * (α₀ + ∑ t : Fin M, p_y t * z ⟨t.1 + 2, by omega⟩) +
            (1 + z idx1) * (α₁ + ∑ t : Fin M, q_y t * z ⟨t.1 + 2, by omega⟩) +
            γ₀₁ * (1 + z idx0 * z idx1) := by
        intro z
        change F₀ z = _
        rw [hF₀_expand z, hconst_rel]
        have hsum_pq :
            (∑ t : Fin M, ℓF.lin ⟨t.1 + 2, by omega⟩ * z ⟨t.1 + 2, by omega⟩) =
            (∑ t : Fin M, p_y t * z ⟨t.1 + 2, by omega⟩) +
            (∑ t : Fin M, q_y t * z ⟨t.1 + 2, by omega⟩) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [hlin_rel t, add_mul]
        rw [hsum_pq]; ring
      have hrk_F₀ : (altMatrix F₀).rank = 4 := by
        dsimp [F₀]; rw [rank_altMatrix_comp_affEquiv Φ hF]; exact hrk_F
      let liftY (w : Fin M → ZMod 2) : Fin (M + 2) → ZMod 2 := fun p =>
        if hp : 2 ≤ p.1 then w ⟨p.1 - 2, by omega⟩ else 0
      have halt_F₀_decomp :
          altMatrix F₀ =
            wedgeForm (Pi.single idx0 1) (liftY p_y) +
            wedgeForm (Pi.single idx1 1) (liftY q_y) +
            γ₀₁ • wedgeForm (Pi.single idx0 1) (Pi.single idx1 1) := by
        let ℓx0 : AffineForm (Fin (M + 2)) := { const := 1, lin := Pi.single idx0 1 }
        let ℓx1 : AffineForm (Fin (M + 2)) := { const := 1, lin := Pi.single idx1 1 }
        let ℓpy : AffineForm (Fin (M + 2)) := { const := α₀, lin := liftY p_y }
        let ℓqy : AffineForm (Fin (M + 2)) := { const := α₁, lin := liftY q_y }
        have hlift_eval : ∀ (c : ZMod 2) (w : Fin M → ZMod 2) (z : Fin (M + 2) → ZMod 2),
            ({ const := c, lin := liftY w } : AffineForm (Fin (M + 2))).eval z =
              c + ∑ t : Fin M, w t * z ⟨t.1 + 2, by omega⟩ := by
          intro c w z
          unfold AffineForm.eval; dsimp [liftY]; congr 1
          rw [← Equiv.sum_comp (finTwoAddEquiv M)]
          simp only [Fintype.sum_sum_type, Fin.sum_univ_two, finTwoAddEquiv_inl_zero,
            finTwoAddEquiv_inl_one, finTwoAddEquiv_inr]
          have hn0 : ¬ (2 ≤ (0 : ℕ)) := by decide
          have hn1 : ¬ (2 ≤ (1 : ℕ)) := by decide
          simp only [hn0, hn1, ↓reduceDIte, zero_mul, add_zero, zero_add]
          refine Finset.sum_congr rfl fun t _ => ?_
          have ht2 : 2 ≤ t.1 + 2 := by omega
          simp only [ht2, ↓reduceDIte]
          have hsub : (⟨t.1 + 2 - 2, by omega⟩ : Fin M) = t := by ext; dsimp; omega
          rw [hsub]
        have hF₀_forms : F₀ =
            (fun z => ℓx0.eval z * ℓpy.eval z) +
            (fun z => ℓx1.eval z * ℓqy.eval z) +
            (fun z => γ₀₁ * (1 + (({ const := 0, lin := Pi.single idx0 1 } : AffineForm _).eval z *
              ({ const := 0, lin := Pi.single idx1 1 } : AffineForm _).eval z))) := by
          funext z
          change F (Φ.toFun z) = _
          rw [hF_Φ z]
          simp only [Pi.add_apply, ℓpy, ℓqy, hlift_eval]
          have hx0 : ℓx0.eval z = 1 + z idx0 := by simp [ℓx0, AffineForm.eval, Pi.single_apply]
          have hx1 : ℓx1.eval z = 1 + z idx1 := by simp [ℓx1, AffineForm.eval, Pi.single_apply]
          have h0 : ({ const := 0, lin := Pi.single idx0 1 } : AffineForm _).eval z = z idx0 := by
            simp [AffineForm.eval, Pi.single_apply]
          have h1 : ({ const := 0, lin := Pi.single idx1 1 } : AffineForm _).eval z = z idx1 := by
            simp [AffineForm.eval, Pi.single_apply]
          rw [hx0, hx1, h0, h1]
        rw [hF₀_forms, altMatrix_add, altMatrix_add, altMatrix_mul_affine, altMatrix_mul_affine,
          altMatrix_smul]
        congr 2
        have h1_plus :
            (fun z : Fin (M + 2) → ZMod 2 =>
              1 + (({ const := 0, lin := Pi.single idx0 1 } : AffineForm _).eval z *
                ({ const := 0, lin := Pi.single idx1 1 } : AffineForm _).eval z)) =
            (fun _ => 1) + (fun z =>
              ({ const := 0, lin := Pi.single idx0 1 } : AffineForm _).eval z *
              ({ const := 0, lin := Pi.single idx1 1 } : AffineForm _).eval z) := rfl
        rw [h1_plus, altMatrix_add, altMatrix_const, zero_add, altMatrix_mul_affine]
      have hp_ne : p_y ≠ 0 := by
        intro hp0
        have hly0 : liftY p_y = 0 := by funext p; simp [liftY, hp0]
        have hw0 : wedgeForm (Pi.single idx0 1) (liftY p_y) = 0 := by
          rw [hly0]; ext a b; simp [wedgeForm]
        have hrk_le : (altMatrix F₀).rank ≤ 2 := by
          rw [halt_F₀_decomp, hw0, zero_add]
          have hcomb :
              wedgeForm (Pi.single idx1 1) (liftY q_y) +
                γ₀₁ • wedgeForm (Pi.single idx0 1) (Pi.single idx1 1) =
              wedgeForm (Pi.single idx1 1) (liftY q_y + γ₀₁ • Pi.single idx0 1) := by
            ext a b
            rcases zmod2_eq_zero_or_one γ₀₁ with hγ | hγ
            · simp [hγ, wedgeForm]
            · simp [hγ, wedgeForm]; ring
          rw [hcomb]; exact rank_wedgeForm_le_two _ _
        omega
      have hq_ne : q_y ≠ 0 := by
        intro hq0
        have hly0 : liftY q_y = 0 := by funext p; simp [liftY, hq0]
        have hw0 : wedgeForm (Pi.single idx1 1) (liftY q_y) = 0 := by
          rw [hly0]; ext a b; simp [wedgeForm]
        have hrk_le : (altMatrix F₀).rank ≤ 2 := by
          rw [halt_F₀_decomp, hw0, add_zero]
          have hcomb :
              wedgeForm (Pi.single idx0 1) (liftY p_y) +
                γ₀₁ • wedgeForm (Pi.single idx0 1) (Pi.single idx1 1) =
              wedgeForm (Pi.single idx0 1) (liftY p_y + γ₀₁ • Pi.single idx1 1) := by
            ext a b
            rcases zmod2_eq_zero_or_one γ₀₁ with hγ | hγ
            · simp [hγ, wedgeForm]
            · simp [hγ, wedgeForm]; ring
          rw [hcomb]; exact rank_wedgeForm_le_two _ _
        omega
      have hpq_ne : p_y ≠ q_y := by
        intro hpq
        have hcomb :
            wedgeForm (Pi.single idx0 1) (liftY p_y) +
              wedgeForm (Pi.single idx1 1) (liftY q_y) +
              γ₀₁ • wedgeForm (Pi.single idx0 1) (Pi.single idx1 1) =
            wedgeForm (Pi.single idx0 1 + Pi.single idx1 1) (liftY p_y) +
              γ₀₁ • wedgeForm (Pi.single idx0 1) (Pi.single idx1 1) := by
          rw [← hpq]; ext a b; simp [wedgeForm]; ring
        have hrk_le3 : (altMatrix F₀).rank ≤ 3 := by
          rw [halt_F₀_decomp, hcomb,
            wedgeForm_eq_vecMulVec_add (Pi.single idx0 1 + Pi.single idx1 1) (liftY p_y)]
          let M3 := (Matrix.vecMulVec (Pi.single idx0 1 + Pi.single idx1 1) (liftY p_y) +
              Matrix.vecMulVec (liftY p_y) (Pi.single idx0 1 + Pi.single idx1 1)) +
              γ₀₁ • wedgeForm (Pi.single idx0 1) (Pi.single idx1 1)
          change M3.rank ≤ 3
          rw [Matrix.rank]
          let spanMap3 : (Fin 3 → ZMod 2) →ₗ[ZMod 2] (Fin (M + 2) → ZMod 2) :=
            { toFun := fun c =>
                c 0 • Pi.single idx0 1 + c 1 • Pi.single idx1 1 + c 2 • liftY p_y
              map_add' := fun c₁ c₂ => by
                simp only [Pi.add_apply, add_smul]
                abel
              map_smul' := fun r c => by
                simp only [Pi.smul_apply, smul_add, smul_smul, RingHom.id_apply, smul_eq_mul] }
          have hsub : LinearMap.range M3.mulVecLin ≤ LinearMap.range spanMap3 := by
            rintro _ ⟨v, rfl⟩
            refine ⟨![(∑ j, liftY p_y j * v j) + γ₀₁ * v idx1,
                      (∑ j, liftY p_y j * v j) + γ₀₁ * v idx0,
                      v idx0 + v idx1], ?_⟩
            dsimp [spanMap3]
            funext a
            change (((∑ j, liftY p_y j * v j) + γ₀₁ * v idx1) *
                (Pi.single idx0 (1 : ZMod 2) : Fin (M + 2) → ZMod 2) a +
              ((∑ j, liftY p_y j * v j) + γ₀₁ * v idx0) *
                (Pi.single idx1 (1 : ZMod 2) : Fin (M + 2) → ZMod 2) a) +
              (v idx0 + v idx1) * liftY p_y a = M3.mulVec v a
            simp only [M3, Matrix.mulVec, dotProduct, Matrix.add_apply,
              Matrix.vecMulVec_apply, Matrix.smul_apply, wedgeForm, Pi.add_apply,
              smul_eq_mul]
            simp only [add_mul, mul_add, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
            have hs0 : (∑ j : Fin (M + 2),
                (Pi.single idx0 (1 : ZMod 2) : Fin (M + 2) → ZMod 2) j * v j) = v idx0 := by
              rw [Fintype.sum_eq_single idx0]
              · simp
              · intro j hj; rw [Pi.single_eq_of_ne hj, zero_mul]
            have hs1 : (∑ j : Fin (M + 2),
                (Pi.single idx1 (1 : ZMod 2) : Fin (M + 2) → ZMod 2) j * v j) = v idx1 := by
              rw [Fintype.sum_eq_single idx1]
              · simp
              · intro j hj; rw [Pi.single_eq_of_ne hj, zero_mul]
            rw [hs0, hs1]; ring
          calc
            Module.finrank (ZMod 2) (LinearMap.range M3.mulVecLin)
              ≤ Module.finrank (ZMod 2) (LinearMap.range spanMap3) :=
                Submodule.finrank_mono hsub
            _ ≤ Module.finrank (ZMod 2) (Fin 3 → ZMod 2) :=
                LinearMap.finrank_range_le spanMap3
            _ = 3 := by simp
        omega
      exact ⟨M, Φ, α₀, α₁, γ₀₁, p_y, q_y, hp_ne, hq_ne, hpq_ne, fun z => ⟨hk_Φ z, hF_Φ z⟩⟩

/-! ## Universal Degree-2 Product Extraction & Wire-Flag Equivalence (`Lemma 3AR.1b`) -/

/-- Universal Degree-2 Product Extraction (`Lemma 3AR.1b(1)`): for any `u, v ∈ RM(2, I)` whose
product `u * v` lies in `RM(2, I)`, `altMatrix (u * v)` is an `𝔽₂`-linear combination of
`altMatrix u`, `altMatrix v`, and a single rank-`≤ 2` wedge `wedgeForm a b`. -/
theorem degree_two_product_extraction_explicit {I : Type} [Fintype I] [DecidableEq I]
    {u v : (I → ZMod 2) → ZMod 2}
    (hu : IsQuadraticFn u) (hv : IsQuadraticFn v)
    (huv : IsQuadraticFn (fun x => u x * v x)) :
    ∃ (α β : ZMod 2) (a b : I → ZMod 2),
      altMatrix (fun x => u x * v x) =
        α • altMatrix u + β • altMatrix v + wedgeForm a b := by
  let P : (I → ZMod 2) → ZMod 2 := fun x => u x * v x
  by_cases hP0 : P = 0
  · refine ⟨0, 0, 0, 0, ?_⟩
    change altMatrix P = _
    rw [hP0, altMatrix_zero]
    ext i j; simp [wedgeForm]
  · let ubar : (I → ZMod 2) → ZMod 2 := (fun _ => 1) + u
    by_cases hubar0 : ubar = 0
    · have hu1 : ∀ x, u x = 1 := by
        intro x
        have hx : 1 + u x = 0 := congrFun hubar0 x
        have hadd0 : ∀ a b : ZMod 2, a + b = 0 → b = a := by decide
        exact hadd0 1 (u x) hx
      have hPv : P = v := by funext x; dsimp [P]; rw [hu1 x, one_mul]
      refine ⟨0, 1, 0, 0, ?_⟩
      change altMatrix P = _
      rw [hPv]
      ext i j; simp [wedgeForm]
    · have hubar_quad : IsQuadraticFn ubar := isQuadraticFn_add (isQuadraticFn_const 1) hu
      have hubar_alt : altMatrix ubar = altMatrix u := by
        dsimp [ubar]; rw [altMatrix_add, altMatrix_const, zero_add]
      have hdisj : ∀ x, ubar x * P x = 0 := by
        intro x
        dsimp [ubar, P]
        have hu2 : u x * u x = u x := zmod2_mul_self (u x)
        have hu_cancel : u x + u x = 0 := zmod2_add_self (u x)
        calc
          (1 + u x) * (u x * v x) = (u x + u x * u x) * v x := by ring
          _ = (u x + u x) * v x := by rw [hu2]
          _ = 0 := by rw [hu_cancel, zero_mul]
      rcases disjoint_support_rm2_classification hubar_quad huv hubar0 hP0 hdisj with
        ⟨a, b, hab⟩ | ⟨a, b, hab⟩ | ⟨_, _, _, M, Φ, _, _, _, _, _, _, _, _, hΦ⟩
      · refine ⟨0, 0, a, b, ?_⟩
        change altMatrix P = _
        rw [hab]; simp
      · refine ⟨1, 0, a, b, ?_⟩
        change altMatrix P = _
        rw [hab, hubar_alt]; simp
      · let D : (I → ZMod 2) → ZMod 2 := v + P
        have hD_quad : IsQuadraticFn D := isQuadraticFn_add hv huv
        let D₀ : (Fin (M + 2) → ZMod 2) → ZMod 2 := D ∘ Φ.toFun
        have hD₀_quad : IsQuadraticFn D₀ := isQuadraticFn_comp_affEquiv Φ hD_quad
        have hD₀_vanish : ∀ z : Fin (M + 2) → ZMod 2,
            z ⟨0, by omega⟩ * z ⟨1, by omega⟩ = 0 → D₀ z = 0 := by
          intro z hz01
          dsimp [D₀, D, P]
          have hub : ubar (Φ.toFun z) = 0 := (hΦ z).1.trans hz01
          have hu1 : u (Φ.toFun z) = 1 := by
            dsimp [ubar] at hub
            have hadd0 : ∀ a b : ZMod 2, a + b = 0 → b = a := by decide
            exact hadd0 1 _ hub
          rw [hu1, one_mul, zmod2_add_self]
        let idx0 : Fin (M + 2) := ⟨0, by omega⟩
        let idx1 : Fin (M + 2) := ⟨1, by omega⟩
        have hD₀_0 : D₀ 0 = 0 := hD₀_vanish 0 (by simp)
        have hD₀_single : ∀ p : Fin (M + 2), D₀ (Pi.single p 1) = 0 := by
          intro p
          apply hD₀_vanish
          by_cases hp0 : p = idx0
          · subst hp0
            have h1 : (Pi.single idx0 (1 : ZMod 2) : Fin (M + 2) → ZMod 2) ⟨1, by omega⟩ = 0 :=
              Pi.single_eq_of_ne (fin_idx1_ne_idx0 M) 1
            rw [h1, mul_zero]
          · have h0 : (Pi.single p (1 : ZMod 2) : Fin (M + 2) → ZMod 2) ⟨0, by omega⟩ = 0 :=
              Pi.single_eq_of_ne (Ne.symm hp0) 1
            rw [h0, zero_mul]
        have halt_D₀ : altMatrix D₀ =
            (altMatrix D₀ idx0 idx1) • altMatrix (ubar ∘ Φ.toFun) := by
          have hubar_Φ_alt : altMatrix (ubar ∘ Φ.toFun) =
              wedgeForm (Pi.single idx0 1) (Pi.single idx1 1) := by
            let ℓ0 : AffineForm (Fin (M + 2)) := { const := 0, lin := Pi.single idx0 1 }
            let ℓ1 : AffineForm (Fin (M + 2)) := { const := 0, lin := Pi.single idx1 1 }
            have hEq : ubar ∘ Φ.toFun = fun z => ℓ0.eval z * ℓ1.eval z := by
              funext z; dsimp only [Function.comp_apply]; rw [(hΦ z).1]
              have h0z : ℓ0.eval z = z idx0 := by
                unfold AffineForm.eval
                rw [zero_add, Fintype.sum_eq_single idx0]
                · simp [ℓ0]
                · intro i hi; simp [ℓ0, hi]
              have h1z : ℓ1.eval z = z idx1 := by
                unfold AffineForm.eval
                rw [zero_add, Fintype.sum_eq_single idx1]
                · simp [ℓ1]
                · intro i hi; simp [ℓ1, hi]
              rw [h0z, h1z]
            rw [hEq, altMatrix_mul_affine]
          rw [hubar_Φ_alt]
          have h01 : idx0 ≠ idx1 := fin_idx0_ne_idx1 M
          have h10 : idx1 ≠ idx0 := fin_idx1_ne_idx0 M
          ext p q
          by_cases hpq : p = q
          · subst hpq
            simp only [altMatrix_diag_zero, Matrix.smul_apply, wedgeForm, smul_eq_mul]
            rw [mul_comm ((Pi.single idx1 (1 : ZMod 2) : Fin (M + 2) → ZMod 2) p),
              zmod2_add_self, mul_zero]
          · by_cases hset : (p = idx0 ∧ q = idx1) ∨ (p = idx1 ∧ q = idx0)
            · rcases hset with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · simp only [Matrix.smul_apply, wedgeForm, smul_eq_mul,
                  Pi.single_eq_same, Pi.single_eq_of_ne h10]
                ring
              · rw [altMatrix_symm]
                simp only [Matrix.smul_apply, wedgeForm, smul_eq_mul,
                  Pi.single_eq_same, Pi.single_eq_of_ne h01, Pi.single_eq_of_ne h10]
                ring
            · let vpq : Fin (M + 2) → ZMod 2 := Pi.single p 1 + Pi.single q 1
              have hprod0 : vpq ⟨0, by omega⟩ * vpq ⟨1, by omega⟩ = 0 := by
                change vpq idx0 * vpq idx1 = 0
                dsimp [vpq]
                by_cases hp0 : p = idx0
                · have hq1 : q ≠ idx1 := fun hq1 => hset (Or.inl ⟨hp0, hq1⟩)
                  subst hp0
                  rw [Pi.single_eq_of_ne h10, Pi.single_eq_of_ne hq1.symm, add_zero, mul_zero]
                · by_cases hq0 : q = idx0
                  · have hp1 : p ≠ idx1 := fun hp1 => hset (Or.inr ⟨hp1, hq0⟩)
                    subst hq0
                    rw [Pi.single_eq_of_ne hp1.symm, Pi.single_eq_of_ne h10, add_zero, mul_zero]
                  · rw [Pi.single_eq_of_ne (Ne.symm hp0), Pi.single_eq_of_ne (Ne.symm hq0),
                      add_zero, zero_mul]
              have hlhs : altMatrix D₀ p q = 0 := by
                have hv0 : D₀ (Pi.single p 1 + Pi.single q 1) = 0 := hD₀_vanish vpq hprod0
                unfold altMatrix secondDiff
                simp only [zero_add, hv0, hD₀_single, hD₀_0, add_zero]
              have hrhs : wedgeForm (Pi.single idx0 1) (Pi.single idx1 1) p q = 0 := by
                unfold wedgeForm
                by_cases hp0 : p = idx0
                · have hq1 : q ≠ idx1 := fun hq1 => hset (Or.inl ⟨hp0, hq1⟩)
                  subst hp0
                  rw [Pi.single_eq_same, Pi.single_eq_of_ne hq1, Pi.single_eq_of_ne h01]
                  ring
                · by_cases hp1 : p = idx1
                  · have hq0 : q ≠ idx0 := fun hq0 => hset (Or.inr ⟨hp1, hq0⟩)
                    subst hp1
                    rw [Pi.single_eq_of_ne h10, Pi.single_eq_of_ne hq0]
                    ring
                  · rw [Pi.single_eq_of_ne hp0, Pi.single_eq_of_ne hp1]
                    ring
              rw [hlhs, Matrix.smul_apply, hrhs, smul_eq_mul, mul_zero]
        let γ := altMatrix D₀ idx0 idx1
        have halt_D : altMatrix D = γ • altMatrix u := by
          have hrestD : D₀ ∘ Φ.symm.toFun = D := by funext x; simp [D₀]
          have hrestU : (ubar ∘ Φ.toFun) ∘ Φ.symm.toFun = ubar := by funext x; simp
          rw [← hubar_alt, ← hrestD, ← hrestU,
            altMatrix_comp_affEquiv Φ.symm hD₀_quad,
            altMatrix_comp_affEquiv Φ.symm (isQuadraticFn_comp_affEquiv Φ hubar_quad),
            halt_D₀]
          dsimp only [γ]
          simp [Matrix.mul_smul, Matrix.smul_mul]
        refine ⟨γ, 1, 0, 0, ?_⟩
        change altMatrix P = _
        dsimp [D] at halt_D
        rw [altMatrix_add] at halt_D
        ext i j
        have hij := congrFun (congrFun halt_D i) j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij
        simp only [Matrix.add_apply, Matrix.smul_apply, one_smul, smul_eq_mul, wedgeForm,
          Pi.zero_apply, mul_zero, add_zero]
        have hv_self : altMatrix v i j + altMatrix v i j = 0 := zmod2_add_self _
        calc
          altMatrix P i j = (altMatrix v i j + altMatrix v i j) + altMatrix P i j := by
            rw [hv_self, zero_add]
          _ = (altMatrix v i j + altMatrix P i j) + altMatrix v i j := by ring
          _ = γ * altMatrix u i j + altMatrix v i j := by rw [hij]

lemma wireComb_eval_altMatrix_eq_sum {I : Type} [Fintype I] [DecidableEq I] {k : ℕ}
    (w : WireComb I k) (G : Fin k → (I → ZMod 2) → ZMod 2)
    (hG_quad : ∀ j : Fin k, IsQuadraticFn (G j)) :
    IsQuadraticFn (fun x => w.eval x (fun j => G j x)) ∧
      altMatrix (fun x => w.eval x (fun j => G j x)) =
        ∑ j : Fin k, w.gateCoeff j • altMatrix (G j) := by
  let ℓw : AffineForm I := { const := w.const, lin := w.inCoeff }
  have hEq : (fun x => w.eval x (fun j => G j x)) =
      ℓw.eval + (fun x => ∑ j : Fin k, w.gateCoeff j * G j x) := by
    funext x; rfl
  rw [hEq]
  refine ⟨isQuadraticFn_add ℓw.isQuadraticFn ?_, ?_⟩
  · exact isQuadraticFn_sum Finset.univ _ fun j _ =>
      isQuadraticFn_smul (w.gateCoeff j) (hG_quad j)
  · rw [altMatrix_add, ℓw.altMatrix_eq_zero, zero_add, altMatrix_sum]
    refine Finset.sum_congr rfl fun j _ => altMatrix_smul (w.gateCoeff j) (G j)

/-- Wire-Flag Equivalence (`Lemma 3AR.1b(2)`): any `s`-gate `{∧, ⊕, 1}`-DAG circuit whose `AND`
gates all compute functions in `RM(2)` is functionally equivalent to an `s`-gate quadratic
(`ΣΠΣ`) circuit. -/
theorem wire_flag_quadratic_circuit {I O : Type} [Fintype I] [DecidableEq I]
    (C : XorAndCircuit I O)
    (hGates : ∀ r : Fin C.numGates, IsQuadraticFn (fun x => C.gateVal x r)) :
    ∃ C' : XorAndCircuit I O,
      C'.IsQuadratic ∧ C'.numGates = C.numGates ∧
      ∀ (x : I → ZMod 2) (o : O), C'.eval x o = C.eval x o := by
  classical
  have hPrefix : ∀ k : ℕ, (hk : k ≤ C.numGates) →
      ∃ (a b : Fin k → I → ZMod 2),
        ∀ r : Fin k,
          ∃ c : Fin k → ZMod 2,
            altMatrix (fun x => C.gateVal x ⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩) =
              ∑ j : Fin k, c j • wedgeForm (a j) (b j) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨Fin.elim0, Fin.elim0, fun r => Fin.elim0 r⟩
    | succ k ih =>
      intro hk
      rcases ih (Nat.le_of_succ_le hk) with ⟨a₀, b₀, hcomb₀⟩
      choose cMat hcMat using hcomb₀
      let rk : Fin C.numGates := ⟨k, hk⟩
      let G₀ : Fin k → (I → ZMod 2) → ZMod 2 := fun j x =>
        C.gateVal x ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_succ_le hk)⟩
      have hG₀_quad : ∀ j : Fin k, IsQuadraticFn (G₀ j) := fun j =>
        hGates ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_succ_le hk)⟩
      have hL := wireComb_eval_altMatrix_eq_sum (C.leftIn rk) G₀ hG₀_quad
      have hR := wireComb_eval_altMatrix_eq_sum (C.rightIn rk) G₀ hG₀_quad
      have hprod_eq :
          (fun x => C.gateVal x rk) =
            fun x => (C.leftIn rk).eval x (fun j => G₀ j x) *
              (C.rightIn rk).eval x (fun j => G₀ j x) := by
        funext x; exact C.gateVal_eq x rk
      have hprod_quad :
          IsQuadraticFn (fun x => (C.leftIn rk).eval x (fun j => G₀ j x) *
            (C.rightIn rk).eval x (fun j => G₀ j x)) := by
        rw [← hprod_eq]; exact hGates rk
      rcases degree_two_product_extraction_explicit hL.1 hR.1 hprod_quad with
        ⟨α, β, ak, bk, hprod_alt⟩
      let a' : Fin (k + 1) → I → ZMod 2 := Fin.snoc a₀ ak
      let b' : Fin (k + 1) → I → ZMod 2 := Fin.snoc b₀ bk
      refine ⟨a', b', fun r => ?_⟩
      refine Fin.lastCases ?_ ?_ r
      · -- New gate `k`: combine `α • altMatrix L + β • altMatrix R + wedgeForm ak bk`
        let ck : Fin k → ZMod 2 := fun t =>
          ∑ j : Fin k, (α * (C.leftIn rk).gateCoeff j + β * (C.rightIn rk).gateCoeff j) * cMat j t
        refine ⟨Fin.snoc ck 1, ?_⟩
        change altMatrix (fun x => C.gateVal x rk) = _
        rw [hprod_eq, hprod_alt, hL.2, hR.2, Fin.sum_univ_castSucc]
        simp only [a', b', Fin.snoc_castSucc, Fin.snoc_last, one_smul]
        congr 1
        dsimp only [G₀]
        simp_rw [hcMat]
        ext p q
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, ck]
        have hl : (α * ∑ j : Fin k, (C.leftIn rk).gateCoeff j *
            ∑ t : Fin k, cMat j t * wedgeForm (a₀ t) (b₀ t) p q) +
            (β * ∑ j : Fin k, (C.rightIn rk).gateCoeff j *
            ∑ t : Fin k, cMat j t * wedgeForm (a₀ t) (b₀ t) p q) =
            ∑ j : Fin k, ∑ t : Fin k,
              (α * (C.leftIn rk).gateCoeff j + β * (C.rightIn rk).gateCoeff j) *
                cMat j t * wedgeForm (a₀ t) (b₀ t) p q := by
          simp_rw [Finset.mul_sum]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t _ => by ring
        rw [hl, Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_mul]
      · -- Old gate `r₀ < k`: pad `cMat r₀` with `0` at `Fin.last k`
        intro r₀
        refine ⟨Fin.snoc (cMat r₀) 0, ?_⟩
        rw [Fin.sum_univ_castSucc]
        simp only [a', b', Fin.snoc_castSucc, Fin.snoc_last, zero_smul, add_zero]
        exact hcMat r₀
  rcases hPrefix C.numGates le_rfl with ⟨a, b, hcomb_all⟩
  choose cGate hcGate using hcomb_all
  have hout := fun o : O =>
    wireComb_eval_altMatrix_eq_sum (C.outComb o) (fun j x => C.gateVal x j) hGates
  let γOut (o : O) (t : Fin C.numGates) : ZMod 2 :=
    ∑ j : Fin C.numGates, (C.outComb o).gateCoeff j * cGate j t
  have hout_alt : ∀ o : O,
      altMatrix (fun x => C.eval x o) =
        ∑ t : Fin C.numGates, γOut o t • wedgeForm (a t) (b t) := by
    intro o
    change altMatrix (fun x => (C.outComb o).eval x (fun j => C.gateVal x j)) = _
    rw [(hout o).2]
    simp_rw [hcGate, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    dsimp [γOut]
    rw [Finset.sum_smul]
  -- Define the `C.numGates`-gate quadratic circuit `C'` whose `t`-th gate multiplies `a t · x` and `b t · x`!
  let gQuad (t : Fin C.numGates) (x : I → ZMod 2) : ZMod 2 :=
    (∑ i : I, a t i * x i) * (∑ i : I, b t i * x i)
  have hgQuad_isQ : ∀ t, IsQuadraticFn (gQuad t) := by
    intro t
    let ℓa : AffineForm I := { const := 0, lin := a t }
    let ℓb : AffineForm I := { const := 0, lin := b t }
    have hEq : gQuad t = fun x => ℓa.eval x * ℓb.eval x := by
      funext x; simp [gQuad, ℓa, ℓb, AffineForm.eval]
    rw [hEq]; exact isQuadraticFn_mul_affine ℓa ℓb
  have hgQuad_alt : ∀ t, altMatrix (gQuad t) = wedgeForm (a t) (b t) := by
    intro t
    let ℓa : AffineForm I := { const := 0, lin := a t }
    let ℓb : AffineForm I := { const := 0, lin := b t }
    have hEq : gQuad t = fun x => ℓa.eval x * ℓb.eval x := by
      funext x; simp [gQuad, ℓa, ℓb, AffineForm.eval]
    rw [hEq]; exact altMatrix_mul_affine ℓa ℓb
  let diffOut (o : O) (x : I → ZMod 2) : ZMod 2 :=
    C.eval x o + ∑ t : Fin C.numGates, γOut o t * gQuad t x
  have hdiff_aff : ∀ o : O,
      ∀ x : I → ZMod 2,
        diffOut o x = diffOut o 0 + ∑ i : I, (diffOut o (Pi.single i 1) + diffOut o 0) * x i := by
    intro o
    have hq : IsQuadraticFn (diffOut o) :=
      isQuadraticFn_add (hout o).1
        (isQuadraticFn_sum Finset.univ _ fun t _ => isQuadraticFn_smul (γOut o t) (hgQuad_isQ t))
    have hm : altMatrix (diffOut o) = 0 := by
      change altMatrix ((fun x => C.eval x o) +
        (fun x => ∑ t : Fin C.numGates, γOut o t * gQuad t x)) = 0
      rw [altMatrix_add, hout_alt o, altMatrix_sum]
      have hsum_eq :
          (∑ t : Fin C.numGates, altMatrix (fun x => γOut o t * gQuad t x)) =
          ∑ t : Fin C.numGates, γOut o t • wedgeForm (a t) (b t) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [altMatrix_smul, hgQuad_alt]
      rw [hsum_eq]
      ext i j; exact zmod2_add_self _
    exact eq_affineForm_of_altMatrix_eq_zero hq hm
  let C' : XorAndCircuit I O :=
    { numGates := C.numGates
      leftIn := fun t => { const := 0, inCoeff := a t, gateCoeff := fun _ => 0 }
      rightIn := fun t => { const := 0, inCoeff := b t, gateCoeff := fun _ => 0 }
      outComb := fun o =>
        { const := diffOut o 0
          inCoeff := fun i => diffOut o (Pi.single i 1) + diffOut o 0
          gateCoeff := γOut o } }
  have hC'_quad : C'.IsQuadratic := fun _ _ => ⟨rfl, rfl⟩
  have hC'_gateVal : ∀ (x : I → ZMod 2) (t : Fin C.numGates), C'.gateVal x t = gQuad t x := by
    intro x t
    have ht' : t.1 < C'.numGates := t.2
    change C'.gateVal x ⟨t.1, ht'⟩ = gQuad t x
    rw [C'.gateVal_eq]
    dsimp [C', WireComb.eval, gQuad]
    simp
  refine ⟨C', hC'_quad, rfl, fun x o => ?_⟩
  unfold XorAndCircuit.eval
  have hgv : C'.gateVal x = fun t => gQuad t x := funext (hC'_gateVal x)
  change (C'.outComb o).eval x (C'.gateVal x) = C.eval x o
  rw [hgv]
  dsimp [C', WireComb.eval]
  rw [← hdiff_aff o x]
  dsimp [diffOut]
  set S := ∑ t : Fin C.numGates, γOut o t * gQuad t x
  have hS : S + S = 0 := zmod2_add_self S
  calc
    (C.eval x o + S) + S = C.eval x o + (S + S) := by ring
    _ = C.eval x o := by rw [hS, add_zero]

end TruthMines.Results.ReedMullerDefectPersistence
