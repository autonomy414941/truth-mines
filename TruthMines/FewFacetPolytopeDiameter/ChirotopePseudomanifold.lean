import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Finset.Sort
import Mathlib.Basic.Real.Basic

/-!
# Uniform Chirotopes, Real Point Configurations, and the Pseudomanifold Ridge Theorem

For a simplicial `d`-polytope (`d = m + 1`) on `n` vertices in general position in `ℝ^{m+1}`,
Bremner–Schewe (`arXiv:0809.0915`), Bremner–Deza–Hua–Schewe (`arXiv:0911.4982`), and the
`cake_lpr` refutations in `experiments/diameter-six-polytopes-thirteen-facets/` encode the
existence of a geodesic facet path as a propositional formula over a rank-`(m + 2)` uniform
chirotope together with pseudomanifold ridge clauses.

This module establishes the dimension-general algebraic and geometric foundation of that encoding
in Lean 4:

1. **Three-term Grassmann–Plücker determinant identity (`three_term_det_identity`)**:
   Over *any* commutative ring `R` and in *any* dimension `d = m + 1`, for any `m` shared rows
   `S : Fin m → (Fin (m + 2) → R)` and any four rows `a, b, c, e`,
   `det(S,a,b) det(S,c,e) - det(S,a,c) det(S,b,e) + det(S,a,e) det(S,b,c) = 0`,
   proved without division or case splits via Cramer's identity `Bᵀ *ᵥ cramer Bᵀ c = det B • c`.
2. **Universal Chirotope Pseudomanifold Ridge Theorem (`no_three_facets_share_ridge`,
   `ridge_in_second_facet`, `ridge_unique_other_facet`)**:
   Purely from the alternating and three-term Grassmann–Plücker axioms of any `UniformChirotope m n`
   (`m + 2 ≤ n`), every `m`-element ridge of every facet lies in **a unique second facet**
   (at most two by determinant antisymmetry, and at least two via the strict tournament order
   induced by three-term Grassmann–Plücker on the complement of the facet). Consequently, the
   `ridges` clauses in `encode_path.py` hold in *every* uniform chirotope and add zero geometric
   assumptions beyond the base chirotope axioms.
3. **Real general-position point configurations (`chirotopeOfPoints`,
   `exists_strict_supporting_hyperplane_iff_isFacet`)**:
   Every general-position point set `p : Fin n → (Fin (m + 1) → ℝ)` induces a valid
   `UniformChirotope m n`, and its chirotope facets (`m + 2 ≤ n`) are *exactly* the
   `(m + 1)`-subsets spanning strict supporting hyperplanes of `p`.
-/

set_option autoImplicit false

namespace TruthMines.FewFacetPolytopeDiameter

/-- Append two trailing elements `x, y` to an `m`-tuple `S : Fin m → α`. -/
def append2 {m : ℕ} {α : Type*} (S : Fin m → α) (x y : α) : Fin (m + 2) → α :=
  Fin.snoc (Fin.snoc S x) y

@[simp]
lemma append2_castSucc_castSucc {m : ℕ} {α : Type*} (S : Fin m → α) (x y : α) (i : Fin m) :
    append2 S x y i.castSucc.castSucc = S i := by
  simp [append2]

@[simp]
lemma append2_castSucc_last {m : ℕ} {α : Type*} (S : Fin m → α) (x y : α) :
    append2 S x y (Fin.last m).castSucc = x := by
  simp [append2]

@[simp]
lemma append2_last {m : ℕ} {α : Type*} (S : Fin m → α) (x y : α) :
    append2 S x y (Fin.last (m + 1)) = y := by
  simp [append2]

/-- Swapping the last two indices `(Fin.last m).castSucc` and `Fin.last (m + 1)` exchanges the
two trailing arguments of `append2 S x y`. -/
lemma append2_comp_swap {m : ℕ} {α : Type*} (S : Fin m → α) (x y : α) :
    append2 S x y ∘ Equiv.swap (Fin.last m).castSucc (Fin.last (m + 1)) = append2 S y x := by
  ext k
  refine Fin.lastCases ?_ (fun j => ?_) k
  · simp [Equiv.swap_apply_right]
  · refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [Equiv.swap_apply_left]
    · have h1 : i.castSucc.castSucc ≠ (Fin.last m).castSucc :=
        Fin.castSucc_inj.not.mpr (Fin.castSucc_ne_last i)
      have h2 : i.castSucc.castSucc ≠ Fin.last (m + 1) := Fin.castSucc_ne_last _
      simp [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-! ## Arbitrary-dimension three-term Grassmann–Plücker determinant identity -/

lemma det_append2_swap {m : ℕ} {R : Type*} [CommRing R]
    (S : Fin m → (Fin (m + 2) → R)) (x y : Fin (m + 2) → R) :
    (Matrix.of (append2 S y x)).det = -(Matrix.of (append2 S x y)).det := by
  have hsub : Matrix.of (append2 S y x) =
      (Matrix.of (append2 S x y)).submatrix
        (Equiv.swap (Fin.last m).castSucc (Fin.last (m + 1))) id := by
    ext i j
    change append2 S y x i j =
      append2 S x y (Equiv.swap (Fin.last m).castSucc (Fin.last (m + 1)) i) j
    rw [← Function.comp_apply (f := append2 S x y), append2_comp_swap]
  rw [hsub, Matrix.det_permute]
  have hne : (Fin.last m).castSucc ≠ Fin.last (m + 1) := Fin.castSucc_ne_last _
  rw [Equiv.Perm.sign_swap hne]
  simp

private lemma det_append2_row_dup {m : ℕ} {R : Type*} [CommRing R]
    (S : Fin m → (Fin (m + 2) → R)) (i : Fin m) (y : Fin (m + 2) → R) :
    (Matrix.of (append2 S (S i) y)).det = 0 := by
  refine Matrix.det_zero_of_row_eq (i := i.castSucc.castSucc) (j := (Fin.last m).castSucc) ?_ ?_
  · exact Fin.castSucc_inj.not.mpr (Fin.castSucc_ne_last i)
  · ext k; simp [append2]

private lemma matrix_append2_updateRow_penultimate {m : ℕ} {R : Type*}
    (S : Fin m → (Fin (m + 2) → R)) (u w y : Fin (m + 2) → R) :
    (Matrix.of (append2 S u y)).updateRow (Fin.last m).castSucc w = Matrix.of (append2 S w y) := by
  ext k j
  refine Fin.lastCases ?_ (fun r => ?_) k
  · rw [Matrix.updateRow_ne (Fin.castSucc_ne_last (Fin.last m)).symm]
    simp
  · refine Fin.lastCases ?_ (fun i => ?_) r
    · rw [Matrix.updateRow_self]
      simp
    · rw [Matrix.updateRow_ne (Fin.castSucc_inj.not.mpr (Fin.castSucc_ne_last i))]
      simp

private lemma det_append2_linear_left {m : ℕ} {R : Type*} [CommRing R]
    (S : Fin m → (Fin (m + 2) → R)) (u v y : Fin (m + 2) → R) :
    (Matrix.of (append2 S (u + v) y)).det =
      (Matrix.of (append2 S u y)).det + (Matrix.of (append2 S v y)).det := by
  rw [← matrix_append2_updateRow_penultimate S 0 (u + v) y,
    ← matrix_append2_updateRow_penultimate S 0 u y,
    ← matrix_append2_updateRow_penultimate S 0 v y,
    Matrix.det_updateRow_add]

private lemma det_append2_smul_left {m : ℕ} {R : Type*} [CommRing R]
    (S : Fin m → (Fin (m + 2) → R)) (s : R) (u y : Fin (m + 2) → R) :
    (Matrix.of (append2 S (s • u) y)).det = s * (Matrix.of (append2 S u y)).det := by
  rw [← matrix_append2_updateRow_penultimate S 0 (s • u) y,
    ← matrix_append2_updateRow_penultimate S 0 u y,
    Matrix.det_updateRow_smul]

private lemma det_append2_sum_left {m : ℕ} {R : Type*} [CommRing R] {ι : Type*}
    (S : Fin m → (Fin (m + 2) → R)) (s : Finset ι) (f : ι → Fin (m + 2) → R)
    (y : Fin (m + 2) → R) :
    (Matrix.of (append2 S (∑ i ∈ s, f i) y)).det =
      ∑ i ∈ s, (Matrix.of (append2 S (f i) y)).det := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using det_append2_smul_left S 0 0 y
  | @insert a t hat ih =>
      rw [Finset.sum_insert hat, det_append2_linear_left, ih, Finset.sum_insert hat]

/-- **Three-term Grassmann–Plücker determinant identity** in arbitrary dimension `d = m + 1`
over any commutative ring `R`. -/
theorem three_term_det_identity {m : ℕ} {R : Type*} [CommRing R]
    (S : Fin m → (Fin (m + 2) → R)) (a b c e : Fin (m + 2) → R) :
    (Matrix.of (append2 S a b)).det * (Matrix.of (append2 S c e)).det -
      (Matrix.of (append2 S a c)).det * (Matrix.of (append2 S b e)).det +
      (Matrix.of (append2 S a e)).det * (Matrix.of (append2 S b c)).det = 0 := by
  let B : Matrix (Fin (m + 2)) (Fin (m + 2)) R := Matrix.of (append2 S a b)
  let lam : Fin (m + 2) → R := B.transpose.cramer c
  have hcram : (∑ k : Fin (m + 2), lam k • append2 S a b k) = B.det • c := by
    ext j
    have h := congr_fun (Matrix.mulVec_cramer B.transpose c) j
    rw [Matrix.det_transpose] at h
    simpa [B, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using h
  have hlhs : (Matrix.of (append2 S (B.det • c) e)).det =
      B.det * (Matrix.of (append2 S c e)).det := det_append2_smul_left S B.det c e
  rw [← hcram, det_append2_sum_left] at hlhs
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hlhs
  have hfirst : ∑ i : Fin m,
      (Matrix.of (append2 S (lam i.castSucc.castSucc • append2 S a b i.castSucc.castSucc) e)).det =
      0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [append2_castSucc_castSucc, det_append2_smul_left, det_append2_row_dup, mul_zero]
  rw [hfirst, zero_add, append2_castSucc_last, append2_last,
    det_append2_smul_left, det_append2_smul_left] at hlhs
  have hlam_a : lam (Fin.last m).castSucc = (Matrix.of (append2 S c b)).det := by
    dsimp [lam, B]
    rw [Matrix.cramer_transpose_apply, matrix_append2_updateRow_penultimate]
  have hlam_b : lam (Fin.last (m + 1)) = (Matrix.of (append2 S a c)).det := by
    dsimp [lam]
    rw [Matrix.cramer_transpose_apply]
    congr 1
    ext k j
    refine Fin.lastCases ?_ (fun r => ?_) k
    · simp [B]
    · refine Fin.lastCases ?_ (fun i => ?_) r <;> simp [B]
  rw [hlam_a, hlam_b, det_append2_swap S b c] at hlhs
  dsimp [B] at hlhs
  have hgoal : (Matrix.of (append2 S a b)).det * (Matrix.of (append2 S c e)).det -
      (Matrix.of (append2 S a c)).det * (Matrix.of (append2 S b e)).det +
      (Matrix.of (append2 S a e)).det * (Matrix.of (append2 S b c)).det =
      (Matrix.of (append2 S a b)).det * (Matrix.of (append2 S c e)).det -
      (-(Matrix.of (append2 S b c)).det * (Matrix.of (append2 S a e)).det +
        (Matrix.of (append2 S a c)).det * (Matrix.of (append2 S b e)).det) := by ring
  rw [hgoal, hlhs, sub_self]

/-! ## Uniform Chirotopes of Rank `m + 2` (`d = m + 1`) on `Fin n` -/

/-- A uniform chirotope of rank `m + 2` (dimension `d = m + 1`) on `n` vertices `Fin n`. -/
structure UniformChirotope (m n : ℕ) where
  sign : (Fin (m + 2) → Fin n) → Int
  sign_eq_zero_iff : ∀ τ : Fin (m + 2) → Fin n, sign τ = 0 ↔ ¬ Function.Injective τ
  sign_values : ∀ {τ : Fin (m + 2) → Fin n}, Function.Injective τ → sign τ = 1 ∨ sign τ = -1
  sign_perm : ∀ (τ : Fin (m + 2) → Fin n) (σ : Equiv.Perm (Fin (m + 2))),
    sign (τ ∘ σ) = (Equiv.Perm.sign σ : Int) * sign τ
  plucker : ∀ (S : Fin m → Fin n) (a b c e : Fin n),
    Function.Injective (append2 S a b) →
    Function.Injective (append2 S c e) →
    Function.Injective (append2 S a c) →
    Function.Injective (append2 S b e) →
    Function.Injective (append2 S a e) →
    Function.Injective (append2 S b c) →
    ¬ (sign (append2 S a b) * sign (append2 S c e) =
        -(sign (append2 S a c) * sign (append2 S b e)) ∧
       sign (append2 S a b) * sign (append2 S c e) =
        sign (append2 S a e) * sign (append2 S b c))

namespace UniformChirotope

lemma sign_ne_zero {m n : ℕ} (C : UniformChirotope m n) {τ : Fin (m + 2) → Fin n}
    (h : Function.Injective τ) : C.sign τ ≠ 0 := by
  intro hz
  exact ((C.sign_eq_zero_iff τ).mp hz) h

lemma sign_sq_eq_one {m n : ℕ} (C : UniformChirotope m n) {τ : Fin (m + 2) → Fin n}
    (h : Function.Injective τ) : C.sign τ * C.sign τ = 1 := by
  rcases C.sign_values h with h1 | h1 <;> simp [h1]

lemma sign_append2_swap {m n : ℕ} (C : UniformChirotope m n)
    (S : Fin m → Fin n) (x y : Fin n) :
    C.sign (append2 S y x) = -C.sign (append2 S x y) := by
  rw [← append2_comp_swap S x y, C.sign_perm]
  have hne : (Fin.last m).castSucc ≠ Fin.last (m + 1) := Fin.castSucc_ne_last _
  rw [Equiv.Perm.sign_swap hne]
  simp

/-- Global sign reversal `-C` of a uniform chirotope preserves all axioms. -/
def neg {m n : ℕ} (C : UniformChirotope m n) : UniformChirotope m n where
  sign τ := -C.sign τ
  sign_eq_zero_iff τ := by simp [C.sign_eq_zero_iff]
  sign_values h := by
    rcases C.sign_values h with h1 | h1
    · exact Or.inr (by simp [h1])
    · exact Or.inl (by simp [h1])
  sign_perm τ σ := by
    have h := C.sign_perm τ σ
    linarith
  plucker S a b c e h1 h2 h3 h4 h5 h6 := by
    have hp := C.plucker S a b c e h1 h2 h3 h4 h5 h6
    intro h
    apply hp
    exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Relabelling vertices along `π : Equiv.Perm (Fin n)` transports a uniform chirotope. -/
def relabel {m n : ℕ} (C : UniformChirotope m n) (π : Equiv.Perm (Fin n)) :
    UniformChirotope m n where
  sign τ := C.sign (π ∘ τ)
  sign_eq_zero_iff τ := by
    rw [C.sign_eq_zero_iff]
    exact not_congr (π.injective.of_comp_iff τ)
  sign_values h := C.sign_values (π.injective.comp h)
  sign_perm τ σ := C.sign_perm (π ∘ τ) σ
  plucker S a b c e h1 h2 h3 h4 h5 h6 := by
    have hcomp : ∀ u v : Fin n, (π ∘ append2 S u v) = append2 (π ∘ S) (π u) (π v) := by
      intro u v; ext k
      refine Fin.lastCases ?_ (fun r => Fin.lastCases ?_ (fun i => ?_) r) k <;> simp
    simpa only [hcomp] using C.plucker (π ∘ S) (π a) (π b) (π c) (π e)
      (by rw [← hcomp]; exact π.injective.comp h1)
      (by rw [← hcomp]; exact π.injective.comp h2)
      (by rw [← hcomp]; exact π.injective.comp h3)
      (by rw [← hcomp]; exact π.injective.comp h4)
      (by rw [← hcomp]; exact π.injective.comp h5)
      (by rw [← hcomp]; exact π.injective.comp h6)

/-- A `(m + 1)`-element subset `T ⊆ Fin n` is a facet of `C` when every vertex `x ∉ T` has the
same orientation sign relative to the sorted tuple of `T`. -/
def IsFacet {m n : ℕ} (C : UniformChirotope m n) (T : Finset (Fin n)) : Prop :=
  ∃ hcard : T.card = m + 1, ∃ s : Int, (s = 1 ∨ s = -1) ∧
    ∀ x ∉ T, C.sign (Fin.snoc (fun i => T.orderEmbOfFin hcard i) x) = s

lemma IsFacet.card_eq {m n : ℕ} {C : UniformChirotope m n} {T : Finset (Fin n)}
    (h : C.IsFacet T) : T.card = m + 1 := h.1

lemma isFacet_neg_iff {m n : ℕ} (C : UniformChirotope m n) (T : Finset (Fin n)) :
    C.neg.IsFacet T ↔ C.IsFacet T := by
  constructor
  · rintro ⟨hcard, s, hs, hall⟩
    refine ⟨hcard, -s, ?_, fun x hx => ?_⟩
    · rcases hs with rfl | rfl <;> simp
    · have h := hall x hx; change -C.sign _ = s at h; linarith
  · rintro ⟨hcard, s, hs, hall⟩
    refine ⟨hcard, -s, ?_, fun x hx => ?_⟩
    · rcases hs with rfl | rfl <;> simp
    · change -C.sign _ = -s; rw [hall x hx]

/-! ## Tuple-independence of `IsFacet` and the Universal Pseudomanifold Ridge Theorem -/

private def liftPermSnoc {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) : Equiv.Perm (Fin (m + 2)) where
  toFun := Fin.lastCases (Fin.last (m + 1)) (fun i => (σ i).castSucc)
  invFun := Fin.lastCases (Fin.last (m + 1)) (fun i => (σ.symm i).castSucc)
  left_inv k := Fin.lastCases (by simp) (fun i => by simp) k
  right_inv k := Fin.lastCases (by simp) (fun i => by simp) k

private lemma snoc_comp_liftPermSnoc {m : ℕ} {α : Type*} (τ : Fin (m + 1) → α)
    (σ : Equiv.Perm (Fin (m + 1))) (x : α) :
    (Fin.snoc τ x) ∘ liftPermSnoc σ = Fin.snoc (τ ∘ σ) x := by
  ext k
  refine Fin.lastCases ?_ (fun i => ?_) k <;> simp [liftPermSnoc]

/-- Any injective enumeration `τ : Fin (m + 1) → Fin n` of `T` witnesses `C.IsFacet T` iff all
vertices `x ∉ T` have a single common sign `s ∈ {1, -1}` on `Fin.snoc τ x`. -/
lemma isFacet_iff_of_enumeration {m n : ℕ} (C : UniformChirotope m n)
    {T : Finset (Fin n)} {τ : Fin (m + 1) → Fin n}
    (hinj : Function.Injective τ) (himg : Finset.univ.image τ = T) :
    C.IsFacet T ↔
      ∃ s : Int, (s = 1 ∨ s = -1) ∧ ∀ x ∉ T, C.sign (Fin.snoc τ x) = s := by
  have hcard : T.card = m + 1 := by
    rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_fin]
  let eT : Fin (m + 1) → Fin n := fun i => T.orderEmbOfFin hcard i
  have heT_inj : Function.Injective eT := (T.orderEmbOfFin hcard).injective
  have heT_mem : ∀ i, eT i ∈ T := fun i => T.orderEmbOfFin_mem hcard i
  have hτ_mem : ∀ i, τ i ∈ T := fun i => by rw [← himg]; exact Finset.mem_image_of_mem τ (Finset.mem_univ i)
  -- Build the permutation `σ : Equiv.Perm (Fin (m + 1))` with `eT ∘ σ = τ`
  let f1 : Fin (m + 1) → T := fun i => ⟨τ i, hτ_mem i⟩
  let f2 : Fin (m + 1) → T := fun i => ⟨eT i, heT_mem i⟩
  have hf1 : Function.Bijective f1 :=
    (Fintype.bijective_iff_injective_and_card f1).mpr
      ⟨fun i j h => hinj (congr_arg Subtype.val h), by simp [hcard]⟩
  have hf2 : Function.Bijective f2 :=
    (Fintype.bijective_iff_injective_and_card f2).mpr
      ⟨fun i j h => heT_inj (congr_arg Subtype.val h), by simp [hcard]⟩
  let σ : Equiv.Perm (Fin (m + 1)) := (Equiv.ofBijective f1 hf1).trans (Equiv.ofBijective f2 hf2).symm
  have hcomp : eT ∘ σ = τ := by
    funext i
    exact congr_arg Subtype.val ((Equiv.ofBijective f2 hf2).apply_symm_apply (f1 i))
  let π : Equiv.Perm (Fin (m + 2)) := liftPermSnoc σ
  have hπ_unit : (Equiv.Perm.sign π : Int) = 1 ∨ (Equiv.Perm.sign π : Int) = -1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h1 | h1
    · exact Or.inl (by simp [h1])
    · exact Or.inr (by simp [h1])
  have hsign_rel : ∀ x : Fin n, C.sign (Fin.snoc τ x) =
      (Equiv.Perm.sign π : Int) * C.sign (Fin.snoc eT x) := by
    intro x
    rw [← hcomp, ← snoc_comp_liftPermSnoc eT σ x, C.sign_perm]
  constructor
  · rintro ⟨_, s, hs, hall⟩
    refine ⟨(Equiv.Perm.sign π : Int) * s, ?_, fun x hx => ?_⟩
    · rcases hπ_unit with h1 | h1 <;> rcases hs with rfl | rfl <;> simp [h1]
    · rw [hsign_rel x, hall x hx]
  · rintro ⟨s, hs, hall⟩
    refine ⟨hcard, (Equiv.Perm.sign π : Int) * s, ?_, fun x hx => ?_⟩
    · rcases hπ_unit with h1 | h1 <;> rcases hs with rfl | rfl <;> simp [h1]
    · have hx' := hall x hx
      rw [hsign_rel x] at hx'
      rcases hπ_unit with h1 | h1 <;> rw [h1] at hx' ⊢ <;> linarith

lemma snoc_injective_of_not_mem {m n : ℕ} {τ : Fin m → Fin n} {w : Fin n}
    (hτ_inj : Function.Injective τ) (hτ_not : ∀ i, τ i ≠ w) :
    Function.Injective (Fin.snoc τ w) := by
  intro i j
  refine Fin.lastCases ?_ (fun i0 => ?_) i <;> refine Fin.lastCases ?_ (fun j0 => ?_) j
  · intro _; rfl
  · intro hij; simp at hij; exact (hτ_not j0 hij.symm).elim
  · intro hij; simp at hij; exact (hτ_not i0 hij).elim
  · intro hij; simp at hij; rw [hτ_inj hij]

lemma append2_injective_of_not_mem {m n : ℕ} {R : Finset (Fin n)} (hR : R.card = m)
    {u v : Fin n} (hu : u ∉ R) (hv : v ∉ R) (huv : u ≠ v) :
    Function.Injective (append2 (fun i => R.orderEmbOfFin hR i) u v) := by
  let eR : Fin m → Fin n := fun i => R.orderEmbOfFin hR i
  have heR_inj : Function.Injective eR := (R.orderEmbOfFin hR).injective
  have heR_mem : ∀ i, eR i ∈ R := fun i => R.orderEmbOfFin_mem hR i
  have h1 : Function.Injective (Fin.snoc eR u) :=
    snoc_injective_of_not_mem heR_inj (fun i h => hu (h ▸ heR_mem i))
  refine snoc_injective_of_not_mem h1 (fun k => ?_)
  refine Fin.lastCases ?_ (fun i0 => ?_) k
  · simp [huv]
  · simp; intro h; exact hv (h ▸ heR_mem i0)

private lemma isFacet_insert_ridge_iff {m n : ℕ} (C : UniformChirotope m n)
    {R : Finset (Fin n)} (hR : R.card = m) {w : Fin n} (hw : w ∉ R) :
    C.IsFacet (insert w R) ↔
      ∃ s : Int, (s = 1 ∨ s = -1) ∧
        ∀ x ∉ insert w R, C.sign (append2 (fun i => R.orderEmbOfFin hR i) w x) = s := by
  let eR : Fin m → Fin n := fun i => R.orderEmbOfFin hR i
  have heR_inj : Function.Injective eR := (R.orderEmbOfFin hR).injective
  have heR_mem : ∀ i, eR i ∈ R := fun i => R.orderEmbOfFin_mem hR i
  let τ : Fin (m + 1) → Fin n := Fin.snoc eR w
  have hτ_inj : Function.Injective τ :=
    snoc_injective_of_not_mem heR_inj (fun i h => hw (h ▸ heR_mem i))
  have hτ_img : Finset.univ.image τ = insert w R := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨k, rfl⟩
      refine Fin.lastCases (Or.inl (by simp [τ])) (fun i0 => Or.inr ?_) k
      simpa [τ] using heR_mem i0
    · rintro (rfl | hxR)
      · exact ⟨Fin.last m, by simp [τ]⟩
      · have hximg : x ∈ Finset.univ.image eR := by
          have himgR : Finset.univ.image eR = R := by
            apply Finset.eq_of_subset_of_card_le
            · intro z hz; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz; exact heR_mem i
            · rw [Finset.card_image_of_injective _ heR_inj, Finset.card_fin, hR]
          rwa [himgR]
        obtain ⟨i0, _, rfl⟩ := Finset.mem_image.mp hximg
        exact ⟨i0.castSucc, by simp [τ]⟩
  exact C.isFacet_iff_of_enumeration hτ_inj hτ_img

/-- **Pseudomanifold Ridge Uniqueness (At Most Two Facets)**:
In any uniform chirotope `C`, no `m`-element ridge `R` is contained in three distinct facets
`insert w₁ R`, `insert w₂ R`, `insert w₃ R`. -/
theorem no_three_facets_share_ridge {m n : ℕ} (C : UniformChirotope m n)
    {R : Finset (Fin n)} (hR : R.card = m)
    {w₁ w₂ w₃ : Fin n} (hw₁ : w₁ ∉ R) (hw₂ : w₂ ∉ R) (hw₃ : w₃ ∉ R)
    (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h23 : w₂ ≠ w₃)
    (hF₁ : C.IsFacet (insert w₁ R))
    (hF₂ : C.IsFacet (insert w₂ R))
    (hF₃ : C.IsFacet (insert w₃ R)) : False := by
  let eR : Fin m → Fin n := fun i => R.orderEmbOfFin hR i
  obtain ⟨s₁, hs₁, hall₁⟩ := (C.isFacet_insert_ridge_iff hR hw₁).mp hF₁
  obtain ⟨s₂, hs₂, hall₂⟩ := (C.isFacet_insert_ridge_iff hR hw₂).mp hF₂
  obtain ⟨s₃, hs₃, hall₃⟩ := (C.isFacet_insert_ridge_iff hR hw₃).mp hF₃
  have hw₂_not1 : w₂ ∉ insert w₁ R := by simp [hw₂, h12.symm]
  have hw₃_not1 : w₃ ∉ insert w₁ R := by simp [hw₃, h13.symm]
  have hw₁_not2 : w₁ ∉ insert w₂ R := by simp [hw₁, h12]
  have hw₃_not2 : w₃ ∉ insert w₂ R := by simp [hw₃, h23.symm]
  have hw₁_not3 : w₁ ∉ insert w₃ R := by simp [hw₁, h13]
  have hw₂_not3 : w₂ ∉ insert w₃ R := by simp [hw₂, h23]
  have d12 : C.sign (append2 eR w₁ w₂) = s₁ := hall₁ w₂ hw₂_not1
  have d13 : C.sign (append2 eR w₁ w₃) = s₁ := hall₁ w₃ hw₃_not1
  have d21 : C.sign (append2 eR w₂ w₁) = s₂ := hall₂ w₁ hw₁_not2
  have d23 : C.sign (append2 eR w₂ w₃) = s₂ := hall₂ w₃ hw₃_not2
  have d31 : C.sign (append2 eR w₃ w₁) = s₃ := hall₃ w₁ hw₁_not3
  have d32 : C.sign (append2 eR w₃ w₂) = s₃ := hall₃ w₂ hw₂_not3
  rw [C.sign_append2_swap] at d21 d31 d32
  rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> rcases hs₃ with rfl | rfl <;>
    linarith

/-- **Pseudomanifold Ridge Partner Existence (At Least Two Facets)**:
In any uniform chirotope `C` with `m + 2 ≤ n`, every `m`-element ridge `R = P \ {a}` of a facet
`P = insert a R` (`a ∉ R`) lies in a second facet `insert w R` with `w ∉ P`. -/
theorem ridge_in_second_facet {m n : ℕ} (C : UniformChirotope m n) (hn : m + 2 ≤ n)
    {R : Finset (Fin n)} (hR : R.card = m) {a : Fin n} (ha : a ∉ R)
    (hP : C.IsFacet (insert a R)) :
    ∃ w : Fin n, w ∉ insert a R ∧ C.IsFacet (insert w R) := by
  let eR : Fin m → Fin n := fun i => R.orderEmbOfFin hR i
  obtain ⟨s, hs, hall_a⟩ := (C.isFacet_insert_ridge_iff hR ha).mp hP
  have hs_sq : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hns : -s = 1 ∨ -s = -1 := by rcases hs with rfl | rfl <;> simp
  let W : Finset (Fin n) := Finset.univ \ insert a R
  have hW_sub : ∀ w ∈ W, w ∉ insert a R := fun w hw => (Finset.mem_sdiff.mp hw).2
  have hW_notR : ∀ w ∈ W, w ∉ R := fun w hw => fun h => hW_sub w hw (Finset.mem_insert_of_mem h)
  have hW_ne : W.Nonempty := by
    apply Finset.nonempty_of_ne_empty
    intro hemp
    have hcard_univ : (Finset.univ : Finset (Fin n)).card = n := Finset.card_fin n
    have hcard_P : (insert a R).card = m + 1 := by rw [Finset.card_insert_of_notMem ha, hR]
    have hle : n ≤ m + 1 := by
      have hsub : (Finset.univ : Finset (Fin n)) ⊆ insert a R :=
        Finset.sdiff_eq_empty_iff_subset.mp hemp
      calc n = (Finset.univ : Finset (Fin n)).card := hcard_univ.symm
        _ ≤ (insert a R).card := Finset.card_le_card hsub
        _ = m + 1 := hcard_P
    omega
  -- Transitivity of the tournament `C.sign (append2 eR u v) = -s` on `W` via 3-term Plücker
  have htrans : ∀ {u v z : Fin n}, u ∈ W → v ∈ W → z ∈ W →
      u ≠ v → v ≠ z → u ≠ z →
      C.sign (append2 eR u v) = -s →
      C.sign (append2 eR v z) = -s →
      C.sign (append2 eR u z) = -s := by
    intro u v z hu hv hz huv hvz huz huv_s hvz_s
    have hau : a ≠ u := fun h => hW_sub u hu (h ▸ Finset.mem_insert_self a R)
    have hav : a ≠ v := fun h => hW_sub v hv (h ▸ Finset.mem_insert_self a R)
    have haz : a ≠ z := fun h => hW_sub z hz (h ▸ Finset.mem_insert_self a R)
    have hp := C.plucker eR a u v z
      (append2_injective_of_not_mem hR ha (hW_notR u hu) hau)
      (append2_injective_of_not_mem hR (hW_notR v hv) (hW_notR z hz) hvz)
      (append2_injective_of_not_mem hR ha (hW_notR v hv) hav)
      (append2_injective_of_not_mem hR (hW_notR u hu) (hW_notR z hz) huz)
      (append2_injective_of_not_mem hR ha (hW_notR z hz) haz)
      (append2_injective_of_not_mem hR (hW_notR u hu) (hW_notR v hv) huv)
    have dau : C.sign (append2 eR a u) = s := hall_a u (hW_sub u hu)
    have dav : C.sign (append2 eR a v) = s := hall_a v (hW_sub v hv)
    have daz : C.sign (append2 eR a z) = s := hall_a z (hW_sub z hz)
    have huz_val : C.sign (append2 eR u z) = 1 ∨ C.sign (append2 eR u z) = -1 :=
      C.sign_values (append2_injective_of_not_mem hR (hW_notR u hu) (hW_notR z hz) huz)
    rcases hs with rfl | rfl <;> rcases huz_val with h1 | h1
    · exfalso; apply hp; simp [dau, dav, daz, huv_s, hvz_s, h1]
    · exact h1
    · exact h1
    · exfalso; apply hp; simp [dau, dav, daz, huv_s, hvz_s, h1]
  -- Find the tournament source in any nonempty subset `U ⊆ W` by finite induction
  have hex_king : ∀ (U : Finset (Fin n)), U.Nonempty → U ⊆ W →
      ∃ w ∈ U, ∀ u ∈ U, u ≠ w → C.sign (append2 eR w u) = -s := by
    intro U
    induction U using Finset.induction_on with
    | empty => intro hne; exact (Finset.not_nonempty_empty hne).elim
    | @insert x T hxT ih =>
        intro _ hsub
        have hxW : x ∈ W := hsub (Finset.mem_insert_self x T)
        have hTW : T ⊆ W := fun z hz => hsub (Finset.mem_insert_of_mem hz)
        by_cases hTne : T.Nonempty
        · obtain ⟨w, hwT, hking⟩ := ih hTne hTW
          have hwW : w ∈ W := hTW hwT
          have hxw : x ≠ w := fun h => hxT (h ▸ hwT)
          have hval := C.sign_values
            (append2_injective_of_not_mem hR (hW_notR w hwW) (hW_notR x hxW) hxw.symm)
          by_cases hwx : C.sign (append2 eR w x) = -s
          · refine ⟨w, Finset.mem_insert_of_mem hwT, fun u hu huw => ?_⟩
            rcases Finset.mem_insert.mp hu with rfl | huT
            · exact hwx
            · exact hking u huT huw
          · have hwx_pos : C.sign (append2 eR w x) = s := by
              rcases hs with rfl | rfl <;> rcases hval with h1 | h1 <;> first | exact h1 | exfalso; exact hwx h1
            have hxw_neg : C.sign (append2 eR x w) = -s := by
              rw [C.sign_append2_swap]; linarith
            refine ⟨x, Finset.mem_insert_self x T, fun u hu hux => ?_⟩
            rcases Finset.mem_insert.mp hu with rfl | huT
            · exact (hux rfl).elim
            · by_cases huw : u = w
              · subst huw; exact hxw_neg
              · exact htrans hxW hwW (hTW huT) hxw (Ne.symm huw) hux.symm
                  hxw_neg (hking u huT huw)
        · refine ⟨x, Finset.mem_insert_self x T, fun u hu hux => ?_⟩
          rcases Finset.mem_insert.mp hu with rfl | huT
          · exact (hux rfl).elim
          · exact (hTne ⟨u, huT⟩).elim
  obtain ⟨w, hwW, hking⟩ := hex_king W hW_ne (Finset.Subset.refl W)
  refine ⟨w, hW_sub w hwW, (C.isFacet_insert_ridge_iff hR (hW_notR w hwW)).mpr ?_⟩
  refine ⟨-s, hns, fun x hx => ?_⟩
  by_cases hxa : x = a
  · subst hxa
    rw [C.sign_append2_swap, hall_a w (hW_sub w hwW)]
  · have hxR : x ∉ R := fun h => hx (Finset.mem_insert_of_mem h)
    have hxW : x ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [hxa, hxR]⟩
    have hxw : x ≠ w := fun h => hx (h ▸ Finset.mem_insert_self w R)
    exact hking x hxW hxw

/-- **Exact Pseudomanifold Ridge Theorem**:
In any uniform chirotope `C` with `m + 2 ≤ n`, every `m`-element ridge `R = P \ {a}` of a facet
`P = insert a R` (`a ∉ R`) lies in a **unique** second facet `insert w R` (`w ∉ P`). -/
theorem ridge_unique_other_facet {m n : ℕ} (C : UniformChirotope m n) (hn : m + 2 ≤ n)
    {R : Finset (Fin n)} (hR : R.card = m) {a : Fin n} (ha : a ∉ R)
    (hP : C.IsFacet (insert a R)) :
    ∃! w : Fin n, w ∉ insert a R ∧ C.IsFacet (insert w R) := by
  obtain ⟨w, hwP, hwF⟩ := C.ridge_in_second_facet hn hR ha hP
  refine ⟨w, ⟨hwP, hwF⟩, fun w' ⟨hw'P, hw'F⟩ => ?_⟩
  by_contra hne
  have ha_ne_w : a ≠ w := fun h => hwP (h ▸ Finset.mem_insert_self a R)
  have ha_ne_w' : a ≠ w' := fun h => hw'P (h ▸ Finset.mem_insert_self a R)
  have hw_notR : w ∉ R := fun h => hwP (Finset.mem_insert_of_mem h)
  have hw'_notR : w' ∉ R := fun h => hw'P (Finset.mem_insert_of_mem h)
  exact C.no_three_facets_share_ridge hR ha hw_notR hw'_notR ha_ne_w ha_ne_w' (Ne.symm hne)
    hP hwF hw'F

end UniformChirotope

/-! ## Real General-Position Point Configurations in `ℝ^{m+1}` -/

/-- Homogeneous lift `(1, p_v) ∈ ℝ^{m+2}` of a point `p_v ∈ ℝ^{m+1}`. -/
def homVec {m n : ℕ} (p : Fin n → Fin (m + 1) → ℝ) (v : Fin n) : Fin (m + 2) → ℝ :=
  Fin.cons 1 (p v)

/-- Homogeneous `(m + 2) × (m + 2)` orientation matrix of `(m + 2)` indexed points. -/
def homMatrix {m n : ℕ} (p : Fin n → Fin (m + 1) → ℝ) (τ : Fin (m + 2) → Fin n) :
    Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
  Matrix.of fun i => homVec p (τ i)

/-- A point configuration `p : Fin n → (Fin (m + 1) → ℝ)` is in general position when no
`m + 2` distinct points lie on an affine hyperplane. -/
def InGeneralPosition {m n : ℕ} (p : Fin n → Fin (m + 1) → ℝ) : Prop :=
  ∀ τ : Fin (m + 2) → Fin n, Function.Injective τ → (homMatrix p τ).det ≠ 0

/-- Discrete sign `{-1, 0, 1}` of a real number. -/
noncomputable def realSign (x : ℝ) : Int :=
  if 0 < x then 1 else if x < 0 then -1 else 0

private lemma realSign_eq_zero_iff (x : ℝ) : realSign x = 0 ↔ x = 0 := by
  unfold realSign
  rcases lt_trichotomy 0 x with hgt | rfl | hlt
  · simp [hgt, ne_of_gt hgt]
  · simp
  · have hng : ¬ (0 < x) := not_lt.mpr (le_of_lt hlt)
    simp [hng, hlt, ne_of_lt hlt]

private lemma realSign_eq_one_iff (x : ℝ) : realSign x = 1 ↔ 0 < x := by
  unfold realSign
  rcases lt_trichotomy 0 x with hgt | rfl | hlt
  · simp [hgt]
  · simp
  · simp [not_lt.mpr (le_of_lt hlt), hlt]

private lemma realSign_eq_neg_one_iff (x : ℝ) : realSign x = -1 ↔ x < 0 := by
  unfold realSign
  rcases lt_trichotomy 0 x with hgt | rfl | hlt
  · simp [hgt, not_lt.mpr (le_of_lt hgt)]
  · simp
  · simp [not_lt.mpr (le_of_lt hlt), hlt]

private lemma realSign_values {x : ℝ} (hx : x ≠ 0) : realSign x = 1 ∨ realSign x = -1 := by
  unfold realSign
  rcases lt_trichotomy 0 x with hgt | rfl | hlt
  · exact Or.inl (by simp [hgt])
  · exact (hx rfl).elim
  · have hng : ¬ (0 < x) := not_lt.mpr (le_of_lt hlt)
    exact Or.inr (by simp [hng, hlt])

private lemma realSign_neg (x : ℝ) : realSign (-x) = -realSign x := by
  unfold realSign
  rcases lt_trichotomy 0 x with hgt | rfl | hlt
  · have h1 : -x < 0 := neg_neg_of_pos hgt
    have h2 : ¬ (0 < -x) := not_lt.mpr (le_of_lt h1)
    simp [hgt, h1, h2]
  · simp
  · have h1 : 0 < -x := neg_pos.mpr hlt
    have h2 : ¬ (0 < x) := not_lt.mpr (le_of_lt hlt)
    simp [hlt, h1, h2]

private lemma realSign_mul (x y : ℝ) : realSign (x * y) = realSign x * realSign y := by
  unfold realSign
  rcases lt_trichotomy 0 x with hx | rfl | hx <;>
    rcases lt_trichotomy 0 y with hy | rfl | hy
  · simp [hx, hy, mul_pos hx hy]
  · simp
  · have hxy : x * y < 0 := mul_neg_of_pos_of_neg hx hy
    simp [hx, hy, not_lt.mpr (le_of_lt hy), hxy, not_lt.mpr (le_of_lt hxy)]
  · simp
  · simp
  · simp
  · have hxy : x * y < 0 := mul_neg_of_neg_of_pos hx hy
    simp [hx, hy, not_lt.mpr (le_of_lt hx), hxy, not_lt.mpr (le_of_lt hxy)]
  · simp
  · have hxy : 0 < x * y := mul_pos_of_neg_of_neg hx hy
    simp [hx, hy, not_lt.mpr (le_of_lt hx), not_lt.mpr (le_of_lt hy), hxy]

/-- Every general-position real point configuration `p : Fin n → (Fin (m + 1) → ℝ)` induces a
valid `UniformChirotope m n`. -/
noncomputable def chirotopeOfPoints {m n : ℕ} {p : Fin n → Fin (m + 1) → ℝ}
    (hgp : InGeneralPosition p) : UniformChirotope m n where
  sign τ := realSign (homMatrix p τ).det
  sign_eq_zero_iff τ := by
    rw [realSign_eq_zero_iff]
    constructor
    · intro h0 hinj; exact hgp τ hinj h0
    · intro hnot
      rw [Function.not_injective_iff] at hnot
      obtain ⟨i, j, hij, hne⟩ := hnot
      exact Matrix.det_zero_of_row_eq hne (by ext k; simp [homMatrix, hij])
  sign_values h := realSign_values (hgp _ h)
  sign_perm τ σ := by
    have hsub : homMatrix p (τ ∘ σ) = (homMatrix p τ).submatrix σ id := rfl
    rw [hsub, Matrix.det_permute]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;>
      simp [h1, realSign_neg]
  plucker S a b c e h1 h2 h3 h4 h5 h6 := by
    have hid : ∀ u v : Fin n,
        homMatrix p (append2 S u v) = Matrix.of (append2 (fun i => homVec p (S i))
          (homVec p u) (homVec p v)) := by
      intro u v; ext k j
      refine Fin.lastCases ?_ (fun r => Fin.lastCases ?_ (fun i => ?_) r) k <;>
        simp [homMatrix, append2]
    have hdet := three_term_det_identity (fun i => homVec p (S i))
      (homVec p a) (homVec p b) (homVec p c) (homVec p e)
    simp only [← hid] at hdet
    have d1 : (homMatrix p (append2 S a b)).det ≠ 0 := hgp _ h1
    have d2 : (homMatrix p (append2 S c e)).det ≠ 0 := hgp _ h2
    have d3 : (homMatrix p (append2 S a c)).det ≠ 0 := hgp _ h3
    have d4 : (homMatrix p (append2 S b e)).det ≠ 0 := hgp _ h4
    have d5 : (homMatrix p (append2 S a e)).det ≠ 0 := hgp _ h5
    have d6 : (homMatrix p (append2 S b c)).det ≠ 0 := hgp _ h6
    intro ⟨heq1, heq2⟩
    have hm1 := (realSign_mul (homMatrix p (append2 S a b)).det
      (homMatrix p (append2 S c e)).det).symm
    have hm2 := (realSign_mul (homMatrix p (append2 S a c)).det
      (homMatrix p (append2 S b e)).det).symm
    have hm3 := (realSign_mul (homMatrix p (append2 S a e)).det
      (homMatrix p (append2 S b c)).det).symm
    let p1 := (homMatrix p (append2 S a b)).det * (homMatrix p (append2 S c e)).det
    let p2 := -((homMatrix p (append2 S a c)).det * (homMatrix p (append2 S b e)).det)
    let p3 := (homMatrix p (append2 S a e)).det * (homMatrix p (append2 S b c)).det
    have hsum : p1 + p2 + p3 = 0 := by dsimp [p1, p2, p3]; linarith
    have hp1_nz : p1 ≠ 0 := mul_ne_zero d1 d2
    have hs1 : realSign p1 = realSign (homMatrix p (append2 S a b)).det *
        realSign (homMatrix p (append2 S c e)).det := realSign_mul _ _
    have hs2 : realSign p2 = -(realSign (homMatrix p (append2 S a c)).det *
        realSign (homMatrix p (append2 S b e)).det) := by
      dsimp [p2]; rw [realSign_neg, realSign_mul]
    have hs3 : realSign p3 = realSign (homMatrix p (append2 S a e)).det *
        realSign (homMatrix p (append2 S b c)).det := realSign_mul _ _
    have he12 : realSign p1 = realSign p2 := by rw [hs1, hs2]; exact heq1
    have he13 : realSign p1 = realSign p3 := by rw [hs1, hs3]; exact heq2
    rcases realSign_values hp1_nz with hpos | hneg
    · have h1 : 0 < p1 := (realSign_eq_one_iff p1).mp hpos
      have h2 : 0 < p2 := (realSign_eq_one_iff p2).mp (he12.symm.trans hpos)
      have h3 : 0 < p3 := (realSign_eq_one_iff p3).mp (he13.symm.trans hpos)
      linarith
    · have h1 : p1 < 0 := (realSign_eq_neg_one_iff p1).mp hneg
      have h2 : p2 < 0 := (realSign_eq_neg_one_iff p2).mp (he12.symm.trans hneg)
      have h3 : p3 < 0 := (realSign_eq_neg_one_iff p3).mp (he13.symm.trans hneg)
      linarith

/-- **Geometric Supporting-Hyperplane Characterization of Chirotope Facets**:
For a general-position point configuration `p : Fin n → (Fin (m + 1) → ℝ)` with `m + 2 ≤ n`
and an `(m + 1)`-element subset `T ⊆ Fin n`, `T` is a chirotope facet of `chirotopeOfPoints hgp`
if and only if `T` spans an affine hyperplane in `ℝ^{m+1}` having all remaining points `x ∉ T`
strictly in one open half-space. -/
theorem exists_strict_supporting_hyperplane_iff_isFacet {m n : ℕ}
    {p : Fin n → Fin (m + 1) → ℝ} (hgp : InGeneralPosition p) (hn : m + 2 ≤ n)
    {T : Finset (Fin n)} (hcard : T.card = m + 1) :
    (chirotopeOfPoints hgp).IsFacet T ↔
      ∃ (ν : Fin (m + 1) → ℝ) (c : ℝ),
        (∀ t ∈ T, ∑ j : Fin (m + 1), ν j * p t j = c) ∧
        (∀ x ∉ T, c < ∑ j : Fin (m + 1), ν j * p x j) := by
  let eT : Fin (m + 1) → Fin n := fun i => T.orderEmbOfFin hcard i
  have heT_inj : Function.Injective eT := (T.orderEmbOfFin hcard).injective
  have heT_mem : ∀ i, eT i ∈ T := fun i => T.orderEmbOfFin_mem hcard i
  constructor
  · rintro ⟨_, s, hs, hall⟩
    -- Build the affine functional `y ↦ (s : ℝ) * det(homVec(eT), (1, y))`
    let M0 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
      Matrix.of (Fin.snoc (fun i => homVec p (eT i)) 0)
    let φ : (Fin (m + 2) → ℝ) → ℝ := fun v =>
      (s : ℝ) * (M0.updateRow (Fin.last (m + 1)) v).det
    have hφ_add : ∀ u v, φ (u + v) = φ u + φ v := fun u v => by
      dsimp [φ]; rw [Matrix.det_updateRow_add]; ring
    have hφ_smul : ∀ (a : ℝ) u, φ (a • u) = a * φ u := fun a u => by
      dsimp [φ]; rw [Matrix.det_updateRow_smul]; ring
    have hφ_sum : ∀ (u : Finset (Fin (m + 1))) (f : Fin (m + 1) → Fin (m + 2) → ℝ),
        φ (∑ j ∈ u, f j) = ∑ j ∈ u, φ (f j) := by
      intro u f
      induction u using Finset.induction_on with
      | empty => simpa using hφ_smul 0 0
      | @insert j u' hj ih => rw [Finset.sum_insert hj, hφ_add, ih, Finset.sum_insert hj]
    let c : ℝ := -φ (Pi.single 0 1)
    let ν : Fin (m + 1) → ℝ := fun j => φ (Pi.single j.succ 1)
    have hdecomp : ∀ y : Fin (m + 1) → ℝ,
        Fin.cons (1 : ℝ) y = Pi.single 0 1 + ∑ j : Fin (m + 1), y j • Pi.single j.succ 1 := by
      intro y; ext k
      refine Fin.cases ?_ (fun j => ?_) k
      · simp [Finset.sum_apply]
      · simp [Finset.sum_apply, Pi.single_apply]
    have hφ_eval : ∀ y : Fin (m + 1) → ℝ,
        φ (Fin.cons 1 y) = -c + ∑ j : Fin (m + 1), ν j * y j := by
      intro y
      rw [hdecomp y, hφ_add, hφ_sum]
      dsimp [c, ν]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [hφ_smul]; ring
    have hM_eq : ∀ v : Fin n,
        M0.updateRow (Fin.last (m + 1)) (Fin.cons 1 (p v)) = homMatrix p (Fin.snoc eT v) := by
      intro v; ext k j
      refine Fin.lastCases ?_ (fun i => ?_) k
      · simp [homMatrix, homVec]
      · simp [M0, homMatrix]
    refine ⟨ν, c, ?_, ?_⟩
    · intro t ht
      have ht_img : t ∈ Finset.univ.image eT := by
        have himgT : Finset.univ.image eT = T := by
          apply Finset.eq_of_subset_of_card_le
          · intro z hz; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz; exact heT_mem i
          · rw [Finset.card_image_of_injective _ heT_inj, Finset.card_fin, hcard]
        rwa [himgT]
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht_img
      have hdup : (homMatrix p (Fin.snoc eT (eT i))).det = 0 :=
        Matrix.det_zero_of_row_eq (i := i.castSucc) (j := Fin.last (m + 1))
          (Fin.castSucc_ne_last i) (by ext k; simp [homMatrix])
      have h0 : φ (Fin.cons 1 (p (eT i))) = 0 := by
        dsimp [φ]; rw [hM_eq, hdup, mul_zero]
      rw [hφ_eval] at h0
      linarith
    · intro x hx
      have hsx : realSign (homMatrix p (Fin.snoc eT x)).det = s := hall x hx
      have hpos : 0 < φ (Fin.cons 1 (p x)) := by
        dsimp [φ]; rw [hM_eq]
        rcases hs with rfl | rfl
        · have h1 := (realSign_eq_one_iff _).mp hsx; push_cast; linarith
        · have h1 := (realSign_eq_neg_one_iff _).mp hsx; push_cast; linarith
      rw [hφ_eval] at hpos
      linarith
  · rintro ⟨ν, c, hT_eq, h_gt⟩
    -- Pick a reference point `x₀ ∉ T` (exists since `T.card = m + 1 < m + 2 ≤ n`)
    have hcompl_ne : (Finset.univ \ T).Nonempty := by
      apply Finset.nonempty_of_ne_empty
      intro hemp
      have hsub : (Finset.univ : Finset (Fin n)) ⊆ T :=
        Finset.sdiff_eq_empty_iff_subset.mp hemp
      have hle : n ≤ m + 1 := by
        calc n = (Finset.univ : Finset (Fin n)).card := (Finset.card_fin n).symm
          _ ≤ T.card := Finset.card_le_card hsub
          _ = m + 1 := hcard
      omega
    obtain ⟨x₀, hx₀_mem⟩ := hcompl_ne
    have hx₀ : x₀ ∉ T := (Finset.mem_sdiff.mp hx₀_mem).2
    have hinj_off : ∀ x ∉ T, Function.Injective (Fin.snoc eT x) := fun x hx =>
      UniformChirotope.snoc_injective_of_not_mem heT_inj (fun i h => hx (h ▸ heT_mem i))
    let s : Int := realSign (homMatrix p (Fin.snoc eT x₀)).det
    have hs : s = 1 ∨ s = -1 := realSign_values (hgp _ (hinj_off x₀ hx₀))
    refine ⟨hcard, s, hs, fun x hx => ?_⟩
    -- Compare `det(eT, x)` with `det(eT, x₀)` via the kernel vector `w = (-c, ν)`
    let w : Fin (m + 2) → ℝ := Fin.cons (-c) ν
    let δ : Fin n → ℝ := fun u => (∑ j : Fin (m + 1), ν j * p u j) - c
    have hdot : ∀ u : Fin n, dotProduct (homVec p u) w = δ u := by
      intro u
      simp [dotProduct, Fin.sum_univ_succ, homVec, w, δ, mul_comm]
      ring
    have hδx : 0 < δ x := sub_pos.mpr (h_gt x hx)
    have hδ0 : 0 < δ x₀ := sub_pos.mpr (h_gt x₀ hx₀)
    have hw_ne : w ≠ 0 := by
      intro hw0
      have : dotProduct (homVec p x) w = 0 := by simp [hw0]
      linarith [hdot x]
    let Mbase : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := homMatrix p (Fin.snoc eT x₀)
    let z : Fin (m + 2) → ℝ := δ x₀ • homVec p x + (-δ x) • homVec p x₀
    let Mz : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := Mbase.updateRow (Fin.last (m + 1)) z
    have hMz_mul : Mz.mulVec w = 0 := by
      ext k
      simp only [Matrix.mulVec, Pi.zero_apply]
      refine Fin.lastCases ?_ (fun i => ?_) k
      · simp only [Mz, Matrix.updateRow_self, z]
        have hd : dotProduct (δ x₀ • homVec p x + (-δ x) • homVec p x₀) w =
            δ x₀ * dotProduct (homVec p x) w - δ x * dotProduct (homVec p x₀) w := by
          simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun _ _ => by ring
        rw [hd, hdot x, hdot x₀]; ring
      · have hrow : Mz i.castSucc = homVec p (eT i) := by
          ext j; simp [Mz, Mbase, homMatrix]
        rw [hrow, hdot (eT i)]
        dsimp [δ]
        linarith [hT_eq (eT i) (heT_mem i)]
    have hadj : Mz.adjugate.mulVec (Mz.mulVec w) = Mz.det • w := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hMz_mul, Matrix.mulVec_zero] at hadj
    have hMz_det : Mz.det = 0 := by
      obtain ⟨k, hwk⟩ := Function.ne_iff.mp hw_ne
      have hk := congr_fun hadj.symm k
      simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hk
      exact (mul_eq_zero.mp hk).resolve_right hwk
    have hMz_expand : Mz.det =
        δ x₀ * (homMatrix p (Fin.snoc eT x)).det -
        δ x * (homMatrix p (Fin.snoc eT x₀)).det := by
      dsimp [Mz]
      rw [Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul]
      have h1 : Mbase.updateRow (Fin.last (m + 1)) (homVec p x) = homMatrix p (Fin.snoc eT x) := by
        ext k j; refine Fin.lastCases ?_ (fun i => ?_) k
        · simp [homMatrix]
        · simp [Mbase, homMatrix]
      have h2 : Mbase.updateRow (Fin.last (m + 1)) (homVec p x₀) = homMatrix p (Fin.snoc eT x₀) := by
        ext k j; refine Fin.lastCases ?_ (fun i => ?_) k
        · simp [homMatrix]
        · simp [Mbase, homMatrix]
      rw [h1, h2]; ring
    rw [hMz_expand] at hMz_det
    -- Since `δ x₀ > 0` and `δ x > 0`, `realSign det(eT, x) = realSign det(eT, x₀) = s`
    have hpos_x0 : realSign (δ x₀) = 1 := by unfold realSign; simp [hδ0]
    have hpos_x : realSign (δ x) = 1 := by unfold realSign; simp [hδx]
    have heq_mul : δ x₀ * (homMatrix p (Fin.snoc eT x)).det =
        δ x * (homMatrix p (Fin.snoc eT x₀)).det := sub_eq_zero.mp hMz_det
    have hsign_eq := congr_arg realSign heq_mul
    rw [realSign_mul, realSign_mul, hpos_x0, hpos_x, one_mul, one_mul] at hsign_eq
    exact hsign_eq

end TruthMines.FewFacetPolytopeDiameter
