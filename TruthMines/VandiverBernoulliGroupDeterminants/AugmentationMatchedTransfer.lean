import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.NumberTheory.Cyclotomic.Basic

/-!
# Universal Augmentation-Matched Block-Circulant Group Determinant Transfer

For an odd prime `p`, Michael J. Mossinghoff and Christopher Pinner (*The integer group
determinants for `ℤ_p^n`*, `arXiv:2609.21224v1`, September 2026, Theorem 2.3) established the
cyclotomic transfer `p^{2 |G|} S(G) ⊆ S_0(G × C_p)`, adding `2 p^{n-1}` to the full-tail exponent
at each rank step `C_p^{n-1} → C_p^n`.

This module establishes an **augmentation-matched block-circulant transfer** across any finite
additive group `G` and any odd prime `p`: whenever `v₁ : G → ℤ` has augmentation matched to the
group order (`∑ g : G, v₁ g = |G|`), the explicit vector `transferVec p v₁ k : G × ZMod p → ℤ`
defined by
* `(g, 0) ↦ v₁ g + (k - 2)`,
* `(g, 1) ↦ k + 1`,
* `(g, c) ↦ k` for `c ∉ {0, 1}`

satisfies:
1. `groupDet (transferVec p v₁ k) = k * (p : ℤ) ^ 2 * (groupDet v₁) ^ p` for **every** `k : ℤ`
   (`groupDet_transferVec_eq`), and
2. at `k = 1`, `∑ x : G × ZMod p, transferVec p v₁ 1 x = p * |G| = |G × ZMod p|`
   (`sum_transferVec_one`), preserving the augmentation-matching invariant across arbitrary
   inductive rank steps `E_n = p * E_{n-1} + 2` (`higherRank_full_tail_from_rank2_witness`).
-/

set_option autoImplicit false

namespace TruthMines.VandiverBernoulliGroupDeterminants

open scoped BigOperators
open Finset Matrix Polynomial

/-! ## Integer group matrices, group determinants, and `AddEquiv` invariance -/

/-- The `|G| × |G|` integer group matrix `M_G(v)_{g, h} = v(g - h)` of `v : G → ℤ`. -/
def groupMatrix {G : Type*} [AddGroup G] (v : G → ℤ) : Matrix G G ℤ :=
  fun g h => v (g - h)

/-- The integer group determinant `Θ_G(v) = det(v(g - h))_{g, h ∈ G}`. -/
def groupDet {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] (v : G → ℤ) : ℤ :=
  (groupMatrix v).det

/-- The set `S(G) = {Θ_G(v) : v ∈ ℤ^G}` of integer group determinants of `G`. -/
def groupDetSet (G : Type*) [AddGroup G] [Fintype G] [DecidableEq G] : Set ℤ :=
  Set.range (groupDet (G := G))

/-- The rank-`n` elementary abelian `p`-group `C_p^n = (Fin n → ZMod p)`. -/
abbrev ElemAbelianGroup (p n : ℕ) : Type := Fin n → ZMod p

/-- Reindexing an additive group along an additive equivalence preserves the integer group
determinant. -/
theorem groupDet_comp_addEquiv {G H : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    [AddGroup H] [Fintype H] [DecidableEq H] (e : G ≃+ H) (v : H → ℤ) :
    groupDet (v ∘ e) = groupDet v := by
  unfold groupDet
  have hmat : groupMatrix (v ∘ e) = Matrix.reindex e.toEquiv.symm e.toEquiv.symm (groupMatrix v) := by
    ext g h
    simp [groupMatrix, Function.comp_apply, map_sub]
  rw [hmat, Matrix.det_reindex_self]

/-- Every row of `groupMatrix v` has sum `∑ x : G, v x`. -/
theorem groupMatrix_row_sum {G : Type*} [AddGroup G] [Fintype G] (v : G → ℤ) (g : G) :
    ∑ h : G, groupMatrix v g h = ∑ x : G, v x := by
  unfold groupMatrix
  refine Fintype.sum_equiv (Equiv.subLeft g) (fun h => v (g - h)) v (fun h => rfl)

/-! ## Rank-1 constant-shift determinant identity for constant-row-sum matrices -/

section ConstantRowSumShift

private def zeroComplEquiv (G : Type*) [Zero G] [DecidableEq G] :
    Unit ⊕ {g : G // g ≠ 0} ≃ G where
  toFun
    | Sum.inl () => 0
    | Sum.inr g => g.1
  invFun g := if h : g = 0 then Sum.inl () else Sum.inr ⟨g, h⟩
  left_inv
    | Sum.inl () => by simp
    | Sum.inr ⟨g, hg⟩ => by simp [hg]
  right_inv g := by by_cases h : g = 0 <;> simp [h]

/-- Adding a uniform constant `c` to every entry of a `|G| × |G|` matrix `M` with constant row
sum `s` scales its determinant according to `s * det(M + c • J) = (s + |G| * c) * det M`. -/
theorem mul_det_add_const_of_row_sum {G R : Type*} [Zero G] [Fintype G] [DecidableEq G]
    [CommRing R] (M : Matrix G G R) (s c : R)
    (hrow : ∀ g : G, ∑ h : G, M g h = s) :
    s * (Matrix.of (fun g h : G => M g h + c)).det =
      (s + (Fintype.card G : R) * c) * M.det := by
  let e := zeroComplEquiv G
  let P : Matrix G G R := Matrix.of fun g h =>
    if h = 0 then 1 else if g = h then 1 else 0
  let Q : Matrix G G R := Matrix.of fun g x =>
    if g = 0 then (if x = 0 then 1 else 0)
    else (if x = g then 1 else if x = 0 then -1 else 0)
  have hP_det : P.det = 1 := by
    rw [← Matrix.det_reindex_self e.symm P]
    have hblk : Matrix.reindex e.symm e.symm P =
        Matrix.fromBlocks (1 : Matrix Unit Unit R) (0 : Matrix Unit {g : G // g ≠ 0} R)
          (Matrix.of fun (_ : {g : G // g ≠ 0}) (_ : Unit) => (1 : R))
          (1 : Matrix {g : G // g ≠ 0} {g : G // g ≠ 0} R) := by
      ext i j
      cases i with
      | inl u =>
        cases u; cases j with
        | inl v => cases v; simp [P, e, zeroComplEquiv]
        | inr h =>
          have h0h : (0 : G) ≠ h.1 := Ne.symm h.2
          simp [P, e, zeroComplEquiv, h.2, h0h]
      | inr g =>
        cases j with
        | inl v => cases v; simp [P, e, zeroComplEquiv]
        | inr h =>
          by_cases hgh : g.1 = h.1
          · have hsub : g = h := Subtype.ext hgh
            subst hsub; simp [P, e, zeroComplEquiv, g.2]
          · have hsub : g ≠ h := fun heq => hgh (congrArg Subtype.val heq)
            simp [P, e, zeroComplEquiv, h.2, hgh, Matrix.one_apply_ne hsub]
    rw [hblk, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
  have hQ_det : Q.det = 1 := by
    rw [← Matrix.det_reindex_self e.symm Q]
    have hblk : Matrix.reindex e.symm e.symm Q =
        Matrix.fromBlocks (1 : Matrix Unit Unit R) (0 : Matrix Unit {g : G // g ≠ 0} R)
          (Matrix.of fun (_ : {g : G // g ≠ 0}) (_ : Unit) => (-1 : R))
          (1 : Matrix {g : G // g ≠ 0} {g : G // g ≠ 0} R) := by
      ext i j
      cases i with
      | inl u =>
        cases u; cases j with
        | inl v => cases v; simp [Q, e, zeroComplEquiv]
        | inr h => simp [Q, e, zeroComplEquiv, h.2]
      | inr g =>
        cases j with
        | inl v =>
          cases v
          have h0g : (0 : G) ≠ g.1 := Ne.symm g.2
          simp [Q, e, zeroComplEquiv, g.2, h0g]
        | inr h =>
          by_cases hgh : g.1 = h.1
          · have hsub : g = h := Subtype.ext hgh
            subst hsub; simp [Q, e, zeroComplEquiv, g.2]
          · have hsub : g ≠ h := fun heq => hgh (congrArg Subtype.val heq)
            have hhg : h.1 ≠ g.1 := Ne.symm hgh
            simp [Q, e, zeroComplEquiv, g.2, h.2, hhg, Matrix.one_apply_ne hsub]
    rw [hblk, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
  let Ac : R → Matrix G G R := fun b => Matrix.of fun g h => M g h + b
  have hAc_row : ∀ (b : R) (g : G), ∑ h : G, Ac b g h = s + (Fintype.card G : R) * b := by
    intro b g
    simp [Ac, Finset.sum_add_distrib, hrow g]
  have hAcP : ∀ (b : R) (g h : G),
      (Ac b * P) g h = if h = 0 then s + (Fintype.card G : R) * b else M g h + b := by
    intro b g h
    rw [Matrix.mul_apply]
    by_cases hh : h = 0
    · subst hh
      simp [P, hAc_row b g]
    · simp only [hh, ↓reduceIte, P, Matrix.of_apply]
      rw [Finset.sum_eq_single h]
      · simp [Ac]
      · intro x _ hxh; simp [hxh]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ h))
  have hQAcP : ∀ (b : R) (g h : G),
      (Q * (Ac b * P)) g h =
        if g = 0 then (if h = 0 then s + (Fintype.card G : R) * b else M 0 h + b)
        else (if h = 0 then 0 else M g h - M 0 h) := by
    intro b g h
    rw [Matrix.mul_apply]
    by_cases hg : g = 0
    · subst hg
      rw [Finset.sum_eq_single 0]
      · simp [Q, hAcP b 0 h]
      · intro x _ hx0; simp [Q, hx0]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ 0))
    · simp only [hg, ↓reduceIte]
      have hsp1 := Finset.add_sum_erase (Finset.univ : Finset G)
        (fun x => Q g x * (Ac b * P) x h) (Finset.mem_univ (0 : G))
      have hsp2 := Finset.add_sum_erase ((Finset.univ : Finset G).erase 0)
        (fun x => Q g x * (Ac b * P) x h) (Finset.mem_erase.mpr ⟨hg, Finset.mem_univ g⟩)
      have hsplit : ∑ x : G, Q g x * (Ac b * P) x h =
          Q g 0 * (Ac b * P) 0 h + Q g g * (Ac b * P) g h +
            ∑ x ∈ (Finset.univ.erase 0).erase g, Q g x * (Ac b * P) x h := by
        rw [← hsp1, ← hsp2, add_assoc]
      rw [hsplit]
      have hrest : ∑ x ∈ (Finset.univ.erase 0).erase g, Q g x * (Ac b * P) x h = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hxg : x ≠ g := (Finset.mem_erase.mp hx).1
        have hx0 : x ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        simp [Q, hg, hxg, hx0]
      rw [hrest, add_zero]
      have hQ0 : Q g 0 = -1 := by
        have h0g : (0 : G) ≠ g := Ne.symm hg
        simp [Q, hg, h0g]
      have hQg : Q g g = 1 := by simp [Q, hg]
      rw [hQ0, hQg, hAcP b 0 h, hAcP b g h]
      by_cases hh : h = 0
      · simp [hh]
      · simp [hh]; ring
  let Dsub : Matrix {g : G // g ≠ 0} {g : G // g ≠ 0} R :=
    Matrix.of fun g h => M g.1 h.1 - M 0 h.1
  have hdet_formula : ∀ b : R, (Ac b).det = (s + (Fintype.card G : R) * b) * Dsub.det := by
    intro b
    have hmul : (Q * (Ac b * P)).det = (Ac b).det := by
      rw [Matrix.det_mul, Matrix.det_mul, hQ_det, hP_det, one_mul, mul_one]
    rw [← hmul, ← Matrix.det_reindex_self e.symm (Q * (Ac b * P))]
    have hblk : Matrix.reindex e.symm e.symm (Q * (Ac b * P)) =
        Matrix.fromBlocks
          (Matrix.of fun (_ _ : Unit) => s + (Fintype.card G : R) * b)
          (Matrix.of fun (_ : Unit) (h : {g : G // g ≠ 0}) => M 0 h.1 + b)
          (0 : Matrix {g : G // g ≠ 0} Unit R)
          Dsub := by
      ext i j
      cases i with
      | inl u =>
        cases u; cases j with
        | inl v => cases v; simp [e, zeroComplEquiv, hQAcP b 0 0]
        | inr h => simp [e, zeroComplEquiv, hQAcP b 0 h.1, h.2]
      | inr g =>
        cases j with
        | inl v => cases v; simp [e, zeroComplEquiv, hQAcP b g.1 0, g.2]
        | inr h => simp [e, zeroComplEquiv, Dsub, hQAcP b g.1 h.1, g.2, h.2]
    rw [hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_unique]
    rfl
  have h0 : Ac 0 = M := by ext g h; simp [Ac]
  have hdet_M : M.det = s * Dsub.det := by
    have h := hdet_formula 0
    rw [h0, mul_zero, add_zero] at h
    exact h
  rw [show (Matrix.of fun g h : G => M g h + c) = Ac c from rfl, hdet_formula c, hdet_M]
  ring

/-- When every row of `M : Matrix G G K` over an integral domain of characteristic zero sums to
`|G|`, shifting every entry by `c` scales the determinant by `1 + c`. -/
theorem det_add_const_of_row_sum_eq_card {G K : Type*} [Zero G] [Fintype G] [DecidableEq G]
    [CommRing K] [IsDomain K] [CharZero K] (M : Matrix G G K) (c : K)
    (hrow : ∀ g : G, ∑ h : G, M g h = (Fintype.card G : K)) :
    (Matrix.of (fun g h : G => M g h + c)).det = (1 + c) * M.det := by
  have hcard_pos : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨0⟩
  have hcard_ne : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
  apply mul_left_cancel₀ hcard_ne
  have h := mul_det_add_const_of_row_sum M (Fintype.card G : K) c hrow
  calc
    (Fintype.card G : K) * (Matrix.of (fun g h : G => M g h + c)).det
      = ((Fintype.card G : K) + (Fintype.card G : K) * c) * M.det := h
    _ = (Fintype.card G : K) * ((1 + c) * M.det) := by ring

end ConstantRowSumShift

/-! ## Primitive `p`-th root of unity identities over `CyclotomicField p ℚ` -/

/-- For a prime `p` and any primitive `p`-th root of unity `ζ` in a field `K`,
`∏_{b ∈ (ZMod p) \ {0}} (1 - ζ^{b.val}) = p`. -/
theorem prod_one_sub_pow_primitiveRoot {K : Type*} [Field K] {p : ℕ} [NeZero p]
    (hp : p.Prime) {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    (∏ b ∈ Finset.univ.erase (0 : ZMod p), (1 - ζ ^ b.val)) = (p : K) := by
  classical
  let P₁ : K[X] := X ^ p - 1
  let P₂ : K[X] := ∏ c ∈ Finset.range p, (X - C (ζ ^ c))
  have hmon₁ : P₁.Monic := by
    simpa [P₁] using Polynomial.monic_X_pow_sub_C (1 : K) hp.ne_zero
  have hdeg₁ : P₁.natDegree = p := by
    simpa [P₁] using Polynomial.natDegree_X_pow_sub_C (n := p) (r := (1 : K))
  have hmon₂ : P₂.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun c _ => Polynomial.monic_X_sub_C (ζ ^ c)
  have hdeg₂ : P₂.natDegree = p := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun c _ => Polynomial.monic_X_sub_C _)]
    have hterm : ∀ c ∈ Finset.range p, (X - C (ζ ^ c)).natDegree = 1 :=
      fun c _ => Polynomial.natDegree_X_sub_C (ζ ^ c)
    rw [Finset.sum_congr rfl hterm]
    simp
  have hP_eq : P₁ = P₂ := by
    by_contra hne
    have hsub_ne : P₁ - P₂ ≠ 0 := sub_ne_zero.mpr hne
    have hdeg_lt : (P₁ - P₂).natDegree < p := by
      refine (Polynomial.natDegree_lt_iff_degree_lt hsub_ne).mpr ?_
      rw [Polynomial.degree_lt_iff_coeff_zero]
      intro m hm
      rw [Polynomial.coeff_sub, sub_eq_zero]
      rcases lt_or_eq_of_le hm with hgt | rfl
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      · have hc1 : P₁.coeff p = P₁.leadingCoeff := by rw [← hdeg₁]; rfl
        have hc2 : P₂.coeff p = P₂.leadingCoeff := by rw [← hdeg₂]; rfl
        rw [hc1, hc2, hmon₁.leadingCoeff, hmon₂.leadingCoeff]
    let S : Finset K := (Finset.range p).image (fun c => ζ ^ c)
    have hS_card : S.card = p := by
      dsimp only [S]
      rw [Finset.card_image_of_injOn]
      · exact Finset.card_range p
      · intro a ha b hb hab
        exact hζ.pow_inj (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab
    have hS_roots : S.val ≤ (P₁ - P₂).roots := by
      rw [Multiset.le_iff_subset S.nodup]
      intro z hz
      have hz_mem : z ∈ S := hz
      rw [Polynomial.mem_roots hsub_ne, Polynomial.IsRoot, Polynomial.eval_sub, sub_eq_zero]
      rcases Finset.mem_image.mp hz_mem with ⟨c, hc, rfl⟩
      have hev₁ : P₁.eval (ζ ^ c) = 0 := by
        simp only [P₁, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_one]
        rw [← pow_mul, mul_comm c p, pow_mul, hζ.pow_eq_one, one_pow, sub_self]
      have hev₂ : P₂.eval (ζ ^ c) = 0 := by
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero hc (by simp)
      rw [hev₁, hev₂]
    have hcard_le : S.card ≤ (P₁ - P₂).natDegree :=
      le_trans (Multiset.card_le_card hS_roots) (Polynomial.card_roots' _)
    omega
  have h0_mem : 0 ∈ Finset.range p := Finset.mem_range.mpr hp.pos
  have hP₂_split : P₂ = (X - 1) * ∏ c ∈ (Finset.range p).erase 0, (X - C (ζ ^ c)) := by
    dsimp only [P₂]
    rw [← Finset.mul_prod_erase _ _ h0_mem]
    simp
  have hP₁_split : P₁ = (X - 1) * (∑ j ∈ Finset.range p, X ^ j) := by
    dsimp only [P₁]
    rw [mul_comm, geom_sum_mul]
  have hXm1_ne : (X - 1 : K[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
  have hquot : (∏ c ∈ (Finset.range p).erase 0, (X - C (ζ ^ c))) =
      ∑ j ∈ Finset.range p, X ^ j := by
    apply mul_left_cancel₀ hXm1_ne
    rw [← hP₂_split, ← hP₁_split, hP_eq]
  have heval := congrArg (Polynomial.eval (1 : K)) hquot
  rw [Polynomial.eval_prod, Polynomial.eval_finsetSum] at heval
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_pow,
    one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at heval
  rw [← heval]
  refine Finset.prod_bij (fun (b : ZMod p) _ => b.val) ?_ ?_ ?_ ?_
  · intro b hb
    have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_range.mpr b.val_lt⟩
    intro hval
    exact hb0 (by simpa using (ZMod.val_eq_zero b).mp hval)
  · intro b₁ _ b₂ _ hval
    exact ZMod.val_injective p hval
  · intro c hc
    have hc0 : c ≠ 0 := (Finset.mem_erase.mp hc).1
    have hclt : c < p := Finset.mem_range.mp (Finset.mem_erase.mp hc).2
    refine ⟨(c : ZMod p), Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ZMod.val_natCast_of_lt hclt⟩
    intro hzero
    have hv := congrArg ZMod.val hzero
    rw [ZMod.val_natCast_of_lt hclt, ZMod.val_zero] at hv
    exact hc0 hv
  · intro _ _; rfl

/-- Geometric sum over `ZMod p` of a non-trivial `p`-th root of unity vanishes. -/
theorem sum_zmod_pow_primitiveRoot_eq_zero {K : Type*} [Field K] {p : ℕ} [NeZero p]
    (hp : p.Prime) {η : K} (hη : IsPrimitiveRoot η p) :
    (∑ d : ZMod p, η ^ d.val) = 0 := by
  have hbij : (∑ d : ZMod p, η ^ d.val) = ∑ j ∈ Finset.range p, η ^ j := by
    refine Finset.sum_bij (fun (d : ZMod p) _ => d.val) ?_ ?_ ?_ ?_
    · intro d _; exact Finset.mem_range.mpr d.val_lt
    · intro d₁ _ d₂ _ h; exact ZMod.val_injective p h
    · intro j hj
      exact ⟨(j : ZMod p), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)⟩
    · intro _ _; rfl
  rw [hbij]
  exact hη.geom_sum_eq_zero hp.one_lt

/-! ## Augmentation-matched block-circulant transfer vector and exact determinant theorem -/

/-- The universal augmentation-matched block-circulant transfer vector on `G × ZMod p`:
* `(g, 0) ↦ v₁ g + (k - 2)`,
* `(g, 1) ↦ k + 1`,
* `(g, c) ↦ k` for `c ∉ {0, 1}`. -/
def transferVec {G : Type*} (p : ℕ) [NeZero p] (v₁ : G → ℤ) (k : ℤ) : G × ZMod p → ℤ :=
  fun x =>
    if x.2 = 0 then v₁ x.1 + (k - 2)
    else if x.2 = 1 then k + 1
    else k

/-- At `k = 1`, `transferVec p v₁ 1` preserves the augmentation-matching invariant
`∑ x, v x = |G × ZMod p|` whenever `∑ g, v₁ g = |G|` and `p ≥ 3`. -/
theorem sum_transferVec_one {G : Type*} [Fintype G] (p : ℕ) [NeZero p] (hp_odd : 3 ≤ p)
    (v₁ : G → ℤ) (hsum : ∑ g : G, v₁ g = (Fintype.card G : ℤ)) :
    ∑ x : G × ZMod p, transferVec p v₁ 1 x = (Fintype.card (G × ZMod p) : ℤ) := by
  have h01 : (0 : ZMod p) ≠ (1 : ZMod p) := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_zero, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)] at hv
    omega
  rw [Fintype.sum_prod_type_right]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ (1 : ZMod p)⟩)]
  have h_zero : ∑ g : G, transferVec p v₁ 1 (g, 0) = (Fintype.card G : ℤ) - (Fintype.card G : ℤ) := by
    simp [transferVec, Finset.sum_add_distrib, hsum]
  have h_one : ∑ g : G, transferVec p v₁ 1 (g, 1) = 2 * (Fintype.card G : ℤ) := by
    simp [transferVec, h01.symm]
    ring
  have h_rest : ∑ c ∈ (Finset.univ.erase (0 : ZMod p)).erase (1 : ZMod p),
      ∑ g : G, transferVec p v₁ 1 (g, c) = ((p - 2 : ℕ) : ℤ) * (Fintype.card G : ℤ) := by
    have hterm : ∀ c ∈ (Finset.univ.erase (0 : ZMod p)).erase (1 : ZMod p),
        ∑ g : G, transferVec p v₁ 1 (g, c) = (Fintype.card G : ℤ) := by
      intro c hc
      have hc1 : c ≠ 1 := (Finset.mem_erase.mp hc).1
      have hc0 : c ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
      simp [transferVec, hc0, hc1]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card, Nat.sub_sub,
      nsmul_eq_mul]
  rw [h_zero, h_one, h_rest, Fintype.card_prod, ZMod.card]
  have hp_sub : ((p - 2 : ℕ) : ℤ) = (p : ℤ) - 2 := Nat.cast_sub (by omega)
  rw [hp_sub]
  push_cast
  ring

/-- **Exact Augmentation-Matched Block-Circulant Group Determinant Theorem**:
For every finite additive group `G`, every odd prime `p`, every `v₁ : G → ℤ` with
`∑ g : G, v₁ g = |G|`, and every integer `k : ℤ`,
`groupDet (transferVec p v₁ k) = k * p^2 * (groupDet v₁)^p`. -/
private theorem groupDet_transferVec_eq_over_field {K : Type*} [Field K] [CharZero K]
    {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {p : ℕ} [NeZero p] (hp : p.Prime) (hp_odd : 3 ≤ p)
    {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    (v₁ : G → ℤ) (hsum : ∑ g : G, v₁ g = (Fintype.card G : ℤ)) (k : ℤ) :
    groupDet (transferVec p v₁ k) = k * (p : ℤ) ^ 2 * (groupDet v₁) ^ p := by
  classical
  have hζ_pow_mod : ∀ n : ℕ, ζ ^ (n % p) = ζ ^ n := by
    intro n
    conv_rhs => rw [← Nat.div_add_mod n p, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  have hζ_add : ∀ a b : ZMod p, ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val := by
    intro a b
    rw [ZMod.val_add, hζ_pow_mod, pow_add]
  have hζ_mul : ∀ a b : ZMod p, ζ ^ (a * b).val = (ζ ^ a.val) ^ b.val := by
    intro a b
    rw [ZMod.val_mul, hζ_pow_mod, pow_mul]
  have h01 : (0 : ZMod p) ≠ (1 : ZMod p) := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_zero, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)] at hv
    omega
  let M_K : Matrix (G × ZMod p) (G × ZMod p) K :=
    (groupMatrix (transferVec p v₁ k)).map (Int.castRingHom K)
  let M₁_K : Matrix G G K := (groupMatrix v₁).map (Int.castRingHom K)
  have hM₁_det : M₁_K.det = ((groupDet v₁ : ℤ) : K) := by
    simpa [M₁_K, groupDet] using (RingHom.map_det (Int.castRingHom K) (groupMatrix v₁)).symm
  have hM_det : M_K.det = ((groupDet (transferVec p v₁ k) : ℤ) : K) := by
    simpa [M_K, groupDet] using
      (RingHom.map_det (Int.castRingHom K) (groupMatrix (transferVec p v₁ k))).symm
  have hM₁_row : ∀ g : G, ∑ h : G, M₁_K g h = (Fintype.card G : K) := by
    intro g
    have hr := congrArg (Int.cast : ℤ → K) (groupMatrix_row_sum v₁ g)
    rw [hsum, Int.cast_natCast, Int.cast_sum] at hr
    simpa [M₁_K, eq_intCast] using hr
  let F_mat : Matrix (G × ZMod p) (G × ZMod p) K :=
    Matrix.of fun x y => if x.1 = y.1 then ζ ^ (x.2 * y.2).val else 0
  let F_inv : Matrix (G × ZMod p) (G × ZMod p) K :=
    Matrix.of fun x y => if x.1 = y.1 then ζ ^ (-(x.2 * y.2)).val else 0
  have hF_prod : F_inv * F_mat = (p : K) • (1 : Matrix (G × ZMod p) (G × ZMod p) K) := by
    ext ⟨g₁, b₁⟩ ⟨g₂, b₂⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    by_cases hg : g₁ = g₂
    · subst hg
      rw [Finset.sum_eq_single g₁]
      · by_cases hb : b₁ = b₂
        · subst hb
          simp only [F_inv, F_mat, Matrix.of_apply, ↓reduceIte, Matrix.smul_apply,
            Matrix.one_apply_eq, smul_eq_mul, mul_one]
          have hterm : ∀ c : ZMod p, ζ ^ (-(b₁ * c)).val * ζ ^ (c * b₁).val = 1 := by
            intro c
            rw [← hζ_add, mul_comm c b₁, neg_add_cancel, ZMod.val_zero, pow_zero]
          simp [hterm]
        · have hne_pair : (g₁, b₁) ≠ (g₁, b₂) := fun h => hb (congrArg Prod.snd h)
          simp only [F_inv, F_mat, Matrix.of_apply, ↓reduceIte, Matrix.smul_apply,
            Matrix.one_apply_ne hne_pair, smul_eq_mul, mul_zero]
          have hsub_ne : b₂ - b₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hb)
          have hcop : Nat.Coprime (b₂ - b₁).val p := by
            refine (hp.coprime_iff_not_dvd.mpr fun hdvd => ?_).symm
            have hpos : 0 < (b₂ - b₁).val :=
              Nat.pos_of_ne_zero fun hz => hsub_ne ((ZMod.val_eq_zero _).mp hz)
            have := Nat.le_of_dvd hpos hdvd
            have := (b₂ - b₁).val_lt
            omega
          let η : K := ζ ^ (b₂ - b₁).val
          have hη : IsPrimitiveRoot η p := hζ.pow_of_coprime _ hcop
          have hterm : ∀ c : ZMod p,
              ζ ^ (-(b₁ * c)).val * ζ ^ (c * b₂).val = η ^ c.val := by
            intro c
            rw [← hζ_add, show -(b₁ * c) + c * b₂ = (b₂ - b₁) * c by ring, hζ_mul]
          simp_rw [hterm]
          exact sum_zmod_pow_primitiveRoot_eq_zero hp hη
      · intro x _ hxg
        have hgx : g₁ ≠ x := Ne.symm hxg
        simp [F_inv, hgx]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ g₁))
    · have hzero : ∀ x : G, ∑ c : ZMod p, F_inv (g₁, b₁) (x, c) * F_mat (x, c) (g₂, b₂) = 0 := by
        intro x
        by_cases hx : g₁ = x
        · subst hx; simp [F_mat, hg]
        · simp [F_inv, hx]
      have hne_pair : (g₁, b₁) ≠ (g₂, b₂) := fun h => hg (congrArg Prod.fst h)
      simp [hzero, Matrix.one_apply_ne hne_pair]
  have hF_det_ne : F_mat.det ≠ 0 := by
    intro hdet0
    have hmul := congrArg Matrix.det hF_prod
    rw [Matrix.det_mul, hdet0, mul_zero, Matrix.det_smul, Matrix.det_one, mul_one] at hmul
    have hcard_pos : 0 < Fintype.card (G × ZMod p) := Fintype.card_pos_iff.mpr ⟨(0, 0)⟩
    have hp_ne : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    exact pow_ne_zero _ hp_ne hmul.symm
  let B : ZMod p → Matrix G G K := fun b =>
    Matrix.of fun g h =>
      ∑ d : ZMod p, ((transferVec p v₁ k (g - h, d) : ℤ) : K) * ζ ^ (-(d * b)).val
  have hintertwine : M_K * F_mat = F_mat * Matrix.blockDiagonal B := by
    ext ⟨g, a⟩ ⟨h, b⟩
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hL : ∑ x : G, ∑ c : ZMod p, M_K (g, a) (x, c) * F_mat (x, c) (h, b) =
        ∑ c : ZMod p, ((transferVec p v₁ k (g - h, a - c) : ℤ) : K) * ζ ^ (c * b).val := by
      rw [Finset.sum_eq_single h]
      · simp [M_K, groupMatrix, F_mat]
      · intro x _ hxh; simp [F_mat, hxh]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ h))
    have hR : ∑ x : G, ∑ c : ZMod p, F_mat (g, a) (x, c) * Matrix.blockDiagonal B (x, c) (h, b) =
        ζ ^ (a * b).val * B b g h := by
      rw [Finset.sum_eq_single g]
      · rw [Finset.sum_eq_single b]
        · simp [F_mat, Matrix.blockDiagonal]
        · intro c _ hcb; simp [Matrix.blockDiagonal, hcb]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ b))
      · intro x _ hxg
        have hgx : g ≠ x := Ne.symm hxg
        simp [F_mat, hgx]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ g))
    rw [hL, hR]
    dsimp only [B, Matrix.of_apply]
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.subLeft a)
      (fun c => ((transferVec p v₁ k (g - h, a - c) : ℤ) : K) * ζ ^ (c * b).val)
      (fun d => ζ ^ (a * b).val * (((transferVec p v₁ k (g - h, d) : ℤ) : K) * ζ ^ (-(d * b)).val))
      fun c => ?_
    change ((transferVec p v₁ k (g - h, a - c) : ℤ) : K) * ζ ^ (c * b).val =
      ζ ^ (a * b).val * (((transferVec p v₁ k (g - h, a - c) : ℤ) : K) * ζ ^ (-((a - c) * b)).val)
    have hexp : ζ ^ (a * b).val * ζ ^ (-((a - c) * b)).val = ζ ^ (c * b).val := by
      rw [← hζ_add, show a * b + -((a - c) * b) = c * b by ring]
    calc
      ((transferVec p v₁ k (g - h, a - c) : ℤ) : K) * ζ ^ (c * b).val
        = ((transferVec p v₁ k (g - h, a - c) : ℤ) : K) *
            (ζ ^ (a * b).val * ζ ^ (-((a - c) * b)).val) := by rw [hexp]
      _ = ζ ^ (a * b).val *
            (((transferVec p v₁ k (g - h, a - c) : ℤ) : K) * ζ ^ (-((a - c) * b)).val) := by ring
  have hM_eq_B : M_K.det = ∏ b : ZMod p, (B b).det := by
    apply mul_right_cancel₀ hF_det_ne
    have hdet := congrArg Matrix.det hintertwine
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_blockDiagonal] at hdet
    simpa [mul_comm] using hdet
  have hB0 : (B 0).det = (k : K) * (p : K) * ((groupDet v₁ : ℤ) : K) := by
    have hB0_mat : B 0 = Matrix.of (fun g h => M₁_K g h + ((p : K) * (k : K) - 1)) := by
      ext g h
      dsimp only [B, M₁_K, groupMatrix, Matrix.map_apply, Matrix.of_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ (1 : ZMod p)⟩)]
      have hrest : ∑ d ∈ (Finset.univ.erase (0 : ZMod p)).erase (1 : ZMod p),
          ((transferVec p v₁ k (g - h, d) : ℤ) : K) * ζ ^ (-(d * 0)).val =
            ((p - 2 : ℕ) : K) * (k : K) := by
        have ht : ∀ d ∈ (Finset.univ.erase (0 : ZMod p)).erase (1 : ZMod p),
            ((transferVec p v₁ k (g - h, d) : ℤ) : K) * ζ ^ (-(d * 0)).val = (k : K) := by
          intro d hd
          have hd1 : d ≠ 1 := (Finset.mem_erase.mp hd).1
          have hd0 : d ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1
          simp [transferVec, hd0, hd1]
        rw [Finset.sum_congr rfl ht, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card, Nat.sub_sub,
          nsmul_eq_mul]
      rw [hrest]
      have hp_sub : ((p - 2 : ℕ) : K) = (p : K) - 2 := by
        rw [Nat.cast_sub (by omega)]; norm_num
      simp only [transferVec, ↓reduceIte, h01.symm, mul_zero, neg_zero, ZMod.val_zero, pow_zero,
        mul_one, hp_sub, eq_intCast]
      push_cast
      ring
    rw [hB0_mat, det_add_const_of_row_sum_eq_card M₁_K _ hM₁_row, hM₁_det]
    ring
  have hBb : ∀ b ∈ Finset.univ.erase (0 : ZMod p),
      (B b).det = -(1 - ζ ^ (-b).val) * ((groupDet v₁ : ℤ) : K) := by
    intro b hb
    have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
    have hneg_ne : -b ≠ 0 := neg_ne_zero.mpr hb0
    have hcop : Nat.Coprime (-b).val p := by
      refine (hp.coprime_iff_not_dvd.mpr fun hdvd => ?_).symm
      have hpos : 0 < (-b).val :=
        Nat.pos_of_ne_zero fun hz => hneg_ne ((ZMod.val_eq_zero _).mp hz)
      have := Nat.le_of_dvd hpos hdvd
      have := (-b).val_lt
      omega
    let η : K := ζ ^ (-b).val
    have hη : IsPrimitiveRoot η p := hζ.pow_of_coprime _ hcop
    have hsum_η : ∑ d : ZMod p, η ^ d.val = 0 := sum_zmod_pow_primitiveRoot_eq_zero hp hη
    have hBb_mat : B b = Matrix.of (fun g h => M₁_K g h + (η - 2)) := by
      ext g h
      dsimp only [B, M₁_K, groupMatrix, Matrix.map_apply, Matrix.of_apply]
      have hterm : ∀ d : ZMod p,
          ((transferVec p v₁ k (g - h, d) : ℤ) : K) * ζ ^ (-(d * b)).val =
            (k : K) * η ^ d.val +
              (if d = 0 then ((v₁ (g - h) : K) - 2) else if d = 1 then 1 else 0) * η ^ d.val := by
        intro d
        have hpow : ζ ^ (-(d * b)).val = η ^ d.val := by
          rw [show -(d * b) = (-b) * d by ring, hζ_mul]
        rw [hpow]
        by_cases hd0 : d = 0
        · subst hd0; simp [transferVec]; ring
        · by_cases hd1 : d = 1
          · subst hd1; simp [transferVec, h01.symm]; ring
          · simp [transferVec, hd0, hd1]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_η, mul_zero, zero_add]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ (1 : ZMod p)⟩)]
      have hrest : ∑ d ∈ (Finset.univ.erase (0 : ZMod p)).erase (1 : ZMod p),
          (if d = 0 then ((v₁ (g - h) : K) - 2) else if d = 1 then (1 : K) else 0) * η ^ d.val = 0 := by
        refine Finset.sum_eq_zero fun d hd => ?_
        have hd1 : d ≠ 1 := (Finset.mem_erase.mp hd).1
        have hd0 : d ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1
        simp [hd0, hd1]
      rw [hrest, add_zero]
      have hval1 : (1 : ZMod p).val = 1 := by
        rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
      simp [h01.symm, hval1, eq_intCast]
      ring
    rw [hBb_mat, det_add_const_of_row_sum_eq_card M₁_K _ hM₁_row, hM₁_det]
    ring
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : ZMod p)), hB0,
    Finset.prod_congr rfl hBb] at hM_eq_B
  have hprod_split :
      (∏ b ∈ Finset.univ.erase (0 : ZMod p),
        (-(1 - ζ ^ (-b).val) * ((groupDet v₁ : ℤ) : K))) =
        (∏ b ∈ Finset.univ.erase (0 : ZMod p), (-1 : K)) *
          ((∏ b ∈ Finset.univ.erase (0 : ZMod p), (1 - ζ ^ (-b).val)) *
            (∏ b ∈ Finset.univ.erase (0 : ZMod p), ((groupDet v₁ : ℤ) : K))) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun b _ => by ring
  have hcard_erase : (Finset.univ.erase (0 : ZMod p)).card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hsign : (∏ b ∈ Finset.univ.erase (0 : ZMod p), (-1 : K)) = 1 := by
    rw [Finset.prod_const, hcard_erase]
    have hp_odd_mod : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
    have heven : Even (p - 1) := ⟨(p - 1) / 2, by omega⟩
    exact heven.neg_one_pow
  have hneg_bij : (∏ b ∈ Finset.univ.erase (0 : ZMod p), (1 - ζ ^ (-b).val)) =
      (∏ c ∈ Finset.univ.erase (0 : ZMod p), (1 - ζ ^ c.val)) := by
    refine Finset.prod_bij (fun b _ => -b) ?_ ?_ ?_ ?_
    · intro b hb
      exact Finset.mem_erase.mpr ⟨neg_ne_zero.mpr (Finset.mem_erase.mp hb).1, Finset.mem_univ _⟩
    · intro b₁ _ b₂ _ h; exact neg_injective h
    · intro c hc
      exact ⟨-c, Finset.mem_erase.mpr ⟨neg_ne_zero.mpr (Finset.mem_erase.mp hc).1,
        Finset.mem_univ _⟩, neg_neg c⟩
    · intro _ _; rfl
  have hprod_det : (∏ b ∈ Finset.univ.erase (0 : ZMod p), ((groupDet v₁ : ℤ) : K)) =
      ((groupDet v₁ : ℤ) : K) ^ (p - 1) := by
    rw [Finset.prod_const, hcard_erase]
  rw [hprod_split, hsign, one_mul, hneg_bij, prod_one_sub_pow_primitiveRoot hp hζ, hprod_det]
    at hM_eq_B
  have hpow_p : ∀ x : K, x * x ^ (p - 1) = x ^ p := by
    intro x
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hp.pos]
  have hfinal_K : ((groupDet (transferVec p v₁ k) : ℤ) : K) =
      ((k * (p : ℤ) ^ 2 * (groupDet v₁) ^ p : ℤ) : K) := by
    rw [← hM_det, hM_eq_B]
    calc
      (k : K) * (p : K) * ((groupDet v₁ : ℤ) : K) * ((p : K) * ((groupDet v₁ : ℤ) : K) ^ (p - 1))
        = (k : K) * (p : K) ^ 2 * (((groupDet v₁ : ℤ) : K) * ((groupDet v₁ : ℤ) : K) ^ (p - 1)) := by ring
      _ = (k : K) * (p : K) ^ 2 * ((groupDet v₁ : ℤ) : K) ^ p := by rw [hpow_p]
      _ = ((k * (p : ℤ) ^ 2 * (groupDet v₁) ^ p : ℤ) : K) := by push_cast; ring
  exact Int.cast_injective hfinal_K

/-- Existence of a characteristic-zero field extension of `ℚ` containing a primitive `p`-th root
of unity, obtained directly as the splitting field of `cyclotomic p ℚ`. -/
theorem exists_charZero_primitiveRoot (p : ℕ) (hp : p.Prime) :
    ∃ ζ : (Polynomial.cyclotomic p ℚ).SplittingField, IsPrimitiveRoot ζ p := by
  have : NeZero (p : (Polynomial.cyclotomic p ℚ).SplittingField) :=
    ⟨Nat.cast_ne_zero.mpr hp.ne_zero⟩
  have hdeg_ne : (Polynomial.cyclotomic p ℚ).degree ≠ 0 :=
    (Polynomial.degree_cyclotomic_pos p ℚ hp.pos).ne'
  obtain ⟨ζ, hζ⟩ := Polynomial.Splits.exists_eval_eq_zero
    (Polynomial.SplittingField.splits (Polynomial.cyclotomic p ℚ))
    (by rwa [Polynomial.degree_map])
  rw [Polynomial.eval_map, ← Polynomial.eval_map, ← Polynomial.IsRoot.def,
    Polynomial.map_cyclotomic, Polynomial.isRoot_cyclotomic_iff] at hζ
  exact ⟨ζ, hζ⟩

/-- **Exact Augmentation-Matched Block-Circulant Group Determinant Theorem**:
For every finite additive group `G`, every odd prime `p`, every `v₁ : G → ℤ` with
`∑ g : G, v₁ g = |G|`, and every integer `k : ℤ`,
`groupDet (transferVec p v₁ k) = k * p^2 * (groupDet v₁)^p`. -/
theorem groupDet_transferVec_eq {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {p : ℕ} [NeZero p] (hp : p.Prime) (hp_odd : 3 ≤ p)
    (v₁ : G → ℤ) (hsum : ∑ g : G, v₁ g = (Fintype.card G : ℤ)) (k : ℤ) :
    groupDet (transferVec p v₁ k) = k * (p : ℤ) ^ 2 * (groupDet v₁) ^ p := by
  obtain ⟨ζ, hζ⟩ := exists_charZero_primitiveRoot p hp
  exact groupDet_transferVec_eq_over_field hp hp_odd hζ v₁ hsum k

/-! ## Inductive multi-rank full-tail transfer across `ElemAbelianGroup p n` (`n ≥ 3`) -/

/-- Additive equivalence `C_p^{d + 1} ≃+ C_p^d × C_p` splitting off the last coordinate. -/
def elemAbelianSuccAddEquiv (p d : ℕ) :
    ElemAbelianGroup p (d + 1) ≃+ ElemAbelianGroup p d × ZMod p where
  toFun f := (Fin.init f, f (Fin.last d))
  invFun x := Fin.snoc x.1 x.2
  left_inv f := Fin.snoc_init_self f
  right_inv x := by ext <;> simp
  map_add' f g := by
    ext i
    · simp [Fin.init]
    · simp

/-- Inductive higher-rank full-tail exponent `E_{m+2} = p^m * e₂ + 2 * ((p^m - 1) / (p - 1))`
obtained after `m` augmentation-matched transfer steps starting from rank-2 exponent `e₂`. -/
def higherRankTransferExponent (p e₂ m : ℕ) : ℕ :=
  p ^ m * e₂ + 2 * ((p ^ m - 1) / (p - 1))

theorem higherRankTransferExponent_zero (p e₂ : ℕ) :
    higherRankTransferExponent p e₂ 0 = e₂ := by
  simp [higherRankTransferExponent]

private theorem sub_one_dvd_pow_sub_one {p : ℕ} (hp : 2 ≤ p) :
    ∀ m : ℕ, (p - 1) ∣ (p ^ m - 1)
  | 0 => ⟨0, by simp⟩
  | m + 1 => by
    obtain ⟨q, hq⟩ := sub_one_dvd_pow_sub_one hp m
    refine ⟨p * q + 1, ?_⟩
    have hpow_pos : 1 ≤ p ^ m := Nat.one_le_pow m p (by omega)
    have hp_le : p ≤ p * p ^ m := le_mul_of_one_le_right (by omega) hpow_pos
    calc
      p ^ (m + 1) - 1 = p * (p ^ m - 1) + (p - 1) := by
        rw [pow_succ', Nat.mul_sub_left_distrib, mul_one]; omega
      _ = p * ((p - 1) * q) + (p - 1) := by rw [hq]
      _ = (p - 1) * (p * q + 1) := by ring

theorem higherRankTransferExponent_succ {p : ℕ} (hp : 2 ≤ p) (e₂ m : ℕ) :
    higherRankTransferExponent p e₂ (m + 1) =
      p * higherRankTransferExponent p e₂ m + 2 := by
  unfold higherRankTransferExponent
  have hpow_pos : 1 ≤ p ^ m := Nat.one_le_pow m p (by omega)
  have hdvd : (p - 1) ∣ (p ^ m - 1) := sub_one_dvd_pow_sub_one hp m
  set q := (p ^ m - 1) / (p - 1)
  have hq : (p - 1) * q = p ^ m - 1 := Nat.mul_div_cancel' hdvd
  have hnext : p ^ (m + 1) - 1 = (p - 1) * (p * q + 1) := by
    calc
      p ^ (m + 1) - 1 = p * (p ^ m - 1) + (p - 1) := by
        rw [pow_succ', Nat.mul_sub_left_distrib, mul_one]
        have hp_le : p ≤ p * p ^ m := le_mul_of_one_le_right (by omega) hpow_pos
        omega
      _ = p * ((p - 1) * q) + (p - 1) := by rw [hq]
      _ = (p - 1) * (p * q + 1) := by ring
  have hdiv_next : (p ^ (m + 1) - 1) / (p - 1) = p * q + 1 := by
    rw [hnext, Nat.mul_div_right _ (by omega)]
  rw [hdiv_next, pow_succ']
  ring

/-- Inductive propagation of an augmentation-matched `C_p^2` witness (`∑ v = p^2`,
`groupDet v = p^{e₂}`) to augmentation-matched `C_p^{m + 2}` witnesses for all `m : ℕ`. -/
theorem exists_augmentation_matched_witness_higher_rank {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp_odd : 3 ≤ p) {e₂ : ℕ}
    (v₂ : ElemAbelianGroup p 2 → ℤ)
    (hsum₂ : ∑ x : ElemAbelianGroup p 2, v₂ x = (Fintype.card (ElemAbelianGroup p 2) : ℤ))
    (hdet₂ : groupDet v₂ = (p : ℤ) ^ e₂) :
    ∀ m : ℕ, ∃ v : ElemAbelianGroup p (m + 2) → ℤ,
      (∑ x : ElemAbelianGroup p (m + 2), v x = (Fintype.card (ElemAbelianGroup p (m + 2)) : ℤ)) ∧
      groupDet v = (p : ℤ) ^ higherRankTransferExponent p e₂ m := by
  intro m
  induction m with
  | zero =>
    exact ⟨v₂, hsum₂, by simpa [higherRankTransferExponent_zero] using hdet₂⟩
  | succ m ih =>
    rcases ih with ⟨vm, hsum_m, hdet_m⟩
    let e := elemAbelianSuccAddEquiv p (m + 2)
    let w : ElemAbelianGroup p (m + 2) × ZMod p → ℤ := transferVec p vm 1
    refine ⟨w ∘ e, ?_, ?_⟩
    · have hsum_w := sum_transferVec_one p hp_odd vm hsum_m
      have heq_sum : ∑ x : ElemAbelianGroup p (m + 3), (w ∘ e) x =
          ∑ y : ElemAbelianGroup p (m + 2) × ZMod p, w y :=
        Fintype.sum_equiv e.toEquiv (fun x => w (e x)) w (fun _ => rfl)
      rw [heq_sum, hsum_w, Fintype.card_congr e.toEquiv]
    · rw [groupDet_comp_addEquiv e w, groupDet_transferVec_eq hp hp_odd vm hsum_m 1,
        hdet_m, one_mul, ← pow_mul, mul_comm (higherRankTransferExponent p e₂ m) p,
        ← pow_add, add_comm 2, ← higherRankTransferExponent_succ (by omega) e₂ m]

/-- **Universal Higher-Rank Full-Tail Realization from a Rank-2 Augmentation-Matched Witness**:
Whenever `v₂ : C_p^2 → ℤ` satisfies `∑ v₂ = p^2` and `groupDet v₂ = p^{e₂}` for an odd prime `p`,
every rank `n ≥ 3` satisfies
`p^{p^{n - 2} * e₂ + 2 * ((p^{n - 2} - 1) / (p - 1))} ℤ ⊆ S(C_p^n)`. -/
theorem higherRank_full_tail_from_rank2_witness {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp_odd : 3 ≤ p) {e₂ : ℕ}
    (v₂ : ElemAbelianGroup p 2 → ℤ)
    (hsum₂ : ∑ x : ElemAbelianGroup p 2, v₂ x = (Fintype.card (ElemAbelianGroup p 2) : ℤ))
    (hdet₂ : groupDet v₂ = (p : ℤ) ^ e₂)
    {n : ℕ} (hn : 3 ≤ n) (k : ℤ) :
    ((p : ℤ) ^ (p ^ (n - 2) * e₂ + 2 * ((p ^ (n - 2) - 1) / (p - 1))) * k) ∈
      groupDetSet (ElemAbelianGroup p n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  obtain ⟨vm, hsum_m, hdet_m⟩ :=
    exists_augmentation_matched_witness_higher_rank hp hp_odd v₂ hsum₂ hdet₂ m
  let e := elemAbelianSuccAddEquiv p (m + 2)
  let w : ElemAbelianGroup p (m + 2) × ZMod p → ℤ := transferVec p vm k
  refine ⟨w ∘ e, ?_⟩
  rw [groupDet_comp_addEquiv e w, groupDet_transferVec_eq hp hp_odd vm hsum_m k,
    hdet_m, ← pow_mul, mul_comm (higherRankTransferExponent p e₂ m) p]
  have hsub : m + 3 - 2 = m + 1 := by omega
  rw [hsub]
  calc
    k * (p : ℤ) ^ 2 * (p : ℤ) ^ (p * higherRankTransferExponent p e₂ m)
      = ((p : ℤ) ^ (p * higherRankTransferExponent p e₂ m) * (p : ℤ) ^ 2) * k := by ring
    _ = (p : ℤ) ^ higherRankTransferExponent p e₂ (m + 1) * k := by
        rw [← pow_add, ← higherRankTransferExponent_succ (by omega) e₂ m]
    _ = (p : ℤ) ^ (p ^ (m + 1) * e₂ + 2 * ((p ^ (m + 1) - 1) / (p - 1))) * k := rfl

end TruthMines.VandiverBernoulliGroupDeterminants
