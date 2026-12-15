import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TruthMines.PadicQuinticArtin.LinearPolynomialAlgebra
import TruthMines.PadicQuinticArtin.WarningTheorem

/-!
# Projective Zero-Clique Extraction for Nonsingular-Zero-Free Quintics over `𝔽₇`

Given a nonzero homogeneous quintic form `f : MvPolynomial (Fin N) (ZMod 7)` with no nonsingular
zero in `Fin N → ZMod 7` whose maximal zero subspace `V` has dimension `s` with `s + 6 ≤ N`, this
module extracts a 5-element projective zero clique `z : Fin 5 → Fin N → ZMod 7` with
`eval (z i) f = 0` and `¬ SpanVanishes f (z i) (z j)` for all `i ≠ j`:

1. **Rectangular linear pullback** (`pullbackCols`): pulls back `f` along `K` vectors
   `z : Fin K → Fin N → R` to `MvPolynomial (Fin K) R`, preserving homogeneity of degree `5` and
   absence of nonsingular zeros via the multivariate chain rule.
2. **Triangle vanishing lemma** (`triangle_span_vanishes`): if `f` vanishes on `span {p₁, p₂}`,
   `span {p₁, p₃}`, and `span {p₂, p₃}`, then every degree-5 monomial in the 3-variable pullback
   has degree `≤ 1` in at least one variable (`2 + 2 + 2 = 6 > 5`), so subspace 1-jet vanishing
   forces `f` to vanish identically on `span {p₁, p₂, p₃}`.
3. **Partner submodule** (`partnerSubmodule`): for any zero subspace `W` and zero `z` of `f`,
   `{ w ∈ W | SpanVanishes f w z }` is a linear submodule of `W`, and is a strict proper submodule
   whenever `W` is inclusion-maximal among zero subspaces of `f` and `z ∉ W`.
4. **Inclusion-maximal zero subspaces and 5-zero clique** (`exists_five_zero_clique`): using
   Warning's Second Theorem (`|Z(f)| ≥ 7^(s + 1)`), we construct 5 pairwise distinct
   inclusion-maximal zero subspaces `W₀, …, W₄` and select `zₖ ∈ Wₖ` avoiding 4 proper submodules
   (`1 + 4(7^(r - 1) - 1) < 7^r`), yielding a 5-element zero clique whose pullback satisfies
   `IsTournamentQuintic 5`.
-/

set_option autoImplicit false

namespace TruthMines.PadicQuinticArtin

open Finset MvPolynomial

instance : Fact (Nat.Prime 7) := ⟨by decide⟩

section RectangularPullback

variable {R : Type*} [CommRing R]

/-- Rectangular linear pullback of `P : MvPolynomial (Fin N) R` along `K` vectors
`z : Fin K → Fin N → R`, sending `x : Fin K → R` to `P(∑ j, x j • z j)`. -/
noncomputable def pullbackCols {N K : ℕ} (z : Fin K → Fin N → R)
    (P : MvPolynomial (Fin N) R) : MvPolynomial (Fin K) R :=
  eval₂ C (fun i : Fin N => ∑ j : Fin K, C (z j i) * X j) P

/-- Ring-homomorphism wrapper for `pullbackCols`. -/
noncomputable def pullbackColsHom {N K : ℕ} (z : Fin K → Fin N → R) :
    MvPolynomial (Fin N) R →+* MvPolynomial (Fin K) R :=
  eval₂Hom C (fun i : Fin N => ∑ j : Fin K, C (z j i) * X j)

lemma pullbackCols_eq_hom {N K : ℕ} (z : Fin K → Fin N → R)
    (P : MvPolynomial (Fin N) R) :
    pullbackCols z P = pullbackColsHom z P := rfl

@[simp]
lemma pullbackCols_zero {N K : ℕ} (z : Fin K → Fin N → R) :
    pullbackCols z (0 : MvPolynomial (Fin N) R) = 0 :=
  map_zero (pullbackColsHom z)

@[simp]
lemma pullbackCols_C {N K : ℕ} (z : Fin K → Fin N → R) (c : R) :
    pullbackCols z (C c) = C c := by
  simp [pullbackCols]

@[simp]
lemma pullbackCols_X {N K : ℕ} (z : Fin K → Fin N → R) (i : Fin N) :
    pullbackCols z (X i) = ∑ j : Fin K, C (z j i) * X j := by
  simp [pullbackCols]

lemma pullbackCols_add {N K : ℕ} (z : Fin K → Fin N → R)
    (P Q : MvPolynomial (Fin N) R) :
    pullbackCols z (P + Q) = pullbackCols z P + pullbackCols z Q :=
  map_add (pullbackColsHom z) P Q

lemma pullbackCols_mul {N K : ℕ} (z : Fin K → Fin N → R)
    (P Q : MvPolynomial (Fin N) R) :
    pullbackCols z (P * Q) = pullbackCols z P * pullbackCols z Q :=
  map_mul (pullbackColsHom z) P Q

lemma eval_pullbackCols {N K : ℕ} (z : Fin K → Fin N → R)
    (P : MvPolynomial (Fin N) R) (x : Fin K → R) :
    eval x (pullbackCols z P) = eval (∑ j : Fin K, x j • z j) P := by
  unfold pullbackCols
  rw [eval_eval₂]
  have h1 : (eval x).comp C = RingHom.id R := by ext r; simp
  have h2 : (fun i : Fin N => eval x (∑ j : Fin K, C (z j i) * X j)) =
      (∑ j : Fin K, x j • z j) := by
    ext i
    simp [map_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [h1, h2]
  exact eval₂_id P

lemma eval_pullbackCols_single {N K : ℕ} [DecidableEq (Fin K)]
    (z : Fin K → Fin N → R) (P : MvPolynomial (Fin N) R) (j : Fin K) :
    eval (Pi.single j (1 : R)) (pullbackCols z P) = eval (z j) P := by
  rw [eval_pullbackCols]
  have hsum : (∑ k : Fin K, (Pi.single j (1 : R) : Fin K → R) k • z k) = z j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [Pi.single_eq_of_ne hkj]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  rw [hsum]

lemma pullbackCols_isHomogeneous {N K d : ℕ} (z : Fin K → Fin N → R)
    {P : MvPolynomial (Fin N) R} (hP : P.IsHomogeneous d) :
    (pullbackCols z P).IsHomogeneous d := by
  classical
  rw [P.as_sum, pullbackCols_eq_hom, map_sum]
  refine IsHomogeneous.sum _ _ d fun m hm => ?_
  have hdeg : (∑ i : Fin N, m i) = d :=
    (finsupp_weight_one_eq_sum m).symm.trans (hP (mem_support_iff.mp hm))
  unfold pullbackColsHom
  rw [eval₂Hom_monomial,
    Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
  have hprod : (∏ i : Fin N, (∑ j : Fin K, C (z j i) * X j) ^ m i).IsHomogeneous d := by
    rw [← hdeg]
    refine IsHomogeneous.prod _ _ (fun i => m i) fun i _ => ?_
    have hlin : (∑ j : Fin K, C (z j i) * X j).IsHomogeneous 1 :=
      IsHomogeneous.sum _ _ 1 fun j _ => isHomogeneous_C_mul_X (z j i) j
    simpa only [one_mul] using hlin.pow (m i)
  exact hprod.C_mul (P.coeff m)

lemma pderiv_pullbackCols {N K : ℕ} (z : Fin K → Fin N → R)
    (P : MvPolynomial (Fin N) R) (j : Fin K) :
    pderiv j (pullbackCols z P) = ∑ i : Fin N, C (z j i) * pullbackCols z (pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
      simp
  | add P₁ P₂ ih₁ ih₂ =>
      simp only [pullbackCols_add, map_add, ih₁, ih₂, ← Finset.sum_add_distrib, mul_add]
  | mul_X Q k ih =>
      rw [pullbackCols_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih]
      have hX_der : pderiv j (pullbackCols z (X k)) = C (z j k) := by
        rw [pullbackCols_X, map_sum]
        have hterm : ∀ l : Fin K, pderiv j (C (z l k) * X l) = if l = j then C (z l k) else 0 := by
          intro l
          rw [Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
          by_cases hlj : l = j
          · subst hlj; simp
          · simp [hlj]
        simp [hterm]
      rw [hX_der]
      have hRHS :
          (∑ i : Fin N, C (z j i) * pullbackCols z (pderiv i (Q * X k))) =
            pullbackCols z Q * C (z j k) +
              pullbackCols z (X k) * (∑ i : Fin N, C (z j i) * pullbackCols z (pderiv i Q)) := by
        have hsplit : ∀ i : Fin N,
            C (z j i) * pullbackCols z (pderiv i (Q * X k)) =
              (if i = k then pullbackCols z Q * C (z j i) else 0) +
                pullbackCols z (X k) * (C (z j i) * pullbackCols z (pderiv i Q)) := by
          intro i
          rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul, pullbackCols_add,
            pullbackCols_mul, pullbackCols_mul]
          by_cases hik : i = k
          · subst hik
            simp only [Pi.single_eq_same, map_one, pullbackCols_eq_hom, mul_one, ite_true, mul_add]
            congr 1
            · rw [mul_comm]
            · rw [← mul_assoc, mul_comm (C (z j i)) ((pullbackColsHom z) (X i)), mul_assoc]
          · have hki : k ≠ i := Ne.symm hik
            simp only [hik, ite_false, zero_add, Pi.single_eq_of_ne hki,
              pullbackCols_zero, mul_zero, zero_add]
            rw [← mul_assoc, mul_comm (C (z j i)) (pullbackCols z (X k)), mul_assoc]
        simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
          ← Finset.mul_sum]
      exact hRHS.symm

lemma pullbackCols_singular_of_singular {N K : ℕ} (z : Fin K → Fin N → R)
    {P : MvPolynomial (Fin N) R}
    (hP_sing : ∀ y : Fin N → R, eval y P = 0 → ∀ i : Fin N, eval y (pderiv i P) = 0) :
    ∀ x : Fin K → R, eval x (pullbackCols z P) = 0 →
      ∀ j : Fin K, eval x (pderiv j (pullbackCols z P)) = 0 := by
  intro x hx j
  rw [eval_pullbackCols] at hx
  rw [pderiv_pullbackCols, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_mul, eval_C, eval_pullbackCols, hP_sing _ hx i, mul_zero]

lemma rename_pullbackCols {N K : ℕ} (σ : Equiv.Perm (Fin K))
    (z : Fin K → Fin N → R) (P : MvPolynomial (Fin N) R) :
    rename σ (pullbackCols z P) = pullbackCols (z ∘ σ.symm) P := by
  have h : (rename σ).toRingHom.comp (pullbackColsHom z) = pullbackColsHom (z ∘ σ.symm) := by
    apply ringHom_ext
    · intro c; simp [pullbackColsHom]
    · intro i
      simp only [RingHom.coe_comp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Function.comp_apply,
        pullbackColsHom, eval₂Hom_X', map_sum, map_mul, rename_C, rename_X]
      refine (Finset.sum_congr rfl fun j _ => ?_).trans
        (Equiv.sum_comp σ fun k => C (z (σ.symm k) i) * X k)
      simp
  exact congr_fun (congr_arg DFunLike.coe h) P

lemma totalDegree_le_of_isHomogeneous {N d : ℕ} {P : MvPolynomial (Fin N) R}
    (hP : P.IsHomogeneous d) : P.totalDegree ≤ d := by
  classical
  refine Finset.sup_le fun m hm => ?_
  have hdeg : (∑ i : Fin N, m i) = d :=
    (finsupp_weight_one_eq_sum m).symm.trans (hP (mem_support_iff.mp hm))
  rw [Finsupp.sum_of_support_subset m (Finset.subset_univ _) _ (fun _ _ => rfl), hdeg]

end RectangularPullback

section TriangleAndPartnerSubmodule

/-- `SpanVanishes f u v` holds when `f` vanishes identically on `span {u, v}`. -/
def SpanVanishes {R : Type*} [CommRing R] {N : ℕ} (f : MvPolynomial (Fin N) R)
    (u v : Fin N → R) : Prop :=
  ∀ a b : R, eval (a • u + b • v) f = 0

lemma SpanVanishes.symm {R : Type*} [CommRing R] {N : ℕ} {f : MvPolynomial (Fin N) R}
    {u v : Fin N → R} (h : SpanVanishes f u v) : SpanVanishes f v u := by
  intro a b
  rw [add_comm]
  exact h b a

/-- A `K`-variable homogeneous quintic over `𝔽₇` without nonsingular zeros that vanishes at each
coordinate basis vector `e_i` without vanishing identically on `span {e_i, e_j}` for any `i ≠ j`. -/
def IsTournamentQuintic (K : ℕ) (g : MvPolynomial (Fin K) (ZMod 7)) : Prop :=
  g.IsHomogeneous 5 ∧
  (∀ x : Fin K → ZMod 7, eval x g = 0 → ∀ i : Fin K, eval x (pderiv i g) = 0) ∧
  (∀ i : Fin K, eval (Pi.single i 1) g = 0) ∧
  (∀ i j : Fin K, i ≠ j → ¬ SpanVanishes g (Pi.single i 1) (Pi.single j 1))

/-- Pulling back a nonsingular-zero-free homogeneous quintic `f` along any `K`-clique of projective
zeros produces an `IsTournamentQuintic K` form. -/
lemma pullbackCols_isTournamentQuintic {N K : ℕ}
    {f : MvPolynomial (Fin N) (ZMod 7)} (hf_hom : f.IsHomogeneous 5)
    (hf_sing : ∀ x : Fin N → ZMod 7, eval x f = 0 → ∀ i : Fin N, eval x (pderiv i f) = 0)
    (z : Fin K → Fin N → ZMod 7)
    (hz_zero : ∀ i : Fin K, eval (z i) f = 0)
    (hz_clique : ∀ i j : Fin K, i ≠ j → ¬ SpanVanishes f (z i) (z j)) :
    IsTournamentQuintic K (pullbackCols z f) := by
  refine ⟨pullbackCols_isHomogeneous z hf_hom,
    pullbackCols_singular_of_singular z hf_sing,
    fun i => by rw [eval_pullbackCols_single]; exact hz_zero i,
    fun i j hij hspan => hz_clique i j hij fun a b => ?_⟩
  have hval := hspan a b
  rw [eval_pullbackCols] at hval
  have hcomb :
      (∑ k : Fin K, ((a • (Pi.single i (1 : ZMod 7) : Fin K → ZMod 7) +
        b • (Pi.single j (1 : ZMod 7) : Fin K → ZMod 7)) : Fin K → ZMod 7) k • z k) =
        a • z i + b • z j := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [Pi.single_eq_of_ne hki]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    · rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
  rwa [hcomb] at hval

private lemma pullback3_coeff_zero_of_first_le_one {N : ℕ}
    {f : MvPolynomial (Fin N) (ZMod 7)} (hf_hom : f.IsHomogeneous 5)
    (hf_sing : ∀ x : Fin N → ZMod 7, eval x f = 0 → ∀ i : Fin N, eval x (pderiv i f) = 0)
    (q₁ q₂ q₃ : Fin N → ZMod 7) (h23 : SpanVanishes f q₂ q₃)
    {m : Fin 3 →₀ ℕ} (hm0 : m 0 ≤ 1) :
    (pullbackCols ![q₁, q₂, q₃] f).coeff m = 0 := by
  let h : MvPolynomial (Fin 3) (ZMod 7) := pullbackCols ![q₁, q₂, q₃] f
  have hh_hom : h.IsHomogeneous 5 := pullbackCols_isHomogeneous _ hf_hom
  have hh_sing := pullbackCols_singular_of_singular ![q₁, q₂, q₃] hf_sing
  have hh_deg : h.totalDegree < Fintype.card (ZMod 7) := by
    refine (totalDegree_le_of_isHomogeneous hh_hom).trans_lt ?_
    rw [ZMod.card]
    decide
  have hvan : ∀ w : Fin 3 → ZMod 7, (∀ i : Fin 3, i.val < 1 → w i = 0) → eval w h = 0 := by
    intro w hw
    have hw0 : w 0 = 0 := hw 0 (by decide)
    dsimp only [h]
    rw [eval_pullbackCols, Fin.sum_univ_three, hw0, zero_smul, zero_add]
    exact h23 (w 1) (w 2)
  have hder : ∀ (i : Fin 3), i.val < 1 →
      ∀ w : Fin 3 → ZMod 7, (∀ j : Fin 3, j.val < 1 → w j = 0) → eval w (pderiv i h) = 0 := by
    intro i _ w hw
    exact hh_sing w (hvan w hw) i
  have hS : Finset.univ.filter (fun i : Fin 3 => i.val < 1) = {(0 : Fin 3)} := by decide
  have hdeg1 : degFirstBlock 1 m ≤ 1 := by
    rw [degFirstBlock, hS, Finset.sum_singleton]
    exact hm0
  exact coeff_eq_zero_of_subspace_singular_vanishing (by decide : 1 ≤ 3) h hh_deg hvan hder hdeg1

/-- **Triangle Vanishing Lemma**: If a nonsingular-zero-free homogeneous quintic `f` over `𝔽₇`
vanishes on `span {p₁, p₂}`, `span {p₁, p₃}`, and `span {p₂, p₃}`, then `f` vanishes identically
on `span {p₁, p₂, p₃}`. -/
theorem triangle_span_vanishes {N : ℕ}
    {f : MvPolynomial (Fin N) (ZMod 7)} (hf_hom : f.IsHomogeneous 5)
    (hf_sing : ∀ x : Fin N → ZMod 7, eval x f = 0 → ∀ i : Fin N, eval x (pderiv i f) = 0)
    {p₁ p₂ p₃ : Fin N → ZMod 7}
    (h12 : SpanVanishes f p₁ p₂) (h13 : SpanVanishes f p₁ p₃) (h23 : SpanVanishes f p₂ p₃)
    (a b c : ZMod 7) :
    eval (a • p₁ + b • p₂ + c • p₃) f = 0 := by
  let h : MvPolynomial (Fin 3) (ZMod 7) := pullbackCols ![p₁, p₂, p₃] f
  have hh_hom : h.IsHomogeneous 5 := pullbackCols_isHomogeneous _ hf_hom
  have hh_zero : h = 0 := by
    ext m
    change h.coeff m = 0
    by_cases hm_supp : m ∈ h.support
    · have hsum : m 0 + m 1 + m 2 = 5 := by
        have hd := (finsupp_weight_one_eq_sum m).symm.trans (hh_hom (mem_support_iff.mp hm_supp))
        rwa [Fin.sum_univ_three] at hd
      have hle : m 0 ≤ 1 ∨ m 1 ≤ 1 ∨ m 2 ≤ 1 := by omega
      rcases hle with hm0 | hm1 | hm2
      · exact pullback3_coeff_zero_of_first_le_one hf_hom hf_sing p₁ p₂ p₃ h23 hm0
      · let σ₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
        have hcol₁ : (![p₁, p₂, p₃] ∘ σ₁.symm) = ![p₂, p₁, p₃] := by
          ext i j; fin_cases i <;> rfl
        have hren₁ : rename σ₁ h = pullbackCols ![p₂, p₁, p₃] f := by
          dsimp only [h]
          rw [rename_pullbackCols, hcol₁]
        have hmap₁ : (m.mapDomain σ₁) 0 = m 1 := by
          rw [Finsupp.mapDomain, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_three]
          have h01 : σ₁ 0 ≠ 0 := by decide
          have h11 : σ₁ 1 = 0 := by decide
          have h21 : σ₁ 2 ≠ 0 := by decide
          simp [h01, h11, h21]
        rw [← coeff_rename_mapDomain σ₁ σ₁.injective h m, hren₁]
        exact pullback3_coeff_zero_of_first_le_one hf_hom hf_sing p₂ p₁ p₃ h13 (by omega)
      · let σ₂ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
        have hcol₂ : (![p₁, p₂, p₃] ∘ σ₂.symm) = ![p₃, p₂, p₁] := by
          ext i j; fin_cases i <;> rfl
        have hren₂ : rename σ₂ h = pullbackCols ![p₃, p₂, p₁] f := by
          dsimp only [h]
          rw [rename_pullbackCols, hcol₂]
        have hmap₂ : (m.mapDomain σ₂) 0 = m 2 := by
          rw [Finsupp.mapDomain, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_three]
          have h02 : σ₂ 0 ≠ 0 := by decide
          have h12' : σ₂ 1 ≠ 0 := by decide
          have h22 : σ₂ 2 = 0 := by decide
          simp [h02, h12', h22]
        rw [← coeff_rename_mapDomain σ₂ σ₂.injective h m, hren₂]
        exact pullback3_coeff_zero_of_first_le_one hf_hom hf_sing p₃ p₂ p₁ h12.symm (by omega)
    · exact notMem_support_iff.mp hm_supp
  have hev : eval ![a, b, c] h = 0 := by simp [hh_zero]
  dsimp only [h] at hev
  rw [eval_pullbackCols, Fin.sum_univ_three] at hev
  simpa using hev

/-- For any zero subspace `W` and zero `z` of `f`, the set `{ w ∈ W | SpanVanishes f w z }` is a
linear submodule of `W`. -/
def partnerSubmodule {N : ℕ} (f : MvPolynomial (Fin N) (ZMod 7))
    (hf_hom : f.IsHomogeneous 5)
    (hf_sing : ∀ x : Fin N → ZMod 7, eval x f = 0 → ∀ i : Fin N, eval x (pderiv i f) = 0)
    (W : Submodule (ZMod 7) (Fin N → ZMod 7)) (hW : ∀ w ∈ W, eval w f = 0)
    (z : Fin N → ZMod 7) (hz : eval z f = 0) :
    Submodule (ZMod 7) (Fin N → ZMod 7) where
  carrier := { w | w ∈ W ∧ SpanVanishes f w z }
  zero_mem' := ⟨W.zero_mem, fun a b => by
    rw [smul_zero, zero_add, isHomogeneous_eval_smul hf_hom, hz, mul_zero]⟩
  add_mem' := by
    rintro w₁ w₂ ⟨hw₁W, hw₁z⟩ ⟨hw₂W, hw₂z⟩
    refine ⟨W.add_mem hw₁W hw₂W, ?_⟩
    have hw₁₂ : SpanVanishes f w₁ w₂ := fun a b =>
      hW _ (W.add_mem (W.smul_mem a hw₁W) (W.smul_mem b hw₂W))
    intro a b
    rw [smul_add]
    exact triangle_span_vanishes hf_hom hf_sing hw₁₂ hw₁z hw₂z a a b
  smul_mem' := by
    rintro c w ⟨hwW, hwz⟩
    refine ⟨W.smul_mem c hwW, fun a b => ?_⟩
    rw [smul_smul]
    exact hwz (a * c) b

@[simp]
lemma mem_partnerSubmodule {N : ℕ} (f : MvPolynomial (Fin N) (ZMod 7))
    (hf_hom : f.IsHomogeneous 5)
    (hf_sing : ∀ x : Fin N → ZMod 7, eval x f = 0 → ∀ i : Fin N, eval x (pderiv i f) = 0)
    (W : Submodule (ZMod 7) (Fin N → ZMod 7)) (hW : ∀ w ∈ W, eval w f = 0)
    (z : Fin N → ZMod 7) (hz : eval z f = 0) (w : Fin N → ZMod 7) :
    w ∈ partnerSubmodule f hf_hom hf_sing W hW z hz ↔ w ∈ W ∧ SpanVanishes f w z :=
  Iff.rfl

lemma partnerSubmodule_le {N : ℕ} (f : MvPolynomial (Fin N) (ZMod 7))
    (hf_hom : f.IsHomogeneous 5)
    (hf_sing : ∀ x : Fin N → ZMod 7, eval x f = 0 → ∀ i : Fin N, eval x (pderiv i f) = 0)
    (W : Submodule (ZMod 7) (Fin N → ZMod 7)) (hW : ∀ w ∈ W, eval w f = 0)
    (z : Fin N → ZMod 7) (hz : eval z f = 0) :
    partnerSubmodule f hf_hom hf_sing W hW z hz ≤ W :=
  fun _ hw => ((mem_partnerSubmodule f hf_hom hf_sing W hW z hz _).mp hw).1

/-- If `W` is inclusion-maximal among zero subspaces of `f` and `z ∉ W` is a zero of `f`, then
`partnerSubmodule f … W … z … < W` is a strict proper submodule of `W`. -/
lemma partnerSubmodule_lt_of_maximal {N : ℕ} (f : MvPolynomial (Fin N) (ZMod 7))
    (hf_hom : f.IsHomogeneous 5)
    (hf_sing : ∀ x : Fin N → ZMod 7, eval x f = 0 → ∀ i : Fin N, eval x (pderiv i f) = 0)
    (W : Submodule (ZMod 7) (Fin N → ZMod 7)) (hW : ∀ w ∈ W, eval w f = 0)
    (hW_max : ∀ W' : Submodule (ZMod 7) (Fin N → ZMod 7),
      W < W' → ¬ (∀ y ∈ W', eval y f = 0))
    (z : Fin N → ZMod 7) (hz : eval z f = 0) (hz_notMem : z ∉ W) :
    partnerSubmodule f hf_hom hf_sing W hW z hz < W := by
  refine lt_of_le_of_ne (partnerSubmodule_le f hf_hom hf_sing W hW z hz) fun heq => ?_
  let W' : Submodule (ZMod 7) (Fin N → ZMod 7) := W ⊔ Submodule.span (ZMod 7) {z}
  have hlt : W < W' := by
    refine lt_of_le_of_ne le_sup_left fun hsup => hz_notMem ?_
    have hzW' : z ∈ W' := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton z))
    rwa [← hsup] at hzW'
  apply hW_max W' hlt
  intro y hy
  rcases Submodule.mem_sup.mp hy with ⟨w, hwW, u, hu, rfl⟩
  rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
  have hwP : w ∈ partnerSubmodule f hf_hom hf_sing W hW z hz := heq.symm ▸ hwW
  simpa using ((mem_partnerSubmodule f hf_hom hf_sing W hW z hz w).mp hwP).2 1 c

end TriangleAndPartnerSubmodule

section FiveCliqueExtraction

private noncomputable def subspaceFinset {N : ℕ}
    (S : Submodule (ZMod 7) (Fin N → ZMod 7)) : Finset (Fin N → ZMod 7) := by
  classical
  exact Finset.univ.filter (· ∈ S)

private lemma mem_subspaceFinset {N : ℕ}
    (S : Submodule (ZMod 7) (Fin N → ZMod 7)) (x : Fin N → ZMod 7) :
    x ∈ subspaceFinset S ↔ x ∈ S := by
  classical
  simp [subspaceFinset]

private lemma card_subspaceFinset {N : ℕ}
    (S : Submodule (ZMod 7) (Fin N → ZMod 7)) :
    (subspaceFinset S).card = 7 ^ Module.finrank (ZMod 7) S := by
  classical
  have hsub : (subspaceFinset S).card = Fintype.card S := by
    unfold subspaceFinset
    exact (Fintype.card_of_subtype (Finset.univ.filter (· ∈ S)) fun x => by simp).symm
  rw [hsub]
  let b := Module.finBasis (ZMod 7) S
  rw [Fintype.card_congr b.equivFun.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- Any `𝔽₇`-subspace `W` of dimension `r ≥ 1` strictly contains the union of any `4` proper
submodules `P₀, P₁, P₂, P₃ < W`, yielding a non-zero `z ∈ W` outside all four. -/
private lemma exists_not_mem_four_proper_submodules {N : ℕ}
    (W : Submodule (ZMod 7) (Fin N → ZMod 7)) (hr : 1 ≤ Module.finrank (ZMod 7) W)
    (P : Fin 4 → Submodule (ZMod 7) (Fin N → ZMod 7)) (hP : ∀ t : Fin 4, P t < W) :
    ∃ z ∈ W, z ≠ 0 ∧ ∀ t : Fin 4, z ∉ P t := by
  classical
  let r := Module.finrank (ZMod 7) W
  let bad : Finset (Fin N → ZMod 7) :=
    insert 0 (Finset.univ.biUnion fun t : Fin 4 => (subspaceFinset (P t)).erase 0)
  have heach : ∀ t : Fin 4, ((subspaceFinset (P t)).erase 0).card ≤ 7 ^ (r - 1) - 1 := by
    intro t
    have hfin_lt : Module.finrank (ZMod 7) (P t) < r := Submodule.finrank_lt_finrank_of_lt (hP t)
    have hfin_le : Module.finrank (ZMod 7) (P t) ≤ r - 1 := by omega
    have hcard_le : (subspaceFinset (P t)).card ≤ 7 ^ (r - 1) := by
      rw [card_subspaceFinset]
      exact Nat.pow_le_pow_right (by decide) hfin_le
    have h0 : (0 : Fin N → ZMod 7) ∈ subspaceFinset (P t) :=
      (mem_subspaceFinset (P t) 0).mpr (P t).zero_mem
    rw [Finset.card_erase_of_mem h0]
    omega
  have hbad_le : bad.card ≤ 1 + 4 * (7 ^ (r - 1) - 1) := by
    calc
      bad.card
          ≤ (Finset.univ.biUnion fun t : Fin 4 => (subspaceFinset (P t)).erase 0).card + 1 :=
            Finset.card_insert_le _ _
      _ ≤ (∑ t : Fin 4, ((subspaceFinset (P t)).erase 0).card) + 1 :=
            Nat.add_le_add_right (Finset.card_biUnion_le) 1
      _ ≤ (∑ _t : Fin 4, (7 ^ (r - 1) - 1)) + 1 :=
            Nat.add_le_add_right (Finset.sum_le_sum fun t _ => heach t) 1
      _ = 1 + 4 * (7 ^ (r - 1) - 1) := by simp [add_comm]
  have hpow_ge : 1 ≤ 7 ^ (r - 1) := Nat.one_le_pow _ 7 (by decide)
  have hr_eq : 7 ^ r = 7 * 7 ^ (r - 1) := by
    have hr' : 1 ≤ r := hr
    have h1 : r - 1 + 1 = r := Nat.sub_add_cancel hr'
    calc
      7 ^ r = 7 ^ (r - 1 + 1) := congr_arg (7 ^ ·) h1.symm
      _ = 7 * 7 ^ (r - 1) := pow_succ' 7 (r - 1)
  have hW_card : (subspaceFinset W).card = 7 * 7 ^ (r - 1) := by
    rw [card_subspaceFinset]
    exact hr_eq
  have hlt_card : bad.card < (subspaceFinset W).card := by omega
  have hnot_sub : ¬ subspaceFinset W ⊆ bad := fun hsub =>
    not_le_of_gt hlt_card (Finset.card_le_card hsub)
  rcases Finset.not_subset.mp hnot_sub with ⟨z, hzW, hz_not_bad⟩
  refine ⟨z, (mem_subspaceFinset W z).mp hzW, ?_, ?_⟩
  · intro hz0
    exact hz_not_bad (hz0 ▸ Finset.mem_insert_self 0 _)
  · intro t hzt
    have hne0 : z ≠ 0 := fun hz0 => hz_not_bad (hz0 ▸ Finset.mem_insert_self 0 _)
    apply hz_not_bad
    refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, ?_⟩)
    exact Finset.mem_erase.mpr ⟨hne0, (mem_subspaceFinset (P t) z).mpr hzt⟩

private lemma exists_maximal_zero_subspace_aux {N : ℕ}
    (f : MvPolynomial (Fin N) (ZMod 7)) :
    ∀ (fuel : ℕ) (U : Submodule (ZMod 7) (Fin N → ZMod 7)),
      N - Module.finrank (ZMod 7) U ≤ fuel →
      (∀ u ∈ U, eval u f = 0) →
      ∃ W : Submodule (ZMod 7) (Fin N → ZMod 7),
        U ≤ W ∧ (∀ w ∈ W, eval w f = 0) ∧
        (∀ W' : Submodule (ZMod 7) (Fin N → ZMod 7),
          W < W' → ¬ (∀ y ∈ W', eval y f = 0))
  | 0, U, hfuel, hU => by
      refine ⟨U, le_rfl, hU, fun W' hlt hW' => ?_⟩
      have h1 : Module.finrank (ZMod 7) U < Module.finrank (ZMod 7) W' :=
        Submodule.finrank_lt_finrank_of_lt hlt
      have h2 : Module.finrank (ZMod 7) W' ≤ N := by
        simpa [Module.finrank_fin_fun] using Submodule.finrank_le W'
      omega
  | fuel + 1, U, hfuel, hU => by
      by_cases hex :
          ∃ W' : Submodule (ZMod 7) (Fin N → ZMod 7), U < W' ∧ (∀ y ∈ W', eval y f = 0)
      · rcases hex with ⟨W', hlt, hW'⟩
        have h1 : Module.finrank (ZMod 7) U < Module.finrank (ZMod 7) W' :=
          Submodule.finrank_lt_finrank_of_lt hlt
        have h2 : Module.finrank (ZMod 7) W' ≤ N := by
          simpa [Module.finrank_fin_fun] using Submodule.finrank_le W'
        rcases exists_maximal_zero_subspace_aux f fuel W' (by omega) hW' with
          ⟨W, hW'W, hW_van, hW_max⟩
        exact ⟨W, hlt.le.trans hW'W, hW_van, hW_max⟩
      · exact ⟨U, le_rfl, hU, fun W' hlt hW' => hex ⟨W', hlt, hW'⟩⟩

/-- Every zero subspace `U` of `f` extends to an inclusion-maximal zero subspace `W ≥ U`. -/
private lemma exists_inclusion_maximal_zero_subspace_ge {N : ℕ}
    (f : MvPolynomial (Fin N) (ZMod 7))
    (U : Submodule (ZMod 7) (Fin N → ZMod 7)) (hU : ∀ u ∈ U, eval u f = 0) :
    ∃ W : Submodule (ZMod 7) (Fin N → ZMod 7),
      U ≤ W ∧ (∀ w ∈ W, eval w f = 0) ∧
      (∀ W' : Submodule (ZMod 7) (Fin N → ZMod 7),
        W < W' → ¬ (∀ y ∈ W', eval y f = 0)) :=
  exists_maximal_zero_subspace_aux f (N - Module.finrank (ZMod 7) U) U le_rfl hU

private lemma exists_maximal_zero_subspaces_chain {N : ℕ}
    {f : MvPolynomial (Fin N) (ZMod 7)} (hf_hom : f.IsHomogeneous 5)
    {s : ℕ} (hs_max : ∀ W : Submodule (ZMod 7) (Fin N → ZMod 7),
      (∀ w ∈ W, eval w f = 0) → Module.finrank (ZMod 7) W ≤ s)
    (hsN : s + 6 ≤ N) :
    ∀ k : ℕ, k ≤ 5 →
      ∃ W : Fin k → Submodule (ZMod 7) (Fin N → ZMod 7),
        Function.Injective W ∧
        (∀ i : Fin k, 1 ≤ Module.finrank (ZMod 7) (W i)) ∧
        (∀ i : Fin k, ∀ w ∈ W i, eval w f = 0) ∧
        (∀ i : Fin k, ∀ W' : Submodule (ZMod 7) (Fin N → ZMod 7),
          W i < W' → ¬ (∀ y ∈ W', eval y f = 0))
  | 0, _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | k + 1, hk1 => by
      classical
      have hk : k ≤ 4 := by omega
      rcases exists_maximal_zero_subspaces_chain hf_hom hs_max hsN k (by omega) with
        ⟨W, hW_inj, hW_dim, hW_van, hW_max⟩
      let Z : Finset (Fin N → ZMod 7) := Finset.univ.filter (fun x : Fin N → ZMod 7 => eval x f = 0)
      have h0Z : eval (0 : Fin N → ZMod 7) f = 0 := by
        simpa using isHomogeneous_eval_smul hf_hom (0 : ZMod 7) 0
      have hZ_card : 7 ^ (s + 1) ≤ Z.card := by
        have hwarn := warning_second_theorem f (totalDegree_le_of_isHomogeneous hf_hom) ⟨0, h0Z⟩
        rw [ZMod.card] at hwarn
        exact (Nat.pow_le_pow_right (by decide) (by omega : s + 1 ≤ N - 5)).trans hwarn
      let bad : Finset (Fin N → ZMod 7) :=
        insert 0 (Finset.univ.biUnion fun i : Fin k => (subspaceFinset (W i)).erase 0)
      have hWi_le : ∀ i : Fin k, ((subspaceFinset (W i)).erase 0).card ≤ 7 ^ s - 1 := by
        intro i
        have hcard : (subspaceFinset (W i)).card ≤ 7 ^ s := by
          rw [card_subspaceFinset]
          exact Nat.pow_le_pow_right (by decide) (hs_max (W i) (hW_van i))
        have h0 : (0 : Fin N → ZMod 7) ∈ subspaceFinset (W i) :=
          (mem_subspaceFinset (W i) 0).mpr (W i).zero_mem
        rw [Finset.card_erase_of_mem h0]
        omega
      have hbad_le : bad.card ≤ 1 + k * (7 ^ s - 1) := by
        calc
          bad.card
              ≤ (Finset.univ.biUnion fun i : Fin k => (subspaceFinset (W i)).erase 0).card + 1 :=
                Finset.card_insert_le _ _
          _ ≤ (∑ i : Fin k, ((subspaceFinset (W i)).erase 0).card) + 1 :=
                Nat.add_le_add_right (Finset.card_biUnion_le) 1
          _ ≤ (∑ _i : Fin k, (7 ^ s - 1)) + 1 :=
                Nat.add_le_add_right (Finset.sum_le_sum fun i _ => hWi_le i) 1
          _ = 1 + k * (7 ^ s - 1) := by simp [add_comm]
      have hpow_ge : 1 ≤ 7 ^ s := Nat.one_le_pow _ 7 (by decide)
      have hk_mul : k * (7 ^ s - 1) ≤ 4 * (7 ^ s - 1) := Nat.mul_le_mul_right _ hk
      have hZ_gt : bad.card < Z.card := by
        have h7 : 7 ^ (s + 1) = 7 * 7 ^ s := pow_succ' 7 s
        omega
      have hnot_sub : ¬ Z ⊆ bad := fun hsub => not_le_of_gt hZ_gt (Finset.card_le_card hsub)
      rcases Finset.not_subset.mp hnot_sub with ⟨v, hvZ, hv_not_bad⟩
      have hv_zero : eval v f = 0 := (Finset.mem_filter.mp hvZ).2
      have hv_ne : v ≠ 0 := fun hv0 => hv_not_bad (hv0 ▸ Finset.mem_insert_self 0 _)
      have hv_notMem : ∀ i : Fin k, v ∉ W i := by
        intro i hvi
        apply hv_not_bad
        refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩)
        exact Finset.mem_erase.mpr ⟨hv_ne, (mem_subspaceFinset (W i) v).mpr hvi⟩
      let U : Submodule (ZMod 7) (Fin N → ZMod 7) := Submodule.span (ZMod 7) {v}
      have hU_van : ∀ u ∈ U, eval u f = 0 := by
        intro u hu
        rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
        rw [isHomogeneous_eval_smul hf_hom, hv_zero, mul_zero]
      have hU_dim : 1 ≤ Module.finrank (ZMod 7) U := by
        rw [finrank_span_singleton hv_ne]
      rcases exists_inclusion_maximal_zero_subspace_ge f U hU_van with
        ⟨W_new, hUW_new, hW_new_van, hW_new_max⟩
      have hv_in_new : v ∈ W_new :=
        hUW_new (Submodule.subset_span (Set.mem_singleton v))
      have hW_new_dim : 1 ≤ Module.finrank (ZMod 7) W_new :=
        hU_dim.trans (Submodule.finrank_mono hUW_new)
      let W' : Fin (k + 1) → Submodule (ZMod 7) (Fin N → ZMod 7) := fun i =>
        if hi : i.val < k then W ⟨i.val, hi⟩ else W_new
      refine ⟨W', ?_, ?_, ?_, ?_⟩
      · intro i j hij
        dsimp only [W'] at hij
        split_ifs at hij with hi hj hj
        · have heq := hW_inj hij
          ext
          exact congr_arg (Fin.val : Fin k → ℕ) heq
        · exact (hv_notMem ⟨i.val, hi⟩ (hij.symm ▸ hv_in_new)).elim
        · exact (hv_notMem ⟨j.val, hj⟩ (hij ▸ hv_in_new)).elim
        · ext; omega
      · intro i
        by_cases hi : i.val < k
        · have hW'_eq : W' i = W ⟨i.val, hi⟩ := dite_eq_left_of_eq_true (eq_true hi)
          rw [hW'_eq]
          exact hW_dim ⟨i.val, hi⟩
        · have hW'_eq : W' i = W_new := dite_eq_right_of_eq_false (eq_false hi)
          rw [hW'_eq]
          exact hW_new_dim
      · intro i
        dsimp only [W']
        split_ifs with hi
        · exact hW_van ⟨i.val, hi⟩
        · exact hW_new_van
      · intro i
        dsimp only [W']
        split_ifs with hi
        · exact hW_max ⟨i.val, hi⟩
        · exact hW_new_max

private lemma exists_clique_prefix {N : ℕ}
    {f : MvPolynomial (Fin N) (ZMod 7)} (hf_hom : f.IsHomogeneous 5)
    (hf_sing : ∀ x : Fin N → ZMod 7, eval x f = 0 → ∀ i : Fin N, eval x (pderiv i f) = 0)
    (W : Fin 5 → Submodule (ZMod 7) (Fin N → ZMod 7))
    (hW_inj : Function.Injective W)
    (hW_dim : ∀ i : Fin 5, 1 ≤ Module.finrank (ZMod 7) (W i))
    (hW_van : ∀ i : Fin 5, ∀ w ∈ W i, eval w f = 0)
    (hW_max : ∀ i : Fin 5, ∀ W' : Submodule (ZMod 7) (Fin N → ZMod 7),
      W i < W' → ¬ (∀ y ∈ W', eval y f = 0)) :
    ∀ k : ℕ, (hk : k ≤ 5) →
      ∃ z : Fin k → Fin N → ZMod 7,
        (∀ i : Fin k, z i ≠ 0 ∧ eval (z i) f = 0) ∧
        (∀ i j : Fin k, i ≠ j → ¬ SpanVanishes f (z i) (z j)) ∧
        (∀ (i : Fin k) (m : Fin 5), i.val < m.val → z i ∉ W m)
  | 0, _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | k + 1, hk1 => by
      have hk : k < 5 := by omega
      rcases exists_clique_prefix hf_hom hf_sing W hW_inj hW_dim hW_van hW_max k (by omega) with
        ⟨z, hz_zero, hz_clique, hz_avoid⟩
      let k5 : Fin 5 := ⟨k, hk⟩
      let idx : Fin 4 → Fin 5 := fun t =>
        if t.val < k then ⟨t.val, by omega⟩ else ⟨t.val + 1, by omega⟩
      let P : Fin 4 → Submodule (ZMod 7) (Fin N → ZMod 7) := fun t =>
        if hlt : (idx t).val < k then
          partnerSubmodule f hf_hom hf_sing (W k5) (hW_van k5)
            (z ⟨(idx t).val, hlt⟩) (hz_zero ⟨(idx t).val, hlt⟩).2
        else
          W k5 ⊓ W (idx t)
      have hP_lt : ∀ t : Fin 4, P t < W k5 := by
        intro t
        dsimp only [P]
        split_ifs with hlt
        · refine partnerSubmodule_lt_of_maximal f hf_hom hf_sing (W k5) (hW_van k5) (hW_max k5)
            (z ⟨(idx t).val, hlt⟩) (hz_zero ⟨(idx t).val, hlt⟩).2 ?_
          exact hz_avoid ⟨(idx t).val, hlt⟩ k5 hlt
        · have hne_idx : k5 ≠ idx t := by
            intro h
            have hv : k5.val = (idx t).val := congr_arg (Fin.val : Fin 5 → ℕ) h
            dsimp only [k5, idx] at hv
            split_ifs at hv <;> simp only at hv <;> omega
          have hnot_le : ¬ W k5 ≤ W (idx t) := by
            intro hle
            have hne_W : W k5 ≠ W (idx t) := fun heq => hne_idx (hW_inj heq)
            exact hW_max k5 (W (idx t)) (lt_of_le_of_ne hle hne_W) (hW_van (idx t))
          exact lt_of_le_of_ne inf_le_left fun heq =>
            hnot_le (heq ▸ inf_le_right)
      rcases exists_not_mem_four_proper_submodules (W k5) (hW_dim k5) P hP_lt with
        ⟨zk, hzk_W, hzk_ne, hzk_avoid⟩
      have hzk_zero : eval zk f = 0 := hW_van k5 zk hzk_W
      have h_prev_clique : ∀ j : Fin k, ¬ SpanVanishes f (z j) zk := by
        intro j hspan
        let j4 : Fin 4 := ⟨j.val, by omega⟩
        have hidx_j : (idx j4).val = j.val := by
          dsimp only [idx, j4]
          simp [j.2]
        have hnot := hzk_avoid j4
        dsimp only [P] at hnot
        split_ifs at hnot with hlt_j
        · apply hnot
          rw [mem_partnerSubmodule]
          refine ⟨hzk_W, ?_⟩
          have hfin_eq : (⟨(idx j4).val, hlt_j⟩ : Fin k) = j := by
            ext; exact hidx_j
          rw [hfin_eq]
          exact hspan.symm
        · omega
      have h_fut_avoid : ∀ m : Fin 5, k < m.val → zk ∉ W m := by
        intro m hkm hzk_Wm
        let m4 : Fin 4 := ⟨m.val - 1, by omega⟩
        have hidx_m : idx m4 = m := by
          have hneg : ¬ m.val - 1 < k := by omega
          dsimp only [idx, m4]
          simp only [hneg, ite_false]
          ext; dsimp; omega
        have hnot := hzk_avoid m4
        dsimp only [P] at hnot
        split_ifs at hnot with hlt_m
        · rw [hidx_m] at hlt_m
          omega
        · apply hnot
          rw [hidx_m]
          exact ⟨hzk_W, hzk_Wm⟩
      let z' : Fin (k + 1) → Fin N → ZMod 7 := fun i =>
        if hi : i.val < k then z ⟨i.val, hi⟩ else zk
      refine ⟨z', ?_, ?_, ?_⟩
      · intro i
        dsimp only [z']
        split_ifs with hi
        · exact hz_zero ⟨i.val, hi⟩
        · exact ⟨hzk_ne, hzk_zero⟩
      · intro i j hij
        dsimp only [z']
        split_ifs with hi hj hj
        · refine hz_clique ⟨i.val, hi⟩ ⟨j.val, hj⟩ fun heq => hij ?_
          ext
          exact congr_arg (Fin.val : Fin k → ℕ) heq
        · exact h_prev_clique ⟨i.val, hi⟩
        · exact fun h => h_prev_clique ⟨j.val, hj⟩ h.symm
        · exact (hij (by ext; omega)).elim
      · intro i m him
        dsimp only [z']
        split_ifs with hi
        · exact hz_avoid ⟨i.val, hi⟩ m him
        · have hik : i.val = k := by omega
          exact h_fut_avoid m (by omega)

/-- **Main 5-Zero Clique Extraction Theorem**:
If `f : MvPolynomial (Fin N) (ZMod 7)` is homogeneous of degree `5` without nonsingular zeros in
`Fin N → ZMod 7` and every zero subspace of `f` has dimension `≤ s` where `s + 6 ≤ N`, then `f`
admits 5 non-zero zeros `z : Fin 5 → Fin N → ZMod 7` whose pullback `pullbackCols z f` is a
5-variable tournament quintic (`IsTournamentQuintic 5 (pullbackCols z f)`). -/
theorem exists_five_zero_clique {N : ℕ}
    {f : MvPolynomial (Fin N) (ZMod 7)} (hf_hom : f.IsHomogeneous 5)
    (hf_sing : ∀ x : Fin N → ZMod 7, eval x f = 0 → ∀ i : Fin N, eval x (pderiv i f) = 0)
    {s : ℕ} (hs_max : ∀ W : Submodule (ZMod 7) (Fin N → ZMod 7),
      (∀ w ∈ W, eval w f = 0) → Module.finrank (ZMod 7) W ≤ s)
    (hsN : s + 6 ≤ N) :
    ∃ z : Fin 5 → Fin N → ZMod 7,
      (∀ i : Fin 5, z i ≠ 0 ∧ eval (z i) f = 0) ∧
      (∀ i j : Fin 5, i ≠ j → ¬ SpanVanishes f (z i) (z j)) ∧
      IsTournamentQuintic 5 (pullbackCols z f) := by
  obtain ⟨W, hW_inj, hW_dim, hW_van, hW_max⟩ :=
    exists_maximal_zero_subspaces_chain hf_hom hs_max hsN 5 le_rfl
  obtain ⟨z, hz_zero, hz_clique, _⟩ :=
    exists_clique_prefix hf_hom hf_sing W hW_inj hW_dim hW_van hW_max 5 le_rfl
  exact ⟨z, hz_zero, hz_clique,
    pullbackCols_isTournamentQuintic hf_hom hf_sing z (fun i => (hz_zero i).2) hz_clique⟩

end FiveCliqueExtraction

end TruthMines.PadicQuinticArtin
