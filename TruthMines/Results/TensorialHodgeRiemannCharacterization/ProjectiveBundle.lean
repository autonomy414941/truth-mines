/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TensorialHodgeRiemannCharacterization.ClebschGordan
public import TruthMines.Results.TensorialHodgeRiemannCharacterization.ConvexMixed
public import TruthMines.Results.TensorialHodgeRiemannCharacterization.ReverseSpectrum

/-!
# Projective-Bundle Extensions, Splitting Towers, and Rescaled `t → 0⁺` Kähler Limits

This module develops the projective-bundle extension theory (`IsProjectiveBundleGPDA`, Grothendieck
1958; W. Fulton, *Intersection Theory*, Theorem 3.3) beyond degree-`1`-generated algebras:

1. **Standard-Graded Span Lemma**: on any `IsStandardGraded` algebra `A`, every positive-degree
   homogeneous piece `A.piece r` (`r ≥ 1`) is contained in `degreeOneProductSpan A r`.
2. **Monic Cyclic Extension `CyclicExt` & `cyclicGPDA`**: constructs `A[ξ]/(ξ^{d + 1} - z₀)` of
   formal dimension `n + d` for any `A : GradedPoincareDualityAlgebra n`, `d : ℕ`, and
   `z₀ ∈ A.piece (d + 1)`, proves `IsProjectiveBundleGPDA` and `ι z₀ ∈ degreeOneProductSpan`, and
   specializes at `R = ℝ, z₀ = 0` to `pdGPDA d = H*(ℙ^d, ℝ)` (`SatisfiesKahlerPackage`).
3. **Rescaled `t → 0⁺` Limit to `A ⊗ H*(ℙ^d, ℝ)`**: proves both forward Kähler cone persistence on
   arbitrary projective-bundle extensions and converse primitive-sign descent across
   `HasProjectiveSplittingTower`, reducing Claims 3, 4, and 5 to Claim 2.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.TensorialHodgeRiemannCharacterization

open scoped BigOperators DirectSum TensorProduct

/-! ## Section 1: Standard-Graded Span Reduction -/

section StandardGradedSpan

/-- Every positive-degree homogeneous element `z ∈ A.piece r` (`1 ≤ r`) of a standard-graded
Poincaré duality algebra `A` lies in `degreeOneProductSpan A r`. -/
theorem mem_degreeOneProductSpan_of_isStandardGraded {n r : ℕ}
    (A : GradedPoincareDualityAlgebra n) (hStd : IsStandardGraded A)
    (hr : 1 ≤ r) {z : A.Carrier} (hz : z ∈ A.piece r) :
    z ∈ degreeOneProductSpan A r := by
  let genSet : Set A.Carrier :=
    (A.piece 0 : Set A.Carrier) ∪
      {w : A.Carrier | ∃ m : ℕ, ∃ d ∈ A.piece 1, ∃ u ∈ A.piece m, d * u = w}
  let M : Submodule ℝ A.Carrier := Submodule.span ℝ genSet
  have h1_mem : (1 : A.Carrier) ∈ M :=
    Submodule.subset_span (Or.inl (one_mem_piece_zero A))
  have hpiece1_sub : (A.piece 1 : Set A.Carrier) ⊆ (M : Set A.Carrier) := by
    intro d hd
    exact Submodule.subset_span (Or.inr ⟨0, d, hd, 1, one_mem_piece_zero A, mul_one d⟩)
  have hmul_gen : ∀ x ∈ genSet, ∀ y ∈ genSet, x * y ∈ M := by
    intro x hx y hy
    rcases hx with hx0 | ⟨m₁, d₁, hd₁, u₁, hu₁, rfl⟩
    · rcases eq_smul_one_of_mem_piece_zero A hx0 with ⟨c, rfl⟩
      rw [smul_mul_assoc, one_mul]
      exact M.smul_mem c (Submodule.subset_span hy)
    · rcases hy with hy0 | ⟨m₂, d₂, hd₂, u₂, hu₂, rfl⟩
      · rcases eq_smul_one_of_mem_piece_zero A hy0 with ⟨c, rfl⟩
        rw [mul_smul_comm, mul_one]
        exact M.smul_mem c (Submodule.subset_span (Or.inr ⟨m₁, d₁, hd₁, u₁, hu₁, rfl⟩))
      · have hprod_u : u₁ * (d₂ * u₂) ∈ A.piece (m₁ + (1 + m₂)) :=
          SetLike.mul_mem_graded hu₁ (SetLike.mul_mem_graded hd₂ hu₂)
        have hassoc : (d₁ * u₁) * (d₂ * u₂) = d₁ * (u₁ * (d₂ * u₂)) := mul_assoc _ _ _
        rw [hassoc]
        exact Submodule.subset_span (Or.inr ⟨m₁ + (1 + m₂), d₁, hd₁, _, hprod_u, rfl⟩)
  have hmul_M : ∀ x ∈ M, ∀ y ∈ M, x * y ∈ M := by
    intro x hx y hy
    refine Submodule.span_induction (p := fun a _ => a * y ∈ M) ?_ ?_ ?_ ?_ hx
    · intro a ha
      refine Submodule.span_induction (p := fun b _ => a * b ∈ M) ?_ ?_ ?_ ?_ hy
      · intro b hb; exact hmul_gen a ha b hb
      · rw [mul_zero]; exact M.zero_mem
      · intro b₁ b₂ _ _ hb₁ hb₂; rw [mul_add]; exact M.add_mem hb₁ hb₂
      · intro c b _ hb; rw [mul_smul_comm]; exact M.smul_mem c hb
    · rw [zero_mul]; exact M.zero_mem
    · intro a₁ a₂ _ _ ha₁ ha₂; rw [add_mul]; exact M.add_mem ha₁ ha₂
    · intro c a _ ha; rw [smul_mul_assoc]; exact M.smul_mem c ha
  let S : Subalgebra ℝ A.Carrier :=
    { M with
      one_mem' := h1_mem
      mul_mem' := fun {a b} ha hb => hmul_M a ha b hb
      algebraMap_mem' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one]
        exact M.smul_mem c h1_mem }
  have hS_top : S = ⊤ := by
    rw [eq_top_iff, ← hStd, Algebra.adjoin_le_iff]
    exact hpiece1_sub
  have hzM : z ∈ M := by
    have hzS : z ∈ S := by rw [hS_top]; trivial
    exact hzS
  let P : A.Carrier →ₗ[ℝ] A.Carrier := (A.piece r).subtype.comp (projPiece A r)
  have hP_mem : ∀ w ∈ M, P w ∈ degreeOneProductSpan A r := by
    intro w hw
    refine Submodule.span_induction (p := fun a _ => P a ∈ degreeOneProductSpan A r) ?_ ?_ ?_ ?_ hw
    · rintro a (ha0 | ⟨m, d, hd, u, hu, rfl⟩)
      · have h0 : projPiece A r a = 0 := by
          apply Subtype.ext
          change (DirectSum.decompose A.piece a r : A.Carrier) = 0
          rw [DirectSum.decompose_of_mem_ne A.piece ha0 (by omega)]
        change (projPiece A r a : A.Carrier) ∈ _
        rw [h0]; exact Submodule.zero_mem _
      · have hdu : d * u ∈ A.piece (1 + m) := SetLike.mul_mem_graded hd hu
        by_cases hmr : 1 + m = r
        · have hm_eq : m = r - 1 := by omega
          subst hm_eq
          have hdu_r : d * u ∈ A.piece r := by rwa [hmr] at hdu
          change (projPiece A r (d * u) : A.Carrier) ∈ _
          rw [projPiece_of_mem A r hdu_r]
          exact Submodule.subset_span ⟨d, hd, u, hu, rfl⟩
        · have h0 : projPiece A r (d * u) = 0 := by
            apply Subtype.ext
            change (DirectSum.decompose A.piece (d * u) r : A.Carrier) = 0
            rw [DirectSum.decompose_of_mem_ne A.piece hdu hmr]
          change (projPiece A r (d * u) : A.Carrier) ∈ _
          rw [h0]; exact Submodule.zero_mem _
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro a₁ a₂ _ _ ha₁ ha₂; rw [map_add]; exact Submodule.add_mem _ ha₁ ha₂
    · intro c a _ ha; rw [map_smul]; exact Submodule.smul_mem _ c ha
  have hPz : P z = z := by
    change (projPiece A r z : A.Carrier) = z
    rw [projPiece_of_mem A r hz]
  rw [← hPz]
  exact hP_mem z hzM

end StandardGradedSpan

/-! ## Section 2: Monic Cyclic Extensions `R[ξ]/(ξ^{d + 1} - z₀)` -/

section MonicCyclicExtension

/-- Carrier of the rank-`(d + 1)` monic cyclic extension `R[ξ]/(ξ^{d + 1} - z₀)`. -/
@[ext]
structure CyclicExt {R : Type} (d : ℕ) (z₀ : R) where
  coeff : Fin (d + 1) → R

namespace CyclicExt

section CommRingAndAlgebra

variable {R : Type} [CommRing R] {d : ℕ} {z₀ : R}

instance : Zero (CyclicExt d z₀) := ⟨⟨fun _ => 0⟩⟩
instance : One (CyclicExt d z₀) := ⟨⟨fun k => if k.1 = 0 then 1 else 0⟩⟩
instance : Add (CyclicExt d z₀) := ⟨fun f g => ⟨fun k => f.coeff k + g.coeff k⟩⟩
instance : Neg (CyclicExt d z₀) := ⟨fun f => ⟨fun k => -f.coeff k⟩⟩
instance : Sub (CyclicExt d z₀) := ⟨fun f g => ⟨fun k => f.coeff k - g.coeff k⟩⟩
instance {S : Type*} [SMul S R] : SMul S (CyclicExt d z₀) :=
  ⟨fun c f => ⟨fun k => c • f.coeff k⟩⟩

instance : Mul (CyclicExt d z₀) where
  mul f g := ⟨fun k =>
    ∑ p : Fin (d + 1) × Fin (d + 1),
      if (p.1.1 + p.2.1) % (d + 1) = k.1 then
        z₀ ^ ((p.1.1 + p.2.1) / (d + 1)) * (f.coeff p.1 * g.coeff p.2)
      else 0⟩

@[simp] theorem zero_coeff (k : Fin (d + 1)) : (0 : CyclicExt d z₀).coeff k = 0 := rfl
@[simp] theorem one_coeff (k : Fin (d + 1)) :
    (1 : CyclicExt d z₀).coeff k = if k.1 = 0 then 1 else 0 := rfl
@[simp] theorem add_coeff (f g : CyclicExt d z₀) (k : Fin (d + 1)) :
    (f + g).coeff k = f.coeff k + g.coeff k := rfl
@[simp] theorem neg_coeff (f : CyclicExt d z₀) (k : Fin (d + 1)) :
    (-f).coeff k = -f.coeff k := rfl
@[simp] theorem sub_coeff (f g : CyclicExt d z₀) (k : Fin (d + 1)) :
    (f - g).coeff k = f.coeff k - g.coeff k := rfl
omit [CommRing R] in
@[simp] theorem smul_coeff {S : Type*} [SMul S R] (c : S) (f : CyclicExt d z₀)
    (k : Fin (d + 1)) : (c • f).coeff k = c • f.coeff k := rfl

theorem mul_coeff (f g : CyclicExt d z₀) (k : Fin (d + 1)) :
    (f * g).coeff k =
      ∑ p : Fin (d + 1) × Fin (d + 1),
        if (p.1.1 + p.2.1) % (d + 1) = k.1 then
          z₀ ^ ((p.1.1 + p.2.1) / (d + 1)) * (f.coeff p.1 * g.coeff p.2)
        else 0 := rfl

theorem mul_comm_aux (f g : CyclicExt d z₀) : f * g = g * f := by
  ext k
  simp only [mul_coeff]
  rw [← Equiv.sum_comp (Equiv.prodComm (Fin (d + 1)) (Fin (d + 1)))]
  refine Finset.sum_congr rfl fun ⟨i, j⟩ _ => ?_
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
    Nat.add_comm i.1 j.1, mul_comm (f.coeff j) (g.coeff i)]

theorem left_distrib_aux (f g h : CyclicExt d z₀) :
    f * (g + h) = f * g + f * h := by
  ext k
  simp only [mul_coeff, add_coeff, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs
  · ring
  · simp

theorem one_mul_aux (f : CyclicExt d z₀) : (1 : CyclicExt d z₀) * f = f := by
  ext k
  simp only [mul_coeff, one_coeff]
  rw [Finset.sum_eq_single ((0 : Fin (d + 1)), k)]
  · have hmod : (0 + k.1) % (d + 1) = k.1 := by
      rw [Nat.zero_add]; exact Nat.mod_eq_of_lt k.2
    have hdiv : (0 + k.1) / (d + 1) = 0 := by
      rw [Nat.zero_add]; exact Nat.div_eq_of_lt k.2
    change (if (0 + k.1) % (d + 1) = k.1 then
      z₀ ^ ((0 + k.1) / (d + 1)) * ((if (0 : ℕ) = 0 then 1 else 0) * f.coeff k) else 0) = f.coeff k
    rw [hmod, hdiv]
    simp
  · rintro ⟨i, j⟩ _ hne
    by_cases hi0 : i.1 = 0
    · have hi_eq : i = 0 := Fin.ext hi0
      subst hi_eq
      have hj_ne : j ≠ k := fun h => hne (by rw [h])
      have hmod : (0 + j.1) % (d + 1) = j.1 := by
        rw [Nat.zero_add]; exact Nat.mod_eq_of_lt j.2
      have hjk : j.1 ≠ k.1 := fun h => hj_ne (Fin.ext h)
      change (if (0 + j.1) % (d + 1) = k.1 then
        z₀ ^ ((0 + j.1) / (d + 1)) * ((if (0 : ℕ) = 0 then 1 else 0) * f.coeff j) else 0) = 0
      rw [hmod]
      simp [hjk]
    · simp [hi0]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ _))

theorem mul_triple (f g h : CyclicExt d z₀) (k : Fin (d + 1)) :
    ((f * g) * h).coeff k =
      ∑ t : (Fin (d + 1) × Fin (d + 1)) × Fin (d + 1),
        if (t.1.1.1 + t.1.2.1 + t.2.1) % (d + 1) = k.1 then
          z₀ ^ ((t.1.1.1 + t.1.2.1 + t.2.1) / (d + 1)) *
            (f.coeff t.1.1 * g.coeff t.1.2 * h.coeff t.2)
        else 0 := by
  simp only [mul_coeff]
  rw [Fintype.sum_prod_type]
  have hpush : ∀ (m l : Fin (d + 1)),
      (if (m.1 + l.1) % (d + 1) = k.1 then
        z₀ ^ ((m.1 + l.1) / (d + 1)) *
          ((∑ p : Fin (d + 1) × Fin (d + 1),
            if (p.1.1 + p.2.1) % (d + 1) = m.1 then
              z₀ ^ ((p.1.1 + p.2.1) / (d + 1)) * (f.coeff p.1 * g.coeff p.2) else (0 : R)) *
            h.coeff l)
      else (0 : R)) =
      ∑ p : Fin (d + 1) × Fin (d + 1),
        if (p.1.1 + p.2.1) % (d + 1) = m.1 ∧ (m.1 + l.1) % (d + 1) = k.1 then
          z₀ ^ ((m.1 + l.1) / (d + 1)) *
            (z₀ ^ ((p.1.1 + p.2.1) / (d + 1)) * (f.coeff p.1 * g.coeff p.2) * h.coeff l)
        else (0 : R) := by
    intro m l
    by_cases hml : (m.1 + l.1) % (d + 1) = k.1
    · simp only [hml, ↓reduceIte, and_true, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs <;> simp
    · simp [hml]
  simp_rw [hpush]
  let term : Fin (d + 1) → Fin (d + 1) → (Fin (d + 1) × Fin (d + 1)) → R := fun m l p =>
    if (p.1.1 + p.2.1) % (d + 1) = m.1 ∧ (m.1 + l.1) % (d + 1) = k.1 then
      z₀ ^ ((m.1 + l.1) / (d + 1)) *
        (z₀ ^ ((p.1.1 + p.2.1) / (d + 1)) * (f.coeff p.1 * g.coeff p.2) * h.coeff l)
    else 0
  have hswap :
      (∑ m : Fin (d + 1), ∑ l : Fin (d + 1), ∑ p : Fin (d + 1) × Fin (d + 1), term m l p) =
      ∑ p : Fin (d + 1) × Fin (d + 1), ∑ l : Fin (d + 1), ∑ m : Fin (d + 1), term m l p := by
    calc
      (∑ m : Fin (d + 1), ∑ l : Fin (d + 1), ∑ p : Fin (d + 1) × Fin (d + 1), term m l p)
          = ∑ l : Fin (d + 1), ∑ m : Fin (d + 1), ∑ p : Fin (d + 1) × Fin (d + 1), term m l p :=
        @Finset.sum_comm _ R _ _ _ _ _
      _ = ∑ l : Fin (d + 1), ∑ p : Fin (d + 1) × Fin (d + 1), ∑ m : Fin (d + 1), term m l p :=
        Finset.sum_congr rfl fun _ _ => @Finset.sum_comm _ R _ _ _ _ _
      _ = ∑ p : Fin (d + 1) × Fin (d + 1), ∑ l : Fin (d + 1), ∑ m : Fin (d + 1), term m l p :=
        @Finset.sum_comm _ R _ _ _ _ _
  change (∑ m : Fin (d + 1), ∑ l : Fin (d + 1), ∑ p : Fin (d + 1) × Fin (d + 1), term m l p) = _
  rw [hswap]
  symm
  rw [Fintype.sum_prod_type]
  symm
  refine Finset.sum_congr rfl fun p _ => ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  let m₀ : Fin (d + 1) := ⟨(p.1.1 + p.2.1) % (d + 1), Nat.mod_lt _ (Nat.succ_pos d)⟩
  rw [Finset.sum_eq_single m₀]
  · dsimp only [term]
    have hm₀ : (p.1.1 + p.2.1) % (d + 1) = m₀.1 := rfl
    have hmod_eq : (m₀.1 + l.1) % (d + 1) = (p.1.1 + p.2.1 + l.1) % (d + 1) :=
      Nat.mod_add_mod (p.1.1 + p.2.1) (d + 1) l.1
    have hdiv_eq : (m₀.1 + l.1) / (d + 1) + (p.1.1 + p.2.1) / (d + 1) =
        (p.1.1 + p.2.1 + l.1) / (d + 1) := by
      have hdm : (d + 1) * ((p.1.1 + p.2.1) / (d + 1)) + m₀.1 = p.1.1 + p.2.1 :=
        Nat.div_add_mod (p.1.1 + p.2.1) (d + 1)
      have hsum : p.1.1 + p.2.1 + l.1 = (m₀.1 + l.1) + (d + 1) * ((p.1.1 + p.2.1) / (d + 1)) := by
        omega
      rw [hsum, Nat.add_mul_div_left _ _ (Nat.succ_pos d)]
    simp only [hm₀, true_and, hmod_eq]
    split_ifs
    · rw [← hdiv_eq, pow_add]; ring
    · rfl
  · intro m _ hne
    dsimp only [term]
    have hm_ne : (p.1.1 + p.2.1) % (d + 1) ≠ m.1 := fun h => hne (Fin.ext h.symm)
    simp [hm_ne]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ _))

instance : CommRing (CyclicExt d z₀) where
  add_assoc a b c := by ext k; exact add_assoc _ _ _
  zero_add a := by ext k; exact zero_add _
  add_zero a := by ext k; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext k; exact neg_add_cancel _
  add_comm a b := by ext k; exact add_comm _ _
  sub_eq_add_neg a b := by ext k; exact sub_eq_add_neg _ _
  left_distrib := left_distrib_aux
  right_distrib a b c := by rw [mul_comm_aux, left_distrib_aux, mul_comm_aux c a, mul_comm_aux c b]
  zero_mul a := by ext k; simp [mul_coeff]
  mul_zero a := by ext k; simp [mul_coeff]
  one_mul := one_mul_aux
  mul_one a := by rw [mul_comm_aux, one_mul_aux]
  mul_comm := mul_comm_aux
  mul_assoc f g h := by
    ext k
    have h1 := mul_triple f g h k
    have h2 : (f * (g * h)).coeff k = ((h * g) * f).coeff k := by
      rw [mul_comm_aux f (g * h), mul_comm_aux g h]
    rw [h1, h2, mul_triple h g f k]
    let e : ((Fin (d + 1) × Fin (d + 1)) × Fin (d + 1)) ≃
        ((Fin (d + 1) × Fin (d + 1)) × Fin (d + 1)) :=
      { toFun := fun t => ((t.2, t.1.2), t.1.1)
        invFun := fun t => ((t.2, t.1.2), t.1.1)
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    refine (Finset.sum_congr rfl fun ⟨⟨i, j⟩, l⟩ _ => ?_).trans (Equiv.sum_comp e _)
    dsimp [e]
    have hadd : i.1 + j.1 + l.1 = l.1 + j.1 + i.1 := by omega
    simp_rw [hadd]
    split_ifs
    · ring
    · rfl

/-- Canonical ring homomorphism `R →+* CyclicExt d z₀` sending `a ↦ a · 1`. -/
def baseRingHom (d : ℕ) (z₀ : R) : R →+* CyclicExt d z₀ where
  toFun a := ⟨fun k => if k.1 = 0 then a else 0⟩
  map_one' := rfl
  map_zero' := by ext k; simp
  map_add' a b := by
    ext k; dsimp
    split_ifs <;> simp
  map_mul' a b := by
    ext k
    simp only [mul_coeff]
    rw [Finset.sum_eq_single ((0 : Fin (d + 1)), (0 : Fin (d + 1)))]
    · have h0 : ((0 : Fin (d + 1)).1 + (0 : Fin (d + 1)).1) = 0 := rfl
      rw [h0]
      simp [eq_comm]
    · rintro ⟨i, j⟩ _ hne
      by_cases hi0 : i.1 = 0
      · by_cases hj0 : j.1 = 0
        · exfalso
          exact hne (Prod.ext (Fin.ext hi0) (Fin.ext hj0))
        · simp [hi0, hj0]
      · simp [hi0]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))

@[simp]
theorem baseRingHom_coeff (a : R) (k : Fin (d + 1)) :
    (baseRingHom d z₀ a).coeff k = if k.1 = 0 then a else 0 := rfl

theorem baseRingHom_mul (a : R) (f : CyclicExt d z₀) :
    baseRingHom d z₀ a * f = ⟨fun k => a * f.coeff k⟩ := by
  ext k
  simp only [mul_coeff]
  rw [Finset.sum_eq_single ((0 : Fin (d + 1)), k)]
  · have hmod : (0 + k.1) % (d + 1) = k.1 := by
      rw [Nat.zero_add]; exact Nat.mod_eq_of_lt k.2
    have hdiv : (0 + k.1) / (d + 1) = 0 := by
      rw [Nat.zero_add]; exact Nat.div_eq_of_lt k.2
    change (if (0 + k.1) % (d + 1) = k.1 then
      z₀ ^ ((0 + k.1) / (d + 1)) * ((if (0 : ℕ) = 0 then a else 0) * f.coeff k) else 0) =
        a * f.coeff k
    rw [hmod, hdiv]
    simp
  · rintro ⟨i, j⟩ _ hne
    by_cases hi0 : i.1 = 0
    · have hi_eq : i = 0 := Fin.ext hi0
      subst hi_eq
      have hj_ne : j ≠ k := fun h => hne (by rw [h])
      have hmod : (0 + j.1) % (d + 1) = j.1 := by
        rw [Nat.zero_add]; exact Nat.mod_eq_of_lt j.2
      have hjk : j.1 ≠ k.1 := fun h => hj_ne (Fin.ext h)
      change (if (0 + j.1) % (d + 1) = k.1 then
        z₀ ^ ((0 + j.1) / (d + 1)) * ((if (0 : ℕ) = 0 then a else 0) * f.coeff j) else 0) = 0
      rw [hmod]
      simp [hjk]
    · change (if (i.1 + j.1) % (d + 1) = k.1 then
        z₀ ^ ((i.1 + j.1) / (d + 1)) * ((if i.1 = 0 then a else 0) * f.coeff j) else 0) = 0
      simp [hi0]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ _))

instance [Algebra ℝ R] : Module ℝ (CyclicExt d z₀) where
  one_smul a := by ext k; exact one_smul ℝ _
  mul_smul r s a := by ext k; exact mul_smul r s _
  smul_zero r := by ext k; exact smul_zero r
  smul_add r a b := by ext k; exact smul_add r _ _
  add_smul r s a := by ext k; exact add_smul r s _
  zero_smul a := by ext k; exact zero_smul ℝ _

instance [Algebra ℝ R] : Algebra ℝ (CyclicExt d z₀) :=
  Algebra.ofModule
    (fun r x y => by
      ext k
      simp only [mul_coeff, smul_coeff, Finset.smul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs
      · rw [smul_mul_assoc, mul_smul_comm]
      · exact (smul_zero r).symm)
    (fun r x y => by
      ext k
      simp only [mul_coeff, smul_coeff, Finset.smul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs
      · rw [mul_smul_comm, mul_smul_comm]
      · exact (smul_zero r).symm)

/-- Linear equivalence `(Fin (d + 1) → R) ≃ₗ[ℝ] CyclicExt d z₀`. -/
def piEquiv [Algebra ℝ R] (d : ℕ) (z₀ : R) : (Fin (d + 1) → R) ≃ₗ[ℝ] CyclicExt d z₀ where
  toFun f := ⟨f⟩
  invFun f := f.coeff
  left_inv _ := rfl
  right_inv f := by cases f; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := by ext k; rfl

instance [Algebra ℝ R] [FiniteDimensional ℝ R] : FiniteDimensional ℝ (CyclicExt d z₀) :=
  Module.Finite.equiv (piEquiv d z₀)

/-- Canonical `ℝ`-algebra embedding `R →ₐ[ℝ] CyclicExt d z₀`. -/
def baseAlgHom [Algebra ℝ R] (d : ℕ) (z₀ : R) : R →ₐ[ℝ] CyclicExt d z₀ where
  toRingHom := baseRingHom d z₀
  commutes' c := by
    ext k
    change (baseRingHom d z₀ (algebraMap ℝ R c)).coeff k =
      (algebraMap ℝ (CyclicExt d z₀) c).coeff k
    rw [baseRingHom_coeff, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    simp only [smul_coeff, one_coeff]
    split_ifs <;> simp

/-- Monomial `a · ξ^i` in `CyclicExt d z₀` (`0 ≤ i ≤ d`). -/
def monomial (i : Fin (d + 1)) (a : R) : CyclicExt d z₀ where
  coeff k := if k = i then a else 0

@[simp]
theorem monomial_coeff (i k : Fin (d + 1)) (a : R) :
    (monomial (z₀ := z₀) i a).coeff k = if k = i then a else 0 := rfl

@[simp]
theorem monomial_zero_right (i : Fin (d + 1)) :
    (monomial (d := d) (z₀ := z₀) i (0 : R)) = 0 := by
  ext k; simp

theorem monomial_add (i : Fin (d + 1)) (a b : R) :
    monomial (d := d) (z₀ := z₀) i (a + b) = monomial i a + monomial i b := by
  ext k; simp only [monomial_coeff, add_coeff]; split_ifs <;> simp

theorem monomial_smul [Algebra ℝ R] (i : Fin (d + 1)) (c : ℝ) (a : R) :
    monomial (d := d) (z₀ := z₀) i (c • a) = c • monomial i a := by
  ext k; simp only [monomial_coeff, smul_coeff]; split_ifs <;> simp

theorem monomial_mul_monomial (i j : Fin (d + 1)) (a b : R) :
    (monomial (d := d) (z₀ := z₀) i a) * (monomial j b) =
      monomial ⟨(i.1 + j.1) % (d + 1), Nat.mod_lt _ (Nat.succ_pos d)⟩
        (z₀ ^ ((i.1 + j.1) / (d + 1)) * (a * b)) := by
  ext k
  simp only [mul_coeff, monomial_coeff]
  rw [Finset.sum_eq_single (i, j)]
  · let k₀ : Fin (d + 1) := ⟨(i.1 + j.1) % (d + 1), Nat.mod_lt _ (Nat.succ_pos d)⟩
    change (if (i.1 + j.1) % (d + 1) = k.1 then
        z₀ ^ ((i.1 + j.1) / (d + 1)) * ((if i = i then a else 0) * (if j = j then b else 0))
      else 0) = if k = k₀ then z₀ ^ ((i.1 + j.1) / (d + 1)) * (a * b) else 0
    by_cases hk : k = k₀
    · have hmod : (i.1 + j.1) % (d + 1) = k.1 := (congrArg Fin.val hk).symm
      simp only [hk, hmod, ↓reduceIte]
    · have hmod : (i.1 + j.1) % (d + 1) ≠ k.1 := fun h => hk (Fin.ext h.symm)
      simp only [hk, hmod, ↓reduceIte]
  · rintro ⟨i', j'⟩ _ hne
    by_cases hi : i' = i
    · have hj : j' ≠ j := fun h => hne (Prod.ext hi h)
      simp [hi, hj]
    · simp [hi]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ _))

theorem eq_sum_monomial (f : CyclicExt d z₀) :
    f = ∑ i : Fin (d + 1), monomial i (f.coeff i) := by
  ext k
  have hcoeff : ∀ (s : Finset (Fin (d + 1))) (g : Fin (d + 1) → CyclicExt d z₀),
      (∑ i ∈ s, g i).coeff k = ∑ i ∈ s, (g i).coeff k := by
    intro s g
    classical
    refine Finset.induction_on s (by simp) fun i s hi ih => ?_
    rw [Finset.sum_insert hi, add_coeff, ih, Finset.sum_insert hi]
  rw [hcoeff]
  simp [monomial_coeff]

theorem gen_pow_eq_monomial (hd : 1 ≤ d) :
    ∀ m : ℕ, (hm : m ≤ d) →
      (monomial (d := d) (z₀ := z₀) ⟨1, by omega⟩ (1 : R)) ^ m =
        monomial ⟨m, by omega⟩ (1 : R)
  | 0, _ => by
    ext k
    simp only [pow_zero, one_coeff, monomial_coeff]
    have hiff : (k.1 = 0) ↔ (k = ⟨0, Nat.succ_pos d⟩) :=
      ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    by_cases hk : k.1 = 0
    · have hk' := hiff.mp hk
      simp only [hk', ↓reduceIte]
    · have hkne : k ≠ ⟨0, Nat.succ_pos d⟩ := fun h => hk (hiff.mpr h)
      simp only [hk, hkne, ↓reduceIte]
  | m + 1, hm => by
    rw [pow_succ, gen_pow_eq_monomial hd m (by omega), monomial_mul_monomial]
    have hmod : (m + 1) % (d + 1) = m + 1 := Nat.mod_eq_of_lt (by omega)
    have hdiv : (m + 1) / (d + 1) = 0 := Nat.div_eq_of_lt (by omega)
    ext k
    simp only [monomial_coeff, hdiv, pow_zero, mul_one]
    have hfin : (⟨(m + 1) % (d + 1), Nat.mod_lt _ (Nat.succ_pos d)⟩ : Fin (d + 1)) =
        ⟨m + 1, by omega⟩ := Fin.ext hmod
    rw [hfin]

theorem gen_pow_top (hd : 1 ≤ d) :
    (monomial (d := d) (z₀ := z₀) ⟨1, by omega⟩ (1 : R)) ^ (d + 1) =
      baseRingHom d z₀ z₀ := by
  rw [pow_succ, gen_pow_eq_monomial hd d le_rfl, monomial_mul_monomial]
  have hmod : (d + 1) % (d + 1) = 0 := Nat.mod_self (d + 1)
  have hdiv : (d + 1) / (d + 1) = 1 := Nat.div_self (Nat.succ_pos d)
  ext k
  simp only [monomial_coeff, baseRingHom_coeff, hdiv, pow_one, mul_one]
  have hfin : (⟨(d + 1) % (d + 1), Nat.mod_lt _ (Nat.succ_pos d)⟩ : Fin (d + 1)) =
      ⟨0, Nat.succ_pos d⟩ := Fin.ext hmod
  rw [hfin]
  have hiff : (k = ⟨0, Nat.succ_pos d⟩) ↔ (k.1 = 0) :=
    ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
  by_cases hk : k.1 = 0
  · have hk' := hiff.mpr hk
    simp only [hk', ↓reduceIte]
  · have hkne : k ≠ ⟨0, Nat.succ_pos d⟩ := fun h => hk (hiff.mp h)
    simp only [hk, hkne, ↓reduceIte]

end CommRingAndAlgebra

end CyclicExt

/-! ### Grading and Poincaré Duality on `CyclicExt d (z₀ : A.Carrier)` -/

section CyclicGPDA

variable {n : ℕ} (A : GradedPoincareDualityAlgebra n) (d : ℕ) (z₀ : A.piece (d + 1))

/-- Degree-`k` homogeneous piece of `A[ξ]/(ξ^{d + 1} - z₀)`: elements `∑_{i = 0}^d a_i ξ^i` with
`a_i ∈ A.piece (k - i)` for `i ≤ k` and `a_i = 0` for `i > k`. -/
def cyclicPiece (k : ℕ) : Submodule ℝ (CyclicExt d (z₀ : A.Carrier)) where
  carrier := {f | ∀ i : Fin (d + 1),
    (i.1 ≤ k → f.coeff i ∈ A.piece (k - i.1)) ∧ (k < i.1 → f.coeff i = 0)}
  zero_mem' := fun _ => ⟨fun _ => Submodule.zero_mem _, fun _ => rfl⟩
  add_mem' {f g} hf hg i :=
    ⟨fun hik => Submodule.add_mem _ ((hf i).1 hik) ((hg i).1 hik),
     fun hki => by simp [(hf i).2 hki, (hg i).2 hki]⟩
  smul_mem' c {f} hf i :=
    ⟨fun hik => Submodule.smul_mem _ c ((hf i).1 hik),
     fun hki => by simp [(hf i).2 hki]⟩

theorem monomial_mem_cyclicPiece (i : Fin (d + 1)) {m : ℕ} {a : A.Carrier}
    (ha : a ∈ A.piece m) :
    CyclicExt.monomial (d := d) (z₀ := (z₀ : A.Carrier)) i a ∈ cyclicPiece A d z₀ (m + i.1) := by
  intro j
  by_cases hji : j = i
  · subst hji
    refine ⟨fun _ => ?_, fun hlt => by omega⟩
    simp only [CyclicExt.monomial_coeff, ↓reduceIte]
    have hsub : m + j.1 - j.1 = m := Nat.add_sub_cancel m j.1
    rwa [hsub]
  · refine ⟨fun _ => ?_, fun _ => ?_⟩
    · simp only [CyclicExt.monomial_coeff, hji, ↓reduceIte]; exact Submodule.zero_mem _
    · simp only [CyclicExt.monomial_coeff, hji, ↓reduceIte]

instance instGradedMonoidCyclicPiece : SetLike.GradedMonoid (cyclicPiece A d z₀) where
  one_mem := by
    intro i
    by_cases hi0 : i.1 = 0
    · refine ⟨fun _ => ?_, fun hlt => by omega⟩
      simp only [CyclicExt.one_coeff, hi0, ↓reduceIte]
      simpa using one_mem_piece_zero A
    · refine ⟨fun _ => ?_, fun _ => ?_⟩
      · simp only [CyclicExt.one_coeff, hi0, ↓reduceIte]; exact Submodule.zero_mem _
      · simp only [CyclicExt.one_coeff, hi0, ↓reduceIte]
  mul_mem k₁ k₂ f g hf hg i := by
    simp only [CyclicExt.mul_coeff]
    refine ⟨fun hik => ?_, fun hki => ?_⟩
    · refine Submodule.sum_mem _ fun p _ => ?_
      by_cases hmod : (p.1.1 + p.2.1) % (d + 1) = i.1
      · simp only [hmod, ↓reduceIte]
        by_cases hp1 : p.1.1 ≤ k₁
        · by_cases hp2 : p.2.1 ≤ k₂
          · let q := (p.1.1 + p.2.1) / (d + 1)
            have hdiv_mod : (d + 1) * q + i.1 = p.1.1 + p.2.1 := by
              rw [← hmod]; exact Nat.div_add_mod (p.1.1 + p.2.1) (d + 1)
            have hzpow : (z₀ : A.Carrier) ^ q ∈ A.piece (q * (d + 1)) := by
              have h := SetLike.pow_mem_graded q z₀.2
              simpa [smul_eq_mul] using h
            have hf1 : f.coeff p.1 ∈ A.piece (k₁ - p.1.1) := (hf p.1).1 hp1
            have hg2 : g.coeff p.2 ∈ A.piece (k₂ - p.2.1) := (hg p.2).1 hp2
            have hprod := SetLike.mul_mem_graded hzpow (SetLike.mul_mem_graded hf1 hg2)
            have hdeg : q * (d + 1) + ((k₁ - p.1.1) + (k₂ - p.2.1)) = (k₁ + k₂) - i.1 := by
              have hmul_c : q * (d + 1) = (d + 1) * q := Nat.mul_comm _ _
              omega
            rwa [hdeg] at hprod
          · rw [(hg p.2).2 (by omega), mul_zero, mul_zero]
            exact Submodule.zero_mem _
        · rw [(hf p.1).2 (by omega), zero_mul, mul_zero]
          exact Submodule.zero_mem _
      · simp only [hmod, ↓reduceIte]
        exact Submodule.zero_mem _
    · refine Finset.sum_eq_zero fun p _ => ?_
      by_cases hmod : (p.1.1 + p.2.1) % (d + 1) = i.1
      · simp only [hmod, ↓reduceIte]
        have hle_mod : i.1 ≤ p.1.1 + p.2.1 := by
          rw [← hmod]; exact Nat.mod_le _ _
        by_cases hp1 : p.1.1 ≤ k₁
        · have hp2 : k₂ < p.2.1 := by omega
          rw [(hg p.2).2 hp2, mul_zero, mul_zero]
        · rw [(hf p.1).2 (by omega), zero_mul, mul_zero]
      · simp [hmod]

noncomputable def cyclicCompMap (i : Fin (d + 1)) (m : ℕ) :
    CyclicExt d (z₀ : A.Carrier) →ₗ[ℝ] cyclicPiece A d z₀ (m + i.1) where
  toFun f :=
    ⟨CyclicExt.monomial i (projPiece A m (f.coeff i)).1,
     monomial_mem_cyclicPiece A d z₀ i (projPiece A m (f.coeff i)).2⟩
  map_add' f g := by
    apply Subtype.ext
    have h : (projPiece A m (f.coeff i + g.coeff i)).1 =
        (projPiece A m (f.coeff i)).1 + (projPiece A m (g.coeff i)).1 := by
      rw [map_add]; rfl
    change CyclicExt.monomial i (projPiece A m (f.coeff i + g.coeff i)).1 = _
    rw [h, CyclicExt.monomial_add]; rfl
  map_smul' c f := by
    apply Subtype.ext
    have h : (projPiece A m (c • f.coeff i)).1 =
        c • (projPiece A m (f.coeff i)).1 := by
      rw [map_smul]; rfl
    change CyclicExt.monomial i (projPiece A m (c • f.coeff i)).1 = _
    rw [h, CyclicExt.monomial_smul]; rfl

/-- Homogeneous decomposition map `CyclicExt d z₀ →ₗ[ℝ] ⨁ k, cyclicPiece A d z₀ k`. -/
noncomputable def cyclicDecomp :
    CyclicExt d (z₀ : A.Carrier) →ₗ[ℝ] ⨁ k : ℕ, cyclicPiece A d z₀ k :=
  ∑ i : Fin (d + 1),
    ∑ m ∈ Finset.range (n + 1),
      (DirectSum.lof ℝ ℕ (fun k => ↥(cyclicPiece A d z₀ k)) (m + i.1)).comp
        (cyclicCompMap A d z₀ i m)

theorem sum_projPiece_eq (x : A.Carrier) :
    ∑ m ∈ Finset.range (n + 1), (projPiece A m x : A.Carrier) = x := by
  classical
  conv_rhs => rw [← DirectSum.sum_support_decompose A.piece x]
  symm
  refine Finset.sum_subset_zero_on_sdiff
    (fun m hm => by
      by_contra hnot
      rw [Finset.mem_range, not_lt] at hnot
      have hgt : n < m := by omega
      let y : A.Carrier := (DirectSum.decompose A.piece x m : A.Carrier)
      have hy : y ∈ A.piece m := (DirectSum.decompose A.piece x m).2
      rw [A.vanish_gt m hgt] at hy
      exact (DFinsupp.mem_support_toFun _ m).mp hm (Subtype.ext hy))
    (fun m hm => by
      have hnot := (Finset.mem_sdiff.mp hm).2
      have h0 : DirectSum.decompose A.piece x m = 0 := by
        by_contra hne
        exact hnot ((DFinsupp.mem_support_toFun _ m).mpr hne)
      change (DirectSum.decompose A.piece x m : A.Carrier) = 0
      rw [h0]; rfl)
    (fun m _ => rfl)

theorem cyclicLof_eq_of_eq {q₁ q₂ : ℕ} (hq : q₁ = q₂)
    {v₁ : cyclicPiece A d z₀ q₁} {v₂ : cyclicPiece A d z₀ q₂} (hv : v₁.1 = v₂.1) :
    DirectSum.lof ℝ ℕ (fun q => ↥(cyclicPiece A d z₀ q)) q₁ v₁ =
      DirectSum.lof ℝ ℕ (fun q => ↥(cyclicPiece A d z₀ q)) q₂ v₂ := by
  subst hq
  congr 1
  exact Subtype.ext hv

noncomputable instance instGradedAlgebraCyclicPiece : GradedAlgebra (cyclicPiece A d z₀) where
  decompose' := cyclicDecomp A d z₀
  left_inv f := by
    change DirectSum.coeLinearMap (cyclicPiece A d z₀) (cyclicDecomp A d z₀ f) = f
    unfold cyclicDecomp
    simp only [LinearMap.sum_apply, map_sum, LinearMap.comp_apply,
      DirectSum.lof_eq_of, DirectSum.coeLinearMap_of]
    conv_rhs => rw [CyclicExt.eq_sum_monomial f]
    refine Finset.sum_congr rfl fun i _ => ?_
    ext k
    have hcoeff_sum : ∀ (s : Finset ℕ) (g : ℕ → CyclicExt d (z₀ : A.Carrier)),
        (∑ m ∈ s, g m).coeff k = ∑ m ∈ s, (g m).coeff k := by
      intro s g
      classical
      refine Finset.induction_on s (by simp) fun m s hm ih => ?_
      rw [Finset.sum_insert hm, CyclicExt.add_coeff, ih, Finset.sum_insert hm]
    rw [hcoeff_sum]
    change ∑ m ∈ Finset.range (n + 1),
      (CyclicExt.monomial i (projPiece A m (f.coeff i)).1).coeff k = _
    simp only [CyclicExt.monomial_coeff]
    by_cases hki : k = i
    · subst hki
      simp only [↓reduceIte]
      exact sum_projPiece_eq A (f.coeff k)
    · simp [hki]
  right_inv x := by
    change cyclicDecomp A d z₀ (DirectSum.coeLinearMap (cyclicPiece A d z₀) x) = x
    refine DirectSum.induction_on x ?_ ?_ ?_
    · simp
    · intro k u
      rw [DirectSum.coeLinearMap_of]
      unfold cyclicDecomp
      simp only [LinearMap.sum_apply, LinearMap.comp_apply]
      have hterm : ∀ i : Fin (d + 1),
          ∑ m ∈ Finset.range (n + 1),
            DirectSum.lof ℝ ℕ (fun q => ↥(cyclicPiece A d z₀ q)) (m + i.1)
              ⟨CyclicExt.monomial i (projPiece A m (u.1.coeff i)).1,
               monomial_mem_cyclicPiece A d z₀ i (projPiece A m (u.1.coeff i)).2⟩ =
          DirectSum.lof ℝ ℕ (fun q => ↥(cyclicPiece A d z₀ q)) k
            ⟨CyclicExt.monomial i (u.1.coeff i), by
              by_cases hik : i.1 ≤ k
              · have hmem := monomial_mem_cyclicPiece A d z₀ i ((u.2 i).1 hik)
                have hadd : (k - i.1) + i.1 = k := Nat.sub_add_cancel hik
                rwa [hadd] at hmem
              · rw [(u.2 i).2 (by omega), CyclicExt.monomial_zero_right]
                exact Submodule.zero_mem _⟩ := by
        intro i
        by_cases hik : i.1 ≤ k
        · by_cases hkn : k - i.1 ≤ n
          · rw [Finset.sum_eq_single (k - i.1)]
            · have hmem_u : u.1.coeff i ∈ A.piece (k - i.1) := (u.2 i).1 hik
              have hproj : (projPiece A (k - i.1) (u.1.coeff i)).1 = u.1.coeff i :=
                congrArg Subtype.val (projPiece_of_mem A (k - i.1) hmem_u)
              exact cyclicLof_eq_of_eq A d z₀ (Nat.sub_add_cancel hik) (by simp [hproj])
            · intro m _ hm_ne
              have hmem_u : u.1.coeff i ∈ A.piece (k - i.1) := (u.2 i).1 hik
              have hproj0 : (projPiece A m (u.1.coeff i)).1 = 0 := by
                change (DirectSum.decompose A.piece (u.1.coeff i) m : A.Carrier) = 0
                rw [DirectSum.decompose_of_mem_ne A.piece hmem_u (Ne.symm hm_ne)]
              have hzero_sub : (⟨CyclicExt.monomial i (projPiece A m (u.1.coeff i)).1,
                  monomial_mem_cyclicPiece A d z₀ i (projPiece A m (u.1.coeff i)).2⟩ :
                  cyclicPiece A d z₀ (m + i.1)) = 0 := by
                apply Subtype.ext
                change CyclicExt.monomial i (projPiece A m (u.1.coeff i)).1 = 0
                rw [hproj0, CyclicExt.monomial_zero_right]
              rw [hzero_sub, map_zero]
            · intro hnot
              exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)))
          · have hmem_u : u.1.coeff i ∈ A.piece (k - i.1) := (u.2 i).1 hik
            have hu0 : u.1.coeff i = 0 := by
              rw [A.vanish_gt (k - i.1) (by omega)] at hmem_u
              exact hmem_u
            simp only [hu0, map_zero, ZeroMemClass.coe_zero, CyclicExt.monomial_zero_right]
            have h0R : (⟨0, _⟩ : cyclicPiece A d z₀ k) = 0 := rfl
            rw [h0R, map_zero]
            refine Finset.sum_eq_zero fun m _ => ?_
            have h0L : (⟨0, _⟩ : cyclicPiece A d z₀ (m + i.1)) = 0 := rfl
            rw [h0L, map_zero]
        · have hu0 : u.1.coeff i = 0 := (u.2 i).2 (by omega)
          simp only [hu0, map_zero, ZeroMemClass.coe_zero, CyclicExt.monomial_zero_right]
          have h0R : (⟨0, _⟩ : cyclicPiece A d z₀ k) = 0 := rfl
          rw [h0R, map_zero]
          refine Finset.sum_eq_zero fun m _ => ?_
          have h0L : (⟨0, _⟩ : cyclicPiece A d z₀ (m + i.1)) = 0 := rfl
          rw [h0L, map_zero]
      dsimp [cyclicCompMap]
      simp_rw [hterm]
      rw [← map_sum, DirectSum.lof_eq_of]
      congr 1
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum]
      exact (CyclicExt.eq_sum_monomial u.1).symm
    · intro x₁ x₂ hx₁ hx₂
      rw [map_add, map_add, hx₁, hx₂]

/-- Top-degree linear functional `f ↦ A.deg (f.coeff (Fin.last d))` on `CyclicExt d z₀`. -/
def cyclicDeg : CyclicExt d (z₀ : A.Carrier) →ₗ[ℝ] ℝ where
  toFun f := A.deg (f.coeff (Fin.last d))
  map_add' f g := map_add A.deg (f.coeff (Fin.last d)) (g.coeff (Fin.last d))
  map_smul' c f := map_smul A.deg c (f.coeff (Fin.last d))

theorem cyclic_poincare_left (k : ℕ) (hk : k ≤ n + d)
    (f : CyclicExt d (z₀ : A.Carrier)) (hf : f ∈ cyclicPiece A d z₀ k)
    (hpair : ∀ g ∈ cyclicPiece A d z₀ (n + d - k), cyclicDeg A d z₀ (f * g) = 0) :
    f = 0 := by
  classical
  by_contra hf_ne
  let supp : Finset (Fin (d + 1)) := Finset.univ.filter fun i => f.coeff i ≠ 0
  have hsupp_ne : supp.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hf_ne
    ext i
    by_contra hi
    have hmem : i ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    rw [hemp] at hmem
    exact Finset.notMem_empty i hmem
  let i₁ : Fin (d + 1) := supp.max' hsupp_ne
  have hi₁_ne : f.coeff i₁ ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem supp hsupp_ne)).2
  have hi₁_max : ∀ i : Fin (d + 1), f.coeff i ≠ 0 → i ≤ i₁ := fun i hi =>
    Finset.le_max' supp i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  have hi₁_le_k : i₁.1 ≤ k := by
    by_contra hgt
    exact hi₁_ne ((hf i₁).2 (by omega))
  have hfi₁_mem : f.coeff i₁ ∈ A.piece (k - i₁.1) := (hf i₁).1 hi₁_le_k
  have hki₁_le_n : k - i₁.1 ≤ n := by
    by_contra hgt
    have hm := hfi₁_mem
    rw [A.vanish_gt (k - i₁.1) (by omega)] at hm
    exact hi₁_ne hm
  have hex_w : ∃ w ∈ A.piece (n - (k - i₁.1)), A.deg (f.coeff i₁ * w) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hi₁_ne (A.poincare_duality.1 (k - i₁.1) hki₁_le_n (f.coeff i₁) hfi₁_mem hall)
  rcases hex_w with ⟨w, hw_mem, hw_ne⟩
  let j₁ : Fin (d + 1) := ⟨d - i₁.1, by omega⟩
  let g : CyclicExt d (z₀ : A.Carrier) := CyclicExt.monomial j₁ w
  have hg_mem : g ∈ cyclicPiece A d z₀ (n + d - k) := by
    have hm := monomial_mem_cyclicPiece A d z₀ j₁ hw_mem
    have hdeg : (n - (k - i₁.1)) + j₁.1 = n + d - k := by
      dsimp [j₁]; omega
    rwa [hdeg] at hm
  have hpair_g := hpair g hg_mem
  have htop : (f * g).coeff (Fin.last d) = f.coeff i₁ * w := by
    simp only [CyclicExt.mul_coeff, g, CyclicExt.monomial_coeff]
    rw [Finset.sum_eq_single (i₁, j₁)]
    · have hsum : i₁.1 + j₁.1 = d := by dsimp [j₁]; omega
      have hmod : (i₁.1 + j₁.1) % (d + 1) = (Fin.last d).1 := by
        rw [hsum, Fin.val_last]; exact Nat.mod_eq_of_lt (Nat.lt_succ_self d)
      have hdiv : (i₁.1 + j₁.1) / (d + 1) = 0 := by
        rw [hsum]; exact Nat.div_eq_of_lt (Nat.lt_succ_self d)
      simp [hmod, hdiv]
    · rintro ⟨i, j⟩ _ hne
      by_cases hjj₁ : j = j₁
      · subst hjj₁
        have hii₁ : i ≠ i₁ := fun h => hne (Prod.ext h rfl)
        by_cases hfi0 : f.coeff i = 0
        · simp [hfi0]
        · have hi_le : i.1 ≤ i₁.1 := hi₁_max i hfi0
          have hi_lt : i.1 < i₁.1 := lt_of_le_of_ne hi_le (fun h => hii₁ (Fin.ext h))
          have hsum_lt : i.1 + j₁.1 < d := by dsimp [j₁]; omega
          have hmod_lt : (i.1 + j₁.1) % (d + 1) = i.1 + j₁.1 :=
            Nat.mod_eq_of_lt (by omega)
          have hmod_ne : (i.1 + j₁.1) % (d + 1) ≠ d := by
            rw [hmod_lt]; omega
          simp [Fin.val_last, hmod_ne]
      · simp [hjj₁]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  dsimp [cyclicDeg] at hpair_g
  rw [htop] at hpair_g
  exact hw_ne hpair_g

/-- Graded Poincaré duality `ℝ`-algebra `A[ξ]/(ξ^{d + 1} - z₀)` of formal dimension `n + d`. -/
noncomputable def cyclicGPDA : GradedPoincareDualityAlgebra (n + d) where
  Carrier := CyclicExt d (z₀ : A.Carrier)
  piece := cyclicPiece A d z₀
  connected := by
    constructor
    · apply le_antisymm
      · intro f hf
        have hf0 : f.coeff 0 ∈ A.piece 0 := (hf 0).1 (Nat.zero_le 0)
        rcases eq_smul_one_of_mem_piece_zero A hf0 with ⟨c, hc⟩
        rw [Submodule.mem_span_singleton]
        refine ⟨c, ?_⟩
        ext i
        simp only [CyclicExt.smul_coeff, CyclicExt.one_coeff]
        by_cases hi0 : i.1 = 0
        · have hi_eq : i = 0 := Fin.ext hi0
          subst hi_eq
          exact hc.symm
        · simp only [hi0, ↓reduceIte, smul_zero]
          exact ((hf i).2 (Nat.pos_of_ne_zero hi0)).symm
      · rw [Submodule.span_singleton_le_iff_mem]
        exact (instGradedMonoidCyclicPiece A d z₀).one_mem
    · intro h10
      have h0 : (1 : CyclicExt d (z₀ : A.Carrier)).coeff 0 = (0 : CyclicExt d (z₀ : A.Carrier)).coeff 0 :=
        congrFun (congrArg CyclicExt.coeff h10) 0
      change (1 : A.Carrier) = 0 at h0
      exact A.connected.2 h0
  vanish_gt k hk := by
    rw [eq_bot_iff]
    intro f hf
    change f = 0
    ext i
    by_cases hik : i.1 ≤ k
    · have hgt : n < k - i.1 := by have := i.2; omega
      have hm := (hf i).1 hik
      rw [A.vanish_gt (k - i.1) hgt] at hm
      exact hm
    · exact (hf i).2 (by omega)
  deg := cyclicDeg A d z₀
  deg_vanish k hk f hf := by
    dsimp [cyclicDeg]
    by_cases hdk : d ≤ k
    · have hmem : f.coeff (Fin.last d) ∈ A.piece (k - d) := by
        simpa [Fin.val_last] using (hf (Fin.last d)).1 (by simp [Fin.val_last, hdk])
      exact A.deg_vanish (k - d) (by omega) _ hmem
    · have h0 : f.coeff (Fin.last d) = 0 := (hf (Fin.last d)).2 (by simp [Fin.val_last]; omega)
      rw [h0, map_zero]
  poincare_duality := by
    constructor
    · exact cyclic_poincare_left A d z₀
    · intro k hk g hg hpair
      have hsub : n + d - (n + d - k) = k := by omega
      refine cyclic_poincare_left A d z₀ (n + d - k) (by omega) g hg fun f hf => ?_
      rw [hsub] at hf
      rw [mul_comm]
      exact hpair f hf

/-- Chern-class tuple `(0, …, 0, -z₀)` for the cyclic root extension `A[ξ]/(ξ^{d + 1} - z₀)`. -/
def cyclicChern : (j : Fin (d + 1)) → A.piece (j.1 + 1) :=
  fun j =>
    if h : j.1 = d then
      ⟨-(z₀ : A.Carrier), by
        let w : A.Carrier := -(z₀ : A.Carrier)
        have hm : w ∈ A.piece (d + 1) := Submodule.neg_mem (A.piece (d + 1)) z₀.2
        rwa [← h] at hm⟩
    else 0

/-- Tautological degree-`1` generator `ξ` of `cyclicGPDA A d z₀` when `1 ≤ d`. -/
def cyclicGen (hd : 1 ≤ d) : (cyclicGPDA A d z₀).piece 1 :=
  ⟨CyclicExt.monomial ⟨1, by omega⟩ 1, by
    show CyclicExt.monomial ⟨1, by omega⟩ 1 ∈ cyclicPiece A d z₀ 1
    simpa using monomial_mem_cyclicPiece A d z₀ ⟨1, by omega⟩ (one_mem_piece_zero A)⟩

theorem cyclicGPDA_isProjectiveBundle (hd : 1 ≤ d) :
    IsProjectiveBundleGPDA A d (cyclicChern A d z₀) (cyclicGPDA A d z₀)
      (CyclicExt.baseAlgHom d (z₀ : A.Carrier)) (cyclicGen A d z₀ hd) := by
  let ι : A.Carrier →ₐ[ℝ] CyclicExt d (z₀ : A.Carrier) :=
    CyclicExt.baseAlgHom d (z₀ : A.Carrier)
  let ξ₀ : CyclicExt d (z₀ : A.Carrier) := CyclicExt.monomial ⟨1, by omega⟩ 1
  have hpow : ∀ i : Fin (d + 1), ξ₀ ^ i.1 = CyclicExt.monomial i (1 : A.Carrier) := fun i =>
    CyclicExt.gen_pow_eq_monomial (z₀ := (z₀ : A.Carrier)) hd i.1 (Nat.lt_succ_iff.mp i.2)
  have hlin_sum : ∀ a : Fin (d + 1) → A.Carrier,
      (∑ i : Fin (d + 1), ι (a i) * ξ₀ ^ i.1) = ⟨a⟩ := by
    intro a
    apply CyclicExt.ext
    ext k
    have hcoeff : ∀ (s : Finset (Fin (d + 1))) (g : Fin (d + 1) → CyclicExt d (z₀ : A.Carrier)),
        (∑ i ∈ s, g i).coeff k = ∑ i ∈ s, (g i).coeff k := by
      intro s g
      classical
      refine Finset.induction_on s (by simp) fun i s hi ih => ?_
      rw [Finset.sum_insert hi, CyclicExt.add_coeff, ih, Finset.sum_insert hi]
    rw [hcoeff]
    have hterm : ∀ i : Fin (d + 1),
        (ι (a i) * ξ₀ ^ i.1).coeff k = if k = i then a i else 0 := by
      intro i
      rw [hpow i]
      change (CyclicExt.baseRingHom d (z₀ : A.Carrier) (a i) *
        CyclicExt.monomial i (1 : A.Carrier)).coeff k = _
      rw [CyclicExt.baseRingHom_mul]
      simp only [CyclicExt.monomial_coeff]
      split_ifs <;> simp
    simp_rw [hterm]
    simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k x hx
    show ι x ∈ cyclicPiece A d z₀ k
    have hm := monomial_mem_cyclicPiece A d z₀ 0 hx
    have hmon0 : CyclicExt.monomial (d := d) (z₀ := (z₀ : A.Carrier)) 0 x = ι x := by
      apply CyclicExt.ext
      ext j
      change (if j = 0 then x else 0) = if j.1 = 0 then x else 0
      have hiff : (j = 0) ↔ (j.1 = 0) :=
        ⟨fun h => by rw [h]; rfl, fun h => Fin.ext h⟩
      by_cases hj : j.1 = 0
      · have hj' := hiff.mpr hj
        subst hj'
        rfl
      · have hjne : j ≠ 0 := fun h => hj (hiff.mp h)
        simp only [hj, hjne, ↓reduceIte]
    simpa [hmon0] using hm
  · show ξ₀ ^ (d + 1) + ∑ j : Fin (d + 1), ι (cyclicChern A d z₀ j : A.Carrier) * ξ₀ ^ (d - j.1) = 0
    have htop : ξ₀ ^ (d + 1) = ι (z₀ : A.Carrier) := CyclicExt.gen_pow_top hd
    rw [htop, Finset.sum_eq_single (Fin.last d)]
    · have hclast : (cyclicChern A d z₀ (Fin.last d) : A.Carrier) = -(z₀ : A.Carrier) := by
        simp [cyclicChern, Fin.val_last]
      rw [hclast, Fin.val_last, Nat.sub_self, pow_zero, mul_one, map_neg, add_neg_cancel]
    · intro j _ hjne
      have hj_val : j.1 ≠ d := fun h => hjne (Fin.ext (by rw [h, Fin.val_last]))
      have hcj0 : (cyclicChern A d z₀ j : A.Carrier) = 0 := by simp [cyclicChern, hj_val]
      rw [hcj0, map_zero, zero_mul]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  · intro y
    exact ⟨y.coeff, (hlin_sum y.coeff).symm⟩
  · intro a ha i
    have ha' : (∑ j : Fin (d + 1), ι (a j) * ξ₀ ^ j.1) = 0 := ha
    rw [hlin_sum] at ha'
    exact congrFun (congrArg CyclicExt.coeff ha') i
  · intro a
    show cyclicDeg A d z₀ (∑ i : Fin (d + 1), ι (a i) * ξ₀ ^ i.1) = A.deg (a (Fin.last d))
    rw [hlin_sum]
    rfl

theorem cyclicGPDA_image_mem_degreeOneProductSpan (hd : 1 ≤ d) :
    CyclicExt.baseAlgHom d (z₀ : A.Carrier) (z₀ : A.Carrier) ∈
      degreeOneProductSpan (cyclicGPDA A d z₀) (d + 1) := by
  let B := cyclicGPDA A d z₀
  let ξ : B.piece 1 := cyclicGen A d z₀ hd
  have htop : (ξ : B.Carrier) ^ (d + 1) =
      CyclicExt.baseAlgHom d (z₀ : A.Carrier) (z₀ : A.Carrier) :=
    CyclicExt.gen_pow_top hd
  rw [← htop, pow_succ']
  refine Submodule.subset_span ⟨(ξ : B.Carrier), ξ.2, (ξ : B.Carrier) ^ d, ?_, ?_⟩
  · simpa using pow_mem_piece_one B ξ.2 d
  · rfl

end CyclicGPDA

end MonicCyclicExtension

end TruthMines.Results.TensorialHodgeRiemannCharacterization

end
