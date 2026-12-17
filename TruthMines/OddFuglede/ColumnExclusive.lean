module

public import TruthMines.OddFuglede.BinaryOrder
public import TruthMines.OddFuglede.Conjugates

/-!
# Characteristic-two column support bounds and the unequal low-class estimate
-/

@[expose] public noncomputable section

namespace TruthMines.OddFuglede

open scoped Classical
open Finset Function Polynomial

abbrev K2 := AlgebraicClosure (ZMod 2)

section CharTwoHelpers

lemma odd_cast_char2 {K : Type} [Field K] [CharP K 2] {m : ℕ} (hm : Odd m) :
    (m : K) = 1 := by
  obtain ⟨q, rfl⟩ := hm
  push_cast
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  simp [h2]

lemma even_cast_char2 {K : Type} [Field K] [CharP K 2] {m : ℕ} (hm : ¬ Odd m) :
    (m : K) = 0 := by
  rw [Nat.not_odd_iff_even] at hm
  obtain ⟨q, rfl⟩ := hm
  push_cast
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  simp [h2, ← two_mul]

lemma odd_of_cast_ne_zero_char2 {K : Type} [Field K] [CharP K 2] {m : ℕ}
    (h : (m : K) ≠ 0) : Odd m := by
  by_contra hno
  exact h (even_cast_char2 hno)

lemma sub_eq_add_char2 {K : Type} [Field K] [CharP K 2] (x y : K) :
    x - y = x + y := by
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  linear_combination -y * h2

lemma rank_ge_of_dual_orthonormal {K : Type} [Field K]
    {n α : Type} [Fintype n] [DecidableEq n] [Fintype α] [DecidableEq α]
    (Q : Matrix n n K) (v : α → n → K) (vDual : α → n → K)
    (hv : ∀ y : α, Q.mulVec (v y) = v y)
    (hortho : ∀ y₁ y₂ : α, dotProduct (vDual y₁) (v y₂) = if y₁ = y₂ then 1 else 0) :
    Fintype.card α ≤ Q.rank := by
  let φ : (α → K) →ₗ[K] LinearMap.range Q.mulVecLin :=
    { toFun := fun c =>
        ⟨∑ y : α, c y • v y,
          Submodule.sum_mem _ fun y _ =>
            Submodule.smul_mem _ (c y) ⟨v y, hv y⟩⟩
      map_add' := fun c₁ c₂ => by
        ext i; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        ext i; simp [mul_smul, Finset.mul_sum] }
  have hφ_inj : Injective φ := by
    intro c₁ c₂ hcc
    ext y₀
    have hsum : ∑ y : α, (c₁ y - c₂ y) • v y = 0 := by
      ext i
      have hi := congrArg (fun q : LinearMap.range Q.mulVecLin => q.1 i) hcc
      dsimp [φ] at hi
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at hi ⊢
      simp_rw [sub_smul]
      rw [Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr hi
    have hdot : dotProduct (vDual y₀) (∑ y : α, (c₁ y - c₂ y) • v y) = 0 := by
      rw [hsum, dotProduct_zero]
    have hexp : dotProduct (vDual y₀) (∑ y : α, (c₁ y - c₂ y) • v y) = c₁ y₀ - c₂ y₀ := by
      dsimp [dotProduct]
      simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ y : α,
          (∑ i : n, vDual y₀ i * ((c₁ y - c₂ y) * v y i)) =
            (c₁ y - c₂ y) * dotProduct (vDual y₀) (v y) := by
        intro y
        dsimp [dotProduct]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      simp_rw [hterm, hortho]
      simp
    exact sub_eq_zero.mp (hexp.symm.trans hdot)
  have hfin := LinearMap.finrank_le_finrank_of_injective hφ_inj
  rwa [Module.finrank_pi] at hfin

lemma rank_le_card_support {K : Type} [Field K]
    {m₁ m₂ : Type} [Fintype m₁] [Fintype m₂] [DecidableEq m₂]
    (M : Matrix m₁ m₂ K) (S : Finset m₂)
    (hzero : ∀ y : m₂, y ∉ S → ∀ i : m₁, M i y = 0) :
    M.rank ≤ S.card := by
  let Msub : Matrix m₁ S K := Matrix.of fun i y => M i y.val
  have hrange : LinearMap.range M.mulVecLin ≤ LinearMap.range Msub.mulVecLin := by
    rintro _ ⟨w, rfl⟩
    refine ⟨fun y : S => w y.val, ?_⟩
    ext i
    change ∑ y : S, M i y.val * w y.val = ∑ y : m₂, M i y * w y
    rw [Finset.sum_coe_sort S (fun y => M i y * w y)]
    apply Finset.sum_subset (subset_univ S)
    intro y _ hyS
    rw [hzero y hyS i, zero_mul]
  calc
    M.rank ≤ Msub.rank := Submodule.finrank_mono hrange
    _ ≤ Fintype.card S := Matrix.rank_le_card_width Msub
    _ = S.card := Fintype.card_coe S

lemma quad_count_bound {R p s E rep μ : ℕ} (hμ2 : 2 ≤ μ)
    (hER : E + rep ≤ R) (hs : s ≤ E + μ * rep) (hEp : p * μ ≤ E) :
    4 * p * s ≤ (R + p) ^ 2 := by
  have h1 : (μ - 1) * (p * μ) ≤ (μ - 1) * E := Nat.mul_le_mul_left (μ - 1) hEp
  have h2 : s + (μ - 1) * E ≤ μ * R := by
    have hER' : μ * E + μ * rep ≤ μ * R := by rw [← mul_add]; exact Nat.mul_le_mul_left μ hER
    have hμE : E + (μ - 1) * E = μ * E := by
      cases μ with
      | zero => omega
      | succ m => simp [Nat.succ_mul, add_comm]
    omega
  have h3 : s + (μ - 1) * (p * μ) ≤ μ * R := le_trans (Nat.add_le_add_left h1 s) h2
  have hμ1 : 1 ≤ μ := by omega
  have hsq : ((2 * p * μ : ℤ) - ((R : ℤ) + p)) ^ 2 ≥ 0 := sq_nonneg _
  zify [hμ1] at hμ2 h3 ⊢
  nlinarith

end CharTwoHelpers

section ColumnSupport

variable {p m a R n : ℕ} {I J : Type} [Fintype I] [Fintype J]
  {A : I → ℤ} {B : J → ℤ}

def colSet (p m R : ℕ) (B : J → ℤ) (x : ZMod m) (t : ZMod p) : Finset (ZMod R) :=
  univ.image fun j : Class (p * m) B (assemble x t) => (B j.val : ZMod R)

def colMult (p m R : ℕ) [NeZero p] (B : J → ℤ) (x : ZMod m) (y : ZMod R) : ℕ :=
  ((univ : Finset (ZMod p)).filter fun t => y ∈ colSet p m R B x t).card

def repCols (p m R : ℕ) [NeZero p] [NeZero R] (B : J → ℤ) (x : ZMod m) : Finset (ZMod R) :=
  univ.filter fun y => 2 ≤ colMult p m R B x y

def exclCols (p m R : ℕ) [NeZero p] (B : J → ℤ) (x : ZMod m) (t : ZMod p) : Finset (ZMod R) :=
  (colSet p m R B x t).filter fun y => colMult p m R B x y = 1

omit [Fintype J] in
lemma col_res_inj [NeZero R] (hs : Sep (p * m * R) B) (hc : (p * m).Coprime R)
    (y : ZMod (p * m)) :
    Injective (fun j : Class (p * m) B y => (B j.val : ZMod R)) := by
  intro j₁ j₂ he
  apply Subtype.ext
  apply hs
  rw [Nat.cast_mul]
  exact (cop_int hc).mul_dvd ((same_iff _ _ _).mpr (j₁.property.trans j₂.property.symm))
    ((same_iff _ _ _).mpr he)

lemma colSet_card [NeZero R] (hs : Sep (p * m * R) B) (hc : (p * m).Coprime R)
    (x : ZMod m) (t : ZMod p) :
    (colSet p m R B x t).card = Fintype.card (Class (p * m) B (assemble x t)) := by
  rw [colSet, card_image_of_injective _ (col_res_inj hs hc (assemble x t)), card_univ]

lemma colMult_pos_of_mem [NeZero p] {x : ZMod m} {t : ZMod p} {y : ZMod R}
    (hy : y ∈ colSet p m R B x t) : 1 ≤ colMult p m R B x y :=
  Finset.card_pos.mpr ⟨t, mem_filter.mpr ⟨mem_univ t, hy⟩⟩

lemma colSet_card_split [NeZero p] [NeZero R] (x : ZMod m) (t : ZMod p) :
    (colSet p m R B x t).card =
      (exclCols p m R B x t).card + (colSet p m R B x t ∩ repCols p m R B x).card := by
  have hpart : colSet p m R B x t =
      exclCols p m R B x t ∪ (colSet p m R B x t ∩ repCols p m R B x) := by
    ext y
    simp only [exclCols, repCols, mem_union, mem_filter, mem_inter, mem_univ, true_and]
    constructor
    · intro hy
      have hpos := colMult_pos_of_mem hy
      by_cases h1 : colMult p m R B x y = 1
      · exact Or.inl ⟨hy, h1⟩
      · exact Or.inr ⟨hy, by omega⟩
    · rintro (⟨hy, _⟩ | ⟨hy, _⟩)
      · exact hy
      · exact hy
  have hdisj : Disjoint (exclCols p m R B x t) (colSet p m R B x t ∩ repCols p m R B x) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    simp only [exclCols, repCols, mem_filter, mem_inter, mem_univ, true_and] at hy1 hy2
    omega
  conv_lhs => rw [hpart]
  exact card_union_of_disjoint hdisj

lemma excl_and_rep_le_R [NeZero p] [NeZero R] (x : ZMod m) :
    (∑ t : ZMod p, (exclCols p m R B x t).card) + (repCols p m R B x).card ≤ R := by
  have hdisj_excl : ((univ : Finset (ZMod p)) : Set (ZMod p)).PairwiseDisjoint
      (exclCols p m R B x) := by
    intro t₁ _ t₂ _ hne
    change Disjoint (exclCols p m R B x t₁) (exclCols p m R B x t₂)
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    simp only [exclCols, mem_filter] at hy₁ hy₂
    have h2 : 2 ≤ colMult p m R B x y := by
      dsimp [colMult]
      have hsub : ({t₁, t₂} : Finset (ZMod p)) ⊆
          (univ : Finset (ZMod p)).filter (fun t => y ∈ colSet p m R B x t) := by
        intro s hs
        simp only [mem_insert, mem_singleton] at hs
        rcases hs with rfl | rfl
        · exact mem_filter.mpr ⟨mem_univ _, hy₁.1⟩
        · exact mem_filter.mpr ⟨mem_univ _, hy₂.1⟩
      calc
        2 = ({t₁, t₂} : Finset (ZMod p)).card := (card_pair hne).symm
        _ ≤ _ := card_le_card hsub
    omega
  have hdisj_rep : Disjoint (univ.biUnion (exclCols p m R B x)) (repCols p m R B x) := by
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    rw [mem_biUnion] at hy₁
    obtain ⟨t, _, hyt⟩ := hy₁
    simp only [exclCols, repCols, mem_filter, mem_univ, true_and] at hyt hy₂
    omega
  calc
    (∑ t : ZMod p, (exclCols p m R B x t).card) + (repCols p m R B x).card
      = (univ.biUnion (exclCols p m R B x)).card + (repCols p m R B x).card := by
          rw [card_biUnion hdisj_excl]
    _ = (univ.biUnion (exclCols p m R B x) ∪ repCols p m R B x).card :=
          (card_union_of_disjoint hdisj_rep).symm
    _ ≤ (univ : Finset (ZMod R)).card := card_le_card (subset_univ _)
    _ = R := ZMod.card R

lemma sum_colSet_card_eq [NeZero p] [NeZero R] (x : ZMod m) :
    ∑ t : ZMod p, (colSet p m R B x t).card =
      (∑ t : ZMod p, (exclCols p m R B x t).card) +
        ∑ y ∈ repCols p m R B x, colMult p m R B x y := by
  have h1 : ∀ t : ZMod p, (colSet p m R B x t ∩ repCols p m R B x).card =
      ∑ y ∈ repCols p m R B x, if y ∈ colSet p m R B x t then 1 else 0 := by
    intro t
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_comm]
  calc
    ∑ t : ZMod p, (colSet p m R B x t).card
      = ∑ t : ZMod p, ((exclCols p m R B x t).card +
          (colSet p m R B x t ∩ repCols p m R B x).card) :=
          Finset.sum_congr rfl fun t _ => colSet_card_split x t
    _ = (∑ t : ZMod p, (exclCols p m R B x t).card) +
          ∑ t : ZMod p, ∑ y ∈ repCols p m R B x,
            (if y ∈ colSet p m R B x t then 1 else 0) := by
          rw [Finset.sum_add_distrib]
          congr 1
          exact Finset.sum_congr rfl fun t _ => h1 t
    _ = (∑ t : ZMod p, (exclCols p m R B x t).card) +
          ∑ y ∈ repCols p m R B x, colMult p m R B x y := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          dsimp only [colMult]
          rw [Finset.card_filter]

lemma exists_two_siblings_of_mem_rep [NeZero p] [NeZero R] {x : ZMod m} {y : ZMod R}
    (hy : y ∈ repCols p m R B x) :
    ∃ t₁ t₂ : ZMod p, t₁ ≠ t₂ ∧ y ∈ colSet p m R B x t₁ ∧ y ∈ colSet p m R B x t₂ := by
  rw [repCols, mem_filter] at hy
  have hcard : 1 < ((univ : Finset (ZMod p)).filter fun t => y ∈ colSet p m R B x t).card := by
    dsimp [colMult] at hy; omega
  obtain ⟨t₁, ht₁, t₂, ht₂, hne⟩ := Finset.one_lt_card.mp hcard
  rw [mem_filter] at ht₁ ht₂
  exact ⟨t₁, t₂, hne, ht₁.2, ht₂.2⟩

lemma exists_other_sibling_of_mem_rep [NeZero p] [NeZero R] {x : ZMod m} {y : ZMod R}
    (hy : y ∈ repCols p m R B x) (t : ZMod p) :
    ∃ s : ZMod p, s ≠ t ∧ y ∈ colSet p m R B x s := by
  obtain ⟨t₁, t₂, hne, h1, h2⟩ := exists_two_siblings_of_mem_rep hy
  by_cases he : t₁ = t
  · subst he; exact ⟨t₂, hne.symm, h2⟩
  · exact ⟨t₁, he, h1⟩

lemma low_odd_of_mem_rep [NeZero p] [NeZero m] [NeZero R]
    (hK : Pair K2 (p * m * R) A B) (hp : p.Prime) (hm : m = p ^ n)
    (hR_cop : p.Coprime R) {x : ZMod m} {y : ZMod R}
    (hy : y ∈ repCols p m R B x) (u : ZMod p) :
    Odd (Fintype.card (Class p A u)) := by
  obtain ⟨t₁, t₂, hne, h1, h2⟩ := exists_two_siblings_of_mem_rep hy
  rw [colSet, mem_image] at h1 h2
  obtain ⟨j₁, _, hj₁⟩ := h1
  obtain ⟨j₂, _, hj₂⟩ := h2
  have : NeZero ((p * m * R : ℕ) : K2) := ⟨hK.modulus⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K2 (p * m * R)
  have hd : ¬ ((p * m : ℕ) : ℤ) ∣ B j₁.val - B j₂.val := by
    intro hd
    apply hne
    rw [same_iff, j₁.property, j₂.property] at hd
    exact digit_inj x hd
  have hmR_cop : m.Coprime R := by rw [hm]; exact hR_cop.pow_left _
  have hs : ((m * R : ℕ) : ℤ) ∣ B j₁.val - B j₂.val := by
    rw [Nat.cast_mul]
    apply (cop_int hmR_cop).mul_dvd
    · rw [same_iff, ← map_intCast (parentDigit p m), ← map_intCast (parentDigit p m) (B j₂.val),
        j₁.property, j₂.property, parentDigit_assemble, parentDigit_assemble]
    · rw [same_iff, hj₁, hj₂]
  exact odd_of_cast_ne_zero_char2 (hK.low_size hp hm hR_cop hz hd hs u)

lemma Pair.not_allLow_bound [NeZero p] [NeZero m] [NeZero R]
    (h : Pair ℂ (p * m * (2 ^ a * R)) A B)
    (hp : p.Prime) (ho : 2 < p) (hm : m = p ^ n)
    (hR_odd : Odd R) (hR_cop : p.Coprime R) (hk_odd : Odd (Fintype.card I))
    (hna : ¬ AllLow p A) :
    Fintype.card I ≤ m * R := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2R : (2 : ℕ).Coprime R := Nat.coprime_two_left.mpr hR_odd
  have h2p : (2 : ℕ).Coprime p := Nat.coprime_two_left.mpr (hp.odd_of_ne_two ho.ne')
  have hk2 : ¬ 2 ∣ Fintype.card J := by
    rw [← h.card]; exact Nat.prime_two.coprime_iff_not_dvd.mp (Nat.coprime_two_left.mpr hk_odd)
  have hK : Pair K2 (p * m * R) A B := h.reduced rfl h2R h2p hm hk2
  have hpmR_cop : (p * m).Coprime R := by rw [hm, ← pow_succ']; exact hR_cop.pow_left _
  have hrep_empty : ∀ x : ZMod m, repCols p m R B x = ∅ := by
    intro x
    ext y
    simp only [notMem_empty, iff_false]
    intro hy
    apply hna
    intro u
    have hodd := low_odd_of_mem_rep hK hp hm hR_cop hy u
    exact Fintype.card_pos_iff.mp (Odd.pos hodd)
  have hpref_le : ∀ x : ZMod m,
      (∑ t : ZMod p, Fintype.card (Class (p * m) B (assemble x t))) ≤ R := by
    intro x
    have hc : (∑ t : ZMod p, Fintype.card (Class (p * m) B (assemble x t))) =
        ∑ t : ZMod p, (colSet p m R B x t).card :=
      Finset.sum_congr rfl fun t _ => (colSet_card hK.flip.sep hpmR_cop x t).symm
    rw [hc, sum_colSet_card_eq, hrep_empty x, Finset.sum_empty, add_zero]
    have hle := excl_and_rep_le_R (p := p) (m := m) (R := R) (B := B) x
    rw [hrep_empty x, card_empty, add_zero] at hle
    exact hle
  rw [h.card]
  have hJ : Fintype.card J =
      ∑ x : ZMod m, ∑ t : ZMod p, Fintype.card (Class (p * m) B (assemble x t)) := by
    have h1 := sum_children (p := p) (m := m) B (fun _ => (1 : ℕ))
    simpa using h1
  rw [hJ]
  calc
    (∑ x : ZMod m, ∑ t : ZMod p, Fintype.card (Class (p * m) B (assemble x t)))
      ≤ ∑ _x : ZMod m, R := Finset.sum_le_sum fun x _ => hpref_le x
    _ = m * R := by simp [ZMod.card]

end ColumnSupport

section UnequalLowBound

variable {p m a R n : ℕ} {I J : Type} [Fintype I] [Fintype J]
  {A : I → ℤ} {B : J → ℤ}

lemma Pair.exclCols_card_ge [NeZero p] [NeZero m] [NeZero R]
    (h : Pair ℂ (p * m * (2 ^ a * R)) A B)
    (hp : p.Prime) (ho : 2 < p) (hm : m = p ^ n)
    (hR_odd : Odd R) (hR_cop : p.Coprime R) (hk_odd : Odd (Fintype.card I))
    {c : ℤ} (hs : ((p * m : ℕ) : ℤ) ∣ c) (hd : ((2 ^ a * R : ℕ) : ℤ) ∣ c - 1)
    {w : ℂ} (hw : IsPrimitiveRoot w (p * m * (2 ^ a * R)))
    (x : ZMod m) (u₀ t : ZMod p) :
    (colSet p m R B x t ∩ repCols p m R B x).card ≤
      (evalMat (w ^ c) (polyQ (2 ^ a * R) A B u₀ x)).rank ∧
    (∑ u : ZMod p, (evalMat (w ^ c) (polyK (2 ^ a * R) A B u x t)).rank) ≤
      (exclCols p m R B x t).card := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hb_pos : 0 < 2 ^ a * R := Nat.pos_of_mul_pos_left h.pos
  have hb_ne : 2 ^ a * R ≠ 0 := hb_pos.ne'
  have hR_ne : R ≠ 0 := NeZero.ne R
  have h2R : (2 : ℕ).Coprime R := Nat.coprime_two_left.mpr hR_odd
  have h2p : (2 : ℕ).Coprime p := Nat.coprime_two_left.mpr (hp.odd_of_ne_two ho.ne')
  have hb_cop : p.Coprime (2 ^ a * R) := (h2p.symm.pow_right a).mul_right hR_cop
  have hk2 : ¬ 2 ∣ Fintype.card J := by
    rw [← h.card]; exact Nat.prime_two.coprime_iff_not_dvd.mp (Nat.coprime_two_left.mpr hk_odd)
  have hK : Pair K2 (p * m * R) A B := h.reduced rfl h2R h2p hm hk2
  have hpmR_cop : (p * m).Coprime R := by rw [hm, ← pow_succ']; exact hR_cop.pow_left _
  have hdR : (R : ℤ) ∣ c - 1 :=
    dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_left R (2 ^ a))) hd
  have : NeZero ((p * m * R : ℕ) : K2) := ⟨hK.modulus⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K2 (p * m * R)
  have hζC : IsPrimitiveRoot (w ^ c) (2 ^ a * R) := isPrimitiveRoot_strip h.pos hs hd hw
  have hζ2 : IsPrimitiveRoot (z ^ c) R := isPrimitiveRoot_strip hK.pos hs hdR hz
  have hR_K2 : (R : K2) ≠ 0 := by rw [odd_cast_char2 hR_odd]; exact one_ne_zero
  have hkC : (Fintype.card I : ℂ) ≠ 0 := by rw [h.card]; exact h.size
  have hkK2 : (Fintype.card I : K2) ≠ 0 := by rw [odd_cast_char2 hk_odd]; exact one_ne_zero
  have hop := h.outer_projectors hp ho hm hb_cop hs hd hw u₀ x
  have hQ_rank : (evalMat (z ^ c) (polyQ (2 ^ a * R) A B u₀ x)).rank =
      (evalMat (w ^ c) (polyQ (2 ^ a * R) A B u₀ x)).rank :=
    specialize_rank hb_pos hR_K2 hζC (polyQ (2 ^ a * R) A B u₀ x) hkC hkK2 hop.2.1 hζ2
  have hrep_le : (colSet p m R B x t ∩ repCols p m R B x).card ≤
      (evalMat (w ^ c) (polyQ (2 ^ a * R) A B u₀ x)).rank := by
    by_cases hrep_ne : (repCols p m R B x).Nonempty
    · obtain ⟨y₀, hy₀⟩ := hrep_ne
      have hu₀_odd : Odd (Fintype.card (Class p A u₀)) :=
        low_odd_of_mem_rep hK hp hm hR_cop hy₀ u₀
      obtain ⟨i₀⟩ : Nonempty (Class p A u₀) :=
        Fintype.card_pos_iff.mp (Odd.pos hu₀_odd)
      let ζ2 := z ^ c
      have hζ2_ne : ζ2 ≠ 0 := hζ2.ne_zero hR_ne
      let v : ZMod R → Class p A u₀ → K2 := fun y i => ζ2 ^ (A i.val * (y.cast : ℤ))
      let vDual : ZMod R → Class p A u₀ → K2 := fun y i => ζ2 ^ (-(A i.val * (y.cast : ℤ)))
      have inner_rep : ∀ {y : ZMod R}, y ∈ repCols p m R B x →
          ∀ {s : ZMod p}, y ∈ colSet p m R B x s →
          ∀ {y' : ZMod R}, y' ∈ colSet p m R B x s →
            dotProduct (vDual y') (v y) = if y' = y then 1 else 0 := by
        intro y hy s hys y' hy's
        have hdot_eq : dotProduct (vDual y') (v y) =
            ∑ i : Class p A u₀, ζ2 ^ (((y.cast : ℤ) - y'.cast) * A i.val) := by
          dsimp [dotProduct, v, vDual]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← zpow_add₀ hζ2_ne]
          congr 1
          ring
        rw [hdot_eq]
        split_ifs with heq
        · subst heq
          simp only [sub_self, zero_mul, zpow_zero, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, mul_one]
          exact odd_cast_char2 hu₀_odd
        · rw [colSet, mem_image] at hys hy's
          obtain ⟨j₁, _, hj₁⟩ := hys
          obtain ⟨j', _, hj'⟩ := hy's
          obtain ⟨s₂, hs₂, hys₂⟩ := exists_other_sibling_of_mem_rep hy s
          rw [colSet, mem_image] at hys₂
          obtain ⟨j₂, _, hj₂⟩ := hys₂
          have hj₁_ne : j₁ ≠ j' := by
            intro hje
            apply heq
            rw [← hj₁, ← hj', hje]
          have hphase₁ : ∀ a_val : ℤ,
              ζ2 ^ (((y.cast : ℤ) - y'.cast) * a_val) =
                ζ2 ^ ((B j₁.val - B j'.val) * a_val) := by
            intro a_val
            apply phase_eq hζ2 hR_ne
            rw [← sub_mul]
            apply dvd_mul_of_dvd_left
            rw [same_iff]
            push_cast
            rw [hj₁, hj']
          have hphase₂ : ∀ a_val : ℤ,
              ζ2 ^ (((y.cast : ℤ) - y'.cast) * a_val) =
                ζ2 ^ ((B j₂.val - B j'.val) * a_val) := by
            intro a_val
            apply phase_eq hζ2 hR_ne
            rw [← sub_mul]
            apply dvd_mul_of_dvd_left
            rw [same_iff]
            push_cast
            rw [hj₂, hj']
          have hfull0 : ∑ a_idx : I, ζ2 ^ ((B j₂.val - B j'.val) * A a_idx) = 0 := by
            have hstr := hK.stripped hdR hz j' j₁ hj₁_ne
            rw [← hstr]
            refine Finset.sum_congr rfl fun a_idx _ => ?_
            exact (hphase₂ (A a_idx)).symm.trans (hphase₁ (A a_idx))
          have hne_pm : ¬ ((p * m : ℕ) : ℤ) ∣ B j₂.val - B j'.val := by
            intro hd_pm
            apply hs₂
            rw [same_iff, j₂.property, j'.property] at hd_pm
            exact digit_inj x hd_pm
          have hm_dvd : (m : ℤ) ∣ B j₂.val - B j'.val := by
            rw [same_iff, ← map_intCast (parentDigit p m),
              ← map_intCast (parentDigit p m) (B j'.val), j₂.property, j'.property,
              parentDigit_assemble, parentDigit_assemble]
          have hmix := hK.mixed_term hp hm hR_cop hs hdR hz u₀ hne_pm hm_dvd i₀.val i₀.val
          have hp_K2 : (p : K2) = 1 := odd_cast_char2 (hp.odd_of_ne_two ho.ne')
          rw [hp_K2, one_mul] at hmix
          let c_unit : K2 := ζ2 ^ (A i₀.val * (B j'.val - B j₂.val))
          have hc_ne : c_unit ≠ 0 := zpow_ne_zero _ hζ2_ne
          have hfactor_I : (∑ a_idx : I,
              ζ2 ^ ((A i₀.val - A a_idx) * B j'.val) *
                ζ2 ^ ((A a_idx - A i₀.val) * B j₂.val)) =
              c_unit * ∑ a_idx : I, ζ2 ^ ((B j₂.val - B j'.val) * A a_idx) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a_idx _ => ?_
            dsimp [c_unit]
            rw [← zpow_add₀ hζ2_ne, ← zpow_add₀ hζ2_ne]
            congr 1
            ring
          have hfactor_u : (∑ a_idx : Class p A u₀,
              ζ2 ^ ((A i₀.val - A a_idx.val) * B j'.val) *
                ζ2 ^ ((A a_idx.val - A i₀.val) * B j₂.val)) =
              c_unit * ∑ a_idx : Class p A u₀, ζ2 ^ ((B j₂.val - B j'.val) * A a_idx.val) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a_idx _ => ?_
            dsimp [c_unit]
            rw [← zpow_add₀ hζ2_ne, ← zpow_add₀ hζ2_ne]
            congr 1
            ring
          rw [hfactor_I, hfactor_u, hfull0, mul_zero] at hmix
          have hu0_zero : ∑ a_idx : Class p A u₀, ζ2 ^ ((B j₂.val - B j'.val) * A a_idx.val) = 0 :=
            (mul_eq_zero.mp hmix.symm).resolve_left hc_ne
          rw [← hu0_zero]
          exact Finset.sum_congr rfl fun a_idx _ => hphase₂ (A a_idx.val)
      have hW_fix : ∀ {y : ZMod R}, y ∈ repCols p m R B x →
          ∀ {s : ZMod p}, y ∈ colSet p m R B x s →
            (evalMat ζ2 (polyLowBlock (2 ^ a * R) A B u₀ (assemble x s))).mulVec (v y) = v y := by
        intro y hy s hys
        rw [evalMat_polyLowBlock hb_ne hR_ne (dvd_mul_left R (2 ^ a)) hζ2]
        ext i
        dsimp [Matrix.mulVec, dotProduct]
        simp_rw [block_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        have hsum_j : (∑ j : Class (p * m) B (assemble x s),
            ∑ i' : Class p A u₀, ζ2 ^ ((A i.val - A i'.val) * B j.val) * v y i') =
            ∑ j : Class (p * m) B (assemble x s),
              v (B j.val : ZMod R) i * dotProduct (vDual (B j.val : ZMod R)) (v y) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp [dotProduct, v, vDual]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i' _ => ?_
          rw [← zpow_add₀ hζ2_ne, ← mul_assoc, ← zpow_add₀ hζ2_ne, ← zpow_add₀ hζ2_ne]
          apply phase_eq hζ2 hR_ne
          have hBj : (R : ℤ) ∣ B j.val - ((B j.val : ZMod R).cast : ℤ) := by
            rw [same_iff, ZMod.intCast_zmod_cast]
          convert dvd_mul_of_dvd_right hBj (A i.val - A i'.val) using 1
          ring
        rw [hsum_j]
        rw [← Finset.sum_image (f := fun y' : ZMod R => v y' i * dotProduct (vDual y') (v y))
          (s := univ) (g := fun j : Class (p * m) B (assemble x s) => (B j.val : ZMod R))
          (by intro j₁ _ j₂ _ he; exact col_res_inj hK.flip.sep hpmR_cop (assemble x s) he)]
        change ∑ y' ∈ colSet p m R B x s, v y' i * dotProduct (vDual y') (v y) = v y i
        have hcongr : ∑ y' ∈ colSet p m R B x s, v y' i * dotProduct (vDual y') (v y) =
            ∑ y' ∈ colSet p m R B x s, if y' = y then v y' i else 0 := by
          refine Finset.sum_congr rfl fun y' hy' => ?_
          rw [inner_rep hy hys hy']
          split_ifs
          · exact mul_one _
          · exact mul_zero _
        rw [hcongr, Finset.sum_ite_eq' (colSet p m R B x s) y (fun y' => v y' i)]
        simp [hys]
      let Q₂ := evalMat ζ2 (polyQ (2 ^ a * R) A B u₀ x)
      have hQ_fix : ∀ y : ↥(colSet p m R B x t ∩ repCols p m R B x),
          Q₂.mulVec (v y.val) = v y.val := by
        intro y
        have hy_rep : y.val ∈ repCols p m R B x := (mem_inter.mp y.property).2
        obtain ⟨s₁, s₂, hs_ne, hs₁, hs₂⟩ := exists_two_siblings_of_mem_rep hy_rep
        have hQ_eq : Q₂ = evalMat ζ2 (polyLowBlock (2 ^ a * R) A B u₀ (assemble x s₁)) *
            evalMat ζ2 (polyLowBlock (2 ^ a * R) A B u₀ (assemble x s₂)) := by
          have hpoly_eq : evalMat ζ2 (polyQ (2 ^ a * R) A B u₀ x) =
              evalMat ζ2 ((p ^ 2) • (polyLowBlock (2 ^ a * R) A B u₀ (assemble x s₁) *
                polyLowBlock (2 ^ a * R) A B u₀ (assemble x s₂))) := by
            apply specialize_mat hb_pos hR_K2 hζC _ hζ2
            dsimp [polyQ]
            rw [evalMat_nsmul, evalMat_nsmul, evalMat_mul, evalMat_mul, (hop.1 s₁ s₂ hs_ne).symm]
          dsimp only [Q₂]
          rw [hpoly_eq, evalMat_nsmul, evalMat_mul]
          have hp2_K2 : (((p ^ 2 : ℕ) : K2)) = 1 :=
            odd_cast_char2 ((hp.odd_of_ne_two ho.ne').pow)
          rw [hp2_K2, one_smul]
        rw [hQ_eq, ← Matrix.mulVec_mulVec, hW_fix hy_rep hs₂, hW_fix hy_rep hs₁]
      have hortho_sub : ∀ y₁ y₂ : ↥(colSet p m R B x t ∩ repCols p m R B x),
          dotProduct (vDual y₁.val) (v y₂.val) = if y₁ = y₂ then 1 else 0 := by
        intro y₁ y₂
        have hy₂_t : y₂.val ∈ colSet p m R B x t := (mem_inter.mp y₂.property).1
        have hy₂_rep : y₂.val ∈ repCols p m R B x := (mem_inter.mp y₂.property).2
        have hy₁_t : y₁.val ∈ colSet p m R B x t := (mem_inter.mp y₁.property).1
        rw [inner_rep hy₂_rep hy₂_t hy₁_t]
        by_cases he : y₁ = y₂
        · subst he; simp
        · have hve : y₁.val ≠ y₂.val := fun hv => he (Subtype.ext hv)
          simp [hve, he]
      have hcard_le := rank_ge_of_dual_orthonormal Q₂
        (fun y : ↥(colSet p m R B x t ∩ repCols p m R B x) => v y.val)
        (fun y : ↥(colSet p m R B x t ∩ repCols p m R B x) => vDual y.val)
        hQ_fix hortho_sub
      rwa [Fintype.card_coe, hQ_rank] at hcard_le
    · rw [Finset.not_nonempty_iff_eq_empty] at hrep_ne
      rw [hrep_ne, inter_empty, card_empty]
      exact Nat.zero_le _
  refine ⟨hrep_le, ?_⟩
  have hchild := h.child_card_eq hp ho hm hb_cop hs hd hw x u₀ t
  have hcs := (colSet_card hK.flip.sep hpmR_cop x t).symm.trans (colSet_card_split x t)
  omega

lemma Pair.unequal_low_bound [NeZero p] [NeZero m] [NeZero R]
    (h : Pair ℂ (p * m * (2 ^ a * R)) A B)
    (hp : p.Prime) (ho : 2 < p) (hm : m = p ^ n)
    (hR_odd : Odd R) (hR_cop : p.Coprime R) (hk_odd : Odd (Fintype.card I))
    (hne_low : ∃ u₁ u₂ : ZMod p, Fintype.card (Class p A u₁) ≠ Fintype.card (Class p A u₂)) :
    4 * p * Fintype.card I ≤ m * (R + p) ^ 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2R : (2 : ℕ).Coprime R := Nat.coprime_two_left.mpr hR_odd
  have h2p : (2 : ℕ).Coprime p := Nat.coprime_two_left.mpr (hp.odd_of_ne_two ho.ne')
  have hb_cop : p.Coprime (2 ^ a * R) := (h2p.symm.pow_right a).mul_right hR_cop
  have hk2 : ¬ 2 ∣ Fintype.card J := by
    rw [← h.card]; exact Nat.prime_two.coprime_iff_not_dvd.mp (Nat.coprime_two_left.mpr hk_odd)
  have hK : Pair K2 (p * m * R) A B := h.reduced rfl h2R h2p hm hk2
  have hpmR_cop : (p * m).Coprime R := by rw [hm, ← pow_succ']; exact hR_cop.pow_left _
  obtain ⟨c, hs, hd⟩ := splitter (prime_step hb_cop hm)
  have : NeZero ((p * m * (2 ^ a * R) : ℕ) : ℂ) := ⟨h.modulus⟩
  obtain ⟨w, hw⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ (p * m * (2 ^ a * R))
  obtain ⟨u_min, _, hu_min⟩ := exists_min_image (univ : Finset (ZMod p))
    (fun u => Fintype.card (Class p A u)) univ_nonempty
  have hdiff_pos : p * Fintype.card (Class p A u_min) < Fintype.card I := by
    have hle : p * Fintype.card (Class p A u_min) ≤ Fintype.card I := by
      have he := Finset.sum_le_sum hu_min
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, ← Fintype.card_sigma,
        Fintype.card_congr (Equiv.sigmaFiberEquiv (fun i => (A i : ZMod p)))] at he
      exact he
    apply lt_of_le_of_ne hle
    intro heq
    obtain ⟨u₁, u₂, hne12⟩ := hne_low
    have hall_eq : ∀ u ∈ (univ : Finset (ZMod p)),
        Fintype.card (Class p A u_min) = Fintype.card (Class p A u) := by
      rw [← Finset.sum_eq_sum_iff_of_le hu_min]
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, ← Fintype.card_sigma,
        Fintype.card_congr (Equiv.sigmaFiberEquiv (fun i => (A i : ZMod p)))]
      exact heq
    exact hne12 ((hall_eq u₁ (mem_univ u₁)).symm.trans (hall_eq u₂ (mem_univ u₂)))
  have hpref_bound : ∀ x : ZMod m,
      4 * p * (∑ t : ZMod p, Fintype.card (Class (p * m) B (assemble x t))) ≤ (R + p) ^ 2 := by
    intro x
    let s_x := ∑ t : ZMod p, Fintype.card (Class (p * m) B (assemble x t))
    have hs_eq : s_x = ∑ t : ZMod p, (colSet p m R B x t).card :=
      Finset.sum_congr rfl fun t _ => (colSet_card hK.flip.sep hpmR_cop x t).symm
    by_cases hrep_ne : (repCols p m R B x).Nonempty
    · obtain ⟨y_max, hy_max_mem, hy_max⟩ := exists_max_image (repCols p m R B x)
        (colMult p m R B x) hrep_ne
      let μ := colMult p m R B x y_max
      have hμ2 : 2 ≤ μ := (mem_filter.mp hy_max_mem).2
      let S_ymax := (univ : Finset (ZMod p)).filter fun t => y_max ∈ colSet p m R B x t
      have hS_card : S_ymax.card = μ := rfl
      have hchoose : ∀ t : S_ymax, ∃ j : J,
          (B j : ZMod (p * m)) = assemble x t.val ∧ (B j : ZMod R) = y_max := by
        intro t
        have ht_mem : y_max ∈ colSet p m R B x t.val := (mem_filter.mp t.property).2
        rw [colSet, mem_image] at ht_mem
        obtain ⟨j, _, hj⟩ := ht_mem
        exact ⟨j.val, j.property, hj⟩
      choose jOf hj_dig hj_res_eq using hchoose
      have hj_res : ∀ s₁ s₂ : S_ymax, (R : ℤ) ∣ B (jOf s₁) - B (jOf s₂) := fun s₁ s₂ => by
        rw [same_iff, hj_res_eq s₁, hj_res_eq s₂]
      obtain ⟨r, hμ_le_pow, hdvd_low⟩ := h.col_mult_dvd_low_diff hp ho hm hR_odd hR_cop hne_low
        x (fun s : S_ymax => s.val) Subtype.val_injective jOf hj_dig hj_res
      rw [Fintype.card_coe, hS_card] at hμ_le_pow
      have hdvd_diff : 2 ^ r ∣ Fintype.card I - p * Fintype.card (Class p A u_min) := by
        have hsum_dvd : ((2 ^ r : ℕ) : ℤ) ∣
            ∑ u : ZMod p, ((Fintype.card (Class p A u) : ℤ) -
              (Fintype.card (Class p A u_min) : ℤ)) :=
          Finset.dvd_sum fun u _ => hdvd_low u u_min
        have hsum_eq : (∑ u : ZMod p, ((Fintype.card (Class p A u) : ℤ) -
            (Fintype.card (Class p A u_min) : ℤ))) =
            ((Fintype.card I - p * Fintype.card (Class p A u_min) : ℕ) : ℤ) := by
          have hI : Fintype.card I = ∑ u : ZMod p, Fintype.card (Class p A u) := by
            rw [← Fintype.card_sigma,
              Fintype.card_congr (Equiv.sigmaFiberEquiv (fun i => (A i : ZMod p)))]
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
          push_cast [le_of_lt hdiff_pos]
          rw [hI, Nat.cast_sum]
        rw [hsum_eq] at hsum_dvd
        exact Int.natCast_dvd_natCast.mp hsum_dvd
      obtain ⟨t₀, _, _, ht₀_mem, _⟩ := exists_two_siblings_of_mem_rep hy_max_mem
      have hy_inter : y_max ∈ colSet p m R B x t₀ ∩ repCols p m R B x :=
        mem_inter.mpr ⟨ht₀_mem, hy_max_mem⟩
      have hd_pos : 1 ≤ (evalMat (w ^ c) (polyQ (2 ^ a * R) A B u_min x)).rank :=
        le_trans (Finset.card_pos.mpr ⟨y_max, hy_inter⟩)
          (h.exclCols_card_ge hp ho hm hR_odd hR_cop hk_odd hs hd hw x u_min t₀).1
      have hexcl_ge_μ : ∀ t : ZMod p, μ ≤ (exclCols p m R B x t).card := by
        intro t
        have hchild_t := h.child_card_eq hp ho hm hb_cop hs hd hw x u_min t
        have hct_pos : 0 < Fintype.card (Class (p * m) B (assemble x t)) := by omega
        have htr_min :=
          (h.outer_projectors hp ho hm hb_cop hs hd hw u_min x).2.2.2.2.2.2.1 t
        let d₀ := (evalMat (w ^ c) (polyQ (2 ^ a * R) A B u_min x)).rank
        let G_t := ∑ u : ZMod p, (evalMat (w ^ c) (polyK (2 ^ a * R) A B u x t)).rank
        let g_min := (evalMat (w ^ c) (polyK (2 ^ a * R) A B u_min x t)).rank
        change Fintype.card (Class (p * m) B (assemble x t)) = d₀ + G_t at hchild_t
        change p * Fintype.card (Class p A u_min) *
          Fintype.card (Class (p * m) B (assemble x t)) =
          Fintype.card I * (d₀ + p * g_min) at htr_min
        have hgt_ge : p * g_min < G_t := by
          by_contra hnot
          have hle_g : d₀ + G_t ≤ d₀ + p * g_min := by omega
          have h1 : Fintype.card I * (d₀ + G_t) ≤ Fintype.card I * (d₀ + p * g_min) :=
            Nat.mul_le_mul_left _ hle_g
          rw [← hchild_t, ← htr_min] at h1
          have h2 : p * Fintype.card (Class p A u_min) *
              Fintype.card (Class (p * m) B (assemble x t)) <
              Fintype.card I * Fintype.card (Class (p * m) B (assemble x t)) :=
            Nat.mul_lt_mul_of_pos_right hdiff_pos hct_pos
          omega
        have heq_sub : (Fintype.card I - p * Fintype.card (Class p A u_min)) *
            Fintype.card (Class (p * m) B (assemble x t)) =
            Fintype.card I * (G_t - p * g_min) := by
          have hmulI : Fintype.card I *
              Fintype.card (Class (p * m) B (assemble x t)) =
              Fintype.card I * (d₀ + G_t) := by rw [hchild_t]
          zify [le_of_lt hdiff_pos, le_of_lt hgt_ge] at hmulI htr_min ⊢
          linarith
        have h2r_k_cop : (2 ^ r).Coprime (Fintype.card I) :=
          (Nat.coprime_two_left.mpr hk_odd).pow_left r
        have hdvd_rhs : 2 ^ r ∣ Fintype.card I * (G_t - p * g_min) := by
          rw [← heq_sub]
          exact dvd_mul_of_dvd_left hdvd_diff _
        have hdvd_Gt : 2 ^ r ∣ G_t - p * g_min :=
          h2r_k_cop.dvd_of_dvd_mul_left hdvd_rhs
        have h2r_le : 2 ^ r ≤ G_t - p * g_min :=
          Nat.le_of_dvd (by omega) hdvd_Gt
        have hGt_le_excl : G_t ≤ (exclCols p m R B x t).card :=
          (h.exclCols_card_ge hp ho hm hR_odd hR_cop hk_odd hs hd hw x u_min t).2
        omega
      let E_x := ∑ t : ZMod p, (exclCols p m R B x t).card
      have hEp : p * μ ≤ E_x := by
        calc
          p * μ = ∑ _t : ZMod p, μ := by simp [ZMod.card]
          _ ≤ E_x := Finset.sum_le_sum fun t _ => hexcl_ge_μ t
      have hs_le : s_x ≤ E_x + μ * (repCols p m R B x).card := by
        rw [hs_eq, sum_colSet_card_eq]
        apply Nat.add_le_add_left
        calc
          ∑ y ∈ repCols p m R B x, colMult p m R B x y
            ≤ ∑ _y ∈ repCols p m R B x, μ := Finset.sum_le_sum fun y hy => hy_max y hy
          _ = μ * (repCols p m R B x).card := by simp [mul_comm]
      exact quad_count_bound hμ2 (excl_and_rep_le_R (B := B) x) hs_le hEp
    · rw [Finset.not_nonempty_iff_eq_empty] at hrep_ne
      have hs_le_R : s_x ≤ R := by
        rw [hs_eq, sum_colSet_card_eq, hrep_ne, Finset.sum_empty, add_zero]
        have hle := excl_and_rep_le_R (p := p) (m := m) (R := R) (B := B) x
        rw [hrep_ne, card_empty, add_zero] at hle
        exact hle
      have h4pR : 4 * p * R ≤ (R + p) ^ 2 := by
        have hsq : ((R : ℤ) - p) ^ 2 ≥ 0 := sq_nonneg _
        zify; nlinarith
      exact le_trans (Nat.mul_le_mul_left (4 * p) hs_le_R) h4pR
  rw [h.card]
  have hJ : Fintype.card J =
      ∑ x : ZMod m, ∑ t : ZMod p, Fintype.card (Class (p * m) B (assemble x t)) := by
    have h1 := sum_children (p := p) (m := m) B (fun _ => (1 : ℕ))
    simpa using h1
  rw [hJ, Finset.mul_sum]
  calc
    (∑ x : ZMod m, 4 * p * ∑ t : ZMod p, Fintype.card (Class (p * m) B (assemble x t)))
      ≤ ∑ _x : ZMod m, (R + p) ^ 2 := Finset.sum_le_sum fun x _ => hpref_bound x
    _ = m * (R + p) ^ 2 := by simp [ZMod.card]

end UnequalLowBound

end TruthMines.OddFuglede
