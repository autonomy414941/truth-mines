module

import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Simultaneous tests with a length budget

A finite-dimensional version of the argument underlying the
Kiefer–Wolfowitz equivalence theorem in optimal design. We allow a small
regularization and lose a factor two by using a single finite change of
weights instead of differentiating. The costs will be word lengths plus
one. The choice of weights precedes the choice of any test vector.
-/

@[expose] public section

open Matrix Finset

namespace TruthMines.Results.SubcubicSynchronization

variable {Q I : Type*} [Fintype Q] [DecidableEq Q] [Fintype I]

lemma isCompact_weights :
    IsCompact {p : I → ℝ | (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1} := by
  refine (isCompact_Icc (a := (0 : I → ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
  · change IsClosed ({p : I → ℝ | ∀ j, 0 ≤ p j} ∩ {p | ∑ j, p j = 1})
    refine IsClosed.inter ?_ (isClosed_eq (by fun_prop) continuous_const)
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
  · rintro p ⟨hp, he⟩
    exact ⟨hp, fun j => (single_le_sum (f := p) (fun l _ => hp l)
      (mem_univ j)).trans he.le⟩

private lemma maximize (T : I → Matrix Q Q ℝ) (i : I) (hi : 0 < (T i).det) :
    ∃ p : I → ℝ, (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 ∧
      0 < (∑ j, p j • T j).det ∧
      ∀ j (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
        (a • (∑ l, p l • T l) + b • T j).det ≤ (∑ l, p l • T l).det := by
  classical
  let S := {p : I → ℝ | (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1}
  have hc : IsCompact S := isCompact_weights
  have ha : Continuous (fun p : I → ℝ => (∑ j, p j • T j).det) := by
    apply Continuous.matrix_det
    fun_prop
  let e (j : I) : I → ℝ := fun l => if l = j then 1 else 0
  have h₀ : e i ∈ S := by
    refine ⟨fun j => ?_, by simp [e]⟩
    simp only [e]
    split <;> norm_num
  obtain ⟨p, ⟨hp, ht⟩, hmax⟩ := hc.exists_isMaxOn ⟨e i, h₀⟩ ha.continuousOn
  refine ⟨p, hp, ht, ?_, ?_⟩
  · have h := hmax h₀
    simp [e, ite_smul] at h
    exact hi.trans_le h
  · intro j a b h₁ h₂ hab
    have hj : (fun l => a * p l + b * e j l) ∈ S := by
      refine ⟨fun l => add_nonneg (mul_nonneg h₁ (hp l)) (mul_nonneg h₂ ?_), ?_⟩
      · simp only [e]
        split <;> norm_num
      · simp [sum_add_distrib, ← Finset.mul_sum, ht, e, hab]
    have h := hmax hj
    simpa [add_smul, sum_add_distrib, mul_smul, ← Finset.smul_sum, e, ite_smul] using h

private lemma det_update {M : Matrix Q Q ℝ} (h : 0 < M.det) (x : Q → ℝ) (c : ℝ) :
    (M + c • vecMulVec x x).det = M.det * (1 + c * (x ⬝ᵥ M⁻¹ *ᵥ x)) := by
  rw [← smul_vecMulVec, vecMulVec_eq Unit,
    det_add_replicateCol_mul_replicateRow (isUnit_iff_ne_zero.mpr h.ne'),
    det_unique (n := Unit), Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_assoc]
  have he : M⁻¹ * replicateCol Unit (c • x) = replicateCol Unit (M⁻¹ *ᵥ (c • x)) := by
    ext i j
    rfl
  rw [he, replicateRow_mul_replicateCol_apply, mulVec_smul, dotProduct_smul, smul_eq_mul]


private lemma cauchy {M : Matrix Q Q ℝ} (hd : 0 < M.det) (hs : Mᵀ = M)
    (hp : ∀ h, 0 ≤ h ⬝ᵥ M *ᵥ h) {x : Q → ℝ} {K : ℝ} (hk : 0 < K)
    (hb : x ⬝ᵥ M⁻¹ *ᵥ x ≤ K) (h : Q → ℝ) :
    (x ⬝ᵥ h)^2 ≤ K * (h ⬝ᵥ M *ᵥ h) := by
  let z := M⁻¹ *ᵥ x
  have hz : M *ᵥ z = x := by
    rw [show z = M⁻¹ *ᵥ x from rfl, mulVec_mulVec, mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr hd.ne'), one_mulVec]
  have hz' : z ⬝ᵥ M *ᵥ h = x ⬝ᵥ h := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hs, hz]
  have h₀ := hp (K • h - (x ⬝ᵥ h) • z)
  rw [mulVec_sub, mulVec_smul, mulVec_smul, hz, sub_dotProduct, smul_dotProduct,
    smul_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_smul,
    dotProduct_smul, dotProduct_smul, dotProduct_smul, hz', dotProduct_comm h x,
    dotProduct_comm z x] at h₀
  simp only [smul_eq_mul] at h₀
  change x ⬝ᵥ z ≤ K at hb
  apply le_of_mul_le_mul_left _ hk
  nlinarith only [h₀, mul_le_mul_of_nonneg_right hb (sq_nonneg (x ⬝ᵥ h))]

private lemma leverage [Nonempty Q] {M : Matrix Q Q ℝ} (hd : 0 < M.det)
    (x : Q → ℝ) {c : ℝ} (hc : 0 < c)
    (hmax : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      (a • M + b • (c⁻¹ • vecMulVec x x)).det ≤ M.det) :
    x ⬝ᵥ M⁻¹ *ᵥ x ≤ 2 * Fintype.card Q * c := by
  let n : ℝ := Fintype.card Q
  have hn : 1 ≤ n := by
    unfold n
    exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := Q))
  let b := 1 / (2*n)
  let a := 1 - b
  have hp : 0 < n := by linarith
  have hb : 0 < b := by unfold b; positivity
  have hsmall : b ≤ 1/2 := by
    unfold b
    gcongr
    linarith
  have ha : 0 < a := by unfold a; linarith
  have hpow : 1/2 ≤ a ^ Fintype.card Q := by
    have h := one_add_mul_le_pow (a := -b) (by linarith) (Fintype.card Q)
    calc
      _ = 1 + (Fintype.card Q : ℝ) * -b := by
        change 1/2 = 1 + n * -b
        unfold b
        field_simp
        ring
      _ ≤ _ := by simpa [a, sub_eq_add_neg] using h
  let d := b / (a * c)
  have he : a • M + b • (c⁻¹ • vecMulVec x x) = a • (M + d • vecMulVec x x) := by
    rw [smul_add, smul_smul, smul_smul, show b * c⁻¹ = a * d by unfold d; field_simp]
  have h := hmax a b ha.le hb.le (by unfold a; ring)
  rw [he, det_smul, det_update hd] at h
  have hx : 1 + d * (x ⬝ᵥ M⁻¹ *ᵥ x) ≤ 2 := by
    apply le_of_mul_le_mul_left _ (pow_pos ha (Fintype.card Q))
    apply le_of_mul_le_mul_right _ hd
    linarith only [h, mul_le_mul_of_nonneg_right hpow hd.le]
  have h' : b / (a*c) * (x ⬝ᵥ M⁻¹ *ᵥ x) ≤ 1 := by change 1 + b / (a*c) * _ ≤ _ at hx; linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), one_mul] at h'
  apply le_of_mul_le_mul_left _ hb
  change _ ≤ b * (2*n*c)
  refine h'.trans ?_
  rw [show b * (2*n*c) = c by unfold b; field_simp]
  exact mul_le_of_le_one_left hc.le (by unfold a; linarith)


omit [DecidableEq Q] in
private lemma sq_pairing (x h : Q → ℝ) :
    h ⬝ᵥ vecMulVec x x *ᵥ h = (x ⬝ᵥ h)^2 := by
  have he : vecMulVec x x *ᵥ h = (x ⬝ᵥ h) • x := by
    ext j
    rw [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_comm, dotProduct, Finset.mul_sum]
    exact sum_congr rfl fun i _ => by rw [vecMulVec_apply, mul_assoc]
  rw [he, dotProduct_smul, smul_eq_mul, dotProduct_comm h x, sq]

/-- Spending a unit budget on rows with prices `c` controls every test
direction. The error parameter `ρ` can be chosen arbitrarily small. -/
theorem exists_design [Nonempty Q] (x : I → Q → ℝ) (c : I → ℝ) (hc : ∀ i, 0 < c i)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ μ : I → ℝ, (∀ i, 0 ≤ μ i) ∧ (∑ i, μ i * c i) ≤ 1 ∧
      ∀ i (h : Q → ℝ), (x i ⬝ᵥ h)^2 ≤ 2 * Fintype.card Q * c i *
        (ρ * (h ⬝ᵥ h) + ∑ j, μ j * (x j ⬝ᵥ h)^2) := by
  let T : Option I → Matrix Q Q ℝ
    | none => ρ • 1
    | some i => (c i)⁻¹ • vecMulVec (x i) (x i)
  have ht : 0 < (T none).det := by
    simp only [T, det_smul, det_one, mul_one]
    positivity
  obtain ⟨p, hp, he, hd, hmax⟩ := maximize T none ht
  let M := ∑ j, p j • T j
  let μ : I → ℝ := fun i => p (some i) * (c i)⁻¹
  have hm (i : I) : 0 ≤ μ i := mul_nonneg (hp _) (inv_nonneg.mpr (hc _).le)
  rw [Fintype.sum_option] at he
  have hl : p none ≤ 1 := by
    linarith only [he, sum_nonneg (s := univ) (f := fun i => p (some i)) (fun i _ => hp _)]
  have hs : Mᵀ = M := by
    unfold M
    rw [transpose_sum]
    refine sum_congr rfl fun j _ => ?_
    cases j <;> simp [T, transpose_vecMulVec]
  have hform (h : Q → ℝ) : h ⬝ᵥ M *ᵥ h =
      p none * (ρ * (h ⬝ᵥ h)) + ∑ i, μ i * (x i ⬝ᵥ h)^2 := by
    unfold M
    rw [sum_mulVec, dotProduct_sum, Fintype.sum_option]
    simp only [T, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, sq_pairing, μ,
      mul_assoc]
  have hself (h : Q → ℝ) : 0 ≤ h ⬝ᵥ h :=
    sum_nonneg fun _ _ => mul_self_nonneg _
  have hn (h : Q → ℝ) : 0 ≤ h ⬝ᵥ M *ᵥ h := by
    rw [hform]
    exact add_nonneg (mul_nonneg (hp _) (mul_nonneg hρ.le (hself _)))
      (sum_nonneg fun i _ => mul_nonneg (hm i) (sq_nonneg _))
  refine ⟨μ, hm, ?_, ?_⟩
  · have hs' (i : I) : μ i * c i = p (some i) := by
      unfold μ
      rw [mul_assoc, inv_mul_cancel₀ (hc _).ne', mul_one]
    simp only [hs']
    linarith only [hp none, he]
  · intro i h
    have hu := leverage hd (x i) (hc i) (hmax (some i))
    have hj : 0 < 2 * (Fintype.card Q : ℝ) * c i := by
      have := hc i
      have := Fintype.card_pos (α := Q)
      positivity
    refine (cauchy hd hs hn hj hu h).trans (mul_le_mul_of_nonneg_left ?_ hj.le)
    rw [hform]
    exact add_le_add_left (mul_le_of_le_one_left (mul_nonneg hρ.le (hself _)) hl) _

end TruthMines.Results.SubcubicSynchronization
