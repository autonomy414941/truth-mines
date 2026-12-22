-- SPDX-License-Identifier: MIT
module

public import TruthMines.BooleanOracle.Stability

/-!
# Comparing transcripts when one row is erased

A nondeterministic query only needs a certificate on acceptance. A deterministic
header has a short transcript on either answer. All bounds count differing row
choices, so no independence across the choices is required.
-/

@[expose] public section

namespace TruthMines.BooleanOracle
open Finset
open scoped BigOperators
noncomputable section

variable {A I U : Type*} {V : A → Type*}

def yes (b : Bool) : ℝ := if b then 1 else 0
def miss (b c : Bool) : ℝ := if b = c then 0 else 1

@[simp] lemma yes_true : yes true = 1 := rfl
@[simp] lemma yes_false : yes false = 0 := rfl

@[simp] lemma miss_same (b : Bool) : miss b b = 0 := by simp [miss]
lemma miss_nonneg (b c : Bool) : 0 ≤ miss b c := by unfold miss; split <;> norm_num
lemma yes_bool (b : Bool) : yes b = 0 ∨ yes b = 1 := by cases b <;> simp
lemma yes_range (b : Bool) : 0 ≤ yes b ∧ yes b ≤ 1 := by cases b <;> simp

/-- Reading at most T bits of u suffices to force the answer of f at u. -/
def WitnessAt (T : ℕ) (f : (U → Bool) → Bool) (u : U → Bool) : Prop :=
  ∃ s : Finset U, s.card ≤ T ∧
    ∀ v : U → Bool, (∀ a ∈ s, u a = v a) → f u = f v

def PositiveQuery (T : ℕ) (f : (U → Bool) → Bool) : Prop :=
  ∀ u, f u = true → WitnessAt T f u

def FullQuery (T : ℕ) (f : (U → Bool) → Bool) : Prop :=
  ∀ u, WitnessAt T f u

variable {T : ℕ} {f : (U → Bool) → Bool} {u : U → Bool} {L : ℝ}

lemma WitnessAt.cover (h : WitnessAt T f u) :
    ∃ s : Finset U, s.card ≤ T ∧
    ∀ v : U → Bool, miss (f u) (f v) ≤ ∑ a ∈ s, miss (u a) (v a) := by
  obtain ⟨s, hs, h⟩ := h
  refine ⟨s, hs, fun v ↦ ?_⟩
  by_cases he : f u = f v
  · rw [he, miss_same]
    exact sum_nonneg (fun a _ ↦ miss_nonneg _ _)
  have hb : ¬∀ a ∈ s, u a = v a := fun hg ↦ he (h v hg)
  push Not at hb
  obtain ⟨a, ha, hbad⟩ := hb
  have hle := single_le_sum (f := fun b ↦ miss (u b) (v b))
    (fun b _ ↦ miss_nonneg _ _) ha
  simpa only [miss, he, hbad, ite_false] using hle

lemma WitnessAt.mass [Fintype I] (h : WitnessAt T f u)
    (v : I → U → Bool) (hl : 0 ≤ L) (hv : ∀ a, ∑ i, miss (u a) (v i a) ≤ L) :
    ∑ i, miss (f u) (f (v i)) ≤ T * L := by
  obtain ⟨s,hs,h⟩ := h.cover
  refine (sum_le_sum (fun i _ ↦ h (v i))).trans ?_
  rw [sum_comm]
  refine (sum_le_card_nsmul s _ L (fun a _ ↦ hv a)).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hl

lemma WitnessAt.risk {Y : Type*} [Fintype Y] (h : WitnessAt T f u)
    (v : Y → U → Bool) (hl : 0 ≤ L) (hv : ∀ a, (𝔼 y, miss (u a) (v y a)) ≤ L) :
    (𝔼 y, miss (f u) (f (v y))) ≤ T * L := by
  obtain ⟨s,hs,h⟩ := h.cover
  refine (expect_le_expect (fun y _ ↦ h (v y))).trans ?_
  rw [expect_sum_comm]
  refine (sum_le_card_nsmul s _ L (fun a _ ↦ hv a)).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hl

section Variants
variable [Fintype A] [DecidableEq A] [∀ a, Fintype (V a)] [∀ a, Nonempty (V a)]
  [Fintype I] [DecidableEq I] {δ S : ℝ} {m : Masks V I}

/-- Every displayed bit of a variant agrees with the resampled reference
except with the specified probability. -/
def Accurate (m : Masks V I) (b : Board V → U → Bool)
    (v : Board V → I → U → Bool) (δ : ℝ) : Prop :=
  ∀ x i a, (𝔼 y, miss (v x i a) (b (replace m x y {i}) a)) ≤ δ

variable {b : Board V → U → Bool} {v : Board V → I → U → Bool} {x : Board V}

omit [Fintype I] in
lemma PositiveQuery.new_yes (hf : PositiveQuery T f) (ha : Accurate m b v δ)
    (hδ : 0 ≤ δ) (hgap : (T : ℝ) * δ + δ ≤ 1)
    (hno : f (b x) = false) (i : I) (hyes : f (v x i) = true) :
    δ ≤ shock m (fun z ↦ yes (f (b z))) x i := by
  have h := (hf _ hyes).risk (fun y ↦ b (replace m x y {i})) hδ (ha x i)
  have he : ∀ c : Bool, miss true c = 1 - yes c := by
    intro c
    cases c <;> norm_num [miss]
  simp only [hyes, he, expect_sub_distrib, Fintype.expect_const] at h
  unfold shock meanOn
  simp only [hno, yes_false, sub_zero]
  exact le_trans (by linarith) (le_abs_self _)

theorem PositiveQuery.mass (hf : PositiveQuery T f) (ha : Accurate m b v δ)
    (hδ : 0 < δ) (hgap : (T : ℝ) * δ + δ ≤ 1)
    (hl : 0 ≤ L) (hb : ∀ a, ∑ i, miss (b x a) (v x i a) ≤ L)
    (hs : ∑ i, shock m (fun z ↦ yes (f (b z))) x i ≤ S) :
    ∑ i, miss (f (b x)) (f (v x i)) ≤ (T : ℝ) * L + S/δ := by
  have hzs : 0 ≤ S := (sum_nonneg (fun _ _ ↦ abs_nonneg _)).trans hs
  cases hbase : f (b x) with
  | true =>
    have hc := (hf _ hbase).mass (v x) hl hb
    rw [hbase] at hc
    exact hc.trans (le_add_of_nonneg_right (by positivity))
  | false =>
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    rw [le_div_iff₀ hδ, sum_mul]
    refine le_trans (sum_le_sum ?_) hs
    intro i _
    cases hi : f (v x i) with
    | false => rw [miss_same, zero_mul]; exact abs_nonneg _
    | true => simpa [miss] using hf.new_yes ha hδ.le hgap hbase i hi

/-- Feed short existential tests and direct bits to a deterministic header. -/
def augment {Q : Type*} (checks : Q → (U → Bool) → Bool) (w : U → Bool) :
    U ⊕ Q → Bool := Sum.elim w (fun q ↦ checks q w)

theorem header_mass {Q : Type*} {checks : Q → (U → Bool) → Bool}
    {header : (U ⊕ Q → Bool) → Bool}
    (hq : ∀ q, PositiveQuery T (checks q)) (hh : FullQuery T header)
    (ha : Accurate m b v δ) (hδ : 0 < δ) (hgap : (T : ℝ) * δ + δ ≤ 1)
    (hl : 0 ≤ L) (hb : ∀ a, ∑ i, miss (b x a) (v x i a) ≤ L)
    (hs : ∀ q, ∑ i, shock m (fun z ↦ yes (checks q (b z))) x i ≤ S) :
    ∑ i, miss (header (augment checks (b x))) (header (augment checks (v x i))) ≤
      (T : ℝ) * max L ((T : ℝ) * L + S/δ) := by
  apply (hh _).mass (fun i ↦ augment checks (v x i)) (hl.trans (le_max_left _ _))
  rintro (a|q)
  · exact (hb a).trans (le_max_left _ _)
  · exact ((hq q).mass ha hδ hgap hl hb (hs q)).trans (le_max_right _ _)

end Variants
end
end TruthMines.BooleanOracle
