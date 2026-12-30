module

public import TruthMines.Core.LinearAlgebra.OptimalDesign
public import TruthMines.Core.Automata.Pushforward

/-!
# Distributions of words and state masses

A mass is transported forward by summing over the fibers of a word.
We take a weighted sample of words of mean length at most one which
detects discrepancies on the fibers of *every* subsequent word.
-/

@[expose] public section

open Matrix Finset TruthMines.Core.Automata TruthMines.Core.LinearAlgebra.OptimalDesign

namespace TruthMines.Core.Automata.MassBalance

variable {Q α I : Type*} [Fintype Q] [DecidableEq Q] [Fintype I]
  {A : Automaton Q α}


/-- Total mass. -/
noncomputable def total (p : Q → ℝ) : ℝ := ∑ x, p x

@[simp] lemma total_push (A : Automaton Q α) (p : Q → ℝ) (w : List α) :
    total (A.pushMap w p) = total p :=
  A.sum_univ_pushMap w p

lemma push_add (A : Automaton Q α) (p q : Q → ℝ) (w : List α) (j : Q) :
    A.pushMap w (fun x => p x + q x) j = A.pushMap w p j + A.pushMap w q j :=
  congrFun ((A.pushMap w).map_add p q) j

lemma push_mix (A : Automaton Q α) (p : I → Q → ℝ) (μ : I → ℝ) (w : List α) (j : Q) :
    A.pushMap w (fun x => ∑ i, μ i * p i x) j = ∑ i, μ i * A.pushMap w (p i) j := by
  have hv : (fun x => ∑ i, μ i * p i x) = ∑ i, μ i • p i := by
    ext x
    simp [Finset.sum_apply, smul_eq_mul]
  rw [hv]
  change A.pushMap w (∑ i, μ i • p i) j = _
  rw [map_sum]
  simp [Finset.sum_apply, smul_eq_mul]

lemma push_dot (A : Automaton Q α) (p : Q → ℝ) (w : List α) (j : Q) :
    A.pushMap w p j = p ⬝ᵥ (fun x => if A.eval x w = j then 1 else 0) := by
  simp [Automaton.pushMap_apply_eq_sum_ite, dotProduct, mul_ite]

omit [DecidableEq Q] [Fintype Q] in
/-- Each realizable transformation has a shortest representative. This
gives a finite set of actions even with an infinite alphabet. -/
lemma shortestRepresentatives (A : Automaton Q α) :
    ∃ r : (Q → Q) → List α, ∀ w : List α,
      ∃ f, (r f).length ≤ w.length ∧ ∀ x, A.eval x (r f) = A.eval x w := by
  classical
  have ex (f : Q → Q) : ∃ v : List α, ∀ w : List α, (∀ x, A.eval x w = f x) →
        v.length ≤ w.length ∧ ∀ x, A.eval x v = f x := by
    by_cases h : ∃ m : ℕ, ∃ w : List α, w.length = m ∧ ∀ x, A.eval x w = f x
    · obtain ⟨w, hw, he⟩ := Nat.find_spec h
      exact ⟨w, fun v hv => ⟨hw.le.trans (Nat.find_min' h ⟨v, rfl, hv⟩), he⟩⟩
    · exact ⟨[], fun w he => False.elim (h ⟨_, w, rfl, he⟩)⟩
  choose r hr using ex
  exact ⟨r, fun w => ⟨fun x => A.eval x w, hr _ w (fun _ => rfl)⟩⟩

omit [DecidableEq Q] [Fintype Q] in
private lemma representatives (A : Automaton Q α) (L : ℕ) :
    ∃ r : (Q → Q) → List α, (∀ f, (r f).length ≤ L) ∧
      ∀ w : List α, w.length ≤ L →
        ∃ f, (r f).length ≤ w.length ∧ ∀ x, A.eval x (r f) = A.eval x w := by
  obtain ⟨r, hr⟩ := shortestRepresentatives A
  refine ⟨fun f => if (r f).length ≤ L then r f else [], fun f => ?_, fun w hw => ?_⟩
  · by_cases hf : (r f).length ≤ L <;> simp [hf]
  · obtain ⟨f, hf, he⟩ := hr w
    exact ⟨f, by simpa [hf.trans hw] using And.intro hf he⟩

/-- The extra sample index is reserved for the empty word. -/
abbrev Samples (Q : Type*) := Option (Q → Q)

/-- A cheap distribution which tests all the length-bounded words. -/
structure Probe (A : Automaton Q α) (p : Q → ℝ) (L : ℕ) (ρ : ℝ) where
  word : Samples Q → List α
  weight : Samples Q → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  unit : ∑ i, weight i = 1
  cheap : ∑ i, weight i * (word i).length ≤ 1
  short : ∀ i, (word i).length ≤ L
  nil : word none = []
  heavy : 1/2 ≤ weight none
  test : ∀ v : List α, v.length ≤ L → ∀ w : List α, ∀ j,
    (A.pushMap (v ++ w) p j - A.pushMap w p j)^2 ≤
      2 * Fintype.card Q * ((v.length : ℝ)+1) *
        (ρ * Fintype.card Q + 2 * ∑ i, weight i *
          (A.pushMap (word i ++ w) p j - A.pushMap w p j)^2)

private lemma half_design {μ c : I → ℝ} (hm : ∀ i, 0 ≤ μ i) (hc : ∀ i, 1 ≤ c i)
    (ht : ∑ i, μ i * c i ≤ 1) :
    ∃ ν : Option I → ℝ, (∀ i, 0 ≤ ν i) ∧ ∑ i, ν i = 1 ∧ 1/2 ≤ ν none ∧
      (∀ i, ν (some i) = μ i / 2) ∧ (∑ i, ν (some i) * (c i - 1)) ≤ 1 := by
  let ν : Option I → ℝ
    | none => 1 - (∑ i, μ i / 2)
    | some i => μ i / 2
  have h : (∑ i, μ i) ≤ 1 :=
    (sum_le_sum (s := univ) (fun i _ => le_mul_of_one_le_right (hm i) (hc i))).trans ht
  have hn : 1/2 ≤ ν none := by
    simp only [ν, div_eq_mul_inv, ← Finset.sum_mul]
    linarith
  refine ⟨ν, ?_, ?_, hn, fun i => rfl, ?_⟩
  · rintro (_|i)
    · exact le_trans (by norm_num) hn
    · exact div_nonneg (hm i) (by norm_num)
  · rw [Fintype.sum_option]
    simp only [ν]
    ring
  · refine (sum_le_sum fun i _ => ?_).trans ht
    exact mul_le_mul (half_le_self (hm i)) (sub_le_self _ (by norm_num))
      (sub_nonneg.mpr (hc _)) (hm _)

private lemma fiber_norm (A : Automaton Q α) (w : List α) (j : Q) :
    let h : Q → ℝ := fun x => if A.eval x w = j then 1 else 0
    h ⬝ᵥ h ≤ Fintype.card Q := by
  change (∑ x, (if A.eval x w = j then (1:ℝ) else 0) * _) ≤ _
  calc
    _ ≤ ∑ _x : Q, (1 : ℝ) := by
      exact sum_le_sum fun i _ => by split <;> simp_all
    _ = _ := by simp

lemma exists_probe [Nonempty Q] (A : Automaton Q α) (p : Q → ℝ) (L : ℕ)
    {ρ : ℝ} (hρ : 0 < ρ) : Nonempty (Probe A p L ρ) := by
  obtain ⟨r, hr, hrep⟩ := representatives A L
  let x (i : Q → Q) := A.pushMap (r i) p - p
  let c (i : Q → Q) := ((r i).length : ℝ) + 1
  have hc (i) : 1 ≤ c i := by unfold c; simp
  obtain ⟨μ, hm, ht, hb⟩ := exists_design x c (fun i => lt_of_lt_of_le zero_lt_one (hc i)) hρ
  obtain ⟨ν, hn, hu, hh, hv, hl⟩ := half_design hm hc ht
  let word : Samples Q → List α
    | none => []
    | some i => r i
  refine ⟨⟨word, ν, hn, hu, ?_, ?_, rfl, hh, ?_⟩⟩
  · rw [Fintype.sum_option]
    simpa [word, c] using hl
  · rintro (_|i)
    · exact Nat.zero_le L
    · exact hr i
  · intro v h w j
    obtain ⟨i, hi, he⟩ := hrep v h
    let a : Q → ℝ := fun y => if A.eval y w = j then 1 else 0
    let D (t : List α) := A.pushMap (t ++ w) p j - A.pushMap w p j
    have link (l : Q → Q) : x l ⬝ᵥ a = D (r l) := by
      unfold x D
      rw [sub_dotProduct, Automaton.pushMap_append, push_dot, push_dot]
    have eq : D v = x i ⬝ᵥ a := by
      have ep : A.pushMap (r i) p = A.pushMap v p := by ext y; simp [Automaton.pushMap_apply_eq_sum_ite, he]
      rw [link]
      unfold D
      rw [Automaton.pushMap_append, Automaton.pushMap_append, ep]
    have hsum : ∑ l, μ l * (x l ⬝ᵥ a)^2 = 2 * ∑ l, ν l * D (word l)^2 := by
      rw [Fintype.sum_option, show D (word none) = 0 by simp [word, D]]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, zero_add, Finset.mul_sum]
      exact sum_congr rfl fun l _ => by rw [link, hv]; simp only [word]; ring
    change D v ^ 2 ≤ _ * (ρ * _ + 2 * ∑ l, ν l * D (word l)^2)
    rw [eq, ← hsum]
    refine (hb i a).trans ?_
    have hs : 0 ≤ ∑ l, μ l * (x l ⬝ᵥ a)^2 :=
      sum_nonneg fun l _ => mul_nonneg (hm l) (sq_nonneg _)
    have ha : 0 ≤ a ⬝ᵥ a := sum_nonneg fun _ _ => mul_self_nonneg _
    have hca : c i ≤ (v.length : ℝ) + 1 := by unfold c; gcongr
    have hf : a ⬝ᵥ a ≤ Fintype.card Q := fiber_norm A w j
    gcongr

end TruthMines.Core.Automata.MassBalance
