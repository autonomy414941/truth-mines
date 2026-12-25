-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.BooleanOracle.Profile
public import TruthMines.Results.BooleanOracle.Coherent

/-!
# A uniform finite obstruction with a gap

The same quantitative choice works for randomized and coherent machines.
It applies pointwise for every eligible prefix.
-/

@[expose] public section
namespace TruthMines.Results.BooleanOracle
open Finset Switch
open scoped BigOperators
noncomputable section
variable {U V I K Z Ω : Type} {T : ℕ}

/-- A condition on the acceptance map of the outer machine, including its
behavior on arbitrary, possibly inconsistent, oracle answers. -/
def Controlled (T : ℕ) (p : Cube U → ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] {b : Cube U} {v : I → Cube U} {B : ℝ},
    0 ≤ B → Close b v B → ∑ i, (p (v i) - p b)^2 ≤ 16 * (T:ℝ)^2 * B

theorem Controlled.rewire {p : Cube U → ℝ} (hp : Controlled T p)
    {D : Cube V → Cube U} (hd : ∀ a : U, FullQuery 1 (fun z ↦ D z a)) :
    Controlled T (fun z ↦ p (D z)) := by
  intro I inst b v B hb hc
  refine hp (b := D b) (v := fun i ↦ D (v i)) hb ?_
  intro a
  simpa only [Nat.cast_one,one_mul] using (hd a b).mass v hb hc

theorem coherent_control [Fintype U] [Fintype Z] (M : Coherent.Machine U Z) (T : ℕ) :
    Controlled T (M.probability T) := by
  intro I inst b v B _ hc
  exact M.probability_mass hc T

section Tapes
variable [Fintype Ω] [Nonempty Ω]

lemma accept_range (f : Ω → Cube U → Bool) (x : Cube U) :
    0 ≤ accepts f x ∧ accepts f x ≤ 1 := by
  constructor
  · exact expect_nonneg (fun _ _ ↦ (yes_range _).1)
  · simpa only [Fintype.expect_const,accepts] using expect_le_expect
      (s := univ) (fun a _ ↦ (yes_range (f a x)).2)

theorem random_control {f : Ω → Cube U → Bool} (hf : ∀ a, FullQuery T (f a)) :
    Controlled T (accepts f) := by
  intro I inst b v B hb hc
  refine le_trans ?_ (le_trans (hc.accepts_mass hb hf) ?_)
  · apply sum_le_sum
    intro i _
    have hh : |accepts f (v i) - accepts f b| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [(accept_range f (v i)).1,(accept_range f (v i)).2,
        (accept_range f b).1,(accept_range f b).2]
    nlinarith only [sq_abs (accepts f (v i) - accepts f b),
      mul_le_mul_of_nonneg_left hh (abs_nonneg (accepts f (v i) - accepts f b))]
  · apply mul_le_mul_of_nonneg_right _ hb
    exact_mod_cast (show T ≤ 16*T^2 by
      have h : T ≤ T^2 := Nat.le_pow (by decide)
      omega)

end Tapes

lemma gap_with_slack [Fintype K] {p : Bool × K → ℝ} {z : ℝ}
    (h : ∑ i, (p i - z)^2 < (Fintype.card K : ℝ) / 72) :
    ∃ i : Bool × K, 5/12 < |p i - yes i.1| := by
  by_contra! he
  rw [Fintype.sum_prod_type,Fintype.sum_bool,← sum_add_distrib] at h
  apply not_le_of_gt h
  calc
    _ = ∑ _k : K, (1/72 : ℝ) := by rw [sum_const,card_univ,nsmul_eq_mul]; ring
    _ ≤ _ := by
      apply sum_le_sum
      intro k _
      have hy := (abs_le.mp (he (true,k))).1
      have hn := (abs_le.mp (he (false,k))).2
      simp only [yes_true] at hy
      simp only [yes_false] at hn
      nlinarith [hy,hn,sq_nonneg (p (true,k) + p (false,k) - 2*z),
        sq_nonneg (p (true,k) - p (false,k) - 1/6)]

variable {J n k : ℕ} {H Q : Type} [Fintype H] [DecidableEq H] [Fintype Q]
  {r : H → ℕ} {C : Checks (Row n) H (Word n) Q} {G : Headers (Row n) H (Word n) Q}

/-- The hypotheses on the dimensions hold eventually by feasible_eventually.
All configurations, gates, and outer maps may then be selected adversarially. -/
theorem Feasible.defeat (hf : Feasible J n T k (Fintype.card H) (Fintype.card Q))
    (hu : Short T C G) (hg : Stratified r (compose C G)) (hj : ∀ h, r h < J)
    {p : Cube (Addr (Row n) H (Word n) ⊕ Q) → ℝ} (hp : Controlled T p) :
    ∃ i : Row n, ∃ v : Bits (Row n) H (Word n),
      Legal (compose C G) v i ∧ 5/12 < |p (augment C v) - yes i.1| := by
  obtain ⟨b,v,hl,hc⟩ := hf.coding hu hg hj
  have hh := hp (by positivity) hc
  have hb : 16 * (T:ℝ)^2 * exceptions J T (denominator T) k <
      (Fintype.card (Cube (Fin (n-1))) : ℝ) / 72 := by
    have h1 : 1152 * (T:ℝ)^2 * exceptions J T (denominator T) k < 2^(n-1) := by
      exact_mod_cast hf.size
    simp only [Cube,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
      Nat.cast_pow,Nat.cast_ofNat]
    linarith
  obtain ⟨i,hi⟩ := gap_with_slack (hh.trans_lt hb)
  exact ⟨i,v i,hl i,hi⟩

end
end TruthMines.Results.BooleanOracle
