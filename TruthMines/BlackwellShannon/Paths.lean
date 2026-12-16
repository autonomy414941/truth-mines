module

public import TruthMines.BlackwellShannon.Weights
public import TruthMines.BlackwellPerfect.Budget
public import TruthMines.BinaryMultiplyingChannel.Protocol

/-!
# An overlap bound for each individual left message

The right terminal remembers its own input history and can compute
the corresponding active fraction. The left terminal's amplitudes
are fixed. This permits induction for each left message separately.
The child hypothesis applies because all right messages in the
current history class are decoded correctly.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Asymmetric

open Finset Filter Real
open scoped Classical

open Converse (freq freq_nonneg freq_le sum_bits sum_parts part group extend group_extend)
open TruthMines.BMC.Perfect (advance PowerBudget power_stop power_step)

variable {A B J : Type}

private theorem power_part (s : Finset B) (v : B → Bool) (e : Bool) :
    power (part s v e).card = power s.card * power (prob (Perfect.fraction s v) e) := by
  have he := sum_bits s v (fun b ↦ if b = e then 1 else 0)
  rw [← power_mul (Nat.cast_nonneg _) (prob_nonneg ..)]
  congr 1
  cases e <;> simpa [sum_boole,prob,Perfect.fraction,part] using he

def Funded (f : A → B → B) (L : A → B → ℝ) :=
  (∀ a b, 0 ≤ L a b) ∧ PowerBudget 3 f L

private theorem funded_step (P : A → Bool → ℝ) (hp : ∀ a, Valid (P a))
    (u : A → Bool) (v : B → Bool) (f : Bool → A → B → B) (L : Bool → A → B → ℝ)
    (hl : ∀ d, Funded (f d) (L d)) :
    Funded (fun a b ↦ f (u a && v b) a b) (advance P u v L) := by
  refine ⟨?_,power_step P (fun a ↦ (hp a).1) (fun a ↦ (hp a).2) u v f L (fun d ↦ (hl d).2)⟩
  exact fun a b ↦ mul_nonneg (factor_nonneg (hp a) (u a) (v b)) ((hl _).1 a b)

variable [Fintype B]

def Overlap (n : ℕ) (j : B → J) (f : A → B → B) (L : A → B → ℝ) (R : B → A → ℝ) : Prop :=
  ∀ a k, (∀ b ∈ group j k, f a b = b) →
    power (group j k).card * base^n ≤ ∑ b ∈ group j k, (L a b)^2 * R b a

private theorem overlap_stop (j : B → J) (f : A → B) :
    Overlap 0 j (fun a _ ↦ f a) (fun _ _ ↦ 1) (fun _ _ ↦ 1) := by
  intro a k he
  rcases (group j k).eq_empty_or_nonempty with h₀ | ⟨b,hb⟩
  · simp [h₀]
  have h : group j k = {b} :=
    eq_singleton_iff_unique_mem.mpr ⟨hb,fun c hc ↦ (he c hc).symm.trans (he b hb)⟩
  simp [h]

def predict (rule : Rule) (j : B → J) (v : B → Bool) (b : B) :=
  rule.beta (Perfect.active j v (j b))

private theorem overlap_next (rule : Rule) {n : ℕ} (j : B → J)
    (u : A → Bool) (v : B → Bool) (f : Bool → A → B → B)
    (L : Bool → A → B → ℝ) (R : Bool → B → A → ℝ)
    (ih : ∀ d, Overlap n (extend j v) (f d) (L d) (R d)) :
    Overlap (n+1) j (fun a b ↦ f (u a && v b) a b)
      (advance (fun _ ↦ alpha) u v L) (advance (predict rule j v) v u R) := by
  intro a k he
  let s := group j k
  let y := Perfect.active j v k
  have hm := mul_nonneg (power_nonneg (Nat.cast_nonneg s.card)) (pow_nonneg base_pos.le n)
  rw [pow_succ,← mul_assoc]
  refine (mul_le_mul_of_nonneg_left (rule.bound y (u a)) hm).trans ?_
  rw [mul_sum,sum_parts (group j k) v]
  apply sum_le_sum
  intro e _
  have hh := ih (u a && e) a (k,e)
  rw [group_extend] at hh
  have hchild := hh (by
    intro b hb
    obtain ⟨hb,hv⟩ := mem_filter.mp hb
    simpa only [hv] using he b hb)
  let c := score (rule.beta y) (u a) e
  have hc : 0 ≤ c := score_nonneg (rule.valid y) _ _
  calc
    _ = c * (power (part s v e).card * base^n) := by
      rw [power_part]
      unfold c y Perfect.active s
      ring
    _ ≤ c * ∑ b ∈ part s v e, (L (u a && e) a b)^2 * R (u a && e) b a :=
      mul_le_mul_of_nonneg_left hchild hc
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro b hb
      obtain ⟨hb,hv⟩ := mem_filter.mp hb
      have hj : j b = k := (mem_filter.mp hb).2
      simp only [advance,predict,hj,hv,Bool.and_comm e (u a),c,score,y,factor,Perfect.listen]
      ring

theorem paths (rule : Rule) {n : ℕ} {f : A → B → B} {g : A → B → A}
    (talk : Talk n f g) (j : B → J) :
    ∃ (L : A → B → ℝ) (R : B → A → ℝ), Funded f L ∧ Funded (fun b a ↦ g a b) R ∧
      Overlap n j f L R := by
  induction talk generalizing J with
  | done f g =>
    exact ⟨_,_,⟨fun _ _ ↦ zero_le_one,power_stop 3 f⟩,
      ⟨fun _ _ ↦ zero_le_one,power_stop 3 g⟩,overlap_stop j f⟩
  | send u v f g _ ih =>
    choose L R hl hr ho using fun d ↦ ih d (extend j v)
    refine ⟨_,_,funded_step (fun _ ↦ alpha) (fun _ ↦ alpha_valid) u v f L hl,?_,
      overlap_next rule j u v f L R ho⟩
    simpa only [Bool.and_comm] using funded_step (predict rule j v)
      (fun _ ↦ rule.valid _) v u (fun d b a ↦ g d a b) R hr


end TruthMines.BMC.Asymmetric
