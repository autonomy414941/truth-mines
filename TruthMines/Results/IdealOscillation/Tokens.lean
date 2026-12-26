module

public import TruthMines.Results.IdealOscillation.Model
public import TruthMines.Results.StanleyOscillation.Power

/-!
# Reduction to the nine-variable power formula

Put a single token in the auxiliary block of the quotient construction
if one of the parity repairs is needed. A factorization can use the
token at most once. Which marker may be required is determined by the
entire monomial, since it vanishes on one of the two scalar variables.
-/

@[expose] public section

namespace TruthMines.Results.IdealOscillation

open Slot Core.Combinatorics
open scoped Classical

abbrev Aux := StanleyOscillation.Exp

namespace Token

open StanleyOscillation.V (a₁ a₂ b₁ b₂ p q r)
open StanleyOscillation (A B C vec Row)

noncomputable def token (k : ℕ) (s : Scalars) := if needA k s ∨ needB k s then 1 else 0

noncomputable def test (k : ℕ) (s : Scalars) : Aux :=
  vec (s u) (s v) (s a) 0 (s b) 0 (token k s) 0 0

def counts (y : Aux) := coord (y .u) (y .v) (A y) (B y)

theorem test_mem {k : ℕ} {s : Scalars} (hs : quota k s) :
    test k s ∈ ordinary StanleyOscillation.ideal k := by
  rw [StanleyOscillation.power_iff]
  simp only [Row,test,StanleyOscillation.Quota,A,B,C,vec, Nat.add_zero]
  refine ⟨hs, fun e h => ?_⟩
  have hn : ¬(needA k s ∨ needB k s) := by
    intro ht
    simp [token,ht] at h
  unfold needA needB at hn
  omega

theorem counts_test (k : ℕ) (s : Scalars) : counts (test k s) = s := by
  ext i
  cases i <;> simp [counts,test,vec,coord,A,B]

variable {W : Type}

def send (x : Exp W) (y : Aux) : Exp W :=
  Sum.elim (fun i => C y * left x i) (counts y)

theorem send_add (x : Exp W) (y z : Aux) : send x (y+z) = send x y + send x z := by
  funext i
  rcases i with i | i
  · have he : C (y+z) = C y + C z := by simp only [C,Pi.add_apply]; omega
    simp [send,he,Nat.add_mul]
  cases i <;> simp [send,counts,coord,A,B] <;> omega

theorem send_le (k : ℕ) (x : Exp W) : send x (test k (right x)) ≤ x := by
  rintro (i | i)
  · change C (test k (right x)) * left x i ≤ left x i
    simp only [test,C,vec,Nat.add_zero,token]
    split <;> simp
  change counts _ i ≤ right x i
  rw [counts_test]

variable [Fintype W] [DecidableEq W] (J : Marker W)

theorem factor {x : Exp W} {k : ℕ} (hx : Rule J k x) {y : Aux}
    (hy : y ∈ StanleyOscillation.ideal) (hle : y ≤ test k (right x)) :
    send x y ∈ ideal J := by
  obtain ⟨hq,hp⟩ := hy
  have ht : C y ≠ 0 → needA k (right x) ∨ needB k (right x) := by
    intro hc
    by_contra hn
    have h₁ := hle p
    have h₂ := hle q
    have h₃ := hle r
    simp [test,vec,token,hn] at h₁ h₂ h₃
    simp [C,h₁,h₂,h₃] at hc
  have hm (hc : C y ≠ 0) : left x ≤ left (send x y) :=
    fun i => Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hc)
  have ha : A y ≤ right x a := by
    simpa [test,vec,A] using Nat.add_le_add (hle a₁) (hle a₂)
  have hb : B y ≤ right x b := by
    simpa [test,vec,B] using Nat.add_le_add (hle b₁) (hle b₂)
  have hd := hq.2.1
  change quota 1 (counts y) ∧ (needA 1 (counts y) → _) ∧ (needB 1 (counts y) → _)
  refine ⟨hq, fun h => ?_, fun h => ?_⟩
  · have hc : C y ≠ 0 := fun he => h.2.2 ((hp h.1 he).1 h.2.1)
    have h₀ : B y = 0 := h.2.1
    have he := (ht hc).resolve_right (fun g => by have := g.2.1; omega)
    exact tagA_up J _ (hx.2.1 he) _ (hm hc)
  have hc : C y ≠ 0 := fun he => h.2.2 ((hp h.1 he).2 h.2.1)
  have h₀ : A y = 0 := h.2.1
  have he := (ht hc).resolve_left (fun g => by have := g.2.1; omega)
  exact tagB_up J _ (hx.2.2 he) _ (hm hc)

end Token

end TruthMines.Results.IdealOscillation
