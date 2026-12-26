module

public import TruthMines.Results.DenseCompression.Tradeoff

/-!
# Choosing scales independently of the size of the automaton

For precision p, use a separation threshold h a little above m/p. The
high-degree cutoff m/D then needs D of order p². Choose the packing
constant b next and the rank precision K last, since the total seed
cost has a factor b^b. All word lengths paid for these choices are
linear in m for fixed p.
-/

@[expose] public section

open Finset TruthMines.Core.Automata

namespace TruthMines.Results.DenseCompression

variable {m p h e b D K B d t T : ℕ}

private lemma packing_parameters (hp : 0 < p) (hD : D = 16*p^2)
    (hb : b = 32*D^2*p^2) (hk : 2*D ≤ K) (hk' : 2*b^2 ≤ K)
    (hh : h = m/p+1) (he : e = 2*(m/K)) :
    2*b^2*e ≤ 2*D*m ∧ 8*(2*D*m)^2 ≤ b*h^2 ∧
      4*(2*m*e + m*(m/D)) ≤ h^2 := by
  have hd : 0 < D := by rw [hD]; positivity
  have h₁ : D*e ≤ m := by
    rw [he, ← mul_assoc, mul_comm D 2]
    exact (Nat.mul_le_mul_right _ hk).trans (Nat.mul_div_le _ _)
  have h₂ : b^2*e ≤ m := by
    rw [he, ← mul_assoc, mul_comm (b^2) 2]
    exact (Nat.mul_le_mul_right _ hk').trans (Nat.mul_div_le _ _)
  have h₃ : m ≤ p*h := by
    rw [hh, mul_add, mul_one]
    have := Nat.mod_add_div m p
    have := Nat.mod_lt m hp
    omega
  have h₄ := Nat.pow_le_pow_left h₃ 2
  rw [mul_pow] at h₄
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_assoc, mul_assoc]
    exact Nat.mul_le_mul_left _ (h₂.trans (Nat.le_mul_of_pos_left _ hd))
  · rw [hb]
    linarith only [Nat.mul_le_mul_left (32*D^2) h₄]
  · apply Nat.le_of_mul_le_mul_left _ hd
    have h₅ : D*h^2 = 16*(p^2*h^2) := by rw [hD, mul_assoc]
    linarith only [h₅, h₄, Nat.mul_le_mul_left m h₁, Nat.mul_le_mul_left m
      (Nat.mul_div_le m D), Nat.zero_le (m^2)]

private lemma pair_error (hp : 0 < p) (hpm : p ≤ m) (hb : 0 < b)
    (hk : 2*b^b*p ≤ K) (hh : h = m/p+1) (he : e = 2*(m/K))
    (hd : d ≤ m) (ht : 2*t ≤ (d + (h+3*e+2))^2 + b^b*(2*m*e)) :
    p*(2*t) ≤ p*d^2 + 65*m^2 := by
  have hs : b^b*(p*e) ≤ m := by
    rw [he]
    calc
      _ = 2*b^b*p*(m/K) := by ring
      _ ≤ _ := (Nat.mul_le_mul_right _ hk).trans (Nat.mul_div_le _ _)
  have he' : p*e ≤ m := (Nat.le_mul_of_pos_left _ (by positivity)).trans hs
  have hh' : p*h ≤ 2*m := by
    rw [hh, mul_add, mul_one]
    have := Nat.mul_div_le m p
    omega
  let a := h + 3*e + 2
  have ha : p*a ≤ 7*m := by unfold a; linarith only [hh', he', hpm]
  have ha' : a ≤ 7*m := (Nat.le_mul_of_pos_left _ hp).trans ha
  have hb' : (p*a)*(2*d+a) ≤ 7*m*(9*m) := Nat.mul_le_mul ha (by omega)
  change 2*t ≤ (d + a)^2 + _ at ht
  linarith only [Nat.mul_le_mul_left p ht, hb', Nat.mul_le_mul_left (2*m) hs]

private lemma combine (hm : 0 < m) (hc : 3*p*(B+2) ≤ m)
    (hT : T + d^2 < B*m + (m+1)^2) (ht : T ≤ t+B*m)
    (hu : p*(2*t) ≤ p*d^2 + 65*m^2) :
    3*p*(T+1) ≤ (p+66)*m^2 := by
  linarith only [Nat.mul_le_mul_left p hT.le, Nat.mul_le_mul_left (2*p) ht, hu,
    Nat.mul_le_mul_right m hc, Nat.mul_le_mul_left p (show 1 ≤ m from hm)]

/-- Integral version. The single threshold C controls both the defect
and the ratio of the state count to the defect. -/
lemma time_bound (p : ℕ) (hp : 0 < p) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Automaton Q α),
      A.IsStronglyConnected → A.IsSynchronizing → ∀ (S : Finset Q) (m T : ℕ),
      S.card + m = Fintype.card Q → C ≤ m → C*m ≤ Fintype.card Q →
      A.IsMergeIndependent T S → 3*p*(T+1) ≤ (p+66)*m^2 := by
  let D := 16*p^2
  let b := 32*D^2*p^2
  let K := 2*D + 2*b^2 + 2*b^b*p
  let r := 2*K + 2*b^b + 1
  let B := (2*K+3)*r + 1
  let C := 2*K + 2*D + 4 + p + 3*p*(B+2)
  have hD : 0 < D := by unfold D; positivity
  have hb : 0 < b := by unfold b; positivity
  have hk : 0 < K := by unfold K; positivity
  refine ⟨C, by unfold C; omega, ?_⟩
  intro Q α _ _ A hsc hsync S m T hm hcm hn hs
  have hpm : p ≤ m := by unfold C at hcm; omega
  have hm' : 0 < m := by omega
  have hc : 3*p*(B+2) ≤ m := by unfold C at hcm; omega
  have hn' : 2*K*m + 2*D*m + 4*m ≤ Fintype.card Q := by
    rw [← add_mul, ← add_mul]
    exact (Nat.mul_le_mul_right _ (by unfold C; omega : 2*K + 2*D + 4 ≤ C)).trans hn
  let P := r*m
  let h := m/p+1
  let e := 2*(m/K)
  have hP : P = 2*K*m + 2*b^b*m + m := by unfold P r; ring
  have hscale : K*(2*P) + 3*P + m = B*m := by unfold P B; ring
  have hcost : b^b*(m+1) < P := by
    have := Nat.le_mul_of_pos_right (b^b) hm'
    rw [mul_add, mul_one]
    rw [mul_assoc 2 (b^b)] at hP
    omega
  by_cases hT : B*m ≤ T
  · let t := T - B*m
    obtain ⟨herr, hsep, hsmall⟩ := packing_parameters (h := h) (e := e) hp
      (show D = 16*p^2 from rfl) (show b = 32*D^2*p^2 from rfl)
      (by unfold K; omega : 2*D ≤ K) (by unfold K; omega) rfl rfl
    obtain ⟨d, hd, hg, hu⟩ := tradeoff hsc hsync hm (by omega) hs hm' hk (by omega)
      (by omega : 2*K*m ≤ P) hD (by omega) hb (show e = 2*(m/K) from rfl)
      herr hsep hsmall hcost (by unfold t; omega : K*(2*P)+3*P+t+m ≤ T)
    exact combine hm' hc (d := d) (by omega) (by unfold t; omega)
      (pair_error hp hpm hb (by unfold K; omega : 2*b^b*p ≤ K) rfl rfl hd hu)
  · have hs' : 3*p*B ≤ m := by
      exact (Nat.mul_le_mul_left _ (by omega : B ≤ B+2)).trans hc
    calc
      _ ≤ 3*p*(B*m) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ m^2 := by rw [← mul_assoc, sq]; exact Nat.mul_le_mul_right _ hs'
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)

end TruthMines.Results.DenseCompression
