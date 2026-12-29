module

public import TruthMines.Results.PolynomialPegs.Barriers

@[expose] public noncomputable section

namespace TruthMines.PolynomialPegs
open Set Filter Topology
open Real (exp)

/-- Early and late comparisons use two different exponential barriers. -/
structure Rates (p q ρ : ℝ) where
  a : ℝ
  b : ℝ
  k : ℝ
  l : ℝ
  m : ℝ
  small : 0 < k
  outer : 2*k < a
  inner : 2*k < b
  width : a + b + 4*k < 3
  pos : 0 < l
  neg : 0 < m
  order : m < l
  close : ρ < exp (-l * 7)
  up : 1 < p * exp (l*(a-2*k)) + q * exp (l*(-(b+2*k)))
  down : p * exp (m*(a+2*k)) + q * exp (m*(-(b-2*k))) < 1

theorem chooseRates {p q ρ : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hs : p+q=1) (hr : ρ < 1) : Nonempty (Rates p q ρ) := by
  obtain ⟨l,hl,hrl⟩ : ∃ l : ℝ, 0 < l ∧ ρ < exp (-l * 7) := by
    have hc : Continuous (fun l : ℝ => exp (-l * 7)) := by fun_prop
    have hh := (hc.continuousWithinAt (x := 0) (s := Ioi 0)).eventually
      (lt_mem_nhds (show ρ < exp (-(0:ℝ) * 7) by simpa using hr))
    exact ((show ∀ᶠ k in 𝓝[>] (0:ℝ), 0 < k from self_mem_nhdsWithin).and hh).exists
  have h0 : 1 < p * exp (l*q) + q * exp (l*(-p)) := by
    have e₁ := mul_lt_mul_of_pos_left
      (Real.add_one_lt_exp (show l*q ≠ 0 by positivity)) hp
    have e₂ := mul_lt_mul_of_pos_left
      (Real.add_one_lt_exp (mul_ne_zero hl.ne' (neg_ne_zero.mpr hp.ne'))) hq
    linarith
  let b := fun k : ℝ => p + (3 / q) * k
  have hc : Continuous b := by unfold b; fun_prop
  have ev : ∀ᶠ k in 𝓝[>] (0:ℝ),
      0 < k ∧ 2*k < q ∧ 2*k < b k ∧ q+b k+4*k < 3 ∧
        1 < p*exp (l*(q-2*k)) + q*exp (l*(-(b k+2*k))) := by
    have h : ∀ᶠ k in 𝓝 (0:ℝ),
        2*k < q ∧ 2*k < b k ∧ q+b k+4*k < 3 ∧
          1 < p*exp (l*(q-2*k)) + q*exp (l*(-(b k+2*k))) := by
      have hset : IsOpen {k : ℝ | 2*k < q ∧ 2*k < b k ∧ q+b k+4*k < 3 ∧
          1 < p*exp (l*(q-2*k)) + q*exp (l*(-(b k+2*k)))} := by
        simp only [Set.ofPred_and]
        repeat' first | apply IsOpen.inter | apply isOpen_lt <;> fun_prop
      apply hset.mem_nhds
      change 2*(0:ℝ) < q ∧ _
      simp [b, hp, hq, show q+p < 3 by linarith]
      simpa using h0
    exact (show ∀ᶠ k in 𝓝[>] (0:ℝ), 0 < k from self_mem_nhdsWithin).and (h.filter_mono nhdsWithin_le_nhds)
  obtain ⟨k,hk,h1,h2,h3,h4⟩ := ev.exists
  have hd : p*(q+2*k) < q*(b k-2*k) := by
    unfold b
    field_simp
    nlinarith [congrArg (· * k) hs]
  obtain ⟨m,hm,hm₀,hm'⟩ := drift hs hd hl
  exact ⟨⟨q,b k,k,l,m,hk,h1,h2,h3,hl,hm,hm₀,hrl,h4,hm'⟩⟩

end TruthMines.PolynomialPegs
