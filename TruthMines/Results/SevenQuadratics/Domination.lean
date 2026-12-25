module

public import TruthMines.Results.SevenQuadratics.Wide
public import TruthMines.Results.SevenQuadratics.Tails

/-! A summable majorant independent of the seven input functions and the box size. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.Results.SevenQuadratics

variable {Q : Form} {X M q J : ℕ} [NeZero M] [NeZero X] [NeZero q]
  {S : Finset (Sample M X)} {r : Sample M X → ℕ}
  {f : I → ℤ → ℂ} {g h : ℤ → ℂ}

lemma wideCost_nonneg (Q : Form) (M : ℕ) : 0 ≤ Q.wideCost M := by
  unfold Form.wideCost Form.massCost
  positivity

lemma sample_interp (hQ : Q.Generic) (hM : 32 ≤ M) (hq : q ≤ X)
    (ha : ∀ k ∈ S, Arc k q J (r k)) (hf : BoxInputs X f g h)
    {A D β η : ℝ} {d : ℕ} (hA : 0 ≤ A) (hD : 0 ≤ D) (hb : 0 < β)
    (he : β/2 + 4*β*((d:ℝ)+2) ≤ η)
    (hd : (#q.divisors:ℝ) ≤ D*(q:ℝ)^β) (hn : Narrow Q M η A d) :
    sampleMass Q X f g h S ≤
      (A + (8*(Q.wideCost M * D)+1)) * tailWeight β (q,J) * (X:ℝ)^7 := by
  have hx : 1 ≤ (q:ℝ) := by exact_mod_cast NeZero.pos q
  have hq' := qpos q
  have hw := wideCost_nonneg Q M
  simp only [tailWeight,one_div, ← mul_inv]
  rw [← div_eq_mul_inv,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  by_cases hy : (J:ℝ)+1 ≤ (q:ℝ)^(4*β)
  · refine (narrow_interp hx (Nat.cast_nonneg J) hA (by positivity) he hy
      (hn hq ha hf).1).trans ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  have hj : 0 < J := by
    have := Real.one_le_rpow hx (by positivity : 0 ≤ 4*β)
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,zero_add] at hy
    exact hy this
  have he' : (q:ℝ)^2 * (J:ℝ)^3 * sampleMass Q X f g h S ^ 2 ≤
      Q.wideCost M * D * (q:ℝ)^β * ((X:ℝ)^7)^2 := by
    refine (wide_sq hQ hM hq hj ha hf).trans ?_
    rw [mul_assoc (Q.wideCost M) D,← pow_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hw) (by positivity)
  refine (wide_interp hx (by exact_mod_cast hj) (mul_nonneg hw hD)
    (by positivity) (le_of_not_ge hy) he').trans ?_
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) (by positivity)

def Dominated (Q : Form) (M : ℕ) [NeZero M] (F G : ℕ × ℕ → ℝ) : Prop :=
  ∀ {X q J : ℕ} [NeZero X] [NeZero q] {S : Finset (Sample M X)}
    {r : Sample M X → ℕ} {f : I → ℤ → ℂ} {g h : ℤ → ℂ},
    q ≤ X → (∀ k ∈ S, Arc k q J (r k)) → BoxInputs X f g h →
    sampleMass Q X f g h S ≤ F (q,J) * (X:ℝ)^7 ∧
    ∀ δ : ℝ, 0 ≤ δ → Cancels X f g h δ → sampleMass Q X f g h S ≤ G (q,J) * δ * (X:ℝ)^7

omit [NeZero X] [NeZero q] in
lemma domination (hQ : Q.Generic) (hM : 32 ≤ M) :
    ∃ F G : ℕ × ℕ → ℝ, Summable F ∧ (∀ p, 0 ≤ F p) ∧ (∀ p, 0 ≤ G p) ∧ Dominated Q M F G := by
  obtain ⟨η,hη,A,hA,d,hn⟩ := narrow Q hQ M
  let β := η / (1/2 + 4*((d:ℝ)+2))
  have hb : 0 < β := by unfold β; positivity
  have he : β/2 + 4*β*((d:ℝ)+2) ≤ η := by
    have hid : β*(1/2 + 4*((d:ℝ)+2)) = η := div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨D,hD,hd⟩ := divisor_uniform hb
  let C := A + (8*(Q.wideCost M * D)+1)
  have hc : 0 ≤ C := by have := wideCost_nonneg Q M; unfold C; positivity
  refine ⟨fun p ↦ C * tailWeight β p,fun p ↦ A * ((p.2:ℝ)+1)^d * (p.1:ℝ)^8,
    (tail_summable hb).mul_left _, fun p ↦ ?_,fun p ↦ ?_,?_⟩
  · unfold tailWeight; positivity
  · positivity
  · intro X q J hX hq S r f g k hqx ha hf
    exact ⟨sample_interp hQ hM hqx ha hf hA.le hD.le hb he (hd _ (NeZero.pos _)) hn,
      (hn hqx ha hf).2⟩

end TruthMines.Results.SevenQuadratics
