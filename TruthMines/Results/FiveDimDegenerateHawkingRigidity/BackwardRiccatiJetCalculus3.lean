/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.BackwardRiccatiSwitch3

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped Interval NNReal ContDiff Topology Asymptotics

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

namespace BackwardRiccati

namespace JetBound

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {U : ℕ→Set E} {f g : ℕ→E→F} {w : ℕ→ℝ}

theorem neg_up_to {k : ℕ} (hf : JetBoundUpTo U f w k) :
    JetBoundUpTo U (fun n x => -f n x) w k := by
  obtain ⟨B,P,hB,hP,h⟩ := hf
  refine ⟨B,P,hB,hP,?_⟩
  intro n z hz j hj
  change ‖iteratedFDeriv ℝ j (-f n) z‖≤_
  rw [iteratedFDeriv_neg_apply,norm_neg]
  exact h n z hz j hj

theorem neg (hf : JetBound U f w) : JetBound U (fun n x => -f n x) w :=
  fun k => neg_up_to (hf k)

theorem const_family (p : ℕ→F) (B P : ℝ) (hB : 1≤B) (hP : 1≤P)
    (hw : ∀ n, 0≤w n) (hb : ∀ n, ‖p n‖≤B*P^n*w n) :
    JetBound U (fun n (_ : E) => p n) w := by
  intro k
  refine ⟨B,P,hB,hP,?_⟩
  intro n z hz j hj
  by_cases h : j=0
  · subst j
    simpa only [norm_iteratedFDeriv_zero] using hb n
  · rw [iteratedFDeriv_const_of_ne h]
    simp only [Pi.zero_apply,norm_zero]
    positivity [hw n]

theorem comp {V : ℕ→Set F} {g : ℕ→F→G} {f : ℕ→E→F}
    (hg : JetBound V g w) (hf : JetBound U f (fun _ => 1))
    (hU : ∀ n, IsOpen (U n)) (hV : ∀ n, IsOpen (V n))
    (hsf : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (f n) (U n))
    (hsg : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (g n) (V n))
    (hmaps : ∀ n, MapsTo (f n) (U n) (V n)) (hw : ∀ n, 0≤w n) :
    JetBound U (fun n x => g n (f n x)) w := by
  intro k
  obtain ⟨B,P,hB,hP,hgB⟩ := hg k
  obtain ⟨C,Q,hC,hQ,hfB⟩ := hf k
  refine ⟨(k.factorial:ℝ)*B*C^k,P*Q^k,?_,one_le_mul_of_one_le_of_one_le hP (one_le_pow₀ hQ),?_⟩
  · exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos k) hB)
      (one_le_pow₀ hC)
  intro n z hz j hj
  let D := C*Q^n
  have hD : 1≤D := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hQ)
  have hsf' := (hsf n).contDiffAt ((hU n).mem_nhds hz)
  have hsg' := (hsg n).contDiffAt ((hV n).mem_nhds (hmaps n hz))
  have hcomp := norm_iteratedFDerivWithin_comp_le (hsg n) (hsf n) (n := j) (by simp)
    (hV n).uniqueDiffOn (hU n).uniqueDiffOn (hmaps n) hz
    (C := B*P^n*w n) (D := D)
    (fun i hi => by
      rw [iteratedFDerivWithin_eq_iteratedFDeriv (hV n).uniqueDiffOn (hsg'.of_le (by simp)) (hmaps n hz)]
      exact hgB n _ (hmaps n hz) i (hi.trans hj))
    (fun i hi hi' => by
      rw [iteratedFDerivWithin_eq_iteratedFDeriv (hU n).uniqueDiffOn (hsf'.of_le (by simp)) hz]
      exact (by simpa [D] using hfB n z hz i (hi'.trans hj) : _≤D).trans
        (by simpa only [pow_one] using pow_le_pow_right₀ hD hi))
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (hU n).uniqueDiffOn
    ((hsg'.comp z hsf').of_le (by simp)) hz] at hcomp
  change ‖iteratedFDeriv ℝ j (g n ∘ f n) z‖≤_
  refine hcomp.trans ?_
  have hfac : (j.factorial:ℝ)≤(k.factorial:ℝ) := by exact_mod_cast Nat.factorial_le hj
  have hpow := pow_le_pow_right₀ hD hj
  have hB0 : 0≤B*P^n*w n := by positivity [hw n]
  calc
    _ ≤ (k.factorial:ℝ)*(B*P^n*w n)*D^k :=
      mul_le_mul (mul_le_mul_of_nonneg_right hfac hB0) hpow (by positivity) (by positivity)
    _ = _ := by
      have hpowEq : (Q^n)^k=(Q^k)^n := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
      dsimp [D]
      rw [mul_pow,mul_pow,hpowEq]
      ring

theorem fixed_on_compact {K : Set E} (hK : IsCompact K) (_hU : ∀ n, IsOpen (U n))
    (hsub : ∀ n, U n⊆K) (f₀ : E→F)
    (hf : ∀ x∈K, ContDiffAt ℝ (⊤ : ℕ∞) f₀ x) :
    JetBound U (fun _ => f₀) (fun _ => 1) := by
  intro k
  have hbound (j : ℕ) : ∃ B≥0, ∀ x∈K, ‖iteratedFDeriv ℝ j f₀ x‖≤B := by
    by_cases hne : K.Nonempty
    · have hc : ContinuousOn (fun x => ‖iteratedFDeriv ℝ j f₀ x‖) K := fun x hx =>
        ((hf x hx).iteratedFDeriv_right (i := j) (m := 0) (by simp)).continuousAt.norm.continuousWithinAt
      obtain ⟨x,hx,hmax⟩ := hK.exists_isMaxOn hne hc
      exact ⟨‖iteratedFDeriv ℝ j f₀ x‖,norm_nonneg _,fun y hy => hmax hy⟩
    · exact ⟨0,le_rfl,fun x hx => False.elim (hne ⟨x,hx⟩)⟩
  choose B hB hB' using hbound
  let S := 1+∑ j∈Finset.range (k+1), B j
  have hS : 1≤S := by
    dsimp [S]
    have := Finset.sum_nonneg (fun j (_ : j∈Finset.range (k+1)) => hB j)
    linarith
  refine ⟨S,1,hS,le_rfl,?_⟩
  intro n z hz j hj
  simp only [one_pow,mul_one]
  exact (hB' j z (hsub n hz)).trans ((Finset.single_le_sum (fun i _ => hB i)
    (Finset.mem_range.mpr (by omega : j<k+1))).trans (by dsimp [S]; linarith))

theorem extend_order {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {U : ℕ→Set ℝ} {f g : ℕ→ℝ→A} {k : ℕ} {w : ℕ→ℝ}
    (hU : ∀ n, IsOpen (U n)) (hD : ∀ n x, x∈U n → deriv (f n) x=g n x)
    (hf : JetBoundUpTo U f w k) (hg : JetBoundUpTo U g w k) (hw : ∀ n, 0≤w n) :
    JetBoundUpTo U f w (k+1) := by
  obtain ⟨B,P,hB,hP,hfB⟩ := hf
  obtain ⟨C,Q,hC,hQ,hgB⟩ := hg
  refine ⟨B+C,max P Q,by linarith,hP.trans (le_max_left _ _),?_⟩
  intro n z hz j hj
  by_cases h : j≤k
  · have hp := pow_le_pow_left₀ (show 0≤P by linarith) (le_max_left P Q) n
    exact (hfB n z hz j h).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (by linarith) hp (by positivity) (by linarith)) (hw n))
  · have hJ : j=k+1 := by omega
    subst j
    have heq : deriv (f n)=ᶠ[𝓝 z] g n := by
      filter_upwards [(hU n).mem_nhds hz] with x hx
      exact hD n x hx
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_succ',
      heq.iteratedDeriv_eq,← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have hq := pow_le_pow_left₀ (show 0≤Q by linarith) (le_max_right P Q) n
    exact (hgB n z hz k le_rfl).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (by linarith) hq (by positivity) (by linarith)) (hw n))

/-- All-order mode bounds from the genuine first-order linear ODE.
The weight is retained at every derivative order, so a small amplitude
or small relative mode stays small after differentiation. -/
theorem linear_ode {U : ℕ→Set ℝ} {f g : ℕ→ℝ→ℂ} {w : ℕ→ℝ}
    (hU : ∀ n, IsOpen (U n))
    (hsf : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (f n) (U n))
    (hsg : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (g n) (U n))
    (hD : ∀ n x, x∈U n → deriv (f n) x=f n x*g n x)
    (hf : JetBoundUpTo U f w 0) (hg : JetBound U g (fun _ => 1)) (hw : ∀ n, 0≤w n) :
    JetBound U f w := by
  intro k
  induction k with
  | zero => exact hf
  | succ k ih =>
    apply extend_order hU hD ih _ hw
    simpa only [mul_one] using mul_up_to ih (hg k) hU hsf hsg hw (fun _ => zero_le_one)

/-- The logarithmic derivative is governed by the native polynomial
Riccati equation. Polynomial symbol growth bootstraps to all orders. -/
theorem quadratic_ode {U : ℕ→Set ℝ} {f c q : ℕ→ℝ→ℂ}
    (hU : ∀ n, IsOpen (U n))
    (hsf : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (f n) (U n))
    (hsc : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (c n) (U n))
    (hsq : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (q n) (U n))
    (hD : ∀ n x, x∈U n → deriv (f n) x= -(f n x*f n x)-(c n x*f n x)+q n x)
    (hf : JetBoundUpTo U f (fun _ => 1) 0)
    (hc : JetBound U c (fun _ => 1)) (hq : JetBound U q (fun _ => 1)) :
    JetBound U f (fun _ => 1) := by
  intro k
  induction k with
  | zero => exact hf
  | succ k ih =>
    apply extend_order hU hD ih _ (fun _ => zero_le_one)
    have hff : JetBoundUpTo U (fun n x => f n x*f n x) (fun _ => 1) k := by
      simpa only [one_mul] using mul_up_to ih ih hU hsf hsf (fun _ => zero_le_one) (fun _ => zero_le_one)
    have hcf : JetBoundUpTo U (fun n x => c n x*f n x) (fun _ => 1) k := by
      simpa only [one_mul] using mul_up_to (hc k) ih hU hsc hsf (fun _ => zero_le_one) (fun _ => zero_le_one)
    have h1 := add_up_to (neg_up_to hff) (neg_up_to hcf) hU
      (fun n => ((hsf n).mul (hsf n)).neg) (fun n => ((hsc n).mul (hsf n)).neg) (fun _ => zero_le_one)
    exact add_up_to h1 (hq k) hU
      (fun n => (((hsf n).mul (hsf n)).neg).add (((hsc n).mul (hsf n)).neg)) hsq (fun _ => zero_le_one)

end JetBound

end BackwardRiccati

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
