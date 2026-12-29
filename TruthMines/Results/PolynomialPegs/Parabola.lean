module

public import TruthMines.Results.PolynomialPegs.Pattern

@[expose] public noncomputable section

namespace TruthMines.PolynomialPegs
open Set Filter Topology
open Real (exp)
variable {p q ρ R T k U μ : ℝ} {f : ℝ → ℝ}

variable {ε c : ℝ}

/-- The concave test function detects excess of a translated level over a
homothety. The strictly positive Jensen gap pays for a bias in the mean. -/
def cap (c ε v : ℝ) := c*v + ε*v*(1-v)

theorem cap_identity (hs : p+q=1) (c ε v h d : ℝ) :
    p * cap c ε (v+q*h+d) + q * cap c ε (v-p*h+d) - cap c ε v =
      (c+ε)*d - ε*d*(2*v+d) - ε*p*q*h^2 := by
  rw [show q = 1-p by linarith]
  unfold cap
  ring

theorem cap_test (hp : 0 < p) (hq : 0 < q) (hs : p+q=1) (hR : R < 1)
    (he : 0 < ε) :
    ∀ᶠ μ in 𝓝[<] (1 : ℝ), ∀ v c : ℝ, ε/2 ≤ v → v ≤ 1 - ε/2 → c ≤ 1 →
      ∃ x z : ℝ, 0 < z ∧ x ≤ 1 ∧ v < μ*x ∧ z < μ*v ∧ R*x ≤ z ∧
        v < μ^3 * (p*x + q*z) ∧
        p * cap c ε x + q * cap c ε z < cap c ε v - (1-μ^3) := by
  obtain ⟨h,hh,hl,hr⟩ : ∃ h : ℝ, 0 < h ∧ 4*h < ε ∧ h < (1-R)*(ε/2) := by
    obtain ⟨h,he1,he2⟩ := exists_between (lt_min (show 0 < ε/4 by positivity)
      (mul_pos (sub_pos.mpr hR) (half_pos he)))
    exact ⟨h,he1,by linarith [lt_min_iff.mp he2 |>.1],(lt_min_iff.mp he2).2⟩
  have hg := mul_pos (mul_pos (mul_pos he hp) hq) (pow_pos hh 2)
  obtain ⟨d,hd,h1,h2⟩ : ∃ d : ℝ, 0 < d ∧ d < p*h/2 ∧ (1+ε)*d < ε*p*q*h^2 := by
    obtain ⟨d,hd,hu⟩ := exists_between (lt_min (half_pos (mul_pos hp hh))
      (div_pos hg (show 0 < 1+ε by positivity)))
    exact ⟨d,hd,(lt_min_iff.mp hu).1,by
      rw [mul_comm]; exact (lt_div_iff₀ (by positivity)).mp (lt_min_iff.mp hu).2⟩
  filter_upwards [below_one, near_one (g := fun x => x-1) (by fun_prop)
    (show -(q*h) < 1-1 by linarith [mul_pos hq hh]), near_one (g := fun x => x-1) (by fun_prop)
    (show d-p*h < 1-1 by linarith [mul_pos hp hh]), near_one (g := fun x => x^3-1) (by fun_prop)
    (show -d < (1:ℝ)^3-1 by linarith), near_one (g := fun x => x^3-1) (by fun_prop)
    (show (1+ε)*d - ε*p*q*h^2 < (1:ℝ)^3-1 by linarith)] with μ hu hq' hp' hm hd'
  intro v c hv hv' hc
  let x := v+q*h+d
  let z := v-p*h+d
  have hx : x ≤ 1 := by unfold x; nlinarith
  have hz : 0 < z := by unfold z; nlinarith
  have hmean : p*x+q*z = v+d := by unfold x z; linear_combination (v+d)*hs
  have hμ : 0 < 1-μ^3 := sub_pos.mpr (pow_lt_one₀ hu.1.le hu.2 (by decide))
  refine ⟨x,z,hz,hx,?_,?_,?_,?_,?_⟩
  · have := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hu.2.le)
    unfold x at *
    linarith
  · unfold z
    nlinarith [mul_le_mul_of_nonneg_left (show v ≤ 1 by linarith) (sub_nonneg.mpr hu.2.le)]
  · have hxx : ε/2 ≤ x := by unfold x; nlinarith
    have := mul_le_mul_of_nonneg_left hxx (sub_nonneg.mpr hR.le)
    have hdiff : x-z = h := by unfold x z; linear_combination h*hs
    linarith
  · rw [hmean]
    have hvd : v+d ≤ 1 := by unfold x at hx; nlinarith
    linarith [mul_le_mul_of_nonneg_left hvd hμ.le]
  · have ht := cap_identity hs c ε v h d
    unfold x z
    linarith only [ht, hd', mul_le_mul_of_nonneg_right hc hd.le,
      mul_nonneg (mul_pos he hd).le (show 0 ≤ 2*v+d by linarith)]

end TruthMines.PolynomialPegs
