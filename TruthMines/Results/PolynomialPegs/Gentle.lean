module

public import TruthMines.Results.PolynomialPegs.Powers
public import TruthMines.Results.PolynomialPegs.Discrete

@[expose] public noncomputable section

namespace TruthMines.PolynomialPegs
open Set Filter Topology
open Real (exp)
variable {p q ρ R T k U μ : ℝ} {f : ℝ → ℝ}
variable {d V H ε : ℝ}

namespace Discrete
variable (D : Discrete p q R)

theorem signs :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ μ in 𝓝[<] (1 : ℝ),
      D.i^D.a + D.a*ε < μ^3 * (p+q*D.i^(D.a+D.b)) ∧
      p+q*(D.j^(D.a+D.b)+(D.a+D.b : ℕ)*ε) < μ^3 * D.j^D.a := by
  let f (z : ℝ) := D.i^D.a + D.a*z
  let g (z : ℝ) := p+q*(D.j^(D.a+D.b)+(D.a+D.b : ℕ)*z)
  have he : ∀ᶠ ε in 𝓝[>] (0:ℝ), f ε < p+q*D.i^(D.a+D.b) :=
    (show Continuous f by unfold f; fun_prop).continuousWithinAt.eventually
      (gt_mem_nhds (by simpa [f] using D.up))
  have he' : ∀ᶠ ε in 𝓝[>] (0:ℝ), g ε < D.j^D.a :=
    (show Continuous g by unfold g; fun_prop).continuousWithinAt.eventually
      (gt_mem_nhds (by simpa [g] using D.down))
  obtain ⟨ε,h1,h2,h3⟩ := (he.and (he'.and self_mem_nhdsWithin)).exists
  exact ⟨ε,h3,(near_one (g := fun z => z^3 * (p+q*D.i^(D.a+D.b))) (by fun_prop)
    (by simpa using h1)).and (near_one (g := fun z => z^3*D.j^D.a) (by fun_prop)
    (by simpa [g] using h2))⟩

theorem compare_clocks (h : Quiet f p q ρ R T k μ U) (g : NearPower p q R ε μ)
    (he : 0 < ε) (hr : 0 < R)
    (h1 : D.i^D.a + D.a*ε < μ^3 * (p+q*D.i^(D.a+D.b)))
    (h2 : p+q*(D.j^(D.a+D.b)+(D.a+D.b : ℕ)*ε) < μ^3 * D.j^D.a)
    (hh : 2*k < H) {X Y : ℝ} (hi : Crossing f U H D.i X) (hj : Crossing f U H D.j Y) :
    Nonempty (Pattern f p q ρ T k μ) := by
  by_contra hn
  have hh' : 0 < H := by linarith [h.width]
  have hi' := D.order.trans D.top
  have hj' := D.pos.trans D.order
  have hl : R ≤ D.i := by
    refine D.long.le.trans ?_
    simpa using pow_le_pow_of_le_one D.pos.le hi'.le
      (show 1 ≤ D.a+D.b by have := D.a_pos; omega)
  have ha : 2*k < D.a*H := by
    have h' : (1:ℝ) ≤ D.a := by exact_mod_cast D.a_pos
    nlinarith
  have hb : 2*k < D.b*H := by
    have h' : (1:ℝ) ≤ D.b := by exact_mod_cast D.b_pos
    nlinarith
  have hm := h.pos
  apply hn
  refine h.test (x := X+D.a*H) (y := Y+D.a*H) ha hb ?_ ?_ ?_
  · rw [add_sub_cancel_right,show X+D.a*H+D.b*H = X+(D.a+D.b : ℕ)*H by push_cast; ring]
    have hu := g.iterate h hn hi hh' hl D.pos hi' he D.a
    have hv := hi.steps D.pos hh' (D.a+D.b) le_rfl
    linarith only [hu,mul_lt_mul_of_pos_right h1 (h.slow.pos X),
      mul_le_mul_of_nonneg_left hv (mul_pos (pow_pos hm 3) h.q_pos).le]
  · rw [add_sub_cancel_right,show Y+D.a*H+D.b*H = Y+(D.a+D.b : ℕ)*H by push_cast; ring]
    have hu := g.iterate h hn hj hh' (hl.trans D.order.le) hj' D.top he (D.a+D.b)
    have hv := hj.steps hj' hh' D.a le_rfl
    linarith only [mul_le_mul_of_nonneg_left hu h.q_pos.le,
      mul_lt_mul_of_pos_right h2 (h.slow.pos Y),mul_le_mul_of_nonneg_left hv (pow_pos hm 3).le]
  · intro t ht
    have ht' : min X Y ≤ t-D.a*H := by
      have hh := ht.1
      rcases le_total X Y with e|e
      · rw [min_eq_left e]
        rw [min_eq_left (by linarith)] at hh
        linarith
      · rw [min_eq_right e]
        rw [min_eq_right (by linarith)] at hh
        linarith
    have hlt : R^2 ≤ D.i^D.a :=
      (show R^2 ≤ R by nlinarith [hl]).trans
        (D.long.le.trans (pow_le_pow_of_le_one D.pos.le hi'.le (Nat.le_add_right _ _)))
    refine ⟨(le_min hi.start hj.start).trans ht',?_⟩
    rw [show f t = f (t-D.a*H + D.a*H) by simp]
    rcases le_total X Y with e|e
    · rw [min_eq_left e] at ht'
      exact (mul_le_mul_of_nonneg_right hlt (h.slow.pos _).le).trans (hi.steps D.pos hh' _ ht')
    · rw [min_eq_right e] at ht'
      have hl' := hlt.trans (pow_le_pow_left₀ D.pos.le D.order.le _)
      exact (mul_le_mul_of_nonneg_right hl' (h.slow.pos _).le).trans (hj.steps hj' hh' _ ht')

end Discrete

end TruthMines.PolynomialPegs
