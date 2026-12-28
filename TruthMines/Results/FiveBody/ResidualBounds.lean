module

public import TruthMines.Results.FiveBody.ImmediateCharge

/-!
# Size and spin after removing the direct cells
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open PhaseChange

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {t T A B U E C F K v k : ℝ}

variable {N G D : ℝ} {i j : ι}

variable {X : System} {m : Masses}

lemma System.rotation_le (X : System) (m : Masses) (t : ℝ) :
    ‖X.rotation m t‖ ≤ ‖X.x.q t‖ * ‖X.innerMomentum m t‖ +
      ‖(X.y m).q t‖ * ‖X.momentum m t‖ :=
  (norm_add_le _ _).trans (add_le_add (norm_spin_le _ _) (norm_spin_le _ _))

namespace Residual

variable (hr : Residual X m U k t) (h : Large F k) (hn : N ≤ F)
    (hx : Core X m t (N/(k^2000)^2) (N/k^2000))
include hr h hx

include hn in
lemma interior (hm : m.pair.μ + m.triple.μ ≤ F) : HitsInterior X m (k^800) t := by
  have hk := h.kpos
  have hb : ‖X.x.q t‖ ≤ 1/k := by
    refine hx.length.trans ?_
    have he := (h.power (by decide : 2 ≤ 2000*2))
    rw [div_le_div_iff₀ (by positivity) hk,one_mul,← pow_mul]
    exact (mul_le_mul_of_nonneg_right (hn.trans h.le) hk.le).trans ((sq k).symm.le.trans he)
  have hy : ‖(X.y m).q t‖ ≤ 1/k :=
    hr.small.le.trans (one_div_le_one_div_of_le hk (by simpa using h.power (by decide : 1 ≤ 1996)))
  refine ⟨le_of_sq_le_sq ?_ zero_le_one,hr.isolated⟩
  rw [System.square_size,System.sizeSq,one_pow]
  have ha := m.pair.μ_pos
  have hc := m.triple.μ_pos
  calc
    _ ≤ m.pair.μ*(1/k)^2 + m.triple.μ*(1/k)^2 := by gcongr
    _ = (m.pair.μ + m.triple.μ) / k^2 := by ring
    _ ≤ 1 := (div_le_one (by positivity)).mpr
      (hm.trans (h.le.trans (by simpa using h.power (by decide : 1 ≤ 2))))

include hn in
lemma wide (hp : ‖X.momentum m t‖ ≤ N*k^2000) :
    ‖X.rotation m t‖ ≤ k^7/2 := by
  have hk := h.kpos
  have h₁ : N/k^2000 ≤ 1 := (div_le_one (by positivity)).mpr (hn.trans (h.at_least (by decide)))
  have h₂ : ‖(X.y m).q t‖*‖X.momentum m t‖ ≤ k^5 := by
    have hh := hr.small
    calc
      _ ≤ 1/k^1996 * (k*k^2000) := mul_le_mul hh.le
        (hp.trans (mul_le_mul_of_nonneg_right (hn.trans h.le) (by positivity))) (norm_nonneg _)
        (by positivity)
      _ = k^5 := by field_simp
  apply (X.rotation_le m t).trans
  have he : 4*k^5 ≤ k^7 := by
    rw [show k^7 = k^2*k^5 from pow_add k 2 5]
    exact mul_le_mul_of_nonneg_right ((show (4:ℝ) ≤ 2^2 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) h.two 2)) (by positivity)
  linarith only [hx.product,h₁,h₂,he,one_le_pow₀ (n := 5) h.base]

lemma slow_spin (hn' : 0 ≤ N) (hk' : N+1 ≤ K) (hw : 1+‖X.momentum m t‖ < k^1500) :
    ‖X.rotation m t‖ ≤ K/k^1500 := by
  have hk := h.kpos
  have he : ‖(X.y m).q t‖ * ‖X.momentum m t‖ ≤ 1/k^1500 := by
    have hp : ‖X.momentum m t‖ ≤ k^1500 := by linarith
    calc
      _ ≤ 1/k^3000 * k^1500 :=
        mul_le_mul (hr.slow hw).le hp (norm_nonneg _) (by positivity)
      _ = _ := by field_simp
  apply (X.rotation_le m t).trans
  refine (add_le_add (hx.product.trans (div_le_div_of_nonneg_left hn'
    (pow_pos hk 1500) (h.power (by decide)))) he).trans ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right hk' (by positivity)

end Residual
end TruthMines.FiveBody
