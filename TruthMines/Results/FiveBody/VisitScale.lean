module

public import TruthMines.Results.FiveBody.ImpactCap

/-!
# Verifying the visit hypotheses for all sufficiently large scales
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

lemma visit_path (m : Masses) (U : ℝ) :
    ∀ᶠ k : ℝ in atTop,
      2*(U*k^2000)*(4*m.extent/(m.triple.μ⁻¹*(k^1500/2))) ≤ 3*k^800 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (16*U*m.extent*m.triple.μ)] with k hk he
  have hp := zero_lt_one.trans_le hk
  calc
    _ = 16*U*m.extent*m.triple.μ * k^500 := by
      have := m.triple.μ_pos
      field_simp
      ring
    _ ≤ k * k^500 := mul_le_mul_of_nonneg_right he (by positivity)
    _ = k^501 := (pow_succ' _ _).symm
    _ ≤ k^800 := pow_le_pow_right₀ hk (by decide)
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (by norm_num)

lemma visit_error (m : Masses) (E N : ℝ) (hk' : 4 ≤ K) :
    ∀ᶠ k : ℝ in atTop, let e := E*(88*m.outer.total/(k^800)^3)
                       e*(N*k^2000) ≤ 1 ∧ e ≤ K/k^1500 ∧ e ≤ k^7/2 := by
  let a := E*(88*m.outer.total)
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (a*N),
    eventually_ge_atTop a] with k hk he ha
  have h₁ : 1 ≤ k := by linarith
  have hp : 0 < k := by linarith
  have hh : E*(88*m.outer.total/(k^800)^3) = a/k^2400 := by
    unfold a
    rw [← mul_div_assoc,← pow_mul]
  have hb (m : ℕ) (hm : 1 ≤ m) : k ≤ k^m := by
    simpa using pow_le_pow_right₀ h₁ hm
  dsimp only
  rw [hh]
  refine ⟨?_,?_,?_⟩
  · rw [show a/k^2400*(N*k^2000) = a*N/k^400 by field_simp]
    exact (div_le_one (by positivity)).mpr (he.trans (hb _ (by decide)))
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ k*k^1500 := mul_le_mul_of_nonneg_right ha (by positivity)
      _ = k^1501 := (pow_succ' _ _).symm
      _ ≤ k^2400 := pow_le_pow_right₀ h₁ (by decide)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (by linarith)
  · exact ((div_le_one (by positivity)).mpr (ha.trans (hb _ (by decide)))).trans
      (by linarith only [hk,hb 7 (by decide)])

theorem visit_scale [DecidableEq ι] (hp : Parameters hm A B U) (hn : MatchedCap hm B U G N)
    (hi : ImpactCap hm E G N K) :
    ∀ᶠ k : ℝ in atTop, VisitConstants hm E (k^2000) U (k^800) N K (k^1500) (k^7) := by
  have hd : ∀ᶠ k : ℝ in atTop, ∀ p, 4*(labelMasses M hm p).extent ≤ k :=
    eventually_all.mpr fun _ => eventually_ge_atTop _
  have ht := eventually_all.mpr fun p => visit_path (labelMasses M hm p) U
  have he := eventually_all.mpr fun p => visit_error (labelMasses M hm p) E N hi.fixed
  filter_upwards [eventually_ge_atTop (4:ℝ),hd,ht,he] with k hk hd' ht' he'
  have h₁ : 1 ≤ k := by linarith
  have hp' : 0 < k := by linarith
  have hb (m : ℕ) (hm : 1 ≤ m) : k ≤ k^m := by
    simpa using pow_le_pow_right₀ h₁ hm
  refine ⟨by positivity,hp.speed,hn.positive,hk.trans (hb _ (by decide)),hi.fixed,?_,
    fun p => (hd' p).trans (hb _ (by decide)),hn.relative,hi.energy,hi.impulse,ht',he'⟩
  have hh : 1/(k^2000)^2 ≤ 1 :=
    (div_le_one (by positivity)).mpr (one_le_pow₀ (one_le_pow₀ h₁))
  linarith only [hh,hk,hb 800 (by decide)]

end TruthMines.FiveBody
