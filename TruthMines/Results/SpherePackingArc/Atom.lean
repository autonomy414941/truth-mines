module

public import TruthMines.Results.SpherePackingArc.PengWu.Low
public import TruthMines.Results.SpherePackingArc.Uniform

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open SpherePackingPW

namespace SpherePackingArc

/- Integrating the positive part below the cutoff and paying the absolute
tail gives an upper bound on the contribution from the atom at zero. -/
private lemma atom_cost {ν : Measure ℝ} {K : ℝ → ℝ}
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) (hi : Integrable K ν)
    {t : ℝ} (ht : 0 < t) (hpos : ∀ x ∈ Icc 0 t, 0 < K x) :
    ν.real {0} * K 0 ≤ |∫ x, K x ∂ν| + ∫ x in Ici t, |K x| ∂ν := by
  have hs : ν.real {0} * K 0 = ∫ x, ({0} : Set ℝ).indicator K x ∂ν := by
    rw [integral_indicator (measurableSet_singleton _)]
    have hc : ∫ x in ({0} : Set ℝ), K x ∂ν = ∫ _ in ({0} : Set ℝ), K 0 ∂ν :=
      setIntegral_congr_fun (measurableSet_singleton _) fun x hx =>
        congrArg K (mem_singleton_iff.mp hx)
    rw [hc, setIntegral_const, smul_eq_mul]
  rw [hs, ← integral_indicator measurableSet_Ici]
  refine le_trans ?_ (add_le_add_left (le_abs_self _) _)
  rw [← integral_add hi (hi.abs.indicator measurableSet_Ici)]
  refine integral_mono_ae (hi.indicator (measurableSet_singleton _))
    (hi.add (hi.abs.indicator measurableSet_Ici)) ?_
  filter_upwards [hν] with x hx
  by_cases h : x = 0
  · subst x
    simp [not_le.mpr ht]
  rw [indicator_of_notMem (show x ∉ ({0} : Set ℝ) from h)]
  rcases le_or_gt t x with he|he
  · rw [indicator_of_mem (mem_Ici.mpr he)]
    linarith [neg_le_abs (K x)]
  · rw [indicator_of_notMem (show x ∉ Ici t from not_le.mpr he), add_zero]
    exact (hpos x ⟨hx, he.le⟩).le

private lemma pay_atom {m ε A L : ℝ} (hA : 0 ≤ A)
    (hε : 0 < ε) (hm : 4 / (tauTilt * ε^2) ≤ m)
    (hL : Real.exp (-(m * (1/2 + tauTilt/2) * ε^2)) ≤ L)
    (h : A * L ≤ 2 * Real.exp (-(m * (1/2+2*tauTilt) * ε^2))) :
    A ≤ Real.exp (-(m*(tauTilt * ε^2))) := by
  have hex : 2 ≤ Real.exp (m * (tauTilt/2) * ε^2) := by
    linarith [(div_le_iff₀ (mul_pos tauTilt_pos (sq_pos_of_pos hε))).mp hm,
      Real.add_one_le_exp (m * (tauTilt/2) * ε^2)]
  apply le_of_mul_le_mul_right _ (Real.exp_pos (-(m * (1/2 + tauTilt/2) * ε^2)))
  refine (mul_le_mul_of_nonneg_left hL hA).trans (h.trans ?_)
  refine (mul_le_mul_of_nonneg_right hex (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- The positive zero-frequency mass decays exponentially whenever the
normalized pair has cancellation on the fixed high arc. -/
theorem atom_small {η b : ℝ} (hη : 0 < η) (hb : 0 < b) :
    ∃ c δ M : ℝ, 0 < c ∧ 0 < δ ∧
      ∀ {m q : ℝ} (P : NormalizedCrossingPair m q), M ≤ m → |q-pCrit| ≤ δ →
        (∀ ε : ℝ, 0 < ε → ε ≤ b → ∀ y ∈ highArc,
          a_eps ε y ^ m *
            ‖laplaceComplex m P.μ (Z (((1 + ε : ℝ) : ℂ) - (y : ℂ) * Complex.I))‖ ≤
              Real.exp (-(m * η))) →
        P.ν.real {0} ≤ Real.exp (-(m*c)) := by
  obtain ⟨e₁,h₁,em,hprim⟩ := general_primal_bound hη
  obtain ⟨e₂,h₂,_,hhigh⟩ := tilted_high_energy_bound
  obtain ⟨e₃,h₃,_,hlow⟩ := tilted_low_energy_pos
  obtain ⟨e₄,h₄,_,hzero⟩ := tilted_zero_lower
  let R := 1/2 + 2*tauTilt
  have hR : 0 < R := by unfold R; linarith [tauTilt_pos]
  let u := kappaTilt/(2*R)
  let v := (pCrit/2)^(4/3:ℝ)
  have hu : 0 < u := div_pos kappaTilt_pos (by positivity)
  have hv : 0 < v := Real.rpow_pos_of_pos (half_pos pCrit_pos) _
  let ε := min e₁ (min e₂ (min e₃ (min e₄ (min b (min u v)))))
  have he : 0 < ε := by simp only [ε,lt_min_iff]; exact ⟨h₁,h₂,h₃,h₄,hb,hu,hv⟩
  have hbounds : ε ≤ e₁ ∧ ε ≤ e₂ ∧ ε ≤ e₃ ∧ ε ≤ e₄ ∧ ε ≤ b ∧ ε ≤ u ∧ ε ≤ v := by
    simpa only [le_min_iff] using (show ε ≤ min e₁ (min e₂ (min e₃ (min e₄ (min b (min u v))))) from le_rfl)
  obtain ⟨he₁,he₂,he₃,he₄,heb,heu,hev⟩ := hbounds
  have ht := (half_pos pCrit_pos).trans_le (xCutoff_ge_half_pCrit he.le hev)
  have hd : R*ε^2 ≤ kappaTilt*ε/2 := by
    have hl := (le_div_iff₀ (show 0 < 2*R by positivity)).mp heu
    linarith [mul_le_mul_of_nonneg_left hl he.le]
  obtain ⟨δ,M₁,hδ,_,hp⟩ := hprim ε he he₁
  obtain ⟨M₂,_,hh⟩ := hhigh ε he he₂
  obtain ⟨M₃,_,hl⟩ := hlow ε he he₃
  obtain ⟨M₄,_,hz⟩ := hzero ε he he₄
  refine ⟨tauTilt*ε^2,δ,max M₁ (max M₂ (max M₃ (max M₄ (4/(tauTilt*ε^2))))),
    mul_pos tauTilt_pos (sq_pos_of_pos he), hδ, ?_⟩
  intro m q P hm hq ha
  simp only [max_le_iff] at hm
  obtain ⟨hm₁,hm₂,hm₃,hm₄,hm₅⟩ := hm
  have hi := (P.tilted_crossing_bound he.le (he₁.trans em)).1
  have hcost := atom_cost P.toCrossingPair.ae_nonneg_ν hi ht (hl m hm₃)
  have htail : Real.exp (-(kappaTilt * ε * m / 2)) ≤
      Real.exp (-(m * (1/2+2*tauTilt) * ε^2)) := by
    apply Real.exp_le_exp.mpr
    unfold R at hd
    linarith [mul_le_mul_of_nonneg_left hd P.hm.le]
  apply pay_atom measureReal_nonneg he hm₅ (hz m hm₄)
  rw [two_mul]
  exact hcost.trans (add_le_add (hp P hm₁ hq (ha ε he heb)) ((hh P hm₂).trans htail))

end SpherePackingArc
