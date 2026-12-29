module

public import TruthMines.Results.PolynomialPegs.Parabola

@[expose] public noncomputable section

namespace TruthMines.PolynomialPegs
open Set Filter Topology
open Real (exp)
variable {p q ρ R T k U μ : ℝ} {f : ℝ → ℝ}

variable {A B : ℝ → ℝ} {ε : ℝ}

theorem positive_peak (h : Continuous f) (hz : Tendsto f atTop (𝓝 0)) {t : ℝ}
    (ht : U ≤ t) (hp : 0 < f t) : ∃ v ≥ U, f t ≤ f v ∧ ∀ x ≥ U, f x ≤ f v := by
  obtain ⟨w, hw⟩ := eventually_atTop.1 (hz.eventually (gt_mem_nhds hp))
  obtain ⟨v,hv,he⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (ht.trans (le_max_left t w))) h.continuousOn
  have hh : f t ≤ f v := he (show t ∈ Icc U (max t w) from ⟨ht,le_max_left _ _⟩)
  refine ⟨v,hv.1,hh,fun x hx => ?_⟩
  rcases le_total x w with hl|hl
  · exact he (show x ∈ Icc U (max t w) from ⟨hx,hl.trans (le_max_right _ _)⟩)
  · exact (hw x hl).le.trans hh

/-- If all large strict weighted comparisons survive translation, translated
levels stay uniformly below the chord through the origin and top level, up
to arbitrarily small error. The inverse level map need not be continuous. -/
theorem level_transfer (hp : 0 < p) (hq : 0 < q) (hs : p+q=1) (hR : R < 1)
    (he : 0 < ε) :
    ∀ᶠ μ in 𝓝[<] (1 : ℝ), ∀ (A B : ℝ → ℝ) (U : ℝ), Continuous A → Continuous B →
      Tendsto A atTop (𝓝 0) → Tendsto B atTop (𝓝 0) → A U = 1 →
      (∀ t ≥ U, 0 < B t ∧ B t ≤ A t ∧ A t ≤ 1 ∧ B t ≤ B U) →
      (∀ x y z : ℝ, U ≤ x → U ≤ y → U ≤ z →
        A y < μ*A x → A z < μ*A y → R*A x ≤ A z →
        A y < μ^3 * (p*A x + q*A z) → μ^3 * B y ≤ p*B x + q*B z) →
      ∀ t ≥ U, B t ≤ B U * A t + ε := by
  filter_upwards [below_one,cap_test hp hq hs hR he] with μ hu htest
  intro A B U cA cB hzA hzB h1 hb hno t ht
  have hc : B U ≤ 1 := (hb U le_rfl).2.1.trans_eq h1
  let D (x : ℝ) := B x - cap (B U) ε (A x)
  have he' (x : ℝ) (hx : U ≤ x) : D x ≤ B x - B U * A x := by
    obtain ⟨h0,h2,h3,_⟩ := hb x hx
    unfold D cap
    linarith [mul_nonneg (mul_pos he (h0.trans_le h2)).le (sub_nonneg.mpr h3)]
  by_contra! h
  have hv : ε/2 < D t := by
    unfold D cap
    linarith [mul_nonneg he.le (sq_nonneg (A t - 1/2))]
  have cl : Continuous D := by unfold D cap; fun_prop
  have hz : Tendsto D atTop (𝓝 0) := by
    simpa [D,cap] using hzB.sub ((hzA.const_mul (B U)).add
      ((hzA.const_mul ε).mul (hzA.const_sub 1)))
  obtain ⟨v,hv',hle,hmax⟩ := positive_peak cl hz ht ((half_pos he).trans hv)
  obtain ⟨h0,h2,h3,h4⟩ := hb v hv'
  have hvv := hv.trans_le (hle.trans (he' _ hv'))
  have hlo : ε/2 ≤ A v := by nlinarith [(hb U le_rfl).1]
  have hhi : A v ≤ 1-ε/2 := by nlinarith
  obtain ⟨a,b,ha,hb',hav,hbv,hab,havg,hgap⟩ := htest _ _ hlo hhi hc
  have fill (c : ℝ) (hc' : 0 < c) (hu' : c ≤ 1) : ∃ x ≥ U, A x = c := by
    obtain ⟨z,hl,hz'⟩ := ((eventually_ge_atTop U).and (hzA.eventually (gt_mem_nhds hc'))).exists
    obtain ⟨x,hx,hx'⟩ := intermediate_value_Icc' hl cA.continuousOn
      (show c ∈ Icc (A z) (A U) from ⟨le_of_lt hz',h1 ▸ hu'⟩)
    exact ⟨x,hx.1,hx'⟩
  obtain ⟨x,hx,rfl⟩ := fill a (pos_of_mul_pos_right (lt_trans (h0.trans_le h2) hav) hu.1.le) hb'
  obtain ⟨z,hz',rfl⟩ := fill b ha (by nlinarith [hu.2])
  have hh := hno x v z hx hv' hz' hav hbv hab havg
  have hm := add_le_add (mul_le_mul_of_nonneg_left (hmax _ hx) hp.le)
    (mul_le_mul_of_nonneg_left (hmax _ hz') hq.le)
  rw [← add_mul, hs, one_mul] at hm
  unfold D at hm
  have hl := mul_nonneg (sub_nonneg.mpr (pow_lt_one₀ hu.1.le hu.2 (by decide : 3 ≠ 0)).le)
    (sub_nonneg.mpr (h2.trans h3))
  linarith only [hh,hm,hgap,hl]

end TruthMines.PolynomialPegs
