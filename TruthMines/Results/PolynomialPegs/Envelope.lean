module

public import TruthMines.Results.PolynomialPegs.Phase
public import TruthMines.Results.PolynomialPegs.Flatness

@[expose] public noncomputable section

namespace TruthMines.PolynomialPegs
open Set Filter Topology
variable {r θ : ℝ → ℝ} {M μ : ℝ}

/-- The maximum squared radius on the tail is a continuous decreasing
reference. Locally it suffices to take the maximum on a compact window. -/
theorem envelope (hu : 0 < μ) (hu' : μ < 1) (hr : Continuous r) (ht : Continuous θ)
    (hp : ∀ t ≥ 0, 0 < r t) (hz : Tendsto r atTop (𝓝 0))
    (hne : ¬∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ᶠ t in atTop, r t ≤ C * Real.exp (-a*t))
    (hθ : ∀ s ≥ 0, ∀ t ≥ 0, r t ≤ 2*r s → r s ≤ 2*r t →
      |(θ t-t) - (θ s-s)| ≤ M)
    (hd : ∀ s ≥ 0, ∀ t ≥ s+M, μ * r t ^ 2 ≤ r s ^ 2) : ∃ f, Winding r θ f M μ := by
  have hm : 0 ≤ M := by
    have h := hp 0 le_rfl
    exact (abs_nonneg _).trans (hθ 0 le_rfl 0 le_rfl (by linarith) (by linarith))
  let a (t : ℝ) := r t ^ 2
  have ca : Continuous a := hr.pow 2
  have za : Tendsto a atTop (𝓝 0) := by simpa [a] using hz.pow 2
  let f (t : ℝ) := sSup (a '' Ici (max t 0))
  have hg (t : ℝ) : IsGreatest (a '' Ici (max t 0)) (f t) := by
    obtain ⟨v,hv,_,he⟩ := positive_peak ca za (le_refl (max t 0))
      (pow_pos (hp _ (le_max_right t 0)) 2)
    have h : IsGreatest (a '' Ici (max t 0)) (a v) := by
      refine ⟨⟨v,hv,rfl⟩,?_⟩
      rintro _ ⟨x,hx,rfl⟩
      exact he x hx
    rwa [show f t = a v from h.csSup_eq]
  have hmax (t : ℝ) : ∃ x ≥ max t 0, f t = r x ^ 2 := by
    obtain ⟨x,hx,he⟩ := (hg t).1
    exact ⟨x,hx,he.symm⟩
  have hub (t x : ℝ) (hx : max t 0 ≤ x) : r x ^ 2 ≤ f t :=
    (hg t).2 ⟨x,hx,rfl⟩
  have hc : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    let u := max t 0 + 1
    have hu : 0 < u := by unfold u; linarith [le_max_right t 0]
    obtain ⟨b,hb'⟩ := eventually_atTop.1 (za.eventually (gt_mem_nhds (pow_pos (hp u hu.le) 2)))
    let g (s x : ℝ) := a (max s 0 + x)
    have cg : Continuous (fun s => sSup (g s '' Icc 0 b)) :=
      isCompact_Icc.continuous_sSup (f := g) (by unfold g; fun_prop)
    apply cg.continuousAt.congr
    filter_upwards [gt_mem_nhds (show t < u by unfold u; linarith [le_max_left t 0])] with s hs
    have hsu := max_le (show s ≤ u from le_of_lt hs) hu.le
    obtain ⟨v,hv,he⟩ := hmax s
    have hvb : v ≤ b := by
      by_contra! hbad
      exact (hb' v hbad.le).not_ge ((hub s _ hsu).trans_eq he)
    apply IsGreatest.csSup_eq
    refine ⟨⟨v-max s 0,⟨by linarith, by linarith [le_max_right s 0]⟩,?_⟩,?_⟩
    · simp [g,a,he]
    · rintro _ ⟨x,hx,rfl⟩
      exact hub s _ (le_add_of_nonneg_right hx.1)
  have hfp (t : ℝ) : 0 < f t :=
    lt_of_lt_of_le (pow_pos (hp _ (le_max_right t 0)) 2) (hub t _ le_rfl)
  have hfa : Antitone f := by
    intro x y hxy
    obtain ⟨v,hv,he⟩ := hmax y
    rw [he]
    exact hub x _ ((max_le_max hxy le_rfl).trans hv)
  have hfz : Tendsto f atTop (𝓝 0) := by
    have hlim : Tendsto (fun t => r t ^ 2) atTop (𝓝 0) := by simpa using hz.pow 2
    refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall (fun t => hb.trans (hfp _)),?_⟩
    intro b hb
    obtain ⟨T,hT⟩ := eventually_atTop.1 ((tendsto_order.mp hlim).2 b hb)
    filter_upwards [eventually_ge_atTop T] with t ht'
    obtain ⟨v,hv,he⟩ := hmax t
    rw [he]
    exact hT v (ht'.trans ((le_max_left t 0).trans hv))
  have hs (t : ℝ) (h : 0 ≤ t) := hub t t (max_le le_rfl h)
  refine ⟨f,⟨hc,hfp,hfa,hfz,flat_of_no_exp hfp hfa hs hne⟩,hm,hu,hu',hr,ht,hp,?_,hθ⟩
  intro t h
  obtain ⟨v,hv,he⟩ := hmax (t+M)
  rw [he]
  exact ⟨hd _ h _ ((le_max_left _ _).trans hv), (hs _ h).trans (hfa (sub_le_self t hm))⟩

end TruthMines.PolynomialPegs
