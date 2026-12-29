module

public import TruthMines.Results.PolynomialPegs.Rescale
public import TruthMines.Results.PolynomialPegs.Buffered

@[expose] public noncomputable section

namespace TruthMines.PolynomialPegs
open Set Filter Topology
open Real (exp)
variable {p q ρ R T k U μ : ℝ} {f : ℝ → ℝ}

variable {γ N : ℝ}

/-- In the recurring-drop case one may dilate time enough to absorb any
prescribed bounded horizontal error, while keeping the relative margin. -/
theorem recurrent_at_scale (h : Slow f) (hp : 0 < p) (hq : 0 < q)
    (hu : 0 < μ) (hr : 0 < R) (hr' : R < 1)
    {H : ℝ} (hd : ∀ t : ℝ, ∃ z ≥ t, f (z+H) ≤ R*f z)
    (T : ℝ) {K : ℝ} (hK : 0 < K) (hn : 10 < N)
    {n : ℕ} (hj : ((R+1)/2)^n < R)
    (go : ∀ {g : ℝ → ℝ}, Slow g → Stretch g R N ((n+1 : ℝ)*N) →
      Nonempty (Pattern g p q ρ (4-2*K) K μ)) :
    Nonempty (Pattern f p q ρ T k μ) := by
  obtain ⟨W,hw,hh,hw'⟩ := ((eventually_gt_atTop 0).and
    ((eventually_ge_atTop H).and (eventually_ge_atTop (k/K)))).exists
  let B := W*K
  have hb : k ≤ B := (div_le_iff₀ hK).mp hw'
  obtain ⟨z,hz,hz'⟩ := hd (T+2*B)
  let S := z-2*B
  let C := S+2*B-4*W
  let g (t : ℝ) := f (C+W*t)
  have hg : Slow g := h.affine C hw
  have h0 : g (4+4) ≤ R*g 4 := by
    unfold g
    rw [show C+W*4 = z by unfold C S; ring]
    exact (h.anti (by unfold C S; linarith)).trans hz'
  have rec' (t : ℝ) : ∃ v ≥ t, g (v+4) ≤ R*g v := by
    obtain ⟨u,hu,hu'⟩ := hd (C+W*t)
    refine ⟨(u-C)/W,(le_div_iff₀ hw).mpr (by linarith),?_⟩
    unfold g
    have hc : C + W*((u-C)/W) = u := by field_simp; ring
    rw [hc]
    exact (h.anti (by linarith)).trans hu'
  obtain ⟨s⟩ := stretchExists hg hr hr' h0 hn rec' hj
  obtain ⟨P⟩ := go hg s
  have he : K = B/W := by unfold B; field_simp
  rw [he] at P
  obtain ⟨Q⟩ := unscale (f := f) (T := S) (k := B) hw P
  exact Q.restrict h hp hq hu (by unfold S; linarith) hb

theorem recurrent_case (hp : 0 < p) (hq : 0 < q) (hs : p+q=1)
    (hr : 0 < ρ) (hrR : ρ < R) (hr' : R < 1) :
    ∀ᶠ μ in 𝓝[<] (1 : ℝ), ∀ {f : ℝ → ℝ} (T : ℝ) {k : ℝ}, Slow f →
      (∃ H : ℝ, ∀ t : ℝ, ∃ z ≥ t, f (z+H) ≤ R*f z) →
      Nonempty (Pattern f p q ρ T k μ) := by
  let γ := 1 - p*(1-R)/2
  have hc : γ < 1 := by unfold γ; nlinarith
  obtain ⟨r⟩ := chooseRates hp hq hs hc
  obtain ⟨N,hn,hN,hM⟩ := longEnough r hr'
  obtain ⟨n,hj⟩ := exists_pow_lt_of_lt_one (hr.trans hrR) (show (R+1)/2 < 1 by linarith)
  let L : ℝ := (n+1 : ℝ)*N
  let up := p*exp (r.l*(r.a-2*r.k)) + q*exp (r.l*(-(r.b+2*r.k)))
  let gap := exp (-r.m*L) * (1-(p*exp (r.m*(r.a+2*r.k)) + q*exp (r.m*(-(r.b-2*r.k)))))
  have hg : 0 < gap := mul_pos (Real.exp_pos _) (sub_pos.mpr r.down)
  filter_upwards [below_one, near_one (g := fun z => z*R^2) (by fun_prop)
      (show ρ^2 < 1*R^2 by nlinarith), near_one (g := fun z => z*up) (by fun_prop)
      (show 1 < 1*up by rw [one_mul]; exact r.up),
    near_one (g := id) continuous_id (show 1-gap < (1:ℝ) by linarith),
    near_one (g := id) continuous_id hc] with μ hu hf hup hg' hγ
  intro f T k h hrec
  obtain ⟨H,hd⟩ := hrec
  apply recurrent_at_scale h hp hq hu.1 (hr.trans hrR) hr' hd T r.small hn hj
  intro g h' s
  exact forcePattern h' hp hq hs (by dsimp [id,γ] at hγ ⊢; linarith) r s hn hN hM
    hu.1 hu.2 hf.le hup (show 1-μ < gap by change 1-gap < μ at hg'; linarith)

end TruthMines.PolynomialPegs
