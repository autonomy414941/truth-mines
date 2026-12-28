module

public import TruthMines.Results.PolynomialPegs.Force
public import TruthMines.Results.PolynomialPegs.Pattern

@[expose] public noncomputable section

namespace TruthMines.PolynomialPegs
open Set Filter Topology
open Real (exp)

variable {p q ρ γ N L R μ : ℝ} {f : ℝ → ℝ}

theorem forcePattern (h : Slow f) (hp : 0 < p) (hq : 0 < q) (hs : p+q=1)
    (hg : 1 - γ + (1-μ) < p*(1-ρ)) (r : Rates p q γ) (s : Stretch f ρ N L) (hn : 10 < N)
    (hN : exp (-r.l * (N-2)) < exp (-r.l * 7) - γ)
    (hM : exp (-r.m * (N-4)) < (1-ρ)/2)
    (hu : 0 < μ) (hu' : μ < 1) (hfit : R^2 ≤ μ * ρ^2)
    (hup : 1 < μ * (p*exp (r.l*(r.a-2*r.k)) + q*exp (r.l*(-(r.b+2*r.k)))))
    (hdn : 1-μ < exp (-r.m*L) *
      (1-(p*exp (r.m*(r.a+2*r.k)) + q*exp (r.m*(-(r.b-2*r.k)))))) :
    Nonempty (Pattern f p q R (4-2*r.k) r.k μ) := by
  obtain ⟨x,hx,hx',hex⟩ := forceEarly h hp hq hs hg r s hn hN hu hu' hup
  obtain ⟨y,hy,hy',hey⟩ := forceLate h hp hq hs r s hn hM hu' hdn
  refine ⟨⟨r.a,r.b,x+r.k,y-r.k,r.outer,r.inner,?_,?_,?_⟩⟩
  · convert hex using 2 <;> ring_nf
  · convert hey using 2 <;> ring_nf
  · intro t ht
    change min (x+r.k) (y-r.k) ≤ t ∧ t ≤ max (x+r.k) (y-r.k) at ht
    have hinit := s.init
    have hb := s.start
    have hv := s.room
    have hk := r.small
    have hw := r.width
    have ha := r.outer
    have hbr := r.inner
    have h1 : s.u+r.a-r.k ≤ t := by apply le_trans _ ht.1; exact (le_min (by linarith) (by linarith))
    have h2 : t+r.k ≤ s.v := by
      have hh := ht.2.trans (max_le (show x+r.k ≤ s.v-r.k by linarith) (by linarith))
      linarith
    refine ⟨by linarith,?_⟩
    have hs (x y : ℝ) (hx : s.u ≤ x) (hy : y ≤ s.v) (hxy : y ≤ x+4) :
        R^2 * f x ≤ μ * f y := by
      linarith only [mul_le_mul_of_nonneg_right hfit (h.pos x).le,
        mul_le_mul_of_nonneg_left (s.control x y hx hy hxy) hu.le]
    rcases le_total (t+r.b+r.k) s.v with he|he
    · exact Or.inr (hs _ _ (by linarith) he (by linarith))
    · exact Or.inl (hs _ _ (by linarith) h2 (by linarith))

theorem longEnough (r : Rates p q γ) (hρ : ρ < 1) :
    ∃ N : ℝ, 10 < N ∧ exp (-r.l * (N-2)) < exp (-r.l * 7) - γ ∧
      exp (-r.m * (N-4)) < (1-ρ)/2 := by
  have ht (x : ℝ) (hx : 0 < x) (c : ℝ) :
      Tendsto (fun n : ℝ => exp (-x * (n-c))) atTop (𝓝 0) := by
    have hsub : Tendsto (fun n : ℝ => n-c) atTop atTop := by
      refine tendsto_atTop.2 fun z => ?_
      filter_upwards [eventually_ge_atTop (z+c)] with t ht using by linarith
    have hh := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (hsub.const_mul_atTop hx)
    simpa [Function.comp_def, neg_mul] using hh
  exact ((eventually_gt_atTop 10).and (((ht _ r.pos 2).eventually
    (gt_mem_nhds (sub_pos.mpr r.close))).and ((ht _ r.neg 4).eventually
    (gt_mem_nhds (show 0 < (1-ρ)/2 by linarith))))).exists

end TruthMines.PolynomialPegs
