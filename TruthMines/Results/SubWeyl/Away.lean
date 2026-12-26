module

public import TruthMines.Results.SubWeyl.Amplitude

/-!
# Repeated integration by parts away from the limiting gradient

Compactify the exterior frequency by w = 1/(z₀-z). After extracting
one factor w the reciprocal derivative is smooth even at infinity.
An induction gives a bound simultaneous in the multiplier and the
whole exterior region, with coefficients on a fixed compact set.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl

open Filter Topology Set Real
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Exterior (P : Chart E) (r : ℝ) where
  A : Set E
  K : Set ℝ
  a : A ∈ 𝓝 P.a
  c : K ∈ 𝓝 P.c
  ca : IsCompact A
  ck : IsCompact K
  pos : 0 < r
  Q : Coeff E
  smooth : Joint Q
  ratio : ∀ e ∈ A, ∀ x ∈ K, ∀ z, r ≤ |P.z-z| →
    (↑(deriv (P.f e) x - z) : ℂ) * Q (e,(P.z-z)⁻¹) x = ↑(P.z-z)

variable {P : Chart E} {r : ℝ}

theorem Chart.exterior [FiniteDimensional ℝ E] (P : Chart E) {r : ℝ} (hr : 0 < r) :
    Nonempty (Exterior P r) := by
  obtain ⟨g,hg,he⟩ := smooth_inverse_at (one_ne_zero : (1:ℝ) ≠ 0)
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (he.and (eventually_ne_nhds one_ne_zero))
  have hs := (P.smooth.dx.continuous.tendsto (P.a,P.c)).eventually
    (Metric.ball_mem_nhds P.z (mul_pos hδ hr))
  obtain ⟨U,hu,V,hv,h⟩ := mem_nhds_prod_iff.mp hs
  obtain ⟨A,hA,ha,ua⟩ := block hu
  obtain ⟨K,hK,hk,uk⟩ := block hv
  let u := fun (q : E × ℝ) (x : ℝ) => 1 + q.2*(deriv (P.f q.1) x-P.z)
  have hU : Joint u := by
    have h' : ContDiff ℝ ∞ (Function.uncurry (fun e => deriv (P.f e))) := P.smooth.dx
    exact contDiff_const.add ((contDiff_snd.comp contDiff_fst).mul
      ((h'.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)).sub contDiff_const))
  have hg' : Joint (fun p x => g (u p x)) := hg.comp (show ContDiff ℝ ∞ _ from hU)
  refine ⟨A,K,hA,hK,ha,hk,hr,_,hg'.complexify,?_⟩
  intro e hae x hx z hz
  have h₀ : |deriv (P.f e) x-P.z| < δ*r := by
    have h' := h (show (e,x) ∈ U ×ˢ V from ⟨interior_subset (ua hae),interior_subset (uk hx)⟩)
    exact (Real.dist_eq _ _).symm ▸ (Metric.mem_ball.mp h')
  let v := u (e,(P.z-z)⁻¹) x
  have hv' : v ∈ Metric.ball 1 δ := by
    rw [Metric.mem_ball,Real.dist_eq]
    unfold v u
    rw [add_sub_cancel_left,abs_mul,abs_inv,← div_eq_inv_mul,div_lt_iff₀ (hr.trans_le hz)]
    exact h₀.trans_le (mul_le_mul_of_nonneg_left hz hδ.le)
  obtain ⟨he',hne⟩ := hd hv'
  change g v = v⁻¹ at he'
  change v ≠ 0 at hne
  rw [he',← Complex.ofReal_mul]
  congr 1
  have hnz : P.z-z ≠ 0 := abs_pos.mp (hr.trans_le hz)
  rw [← div_eq_mul_inv,div_eq_iff hne]
  unfold v u
  field_simp
  ring

def linearPhase (P : Chart E) (e : E) (z x : ℝ) := P.f e x - z*x

theorem linear_smooth (P : Chart E) (e : E) (z : ℝ) :
    ContDiff ℝ ∞ (linearPhase P e z) :=
  (P.smooth.slice e).sub (contDiff_const.mul contDiff_id)

theorem linear_grad (P : Chart E) (e : E) (z x : ℝ) :
    deriv (linearPhase P e z) x = deriv (P.f e) x - z := by
  exact ((P.smooth.diff e x).hasDerivAt.sub ((hasDerivAt_id' x).const_mul z)).deriv.trans
    (by rw [mul_one])

def outerInt (P : Chart E) (e : E) (p : ℝ) (b : ℝ → ℂ) (W : Coeff E) (z : ℝ) :=
  oscInt p (linearPhase P e z) (fun x => b x * W (e,(P.z-z)⁻¹) x)

namespace Exterior

variable (D : Exterior P r) {e : E} {b : ℝ → ℂ} {W : Coeff E} {z : ℝ}

theorem recur (he : e ∈ D.A) (hz : r ≤ |P.z-z|) (p : ℝ)
    (hb : Smooth b) (hk : tsupport b ⊆ D.K) (hW : Joint W) :
    -(spin p * ↑(P.z-z) * outerInt P e p b W z) =
    outerInt P e p (deriv b) (prodCoeff W D.Q) z +
      outerInt P e p b (dx (prodCoeff W D.Q)) z := by
  let V := prodCoeff W D.Q
  let q := (e,(P.z-z)⁻¹)
  let φ := linearPhase P e z
  let a := fun x => b x * V q x
  have hV : Joint V := hW.product D.smooth
  have hφ := linear_smooth P e z
  have hi := osc_ibp p hφ (hb.mul (hV.slice q))
  have hd : deriv a = fun x => deriv b x * V q x + b x * deriv (V q) x :=
    funext fun x => deriv_fun_mul (hb.1.differentiable (by simp) _) (hV.diff q x)
  have h₁ : (fun x => (↑(deriv φ x) : ℂ) * a x) =
      fun x => (↑(P.z-z) : ℂ) * (b x * W q x) := by
    ext1 x
    by_cases hx : x ∈ D.K
    · unfold a V prodCoeff φ q
      rw [linear_grad]
      linear_combination (b x * W (e,(P.z-z)⁻¹) x) * D.ratio e he x hx z hz
    · have hn : x ∉ tsupport b := fun h => hx (hk h)
      simp [a,image_eq_zero_of_notMem_tsupport hn]
  change oscInt p φ (deriv a) = -(spin p * oscInt p φ (fun x => ↑(deriv φ x) * a x)) at hi
  rw [hd,osc_add p hφ (hb.dx.mul (hV.slice q)) (hb.mul (hV.dx.slice q)),h₁,
    osc_scale,← mul_assoc] at hi
  exact hi.symm

variable {L : Scale} {f : Window} {θ : ℕ → E} (p : ℕ → ℝ)

theorem strength (ht : Tendsto θ L.F (𝓝 P.a)) (hf : Light L f) (hi : Inside L f D.K)
    (hW : Joint W) (k : ℕ) :
    ∃ C : Budget L, ∀ᶠ i in L.F, ∀ z, r ≤ |P.z-z| →
      (‖spin (p i)‖ * |P.z-z|)^k * ‖outerInt P (θ i) (p i) (f i) W z‖ ≤ C i := by
  induction k generalizing f W with
  | zero =>
    let V := D.A ×ˢ Icc (-r⁻¹) (r⁻¹)
    have hv : IsCompact V := D.ca.prod isCompact_Icc
    obtain ⟨B,hb⟩ := coeff_bound hW hv D.ck hf hi
    obtain ⟨R,hr⟩ := D.ck.exists_bound_of_continuousOn (continuous_id (X := ℝ)).continuousOn
    have hp : 0 ≤ R := (norm_nonneg _).trans (hr _ (mem_of_mem_nhds D.c))
    refine ⟨B.mul (Budget.const L (2*R)),?_⟩
    filter_upwards [ht.eventually D.a,hb,hi,B.nonneg] with i ei bi si bn z hz
    have hw : (θ i,(P.z-z)⁻¹) ∈ V :=
      ⟨ei,abs_le.mp (by rw [abs_inv]; simpa only [one_div] using one_div_le_one_div_of_le D.pos hz)⟩
    rw [pow_zero,one_mul]
    refine (osc_abs _ _ _).trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_left (2*R) 1) bn)
    apply compact_l1 hp _ (bi _ hw)
    exact fun x hx => hr x (si (subset_tsupport _ (left_ne_zero_of_mul hx)))
  | succ k ih =>
    have hV : Joint (prodCoeff W D.Q) := hW.product D.smooth
    obtain ⟨B,hb⟩ := ih (hf.jet_light 1) (hi.jet 1) hV
    obtain ⟨C,hc⟩ := ih hf hi (show Joint (dx (prodCoeff W D.Q)) from hV.dx)
    refine ⟨B.add C,?_⟩
    filter_upwards [ht.eventually D.a,hb,hc,hi,(hf.base 0).2] with i ei bi ci si fi z hz
    have he := congrArg norm (D.recur ei hz (p i) fi si hW)
    rw [norm_neg,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs] at he
    rw [pow_succ,mul_assoc,he]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
    rw [mul_add]
    have hb' := bi z hz
    simp only [jet,iteratedDeriv_one] at hb'
    exact add_le_add hb' (ci z hz)

end Exterior

end TruthMines.Results.SubWeyl
