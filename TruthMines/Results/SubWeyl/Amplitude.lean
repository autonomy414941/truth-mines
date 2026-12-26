module

public import TruthMines.Results.SubWeyl.Stationary

/-!
# All derivatives of the normalized stationary integral

The pointwise bound and the differentiation identity use exactly the
same local quotient. The constants may depend on the fixed derivative
order, without a power loss in any of the parameters.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl

open Filter Topology Set Real
open scoped ContDiff

variable {L : Scale} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : Chart E} {S : Saddle P} {W : Coeff E}
  {θ : ℕ → E} {p : ℕ → ℝ} {f : Window}

namespace Zone

variable (Z : Zone S)

theorem uniform (ht : Tendsto θ L.F (𝓝 P.a)) (hp : ∀ᶠ i in L.F, p i ≠ 0)
    (hf : Light L f) (hi : Inside L f Z.K) (hW : Joint W) :
    SoftOn L Z.I (fun i z => (↑(√|p i|) : ℂ) * critical S (θ i) (p i) (f i) W z) := by
  have hU := Z.ca.prod Z.ci
  obtain ⟨C,hc⟩ := coeff_bound hW hU Z.ck hf hi
  obtain ⟨D,hd⟩ := coeff_tilt (hW.product Z.smooth) S.smooth.continuous hU Z.ck hf hi
  have h := (C.rate.const_mul π pi_pos.le).add (D.rate.const_mul (1/2) (by norm_num))
  refine ⟨Budget.ofUpper h,?_⟩
  filter_upwards [ht.eventually Z.a,hp,hc,hd,hi,(hf.base 0).2] with i ei pi' ci di si fi z hz
  have he : Z.Good (θ i) z := (Z.valid _ ei z hz).self_of_nhds
  let q := (θ i,z)
  have hq : q ∈ Z.A ×ˢ Z.I := ⟨ei,hz⟩
  have hu := fi.mul (hW.slice q)
  have hv := fi.mul ((hW.product Z.smooth).slice q)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _)]
  apply le_trans (QuadraticBound.estimate pi' ((S.reduced_smooth (θ i)).slice z)
    hu hv (c := S.x (θ i) z) _ (ci q hq) (di q hq))
  · refine le_trans (le_of_eq ?_) (Budget.le h i)
    ring
  · intro x
    by_cases hx : x ∈ Z.K
    · rw [← he.2 _ hx]
      unfold q
      ring
    · have hz' : x ∉ tsupport (f i) := fun h => hx (si h)
      simp [image_eq_zero_of_notMem_tsupport hz']

theorem uniform_jet (ht : Tendsto θ L.F (𝓝 P.a)) (hp : ∀ᶠ i in L.F, p i ≠ 0)
    (hf : Light L f) (hi : Inside L f Z.K) (hW : Joint W) (j : ℕ) :
    SoftOn L Z.I (fun i z => (↑(√|p i|) : ℂ) *
      iteratedDeriv j (critical S (θ i) (p i) (f i) W) z) := by
  induction j generalizing f W with
  | zero => simpa only [iteratedDeriv_zero] using Z.uniform ht hp hf hi hW
  | succ j ih =>
    have h₁ := ih hf hi hW.zsmooth
    have hU : Joint (prodCoeff W Z.R) := hW.product Z.smooth
    have h₂ := ih (hf.jet_light 1) (hi.jet 1) hU
    have h₃ := ih hf hi hU.dx
    refine (h₁.add (h₂.add h₃)).congr ?_
    filter_upwards [ht.eventually Z.a,hi,(hf.base 0).2] with i ei si fi z hz
    rw [Z.derivative_jet ei hz (p i) fi si hW]
    simp only [jet,iteratedDeriv_one,mul_add]
    rfl

end Zone

def normalized (S : Saddle P) (θ : ℕ → E) (p : ℕ → ℝ) (f : Window) : Window :=
  fun i z => (↑(√|p i|) : ℂ) * critical S (θ i) (p i) (f i) (fun _ _ => 1) z

theorem Zone.symbol (Z : Zone S) (ht : Tendsto θ L.F (𝓝 P.a))
    (hp : ∀ᶠ i in L.F, p i ≠ 0) (hf : Light L f) (hi : Inside L f Z.K) :
    SymbolOn L Z.I (normalized S θ p f) := by
  have hW : Joint (fun (_ : E × ℝ) (_ : ℝ) => (1 : ℂ)) := contDiff_const
  refine ⟨((hf.base 0).2).mono fun i fi =>
    contDiff_const.mul (critical_smooth S (θ i) (p i) fi hW),?_⟩
  intro j
  refine (Z.uniform_jet ht hp hf hi hW j).congr ?_
  filter_upwards [(hf.base 0).2] with i fi z _
  exact (iteratedDeriv_const_mul _ ((critical_smooth S (θ i) (p i) fi hW).contDiffAt.of_le
    (by simp))).symm

theorem stationary_identity (S : Saddle P) (θ : ℕ → E) (p : ℕ → ℝ) (f : Window) (i : ℕ) (z : ℝ) :
    outputs (oscillate P θ p f) p i z =
      normalized S θ p f i z * wave (p i * S.phase (θ i) z) := by
  simp only [outputs,packet,transform,oscillate,twist,normalized,critical,oscInt,mul_one]
  rw [mul_assoc,← MeasureTheory.integral_mul_const]
  congr 2
  ext1 x
  rw [show wave (-x*(p i*z)) * (f i x * wave (p i*P.f (θ i) x)) =
      (wave (-x*(p i*z)) * wave (p i*P.f (θ i) x)) * f i x by ring,
    ← wave_add, mul_right_comm (wave (p i*S.reduced _ _ _)),← wave_add]
  rw [show -x*(p i*z)+p i*P.f (θ i) x =
    p i*S.reduced (θ i) z x + p i*S.phase (θ i) z by unfold Saddle.reduced; ring]

end TruthMines.Results.SubWeyl
