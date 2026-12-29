module

public import TruthMines.Results.SubWeyl.Inverse

/-!
# Stable curvature under differencing and stationary duality

At the limiting parameter encode a power law by its differential
equation. This works on both half-lines without choosing branches of
fractional powers. A difference increments the type, and a Legendre
transform reciprocates it.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl

open Filter Topology Real
open scoped ContDiff

def PowerLaw (f : ℝ → ℝ) (c : ℝ) : Prop :=
  c ≠ 0 ∧ deriv f c ≠ 0 ∧ ∃ y : ℝ, 0 < y ∧
    ∀ᶠ x in 𝓝 c, x * deriv (deriv f) x = -y * deriv f x

structure Chart (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  f : E → ℝ → ℝ
  a : E
  c : ℝ
  smooth : Joint f
  law : PowerLaw (f a) c

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem PowerLaw.curvature {f : ℝ → ℝ} {c : ℝ} (h : PowerLaw f c) :
    deriv (deriv f) c ≠ 0 := by
  obtain ⟨_,hd,y,hy,he⟩ := h
  exact right_ne_zero_of_mul (he.self_of_nhds ▸ mul_ne_zero (neg_ne_zero.mpr hy.ne') hd)

theorem Chart.diff_law (P : Chart E) : PowerLaw (deriv (P.f P.a)) P.c := by
  refine ⟨P.law.1,P.law.curvature,?_⟩
  obtain ⟨y,hy,h⟩ := P.law.2.2
  refine ⟨y+1,by linarith,?_⟩
  let g := deriv (P.f P.a)
  have he : (fun x => x * deriv g x) =ᶠ[𝓝 P.c] (fun x => -y*g x) := h
  have hg : Differentiable ℝ g := P.smooth.dx.diff P.a
  have hg' : Differentiable ℝ (deriv g) := P.smooth.dx.dx.diff P.a
  filter_upwards [he.deriv] with x hx
  rw [deriv_fun_mul (hasDerivAt_id' x).differentiableAt (hg' x),deriv_id'',
    deriv_const_mul _ (hg x)] at hx
  change x * deriv (deriv g) x = _ * deriv g x
  linarith

def Chart.shifted [FiniteDimensional ℝ E] (P : Chart E) : Chart (E × ℝ) where
  f := secant P.f
  a := (P.a,0)
  c := P.c
  smooth := P.smooth.secant_smooth
  law := by rw [secant_zero]; exact P.diff_law

def Chart.z (P : Chart E) := deriv (P.f P.a) P.c

/-- The identity for the stationary point holds on a neighborhood
in parameter-frequency space. -/
structure Saddle (P : Chart E) where
  x : E → ℝ → ℝ
  smooth : Joint x
  center : x P.a P.z = P.c
  inverse : ∀ᶠ q : E × ℝ in 𝓝 (P.a,P.z), deriv (P.f q.1) (x q.1 q.2) = q.2

theorem Chart.saddle [FiniteDimensional ℝ E] (P : Chart E) : Nonempty (Saddle P) := by
  obtain ⟨g,hg,hc,hi⟩ := smooth_local_inverse P.smooth.dx P.a P.c P.law.curvature
  exact ⟨g,hg,hc,hi⟩

namespace Saddle

variable {P : Chart E} (S : Saddle P)

def phase (e : E) (z : ℝ) := P.f e (S.x e z) - z*S.x e z

theorem phase_smooth : Joint S.phase := by
  have hf : ContDiff ℝ ∞ (Function.uncurry P.f) := P.smooth
  have hx : ContDiff ℝ ∞ (Function.uncurry S.x) := S.smooth
  exact (hf.comp (contDiff_fst.prodMk hx)).sub (contDiff_snd.mul hx)

theorem phase_deriv {e : E} {z : ℝ} (h : deriv (P.f e) (S.x e z) = z) :
    deriv (S.phase e) z = -S.x e z := by
  have hg := (S.smooth.diff e z).hasDerivAt
  have hd := (((P.smooth.diff e (S.x e z)).hasDerivAt.comp z hg).sub
    ((hasDerivAt_id' z).mul hg)).deriv
  change deriv (S.phase e) z = _ at hd
  rw [hd,h]
  ring

theorem phase_law : PowerLaw (S.phase P.a) P.z := by
  have hS : ∀ᶠ z in 𝓝 P.z, deriv (P.f P.a) (S.x P.a z) = z :=
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually S.inverse
  have he : deriv (S.phase P.a) =ᶠ[𝓝 P.z] (fun z => -S.x P.a z) :=
    hS.mono fun _ h => S.phase_deriv h
  refine ⟨P.law.2.1,by rw [he.eq_of_nhds,S.center]; exact neg_ne_zero.mpr P.law.1,?_⟩
  obtain ⟨y,hy,hy'⟩ := P.law.2.2
  have hx : Tendsto (S.x P.a) (𝓝 P.z) (𝓝 P.c) := by
    simpa only [S.center] using (S.smooth.slice P.a).continuous.tendsto P.z
  refine ⟨y⁻¹,inv_pos.mpr hy,?_⟩
  filter_upwards [hS.eventually_nhds,he.deriv,he,hx.eventually hy'] with z hz hd hz' hg
  have hd' : deriv (deriv (P.f P.a)) (S.x P.a z) * deriv (S.x P.a) z = 1 := by
    have ha := (P.smooth.dx.diff P.a (S.x P.a z)).hasDerivAt.comp z
      (S.smooth.diff P.a z).hasDerivAt
    exact (ha.congr_of_eventuallyEq (f₁ := fun t => t)
      (Filter.EventuallyEq.symm hz)).unique (hasDerivAt_id' z)
  rw [hz.self_of_nhds] at hg
  change _ = deriv (-S.x P.a) z at hd
  rw [hd, (S.smooth.diff P.a z).hasDerivAt.neg.deriv,hz']
  field_simp
  linear_combination S.x P.a z * hd' - (deriv (S.x P.a) z) * hg

def dual : Chart E where
  f := S.phase
  a := P.a
  c := P.z
  smooth := S.phase_smooth
  law := S.phase_law

end Saddle

theorem log_chart {c : ℝ} (hc : c ≠ 0) :
    ∃ P : Chart ℝ, P.c = c ∧ P.f P.a =ᶠ[𝓝 c] log := by
  obtain ⟨g,hg,he⟩ := extend_germ (a := c) (f := log)
    ((eventually_ne_nhds hc).mono fun _ h => contDiffAt_id.log h)
  have hd := he.deriv
  have hl : PowerLaw g c := by
    refine ⟨hc,by rw [hd.eq_of_nhds,deriv_log]; exact inv_ne_zero hc,1,zero_lt_one,?_⟩
    filter_upwards [hd.deriv,hd,eventually_ne_nhds hc] with x h₁ h₂ hx
    rw [h₁,h₂,show deriv log = fun x => x⁻¹ by ext1 y; exact Real.deriv_log y,deriv_inv]
    field_simp
  exact ⟨⟨fun _ => g,0,c,hg.comp contDiff_snd,hl⟩,rfl,he⟩

end TruthMines.Results.SubWeyl
