module

public import TruthMines.Results.SubWeyl.Soft
public import TruthMines.Results.SubWeyl.Phase

/-!
# Oscillations and elementary amplitude operations

A multiplier of subpower size can be absorbed into a compact amplitude,
using its phase only on the fixed support. Translates and conjugates of
inactive factors require no phase information.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl

open Filter Topology Set Real
open scoped ContDiff ComplexConjugate

def spin (t : ℝ) : ℂ := (↑(2*π*t) : ℂ) * Complex.I

theorem spin_norm (t : ℝ) : ‖spin t‖ = 2*π*|t| := by
  rw [spin,norm_mul,Complex.norm_real,Complex.norm_I,Real.norm_eq_abs,mul_one,
    abs_mul,abs_of_pos (show 0 < 2*π by positivity)]

theorem spin_ne {t : ℝ} (h : t ≠ 0) : spin t ≠ 0 := by
  rw [← norm_pos_iff,spin_norm]
  positivity

theorem wave_smooth : ContDiff ℝ ∞ wave :=
  ((Complex.ofRealCLM.contDiff.comp
    (show ContDiff ℝ ∞ (fun x : ℝ => 2*π*x) from contDiff_const.mul contDiff_id)).mul
      (contDiff_const (c := Complex.I))).cexp

theorem wave_deriv {f : ℝ → ℝ} {x : ℝ} (t : ℝ) (h : DifferentiableAt ℝ f x) :
    HasDerivAt (fun x => wave (t*f x)) (wave (t*f x) * (spin t * deriv f x)) x := by
  have hd := ((((h.hasDerivAt.const_mul t).const_mul (2*π)).ofReal_comp).mul_const
    Complex.I).cexp
  unfold wave spin
  convert hd using 1
  push_cast
  ring

theorem conj_wave (x : ℝ) : conj (wave x) = wave (-x) := by
  unfold wave
  rw [← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg,mul_neg,
    Complex.ofReal_neg,neg_mul]

variable {L : Scale} {f g : Window} {K : Set ℝ}

theorem Inside.mul_left (h : Inside L f K) (g : Window) :
    Inside L (fun n x => f n x * g n x) K :=
  h.mono fun _ hn => tsupport_mul_subset_left.trans hn

theorem Inside.jet (h : Inside L f K) (k : ℕ) : Inside L (SubWeyl.jet f k) K :=
  h.mono fun _ hn => (jet_support _ _).trans hn

theorem Light.jet_light (h : Light L f) (k : ℕ) : Light L (jet f k) := by
  induction k generalizing f with
  | zero => rwa [jet_zero]
  | succ k ih =>
    rw [jet_succ]
    apply ih
    obtain ⟨D,hd⟩ := h.radius
    exact ⟨h.toSymbolOn.dx,D,hd.mono fun _ hi x hx => hi x (tsupport_deriv_subset hx)⟩

theorem SymbolOn.shifted (h : SymbolOn L univ f) (d : ℕ → ℝ) :
    SymbolOn L univ (fun i x => f i (x+d i)) := by
  refine ⟨h.smooth.mono fun i hi => hi.comp (contDiff_id.add contDiff_const),?_⟩
  intro j
  obtain ⟨C,hc⟩ := h.jets j
  refine ⟨C,?_⟩
  filter_upwards [hc] with i hi x _
  rw [jet,iteratedDeriv_comp_add_const]
  exact hi _ trivial

private theorem conj_jet {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    iteratedDeriv k (fun x => conj (f x)) = fun x => conj (iteratedDeriv k f x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ,ih,iteratedDeriv_succ]
    ext1 x
    exact (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x
      (((jet_smooth hf k).differentiable (by simp)) x).hasDerivAt).deriv

theorem SymbolOn.conjugate (h : SymbolOn L K f) :
    SymbolOn L K (fun i x => conj (f i x)) := by
  refine ⟨h.smooth.mono fun _ hi => Complex.conjCLE.contDiff.comp hi,?_⟩
  intro j
  obtain ⟨C,hc⟩ := h.jets j
  refine ⟨C,?_⟩
  filter_upwards [hc,h.smooth] with i hi si x hx
  rw [jet,conj_jet si,Complex.norm_conj]
  exact hi x hx

theorem delta_support (f : ℝ → ℂ) (h : ℝ) :
    tsupport (fun x => f (x+h) * conj (f x)) ⊆ tsupport f := by
  apply closure_mono
  exact fun x hx => by
    intro h'
    exact hx (by simp [h'])

theorem Light.delta_light (h : Light L f) (d : ℕ → ℝ) : Light L (delta f d) := by
  obtain ⟨D,hd⟩ := h.radius
  exact ⟨(h.toSymbolOn.shifted d).mul h.toSymbolOn.conjugate,D,
    hd.mono fun _ hi x hx => hi x (delta_support _ _ hx)⟩

theorem SymbolOn.add (hf : SymbolOn L K f) (hg : SymbolOn L K g) :
    SymbolOn L K (fun i x => f i x + g i x) := by
  refine ⟨?_,?_⟩
  · filter_upwards [hf.smooth,hg.smooth] with i hi hi' using hi.add hi'
  intro k
  refine ((hf.jets k).add (hg.jets k)).congr ?_
  filter_upwards [hf.smooth,hg.smooth] with i hi hi' x _
  exact (iteratedDeriv_fun_add (hi.contDiffAt.of_le (by simp : (k : ℕ∞ω) ≤ ∞))
    (hi'.contDiffAt.of_le (by simp))).symm

theorem SymbolOn.scalar {p : ℕ → ℂ} (hp : SoftOn L K (fun i _ => p i)) :
    SymbolOn L K (fun i _ => p i) := by
  refine ⟨Eventually.of_forall fun _ => contDiff_const,?_⟩
  rintro (_|k)
  · rwa [jet_zero]
  · refine (SoftOn.const_complex L K 0).congr ?_
    exact Eventually.of_forall fun _ _ _ => by simp [jet,iteratedDeriv_const]

theorem spin_small {p : ℕ → ℝ} (h : L.Upper (fun i => |p i|) 0) (K : Set ℝ) :
    SymbolOn L K (fun i _ => spin (p i)) := by
  apply SymbolOn.scalar
  have he := h.const_mul (2*π) (by positivity)
  exact ⟨Budget.ofUpper he,Eventually.of_forall fun i _ _ => by
    rw [spin_norm]; exact Budget.le he i⟩

section Family

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem Joint.uniform {Φ : E → ℝ → ℂ} (h : Joint Φ) {a : E} {θ : ℕ → E}
    (ht : Tendsto θ L.F (𝓝 a)) (hK : IsCompact K) :
    SymbolOn L K (fun i => Φ (θ i)) := by
  refine ⟨Eventually.of_forall fun _ => h.slice _,?_⟩
  intro j
  obtain ⟨S,hS,hS'⟩ := exists_compact_mem_nhds a
  obtain ⟨C,hc⟩ := (hS.prod hK).exists_bound_of_continuousOn
    (h.jet j).continuous.continuousOn
  exact SoftOn.of_const (C := C) ((ht.eventually hS').mono fun i hi x hx =>
    hc (θ i,x) ⟨hi,hx⟩)

omit [FiniteDimensional ℝ E] in
theorem Joint.complexify {Φ : E → ℝ → ℝ} (h : Joint Φ) :
    Joint (fun e x => (Φ e x : ℂ)) := Complex.ofRealCLM.contDiff.comp h

abbrev WindowReal := ℕ → ℝ → ℝ

def twist (a : Window) (p : ℕ → ℝ) (φ : WindowReal) : Window :=
  fun n x => a n x * wave (p n * φ n x)

theorem weak_twist {Φ : E → ℝ → ℝ} (h : Joint Φ) {a : E} {θ : ℕ → E}
    (ht : Tendsto θ L.F (𝓝 a)) (hK : IsCompact K)
    {p : ℕ → ℝ} (hp : L.Upper (fun i => |p i|) 0)
    (hf : SymbolOn L K f) :
    SymbolOn L K (twist f p (fun i => Φ (θ i))) := by
  let ψ := fun i x => wave (p i * Φ (θ i) x)
  have hw : ∀ i, ContDiff ℝ ∞ (ψ i) :=
    fun i => wave_smooth.comp (contDiff_const.mul (h.slice (θ i)))
  refine ⟨hf.smooth.mono fun i hi => hi.mul (hw i),?_⟩
  intro k
  induction k generalizing f with
  | zero =>
    rw [jet_zero]
    refine hf.value.mul (g := ψ) (SoftOn.of_const (C := 1) ?_)
    exact Eventually.of_forall fun i x _ => (norm_wave _).le
  | succ k ih =>
    let c : Window := fun i x => spin (p i) * (↑(deriv (Φ (θ i)) x) : ℂ)
    have hc : SymbolOn L K c := (spin_small hp K).mul (h.dx.complexify.uniform ht hK)
    rw [jet_succ]
    refine (ih (hf.dx.add (hf.mul hc))).congr ?_
    filter_upwards [hf.smooth] with i hi x _
    have hd : deriv (twist f p (fun i => Φ (θ i)) i) =
        twist (fun i x => deriv (f i) x + f i x * c i x) p (fun i => Φ (θ i)) i := by
      ext1 y
      have h₁ := ((hi.differentiable (by simp) y).hasDerivAt.mul
        (wave_deriv (p i) (h.diff (θ i) y))).deriv
      refine h₁.trans ?_
      unfold twist c
      ring
    simp only [jet,hd]

end Family

end TruthMines.Results.SubWeyl
