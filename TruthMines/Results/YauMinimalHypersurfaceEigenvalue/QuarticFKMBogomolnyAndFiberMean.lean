module

public import TruthMines.Results.YauMinimalHypersurfaceEigenvalue.QuarticFKMFourierAndBogomolny

/-!
# Stiefel Commutator Integration by Parts, Bogomolny SOS, High Modes, and Fiber-Mean Lemma

For the infinite quartic `(1, k)` Ferus–Karcher–Münzner minimal hypersurface family
`M_{1,k}^{2k+2} ⊂ S^{2k+3}` (`k ≥ 1`), this file establishes:

1. **Section 1**: Geodesic circle calculus along `s ↦ stiefelRot s p` on `StiefelV2 k`:
   integration by parts `∫_{V_2} (G ∂_s F + F ∂_s G) = 0`, `π`-antiperiodic Poincaré (`≥ 1`),
   `(π/2)`-antiperiodic Poincaré (`≥ 4`), and `π`-periodic orbit-mean decomposition (`≥ 4` on the
   oscillating part).
2. **Section 2**: Global `C¹` Stiefel plateau cutoff, mollifier mixed-partial symmetry (`i ≠ a`),
   fiber spherical Stokes on `e_2 ∈ S^k ∩ e_1^⊥`, and `stiefelSwap` Schwarz cancellation proving
   the unconditional `C¹` Stiefel commutator integration by parts
   `2 ∫_{V_2} (⟨D_1 F, D_2 G⟩ - ⟨D_2 F, D_1 G⟩) = k ∫_{V_2} (G ∂_s F - F ∂_s G)`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.YauMinimalHypersurfaceEigenvalue

/-! ## Section 1: Geodesic Circle Calculus and Poincaré Inequalities Along `stiefelRot` -/

lemma stiefelRot_zero {k : ℕ} (p : StiefelV2 k) : stiefelRot 0 p = p := by
  apply Subtype.ext; ext i <;>
    simp [stiefelRot, stiefelRightAct, o2RotMat]

lemma stiefelRot_two_pi {k : ℕ} (p : StiefelV2 k) : stiefelRot (2 * Real.pi) p = p := by
  apply Subtype.ext; ext i <;>
    simp [stiefelRot, stiefelRightAct, o2RotMat, Real.cos_two_pi, Real.sin_two_pi]

lemma stiefelRot_add {k : ℕ} (s t : ℝ) (p : StiefelV2 k) :
    stiefelRot (s + t) p = stiefelRot t (stiefelRot s p) := by
  apply Subtype.ext; ext i <;>
  · dsimp [stiefelRot, stiefelRightAct, o2RotMat]
    rw [Real.cos_add, Real.sin_add]
    ring

lemma continuous_stiefelRot_orbit {k : ℕ} (p : StiefelV2 k) :
    Continuous (fun s : ℝ => stiefelRot s p) := by
  let raw : ℝ → (Fin (k + 2) → ℝ) × (Fin (k + 2) → ℝ) := fun s =>
    (fun i => Real.cos s * p.1.1 i + Real.sin s * p.1.2 i,
     fun i => -Real.sin s * p.1.1 i + Real.cos s * p.1.2 i)
  have hraw_eq : ∀ s : ℝ, raw s = (stiefelRot s p).1 := fun s => by
    ext i <;> rfl
  have hraw_c : Continuous raw :=
    (continuous_pi (fun i =>
      pcont_add (pcont_mul Real.continuous_cos (pcont_const (p.1.1 i)))
        (pcont_mul Real.continuous_sin (pcont_const (p.1.2 i))))).prodMk
    (continuous_pi (fun i =>
      pcont_add (pcont_mul (pcont_neg Real.continuous_sin) (pcont_const (p.1.1 i)))
        (pcont_mul Real.continuous_cos (pcont_const (p.1.2 i)))))
  exact (Continuous.subtype_mk hraw_c (fun s => by rw [hraw_eq s]; exact (stiefelRot s p).2)).congr
    (fun s => by apply Subtype.ext; exact hraw_eq s)

lemma stiefelV2Integral_rot_average {k : ℕ} (hk : 1 ≤ k)
    (g : StiefelV2 k → ℝ) (hg : Continuous g) :
    (stiefelV2Integral k).eval
      (fun p => cInt 0 (2 * Real.pi) (fun s => g (stiefelRot s p)))
      (cInt_continuous_param (le_of_lt Real.two_pi_pos)
        (F := fun q : ℝ × StiefelV2 k => g (stiefelRot q.1 q.2))
        (hg.comp (continuous_stiefelRot_pair k))) =
    (2 * Real.pi) * (stiefelV2Integral k).eval g hg := by
  let IV := stiefelV2Integral k
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := le_of_lt Real.two_pi_pos
  let G : ℝ × StiefelV2 k → ℝ := fun q => g (stiefelRot q.1 q.2)
  have hGc : Continuous G := hg.comp (continuous_stiefelRot_pair k)
  rw [IV.cInt_comm h2pi hGc]
  have hpt : ∀ s : ℝ,
      IV.eval (fun p => G (s, p)) (gcont_slice_left hGc s) = IV.eval g hg := by
    intro s
    exact (IV.eval_congr (gcont_slice_left hGc s)
      (hg.comp (continuous_stiefelRightAct (o2RotMat s) (isOrthogonalMatrix_o2RotMat s)))
      (fun _ => rfl)).trans (stiefelV2Integral_rot_inv hk s g hg)
  rw [cInt_congr h2pi (fun s _ => hpt s), cInt_const]
  ring

/-- Integration by parts along the geodesic flow `stiefelRot s` on `StiefelV2 k`:
`∫_{V_2} (G ∂_s F + F ∂_s G) = 0` for all `C¹` functions `(F, dF)` and `(G, dG)` on `U`. -/
theorem stiefel_rot_ibp {k : ℕ} (hk : 1 ≤ k)
    {U : Set (Fin (2 * k + 4) → ℝ)} (hU : IsOpen U)
    (hsub : ∀ p : StiefelV2 k, fkmStiefelEmbed k p ∈ U)
    {F G : (Fin (2 * k + 4) → ℝ) → ℝ}
    {dF dG : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ}
    (hF : HasContPartialsOn U F dF) (hG : HasContPartialsOn U G dG) :
    let hFc : Continuous (fun p : StiefelV2 k => F (fkmStiefelEmbed k p)) :=
      (hF.continuousOn_of_isOpen hU).comp_continuous (continuous_fkmStiefelEmbed k) hsub
    let hGc : Continuous (fun p : StiefelV2 k => G (fkmStiefelEmbed k p)) :=
      (hG.continuousOn_of_isOpen hU).comp_continuous (continuous_fkmStiefelEmbed k) hsub
    (stiefelV2Integral k).eval
      (fun p => G (fkmStiefelEmbed k p) * stiefelRotGrad dF p +
        F (fkmStiefelEmbed k p) * stiefelRotGrad dG p)
      (pcont_add (pcont_mul hGc (continuous_stiefelRotGrad hsub hF))
        (pcont_mul hFc (continuous_stiefelRotGrad hsub hG))) = 0 := by
  intro hFc hGc
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := le_of_lt Real.two_pi_pos
  let q : StiefelV2 k → ℝ := fun p =>
    G (fkmStiefelEmbed k p) * stiefelRotGrad dF p +
      F (fkmStiefelEmbed k p) * stiefelRotGrad dG p
  have hqc : Continuous q :=
    pcont_add (pcont_mul hGc (continuous_stiefelRotGrad hsub hF))
      (pcont_mul hFc (continuous_stiefelRotGrad hsub hG))
  have havg := stiefelV2Integral_rot_average hk q hqc
  have hzero_orbit : ∀ p : StiefelV2 k, cInt 0 (2 * Real.pi) (fun s => q (stiefelRot s p)) = 0 := by
    intro p
    let H : ℝ → ℝ := fun s =>
      F (fkmStiefelEmbed k (stiefelRot s p)) * G (fkmStiefelEmbed k (stiefelRot s p))
    have hHd : ∀ s : ℝ, HasDerivAt H (q (stiefelRot s p)) s := fun s => by
      have hdF := hasDerivAt_stiefelRot_embed hU hsub hF p s
      have hdG := hasDerivAt_stiefelRot_embed hU hsub hG p s
      exact (hdF.mul hdG).congr_deriv (by dsimp [q]; ring)
    have hqs_c : Continuous (fun s : ℝ => q (stiefelRot s p)) :=
      hqc.comp (continuous_stiefelRot_orbit p)
    rw [cInt_deriv_eq_sub h2pi hqs_c.continuousOn (fun s _ => hHd s)]
    dsimp [H]; rw [stiefelRot_two_pi, stiefelRot_zero, sub_self]
  have hlhs0 :
      (stiefelV2Integral k).eval
        (fun p => cInt 0 (2 * Real.pi) (fun s => q (stiefelRot s p)))
        (cInt_continuous_param h2pi (F := fun r : ℝ × StiefelV2 k => q (stiefelRot r.1 r.2))
          (hqc.comp (continuous_stiefelRot_pair k))) = 0 := by
    rw [(stiefelV2Integral k).eval_congr _ (pcont_const 0) hzero_orbit,
      (stiefelV2Integral k).map_zero]
  rw [hlhs0] at havg
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := ne_of_gt Real.two_pi_pos
  exact (mul_eq_zero.mp havg.symm).resolve_left h2pi_ne

/-- **`π`-Antiperiodic Geodesic Circle Poincaré Inequality on `StiefelV2 k` (`λ ≥ 1`)**. -/
theorem stiefel_rot_poincare_antiperiodic {k : ℕ} (hk : 1 ≤ k)
    {U : Set (Fin (2 * k + 4) → ℝ)} (hU : IsOpen U)
    (hsub : ∀ p : StiefelV2 k, fkmStiefelEmbed k p ∈ U)
    {F : (Fin (2 * k + 4) → ℝ) → ℝ} {dF : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ}
    (hF : HasContPartialsOn U F dF)
    (hanti : ∀ p : StiefelV2 k,
      F (fkmStiefelEmbed k (stiefelRot Real.pi p)) = -F (fkmStiefelEmbed k p)) :
    let hFc : Continuous (fun p : StiefelV2 k => F (fkmStiefelEmbed k p)) :=
      (hF.continuousOn_of_isOpen hU).comp_continuous (continuous_fkmStiefelEmbed k) hsub
    (stiefelV2Integral k).eval (fun p => (F (fkmStiefelEmbed k p)) ^ 2) (pcont_sq hFc) ≤
    (stiefelV2Integral k).eval (fun p => (stiefelRotGrad dF p) ^ 2)
      (pcont_sq (continuous_stiefelRotGrad hsub hF)) := by
  intro hFc
  let IV := stiefelV2Integral k
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := le_of_lt Real.two_pi_pos
  let g₀ : StiefelV2 k → ℝ := fun p => (F (fkmStiefelEmbed k p)) ^ 2
  let g₁ : StiefelV2 k → ℝ := fun p => (stiefelRotGrad dF p) ^ 2
  have hg₀ : Continuous g₀ := pcont_sq hFc
  have hg₁ : Continuous g₁ := pcont_sq (continuous_stiefelRotGrad hsub hF)
  have havg₀ := stiefelV2Integral_rot_average hk g₀ hg₀
  have havg₁ := stiefelV2Integral_rot_average hk g₁ hg₁
  have hpt : ∀ p : StiefelV2 k,
      cInt 0 (2 * Real.pi) (fun s => g₀ (stiefelRot s p)) ≤
        cInt 0 (2 * Real.pi) (fun s => g₁ (stiefelRot s p)) := by
    intro p
    let h : ℝ → ℝ := fun s => F (fkmStiefelEmbed k (stiefelRot s p))
    let h' : ℝ → ℝ := fun s => stiefelRotGrad dF (stiefelRot s p)
    have hh_c : Continuous h :=
      hFc.comp (continuous_stiefelRot_orbit p)
    have hh'_c : Continuous h' :=
      (continuous_stiefelRotGrad hsub hF).comp
        (continuous_stiefelRot_orbit p)
    exact circle_poincare_antiperiodic hh_c hh'_c
      (fun s => hasDerivAt_stiefelRot_embed hU hsub hF p s)
      (fun s => by
        show F (fkmStiefelEmbed k (stiefelRot (s + Real.pi) p)) = -F (fkmStiefelEmbed k (stiefelRot s p))
        rw [stiefelRot_add, hanti (stiefelRot s p)])
  have hint := IV.mono
    (cInt_continuous_param h2pi (F := fun q : ℝ × StiefelV2 k => g₀ (stiefelRot q.1 q.2))
      (hg₀.comp (continuous_stiefelRot_pair k)))
    (cInt_continuous_param h2pi (F := fun q : ℝ × StiefelV2 k => g₁ (stiefelRot q.1 q.2))
      (hg₁.comp (continuous_stiefelRot_pair k)))
    hpt
  rw [havg₀, havg₁] at hint
  exact le_of_mul_le_mul_left hint Real.two_pi_pos

/-- **`(π/2)`-Antiperiodic Geodesic Circle Poincaré Inequality on `StiefelV2 k` (`λ ≥ 4`)**. -/
theorem stiefel_rot_poincare_half_pi_antiperiodic {k : ℕ} (hk : 1 ≤ k)
    {U : Set (Fin (2 * k + 4) → ℝ)} (hU : IsOpen U)
    (hsub : ∀ p : StiefelV2 k, fkmStiefelEmbed k p ∈ U)
    {F : (Fin (2 * k + 4) → ℝ) → ℝ} {dF : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ}
    (hF : HasContPartialsOn U F dF)
    (hanti : ∀ p : StiefelV2 k,
      F (fkmStiefelEmbed k (stiefelRot (Real.pi / 2) p)) = -F (fkmStiefelEmbed k p)) :
    let hFc : Continuous (fun p : StiefelV2 k => F (fkmStiefelEmbed k p)) :=
      (hF.continuousOn_of_isOpen hU).comp_continuous (continuous_fkmStiefelEmbed k) hsub
    4 * (stiefelV2Integral k).eval (fun p => (F (fkmStiefelEmbed k p)) ^ 2) (pcont_sq hFc) ≤
    (stiefelV2Integral k).eval (fun p => (stiefelRotGrad dF p) ^ 2)
      (pcont_sq (continuous_stiefelRotGrad hsub hF)) := by
  intro hFc
  let IV := stiefelV2Integral k
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := le_of_lt Real.two_pi_pos
  let g₀ : StiefelV2 k → ℝ := fun p => 4 * (F (fkmStiefelEmbed k p)) ^ 2
  let g₁ : StiefelV2 k → ℝ := fun p => (stiefelRotGrad dF p) ^ 2
  have hg₀ : Continuous g₀ := pcont_const_mul 4 (pcont_sq hFc)
  have hg₁ : Continuous g₁ := pcont_sq (continuous_stiefelRotGrad hsub hF)
  have havg₀ := stiefelV2Integral_rot_average hk g₀ hg₀
  have havg₁ := stiefelV2Integral_rot_average hk g₁ hg₁
  have hpt : ∀ p : StiefelV2 k,
      cInt 0 (2 * Real.pi) (fun s => g₀ (stiefelRot s p)) ≤
        cInt 0 (2 * Real.pi) (fun s => g₁ (stiefelRot s p)) := by
    intro p
    let h : ℝ → ℝ := fun s => F (fkmStiefelEmbed k (stiefelRot s p))
    let h' : ℝ → ℝ := fun s => stiefelRotGrad dF (stiefelRot s p)
    have hh_c : Continuous h :=
      hFc.comp (continuous_stiefelRot_orbit p)
    have hh'_c : Continuous h' :=
      (continuous_stiefelRotGrad hsub hF).comp
        (continuous_stiefelRot_orbit p)
    have hhalf : ∀ s : ℝ, h (s + Real.pi / 2) = -h s := fun s => by
      dsimp [h]; rw [stiefelRot_add, hanti (stiefelRot s p)]
    have hpi : ∀ s : ℝ, h (s + Real.pi) = h s := fun s => by
      have : s + Real.pi = (s + Real.pi / 2) + Real.pi / 2 := by ring
      rw [this, hhalf, hhalf, neg_neg]
    have hper : ∀ s : ℝ, h (s + 2 * Real.pi) = h s := fun s => by
      have : s + 2 * Real.pi = (s + Real.pi) + Real.pi := by ring
      rw [this, hpi, hpi]
    have hmean : cInt 0 (2 * Real.pi) h = 0 := by
      have hsh := cInt_periodic_shift h2pi hh_c hper (Real.pi / 2)
      have hneg : cInt 0 (2 * Real.pi) (fun s => h (s + Real.pi / 2)) =
          (-1 : ℝ) * cInt 0 (2 * Real.pi) h := by
        rw [← cInt_const_mul h2pi (-1) hh_c.continuousOn]
        exact cInt_congr h2pi (fun s _ => by rw [hhalf s]; ring)
      linarith
    rw [cInt_const_mul h2pi 4 (pcont_sq hh_c).continuousOn]
    exact circle_poincare_pi_periodic_mean_zero hh_c hh'_c
      (fun s => hasDerivAt_stiefelRot_embed hU hsub hF p s) hpi hmean
  have hint := IV.mono
    (cInt_continuous_param h2pi (F := fun q : ℝ × StiefelV2 k => g₀ (stiefelRot q.1 q.2))
      (hg₀.comp (continuous_stiefelRot_pair k)))
    (cInt_continuous_param h2pi (F := fun q : ℝ × StiefelV2 k => g₁ (stiefelRot q.1 q.2))
      (hg₁.comp (continuous_stiefelRot_pair k)))
    hpt
  rw [havg₀, havg₁, IV.map_const_mul 4 _ (pcont_sq hFc) (hcf := hg₀)] at hint
  have h1 : (2 * Real.pi) * (4 * IV.eval (fun p => (F (fkmStiefelEmbed k p)) ^ 2) (pcont_sq hFc)) ≤
      (2 * Real.pi) * IV.eval g₁ hg₁ := hint
  exact le_of_mul_le_mul_left h1 Real.two_pi_pos

/-- Orbit mean `(1 / (2π)) ∫_0^{2π} f(stiefelRot s p) ds` and oscillating part along `stiefelRot`. -/
noncomputable def stiefelRotOrbitMean {k : ℕ} (f : StiefelV2 k → ℝ) (p : StiefelV2 k) : ℝ :=
  (1 / (2 * Real.pi)) * cInt 0 (2 * Real.pi) (fun s => f (stiefelRot s p))

lemma continuous_stiefelRotOrbitMean {k : ℕ} {f : StiefelV2 k → ℝ} (hf : Continuous f) :
    Continuous (stiefelRotOrbitMean f) :=
  pcont_const_mul (1 / (2 * Real.pi))
    (cInt_continuous_param (le_of_lt Real.two_pi_pos)
      (F := fun q : ℝ × StiefelV2 k => f (stiefelRot q.1 q.2))
      (hf.comp (continuous_stiefelRot_pair k)))

lemma stiefelRotOrbitMean_invariant {k : ℕ} {f : StiefelV2 k → ℝ} (hf : Continuous f)
    (p : StiefelV2 k) (t : ℝ) :
    stiefelRotOrbitMean f (stiefelRot t p) = stiefelRotOrbitMean f p := by
  unfold stiefelRotOrbitMean
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := le_of_lt Real.two_pi_pos
  let h : ℝ → ℝ := fun s => f (stiefelRot s p)
  have hh_c : Continuous h :=
    hf.comp (continuous_stiefelRot_orbit p)
  have hh_per : ∀ s : ℝ, h (s + 2 * Real.pi) = h s := fun s => by
    dsimp [h]; rw [stiefelRot_add, stiefelRot_two_pi]
  have hcongr : cInt 0 (2 * Real.pi) (fun s => f (stiefelRot s (stiefelRot t p))) =
      cInt 0 (2 * Real.pi) (fun s => h (s + t)) :=
    cInt_congr h2pi (fun s _ => by
      show f (stiefelRot s (stiefelRot t p)) = f (stiefelRot (s + t) p)
      rw [← stiefelRot_add t s p, add_comm t s])
  rw [hcongr, cInt_periodic_shift h2pi hh_c hh_per t]

/-- Orbit-mean orthogonal decomposition and `λ ≥ 4` Poincaré inequality for `π`-periodic functions
along `stiefelRot`. -/
theorem stiefel_rot_orbit_pi_periodic_split {k : ℕ} (hk : 1 ≤ k)
    {U : Set (Fin (2 * k + 4) → ℝ)} (hU : IsOpen U)
    (hsub : ∀ p : StiefelV2 k, fkmStiefelEmbed k p ∈ U)
    {F : (Fin (2 * k + 4) → ℝ) → ℝ} {dF : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ}
    (hF : HasContPartialsOn U F dF)
    (hpi : ∀ p : StiefelV2 k,
      F (fkmStiefelEmbed k (stiefelRot Real.pi p)) = F (fkmStiefelEmbed k p)) :
    let f : StiefelV2 k → ℝ := fun p => F (fkmStiefelEmbed k p)
    let hf : Continuous f :=
      (hF.continuousOn_of_isOpen hU).comp_continuous (continuous_fkmStiefelEmbed k) hsub
    let fBar : StiefelV2 k → ℝ := stiefelRotOrbitMean f
    let hfBar : Continuous fBar := continuous_stiefelRotOrbitMean hf
    let fOsc : StiefelV2 k → ℝ := fun p => f p - fBar p
    let hfOsc : Continuous fOsc := pcont_sub hf hfBar
    (stiefelV2Integral k).eval (fun p => (f p) ^ 2) (pcont_sq hf) =
      (stiefelV2Integral k).eval (fun p => (fBar p) ^ 2) (pcont_sq hfBar) +
      (stiefelV2Integral k).eval (fun p => (fOsc p) ^ 2) (pcont_sq hfOsc) ∧
    (∀ {G : (Fin (2 * k + 4) → ℝ) → ℝ} {dG : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ}
      (hG : HasContPartialsOn U G dG),
      let g : StiefelV2 k → ℝ := fun p => G (fkmStiefelEmbed k p)
      let _hg : Continuous g :=
        (hG.continuousOn_of_isOpen hU).comp_continuous (continuous_fkmStiefelEmbed k) hsub
      (stiefelV2Integral k).eval (fun p => fBar p * stiefelRotGrad dG p)
        (pcont_mul hfBar (continuous_stiefelRotGrad hsub hG)) = 0) ∧
    4 * (stiefelV2Integral k).eval (fun p => (fOsc p) ^ 2) (pcont_sq hfOsc) ≤
      (stiefelV2Integral k).eval (fun p => (stiefelRotGrad dF p) ^ 2)
        (pcont_sq (continuous_stiefelRotGrad hsub hF)) := by
  intro f hf fBar hfBar fOsc hfOsc
  let IV := stiefelV2Integral k
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := le_of_lt Real.two_pi_pos
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := ne_of_gt Real.two_pi_pos
  refine ⟨?_, fun {G dG} hG => ?_, ?_⟩
  · -- `∫ f² = ∫ fBar² + ∫ fOsc²` via orbit integration:
    have havg_f := stiefelV2Integral_rot_average hk (fun p => (f p) ^ 2) (pcont_sq hf)
    have havg_bar := stiefelV2Integral_rot_average hk (fun p => (fBar p) ^ 2) (pcont_sq hfBar)
    have havg_osc := stiefelV2Integral_rot_average hk (fun p => (fOsc p) ^ 2) (pcont_sq hfOsc)
    have hpt : ∀ p : StiefelV2 k,
        cInt 0 (2 * Real.pi) (fun s => (f (stiefelRot s p)) ^ 2) =
          cInt 0 (2 * Real.pi) (fun s => (fBar (stiefelRot s p)) ^ 2) +
          cInt 0 (2 * Real.pi) (fun s => (fOsc (stiefelRot s p)) ^ 2) := by
      intro p
      let c := fBar p
      have hbar_s : ∀ s : ℝ, fBar (stiefelRot s p) = c := stiefelRotOrbitMean_invariant hf p
      have hs_c : Continuous (fun s : ℝ => f (stiefelRot s p)) :=
        hf.comp (continuous_stiefelRot_orbit p)
      have hint_f : cInt 0 (2 * Real.pi) (fun s => f (stiefelRot s p)) = 2 * Real.pi * c := by
        dsimp [c, fBar]; unfold stiefelRotOrbitMean; field_simp [h2pi_ne]
      have hosc_eq : cInt 0 (2 * Real.pi) (fun s => (fOsc (stiefelRot s p)) ^ 2) =
          cInt 0 (2 * Real.pi) (fun s => (f (stiefelRot s p)) ^ 2) -
          2 * c * cInt 0 (2 * Real.pi) (fun s => f (stiefelRot s p)) +
          (2 * Real.pi) * c ^ 2 := by
        have h1 : ∀ s : ℝ, (fOsc (stiefelRot s p)) ^ 2 =
            ((f (stiefelRot s p)) ^ 2 - 2 * c * f (stiefelRot s p)) + c ^ 2 := fun s => by
          dsimp [fOsc]; rw [hbar_s s]; ring
        rw [cInt_congr h2pi (fun s _ => h1 s),
          cInt_add h2pi (pcont_sub (pcont_sq hs_c) (pcont_const_mul (2 * c) hs_c)).continuousOn
            (pcont_const (c ^ 2)).continuousOn,
          cInt_sub h2pi (pcont_sq hs_c).continuousOn (pcont_const_mul (2 * c) hs_c).continuousOn,
          cInt_const_mul h2pi (2 * c) hs_c.continuousOn, cInt_const]
        ring
      have hbar_eq : cInt 0 (2 * Real.pi) (fun s => (fBar (stiefelRot s p)) ^ 2) =
          (2 * Real.pi) * c ^ 2 := by
        rw [cInt_congr h2pi (fun s _ => by rw [hbar_s s]), cInt_const]; ring
      rw [hosc_eq, hbar_eq, hint_f]; ring
    have hc0 := cInt_continuous_param h2pi
      (F := fun q : ℝ × StiefelV2 k => (f (stiefelRot q.1 q.2)) ^ 2)
      ((pcont_sq hf).comp (continuous_stiefelRot_pair k))
    have hc1 := cInt_continuous_param h2pi
      (F := fun q : ℝ × StiefelV2 k => (fBar (stiefelRot q.1 q.2)) ^ 2)
      ((pcont_sq hfBar).comp (continuous_stiefelRot_pair k))
    have hc2 := cInt_continuous_param h2pi
      (F := fun q : ℝ × StiefelV2 k => (fOsc (stiefelRot q.1 q.2)) ^ 2)
      ((pcont_sq hfOsc).comp (continuous_stiefelRot_pair k))
    have hint :
        IV.eval (fun p => cInt 0 (2 * Real.pi) (fun s => (f (stiefelRot s p)) ^ 2)) hc0 =
          IV.eval (fun p => cInt 0 (2 * Real.pi) (fun s => (fBar (stiefelRot s p)) ^ 2)) hc1 +
          IV.eval (fun p => cInt 0 (2 * Real.pi) (fun s => (fOsc (stiefelRot s p)) ^ 2)) hc2 :=
      (IV.eval_congr hc0 (pcont_add hc1 hc2) hpt).trans
        (IV.map_add _ _ hc1 hc2 (hab := pcont_add hc1 hc2))
    rw [havg_f, havg_bar, havg_osc] at hint
    exact mul_left_cancel₀ h2pi_ne (by linarith)
  · -- `∫ fBar * ∂_s G = 0` because `fBar` is constant along each `stiefelRot` orbit:
    intro g hg
    let q : StiefelV2 k → ℝ := fun p => fBar p * stiefelRotGrad dG p
    have hqc : Continuous q := pcont_mul hfBar (continuous_stiefelRotGrad hsub hG)
    have havg := stiefelV2Integral_rot_average hk q hqc
    have hpt0 : ∀ p : StiefelV2 k, cInt 0 (2 * Real.pi) (fun s => q (stiefelRot s p)) = 0 := by
      intro p
      have hbar_s : ∀ s : ℝ, fBar (stiefelRot s p) = fBar p := stiefelRotOrbitMean_invariant hf p
      have hgd_c : Continuous (fun s : ℝ => stiefelRotGrad dG (stiefelRot s p)) :=
        (continuous_stiefelRotGrad hsub hG).comp
          (continuous_stiefelRot_orbit p)
      have hq_pt : ∀ s ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
          q (stiefelRot s p) = fBar p * stiefelRotGrad dG (stiefelRot s p) := fun s _ => by
        dsimp [q]; rw [hbar_s s]
      rw [cInt_congr h2pi hq_pt,
        cInt_const_mul h2pi (fBar p) hgd_c.continuousOn,
        cInt_deriv_eq_sub h2pi hgd_c.continuousOn
          (fun s _ => hasDerivAt_stiefelRot_embed hU hsub hG p s),
        stiefelRot_two_pi, stiefelRot_zero, sub_self, mul_zero]
    rw [IV.eval_congr _ (pcont_const 0) hpt0, IV.map_zero] at havg
    exact (mul_eq_zero.mp havg.symm).resolve_left h2pi_ne
  · -- `4 ∫ fOsc² ≤ ∫ (∂_s F)²` via `circle_poincare_pi_periodic_mean_zero` on each orbit:
    let g₀ : StiefelV2 k → ℝ := fun p => 4 * (fOsc p) ^ 2
    let g₁ : StiefelV2 k → ℝ := fun p => (stiefelRotGrad dF p) ^ 2
    have hg₀ : Continuous g₀ := pcont_const_mul 4 (pcont_sq hfOsc)
    have hg₁ : Continuous g₁ := pcont_sq (continuous_stiefelRotGrad hsub hF)
    have havg₀ := stiefelV2Integral_rot_average hk g₀ hg₀
    have havg₁ := stiefelV2Integral_rot_average hk g₁ hg₁
    have hpt : ∀ p : StiefelV2 k,
        cInt 0 (2 * Real.pi) (fun s => g₀ (stiefelRot s p)) ≤
          cInt 0 (2 * Real.pi) (fun s => g₁ (stiefelRot s p)) := by
      intro p
      let h : ℝ → ℝ := fun s => fOsc (stiefelRot s p)
      let h' : ℝ → ℝ := fun s => stiefelRotGrad dF (stiefelRot s p)
      have hbar_s : ∀ s : ℝ, fBar (stiefelRot s p) = fBar p := stiefelRotOrbitMean_invariant hf p
      have hh_c : Continuous h :=
        hfOsc.comp (continuous_stiefelRot_orbit p)
      have hh'_c : Continuous h' :=
        (continuous_stiefelRotGrad hsub hF).comp
          (continuous_stiefelRot_orbit p)
      have hhd : ∀ s : ℝ, HasDerivAt h (h' s) s := fun s => by
        have hfn : h = fun t => F (fkmStiefelEmbed k (stiefelRot t p)) - fBar p := by
          funext t; dsimp [h, fOsc, f]; rw [hbar_s t]
        rw [hfn]
        exact ((hasDerivAt_stiefelRot_embed hU hsub hF p s).sub_const (fBar p))
      have hh_pi : ∀ s : ℝ, h (s + Real.pi) = h s := fun s => by
        dsimp [h, fOsc, f]; rw [hbar_s (s + Real.pi), hbar_s s, stiefelRot_add, hpi]
      have hh_mean : cInt 0 (2 * Real.pi) h = 0 := by
        have hf_s : Continuous (fun s : ℝ => f (stiefelRot s p)) :=
          hf.comp (continuous_stiefelRot_orbit p)
        have hpt_h : ∀ s ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
            h s = f (stiefelRot s p) - fBar p := fun s _ => by
          dsimp [h, fOsc]; rw [hbar_s s]
        rw [cInt_congr h2pi hpt_h,
          cInt_sub h2pi hf_s.continuousOn (pcont_const (fBar p)).continuousOn, cInt_const]
        dsimp [fBar]; unfold stiefelRotOrbitMean; field_simp [h2pi_ne]; ring
      rw [cInt_const_mul h2pi 4 (pcont_sq hh_c).continuousOn]
      exact circle_poincare_pi_periodic_mean_zero hh_c hh'_c hhd hh_pi hh_mean
    have hint := IV.mono
      (cInt_continuous_param h2pi (F := fun q : ℝ × StiefelV2 k => g₀ (stiefelRot q.1 q.2))
        (hg₀.comp (continuous_stiefelRot_pair k)))
      (cInt_continuous_param h2pi (F := fun q : ℝ × StiefelV2 k => g₁ (stiefelRot q.1 q.2))
        (hg₁.comp (continuous_stiefelRot_pair k)))
      hpt
    rw [havg₀, havg₁, IV.map_const_mul 4 _ (pcont_sq hfOsc) (hcf := hg₀)] at hint
    exact le_of_mul_le_mul_left hint Real.two_pi_pos

/-! ## Section 2: Stiefel Cutoff, Mollifier Schwarz Symmetry, Fiber Stokes, and Commutator IBP -/

/-- Globally smooth quadratic distance penalty `(‖y_1‖² - 1)² + (‖y_2‖² - 1)² + ⟨y_1, y_2⟩²`
whose zero locus in `ℝ^{2k+4}` is `Set.range (fkmStiefelEmbed k)`. -/
def stiefelDistSq (k : ℕ) (y : Fin (2 * k + 4) → ℝ) : ℝ :=
  (vecNormSq (fkmLeft k y) - 1) ^ 2 +
    (vecNormSq (fkmRight k y) - 1) ^ 2 +
    (vecDot (fkmLeft k y) (fkmRight k y)) ^ 2

def stiefelDistSqGrad (k : ℕ) (y : Fin (2 * k + 4) → ℝ) (a : Fin (2 * k + 4)) : ℝ :=
  let z := fkmLeft k y
  let w := fkmRight k y
  fkmJoin k
    (fun i => 4 * (vecNormSq z - 1) * z i + 2 * vecDot z w * w i)
    (fun i => 4 * (vecNormSq w - 1) * w i + 2 * vecDot z w * z i)
    a

lemma stiefelDistSq_nonneg (k : ℕ) (y : Fin (2 * k + 4) → ℝ) : 0 ≤ stiefelDistSq k y := by
  unfold stiefelDistSq; positivity

lemma stiefelDistSq_eq_zero_iff (k : ℕ) (y : Fin (2 * k + 4) → ℝ) :
    stiefelDistSq k y = 0 ↔ y ∈ Set.range (fkmStiefelEmbed k) := by
  constructor
  · intro h
    unfold stiefelDistSq at h
    have hz : vecNormSq (fkmLeft k y) = 1 := by
      nlinarith [sq_nonneg (vecNormSq (fkmLeft k y) - 1),
        sq_nonneg (vecNormSq (fkmRight k y) - 1), sq_nonneg (vecDot (fkmLeft k y) (fkmRight k y))]
    have hw : vecNormSq (fkmRight k y) = 1 := by
      nlinarith [sq_nonneg (vecNormSq (fkmLeft k y) - 1),
        sq_nonneg (vecNormSq (fkmRight k y) - 1), sq_nonneg (vecDot (fkmLeft k y) (fkmRight k y))]
    have hzw : vecDot (fkmLeft k y) (fkmRight k y) = 0 := by
      nlinarith [sq_nonneg (vecNormSq (fkmLeft k y) - 1),
        sq_nonneg (vecNormSq (fkmRight k y) - 1), sq_nonneg (vecDot (fkmLeft k y) (fkmRight k y))]
    exact ⟨⟨(fkmLeft k y, fkmRight k y), ⟨hz, hw, hzw⟩⟩, fkmJoin_left_right k y⟩
  · rintro ⟨p, rfl⟩
    unfold stiefelDistSq
    rw [fkmLeft_fkmStiefelEmbed, fkmRight_fkmStiefelEmbed, p.2.1, p.2.2.1, p.2.2.2]
    ring

lemma stiefelDistSq_coord_le_two {k : ℕ} {y : Fin (2 * k + 4) → ℝ}
    (hy : stiefelDistSq k y ≤ 1) (a : Fin (2 * k + 4)) : |y a| ≤ 2 := by
  unfold stiefelDistSq at hy
  have hz_le : vecNormSq (fkmLeft k y) ≤ 2 := by
    nlinarith [sq_nonneg (vecNormSq (fkmRight k y) - 1),
      sq_nonneg (vecDot (fkmLeft k y) (fkmRight k y))]
  have hw_le : vecNormSq (fkmRight k y) ≤ 2 := by
    nlinarith [sq_nonneg (vecNormSq (fkmLeft k y) - 1),
      sq_nonneg (vecDot (fkmLeft k y) (fkmRight k y))]
  have hsq : (y a) ^ 2 ≤ 4 := by
    by_cases ha : a.1 < k + 2
    · let ia : Fin (k + 2) := ⟨a.1, ha⟩
      have h1 : y a = fkmLeft k y ia := rfl
      rw [h1]
      have hle : (fkmLeft k y ia) ^ 2 ≤ vecNormSq (fkmLeft k y) :=
        Finset.single_le_sum (fun j _ => sq_nonneg (fkmLeft k y j)) (Finset.mem_univ ia)
      linarith
    · let ia : Fin (k + 2) := ⟨a.1 - (k + 2), by omega⟩
      have h1 : y a = fkmRight k y ia := by
        unfold fkmRight fkmRightIdx; congr 1; apply Fin.ext; dsimp [ia]; omega
      rw [h1]
      have hle : (fkmRight k y ia) ^ 2 ≤ vecNormSq (fkmRight k y) :=
        Finset.single_le_sum (fun j _ => sq_nonneg (fkmRight k y j)) (Finset.mem_univ ia)
      linarith
  have h2 : |y a| ^ 2 ≤ 4 := by rw [sq_abs]; exact hsq
  nlinarith [abs_nonneg (y a)]

lemma stiefelDistSq_hasContPartialsOn (k : ℕ) :
    Continuous (stiefelDistSq k) ∧
    HasContPartialsOn Set.univ (stiefelDistSq k) (stiefelDistSqGrad k) := by
  have hz_c : ∀ i : Fin (k + 2), Continuous (fun y : Fin (2 * k + 4) → ℝ => fkmLeft k y i) :=
    fun i => continuous_apply (fkmLeftIdx k i)
  have hw_c : ∀ i : Fin (k + 2), Continuous (fun y : Fin (2 * k + 4) → ℝ => fkmRight k y i) :=
    fun i => continuous_apply (fkmRightIdx k i)
  have hnz_c : Continuous (fun y : Fin (2 * k + 4) → ℝ => vecNormSq (fkmLeft k y)) :=
    continuous_finsetSum Finset.univ (fun i _ => pcont_sq (hz_c i))
  have hnw_c : Continuous (fun y : Fin (2 * k + 4) → ℝ => vecNormSq (fkmRight k y)) :=
    continuous_finsetSum Finset.univ (fun i _ => pcont_sq (hw_c i))
  have hzw_c : Continuous (fun y : Fin (2 * k + 4) → ℝ => vecDot (fkmLeft k y) (fkmRight k y)) :=
    continuous_finsetSum Finset.univ (fun i _ => pcont_mul (hz_c i) (hw_c i))
  have hcont : Continuous (stiefelDistSq k) :=
    pcont_add (pcont_add (pcont_sq (pcont_sub hnz_c (pcont_const 1)))
      (pcont_sq (pcont_sub hnw_c (pcont_const 1)))) (pcont_sq hzw_c)
  refine ⟨hcont, ⟨fun a => ?_, fun y _ u => ?_⟩⟩
  · by_cases ha : a.1 < k + 2
    · let ia : Fin (k + 2) := ⟨a.1, ha⟩
      have heq : (fun y => stiefelDistSqGrad k y a) =
          (fun y => 4 * (vecNormSq (fkmLeft k y) - 1) * fkmLeft k y ia +
            2 * vecDot (fkmLeft k y) (fkmRight k y) * fkmRight k y ia) := by
        funext y; simp only [stiefelDistSqGrad, fkmJoin, ha, ↓reduceDIte]; rfl
      rw [heq]
      exact (pcont_add
        (pcont_mul (pcont_const_mul 4 (pcont_sub hnz_c (pcont_const 1))) (hz_c ia))
        (pcont_mul (pcont_const_mul 2 hzw_c) (hw_c ia))).continuousOn
    · let ia : Fin (k + 2) := ⟨a.1 - (k + 2), by omega⟩
      have heq : (fun y => stiefelDistSqGrad k y a) =
          (fun y => 4 * (vecNormSq (fkmRight k y) - 1) * fkmRight k y ia +
            2 * vecDot (fkmLeft k y) (fkmRight k y) * fkmLeft k y ia) := by
        funext y; simp only [stiefelDistSqGrad, fkmJoin, ha, ↓reduceDIte]; rfl
      rw [heq]
      exact (pcont_add
        (pcont_mul (pcont_const_mul 4 (pcont_sub hnw_c (pcont_const 1))) (hw_c ia))
        (pcont_mul (pcont_const_mul 2 hzw_c) (hz_c ia))).continuousOn
  · let z := fkmLeft k y
    let w := fkmRight k y
    let uz := fkmLeft k u
    let uw := fkmRight k u
    have hy0 : (fun b => y b + (0 : ℝ) * u b) = y := by funext b; simp
    have hlin_z : ∀ i : Fin (k + 2),
        HasDerivAt (fun t : ℝ => fkmLeft k (fun b => y b + t * u b) i) (uz i) 0 := fun i => by
      change HasDerivAt (fun t : ℝ => z i + t * uz i) (uz i) 0
      exact ((hasDerivAt_const 0 (z i)).add ((hasDerivAt_id' 0).mul_const (uz i))).congr_deriv (by ring)
    have hlin_w : ∀ i : Fin (k + 2),
        HasDerivAt (fun t : ℝ => fkmRight k (fun b => y b + t * u b) i) (uw i) 0 := fun i => by
      change HasDerivAt (fun t : ℝ => w i + t * uw i) (uw i) 0
      exact ((hasDerivAt_const 0 (w i)).add ((hasDerivAt_id' 0).mul_const (uw i))).congr_deriv (by ring)
    have hnz_d : HasDerivAt (fun t : ℝ => vecNormSq (fkmLeft k (fun b => y b + t * u b)) - 1)
        (2 * vecDot z uz) 0 := by
      unfold vecNormSq
      have hs := HasDerivAt.sum (u := (Finset.univ : Finset (Fin (k + 2))))
        (fun i _ => phd_sq (hlin_z i))
      have hfn : (∑ i : Fin (k + 2), fun t : ℝ => (fkmLeft k (fun b => y b + t * u b) i) ^ 2) =
          (fun t : ℝ => ∑ i : Fin (k + 2), (fkmLeft k (fun b => y b + t * u b) i) ^ 2) := by
        funext t; simp only [Finset.sum_apply]
      rw [hfn] at hs
      refine (hs.sub (hasDerivAt_const 0 (1 : ℝ))).congr_deriv ?_
      unfold vecDot; rw [Finset.mul_sum, sub_zero]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      change 2 * (z i + 0 * uz i) * uz i = 2 * (z i * uz i); ring
    have hnw_d : HasDerivAt (fun t : ℝ => vecNormSq (fkmRight k (fun b => y b + t * u b)) - 1)
        (2 * vecDot w uw) 0 := by
      unfold vecNormSq
      have hs := HasDerivAt.sum (u := (Finset.univ : Finset (Fin (k + 2))))
        (fun i _ => phd_sq (hlin_w i))
      have hfn : (∑ i : Fin (k + 2), fun t : ℝ => (fkmRight k (fun b => y b + t * u b) i) ^ 2) =
          (fun t : ℝ => ∑ i : Fin (k + 2), (fkmRight k (fun b => y b + t * u b) i) ^ 2) := by
        funext t; simp only [Finset.sum_apply]
      rw [hfn] at hs
      refine (hs.sub (hasDerivAt_const 0 (1 : ℝ))).congr_deriv ?_
      unfold vecDot; rw [Finset.mul_sum, sub_zero]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      change 2 * (w i + 0 * uw i) * uw i = 2 * (w i * uw i); ring
    have hzw_d : HasDerivAt (fun t : ℝ =>
        vecDot (fkmLeft k (fun b => y b + t * u b)) (fkmRight k (fun b => y b + t * u b)))
        (vecDot uz w + vecDot z uw) 0 := by
      unfold vecDot
      have hs := HasDerivAt.sum (u := (Finset.univ : Finset (Fin (k + 2))))
        (fun i _ => (hlin_z i).mul (hlin_w i))
      have hfn : (∑ i : Fin (k + 2),
          ((fun t : ℝ => fkmLeft k (fun b => y b + t * u b) i) *
           (fun t : ℝ => fkmRight k (fun b => y b + t * u b) i))) =
          (fun t : ℝ => ∑ i : Fin (k + 2),
            fkmLeft k (fun b => y b + t * u b) i * fkmRight k (fun b => y b + t * u b) i) := by
        funext t; simp only [Finset.sum_apply, Pi.mul_apply]
      rw [hfn] at hs
      refine hs.congr_deriv ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      change uz i * (w i + 0 * uw i) + (z i + 0 * uz i) * uw i = uz i * w i + z i * uw i; ring
    have htot := ((phd_sq hnz_d).add (phd_sq hnw_d)).add (phd_sq hzw_d)
    refine htot.congr_deriv ?_
    rw [hy0, fkm_sum_split k]
    unfold stiefelDistSqGrad
    simp_rw [fkmJoin_leftIdx, fkmJoin_rightIdx]
    change 2 * (vecNormSq z - 1) * (2 * vecDot z uz) +
        2 * (vecNormSq w - 1) * (2 * vecDot w uw) +
        2 * vecDot z w * (vecDot uz w + vecDot z uw) =
      (∑ i, (4 * (vecNormSq z - 1) * z i + 2 * vecDot z w * w i) * uz i) +
      (∑ i, (4 * (vecNormSq w - 1) * w i + 2 * vecDot z w * z i) * uw i)
    unfold vecDot
    simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hcomm1 : ∑ i : Fin (k + 2), uz i * w i = ∑ i : Fin (k + 2), w i * uz i :=
      Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    rw [hcomm1]; ring

/-- Global `C¹` compactly-supported extension `(F_cut, dF_cut)` on `ℝ^{2k+4}` agreeing with `(F, dF)`
on `Set.range (fkmStiefelEmbed k)` and vanishing whenever `∃ a, 2 ≤ |y a|`. -/
theorem exists_stiefel_cutoff_extension {k : ℕ}
    {U : Set (Fin (2 * k + 4) → ℝ)} (hU : IsOpen U)
    (hsub : ∀ p : StiefelV2 k, fkmStiefelEmbed k p ∈ U)
    {F : (Fin (2 * k + 4) → ℝ) → ℝ} {dF : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ}
    (hF : HasContPartialsOn U F dF) :
    ∃ (F_cut : (Fin (2 * k + 4) → ℝ) → ℝ)
      (dF_cut : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ),
      Continuous F_cut ∧
      (∀ a, Continuous (fun y => dF_cut y a)) ∧
      HasContPartialsOn Set.univ F_cut dF_cut ∧
      (∀ p : StiefelV2 k, F_cut (fkmStiefelEmbed k p) = F (fkmStiefelEmbed k p) ∧
        ∀ a, dF_cut (fkmStiefelEmbed k p) a = dF (fkmStiefelEmbed k p) a) ∧
      (∀ y : Fin (2 * k + 4) → ℝ, (∃ a, (2 : ℝ) ≤ |y a|) →
        F_cut y = 0 ∧ ∀ b, dF_cut y b = 0) := by
  let box2 : Set (Fin (2 * k + 4) → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-2 : ℝ) 2)
  have hbox2_comp : IsCompact box2 := isCompact_univ_pi (fun _ => isCompact_Icc)
  let K_out : Set (Fin (2 * k + 4) → ℝ) := box2 \ U
  have hK_comp : IsCompact K_out := hbox2_comp.diff hU
  have hs_ex : ∃ s₀ : ℝ, 0 < s₀ ∧ 2 * s₀ < 1 ∧
      ∀ y : Fin (2 * k + 4) → ℝ, stiefelDistSq k y ≤ 2 * s₀ → y ∈ U := by
    by_cases hne : K_out.Nonempty
    · obtain ⟨y₀, hy₀_mem, hy₀_min⟩ := hK_comp.exists_isMinOn hne
        (stiefelDistSq_hasContPartialsOn k).1.continuousOn
      have hy₀_pos : 0 < stiefelDistSq k y₀ := by
        rcases eq_or_lt_of_le (stiefelDistSq_nonneg k y₀) with h0 | hgt
        · exfalso
          obtain ⟨p, rfl⟩ := (stiefelDistSq_eq_zero_iff k y₀).mp h0.symm
          exact hy₀_mem.2 (hsub p)
        · exact hgt
      let s₀ : ℝ := min (1 / 8) (stiefelDistSq k y₀ / 4)
      have hs₀_pos : 0 < s₀ := lt_min (by norm_num) (by positivity)
      refine ⟨s₀, hs₀_pos, by have : s₀ ≤ 1 / 8 := min_le_left _ _; linarith, fun y hy => ?_⟩
      by_contra hnot_U
      have hy_le1 : stiefelDistSq k y ≤ 1 := by
        have : s₀ ≤ 1 / 8 := min_le_left _ _; linarith
      have hy_box : y ∈ box2 := fun a _ => abs_le.mp (stiefelDistSq_coord_le_two hy_le1 a)
      have hmin : stiefelDistSq k y₀ ≤ stiefelDistSq k y := hy₀_min ⟨hy_box, hnot_U⟩
      have hs2 : s₀ ≤ stiefelDistSq k y₀ / 4 := min_le_right _ _
      linarith
    · refine ⟨1 / 8, by norm_num, by norm_num, fun y hy => ?_⟩
      by_contra hnot_U
      have hy_box : y ∈ box2 := fun a _ => abs_le.mp (stiefelDistSq_coord_le_two (by linarith) a)
      exact hne ⟨y, hy_box, hnot_U⟩
  obtain ⟨s₀, hs₀_pos, hs₀_lt1, hs₀_in_U⟩ := hs_ex
  let χ : (Fin (2 * k + 4) → ℝ) → ℝ := fun y => plateauCutoff s₀ (stiefelDistSq k y)
  let dχ : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ :=
    fun y a => plateauCutoffDeriv s₀ (stiefelDistSq k y) * stiefelDistSqGrad k y a
  have hχ_part : HasContPartialsOn Set.univ χ dχ :=
    (stiefelDistSq_hasContPartialsOn k).2.comp_real
      (stiefelDistSq_hasContPartialsOn k).1.continuousOn
      (continuous_plateauCutoffDeriv s₀) (hasDerivAt_plateauCutoff hs₀_pos)
  have hχ_cont : Continuous χ := continuousOn_univ.mp (hχ_part.continuousOn_of_isOpen isOpen_univ)
  let F_cut : (Fin (2 * k + 4) → ℝ) → ℝ := fun y => χ y * F y
  let dF_cut : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ :=
    fun y a => dχ y a * F y + χ y * dF y a
  have hFc_U : ContinuousOn F U := hF.continuousOn_of_isOpen hU
  have hpart_U : HasContPartialsOn U F_cut dF_cut :=
    HasContPartialsOn.mul hχ_cont.continuousOn hFc_U (hχ_part.mono (Set.subset_univ U)) hF
  let U₂ : Set (Fin (2 * k + 4) → ℝ) := {y | 2 * s₀ < stiefelDistSq k y}
  have hU₂ : IsOpen U₂ := isOpen_lt continuous_const (stiefelDistSq_hasContPartialsOn k).1
  have hzero_ge : ∀ y : Fin (2 * k + 4) → ℝ, 2 * s₀ ≤ stiefelDistSq k y →
      F_cut y = 0 ∧ ∀ b, dF_cut y b = 0 := by
    intro y hy
    have habs : 2 * s₀ ≤ |stiefelDistSq k y| := le_trans hy (le_abs_self _)
    obtain ⟨hc0, hdc0⟩ := plateauCutoff_eq_zero_of_ge hs₀_pos habs
    refine ⟨by dsimp [F_cut, χ]; rw [hc0, zero_mul], fun b => ?_⟩
    dsimp [dF_cut, χ, dχ]; rw [hc0, hdc0, zero_mul, zero_mul, zero_mul, add_zero]
  have hpart_U₂ : HasContPartialsOn U₂ F_cut dF_cut :=
    (HasContPartialsOn.const U₂ 0).congr_open hU₂
      (fun y hy => (hzero_ge y (le_of_lt hy)).1)
      (fun y hy b => (hzero_ge y (le_of_lt hy)).2 b)
  have hcov : (Set.univ : Set (Fin (2 * k + 4) → ℝ)) ⊆ U ∪ U₂ := by
    intro y _
    rcases le_or_gt (stiefelDistSq k y) (2 * s₀) with hle | hgt
    · exact Or.inl (hs₀_in_U y hle)
    · exact Or.inr hgt
  have hpart_univ : HasContPartialsOn Set.univ F_cut dF_cut :=
    HasContPartialsOn.of_open_cover hU hU₂ hcov hpart_U hpart_U₂
  refine ⟨F_cut, dF_cut,
    continuousOn_univ.mp (hpart_univ.continuousOn_of_isOpen isOpen_univ),
    fun a => continuousOn_univ.mp (hpart_univ.grad_contOn a),
    hpart_univ, fun p => ?_, fun y ⟨a, ha⟩ => ?_⟩
  · have hd0 : stiefelDistSq k (fkmStiefelEmbed k p) = 0 :=
      (stiefelDistSq_eq_zero_iff k _).mpr ⟨p, rfl⟩
    have habs0 : |stiefelDistSq k (fkmStiefelEmbed k p)| ≤ s₀ := by
      rw [hd0, abs_zero]; exact le_of_lt hs₀_pos
    obtain ⟨hc1, hdc0⟩ := plateauCutoff_eq_one_of_le hs₀_pos habs0
    refine ⟨by dsimp [F_cut, χ]; rw [hc1, one_mul], fun a => ?_⟩
    dsimp [dF_cut, χ, dχ]; rw [hc1, hdc0, zero_mul, zero_mul, one_mul, zero_add]
  · apply hzero_ge y
    by_contra hlt; rw [not_le] at hlt
    have hy_sq : (y a) ^ 2 < 4 := by
      unfold stiefelDistSq at hlt
      have hz_lt : vecNormSq (fkmLeft k y) < 1 + Real.sqrt (2 * s₀) := by
        have h1 : (vecNormSq (fkmLeft k y) - 1) ^ 2 < (Real.sqrt (2 * s₀)) ^ 2 := by
          rw [Real.sq_sqrt (by positivity)]
          nlinarith [sq_nonneg (vecNormSq (fkmRight k y) - 1),
            sq_nonneg (vecDot (fkmLeft k y) (fkmRight k y))]
        nlinarith [Real.sqrt_nonneg (2 * s₀)]
      have hw_lt : vecNormSq (fkmRight k y) < 1 + Real.sqrt (2 * s₀) := by
        have h1 : (vecNormSq (fkmRight k y) - 1) ^ 2 < (Real.sqrt (2 * s₀)) ^ 2 := by
          rw [Real.sq_sqrt (by positivity)]
          nlinarith [sq_nonneg (vecNormSq (fkmLeft k y) - 1),
            sq_nonneg (vecDot (fkmLeft k y) (fkmRight k y))]
        nlinarith [Real.sqrt_nonneg (2 * s₀)]
      have hs_sqrt : Real.sqrt (2 * s₀) < 1 := by
        have h1 : (Real.sqrt (2 * s₀)) ^ 2 < 1 := by
          rw [Real.sq_sqrt (by positivity)]; exact hs₀_lt1
        nlinarith [Real.sqrt_nonneg (2 * s₀)]
      by_cases ha_lt : a.1 < k + 2
      · let ia : Fin (k + 2) := ⟨a.1, ha_lt⟩
        have hle : (fkmLeft k y ia) ^ 2 ≤ vecNormSq (fkmLeft k y) :=
          Finset.single_le_sum (fun j _ => sq_nonneg (fkmLeft k y j)) (Finset.mem_univ ia)
        change (fkmLeft k y ia) ^ 2 < 4; linarith
      · let ia : Fin (k + 2) := ⟨a.1 - (k + 2), by omega⟩
        have h1 : y a = fkmRight k y ia := by
          unfold fkmRight fkmRightIdx; congr 1; apply Fin.ext; dsimp [ia]; omega
        have hle : (fkmRight k y ia) ^ 2 ≤ vecNormSq (fkmRight k y) :=
          Finset.single_le_sum (fun j _ => sq_nonneg (fkmRight k y j)) (Finset.mem_univ ia)
        rw [h1]; linarith
    have hge4 : (4 : ℝ) ≤ (y a) ^ 2 := by
      have : (2 : ℝ) ^ 2 ≤ |y a| ^ 2 := pow_le_pow_left₀ (by norm_num) ha 2
      rw [sq_abs] at this; linarith
    linarith

/-- 1D Fundamental Theorem of Calculus along a single coordinate `j : Fin d` on `[-3, 3]^d`:
if `g` vanishes whenever `|z j| = 3` and has `j`-coordinate derivative `g'`, then `∫_{[-3,3]^d} g' = 0`. -/
lemma cubeIntegral_coord_deriv_eq_zero :
    ∀ {d : ℕ} (j : Fin d) {g g' : (Fin d → ℝ) → ℝ}
      (_hg : Continuous g) (hg' : Continuous g')
      (_hd : ∀ (z : Fin d → ℝ) (t : ℝ),
        HasDerivAt (fun s : ℝ => g (Function.update z j s)) (g' (Function.update z j t)) t)
      (_hbd : ∀ z : Fin d → ℝ, |z j| = 3 → g z = 0),
      (cubeIntegral d).eval (fun z : CubeBox d => g' (fun b => (z b).1))
        (continuous_u_on_cubeBox hg') = 0
  | 0, j, _, _, _, _, _, _ => Fin.elim0 j
  | d + 1, j, g, g', hg, hg', hd, hbd => by
      have hle : (-3 : ℝ) ≤ 3 := by norm_num
      revert hd hbd
      refine Fin.cases ?_ (fun j' => ?_) j <;> intro hd hbd
      · -- Case `j = 0`: swap `cInt (-3) 3` and `cubeIntegral d`:
        let G0 : ℝ × CubeBox d → ℝ := fun q =>
          g' (Fin.cons q.1 (fun b => (q.2 b).1))
        have hG0_c : Continuous G0 :=
          hg'.comp (continuous_pi (Fin.cases continuous_fst
            (fun b => continuous_subtype_val.comp ((continuous_apply b).comp continuous_snd))))
        have hstep_eq :
            (cubeIntegral (d + 1)).eval (fun z => g' (fun b => (z b).1))
              (continuous_u_on_cubeBox hg') =
            cInt (-3) 3 (fun t =>
              (cubeIntegral d).eval (fun z' => G0 (t, z')) (gcont_slice_left hG0_c t)) := by
          change cInt (-3) 3 (fun t =>
            (cubeIntegral d).eval (fun z' => g' (fun b => (cubeCons t z' b).1)) _) = _
          refine cInt_congr hle (fun t ht => (cubeIntegral d).eval_congr _ _ (fun z' => ?_))
          dsimp [G0]; congr 1; funext b
          refine Fin.cases ?_ (fun b' => rfl) b
          show (clampThree t).1 = t
          exact clampThree_val_of_mem ht
        rw [hstep_eq, ← (cubeIntegral d).cInt_comm hle hG0_c]
        have hslice0 : ∀ z' : CubeBox d, cInt (-3) 3 (fun t => G0 (t, z')) = 0 := by
          intro z'
          let z₀ : Fin (d + 1) → ℝ := Fin.cons 0 (fun b => (z' b).1)
          have hupd : ∀ s : ℝ, Fin.cons s (fun b => (z' b).1) = Function.update z₀ 0 s := by
            intro s; funext b; refine Fin.cases ?_ (fun b' => ?_) b
            · simp
            · simp [z₀]
          have hd_z : ∀ t ∈ Set.Icc (-3 : ℝ) 3,
              HasDerivAt (fun s : ℝ => g (Function.update z₀ 0 s)) (G0 (t, z')) t := by
            intro t _; dsimp [G0]; rw [hupd t]; exact hd z₀ t
          rw [cInt_deriv_eq_sub hle (gcont_slice_right hG0_c z').continuousOn hd_z,
            hbd _ (by rw [Function.update_self]; norm_num),
            hbd _ (by rw [Function.update_self]; norm_num), sub_self]
        rw [(cubeIntegral d).eval_congr _ (pcont_const 0) hslice0, (cubeIntegral d).map_zero]
      · -- Case `j = j'.succ`: apply induction hypothesis on each `t`-slice:
        change cInt (-3) 3 (fun t =>
          (cubeIntegral d).eval (fun z' => g' (fun b => (cubeCons t z' b).1)) _) = 0
        have hslice_t : ∀ t ∈ Set.Icc (-3 : ℝ) 3,
            (cubeIntegral d).eval (fun z' => g' (fun b => (cubeCons t z' b).1))
              (continuous_cubeCons_slice d (continuous_u_on_cubeBox hg') t) = 0 := by
          intro t ht
          let gt : (Fin d → ℝ) → ℝ := fun w => g (Fin.cons (α := fun _ => ℝ) t w)
          let g't : (Fin d → ℝ) → ℝ := fun w => g' (Fin.cons (α := fun _ => ℝ) t w)
          have hcons_c : Continuous (fun w : Fin d → ℝ => Fin.cons (α := fun _ => ℝ) t w) :=
            continuous_pi (fun i => by
              refine Fin.cases ?_ (fun b => ?_) i
              · exact pcont_const t
              · exact (continuous_apply b : Continuous (fun w : Fin d → ℝ => w b)))
          have hgt_c : Continuous gt := hg.comp hcons_c
          have hg't_c : Continuous g't := hg'.comp hcons_c
          have hupd_cons : ∀ (w : Fin d → ℝ) (s : ℝ),
              Fin.cons (α := fun _ => ℝ) t (Function.update w j' s) =
                Function.update (Fin.cons (α := fun _ => ℝ) t w) j'.succ s := by
            intro w s; funext b; refine Fin.cases ?_ (fun b' => ?_) b
            · rw [Function.update_of_ne (Fin.succ_ne_zero j').symm]; rfl
            · by_cases hb : b' = j'
              · subst hb; simp
              · have hbs : b'.succ ≠ j'.succ := fun h => hb (Fin.succ_injective _ h)
                simp [hb, hbs]
          have hih := cubeIntegral_coord_deriv_eq_zero j' hgt_c hg't_c
            (fun w τ => by
              dsimp [gt, g't]
              have hfn : (fun s : ℝ => g (Fin.cons (α := fun _ => ℝ) t (Function.update w j' s))) =
                  (fun s : ℝ => g (Function.update (Fin.cons (α := fun _ => ℝ) t w) j'.succ s)) := by
                funext s; rw [hupd_cons]
              rw [hfn, hupd_cons]; exact hd (Fin.cons (α := fun _ => ℝ) t w) τ)
            (fun w hw => hbd (Fin.cons (α := fun _ => ℝ) t w) (by simpa using hw))
          refine ((cubeIntegral d).eval_congr _ (continuous_u_on_cubeBox hg't_c)
            (fun z' => ?_)).trans hih
          dsimp [g't]; congr 1; funext b
          refine Fin.cases ?_ (fun b' => rfl) b
          show (clampThree t).1 = t
          exact clampThree_val_of_mem ht
        rw [cInt_congr hle hslice_t, cInt_const]; ring

/-- For a globally `C¹` function `(u, du)` vanishing whenever `∃ a, 2 ≤ |z a|` and `r ≠ 0`:
1. `mollifyGrad r u hu y j = mollify r (fun z => du z j) (hdu_c j) y` (`∀ y, j`), and
2. `y ↦ mollifyGrad r u hu y i` is globally `C¹` with symmetric mixed partial derivatives
   `h₂ y i a = h₂ y a i` whenever `i ≠ a`. -/
theorem mollify_compact_grad_eq_and_hess_symm {d : ℕ} {r : ℝ} (hr : r ≠ 0)
    {u : (Fin d → ℝ) → ℝ} {du : (Fin d → ℝ) → Fin d → ℝ}
    (hu_c : Continuous u) (hdu_c : ∀ j, Continuous (fun z => du z j))
    (hpart : HasContPartialsOn Set.univ u du)
    (hsupp : ∀ z : Fin d → ℝ, (∃ a, (2 : ℝ) ≤ |z a|) → u z = 0) :
    (∀ (y : Fin d → ℝ) (j : Fin d),
      mollifyGrad r u hu_c y j = mollify r (fun z => du z j) (hdu_c j) y) ∧
    (∀ (y : Fin d → ℝ) (i a : Fin d), i ≠ a →
      mollifyGrad r (fun z => du z i) (hdu_c i) y a =
        mollifyGrad r (fun z => du z a) (hdu_c a) y i) := by
  have hu_coord_deriv : ∀ (z : Fin d → ℝ) (j : Fin d) (t : ℝ),
      HasDerivAt (fun s : ℝ => u (Function.update z j s)) (du (Function.update z j t) j) t := by
    intro z j t
    let zt := Function.update z j t
    have hcurve := hpart.hasDerivAt_curve isOpen_univ (Set.mem_univ zt)
      (γ := fun s => Function.update z j s)
      (γ' := fun b => if b = j then 1 else 0) (t₀ := t)
      (fun b => by
        by_cases hbj : b = j
        · subst hbj; simp only [Function.update_self, ↓reduceIte]; exact hasDerivAt_id' t
        · simp only [Function.update_of_ne hbj, hbj, ↓reduceIte]; exact hasDerivAt_const t (z b))
    refine hcurve.congr_deriv ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    have h0 : ∑ b ∈ Finset.univ.erase j, du zt b * (if b = j then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero (fun b hb => by simp [Finset.ne_of_mem_erase hb])
    rw [h0, add_zero]; simp
  have hc_coord : ∀ b : Fin d, Continuous (fun z : Fin d → ℝ => z b) :=
    fun b => continuous_apply b
  constructor
  · -- Part 1: `mollifyGrad r u y j = mollify r (du · j) y`:
    intro y j
    let ker : (Fin d → ℝ) → ℝ := fun z => ∏ b : Fin d, ((1 / r) * bell1D ((y b - z b) / r))
    let kerP : (Fin d → ℝ) → ℝ := fun z =>
      ((1 / r ^ 2) * bell1DDeriv ((y j - z j) / r)) *
        ∏ b ∈ Finset.univ.erase j, ((1 / r) * bell1D ((y b - z b) / r))
    have hker_c : Continuous ker :=
      pcont_finsetProd Finset.univ (fun b _ =>
        pcont_const_mul (1 / r)
          (continuous_bell1D.comp (pcont_div_const (pcont_sub (pcont_const (y b)) (hc_coord b)) r)))
    have hkerP_c : Continuous kerP :=
      pcont_mul
        (pcont_const_mul (1 / r ^ 2)
          (continuous_bell1DDeriv.comp (pcont_div_const (pcont_sub (pcont_const (y j)) (hc_coord j)) r)))
        (pcont_finsetProd (Finset.univ.erase j) (fun b _ =>
          pcont_const_mul (1 / r)
            (continuous_bell1D.comp (pcont_div_const (pcont_sub (pcont_const (y b)) (hc_coord b)) r))))
    have hker_d : ∀ (z : Fin d → ℝ) (t : ℝ),
        HasDerivAt (fun s : ℝ => ker (Function.update z j s)) (-kerP (Function.update z j t)) t := by
      intro z t
      let C_rest : ℝ := ∏ b ∈ Finset.univ.erase j,
        ((1 / r) * bell1D ((y b - Function.update z j t b) / r))
      have hprod_split : ∀ s : ℝ, ker (Function.update z j s) =
          ((1 / r) * bell1D ((y j - s) / r)) * C_rest := by
        intro s; dsimp [ker, C_rest]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        simp only [Function.update_self]
        congr 1; refine Finset.prod_congr rfl (fun b hb => ?_)
        have hne : b ≠ j := Finset.ne_of_mem_erase hb
        simp [Function.update_of_ne hne]
      have harg_d : HasDerivAt (fun s : ℝ => (y j - s) / r) (-1 / r) t := by
        have h1 : HasDerivAt (fun s : ℝ => y j - s) (-1) t :=
          ((hasDerivAt_const t (y j)).sub (hasDerivAt_id' t)).congr_deriv (by ring)
        exact phd_div_const h1 r
      have h1d := phd_const_mul (1 / r)
        (HasDerivAt.comp t (hasDerivAt_bell1D ((y j - t) / r)) harg_d)
      have hfn : (fun s : ℝ => ker (Function.update z j s)) =
          (fun s : ℝ => ((1 / r) * bell1D ((y j - s) / r)) * C_rest) := funext hprod_split
      rw [hfn]
      refine (h1d.mul_const C_rest).congr_deriv ?_
      dsimp [kerP, C_rest]; simp only [Function.update_self]
      field_simp [hr]
    have hzero := cubeIntegral_coord_deriv_eq_zero j (pcont_mul hu_c hker_c)
      (pcont_sub (pcont_mul (hdu_c j) hker_c) (pcont_mul hu_c hkerP_c))
      (fun z t => ((hu_coord_deriv z j t).mul (hker_d z t)).congr_deriv (by ring))
      (fun z hz => by show u z * ker z = 0; rw [hsupp z ⟨j, by linarith⟩, zero_mul])
    have hc1 := pcont_mul (continuous_u_on_cubeBox (hdu_c j)) (continuous_bellKernel_slice d r y)
    have hc2 := pcont_mul (continuous_u_on_cubeBox hu_c) (continuous_bellKernelPartial_slice d r j y)
    have hsub_eq :
        (cubeIntegral d).eval (fun z : CubeBox d =>
          du (fun b => (z b).1) j * ker (fun b => (z b).1) -
            u (fun b => (z b).1) * kerP (fun b => (z b).1))
          (continuous_u_on_cubeBox (pcont_sub (pcont_mul (hdu_c j) hker_c) (pcont_mul hu_c hkerP_c))) =
        mollify r (fun z => du z j) (hdu_c j) y - mollifyGrad r u hu_c y j := by
      unfold mollify mollifyGrad
      rw [← (cubeIntegral d).map_sub _ _ hc1 hc2 (hs := pcont_sub hc1 hc2)]
      exact (cubeIntegral d).eval_congr _ _ (fun _ => rfl)
    rw [hsub_eq] at hzero
    linarith
  · -- Part 2: `mollifyGrad r (du · i) y a = mollifyGrad r (du · a) y i` for `i ≠ a`:
    intro y i a hia
    let ker2 : Fin d → Fin d → (Fin d → ℝ) → ℝ := fun p q z =>
      ((1 / r ^ 2) * bell1DDeriv ((y p - z p) / r)) *
      ((1 / r ^ 2) * bell1DDeriv ((y q - z q) / r)) *
      ∏ b ∈ (Finset.univ.erase q).erase p, ((1 / r) * bell1D ((y b - z b) / r))
    have hker2_all : ∀ p q : Fin d, Continuous (ker2 p q) := fun p q =>
      pcont_mul
        (pcont_mul
          (pcont_const_mul (1 / r ^ 2) (continuous_bell1DDeriv.comp
            (pcont_div_const (pcont_sub (pcont_const (y p)) (hc_coord p)) r)))
          (pcont_const_mul (1 / r ^ 2) (continuous_bell1DDeriv.comp
            (pcont_div_const (pcont_sub (pcont_const (y q)) (hc_coord q)) r))))
        (pcont_finsetProd ((Finset.univ.erase q).erase p) (fun b _ =>
          pcont_const_mul (1 / r) (continuous_bell1D.comp
            (pcont_div_const (pcont_sub (pcont_const (y b)) (hc_coord b)) r))))
    have hibp_pair : ∀ (p q : Fin d), p ≠ q →
        mollifyGrad r (fun z => du z p) (hdu_c p) y q =
          (cubeIntegral d).eval (fun z : CubeBox d => u (fun b => (z b).1) *
            ker2 p q (fun b => (z b).1))
            (continuous_u_on_cubeBox (pcont_mul hu_c (hker2_all p q))) := by
      intro p q hpq
      let kerPq : (Fin d → ℝ) → ℝ := fun z =>
        ((1 / r ^ 2) * bell1DDeriv ((y q - z q) / r)) *
          ∏ b ∈ Finset.univ.erase q, ((1 / r) * bell1D ((y b - z b) / r))
      have hkerPq_c : Continuous kerPq :=
        pcont_mul
          (pcont_const_mul (1 / r ^ 2)
            (continuous_bell1DDeriv.comp (pcont_div_const (pcont_sub (pcont_const (y q)) (hc_coord q)) r)))
          (pcont_finsetProd (Finset.univ.erase q) (fun b _ =>
            pcont_const_mul (1 / r)
              (continuous_bell1D.comp (pcont_div_const (pcont_sub (pcont_const (y b)) (hc_coord b)) r))))
      have hker2_c : Continuous (ker2 p q) := hker2_all p q
      have hp_mem : p ∈ Finset.univ.erase q := Finset.mem_erase.mpr ⟨hpq, Finset.mem_univ p⟩
      have hkerPq_d : ∀ (z : Fin d → ℝ) (t : ℝ),
          HasDerivAt (fun s : ℝ => kerPq (Function.update z p s))
            (-(ker2 p q (Function.update z p t))) t := by
        intro z t
        let C_rest : ℝ := ((1 / r ^ 2) * bell1DDeriv ((y q - z q) / r)) *
          ∏ b ∈ (Finset.univ.erase q).erase p,
            ((1 / r) * bell1D ((y b - Function.update z p t b) / r))
        have hsplit : ∀ s : ℝ, kerPq (Function.update z p s) =
            ((1 / r) * bell1D ((y p - s) / r)) * C_rest := by
          intro s; dsimp [kerPq, C_rest]
          rw [← Finset.mul_prod_erase (Finset.univ.erase q) _ hp_mem]
          simp only [Function.update_self, Function.update_of_ne hpq.symm]
          have hpr : (∏ b ∈ (Finset.univ.erase q).erase p,
              ((1 / r) * bell1D ((y b - Function.update z p s b) / r))) =
            (∏ b ∈ (Finset.univ.erase q).erase p,
              ((1 / r) * bell1D ((y b - Function.update z p t b) / r))) := by
            refine Finset.prod_congr rfl (fun b hb => ?_)
            have hbp : b ≠ p := (Finset.mem_erase.mp hb).1
            simp [Function.update_of_ne hbp]
          rw [hpr]; ring
        have harg_d : HasDerivAt (fun s : ℝ => (y p - s) / r) (-1 / r) t :=
          phd_div_const (((hasDerivAt_const t (y p)).sub (hasDerivAt_id' t)).congr_deriv (by ring)) r
        have h1d := phd_const_mul (1 / r)
          (HasDerivAt.comp t (hasDerivAt_bell1D ((y p - t) / r)) harg_d)
        rw [show (fun s : ℝ => kerPq (Function.update z p s)) = _ from funext hsplit]
        refine (h1d.mul_const C_rest).congr_deriv ?_
        dsimp [ker2, C_rest]
        simp only [Function.update_self, Function.update_of_ne hpq.symm]
        field_simp [hr]
      have hzero := cubeIntegral_coord_deriv_eq_zero p (pcont_mul hu_c hkerPq_c)
        (pcont_sub (pcont_mul (hdu_c p) hkerPq_c) (pcont_mul hu_c hker2_c))
        (fun z t => ((hu_coord_deriv z p t).mul (hkerPq_d z t)).congr_deriv (by ring))
        (fun z hz => by show u z * kerPq z = 0; rw [hsupp z ⟨p, by linarith⟩, zero_mul])
      have hc1 := pcont_mul (continuous_u_on_cubeBox (hdu_c p)) (continuous_bellKernelPartial_slice d r q y)
      have hc2 := continuous_u_on_cubeBox (pcont_mul hu_c hker2_c)
      have hsub_eq :
          (cubeIntegral d).eval (fun z : CubeBox d =>
            du (fun b => (z b).1) p * kerPq (fun b => (z b).1) -
              u (fun b => (z b).1) * ker2 p q (fun b => (z b).1))
            (continuous_u_on_cubeBox (pcont_sub (pcont_mul (hdu_c p) hkerPq_c) (pcont_mul hu_c hker2_c))) =
          mollifyGrad r (fun z => du z p) (hdu_c p) y q -
            (cubeIntegral d).eval (fun z : CubeBox d =>
              u (fun b => (z b).1) * ker2 p q (fun b => (z b).1)) hc2 := by
        unfold mollifyGrad
        rw [← (cubeIntegral d).map_sub _ _ hc1 hc2 (hs := pcont_sub hc1 hc2)]
        exact (cubeIntegral d).eval_congr _ _ (fun _ => rfl)
      rw [hsub_eq] at hzero
      linarith
    rw [hibp_pair i a hia, hibp_pair a i hia.symm]
    refine (cubeIntegral d).eval_congr _ _ (fun z => ?_)
    congr 1; dsimp [ker2]
    have hset_eq : (Finset.univ.erase a).erase i = (Finset.univ.erase i).erase a := by
      ext b; simp [and_comm]
    rw [hset_eq]; ring

/-- Uniform approximation on `Set.range (fkmStiefelEmbed k)` (`|y a| ≤ 1`) of any continuous
`u : ℝ^{2k+4} → ℝ` by `mollify r u hu` as `r → 0⁺`. -/
lemma mollify_uniform_approx_on_stiefel {k : ℕ}
    {u : (Fin (2 * k + 4) → ℝ) → ℝ} (hu : Continuous u)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 ∧
      ∀ {r : ℝ}, 0 < r → r ≤ r₀ →
        ∀ p : StiefelV2 k,
          |mollify r u hu (fkmStiefelEmbed k p) - u (fkmStiefelEmbed k p)| ≤ ε := by
  let box3 : Set (Fin (2 * k + 4) → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-3 : ℝ) 3)
  have hbox_compact : IsCompact box3 := isCompact_univ_pi (fun _ => isCompact_Icc)
  have huc := hbox_compact.uniformContinuousOn_of_continuous hu.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨η, hη_pos, hη⟩ := huc ε hε
  let r₀ : ℝ := min 1 (η / 2)
  have hr₀_pos : 0 < r₀ := lt_min zero_lt_one (half_pos hη_pos)
  refine ⟨r₀, hr₀_pos, min_le_left _ _, fun {r} hr_pos hr_le p => ?_⟩
  have hr_le1 : r ≤ 1 := le_trans hr_le (min_le_left _ _)
  let y := fkmStiefelEmbed k p
  have hy_coord : ∀ a : Fin (2 * k + 4), |y a| ≤ 1 := abs_fkmStiefelEmbed_le_one k p
  have hker_c : Continuous (fun z : CubeBox (2 * k + 4) => bellKernel r y z) :=
    continuous_bellKernel_slice (2 * k + 4) r y
  have hker_int : (cubeIntegral (2 * k + 4)).eval (fun z => bellKernel r y z) hker_c = 1 := by
    let h1d : Fin (2 * k + 4) → ℝ → ℝ := fun a t => (1 / r) * bell1D ((y a - t) / r)
    have hh1d : ∀ a : Fin (2 * k + 4), Continuous (h1d a) := fun a =>
      pcont_const_mul (1 / r)
        (continuous_bell1D.comp (pcont_div_const (pcont_sub (pcont_const (y a)) continuous_id) r))
    have hprod := cubeIntegral_prod (2 * k + 4) h1d hh1d
    have hcongr_p :
        (cubeIntegral (2 * k + 4)).eval (fun z => bellKernel r y z) hker_c =
        (cubeIntegral (2 * k + 4)).eval (fun z => ∏ a : Fin (2 * k + 4), h1d a (z a).1)
          (continuous_finsetProd Finset.univ (fun a _ =>
            (hh1d a).comp (continuous_subtype_val.comp (continuous_apply a)))) :=
      (cubeIntegral (2 * k + 4)).eval_congr _ _ (fun _ => rfl)
    rw [hcongr_p, hprod]
    have h1 : ∀ a : Fin (2 * k + 4), cInt (-3) 3 (h1d a) = 1 :=
      fun a => cInt_scaled_bell1D_eq_one (hy_coord a) hr_pos hr_le1
    simp_rw [h1, Finset.prod_const_one]
  have hker_nn : ∀ z : CubeBox (2 * k + 4), 0 ≤ bellKernel r y z := by
    intro z; unfold bellKernel
    exact Finset.prod_nonneg (fun a _ => mul_nonneg (by positivity) (bell1D_nonneg _))
  have hu_box := continuous_u_on_cubeBox hu
  have hdiff_c : Continuous (fun z : CubeBox (2 * k + 4) =>
      (u (fun a => (z a).1) - u y) * bellKernel r y z) :=
    pcont_mul (pcont_sub hu_box (pcont_const (u y))) hker_c
  have hdiff_eq :
      mollify r u hu y - u y =
        (cubeIntegral (2 * k + 4)).eval
          (fun z => (u (fun a => (z a).1) - u y) * bellKernel r y z) hdiff_c := by
    unfold mollify
    have hc1 := pcont_mul hu_box hker_c
    have hc2 := pcont_const_mul (u y) hker_c
    have h1 : u y = (cubeIntegral (2 * k + 4)).eval (fun z => u y * bellKernel r y z) hc2 := by
      rw [(cubeIntegral (2 * k + 4)).map_const_mul (u y) _ hker_c (hcf := hc2), hker_int, mul_one]
    conv_lhs => rw [h1]
    rw [← (cubeIntegral (2 * k + 4)).map_sub _ _ hc1 hc2 (hs := pcont_sub hc1 hc2)]
    exact (cubeIntegral (2 * k + 4)).eval_congr _ _ (fun _ => by ring)
  have hpt_bnd : ∀ z : CubeBox (2 * k + 4),
      |(u (fun a => (z a).1) - u y) * bellKernel r y z| ≤ ε * bellKernel r y z := by
    intro z
    by_cases hsup : ∀ a : Fin (2 * k + 4), |(y a - (z a).1) / r| < 1
    · have hz_mem : (fun a => (z a).1) ∈ box3 := fun a _ => (z a).2
      have hy_mem : y ∈ box3 := fun a _ => by
        have hb := abs_le.mp (hy_coord a); constructor <;> linarith
      have hdist : dist (fun a => (z a).1) y < η := by
        rw [dist_pi_lt_iff hη_pos]; intro a
        have h1 := (abs_lt.mp (hsup a))
        have h2 : |y a - (z a).1| < r := by
          rw [← div_lt_one hr_pos, ← abs_of_pos hr_pos, ← abs_div]
          exact hsup a
        rw [Real.dist_eq, abs_sub_comm]
        have hr_eta : r ≤ η / 2 := le_trans hr_le (min_le_right _ _)
        linarith
      have hclose : |u (fun a => (z a).1) - u y| ≤ ε :=
        le_of_lt (by simpa [Real.dist_eq] using hη _ hz_mem y hy_mem hdist)
      rw [abs_mul, abs_of_nonneg (hker_nn z)]
      exact mul_le_mul_of_nonneg_right hclose (hker_nn z)
    · push Not at hsup
      obtain ⟨a₀, ha₀⟩ := hsup
      have h0 : bellKernel r y z = 0 := by
        unfold bellKernel
        exact Finset.prod_eq_zero (Finset.mem_univ a₀)
          (by rw [bell1D_eq_zero_of_ge ha₀, mul_zero])
      rw [h0, mul_zero, mul_zero, abs_zero]
  rw [hdiff_eq]
  have hup := (cubeIntegral (2 * k + 4)).mono hdiff_c (pcont_const_mul ε hker_c)
    (fun z => le_trans (le_abs_self _) (hpt_bnd z))
  have hlo := (cubeIntegral (2 * k + 4)).mono (pcont_const_mul (-ε) hker_c) hdiff_c
    (fun z => by have h := (abs_le.mp (hpt_bnd z)).1; linarith)
  rw [(cubeIntegral (2 * k + 4)).map_const_mul ε _ hker_c (hcf := pcont_const_mul ε hker_c),
    hker_int, mul_one] at hup
  rw [(cubeIntegral (2 * k + 4)).map_const_mul (-ε) _ hker_c (hcf := pcont_const_mul (-ε) hker_c),
    hker_int, mul_one] at hlo
  exact abs_le.mpr ⟨hlo, hup⟩

/-- Orthonormal tail-column projector identity for any `R ∈ O(k + 2)` sending `stdBasisVec 0 ↦ e₁`:
`∑_{b, r : Fin (k + 1)} sphereProj ω b r * R j b.succ * R i r.succ = δ_{i j} - e_{1, i} e_{1, j} - e_{2, i} e_{2, j}`
where `e₂ = matVecMul R (embedZeroHead ω)`. -/
lemma orth_tail_sphereProj_contraction {k : ℕ}
    {R : Fin (k + 2) → Fin (k + 2) → ℝ} (hR : IsOrthogonalMatrix R)
    {e₁ : Fin (k + 2) → ℝ} (hR0 : matVecMul R (stdBasisVec 0) = e₁)
    (ω : Fin (k + 1) → ℝ) (i j : Fin (k + 2)) :
    let e₂ := matVecMul R (embedZeroHead ω)
    (∑ b : Fin (k + 1), ∑ r : Fin (k + 1),
      sphereProj ω b r * (R j b.succ * R i r.succ)) =
    (if i = j then (1 : ℝ) else 0) - e₁ i * e₁ j - e₂ i * e₂ j := by
  intro e₂
  have hR_rows : matMul R (matTranspose R) i j = if i = j then (1 : ℝ) else 0 := by
    have hRRt : IsOrthogonalMatrix (matTranspose R) := isOrthogonalMatrix_transpose hR
    -- Polarize `‖Rᵀ y‖² = ‖y‖²` on `stdBasisVec i` and `stdBasisVec i + stdBasisVec j`:
    have hnorm : ∀ y : Fin (k + 2) → ℝ, vecNormSq (matVecMul (matTranspose R) y) = vecNormSq y := hRRt
    have hdot_Rt : ∀ x y : Fin (k + 2) → ℝ,
        vecDot (matVecMul (matTranspose R) x) (matVecMul (matTranspose R) y) = vecDot x y := by
      intro x y
      have h1 := hnorm (fun a => x a + y a)
      have hx := hnorm x
      have hy := hnorm y
      have hexp : ∀ u v : Fin (k + 2) → ℝ,
          vecNormSq (fun a => u a + v a) = vecNormSq u + vecNormSq v + 2 * vecDot u v := by
        intro u v; unfold vecNormSq vecDot
        have h2 : ∀ a : Fin (k + 2), (u a + v a) ^ 2 = (u a) ^ 2 + (v a) ^ 2 + 2 * (u a * v a) :=
          fun _ => by ring
        simp_rw [h2, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hlin : matVecMul (matTranspose R) (fun a => x a + y a) =
          fun a => matVecMul (matTranspose R) x a + matVecMul (matTranspose R) y a := by
        funext a; unfold matVecMul; simp_rw [mul_add, Finset.sum_add_distrib]
      rw [hlin, hexp, hexp] at h1
      linarith
    have hpair := hdot_Rt (stdBasisVec i) (stdBasisVec j)
    have hlhs : vecDot (matVecMul (matTranspose R) (stdBasisVec i))
        (matVecMul (matTranspose R) (stdBasisVec j)) = matMul R (matTranspose R) i j := by
      unfold vecDot matMul
      refine Finset.sum_congr rfl (fun c _ => ?_)
      have hcol : ∀ a : Fin (k + 2), matVecMul (matTranspose R) (stdBasisVec a) c = R a c := by
        intro a; unfold matVecMul matTranspose stdBasisVec
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
        have h0 : ∑ b ∈ Finset.univ.erase a, R b c * (if b = a then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero (fun b hb => by simp [Finset.ne_of_mem_erase hb])
        rw [h0, add_zero]; simp
      rw [hcol i, hcol j]; unfold matTranspose; ring
    have hrhs : vecDot (stdBasisVec i) (stdBasisVec j) = if i = j then (1 : ℝ) else 0 := by
      unfold vecDot stdBasisVec
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have h0 : ∑ b ∈ Finset.univ.erase i,
          (if b = i then (1 : ℝ) else 0) * (if b = j then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero (fun b hb => by simp [Finset.ne_of_mem_erase hb])
      rw [h0, add_zero]; by_cases hij : i = j <;> simp [hij]
    rw [hlhs, hrhs] at hpair; exact hpair
  have he1_col : ∀ a : Fin (k + 2), R a 0 = e₁ a := by
    intro a; rw [← hR0]; unfold matVecMul stdBasisVec
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0)]
    have h0 : ∑ b ∈ Finset.univ.erase 0, R a b * (if b = 0 then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero (fun b hb => by simp [Finset.ne_of_mem_erase hb])
    rw [h0, add_zero]; simp
  have he2_col : ∀ a : Fin (k + 2), e₂ a = ∑ b : Fin (k + 1), R a b.succ * ω b := by
    intro a; dsimp [e₂]; unfold matVecMul embedZeroHead
    rw [Fin.sum_univ_succ]; simp
  have htail_sum : (∑ b : Fin (k + 1), R j b.succ * R i b.succ) =
      (if i = j then (1 : ℝ) else 0) - e₁ i * e₁ j := by
    have hm : matMul R (matTranspose R) i j = R i 0 * R j 0 + ∑ b : Fin (k + 1), R i b.succ * R j b.succ := by
      unfold matMul matTranspose; rw [Fin.sum_univ_succ]
    rw [hR_rows, he1_col i, he1_col j] at hm
    have hcomm : ∑ b : Fin (k + 1), R j b.succ * R i b.succ =
        ∑ b : Fin (k + 1), R i b.succ * R j b.succ :=
      Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    linarith
  -- Expand `sphereProj ω b r = (if b = r then 1 else 0) - ω b * ω r`:
  have hexp :
      (∑ b : Fin (k + 1), ∑ r : Fin (k + 1), sphereProj ω b r * (R j b.succ * R i r.succ)) =
      (∑ b : Fin (k + 1), R j b.succ * R i b.succ) -
        (∑ r : Fin (k + 1), R i r.succ * ω r) * (∑ b : Fin (k + 1), R j b.succ * ω b) := by
    unfold sphereProj
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b)]
      have h0 : ∑ r ∈ Finset.univ.erase b,
          (if b = r then (1 : ℝ) else 0) * (R j b.succ * R i r.succ) = 0 :=
        Finset.sum_eq_zero (fun r hr => by simp [Ne.symm (Finset.ne_of_mem_erase hr)])
      rw [h0, add_zero]; simp
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun r _ => by ring)
  rw [hexp, htail_sum, ← he2_col i, ← he2_col j]

/-- Fiber spherical Stokes identity for a globally `C²` function `(F₂, dF₂, hF₂)` and a `C¹`
function `(G, dG)` on an open neighborhood `U ⊇ Set.range (fkmStiefelEmbed k)` (`k ≥ 1`):
`∫_{V_2} (⟨D_1 F₂, D_2 G⟩ + G ∑_{i, j} P^⊥_{i j} ∂_{R, j} ∂_{L, i} F₂ - k G ⟨d_L F₂, e₂⟩) = 0`. -/
lemma stiefel_fiber_stokes_c2 {k : ℕ} (hk : 1 ≤ k)
    {U : Set (Fin (2 * k + 4) → ℝ)} (hU : IsOpen U)
    (hsub : ∀ p : StiefelV2 k, fkmStiefelEmbed k p ∈ U)
    {dF₂ : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ}
    {hF₂ : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → Fin (2 * k + 4) → ℝ}
    (hdF₂_c : ∀ a, Continuous (fun y => dF₂ y a))
    (hhF₂_c : ∀ a b, Continuous (fun y => hF₂ y a b))
    (hhF₂_part : ∀ a, HasContPartialsOn Set.univ (fun y => dF₂ y a) (fun y b => hF₂ y a b))
    {G : (Fin (2 * k + 4) → ℝ) → ℝ} {dG : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ}
    (hG : HasContPartialsOn U G dG) :
    let integrand : StiefelV2 k → ℝ := fun p =>
      vecDot (stiefelD1 dF₂ p) (stiefelD2 dG p) +
      G (fkmStiefelEmbed k p) *
        (∑ i : Fin (k + 2), ∑ j : Fin (k + 2),
          ((if i = j then (1 : ℝ) else 0) - p.1.1 i * p.1.1 j - p.1.2 i * p.1.2 j) *
            hF₂ (fkmStiefelEmbed k p) (fkmLeftIdx k i) (fkmRightIdx k j)) -
      (k : ℝ) * G (fkmStiefelEmbed k p) *
        vecDot (fkmLeft k (dF₂ (fkmStiefelEmbed k p))) p.1.2
    ∀ hint_c : Continuous integrand,
      (stiefelV2Integral k).eval integrand hint_c = 0 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  intro integrand hint_c
  -- Show `stiefelFiberEval (k' + 1) integrand hint_c e = 0` for every `e : UnitSphere (k' + 2)`:
  have hfib0 : ∀ e : UnitSphere (k' + 2),
      stiefelFiberEval (k' + 1) integrand hint_c e = 0 := by
    intro e
    -- Pick `R ∈ O(k' + 3)` sending `stdBasisVec 0 ↦ e.1`:
    have hR_ex : ∃ R : Fin (k' + 3) → Fin (k' + 3) → ℝ,
        IsOrthogonalMatrix R ∧ matVecMul R (stdBasisVec 0) = e.1 := by
      rcases le_or_gt (e.1 0) 0 with he0 | he0
      · exact ⟨householderMinus e.1, isOrthogonalMatrix_householderMinus e.1,
          householderMinus_col0 e.2 (by linarith)⟩
      · exact ⟨householderPlus e.1, isOrthogonalMatrix_householderPlus e.1,
          householderPlus_col0 e.2 (by linarith)⟩
    obtain ⟨R, hR, hR0⟩ := hR_ex
    rw [stiefelFiberEval_eq_of_orth (k' + 1) integrand hint_c e hR hR0]
    -- Affine embedding `yMap : ℝ^{k'+2} → ℝ^{2(k'+1)+4}` of the fiber:
    let cVec : Fin (2 * (k' + 1) + 4) → ℝ := fkmJoin (k' + 1) e.1 (fun _ => 0)
    let M : Fin (2 * (k' + 1) + 4) → Fin (k' + 2) → ℝ := fun b r =>
      if _hb : b.1 < (k' + 1) + 2 then 0
      else R ⟨b.1 - ((k' + 1) + 2), by omega⟩ r.succ
    let yMap : (Fin (k' + 2) → ℝ) → Fin (2 * (k' + 1) + 4) → ℝ :=
      fun z b => cVec b + ∑ r : Fin (k' + 2), M b r * z r
    have hyMap_eq : ∀ z : Fin (k' + 2) → ℝ,
        yMap z = fkmJoin (k' + 1) e.1 (matVecMul R (embedZeroHead z)) := by
      intro z; funext b; dsimp [yMap, cVec, M]; unfold fkmJoin
      by_cases hb : b.1 < (k' + 1) + 2
      · simp [hb]
      · simp only [hb, ↓reduceDIte, zero_add]
        unfold matVecMul embedZeroHead
        conv_rhs => rw [Fin.sum_univ_succ]
        simp
    have hyMap_c : Continuous yMap :=
      continuous_pi (fun b => continuous_const.add
        (continuous_finsetSum Finset.univ (fun r _ => continuous_const.mul (continuous_apply r))))
    let Uω : Set (Fin (k' + 2) → ℝ) := yMap ⁻¹' U
    have hUω : IsOpen Uω := hU.preimage hyMap_c
    have hyMap_orth : ∀ ω : UnitSphere (k' + 1),
        yMap ω.1 = fkmStiefelEmbed (k' + 1) (orthFrameStiefel R hR ω) := by
      intro ω; rw [hyMap_eq]
      change fkmJoin (k' + 1) e.1 (matVecMul R (embedZeroHead ω.1)) =
        fkmJoin (k' + 1) (matVecMul R (stdBasisVec 0)) (matVecMul R (embedZeroHead ω.1))
      rw [hR0]
    have hsub_ω : ∀ ω : UnitSphere (k' + 1), ω.1 ∈ Uω := fun ω => by
      show yMap ω.1 ∈ U; rw [hyMap_orth]; exact hsub _
    -- Pull back `G` and `d_L F₂` along `yMap` via `HasContPartialsOn.comp_affine`:
    have hG_ω : HasContPartialsOn Uω (fun z => G (yMap z))
        (fun z s => ∑ b, dG (yMap z) b * M b s) :=
      hG.comp_affine cVec M (fun _ hz => hz)
    have hGω_c : ContinuousOn (fun z => G (yMap z)) Uω := hG_ω.continuousOn_of_isOpen hUω
    have hdLF_ω : ∀ i : Fin (k' + 3),
        HasContPartialsOn Uω (fun z => dF₂ (yMap z) (fkmLeftIdx (k' + 1) i))
          (fun z s => ∑ b, hF₂ (yMap z) (fkmLeftIdx (k' + 1) i) b * M b s) :=
      fun i => ((hhF₂_part (fkmLeftIdx (k' + 1) i)).comp_affine cVec M (fun _ _ => trivial)).mono
        (Set.subset_univ Uω)
    -- Scalar coefficients `ψ r z = G(yMap z) * ∑_i d_L F₂(yMap z)_i * R i r.succ`:
    let φF : Fin (k' + 2) → (Fin (k' + 2) → ℝ) → ℝ := fun r z =>
      ∑ i : Fin (k' + 3), dF₂ (yMap z) (fkmLeftIdx (k' + 1) i) * R i r.succ
    let dφF : Fin (k' + 2) → (Fin (k' + 2) → ℝ) → Fin (k' + 2) → ℝ := fun r z s =>
      ∑ i : Fin (k' + 3), (∑ b, hF₂ (yMap z) (fkmLeftIdx (k' + 1) i) b * M b s) * R i r.succ
    have hφF_part : ∀ r : Fin (k' + 2), HasContPartialsOn Uω (φF r) (dφF r) := by
      intro r
      -- Sum over `i : Fin (k' + 3)`:
      have hterm : ∀ i : Fin (k' + 3),
          HasContPartialsOn Uω (fun z => dF₂ (yMap z) (fkmLeftIdx (k' + 1) i) * R i r.succ)
            (fun z s => (∑ b, hF₂ (yMap z) (fkmLeftIdx (k' + 1) i) b * M b s) * R i r.succ) := by
        intro i
        refine ⟨fun s => ((hdLF_ω i).grad_contOn s).mul continuousOn_const, fun z hz v => ?_⟩
        refine (((hdLF_ω i).hasDerivAt_line z hz v).mul_const (R i r.succ)).congr_deriv ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun _ _ => by ring)
      refine ⟨fun s => continuousOn_finsetSum Finset.univ (fun i _ => (hterm i).grad_contOn s),
        fun z hz v => ?_⟩
      have hs := HasDerivAt.sum (u := (Finset.univ : Finset (Fin (k' + 3))))
        (fun i _ => (hterm i).hasDerivAt_line z hz v)
      have hfn : (∑ i : Fin (k' + 3), fun t : ℝ =>
          dF₂ (yMap (fun k => z k + t * v k)) (fkmLeftIdx (k' + 1) i) * R i r.succ) =
          (fun t : ℝ => φF r (fun k => z k + t * v k)) := by
        funext t; dsimp [φF]; simp only [Finset.sum_apply]
      rw [hfn] at hs
      refine hs.congr_deriv ?_
      dsimp [dφF]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    have hφF_c : ∀ r : Fin (k' + 2), ContinuousOn (φF r) Uω :=
      fun r => (hφF_part r).continuousOn_of_isOpen hUω
    let ψ : Fin (k' + 2) → (Fin (k' + 2) → ℝ) → ℝ := fun r z => G (yMap z) * φF r z
    let dψ : Fin (k' + 2) → (Fin (k' + 2) → ℝ) → Fin (k' + 2) → ℝ := fun r z s =>
      (∑ b, dG (yMap z) b * M b s) * φF r z + G (yMap z) * dφF r z s
    have hψ_part : ∀ r : Fin (k' + 2), HasContPartialsOn Uω (ψ r) (dψ r) :=
      fun r => HasContPartialsOn.mul hGω_c (hφF_c r) hG_ω (hφF_part r)
    have hψ_c : ∀ r : Fin (k' + 2), ContinuousOn (ψ r) Uω :=
      fun r => (hψ_part r).continuousOn_of_isOpen hUω
    -- Tangential vector field `W z a = ∑_r sphereProj z a r * ψ r z` on `UnitSphere (k' + 1)`:
    have hP_part : ∀ a r : Fin (k' + 2),
        HasContPartialsOn Uω (fun z => sphereProj z a r)
          (fun z s => -((if s = a then (1 : ℝ) else 0) * z r + z a * (if s = r then (1 : ℝ) else 0))) := by
      intro a r
      have hprod := HasContPartialsOn.mul
        (continuous_apply a).continuousOn (continuous_apply r).continuousOn
        (HasContPartialsOn.coord Uω a) (HasContPartialsOn.coord Uω r)
      exact (HasContPartialsOn.const Uω (if a = r then (1 : ℝ) else 0)).sub hprod |>.congr_open hUω
        (fun _ _ => rfl) (fun _ _ _ => by ring)
    let W : (Fin (k' + 2) → ℝ) → Fin (k' + 2) → ℝ :=
      fun z a => ∑ r : Fin (k' + 2), sphereProj z a r * ψ r z
    let DW : (Fin (k' + 2) → ℝ) → Fin (k' + 2) → Fin (k' + 2) → ℝ :=
      fun z a s => ∑ r : Fin (k' + 2),
        (-((if s = a then (1 : ℝ) else 0) * z r + z a * (if s = r then (1 : ℝ) else 0)) * ψ r z +
          sphereProj z a r * dψ r z s)
    have hDW : ∀ a : Fin (k' + 2), HasContPartialsOn Uω (fun z => W z a) (fun z s => DW z a s) := by
      intro a
      have hterm : ∀ r : Fin (k' + 2),
          HasContPartialsOn Uω (fun z => sphereProj z a r * ψ r z)
            (fun z s => -((if s = a then (1 : ℝ) else 0) * z r + z a * (if s = r then (1 : ℝ) else 0)) * ψ r z +
              sphereProj z a r * dψ r z s) :=
        fun r => HasContPartialsOn.mul
          ((hP_part a r).continuousOn_of_isOpen hUω) (hψ_c r) (hP_part a r) (hψ_part r)
      refine ⟨fun s => continuousOn_finsetSum Finset.univ (fun r _ => (hterm r).grad_contOn s),
        fun z hz v => ?_⟩
      have hs := HasDerivAt.sum (u := (Finset.univ : Finset (Fin (k' + 2))))
        (fun r _ => (hterm r).hasDerivAt_line z hz v)
      have hfn : (∑ r : Fin (k' + 2), fun t : ℝ =>
          sphereProj (fun k => z k + t * v k) a r * ψ r (fun k => z k + t * v k)) =
          (fun t : ℝ => W (fun k => z k + t * v k) a) := by
        funext t; dsimp [W]; simp only [Finset.sum_apply]
      rw [hfn] at hs
      refine hs.congr_deriv ?_
      dsimp [DW]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    have hW_c : ∀ a : Fin (k' + 2), ContinuousOn (fun z => W z a) Uω :=
      fun a => (hDW a).continuousOn_of_isOpen hUω
    have hW_tan : ∀ ω : UnitSphere (k' + 1), (∑ a : Fin (k' + 2), W ω.1 a * ω.1 a) = 0 := by
      intro ω; dsimp [W]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun r _ => ?_)
      have h1 : (∑ a : Fin (k' + 2), sphereProj ω.1 a r * ψ r ω.1 * ω.1 a) =
          ψ r ω.1 * ((∑ a : Fin (k' + 2), (if a = r then (1 : ℝ) else 0) * ω.1 a) -
            ω.1 r * vecNormSq ω.1) := by
        unfold sphereProj vecNormSq
        rw [Finset.mul_sum]
        simp only [mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      rw [h1, ω.2, mul_one]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
      have h0 : ∑ a ∈ Finset.univ.erase r, (if a = r then (1 : ℝ) else 0) * ω.1 a = 0 :=
        Finset.sum_eq_zero (fun a ha => by simp [Finset.ne_of_mem_erase ha])
      rw [h0, add_zero]; simp
    have hstokes := sphereRiemannianIntegral_stokes k' hUω hsub_ω hW_c hDW hW_tan
    -- Show pointwise `sphereDiv DW ω.1 = integrand (orthFrameStiefel R hR ω)` on `UnitSphere (k' + 1)`:
    have hdiv_eq : ∀ ω : UnitSphere (k' + 1),
        integrand (orthFrameStiefel R hR ω) = sphereDiv DW ω.1 := by
      intro ω
      let p : StiefelV2 (k' + 1) := orthFrameStiefel R hR ω
      have hp1 : p.1.1 = e.1 := hR0
      have hp2 : p.1.2 = matVecMul R (embedZeroHead ω.1) := rfl
      have hy_p : yMap ω.1 = fkmStiefelEmbed (k' + 1) p := hyMap_orth ω
      -- Simplify `∑_b X b * M b s` (only `fkmRightIdx` survives!):
      have hM_sum : ∀ (X : Fin (2 * (k' + 1) + 4) → ℝ) (s : Fin (k' + 2)),
          (∑ b : Fin (2 * (k' + 1) + 4), X b * M b s) =
            ∑ j : Fin (k' + 3), fkmRight (k' + 1) X j * R j s.succ := by
        intro X s
        rw [fkm_sum_split (k' + 1)]
        have hl : (∑ j : Fin (k' + 3), X (fkmLeftIdx (k' + 1) j) * M (fkmLeftIdx (k' + 1) j) s) = 0 :=
          Finset.sum_eq_zero (fun j _ => by
            have hlj : (fkmLeftIdx (k' + 1) j).1 < (k' + 1) + 2 := by
              unfold fkmLeftIdx; dsimp; omega
            dsimp [M]; simp only [hlj, ↓reduceDIte, mul_zero])
        have hr : (∑ j : Fin (k' + 3), X (fkmRightIdx (k' + 1) j) * M (fkmRightIdx (k' + 1) j) s) =
            ∑ j : Fin (k' + 3), fkmRight (k' + 1) X j * R j s.succ := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          have hnj : ¬ (fkmRightIdx (k' + 1) j).1 < (k' + 1) + 2 := by
            unfold fkmRightIdx; dsimp; omega
          dsimp [M]; simp only [hnj, ↓reduceDIte]
          have hfin : (⟨(fkmRightIdx (k' + 1) j).1 - ((k' + 1) + 2), by omega⟩ : Fin (k' + 3)) = j := by
            apply Fin.ext; unfold fkmRightIdx; dsimp; omega
          rw [hfin]; rfl
        rw [hl, zero_add, hr]
      -- Simplify `sphereDiv DW ω.1`:
      have hP_idem : ∀ s r : Fin (k' + 2),
          (∑ a : Fin (k' + 2), sphereProj ω.1 s a * sphereProj ω.1 a r) = sphereProj ω.1 s r := by
        intro s r
        have h1 := sphereProj_mul_vec_of_unit ω.2 (fun a => sphereProj ω.1 a r) s
        have hdot0 : vecDot (fun a => sphereProj ω.1 a r) ω.1 = 0 := by
          unfold vecDot sphereProj
          have hp : ∀ a : Fin (k' + 2),
              ((if a = r then (1 : ℝ) else 0) - ω.1 a * ω.1 r) * ω.1 a =
                (if a = r then (1 : ℝ) else 0) * ω.1 a - ω.1 r * (ω.1 a) ^ 2 := fun _ => by ring
          simp_rw [hp, Finset.sum_sub_distrib, ← Finset.mul_sum]
          have hnorm_eq : (∑ a : Fin (k' + 2), (ω.1 a) ^ 2) = 1 := ω.2
          rw [hnorm_eq, mul_one]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
          have h0 : ∑ a ∈ Finset.univ.erase r, (if a = r then (1 : ℝ) else 0) * ω.1 a = 0 :=
            Finset.sum_eq_zero (fun a ha => by simp [Finset.ne_of_mem_erase ha])
          rw [h0, add_zero]; simp
        rw [h1, hdot0, zero_mul, sub_zero]
      have hP_trace : ∀ r : Fin (k' + 2),
          (∑ a : Fin (k' + 2), ∑ s : Fin (k' + 2),
            (-((if s = a then (1 : ℝ) else 0) * ω.1 r + ω.1 a * (if s = r then (1 : ℝ) else 0))) *
              sphereProj ω.1 s a) = -((k' + 1 : ℕ) : ℝ) * ω.1 r := by
        intro r
        have hinner : ∀ a : Fin (k' + 2),
            (∑ s : Fin (k' + 2),
              (-((if s = a then (1 : ℝ) else 0) * ω.1 r + ω.1 a * (if s = r then (1 : ℝ) else 0))) *
                sphereProj ω.1 s a) =
            -(ω.1 r * sphereProj ω.1 a a + ω.1 a * sphereProj ω.1 r a) := by
          intro a
          have hp : ∀ s : Fin (k' + 2),
              (-((if s = a then (1 : ℝ) else 0) * ω.1 r + ω.1 a * (if s = r then (1 : ℝ) else 0))) *
                sphereProj ω.1 s a =
              -((if s = a then (1 : ℝ) else 0) * (ω.1 r * sphereProj ω.1 s a)) -
                ((if s = r then (1 : ℝ) else 0) * (ω.1 a * sphereProj ω.1 s a)) := fun _ => by ring
          simp_rw [hp, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
          have hs1 : (∑ s : Fin (k' + 2), (if s = a then (1 : ℝ) else 0) * (ω.1 r * sphereProj ω.1 s a)) =
              ω.1 r * sphereProj ω.1 a a := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
            have h0 : ∑ s ∈ Finset.univ.erase a,
                (if s = a then (1 : ℝ) else 0) * (ω.1 r * sphereProj ω.1 s a) = 0 :=
              Finset.sum_eq_zero (fun s hs => by simp [Finset.ne_of_mem_erase hs])
            rw [h0, add_zero]; simp
          have hs2 : (∑ s : Fin (k' + 2), (if s = r then (1 : ℝ) else 0) * (ω.1 a * sphereProj ω.1 s a)) =
              ω.1 a * sphereProj ω.1 r a := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
            have h0 : ∑ s ∈ Finset.univ.erase r,
                (if s = r then (1 : ℝ) else 0) * (ω.1 a * sphereProj ω.1 s a) = 0 :=
              Finset.sum_eq_zero (fun s hs => by simp [Finset.ne_of_mem_erase hs])
            rw [h0, add_zero]; simp
          rw [hs1, hs2]; ring
        simp_rw [hinner]
        have hp2_sum : ∀ a : Fin (k' + 2),
            -(ω.1 r * sphereProj ω.1 a a + ω.1 a * sphereProj ω.1 r a) =
            -ω.1 r + (2 * ω.1 r) * (ω.1 a) ^ 2 - (if a = r then (1 : ℝ) else 0) * ω.1 a := by
          intro a; unfold sphereProj
          by_cases har : a = r
          · subst har; simp; ring
          · have hra : r ≠ a := Ne.symm har
            simp [har, hra]; ring
        simp_rw [hp2_sum]
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hnorm_eq : (∑ a : Fin (k' + 2), (ω.1 a) ^ 2) = 1 := ω.2
        have hsr : (∑ a : Fin (k' + 2), (if a = r then (1 : ℝ) else 0) * ω.1 a) = ω.1 r := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
          have h0 : ∑ a ∈ Finset.univ.erase r, (if a = r then (1 : ℝ) else 0) * ω.1 a = 0 :=
            Finset.sum_eq_zero (fun a ha => by simp [Finset.ne_of_mem_erase ha])
          rw [h0, add_zero]; simp
        rw [hnorm_eq, hsr, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        push_cast; ring
      have hdiv_step1 :
          sphereDiv DW ω.1 =
            (∑ r : Fin (k' + 2), (-((k' + 1 : ℕ) : ℝ) * ω.1 r) * ψ r ω.1) +
            (∑ s : Fin (k' + 2), ∑ r : Fin (k' + 2), sphereProj ω.1 s r * dψ r ω.1 s) := by
        unfold sphereDiv; dsimp [DW]
        simp_rw [Finset.sum_mul, add_mul, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_comm]
          have h1 : ∀ a : Fin (k' + 2),
              (∑ s : Fin (k' + 2), ∑ r : Fin (k' + 2),
                (-((if s = a then (1 : ℝ) else 0) * ω.1 r + ω.1 a * (if s = r then (1 : ℝ) else 0))) *
                  ψ r ω.1 * sphereProj ω.1 s a) =
              ∑ r : Fin (k' + 2),
                (∑ s : Fin (k' + 2),
                  (-((if s = a then (1 : ℝ) else 0) * ω.1 r + ω.1 a * (if s = r then (1 : ℝ) else 0))) *
                    sphereProj ω.1 s a) * ψ r ω.1 := by
            intro a; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl (fun r _ => by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun s _ => by ring))
          rw [Finset.sum_comm]
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun r _ => ?_)
          rw [← Finset.sum_mul, hP_trace r]
        · have h2 :
            (∑ a : Fin (k' + 2), ∑ s : Fin (k' + 2), ∑ r : Fin (k' + 2),
              sphereProj ω.1 a r * dψ r ω.1 s * sphereProj ω.1 s a) =
            ∑ s : Fin (k' + 2), ∑ r : Fin (k' + 2),
              (∑ a : Fin (k' + 2), sphereProj ω.1 s a * sphereProj ω.1 a r) * dψ r ω.1 s := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun s _ => ?_)
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun r _ => ?_)
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl (fun a _ => by ring)
          rw [h2]; simp_rw [hP_idem]
      -- Identify each of the three pieces with `integrand p`:
      have hpiece_lin :
          (∑ r : Fin (k' + 2), (-((k' + 1 : ℕ) : ℝ) * ω.1 r) * ψ r ω.1) =
          -((k' + 1 : ℕ) : ℝ) * G (fkmStiefelEmbed (k' + 1) p) *
            vecDot (fkmLeft (k' + 1) (dF₂ (fkmStiefelEmbed (k' + 1) p))) p.1.2 := by
        dsimp [ψ, φF]; rw [hy_p]
        have he2_sum : ∀ i : Fin (k' + 3),
            (∑ r : Fin (k' + 2), ω.1 r * R i r.succ) = p.1.2 i := by
          intro i; rw [hp2]; unfold matVecMul embedZeroHead
          conv_rhs => rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, mul_zero, zero_add, Fin.cons_succ]
          exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
        calc (∑ r : Fin (k' + 2), (-((k' + 1 : ℕ) : ℝ) * ω.1 r) *
                (G (fkmStiefelEmbed (k' + 1) p) *
                  ∑ i : Fin (k' + 3), dF₂ (fkmStiefelEmbed (k' + 1) p) (fkmLeftIdx (k' + 1) i) * R i r.succ))
            = -((k' + 1 : ℕ) : ℝ) * G (fkmStiefelEmbed (k' + 1) p) *
                ∑ i : Fin (k' + 3), dF₂ (fkmStiefelEmbed (k' + 1) p) (fkmLeftIdx (k' + 1) i) *
                  (∑ r : Fin (k' + 2), ω.1 r * R i r.succ) := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun r _ => by ring))
          _ = _ := by simp_rw [he2_sum]; rfl
      have hcontr := orth_tail_sphereProj_contraction hR hR0 ω.1
      have hcomm4 : ∀ (F : Fin (k' + 2) → Fin (k' + 2) → Fin (k' + 3) → Fin (k' + 3) → ℝ),
          (∑ s, ∑ r, ∑ i, ∑ j, F s r i j) = ∑ i, ∑ j, ∑ s, ∑ r, F s r i j := by
        intro F
        trans (∑ s, ∑ i, ∑ r, ∑ j, F s r i j)
        · exact Finset.sum_congr rfl (fun s _ => Finset.sum_comm)
        trans (∑ i, ∑ s, ∑ r, ∑ j, F s r i j)
        · exact Finset.sum_comm
        exact Finset.sum_congr rfl (fun i _ =>
          (Finset.sum_congr rfl (fun s _ => Finset.sum_comm)).trans Finset.sum_comm)
      have hpiece_quad :
          (∑ s : Fin (k' + 2), ∑ r : Fin (k' + 2), sphereProj ω.1 s r * dψ r ω.1 s) =
          vecDot (stiefelD1 dF₂ p) (stiefelD2 dG p) +
          G (fkmStiefelEmbed (k' + 1) p) *
            (∑ i : Fin (k' + 3), ∑ j : Fin (k' + 3),
              ((if i = j then (1 : ℝ) else 0) - p.1.1 i * p.1.1 j - p.1.2 i * p.1.2 j) *
                hF₂ (fkmStiefelEmbed (k' + 1) p) (fkmLeftIdx (k' + 1) i) (fkmRightIdx (k' + 1) j)) := by
        dsimp [dψ, φF, dφF]; simp_rw [hy_p, hM_sum, mul_add, Finset.sum_add_distrib]
        congr 1
        · -- `⟨D₁ F₂, D₂ G⟩`:
          let uL := fkmLeft (k' + 1) (dF₂ (fkmStiefelEmbed (k' + 1) p))
          let uR := fkmRight (k' + 1) (dG (fkmStiefelEmbed (k' + 1) p))
          have hswap4 :
              (∑ s : Fin (k' + 2), ∑ r : Fin (k' + 2),
                sphereProj ω.1 s r *
                  ((∑ j : Fin (k' + 3), uR j * R j s.succ) *
                   (∑ i : Fin (k' + 3), uL i * R i r.succ))) =
              ∑ i : Fin (k' + 3), ∑ j : Fin (k' + 3),
                ((if i = j then (1 : ℝ) else 0) - p.1.1 i * p.1.1 j - p.1.2 i * p.1.2 j) *
                  (uL i * uR j) := by
            have h1 : ∀ s r : Fin (k' + 2),
                sphereProj ω.1 s r *
                  ((∑ j : Fin (k' + 3), uR j * R j s.succ) *
                   (∑ i : Fin (k' + 3), uL i * R i r.succ)) =
                ∑ i : Fin (k' + 3), ∑ j : Fin (k' + 3),
                  (sphereProj ω.1 s r * (R j s.succ * R i r.succ)) * (uL i * uR j) := by
              intro s r
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
            simp_rw [h1]
            rw [hcomm4]
            refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
            simp_rw [← Finset.sum_mul]; rw [hcontr i j, hp1, hp2]
          change (∑ s : Fin (k' + 2), ∑ r : Fin (k' + 2),
              sphereProj ω.1 s r *
                ((∑ j : Fin (k' + 3), uR j * R j s.succ) *
                 (∑ i : Fin (k' + 3), uL i * R i r.succ))) = _
          rw [hswap4]
          -- Show `∑_{i, j} P^⊥_{i j} uL_i uR_j = vecDot (stiefelHorizProj p uL) (stiefelHorizProj p uR)`:
          obtain ⟨he1_n, he2_n, he12_d⟩ := p.2
          have hproj_dot :
              vecDot (stiefelHorizProj p uL) (stiefelHorizProj p uR) =
                vecDot uL uR - vecDot uL p.1.1 * vecDot uR p.1.1 -
                  vecDot uL p.1.2 * vecDot uR p.1.2 := by
            have hgen : ∀ c₁ c₂ d₁ d₂ : ℝ,
                vecDot (fun i => uL i - c₁ * p.1.1 i - c₂ * p.1.2 i)
                  (fun i => uR i - d₁ * p.1.1 i - d₂ * p.1.2 i) =
                vecDot uL uR - d₁ * vecDot uL p.1.1 - d₂ * vecDot uL p.1.2 -
                  c₁ * vecDot p.1.1 uR - c₂ * vecDot p.1.2 uR +
                  c₁ * d₁ * vecNormSq p.1.1 + c₂ * d₂ * vecNormSq p.1.2 +
                  (c₁ * d₂ + c₂ * d₁) * vecDot p.1.1 p.1.2 := by
              intro c₁ c₂ d₁ d₂; unfold vecDot vecNormSq
              have hpt : ∀ x : Fin (k' + 3),
                  (uL x - c₁ * p.1.1 x - c₂ * p.1.2 x) * (uR x - d₁ * p.1.1 x - d₂ * p.1.2 x) =
                  uL x * uR x - d₁ * (uL x * p.1.1 x) - d₂ * (uL x * p.1.2 x) -
                    c₁ * (p.1.1 x * uR x) - c₂ * (p.1.2 x * uR x) +
                    (c₁ * d₁) * (p.1.1 x) ^ 2 + (c₂ * d₂) * (p.1.2 x) ^ 2 +
                    (c₁ * d₂ + c₂ * d₁) * (p.1.1 x * p.1.2 x) := fun _ => by ring
              simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
            have hcomm1 : vecDot p.1.1 uR = vecDot uR p.1.1 := by
              unfold vecDot; exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
            have hcomm2 : vecDot p.1.2 uR = vecDot uR p.1.2 := by
              unfold vecDot; exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
            unfold stiefelHorizProj
            have h := hgen (vecDot uL p.1.1) (vecDot uL p.1.2) (vecDot uR p.1.1) (vecDot uR p.1.2)
            rw [h, he1_n, he2_n, he12_d, hcomm1, hcomm2]; ring
          unfold stiefelD1 stiefelD2
          change _ = vecDot (stiefelHorizProj p uL) (stiefelHorizProj p uR)
          rw [hproj_dot]
          simp_rw [sub_mul, Finset.sum_sub_distrib]
          congr 1
          · congr 1
            · unfold vecDot
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
              have h0 : ∑ j ∈ Finset.univ.erase i,
                  (if i = j then (1 : ℝ) else 0) * (uL i * uR j) = 0 :=
                Finset.sum_eq_zero (fun j hj => by simp [Ne.symm (Finset.ne_of_mem_erase hj)])
              rw [h0, add_zero]; simp
            · unfold vecDot; rw [Finset.sum_mul]
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)
          · unfold vecDot; rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)
        · -- Hessian term `G * ∑_{i, j} P^⊥_{i j} hF₂ (left i) (right j)`:
          have h1 : ∀ s r : Fin (k' + 2),
              sphereProj ω.1 s r *
                (G (fkmStiefelEmbed (k' + 1) p) *
                  ∑ i : Fin (k' + 3),
                    (∑ j : Fin (k' + 3),
                      fkmRight (k' + 1) (hF₂ (fkmStiefelEmbed (k' + 1) p) (fkmLeftIdx (k' + 1) i)) j *
                        R j s.succ) * R i r.succ) =
              G (fkmStiefelEmbed (k' + 1) p) *
                ∑ i : Fin (k' + 3), ∑ j : Fin (k' + 3),
                  (sphereProj ω.1 s r * (R j s.succ * R i r.succ)) *
                    hF₂ (fkmStiefelEmbed (k' + 1) p) (fkmLeftIdx (k' + 1) i) (fkmRightIdx (k' + 1) j) := by
            intro s r
            rw [← mul_assoc, mul_comm (sphereProj ω.1 s r), mul_assoc]
            congr 1
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by
              unfold fkmRight; ring))
          simp_rw [h1, ← Finset.mul_sum]
          congr 1
          rw [hcomm4]
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
          simp_rw [← Finset.sum_mul]; rw [hcontr i j, hp1, hp2]
      rw [hdiv_step1, hpiece_lin, hpiece_quad]
      dsimp [integrand, p]; push_cast; ring
    exact ((sphereRiemannianIntegral k').eval_congr _ (continuous_sphereDiv hsub_ω hDW) hdiv_eq).trans hstokes
  -- Integrate `stiefelFiberEval = 0` over `e ∈ UnitSphere (k' + 2)`:
  change (sphereRiemannianIntegral (k' + 1)).eval
    (stiefelFiberEval (k' + 1) integrand hint_c) _ = 0
  rw [(sphereRiemannianIntegral (k' + 1)).eval_congr _ (pcont_const 0) hfib0,
    (sphereRiemannianIntegral (k' + 1)).map_zero]

/-- Ambient block-swap involution `(z, w) ↦ (w, z)` on `ℝ^{2k+4}` intertwining `stiefelSwap`. -/
def fkmBlockSwap (k : ℕ) (y : Fin (2 * k + 4) → ℝ) : Fin (2 * k + 4) → ℝ :=
  fkmJoin k (fkmRight k y) (fkmLeft k y)

lemma fkmBlockSwap_eq_flipIdx (k : ℕ) (y : Fin (2 * k + 4) → ℝ) (a : Fin (2 * k + 4)) :
    fkmBlockSwap k y a = y (fkmFlipIdx k a) := by
  unfold fkmBlockSwap fkmJoin fkmFlipIdx fkmLeft fkmRight fkmLeftIdx fkmRightIdx
  by_cases ha : a.1 < k + 2 <;> simp [ha]

lemma fkmBlockSwap_embed (k : ℕ) (p : StiefelV2 k) :
    fkmBlockSwap k (fkmStiefelEmbed k p) = fkmStiefelEmbed k (stiefelSwap p) := by
  unfold fkmBlockSwap fkmStiefelEmbed stiefelSwap
  rw [fkmLeft_fkmJoin_eq, fkmRight_fkmJoin_eq]

lemma continuous_fkmBlockSwap (k : ℕ) : Continuous (fkmBlockSwap k) :=
  continuous_pi (fun a => by
    have h : (fun y : Fin (2 * k + 4) → ℝ => fkmBlockSwap k y a) =
        (fun y => y (fkmFlipIdx k a)) := funext (fun y => fkmBlockSwap_eq_flipIdx k y a)
    rw [h]; exact continuous_apply (fkmFlipIdx k a))

lemma hasContPartialsOn_comp_fkmBlockSwap {k : ℕ}
    {U : Set (Fin (2 * k + 4) → ℝ)}
    {F : (Fin (2 * k + 4) → ℝ) → ℝ} {dF : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ}
    (hF : HasContPartialsOn U F dF) :
    HasContPartialsOn (fkmBlockSwap k ⁻¹' U)
      (fun y => F (fkmBlockSwap k y))
      (fun y a => dF (fkmBlockSwap k y) (fkmFlipIdx k a)) := by
  let M : Fin (2 * k + 4) → Fin (2 * k + 4) → ℝ :=
    fun a b => if b = fkmFlipIdx k a then 1 else 0
  have hM_eq : ∀ y : Fin (2 * k + 4) → ℝ,
      (fun a => (0 : ℝ) + ∑ b, M a b * y b) = fkmBlockSwap k y := by
    intro y; funext a; rw [zero_add, fkmBlockSwap_eq_flipIdx]
    dsimp [M]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (fkmFlipIdx k a))]
    have h0 : ∑ b ∈ Finset.univ.erase (fkmFlipIdx k a),
        (if b = fkmFlipIdx k a then (1 : ℝ) else 0) * y b = 0 :=
      Finset.sum_eq_zero (fun b hb => by simp [Finset.ne_of_mem_erase hb])
    rw [h0, add_zero]; simp
  have hflip_inv : ∀ a : Fin (2 * k + 4), fkmFlipIdx k (fkmFlipIdx k a) = a := by
    intro a; unfold fkmFlipIdx; apply Fin.ext
    by_cases ha : a.1 < k + 2
    · have h2 : ¬ (a.1 + (k + 2) < k + 2) := by omega
      simp [ha]
    · have h2 : a.1 - (k + 2) < k + 2 := by omega
      simp [ha, h2]; omega
  have hgrad_eq : ∀ (y : Fin (2 * k + 4) → ℝ) (s : Fin (2 * k + 4)),
      (∑ a, dF (fun c => (0 : ℝ) + ∑ b, M c b * y b) a * M a s) =
        dF (fkmBlockSwap k y) (fkmFlipIdx k s) := by
    intro y s; rw [hM_eq y]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (fkmFlipIdx k s))]
    have h0 : ∑ a ∈ Finset.univ.erase (fkmFlipIdx k s),
        dF (fkmBlockSwap k y) a * M a s = 0 :=
      Finset.sum_eq_zero (fun a ha => by
        have hne : s ≠ fkmFlipIdx k a := fun h =>
          (Finset.ne_of_mem_erase ha) (by rw [h, hflip_inv])
        simp [M, hne])
    rw [h0, add_zero]
    simp [M, hflip_inv]
  have haff := hF.comp_affine (V := fkmBlockSwap k ⁻¹' U) (fun _ => 0) M
    (fun y hy => by rw [hM_eq]; exact hy)
  refine ⟨fun s => (haff.grad_contOn s).congr (fun y _ => (hgrad_eq y s).symm),
    fun y hy v => ?_⟩
  have hl := haff.hasDerivAt_line y hy v
  have hfn : (fun t : ℝ => F (fun a => (0 : ℝ) + ∑ b, M a b * (y b + t * v b))) =
      (fun t : ℝ => F (fkmBlockSwap k (fun b => y b + t * v b))) := by
    funext t; rw [hM_eq]
  rw [hfn] at hl
  exact hl.congr_deriv (Finset.sum_congr rfl (fun s _ => by rw [hgrad_eq y s]))

lemma fkmFlipIdx_leftIdx (k : ℕ) (i : Fin (k + 2)) :
    fkmFlipIdx k (fkmLeftIdx k i) = fkmRightIdx k i := by
  apply Fin.ext; unfold fkmFlipIdx fkmLeftIdx fkmRightIdx
  have hi : i.1 < k + 2 := i.2
  simp [hi]

lemma fkmFlipIdx_rightIdx (k : ℕ) (i : Fin (k + 2)) :
    fkmFlipIdx k (fkmRightIdx k i) = fkmLeftIdx k i := by
  apply Fin.ext; unfold fkmFlipIdx fkmLeftIdx fkmRightIdx
  have hni : ¬ (i.1 + (k + 2) < k + 2) := by omega
  simp

lemma fkmLeftIdx_ne_rightIdx (k : ℕ) (i j : Fin (k + 2)) :
    fkmLeftIdx k i ≠ fkmRightIdx k j := by
  intro h
  have hval := congrArg Fin.val h
  unfold fkmLeftIdx fkmRightIdx at hval; dsimp at hval
  omega

lemma stiefelHorizProj_swap {k : ℕ} (p : StiefelV2 k) (v : Fin (k + 2) → ℝ) :
    stiefelHorizProj (stiefelSwap p) v = stiefelHorizProj p v := by
  funext i; unfold stiefelHorizProj stiefelSwap; dsimp; ring

lemma stiefelHorizProj_orth {k : ℕ} (p : StiefelV2 k) (v : Fin (k + 2) → ℝ) :
    vecDot (stiefelHorizProj p v) p.1.1 = 0 ∧
    vecDot (stiefelHorizProj p v) p.1.2 = 0 := by
  obtain ⟨hn1, hn2, hd12⟩ := p.2
  have h21 : vecDot p.1.2 p.1.1 = 0 := by
    rw [show vecDot p.1.2 p.1.1 = vecDot p.1.1 p.1.2 from by
      unfold vecDot; exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _), hd12]
  constructor
  · unfold stiefelHorizProj
    set c1 := vecDot v p.1.1
    set c2 := vecDot v p.1.2
    have hpt : ∀ x : Fin (k + 2),
        (v x - c1 * p.1.1 x - c2 * p.1.2 x) * p.1.1 x =
        v x * p.1.1 x - c1 * (p.1.1 x) ^ 2 - c2 * (p.1.2 x * p.1.1 x) := fun _ => by ring
    change (∑ x, (v x - c1 * p.1.1 x - c2 * p.1.2 x) * p.1.1 x) = 0
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change c1 - c1 * vecNormSq p.1.1 - c2 * vecDot p.1.2 p.1.1 = 0
    rw [hn1, h21]; ring
  · unfold stiefelHorizProj
    set c1 := vecDot v p.1.1
    set c2 := vecDot v p.1.2
    have hpt : ∀ x : Fin (k + 2),
        (v x - c1 * p.1.1 x - c2 * p.1.2 x) * p.1.2 x =
        v x * p.1.2 x - c1 * (p.1.1 x * p.1.2 x) - c2 * (p.1.2 x) ^ 2 := fun _ => by ring
    change (∑ x, (v x - c1 * p.1.1 x - c2 * p.1.2 x) * p.1.2 x) = 0
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change c2 - c1 * vecDot p.1.1 p.1.2 - c2 * vecNormSq p.1.2 = 0
    rw [hd12, hn2]; ring

lemma vecDot_stiefelHorizProj_left {k : ℕ} (p : StiefelV2 k) (u v : Fin (k + 2) → ℝ) :
    vecDot (stiefelHorizProj p u) (stiefelHorizProj p v) =
      vecDot u (stiefelHorizProj p v) := by
  obtain ⟨ho1, ho2⟩ := stiefelHorizProj_orth p v
  unfold stiefelHorizProj at *
  set w := fun i => v i - vecDot v p.1.1 * p.1.1 i - vecDot v p.1.2 * p.1.2 i
  have hw1 : vecDot p.1.1 w = 0 := by
    rw [show vecDot p.1.1 w = vecDot w p.1.1 from by
      unfold vecDot; exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _), ho1]
  have hw2 : vecDot p.1.2 w = 0 := by
    rw [show vecDot p.1.2 w = vecDot w p.1.2 from by
      unfold vecDot; exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _), ho2]
  change vecDot (fun i => u i - vecDot u p.1.1 * p.1.1 i - vecDot u p.1.2 * p.1.2 i) w = vecDot u w
  unfold vecDot at hw1 hw2 ⊢
  simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hw1, hw2]; ring

/-- One-sided unconditional `C¹` Stiefel commutator integration by parts (`∀ k ≥ 1`):
`∫_{V_2} (⟨D_1 F, D_2 G⟩ - ⟨D_2 F, D_1 G⟩) = k ∫_{V_2} G ∂_s F`. -/
theorem stiefel_commutator_ibp_one_sided {k : ℕ} (hk : 1 ≤ k)
    {U : Set (Fin (2 * k + 4) → ℝ)} (hU : IsOpen U)
    (hsub : ∀ p : StiefelV2 k, fkmStiefelEmbed k p ∈ U)
    {F G : (Fin (2 * k + 4) → ℝ) → ℝ}
    {dF dG : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ}
    (hF : HasContPartialsOn U F dF) (hG : HasContPartialsOn U G dG) :
    let hGc : Continuous (fun p : StiefelV2 k => G (fkmStiefelEmbed k p)) :=
      (hG.continuousOn_of_isOpen hU).comp_continuous (continuous_fkmStiefelEmbed k) hsub
    (stiefelV2Integral k).eval
      (fun p => vecDot (stiefelD1 dF p) (stiefelD2 dG p) -
        vecDot (stiefelD2 dF p) (stiefelD1 dG p))
      (pcont_sub
        (continuous_finsetSum Finset.univ (fun i _ =>
          pcont_mul (continuous_stiefelD1_coord hsub hF i) (continuous_stiefelD2_coord hsub hG i)))
        (continuous_finsetSum Finset.univ (fun i _ =>
          pcont_mul (continuous_stiefelD2_coord hsub hF i) (continuous_stiefelD1_coord hsub hG i)))) =
    (k : ℝ) * (stiefelV2Integral k).eval
      (fun p => G (fkmStiefelEmbed k p) * stiefelRotGrad dF p)
      (pcont_mul hGc (continuous_stiefelRotGrad hsub hF)) := by
  intro hGc
  let IV := stiefelV2Integral k
  obtain ⟨F_cut, dF_cut, hFc_cut, hdFc_cut, hpart_cut, hon_stiefel, hsupp_cut⟩ :=
    exists_stiefel_cutoff_extension hU hsub hF
  have hc_lhs : Continuous (fun p : StiefelV2 k =>
      vecDot (stiefelD1 dF p) (stiefelD2 dG p) - vecDot (stiefelD2 dF p) (stiefelD1 dG p)) :=
    pcont_sub
      (continuous_finsetSum Finset.univ (fun i _ =>
        pcont_mul (continuous_stiefelD1_coord hsub hF i) (continuous_stiefelD2_coord hsub hG i)))
      (continuous_finsetSum Finset.univ (fun i _ =>
        pcont_mul (continuous_stiefelD2_coord hsub hF i) (continuous_stiefelD1_coord hsub hG i)))
  have hc_rhs : Continuous (fun p : StiefelV2 k =>
      (k : ℝ) * (G (fkmStiefelEmbed k p) * stiefelRotGrad dF p)) :=
    pcont_const_mul (k : ℝ) (pcont_mul hGc (continuous_stiefelRotGrad hsub hF))
  let target : StiefelV2 k → ℝ := fun p =>
    (vecDot (stiefelD1 dF p) (stiefelD2 dG p) - vecDot (stiefelD2 dF p) (stiefelD1 dG p)) -
      (k : ℝ) * (G (fkmStiefelEmbed k p) * stiefelRotGrad dF p)
  have htarget_c : Continuous target := pcont_sub hc_lhs hc_rhs
  have he1_c : ∀ i : Fin (k + 2), Continuous (fun p : StiefelV2 k => p.1.1 i) :=
    fun i => (continuous_apply i).comp
      (continuous_fst.comp (continuous_subtype_val : Continuous (fun p : StiefelV2 k => p.1)))
  have he2_c : ∀ i : Fin (k + 2), Continuous (fun p : StiefelV2 k => p.1.2 i) :=
    fun i => (continuous_apply i).comp
      (continuous_snd.comp (continuous_subtype_val : Continuous (fun p : StiefelV2 k => p.1)))
  -- Step 1: For every `r > 0`, the mollified `C²` approximant `F_r` has `∫ target_r = 0`:
  have htarget_r_zero : ∀ {r : ℝ} (hr_pos : 0 < r),
      let dF_r : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ :=
        fun y a => mollify r (fun z => dF_cut z a) (hdFc_cut a) y
      let hdF_r_c : ∀ a, Continuous (fun y => dF_r y a) :=
        fun a => (mollify_hasContPartialsOn (ne_of_gt hr_pos) (hdFc_cut a)).1
      let hdF_r_part : ∀ a, HasContPartialsOn Set.univ (fun y => dF_r y a)
          (fun y b => mollifyGrad r (fun z => dF_cut z a) (hdFc_cut a) y b) :=
        fun a => (mollify_hasContPartialsOn (ne_of_gt hr_pos) (hdFc_cut a)).2
      let target_r : StiefelV2 k → ℝ := fun p =>
        (vecDot (stiefelD1 dF_r p) (stiefelD2 dG p) - vecDot (stiefelD2 dF_r p) (stiefelD1 dG p)) -
          (k : ℝ) * (G (fkmStiefelEmbed k p) * stiefelRotGrad dF_r p)
      ∀ htr_c : Continuous target_r, IV.eval target_r htr_c = 0 := by
    intro r hr_pos dF_r hdF_r_c hdF_r_part target_r htr_c
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    let F_r : (Fin (2 * k + 4) → ℝ) → ℝ := mollify r F_cut hFc_cut
    let hF_r : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → Fin (2 * k + 4) → ℝ :=
      fun y a b => mollifyGrad r (fun z => dF_cut z a) (hdFc_cut a) y b
    have hhF_r_c : ∀ a b, Continuous (fun y => hF_r y a b) :=
      fun a b => continuousOn_univ.mp ((hdF_r_part a).grad_contOn b)
    have hsymm := (mollify_compact_grad_eq_and_hess_symm hr_ne hFc_cut hdFc_cut hpart_cut
      (fun z hz => (hsupp_cut z hz).1)).2
    -- Unswapped fiber Stokes on `(F_r, dF_r, hF_r)` and `(G, dG)`:
    let int1 : StiefelV2 k → ℝ := fun p =>
      vecDot (stiefelD1 dF_r p) (stiefelD2 dG p) +
      G (fkmStiefelEmbed k p) *
        (∑ i : Fin (k + 2), ∑ j : Fin (k + 2),
          ((if i = j then (1 : ℝ) else 0) - p.1.1 i * p.1.1 j - p.1.2 i * p.1.2 j) *
            hF_r (fkmStiefelEmbed k p) (fkmLeftIdx k i) (fkmRightIdx k j)) -
      (k : ℝ) * G (fkmStiefelEmbed k p) *
        vecDot (fkmLeft k (dF_r (fkmStiefelEmbed k p))) p.1.2
    have hF_r_part : HasContPartialsOn U F_r dF_r :=
      ((mollify_hasContPartialsOn hr_ne hFc_cut).2.mono (Set.subset_univ U)).congr_open hU
        (fun _ _ => rfl)
        (fun y _ a => ((mollify_compact_grad_eq_and_hess_symm hr_ne hFc_cut hdFc_cut hpart_cut
          (fun z hz => (hsupp_cut z hz).1)).1 y a).symm)
    have hhess_c : Continuous (fun p : StiefelV2 k =>
        ∑ i : Fin (k + 2), ∑ j : Fin (k + 2),
          ((if i = j then (1 : ℝ) else 0) - p.1.1 i * p.1.1 j - p.1.2 i * p.1.2 j) *
            hF_r (fkmStiefelEmbed k p) (fkmLeftIdx k i) (fkmRightIdx k j)) :=
      continuous_finsetSum Finset.univ (fun i _ =>
        continuous_finsetSum Finset.univ (fun j _ =>
          pcont_mul
            (pcont_sub
              (pcont_sub (pcont_const (if i = j then (1 : ℝ) else 0))
                (pcont_mul (he1_c i) (he1_c j)))
              (pcont_mul (he2_c i) (he2_c j)))
            ((hhF_r_c (fkmLeftIdx k i) (fkmRightIdx k j)).comp (continuous_fkmStiefelEmbed k))))
    have hint1_c : Continuous int1 :=
      pcont_sub
        (pcont_add
          (continuous_finsetSum Finset.univ (fun i _ =>
            pcont_mul (continuous_stiefelD1_coord hsub hF_r_part i)
              (continuous_stiefelD2_coord hsub hG i)))
          (pcont_mul hGc hhess_c))
        (pcont_mul (pcont_const_mul (k : ℝ) hGc)
          (continuous_finsetSum Finset.univ (fun i _ =>
            pcont_mul ((hdF_r_c (fkmLeftIdx k i)).comp (continuous_fkmStiefelEmbed k))
              (he2_c i))))
    have hst1 : IV.eval int1 hint1_c = 0 :=
      stiefel_fiber_stokes_c2 hk hU hsub hdF_r_c hhF_r_c hdF_r_part hG hint1_c
    -- Swapped fiber Stokes on `(F_r ∘ fkmBlockSwap k)` and `(G ∘ fkmBlockSwap k)`:
    let US : Set (Fin (2 * k + 4) → ℝ) := fkmBlockSwap k ⁻¹' U
    have hUS : IsOpen US := hU.preimage (continuous_fkmBlockSwap k)
    have hsubS : ∀ p : StiefelV2 k, fkmStiefelEmbed k p ∈ US := fun p => by
      show fkmBlockSwap k (fkmStiefelEmbed k p) ∈ U
      rw [fkmBlockSwap_embed]; exact hsub (stiefelSwap p)
    let dF_S : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ :=
      fun y a => dF_r (fkmBlockSwap k y) (fkmFlipIdx k a)
    let hF_S : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → Fin (2 * k + 4) → ℝ :=
      fun y a b => hF_r (fkmBlockSwap k y) (fkmFlipIdx k a) (fkmFlipIdx k b)
    have hdF_S_c : ∀ a, Continuous (fun y => dF_S y a) :=
      fun a => (hdF_r_c (fkmFlipIdx k a)).comp (continuous_fkmBlockSwap k)
    have hhF_S_c : ∀ a b, Continuous (fun y => hF_S y a b) :=
      fun a b => (hhF_r_c (fkmFlipIdx k a) (fkmFlipIdx k b)).comp (continuous_fkmBlockSwap k)
    have hhF_S_part : ∀ a, HasContPartialsOn Set.univ (fun y => dF_S y a) (fun y b => hF_S y a b) :=
      fun a => (hasContPartialsOn_comp_fkmBlockSwap (hdF_r_part (fkmFlipIdx k a))).mono
        (fun _ _ => trivial)
    let G_S : (Fin (2 * k + 4) → ℝ) → ℝ := fun y => G (fkmBlockSwap k y)
    let dG_S : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ :=
      fun y a => dG (fkmBlockSwap k y) (fkmFlipIdx k a)
    have hG_S : HasContPartialsOn US G_S dG_S := hasContPartialsOn_comp_fkmBlockSwap hG
    let int2 : StiefelV2 k → ℝ := fun q =>
      vecDot (stiefelD2 dF_r q) (stiefelD1 dG q) +
      G (fkmStiefelEmbed k q) *
        (∑ i : Fin (k + 2), ∑ j : Fin (k + 2),
          ((if i = j then (1 : ℝ) else 0) - q.1.1 i * q.1.1 j - q.1.2 i * q.1.2 j) *
            hF_r (fkmStiefelEmbed k q) (fkmLeftIdx k i) (fkmRightIdx k j)) -
      (k : ℝ) * G (fkmStiefelEmbed k q) *
        vecDot (fkmRight k (dF_r (fkmStiefelEmbed k q))) q.1.1
    have hint2_c : Continuous int2 :=
      pcont_sub
        (pcont_add
          (continuous_finsetSum Finset.univ (fun i _ =>
            pcont_mul (continuous_stiefelD2_coord hsub hF_r_part i)
              (continuous_stiefelD1_coord hsub hG i)))
          (pcont_mul hGc hhess_c))
        (pcont_mul (pcont_const_mul (k : ℝ) hGc)
          (continuous_finsetSum Finset.univ (fun i _ =>
            pcont_mul ((hdF_r_c (fkmRightIdx k i)).comp (continuous_fkmStiefelEmbed k))
              (he1_c i))))
    -- Verify that the swapped fiber-Stokes integrand equals `int2 (stiefelSwap p)` by Schwarz symmetry:
    let intS : StiefelV2 k → ℝ := fun p =>
      vecDot (stiefelD1 dF_S p) (stiefelD2 dG_S p) +
      G_S (fkmStiefelEmbed k p) *
        (∑ i : Fin (k + 2), ∑ j : Fin (k + 2),
          ((if i = j then (1 : ℝ) else 0) - p.1.1 i * p.1.1 j - p.1.2 i * p.1.2 j) *
            hF_S (fkmStiefelEmbed k p) (fkmLeftIdx k i) (fkmRightIdx k j)) -
      (k : ℝ) * G_S (fkmStiefelEmbed k p) *
        vecDot (fkmLeft k (dF_S (fkmStiefelEmbed k p))) p.1.2
    have hintS_eq : ∀ p : StiefelV2 k, intS p = int2 (stiefelSwap p) := by
      intro p
      let q := stiefelSwap p
      have hSw_emb : fkmBlockSwap k (fkmStiefelEmbed k p) = fkmStiefelEmbed k q :=
        fkmBlockSwap_embed k p
      have hL_dF : fkmLeft k (dF_S (fkmStiefelEmbed k p)) =
          fkmRight k (dF_r (fkmStiefelEmbed k q)) := by
        funext i; dsimp [dF_S, fkmLeft, fkmRight]; rw [hSw_emb, fkmFlipIdx_leftIdx]
      have hR_dG : fkmRight k (dG_S (fkmStiefelEmbed k p)) =
          fkmLeft k (dG (fkmStiefelEmbed k q)) := by
        funext i; dsimp [dG_S, fkmLeft, fkmRight]; rw [hSw_emb, fkmFlipIdx_rightIdx]
      have hD1_eq : stiefelD1 dF_S p = stiefelD2 dF_r q := by
        unfold stiefelD1 stiefelD2; rw [hL_dF, ← stiefelHorizProj_swap p]
      have hD2_eq : stiefelD2 dG_S p = stiefelD1 dG q := by
        unfold stiefelD2 stiefelD1; rw [hR_dG, ← stiefelHorizProj_swap p]
      have hG_eq : G_S (fkmStiefelEmbed k p) = G (fkmStiefelEmbed k q) := by
        dsimp [G_S]; rw [hSw_emb]
      have hhess_eq :
          (∑ i : Fin (k + 2), ∑ j : Fin (k + 2),
            ((if i = j then (1 : ℝ) else 0) - p.1.1 i * p.1.1 j - p.1.2 i * p.1.2 j) *
              hF_S (fkmStiefelEmbed k p) (fkmLeftIdx k i) (fkmRightIdx k j)) =
          (∑ i : Fin (k + 2), ∑ j : Fin (k + 2),
            ((if i = j then (1 : ℝ) else 0) - q.1.1 i * q.1.1 j - q.1.2 i * q.1.2 j) *
              hF_r (fkmStiefelEmbed k q) (fkmLeftIdx k i) (fkmRightIdx k j)) := by
        have hpt : ∀ i j : Fin (k + 2),
            ((if i = j then (1 : ℝ) else 0) - p.1.1 i * p.1.1 j - p.1.2 i * p.1.2 j) *
              hF_S (fkmStiefelEmbed k p) (fkmLeftIdx k i) (fkmRightIdx k j) =
            ((if j = i then (1 : ℝ) else 0) - q.1.1 j * q.1.1 i - q.1.2 j * q.1.2 i) *
              hF_r (fkmStiefelEmbed k q) (fkmLeftIdx k j) (fkmRightIdx k i) := by
          intro i j
          have hp_coeff :
              (if i = j then (1 : ℝ) else 0) - p.1.1 i * p.1.1 j - p.1.2 i * p.1.2 j =
              (if j = i then (1 : ℝ) else 0) - q.1.1 j * q.1.1 i - q.1.2 j * q.1.2 i := by
            dsimp [q, stiefelSwap]
            by_cases hij : i = j <;> simp [hij, eq_comm] <;> ring
          have hh_val :
              hF_S (fkmStiefelEmbed k p) (fkmLeftIdx k i) (fkmRightIdx k j) =
              hF_r (fkmStiefelEmbed k q) (fkmLeftIdx k j) (fkmRightIdx k i) := by
            dsimp [hF_S]
            rw [hSw_emb, fkmFlipIdx_leftIdx, fkmFlipIdx_rightIdx]
            exact (hsymm (fkmStiefelEmbed k q) (fkmLeftIdx k j) (fkmRightIdx k i)
              (fkmLeftIdx_ne_rightIdx k j i)).symm
          rw [hp_coeff, hh_val]
        simp_rw [hpt]
        exact Finset.sum_comm
      dsimp [intS, int2]
      rw [hD1_eq, hD2_eq, hG_eq, hhess_eq, hL_dF]
      rfl
    have hswap_cont : Continuous (fun p : StiefelV2 k => stiefelSwap p) :=
      Continuous.subtype_mk
        (Continuous.prodMk
          ((continuous_subtype_val : Continuous (fun p : StiefelV2 k => p.1)).snd)
          ((continuous_subtype_val : Continuous (fun p : StiefelV2 k => p.1)).fst))
        (fun p => (stiefelSwap p).2)
    have hintS_c : Continuous intS := (hint2_c.comp hswap_cont).congr (fun p => (hintS_eq p).symm)
    have hstS : IV.eval intS hintS_c = 0 :=
      stiefel_fiber_stokes_c2 hk hUS hsubS hdF_S_c hhF_S_c hhF_S_part hG_S hintS_c
    have hst2 : IV.eval int2 hint2_c = 0 := by
      rw [← stiefelV2Integral_swap_inv hk int2 hint2_c]
      exact (IV.eval_congr _ hintS_c (fun p => (hintS_eq p).symm)).trans hstS
    -- Subtract `hst2` from `hst1`: the mixed second derivatives cancel identically!
    have hdiff_pt : ∀ p : StiefelV2 k, target_r p = int1 p - int2 p := by
      intro p; dsimp [target_r, int1, int2]; unfold stiefelRotGrad; ring
    rw [IV.eval_congr htr_c (pcont_sub hint1_c hint2_c) hdiff_pt,
      IV.map_sub _ _ hint1_c hint2_c (hs := pcont_sub hint1_c hint2_c),
      hst1, hst2, sub_self]
  -- Step 2: Uniform passage `r → 0⁺` on `StiefelV2 k`:
  let WG : StiefelV2 k → ℝ := fun p =>
    1 + (∑ i : Fin (k + 2), |stiefelD2 dG p i|) +
      (∑ i : Fin (k + 2), |stiefelD1 dG p i|) +
      (k : ℝ) * |G (fkmStiefelEmbed k p)| * ∑ i : Fin (k + 2), (|p.1.2 i| + |p.1.1 i|)
  have hWG_c : Continuous WG :=
    pcont_add
      (pcont_add
        (pcont_add (pcont_const 1)
          (continuous_finsetSum Finset.univ (fun i _ => (continuous_stiefelD2_coord hsub hG i).abs)))
        (continuous_finsetSum Finset.univ (fun i _ => (continuous_stiefelD1_coord hsub hG i).abs)))
      (pcont_mul (pcont_const_mul (k : ℝ) hGc.abs)
        (continuous_finsetSum Finset.univ (fun i _ =>
          pcont_add (he2_c i).abs (he1_c i).abs)))
  have hWG_ge1 : ∀ p : StiefelV2 k, (1 : ℝ) ≤ WG p := fun p => by
    dsimp [WG]
    have h1 : 0 ≤ ∑ i : Fin (k + 2), |stiefelD2 dG p i| :=
      Finset.sum_nonneg (fun i _ => abs_nonneg _)
    have h2 : 0 ≤ ∑ i : Fin (k + 2), |stiefelD1 dG p i| :=
      Finset.sum_nonneg (fun i _ => abs_nonneg _)
    have h3 : 0 ≤ (k : ℝ) * |G (fkmStiefelEmbed k p)| *
        ∑ i : Fin (k + 2), (|p.1.2 i| + |p.1.1 i|) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (abs_nonneg _))
        (Finset.sum_nonneg (fun i _ => add_nonneg (abs_nonneg _) (abs_nonneg _)))
    linarith
  have hCG_pos : 0 < IV.eval WG hWG_c :=
    lt_of_lt_of_le (stiefelV2Integral_vol_pos k) (IV.mono (pcont_const 1) hWG_c hWG_ge1)
  have htarget_zero : IV.eval target htarget_c = 0 := by
    by_contra hne
    let ε : ℝ := |IV.eval target htarget_c|
    have hε_pos : 0 < ε := abs_pos.mpr hne
    let δ : ℝ := ε / (2 * IV.eval WG hWG_c)
    have hδ_pos : 0 < δ := by positivity
    -- Choose `r > 0` small enough for all `2 * k + 4` components of `dF_cut`:
    have hex_a : ∀ a : Fin (2 * k + 4), ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 ∧
        ∀ {r : ℝ}, 0 < r → r ≤ r₀ → ∀ p : StiefelV2 k,
          |mollify r (fun z => dF_cut z a) (hdFc_cut a) (fkmStiefelEmbed k p) -
            dF_cut (fkmStiefelEmbed k p) a| ≤ δ :=
      fun a => mollify_uniform_approx_on_stiefel (hdFc_cut a) hδ_pos
    choose rfn hrfn_pos _ hrfn_approx using hex_a
    have huniv_ne : (Finset.univ : Finset (Fin (2 * k + 4))).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    let r : ℝ := Finset.univ.inf' huniv_ne rfn
    have hr_pos : 0 < r := (Finset.lt_inf'_iff huniv_ne).mpr (fun a _ => hrfn_pos a)
    have hr_le : ∀ a : Fin (2 * k + 4), r ≤ rfn a :=
      fun a => Finset.inf'_le rfn (Finset.mem_univ a)
    let dF_r : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ :=
      fun y a => mollify r (fun z => dF_cut z a) (hdFc_cut a) y
    have hF_r_part : HasContPartialsOn U (mollify r F_cut hFc_cut) dF_r :=
      ((mollify_hasContPartialsOn (ne_of_gt hr_pos) hFc_cut).2.mono (Set.subset_univ U)).congr_open hU
        (fun _ _ => rfl)
        (fun y _ a => ((mollify_compact_grad_eq_and_hess_symm (ne_of_gt hr_pos)
          hFc_cut hdFc_cut hpart_cut (fun z hz => (hsupp_cut z hz).1)).1 y a).symm)
    let target_r : StiefelV2 k → ℝ := fun p =>
      (vecDot (stiefelD1 dF_r p) (stiefelD2 dG p) - vecDot (stiefelD2 dF_r p) (stiefelD1 dG p)) -
        (k : ℝ) * (G (fkmStiefelEmbed k p) * stiefelRotGrad dF_r p)
    have htr_c : Continuous target_r :=
      pcont_sub
        (pcont_sub
          (continuous_finsetSum Finset.univ (fun i _ =>
            pcont_mul (continuous_stiefelD1_coord hsub hF_r_part i)
              (continuous_stiefelD2_coord hsub hG i)))
          (continuous_finsetSum Finset.univ (fun i _ =>
            pcont_mul (continuous_stiefelD2_coord hsub hF_r_part i)
              (continuous_stiefelD1_coord hsub hG i))))
        (pcont_const_mul (k : ℝ) (pcont_mul hGc (continuous_stiefelRotGrad hsub hF_r_part)))
    have htr_zero : IV.eval target_r htr_c = 0 := htarget_r_zero hr_pos htr_c
    have hcoord_close : ∀ (p : StiefelV2 k) (a : Fin (2 * k + 4)),
        |dF_r (fkmStiefelEmbed k p) a - dF (fkmStiefelEmbed k p) a| ≤ δ := by
      intro p a
      rw [← (hon_stiefel p).2 a]
      exact hrfn_approx a hr_pos (hr_le a) p
    -- Pointwise bound `|target p - target_r p| ≤ δ * WG p`:
    have hpt_bnd : ∀ p : StiefelV2 k, |target p - target_r p| ≤ δ * WG p := by
      intro p
      let y := fkmStiefelEmbed k p
      have hb_sum : ∀ (u1 u2 w : Fin (k + 2) → ℝ),
          (∀ i, |u1 i - u2 i| ≤ δ) →
          |vecDot u1 w - vecDot u2 w| ≤ δ * ∑ i : Fin (k + 2), |w i| := by
        intro u1 u2 w hu
        have h1 : vecDot u1 w - vecDot u2 w = ∑ i : Fin (k + 2), (u1 i - u2 i) * w i := by
          unfold vecDot; rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl (fun _ _ => by ring)
        rw [h1, Finset.mul_sum]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun i _ => ?_))
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hu i) (abs_nonneg _)
      have hb1 : |vecDot (stiefelD1 dF p) (stiefelD2 dG p) -
          vecDot (stiefelD1 dF_r p) (stiefelD2 dG p)| ≤
          δ * ∑ i : Fin (k + 2), |stiefelD2 dG p i| := by
        unfold stiefelD1 stiefelD2
        rw [vecDot_stiefelHorizProj_left, vecDot_stiefelHorizProj_left]
        exact hb_sum _ _ _ (fun i => by
          rw [abs_sub_comm]; exact hcoord_close p (fkmLeftIdx k i))
      have hb2 : |vecDot (stiefelD2 dF p) (stiefelD1 dG p) -
          vecDot (stiefelD2 dF_r p) (stiefelD1 dG p)| ≤
          δ * ∑ i : Fin (k + 2), |stiefelD1 dG p i| := by
        unfold stiefelD2 stiefelD1
        rw [vecDot_stiefelHorizProj_left, vecDot_stiefelHorizProj_left]
        exact hb_sum _ _ _ (fun i => by
          rw [abs_sub_comm]; exact hcoord_close p (fkmRightIdx k i))
      have hb3 : |stiefelRotGrad dF p - stiefelRotGrad dF_r p| ≤
          δ * ∑ i : Fin (k + 2), (|p.1.2 i| + |p.1.1 i|) := by
        unfold stiefelRotGrad
        have hsplit : (vecDot (fkmLeft k (dF y)) p.1.2 - vecDot (fkmRight k (dF y)) p.1.1) -
            (vecDot (fkmLeft k (dF_r y)) p.1.2 - vecDot (fkmRight k (dF_r y)) p.1.1) =
            (vecDot (fkmLeft k (dF y)) p.1.2 - vecDot (fkmLeft k (dF_r y)) p.1.2) -
            (vecDot (fkmRight k (dF y)) p.1.1 - vecDot (fkmRight k (dF_r y)) p.1.1) := by ring
        change |(vecDot (fkmLeft k (dF y)) p.1.2 - vecDot (fkmRight k (dF y)) p.1.1) -
          (vecDot (fkmLeft k (dF_r y)) p.1.2 - vecDot (fkmRight k (dF_r y)) p.1.1)| ≤ _
        rw [hsplit]
        have hL := hb_sum (fkmLeft k (dF y)) (fkmLeft k (dF_r y)) p.1.2
          (fun i => by rw [abs_sub_comm]; exact hcoord_close p (fkmLeftIdx k i))
        have hR := hb_sum (fkmRight k (dF y)) (fkmRight k (dF_r y)) p.1.1
          (fun i => by rw [abs_sub_comm]; exact hcoord_close p (fkmRightIdx k i))
        have htri := abs_sub (vecDot (fkmLeft k (dF y)) p.1.2 - vecDot (fkmLeft k (dF_r y)) p.1.2)
          (vecDot (fkmRight k (dF y)) p.1.1 - vecDot (fkmRight k (dF_r y)) p.1.1)
        rw [Finset.sum_add_distrib, mul_add]
        linarith
      have hb3_mul : |(k : ℝ) * (G y * stiefelRotGrad dF p) -
          (k : ℝ) * (G y * stiefelRotGrad dF_r p)| ≤
          (k : ℝ) * |G y| * (δ * ∑ i : Fin (k + 2), (|p.1.2 i| + |p.1.1 i|)) := by
        rw [show (k : ℝ) * (G y * stiefelRotGrad dF p) - (k : ℝ) * (G y * stiefelRotGrad dF_r p) =
          ((k : ℝ) * G y) * (stiefelRotGrad dF p - stiefelRotGrad dF_r p) by ring,
          abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
        exact mul_le_mul_of_nonneg_left hb3 (mul_nonneg (Nat.cast_nonneg k) (abs_nonneg _))
      have hdecomp : target p - target_r p =
          ((vecDot (stiefelD1 dF p) (stiefelD2 dG p) - vecDot (stiefelD1 dF_r p) (stiefelD2 dG p)) -
           (vecDot (stiefelD2 dF p) (stiefelD1 dG p) - vecDot (stiefelD2 dF_r p) (stiefelD1 dG p))) -
          ((k : ℝ) * (G y * stiefelRotGrad dF p) - (k : ℝ) * (G y * stiefelRotGrad dF_r p)) := by
        dsimp [target, target_r, y]; ring
      rw [hdecomp]
      have ht1 := abs_sub
        ((vecDot (stiefelD1 dF p) (stiefelD2 dG p) - vecDot (stiefelD1 dF_r p) (stiefelD2 dG p)) -
         (vecDot (stiefelD2 dF p) (stiefelD1 dG p) - vecDot (stiefelD2 dF_r p) (stiefelD1 dG p)))
        ((k : ℝ) * (G y * stiefelRotGrad dF p) - (k : ℝ) * (G y * stiefelRotGrad dF_r p))
      have ht2 := abs_sub
        (vecDot (stiefelD1 dF p) (stiefelD2 dG p) - vecDot (stiefelD1 dF_r p) (stiefelD2 dG p))
        (vecDot (stiefelD2 dF p) (stiefelD1 dG p) - vecDot (stiefelD2 dF_r p) (stiefelD1 dG p))
      have hpos_δ : 0 < δ := hδ_pos
      dsimp [WG, y] at hb3_mul ⊢
      nlinarith
    have hdiff_c := pcont_sub htarget_c htr_c
    have hup := IV.mono hdiff_c (pcont_const_mul δ hWG_c)
      (fun p => le_trans (le_abs_self _) (hpt_bnd p))
    have hlo := IV.mono (pcont_const_mul (-δ) hWG_c) hdiff_c
      (fun p => by have h := (abs_le.mp (hpt_bnd p)).1; linarith)
    rw [IV.map_sub _ _ htarget_c htr_c (hs := hdiff_c), htr_zero, sub_zero,
      IV.map_const_mul δ _ hWG_c (hcf := pcont_const_mul δ hWG_c)] at hup
    rw [IV.map_sub _ _ htarget_c htr_c (hs := hdiff_c), htr_zero, sub_zero,
      IV.map_const_mul (-δ) _ hWG_c (hcf := pcont_const_mul (-δ) hWG_c)] at hlo
    have habs_le : ε ≤ δ * IV.eval WG hWG_c := abs_le.mpr ⟨by linarith, hup⟩
    have hhalf : δ * IV.eval WG hWG_c = ε / 2 := by
      dsimp [δ]; field_simp [ne_of_gt hCG_pos]
    linarith
  rw [IV.map_sub _ _ hc_lhs hc_rhs (hs := htarget_c),
    IV.map_const_mul (k : ℝ) _ (pcont_mul hGc (continuous_stiefelRotGrad hsub hF))
      (hcf := hc_rhs)] at htarget_zero
  linarith

/-- **Symmetric Unconditional `C¹` Stiefel Commutator Integration by Parts (`∀ k ≥ 1`)**:
`2 ∫_{V_2} (⟨D_1 F, D_2 G⟩ - ⟨D_2 F, D_1 G⟩) = k ∫_{V_2} (G ∂_s F - F ∂_s G)`. -/
theorem stiefel_commutator_ibp {k : ℕ} (hk : 1 ≤ k)
    {U : Set (Fin (2 * k + 4) → ℝ)} (hU : IsOpen U)
    (hsub : ∀ p : StiefelV2 k, fkmStiefelEmbed k p ∈ U)
    {F G : (Fin (2 * k + 4) → ℝ) → ℝ}
    {dF dG : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ}
    (hF : HasContPartialsOn U F dF) (hG : HasContPartialsOn U G dG) :
    let hFc : Continuous (fun p : StiefelV2 k => F (fkmStiefelEmbed k p)) :=
      (hF.continuousOn_of_isOpen hU).comp_continuous (continuous_fkmStiefelEmbed k) hsub
    let hGc : Continuous (fun p : StiefelV2 k => G (fkmStiefelEmbed k p)) :=
      (hG.continuousOn_of_isOpen hU).comp_continuous (continuous_fkmStiefelEmbed k) hsub
    2 * (stiefelV2Integral k).eval
      (fun p => vecDot (stiefelD1 dF p) (stiefelD2 dG p) -
        vecDot (stiefelD2 dF p) (stiefelD1 dG p))
      (pcont_sub
        (continuous_finsetSum Finset.univ (fun i _ =>
          pcont_mul (continuous_stiefelD1_coord hsub hF i) (continuous_stiefelD2_coord hsub hG i)))
        (continuous_finsetSum Finset.univ (fun i _ =>
          pcont_mul (continuous_stiefelD2_coord hsub hF i) (continuous_stiefelD1_coord hsub hG i)))) =
    (k : ℝ) * (stiefelV2Integral k).eval
      (fun p => G (fkmStiefelEmbed k p) * stiefelRotGrad dF p -
        F (fkmStiefelEmbed k p) * stiefelRotGrad dG p)
      (pcont_sub (pcont_mul hGc (continuous_stiefelRotGrad hsub hF))
        (pcont_mul hFc (continuous_stiefelRotGrad hsub hG))) := by
  intro hFc hGc
  have hone := stiefel_commutator_ibp_one_sided hk hU hsub hF hG
  have hrot := stiefel_rot_ibp hk hU hsub hF hG
  dsimp only at hone hrot
  have hc1 := pcont_mul hGc (continuous_stiefelRotGrad hsub hF)
  have hc2 := pcont_mul hFc (continuous_stiefelRotGrad hsub hG)
  rw [(stiefelV2Integral k).map_add _ _ hc1 hc2 (hab := pcont_add hc1 hc2)] at hrot
  rw [(stiefelV2Integral k).map_sub _ _ hc1 hc2 (hs := pcont_sub hc1 hc2), hone]
  linear_combination (k : ℝ) * hrot

/-! ## Section 3: Bogomolny Sum-of-Squares Identity and Modes `m ≥ 3` and `m = 2` -/

/-- Nonnegative horizontal Bogomolny sum-of-squares density on `StiefelV2 k`:
`|√c_1 D_1 A + √c_2 D_2 B|² + |√c_1 D_1 B - √c_2 D_2 A|² ≥ 0`. -/
noncomputable def stiefelBogomolnySq (k : ℕ)
    (dA dB : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ) (p : StiefelV2 k) : ℝ :=
  vecNormSq (fun i => Real.sqrt (fkmC1 k) * stiefelD1 dA p i +
    Real.sqrt (fkmC2 k) * stiefelD2 dB p i) +
  vecNormSq (fun i => Real.sqrt (fkmC1 k) * stiefelD1 dB p i -
    Real.sqrt (fkmC2 k) * stiefelD2 dA p i)

lemma stiefelBogomolnySq_nonneg (k : ℕ)
    (dA dB : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ) (p : StiefelV2 k) :
    0 ≤ stiefelBogomolnySq k dA dB p :=
  add_nonneg (vecNormSq_nonneg _) (vecNormSq_nonneg _)

lemma continuous_stiefelBogomolnySq {k : ℕ}
    {U : Set (Fin (2 * k + 4) → ℝ)} (hsub : ∀ p : StiefelV2 k, fkmStiefelEmbed k p ∈ U)
    {A B : (Fin (2 * k + 4) → ℝ) → ℝ}
    {dA dB : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ}
    (hA : HasContPartialsOn U A dA) (hB : HasContPartialsOn U B dB) :
    Continuous (stiefelBogomolnySq k dA dB) :=
  pcont_add
    (continuous_finsetSum Finset.univ (fun i _ =>
      pcont_sq (pcont_add
        (pcont_const_mul (Real.sqrt (fkmC1 k)) (continuous_stiefelD1_coord hsub hA i))
        (pcont_const_mul (Real.sqrt (fkmC2 k)) (continuous_stiefelD2_coord hsub hB i)))))
    (continuous_finsetSum Finset.univ (fun i _ =>
      pcont_sq (pcont_sub
        (pcont_const_mul (Real.sqrt (fkmC1 k)) (continuous_stiefelD1_coord hsub hB i))
        (pcont_const_mul (Real.sqrt (fkmC2 k)) (continuous_stiefelD2_coord hsub hA i)))))

lemma stiefelBogomolnySq_expand {k : ℕ} (hk : 1 ≤ k)
    (dA dB : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ) (p : StiefelV2 k) :
    stiefelBogomolnySq k dA dB p =
      fkmC1 k * (vecNormSq (stiefelD1 dA p) + vecNormSq (stiefelD1 dB p)) +
      fkmC2 k * (vecNormSq (stiefelD2 dA p) + vecNormSq (stiefelD2 dB p)) +
      (4 * Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) / (k : ℝ)) *
        (vecDot (stiefelD1 dA p) (stiefelD2 dB p) -
          vecDot (stiefelD2 dA p) (stiefelD1 dB p)) := by
  have hrad := fkm_radii_identities hk
  have hr1 : 0 < fkmR1 k := hrad.2.2.2.1
  have hr2 : 0 < fkmR2 k := hrad.2.2.2.2.1
  have hc1_nn : 0 ≤ fkmC1 k := by unfold fkmC1; positivity
  have hc2_nn : 0 ≤ fkmC2 k := by unfold fkmC2; positivity
  have hc12 : fkmC1 k * fkmC2 k = 4 * ((k : ℝ) + 1) / (k : ℝ) := hrad.2.2.2.2.2.2.2.2.2.2.2
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  have hsq1 : (Real.sqrt (fkmC1 k)) ^ 2 = fkmC1 k := Real.sq_sqrt hc1_nn
  have hsq2 : (Real.sqrt (fkmC2 k)) ^ 2 = fkmC2 k := Real.sq_sqrt hc2_nn
  have hprod_sqrt : 2 * (Real.sqrt (fkmC1 k) * Real.sqrt (fkmC2 k)) =
      4 * Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) / (k : ℝ) := by
    rw [← Real.sqrt_mul hc1_nn, hc12]
    have h1 : 4 * ((k : ℝ) + 1) / (k : ℝ) =
        ((2 : ℝ) / (k : ℝ)) ^ 2 * ((k : ℝ) * ((k : ℝ) + 1)) := by
      field_simp [hk_ne]; ring
    rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    ring
  unfold stiefelBogomolnySq vecNormSq vecDot
  have hpt : ∀ i : Fin (k + 2),
      (Real.sqrt (fkmC1 k) * stiefelD1 dA p i + Real.sqrt (fkmC2 k) * stiefelD2 dB p i) ^ 2 +
      (Real.sqrt (fkmC1 k) * stiefelD1 dB p i - Real.sqrt (fkmC2 k) * stiefelD2 dA p i) ^ 2 =
      (Real.sqrt (fkmC1 k)) ^ 2 * ((stiefelD1 dA p i) ^ 2 + (stiefelD1 dB p i) ^ 2) +
      (Real.sqrt (fkmC2 k)) ^ 2 * ((stiefelD2 dA p i) ^ 2 + (stiefelD2 dB p i) ^ 2) +
      (2 * (Real.sqrt (fkmC1 k) * Real.sqrt (fkmC2 k))) *
        (stiefelD1 dA p i * stiefelD2 dB p i - stiefelD2 dA p i * stiefelD1 dB p i) :=
    fun _ => by ring
  rw [← Finset.sum_add_distrib]
  simp_rw [hpt, hsq1, hsq2, hprod_sqrt]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-- **Integrated Bogomolny Sum-of-Squares Decomposition on `StiefelV2 k` (`∀ k ≥ 1`)**:
`∫_{V_2} E_m(A, B) = ∫_{V_2} (m²(k+1)(A² + B²) + (k+1)((∂_s A)² + (∂_s B)²) + 2(m-1)√(k(k+1))(B ∂_s A - A ∂_s B) + S_Bog(A, B))`. -/
theorem stiefel_bogomolny_sos {k : ℕ} (hk : 1 ≤ k) (m : ℝ)
    {U : Set (Fin (2 * k + 4) → ℝ)} (hU : IsOpen U)
    (hsub : ∀ p : StiefelV2 k, fkmStiefelEmbed k p ∈ U)
    {A B : (Fin (2 * k + 4) → ℝ) → ℝ}
    {dA dB : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ}
    (hA : HasContPartialsOn U A dA) (hB : HasContPartialsOn U B dB) :
    let hAc : Continuous (fun p : StiefelV2 k => A (fkmStiefelEmbed k p)) :=
      (hA.continuousOn_of_isOpen hU).comp_continuous (continuous_fkmStiefelEmbed k) hsub
    let hBc : Continuous (fun p : StiefelV2 k => B (fkmStiefelEmbed k p)) :=
      (hB.continuousOn_of_isOpen hU).comp_continuous (continuous_fkmStiefelEmbed k) hsub
    (stiefelV2Integral k).eval (fkmModePosDensity k m A B dA dB)
      (continuous_fkmModePosDensity m hU hsub hA hB) =
    (stiefelV2Integral k).eval
      (fun p =>
        m ^ 2 * ((k : ℝ) + 1) *
          ((A (fkmStiefelEmbed k p)) ^ 2 + (B (fkmStiefelEmbed k p)) ^ 2) +
        ((k : ℝ) + 1) * ((stiefelRotGrad dA p) ^ 2 + (stiefelRotGrad dB p) ^ 2) +
        2 * (m - 1) * Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) *
          (B (fkmStiefelEmbed k p) * stiefelRotGrad dA p -
           A (fkmStiefelEmbed k p) * stiefelRotGrad dB p) +
        stiefelBogomolnySq k dA dB p)
      (pcont_add
        (pcont_add
          (pcont_add
            (pcont_const_mul _ (pcont_add (pcont_sq hAc) (pcont_sq hBc)))
            (pcont_const_mul _ (pcont_add (pcont_sq (continuous_stiefelRotGrad hsub hA))
              (pcont_sq (continuous_stiefelRotGrad hsub hB)))))
          (pcont_const_mul _
            (pcont_sub (pcont_mul hBc (continuous_stiefelRotGrad hsub hA))
              (pcont_mul hAc (continuous_stiefelRotGrad hsub hB)))))
        (continuous_stiefelBogomolnySq hsub hA hB)) := by
  intro hAc hBc
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  have hc_lhs := continuous_fkmModePosDensity m hU hsub hA hB
  have hc_rhs := pcont_add
    (pcont_add
      (pcont_add
        (pcont_const_mul (m ^ 2 * ((k : ℝ) + 1)) (pcont_add (pcont_sq hAc) (pcont_sq hBc)))
        (pcont_const_mul ((k : ℝ) + 1) (pcont_add (pcont_sq (continuous_stiefelRotGrad hsub hA))
          (pcont_sq (continuous_stiefelRotGrad hsub hB)))))
      (pcont_const_mul (2 * (m - 1) * Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)))
        (pcont_sub (pcont_mul hBc (continuous_stiefelRotGrad hsub hA))
          (pcont_mul hAc (continuous_stiefelRotGrad hsub hB)))))
    (continuous_stiefelBogomolnySq hsub hA hB)
  have hc_comm : Continuous (fun p : StiefelV2 k =>
      vecDot (stiefelD1 dA p) (stiefelD2 dB p) - vecDot (stiefelD2 dA p) (stiefelD1 dB p)) :=
    pcont_sub
      (continuous_finsetSum Finset.univ (fun i _ =>
        pcont_mul (continuous_stiefelD1_coord hsub hA i) (continuous_stiefelD2_coord hsub hB i)))
      (continuous_finsetSum Finset.univ (fun i _ =>
        pcont_mul (continuous_stiefelD2_coord hsub hA i) (continuous_stiefelD1_coord hsub hB i)))
  have hc_rot : Continuous (fun p : StiefelV2 k =>
      B (fkmStiefelEmbed k p) * stiefelRotGrad dA p -
        A (fkmStiefelEmbed k p) * stiefelRotGrad dB p) :=
    pcont_sub (pcont_mul hBc (continuous_stiefelRotGrad hsub hA))
      (pcont_mul hAc (continuous_stiefelRotGrad hsub hB))
  -- Pointwise difference between `RHS` and `LHS`:
  let γ := Real.sqrt ((k : ℝ) * ((k : ℝ) + 1))
  have hpt_diff : ∀ p : StiefelV2 k,
      (m ^ 2 * ((k : ℝ) + 1) *
          ((A (fkmStiefelEmbed k p)) ^ 2 + (B (fkmStiefelEmbed k p)) ^ 2) +
        ((k : ℝ) + 1) * ((stiefelRotGrad dA p) ^ 2 + (stiefelRotGrad dB p) ^ 2) +
        2 * (m - 1) * γ *
          (B (fkmStiefelEmbed k p) * stiefelRotGrad dA p -
           A (fkmStiefelEmbed k p) * stiefelRotGrad dB p) +
        stiefelBogomolnySq k dA dB p) -
      fkmModePosDensity k m A B dA dB p =
      (4 * γ / (k : ℝ)) *
        (vecDot (stiefelD1 dA p) (stiefelD2 dB p) - vecDot (stiefelD2 dA p) (stiefelD1 dB p)) -
      (2 * γ) *
        (B (fkmStiefelEmbed k p) * stiefelRotGrad dA p -
         A (fkmStiefelEmbed k p) * stiefelRotGrad dB p) := by
    intro p
    rw [stiefelBogomolnySq_expand hk dA dB p]
    unfold fkmModePosDensity
    dsimp [γ]; ring
  have hibp := stiefel_commutator_ibp hk hU hsub hA hB
  dsimp only at hibp
  have hdiff_zero :
      (stiefelV2Integral k).eval _ (pcont_sub hc_rhs hc_lhs) = 0 := by
    have hc_t1 := pcont_const_mul (4 * γ / (k : ℝ)) hc_comm
    have hc_t2 := pcont_const_mul (2 * γ) hc_rot
    rw [(stiefelV2Integral k).eval_congr _ (pcont_sub hc_t1 hc_t2) hpt_diff,
      (stiefelV2Integral k).map_sub _ _ hc_t1 hc_t2 (hs := pcont_sub hc_t1 hc_t2),
      (stiefelV2Integral k).map_const_mul (4 * γ / (k : ℝ)) _ hc_comm (hcf := hc_t1),
      (stiefelV2Integral k).map_const_mul (2 * γ) _ hc_rot (hcf := hc_t2)]
    have h1 : (4 * γ / (k : ℝ)) * (stiefelV2Integral k).eval _ hc_comm =
        (2 * γ / (k : ℝ)) * (2 * (stiefelV2Integral k).eval _ hc_comm) := by ring
    rw [h1, hibp]
    field_simp [hk_ne]; ring
  rw [(stiefelV2Integral k).map_sub _ _ hc_rhs hc_lhs (hs := pcont_sub hc_rhs hc_lhs)] at hdiff_zero
  linarith

/-- **High-Frequency Lower Bound (`m ≥ 3`, `∀ k ≥ 1`)**:
`4(k + 1) ∫_{V_2} (A² + B²) ≤ (m² + 2km - k) ∫_{V_2} (A² + B²) ≤ ∫_{V_2} E_m(A, B)`. -/
theorem fkm_mode_ge_three_lower {k : ℕ} (hk : 1 ≤ k) {m : ℝ} (hm : 3 ≤ m)
    {U : Set (Fin (2 * k + 4) → ℝ)} (hU : IsOpen U)
    (hsub : ∀ p : StiefelV2 k, fkmStiefelEmbed k p ∈ U)
    {A B : (Fin (2 * k + 4) → ℝ) → ℝ}
    {dA dB : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ}
    (hA : HasContPartialsOn U A dA) (hB : HasContPartialsOn U B dB) :
    let hAc : Continuous (fun p : StiefelV2 k => A (fkmStiefelEmbed k p)) :=
      (hA.continuousOn_of_isOpen hU).comp_continuous (continuous_fkmStiefelEmbed k) hsub
    let hBc : Continuous (fun p : StiefelV2 k => B (fkmStiefelEmbed k p)) :=
      (hB.continuousOn_of_isOpen hU).comp_continuous (continuous_fkmStiefelEmbed k) hsub
    (4 * ((k : ℝ) + 1)) * (stiefelV2Integral k).eval
      (fun p => (A (fkmStiefelEmbed k p)) ^ 2 + (B (fkmStiefelEmbed k p)) ^ 2)
      (pcont_add (pcont_sq hAc) (pcont_sq hBc)) ≤
    (stiefelV2Integral k).eval (fkmModePosDensity k m A B dA dB)
      (continuous_fkmModePosDensity m hU hsub hA hB) := by
  intro hAc hBc
  let IV := stiefelV2Integral k
  rw [stiefel_bogomolny_sos hk m hU hsub hA hB]
  have hc_ab := pcont_add (pcont_sq hAc) (pcont_sq hBc)
  rw [← IV.map_const_mul (4 * ((k : ℝ) + 1)) _ hc_ab
    (hcf := pcont_const_mul (4 * ((k : ℝ) + 1)) hc_ab)]
  refine IV.mono (pcont_const_mul (4 * ((k : ℝ) + 1)) hc_ab) _ (fun p => ?_)
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := by linarith
  have hk1_nn : (0 : ℝ) ≤ (k : ℝ) + 1 := by linarith
  have hsqrt_mul : Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) =
      Real.sqrt (k : ℝ) * Real.sqrt ((k : ℝ) + 1) := Real.sqrt_mul hk_nn _
  have hsq_k : (Real.sqrt (k : ℝ)) ^ 2 = (k : ℝ) := Real.sq_sqrt hk_nn
  have hsq_k1 : (Real.sqrt ((k : ℝ) + 1)) ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt hk1_nn
  set a := A (fkmStiefelEmbed k p)
  set b := B (fkmStiefelEmbed k p)
  set sa := stiefelRotGrad dA p
  set sb := stiefelRotGrad dB p
  have hbog_nn : 0 ≤ stiefelBogomolnySq k dA dB p := stiefelBogomolnySq_nonneg k dA dB p
  have hsos_id :
      m ^ 2 * ((k : ℝ) + 1) * (a ^ 2 + b ^ 2) +
        ((k : ℝ) + 1) * (sa ^ 2 + sb ^ 2) +
        2 * (m - 1) * Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) * (b * sa - a * sb) =
      (m ^ 2 + 2 * (k : ℝ) * m - (k : ℝ)) * (a ^ 2 + b ^ 2) +
        (Real.sqrt ((k : ℝ) + 1) * sa + (m - 1) * Real.sqrt (k : ℝ) * b) ^ 2 +
        (Real.sqrt ((k : ℝ) + 1) * sb - (m - 1) * Real.sqrt (k : ℝ) * a) ^ 2 := by
    rw [hsqrt_mul]
    calc m ^ 2 * ((k : ℝ) + 1) * (a ^ 2 + b ^ 2) +
          ((k : ℝ) + 1) * (sa ^ 2 + sb ^ 2) +
          2 * (m - 1) * (Real.sqrt (k : ℝ) * Real.sqrt ((k : ℝ) + 1)) * (b * sa - a * sb)
        = (m ^ 2 * ((k : ℝ) + 1) - (m - 1) ^ 2 * (k : ℝ)) * (a ^ 2 + b ^ 2) +
          (Real.sqrt ((k : ℝ) + 1)) ^ 2 * (sa ^ 2 + sb ^ 2) +
          2 * (m - 1) * (Real.sqrt (k : ℝ) * Real.sqrt ((k : ℝ) + 1)) * (b * sa - a * sb) +
          (m - 1) ^ 2 * (Real.sqrt (k : ℝ)) ^ 2 * (a ^ 2 + b ^ 2) := by
            rw [hsq_k, hsq_k1]; ring
      _ = _ := by ring
  have hcoeff_ge : 4 * ((k : ℝ) + 1) ≤ m ^ 2 + 2 * (k : ℝ) * m - (k : ℝ) := by
    nlinarith
  have hab_nn : 0 ≤ a ^ 2 + b ^ 2 := add_nonneg (sq_nonneg a) (sq_nonneg b)
  nlinarith [hsos_id, mul_le_mul_of_nonneg_right hcoeff_ge hab_nn,
    sq_nonneg (Real.sqrt ((k : ℝ) + 1) * sa + (m - 1) * Real.sqrt (k : ℝ) * b),
    sq_nonneg (Real.sqrt ((k : ℝ) + 1) * sb - (m - 1) * Real.sqrt (k : ℝ) * a), hbog_nn]

/-- **Mode `m = 2` Lower Bound (`∀ k ≥ 1`)**:
For `R_π`-periodic `C¹` Fourier coefficients `(A, B)`,
`4(k + 1) ∫_{V_2} (A² + B²) ≤ ∫_{V_2} E_2(A, B)`. -/
theorem fkm_mode_two_lower {k : ℕ} (hk : 1 ≤ k)
    {U : Set (Fin (2 * k + 4) → ℝ)} (hU : IsOpen U)
    (hsub : ∀ p : StiefelV2 k, fkmStiefelEmbed k p ∈ U)
    {A B : (Fin (2 * k + 4) → ℝ) → ℝ}
    {dA dB : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ}
    (hA : HasContPartialsOn U A dA) (hB : HasContPartialsOn U B dB)
    (hpiA : ∀ p : StiefelV2 k,
      A (fkmStiefelEmbed k (stiefelRot Real.pi p)) = A (fkmStiefelEmbed k p))
    (hpiB : ∀ p : StiefelV2 k,
      B (fkmStiefelEmbed k (stiefelRot Real.pi p)) = B (fkmStiefelEmbed k p)) :
    let hAc : Continuous (fun p : StiefelV2 k => A (fkmStiefelEmbed k p)) :=
      (hA.continuousOn_of_isOpen hU).comp_continuous (continuous_fkmStiefelEmbed k) hsub
    let hBc : Continuous (fun p : StiefelV2 k => B (fkmStiefelEmbed k p)) :=
      (hB.continuousOn_of_isOpen hU).comp_continuous (continuous_fkmStiefelEmbed k) hsub
    (4 * ((k : ℝ) + 1)) * (stiefelV2Integral k).eval
      (fun p => (A (fkmStiefelEmbed k p)) ^ 2 + (B (fkmStiefelEmbed k p)) ^ 2)
      (pcont_add (pcont_sq hAc) (pcont_sq hBc)) ≤
    (stiefelV2Integral k).eval (fkmModePosDensity k 2 A B dA dB)
      (continuous_fkmModePosDensity 2 hU hsub hA hB) := by
  intro hAc hBc
  let IV := stiefelV2Integral k
  rw [stiefel_bogomolny_sos hk 2 hU hsub hA hB]
  obtain ⟨_, hABar_orth, hAOsc_poinc⟩ := stiefel_rot_orbit_pi_periodic_split hk hU hsub hA hpiA
  obtain ⟨_, hBBar_orth, hBOsc_poinc⟩ := stiefel_rot_orbit_pi_periodic_split hk hU hsub hB hpiB
  let a : StiefelV2 k → ℝ := fun p => A (fkmStiefelEmbed k p)
  let b : StiefelV2 k → ℝ := fun p => B (fkmStiefelEmbed k p)
  let aBar : StiefelV2 k → ℝ := stiefelRotOrbitMean a
  let bBar : StiefelV2 k → ℝ := stiefelRotOrbitMean b
  let aOsc : StiefelV2 k → ℝ := fun p => a p - aBar p
  let bOsc : StiefelV2 k → ℝ := fun p => b p - bBar p
  have haBar_c : Continuous aBar := continuous_stiefelRotOrbitMean hAc
  have hbBar_c : Continuous bBar := continuous_stiefelRotOrbitMean hBc
  have haOsc_c : Continuous aOsc := pcont_sub hAc haBar_c
  have hbOsc_c : Continuous bOsc := pcont_sub hBc hbBar_c
  have hsa_c : Continuous (stiefelRotGrad dA) := continuous_stiefelRotGrad hsub hA
  have hsb_c : Continuous (stiefelRotGrad dB) := continuous_stiefelRotGrad hsub hB
  -- Replace `b ∂_s A - a ∂_s B` by `bOsc ∂_s A - aOsc ∂_s B` using `hBBar_orth hA` and `hABar_orth hB`:
  have horth1 : IV.eval (fun p => bBar p * stiefelRotGrad dA p) (pcont_mul hbBar_c hsa_c) = 0 :=
    hBBar_orth hA
  have horth2 : IV.eval (fun p => aBar p * stiefelRotGrad dB p) (pcont_mul haBar_c hsb_c) = 0 :=
    hABar_orth hB
  have hcross_eq :
      IV.eval (fun p => b p * stiefelRotGrad dA p - a p * stiefelRotGrad dB p)
        (pcont_sub (pcont_mul hBc hsa_c) (pcont_mul hAc hsb_c)) =
      IV.eval (fun p => bOsc p * stiefelRotGrad dA p - aOsc p * stiefelRotGrad dB p)
        (pcont_sub (pcont_mul hbOsc_c hsa_c) (pcont_mul haOsc_c hsb_c)) := by
    have hdiff_c := pcont_sub (pcont_mul hbBar_c hsa_c) (pcont_mul haBar_c hsb_c)
    have hdiff0 : IV.eval (fun p => bBar p * stiefelRotGrad dA p - aBar p * stiefelRotGrad dB p)
        hdiff_c = 0 := by
      rw [IV.map_sub _ _ (pcont_mul hbBar_c hsa_c) (pcont_mul haBar_c hsb_c) (hs := hdiff_c),
        horth1, horth2, sub_self]
    have hc1 := pcont_sub (pcont_mul hBc hsa_c) (pcont_mul hAc hsb_c)
    have hc2 := pcont_sub (pcont_mul hbOsc_c hsa_c) (pcont_mul haOsc_c hsb_c)
    have hcongr : IV.eval _ (pcont_sub hc1 hc2) =
        IV.eval (fun p => bBar p * stiefelRotGrad dA p - aBar p * stiefelRotGrad dB p) hdiff_c :=
      IV.eval_congr _ _ (fun p => by dsimp [aOsc, bOsc]; ring)
    rw [IV.map_sub _ _ hc1 hc2 (hs := pcont_sub hc1 hc2), hdiff0] at hcongr
    linarith
  -- Pointwise Young inequality: `2 (bOsc sa - aOsc sb) ≥ -(1/2)(sa² + sb²) - 2(aOsc² + bOsc²)`:
  have hc_osc := pcont_add (pcont_sq haOsc_c) (pcont_sq hbOsc_c)
  have hc_der := pcont_add (pcont_sq hsa_c) (pcont_sq hsb_c)
  have hc_cross_osc := pcont_sub (pcont_mul hbOsc_c hsa_c) (pcont_mul haOsc_c hsb_c)
  have hyoung :
      -(1 / 2 : ℝ) * IV.eval (fun p => (stiefelRotGrad dA p) ^ 2 + (stiefelRotGrad dB p) ^ 2) hc_der -
        2 * IV.eval (fun p => (aOsc p) ^ 2 + (bOsc p) ^ 2) hc_osc ≤
      2 * IV.eval (fun p => bOsc p * stiefelRotGrad dA p - aOsc p * stiefelRotGrad dB p) hc_cross_osc := by
    have hcL := pcont_sub (pcont_const_mul (-(1 / 2 : ℝ)) hc_der) (pcont_const_mul 2 hc_osc)
    have hcR := pcont_const_mul 2 hc_cross_osc
    have hm := IV.mono hcL hcR (fun p => by
      have h1 : 0 ≤ ((stiefelRotGrad dA p + 2 * bOsc p) ^ 2 +
          (stiefelRotGrad dB p - 2 * aOsc p) ^ 2) / 2 := by positivity
      linarith)
    rw [IV.map_sub _ _ (pcont_const_mul (-(1 / 2 : ℝ)) hc_der) (pcont_const_mul 2 hc_osc) (hs := hcL),
      IV.map_const_mul (-(1 / 2 : ℝ)) _ hc_der (hcf := pcont_const_mul (-(1 / 2 : ℝ)) hc_der),
      IV.map_const_mul 2 _ hc_osc (hcf := pcont_const_mul 2 hc_osc),
      IV.map_const_mul 2 _ hc_cross_osc (hcf := hcR)] at hm
    exact hm
  -- Combine with `4 * ∫ (aOsc² + bOsc²) ≤ ∫ (sa² + sb²)` and `γ = √(k(k+1)) ≤ k + 1`:
  let γ := Real.sqrt ((k : ℝ) * ((k : ℝ) + 1))
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hγ_nn : 0 ≤ γ := Real.sqrt_nonneg _
  have hγ_le : γ ≤ (k : ℝ) + 1 := by
    have hsq : γ ^ 2 ≤ ((k : ℝ) + 1) ^ 2 := by
      dsimp [γ]
      rw [Real.sq_sqrt (by positivity)]
      nlinarith
    nlinarith
  have hpoinc_sum :
      4 * IV.eval (fun p => (aOsc p) ^ 2 + (bOsc p) ^ 2) hc_osc ≤
        IV.eval (fun p => (stiefelRotGrad dA p) ^ 2 + (stiefelRotGrad dB p) ^ 2) hc_der := by
    rw [IV.map_add _ _ (pcont_sq haOsc_c) (pcont_sq hbOsc_c) (hab := hc_osc),
      IV.map_add _ _ (pcont_sq hsa_c) (pcont_sq hsb_c) (hab := hc_der)]
    linarith [hAOsc_poinc, hBOsc_poinc]
  -- Drop `stiefelBogomolnySq ≥ 0` and split the remaining integral into `4(k+1)∫(A²+B²)` + excess:
  have hc_ab := pcont_add (pcont_sq hAc) (pcont_sq hBc)
  have hc_t1 := pcont_const_mul ((2 : ℝ) ^ 2 * ((k : ℝ) + 1)) hc_ab
  have hc_t2 := pcont_const_mul ((k : ℝ) + 1) hc_der
  have hc_t3 := pcont_const_mul (2 * ((2 : ℝ) - 1) * γ)
    (pcont_sub (pcont_mul hBc hsa_c) (pcont_mul hAc hsb_c))
  have hc_123 := pcont_add (pcont_add hc_t1 hc_t2) hc_t3
  have hdrop_bog :
      IV.eval _ hc_123 ≤
        IV.eval _ (pcont_add hc_123 (continuous_stiefelBogomolnySq hsub hA hB)) :=
    IV.mono hc_123 _ (fun p => by
      have hb := stiefelBogomolnySq_nonneg k dA dB p
      linarith)
  refine le_trans ?_ hdrop_bog
  rw [IV.map_add _ _ (pcont_add hc_t1 hc_t2) hc_t3 (hab := hc_123),
    IV.map_add _ _ hc_t1 hc_t2 (hab := pcont_add hc_t1 hc_t2),
    IV.map_const_mul _ _ hc_ab (hcf := hc_t1),
    IV.map_const_mul _ _ hc_der (hcf := hc_t2),
    IV.map_const_mul _ _ (pcont_sub (pcont_mul hBc hsa_c) (pcont_mul hAc hsb_c)) (hcf := hc_t3),
    hcross_eq]
  have hyoung_mul := mul_le_mul_of_nonneg_left hyoung hγ_nn
  have hcoef_der_nn : 0 ≤ (k : ℝ) + 1 - γ / 2 := by linarith
  have hpoinc_mul := mul_le_mul_of_nonneg_left hpoinc_sum hcoef_der_nn
  have hosc_nn : 0 ≤ IV.eval (fun p => (aOsc p) ^ 2 + (bOsc p) ^ 2) hc_osc :=
    IV.nonneg_of_pointwise _ hc_osc (fun p => add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hexcess_nn : 0 ≤ 4 * ((k : ℝ) + 1 - γ) *
      IV.eval (fun p => (aOsc p) ^ 2 + (bOsc p) ^ 2) hc_osc :=
    mul_nonneg (by linarith) hosc_nn
  nlinarith


/-! ## Section 4: Ambient Block-Flip Involutions, Singularity-Free Fiber-Mean Extension,
    and Stiefel Fiber Poincaré Inequalities -/

/-- Ambient left-block negation `fkmBlockFlip1 k (z, w) = (-z, w)` on `ℝ^{2k+4}`. -/
def fkmBlockFlip1 (k : ℕ) (y : Fin (2 * k + 4) → ℝ) (a : Fin (2 * k + 4)) : ℝ :=
  if a.1 < k + 2 then -y a else y a

/-- Ambient right-block negation `fkmBlockFlip2 k (z, w) = (z, -w)` on `ℝ^{2k+4}`. -/
def fkmBlockFlip2 (k : ℕ) (y : Fin (2 * k + 4) → ℝ) (a : Fin (2 * k + 4)) : ℝ :=
  if a.1 < k + 2 then y a else -y a

lemma continuous_fkmBlockFlip1 (k : ℕ) : Continuous (fkmBlockFlip1 k) :=
  continuous_pi (fun a => by
    unfold fkmBlockFlip1
    by_cases ha : a.1 < k + 2 <;> simp only [ha, ↓reduceIte]
    · exact (continuous_apply a).neg
    · exact continuous_apply a)

lemma continuous_fkmBlockFlip2 (k : ℕ) : Continuous (fkmBlockFlip2 k) :=
  continuous_pi (fun a => by
    unfold fkmBlockFlip2
    by_cases ha : a.1 < k + 2 <;> simp only [ha, ↓reduceIte]
    · exact continuous_apply a
    · exact (continuous_apply a).neg)

lemma fkmBlockFlip1_embed (k : ℕ) (p : StiefelV2 k) :
    fkmBlockFlip1 k (fkmStiefelEmbed k p) = fkmStiefelEmbed k (stiefelFlip1 p) := by
  funext a; unfold fkmBlockFlip1 fkmStiefelEmbed fkmJoin stiefelFlip1
  by_cases ha : a.1 < k + 2 <;> simp [ha]

lemma fkmBlockFlip2_embed (k : ℕ) (p : StiefelV2 k) :
    fkmBlockFlip2 k (fkmStiefelEmbed k p) = fkmStiefelEmbed k (stiefelFlip2 p) := by
  funext a; unfold fkmBlockFlip2 fkmStiefelEmbed fkmJoin stiefelFlip2
  by_cases ha : a.1 < k + 2 <;> simp [ha]

lemma hasContPartialsOn_comp_fkmBlockFlip1 {k : ℕ}
    {U : Set (Fin (2 * k + 4) → ℝ)}
    {F : (Fin (2 * k + 4) → ℝ) → ℝ}
    {dF : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ}
    (hF : HasContPartialsOn U F dF) :
    HasContPartialsOn (fkmBlockFlip1 k ⁻¹' U)
      (fun y => F (fkmBlockFlip1 k y))
      (fun y a => if a.1 < k + 2 then -dF (fkmBlockFlip1 k y) a
        else dF (fkmBlockFlip1 k y) a) := by
  let M : Fin (2 * k + 4) → Fin (2 * k + 4) → ℝ :=
    fun a b => if b = a then (if a.1 < k + 2 then (-1 : ℝ) else 1) else 0
  have hM_eq : ∀ y : Fin (2 * k + 4) → ℝ,
      (fun a => (0 : ℝ) + ∑ b, M a b * y b) = fkmBlockFlip1 k y := by
    intro y; funext a; dsimp [M, fkmBlockFlip1]
    rw [zero_add, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
    have h0 : ∑ b ∈ Finset.univ.erase a,
        (if b = a then (if a.1 < k + 2 then (-1 : ℝ) else 1) else 0) * y b = 0 :=
      Finset.sum_eq_zero (fun b hb => by simp [Finset.ne_of_mem_erase hb])
    rw [h0, add_zero]
    by_cases ha : a.1 < k + 2 <;> simp [ha]
  have hgrad_eq : ∀ (y : Fin (2 * k + 4) → ℝ) (s : Fin (2 * k + 4)),
      (∑ a, dF (fun c => (0 : ℝ) + ∑ b, M c b * y b) a * M a s) =
        (if s.1 < k + 2 then -dF (fkmBlockFlip1 k y) s else dF (fkmBlockFlip1 k y) s) := by
    intro y s; rw [hM_eq y]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s)]
    have h0 : ∑ a ∈ Finset.univ.erase s, dF (fkmBlockFlip1 k y) a * M a s = 0 :=
      Finset.sum_eq_zero (fun a ha => by simp [M, Ne.symm (Finset.ne_of_mem_erase ha)])
    rw [h0, add_zero]
    by_cases hs : s.1 < k + 2 <;> simp [M, hs]
  have haff := hF.comp_affine (V := fkmBlockFlip1 k ⁻¹' U) (fun _ => 0) M
    (fun y hy => by rw [hM_eq]; exact hy)
  refine ⟨fun s => (haff.grad_contOn s).congr (fun y _ => (hgrad_eq y s).symm),
    fun y hy v => ?_⟩
  have hl := haff.hasDerivAt_line y hy v
  have hfn : (fun t : ℝ => F (fun a => (0 : ℝ) + ∑ b, M a b * (y b + t * v b))) =
      (fun t : ℝ => F (fkmBlockFlip1 k (fun b => y b + t * v b))) := by
    funext t; rw [hM_eq]
  rw [hfn] at hl
  exact hl.congr_deriv (Finset.sum_congr rfl (fun s _ => by rw [hgrad_eq y s]))

lemma hasContPartialsOn_comp_fkmBlockFlip2 {k : ℕ}
    {U : Set (Fin (2 * k + 4) → ℝ)}
    {F : (Fin (2 * k + 4) → ℝ) → ℝ}
    {dF : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ}
    (hF : HasContPartialsOn U F dF) :
    HasContPartialsOn (fkmBlockFlip2 k ⁻¹' U)
      (fun y => F (fkmBlockFlip2 k y))
      (fun y a => if a.1 < k + 2 then dF (fkmBlockFlip2 k y) a
        else -dF (fkmBlockFlip2 k y) a) := by
  let M : Fin (2 * k + 4) → Fin (2 * k + 4) → ℝ :=
    fun a b => if b = a then (if a.1 < k + 2 then (1 : ℝ) else -1) else 0
  have hM_eq : ∀ y : Fin (2 * k + 4) → ℝ,
      (fun a => (0 : ℝ) + ∑ b, M a b * y b) = fkmBlockFlip2 k y := by
    intro y; funext a; dsimp [M, fkmBlockFlip2]
    rw [zero_add, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
    have h0 : ∑ b ∈ Finset.univ.erase a,
        (if b = a then (if a.1 < k + 2 then (1 : ℝ) else -1) else 0) * y b = 0 :=
      Finset.sum_eq_zero (fun b hb => by simp [Finset.ne_of_mem_erase hb])
    rw [h0, add_zero]
    by_cases ha : a.1 < k + 2 <;> simp [ha]
  have hgrad_eq : ∀ (y : Fin (2 * k + 4) → ℝ) (s : Fin (2 * k + 4)),
      (∑ a, dF (fun c => (0 : ℝ) + ∑ b, M c b * y b) a * M a s) =
        (if s.1 < k + 2 then dF (fkmBlockFlip2 k y) s else -dF (fkmBlockFlip2 k y) s) := by
    intro y s; rw [hM_eq y]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s)]
    have h0 : ∑ a ∈ Finset.univ.erase s, dF (fkmBlockFlip2 k y) a * M a s = 0 :=
      Finset.sum_eq_zero (fun a ha => by simp [M, Ne.symm (Finset.ne_of_mem_erase ha)])
    rw [h0, add_zero]
    by_cases hs : s.1 < k + 2 <;> simp [M, hs]
  have haff := hF.comp_affine (V := fkmBlockFlip2 k ⁻¹' U) (fun _ => 0) M
    (fun y hy => by rw [hM_eq]; exact hy)
  refine ⟨fun s => (haff.grad_contOn s).congr (fun y _ => (hgrad_eq y s).symm),
    fun y hy v => ?_⟩
  have hl := haff.hasDerivAt_line y hy v
  have hfn : (fun t : ℝ => F (fun a => (0 : ℝ) + ∑ b, M a b * (y b + t * v b))) =
      (fun t : ℝ => F (fkmBlockFlip2 k (fun b => y b + t * v b))) := by
    funext t; rw [hM_eq]
  rw [hfn] at hl
  exact hl.congr_deriv (Finset.sum_congr rfl (fun s _ => by rw [hgrad_eq y s]))

lemma stiefelHorizProj_flip1 {k : ℕ} (p : StiefelV2 k) (u : Fin (k + 2) → ℝ) :
    stiefelHorizProj (stiefelFlip1 p) u = stiefelHorizProj p u := by
  funext i; unfold stiefelHorizProj stiefelFlip1 vecDot; dsimp
  have h1 : (∑ j : Fin (k + 2), u j * (-p.1.1 j)) = -(∑ j : Fin (k + 2), u j * p.1.1 j) := by
    simp_rw [mul_neg, Finset.sum_neg_distrib]
  rw [h1]; ring

lemma stiefelHorizProj_flip2 {k : ℕ} (p : StiefelV2 k) (u : Fin (k + 2) → ℝ) :
    stiefelHorizProj (stiefelFlip2 p) u = stiefelHorizProj p u := by
  funext i; unfold stiefelHorizProj stiefelFlip2 vecDot; dsimp
  have h1 : (∑ j : Fin (k + 2), u j * (-p.1.2 j)) = -(∑ j : Fin (k + 2), u j * p.1.2 j) := by
    simp_rw [mul_neg, Finset.sum_neg_distrib]
  rw [h1]; ring

lemma stiefelHorizProj_neg {k : ℕ} (p : StiefelV2 k) (u : Fin (k + 2) → ℝ) :
    stiefelHorizProj p (fun j => -u j) = fun i => -stiefelHorizProj p u i := by
  funext i; unfold stiefelHorizProj vecDot
  have h1 : (∑ j : Fin (k + 2), -u j * p.1.1 j) = -(∑ j : Fin (k + 2), u j * p.1.1 j) := by
    simp_rw [neg_mul, Finset.sum_neg_distrib]
  have h2 : (∑ j : Fin (k + 2), -u j * p.1.2 j) = -(∑ j : Fin (k + 2), u j * p.1.2 j) := by
    simp_rw [neg_mul, Finset.sum_neg_distrib]
  rw [h1, h2]; ring

/-- Differential operators on `F ∘ fkmBlockSwap k`. -/
lemma stiefelOps_comp_fkmBlockSwap {k : ℕ}
    (dF : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ) (p : StiefelV2 k) :
    let dFS : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ :=
      fun y a => dF (fkmBlockSwap k y) (fkmFlipIdx k a)
    stiefelRotGrad dFS p = -stiefelRotGrad dF (stiefelSwap p) ∧
    stiefelD1 dFS p = stiefelD2 dF (stiefelSwap p) ∧
    stiefelD2 dFS p = stiefelD1 dF (stiefelSwap p) := by
  intro dFS
  let q := stiefelSwap p
  have hSw : fkmBlockSwap k (fkmStiefelEmbed k p) = fkmStiefelEmbed k q :=
    fkmBlockSwap_embed k p
  have hL : fkmLeft k (dFS (fkmStiefelEmbed k p)) = fkmRight k (dF (fkmStiefelEmbed k q)) := by
    funext i; dsimp [dFS, fkmLeft, fkmRight]; rw [hSw, fkmFlipIdx_leftIdx]
  have hR : fkmRight k (dFS (fkmStiefelEmbed k p)) = fkmLeft k (dF (fkmStiefelEmbed k q)) := by
    funext i; dsimp [dFS, fkmLeft, fkmRight]; rw [hSw, fkmFlipIdx_rightIdx]
  refine ⟨?_, ?_, ?_⟩
  · unfold stiefelRotGrad; rw [hL, hR]; dsimp [q, stiefelSwap]; ring
  · unfold stiefelD1 stiefelD2; rw [hL, ← stiefelHorizProj_swap p]
  · unfold stiefelD2 stiefelD1; rw [hR, ← stiefelHorizProj_swap p]

/-- Differential operators on `F ∘ fkmBlockFlip1 k`. -/
lemma stiefelOps_comp_fkmBlockFlip1 {k : ℕ}
    (dF : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ) (p : StiefelV2 k) :
    let dF1 : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ :=
      fun y a => if a.1 < k + 2 then -dF (fkmBlockFlip1 k y) a else dF (fkmBlockFlip1 k y) a
    stiefelRotGrad dF1 p = -stiefelRotGrad dF (stiefelFlip1 p) ∧
    stiefelD1 dF1 p = (fun i => -stiefelD1 dF (stiefelFlip1 p) i) ∧
    stiefelD2 dF1 p = stiefelD2 dF (stiefelFlip1 p) := by
  intro dF1
  let q := stiefelFlip1 p
  have hFl : fkmBlockFlip1 k (fkmStiefelEmbed k p) = fkmStiefelEmbed k q :=
    fkmBlockFlip1_embed k p
  have hL : fkmLeft k (dF1 (fkmStiefelEmbed k p)) =
      fun i => -fkmLeft k (dF (fkmStiefelEmbed k q)) i := by
    funext i; dsimp [dF1, fkmLeft]; unfold fkmLeftIdx; simp [i.2, hFl]
  have hR : fkmRight k (dF1 (fkmStiefelEmbed k p)) =
      fkmRight k (dF (fkmStiefelEmbed k q)) := by
    funext i; dsimp [dF1, fkmRight]; unfold fkmRightIdx
    have hni : ¬ (k + 2 + i.1 < k + 2) := by omega
    simp [hni, hFl]
  refine ⟨?_, ?_, ?_⟩
  · unfold stiefelRotGrad vecDot; rw [hL, hR]; dsimp [q, stiefelFlip1]
    simp_rw [neg_mul, mul_neg, Finset.sum_neg_distrib]; ring
  · unfold stiefelD1; rw [hL, stiefelHorizProj_neg, ← stiefelHorizProj_flip1 p]
  · unfold stiefelD2; rw [hR, ← stiefelHorizProj_flip1 p]

/-- Differential operators on `F ∘ fkmBlockFlip2 k`. -/
lemma stiefelOps_comp_fkmBlockFlip2 {k : ℕ}
    (dF : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ) (p : StiefelV2 k) :
    let dF2 : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ :=
      fun y a => if a.1 < k + 2 then dF (fkmBlockFlip2 k y) a else -dF (fkmBlockFlip2 k y) a
    stiefelRotGrad dF2 p = -stiefelRotGrad dF (stiefelFlip2 p) ∧
    stiefelD1 dF2 p = stiefelD1 dF (stiefelFlip2 p) ∧
    stiefelD2 dF2 p = (fun i => -stiefelD2 dF (stiefelFlip2 p) i) := by
  intro dF2
  let q := stiefelFlip2 p
  have hFl : fkmBlockFlip2 k (fkmStiefelEmbed k p) = fkmStiefelEmbed k q :=
    fkmBlockFlip2_embed k p
  have hL : fkmLeft k (dF2 (fkmStiefelEmbed k p)) =
      fkmLeft k (dF (fkmStiefelEmbed k q)) := by
    funext i; dsimp [dF2, fkmLeft]; unfold fkmLeftIdx; simp [i.2, hFl]
  have hR : fkmRight k (dF2 (fkmStiefelEmbed k p)) =
      fun i => -fkmRight k (dF (fkmStiefelEmbed k q)) i := by
    funext i; dsimp [dF2, fkmRight]; unfold fkmRightIdx
    have hni : ¬ (k + 2 + i.1 < k + 2) := by omega
    simp [hni, hFl]
  refine ⟨?_, ?_, ?_⟩
  · unfold stiefelRotGrad vecDot; rw [hL, hR]; dsimp [q, stiefelFlip2]
    simp_rw [neg_mul, mul_neg, Finset.sum_neg_distrib]; ring
  · unfold stiefelD1; rw [hL, ← stiefelHorizProj_flip2 p]
  · unfold stiefelD2; rw [hR, stiefelHorizProj_neg, ← stiefelHorizProj_flip2 p]

/-- Cauchy-Schwarz inequality `(I(g))² ≤ I(1) · I(g²)` for any `SurfaceIntegralFunctional`. -/
lemma SurfaceIntegralFunctional.sq_eval_le_vol_mul_sq {Sigma : Type*}
    [TopologicalSpace Sigma] [CompactSpace Sigma]
    (I : SurfaceIntegralFunctional Sigma)
    (g : Sigma → ℝ) (hg : Continuous g) :
    (I.eval g hg) ^ 2 ≤
      I.eval (fun _ => (1 : ℝ)) (pcont_const 1) *
        I.eval (fun x => (g x) ^ 2) (pcont_sq hg) := by
  set V : ℝ := I.eval (fun _ => (1 : ℝ)) (pcont_const 1)
  have hV_nn : 0 ≤ V := I.nonneg_of_pointwise _ (pcont_const 1) (fun _ => zero_le_one)
  rcases eq_or_lt_of_le hV_nn with hV0 | hV_pos
  · -- When `V = 0`, `I.eval g hg = 0`:
    have hg0 : I.eval g hg = 0 := by
      by_contra hne
      let t : ℝ := -(I.eval (fun x => (g x) ^ 2) (pcont_sq hg) + 1) / (2 * I.eval g hg)
      have hc_quad : Continuous (fun x => (t + g x) ^ 2) :=
        pcont_sq (pcont_add (pcont_const t) hg)
      have hnn : 0 ≤ I.eval (fun x => (t + g x) ^ 2) hc_quad :=
        I.nonneg_of_pointwise _ hc_quad (fun x => sq_nonneg _)
      have hpt : ∀ x : Sigma, (t + g x) ^ 2 = (t ^ 2 + (g x) ^ 2) + (2 * t) * g x :=
        fun _ => by ring
      have hc1 := pcont_add (pcont_const (t ^ 2)) (pcont_sq hg)
      have hc2 := pcont_const_mul (2 * t) hg
      rw [I.eval_congr hc_quad (pcont_add hc1 hc2) hpt,
        I.map_add _ _ hc1 hc2 (hab := pcont_add hc1 hc2),
        I.map_add _ _ (pcont_const (t ^ 2)) (pcont_sq hg) (hab := hc1),
        I.eval_const (t ^ 2), I.map_const_mul (2 * t) g hg (hcf := hc2)] at hnn
      change 0 ≤ t ^ 2 * V + I.eval (fun x => (g x) ^ 2) (pcont_sq hg) +
        (2 * t) * I.eval g hg at hnn
      rw [← hV0] at hnn
      have hcalc : (2 * t) * I.eval g hg = -(I.eval (fun x => (g x) ^ 2) (pcont_sq hg) + 1) := by
        dsimp [t]; field_simp [hne]
      linarith
    rw [hg0, ← hV0]; norm_num
  · have hV_ne : V ≠ 0 := ne_of_gt hV_pos
    let c : ℝ := I.eval g hg / V
    have hc_sub : Continuous (fun x => (g x - c) ^ 2) :=
      pcont_sq (pcont_sub hg (pcont_const c))
    have hnn : 0 ≤ I.eval (fun x => (g x - c) ^ 2) hc_sub :=
      I.nonneg_of_pointwise _ hc_sub (fun _ => sq_nonneg _)
    have hpt : ∀ x : Sigma, (g x - c) ^ 2 = ((g x) ^ 2 + c ^ 2) - (2 * c) * g x :=
      fun _ => by ring
    have hc1 := pcont_add (pcont_sq hg) (pcont_const (c ^ 2))
    have hc2 := pcont_const_mul (2 * c) hg
    rw [I.eval_congr hc_sub (pcont_sub hc1 hc2) hpt,
      I.map_sub _ _ hc1 hc2 (hs := pcont_sub hc1 hc2),
      I.map_add _ _ (pcont_sq hg) (pcont_const (c ^ 2)) (hab := hc1),
      I.eval_const (c ^ 2), I.map_const_mul (2 * c) g hg (hcf := hc2)] at hnn
    change 0 ≤ I.eval (fun x => (g x) ^ 2) (pcont_sq hg) + c ^ 2 * V -
      (2 * c) * I.eval g hg at hnn
    have hmul := mul_le_mul_of_nonneg_left hnn (le_of_lt hV_pos)
    have hid : V * (I.eval (fun x => (g x) ^ 2) (pcont_sq hg) + c ^ 2 * V -
        (2 * c) * I.eval g hg) =
        V * I.eval (fun x => (g x) ^ 2) (pcont_sq hg) - (I.eval g hg) ^ 2 := by
      dsimp [c]; field_simp [hV_ne]; ring
    linarith

/-- Finite-sum linearity of any `SurfaceIntegralFunctional`. -/
lemma SurfaceIntegralFunctional.eval_finsetSum {Sigma ι : Type*}
    [TopologicalSpace Sigma] [CompactSpace Sigma]
    (I : SurfaceIntegralFunctional Sigma) (s : Finset ι)
    (h : ι → Sigma → ℝ) (hh : ∀ i : ι, Continuous (h i)) :
    I.eval (fun x => ∑ i ∈ s, h i x)
      (continuous_finsetSum s (fun i _ => hh i)) =
    ∑ i ∈ s, I.eval (h i) (hh i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have hc0 : Continuous (fun _ : Sigma => (0 : ℝ)) :=
        continuous_finsetSum Finset.empty (fun i _ => hh i)
      simp [I.eval_const 0 hc0]
  | @insert a s ha ih =>
      have hha : Continuous (h a) := hh a
      have hhs : Continuous (fun x => ∑ i ∈ s, h i x) :=
        continuous_finsetSum s (fun i _ => hh i)
      have hsum_c : Continuous (fun x => ∑ i ∈ insert a s, h i x) :=
        continuous_finsetSum (insert a s) (fun i _ => hh i)
      rw [I.eval_congr hsum_c (pcont_add hha hhs) (fun x => Finset.sum_insert ha),
        I.map_add _ _ hha hhs (hab := pcont_add hha hhs),
        ih, Finset.sum_insert ha]

/-- Monotonicity and `[0, 1]` range of `bell1DPrim`. -/
lemma bell1DPrim_bounds (u : ℝ) : 0 ≤ bell1DPrim u ∧ bell1DPrim u ≤ 1 := by
  by_cases h1 : u ≤ -1
  · unfold bell1DPrim; rw [ite_eq_left h1]; exact ⟨le_refl 0, zero_le_one⟩
  · rw [not_le] at h1
    by_cases h2 : 1 ≤ u
    · unfold bell1DPrim; rw [ite_eq_right (not_le.mpr h1), ite_eq_left h2]
      exact ⟨zero_le_one, le_refl 1⟩
    · rw [not_le] at h2
      have hv_neg1 : bell1DPrim (-1) = 0 := by
        unfold bell1DPrim; rw [ite_eq_left (le_refl _)]
      have hv_pos1 : bell1DPrim 1 = 1 := by
        unfold bell1DPrim; rw [ite_eq_right (by norm_num), ite_eq_left (le_refl _)]
      obtain ⟨c₁, _, hsl₁⟩ := exists_hasDerivAt_eq_slope bell1DPrim bell1D h1
        (fun x _ => (hasDerivAt_bell1DPrim x).continuousAt.continuousWithinAt)
        (fun x _ => hasDerivAt_bell1DPrim x)
      obtain ⟨c₂, _, hsl₂⟩ := exists_hasDerivAt_eq_slope bell1DPrim bell1D h2
        (fun x _ => (hasDerivAt_bell1DPrim x).continuousAt.continuousWithinAt)
        (fun x _ => hasDerivAt_bell1DPrim x)
      have hd₁ : bell1DPrim u - 0 = bell1D c₁ * (u - (-1)) := by
        have h := ((eq_div_iff (by linarith : u - (-1) ≠ 0)).mp hsl₁).symm
        rw [hv_neg1] at h; exact h
      have hd₂ : 1 - bell1DPrim u = bell1D c₂ * (1 - u) := by
        have h := ((eq_div_iff (by linarith : 1 - u ≠ 0)).mp hsl₂).symm
        rw [hv_pos1] at h; exact h
      have hnn₁ : 0 ≤ bell1D c₁ * (u - (-1)) := mul_nonneg (bell1D_nonneg c₁) (by linarith)
      have hnn₂ : 0 ≤ bell1D c₂ * (1 - u) := mul_nonneg (bell1D_nonneg c₂) (by linarith)
      exact ⟨by linarith, by linarith⟩

/-- Globally `C¹` smooth north-hemisphere first coordinate `smoothPlus0(t) ≥ 1 / 6`,
equal to `t + 1` for all `t ≥ -1 / 2`. -/
noncomputable def smoothPlus0 (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) + (t + 1 / 2) * bell1DPrim (6 * t + 4)

noncomputable def smoothPlus0Deriv (t : ℝ) : ℝ :=
  bell1DPrim (6 * t + 4) + (t + 1 / 2) * (6 * bell1D (6 * t + 4))

lemma hasDerivAt_smoothPlus0 (t : ℝ) :
    HasDerivAt smoothPlus0 (smoothPlus0Deriv t) t := by
  have hlin : HasDerivAt (fun s : ℝ => 6 * s + 4) 6 t :=
    (((hasDerivAt_id t).const_mul 6).add_const 4).congr_deriv (by ring)
  have hprim : HasDerivAt (bell1DPrim ∘ fun s : ℝ => 6 * s + 4)
      (bell1D (6 * t + 4) * 6) t :=
    (hasDerivAt_bell1DPrim (6 * t + 4)).comp t hlin
  have hprod : HasDerivAt (fun s : ℝ => (s + 1 / 2) * bell1DPrim (6 * s + 4))
      (1 * bell1DPrim (6 * t + 4) + (t + 1 / 2) * (bell1D (6 * t + 4) * 6)) t :=
    hasDerivAt_pt_mul ((hasDerivAt_id t).add_const (1 / 2 : ℝ)) hprim
  exact ((hasDerivAt_const t (1 / 2 : ℝ)).add hprod).congr_deriv
    (by unfold smoothPlus0Deriv; ring)

lemma continuous_smoothPlus0 : Continuous smoothPlus0 :=
  continuous_iff_continuousAt.mpr (fun t => (hasDerivAt_smoothPlus0 t).continuousAt)

lemma continuous_bell1DPrim : Continuous bell1DPrim :=
  continuous_iff_continuousAt.mpr (fun t => (hasDerivAt_bell1DPrim t).continuousAt)

lemma continuous_smoothPlus0Deriv : Continuous smoothPlus0Deriv :=
  pcont_add
    (continuous_bell1DPrim.comp (pcont_add (pcont_const_mul 6 continuous_id) (pcont_const 4)))
    (pcont_mul (pcont_add continuous_id (pcont_const (1 / 2)))
      (pcont_const_mul 6
        (continuous_bell1D.comp (pcont_add (pcont_const_mul 6 continuous_id) (pcont_const 4)))))

lemma smoothPlus0_ge (t : ℝ) : (1 / 6 : ℝ) ≤ smoothPlus0 t := by
  unfold smoothPlus0
  obtain ⟨hb0, hb1⟩ := bell1DPrim_bounds (6 * t + 4)
  by_cases h1 : t ≤ -(5 / 6 : ℝ)
  · have hle : 6 * t + 4 ≤ -1 := by linarith
    have hv0 : bell1DPrim (6 * t + 4) = 0 := by unfold bell1DPrim; rw [ite_eq_left hle]
    rw [hv0]; norm_num
  · rw [not_le] at h1
    by_cases h2 : 0 ≤ t + 1 / 2
    · have hnn : 0 ≤ (t + 1 / 2) * bell1DPrim (6 * t + 4) := mul_nonneg h2 hb0
      linarith
    · rw [not_le] at h2
      nlinarith

lemma smoothPlus0_eq_of_ge {t : ℝ} (ht : -(1 / 2 : ℝ) ≤ t) : smoothPlus0 t = t + 1 := by
  unfold smoothPlus0
  have hge : (1 : ℝ) ≤ 6 * t + 4 := by linarith
  have hv1 : bell1DPrim (6 * t + 4) = 1 := by
    unfold bell1DPrim; rw [ite_eq_right (by linarith), ite_eq_left hge]
  rw [hv1]; ring

/-- Globally `C¹` smooth south-hemisphere first coordinate `smoothMinus0(t) ≤ -1 / 6`,
equal to `t - 1` for all `t ≤ 1 / 2`. -/
noncomputable def smoothMinus0 (t : ℝ) : ℝ := -smoothPlus0 (-t)

noncomputable def smoothMinus0Deriv (t : ℝ) : ℝ := smoothPlus0Deriv (-t)

lemma hasDerivAt_smoothMinus0 (t : ℝ) :
    HasDerivAt smoothMinus0 (smoothMinus0Deriv t) t :=
  (((hasDerivAt_smoothPlus0 (-t)).comp t (hasDerivAt_id t).neg).neg).congr_deriv
    (by unfold smoothMinus0Deriv; ring)

lemma continuous_smoothMinus0Deriv : Continuous smoothMinus0Deriv :=
  continuous_smoothPlus0Deriv.comp continuous_neg

lemma smoothMinus0_le (t : ℝ) : smoothMinus0 t ≤ -(1 / 6 : ℝ) := by
  unfold smoothMinus0; linarith [smoothPlus0_ge (-t)]

lemma smoothMinus0_eq_of_le {t : ℝ} (ht : t ≤ (1 / 2 : ℝ)) : smoothMinus0 t = t - 1 := by
  unfold smoothMinus0
  rw [smoothPlus0_eq_of_ge (by linarith : -(1 / 2 : ℝ) ≤ -t)]; ring

/-- Bundled parametric `C¹` function on `ℝ^m × Sigma`: jointly continuous in `(y, ω)` together
with all partial derivatives in `y ∈ ℝ^m`. -/
structure ParamC1 (m : ℕ) (Sigma : Type*) [TopologicalSpace Sigma] where
  val : (Fin m → ℝ) × Sigma → ℝ
  grad : Fin m → (Fin m → ℝ) × Sigma → ℝ
  val_cont : Continuous val
  grad_cont : ∀ a, Continuous (grad a)
  part : ∀ ω : Sigma, HasContPartialsOn Set.univ
    (fun y => val (y, ω)) (fun y a => grad a (y, ω))

def ParamC1.const {m : ℕ} {Sigma : Type*} [TopologicalSpace Sigma] (c : ℝ) :
    ParamC1 m Sigma where
  val := fun _ => c
  grad := fun _ _ => 0
  val_cont := pcont_const c
  grad_cont := fun _ => pcont_const 0
  part := fun _ =>
    ⟨fun _ => continuousOn_const, fun _ _ _ => by simpa using hasDerivAt_const (0 : ℝ) c⟩

def ParamC1.coordY {m : ℕ} {Sigma : Type*} [TopologicalSpace Sigma] (i : Fin m) :
    ParamC1 m Sigma where
  val := fun q => q.1 i
  grad := fun a _ => if a = i then 1 else 0
  val_cont := (continuous_apply i).comp continuous_fst
  grad_cont := fun a => pcont_const (if a = i then 1 else 0)
  part := fun _ =>
    ⟨fun _ => continuousOn_const, fun y _ v => by
      have hd : HasDerivAt (fun t : ℝ => y i + t * v i) (v i) 0 :=
        ((hasDerivAt_const (0 : ℝ) (y i)).add ((hasDerivAt_id (0 : ℝ)).mul_const (v i))).congr_deriv
          (by ring)
      refine hd.congr_deriv ?_
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have h0 : ∑ a ∈ Finset.univ.erase i, (if a = i then (1 : ℝ) else 0) * v a = 0 :=
        Finset.sum_eq_zero (fun a ha => by simp [Finset.ne_of_mem_erase ha])
      rw [h0, add_zero]; simp⟩

def ParamC1.sigmaFn {m : ℕ} {Sigma : Type*} [TopologicalSpace Sigma]
    (φ : Sigma → ℝ) (hφ : Continuous φ) : ParamC1 m Sigma where
  val := fun q => φ q.2
  grad := fun _ _ => 0
  val_cont := hφ.comp continuous_snd
  grad_cont := fun _ => pcont_const 0
  part := fun ω =>
    ⟨fun _ => continuousOn_const, fun _ _ _ => by simpa using hasDerivAt_const (0 : ℝ) (φ ω)⟩

def ParamC1.add {m : ℕ} {Sigma : Type*} [TopologicalSpace Sigma]
    (P Q : ParamC1 m Sigma) : ParamC1 m Sigma where
  val := fun q => P.val q + Q.val q
  grad := fun a q => P.grad a q + Q.grad a q
  val_cont := pcont_add P.val_cont Q.val_cont
  grad_cont := fun a => pcont_add (P.grad_cont a) (Q.grad_cont a)
  part := fun ω =>
    ⟨fun a => ((P.part ω).grad_contOn a).add ((Q.part ω).grad_contOn a),
      fun y _ v => by
        refine (((P.part ω).hasDerivAt_line y trivial v).add
          ((Q.part ω).hasDerivAt_line y trivial v)).congr_deriv ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun _ _ => by ring)⟩

def ParamC1.sub {m : ℕ} {Sigma : Type*} [TopologicalSpace Sigma]
    (P Q : ParamC1 m Sigma) : ParamC1 m Sigma where
  val := fun q => P.val q - Q.val q
  grad := fun a q => P.grad a q - Q.grad a q
  val_cont := pcont_sub P.val_cont Q.val_cont
  grad_cont := fun a => pcont_sub (P.grad_cont a) (Q.grad_cont a)
  part := fun ω =>
    ⟨fun a => ((P.part ω).grad_contOn a).sub ((Q.part ω).grad_contOn a),
      fun y _ v => by
        refine (((P.part ω).hasDerivAt_line y trivial v).sub
          ((Q.part ω).hasDerivAt_line y trivial v)).congr_deriv ?_
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun _ _ => by ring)⟩

def ParamC1.mul {m : ℕ} {Sigma : Type*} [TopologicalSpace Sigma]
    (P Q : ParamC1 m Sigma) : ParamC1 m Sigma where
  val := fun q => P.val q * Q.val q
  grad := fun a q => P.grad a q * Q.val q + P.val q * Q.grad a q
  val_cont := pcont_mul P.val_cont Q.val_cont
  grad_cont := fun a =>
    pcont_add (pcont_mul (P.grad_cont a) Q.val_cont) (pcont_mul P.val_cont (Q.grad_cont a))
  part := fun ω =>
    ⟨fun a => (((P.grad_cont a).comp (continuous_id.prodMk continuous_const)).mul
        (Q.val_cont.comp (continuous_id.prodMk continuous_const))).add
        ((P.val_cont.comp (continuous_id.prodMk continuous_const)).mul
        ((Q.grad_cont a).comp (continuous_id.prodMk continuous_const))) |>.continuousOn,
      fun y _ v => by
        have hy0 : (fun k : Fin m => y k + (0 : ℝ) * v k) = y := by funext k; ring
        have hd := hasDerivAt_pt_mul
          ((P.part ω).hasDerivAt_line y trivial v)
          ((Q.part ω).hasDerivAt_line y trivial v)
        rw [hy0] at hd
        refine hd.congr_deriv ?_
        rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun _ _ => by ring)⟩

noncomputable def ParamC1.inv {m : ℕ} {Sigma : Type*} [TopologicalSpace Sigma]
    (P : ParamC1 m Sigma) (hne : ∀ q, P.val q ≠ 0) : ParamC1 m Sigma where
  val := fun q => (P.val q)⁻¹
  grad := fun a q => -(P.grad a q) / (P.val q) ^ 2
  val_cont := P.val_cont.inv₀ hne
  grad_cont := fun a => (P.grad_cont a).neg.div (pcont_sq P.val_cont) (fun q => pow_ne_zero 2 (hne q))
  part := fun ω =>
    ⟨fun a => (((P.grad_cont a).neg.div (pcont_sq P.val_cont)
        (fun q => pow_ne_zero 2 (hne q))).comp (continuous_id.prodMk continuous_const)).continuousOn,
      fun y _ v => by
        have hy0 : (fun k : Fin m => y k + (0 : ℝ) * v k) = y := by funext k; ring
        have hy_ne : P.val (fun k => y k + (0 : ℝ) * v k, ω) ≠ 0 := by
          rw [hy0]; exact hne (y, ω)
        have hd : HasDerivAt (fun t => (P.val (fun k => y k + t * v k, ω))⁻¹)
            (-(∑ k, P.grad k (y, ω) * v k) / (P.val (fun k => y k + (0 : ℝ) * v k, ω)) ^ 2) 0 :=
          HasDerivAt.inv ((P.part ω).hasDerivAt_line y trivial v) hy_ne
        rw [hy0] at hd
        refine hd.congr_deriv ?_
        simp_rw [div_eq_mul_inv, ← Finset.sum_neg_distrib]
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun _ _ => by ring)⟩

def ParamC1.finsetSum {m : ℕ} {Sigma ι : Type*} [TopologicalSpace Sigma]
    (s : Finset ι) (P : ι → ParamC1 m Sigma) : ParamC1 m Sigma where
  val := fun q => ∑ i ∈ s, (P i).val q
  grad := fun a q => ∑ i ∈ s, (P i).grad a q
  val_cont := continuous_finsetSum s (fun i _ => (P i).val_cont)
  grad_cont := fun a => continuous_finsetSum s (fun i _ => (P i).grad_cont a)
  part := fun ω =>
    ⟨fun a => (continuous_finsetSum s
        (fun i _ => ((P i).grad_cont a).comp (continuous_id.prodMk continuous_const))).continuousOn,
      fun y _ v => by
        have hs := phd_finsetSum s (fun i _ => ((P i).part ω).hasDerivAt_line y trivial v)
        refine hs.congr_deriv ?_
        simp_rw [Finset.sum_mul]
        exact Finset.sum_comm⟩

def ParamC1.compReal {m : ℕ} {Sigma : Type*} [TopologicalSpace Sigma]
    (P : ParamC1 m Sigma) {φ φ' : ℝ → ℝ}
    (hφ'c : Continuous φ') (hφ : ∀ t : ℝ, HasDerivAt φ (φ' t) t) :
    ParamC1 m Sigma where
  val := fun q => φ (P.val q)
  grad := fun a q => φ' (P.val q) * P.grad a q
  val_cont := (continuous_iff_continuousAt.mpr (fun t => (hφ t).continuousAt)).comp P.val_cont
  grad_cont := fun a => pcont_mul (hφ'c.comp P.val_cont) (P.grad_cont a)
  part := fun ω =>
    ⟨fun a => ((pcont_mul (hφ'c.comp P.val_cont) (P.grad_cont a)).comp
        (continuous_id.prodMk continuous_const)).continuousOn,
      fun y _ v => by
        have hy0 : (fun k : Fin m => y k + (0 : ℝ) * v k) = y := by funext k; ring
        have hφ0 : HasDerivAt φ (φ' (P.val (y, ω)))
            (P.val (fun k => y k + (0 : ℝ) * v k, ω)) := by
          rw [hy0]; exact hφ (P.val (y, ω))
        have hd : HasDerivAt (fun t => φ (P.val (fun k => y k + t * v k, ω)))
            (φ' (P.val (y, ω)) * (∑ k, P.grad k (y, ω) * v k)) 0 :=
          HasDerivAt.comp (0 : ℝ) hφ0 ((P.part ω).hasDerivAt_line y trivial v)
        refine hd.congr_deriv ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => by ring)⟩

def ParamC1.compAmbient {m n : ℕ} {Sigma : Type*} [TopologicalSpace Sigma]
    (Φ : Fin n → ParamC1 m Sigma)
    {F : (Fin n → ℝ) → ℝ} {dF : (Fin n → ℝ) → Fin n → ℝ}
    (hFc : Continuous F) (hdFc : ∀ b : Fin n, Continuous (fun z => dF z b))
    (hF : HasContPartialsOn Set.univ F dF) : ParamC1 m Sigma where
  val := fun q => F (fun b => (Φ b).val q)
  grad := fun a q => ∑ b : Fin n, dF (fun c => (Φ c).val q) b * (Φ b).grad a q
  val_cont := hFc.comp (continuous_pi (fun b => (Φ b).val_cont))
  grad_cont := fun a => continuous_finsetSum Finset.univ (fun b _ =>
    pcont_mul ((hdFc b).comp (continuous_pi (fun c => (Φ c).val_cont))) ((Φ b).grad_cont a))
  part := fun ω =>
    ⟨fun a => ((continuous_finsetSum Finset.univ (fun b _ =>
        pcont_mul ((hdFc b).comp (continuous_pi (fun c => (Φ c).val_cont)))
          ((Φ b).grad_cont a))).comp (continuous_id.prodMk continuous_const)).continuousOn,
      fun y _ v => by
        let γ : ℝ → Fin n → ℝ := fun t b => (Φ b).val (fun a => y a + t * v a, ω)
        have hγ0 : γ 0 = (fun b => (Φ b).val (y, ω)) := by
          funext b; dsimp [γ]; congr 1; congr 1; funext a; ring
        have hγ_d : ∀ b : Fin n, HasDerivAt (fun t => γ t b) (∑ a, (Φ b).grad a (y, ω) * v a) 0 :=
          fun b => ((Φ b).part ω).hasDerivAt_line y trivial v
        have hcurve := hF.hasDerivAt_curve (t₀ := 0) (γ := γ)
          (γ' := fun b => ∑ a, (Φ b).grad a (y, ω) * v a) isOpen_univ trivial hγ_d
        rw [hγ0] at hcurve
        refine hcurve.congr_deriv ?_
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun a _ => by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl (fun b _ => by ring))⟩

/-- Integrating a `ParamC1 m Sigma` over `I : SurfaceIntegralFunctional Sigma` yields a globally
`C¹` function on `ℝ^m`. -/
lemma ParamC1.integrate {m : ℕ} {Sigma : Type*}
    [TopologicalSpace Sigma] [CompactSpace Sigma]
    (I : SurfaceIntegralFunctional Sigma) (P : ParamC1 m Sigma) :
    Continuous (fun y : Fin m → ℝ =>
      I.eval (fun ω => P.val (y, ω))
        (P.val_cont.comp (continuous_const.prodMk continuous_id))) ∧
    HasContPartialsOn Set.univ
      (fun y : Fin m → ℝ =>
        I.eval (fun ω => P.val (y, ω))
          (P.val_cont.comp (continuous_const.prodMk continuous_id)))
      (fun (y : Fin m → ℝ) (a : Fin m) =>
        I.eval (fun ω => P.grad a (y, ω))
          ((P.grad_cont a).comp (continuous_const.prodMk continuous_id))) := by
  refine ⟨I.continuous_param P.val_cont,
    ⟨fun a => (I.continuous_param (P.grad_cont a)).continuousOn, fun y _ v => ?_⟩⟩
  let lineMap : ℝ × Sigma → (Fin m → ℝ) × Sigma :=
    fun q => (fun a => y a + q.1 * v a, q.2)
  have hline_c : Continuous lineMap :=
    (continuous_pi (fun a =>
      pcont_add (pcont_const (y a)) (pcont_mul continuous_fst (pcont_const (v a))))).prodMk
      continuous_snd
  let Ft : ℝ × Sigma → ℝ := fun q => P.val (lineMap q)
  let F't : ℝ × Sigma → ℝ := fun q => ∑ a : Fin m, P.grad a (lineMap q) * v a
  have hFt_c : Continuous Ft := P.val_cont.comp hline_c
  have hF't_c : Continuous F't :=
    continuous_finsetSum Finset.univ (fun a _ =>
      pcont_mul ((P.grad_cont a).comp hline_c) (pcont_const (v a)))
  have hderiv : ∀ (t : ℝ) (ω : Sigma), HasDerivAt (fun s => Ft (s, ω)) (F't (t, ω)) t := by
    intro t ω
    let yt : Fin m → ℝ := fun a => y a + t * v a
    let gsub : ℝ → ℝ := fun s => s - t
    have hgt : gsub t = 0 := sub_self t
    have hl0 : HasDerivAt (fun h : ℝ => P.val (fun a => yt a + h * v a, ω))
        (∑ a : Fin m, P.grad a (yt, ω) * v a) (gsub t) := by
      rw [hgt]; exact (P.part ω).hasDerivAt_line yt trivial v
    have hsub_d : HasDerivAt gsub 1 t :=
      ((hasDerivAt_id t).sub_const t).congr_deriv (by ring)
    have hcomp := HasDerivAt.comp t hl0 hsub_d
    have hfn : (fun h : ℝ => P.val (fun a => yt a + h * v a, ω)) ∘ gsub =
        (fun s : ℝ => Ft (s, ω)) := by
      funext s; dsimp [Function.comp, gsub, yt, Ft, lineMap]; congr 1; congr 1; funext a; ring
    rw [hfn] at hcomp
    exact hcomp.congr_deriv (by dsimp [F't, lineMap, yt]; ring)
  have hd0 := I.hasDerivAt_param hFt_c hF't_c hderiv 0
  have hfn_eq :
      (fun t : ℝ => I.eval (fun ω => Ft (t, ω))
        (hFt_c.comp (continuous_const.prodMk continuous_id))) =
      (fun t : ℝ => I.eval (fun ω => P.val (fun a => y a + t * v a, ω))
        (P.val_cont.comp (continuous_const.prodMk continuous_id))) := by
    funext t; exact I.eval_congr _ _ (fun _ => rfl)
  rw [hfn_eq] at hd0
  refine hd0.congr_deriv ?_
  have h0_eq :
      I.eval (fun ω => F't (0, ω)) (hF't_c.comp (continuous_const.prodMk continuous_id)) =
      I.eval (fun ω => ∑ a : Fin m, v a * P.grad a (y, ω))
        (continuous_finsetSum Finset.univ (fun a _ =>
          pcont_const_mul (v a) ((P.grad_cont a).comp (continuous_const.prodMk continuous_id)))) :=
    I.eval_congr _ _ (fun ω => by
      dsimp [F't, lineMap]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      have hy0 : (fun b => y b + (0 : ℝ) * v b) = y := by funext b; ring
      rw [hy0]; ring)
  rw [h0_eq,
    I.eval_finsetSum Finset.univ (fun a ω => v a * P.grad a (y, ω))
      (fun a => pcont_const_mul (v a)
        ((P.grad_cont a).comp (continuous_const.prodMk continuous_id)))]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [I.map_const_mul (v a) (fun ω => P.grad a (y, ω))
    ((P.grad_cont a).comp (continuous_const.prodMk continuous_id))
    (hcf := pcont_const_mul (v a)
      ((P.grad_cont a).comp (continuous_const.prodMk continuous_id)))]
  ring

/-- Orthogonal plane rotation in `ℝ^d` spanned by orthonormal vectors `(e, v)` (`e ⊥ v`). -/
noncomputable def planeRot {d : ℕ} (e v : Fin d → ℝ) (t : ℝ) (i j : Fin d) : ℝ :=
  (if i = j then (1 : ℝ) else 0) +
    (Real.cos t - 1) * (e i * e j + v i * v j) +
    Real.sin t * (v i * e j - e i * v j)

lemma matVecMul_planeRot {d : ℕ} (e v : Fin d → ℝ) (t : ℝ) (w : Fin d → ℝ) (i : Fin d) :
    matVecMul (planeRot e v t) w i =
      w i + ((Real.cos t - 1) * vecDot e w - Real.sin t * vecDot v w) * e i +
        (Real.sin t * vecDot e w + (Real.cos t - 1) * vecDot v w) * v i := by
  unfold matVecMul planeRot vecDot
  have hp : ∀ j : Fin d,
      ((if i = j then (1 : ℝ) else 0) +
        (Real.cos t - 1) * (e i * e j + v i * v j) +
        Real.sin t * (v i * e j - e i * v j)) * w j =
      (if i = j then w j else 0) +
        ((Real.cos t - 1) * e i) * (e j * w j) -
        (Real.sin t * e i) * (v j * w j) +
        (Real.sin t * v i) * (e j * w j) +
        ((Real.cos t - 1) * v i) * (v j * w j) := by
    intro j; by_cases hij : i = j <;> simp [hij] <;> ring
  simp only [hp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hite : (∑ j : Fin d, if i = j then w j else 0) = w i := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have h0 : ∑ j ∈ Finset.univ.erase i, (if i = j then w j else 0) = 0 :=
      Finset.sum_eq_zero (fun j hj => by simp [Ne.symm (Finset.ne_of_mem_erase hj)])
    rw [h0, add_zero]; simp
  rw [hite]; ring

lemma isOrthogonalMatrix_planeRot {d : ℕ} {e v : Fin d → ℝ}
    (he : vecNormSq e = 1) (hv : vecNormSq v = 1) (hev : vecDot e v = 0) (t : ℝ) :
    IsOrthogonalMatrix (planeRot e v t) := by
  intro w
  let a := (Real.cos t - 1) * vecDot e w - Real.sin t * vecDot v w
  let b := Real.sin t * vecDot e w + (Real.cos t - 1) * vecDot v w
  have hp : ∀ i : Fin d,
      (matVecMul (planeRot e v t) w i) ^ 2 =
        (w i) ^ 2 + 2 * a * (e i * w i) + 2 * b * (v i * w i) +
          a ^ 2 * (e i) ^ 2 + b ^ 2 * (v i) ^ 2 + (2 * a * b) * (e i * v i) := by
    intro i; rw [matVecMul_planeRot]; dsimp [a, b]; ring
  unfold vecNormSq
  simp_rw [hp, Finset.sum_add_distrib, ← Finset.mul_sum]
  change (∑ i : Fin d, (w i) ^ 2) + 2 * a * vecDot e w + 2 * b * vecDot v w +
      a ^ 2 * vecNormSq e + b ^ 2 * vecNormSq v + (2 * a * b) * vecDot e v =
    ∑ i : Fin d, (w i) ^ 2
  rw [he, hv, hev]
  have hid :
      2 * a * vecDot e w + 2 * b * vecDot v w + a ^ 2 * 1 + b ^ 2 * 1 + (2 * a * b) * 0 =
        ((Real.cos t) ^ 2 + (Real.sin t) ^ 2 - 1) * ((vecDot e w) ^ 2 + (vecDot v w) ^ 2) := by
    dsimp [a, b]; ring
  have hcs : (Real.cos t) ^ 2 + (Real.sin t) ^ 2 - 1 = 0 := by
    linarith [Real.cos_sq_add_sin_sq t]
  rw [hcs, zero_mul] at hid
  linarith

/-- **Singularity-Free Smooth Fiber-Mean Extension & Tangential Gradient Bound**:
Given `C¹` `(F, dF)` on an open neighborhood `U ⊇ Set.range (fkmStiefelEmbed k)` (`k ≥ 1`),
the fiber average `(1 / vol(S^k)) ∫_{e₂ ∈ S^k ∩ e₁^⊥} F(e₁, e₂) dσ_k(e₂)` admits a globally `C¹`
ambient extension `(ν, dν)` on `ℝ^{k+2}` satisfying mean/linear-moment Fubini, antipodal oddness
transfer, `L²` Pythagoras, and the sharp base-sphere gradient inequality
`vol(S^k) ∫_{S^{k+1}} |∇^{S^{k+1}} ν|² ≤ ∫_{V_2} ((∂_s F)² + |D_1 F|²)`. -/
theorem stiefelFiberMean_extension {k : ℕ} (_hk : 1 ≤ k)
    {U : Set (Fin (2 * k + 4) → ℝ)} (hU : IsOpen U)
    (hsub : ∀ p : StiefelV2 k, fkmStiefelEmbed k p ∈ U)
    {F : (Fin (2 * k + 4) → ℝ) → ℝ} {dF : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ}
    (hF : HasContPartialsOn U F dF) :
    let f : StiefelV2 k → ℝ := fun p => F (fkmStiefelEmbed k p)
    let hfc : Continuous f :=
      (hF.continuousOn_of_isOpen hU).comp_continuous (continuous_fkmStiefelEmbed k) hsub
    let volSk : ℝ := (anySphereIntegral k).eval (fun _ => (1 : ℝ)) (pcont_const 1)
    ∃ (ν : (Fin (k + 2) → ℝ) → ℝ) (dν : (Fin (k + 2) → ℝ) → Fin (k + 2) → ℝ)
      (hν_c : Continuous ν) (hν_part : HasContPartialsOn Set.univ ν dν),
      (∀ e : UnitSphere (k + 1), ν e.1 = (1 / volSk) * stiefelFiberEval k f hfc e) ∧
      volSk * (sphereRiemannianIntegral k).eval (fun e => ν e.1)
          (hν_c.comp (continuous_unitSphere_val (k + 1))) =
        (stiefelV2Integral k).eval f hfc ∧
      (∀ i : Fin (k + 2),
        volSk * (sphereRiemannianIntegral k).eval (fun e => e.1 i * ν e.1)
            (pcont_mul (continuous_unitSphere_coord (k + 1) i)
              (hν_c.comp (continuous_unitSphere_val (k + 1)))) =
          (stiefelV2Integral k).eval (fun p => p.1.1 i * f p)
            (pcont_mul ((continuous_apply i).comp
              ((continuous_subtype_val : Continuous (fun p : StiefelV2 k => p.1)).fst)) hfc)) ∧
      ((∀ p : StiefelV2 k, f (stiefelFlip1 p) = -f p) →
        ∀ e : UnitSphere (k + 1), ν (unitSphereAntipode e).1 = -ν e.1) ∧
      (stiefelV2Integral k).eval (fun p => (f p) ^ 2) (pcont_sq hfc) =
        volSk * (sphereRiemannianIntegral k).eval (fun e => (ν e.1) ^ 2)
            (pcont_sq (hν_c.comp (continuous_unitSphere_val (k + 1)))) +
          (stiefelV2Integral k).eval (fun p => (f p - ν p.1.1) ^ 2)
            (pcont_sq (pcont_sub hfc
              (hν_c.comp ((continuous_subtype_val : Continuous (fun p : StiefelV2 k => p.1)).fst)))) ∧
      volSk * (sphereRiemannianIntegral k).eval (fun e => unitSphereGradNormSq dν e.1)
          (continuous_unitSphereGradNormSq (U := Set.univ) (fun _ => trivial) hν_part) ≤
        (stiefelV2Integral k).eval
          (fun p => (stiefelRotGrad dF p) ^ 2 + vecNormSq (stiefelD1 dF p))
          (pcont_add (pcont_sq (continuous_stiefelRotGrad hsub hF))
            (continuous_finsetSum Finset.univ
              (fun i _ => pcont_sq (continuous_stiefelD1_coord hsub hF i)))) := by
  intro f hfc volSk
  have hvol_pos : 0 < volSk := anySphereIntegral_vol_pos k
  have hvol_ne : volSk ≠ 0 := ne_of_gt hvol_pos
  obtain ⟨F_cut, dF_cut, hFc_cut, hdFc_cut, hpart_cut, hon_stiefel, _⟩ :=
    exists_stiefel_cutoff_extension hU hsub hF
  -- Build the two globally `C¹` chart integrands `P_plus, P_minus : ParamC1 (k + 2) (UnitSphere k)`:
  let z0 : Fin (k + 2) → ParamC1 (k + 2) (UnitSphere k) := fun i =>
    ParamC1.sigmaFn (fun ω : UnitSphere k => embedZeroHead ω.1 i)
      ((continuous_apply i).comp ((continuous_embedZeroHead (k + 1)).comp (continuous_unitSphere_val k)))
  let wPlus : Fin (k + 2) → ParamC1 (k + 2) (UnitSphere k) := fun i =>
    if i = 0 then
      (ParamC1.coordY 0).compReal continuous_smoothPlus0Deriv hasDerivAt_smoothPlus0
    else ParamC1.coordY i
  let wMinus : Fin (k + 2) → ParamC1 (k + 2) (UnitSphere k) := fun i =>
    if i = 0 then
      (ParamC1.coordY 0).compReal continuous_smoothMinus0Deriv hasDerivAt_smoothMinus0
    else ParamC1.coordY i
  let wPlusNormSq : ParamC1 (k + 2) (UnitSphere k) :=
    ParamC1.finsetSum Finset.univ (fun j => ParamC1.mul (wPlus j) (wPlus j))
  let wMinusNormSq : ParamC1 (k + 2) (UnitSphere k) :=
    ParamC1.finsetSum Finset.univ (fun j => ParamC1.mul (wMinus j) (wMinus j))
  have hwPlus_ne : ∀ q : (Fin (k + 2) → ℝ) × UnitSphere k, wPlusNormSq.val q ≠ 0 := by
    intro q
    have h0 : (1 / 36 : ℝ) ≤ ((wPlus 0).val q) ^ 2 := by
      dsimp [wPlus, ParamC1.compReal, ParamC1.coordY]
      have hge := smoothPlus0_ge (q.1 0)
      nlinarith
    have hle := Finset.single_le_sum (f := fun j : Fin (k + 2) => ((wPlus j).val q) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ (0 : Fin (k + 2)))
    have hsum : wPlusNormSq.val q = ∑ j : Fin (k + 2), ((wPlus j).val q) ^ 2 := by
      dsimp [wPlusNormSq, ParamC1.finsetSum, ParamC1.mul]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    linarith
  have hwMinus_ne : ∀ q : (Fin (k + 2) → ℝ) × UnitSphere k, wMinusNormSq.val q ≠ 0 := by
    intro q
    have h0 : (1 / 36 : ℝ) ≤ ((wMinus 0).val q) ^ 2 := by
      dsimp [wMinus, ParamC1.compReal, ParamC1.coordY]
      have hle0 := smoothMinus0_le (q.1 0)
      nlinarith
    have hle := Finset.single_le_sum (f := fun j : Fin (k + 2) => ((wMinus j).val q) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ (0 : Fin (k + 2)))
    have hsum : wMinusNormSq.val q = ∑ j : Fin (k + 2), ((wMinus j).val q) ^ 2 := by
      dsimp [wMinusNormSq, ParamC1.finsetSum, ParamC1.mul]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    linarith
  let coeffPlus : ParamC1 (k + 2) (UnitSphere k) :=
    ParamC1.mul (ParamC1.mul (ParamC1.const 2) (ParamC1.inv wPlusNormSq hwPlus_ne))
      (ParamC1.finsetSum Finset.univ (fun j => ParamC1.mul (wPlus j) (z0 j)))
  let coeffMinus : ParamC1 (k + 2) (UnitSphere k) :=
    ParamC1.mul (ParamC1.mul (ParamC1.const 2) (ParamC1.inv wMinusNormSq hwMinus_ne))
      (ParamC1.finsetSum Finset.univ (fun j => ParamC1.mul (wMinus j) (z0 j)))
  let e2Plus : Fin (k + 2) → ParamC1 (k + 2) (UnitSphere k) := fun i =>
    ParamC1.sub (z0 i) (ParamC1.mul coeffPlus (wPlus i))
  let e2Minus : Fin (k + 2) → ParamC1 (k + 2) (UnitSphere k) := fun i =>
    ParamC1.sub (z0 i) (ParamC1.mul coeffMinus (wMinus i))
  let ΦPlus : Fin (2 * k + 4) → ParamC1 (k + 2) (UnitSphere k) := fun a =>
    if h : a.1 < k + 2 then ParamC1.coordY ⟨a.1, h⟩ else e2Plus ⟨a.1 - (k + 2), by omega⟩
  let ΦMinus : Fin (2 * k + 4) → ParamC1 (k + 2) (UnitSphere k) := fun a =>
    if h : a.1 < k + 2 then ParamC1.coordY ⟨a.1, h⟩ else e2Minus ⟨a.1 - (k + 2), by omega⟩
  let PPlus : ParamC1 (k + 2) (UnitSphere k) :=
    ParamC1.compAmbient ΦPlus hFc_cut hdFc_cut hpart_cut
  let PMinus : ParamC1 (k + 2) (UnitSphere k) :=
    ParamC1.compAmbient ΦMinus hFc_cut hdFc_cut hpart_cut
  obtain ⟨hIPlus_c, hIPlus_part⟩ := PPlus.integrate (anySphereIntegral k)
  obtain ⟨hIMinus_c, hIMinus_part⟩ := PMinus.integrate (anySphereIntegral k)
  -- Smooth partition of unity `χ_+(y) = bell1DPrim (2 * y 0)` and `χ_-(y) = 1 - χ_+(y)`:
  let χPlus : (Fin (k + 2) → ℝ) → ℝ := fun y => bell1DPrim (2 * y 0)
  let dχPlus : (Fin (k + 2) → ℝ) → Fin (k + 2) → ℝ :=
    fun y a => if a = 0 then 2 * bell1D (2 * y 0) else 0
  have hχPlus_c : Continuous χPlus :=
    continuous_bell1DPrim.comp (pcont_const_mul 2 (continuous_apply 0))
  have hχPlus_part : HasContPartialsOn Set.univ χPlus dχPlus := by
    refine ⟨fun a => ?_, fun y _ v => ?_⟩
    · dsimp [dχPlus]; by_cases ha0 : a = 0
      · subst ha0; simp only [↓reduceIte]
        exact (pcont_const_mul 2
          (continuous_bell1D.comp (pcont_const_mul 2 (continuous_apply 0)))).continuousOn
      · simp only [ha0, ↓reduceIte]; exact continuousOn_const
    · have hl : HasDerivAt (fun t : ℝ => 2 * (y 0 + t * v 0)) (2 * v 0) 0 :=
        (((hasDerivAt_const (0 : ℝ) (y 0)).add
          ((hasDerivAt_id (0 : ℝ)).mul_const (v 0))).const_mul 2).congr_deriv (by ring)
      have hc := (hasDerivAt_bell1DPrim (2 * (y 0 + 0 * v 0))).comp (0 : ℝ) hl
      have hy0 : 2 * (y 0 + 0 * v 0) = 2 * y 0 := by ring
      rw [hy0] at hc
      refine hc.congr_deriv ?_
      dsimp [dχPlus]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (k + 2)))]
      have h0 : ∑ a ∈ Finset.univ.erase (0 : Fin (k + 2)),
          (if a = 0 then 2 * bell1D (2 * y 0) else 0) * v a = 0 :=
        Finset.sum_eq_zero (fun a ha => by
          have hne : a ≠ (0 : Fin (k + 2)) := Finset.ne_of_mem_erase ha
          split_ifs with ha0
          · exact absurd ha0 hne
          · ring)
      rw [h0, add_zero]
      split_ifs with h00
      · ring
      · exact absurd rfl h00
  let νPlus : (Fin (k + 2) → ℝ) → ℝ := fun y =>
    (1 / volSk) * (anySphereIntegral k).eval (fun ω => PPlus.val (y, ω))
      (PPlus.val_cont.comp (continuous_const.prodMk continuous_id))
  let dνPlus : (Fin (k + 2) → ℝ) → Fin (k + 2) → ℝ := fun y a =>
    (1 / volSk) * (anySphereIntegral k).eval (fun ω => PPlus.grad a (y, ω))
      ((PPlus.grad_cont a).comp (continuous_const.prodMk continuous_id))
  let νMinus : (Fin (k + 2) → ℝ) → ℝ := fun y =>
    (1 / volSk) * (anySphereIntegral k).eval (fun ω => PMinus.val (y, ω))
      (PMinus.val_cont.comp (continuous_const.prodMk continuous_id))
  let dνMinus : (Fin (k + 2) → ℝ) → Fin (k + 2) → ℝ := fun y a =>
    (1 / volSk) * (anySphereIntegral k).eval (fun ω => PMinus.grad a (y, ω))
      ((PMinus.grad_cont a).comp (continuous_const.prodMk continuous_id))
  have hνPlus_c : Continuous νPlus := pcont_const_mul (1 / volSk) hIPlus_c
  have hνMinus_c : Continuous νMinus := pcont_const_mul (1 / volSk) hIMinus_c
  have hνPlus_part : HasContPartialsOn Set.univ νPlus dνPlus := hIPlus_part.const_mul (1 / volSk)
  have hνMinus_part : HasContPartialsOn Set.univ νMinus dνMinus := hIMinus_part.const_mul (1 / volSk)
  let ν : (Fin (k + 2) → ℝ) → ℝ := fun y =>
    χPlus y * νPlus y + (1 - χPlus y) * νMinus y
  let dν : (Fin (k + 2) → ℝ) → Fin (k + 2) → ℝ := fun y a =>
    (dχPlus y a * νPlus y + χPlus y * dνPlus y a) +
      ((-dχPlus y a) * νMinus y + (1 - χPlus y) * dνMinus y a)
  have hν_c : Continuous ν :=
    pcont_add (pcont_mul hχPlus_c hνPlus_c)
      (pcont_mul (pcont_sub (pcont_const 1) hχPlus_c) hνMinus_c)
  have hν_part : HasContPartialsOn Set.univ ν dν := by
    refine ⟨fun a => ?_, fun y _ v => ?_⟩
    · exact (((hχPlus_part.grad_contOn a).mul hνPlus_c.continuousOn).add
        (hχPlus_c.continuousOn.mul (hνPlus_part.grad_contOn a))).add
        ((((hχPlus_part.grad_contOn a).neg).mul hνMinus_c.continuousOn).add
          (((continuousOn_const.sub hχPlus_c.continuousOn)).mul (hνMinus_part.grad_contOn a)))
    · have hy0 : (fun k_1 : Fin (k + 2) => y k_1 + (0 : ℝ) * v k_1) = y := by
        funext k_1; ring
      have h1 := hasDerivAt_pt_mul (hχPlus_part.hasDerivAt_line y trivial v)
        (hνPlus_part.hasDerivAt_line y trivial v)
      rw [hy0] at h1
      have h1m : HasDerivAt (fun t => 1 - χPlus (fun a => y a + t * v a))
          (-(∑ a, dχPlus y a * v a)) 0 :=
        ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
          (hχPlus_part.hasDerivAt_line y trivial v)).congr_deriv (by ring)
      have h2 := hasDerivAt_pt_mul h1m (hνMinus_part.hasDerivAt_line y trivial v)
      rw [hy0] at h2
      refine (h1.add h2).congr_deriv ?_
      dsimp [dν]
      simp only [← Finset.sum_neg_distrib, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
  -- 1. Pointwise identity `ν e.1 = (1 / volSk) * stiefelFiberEval k f hfc e` on `UnitSphere (k + 1)`:
  have hflip0_z0 : ∀ ω : UnitSphere k,
      matVecMul (flip0Mat (k + 2)) (embedZeroHead ω.1) = embedZeroHead ω.1 := by
    intro ω; funext i
    rw [matVecMul_flip0Mat]
    refine Fin.cases ?_ (fun j => ?_) i
    · have hz0 : embedZeroHead ω.1 (0 : Fin (k + 2)) = 0 := rfl
      change (if (0 : Fin (k + 2)).1 = 0 then -(embedZeroHead ω.1 0) else embedZeroHead ω.1 0) =
        embedZeroHead ω.1 0
      rw [hz0]; split_ifs <;> norm_num
    · have hne : (j.succ : Fin (k + 2)).1 ≠ 0 := Nat.succ_ne_zero j.1
      change (if (j.succ : Fin (k + 2)).1 = 0 then -(embedZeroHead ω.1 j.succ)
        else embedZeroHead ω.1 j.succ) = embedZeroHead ω.1 j.succ
      split_ifs with h0
      · exact absurd h0 hne
      · rfl
  have hν_eval : ∀ e : UnitSphere (k + 1),
      ν e.1 = (1 / volSk) * stiefelFiberEval k f hfc e := by
    intro e
    have h1 : χPlus e.1 * νPlus e.1 =
        χPlus e.1 * ((1 / volSk) * stiefelFiberEval k f hfc e) := by
      rcases lt_or_ge (e.1 0) (-(1 / 2 : ℝ)) with hlt | hge
      · have h0 : χPlus e.1 = 0 := by
          dsimp [χPlus]; unfold bell1DPrim; rw [ite_eq_left (by linarith)]
        rw [h0, zero_mul, zero_mul]
      · congr 1; dsimp [νPlus]; congr 1
        rw [stiefelFiberEval_eq_of_orth k f hfc e
          (isOrthogonalMatrix_householderPlus e.1) (householderPlus_col0 e.2 (by linarith : (-1 / 2 : ℝ) ≤ e.1 0))]
        refine (anySphereIntegral k).eval_congr _ _ (fun ω => ?_)
        let p := orthFrameStiefel (householderPlus e.1) (isOrthogonalMatrix_householderPlus e.1) ω
        have hw_eq : (fun j : Fin (k + 2) => (wPlus j).val (e.1, ω)) = houseVecPlus e.1 := by
          funext j; dsimp [wPlus, houseVecPlus, ParamC1.compReal, ParamC1.coordY]
          by_cases hj0 : j = 0
          · subst hj0; simp only [↓reduceIte]
            rw [smoothPlus0_eq_of_ge hge, max_eq_right (by linarith)]
          · simp [hj0]
        have he2_eq : (fun i : Fin (k + 2) => (e2Plus i).val (e.1, ω)) =
            matVecMul (householderPlus e.1) (embedZeroHead ω.1) := by
          funext i
          unfold householderPlus
          rw [matVecMul_mul, hflip0_z0 ω, matVecMul_householderRefl]
          dsimp [e2Plus, coeffPlus, wPlusNormSq, z0, ParamC1.sub, ParamC1.mul,
            ParamC1.inv, ParamC1.const, ParamC1.finsetSum, ParamC1.sigmaFn]
          have hns : (∑ x : Fin (k + 2), (wPlus x).val (e.1, ω) * (wPlus x).val (e.1, ω)) =
              vecNormSq (houseVecPlus e.1) := by
            rw [← hw_eq]; unfold vecNormSq
            exact Finset.sum_congr rfl (fun _ _ => by ring)
          have hdt : (∑ x : Fin (k + 2), (wPlus x).val (e.1, ω) * embedZeroHead ω.1 x) =
              vecDot (houseVecPlus e.1) (embedZeroHead ω.1) := by
            rw [← hw_eq]; rfl
          have hwi : (wPlus i).val (e.1, ω) = houseVecPlus e.1 i := congrFun hw_eq i
          rw [hns, hdt, hwi]; ring
        have hΦ_eq : (fun a : Fin (2 * k + 4) => (ΦPlus a).val (e.1, ω)) =
            fkmStiefelEmbed k p := by
          funext a
          dsimp [ΦPlus, fkmStiefelEmbed, fkmJoin, p, orthFrameStiefel]
          by_cases ha : a.1 < k + 2
          · simp only [ha, ↓reduceDIte, ParamC1.coordY]
            rw [householderPlus_col0 e.2 (by linarith : (-1 / 2 : ℝ) ≤ e.1 0)]
          · simp only [ha, ↓reduceDIte]
            exact congrFun he2_eq ⟨a.1 - (k + 2), by omega⟩
        dsimp [PPlus, ParamC1.compAmbient, f]
        rw [hΦ_eq, (hon_stiefel p).1]
    have h2 : (1 - χPlus e.1) * νMinus e.1 =
        (1 - χPlus e.1) * ((1 / volSk) * stiefelFiberEval k f hfc e) := by
      rcases lt_or_ge (1 / 2 : ℝ) (e.1 0) with hgt | hle
      · have h1_chi : χPlus e.1 = 1 := by
          dsimp [χPlus]; unfold bell1DPrim
          rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]
        rw [h1_chi, sub_self, zero_mul, zero_mul]
      · congr 1; dsimp [νMinus]; congr 1
        rw [stiefelFiberEval_eq_of_orth k f hfc e
          (isOrthogonalMatrix_householderMinus e.1) (householderMinus_col0 e.2 hle)]
        refine (anySphereIntegral k).eval_congr _ _ (fun ω => ?_)
        let p := orthFrameStiefel (householderMinus e.1) (isOrthogonalMatrix_householderMinus e.1) ω
        have hw_eq : (fun j : Fin (k + 2) => (wMinus j).val (e.1, ω)) = houseVecMinus e.1 := by
          funext j; dsimp [wMinus, houseVecMinus, ParamC1.compReal, ParamC1.coordY]
          by_cases hj0 : j = 0
          · subst hj0; simp only [↓reduceIte]
            rw [smoothMinus0_eq_of_le hle, min_eq_right (by linarith)]
          · simp [hj0]
        have he2_eq : (fun i : Fin (k + 2) => (e2Minus i).val (e.1, ω)) =
            matVecMul (householderMinus e.1) (embedZeroHead ω.1) := by
          funext i
          unfold householderMinus
          rw [matVecMul_householderRefl]
          dsimp [e2Minus, coeffMinus, wMinusNormSq, z0, ParamC1.sub, ParamC1.mul,
            ParamC1.inv, ParamC1.const, ParamC1.finsetSum, ParamC1.sigmaFn]
          have hns : (∑ x : Fin (k + 2), (wMinus x).val (e.1, ω) * (wMinus x).val (e.1, ω)) =
              vecNormSq (houseVecMinus e.1) := by
            rw [← hw_eq]; unfold vecNormSq
            exact Finset.sum_congr rfl (fun _ _ => by ring)
          have hdt : (∑ x : Fin (k + 2), (wMinus x).val (e.1, ω) * embedZeroHead ω.1 x) =
              vecDot (houseVecMinus e.1) (embedZeroHead ω.1) := by
            rw [← hw_eq]; rfl
          have hwi : (wMinus i).val (e.1, ω) = houseVecMinus e.1 i := congrFun hw_eq i
          rw [hns, hdt, hwi]; ring
        have hΦ_eq : (fun a : Fin (2 * k + 4) => (ΦMinus a).val (e.1, ω)) =
            fkmStiefelEmbed k p := by
          funext a
          dsimp [ΦMinus, fkmStiefelEmbed, fkmJoin, p, orthFrameStiefel]
          by_cases ha : a.1 < k + 2
          · simp only [ha, ↓reduceDIte, ParamC1.coordY]
            rw [householderMinus_col0 e.2 hle]
          · simp only [ha, ↓reduceDIte]
            exact congrFun he2_eq ⟨a.1 - (k + 2), by omega⟩
        dsimp [PMinus, ParamC1.compAmbient, f]
        rw [hΦ_eq, (hon_stiefel p).1]
    dsimp [ν]; rw [h1, h2]; ring
  -- Helper: picking `R ∈ O(k + 2)` sending `stdBasisVec 0 ↦ e.1`:
  have hex_orth : ∀ e : UnitSphere (k + 1), ∃ R : Fin (k + 2) → Fin (k + 2) → ℝ,
      IsOrthogonalMatrix R ∧ matVecMul R (stdBasisVec 0) = e.1 := fun e => by
    rcases le_or_gt (e.1 0) 0 with he0 | he0
    · exact ⟨householderMinus e.1, isOrthogonalMatrix_householderMinus e.1,
        householderMinus_col0 e.2 (by linarith)⟩
    · exact ⟨householderPlus e.1, isOrthogonalMatrix_householderPlus e.1,
        householderPlus_col0 e.2 (by linarith)⟩
  -- 2. Mean Fubini:
  have hν_int :
      volSk * (sphereRiemannianIntegral k).eval (fun e => ν e.1)
          (hν_c.comp (continuous_unitSphere_val (k + 1))) =
        (stiefelV2Integral k).eval f hfc := by
    have hfib_c := continuous_stiefelFiberEval k f hfc
    rw [(sphereRiemannianIntegral k).eval_congr _ (pcont_const_mul (1 / volSk) hfib_c) hν_eval,
      (sphereRiemannianIntegral k).map_const_mul (1 / volSk) _ hfib_c
        (hcf := pcont_const_mul (1 / volSk) hfib_c)]
    change volSk * ((1 / volSk) * (stiefelV2Integral k).eval f hfc) =
      (stiefelV2Integral k).eval f hfc
    field_simp [hvol_ne]
  -- 3. First-harmonic Fubini:
  have hν_lin : ∀ i : Fin (k + 2),
      volSk * (sphereRiemannianIntegral k).eval (fun e => e.1 i * ν e.1)
          (pcont_mul (continuous_unitSphere_coord (k + 1) i)
            (hν_c.comp (continuous_unitSphere_val (k + 1)))) =
        (stiefelV2Integral k).eval (fun p => p.1.1 i * f p)
          (pcont_mul ((continuous_apply i).comp
            ((continuous_subtype_val : Continuous (fun p : StiefelV2 k => p.1)).fst)) hfc) := by
    intro i
    let fi : StiefelV2 k → ℝ := fun p => p.1.1 i * f p
    have hfi_c : Continuous fi :=
      pcont_mul ((continuous_apply i).comp
        ((continuous_subtype_val : Continuous (fun p : StiefelV2 k => p.1)).fst)) hfc
    have hfib_eq : ∀ e : UnitSphere (k + 1),
        e.1 i * ν e.1 = (1 / volSk) * stiefelFiberEval k fi hfi_c e := by
      intro e
      obtain ⟨R, hR, hR0⟩ := hex_orth e
      rw [hν_eval e, stiefelFiberEval_eq_of_orth k f hfc e hR hR0,
        stiefelFiberEval_eq_of_orth k fi hfi_c e hR hR0]
      have hpull :
          (anySphereIntegral k).eval (fun ω => fi (orthFrameStiefel R hR ω))
            (hfi_c.comp (Continuous.subtype_mk
              (continuous_const.prodMk ((continuous_matVecMul R).comp
                ((continuous_embedZeroHead (k + 1)).comp (continuous_unitSphere_val k)))) _)) =
          e.1 i * (anySphereIntegral k).eval (fun ω => f (orthFrameStiefel R hR ω))
            (hfc.comp (Continuous.subtype_mk
              (continuous_const.prodMk ((continuous_matVecMul R).comp
                ((continuous_embedZeroHead (k + 1)).comp (continuous_unitSphere_val k)))) _)) := by
        have hc0 : Continuous (fun ω : UnitSphere k => f (orthFrameStiefel R hR ω)) :=
          hfc.comp (Continuous.subtype_mk
            (continuous_const.prodMk ((continuous_matVecMul R).comp
              ((continuous_embedZeroHead (k + 1)).comp (continuous_unitSphere_val k)))) _)
        rw [(anySphereIntegral k).eval_congr _ (pcont_const_mul (e.1 i) hc0)
          (fun ω => by have hp1 : (orthFrameStiefel R hR ω).1.1 = e.1 := hR0; dsimp [fi]; rw [hp1]),
          (anySphereIntegral k).map_const_mul (e.1 i) _ hc0 (hcf := pcont_const_mul (e.1 i) hc0)]
      rw [hpull]; ring
    have hfib_c := continuous_stiefelFiberEval k fi hfi_c
    rw [(sphereRiemannianIntegral k).eval_congr _ (pcont_const_mul (1 / volSk) hfib_c) hfib_eq,
      (sphereRiemannianIntegral k).map_const_mul (1 / volSk) _ hfib_c
        (hcf := pcont_const_mul (1 / volSk) hfib_c)]
    change volSk * ((1 / volSk) * (stiefelV2Integral k).eval fi hfi_c) =
      (stiefelV2Integral k).eval fi hfi_c
    field_simp [hvol_ne]
  -- 4. Antipodal oddness transfer under `stiefelFlip1`:
  have hν_odd :
      (∀ p : StiefelV2 k, f (stiefelFlip1 p) = -f p) →
        ∀ e : UnitSphere (k + 1), ν (unitSphereAntipode e).1 = -ν e.1 := by
    intro hflip e
    obtain ⟨R, hR, hR0⟩ := hex_orth e
    let R' : Fin (k + 2) → Fin (k + 2) → ℝ := matMul R (flip0Mat (k + 2))
    have hR' : IsOrthogonalMatrix R' :=
      isOrthogonalMatrix_matMul hR (isOrthogonalMatrix_flip0Mat (k + 2))
    have hR'0 : matVecMul R' (stdBasisVec 0) = (unitSphereAntipode e).1 := by
      dsimp [R']; rw [matVecMul_mul]
      have hf0 : matVecMul (flip0Mat (k + 2)) (stdBasisVec 0) =
          fun j => -(stdBasisVec (0 : Fin (k + 2)) j) := by
        funext j; rw [matVecMul_flip0Mat]
        refine Fin.cases ?_ (fun s => ?_) j
        · unfold stdBasisVec; simp
        · have hne : (s.succ).1 ≠ 0 := Nat.succ_ne_zero s.1
          have hne' : s.succ ≠ (0 : Fin (k + 2)) := Fin.succ_ne_zero s
          unfold stdBasisVec; simp [hne']
      rw [hf0]
      funext i; unfold matVecMul unitSphereAntipode; dsimp
      have hneg : (∑ j : Fin (k + 2), R i j * -(stdBasisVec (0 : Fin (k + 2)) j)) =
          -(matVecMul R (stdBasisVec 0) i) := by
        unfold matVecMul; simp_rw [mul_neg, Finset.sum_neg_distrib]
      rw [hneg, hR0]
    rw [hν_eval (unitSphereAntipode e), hν_eval e,
      stiefelFiberEval_eq_of_orth k f hfc (unitSphereAntipode e) hR' hR'0,
      stiefelFiberEval_eq_of_orth k f hfc e hR hR0]
    have hc0 : Continuous (fun ω : UnitSphere k => f (orthFrameStiefel R hR ω)) :=
      hfc.comp (Continuous.subtype_mk
        (continuous_const.prodMk ((continuous_matVecMul R).comp
          ((continuous_embedZeroHead (k + 1)).comp (continuous_unitSphere_val k)))) _)
    have hpt : ∀ ω : UnitSphere k,
        f (orthFrameStiefel R' hR' ω) = -f (orthFrameStiefel R hR ω) := by
      intro ω
      have hfr : orthFrameStiefel R' hR' ω = stiefelFlip1 (orthFrameStiefel R hR ω) := by
        apply Subtype.ext; ext i
        · change matVecMul R' (stdBasisVec 0) i = -(matVecMul R (stdBasisVec 0) i)
          rw [hR'0, hR0]; rfl
        · change matVecMul R' (embedZeroHead ω.1) i = matVecMul R (embedZeroHead ω.1) i
          dsimp [R']; rw [matVecMul_mul, hflip0_z0 ω]
      rw [hfr, hflip]
    rw [(anySphereIntegral k).eval_congr _ (pcont_neg hc0) hpt,
      (anySphereIntegral k).map_neg _ hc0]
    ring
  -- 5. Fiber-mean `L²` Pythagoras identity:
  have hν_pyth :
      (stiefelV2Integral k).eval (fun p => (f p) ^ 2) (pcont_sq hfc) =
        volSk * (sphereRiemannianIntegral k).eval (fun e => (ν e.1) ^ 2)
            (pcont_sq (hν_c.comp (continuous_unitSphere_val (k + 1)))) +
          (stiefelV2Integral k).eval (fun p => (f p - ν p.1.1) ^ 2)
            (pcont_sq (pcont_sub hfc
              (hν_c.comp ((continuous_subtype_val : Continuous (fun p : StiefelV2 k => p.1)).fst)))) := by
    let remSq : StiefelV2 k → ℝ := fun p => (f p - ν p.1.1) ^ 2
    have hrem_c : Continuous remSq :=
      pcont_sq (pcont_sub hfc
        (hν_c.comp ((continuous_subtype_val : Continuous (fun p : StiefelV2 k => p.1)).fst)))
    have hfib_pyth : ∀ e : UnitSphere (k + 1),
        stiefelFiberEval k (fun p => (f p) ^ 2) (pcont_sq hfc) e =
          volSk * (ν e.1) ^ 2 + stiefelFiberEval k remSq hrem_c e := by
      intro e
      obtain ⟨R, hR, hR0⟩ := hex_orth e
      rw [stiefelFiberEval_eq_of_orth k (fun p => (f p) ^ 2) (pcont_sq hfc) e hR hR0,
        stiefelFiberEval_eq_of_orth k remSq hrem_c e hR hR0]
      let gR : UnitSphere k → ℝ := fun ω => f (orthFrameStiefel R hR ω)
      have hgR_c : Continuous gR :=
        hfc.comp (Continuous.subtype_mk
          (continuous_const.prodMk ((continuous_matVecMul R).comp
            ((continuous_embedZeroHead (k + 1)).comp (continuous_unitSphere_val k)))) _)
      have hν_gR : (anySphereIntegral k).eval gR hgR_c = volSk * ν e.1 := by
        have hv := hν_eval e
        rw [stiefelFiberEval_eq_of_orth k f hfc e hR hR0] at hv
        change ν e.1 = (1 / volSk) * (anySphereIntegral k).eval gR hgR_c at hv
        rw [hv]; field_simp [hvol_ne]
      have hc1 := pcont_add (pcont_sq hgR_c) (pcont_const ((ν e.1) ^ 2))
      have hc2 := pcont_const_mul (2 * ν e.1) hgR_c
      have hrem_eval :
          (anySphereIntegral k).eval (fun ω => remSq (orthFrameStiefel R hR ω))
            (hrem_c.comp (Continuous.subtype_mk
              (continuous_const.prodMk ((continuous_matVecMul R).comp
                ((continuous_embedZeroHead (k + 1)).comp (continuous_unitSphere_val k)))) _)) =
          (anySphereIntegral k).eval (fun ω => (gR ω) ^ 2) (pcont_sq hgR_c) +
            (ν e.1) ^ 2 * volSk - (2 * ν e.1) * (volSk * ν e.1) := by
        rw [(anySphereIntegral k).eval_congr _ (pcont_sub hc1 hc2)
          (fun ω => by
            have hp1 : (orthFrameStiefel R hR ω).1.1 = e.1 := hR0
            dsimp [remSq, gR]; rw [hp1]; ring),
          (anySphereIntegral k).map_sub _ _ hc1 hc2 (hs := pcont_sub hc1 hc2),
          (anySphereIntegral k).map_add _ _ (pcont_sq hgR_c) (pcont_const ((ν e.1) ^ 2)) (hab := hc1),
          (anySphereIntegral k).eval_const ((ν e.1) ^ 2),
          (anySphereIntegral k).map_const_mul (2 * ν e.1) gR hgR_c (hcf := hc2),
          hν_gR]
      rw [hrem_eval]; ring
    have hc_νsq := pcont_sq (hν_c.comp (continuous_unitSphere_val (k + 1)))
    have hc_fib_rem := continuous_stiefelFiberEval k remSq hrem_c
    have hc_rhs := pcont_add (pcont_const_mul volSk hc_νsq) hc_fib_rem
    change (sphereRiemannianIntegral k).eval
        (stiefelFiberEval k (fun p => (f p) ^ 2) (pcont_sq hfc))
        (continuous_stiefelFiberEval k (fun p => (f p) ^ 2) (pcont_sq hfc)) = _
    rw [(sphereRiemannianIntegral k).eval_congr _ hc_rhs hfib_pyth,
      (sphereRiemannianIntegral k).map_add _ _ (pcont_const_mul volSk hc_νsq) hc_fib_rem
        (hab := hc_rhs),
      (sphereRiemannianIntegral k).map_const_mul volSk _ hc_νsq
        (hcf := pcont_const_mul volSk hc_νsq)]
    rfl
  -- 6. Sharp base-sphere gradient inequality via orthogonal plane rotations `planeRot`:
  let rhsFn : StiefelV2 k → ℝ :=
    fun p => (stiefelRotGrad dF p) ^ 2 + vecNormSq (stiefelD1 dF p)
  have hrhs_c : Continuous rhsFn :=
    pcont_add (pcont_sq (continuous_stiefelRotGrad hsub hF))
      (continuous_finsetSum Finset.univ
        (fun i _ => pcont_sq (continuous_stiefelD1_coord hsub hF i)))
  have hfib_grad : ∀ e₀ : UnitSphere (k + 1),
      volSk * unitSphereGradNormSq dν e₀.1 ≤
        stiefelFiberEval k rhsFn hrhs_c e₀ := by
    intro e₀
    let gTan : Fin (k + 2) → ℝ := fun i => ∑ j : Fin (k + 2), sphereProj e₀.1 i j * dν e₀.1 j
    have hgTan_norm : unitSphereGradNormSq dν e₀.1 = vecNormSq gTan := rfl
    rcases eq_or_lt_of_le (vecNormSq_nonneg gTan) with hzero | hpos
    · rw [hgTan_norm, ← hzero, mul_zero]
      obtain ⟨R₀, hR₀, hR₀0⟩ := hex_orth e₀
      rw [stiefelFiberEval_eq_of_orth k rhsFn hrhs_c e₀ hR₀ hR₀0]
      exact (anySphereIntegral k).nonneg_of_pointwise _ _ (fun ω =>
        add_nonneg (sq_nonneg _) (vecNormSq_nonneg _))
    · -- Normalize `v := (1 / √|gTan|²) • gTan`:
      let nrm : ℝ := Real.sqrt (vecNormSq gTan)
      have hnrm_pos : 0 < nrm := Real.sqrt_pos.mpr hpos
      have hnrm_ne : nrm ≠ 0 := ne_of_gt hnrm_pos
      let v : Fin (k + 2) → ℝ := fun i => gTan i / nrm
      have hgTan_orth : vecDot e₀.1 gTan = 0 := by
        unfold vecDot
        have hp : ∀ i : Fin (k + 2),
            e₀.1 i * gTan i = e₀.1 i * dν e₀.1 i - vecDot (dν e₀.1) e₀.1 * (e₀.1 i) ^ 2 := by
          intro i; dsimp [gTan]
          rw [sphereProj_mul_vec_of_unit e₀.2 (dν e₀.1) i]; ring
        simp_rw [hp, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have hcomm : (∑ i : Fin (k + 2), e₀.1 i * dν e₀.1 i) = vecDot (dν e₀.1) e₀.1 :=
          Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
        change (∑ i : Fin (k + 2), e₀.1 i * dν e₀.1 i) -
          vecDot (dν e₀.1) e₀.1 * vecNormSq e₀.1 = 0
        rw [hcomm, e₀.2, mul_one, sub_self]
      have hv_norm : vecNormSq v = 1 := by
        have hp : ∀ i : Fin (k + 2), (v i) ^ 2 = (gTan i) ^ 2 * (nrm ^ 2)⁻¹ :=
          fun i => by dsimp [v]; simp only [div_eq_mul_inv]; ring
        unfold vecNormSq
        simp_rw [hp, ← Finset.sum_mul, ← div_eq_mul_inv]
        change vecNormSq gTan / nrm ^ 2 = 1
        dsimp [nrm]
        rw [Real.sq_sqrt (le_of_lt hpos), div_self (ne_of_gt hpos)]
      have hv_orth : vecDot e₀.1 v = 0 := by
        unfold vecDot
        have hp : ∀ i : Fin (k + 2), e₀.1 i * v i = (e₀.1 i * gTan i) * nrm⁻¹ :=
          fun i => by dsimp [v]; simp only [div_eq_mul_inv]; ring
        simp_rw [hp, ← Finset.sum_mul, ← div_eq_mul_inv]
        change vecDot e₀.1 gTan / nrm = 0
        rw [hgTan_orth, zero_div]
      have hdν_dot_v : (∑ i : Fin (k + 2), dν e₀.1 i * v i) = nrm := by
        have hp : ∀ i : Fin (k + 2),
            dν e₀.1 i * v i = gTan i * v i + vecDot (dν e₀.1) e₀.1 * (e₀.1 i * v i) := by
          intro i; dsimp [gTan]
          rw [sphereProj_mul_vec_of_unit e₀.2 (dν e₀.1) i]; ring
        simp_rw [hp, Finset.sum_add_distrib, ← Finset.mul_sum]
        change (∑ i : Fin (k + 2), gTan i * (gTan i / nrm)) +
          vecDot (dν e₀.1) e₀.1 * vecDot e₀.1 v = nrm
        rw [hv_orth, mul_zero, add_zero]
        have hp2 : ∀ i : Fin (k + 2), gTan i * (gTan i / nrm) = (gTan i) ^ 2 * nrm⁻¹ :=
          fun _ => by simp only [div_eq_mul_inv]; ring
        simp_rw [hp2, ← Finset.sum_mul, ← div_eq_mul_inv]
        change vecNormSq gTan / nrm = nrm
        have hsq : nrm * nrm = vecNormSq gTan := by
          have := Real.sq_sqrt (le_of_lt hpos); dsimp [nrm]; linarith
        rw [div_eq_iff hnrm_ne, hsq]
      -- Great-circle curve `γ(t) = cos t • e₀.1 + sin t • v ∈ UnitSphere (k + 1)`:
      let γ : ℝ → UnitSphere (k + 1) := fun t =>
        ⟨fun i => Real.cos t * e₀.1 i + Real.sin t * v i, by
          have hp : ∀ i : Fin (k + 2),
              (Real.cos t * e₀.1 i + Real.sin t * v i) ^ 2 =
                (Real.cos t) ^ 2 * (e₀.1 i) ^ 2 + (Real.sin t) ^ 2 * (v i) ^ 2 +
                  (2 * Real.cos t * Real.sin t) * (e₀.1 i * v i) := fun _ => by ring
          unfold vecNormSq
          simp_rw [hp, Finset.sum_add_distrib, ← Finset.mul_sum]
          change (Real.cos t) ^ 2 * vecNormSq e₀.1 + (Real.sin t) ^ 2 * vecNormSq v +
            (2 * Real.cos t * Real.sin t) * vecDot e₀.1 v = 1
          rw [e₀.2, hv_norm, hv_orth, mul_one, mul_one, mul_zero, add_zero]
          exact Real.cos_sq_add_sin_sq t⟩
      have hγ0 : (γ 0).1 = e₀.1 := by funext i; dsimp [γ]; simp
      have hγ_d : ∀ i : Fin (k + 2), HasDerivAt (fun t => (γ t).1 i) (v i) 0 := fun i => by
        dsimp [γ]
        refine (((Real.hasDerivAt_cos 0).mul_const (e₀.1 i)).add
          ((Real.hasDerivAt_sin 0).mul_const (v i))).congr_deriv ?_
        simp
      have hd_lhs : HasDerivAt (fun t => ν (γ t).1) nrm 0 := by
        have hc := hν_part.hasDerivAt_curve (t₀ := 0) (γ := fun t => (γ t).1) (γ' := v)
          isOpen_univ trivial hγ_d
        rw [hγ0, hdν_dot_v] at hc
        exact hc
      -- Compute the same derivative using `planeRot e₀.1 v t · R₀ ∈ O(k + 2)`:
      obtain ⟨R₀, hR₀, hR₀0⟩ := hex_orth e₀
      let e2 : UnitSphere k → Fin (k + 2) → ℝ :=
        fun ω => matVecMul R₀ (embedZeroHead ω.1)
      have he2_orth : ∀ ω : UnitSphere k, vecDot e₀.1 (e2 ω) = 0 := fun ω => by
        have h := (orthFrameStiefel R₀ hR₀ ω).2.2.2
        have hp1 : (orthFrameStiefel R₀ hR₀ ω).1.1 = e₀.1 := hR₀0
        rw [hp1] at h; exact h
      let E2 : ℝ → UnitSphere k → Fin (k + 2) → ℝ :=
        fun t ω => matVecMul (planeRot e₀.1 v t) (e2 ω)
      have hE2_simp : ∀ (t : ℝ) (ω : UnitSphere k) (i : Fin (k + 2)),
          E2 t ω i = e2 ω i - Real.sin t * vecDot v (e2 ω) * e₀.1 i +
            (Real.cos t - 1) * vecDot v (e2 ω) * v i := by
        intro t ω i
        dsimp [E2]; rw [matVecMul_planeRot, he2_orth ω]; ring
      let Ft : ℝ × UnitSphere k → ℝ :=
        fun q => F_cut (fkmJoin k (γ q.1).1 (E2 q.1 q.2))
      let F't : ℝ × UnitSphere k → ℝ := fun q =>
        ∑ a : Fin (2 * k + 4),
          dF_cut (fkmJoin k (γ q.1).1 (E2 q.1 q.2)) a *
            (if h : a.1 < k + 2 then
              -Real.sin q.1 * e₀.1 ⟨a.1, h⟩ + Real.cos q.1 * v ⟨a.1, h⟩
             else
              -Real.cos q.1 * vecDot v (e2 q.2) * e₀.1 ⟨a.1 - (k + 2), by omega⟩ -
                Real.sin q.1 * vecDot v (e2 q.2) * v ⟨a.1 - (k + 2), by omega⟩)
      have he2_c : ∀ i : Fin (k + 2), Continuous (fun ω : UnitSphere k => e2 ω i) :=
        fun i => (continuous_apply i).comp ((continuous_matVecMul R₀).comp
          ((continuous_embedZeroHead (k + 1)).comp (continuous_unitSphere_val k)))
      have hdot_v_e2_c : Continuous (fun ω : UnitSphere k => vecDot v (e2 ω)) :=
        continuous_finsetSum Finset.univ (fun j _ => pcont_const_mul (v j) (he2_c j))
      have hjoin_c : Continuous (fun q : ℝ × UnitSphere k => fkmJoin k (γ q.1).1 (E2 q.1 q.2)) := by
        refine continuous_pi (fun a => ?_)
        unfold fkmJoin
        by_cases ha : a.1 < k + 2
        · simp only [ha, ↓reduceDIte]; dsimp [γ]
          exact pcont_add
            (pcont_mul (Real.continuous_cos.comp continuous_fst) (pcont_const _))
            (pcont_mul (Real.continuous_sin.comp continuous_fst) (pcont_const _))
        · simp only [ha, ↓reduceDIte]
          have hfn : (fun q : ℝ × UnitSphere k => E2 q.1 q.2 ⟨a.1 - (k + 2), by omega⟩) =
              (fun q : ℝ × UnitSphere k =>
                e2 q.2 ⟨a.1 - (k + 2), by omega⟩ -
                  Real.sin q.1 * vecDot v (e2 q.2) * e₀.1 ⟨a.1 - (k + 2), by omega⟩ +
                  (Real.cos q.1 - 1) * vecDot v (e2 q.2) * v ⟨a.1 - (k + 2), by omega⟩) := by
            funext q; exact hE2_simp q.1 q.2 _
          rw [hfn]
          exact pcont_add
            (pcont_sub ((he2_c _).comp continuous_snd)
              (pcont_mul (pcont_mul (Real.continuous_sin.comp continuous_fst)
                (hdot_v_e2_c.comp continuous_snd)) (pcont_const _)))
            (pcont_mul (pcont_mul
              (pcont_sub (Real.continuous_cos.comp continuous_fst) (pcont_const 1))
              (hdot_v_e2_c.comp continuous_snd)) (pcont_const _))
      have hFt_c : Continuous Ft := hFc_cut.comp hjoin_c
      have hF't_c : Continuous F't := by
        refine continuous_finsetSum Finset.univ (fun a _ => pcont_mul ((hdFc_cut a).comp hjoin_c) ?_)
        by_cases ha : a.1 < k + 2
        · simp only [ha, ↓reduceDIte]
          exact pcont_add
            (pcont_mul (Real.continuous_sin.neg.comp continuous_fst) (pcont_const _))
            (pcont_mul (Real.continuous_cos.comp continuous_fst) (pcont_const _))
        · simp only [ha, ↓reduceDIte]
          exact pcont_sub
            (pcont_mul (pcont_mul (Real.continuous_cos.neg.comp continuous_fst)
              (hdot_v_e2_c.comp continuous_snd)) (pcont_const _))
            (pcont_mul (pcont_mul (Real.continuous_sin.comp continuous_fst)
              (hdot_v_e2_c.comp continuous_snd)) (pcont_const _))
      have hFt_deriv : ∀ (t : ℝ) (ω : UnitSphere k),
          HasDerivAt (fun s => Ft (s, ω)) (F't (t, ω)) t := by
        intro t ω
        refine hpart_cut.hasDerivAt_curve (t₀ := t)
          (γ := fun s => fkmJoin k (γ s).1 (E2 s ω)) isOpen_univ trivial (fun a => ?_)
        unfold fkmJoin
        by_cases ha : a.1 < k + 2
        · simp only [ha, ↓reduceDIte]; dsimp [γ]
          exact (((Real.hasDerivAt_cos t).mul_const _).add
            ((Real.hasDerivAt_sin t).mul_const _)).congr_deriv (by ring)
        · simp only [ha, ↓reduceDIte]
          have hfn : (fun s : ℝ => E2 s ω ⟨a.1 - (k + 2), by omega⟩) =
              (fun s : ℝ => e2 ω ⟨a.1 - (k + 2), by omega⟩ -
                Real.sin s * vecDot v (e2 ω) * e₀.1 ⟨a.1 - (k + 2), by omega⟩ +
                (Real.cos s - 1) * vecDot v (e2 ω) * v ⟨a.1 - (k + 2), by omega⟩) := by
            funext s; exact hE2_simp s ω _
          rw [hfn]
          exact ((((hasDerivAt_const t _).sub
            (((Real.hasDerivAt_sin t).mul_const (vecDot v (e2 ω))).mul_const _)).add
            ((((Real.hasDerivAt_cos t).sub_const 1).mul_const (vecDot v (e2 ω))).mul_const _))).congr_deriv
            (by ring)
      -- Identify `ν (γ t).1` with `(1 / volSk) * (anySphereIntegral k).eval (Ft (t, ·))`:
      have hν_γ_eq : ∀ t : ℝ,
          ν (γ t).1 = (1 / volSk) *
            (anySphereIntegral k).eval (fun ω => Ft (t, ω))
              (hFt_c.comp (continuous_const.prodMk continuous_id)) := by
        intro t
        rw [hν_eval (γ t)]
        congr 1
        let Rt := matMul (planeRot e₀.1 v t) R₀
        have hRt : IsOrthogonalMatrix Rt :=
          isOrthogonalMatrix_matMul (isOrthogonalMatrix_planeRot e₀.2 hv_norm hv_orth t) hR₀
        have hRt0 : matVecMul Rt (stdBasisVec 0) = (γ t).1 := by
          dsimp [Rt]; rw [matVecMul_mul, hR₀0]
          have he0_dot : vecDot e₀.1 e₀.1 = 1 :=
            (Finset.sum_congr rfl (fun _ _ => (sq _).symm)).trans e₀.2
          funext i; rw [matVecMul_planeRot, he0_dot]
          have hve0 : vecDot v e₀.1 = 0 := by
            unfold vecDot; simp_rw [mul_comm (v _)]; exact hv_orth
          rw [hve0]; dsimp [γ]; ring
        rw [stiefelFiberEval_eq_of_orth k f hfc (γ t) hRt hRt0]
        refine (anySphereIntegral k).eval_congr _ _ (fun ω => ?_)
        let pt := orthFrameStiefel Rt hRt ω
        have hjoin_pt : fkmJoin k (γ t).1 (E2 t ω) = fkmStiefelEmbed k pt := by
          funext a; unfold fkmStiefelEmbed fkmJoin; dsimp [pt, orthFrameStiefel]
          by_cases ha : a.1 < k + 2
          · simp only [ha, ↓reduceDIte]; rw [hRt0]
          · simp only [ha, ↓reduceDIte]; dsimp [Rt, E2, e2]; rw [matVecMul_mul]
        dsimp [Ft, f]; rw [hjoin_pt, ← (hon_stiefel pt).1]
      have hd_rhs :
          HasDerivAt (fun t => ν (γ t).1)
            ((1 / volSk) * (anySphereIntegral k).eval (fun ω => F't (0, ω))
              (hF't_c.comp (continuous_const.prodMk continuous_id))) 0 := by
        have hd_int := ((anySphereIntegral k).hasDerivAt_param hFt_c hF't_c hFt_deriv 0).const_mul
          (1 / volSk)
        have hfn : (fun t : ℝ => (1 / volSk) *
            (anySphereIntegral k).eval (fun ω => Ft (t, ω))
              (hFt_c.comp (continuous_const.prodMk continuous_id))) =
            (fun t : ℝ => ν (γ t).1) := by
          funext t; exact (hν_γ_eq t).symm
        rw [hfn] at hd_int
        exact hd_int
      have hderiv_eq : nrm =
          (1 / volSk) * (anySphereIntegral k).eval (fun ω => F't (0, ω))
            (hF't_c.comp (continuous_const.prodMk continuous_id)) :=
        hd_lhs.unique hd_rhs
      -- Simplify `F't (0, ω)` at `p_ω = orthFrameStiefel R₀ hR₀ ω`:
      have hF'0_eq : ∀ ω : UnitSphere k,
          F't (0, ω) =
            vecDot (fun i =>
              stiefelRotGrad dF (orthFrameStiefel R₀ hR₀ ω) * (e2 ω i) +
                stiefelD1 dF (orthFrameStiefel R₀ hR₀ ω) i) v := by
        intro ω
        let pω := orthFrameStiefel R₀ hR₀ ω
        have hE20 : E2 0 ω = e2 ω := by
          funext i; rw [hE2_simp]; simp
        have hjoin0 : fkmJoin k (γ 0).1 (E2 0 ω) = fkmStiefelEmbed k pω := by
          funext a; rw [hγ0, hE20]; unfold fkmStiefelEmbed fkmJoin
          dsimp [pω, orthFrameStiefel]
          by_cases ha : a.1 < k + 2
          · simp only [ha, ↓reduceDIte]; rw [hR₀0]
          · simp only [ha, ↓reduceDIte]; rfl
        dsimp [F't]
        rw [hjoin0, fkm_sum_split k]
        have hl :
            (∑ i : Fin (k + 2),
              dF_cut (fkmStiefelEmbed k pω) (fkmLeftIdx k i) *
                (if h : (fkmLeftIdx k i).1 < k + 2 then
                  -Real.sin 0 * e₀.1 ⟨(fkmLeftIdx k i).1, h⟩ + Real.cos 0 * v ⟨(fkmLeftIdx k i).1, h⟩
                 else
                  -Real.cos 0 * vecDot v (e2 ω) * e₀.1 ⟨(fkmLeftIdx k i).1 - (k + 2), by omega⟩ -
                    Real.sin 0 * vecDot v (e2 ω) * v ⟨(fkmLeftIdx k i).1 - (k + 2), by omega⟩)) =
            vecDot (fkmLeft k (dF (fkmStiefelEmbed k pω))) v := by
          unfold vecDot fkmLeft
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [(hon_stiefel pω).2 (fkmLeftIdx k i)]
          have hi : (fkmLeftIdx k i).1 < k + 2 := i.2
          simp only [hi, ↓reduceDIte, Real.sin_zero, Real.cos_zero]
          have hfin : (⟨(fkmLeftIdx k i).1, hi⟩ : Fin (k + 2)) = i := by
            apply Fin.ext; rfl
          rw [hfin]; ring
        have hr :
            (∑ i : Fin (k + 2),
              dF_cut (fkmStiefelEmbed k pω) (fkmRightIdx k i) *
                (if h : (fkmRightIdx k i).1 < k + 2 then
                  -Real.sin 0 * e₀.1 ⟨(fkmRightIdx k i).1, h⟩ + Real.cos 0 * v ⟨(fkmRightIdx k i).1, h⟩
                 else
                  -Real.cos 0 * vecDot v (e2 ω) * e₀.1 ⟨(fkmRightIdx k i).1 - (k + 2), by omega⟩ -
                    Real.sin 0 * vecDot v (e2 ω) * v ⟨(fkmRightIdx k i).1 - (k + 2), by omega⟩)) =
            -(vecDot (fkmRight k (dF (fkmStiefelEmbed k pω))) e₀.1 * vecDot v (e2 ω)) := by
          unfold vecDot fkmRight
          rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [(hon_stiefel pω).2 (fkmRightIdx k i)]
          have hni : ¬ (fkmRightIdx k i).1 < k + 2 := by
            unfold fkmRightIdx; dsimp; omega
          simp only [hni, ↓reduceDIte, Real.sin_zero, Real.cos_zero]
          have hfin : (⟨(fkmRightIdx k i).1 - (k + 2), by omega⟩ : Fin (k + 2)) = i := by
            apply Fin.ext; unfold fkmRightIdx; dsimp; omega
          rw [hfin]; ring
        rw [hl, hr]
        -- Decompose `⟨d_L F, v⟩ - ⟨d_R F, e₀⟩ ⟨v, e₂⟩ = ⟨(∂_s F) e₂ + D_1 F, v⟩`:
        have hpω1 : pω.1.1 = e₀.1 := hR₀0
        have hpω2 : pω.1.2 = e2 ω := rfl
        have hD1_dot :
            vecDot (stiefelD1 dF pω) v =
              vecDot (fkmLeft k (dF (fkmStiefelEmbed k pω))) v -
                vecDot (fkmLeft k (dF (fkmStiefelEmbed k pω))) (e2 ω) * vecDot v (e2 ω) := by
          let uL := fkmLeft k (dF (fkmStiefelEmbed k pω))
          have hp : ∀ i : Fin (k + 2),
              (uL i - vecDot uL pω.1.1 * pω.1.1 i - vecDot uL pω.1.2 * pω.1.2 i) * v i =
                uL i * v i - vecDot uL pω.1.1 * (pω.1.1 i * v i) -
                  vecDot uL pω.1.2 * (v i * pω.1.2 i) := fun _ => by ring
          change (∑ i : Fin (k + 2),
            (uL i - vecDot uL pω.1.1 * pω.1.1 i - vecDot uL pω.1.2 * pω.1.2 i) * v i) = _
          simp only [hp, Finset.sum_sub_distrib, ← Finset.mul_sum]
          change vecDot uL v - vecDot uL pω.1.1 * vecDot pω.1.1 v -
            vecDot uL pω.1.2 * vecDot v pω.1.2 = _
          rw [hpω1, hpω2, hv_orth, mul_zero, sub_zero]
        have hrot_def :
            stiefelRotGrad dF pω =
              vecDot (fkmLeft k (dF (fkmStiefelEmbed k pω))) (e2 ω) -
                vecDot (fkmRight k (dF (fkmStiefelEmbed k pω))) e₀.1 := by
          unfold stiefelRotGrad; rw [hpω1, hpω2]
        have hcomb :
            vecDot (fun i => stiefelRotGrad dF pω * e2 ω i + stiefelD1 dF pω i) v =
              stiefelRotGrad dF pω * vecDot v (e2 ω) + vecDot (stiefelD1 dF pω) v := by
          unfold vecDot
          have hp : ∀ i : Fin (k + 2),
              (stiefelRotGrad dF pω * e2 ω i + stiefelD1 dF pω i) * v i =
                stiefelRotGrad dF pω * (v i * e2 ω i) + stiefelD1 dF pω i * v i :=
            fun _ => by ring
          simp_rw [hp, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hcomb, hD1_dot, hrot_def]; ring
      -- Pointwise Cauchy-Schwarz in `ℝ^{k+2}` (`vecNormSq v = 1`):
      have hpt_cs : ∀ ω : UnitSphere k,
          (F't (0, ω)) ^ 2 ≤ rhsFn (orthFrameStiefel R₀ hR₀ ω) := by
        intro ω
        let pω := orthFrameStiefel R₀ hR₀ ω
        let wω : Fin (k + 2) → ℝ :=
          fun i => stiefelRotGrad dF pω * e2 ω i + stiefelD1 dF pω i
        rw [hF'0_eq ω]
        -- `(vecDot wω v)² ≤ vecNormSq wω * vecNormSq v` via `0 ≤ ∑_i (wω_i - ⟨wω, v⟩ v_i)²`:
        have hcs_vec : (vecDot wω v) ^ 2 ≤ vecNormSq wω := by
          let c := vecDot wω v
          have hnn : 0 ≤ ∑ i : Fin (k + 2), (wω i - c * v i) ^ 2 :=
            Finset.sum_nonneg (fun _ _ => sq_nonneg _)
          have hp : ∀ i : Fin (k + 2),
              (wω i - c * v i) ^ 2 = (wω i) ^ 2 - (2 * c) * (wω i * v i) + c ^ 2 * (v i) ^ 2 :=
            fun _ => by ring
          simp_rw [hp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hnn
          change 0 ≤ vecNormSq wω - (2 * c) * vecDot wω v + c ^ 2 * vecNormSq v at hnn
          rw [hv_norm] at hnn; dsimp [c] at hnn; linarith
        -- Orthogonality `e2 ω ⊥ stiefelD1 dF pω`:
        have horth_w : vecNormSq wω = rhsFn pω := by
          have hp : ∀ i : Fin (k + 2),
              (wω i) ^ 2 = (stiefelRotGrad dF pω) ^ 2 * (e2 ω i) ^ 2 +
                (stiefelD1 dF pω i) ^ 2 +
                (2 * stiefelRotGrad dF pω) * (stiefelD1 dF pω i * e2 ω i) := by
            intro i; dsimp [wω]; ring
          unfold vecNormSq
          simp_rw [hp, Finset.sum_add_distrib, ← Finset.mul_sum]
          change (stiefelRotGrad dF pω) ^ 2 * vecNormSq (e2 ω) +
              vecNormSq (stiefelD1 dF pω) +
              (2 * stiefelRotGrad dF pω) * vecDot (stiefelD1 dF pω) (e2 ω) =
            rhsFn pω
          have he2_n : vecNormSq (e2 ω) = 1 := pω.2.2.1
          have hD1_orth : vecDot (stiefelD1 dF pω) (e2 ω) = 0 :=
            (stiefelHorizProj_orth pω _).2
          rw [he2_n, hD1_orth, mul_one, mul_zero, add_zero]
        rw [← horth_w]; exact hcs_vec
      -- Integral Cauchy-Schwarz on `anySphereIntegral k`:
      have hc0 : Continuous (fun ω : UnitSphere k => F't (0, ω)) :=
        hF't_c.comp (continuous_const.prodMk continuous_id)
      have hcs_int := (anySphereIntegral k).sq_eval_le_vol_mul_sq (fun ω => F't (0, ω)) hc0
      have hvol_nrm : volSk * nrm = (anySphereIntegral k).eval (fun ω => F't (0, ω)) hc0 := by
        rw [hderiv_eq]; field_simp [hvol_ne]
      have hmono_int :
          (anySphereIntegral k).eval (fun ω => (F't (0, ω)) ^ 2) (pcont_sq hc0) ≤
            stiefelFiberEval k rhsFn hrhs_c e₀ := by
        rw [stiefelFiberEval_eq_of_orth k rhsFn hrhs_c e₀ hR₀ hR₀0]
        exact (anySphereIntegral k).mono (pcont_sq hc0) _ hpt_cs
      have hsq_nrm : nrm ^ 2 = unitSphereGradNormSq dν e₀.1 := by
        rw [hgTan_norm]; exact Real.sq_sqrt (le_of_lt hpos)
      have h1 : (volSk * nrm) ^ 2 ≤ volSk * stiefelFiberEval k rhsFn hrhs_c e₀ := by
        rw [hvol_nrm]
        exact le_trans hcs_int (mul_le_mul_of_nonneg_left hmono_int (le_of_lt hvol_pos))
      have h2 : volSk * (volSk * unitSphereGradNormSq dν e₀.1) ≤
          volSk * stiefelFiberEval k rhsFn hrhs_c e₀ := by
        calc volSk * (volSk * unitSphereGradNormSq dν e₀.1)
            = (volSk * nrm) ^ 2 := by rw [← hsq_nrm]; ring
          _ ≤ volSk * stiefelFiberEval k rhsFn hrhs_c e₀ := h1
      exact le_of_mul_le_mul_left h2 hvol_pos
  have hc_grad_ν := continuous_unitSphereGradNormSq (U := Set.univ) (fun _ => trivial) hν_part
  have hc_fib_rhs := continuous_stiefelFiberEval k rhsFn hrhs_c
  have hν_grad :
      volSk * (sphereRiemannianIntegral k).eval (fun e => unitSphereGradNormSq dν e.1) hc_grad_ν ≤
        (stiefelV2Integral k).eval rhsFn hrhs_c := by
    have hm := (sphereRiemannianIntegral k).mono
      (pcont_const_mul volSk hc_grad_ν) hc_fib_rhs hfib_grad
    rw [(sphereRiemannianIntegral k).map_const_mul volSk _ hc_grad_ν
      (hcf := pcont_const_mul volSk hc_grad_ν)] at hm
    exact hm
  exact ⟨ν, dν, hν_c, hν_part, hν_eval, hν_int, hν_lin, hν_odd, hν_pyth, hν_grad⟩

/-- Reusable fiber pullback gradient identity: for fixed `e ∈ S^{k+1}` (`k = k' + 1`) and
`R ∈ O(k + 2)` with `R(e_0) = e`, pulling back `(F, dF)` along `z ↦ (e, R(0, z))` (`z ∈ S^k`) has
spherical tangential gradient norm squared equal to `vecNormSq (stiefelD2 dF (orthFrameStiefel R hR ω))`. -/
lemma stiefel_fiber_pullback_gradNormSq {k' : ℕ}
    (e : UnitSphere (k' + 2))
    {R : Fin (k' + 3) → Fin (k' + 3) → ℝ} (hR : IsOrthogonalMatrix R)
    (hR0 : matVecMul R (stdBasisVec 0) = e.1)
    {dF : (Fin (2 * (k' + 1) + 4) → ℝ) → Fin (2 * (k' + 1) + 4) → ℝ}
    (cVec : Fin (2 * (k' + 1) + 4) → ℝ)
    (M : Fin (2 * (k' + 1) + 4) → Fin (k' + 2) → ℝ)
    (hM_def : ∀ (b : Fin (2 * (k' + 1) + 4)) (s : Fin (k' + 2)),
      M b s = if b.1 < (k' + 1) + 2 then 0
        else R ⟨b.1 - ((k' + 1) + 2), by omega⟩ s.succ)
    (hyMap_orth : ∀ ω : UnitSphere (k' + 1),
      (fun b => cVec b + ∑ s : Fin (k' + 2), M b s * ω.1 s) =
        fkmStiefelEmbed (k' + 1) (orthFrameStiefel R hR ω))
    (ω : UnitSphere (k' + 1)) :
    let yMap : (Fin (k' + 2) → ℝ) → Fin (2 * (k' + 1) + 4) → ℝ :=
      fun z b => cVec b + ∑ s : Fin (k' + 2), M b s * z s
    let dF_ω : (Fin (k' + 2) → ℝ) → Fin (k' + 2) → ℝ :=
      fun z s => ∑ b : Fin (2 * (k' + 1) + 4), dF (yMap z) b * M b s
    unitSphereGradNormSq dF_ω ω.1 =
      vecNormSq (stiefelD2 dF (orthFrameStiefel R hR ω)) := by
  intro yMap dF_ω
  let p := orthFrameStiefel R hR ω
  let uR : Fin (k' + 3) → ℝ := fkmRight (k' + 1) (dF (fkmStiefelEmbed (k' + 1) p))
  have hdFω_eq : ∀ s : Fin (k' + 2),
      dF_ω ω.1 s = ∑ j : Fin (k' + 3), uR j * R j s.succ := by
    intro s; dsimp [dF_ω, yMap]
    rw [hyMap_orth ω, fkm_sum_split (k' + 1)]
    have hl : (∑ j : Fin (k' + 3),
        dF (fkmStiefelEmbed (k' + 1) p) (fkmLeftIdx (k' + 1) j) *
          M (fkmLeftIdx (k' + 1) j) s) = 0 :=
      Finset.sum_eq_zero (fun j _ => by
        rw [hM_def]
        have hj : (fkmLeftIdx (k' + 1) j).1 < (k' + 1) + 2 := j.2
        simp [hj])
    have hr : (∑ j : Fin (k' + 3),
        dF (fkmStiefelEmbed (k' + 1) p) (fkmRightIdx (k' + 1) j) *
          M (fkmRightIdx (k' + 1) j) s) =
        ∑ j : Fin (k' + 3), uR j * R j s.succ := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hM_def]
      have hnj : ¬ (fkmRightIdx (k' + 1) j).1 < (k' + 1) + 2 := by
        unfold fkmRightIdx; dsimp; omega
      simp only [hnj, ↓reduceIte]
      have hfin : (⟨(fkmRightIdx (k' + 1) j).1 - ((k' + 1) + 2), by omega⟩ : Fin (k' + 3)) = j := by
        apply Fin.ext; unfold fkmRightIdx; dsimp; omega
      rw [hfin]; rfl
    rw [hl, zero_add, hr]
  -- Use `IsOrthogonalMatrix (matTranspose R)` on `uR`:
  have hRT : IsOrthogonalMatrix (matTranspose R) := isOrthogonalMatrix_transpose hR
  have hRT_norm := hRT uR
  unfold vecNormSq at hRT_norm
  rw [Fin.sum_univ_succ] at hRT_norm
  have hRT0 : matVecMul (matTranspose R) uR 0 = vecDot uR p.1.1 := by
    have hp1 : p.1.1 = e.1 := hR0
    rw [hp1, ← hR0]
    unfold matVecMul matTranspose vecDot stdBasisVec
    refine Finset.sum_congr rfl (fun j _ => ?_)
    dsimp
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (k' + 3)))]
    have h0 : ∑ a ∈ Finset.univ.erase (0 : Fin (k' + 3)),
        R j a * (if a = 0 then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero (fun a ha => by simp [Finset.ne_of_mem_erase ha])
    rw [h0, add_zero]; simp; ring
  have hRT_succ : ∀ s : Fin (k' + 2), matVecMul (matTranspose R) uR s.succ = dF_ω ω.1 s := by
    intro s; rw [hdFω_eq s]; unfold matVecMul matTranspose
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  simp_rw [hRT0, hRT_succ] at hRT_norm
  have hdot_ω : vecDot (dF_ω ω.1) ω.1 = vecDot uR p.1.2 := by
    unfold vecDot
    simp_rw [hdFω_eq, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    symm
    change matVecMul R (embedZeroHead ω.1) j = ∑ s : Fin (k' + 2), R j s.succ * ω.1 s
    unfold matVecMul embedZeroHead
    rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, mul_zero, zero_add]
  rw [unitSphereGradNormSq_eq_sub_dot_sq dF_ω ω.2, hdot_ω]
  have hns_dFω : vecNormSq (dF_ω ω.1) = vecNormSq uR - (vecDot uR p.1.1) ^ 2 := by
    unfold vecNormSq; linarith
  rw [hns_dFω]
  -- Compare with `vecNormSq (stiefelD2 dF p)`:
  obtain ⟨hp1_n, hp2_n, hp12_d⟩ := p.2
  change vecNormSq uR - (vecDot uR p.1.1) ^ 2 - (vecDot uR p.1.2) ^ 2 =
    ∑ j : Fin (k' + 3), (uR j - vecDot uR p.1.1 * p.1.1 j - vecDot uR p.1.2 * p.1.2 j) ^ 2
  have hp : ∀ j : Fin (k' + 3),
      (uR j - vecDot uR p.1.1 * p.1.1 j - vecDot uR p.1.2 * p.1.2 j) ^ 2 =
        (uR j) ^ 2 + (vecDot uR p.1.1) ^ 2 * (p.1.1 j) ^ 2 +
          (vecDot uR p.1.2) ^ 2 * (p.1.2 j) ^ 2 -
          (2 * vecDot uR p.1.1) * (uR j * p.1.1 j) -
          (2 * vecDot uR p.1.2) * (uR j * p.1.2 j) +
          (2 * vecDot uR p.1.1 * vecDot uR p.1.2) * (p.1.1 j * p.1.2 j) :=
    fun _ => by ring
  simp only [hp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  change vecNormSq uR - (vecDot uR p.1.1) ^ 2 - (vecDot uR p.1.2) ^ 2 =
    vecNormSq uR + (vecDot uR p.1.1) ^ 2 * vecNormSq p.1.1 +
      (vecDot uR p.1.2) ^ 2 * vecNormSq p.1.2 -
      (2 * vecDot uR p.1.1) * vecDot uR p.1.1 -
      (2 * vecDot uR p.1.2) * vecDot uR p.1.2 +
      (2 * vecDot uR p.1.1 * vecDot uR p.1.2) * vecDot p.1.1 p.1.2
  rw [hp1_n, hp2_n, hp12_d]; ring

/-- **1. First Fiber Poincaré Inequality on `StiefelV2 k`** (`k ≥ 1`):
If `F(e₁, -e₂) = -F(e₁, e₂)` on `StiefelV2 k`, then `k ∫_{V_2} F² ≤ ∫_{V_2} |D_2 F|²`. -/
theorem stiefel_fiber_poincare_first_of_flip2_odd {k : ℕ} (hk : 1 ≤ k)
    {U : Set (Fin (2 * k + 4) → ℝ)} (hU : IsOpen U)
    (hsub : ∀ p : StiefelV2 k, fkmStiefelEmbed k p ∈ U)
    {F : (Fin (2 * k + 4) → ℝ) → ℝ} {dF : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ}
    (hF : HasContPartialsOn U F dF)
    (hodd2 : ∀ p : StiefelV2 k,
      F (fkmStiefelEmbed k (stiefelFlip2 p)) = -F (fkmStiefelEmbed k p)) :
    let f : StiefelV2 k → ℝ := fun p => F (fkmStiefelEmbed k p)
    let hfc : Continuous f :=
      (hF.continuousOn_of_isOpen hU).comp_continuous (continuous_fkmStiefelEmbed k) hsub
    (k : ℝ) * (stiefelV2Integral k).eval (fun p => (f p) ^ 2) (pcont_sq hfc) ≤
      (stiefelV2Integral k).eval (fun p => vecNormSq (stiefelD2 dF p))
        (continuous_finsetSum Finset.univ
          (fun i _ => pcont_sq (continuous_stiefelD2_coord hsub hF i))) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  intro f hfc
  let d2Sq : StiefelV2 (k' + 1) → ℝ := fun p => vecNormSq (stiefelD2 dF p)
  have hd2_c : Continuous d2Sq :=
    continuous_finsetSum Finset.univ (fun i _ => pcont_sq (continuous_stiefelD2_coord hsub hF i))
  have hfib_le : ∀ e : UnitSphere (k' + 2),
      ((k' + 1 : ℕ) : ℝ) *
        stiefelFiberEval (k' + 1) (fun p => (f p) ^ 2) (pcont_sq hfc) e ≤
      stiefelFiberEval (k' + 1) d2Sq hd2_c e := by
    intro e
    have hR_ex : ∃ R : Fin (k' + 3) → Fin (k' + 3) → ℝ,
        IsOrthogonalMatrix R ∧ matVecMul R (stdBasisVec 0) = e.1 := by
      rcases le_or_gt (e.1 0) 0 with he0 | he0
      · exact ⟨householderMinus e.1, isOrthogonalMatrix_householderMinus e.1,
          householderMinus_col0 e.2 (by linarith)⟩
      · exact ⟨householderPlus e.1, isOrthogonalMatrix_householderPlus e.1,
          householderPlus_col0 e.2 (by linarith)⟩
    obtain ⟨R, hR, hR0⟩ := hR_ex
    rw [stiefelFiberEval_eq_of_orth (k' + 1) (fun p => (f p) ^ 2) (pcont_sq hfc) e hR hR0,
      stiefelFiberEval_eq_of_orth (k' + 1) d2Sq hd2_c e hR hR0]
    let cVec : Fin (2 * (k' + 1) + 4) → ℝ := fkmJoin (k' + 1) e.1 (fun _ => 0)
    let M : Fin (2 * (k' + 1) + 4) → Fin (k' + 2) → ℝ := fun b s =>
      if h : b.1 < (k' + 1) + 2 then 0 else R ⟨b.1 - ((k' + 1) + 2), by omega⟩ s.succ
    let yMap : (Fin (k' + 2) → ℝ) → Fin (2 * (k' + 1) + 4) → ℝ :=
      fun z b => cVec b + ∑ s : Fin (k' + 2), M b s * z s
    have hyMap_c : Continuous yMap :=
      continuous_pi (fun b => pcont_add (pcont_const _)
        (continuous_finsetSum Finset.univ (fun s _ => pcont_const_mul _ (continuous_apply s))))
    have hyMap_orth : ∀ ω : UnitSphere (k' + 1),
        yMap ω.1 = fkmStiefelEmbed (k' + 1) (orthFrameStiefel R hR ω) := by
      intro ω; funext b
      dsimp [yMap, cVec, M, fkmStiefelEmbed, fkmJoin, orthFrameStiefel]
      by_cases hb : b.1 < (k' + 1) + 2
      · simp only [hb, ↓reduceDIte, zero_mul, Finset.sum_const_zero, add_zero]; rw [hR0]
      · simp only [hb, ↓reduceDIte, zero_add]
        symm; unfold matVecMul embedZeroHead; rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, mul_zero, zero_add]
    let Uω : Set (Fin (k' + 2) → ℝ) := yMap ⁻¹' U
    have hUω : IsOpen Uω := hU.preimage hyMap_c
    have hsub_ω : ∀ ω : UnitSphere (k' + 1), ω.1 ∈ Uω := fun ω => by
      show yMap ω.1 ∈ U; rw [hyMap_orth]; exact hsub _
    let dF_ω : (Fin (k' + 2) → ℝ) → Fin (k' + 2) → ℝ :=
      fun z s => ∑ b, dF (yMap z) b * M b s
    have hF_ω : HasContPartialsOn Uω (fun z => F (yMap z)) dF_ω :=
      hF.comp_affine cVec M (fun _ hz => hz)
    have hFs_c : Continuous (fun ω : UnitSphere (k' + 1) => F (yMap ω.1)) :=
      (hF_ω.continuousOn_of_isOpen hUω).comp_continuous (continuous_unitSphere_val (k' + 1)) hsub_ω
    have hmean0 : (sphereRiemannianIntegral k').eval (fun ω => F (yMap ω.1)) hFs_c = 0 := by
      refine sphere_int_eq_zero_of_odd k' _ hFs_c (fun ω => ?_)
      rw [hyMap_orth (unitSphereAntipode ω), hyMap_orth ω]
      have hfl : orthFrameStiefel R hR (unitSphereAntipode ω) =
          stiefelFlip2 (orthFrameStiefel R hR ω) := by
        apply Subtype.ext; ext i
        · rfl
        · change matVecMul R (embedZeroHead (unitSphereAntipode ω).1) i =
            -(matVecMul R (embedZeroHead ω.1) i)
          have hemb_neg : embedZeroHead (unitSphereAntipode ω).1 =
              fun j : Fin (k' + 3) => -embedZeroHead ω.1 j := by
            funext j; refine Fin.cases ?_ (fun s => ?_) j
            · unfold embedZeroHead; simp
            · unfold embedZeroHead unitSphereAntipode; simp
          rw [hemb_neg]
          unfold matVecMul
          simp_rw [mul_neg, Finset.sum_neg_distrib]
      rw [hfl]; exact hodd2 _
    have hpoinc := sphere_poincare_first k' hUω hsub_ω hF_ω hmean0
    have hlhs_eq :
        (sphereRiemannianIntegral k').eval (fun ω => (F (yMap ω.1)) ^ 2) (pcont_sq hFs_c) =
        (anySphereIntegral (k' + 1)).eval
          (fun ω => (f (orthFrameStiefel R hR ω)) ^ 2)
          ((pcont_sq hfc).comp (Continuous.subtype_mk
            (continuous_const.prodMk ((continuous_matVecMul R).comp
              ((continuous_embedZeroHead (k' + 2)).comp (continuous_unitSphere_val (k' + 1))))) _)) :=
      (sphereRiemannianIntegral k').eval_congr _ _ (fun ω => by dsimp [f]; rw [hyMap_orth ω])
    have hrhs_eq :
        (sphereRiemannianIntegral k').eval (fun ω => unitSphereGradNormSq dF_ω ω.1)
          (continuous_unitSphereGradNormSq hsub_ω hF_ω) =
        (anySphereIntegral (k' + 1)).eval
          (fun ω => d2Sq (orthFrameStiefel R hR ω))
          (hd2_c.comp (Continuous.subtype_mk
            (continuous_const.prodMk ((continuous_matVecMul R).comp
              ((continuous_embedZeroHead (k' + 2)).comp (continuous_unitSphere_val (k' + 1))))) _)) :=
      (sphereRiemannianIntegral k').eval_congr _ _ (fun ω =>
        stiefel_fiber_pullback_gradNormSq e hR hR0 cVec M (fun _ _ => rfl) hyMap_orth ω)
    rw [← hlhs_eq, ← hrhs_eq]
    exact hpoinc
  have hc_fib_f2 := continuous_stiefelFiberEval (k' + 1) (fun p => (f p) ^ 2) (pcont_sq hfc)
  have hc_fib_d2 := continuous_stiefelFiberEval (k' + 1) d2Sq hd2_c
  have hm := (sphereRiemannianIntegral (k' + 1)).mono
    (pcont_const_mul ((k' + 1 : ℕ) : ℝ) hc_fib_f2) hc_fib_d2 hfib_le
  rw [(sphereRiemannianIntegral (k' + 1)).map_const_mul ((k' + 1 : ℕ) : ℝ) _ hc_fib_f2
    (hcf := pcont_const_mul ((k' + 1 : ℕ) : ℝ) hc_fib_f2)] at hm
  exact hm

/-- **2. Second Fiber Poincaré Inequality on `StiefelV2 k`** (`k ≥ 1`):
If `F(e₁, -e₂) = F(e₁, e₂)` on `StiefelV2 k` and `ν : ℝ^{k+2} → ℝ` is continuous with
`ν e.1 = (1 / vol(S^k)) * stiefelFiberEval k f _ e` on `UnitSphere (k + 1)`, then
`2(k + 1) ∫_{V_2} (F(p) - ν(p.1.1))² ≤ ∫_{V_2} |D_2 F(p)|²`. -/
theorem stiefel_fiber_poincare_second_of_flip2_even {k : ℕ} (hk : 1 ≤ k)
    {U : Set (Fin (2 * k + 4) → ℝ)} (hU : IsOpen U)
    (hsub : ∀ p : StiefelV2 k, fkmStiefelEmbed k p ∈ U)
    {F : (Fin (2 * k + 4) → ℝ) → ℝ} {dF : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ}
    (hF : HasContPartialsOn U F dF)
    (heven2 : ∀ p : StiefelV2 k,
      F (fkmStiefelEmbed k (stiefelFlip2 p)) = F (fkmStiefelEmbed k p))
    {ν : (Fin (k + 2) → ℝ) → ℝ} (hν_c : Continuous ν)
    (hν_eval : ∀ e : UnitSphere (k + 1),
      ν e.1 = (1 / (anySphereIntegral k).eval (fun _ => (1 : ℝ)) (pcont_const 1)) *
        stiefelFiberEval k (fun p => F (fkmStiefelEmbed k p))
          ((hF.continuousOn_of_isOpen hU).comp_continuous (continuous_fkmStiefelEmbed k) hsub) e) :
    let f : StiefelV2 k → ℝ := fun p => F (fkmStiefelEmbed k p)
    let hfc : Continuous f :=
      (hF.continuousOn_of_isOpen hU).comp_continuous (continuous_fkmStiefelEmbed k) hsub
    (2 * ((k : ℝ) + 1)) *
      (stiefelV2Integral k).eval (fun p => (f p - ν p.1.1) ^ 2)
        (pcont_sq (pcont_sub hfc
          (hν_c.comp ((continuous_subtype_val : Continuous (fun p : StiefelV2 k => p.1)).fst)))) ≤
      (stiefelV2Integral k).eval (fun p => vecNormSq (stiefelD2 dF p))
        (continuous_finsetSum Finset.univ
          (fun i _ => pcont_sq (continuous_stiefelD2_coord hsub hF i))) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  intro f hfc
  let volSk : ℝ := (anySphereIntegral (k' + 1)).eval (fun _ => (1 : ℝ)) (pcont_const 1)
  have hvol_ne : volSk ≠ 0 := ne_of_gt (anySphereIntegral_vol_pos (k' + 1))
  let remSq : StiefelV2 (k' + 1) → ℝ := fun p => (f p - ν p.1.1) ^ 2
  have hrem_c : Continuous remSq :=
    pcont_sq (pcont_sub hfc
      (hν_c.comp ((continuous_subtype_val : Continuous (fun p : StiefelV2 (k' + 1) => p.1)).fst)))
  let d2Sq : StiefelV2 (k' + 1) → ℝ := fun p => vecNormSq (stiefelD2 dF p)
  have hd2_c : Continuous d2Sq :=
    continuous_finsetSum Finset.univ (fun i _ => pcont_sq (continuous_stiefelD2_coord hsub hF i))
  have hfib_le : ∀ e : UnitSphere (k' + 2),
      (2 * ((k' + 2 : ℕ) : ℝ)) *
        stiefelFiberEval (k' + 1) remSq hrem_c e ≤
      stiefelFiberEval (k' + 1) d2Sq hd2_c e := by
    intro e
    have hR_ex : ∃ R : Fin (k' + 3) → Fin (k' + 3) → ℝ,
        IsOrthogonalMatrix R ∧ matVecMul R (stdBasisVec 0) = e.1 := by
      rcases le_or_gt (e.1 0) 0 with he0 | he0
      · exact ⟨householderMinus e.1, isOrthogonalMatrix_householderMinus e.1,
          householderMinus_col0 e.2 (by linarith)⟩
      · exact ⟨householderPlus e.1, isOrthogonalMatrix_householderPlus e.1,
          householderPlus_col0 e.2 (by linarith)⟩
    obtain ⟨R, hR, hR0⟩ := hR_ex
    rw [stiefelFiberEval_eq_of_orth (k' + 1) remSq hrem_c e hR hR0,
      stiefelFiberEval_eq_of_orth (k' + 1) d2Sq hd2_c e hR hR0]
    let cVec : Fin (2 * (k' + 1) + 4) → ℝ := fkmJoin (k' + 1) e.1 (fun _ => 0)
    let M : Fin (2 * (k' + 1) + 4) → Fin (k' + 2) → ℝ := fun b s =>
      if h : b.1 < (k' + 1) + 2 then 0 else R ⟨b.1 - ((k' + 1) + 2), by omega⟩ s.succ
    let yMap : (Fin (k' + 2) → ℝ) → Fin (2 * (k' + 1) + 4) → ℝ :=
      fun z b => cVec b + ∑ s : Fin (k' + 2), M b s * z s
    have hyMap_c : Continuous yMap :=
      continuous_pi (fun b => pcont_add (pcont_const _)
        (continuous_finsetSum Finset.univ (fun s _ => pcont_const_mul _ (continuous_apply s))))
    have hyMap_orth : ∀ ω : UnitSphere (k' + 1),
        yMap ω.1 = fkmStiefelEmbed (k' + 1) (orthFrameStiefel R hR ω) := by
      intro ω; funext b
      dsimp [yMap, cVec, M, fkmStiefelEmbed, fkmJoin, orthFrameStiefel]
      by_cases hb : b.1 < (k' + 1) + 2
      · simp only [hb, ↓reduceDIte, zero_mul, Finset.sum_const_zero, add_zero]; rw [hR0]
      · simp only [hb, ↓reduceDIte, zero_add]
        symm; unfold matVecMul embedZeroHead; rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, mul_zero, zero_add]
    let Uω : Set (Fin (k' + 2) → ℝ) := yMap ⁻¹' U
    have hUω : IsOpen Uω := hU.preimage hyMap_c
    have hsub_ω : ∀ ω : UnitSphere (k' + 1), ω.1 ∈ Uω := fun ω => by
      show yMap ω.1 ∈ U; rw [hyMap_orth]; exact hsub _
    let dF_ω : (Fin (k' + 2) → ℝ) → Fin (k' + 2) → ℝ :=
      fun z s => ∑ b, dF (yMap z) b * M b s
    have hF_ω : HasContPartialsOn Uω (fun z => F (yMap z)) dF_ω :=
      hF.comp_affine cVec M (fun _ hz => hz)
    let G_ω : (Fin (k' + 2) → ℝ) → ℝ := fun z => F (yMap z) - ν e.1
    have hG_ω : HasContPartialsOn Uω G_ω dF_ω :=
      ⟨hF_ω.grad_contOn, fun z hz v =>
        ((hF_ω.hasDerivAt_line z hz v).sub_const (ν e.1)).congr_deriv (by ring)⟩
    have hGs_c : Continuous (fun ω : UnitSphere (k' + 1) => G_ω ω.1) :=
      (hG_ω.continuousOn_of_isOpen hUω).comp_continuous (continuous_unitSphere_val (k' + 1)) hsub_ω
    have hFs_c : Continuous (fun ω : UnitSphere (k' + 1) => F (yMap ω.1)) :=
      (hF_ω.continuousOn_of_isOpen hUω).comp_continuous (continuous_unitSphere_val (k' + 1)) hsub_ω
    have hmean0 : (sphereRiemannianIntegral k').eval (fun ω => G_ω ω.1) hGs_c = 0 := by
      have hv := hν_eval e
      rw [stiefelFiberEval_eq_of_orth (k' + 1) f hfc e hR hR0] at hv
      have hF_eval :
          (sphereRiemannianIntegral k').eval (fun ω => F (yMap ω.1)) hFs_c = volSk * ν e.1 := by
        have hcongr :
            (sphereRiemannianIntegral k').eval (fun ω => F (yMap ω.1)) hFs_c =
            (anySphereIntegral (k' + 1)).eval (fun ω => f (orthFrameStiefel R hR ω))
              (hfc.comp (Continuous.subtype_mk
                (continuous_const.prodMk ((continuous_matVecMul R).comp
                  ((continuous_embedZeroHead (k' + 2)).comp (continuous_unitSphere_val (k' + 1))))) _)) :=
          (sphereRiemannianIntegral k').eval_congr _ _ (fun ω => by dsimp [f]; rw [hyMap_orth ω])
        rw [hcongr, hv]; change _ = volSk * ((1 / volSk) * _); field_simp [hvol_ne]
      rw [(sphereRiemannianIntegral k').eval_congr hGs_c (pcont_sub hFs_c (pcont_const (ν e.1)))
          (fun _ => rfl),
        (sphereRiemannianIntegral k').map_sub _ _ hFs_c (pcont_const (ν e.1))
          (hs := pcont_sub hFs_c (pcont_const (ν e.1))),
        (sphereRiemannianIntegral k').eval_const (ν e.1),
        hF_eval]
      dsimp [volSk, anySphereIntegral]; ring
    have horth1 : ∀ s : Fin (k' + 2),
        (sphereRiemannianIntegral k').eval (fun ω => ω.1 s * G_ω ω.1)
          (pcont_mul (continuous_unitSphere_coord (k' + 1) s) hGs_c) = 0 := by
      intro s
      refine sphere_int_eq_zero_of_odd k' _
        (pcont_mul (continuous_unitSphere_coord (k' + 1) s) hGs_c) (fun ω => ?_)
      dsimp [G_ω]
      rw [hyMap_orth (unitSphereAntipode ω), hyMap_orth ω]
      have hfl : orthFrameStiefel R hR (unitSphereAntipode ω) =
          stiefelFlip2 (orthFrameStiefel R hR ω) := by
        apply Subtype.ext; ext i
        · rfl
        · change matVecMul R (embedZeroHead (unitSphereAntipode ω).1) i =
            -(matVecMul R (embedZeroHead ω.1) i)
          have hemb_neg : embedZeroHead (unitSphereAntipode ω).1 =
              fun j : Fin (k' + 3) => -embedZeroHead ω.1 j := by
            funext j; refine Fin.cases ?_ (fun s => ?_) j
            · unfold embedZeroHead; simp
            · unfold embedZeroHead unitSphereAntipode; simp
          rw [hemb_neg]
          unfold matVecMul
          simp_rw [mul_neg, Finset.sum_neg_distrib]
      rw [hfl, heven2]
      dsimp [unitSphereAntipode]; ring
    have hpoinc := sphere_poincare_second k' hUω hsub_ω hG_ω hmean0 horth1
    have hlhs_eq :
        (sphereRiemannianIntegral k').eval (fun ω => (G_ω ω.1) ^ 2) (pcont_sq hGs_c) =
        (anySphereIntegral (k' + 1)).eval
          (fun ω => remSq (orthFrameStiefel R hR ω))
          (hrem_c.comp (Continuous.subtype_mk
            (continuous_const.prodMk ((continuous_matVecMul R).comp
              ((continuous_embedZeroHead (k' + 2)).comp (continuous_unitSphere_val (k' + 1))))) _)) :=
      (sphereRiemannianIntegral k').eval_congr _ _
        (fun ω => by
          have hp1 : (orthFrameStiefel R hR ω).1.1 = e.1 := hR0
          dsimp [G_ω, remSq, f]
          rw [hyMap_orth ω, hp1])
    have hrhs_eq :
        (sphereRiemannianIntegral k').eval (fun ω => unitSphereGradNormSq dF_ω ω.1)
          (continuous_unitSphereGradNormSq hsub_ω hG_ω) =
        (anySphereIntegral (k' + 1)).eval
          (fun ω => d2Sq (orthFrameStiefel R hR ω))
          (hd2_c.comp (Continuous.subtype_mk
            (continuous_const.prodMk ((continuous_matVecMul R).comp
              ((continuous_embedZeroHead (k' + 2)).comp (continuous_unitSphere_val (k' + 1))))) _)) :=
      (sphereRiemannianIntegral k').eval_congr _ _ (fun ω =>
        stiefel_fiber_pullback_gradNormSq e hR hR0 cVec M (fun _ _ => rfl) hyMap_orth ω)
    rw [← hlhs_eq, ← hrhs_eq]
    exact hpoinc
  have hc_fib_rem := continuous_stiefelFiberEval (k' + 1) remSq hrem_c
  have hc_fib_d2 := continuous_stiefelFiberEval (k' + 1) d2Sq hd2_c
  have hm := (sphereRiemannianIntegral (k' + 1)).mono
    (pcont_const_mul (2 * ((k' + 2 : ℕ) : ℝ)) hc_fib_rem) hc_fib_d2 hfib_le
  rw [(sphereRiemannianIntegral (k' + 1)).map_const_mul (2 * ((k' + 2 : ℕ) : ℝ)) _ hc_fib_rem
    (hcf := pcont_const_mul (2 * ((k' + 2 : ℕ) : ℝ)) hc_fib_rem)] at hm
  have hcast : (2 * (((k' + 1 : ℕ) : ℝ) + 1)) = (2 * ((k' + 2 : ℕ) : ℝ)) := by push_cast; ring
  rw [hcast]; exact hm

end TruthMines.Results.YauMinimalHypersurfaceEigenvalue

end
