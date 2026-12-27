module

public import TruthMines.Results.SubextremalKerrHorizonGluing.PoleFactorization

/-!
# From uniqueness of regular even modes to continuous linear inverses

Regularity of kernel elements allows separation in the axial angle.
Fourier uniqueness kills both tensor components and, in the coupled
case, the lapse. Compactness of the remainder gives surjectivity.
The two mode hypotheses here are proved in `FirstMomentEquiv` and
`SecondMomentEquiv`.
-/

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Real Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

/-- Smooth pole-regular mode uniqueness for the PSub channel at fixed spin.
The quantifier includes zero and both signs of the even Fourier index. -/
def PSubModeUnique (b : ℝ) : Prop :=
  ∀ (k : ℤ) (q_p q_m : ℝ → ℂ),
      ContDiffOn ℝ smoothOrder q_p (Set.Icc (-1 : ℝ) 1) →
      ContDiffOn ℝ smoothOrder q_m (Set.Icc (-1 : ℝ) 1) →
      let m : ℤ := 2 * k
      let ap : ℝ → ℂ := fun z =>
        ((1 - z : ℝ) : ℂ) ^ (k + 1).natAbs * ((1 + z : ℝ) : ℂ) ^ (k - 1).natAbs * q_p z
      let am : ℝ → ℂ := fun z =>
        ((1 - z : ℝ) : ℂ) ^ (k - 1).natAbs * ((1 + z : ℝ) : ℂ) ^ (k + 1).natAbs * q_m z
      let c22 : ℝ → ℂ := fun z => (cylKerrG22_1D b z : ℂ) * (ap z + am z)
      let c23 : ℝ → ℂ := fun z => Complex.I * (cylKerrSdet b : ℂ) * (ap z - am z)
      let c33 : ℝ → ℂ := fun z => -(cylKerrG33_1D b z : ℂ) * (ap z + am z)
      let δJ_re := cylPSubInitJet b (azimModeRe m c22) (azimModeRe m c23) (azimModeRe m c33)
      let δJ_im := cylPSubInitJet b (azimModeIm m c22) (azimModeIm m c23) (azimModeIm m c33)
      (∀ z ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
        let w := mkVec4 0 1 z φ
        ((cylKerrG22_1D b z)⁻¹ * cylF5RHS b δJ_re w 0 -
          (cylKerrG33_1D b z)⁻¹ * cylF5RHS b δJ_re w 2 = 0 ∧
         cylF5RHS b δJ_re w 1 = 0) ∧
        ((cylKerrG22_1D b z)⁻¹ * cylF5RHS b δJ_im w 0 -
          (cylKerrG33_1D b z)⁻¹ * cylF5RHS b δJ_im w 2 = 0 ∧
         cylF5RHS b δJ_im w 1 = 0)) →
      ∀ z ∈ Set.Ioo (-1 : ℝ) 1, q_p z = 0 ∧ q_m z = 0

/-- Smooth pole-regular mode uniqueness for the QShear channel at fixed spin.
The quantifier includes zero and both signs of the even Fourier index. -/
def QShearModeUnique (b : ℝ) : Prop :=
  ∀ (k : ℤ) (q_p q_m q_ω : ℝ → ℂ),
      ContDiffOn ℝ smoothOrder q_p (Set.Icc (-1 : ℝ) 1) →
      ContDiffOn ℝ smoothOrder q_m (Set.Icc (-1 : ℝ) 1) →
      ContDiffOn ℝ smoothOrder q_ω (Set.Icc (-1 : ℝ) 1) →
      let m : ℤ := 2 * k
      let ap : ℝ → ℂ := fun z =>
        ((1 - z : ℝ) : ℂ) ^ (k + 1).natAbs * ((1 + z : ℝ) : ℂ) ^ (k - 1).natAbs * q_p z
      let am : ℝ → ℂ := fun z =>
        ((1 - z : ℝ) : ℂ) ^ (k - 1).natAbs * ((1 + z : ℝ) : ℂ) ^ (k + 1).natAbs * q_m z
      let cω : ℝ → ℂ := fun z => ((1 - z ^ 2 : ℝ) : ℂ) ^ k.natAbs * q_ω z
      let c22 : ℝ → ℂ := fun z => (cylKerrG22_1D b z : ℂ) * (ap z + am z)
      let c23 : ℝ → ℂ := fun z => Complex.I * (cylKerrSdet b : ℂ) * (ap z - am z)
      let c33 : ℝ → ℂ := fun z => -(cylKerrG33_1D b z : ℂ) * (ap z + am z)
      let δJs_re := cylQShearSym2InitJet b (azimModeRe m c22) (azimModeRe m c23) (azimModeRe m c33)
      let δJo_re := cylQShearOmegaInitJet b (azimModeRe m cω)
      let δJs_im := cylQShearSym2InitJet b (azimModeIm m c22) (azimModeIm m c23) (azimModeIm m c33)
      let δJo_im := cylQShearOmegaInitJet b (azimModeIm m cω)
      (∀ z ∈ Set.Ioo (-1 : ℝ) 1, ∀ (φ : ℝ) (i : Fin 3),
        let w := mkVec4 0 1 z φ
        cylF2RHS b δJs_re w i + cylF2RHS b δJo_re w i = 0 ∧
        cylF2RHS b δJs_im w i + cylF2RHS b δJo_im w i = 0) →
      ∀ z ∈ Set.Ioo (-1 : ℝ) 1, q_p z = 0 ∧ q_m z = 0 ∧ q_ω z = 0

/-- **Complete 1D Smooth Helicity-Mode Reduction of `ker (subextremalPSubCLM)`**:
To prove `x = 0` for `x ∈ ker (subextremalPSubCLM b hb s)`, it suffices to show that for every
even azimuthal harmonic `m = 2 * k` (`k : ℤ`), any pair of globally smooth quotients
`q_p, q_m ∈ C^∞([-1, 1], ℂ)` whose pole-weighted helicity amplitudes `(ap, am)` and reconstructed
tracefree metric perturbation `(c22, c23, c33)` satisfy the tracefree cylindrical Stage-5 ODE
vanishes on `(-1, 1)`. -/
theorem ker_subextremalPSubCLM_modes (b : ℝ) (hb : |b| < 1) (s : ℕ)
    (x : SphereEvenL2H (s + 8) × SphereEvenL2H (s + 8))
    (hx : subextremalPSubCLM b hb s x = 0)
    (hmode : PSubModeUnique b) :
    x = 0 := by
  obtain ⟨f₁, f₂, hf₁, hf₂, _, _, _, _, hpi, htr, hf5, hinj⟩ :=
    ker_subextremalPSubCLM_cylindrical b hb s x hx
  let W₀ := roundSpin2SynthSmooth f₁ f₂
  obtain ⟨_, _, _, hW_ht, hW_ch⟩ := roundSpin2SynthSmooth_props f₁ f₂ hf₁ hf₂
  let H₂ := unifPullSym2Smooth b W₀
  let Hc22 := cylPullH22 H₂ true
  let Hc23 := cylPullH23 H₂ true
  let Hc33 := cylPullH33 H₂ true
  obtain ⟨hcd22, hcd23, hcd33, _⟩ := contDiffOn_cylPullH_and_omega le_rfl H₂ f₁ true
  have hdep : ∀ {x' y' : Vec4}, x' 2 = y' 2 → x' 3 = y' 3 → _ := fun h2 h3 => cylPullH_and_omega_depend_23 H₂ f₁ true h2 h3
  obtain ⟨_, _, hinj22⟩ := cylMode1D_props hcd22 (fun _ _ h2 h3 => (hdep h2 h3).1) (fun w => (hpi w).1)
  obtain ⟨_, _, hinj23⟩ := cylMode1D_props hcd23 (fun _ _ h2 h3 => (hdep h2 h3).2.1) (fun w => (hpi w).2.1)
  have hmode_zero : ∀ k : ℤ, ∀ z ∈ Set.Ioo (-1 : ℝ) 1,
      cylMode1D (2 * k) Hc22 z = 0 ∧ cylMode1D (2 * k) Hc23 z = 0 := by
    intro k
    obtain ⟨_, _, _, _, _, _, htr_m, hf5_m⟩ := cylPSub_azimMode_zero_of_cyl b hb
      hcd22 hcd23 hcd33
      (fun _ _ h2 h3 => (hdep h2 h3).1)
      (fun _ _ h2 h3 => (hdep h2 h3).2.1)
      (fun _ _ h2 h3 => (hdep h2 h3).2.2.1)
      hpi htr hf5 k
    obtain ⟨q_p, q_m, _, hqp_cd, hqm_cd, _, hfac⟩ :=
      cylMode1D_helicity_and_omega_pole_factor b W₀ f₁ hW_ht hW_ch hf₁ k
    let m : ℤ := 2 * k
    let ap : ℝ → ℂ := fun z =>
      ((1 - z : ℝ) : ℂ) ^ (k + 1).natAbs * ((1 + z : ℝ) : ℂ) ^ (k - 1).natAbs * q_p z
    let am : ℝ → ℂ := fun z =>
      ((1 - z : ℝ) : ℂ) ^ (k - 1).natAbs * ((1 + z : ℝ) : ℂ) ^ (k + 1).natAbs * q_m z
    let c22' : ℝ → ℂ := fun z => (cylKerrG22_1D b z : ℂ) * (ap z + am z)
    let c23' : ℝ → ℂ := fun z => Complex.I * (cylKerrSdet b : ℂ) * (ap z - am z)
    let c33' : ℝ → ℂ := fun z => -(cylKerrG33_1D b z : ℂ) * (ap z + am z)
    have hc_eq : ∀ z ∈ Set.Ioo (-1 : ℝ) 1,
        cylMode1D m Hc22 z = c22' z ∧
        cylMode1D m Hc23 z = c23' z ∧
        cylMode1D m Hc33 z = c33' z := by
      intro z hz
      obtain ⟨hp_eq, hm_eq, _⟩ := hfac z hz
      have h1mz2 : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
      have hg22_ne : (cylKerrG22_1D b z : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (by unfold cylKerrG22_1D; positivity))
      have hsdet_ne : (cylKerrSdet b : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (by unfold cylKerrSdet; positivity))
      have he22 : cylMode1D m Hc22 z = c22' z := by
        dsimp only [c22', ap, am]
        rw [← hp_eq, ← hm_eq]
        field_simp [hg22_ne]; ring
      have he23 : cylMode1D m Hc23 z = c23' z := by
        have hdiff : ap z - am z =
            -Complex.I * ((cylKerrSdet b : ℂ)⁻¹ * cylMode1D m Hc23 z) := by
          dsimp only [ap, am]; rw [← hp_eq, ← hm_eq]; ring
        dsimp only [c23']; rw [hdiff]
        have h1 : Complex.I * (cylKerrSdet b : ℂ) *
            (-Complex.I * ((cylKerrSdet b : ℂ)⁻¹ * cylMode1D m Hc23 z)) =
            -(Complex.I ^ 2) * ((cylKerrSdet b : ℂ) * (cylKerrSdet b : ℂ)⁻¹) *
              cylMode1D m Hc23 z := by ring
        rw [h1, Complex.I_sq, mul_inv_cancel₀ hsdet_ne]; ring
      have he33 : cylMode1D m Hc33 z = c33' z := by
        have ht := htr_m z hz
        rw [he22] at ht
        dsimp only [c22', c33'] at ht ⊢
        apply mul_left_cancel₀ hg22_ne
        linear_combination ht
      exact ⟨he22, he23, he33⟩
    -- `cylF5RHS` depends only on values inside `cylBand4 = {|w 2| < 1}` where `cylMode1D m Hc = c'`:
    obtain ⟨hΩ, hg22_pos, hdet0⟩ := cylUnitKerrVacJet_pos_on_band b
    have hJ_bg := jetSmoothOnCyl_cylUnitKerrVacJet b hb
    obtain ⟨ec1, _, ec2, ec3, ec4, ec5⟩ :=
      genLinStages_eqOn_of_eqOn isOpen_cylBand4 mapsTo_projH4_cylBand4 hJ_bg hΩ hg22_pos hdet0
    have hjet_re : JetFieldEqOn cylBand4
        (cylPSubInitJet b (azimModeRe m c22') (azimModeRe m c23') (azimModeRe m c33'))
        (cylPSubInitJet b (azimModeRe m (cylMode1D m Hc22))
          (azimModeRe m (cylMode1D m Hc23)) (azimModeRe m (cylMode1D m Hc33))) := by
      apply mk_jetFieldEqOn; intro w hw
      have hw_ioo : w 2 ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp hw
      obtain ⟨e22, e23, e33⟩ := hc_eq (w 2) hw_ioo
      refine ⟨rfl, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;>
        simp only [cylPSubInitJet, azimModeRe, e22, e23, e33]
    have hjet_im : JetFieldEqOn cylBand4
        (cylPSubInitJet b (azimModeIm m c22') (azimModeIm m c23') (azimModeIm m c33'))
        (cylPSubInitJet b (azimModeIm m (cylMode1D m Hc22))
          (azimModeIm m (cylMode1D m Hc23)) (azimModeIm m (cylMode1D m Hc33))) := by
      apply mk_jetFieldEqOn; intro w hw
      have hw_ioo : w 2 ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp hw
      obtain ⟨e22, e23, e33⟩ := hc_eq (w 2) hw_ioo
      refine ⟨rfl, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;>
        simp only [cylPSubInitJet, azimModeIm, e22, e23, e33]
    have hf5_re_eq := ec5 (ec4 (ec3 (-unitKerrKappa b) (ec2 (-unitKerrKappa b)
      (ec1 (-2 * unitKerrKappa b) hjet_re))))
    have hf5_im_eq := ec5 (ec4 (ec3 (-unitKerrKappa b) (ec2 (-unitKerrKappa b)
      (ec1 (-2 * unitKerrKappa b) hjet_im))))
    have hq_zero := hmode k q_p q_m hqp_cd hqm_cd fun z hz φ => by
      have hw : mkVec4 0 1 z φ ∈ cylBand4 := by
        change |(mkVec4 0 1 z φ) 2| < 1; simpa [mkVec4_two, abs_lt] using hz
      have hre0 := hf5_re_eq (mkVec4 0 1 z φ) hw 0
      have hre1 := hf5_re_eq (mkVec4 0 1 z φ) hw 1
      have hre2 := hf5_re_eq (mkVec4 0 1 z φ) hw 2
      have him0 := hf5_im_eq (mkVec4 0 1 z φ) hw 0
      have him1 := hf5_im_eq (mkVec4 0 1 z φ) hw 1
      have him2 := hf5_im_eq (mkVec4 0 1 z φ) hw 2
      change cylF5RHS b (cylPSubInitJet b (azimModeRe m c22') (azimModeRe m c23') (azimModeRe m c33')) _ _ = cylF5RHS b _ _ _ at hre0 hre1 hre2
      change cylF5RHS b (cylPSubInitJet b (azimModeIm m c22') (azimModeIm m c23') (azimModeIm m c33')) _ _ = cylF5RHS b _ _ _ at him0 him1 him2
      change ((cylKerrG22_1D b z)⁻¹ * cylF5RHS b (cylPSubInitJet b (azimModeRe m c22') (azimModeRe m c23') (azimModeRe m c33')) (mkVec4 0 1 z φ) 0 -
          (cylKerrG33_1D b z)⁻¹ * cylF5RHS b (cylPSubInitJet b (azimModeRe m c22') (azimModeRe m c23') (azimModeRe m c33')) (mkVec4 0 1 z φ) 2 = 0 ∧
        cylF5RHS b (cylPSubInitJet b (azimModeRe m c22') (azimModeRe m c23') (azimModeRe m c33')) (mkVec4 0 1 z φ) 1 = 0) ∧
        ((cylKerrG22_1D b z)⁻¹ * cylF5RHS b (cylPSubInitJet b (azimModeIm m c22') (azimModeIm m c23') (azimModeIm m c33')) (mkVec4 0 1 z φ) 0 -
          (cylKerrG33_1D b z)⁻¹ * cylF5RHS b (cylPSubInitJet b (azimModeIm m c22') (azimModeIm m c23') (azimModeIm m c33')) (mkVec4 0 1 z φ) 2 = 0 ∧
        cylF5RHS b (cylPSubInitJet b (azimModeIm m c22') (azimModeIm m c23') (azimModeIm m c33')) (mkVec4 0 1 z φ) 1 = 0)
      rw [hre0, hre1, hre2, him0, him1, him2]
      exact hf5_m z hz φ
    intro z hz
    obtain ⟨hq_p0, hq_m0⟩ := hq_zero z hz
    obtain ⟨e22, e23, _⟩ := hc_eq z hz
    rw [e22, e23]
    dsimp [c22', c23', ap, am]
    rw [hq_p0, hq_m0]; simp
  exact hinj fun z hz φ =>
    ⟨hinj22 (fun k z' hz' => (hmode_zero k z' hz').1) z hz φ,
     hinj23 (fun k z' hz' => (hmode_zero k z' hz').2) z hz φ⟩

/-- **Complete 1D Smooth Helicity-Scalar Mode Reduction of `ker (subextremalQShearCLM)`**:
To prove `x = 0` for `x ∈ ker (subextremalQShearCLM b hb s)`, it suffices to show that for every
even azimuthal harmonic `m = 2 * k` (`k : ℤ`), any triple of globally smooth quotients
`q_p, q_m, q_ω ∈ C^∞([-1, 1], ℂ)` whose pole-weighted helicity-scalar amplitudes `(ap, am, cω)`
satisfy the cylindrical Stage-2 ODE vanishes on `(-1, 1)`. -/
theorem ker_subextremalQShearCLM_modes (b : ℝ) (hb : |b| < 1) (s : ℕ)
    (x : (SphereEvenL2H (s + 6) × SphereEvenL2H (s + 6)) × SphereEvenH (s + 4))
    (hx : subextremalQShearCLM b hb s x = 0)
    (hmode : QShearModeUnique b) :
    x = 0 := by
  obtain ⟨f₁, f₂, g₀, hf₁, hf₂, hg₀, _, _, _, _, hpi, htr, hf2, hinj⟩ :=
    ker_subextremalQShearCLM_cylindrical b hb s x hx
  let W₀ := roundSpin2SynthSmooth f₁ f₂
  obtain ⟨_, _, _, hW_ht, hW_ch⟩ := roundSpin2SynthSmooth_props f₁ f₂ hf₁ hf₂
  let H₁ := unifPullSym2Smooth b W₀
  let ω_in := (2 : ℝ) • unifPullScalarSmooth b g₀
  let Hc22 := cylPullH22 H₁ true
  let Hc23 := cylPullH23 H₁ true
  let Hc33 := cylPullH33 H₁ true
  let ωc := cylPullOmega ω_in true
  obtain ⟨hcd22, hcd23, hcd33, hcdω⟩ := contDiffOn_cylPullH_and_omega le_rfl H₁ ω_in true
  have hdep : ∀ {x' y' : Vec4}, x' 2 = y' 2 → x' 3 = y' 3 → _ := fun h2 h3 => cylPullH_and_omega_depend_23 H₁ ω_in true h2 h3
  obtain ⟨_, _, hinj22⟩ := cylMode1D_props hcd22 (fun _ _ h2 h3 => (hdep h2 h3).1) (fun w => (hpi w).1)
  obtain ⟨_, _, hinj23⟩ := cylMode1D_props hcd23 (fun _ _ h2 h3 => (hdep h2 h3).2.1) (fun w => (hpi w).2.1)
  obtain ⟨_, _, hinjω⟩ := cylMode1D_props hcdω (fun _ _ h2 h3 => (hdep h2 h3).2.2.2) (fun w => (hpi w).2.2.2)
  have hmode_zero : ∀ k : ℤ, ∀ z ∈ Set.Ioo (-1 : ℝ) 1,
      cylMode1D (2 * k) Hc22 z = 0 ∧
      cylMode1D (2 * k) Hc23 z = 0 ∧
      cylMode1D (2 * k) ωc z = 0 := by
    intro k
    obtain ⟨_, _, _, _, _, _, _, _, htr_m, hf2_m⟩ := cylQShear_azimMode_zero_of_cyl b hb
      hcd22 hcd23 hcd33 hcdω
      (fun _ _ h2 h3 => (hdep h2 h3).1)
      (fun _ _ h2 h3 => (hdep h2 h3).2.1)
      (fun _ _ h2 h3 => (hdep h2 h3).2.2.1)
      (fun _ _ h2 h3 => (hdep h2 h3).2.2.2)
      hpi htr hf2 k
    obtain ⟨q_p, q_m, q_ω, hqp_cd, hqm_cd, hqω_cd, hfac⟩ :=
      cylMode1D_helicity_and_omega_pole_factor b W₀ g₀ hW_ht hW_ch hg₀ k
    let m : ℤ := 2 * k
    let ap : ℝ → ℂ := fun z =>
      ((1 - z : ℝ) : ℂ) ^ (k + 1).natAbs * ((1 + z : ℝ) : ℂ) ^ (k - 1).natAbs * q_p z
    let am : ℝ → ℂ := fun z =>
      ((1 - z : ℝ) : ℂ) ^ (k - 1).natAbs * ((1 + z : ℝ) : ℂ) ^ (k + 1).natAbs * q_m z
    let cω' : ℝ → ℂ := fun z => ((1 - z ^ 2 : ℝ) : ℂ) ^ k.natAbs * q_ω z
    let c22' : ℝ → ℂ := fun z => (cylKerrG22_1D b z : ℂ) * (ap z + am z)
    let c23' : ℝ → ℂ := fun z => Complex.I * (cylKerrSdet b : ℂ) * (ap z - am z)
    let c33' : ℝ → ℂ := fun z => -(cylKerrG33_1D b z : ℂ) * (ap z + am z)
    have hc_eq : ∀ z ∈ Set.Ioo (-1 : ℝ) 1,
        cylMode1D m Hc22 z = c22' z ∧
        cylMode1D m Hc23 z = c23' z ∧
        cylMode1D m Hc33 z = c33' z ∧
        cylMode1D m ωc z = cω' z := by
      intro z hz
      obtain ⟨hp_eq, hm_eq, hω_eq⟩ := hfac z hz
      have h1mz2 : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
      have hg22_ne : (cylKerrG22_1D b z : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (by unfold cylKerrG22_1D; positivity))
      have hsdet_ne : (cylKerrSdet b : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (by unfold cylKerrSdet; positivity))
      have he22 : cylMode1D m Hc22 z = c22' z := by
        dsimp only [c22', ap, am]
        rw [← hp_eq, ← hm_eq]
        field_simp [hg22_ne]; ring
      have he23 : cylMode1D m Hc23 z = c23' z := by
        have hdiff : ap z - am z =
            -Complex.I * ((cylKerrSdet b : ℂ)⁻¹ * cylMode1D m Hc23 z) := by
          dsimp only [ap, am]; rw [← hp_eq, ← hm_eq]; ring
        dsimp only [c23']; rw [hdiff]
        have h1 : Complex.I * (cylKerrSdet b : ℂ) *
            (-Complex.I * ((cylKerrSdet b : ℂ)⁻¹ * cylMode1D m Hc23 z)) =
            -(Complex.I ^ 2) * ((cylKerrSdet b : ℂ) * (cylKerrSdet b : ℂ)⁻¹) *
              cylMode1D m Hc23 z := by ring
        rw [h1, Complex.I_sq, mul_inv_cancel₀ hsdet_ne]; ring
      have he33 : cylMode1D m Hc33 z = c33' z := by
        have ht := htr_m z hz
        rw [he22] at ht
        dsimp only [c22', c33'] at ht ⊢
        apply mul_left_cancel₀ hg22_ne
        linear_combination ht
      exact ⟨he22, he23, he33, hω_eq⟩
    obtain ⟨hΩ, hg22_pos, hdet0⟩ := cylUnitKerrVacJet_pos_on_band b
    have hJ_bg := jetSmoothOnCyl_cylUnitKerrVacJet b hb
    obtain ⟨ec1, ec2, _, _, _, _⟩ :=
      genLinStages_eqOn_of_eqOn isOpen_cylBand4 mapsTo_projH4_cylBand4 hJ_bg hΩ hg22_pos hdet0
    have hjets_re : JetFieldEqOn cylBand4
        (cylQShearSym2InitJet b (azimModeRe m c22') (azimModeRe m c23') (azimModeRe m c33'))
        (cylQShearSym2InitJet b (azimModeRe m (cylMode1D m Hc22))
          (azimModeRe m (cylMode1D m Hc23)) (azimModeRe m (cylMode1D m Hc33))) := by
      apply mk_jetFieldEqOn; intro w hw
      obtain ⟨e22, e23, e33, _⟩ := hc_eq (w 2) (abs_lt.mp hw)
      refine ⟨rfl, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;>
        simp only [cylQShearSym2InitJet, azimModeRe, e22, e23, e33]
    have hjeto_re : JetFieldEqOn cylBand4
        (cylQShearOmegaInitJet b (azimModeRe m cω'))
        (cylQShearOmegaInitJet b (azimModeRe m (cylMode1D m ωc))) := by
      apply mk_jetFieldEqOn; intro w hw
      obtain ⟨_, _, _, eω⟩ := hc_eq (w 2) (abs_lt.mp hw)
      refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      dsimp [cylQShearOmegaInitJet, azimModeRe]; rw [eω]
    have hjets_im : JetFieldEqOn cylBand4
        (cylQShearSym2InitJet b (azimModeIm m c22') (azimModeIm m c23') (azimModeIm m c33'))
        (cylQShearSym2InitJet b (azimModeIm m (cylMode1D m Hc22))
          (azimModeIm m (cylMode1D m Hc23)) (azimModeIm m (cylMode1D m Hc33))) := by
      apply mk_jetFieldEqOn; intro w hw
      obtain ⟨e22, e23, e33, _⟩ := hc_eq (w 2) (abs_lt.mp hw)
      refine ⟨rfl, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;>
        simp only [cylQShearSym2InitJet, azimModeIm, e22, e23, e33]
    have hjeto_im : JetFieldEqOn cylBand4
        (cylQShearOmegaInitJet b (azimModeIm m cω'))
        (cylQShearOmegaInitJet b (azimModeIm m (cylMode1D m ωc))) := by
      apply mk_jetFieldEqOn; intro w hw
      obtain ⟨_, _, _, eω⟩ := hc_eq (w 2) (abs_lt.mp hw)
      refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      dsimp [cylQShearOmegaInitJet, azimModeIm]; rw [eω]
    have hfs_re := ec2 (ec1 (-unitKerrKappa b) hjets_re)
    have hfo_re := ec2 (ec1 (-unitKerrKappa b) hjeto_re)
    have hfs_im := ec2 (ec1 (-unitKerrKappa b) hjets_im)
    have hfo_im := ec2 (ec1 (-unitKerrKappa b) hjeto_im)
    have hq_zero := hmode k q_p q_m q_ω hqp_cd hqm_cd hqω_cd fun z hz φ i => by
      have hw : mkVec4 0 1 z φ ∈ cylBand4 := by
        change |(mkVec4 0 1 z φ) 2| < 1; simpa [mkVec4_two, abs_lt] using hz
      have es_re := hfs_re (mkVec4 0 1 z φ) hw i
      have eo_re := hfo_re (mkVec4 0 1 z φ) hw i
      have es_im := hfs_im (mkVec4 0 1 z φ) hw i
      have eo_im := hfo_im (mkVec4 0 1 z φ) hw i
      change cylF2RHS b (cylQShearSym2InitJet b (azimModeRe m c22') (azimModeRe m c23') (azimModeRe m c33')) (mkVec4 0 1 z φ) i +
          cylF2RHS b (cylQShearOmegaInitJet b (azimModeRe m cω')) (mkVec4 0 1 z φ) i = 0 ∧
        cylF2RHS b (cylQShearSym2InitJet b (azimModeIm m c22') (azimModeIm m c23') (azimModeIm m c33')) (mkVec4 0 1 z φ) i +
          cylF2RHS b (cylQShearOmegaInitJet b (azimModeIm m cω')) (mkVec4 0 1 z φ) i = 0
      change cylF2RHS b _ _ _ = cylF2RHS b _ _ _ at es_re eo_re es_im eo_im
      rw [es_re, eo_re, es_im, eo_im]
      exact hf2_m z hz φ i
    intro z hz
    obtain ⟨hq_p0, hq_m0, hq_ω0⟩ := hq_zero z hz
    obtain ⟨e22, e23, _, eω⟩ := hc_eq z hz
    rw [e22, e23, eω]
    dsimp [c22', c23', cω', ap, am]
    rw [hq_p0, hq_m0, hq_ω0]; simp
  exact hinj fun z hz φ =>
    ⟨hinj22 (fun k z' hz' => (hmode_zero k z' hz').1) z hz φ,
     hinj23 (fun k z' hz' => (hmode_zero k z' hz').2.1) z hz φ,
     hinjω (fun k z' hz' => (hmode_zero k z' hz').2.2) z hz φ⟩

/-- The mode estimate is independent of the Sobolev index. -/
def pSubEquivOfModes (b : ℝ) (hb : |b| < 1) (s : ℕ) (h : PSubModeUnique b) :
    (SphereEvenL2H (s + 8) × SphereEvenL2H (s + 8)) ≃L[ℝ]
      (SphereEvenL2H s × SphereEvenL2H s) :=
  continuousLinearEquivOfCompactPerturbation
    (E := SphereEvenL2H (s + 8) × SphereEvenL2H (s + 8))
    (F := SphereEvenL2H s × SphereEvenL2H s) (pSubPrincipalEquiv s)
    (L := subextremalPSubCLM b hb s)
    (K := subextremalPSubCLM b hb s - (pSubPrincipalEquiv s).toContinuousLinearMap)
    (by abel)
    (isCompactOperator_subextremalPSubCLM_sub_principal b hb s)
    (fun x hx => ker_subextremalPSubCLM_modes b hb s x hx h)

@[simp] lemma pSubEquivOfModes_apply (b : ℝ) (hb : |b| < 1) (s : ℕ)
    (h : PSubModeUnique b) (x : (SphereEvenL2H (s + 8) × SphereEvenL2H (s + 8))) :
    pSubEquivOfModes b hb s h x = subextremalPSubCLM b hb s x := rfl

/-- The mode estimate is independent of the Sobolev index. -/
def qShearEquivOfModes (b : ℝ) (hb : |b| < 1) (s : ℕ) (h : QShearModeUnique b) :
    ((SphereEvenL2H (s + 6) × SphereEvenL2H (s + 6)) × SphereEvenH (s + 4)) ≃L[ℝ]
      ((SphereEvenL2H s × SphereEvenL2H s) × SphereEvenH (s + 2)) :=
  continuousLinearEquivOfCompactPerturbation
    (E := (SphereEvenL2H (s + 6) × SphereEvenL2H (s + 6)) × SphereEvenH (s + 4))
    (F := (SphereEvenL2H s × SphereEvenL2H s) × SphereEvenH (s + 2)) (qShearPrincipalEquiv s)
    (L := subextremalQShearCLM b hb s)
    (K := subextremalQShearCLM b hb s - (qShearPrincipalEquiv s).toContinuousLinearMap)
    (by abel)
    (isCompactOperator_subextremalQShearCLM_sub_principal b hb s)
    (fun x hx => ker_subextremalQShearCLM_modes b hb s x hx h)

@[simp] lemma qShearEquivOfModes_apply (b : ℝ) (hb : |b| < 1) (s : ℕ)
    (h : QShearModeUnique b) (x : ((SphereEvenL2H (s + 6) × SphereEvenL2H (s + 6)) × SphereEvenH (s + 4))) :
    qShearEquivOfModes b hb s h x = subextremalQShearCLM b hb s x := rfl

end TruthMines.SubextremalKerrHorizonGluing
