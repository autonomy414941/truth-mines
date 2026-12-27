/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingBeltCalculus5

@[expose] public noncomputable section

open Filter Finset Function intervalIntegral Matrix MeasureTheory Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

lemma pderiv5_spatial_of_zeroTime_eq_projBelt
    {S : CompactT2HorizonShell3} {g : Sym2Field5}
    {F : Vec5 → ℝ} (hF_sm : ContDiffOn ℝ (⊤ : ℕ∞) F (collarBeltRegSet5 S g))
    (hOpenReg : IsOpen (collarBeltRegSet5 S g))
    {f3 : Vec3 → ℝ} (hf3_sm : ContDiffOn ℝ (⊤ : ℕ∞) f3 beltDomain3)
    (heq : ∀ w ∈ collarBeltRegSet5 S g, w 1 = 0 → w 0=0 → F w = f3 (projBelt5_3 w))
    {z : Vec5} (hz : z ∈ collarBeltRegSet5 S g) (hz1 : z 1 = 0) (hz0 : z 0=0) (c : Fin 3) :
    pderiv5 (spatialIdx5 c) F z = pderiv3 c f3 (projBelt5_3 z) := by
  have hd5 : HasDerivAt (fun t : ℝ => F (z + t • basisVec5 (spatialIdx5 c)))
      (pderiv5 (spatialIdx5 c) F z) 0 :=
    hasDerivAt_along_basis5 hOpenReg hF_sm hz (spatialIdx5 c)
  let x := projBelt5_3 z
  have hx : x ∈ beltDomain3 := by simpa [x, projBelt5_3, beltDomain3, mkVec3] using hz.1.2
  have hd3 : HasDerivAt (fun t : ℝ => f3 (x + t • basisVec3 c)) (pderiv3 c f3 x) 0 :=
    hasDerivAt_along_basis3 hf3_sm hx c
  have hOpen_t : IsOpen {t : ℝ | z + t • basisVec5 (spatialIdx5 c) ∈ collarBeltRegSet5 S g} :=
    hOpenReg.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have h0_mem : (0 : ℝ) ∈ {t : ℝ | z + t • basisVec5 (spatialIdx5 c) ∈ collarBeltRegSet5 S g} := by
    simpa using hz
  have hev : (fun t : ℝ => F (z + t • basisVec5 (spatialIdx5 c))) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ => f3 (x + t • basisVec3 c) := by
    filter_upwards [hOpen_t.mem_nhds h0_mem] with t ht
    have ht1 : (z + t • basisVec5 (spatialIdx5 c)) 1 = 0 := by
      fin_cases c <;> simp [spatialIdx5, basisVec5, EuclideanSpace.single, hz1]
    have hpr : projBelt5_3 (z + t • basisVec5 (spatialIdx5 c)) = x + t • basisVec3 c := by
      ext a
      fin_cases c <;> fin_cases a <;>
        simp [projBelt5_3, x, mkVec3, spatialIdx5, basisVec5, basisVec3, EuclideanSpace.single]
    have ht0 : (z+t • basisVec5 (spatialIdx5 c)) 0=0 := by
      fin_cases c <;> simp [spatialIdx5,basisVec5,EuclideanSpace.single,hz0]
    rw [heq _ ht ht1 ht0, hpr]
  exact (hd5.congr_of_eventuallyEq hev.symm).unique hd3

lemma embedBelt_eq_zeroTime {z : Vec5} (hz0 : z 0=0) (hz1 : z 1=0) :
    embedBelt3_5CLM (projBelt5_3 z)=z := by
  rw [embedBelt3_5CLM_eq_mkVec5]
  ext i
  fin_cases i <;> simp [projBelt5_3,mkVec3,mkVec5,hz0,hz1]

def nativeTwist (S : CompactT2HorizonShell3) (g : Sym2Field5) (x : Vec3) (a : Fin 3) : ℝ :=
  beltBeta S g a x

lemma nativeTwist_smooth {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) (a : Fin 3) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => nativeTwist S g x a) beltDomain3 := beltBeta_smooth D a

def nativeTwistUpper (S : CompactT2HorizonShell3) (g : Sym2Field5) (x : Vec3) (c : Fin 3) : ℝ :=
  ∑ d : Fin 3, (S.sectionChartMetric3 g x)⁻¹ c d * nativeTwist S g x d

def nativeHorizonTensor (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (x : Vec3) (a b : Fin 3) : ℝ :=
  ricci3 (S.sectionChartMetric3 g) x a b -
  (1/2:ℝ)*(covDerivCovec3 (S.sectionChartMetric3 g) (nativeTwist S g) x a b+
    covDerivCovec3 (S.sectionChartMetric3 g) (nativeTwist S g) x b a) -
  (1/2:ℝ)*nativeTwist S g x a*nativeTwist S g x b

lemma pderiv5_one_collarBeltMetric5_spatial_zero_eq
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (_D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {z : Vec5} (_hz : z∈collarBeltBox5 S) (hz1 : z 1=0) (hz0 : z 0=0) (a : Fin 3) :
    pderiv5 1 (fun w => collarBeltMetric5 S g w (spatialIdx5 a) 0) z=
      -nativeTwist S g (projBelt5_3 z) a := by
  unfold nativeTwist beltBeta
  rw [embedBelt_eq_zeroTime hz0 hz1,neg_neg]

lemma pderiv5_one_collarBeltMetric5_zero_spatial_eq
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {z : Vec5} (hz : z∈collarBeltBox5 S) (hz1 : z 1=0) (hz0 : z 0=0) (a : Fin 3) :
    pderiv5 1 (fun w => collarBeltMetric5 S g w 0 (spatialIdx5 a)) z=
      -nativeTwist S g (projBelt5_3 z) a := by
  rw [← pderiv5_one_collarBeltMetric5_spatial_zero_eq D hz hz1 hz0 a]
  apply pderiv5_congr_nhds
  filter_upwards [(isOpen_collarBeltBox5 S).mem_nhds hz] with w hw
  exact (collarBeltMetric5_isSymm S (fun x hx => (D.vacuum.lorentzian x hx).isSymm) hw).apply _ _

lemma sectionChartMetric3_smooth
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) (a b : Fin 3) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => S.sectionChartMetric3 g x a b) beltDomain3 :=
  ((contDiffOn_collarBeltMetric5 S D.vacuum.smooth (spatialIdx5 a) (spatialIdx5 b)).comp
      embedBelt3_5CLM.contDiff.contDiffOn (fun _ hx => (embedBelt3_5_mem_collarBeltRegSet5 D hx).1.1)).congr
      fun _x hx => sectionChartMetric3_eq_collarBeltMetric5 S g hx a b

lemma sectionChartMetric3_matches_zeroTime
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {z : Vec5}
    (hz : z∈collarBeltRegSet5 S g) (hz1 : z 1=0) (hz0 : z 0=0) (a b : Fin 3) :
    collarBeltMetric5 S g z (spatialIdx5 a) (spatialIdx5 b) =
      S.sectionChartMetric3 g (projBelt5_3 z) a b := by
  have hx : projBelt5_3 z∈beltDomain3 := hz.1.2
  rw [sectionChartMetric3_eq_collarBeltMetric5 S g hx,embedBelt_eq_zeroTime hz0 hz1]

lemma sectionChartMetric3_isSymm
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {x : Vec3} (hx : x ∈ beltDomain3) :
    (S.sectionChartMetric3 g x).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply]
  rw [sectionChartMetric3_eq_collarBeltMetric5 S g hx b a,
      sectionChartMetric3_eq_collarBeltMetric5 S g hx a b]
  have hsym := collarBeltMetric5_isSymm S
    (fun z hz => (D.vacuum.lorentzian z hz).isSymm)
    (embedBelt3_5_mem_collarBeltRegSet5 D hx).1.1
  exact congr_fun (congr_fun hsym (spatialIdx5 a)) (spatialIdx5 b)

lemma collarBeltMetric5_horizon_inv_spatial_eq
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {z : Vec5} (hz : z ∈ collarBeltRegSet5 S g) (hz1 : z 1 = 0) (hz0 : z 0=0) (a b : Fin 3) :
    (collarBeltMetric5 S g z)⁻¹ (spatialIdx5 a) (spatialIdx5 b) =
      (S.sectionChartMetric3 g (projBelt5_3 z))⁻¹ a b := by
  have hx : projBelt5_3 z ∈ beltDomain3 := by
    simpa [projBelt5_3, beltDomain3, mkVec3] using hz.1.2
  have hγ_eq : (fun c d : Fin 3 => collarBeltMetric5 S g z (spatialIdx5 c) (spatialIdx5 d)) =
      S.sectionChartMetric3 g (projBelt5_3 z) := by
    ext c d
    exact sectionChartMetric3_matches_zeroTime hz hz1 hz0 c d
  rw [collarBeltMetric5_inv_eq D hz, hγ_eq]
  fin_cases a <;> fin_cases b <;> rfl

lemma sectionChartMetric3_det_ne_zero
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {x : Vec3} (hx : x ∈ beltDomain3) :
    (S.sectionChartMetric3 g x).det ≠ 0 := by
  obtain ⟨hw_reg, hw1⟩ := embedBelt3_5_mem_collarBeltRegSet5 D hx
  let M := collarBeltMetric5 S g (embedBelt3_5CLM x)
  have hMMi : M * M⁻¹ = 1 :=
    Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hw_reg.2)
  obtain ⟨_, h0a, _⟩ := collarBeltMetric5_horizon_zero_entries D hw_reg.1 hw1
  obtain ⟨_, _, _, h1a⟩ := collarBeltMetric5_one_entries D hw_reg.1
  have hsym := collarBeltMetric5_isSymm S
    (fun z hz => (D.vacuum.lorentzian z hz).isSymm) hw_reg.1
  have hγ_mul : S.sectionChartMetric3 g x * (S.sectionChartMetric3 g x)⁻¹ = 1 := by
    ext a c
    have hm := congr_fun (congr_fun hMMi (spatialIdx5 a)) (spatialIdx5 c)
    rw [Matrix.mul_apply, Fin.sum_univ_five] at hm
    have hM_a0 : M (spatialIdx5 a) 0 = 0 := by
      have hs := congr_fun (congr_fun hsym 0) (spatialIdx5 a)
      simpa [Matrix.transpose_apply, M] using hs.trans (h0a a)
    have hM_a1 : M (spatialIdx5 a) 1 = 0 := h1a.2 a
    rw [hM_a0, hM_a1, zero_mul, zero_mul, zero_add, zero_add] at hm
    have hpr : projBelt5_3 (embedBelt3_5CLM x) = x := projBelt5_3_embedBelt3_5 x
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    have hrew : ∀ b : Fin 3,
        S.sectionChartMetric3 g x a b * (S.sectionChartMetric3 g x)⁻¹ b c =
          M (spatialIdx5 a) (spatialIdx5 b) * M⁻¹ (spatialIdx5 b) (spatialIdx5 c) := fun b => by
      rw [sectionChartMetric3_eq_collarBeltMetric5 S g hx a b,
          collarBeltMetric5_horizon_inv_spatial_eq D hw_reg hw1 (by simp [embedBelt3_5CLM_eq_mkVec5,mkVec5]) b c, hpr]
    rw [hrew 0, hrew 1, hrew 2]
    have h1_eq : (1 : Matrix (Fin 5) (Fin 5) ℝ) (spatialIdx5 a) (spatialIdx5 c) =
        (1 : Matrix (Fin 3) (Fin 3) ℝ) a c := by
      fin_cases a <;> fin_cases c <;> simp [spatialIdx5, Matrix.one_apply]
    simpa [spatialIdx5, h1_eq] using hm
  have hdet1 : (S.sectionChartMetric3 g x).det * (S.sectionChartMetric3 g x)⁻¹.det = 1 := by
    rw [← Matrix.det_mul, hγ_mul, Matrix.det_one]
  exact left_ne_zero_of_mul_eq_one hdet1

lemma christoffel5_horizon_spatial_eq_christoffel3
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {z : Vec5} (hz : z ∈ collarBeltRegSet5 S g) (hz1 : z 1 = 0) (hz0 : z 0=0) (e c d : Fin 3) :
    christoffel5 (collarBeltMetric5 S g) z (spatialIdx5 e) (spatialIdx5 c) (spatialIdx5 d) =
      christoffel3 (S.sectionChartMetric3 g) (projBelt5_3 z) e c d := by
  have hOpenReg : IsOpen (collarBeltRegSet5 S g) := isOpen_collarBeltRegSet5 S D.vacuum.smooth
  have hG_sm : ∀ μ ν : Fin 5,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun w => collarBeltMetric5 S g w μ ν) (collarBeltRegSet5 S g) :=
    fun μ ν => (contDiffOn_collarBeltMetric5 S D.vacuum.smooth μ ν).mono (fun _ h => h.1)
  obtain ⟨_, _, _, hie1, hie0⟩ := collarBeltMetric5_inv_horizon_entries D hz hz1
  have hp_sp : ∀ p q r : Fin 3,
      pderiv5 (spatialIdx5 p)
        (fun w => collarBeltMetric5 S g w (spatialIdx5 q) (spatialIdx5 r)) z =
      pderiv3 p (fun x => S.sectionChartMetric3 g x q r) (projBelt5_3 z) := fun p q r =>
    pderiv5_spatial_of_zeroTime_eq_projBelt (hG_sm (spatialIdx5 q) (spatialIdx5 r)) hOpenReg
      (sectionChartMetric3_smooth D q r)
      (fun w hw hw1 hw0 => sectionChartMetric3_matches_zeroTime hw hw1 hw0 q r)
      hz hz1 hz0 p
  unfold christoffel5 christoffel3 Coordinate.christoffel
  rw [Fin.sum_univ_five, Fin.sum_univ_three, hie0 e, hie1 e, zero_mul, zero_mul, zero_add, zero_add]
  have hi : ∀ f : Fin 3,
      (collarBeltMetric5 S g z)⁻¹ (spatialIdx5 e) (spatialIdx5 f) =
        (S.sectionChartMetric3 g (projBelt5_3 z))⁻¹ e f :=
    fun f => collarBeltMetric5_horizon_inv_spatial_eq D hz hz1 hz0 e f
  simp only [show (2 : Fin 5) = spatialIdx5 0 from rfl,
    show (3 : Fin 5) = spatialIdx5 1 from rfl,
    show (4 : Fin 5) = spatialIdx5 2 from rfl,
    hi 0, hi 1, hi 2, hp_sp]

lemma contDiffOn_christoffel3_section
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) (e c d : Fin 3) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => christoffel3 (S.sectionChartMetric3 g) x e c d) beltDomain3 :=
  Coordinate.smooth_christoffel basisVec3 isOpen_beltDomain3
    (fun a b => sectionChartMetric3_smooth D a b)
    (fun _ hx => sectionChartMetric3_det_ne_zero D hx) e c d

lemma pderiv5_one_inv_one_row_col_horizon
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {z : Vec5} (hz : z ∈ collarBeltRegSet5 S g) (hz1 : z 1 = 0) (hz0 : z 0=0) :
    pderiv5 1 (fun w => (collarBeltMetric5 S g w)⁻¹ 1 1) z = -pderiv5 1 (fun w => collarBeltMetric5 S g w 0 0) z ∧
    (∀ e : Fin 3,
      pderiv5 1 (fun w => (collarBeltMetric5 S g w)⁻¹ 1 (spatialIdx5 e)) z =
        nativeTwistUpper S g (projBelt5_3 z) e) ∧
    (∀ e : Fin 3,
      pderiv5 1 (fun w => (collarBeltMetric5 S g w)⁻¹ (spatialIdx5 e) 1) z =
        nativeTwistUpper S g (projBelt5_3 z) e) := by
  let G := collarBeltMetric5 S g
  have hOpenReg : IsOpen (collarBeltRegSet5 S g) := isOpen_collarBeltRegSet5 S D.vacuum.smooth
  have hG_sm : ∀ μ ν : Fin 5,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun w => G w μ ν) (collarBeltRegSet5 S g) :=
    fun μ ν => (contDiffOn_collarBeltMetric5 S D.vacuum.smooth μ ν).mono (fun _ h => h.1)
  have hinv_sm : ∀ μ ν : Fin 5,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun w => (G w)⁻¹ μ ν) (collarBeltRegSet5 S g) :=
    fun μ ν => Coordinate.smooth_inv hG_sm (fun _ hw => hw.2) μ ν
  obtain ⟨_, h0a, _⟩ := collarBeltMetric5_horizon_zero_entries D hz.1 hz1
  obtain ⟨_, _, _, hia1, _⟩ := collarBeltMetric5_inv_horizon_entries D hz hz1
  have hx : projBelt5_3 z ∈ beltDomain3 := by
    simpa [projBelt5_3, beltDomain3, mkVec3] using hz.1.2
  have hγ_inv_symm : (S.sectionChartMetric3 g (projBelt5_3 z))⁻¹.IsSymm :=
    (sectionChartMetric3_isSymm D hx).inv
  -- 1. `∂_1 (G⁻¹)_{1 1}(z) = 0`:
  have h11 : pderiv5 1 (fun w => (G w)⁻¹ 1 1) z = -pderiv5 1 (fun w => G w 0 0) z := by
    have hev : (fun w => (G w)⁻¹ 1 1) =ᶠ[𝓝 z]
        fun w => - G w 0 0 - ∑ c : Fin 3, G w 0 (spatialIdx5 c) * (G w)⁻¹ (spatialIdx5 c) 1 := by
      filter_upwards [hOpenReg.mem_nhds hz] with w hw
      rw [collarBeltMetric5_inv_eq D hw]
      simp only [Fin.sum_univ_three, gncBlockInvMat5, spatialIdx5, Fin.isValue]
      ring
    have hd00 : DifferentiableAt ℝ (fun w => G w 0 0) z :=
      ((hG_sm 0 0).contDiffAt (hOpenReg.mem_nhds hz)).differentiableAt (by simp)
    have hdc : ∀ c ∈ (Finset.univ : Finset (Fin 3)),
        DifferentiableAt ℝ (fun w => G w 0 (spatialIdx5 c) * (G w)⁻¹ (spatialIdx5 c) 1) z :=
      fun c _ =>
        (((hG_sm 0 (spatialIdx5 c)).contDiffAt (hOpenReg.mem_nhds hz)).differentiableAt (by simp)).mul
        (((hinv_sm (spatialIdx5 c) 1).contDiffAt (hOpenReg.mem_nhds hz)).differentiableAt (by simp))
    have hsum0 : pderiv5 1
        (fun w => ∑ c : Fin 3, G w 0 (spatialIdx5 c) * (G w)⁻¹ (spatialIdx5 c) 1) z = 0 := by
      rw [pderiv5_sum Finset.univ hdc 1]
      refine Finset.sum_eq_zero fun c _ => ?_
      exact pderiv5_mul_eq_zero_of_both_zero
        (((hG_sm 0 (spatialIdx5 c)).contDiffAt (hOpenReg.mem_nhds hz)).differentiableAt (by simp))
        (((hinv_sm (spatialIdx5 c) 1).contDiffAt (hOpenReg.mem_nhds hz)).differentiableAt (by simp))
        (h0a c) (hia1 c) 1
    rw [pderiv5_congr_nhds hev 1,
        pderiv5_sub (f₁ := fun w => - G w 0 0)
          (f₂ := fun w => ∑ c : Fin 3, G w 0 (spatialIdx5 c) * (G w)⁻¹ (spatialIdx5 c) 1)
          hd00.neg (DifferentiableAt.fun_sum hdc) 1,
        hsum0]
    have hneg : pderiv5 1 (fun w => - G w 0 0) z = - pderiv5 1 (fun w => G w 0 0) z := by
      simpa using pderiv5_const_mul (-1) hd00 1
    rw [hneg]
    ring
  -- 2. `∂_1 (G⁻¹)_{1, e+2}(z) = b^e`:
  have h1e : ∀ e : Fin 3,
      pderiv5 1 (fun w => (G w)⁻¹ 1 (spatialIdx5 e)) z =
        nativeTwistUpper S g (projBelt5_3 z) e := by
    intro e
    have hev : (fun w => (G w)⁻¹ 1 (spatialIdx5 e)) =ᶠ[𝓝 z]
        fun w => ∑ f : Fin 3, (- G w 0 (spatialIdx5 f)) *
          (G w)⁻¹ (spatialIdx5 f) (spatialIdx5 e) := by
      filter_upwards [hOpenReg.mem_nhds hz] with w hw
      dsimp only [G]
      rw [collarBeltMetric5_inv_eq D hw]
      fin_cases e <;>
        (simp only [Fin.sum_univ_three, gncBlockInvMat5, spatialIdx5, Fin.isValue]; ring)
    have hdf : ∀ f ∈ (Finset.univ : Finset (Fin 3)),
        DifferentiableAt ℝ
          (fun w => (- G w 0 (spatialIdx5 f)) * (G w)⁻¹ (spatialIdx5 f) (spatialIdx5 e)) z :=
      fun f _ =>
        ((((hG_sm 0 (spatialIdx5 f)).contDiffAt (hOpenReg.mem_nhds hz)).differentiableAt
          (by simp)).neg).mul
        (((hinv_sm (spatialIdx5 f) (spatialIdx5 e)).contDiffAt
          (hOpenReg.mem_nhds hz)).differentiableAt (by simp))
    rw [pderiv5_congr_nhds hev 1, pderiv5_sum Finset.univ hdf 1]
    unfold nativeTwistUpper
    refine Finset.sum_congr rfl fun f _ => ?_
    have hd1 : DifferentiableAt ℝ (fun w => - G w 0 (spatialIdx5 f)) z :=
      (((hG_sm 0 (spatialIdx5 f)).contDiffAt (hOpenReg.mem_nhds hz)).differentiableAt (by simp)).neg
    have hd2 : DifferentiableAt ℝ (fun w => (G w)⁻¹ (spatialIdx5 f) (spatialIdx5 e)) z :=
      ((hinv_sm (spatialIdx5 f) (spatialIdx5 e)).contDiffAt (hOpenReg.mem_nhds hz)).differentiableAt
        (by simp)
    rw [pderiv5_mul (f₁ := fun w => - G w 0 (spatialIdx5 f))
        (f₂ := fun w => (G w)⁻¹ (spatialIdx5 f) (spatialIdx5 e)) hd1 hd2 1]
    have hzero : - G z 0 (spatialIdx5 f) = 0 := by dsimp only [G]; rw [h0a f]; ring
    have hp1 : pderiv5 1 (fun w => - G w 0 (spatialIdx5 f)) z =
        nativeTwist S g (projBelt5_3 z) f := by
      have hneg := pderiv5_const_mul (-1)
        (((hG_sm 0 (spatialIdx5 f)).contDiffAt (hOpenReg.mem_nhds hz)).differentiableAt (by simp)) 1
      have hfn : (fun w => (-1 : ℝ) * G w 0 (spatialIdx5 f)) = fun w => - G w 0 (spatialIdx5 f) := by
        ext w; ring
      rw [← hfn, hneg]
      dsimp only [G]
      rw [pderiv5_one_collarBeltMetric5_zero_spatial_eq D hz.1 hz1 hz0 f]
      ring
    rw [hzero, zero_mul, add_zero, hp1]
    dsimp only [G]
    rw [collarBeltMetric5_horizon_inv_spatial_eq D hz hz1 hz0 f e]
    have hsym_ef : (S.sectionChartMetric3 g (projBelt5_3 z))⁻¹ f e =
        (S.sectionChartMetric3 g (projBelt5_3 z))⁻¹ e f := by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hγ_inv_symm e) f
    rw [hsym_ef]; ring
  -- 3. `∂_1 (G⁻¹)_{e+2, 1}(z) = b^e` by symmetry of `G⁻¹`:
  have he1 : ∀ e : Fin 3,
      pderiv5 1 (fun w => (G w)⁻¹ (spatialIdx5 e) 1) z =
        nativeTwistUpper S g (projBelt5_3 z) e := by
    intro e
    have hev : (fun w => (G w)⁻¹ (spatialIdx5 e) 1) =ᶠ[𝓝 z]
        fun w => (G w)⁻¹ 1 (spatialIdx5 e) := by
      filter_upwards [hOpenReg.mem_nhds hz] with w hw
      have hs := (collarBeltMetric5_isSymm S
        (fun x hx => (D.vacuum.lorentzian x hx).isSymm) hw.1).inv
      simpa [Matrix.transpose_apply, G] using congr_fun (congr_fun hs 1) (spatialIdx5 e)
    rw [pderiv5_congr_nhds hev 1, h1e e]
  exact ⟨h11, h1e, he1⟩


end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
