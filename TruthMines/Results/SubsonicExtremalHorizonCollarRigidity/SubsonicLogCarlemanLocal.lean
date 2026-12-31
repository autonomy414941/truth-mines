/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogCarlemanSystem
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicCylinderExtension

/-!
# Local compact tests and the literal coefficient paste

The local coefficients are extended only outside a neighborhood
of the compact spatial support of the test. The skew integration
identities retain their exact global radial/tangential constraints.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix MeasureTheory
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

/-- The true coefficient paste is constant off the open cylinder. -/
lemma cylCoefficientPaste_of_outside {W:Set E4} {χ:E4→ℝ}
    (hχW:tsupport χ⊆W) (f:E→ℝ) (b:ℝ) {z:E} (hz:proj4 z∉W) :
    cylCoefficientPaste χ f b z=b := by
  have hχ0:χ (proj4 z)=0:= by
    by_contra h
    exact hz (hχW (subset_closure (show proj4 z∈Function.support χ from h)))
  simp [cylCoefficientPaste,hχ0]

/-- Simultaneous extension of the wave coefficients on a compact
local cylinder. The density remains positive and stationary, and
the exact radial-column and tangential-principal constraints
remain true globally. -/
theorem exists_cylLocalWaveCoefficients {P:ℝ} {W K:Set E4}
    (hW:IsOpen W) (hK:IsCompact K) (hKW:K⊆W)
    {μ:E→ℝ} {X T:E→E} {J Q:MetricField}
    (hμ:ContDiffOn ℝ ∞ μ (proj4 ⁻¹' W))
    (hμstat:∀ v:ℝ,∀ y∈W,μ (embed4 v y)=μ (embed4 0 y))
    (hμpos:∀ z:E,proj4 z∈W→0<μ z)
    (hX:∀ i,ContDiffOn ℝ ∞ (fun z=>X z i) (proj4 ⁻¹' W))
    (hXper:∀ i v,∀ y∈W,X (embed4 (v+P) y) i=X (embed4 v y) i)
    (hx:∀ z:E,proj4 z∈W→X z 1=1)
    (hT:∀ i,ContDiffOn ℝ ∞ (fun z=>T z i) (proj4 ⁻¹' W))
    (hTper:∀ i v,∀ y∈W,T (embed4 (v+P) y) i=T (embed4 v y) i)
    (hJ:∀ i j,ContDiffOn ℝ ∞ (fun z=>J z i j) (proj4 ⁻¹' W))
    (hJper:∀ i j v,∀ y∈W,J (embed4 (v+P) y) i j=J (embed4 v y) i j)
    (hJs:∀ z:E,proj4 z∈W→(J z).IsSymm)
    (hj:∀ z:E,proj4 z∈W→∀ i:I,J z i 1=0)
    (hQ:∀ i j,ContDiffOn ℝ ∞ (fun z=>Q z i j) (proj4 ⁻¹' W))
    (hQper:∀ i j v,∀ y∈W,Q (embed4 (v+P) y) i j=Q (embed4 v y) i j) :
    ∃ (V:Set E4) (μ':E→ℝ) (X' T':E→E) (J' Q':MetricField),
      IsOpen V ∧ K⊆V ∧ V⊆W ∧ CylCoeff P μ' ∧ (∀ z,0<μ' z) ∧
      (∀ v:ℝ,∀ y:E4,μ' (embed4 v y)=μ' (embed4 0 y)) ∧
      (∀ i,CylCoeff P (fun z=>X' z i)) ∧ (∀ z,X' z 1=1) ∧
      (∀ i,CylCoeff P (fun z=>T' z i)) ∧
      (∀ i j,CylCoeff P (fun z=>J' z i j)) ∧ (∀ z,(J' z).IsSymm) ∧
      (∀ z i,J' z i 1=0) ∧ (∀ i j,CylCoeff P (fun z=>Q' z i j)) ∧
      EqOn μ' μ (proj4 ⁻¹' V) ∧ EqOn X' X (proj4 ⁻¹' V) ∧
      EqOn T' T (proj4 ⁻¹' V) ∧ EqOn J' J (proj4 ⁻¹' V) ∧ EqOn Q' Q (proj4 ⁻¹' V) := by
  obtain ⟨V,χ,hV,hKV,hχ,hχW,hrange,h1⟩:=exists_cyl_spatial_cutoff hW hK hKW
  have hVW:V⊆W := by
    intro y hy
    exact hχW (subset_closure (show y∈Function.support χ from (by change χ y≠0;rw [h1 y hy];norm_num)))
  let μ':E→ℝ:=cylCoefficientPaste χ μ 1
  let X':E→E:=fun z i=>cylCoefficientPaste χ (fun y=>X y i) (e 1 i) z
  let T':E→E:=fun z i=>cylCoefficientPaste χ (fun y=>T y i) 0 z
  let J':MetricField:=fun z i j=>cylCoefficientPaste χ (fun y=>J y i j) 0 z
  let Q':MetricField:=fun z i j=>cylCoefficientPaste χ (fun y=>Q y i j) 0 z
  have hμper (v:ℝ) (y:E4) (hy:y∈W):μ (embed4 (v+P) y)=μ (embed4 v y) :=
    (hμstat (v+P) y hy).trans (hμstat v y hy).symm
  refine ⟨V,μ',X',T',J',Q',hV,hKV,hVW,
    cylCoefficientPaste_coeff hW hχ hχW hμ hμper 1,
    cylCoefficientPaste_pos hrange hχW hμpos (by norm_num), ?_,
    (fun i=>cylCoefficientPaste_coeff hW hχ hχW (hX i) (hXper i) _), ?_,
    (fun i=>cylCoefficientPaste_coeff hW hχ hχW (hT i) (hTper i) 0),
    (fun i j=>cylCoefficientPaste_coeff hW hχ hχW (hJ i j) (hJper i j) 0), ?_, ?_,
    (fun i j=>cylCoefficientPaste_coeff hW hχ hχW (hQ i j) (hQper i j) 0),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro v y
    by_cases hy:y∈W
    · simp [μ',cylCoefficientPaste,proj4_embed4,hμstat v y hy]
    · rw [show μ' (embed4 v y)=1 from cylCoefficientPaste_of_outside hχW μ 1 (by simpa using hy),
        show μ' (embed4 0 y)=1 from cylCoefficientPaste_of_outside hχW μ 1 (by simpa using hy)]
  · intro z
    by_cases hz:proj4 z∈W
    · simp [X',cylCoefficientPaste,hx z hz,e]
    · simpa [X',e] using cylCoefficientPaste_of_outside hχW (fun y=>X y 1) (e 1 1) hz
  · intro z
    ext i j
    change J' z j i=J' z i j
    by_cases hz:proj4 z∈W
    · simp [J',cylCoefficientPaste,show J z j i=J z i j from congrFun (congrFun (hJs z hz) i) j]
    · rw [show J' z j i=0 from cylCoefficientPaste_of_outside hχW _ _ hz,
        show J' z i j=0 from cylCoefficientPaste_of_outside hχW _ _ hz]
  · intro z i
    by_cases hz:proj4 z∈W
    · simp [J',cylCoefficientPaste,hj z hz i]
    · exact cylCoefficientPaste_of_outside hχW _ _ hz
  · intro z hz
    simp [μ',cylCoefficientPaste,h1 _ hz]
  · intro z hz
    funext i
    simp [X',cylCoefficientPaste,h1 _ hz]
  · intro z hz
    funext i
    simp [T',cylCoefficientPaste,h1 _ hz]
  · intro z hz
    ext i j
    simp [J',cylCoefficientPaste,h1 _ hz]
  · intro z hz
    ext i j
    simp [Q',cylCoefficientPaste,h1 _ hz]

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
