/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.RotatingDegenerateHawkingRigidity.BoostedCollarWaveCoeffs
import TruthMines.Core.Geometry.Lorentzian.CoordinateMixedTensorPullback

/-!
The native four-dimensional covariant derivatives of mixed tensors
with zero through four lower slots are the respective finite-rank instances of the shared
coordinate tensor pullback. The native slot order and original
pointwise nonsingularity hypotheses are unchanged.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Finset Function Matrix Set
open scoped BigOperators ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.RotatingDegenerateHawkingRigidity

lemma contDiffOn_jacobianMat4 {V : Set Vec4} (hOpenV : IsOpen V)
    {Ξ : Vec4 → Vec4} (hΞ : ContDiffOn ℝ (⊤ : ℕ∞) Ξ V) (μ a : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z => jacobianMat4 Ξ z μ a) V := by
  have hcoord : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Ξ z μ) V :=
    (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) μ)).clm_apply hΞ
  exact contDiffOn_pderiv4_of_isOpen hOpenV hcoord a

lemma pullbackSym2_4_symm_and_det_and_inv
    {Ξ : Vec4 → Vec4} {g : Sym2Field4} {z : Vec4}
    (hSymm : (g (Ξ z)).IsSymm)
    (hdet_g : (g (Ξ z)).det ≠ 0)
    (hdet_J : (jacobianMat4 Ξ z).det ≠ 0) :
    (pullbackSym2_4 Ξ g z).IsSymm ∧
    (pullbackSym2_4 Ξ g z).det ≠ 0 ∧
    (pullbackSym2_4 Ξ g z)⁻¹ =
      (jacobianMat4 Ξ z)⁻¹ * (g (Ξ z))⁻¹ * ((jacobianMat4 Ξ z)⁻¹).transpose := by
  let J := jacobianMat4 Ξ z
  let G := g (Ξ z)
  have hJt_det : J.transpose.det ≠ 0 := by rwa [Matrix.det_transpose]
  have hisSymm : (pullbackSym2_4 Ξ g z).IsSymm := by
    change (J.transpose * G * J).transpose = J.transpose * G * J
    dsimp [G]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [hSymm.eq]
  have hdet_pb : (pullbackSym2_4 Ξ g z).det ≠ 0 := by
    change (J.transpose * G * J).det ≠ 0
    rw [Matrix.det_mul, Matrix.det_mul]
    exact mul_ne_zero (mul_ne_zero hJt_det hdet_g) hdet_J
  refine ⟨hisSymm, hdet_pb, ?_⟩
  unfold pullbackSym2_4
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv, Matrix.mul_assoc]

/-- Work on the open set where the chart matrix is invertible. -/
lemma isOpen_matrix4_regular {V : Set Vec4} (hOpenV : IsOpen V) {J : Sym2Field4}
    (hJ_sm : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => J w i j) V) :
    IsOpen {w ∈ V | (J w).det ≠ 0} := by
  rw [isOpen_iff_mem_nhds]
  rintro w ⟨hwV, hwnz⟩
  have hcAt := ((contDiffOn_matrix4_det hJ_sm).contDiffAt (hOpenV.mem_nhds hwV)).continuousAt
  exact Filter.inter_mem (hOpenV.mem_nhds hwV) (hcAt.eventually_ne hwnz)


open TruthMines.Core.Geometry.Lorentzian.CoordinateTensor in
private theorem coordinateCovariant_mixedPull4 {n : ℕ}
    {V U : Set Vec4} (hOpenV : IsOpen V) (hOpenU : IsOpen U)
    {Ξ : Vec4 → Vec4} (hΞ : ContDiffOn ℝ ∞ Ξ V) (hMaps : MapsTo Ξ V U)
    {g : Sym2Field4} (hg : ∀ μ ν, ContDiffOn ℝ ∞ (fun x => g x μ ν) U)
    (hSymm : ∀ x ∈ U, (g x).IsSymm) (hdet_g : ∀ x ∈ U, (g x).det ≠ 0)
    {T' : Vec4 → Fin 4 → (Fin n → Fin 4) → ℝ}
    (hT' : ∀ k i, ContDiffOn ℝ ∞ (fun y => T' y k i) U)
    {z : Vec4} (hz : z ∈ V) (hdet_J : (jacobianMat4 Ξ z).det ≠ 0)
    (c k : Fin 4) (i : Fin n → Fin 4) :
    coordinateCovariant basisVec4 (pullbackSym2_4 Ξ g)
        (fun w => mixedPull (jacobianMat4 Ξ w) (T' (Ξ w))) z c k i =
      ∑ p, ∑ s, ∑ j, jacobianMat4 Ξ z p c * (jacobianMat4 Ξ z)⁻¹ k s *
        coordinateCovariant basisVec4 g T' (Ξ z) p s j *
        lowerWeight (fun b a => jacobianMat4 Ξ z b a) i j := by
  let W := {w ∈ V | (jacobianMat4 Ξ w).det ≠ 0}
  have hW := isOpen_matrix4_regular hOpenV (contDiffOn_jacobianMat4 hOpenV hΞ)
  have hzW : z ∈ W := ⟨hz, hdet_J⟩
  have hWV : W ⊆ V := fun _ hw => hw.1
  have hreg : ∀ w ∈ W, (pullbackSym2_4 Ξ g w).det ≠ 0 :=
    fun w hw => (pullbackSym2_4_symm_and_det_and_inv (hSymm _ (hMaps hw.1))
      (hdet_g _ (hMaps hw.1)) hw.2).2.1
  exact coordinateCovariant_mixedPull basisVec4 (EuclideanSpace.proj (𝕜 := ℝ))
    vec4_eq_sum_basis (U := W) hW hOpenU (hΞ.mono hWV) (hMaps.mono_left hWV)
    hg hSymm (fun _ _ => rfl) hreg hdet_g hT' hzW c k i

open TruthMines.Core.Geometry.Lorentzian.CoordinateTensor in
private lemma sum_fin3_4 (f : (Fin 3 → Fin 4) → ℝ) :
    (∑ j, f j) = ∑ a, ∑ b, ∑ d, f ![a, b, d] := by
  simp_rw [sum_fin_cons]
  simp only [Fintype.sum_unique]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun d _ => by congr 1

open TruthMines.Core.Geometry.Lorentzian.CoordinateTensor in
private lemma sum_fin4_4 (f : (Fin 4 → Fin 4) → ℝ) :
    (∑ j, f j) = ∑ a, ∑ b, ∑ c, ∑ d, f ![a, b, c, d] := by
  simp_rw [sum_fin_cons]
  simp only [Fintype.sum_unique]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by congr 1

open TruthMines.Core.Geometry.Lorentzian.CoordinateTensor in
private lemma coordinateCovariant13_eq4 (g : Sym2Field4)
    (R : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (x : Vec4) (c k : Fin 4) (i : Fin 3 → Fin 4) :
    coordinateCovariant basisVec4 g (fun z s j => R z s (j 0) (j 1) (j 2)) x c k i =
      covDeriv13_4 g R x c k (i 0) (i 1) (i 2) := by
  unfold coordinateCovariant covariantSlot covDeriv13_4 christoffel4
  rw [show pderiv4 = Coordinate.partialAlong basisVec4 from rfl]
  simp [Fin.sum_univ_three, Function.update]; ring

open TruthMines.Core.Geometry.Lorentzian.CoordinateTensor in
private lemma coordinateCovariant14_eq4 (g : Sym2Field4)
    (S : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (x : Vec4) (c k : Fin 4) (i : Fin 4 → Fin 4) :
    coordinateCovariant basisVec4 g (fun z s j => S z (j 0) s (j 1) (j 2) (j 3)) x c k i =
      covDeriv14_4 g S x c (i 0) k (i 1) (i 2) (i 3) := by
  unfold coordinateCovariant covariantSlot covDeriv14_4 christoffel4
  rw [show pderiv4 = Coordinate.partialAlong basisVec4 from rfl]
  simp [Fin.sum_univ_four, Function.update]; ring

open TruthMines.Core.Geometry.Lorentzian.CoordinateTensor in
private lemma mixedPull13_eq4 (J : Matrix (Fin 4) (Fin 4) ℝ)
    (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (k : Fin 4) (i : Fin 3 → Fin 4) :
    mixedPull J (fun s j => R s (j 0) (j 1) (j 2)) k i =
      ∑ σ, ∑ ρ, ∑ μ, ∑ ν, J⁻¹ k σ * R σ ρ μ ν *
        J ρ (i 0) * J μ (i 1) * J ν (i 2) := by
  unfold mixedPull vectorPush lowerPull lowerWeight
  simp_rw [sum_fin3_4, Fin.prod_univ_three, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ρ _ =>
    Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  simp only [show (![ρ, μ, ν] : Fin 3 → Fin 4) 0 = ρ from rfl,
    show (![ρ, μ, ν] : Fin 3 → Fin 4) 1 = μ from rfl,
    show (![ρ, μ, ν] : Fin 3 → Fin 4) 2 = ν from rfl]
  ring

open TruthMines.Core.Geometry.Lorentzian.CoordinateTensor in
private lemma mixedPull14_eq4 (J : Matrix (Fin 4) (Fin 4) ℝ)
    (S : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (k : Fin 4) (i : Fin 4 → Fin 4) :
    mixedPull J (fun s j => S (j 0) s (j 1) (j 2) (j 3)) k i =
      ∑ σ, ∑ α, ∑ ρ, ∑ μ, ∑ ν,
        J (α : Fin 4) (i 0) * J⁻¹ k σ * S α σ ρ μ ν *
          J ρ (i 1) * J μ (i 2) * J ν (i 3) := by
  unfold mixedPull vectorPush lowerPull lowerWeight
  simp_rw [sum_fin4_4, Fin.prod_univ_four, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun α _ =>
    Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun μ _ =>
    Finset.sum_congr rfl fun ν _ => ?_
  simp only [show (![α, ρ, μ, ν] : Fin 4 → Fin 4) 0 = α from rfl,
    show (![α, ρ, μ, ν] : Fin 4 → Fin 4) 1 = ρ from rfl,
    show (![α, ρ, μ, ν] : Fin 4 → Fin 4) 2 = μ from rfl,
    show (![α, ρ, μ, ν] : Fin 4 → Fin 4) 3 = ν from rfl]
  ring

private lemma tuple3_last (a b d : Fin 4) :
    (![a,b,d] : Fin 3 → Fin 4) 2 = d := rfl

private lemma tuple4_third (a b c d : Fin 4) :
    (![a,b,c,d] : Fin 4 → Fin 4) 2 = c := rfl

private lemma tuple4_last (a b c d : Fin 4) :
    (![a,b,c,d] : Fin 4 → Fin 4) 3 = d := rfl


open TruthMines.Core.Geometry.Lorentzian.CoordinateTensor in
private lemma sum_fin1_4 (f : (Fin 1 → Fin 4) → ℝ) :
    (∑ j, f j) = ∑ a, f ![a] := by
  simp_rw [sum_fin_cons]
  simp only [Fintype.sum_unique]
  exact Finset.sum_congr rfl fun a _ => by congr 1

open TruthMines.Core.Geometry.Lorentzian.CoordinateTensor in
private lemma sum_fin2_4 (f : (Fin 2 → Fin 4) → ℝ) :
    (∑ j, f j) = ∑ a, ∑ b, f ![a,b] := by
  simp_rw [sum_fin_cons]
  simp only [Fintype.sum_unique]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by congr 1

open TruthMines.Core.Geometry.Lorentzian.CoordinateTensor in
private lemma coordinateCovariant10_eq4 (g : Sym2Field4) (X : VecField4)
    (x : Vec4) (c k : Fin 4) (i : Fin 0 → Fin 4) :
    coordinateCovariant basisVec4 g (fun z s (_ : Fin 0 → Fin 4) => X z s) x c k i =
      covDerivVec10_4 g X x c k := by
  unfold coordinateCovariant covariantSlot covDerivVec10_4 Coordinate.covariant christoffel4
  rw [show pderiv4 = Coordinate.partialAlong basisVec4 from rfl]
  simp

open TruthMines.Core.Geometry.Lorentzian.CoordinateTensor in
private lemma coordinateCovariant11_eq4 (g : Sym2Field4)
    (B : Vec4 → Fin 4 → Fin 4 → ℝ)
    (x : Vec4) (c k : Fin 4) (i : Fin 1 → Fin 4) :
    coordinateCovariant basisVec4 g (fun z s j => B z s (j 0)) x c k i =
      covDeriv11_4 g B x c k (i 0) := by
  unfold coordinateCovariant covariantSlot covDeriv11_4 christoffel4
  rw [show pderiv4 = Coordinate.partialAlong basisVec4 from rfl]
  simp

open TruthMines.Core.Geometry.Lorentzian.CoordinateTensor in
private lemma coordinateCovariant12_eq4 (g : Sym2Field4)
    (B : Vec4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (x : Vec4) (c k : Fin 4) (i : Fin 2 → Fin 4) :
    coordinateCovariant basisVec4 g (fun z s j => B z s (j 0) (j 1)) x c k i =
      covDeriv12_4 g B x c k (i 0) (i 1) := by
  unfold coordinateCovariant covariantSlot covDeriv12_4 christoffel4
  rw [show pderiv4 = Coordinate.partialAlong basisVec4 from rfl]
  simp [Fin.sum_univ_two, Function.update]; ring

open TruthMines.Core.Geometry.Lorentzian.CoordinateTensor in
private lemma mixedPull10_eq4 (J : Matrix (Fin 4) (Fin 4) ℝ)
    (X : Vec4) (k : Fin 4) (i : Fin 0 → Fin 4) :
    mixedPull J (fun s (_ : Fin 0 → Fin 4) => X s) k i =
      ∑ σ, J⁻¹ k σ * X σ := by
  unfold mixedPull vectorPush lowerPull lowerWeight
  simp

open TruthMines.Core.Geometry.Lorentzian.CoordinateTensor in
private lemma mixedPull11_eq4 (J : Matrix (Fin 4) (Fin 4) ℝ)
    (B : Fin 4 → Fin 4 → ℝ) (k : Fin 4) (i : Fin 1 → Fin 4) :
    mixedPull J (fun s j => B s (j 0)) k i =
      ∑ σ, ∑ ν, J⁻¹ k σ * B σ ν * J ν (i 0) := by
  unfold mixedPull vectorPush lowerPull lowerWeight
  simp_rw [sum_fin1_4, Fin.prod_univ_one, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ν _ => by
    change J⁻¹ k σ * (J ν (i 0) * B σ ν) = _
    ring

open TruthMines.Core.Geometry.Lorentzian.CoordinateTensor in
private lemma mixedPull12_eq4 (J : Matrix (Fin 4) (Fin 4) ℝ)
    (B : Fin 4 → Fin 4 → Fin 4 → ℝ) (k : Fin 4) (i : Fin 2 → Fin 4) :
    mixedPull J (fun s j => B s (j 0) (j 1)) k i =
      ∑ σ, ∑ α, ∑ ν, J⁻¹ k σ * B σ α ν * J α (i 0) * J ν (i 1) := by
  unfold mixedPull vectorPush lowerPull lowerWeight
  simp_rw [sum_fin2_4, Fin.prod_univ_two, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun α _ =>
    Finset.sum_congr rfl fun ν _ => by
      simp only [show (![α,ν] : Fin 2 → Fin 4) 0 = α from rfl,
        show (![α,ν] : Fin 2 → Fin 4) 1 = ν from rfl]
      ring

/-- Pullback of a `(1, 0)` vector field `X` under `Ξ` at nonsingular Jacobian points. -/
def pullbackVec4 (Ξ : Vec4 → Vec4) (X : VecField4) : VecField4 :=
  fun w => (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun e =>
    ∑ σ : Fin 4, (jacobianMat4 Ξ w)⁻¹ e σ * X (Ξ w) σ

open TruthMines.Core.Geometry.Lorentzian.CoordinateTensor in
/-- Forward `(1, 0)` covariant derivative pullback identity:
`covDerivVec10_4 (pullbackSym2_4 Ξ g) (pullbackVec4 Ξ X) z c e =
  ∑ α σ, J z α c * (J z)⁻¹ e σ * covDerivVec10_4 g X (Ξ z) α σ`. -/
theorem covDerivVec10_pullbackSym2_4_eq
    {V U : Set Vec4} (hOpenV : IsOpen V) (hOpenU : IsOpen U)
    {Ξ : Vec4 → Vec4} (hΞ : ContDiffOn ℝ (⊤ : ℕ∞) Ξ V) (hMaps : MapsTo Ξ V U)
    {g : Sym2Field4} (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) U)
    (hSymm : ∀ x ∈ U, (g x).IsSymm) (hdet_g : ∀ x ∈ U, (g x).det ≠ 0)
    {X : VecField4} (hX : ContDiffOn ℝ (⊤ : ℕ∞) X U)
    {z : Vec4} (hz : z ∈ V) (hdet_J : (jacobianMat4 Ξ z).det ≠ 0) (c e : Fin 4) :
    let J := jacobianMat4 Ξ
    covDerivVec10_4 (pullbackSym2_4 Ξ g) (pullbackVec4 Ξ X) z c e =
      ∑ α : Fin 4, ∑ σ : Fin 4, J z α c * (J z)⁻¹ e σ * covDerivVec10_4 g X (Ξ z) α σ := by

  intro J
  let T' : Vec4 → Fin 4 → (Fin 0 → Fin 4) → ℝ := fun w k _ => X w k
  have hcore := coordinateCovariant_mixedPull4 hOpenV hOpenU hΞ hMaps hg hSymm
    hdet_g (T' := T') (fun k _ => smoothComponent4 hX k) hz hdet_J c e
      (default : Fin 0 → Fin 4)
  have heq : (fun w => mixedPull (J w) (T' (Ξ w))) =
      (fun w k (_ : Fin 0 → Fin 4) => pullbackVec4 Ξ X w k) := by
    funext w k i
    dsimp only [T']
    rw [mixedPull10_eq4]
    rfl
  change coordinateCovariant basisVec4 (pullbackSym2_4 Ξ g)
    (fun w => mixedPull (J w) (T' (Ξ w))) z c e (default : Fin 0 → Fin 4) = _ at hcore
  rw [heq, coordinateCovariant10_eq4] at hcore
  dsimp only [T'] at hcore
  simpa only [coordinateCovariant10_eq4, lowerWeight, Fin.prod_univ_zero,
    Fintype.sum_unique, mul_one] using hcore

open TruthMines.Core.Geometry.Lorentzian.CoordinateTensor in
/-- Forward `(1, 1)` covariant derivative pullback identity. -/
theorem covDeriv11_pullbackSym2_4_eq
    {V U : Set Vec4} (hOpenV : IsOpen V) (hOpenU : IsOpen U)
    {Ξ : Vec4 → Vec4} (hΞ : ContDiffOn ℝ (⊤ : ℕ∞) Ξ V) (hMaps : MapsTo Ξ V U)
    {g : Sym2Field4} (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) U)
    (hSymm : ∀ x ∈ U, (g x).IsSymm) (hdet_g : ∀ x ∈ U, (g x).det ≠ 0)
    {B : Vec4 → Fin 4 → Fin 4 → ℝ}
    (hB : ∀ σ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => B x σ ν) U)
    {z : Vec4} (hz : z ∈ V) (hdet_J : (jacobianMat4 Ξ z).det ≠ 0) (c e b : Fin 4) :
    let J := jacobianMat4 Ξ
    let B_pb : Vec4 → Fin 4 → Fin 4 → ℝ := fun w e' b' =>
      ∑ σ : Fin 4, ∑ ν : Fin 4, (J w)⁻¹ e' σ * B (Ξ w) σ ν * J w ν b'
    covDeriv11_4 (pullbackSym2_4 Ξ g) B_pb z c e b =
      ∑ α : Fin 4, ∑ σ : Fin 4, ∑ ν : Fin 4,
        J z α c * (J z)⁻¹ e σ * covDeriv11_4 g B (Ξ z) α σ ν * J z ν b := by

  intro J B_pb
  let T' : Vec4 → Fin 4 → (Fin 1 → Fin 4) → ℝ := fun w k i => B w k (i 0)
  have hcore := coordinateCovariant_mixedPull4 hOpenV hOpenU hΞ hMaps hg hSymm
    hdet_g (T' := T') (fun k i => hB k (i 0)) hz hdet_J c e ![b]
  have heq : (fun w => mixedPull (J w) (T' (Ξ w))) =
      (fun w k i => B_pb w k (i 0)) := by
    funext w k i
    exact mixedPull11_eq4 (J w) (B (Ξ w)) k i
  change coordinateCovariant basisVec4 (pullbackSym2_4 Ξ g)
    (fun w => mixedPull (J w) (T' (Ξ w))) z c e ![b] = _ at hcore
  rw [heq, coordinateCovariant11_eq4] at hcore
  dsimp only [T'] at hcore
  simp_rw [coordinateCovariant11_eq4, sum_fin1_4, lowerWeight, Fin.prod_univ_one] at hcore
  simpa only [Matrix.cons_val_zero] using hcore

open TruthMines.Core.Geometry.Lorentzian.CoordinateTensor in
/-- Forward `(1, 2)` covariant derivative pullback identity:
`∇^{Ξ^* g}_f (Ξ^* S)^e_{c b} = ∑_{β, σ, α, ν} J^β_f (J⁻¹)^e_σ (∇^g_β S)^σ_{α ν} J^α_c J^ν_b`. -/
theorem covDeriv12_pullbackSym2_4_eq
    {V U : Set Vec4} (hOpenV : IsOpen V) (hOpenU : IsOpen U)
    {Ξ : Vec4 → Vec4} (hΞ : ContDiffOn ℝ (⊤ : ℕ∞) Ξ V) (hMaps : MapsTo Ξ V U)
    {g : Sym2Field4} (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) U)
    (hSymm : ∀ x ∈ U, (g x).IsSymm) (hdet_g : ∀ x ∈ U, (g x).det ≠ 0)
    {S : Vec4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hS : ∀ σ α ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => S x σ α ν) U)
    {z : Vec4} (hz : z ∈ V) (hdet_J : (jacobianMat4 Ξ z).det ≠ 0) (f e c b : Fin 4) :
    let J := jacobianMat4 Ξ
    let S_pb : Vec4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun w e' c' b' =>
      ∑ σ : Fin 4, ∑ α : Fin 4, ∑ ν : Fin 4,
        (J w)⁻¹ e' σ * S (Ξ w) σ α ν * J w α c' * J w ν b'
    covDeriv12_4 (pullbackSym2_4 Ξ g) S_pb z f e c b =
      ∑ β : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ ν : Fin 4,
        J z β f * (J z)⁻¹ e σ * covDeriv12_4 g S (Ξ z) β σ α ν * J z α c * J z ν b := by

  intro J S_pb
  let T' : Vec4 → Fin 4 → (Fin 2 → Fin 4) → ℝ := fun w k i => S w k (i 0) (i 1)
  have hcore := coordinateCovariant_mixedPull4 hOpenV hOpenU hΞ hMaps hg hSymm
    hdet_g (T' := T') (fun k i => hS k (i 0) (i 1)) hz hdet_J f e ![c,b]
  have heq : (fun w => mixedPull (J w) (T' (Ξ w))) =
      (fun w k i => S_pb w k (i 0) (i 1)) := by
    funext w k i
    exact mixedPull12_eq4 (J w) (S (Ξ w)) k i
  change coordinateCovariant basisVec4 (pullbackSym2_4 Ξ g)
    (fun w => mixedPull (J w) (T' (Ξ w))) z f e ![c,b] = _ at hcore
  rw [heq, coordinateCovariant12_eq4] at hcore
  dsimp only [T'] at hcore
  simp_rw [coordinateCovariant12_eq4, sum_fin2_4, lowerWeight, Fin.prod_univ_two] at hcore
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_assoc] using hcore

open TruthMines.Core.Geometry.Lorentzian.CoordinateTensor in
/-- Forward `(1, 3)` covariant derivative pullback identity (gives `∇ Riem` pullback immediately). -/
theorem covDeriv13_pullbackSym2_4_eq
    {V U : Set Vec4} (hOpenV : IsOpen V) (hOpenU : IsOpen U)
    {Ξ : Vec4 → Vec4} (hΞ : ContDiffOn ℝ (⊤ : ℕ∞) Ξ V) (hMaps : MapsTo Ξ V U)
    {g : Sym2Field4} (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) U)
    (hSymm : ∀ x ∈ U, (g x).IsSymm) (hdet_g : ∀ x ∈ U, (g x).det ≠ 0)
    {R : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hR : ∀ σ ρ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => R x σ ρ μ ν) U)
    {z : Vec4} (hz : z ∈ V) (hdet_J : (jacobianMat4 Ξ z).det ≠ 0) (c e a b d : Fin 4) :
    let J := jacobianMat4 Ξ
    let R_pb : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun w e' a' b' d' =>
      ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        (J w)⁻¹ e' σ * R (Ξ w) σ ρ μ ν * J w ρ a' * J w μ b' * J w ν d'
    covDeriv13_4 (pullbackSym2_4 Ξ g) R_pb z c e a b d =
      ∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        J z α c * (J z)⁻¹ e σ * covDeriv13_4 g R (Ξ z) α σ ρ μ ν *
          J z ρ a * J z μ b * J z ν d := by

  intro J R_pb
  let T' : Vec4 → Fin 4 → (Fin 3 → Fin 4) → ℝ :=
    fun w k i => R w k (i 0) (i 1) (i 2)
  have hcore := coordinateCovariant_mixedPull4 hOpenV hOpenU hΞ hMaps hg hSymm
    hdet_g (T' := T') (fun k i => hR k (i 0) (i 1) (i 2)) hz hdet_J c e ![a,b,d]
  have heq : (fun w => mixedPull (J w) (T' (Ξ w))) =
      (fun w k i => R_pb w k (i 0) (i 1) (i 2)) := by
    funext w k i
    exact mixedPull13_eq4 (J w) (R (Ξ w)) k i
  change coordinateCovariant basisVec4 (pullbackSym2_4 Ξ g)
    (fun w => mixedPull (J w) (T' (Ξ w))) z c e ![a,b,d] = _ at hcore
  rw [heq, coordinateCovariant13_eq4] at hcore
  dsimp only [T'] at hcore
  simp_rw [coordinateCovariant13_eq4, sum_fin3_4, lowerWeight, Fin.prod_univ_three] at hcore
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, tuple3_last, mul_assoc] using hcore

open TruthMines.Core.Geometry.Lorentzian.CoordinateTensor in
/-- Forward `(1, 4)` covariant derivative pullback identity (gives `∇² Riem` pullback immediately). -/
theorem covDeriv14_pullbackSym2_4_eq
    {V U : Set Vec4} (hOpenV : IsOpen V) (hOpenU : IsOpen U)
    {Ξ : Vec4 → Vec4} (hΞ : ContDiffOn ℝ (⊤ : ℕ∞) Ξ V) (hMaps : MapsTo Ξ V U)
    {g : Sym2Field4} (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) U)
    (hSymm : ∀ x ∈ U, (g x).IsSymm) (hdet_g : ∀ x ∈ U, (g x).det ≠ 0)
    {S : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hS : ∀ α σ ρ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => S x α σ ρ μ ν) U)
    {z : Vec4} (hz : z ∈ V) (hdet_J : (jacobianMat4 Ξ z).det ≠ 0) (f c e a b d : Fin 4) :
    let J := jacobianMat4 Ξ
    let S_pb : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun w c' e' a' b' d' =>
      ∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        J w α c' * (J w)⁻¹ e' σ * S (Ξ w) α σ ρ μ ν * J w ρ a' * J w μ b' * J w ν d'
    covDeriv14_4 (pullbackSym2_4 Ξ g) S_pb z f c e a b d =
      ∑ β : Fin 4, ∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        J z β f * J z α c * (J z)⁻¹ e σ * covDeriv14_4 g S (Ξ z) β α σ ρ μ ν *
          J z ρ a * J z μ b * J z ν d := by

  intro J S_pb
  let T' : Vec4 → Fin 4 → (Fin 4 → Fin 4) → ℝ :=
    fun w k i => S w (i 0) k (i 1) (i 2) (i 3)
  have hcore := coordinateCovariant_mixedPull4 hOpenV hOpenU hΞ hMaps hg hSymm
    hdet_g (T' := T') (fun k i => hS (i 0) k (i 1) (i 2) (i 3)) hz hdet_J f e ![c,a,b,d]
  have heq : (fun w => mixedPull (J w) (T' (Ξ w))) =
      (fun w k i => S_pb w (i 0) k (i 1) (i 2) (i 3)) := by
    funext w k i
    rw [mixedPull14_eq4]
    unfold S_pb
    exact Finset.sum_comm
  change coordinateCovariant basisVec4 (pullbackSym2_4 Ξ g)
    (fun w => mixedPull (J w) (T' (Ξ w))) z f e ![c,a,b,d] = _ at hcore
  rw [heq, coordinateCovariant14_eq4] at hcore
  dsimp only [T'] at hcore
  simp_rw [coordinateCovariant14_eq4, sum_fin4_4, lowerWeight, Fin.prod_univ_four] at hcore
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, tuple4_third, tuple4_last] at hcore
  rw [hcore]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun σ _ =>
    Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun μ _ =>
    Finset.sum_congr rfl fun ν _ => by ring

end TruthMines.Results.RotatingDegenerateHawkingRigidity
