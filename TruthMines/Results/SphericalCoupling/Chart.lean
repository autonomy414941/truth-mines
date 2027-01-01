module

public import TruthMines.Results.SphericalCoupling.Recovery
public import TruthMines.Results.SphericalSlicing.Orbit
public import TruthMines.Results.SphericalSlicing.Slice
public import TruthMines.Results.WeakSlicing.Thickening

/-!
# Central projection and its nonexpanding inverse
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalCoupling

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.Core.Analysis.TransportDual

open TruthMines.PhaseOverlap.Frame
open scoped TruthMines.PhaseOverlap.Frame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ}

local notation "S" => sphere (0 : E) 1
local notation "O" => E ≃ₗᵢ[ℝ] E

abbrev Chart (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) :=
  E ≃ₗᵢ[ℝ] WithLp 2 (ℝ × Space d)

lemma has_chart [FiniteDimensional ℝ E] (h : Module.finrank ℝ E = d+1) :
    Nonempty (Chart E d) := by
  have e : Module.finrank ℝ E = Module.finrank ℝ (WithLp 2 (ℝ × Space d)) := by
    rw [h, (WithLp.linearEquiv 2 ℝ (ℝ × Space d)).finrank_eq, Module.finrank_prod,
      Module.finrank_self, finrank_euclideanSpace, Fintype.card_fin, add_comm]
  exact ⟨(stdOrthonormalBasis ℝ E).equiv (stdOrthonormalBasis ℝ _) (finCongr e)⟩

namespace Chart

variable (J : Chart E d)

def height (x : E) := (J x).fst
def lateral (x : E) := (J x).snd
def ratio (x : E) := (height J x)⁻¹ • lateral J x

lemma height_cont : Continuous (height J) :=
  (WithLp.continuous_fst ..).comp J.continuous

lemma lateral_cont : Continuous (lateral J) :=
  (WithLp.continuous_snd ..).comp J.continuous

def flat (z : Space d) := J.symm (WithLp.toLp 2 ((1:ℝ),z))

def pole := flat J 0

lemma flat_norm (z : Space d) : ‖flat J z‖^2 = 1 + ‖z‖^2 := by
  simp [flat,WithLp.prod_norm_sq_eq_of_L2]

lemma flat_lb (z : Space d) : 1 ≤ ‖flat J z‖ := by
  nlinarith [flat_norm J z,norm_nonneg (flat J z),sq_nonneg ‖z‖]

lemma pole_unit : ‖pole J‖ = 1 := by
  have h := flat_norm J 0
  simp only [norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero] at h
  unfold pole
  nlinarith [flat_lb J 0]

lemma flat_dist (z w : Space d) : dist (flat J z) (flat J w) = dist z w := by
  have e : dist (flat J z) (flat J w)^2 = dist z w^2 := by
    simp [flat, dist_eq_norm, ← map_sub, WithLp.prod_norm_sq_eq_of_L2]
  nlinarith [dist_nonneg (x := flat J z) (y := flat J w),dist_nonneg (x := z) (y := w)]

local notation "η" => NormedSpace.normalize

lemma normalize_short {x y : E} (hx : 1 ≤ ‖x‖) (hy : 1 ≤ ‖y‖) :
    dist (η x) (η y) ≤ dist x y := by
  have h1 : ‖x‖ * ‖y‖ * ‖η x - η y‖^2 =
      ‖x - y‖^2 - (‖x‖ - ‖y‖)^2 := by
    have hu := NormedSpace.norm_normalize
      (norm_pos_iff.mp (zero_lt_one.trans_le hx))
    have hv := NormedSpace.norm_normalize
      (norm_pos_iff.mp (zero_lt_one.trans_le hy))
    have he : ‖x‖ * (‖y‖ * ⟪η x,η y⟫) = ⟪x,y⟫ := by
      rw [← real_inner_smul_right, ← real_inner_smul_left,
        NormedSpace.norm_smul_normalize,NormedSpace.norm_smul_normalize]
    rw [norm_sub_sq_real,norm_sub_sq_real,hu,hv]
    linarith
  rw [dist_eq_norm,dist_eq_norm]
  have h2 := le_mul_of_one_le_left (sq_nonneg ‖η x - η y‖)
    (one_le_mul_of_one_le_of_one_le hx hy)
  nlinarith [sq_nonneg (‖x‖-‖y‖), norm_nonneg (x-y)]

def point (z : Space d) : S :=
  ⟨η (flat J z), by
    rw [mem_sphere,dist_zero_right]
    exact NormedSpace.norm_normalize
      (norm_pos_iff.mp (zero_lt_one.trans_le (flat_lb J z)))⟩

lemma point_short (z w : Space d) : dist (point J z) (point J w) ≤ dist z w :=
  (normalize_short (flat_lb J z) (flat_lb J w)).trans_eq (flat_dist J z w)

lemma point_cont : Continuous (point J) :=
  (LipschitzWith.of_dist_le_mul (K := 1) (fun x y => by simpa using point_short J x y)).continuous

lemma point_ratio (x : S) (hx : 0 < height J x) : point J (ratio J x) = x := by
  have he : flat J (ratio J x) = (height J x)⁻¹ • (x:E) := by
    apply J.injective
    rw [flat, J.apply_symm_apply, map_smul]
    apply (WithLp.linearEquiv 2 ℝ (ℝ × Space d)).injective
    apply Prod.ext
    · change 1 = (height J x)⁻¹ * height J x
      exact (inv_mul_cancel₀ hx.ne').symm
    · rfl
  apply Subtype.ext
  change η (flat J (ratio J x)) = (x:E)
  rw [he,NormedSpace.normalize_smul_of_pos (inv_pos.mpr hx)]
  simp [NormedSpace.normalize]

end Chart

end TruthMines.SphericalCoupling
