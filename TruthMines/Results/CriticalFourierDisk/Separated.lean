module

public import TruthMines.Results.CriticalFourierDisk.Uniform

/-!
# Each cell of the source stays away from the entire target
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.CriticalFourierDisk

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open TruthMines.SlicingSharpness hiding noise
open TruthMines.WeightedFourier
open Finset

open TruthMines.FourierCritical.Examples TruthMines.Core.Analysis.FourierTransport.Sharp
open TruthMines.FourierCritical

namespace Examples

variable {d N i : ℕ} [NeZero d] {p b q t : ℝ} {c : ℕ → Space d}
  {U : ℕ → Pair d} {M : ℕ → Law d}

def region (c : ℕ → Space d) (N i : ℕ) (P : Law d) :=
  place (c i) (side d N) '' P.region

def supportSet (c : ℕ → Space d) (N : ℕ) (M : ℕ → Law d) :=
  {y | y = 0 ∨ ∃ j < N, y ∈ region c N j (M j)}

omit [NeZero d] in
lemma full (c : ℕ → Space d) (hN : 0 < N) (i : ℕ) (P : Law d) :
    ∀ᵐ y ∂copy (c i) (side d N) P, y ∈ region c N i P := by
  apply (embedding _ (side_pos _ hN)).ae_map_iff.mpr
  filter_upwards [P.full] with y hy using ⟨y,hy,rfl⟩

omit [NeZero d] in
lemma target_full (c : ℕ → Space d) (hN : 0 < N) :
    ∀ᵐ y ∂mixture c M N q t, y ∈ supportSet c N M := by
  have hz : (0:Space d) ∈ supportSet c N M := Or.inl rfl
  refine diracMixture_ae (ae_layers _ hz ?_) hz
  intro j hj
  filter_upwards [full c hN j (M j)] with y hy using Or.inr ⟨j,hj,hy⟩

def distance (d N : ℕ) (p b : ℝ) (i : ℕ) :=
  TruthMines.Core.Analysis.FourierTransport.Sharp.spacing d ⌈p⌉₊ * (side d N * pitch b N i)

lemma distance_pos (d : ℕ) [NeZero d] (hN : 0 < N) (p b : ℝ) (i : ℕ) :
    0 < distance d N p b i :=
  mul_pos (TruthMines.Core.Analysis.FourierTransport.Sharp.spacing_pos _ _) (mul_pos (side_pos _ hN) (pitch_pos ..))

lemma distance_double (d : ℕ) [NeZero d] (hN : 0 < N) (p : ℝ)
    (hb : 0 < b) (hu : b ≤ 1) (i : ℕ) :
    2 * distance d N p b i ≤ distance d N p b (i+1) := by
  rw [distance,distance,mul_left_comm 2,mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pitch_double hb hu N i) (side_pos d hN).le) (TruthMines.Core.Analysis.FourierTransport.Sharp.spacing_pos ..).le

lemma away (C : Cells c N) (H : Pattern U p (pitch b N) N) (hi : i < N)
    {x y : Space d} (hx : x ∈ region c N i (U i).l)
    (hy : y ∈ supportSet c N (fun j => (U j).r)) :
    distance d N p b i ≤ dist x y := by
  obtain ⟨u,hu,rfl⟩ := hx
  have hL := side_pos d C.pos
  have hl := place_dist (c i) hL (H.left i hi u hu)
  have he : distance d N p b i ≤ side d N := by
    have hh := H.separation_le hi
    rw [mul_left_comm] at hh
    rw [distance,mul_left_comm]
    exact mul_le_of_le_one_right hL.le ((mul_le_iff_le_one_right (radius_pos' _)).mp hh)
  rcases hy with rfl|⟨j,hj,v,hv,rfl⟩
  · have hh := dist_triangle (c i) (place (c i) (side d N) u) 0
    rw [dist_comm (c i) (place (c i) (side d N) u)] at hh
    linarith [C.away i hi]
  by_cases hij : i = j
  · subst j
    rw [place,place,dist_add_right,dist_smul₀,Real.norm_of_nonneg hL.le,distance,mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((H.placed i hi).apart u hu v hv) hL.le
  have hr := place_dist (c j) hL (H.right j hj v hv)
  have ha := dist_triangle (c i) (place (c i) (side d N) u) (c j)
  rw [dist_comm (c i) (place (c i) (side d N) u)] at ha
  have hb := dist_triangle (place (c i) (side d N) u) (place (c j) (side d N) v) (c j)
  linarith [C.apart i hi j hj hij]

end Examples

end TruthMines.CriticalFourierDisk
