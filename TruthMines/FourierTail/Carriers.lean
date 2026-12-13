module

public import TruthMines.FourierTail.Matches

/-!
# Separation from all target cells
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierTail

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open Finset

open CriticalFourierDisk.Examples FourierTransport.Sharp SlicingSharpness

variable {d : ℕ} {a b k : ℝ} {M : Budget a b}
  {t g : ℕ → ℝ} {c : ℕ → Space d} {L v : ℕ → ℝ}

def family (c : ℕ → Space d) (L g : ℕ → ℝ) (P : ℕ → Law d) :=
  mix g fun i => copy (c i) (L i) (P i)

def target (c : ℕ → Space d) (L : ℕ → ℝ) (P : ℕ → Law d) :=
  {y | y = 0 ∨ ∃ j, y ∈ place (c j) (L j) '' (P j).region}

namespace Cells

variable (C : Cells c L) (P : ℕ → Law d)
include C

lemma supported (h : ∀ i, ∀ x ∈ (P i).region, ‖x‖ ≤ 1) :
    Inside (family c L g P) 1 := by
  refine mix_ae _ (by simp) (fun i => ?_)
  apply (embedding _ (C.pos i)).ae_map_iff.mpr
  filter_upwards [(P i).full] with x hx
  have he := place_dist (c i) (C.pos i) (h i x hx)
  have ht := dist_triangle (place (c i) (L i) x) (c i) 0
  rw [dist_zero_right,dist_zero_right] at ht
  linarith [C.cap i,C.inside i]

lemma full : ∀ᵐ y ∂family c L g P, y ∈ target c L P := by
  refine mix_ae _ (Or.inl rfl) (fun i => ?_)
  apply (embedding _ (C.pos i)).ae_map_iff.mpr
  filter_upwards [(P i).full] with x hx using Or.inr ⟨i,x,hx,rfl⟩

variable (V : ∀ i, Match d (v i))

lemma separated (i : ℕ) {x y : Space d} (hx : x ∈ (V i).U.l.region)
    (hy : y ∈ target c L (fun j => (V j).U.r)) :
    L i * v i ≤ dist (place (c i) (L i) x) y := by
  have he := mul_le_of_le_one_right (C.pos i).le (V i).small
  have hl := (V i).placed.left x hx
  rcases hy with rfl|⟨j,u,hu,rfl⟩
  · have hh := dist_triangle (c i) (place (c i) (L i) x) 0
    rw [dist_comm (c i) (place (c i) (L i) x)] at hh
    linarith [place_dist (c i) (C.pos i) hl,C.away i,C.pos i]
  by_cases hij : i = j
  · subst j
    rw [placed_dist _ (C.pos i)]
    exact mul_le_mul_of_nonneg_left ((V i).placed.apart x hx u hu) (C.pos i).le
  exact he.trans (copy_separated (C.pos i) (C.pos j) hl ((V j).placed.right u hu)
    (C.apart i j hij) (by rw [dist_comm]; exact C.apart j i (Ne.symm hij)))

lemma joint_nearest (i : ℕ) :
    ∀ᵐ z ∂(V i).joint (c i) (L i), ∀ y ∈ target c L (fun j => (V j).U.r),
        dist z.1 z.2 ≤ dist z.1 y := by
  have hf : ∀ᵐ x ∂((V i).joint (c i) (L i)).fst,
      x ∈ place (c i) (L i) '' (V i).U.l.region := by
    rw [Match.fst]
    apply (embedding _ (C.pos i)).ae_map_iff.mpr
    filter_upwards [(V i).U.l.full] with x hx using ⟨x,hx,rfl⟩
  filter_upwards [(V i).step (c i) (L i) (C.pos i),
    ae_of_ae_map measurable_fst.aemeasurable hf] with z hz hx
  obtain ⟨x,hx,he⟩ := hx
  intro y hy
  rw [hz,← he]
  exact C.separated V i hx hy

end Cells

end TruthMines.FourierTail
