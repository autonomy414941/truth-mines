module

public import TruthMines.Results.Zolotarev.Statement
public import TruthMines.Results.Zolotarev.Sum

/-!
# A uniform weighted Zolotarev estimate
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.Zolotarev

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar
open TruthMines.MomentSlicing hiding loss
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold (gap massBeyond axis)
open TruthMines.Core.Analysis.TransportDual TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open Finset
open scoped ContDiff

open TruthMines.WeightedFourier TruthMines.SlicingSharpness

variable {d p k : ℕ} {W : Profile} {μ ν : Measure (Space d)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : Space d → ℝ} {D F L : ℝ}

lemma Anchored.stopping (h : Anchored f p L) (hp : 0 < p) (hμ : Budget W p μ)
    (hν : Budget W p ν) (ha : Angular μ ν p D)
    (C : Cut W (loss d / p) (p.factorial * D) F k) :
    |gap μ ν f| ≤ 20 * factor p L * (F / p.factorial) := by
  have hn := h.nonneg
  have hf := C.pos
  have hc := factor_ge p hn
  have hm := hn.trans hc
  by_cases hk : 0 < k
  · obtain ⟨χ,c⟩ := cover d hp
    have hu := h.telescoping hp hμ hν ha C c
    have ht := h.tail C.toStop (c k) hμ hν
    have hi := h.initial hp ha C hk (c 0)
    have he := (abs_sub_le (gap μ ν f) (gap μ ν (clip (χ k) f))
      (gap μ ν (clip (χ 0) f))).trans (add_le_add ht hu)
    have hh : 8*L*F / p.factorial ≤ 8*factor p L*F / p.factorial := by gcongr
    have hw := (abs_sub_le (gap μ ν f) (gap μ ν (clip (χ 0) f)) 0)
    rw [sub_zero,sub_zero] at hw
    simp only [div_eq_mul_inv] at he hh hi ⊢
    linarith only [he,hh,hi,hw]
  have he : 1 ≤ F := by simpa [Nat.eq_zero_of_not_pos hk] using C.last
  unfold gap
  refine (abs_sub ..).trans ((add_le_add (h.paid hμ).2 (h.paid hν).2).trans ?_)
  calc
    _ = 4 * L * (1 / p.factorial) := by ring
    _ ≤ _ := by gcongr; norm_num

lemma absolute_pos : 0 < absolute := by
  have := local_pos
  unfold absolute
  positivity

lemma factor_cost (hp : 0 < p) (hL : 0 ≤ L) :
    20 * factor p L ≤ absolute^p * L := by
  have h : (40:ℝ) ≤ 40^p := le_self_pow₀ (by norm_num) hp.ne'
  have := local_pos
  unfold factor absolute
  rw [mul_pow,mul_pow]
  calc
    _ = 40 * 2048^p * localConstant^p * L := by ring
    _ ≤ _ := by gcongr

/-- All dimensions, derivative orders and moment weights with one absolute
constant. The spectral hypothesis uses spherical means of squares. -/
theorem weighted [NeZero d] (h : Anchored f p L) (hp : 0 < p)
    (hμ : Budget W p μ) (hν : Budget W p ν) (hD : 0 < D) (ha : Angular μ ν p D) :
    |gap μ ν f| ≤ absolute^p * L / p.factorial * W.modulus (loss d / p) (p.factorial * D) := by
  have hd := NeZero.pos d
  have hu : 0 < loss d / p := by unfold loss; positivity
  obtain ⟨k,C⟩ := W.cut hu (by positivity : 0 < (p.factorial:ℝ)*D)
  refine (h.stopping hp hμ hν ha C).trans ?_
  rw [div_mul_eq_mul_div,← mul_div_assoc]
  have := C.pos
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (factor_cost hp h.nonneg) C.pos.le) (by positivity)

end TruthMines.Zolotarev
