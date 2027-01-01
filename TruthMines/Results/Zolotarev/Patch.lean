module

public import TruthMines.Results.Zolotarev.Remainder

/-!
# Paying for a single annulus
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
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open Finset
open scoped ContDiff

variable {d p : ℕ} {r a R L D t : ℝ} {μ ν : Measure (Space d)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : Space d → ℝ}

structure Local (f : Space d → ℝ) (p : ℕ) (L a R : ℝ) : Prop extends Smooth f p L where
  size : ∀ x, |f x| ≤ L * (8*R)^p / p.factorial
  outer : vanishes f (8*R)
  inner : Hole f a R

lemma Local.int (h : Local f p L a R) (μ : Measure (Space d)) [IsFiniteMeasure μ] :
    Integrable f μ := h.regular.continuous.integrable_of_hasCompactSupport (supp h.outer)

lemma Local.trivial (h : Local f p L a R) (hR : 0 < R)
    (μ ν : Measure (Space d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    |gap μ ν f| ≤ L * (8*R)^p / p.factorial * (massBeyond μ a + massBeyond ν a) := by
  have he (x : Space d) (hx : ‖x‖ < a) : f x = 0 := h.inner _ hx x (by simpa using hR.le)
  rw [gap,mul_add]
  exact (abs_sub _ _).trans (add_le_add (integral_massBeyond μ (h.int μ) h.size he)
    (integral_massBeyond ν (h.int ν) h.size he))

lemma Local.fine (h : Local f p L a R) (hs : Angular μ ν p D) (hp : 0 < p)
    (hR : 0 < R) (hr : 0 < r) (ht : 0 < t)
    (hb : 2*p*r ≤ R) (hc : 128 * R * t ≤ p*r) :
    |gap μ ν f| ≤ 8^p * (L*r^p * (massBeyond μ a + massBeyond ν a) +
      2^p * L * (2^p * D) * (1/t) ^ loss d) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  obtain ⟨g,hg⟩ := choose_radii hs (fun j => (max p j : ℕ)*r)
    (fun j => by have : 0 < max p j := hp.trans_le (le_max_left ..); positivity)
  have he : average g 0 f = f := by ext x; simp [average]
  let u (j : ℕ) := gap μ ν (average g (j*r) f)
  have hn := h.nonneg
  have hd := hs.nn
  have ha : 0 ≤ massBeyond μ a + massBeyond ν a := add_nonneg measureReal_nonneg measureReal_nonneg
  rw [show gap μ ν f = u 0 by simp [u,he]]
  apply extrapolate (p := p) (by positivity)
  · intro j hj
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hj
    have hj' : 0 < j := hp.trans_le hl
    have hh := hg j hu
    rw [max_eq_right hl] at hh
    refine (hh.comparison (by positivity) (by positivity) (by positivity : 0 < 8*R)
      h.toSmooth h.outer).trans ((le_trans ?_ (le_add_of_nonneg_left (by positivity))))
    have hm : 0 ≤ loss d := by unfold loss; positivity
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ hm) (by positivity)
    rw [div_le_div_iff₀ (by positivity) ht,one_mul]
    exact (by linarith : 16*(8*R)*t ≤ p*r).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hl) hr.le)
  intro k hk
  exact (diff_gap μ ν h.toSmooth h.outer h.inner g hr hb hk).trans
    (le_add_of_nonneg_right (by positivity))

lemma Local.price (h : Local f p L a R) (hs : Angular μ ν p D) (hp : 0 < p)
    (hR : 0 < R) {s : ℝ} (hs' : 0 < s) :
    |gap μ ν f| ≤ 2048^p * L *
      (R^p * s / p.factorial * (massBeyond μ a + massBeyond ν a) +
        D * s ^ (-(loss d / p))) := by
  let t := s ^ (p:ℝ)⁻¹
  let r := 128 * R * t / p
  let M := massBeyond μ a + massBeyond ν a
  have ha : 0 ≤ M := add_nonneg measureReal_nonneg measureReal_nonneg
  have ht : 0 < t := by unfold t; positivity
  have hn := h.nonneg
  have hd := hs.nn
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hf : 0 < (p.factorial:ℝ) := by positivity
  have hr : 0 < r := by unfold r; positivity
  have he : t^p = s := Real.rpow_inv_natCast_pow hs'.le hp.ne'
  have hc : 128 * R * t = p*r := by unfold r; field_simp
  rw [mul_add (2048^p*L)]
  by_cases hb : 2*p*r ≤ R
  · have eq : (1/t)^loss d = s ^ (-(loss d / p)) := by
      rw [one_div,Real.inv_rpow ht.le,Real.rpow_neg hs'.le]
      unfold t
      rw [← Real.rpow_mul hs'.le,div_eq_inv_mul]
    refine (h.fine hs hp hR hr ht hb hc.le).trans ?_
    rw [mul_add,eq]
    apply add_le_add
    · have hfac : (p.factorial:ℝ) ≤ (p:ℝ)^p := by exact_mod_cast Nat.factorial_le_pow p
      change _ * (_ * M) ≤ _ * (_ * M)
      unfold r
      rw [div_pow,mul_pow,mul_pow,he]
      calc
        _ = (1024:ℝ)^p * L * (R^p * s / (p:ℝ)^p * M) := by
          rw [show (1024:ℝ) = 8*128 by norm_num,mul_pow]
          ring
        _ ≤ _ := by gcongr; norm_num
    calc
      _ = (32:ℝ)^p * L * (D * s ^ (-(loss d / p))) := by
        rw [show (32:ℝ) = 8*(2*2) by norm_num,mul_pow (8:ℝ),mul_pow (2:ℝ)]
        ring
      _ ≤ _ := by gcongr; norm_num
  have hu : 1 ≤ 256*t := by
    apply le_of_mul_le_mul_left _ hR
    linarith
  have hx : (8*R)^p ≤ 2048^p * R^p * s := by
    rw [← he,← mul_pow,← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
  refine (h.trivial hR μ ν).trans (le_trans ?_ (le_add_of_nonneg_right (by positivity)))
  change _ * M ≤ _ * (_ * M)
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hx hn) hf.le) ha).trans_eq (by ring)

end TruthMines.Zolotarev
