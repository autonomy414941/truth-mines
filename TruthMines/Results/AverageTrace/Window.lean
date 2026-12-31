module

public import TruthMines.Results.AverageTrace.Skip
public import TruthMines.Results.AverageTrace.Weighted
public import TruthMines.Results.AverageTrace.Comparison

/-!
# A test on a short observed window
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests
open scoped ComplexConjugate

variable {x y w : Bits} {p : Parameter} {i j k l m n N R r s d : ℕ}
variable {a b c t u δ E B L : ℝ} {z v q : ℂ}
variable {f g h : Bits → ℂ} {α β γ : ℂ}

variable {W : ℕ}

private lemma hard_real (h : hard p m W k x y) (hL : 0 < L)
    {g : Test} (hg : ∀ u : Bits, u.length ≤ W → |g u| ≤ L) :
    |probe p x (cut W g) k - probe p y (cut W g) k| ≤ 3 * precision m * L := by
  let G (u : Bits) := L⁻¹ * g (u.take W)
  have he : bounded G := by
    intro u
    rw [show G u = g (u.take W)/L by rw [div_eq_inv_mul],abs_div,abs_of_pos hL]
    exact (div_le_one hL).mpr (hg _ (by simp))
  have hh := h G he
  simp only [probe,cut,G,List.take_take,min_self,Experiment.mul,← mul_sub,abs_mul,abs_inv,
    abs_of_pos hL] at hh
  rw [← div_eq_inv_mul] at hh
  exact (div_le_iff₀ hL).mp hh

lemma hard.complex (h : hard p m W k x y) (hL : 0 < L)
    (hf : ∀ u : Bits, u.length ≤ W → ‖f u‖ ≤ L) :
    ‖observed p (fun u => f (u.take W)) k x - observed p (fun u => f (u.take W)) k y‖ ≤
      6 * precision m * L := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re,Complex.sub_im]
  have hr := hard_real h hL (g := fun u => (f u).re)
    fun u hu => (Complex.abs_re_le_norm _).trans (hf u hu)
  have hi := hard_real h hL (g := fun u => (f u).im)
    fun u hu => (Complex.abs_im_le_norm _).trans (hf u hu)
  exact (add_le_add hr hi).trans_eq (by ring)

lemma observed_cut (p : Parameter) (hx : x.length ≤ N)
    (hf : ∀ u : Bits, u.length ≤ N → ‖f u-f (u.take W)‖ ≤ t) (k : ℕ) :
    ‖observed p f k x - observed p (fun u => f (u.take W)) k x‖ ≤ t := by
  unfold observed
  rw [← cm_sub]
  apply cm_bound
  intro u hu
  apply hf
  have := trace_le hu
  rw [List.length_drop]
  omega

lemma hard.window (h : hard p m W k x y) (hL : 0 < L)
    (hx : x.length ≤ N) (hy : y.length ≤ N) (hW : W ≤ N)
    (hf : ∀ u : Bits, u.length ≤ N → ‖invTest p f u‖ ≤ L)
    (ht : ∀ u : Bits, u.length ≤ N → ‖invTest p f u-invTest p f (u.take W)‖ ≤ t)
    (hq : ‖q‖ ≤ 2*L) (hix : i ≤ x.length) (hiy : i ≤ y.length)
    (hu : ∀ j ≤ i, ‖f (x.drop j)-f (y.drop j)-q‖ ≤ ‖q‖/4)
    (hk : (k:ℝ) ≤ rate p / 2 * i) :
    3*‖q‖/4 ≤ (6 * precision m + 4*exp (-(rate p/2)^2*i/8))*L + 2*t := by
  have hs := skip hf hq hx hy hix hiy hu k
  have he := mul_le_mul_of_nonneg_left (bin_short hk) (by positivity : 0 ≤ 4*L)
  have hb := h.complex hL (f := invTest p f) fun u hlen => hf u (hlen.trans hW)
  have ha := observed_cut p hx ht k
  have hc := observed_cut p hy ht k
  let T := observed p (invTest p f) k
  let V := observed p (fun u => invTest p f (u.take W)) k
  have h₁ := norm_sub_le_norm_sub_add_norm_sub (T x) (V x) (T y)
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (V x) (V y) (T y)
  rw [norm_sub_rev (V y)] at h₂
  have h₄ := norm_sub_le_norm_sub_add_norm_sub q (T x-T y) 0
  rw [sub_zero,sub_zero,norm_sub_rev q] at h₄
  unfold T V at *
  linarith

end

end TruthMines.Results.AverageTrace
