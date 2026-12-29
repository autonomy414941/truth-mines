module

public import TruthMines.Results.SpherePackingArc.Periodic
import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A fixed saving in every sufficiently large dimension

The only external input to `uniform_periodic_arc` is the integer-parameter
case of Peng–Wu Proposition 1, explicitly quantified over the measure
pairs of `attainable`. The finite and periodic alternatives do not require
this input. Embedding a configuration with one extra zero coordinate
handles odd dimensions without changing any pair distance.
-/

public section
noncomputable section
open Real
namespace SpherePackingArc

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {d : ℕ}

private lemma pad (P : Indices d →+ E) (X : ι → E)
    {k : ℕ} (hk : 0 < k) (hd : Module.finrank ℝ E ≤ 2*k) {q : ℝ} (hq : 0 < q)
    (hsep : ∀ a b, a ≠ b → k * q ≤ π * ‖centers P X a - centers P X b‖ ^ 2)
    (hgap : ¬attainable k (Real.exp (saving/2) * q)) {z : ℂ} (hz : z ∈ window) :
    Summable (cellSum P X (complexGauss z)) ∧
      z.re ^ k * ‖(∑' g, cellSum P X (complexGauss z) g) - (Fintype.card ι : ℂ)‖ ≤
        3 * Fintype.card ι * Real.exp (-(k : ℝ) * (saving/2)) := by
  let F := EuclideanSpace ℝ (Fin (2*k - Module.finrank ℝ E))
  let j : E →+ WithLp 2 (E × F) :=
    ((WithLp.linearEquiv 2 ℝ (E × F)).symm.toLinearMap.comp
      (LinearMap.inl ℝ E F)).toAddMonoidHom
  have hj (x : E) : ‖j x‖ = ‖x‖ := by
    change ‖WithLp.toLp 2 (x, (0 : F))‖ = _
    simp
  have hdim : Module.finrank ℝ (WithLp 2 (E × F)) = 2*k := by
    rw [(WithLp.linearEquiv 2 ℝ (E × F)).finrank_eq, Module.finrank_prod]
    simp [F, finrank_euclideanSpace, Nat.add_sub_of_le hd]
  let P' := j.comp P
  let X' := j ∘ X
  have hs (a b) (h : a ≠ b) :
      k * q ≤ π * ‖centers P' X' a - centers P' X' b‖ ^ 2 := by
    have he (c) : centers P' X' c = j (centers P X c) := by
      simp [centers, P', X']
    rw [he, he, ← map_sub, hj]
    exact hsep a b h
  have he : cellSum P' X' (complexGauss z) = cellSum P X (complexGauss z) := by
    funext g
    unfold cellSum complexGauss
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    change Complex.exp (_ * (‖j (P g) + (j (X i) - j (X l))‖ : ℂ)^2) = _
    rw [← map_sub, ← map_add, hj]
  have H := ((periodic_arc_or_larger_gap P' X' hk hdim hq hs).resolve_right hgap z hz).2
  rwa [he] at H

private lemma unpad_bound {m a A B : ℝ} {k : ℕ}
    (hk : m ≤ k) (hk' : (k : ℝ) ≤ m + 1) (hm : 12288 / saving ≤ m)
    (ha : 1/1024 < a) (ha' : a < 1/256) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : a^k * A ≤ 3 * B * Real.exp (-(k : ℝ) * (saving/2))) :
    a^m * A ≤ B * Real.exp (-(m * (saving/4))) := by
  have ha0 : 0 < a := by linarith
  have ha1 : a^m ≤ 1024 * a^k := by
    have ht := Real.rpow_le_rpow_of_exponent_ge ha0 (by linarith) hk'
    rw [Real.rpow_add ha0, Real.rpow_one, Real.rpow_natCast] at ht
    linarith [mul_le_mul_of_nonneg_left ha.le (Real.rpow_nonneg ha0.le m)]
  have ht : 3072 ≤ Real.exp (m*(saving/4)) := by
    linarith [(div_le_iff₀ saving_pos).mp hm, Real.add_one_le_exp (m*(saving/4))]
  calc
    _ ≤ (1024 * a^k) * A := mul_le_mul_of_nonneg_right ha1 hA
    _ ≤ 1024 * (3 * B * Real.exp (-(k : ℝ) * (saving/2))) := by
      rw [mul_assoc]
      gcongr
    _ = B * (3072 * Real.exp (-(k : ℝ) * (saving/2))) := by ring
    _ ≤ B * (Real.exp (m*(saving/4)) * Real.exp (-(k : ℝ) * (saving/2))) := by
      gcongr
    _ ≤ _ := by
      rw [← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by nlinarith [mul_le_mul_of_nonneg_right hk saving_pos.le])) hB

/-- Uniform cancellation near the critical separation, for arbitrary motifs
and in every large ambient dimension. The sole input is the fixed-gap
specialization of Peng–Wu Proposition 1. The threshold and the margin
are independent of dimension, period rank, motif size and window point. -/
theorem uniform_periodic_arc
    (gap : ∀ c : ℝ, 0 < c → ∃ K : ℝ, ∀ k : ℕ, 0 < k → K ≤ k →
      ¬attainable k (2/π + c)) :
    ∃ δ M : ℝ, 0 < δ ∧ δ < 2/π ∧ 0 < M ∧
      ∀ {n d : ℕ} {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
        [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
        M ≤ (n : ℝ)/2 → Module.finrank ℝ E = n →
        ∀ (P : Indices d →+ E) (X : ι → E),
          (∀ a b, a ≠ b →
            ((n : ℝ)/2) * (2/π - δ) ≤ π * ‖centers P X a - centers P X b‖ ^ 2) →
          ∀ z ∈ window, Summable (cellSum P X (complexGauss z)) ∧
            z.re ^ ((n : ℝ)/2) * ‖(∑' g, cellSum P X (complexGauss z) g) -
              (Fintype.card ι : ℂ)‖ ≤
            Fintype.card ι * Real.exp (-(((n : ℝ)/2) * (saving/4))) := by
  let p := 2/π
  let D := Real.exp (saving/2)
  have hp : 0 < p := by unfold p; positivity
  have hD : 1 < D := Real.one_lt_exp_iff.mpr (half_pos saving_pos)
  have hD0 : 0 < D := by linarith
  let c := (D-1)*p/4
  have hc : 0 < c := by dsimp [c]; exact div_pos (mul_pos (by linarith) hp) (by norm_num)
  let δ := c/D
  have hδ : 0 < δ := div_pos hc hD0
  have hδp : δ < p := (div_lt_iff₀ hD0).mpr (by dsimp [c]; nlinarith)
  obtain ⟨K,hK⟩ := gap c hc
  refine ⟨δ, max (12288/saving) (max K ((p+c)/(2*c))), hδ, hδp,
    lt_of_lt_of_le (div_pos (by norm_num) saving_pos) (le_max_left _ _), ?_⟩
  intro n d ι E _ _ _ _ hm hd P X hsep z hz
  let k := (n+1)/2
  have hk : n ≤ 2*k := by dsimp [k]; omega
  have hk' : 2*k ≤ n+1 := by dsimp [k]; omega
  have hmk : (n : ℝ)/2 ≤ k := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2), mul_comm]
    exact_mod_cast hk
  have hkm : (k : ℝ) ≤ (n : ℝ)/2 + 1 := by
    have hh : 2*(k:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast hk'
    linarith
  simp only [max_le_iff] at hm
  obtain ⟨hm1,hm2,hm3⟩ := hm
  have hk0 : 0 < k := Nat.cast_pos.mp
    ((div_pos (by norm_num) saving_pos).trans_le (hm1.trans hmk))
  have hc' := (div_le_iff₀ (by positivity : 0 < 2*c)).mp hm3
  have hkc : (k:ℝ) * ((p+c)/D) ≤ ((n:ℝ)/2) * (p-δ) := by
    rw [← mul_div_assoc, div_le_iff₀ hD0, mul_assoc]
    have ht : (p-δ)*D = p+c+2*c := by
      rw [sub_mul, show δ*D = c from div_mul_cancel₀ _ hD0.ne']
      unfold c
      ring
    rw [ht]
    linarith [mul_le_mul_of_nonneg_right hkm (add_pos hp hc).le]
  have no : ¬attainable k (D * ((p+c)/D)) := by
    rw [mul_div_cancel₀ _ hD0.ne']
    exact hK k hk0 (hm2.trans hmk)
  have h := pad P X hk0 (hd.le.trans hk) (div_pos (add_pos hp hc) hD0)
    (fun a b h => hkc.trans (hsep a b h)) no hz
  exact ⟨h.1, unpad_bound hmk hkm hm1 hz.1 hz.2.1 (norm_nonneg _) (Nat.cast_nonneg _) h.2⟩

end SpherePackingArc
