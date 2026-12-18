module

public import TruthMines.Core.NumberTheory.PowerFree.EulerSieve
public import TruthMines.Core.NumberTheory.Vojta.Unbounded.BelyiPolynomial
public import TruthMines.Core.NumberTheory.AbcCounting.SignedTriples
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Localization.Integral

/-!
# Integral Belyi two-fibre pullbacks and `abc` power-divisor moments for separable polynomials

Marked Belyi polynomial pullback, primitive signed-triple projection, and `abc`-driven weighted
power-divisor bounds for separable integer polynomials (`Simple F`), consumed by
`PolynomialPowerFree`, `UniformSquarefree`, and `IntegralTwists`:

* **Integral marked Belyi cover**: `Pullback F` and `Simple.cover` constructing `P, T ∈ ℤ[X]` and
  nonzero `D, B ∈ ℤ` with `0 < P.natDegree`, `T.natDegree = P.natDegree + 1`, `F ∣ T`, and
  `P * (P - C D) ∣ C B * T ^ w`.
* **Primitive triple projection and growth**: `Pullback.raw`, `Pullback.triple`,
  `Pullback.solution`, `Pullback.heights`, `Pullback.radical_gain`, `Pullback.multiplicity`,
  `Pullback.growth`, and `Pullback.bounds`.
* **Separable power-divisor moments and frequency summability**: `Simple.large_values`,
  `large_values` (`LargeValues F ε` from `AbcCounting.signed_count`), `power_divisors`
  (`Weighted F ε`), and `frequencies` (`Summable (frequency F k)` for `Simple F` and `2 ≤ k`).
-/

@[expose] public noncomputable section

open Filter Polynomial Real Finset UniqueFactorizationMonoid
  TruthMines.Core.NumberTheory
  TruthMines.Core.NumberTheory.AbcCounting
open scoped nonZeroDivisors

namespace TruthMines.Core.NumberTheory.PowerFree

/-- The arithmetic data of a marked Belyi polynomial. -/
structure Pullback (F : ℤ[X]) where
  P : ℤ[X]
  T : ℤ[X]
  D : ℤ
  B : ℤ
  w : ℕ
  d_ne : D ≠ 0
  b_ne : B ≠ 0
  positive : 0 < P.natDegree
  degree : T.natDegree = P.natDegree + 1
  marked : F ∣ T
  support : P * (P - C D) ∣ C B * T ^ w

private lemma integral_multiple (R : ℚ[X]) :
    ∃ (P : ℤ[X]) (d : ℤ), d ≠ 0 ∧ P.map (algebraMap ℤ ℚ) = C (d : ℚ) * R := by
  obtain ⟨d,hd,h⟩ := IsLocalization.integerNormalization_spec ℤ⁰ R
  refine ⟨_, d, mem_nonZeroDivisors_iff_ne_zero.mp hd, h.trans ?_⟩
  rw [← Int.cast_smul_eq_zsmul ℚ, smul_eq_C_mul]

private lemma clear_division {U V : ℤ[X]}
    (h : U.map (algebraMap ℤ ℚ) ∣ V.map (algebraMap ℤ ℚ)) :
    ∃ b : ℤ, b ≠ 0 ∧ U ∣ C b * V := by
  obtain ⟨H,hH⟩ := h
  obtain ⟨G,b,hb,hG⟩ := integral_multiple H
  refine ⟨b,hb,G,?_⟩
  apply Polynomial.map_injective (algebraMap ℤ ℚ) (FaithfulSMul.algebraMap_injective ℤ ℚ)
  rw [Polynomial.map_mul, Polynomial.map_mul, map_C, hG, hH, eq_intCast]
  ring

private lemma marked_cover {F : ℚ[X]} (hF : F.Separable) :
    ∃ R E : ℚ[X], 0 < R.natDegree ∧ E.natDegree = R.natDegree + 1 ∧ F ∣ E ∧
      R * (R - 1) ∣ E ^ (R * (R - 1)).natDegree := by
  classical
  let f := algebraMap ℚ (AlgebraicClosure ℚ)
  obtain ⟨R,E,hR,hE,_,hdiv,hmarks⟩ := Vojta.Unbounded.exists_belyi (F.map f).roots.toFinset
  refine ⟨R,E,hR,hE,?_,hdiv⟩
  have hn : E.map f ≠ 0 :=
    ne_zero_of_natDegree_gt (show 0 < (E.map f).natDegree by rw [natDegree_map, hE]; omega)
  rw [← map_dvd_map' f, IsAlgClosed.dvd_iff_roots_le_roots hF.map.ne_zero hn,
    Multiset.le_iff_subset (nodup_roots hF.map)]
  intro x hx
  rw [mem_roots hn, IsRoot, eval_map]
  exact hmarks x (Multiset.mem_toFinset.mpr hx)

theorem Simple.cover {F : ℤ[X]} (hF : Simple F) : Nonempty (Pullback F) := by
  obtain ⟨R,E,hR,hE,⟨H,hH⟩,hdiv⟩ := marked_cover hF
  obtain ⟨P,d,hd,hP⟩ := integral_multiple R
  obtain ⟨G,g,hg,hG⟩ := integral_multiple H
  let T := F * G
  let w := (R * (R - 1)).natDegree
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have hg' : (g : ℚ) ≠ 0 := by exact_mod_cast hg
  have ht : T.map (algebraMap ℤ ℚ) = C (g : ℚ) * E := by
    rw [show T = F * G from rfl, Polynomial.map_mul, hH, hG]
    ring
  have hp : (P * (P - C d)).map (algebraMap ℤ ℚ) = C (d : ℚ) ^ 2 * (R * (R - 1)) := by
    rw [Polynomial.map_mul, Polynomial.map_sub, hP, map_C, eq_intCast]
    ring
  have hdvd : (P * (P - C d)).map (algebraMap ℤ ℚ) ∣ (T ^ w).map (algebraMap ℤ ℚ) := by
    rw [hp, Polynomial.map_pow, ht, mul_pow]
    exact mul_dvd_mul ((((isUnit_iff_ne_zero.mpr hd').map C).pow 2).dvd) hdiv
  obtain ⟨b,hb,hs⟩ := clear_division hdvd
  have hinj := FaithfulSMul.algebraMap_injective ℤ ℚ
  have he : P.natDegree = R.natDegree := by
    rw [← natDegree_map_eq_of_injective hinj, hP, natDegree_C_mul hd']
  refine ⟨⟨P,T,d,b,w,hd,hb,he.symm ▸ hR,?_,dvd_mul_right ..,hs⟩⟩
  rw [← natDegree_map_eq_of_injective hinj T, ht, natDegree_C_mul hg', hE, he]

namespace Pullback

variable {F : ℤ[X]} (f : Pullback F)

def raw (n : ℕ) : Signed := (f.P.eval (n : ℤ), f.D - f.P.eval (n : ℤ), -f.D)

def triple (n : ℕ) : Signed := reduce (common (f.raw n)) (f.raw n)

lemma solution {n : ℕ} (ht : f.T.eval (n : ℤ) ≠ 0) : Solution (f.raw n) := by
  have hn : f.B * f.T.eval (n : ℤ) ^ f.w ≠ 0 := mul_ne_zero f.b_ne (pow_ne_zero _ ht)
  have hd := Polynomial.eval_dvd (x := (n : ℤ)) f.support
  rw [eval_mul, eval_sub, eval_C, eval_mul, eval_C, eval_pow] at hd
  obtain ⟨hl,hr⟩ := mul_ne_zero_iff.mp (ne_zero_of_dvd_ne_zero hn hd)
  exact ⟨by simp [raw], hl, sub_ne_zero.mpr (sub_ne_zero.mp hr).symm, neg_ne_zero.mpr f.d_ne⟩

lemma common_dvd {n : ℕ} (h : Solution (f.raw n)) :
    common (f.raw n) ∣ f.D.natAbs := by
  have hu : (common (f.raw n) : ℤ) * (f.triple n).2.2 = -f.D :=
    congrArg (fun u : Signed => u.2.2) (recover h)
  exact Int.natCast_dvd.mp (dvd_neg.mp ⟨_,hu.symm⟩)

lemma same_value {i j : ℕ} (hi : Solution (f.raw i)) (hj : Solution (f.raw j))
    (h : f.triple i = f.triple j) : f.P.eval (i : ℤ) = f.P.eval (j : ℤ) := by
  have h₁ : dilate (common (f.raw i)) (f.triple i) = f.raw i := recover hi
  have h₂ : dilate (common (f.raw j)) (f.triple j) = f.raw j := recover hj
  rw [h] at h₁
  have hn : (f.triple j).2.2 ≠ 0 := (primitive_reduce hj).1.2.2.2
  have he : common (f.raw i) = common (f.raw j) := by
    apply Int.ofNat_inj.mp
    apply mul_left_injective₀ hn
    exact (congrArg (fun u : Signed => u.2.2) h₁).trans
      (congrArg (fun u : Signed => u.2.2) h₂).symm
  rw [he, h₂] at h₁
  exact congrArg (fun u : Signed => u.1) h₁.symm

lemma heights {n : ℕ} (h : Solution (f.raw n)) :
    value f.P n ≤ f.D.natAbs * peak (f.triple n) ∧
      peak (f.triple n) ≤ value f.P n + f.D.natAbs := by
  have h₁ : peak (f.raw n) = common (f.raw n) * peak (f.triple n) := by
    rw [← peak_dilate, triple, recover h]
  constructor
  · exact (show value f.P n ≤ peak (f.raw n) from le_max_left ..).trans
      (h₁.trans_le (Nat.mul_le_mul_right _
        (Nat.le_of_dvd (Int.natAbs_pos.mpr f.d_ne) (f.common_dvd h))))
  · calc
      _ ≤ peak (f.raw n) := h₁.symm ▸ Nat.le_mul_of_pos_left _ (common_pos h)
      _ ≤ _ := by simp only [peak, raw, value]; omega

private lemma product_dvd {n : ℕ} (h : Solution (f.raw n)) :
    (f.triple n).1.natAbs * (f.triple n).2.1.natAbs * (f.triple n).2.2.natAbs ∣
      f.D.natAbs * f.B.natAbs * value f.T n ^ f.w := by
  have hd := Polynomial.eval_dvd (x := (n : ℤ)) f.support
  rw [eval_mul, eval_sub, eval_C, eval_mul, eval_C, eval_pow] at hd
  have ht := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow,
    ← Int.natAbs_neg (_ - _), neg_sub] at ht
  calc
    _ ∣ (f.raw n).1.natAbs * (f.raw n).2.1.natAbs * (f.raw n).2.2.natAbs := by
      conv_rhs => rw [← recover h]
      simp only [dilate, Int.natAbs_mul]
      exact mul_dvd_mul (mul_dvd_mul (dvd_mul_left _ _) (dvd_mul_left _ _)) (dvd_mul_left _ _)
    _ ∣ _ := by
      simp only [raw, Int.natAbs_neg, value]
      rw [mul_comm _ f.D.natAbs, mul_assoc]
      exact mul_dvd_mul_left _ ht

lemma radical_gain {n : ℕ} (ht : f.T.eval (n : ℤ) ≠ 0) :
    productRad (f.triple n) * excess (value F n) ≤ f.D.natAbs * f.B.natAbs * value f.T n := by
  have hv : value f.T n ≠ 0 := (Int.natAbs_pos.mpr ht).ne'
  have hc : f.D.natAbs * f.B.natAbs ≠ 0 :=
    mul_ne_zero (Int.natAbs_pos.mpr f.d_ne).ne' (Int.natAbs_pos.mpr f.b_ne).ne'
  have hh : productRad (f.triple n) ≤ f.D.natAbs * f.B.natAbs * radical (value f.T n) := by
    rw [productRad, ABC.radical_eq]
    apply Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero hc) (Nat.radical_pos _))
    exact (radical_dvd_radical (f.product_dvd (f.solution ht))
      (mul_ne_zero hc (pow_ne_zero _ hv))).trans
      (radical_mul_dvd.trans (mul_dvd_mul radical_dvd_self radical_pow_dvd))
  calc
    _ ≤ _ := Nat.mul_le_mul_right (excess (value F n)) hh
    _ = _ := mul_assoc _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _
      (marked_le (Int.natAbs_dvd_natAbs.mpr (Polynomial.eval_dvd f.marked)) hv)

end Pullback

theorem Pullback.multiplicity {F : ℤ[X]} (f : Pullback F) (s : Finset ℕ)
    (h : ∀ i ∈ s, Solution (f.raw i)) :
    #s ≤ f.P.natDegree * #(s.image f.triple) := by
  apply card_le_mul_card_image
  intro u hu
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  let G := f.P - C (f.P.eval (i : ℤ))
  have hg : G.natDegree = f.P.natDegree :=
    natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_C]; exact f.positive)
  rw [← hg]
  apply count_roots (ne_zero_of_natDegree_gt (f.positive.trans_eq hg.symm))
  intro j hj
  obtain ⟨hj,he⟩ := mem_filter.mp hj
  rw [show G = _ from rfl, eval_sub, eval_C]
  exact sub_eq_zero.mpr (f.same_value (h j hj) (h i hi) he)

private lemma real_eval (P : ℤ[X]) (n : ℕ) :
    (value P n : ℝ) = |(P.map (algebraMap ℤ ℝ)).eval (n : ℝ)| := by
  have he := eval_map_apply (p := P) (algebraMap ℤ ℝ) (n : ℤ)
  simp only [eq_intCast, Int.cast_natCast] at he
  rw [he, value, ← Int.cast_abs]
  rw [← Int.natCast_natAbs, Int.cast_natCast]

private lemma comparable {P Q : ℤ[X]} (hp : 0 < P.natDegree) (he : P.natDegree = Q.natDegree) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ᶠ n : ℕ in atTop,
      0 < value P n ∧ (value P n : ℝ) ≤ c * value Q n := by
  let p := P.map (algebraMap ℤ ℝ)
  let q := Q.map (algebraMap ℤ ℝ)
  have hinj := FaithfulSMul.algebraMap_injective ℤ ℝ
  have hn : p.natDegree = P.natDegree := natDegree_map_eq_of_injective hinj _
  have hm : q.natDegree = Q.natDegree := natDegree_map_eq_of_injective hinj _
  have hv : 0 < p.natDegree := hp.trans_eq hn.symm
  have he' : p.natDegree = q.natDegree := hn.trans (he.trans hm.symm)
  have hd : 0 < p.degree := natDegree_pos_iff_degree_pos.mp hv
  have hd' : 0 < q.degree := natDegree_pos_iff_degree_pos.mp (hv.trans_eq he')
  have heq : p.degree = q.degree := by
    rw [degree_eq_natDegree (ne_zero_of_natDegree_gt hv),
      degree_eq_natDegree (ne_zero_of_natDegree_gt (hv.trans_eq he')), he']
  let r := |p.leadingCoeff / q.leadingCoeff|
  have hlim := (p.div_tendsto_atTop_leadingCoeff_div_of_degree_eq q heq).abs
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  refine ⟨r+1, le_add_of_nonneg_left (abs_nonneg _), ?_⟩
  filter_upwards [ht.eventually ((p.abs_tendsto_atTop hd).eventually_gt_atTop 0),
    ht.eventually ((q.abs_tendsto_atTop hd').eventually_gt_atTop 0),
    ht.eventually (hlim.eventually (gt_mem_nhds (show r < r+1 by linarith)))] with n ha hb hu
  simp only [abs_div] at hu
  refine ⟨?_,?_⟩
  · have hh : (0 : ℝ) < value P n := (real_eval P n).symm ▸ ha
    exact_mod_cast hh
  · rw [real_eval, real_eval]
    exact (div_lt_iff₀ hb).mp hu |>.le

theorem Pullback.growth {F : ℤ[X]} (f : Pullback F) :
    ∃ A B : ℝ, 1 ≤ A ∧ 1 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
      f.T.eval (n : ℤ) ≠ 0 ∧ (value f.P n : ℝ) ≤ A * (n : ℝ)^f.P.natDegree ∧
        (value f.T n : ℝ) ≤ B * (n * (value f.P n : ℝ)) := by
  obtain ⟨A,hA,hp⟩ := comparable (Q := X ^ f.P.natDegree) f.positive
    (natDegree_X_pow ..).symm
  have ht : 0 < f.T.natDegree := by rw [f.degree]; omega
  obtain ⟨B,hB,hq⟩ := comparable (Q := X * f.P) ht
    (f.degree.trans (natDegree_X_mul (ne_zero_of_natDegree_gt f.positive)).symm)
  refine ⟨A,B,hA,hB,?_⟩
  filter_upwards [hp,hq] with n hn hm
  refine ⟨Int.natAbs_pos.mp hm.1, ?_, ?_⟩
  · simpa only [value, eval_pow, eval_X, Int.natAbs_pow, Int.natAbs_natCast, Nat.cast_pow] using hn.2
  · simpa only [value, eval_mul, eval_X, Int.natAbs_mul, Int.natAbs_natCast, Nat.cast_mul] using hm.2

theorem Pullback.bounds {F : ℤ[X]} (f : Pullback F) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      Solution (f.raw n) ∧ (peak (f.triple n) : ℝ) ≤ K * (n : ℝ)^f.P.natDegree ∧
        (productRad (f.triple n) : ℝ) * weight F n ≤ K * n * peak (f.triple n) := by
  obtain ⟨A,B,hA,hB,hu⟩ := f.growth
  let d : ℝ := f.D.natAbs
  let b : ℝ := f.B.natAbs
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hb : 0 ≤ b := Nat.cast_nonneg _
  refine ⟨max (A+d) (d*b*B*d), le_max_of_le_left (by linarith), ?_⟩
  filter_upwards [hu, eventually_ge_atTop 1] with n hn hn'
  obtain ⟨ht,hp,hq⟩ := hn
  have hs := f.solution ht
  obtain ⟨hl,hh⟩ := f.heights hs
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn'
  refine ⟨hs, ?_, ?_⟩
  · have hh' : (peak (f.triple n) : ℝ) ≤ value f.P n + d := by unfold d; exact_mod_cast hh
    calc
      _ ≤ _ := hh'
      _ ≤ A * (n : ℝ)^f.P.natDegree + d * (n : ℝ)^f.P.natDegree :=
        add_le_add hp (le_mul_of_one_le_right hd (one_le_pow₀ hn1))
      _ ≤ _ := by rw [← add_mul]; gcongr; exact le_max_left ..
  · have hl' : (value f.P n : ℝ) ≤ d * peak (f.triple n) := by unfold d; exact_mod_cast hl
    have hg : (productRad (f.triple n) : ℝ) * weight F n ≤ d*b*value f.T n := by
      unfold weight d b
      exact_mod_cast f.radical_gain ht
    calc
      _ ≤ _ := hg
      _ ≤ d*b * (B * (n * (d * peak (f.triple n)))) := by
        have hB' : 0 < B := by linarith
        apply mul_le_mul_of_nonneg_left (hq.trans _) (by positivity)
        gcongr
      _ = d*b*B*d * n * peak (f.triple n) := by ring
      _ ≤ _ := by gcongr; exact le_max_right ..

private lemma high_values {F : ℤ[X]} (f : Pullback F) {ε : ℝ}
    (hu : SignedBound (ε / f.P.natDegree)) :
    ∃ (M : ℕ) (C : ℝ), 0 < C ∧ ∀ (N : ℕ), 1 ≤ N → ∀ (Y : ℝ), 0 < Y →
      ∀ s ⊆ range N, (∀ n ∈ s, M ≤ n ∧ Y ≤ weight F n) →
        (#s : ℝ) * Y ≤ C * (N : ℝ) ^ (1 + ε) := by
  obtain ⟨K,hK,h⟩ := f.bounds
  obtain ⟨M,hM⟩ := eventually_atTop.1 h
  obtain ⟨C,hC,hc⟩ := hu
  let d := f.P.natDegree
  let δ : ℝ := ε / d
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr f.positive
  have hk : 0 < K := zero_lt_one.trans_le hK
  refine ⟨M, d*C*K^δ*K, by positivity, ?_⟩
  intro N hN Y hY s hs hy
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn := zero_lt_one.trans_le hN'
  have hu' := hc (K * (N : ℝ)^d) (K*N/Y)
    (one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hN')) (by positivity) (s.image f.triple)
  have hc' : (#(s.image f.triple) : ℝ) ≤ C * (K * (N : ℝ)^d)^δ * (K*N/Y) := by
    apply hu'
    intro t ht
    obtain ⟨n,hns,rfl⟩ := mem_image.mp ht
    obtain ⟨hs',hh,hr⟩ := hM n (hy n hns).1
    have hnN : (n : ℝ) ≤ N := Nat.cast_le.mpr (mem_range.mp (hs hns)).le
    refine ⟨primitive_reduce hs', hh.trans ?_, ?_⟩
    · gcongr
    · rw [div_mul_eq_mul_div, le_div_iff₀ hY]
      exact (mul_le_mul_of_nonneg_left (hy n hns).2 (Nat.cast_nonneg _)).trans (hr.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnN hk.le) (Nat.cast_nonneg _)))
  have hs' : (#s : ℝ) ≤ d * (#(s.image f.triple) : ℝ) := by
    exact_mod_cast f.multiplicity s (fun n hn => (hM n (hy n hn).1).1)
  have heq : ((N : ℝ)^d)^δ = (N : ℝ)^ε := by
    rw [← rpow_natCast_mul hn.le, show (d : ℝ) * δ = ε from mul_div_cancel₀ _ hd.ne']
  calc
    _ ≤ d * (C * (K * (N : ℝ)^d)^δ * (K*N/Y)) * Y :=
      mul_le_mul_of_nonneg_right (hs'.trans (mul_le_mul_of_nonneg_left hc' hd.le)) hY.le
    _ = _ := by
      rw [mul_rpow hk.le (by positivity), heq, rpow_add hn, rpow_one]
      field_simp

theorem Simple.large_values {F : ℤ[X]} (hF : Simple F) (hu : ∀ δ : ℝ, 0 < δ → SignedBound δ)
    {ε : ℝ} (he : 0 < ε) : LargeValues F ε := by
  obtain ⟨f⟩ := hF.cover
  obtain ⟨M,C,hC,h⟩ := high_values f (ε := ε) (hu _ (div_pos he (Nat.cast_pos.mpr f.positive)))
  let B := ∑ n ∈ range M, weight F n
  have hb : 0 ≤ B := sum_nonneg (fun _ _ => weight_nonneg ..)
  refine ⟨B+C, by positivity, ?_⟩
  intro N hN Y hY s hs hy
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hlarge := h N hN Y hY (s \ range M) (sdiff_subset.trans hs)
    (fun n hn => ⟨Nat.le_of_not_gt (fun h => (mem_sdiff.mp hn).2 (mem_range.mpr h)),
      hy n (mem_sdiff.mp hn).1⟩)
  have hsmall : (#(s ∩ range M) : ℝ) * Y ≤ B := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply (sum_le_sum (g := weight F) (fun i hi => hy i (mem_inter.mp hi).1)).trans
    exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => weight_nonneg ..)
  rw [← card_sdiff_add_card_inter s (range M), Nat.cast_add, add_mul, add_comm B,
    add_mul]
  exact add_le_add hlarge (hsmall.trans (le_mul_of_one_le_right hb (one_le_rpow hn (by linarith))))

theorem large_values {F : ℤ[X]} (hF : Simple F) {ε : ℝ} (he : 0 < ε) : LargeValues F ε :=
  hF.large_values TruthMines.Core.NumberTheory.AbcCounting.signed_count he

theorem power_divisors {F : ℤ[X]} (hF : Simple F) (ε : ℝ) (he : 0 < ε) : Weighted F ε :=
  weighted_of_tails (fun _ => large_values hF) he

theorem frequencies {F : ℤ[X]} {k : ℕ} (hF : Simple F) (hk : 2 ≤ k) : Summable (frequency F k) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  exact summable_frequency hF.ne_zero (power_divisors hF) (by omega)

end TruthMines.Core.NumberTheory.PowerFree
