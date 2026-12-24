import TruthMines.TwinPrimeActiveTubeBounds.ActiveTubeReduction

/-!
# A pairwise integral criterion for the enlarged Maynard constant

The numerical input concerns just one real integration variable. The proof
below transfers it to every admissible signed test on the enlarged simplex.
-/

set_option autoImplicit false

open MeasureTheory
open TruthMines.TwinPrimeActiveTubeBounds

open TruthMines.Core.NumberTheory.Sieve

namespace TruthMines.MaynardEnlargedCeiling

noncomputable section


/-- A reciprocal positive matrix on an arbitrary finite set has reciprocal
row sums adding to at most one. -/
private lemma sum_inv_rows {ι : Type*} [Fintype ι] (S : Finset ι)
    (q : ι → ι → ℝ) (hpos : ∀ i j, 0 < q i j)
    (hrec : ∀ i j, q i j * q j i = 1) :
    ∑ i ∈ S, (∑ j ∈ S, q i j)⁻¹ ≤ 1 := by
  let r := fun i => ∑ j ∈ S, q i j
  let z := fun i => (r i)⁻¹
  have hr : ∀ i ∈ S, 0 < r i := fun i hi =>
    Finset.sum_pos (fun j _ => hpos i j) ⟨i, hi⟩
  have hz : ∀ i ∈ S, ∑ j ∈ S, q i j * (z i)^2 = z i := by
    intro i hi
    rw [← Finset.sum_mul]
    change r i * ((r i)⁻¹)^2 = (r i)⁻¹
    field_simp [(hr i hi).ne']
  have hp (i j : ι) :
      2 * (z i * z j) ≤ q i j * (z i)^2 + q j i * (z j)^2 := by
    apply le_of_mul_le_mul_left _ (hpos i j)
    nlinarith only [sq_nonneg (q i j * z i - z j),
      congrArg (fun t : ℝ => t * (z j)^2) (hrec i j)]
  have h : 2 * ((∑ i ∈ S, z i)^2) ≤ 2 * (∑ i ∈ S, z i) := by
    calc
      _ = ∑ i ∈ S, ∑ j ∈ S, 2 * (z i * z j) := by
        simp only [← Finset.mul_sum, sq]
        rw [Finset.sum_mul]
      _ ≤ ∑ i ∈ S, ∑ j ∈ S, (q i j * (z i)^2 + q j i * (z j)^2) :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hp i j))
      _ = 2 * (∑ i ∈ S, z i) := by
        simp only [Finset.sum_add_distrib]
        rw [Finset.sum_comm (s := S) (t := S) (f := fun i j => q j i * (z j)^2)]
        rw [Finset.sum_congr rfl hz]
        ring
  change (∑ i ∈ S, z i) ≤ 1
  nlinarith [sq_nonneg ((∑ i ∈ S, z i) - 1)]


/-- Measurable (possibly discontinuous) coordinate weights suffice. -/
private lemma upper_of_weights {k : ℕ} {ε C : ℝ}
    (he : 0 ≤ ε) (hc : 0 ≤ C)
    (G : Fin (k+1) → (Fin (k+1) → ℝ) → ℝ)
    (hG : ∀ i, Measurable (G i))
    (hone : ∀ i t, deletedSum i t ≤ 1-ε → 1 ≤ G i t)
    (hfiber : ∀ i s, s ∈ dilatedSimplex k (1-ε) →
      IntervalIntegrable (fun u => G i (i.insertNth u s)) volume 0 (1+ε-∑ j, s j) ∧
      marginalFiberIntegral (1+ε) i (G i) s ≤ C)
    (hcover : ∀ t, (∑ i : Fin (k+1), if deletedSum i t ≤ 1-ε then (G i t)⁻¹ else 0) ≤ 1) :
    enlargedMaynardConstant k ε ≤ C := by
  classical
  have ht : 1-ε ≤ 1+ε := by linarith
  obtain ⟨F₀, hF₀⟩ := exists_admissibleSimplexTest k (show 0 < 1+ε by linarith)
  unfold enlargedMaynardConstant
  refine csSup_le ⟨_, ⟨F₀, hF₀, rfl⟩⟩ ?_
  rintro r ⟨F, ⟨hF2,hF1,hpos⟩,rfl⟩
  rw [div_le_iff₀ hpos]
  let T := dilatedSimplex (k+1) (1+ε)
  let S := dilatedSimplex k (1-ε)
  let E := fun i : Fin (k+1) => {t : Fin (k+1) → ℝ | deletedSum i t ≤ 1-ε}
  have hE (i) : MeasurableSet (E i) := by
    unfold E deletedSum deletedCoord Fin.removeNth
    exact measurableSet_le (by fun_prop) measurable_const
  let D := fun (i : Fin (k+1)) t => (F t)^2 / G i t
  let K := fun i => (E i).indicator (D i)
  have hD (i) : IntegrableOn (D i) (activeTubeSet (1+ε) (1-ε) i) volume := by
    have hf := hF2.mono_set (show activeTubeSet (1+ε) (1-ε) i ⊆ T from fun t h => h.1)
    have hmeas : AEStronglyMeasurable (D i)
        (volume.restrict (activeTubeSet (1+ε) (1-ε) i)) := by
      simp only [D, div_eq_mul_inv]
      exact hf.aestronglyMeasurable.mul (hG i).inv.aestronglyMeasurable
    refine Integrable.mono' hf hmeas ?_
    rw [ae_restrict_iff' (measurableSet_activeTubeSet _ _ _)]
    filter_upwards with t ht'
    have hgi := hone i t ht'.2
    change ‖(F t)^2 / G i t‖ ≤ (F t)^2
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (by linarith))]
    exact div_le_self (sq_nonneg _) hgi
  have hK (i) : IntegrableOn (K i) T volume := by
    rw [show K i = (E i).indicator (D i) from rfl, integrableOn_indicator_iff (hE i).nullMeasurableSet,
      Set.inter_comm]
    exact hD i
  have hterm (i) : truncatedMarginalEnergy ε i F ≤ C * ∫ t in T, K i t := by
    rw [show K i = (E i).indicator (D i) from rfl, setIntegral_indicator (hE i)]
    change truncatedMarginalEnergy ε i F ≤ C * ∫ t in activeTubeSet (1+ε) (1-ε) i, D i t
    rw [setIntegral_activeTubeSet_eq_iterated _ _ ht i _ (hD i)]
    have hff := fubini_fiber_activeTubeSet ht i (G := F) (hF1.mono_set (fun t h => h.1))
    have hdf := fubini_fiber_activeTubeSet ht i (hD i)
    have hb : ∀ᵐ s ∂(volume.restrict S), (marginalFiberIntegral (1+ε) i F s)^2 ≤
        C * (∫ u in (0:ℝ)..(1+ε-∑ j, s j), D i (i.insertNth u s)) := by
      have hfi := hff.1
      have hdi := hdf.1
      rw [ae_restrict_iff' (measurableSet_dilatedSimplex _ _)] at hfi hdi ⊢
      filter_upwards [hfi,hdi] with s hs hd hmem
      have hlen : 0 ≤ 1+ε-∑ j, s j := sub_nonneg.mpr (hmem.2.trans ht)
      have hgp (u : ℝ) : 0 < G i (i.insertNth u s) :=
        lt_of_lt_of_le zero_lt_one (hone i _ (by rw [deletedSum_insertNth]; exact hmem.2))
      have hnn : 0 ≤ ∫ u in (0:ℝ)..(1+ε-∑ j, s j), D i (i.insertNth u s) :=
        intervalIntegral.integral_nonneg hlen (fun u _ => div_nonneg (sq_nonneg _) (hgp u).le)
      obtain ⟨hg,hbnd⟩ := hfiber i s hmem
      exact (sq_intervalIntegral_le_mul_intervalIntegral_div hlen (hs hmem) hg
        (hd hmem) (fun u _ => hgp u)).trans (mul_le_mul_of_nonneg_right hbnd hnn)
    have hm : AEStronglyMeasurable (fun s => (marginalFiberIntegral (1+ε) i F s)^2)
        (volume.restrict S) :=
      (continuous_pow 2).comp_aestronglyMeasurable hff.2.aestronglyMeasurable
    have hi := hdf.2.const_mul C
    have hi' : IntegrableOn (fun s => (marginalFiberIntegral (1+ε) i F s)^2) S volume := by
      refine Integrable.mono' hi hm ?_
      filter_upwards [hb] with s hs
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hs
    rw [← integral_const_mul]
    exact integral_mono_ae hi' hi hb
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
  unfold totalTruncatedMarginalEnergy
  refine hb.trans ?_
  rw [← Finset.mul_sum, ← integral_finsetSum _ (fun i _ => hK i)]
  apply mul_le_mul_of_nonneg_left _ hc
  apply setIntegral_mono_on (integrable_finsetSum _ (fun i _ => hK i)) hF2
    (measurableSet_dilatedSimplex _ _)
  intro t _
  calc
    _ = (F t)^2 * (∑ i : Fin (k+1), if deletedSum i t ≤ 1-ε then (G i t)⁻¹ else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [K, E, D, Set.indicator, Set.mem_ofPred, div_eq_mul_inv, mul_ite, mul_zero]
    _ ≤ (F t)^2 := mul_le_of_le_one_right (sq_nonneg _) (hcover t)


/-- The auxiliary coordinate statistic in unscaled units. -/
def share (B x : ℝ) : ℝ := x / (x+B/50)

/-- Bounds for the statistic after leaving out the two coordinates being paired. -/
private lemma share_bounds {n : ℕ} (hn : n ≤ 47) {B : ℝ} (hB : 0 < B)
    (s : Fin n → ℝ) (hnn : ∀ i, 0 ≤ s i) :
    share B (∑ i, s i) ≤ (∑ i, share B (s i)) ∧
    (∑ i, share B (s i)) ≤ 47 * (∑ i, s i) / ((∑ i, s i) + 47 * (B/50)) := by
  let S := ∑ i, s i
  let a := B/50
  have hS : 0 ≤ S := Finset.sum_nonneg (fun i _ => hnn i)
  have ha : 0 < a := by unfold a; positivity
  constructor
  · unfold share
    rw [Finset.sum_div]
    refine Finset.sum_le_sum (fun i _ => ?_)
    have hi : s i ≤ S := Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
    exact div_le_div_of_nonneg_left (hnn i) (add_pos_of_nonneg_of_pos (hnn i) ha)
      (add_le_add_left hi _)
  · let m := S / 47
    have hm : 0 ≤ m := by unfold m; positivity
    have hp (i) : share B (s i) ≤ (a * s i + m^2) / (m+a)^2 := by
      have hi := hnn i
      have hden : 0 < (m+a)^2 := by positivity
      apply (div_le_div_iff₀ (add_pos_of_nonneg_of_pos hi ha) hden).mpr
      nlinarith only [mul_nonneg ha.le (sq_nonneg (s i-m))]
    calc
      _ ≤ ∑ i, (a * s i + m^2) / (m+a)^2 := Finset.sum_le_sum (fun i _ => hp i)
      _ = (a*S + n*m^2) / (m+a)^2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
        simp [S]
      _ ≤ (a*S + 47*m^2) / (m+a)^2 := by
        gcongr
        exact_mod_cast hn
      _ = 47 * S / (S + 47*a) := by
        have h1 : 0 < S + 47*a := by positivity
        have h2 : 0 < (m+a)^2 := by positivity
        rw [div_eq_div_iff h2.ne' h1.ne']
        unfold m
        ring

/-- The two correction terms sum to zero over a 48-vector, including zero padding. -/
def allowance (B ε : ℝ) (p q : ℝ → ℝ → ℝ) (l z x : ℝ) : ℝ :=
  (9999/10000) * (4*x + (3*l+2*ε)/48 + (x-(B-l)/48)*p l z +
    (share B x-z/48)*q l z)

/-- A clipped row of the two-coordinate kernel. -/
def row (g : ℝ × ℝ × ℝ → ℝ) (R S x y : ℝ) : ℝ :=
  if y ≤ R then g (R,S,y) / g (R,S,x) else 0

/-- This is the only external input. It involves scalar functions and
one-dimensional integrals. Here `R` is the free length, `S` is the sum of the
shares of the other coordinates and `x` is the kept coordinate. -/
def PairCertificate (ε : ℝ) : Prop :=
  let B := 1-ε
  ∃ (p q : ℝ → ℝ → ℝ) (g : ℝ × ℝ × ℝ → ℝ),
    Measurable g ∧ (∀ t, 0 < g t) ∧
    ∀ R S x : ℝ, 0 ≤ R → R ≤ B → share B (B-R) ≤ S →
      S ≤ 47 * (B-R) / (B-R + 47 * (B/50)) → 0 ≤ x → x ≤ R →
      IntervalIntegrable (row g R S x) volume 0 (R+2*ε-x) ∧
      (∫ y in (0:ℝ)..(R+2*ε-x), row g R S x y) ≤
        allowance B ε p q (R-x) (S+share B x) x


private lemma sum_allowance {k : ℕ} (hk : k ≤ 48) {ε : ℝ} (he : ε < 1)
    (p q : ℝ → ℝ → ℝ) (s : Fin k → ℝ)
    (hs : s ∈ dilatedSimplex k (1-ε))
    (hpad : k ≤ 47 → 0 ≤ allowance (1-ε) ε p q (1-ε-∑ i, s i)
      (∑ i, share (1-ε) (s i)) 0) :
    1+ε-(∑ i, s i) + (∑ j, allowance (1-ε) ε p q (1-ε-∑ i, s i)
      (∑ i, share (1-ε) (s i)) (s j)) ≤ 19999/5000 := by
  let l := 1-ε-∑ i, s i
  let z := ∑ i, share (1-ε) (s i)
  let w := allowance (1-ε) ε p q l z
  have hsl : ∑ i, s i = 1-ε-l := by unfold l; ring
  have hz : ∑ i, share (1-ε) (s i) = z := rfl
  have hid : (∑ i, w (s i)) + (48-(k:ℝ))*w 0 =
      9999/10000 * (4*(1-ε) + 2*ε - l) := by
    simp only [w, allowance, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hz, hsl]
    have h0 : share (1-ε) 0 = 0 := by simp [share]
    rw [h0]
    ring
  have hnn : 0 ≤ (48-(k:ℝ))*w 0 := by
    by_cases h : k = 48
    · simp [h]
    exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hk)) (hpad (by omega))
  change 1+ε-(∑ i, s i)+(∑ j, w (s j)) ≤ 19999/5000
  have hle : l ≤ 1-ε := sub_le_self _ (Finset.sum_nonneg (fun i _ => hs.1 i))
  linarith

private def ratio {k : ℕ} (B : ℝ) (g : ℝ × ℝ × ℝ → ℝ) (t : Fin (k+1) → ℝ)
    (i j : Fin (k+1)) : ℝ :=
  let R := B - (∑ a, t a) + t i + t j
  let S := (∑ a, share B (t a)) - share B (t i) - share B (t j)
  g (R,S,t i) / g (R,S,t j)

private def coordWeight {k : ℕ} (B : ℝ) (g : ℝ × ℝ × ℝ → ℝ) (i : Fin (k+1))
    (t : Fin (k+1) → ℝ) : ℝ :=
  ∑ j, if deletedSum j t ≤ B then ratio B g t i j else 0

private lemma ratio_self {k : ℕ} (B : ℝ) {g : ℝ × ℝ × ℝ → ℝ} (hg : ∀ t, 0 < g t)
    (t : Fin (k+1) → ℝ) (i : Fin (k+1)) : ratio B g t i i = 1 := by
  exact div_self (hg _).ne'

private lemma coordWeight_meas {k : ℕ} (B : ℝ) {g : ℝ × ℝ × ℝ → ℝ} (hg : Measurable g)
    (i : Fin (k+1)) : Measurable (coordWeight B g i) := by
  unfold coordWeight
  refine Finset.measurable_fun_sum _ (fun j _ => Measurable.ite ?_ ?_ measurable_const)
  · unfold deletedSum deletedCoord Fin.removeNth
    exact measurableSet_le (by fun_prop) measurable_const
  · unfold ratio share
    dsimp only
    fun_prop

private lemma coordWeight_one {k : ℕ} (B : ℝ) {g : ℝ × ℝ × ℝ → ℝ} (hg : ∀ t, 0 < g t)
    (i : Fin (k+1)) (t : Fin (k+1) → ℝ) (hi : deletedSum i t ≤ B) :
    1 ≤ coordWeight B g i t := by
  unfold coordWeight
  rw [Fin.sum_univ_succAbove _ i, ite_eq_left hi, ratio_self B hg]
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun j _ =>
    ite_nonneg (div_nonneg (hg _).le (hg _).le) le_rfl))

private lemma coordWeight_cover {k : ℕ} (B : ℝ) {g : ℝ × ℝ × ℝ → ℝ} (hg : ∀ t, 0 < g t)
    (t : Fin (k+1) → ℝ) :
    (∑ i, if deletedSum i t ≤ B then (coordWeight B g i t)⁻¹ else 0) ≤ 1 := by
  simp only [coordWeight, ← Finset.sum_filter]
  apply sum_inv_rows _ (ratio B g t) (fun i j => div_pos (hg _) (hg _))
  intro i j
  unfold ratio
  dsimp only
  rw [show B-(∑ a, t a)+t j+t i = B-(∑ a, t a)+t i+t j by ring,
    show (∑ a, share B (t a))-share B (t j)-share B (t i) =
      (∑ a, share B (t a))-share B (t i)-share B (t j) by ring]
  exact div_mul_div_cancel₀ (hg _).ne' |>.trans (div_self (hg _).ne')


private def edge {k : ℕ} (B : ℝ) (g : ℝ × ℝ × ℝ → ℝ) (s : Fin k → ℝ) (j : Fin k) :=
  row g (B-(∑ a, s a)+s j)
    ((∑ a, share B (s a))-share B (s j)) (s j)

private lemma coordWeight_insert {k : ℕ} {B : ℝ} {g : ℝ × ℝ × ℝ → ℝ}
    (hg : ∀ t, 0 < g t) (i : Fin (k+1)) (s : Fin k → ℝ)
    (hs : s ∈ dilatedSimplex k B) (y : ℝ) :
    coordWeight B g i (i.insertNth y s) = 1 + ∑ j, edge B g s j y := by
  unfold coordWeight
  rw [Fin.sum_univ_succAbove _ i, deletedSum_insertNth, ite_eq_left hs.2,
    ratio_self B hg]
  congr 1
  have ht : ∑ a, (i.insertNth (α := fun _ => ℝ) y s) a = y + ∑ a, s a := Fin.sum_insertNth i y s
  have hz : ∑ a, share B ((i.insertNth (α := fun _ => ℝ) y s) a) =
      share B y + ∑ a, share B (s a) := by
    rw [Fin.sum_univ_succAbove _ i]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hd : deletedSum (i.succAbove j) (i.insertNth y s) ≤ B ↔ y ≤ B-(∑ a, s a)+s j := by
    have heq := sum_eq_add_deletedSum (i.succAbove j) (i.insertNth (α := fun _ => ℝ) y s)
    rw [ht,Fin.insertNth_apply_succAbove] at heq
    constructor <;> intro h <;> linarith
  simp only [hd, ratio, ht, hz, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
    edge, row, add_sub_cancel_left, show B - (y + ∑ a, s a) + y = B - ∑ a, s a by ring]


/-- A one-dimensional certificate rules out the strict threshold in the
enlarged-simplex problem. Here `m+2` is the tuple size. -/
theorem enlargedMaynardConstant_le_of_pairCertificate {m : ℕ} (hm : m ≤ 47)
    {ε : ℝ} (he : 0 ≤ ε) (he' : ε < 1) (cert : PairCertificate ε) :
    enlargedMaynardConstant (m+1) ε ≤ 19999/5000 := by
  let B := 1-ε
  have hB : 0 < B := sub_pos.mpr he'
  obtain ⟨p,q,g,hgm,hg,hrow⟩ := cert
  apply upper_of_weights he (by norm_num) (coordWeight B g) (coordWeight_meas B hgm)
      (coordWeight_one B hg) _ (coordWeight_cover B hg)
  intro i s hs
  let l := B - ∑ j, s j
  let z := ∑ j, share B (s j)
  have hl : 0 ≤ l := sub_nonneg.mpr hs.2
  have hedge (j : Fin (m+1)) :
      IntervalIntegrable (edge B g s j) volume 0 (1+ε-∑ a, s a) ∧
      (∫ y in (0:ℝ)..(1+ε-∑ a, s a), edge B g s j y) ≤ allowance B ε p q l z (s j) := by
    have hx := hs.1 j
    have hsum : B-(l+s j) = ∑ a, s (j.succAbove a) := by
      unfold l
      rw [Fin.sum_univ_succAbove s j]
      ring
    have hshare : z - share B (s j) = ∑ a, share B (s (j.succAbove a)) := by
      unfold z
      rw [Fin.sum_univ_succAbove _ j]
      ring
    have hrng := share_bounds hm hB (fun a => s (j.succAbove a)) (fun a => hs.1 _)
    have hle : l+s j ≤ B := sub_nonneg.mp
      (hsum.symm ▸ (show 0 ≤ ∑ a, s (j.succAbove a) from Finset.sum_nonneg (fun a _ => hs.1 _)))
    have h := hrow (l+s j) (z-share B (s j)) (s j) (by positivity) hle
      (by rw [hsum,hshare]; exact hrng.1) (by rw [hsum,hshare]; exact hrng.2)
      hx (by linarith)
    rw [show l+s j+2*ε-s j = 1+ε-∑ a, s a by unfold l B; ring,
      add_sub_cancel_right, sub_add_cancel] at h
    exact h
  have hpad (hk : m+1 ≤ 47) : 0 ≤ allowance B ε p q l z 0 := by
    have hle : l ≤ B := sub_le_self _ (Finset.sum_nonneg (fun i _ => hs.1 i))
    have hsum : B-l = ∑ i, s i := by unfold l; ring
    have hrng := share_bounds hk hB s hs.1
    have h := (hrow l z 0 hl hle (by rw [hsum]; exact hrng.1)
      (by rw [hsum]; exact hrng.2) le_rfl hl).2
    simp only [sub_zero, show share (1-ε) 0 = 0 by simp [share], add_zero] at h
    refine le_trans ?_ h
    refine intervalIntegral.integral_nonneg (by linarith) ?_
    exact fun y _ => ite_nonneg (div_nonneg (hg _).le (hg _).le) le_rfl
  have hrewrite : (fun u => coordWeight B g i (i.insertNth u s)) =
      fun u => 1 + ∑ j, edge B g s j u := funext (coordWeight_insert hg i s hs)
  have hint : IntervalIntegrable (fun u => ∑ j, edge B g s j u) volume 0 (1+ε-∑ a, s a) := by
    rw [show (fun u => ∑ j, edge B g s j u) = ∑ j, edge B g s j from
      funext (fun u => (Finset.sum_apply u _ _).symm)]
    exact IntervalIntegrable.sum _ (fun j _ => (hedge j).1)
  constructor
  · rw [hrewrite]
    exact intervalIntegrable_const.add hint
  · unfold marginalFiberIntegral
    rw [hrewrite, intervalIntegral.integral_add intervalIntegrable_const hint,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
      intervalIntegral.integral_finsetSum (fun j _ => (hedge j).1)]
    exact (add_le_add le_rfl (Finset.sum_le_sum (fun j _ => (hedge j).2))).trans
      (sum_allowance (by omega) he' p q s hs hpad)

end

end TruthMines.MaynardEnlargedCeiling
