module

public import TruthMines.Core.MeasureTheory.GaugeTheory.AdmissibleBlocks
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonBlockHeatBath

/-!
# A weighted single-perturbation test for overlapping Wilson blocks

For the actual four-dimensional periodic Wilson law, the input is a family of
one-link tests on the block conditional laws and an averaged column inequality.
The plans are allowed to align the two outputs by a joint choice of gauge.
Their correctness is tested against continuous gauge-invariant functions.
The comparison needs no gap for a fixed tiling and no global factorization
of the update. Blocks in the averaging family can overlap arbitrarily.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonQuotientMixing

open _root_.MeasureTheory AdmissibleBlocks
open scoped BigOperators Classical

variable {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
  {β : ℝ} {B : Finset (Link4D L)} {w c : Link4D L → ℝ}

def Test (f : GaugeConfig N L → ℝ) := Continuous f ∧ IsGaugeInvariant f

def cost (N : ℕ) (w : Link4D L → ℝ) (hw : ∀ i, 0 ≤ w i) :
    Cost (Link4D L) (GaugeConfig N L) where
  d i x y := if x i = y i then 0 else 1
  nonneg := by intros; split <;> norm_num
  bounded := by intros; split <;> norm_num
  w := w
  pos := hw

/-- A positive finite sum of paired endpoint laws suffices since only
differences of expectations are used. -/
structure Witness (N : ℕ) (β : ℝ) (B : Finset (Link4D L)) (w : Link4D L → ℝ)
    (hw : ∀ i, 0 ≤ w i) (x y : GaugeConfig N L) (u : ℝ) where
  μ : Measure (GaugeConfig N L × GaugeConfig N L)
  finite : Integrable (fun z => (cost N w hw).dist z.1 z.2) μ
  total : (∫ z, (cost N w hw).dist z.1 z.2 ∂μ) ≤ u
  valid : ∀ f, Test f →
    Integrable (fun z => f z.1 - f z.2) μ ∧
    (∫ z, f z.1 - f z.2 ∂μ) = blockHeatBath N β B f x - blockHeatBath N β B f y

variable {hw : ∀ i, 0 ≤ w i} {x y z : GaugeConfig N L} {u v : ℝ}

def Witness.zero (he : ∀ f, Test f →
    blockHeatBath N β B f x = blockHeatBath N β B f y) :
    Witness N β B w hw x y 0 where
  μ := 0
  finite := by simp
  total := by simp
  valid := fun f hf => by simp [he f hf]

def Witness.append (P : Witness N β B w hw x y u) (Q : Witness N β B w hw y z v) :
    Witness N β B w hw x z (u+v) where
  μ := P.μ + Q.μ
  finite := P.finite.add_measure Q.finite
  total := by
    rw [integral_add_measure P.finite Q.finite]
    exact add_le_add P.total Q.total
  valid := by
    intro f hf
    obtain ⟨i,hi⟩ := P.valid f hf
    obtain ⟨j,hj⟩ := Q.valid f hf
    exact ⟨i.add_measure j, by rw [integral_add_measure i j, hi, hj]; ring⟩

/-- The whole endpoint cost includes the unchanged exterior discrepancy
of weight w i. No test is required at a link being redrawn. -/
def Single (N : ℕ) (β : ℝ) (B : Finset (Link4D L)) (w : Link4D L → ℝ)
    (hw : ∀ i, 0 ≤ w i) (c : Link4D L → ℝ) :=
  ∀ i ∉ B, ∀ x y : GaugeConfig N L, (∀ j, j ≠ i → x j = y j) →
    Nonempty (Witness N β B w hw x y (w i + c i))

def charge (B : Finset (Link4D L)) (w c : Link4D L → ℝ) (i : Link4D L) :=
  if i ∈ B then 0 else w i + c i

theorem Single.chain (h : Single N β B w hw c) (S : Finset (Link4D L))
    (eq : ∀ j ∉ S, x j = y j) :
    Nonempty (Witness N β B w hw x y (∑ i ∈ S, charge B w c i)) := by
  induction S using Finset.induction_on generalizing x with
  | empty =>
    have hxy : x = y := funext fun j => eq j (by simp)
    subst x
    rw [Finset.sum_empty]
    exact ⟨Witness.zero (fun _ _ => rfl)⟩
  | @insert i S hnot ih =>
    let a := Function.update x i (y i)
    have ha : ∀ j, j ≠ i → x j = a j := by
      intro j hj
      simp [a, hj]
    have hb : ∀ j ∉ S, a j = y j := by
      intro j hj
      by_cases hji : j = i
      · simp [a, hji]
      · rw [← ha j hji]
        exact eq j (by simp [hj,hji])
    have hp : Nonempty (Witness N β B w hw x a (charge B w c i)) := by
      by_cases hi : i ∈ B
      · simp only [charge, hi, ↓reduceIte]
        have hsp : spliceConfig B a x = a := by
          funext j
          by_cases hj : j ∈ B
          · exact Finset.piecewise_eq_of_mem _ _ _ hj
          rw [spliceConfig, Finset.piecewise_eq_of_notMem _ _ _ hj]
          exact ha j (fun e => hj (e.symm ▸ hi))
        exact ⟨Witness.zero fun f _ => by
          simpa only [hsp] using (blockHeatBath_spliceConfig_right N β B f a x).symm⟩
      simp only [charge, hi, ↓reduceIte]
      exact h i hi x a ha
    rw [Finset.sum_insert hnot]
    exact ⟨hp.some.append (ih hb).some⟩

theorem Single.plan (h : Single N β B w hw c) (x y : GaugeConfig N L) :
    Nonempty (Plan (cost N w hw) Test (blockHeatBath N β B) (charge B w c) x y) := by
  let S := Finset.univ.filter (fun i => x i ≠ y i)
  have he : ∀ j ∉ S, x j = y j := by simp [S]
  obtain ⟨P⟩ := h.chain S he
  refine ⟨⟨P.μ, P.finite, P.total.trans_eq ?_, P.valid⟩⟩
  simp only [S, Finset.sum_filter, cost]
  exact Finset.sum_congr rfl fun i _ => by by_cases e : x i = y i <;> simp [e]


variable {ι : Type*} [Fintype ι] {q : ℝ}
  {A : ι → Finset (Link4D L)} {p : ι → ℝ} {a : ι → Link4D L → ℝ}

/-- Only the conditional, one-link comparison, the weights and the column
sum need verification. The structure does not impose an assumption about
the covariance, the transfer operator or powers of the Markov operator. -/
structure Certificate (N : ℕ) (β : ℝ) (A : ι → Finset (Link4D L)) (p : ι → ℝ)
    (w : Link4D L → ℝ) (hw : ∀ i, 0 ≤ w i) (a : ι → Link4D L → ℝ) (q : ℝ) : Prop where
  pos : ∀ b, 0 ≤ p b
  total : ∑ b, p b = 1
  one : ∀ b, Single N β (A b) w hw (a b)
  col : ∀ i, ∑ b, p b * charge (A b) w (a b) i ≤ q * w i

variable (C : Certificate N β A p w hw a q)

def Certificate.scan (C : Certificate N β A p w hw a q) :
    Scan (cost N w hw) Test ι q where
  p := p
  pos := C.pos
  total := C.total
  Q b := blockHeatBath N β (A b)
  a b := charge (A b) w (a b)
  plan b := (C.one b).plan
  col := C.col
  pres := by
    intro f hf
    refine ⟨continuous_finsetSum _ fun b _ => continuous_const.mul
      (continuous_blockHeatBath N β (A b) hf.1), ?_⟩
    intro g U
    exact Finset.sum_congr rfl fun b _ => congrArg (p b * ·) (hf.2.blockHeatBath β (A b) g U)

/-- For an update touching the second support pay the sum of weights in
the block. For a disjoint update, conditional orthogonality costs zero. -/
def toll (w : Link4D L → ℝ) (T B : Finset (Link4D L)) :=
  if Disjoint B T then 0 else ∑ i ∈ B, w i

theorem dist_splice (B : Finset (Link4D L)) (U V : GaugeConfig N L) :
    (cost N w hw).dist U (spliceConfig B V U) ≤ ∑ i ∈ B, w i := by
  have he : ∑ i ∈ B, w i = ∑ i, if i ∈ B then w i else 0 := by
    rw [← Finset.sum_filter]
    simp
  rw [he]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : i ∈ B
  · simp only [h, ↓reduceIte]
    exact mul_le_of_le_one_right (hw i) ((cost N w hw).bounded _ _ _)
  · simp [cost, h, spliceConfig]

theorem local_step {F : GaugeConfig N L → ℝ}
    (hF : Continuous F) (hc : Controlled (cost N w hw) u F)
    (hu : 0 ≤ u) (β : ℝ) (B : Finset (Link4D L)) (U : GaugeConfig N L) :
    |F U - blockHeatBath N β B F U| ≤ u * ∑ i ∈ B, w i := by
  let r := u * ∑ i ∈ B, w i
  have h (V : GaugeConfig N L) : |F U - F (spliceConfig B V U)| ≤ r :=
    (hc _ _).trans (mul_le_mul_of_nonneg_left (dist_splice B _ _) hu)
  have atU (V : GaugeConfig N L) :
      F U - r ≤ F (spliceConfig B V U) ∧ F (spliceConfig B V U) ≤ F U + r := by
    have hV := abs_le.mp (h V)
    constructor <;> linarith
  have hr : ∀ W, Continuous (fun V : GaugeConfig N L => F (spliceConfig B V W)) :=
    fun W => hF.comp ((continuous_spliceConfig B).comp (continuous_id.prodMk continuous_const))
  -- Pointwise monotonicity is used after fixing the outside coordinates.
  let G := fun V => F (spliceConfig B V U)
  have e : blockHeatBath N β B G U = blockHeatBath N β B F U := by
    simp only [blockHeatBath, G, spliceConfig, Finset.piecewise_idem_left]
  have lo := blockHeatBath_mono N β B (F := fun _ => F U - r) (G := G)
    continuous_const (hr U) (fun V => (atU V).1) U
  have hi := blockHeatBath_mono N β B (F := G) (G := fun _ => F U + r)
    (hr U) continuous_const (fun V => (atU V).2) U
  rw [blockHeatBath_const, e] at lo
  rw [blockHeatBath_const, e] at hi
  change _ ≤ r
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem integrable {F : GaugeConfig N L → ℝ} (hF : Continuous F) :
    Integrable F (wilsonMeasure N L β) :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

include C in
theorem locality {G : GaugeConfig N L → ℝ} {T : Finset (Link4D L)}
    (hG : Continuous G) (dep : DependsOn G (↑T : Set (Link4D L)))
    (mean : ∫ x, G x ∂(wilsonMeasure N L β) = 0) :
    Locality (wilsonMeasure N L β) C.scan G (fun b => toll w T (A b)) where
  centered := mean
  int := integrable hG
  ip _ hF := integrable (hF.1.mul hG)
  iq b _ hF := integrable ((continuous_blockHeatBath N β (A b) hF.1).mul hG)
  localize := by
    intro b F t hF ht hc
    by_cases h : Disjoint (A b) T
    · left
      refine ⟨?_, by simp [toll, h]⟩
      have ig (W U : GaugeConfig N L) : G (spliceConfig (A b) W U) = G U := by
        apply dep
        exact fun i hi => Finset.piecewise_eq_of_notMem (A b) W U
          (fun ha => Finset.disjoint_left.mp h ha hi)
      change _ = ∫ U, blockHeatBath N β (A b) F U * G U ∂(wilsonMeasure N L β)
      rw [integral_wilsonMeasure_blockHeatBath_mul N β (A b) hF.1 hG]
      simp_rw [blockHeatBath_of_indep N β (A b) ig]
    · right
      intro U
      simp only [toll, h, ↓reduceIte]
      exact local_step hF.1 hc ht β (A b) U


theorem initial {F : GaugeConfig N L → ℝ} {S : Finset (Link4D L)}
    (dep : DependsOn F (↑S : Set (Link4D L))) (base : ∀ i ∈ S, 1 ≤ w i)
    (osc : ∀ x y, |F x - F y| ≤ u) (hu : 0 ≤ u) :
    Controlled (cost N w hw) u F := by
  intro x y
  have hn (i : Link4D L) (_ : i ∈ Finset.univ) :
      0 ≤ (cost N w hw).w i * (cost N w hw).d i x y :=
    mul_nonneg (hw i) ((cost N w hw).nonneg i x y)
  by_cases he : ∀ i ∈ S, x i = y i
  · rw [dep he, sub_self, abs_zero]
    exact mul_nonneg hu (Finset.sum_nonneg hn)
  push Not at he
  obtain ⟨i, hi, ne⟩ := he
  have h := Finset.single_le_sum hn (Finset.mem_univ i)
  apply (osc x y).trans
  exact le_mul_of_one_le_right hu (le_trans (base i hi)
    ((show w i ≤ (cost N w hw).w i * (cost N w hw).d i x y by simp [cost, ne]).trans h))

include C in
/-- The finite-volume weighted covariance bound for the Wilson Gibbs law.
Only the first observable must be gauge invariant. -/
theorem covariance {S T : Finset (Link4D L)} {F G : GaugeConfig N L → ℝ}
    (hq : 0 ≤ q) (hq' : q < 1)
    (base : ∀ i ∈ S, 1 ≤ w i)
    (hf : Test F) (hg : Continuous G)
    (df : DependsOn F (↑S : Set (Link4D L))) (dg : DependsOn G (↑T : Set (Link4D L)))
    (uf : ∀ x y, |F x - F y| ≤ u) (vg : ∀ x y, |G x - G y| ≤ v)
    (hu : 0 ≤ u) :
    let μ := wilsonMeasure N L β
    |(∫ x, F x * G x ∂μ) - (∫ x, F x ∂μ) * ∫ x, G x ∂μ| ≤
      (u * (∑ b, p b * toll w T (A b)) * v) / (1-q) := by
  intro μ
  let G₀ := fun x => G x - ∫ y, G y ∂μ
  have hi : Integrable G μ := integrable hg
  have hg₀ : Continuous G₀ := hg.sub continuous_const
  have dg₀ : DependsOn G₀ (↑T : Set (Link4D L)) := fun x y h => by
    simp only [G₀, dg h]
  have mean : ∫ x, G₀ x ∂μ = 0 := by
    simp only [G₀]
    rw [integral_sub hi (integrable_const _)]
    simp [μ]
  have small : (∫ x, |G₀ x| ∂μ) ≤ v := by
    have bound (x) : |G₀ x| ≤ v := by
      have he : G₀ x = ∫ y, G x - G y ∂μ := by
        rw [integral_sub (integrable_const _) hi]
        simp [G₀, μ]
      rw [he, ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le (integrable_const v)
        (.of_forall fun y => ?_)).trans (by simp [μ])
      exact (Real.norm_eq_abs _).trans_le (vg _ _)
    exact (integral_mono (integrable hg₀.abs) (integrable_const v) bound).trans (by simp)
  have changeG :
      (∫ x, F x * G₀ x ∂μ) = (∫ x, F x * G x ∂μ) - (∫ x, F x ∂μ) * ∫ x, G x ∂μ := by
    simp only [G₀, mul_sub]
    have ifg : Integrable (fun x => F x * G x) μ := integrable (hf.1.mul hg)
    have ifun : Integrable F μ := integrable hf.1
    rw [integral_sub ifg (ifun.mul_const (∫ y, G y ∂μ)),
      integral_mul_const]
  rw [← changeG]
  have h := AdmissibleBlocks.covariance (locality C hg₀ dg₀ mean) hu hq hq' hf
    (initial df base uf hu)
  refine h.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left small (mul_nonneg hu ?_)) (sub_nonneg.mpr hq'.le))
  refine Finset.sum_nonneg fun b _ => mul_nonneg (C.pos b) ?_
  unfold toll
  split
  · exact le_rfl
  · exact Finset.sum_nonneg fun i _ => hw i

include C in
/-- Off-support weight decay on all touching blocks yields the exponential
bound with a prefactor that only counts blocks meeting the second test. -/
theorem exponential {S T : Finset (Link4D L)} {F G : GaugeConfig N L → ℝ}
    (hq : 0 ≤ q) (hq' : q < 1)
    (base : ∀ i ∈ S, 1 ≤ w i)
    (hf : Test F) (hg : Continuous G)
    (df : DependsOn F (↑S : Set (Link4D L))) (dg : DependsOn G (↑T : Set (Link4D L)))
    (uf : ∀ x y, |F x - F y| ≤ u) (vg : ∀ x y, |G x - G y| ≤ v)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (t : ℝ)
    (decay : ∀ b, ¬ Disjoint (A b) T → ∀ i ∈ A b, w i ≤ Real.exp (-t)) :
    let μ := wilsonMeasure N L β
    |(∫ x, F x * G x ∂μ) - (∫ x, F x ∂μ) * ∫ x, G x ∂μ| ≤
      (u * (∑ b, p b * toll (fun _ => 1) T (A b)) * v / (1-q)) * Real.exp (-t) := by
  intro μ
  refine (covariance C hq hq' base hf hg df dg uf vg hu).trans ?_
  rw [div_mul_eq_mul_div, mul_right_comm _ v (Real.exp (-t)), mul_assoc u _ (Real.exp (-t)),
    Finset.sum_mul]
  refine div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hu) hv)
    (sub_nonneg.mpr hq'.le)
  apply Finset.sum_le_sum
  intro b _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (C.pos b)
  by_cases d : Disjoint (A b) T
  · simp [toll, d]
  simp only [toll, d, ↓reduceIte, Finset.sum_mul, one_mul]
  exact Finset.sum_le_sum (fun i hi => decay b d i hi)

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonQuotientMixing
