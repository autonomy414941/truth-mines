module

public import TruthMines.Results.ZetaMultiplicity.CompletedZeta
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Topology.Order.LiminfLimsup
public import TruthMines.Core.NumberTheory.Arith.Artin.ActualGaloisPermutation
public import TruthMines.Core.NumberTheory.Arith.Artin.CosetFixedPoints
public import TruthMines.Core.NumberTheory.Arith.Artin.RelativeLFunctions
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.LFunction.Galois
public import TruthMines.Results.ZetaMultiplicity.Statement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import TruthMines.Core.NumberTheory.Arith.Artin.AnalyticContinuation
import TruthMines.Core.NumberTheory.Arith.Artin.AnalyticDedekind
import TruthMines.Core.NumberTheory.Arith.Thesis.LTheory
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.LFunction.ClassFieldTheory
import all TruthMines.Core.NumberTheory.Arith.Prime.PrimeIdeal

/-!
# Riemann-von Mangoldt Counts and Split-Field Densities

Coset identities, split torus in even characteristic, zeta orders, Riemann-von Mangoldt main terms, fixed-field comparisons, and `Split.density`.
-/

@[expose] public noncomputable section
/-!
## Counting conjugation transporters

The shared fixed-coset count and its surjective transport now live in
Core; the transporter counts below reuse the same integer-valued
permutation character.
-/

section

open scoped Classical
open TruthMines.Core.NumberTheory.Arith.CosetFixedPoints

namespace TruthMines.ZetaMultiplicity

variable {G Γ : Type*} [Group G] [Group Γ]

def transporters (x y : G) : ℕ := Nat.card {g : G // g⁻¹ * x * g = y}

theorem transporters_conj (x : G) {a b : G} (h : IsConj a b) :
    transporters x a = transporters x b := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp h
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (Equiv.mulRight c⁻¹)
  intro g
  change g⁻¹ * x * g = a ↔ (g * c⁻¹)⁻¹ * x * (g * c⁻¹) = c * a * c⁻¹
  simp [mul_assoc]
  rw [← mul_assoc x g, ← mul_assoc g⁻¹ (x*g), mul_left_inj]

theorem sum_transporters (x : G) (H : Subgroup G) [Finite G] [Fintype H] :
    ∑ y : H, transporters x y = Nat.card H * fixed x H := by
  let S := {c : G ⧸ H | x • c = c}
  let U := {g : G // g⁻¹ * x * g ∈ H}
  have e : U ≃ ↥(QuotientGroup.mk ⁻¹' S) := by
    refine Equiv.subtypeEquiv (Equiv.refl G) ?_
    intro g
    change g⁻¹ * x * g ∈ H ↔ x • (g : G ⧸ H) = (g : G ⧸ H)
    rw [eq_comm, MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq, mul_assoc]
  have e' : (Σ y : H, {g : G // g⁻¹ * x * g = y.val}) ≃ U :=
    { toFun := fun ⟨y, g, hg⟩ => ⟨g, hg.symm ▸ y.property⟩
      invFun := fun g => ⟨⟨_, g.property⟩, g.val, rfl⟩
      left_inv := by rintro ⟨⟨y, hy⟩, g, hg⟩; dsimp at hg; subst y; rfl
      right_inv := by intro; rfl }
  have card := Nat.card_congr ((e'.trans e).trans
    (QuotientGroup.preimageMkEquivSubgroupProdSet H S))
  rw [Nat.card_sigma, Nat.card_prod] at card
  exact card

theorem transporters_one [Finite G] (x : G) : transporters x 1 = fixed x ⊥ := by
  have h : ((default : (⊥ : Subgroup G)) : G) = 1 :=
    (default : (⊥ : Subgroup G)).property
  simpa [h] using sum_transporters x ⊥

end TruthMines.ZetaMultiplicity

end

/-!
## Zeta orders of intermediate fields

The order of the trivial Hecke L-function is an additive invariant of
permutation characters. For a quadratic extension its increase is the
order of a single Hecke L-function.
-/

section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Arith Artin CFT NumberField
open scoped Classical

namespace TruthMines.ZetaMultiplicity

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]

variable [ComplexTheory] [Reciprocity] [Thesis.LTheory.{0}]

theorem ord_one (K : IntermediateField ℚ ℂ) [NumberField K] (s : ℂ) :
    (1 : GalChar K).toArtin.ordL ∅ s = zetaOrder K s := by
  rw [ordL, Euler.complex_char _ Match.one]
  rfl

theorem ord_ind (e : K ≤ L) (s : ℂ) :
    ((1 : GalChar L).toArtin.ind e).ordL ∅ s = zetaOrder L s := by
  rw [ordL_ind, show overPlaces (inc e) ∅ = ∅ by ext; simp, ord_one]

theorem order_perm (e : K ≤ L) (s : ℂ) :
    (perm qbar (isOpen_GKrel (K := K) (L := L))).ordL ∅ s = zetaOrder L s := by
  rw [ordL,Artin.complexL_perm e,zetaOrder]

private theorem char_nonneg (χ : GalChar K) {s : ℂ} (hs : s ≠ 1) :
    0 ≤ χ.toArtin.ordL ∅ s := by
  rw [← WithTop.coe_nonneg, ← ordL_eq, Euler.complex_char _ χ.match_hecke]
  exact (χ.hecke.L_analyticAt ∅ (fun _ => hs)).meromorphicOrderAt_nonneg

theorem quadratic (e : K ≤ L) (h : (GKrel K L).index = 2) {s : ℂ} (hs : s ≠ 1) :
    zetaOrder K s ≤ zetaOrder L s := by
  obtain ⟨η, _, he⟩ := Artin.character_ind_one_of_index_two e h
  rw [← ord_ind e s, ← ord_one K]
  have hm := isAdditive_ordL (K := K) ∅ s
  have ha := (hm.congr he).trans (hm.prod η.toArtin (1 : GalChar K).toArtin)
  rw [ha]
  exact le_add_of_nonneg_left (char_nonneg _ hs)

end TruthMines.ZetaMultiplicity

end

/-!
## Continuation
-/

section

/-! # Interpreting the integer order as the order of the analytic continuation -/


open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Arith CFT NumberField
open TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis
open Filter Set Topology

namespace TruthMines.ZetaMultiplicity

variable (M : Type) [Field M] [NumberField M]

theorem zeta_analytic {s : ℂ} (h : s ≠ 1) : AnalyticAt ℂ (zeta M) s := by
  let := Thesis.assemblyStepLTheory.{0}
  exact (1 : Hecke M).L_analyticAt ∅ (fun _ => h)

theorem zeta_eq {s : ℂ} (h : 1 < s.re) : zeta M s = dedekindZeta M s := by
  let := Thesis.assemblyStepLTheory.{0}
  exact trivialL_eq_dedekindZeta M h

/-- All the local orders are finite. -/
theorem zeta_order (s : ℂ) : meromorphicOrderAt (zeta M) s = (zetaOrder M s : WithTop ℤ) := by
  let := Thesis.assemblyStepLTheory.{0}
  have hf : MeromorphicOn (zeta M) univ := (1 : Hecke M).L_meromorphicOn ∅
  have hn : meromorphicOrderAt (zeta M) 2 ≠ ⊤ := by
    have hz : zeta M 2 ≠ 0 := (1 : Hecke M).L_ne_zero ∅ (by norm_num)
    rw [(zeta_analytic M (by norm_num : (2 : ℂ) ≠ 1)).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hz]
    exact WithTop.zero_ne_top
  exact (WithTop.coe_untop₀_of_ne_top
    (hf.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (mem_univ 2) (mem_univ s) hn)).symm

theorem order_zero_iff {s : ℂ} (h : s ≠ 1) : zetaOrder M s = 0 ↔ zeta M s ≠ 0 := by
  rw [← (zeta_analytic M h).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff, zeta_order,
    WithTop.coe_eq_zero]

end TruthMines.ZetaMultiplicity

end

/-!
## Orders
-/

section

/-! # Removing the gamma factors and the auxiliary factor -/


open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Arith CFT Thesis NumberField
open Filter Set Topology

namespace TruthMines.ZetaMultiplicity

variable (K : Type) [Field K] [NumberField K]

theorem vanish_centered (s : ℂ) :
    vanish (centeredZeta K) s = vanish poleFactor s + vanish (completedZeta K) s := by
  have hc := (centered_strip K).finite_order s
  have he := (meromorphicOrderAt_congr (centered_eventually K s)).trans
    (meromorphicOrderAt_mul (poleFactor_analytic s).meromorphicAt
      (Z_nf _ _ (mem_univ s)).meromorphicAt)
  have hz : meromorphicOrderAt (completedZeta K) s ≠ ⊤ := by
    intro ht
    apply hc
    rw [he, ht, add_top]
  rw [← WithTop.coe_eq_coe (α := ℤ), WithTop.coe_add, cast_vanish hc,
    cast_vanish (poleFactor_strip.finite_order s), cast_vanish hz, he]

theorem vanish_completed {s : ℂ} (hs : 0 < s.re) :
    vanish (completedZeta K) s = zetaOrder K s := by
  rw [zetaOrder, Hecke.L_empty_order, (Hecke.analyticAt_invArch _ s).meromorphicNFAt
    |>.meromorphicOrderAt_eq_zero_iff.mpr (Hecke.invArch_ne _ hs), zero_add]
  rfl

theorem multiplicity_nonneg (z : ℂ) : 0 ≤ multiplicity K z := by
  unfold multiplicity
  split
  next h =>
    rw [← vanish_completed K h.1]
    exact vanish_nonneg (completed_analytic K
      (by intro he; simp [he] at h) (by intro he; simp [he] at h))
  exact le_rfl

theorem mult_strip {z : ℂ} (h : multiplicity K z ≠ 0) : 0 < z.re ∧ z.re < 1 :=
  by_contra fun hn => h (ite_eq_right hn)

theorem mult_finite (x : ℝ) :
    {z : ℂ | ‖-1 - z‖ ≤ x ∧ multiplicity K z ≠ 0}.Finite := by
  refine (finite_vanish (f := completedZeta K) (fun z _ => (Z_nf _ _ (mem_univ z)).meromorphicAt)
    (isCompact_closedBall (-1 : ℂ) x)).subset ?_
  rintro z ⟨hz, hm⟩
  have hs := mult_strip K hm
  refine ⟨by rwa [Metric.mem_closedBall, dist_eq_norm_sub, norm_sub_rev], ?_⟩
  rw [vanish_completed K hs.1]
  rwa [multiplicity, ite_eq_left hs] at hm

end TruthMines.ZetaMultiplicity

end

/-!
## HeightCount
-/

section

/-! # Count nontrivial zeros with both signs of the imaginary part -/


open Filter Set Topology

namespace TruthMines.ZetaMultiplicity

theorem height_sum (m : ℂ → ℤ) (x : ℝ) {S : Finset ℂ}
    (h : ∀ z, |z.im| ≤ x → m z ≠ 0 → z ∈ S) :
    heightCount m x = ∑ z ∈ S, if |z.im| ≤ x then (m z : ℝ) else 0 := by
  refine finsum_eq_sum_of_support_subset _ ?_
  intro z hz
  change (if |z.im| ≤ x then (m z : ℝ) else 0) ≠ 0 at hz
  by_cases hx : |z.im| ≤ x
  · exact h z hx (by intro hm; simp [hm] at hz)
  · exact (hz (ite_eq_right hx)).elim

theorem disk_sum (m : ℂ → ℤ) (x : ℝ) {S : Finset ℂ}
    (h : ∀ z, ‖-1 - z‖ ≤ x → m z ≠ 0 → z ∈ S) :
    diskCount m x = ∑ z ∈ S, if ‖-1 - z‖ ≤ x then (m z : ℝ) else 0 := by
  refine finsum_eq_sum_of_support_subset _ ?_
  intro z hz
  change (if ‖-1 - z‖ ≤ x then (m z : ℝ) else 0) ≠ 0 at hz
  by_cases hx : ‖-1 - z‖ ≤ x
  · exact h z hx (by intro hm; simp [hm] at hz)
  · exact (hz (ite_eq_right hx)).elim

theorem height_le_radius (z : ℂ) : |z.im| ≤ ‖-1 - z‖ := by
  simpa using Complex.abs_im_le_norm (-1 - z)

variable (K : Type) [Field K] [NumberField K]

theorem radius_le_height {z : ℂ} (h : multiplicity K z ≠ 0) :
    ‖-1 - z‖ ≤ |z.im| + 2 := by
  have ⟨hl, hu⟩ := mult_strip K h
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [Complex.sub_re, Complex.neg_re, Complex.one_re,
    Complex.sub_im, Complex.neg_im, Complex.one_im, neg_zero, zero_sub, abs_neg]
  rw [abs_of_neg (by linarith : -1 - z.re < 0)]
  linarith

def zerosUpTo (x : ℝ) : Finset ℂ :=
  ((mult_finite K (x + 2)).subset
    (show {z : ℂ | |z.im| ≤ x ∧ multiplicity K z ≠ 0} ⊆ _ from
      fun _ h => ⟨(radius_le_height K h.2).trans (by linarith [h.1]), h.2⟩)).toFinset

theorem mem_zerosUpTo (x : ℝ) (z : ℂ) :
    z ∈ zerosUpTo K x ↔ |z.im| ≤ x ∧ multiplicity K z ≠ 0 := Set.Finite.mem_toFinset _

theorem count_bounds (x : ℝ) :
    diskCount (multiplicity K) x ≤ heightCount (multiplicity K) x ∧
    heightCount (multiplicity K) x ≤ diskCount (multiplicity K) (x + 2) := by
  let S := (mult_finite K (x + 2)).toFinset
  have h : ∀ z, ‖-1 - z‖ ≤ x + 2 → multiplicity K z ≠ 0 → z ∈ S :=
    fun z hz hm => (Set.Finite.mem_toFinset _).mpr ⟨hz, hm⟩
  rw [height_sum _ _ (S := S) (fun z hz hm =>
    h z ((radius_le_height K hm).trans (by linarith)) hm),
    disk_sum _ _ h, disk_sum _ _ (S := S) (fun z hz hm => h z (by linarith) hm)]
  constructor <;> apply Finset.sum_le_sum <;> intro z _
  · split
    next ht => rw [ite_eq_left ((height_le_radius z).trans ht)]
    split
    · exact_mod_cast multiplicity_nonneg K z
    · exact le_rfl
  · by_cases hm : multiplicity K z = 0
    · simp [hm]
    split
    next ht => rw [ite_eq_left ((radius_le_height K hm).trans (by linarith))]
    split
    · exact_mod_cast multiplicity_nonneg K z
    · exact le_rfl

end TruthMines.ZetaMultiplicity

end

/-!
## Stability of the main term

Subtract off the zeros of the auxiliary factor and allow a finite
correction for the orders at the two possible poles.
-/

section

open Filter Set Real Topology

namespace TruthMines.ZetaMultiplicity

variable (K : Type) [Field K] [NumberField K]

private lemma disk_difference (x : ℝ) :
    diskCount (vanish (completedZeta K)) x =
      diskCount (vanish (centeredZeta K)) x - diskCount (vanish poleFactor) x := by
  let S := (centered_strip K).zeros (x / 2) ∪ poleFactor_strip.zeros (x / 2)
  have hc : ∀ z, ‖-1 - z‖ ≤ x → vanish (centeredZeta K) z ≠ 0 → z ∈ S := by
    intro z hz hn
    apply Finset.mem_union.mpr
    left
    rw [(centered_strip K).mem_zeros, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact ⟨hz, by_contra fun ht => hn (((centered_strip K).vanish_iff z).mpr ht)⟩
  have hp : ∀ z, ‖-1 - z‖ ≤ x → vanish poleFactor z ≠ 0 → z ∈ S := by
    intro z hz hn
    apply Finset.mem_union.mpr
    right
    rw [poleFactor_strip.mem_zeros, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact ⟨hz, by_contra fun ht => hn ((poleFactor_strip.vanish_iff z).mpr ht)⟩
  have hm : ∀ z, ‖-1 - z‖ ≤ x → vanish (completedZeta K) z ≠ 0 → z ∈ S := by
    intro z hz hn
    by_cases h : vanish poleFactor z = 0
    · exact hc z hz (by rwa [vanish_centered, h, zero_add])
    · exact hp z hz h
  rw [disk_sum _ _ hm, disk_sum _ _ hc, disk_sum _ _ hp, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun z _ => by split <;> simp [vanish_centered]

private lemma disk_correction
    (he : ∀ z : ℂ, z ≠ 0 → z ≠ 1 → multiplicity K z = vanish (completedZeta K) z) :
    ∃ c : ℝ, ∀ᶠ x in atTop, diskCount (multiplicity K) x =
      diskCount (vanish (completedZeta K)) x + c := by
  classical
  let T : Finset ℂ := {0, 1}
  let f (z : ℂ) : ℝ := multiplicity K z - (vanish (completedZeta K) z : ℝ)
  refine ⟨∑ z ∈ T, f z, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  let S := (mult_finite K x).toFinset ∪ T
  have hc : ∀ z, ‖-1 - z‖ ≤ x → multiplicity K z ≠ 0 → z ∈ S :=
    fun z hz hn => Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr ⟨hz, hn⟩)
  have ht : ∀ z ∉ T, multiplicity K z = vanish (completedZeta K) z := by
    intro z hz
    simp [T] at hz
    exact he z hz.1 hz.2
  have hm : ∀ z, ‖-1 - z‖ ≤ x → vanish (completedZeta K) z ≠ 0 → z ∈ S := by
    intro z hz hn
    by_cases h : z ∈ T
    · exact Finset.mem_union_right _ h
    · exact hc z hz (by rwa [ht z h])
  rw [disk_sum _ _ hc, disk_sum _ _ hm, ← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
  have hT : T ⊆ S := Finset.subset_union_right
  refine (Finset.sum_subset hT ?_).symm.trans ?_
  · intro z _ hz
    rw [ht z hz, sub_self]
  · apply Finset.sum_congr rfl
    intro z hz
    have hu : ‖-1 - z‖ ≤ x := by
      apply le_trans _ hx
      simp [T] at hz
      rcases hz with rfl | rfl <;> norm_num
    simp [hu, f]

theorem height_limit_of_orders
    (he : ∀ z : ℂ, z ≠ 0 → z ≠ 1 → multiplicity K z = vanish (completedZeta K) z) :
    Tendsto (fun x => heightCount (multiplicity K) x / scale x) atTop
      (𝓝 ((Module.finrank ℚ K : ℝ) / π)) := by
  obtain ⟨c, hc⟩ := disk_correction K he
  have hd : Tendsto (fun x => diskCount (multiplicity K) x / scale x) atTop
      (𝓝 ((Module.finrank ℚ K : ℝ) / π)) := by
    have ht := ((centered_strip K).count.sub poleFactor_strip.count).add
      ((tendsto_const_nhds (x := c)).div_atTop scale_top)
    rw [zero_div, sub_zero, add_zero] at ht
    refine ht.congr' ?_
    filter_upwards [hc] with x hx
    rw [hx, disk_difference, add_div, sub_div]
  have hu := affine_limit hd zero_lt_one 2
  simp only [one_mul, mul_one] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hd hu
  · filter_upwards [eventually_gt_atTop 1] with x hx
    exact div_le_div_of_nonneg_right (count_bounds K x).1 (scale_pos hx).le
  · filter_upwards [eventually_gt_atTop 1] with x hx
    exact div_le_div_of_nonneg_right (count_bounds K x).2 (scale_pos hx).le

end TruthMines.ZetaMultiplicity

end

/-!
## Proportion
-/

section

/-! # The proportion of zeros of high multiplicity -/


open Filter Topology

namespace TruthMines.ZetaMultiplicity

variable (M : Type) [Field M] [NumberField M] (n : ℕ)

private lemma bounds (x : ℝ) :
    0 ≤ heightCount (large n (multiplicity M)) x ∧
    heightCount (large n (multiplicity M)) x ≤ heightCount (multiplicity M) x := by
  let S := zerosUpTo M x
  have hm : ∀ z, |z.im| ≤ x → multiplicity M z ≠ 0 → z ∈ S :=
    fun z hz hn => (mem_zerosUpTo M x z).mpr ⟨hz, hn⟩
  have hn : ∀ z, |z.im| ≤ x → large n (multiplicity M) z ≠ 0 → z ∈ S :=
    fun z hz hs => hm z hz (by intro he; simp [large, he] at hs)
  rw [height_sum _ _ hn, height_sum _ _ hm]
  constructor
  · apply Finset.sum_nonneg
    intro z _
    have hp : (0 : ℝ) ≤ multiplicity M z := by exact_mod_cast multiplicity_nonneg M z
    unfold large
    split_ifs <;> simp [hp]
  · apply Finset.sum_le_sum
    intro z _
    have hp : (0 : ℝ) ≤ multiplicity M z := by exact_mod_cast multiplicity_nonneg M z
    unfold large
    split_ifs <;> simp [hp]

theorem proportion_mem (x : ℝ) : proportion M n x ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨hl, hu⟩ := bounds M n x
  exact ⟨div_nonneg hl (hl.trans hu), div_le_one_of_le₀ hu (hl.trans hu)⟩

theorem lower_density {f : ℝ → ℝ} {a : ℝ}
    (h : Tendsto f atTop (𝓝 a)) (hb : ∀ᶠ x in atTop, f x ≤ proportion M n x) :
    a ≤ liminf (proportion M n) atTop := by
  have hu : IsBoundedUnder (· ≤ ·) atTop (proportion M n) :=
    ⟨1, eventually_map.mpr (.of_forall fun x => (proportion_mem M n x).2)⟩
  exact h.liminf_eq.ge.trans (liminf_le_liminf hb h.isBoundedUnder_ge hu.isCoboundedUnder_ge)

theorem high_unbounded (hn : 0 < n)
    (ht : Tendsto (heightCount (multiplicity M)) atTop atTop)
    (h : 0 < liminf (proportion M n) atTop) (T : ℝ) :
    ∃ z : ℂ, T < |z.im| ∧ 0 < z.re ∧ z.re < 1 ∧ (n : ℤ) ≤ zetaOrder M z := by
  obtain ⟨c, hc, hc'⟩ := exists_between h
  have hl : IsBoundedUnder (· ≥ ·) atTop (proportion M n) :=
    ⟨0, eventually_map.mpr (.of_forall fun x => (proportion_mem M n x).1)⟩
  obtain ⟨x, ⟨⟨hx, h₀⟩, h₁⟩, h₂⟩ := ((((eventually_ge_atTop T).and
    (ht.eventually (eventually_gt_atTop 0))).and (eventually_lt_of_lt_liminf hc' hl)).and
    ((ht.const_mul_atTop hc).eventually
      (eventually_gt_atTop (heightCount (large n (multiplicity M)) T)))).exists
  have hh := h₂.trans ((lt_div_iff₀ h₀).mp h₁)
  by_contra hall
  suffices he : heightCount (large n (multiplicity M)) x =
      heightCount (large n (multiplicity M)) T by exact (hh.ne he.symm).elim
  unfold heightCount
  congr 1
  funext z
  by_cases hz : |z.im| ≤ T
  · rw [ite_eq_left hz, ite_eq_left (hz.trans hx)]
  rw [ite_eq_right hz]
  have hb : ¬ (n : ℤ) ≤ multiplicity M z := by
    intro hlarge
    have hm := mult_strip M (z := z) (ne_of_gt (lt_of_lt_of_le (by exact_mod_cast hn) hlarge))
    rw [multiplicity, ite_eq_left hm] at hlarge
    exact hall ⟨z, lt_of_not_ge hz, hm.1, hm.2, hlarge⟩
  simp [large, hb]

end TruthMines.ZetaMultiplicity

end

/-!
## RiemannVonMangoldt
-/

section

/-! # The leading term in the Riemann–von Mangoldt formula for a number field -/


open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Arith CFT Thesis NumberField
open Filter Real Topology

namespace TruthMines.ZetaMultiplicity

variable (K : Type) [Field K] [NumberField K]

private lemma nonzero {s : ℂ} (h : 1 ≤ s.re) (hn : s ≠ 1) : completedZeta K s ≠ 0 := by
  let := Thesis.assemblyStepLTheory.{0}
  have hp := zero_lt_one.trans_le h
  rw [completed_eq K hp]
  exact mul_ne_zero (arch_ne K hp) (Arith.Prime.PIT.Analytic.nonvanishing K h hn)

theorem mult_eq (s : ℂ) (h₀ : s ≠ 0) (h₁ : s ≠ 1) :
    multiplicity K s = vanish (completedZeta K) s := by
  unfold multiplicity
  split
  next h => exact (vanish_completed K h.1).symm
  next h =>
    symm
    apply vanish_zero (completed_analytic K h₀ h₁)
    rcases lt_or_ge s.re 1 with ht | ht
    · rcases (le_of_not_gt fun hp => h ⟨hp, ht⟩).lt_or_eq with hs | hs
      · exact completed_left_ne K hs
      · exact reflection_edge K hs h₀ (nonzero K (by simp [hs]) (by simpa using h₀))
    · exact nonzero K ht h₁

/-- The nontrivial zeros in `|Im s| ≤ T`, counted with multiplicity,
have leading term `[K : ℚ] / π` on the `T log T` scale. -/
theorem riemannVonMangoldt :
    Tendsto (fun x => heightCount (multiplicity K) x / scale x) atTop
      (𝓝 ((Module.finrank ℚ K : ℝ) / π)) :=
  height_limit_of_orders K (mult_eq K)

end TruthMines.ZetaMultiplicity

end

/-!
## The split torus, its normalizer and a class sum in even characteristic

Write B for the upper triangular subgroup, T for the diagonal subgroup and D
for T together with its other Weyl coset in SL₂. We compare class sums by
pairing each element of D outside T with a nonidentity upper unipotent.
-/

section

open Matrix Finset
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Split

variable {F : Type*} [Field F]

lemma upper_one : upper (1 : Fˣ) 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper]

private lemma upper_mul (a c : Fˣ) (b d : F) :
    upper a b * upper c d = upper (a*c) (a*d + b*↑c⁻¹) := by
  apply Subtype.ext
  change (!![(a : F), b; 0, (↑a⁻¹ : F)] * !![(c : F), d; 0, (↑c⁻¹ : F)]) = _
  simp [upper, mul_comm]

private lemma upper_inv (a : Fˣ) (b : F) : (upper a b)⁻¹ = upper a⁻¹ (-b) := by
  apply inv_eq_of_mul_eq_one_right
  rw [upper_mul, mul_inv_cancel]
  simpa [mul_comm] using (upper_one (F := F))

private lemma upper_inj {a c : Fˣ} {b d : F} (h : upper a b = upper c d) :
    a = c ∧ b = d := by
  exact ⟨Units.ext (congrArg (fun x : SL(2, F) => x 0 0) h),
    congrArg (fun x : SL(2, F) => x 0 1) h⟩

variable (F) in
def borel : Subgroup SL(2, F) where
  carrier := {g | ∃ a b, upper a b = g}
  one_mem' := ⟨1, 0, upper_one⟩
  mul_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨_, _, (upper_mul a c b d).symm⟩
  inv_mem' := by
    rintro _ ⟨a, b, rfl⟩
    exact ⟨_, _, (upper_inv a b).symm⟩

private lemma anti_mul (a c : Fˣ) : anti a * anti c = upper (-(a*c⁻¹)) 0 := by
  apply Subtype.ext
  change (!![0, (a : F); -(↑a⁻¹ : F), 0] * !![0, (c : F); -(↑c⁻¹ : F), 0]) = _
  simp [upper, mul_comm]

private lemma upper_anti (a c : Fˣ) : upper a 0 * anti c = anti (a*c) := by
  apply Subtype.ext
  change (!![(a : F), 0; 0, (↑a⁻¹ : F)] * !![0, (c : F); -(↑c⁻¹ : F), 0]) = _
  simp [anti, mul_comm]

private lemma anti_upper (a c : Fˣ) : anti a * upper c 0 = anti (a*c⁻¹) := by
  apply Subtype.ext
  change (!![0, (a : F); -(↑a⁻¹ : F), 0] * !![(c : F), 0; 0, (↑c⁻¹ : F)]) = _
  simp [anti, mul_comm]


theorem torus_le_dihedral (F : Type*) [Field F] : torus F ≤ dihedral F :=
  fun _ h => .inl h

private def borelEquiv : Fˣ × F ≃ borel F :=
  Equiv.ofBijective (fun z => ⟨upper z.1 z.2, z.1, z.2, rfl⟩) (by
    constructor
    · intro x y h
      exact Prod.ext (upper_inj (congrArg Subtype.val h)).1 (upper_inj (congrArg Subtype.val h)).2
    · rintro ⟨_, a, b, rfl⟩
      exact ⟨(a, b), rfl⟩)

private def torusEquiv : Fˣ ≃ torus F :=
  Equiv.ofBijective (fun a => ⟨upper a 0, a, rfl⟩) (by
    constructor
    · intro x y h
      exact (upper_inj (congrArg Subtype.val h)).1
    · rintro ⟨_, a, rfl⟩
      exact ⟨a, rfl⟩)

private lemma upper_ne_anti (x y : Fˣ) : upper x 0 ≠ anti y :=
  fun h => x.ne_zero (congrArg (fun g : SL(2, F) => g 0 0) h)

private def dihedralEquiv : Fˣ ⊕ Fˣ ≃ dihedral F :=
  Equiv.ofBijective (Sum.elim (fun a => ⟨upper a 0, .inl ⟨a, rfl⟩⟩)
    (fun a => ⟨anti a, .inr ⟨a, rfl⟩⟩)) (by
    constructor
    · rintro (x | x) (y | y) h
      · exact congrArg Sum.inl (upper_inj (congrArg Subtype.val h)).1
      · exact (upper_ne_anti x y (congrArg Subtype.val h)).elim
      · exact (upper_ne_anti y x (congrArg Subtype.val h.symm)).elim
      · exact congrArg Sum.inr (Units.ext (congrArg (fun g : dihedral F => g.val 0 1) h))
    · rintro ⟨_, (⟨a, rfl⟩ | ⟨a, rfl⟩)⟩
      · exact ⟨.inl a, rfl⟩
      · exact ⟨.inr a, rfl⟩)

variable [CharP F 2]

private lemma conj_anti (a : Fˣ) : IsConj (upper (1 : Fˣ) (a : F)) (anti a) := by
  let g : SL(2, F) := ⟨!![1, 0; (↑a⁻¹ : F), 1], by simp⟩
  refine ⟨toUnits g, ?_⟩
  change g * upper (1 : Fˣ) (a : F) = anti a * g
  apply Subtype.ext
  change (g.val * (upper 1 (a : F)).val) = (anti a).val * g.val
  simp [g, upper, anti, CharTwo.neg_eq, CharTwo.add_self_eq_zero]

omit [CharP F 2] in
private lemma conj_upper (a : Fˣ) (ha : a ≠ 1) (hn : a ≠ -1) (b : F) : IsConj (upper a b) (upper a 0) := by
  have hn : (a : F) - ↑a⁻¹ ≠ 0 := by
    intro h
    have hs : (a : F)^2 = (1 : F)^2 := by
      rw [one_pow, sq, ← Units.mul_inv a, ← sub_eq_zero.mp h]
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hs with e | e
    · exact ha (Units.ext e)
    · exact hn (Units.ext e)
  let x := b / ((a : F) - ↑a⁻¹)
  refine ⟨toUnits (upper 1 x), ?_⟩
  change upper 1 x * upper a b = upper a 0 * upper 1 x
  rw [upper_mul, upper_mul, one_mul, mul_one, Units.val_one, one_mul, zero_mul, add_zero]
  congr 1
  have hx : x * ((a : F) - ↑a⁻¹) = b := div_mul_cancel₀ _ hn
  rw [mul_sub] at hx
  rw [← hx, sub_add_cancel, mul_comm]

section Sums

variable [Fintype F]

theorem card_borel (F : Type*) [Field F] [Fintype F] :
    Nat.card (borel F) = Fintype.card Fˣ * Fintype.card F := by
  rw [← Nat.card_congr borelEquiv, Nat.card_eq_fintype_card, Fintype.card_prod]

theorem card_torus (F : Type*) [Field F] [Fintype F] :
    Nat.card (torus F) = Fintype.card Fˣ := by
  rw [← Nat.card_congr torusEquiv, Nat.card_eq_fintype_card]

theorem card_dihedral (F : Type*) [Field F] [Fintype F] :
    Nat.card (dihedral F) = 2 * Fintype.card Fˣ := by
  rw [← Nat.card_congr dihedralEquiv, Nat.card_eq_fintype_card, Fintype.card_sum, two_mul]

theorem card_field (F : Type*) [Field F] [Fintype F] :
    Fintype.card F = Fintype.card Fˣ + 1 := by
  rw [Fintype.card_units, Nat.sub_add_cancel Fintype.card_pos]

variable {R : Type*} [CommRing R] (f : SL(2, F) → R)
  (hf : ∀ {g h}, IsConj g h → f g = f h)

include hf in
private lemma unipotent_sum :
    ∑ b : F, f (upper 1 b) = f 1 + ∑ a : Fˣ, f (anti a) := by
  rw [← add_sum_erase _ _ (mem_univ (0 : F)), upper_one]
  congr 1
  symm
  refine sum_bij (fun a _ => (a : F)) (fun a _ => mem_erase.mpr ⟨a.ne_zero, mem_univ _⟩)
    (fun _ _ _ _ h => Units.ext h) ?_ (fun a _ => (hf (conj_anti a)).symm)
  exact fun b hb => ⟨Units.mk0 b (mem_erase.mp hb).1, mem_univ _, rfl⟩

include hf in
private lemma discrepancy :
    (∑ a : Fˣ, ∑ b : F, f (upper a b)) - Fintype.card F * ∑ a : Fˣ, f (upper a 0) =
      (∑ a : Fˣ, f (anti a)) - Fintype.card Fˣ * f 1 := by
  rw [mul_sum, ← sum_sub_distrib, sum_eq_single_of_mem 1 (mem_univ _)]
  · rw [unipotent_sum f hf, upper_one, card_field F]
    push_cast
    ring
  · intro a _ ha
    simp [fun b => hf (conj_upper a ha (by rw [show -(1 : Fˣ) = 1 from Units.ext (CharTwo.neg_eq _)]; exact ha) b)]

include hf in
/-- The integrally scaled class sum identity underlying the zeta relation. -/
theorem class_sum :
    (∑ g : borel F, f g) + Fintype.card Fˣ * f 1 =
      (∑ g : dihedral F, f g) + Fintype.card Fˣ * ∑ g : torus F, f g := by
  rw [← Equiv.sum_comp borelEquiv, ← Equiv.sum_comp dihedralEquiv, ← Equiv.sum_comp torusEquiv,
    Fintype.sum_prod_type, Fintype.sum_sum_type]
  change (∑ a : Fˣ, ∑ b : F, f (upper a b)) + Fintype.card Fˣ * f 1 =
    (∑ a : Fˣ, f (upper a 0)) + (∑ a : Fˣ, f (anti a)) +
      Fintype.card Fˣ * ∑ a : Fˣ, f (upper a 0)
  have he := discrepancy f hf
  rw [card_field F] at he
  push_cast at he
  rw [sub_eq_iff_eq_add.mp he]
  ring

end Sums

end TruthMines.ZetaMultiplicity.Split

end

/-!
## Permutation
-/

section

/-! # The regular, Borel, split torus and dihedral permutation characters -/


open scoped MatrixGroups Classical

open TruthMines.Core.NumberTheory.Arith.CosetFixedPoints

namespace TruthMines.ZetaMultiplicity.Split

variable {F : Type*} [Field F] [CharP F 2] [Fintype F]

/-- A relation in the rational representation ring, expressed in fixed-point counts. -/
theorem fixed_relation (x : SL(2, F)) :
    fixed x ⊥ + Fintype.card F * fixed x (borel F) =
      2 * fixed x (dihedral F) + Fintype.card Fˣ * fixed x (torus F) := by
  have hs : ∀ (H : Subgroup SL(2, F)) [Fintype H],
      (∑ y : H, (transporters x y : ℤ)) = Nat.card H * (fixed x H : ℤ) := by
    intro H inst
    exact_mod_cast sum_transporters x H
  have hb : (transporters x 1 : ℤ) = fixed x ⊥ := by
    have h : ((default : (⊥ : Subgroup SL(2, F))) : SL(2, F)) = 1 :=
      (default : (⊥ : Subgroup SL(2, F))).property
    simpa [h] using hs ⊥
  have he := class_sum (fun y => (transporters x y : ℤ))
    (fun {_ _} h => congrArg Nat.cast (transporters_conj x h))
  rw [hs, hs, hs, hb, card_borel, card_torus, card_dihedral] at he
  push_cast at he
  have h : (Fintype.card Fˣ : ℤ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  apply_fun (Nat.cast : ℕ → ℤ) using Nat.cast_injective
  push_cast
  apply mul_left_cancel₀ h
  convert he using 1 <;> ring

end TruthMines.ZetaMultiplicity.Split

end

/-!
## Detecting high multiplicity via two fixed fields

A positive excess in the zeta order of the dihedral fixed field over
that of the Borel fixed field costs at least `q + 1` zeros upstairs,
counted with multiplicity. We use only abelian holomorphy.
-/

section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Arith Artin CFT NumberField
open scoped MatrixGroups Classical

open TruthMines.Core.NumberTheory.Arith.CosetFixedPoints

namespace TruthMines.ZetaMultiplicity

variable {K M L : IntermediateField ℚ ℂ} [NumberField K] [NumberField M] [NumberField L]
  {G : Type} [Group G]

private abbrev permutation (K L : IntermediateField ℚ ℂ) [NumberField L] :=
  perm qbar (isOpen_GKrel (K := K) (L := L))

omit [NumberField K] in
private theorem perm_val (π : GK K →* G) (hπ : Function.Surjective π)
    {H : Subgroup G} (hL : GKrel K L = H.comap π) (g : GK K) :
    (permutation K L).character g = (fixed (π g) H : qbar) := by
  exact permutationCharacter_of_comap π hπ H hL g

theorem index_degree (e : K ≤ L) :
    (GKrel K L).index * Module.finrank ℚ K = Module.finrank ℚ L := by
  rw [GKrel, ← Subgroup.relIndex, ← index_GK K, ← index_GK L,
    Subgroup.relIndex_mul_index (GK_antitone e)]

theorem fixed_field [Finite G] (e : K ≤ M) (π : GK K →* G)
    (hπ : Function.Surjective π) (hk : GKrel K M = (⊥ : Subgroup G).comap π)
    (H : Subgroup G) :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L), K ≤ L ∧ GKrel K L = H.comap π ∧
      Nat.card H * Module.finrank ℚ L = Module.finrank ℚ M := by
  have he : GKrel K M ≤ H.comap π := by rw [hk]; exact Subgroup.comap_mono bot_le
  obtain ⟨L, hL, eL, h⟩ := exists_GKrel_eq (H.comap π) (Subgroup.isOpen_mono he isOpen_GKrel)
  refine ⟨L, hL, eL, h, ?_⟩
  rw [← index_degree eL, ← index_degree e, h, hk, Subgroup.index_comap_of_surjective _ hπ,
    Subgroup.index_comap_of_surjective _ hπ, ← mul_assoc, Subgroup.card_mul_index, Subgroup.index_bot]

namespace Split

variable {F : Type} [Field F] [CharP F 2] [Fintype F]
  [ComplexTheory] [Reciprocity] [Thesis.LTheory.{0}]

private theorem order_relation {B D C : IntermediateField ℚ ℂ}
    [NumberField B] [NumberField D] [NumberField C]
    (e : K ≤ M) (eB : K ≤ B) (eD : K ≤ D) (eC : K ≤ C)
    (π : GK K →* SL(2, F)) (hπ : Function.Surjective π)
    (hM : GKrel K M = (⊥ : Subgroup SL(2, F)).comap π)
    (hB : GKrel K B = (borel F).comap π) (hD : GKrel K D = (dihedral F).comap π)
    (hC : GKrel K C = (torus F).comap π) (s : ℂ) :
    zetaOrder M s + (Fintype.card F : ℤ) * zetaOrder B s =
      2 * zetaOrder D s + (Fintype.card Fˣ : ℤ) * zetaOrder C s := by
  have he : ((permutation K M).prod ((permutation K B).copies (Fintype.card F))).character =
      (((permutation K D).copies 2).prod ((permutation K C).copies (Fintype.card Fˣ))).character := by
    rw [character_prod, character_prod, character_copies, character_copies, character_copies]
    funext g
    simp only [Pi.add_apply, Pi.smul_apply]
    simp only [nsmul_eq_mul, perm_val π hπ hM, perm_val π hπ hB,
      perm_val π hπ hD, perm_val π hπ hC]
    exact_mod_cast fixed_relation (π g)
  have ha := isAdditive_ordL (K := K) ∅ s
  have h := ha.congr he
  rw [ha.prod, ha.prod, ha.copies, ha.copies, ha.copies] at h
  simpa only [permutation, order_perm e, order_perm eB, order_perm eD, order_perm eC,
    nsmul_eq_mul, Nat.cast_ofNat] using h

/-- The extension from the dihedral fixed field to the torus fixed field
is quadratic. Its relative zeta has no poles away from one. -/
theorem comparison (e : K ≤ M) (π : GK K →* SL(2, F))
    (hπ : Function.Surjective π) (hk : π.ker = GKrel K M) :
    ∃ (B D : IntermediateField ℚ ℂ) (_ : NumberField B) (_ : NumberField D),
      (Fintype.card Fˣ * Fintype.card F) * Module.finrank ℚ B = Module.finrank ℚ M ∧
      (2 * Fintype.card Fˣ) * Module.finrank ℚ D = Module.finrank ℚ M ∧
      ∀ s : ℂ, s ≠ 1 → zetaOrder B s +
        ((Fintype.card F : ℤ) + 1) * (zetaOrder D s - zetaOrder B s) ≤ zetaOrder M s := by
  have hM : GKrel K M = (⊥ : Subgroup SL(2, F)).comap π := hk.symm
  obtain ⟨B, iB, eB, hB, dB⟩ := fixed_field e π hπ hM (borel F)
  obtain ⟨D, iD, eD, hD, dD⟩ := fixed_field e π hπ hM (dihedral F)
  obtain ⟨C, iC, eC, hC, dC⟩ := fixed_field e π hπ hM (torus F)
  rw [card_borel] at dB
  rw [card_dihedral] at dD
  rw [card_torus] at dC
  refine ⟨B, D, iB, iD, dB, dD, ?_⟩
  have eDC : D ≤ C := by
    apply (GKrel_le_iff eC).mp
    rw [hC, hD]
    exact Subgroup.comap_mono (torus_le_dihedral F)
  have hDC : (GKrel D C).index = 2 := by
    apply mul_right_cancel₀ (Module.finrank_pos (R := ℚ) (M := D)).ne'
    rw [index_degree eDC]
    apply mul_left_cancel₀ (Fintype.card_pos (α := Fˣ)).ne'
    rw [dC, ← dD]
    ring
  intro s hs
  have h := order_relation e eB eD eC π hπ hM hB hD hC s
  rw [card_field] at h ⊢
  push_cast at h ⊢
  linarith [mul_le_mul_of_nonneg_left (quadratic eDC hDC hs)
    (Nat.cast_nonneg (α := ℤ) (Fintype.card Fˣ))]

end Split
end TruthMines.ZetaMultiplicity

end

/-!
## Transport from an action by field automorphisms

The fixed field of the given group need not be the rational field.
We realize the resulting extension as a pair of subfields of ℂ and
identify the zeta orders of the top fields.
-/

section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Arith CFT Artin NumberField
open TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis
open Filter Set Topology

namespace TruthMines.ZetaMultiplicity

variable {M L : Type} [Field M] [Field L] [NumberField M] [NumberField L]

theorem zetaOrder_congr (e : L ≃+* M) : zetaOrder L = zetaOrder M := by
  let := Thesis.assemblyStepLTheory.{0}
  have he : (1 : Hecke L).L ∅ = (1 : Hecke M).L ∅ := by
    refine Thesis.meroNF_ext (x := 2) (fun s _ => Hecke.L_meromorphicNFAt _ _ s)
      (fun s _ => Hecke.L_meromorphicNFAt _ _ s) ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Complex.continuous_re.continuousAt.eventually
      (lt_mem_nhds (show 1 < (2 : ℂ).re by norm_num)))] with s hs
    rw [trivialL_eq_dedekindZeta L hs, trivialL_eq_dedekindZeta M hs, Dedekind.transport e]
  funext s
  rw [zetaOrder, zetaOrder, he]

theorem field_quotient {G : Type} [Group G] (ρ : G →* Gal(M/ℚ)) (hρ : Function.Injective ρ) :
    ∃ (K L : IntermediateField ℚ ℂ) (_ : NumberField K) (_ : NumberField L)
      (π : GK K →* G), K ≤ L ∧ Function.Surjective π ∧ π.ker = GKrel K L ∧
        ∃ a : L ≃+* M, ∀ (g : GK K) (x : L),
          (g : GQ) (inclAlg L x) = inclAlg L x ↔ ρ (π g) (a x) = a x := by
  let F := IntermediateField.fixedField ρ.range
  let a : G ≃* Gal(M/F) := (MonoidHom.ofInjective hρ).trans
    (IntermediateField.subgroupEquivAlgEquiv ρ.range)
  have : IsGalois F M := by
    apply IsGalois.of_card_aut_eq_finrank
    rw [show Module.finrank F M = Nat.card ρ.range from
      IntermediateField.finrank_fixedField_eq_card ρ.range]
    exact Nat.card_congr (IntermediateField.subgroupEquivAlgEquiv ρ.range).symm.toEquiv
  obtain ⟨K, L, e, iK, iL, hg, ⟨b⟩⟩ := exists_square F M
  let := incAlg e
  have : (GKrel K L).Normal := (normal_GKrel_iff e).mpr hg
  let c := b.gal.trans a.symm
  refine ⟨K, L, iK, iL, c.toMonoidHom.comp (restrictRel e), e,
    c.surjective.comp (restrictRel_surjective e),
    (MonoidHom.ker_comp_of_injective _ _ c.injective).trans (ker_restrictRel e),
    b.top, fun g x => ?_⟩
  have he (u : Gal(M/F)) : ρ (a.symm u) (b.top x) = u (b.top x) := by
    change a (a.symm u) (b.top x) = _
    rw [MulEquiv.apply_symm_apply]
  change (g : GQ) (inclAlg L x) = inclAlg L x ↔
    ρ (a.symm (b.gal (restrictRel e g))) (b.top x) = b.top x
  rw [he, Square.gal_apply_top, b.top.injective.eq_iff, ← inclAlg_restrictRel e,
    (inclAlg L).injective.eq_iff]

end TruthMines.ZetaMultiplicity

end

/-!
## Excess
-/

section

/-! # A pointwise and a summed lower bound for large multiplicities -/


open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Arith CFT Artin NumberField
open TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity

/-- Only zeros of multiplicity at least `n` can pay for positive excess. -/
theorem large_lower {b d m : ℤ} {n : ℕ} (hb : 0 ≤ b) (h : b + n * (d - b) ≤ m) :
    (n : ℤ) * (d - b) ≤ if (n : ℤ) ≤ m then m else 0 := by
  split
  · linarith
  next ht =>
    by_cases hd : d ≤ b
    · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hd)
    · have h₁ : 1 ≤ d - b := by omega
      exact (ht ((le_mul_of_one_le_right (Int.natCast_nonneg n) h₁).trans
        ((le_add_of_nonneg_left hb).trans h))).elim

variable {M B D : Type} [Field M] [Field B] [Field D]
  [NumberField M] [NumberField B] [NumberField D]

theorem sum_excess {n : ℕ}
    (h : ∀ z, (n : ℤ) * (multiplicity D z - multiplicity B z) ≤
      large n (multiplicity M) z) (x : ℝ) :
    (n : ℝ) * (heightCount (multiplicity D) x - heightCount (multiplicity B) x) ≤
      heightCount (large n (multiplicity M)) x := by
  let S := zerosUpTo D x ∪ zerosUpTo B x ∪ zerosUpTo M x
  have hd : ∀ z, |z.im| ≤ x → multiplicity D z ≠ 0 → z ∈ S := fun z hz hn =>
    Finset.mem_union_left _ (Finset.mem_union_left _ ((mem_zerosUpTo D x z).mpr ⟨hz, hn⟩))
  have hb : ∀ z, |z.im| ≤ x → multiplicity B z ≠ 0 → z ∈ S := fun z hz hn =>
    Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_zerosUpTo B x z).mpr ⟨hz, hn⟩))
  have hm : ∀ z, |z.im| ≤ x → large n (multiplicity M) z ≠ 0 → z ∈ S := fun z hz hn =>
    Finset.mem_union_right _ ((mem_zerosUpTo M x z).mpr
      ⟨hz, by intro he; simp [large, he] at hn⟩)
  rw [height_sum _ _ hd, height_sum _ _ hb, height_sum _ _ hm,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z _
  by_cases hz : |z.im| ≤ x
  · simp only [ite_eq_left hz]
    exact_mod_cast h z
  · simp [hz]

namespace Split

variable {F : Type} [Field F] [CharP F 2] [Fintype F]

/-- Every faithful action gives a pair of fields with an explicit degree gap.
Each unit of excess in their zero counts forces `q + 1` units of multiplicity
in zeros of order at least `q + 1` upstairs. -/
theorem excess (ρ : SL(2, F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ) :
    ∃ (B D : IntermediateField ℚ ℂ) (_ : NumberField B) (_ : NumberField D),
      (Fintype.card Fˣ * Fintype.card F) * Module.finrank ℚ B = Module.finrank ℚ M ∧
      (2 * Fintype.card Fˣ) * Module.finrank ℚ D = Module.finrank ℚ M ∧
      ∀ x : ℝ, ((Fintype.card F : ℝ) + 1) *
        (heightCount (multiplicity D) x - heightCount (multiplicity B) x) ≤
          heightCount (large (Fintype.card F + 1) (multiplicity M)) x := by
  let := classFieldTheory
  let := Thesis.assemblyStepLTheory.{0}
  let := Artin.Euler.theory
  obtain ⟨K, L, iK, iL, π, e, hπ, hk, a, _⟩ := field_quotient ρ hρ
  obtain ⟨B, D, iB, iD, hb, hd, he⟩ := comparison e π hπ hk
  have hs : Module.finrank ℚ L = Module.finrank ℚ M := a.toRatAlgEquiv.toLinearEquiv.finrank_eq
  refine ⟨B, D, iB, iD, hb.trans hs, hd.trans hs, fun x => ?_⟩
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add]
  apply sum_excess
  intro z
  apply large_lower (multiplicity_nonneg B z)
  by_cases hz : 0 < z.re ∧ z.re < 1
  · have hn : z ≠ 1 := by rintro rfl; simp at hz
    simpa only [multiplicity, ite_eq_left hz, Nat.cast_add, Nat.cast_one, zetaOrder_congr a]
      using he z hn
  · simp [multiplicity, hz]

end Split
end TruthMines.ZetaMultiplicity

end

/-!
## Large multiplicities for special linear groups in characteristic two

When the automorphism group contains the special linear group in
dimension two over a field with `q ≥ 4` elements in characteristic two,
a proportion at least `(q+1)(q-2)/(2q(q-1))` of the nontrivial zeros
have multiplicity at least `q+1`. Here we count with multiplicities
and take lower density by absolute height.
-/

section

open Filter Real Topology
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity

variable (M : Type) [Field M] [NumberField M]

theorem total_limit : Tendsto (heightCount (multiplicity M)) atTop atTop := by
  have hp : (0 : ℝ) < Module.finrank ℚ M := by exact_mod_cast Module.finrank_pos
  refine ((riemannVonMangoldt M).pos_mul_atTop (by positivity) scale_top).congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  exact div_mul_cancel₀ _ (scale_pos hx).ne'

namespace Split

variable {M} {F : Type} [Field F] [CharP F 2] [Fintype F]

theorem bound_pos {q : ℝ} (hq : 2 < q) : 0 < bound q :=
  div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))

private lemma leading {q d b m : ℝ} (hq : 2 < q) (hm : 0 < m)
    (hb : (q - 1) * q * b = m) (hd : 2 * (q - 1) * d = m) :
    (q + 1) * (d / π - b / π) / (m / π) = bound q := by
  have hp : 0 < q := by linarith
  have ht : 0 < q - 1 := by linarith
  have hb' : b = m / ((q - 1) * q) := (eq_div_iff (by positivity)).mpr (by rwa [mul_comm])
  have hd' : d = m / (2 * (q - 1)) := (eq_div_iff (by positivity)).mpr (by rwa [mul_comm])
  rw [hb', hd', bound]
  field_simp

/-- A lower bound for the proportion of zeros of multiplicity at least `q+1`.
No holomorphy conjecture on irreducible Artin L-functions is needed. -/
theorem density (ρ : SL(2, F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ)
    (hq : 2 < Fintype.card F) :
    bound (Fintype.card F : ℝ) ≤ liminf (proportion M (Fintype.card F + 1)) atTop := by
  obtain ⟨B, D, iB, iD, hb, hd, he⟩ := excess ρ hρ
  have hp : (0 : ℝ) < Module.finrank ℚ M := by exact_mod_cast Module.finrank_pos
  have ht := (((riemannVonMangoldt D).sub (riemannVonMangoldt B)).const_mul
    ((Fintype.card F : ℝ) + 1)).div (riemannVonMangoldt M) (by positivity)
  have heq : (Fintype.card F : ℝ) - 1 = Fintype.card Fˣ := by
    rw [card_field]; push_cast; ring
  rw [leading (by exact_mod_cast hq) hp (by rw [heq]; exact_mod_cast hb)
    (by rw [heq]; exact_mod_cast hd)] at ht
  apply lower_density M _ ht
  filter_upwards [eventually_gt_atTop 1, (total_limit M).eventually
    (eventually_gt_atTop 0)] with x hx hs
  rw [Pi.div_apply, ← sub_div, ← mul_div_assoc, div_div_div_cancel_right₀ (scale_pos hx).ne']
  exact div_le_div_of_nonneg_right (he x) hs.le

/-- Zeros realizing the threshold occur at unbounded height. -/
theorem unbounded (ρ : SL(2, F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ)
    (hq : 2 < Fintype.card F) (T : ℝ) :
    ∃ z : ℂ, T < |z.im| ∧ 0 < z.re ∧ z.re < 1 ∧
      (Fintype.card F : ℤ) + 1 ≤ zetaOrder M z := by
  simpa only [Nat.cast_succ] using
    high_unbounded M _ (Nat.succ_pos _) (total_limit M)
      ((bound_pos (by exact_mod_cast hq)).trans_le (density ρ hρ hq)) T

/-- The order bound applies to the actual meromorphic continuation. -/
theorem high_zeros (ρ : SL(2, F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ)
    (hq : 2 < Fintype.card F) (T : ℝ) :
    ∃ z : ℂ, T < |z.im| ∧ 0 < z.re ∧ z.re < 1 ∧ zeta M z = 0 ∧
      (Fintype.card F : WithTop ℤ) + 1 ≤ meromorphicOrderAt (zeta M) z := by
  obtain ⟨z, ht, hl, hu, hm⟩ := unbounded ρ hρ hq T
  have hn : z ≠ 1 := by rintro rfl; simp at hu
  refine ⟨z, ht, hl, hu, by_contra (fun he => ?_), ?_⟩
  · rw [(order_zero_iff M hn).mpr he] at hm
    omega
  · rw [zeta_order]
    exact_mod_cast hm

end Split
end TruthMines.ZetaMultiplicity

end
