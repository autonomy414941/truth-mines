module

public import TruthMines.Results.LacunarySeries.Term
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Geometry.MarkedHeights
import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Projective.SinglePlaceForms
import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Geometry.Escape
import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Geometry.GermCoordinates

/-!
# Separation by logarithmic vectors

If a term uses a particular basis coordinate, the subspace theorem bounds
the vector of that coordinate from above, place by place. The product
formula upgrades this to a two-sided estimate. Consequently a sufficiently
small linear combination vanishes exactly on a cluster about any prescribed
vector above the precision threshold.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.GermCoordinates

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.SinglePlaceForms

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.MarkedHeights

open TruthMines.Core.NumberTheory
open Arith Transcendence.CurvePeriods
open Filter Real
open scoped Classical Topology

variable {K : Type} [Field K] [NumberField K] {S : Marks K} {d : Type} [Fintype d]

variable {s : Scale} {h q : ℝ} {z : d → Term S s}

private theorem height_bound (hz : ∀ i, Term.Cost h (z i))
    (hx : Escapes K (fun n i => (z i).x n) s.along) (i : d) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in s.along, projHt (fun j => (z j).x n) ≤ B * s.t n := by
  have : Nonempty d := ⟨i⟩
  choose b hb using fun j => (hz j).growth
  refine ⟨max 1 (∑ j, b j), lt_max_of_lt_left zero_lt_one, ?_⟩
  filter_upwards [s.positive, hx.eventually_ne, eventually_all.mpr hb] with n ht hn h'
  refine (projHt_le_heights hn).trans ((Finset.sum_le_sum (fun j _ => h' j)).trans ?_)
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) ht.le

def loss (q h : ℝ) : ℝ := ((q + 1) * q + 3) * h

private theorem local_lower (hz : ∀ i, Term.Cost h (z i)) (hh : 0 < h)
    (hx : Escapes K (fun n i => (z i).x n) s.along) (hq : Fintype.card d ≤ q)
    (v : S) (σ : K →+* closureAt v.val.base) (hσ : ∀ x, ‖σ x‖ = v.val.abv x)
    (a : d → closureAt v.val.base) (ha : ∀ i, a i ∈ coeffFieldAt PeriodComplex v.val.base)
    (i : d) (hi : a i ≠ 0) :
    ∀ᶠ n in s.along, 0 < ‖∑ j, a j * σ ((z j).x n)‖ ∧
      ((z i).w v - loss q h) * s.t n ≤ v.val.weight * log ‖∑ j, a j * σ ((z j).x n)‖ := by
  obtain ⟨B,hB,hHt⟩ := height_bound hz hx i
  have hl := one_form hx s.grows hB hHt v σ hσ a ha i hi hh
  have hu := ((z i).slope v).eventually (lt_mem_nhds (sub_lt_self _ hh))
  filter_upwards [s.positive, hl, hu, hx.coord i, eventually_all.mpr hz] with n ht hn hw hi' hc
  refine ⟨hn.1, ?_⟩
  have hc' : (z i).c n ≠ 0 := left_ne_zero_of_mul hi'
  have hl' := hn.2 (fun j => (z j).c n) (fun j => (z j).u n) (fun j => rfl)
    (fun j => (z j).supp n)
  rw [Term.x, vector_mul S hc' ((z i).supp n).ne, Pi.add_apply] at hl'
  have hs : ∑ j, height ((z j).c n) ≤ (Fintype.card d : ℝ) * (h * s.t n) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun j _ => hc j
  have hq' := (Nat.cast_nonneg (α := ℝ) (Fintype.card d)).trans hq
  have he : (Fintype.card d + 1 : ℝ) * ∑ j, height ((z j).c n) ≤
      (q + 1) * (q * (h * s.t n)) := by
    refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_
    gcongr
  unfold loss
  linarith only [hl', he, (lt_div_iff₀ ht).mp hw,
    (neg_le_neg (hc i)).trans (neg_height_le_vector _ v)]

private theorem local_upper {y : Term S s} (hy : Term.Cost h y) (hh : 0 < h) (v : S) :
    ∀ᶠ n in s.along, y.x n ≠ 0 →
      vector S (y.x n) v ≤ (y.w v + 2 * h) * s.t n := by
  have hu := (y.slope v).eventually (gt_mem_nhds (lt_add_of_pos_right _ hh))
  filter_upwards [s.positive, hu, hy] with n ht hw hc hne
  have hc' : y.c n ≠ 0 := left_ne_zero_of_mul hne
  rw [Term.x, vector_mul S hc' (y.supp n).ne, Pi.add_apply]
  linarith only [(div_lt_iff₀ ht).mp hw, (vector_le_height _ v).trans hc]

private theorem coordinate_le (hz : ∀ i, Term.Cost h (z i)) (hh : 0 < h)
    (hx : Escapes K (fun n i => (z i).x n) s.along) (hq : Fintype.card d ≤ q)
    {y : Term S s} (hy : Term.Cost h y) {a : d → K}
    (he : ∀ᶠ n in s.along, ∑ j, a j * (z j).x n = y.x n) {i : d} (hi : a i ≠ 0)
    (v : S) : (z i).w v - y.w v ≤ loss q h + 2 * h := by
  obtain ⟨σ, hσ⟩ := realize v.val
  have hl := local_lower hz hh hx hq v σ hσ (fun j => σ (a j)) (fun _ => mem_coeffField σ _)
    i ((map_ne_zero σ).mpr hi)
  obtain ⟨n, ht, hn, hu, he'⟩ := (s.positive.and (hl.and ((local_upper hy hh v).and he))).exists
  have e : ∑ j, σ (a j) * σ ((z j).x n) = σ (y.x n) := by rw [← he', map_sum]; simp
  rw [e, hσ] at hn
  have hne := v.val.abv.pos_iff.mp hn.1
  have ht' := hn.2.trans (hu hne)
  linarith only [(mul_le_mul_iff_left₀ ht).mp ht']

def spread (S : Marks K) (q h : ℝ) : ℝ :=
  (Fintype.card S + 1 : ℝ) * (loss q h + 2 * h)

/-- Sufficient radius for isolating a cluster with at most `q` terms
of cost at most `h`. Cubic in the number of terms and linear in the cost. -/
def radius (S : Marks K) (q h : ℝ) : ℝ := (q + 1) * spread S q h

theorem radius_eq (S : Marks K) (q h : ℝ) :
    radius S q h = (q + 1) * ((Fintype.card S + 1 : ℝ) * (((q + 1) * q + 5) * h)) := by
  unfold radius spread loss
  ring

private theorem close_of_le {x y : S → ℝ} (hx : ∑ v, x v = 0) (hy : ∑ v, y v = 0)
    (hq : 0 ≤ q) (hh : 0 < h) (hle : ∀ v, x v - y v ≤ loss q h + 2 * h) :
    ‖x - y‖ ≤ spread S q h := by
  let A := loss q h + 2 * h
  have ha : 0 ≤ A := by unfold A loss; positivity
  have hc : 0 ≤ (Fintype.card S : ℝ) * A := by positivity
  rw [pi_norm_le_iff_of_nonneg (by unfold spread loss; positivity)]
  intro v
  have hs := Finset.single_le_sum (f := fun w => A - (x w - y w))
    (fun w _ => sub_nonneg.mpr (hle w)) (Finset.mem_univ v)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Finset.sum_sub_distrib, hx, hy] at hs
  rw [Real.norm_eq_abs, Pi.sub_apply, abs_le]
  change -((Fintype.card S + 1 : ℝ) * A) ≤ _ ∧ _ ≤ (Fintype.card S + 1 : ℝ) * A
  constructor <;> linarith only [hs, ha, hc, show x v - y v ≤ A from hle v]

/-- One of the first `card d + 1` annuli is empty. -/
private theorem empty_annulus (f : d → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ Fintype.card d * a ∧ ∀ i, f i ≤ r + a → f i ≤ r := by
  by_contra! h
  have hit (k : Fin (Fintype.card d + 1)) :
      ∃ i, f i ≤ k.val * a + a ∧ (k.val : ℝ) * a < f i :=
    h (k.val * a) (by positivity)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ k.isLt) ha)
  choose g hg using hit
  have hi {k l} (hkl : k < l) : g k ≠ g l := by
    intro he
    have h' : (k.val : ℝ) + 1 ≤ l.val := by exact_mod_cast (show k.val + 1 ≤ l.val from hkl)
    have h'' := mul_le_mul_of_nonneg_right h' ha
    have h₁ := (hg k).1
    rw [he] at h₁
    linarith only [h'', h₁, (hg l).2]
  have hinj : Function.Injective g := fun k l he =>
    le_antisymm (le_of_not_gt fun h => hi h he.symm) (le_of_not_gt fun h => hi h he)
  simpa using Fintype.card_le_of_injective g hinj

/-- A ball containing all terms at its centre, and closed under moving
a distance of at most `spread` within the finite family. -/
private theorem cluster (z : d → Term S s) (p : S → ℝ)
    (hh : 0 < h) (hq : Fintype.card d ≤ q) :
    ∃ A : Finset d, (∀ i, (z i).w = p → i ∈ A) ∧
      (∀ i ∈ A, ‖(z i).w - p‖ ≤ radius S q h) ∧
      ∀ i j, ‖(z i).w - (z j).w‖ ≤ spread S q h → (i ∈ A ↔ j ∈ A) := by
  have hq' := (Nat.cast_nonneg (α := ℝ) (Fintype.card d)).trans hq
  have hsp : 0 ≤ spread S q h := by unfold spread loss; positivity
  obtain ⟨r, hr, hle, hgap⟩ := empty_annulus (fun i => ‖(z i).w - p‖) hsp
  refine ⟨Finset.univ.filter (fun i => ‖(z i).w - p‖ ≤ r), ?_, ?_, ?_⟩
  · intro i he
    simp [he, hr]
  · intro i hi
    exact (Finset.mem_filter.mp hi).2.trans <| hle.trans
      (mul_le_mul_of_nonneg_right (show (Fintype.card d : ℝ) ≤ q + 1 by linarith only [hq]) hsp)
  · have aux (i j : d) (hij : ‖(z i).w - (z j).w‖ ≤ spread S q h)
        (hj : ‖(z j).w - p‖ ≤ r) : ‖(z i).w - p‖ ≤ r :=
      hgap i ((norm_sub_le_norm_sub_add_norm_sub _ (z j).w _).trans
        ((add_le_add hij hj).trans_eq (add_comm _ _)))
    intro i j hij
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨aux j i (by rwa [norm_sub_rev]), aux i j hij⟩

private theorem recombine {e : Type} [Fintype e] (σ : K →+* ℂ) (b : d → ℂ)
    (j : e → d) (a : d → e → K) (x : d → K) (he : ∀ i, ∑ k, a i k * x (j k) = x i)
    (A : Finset d) (hA : ∀ i k, a i k ≠ 0 → (j k ∈ A ↔ i ∈ A)) :
    ∑ i ∈ A, b i * σ (x i) =
      ∑ k, (if j k ∈ A then ∑ i, b i * σ (a i k) else 0) * σ (x (j k)) := by
  calc
    _ = ∑ i ∈ A, ∑ k, b i * σ (a i k) * σ (x (j k)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_lhs => rw [← he i]
      simp_rw [map_sum, map_mul, Finset.mul_sum, mul_assoc]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : j k ∈ A
      · rw [ite_eq_left hk, Finset.sum_mul]
        apply Finset.sum_subset (Finset.subset_univ A)
        intro i _ h
        have ha : a i k = 0 := by_contra fun hn => h ((hA i k hn).mp hk)
        simp [ha]
      · rw [ite_eq_right hk, zero_mul]
        refine Finset.sum_eq_zero fun i hi => ?_
        have ha : a i k = 0 := by_contra fun hn => hk ((hA i k hn).mpr hi)
        simp [ha]

private theorem loss_le_radius (S : Marks K) (hq : 0 ≤ q) (hh : 0 < h) :
    loss q h ≤ radius S q h := by
  have hl : 0 ≤ loss q h := by unfold loss; positivity
  calc
    loss q h ≤ loss q h + 2 * h := by linarith
    _ ≤ spread S q h := le_mul_of_one_le_left (by positivity) (by simp)
    _ ≤ radius S q h :=
      le_mul_of_one_le_left (by unfold spread; positivity) (by linarith)

/-- A sum exponentially small at `σ` contains an exactly vanishing
subsum around `p`. The bound on the width of the cluster is independent
of both the height of the bases and the size of the fixed coefficients. -/
theorem separation (σ : K →+* ℂ) (hz : ∀ i, Term.Cost h (z i)) (hh : 0 < h)
    (hq : Fintype.card d ≤ q) (p : S → ℝ)
    (hsmall : ∀ᶠ n in s.along, 0 < ‖∑ i, (z i).value σ n‖ →
      (evaluation S σ).val.weight * log ‖∑ i, (z i).value σ n‖ <
        (p (evaluation S σ) - 2 * radius S q h) * s.t n) :
    ∃ A : Finset d, (∀ i, (z i).w = p → i ∈ A) ∧
      (∀ i ∈ A, ‖(z i).w - p‖ ≤ radius S q h) ∧
      ∀ᶠ n in s.along, ∑ i ∈ A, (z i).value σ n = 0 := by
  obtain ⟨A, hinc, hnear, hstable⟩ := cluster z p hh hq
  obtain ⟨e, fe, j, a, hj, hx, he⟩ := coordinates s.sample (fun n i => (z i).x n)
  have heq : Fintype.card e ≤ q := (Nat.cast_le.mpr (Fintype.card_le_of_injective j hj)).trans hq
  have hq' := (Nat.cast_nonneg (α := ℝ) (Fintype.card d)).trans hq
  have hA (i : d) (k : e) (h : a i k ≠ 0) : j k ∈ A ↔ i ∈ A := by
    refine hstable _ _ (close_of_le (z (j k)).balanced (z i).balanced hq' hh ?_)
    exact coordinate_le (z := fun l => z (j l)) (fun l => hz _) hh hx heq (hz i)
      (a := a i) (he.mono fun _ hn => hn i) h
  let c : e → ℂ := fun k => ∑ i, (z i).b * σ (a i k)
  have he' : ∀ᶠ n in s.along, ∑ i, (z i).value σ n = ∑ k, c k * σ ((z (j k)).x n) := by
    filter_upwards [he] with n hn
    simpa only [Term.value, c, Finset.mem_univ, ite_true] using
      recombine σ (fun i => (z i).b) j a (fun i => (z i).x n) hn Finset.univ
        (fun _ _ _ => by simp)
  let v := evaluation S σ
  have hc : ∀ k, c k ∈ coeffFieldAt PeriodComplex v.val.base := by
    intro k
    refine sum_mem fun i _ => mul_mem (z i).mem ?_
    exact mem_coeffField (b := none) σ _
  have hzero (k : e) (hk : j k ∈ A) : c k = 0 := by
    by_contra hne
    have hl := local_lower (z := fun l => z (j l)) (fun _ => hz _) hh hx heq
      v σ (fun _ => rfl) c hc k hne
    obtain ⟨n, ht, hn, hsm, he''⟩ := (s.positive.and (hl.and (hsmall.and he'))).exists
    rw [he''] at hsm
    have hlt := (mul_lt_mul_iff_left₀ ht).mp (hn.2.trans_lt (hsm hn.1))
    have hb := (norm_le_pi_norm ((z (j k)).w - p) v).trans (hnear _ hk)
    rw [Real.norm_eq_abs, Pi.sub_apply] at hb
    change (z (j k)).w v - loss q h < p v - 2 * radius S q h at hlt
    linarith only [hlt, (abs_le.mp hb).1, loss_le_radius S hq' hh]
  refine ⟨A, hinc, hnear, ?_⟩
  filter_upwards [he] with n hn
  change ∑ i ∈ A, (z i).b * σ ((z i).x n) = 0
  rw [recombine σ (fun i => (z i).b) j a (fun i => (z i).x n) hn A hA]
  refine Finset.sum_eq_zero fun k _ => ?_
  change (if j k ∈ A then c k else 0) * _ = 0
  split
  · rename_i hk
    rw [hzero k hk, zero_mul]
  · rw [zero_mul]

end TruthMines.LacunarySeries
