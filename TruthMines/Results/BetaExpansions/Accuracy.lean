module

public import TruthMines.Results.BetaExpansions.Prefixes
public import TruthMines.Results.BetaExpansions.Transfer

/-!
# Accurate prefixes at every contracting place

The same block table works at all accuracies. Thus if the archimedean
sum belongs to the field of definition, then at any contracting place
some sufficiently long prefixes approximate that very field element
with arbitrary exponential precision.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)

namespace TruthMines.BetaExpansions

open Core.NumberTheory Arith Cobham Filter Real
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open scoped Classical

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
  {α : K} {f : ℤ → K} {d : ℕ → ℤ} {B : ℕ}

/-- The series has leading weight one. -/
def series (α : K) (f : ℤ → K) (d : ℕ → ℤ) :=
  ∑' i, algebraMap K ℂ (α ^ i * f (d i))

omit [NumberField K] in
theorem geometric (α : K) (f : ℤ → K) (hd : (Set.range d).Finite) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ i, ‖algebraMap K ℂ (α ^ i * f (d i))‖ ≤
      ‖algebraMap K ℂ α‖ ^ i * D := by
  obtain ⟨D,hD,h⟩ := letter_bound hd (fun a => ‖algebraMap K ℂ (f a)‖)
  refine ⟨D,hD,fun i => ?_⟩
  rw [map_mul,map_pow,norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left (h i) (by positivity)

omit [NumberField K] in
theorem summable (hα : ‖algebraMap K ℂ α‖ < 1) (f : ℤ → K) (hd : (Set.range d).Finite) :
    Summable fun i => algebraMap K ℂ (α ^ i * f (d i)) := by
  obtain ⟨D,-,h⟩ := geometric α f hd
  exact Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg _) hα).mul_right D) h

variable [Sampling]

/-- All lengths measured from the cutoff Jn can use the same finite
table of sequences of linear height. -/
def HasPrefixes (α : K) (f : ℤ → K) (d : ℕ → ℤ) (J : ℕ) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (x : A → ℕ → K), (∀ a, Moderate (x a)) ∧
    (∃ a, x a = 1) ∧ ∀ L : ℕ, ∃ p ∈ shiftedBy (powers α) x,
      ∃ (N : ℕ) (i : ℕ → ℕ), ∀ᶠ n in along,
        L*n ≤ i n ∧ i n ≤ N*n ∧ p n = chunk α f d (J*n) (i n)

omit [NumberField K] [Sampling] in
theorem contracting_pow (hα : ‖algebraMap K ℂ α‖ < 1) :
    ∀ k : ℕ, 0 < k → α ^ k ≠ 1 := by
  intro k hk he
  have h := pow_lt_one₀ (norm_nonneg _) hα hk.ne'
  rw [← norm_pow, ← map_pow, he, map_one, norm_one] at h
  exact lt_irrefl _ h

theorem prefixes_of_words (ha : α ≠ 0) (hα : ‖algebraMap K ℂ α‖ < 1)
    (f : ℤ → K) (hd : (Set.range d).Finite)
    (hw : ∀ᶠ n in along, Core.Combinatorics.Words.words d (4*n) ≤ B*n) : HasPrefixes α f d 0 := by
  obtain ⟨A,hA,x,hx,h₁,h⟩ := prefixes ha (contracting_pow hα) f hd hw
  refine ⟨A,hA,x,hx,h₁,fun L => ?_⟩
  obtain ⟨p,hp,i,hi⟩ := h L
  exact ⟨p,hp,L*(B+2),i,by simpa only [zero_mul] using hi⟩

private theorem accurate (hα : ‖algebraMap K ℂ α‖ < 1)
    (hd : (Set.range d).Finite) (hw : HasPrefixes α f d 0) :
    ∃ (A : Type) (_ : Fintype A) (x : A → ℕ → K), (∀ a, Moderate (x a)) ∧
      (∃ a, x a = 1) ∧ ∀ (w : ℝ) (L : ℕ), ∃ p ∈ shiftedBy (powers α) x,
        (embed p - fun _ => series α f d) ∈ growth (-w) ∧
        ∃ (N : ℕ) (i : ℕ → ℕ), ∀ᶠ n in along,
          L*n ≤ i n ∧ i n ≤ N*n ∧ p n = chunk α f d 0 (i n) := by
  obtain ⟨A,hA,x,hx,h₁,h⟩ := hw
  simp only [zero_mul] at h
  obtain ⟨D,hD,hb⟩ := geometric α f hd
  refine ⟨A,hA,x,hx,h₁,fun w L => ?_⟩
  obtain ⟨M,hM⟩ := precision_length (norm_nonneg _) hα hD hb w
  obtain ⟨p,hp,N,i,hi⟩ := h (max L M)
  have hl (k : ℕ) (hk : k ≤ max L M) : ∀ᶠ n in along, k*n ≤ i n :=
    hi.mono fun _ h => (Nat.mul_le_mul_right _ hk).trans h.1
  refine ⟨p,hp,?_,N,i,(hl L (le_max_left ..)).and (hi.mono fun _ h => h.2)⟩
  obtain ⟨c,hc,hc'⟩ := hM i (hl M (le_max_right ..))
  refine ⟨c,hc,?_⟩
  filter_upwards [hi,hc'] with n h hn
  simp only [embed, Pi.sub_apply, h.2.2, chunk, zero_add, map_sum, series]
  exact hn

theorem HasPrefixes.approximable (hα : ‖algebraMap K ℂ α‖ < 1)
    (hd : (Set.range d).Finite) (hw : HasPrefixes α f d 0) :
    Approximable K (series α f d) := by
  obtain ⟨A,hA,x,hx,-,h⟩ := accurate hα hd hw
  refine ⟨A,hA,x,hx,fun w _ => ?_⟩
  obtain ⟨p,hp,hp',-⟩ := h w 0
  exact ⟨p,shiftedBy_le powers_le _ hp,hp'⟩

theorem approximable (ha : α ≠ 0) (hα : ‖algebraMap K ℂ α‖ < 1)
    (f : ℤ → K) (hd : (Set.range d).Finite)
    (hw : ∀ᶠ n in along, Core.Combinatorics.Words.words d (4*n) ≤ B*n) :
    Approximable K (series α f d) :=
  HasPrefixes.approximable hα hd (prefixes_of_words ha hα f hd hw)

theorem HasPrefixes.local_prefix (ha : α ≠ 0) (hα : ‖algebraMap K ℂ α‖ < 1)
    (hd : (Set.range d).Finite) (hw : HasPrefixes α f d 0)
    {Z : K} (hz : series α f d = algebraMap K ℂ Z)
    (v : Place K) (hv : v.abv α < 1) (R : ℝ) (L : ℕ) :
    ∃ (N : ℕ) (i : ℕ → ℕ), ∀ᶠ n in along, L*n ≤ i n ∧ i n ≤ N*n ∧
      v.abv (Z - chunk α f d 0 (i n)) ≤ exp (-(R * n)) := by
  obtain ⟨A,hA,x,hx,h₁,h⟩ := accurate hα hd hw
  obtain ⟨W,-,hW⟩ := transfer ha hα hx h₁ v hv R
  obtain ⟨p,hp,hp',N,i,hi⟩ := h W L
  obtain ⟨a,ha⟩ := h₁
  have hm := mem_shiftedBy x a (powers α).one_mem
  rw [ha, one_mul] at hm
  let V := shiftedBy (powers α) x
  have hc : (fun _ => Z) ∈ V := by
    have e : Z • (1 : ℕ → K) = fun _ => Z := funext fun _ => mul_one _
    rw [← e]
    exact V.smul_mem Z hm
  have hg : embed (p - fun _ => Z) ∈ growth (-W) := by
    rw [hz] at hp'
    unfold embed at hp' ⊢
    simpa only [Pi.sub_def, map_sub] using hp'
  refine ⟨N,i,?_⟩
  filter_upwards [hi,hW _ (V.sub_mem hp hc) hg] with n hn hn'
  refine ⟨hn.1,hn.2.1,?_⟩
  rw [← hn.2.2, ← neg_sub, v.abv.map_neg]
  exact hn'

theorem local_prefix (ha : α ≠ 0) (hα : ‖algebraMap K ℂ α‖ < 1)
    (hd : (Set.range d).Finite) (hw : ∀ᶠ n in along, Core.Combinatorics.Words.words d (4*n) ≤ B*n)
    {Z : K} (hz : series α f d = algebraMap K ℂ Z)
    (v : Place K) (hv : v.abv α < 1) (R : ℝ) (L : ℕ) :
    ∃ (N : ℕ) (i : ℕ → ℕ), ∀ᶠ n in along, L*n ≤ i n ∧ i n ≤ N*n ∧
      v.abv (Z - chunk α f d 0 (i n)) ≤ exp (-(R * n)) :=
  HasPrefixes.local_prefix ha hα hd (prefixes_of_words ha hα f hd hw) hz v hv R L

end TruthMines.BetaExpansions
