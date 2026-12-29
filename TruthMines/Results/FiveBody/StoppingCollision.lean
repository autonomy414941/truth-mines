module

public import TruthMines.Results.FiveBody.PairHistory

/-!
# Stopping Guards, Tracking, and Payment Parameters

Guard/trigger/stopping conditions, exterior forces, binary/triple stops, grouping/pairing/excursion/tracking/displacement, work selection, parameters, and payment.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

/-!
## Kinetic energy before a stopping event

Small pairs form a matching. Assign to each ordered edge its potential
energy and, for a matched edge, the kinetic energies of its endpoints.
A uniform lower bound for each share gives upper bounds for every
unmatched speed and every matched center speed, even at the stop.
-/

section

variable {ι : Type*} {m : ι → ℝ} (hm : ∀ i, 0 < m i)

def massesAt (i j : ι) : PairMass := ⟨m i,m j,hm i,hm j⟩

def binding (q u : Config ι) (i j : ι) :=
  (massesAt hm i j).energy (q j - q i) (u j - u i)

def diameter (q : Config ι) (i j k : ι) :=
  max (max ‖q j-q i‖ ‖q k-q i‖) ‖q k-q j‖

variable [Fintype ι]

structure Guard (d B : ℝ) (q u : Config ι) : Prop where
  positive : 0 < d
  nonneg : 0 ≤ B
  mass : ∀ i j, m i*m j ≤ B*d
  free : Function.Injective q
  upper : totalEnergy m q u ≤ B
  lower : ∀ i j, i ≠ j → -B ≤ binding hm q u i j
  spread : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → 100*d ≤ diameter q i j k

def allowance (ι : Type*) [Fintype ι] (B : ℝ) : ℝ := (2+(Fintype.card ι : ℝ)^2)*B

namespace Guard
variable {hm} {d B : ℝ} {q u : Config ι} {i j k : ι}

lemma unique (h : Guard hm d B q u) (hij : i ≠ j) (hik : i ≠ k)
    (hj : ‖q j-q i‖ ≤ 42*d) (hk : ‖q k-q i‖ ≤ 42*d) : j = k := by
  by_contra hn
  have he := h.spread i j k hij hik hn
  have hd := h.positive
  have hkj := norm_sub_le_norm_sub_add_norm_sub (q k) (q i) (q j)
  rw [norm_sub_rev (q i) (q j)] at hkj
  simp only [diameter,le_max_iff] at he
  rcases he with (he|he)|he <;> linarith

def near (q : Config ι) (r : ℝ) (i j : ι) : Prop := i ≠ j ∧ ‖q j-q i‖ < r

omit [Fintype ι] in
lemma near_swap (q : Config ι) (r : ℝ) (i j : ι) : near q r i j ↔ near q r j i := by
  unfold near
  rw [ne_comm,norm_sub_rev]

open Classical in
def credit (m : ι → ℝ) (q u : Config ι) (r : ℝ) (i j : ι) :=
  if near q r i j then (m i/2)*‖u i‖^2 else 0

def single (m : ι → ℝ) (q u : Config ι) (r : ℝ) (i : ι) :=
  (m i/2)*‖u i‖^2 - ∑ j, credit m q u r i j

def share (m : ι → ℝ) (q u : Config ι) (r : ℝ) (i j : ι) :=
  credit m q u r i j + credit m q u r j i + m i*m j*newton (q j-q i)

variable {r : ℝ}

lemma singleton (hi : ∀ j, i ≠ j → r ≤ ‖q j-q i‖) :
    single m q u r i = (m i/2)*‖u i‖^2 := by
  have h : ∀ j, ¬near q r i j := fun j hj => (hi j hj.1).not_gt hj.2
  simp [single,credit,h]

lemma single_nonneg (h : Guard hm d B q u) (hr : r ≤ 42*d) (i : ι) :
    0 ≤ single m q u r i := by
  by_cases hs : ∀ j, i ≠ j → r ≤ ‖q j-q i‖
  · rw [singleton hs]
    exact mul_nonneg (half_pos (hm i)).le (sq_nonneg _)
  push Not at hs
  obtain ⟨j,hij,hj⟩ := hs
  have hn : near q r i j := ⟨hij,hj⟩
  unfold single
  rw [Finset.sum_eq_single j]
  · simp [credit,hn]
  · intro k _ hkj
    have hk : ¬near q r i k :=
      fun hk => hkj (h.unique hk.1 hij (hk.2.le.trans hr) (hj.le.trans hr))
    simp [credit,hk]
  · simp

omit [Fintype ι] in
lemma share_eq (hn : near q r i j) :
    share m q u r i j = (massesAt hm i j).total/2 *
      ‖(massesAt hm i j).center (u i) (u j)‖^2 + binding hm q u i j := by
  have hn' := (near_swap q r i j).mp hn
  have he := (massesAt hm i j).jacobi_norm (u i) (u j)
  simp only [credit,share,ite_eq_left hn,ite_eq_left hn',binding,PairMass.energy]
  simp only [massesAt] at he ⊢
  linarith only [he]

lemma share_lower (h : Guard hm d B q u) (hr : d ≤ r) (i j : ι) :
    -B ≤ share m q u r i j := by
  by_cases hn : near q r i j
  · rw [share_eq (hm := hm) hn]
    exact (h.lower i j hn.1).trans (le_add_of_nonneg_left
      (mul_nonneg (half_pos (massesAt hm i j).total_pos).le (sq_nonneg _)))
  have hn' := mt (near_swap q r j i).mp hn
  simp only [share,credit,ite_eq_right hn,ite_eq_right hn',zero_add,newton]
  by_cases hij : i = j
  · subst j
    simpa using h.nonneg
  have he : d ≤ ‖q j-q i‖ := hr.trans (le_of_not_gt fun h' => hn ⟨hij,h'⟩)
  rw [mul_neg,neg_le_neg_iff,← mul_div_assoc,mul_one,div_le_iff₀ (h.positive.trans_le he)]
  exact (h.mass i j).trans (mul_le_mul_of_nonneg_left he h.nonneg)

end Guard

end

/-!
## First contact with any of finitely many barriers
-/

section

lemma first_contact {α : Type*} [Finite α] (f : α → ℝ → ℝ) {T : ℝ}
    (hc : ∀ i, ContinuousOn (f i) (Icc 0 T)) (h₀ : ∀ i, 0 < f i 0)
    (hh : ∃ t ∈ Icc 0 T, ∃ i, f i t ≤ 0) :
    ∃ b ∈ Ioc 0 T, (∀ t ∈ Icc 0 b, ∀ i, 0 ≤ f i t) ∧ ∃ i, f i b = 0 := by
  let K := ⋃ i, {t | t ∈ Icc 0 T ∧ f i t ≤ 0}
  have hm : ∀ t, t ∈ K ↔ t ∈ Icc 0 T ∧ ∃ i, f i t ≤ 0 := by
    intro t
    simp [K,exists_and_left]
  have hk : IsCompact K :=
    isCompact_Icc.of_isClosed_subset
      (isClosed_iUnion_of_finite fun i => isClosed_Icc.isClosed_le (hc i) continuousOn_const)
      fun t ht => ((hm t).mp ht).1
  obtain ⟨t,ht,he⟩ := hh
  obtain ⟨b,hb⟩ := hk.exists_isLeast ⟨t,(hm t).mpr ⟨ht,he⟩⟩
  obtain ⟨hbt,i,hi⟩ := (hm b).mp hb.1
  have hp := hbt.1.lt_of_ne (by rintro rfl; exact (h₀ i).not_ge hi)
  have hn : ∀ t ∈ Icc 0 b, ∀ j, 0 ≤ f j t := by
    intro s hs j
    have hz : Ico 0 b ⊆ {r | r ∈ Icc 0 T ∧ 0 ≤ f j r} := by
      intro r hr
      have hr' : r ∈ Icc 0 T := ⟨hr.1,hr.2.le.trans hbt.2⟩
      exact ⟨hr',le_of_not_gt fun h =>
        hr.2.not_ge (hb.2 ((hm r).mpr ⟨hr',j,h.le⟩))⟩
    have hcl := closure_minimal hz (isClosed_Icc.isClosed_le continuousOn_const (hc j))
    rw [closure_Ico hp.ne] at hcl
    exact (hcl hs).2
  exact ⟨b,⟨hp,hbt.2⟩,hn,i,hi.antisymm (hn b (right_mem_Icc.mpr hp.le) i)⟩

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {hm : ∀ i, 0 < m i}
    {q u : ℝ → Config ι} {I : Set ℝ}

namespace Regular

lemma position_cont (h : Regular m q u I) (i : ι) : ContinuousOn (fun t => q t i) I :=
  fun t ht => (hasDerivAt_pi.mp (h.position t ht) i).continuousAt.continuousWithinAt

lemma velocity_cont (h : Regular m q u I) (i : ι) : ContinuousOn (fun t => u t i) I :=
  fun t ht => (hasDerivAt_pi.mp (h.velocity t ht) i).continuousAt.continuousWithinAt

lemma binding_cont (h : Regular m q u I) {i j : ι} (hij : i ≠ j) :
    ContinuousOn (fun t => binding hm (q t) (u t) i j) I := by
  have hn (t) (ht : t ∈ I) : ‖q t j-q t i‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr ((h.free t ht).ne hij.symm))
  exact (continuousOn_const.mul (((h.velocity_cont j).sub (h.velocity_cont i)).norm.pow 2)).add
    (continuousOn_const.mul (continuousOn_const.div
      ((h.position_cont j).sub (h.position_cont i)).norm hn).neg)

lemma diameter_cont (h : Regular m q u I) (i j k : ι) :
    ContinuousOn (fun t => diameter (q t) i j k) I :=
  (((h.position_cont j).sub (h.position_cont i)).norm.sup
    ((h.position_cont k).sub (h.position_cont i)).norm).sup
      ((h.position_cont k).sub (h.position_cont j)).norm

end Regular

end

/-!
## Stopping at a triple or binary energy threshold
-/

section

def Threshold (ι : Type*) :=
  {p : ι × ι // p.1 ≠ p.2} ⊕
  {p : ι × ι × ι // p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2}

instance {ι : Type*} [Finite ι] : Finite (Threshold ι) := by
  unfold Threshold
  infer_instance

def gap {ι : Type*} {m : ι → ℝ} (hm : ∀ i, 0 < m i) (A v : ℝ)
    (q u : Config ι) : Threshold ι → ℝ
  | .inl p => binding hm q u p.1.1 p.1.2 + v^2
  | .inr p => diameter q p.1.1 p.1.2.1 p.1.2.2 - 2*A/v^2

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {hm : ∀ i, 0 < m i}
    {q u : ℝ → Config ι} {T A v d B : ℝ}

def Safe (hm : ∀ i, 0 < m i) (A v : ℝ) (x y : Config ι) : Prop :=
  ∀ p, 0 ≤ gap hm A v x y p

namespace Safe

omit [Fintype ι] in
lemma lower {x y : Config ι} (h : Safe hm A v x y) {i j : ι} (hij : i ≠ j) :
    -(v^2) ≤ binding hm x y i j :=
  neg_le_iff_add_nonneg.mpr (h (.inl ⟨(i,j),hij⟩))

omit [Fintype ι] in
lemma spread {x y : Config ι} (h : Safe hm A v x y) {i j k : ι}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : 2*A/v^2 ≤ diameter x i j k :=
  sub_nonneg.mp (h (.inr ⟨(i,j,k),hij,hik,hjk⟩))

lemma guard {x y : Config ι} (h : Safe hm A v x y) (hd : 0 < d)
    (hs : 100*d ≤ 2*A/v^2) (hb : v^2 ≤ B) (hmass : ∀ i j, m i*m j ≤ B*d)
    (he : totalEnergy m x y ≤ B) : Function.Injective x → Guard hm d B x y :=
  fun hf => ⟨hd,(sq_nonneg _).trans hb,hmass,hf,he,
    fun _ _ hij => (neg_le_neg hb).trans (h.lower hij),
    fun _ _ _ hij hik hjk => hs.trans (h.spread hij hik hjk)⟩

end Safe

namespace Regular

lemma gap_cont (h : Regular m q u (Icc 0 T)) (p : Threshold ι) :
    ContinuousOn (fun t => gap hm A v (q t) (u t) p) (Icc 0 T) := by
  cases p with
  | inl p => exact (h.binding_cont p.2).add continuousOn_const
  | inr p => exact (h.diameter_cont _ _ _).sub continuousOn_const

theorem stopping (h : Regular m q u (Icc 0 T))
    (h₀ : ∀ p, 0 < gap hm A v (q 0) (u 0) p)
    (hh : ∃ t ∈ Icc 0 T, ∃ p, gap hm A v (q t) (u t) p ≤ 0) :
    ∃ b ∈ Ioc 0 T, (∀ t ∈ Icc 0 b, Safe hm A v (q t) (u t)) ∧
      ((∃ i j, i ≠ j ∧ binding hm (q b) (u b) i j = -(v^2)) ∨
       (∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ diameter (q b) i j k = 2*A/v^2)) := by
  obtain ⟨b,hb,hs,p,he⟩ := first_contact
    (fun p t => gap hm A v (q t) (u t) p) (h.gap_cont) h₀ hh
  refine ⟨b,hb,hs,?_⟩
  cases p with
  | inl p => exact Or.inl ⟨_,_,p.2,eq_neg_of_add_eq_zero_left he⟩
  | inr p => exact Or.inr ⟨_,_,_,p.2.1,p.2.2.1,p.2.2.2,sub_eq_zero.mp he⟩

end Regular

end

/-!
## Exterior forces at a hard pair before the triple stop
-/

section

abbrev Others {ι : Type*} (i j : ι) := {k : ι // i ≠ k ∧ j ≠ k}

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {hm : ∀ i, 0 < m i}
    {q u : ℝ → Config ι} {T A v d B : ℝ}

variable {i j : ι}

omit [Fintype ι] in
lemma PairMass.center_dist (p : PairMass) (x y z : Space) :
    ‖z-x‖ ≤ ‖z-p.center x y‖ + ‖y-x‖ ∧ ‖z-y‖ ≤ ‖z-p.center x y‖ + ‖y-x‖ := by
  constructor
  · rw [← p.particle_one x y z]
    exact (norm_add_le _ _).trans (add_le_add_right (p.left_norm _) _)
  · rw [← p.particle_two x y z]
    exact (norm_add_le _ _).trans (add_le_add_right (p.right_norm _) _)

omit [Fintype ι] in
lemma Safe.exterior {x y : Config ι} (h : Safe hm A v x y) (hv : 0 < v) (hij : i ≠ j)
    (ha : (massesAt hm i j).hardRadius ≤ A/2) (he : binding hm x y i j ≤ -(v^2/2))
    (k : Others i j) :
    A/v^2 ≤ ‖x k - (massesAt hm i j).center (x i) (x j)‖ := by
  let p := massesAt hm i j
  have hp := p.hardRadius_pos
  have hx := (p.hard_bound hv he).trans (div_le_div_of_nonneg_right ha (sq_nonneg _))
  have hs := h.spread hij k.2.1 k.2.2
  obtain ⟨hl,hr⟩ := p.center_dist (x i) (x j) (x k)
  have hA : 0 < A := by linarith
  have hv' : 0 < A/v^2 := by positivity
  rw [div_right_comm] at hx
  rw [mul_div_assoc] at hs
  simp only [diameter,le_max_iff] at hs
  change _ ≤ ‖x k - p.center (x i) (x j)‖
  rcases hs with (hs|hs)|hs <;> linarith

variable [DecidableEq ι]

lemma others_sum {E : Type*} [AddCommMonoid E] (hij : i ≠ j) (f : ι → E) :
    (∑ k, f k) = f i + (f j + ∑ k : Others i j, f k) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),← Finset.add_sum_erase _ _
    (show j ∈ Finset.univ.erase i from Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ _⟩)]
  congr 2
  refine Finset.sum_subtype _ ?_ _
  intro k
  simp only [Finset.mem_erase,Finset.mem_univ,and_true]
  tauto

lemma force_first (hij : i ≠ j) (m : ι → ℝ) (x : Config ι) :
    force m x i = m j • grav (x j-x i) +
      field (fun k : Others i j => m k) (fun k => x k) (x i) := by
  unfold force field
  rw [others_sum hij,sub_self,grav_zero,smul_zero,zero_add]

lemma force_second (hij : i ≠ j) (m : ι → ℝ) (x : Config ι) :
    force m x j = m i • grav (x i-x j) +
      field (fun k : Others i j => m k) (fun k => x k) (x j) := by
  unfold force field
  rw [others_sum hij,sub_self,grav_zero,smul_zero,zero_add]

end

/-!
## A binary stop forces a definite amount of work

No separation from the other particles is assumed in the conclusion's
hypotheses beyond the triple stopping rule.
-/

section

lemma last_descent {T L : ℝ} {S : ℝ → ℝ} (hT : 0 ≤ T) (hs : ContinuousOn S (Icc 0 T))
    (ha : L ≤ S 0) (hb : S T ≤ L) :
    ∃ c ∈ Icc 0 T, S c = L ∧ ∀ t ∈ Icc c T, S t ≤ L := by
  let s := {t | t ∈ Icc 0 T ∧ S t = L}
  have hc : IsCompact s := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_eq hs continuousOn_const) fun _ h => h.1
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hT hs (show L ∈ Icc _ _ from ⟨hb,ha⟩)
  obtain ⟨c,hh⟩ := hc.exists_isGreatest ⟨t,ht,he⟩
  refine ⟨c,hh.1.1,hh.1.2,?_⟩
  intro u hu
  by_contra! h
  have hsub : Icc u T ⊆ Icc 0 T := Icc_subset_Icc_left (hh.1.1.1.trans hu.1)
  obtain ⟨r,hr,hr'⟩ := intermediate_value_Icc' hu.2 (hs.mono hsub)
    (show L ∈ Icc _ _ from ⟨hb,h.le⟩)
  have heq : r = u := le_antisymm ((hh.2 ⟨hsub hr,hr'⟩).trans hu.1) hr.1
  exact h.ne' (heq ▸ hr')

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {hm : ∀ i, 0 < m i}
    {q u : ℝ → Config ι} {T A v d B : ℝ}

variable [DecidableEq ι] {i j : ι}

def relativeToPair (hm : ∀ i, 0 < m i) (i j : ι) (x : Config ι) (k : Others i j) :=
  x k - (massesAt hm i j).center (x i) (x j)

def effort (hm : ∀ i, 0 < m i) (i j : ι) (x y : Config ι) :=
  work (fun k : Others i j => m k) (relativeToPair hm i j x) (relativeToPair hm i j y)

def LargeTriple (hm : ∀ i, 0 < m i) (A : ℝ) (i j : ι) :=
  let p := massesAt hm i j
  0 < A ∧ p.hardRadius ≤ A/2 ∧
    (∑ k : Others i j, m k) * (p.total * (3 * p.hardRadius^2 / A^3)) ≤ 1/8

lemma eventually_large_triple (hm : ∀ i, 0 < m i) :
    ∀ᶠ A : ℝ in atTop, ∀ i j, LargeTriple hm A i j :=
  eventually_all.mpr fun i => eventually_all.mpr fun j =>
    (massesAt hm i j).eventually_large (fun k : Others i j => m k)

theorem Regular.binary_stop (h : Regular m q u (Icc 0 T)) (hT : 0 ≤ T) (hv : 0 < v)
    (hij : i ≠ j) (ha : LargeTriple hm A i j)
    (hs : ∀ t ∈ Icc 0 T, Safe hm A v (q t) (u t))
    (h₀ : -(v^2/2) ≤ binding hm (q 0) (u 0) i j)
    (he : binding hm (q T) (u T) i j = -(v^2)) :
    ∃ a ∈ Icc 0 T, (∀ t ∈ Icc a T, binding hm (q t) (u t) i j ≤ -(v^2/2)) ∧
      v^6 ≤ (152 * (massesAt hm i j).total * (massesAt hm i j).hardRadius^2) *
        ∫ t in a..T, effort hm i j (q t) (u t) := by
  obtain ⟨a,hat,h₁,hb⟩ := last_descent hT (h.binding_cont hij) h₀
    (by linarith only [he,sq_nonneg v])
  refine ⟨a,hat,hb,?_⟩
  have hsub : Icc a T ⊆ Icc 0 T := Icc_subset_Icc_left hat.1
  have hu := h.mono hsub
  refine (massesAt hm i j).particle_crossing (fun k : Others i j => m k) (fun k => (hm k).le)
    hv ha.1 ha.2.1 ha.2.2 hat.2 (q₁ := fun t => q t i) (q₂ := fun t => q t j)
    (z₁ := fun t => u t i) (z₂ := fun t => u t j) (Q := fun t k => q t k)
    (U := fun t k => u t k) (fun t ht => hu.moves ht i) (fun t ht => hu.moves ht j) ?_ ?_
    (fun t ht k => hu.moves ht k) (fun k => hu.velocity_cont k)
    (fun t ht => (hu.free t ht).ne hij.symm)
    (fun t ht => (hs t (hsub ht)).exterior hv hij ha.2.1 (hb t ht)) hb h₁ he
  · intro t ht
    have hz := hasDerivAt_pi.mp (hu.velocity t ht) i
    rw [force_first hij] at hz
    exact hz
  · intro t ht
    have hz := hasDerivAt_pi.mp (hu.velocity t ht) j
    rw [force_second hij] at hz
    exact hz

end

/-!
## Grouping the tight pairs at different radii
-/

section

namespace Guard

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {hm : ∀ i, 0 < m i}
    {d B : ℝ} {q u : Config ι} {i j : ι}

lemma account (m : ι → ℝ) (q u : Config ι) (r B : ℝ) :
    2*(∑ i, single m q u r i) + (∑ i, ∑ j, (share m q u r i j + B)) =
      2*totalEnergy m q u + (Fintype.card ι : ℝ)^2*B := by
  have he : (∑ i, ∑ j, credit m q u r j i) = ∑ j, ∑ i, credit m q u r j i := Finset.sum_comm
  simp only [single,share,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,totalEnergy,kinetic,potential,he]
  ring

lemma budget (h : Guard hm d B q u) (r : ℝ) :
    2*(∑ i, single m q u r i) + (∑ i, ∑ j, (share m q u r i j + B)) ≤ allowance ι B := by
  rw [account,allowance]
  linarith only [h.upper]

lemma free_speed (h : Guard hm d B q u) (hi : ∀ j, i ≠ j → d ≤ ‖q j-q i‖) :
    m i * ‖u i‖^2 ≤ allowance ι B := by
  have hu : 0 ≤ ∑ a, ∑ b, (share m q u d a b + B) :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      neg_le_iff_add_nonneg.mp (h.share_lower le_rfl a b)
  have he := Finset.single_le_sum
    (fun a _ => h.single_nonneg (by linarith [h.positive] : d ≤ 42*d) a) (Finset.mem_univ i)
  rw [singleton hi] at he
  linarith only [hu,he,h.budget d]

lemma tight (h : Guard hm d B q u) (hij : i ≠ j) (hne : ‖q j-q i‖ < 42*d) :
    (massesAt hm i j).total/2 * ‖(massesAt hm i j).center (u i) (u j)‖^2 +
      (binding hm q u i j + B) ≤ allowance ι B := by
  have h₀ : d ≤ 42*d := by linarith [h.positive]
  have hu := Finset.sum_nonneg (s := Finset.univ) (fun a _ => h.single_nonneg le_rfl a)
  have hn : ∀ a b, 0 ≤ share m q u (42*d) a b + B := fun a b =>
    neg_le_iff_add_nonneg.mp (h.share_lower h₀ a b)
  have h₁ := Finset.single_le_sum (fun a _ => Finset.sum_nonneg (s := Finset.univ) fun b _ => hn a b)
    (Finset.mem_univ i)
  have h₂ := Finset.single_le_sum (fun b _ => hn i b) (Finset.mem_univ j)
  rw [← add_assoc,← share_eq (r := 42*d) ⟨hij,hne⟩]
  linarith only [h₁,h₂,hu,h.budget (42*d)]

lemma pair_speed (h : Guard hm d B q u) (hij : i ≠ j) (hne : ‖q j-q i‖ < 42*d) :
    (massesAt hm i j).total/2 * ‖(massesAt hm i j).center (u i) (u j)‖^2 ≤ allowance ι B :=
  (le_add_of_nonneg_right (neg_le_iff_add_nonneg.mp (h.lower i j hij))).trans (h.tight hij hne)

lemma pair_energy (h : Guard hm d B q u) (hij : i ≠ j) (hne : ‖q j-q i‖ < 42*d) :
    |binding hm q u i j| ≤ allowance ι B := by
  have hn : B ≤ allowance ι B := by
    unfold allowance
    exact le_mul_of_one_le_left h.nonneg (by linarith [sq_nonneg (Fintype.card ι : ℝ)])
  have he := mul_nonneg (half_pos (massesAt hm i j).total_pos).le
    (sq_nonneg ‖(massesAt hm i j).center (u i) (u j)‖)
  exact abs_le.mpr ⟨(neg_le_neg hn).trans (h.lower i j hij),
    by linarith only [he,h.tight hij hne,h.nonneg]⟩

lemma relative (h : Guard hm d B q u) (hij : i ≠ j) (hne : ‖q j-q i‖ < 42*d) :
    (massesAt hm i j).μ/2 * ‖u j-u i‖^2 * ‖q j-q i‖ ≤
      allowance ι B * (42*d) + m i*m j := by
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr (h.free.ne hij.symm))
  have he := mul_le_mul_of_nonneg_right (abs_le.mp (h.pair_energy hij hne)).2 hp.le
  rw [binding,PairMass.energy,newton,add_mul,mul_assoc _ (-(1/_)),neg_mul,one_div,
    inv_mul_cancel₀ hp.ne',mul_neg,mul_one] at he
  have hn : 0 ≤ allowance ι B := mul_nonneg (by positivity) h.nonneg
  exact (sub_le_iff_le_add.mp he).trans (add_le_add_left (mul_le_mul_of_nonneg_left hne.le hn) _)

end Guard

end

/-!
## Extending a tight binary to the full matching of the five particles
-/

section

def Alone {ι : Type*} (d : ℝ) (q : Config ι) (i : ι) := ∀ j, i ≠ j → d ≤ ‖q j-q i‖

namespace Guard

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {hm : ∀ i, 0 < m i}
    {d B : ℝ} {q u : Config ι} {i j : ι}

lemma others_far (h : Guard hm d B q u) (hij : i ≠ j) (hne : ‖q j-q i‖ ≤ d)
    {k : ι} (hik : i ≠ k) (hjk : j ≠ k) : d ≤ ‖q k-q i‖ ∧ d ≤ ‖q k-q j‖ := by
  have hd := h.positive
  constructor
  · by_contra! h'
    exact hjk (h.unique hij hik (by linarith) (by linarith))
  · by_contra! h'
    rw [norm_sub_rev] at hne
    exact hik (h.unique hij.symm hjk (by linarith) (by linarith))

lemma order (h : Guard hm d B q u) (e : Fin 5 ≃ ι) (hij : i ≠ j) (hne : ‖q j-q i‖ ≤ d) :
    ∃ p : Fin 5 ≃ ι, p 0 = i ∧ p 1 = j ∧ Alone d q (p 2) ∧
      (‖q (p 4)-q (p 3)‖ ≤ d ∨ (Alone d q (p 3) ∧ Alone d q (p 4))) := by
  by_cases hh : ∃ k l, i ≠ k ∧ j ≠ k ∧ i ≠ l ∧ j ≠ l ∧ k ≠ l ∧ ‖q l-q k‖ < d
  · obtain ⟨k,l,hik,hjk,hil,hjl,hkl,ht⟩ := hh
    obtain ⟨p,rfl,rfl,rfl,rfl⟩ := order_disjoint e hij hik hjk hil hjl hkl
    have h₁ := h.others_far hij hne (p.injective.ne (by decide : (0:Fin 5) ≠ 2))
      (p.injective.ne (by decide))
    have h₂ := h.others_far hkl ht.le (p.injective.ne (by decide : (3:Fin 5) ≠ 2))
      (p.injective.ne (by decide))
    refine ⟨p,rfl,rfl,?_,Or.inl ht.le⟩
    intro k hne'
    obtain ⟨a,rfl⟩ := p.surjective k
    rw [norm_sub_rev]
    fin_cases a
    · exact h₁.1
    · exact h₁.2
    · exact (hne' rfl).elim
    · exact h₂.1
    · exact h₂.2
  · have hs (k : ι) (hik : i ≠ k) (hjk : j ≠ k) : Alone d q k := by
      intro l hkl
      by_cases hil : i = l
      · rw [← hil,norm_sub_rev]
        exact (h.others_far hij hne hik hjk).1
      by_cases hjl : j = l
      · rw [← hjl,norm_sub_rev]
        exact (h.others_far hij hne hik hjk).2
      exact le_of_not_gt fun hu => hh ⟨k,l,hik,hjk,hil,hjl,hkl,hu⟩
    obtain ⟨p,rfl,rfl⟩ := order_pair e hij
    exact ⟨p,rfl,rfl,hs _ (p.injective.ne (by decide)) (p.injective.ne (by decide)),
      Or.inr ⟨hs _ (p.injective.ne (by decide)) (p.injective.ne (by decide)),
        hs _ (p.injective.ne (by decide)) (p.injective.ne (by decide))⟩⟩

end Guard

end

/-!
## Displacement through repeated close approaches

While a particle is outside the close set its speed is bounded by U.
Replace the whole interval between the first and last close approach
by motion of the center with the same speed bound.
-/

section

variable {a b d U : ℝ} {x y : ℝ → Space}

lemma open_speed (hab : a ≤ b) (hx : ContinuousOn x (Icc a b))
    (h : ∀ t ∈ Ioo a b, ∃ v, HasDerivAt x v t ∧ ‖v‖ ≤ U) :
    ‖x b-x a‖ ≤ (b-a)*U := by
  have he : ‖x b-x a‖ ≤ ∫ _t in a..b, U := by
    refine norm_sub_le_integral_of_norm_deriv_le_of_le hab hx ?_ (Eventually.of_forall ?_)
      intervalIntegrable_const
    · intro t ht
      obtain ⟨v,hv,_⟩ := h t ht
      exact hv.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨v,hv,he⟩ := h t ht
      rwa [hv.deriv]
  simpa only [intervalIntegral.integral_const,smul_eq_mul] using he

theorem excursion (hab : a ≤ b) (hd : 0 ≤ d) (hx : ContinuousOn x (Icc a b))
    (hy : ∀ t ∈ Icc a b, ∃ v, HasDerivAt y v t ∧ ‖v‖ ≤ U)
    {K : Set ℝ} (hc : IsCompact K) (hk : K ⊆ Icc a b)
    (hclose : ∀ t ∈ K, ‖y t - x t‖ ≤ d)
    (hfar : ∀ t ∈ Ioo a b, t ∉ K → ∃ v, HasDerivAt x v t ∧ ‖v‖ ≤ U) :
    ‖x b-x a‖ ≤ 2*d + (b-a)*U := by
  rcases K.eq_empty_or_nonempty with he|he
  · subst K
    exact (open_speed hab hx (fun t ht => hfar t ht (by simp))).trans
      (le_add_of_nonneg_left (by positivity))
  obtain ⟨s,hs⟩ := hc.exists_isLeast he
  obtain ⟨t,ht⟩ := hc.exists_isGreatest he
  have h₁ := hk hs.1
  have h₂ := hk ht.1
  have h₃ := hs.2 ht.1
  have ha := open_speed h₁.1 (hx.mono (Icc_subset_Icc_right h₁.2)) (U := U)
    fun r hr => hfar r ⟨hr.1,hr.2.trans_le h₁.2⟩ (fun h => hr.2.not_ge (hs.2 h))
  have hb := open_speed h₂.2 (hx.mono (Icc_subset_Icc_left h₂.1)) (U := U)
    fun r hr => hfar r ⟨h₂.1.trans_lt hr.1,hr.2⟩ (fun h => hr.1.not_ge (ht.2 h))
  have hm := change_le_const h₃ (f := y) (C := U) fun r hr =>
    hy r (Icc_subset_Icc h₁.1 h₂.2 hr)
  have he := hclose t ht.1
  rw [norm_sub_rev] at he
  linarith only [norm_sub_le_norm_sub_add_norm_sub (x b) (x t) (x a),
    norm_sub_le_norm_sub_add_norm_sub (x t) (y t) (x a),
    norm_sub_le_norm_sub_add_norm_sub (y t) (y s) (x a),
    norm_sub_le_norm_sub_add_norm_sub (y s) (x s) (x a),ha,hb,hm,he,hclose s hs.1]

end

/-!
## Tracking a fixed partner through a short piece of trajectory
-/

section

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {hm : ∀ i, 0 < m i}
    {d B a b U : ℝ} {q u : ℝ → Config ι}

def SpeedCap (m : ι → ℝ) (B U : ℝ) : Prop :=
  0 ≤ U ∧ ∀ i, 2*allowance ι B ≤ m i * U^2

lemma SpeedCap.single (hc : SpeedCap m B U) {x y : Config ι} (h : Guard hm d B x y)
    (i : ι) (hi : ∀ j, i ≠ j → d ≤ ‖x j-x i‖) : ‖y i‖ ≤ U := by
  apply le_of_sq_le_sq _ hc.1
  apply le_of_mul_le_mul_left _ (hm i)
  have he := h.free_speed hi
  linarith only [he,hc.2 i,mul_nonneg (hm i).le (sq_nonneg ‖y i‖)]

lemma SpeedCap.group (hc : SpeedCap m B U) {x y : Config ι} (h : Guard hm d B x y)
    (i j : ι) (hij : i ≠ j) (hi : ‖x j-x i‖ < 42*d) :
    ‖(massesAt hm i j).center (y i) (y j)‖ ≤ U := by
  apply le_of_sq_le_sq _ hc.1
  apply le_of_mul_le_mul_left _ (massesAt hm i j).total_pos
  have he := h.pair_speed hij hi
  have ht : m i*U^2 ≤ (massesAt hm i j).total*U^2 :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hm j).le) (sq_nonneg _)
  linarith only [he,ht,hc.2 i]

lemma partner_near (hd : 0 < d) (ht : ∀ t ∈ Icc a b, ‖q t-q a‖ ≤ 10*d)
    {i j : ι} {s : ℝ} (hs : s ∈ Icc a b) (h : ‖q s j-q s i‖ ≤ d) :
    ∀ t ∈ Icc a b, ‖q t j-q t i‖ < 42*d := by
  intro t hu
  have he (k : ι) : ‖q t k - q s k‖ ≤ 20*d := by
    have h₁ : ‖q t k - q a k‖ ≤ 10*d := (norm_le_pi_norm _ k).trans (ht t hu)
    have h₂ : ‖q s k - q a k‖ ≤ 10*d := (norm_le_pi_norm _ k).trans (ht s hs)
    rw [norm_sub_rev] at h₂
    linarith only [h₁,h₂,norm_sub_le_norm_sub_add_norm_sub (q t k) (q a k) (q s k)]
  have hi := he i
  rw [norm_sub_rev] at hi
  linarith only [hi,he j,h,hd,norm_sub_le_norm_sub_add_norm_sub (q t j) (q s j) (q t i),
    norm_sub_le_norm_sub_add_norm_sub (q s j) (q s i) (q t i)]

lemma Regular.tracked (h : Regular m q u (Icc a b)) (hab : a ≤ b) (hc : SpeedCap m B U)
    (hg : ∀ t ∈ Icc a b, Guard hm d B (q t) (u t))
    (ht : ∀ t ∈ Icc a b, ‖q t-q a‖ ≤ 10*d) (i : ι) :
    ‖q b i-q a i‖ ≤ 2*d + (b-a)*U := by
  have hd := (hg a (left_mem_Icc.mpr hab)).positive
  have hx (k : ι) : ContinuousOn (fun t => q t k) (Icc a b) :=
    fun t hu => (hasDerivAt_pi.mp (h.position t hu) k).continuousAt.continuousWithinAt
  by_cases hn : ∀ t ∈ Icc a b, ∀ j, i ≠ j → d ≤ ‖q t j-q t i‖
  · have he := change_le_const hab (f := fun t => q t i) (C := U) fun t hu =>
      ⟨_,hasDerivAt_pi.mp (h.position t hu) i,hc.single (hg t hu) i (hn t hu)⟩
    exact he.trans (le_add_of_nonneg_left (by positivity))
  push Not at hn
  obtain ⟨s,hs,j,hij,hn⟩ := hn
  have hp := partner_near hd ht hs hn.le
  let p := massesAt hm i j
  let K := {t | t ∈ Icc a b ∧ ‖q t j-q t i‖ ≤ d}
  apply excursion hab hd.le (hx i) (K := K) (y := fun t => p.center (q t i) (q t j))
  · intro t hu
    exact ⟨_,p.center_deriv (hasDerivAt_pi.mp (h.position t hu) i)
      (hasDerivAt_pi.mp (h.position t hu) j),hc.group (hg t hu) i j hij (hp t hu)⟩
  · exact isCompact_Icc.of_isClosed_subset
      (isClosed_Icc.isClosed_le ((hx j).sub (hx i)).norm continuousOn_const) fun _ hu => hu.1
  · exact fun _ hu => hu.1
  · intro t hu
    rw [PairMass.center,add_sub_cancel_left]
    exact (p.left_norm _).trans hu.2
  · intro t hu hk
    have hu' := Ioo_subset_Icc_self hu
    refine ⟨_,hasDerivAt_pi.mp (h.position t hu') i,hc.single (hg t hu') i ?_⟩
    intro k hik
    by_contra! hne
    obtain rfl := (hg t hu').unique hij hik (hp t hu').le (by linarith)
    exact hk ⟨hu',hne.le⟩

end

/-!
## Displacement bounds independent of the smallest pair separation
-/

section

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {hm : ∀ i, 0 < m i}
    {d B a b U : ℝ} {q u : ℝ → Config ι}

namespace Regular

theorem short_motion (h : Regular m q u (Icc a b)) (hab : a ≤ b) (hc : SpeedCap m B U)
    (hg : ∀ t ∈ Icc a b, Guard hm d B (q t) (u t)) (hs : (b-a)*U ≤ d) :
    ‖q b-q a‖ ≤ 3*d := by
  have ha := left_mem_Icc.mpr hab
  have hd := (hg a ha).positive
  have hstep (t : ℝ) (ht : t ∈ Icc a b) (hu : ∀ s ∈ Icc a t, ‖q s-q a‖ ≤ 10*d) :
      ‖q t-q a‖ ≤ 3*d := by
    have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    apply ((h.mono hsub).tracked ht.1 hc (fun _ hz => hg _ (hsub hz)) hu i).trans
    linarith only [hs,mul_le_mul_of_nonneg_right (sub_le_sub_left ht.2 a) hc.1]
  have hg' : ContinuousOn (fun t => ‖q t-q a‖-10*d) (Icc a b) :=
    ((show ContinuousOn q (Icc a b) from fun t ht =>
      (h.position t ht).continuousAt.continuousWithinAt).sub continuousOn_const).norm.sub
        continuousOn_const
  have he := propagate ordConnected_Icc ha hg' (by simp; positivity) (by
    intro t ht hb
    rw [uIcc_of_le ht.1] at hb
    have hh := hstep t ht fun s hu => sub_nonpos.mp (hb s hu)
    linarith)
  exact hstep b (right_mem_Icc.mpr hab) fun t ht => (sub_neg.mp (he t ht)).le

private lemma iterate_motion (hc : SpeedCap m B U) (n : ℕ)
    (h : Regular m q u (Icc a b)) (hab : a ≤ b)
    (hg : ∀ t ∈ Icc a b, Guard hm d B (q t) (u t)) (hn : (b-a)*U ≤ n*d) :
    ‖q b-q a‖ ≤ 3*(d+(b-a)*U) := by
  induction n generalizing b with
  | zero =>
    simp only [Nat.cast_zero,zero_mul] at hn
    have hd := (hg a (left_mem_Icc.mpr hab)).positive
    exact (h.short_motion hab hc hg (hn.trans hd.le)).trans
      (by linarith [mul_nonneg (sub_nonneg.mpr hab) hc.1])
  | succ n ih =>
    by_cases hs : (b-a)*U ≤ d
    · exact (h.short_motion hab hc hg hs).trans
        (by linarith [mul_nonneg (sub_nonneg.mpr hab) hc.1])
    have hd := (hg a (left_mem_Icc.mpr hab)).positive
    have hp : 0 < U := hc.1.lt_of_ne (by rintro rfl; simp [hd.le] at hs)
    let t := b - d/U
    have hat : a ≤ t := le_sub_iff_add_le'.mpr
      (le_sub_iff_add_le.mp ((div_le_iff₀ hp).mpr (le_of_not_ge hs)))
    have htb : t ≤ b := sub_le_self _ (by positivity)
    have he : (b-t)*U = d := by rw [show b-t = d/U by unfold t; ring,div_mul_cancel₀ _ hp.ne']
    have h₁ : Icc a t ⊆ Icc a b := Icc_subset_Icc_right htb
    have h₂ : Icc t b ⊆ Icc a b := Icc_subset_Icc_left hat
    have h₃ := (h.mono h₂).short_motion htb hc (fun _ ht => hg _ (h₂ ht)) he.le
    rw [Nat.cast_succ] at hn
    have h₄ := ih (h.mono h₁) hat (fun _ ht => hg _ (h₁ ht)) (by linarith only [he,hn])
    linarith only [he,h₃,h₄,norm_sub_le_norm_sub_add_norm_sub (q b) (q t) (q a)]

theorem displacement (h : Regular m q u (Icc a b)) (hab : a ≤ b) (hc : SpeedCap m B U)
    (hg : ∀ t ∈ Icc a b, Guard hm d B (q t) (u t)) :
    ‖q b-q a‖ ≤ 3*(d+(b-a)*U) := by
  have hd := (hg a (left_mem_Icc.mpr hab)).positive
  exact iterate_motion hc _ h hab hg ((div_le_iff₀ hd).mp (Nat.le_ceil ((b-a)*U/d)))

end Regular

end

/-!
## A triple stop implies a full time interval in an enlarged window
-/

section

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {hm : ∀ i, 0 < m i}
    {q u : ℝ → Config ι} {T A v d B : ℝ}

variable {U δ : ℝ} {i j k : ι}

lemma distance_shift {x y : Config ι} (h : ‖x-y‖ ≤ 3*d) (i j : ι) :
    ‖y j-y i‖ ≤ ‖x j-x i‖ + 6*d := by
  have hi : ‖x i-y i‖ ≤ 3*d := (norm_le_pi_norm (x-y) i).trans h
  have hj : ‖x j-y j‖ ≤ 3*d := (norm_le_pi_norm (x-y) j).trans h
  rw [norm_sub_rev] at hj
  linarith only [hi,hj,norm_sub_le_norm_sub_add_norm_sub (y j) (x j) (y i),
    norm_sub_le_norm_sub_add_norm_sub (x j) (x i) (y i)]

lemma diameter_shift {x y : Config ι} (h : ‖x-y‖ ≤ 3*d) (i j k : ι) :
    diameter y i j k ≤ diameter x i j k + 6*d := by
  unfold diameter
  rw [← max_add_add_right,← max_add_add_right]
  exact max_le_max (max_le_max (distance_shift h i j) (distance_shift h i k))
    (distance_shift h j k)

theorem Regular.triple_stop (h : Regular m q u (Icc 0 T)) (hT : 0 ≤ T)
    (hc : SpeedCap m B U) (hg : ∀ t ∈ Icc 0 T, Guard hm d B (q t) (u t))
    (_hδ : 0 < δ) (hu : δ*U ≤ d)
    (h₀ : A + 6*d < diameter (q 0) i j k)
    (he : diameter (q T) i j k ≤ A) :
    δ ≤ T ∧ ∀ t ∈ Icc (T-δ) T, diameter (q t) i j k ≤ A + 6*d := by
  have hshort (t) (ht : t ∈ Icc 0 T) (hs : T-t ≤ δ) : diameter (q t) i j k ≤ A+6*d := by
    have hsub : Icc t T ⊆ Icc 0 T := Icc_subset_Icc_left ht.1
    have hh := (h.mono hsub).short_motion ht.2 hc (fun _ hz => hg _ (hsub hz))
      ((mul_le_mul_of_nonneg_right hs hc.1).trans hu)
    exact (diameter_shift hh i j k).trans (by gcongr)
  have ht : δ ≤ T := le_of_not_gt fun h' => h₀.not_ge
    (hshort 0 (left_mem_Icc.mpr hT) (by linarith))
  exact ⟨ht,fun t h' => hshort t ⟨(sub_nonneg.mpr ht).trans h'.1,h'.2⟩
    (by linarith [h'.1])⟩

end

/-!
## Selection of one third body carrying a definite fraction of the work
-/

section

lemma select_work {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {a b v c : ℝ} (hab : a ≤ b) (hv : 0 < v) (hc : 0 ≤ c)
    {f : ι → ℝ → ℝ} (hf : ∀ i, ContinuousOn (f i) (Icc a b))
    (hp : ∀ i t, 0 ≤ f i t)
    (h : v^6 ≤ c * ∫ t in a..b, ∑ i, w i * f i t) :
    ∃ i, 1 ≤ ENNReal.ofReal (c * ∑ j, w j) *
      ∫⁻ t in Icc a b, ENNReal.ofReal (f i t/v^6) := by
  rw [intervalIntegral.integral_finsetSum (f := fun i t => w i * f i t) (fun i _ =>
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hab]; exact continuousOn_const.mul (hf i)))] at h
  simp only [intervalIntegral.integral_const_mul] at h
  cases isEmpty_or_nonempty ι with
  | inl he =>
    simp only [Finset.univ_eq_empty,Finset.sum_empty,mul_zero] at h
    exact (h.not_gt (by positivity)).elim
  | inr he =>
    let F (i : ι) := ∫ t in a..b, f i t
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ F Finset.univ_nonempty
    have hu : v^6 ≤ c * (∑ j, w j) * F i := by
      rw [mul_assoc,Finset.sum_mul]
      exact h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_left (hi j hj) (hw j)) hc)
    have hw' : 0 ≤ ∑ j, w j := Finset.sum_nonneg fun j _ => hw j
    refine ⟨i,?_⟩
    rw [← ofReal_interval hab ((hf i).div_const _) (fun t _ => div_nonneg (hp i t) (by positivity)),
      intervalIntegral.integral_div,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_one,
      ← mul_div_assoc]
    exact ENNReal.ofReal_le_ofReal (by rw [le_div_iff₀ (by positivity),one_mul]; exact hu)

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {hm : ∀ i, 0 < m i}
    {q u : ℝ → Config ι} {T A v d B : ℝ}

variable [DecidableEq ι] {i j : ι}

def workFactor (hm : ∀ i, 0 < m i) (i j : ι) :=
  let p := massesAt hm i j
  (152 * p.total * p.hardRadius^2) * ∑ k : Others i j, m k

def workTerm (hm : ∀ i, 0 < m i) (i j k : ι) (v : ℝ) (x y : Config ι) :=
  let p := massesAt hm i j
  ‖y k - p.center (y i) (y j)‖ / ‖x k - p.center (x i) (x j)‖^4 / v^6

theorem Regular.binary_charge (h : Regular m q u (Icc 0 T)) (hT : 0 ≤ T) (hv : 0 < v)
    (hij : i ≠ j) (ha : LargeTriple hm A i j)
    (hs : ∀ t ∈ Icc 0 T, Safe hm A v (q t) (u t))
    (h₀ : -(v^2/2) ≤ binding hm (q 0) (u 0) i j)
    (he : binding hm (q T) (u T) i j = -(v^2)) :
    ∃ a ∈ Icc 0 T, (∀ t ∈ Icc a T, binding hm (q t) (u t) i j ≤ -(v^2/2)) ∧
      ∃ k, i ≠ k ∧ j ≠ k ∧ 1 ≤ ENNReal.ofReal (workFactor hm i j) *
        ∫⁻ t in Icc a T, ENNReal.ofReal (workTerm hm i j k v (q t) (u t)) := by
  obtain ⟨a,hat,hb,hw⟩ := h.binary_stop hT hv hij ha hs h₀ he
  let f (k : Others i j) (t : ℝ) :=
    ‖relativeToPair hm i j (u t) k‖ / ‖relativeToPair hm i j (q t) k‖^4
  have hc : ∀ k, ContinuousOn (f k) (Icc a T) := by
    intro k
    have hsub : Icc a T ⊆ Icc 0 T := Icc_subset_Icc_left hat.1
    have hu := h.mono hsub
    have hy (t) (ht : t ∈ Icc a T) : 0 < ‖relativeToPair hm i j (q t) k‖ :=
      (div_pos ha.1 (pow_pos hv 2)).trans_le
        ((hs t (hsub ht)).exterior hv hij ha.2.1 (hb t ht) k)
    unfold f
    apply ContinuousOn.div _ _ (fun t ht => pow_ne_zero 4 (hy t ht).ne')
    · exact ((hu.velocity_cont k).sub ((hu.velocity_cont i).add
        (((hu.velocity_cont j).sub (hu.velocity_cont i)).const_smul (massesAt hm i j).l))).norm
    · exact ((hu.position_cont k).sub ((hu.position_cont i).add
        (((hu.position_cont j).sub (hu.position_cont i)).const_smul (massesAt hm i j).l))).norm.pow 4
  have hp := (massesAt hm i j).total_pos
  obtain ⟨k,hk⟩ := select_work (w := fun k : Others i j => m k) (fun k => (hm k).le)
    hat.2 hv (c := 152 * (massesAt hm i j).total * (massesAt hm i j).hardRadius^2)
      (by positivity) hc (fun k t => by unfold f; positivity) hw
  exact ⟨a,hat,hb,k,k.2.1,k.2.2,hk⟩

end

/-!
## Fixed constants for all stopping scales

The grouping length is v⁻² and the minimum triple diameter is 2A/v².
The short interval has length v⁻²/(C v), with C independent of v.
-/

section

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {hm : ∀ i, 0 < m i}
    {q u : ℝ → Config ι} {T A v d B : ℝ}

variable [DecidableEq ι] {C : ℝ}

structure Parameters (hm : ∀ i, 0 < m i) (A B C : ℝ) : Prop where
  large : ∀ i j, LargeTriple hm A i j
  size : 50 ≤ A
  energy : 1 ≤ B
  mass : ∀ i j, m i*m j ≤ B
  speed : 0 < C
  bound : ∀ i, 2 * allowance ι B ≤ m i * C^2

theorem parameters_exist (hm : ∀ i, 0 < m i) : ∃ A B C, Parameters hm A B C := by
  obtain ⟨A,hA,hA'⟩ := ((eventually_large_triple hm).and (eventually_ge_atTop 50)).exists
  have hb : ∀ᶠ B : ℝ in atTop, ∀ i j, m i*m j ≤ B := eventually_all.mpr fun i =>
    eventually_all.mpr fun j => eventually_ge_atTop _
  obtain ⟨B,hB,hB'⟩ := (hb.and (eventually_ge_atTop 1)).exists
  have hc : ∀ᶠ C : ℝ in atTop, ∀ i, 2*allowance ι B / m i ≤ C :=
    eventually_all.mpr fun _ => eventually_ge_atTop _
  obtain ⟨C,hC,hC'⟩ := (hc.and (eventually_ge_atTop 1)).exists
  refine ⟨A,B,C,hA,hA',hB',hB,by linarith,fun i => ?_⟩
  rw [← div_le_iff₀' (hm i)]
  exact (hC i).trans (by nlinarith)

def duration (C v : ℝ) := (1/v^2)/(C*v)
def enlarged (A v : ℝ) := 2*A/v^2 + 6*(1/v^2)

namespace Parameters
variable (h : Parameters hm A B C)
include h

lemma speed_cap (hv : 0 < v) : SpeedCap m (B*v^2) (C*v) := by
  refine ⟨(mul_pos h.speed hv).le,fun i => ?_⟩
  have he := mul_le_mul_of_nonneg_right (h.bound i) (sq_nonneg v)
  unfold allowance at he ⊢
  linarith only [he]

lemma duration_pos (hv : 0 < v) : 0 < duration C v := by
  have hc := h.speed
  unfold duration
  positivity

lemma times_speed (hv : 0 < v) : duration C v * (C*v) = 1/v^2 :=
  div_mul_cancel₀ _ (mul_pos h.speed hv).ne'

lemma guard (hv : 0 < v) {x y : Config ι} (hs : Safe hm A v x y)
    (hf : Function.Injective x) (he : totalEnergy m x y ≤ B*v^2) :
    Guard hm (1/v^2) (B*v^2) x y := by
  apply hs.guard (by positivity) _ (le_mul_of_one_le_left (sq_nonneg _) h.energy) _ he hf
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith [h.size]) (sq_nonneg _)
  · intro i j
    rw [show B*v^2*(1/v^2) = B by field_simp]
    exact h.mass i j

end Parameters

def Prepared (hm : ∀ i, 0 < m i) (A B v : ℝ) (x y : Config ι) : Prop :=
  totalEnergy m x y ≤ B*v^2 ∧
  (∀ i j, i ≠ j → -(v^2/2) ≤ binding hm x y i j) ∧
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → enlarged A v < diameter x i j k

omit [DecidableEq ι] in
lemma Prepared.start {x y : Config ι} (h : Prepared hm A B v x y) (hv : 0 < v) :
    ∀ p, 0 < gap hm A v x y p := by
  intro p
  cases p with
  | inl p =>
    change 0 < binding hm x y p.val.1 p.val.2 + v^2
    linarith only [h.2.1 _ _ p.property,sq_pos_of_pos hv]
  | inr p =>
    apply sub_pos.mpr
    exact (le_add_of_nonneg_right (by positivity)).trans_lt (h.2.2 _ _ _ p.2.1 p.2.2.1 p.2.2.2)

omit [DecidableEq ι] in
lemma eventually_prepared (hm : ∀ i, 0 < m i) (hB : 1 ≤ B)
    {x : Config ι} (hx : Function.Injective x) (y : Config ι) (A : ℝ) :
    ∀ᶠ v : ℝ in atTop, Prepared hm A B v x y := by
  refine Eventually.and ?_ (Eventually.and ?_ ?_)
  · filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (totalEnergy m x y)]
      with v hv he
    exact he.trans ((show v ≤ v^2 by nlinarith).trans (le_mul_of_one_le_left (sq_nonneg _) hB))
  · refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (-2*binding hm x y i j)]
      with v hv he
    intro _
    nlinarith
  · refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    have hd : 0 < diameter x i j k :=
      (norm_pos_iff.mpr (sub_ne_zero.mpr (hx.ne (Ne.symm hij)))).trans_le
        ((le_max_left _ _).trans (le_max_left _ _))
    filter_upwards [eventually_ge_atTop (1:ℝ),
      eventually_gt_atTop ((2*A+6)/diameter x i j k)] with v hv he
    intro _ _ _
    have hv' : 0 < v := by linarith
    rw [enlarged,← mul_div_assoc,← add_div,div_lt_iff₀ (by positivity),mul_one]
    exact (div_lt_iff₀' hd).mp (he.trans_le (by nlinarith))

end

/-!
## Reduction from hitting a stopping threshold to two occupation tests
-/

section

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {hm : ∀ i, 0 < m i}
    {q u : ℝ → Config ι} {T A v d B : ℝ}

variable [DecidableEq ι] {C : ℝ}

structure Stopped (hm : ∀ i, 0 < m i) (A B v T : ℝ) (q u : ℝ → Config ι) : Prop where
  length : 0 ≤ T
  regular : Regular m q u (Icc 0 T)
  initial : Prepared hm A B v (q 0) (u 0)
  safe : ∀ t ∈ Icc 0 T, Safe hm A v (q t) (u t)

def Payment (hm : ∀ i, 0 < m i) (A C v T : ℝ) (q u : ℝ → Config ι) : Prop :=
  ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    ((∃ a ∈ Icc 0 T, (∀ t ∈ Icc a T, binding hm (q t) (u t) i j ≤ -(v^2/2)) ∧
      1 ≤ ENNReal.ofReal (workFactor hm i j) *
        ∫⁻ t in Icc a T, ENNReal.ofReal (workTerm hm i j k v (q t) (u t))) ∨
    (duration C v ≤ T ∧ ∀ t ∈ Icc (T-duration C v) T, diameter (q t) i j k ≤ enlarged A v))

lemma Stopped.guard (h : Stopped hm A B v T q u) (hp : Parameters hm A B C) (hv : 0 < v) :
    ∀ t ∈ Icc 0 T, Guard hm (1/v^2) (B*v^2) (q t) (u t) :=
  fun t ht => hp.guard hv (h.safe t ht) (h.regular.free t ht)
    ((h.regular.conserve_energy ht).le.trans h.initial.1)

lemma Stopped.positions (h : Stopped hm A B v T q u) (hp : Parameters hm A B C) (hv : 0 < v)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖q t‖ ≤ ‖q 0‖ + 3*(1/v^2+t*(C*v)) := by
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have he := (h.regular.mono hsub).displacement ht.1 (hp.speed_cap hv)
    (fun s hs => h.guard hp hv s (hsub hs))
  rw [sub_zero] at he
  linarith only [he,norm_le_norm_sub_add (q t) (q 0)]

theorem Regular.payment (h : Regular m q u (Icc 0 T)) (hp : Parameters hm A B C) (hv : 0 < v)
    (h₀ : Prepared hm A B v (q 0) (u 0))
    (hh : ∃ t ∈ Icc 0 T, ∃ p, gap hm A v (q t) (u t) p ≤ 0) :
    ∃ b ∈ Ioc 0 T, Stopped hm A B v b q u ∧ Payment hm A C v b q u := by
  obtain ⟨b,hb,hs,he⟩ := h.stopping (h₀.start hv) hh
  have hst : Stopped hm A B v b q u :=
    ⟨hb.1.le,h.mono (Icc_subset_Icc_right hb.2),h₀,hs⟩
  refine ⟨b,hb,hst,?_⟩
  rcases he with ⟨i,j,hij,he⟩ | ⟨i,j,k,hij,hik,hjk,he⟩
  · obtain ⟨a,hat,hu,k,hik,hjk,hw⟩ := hst.regular.binary_charge hb.1.le hv hij
      (hp.large i j) hs (h₀.2.1 i j hij) he
    exact ⟨i,j,k,hij,hik,hjk,Or.inl ⟨a,hat,hu,hw⟩⟩
  · exact ⟨i,j,k,hij,hik,hjk,Or.inr (hst.regular.triple_stop hb.1.le (hp.speed_cap hv)
      (hst.guard hp hv) (hp.duration_pos hv) (hp.times_speed hv).le
      (h₀.2.2 i j k hij hik hjk) he.le)⟩

end

end TruthMines.FiveBody
