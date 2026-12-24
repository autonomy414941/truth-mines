module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TruthMines.Core.Probability.StatMech.SelfAvoidingWalk.HoneycombWalk

/-!
# Smirnov's parafermionic observable on the honeycomb lattice

A walk `γ` with labels `l` starts at the middle of the edge from `walkSource` to `walkOrigin` and
ends at the middle `z` of its last edge, which it enters from the vertex `v`. Its weight is
`x ^ |l| * exp (i π W / 8)`, where `x = 1 / √(2 + √2)` is the critical fugacity and `W` is the
winding of the list of labels in units of `π / 3`. The list has the last edge first, so `W` belongs
to the reversed walk, and `γ` itself turns by `W_γ = -W π / 3`.

The observable of Duminil-Copin and Smirnov is the sum `F(z) = ∑ exp (-i σ W_γ) x ^ |l|` over the
self-avoiding walks `γ` in the domain from the source to `z`, with spin `σ = 5 / 8`. The edges have
length `1` here, so `z - v = exp (i W_γ) / 2`, and the contribution of `γ` to `(z - v) F(z)` is
`exp (3 i W_γ / 8) x ^ |l| / 2`. This is one half of the complex conjugate of the weight of `γ`. The
relations below are therefore the conjugates of the relations in the paper, up to the factor `2`.
They are stated for the individual walks, before the summation over `γ`.

The weights satisfy two relations. The weights of the two walks that extend a walk by one edge add
up to its weight (`sum_weight_cons`), because `2 x cos (π / 8) = 1`. The weights of two walks that
close the same loop in the two directions cancel (`weight_add_weight_reverse`), because their
windings differ by `8`. So in a domain on the right of the source which contains `walkOrigin`, the
weights of the walks which leave the domain have the sum `1`, up to the walks that are still in the
domain (`sum_exitWeight_add_domainWeight`). This is the discrete contour integral of the observable.

Reference: H. Duminil-Copin and S. Smirnov, *The connective constant of the honeycomb lattice equals
√(2+√2)*, Ann. of Math. 175 (2012) 1653–1665, Lemma 1 and Lemma 2.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech.SelfAvoidingWalk

open Real HoneycombVertex Finset

/-! ### Lists of labels of a given length -/

/-- The lists of labels of length `n`. -/
def words : ℕ → Finset (List (Fin 3))
  | 0 => {[]}
  | n + 1 => (univ ×ˢ words n).map
      ⟨fun p ↦ p.1 :: p.2, fun _ _ h ↦ Prod.ext (List.cons.inj h).1 (List.cons.inj h).2⟩

theorem mem_words {n : ℕ} {l : List (Fin 3)} : l ∈ words n ↔ l.length = n := by
  induction n generalizing l with
  | zero => simp [words, List.length_eq_zero_iff]
  | succ n ih =>
    cases l with
    | nil => simp [words]
    | cons i l =>
      simp only [words, mem_map, mem_product, mem_univ, true_and, Prod.exists, ih,
        List.length_cons, Nat.add_right_cancel_iff]
      exact ⟨fun ⟨_, _, h₁, h₂⟩ ↦ (List.cons.inj h₂).2 ▸ h₁, fun h ↦ ⟨i, l, h, rfl⟩⟩

theorem sum_words_succ {M : Type*} [AddCommMonoid M] (n : ℕ) (f : List (Fin 3) → M) :
    ∑ m ∈ words (n + 1), f m = ∑ l ∈ words n, ∑ i, f (i :: l) := by
  rw [words, sum_map, sum_product_right]
  rfl

/-! ### The weight of a walk -/

/-- The critical fugacity `1 / √(2 + √2)`. -/
noncomputable def criticalFugacity : ℝ := (√(2 + √2))⁻¹

theorem criticalFugacity_pos : 0 < criticalFugacity := by
  unfold criticalFugacity; positivity

theorem two_mul_cos_mul_criticalFugacity : 2 * Real.cos (π / 8) * criticalFugacity = 1 := by
  rw [Real.cos_pi_div_eight, criticalFugacity, mul_div_cancel₀ _ two_ne_zero]
  exact mul_inv_cancel₀ (by positivity)

/-- The phase `exp (i π W / 8)` of a walk with winding `W`. -/
noncomputable def phase (W : ℤ) : ℂ := Complex.exp (((W * (π / 8) : ℝ) : ℂ) * Complex.I)

theorem phase_add (V W : ℤ) : phase (V + W) = phase V * phase W := by
  rw [phase, phase, phase, ← Complex.exp_add]
  push_cast
  ring_nf

theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem re_phase (W : ℤ) : (phase W).re = Real.cos (W * (π / 8)) := Complex.exp_ofReal_mul_I_re _

theorem norm_phase (W : ℤ) : ‖phase W‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem phase_neg_add_phase (W : ℤ) :
    phase (-W) + phase W = ((2 * Real.cos (W * (π / 8)) : ℝ) : ℂ) := by
  rw [phase, phase, add_comm]
  push_cast
  rw [Complex.two_cos, neg_mul, neg_mul]

/-- The weight of a walk with labels `l`, which comes to its first vertex along an edge with label
`0`. It is used for walks without backtracking, for which `winding` is the turning. -/
noncomputable def weight (l : List (Fin 3)) : ℂ :=
  (criticalFugacity : ℂ) ^ l.length * phase (winding (l ++ [0]))

theorem norm_weight (l : List (Fin 3)) : ‖weight l‖ = criticalFugacity ^ l.length := by
  rw [weight, norm_mul, norm_phase, mul_one, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos criticalFugacity_pos]

/-- The relation at the last vertex of a walk: the weights of the two walks with one more edge add
up to the weight of the walk. -/
theorem sum_weight_cons (l : List (Fin 3)) (h : (l ++ [0]).IsChain (· ≠ ·)) :
    ∑ i, (if (i :: l ++ [0]).IsChain (· ≠ ·) then weight (i :: l) else 0) = weight l := by
  obtain ⟨j, t, ht⟩ : ∃ j t, l ++ [0] = j :: t := List.exists_cons_of_ne_nil (by simp)
  have h₁ (i : Fin 3) : (if (i :: l ++ [0]).IsChain (· ≠ ·) then weight (i :: l) else 0) =
      if i ≠ j then weight l * (criticalFugacity * phase (labelTurn i j)) else 0 := by
    have h₂ : (i :: l ++ [0]).IsChain (· ≠ ·) ↔ i ≠ j := by
      rw [List.cons_append, ht, List.isChain_cons_cons, ← ht]
      exact and_iff_left h
    rw [if_congr h₂ rfl rfl]
    split_ifs with h₃
    · simp only [weight, List.cons_append, List.length_cons, ht, winding, phase_add]
      ring
    · rfl
  have h₃ : (criticalFugacity : ℂ) * (phase (-1) + phase 1) = 1 := by
    rw [phase_neg_add_phase, ← Complex.ofReal_mul, Int.cast_one, one_mul, mul_comm,
      two_mul_cos_mul_criticalFugacity, Complex.ofReal_one]
  have h₄ : (criticalFugacity : ℂ) * (phase 1 + phase (-1)) = 1 := by rw [add_comm, h₃]
  rw [sum_congr rfl fun i _ ↦ h₁ i, Fin.sum_univ_three]
  fin_cases j <;> simp [labelTurn, ← mul_add, h₃, h₄]

/-! ### Walks in a domain -/

/-- The vertex before the first vertex of the walks. -/
def walkSource : HoneycombVertex := ⟨0, 0, 0, .inl rfl⟩

theorem step_walkSource : step 0 walkSource = walkOrigin := rfl

theorem trail_walkSource (l : List (Fin 3)) :
    trail walkSource (l ++ [0]) = trail walkOrigin l ++ [walkSource] := trail_concat _ _ _

theorem walkEnd_walkSource (l : List (Fin 3)) :
    walkEnd walkSource (l ++ [0]) = walkEnd walkOrigin l := walkEnd_append _ _ _

/-- The walks with labels `l` from `walkOrigin` which are self-avoiding and stay in `D`. -/
def StaysIn (D : Set HoneycombVertex) (l : List (Fin 3)) : Prop :=
  IsSelfAvoiding l ∧ ∀ v ∈ trail walkOrigin l, v ∈ D

variable {D : Set HoneycombVertex}

theorem StaysIn.of_append {l₁ l₂ : List (Fin 3)} (h : StaysIn D (l₁ ++ l₂)) : StaysIn D l₂ :=
  ⟨h.1.of_append.2, fun v hv ↦ h.2 v (trail_subset_append_right _ l₁ l₂ hv)⟩

theorem staysIn_cons {i : Fin 3} {l : List (Fin 3)} : StaysIn D (i :: l) ↔
    StaysIn D l ∧ walkEnd walkOrigin (i :: l) ∈ D ∧
      walkEnd walkOrigin (i :: l) ∉ trail walkOrigin l := by
  simp only [StaysIn, IsSelfAvoiding, trail, List.nodup_cons, List.mem_cons, forall_eq_or_imp,
    walkEnd]
  tauto

/-- All vertices of `D` are on the right of `walkSource`. -/
def IsRightDomain (D : Set HoneycombVertex) : Prop := ∀ v ∈ D, 1 ≤ v.x

theorem IsRightDomain.walkSource_notMem (hD : IsRightDomain D) : walkSource ∉ D := fun h ↦ by
  have := hD _ h
  simp [walkSource] at this

theorem StaysIn.nodup (hD : IsRightDomain D) {l : List (Fin 3)} (h : StaysIn D l) :
    (trail walkSource (l ++ [0])).Nodup := by
  rw [trail_walkSource]
  exact List.nodup_append'.2 ⟨h.1, by simp, by
    simpa using fun h' ↦ hD.walkSource_notMem (h.2 _ h')⟩

theorem StaysIn.isChain (hD : IsRightDomain D) {l : List (Fin 3)} (h : StaysIn D l) :
    (l ++ [0]).IsChain (· ≠ ·) :=
  ((nodup_trail_iff _).1 (h.nodup hD)).isChain_ne

theorem IsRightDomain.planeDot_pos (hD : IsRightDomain D) {v : HoneycombVertex} (hv : v ∈ D) :
    0 < planeDot ((step 0 walkSource).toPlane - walkSource.toPlane)
      (v.toPlane - walkSource.toPlane) := by
  have h₁ := planeDot_step 0 walkSource v
  have h₂ : (0 : ℤ) < (1 - 2 * (walkSource.x + walkSource.y + walkSource.z)) *
      (3 * coord (v.x - walkSource.x) (v.y - walkSource.y) (v.z - walkSource.z) 0 -
        (v.x + v.y + v.z - (walkSource.x + walkSource.y + walkSource.z))) := by
    have := hD v hv
    have := v.sum_eq
    simp only [walkSource, coord]
    omega
  have h₃ : (0 : ℝ) < _ := Int.cast_pos.2 h₂
  rw [← h₁] at h₃
  linarith

/-! ### Walks that close a loop -/

theorem trail_loop (s : HoneycombVertex) (q p : List (Fin 3)) (j : Fin 3) :
    trail s (q ++ [j] ++ p) = trail (step j (walkEnd s p)) q ++ trail s p := by
  obtain ⟨t, ht₁, ht₂⟩ := exists_trail_append s (q ++ [j]) p
  rw [trail_concat] at ht₁
  rw [ht₂, List.append_cancel_right ht₁]

theorem eq_nil_of_walkEnd_eq {v : HoneycombVertex} {q : List (Fin 3)} (h : (trail v q).Nodup)
    (hq : walkEnd v q = v) : q = [] := by
  cases q with
  | nil => rfl
  | cons i q =>
    have h₁ : v ∈ trail v q := by
      simpa [walkEnd] using trail_subset_append_right v q [] (walkEnd_mem_trail v [])
    have h₂ := (List.nodup_cons.1 h).1
    rw [show step i (walkEnd v q) = v from hq] at h₂
    exact absurd h₁ h₂

theorem winding_append (l r : List (Fin 3)) (j h : Fin 3) :
    winding (l ++ [j] ++ (h :: r)) = winding (l ++ [j]) + labelTurn j h + winding (h :: r) := by
  induction l with
  | nil => simp [winding]
  | cons i l ih =>
    cases l with
    | nil => simp [winding, add_assoc]
    | cons k l =>
      simp only [List.cons_append, winding] at ih ⊢
      rw [ih]
      ring

/-- Two walks that close a loop at the same vertex in the two directions have weights with the sum
`0`. -/
theorem weight_add_weight_reverse (hD : IsRightDomain D) {i j : Fin 3} {q p : List (Fin 3)}
    (h₁ : StaysIn D (q ++ [j] ++ p)) (h₂ : (i :: (q ++ [j] ++ p) ++ [0]).IsChain (· ≠ ·))
    (h₃ : walkEnd walkOrigin (i :: (q ++ [j] ++ p)) = walkEnd walkOrigin p) :
    i ≠ j ∧ StaysIn D (q.reverse ++ [i] ++ p) ∧
      (j :: (q.reverse ++ [i] ++ p) ++ [0]).IsChain (· ≠ ·) ∧
      walkEnd walkOrigin (j :: (q.reverse ++ [i] ++ p)) = walkEnd walkOrigin p ∧
      weight (i :: (q ++ [j] ++ p)) + weight (j :: (q.reverse ++ [i] ++ p)) = 0 := by
  obtain ⟨v, hv⟩ : ∃ v, v = walkEnd walkOrigin p := ⟨_, rfl⟩
  have ht := trail_loop walkOrigin q p j
  rw [← hv] at h₃ ht
  have hw : walkEnd (step j v) q = step i v := by
    rw [walkEnd, walkEnd_append, walkEnd_append, ← hv] at h₃
    have := congrArg (step i) h₃
    rwa [step_step] at this
  have hN := h₁.1
  rw [IsSelfAvoiding, ht, List.nodup_append'] at hN
  obtain ⟨hN₁, hN₂, hN₃⟩ := hN
  have hij : i ≠ j := by
    rintro rfl
    obtain rfl := eq_nil_of_walkEnd_eq hN₁ hw
    simp at h₂
  have hr := trail_reverse (step j v) q
  rw [hw] at hr
  have ht' := trail_loop walkOrigin q.reverse p i
  rw [← hv, hr] at ht'
  have h₄ : StaysIn D (q.reverse ++ [i] ++ p) := by
    constructor
    · rw [IsSelfAvoiding, ht', List.nodup_append']
      exact ⟨List.nodup_reverse.2 hN₁, hN₂, fun x hx ↦ hN₃ (List.mem_reverse.1 hx)⟩
    · intro x hx
      refine h₁.2 x ?_
      rw [ht', List.mem_append, List.mem_reverse] at hx
      rwa [ht, List.mem_append]
  have h₅ : walkEnd walkOrigin (j :: (q.reverse ++ [i] ++ p)) = v := by
    have := walkEnd_reverse (step j v) q
    rw [hw] at this
    rw [walkEnd, walkEnd_append, walkEnd_append, ← hv]
    simp only [walkEnd]
    rw [this, step_step]
  have c₁ := h₁.isChain hD
  have c₂ := h₄.isChain hD
  have h₆ : (j :: (q.reverse ++ [i] ++ p) ++ [0]).IsChain (· ≠ ·) := by
    have c₃ : (j :: q.reverse ++ [i]).IsChain (· ≠ ·) := by
      have : (i :: q ++ [j]).IsChain (· ≠ ·) := by
        refine List.IsChain.left_of_append (l₂ := p ++ [0]) ?_
        simpa using h₂
      have := List.isChain_reverse.2 (this.imp fun _ _ ↦ Ne.symm)
      simpa using this
    have := List.IsChain.append_overlap c₃ (l₃ := p ++ [0]) (by
      refine List.IsChain.right_of_append (l₁ := q.reverse) ?_
      simpa using c₂) (by simp)
    simpa using this
  refine ⟨hij, h₄, h₆, h₅.trans hv, ?_⟩
  have hv' : walkEnd walkSource (p ++ [0]) = v := by rw [walkEnd_walkSource, hv]
  have w₁ := winding_loop (s := walkSource) (p := p ++ [0]) (q := q) (i := i) (j := j)
    (by simpa using h₁.nodup hD) hij (by
      rw [hv', ← h₃, ← walkEnd_walkSource]; simp) (by
      rw [hv']
      exact fun w hw ↦ hD.planeDot_pos (h₁.2 w (ht ▸ List.mem_append_left _ hw)))
  have w₂ := winding_loop (s := walkSource) (p := p ++ [0]) (q := q.reverse) (i := j) (j := i)
    (by simpa using h₄.nodup hD) hij.symm (by
      rw [hv', ← h₅, ← walkEnd_walkSource]; simp) (by
      rw [hv', hr]
      exact fun w hw ↦ hD.planeDot_pos (h₄.2 w (ht' ▸ List.mem_append_left _ hw)))
  obtain ⟨k, r, hk⟩ : ∃ k r, p ++ [0] = k :: r := List.exists_cons_of_ne_nil (by simp)
  have hjk : j ≠ k := by
    have : (q ++ ([j] ++ k :: r)).IsChain (· ≠ ·) := by rw [← hk]; simpa using c₁
    exact (List.isChain_cons_cons.1 this.right_of_append).1
  have hik : i ≠ k := by
    have : (q.reverse ++ ([i] ++ k :: r)).IsChain (· ≠ ·) := by rw [← hk]; simpa using c₂
    exact (List.isChain_cons_cons.1 this.right_of_append).1
  have e₁ : winding (i :: (q ++ [j] ++ p) ++ [0]) = -(4 * labelTurn i j) + winding (k :: r) := by
    have := winding_append (i :: q) r j k
    rw [← hk] at this
    simp only [List.cons_append, List.append_assoc] at this w₁ ⊢
    rw [this, w₁]
    have : labelTurn j k = labelTurn i j := by
      clear * - hij hjk hik; revert i j k; decide
    rw [this, hk]; ring
  have e₂ : winding (j :: (q.reverse ++ [i] ++ p) ++ [0]) =
      4 * labelTurn i j + winding (k :: r) := by
    have := winding_append (j :: q.reverse) r i k
    rw [← hk] at this
    simp only [List.cons_append, List.append_assoc] at this w₂ ⊢
    rw [this, w₂, labelTurn_comm i j]
    have : labelTurn i k = -labelTurn i j := by
      clear * - hij hjk hik; revert i j k; decide
    rw [this, hk]; ring
  have hcos : Real.cos ((4 * labelTurn i j : ℤ) * (π / 8)) = 0 := by
    have : labelTurn i j = 1 ∨ labelTurn i j = -1 := by
      clear * - hij; revert i j; decide
    rcases this with h | h <;> rw [h]
    · rw [show ((4 * 1 : ℤ) : ℝ) * (π / 8) = π / 2 by push_cast; ring, Real.cos_pi_div_two]
    · rw [show ((4 * -1 : ℤ) : ℝ) * (π / 8) = -(π / 2) by push_cast; ring, Real.cos_neg,
        Real.cos_pi_div_two]
  have hlen : (j :: (q.reverse ++ [i] ++ p)).length = (i :: (q ++ [j] ++ p)).length := by simp
  rw [weight, weight, hlen, e₁, e₂, phase_add, phase_add, ← mul_add, ← add_mul,
    phase_neg_add_phase, hcos]
  simp

/-! ### The contour integral -/

/-- The walk with labels `m` leaves `D` with its last step. No step of the walk goes back along the
edge before it, where the edge from `walkSource` to `walkOrigin` comes before the first step. -/
def Leaves (D : Set HoneycombVertex) (m : List (Fin 3)) : Prop :=
  StaysIn D m.tail ∧ (m ++ [0]).IsChain (· ≠ ·) ∧ walkEnd walkOrigin m ∉ D

/-- The walk with labels `m` has at least one step and stays in `D`, and its last step closes a
loop. As in `Leaves`, no step goes back along the edge before it. -/
def Closes (D : Set HoneycombVertex) (m : List (Fin 3)) : Prop :=
  StaysIn D m.tail ∧ (m ++ [0]).IsChain (· ≠ ·) ∧
    walkEnd walkOrigin m ∈ trail walkOrigin m.tail ∧ m ≠ []

/-- The walk with labels `m` has at least `k + 1` steps and stays in `D`, and its last `k + 1` steps
are a loop. As in `Leaves`, no step goes back along the edge before it. -/
def ClosesAt (D : Set HoneycombVertex) (k : ℕ) (m : List (Fin 3)) : Prop :=
  StaysIn D m.tail ∧ (m ++ [0]).IsChain (· ≠ ·) ∧
    walkEnd walkOrigin m = walkEnd walkOrigin (m.drop (k + 1)) ∧ k < m.length

variable (D) in
open Classical in
/-- The weight of the self-avoiding walks with `n` edges in `D`. -/
noncomputable def domainWeight (n : ℕ) : ℂ := ∑ l ∈ words n with StaysIn D l, weight l

variable (D) in
open Classical in
/-- The weight of the walks with `n + 1` edges which leave `D` with the last edge. -/
noncomputable def exitWeight (n : ℕ) : ℂ := ∑ m ∈ words (n + 1) with Leaves D m, weight m

theorem ClosesAt.exists_eq {k : ℕ} {m : List (Fin 3)} (h : ClosesAt D k m) :
    ∃ i q j p, m = i :: (q ++ [j] ++ p) ∧ q.length + 1 = k := by
  have hk := h.2.2.2
  cases m with
  | nil => simp at hk
  | cons i l =>
    have h₁ : l = l.take k ++ l.drop k := (List.take_append_drop k l).symm
    rcases List.eq_nil_or_concat' (l.take k) with h₂ | ⟨q, j, h₂⟩
    · have h₃ := h.2.2.1
      rw [h₂, List.nil_append] at h₁
      rw [List.drop_succ_cons, ← h₁, walkEnd] at h₃
      exact absurd h₃ (step_ne _ _)
    · refine ⟨i, q, j, l.drop k, by rw [← h₂, ← h₁], ?_⟩
      have := congrArg List.length h₂
      simp at this hk
      omega

theorem closes_iff {m : List (Fin 3)} : Closes D m ↔ ∃ k, ClosesAt D k m := by
  constructor
  · rintro ⟨h₁, h₂, h₃, hm⟩
    obtain ⟨l₁, l₂, h₄, h₅⟩ := mem_trail_iff.1 h₃
    refine ⟨l₁.length, h₁, h₂, ?_, ?_⟩
    · rw [← List.drop_tail, h₄, List.drop_left, h₅]
    · have hl := congrArg List.length h₄
      have := List.length_pos_iff.2 hm
      rw [List.length_tail, List.length_append] at hl
      omega
  · rintro ⟨k, h₁, h₂, h₃, hk⟩
    refine ⟨h₁, h₂, ?_, List.length_pos_iff.1 (by omega)⟩
    rw [h₃, ← List.drop_tail]
    exact mem_trail_iff.2 ⟨m.tail.take k, m.tail.drop k, (List.take_append_drop _ _).symm, rfl⟩

theorem ClosesAt.unique {k k' : ℕ} {m : List (Fin 3)} (h : ClosesAt D k m)
    (h' : ClosesAt D k' m) : k = k' := by
  wlog hkk : k ≤ k' generalizing k k'
  · exact (this h' h (by omega)).symm
  have hk' := h'.2.2.2
  have h₁ := h.2.2.1.symm.trans h'.2.2.1
  rw [← List.drop_tail, ← List.drop_tail] at h₁
  obtain ⟨c, hc⟩ : ∃ c, c = (m.tail.drop k).take (k' - k) := ⟨_, rfl⟩
  have h₂ : m.tail.drop k = c ++ m.tail.drop k' := by
    conv_lhs => rw [← List.take_append_drop (k' - k) (m.tail.drop k)]
    rw [hc, List.drop_drop, Nat.add_sub_cancel' hkk]
  have h₃ : StaysIn D (c ++ m.tail.drop k') := by
    rw [← h₂]
    refine StaysIn.of_append (l₁ := m.tail.take k) ?_
    rw [List.take_append_drop]
    exact h.1
  rw [h₂, walkEnd_append] at h₁
  have h₄ := eq_nil_of_walkEnd_eq ((nodup_trail_iff _).2 h₃.1.of_append.1) h₁
  have h₅ := congrArg List.length hc
  rw [h₄, List.length_nil, List.length_take, List.length_drop, List.length_tail] at h₅
  omega

theorem reverse_take_append_drop (i j : Fin 3) (q p : List (Fin 3)) {k : ℕ}
    (hk : q.length + 1 = k) :
    ((i :: (q ++ [j] ++ p)).take (k + 1)).reverse ++ (i :: (q ++ [j] ++ p)).drop (k + 1) =
      j :: (q.reverse ++ [i] ++ p) := by
  have h : (q ++ [j]).length = k := by simpa using hk
  rw [List.take_succ_cons, List.drop_succ_cons, List.take_left' h, List.drop_left' h]
  simp

open Classical in
theorem sum_closesAt (hD : IsRightDomain D) (n k : ℕ) :
    ∑ m ∈ words (n + 1) with ClosesAt D k m, weight m = 0 := by
  have key : ∀ m ∈ (words (n + 1)).filter (ClosesAt D k), ∃ i q j p,
      m = i :: (q ++ [j] ++ p) ∧ q.length + 1 = k ∧
      (m.take (k + 1)).reverse ++ m.drop (k + 1) = j :: (q.reverse ++ [i] ++ p) ∧ i ≠ j ∧
      ClosesAt D k (j :: (q.reverse ++ [i] ++ p)) ∧
      weight m + weight (j :: (q.reverse ++ [i] ++ p)) = 0 := by
    intro m hm
    rw [mem_filter, mem_words] at hm
    obtain ⟨i, q, j, p, rfl, hq⟩ := hm.2.exists_eq
    have h₁ : (i :: (q ++ [j] ++ p)).drop (k + 1) = p := by
      rw [List.drop_succ_cons, List.drop_left' (by simpa using hq)]
    have h₂ : (j :: (q.reverse ++ [i] ++ p)).drop (k + 1) = p := by
      rw [List.drop_succ_cons, List.drop_left' (by simpa using hq)]
    obtain ⟨h₃, h₄, h₅, h₆, h₇⟩ := weight_add_weight_reverse hD hm.2.1 hm.2.2.1
      (by rw [hm.2.2.2.1, h₁])
    exact ⟨i, q, j, p, rfl, hq, reverse_take_append_drop i j q p hq, h₃,
      ⟨h₄, h₅, by rw [h₆, h₂], by simp; omega⟩, h₇⟩
  refine sum_involution (fun m _ ↦ (m.take (k + 1)).reverse ++ m.drop (k + 1)) ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨i, q, j, p, -, -, h₁, -, -, h₂⟩ := key m hm
    rw [h₁, h₂]
  · intro m hm _
    obtain ⟨i, q, j, p, h₀, -, h₁, h₂, -, -⟩ := key m hm
    rw [h₁, h₀]
    exact fun h ↦ h₂ (List.cons.inj h).1.symm
  · intro m hm
    obtain ⟨i, q, j, p, h₀, -, h₁, -, h₂, -⟩ := key m hm
    have h₃ := (mem_filter.1 hm).1
    rw [mem_filter, h₁]
    refine ⟨?_, h₂⟩
    rw [mem_words] at h₃ ⊢
    rw [← h₃, h₀]
    simp
  · intro m hm
    obtain ⟨i, q, j, p, h₀, hq, h₁, -, -, -⟩ := key m hm
    simp only [h₁]
    rw [reverse_take_append_drop j i q.reverse p (by simpa using hq), h₀, List.reverse_reverse]

open Classical in
theorem sum_closes (hD : IsRightDomain D) (n : ℕ) :
    ∑ m ∈ words (n + 1) with Closes D m, weight m = 0 := by
  have h : ∀ m ∈ words (n + 1), (if Closes D m then weight m else 0) =
      ∑ k ∈ range (n + 1), if ClosesAt D k m then weight m else 0 := by
    intro m hm
    rw [mem_words] at hm
    split_ifs with h₁
    · obtain ⟨k, h₂⟩ := closes_iff.1 h₁
      rw [sum_eq_single_of_mem k (mem_range.2 (hm ▸ h₂.2.2.2)), ite_eq_left h₂]
      exact fun k' _ hne ↦ ite_eq_right fun h₃ ↦ hne (h₃.unique h₂)
    · exact (sum_eq_zero fun k _ ↦ ite_eq_right fun h₂ ↦ h₁ (closes_iff.2 ⟨k, h₂⟩)).symm
  rw [sum_filter, sum_congr rfl h, sum_comm]
  refine sum_eq_zero fun k _ ↦ ?_
  rw [← sum_filter]
  exact sum_closesAt hD n k

theorem domainWeight_eq (hD : IsRightDomain D) (n : ℕ) :
    domainWeight D n = exitWeight D n + domainWeight D (n + 1) := by
  classical
  have h : ∀ l ∈ words n, (if StaysIn D l then weight l else 0) =
      ∑ i, ((if Leaves D (i :: l) then weight (i :: l) else 0) +
        (if StaysIn D (i :: l) then weight (i :: l) else 0) +
        (if Closes D (i :: l) then weight (i :: l) else 0)) := by
    intro l _
    by_cases h₁ : StaysIn D l
    · rw [ite_eq_left h₁, ← sum_weight_cons l (h₁.isChain hD)]
      refine sum_congr rfl fun i _ ↦ ?_
      by_cases h₂ : (i :: l ++ [0]).IsChain (· ≠ ·)
      · by_cases h₃ : walkEnd walkOrigin (i :: l) ∈ D
        · by_cases h₄ : walkEnd walkOrigin (i :: l) ∈ trail walkOrigin l <;>
            simp only [Leaves, Closes, staysIn_cons, List.tail_cons, h₁, h₂, h₃, h₄,
              ne_eq, reduceCtorEq, not_true_eq_false, not_false_eq_true, and_true, and_false,
              ite_true, ite_false, add_zero, zero_add]
        · have h₄ : walkEnd walkOrigin (i :: l) ∉ trail walkOrigin l := fun h ↦ h₃ (h₁.2 _ h)
          simp only [Leaves, Closes, staysIn_cons, List.tail_cons, h₁, h₂, h₃, h₄,
            ne_eq, reduceCtorEq, not_false_eq_true, and_true, and_false, ite_true, ite_false,
            add_zero]
      · have h₃ : ¬ StaysIn D (i :: l) := fun h ↦ h₂ (h.isChain hD)
        simp only [Leaves, Closes, h₂, h₃, false_and, and_false, ite_false, add_zero]
    · simp [Leaves, Closes, staysIn_cons, h₁]
  have h' := sum_closes hD n
  rw [sum_filter, sum_words_succ] at h'
  rw [domainWeight, exitWeight, domainWeight, sum_filter, sum_filter, sum_filter, sum_congr rfl h,
    sum_words_succ, sum_words_succ]
  simp only [sum_add_distrib]
  rw [h', add_zero]

/-- **The contour integral of the observable.** In a domain on the right of the source which
contains `walkOrigin`, the weights of the walks with at most `N` edges which leave the domain with
the last edge, and the weights of the walks with `N` edges in the domain, have the sum `1`. -/
theorem sum_exitWeight_add_domainWeight (hD : IsRightDomain D) (ho : walkOrigin ∈ D) (N : ℕ) :
    ∑ n ∈ range N, exitWeight D n + domainWeight D N = 1 := by
  induction N with
  | zero =>
    have : StaysIn D [] := ⟨isSelfAvoiding_nil, by simpa [trail] using ho⟩
    simp [domainWeight, words, sum_filter, this, weight, winding, phase_zero]
  | succ N ih => rw [sum_range_succ, add_assoc, ← domainWeight_eq hD, ih]

end TruthMines.Core.Probability.StatMech.SelfAvoidingWalk
