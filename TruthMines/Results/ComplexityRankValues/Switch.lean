module

public import TruthMines.Results.ComplexityRankValues.Ghost
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Iterated commutators

A *switch* consists of an idempotent `p` and a product `V` of two involutions with
`V p V⁻¹ = p - e`. For an invertible `y` that commutes with it, the commutator of `1 + p (y - 1)`
and `V` is `1 + e (y - 1)`, and since `V` is joined to `1`, this commutator is joined to `1`.
Iteration over commuting switches gives functions on a cube.
-/

@[expose] public section

open Topology unitInterval

namespace TruthMines.Results.ComplexityRankValues

universe u

variable {A : Type*} [CStarAlgebra A]

/-- The path `1 + (c - 1) q` of invertible elements for an idempotent `q`. -/
noncomputable def twist (q : A) (c : ℂ) : A := 1 + (c - 1) • q

theorem twist_one (q : A) : twist q 1 = 1 := by simp [twist]

theorem twist_mul {q : A} (hq : q * q = q) (c d : ℂ) : twist q c * twist q d = twist q (c * d) := by
  simp only [twist, mul_add, add_mul, one_mul, mul_one, smul_mul_smul_comm, hq]
  module

theorem twist_mul_eq_one {q : A} (hq : q * q = q) {c d : ℂ} (h : c * d = 1) :
    twist q c * twist q d = 1 := by rw [twist_mul hq, h, twist_one]

theorem Commute.twist {x q : A} (h : Commute x q) (c : ℂ) : Commute x (twist q c) :=
  (Commute.one_right x).add_right (h.smul_right _)

/-- A switch. -/
structure Switch (A : Type*) [CStarAlgebra A] where
  /-- the idempotent -/
  p : A
  /-- the idempotent of the first involution -/
  q₁ : A
  /-- the idempotent of the second involution -/
  q₂ : A
  /-- the difference -/
  e : A
  pp : p * p = p
  qq₁ : q₁ * q₁ = q₁
  qq₂ : q₂ * q₂ = q₂
  pe : p * e = e
  ep : e * p = e
  shift : twist q₁ (-1) * twist q₂ (-1) * p = (p - e) * (twist q₁ (-1) * twist q₂ (-1))

namespace Switch

variable (S : Switch A)

/-- `x` commutes with the switch. -/
def Cen (x : A) : Prop := Commute x S.p ∧ Commute x S.q₁ ∧ Commute x S.q₂ ∧ Commute x S.e

/-- The path from `1` to the product of the two involutions. -/
noncomputable def U (c : ℂ) : A := twist S.q₁ c * twist S.q₂ c

/-- The inverse path. -/
noncomputable def U' (c : ℂ) : A := twist S.q₂ c * twist S.q₁ c

/-- `1 + p (y - 1)`. -/
noncomputable def amp (y : A) : A := 1 + S.p * (y - 1)

/-- The commutator of `amp y` and `U c`, where `y' = y⁻¹` and `c' = c⁻¹`. -/
noncomputable def T (c c' : ℂ) (y y' : A) : A := S.amp y * S.U c * S.amp y' * S.U' c'

/-- The inverse of the commutator. -/
noncomputable def T' (c c' : ℂ) (y y' : A) : A := S.U c * S.amp y * S.U' c' * S.amp y'

variable {S}

theorem U_mul {c c' : ℂ} (h : c * c' = 1) : S.U c * S.U' c' = 1 := by
  calc S.U c * S.U' c' = twist S.q₁ c * (twist S.q₂ c * twist S.q₂ c') * twist S.q₁ c' := by
        rw [U, U']; noncomm_ring
    _ = 1 := by rw [twist_mul_eq_one S.qq₂ h, mul_one, twist_mul_eq_one S.qq₁ h]

theorem U'_mul {c c' : ℂ} (h : c * c' = 1) : S.U' c' * S.U c = 1 := by
  have h' : c' * c = 1 := by rw [mul_comm, h]
  calc S.U' c' * S.U c = twist S.q₂ c' * (twist S.q₁ c' * twist S.q₁ c) * twist S.q₂ c := by
        rw [U, U']; noncomm_ring
    _ = 1 := by rw [twist_mul_eq_one S.qq₁ h', mul_one, twist_mul_eq_one S.qq₂ h']

theorem amp_mul {y y' : A} (hy : Commute y S.p) (h : y * y' = 1) : S.amp y * S.amp y' = 1 := by
  have hy' : (y - 1) * S.p = S.p * (y - 1) := by rw [sub_mul, mul_sub, hy.eq, one_mul, mul_one]
  calc S.amp y * S.amp y' =
      1 + S.p * (y - 1) + S.p * (y' - 1) + S.p * ((y - 1) * S.p) * (y' - 1) := by
        rw [amp, amp]; noncomm_ring
    _ = 1 + S.p * (y - 1) + S.p * (y' - 1) + S.p * S.p * ((y - 1) * (y' - 1)) := by
        rw [hy']; noncomm_ring
    _ = 1 + S.p * (y * y' - 1) := by rw [S.pp]; noncomm_ring
    _ = 1 := by rw [h, sub_self, mul_zero, add_zero]

theorem T_mul_T' {c c' : ℂ} {y y' : A} (hy' : Commute y' S.p) (hy : Commute y S.p)
    (hc : c * c' = 1) (h : y * y' = 1) (h' : y' * y = 1) : S.T c c' y y' * S.T' c c' y y' = 1 := by
  calc _ = S.amp y * S.U c * (S.amp y' * (S.U' c' * S.U c) * S.amp y) * S.U' c' * S.amp y' := by
        rw [T, T']; noncomm_ring
    _ = S.amp y * (S.U c * S.U' c') * S.amp y' := by
        rw [U'_mul hc, mul_one, amp_mul hy' h', mul_one]; noncomm_ring
    _ = 1 := by rw [U_mul hc, mul_one, amp_mul hy h]

theorem T'_mul_T {c c' : ℂ} {y y' : A} (hy' : Commute y' S.p) (hy : Commute y S.p)
    (hc : c * c' = 1) (h : y * y' = 1) (h' : y' * y = 1) : S.T' c c' y y' * S.T c c' y y' = 1 := by
  calc _ = S.U c * S.amp y * (S.U' c' * (S.amp y' * S.amp y) * S.U c) * S.amp y' * S.U' c' := by
        rw [T, T']; noncomm_ring
    _ = S.U c * (S.amp y * S.amp y') * S.U' c' := by
        rw [amp_mul hy' h', mul_one, U'_mul hc, mul_one]; noncomm_ring
    _ = 1 := by rw [amp_mul hy h, mul_one, U_mul hc]

theorem U_one : S.U 1 = 1 := by rw [U, twist_one, twist_one, one_mul]

theorem U'_one : S.U' 1 = 1 := by rw [U', twist_one, twist_one, one_mul]

theorem amp_one : S.amp 1 = 1 := by rw [amp, sub_self, mul_zero, add_zero]

theorem T_one {y y' : A} (hy : Commute y S.p) (h : y * y' = 1) :
    S.T 1 1 y y' = 1 ∧ S.T' 1 1 y y' = 1 := by
  simp only [T, T', U_one, U'_one, mul_one, one_mul, amp_mul hy h, and_self]

theorem T_triv {c c' : ℂ} (hc : c * c' = 1) : S.T c c' 1 1 = 1 ∧ S.T' c c' 1 1 = 1 := by
  simp only [T, T', amp_one, one_mul, mul_one, U_mul hc, and_self]

theorem Cen.U {x : A} (hx : S.Cen x) (c : ℂ) : Commute x (S.U c) :=
  (Commute.twist hx.2.1 c).mul_right (Commute.twist hx.2.2.1 c)

theorem Cen.U' {x : A} (hx : S.Cen x) (c : ℂ) : Commute x (S.U' c) :=
  (Commute.twist hx.2.2.1 c).mul_right (Commute.twist hx.2.1 c)

theorem Cen.amp {x y : A} (hx : S.Cen x) (hy : Commute x y) : Commute x (S.amp y) :=
  (Commute.one_right x).add_right (hx.1.mul_right (hy.sub_right (Commute.one_right x)))

theorem Cen.T {x y y' : A} (hx : S.Cen x) (hy : Commute x y) (hy' : Commute x y') (c c' : ℂ) :
    Commute x (S.T c c' y y') ∧ Commute x (S.T' c c' y y') :=
  ⟨(((hx.amp hy).mul_right (hx.U c)).mul_right (hx.amp hy')).mul_right (hx.U' c'),
    (((hx.U c).mul_right (hx.amp hy)).mul_right (hx.U' c')).mul_right (hx.amp hy')⟩

theorem conj_amp {y : A} (hy : S.Cen y) :
    S.U (-1) * S.amp y * S.U' (-1) = 1 + (S.p - S.e) * (y - 1) := by
  have h1 : (y - 1) * S.U' (-1) = S.U' (-1) * (y - 1) := by
    rw [sub_mul, mul_sub, (hy.U' (-1)).eq, one_mul, mul_one]
  have h2 : S.U (-1) * S.p = (S.p - S.e) * S.U (-1) := S.shift
  have h3 : S.U (-1) * S.U' (-1) = 1 := U_mul (by norm_num)
  calc _ = S.U (-1) * S.U' (-1) + S.U (-1) * S.p * ((y - 1) * S.U' (-1)) := by
        rw [amp]; noncomm_ring
    _ = S.U (-1) * S.U' (-1) + (S.p - S.e) * (S.U (-1) * S.U' (-1)) * (y - 1) := by
        rw [h1, h2]; noncomm_ring
    _ = _ := by rw [h3, mul_one]

theorem T_neg_one {y y' : A} (hy : S.Cen y) (hy' : S.Cen y') (h : y * y' = 1) :
    S.T (-1) (-1) y y' = 1 + S.e * (y - 1) ∧ S.T' (-1) (-1) y y' = 1 + S.e * (y' - 1) := by
  have h1 : (y - 1) * (y' - 1) = -(y - 1) - (y' - 1) := by
    have : (y - 1) * (y' - 1) = y * y' - y - y' + 1 := by noncomm_ring
    rw [this, h]; noncomm_ring
  have h2 : (y - 1) * S.p = S.p * (y - 1) := by rw [sub_mul, mul_sub, hy.1.eq, one_mul, mul_one]
  have h3 : (y - 1) * S.e = S.e * (y - 1) := by
    rw [sub_mul, mul_sub, hy.2.2.2.eq, one_mul, mul_one]
  constructor
  · have e1 : S.T (-1) (-1) y y' = S.amp y * (S.U (-1) * S.amp y' * S.U' (-1)) := by
      rw [T]; noncomm_ring
    rw [e1, conj_amp hy', amp]
    calc _ = 1 + S.p * (y - 1) + (S.p - S.e) * (y' - 1) +
          S.p * ((y - 1) * S.p - (y - 1) * S.e) * (y' - 1) := by noncomm_ring
      _ = 1 + S.p * (y - 1) + (S.p - S.e) * (y' - 1) +
          (S.p * S.p - S.p * S.e) * ((y - 1) * (y' - 1)) := by rw [h2, h3]; noncomm_ring
      _ = _ := by rw [S.pp, S.pe, h1]; noncomm_ring
  · rw [T', conj_amp hy, amp]
    calc _ = 1 + (S.p - S.e) * (y - 1) + S.p * (y' - 1) +
          (S.p - S.e) * ((y - 1) * S.p) * (y' - 1) := by noncomm_ring
      _ = 1 + (S.p - S.e) * (y - 1) + S.p * (y' - 1) +
          (S.p * S.p - S.e * S.p) * ((y - 1) * (y' - 1)) := by rw [h2]; noncomm_ring
      _ = _ := by rw [S.pp, S.ep, h1]; noncomm_ring

theorem amp_mem {J : NonUnitalStarSubalgebra ℂ A} (hJ : IsCIdeal J) {y : A} (h : y - 1 ∈ J) :
    S.amp y - 1 ∈ J := by
  rw [amp, add_sub_cancel_left]; exact hJ.mul_left _ _ h

theorem T_mem {J : NonUnitalStarSubalgebra ℂ A} (hJ : IsCIdeal J) {c c' : ℂ} {y y' : A}
    (hc : c * c' = 1) (h : y - 1 ∈ J) (h' : y' - 1 ∈ J) :
    S.T c c' y y' - 1 ∈ J ∧ S.T' c c' y y' - 1 ∈ J := by
  constructor
  · have e : S.T c c' y y' - 1 = (S.amp y - 1) * (S.U c * S.amp y' * S.U' c') +
        S.U c * ((S.amp y' - 1) * S.U' c') + (S.U c * S.U' c' - 1) := by rw [T]; noncomm_ring
    rw [e, U_mul hc, sub_self, add_zero]
    exact add_mem (hJ.mul_right _ (amp_mem hJ h)) (hJ.mul_left _ _ (hJ.mul_right _ (amp_mem hJ h')))
  · have e : S.T' c c' y y' - 1 = S.U c * ((S.amp y - 1) * (S.U' c' * S.amp y')) +
        S.U c * S.U' c' * (S.amp y' - 1) + (S.U c * S.U' c' - 1) := by rw [T']; noncomm_ring
    rw [e, U_mul hc, sub_self, add_zero, one_mul]
    exact add_mem (hJ.mul_left _ _ (hJ.mul_right _ (amp_mem hJ h))) (amp_mem hJ h')

end Switch

/-! ### Iteration -/

section Iteration

variable {ι : Type*} (S : ι → Switch A)

/-- The iterated commutators and their inverses. -/
noncomputable def iter (c c' : ι → ℂ) (y y' : A) : List ι → A × A
  | [] => (y, y')
  | i :: l => ((S i).T (c i) (c' i) (iter c c' y y' l).1 (iter c c' y y' l).2,
      (S i).T' (c i) (c' i) (iter c c' y y' l).1 (iter c c' y y' l).2)

variable {S} {c c' : ι → ℂ} {y y' : A}

theorem commute_iter {x : A} (hy : Commute x y) (hy' : Commute x y') {l : List ι}
    (hx : ∀ i ∈ l, (S i).Cen x) :
    Commute x (iter S c c' y y' l).1 ∧ Commute x (iter S c c' y y' l).2 := by
  induction l with
  | nil => exact ⟨hy, hy'⟩
  | cons i l ih =>
    obtain ⟨h1, h2⟩ := ih fun j hj => hx j (List.mem_cons_of_mem _ hj)
    exact (hx i List.mem_cons_self).T h1 h2 _ _

/-- The switches commute with each other. -/
def Disjointed (S : ι → Switch A) : Prop :=
  ∀ i j, i ≠ j → (S i).Cen (S j).p ∧ (S i).Cen (S j).q₁ ∧ (S i).Cen (S j).q₂ ∧ (S i).Cen (S j).e

theorem cen_iter (hS : Disjointed S) (hy : ∀ x, Commute x y) (hy' : ∀ x, Commute x y') {i : ι}
    {l : List ι} (hi : i ∉ l) :
    (S i).Cen (iter S c c' y y' l).1 ∧ (S i).Cen (iter S c c' y y' l).2 := by
  have h : ∀ j ∈ l, j ≠ i := fun j hj h => hi (h ▸ hj)
  have h1 := commute_iter (c := c) (c' := c') (hy _) (hy' _) fun j hj => (hS j i (h j hj)).1
  have h2 := commute_iter (c := c) (c' := c') (hy _) (hy' _) fun j hj => (hS j i (h j hj)).2.1
  have h3 := commute_iter (c := c) (c' := c') (hy _) (hy' _) fun j hj => (hS j i (h j hj)).2.2.1
  have h4 := commute_iter (c := c) (c' := c') (hy _) (hy' _) fun j hj => (hS j i (h j hj)).2.2.2
  exact ⟨⟨h1.1.symm, h2.1.symm, h3.1.symm, h4.1.symm⟩, ⟨h1.2.symm, h2.2.symm, h3.2.symm, h4.2.symm⟩⟩

theorem iter_mul (hS : Disjointed S) (hy : ∀ x, Commute x y) (hy' : ∀ x, Commute x y')
    (hc : ∀ i, c i * c' i = 1) (h : y * y' = 1) (h' : y' * y = 1) {l : List ι} (hl : l.Nodup) :
    (iter S c c' y y' l).1 * (iter S c c' y y' l).2 = 1 ∧
      (iter S c c' y y' l).2 * (iter S c c' y y' l).1 = 1 := by
  induction l with
  | nil => exact ⟨h, h'⟩
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.1 hl
    obtain ⟨h1, h2⟩ := ih hl
    obtain ⟨h3, h4⟩ := cen_iter (c := c) (c' := c') hS hy hy' hi
    exact ⟨Switch.T_mul_T' h4.1 h3.1 (hc i) h1 h2, Switch.T'_mul_T h4.1 h3.1 (hc i) h1 h2⟩

theorem iter_triv (hc : ∀ i, c i * c' i = 1) (l : List ι) : iter S c c' (1 : A) 1 l = (1, 1) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [iter, ih]
    exact Prod.ext (Switch.T_triv (hc i)).1 (Switch.T_triv (hc i)).2

theorem iter_face (hS : Disjointed S) (hy : ∀ x, Commute x y) (hy' : ∀ x, Commute x y')
    (hc : ∀ i, c i * c' i = 1) (h : y * y' = 1) (h' : y' * y = 1) {l : List ι} (hl : l.Nodup)
    {i : ι} (hi : i ∈ l) (h0 : c i = 1) : iter S c c' y y' l = (1, 1) := by
  induction l with
  | nil => exact absurd hi List.not_mem_nil
  | cons j l ih =>
    obtain ⟨hj, hl'⟩ := List.nodup_cons.1 hl
    rcases List.mem_cons.1 hi with rfl | hi
    · have h1 : c' i = 1 := by simpa [h0] using hc i
      obtain ⟨h3, -⟩ := cen_iter (c := c) (c' := c') hS hy hy' hj
      have h2 := Switch.T_one h3.1 (iter_mul (c := c) (c' := c') hS hy hy' hc h h' hl').1
      rw [iter, h0, h1]
      exact Prod.ext h2.1 h2.2
    · rw [iter, ih hl' hi]
      exact Prod.ext (Switch.T_triv (hc j)).1 (Switch.T_triv (hc j)).2

theorem iter_mem (hS : Disjointed S) (hy : ∀ x, Commute x y) (hy' : ∀ x, Commute x y')
    (hc : ∀ i, c i * c' i = 1) (h : y * y' = 1) (h' : y' * y = 1) {l : List ι} (hl : l.Nodup)
    {J : NonUnitalStarSubalgebra ℂ A} (hJ : IsCIdeal J) {i : ι} (hi : i ∈ l) (h1 : c i = -1)
    (he : (S i).e ∈ J) :
    (iter S c c' y y' l).1 - 1 ∈ J ∧ (iter S c c' y y' l).2 - 1 ∈ J := by
  induction l with
  | nil => exact absurd hi List.not_mem_nil
  | cons j l ih =>
    obtain ⟨hj, hl'⟩ := List.nodup_cons.1 hl
    rcases List.mem_cons.1 hi with rfl | hi
    · have h2 : c' i = -1 := by
        have := hc i
        rw [h1, neg_one_mul, neg_eq_iff_eq_neg] at this
        exact this
      obtain ⟨h3, h4⟩ := cen_iter (c := c) (c' := c') hS hy hy' hj
      have h5 := Switch.T_neg_one h3 h4 (iter_mul (c := c) (c' := c') hS hy hy' hc h h' hl').1
      rw [iter, h1, h2]
      change (S i).T _ _ _ _ - 1 ∈ J ∧ (S i).T' _ _ _ _ - 1 ∈ J
      rw [h5.1, h5.2, add_sub_cancel_left, add_sub_cancel_left]
      exact ⟨hJ.mul_right _ he, hJ.mul_right _ he⟩
    · obtain ⟨h3, h4⟩ := ih hl' hi
      exact Switch.T_mem hJ (hc j) h3 h4

theorem iter_corner (hS : Disjointed S) (hy : ∀ x, Commute x y) (hy' : ∀ x, Commute x y')
    (hc : ∀ i, c i * c' i = 1) (h : y * y' = 1) (h' : y' * y = 1) {l : List ι} (hl : l.Nodup)
    (h1 : ∀ i, c i = -1) :
    (iter S c c' y y' l).1 = 1 + (l.map fun i => (S i).e).prod * (y - 1) := by
  induction l with
  | nil => simp [iter]
  | cons j l ih =>
    obtain ⟨hj, hl'⟩ := List.nodup_cons.1 hl
    have h2 : c' j = -1 := by
      have := hc j
      rw [h1, neg_one_mul, neg_eq_iff_eq_neg] at this
      exact this
    obtain ⟨h3, h4⟩ := cen_iter (c := c) (c' := c') hS hy hy' hj
    have h5 := Switch.T_neg_one h3 h4 (iter_mul (c := c) (c' := c') hS hy hy' hc h h' hl').1
    rw [iter, h1 j, h2]
    change (S j).T _ _ _ _ = _
    rw [h5.1, ih hl', add_sub_cancel_left, List.map_cons, List.prod_cons, mul_assoc]

theorem continuous_iter {X : Type*} [TopologicalSpace X] {c c' : X → ι → ℂ} {y y' : X → A}
    (hc : Continuous c) (hc' : Continuous c') (hy : Continuous y) (hy' : Continuous y')
    (l : List ι) : Continuous fun x => iter S (c x) (c' x) (y x) (y' x) l := by
  induction l with
  | nil => exact hy.prodMk hy'
  | cons i l ih =>
    have h1 : Continuous fun x => c x i := (continuous_apply i).comp hc
    have h2 : Continuous fun x => c' x i := (continuous_apply i).comp hc'
    simp only [iter, Switch.T, Switch.T', Switch.amp, Switch.U, Switch.U', twist]
    fun_prop

end Iteration

/-! ### The function on the cube -/

/-- `exp (i π a t)`. -/
noncomputable def phase (a : ℝ) (t : I) : ℂ := Complex.exp ((a * Real.pi * (t : ℝ) : ℝ) * Complex.I)

theorem phase_mul (a : ℝ) (t : I) : phase a t * phase (-a) t = 1 := by
  rw [phase, phase, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
  have : a * Real.pi * (t : ℝ) + -a * Real.pi * (t : ℝ) = 0 := by ring
  rw [this]; simp

theorem phase_zero (a : ℝ) : phase a 0 = 1 := by simp [phase]

theorem phase_one_one : phase 1 1 = -1 := by simp [phase, Complex.exp_pi_mul_I]

theorem phase_two_one : phase 2 1 = 1 := by
  rw [phase, Set.Icc.coe_one, mul_one]
  push_cast
  exact Complex.exp_two_pi_mul_I

theorem continuous_phase (a : ℝ) : Continuous (phase a) := by unfold phase; fun_prop

theorem commute_scalar {A : Type*} [CStarAlgebra A] (c : ℂ) (x : A) : Commute x (c • (1 : A)) :=
  (Commute.one_right x).smul_right c

/-- The function on the cube that is given by commuting switches. -/
theorem exists_cube {ι : Type} [Finite ι] {A : Type*} [CStarAlgebra A] {S : ι → Switch A}
    (hS : Disjointed S) {J : ι → NonUnitalStarSubalgebra ℂ A} (hJ : ∀ i, IsCIdeal (J i))
    (he : ∀ i, (S i).e ∈ J i) :
    ∃ (l : List ι) (z : C((ι → I) × (I × Unit), A)), (∀ i, i ∈ l) ∧
      IsUnitSection (cubeField J (loopField fun _ => ⊤)) z ∧
      ∀ s u, corner z (s, u) = 1 + (l.map fun i => (S i).e).prod * (phase 2 s • 1 - 1) := by
  classical
  have := Fintype.ofFinite ι
  let l : List ι := Finset.univ.toList
  have hl : l.Nodup := Finset.nodup_toList _
  have hmem : ∀ i, i ∈ l := fun i => Finset.mem_toList.2 (Finset.mem_univ i)
  let y : I → A := fun s => phase 2 s • 1
  let y' : I → A := fun s => phase (-2) s • 1
  have hy : ∀ s x, Commute x (y s) := fun s x => commute_scalar _ x
  have hy' : ∀ s x, Commute x (y' s) := fun s x => commute_scalar _ x
  have hyy : ∀ s, y s * y' s = 1 := fun s => by
    change (phase 2 s • (1 : A)) * (phase (-2) s • 1) = 1
    rw [smul_mul_smul_comm, phase_mul, mul_one, one_smul]
  have hyy' : ∀ s, y' s * y s = 1 := fun s => by rw [(hy s (y' s)).eq, hyy]
  let c : (ι → I) → ι → ℂ := fun t i => phase 1 (t i)
  let c' : (ι → I) → ι → ℂ := fun t i => phase (-1) (t i)
  have hc : ∀ t i, c t i * c' t i = 1 := fun t i => phase_mul 1 (t i)
  let Z : (ι → I) → I → A × A := fun t s => iter S (c t) (c' t) (y s) (y' s) l
  have hZ : Continuous fun p : (ι → I) × (I × Unit) => (Z p.1 p.2.1).1 := by
    have h1 : Continuous fun p : (ι → I) × (I × Unit) => c p.1 :=
      continuous_pi fun i => (continuous_phase 1).comp (by fun_prop)
    have h2 : Continuous fun p : (ι → I) × (I × Unit) => c' p.1 :=
      continuous_pi fun i => (continuous_phase (-1)).comp (by fun_prop)
    have h3 : Continuous fun p : (ι → I) × (I × Unit) => y p.2.1 :=
      ((continuous_phase 2).comp (by fun_prop)).smul continuous_const
    have h4 : Continuous fun p : (ι → I) × (I × Unit) => y' p.2.1 :=
      ((continuous_phase (-2)).comp (by fun_prop)).smul continuous_const
    exact (continuous_iter h1 h2 h3 h4 l).fst
  have hloop : ∀ s : I, s = 0 ∨ s = 1 → phase 2 s = 1 ∧ phase (-2) s = 1 := by
    rintro s (rfl | rfl)
    · exact ⟨phase_zero _, phase_zero _⟩
    · have := phase_mul 2 1
      rw [phase_two_one, one_mul] at this
      exact ⟨phase_two_one, this⟩
  refine ⟨l, ⟨_, hZ⟩, hmem, ⟨fun ⟨t, s, u⟩ => ?_, fun ⟨t, s, u⟩ => ?_⟩, fun s u => ?_⟩
  · obtain ⟨h1, h2⟩ := iter_mul (c := c t) (c' := c' t) hS (hy s) (hy' s) (hc t)
      (hyy s) (hyy' s) hl
    exact ⟨⟨_, _, h1, h2⟩, rfl⟩
  · refine mem_cubeField.2 ⟨mem_loopField.2 ⟨trivial, fun hs => ?_⟩, fun i hi => ?_,
      fun ⟨i, hi⟩ => ?_⟩
    · have h1 : y s = 1 := by
        change phase 2 s • (1 : A) = 1
        rw [(hloop s hs).1, one_smul]
      have h2 : y' s = 1 := by
        change phase (-2) s • (1 : A) = 1
        rw [(hloop s hs).2, one_smul]
      have h3 : Z t s = (1, 1) := by
        change iter S (c t) (c' t) (y s) (y' s) l = _
        rw [h1, h2, iter_triv (hc t)]
      change (Z t s).1 - 1 = 0
      rw [h3, sub_self]
    · have h1 : c t i = -1 := by
        change phase 1 (t i) = -1
        rw [show t i = 1 from hi, phase_one_one]
      exact (iter_mem hS (hy s) (hy' s) (hc t) (hyy s) (hyy' s) hl (hJ i) (hmem i) h1 (he i)).1
    · have h1 : c t i = 1 := by
        change phase 1 (t i) = 1
        rw [show t i = 0 from hi, phase_zero]
      have h3 : Z t s = (1, 1) :=
        iter_face hS (hy s) (hy' s) (hc t) (hyy s) (hyy' s) hl (hmem i) h1
      change (Z t s).1 - 1 = 0
      rw [h3, sub_self]
  · exact iter_corner hS (hy s) (hy' s) (hc _) (hyy s) (hyy' s) hl fun i => phase_one_one

/-- If the algebra has the vanishing property, then the loop at the corner is null-homotopic. -/
theorem Ghost.exists_loop_homotopy {ι : Type} [Finite ι] {A : Type u} [CStarAlgebra A]
    (H : Ghost ι A) {S : ι → Switch A} (hS : Disjointed S) {J : ι → NonUnitalStarSubalgebra ℂ A}
    (hJ : ∀ i, IsCIdeal (J i)) (he : ∀ i, (S i).e ∈ J i) :
    ∃ (l : List ι) (V : C(I × I, A)), (∀ i, i ∈ l) ∧ (∀ p, IsUnit (V p)) ∧ (∀ s, V (0, s) = 1) ∧
      (∀ t, V (t, 0) = 1) ∧ (∀ t, V (t, 1) = 1) ∧ (∀ p i, V p - 1 ∈ J i) ∧
      ∀ s, V (1, s) = 1 + (l.map fun i => (S i).e).prod * (phase 2 s • 1 - 1) := by
  obtain ⟨l, z, hl, hz, hcorner⟩ := exists_cube hS hJ he
  have hL : IsField (loopField fun _ : Unit => (⊤ : NonUnitalStarSubalgebra ℂ A)) :=
    IsField.loop ⟨fun _ => isCIdeal_top, fun _ => .of_forall fun _ => le_rfl⟩
  obtain ⟨W, hW, hW0, hW1⟩ := H (I × Unit) _ J hL hJ z hz
  have hWm := fun p => NonUnitalStarAlgebra.mem_inf.1 (hW.mem p)
  have hWb : ∀ t s, s = 0 ∨ s = 1 → W (t, (s, ())) = 1 := fun t s hs =>
    sub_eq_zero.1 ((mem_loopField.1 (hWm (t, (s, ()))).1).2 hs)
  exact ⟨l, W.comp ⟨fun p => (p.1, (p.2, ())), by fun_prop⟩, hl, fun p => hW.unit _,
    fun s => hW0 (s, ()), fun t => hWb t 0 (.inl rfl), fun t => hWb t 1 (.inr rfl),
    fun p i => mem_iInf'.1 (hWm (p.1, (p.2, ()))).2 i, fun s => (hW1 _).trans (hcorner s ())⟩

end TruthMines.Results.ComplexityRankValues
