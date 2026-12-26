module

public import TruthMines.Results.DeligneEulerSums.Action

/-!
# Two simultaneous path displacements

The path to the extra endpoint changes by a second cocycle for the
same action on based loops as the path to the tangential endpoint at 1.
The filtration used here requires *both* displacements to vanish below
a given weight.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.DeligneEulerSums

open TruthMines.Core.NumberTheory.Transcendence.Curves Series
open TruthMines.Core.NumberTheory.Transcendence.MixedTate.Hoffman Actor

variable {A : Series₂} {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    {reflFlag : Bool} {r : Actor A Γ reflFlag} {n m d e : ℕ} {a b : ℂ} {s t : Γ}

/-- The embedded Magnus series of a displacement, with constant term removed. -/
structure Shift (r : Actor A Γ reflFlag) where
  D : Γ → Series₂
  aug_zero (s : Γ) : aug (D s) = 0
  identity : D 1 = 0
  law (s t : Γ) : D (s*t) - D s = (1+D s) * r.act r.ι s (D t)

namespace Shift

/-- The displacement of the ordinary associator. -/
def ordinaryShift (r : Actor A Γ reflFlag) : Shift r where
  D := r.Δ r.ι
  aug_zero := r.aug_Δ _
  identity := r.Δ_one _
  law := r.extend_right _

variable (k : Shift r)

/-- The orbit coordinate of a transport from the first tangent. -/
def point (B : Series₂) (s : Γ) : Series₂ := B * r.ψ (1+k.D s)

@[simp] theorem point_one (B : Series₂) : k.point B 1 = B := by
  simp [point, k.identity]

theorem first (s) : (k.D s).OrderGE 1 := orderGE_one.mpr (k.aug_zero s)

/-- Simultaneous vanishing below weight `n`. -/
structure Level (n : ℕ) (s : Γ) : Prop where
  ia : r.IA n s
  ord : (k.D s).OrderGE n

theorem point_diff (B : Series₂) (s t) :
    k.point B s - k.point B t = B * r.ψ (k.D s - k.D t) := by
  rw [point, point, ← mul_sub, ← map_sub, add_sub_add_left_eq_sub]

theorem initial {B : Series₂} (hB : aug B = 1) (hs : (k.D s).OrderGE n)
    {w : List Bool} (hw : w.length ≤ n) :
    k.point B s w - B w = period ^ w.length * k.D s w := by
  have eq := k.point_diff B s 1
  rw [k.point_one, k.identity, sub_zero] at eq
  rw [← Series.sub_apply, eq, leading_apply r.augPsi period r.ψ_leading hs hB hw]

theorem translate (hs : k.Level n s) (ht : (k.D t).OrderGE m) :
    (k.D (s*t) - k.D t - k.D s).OrderGE (n+m) := by
  have dif : (r.act r.ι s (k.D t) - k.D t).OrderGE (n+m) :=
    high_iff.mp (difference_length sees_all (r.augAct r.ι s) aug_id
      (near hs.ia.ker (hs.ia.map _)) ht)
  rw [sub_right_comm, k.law, add_mul, one_mul, add_sub_right_comm]
  exact dif.add (hs.ord.mul (ht.alg _ (r.augAct _ _)))

theorem top (hs : k.Level n s) (t) :
    (k.D (s*t) - k.D t - k.D s).OrderGE (n+1) :=
  k.translate hs (k.first t)

theorem div_level (hi : r.IA n (s/t)) (h : (k.D s - k.D t).OrderGE n) :
    k.Level n (s/t) := by
  induction n with
  | zero => exact ⟨hi, orderGE_zero _⟩
  | succ n ih =>
    have step := k.top (ih (hi.mono (by omega)) (h.mono (by omega))) t
    rw [div_mul_cancel] at step
    exact ⟨hi, extend_order' step h⟩

namespace Level
variable {k}

theorem one (k : Shift r) (n) : k.Level n 1 :=
  ⟨r.ia_one, by rw [k.identity]; simp⟩

theorem mono (hs : k.Level n s) (hm : m ≤ n) : k.Level m s :=
  ⟨hs.ia.mono hm, hs.ord.mono hm⟩

theorem change (hs : k.Level n s) (t) : (k.D (s*t) - k.D t).OrderGE n :=
  extend_order ((k.top hs t).mono (by omega)) hs.ord

theorem mul (hs : k.Level n s) (ht : k.Level n t) : k.Level n (s*t) :=
  ⟨hs.ia.mul ht.ia, extend_order (hs.change _) ht.ord⟩

theorem pow (hs : k.Level n s) (i : ℕ) : k.Level n (s^i) := by
  induction i with
  | zero => rw [pow_zero]; exact one _ _
  | succ i ih => rw [pow_succ]; exact ih.mul hs

theorem apply_mul (hs : k.Level n s) (t) {w : List Bool} (hw : w.length ≤ n) :
    k.D (s*t) w = k.D t w + k.D s w := by
  rw [add_comm, ← sub_eq_iff_eq_add, ← Series.sub_apply]
  exact agree (k.top hs t) (by omega)

theorem apply_pow (hs : k.Level n s) (i : ℕ) {w : List Bool} (hw : w.length ≤ n) :
    k.D (s^i) w = i * k.D s w := by
  induction i with
  | zero => simp [k.identity]
  | succ i ih => rw [pow_succ', hs.apply_mul _ hw, ih, Nat.cast_succ, add_mul, one_mul]

theorem orbit (hs : k.Level n s) {B : Series₂} (hB : aug B = 1) (t)
    {w : List Bool} (hw : w.length ≤ n) :
    k.point B (s*t) w = k.point B t w + period ^ w.length * k.D s w := by
  rw [add_comm, ← sub_eq_iff_eq_add, ← Series.sub_apply, k.point_diff,
    leading_apply r.augPsi period r.ψ_leading (hs.change _) hB hw,
    agree (k.top hs t) (by omega)]

theorem bracket (hs : k.Level n s) (ht : k.Level m t) : k.Level (n+m) (comm s t) := by
  have step := (k.translate hs ht.ord).sub ((k.translate ht hs.ord).mono (by omega : n+m ≤ m+n))
  apply k.div_level (hs.ia.comm_add ht.ia)
  convert step using 1
  abel

theorem raise (hs : k.Level n s) :
    k.Level (n+1) ((r.g*s)/(s^(5^n)*r.g)) := by
  apply k.div_level hs.ia.raise
  intro w hw
  rw [Series.sub_apply, (hs.pow (5^n)).apply_mul _ (by omega), ← sub_sub, ← Series.sub_apply,
    k.law, leading_apply (r.augAct _ _) 5 (r.act_g_leading _) hs.ord
      (by simp [k.aug_zero]) (by omega), hs.apply_pow _ (by omega)]
  rcases (Nat.lt_succ_iff.mp hw).lt_or_eq with h|h
  · simp [hs.ord w h]
  · simp [h]

end Level

variable {k}

theorem correction (hs : k.Level n s)
    (h : Layer n d (2*a) (r.Δ r.ι s)) (hn : 0 < n)
    (g : Layer m e b (k.D t)) :
    Layer (n+m) (d+e) (2*(a*b)) (k.D (s*t) - k.D s - k.D t - k.D s * k.D t) := by
  rw [k.law, sub_sub, ← one_add_mul, ← mul_sub, ← mul_assoc]
  exact (Layer.inertia hs.ia.ker h hn g).left (by simp [k.aug_zero])

theorem bracket_error (hs : k.Level n s) (ht : k.Level m t)
    (h : Layer n d (2*a) (r.Δ r.ι s)) (g : Layer m e (2*b) (r.Δ r.ι t))
    (hf : Layer n d a (k.D s)) (hg : Layer m e b (k.D t)) (hn : 0 < n) (hm : 0 < m) :
    Layer (n+m) (d+e) (2*(a*b))
      (k.D (comm s t) - (k.D s * k.D t - k.D t * k.D s)) := by
  have c := correction hs h hn hg
  have c' := correction ht g hm hf
  rw [Nat.add_comm m, Nat.add_comm e, mul_comm b] at c'
  apply (c.sub c').congr
  have step := k.top (hs.bracket ht) (t*s)
  rw [Actor.comm, div_mul_cancel] at step
  convert step.neg using 1
  unfold Actor.comm
  abel

end Shift

/-- An arithmetic element with a specified leading word on the endpoint path.
At the same bidegree the displacement on the path to 1 is even. -/
structure Test (k : Shift r) (u : List Bool) (a : ℂ) (s : Γ) : Prop where
  level : k.Level u.length s
  positive : 0 < u.length
  nz : a ≠ 0
  path : Pivot u a (k.D s)
  even : Layer u.length (u.count true) (2*a) (r.Δ r.ι s)

theorem Test.bracket {k : Shift r} {u v : List Bool}
    (hs : Test k u a s) (ht : Test k v b t) (lt : u ++ v < v ++ u) :
    Test k (u ++ v) (a*b) (comm s t) where
  level := by rw [List.length_append]; exact hs.level.bracket ht.level
  positive := by rw [List.length_append]; exact Nat.add_pos_left hs.positive _
  nz := mul_ne_zero hs.nz ht.nz
  path := by
    have hg := ht.path.mul hs.path
    rw [mul_comm b] at hg
    have hp := (hs.path.mul ht.path).sub_later hg lt (by simp [add_comm]) (by simp [add_comm])
    have h := Shift.bracket_error hs.level ht.level hs.even ht.even hs.path.layer ht.path.layer
      hs.positive ht.positive
    rw [← List.length_append, ← List.count_append] at h
    simpa using hp.add_even h
  even := by
    let j := Shift.ordinaryShift r
    have lu : j.Level u.length s := ⟨hs.level.ia, hs.level.ia.map _⟩
    have lv : j.Level v.length t := ⟨ht.level.ia, ht.level.ia.map _⟩
    have h := Shift.bracket_error lu lv hs.even ht.even hs.even.half ht.even.half
      hs.positive ht.positive
    have p := hs.even.mul ht.even.half
    have q := ht.even.mul hs.even.half
    rw [mul_assoc] at p
    rw [Nat.add_comm v.length, Nat.add_comm (v.count true), mul_assoc, mul_comm b] at q
    rw [List.length_append, List.count_append]
    change Layer _ _ _ (j.D (comm s t))
    simpa [j, Shift.ordinaryShift] using h.add (p.sub q)

end TruthMines.Results.DeligneEulerSums
