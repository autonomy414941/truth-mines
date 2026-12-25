module

public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-! Local coordinates for paperfolding words. Only the first two bits at and
above the valuation are needed. We use the sign bit convention that false
means +1. -/

@[expose] public noncomputable section

namespace TruthMines.Results.StrictStability

abbrev Z := ℤ_[2]

def Near (k : ℕ) (x y : Z) := (2 : Z)^k ∣ x - y

variable {i j k : ℕ} {a b x y z u v : Z}

namespace Near

@[refl] theorem refl (k : ℕ) (x : Z) : Near k x x := by simp [Near]

@[symm] theorem symm (h : Near k x y) : Near k y x := by
  simpa [Near, neg_sub] using dvd_neg.mpr h

theorem trans (h : Near k x y) (g : Near k y z) : Near k x z := by
  unfold Near at *
  convert dvd_add h g using 1
  abel

theorem lower (h : Near k x y) (hj : j ≤ k) : Near j x y :=
  dvd_trans (pow_dvd_pow _ hj) h

theorem add (h : Near k x y) (g : Near k u v) : Near k (x+u) (y+v) := by
  unfold Near at *
  convert dvd_add h g using 1
  abel

theorem sub (h : Near k x y) (g : Near k u v) : Near k (x-u) (y-v) := by
  unfold Near at *
  convert dvd_sub h g using 1
  abel

theorem mul (h : Near k x y) (c : Z) : Near k (c*x) (c*y) := by
  unfold Near at *
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right h _

theorem add_right (h : Near k x y) (a : Z) : Near k (x+a) (y+a) :=
  h.add (.refl _ _)

theorem sub_right (h : Near k x y) (a : Z) : Near k (x-a) (y-a) :=
  h.sub (.refl _ _)

theorem shift (k : ℕ) (x c : Z) : Near k (x + 2^k*c) x := by
  simp [Near]

theorem appr (k : ℕ) (x : Z) : Near k x (x.appr k) := by
  simpa [Near, Ideal.mem_span_singleton] using PadicInt.appr_spec k x

theorem zero : Near k x 0 ↔ (2 : Z)^k ∣ x := by simp [Near]

theorem of_int {m n : ℤ} : Near k m n ↔ (2 : ℤ)^k ∣ m - n := by
  simpa [Near] using PadicInt.pow_p_dvd_int_iff (p := 2) k (m-n)

theorem of_nat {m n : ℕ} : Near k m n ↔ m ≡ n [MOD 2^k] := by
  rw [← Int.natCast_modEq_iff, Int.modEq_comm, Int.modEq_iff_dvd]
  simpa using (of_int (k := k) (m := m) (n := n))

theorem val (hx : x ≠ 0) : Near k x 0 ↔ k ≤ x.valuation := by
  simpa [Near, Ideal.mem_span_singleton] using
    PadicInt.mem_span_pow_iff_le_valuation x hx k

theorem all (h : ∀ k, Near k x y) : x = y := by
  by_contra hn
  have hh := (val (k := (x-y).valuation+1) (sub_ne_zero.mpr hn)).mp
    (by simpa [Near] using h ((x-y).valuation+1))
  omega

end Near

def sgn (e : Bool) : Z := if e then -1 else 1

@[simp] theorem sgn_false : sgn false = 1 := rfl
@[simp] theorem sgn_true : sgn true = -1 := rfl
@[simp] theorem sgn_not (e : Bool) : sgn (!e) = -sgn e := by cases e <;> simp
@[simp] theorem sgn_xor (e f : Bool) : sgn (e ^^ f) = sgn e * sgn f := by
  cases e <;> cases f <;> simp

/-- The oriented cylinder at level j. -/
def Dir (j : ℕ) (e : Bool) (x : Z) := Near (j+2) x (2^j * sgn e)

variable {e f : Bool}

namespace Dir

theorem model (j : ℕ) (e : Bool) : Dir j e (2^j * sgn e) := .refl _ _

theorem move (h : Dir j e x) (g : Near (j+2) y x) : Dir j e y := g.trans h

theorem form (h : Dir j e x) : ∃ t : Z, x = 2^j * (sgn e + 4*t) := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t, by rw [pow_add] at ht; linear_combination ht⟩

theorem of_form (j : ℕ) (e : Bool) (t : Z) :
    Dir j e (2^j * (sgn e + 4*t)) := by
  refine ⟨t, ?_⟩
  ring

theorem close (h : Dir j e x) : Near j x 0 := by
  obtain ⟨t, ht⟩ := h.form
  exact Near.zero.mpr ⟨_, ht⟩

theorem odd (h : Dir j e x) : Near (j+1) x (2^j) := by
  obtain ⟨t, ht⟩ := h.form
  rw [ht]
  cases e
  · exact ⟨2*t, by simp; ring⟩
  · exact ⟨2*t-1, by simp; ring⟩

theorem strict (h : Dir j e x) : ¬Near (j+1) x 0 := by
  intro g
  have hn := Near.zero.mp (h.odd.symm.trans g)
  have hn' : (2:Z)^j * 2 ∣ 2^j * 1 := by simpa [pow_succ] using hn
  have ht := (mul_dvd_mul_iff_left (pow_ne_zero j (by norm_num : (2:Z) ≠ 0))).mp hn'
  have hu : (2:ℤ)^1 ∣ 1 := (PadicInt.pow_p_dvd_int_iff (p := 2) 1 1).mp (by simpa)
  norm_num at hu

theorem ne (h : Dir j e x) : x ≠ 0 := by
  rintro rfl
  exact h.strict (.refl _ _)

theorem level (h : Dir j e x) : x.valuation = j := by
  have ha := (Near.val h.ne).mp h.close
  have hb := mt (Near.val h.ne).mpr h.strict
  omega

theorem unique (h : Dir j e x) (g : Dir i f x) : j = i ∧ e = f := by
  have hij := h.level.symm.trans g.level
  subst i
  have hh : Near (j+2) (2^j * sgn e) (2^j * sgn f) := Near.trans (Near.symm h) g
  unfold Near at hh
  rw [pow_add, ← mul_sub, mul_dvd_mul_iff_left (pow_ne_zero j (by norm_num : (2 : Z) ≠ 0))] at hh
  refine ⟨rfl, ?_⟩
  have hd : ¬ (4 : Z) ∣ (2 : Z) := by
    intro ht
    have hu := (PadicInt.pow_p_dvd_int_iff (p := 2) 2 2).mp (by norm_num; exact ht)
    norm_num at hu
  cases e <;> cases f <;> norm_num at hh ⊢ <;> contradiction

theorem exists_dir (hx : x ≠ 0) : ∃ j e, Dir j e x := by
  let j := x.valuation
  obtain ⟨t, ht⟩ := Near.zero.mp ((Near.val hx).mpr (le_refl j))
  have nod : ¬(2:Z) ∣ t := by
    rintro ⟨u, hu⟩
    have hh : Near (j+1) x 0 := Near.zero.mpr ⟨u, by rw [ht, hu, pow_succ, mul_assoc]⟩
    exact Nat.not_succ_le_self _ ((Near.val hx).mp hh)
  have h := Near.appr 2 t
  have hn := t.appr_lt 2
  have hh : (2:Z)^2 ∣ t - t.appr 2 := h
  generalize he : t.appr 2 = n at hh hn
  interval_cases n
  · exact False.elim (nod (by simpa using dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hh))
  · obtain ⟨u,hu⟩ := hh
    refine ⟨j,false,u,?_⟩
    simp only [Nat.cast_one] at hu
    rw [ht, pow_add, sgn_false]
    linear_combination (2:Z)^j * hu
  · have hh' : (2:Z) ∣ t - 2 := by
      simpa using dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hh
    exact False.elim (nod (by simpa using dvd_add hh' (dvd_refl (2:Z))))
  · obtain ⟨u,hu⟩ := hh
    refine ⟨j,true,u+1,?_⟩
    norm_num at hu
    rw [ht, pow_add, sgn_true]
    linear_combination (2:Z)^j * hu

theorem flip (h : Dir j e x) (g : Dir i f y) (r : ℕ) (hj : j+1=i+r) :
    Dir j (!e) (x+2^r*y) := by
  have hy : Near (j+2) (2^r*y) (2^(j+1)) := by
    have hv := g.odd
    rw [show j+2=r+(i+1) by omega, show j+1=r+i by omega, pow_add _ r i]
    unfold Near at hv ⊢
    rw [pow_add _ r (i+1), ← mul_sub]
    exact mul_dvd_mul_left _ hv
  refine Dir.move ?_ (Near.add h hy)
  cases e
  · exact ⟨1,by simp; ring⟩
  · exact ⟨0,by simp; ring⟩

theorem steady (h : Dir j e x) (g : Dir i f y) (r : ℕ) (hj : j+2 ≤ i+r) :
    Dir j e (x+2^r*y) := by
  refine h.move ?_
  have hdiv := Near.zero.mp g.close
  simpa [Near] using dvd_trans (pow_dvd_pow (2:Z) (show j+2 ≤ r+i by omega))
    (show (2:Z)^(r+i) ∣ 2^r*y by rw [pow_add]; exact mul_dvd_mul_left _ hdiv)

end Dir

end TruthMines.Results.StrictStability
