module

public import TruthMines.DiffusionSingularity.Cone
public import Mathlib.Data.List.Count
public import Mathlib.Algebra.BigOperators.Group.List.Basic

@[expose] public noncomputable section

namespace TruthMines.DiffusionSingularity

/-! A complex is a list of species with repetitions. Its stoichiometric
coefficient is the number of occurrences. One record encodes both
orientations of one reversible reaction. -/

variable {J : Type} [DecidableEq J] {Ω : Type}

def mono {R : Type} [CommMonoid R] (x : J → R) (u : List J) : R := (u.map x).prod

omit [DecidableEq J] in
lemma mono_append {R : Type} [CommMonoid R] (x : J → R) (u v : List J) :
    mono x (u ++ v) = mono x u * mono x v := by simp [mono]

omit [DecidableEq J] in
lemma mono_replicate {R : Type} [CommMonoid R] (x : J → R) (n : ℕ) (j : J) :
    mono x (List.replicate n j) = x j ^ n := by simp [mono]

structure Exchange (J : Type) where
  src : List J
  dst : List J
  forward : ℝ
  reverse : ℝ

namespace Exchange

def balanced (r : Exchange J) (e : J → ℝ) : Prop :=
  0 < r.forward ∧ 0 < r.reverse ∧
    r.forward * mono e r.src = r.reverse * mono e r.dst

def force (r : Exchange J) (x : J → ℝ) (i : J) : ℝ :=
  (r.forward * mono x r.src - r.reverse * mono x r.dst) *
    ((r.dst.count i : ℝ) - r.src.count i)

def attach (r : Exchange J) (v : List J) (c : ℝ) : Exchange J :=
  ⟨v ++ r.src, v ++ r.dst, c*r.forward, c*r.reverse⟩

omit [DecidableEq J] in
lemma attach_balanced {r : Exchange J} {e : J → ℝ} (h : r.balanced e)
    (v : List J) {c : ℝ} (hc : 0 < c) : (r.attach v c).balanced e := by
  refine ⟨mul_pos hc h.1, mul_pos hc h.2.1, ?_⟩
  simp only [attach, mono_append]
  rw [mul_mul_mul_comm, h.2.2, mul_mul_mul_comm]

lemma attach_force (r : Exchange J) (v : List J) (c : ℝ) (x : J → ℝ) (i : J) :
    (r.attach v c).force x i = (c * mono x v) * r.force x i := by
  simp only [force, attach, mono_append, List.count_append, Nat.cast_add]
  ring

end Exchange

def field (L : List (Exchange J)) (x : J → ℝ) (i : J) :=
  (L.map (fun r => r.force x i)).sum

def Detailed (L : List (Exchange J)) (e : J → ℝ) : Prop :=
  (∀ i, 0 < e i) ∧ ∀ r ∈ L, r.balanced e

lemma field_append (L M : List (Exchange J)) (x : J → ℝ) (i : J) :
    field (L ++ M) x i = field L x i + field M x i := by simp [field]

lemma field_attach (L : List (Exchange J)) (v : List J) (c : ℝ) (x : J → ℝ) (i : J) :
    field (L.map (fun r => r.attach v c)) x i = c * mono x v * field L x i := by
  induction L with
  | nil => simp [field]
  | cons r rs ih =>
    simp only [field, List.map_cons, List.sum_cons, Exchange.attach_force] at *
    rw [ih, mul_add]

omit [DecidableEq J] in
lemma mono_scaled (x : J → ℝ) (s : ℝ) (l : List J) :
    mono (fun j => s*x j) l = s^l.length * mono x l := by
  induction l with
  | nil => simp [mono]
  | cons j l ih =>
    simp only [mono, List.map_cons, List.prod_cons, List.length_cons, pow_succ] at *
    rw [ih]
    ring

lemma field_scaled {L : List (Exchange J)} {n : ℕ}
    (h : ∀ r ∈ L, r.src.length = n ∧ r.dst.length = n) (x : J → ℝ) (s : ℝ) (i : J) :
    field L (fun j => s*x j) i = s^n * field L x i := by
  induction L with
  | nil => simp [field]
  | cons r rs ih =>
    obtain ⟨h₁,h₂⟩ := h r (List.mem_cons_self ..)
    specialize ih fun t ht => h t (List.mem_cons_of_mem _ ht)
    simp only [field, List.map_cons, List.sum_cons] at *
    rw [ih, mul_add, Exchange.force, Exchange.force, mono_scaled, mono_scaled, h₁, h₂]
    ring

end TruthMines.DiffusionSingularity
