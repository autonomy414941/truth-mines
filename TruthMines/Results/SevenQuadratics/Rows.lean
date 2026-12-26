module

public import TruthMines.Results.SevenQuadratics.Counting
public import Mathlib.Tactic.FinCases

/-! Integer row identities that also apply over residue rings with zero divisors. -/

@[expose] public section

open Matrix Finset
open scoped Classical
noncomputable section

namespace TruthMines.Results.SevenQuadratics

variable {R : Type} [CommRing R] (Q : Form)

@[simp] lemma row_L (i : I) (x : V R) : row (L i) x = x i := by
  simp [row, L, Pi.single_apply, ite_mul]

lemma row_add (l : V ℤ) (x y : V R) : row l (x+y) = row l x + row l y := by
  simp [row, mul_add, sum_add_distrib]

lemma row_sub (l : V ℤ) (x y : V R) : row l (x-y) = row l x - row l y := by
  simp [row, mul_sub, sum_sub_distrib]

lemma row_smul (l : V ℤ) (c : R) (x : V R) : row l (c • x) = c * row l x := by
  simp [row, mul_sum, mul_left_comm]

lemma row_reconstruct (M : Matrix I I ℤ) (v : V ℤ) (x : V R) :
    (M.det : R) * row v x =
      ∑ i, ((v ᵥ* M.adjugate) i : R) * row (M i) x := by
  have he : v ᵥ* M.adjugate ᵥ* M = M.det • v := by
    rw [vecMul_vecMul, adjugate_mul, vecMul_smul, vecMul_one]
  unfold row
  simp only [mul_sum]
  rw [sum_comm (s := (univ : Finset I)) (t := (univ : Finset I))]
  refine sum_congr rfl fun j _ ↦ ?_
  have h := congrArg (fun w : V ℤ ↦ (w j : R)) he
  simp only [vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul] at h
  simp_rw [← mul_assoc, ← sum_mul]
  simp only [vecMul, dotProduct, Int.cast_sum, Int.cast_mul]
  rw [h]

lemma frame_reconstruct (l m n v : V ℤ) (x : V R) :
    let M := Q.frame l m n
    let c := v ᵥ* M.adjugate
    (M.det : R) * row v x =
      (c 0 : R) * row l x + (c 1 : R) * row m x + (c 2 : R) * row n x +
      (c 3 : R) * row Q.a x + (c 4 : R) * row Q.b x := by
  dsimp only
  rw [row_reconstruct, Fin.sum_univ_five]
  rfl

lemma frame_fiber {l m n : V ℤ} {x y : V R}
    (hl : row l x = row l y) (hm : row m x = row m y) (hn : row n x = row n y)
    (ha : row Q.a x = row Q.a y) (hb : row Q.b x = row Q.b y) (i : I) :
    ((Q.frame l m n).det : R) * x i = ((Q.frame l m n).det : R) * y i := by
  rw [← row_L i x, ← row_L i y, frame_reconstruct, frame_reconstruct, hl, hm, hn, ha, hb]

def Form.kernel (x : V R) : Prop := row Q.a x = 0 ∧ row Q.b x = 0

variable {Q} in
lemma Form.kernel.add {x y : V R} (hx : Q.kernel x) (hy : Q.kernel y) :
    Q.kernel (x + y) := by simp [kernel, row_add, hx.1, hx.2, hy.1, hy.2]

variable {Q} in
lemma Form.kernel.sub {x y : V R} (hx : Q.kernel x) (hy : Q.kernel y) :
    Q.kernel (x - y) := by simp [kernel, row_sub, hx.1, hx.2, hy.1, hy.2]

variable {Q} in
lemma Form.kernel.smul {x : V R} (hx : Q.kernel x) (r : R) :
    Q.kernel (r • x) := by simp [kernel, row_smul, hx.1, hx.2]

abbrev Param (R : Type) := R × V R
abbrev Plane (R : Type) := R × R
abbrev Mat (R : Type) := V R × V R

def liftPair (p : Param R) : Mat R := (p.2, p.1 • p.2)
def Form.proj (i : I) (p : Mat R) : Plane R := (p.1 i, row (Q.N i) p.2)
def Form.obs (i : I) (p : Param R) : Plane R := (p.2 i, p.1 * row (Q.N i) p.2)
def Form.good (p : Param R) : Prop := IsUnit p.1 ∧ Q.kernel p.2

@[simp] lemma proj_liftPair (i : I) (p : Param R) :
    Q.proj i (liftPair p) = Q.obs i p := by simp [Form.proj, liftPair, row_smul, Form.obs]

lemma proj_add (i : I) (x y : Mat R) : Q.proj i (x + y) = Q.proj i x + Q.proj i y := by
  ext <;> simp [Form.proj, row_add]

lemma obs_sub (i : I) (r : R) (x y : V R) :
    Q.obs i (r,x-y) = Q.obs i (r,x) - Q.obs i (r,y) := by
  ext <;> simp [Form.obs, row_sub, mul_sub]

def Form.pc (i j : I) : V ℤ := Q.N j ᵥ* (Q.pair i j).adjugate

def Form.pivot (i j : I) (u v : R) : R :=
  (Q.pc i j 0 : R) * u + (Q.pc i j 1 : R) * v

lemma pivot_identity (i j : I) (x : V R) :
    ((Q.pair i j).det : R) * row (Q.N j) x =
      Q.pivot i j (x i) (x j) + (Q.pc i j 2 : R) * row (Q.N i) x +
      (Q.pc i j 3 : R) * row Q.a x + (Q.pc i j 4 : R) * row Q.b x := by
  simpa only [Form.pair, Form.pivot, Form.pc, row_L] using
    frame_reconstruct Q (L i) (L j) (Q.N i) (Q.N j) x

lemma obs_pivot {p : Param R} (hp : Q.good p) (i j : I) :
    Q.pivot i j (p.2 i) (p.2 j) * p.1 =
      ((Q.pair i j).det : R) * (Q.obs j p).2 - (Q.pc i j 2 : R) * (Q.obs i p).2 := by
  have h := pivot_identity Q i j p.2
  rw [hp.2.1, hp.2.2, mul_zero, mul_zero, add_zero, add_zero] at h
  simp only [Form.obs]
  rw [mul_left_comm _ p.1, mul_left_comm (↑(Q.pc i j 2)) p.1, ← mul_sub, h]
  ring

variable {q : ℕ} [NeZero q]

omit [NeZero q] in
lemma count_coords {α : Type} {s : Finset α} (f : α → V (ZMod q))
    {m : ℕ} (h : ∀ i, #(s.image fun a ↦ f a i) ≤ m) : #(s.image f) ≤ m ^ 5 := by
  calc
    _ ≤ #(Fintype.piFinset fun i ↦ s.image fun a ↦ f a i) := by
      apply card_le_card
      intro v hv
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hv
      exact Fintype.mem_piFinset.mpr fun i ↦ mem_image_of_mem _ ha
    _ = ∏ i, #(s.image fun a ↦ f a i) := Fintype.card_piFinset _
    _ ≤ ∏ _i : I, m := prod_le_prod fun i _ ↦ h i
    _ = m ^ 5 := by simp [I]

lemma count_scaled {α : Type} {s : Finset α} (f : α → V (ZMod q)) {m : ℤ} (hm : m ≠ 0)
    (h : ∀ x ∈ s, ∀ y ∈ s, ∀ i, (m : ZMod q) * f x i = (m : ZMod q) * f y i) :
    #(s.image f) ≤ m.natAbs ^ 5 := by
  apply count_coords
  intro i
  apply count_int_mul hm
  intro a ha b hb
  obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
  exact h x hx y hy i

lemma count_frame {l m n : V ℤ} {s : Finset (V (ZMod q))}
    (hd : (Q.frame l m n).det ≠ 0)
    (h : ∀ x ∈ s, ∀ y ∈ s, row l x = row l y ∧ row m x = row m y ∧ row n x = row n y ∧
      row Q.a x = row Q.a y ∧ row Q.b x = row Q.b y) :
    #s ≤ (Q.frame l m n).det.natAbs ^ 5 := by
  rw [← image_id (s := s)]
  apply count_scaled id hd
  intro x hx y hy
  obtain ⟨hl, hm, hn, ha, hb⟩ := h x hx y hy
  exact frame_fiber Q hl hm hn ha hb

end TruthMines.Results.SevenQuadratics
