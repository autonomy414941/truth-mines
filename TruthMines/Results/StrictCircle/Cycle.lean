module

public import TruthMines.Core.Combinatorics.Pentagon
public import TruthMines.Results.StrictCircle.Median
public import TruthMines.Results.StrictCircle.Gap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On a conditional fiber the completions are independent. If the
ordinary close-pair law has small entropy loss, then the two-step
shifts also have large mass there. Compare median offsets around
the alternating cycle of ten shifts. -/

@[expose] public noncomputable section

open scoped Classical
open Finset TruthMines.Core.Combinatorics.Pentagon
namespace TruthMines.Results.StrictCircle

abbrev Far (a b : Site) := a+2 = b ∨ b+2 = a

theorem far_not_close : ∀ a b, Far a b → ¬Close a b := by decide
theorem not_both : ∀ a b : Site, a+2 = b → b+2 ≠ a := by decide

def orient (a b : Site) (x : ℝ) : ℝ := if a+2 = b then x else -x

def Miss (a b : Site) (x y : ℝ) : Prop := Far a b ∧ orient a b y ≤ orient a b x

def flag (P : Prop) : ℝ := if P then 1 else 0

theorem flag_nonneg (P : Prop) : 0 ≤ flag P := by unfold flag; split <;> norm_num

theorem flag_le_one (P : Prop) : flag P ≤ 1 := by unfold flag; split <;> norm_num

theorem mass_cross {f g : Site → ℝ} (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (e : 1000000 * gap (fun a b => f a * g b) ≤ walk (fun a b => f a * g b)) (a b : Site) :
    walk (fun i j => f i * g j) ≤ 60 * (f a * g b) := by
  let h (i j : Site) := f i * g j
  have hh (i j) : 0 ≤ h i j := mul_nonneg (hf _) (hg _)
  have p := walk_nonneg (h := h) fun _ _ _ => hh _ _
  rcases p.eq_or_lt with q|q
  · change walk h ≤ 60 * h a b
    rw [← q]
    exact mul_nonneg (by norm_num) (hh _ _)
  obtain ⟨c,ha,hb⟩ := common a b
  have r := mul_le_mul (balanced hh e ha) (balanced hh e (close_symm _ _ hb))
    p (mul_nonneg (by norm_num) (hh _ _))
  have s := mul_le_mul_of_nonneg_left (walk_single hh (a := c) (b := c) (.inl rfl)) (hh a b)
  apply (mul_le_mul_iff_left₀ q).mp
  change walk h * walk h ≤ 60 * h a b * walk h
  have t : 2*h a c*(2*h c b) = 4*(h a b*h c c) := by unfold h; ring
  linarith only [r,s,t]

variable {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]

def hits (s t : Site → Finset I) (f g : Site → I → ℝ) (a b : Site) :=
  Finset.expect univ fun i => Finset.expect univ fun j => bit (s a) i * bit (t b) j * flag (Miss a b (f a i) (g b j))

omit [Nonempty I] in
theorem hits_nonneg (s t : Site → Finset I) (f g : Site → I → ℝ) (a b : Site) :
    0 ≤ hits s t f g a b := Finset.expect_nonneg (s := univ) fun _ _ => Finset.expect_nonneg (s := univ) fun _ _ =>
  mul_nonneg (mul_nonneg (bit_nonneg _ _) (bit_nonneg _ _)) (flag_nonneg _)

omit [Nonempty I] in
private theorem hits_rectangle {s t : Site → Finset I} {f g : Site → I → ℝ} {a b : Site}
    {u v : Finset I} (su : u ⊆ s a) (tv : v ⊆ t b)
    (comp : ∀ i ∈ u, ∀ j ∈ v, Miss a b (f a i) (g b j)) :
    mass u * mass v ≤ hits s t f g a b := by
  rw [mass_av,mass_av,Finset.expect_mul]
  apply Finset.expect_le_expect
  intro i _
  rw [Finset.mul_expect]
  apply Finset.expect_le_expect
  intro j _
  by_cases hu : i ∈ u
  · by_cases hv : j ∈ v
    · simp [flag,bit,hu,hv,su hu,tv hv,comp i hu j hv]
    simp only [bit,ite_eq_right hv,mul_zero]
    exact mul_nonneg (mul_nonneg (bit_nonneg _ _) (bit_nonneg _ _)) (flag_nonneg _)
  simp only [bit,ite_eq_right hu,zero_mul]
  exact mul_nonneg (mul_nonneg (bit_nonneg _ _) (bit_nonneg _ _)) (flag_nonneg _)

omit [Nonempty I] in
private theorem median_hit (s t : Site → Finset I) (f g : Site → I → ℝ) :
    ∃ a b, mass (s a) * mass (t b) ≤ 4 * hits s t f g a b := by
  choose x hx kx using fun i => median_mass (s i) (f i)
  choose y hy ky using fun i => median_mass (t i) (g i)
  obtain ⟨i,_,hi⟩ := exists_max_image univ x univ_nonempty
  obtain ⟨j,_,hj⟩ := exists_max_image univ y univ_nonempty
  rcases le_total (y j) (x i) with e|e
  · let b := i+2
    have h : y b ≤ x i := (hj _ (mem_univ _)).trans e
    have p := mul_le_mul (hx i) (ky b) (mass_nonneg _) ((mass_nonneg _).trans (hx i))
    have q := hits_rectangle (s := s) (t := t) (f := f) (g := g) (a := i) (b := b)
      (filter_subset (fun z => x i ≤ f i z) (s i)) (filter_subset (fun z => g b z ≤ y b) (t b))
      (fun z hz w hw => ⟨.inl rfl, by
        simpa [orient,show i+2=b from rfl] using
          ((mem_filter.mp hw).2.trans (h.trans (mem_filter.mp hz).2))⟩)
    exact ⟨i,b,by linarith only [p,q]⟩
  · let a := j+2
    have h : x a ≤ y j := (hi _ (mem_univ _)).trans e
    have ne := not_both j a rfl
    have p := mul_le_mul (kx a) (hy j) (mass_nonneg _) ((mass_nonneg _).trans (kx a))
    have q := hits_rectangle (s := s) (t := t) (f := f) (g := g) (a := a) (b := j)
      (filter_subset (fun z => f a z ≤ x a) (s a)) (filter_subset (fun z => y j ≤ g j z) (t j))
      (fun z hz w hw => ⟨.inr rfl, by
        simpa [orient,ne] using
          ((mem_filter.mp hz).2.trans (h.trans (mem_filter.mp hw).2))⟩)
    exact ⟨a,j,by linarith only [p,q]⟩

omit [Nonempty I] in
theorem cycle_bound (s t : Site → Finset I) (f g : Site → I → ℝ) :
    walk (fun i j => mass (s i) * mass (t j)) ≤
      1000000 * gap (fun i j => mass (s i) * mass (t j)) + 240 * ∑ a, ∑ b, hits s t f g a b := by
  have v := hits_nonneg s t f g
  rcases le_total (walk (fun i j => mass (s i) * mass (t j)))
      (1000000 * gap (fun i j => mass (s i) * mass (t j))) with e|e
  · exact e.trans (le_add_of_nonneg_right (mul_nonneg (by norm_num)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => v _ _)))
  obtain ⟨a,b,h⟩ := median_hit s t f g
  have p := mass_cross (f := fun i => mass (s i)) (g := fun j => mass (t j))
    (fun _ => mass_nonneg _) (fun _ => mass_nonneg _) e a b
  have q := single_le_sum (f := fun i => ∑ j, hits s t f g i j)
    (fun _ _ => sum_nonneg fun _ _ => v _ _) (mem_univ a)
  have r := single_le_sum (f := hits s t f g a) (fun _ _ => v _ _) (mem_univ b)
  have z := gap_nonneg (h := fun i j => mass (s i) * mass (t j))
    (fun _ _ => mul_nonneg (mass_nonneg _) (mass_nonneg _))
  linarith only [h,p,q,r,z]

end TruthMines.Results.StrictCircle
