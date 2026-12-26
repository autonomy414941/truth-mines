module

public import TruthMines.Results.DeligneEulerSums.Rows
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Finset.Option

/-!
# Density of a simultaneous orbit of endpoint periods

Every finite layer with fixed weight and depth admits independent
translations. Integer powers give an infinite subset on a line.
Interpolation allows arbitrary complex combinations of those lines.
We remove the layer and repeat until only the Tate period remains.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.DeligneEulerSums

open TruthMines.Core.NumberTheory.Transcendence.Curves Series MvPolynomial
open TruthMines.Core.NumberTheory.Transcendence.MixedTate.Hoffman Actor

variable {A : Series₂} {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    {reflFlag : Bool} {r : Actor A Γ reflFlag} {I : Type*}

def values (B : Series₂) (w : I → List Bool) (z : ℂ) : Option I → ℂ
  | none => z
  | some i => B (w i)

namespace Shift

variable (k : Shift r) (B : Series₂) (w : I → List Bool) (p : MvPolynomial (Option I) ℚ)

/-- Coordinates after specialization. -/
def coords (s : Γ) := values (k.point B s) w (r.ι (r.χ s) * period)

def Holds (S : Finset I) (x : I → ℂ) : Prop :=
  ∀ (s : Γ) (y : Option I → ℂ), y none = r.ι (r.χ s) * period →
    (∀ i ∈ S, y (some i) = k.point B s (w i) + x i) → aeval y p = 0

def row (s : Γ) (i : I) := period ^ (w i).length * k.D s (w i)

variable {k B w p} {n : ℕ} {S : Finset I} {x : I → ℂ}

theorem Holds.add_row (h : k.Holds B w p S x) (hb : aug B = 1)
    (len : ∀ i ∈ S, (w i).length ≤ n) {t : Γ} (ht : k.Level n t) (z : ℂ) :
    k.Holds B w p S (fun i => x i + z * k.row w t i) := by
  intro s y hy he
  let v : Option I → ℂ := fun i => i.elim 0 (k.row w t)
  let b := fun i => y i - z*v i
  have H (l : ℕ) : aeval (fun i => b i + l * v i) p = 0 := by
    refine h (t^l*s) _ ?_ ?_
    · simp [b, v, hy, ht.ia.ker]
    intro i hi
    have vi : v (some i) = k.row w t i := rfl
    rw [(ht.pow l).orbit hb s (len i hi), ht.apply_pow _ (len i hi)]
    dsimp only [b]
    simp only [vi, he _ hi, row]
    ring
  have h' := affine_line p b v (Set.range (Nat.cast : ℕ → ℂ))
    (Set.infinite_range_of_injective Nat.cast_injective)
    (by rintro _ ⟨l,rfl⟩; exact H l) z
  simpa only [b, sub_add_cancel] using h'

theorem Holds.rows (h : k.Holds B w p S 0) (hb : aug B = 1)
    (len : ∀ i ∈ S, (w i).length ≤ n) {J : Type*}
    (T : Finset J) (t : J → Γ) (ht : ∀ j, k.Level n (t j)) (c : J → ℂ) :
    k.Holds B w p S (fun i => ∑ j ∈ T, c j * k.row w (t j) i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact h
  | @insert j T hj ih =>
    simp only [Finset.sum_insert hj, add_comm (c j * _)]
    exact ih.add_row hb len (ht j) (c j)

/-- Remove all currently maximal weights and depths at once. -/
theorem Holds.remove (h : k.Holds B w p S 0) (hb : aug B = 1)
    (hi : Function.Injective w) (tests : ∀ i, ∃ a s, Test k (w i) a s)
    (hs : S.Nonempty) : ∃ U, U ⊂ S ∧ k.Holds B w p U 0 := by
  classical
  obtain ⟨i, his, hiw⟩ := S.exists_max_image (fun j => (w j).length) hs
  let n := (w i).length
  let E := S.filter fun j => (w j).length = n
  obtain ⟨l, hle, hld⟩ := E.exists_max_image (fun j => (w j).count true)
    ⟨i, Finset.mem_filter.mpr ⟨his, rfl⟩⟩
  let d := (w l).count true
  let T := E.filter fun j => (w j).count true = d
  have top (j : T) : (w j.val).length = n ∧ (w j.val).count true = d := by
    obtain ⟨a,b⟩ := Finset.mem_filter.mp j.property
    exact ⟨(Finset.mem_filter.mp a).2,b⟩
  refine ⟨S \ T, ⟨Finset.sdiff_subset, fun h' => ?_⟩, ?_⟩
  · have hl := h' (Finset.mem_filter.mp hle).1
    exact (Finset.mem_sdiff.mp hl).2 (Finset.mem_filter.mpr ⟨hle, rfl⟩)
  intro s y hy he
  choose a t ht using fun j : T => tests j.val
  have lvl (j : T) : k.Level n (t j) := by rw [← (top j).1]; exact (ht j).level
  let v (j : T) := (y (some j.val) - k.point B s (w j.val)) / period^n
  obtain ⟨c,hc⟩ := combinations (fun j : T => w j.val) (hi.comp Subtype.val_injective)
    (fun j => k.D (t j)) a (fun j => (ht j).nz) (fun j => (ht j).path)
    (fun i j => (top i).1.trans (top j).1.symm)
    (fun i j => (top i).2.trans (top j).2.symm) v
  apply h.rows hb hiw Finset.univ t lvl c s y hy
  intro j hj
  by_cases hjt : j ∈ T
  · let J : T := ⟨j,hjt⟩
    have eq := hc J
    change ∑ l, c l * k.D (t l) (w j) = (y (some j) - k.point B s (w j)) / period^n at eq
    simp only [row, mul_left_comm (c _) _ (k.D _ _), ← Finset.mul_sum]
    rw [eq, show (w j).length = n from (top J).1, mul_div_cancel₀ _ (pow_ne_zero _ period_ne)]
    ring
  · have fixed (l : T) : k.D (t l) (w j) = 0 := by
      rcases (hiw j hj).lt_or_eq with h|h
      · exact (lvl l).ord _ h
      have hje : j ∈ E := Finset.mem_filter.mpr ⟨hj,h⟩
      have hd : (w j).count true < d := lt_of_le_of_ne (hld j hje)
        (fun heq => hjt (Finset.mem_filter.mpr ⟨hje,heq⟩))
      exact (ht l).path.layer.shallow _ (h.trans (top l).1.symm) (hd.trans_eq (top l).2.symm)
    simpa [row, fixed] using he j (Finset.mem_sdiff.mpr ⟨hj,hjt⟩)

theorem Holds.empty (h : k.Holds B w p ∅ 0) (x : Option I → ℂ) : aeval x p = 0 := by
  let z (m : ℕ) := r.ι (r.χ (r.g^m)) * period
  have inj : Function.Injective z := by
    intro m n e
    unfold z at e
    replace e := mul_right_cancel₀ period_ne e
    simp only [map_pow, r.χ_g, map_ofNat] at e
    have eq : (5:ℕ)^m = (5:ℕ)^n := by exact_mod_cast e
    exact (pow_right_strictMono₀ (by decide : 1 < (5:ℕ))).injective eq
  let b : Option I → ℂ := fun i => i.elim 0 (fun j => x (some j))
  let v : Option I → ℂ := fun i => i.elim 1 (fun _ => 0)
  have he : x = fun i => b i + x none * v i := by
    funext j; cases j <;> simp [b,v]
  have H := affine_line p b v (Set.range z) (Set.infinite_range_of_injective inj)
    (by rintro _ ⟨m,rfl⟩; exact h (r.g^m) _ (by simp [b,v,z]) (by simp)) (x none)
  rwa [← he] at H

/-- Rational polynomials vanishing on the joint orbit vanish identically. -/
theorem dense (hb : aug B = 1) (hi : Function.Injective w)
    (tests : ∀ i, ∃ a s, Test k (w i) a s)
    (horbit : ∀ s, aeval (k.coords B w s) p = 0) : p = 0 := by
  classical
  have force (S : Finset I) (h : k.Holds B w p S 0) :
      ∀ x : Option I → ℂ, aeval x p = 0 := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      rcases S.eq_empty_or_nonempty with hS | hS
      · subst S; exact h.empty
      obtain ⟨U,hu,h'⟩ := h.remove hb hi tests hS
      exact ih U hu h'
  have start : k.Holds B w p p.vars.eraseNone 0 := by
    intro s y ht hy
    rw [← horbit s]
    apply eval₂Hom_congr' rfl _ rfl
    rintro (_|i) hm _
    · exact ht
    · simpa [coords, values] using hy i (Finset.mem_eraseNone.mpr hm)
  apply MvPolynomial.funext
  intro x
  rw [map_zero, ← aeval_eq_eval]
  let F := Algebra.ofId ℚ ℂ
  apply (show Function.Injective F from F.injective)
  rw [comp_aeval_apply, map_zero]
  exact force _ start _

end Shift

end TruthMines.Results.DeligneEulerSums
