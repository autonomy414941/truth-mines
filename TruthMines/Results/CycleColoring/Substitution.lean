module

public import TruthMines.Results.CycleColoring.Translation

/-!
# Substitutions of letters

Each output letter describes a finite set of possible input letters.
This covers relabeling, adjoining a new variable, and summing over the
possible colors at a missing site.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleColoring

namespace Series

variable {α β : Type}

def letter (i : α) : Series α := by
  classical
  exact make fun w => if w = [i] then 1 else 0

@[simp] theorem cf_letter [DecidableEq α] (i : α) (w : List α) :
    cf (letter i) w = if w = [i] then 1 else 0 := by
  unfold letter; rw [cf_make]; congr

@[simp] theorem letter_nil (i : α) : cf (letter i) [] = 0 := by classical simp

@[simp] theorem scale_letter (t : ℝ) (i : α) : scale t (letter i) = t • letter i := by
  classical
  ext w
  by_cases e : w = [i] <;> simp [e]

theorem tail_letter [DecidableEq α] (i j : α) : tail j (letter i) =
    if j = i then 1 else 0 := by
  ext w
  by_cases e : j = i <;> simp [e]

theorem cf_letter_mul [DecidableEq α] (i j : α) (f : Series α) (w : List α) :
    cf (letter i * f) (j :: w) = if j = i then cf f w else 0 := by
  rw [cf_mul_cons, tail_letter]
  by_cases e : j = i <;> simp [e]

/-- Multiply degree n by a specified scalar. -/
def degrees (r : ℕ → ℝ) (f : Series α) : Series α :=
  make fun w => r w.length * cf f w

variable (S : β → Finset α)

def read : List β → Series α → ℝ
  | [], f => cf f []
  | j :: w, f => ∑ i ∈ S j, read w (tail i f)

theorem read_degrees (r : ℕ → ℝ) (w : List β) (f : Series α) :
    read S w (degrees r f) = r w.length * read S w f := by
  induction w generalizing r f with
  | nil => rfl
  | cons j w ih =>
    have h (i : α) : tail i (degrees r f) = degrees (fun n => r (n+1)) (tail i f) := rfl
    simp only [read, h, ih, List.length_cons, Finset.mul_sum]

theorem read_smul (t : ℝ) (w : List β) (f : Series α) :
    read S w (t • f) = t * read S w f := read_degrees S (fun _ => t) w f

theorem read_add (w : List β) (f g : Series α) :
    read S w (f + g) = read S w f + read S w g := by
  induction w generalizing f g with
  | nil => rfl
  | cons j w ih =>
    have h (i : α) : tail i (f + g) = tail i f + tail i g := rfl
    simp only [read, h, ih, Finset.sum_add_distrib]

@[simp] theorem read_zero (w : List β) : read S w 0 = 0 := by
  simpa using read_smul S 0 w 0

theorem read_mul (w : List β) (f g : Series α) :
    read S w (f * g) = cf (make (fun u => read S u f) * make (fun u => read S u g)) w := by
  induction w generalizing f with
  | nil => simp [read]
  | cons j w ih =>
    have h : tail j (make (fun u => read S u f)) =
        ∑ i ∈ S j, make (fun u => read S u (tail i f)) := by ext; simp [read]
    rw [cf_mul_cons, h, Finset.sum_mul, cf_sum, cf_make, cf_make]
    simp only [read, tail_mul, read_add, read_smul, ih, Finset.sum_add_distrib, Finset.mul_sum]

def subst : Series α →+* Series β where
  toFun f := make fun w => read S w f
  map_zero' := by ext; simp
  map_one' := by
    ext w
    have h (i : α) : tail i (1 : Series α) = 0 := by ext; simp
    cases w <;> simp [read, h]
  map_add' f g := by ext; simp [read_add]
  map_mul' f g := by ext; exact read_mul S _ f g

@[simp] theorem subst_nil (f : Series α) : cf (subst S f) [] = cf f [] := rfl

theorem subst_cons (f : Series α) (j : β) (w) :
    cf (subst S f) (j :: w) = ∑ i ∈ S j, cf (subst S (tail i f)) w := rfl

@[simp] theorem subst_smul (t : ℝ) (f : Series α) : subst S (t • f) = t • subst S f := by
  ext; exact read_smul S t _ f

@[simp] theorem subst_scale (t : ℝ) (f : Series α) : subst S (scale t f) = scale t (subst S f) := by
  ext; exact read_degrees S (fun n => t ^ n) _ f

theorem subst_inv {f : Series α} (hf : cf f [] = 1) : subst S f⁻¹ = (subst S f)⁻¹ := by
  symm
  apply inv_eq (by simp [hf])
  rw [← map_mul, mul_inv hf, map_one]

theorem subst_letter [DecidableEq α] (i : α) (j : β) (w) :
    cf (subst S (letter i)) (j :: w) = if i ∈ S j then cf 1 w else 0 := by
  rw [subst_cons]
  have h (k : α) : cf (subst S (tail k (letter i))) w = if k = i then cf 1 w else 0 := by
    by_cases e : k = i <;> simp [tail_letter, e]
  simp only [h, Finset.sum_ite_eq']

/-- Coefficient at a missing site is a sum over all colors when b is
true, and zero when b is false. -/
def choices [Fintype α] (b : Bool) : Option α → Finset α
  | some i => {i}
  | none => if b then Finset.univ else ∅

section
variable [Fintype α]

def embed : Series α →+* Series (Option α) := subst (choices false)
def expand : Series α →+* Series (Option α) := subst (choices true)

theorem embed_letter (i : α) : embed (letter i) = letter (some i) := by
  classical
  ext w
  cases w with
  | nil => simp [embed]
  | cons j w => cases j <;> simp [embed, subst_letter, choices, eq_comm, ite_and]

theorem expand_letter (i : α) :
    expand (letter i) = letter (some i) + letter none := by
  classical
  ext w
  cases w with
  | nil => simp [expand]
  | cons j w => cases j <;> simp [expand, subst_letter, choices, eq_comm, ite_and]

theorem subst_map (b : Bool) (f : Series α) (w : List α) :
    cf (subst (choices b) f) (w.map some) = cf f w := by
  induction w generalizing f with
  | nil => rfl
  | cons j w ih => simp [subst_cons, choices, ih]

theorem embed_none (f : Series α) (u : List α) (v : List (Option α)) :
    cf (embed f) (u.map some ++ none :: v) = 0 := by
  induction u generalizing f with
  | nil => simp [embed, subst_cons, choices]
  | cons i u ih => simpa [embed, subst_cons, choices] using ih (tail i f)

theorem expand_one (f : Series α) (u v : List α) :
    cf (expand f) (u.map some ++ none :: v.map some) = ∑ i, cf f (u ++ i :: v) := by
  induction u generalizing f with
  | nil => simp [expand, subst_cons, choices, subst_map]
  | cons i u ih => simpa [expand, subst_cons, choices] using ih (tail i f)

end

def relabel (e : Equiv.Perm α) : Series α →+* Series α := subst (fun i => {e i})

theorem relabel_cf (e : Equiv.Perm α) (f : Series α) (w) :
    cf (relabel e f) w = cf f (w.map e) := by
  induction w generalizing f with
  | nil => rfl
  | cons j w ih => simpa [relabel, subst_cons] using ih (tail (e j) f)

theorem relabel_letter (e : Equiv.Perm α) (i : α) :
    relabel e (letter i) = letter (e.symm i) := by
  classical
  ext w
  cases w with
  | nil => simp [relabel_cf]
  | cons j w => simp [relabel_cf, Equiv.eq_symm_apply]

end Series

end TruthMines.Results.CycleColoring
