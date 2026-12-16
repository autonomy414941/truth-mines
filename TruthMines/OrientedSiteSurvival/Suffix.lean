module

public import TruthMines.OrientedSiteSurvival.Evolution

/-!
# Reading two generations backwards with one bit of memory
-/

@[expose] public section

namespace TruthMines.OrientedSiteSurvival

noncomputable section

abbrev Ends := Bool → Col

def terminal : Ends := fun _ => e 0

def isolated (h : Bool) (x : Col) : Ends := fun s => if s = h then x else 0

namespace Table

variable (d : Table) (p : ℝ)

/-- The average transfer for a child of `s` and `t`. -/
def Q (s t : Bool) : Col →ₗ[ℝ] Col := coin p (s || t) d.T

lemma apply_Q (s t : Bool) (x : Col) :
    d.Q p s t x = coin p (s || t) (fun z => d.T z x) := by
  cases s <;> cases t <;> simp [Q, coin]

/-- At each step we know the current original and intermediate bits.
Sample the next intermediate bit `t`, emit an averaged transfer, and recurse. -/
def suffix (d : Table) (p : ℝ) : Bool → Row → Ends → Ends
  | _, [], y => y
  | b, c :: w, y => fun s =>
    coin p (b || c) fun t => d.Q p s t (d.suffix p c w y t)

lemma suffix_append (b : Bool) (v w : Row) (y : Ends) :
    d.suffix p b (v ++ w) y =
      d.suffix p b v (d.suffix p (v.getLastD b) w y) := by
  induction v generalizing b with
  | nil => rfl
  | cons c v ih =>
    have h : (c :: v).getLastD b = v.getLastD c := by cases v <;> rfl
    simp only [List.cons_append, suffix, ih, h]

lemma suffix_zero (b : Bool) (w : Row) : d.suffix p b w 0 = 0 := by
  induction w generalizing b with
  | nil => rfl
  | cons c w ih => ext1 s; simp [suffix, ih]

lemma suffix_add (b : Bool) (w : Row) (y y' : Ends) :
    d.suffix p b w (y + y') = d.suffix p b w y + d.suffix p b w y' := by
  induction w generalizing b with
  | nil => rfl
  | cons c w ih => ext1 s; simp only [suffix, ih, Pi.add_apply, map_add, coin_add]

lemma suffix_scale (b : Bool) (w : Row) (y : Ends) (k : ℝ) :
    d.suffix p b w (k • y) = k • d.suffix p b w y := by
  induction w generalizing b with
  | nil => rfl
  | cons c w ih => ext1 s; simp only [suffix, ih, Pi.smul_apply, map_smul, coin_scale]

variable {p d}

lemma suffix_cone (hc : d.ConeTest) (hp : 0 ≤ p) (hp' : p ≤ 1) (b : Bool)
    (w : Row) {y : Ends} (hy : ∀ s, Cone (y s)) (s : Bool) :
    Cone (d.suffix p b w y s) := by
  induction w generalizing b s with
  | nil => exact hy s
  | cons c w ih =>
    rw [suffix]
    apply coin_cone hp hp'
    intro t
    rw [apply_Q]
    exact coin_cone hp hp' _ fun z => preserves hc _ (ih _ _)

lemma scan_cons (s t : Bool) (v : Row) :
    scan p s (t :: v) d.backward = d.Q p s t (scan p t v d.backward) := by
  rw [scan, apply_Q]
  simp only [map_scan, backward]

lemma suffix_scan (a : Bool) (w : Row) (s : Bool) :
    d.suffix p a (w ++ [false, false]) terminal s =
    scan p a (w ++ [false]) (fun v => scan p s (v ++ [false]) d.backward) := by
  induction w generalizing a s with
  | nil =>
    simp [suffix, terminal, scan, apply_Q, backward]
    simp only [map_coin]
  | cons b w ih =>
    rw [List.cons_append, suffix, List.cons_append, scan]
    simp only [ih, map_scan, List.cons_append, scan_cons]

/-- The extra rightmost dry bit supplies the second outside parent. -/
lemma two_steps (w : Row) :
    mass (d.suffix p false (w ++ [false, false]) terminal false) =
    generation p w (fun v => generation p v d.potential) := by
  rw [suffix_scan]
  simp only [map_scan, generation]
  rfl

end Table

end

end TruthMines.OrientedSiteSurvival
