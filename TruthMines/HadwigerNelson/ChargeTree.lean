import TruthMines.HadwigerNelson.OverlapOrder

/-!
# Batch checks for the overlap inequality

Each step bisects the interval of possible breakpoints. Above the
midpoint all shorter arcs contribute zero. Below the midpoint all
longer arcs have an affine contribution, determined by their weight
and moment. Neither list needs to be sorted.
-/

namespace TruthMines.HadwigerNelson.Grid.ArcWeight

private structure Piece where
  arcs : List ArcWeight
  mass : ℕ
  moment : ℕ

namespace Piece

private def total : List ArcWeight → ℕ
  | [] => 0
  | w :: ws => w.weight + total ws

private def eval (p : Piece) (a : ℕ) : ℤ :=
  (charge a p.arcs : ℤ) + p.moment - (p.mass : ℤ) * a

private def upper (p : Piece) (b : ℕ) : Piece :=
  ⟨p.arcs.filter (fun w => b < w.angle), p.mass, p.moment⟩

private def lower (p : Piece) (b : ℕ) : Piece :=
  let high := (p.upper b).arcs
  ⟨p.arcs.filter (fun w => w.angle ≤ b), p.mass + total high, p.moment + charge 0 high⟩

private theorem eval_upper (p : Piece) {a b : ℕ} (h : b ≤ a) : (p.upper b).eval a = p.eval a := by
  suffices hh : ∀ ws : List ArcWeight,
      charge a (ws.filter fun w => b < w.angle) = charge a ws by
    simp [eval, upper, hh]
  intro ws
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    by_cases hw : b < w.angle
    · simp [hw, charge, ih]
    · simp [hw, charge, ih, Nat.sub_eq_zero_of_le ((not_lt.mp hw).trans h)]

private theorem eval_lower (p : Piece) {a b : ℕ} (h : a ≤ b) : (p.lower b).eval a = p.eval a := by
  have hh (ws : List ArcWeight) :
      charge a (ws.filter fun w => w.angle ≤ b) + charge 0 (ws.filter fun w => b < w.angle) =
        charge a ws + total (ws.filter fun w => b < w.angle) * a := by
    induction ws with
    | nil => simp [charge, total]
    | cons w ws ih =>
      rcases le_or_gt w.angle b with hw | hw
      · simp only [List.filter_cons, decide_eq_true_eq, hw, not_lt.mpr hw, ite_true,
          ite_false, charge]
        omega
      · simp only [List.filter_cons, decide_eq_true_eq, hw, not_le.mpr hw, ite_true,
          ite_false, charge, total, Nat.sub_zero, add_mul]
        have he : w.weight * w.angle = w.weight * (w.angle - a) + w.weight * a := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (h.trans hw.le)]
        omega
  have hi := congrArg (Nat.cast : ℕ → ℤ) (hh p.arcs)
  simp only [eval, lower, upper, Nat.cast_add, Nat.cast_mul, add_mul] at hi ⊢
  omega

private def checks (x y : Piece) (a : ℕ) : Bool :=
  decide (charge a x.arcs + x.moment + y.mass * a ≤ charge a y.arcs + y.moment + x.mass * a)

private def scan : ℕ → ℕ → ℕ → Piece → Piece → Bool
  | 0, _, _, x, y => y.arcs.all (fun w => checks x y w.angle)
  | n+1, a, b, x, y =>
    let m := (a+b)/2
    scan n a m (x.lower m) (y.lower m) && scan n m b (x.upper m) (y.upper m)

private theorem sound {n a b : ℕ} {x y : Piece} (h : scan n a b x y = true)
    (w : ArcWeight) (hw : w ∈ y.arcs) : x.eval w.angle ≤ y.eval w.angle := by
  induction n generalizing a b x y with
  | zero =>
    rw [scan, List.all_eq_true] at h
    have hh := of_decide_eq_true (h w hw)
    unfold eval
    omega
  | succ n ih =>
    rw [scan, Bool.and_eq_true] at h
    rcases le_or_gt w.angle ((a+b)/2) with he | he
    · rw [← eval_lower x he, ← eval_lower y he]
      exact ih h.1 (List.mem_filter.mpr ⟨hw, decide_eq_true he⟩)
    · rw [← eval_upper x he.le, ← eval_upper y he.le]
      exact ih h.2 (List.mem_filter.mpr ⟨hw, decide_eq_true he⟩)

end Piece

def balanced (us vs : List ArcWeight) : Bool :=
  decide (charge 0 us ≤ charge 0 vs) &&
    Piece.scan 6 0 160000000000 ⟨us, 0, 0⟩ ⟨vs, 0, 0⟩

theorem covers_of_balanced {us vs : List ArcWeight} (h : balanced us vs = true) :
    covers us vs = true := by
  rw [balanced, Bool.and_eq_true] at h
  rw [covers, Bool.and_eq_true, List.all_eq_true]
  refine ⟨h.1, fun w hw => decide_eq_true ?_⟩
  have he := Piece.sound h.2 w hw
  simpa [Piece.eval] using he

end TruthMines.HadwigerNelson.Grid.ArcWeight
