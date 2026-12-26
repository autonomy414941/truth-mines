module

public import TruthMines.Results.BlackwellConverse.Kraft

/-!
# Verifying a prediction table on the whole square

Each cell gives a single pair of own-bit losses and two pairs of receiving
losses, one for each endpoint. All the tests are on natural numbers.
-/

@[expose] public section

namespace TruthMines.BMC.Converse.Table

def grid : ℕ := 2048
def share : ℕ := 823098
def total : ℕ := 10000000
def limit : ℕ := 88595715000

noncomputable def weight : ℝ := share / (total : ℝ)
noncomputable def cap : ℝ := limit / (scale : ℝ)

structure Point where
  x : ℕ
  own : Code
  recv : Code

noncomputable def Point.param (a : Point) : ℝ := a.x / (grid : ℝ)
noncomputable def Point.pred (a : Point) : Forecast := ⟨a.own.loss, a.recv.loss⟩

def cost (a b : Point) : ℕ :=
  share * grid * ((grid - a.x) * a.own.z + a.x * a.own.o) +
    (total - share) * a.x * ((grid - b.x) * a.recv.z + b.x * a.recv.o)

def pair (a b : Point) : Bool :=
  (cost a b + cost b a).ble (limit * total * grid^2)

structure Cell where
  l : ℕ
  r : ℕ
  own : Code
  low : Code
  high : Code

def Cell.left (a : Cell) : Point := ⟨a.l, a.own, a.low⟩
def Cell.right (a : Cell) : Point := ⟨a.r, a.own, a.high⟩

def Cell.good (a : Cell) : Bool :=
  a.l.ble grid && a.r.ble grid && a.own.check && a.low.check && a.high.check

def corners (a b : Cell) : Bool :=
  pair a.left b.left && pair a.left b.right && pair a.right b.left && pair a.right b.right

def covers : ℕ → List Cell → Bool
  | i, [] => i.beq grid
  | i, a :: as => i.beq a.l && covers a.r as

def verify (cells : List Cell) : Bool :=
  covers 0 cells && cells.all Cell.good && cells.all (fun a ↦ cells.all (corners a))

noncomputable section

private theorem grid_pos : (0 : ℝ) < grid := by norm_num [grid]
private theorem total_pos : (0 : ℝ) < total := by norm_num [total]
private theorem scale_pos : (0 : ℝ) < scale := by norm_num [scale]

private theorem cost_eq {a b : Point} (ha : a.x ≤ grid) (hb : b.x ≤ grid) :
    (cost a b : ℝ) = charge weight a.param a.pred b.param * (scale * total * (grid : ℝ)^2) := by
  have ht := total_pos
  have hs := scale_pos
  have hg := grid_pos
  have hw : share ≤ total := by decide
  simp only [cost, Nat.cast_add, Nat.cast_mul, Nat.cast_sub ha, Nat.cast_sub hb,
    Nat.cast_sub hw, charge, weight, Point.param, Point.pred, Code.loss, Loss.mean]
  field_simp

private theorem pair_le {a b : Point} (ha : a.x ≤ grid) (hb : b.x ≤ grid)
    (h : pair a b = true) : bill weight a.param a.pred b.param b.pred ≤ cap := by
  rw [pair, Nat.ble_eq] at h
  have hc : (cost a b : ℝ) + cost b a ≤ limit * total * (grid : ℝ)^2 := by exact_mod_cast h
  rw [cost_eq ha hb, cost_eq hb ha, ← add_mul] at hc
  have ht := total_pos
  have hs := scale_pos
  have hg := grid_pos
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < scale * total * (grid : ℝ)^2 by positivity)
  refine hc.trans_eq ?_
  unfold cap
  field_simp

private theorem coverClosed {i : ℕ} {cs : List Cell} (h : covers i cs = true) {x : ℝ}
    (hl : (i : ℝ) / grid ≤ x) (hr : x ≤ 1) (hne : cs ≠ []) :
    ∃ c ∈ cs, c.left.param ≤ x ∧ x ≤ c.right.param := by
  induction cs generalizing i with
  | nil => contradiction
  | cons c cs ih =>
    simp only [covers, Bool.and_eq_true, Nat.beq_eq] at h
    rw [h.1] at hl
    rcases le_or_gt x c.right.param with he | he
    · exact ⟨c, List.mem_cons_self, hl, he⟩
    have hc : cs ≠ [] := by
      intro hk
      subst cs
      have hh := h.2
      simp only [covers, Nat.beq_eq] at hh
      simp only [Cell.right, Point.param, hh, div_self grid_pos.ne'] at he
      exact he.not_ge hr
    obtain ⟨d, hd, hx⟩ := ih h.2 he.le hc
    exact ⟨d, List.mem_cons_of_mem _ hd, hx⟩

private def Encloses (c : Cell) (x : ℝ) (p : Forecast) : Prop :=
  p.Valid ∧ ∀ (y : ℝ) (q : Forecast), bill weight x p y q ≤
    max (bill weight c.left.param c.left.pred y q) (bill weight c.right.param c.right.pred y q)

private theorem encloses {cs : List Cell} (hc : covers 0 cs = true)
    (hg : cs.all Cell.good = true) (x : ℝ) (hl : 0 ≤ x) (hr : x ≤ 1) :
    ∃ p : Forecast, ∃ c ∈ cs, Encloses c x p := by
  have hne : cs ≠ [] := by intro h; subst cs; contradiction
  obtain ⟨c, hm, h₁, h₂⟩ := coverClosed hc (by simpa using hl : ((0:ℕ) : ℝ) / grid ≤ x) hr hne
  have hv := List.all_eq_true.mp hg c hm
  simp only [Cell.good, Bool.and_eq_true] at hv
  obtain ⟨⟨⟨⟨_, _⟩, ho⟩, hp⟩, hq⟩ := hv
  have hp0 : 0 ≤ c.left.param := div_nonneg (Nat.cast_nonneg _) grid_pos.le
  obtain ⟨p, hv, he⟩ := interpolate hp0 h₁ h₂ (Code.valid ho) (Code.valid hp) (Code.valid hq)
  exact ⟨p, c, hm, hv, he weight⟩

private theorem flip (x : ℝ) (p : Forecast) (y : ℝ) (q : Forecast) :
    bill weight x p y q = bill weight y q x p := add_comm ..

theorem sound {cs : List Cell} (h : verify cs = true) : Nonempty (Rule weight cap) := by
  simp only [verify, Bool.and_eq_true] at h
  have hget (x : ℝ) : ∃ p : Forecast, 0 ≤ x → x ≤ 1 → ∃ c ∈ cs, Encloses c x p := by
    by_cases hx : 0 ≤ x ∧ x ≤ 1
    · obtain ⟨p, hp⟩ := encloses h.1.1 h.1.2 x hx.1 hx.2
      exact ⟨p, fun _ _ ↦ hp⟩
    · exact ⟨⟨⟨0,0⟩,⟨0,0⟩⟩, fun h₁ h₂ ↦ (hx ⟨h₁,h₂⟩).elim⟩
  choose P hP using hget
  refine ⟨P, ?_, ?_⟩
  · intro x hl hr
    obtain ⟨c, _, hv, _⟩ := hP x hl hr
    exact hv
  intro x y hx hx' hy hy'
  obtain ⟨c, hc, _, ec⟩ := hP x hx hx'
  obtain ⟨d, hd, _, ed⟩ := hP y hy hy'
  have all := List.all_eq_true.mp h.1.2
  have gc := all c hc
  have gd := all d hd
  simp only [Cell.good, Bool.and_eq_true, Nat.ble_eq] at gc gd
  have hs := List.all_eq_true.mp (List.all_eq_true.mp h.2 c hc) d hd
  simp only [corners, Bool.and_eq_true] at hs
  obtain ⟨⟨⟨hll, hlr⟩, hrl⟩, hrr⟩ := hs
  have row (a : Point) (ha : a.x ≤ grid) (l : pair a d.left = true)
      (r : pair a d.right = true) : bill weight a.param a.pred y (P y) ≤ cap := by
    rw [flip]
    apply (ed _ _).trans
    apply max_le
    · rw [flip]
      exact pair_le ha gd.1.1.1.1 l
    · rw [flip]
      exact pair_le ha gd.1.1.1.2 r
  exact (ec y (P y)).trans (max_le (row _ gc.1.1.1.1 hll hlr) (row _ gc.1.1.1.2 hrl hrr))

end

end TruthMines.BMC.Converse.Table
