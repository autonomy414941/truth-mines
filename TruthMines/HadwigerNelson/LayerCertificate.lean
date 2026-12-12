import TruthMines.HadwigerNelson.LayerCheck

/-!
# A certificate for the continuous sweep

Check the patches in height order within each layer, then telescope
the budgets of the layers. Each of the four combinations of side and
shape has its own collection of patches.
-/

noncomputable section

open Set Real

namespace TruthMines.HadwigerNelson.Grid

structure Tally where
  good : Bool
  gain : ℕ
  debt : ℕ

namespace Tally

def empty : Tally := ⟨true, 0, 0⟩

def add (x y : Tally) : Tally := ⟨x.good && y.good, x.gain + y.gain, x.debt + y.debt⟩

def require (x : Tally) (ok : Bool) : Tally := ⟨ok && x.good, x.gain, x.debt⟩

def amount (S : Finset ℝ) (L : ℕ) (x : Tally) : ℝ :=
  S.card * val x.gain - val x.debt * overlap S (val L)

@[simp] theorem amount_empty (S : Finset ℝ) (L : ℕ) : amount S L empty = 0 := by
  simp [empty, amount]

@[simp] theorem amount_add (S : Finset ℝ) (L : ℕ) (x y : Tally) :
    amount S L (x.add y) = amount S L x + amount S L y := by
  simp only [amount, add, val_add]
  ring

@[simp] theorem amount_require (S : Finset ℝ) (L : ℕ) (x : Tally) (ok : Bool) :
    amount S L (x.require ok) = amount S L x := rfl

theorem good_add {x y : Tally} (h : (x.add y).good = true) : x.good = true ∧ y.good = true :=
  Bool.and_eq_true _ _ |>.mp h

theorem good_require {x : Tally} {ok : Bool} (h : (x.require ok).good = true) :
    ok = true ∧ x.good = true := Bool.and_eq_true _ _ |>.mp h

end Tally

variable {z : Mesh} {q p : Level} {rev wide : Bool} {L i : ℕ}

theorem Mesh.node_mono (z : Mesh) {i j : ℕ} (h : i ≤ j) :
    val (z.node i) ≤ val (z.node j) :=
  val_mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)

theorem Mesh.node_start (z : Mesh) (i : ℕ) : 1/4 ≤ val (z.node i) := by
  rw [Mesh.val_node]
  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (val_nonneg _))

theorem Mesh.Valid.node_stop (hz : z.Valid) (hi : i ≤ z.n) : val (z.node i) ≤ 3/8 :=
  (z.node_mono hi).trans_eq (by rw [hz.stop, val_threeEighths])

namespace Patch

def tally (b : Patch) (z : Mesh) (rev wide : Bool) (p q : Level) (L i : ℕ) : Tally :=
  let h := b.angle z L
  let ok := decide (i ≤ b.left ∧ b.left < b.right ∧ b.right ≤ z.n ∧
    b.head ≤ h ∧ b.loss p q ≤ b.gross p q h) && b.cells rev wide q z (b.right - b.left)
  ⟨ok, b.gain p q h, debt p q h L⟩

theorem sound (S : Finset ℝ) {b : Patch} (hz : z.Valid) (hp : p.ramp.Valid)
    (hn : p.next q) (hl : 0 < L) (ht : val L ≤ turn)
    (hc : (b.tally z rev wide p q L i).good = true) :
    i ≤ b.left ∧ b.left < b.right ∧ b.right ≤ z.n ∧
    Earns (withinBand (val (z.node b.left)) (val (z.node b.right))
      (increment S rev wide p.ramp q.ramp (val z.w) z.interpolant))
      (Tally.amount S L (b.tally z rev wide p q L i)) := by
  simp only [tally, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hi, ha, hb, hh, hf⟩, hc⟩ := hc
  have he := earns_increment S rev hp (Level.valid hn) (Level.nest hn) b.forecast_valid
    (z.node_start b.left) (z.node_mono ha.le) (hz.node_stop hb) (val_nonneg (b.angle z L))
    (val_mono (min_le_left ..)) (val_pos hl) ht (b.angle_le z L ha.le)
    (wide := wide) (w := val z.w) (R := z.interpolant) (fun t h => by
      obtain ⟨j, hj, hj', u, hu, rfl⟩ := Mesh.between hz.positive ha h
      exact fits_cell hz (hj'.trans_le hb) hu (mem_cells hc hj (by omega)))
  exact ⟨hi, ha, hb, he.mono (fun _ _ _ _ => le_rfl) (sub_le_sub
    (mul_le_mul_of_nonneg_left (gain_le hn hh hf) (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_right (le_debt hn hl) (overlap_nonneg _ (val_nonneg _))))⟩

def combine (z : Mesh) (rev wide : Bool) (p q : Level) (L : ℕ) : ℕ → List Patch → Tally
  | _, [] => .empty
  | i, b :: bs => (b.tally z rev wide p q L i).add (combine z rev wide p q L b.right bs)

theorem earns_layer (S : Finset ℝ) {bs : List Patch} (hz : z.Valid) (hp : p.ramp.Valid)
    (hn : p.next q) (hl : 0 < L) (ht : val L ≤ turn)
    (hc : (combine z rev wide p q L i bs).good = true) :
    Earns (withinBand (val (z.node i)) (3/8) (increment S rev wide p.ramp q.ramp
      (val z.w) z.interpolant)) (Tally.amount S L (combine z rev wide p q L i bs)) := by
  have hi := increment_nonneg S rev wide hp (Level.nest hn) (val z.w) z.interpolant
  induction bs generalizing i with
  | nil =>
    rw [combine, Tally.amount_empty]
    refine Earns.zero ?_
    intro t _ u _
    unfold withinBand
    split <;> [exact hi t u; exact le_rfl]
  | cons b bs ih =>
    rw [combine] at hc ⊢
    obtain ⟨hb, hr⟩ := Tally.good_add hc
    obtain ⟨h₁, h₂, h₃, he⟩ := sound S hz hp hn hl ht hb
    exact join_bands he (ih hr) hi (z.node_mono h₁) (z.node_mono h₂.le)
      (hz.node_stop h₃) (Tally.amount_add ..).le

end Patch

structure Layer where
  top : Level
  patches : List Patch

namespace Layer

def tally (z : Mesh) (rev wide : Bool) (L : ℕ) : Level → List Layer → Tally
  | _, [] => .empty
  | p, r :: rs => ((Patch.combine z rev wide p r.top L 0 r.patches).add
      (tally z rev wide L r.top rs)).require (decide (p.next r.top))

theorem sound (S : Finset ℝ) {rs : List Layer} (hz : z.Valid) (hp : p.ramp.Valid)
    (hl : 0 < L) (ht : val L ≤ turn) (hc : (tally z rev wide L p rs).good = true) :
    Earns (budget S rev wide p.ramp (val z.w) z.interpolant)
      (Tally.amount S L (tally z rev wide L p rs)) := by
  induction rs generalizing p with
  | nil =>
    rw [tally, Tally.amount_empty]
    exact Earns.zero (fun _ _ _ _ => le_max_right ..)
  | cons r rs ih =>
    rw [tally] at hc ⊢
    obtain ⟨hn, hc⟩ := Tally.good_require hc
    obtain ⟨ha, hb⟩ := Tally.good_add hc
    have hh := of_decide_eq_true hn
    have ht' := Patch.earns_layer S hz hp hh hl ht ha
    refine ht'.add (ih (Level.valid hh) hb) ?_ (Tally.amount_add ..).le
    intro t _ u _
    unfold withinBand
    split
    · rw [increment, sub_add_cancel]
    · rw [zero_add]
      exact remaining_le S wide hp (Level.nest hh) _ _ _ _

def last (p : Level) (rs : List Layer) := rs.foldl (fun _ r => r.top) p

/-- Concatenation lets the kernel check a large stack in small pieces. -/
theorem append {rs ss : List Layer} (ha : (tally z rev wide L p rs).good = true)
    (hb : (tally z rev wide L (last p rs) ss).good = true) :
    (tally z rev wide L p (rs ++ ss)).good = true := by
  induction rs generalizing p with
  | nil => exact hb
  | cons r rs ih =>
    rw [List.cons_append]
    simp only [tally, Tally.require, Tally.add, Bool.and_eq_true] at ha ⊢
    exact ⟨ha.1, ha.2.1, ih ha.2.2 hb⟩

end Layer

structure Side where
  outside : List Layer
  inside : List Layer

namespace Side

def tally (s : Side) (z : Mesh) (rev : Bool) (L : ℕ) : Tally :=
  (Layer.tally z rev true L .empty s.outside).add (Layer.tally z rev false L .empty s.inside)

theorem sound (S : Finset ℝ) {s : Side} (hz : z.Valid) (hl : 0 < L) (ht : val L ≤ turn)
    (hc : (s.tally z rev L).good = true) :
    Earns (sideSaving S rev (val z.w) z.interpolant) (Tally.amount S L (s.tally z rev L)) := by
  have he : Level.empty.ramp = emptyRamp := by simp [Level.ramp, Level.empty, emptyRamp]
  obtain ⟨ha, hb⟩ := Tally.good_add hc
  have hv : Level.empty.ramp.Valid := he.symm ▸ empty_valid
  have ho := Layer.sound S hz hv hl ht ha
  have hi := Layer.sound S hz hv hl ht hb
  rw [he] at ho hi
  exact both_shapes S rev hz.cut ho hi (Tally.amount_add ..).le

end Side

structure Sweep where
  left : Side
  right : Side

namespace Sweep

def tally (s : Sweep) (z : Mesh) (L : ℕ) := (s.left.tally z false L).add (s.right.tally z true L)

def totals (s : Sweep) (z : Mesh) (L C G D : ℕ) : Bool :=
  let x := s.tally z L
  z.check && decide (0 < L ∧ L ≤ scale ∧ z.total z.n ≤ C ∧ G ≤ x.gain ∧ x.debt ≤ D)

theorem sound {s : Sweep} {C G D : ℕ} (hc : s.totals z L C G D = true)
    (ho : (Layer.tally z false true L .empty s.left.outside).good = true)
    (hi : (Layer.tally z false false L .empty s.left.inside).good = true)
    (hr : (Layer.tally z true true L .empty s.right.outside).good = true)
    (hs : (Layer.tally z true false L .empty s.right.inside).good = true)
    (S : Finset ℝ) :
    sector S (val z.w) ≤
      S.card * (val z.step * val C / 2 - val G) + val D * overlap S (val L) := by
  simp only [totals, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hz, hl, ht, hc, hg, hd⟩ := hc
  have hh : (s.tally z L).good = true := by
    simp only [tally, Tally.add, Side.tally, ho, hi, hr, hs, Bool.and_true]
  have hv := Mesh.of_check hz
  have ht' : val L ≤ turn := (val_mono ht).trans (by rw [val_scale, turn]; linarith [pi_gt_three])
  obtain ⟨ha, hb⟩ := Tally.good_add hh
  have he := Mesh.sector_with hv (Side.sound S hv hl ht' ha) (Side.sound S hv hl ht' hb)
  rw [← Tally.amount_add] at he
  have hi : z.estimate ≤ val z.step * val C / 2 := by
    rw [Mesh.estimate, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (val_mono hc) (by norm_num))
      (val_nonneg _)
  have hj : S.card * val G - val D * overlap S (val L) ≤ Tally.amount S L (s.tally z L) :=
    sub_le_sub (mul_le_mul_of_nonneg_left (val_mono hg) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_right (val_mono hd) (overlap_nonneg _ (val_nonneg _)))
  unfold tally at hj
  linarith [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α := ℝ) S.card)]

end Sweep
end TruthMines.HadwigerNelson.Grid
