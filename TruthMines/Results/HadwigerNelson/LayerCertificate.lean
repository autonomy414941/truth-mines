module

public import TruthMines.Results.HadwigerNelson.OverlapOrder
public import TruthMines.Results.HadwigerNelson.LayerCheck

/-!
# A certificate for the continuous sweep

Check the patches in height order within each layer, then telescope
the budgets of the layers. Each of the four combinations of side and
shape has its own collection of patches.
-/

@[expose] public noncomputable section

open Set Real

namespace TruthMines.Results.HadwigerNelson.Grid

structure Tally where
  good : Bool
  gain : ℕ
  debt : List ArcWeight
  credit : List ArcWeight

namespace Tally

def empty : Tally := ⟨true, 0, [], []⟩

def add (x y : Tally) : Tally :=
  ⟨x.good && y.good, x.gain + y.gain, x.debt ++ y.debt, x.credit ++ y.credit⟩

def require (x : Tally) (ok : Bool) : Tally := ⟨ok && x.good, x.gain, x.debt, x.credit⟩

def amount (S : Finset ℝ) (x : Tally) : ℝ :=
  S.card * val x.gain + ArcWeight.value (overlap S) x.credit - ArcWeight.value (overlap S) x.debt

@[simp] theorem amount_empty (S : Finset ℝ) : amount S empty = 0 := by
  simp [empty, amount]

@[simp] theorem amount_add (S : Finset ℝ) (x y : Tally) :
    amount S (x.add y) = amount S x + amount S y := by
  simp only [amount, add, val_add, ArcWeight.value_append]
  ring

theorem good_add {x y : Tally} (h : (x.add y).good = true) : x.good = true ∧ y.good = true :=
  Bool.and_eq_true _ _ |>.mp h

theorem good_require {x : Tally} {ok : Bool} (h : (x.require ok).good = true) :
    ok = true ∧ x.good = true := Bool.and_eq_true _ _ |>.mp h

end Tally

variable {z : Mesh} {q p : Level} {rev wide : Bool} {i : ℕ}

theorem Mesh.node_mono (z : Mesh) {i j : ℕ} (h : i ≤ j) :
    val (z.node i) ≤ val (z.node j) :=
  val_mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)

theorem Mesh.node_start (z : Mesh) (i : ℕ) : 1/4 ≤ val (z.node i) := by
  rw [Mesh.val_node]
  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (val_nonneg _))

theorem Mesh.Valid.node_stop (hz : z.Valid) (hi : i ≤ z.n) : val (z.node i) ≤ 3/8 :=
  (z.node_mono hi).trans_eq (by rw [hz.stop, val_threeEighths])

namespace Patch

def bonusCredit (b : Patch) (p q : Level) (h : ℕ) : List ArcWeight :=
  if b.cuts = 0 then [] else [⟨(b.cuts+1) * b.piece q h, credit p q / 2⟩]

def bonusDebt (b : Patch) (p q : Level) (h : ℕ) : List ArcWeight :=
  if b.cuts = 0 then [] else
    let t := tailCredit p q
    [⟨b.piece q h, (b.cuts+1) * (credit p q / 2 + 1)⟩,
      ⟨2*b.head, b.cuts * ((credit p q + 1 - t) / 2 + 1)⟩,
      ⟨2*b.top q, b.cuts * (t / 2 + 1)⟩]

theorem bonus_le (S : Finset ℝ) (b : Patch) (h : ℕ) (hn : p.next q) :
    ArcWeight.value (overlap S) (b.bonusCredit p q h) -
      ArcWeight.value (overlap S) (b.bonusDebt p q h) ≤
    layerWeight p.ramp q.ramp / 2 * overlap S ((b.cuts+1:ℝ) * val (b.piece q h)) -
    (layerWeight p.ramp q.ramp * (b.cuts+1:ℝ) / 2 * overlap S (val (b.piece q h)) +
      (layerWeight p.ramp q.ramp - endWeight p.ramp q.ramp) * b.cuts / 2 * overlap S (2*b.forecast.head) +
      endWeight p.ramp q.ramp * b.cuts / 2 * overlap S (2*val (b.top q))) := by
  by_cases hc : b.cuts = 0
  · simp [bonusCredit, bonusDebt, hc]
  obtain ⟨h₁, h₂, h₃, h₄⟩ := half_bounds hn
  have he := mul_le_mul_of_nonneg_right h₁
    (overlap_nonneg S (val_nonneg ((b.cuts+1) * b.piece q h)))
  have hf := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂
    (by positivity : 0 ≤ (b.cuts+1:ℝ))) (overlap_nonneg S (val_nonneg (b.piece q h)))
  have hg := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃
    (Nat.cast_nonneg (α := ℝ) b.cuts)) (overlap_nonneg S (val_nonneg (2*b.head)))
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₄
    (Nat.cast_nonneg (α := ℝ) b.cuts)) (overlap_nonneg S (val_nonneg (2*b.top q)))
  simp only [bonusCredit, bonusDebt, hc, ite_false, ArcWeight.value_cons, ArcWeight.value_nil,
    add_zero, val_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, forecast] at he hf hg hh ⊢
  linarith only [he, hf, hg, hh]

def tally (b : Patch) (z : Mesh) (rev wide : Bool) (p q : Level) (i : ℕ) : Tally :=
  let h := b.angle z scale
  let ok := decide (i ≤ b.left ∧ b.left < b.right ∧ b.right ≤ z.n ∧
    (b.cuts = 0 ∨ b.top q ≤ h) ∧ b.head ≤ h ∧ b.loss p q ≤ b.gross p q h) && b.cells rev wide q z (b.right - b.left)
  ⟨ok, b.gain p q h, ⟨h, credit p q + 1⟩ :: b.bonusDebt p q h,
    ⟨b.mean p q, (b.cuts+1) * credit p q⟩ :: b.bonusCredit p q h⟩

theorem sound (S : Finset ℝ) {b : Patch} (hz : z.Valid) (hp : p.ramp.Valid)
    (hn : p.next q)
    (hc : (b.tally z rev wide p q i).good = true) :
    i ≤ b.left ∧ b.left < b.right ∧ b.right ≤ z.n ∧
    Earns (withinBand (val (z.node b.left)) (val (z.node b.right))
      (increment S rev wide p.ramp q.ramp (val z.w) z.interpolant))
      (Tally.amount S (b.tally z rev wide p q i)) := by
  simp only [tally, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hi, ha, hb, hfit, hh, hf⟩, hc⟩ := hc
  have he := earns_increment S rev hp (Level.valid hn) (Level.nest hn) b.forecast_valid
    b.cuts (val_nonneg _) (b.top_le q) (piece_le hfit) (b.mean_bound hn)
    (z.node_start b.left) (z.node_mono ha.le) (hz.node_stop hb) (val_nonneg (b.angle z scale))
    ((val_mono (min_le_left ..)).trans (by rw [val_scale, turn]; linarith [pi_gt_three]))
    (b.angle_le z scale ha.le)
    (wide := wide) (w := val z.w) (R := z.interpolant) (fun t h => by
      obtain ⟨j, hj, hj', u, hu, rfl⟩ := Mesh.between hz.positive ha h
      exact fits_cell hz (hj'.trans_le hb) hu (mem_cells hc hj (by omega)))
  refine ⟨hi, ha, hb, he.mono (fun _ _ _ _ => le_rfl) ?_⟩
  let h := b.angle z scale
  have h₁ := mul_le_mul_of_nonneg_left (gain_le hn hh hf) (Nat.cast_nonneg (α := ℝ) S.card)
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (credit_bounds hn).1
    (by positivity : 0 ≤ (b.cuts+1:ℝ))) (overlap_nonneg S (val_nonneg (b.mean p q)))
  have h₃ := mul_le_mul_of_nonneg_right (credit_bounds hn).2 (overlap_nonneg S (val_nonneg h))
  have h₄ := bonus_le S b h hn
  simp only [Tally.amount, tally, ArcWeight.value_cons, patchReward, val_mul, Nat.cast_add, Nat.cast_one]
  dsimp only [h] at h₃ h₄
  linarith only [h₁, h₂, h₃, h₄]

def combine (z : Mesh) (rev wide : Bool) (p q : Level) : ℕ → List Patch → Tally
  | _, [] => .empty
  | i, b :: bs => (b.tally z rev wide p q i).add (combine z rev wide p q b.right bs)

theorem earns_layer (S : Finset ℝ) {bs : List Patch} (hz : z.Valid) (hp : p.ramp.Valid)
    (hn : p.next q)
    (hc : (combine z rev wide p q i bs).good = true) :
    Earns (withinBand (val (z.node i)) (3/8) (increment S rev wide p.ramp q.ramp
      (val z.w) z.interpolant)) (Tally.amount S (combine z rev wide p q i bs)) := by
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
    obtain ⟨h₁, h₂, h₃, he⟩ := sound S hz hp hn hb
    exact join_bands he (ih hr) hi (z.node_mono h₁) (z.node_mono h₂.le)
      (hz.node_stop h₃) (Tally.amount_add ..).le

end Patch

structure Layer where
  top : Level
  patches : List Patch

namespace Layer

def tally (z : Mesh) (rev wide : Bool) : Level → List Layer → Tally
  | _, [] => .empty
  | p, r :: rs => ((Patch.combine z rev wide p r.top 0 r.patches).add
      (tally z rev wide r.top rs)).require (decide (p.next r.top))

theorem sound (S : Finset ℝ) {rs : List Layer} (hz : z.Valid) (hp : p.ramp.Valid)
    (hc : (tally z rev wide p rs).good = true) :
    Earns (budget S rev wide p.ramp (val z.w) z.interpolant)
      (Tally.amount S (tally z rev wide p rs)) := by
  induction rs generalizing p with
  | nil =>
    rw [tally, Tally.amount_empty]
    exact Earns.zero (fun _ _ _ _ => le_max_right ..)
  | cons r rs ih =>
    rw [tally] at hc ⊢
    obtain ⟨hn, hc⟩ := Tally.good_require hc
    obtain ⟨ha, hb⟩ := Tally.good_add hc
    have hh := of_decide_eq_true hn
    have ht' := Patch.earns_layer S hz hp hh ha
    refine ht'.add (ih (Level.valid hh) hb) ?_ (Tally.amount_add ..).le
    intro t _ u _
    unfold withinBand
    split
    · rw [increment, sub_add_cancel]
    · rw [zero_add]
      exact remaining_le S wide hp (Level.nest hh) _ _ _ _

def last (p : Level) (rs : List Layer) := rs.foldl (fun _ r => r.top) p

/-- Concatenation lets the kernel check a large stack in small pieces. -/
theorem append {rs ss : List Layer} (ha : (tally z rev wide p rs).good = true)
    (hb : (tally z rev wide (last p rs) ss).good = true) :
    (tally z rev wide p (rs ++ ss)).good = true := by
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

def tally (s : Side) (z : Mesh) (rev : Bool) : Tally :=
  (Layer.tally z rev true .empty s.outside).add (Layer.tally z rev false .empty s.inside)

theorem sound (S : Finset ℝ) {s : Side} (hz : z.Valid)
    (hc : (s.tally z rev).good = true) :
    Earns (sideSaving S rev (val z.w) z.interpolant) (Tally.amount S (s.tally z rev)) := by
  have he : Level.empty.ramp = emptyRamp := by simp [Level.ramp, Level.empty, emptyRamp]
  obtain ⟨ha, hb⟩ := Tally.good_add hc
  have hv : Level.empty.ramp.Valid := he.symm ▸ empty_valid
  have ho := Layer.sound S hz hv ha
  have hi := Layer.sound S hz hv hb
  rw [he] at ho hi
  exact both_shapes S rev hz.cut ho hi (Tally.amount_add ..).le

end Side

structure Sweep where
  left : Side
  right : Side

namespace Sweep

def tally (s : Sweep) (z : Mesh) := (s.left.tally z false).add (s.right.tally z true)

def totals (s : Sweep) (z : Mesh) (C G : ℕ) : Bool :=
  let x := s.tally z
  z.check && decide (z.total z.n ≤ C ∧ G ≤ x.gain)

theorem sound {s : Sweep} {C G : ℕ} (hv : z.Valid) (hc : s.totals z C G = true)
    (ho : (Layer.tally z false true .empty s.left.outside).good = true)
    (hi : (Layer.tally z false false .empty s.left.inside).good = true)
    (hr : (Layer.tally z true true .empty s.right.outside).good = true)
    (hs : (Layer.tally z true false .empty s.right.inside).good = true)
    (S : Finset ℝ) :
    hv.wave.sector S ≤
      S.card * (val z.step * val C / 2 - val G) + ArcWeight.value (overlap S) (s.tally z).debt -
      ArcWeight.value (overlap S) (s.tally z).credit := by
  simp only [totals, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨_, hc, hg⟩ := hc
  have hh : (s.tally z).good = true := by
    simp only [tally, Tally.add, Side.tally, ho, hi, hr, hs, Bool.and_true]
  obtain ⟨ha, hb⟩ := Tally.good_add hh
  have he := Mesh.sector_with hv (Side.sound S hv ha) (Side.sound S hv hb)
  rw [← Tally.amount_add] at he
  have hi : z.estimate ≤ val z.step * val C / 2 := by
    rw [Mesh.estimate, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (val_mono hc) (by norm_num))
      (val_nonneg _)
  change _ + Tally.amount S (s.tally z) ≤ _ at he
  rw [Tally.amount] at he
  have hn := Nat.cast_nonneg (α := ℝ) S.card
  linarith [mul_le_mul_of_nonneg_left hi hn, mul_le_mul_of_nonneg_left (val_mono hg) hn]

end Sweep
end TruthMines.Results.HadwigerNelson.Grid
