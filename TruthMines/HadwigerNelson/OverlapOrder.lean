import TruthMines.HadwigerNelson.Grid
import TruthMines.HadwigerNelson.OverlapSupport

/-!
# Comparing angular overlaps at different scales

To dominate one weighted sum of overlaps by another for *every* finite
direction set, it suffices to do integer arithmetic at the lengths in
the second sum and at zero.

The proof interpolates the convex overlap function through those points.
The resulting polygonal majorant is a nonnegative linear combination
of the positive parts of x - a. This is the increasing convex order
test, with no normalization of the two measures.
-/

noncomputable section

open Set Real

namespace TruthMines.HadwigerNelson.Grid

structure ArcWeight where
  angle : ℕ
  weight : ℕ

namespace ArcWeight

def value (f : ℝ → ℝ) : List ArcWeight → ℝ
  | [] => 0
  | w :: ws => val w.weight * f (val w.angle) + value f ws

@[simp] theorem value_nil (f : ℝ → ℝ) : value f [] = 0 := rfl

@[simp] theorem value_cons (f : ℝ → ℝ) (w : ArcWeight) (ws : List ArcWeight) :
    value f (w :: ws) = val w.weight * f (val w.angle) + value f ws := rfl

@[simp] theorem value_append (f : ℝ → ℝ) (us vs : List ArcWeight) :
    value f (us ++ vs) = value f us + value f vs := by
  induction us <;> simp [*, add_assoc]

theorem value_mono {f g : ℝ → ℝ} {us : List ArcWeight}
    (h : ∀ w ∈ us, f (val w.angle) ≤ g (val w.angle)) :
    value f us ≤ value g us := by
  induction us with
  | nil => exact le_rfl
  | cons w us ih =>
    rw [value_cons, value_cons]
    exact add_le_add (mul_le_mul_of_nonneg_left (h w (by simp)) (val_nonneg _))
      (ih fun u hu => h u (List.mem_cons_of_mem _ hu))

theorem value_linear (f g : ℝ → ℝ) (c : ℝ) (us : List ArcWeight) :
    value (fun x => c * f x + g x) us = c * value f us + value g us := by
  induction us with
  | nil => simp
  | cons w us ih => rw [value_cons, value_cons, value_cons, ih]; ring

def scaled (a : ℕ) (us : List ArcWeight) :=
  us.map (fun w => ⟨w.angle, down a w.weight⟩ : ArcWeight → ArcWeight)

theorem value_scaled (S : Finset ℝ) (a : ℕ) (us : List ArcWeight) :
    value (overlap S) (scaled a us) ≤ val a * value (overlap S) us := by
  induction us with
  | nil => simp [scaled]
  | cons w us ih =>
    simp only [scaled, List.map_cons, value_cons, mul_add, ← mul_assoc] at ih ⊢
    exact add_le_add
      (mul_le_mul_of_nonneg_right (val_down _ _) (overlap_nonneg _ (val_nonneg _))) ih

def charge (a : ℕ) : List ArcWeight → ℕ
  | [] => 0
  | w :: ws => w.weight * (w.angle - a) + charge a ws

def covers (us vs : List ArcWeight) : Bool :=
  decide (charge 0 us ≤ charge 0 vs) &&
    vs.all (fun w => decide (charge w.angle us ≤ charge w.angle vs))

private def hinge (a : ℕ) (x : ℝ) : ℝ := max (x - val a) 0

private theorem hinge_val (a b : ℕ) : hinge a (val b) = val (b-a) := by
  unfold hinge
  rcases le_total a b with h | h
  · rw [val_sub h, max_eq_left (sub_nonneg.mpr (val_mono h))]
  · rw [max_eq_right (sub_nonpos.mpr (val_mono h)), Nat.sub_eq_zero_of_le h, val_zero]

private theorem hinge_charge (a : ℕ) (us : List ArcWeight) :
    value (hinge a) us = val (charge a us) / scale := by
  induction us with
  | nil => simp [charge]
  | cons w us ih =>
    rw [value_cons, charge, val_add, val_mul, hinge_val, ih, add_div]
    simp only [val, div_mul_eq_mul_div]

private theorem secant (S : Finset ℝ) {a b n x : ℝ}
    (ha : 0 ≤ a) (hn : overlap S b - overlap S a = n * (b - a))
    (hax : a ≤ x) (hxb : x ≤ b) :
    overlap S x ≤ overlap S a + n * (x - a) := by
  rcases hax.eq_or_lt with rfl | hl
  · simp
  rcases hxb.eq_or_lt with rfl | hr
  · linarith
  have he := (div_le_div_iff₀ (sub_pos.mpr hl) (sub_pos.mpr hr)).mp
    (overlap_slopes S ha hl hr)
  apply le_of_mul_le_mul_right _ (sub_pos.mpr (hl.trans hr))
  linarith [congrArg (fun t => t * (x - a)) hn]

/-- Piecewise linear majorant with prescribed starting slope and
equality at the remaining credit lengths. -/
private theorem polygon (S : Finset ℝ) (us vs : List ArcWeight) (t : Finset ℕ) (a : ℕ) (m : ℝ)
    (ht : ∀ b ∈ t, a < b)
    (hc : ∀ b ∈ insert a t, value (hinge b) us ≤ value (hinge b) vs)
    (hm : m ≤ S.card)
    (hs : ∀ x : ℝ, val a < x → overlap S (val a) + m * (x - val a) ≤ overlap S x) :
    ∃ f : ℝ → ℝ, (∀ x ≤ val a, f x = 0) ∧
      (∀ x ≥ val a, overlap S x ≤ overlap S (val a) + m * (x - val a) + f x) ∧
      (∀ b ∈ t, overlap S (val b) = overlap S (val a) + m * (val b - val a) + f (val b)) ∧
      value f us ≤ value f vs := by
  induction t using Finset.induction_on_min generalizing a m with
  | empty =>
    refine ⟨fun x => (S.card - m) * hinge a x + 0, ?_, ?_, by simp, ?_⟩
    · intro x hx
      simp [hinge, max_eq_right (sub_nonpos.mpr hx)]
    · intro x hx
      dsimp only
      rw [hinge, max_eq_left (sub_nonneg.mpr hx)]
      linarith [overlap_step S hx]
    · have hzero (ws : List ArcWeight) : value (fun _ => 0) ws = 0 := by
        induction ws <;> simp [*]
      rw [value_linear, value_linear, hzero, hzero]
      exact add_le_add (mul_le_mul_of_nonneg_left (hc a (by simp)) (sub_nonneg.mpr hm)) le_rfl
  | @insert b t hb ih =>
    have hab := val_strict (ht b (Finset.mem_insert_self ..))
    have hpos := sub_pos.mpr hab
    let n := (overlap S (val b) - overlap S (val a)) / (val b - val a)
    have hmn : m ≤ n := (le_div_iff₀ hpos).mpr (by linarith [hs _ hab])
    have hn : n ≤ S.card := (div_le_iff₀ hpos).mpr (overlap_step S hab.le)
    have he : overlap S (val b) - overlap S (val a) = n * (val b - val a) :=
      (div_mul_cancel₀ _ hpos.ne').symm
    have hs' (x : ℝ) (hx : val b < x) :
        overlap S (val b) + n * (x - val b) ≤ overlap S x := by
      have hh := (le_div_iff₀ (sub_pos.mpr hx)).mp (overlap_slopes S (val_nonneg _) hab hx)
      unfold n
      linarith
    obtain ⟨f, hf, hmaj, heq, hval⟩ :=
      ih b n hb (fun c h => hc c (Finset.mem_insert_of_mem h)) hn hs'
    refine ⟨fun x => (n - m) * hinge a x + f x, ?_, ?_, ?_, ?_⟩
    · intro x hx
      dsimp only
      rw [hf x (hx.trans hab.le), hinge, max_eq_right (sub_nonpos.mpr hx)]
      ring
    · intro x hx
      dsimp only
      rw [hinge, max_eq_left (sub_nonneg.mpr hx)]
      rcases le_total x (val b) with h | h
      · rw [hf x h]
        linarith [secant S (val_nonneg _) he hx h]
      · linarith [hmaj x h]
    · intro c h
      dsimp only
      rw [hinge, max_eq_left (sub_nonneg.mpr (val_mono (ht c h).le))]
      rcases Finset.mem_insert.mp h with rfl | hh
      · rw [hf _ le_rfl]
        linarith
      · linarith [heq c hh]
    · rw [value_linear, value_linear]
      exact add_le_add (mul_le_mul_of_nonneg_left (hc a (by simp)) (sub_nonneg.mpr hmn)) hval

theorem covers_sound {us vs : List ArcWeight} (h : covers us vs = true) (S : Finset ℝ) :
    value (overlap S) us ≤ value (overlap S) vs := by
  simp only [covers, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  let t := (vs.map angle).toFinset.erase 0
  have ht (b : ℕ) (hb : b ∈ t) : 0 < b :=
    Nat.pos_of_ne_zero (Finset.mem_erase.mp hb).1
  have hc (b : ℕ) (hb : b ∈ insert 0 t) : value (hinge b) us ≤ value (hinge b) vs := by
    rw [hinge_charge, hinge_charge]
    apply div_le_div_of_nonneg_right _ scale_real_pos.le
    apply val_mono
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact h.1
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_erase.mp hb).2)
    exact h.2 w hw
  obtain ⟨f, hf, hmaj, heq, hv⟩ := polygon S us vs t 0 0 ht hc (Nat.cast_nonneg _) (by
    simp only [val_zero, overlap_zero, zero_mul, add_zero]
    exact fun x hx => overlap_nonneg S hx.le)
  simp only [val_zero, overlap_zero, zero_mul, add_zero, zero_add] at hf hmaj heq
  refine (value_mono (fun w _ => hmaj _ (val_nonneg _))).trans (hv.trans (value_mono ?_))
  intro w hw
  by_cases hz : w.angle = 0
  · rw [hz, val_zero, overlap_zero, hf _ le_rfl]
  · exact (heq _ (Finset.mem_erase.mpr ⟨hz, List.mem_toFinset.mpr (List.mem_map.mpr ⟨w, hw, rfl⟩)⟩)).symm.le

end ArcWeight
end TruthMines.HadwigerNelson.Grid
