module

public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Nat.Factorization.Basic
public import TruthMines.Core.GameTheory.ShapleyNetworkDesign

/-!
# A hierarchy of shortcut prices for broadcast games

Vertices lie on an integer interval. Every nonzero vertex has a shortcut to
the vertex obtained by clearing its lowest set bit. Its discount per unit
length increases by one each time the scale doubles.

The tents centered at the vertices of a fixed level have disjoint interiors.
Consequently their *total* variation on any one edge is at most its length,
even when that edge belongs to many routes.
-/

@[expose] public section

namespace TruthMines.Results.BroadcastPotential

open Finset SimpleGraph

abbrev V (m : ℕ) := Fin (2 ^ m)
abbrev Edge (m : ℕ) := Sym2 (V m)

variable {m : ℕ}

def level (x : V m) : ℕ := x.val.factorization 2

def AtLevel (k : ℕ) (x : V m) : Prop := x ≠ 0 ∧ level x = k

instance (k : ℕ) (x : V m) : Decidable (AtLevel k x) := by
  unfold AtLevel
  infer_instance

lemma level_lt {x : V m} (hx : x ≠ 0) : level x < m := by
  have hp : 0 < x.val := Nat.pos_of_ne_zero (fun h => hx (Fin.ext h))
  have hd : 2 ^ level x ≤ x.val := Nat.le_of_dvd hp (Nat.ordProj_dvd x.val 2)
  by_contra! h
  exact (not_le_of_gt x.isLt) ((Nat.pow_le_pow_right (by decide : 0 < 2) h).trans hd)

lemma grid_iff {k : ℕ} {x : V m} (hx : x ≠ 0) :
    2 ^ k ∣ x.val ↔ k ≤ level x :=
  Nat.prime_two.pow_dvd_iff_le_factorization (fun h => hx (Fin.ext h))

lemma AtLevel.grid {x : V m} {k : ℕ} (h : AtLevel k x) : 2 ^ k ∣ x.val :=
  (grid_iff h.1).mpr h.2.ge

lemma AtLevel.not_grid {x : V m} {k : ℕ} (h : AtLevel k x) : ¬2 ^ (k + 1) ∣ x.val :=
  fun hd => (Nat.not_succ_le_self k) (((grid_iff h.1).mp hd).trans h.2.le)

lemma AtLevel.odd {x : V m} {k : ℕ} (h : AtLevel k x) :
    ∃ a : ℕ, x.val = 2 ^ k * (2 * a + 1) := by
  obtain ⟨b, hb⟩ := h.grid
  have hn : ¬2 ∣ b := by
    rintro ⟨c, hc⟩
    exact h.not_grid ⟨c, by rw [hb, hc, pow_succ, mul_assoc]⟩
  exact ⟨b / 2, by rw [hb, show 2 * (b / 2) + 1 = b by omega]⟩

lemma atLevel_odd {x : V m} {k a : ℕ} (h : x.val = 2 ^ k * (2 * a + 1)) :
    AtLevel k x := by
  have hx : x ≠ 0 := by
    have hp : 0 < x.val := by rw [h]; positivity
    exact fun he => by simp [he] at hp
  refine ⟨hx, le_antisymm ?_ ((grid_iff hx).mp ⟨_, h⟩)⟩
  by_contra! hc
  have hd := (grid_iff hx).mpr (show k + 1 ≤ level x from hc)
  rw [h, pow_succ] at hd
  have := Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos k) hd
  omega

lemma AtLevel.separated {x y : V m} {k : ℕ}
    (hx : AtLevel k x) (hy : AtLevel k y) (hne : x ≠ y) :
    2 ^ k + 2 ^ k ≤ Nat.dist x.val y.val := by
  obtain ⟨a, ha⟩ := hx.odd
  obtain ⟨b, hb⟩ := hy.odd
  have hab : a ≠ b := by
    rintro rfl
    exact hne (Fin.ext (ha.trans hb.symm))
  rw [ha, hb, Nat.dist_mul_left, ← mul_two]
  exact Nat.mul_le_mul_left _ (by unfold Nat.dist; omega)

def parent (x : V m) : V m :=
  ⟨x.val - 2 ^ level x, lt_of_le_of_lt (Nat.sub_le _ _) x.isLt⟩

lemma parent_lt {x : V m} (hx : x ≠ 0) : (parent x).val < x.val :=
  Nat.sub_lt (Nat.pos_of_ne_zero (fun h => hx (Fin.ext h))) (Nat.two_pow_pos _)

lemma AtLevel.parent_grid {k : ℕ} {x : V m} (h : AtLevel k x) :
    2 ^ (k + 1) ∣ (parent x).val := by
  obtain ⟨a, ha⟩ := h.odd
  refine ⟨a, ?_⟩
  change x.val - 2 ^ level x = _
  rw [h.2, ha, mul_add, mul_one, Nat.add_sub_cancel, pow_succ, mul_assoc]

def link (x : V m) : Edge m := s(x, parent x)

lemma link_inj : Function.Injective (link (m := m)) := by
  intro x y he
  rcases Sym2.eq_iff.mp he with h | ⟨h, g⟩
  · exact h.1
  · have h₁ : x.val ≤ y.val := by rw [h]; exact Nat.sub_le _ _
    have h₂ : y.val ≤ x.val := by rw [← g]; exact Nat.sub_le _ _
    exact Fin.ext (le_antisymm h₁ h₂)

def span (e : Edge m) : ℕ :=
  Sym2.lift ⟨fun x y : V m => Nat.dist x.val y.val, fun _ _ => Nat.dist_comm ..⟩ e

def topEnd (e : Edge m) : V m :=
  Sym2.lift ⟨fun x y : V m => max x y, max_comm⟩ e

lemma span_link {x : V m} (hx : x ≠ 0) : span (link x) = 2 ^ level x := by
  change Nat.dist x.val (x.val - 2 ^ level x) = _
  have this : 2 ^ level x ≤ x.val :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (show x.val ≠ 0 from fun h => hx (Fin.ext h)))
      (Nat.ordProj_dvd x.val 2)
  rw [Nat.dist_eq_sub_of_le_right (Nat.sub_le _ _), Nat.sub_sub_self this]

lemma topEnd_link (x : V m) : topEnd (link x) = x :=
  max_eq_left (show parent x ≤ x from Nat.sub_le _ _)

def unit (m k : ℕ) : ℝ := 2 * (m : ℝ) + 2 - k

def price (e : Edge m) : ℝ :=
  (if link (topEnd e) = e then unit m (level (topEnd e)) else unit m 0 + 1) * span e

lemma price_link {x : V m} {k : ℕ} (h : AtLevel k x) :
    price (link x) = unit m k * (2 : ℝ) ^ k := by
  simp [price, topEnd_link, span_link h.1, h.2]

lemma unit_lower {k : ℕ} (hk : k < m) : (m : ℝ) + 1 ≤ unit m k := by
  unfold unit
  have : (k : ℝ) ≤ m := by exact_mod_cast hk.le
  linarith

lemma level_le (x : V m) : level x ≤ m := by
  by_cases hx : x = 0
  · simp [hx, level]
  exact (level_lt hx).le

lemma price_bounds (e : Edge m) :
    (span e : ℝ) ≤ price e ∧ price e ≤ (unit m 0 + 1) * span e := by
  unfold price
  have h : (level (topEnd e) : ℝ) ≤ m := by exact_mod_cast level_le (topEnd e)
  constructor
  · apply le_mul_of_one_le_left (by positivity)
    split <;> unfold unit <;> push_cast <;> linarith
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    split <;> unfold unit <;> push_cast <;> linarith

lemma price_nonneg (e : Edge m) : 0 ≤ price e :=
  (Nat.cast_nonneg _).trans (price_bounds e).1

lemma price_pos {x y : V m} (h : x ≠ y) : 0 < price s(x,y) :=
  lt_of_lt_of_le (Nat.cast_pos.mpr (Nat.dist_pos_of_ne (fun he => h (Fin.ext he))))
    (price_bounds s(x,y)).1

def OnGrid (k : ℕ) (e : Edge m) : Prop :=
  Sym2.lift ⟨fun x y : V m => 2 ^ k ∣ x.val ∧ 2 ^ k ∣ y.val,
    fun _ _ => propext and_comm⟩ e

lemma OnGrid.mono {j k : ℕ} {e : Edge m} (h : OnGrid k e) (hle : j ≤ k) :
    OnGrid j e := by
  induction e using Sym2.ind with
  | _ x y =>
    change 2 ^ k ∣ x.val ∧ 2 ^ k ∣ y.val at h
    exact And.intro (Nat.pow_dvd_of_le_of_pow_dvd hle h.1)
      (Nat.pow_dvd_of_le_of_pow_dvd hle h.2)

lemma AtLevel.link_grid {k : ℕ} {x : V m} (h : AtLevel k x) : OnGrid k (link x) :=
  And.intro h.grid (Nat.pow_dvd_of_le_of_pow_dvd (Nat.le_succ k) h.parent_grid)

/-- Edges charged when we replace missing shortcuts at scale k. -/
def LocalEdge (k : ℕ) (e : Edge m) : Prop :=
  ¬ OnGrid (k + 1) e ∧ (unit m k + 1) * span e ≤ price e

lemma not_local_link {k : ℕ} {x : V m} (h : AtLevel k x) : ¬ LocalEdge k (link x) := by
  intro hl
  have ht := hl.2
  rw [price_link h, span_link h.1, h.2, Nat.cast_pow, Nat.cast_ofNat] at ht
  linarith [show (0 : ℝ) < 2 ^ k by positivity]

def tent (k : ℕ) (x : V m) (t : ℕ) : ℕ := 2 ^ k - Nat.dist x.val t

def variation (k : ℕ) (x : V m) (e : Edge m) : ℕ :=
  Sym2.lift ⟨fun u v : V m => Nat.dist (tent k x u.val) (tent k x v.val),
    fun _ _ => Nat.dist_comm ..⟩ e

lemma tent_grid {k : ℕ} {x y : V m} (hx : AtLevel k x)
    (hy : 2 ^ k ∣ y.val) (hne : x ≠ y) : tent k x y.val = 0 := by
  have hd : 2 ^ k ∣ Nat.dist x.val y.val :=
    dvd_add (Nat.dvd_sub hx.grid hy) (Nat.dvd_sub hy hx.grid)
  exact Nat.sub_eq_zero_of_le <|
    Nat.le_of_dvd (Nat.dist_pos_of_ne (fun he => hne (Fin.ext he))) hd

lemma tent_coarse {k : ℕ} {x y : V m} (hx : AtLevel k x)
    (hy : 2 ^ (k + 1) ∣ y.val) : tent k x y.val = 0 :=
  tent_grid hx (Nat.pow_dvd_of_le_of_pow_dvd (Nat.le_succ k) hy)
    (by rintro rfl; exact hx.not_grid hy)

/-- Off the local edges, only the shortcut of x itself can change its tent. -/
lemma variation_zero {k : ℕ} {x : V m} {e : Edge m} (hx : AtLevel k x)
    (hne : e ≠ link x) (h : ¬LocalEdge k e) : variation k x e = 0 := by
  by_cases hg : OnGrid (k + 1) e
  · induction e using Sym2.ind with
    | _ u v =>
      change 2 ^ (k+1) ∣ u.val ∧ 2 ^ (k+1) ∣ v.val at hg
      change Nat.dist (tent k x u.val) (tent k x v.val) = 0
      rw [tent_coarse hx (y := u) hg.1, tent_coarse hx (y := v) hg.2, Nat.dist_self]
  have hlt : price e < (unit m k + 1) * span e :=
    lt_of_not_ge (fun he => h ⟨hg, he⟩)
  have he : link (topEnd e) = e ∧ k ≤ level (topEnd e) := by
    unfold price at hlt
    split at hlt
    · rename_i hl
      refine ⟨hl, ?_⟩
      by_contra! hh
      have hh' : (level (topEnd e) : ℝ) + 1 ≤ k := by exact_mod_cast hh
      exact hlt.not_ge (mul_le_mul_of_nonneg_right (by unfold unit; linarith) (by positivity))
    · exact False.elim (hlt.not_ge (mul_le_mul_of_nonneg_right (by unfold unit; simp) (by positivity)))
  let y := topEnd e
  have hy : y ≠ 0 := by
    intro hy
    apply hg
    rw [← he.1, show topEnd e = 0 from hy]
    exact And.intro (dvd_zero _) (by simp [parent])
  have hyk : AtLevel (level y) y := ⟨hy, rfl⟩
  have hxy : x ≠ y := by rintro rfl; exact hne he.1.symm
  rw [← he.1]
  change Nat.dist (tent k x y.val) (tent k x (parent y).val) = 0
  rw [tent_grid hx ((grid_iff hy).mpr he.2) hxy,
    tent_coarse hx (y := parent y) (Nat.pow_dvd_of_le_of_pow_dvd
      (Nat.succ_le_succ he.2) hyk.parent_grid), Nat.dist_self]

private lemma unit_step {k : ℕ} (A : Finset (V m))
    (hA : ∀ x ∈ A, AtLevel k x) (i : ℕ) :
    ∑ x ∈ A, Nat.dist (tent k x i) (tent k x (i+1)) ≤ 1 := by
  by_cases h : ∃ x ∈ A, tent k x i ≠ tent k x (i+1)
  · obtain ⟨x, hx, _hx⟩ := h
    rw [sum_eq_single_of_mem x hx]
    · unfold tent Nat.dist
      omega
    · intro y hy hne
      have := (hA y hy).separated (hA x hx) hne
      apply Nat.dist_eq_zero
      unfold tent Nat.dist at *
      omega
  · push Not at h
    rw [sum_eq_zero (fun x hx => Nat.dist_eq_zero (h x hx))]
    decide

private lemma tent_sum_le {k : ℕ} (A : Finset (V m))
    (hA : ∀ x ∈ A, AtLevel k x) {u v : ℕ} (h : u ≤ v) :
    ∑ x ∈ A, Nat.dist (tent k x u) (tent k x v) ≤ Nat.dist u v := by
  induction v, h using Nat.le_induction with
  | base => simp
  | succ v huv ih =>
    calc
      _ ≤ ∑ x ∈ A, (Nat.dist (tent k x u) (tent k x v) +
          Nat.dist (tent k x v) (tent k x (v+1))) :=
        sum_le_sum (fun _ _ => Nat.dist.triangle_inequality ..)
      _ ≤ Nat.dist u v + 1 := by rw [sum_add_distrib]; exact Nat.add_le_add ih (unit_step A hA v)
      _ = _ := by unfold Nat.dist; omega

lemma variation_sum {k : ℕ} (A : Finset (V m))
    (hA : ∀ x ∈ A, AtLevel k x) (e : Edge m) :
    ∑ x ∈ A, variation k x e ≤ span e := by
  induction e using Sym2.ind with
  | _ u v =>
    change ∑ x ∈ A, Nat.dist (tent k x u.val) (tent k x v.val) ≤ Nat.dist u.val v.val
    rcases le_total u.val v.val with huv | hvu
    · exact tent_sum_le A hA huv
    · simp_rw [Nat.dist_comm (tent k _ u.val) (tent k _ v.val), Nat.dist_comm u.val v.val]
      exact tent_sum_le A hA hvu

private lemma variation_walk {k : ℕ} (x : V m) {u v : V m}
    (p : (⊤ : SimpleGraph (V m)).Walk u v) (hp : p.IsPath) :
    Nat.dist (tent k x u.val) (tent k x v.val) ≤
      ∑ e ∈ p.edges.toFinset, variation k x e := by
  induction p with
  | nil => simp
  | @cons u w v h p ih =>
    have hn := hp.isTrail.edges_nodup
    rw [Walk.edges_cons, List.nodup_cons] at hn
    rw [Walk.edges_cons, List.toFinset_cons, sum_insert (by simpa using hn.1)]
    exact (Nat.dist.triangle_inequality _ (tent k x w.val) _).trans
      (Nat.add_le_add_left (ih hp.of_cons) _)

lemma variation_path {k : ℕ} {x : V m} (hx : AtLevel k x)
    (p : (⊤ : SimpleGraph (V m)).Path x 0) :
    2 ^ k ≤ ∑ e ∈ p.1.edges.toFinset, variation k x e := by
  have hv := variation_walk (k := k) x p.1 p.2
  rw [tent_coarse hx (y := 0) (dvd_zero _), Nat.dist_zero_right] at hv
  simpa [tent] using hv

end TruthMines.Results.BroadcastPotential
