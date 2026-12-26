module

public import TruthMines.Results.DihedralPoints.Descent

/-!
# A disjoint finite family of power maps

Choose one multiplier for each distinct image on the order. The
choice is independent of the height bound.
-/

@[expose] public section

open TruthMines.Core.NumberTheory.Campana Finset
open scoped Classical

noncomputable section

namespace DihedralPoints

variable {f : Form} {k : ℕ} {α F G : O f} {A : ℕ}

lemma embed_ne {v : O f} (h : v ≠ 0) : embed f v ≠ 0 :=
  fun e => h (embed_injective f (e.trans (map_zero _).symm))

lemma Represents.swap (h : Represents k F α) (hα : α ≠ 0)
    (h' : Represents k G α) : Represents k G F := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := h'
  have hn : x^k ≠ 0 := right_ne_zero_of_mul (hx ▸ embed_ne hα : embed f F * x^k ≠ 0)
  exact ⟨y/x, by rw [div_pow,← mul_div_assoc,div_eq_iff hn,hy,hx]⟩

lemma Represents.trans (h : Represents k G F) (h' : Represents k F α) :
    Represents k G α := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := h'
  exact ⟨x*y,by rw [mul_pow,← mul_assoc,hx,hy]⟩

lemma Represents.eq (h : Represents k F α) (hα : α ≠ 0)
    (h' : Represents k G α) : Represents k F = Represents k G := by
  funext β
  exact propext ⟨(h.swap hα h').trans, (h'.swap hα h).trans⟩

variable (f k)

def candidates : Finset (O f × ℕ) :=
  ((box f (f.a * f.c * (1 + disc f)^k)) ×ˢ Icc 1 (1 + disc f)).filter
    (fun p => Admissible k p.1 p.2)

lemma mem_candidates (p : O f × ℕ) :
    p ∈ candidates f k ↔ Admissible k p.1 p.2 := by
  refine mem_filter.trans (and_iff_right_of_imp ?_)
  intro hp
  refine mem_product.mpr ⟨in_box f ?_,mem_Icc.mpr ⟨hp.pos,hp.bound⟩⟩
  rw [hp.norm]
  have := hp.bound
  gcongr

def chooseRep (P : O f → Prop) : O f × ℕ :=
  if h : ∃ p ∈ candidates f k, Represents k p.1 = P then h.choose else 0

def reps : Finset (O f × ℕ) :=
  (candidates f k).image (fun p => chooseRep f k (Represents k p.1))

variable {f k}

lemma rep_spec {p : O f × ℕ} (h : p ∈ candidates f k) :
    chooseRep f k (Represents k p.1) ∈ candidates f k ∧
    Represents k (chooseRep f k (Represents k p.1)).1 = Represents k p.1 := by
  have he : ∃ q ∈ candidates f k, Represents k q.1 = Represents k p.1 := ⟨_,h,rfl⟩
  rw [chooseRep,dite_eq_left he]
  exact he.choose_spec

lemma admissible_rep {p : O f × ℕ} (hp : p ∈ reps f k) : Admissible k p.1 p.2 := by
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  exact (mem_candidates ..).mp (rep_spec hq).1

lemma rep_fixed {p : O f × ℕ} (hp : p ∈ reps f k) :
    chooseRep f k (Represents k p.1) = p := by
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  rw [(rep_spec hq).2]

theorem unique_rep (hk : 0 < k) {B : ℝ} (h : Signed f k B α) :
    ∃! p : O f × ℕ, p ∈ reps f k ∧ Represents k p.1 α := by
  obtain ⟨F,A,hF,ha⟩ := descent hk h
  have hc : (F,A) ∈ candidates f k := (mem_candidates ..).mpr hF
  refine ⟨chooseRep f k (Represents k F),⟨mem_image.mpr ⟨(F,A),hc,rfl⟩,?_⟩,?_⟩
  · have hh := (rep_spec hc).2
    exact (congrFun hh α).mpr ha
  · rintro p ⟨hp,he⟩
    rw [← he.eq h.ne_zero ha,rep_fixed hp]

lemma card_reps (f : Form) (k : ℕ) :
    #(reps f k) ≤ (2 * (f.a * f.c * (1 + disc f)^k) + 1)^2 * (1 + disc f) := by
  refine card_image_le.trans (card_filter_le _ _ |>.trans ?_)
  rw [card_product,Nat.card_Icc]
  exact Nat.mul_le_mul (card_box ..) (by omega)

end DihedralPoints
