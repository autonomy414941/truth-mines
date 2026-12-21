module

public import TruthMines.PairedTrees.Exposures
public import TruthMines.PairedTrees.Switches

/-! A uniform lower bound for drawing two new endpoints of prescribed
types. We charge at most two used vertices per recorded query on each
side, plus the current source, even for histories with repeated queries. -/

@[expose] public noncomputable section

open scoped Classical
open Finset Matrix
namespace TruthMines.PairedTrees

open scoped ComplexOrder

namespace Population
variable {T A B X Y : Type} {P S : T → Type} [Fintype A] [Fintype B]
  {a : Model A P} {b : Model B S}
variable [Fintype T] [Fintype X] [Fintype Y]
variable {d : Population a b X Y} {h : Log T X Y} {x y z : X × Y} {s : Letter T}

variable {ρ : ℝ} {L : ℕ}

/-- A reserve of `2 * L + 1` copies of every type beyond a fixed
positive proportion is sufficient for histories of length at most L. -/
def Stock {M N : Type} [Fintype M] (τ : M → N) (ρ : ℝ) (L : ℕ) : Prop :=
  ∀ c, ρ * Fintype.card M + (2 * (L : ℝ) + 1) ≤
    ((univ.filter fun x => τ x = c).card : ℝ)

def Enough (d : Population a b X Y) (ρ : ℝ) (L : ℕ) : Prop :=
  Stock d.left ρ L ∧ Stock d.right ρ L

section
variable {M N : Type} [Fintype M] {τ : M → N}

def remaining (τ : M → N) (c : N) (W : Finset M) : Finset M :=
  (univ.filter fun x => τ x = c) \ W

theorem Stock.bound (hs : Stock τ ρ L) (c : N) (W : Finset M)
    (hw : W.card ≤ 2 * L + 1) :
    ρ * Fintype.card M ≤ ((remaining τ c W).card : ℝ) := by
  let V := univ.filter fun x => τ x = c
  have he : V.card ≤ (remaining τ c W).card + W.card :=
    (card_le_card (show V ⊆ remaining τ c W ∪ W from by
      intro i hi
      by_cases h : i ∈ W
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hi, h⟩))).trans (card_union_le ..)
  have he' : (V.card : ℝ) ≤ ((remaining τ c W).card : ℝ) + W.card := by exact_mod_cast he
  have hw' : (W.card : ℝ) ≤ 2 * (L : ℝ) + 1 := by exact_mod_cast hw
  have hc : ρ * Fintype.card M + (2 * (L : ℝ) + 1) ≤ (V.card : ℝ) := hs c
  exact le_of_add_le_add_right ((hc.trans he').trans (add_le_add le_rfl hw'))

end

def candidates (d : Population a b X Y) (h : Log T X Y) (x : X × Y)
    (r : A) (v : B) : Finset (X × Y) :=
  remaining d.left r ((insert x (used h)).image Prod.fst) ×ˢ
    remaining d.right v ((insert x (used h)).image Prod.snd)

omit [Fintype T] in
theorem candidate_info {r : A} {v : B} (hy : y ∈ d.candidates h x r v) :
    d.left y.1 = r ∧ d.right y.2 = v ∧ Fresh h x y := by
  obtain ⟨hl, hr⟩ := mem_product.mp hy
  obtain ⟨hl', h₁⟩ := mem_sdiff.mp hl
  obtain ⟨hr', h₂⟩ := mem_sdiff.mp hr
  refine ⟨(mem_filter.mp hl').2, (mem_filter.mp hr').2, fun z hz => ⟨?_, ?_⟩⟩
  · intro he
    exact h₁ (mem_image.mpr ⟨z, hz, he⟩)
  · intro he
    exact h₂ (mem_image.mpr ⟨z, hz, he⟩)

omit [Fintype T] in
theorem Enough.candidate_count (hd : d.Enough ρ L) (hp : 0 ≤ ρ)
    (hl : h.length ≤ L) (x : X × Y) (r : A) (v : B) :
    ρ ^ 2 * Fintype.card (X × Y) ≤ ((d.candidates h x r v).card : ℝ) := by
  have hw : (insert x (used h)).card ≤ 2 * L + 1 :=
    (card_insert_le ..).trans (Nat.add_le_add_right
      ((used_size h).trans (Nat.mul_le_mul_left 2 hl)) 1)
  unfold candidates
  rw [card_product, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul, sq,
    mul_mul_mul_comm]
  exact mul_le_mul (hd.1.bound _ _ (card_image_le.trans hw))
    (hd.2.bound _ _ (card_image_le.trans hw)) (mul_nonneg hp (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)

end Population

namespace Population
variable {T A B X Y : Type} {P S : T → Type} [Fintype A] [Fintype B]
  {a : Model A P} {b : Model B S}
variable [Fintype T] [Fintype X] [Fintype Y]
variable {d : Population a b X Y} {h : Log T X Y} {x y z : X × Y} {s : Letter T}

variable {ρ : ℝ} {L : ℕ}

theorem Enough.ask {n : ℕ} {g : Log T X Y → Prop}
    (hd : d.Enough ρ L) (hp : 0 ≤ ρ) (hl : h.length ≤ L)
    {i : P s.2} {j : S s.2} (hx : d.carries x s i j) (hf : d.Free h x s)
    {r : A} {v : B} (hr : a.sees r (rev s) i) (hv : b.sees v (rev s) j)
    (step : ∀ y, d.left y.1 = r → d.right y.2 = v → Fresh h x y →
      Trial d.query (ρ ^ 2) g (((x, s), y) :: h) n) :
    Trial d.query (ρ ^ 2) g h (n + 1) := by
  let F := d.candidates h x r v
  refine .ask (x, s) F ?_ ?_
  · have hc : ∀ y ∈ F, d.carries y (rev s) i j ∧ d.Free h y (rev s) := by
      intro y hy
      obtain ⟨hl', hr', hfr⟩ := candidate_info hy
      exact ⟨⟨hl'.symm ▸ hr, hr'.symm ▸ hv⟩, hfr.free d _⟩
    have hg := switch_count hx hf F hc
    let N := (pool d.query h).card
    let M := ((pool d.query h).filter (fun ω => d.query ω (x, s) ∈ F)).card
    have hg' : (N : ℝ) * F.card ≤ (M : ℝ) * Fintype.card (X × Y) := by exact_mod_cast hg
    have hn := mul_le_mul_of_nonneg_left (hd.candidate_count hp hl x r v) (Nat.cast_nonneg (α := ℝ) N)
    rw [← mul_assoc, mul_comm (N : ℝ)] at hn
    have hcard : 0 < (Fintype.card (X × Y) : ℝ) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
    have hh : ρ ^ 2 * N ≤ (M : ℝ) := le_of_mul_le_mul_right (hn.trans hg') hcard
    convert hh using 1
    unfold M
    congr 3
  · intro y hy
    obtain ⟨hl', hr', hfr⟩ := candidate_info hy
    exact step y hl' hr' hfr

omit [Fintype T] in
theorem Enough.start [Nonempty X] [Nonempty Y] (hd : d.Enough ρ L) (hp : 0 < ρ)
    (hl : h.length ≤ L) (r : A) (v : B) :
    ∃ x, d.left x.1 = r ∧ d.right x.2 = v ∧ ∀ s, d.Free h x s := by
  let z : X × Y := Classical.choice inferInstance
  have hc := hd.candidate_count hp.le hl z r v
  have hpos : 0 < ρ ^ 2 * Fintype.card (X × Y) :=
    mul_pos (pow_pos hp _) (Nat.cast_pos.mpr Fintype.card_pos)
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.cast_pos.mp (hpos.trans_le hc))
  obtain ⟨hl', hr', hfr⟩ := candidate_info hx
  exact ⟨x, hl', hr', hfr.free d⟩

end Population

end TruthMines.PairedTrees
