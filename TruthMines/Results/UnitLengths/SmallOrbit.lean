module

public import TruthMines.Results.UnitLengths.Transport
public import TruthMines.Results.UnitLengths.Design

/-!
# Small orbits for orthogonally equivalent actions

Transfer the indicator of a small invariant subset to the doubly
transitive side. Its two possible values are rational. Taking its
inner product with a translate recovers an integer overlap.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.UnitLengths
open MulAction

variable {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]
    [Fintype X] [Fintype Y] [IsPretransitive G X] {p : ℕ} [hp : Fact p.Prime]

lemma small_orbit (hX : Fintype.card X = p) (h : Two G X) (T : Transport G X Y)
    (x z : X) (hx : x ≠ z) (S : Finset Y) (hne : S.Nonempty) (hs : 2*S.card ≤ p)
    (hi : ∀ g ∈ stabilizer G x, ∀ y, g • y ∈ S ↔ y ∈ S) : S.card = 1 := by
  classical
  let u (y : Y) : ℚ := if y ∈ S then 1 else 0
  have inv (g : G) (hg : g ∈ stabilizer G x) (v : X) : T.map u (g • v) = T.map u v := by
    have hu : (fun y => u (g • y)) = u := by ext; simp [u,hi g hg]
    exact congrFun ((T.move g u).symm.trans (congrArg T.map hu)) v
  let b := T.map u z
  let t := T.map u x - b
  have ht : T.map u = peak x t b := h.peak x z hx _ inv
  obtain ⟨g,hg⟩ := exists_smul_eq G z x
  let v (y : Y) := u (g • y)
  have hv : T.map v = peak z t b := by
    rw [show v = _ from rfl, T.move, ht]
    exact hg ▸ peak_reindex (toPerm g) z t b
  let l := (S.filter fun y => g • y ∈ S).card
  have mu : (∑ y, u y) = (S.card : ℚ) := by
    simp [u]
  have uu : u ⬝ᵥ u = (S.card : ℚ) := by
    simp [u,dotProduct]
  have uv : u ⬝ᵥ v = (l : ℚ) := by
    simp only [u,v,dotProduct,ite_mul,one_mul,zero_mul,← Finset.sum_filter]
    simp [l]
  apply design_singleton (Finset.card_pos.mpr hne) hs (l := l) (t := t) (b := b)
  · rwa [← T.mass,ht,sum_peak,hX] at mu
  · rw [← T.dot,ht,dot_peak,ite_eq_left rfl,hX] at uu
    exact uu
  · rw [← T.dot,ht,hv,dot_peak,ite_eq_right hx,zero_add,hX] at uv
    exact uv

lemma Two.fixed (h : Two G X) (hX : Fintype.card X = p) (hY : Fintype.card Y = p)
    (T : Transport G X Y) (x z : X) (hx : x ≠ z) (u : Y → ℚ)
    (hu : ∃ a b, u a ≠ u b) (hi : ∀ g ∈ stabilizer G x, ∀ y, u (g • y) = u y) :
    ∃ y : Y, stabilizer G x ≤ stabilizer G y := by
  classical
  obtain ⟨a,b,hab⟩ := hu
  let S (c : Y) := Finset.univ.filter fun y => u y = u c
  have mem (c y : Y) : y ∈ S c ↔ u y = u c := by simp [S]
  have dis : Disjoint (S a) (S b) := Finset.disjoint_left.mpr fun y ha hb =>
    hab (((mem a y).mp ha).symm.trans ((mem b y).mp hb))
  have bound : (S a).card + (S b).card ≤ p := by
    rw [← Finset.card_union_of_disjoint dis,← hY]
    exact Finset.card_le_univ _
  obtain ⟨c,hc⟩ : ∃ c, 2 * (S c).card ≤ p := by
    by_cases ha : 2 * (S a).card ≤ p
    · exact ⟨a,ha⟩
    · exact ⟨b,by omega⟩
  have inv (g : G) (hg : g ∈ stabilizer G x) (y : Y) : g • y ∈ S c ↔ y ∈ S c := by
    rw [mem,mem,hi g hg]
  have he := small_orbit hX h T x z hx (S c) ⟨c,(mem c c).mpr rfl⟩ hc inv
  obtain ⟨y,hy⟩ := Finset.card_eq_one.mp he
  refine ⟨y,fun g hg => ?_⟩
  have hm := inv g hg y
  rw [hy, Finset.mem_singleton,Finset.mem_singleton] at hm
  exact hm.mpr rfl

end TruthMines.Results.UnitLengths
