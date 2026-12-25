module

public import TruthMines.Results.UnitLengths.Cycle
public import TruthMines.Results.UnitLengths.Neighbors

/-!
# Burnside's alternative in prime degree

Two distinct non-diagonal orbitals give disjoint nonempty sets of
steps. Use the smaller of the two.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.UnitLengths
open Equiv MulAction

variable (G X : Type*) [Group G] [MulAction G X]

/-- Transitivity of each point stabilizer away from its fixed point. -/
def Two : Prop :=
  ∀ x y z : X, x ≠ y → x ≠ z → ∃ g : G, g • x = x ∧ g • y = z

variable {X} {p : ℕ} [hp : Fact p.Prime]

def pairOrbit (x y u v : X) : Prop := ∃ g : G, g • x = u ∧ g • y = v

lemma pairOrbit_smul (x y u v : X) (g : G) :
    pairOrbit G x y (g • u) (g • v) ↔ pairOrbit G x y u v := by
  constructor
  · rintro ⟨h,hh,hh'⟩
    exact ⟨g⁻¹*h, by rw [mul_smul, hh, inv_smul_smul], by rw [mul_smul, hh', inv_smul_smul]⟩
  · rintro ⟨h,hh,hh'⟩
    exact ⟨g*h, by rw [mul_smul, hh], by rw [mul_smul, hh']⟩

lemma short_steps (x y z : X) (hy : x ≠ y) (hz : x ≠ z)
    (h : ¬ pairOrbit G x y x z) (e : ZMod p ≃ X) (he : e 0 = x) :
    ∃ (w : X) (D : Finset (ZMod p)), 0 ∉ D ∧ D.Nonempty ∧ 2 * D.card < p ∧
      ∀ d, d ∈ D ↔ pairOrbit G x w x (e d) := by
  classical
  let S (w : X) := Finset.univ.filter fun d => pairOrbit G x w x (e d)
  have mem (w : X) (d : ZMod p) : d ∈ S w ↔ pairOrbit G x w x (e d) := by simp [S]
  have zero {w : X} (hw : x ≠ w) : 0 ∉ S w := by
    intro h0
    obtain ⟨g,hg,hg'⟩ := (mem w 0).mp h0
    exact hw ((toPerm g).injective (hg.trans (he.symm.trans hg'.symm)))
  have ne (w : X) : (S w).Nonempty :=
    ⟨e.symm w, (mem w _).mpr ⟨1,one_smul _ _, by rw [one_smul, e.apply_symm_apply]⟩⟩
  have dis : Disjoint (S y) (S z) := by
    refine Finset.disjoint_left.mpr fun d hy' hz' => h ?_
    obtain ⟨g,hg,hg'⟩ := (mem z _).mp hz'
    exact (pairOrbit_smul G x y x z g).mp (by rw [hg,hg']; exact (mem y _).mp hy')
  have bound : (S y).card + (S z).card < p := by
    rw [← Finset.card_union_of_disjoint dis]
    apply lt_of_lt_of_eq _ (ZMod.card p)
    exact Finset.card_lt_univ_of_notMem
      (show 0 ∉ S y ∪ S z from fun hd => (Finset.mem_union.mp hd).elim (zero hy) (zero hz))
  by_cases hn : 2 * (S y).card < p
  · exact ⟨y,S y,zero hy,ne y,hn,mem y⟩
  · exact ⟨z,S z,zero hz,ne z,by omega,mem z⟩

variable [Fintype X] [IsPretransitive G X]

theorem affine_action (hX : Fintype.card X = p) (h : ¬ Two G X) :
    ∃ e : ZMod p ≃ X, ∀ g : G, ∃ a b, ∀ x, e.symm (g • e x) = a*x + b := by
  unfold Two at h
  push Not at h
  obtain ⟨x,y,z,hy,hz,h⟩ := h
  obtain ⟨e,he,ht⟩ := coordinates G hX x
  have hn : ¬ pairOrbit G x y x z := by
    rintro ⟨g,hg,hg'⟩
    exact h g hg hg'
  obtain ⟨w,D,h0,hd,hc,hm⟩ := short_steps G x y z hy hz hn e he
  have test (u v : ZMod p) : v-u ∈ D ↔ pairOrbit G x w (e u) (e v) := by
    obtain ⟨g,hg⟩ := ht u
    rw [hm, ← pairOrbit_smul G x w x (e (v-u)) g, show g • x = e u by
      simpa only [add_zero,he] using hg 0, hg, add_sub_cancel]
  refine ⟨e,fun g => ?_⟩
  let f := (e.trans (toPerm g)).trans e.symm
  refine jump_affine D h0 hd hc f (fun u v => ?_)
  rw [test,test]
  change pairOrbit G x w (e (e.symm (g • e u))) (e (e.symm (g • e v))) ↔ _
  rw [e.apply_symm_apply,e.apply_symm_apply,pairOrbit_smul]

end TruthMines.Results.UnitLengths
