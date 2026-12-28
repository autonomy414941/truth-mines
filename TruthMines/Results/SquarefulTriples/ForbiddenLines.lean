module

public import TruthMines.Results.SquarefulTriples.SievedDisks
public import TruthMines.Results.SquarefulTriples.RootSlices

/-!
# Congruences as excluded subgroups of the plane
-/

open Finset

@[expose] public noncomputable section

namespace SquarefulTriples

namespace Grid

variable {p : ℕ}

def lin (a b : ZMod p) : Dir →+ ZMod p where
  toFun w := a*w.1+b*w.2
  map_zero' := by simp
  map_add' u v := by simp; ring

lemma exclude_line (hp : 0 < p) (a b : ZMod p) (P : Dir → Prop)
    (he : ∀ w, P w ↔ a*w.1+b*w.2 ≠ 0) : Exclusion P := by
  refine ⟨(lin a b).ker,⟨p,by exact_mod_cast hp,fun w => ?_⟩,fun w => he w⟩
  rw [AddMonoidHom.mem_ker,map_zsmul]
  simp

lemma exclude_mixed : Exclusion mixedParity := by
  apply exclude_line (p := 2) (by decide) 1 1
  intro w
  rw [one_mul,one_mul,← Int.cast_add,ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.dvd_iff_emod_eq_zero]
  norm_num only [Nat.cast_ofNat]
  unfold mixedParity
  omega

end Grid

namespace Tangent

open Grid

variable {p : ℕ} [Fact p.Prime] {A B C : ZMod p}

theorem exclude (hp : p.Prime) (hn : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) (hd : A*C = B^2) (P : Dir → Prop)
    (he : ∀ w, P w ↔ quad A B C (reduce p w) ≠ 0) : Exclusion P := by
  by_cases ha : A = 0
  · have hb : B = 0 := by simpa [ha] using hd.symm
    subst A B
    have hc : C ≠ 0 := by simpa using hn
    apply exclude_line hp.pos 0 1
    intro w
    rw [he,ne_eq,vertical hc,zero_mul,zero_add,one_mul]
    rfl
  · apply exclude_line hp.pos 1 (-(-B/A))
    intro w
    rw [he,one_mul,neg_mul,← sub_eq_add_neg,ne_eq,as_square ha hd,ne_eq,sub_eq_zero]
    rfl

end Tangent

namespace Form.Slope

variable {f : Form} (h : f.Coprime) (s : Roots f.cube)

lemma exclude_odd (b : Bool) {p : ℕ} (hp : p ∈ f.odds) : Grid.Exclusion (localUnit h s b p) := by
  obtain ⟨ho,hp,hd⟩ := mem_odds.mp hp
  have : Fact p.Prime := ⟨hp⟩
  have ht := (row_good h s hp hd).turn b
  apply Tangent.exclude hp (ht.nonzero hp ho) ht.determinant
  intro w
  simp only [localUnit,← ZMod.intCast_zmod_eq_zero_iff_dvd,Coord.dot_py]
  push_cast
  rfl

def condition (b : Bool) (p : ℕ) := if p = 2 then mixedParity else localUnit h s b p

lemma exclusion (b : Bool) : ∀ p ∈ insert 2 f.odds, Grid.Exclusion (condition h s b p) := by
  intro p hp
  rcases mem_insert.mp hp with he|ho
  · subst p
    simpa [condition] using Grid.exclude_mixed
  · simpa [condition,(mem_odds.mp ho).1] using exclude_odd h s b ho

lemma allowed_conditions (b : Bool) (hk : 2 ∣ f.weight → b = kept (rowAt h s 2)) (w : Dir) :
    allowed h s b w ↔ ∀ p ∈ insert 2 f.odds, condition h s b p w := by
  have he : (∀ p ∈ insert 2 f.odds, condition h s b p w) ↔
      mixedParity w ∧ ∀ p ∈ f.odds, localUnit h s b p w := by
    rw [forall_mem_insert]
    simp only [condition,↓reduceIte]
    exact and_congr_right fun _ => forall_congr' fun p => forall_congr' fun hp => by
      simp [(mem_odds.mp hp).1]
  rw [allowed,clear_iff,he]
  refine and_congr_right fun hw => ⟨?_,?_⟩
  · intro hu p hp
    obtain ⟨_,hp,hd⟩ := mem_odds.mp hp
    exact hu p hp hd
  · intro hu p hp hd
    by_cases h2 : p = 2
    · subst p
      exact ((row_good h s hp hd).at_two hw b).mpr (hk hd)
    exact hu p (mem_odds.mpr ⟨h2,hp,hd⟩)

end Form.Slope
end SquarefulTriples
