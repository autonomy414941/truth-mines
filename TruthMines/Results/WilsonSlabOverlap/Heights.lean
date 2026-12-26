module

public import TruthMines.Results.WilsonSlabOverlap.Plane
public import TruthMines.Results.WilsonSlabOverlap.DirectionTest

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

open WilsonGradient

variable {N n : ℕ}

def height (j : Tests N) := 3*(2*j.1.val + if j.2 then 2 else 1)

theorem height_le (j : Tests N) : height j ≤ 6*N := by unfold height; split <;> omega

theorem height_separation (i j : Tests N) (h : (height i : ℤ) - height j ≤ 2)
    (h' : (height j : ℤ) - height i ≤ 2) : i = j := by
  rcases i with ⟨i,_|_⟩ <;> rcases j with ⟨j,_|_⟩ <;> simp [height] at * <;> omega

def sample (o : Plane) (z : Site n) (i : Tests N) := reach z o.d (height i)

@[simp] theorem sample_time (o : Plane) (z : Site n) (i : Tests N) :
    sample o z i 0 = z 0 := reach_other _ o.hd.ne' _

@[simp] theorem sample_width (o : Plane) (z : Site n) (i : Tests N) :
    width o z (sample o z i) = 0 := by simp [sample,width_column]

variable [NeZero n]

theorem axis_lower {x y : ZMod n} {m : ℕ} {k : ℤ}
    (h : x-y = (k : ZMod n)) (h₁ : m ≤ k.natAbs) (h₂ : m + k.natAbs ≤ n) :
    m ≤ axisDist x y := by
  obtain ⟨l,hl,hl'⟩ := axis_lift x y
  by_contra! hd
  have he : (n : ℤ) ∣ k-l := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    (by rw [Int.cast_sub,← hl,h,sub_self])
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs he (by omega)
  omega

theorem sample_separation (hn : 6*N+4 ≤ n) (o : Plane) (z : Site n) {i j : Tests N}
    (h : axisDist (sample o z i o.d) (sample o z j o.d) ≤ 2) : i = j := by
  let k := (height i : ℤ) - height j
  have h₁ := height_le i
  have h₂ := height_le j
  have hk : k.natAbs < 3 := by
    by_contra! he
    have he' : sample o z i o.d - sample o z j o.d = (k : ZMod n) := by
      simp [sample,k]
    have hl := axis_lower (n:=n) he' he (by unfold k; omega)
    omega
  unfold k at hk
  exact height_separation i j (by omega) (by omega)

theorem spaced (hn : 6*N+4 ≤ n) (o : Plane) (z : Site n) {e : Tests N → Edge n}
    (he : ∀ i, (e i).1 o.d = sample o z i o.d) :
    Function.Injective e ∧ Sparse (Finset.univ.image e) := by
  constructor
  · intro i j h
    apply sample_separation hn o z
    rw [← he,← he,h,axis_self]
    omega
  · intro p i j hi hj
    obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hi
    obtain ⟨l,_,hl⟩ := Finset.mem_image.mp hj
    have heq : k = l := by
      apply sample_separation hn o z
      rw [← he,← he,hk,hl]
      exact (axis_tri _ (p.1.1 o.d) _).trans
        (Nat.add_le_add (by rw [axis_symm]; exact face_axis p i o.d) (face_axis p j o.d))
    rw [heq,hl] at hk
    exact edge_inj (by omega) p hk.symm

end TruthMines.Results.WilsonSlabOverlap
