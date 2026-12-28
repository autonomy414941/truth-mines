module

public import TruthMines.Results.SquarefulTriples.PlanarShift
public import TruthMines.Results.SquarefulTriples.Cells
public import TruthMines.Results.SquarefulTriples.Parity

/-!
# Lattice density in a specified residue class
-/

open Filter Real Topology

@[expose] public noncomputable section

namespace SquarefulTriples

def reduce (m : ℕ) (w : Dir) : ClassPair m := (w.1,w.2)

namespace Planar

variable {m : ℕ} (b : PlaneBasis) (i : ClassPair m) {r : ℝ}

def representative : Dir := (i.1.cast,i.2.cast)

lemma reduce_rep : reduce m (representative i) = i := by
  simp [representative,reduce]

lemma class_rep (w : Dir) : reduce m w = i ↔ ∃ v, dilate m v + representative i = w := by
  constructor
  · intro h
    have hu : reduce m (w-representative i) = (0,0) := by
      have he : reduce m (w-representative i) = reduce m w - reduce m (representative i) := by
        simp [reduce]
      rw [he,h,reduce_rep,sub_self]
      rfl
    simp only [reduce,Prod.mk.injEq,ZMod.intCast_zmod_eq_zero_iff_dvd] at hu
    obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := hu
    exact ⟨(x,y),eq_sub_iff_add_eq.mp (Prod.ext hx.symm hy.symm)⟩
  · rintro ⟨v,rfl⟩
    simp [reduce,dilate,representative]

lemma place_class (hm : 0 < m) (w : Dir) :
    place b (dilate m w + representative i) =
      (m : ℝ) • (place b w + (m : ℝ)⁻¹ • place b (representative i)) := by
  rw [smul_add,smul_inv_smul₀ (by positivity)]
  simp [place,dilate,Complex.real_smul]
  ring

def sector (r : ℝ) := {w | reduce m w = i ∧ ‖place b w‖ ≤ r}

lemma sector_card (hm : 0 < m) (n : ℕ) (r : ℝ) :
    (sector b i (n*r)).ncard =
      (shifted b ((m : ℝ)⁻¹ • place b (representative i)) (n*(r/m))).ncard := by
  have hp : (0 : ℝ) < m := by positivity
  let g (w : Dir) := dilate m w + representative i
  have hg : Function.Injective g := fun _ _ he =>
    dilate_inj (by positivity) (add_right_cancel he)
  rw [← Set.ncard_image_of_injective (shifted b ((m : ℝ)⁻¹ • place b (representative i)) (n*(r/m))) hg]
  congr 1
  ext w
  simp only [sector,Set.mem_ofPred_eq,class_rep,Set.mem_image,shifted,g]
  have h (v : Dir) : ‖place b (dilate m v + representative i)‖ ≤ n*r ↔
      ‖place b v + (m : ℝ)⁻¹ • place b (representative i)‖ ≤ n*(r/m) := by
    rw [place_class b i hm,norm_smul,Real.norm_of_nonneg hp.le,← mul_div_assoc,
      le_div_iff₀ hp,mul_comm (m : ℝ)]
  constructor
  · rintro ⟨⟨v,rfl⟩,hv⟩
    exact ⟨v,(h v).mp hv,rfl⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨⟨v,rfl⟩,(h v).mpr hv⟩

theorem sector_limit (hm : 0 < m) (hr : 0 < r) :
    Tendsto (fun n : ℕ => ((sector b i (n*r)).ncard : ℝ) / (n : ℝ)^2) atTop
      (𝓝 (r^2 * π / |Complex.basisOneI.det b| / (m : ℝ)^2)) := by
  simp_rw [sector_card b i hm]
  rw [show r^2 * π / |Complex.basisOneI.det b| / (m : ℝ)^2 =
    (r/m)^2 * π / |Complex.basisOneI.det b| by ring]
  exact shift_limit b _ (by positivity)

end Planar
end SquarefulTriples
