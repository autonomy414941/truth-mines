module

public import TruthMines.Results.SquarefulTriples.AxisUnion

/-!
# The signed remainder away from the two axes
-/

open Filter Finset Real Topology

@[expose] public noncomputable section

namespace SquarefulTriples

open scoped Classical in
def outsideMass (f : Form) := if f.OffAxis then f.coefficient else 0

def outsideConstant := ∑' f, outsideMass f

def outsideCount (B : ℝ) (f : Form) : ℝ :=
  #((outside B).filter fun a => key a = f)

lemma outside_fibers (B : ℝ) :
    HasSum (outsideCount B) (#(outside B) : ℝ) := by
  let S := (outside B).image key
  have he : #(outside B) = ∑ f ∈ S, #((outside B).filter fun a => key a = f) :=
    card_eq_sum_card_fiberwise (f := key) (fun _ ht => mem_image_of_mem key ht)
  rw [he,Nat.cast_sum]
  apply hasSum_sum_of_ne_finset_zero
  intro f hf
  have h : ((outside B).filter fun a => key a = f) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro a ha
    obtain ⟨ha,he'⟩ := mem_filter.mp ha
    exact hf (mem_image.mpr ⟨a,ha,he'⟩)
  simp [outsideCount,h]

lemma outsideMass_summable : Summable outsideMass := by
  apply Summable.of_norm_bounded summable_coefficient.norm
  intro f
  unfold outsideMass
  split
  · exact le_rfl
  · simp

lemma outside_error (B : ℝ) (f : Form) :
    ‖outsideCount B f - outsideMass f * √B‖ = offError 0 B f := by
  classical
  by_cases h : f.OffAxis
  · have he : ((outside B).filter fun a => key a = f) = f.fiber B := by
      ext a
      rw [mem_filter,outside,mem_filter,Form.fiber,mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun ha => ⟨⟨ha.1,ha.2.symm ▸ h⟩,ha.2⟩⟩
    simp [outsideCount,he,outsideMass,h,offError,error]
  · have he : ((outside B).filter fun a => key a = f) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro a ha
      rw [mem_filter,outside,mem_filter] at ha
      exact h (ha.2 ▸ ha.1.2)
    simp [outsideCount,he,outsideMass,h,offError]

lemma outside_estimate :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 1 ≤ B →
      |(#(outside B):ℝ) - outsideConstant * √B| ≤ C * B^((7:ℝ)/20) := by
  obtain ⟨C,hC,h⟩ := off_upper (le_refl 0) (by norm_num) (by norm_num : (0:ℝ) < 1/60)
  refine ⟨C,hC,?_⟩
  intro B hB
  have ha := outside_fibers B
  have hb := outsideMass_summable.hasSum.mul_right (√B)
  have he := norm_tsum_le_tsum_norm (ha.sub hb).summable.norm
  rw [(ha.sub hb).tsum_eq,Real.norm_eq_abs] at he
  simp only [outside_error] at he
  exact he.trans ((h B hB).2.trans_eq (by norm_num))

end SquarefulTriples
