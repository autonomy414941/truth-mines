import TruthMines.SquarefulTriples.Cells

/-!
# An area constant without evaluating an integral

Refine two arbitrary meshes to almost equal heights and let the refinement
tend to infinity. Thus every lower sum is bounded by every upper sum.
-/

open Filter Finset Real Topology

noncomputable section

namespace SquarefulTriples.Form

variable (f : Form) {r s : ℝ}

lemma compare_discs (hr : 0 < r) (hs : 0 < s) :
    (#(f.disc r) : ℝ) / r^2 ≤ #(f.grid s) / (s^2 : ℝ) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have l := (tendsto_nat_floor_div_atTop (R := ℝ)).comp (tendsto_id.atTop_mul_const hs)
  have u := (tendsto_nat_ceil_div_atTop (R := ℝ)).comp (tendsto_id.atTop_mul_const hr)
  have hl := ((l.mul_const s).pow 2).const_mul (#(f.disc r) : ℝ)
  have hu := ((u.mul_const r).pow 2).const_mul (#(f.grid s) : ℝ)
  simp only [one_mul,Function.comp_def,id_eq] at hl hu
  apply le_of_tendsto_of_tendsto hl hu
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_id.atTop_mul_const hs).eventually (eventually_ge_atTop 1)] with x hx hxs
  change 1 ≤ x*s at hxs
  have hk : 0 < ⌊x*s⌋₊ := Nat.floor_pos.mpr hxs
  have hm : 0 < ⌈x*r⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hkm : (⌊x*s⌋₊ : ℝ)*r ≤ ⌈x*r⌉₊ * (s : ℝ) := by
    calc
      _ ≤ (x*s)*r := by gcongr; exact Nat.floor_le (by positivity)
      _ = x*r*s := by ring
      _ ≤ _ := by gcongr; exact Nat.le_ceil _
  have h := (f.mesh hr.le _ hk).1.trans
    ((card_le_card (f.disc_mono (by positivity) hkm)).trans (f.mesh hs.le _ hm).2)
  have h' := (Nat.cast_le (α := ℝ)).mpr h
  push_cast at h'
  rw [show (⌊x*s⌋₊ : ℝ)/(x*s)*s = ⌊x*s⌋₊ / x by field_simp,
      show (⌈x*r⌉₊ : ℝ)/(x*r)*r = ⌈x*r⌉₊ / x by field_simp,div_pow,div_pow,
      ← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa only [mul_comm] using h'

def area : ℝ := ⨆ r : {x : ℝ // 0 < x}, (#(f.disc r.val) : ℝ) / r.val^2

lemma area_upper (hr : 0 < r) : f.area ≤ #(f.grid r) / (r^2 : ℝ) :=
  ciSup_le (fun _ => f.compare_discs (by exact Subtype.property _) hr)

lemma area_le_one : f.area ≤ 1 :=
  ciSup_le fun r => div_le_one_of_le₀ (f.card_disc r.property.le) (sq_nonneg _)

lemma area_lower (hr : 0 < r) : (#(f.disc r) : ℝ) / r^2 ≤ f.area := by
  refine le_ciSup (f := fun s : {x : ℝ // 0 < x} => (#(f.disc s.val) : ℝ) / s.val^2)
    ?_ ⟨r,hr⟩
  exact ⟨1,by rintro _ ⟨s,rfl⟩; exact div_le_one_of_le₀ (f.card_disc s.property.le) (sq_nonneg _)⟩

lemma area_pos : 0 < f.area := by
  let r : ℝ := f.a + (f.b : ℝ) + 1
  have hr : 0 < r := by unfold r; positivity
  have hw : (1,1) ∈ f.disc r := by
    rw [f.mem_disc hr.le]
    refine ⟨?_,by decide,by decide⟩
    simp only [quad,one_pow,mul_one,Nat.cast_add]
    unfold r
    nlinarith [Nat.cast_nonneg (α := ℝ) f.a,Nat.cast_nonneg (α := ℝ) f.b]
  exact lt_of_lt_of_le (div_pos (by exact_mod_cast card_pos.mpr ⟨_,hw⟩) (by positivity))
    (f.area_lower hr)

lemma cell_discrepancy {m : ℕ} [NeZero m] (hr : 0 < r) (z : ClassPair m) :
    |(#(f.cell r z) : ℝ) - f.area * (r/m)^2| ≤ 2*(r+1) := by
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast NeZero.pos m
  have hd : 0 < r/m := by positivity
  have h₁ := f.cell_lower hd.le z
  have h₂ := f.cell_upper hd.le z
  rw [mul_div_cancel₀ _ (by positivity : (m : ℝ) ≠ 0)] at h₁ h₂
  have h₃ := (div_le_iff₀ (by positivity)).mp (f.area_lower hd)
  have h₄ := (le_div_iff₀ (by positivity)).mp (f.area_upper hd)
  have h₅ := f.grid_diff hd.le
  have h₆ := div_le_self hr.le hm
  have h₇ := (Nat.cast_le (α := ℝ)).mpr h₁
  have h₈ := (Nat.cast_le (α := ℝ)).mpr h₂
  rw [abs_le]
  constructor <;> linarith

end SquarefulTriples.Form
