module

public import TruthMines.Results.SubWeyl.Centered

/-!
# From logarithmic orders to uniform estimates

Normalize simultaneously by the conductor, volume and the size of a
putative violation. The last factor includes the compact range and
eliminates any need to choose a distinguished large place.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl

open Filter Topology Real

namespace Scale

variable {L : Scale} {g : ℕ → ℝ} {t : ℝ}

theorem Size.rpow (h : L.Size g t) (b : ℝ) :
    L.Size (fun i => g i ^ b) (b*t) := by
  refine ⟨h.pos.mono fun i hi => Real.rpow_pos_of_pos hi _, (h.lim.const_mul b).congr' ?_⟩
  filter_upwards [h.pos] with i hi
  rw [Real.log_rpow hi]
  ring

theorem Size.unique {s : ℝ} (h : L.Size g t) (h' : L.Size g s) : t = s :=
  le_antisymm (h.le h'.upper) (h'.le h.upper)

theorem bounded_log (hg : ∀ᶠ i in L.F, 1 ≤ g i ∧ g i ≤ L.X 1 i) :
    ∃ t, 0 ≤ t ∧ L.Size g t := by
  have hp : ∀ᶠ i in L.F, 0 < g i := hg.mono fun i e => zero_lt_one.trans_le e.1
  have hs : L.Upper (fun i => (g i)⁻¹) 0 :=
    (L.upper_const 1).mono (hg.mono fun i e => inv_le_one_of_one_le₀ e.1)
  obtain ⟨t,ht,_,h⟩ := extract hp ((L.size_X 1).upper.mono (hg.mono fun _ e => e.2)) hs
  exact ⟨t,by simpa using ht,h⟩

theorem realize {h : ℕ → ℝ} (hh : Tendsto h atTop atTop) (hp : ∀ i, 0 < h i) :
    ∃ L : Scale, L.F ≤ atTop ∧ L.X 1 = h := by
  have he := Real.tendsto_log_atTop.comp hh
  let L : Scale := ⟨Ultrafilter.of atTop,fun i => log (h i),he.mono_left (Ultrafilter.of_le _)⟩
  exact ⟨L, Ultrafilter.of_le _, funext fun i => by
    rw [X,one_mul,show L.H i = log (h i) by rfl,exp_log (hp i)]⟩

end Scale

end TruthMines.Results.SubWeyl
