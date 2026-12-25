/-
The application of the center sampling bounds below adapts E160Upper/CentreGlue.lean
by Danil Pokulevskii (Apache-2.0). See NOTICE.md for the source and changes.
-/
module

public import TruthMines.Results.ProgressionColors.Parameters

/-! # Constructing the digit-box coloring at the new parameters -/

@[expose] public noncomputable section

namespace TruthMines.Results.ProgressionColors
open Real

variable {j t k m n D q p a b d : ℕ}

abbrev ShellPalette (j k m : ℕ) :=
  Tagged 1024 (5*k+1) m (4^m) (2^(400*j)) (2^(10^11*k)) (32*(401*j))

theorem Shell.coloring {U Y : Type} (h : Shell j t k m n D q p) (hr : BlockRecords p t k U Y) :
    ∃ g : (Fin D → Fin q) → ShellPalette j k m U Y, AvoidsNested g := by
  obtain ⟨ht,_,hm,hmk,hk,hn,hnp,hnD,hkD,hD4,hd,hd'⟩ := h.basic
  obtain ⟨_,_,hq7,_,hqD,hcap⟩ := h.base
  obtain ⟨he,hF,hℓ⟩ := h.errors
  have hj := h.hj
  have hq : 1 ≤ q := by rw [h.hq]; omega
  obtain ⟨V,W,hZ,hV,hmix⟩ := Mixing.mixing_exists (by omega : 1 ≤ m) hn h.hD
    (by omega : 1 ≤ k) hq hcap
  have hnr : (n:ℝ) = 10^8*(k:ℝ)^2 := by exact_mod_cast h.hn
  obtain ⟨_,hδ,hdist,hri,hir,hrR,hsmall,hlarge⟩ :=
    centre_radius_parameters (by omega : 1 ≤ k) hnr
  refine nested_records hnp hqD hr V W
    (by omega) (by omega) (by omega) le_rfl hδ.le hZ hV hmix ?_
  have hX : Fintype.card (Fin D → Fin q) = q^D := by simp
  have hE := centre_global_error hk (m:=m) (by exact_mod_cast (show 1 ≤ m by omega)) he
    (by exact_mod_cast (show m ≤ D by omega)) (by exact_mod_cast hD4) hq7
  have hl : exp (m:ℝ) ≤ ((4^m:ℕ):ℝ) := by exact_mod_cast (family_exp_bounds m).1
  have hl' : ((4^m:ℕ):ℝ) ≤ exp (2*m) := by exact_mod_cast (family_exp_bounds m).2
  have hT : 1 ≤ k*D := Nat.mul_pos (by omega) (by omega)
  intro r
  let u := scaledBox q (V r) W
  apply nonempty_local_labels (J:=k*D) u (by omega) (by positivity)
    (by simpa only [hX] using hF) (by simpa using hℓ)
  intro s
  exact Centres.exists_centres (u s) finrank_euclideanSpace_fin hdist hri hir hrR hsmall
    (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hlarge) (by omega) hT hl hl'
    (by simpa only [hX, Nat.cast_pow, Nat.cast_ofNat] using hE)

theorem Params.coloring (h : Params j t k m n D q p a b d) :
    ∃ g : (Fin D → Fin q) → Palette j k m p t a b d, AvoidsNested g := by
  obtain ⟨ht,_,hm,hmk,hk,hn,hnp,hnD,hkD,hD4,hd,hd'⟩ := h.basic
  have hj := h.hj
  have hp : 0 < p := by rw [h.hp]; positivity
  have hr : p ≤ t*d := by rw [h.hp,h.hd]; exact le_of_eq (by ring)
  have hs : Selector.Scores p a b ((16:ℝ)*t^4)⁻¹ := by
    rw [h.hp,h.ha,h.hb]
    exact Selector.at_scale hj h.ht
  exact h.shell.coloring (block hp (by omega) hr (by omega) (hnp ▸ hnD.trans (hd.trans hd')) hs)

end TruthMines.Results.ProgressionColors
