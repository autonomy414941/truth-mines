module

public import TruthMines.HardSquareMixing.Phases

/-!
# Checkerboard parity under symmetries

Tests comparing a local observable with a translated or reflected copy
have equal expectations in both extremal limits when the sign is chosen
according to the checkerboard parity of the isometry.
-/

@[expose] public section

namespace TruthMines.HardSquareMixing
noncomputable section

open Filter Topology

def uniform (t : ℝ) : Site → ℝ := fun _ => t

lemma uniform_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ uniform t := fun _ => ht

def recolor (swap b : Bool) : Bool := if swap then !b else b

structure Symmetry (e : Site ≃ Site) (swap : Bool) : Prop where
  edges : ∀ v w, e w ∈ near (e v) ↔ w ∈ near v
  parity : ∀ v, color (e v) = recolor swap (color v)

variable {e : Site ≃ Site} {swap b : Bool} {V K S : Region} {f g : Observable} {t : ℝ}

lemma image_inverse (e : Site ≃ Site) (V : Region) :
    (V.image e).image e.symm = V := by
  simp [Finset.image_image,Function.comp_def]

lemma image_direct (e : Site ≃ Site) (V : Region) :
    (V.image e.symm).image e = V := by
  simpa using image_inverse e.symm V

lemma image_site (e : Site ≃ Site) (V : Region) (v : Site) :
    e v ∈ V.image e ↔ v ∈ V := by simp

lemma Reads.change (h : Reads K f) (e : Site ≃ Site) :
    Reads (K.image e.symm) (fun I => f (I.image e)) := by
  intro I
  have eq : (I ∩ K.image e.symm).image e = I.image e ∩ K := by
    ext x
    obtain ⟨v,rfl⟩ := e.surjective x
    simp [Finset.mem_image, e.symm_apply_eq]
  exact (h _).trans (congrArg f eq.symm)

lemma Symmetry.reverse (h : Symmetry e swap) : Symmetry e.symm swap where
  edges := fun v w => by simpa using (h.edges (e.symm v) (e.symm w)).symm
  parity := fun v => by
    have hh := h.parity (e.symm v)
    rw [e.apply_symm_apply] at hh
    rw [hh]
    cases swap <;> simp [recolor]

lemma Symmetry.maps (h : Symmetry e swap) (hv : K ∈ configurations V) :
    K.image e ∈ configurations (V.image e) := by
  obtain ⟨hk,hi⟩ := mem_configurations.mp hv
  refine mem_configurations.mpr ⟨Finset.image_subset_image hk,?_⟩
  intro v hv w hw he
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hw
  exact hi _ hu _ hz ((h.edges _ _).mp he)

lemma Symmetry.relabel (h : Symmetry e swap) (t : ℝ) (V : Region) (f : Observable) :
    average (uniform t) V (fun I => f (I.image e)) =
      average (uniform t) (V.image e) f := by
  have aux (g : Observable) :
      mass (uniform t) V (fun I => g (I.image e)) = mass (uniform t) (V.image e) g := by
    refine Finset.sum_bij' (fun I _ => I.image e) (fun I _ => I.image e.symm)
      (fun _ hi => h.maps hi) (fun I hi => ?_)
      (fun _ _ => image_inverse _ _) (fun _ _ => image_direct _ _) (fun I hi => ?_)
    · simpa only [image_inverse] using h.reverse.maps hi
    · simp [uniform, Finset.card_image_of_injective _ e.injective]
  have z : partition (uniform t) V = partition (uniform t) (V.image e) := by
    simpa [mass,partition] using aux (fun _ => 1)
  rw [average,average,aux,z]

lemma Symmetry.toward_image (h : Symmetry e swap) (b : Bool) :
    Tendsto (fun V : Region => V.image e) (toward b) (toward (recolor swap b)) := by
  apply tendsto_inf.mpr
  constructor
  · apply tendsto_atTop.mpr
    intro K
    refine toward_iff.mpr ⟨K.image e.symm,fun V hs _ => ?_⟩
    simpa only [image_direct] using (Finset.image_subset_image (f := e) hs)
  · apply tendsto_principal.mpr
    refine toward_iff.mpr ⟨∅,?_⟩
    intro V _ hv u hu hc x hx
    obtain ⟨v,hv',rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨w,rfl⟩ := e.surjective x
    have he : color v ≠ b := fun he => hc (by rw [h.parity,he])
    exact Finset.mem_image_of_mem e (hv v hv' he ((h.edges _ _).mp hx))

lemma Symmetry.phase_eq (h : Symmetry e swap) (ht : 0 ≤ t) (hf : Reads K f) (b : Bool) :
    phase (uniform t) b (fun I => f (I.image e)) =
      phase (uniform t) (recolor swap b) f := by
  apply Tendsto.limUnder_eq
  exact ((hf.limit (uniform_nonneg ht) _).comp (h.toward_image b)).congr'
    (Eventually.of_forall fun V => (h.relabel t V f).symm)

/-- Finite sums of paired cylinder tests. Negative coefficients are allowed
since the underlying observable is arbitrary. -/
inductive Balanced : Observable → Prop
  | odd {f : Observable} {K : Region} {e : Site ≃ Site} (hf : Reads K f)
      (he : Symmetry e true) : Balanced (fun I => f I + f (I.image e))
  | even {f : Observable} {K : Region} {e : Site ≃ Site} (hf : Reads K f)
      (he : Symmetry e false) : Balanced (fun I => f I + -f (I.image e))
  | add {f g : Observable} (hf : Balanced f) (hg : Balanced g) :
      Balanced (fun I => f I + g I)

lemma Balanced.agree (ht : 0 ≤ t) (h : Balanced f) :
    (∃ K, Reads K f) ∧ phase (uniform t) true f = phase (uniform t) false f := by
  have ha := uniform_nonneg ht
  induction h with
  | @odd f K e hf he =>
    have hg := hf.change e
    refine ⟨⟨K ∪ K.image e.symm,(hf.enlarge Finset.subset_union_left).plus
      (hg.enlarge Finset.subset_union_right)⟩,?_⟩
    rw [phase_add ha _ hf hg,phase_add ha _ hf hg,he.phase_eq ht hf,he.phase_eq ht hf]
    exact add_comm _ _
  | @even f K e hf he =>
    have hg := hf.change e
    refine ⟨⟨K ∪ K.image e.symm,(hf.enlarge Finset.subset_union_left).plus
      (hg.neg.enlarge Finset.subset_union_right)⟩,?_⟩
    rw [phase_add ha _ hf hg.neg,phase_add ha _ hf hg.neg,phase_neg ha _ hg,
      phase_neg ha _ hg,he.phase_eq ht hf,he.phase_eq ht hf]
    simp [recolor]
  | add _ _ h₁ h₂ =>
    obtain ⟨⟨K,hf⟩,e₁⟩ := h₁
    obtain ⟨⟨S,hg⟩,e₂⟩ := h₂
    exact ⟨⟨K ∪ S,(hf.enlarge Finset.subset_union_left).plus
      (hg.enlarge Finset.subset_union_right)⟩,by
        rw [phase_add ha _ hf hg,phase_add ha _ hf hg,e₁,e₂]⟩

lemma translate (v : Site) : Symmetry (Equiv.addRight v) (!color v) where
  edges := by
    intro x y
    simp only [Equiv.coe_addRight,near,Finset.mem_image]
    constructor
    · rintro ⟨d,hd,h⟩
      rw [add_right_comm] at h
      exact ⟨d,hd,add_right_cancel h⟩
    · rintro ⟨d,hd,rfl⟩
      exact ⟨d,hd,add_right_comm _ _ _⟩
  parity := by
    intro x
    change color (x + v) = _
    cases hx : color x <;> cases hv : color v <;>
      simp only [recolor,Bool.not_false,Bool.not_true, ↓reduceIte] <;>
      simp [color] at hx hv ⊢ <;> omega

lemma sites_agree (ht : 0 ≤ t)
    (h : phase (uniform t) true (occupied 0) = phase (uniform t) false (occupied 0))
    (v : Site) : phase (uniform t) true (occupied v) = phase (uniform t) false (occupied v) := by
  have aux (b : Bool) := (translate (-v)).phase_eq ht (reads_occupied 0) b
  have e : (fun I : Region => occupied 0 (I.image (Equiv.addRight (-v)))) = occupied v := by
    funext I
    simp [occupied]
  simp only [e] at aux
  rw [aux,aux]
  cases color (-v) <;> simp [recolor,h]

end
end TruthMines.HardSquareMixing
