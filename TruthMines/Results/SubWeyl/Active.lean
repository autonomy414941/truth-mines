module

public import TruthMines.Results.SubWeyl.Off

/-!
# Acceptance of active phase families

Choose the fixed chart backwards from the word. The support of the
stationary cutoff stays inside the next neighborhood and misses zero.
Only after choosing this cutoff do we shrink the input chart for
nonstationary integration by parts.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl

open Filter Topology Set Real
open scoped ContDiff

theorem cutoff {c : ℝ} {U : Set ℝ} (h : U ∈ 𝓝 c) :
    ∃ b : ContDiffBump c, tsupport b ⊆ U := by
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  let b : ContDiffBump c := ⟨r/2,r,by linarith,by linarith⟩
  exact ⟨b,by rw [b.tsupport_eq]; exact hs⟩

def windowBump {c : ℝ} (b : ContDiffBump c) : Window := fun _ x => ↑(b x)

theorem bump_symbol (L : Scale) {c : ℝ} (b : ContDiffBump c) (K : Set ℝ) :
    SymbolOn L K (windowBump b) := by
  have h : Smooth (fun x => (b x : ℂ)) := by
    refine ⟨Complex.ofRealCLM.contDiff.comp b.contDiff,
      HasCompactSupport.of_support_subset_isCompact b.hasCompactSupport.isCompact ?_⟩
    intro x hx
    exact subset_tsupport _ fun hn => hx (by simp [hn])
  refine ⟨Eventually.of_forall fun _ => h.1,?_⟩
  intro k
  have hi := h.jet_smooth k
  obtain ⟨C,hc⟩ := hi.2.exists_bound_of_continuous hi.1.continuous
  exact SoftOn.of_const (C := C) (Eventually.of_forall fun _ x _ => hc x)

theorem bump_inside {c : ℝ} {b : ContDiffBump c} {K : Set ℝ}
    (L : Scale) (h : tsupport b ⊆ K) : Inside L (windowBump b) K := by
  apply Eventually.of_forall
  intro n
  apply Subset.trans _ h
  exact closure_mono fun x hx he => hx (by simp [windowBump,he])

variable {L : Scale} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : Chart E} {S : Saddle P} {V U : Test}

theorem Room.combine (h : Room L P V) (h' : Room L P U) :
    Room L P (fun t f => V t f ∧ U t f) := by
  obtain ⟨K,hk,hc,hv⟩ := h
  obtain ⟨K',hk',hc',hu⟩ := h'
  refine ⟨_,inter_mem hk hk',hc.inter hc',?_⟩
  intro t θ p f ht hθ hp hf hi
  exact ⟨hv ht hθ hp hf (hi.mono fun _ e => e.trans inter_subset_left),
    hu ht hθ hp hf (hi.mono fun _ e => e.trans inter_subset_right)⟩

variable [FiniteDimensional ℝ E]

theorem flip_room (h : Room L S.dual V) : Room L P (Flip L V) := by
  obtain ⟨H,hH,_,hv⟩ := h
  obtain ⟨Z⟩ := S.zone
  have hn : {0}ᶜ ∈ 𝓝 P.z := isClosed_singleton.isOpen_compl.mem_nhds P.law.2.1
  obtain ⟨b,hb⟩ := cutoff (inter_mem Z.z (inter_mem hH hn))
  have h₁ := hb.trans inter_subset_left
  have h₂ := (hb.trans inter_subset_right).trans inter_subset_left
  have h₃ := (hb.trans inter_subset_right).trans inter_subset_right
  obtain ⟨D⟩ := P.exterior b.rIn_pos
  refine ⟨_,inter_mem Z.c D.c,Z.ck.inter D.ck,?_⟩
  intro t θ p f ht hθ hp hf hi
  let g : Window := fun i x => windowBump b i x * normalized S θ p f i x
  have hz : Inside L f Z.K := hi.mono fun _ e => e.trans inter_subset_left
  have hd : Inside L f D.K := hi.mono fun _ e => e.trans inter_subset_right
  have hs := Z.symbol hθ (hp.pos.mono fun _ e => abs_pos.mp e) hf hz
  have hg : Light L g := ((bump_symbol L b _).mul hs).light
    ((bump_inside L h₁).mul_left _) Z.ci
  refine ⟨p,oscillate S.dual θ p g,hp,hv ht hθ hp hg ((bump_inside L h₂).mul_left _),?_,?_⟩
  · intro a
    filter_upwards [D.output hθ hp ht hf hd a] with i ei x
    let W := outputs (oscillate P θ p f) p i x
    have he : oscillate S.dual θ p g i x = (b x : ℂ) * W := by
      unfold W
      rw [stationary_identity S]
      change ((b x : ℂ) * _) * _ = _
      rw [mul_assoc]
      rfl
    rw [Pi.sub_apply,he]
    change ‖W - (b x : ℂ)*W‖ * _ ≤ _
    rw [← one_sub_mul,norm_mul,mul_assoc]
    by_cases hx : x ∈ Metric.closedBall P.z b.rIn
    · simpa [b.one_of_mem_closedBall hx] using (L.positive a i).le
    · have hdist : b.rIn ≤ |P.z-x| := by
        rw [Metric.mem_closedBall,Real.dist_eq,abs_sub_comm] at hx
        exact (not_le.mp hx).le
      refine le_trans ?_ (ei x hdist)
      apply mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (decay_pos _).le)
      rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr b.le_one)]
      exact sub_le_self _ b.nonneg
  · intro _
    have hh : b 0 = 0 := image_eq_zero_of_notMem_tsupport fun e => h₃ e (mem_singleton _)
    exact Eventually.of_forall fun _ => by simp [oscillate,twist,g,windowBump,hh]

theorem chart_room (L : Scale) (w : Word) (P : Chart E) : Room L P (Accept L w) := by
  induction w generalizing E with
  | start => exact base_room L P
  | B w ih =>
    obtain ⟨S⟩ := P.saddle
    exact (base_room L P).combine (flip_room (S := S) (ih S.dual))
  | A w ih =>
    obtain ⟨S⟩ := P.saddle
    exact (base_room L P).combine ((flip_room (S := S) (base_room L S.dual)).combine
      (shift_room (ih P.shifted)))

end TruthMines.Results.SubWeyl
