module

public import TruthMines.Results.HardSquareMixing.Order

/-!
# The two extremal limits

Use free finite volumes with monochromatic inner boundary. These two limits
exist for every local observable by finite-volume order. Agreement of the
one-site marginals then gives convergence along all finite volumes.
-/

@[expose] public section

namespace TruthMines.Results.HardSquareMixing
noncomputable section

open Filter Topology

variable {a : Site → ℝ} {K S V I : Region} {f g : Observable} {b : Bool}

def toward (b : Bool) : Filter Region := atTop ⊓ principal {V | Rim b V}

instance (b : Bool) : NeBot (toward b) := by
  apply inf_principal_neBot_iff.mpr
  intro U hu
  obtain ⟨K,hK⟩ := mem_atTop_sets.mp hu
  obtain ⟨V,h,hv⟩ := exists_rim b K
  exact ⟨V,hK _ h,hv⟩

lemma toward_iff {p : Region → Prop} :
    (∀ᶠ V in toward b, p V) ↔ ∃ K : Region, ∀ V, K ⊆ V → Rim b V → p V :=
  eventually_inf_principal.trans eventually_atTop

def phase (a : Site → ℝ) (b : Bool) (f : Observable) : ℝ :=
  limUnder (toward b) (fun V => average a V f)

lemma Reads.enlarge (h : Reads K f) (hs : K ⊆ S) : Reads S f := by
  intro I
  exact (h I).trans (by rw [h (I ∩ S),Finset.inter_assoc,Finset.inter_eq_right.mpr hs])

lemma Reads.plus (h : Reads K f) (hg : Reads K g) : Reads K (fun I => f I + g I) :=
  fun I => congrArg₂ (·+·) (h I) (hg I)

lemma Reads.scale (h : Reads K f) (r : ℝ) : Reads K (fun I => r * f I) :=
  fun I => congrArg (r * ·) (h I)

lemma Reads.neg (h : Reads K f) : Reads K (fun I => -f I) :=
  fun I => congrArg Neg.neg (h I)

lemma Reads.bounded (h : Reads K f) : ∃ c : ℝ, 0 ≤ c ∧ ∀ I, |f I| ≤ c := by
  refine ⟨∑ I ∈ K.powerset, |f I|, Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  intro I
  rw [h I]
  exact Finset.single_le_sum (f := fun J => |f J|) (fun _ _ => abs_nonneg _)
    (Finset.mem_powerset.mpr Finset.inter_subset_right)

lemma Rises.limit (ha : 0 ≤ a) (h : Reads K f) (hf : Rises b f) :
    Tendsto (fun V => average a V f) (toward b) (𝓝 (phase a b f)) := by
  let T := {x : ℝ | ∃ V, K ⊆ V ∧ Rim b V ∧ x = average a V f}
  have hn : T.Nonempty := by
    obtain ⟨V,hv,hr⟩ := exists_rim b K
    exact ⟨_,V,hv,hr,rfl⟩
  have hb : BddBelow T := by
    obtain ⟨c,_,hc⟩ := h.bounded
    refine ⟨-c,?_⟩
    rintro _ ⟨V,_,_,rfl⟩
    rw [← average_const ha V (-c)]
    exact average_le ha fun I _ => (abs_le.mp (hc I)).1
  have hh : Tendsto (fun V => average a V f) (toward b) (𝓝 (sInf T)) := by
    apply tendsto_order.mpr
    constructor
    · intro r hr
      exact toward_iff.mpr ⟨K,fun V hv hV => hr.trans_le
        (csInf_le hb (show average a V f ∈ T from ⟨V,hv,hV,rfl⟩))⟩
    · intro r hr
      obtain ⟨_,⟨V,hv,rim,rfl⟩,hl⟩ := exists_lt_of_csInf_lt hn hr
      exact toward_iff.mpr ⟨V,fun _ hs _ => (rim.bounds ha h hf hv hs).trans_lt hl⟩
  rwa [phase,hh.limUnder_eq]

def occupied (v : Site) (I : Region) : ℝ := if v ∈ I then 1 else 0

def score (b : Bool) (K I : Region) : ℝ :=
  ∑ v ∈ K, (if color v = b then (1:ℝ) else -1) * occupied v I

lemma reads_score (b : Bool) (K : Region) : Reads K (score b K) := by
  intro I
  apply Finset.sum_congr rfl
  intro v hv
  simp [occupied,hv]

lemma score_step (b : Bool) (I : Region) {v : Site} (h : v ∉ I) (hk : v ∈ K) :
    score b K (insert v I) - score b K I = if color v = b then 1 else -1 := by
  rw [score,score,← Finset.sum_sub_distrib,Finset.sum_eq_single v]
  · simp [occupied,h]
  · intro w _ hw
    simp [occupied,hw]
  · exact fun hn => False.elim (hn hk)

lemma dominated (h : Reads K f) (b : Bool) {c : ℝ} (hc : ∀ I, |f I| ≤ c) :
    Rises b (fun I => f I + 2*c*score b K I) := by
  intro I v hv
  dsimp only
  by_cases hk : v ∈ K
  · have eq := score_step b I hv hk
    have hu := abs_le.mp (hc I)
    have hd := abs_le.mp (hc (insert v I))
    constructor <;> intro he
    · simp only [he, ↓reduceIte] at eq
      rw [sub_eq_iff_eq_add.mp eq]
      linarith
    · simp only [he, ↓reduceIte] at eq
      rw [sub_eq_iff_eq_add.mp eq]
      linarith
  · rw [h.ignores hk,(reads_score b K).ignores hk]
    simp

lemma score_rises (b : Bool) (K : Region) : Rises b (score b K) := by
  intro I v hv
  by_cases hk : v ∈ K
  · have eq := score_step b I hv hk
    constructor <;> intro he
    · simp only [he, ↓reduceIte] at eq
      linarith
    · simp only [he, ↓reduceIte] at eq
      linarith
  · rw [(reads_score b K).ignores hk]
    simp

lemma Reads.limit (h : Reads K f) (ha : 0 ≤ a) (b : Bool) :
    Tendsto (fun V => average a V f) (toward b) (𝓝 (phase a b f)) := by
  obtain ⟨c,_,hc⟩ := h.bounded
  have hs := reads_score b K
  have u := (dominated h b hc).limit ha (h.plus (hs.scale (2*c)))
  have v := ((score_rises b K).limit ha hs).const_mul (2*c)
  have w := u.sub v
  simp only [average_add,average_scale,add_sub_cancel_right] at w
  rwa [phase,w.limUnder_eq]

lemma phase_add (ha : 0 ≤ a) (b : Bool) (h : Reads K f) (hg : Reads S g) :
    phase a b (fun I => f I + g I) = phase a b f + phase a b g := by
  have t := (h.limit ha b).add (hg.limit ha b)
  simp_rw [phase,average_add]
  exact t.limUnder_eq

lemma phase_scale (ha : 0 ≤ a) (b : Bool) (r : ℝ) (h : Reads K f) :
    phase a b (fun I => r * f I) = r * phase a b f := by
  simp_rw [phase,average_scale]
  exact ((h.limit ha b).const_mul r).limUnder_eq

lemma phase_neg (ha : 0 ≤ a) (b : Bool) (h : Reads K f) :
    phase a b (fun I => -f I) = -phase a b f := by
  simp_rw [phase,average_neg]
  exact (h.limit ha b).neg.limUnder_eq

lemma phase_order (ha : 0 ≤ a) (h : Reads K f) (hf : Rises b f) :
    phase a (!b) f ≤ phase a b f := by
  apply ge_of_tendsto (h.limit ha b)
  exact toward_iff.mpr ⟨K,fun V hv rim => le_of_tendsto (h.limit ha (!b))
    (toward_iff.mpr ⟨V,fun _ hw _ => rim.bounds ha h hf hv hw⟩)⟩

lemma Rises.upper (ha : 0 ≤ a) (h : Reads K f) (hf : Rises b f)
    {r : ℝ} (hr : phase a b f < r) : ∀ᶠ V in atTop, average a V f < r := by
  obtain ⟨K',hK'⟩ := toward_iff.mp ((tendsto_order.mp (h.limit ha b)).2 _ hr)
  obtain ⟨V,hV,rim⟩ := exists_rim b (K ∪ K')
  obtain ⟨hk,hk'⟩ := Finset.union_subset_iff.mp hV
  exact eventually_atTop.mpr ⟨V,fun _ hw =>
    (rim.bounds ha h hf hk hw).trans_lt (hK' _ hk' rim)⟩

lemma Rises.common (ha : 0 ≤ a) (h : Reads K f) (hf : Rises true f)
    (eq : phase a true f = phase a false f) :
    Tendsto (fun V => average a V f) atTop (𝓝 (phase a true f)) := by
  refine tendsto_order.mpr ⟨fun r hr => ?_,fun _ hr => hf.upper ha h hr⟩
  rw [eq] at hr
  have t := hf.flip.upper ha h.neg (r := -r) (by rwa [phase_neg ha _ h,neg_lt_neg_iff])
  simpa only [average_neg,neg_lt_neg_iff] using t

lemma reads_occupied (v : Site) : Reads {v} (occupied v) := by
  intro I
  simp [occupied]

lemma phase_score (ha : 0 ≤ a)
    (he : ∀ v, phase a true (occupied v) = phase a false (occupied v)) (K : Region) :
    phase a true (score true K) = phase a false (score true K) := by
  induction K using Finset.induction_on with
  | empty =>
    have zero (b : Bool) : phase a b (score true ∅) = 0 := by
      simp only [phase,score,Finset.sum_empty,average,mass,mul_zero,
        Finset.sum_const_zero,zero_div]
      exact tendsto_const_nhds.limUnder_eq
    rw [zero,zero]
  | @insert v K hv ih =>
    let r : ℝ := if color v = true then 1 else -1
    have e : score true (insert v K) = fun I => r*occupied v I + score true K I := by
      funext I
      simp only [score,Finset.sum_insert hv,r]
    rw [e,phase_add ha _ ((reads_occupied v).scale r) (reads_score _ _),
      phase_add ha _ ((reads_occupied v).scale r) (reads_score _ _),
      phase_scale ha _ _ (reads_occupied v),phase_scale ha _ _ (reads_occupied v),ih,he]

/-- Equality of one-site marginals in the two extremal limits implies a
common limit on every cylinder, over arbitrary increasing agreement radii. -/
theorem local_convergence (ha : 0 ≤ a)
    (he : ∀ v, phase a true (occupied v) = phase a false (occupied v)) (h : Reads K f) :
    ∃ r : ℝ, Tendsto (fun V => average a V f) atTop (𝓝 r) := by
  obtain ⟨c,_,hc⟩ := h.bounded
  have hs := reads_score true K
  have aux (g : Observable) (hg : Reads K g) (hc' : ∀ I, |g I| ≤ c) :
      phase a false g ≤ phase a true g := by
    have t := phase_order ha (hg.plus (hs.scale (2*c))) (dominated hg true hc')
    rw [phase_add ha _ hg (hs.scale _),phase_add ha _ hg (hs.scale _),
      phase_scale ha _ _ hs,phase_scale ha _ _ hs,phase_score ha he] at t
    exact le_of_add_le_add_right t
  have hl := aux _ h.neg (by simpa using hc)
  rw [phase_neg ha _ h,phase_neg ha _ h,neg_le_neg_iff] at hl
  have eq := le_antisymm hl (aux _ h hc)
  have e := phase_score ha he K
  have hh := (dominated h true hc).common ha (h.plus (hs.scale (2*c))) (by
    rw [phase_add ha _ h (hs.scale _),phase_add ha _ h (hs.scale _),
      phase_scale ha _ _ hs,phase_scale ha _ _ hs,eq,e])
  have t := hh.sub (((score_rises true K).common ha hs e).const_mul (2*c))
  simp only [average_add,average_scale,add_sub_cancel_right] at t
  exact ⟨_,t⟩

end
end TruthMines.Results.HardSquareMixing
