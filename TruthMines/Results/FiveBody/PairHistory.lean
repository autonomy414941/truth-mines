module

public import TruthMines.Results.FiveBody.NewtonSystem
public import TruthMines.Results.FiveBody.VolumeMeasure

/-!
# Pair Aiming, Visits, and Backward Trace History

Aiming geometry, binary map, propagation, visit intervals, entry/traversal bounds, trace bounds/bootstrap/time, history aiming, reversal, and trace scaling.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

/-!
## Backward near encounter implies a tube in messenger momentum

X and u are relative position and velocity of an exterior single and
the triple center at the time of observation. Both velocities, u and
the velocity represented by p, use the backward time orientation.
-/

section

open NormedSpace

def aimed (X u p : Space) (lam J : ℝ) : Prop :=
  ‖spin (normalize X) p - spin (normalize X) ((-lam⁻¹) • u)‖ ≤ J

lemma aimed_of_approach {X u p : Space} {lam Q U E t : ℝ} (hlam : lam ≠ 0)
    (hQ : 0 < Q) (_hU : 0 < U) (hE : 0 ≤ E) (he : 2*E ≤ Q)
    (hX : Q ≤ ‖X‖) (hu : ‖u + lam • p‖ ≤ U) (ht : 0 ≤ t)
    (ha : ‖X + t • (u + lam • p)‖ ≤ E) :
    aimed X u p lam (2*E*U/(Q*|lam|)) := by
  have hn := norm_pos_iff.mp (hQ.trans_le hX)
  have hlo : Q ≤ 2*t*U := by
    have hh := norm_sub_norm_le X (X + t • (u + lam • p))
    rw [sub_add_cancel_left,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht] at hh
    linarith [mul_le_mul_of_nonneg_left hu ht]
  have ht' : 0 < t := ht.lt_of_ne (by rintro rfl; simp at hlo; linarith)
  have hb : ‖X - t • (-u + (-lam) • p)‖ ≤ E := by
    simpa only [neg_smul, ← neg_add, smul_neg, sub_neg_eq_add] using ha
  have h := aim_of_flight hn (neg_ne_zero.mpr hlam) ht' hb
  rw [inv_neg,neg_neg,smul_neg,← neg_smul,abs_neg] at h
  refine h.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have he' := mul_le_mul_of_nonneg_left hlo (mul_nonneg hE (abs_nonneg lam))
  linarith only [he']

lemma aim_from_motion {A B D Q U T t : ℝ} {Y : Motion} {X u p : Space} {lam : ℝ}
    (hlam : lam ≠ 0) (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hQ : 0 < Q) (hU : 0 < U) (he : 2*(B + T^2*A + D) ≤ Q)
    (hX : Q ≤ ‖X‖) (hu : ‖Y.u 0‖ ≤ U) (hY : ‖X - Y.q 0‖ ≤ B)
    (hvel : Y.u 0 = u + lam • p) (ht : t ∈ Icc 0 T)
    (hmove : ∀ s ∈ Icc 0 t, Y.Controlled s A) (hnear : ‖Y.q t‖ ≤ D) :
    aimed X u p lam (2*(B + T^2*A + D)*U/(Q*|lam|)) := by
  refine aimed_of_approach hlam hQ hU (by positivity) he hX (by rwa [← hvel]) ht.1 ?_
  have hd := Motion.free_error hA ht hmove
  rw [← hvel,show X + t • Y.u 0 =
    ((X-Y.q 0) - (Y.q t - (Y.q 0 + t • Y.u 0))) + Y.q t by abel]
  exact (norm_add_le _ _).trans (add_le_add (norm_sub_le_of_le hY hd) hnear)

namespace PairMass
variable (m : PairMass)

/-- Relative velocity to the second group from the viewpoint of a single.
Here the two groups are the inner binary and messenger respectively. -/
lemma messenger_velocity (u b c : Space) :
    u - c = u - m.center b c + (-(1/m.b)) • (m.μ • (c-b)) := by
  have he : -(1/m.b) * m.μ = m.r := by
    have := m.hb
    unfold r μ
    field_simp
  rw [smul_smul,he,particle_two]

lemma binary_velocity (u b c : Space) :
    u - b = u - m.center b c + (1/m.a) • (m.μ • (c-b)) := by
  have he : 1/m.a * m.μ = m.l := by
    have := m.ha
    unfold l μ
    field_simp
  rw [smul_smul,he,particle_one]

end PairMass

end

/-!
## Linear change of variables for a single binary split

Both inputs use positions and velocities. The first output is the
barycenter with its velocity. The second output is a relative Jacobi
vector with conjugate momentum.
-/

section

namespace PairMass
variable (m : PairMass)

def combine (x y : PairPhase) : PairPhase :=
  (m.center x.1 y.1,m.center x.2 y.2)

def relative (x y : PairPhase) : PairPhase :=
  (y.1-x.1,m.μ • (y.2-x.2))

def recover (c z : PairPhase) : PairPhase × PairPhase :=
  ((c.1 - m.l • z.1, c.2 - m.l • (m.μ⁻¹ • z.2)),
   (c.1 - m.r • z.1, c.2 - m.r • (m.μ⁻¹ • z.2)))

lemma recover_first (x y : Space) : m.center x y - m.l • (y-x) = x := by simp [center]

lemma recover_second (x y : Space) : m.center x y - m.r • (y-x) = y := by
  rw [right_center,add_sub_cancel_right]

lemma recover_combine (x y : PairPhase) : m.recover (m.combine x y) (m.relative x y) = (x,y) := by
  simp only [recover,combine,relative,inv_smul_smul₀ m.μ_pos.ne', recover_first,recover_second]

lemma recover_difference (x y : Space) : x - m.r • y - (x - m.l • y) = y := by
  rw [show x - m.r • y - (x - m.l • y) = (m.l-m.r) • y by module,m.diff,one_smul]

lemma recover_center (x y : Space) : m.center (x - m.l • y) (x - m.r • y) = x := by
  rw [center,recover_difference,sub_add_cancel]

lemma combine_recover (x y : PairPhase) :
    m.combine (m.recover x y).1 (m.recover x y).2 = x := by
  simp only [combine,recover,recover_center]

lemma relative_recover (x y : PairPhase) :
    m.relative (m.recover x y).1 (m.recover x y).2 = y := by
  simp only [relative,recover,recover_difference,smul_inv_smul₀ m.μ_pos.ne']

def split : (PairPhase × PairPhase) ≃ₗ[ℝ] (PairPhase × PairPhase) where
  toFun z := (m.combine z.1 z.2,m.relative z.1 z.2)
  invFun z := m.recover z.1 z.2
  left_inv z := m.recover_combine z.1 z.2
  right_inv z := Prod.ext (m.combine_recover z.1 z.2) (m.relative_recover z.1 z.2)
  map_add' x y := by
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
      simp only [combine,relative,center,Prod.fst_add,Prod.snd_add] <;> module
  map_smul' c x := by
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
      simp only [combine,relative,center,Prod.smul_fst,Prod.smul_snd,RingHom.id_apply] <;> module

end PairMass

end

/-!
## Continuation in either direction on an interval

A successful closed bootstrap on the segment from a fixed observation
time through any test time must improve strictly at that test time.
The result holds for relatively open and half-open visits too.
-/

private lemma advance {α : Type*} [TopologicalSpace α] [ConditionallyCompleteLinearOrder α]
    [OrderTopology α] [DenselyOrdered α] {a b : α} {g : α → ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (ha : g a ≤ 0)
    (hstep : ∀ t ∈ Icc a b, (∀ u ∈ Icc a t, g u ≤ 0) → g t < 0) :
    g b < 0 := by
  let s := {t | g t ≤ 0}
  have hc : IsClosed (s ∩ Icc a b) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_le hg continuousOn_const
  apply hstep b (right_mem_Icc.mpr hab)
  suffices Icc a b ⊆ s from fun _ h => this h
  apply hc.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset ha
  intro t ht h
  have ht' := Ico_subset_Icc_self ht
  have hn := Tendsto.eventually_lt_const (hstep t ht' (fun _ hu => h hu)) (hg t ht')
  exact (nhdsWithin_le_of_mem (Icc_mem_nhdsGT_of_mem ht))
    (hn.mono fun _ he => he.le)

lemma propagate {s : Set ℝ} (hs : s.OrdConnected) {t₀ : ℝ} (h₀ : t₀ ∈ s)
    {g : ℝ → ℝ} (hg : ContinuousOn g s) (hstart : g t₀ ≤ 0)
    (hstep : ∀ t ∈ s, (∀ u ∈ uIcc t₀ t, g u ≤ 0) → g t < 0) :
    ∀ t ∈ s, g t < 0 := by
  intro t ht
  rcases le_total t₀ t with h|h
  · have hsub := hs.out h₀ ht
    apply advance h (hg.mono hsub) hstart
    intro u hu hb
    exact hstep u (hsub hu) (by rwa [uIcc_of_le hu.1])
  · have hsub := hs.out ht h₀
    apply advance (α := ℝᵒᵈ) (a := OrderDual.toDual t₀) (b := OrderDual.toDual t)
      (g := fun u => g (OrderDual.ofDual u)) h _ hstart
    · intro u hu hb
      have hu' : OrderDual.ofDual u ∈ Icc t t₀ := ⟨hu.2,hu.1⟩
      apply hstep _ (hsub hu')
      rw [uIcc_of_ge hu'.2]
      exact fun z hz => hb (OrderDual.toDual z) ⟨hz.2,hz.1⟩
    · rw [Icc_toDual]
      exact hg.mono hsub

/-!
## Disjoint accounting for repeated visits

K is the compact set of times satisfying the two closed visit tests.
At each important time, K contains a left neighborhood of that time.
This one-sided condition allows the trajectory to end at an important
time. Only components meeting the important set are charged.
-/

section

variable {K E : Set ℝ}

def visits (K E : Set ℝ) : Set (Set ℝ) := connectedComponentIn K '' E

lemma visits_disjoint (K E : Set ℝ) : (visits K E).PairwiseDisjoint id := by
  rintro _ ⟨x,_,rfl⟩ _ ⟨y,_,rfl⟩ hn
  exact disjoint_left.mpr fun z hz hz' =>
    hn ((connectedComponentIn_eq hz).trans (connectedComponentIn_eq hz').symm)

lemma visit_interval (hK : IsCompact K) (hE : ∀ t ∈ E, K ∈ 𝓝[≤] t)
    {J : Set ℝ} (hJ : J ∈ visits K E) :
    ∃ a b, J = Icc a b ∧ a < b ∧ Icc a b ⊆ K ∧ K ∉ 𝓝[≤] a ∧
      ∃ t ∈ E, t ∈ Ioc a b := by
  obtain ⟨t,ht,rfl⟩ := hJ
  let J := connectedComponentIn K t
  have hn := hE t ht
  have htJ : t ∈ J := mem_connectedComponentIn (mem_of_mem_nhdsWithin self_mem_Iic hn)
  have hc : IsPreconnected J := isPreconnected_connectedComponentIn
  have hsub : J ⊆ K := connectedComponentIn_subset K t
  have hj : IsCompact J := hK.of_isClosed_subset (isClosed_of_closure_subset
    (hc.closure.subset_connectedComponentIn (subset_closure htJ)
      ((closure_mono hsub).trans hK.isClosed.closure_subset))) hsub
  obtain ⟨a,ha⟩ := hj.exists_isLeast ⟨t,htJ⟩
  obtain ⟨b,hb⟩ := hj.exists_isGreatest ⟨t,htJ⟩
  have he : J = Icc a b := Subset.antisymm (fun _ hu => ⟨ha.2 hu,hb.2 hu⟩)
    (hc.Icc_subset ha.1 hb.1)
  have hex : K ∉ 𝓝[≤] a := by
    intro h
    obtain ⟨c,hc',hca⟩ := mem_nhdsLE_iff_exists_Icc_subset.mp h
    have hu := isPreconnected_Icc.subset_connectedComponentIn (right_mem_Icc.mpr hc'.le)
      hca (left_mem_Icc.mpr hc'.le)
    rw [← connectedComponentIn_eq ha.1] at hu
    exact hc'.not_ge (ha.2 hu)
  have hat : a < t := (ha.2 htJ).lt_of_ne (by rintro rfl; exact hex hn)
  exact ⟨a,b,he,hat.trans_le (hb.2 htJ),he ▸ hsub,hex,t,ht,hat,hb.2 htJ⟩

lemma visits_countable (hK : IsCompact K) (hE : ∀ t ∈ E, K ∈ 𝓝[≤] t) :
    (visits K E).Countable := by
  have hd : (visits K E).PairwiseDisjoint interior :=
    (visits_disjoint K E).mono (fun _ => interior_subset)
  refine hd.countable_of_isOpen (fun _ _ => isOpen_interior) ?_
  intro J hJ
  obtain ⟨a,b,rfl,hab,_⟩ := visit_interval hK hE hJ
  rw [interior_Icc]
  exact nonempty_Ioo.mpr hab

/-- Summing a uniform estimate per visit needs no bound on their number.
The left-hand density can already include the indicator of important
times. Neither density needs continuity or a measurable choice of visits. -/
theorem sum_visit_cost (hK : IsCompact K) (hE : ∀ t ∈ E, K ∈ 𝓝[≤] t)
    (f g : ℝ → ENNReal) (C : ENNReal)
    (hcost : ∀ a b, a < b → Icc a b ⊆ K → K ∉ 𝓝[≤] a →
      (∃ t ∈ E, t ∈ Ioc a b) →
      (∫⁻ t in Icc a b, f t) ≤ C * ∫⁻ t in Icc a b, g t) :
    (∫⁻ t in E, f t) ≤ C * ∫⁻ t in K, g t := by
  let V := visits K E
  let U := ⋃ J ∈ V, id J
  have hsub : E ⊆ U := by
    intro t ht
    exact mem_iUnion₂.mpr ⟨_,mem_image_of_mem _ ht,
      mem_connectedComponentIn (mem_of_mem_nhdsWithin self_mem_Iic (hE t ht))⟩
  have hsub' : U ⊆ K := by
    intro t ht
    obtain ⟨J,hJ,h⟩ := mem_iUnion₂.mp ht
    obtain ⟨a,b,rfl,_,hs,_⟩ := visit_interval hK hE hJ
    exact hs h
  have hm : ∀ J ∈ V, MeasurableSet (id J) := by
    intro J hJ
    obtain ⟨a,b,rfl,_⟩ := visit_interval hK hE hJ
    exact measurableSet_Icc
  have sum (u : ℝ → ENNReal) := lintegral_biUnion (visits_countable hK hE) hm
    (visits_disjoint K E) u (μ := volume)
  refine (lintegral_mono_set hsub).trans (le_trans ?_
    (mul_le_mul_right (lintegral_mono_set hsub') C))
  rw [sum f,sum g,← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum ?_
  rintro ⟨J,hJ⟩
  obtain ⟨a,b,rfl,hab,hs,hh,ht⟩ := visit_interval hK hE hJ
  exact hcost a b hab hs hh ht

end

/-!
## Entry through a size or exterior-distance boundary
-/

section

def visitRegion (S Q : ℝ → ℝ) (q T : ℝ) :=
  {t : ℝ | t ∈ Icc 0 T ∧ S t ≤ 2 ∧ q ≤ Q t}

variable {S Q : ℝ → ℝ} {q T : ℝ}

lemma visitRegion_compact (hS : ContinuousOn S (Icc 0 T)) (hQ : ContinuousOn Q (Icc 0 T)) :
    IsCompact (visitRegion S Q q T) := by
  apply isCompact_Icc.of_isClosed_subset _ (fun t ht => ht.1)
  have he : visitRegion S Q q T =
      {t | t ∈ Icc 0 T ∧ S t ≤ 2} ∩ {t | t ∈ Icc 0 T ∧ q ≤ Q t} := by
    ext
    simp [visitRegion]
    tauto
  rw [he]
  exact (isClosed_Icc.isClosed_le hS continuousOn_const).inter
    (isClosed_Icc.isClosed_le continuousOn_const hQ)

lemma visitRegion_left (hS : ContinuousOn S (Icc 0 T)) (hQ : ContinuousOn Q (Icc 0 T))
    (h₀ : Q 0 < q) {t : ℝ} (ht : t ∈ Icc 0 T) (hs : S t < 2) (hq : q < Q t) :
    visitRegion S Q q T ∈ 𝓝[≤] t := by
  have ht' : t ∈ Ioc 0 T := ⟨ht.1.lt_of_ne (by rintro rfl; linarith),ht.2⟩
  have hm := Icc_mem_nhdsLE_of_mem ht'
  have hu := nhdsWithin_le_of_mem hm
  have h₁ := (hS t ht).mono_left hu
  have h₂ := (hQ t ht).mono_left hu
  filter_upwards [hm,h₁.eventually_lt_const hs,h₂.eventually_const_lt hq] with u hu' h₃ h₄
  exact ⟨hu',h₃.le,h₄.le⟩

lemma visit_entry (hS : ContinuousOn S (Icc 0 T)) (hQ : ContinuousOn Q (Icc 0 T))
    (h₀ : Q 0 < q) {a : ℝ} (ha : a ∈ visitRegion S Q q T)
    (he : visitRegion S Q q T ∉ 𝓝[≤] a) : S a = 2 ∨ Q a = q := by
  rcases ha.2.1.eq_or_lt with h|h
  · exact Or.inl h
  rcases ha.2.2.eq_or_lt with h'|h'
  · exact Or.inr h'.symm
  exact (he (visitRegion_left hS hQ h₀ ha.1 h h')).elim

/-- A dichotomy useful when a slow visit suffices by itself. Either the
whole trajectory has incoming cost at least c, or the sum of all important
work is controlled by the incoming cost with the same factor C as on a
single visit. -/
theorem sum_incoming (hS : ContinuousOn S (Icc 0 T)) (hQ : ContinuousOn Q (Icc 0 T))
    (h₀ : Q 0 < q) {E : Set ℝ} (hE : ∀ t ∈ E, t ∈ Icc 0 T ∧ S t < 2 ∧ q < Q t)
    (f g : ℝ → ENNReal) (C c : ENNReal)
    (hcost : ∀ a b, a < b → Icc a b ⊆ visitRegion S Q q T → (S a = 2 ∨ Q a = q) →
      (∃ t ∈ E, t ∈ Ioc a b) →
      c ≤ (∫⁻ t in Icc a b, g t) ∨ (∫⁻ t in Icc a b, f t) ≤ C * ∫⁻ t in Icc a b, g t) :
    c ≤ (∫⁻ t in Icc 0 T, g t) ∨ (∫⁻ t in E, f t) ≤ C * ∫⁻ t in Icc 0 T, g t := by
  have hsub : visitRegion S Q q T ⊆ Icc 0 T := fun _ h => h.1
  have hl : ∀ t ∈ E, visitRegion S Q q T ∈ 𝓝[≤] t := by
    intro t ht
    obtain ⟨h₁,h₂,h₃⟩ := hE t ht
    exact visitRegion_left hS hQ h₀ h₁ h₂ h₃
  refine or_iff_not_imp_left.mpr fun h => ?_
  refine (sum_visit_cost (visitRegion_compact hS hQ) hl f g C ?_).trans
    (mul_le_mul_right (lintegral_mono_set hsub) C)
  intro a b hab hi he ht
  have hu := visit_entry hS hQ h₀ (hi (left_mem_Icc.mpr hab.le)) he
  exact (hcost a b hab hi hu ht).resolve_left fun h' =>
    h (h'.trans (lintegral_mono_set (hi.trans hsub)))

end

/-!
## The cost of traversing a slab

The test density g only has to dominate inward speed on the relevant
part of the trajectory. The path can cross a slab arbitrarily often.
-/

section

variable {a b c L : ℝ} {S d : ℝ → ℝ}

lemma first_descent (hab : a ≤ b) (hs : ContinuousOn S (Icc a b))
    (ha : L ≤ S a) (hb : S b ≤ L) :
    ∃ c ∈ Icc a b, S c = L ∧ ∀ t ∈ Icc a c, L ≤ S t := by
  let s := {t | t ∈ Icc a b ∧ S t = L}
  have hc : IsCompact s := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_eq hs continuousOn_const) fun _ h => h.1
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hab hs (show L ∈ Icc _ _ from ⟨hb,ha⟩)
  obtain ⟨c,hh⟩ := hc.exists_isLeast ⟨t,ht,he⟩
  refine ⟨c,hh.1.1,hh.1.2,?_⟩
  intro u hu
  by_contra! h
  have hsub : Icc a u ⊆ Icc a b := Icc_subset_Icc_right (hu.2.trans hh.1.1.2)
  obtain ⟨v,hv,hv'⟩ := intermediate_value_Icc' hu.1 (hs.mono hsub)
    (show L ∈ Icc _ _ from ⟨h.le,ha⟩)
  have heq : v = u := le_antisymm hv.2 (hu.2.trans (hh.2 ⟨hsub hv,hv'⟩))
  exact h.ne (heq ▸ hv')

lemma ofReal_interval (hab : a ≤ b) (hs : ContinuousOn S (Icc a b))
    (hp : ∀ t ∈ Icc a b, 0 ≤ S t) :
    ENNReal.ofReal (∫ t in a..b, S t) = ∫⁻ t in Icc a b, ENNReal.ofReal (S t) := by
  rw [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc]
  exact ofReal_integral_eq_lintegral_ofReal hs.integrableOn_Icc
    ((ae_restrict_mem measurableSet_Icc).mono hp)

lemma descent_cost {r : ℝ} (hr : 0 ≤ r) (g : ℝ → ENNReal)
    (_hab : a ≤ b) (hc : c ∈ Icc a b) (hs : ∀ t ∈ Icc a b, HasDerivAt S (d t) t)
    (hd : ContinuousOn d (Icc a b)) (ha : L ≤ S a) (hl : S c ≤ L)
    (hg : ∀ t ∈ Icc a b, L ≤ S t → d t < 0 → ENNReal.ofReal (r * (-d t)) ≤ g t) :
    ENNReal.ofReal (r * (S a - L)) ≤ ∫⁻ t in Icc a b, g t := by
  have hcont : ContinuousOn S (Icc a b) := fun t ht => (hs t ht).continuousAt.continuousWithinAt
  obtain ⟨z,hz,he,hz'⟩ := first_descent hc.1 (hcont.mono (Icc_subset_Icc_right hc.2)) ha hl
  have hsub : Icc a z ⊆ Icc a b := Icc_subset_Icc_right (hz.2.trans hc.2)
  let f (t : ℝ) := r * max (-d t) 0
  have hf : ContinuousOn f (Icc a z) :=
    continuousOn_const.mul ((hd.mono hsub).neg.sup continuousOn_const)
  have hp : ∀ t ∈ Icc a z, 0 ≤ f t := fun _ _ => mul_nonneg hr (le_max_right _ _)
  have hlow : r*(S a - L) ≤ ∫ t in a..z, f t := by
    have hu := change_from_below (p := fun t => r * S t) hz.1 hf.neg (by
      intro t ht
      refine ⟨_,(hs t (hsub ht)).const_mul r,?_⟩
      change -(r * max (-d t) 0) ≤ r * d t
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_le.mpr (le_max_left _ _)) hr)
    simp only [Pi.neg_apply,intervalIntegral.integral_neg,he] at hu
    linarith
  refine (ENNReal.ofReal_le_ofReal hlow).trans ?_
  rw [ofReal_interval hz.1 hf hp]
  refine le_trans (setLIntegral_mono' measurableSet_Icc ?_) (lintegral_mono_set hsub)
  intro t ht
  rcases lt_or_ge (d t) 0 with h|h
  · simpa only [f,max_eq_left (neg_nonneg.mpr h.le)] using hg t (hsub ht) (hz' t ht) h
  · simp [f,max_eq_right (neg_nonpos.mpr h)]

lemma unit_slab_cost {r : ℝ} (hr : 0 ≤ r) (g : ℝ → ENNReal)
    (hc : c ∈ Icc a b) (hs : ∀ t ∈ Icc a b, HasDerivAt S (d t) t)
    (hd : ContinuousOn d (Icc a b)) (ha : S a = 2) (hl : S c ≤ 1)
    (hg : ∀ t ∈ Icc a b, 1 ≤ S t → d t < 0 → ENNReal.ofReal (r * (-d t)) ≤ g t) :
    ENNReal.ofReal r ≤ ∫⁻ t in Icc a b, g t := by
  have he := descent_cost hr g (hc.1.trans hc.2) hc hs hd (by linarith : 1 ≤ S a) hl hg
  rwa [ha,show (2:ℝ)-1=1 by norm_num,mul_one] at he

/-- At exterior entry, follow just one pair of centers realizing the
minimum separation q at entry. This avoids differentiating a minimum. -/
lemma exterior_slab_cost {q : ℝ} (hq : 0 < q) (g : ℝ → ENNReal)
    (hc : c ∈ Icc a b) (hs : ∀ t ∈ Icc a b, HasDerivAt S (d t) t)
    (hd : ContinuousOn d (Icc a b)) (ha : S a = q) (hl : 2*q ≤ S c)
    (hg : ∀ t ∈ Icc a b, S t ≤ 2*q → 0 < d t → ENNReal.ofReal (d t / q) ≤ g t) :
    1 ≤ ∫⁻ t in Icc a b, g t := by
  have he := descent_cost (S := fun t => -S t) (d := fun t => -d t) (L := -(2*q))
    (r := 1/q) (by positivity) g (hc.1.trans hc.2) hc (fun t ht => (hs t ht).neg)
    hd.neg (by linarith) (neg_le_neg hl) (by
      intro t ht hs' hd'
      simpa only [neg_neg, one_div, inv_mul_eq_div] using
        hg t ht (neg_le_neg_iff.mp hs') (neg_neg_iff_pos.mp hd'))
  rwa [ha,show 1/q * (-q - -(2*q)) = 1 by field_simp; ring, ENNReal.ofReal_one] at he

end

/-!
## Bounds while tracing the incoming slab backwards

D controls exterior-to-interior distances and δ the exterior pair.
The smaller fixed d controls the internal messenger separation. A
tight inner binary is allowed to have arbitrarily large acceleration
of its individual members.
-/

section

namespace System

def Apart (X : System) (m : Masses) (D δ t : ℝ) :=
  δ ≤ ‖X.out.q t‖ ∧
  ∀ Z ∈ ({X.left,X.right} : Set Motion), D ≤ ‖Z.q t - (X.binary m).q t‖ ∧
    D ≤ ‖Z.q t - X.third.q t‖

variable {X : System} {m : Masses} {t d D δ : ℝ}

lemma Apart.offsets (h : X.Apart m D δ t) (hd : d ≤ D) (hy : d ≤ ‖(X.y m).q t‖) :
    ∀ i, d ≤ ‖X.offsets m t i‖ := by
  intro i
  fin_cases i
  · exact hy
  · exact hd.trans (h.2 X.left (by simp)).1
  · exact hd.trans (h.2 X.right (by simp)).1

lemma Apart.centers (h : X.Apart m D δ t) (hn : X.Newton m t)
    (hd : 0 < d) (hD : d ≤ D) (hr : ‖X.x.q t‖ ≤ d/2) (hy : d ≤ ‖(X.y m).q t‖) :
    (X.binary m).Controlled t (4*m.total/d^2) ∧ X.third.Controlled t (4*m.total/d^2) := by
  exact ⟨⟨hn.binary,hn.bound_binary hd hr (h.offsets hD hy)⟩,
    hn.q₃,_,hn.u₃,third_bound hd hr hy
      (hD.trans (h.2 X.left (by simp)).2) (hD.trans (h.2 X.right (by simp)).2)⟩

lemma Apart.relative (h : X.Apart m D δ t) (hn : X.Newton m t)
    (hd : 0 < d) (hD : d ≤ D) (hr : ‖X.x.q t‖ ≤ d/2) (hy : d ≤ ‖(X.y m).q t‖) :
    (X.y m).Controlled t (8*m.total/d^2) := by
  obtain ⟨ha,hb⟩ := h.centers hn hd hD hr hy
  exact (hb.sub ha).mono (le_of_eq (by ring))

lemma Apart.far_field (h : X.Apart m D δ t) (hD : 0 < D)
    (hr : ‖X.x.q t‖ ≤ D/2) {Z : Motion} (hz : Z ∈ ({X.left,X.right} : Set Motion)) :
    ‖field m.internal (X.internal t) (Z.q t)‖ ≤ 4*m.total/D^2 := by
  have he := h.2 Z hz
  obtain ⟨h₁,h₂⟩ := m.pair.source_gap (q₁ := X.first.q t) (q₂ := X.second.q t)
    (P := Z.q t) hr he.1
  rw [show 4*m.total/D^2 = m.total/(D/2)^2 by ring]
  apply field_bound m.internal_pos m.internal_sum (half_pos hD)
  intro i
  rw [norm_sub_rev]
  fin_cases i
  · exact h₁
  · exact h₂
  · exact (half_le_self hD.le).trans he.2

lemma Apart.outer_torque (h : X.Apart m D δ t) (hn : X.Newton m t) (hD : 0 < D)
    (hr : ‖X.x.q t‖ ≤ D/2) :
    ∃ (k : ℝ) (a : Space), X.out.Accel t (k • grav (X.out.q t) + a) ∧
      ‖a‖ ≤ 8*m.total/D^2 := by
  exact ⟨_,_,hn.outer_accel,(norm_sub_le_of_le
    (h.far_field hD hr (by simp)) (h.far_field hD hr (by simp))).trans_eq (by ring)⟩

def outerAccel (m : Masses) (D δ : ℝ) := m.total/δ^2 + 4*m.total/D^2

lemma Apart.singles (h : X.Apart m D δ t) (hn : X.Newton m t)
    (hδ : 0 < δ) (hD : 0 < D) (hr : ‖X.x.q t‖ ≤ D/2)
    {Z : Motion} (hz : Z ∈ ({X.left,X.right} : Set Motion)) :
    Z.Controlled t (outerAccel m D δ) := by
  have he := h.far_field hD hr hz
  have h₁ : m.outer.b ≤ m.total := by
    unfold Masses.total
    linarith [m.pair.total_pos,m.positive,show 0 < m.outer.total-m.outer.b by
      unfold PairMass.total; linarith [m.outer.ha]]
  have h₂ : m.outer.a ≤ m.total := by
    unfold Masses.total
    linarith [m.pair.total_pos,m.positive,show 0 < m.outer.total-m.outer.a by
      unfold PairMass.total; linarith [m.outer.hb]]
  rcases hz with rfl|hz
  · refine ⟨hn.q₄,_,hn.u₄,norm_add_le_of_le ?_ he⟩
    exact (source_bound m.outer.hb.le hδ h.1).trans (by gcongr)
  · obtain rfl := mem_singleton_iff.mp hz
    refine ⟨hn.q₅,_,hn.u₅,norm_add_le_of_le ?_ he⟩
    have hu : δ ≤ ‖X.right.q t-X.left.q t‖ := h.1
    rw [norm_sub_rev] at hu
    exact (source_bound m.outer.ha.le hδ hu).trans (by gcongr)

end System

end

/-!
## Stability of hard binding under bounded tides

For the uncorrected binary energy the derivative costs one power of
the binary relative velocity. In the bound regime the product of this
velocity with separation is small even near a binary collision.
-/

section

namespace PairMass
variable (m : PairMass)

lemma bound_orbit {x z : Space} (hn : x ≠ 0) (he : m.energy x z ≤ 0) :
    ‖x‖ * ‖z‖^2 ≤ 2*m.total := by
  have hx := norm_pos_iff.mpr hn
  rw [energy,newton,mul_neg,← mul_div_assoc,mul_one,← sub_eq_add_neg,sub_nonpos] at he
  rw [le_div_iff₀ hx] at he
  apply le_of_mul_le_mul_left _ m.μ_pos
  linarith only [he,m.reduced]

lemma bound_spin {x z : Space} (hn : x ≠ 0) (he : m.energy x z ≤ 0)
    (hr : ‖x‖ ≤ 1) : ‖x‖ * ‖z‖ ≤ 1 + 2*m.total := by
  have hm := m.total_pos
  apply le_of_sq_le_sq _ (by positivity)
  have h := mul_le_mul hr (m.bound_orbit hn he) (by positivity) (by norm_num)
  nlinarith only [h,hm,sq_nonneg m.total]

lemma external_bound {ι : Type*} [Fintype ι] {w : ι → ℝ} {M d : ℝ} {x : Space}
    {y : ι → Space} (hw : ∀ i, 0 < w i) (hM : ∑ i, w i ≤ M)
    (hd : 0 < d) (hr : ‖x‖ ≤ d/2) (hy : ∀ i, d ≤ ‖y i‖) :
    ‖m.externalForce w x y‖ ≤ M * (44*‖x‖/d^3) := by
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hM (by positivity))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hw i)]
  apply mul_le_mul_of_nonneg_left _ (hw i).le
  have hh := hy i
  exact (m.perturbation_bound (norm_pos_iff.mp (hd.trans_le hh))
    (hr.trans (by gcongr))).trans (by gcongr)

end PairMass

namespace System

def energyRate (m : Masses) (d : ℝ) :=
  m.pair.μ * m.total * (44/d^3) * (1+2*m.pair.total)

variable {X : System} {m : Masses} {d D δ t : ℝ}

lemma Newton.energy_deriv (h : X.Newton m t) (hn : X.x.q t ≠ 0) :
    HasDerivAt (X.energy m) (m.pair.μ *
      ⟪m.pair.externalForce m.external (X.x.q t) (X.offsets m t),X.x.u t⟫) t :=
  m.pair.energy_deriv h.inner h.inner_accel hn

lemma Apart.energy_rate (h : X.Apart m D δ t) (hn : X.Newton m t)
    (hx : X.x.q t ≠ 0) (hd : 0 < d) (hD : d ≤ D) (hr : ‖X.x.q t‖ ≤ d/2)
    (hr' : ‖X.x.q t‖ ≤ 1) (hy : d ≤ ‖(X.y m).q t‖) (he : X.energy m t ≤ 0) :
    ∃ e, HasDerivAt (X.energy m) e t ∧ ‖e‖ ≤ energyRate m d := by
  refine ⟨_,hn.energy_deriv hx,?_⟩
  have hf := m.pair.external_bound m.external_pos m.external_sum hd hr (h.offsets hD hy)
  have hu := m.pair.bound_spin hx he hr'
  have h₁ := m.pair.μ_pos
  have h₂ := m.total_pos
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos h₁]
  refine (mul_le_mul_of_nonneg_left (norm_inner_le_norm (𝕜 := ℝ) _ _) h₁.le).trans ?_
  calc
    _ ≤ m.pair.μ * (m.total * (44*‖X.x.q t‖/d^3) * ‖X.x.u t‖) := by gcongr
    _ = m.pair.μ * m.total * (44/d^3) * (‖X.x.q t‖ * ‖X.x.u t‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hu (by positivity)

end System

end

/-!
## Continuation of the hard binary and outward messenger

Trace time increases backwards from the slab. The interval ends on
the first exterior event or at the original initial data. The choice
of the endpoint is independent of the two conditions proved here.
-/

section

namespace System

variable {X : System} {m : Masses} {d D δ E T τ : ℝ} {e : Space}

lemma energyRate_nonneg (m : Masses) (hd : 0 < d) : 0 ≤ energyRate m d := by
  have := m.pair.μ_pos
  have := m.pair.total_pos
  have := m.total_pos
  unfold energyRate
  positivity

lemma trace_stable (ht : τ ∈ Icc 0 T) (hn : ∀ t ∈ Icc 0 τ, X.Newton m t)
    (hx : ∀ t ∈ Icc 0 τ, X.x.q t ≠ 0) (ha : ∀ t ∈ Icc 0 τ, X.Apart m D δ t)
    (hd : 0 < d) (hD : d ≤ D) (hE : 0 < E)
    (h₁ : m.pair.a*m.pair.b/E ≤ d/2) (h₂ : m.pair.a*m.pair.b/E ≤ 1)
    (hsize : T * energyRate m d < E)
    (he : ‖e‖ = 1) (hq : d < ⟪e,(X.y m).q 0⟫)
    (hu : T * (8*m.total/d^2) ≤ ⟪e,(X.y m).u 0⟫) (hb : X.energy m 0 ≤ -(2*E)) :
    ∀ t ∈ Icc 0 τ, X.energy m t < -E ∧ d < ‖(X.y m).q t‖ ∧ ‖X.x.q t‖ ≤ d/2 := by
  let g (t : ℝ) := max (X.energy m t + E) (d - ‖(X.y m).q t‖)
  have hc₁ : ContinuousOn (X.energy m) (Icc 0 τ) :=
    fun t h => ((hn t h).energy_deriv (hx t h)).continuousAt.continuousWithinAt
  have hc₂ : ContinuousOn (X.y m).q (Icc 0 τ) :=
    fun t h => (hn t h).relative.continuous.continuousWithinAt
  have hc : ContinuousOn g (Icc 0 τ) :=
    (hc₁.add continuousOn_const).sup (continuousOn_const.sub hc₂.norm)
  have h₀ : g 0 ≤ 0 := max_le (by linarith)
    (sub_nonpos.mpr (hq.le.trans ((le_abs_self _).trans (inner_bound he _))))
  have hweak t (h : g t ≤ 0) : X.energy m t ≤ -E ∧ d ≤ ‖(X.y m).q t‖ ∧
      ‖X.x.q t‖ ≤ m.pair.a*m.pair.b/E := by
    obtain ⟨hl,hr⟩ := max_le_iff.mp h
    have hu' : X.energy m t ≤ -E := by linarith
    exact ⟨hu',sub_nonpos.mp hr,m.pair.radius_of_binding hE hu'⟩
  have hg : ∀ t ∈ Icc 0 τ, g t < 0 := by
    apply propagate ordConnected_Icc (left_mem_Icc.mpr ht.1) hc h₀
    intro t hts ht'
    rw [uIcc_of_le hts.1] at ht'
    have hsub : Icc 0 t ⊆ Icc 0 τ := Icc_subset_Icc_right hts.2
    have htt : t ∈ Icc 0 T := ⟨hts.1,hts.2.trans ht.2⟩
    refine max_lt ?_ (sub_neg.mpr ?_)
    · have hctrl : ‖X.energy m t - X.energy m 0‖ ≤ (t-0)*energyRate m d := by
        apply change_le_const hts.1
        intro s hs
        obtain ⟨h₃,h₄,h₅⟩ := hweak s (ht' s hs)
        exact (ha s (hsub hs)).energy_rate (hn s (hsub hs)) (hx s (hsub hs)) hd hD
          (h₅.trans h₁) (h₅.trans h₂) h₄ (h₃.trans (neg_nonpos.mpr hE.le))
      rw [Real.norm_eq_abs, sub_zero t] at hctrl
      linarith [(abs_le.mp hctrl).2, mul_le_mul_of_nonneg_right htt.2 (energyRate_nonneg m hd)]
    · have hm := m.total_pos
      apply hq.trans_le (Motion.outward he (by positivity) htt hu ?_)
      intro s hs
      obtain ⟨_,h₄,h₅⟩ := hweak s (ht' s hs)
      exact (ha s (hsub hs)).relative (hn s (hsub hs)) hd hD (h₅.trans h₁) h₄
  intro t h
  obtain ⟨hl,hr⟩ := max_lt_iff.mp (hg t h)
  exact ⟨by linarith,sub_neg.mp hr, (hweak t (hg t h).le).2.2.trans h₁⟩

end System

end

/-!
## First exterior encounter or return to the initial data
-/

section

namespace System

def clearance (X : System) (m : Masses) (D δ t : ℝ) :=
  min (‖X.out.q t‖ - δ)
    (min (min (‖X.left.q t - (X.binary m).q t‖ - D) (‖X.left.q t - X.third.q t‖ - D))
      (min (‖X.right.q t - (X.binary m).q t‖ - D) (‖X.right.q t - X.third.q t‖ - D)))

variable {X : System} {m : Masses} {D δ T t : ℝ}

lemma clearance_nonneg : 0 ≤ X.clearance m D δ t ↔ X.Apart m D δ t := by
  simp [clearance,Apart]

lemma continuous_clearance (hn : ∀ t ∈ Icc 0 T, X.Newton m t) :
    ContinuousOn (X.clearance m D δ) (Icc 0 T) := by
  have hc : ContinuousOn X.out.q (Icc 0 T) :=
    fun t h => (hn t h).exterior.continuous.continuousWithinAt
  have hb : ContinuousOn (X.binary m).q (Icc 0 T) :=
    fun t h => (hn t h).binary.continuous.continuousWithinAt
  have hu : ContinuousOn X.third.q (Icc 0 T) :=
    fun t h => (hn t h).q₃.continuous.continuousWithinAt
  have hl : ContinuousOn X.left.q (Icc 0 T) :=
    fun t h => (hn t h).q₄.continuous.continuousWithinAt
  have hr : ContinuousOn X.right.q (Icc 0 T) :=
    fun t h => (hn t h).q₅.continuous.continuousWithinAt
  exact (hc.norm.sub continuousOn_const).inf
    ((((hl.sub hb).norm.sub continuousOn_const).inf
       ((hl.sub hu).norm.sub continuousOn_const)).inf
      (((hr.sub hb).norm.sub continuousOn_const).inf
       ((hr.sub hu).norm.sub continuousOn_const)))

lemma trace_time (hT : 0 ≤ T) (hn : ∀ t ∈ Icc 0 T, X.Newton m t)
    (ha : X.Apart m D δ 0) :
    ∃ τ ∈ Icc 0 T, (∀ t ∈ Icc 0 τ, X.Apart m D δ t) ∧
      (τ = T ∨ ‖X.out.q τ‖ ≤ δ ∨ ∃ Z ∈ ({X.left,X.right} : Set Motion),
        ‖Z.q τ - (X.binary m).q τ‖ ≤ D ∨ ‖Z.q τ - X.third.q τ‖ ≤ D) := by
  by_cases h : ∀ t ∈ Icc 0 T, X.Apart m D δ t
  · exact ⟨T,right_mem_Icc.mpr hT,h,Or.inl rfl⟩
  push Not at h
  obtain ⟨t,ht,ht'⟩ := h
  rw [← clearance_nonneg] at ht'
  obtain ⟨τ,hτ,he,hb⟩ := first_descent ht.1
    ((continuous_clearance hn).mono (Icc_subset_Icc_right ht.2))
    (clearance_nonneg.mpr ha) (le_of_not_ge ht')
  refine ⟨τ,⟨hτ.1,hτ.2.trans ht.2⟩,fun s hs => clearance_nonneg.mp (hb s hs),Or.inr ?_⟩
  have hl := he.le
  simp only [clearance,min_le_iff,sub_nonpos] at hl
  rcases hl with hq|hl|hr
  · exact Or.inl hq
  · exact Or.inr ⟨X.left,by simp,hl⟩
  · exact Or.inr ⟨X.right,by simp,hr⟩

end System

end

/-!
## An encounter with either member of the incoming split

Both tube axes and offsets are fixed by the exterior variables, namely
the motion of a single relative to the center of the whole triple.
-/

section

namespace System

def traceError (m : Masses) (T Y d D δ : ℝ) :=
  Y + T^2 * (outerAccel m D δ + 4*m.total/d^2) + D

def targeted (X : System) (m : Masses) (Z : Motion) (J : ℝ) :=
  ∃ lam ∈ ({1/m.pair.total,-(1/m.third)} : Set ℝ),
    aimed ((Z-X.cluster m).q 0) ((Z-X.cluster m).u 0) (X.momentum m 0)
      lam (J/|lam|)

lemma exterior_center_gap (X : System) (m : Masses) (Z : Motion) {Y : ℝ}
    (hy : ‖(X.y m).q 0‖ ≤ Y) :
    ‖(Z-X.cluster m).q 0 - (Z-X.binary m).q 0‖ ≤ Y ∧
    ‖(Z-X.cluster m).q 0 - (Z-X.third).q 0‖ ≤ Y := by
  let b := (X.binary m).q 0
  let c := X.third.q 0
  change ‖Z.q 0 - m.triple.center b c - (Z.q 0 - b)‖ ≤ Y ∧
    ‖Z.q 0 - m.triple.center b c - (Z.q 0 - c)‖ ≤ Y
  constructor
  · rw [PairMass.center, show Z.q 0 - (b + m.triple.l • (c-b)) - (Z.q 0 - b) =
      -(m.triple.l • (c-b)) by abel,norm_neg]
    exact (m.triple.left_norm _).trans hy
  · rw [PairMass.right_center, show Z.q 0 - (c + m.triple.r • (c-b)) - (Z.q 0 - c) =
      -(m.triple.r • (c-b)) by abel,norm_neg]
    exact (m.triple.right_norm _).trans hy

variable {X : System} {m : Masses} {d D δ Y τ T Q U : ℝ}

lemma outerAccel_pos (m : Masses) (hD : 0 < D) (hδ : 0 < δ) :
    0 < outerAccel m D δ := by
  have := m.total_pos
  unfold outerAccel
  positivity

lemma history_aim (ht : τ ∈ Icc 0 T) (hn : ∀ t ∈ Icc 0 τ, X.Newton m t)
    (ha : ∀ t ∈ Icc 0 τ, X.Apart m D δ t) (hd : 0 < d) (hD : d ≤ D) (hδ : 0 < δ)
    (hr : ∀ t ∈ Icc 0 τ, ‖X.x.q t‖ ≤ d/2)
    (hy : ∀ t ∈ Icc 0 τ, d ≤ ‖(X.y m).q t‖)
    (hY : ‖(X.y m).q 0‖ ≤ Y) (hQ : 0 < Q) (hU : 0 < U)
    (he : 2*traceError m T Y d D δ ≤ Q)
    {Z : Motion} (hz : Z ∈ ({X.left,X.right} : Set Motion))
    (hq : Q ≤ ‖(Z-X.cluster m).q 0‖)
    (hu : ‖(Z-X.binary m).u 0‖ ≤ U ∧ ‖(Z-X.third).u 0‖ ≤ U)
    (hit : ‖Z.q τ - (X.binary m).q τ‖ ≤ D ∨ ‖Z.q τ - X.third.q τ‖ ≤ D) :
    X.targeted m Z (2*traceError m T Y d D δ*U/Q) := by
  have hD' := hd.trans_le hD
  have hy₀ := (norm_nonneg _).trans hY
  have h₁ := outerAccel_pos m hD' hδ
  have h₂ := m.total_pos
  have hb (t : ℝ) (h : t ∈ Icc 0 τ) := (ha t h).centers (hn t h) hd hD (hr t h) (hy t h)
  have hc t (h : t ∈ Icc 0 τ) := (ha t h).singles (hn t h) hδ hD'
    ((hr t h).trans (by gcongr)) hz
  have hx := X.exterior_center_gap m Z hY
  rcases hit with h|h
  · refine ⟨1/m.pair.total,by simp,?_⟩
    rw [div_div]
    exact aim_from_motion (one_div_ne_zero m.pair.total_pos.ne') (by positivity) hy₀ hD'.le
      hQ hU he hq hu.1 hx.1 (m.triple.binary_velocity _ _ _) ht
      (fun t h' => (hc t h').sub (hb t h').1) h
  · refine ⟨-(1/m.third),by simp,?_⟩
    rw [div_div]
    exact aim_from_motion (neg_ne_zero.mpr (one_div_ne_zero m.positive.ne')) (by positivity)
      hy₀ hD'.le hQ hU he hq hu.2 hx.2 (m.triple.messenger_velocity _ _ _) ht
      (fun t h' => (hc t h').sub (hb t h').2) h

end System

end

/-!
## Backward alternatives on the incoming unit slab

Apply to the reversed Newtonian system starting at the time of the slab.
The binding threshold E, the distance and speed bounds and the projection
test concern the state at the slab. The remote endpoint only contributes
an initial spin bound.
-/

section

namespace System

def spinLimit (m : Masses) (T D δ R U H : ℝ) :=
  let A := outerAccel m D δ + outerAccel m D δ
  max H (δ*(U+T*A)) + T*((R+T*(U+T*A))*(8*m.total/D^2))

variable {X : System} {m : Masses} {d D δ T τ R U H Y Q E : ℝ}

lemma history_spin (ht : τ ∈ Icc 0 T) (hn : ∀ t ∈ Icc 0 τ, X.Newton m t)
    (ha : ∀ t ∈ Icc 0 τ, X.Apart m D δ t) (hD : 0 < D) (hδ : 0 < δ)
    (hr : ∀ t ∈ Icc 0 τ, ‖X.x.q t‖ ≤ D/2)
    (hR : ‖X.out.q 0‖ ≤ R) (hU : ‖X.out.u 0‖ ≤ U)
    (hend : ‖X.out.orbitSpin τ‖ ≤ H ∨ ‖X.out.q τ‖ ≤ δ) :
    ‖X.out.orbitSpin 0‖ ≤ spinLimit m T D δ R U H := by
  have hh := outerAccel_pos m hD hδ
  have hp := m.total_pos
  exact Motion.outer_spin_bound ht (by positivity) (by positivity)
    ((norm_nonneg _).trans hU) ((norm_nonneg _).trans hR) hδ.le hR hU
    (fun t h => ((ha t h).singles (hn t h) hδ hD (hr t h) (by simp : X.right ∈ _)).sub
      ((ha t h).singles (hn t h) hδ hD (hr t h) (by simp : X.left ∈ _)))
    (fun t h => (ha t h).outer_torque (hn t h) hD (hr t h)) hend

/-- The extra angular or targeting test follows from Newtonian motion.
No encounter history or regularity of a scattering map is assumed. -/
theorem incoming_history (hT : 0 ≤ T) (hn : ∀ t ∈ Icc 0 T, X.Newton m t)
    (hx : ∀ t ∈ Icc 0 T, X.x.q t ≠ 0) (ha : X.Apart m D δ 0)
    (hd : 0 < d) (hD : d ≤ D) (hδ : 0 < δ) (hE : 0 < E)
    (h₁ : m.pair.a*m.pair.b/E ≤ d/2) (h₂ : m.pair.a*m.pair.b/E ≤ 1)
    (hsize : T * energyRate m d < E)
    {e : Space} (he : ‖e‖ = 1) (hq : d < ⟪e,(X.y m).q 0⟫)
    (hu : T * (8*m.total/d^2) ≤ ⟪e,(X.y m).u 0⟫) (hb : X.energy m 0 ≤ -(2*E))
    (hR : ‖X.out.q 0‖ ≤ R) (hU : ‖X.out.u 0‖ ≤ U) (hu' : 0 < U)
    (hY : ‖(X.y m).q 0‖ ≤ Y) (hQ : 0 < Q) (herr : 2*traceError m T Y d D δ ≤ Q)
    (hZ : ∀ Z ∈ ({X.left,X.right} : Set Motion), Q ≤ ‖(Z-X.cluster m).q 0‖ ∧
      ‖(Z-X.binary m).u 0‖ ≤ U ∧ ‖(Z-X.third).u 0‖ ≤ U)
    (hend : ‖X.out.orbitSpin T‖ ≤ H) :
    ‖X.out.orbitSpin 0‖ ≤ spinLimit m T D δ R U H ∨
      ∃ Z ∈ ({X.left,X.right} : Set Motion), X.targeted m Z (2*traceError m T Y d D δ*U/Q) := by
  obtain ⟨τ,ht,hapart,hcase⟩ := trace_time hT hn ha
  have hm : ∀ t ∈ Icc 0 τ, X.Newton m t := fun t h => hn t (Icc_subset_Icc_right ht.2 h)
  have hs := trace_stable ht hm (fun t h => hx t (Icc_subset_Icc_right ht.2 h)) hapart
    hd hD hE h₁ h₂ hsize he hq hu hb
  have hc : ‖X.out.orbitSpin τ‖ ≤ H ∨ ‖X.out.q τ‖ ≤ δ →
      ‖X.out.orbitSpin 0‖ ≤ spinLimit m T D δ R U H :=
    history_spin ht hm hapart (hd.trans_le hD) hδ
      (fun t h => (hs t h).2.2.trans (by gcongr)) hR hU
  rcases hcase with h|h|⟨Z,hz,hit⟩
  · exact Or.inl (hc (Or.inl (by rwa [h])))
  · exact Or.inl (hc (Or.inr h))
  · exact Or.inr ⟨Z,hz,history_aim ht hm hapart hd hD hδ (fun t h => (hs t h).2.2)
      (fun t h => (hs t h).2.1.le) hY hQ hu' herr hz (hZ Z hz).1 (hZ Z hz).2 hit⟩

end System

end

/-!
## Reversing the trajectory at a slab time
-/

section

lemma spin_neg_right (x y : Space) : spin x (-y) = -spin x y := by
  simpa using spin_smul_right (-1) x y

lemma aimed_reverse {X u p : Space} {lam J : ℝ} :
    aimed X (-u) (-p) lam J ↔ aimed X u p lam J := by
  rw [aimed,aimed,smul_neg,spin_neg_right,spin_neg_right,neg_sub_neg, norm_sub_rev]

lemma PairMass.center_neg (m : PairMass) (q₁ q₂ : Space) :
    m.center (-q₁) (-q₂) = -m.center q₁ q₂ := by
  unfold center
  module

namespace System

def reverse (X : System) (T : ℝ) : System :=
  ⟨X.first.reverse T,X.second.reverse T,X.third.reverse T,X.left.reverse T,X.right.reverse T⟩

variable {X : System} {m : Masses} {T t : ℝ}

lemma Newton.reverse (h : X.Newton m (T-t)) : (X.reverse T).Newton m t :=
  ⟨h.q₁.reverse,h.q₂.reverse,h.q₃.reverse,h.q₄.reverse,h.q₅.reverse,
    h.u₁.reverse,h.u₂.reverse,h.u₃.reverse,h.u₄.reverse,h.u₅.reverse⟩

lemma reverse_newton (h : ∀ t ∈ Icc 0 T, X.Newton m t) :
    ∀ t ∈ Icc 0 T, (X.reverse T).Newton m t :=
  fun t ht => (h (T-t) ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩).reverse

lemma reverse_energy (X : System) (m : Masses) (T t : ℝ) :
    (X.reverse T).energy m t = X.energy m (T-t) := by
  simp only [energy,x,Motion.sub_q,Motion.sub_u,reverse,Motion.reverse,PairMass.energy,
    neg_sub_neg,norm_sub_rev (X.first.u _) (X.second.u _)]

lemma reverse_outer (X : System) (T t : ℝ) :
    ‖(X.reverse T).out.orbitSpin t‖ = ‖X.out.orbitSpin (T-t)‖ := by
  simp only [Motion.orbitSpin,out,Motion.sub_q,Motion.sub_u,reverse,Motion.reverse,
    show -X.right.u (T-t) - -X.left.u (T-t) = -(X.right.u (T-t) - X.left.u (T-t)) by abel,
    spin_neg_right,norm_neg]

lemma reverse_momentum (X : System) (m : Masses) (T t : ℝ) :
    (X.reverse T).momentum m t = -X.momentum m (T-t) := by
  simp only [momentum,y,binary,Motion.bary,Motion.sub_u,reverse,Motion.reverse,
    PairMass.center_neg]
  module

lemma reverse_targeted (X : System) (m : Masses) (T J : ℝ) (Z : Motion) :
    (X.reverse T).targeted m (Z.reverse T) J ↔
      ∃ lam ∈ ({1/m.pair.total,-(1/m.third)} : Set ℝ),
        aimed ((Z-X.cluster m).q T) ((Z-X.cluster m).u T) (X.momentum m T) lam (J/|lam|) := by
  unfold targeted
  rw [reverse_momentum, sub_zero]
  have hq : (Z.reverse T - (X.reverse T).cluster m).q 0 = (Z-X.cluster m).q T := by
    simp only [Motion.sub_q,cluster,binary,Motion.bary,reverse,Motion.reverse,sub_zero]
  have hu : (Z.reverse T - (X.reverse T).cluster m).u 0 = -(Z-X.cluster m).u T := by
    simp only [Motion.sub_u,cluster,binary,Motion.bary,reverse,Motion.reverse,sub_zero,
      PairMass.center_neg]
    abel
  simp only [hq,hu,aimed_reverse]

end System

end

/-!
## Size of the backward alternatives

Write V = r²⁰. The exterior cutoffs D = r and δ = 1/r are powers
V^(1/20) and V^(-1/20) respectively. The spin limit grows as r¹⁹
and the targeting error as r², uniformly on bounded time horizons.
-/

section

namespace System

variable {T Y r R U H d : ℝ} (m : Masses)

lemma outer_scale (hr : 1 ≤ r) : outerAccel m r (1/r) ≤ 5*m.total*r^2 := by
  have ht := m.total_pos
  have hp : 0 < r := by linarith
  have h : 1 ≤ r^2 := one_le_pow₀ hr
  unfold outerAccel
  calc
    _ ≤ m.total*r^2 + 4*m.total*r^2 := by
      rw [div_pow,one_pow,one_div, div_inv_eq_mul]
      apply add_le_add (le_of_eq rfl)
      exact (div_le_self (by positivity) h).trans (le_mul_of_one_le_right (by positivity) h)
    _ = _ := by ring

def errorCoeff (m : Masses) (T Y d : ℝ) :=
  Y + T^2 * (5*m.total + 4*m.total/d^2) + 1

lemma error_scale (hr : 1 ≤ r) (hy : 0 ≤ Y) :
    traceError m T Y d r (1/r) ≤ errorCoeff m T Y d * r^2 := by
  have hm := m.total_pos
  have hr' : 0 < r := by linarith
  have h : 1 ≤ r^2 := one_le_pow₀ hr
  have hu : r ≤ r^2 := by nlinarith
  unfold traceError errorCoeff
  calc
    _ ≤ Y*r^2 + T^2 * (5*m.total*r^2 + 4*m.total/d^2*r^2) + r^2 :=
      add_le_add (add_le_add (le_mul_of_one_le_right hy h)
        (mul_le_mul_of_nonneg_left (add_le_add (outer_scale m hr)
          (le_mul_of_one_le_right (by positivity) h)) (sq_nonneg _))) hu
    _ = _ := by ring

def speedCoeff (m : Masses) (T U : ℝ) := U + T*(10*m.total)

lemma speed_scale (hr : 1 ≤ r) (ht : 0 ≤ T) :
    U*r^20 + T * (outerAccel m r (1/r) + outerAccel m r (1/r)) ≤
      speedCoeff m T U * r^20 := by
  have hm := m.total_pos
  have h := (outer_scale m hr).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hr (by decide : 2 ≤ 20)) (by positivity))
  calc
    _ ≤ U*r^20 + T*(5*m.total*r^20 + 5*m.total*r^20) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add h h) ht)
    _ = _ := by unfold speedCoeff; ring

def spinCoeff (m : Masses) (T R U H : ℝ) :=
  max H (speedCoeff m T U) + T * ((R + T*speedCoeff m T U)*(8*m.total))

lemma spin_scale (hr : 1 ≤ r) (ht : 0 ≤ T) (hh : 0 ≤ H) (hu : 0 ≤ U) (hR : 0 ≤ R) :
    spinLimit m T r (1/r) (R*r^20) (U*r^20) H ≤ spinCoeff m T R U H * r^19 := by
  have hm := m.total_pos
  have hp : 0 < r := by linarith
  have hv : 0 ≤ speedCoeff m T U := by unfold speedCoeff; positivity
  have hs := speed_scale (U := U) m hr ht
  have h₁ : H ≤ max H (speedCoeff m T U) * r^19 :=
    (le_mul_of_one_le_right hh (one_le_pow₀ hr)).trans (by gcongr; exact le_max_left _ _)
  have h₂ : (1/r)*(speedCoeff m T U*r^20) ≤ max H (speedCoeff m T U) * r^19 := by
    rw [show (1/r)*(speedCoeff m T U*r^20) = speedCoeff m T U*r^19 by field_simp]
    gcongr
    exact le_max_right _ _
  unfold spinLimit spinCoeff
  dsimp only
  rw [add_mul (max H _)]
  refine add_le_add (max_le h₁ ((mul_le_mul_of_nonneg_left hs (by positivity)).trans h₂)) ?_
  calc
    _ ≤ T*((R*r^20 + T*(speedCoeff m T U*r^20))*(8*m.total/r^2)) := by gcongr
    _ = T*((R+T*speedCoeff m T U)*(8*m.total))*r^18 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by decide)) (by positivity)

end System

end

end TruthMines.FiveBody
