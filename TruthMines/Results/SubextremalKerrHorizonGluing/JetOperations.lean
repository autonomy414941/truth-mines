module

public import TruthMines.Results.SubextremalKerrHorizonGluing.CollarRead
public import TruthMines.Results.SubextremalKerrHorizonGluing.PositiveFields

/-!
# Tangential regularity and the null jet algebra
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open Superposition TruthMines.BlackHoleUniqueness

/-! ## Tangential differentiation and the sharp angular cost -/

section TangentialFields

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {P : Patch}
    {s r : ℕ} {f g : Field X}

def partialField (i : Fin 4) (f : Field X) : Field X := fun x => pderiv4 i (f x)

def dt (U : X × ℝ → H s) (q : X × ℝ) := fderiv ℝ U q (0,1)

lemma dt_smooth {U : X × ℝ → H s} (hU : ContDiff ℝ ∞ U) : ContDiff ℝ ∞ (dt U) :=
  (hU.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma dt_spec {U : X × ℝ → H s} (hU : ContDiff ℝ ∞ U) (x : X) (t : ℝ) :
    HasDerivAt (fun r : ℝ => U (x,r)) (dt U (x,t)) t := by
  have hd : HasDerivAt (fun r : ℝ => (x,r)) (0,1) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id' t)
  exact ((hU.differentiable (by simp) (x,t)).hasFDerivAt).comp_hasDerivAt t hd

lemma read_time {U : X × ℝ → H s} (hU : ContDiff ℝ ∞ U) (x : X)
    {z : Vec4} (hz : z ∈ P.face) :
    pderiv4 1 (read P U x) z = read P (dt U) x z := by
  apply pderiv4_eq_of_hasDerivAt (read_differentiable hU x hz)
  have hd : HasDerivAt (fun t : ℝ => z 1 + t) 1 0 := (hasDerivAt_id' 0).const_add _
  have hu := (dt_spec hU x (z 1 + 0)).scomp 0 hd
  have he := (eval (s := s+5) (by omega) P.chart (angle z)).hasFDerivAt.comp_hasDerivAt 0 hu
  simpa [read,angle,basisVec4_apply,Function.comp_def] using! he

def dir (d : Bool) : Pt2 := if d then (1,0) else (0,1)

def index (d : Bool) : Fin 4 := if d then 2 else 3

lemma shift_angle (d : Bool) (z : Vec4) (t : ℝ) :
    angle (z + t • basisVec4 (index d)) = angle z + t • dir d ∧
      (z + t • basisVec4 (index d)) 1 = z 1 := by
  cases d <;> simp [angle,basisVec4_apply,index,dir,Prod.mk_add_mk]

lemma read_angle {U : X × ℝ → H (s+1)} (hU : ContDiff ℝ ∞ U)
    (x : X) {z : Vec4} (hz : z ∈ P.face) (d : Bool) :
    pderiv4 (index d) (read P U x) z =
      read P (Disk.angular (s+5) P.chart d ∘ U) x z := by
  apply pderiv4_eq_of_hasDerivAt (read_differentiable hU x hz)
  let u := U (x,z 1)
  have ha : normSq2 (angle z) < 4 := hz.1.2
  have hf := (contDiffOn_evalChartH_stereoDisk2_four (k := 1) (s := s+5+1)
    (by omega) u P.chart).contDiffAt ((Disk.isOpen 4).mem_nhds ha)
  have hl : HasDerivAt (fun t : ℝ => angle z + t • dir d) (dir d) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (dir d)).const_add (angle z)
  have he := (hf.differentiableAt (by simp)).hasFDerivAt
  rw [show angle z = angle z + (0:ℝ) • dir d by simp] at he
  have h := he.comp_hasDerivAt 0 hl
  simp only [Function.comp_def, zero_smul, add_zero] at h
  have h1 := fun t => (shift_angle d z t).1
  have h2 := fun t => (shift_angle d z t).2
  simp only [read, Function.comp_apply, h1, h2]
  rw [Disk.eval_angular _ _ _ _ ha]
  simp only [eval_apply]
  cases d <;> exact h

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
lemma tangential_eq {i : Fin 4} (hi : i ≠ 0)
    {U : X × ℝ → H s} {x : X} {z : Vec4} (hz : z ∈ P.face)
    (h : ∀ w ∈ P.face, f x w = read P U x w) (hd : DifferentiableAt ℝ (f x) z) :
    pderiv4 i (f x) z = pderiv4 i (read P U x) z := by
  have he : (fun w => f x (projH4 w)) =ᶠ[𝓝 z] read P U x := by
    filter_upwards [(isOpen_cylH4 _ _).mem_nhds hz.1] with w hw
    exact (h _ (Patch.project hw)).trans (read_proj P U x w)
  have hp := pderiv4_comp_projH4_ne_zero (z := z) (f := f x)
    (by rwa [projH4_eq_self hz.2]) hi
  rw [projH4_eq_self hz.2] at hp
  rw [← hp]
  unfold pderiv4
  rw [he.fderiv_eq]

def Diff (P : Patch) (f : Field X) :=
  ∀ᶠ q in P.near X, DifferentiableAt ℝ (f q.1) q.2

theorem Rep.time (hf : Rep P s f) (hd : Diff P f) :
    Rep P s (partialField 1 f) := by
  obtain ⟨U,hU,hu⟩ := hf
  refine ⟨_,dt_smooth hU,near_iff.mpr ?_⟩
  filter_upwards [near_iff.mp hu,near_iff.mp hd] with x hx hx'
  intro z hz
  exact (tangential_eq (i := 1) (by decide) hz hx (hx' z hz)).trans (read_time hU x hz)

theorem Rep.angular (hf : Rep P (s+1) f) (hd : Diff P f) (d : Bool) :
    Rep P s (partialField (index d) f) := by
  obtain ⟨U,hU,hu⟩ := hf
  refine ⟨_,(Disk.angular (s+5) P.chart d).contDiff.comp hU,near_iff.mpr ?_⟩
  filter_upwards [near_iff.mp hu,near_iff.mp hd] with x hx hx'
  intro z hz
  have hi : index d ≠ 0 := by cases d <;> decide
  exact (tangential_eq hi hz hx (hx' z hz)).trans (read_angle hU x hz d)

end TangentialFields

/-! ## Null index weights and exact Sobolev losses -/

section NullWeights

/-!
Assign weights 2, 0, 1, 1 to the coordinate covectors. The metric itself
has weight −2. A negative total weight encodes vanishing on the face.
Products therefore respect addition of weights even when an individual
factor lies beyond the available Sobolev scale.
-/

def wt (i : Fin 4) : ℤ := if i = 0 then 2 else if i = 1 then 0 else 1

@[simp] lemma wt_zero : wt 0 = 2 := rfl
@[simp] lemma wt_one : wt 1 = 0 := rfl
@[simp] lemma wt_two : wt 2 = 1 := rfl
@[simp] lemma wt_three : wt 3 = 1 := rfl

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {P : Patch}
    {s r n : ℕ} {a b : ℤ} {f g : Field X}

def Vanish (P : Patch) (f : Field X) := ∀ᶠ q in P.near X, f q.1 q.2 = 0

structure Order (P : Patch) (s : ℕ) (a : ℤ) (f : Field X) : Prop where
  vanish : a < 0 → Vanish P f
  rep : ∀ r : ℕ, a + r ≤ s → Rep P r f

namespace Order

lemma of_vanish (h : Vanish P f) : Order P s a f := by
  refine ⟨fun _ => h,fun _ _ => (Rep.const 0).congr ?_⟩
  exact h.mono fun q hq => hq.symm

lemma zero : Order P s a (fun (_ : X) _ => 0) :=
  of_vanish (Eventually.of_forall fun _ => rfl)

lemma of_rep (hf : Rep P r f) (h : 0 ≤ a) (h' : s ≤ a + r) : Order P s a f :=
  ⟨fun hneg => (not_le.mpr hneg h).elim,fun k hk => hf.lower (by omega)⟩

lemma const (c : ℝ) : Order P s 0 (fun (_ : X) _ => c) :=
  of_rep (r := s) (Rep.const _) le_rfl (by omega)

lemma congr (h : Order P s a f) (he : ∀ᶠ q in P.near X, f q.1 q.2 = g q.1 q.2) :
    Order P s a g := by
  refine ⟨fun ha => ?_,fun r hr => (h.rep r hr).congr he⟩
  exact ((h.vanish ha).and he).mono fun q e => e.2.symm.trans e.1

lemma proj (h : Order P s a f) : Order P s a (fun x z => f x (projH4 z)) := by
  apply h.congr
  filter_upwards [near_face] with q hq
  rw [projH4_eq_self hq.2]

lemma add (hf : Order P s a f) (hg : Order P s a g) :
    Order P s a (fun x z => f x z + g x z) := by
  refine ⟨fun h => ?_, fun k hk => (hf.rep k hk).add (hg.rep k hk)⟩
  filter_upwards [hf.vanish h,hg.vanish h] with q u v
  rw [u,v,add_zero]

lemma sub (hf : Order P s a f) (hg : Order P s a g) :
    Order P s a (fun x z => f x z - g x z) := by
  refine ⟨fun h => ?_, fun k hk => (hf.rep k hk).sub (hg.rep k hk)⟩
  filter_upwards [hf.vanish h,hg.vanish h] with q u v
  rw [u,v,sub_zero]

lemma mul (hf : Order P s a f) (hg : Order P s b g) :
    Order P s (a+b) (fun x z => f x z * g x z) := by
  by_cases h : a < 0
  · apply of_vanish
    filter_upwards [hf.vanish h] with q u
    rw [u,zero_mul]
  by_cases k : b < 0
  · apply of_vanish
    filter_upwards [hg.vanish k] with q u
    rw [u,mul_zero]
  exact ⟨fun hn => by omega, fun r hr =>
    (hf.rep r (by omega)).mul (hg.rep r (by omega))⟩

lemma exp (hf : Order P s 0 f) : Order P s 0 (fun x z => Real.exp (f x z)) :=
  of_rep (hf.rep s (by omega)).exp le_rfl (by omega)

lemma inv (hf : Order P s 0 f) (h : Lower P f) :
    Order P s 0 (fun x z => (f x z)⁻¹) :=
  of_rep ((hf.rep s (by omega)).inv h) le_rfl (by omega)

end Order

omit [NormedSpace ℝ X] in
lemma Vanish.tangent (h : Vanish P f) (hd : Diff P f) {i : Fin 4} (hi : i ≠ 0) :
    Vanish P (partialField i f) := by
  apply near_iff.mpr
  filter_upwards [near_iff.mp h,near_iff.mp hd] with x h0 h1
  intro z hz
  have he : (fun w => f x (projH4 w)) =ᶠ[𝓝 z] (fun _ => 0 : Vec4 → ℝ) := by
    filter_upwards [(isOpen_cylH4 _ _).mem_nhds hz.1] with w hw
    exact h0 _ (Patch.project hw)
  have hp := pderiv4_comp_projH4_ne_zero (z := z) (f := f x)
    (by rw [projH4_eq_self hz.2]; exact h1 z hz) hi
  rw [projH4_eq_self hz.2] at hp
  change pderiv4 i (f x) z = 0
  rw [← hp]
  unfold pderiv4
  rw [he.fderiv_eq,fderiv_const_apply]
  rfl

lemma Order.tangent (hf : Order P s a f) (hd : Diff P f) {i : Fin 4} (hi : i ≠ 0) :
    Order P s (a+wt i) (partialField i f) := by
  have hn : 0 ≤ wt i := by unfold wt; split_ifs <;> norm_num
  refine ⟨fun ha => (hf.vanish (by omega)).tangent hd hi,?_⟩
  intro r hr
  fin_cases i
  · exact (hi rfl).elim
  · exact (hf.rep r (by simp at hr; omega)).time hd
  · exact (hf.rep (r+1) (by simp at hr; omega)).angular hd true
  · exact (hf.rep (r+1) (by simp at hr; omega)).angular hd false

end NullWeights

/-! ## A differential algebra for the characteristic jet filtration -/

section JetBudget

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {P : Patch}
    {s r n : ℕ} {a b : ℤ} {f g : Field X}

def GermEq (P : Patch) (f g : Field X) :=
  ∀ᶠ q in P.near X, f q.1 =ᶠ[𝓝 q.2] g q.1

def Regular (P : Patch) (f : Field X) :=
  ∀ᶠ q in P.near X, ∀ᶠ z in 𝓝 q.2, DifferentiableAt ℝ (f q.1) z

/-- Up to the indicated jet depth every trace has the order given by its
lower indices. Only a neighborhood of each point of the face is used. -/
def Budget (P : Patch) (s : ℕ) : ℕ → ℤ → Field X → Prop
  | 0, a, f => Order P s a f
  | n+1, a, f => Order P s a f ∧ Regular P f ∧
      ∀ i, Budget P s n (a+wt i) (partialField i f)

omit [NormedSpace ℝ X] in
lemma Regular.diff (hf : Regular P f) : Diff P f :=
  hf.mono fun _ h => h.self_of_nhds

omit [NormedSpace ℝ X] in
lemma GermEq.derive (h : GermEq P f g) (i : Fin 4) :
    GermEq P (partialField i f) (partialField i g) := by
  filter_upwards [h] with q hq
  filter_upwards [hq.eventuallyEq_nhds] with z hz
  exact congrArg (fun A : Vec4 →L[ℝ] ℝ => A (basisVec4 i)) hz.fderiv_eq

namespace Budget

lemma mk (h : Order P s a f) (hr : Regular P f)
    (hd : ∀ i, Budget P s n (a+wt i) (partialField i f)) : Budget P s (n+1) a f :=
  ⟨h,hr,hd⟩

lemma order (hf : Budget P s n a f) : Order P s a f := by
  cases n with
  | zero => exact hf
  | succ _ => exact hf.1

lemma regular (hf : Budget P s (n+1) a f) : Regular P f := hf.2.1

lemma derive (hf : Budget P s (n+1) a f) (i : Fin 4) :
    Budget P s n (a+wt i) (partialField i f) := hf.2.2 i

lemma truncate (hf : Budget P s (n+1) a f) : Budget P s n a f := by
  induction n generalizing a f with
  | zero => exact hf.order
  | succ _ ih => exact mk hf.order hf.regular fun i => ih (hf.derive i)

lemma congr (hf : Budget P s n a f) (he : GermEq P f g) : Budget P s n a g := by
  have ho := hf.order.congr (he.mono fun _ h => h.self_of_nhds)
  induction n generalizing a f g with
  | zero => exact ho
  | succ _ ih =>
    refine mk ho ?_ (fun i => ih (hf.derive i) (he.derive i)
      ((hf.derive i).order.congr ((he.derive i).mono fun _ h => h.self_of_nhds)))
    filter_upwards [he,hf.regular] with q h d
    filter_upwards [h.eventuallyEq_nhds,d] with z hz dz
    exact dz.congr_of_eventuallyEq hz.symm

lemma add (hf : Budget P s n a f) (hg : Budget P s n a g) :
    Budget P s n a (fun x z => f x z + g x z) := by
  induction n generalizing a f g with
  | zero => exact hf.order.add hg.order
  | succ _ ih =>
    refine mk (hf.order.add hg.order) ?_ ?_
    · filter_upwards [hf.regular,hg.regular] with q h k
      filter_upwards [h,k] with z u v
      exact u.add v
    · intro i
      apply (ih (hf.derive i) (hg.derive i)).congr
      filter_upwards [hf.regular,hg.regular] with q h k
      filter_upwards [h,k] with z u v
      exact (pderiv4_add u v i).symm

lemma sub (hf : Budget P s n a f) (hg : Budget P s n a g) :
    Budget P s n a (fun x z => f x z - g x z) := by
  induction n generalizing a f g with
  | zero => exact hf.order.sub hg.order
  | succ _ ih =>
    refine mk (hf.order.sub hg.order) ?_ ?_
    · filter_upwards [hf.regular,hg.regular] with q h k
      filter_upwards [h,k] with z u v
      exact u.sub v
    · intro i
      apply (ih (hf.derive i) (hg.derive i)).congr
      filter_upwards [hf.regular,hg.regular] with q h k
      filter_upwards [h,k] with z u v
      exact (pderiv4_sub u v i).symm

lemma mul (hf : Budget P s n a f) (hg : Budget P s n b g) :
    Budget P s n (a+b) (fun x z => f x z * g x z) := by
  induction n generalizing a b f g with
  | zero => exact hf.order.mul hg.order
  | succ _ ih =>
    refine mk (hf.order.mul hg.order) ?_ ?_
    · filter_upwards [hf.regular,hg.regular] with q h k
      filter_upwards [h,k] with z u v
      exact u.mul v
    · intro i
      have h₁ := ih (hf.derive i) hg.truncate
      have h₂ := ih hf.truncate (hg.derive i)
      rw [add_right_comm a (wt i) b] at h₁
      rw [← add_assoc] at h₂
      apply (h₁.add h₂).congr
      filter_upwards [hf.regular,hg.regular] with q h k
      filter_upwards [h,k] with z u v
      exact (pderiv4_mul u v i).symm

end Budget

end JetBudget

/-! ## Scalar operations in the null jet algebra -/

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {P : Patch}
    {s r n : ℕ} {a b : ℤ} {f g : Field X}

namespace Budget

lemma zero : Budget P s n a (fun (_ : X) _ => 0) := by
  induction n generalizing a with
  | zero => exact Order.zero
  | succ _ ih =>
    refine mk Order.zero (Eventually.of_forall fun _ =>
      Eventually.of_forall fun _ => differentiableAt_const _) ?_
    intro i
    apply (ih (a := a+wt i)).congr
    exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => (pderiv4_const _ _ _).symm

lemma const (c : ℝ) : Budget P s n 0 (fun (_ : X) _ => c) := by
  cases n with
  | zero => exact Order.const c
  | succ _ =>
    refine mk (Order.const c) (Eventually.of_forall fun _ =>
      Eventually.of_forall fun _ => differentiableAt_const _) ?_
    intro i
    apply zero.congr
    exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => (pderiv4_const _ _ _).symm

lemma normal : Budget P s n (-2) (fun (_ : X) z => z 0) := by
  have h : Order P s (-2) (fun (_ : X) z => z 0) :=
    Order.of_vanish (near_face.mono fun _ h => h.2)
  cases n with
  | zero => exact h
  | succ n =>
    refine mk h (Eventually.of_forall fun _ =>
      Eventually.of_forall fun _ => (coordCLM4 0).differentiableAt) ?_
    intro i
    by_cases hi : 0 = i
    · subst i
      rw [wt_zero,neg_add_cancel]
      apply (const 1).congr
      exact Eventually.of_forall fun _ => Eventually.of_forall fun z =>
        (by rw [partialField,pderiv4_coord,ite_eq_left rfl])
    · apply zero.congr
      exact Eventually.of_forall fun _ => Eventually.of_forall fun z =>
        (by rw [partialField,pderiv4_coord,ite_eq_right hi])

lemma neg (hf : Budget P s n a f) : Budget P s n a (fun x z => -(f x z)) := by
  simpa only [zero_sub] using (zero (P := P) (s := s) (n := n) (a := a)).sub hf

lemma scale (hf : Budget P s n a f) (c : ℝ) :
    Budget P s n a (fun x z => c * f x z) := by
  simpa only [zero_add] using (const c).mul hf

lemma mul_as {c : ℤ} (hf : Budget P s n a f) (hg : Budget P s n b g) (he : a+b = c) :
    Budget P s n c (fun x z => f x z * g x z) := he ▸ hf.mul hg

lemma pow (hf : Budget P s n a f) (m : ℕ) :
    Budget P s n (m*a) (fun x z => (f x z)^m) := by
  induction m with
  | zero => simp only [pow_zero,Nat.cast_zero,zero_mul]; exact const 1
  | succ m ih =>
    simp only [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul hf

lemma square (hf : Budget P s n 0 f) : Budget P s n 0 (fun x z => (f x z)^2) := by
  simpa only [mul_zero] using hf.pow 2

lemma sum {I : Type} {F : I → Field X} (S : Finset I)
    (h : ∀ i, Budget P s n a (F i)) :
    Budget P s n a (fun x z => ∑ i ∈ S, F i x z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

lemma exp (hf : Budget P s n 0 f) : Budget P s n 0 (fun x z => Real.exp (f x z)) := by
  induction n with
  | zero => exact hf.order.exp
  | succ _ ih =>
    refine mk hf.order.exp ?_ ?_
    · exact hf.regular.mono fun _ h => h.mono fun _ d => d.exp
    · intro i
      apply ((ih hf.truncate).mul_as (hf.derive i) (by omega)).congr
      filter_upwards [hf.regular] with q h
      filter_upwards [h] with z d
      unfold partialField pderiv4
      rw [d.hasFDerivAt.exp.fderiv]
      rfl

lemma inv (hf : Budget P s n 0 f) (hl : Lower P f) :
    Budget P s n 0 (fun x z => (f x z)⁻¹) := by
  induction n with
  | zero => exact hf.order.inv hl
  | succ _ ih =>
    have hv : ∀ᶠ q in P.near X, ∀ᶠ z in 𝓝 q.2, f q.1 z ≠ 0 := by
      filter_upwards [hf.regular.diff,hl.pos] with q hd hp
      exact hd.continuousAt.eventually_ne hp.ne'
    refine mk (hf.order.inv hl) ?_ ?_
    · filter_upwards [hf.regular,hv] with q h k
      filter_upwards [h,k] with z d hn
      exact d.inv hn
    · intro i
      apply ((hf.derive i).neg.mul_as (ih hf.truncate).square (by omega)).congr
      filter_upwards [hf.regular,hv] with q h k
      filter_upwards [h,k] with z d hn
      symm
      apply pderiv4_eq_of_hasDerivAt (d.inv hn)
      have hline : HasDerivAt (fun t : ℝ => z + t • basisVec4 i) (basisVec4 i) 0 := by
        simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (basisVec4 i)).const_add z
      have hdf := d.hasFDerivAt
      rw [show z = z + (0:ℝ) • basisVec4 i by simp] at hdf
      have hd := (hdf.comp_hasDerivAt (0:ℝ) hline).inv (by simpa using hn)
      simpa [partialField,pderiv4,Function.comp_def,div_eq_mul_inv,inv_pow] using! hd

lemma div (hf : Budget P s n a f) (hg : Budget P s n 0 g) (hl : Lower P g) :
    Budget P s n a (fun x z => f x z / g x z) := by
  simpa only [div_eq_mul_inv,add_zero] using hf.mul (hg.inv hl)

end Budget

end TruthMines.SubextremalKerrHorizonGluing.Collar
