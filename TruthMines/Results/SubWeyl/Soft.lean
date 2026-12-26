module

public import TruthMines.Results.SubWeyl.Program
public import TruthMines.Results.SubWeyl.Family

/-!
# Amplitudes and subpower seminorms

A bound may grow slower than any fixed positive power. The same
convention is used for support radii of inactive factors. All derivative
bounds are for one fixed order at a time.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl

open Filter Topology Set
open scoped ContDiff ComplexConjugate

structure Budget (L : Scale) where
  val : ℕ → ℝ
  rate : L.Upper val 0
  unit : ∀ᶠ i in L.F, 1 ≤ val i

variable {L : Scale}

namespace Budget

instance : CoeFun (Budget L) (fun _ => ℕ → ℝ) := ⟨val⟩

theorem nonneg (b : Budget L) : ∀ᶠ n in L.F, 0 ≤ b n :=
  b.unit.mono fun _ h => zero_le_one.trans h

def const (L : Scale) (c : ℝ) : Budget L :=
  ⟨fun _ => max c 1,L.upper_const _,Eventually.of_forall fun _ => le_max_right _ _⟩

def add (b d : Budget L) : Budget L :=
  ⟨_,b.rate.add d.rate,by filter_upwards [b.unit,d.unit] with i hi hi' using by linarith⟩

def mul (b d : Budget L) : Budget L :=
  ⟨_,b.rate.product d.rate b.nonneg d.nonneg,by
    filter_upwards [b.unit,d.unit] with i hi hi' using one_le_mul_of_one_le_of_one_le hi hi'⟩

def ofUpper {r : ℕ → ℝ} (h : L.Upper r 0) : Budget L :=
  ⟨fun n => max (r n) 1,fun a ha => by
    filter_upwards [h a ha,(L.upper_const 1) a ha] with i hi hi' using max_le hi hi',
    Eventually.of_forall fun _ => le_max_right _ _⟩

theorem le {r : ℕ → ℝ} (h : L.Upper r 0) (n : ℕ) : r n ≤ ofUpper h n := le_max_left _ _

end Budget

def SoftOn {α : Type} (L : Scale) (K : Set α) (f : ℕ → α → ℂ) :=
  ∃ C : Budget L, ∀ᶠ n in L.F, ∀ x ∈ K, ‖f n x‖ ≤ C n

namespace SoftOn

variable {α : Type} {K : Set α} {f g : ℕ → α → ℂ}

theorem congr (h : SoftOn L K f) (e : ∀ᶠ n in L.F, ∀ x ∈ K, f n x = g n x) :
    SoftOn L K g := by
  obtain ⟨C,hc⟩ := h
  refine ⟨C,?_⟩
  filter_upwards [hc,e] with i hi ei
  exact fun x hx => (congrArg norm (ei _ hx)).symm.le.trans (hi _ hx)

theorem of_const {C : ℝ} (h : ∀ᶠ n in L.F, ∀ x ∈ K, ‖f n x‖ ≤ C) : SoftOn L K f :=
  ⟨Budget.const L C,h.mono fun _ e x hx => (e x hx).trans (le_max_left _ _)⟩

theorem add (h : SoftOn L K f) (h' : SoftOn L K g) :
    SoftOn L K (fun i x => f i x + g i x) := by
  obtain ⟨C,hc⟩ := h
  obtain ⟨D,hd⟩ := h'
  refine ⟨C.add D,?_⟩
  filter_upwards [hc,hd] with i hi hi' x hx
  exact (norm_add_le _ _).trans (add_le_add (hi x hx) (hi' x hx))

theorem mul (h : SoftOn L K f) (h' : SoftOn L K g) :
    SoftOn L K (fun i x => f i x * g i x) := by
  obtain ⟨C,hc⟩ := h
  obtain ⟨D,hd⟩ := h'
  refine ⟨C.mul D,?_⟩
  filter_upwards [hc,hd,C.nonneg] with i hi hi' hp x hx
  rw [norm_mul]
  exact mul_le_mul (hi _ hx) (hi' _ hx) (norm_nonneg _) hp

theorem const_complex (L : Scale) (K : Set α) (c : ℂ) :
    SoftOn L K (fun _ _ => c) := of_const (C := ‖c‖) (Eventually.of_forall fun _ _ _ => le_rfl)

theorem const_real (K : Set α) {p : ℕ → ℝ} (hp : L.Upper (fun n => |p n|) 0) :
    SoftOn L K (fun i _ => (p i : ℂ)) := by
  refine ⟨Budget.ofUpper hp,Eventually.of_forall fun i _ _ => ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact Budget.le hp i

end SoftOn

theorem jet_smooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (h : ContDiff ℝ ∞ f) (k : ℕ) : ContDiff ℝ ∞ (iteratedDeriv k f) := by
  induction k with
  | zero => rwa [iteratedDeriv_zero]
  | succ k ih => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp ih).2

theorem jet_support (f : ℝ → ℂ) (k : ℕ) :
    tsupport (iteratedDeriv k f) ⊆ tsupport f := by
  induction k with
  | zero => rw [iteratedDeriv_zero]
  | succ k ih => rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans ih

def jet (f : Window) (k : ℕ) : Window := fun i => iteratedDeriv k (f i)

@[simp] theorem jet_zero (f : Window) : jet f 0 = f :=
  funext fun _ => iteratedDeriv_zero

theorem jet_succ (f : Window) (j : ℕ) :
    jet f (j+1) = jet (fun i => deriv (f i)) j := funext fun _ => iteratedDeriv_succ'

/-- Smooth with all fixed derivatives bounded to subpower order on K. -/
structure SymbolOn (L : Scale) (K : Set ℝ) (f : Window) : Prop where
  smooth : ∀ᶠ i in L.F, ContDiff ℝ ∞ (f i)
  jets : ∀ k, SoftOn L K (jet f k)

def Inside (L : Scale) (f : Window) (K : Set ℝ) :=
  ∀ᶠ n in L.F, tsupport (f n) ⊆ K

structure Light (L : Scale) (f : Window) : Prop extends SymbolOn L univ f where
  radius : ∃ r : Budget L, ∀ᶠ i in L.F, ∀ x ∈ tsupport (f i), |x| ≤ r i

variable {f g : Window} {K : Set ℝ}

theorem SymbolOn.value (h : SymbolOn L K f) : SoftOn L K f := by
  simpa using h.jets 0

theorem SymbolOn.dx (h : SymbolOn L K f) : SymbolOn L K (fun i => deriv (f i)) := by
  refine ⟨h.smooth.mono fun _ e => (contDiff_infty_iff_deriv.mp e).2,?_⟩
  intro j
  simpa only [jet_succ] using h.jets (j+1)

theorem SymbolOn.restrict (h : SymbolOn L univ f) (K : Set ℝ) : SymbolOn L K f := by
  refine ⟨h.smooth,?_⟩
  intro j
  obtain ⟨C,hc⟩ := h.jets j
  exact ⟨C,hc.mono fun _ e x _ => e x trivial⟩

theorem SymbolOn.mul (hf : SymbolOn L K f) (hg : SymbolOn L K g) :
    SymbolOn L K (fun n x => f n x * g n x) := by
  refine ⟨?_,?_⟩
  · filter_upwards [hf.smooth,hg.smooth] with n hn gn using hn.mul gn
  intro k
  induction k generalizing f g with
  | zero => simpa using hf.value.mul hg.value
  | succ k ih =>
    have he := (ih hf.dx hg).add (ih hf hg.dx)
    apply he.congr
    filter_upwards [hf.smooth,hg.smooth] with n hn gn x _
    have hd : deriv (fun x => f n x * g n x) =
        (fun x => deriv (f n) x * g n x + f n x * deriv (g n) x) :=
      funext fun _ => deriv_fun_mul (hn.differentiable (by simp) _)
        (gn.differentiable (by simp) _)
    simp only [jet,iteratedDeriv_succ',hd]
    have h₁ := ((contDiff_infty_iff_deriv.mp hn).2.mul gn).contDiffAt
      (x := x)
    have h₂ := (hn.mul (contDiff_infty_iff_deriv.mp gn).2).contDiffAt
      (x := x)
    exact (iteratedDeriv_fun_add (h₁.of_le (by simp)) (h₂.of_le (by simp))).symm

theorem SymbolOn.light (h : SymbolOn L K f) (hs : Inside L f K) (hc : IsCompact K) :
    Light L f := by
  obtain ⟨R,hR⟩ := hc.exists_bound_of_continuousOn (continuous_id (X := ℝ)).continuousOn
  refine ⟨⟨h.smooth,?_⟩,Budget.const L R,?_⟩
  · intro k
    obtain ⟨C,hc'⟩ := h.jets k
    refine ⟨C,?_⟩
    filter_upwards [hc',hs,C.nonneg] with i hi si ci x _
    by_cases hx : x ∈ K
    · exact hi _ hx
    · have hn : x ∉ tsupport (jet f k i) := fun hh => hx (si (jet_support _ k hh))
      rw [image_eq_zero_of_notMem_tsupport hn,norm_zero]
      exact ci
  · filter_upwards [hs] with i hi x hx
    exact (hR x (hi hx)).trans (le_max_left _ _)

theorem Light.base (h : Light L f) (u : ℝ) : Base L u f := by
  obtain ⟨D,hd⟩ := h.radius
  obtain ⟨C,hc⟩ := h.toSymbolOn.value
  constructor
  · refine ⟨_,(C.add D).rate,?_⟩
    filter_upwards [hc,hd,C.nonneg,D.nonneg,(C.add D).unit] with n cn dn cp dp un
    exact ⟨un,fun x => (cn _ trivial).trans (le_add_of_nonneg_right dp),
      fun x hx => (dn x (subset_tsupport _ hx)).trans (le_add_of_nonneg_left cp)⟩
  · filter_upwards [hd,h.smooth] with n dn sn
    exact ⟨sn,HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -D n) (b := D n))
      (fun x hx => abs_le.mp (dn _ (subset_tsupport _ hx)))⟩

theorem Light.mul (hf : Light L f) (hg : SymbolOn L univ g) :
    Light L (fun n x => f n x*g n x) := by
  obtain ⟨D,hd⟩ := hf.radius
  refine ⟨hf.toSymbolOn.mul hg,D,?_⟩
  filter_upwards [hd] with i hi x hx
  exact hi _ (tsupport_mul_subset_left hx)

end TruthMines.Results.SubWeyl
