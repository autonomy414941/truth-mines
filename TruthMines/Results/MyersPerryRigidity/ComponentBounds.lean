module
public import TruthMines.Results.MyersPerryRigidity.VacuumBridge
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKTransportDerivatives5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFlatTensors5

/-! Component bounds for the stationary wave and transport equations.
The common envelope contains only scalar wave components, their ordinary
first derivatives and the six transport fields. No derivative of the
last three transport fields occurs in this envelope. -/
@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

open TruthMines.Core.Geometry.Lorentzian

abbrev WaveSlot := I × I × I × I
abbrev TransportSlot := Option I × ((I × I) ⊕ (I × I) ⊕ (I × I × I))

def waveField (m : Sym2Field5) (Z : VecField5) (A : Sym2Field5) (j : WaveSlot)
    (x : Vec5) : ℝ := ikModifiedCurvature5 m Z A x j.1 j.2.1 j.2.2.1 j.2.2.2

def transportField (m : Sym2Field5) (Z L : VecField5) (A : Sym2Field5)
    (j : TransportSlot) (x : Vec5) : ℝ :=
  let B := ikDeformB5 m Z A
  let Bd := ikDeformBdot5 m Z L A
  let P := ikCurlP5 m Z A
  match j with
  | (none, .inl (i,k)) => B x i k
  | (none, .inr (.inl (i,k))) => Bd x i k
  | (none, .inr (.inr (i,k,l))) => P x i k l
  | (some a, .inl (i,k)) => covDeriv11_5 m B x a i k
  | (some a, .inr (.inl (i,k))) => covDeriv11_5 m Bd x a i k
  | (some a, .inr (.inr (i,k,l))) => covDeriv12_5 m P x a i k l

def scalarBox (m : Sym2Field5) (u : Vec5 → ℝ) (x : Vec5) : ℝ :=
  ∑ a : I, ∑ b : I, (m x)⁻¹ b a * (pderiv5 b (pderiv5 a u) x -
    ∑ k : I, christoffel5 m x k b a * pderiv5 k u x)

def along (L : VecField5) (u : Vec5 → ℝ) (x : Vec5) : ℝ :=
  ∑ i : I, L x i * pderiv5 i u x

def envelope (m : Sym2Field5) (Z L : VecField5) (A : Sym2Field5) (x : Vec5) : ℝ :=
  (∑ j : WaveSlot, |waveField m Z A j x|) +
  (∑ i : I, ∑ j : WaveSlot, |pderiv5 i (waveField m Z A j) x|) +
  ∑ j : TransportSlot, |transportField m Z L A j x|

/-- Domination on K by the same first-order envelope, uniformly in x. -/
def Controlled (K : Set Vec5) (e f : Vec5 → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, |f x| ≤ C * e x

namespace Controlled

variable {K S : Set Vec5} {e f g : Vec5 → ℝ}

theorem of_le (h : ∀ x ∈ K, |f x| ≤ e x) : Controlled K e f :=
  ⟨1, zero_le_one, fun x hx => by simpa only [one_mul] using h x hx⟩

theorem congr (h : Controlled K e f) (eq : ∀ x ∈ K, f x = g x) : Controlled K e g := by
  obtain ⟨C, hC, hf⟩ := h
  exact ⟨C, hC, fun x hx => by rw [← eq x hx]; exact hf x hx⟩

theorem rewrite (eq : ∀ x ∈ K, f x = g x) (h : Controlled K e g) : Controlled K e f :=
  h.congr fun x hx => (eq x hx).symm

theorem add (hf : Controlled K e f) (hg : Controlled K e g) :
    Controlled K e (fun x => f x + g x) := by
  obtain ⟨A, ha, h⟩ := hf
  obtain ⟨B, hb, k⟩ := hg
  refine ⟨A+B, add_nonneg ha hb, fun x hx => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h x hx) (k x hx))

theorem sub (hf : Controlled K e f) (hg : Controlled K e g) :
    Controlled K e (fun x => f x - g x) := by
  obtain ⟨A, ha, h⟩ := hf
  obtain ⟨B, hb, k⟩ := hg
  refine ⟨A+B, add_nonneg ha hb, fun x hx => ?_⟩
  simp only [add_mul, sub_eq_add_neg]
  exact (abs_add_le _ _).trans (add_le_add (h x hx) (by rw [abs_neg]; exact k x hx))

theorem sum {ι : Type} [Fintype ι] {u : ι → Vec5 → ℝ}
    (h : ∀ i, Controlled K e (u i)) : Controlled K e (fun x => ∑ i, u i x) := by
  unfold Controlled at h
  choose C hc hf using h
  refine ⟨∑ i, C i, Finset.sum_nonneg (fun i _ => hc i), fun x hx => ?_⟩
  rw [Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hf i x hx)

theorem sum_abs {ι : Type} [Fintype ι] {u : ι → Vec5 → ℝ}
    (h : ∀ i, Controlled K e (u i)) : Controlled K e (fun x => ∑ i, |u i x|) := by
  apply sum
  intro i
  obtain ⟨C,hC,hf⟩ := h i
  exact ⟨C,hC,fun x hx => by rw [abs_abs]; exact hf x hx⟩

theorem smul (c : ℝ) (hf : Controlled K e f) : Controlled K e (fun x => c * f x) := by
  obtain ⟨A, ha, h⟩ := hf
  refine ⟨|c| * A, mul_nonneg (abs_nonneg _) ha, fun x hx => ?_⟩
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h x hx) (abs_nonneg _)

theorem mul_left (hk : IsCompact K) (hs : K ⊆ S) (hf : ContDiffOn ℝ ∞ f S)
    (hg : Controlled K e g) : Controlled K e (fun x => f x * g x) := by
  obtain ⟨A,ha,h⟩ := hg
  obtain ⟨B,hb⟩ := hk.exists_bound_of_continuousOn (hf.continuousOn.mono hs)
  refine ⟨|B| * A, mul_nonneg (abs_nonneg _) ha, fun x hx => ?_⟩
  rw [abs_mul, mul_assoc]
  have hb' : |f x| ≤ B := by simpa using hb x hx
  exact (mul_le_mul_of_nonneg_right (hb'.trans (le_abs_self B)) (abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (h x hx) (abs_nonneg _))

theorem mul_right (hk : IsCompact K) (hs : K ⊆ S) (hf : Controlled K e f)
    (hg : ContDiffOn ℝ ∞ g S) : Controlled K e (fun x => f x * g x) :=
  (mul_left hk hs hg hf).congr fun _ _ => mul_comm _ _

theorem half {f : Vec5 → ℝ} (h : Controlled K e (fun x => (1/2 : ℝ)*f x)) :
    Controlled K e f :=
  (h.smul 2).congr fun x _ => by ring

end Controlled

private theorem abs_entry {ι : Type} [Fintype ι] (f : ι → ℝ) (i : ι) :
    |f i| ≤ ∑ j, |f j| :=
  Finset.single_le_sum (f := fun j => |f j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

variable {K S : Set Vec5} {m : Sym2Field5} {Z L : VecField5} {A : Sym2Field5}

theorem envelope_wave (j : WaveSlot) :
    Controlled K (envelope m Z L A) (waveField m Z A j) := by
  refine Controlled.of_le fun x _ => ?_
  unfold envelope
  exact (abs_entry (fun i => waveField m Z A i x) j).trans
    ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))

theorem envelope_partial (i : I) (j : WaveSlot) :
    Controlled K (envelope m Z L A) (pderiv5 i (waveField m Z A j)) := by
  refine Controlled.of_le fun x _ => ?_
  unfold envelope
  have h := abs_entry (fun l => pderiv5 i (waveField m Z A l) x) j
  refine h.trans (le_trans ?_ ((le_add_of_nonneg_left (by positivity)).trans
    (le_add_of_nonneg_right (by positivity))))
  exact Finset.single_le_sum (f := fun k : I => ∑ l, |pderiv5 k (waveField m Z A l) x|)
    (fun _ _ => by positivity) (Finset.mem_univ i)

theorem envelope_transport (j : TransportSlot) :
    Controlled K (envelope m Z L A) (transportField m Z L A j) := by
  refine Controlled.of_le fun x _ => ?_
  unfold envelope
  exact (abs_entry (fun i => transportField m Z L A i x) j).trans
    (le_add_of_nonneg_left (by positivity))

/-- These are all background coefficients, with no dependence on the field
to be continued. The highest derivatives are ∇²Riem and ∇²L. -/
structure Coefficients (S : Set Vec5) (m : Sym2Field5) (L : VecField5) : Prop where
  inv : ∀ i j, ContDiffOn ℝ ∞ (fun x => (m x)⁻¹ i j) S
  Γ : ∀ i j k, ContDiffOn ℝ ∞ (fun x => christoffel5 m x i j k) S
  R : ∀ i j k l, ContDiffOn ℝ ∞ (fun x => riemann5 m x i j k l) S
  dR : ∀ a i j k l, ContDiffOn ℝ ∞ (fun x => covDeriv13_5 m (riemann5 m) x a i j k l) S
  ddR : ∀ b a i j k l, ContDiffOn ℝ ∞
    (fun x => covDeriv14_5 m (covDeriv13_5 m (riemann5 m)) x b a i j k l) S
  Q : ∀ b a i j k l, ContDiffOn ℝ ∞
    (fun x => penroseQuadForm5 (riemann5 m) (riemann5 m) x b a i j k l) S
  dir : ∀ i, ContDiffOn ℝ ∞ (fun x => L x i) S
  dL : ∀ a i, ContDiffOn ℝ ∞ (fun x => covDerivVec10_5 m L x a i) S
  ddL : ∀ b a i, ContDiffOn ℝ ∞ (fun x => covDeriv2Vec10_5 m L x b a i) S

theorem coefficients (ho : IsOpen S)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun x => m x i j) S)
    (hd : ∀ x ∈ S, (m x).det ≠ 0) (hL : ContDiffOn ℝ ∞ L S) : Coefficients S m L := by
  have hΓ := contDiffOn_christoffel5 ho hg hd
  have dir := smoothComponent5 hL
  have R (i j k l : I) : ContDiffOn ℝ ∞ (fun x => riemann5 m x i j k l) S := by
    unfold riemann5 Coordinate.riemann
    exact ((contDiffOn_pderiv5_of_isOpen ho (hΓ i l j) k).sub
      (contDiffOn_pderiv5_of_isOpen ho (hΓ i k j) l)).add
      (ContDiffOn.sum fun z _ => ((hΓ i k z).mul (hΓ z l j)).sub ((hΓ i l z).mul (hΓ z k j)))
  have dR (a i j k l : I) :
      ContDiffOn ℝ ∞ (fun x => covDeriv13_5 m (riemann5 m) x a i j k l) S := by
    unfold covDeriv13_5
    exact ((((contDiffOn_pderiv5_of_isOpen ho (R i j k l) a).add
      (ContDiffOn.sum fun z _ => (hΓ i a z).mul (R z j k l))).sub
      (ContDiffOn.sum fun z _ => (hΓ z a j).mul (R i z k l))).sub
      (ContDiffOn.sum fun z _ => (hΓ z a k).mul (R i j z l))).sub
      (ContDiffOn.sum fun z _ => (hΓ z a l).mul (R i j k z))
  have dL (a i : I) : ContDiffOn ℝ ∞ (fun x => covDerivVec10_5 m L x a i) S :=
    (contDiffOn_pderiv5_of_isOpen ho (dir i) a).add
      (ContDiffOn.sum fun z _ => (hΓ i a z).mul (dir z))
  refine ⟨contDiffOn_matrix5_inv hg hd, hΓ, R, dR, ?_, ?_, dir, dL, ?_⟩
  · intro b a i j k l
    unfold covDeriv14_5
    exact (((((contDiffOn_pderiv5_of_isOpen ho (dR a i j k l) b).add
      (ContDiffOn.sum fun z _ => (hΓ i b z).mul (dR a z j k l))).sub
      (ContDiffOn.sum fun z _ => (hΓ z b a).mul (dR z i j k l))).sub
      (ContDiffOn.sum fun z _ => (hΓ z b j).mul (dR a i z k l))).sub
      (ContDiffOn.sum fun z _ => (hΓ z b k).mul (dR a i j z l))).sub
      (ContDiffOn.sum fun z _ => (hΓ z b l).mul (dR a i j k z))
  · intro b a i j k l
    unfold penroseQuadForm5
    apply ContDiffOn.add
    all_goals
      refine ContDiffOn.sub (ContDiffOn.sub (ContDiffOn.sub ?_ ?_) ?_) ?_
    all_goals exact ContDiffOn.sum fun _ _ => (R _ _ _ _).mul (R _ _ _ _)
  · intro b a i
    exact ((contDiffOn_pderiv5_of_isOpen ho (dL a i) b).add
      (ContDiffOn.sum fun z _ => (hΓ i b z).mul (dL a z))).sub
      (ContDiffOn.sum fun z _ => (hΓ z b a).mul (dL z i))

/-- Component projections, including the covariant derivative needed in
the transport equations. The envelope itself uses ordinary derivatives. -/
structure Jets (K : Set Vec5) (w : Vec5 → ℝ)
    (m : Sym2Field5) (Z L : VecField5) (A : Sym2Field5) : Prop where
  B : ∀ i j, Controlled K w (fun x => ikDeformB5 m Z A x i j)
  Bd : ∀ i j, Controlled K w (fun x => ikDeformBdot5 m Z L A x i j)
  P : ∀ i j k, Controlled K w (fun x => ikCurlP5 m Z A x i j k)
  dB : ∀ a i j, Controlled K w (fun x => covDeriv11_5 m (ikDeformB5 m Z A) x a i j)
  dBd : ∀ a i j, Controlled K w (fun x => covDeriv11_5 m (ikDeformBdot5 m Z L A) x a i j)
  dP : ∀ a i j k, Controlled K w (fun x => covDeriv12_5 m (ikCurlP5 m Z A) x a i j k)
  W : ∀ i j k l, Controlled K w (fun x => ikModifiedCurvature5 m Z A x i j k l)
  partialW : ∀ a i j k l, Controlled K w (pderiv5 a (fun x => ikModifiedCurvature5 m Z A x i j k l))
  dW : ∀ a i j k l, Controlled K w
    (fun x => covDeriv13_5 m (ikModifiedCurvature5 m Z A) x a i j k l)

theorem envelope_jets (hk : IsCompact K) (hs : K ⊆ S) (c : Coefficients S m L) :
    Jets K (envelope m Z L A) m Z L A := by
  have ht := @envelope_transport K m Z L A
  have hw := @envelope_wave K m Z L A
  have hp := @envelope_partial K m Z L A
  refine ⟨fun i j => ht (none, .inl (i,j)), fun i j => ht (none, .inr (.inl (i,j))),
    fun i j k => ht (none, .inr (.inr (i,j,k))), fun a i j => ht (some a, .inl (i,j)),
    fun a i j => ht (some a, .inr (.inl (i,j))), fun a i j k => ht (some a, .inr (.inr (i,j,k))),
    fun i j k l => hw (i,j,k,l), fun a i j k l => hp a (i,j,k,l), ?_⟩
  intro a i j k l
  exact ((((hp a (i,j,k,l)).add
    (Controlled.sum fun z => Controlled.mul_left hk hs (c.Γ i a z) (hw (z,j,k,l)))).sub
    (Controlled.sum fun z => Controlled.mul_left hk hs (c.Γ z a j) (hw (i,z,k,l)))).sub
    (Controlled.sum fun z => Controlled.mul_left hk hs (c.Γ z a k) (hw (i,j,z,l)))).sub
    (Controlled.sum fun z => Controlled.mul_left hk hs (c.Γ z a l) (hw (i,j,k,z)))

variable {w : Vec5 → ℝ}

/-- The index action is linear in its first argument. -/
theorem control_action (hk : IsCompact K) (hs : K ⊆ S)
    {D : Vec5 → I → I → ℝ} {T : Vec5 → I → I → I → I → ℝ}
    (hD : ∀ i j, Controlled K w (fun x => D x i j))
    (hT : ∀ i j k l, ContDiffOn ℝ ∞ (fun x => T x i j k l) S) (i j k l : I) :
    Controlled K w (fun x => endomorphAct13_5 D T x i j k l) := by
  unfold endomorphAct13_5
  refine Controlled.sub (Controlled.sub (Controlled.sub ?_ ?_) ?_) ?_
  all_goals exact Controlled.sum fun _ =>
    Controlled.mul_right hk hs (hD _ _) (hT _ _ _ _)

theorem control_connection_action (hk : IsCompact K) (hs : K ⊆ S)
    {D : Vec5 → I → I → I → ℝ} {T : Vec5 → I → I → I → I → I → ℝ}
    (hD : ∀ i j k, Controlled K w (fun x => D x i j k))
    (hT : ∀ a i j k l, ContDiffOn ℝ ∞ (fun x => T x a i j k l) S) (b a i j k l : I) :
    Controlled K w (fun x => christoffelAct14_5 D T x b a i j k l) := by
  unfold christoffelAct14_5
  refine Controlled.sub (Controlled.sub (Controlled.sub (Controlled.sub ?_ ?_) ?_) ?_) ?_
  all_goals exact Controlled.sum fun _ =>
    Controlled.mul_right hk hs (hD _ _ _) (hT _ _ _ _ _)

theorem control_penrose (hk : IsCompact K) (hs : K ⊆ S)
    {D T : Vec5 → I → I → I → I → ℝ}
    (hD : ∀ i j k l, Controlled K w (fun x => D x i j k l))
    (hT : ∀ i j k l, ContDiffOn ℝ ∞ (fun x => T x i j k l) S) (b a i j k l : I) :
    Controlled K w (fun x => penroseQuadForm5 D T x b a i j k l) ∧
    Controlled K w (fun x => penroseQuadForm5 T D x b a i j k l) := by
  unfold penroseQuadForm5
  constructor
  · apply Controlled.add
    all_goals refine Controlled.sub (Controlled.sub (Controlled.sub ?_ ?_) ?_) ?_
    all_goals exact Controlled.sum fun _ =>
      Controlled.mul_right hk hs (hD _ _ _ _) (hT _ _ _ _)
  · apply Controlled.add
    all_goals refine Controlled.sub (Controlled.sub (Controlled.sub ?_ ?_) ?_) ?_
    all_goals exact Controlled.sum fun _ =>
      Controlled.mul_left hk hs (hT _ _ _ _) (hD _ _ _ _)

theorem Jets.effective (h : Jets K w m Z L A) (hk : IsCompact K) (hs : K ⊆ S)
    (c : Coefficients S m L) (i j k l : I) :
    Controlled K w (fun x => ikModifiedCurvature5 m Z A x i j k l -
      endomorphAct13_5 (ikDeformB5 m Z A) (riemann5 m) x i j k l) :=
  (h.W i j k l).sub (control_action hk hs h.B c.R i j k l)

end TruthMines.Results.MyersPerryRigidity
