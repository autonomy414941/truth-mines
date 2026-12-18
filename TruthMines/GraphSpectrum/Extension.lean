module

public import TruthMines.GraphSpectrum.Factor

/-!
# Greatest extensions of spectral points

For a spectral point on finite graphs take its infimum over all
finite targets. The two factorizations give the required lower bounds.
-/

@[expose] public noncomputable section

namespace TruthMines.GraphSpectrum

variable {S T : Set ℝ} {z : ℝ}

theorem le_inf_add (s : S.Nonempty) (t : T.Nonempty)
    (h : ∀ x ∈ S, ∀ y ∈ T, z ≤ x + y) : z ≤ sInf S + sInf T := by
  apply sub_le_iff_le_add.mp
  apply le_csInf s
  intro x hx
  apply sub_le_iff_le_add.mpr
  rw [add_comm]
  exact sub_le_iff_le_add.mp (le_csInf t fun y hy =>
    sub_le_iff_le_add.mpr (by rw [add_comm]; exact h x hx y hy))

private theorem le_inf_times (s : S.Nonempty) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ x ∈ S, z ≤ x * a) : z ≤ sInf S * a := by
  rcases ha.eq_or_lt with rfl | ha
  · obtain ⟨x, hx⟩ := s
    simpa using h x hx
  · exact (div_le_iff₀ ha).mp (le_csInf s fun x hx => (div_le_iff₀ ha).mpr (h x hx))

theorem le_inf_mul (s : S.Nonempty) (t : T.Nonempty)
    (a : ∀ x ∈ S, 0 ≤ x) (b : ∀ y ∈ T, 0 ≤ y)
    (h : ∀ x ∈ S, ∀ y ∈ T, z ≤ x * y) : z ≤ sInf S * sInf T := by
  apply le_inf_times s (le_csInf t b)
  intro x hx
  rw [mul_comm]
  exact le_inf_times t (a x hx) fun y hy => (h x hx y hy).trans_eq (mul_comm x y)

def targets (f : Graph → ℝ) (G : Graph) : Set ℝ :=
  {z | ∃ T : Graph, T.Small ∧ G.Maps T ∧ f T = z}

def upper (f : Graph → ℝ) (G : Graph) : ℝ := sInf (targets f G)

namespace Spectral

variable {f : Graph → ℝ} {G H : Graph}

theorem target_exists (f : Graph → ℝ) (g : G.Eligible) : (targets f G).Nonempty := by
  obtain ⟨T, t, p⟩ := g.target
  exact ⟨f T, T, t, p, rfl⟩

theorem le_upper (g : G.Eligible) (h : ∀ T : Graph, T.Small → G.Maps T → z ≤ f T) :
    z ≤ upper f G := by
  apply le_csInf (target_exists f g)
  rintro _ ⟨T, t, p, rfl⟩
  exact h T t p

variable (hf : Spectral Graph.Small f)
include hf

theorem upper_nonneg (g : G.Eligible) : 0 ≤ upper f G :=
  le_upper g fun _ t _ => hf.nonneg t

theorem target_nonneg (G : Graph) : ∀ z ∈ targets f G, 0 ≤ z := by
  rintro _ ⟨_, t, _, rfl⟩
  exact hf.nonneg t

theorem upper_le (h : H.Small) (p : G.Maps H) : upper f G ≤ f H :=
  csInf_le ⟨0, fun _ hz => hf.target_nonneg G _ hz⟩ ⟨H, h, p, rfl⟩

theorem upper_eq (g : G.Small) : upper f G = f G :=
  (hf.upper_le g (.refl G)).antisymm (le_upper g.eligible fun _ t p => hf.mono g t p)

theorem upper_add (g : G.Eligible) (h : H.Eligible) :
    upper f (G.join H) = upper f G + upper f H := by
  apply le_antisymm
  · apply le_inf_add (target_exists f g) (target_exists f h)
    rintro _ ⟨A, a, l, rfl⟩ _ ⟨B, b, r, rfl⟩
    exact (hf.upper_le (a.join b) (l.join r)).trans_eq (hf.add a b)
  · apply le_upper (g.join h)
    intro C c p
    obtain ⟨A, B, a, b, l, r, k⟩ := Graph.join_factor c p
    exact (add_le_add (hf.upper_le a l) (hf.upper_le b r)).trans
      ((hf.add a b).ge.trans (hf.mono (a.join b) c k))

theorem upper_mul (g : G.Eligible) (h : H.Eligible) :
    upper f (G.prod H) = upper f G * upper f H := by
  apply le_antisymm
  · apply le_inf_mul (target_exists f g) (target_exists f h)
      (hf.target_nonneg G) (hf.target_nonneg H)
    rintro _ ⟨A, a, l, rfl⟩ _ ⟨B, b, r, rfl⟩
    exact (hf.upper_le (a.prod b) (l.prod r)).trans_eq (hf.mul a b)
  · apply le_upper (g.prod h)
    intro C c p
    obtain ⟨A, B, a, b, l, r, k⟩ := Graph.prod_factor g h c p
    exact (mul_le_mul (hf.upper_le a l) (hf.upper_le b r)
      (hf.upper_nonneg h) (hf.nonneg a)).trans
      ((hf.mul a b).ge.trans (hf.mono (a.prod b) c k))

theorem upper_spectral : Spectral Graph.Eligible (upper f) where
  nonneg := hf.upper_nonneg
  norm n := (hf.upper_eq (Graph.small_clique n)).trans (hf.norm n)
  mono _ h p := le_upper h fun _ t k => hf.upper_le t (p.trans k)
  add := hf.upper_add
  mul := hf.upper_mul

end Spectral

/-- A right adjoint to restriction. In particular every finite point
has a pointwise greatest extension, given by a single formula. -/
theorem greatest_extension {f : Graph → ℝ} (hf : Spectral Graph.Small f) :
    Spectral Graph.Eligible (upper f) ∧
    (∀ G : Graph, G.Small → upper f G = f G) ∧
    ∀ F : Graph → ℝ, Spectral Graph.Eligible F →
      ((∀ G : Graph, G.Eligible → F G ≤ upper f G) ↔
       (∀ G : Graph, G.Small → F G ≤ f G)) := by
  refine ⟨hf.upper_spectral, fun _ g => hf.upper_eq g, ?_⟩
  intro F hF
  constructor
  · exact fun h G g => (h G g.eligible).trans_eq (hf.upper_eq g)
  · intro h G g
    exact Spectral.le_upper g fun T t p => (hF.mono g t.eligible p).trans (h T t)

end TruthMines.GraphSpectrum
