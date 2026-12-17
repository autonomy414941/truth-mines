module

public import TruthMines.SpinResonance.Labels

@[expose] public noncomputable section

namespace TruthMines.SpinResonance
open scoped RealInnerProductSpace
variable {N : ℕ}

variable {J : Type*} {w : Sites N → ℝ}

/-- The Pauli X operator on one spin in the physical basis. -/
def flip (N : ℕ) (p : ℤ) : Op N where
  toFun u := WithLp.toLp 2 fun s =>
    u (if site N p ∈ s then s.erase (site N p) else insert (site N p) s)
  map_add' u v := by ext s; simp
  map_smul' c u := by ext s; simp

theorem flip_vacuum (N : ℕ) (p : ℤ) : flip N p (vacuum N) = magnon N p := by
  apply PiLp.ext
  intro s
  by_cases h : site N p ∈ s
  · have he : s.erase (site N p) = ∅ ↔ s = {site N p} := by
      constructor
      · intro hh
        simpa [hh] using (Finset.insert_erase h).symm
      · rintro rfl
        simp
    simp [flip, vacuum, magnon, h, he]
  · have hn : s ≠ {site N p} := by intro he; simp [he] at h
    simp [flip, vacuum, magnon, h, hn]

def bracket (A B : Op N) : Op N := A.comp B - B.comp A

/-- At p the spin flip cannot be approximated on the vacuum within 1/2
by any operator preserving all labels at distance at least d/2. The same
distant labels carry a lower bound for the sum of squared commutators. -/
def Leakage (L : Labels w J) (loc : J → ℤ) (p : ℤ) (d : ℕ) : Prop :=
  ∃ s : Finset J, (∀ i ∈ s, (d : ℤ) ≤ 2 * |loc i - p|) ∧
    (∀ A : Op N, (∀ i ∈ s, bracket (L.bit i).P A = 0) →
      1/2 < ‖(flip N p - A) (vacuum N)‖) ∧
    1/4 < ∑ i ∈ s, ‖bracket (L.bit i).P (flip N p) (vacuum N)‖^2

namespace Labels

variable (L : Labels w J)

theorem centered_bracket (i : J) (A : Op N) :
    bracket (L.centered i).P A = bracket (L.bit i).P A ∨
    bracket (L.centered i).P A = -bracket (L.bit i).P A := by
  unfold centered
  split
  · exact Or.inl rfl
  · right
    apply LinearMap.ext
    intro u
    simp only [Bit.complement, bracket, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.neg_apply, LinearMap.comp_apply, map_sub]
    abel

theorem centered_commutator (hs : PolarizedSimple w) (i : J) (A : Op N) :
    ‖(L.centered i).P (A (vacuum N))‖ = ‖bracket (L.bit i).P A (vacuum N)‖ := by
  have he : (L.centered i).P (A (vacuum N)) = bracket (L.centered i).P A (vacuum N) := by
    simp [bracket, L.centered_zero hs]
  rw [he]
  rcases L.centered_bracket i A with h | h <;> simp [h]

theorem leakage_of_distant (hs : PolarizedSimple w) {loc : J → ℤ} {p : ℤ} {d : ℕ}
    (hd : Distant L.centered loc (magnon N p) p d) : Leakage L loc p d := by
  obtain ⟨s,hfar,hgap⟩ := hd
  refine ⟨s,hfar,?_,?_⟩
  · intro A hA
    rw [LinearMap.sub_apply, flip_vacuum]
    apply hgap
    intro i hi
    rw [← norm_eq_zero, L.centered_commutator hs, hA i hi]
    simp
  · obtain ⟨Q,hQ⟩ := L.centered_compatible.sector s
    have hg := hgap (Q.P (magnon N p)) (fun i hi => by rw [hQ.commute, hQ.kill i hi])
    have he := hQ.cost (magnon N p)
    have hh (i : J) : ‖bracket (L.bit i).P (flip N p) (vacuum N)‖ =
        ‖(L.centered i).P (magnon N p)‖ := by rw [← L.centered_commutator hs, flip_vacuum]
    simp_rw [hh]
    apply lt_of_lt_of_le _ he
    rw [← Bit.distance]
    nlinarith

end Labels

end TruthMines.SpinResonance
