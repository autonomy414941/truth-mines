module

public import TruthMines.Results.MUBAngles.Algebraic
public import TruthMines.Results.MUBAngles.Bases

@[expose] public noncomputable section

namespace TruthMines.Results.MUBAngles

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}

private theorem excluded {z : ℂ} (hz : z * star z = 1) (h : ¬ RationalRotation z) :
    ‖z‖ = 1 ∧ ∀ w : ℂ, IsOfFinOrder w → ∀ s t : ℚ, z ≠ w * ((s : ℂ) + t * Complex.I) := by
  have hn : ‖z‖ = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_eq_one] at hz
    nlinarith [norm_nonneg z]
  refine ⟨hn, ?_⟩
  intro w hw s t he
  apply h
  refine ⟨w,s,t,hw,?_,he⟩
  obtain ⟨n,hp,hn'⟩ := hw.exists_pow_eq_one
  rw [he, norm_mul, Complex.norm_eq_one_of_pow_eq_one hn' hp.ne', one_mul] at hn
  have hs := congrArg (fun y : ℝ => y^2) hn
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.ratCast_re, Complex.ratCast_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add, one_pow] at hs
  rw [sq,sq]
  exact_mod_cast hs

namespace Marked

variable {B : Fin d → OrthonormalBasis (Fin d) ℂ E} {x : E}

private theorem gram_entry (hd : 0 < d) (hx : ∀ i a, (d : ℝ) * ‖⟪x,B i a⟫_ℂ‖^2 = 1)
    (i j : RayIndex d) : scaledGram (q d) (angles B x) i j = gram B x i j := by
  by_cases he : i.1 = j.1
  · rw [same_block hx he]
    simp [scaledGram, angles, he]
  have hij : i ≠ j := fun h => he (congrArg Prod.fst h)
  simp only [scaledGram, angles, ite_eq_right hij, ite_eq_right he]
  rw [div_eq_iff (q_ne hd)]
  unfold phase gram q
  ring

theorem phase_frame (hd : 0 < d) (hu : MutuallyUnbiased B)
    (hx : ∀ i a, (d : ℝ) * ‖⟪x,B i a⟫_ℂ‖^2 = 1) :
    PhaseFrame d (q d) (angles B x) where
  scale := q_sq d
  diag i := by simp [angles]
  edge i j := by
    by_cases he : i.1 = j.1
    · left; simp [angles, he]
    exact .inr (opposite_edge hx hu he)
  tight i j := by simp only [gram_entry hd hx, gram_tight hx]
  rows i := by simp only [gram_entry hd hx, gram_rows hx]

lemma phase_unit (hu : MutuallyUnbiased B)
    (hx : ∀ i a, (d : ℝ) * ‖⟪x,B i a⟫_ℂ‖^2 = 1)
    {i j : Fin d} (hij : i ≠ j) (a c : Fin d) :
    phase d x (B i a) (B j c) * star (phase d x (B i a) (B j c)) = 1 := by
  have he := opposite_edge hx hu (i := (i,a)) (j := (j,c)) hij
  simp only [angles, ite_eq_right hij, ite_eq_right hij.symm, ray] at he
  rw [show star (phase d x (B i a) (B j c)) = phase d x (B j c) (B i a) by
    simp only [phase, Complex.star_def, map_mul, map_pow, Complex.conj_ofReal, inner_conj_symm]
    ring]
  exact he

end Marked

/-- In a dimension divisible by two exactly once and outside the four small square
classes, d pairwise mutually unbiased bases and a single ray unbiased to them
all force a normalized Bargmann invariant which is not a rational point on
the circle even after rotation by any root of unity. -/
theorem marked_ray_irrational_phase_proof (hd : d % 4 = 2) (hs : OutsideSmallClasses d)
    {B : Fin d → OrthonormalBasis (Fin d) ℂ E} (hu : MutuallyUnbiased B)
    {x : E} (hx : ∀ i a, (d : ℝ) * ‖⟪x,B i a⟫_ℂ‖^2 = 1) :
    ∃ (i j a b : Fin d), i ≠ j ∧ ‖phase d x (B i a) (B j b)‖ = 1 ∧
      ∀ w : ℂ, IsOfFinOrder w → ∀ s t : ℚ,
        phase d x (B i a) (B j b) ≠ w * ((s : ℂ) + t * Complex.I) := by
  suffices ∃ (i j a b : Fin d), i ≠ j ∧ ¬ RationalRotation (phase d x (B i a) (B j b)) by
    obtain ⟨i,j,a,b,hij,he⟩ := this
    exact ⟨i,j,a,b,hij,excluded (Marked.phase_unit hu hx hij a b) he⟩
  by_contra! h
  have ht (i j : RayIndex d) :
      Marked.angles B x i j = 0 ∨ RationalRotation (Marked.angles B x i j) := by
    by_cases he : i.1 = j.1
    · left; simp [Marked.angles, he]
    right
    simpa only [Marked.angles, ite_eq_right he, Marked.ray] using h i.1 j.1 i.2 j.2 he
  obtain ⟨N,m,hn,hN,⟨f⟩⟩ := common_factors _ ht
  have hd' : 0 < d := by omega
  have : NeZero N := ⟨hn.ne'⟩
  have : NeZero d := ⟨hd'.ne'⟩
  exact no_complex_phase_frame (Marked.phase_frame hd' hu hx) f hN hd hs
    (by simp [RayIndex, sq])

/-- Every ray of any complete family in these dimensions lies on a triangle
whose phase has no rational rotation representation. Its three rays are in different bases. -/
theorem complete_mub_irrational_phase_proof (hd : d % 4 = 2) (hs : OutsideSmallClasses d)
    {B : Fin (d+1) → OrthonormalBasis (Fin d) ℂ E} (hu : MutuallyUnbiased B)
    (k : Fin (d+1)) (c : Fin d) :
    ∃ (i j : Fin (d+1)) (a b : Fin d), i ≠ k ∧ j ≠ k ∧ i ≠ j ∧
      ‖phase d (B k c) (B i a) (B j b)‖ = 1 ∧
      ∀ w : ℂ, IsOfFinOrder w → ∀ s t : ℚ,
        phase d (B k c) (B i a) (B j b) ≠ w * ((s : ℂ) + t * Complex.I) := by
  let C := fun i : Fin d => B (k.succAbove i)
  have hc : MutuallyUnbiased C :=
    fun i j h => hu _ _ (Fin.succAbove_right_injective.ne h)
  have hx (i a : Fin d) : (d : ℝ) * ‖⟪B k c,C i a⟫_ℂ‖^2 = 1 :=
    hu _ _ (k.succAbove_ne i).symm c a
  obtain ⟨i,j,a,b,hij,he⟩ := marked_ray_irrational_phase_proof hd hs hc hx
  exact ⟨_,_,a,b,k.succAbove_ne i,k.succAbove_ne j,Fin.succAbove_right_injective.ne hij,he⟩

end TruthMines.Results.MUBAngles
