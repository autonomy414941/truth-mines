module

public import TruthMines.Saari.Calculus
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Tactic.FinCases

/-!
# Mass coordinates on a complex plane of configurations

We use the usual mass Hermitian product and construct the two modes
inside the span of the motion when it has dimension two. In dimension
one the translation mode completes the frame.
-/

@[expose] public section

noncomputable section

open ComplexConjugate Finset

namespace TruthMines.Saari

variable {B : Type*} [Fintype B] {m : B → ℝ} {e f p q : B → ℂ}

/-- Polar inertia about zero. -/
def inertia (m : B → ℝ) (p : B → ℂ) : ℝ := ∑ b, m b * ‖p b‖^2

/-- Hermitian form in mass coordinates. -/
def mass (m : B → ℝ) (p q : B → ℂ) : ℂ :=
  ∑ b, (m b : ℂ) * conj (p b) * q b

lemma mass_self (m : B → ℝ) (p : B → ℂ) : mass m p p = inertia m p := by
  unfold mass inertia
  rw [Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  rw [Complex.ofReal_mul,Complex.ofReal_pow,← sq_real,sq]
  ring

lemma mass_conj (m : B → ℝ) (p q : B → ℂ) : conj (mass m p q) = mass m q p := by
  simp only [mass,map_sum,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
  apply sum_congr rfl
  intro i _
  ring

lemma inertia_pos (hm : ∀ i, 0 < m i) (hp : p ≠ 0) : 0 < inertia m p := by
  obtain ⟨b,hb⟩ := Function.ne_iff.mp hp
  change p b ≠ 0 at hb
  apply sum_pos' (fun i _ => mul_nonneg (hm i).le (sq_nonneg _))
  exact ⟨b,mem_univ _,mul_pos (hm b) (pow_pos (norm_pos_iff.mpr hb) _)⟩

lemma mass_add (m : B → ℝ) (p q r : B → ℂ) :
    mass m p (q + r) = mass m p q + mass m p r := by
  simp [mass,mul_add,sum_add_distrib]

lemma mass_sub (m : B → ℝ) (p q r : B → ℂ) :
    mass m p (q - r) = mass m p q - mass m p r := by
  simp [mass,mul_sub,sum_sub_distrib]

lemma mass_scale (m : B → ℝ) (z : ℂ) (p q : B → ℂ) :
    mass m p (z • q) = z * mass m p q := by
  simp only [mass,mul_sum,Pi.smul_apply,smul_eq_mul]
  apply sum_congr rfl
  intro i _
  ring

lemma mass_scale_left (m : B → ℝ) (z : ℂ) (p q : B → ℂ) :
    mass m (z • p) q = conj z * mass m p q := by
  rw [← mass_conj,mass_scale,map_mul,mass_conj]

lemma normalize (hm : ∀ i, 0 < m i) (hp : p ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ mass m (c • p) (c • p) = 1 := by
  have hn := inertia_pos hm hp
  let c : ℂ := ↑(Real.sqrt (inertia m p))
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hn).ne'
  use c⁻¹, inv_ne_zero hc
  have he : c^2 = ↑(inertia m p) := by
    unfold c
    rw [← Complex.ofReal_pow, Real.sq_sqrt hn.le]
  rw [mass_scale_left,mass_scale,mass_self,map_inv₀,
      show conj c = c from Complex.conj_ofReal _,← he]
  field_simp

def coord (m : B → ℝ) (e f p : B → ℂ) : Plane := (mass m e p, mass m f p)

def place (e f : B → ℂ) (x : Plane) (i : B) : ℂ := ev (e i,f i) x

omit [Fintype B] in
lemma place_eq (e f : B → ℂ) (x : Plane) :
    place e f x = x.1 • e + x.2 • f := by
  funext i
  simp [place,ev,mul_comm]

lemma mass_place (m : B → ℝ) (e f p : B → ℂ) (w : Plane) :
    mass m (place e f w) p = ip w (coord m e f p) := by
  rw [place_eq,← mass_conj,mass_add,mass_scale,mass_scale,map_add,map_mul,map_mul,
      mass_conj,mass_conj]
  rfl

lemma coord_deriv {x : ℝ → B → ℂ} {t : ℝ}
    (hd : ∀ i, HasDerivAt (fun r => x r i) (p i) t) (e f : B → ℂ) (m : B → ℝ) :
    DAt (fun r => coord m e f (x r)) (coord m e f p) t := by
  constructor
  · exact HasDerivAt.fun_sum fun i _ => (hd i).const_mul ((m i : ℂ) * conj (e i))
  exact HasDerivAt.fun_sum fun i _ => (hd i).const_mul ((m i : ℂ) * conj (f i))

/-- If two orthonormal vectors lie in a space of dimension at most two,
then projection onto them recovers the entire space. -/
private lemma two_span {S : Submodule ℂ (B → ℂ)} (hs : Module.finrank ℂ S ≤ 2)
    (he : e ∈ S) (hf : f ∈ S) (hp : p ∈ S)
    (hee : mass m e e = 1) (hff : mass m f f = 1) (hef : mass m e f = 0) :
    place e f (coord m e f p) = p := by
  let b : Fin 3 → S := ![⟨e,he⟩,⟨f,hf⟩,⟨p,hp⟩]
  have h : ¬ LinearIndependent ℂ b := by
    intro hi
    have hc := hi.fintype_card_le_finrank.trans hs
    simp at hc
  obtain ⟨g,hg,i,hi⟩ := Fintype.not_linearIndependent_iff.mp h
  rw [Fin.sum_univ_three] at hg
  have hv : g 0 • e + g 1 • f + g 2 • p = 0 :=
    congrArg (fun z : S => z.val) hg
  have hfe : mass m f e = 0 := by rw [← mass_conj,hef,map_zero]
  have h₀ := congrArg (mass m e) hv
  have h₁ := congrArg (mass m f) hv
  simp only [mass_add,mass_scale,hee,hef,hff,hfe,mul_zero,mul_one,add_zero,zero_add,
    show ∀ u, mass m u 0 = 0 from fun z => by simp [mass]] at h₀ h₁
  have h₂ : g 2 ≠ 0 := by
    intro hz
    simp [hz] at h₀ h₁
    fin_cases i <;> simp [h₀,h₁,hz] at hi
  rw [place_eq]
  funext k
  apply mul_left_cancel₀ h₂
  have hw := congrFun hv k
  simp only [coord,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hw ⊢
  linear_combination e k * h₀ + f k * h₁ - hw

/-- Projection recovers the orbit using two fixed modes. The translation
mode used to pad a line has identically zero coefficient. -/
theorem modes (hm : ∀ i, 0 < m i) {s : Set ℝ} {x : ℝ → B → ℂ}
    (hc : ∀ t ∈ s, ∑ i, (m i : ℂ) * x t i = 0)
    (hs : Module.finrank ℂ (Submodule.span ℂ (x '' s)) ≤ 2)
    {t : ℝ} (ht : t ∈ s) (hn : x t ≠ 0) :
    ∃ e f : B → ℂ, ∀ r ∈ s, place e f (coord m e f (x r)) = x r := by
  let S := Submodule.span ℂ (x '' s)
  have hS (r : ℝ) (hr : r ∈ s) : x r ∈ S := Submodule.subset_span ⟨r, hr, rfl⟩
  obtain ⟨c,_,hee⟩ := normalize hm hn
  let e := c • x t
  have he : e ∈ S := S.smul_mem c (hS t ht)
  by_cases hh : ∃ r ∈ s, x r - mass m e (x r) • e ≠ 0
  · obtain ⟨r,hr,hp⟩ := hh
    let y := x r - mass m e (x r) • e
    have hy : y ∈ S := S.sub_mem (hS r hr) (S.smul_mem _ he)
    obtain ⟨d,_,hff⟩ := normalize hm hp
    have hef : mass m e (d • y) = 0 := by
      change mass m e e = 1 at hee
      rw [mass_scale,show y = x r - mass m e (x r) • e from rfl,
        mass_sub,mass_scale,hee,mul_one,sub_self,mul_zero]
    exact ⟨e, d • y, fun z hz => two_span hs he (S.smul_mem d hy) (hS z hz) hee hff hef⟩
  push Not at hh
  refine ⟨e, fun _ => 1, fun r hr => ?_⟩
  have h0 : mass m (fun _ => 1) (x r) = 0 := by simpa [mass] using hc r hr
  rw [place_eq]
  change mass m e (x r) • e + mass m (fun _ => 1) (x r) • (fun _ => 1) = _
  rw [h0,zero_smul,add_zero]
  exact (sub_eq_zero.mp (hh r hr)).symm

end TruthMines.Saari
