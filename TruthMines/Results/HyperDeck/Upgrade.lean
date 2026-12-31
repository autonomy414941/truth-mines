module

public import TruthMines.Results.HyperDeck.Slack

/-!
# From a test on one slice to a test on the whole array

Only the first unequal slice supplies an initial distinction. After
frequency amplification replace the resulting statistic by its polynomial
approximation, scale to norm one and use it as the next letter statistic.
The restriction to words of length at most n leaves all varying families
unchanged.
-/

@[expose] public section

namespace TruthMines.Results.HyperDeck

noncomputable section

open TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real

variable {d n i D K R r : ℕ} {S L E : ℝ} {z : ℂ}
open AverageTrace HyperTrace
variable {p : Parameter}

def Varies (n : ℕ) : (d : ℕ) → (Mask → Tensor d) → Prop
  | 0, U => ∃ c, U = fun _ => c
  | d+1, U => Family (Varies n d) U ∧ ∀ I, List.length (U I) ≤ n

def Controlled (n d D : ℕ) (f : Tensor d → ℂ) :=
  (∀ x, ‖f x‖ ≤ 1) ∧ ∀ U, Varies n d U → Low D (fun I => f (U I))

variable {x y : List (Tensor d)} {f : Tensor d → ℂ}

lemma finish (h : Horizon p n R S) (hk : K+1 ≤ D) (hw : Guide n K L (angular S))
    (he : 1 ≤ E) (hl : E*S^132 ≤ L) (hx : x.length = n) (hy : y.length = n)
    {P : MarkOn (Tensor d)} (hP : Match (Varies n d) n K D L 0 (angular S) r P)
    (hr : r+2 ≤ R) (hz : Disk 0 (angular S) 1 z)
    (hg : exp (-(E*S^131)) ≤ ‖totalMark z P x - totalMark z P y‖) :
    ∃ G, Controlled n (d+1) (D*R) G ∧ exp (-(E*S^132)) ≤ ‖G x-G y‖ := by
  obtain ⟨Q,hQ,hp⟩ := hP.2 hw
  obtain ⟨g,hg'⟩ := hw.weights hz
  let W (j _ : ℕ) := g j
  let F := aggregate W Q
  have hh (U : List (Tensor d)) (hU : U.length ≤ n) :
      Near L R (base n^R) (totalMark z P U) (F U) :=
    (total_near hp hg' (hz.unit le_rfl) hw.nonnegative hU).raise (by omega)
  let G (U : List (Tensor d)) := if U.length ≤ n then F U/↑(base n^R) else 0
  have hc := base_pos n
  refine ⟨G,⟨fun U => ?_,fun U hu => ?_⟩,?_⟩
  · unfold G
    split
    next ht =>
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),
        div_le_one (by positivity)]
      exact (hh U ht).right
    simp
  · change Mask → List (Tensor d) at U
    change Family (Varies n d) U ∧ ∀ I, (U I).length ≤ n at hu
    have ht := aggregate_low hQ (light_before hg') hu.1
    have hd : D*r+K+1 ≤ D*R := by
      refine le_trans ?_ (Nat.mul_le_mul_left D (show r+1 ≤ R by omega))
      rw [Nat.mul_succ]
      omega
    convert Low.scale (↑(base n^R):ℂ)⁻¹ (ht.widen hd) using 1
    funext I
    rw [show G (U I) = _ from ite_eq_left (hu.2 I),div_eq_inv_mul]
  rw [show G x = _ from ite_eq_left hx.le,show G y = _ from ite_eq_left hy.le]
  exact preserve h he hl (hh x hx.le) (hh y hy.le) hg

lemma upgrade (h : Horizon p n R S) (hk : K+1 ≤ D) (hw : Guide n K L (angular S))
    (he : 1 ≤ E) (hl : E*S^132 ≤ L) (hp : Pairing x y n i)
    (hf : Controlled n d D f) (hg : exp (-E) ≤ ‖diff (fun c _ => f c) x y i‖) :
    ∃ G, Controlled n (d+1) (D*R) G ∧ exp (-(E*S^132)) ≤ ‖G x-G y‖ := by
  let P : MarkOn (Tensor d) := fun c _ => f c
  let _ := degreeMarks (Varies n d) n L hk
  have ht (a δ : ℝ) : Live a δ 1 P := by
    change Match (Varies n d) n K D L a δ 1 P
    refine ⟨fun c => .scalar (hf.1 c),fun _ => ⟨P,?_,fun c _ _ => ?_⟩⟩
    · rw [Nat.mul_one]
      exact fun _ _ hX _ => hf.2 _ hX
    exact Near.exact_value ((hf.1 _).trans (one_le_pow₀ (base_one n))) L _
  have hu (j : ℕ) : ‖diff P x y j‖ ≤ 2 :=
    (norm_sub_le _ _).trans ((add_le_add (hf.1 _) (hf.1 _)).trans (by norm_num))
  have h₀ := MatrixTrace.start (MatrixTrace.outer h) hp he ht hu hg
  simp only [Nat.cast_one,one_mul] at h₀
  obtain ⟨r,Q,z,hr,hQ,hz,hgap⟩ := (MatrixTrace.outer h).amplify le_rfl hp
    (by simpa using he : (↑(1:ℕ):ℝ) ≤ E) h₀
  simp only [Nat.cast_one,div_one] at hQ hz
  exact finish h hk hw he hl hp.left hp.right hQ hr hz hgap

end

end TruthMines.Results.HyperDeck
