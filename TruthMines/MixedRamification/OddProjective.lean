module

public import TruthMines.MixedRamification.Projectivity
public import TruthMines.MixedRamification.PolarizedTori

/-!
# Algebraic comparison maps at every mixed real multiplication period

The four weight-one maps in the two-term formula have simultaneous
algebraic graph representatives on explicit projective complex tori.
The quantifier on the projective presentations is existential.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

open KS
open scoped TensorProduct

namespace Family

open Graph

variable {X Y : Type} [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
variable {J : Module.End ℝ (ℝ ⊗[ℚ] X)} {K : Module.End ℝ (ℝ ⊗[ℚ] Y)}
variable {F : Frame X J} {G : Frame Y K}

def ByGraph (P : F.Presentation) (Q : G.Presentation) (f : X →ₗ[ℚ] Y) : Prop :=
  ∃ (d : ℕ) (g : G.Torus →+ F.Torus) (L : Chart G.dim →L[ℂ] Chart F.dim),
    0 < d ∧ F.IsAnalytic G g ∧
    (∀ x, g (G.quotient x) = F.quotient (L x)) ∧
    (∀ v x, F.form v (L x) = (d : ℝ) * G.form (f.baseChange ℝ v) x) ∧
    Graph.Algebraic Q.coords P.coords (fun a b => g a = b)

theorem by_graph (P : F.Presentation) (Q : G.Presentation) {f : X →ₗ[ℚ] Y}
    (h : F.Realized G f) : ByGraph P Q f := by
  obtain ⟨d,g,M,hd,ha,he,hf,hc⟩ := h
  exact ⟨d,g,M,Nat.pos_of_ne_zero hd,ha,he,hf,hc P Q⟩

def ProjectiveKS (q r : QuadraticForm ℚ Six) (C : Module.End ℚ Six) : Prop :=
  ∃ (i j : H q ≃ₗ[ℚ] H r) (p n : H q →ₗ[ℚ] H r),
    p + n = i.toLinearMap ∧
    (∀ x u, κ q auxiliary x u = j.symm
      (κ r auxiliary x (p u) + κ r auxiliary (C x) (n u))) ∧
    ∀ (x y : ℝ ⊗[ℚ] Six) (t : ℝ), t^2 = (5 : ℝ) →
      sqrtFive.baseChange ℝ x = t • x → sqrtFive.baseChange ℝ y = t • y → UnitPlane q x y →
      ∃ z : ℝ, 0 < z ∧ UnitPlane r (z • x) (z • y) ∧
        ∃ (F : Frame (H q) (rotation q x y))
          (G : Frame (H r) (rotation r (z • x) (z • y)))
          (P : F.Presentation) (Q : G.Presentation),
          ByGraph P Q i.toLinearMap ∧ ByGraph Q P j.symm.toLinearMap ∧
            ByGraph P Q p ∧ ByGraph P Q n

theorem projective_ks {q r : QuadraticForm ℚ Six} {C : Module.End ℚ Six}
    (hq : PolarizedTori q) (hr : PolarizedTori r)
    (h : GraphsCompare q r sqrtFive C 5 auxiliary auxiliary) :
    ProjectiveKS q r C := by
  obtain ⟨i,j,p,n,e,tensor,work⟩ := h
  refine ⟨i,j,p,n,e,tensor,fun x y t ht hx hy hp => ?_⟩
  obtain ⟨z,hz,hv,_,_,_,_,⟨F⟩,⟨G⟩,g⟩ := work x y t (by push_cast;exact ht) hx hy hp
  obtain ⟨R⟩ := (hq x y t ht hx hy hp).2 F
  obtain ⟨S⟩ := (hr _ _ t ht (by rw [map_smul,hx,smul_comm z t])
    (by rw [map_smul,hy,smul_comm z t]) hv).2 G
  obtain ⟨P⟩ := F.projective R
  obtain ⟨Q⟩ := G.projective S
  obtain ⟨hi,hj,hu,hw⟩ := g F G
  exact ⟨z,hz,hv,F,G,P,Q,by_graph P Q hi,by_graph Q P hj,by_graph P Q hu,by_graph P Q hw⟩

theorem mixed_projective {m : ℤ} (hm : 0 < m) :
    ProjectiveKS (form ℚ (m • source)) (form ℚ partner) (direct m 4 11) ∧
    ProjectiveKS (form ℚ (m • twist)) (form ℚ partner) (direct m 15 22) := by
  obtain ⟨hs,ht,hp,h₁,h₂⟩ := polarized_tori hm
  exact ⟨projective_ks hs hp h₁,projective_ks ht hp h₂⟩

theorem odd_projective {m : ℤ} (hm : m = 1 ∨ m = 2 ∨ m = 6) :
    Marked (m • source) ∧ Marked (m • twist) ∧ Marked partner ∧
    Spin.Ramified 3 6 (m • source) ∧ Spin.Ramified 5 5 (m • twist) ∧
    ¬Witt.Fits ℚ_[3] (m • source) ∧ ¬Witt.Fits ℚ_[5] (m • twist) ∧
    (∃ f : Six →ₗ[ℚ] (Fin 8 → ℚ), Function.Injective f ∧
      ∀ x, form ℚ ambient (f x) = form ℚ partner x) ∧
    ¬regular.Countable ∧
    (∀ a ∈ regular, ExactPeriod (form ℚ (m • source)) a ∧
      ExactPeriod (form ℚ (m • twist)) a ∧ ExactPeriod (form ℚ partner) a) ∧
    ProjectiveKS (form ℚ (m • source)) (form ℚ partner) (direct m 4 11) ∧
    ProjectiveKS (form ℚ (m • twist)) (form ℚ partner) (direct m 15 22) := by
  obtain ⟨hs,ht,hp,h₃,h₅,e₃,e₅,he,hg,hr,_⟩ := odd_transport hm
  exact ⟨hs,ht,hp,h₃,h₅,e₃,e₅,he,hg,hr,mixed_projective (by omega)⟩

end Family

end

end TruthMines.MixedRamification
