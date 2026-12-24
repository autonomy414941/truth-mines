module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Vertical

/-!
# Algebraicity of the analytic homomorphism

Multiplication by a positive integer removes all additional points
of the graph closure. Divisibility of the source ensures that the
image still contains the whole original graph.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace Graph

open Finset MvPolynomial

variable {I J K : Type}

variable {A B T : Type} [Fintype I] [Fintype J] [Fintype K]
variable {P : Coordinates I A} {Q : Coordinates J B} {U : Coordinates K T}

variable [AddCommGroup A] [AddCommGroup B]

def DivisibleSource (A : Type) [AddCommGroup A] : Prop :=
  ∀ n : ℕ, 0 < n → ∀ a : A, ∃ x : A, n • x = a

theorem envelope_exact (hp : ProjectiveGroup P) (hq : ProjectiveGroup Q)
    (hd : DivisibleSource A) {f : A →+ B} (hf : (vertical P Q f).Finite) :
    Algebraic P Q (fun a b => f a = b) := by
  obtain ⟨n,hn,he⟩ := vertical_exponent hp hq hf
  cases n with
  | zero => exact (lt_irrefl _ hn).elim
  | succ n =>
    have h₀ := envelope_closed hp.closed hq.closed f
    apply (((hp.nsmul n).swap.comp h₀ hp.sep).comp (hq.nsmul n) hq.sep).congr
    intro a b
    constructor
    · rintro ⟨y,⟨x,rfl,h⟩,rfl⟩
      have e := he _ (envelope_sub hp hq h)
      rw [nsmul_sub,sub_eq_zero] at e
      rw [map_nsmul,e]
    · rintro rfl
      obtain ⟨x,hx⟩ := hd (n+1) (Nat.succ_pos _) a
      exact ⟨f x,⟨x,hx,envelope_mem _ _ _ _⟩,by rw [← hx,map_nsmul]⟩

theorem algebraic_graph {n : ℕ} {π : Chart n → A} {a : Fin n → I} {o : I}
    (hp : ProjectiveGroup P) (hq : ProjectiveGroup Q) (hd : DivisibleSource A)
    (hc : CompactParameter π) (hu : Holomorphic P π) (ha : Projects P a o)
    (f : A →+ B) (hv : Holomorphic (Q.pull f) π) :
    Algebraic P Q (fun t b => f t = b) :=
  envelope_exact hp hq hd (vertical_finite hp hq
    (finite_fiber hc hu hv ha hq.sep (envelope_satisfies a o f)))

end Graph

end

end TruthMines.MixedRamification
