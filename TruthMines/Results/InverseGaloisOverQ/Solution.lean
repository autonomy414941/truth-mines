module

public import TruthMines.Results.InverseGaloisOverQ.Statement
import TruthMines.Results.InverseGaloisOverQ.SteinbergVerify

/-!
# Solution for Realization of $\mathrm{SL}_2(\mathbb{F}_{17})$ as a Galois Group over $\mathbb{Q}$

Proves `Claim.exists_galois_extension_rat_sl2f17` using the explicit degree-$4896$ Galois extension
`M4896` and the kernel-verified Steinberg–Bruhat presentation certificate in `SteinbergVerify`.
-/

set_option autoImplicit false

namespace TruthMines.Results.InverseGaloisOverQ

/-- **Realization of $\mathrm{SL}_2(\mathbb{F}_{17})$ as a Galois Group over $\mathbb{Q}$**:
There exists a finite Galois extension $M / \mathbb{Q}$ (of degree $4896$) whose Galois group
$\mathrm{Gal}(M / \mathbb{Q}) = (M \simeq_{\mathbb{Q}} M)$ is isomorphic to
$\mathrm{SL}_2(\mathbb{F}_{17})$. -/
public theorem exists_galois_extension_rat_sl2f17 :
    Claim.exists_galois_extension_rat_sl2f17 :=
  ⟨M4896, inferInstance, inferInstance, inferInstance,
    m4896_isGalois, m4896_galoisGroup_mulEquiv_sl2f17⟩

end TruthMines.Results.InverseGaloisOverQ
