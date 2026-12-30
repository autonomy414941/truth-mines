# Screening errors in set-multilinear coefficient tables

2026-12-30. [Statement](Statement.lean) · [Proof](Solution.lean) · [Arithmetic circuit application](../../../papers/sparse-table-screening/README.md)

These four finite theorems supply steps for an unrestricted arithmetic circuit lower bound with adversarial support errors. The tensor-price theorems and the derivation of the circuit bound in the companion are mathematical inputs and arguments outside this Lean package.

* **screen.** Given a finite list of nonzero syndromes in a finite vector space, one linear map to a specified output space of size P kills at most a 1/P fraction. Repetitions are allowed. Adding a suitable vector to one column gives equal fiber sizes for every nonzero syndrome. Summing over the list proves the claim by averaging. Here a zero image means a spurious entry passes the test.
* **pinning.** Partition the hits and errors into N bins, with counts gᵢ,bᵢ and totals G,B. Some bin has gᵢ≥G/(2N) and G bᵢ≤2B gᵢ. For B>0 maximize 2B gᵢ−G bᵢ and compare with its average. If B=0 use a largest hit count.
* **retention.** Observe n letters via a common map. Each observation has at most u good preimages, and there are at most v bad letters in the entire alphabet, with 1≤u≤v. For any law on words whose point probabilities are at most twice uniform, the observed entropy in nats is at least

      n log(|Ω|/(2u)) − log 2 − (2n |B|/|Ω|) log(v/u),

  where B⊆Ω is the bad set. Predict a good letter given its observation with weight 1/(2u), and any bad letter with weight 1/(2v). The product of these weights is a valid conditional subprobability. The finite conditional code inequality bounds the lost entropy. Domination by twice uniform bounds the expected number of bad letters even when the surviving law is dependent.
* **leading.** For prime p, the polynomial in t over the prime field

      −∑_{x∈𝔽ₚ} (1+xt)^{p−1+a} (1+xt)^b (1+xt)^c

  vanishes below degree p−1. Its coefficient there is 1 exactly when p divides a+b+c and zero otherwise. This gives a degeneration with p separated products, including when division by the group order is impossible. The proof uses power sums and Lucas's theorem.

The finite test script also exhibits a cancellation that makes an all-ones substitution unreliable in the shortening argument. That step of the paper uses independent generic scalars instead.
