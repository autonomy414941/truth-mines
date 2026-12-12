---
status: active
summary: The 18 gaps through order 100 and the characteristic-two Golomb corner exclusions are already known. Orders 32 and 33 remain open.
---

# Costas arrays of orders 32 and 33

[Drakakis, *A review of Costas arrays*](https://www.research.ed.ac.uk/files/10369967/A_review_of_Costas_arrays.pdf#page=29) lists the gaps through order 100 as 32, 33, 43, 48, 49, 54, 63, 73, 74, 83–85, 89–93 and 97. Reconstructing witnesses for the complementary orders leaves exactly the same existence questions.

For order 32, adding opposite corners to an order-30 Golomb array over GF(32) is already excluded. [Drakakis, Gow and Rickard, Remark 9](https://www.academia.edu/12886244/ON_THE_DISJOINTNESS_OF_ALGEBRAICALLY_CONSTRUCTED_COSTAS_ARRAYS) gives necessary conditions for single-corner G1 and double-corner G0 extensions. G1 requires odd characteristic and G0 requires 6 to divide q+1. Both fail for every power of two. [Jedwab and Wodlinger, Theorem 3.3](https://www.sfu.ca/~jed/Papers/Jedwab%20Wodlinger.%20Costas%20Structural.%202014.pdf) also rules out an empty quadrant in any even-order Costas array of order greater than six, including the order-30 parent.

Odd adjacent differences force alternating output parity. Restricting a Costas permutation to either input parity and rescaling the two coordinates by two gives another Costas permutation because any repeated displacement would lift. Thus the Costas hypotheses on the two halves in [*Interlaced Costas Arrays Do Not Exist*](https://doi.org/10.1155/2008/456034) are automatic for such a candidate.
