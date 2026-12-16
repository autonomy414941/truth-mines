# Cubic strength under scalar extension in large characteristic

Status: open

## Target

Settle [Lampert–Ziegler's stability conjecture as stated by Chen–Ye, Conjecture 1.4](https://arxiv.org/pdf/2605.04859#page=3) and [Bik–Draisma–Lampert–Ziegler, Question 1.8](https://arxiv.org/pdf/2502.10007#page=3) in degree three. Is the strength over a field of characteristic greater than three bounded by a constant times strength over the algebraic closure? Aim to classify all such fields allowing a field-dependent constant.

## Central gap

Argument to check. For arbitrarily many independent p-th roots, take the cubic given by any nonzero linear functional on the extension applied to the cube of the input. Polarization should force any vanishing subspace to have codimension at least half the extension degree. After extension, the differences of the two copies of each root generate a truncated polynomial algebra and high total degree kills triple products. [Bik et al., Remark 1.5](https://arxiv.org/pdf/2502.10007#page=2) identify cubic strength with the minimum codimension. The characteristic-two slice rank counterexample does not meet the characteristic hypothesis or allow cubic polarization.

## Next

Check primary statements, verify the scalar extension argument, and formalize the strength comparison and classification in Lean. Check the derivative algebra question separately.

## Branch / PR

None yet.
