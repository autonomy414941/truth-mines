# Uniform zero-error gap for the agreement-or-erasure channel

Status: open

Two independent senders use letters from an arbitrary finite alphabet. The receiver gets the letter if they agree and a single erasure sign otherwise. [D’yachkov et al., §II.D and §III.C](https://arxiv.org/pdf/1701.06085#page=5) define the erasure MAC and study the rate for separating fixed-size subsets. The one-use entropy ceiling is 1.5 bits total at two users, by [PR 701](https://github.com/tomato414941/truth-mines/pull/701). Is the zero-error sum rate uniformly bounded away from this for every alphabet size? Target the unrestricted rectangular code problem, with a consequence for the paper’s two-item designs.

## Strategy (argument in progress)

First prove uniform stability of the entropy maximum. If no pair of symbols carries nearly all the mass, complete the geometric means to a probability vector with three equal extra atoms. This can only increase entropy. Merge the two smallest probabilities until four remain, preserving a fixed positive mass outside every pair. A compactness argument in four dimensions then gives a uniform entropy deficit.

In a code approaching the entropy bound, most of the entries would therefore lie in designated binary alphabets. Group each sender’s words by the exceptional positions. On two fixed masks, pass to a large rectangle on which every exceptional coordinate has constant output, paying a factor at most eight per row independent of the alphabet size. Apply the binary adder converse [PR 671](https://github.com/tomato414941/truth-mines/pull/671) to the remaining rectangle. Sum the resulting bounds with a small weight per exception to contradict approach to the entropy limit.
