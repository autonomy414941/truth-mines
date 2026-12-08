---
status: obstructed
---

# Robertson graph uniqueness

Checked on 2026-11-30. Turcotte and Yvon's Conjecture 7.4 excludes connected
graphs of order 19, maximum degree 5 or 6, and cop number exactly 4. Theorem
7.3 handles the other maximum degrees, with the Robertson graph as the
exception of degree 4. [Original paper, Section 7](https://arxiv.org/html/2006.02998v2#S7)

The authors suggest adapting their merging algorithm rather than enumerating
all graphs. Their code and data cover the cases in the paper. [Author supplement](https://www.jeremieturcotte.com/research/min4cops/)

Search terms were `Robertson graph`, `4-cop-win`, `2006.02998`, and the
conjecture number with author names. The search covered the authors' code
repository, GitHub issues and code, Palomar, arXiv, and web searches including
MathOverflow. GitHub surfaced the same problem in an open problem-bank PR.
Its description and discussion supplied a shortlist entry and calibration
results, with no claimed resolution. The other results inspected did not
settle either degree case. The Open Math Agents status endpoint returned HTTP
429. [Problem-bank PR](https://github.com/elder-plinius/V3R1T4S/pull/1126)

The project set this candidate aside after assessing the scale of the
remaining enumeration. [Backlog decision](https://github.com/tomato414941/truth-mines/commit/6552937)
