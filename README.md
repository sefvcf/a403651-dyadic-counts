# A uniform Fibonacci recurrence for dyadic counts of OEIS A403651

**[Read the paper (PDF)](A403651.pdf) · [Typst source](A403651.typ)**

Duowen Pan (潘铎文), *A sharp Fibonacci recurrence for dyadic counts of OEIS A403651*, 26 December 2026. Research note and Lean 4 proof, released by [@sefvcf](https://github.com/sefvcf). Not peer reviewed. No claim of priority.

Let $C(N)$ count terms of [A403651](https://oeis.org/A403651) strictly below $N$. For each integer $c\ge 1$ define $D_c(m)=C(c2^m)-3c2^{m-2}$ for $m\ge 2$.

**Theorem.** For every $c\ge1$ and $m\ge6$,
$$D_c(m+2)=D_c(m+1)+D_c(m).$$

Write $a=C(64c)-48c$, $b=C(128c)-96c$ and $F_0=0,F_1=1$. Then
$$C(c2^m)=3c2^{m-2}+(13b-21a)F_m+(13a-8b)F_{m+1}.$$

The uniform threshold is sharp since $D_1(5),D_1(6),D_1(7)$ are $-1,-2,-2$. The file also proves the OEIS identity $C(12\cdot 2^m)=9\cdot2^m-F_m$ for every $m\ge0$.

## Proof and reproduction

[Lean source](A403651.lean) · [Verification log](verification.txt)

Run `lean A403651.lean` in this directory with Lean 4.8.0. No Mathlib or external computation is needed. The certificate checks all 64 six-bit states by kernel reduction. Induction on block length and prefix position then gives the recurrence. Within namespace A403651:

- original and unique_original establish the lexicographically earliest legal sequence.
- oeis_statement proves the special case at 12 from the defining rule.
- dyadicRec, universal and sharp establish the general recurrence, formula and optimal threshold.
- external_check spells out the coefficients for the constructed sequence.

## Relation to prior work

Hoang Xuan Thanh, [Greedy sequences avoiding linear expressions, v2.1](https://doi.org/10.5281/zenodo.25410610), gives a finite-state analysis of the same sequence and a Fibonacci certificate at multiplier 100. The present uniform result is a short extension of that method. In particular, the finite test on every state can also be obtained with a small addition to Thanh's code.

Optional computations: run `node CheckStates.cjs` for a separate window calculation and direct numerical tests. To reproduce the short extension, put RefereeCheck.py next to ext222.py and mach.py from Thanh's v2.1 source archive and run it with Python, NumPy and SciPy. These scripts are independent of the Lean proof.

## Disclosure

OpenAI Codex was used extensively for mathematical exploration, proof development, writing and verification. Lean checks the formal statements. The interpretation of the definitions and the assessment of prior work remain open to independent review.
