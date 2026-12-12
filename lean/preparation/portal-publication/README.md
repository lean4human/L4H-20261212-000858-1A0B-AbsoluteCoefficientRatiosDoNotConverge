# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Nonconvergence of successive ratios in OEIS A195417

## Original statement

    For each nonnegative integer $n$, define
    $$
    p(x)=1+x-x^3,\qquad a(n)=\sum_{j=0}^{3n}\left|[x^j]p(x)^n\right|.
    $$
    Here $[x^j]p(x)^n$ denotes the coefficient of $x^j$ in the integer polynomial $p(x)^n$.
    
    Paul D. Hanna submitted OEIS entry A195417. An unsigned OEIS contributor stated the following conjecture in the entry’s second comment.
    
    **Conjecture.** There is no real number $L$ for which the ratios along the full sequence of nonnegative integers satisfy
    $$
    \frac{a(n+1)}{a(n)}\longrightarrow L\qquad (n\to\infty).
    $$

## Source or original work

    The On-Line Encyclopedia of Integer Sequences, entry A195417, revision eleven (January 2023), second comment by an unsigned OEIS contributor. Entry submitted by Paul D. Hanna.

## Definitions and assumptions

    For every nonnegative integer $n$, the constant coefficient of $p(x)^n$ is $1$. Thus $a(n)\ge 1$, and each ratio is taken in $\mathbb{R}$.
